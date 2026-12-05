module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kukyoung Jang, Taehyun Cho, Junrui Zhang,
   Ping Xu, Kyungjae Lee, "Probabilistic Smoothing with Ratio-Monotone Transforms for Global
   Optimization", arXiv:2605.27316 (v1), https://arxiv.org/abs/2605.27316. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_27316.KernelFamilies
public import Mathlib.Probability.Distributions.Cauchy
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import TauCeti.Probability.Distributions.StudentT.Basic
public import TauCeti.Probability.Distributions.GeneralizedNormal.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Integral.Gamma

/-!
# Heavy-Tailed and Generalized Normal Smoothing Kernels

This module verifies Assumptions 4.1–4.2 (`IsFisherRegularKernel`, `IsSymmUnimodalKernel`) and
`IsStrictPosDecreasingKernel` for the remaining smoothing-kernel families of Table 1 in
`arXiv:2605.27316v1`: Student-$t_\nu$ (`ν > 0`), Cauchy (`ν = 1`), `t_3`, `t_{10}`, and
Generalized Normal (`2 ≤ β` and `β = 4`). All results are proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2605.27316».studentTK`, `Papers.«arxiv-2605.27316».cauchyK`,
  `Papers.«arxiv-2605.27316».isFisherRegularKernel_studentT`,
  `Papers.«arxiv-2605.27316».isFisherRegularKernel_cauchy`,
  `Papers.«arxiv-2605.27316».isFisherRegularKernel_studentT_three`,
  `Papers.«arxiv-2605.27316».isFisherRegularKernel_studentT_ten`: Student-$t_\nu$ and Cauchy
  kernels with `I = (ν + 1) / (ν + 3)` and closed-form curvature variation `studentTK ν`.
- `Papers.«arxiv-2605.27316».generalizedNormalI`, `Papers.«arxiv-2605.27316».generalizedNormalK`,
  `Papers.«arxiv-2605.27316».isFisherRegularKernel_generalizedNormal`,
  `Papers.«arxiv-2605.27316».isFisherRegularKernel_generalizedNormal_four`: generalized Gaussian
  kernels for `2 ≤ β` and `β = 4`.

## Source correspondence

- `arXiv:2605.27316v1`, Section 4 (Table 1 `\label{tab:kernels}`, `\label{asm:p-score}`,
  `\label{asm:p-sym-uni}`).
-/

public section

namespace Papers.arxiv_2605_27316

open MeasureTheory ProbabilityTheory TauCeti.Probability Set Filter
open scoped Topology NNReal

/-! ### Student-$t_\nu$ and Cauchy Kernels -/

section StudentTAndCauchyKernel

/-- Closed-form curvature variation constant `K_ν = ∫ |p_ν''|` for the Student-$t_\nu$ kernel. -/
noncomputable def studentTK (ν : ℝ) : ℝ :=
  4 * (Real.Gamma ((ν + 1) / 2) / (Real.sqrt (ν * Real.pi) * Real.Gamma (ν / 2))) *
    ((ν + 1) / ν) * Real.sqrt (ν / (ν + 2)) * (1 + 1 / (ν + 2)) ^ (-((ν + 3) / 2))

lemma studentTK_def : studentTK = fun ν ↦
    4 * (Real.Gamma ((ν + 1) / 2) / (Real.sqrt (ν * Real.pi) * Real.Gamma (ν / 2))) *
      ((ν + 1) / ν) * Real.sqrt (ν / (ν + 2)) * (1 + 1 / (ν + 2)) ^ (-((ν + 3) / 2)) := by rfl

/-- Curvature variation constant `K = 3√3 / (2π)` for the standard Cauchy (`ν = 1`) kernel. -/
noncomputable def cauchyK : ℝ := 3 * Real.sqrt 3 / (2 * Real.pi)

lemma cauchyK_def : cauchyK = 3 * Real.sqrt 3 / (2 * Real.pi) := by rfl

lemma studentTK_one : studentTK 1 = cauchyK := by
  rw [studentTK, cauchyK_def, show Real.Gamma ((1 + 1 : ℝ) / 2) = 1 by norm_num [Real.Gamma_one],
    Real.Gamma_one_half_eq, one_mul, Real.mul_self_sqrt Real.pi_pos.le,
    show Real.sqrt (1 / (1 + 2 : ℝ)) = (Real.sqrt 3)⁻¹ by
      rw [show (1 / (1 + 2 : ℝ)) = 3⁻¹ by norm_num, Real.sqrt_inv],
    show (1 + 1 / (1 + 2 : ℝ)) ^ (-((1 + 3 : ℝ) / 2)) = (9 / 16 : ℝ) by
      rw [show (1 + 1 / (1 + 2 : ℝ)) = (4 / 3 : ℝ) by norm_num,
        show -((1 + 3 : ℝ) / 2) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; norm_num]
  field_simp [Real.pi_pos.ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']
  nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

private lemma one_add_sq_div_pos {ν : ℝ} (hν : 0 < ν) (z : ℝ) : 0 < 1 + z ^ 2 / ν := by
  linarith [div_nonneg (sq_nonneg z) hν.le]

private lemma hasDerivAt_one_add_sq_div_rpow {ν α : ℝ} (hν : 0 < ν) (z : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (1 + t ^ 2 / ν) ^ α)
      (α * (2 * z / ν) * (1 + z ^ 2 / ν) ^ (α - 1)) z :=
  ((((hasDerivAt_pow 2 z).div_const ν).const_add 1).rpow_const (p := α)
    (Or.inl (one_add_sq_div_pos hν z).ne')).congr_deriv (by ring)

private lemma hasDerivAt_studentTPDFReal {ν : ℝ} (hν : 0 < ν) (z : ℝ) :
    HasDerivAt (studentTPDFReal ν)
      (-(Real.Gamma ((ν + 1) / 2) / (Real.sqrt (ν * Real.pi) * Real.Gamma (ν / 2))) *
        ((ν + 1) / ν) * z * (1 + z ^ 2 / ν) ^ (-((ν + 3) / 2))) z := by
  rw [show studentTPDFReal ν = fun t ↦
      Real.Gamma ((ν + 1) / 2) / (Real.sqrt (ν * Real.pi) * Real.Gamma (ν / 2)) *
        (1 + t ^ 2 / ν) ^ (-((ν + 1) / 2)) from funext (studentTPDFReal_of_pos hν)]
  refine ((hasDerivAt_one_add_sq_div_rpow hν (α := -((ν + 1) / 2)) z).const_mul
    (Real.Gamma ((ν + 1) / 2) / (Real.sqrt (ν * Real.pi) * Real.Gamma (ν / 2)))).congr_deriv ?_
  rw [show -((ν + 1) / 2) - 1 = -((ν + 3) / 2) by ring]; ring

private lemma hasDerivAt_deriv_studentTPDFReal {ν : ℝ} (hν : 0 < ν) (z : ℝ) :
    HasDerivAt (fun t ↦ -(Real.Gamma ((ν + 1) / 2) /
        (Real.sqrt (ν * Real.pi) * Real.Gamma (ν / 2))) *
        ((ν + 1) / ν) * t * (1 + t ^ 2 / ν) ^ (-((ν + 3) / 2)))
      ((Real.Gamma ((ν + 1) / 2) / (Real.sqrt (ν * Real.pi) * Real.Gamma (ν / 2))) *
        ((ν + 1) / ν) * ((ν + 2) / ν * z ^ 2 - 1) *
        (1 + z ^ 2 / ν) ^ (-((ν + 5) / 2))) z := by
  set c := Real.Gamma ((ν + 1) / 2) / (Real.sqrt (ν * Real.pi) * Real.Gamma (ν / 2))
  rw [show (fun t : ℝ ↦ -c * ((ν + 1) / ν) * t * (1 + t ^ 2 / ν) ^ (-((ν + 3) / 2))) =
      fun t : ℝ ↦ -(c * ((ν + 1) / ν)) * (t * (1 + t ^ 2 / ν) ^ (-((ν + 3) / 2))) from
    funext fun _ ↦ by ring]
  refine (((hasDerivAt_id' z).fun_mul
    (hasDerivAt_one_add_sq_div_rpow hν (α := -((ν + 3) / 2)) z)).const_mul
    (-(c * ((ν + 1) / ν)))).congr_deriv ?_
  have hsplit : (1 + z ^ 2 / ν) ^ (-((ν + 3) / 2)) =
      (1 + z ^ 2 / ν) * (1 + z ^ 2 / ν) ^ (-((ν + 5) / 2)) := by
    rw [← Real.rpow_one_add' (one_add_sq_div_pos hν z).le (by linarith)]; congr 1; ring
  rw [show -((ν + 3) / 2) - 1 = -((ν + 5) / 2) by ring, hsplit]
  set p := (1 + z ^ 2 / ν) ^ (-((ν + 5) / 2)); field_simp [hν.ne']; ring

private lemma tendsto_id_mul_one_add_sq_div_rpow {ν α : ℝ} (hν : 0 < ν) (hα : 1 / 2 < α) :
    Tendsto (fun t : ℝ ↦ t * (1 + t ^ 2 / ν) ^ (-α)) atTop (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun t : ℝ ↦ ν ^ α * t ^ (1 - 2 * α)) ?_
    (by simpa [sub_eq_add_neg, neg_sub] using
      (tendsto_rpow_neg_atTop (show 0 < 2 * α - 1 by linarith)).const_mul (ν ^ α))
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos ht,
    abs_of_pos (Real.rpow_pos_of_pos (one_add_sq_div_pos hν t) _)]
  have hpos : 0 < t ^ 2 / ν := div_pos (sq_pos_of_pos ht) hν
  have hle : (1 + t ^ 2 / ν) ^ (-α) ≤ (t ^ 2 / ν) ^ (-α) := by
    rw [Real.rpow_neg (one_add_sq_div_pos hν t).le, Real.rpow_neg hpos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hpos α)
      (Real.rpow_le_rpow hpos.le (by linarith) (by linarith))
  calc t * (1 + t ^ 2 / ν) ^ (-α)
      ≤ t * (t ^ 2 / ν) ^ (-α) := by gcongr
    _ = ν ^ α * t ^ (1 - 2 * α) := by
        rw [Real.div_rpow (sq_nonneg t) hν.le, div_eq_mul_inv, ← Real.rpow_neg hν.le, neg_neg,
          ← Real.rpow_natCast t 2, ← Real.rpow_mul ht.le,
          show ((2 : ℕ) : ℝ) * -α = -(2 * α) by push_cast; ring,
          show t * (t ^ (-(2 * α)) * ν ^ α) = ν ^ α * (t ^ (1 : ℝ) * t ^ (-(2 * α))) by
            rw [Real.rpow_one]; ring, ← Real.rpow_add ht, sub_eq_add_neg]

private lemma integral_one_add_sq_div_rpow_step {ν α : ℝ} (hν : 0 < ν) (hα : 1 / 2 < α)
    (hint : Integrable (fun z : ℝ ↦ (1 + z ^ 2 / ν) ^ (-α)) volume) :
    Integrable (fun z : ℝ ↦ (1 + z ^ 2 / ν) ^ (-(α + 1))) volume ∧
      ∫ z : ℝ, (1 + z ^ 2 / ν) ^ (-(α + 1)) =
        ((2 * α - 1) / (2 * α)) * ∫ z : ℝ, (1 + z ^ 2 / ν) ^ (-α) := by
  have hint_next : Integrable (fun z : ℝ ↦ (1 + z ^ 2 / ν) ^ (-(α + 1))) volume :=
    hint.mono' (Continuous.rpow_const (by fun_prop)
        fun z ↦ Or.inl (one_add_sq_div_pos hν z).ne').aestronglyMeasurable
      (Eventually.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (one_add_sq_div_pos hν z) _)]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith [div_nonneg (sq_nonneg z) hν.le])
          (by linarith))
  have hderiv : ∀ z : ℝ, HasDerivAt (fun t ↦ t * (1 + t ^ 2 / ν) ^ (-α))
      ((1 - 2 * α) * (1 + z ^ 2 / ν) ^ (-α) +
        2 * α * (1 + z ^ 2 / ν) ^ (-(α + 1))) z := fun z ↦ by
    refine ((hasDerivAt_id' z).fun_mul
      (hasDerivAt_one_add_sq_div_rpow hν (α := -α) z)).congr_deriv ?_
    have hsplit : (1 + z ^ 2 / ν) ^ (-α) = (1 + z ^ 2 / ν) * (1 + z ^ 2 / ν) ^ (-(α + 1)) := by
      rw [← Real.rpow_one_add' (one_add_sq_div_pos hν z).le (by linarith)]; congr 1; ring
    rw [show -α - 1 = -(α + 1) by ring, hsplit]
    set p := (1 + z ^ 2 / ν) ^ (-(α + 1)); field_simp [hν.ne']; ring
  have hbot : Tendsto (fun t : ℝ ↦ t * (1 + t ^ 2 / ν) ^ (-α)) atBot (𝓝 0) := by
    simpa [Function.comp_def] using
      ((tendsto_id_mul_one_add_sq_div_rpow hν hα).comp tendsto_neg_atBot_atTop).neg
  have hzero := integral_of_hasDerivAt_of_tendsto hderiv
    ((hint.const_mul (1 - 2 * α)).add (hint_next.const_mul (2 * α)))
    hbot (tendsto_id_mul_one_add_sq_div_rpow hν hα)
  rw [sub_self, integral_add (hint.const_mul _) (hint_next.const_mul _),
    integral_const_mul, integral_const_mul] at hzero
  refine ⟨hint_next, mul_left_cancel₀ (show (2 * α : ℝ) ≠ 0 by linarith) ?_⟩
  rw [← mul_assoc, mul_div_cancel₀ _ (by linarith)]; linarith

/-- Student-$t_\nu$ (`0 < ν`) satisfies Assumption 4.1 (`IsFisherRegularKernel`) with
`I = (ν + 1) / (ν + 3)` and closed-form `K = studentTK ν`. -/
theorem isFisherRegularKernel_studentT {ν : ℝ} (hν : 0 < ν) :
    IsFisherRegularKernel (studentTPDFReal ν) ((ν + 1) / (ν + 3)) (studentTK ν) := by
  rw [isFisherRegularKernel_iff]
  set c := Real.Gamma ((ν + 1) / 2) / (Real.sqrt (ν * Real.pi) * Real.Gamma (ν / 2))
  have hc_pos : 0 < c := studentT_const_pos hν
  have hC2 : ContDiff ℝ 2 (studentTPDFReal ν) :=
    contDiff_two_of_hasDerivAt (hasDerivAt_studentTPDFReal hν)
      (hasDerivAt_deriv_studentTPDFReal hν)
      (by
        have : Continuous (fun z : ℝ ↦ (1 + z ^ 2 / ν) ^ (-((ν + 5) / 2))) :=
          Continuous.rpow_const (by fun_prop) fun z ↦ Or.inl (one_add_sq_div_pos hν z).ne'
        fun_prop)
  have hint_base : Integrable (fun z : ℝ ↦ (1 + z ^ 2 / ν) ^ (-((ν + 1) / 2))) volume :=
    ((integrable_studentTPDFReal ν).const_mul c⁻¹).congr (Eventually.of_forall fun z ↦ by
      dsimp only; rw [studentTPDFReal_of_pos hν z, inv_mul_cancel_left₀ hc_pos.ne'])
  have hval_base : ∫ z : ℝ, (1 + z ^ 2 / ν) ^ (-((ν + 1) / 2)) = c⁻¹ :=
    eq_inv_of_mul_eq_one_right (by
      have h1 : c * ∫ z : ℝ, (1 + z ^ 2 / ν) ^ (-((ν + 1) / 2)) = 1 := by
        rw [← integral_const_mul,
          ← integral_congr_ae (Eventually.of_forall (studentTPDFReal_of_pos hν))]
        exact integral_studentTPDFReal hν
      linarith)
  have hstep1 := integral_one_add_sq_div_rpow_step hν (α := (ν + 1) / 2) (by linarith) hint_base
  rw [show -((ν + 1) / 2 + 1) = -((ν + 3) / 2) by ring] at hstep1
  have hstep2 := integral_one_add_sq_div_rpow_step hν (α := (ν + 3) / 2) (by linarith) hstep1.1
  rw [show -((ν + 3) / 2 + 1) = -((ν + 5) / 2) by ring] at hstep2
  have hscore_eq : (fun z : ℝ ↦ (deriv (studentTPDFReal ν) z) ^ 2 / studentTPDFReal ν z) =
      fun z : ℝ ↦ c * ((ν + 1) ^ 2 / ν) *
        ((1 + z ^ 2 / ν) ^ (-((ν + 3) / 2)) - (1 + z ^ 2 / ν) ^ (-((ν + 5) / 2))) := by
    ext z; rw [(hasDerivAt_studentTPDFReal hν z).deriv, studentTPDFReal_of_pos hν z]
    set B := 1 + z ^ 2 / ν; have hB : 0 < B := one_add_sq_div_pos hν z
    set p3 := B ^ (-((ν + 3) / 2)); set p1 := B ^ (-((ν + 1) / 2))
    have h1 : p3 ^ 2 / p1 = B ^ (-((ν + 5) / 2)) := by
      simp only [p3, p1, sq, ← Real.rpow_add hB, ← Real.rpow_sub hB]; congr 1; ring
    have h2 : p3 = B * B ^ (-((ν + 5) / 2)) := by
      simp only [p3]; rw [← Real.rpow_one_add' hB.le (by linarith)]; congr 1; ring
    have h3 : B - 1 = z ^ 2 / ν := by simp only [B]; ring
    calc (-c * ((ν + 1) / ν) * z * p3) ^ 2 / (c * p1)
        = c * ((ν + 1) ^ 2 / ν) * (z ^ 2 / ν) * (p3 ^ 2 / p1) := by
            field_simp [hc_pos.ne', hν.ne', (Real.rpow_pos_of_pos hB _).ne']
      _ = c * ((ν + 1) ^ 2 / ν) * (B - 1) * B ^ (-((ν + 5) / 2)) := by rw [h1, h3]
      _ = c * ((ν + 1) ^ 2 / ν) * (p3 - B ^ (-((ν + 5) / 2))) := by rw [h2]; ring
  have hval_score : ∫ z : ℝ, (deriv (studentTPDFReal ν) z) ^ 2 / studentTPDFReal ν z =
      (ν + 1) / (ν + 3) := by
    rw [hscore_eq, integral_const_mul, integral_sub hstep1.1 hstep2.1, hstep2.2, hstep1.2,
      hval_base]
    field_simp [hc_pos.ne', hν.ne', (by linarith : ν + 1 ≠ 0), (by linarith : ν + 3 ≠ 0)]; ring
  set a : ℝ := Real.sqrt (ν / (ν + 2))
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (div_pos hν (by linarith))
  have ha_sq : a ^ 2 = ν / (ν + 2) := Real.sq_sqrt (div_nonneg hν.le (by linarith))
  have h2eq := iteratedDeriv_two_eq (hasDerivAt_studentTPDFReal hν)
    (hasDerivAt_deriv_studentTPDFReal hν)
  have htend' : Tendsto (deriv (studentTPDFReal ν)) atTop (𝓝 0) := by
    rw [show deriv (studentTPDFReal ν) = fun t ↦
        -c * ((ν + 1) / ν) * (t * (1 + t ^ 2 / ν) ^ (-((ν + 3) / 2))) from
      funext fun t ↦ by rw [(hasDerivAt_studentTPDFReal hν t).deriv]; ring]
    simpa using (tendsto_id_mul_one_add_sq_div_rpow hν (α := (ν + 3) / 2)
      (by linarith)).const_mul (-c * ((ν + 1) / ν))
  have hprod1 : (ν + 2) / ν * (ν / (ν + 2)) = 1 := by
    field_simp [hν.ne', (by linarith : ν + 2 ≠ 0)]
  have hKpair := integrable_and_integral_abs_iteratedDeriv_two_of_even ha_pos hC2
    (studentTPDFReal_neg ν)
    (fun z hz ↦ by
      rw [h2eq]
      have hz_sq : z ^ 2 < ν / (ν + 2) := by
        rw [← ha_sq]; exact sq_lt_sq' (by linarith [hz.1, hz.2]) hz.2
      have hfac := mul_lt_mul_of_pos_left hz_sq (div_pos (by linarith : 0 < ν + 2) hν)
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hc_pos.le (div_nonneg (by linarith) hν.le))
          (by linarith)) (Real.rpow_nonneg (one_add_sq_div_pos hν z).le _))
    (fun z hz ↦ by
      rw [h2eq]
      have hfac := mul_lt_mul_of_pos_left
        (show ν / (ν + 2) < z ^ 2 by
          rw [← ha_sq]; exact sq_lt_sq' (by linarith [ha_pos, hz.out]) hz.out)
        (div_pos (by linarith : 0 < ν + 2) hν)
      exact mul_nonneg (mul_nonneg (mul_nonneg hc_pos.le (div_nonneg (by linarith) hν.le))
        (by linarith)) (Real.rpow_nonneg (one_add_sq_div_pos hν z).le _)) htend'
  have hKeq : -4 * deriv (studentTPDFReal ν) a = studentTK ν := by
    rw [(hasDerivAt_studentTPDFReal hν a).deriv, studentTK, ha_sq,
      show ν / (ν + 2) / ν = 1 / (ν + 2) by field_simp [hν.ne', (by linarith : ν + 2 ≠ 0)]]; ring
  refine ⟨hC2, studentTPDFReal_nonneg ν, integrable_studentTPDFReal ν,
    integral_studentTPDFReal hν, div_nonneg (by linarith) (by linarith),
    by rw [hscore_eq]; exact (hstep1.1.sub hstep2.1).const_mul _, hval_score,
    by rw [← hKeq, ← hKpair.2]; exact integral_nonneg fun _ ↦ abs_nonneg _,
    hKpair.1, hKpair.2.trans hKeq⟩

private lemma deriv_studentTPDFReal_neg {ν z : ℝ} (hν : 0 < ν) (hz : 0 < z) :
    deriv (studentTPDFReal ν) z < 0 := by
  rw [(hasDerivAt_studentTPDFReal hν z).deriv]
  have hpos : 0 < Real.Gamma ((ν + 1) / 2) / (Real.sqrt (ν * Real.pi) * Real.Gamma (ν / 2)) *
      ((ν + 1) / ν) * z * (1 + z ^ 2 / ν) ^ (-((ν + 3) / 2)) :=
    mul_pos (mul_pos (mul_pos (studentT_const_pos hν) (div_pos (by linarith) hν)) hz)
      (Real.rpow_pos_of_pos (one_add_sq_div_pos hν z) _)
  linarith

/-- Student-$t_\nu$ (`0 < ν`) satisfies Assumption 4.2 (`IsSymmUnimodalKernel`). -/
theorem isSymmUnimodalKernel_studentT {ν : ℝ} (hν : 0 < ν) :
    IsSymmUnimodalKernel (studentTPDFReal ν) :=
  symmUnimodal_of_deriv_neg (studentTPDFReal_neg ν) (fun _ hz ↦ deriv_studentTPDFReal_neg hν hz)
    (by
      rw [show studentTPDFReal ν = fun t ↦
          Real.Gamma ((ν + 1) / 2) / (Real.sqrt (ν * Real.pi) * Real.Gamma (ν / 2)) *
            (1 + t ^ 2 / ν) ^ (-((ν + 1) / 2)) from funext (studentTPDFReal_of_pos hν)]
      have hbase : Tendsto (fun t : ℝ ↦ 1 + t ^ 2 / ν) atTop atTop :=
        tendsto_atTop_add_const_left atTop 1
          ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const hν)
      simpa using ((tendsto_rpow_neg_atTop (show 0 < (ν + 1) / 2 by linarith)).comp
        hbase).const_mul _)

/-- Student-$t_\nu$ (`0 < ν`) is strictly positive and strictly decreasing on `[0, ∞)`. -/
theorem isStrictPosDecreasingKernel_studentT {ν : ℝ} (hν : 0 < ν) :
    IsStrictPosDecreasingKernel (studentTPDFReal ν) :=
  strictPosDecreasing_of_deriv_neg (studentTPDFReal_pos hν)
    (by
      rw [show studentTPDFReal ν = fun t ↦
          Real.Gamma ((ν + 1) / 2) / (Real.sqrt (ν * Real.pi) * Real.Gamma (ν / 2)) *
            (1 + t ^ 2 / ν) ^ (-((ν + 1) / 2)) from funext (studentTPDFReal_of_pos hν)]
      exact continuous_const.mul (Continuous.rpow_const (by fun_prop)
        fun z ↦ Or.inl (one_add_sq_div_pos hν z).ne'))
    (fun _ hz ↦ deriv_studentTPDFReal_neg hν hz)

/-- Standard Cauchy (`cauchyPDFReal 0 1 = studentTPDFReal 1`) satisfies Assumption 4.1 with
`I = 1 / 2` and `K = 3√3 / (2π)`. -/
theorem isFisherRegularKernel_cauchy :
    IsFisherRegularKernel (cauchyPDFReal 0 1) (1 / 2) cauchyK := by
  rw [show cauchyPDFReal 0 1 = studentTPDFReal 1 from funext fun x ↦ (studentTPDFReal_one x).symm,
    ← studentTK_one]
  convert isFisherRegularKernel_studentT (ν := 1) zero_lt_one using 1; norm_num

/-- Standard Cauchy satisfies Assumption 4.2 (`IsSymmUnimodalKernel`). -/
theorem isSymmUnimodalKernel_cauchy : IsSymmUnimodalKernel (cauchyPDFReal 0 1) := by
  rw [show cauchyPDFReal 0 1 = studentTPDFReal 1 from funext fun x ↦ (studentTPDFReal_one x).symm]
  exact isSymmUnimodalKernel_studentT zero_lt_one

/-- Standard Cauchy is strictly positive and strictly decreasing on `[0, ∞)`. -/
theorem isStrictPosDecreasingKernel_cauchy : IsStrictPosDecreasingKernel (cauchyPDFReal 0 1) := by
  rw [show cauchyPDFReal 0 1 = studentTPDFReal 1 from funext fun x ↦ (studentTPDFReal_one x).symm]
  exact isStrictPosDecreasingKernel_studentT zero_lt_one

/-- Student-$t_3$ satisfies Assumption 4.1 with `I = 2 / 3`. -/
theorem isFisherRegularKernel_studentT_three :
    IsFisherRegularKernel (studentTPDFReal 3) (2 / 3) (studentTK 3) := by
  convert isFisherRegularKernel_studentT (ν := 3) (by norm_num) using 1; norm_num

/-- Student-$t_{10}$ satisfies Assumption 4.1 with `I = 11 / 13`. -/
theorem isFisherRegularKernel_studentT_ten :
    IsFisherRegularKernel (studentTPDFReal 10) (11 / 13) (studentTK 10) := by
  convert isFisherRegularKernel_studentT (ν := 10) (by norm_num) using 1; norm_num

end StudentTAndCauchyKernel

/-! ### Generalized Normal Kernel -/

section GeneralizedNormalKernel

/-- Fisher information `I(β) = β(β - 1) Γ((β - 1) / β) / Γ(1 / β)` for the standard
generalized Gaussian kernel with shape `β ≥ 2`. -/
noncomputable def generalizedNormalI (β : ℝ) : ℝ :=
  β * (β - 1) * Real.Gamma ((β - 1) / β) / Real.Gamma β⁻¹

lemma generalizedNormalI_def :
    generalizedNormalI = fun β ↦ β * (β - 1) * Real.Gamma ((β - 1) / β) / Real.Gamma β⁻¹ := by
  rfl

/-- Curvature variation constant `K(β) = ∫ |p_β''|` for the standard generalized Gaussian kernel
with shape `β ≥ 2`. -/
noncomputable def generalizedNormalK (β : ℝ) : ℝ :=
  2 * β ^ 2 / Real.Gamma β⁻¹ * ((β - 1) / β) ^ ((β - 1) / β) * Real.exp (-((β - 1) / β))

lemma generalizedNormalK_def : generalizedNormalK = fun β ↦
    2 * β ^ 2 / Real.Gamma β⁻¹ * ((β - 1) / β) ^ ((β - 1) / β) * Real.exp (-((β - 1) / β)) := by
  rfl

private lemma hasDerivAt_abs_rpow_ge_two {β : ℝ} (hβ : 2 ≤ β) (z : ℝ) :
    HasDerivAt (fun t : ℝ ↦ |t| ^ β) (β * z * |z| ^ (β - 2)) z := by
  have hpos : ∀ {x : ℝ}, 0 < x → HasDerivAt (fun t : ℝ ↦ |t| ^ β) (β * x * |x| ^ (β - 2)) x := by
    intro x hx
    have hev : (fun t : ℝ ↦ |t| ^ β) =ᶠ[𝓝 x] (fun t : ℝ ↦ t ^ β) := by
      filter_upwards [lt_mem_nhds hx] with t ht; rw [abs_of_pos ht]
    refine (((hasDerivAt_id' x).rpow_const (p := β) (Or.inl hx.ne')).congr_of_eventuallyEq
      hev).congr_deriv ?_
    rw [abs_of_pos hx, show x ^ (β - 1) = x * x ^ (β - 2) by
      rw [← Real.rpow_one_add' hx.le (by linarith)]; congr 1; ring]; ring
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · have h := (hpos (neg_pos.mpr hz)).comp z (hasDerivAt_neg z)
    exact (by simpa [Function.comp_def, abs_neg] using h :
      HasDerivAt (fun t : ℝ ↦ |t| ^ β) (β * (-z) * |-z| ^ (β - 2) * (-1)) z).congr_deriv
      (by rw [abs_neg]; ring)
  · rw [mul_zero, zero_mul, hasDerivAt_iff_tendsto_slope_zero]
    have hcont : ContinuousAt (fun t : ℝ ↦ t * |t| ^ (β - 2)) 0 := by
      rcases eq_or_lt_of_le hβ with rfl | hgt
      · simp only [sub_self, Real.rpow_zero, mul_one]; exact continuousAt_id
      · exact continuousAt_id.mul (continuous_abs.continuousAt.rpow_const (Or.inr (by linarith)))
    refine (by simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds :
        Tendsto (fun t : ℝ ↦ t * |t| ^ (β - 2)) (𝓝[≠] 0) (𝓝 0)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [zero_add, abs_zero, Real.zero_rpow (by linarith), sub_zero, smul_eq_mul,
      show |t| ^ β = |t| ^ (2 : ℝ) * |t| ^ (β - 2) by
        rw [← Real.rpow_add (abs_pos.mpr ht)]; congr 1; ring,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]; field_simp [ht]
  · exact hpos hz

private lemma hasDerivAt_deriv_abs_rpow_ge_two {β : ℝ} (hβ : 2 ≤ β) (z : ℝ) :
    HasDerivAt (fun t : ℝ ↦ β * t * |t| ^ (β - 2)) (β * (β - 1) * |z| ^ (β - 2)) z := by
  rcases eq_or_lt_of_le hβ with rfl | hgt
  · simp only [sub_self, Real.rpow_zero, mul_one]
    exact ((hasDerivAt_id' z).const_mul (2 : ℝ)).congr_deriv (by norm_num)
  · have hpos : ∀ {x : ℝ}, 0 < x →
        HasDerivAt (fun t : ℝ ↦ β * t * |t| ^ (β - 2)) (β * (β - 1) * |x| ^ (β - 2)) x := by
      intro x hx
      have hev : (fun t : ℝ ↦ β * t * |t| ^ (β - 2)) =ᶠ[𝓝 x]
          (fun t : ℝ ↦ β * t * t ^ (β - 2)) := by
        filter_upwards [lt_mem_nhds hx] with t ht; rw [abs_of_pos ht]
      refine ((((hasDerivAt_id' x).const_mul β).fun_mul
        ((hasDerivAt_id' x).rpow_const (p := β - 2) (Or.inl hx.ne'))).congr_of_eventuallyEq
        hev).congr_deriv ?_
      rw [abs_of_pos hx, show x ^ (β - 2) = x * x ^ (β - 2 - 1) by
        rw [← Real.rpow_one_add' hx.le (by linarith)]; congr 1; ring]; ring
    rcases lt_trichotomy z 0 with hz | rfl | hz
    · have h := ((hpos (neg_pos.mpr hz)).comp z (hasDerivAt_neg z)).fun_neg
      exact (by simpa [Function.comp_def, abs_neg] using h :
        HasDerivAt (fun t : ℝ ↦ β * t * |t| ^ (β - 2))
          (-(β * (β - 1) * |-z| ^ (β - 2) * (-1))) z).congr_deriv (by rw [abs_neg]; ring)
    · rw [abs_zero, Real.zero_rpow (by linarith), mul_zero, hasDerivAt_iff_tendsto_slope_zero]
      have hcont : ContinuousAt (fun t : ℝ ↦ β * |t| ^ (β - 2)) 0 :=
        continuousAt_const.mul (continuous_abs.continuousAt.rpow_const (Or.inr (by linarith)))
      refine (by simpa [Real.zero_rpow (by linarith : β - 2 ≠ 0)] using
          hcont.tendsto.mono_left nhdsWithin_le_nhds :
          Tendsto (fun t : ℝ ↦ β * |t| ^ (β - 2)) (𝓝[≠] 0) (𝓝 0)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have hne : t ≠ 0 := ht
      simp only [zero_add, mul_zero, zero_mul, sub_zero, smul_eq_mul]; field_simp [hne]
    · exact hpos hz

private lemma generalizedNormalPDFReal_std_eq {β : ℝ} (hβ : 0 < β) (z : ℝ) :
    generalizedNormalPDFReal 0 1 β z = β / (2 * Real.Gamma β⁻¹) * Real.exp (-|z| ^ β) := by
  simpa using generalizedNormalPDFReal_of_pos zero_lt_one hβ 0 z

private lemma hasDerivAt_generalizedNormalPDFReal {β : ℝ} (hβ : 2 ≤ β) (z : ℝ) :
    HasDerivAt (generalizedNormalPDFReal 0 1 β)
      (-(β / (2 * Real.Gamma β⁻¹)) * β * z * |z| ^ (β - 2) * Real.exp (-|z| ^ β)) z := by
  rw [show generalizedNormalPDFReal 0 1 β =
      fun t ↦ β / (2 * Real.Gamma β⁻¹) * Real.exp (-|t| ^ β) from
    funext (generalizedNormalPDFReal_std_eq (by linarith))]
  exact (((hasDerivAt_abs_rpow_ge_two hβ z).fun_neg.exp).const_mul
    (β / (2 * Real.Gamma β⁻¹))).congr_deriv (by ring)

private lemma hasDerivAt_deriv_generalizedNormalPDFReal {β : ℝ} (hβ : 2 ≤ β) (z : ℝ) :
    HasDerivAt
      (fun t ↦ -(β / (2 * Real.Gamma β⁻¹)) * β * t * |t| ^ (β - 2) * Real.exp (-|t| ^ β))
      ((β / (2 * Real.Gamma β⁻¹)) * β * |z| ^ (β - 2) *
        (β * |z| ^ β - (β - 1)) * Real.exp (-|z| ^ β)) z := by
  set c := β / (2 * Real.Gamma β⁻¹)
  rw [show (fun t : ℝ ↦ -c * β * t * |t| ^ (β - 2) * Real.exp (-|t| ^ β)) =
      fun t : ℝ ↦ -c * ((β * t * |t| ^ (β - 2)) * Real.exp (-|t| ^ β)) from
    funext fun _ ↦ by ring]
  refine (((hasDerivAt_deriv_abs_rpow_ge_two hβ z).fun_mul
    (hasDerivAt_abs_rpow_ge_two hβ z).fun_neg.exp).const_mul (-c)).congr_deriv ?_
  have hpow : z * |z| ^ (β - 2) * (z * |z| ^ (β - 2)) = |z| ^ (β - 2) * |z| ^ β := by
    by_cases hz : z = 0
    · subst hz; simp [Real.zero_rpow (by linarith : β ≠ 0)]
    · have hsq : z * z = |z| ^ (2 : ℝ) := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs, sq]
      calc z * |z| ^ (β - 2) * (z * |z| ^ (β - 2))
          = |z| ^ (β - 2) * (|z| ^ (2 : ℝ) * |z| ^ (β - 2)) := by rw [← hsq]; ring
        _ = |z| ^ (β - 2) * |z| ^ β := by
              rw [← Real.rpow_add (abs_pos.mpr hz)]; congr 2; ring
  rw [show β * z * |z| ^ (β - 2) * (Real.exp (-|z| ^ β) * -(β * z * |z| ^ (β - 2))) =
      -(β ^ 2 * Real.exp (-|z| ^ β) * (z * |z| ^ (β - 2) * (z * |z| ^ (β - 2)))) by ring, hpow]
  ring

/-- Standard generalized Gaussian (`2 ≤ β`) satisfies Assumption 4.1 (`IsFisherRegularKernel`)
with `I = generalizedNormalI β` and `K = generalizedNormalK β`. -/
theorem isFisherRegularKernel_generalizedNormal {β : ℝ} (hβ : 2 ≤ β) :
    IsFisherRegularKernel (generalizedNormalPDFReal 0 1 β)
      (generalizedNormalI β) (generalizedNormalK β) := by
  rw [isFisherRegularKernel_iff]
  have hβ_pos : 0 < β := by linarith
  have hβ_sub : 0 < β - 1 := by linarith
  have hG_pos : 0 < Real.Gamma β⁻¹ := Real.Gamma_pos_of_pos (inv_pos.mpr hβ_pos)
  set c := β / (2 * Real.Gamma β⁻¹)
  have hc_pos : 0 < c := by positivity
  have hcont_rpow : Continuous (fun z : ℝ ↦ |z| ^ (β - 2)) := by
    rcases eq_or_lt_of_le hβ with rfl | hgt
    · simp only [sub_self, Real.rpow_zero]; exact continuous_const
    · exact continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)
  have hcont_rpowβ : Continuous (fun z : ℝ ↦ |z| ^ β) :=
    continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)
  have hC2 : ContDiff ℝ 2 (generalizedNormalPDFReal 0 1 β) :=
    contDiff_two_of_hasDerivAt (hasDerivAt_generalizedNormalPDFReal hβ)
      (hasDerivAt_deriv_generalizedNormalPDFReal hβ)
      (((continuous_const.mul hcont_rpow).mul
        ((continuous_const.mul hcont_rpowβ).sub continuous_const)).mul
        (Real.continuous_exp.comp hcont_rpowβ.neg))
  have hscore_eq : (fun z : ℝ ↦ (deriv (generalizedNormalPDFReal 0 1 β) z) ^ 2 /
      generalizedNormalPDFReal 0 1 β z) =
      fun z : ℝ ↦ (c * β ^ 2) * (|z| ^ (2 * β - 2) * Real.exp (-|z| ^ β)) := by
    ext z
    rw [(hasDerivAt_generalizedNormalPDFReal hβ z).deriv,
      generalizedNormalPDFReal_std_eq hβ_pos z]
    have hpow_eq : (z * |z| ^ (β - 2)) ^ 2 = |z| ^ (2 * β - 2) := by
      by_cases hz : z = 0
      · subst hz; simp [Real.zero_rpow (by linarith : 2 * β - 2 ≠ 0)]
      · rw [mul_pow, ← sq_abs z, ← Real.rpow_natCast |z| 2,
          ← Real.rpow_natCast (|z| ^ (β - 2)) 2, ← Real.rpow_mul (abs_pos.mpr hz).le,
          ← Real.rpow_add (abs_pos.mpr hz)]; congr 1; push_cast; ring
    calc (-c * β * z * |z| ^ (β - 2) * Real.exp (-|z| ^ β)) ^ 2 / (c * Real.exp (-|z| ^ β))
        = (c * β ^ 2) * ((z * |z| ^ (β - 2)) ^ 2 * Real.exp (-|z| ^ β)) := by
          field_simp [hc_pos.ne', (Real.exp_pos _).ne']
      _ = (c * β ^ 2) * (|z| ^ (2 * β - 2) * Real.exp (-|z| ^ β)) := by rw [hpow_eq]
  have hint_raw : Integrable (fun z : ℝ ↦ |z| ^ (2 * β - 2) * Real.exp (-|z| ^ β)) volume :=
    (TauCeti.integrable_abs_rpow_mul_exp_neg_abs_rpow_iff hβ_pos).mpr (by linarith)
  have hval_score : ∫ z : ℝ, (deriv (generalizedNormalPDFReal 0 1 β) z) ^ 2 /
      generalizedNormalPDFReal 0 1 β z = generalizedNormalI β := by
    rw [hscore_eq, integral_const_mul,
      TauCeti.integral_abs_rpow_mul_exp_neg_abs_rpow hβ_pos (by linarith), generalizedNormalI_def,
      show (2 * β - 2 + 1) / β = (β - 1) / β + 1 by field_simp [hβ_pos.ne']; ring,
      Real.Gamma_add_one (div_ne_zero hβ_sub.ne' hβ_pos.ne')]
    simp only [c]; field_simp [hβ_pos.ne', hG_pos.ne']
  set r : ℝ := (β - 1) / β; have hr_pos : 0 < r := div_pos hβ_sub hβ_pos
  set a : ℝ := r ^ β⁻¹; have ha_pos : 0 < a := Real.rpow_pos_of_pos hr_pos _
  have ha_pow : a ^ β = r := by
    simp only [a]; rw [← Real.rpow_mul hr_pos.le, inv_mul_cancel₀ hβ_pos.ne', Real.rpow_one]
  have h2eq := iteratedDeriv_two_eq (hasDerivAt_generalizedNormalPDFReal hβ)
    (hasDerivAt_deriv_generalizedNormalPDFReal hβ)
  have htend' : Tendsto (deriv (generalizedNormalPDFReal 0 1 β)) atTop (𝓝 0) := by
    rw [show deriv (generalizedNormalPDFReal 0 1 β) = fun t ↦
        -(c * β) * (t * |t| ^ (β - 2) * Real.exp (-|t| ^ β)) from
      funext fun t ↦ by rw [(hasDerivAt_generalizedNormalPDFReal hβ t).deriv]; ring]
    have hlim : Tendsto (fun t : ℝ ↦ t * |t| ^ (β - 2) * Real.exp (-|t| ^ β)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun t : ℝ ↦ t ^ β * Real.exp (-(t ^ β))) ?_
        ((by simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1 :
          Tendsto (fun u : ℝ ↦ u * Real.exp (-u)) atTop (𝓝 0)).comp (tendsto_rpow_atTop hβ_pos))
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      have ht0 : 0 < t := by linarith
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_nonneg ht0.le,
        show t * t ^ (β - 2) = t ^ (β - 1) by
          rw [← Real.rpow_one_add' ht0.le (by linarith)]; congr 1; ring]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le ht (by linarith))
        (Real.exp_pos _).le
    simpa using hlim.const_mul (-(c * β))
  have hr_mul : β * r = β - 1 := by simp only [r]; field_simp [hβ_pos.ne']
  have hKpair := integrable_and_integral_abs_iteratedDeriv_two_of_even ha_pos hC2
    (fun z ↦ by simp [generalizedNormalPDFReal_std_eq hβ_pos])
    (fun z hz ↦ by
      rw [h2eq, abs_of_pos hz.1]; have hz0 : 0 < z := hz.1
      have hfac := mul_lt_mul_of_pos_left
        (show z ^ β < r by rw [← ha_pow]; exact Real.rpow_lt_rpow hz0.le hz.2 hβ_pos) hβ_pos
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)) (Real.exp_pos _).le)
    (fun z hz ↦ by
      rw [h2eq, abs_of_pos (lt_trans ha_pos hz.out)]; have hz0 : 0 < z := lt_trans ha_pos hz.out
      have hfac := mul_lt_mul_of_pos_left
        (show r < z ^ β by rw [← ha_pow]; exact Real.rpow_lt_rpow ha_pos.le hz.out hβ_pos) hβ_pos
      exact mul_nonneg (mul_nonneg (by positivity) (by linarith)) (Real.exp_pos _).le) htend'
  have hKeq : -4 * deriv (generalizedNormalPDFReal 0 1 β) a = generalizedNormalK β := by
    rw [(hasDerivAt_generalizedNormalPDFReal hβ a).deriv, abs_of_pos ha_pos, ha_pow,
      generalizedNormalK_def]
    have ha_mul : a * a ^ (β - 2) = r ^ r := by
      rw [show a * a ^ (β - 2) = a ^ (β - 1) by
        rw [← Real.rpow_one_add' ha_pos.le (by linarith)]; congr 1; ring]
      simp only [a, r]; rw [← Real.rpow_mul hr_pos.le]; congr 1; ring
    calc -4 * (-c * β * a * a ^ (β - 2) * Real.exp (-r))
        = (4 * c * β) * (a * a ^ (β - 2)) * Real.exp (-r) := by ring
      _ = 2 * β ^ 2 / Real.Gamma β⁻¹ * r ^ r * Real.exp (-r) := by
          rw [ha_mul]; simp only [c]; field_simp [hG_pos.ne']; ring
  have hG1 : 0 < Real.Gamma ((β - 1) / β) := Real.Gamma_pos_of_pos hr_pos
  have hr_rpow_pos : 0 < ((β - 1) / β) ^ ((β - 1) / β) := Real.rpow_pos_of_pos hr_pos _
  have hmass : ∫ z : ℝ, generalizedNormalPDFReal 0 1 β z = 1 := by
    rw [show generalizedNormalPDFReal 0 1 β =
        fun z ↦ β / (2 * Real.Gamma β⁻¹) * (|z| ^ (0 : ℝ) * Real.exp (-|z| ^ β)) from
      funext fun z ↦ by simp [generalizedNormalPDFReal_std_eq hβ_pos z]]
    rw [integral_const_mul,
      TauCeti.integral_abs_rpow_mul_exp_neg_abs_rpow hβ_pos (by norm_num : (-1 : ℝ) < 0)]
    simp only [zero_add, one_div]
    field_simp [hβ_pos.ne', hG_pos.ne']
  refine ⟨hC2, generalizedNormalPDFReal_nonneg 0 1 β, integrable_generalizedNormalPDFReal 0 1 β,
    hmass, by rw [generalizedNormalI_def]; positivity,
    by rw [hscore_eq]; exact hint_raw.const_mul _,
    hval_score, by rw [generalizedNormalK_def]; positivity, hKpair.1, hKpair.2.trans hKeq⟩

private lemma deriv_generalizedNormalPDFReal_neg {β z : ℝ} (hβ : 2 ≤ β) (hz : 0 < z) :
    deriv (generalizedNormalPDFReal 0 1 β) z < 0 := by
  have hβ_pos : 0 < β := by linarith
  have hG_pos : 0 < Real.Gamma β⁻¹ := Real.Gamma_pos_of_pos (inv_pos.mpr hβ_pos)
  have habs : 0 < |z| := abs_pos.mpr hz.ne'
  rw [(hasDerivAt_generalizedNormalPDFReal hβ z).deriv]
  have hpos :
      0 < β / (2 * Real.Gamma β⁻¹) * β * z * |z| ^ (β - 2) * Real.exp (-|z| ^ β) := by
    positivity
  linarith

/-- Standard generalized Gaussian (`2 ≤ β`) satisfies Assumption 4.2 (`IsSymmUnimodalKernel`). -/
theorem isSymmUnimodalKernel_generalizedNormal {β : ℝ} (hβ : 2 ≤ β) :
    IsSymmUnimodalKernel (generalizedNormalPDFReal 0 1 β) := by
  have hβ_pos : 0 < β := by linarith
  refine symmUnimodal_of_deriv_neg (fun z ↦ by simp [generalizedNormalPDFReal_std_eq hβ_pos])
    (fun _ hz ↦ deriv_generalizedNormalPDFReal_neg hβ hz) ?_
  rw [show generalizedNormalPDFReal 0 1 β =
      fun t ↦ β / (2 * Real.Gamma β⁻¹) * Real.exp (-|t| ^ β) from
    funext (generalizedNormalPDFReal_std_eq hβ_pos)]
  have hpow' : Tendsto (fun t : ℝ ↦ |t| ^ β) atTop atTop :=
    (tendsto_rpow_atTop hβ_pos).congr'
      (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; rw [abs_of_nonneg ht])
  simpa using (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hpow')).const_mul _

/-- Standard generalized Gaussian (`2 ≤ β`) is strictly positive and strictly decreasing on
`[0, ∞)`. -/
theorem isStrictPosDecreasingKernel_generalizedNormal {β : ℝ} (hβ : 2 ≤ β) :
    IsStrictPosDecreasingKernel (generalizedNormalPDFReal 0 1 β) :=
  strictPosDecreasing_of_deriv_neg (generalizedNormalPDFReal_pos zero_lt_one (by linarith) 0)
    (by
      rw [show generalizedNormalPDFReal 0 1 β =
          fun t ↦ β / (2 * Real.Gamma β⁻¹) * Real.exp (-|t| ^ β) from
        funext (generalizedNormalPDFReal_std_eq (by linarith))]
      exact continuous_const.mul
        (Real.continuous_exp.comp (continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)).neg))
    (fun _ hz ↦ deriv_generalizedNormalPDFReal_neg hβ hz)

/-- Table 1 generalized Gaussian (`β = 4`) satisfies Assumption 4.1 with
`I = 12 Γ(3 / 4) / Γ(1 / 4)`. -/
theorem isFisherRegularKernel_generalizedNormal_four :
    IsFisherRegularKernel (generalizedNormalPDFReal 0 1 4)
      (12 * Real.Gamma (3 / 4) / Real.Gamma (1 / 4)) (generalizedNormalK 4) := by
  convert isFisherRegularKernel_generalizedNormal (β := 4) (by norm_num) using 1
  rw [generalizedNormalI_def]; norm_num

/-- Table 1 generalized Gaussian (`β = 4`) satisfies Assumption 4.2. -/
theorem isSymmUnimodalKernel_generalizedNormal_four :
    IsSymmUnimodalKernel (generalizedNormalPDFReal 0 1 4) :=
  isSymmUnimodalKernel_generalizedNormal (by norm_num)

/-- Table 1 generalized Gaussian (`β = 4`) is strictly positive and strictly decreasing on
`[0, ∞)`. -/
theorem isStrictPosDecreasingKernel_generalizedNormal_four :
    IsStrictPosDecreasingKernel (generalizedNormalPDFReal 0 1 4) :=
  isStrictPosDecreasingKernel_generalizedNormal (by norm_num)

end GeneralizedNormalKernel

end Papers.arxiv_2605_27316
