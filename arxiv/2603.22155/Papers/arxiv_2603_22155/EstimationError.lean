module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhankun Luo, M. Berk Sahin, Antesh
   Upadhyay, Behzad Sharif, Abolfazl Hashemi, "RAMPAGE: RAndomized Mid-Point for debiAsed
   Gradient Extrapolation", arXiv:2603.22155 (v2), https://arxiv.org/abs/2603.22155. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_22155.GeneralizedLipschitzAndGap
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Positivity

/-!
# Estimation Error Analysis of EG, RAMPAGE, and RAMPAGE+

Formalization of Section 1.2 (`prop:estimation_error1`, `arXiv.tex` lines 161–176) and
Appendix C (`app:variance`, `prop:estimation_error`, `arXiv.tex` lines 514–576) of
`arXiv:2603.22155v2`, including unbiasedness of `rampageField` and `rampagePlusField`,
polynomial moment evaluations over `Unif([0, 1])`, the `O(η³)` bias and `(1/36) η⁴ ‖D²F[F,F]‖²`
MSE of EG, the `C³` 2nd-order RAMPAGE variance approximant matching `arXiv.tex` line 522, the
repaired `C⁴` `O(η⁵)` RAMPAGE variance formula including the third-derivative cross term
`+(2/5) ⟪J₁, D³F[F,F,F]⟫ η⁴`, and the `C³` `O(η⁵)` variance reduction `(1/45) η⁴ ‖D²F[F,F]‖²`
of RAMPAGE+.

## Main declarations

- `rampageField_integral_eq`, `rampagePlusField_integral_eq`: exact unbiasedness for `I_γ`.
- `prop_estimation_error_eg`, `prop_estimation_error_eg_mse`: EG bias `-(1/6) η² H₂ + O(η³)`,
  zero variance, and `(1/36) η⁴ ‖H₂‖² + O(η⁵)` mean-squared error.
- `prop_estimation_error_rampage_c3`: `C³` 2nd-order error bound and quadratic `L²` norm.
- `prop_estimation_error_rampage_c4`: repaired `C⁴` `O(η⁵)` RAMPAGE variance formula.
- `prop_estimation_error_rampage_plus`: `C³` `O(η⁵)` RAMPAGE+ variance formula.

## Source correspondence

Read against `arXiv.tex` (`arXiv:2603.22155v2`):
- Unbiasedness (Section 1.2, lines 162–171; Appendix C, lines 542 and 567):
  `rampageField_integral_eq`, `rampagePlusField_integral_eq`.
- Proposition 1 (`prop:estimation_error1`, Section 1.2, lines 173–175):
  `prop_estimation_error_eg_mse`, `prop_estimation_error_rampage_plus`.
- Proposition 3 (`prop:estimation_error`, `eq:error_comparison`, Appendix C, lines 517–576):
  `prop_estimation_error_eg`, `prop_estimation_error_rampage_c3`,
  `prop_estimation_error_rampage_c4`, `prop_estimation_error_rampage_plus`.

## Source divergence note

- Proposition 3 (`prop:estimation_error`, `eq:error_comparison` at `arXiv.tex` line 522 and proof
  lines 551, 564): the `O(η²)` expansion at line 544 omits the `O(η³)` third-derivative term
  `η³ (1/3 - 4/3 u³) D³F(θ)[F, F, F]`, which pairs with `η (1 - 2u) J₁` to contribute
  `+(2/5) η⁴ ⟪J₁, D³F[F, F, F]⟫` in `prop_estimation_error_rampage_c4`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2603_22155

section Moments

private lemma integral_poly6 (a₀ a₁ a₂ a₃ a₄ a₅ a₆ : ℝ) :
    ∫ s in (0 : ℝ)..1,
        a₀ + a₁ * s + a₂ * s ^ 2 + a₃ * s ^ 3 + a₄ * s ^ 4 + a₅ * s ^ 5 + a₆ * s ^ 6 =
      a₀ + a₁ / 2 + a₂ / 3 + a₃ / 4 + a₄ / 5 + a₅ / 6 + a₆ / 7 := by
  have i0 : IntervalIntegrable (fun _ : ℝ ↦ a₀) volume 0 1 := intervalIntegrable_const
  have i1 : IntervalIntegrable (fun s : ℝ ↦ a₁ * s) volume 0 1 :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 1
  have i2 : IntervalIntegrable (fun s : ℝ ↦ a₂ * s ^ 2) volume 0 1 :=
    (continuous_const.mul (continuous_pow 2)).intervalIntegrable 0 1
  have i3 : IntervalIntegrable (fun s : ℝ ↦ a₃ * s ^ 3) volume 0 1 :=
    (continuous_const.mul (continuous_pow 3)).intervalIntegrable 0 1
  have i4 : IntervalIntegrable (fun s : ℝ ↦ a₄ * s ^ 4) volume 0 1 :=
    (continuous_const.mul (continuous_pow 4)).intervalIntegrable 0 1
  have i5 : IntervalIntegrable (fun s : ℝ ↦ a₅ * s ^ 5) volume 0 1 :=
    (continuous_const.mul (continuous_pow 5)).intervalIntegrable 0 1
  have i6 : IntervalIntegrable (fun s : ℝ ↦ a₆ * s ^ 6) volume 0 1 :=
    (continuous_const.mul (continuous_pow 6)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add (((((i0.add i1).add i2).add i3).add i4).add i5) i6,
    intervalIntegral.integral_add ((((i0.add i1).add i2).add i3).add i4) i5,
    intervalIntegral.integral_add (((i0.add i1).add i2).add i3) i4,
    intervalIntegral.integral_add ((i0.add i1).add i2) i3,
    intervalIntegral.integral_add (i0.add i1) i2,
    intervalIntegral.integral_add i0 i1,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_id, integral_pow, integral_pow,
    integral_pow, integral_pow, integral_pow]
  ring

private lemma integral_poly_moment_one_sub_two_sq :
    ∫ s in (0 : ℝ)..1, (1 - 2 * s) ^ 2 = 1 / 3 := by
  have heq : (fun s : ℝ ↦ (1 - 2 * s) ^ 2) =
      fun s ↦ 1 + (-4) * s + 4 * s ^ 2 + 0 * s ^ 3 + 0 * s ^ 4 + 0 * s ^ 5 + 0 * s ^ 6 := by
    funext s; ring
  rw [heq, integral_poly6]
  norm_num

private lemma integral_poly_moment_cross :
    ∫ s in (0 : ℝ)..1, (1 - 2 * s) * (s ^ 2 - 1 / 3) = -(1 / 6 : ℝ) := by
  have heq : (fun s : ℝ ↦ (1 - 2 * s) * (s ^ 2 - 1 / 3)) =
      fun s ↦ -(1 / 3) + (2 / 3) * s + 1 * s ^ 2 + (-2) * s ^ 3 +
        0 * s ^ 4 + 0 * s ^ 5 + 0 * s ^ 6 := by
    funext s; ring
  rw [heq, integral_poly6]
  norm_num

private lemma integral_poly_moment_quad_sq :
    ∫ s in (0 : ℝ)..1, (s ^ 2 - 1 / 3) ^ 2 = 4 / 45 := by
  have heq : (fun s : ℝ ↦ (s ^ 2 - 1 / 3) ^ 2) =
      fun s ↦ 1 / 9 + 0 * s + -(2 / 3) * s ^ 2 + 0 * s ^ 3 +
        1 * s ^ 4 + 0 * s ^ 5 + 0 * s ^ 6 := by
    funext s; ring
  rw [heq, integral_poly6]
  norm_num

private lemma integral_poly_moment_lin_cubic :
    ∫ s in (0 : ℝ)..1, (1 - 2 * s) * (1 / 3 - 4 / 3 * s ^ 3) = 1 / 5 := by
  have heq : (fun s : ℝ ↦ (1 - 2 * s) * (1 / 3 - 4 / 3 * s ^ 3)) =
      fun s ↦ 1 / 3 + -(2 / 3) * s + 0 * s ^ 2 + -(4 / 3) * s ^ 3 +
        (8 / 3) * s ^ 4 + 0 * s ^ 5 + 0 * s ^ 6 := by
    funext s; ring
  rw [heq, integral_poly6]
  norm_num

private lemma integral_poly_moment_antithetic_sq :
    ∫ s in (0 : ℝ)..1, (2 * s ^ 2 - 2 * s + 1 / 3) ^ 2 = 1 / 45 := by
  have heq : (fun s : ℝ ↦ (2 * s ^ 2 - 2 * s + 1 / 3) ^ 2) =
      fun s ↦ 1 / 9 + -(4 / 3) * s + (16 / 3) * s ^ 2 + (-8) * s ^ 3 +
        4 * s ^ 4 + 0 * s ^ 5 + 0 * s ^ 6 := by
    funext s; ring
  rw [heq, integral_poly6]
  norm_num

private lemma integral_poly_moment_quad_cubic :
    ∫ s in (0 : ℝ)..1, (s ^ 2 - 1 / 3) * (1 / 3 - 4 / 3 * s ^ 3) = -(1 / 9 : ℝ) := by
  have heq : (fun s : ℝ ↦ (s ^ 2 - 1 / 3) * (1 / 3 - 4 / 3 * s ^ 3)) =
      fun s ↦ -(1 / 9) + 0 * s + (1 / 3) * s ^ 2 + (4 / 9) * s ^ 3 +
        0 * s ^ 4 + -(4 / 3) * s ^ 5 + 0 * s ^ 6 := by
    funext s; ring
  rw [heq, integral_poly6]
  norm_num

private lemma integral_poly_moment_cubic_sq :
    ∫ s in (0 : ℝ)..1, (1 / 3 - 4 / 3 * s ^ 3) ^ 2 = 1 / 7 := by
  have heq : (fun s : ℝ ↦ (1 / 3 - 4 / 3 * s ^ 3) ^ 2) =
      fun s ↦ 1 / 9 + 0 * s + 0 * s ^ 2 + -(8 / 9) * s ^ 3 +
        0 * s ^ 4 + 0 * s ^ 5 + (16 / 9) * s ^ 6 := by
    funext s; ring
  rw [heq, integral_poly6]
  norm_num

end Moments

section TaylorHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma iteratedDeriv_comp_add_smul {m : ℕ} {F : E → E} (hF : ContDiff ℝ m F)
    (θ v : E) :
    ∀ n ≤ m, ∀ r : ℝ,
      iteratedDeriv n (fun t : ℝ ↦ F (θ + t • v)) r =
        iteratedFDeriv ℝ n F (θ + r • v) (fun _ : Fin n ↦ v)
  | 0, _, r => by simp [iteratedFDeriv_zero_apply]
  | n + 1, hn, r => by
    have ih : iteratedDeriv n (fun t : ℝ ↦ F (θ + t • v)) =
        fun t ↦ iteratedFDeriv ℝ n F (θ + t • v) (fun _ : Fin n ↦ v) :=
      funext (iteratedDeriv_comp_add_smul hF θ v n (Nat.le_of_succ_le hn))
    rw [iteratedDeriv_succ, ih]
    have hcd_n : ContDiff ℝ 1 (iteratedFDeriv ℝ n F) :=
      hF.iteratedFDeriv_right (m := 1) (by exact_mod_cast (by omega : 1 + n ≤ m))
    have hdiff_n : DifferentiableAt ℝ (iteratedFDeriv ℝ n F) (θ + r • v) :=
      (hcd_n.differentiable one_ne_zero) (θ + r • v)
    let ev : (E [×n]→L[ℝ] E) →L[ℝ] E :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin n ↦ E) E (fun _ ↦ v)
    have h1 : HasFDerivAt (fun y ↦ ev (iteratedFDeriv ℝ n F y))
        (ev.comp (fderiv ℝ (iteratedFDeriv ℝ n F) (θ + r • v))) (θ + r • v) :=
      ev.hasFDerivAt.comp (θ + r • v) hdiff_n.hasFDerivAt
    have h2 : HasDerivAt (fun t : ℝ ↦ θ + t • v) v r := by
      simpa using ((hasDerivAt_id r).smul_const v).const_add θ
    have h3 := h1.comp_hasDerivAt r h2
    have hcomp_deriv : HasDerivAt
        (fun t : ℝ ↦ iteratedFDeriv ℝ n F (θ + t • v) (fun _ : Fin n ↦ v))
        (fderiv ℝ (fun y ↦ iteratedFDeriv ℝ n F y (fun _ : Fin n ↦ v)) (θ + r • v) v) r := by
      refine h3.congr_deriv ?_
      change ((ev.comp (fderiv ℝ (iteratedFDeriv ℝ n F) (θ + r • v))) v) =
        fderiv ℝ (fun y ↦ ev (iteratedFDeriv ℝ n F y)) (θ + r • v) v
      rw [h1.fderiv]
    rw [hcomp_deriv.deriv]
    have hsucc := hdiff_n.iteratedFDeriv_succ_apply_left' (m := fun _ : Fin (n + 1) ↦ v)
    have htail : Fin.tail (fun _ : Fin (n + 1) ↦ v) = fun _ : Fin n ↦ v := rfl
    rw [htail] at hsucc
    exact hsucc.symm

private lemma iteratedDeriv_comp_sub_smul_zero {m : ℕ} {F : E → E} (hF : ContDiff ℝ m F)
    (θ v : E) {n : ℕ} (hn : n ≤ m) :
    iteratedDeriv n (fun r : ℝ ↦ F (θ - r • v)) 0 =
      (-1 : ℝ) ^ n • iteratedFDeriv ℝ n F θ (fun _ : Fin n ↦ v) := by
  have heq : (fun r : ℝ ↦ F (θ - r • v)) = fun r ↦ F (θ + (-r) • v) := by
    funext r; rw [neg_smul, sub_eq_add_neg]
  rw [heq, iteratedDeriv_comp_neg n (fun r : ℝ ↦ F (θ + r • v)) 0, neg_zero]
  rw [iteratedDeriv_comp_add_smul hF θ v n hn 0, zero_smul, add_zero]

private lemma taylor_two_sided_line {n : ℕ} {F : E → E}
    (hF : ContDiff ℝ (n + 1 : ℕ) F) (θ v : E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Icc (-1 : ℝ) 1,
      ‖F (θ - r • v) -
          ∑ k ∈ Finset.range (n + 1),
            (((Nat.factorial k : ℝ)⁻¹ * (-r) ^ k) •
              iteratedFDeriv ℝ k F θ (fun _ : Fin k ↦ v))‖ ≤
        C * |r| ^ (n + 1) := by
  let g : ℝ → E := fun r ↦ F (θ - r • v)
  let gNeg : ℝ → E := fun r ↦ g (-r)
  have hg_cd : ContDiff ℝ (n + 1 : ℕ) g :=
    hF.comp ((contDiff_const.sub (contDiff_id.smul contDiff_const)).of_le le_top)
  have hgNeg_cd : ContDiff ℝ (n + 1 : ℕ) gNeg := hg_cd.comp (contDiff_neg.of_le le_top)
  obtain ⟨C₁, hC₁⟩ := exists_taylor_mean_remainder_bound (a := (0 : ℝ)) (b := 1)
    (hg_cd.contDiffOn)
  obtain ⟨C₂, hC₂⟩ := exists_taylor_mean_remainder_bound (a := (0 : ℝ)) (b := 1)
    (hgNeg_cd.contDiffOn)
  refine ⟨max (max C₁ C₂) 0, le_max_right _ _, fun r hr ↦ ?_⟩
  have hpoly_g : ∀ x : ℝ,
      taylorWithinEval g n (Icc 0 1) 0 x =
        ∑ k ∈ Finset.range (n + 1),
          ((Nat.factorial k : ℝ)⁻¹ * (-x) ^ k) • iteratedFDeriv ℝ k F θ (fun _ : Fin k ↦ v) := by
    intro x
    rw [taylor_within_apply]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n + 1 := Nat.le_of_lt_succ ((Finset.mem_range.mp hk).trans_le (Nat.le_succ _))
    have hcd_k : ContDiffAt ℝ k g 0 := (hg_cd.of_le (by exact_mod_cast hk_le)).contDiffAt
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one) hcd_k
      (left_mem_Icc.mpr zero_le_one), sub_zero,
      iteratedDeriv_comp_sub_smul_zero hF θ v hk_le, smul_smul]
    congr 1
    rw [mul_assoc, ← mul_pow, mul_neg_one]
  have hpoly_gNeg : ∀ t : ℝ,
      taylorWithinEval gNeg n (Icc 0 1) 0 t =
        ∑ k ∈ Finset.range (n + 1),
          ((Nat.factorial k : ℝ)⁻¹ * (-(-t)) ^ k) •
            iteratedFDeriv ℝ k F θ (fun _ : Fin k ↦ v) := by
    intro t
    rw [taylor_within_apply]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n + 1 := Nat.le_of_lt_succ ((Finset.mem_range.mp hk).trans_le (Nat.le_succ _))
    have hcd_k : ContDiffAt ℝ k gNeg 0 := (hgNeg_cd.of_le (by exact_mod_cast hk_le)).contDiffAt
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one) hcd_k
      (left_mem_Icc.mpr zero_le_one), sub_zero]
    dsimp only [gNeg]
    rw [iteratedDeriv_comp_neg k g 0, neg_zero,
      iteratedDeriv_comp_sub_smul_zero hF θ v hk_le, smul_smul, smul_smul]
    congr 1
    have hid : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = (1 : ℝ) := by rw [← mul_pow]; norm_num
    rw [mul_assoc, hid, mul_one, neg_neg]
  rcases le_or_gt 0 r with hr_nn | hr_neg
  · have hb := hC₁ r ⟨hr_nn, hr.2⟩
    rw [hpoly_g r, sub_zero] at hb
    rw [abs_of_nonneg hr_nn]
    exact hb.trans (mul_le_mul_of_nonneg_right
      ((le_max_left C₁ C₂).trans (le_max_left _ 0)) (pow_nonneg hr_nn _))
  · have hb := hC₂ (-r) ⟨neg_nonneg.mpr hr_neg.le, neg_le.mpr hr.1⟩
    have hgNeg_eq : gNeg (-r) = F (θ - r • v) := by simp only [gNeg, g, neg_neg]
    rw [hgNeg_eq, hpoly_gNeg (-r), sub_zero, neg_neg] at hb
    rw [abs_of_neg hr_neg]
    exact hb.trans (mul_le_mul_of_nonneg_right
      ((le_max_right C₁ C₂).trans (le_max_left _ 0)) (pow_nonneg (neg_nonneg.mpr hr_neg.le) _))

private lemma taylor_sum_eval_two (F : E → E) (θ : E) (r : ℝ) :
    ∑ k ∈ Finset.range 3, (((Nat.factorial k : ℝ)⁻¹ * (-r) ^ k) •
        iteratedFDeriv ℝ k F θ (fun _ : Fin k ↦ F θ)) =
      F θ - r • (fderiv ℝ F θ (F θ)) +
        (r ^ 2 / 2) • iteratedFDeriv ℝ 2 F θ ![F θ, F θ] := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have ht0 : iteratedFDeriv ℝ 0 F θ (fun _ : Fin 0 ↦ F θ) = F θ := iteratedFDeriv_zero_apply _
  have ht1 : iteratedFDeriv ℝ 1 F θ (fun _ : Fin 1 ↦ F θ) = fderiv ℝ F θ (F θ) :=
    iteratedFDeriv_one_apply _
  have ht2 : iteratedFDeriv ℝ 2 F θ (fun _ : Fin 2 ↦ F θ) =
      iteratedFDeriv ℝ 2 F θ ![F θ, F θ] := by
    congr 1; ext i; fin_cases i <;> rfl
  rw [ht0, ht1, ht2]
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one, one_smul,
    Nat.factorial_one, pow_one, Nat.factorial_two, Nat.cast_ofNat]
  rw [one_mul, neg_smul, ← sub_eq_add_neg, neg_sq]
  congr 2
  ring

private lemma taylor_sum_eval_three (F : E → E) (θ : E) (r : ℝ) :
    ∑ k ∈ Finset.range 4, (((Nat.factorial k : ℝ)⁻¹ * (-r) ^ k) •
        iteratedFDeriv ℝ k F θ (fun _ : Fin k ↦ F θ)) =
      F θ - r • (fderiv ℝ F θ (F θ)) +
        (r ^ 2 / 2) • iteratedFDeriv ℝ 2 F θ ![F θ, F θ] -
        (r ^ 3 / 6) • iteratedFDeriv ℝ 3 F θ ![F θ, F θ, F θ] := by
  rw [Finset.sum_range_succ, taylor_sum_eval_two]
  have ht3 : iteratedFDeriv ℝ 3 F θ (fun _ : Fin 3 ↦ F θ) =
      iteratedFDeriv ℝ 3 F θ ![F θ, F θ, F θ] := by
    congr 1; ext i; fin_cases i <;> rfl
  have h3f : (Nat.factorial 3 : ℝ) = 6 := by norm_num
  have hterm : ((6 : ℝ)⁻¹ * (-r) ^ 3) • iteratedFDeriv ℝ 3 F θ ![F θ, F θ, F θ] =
      -((r ^ 3 / 6) • iteratedFDeriv ℝ 3 F θ ![F θ, F θ, F θ]) := by
    rw [← neg_smul]; congr 1; ring
  rw [ht3, h3f, hterm]
  exact (sub_eq_add_neg _ _).symm

end TaylorHelpers

section EstimationProp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Unbiasedness of `rampageField F η θ` with respect to `uniformMeasure 0 1`, integrating
to `scaledLineIntegral F 2 η θ`. -/
theorem rampageField_integral_eq (F : E → E) (η : ℝ) (θ : E) :
    ∫ u, rampageField F η u θ ∂TauCeti.Probability.uniformMeasure 0 1 =
      scaledLineIntegral F 2 η θ :=
  (scaledLineIntegral_two_eq_uniform_integral F η θ).symm

/-- Unbiasedness of `rampagePlusField F η θ` for continuous `F` with respect to
`uniformMeasure 0 1`, integrating to `scaledLineIntegral F 2 η θ`. -/
theorem rampagePlusField_integral_eq {F : E → E} (hF : Continuous F) (η : ℝ) (θ : E) :
    ∫ u, rampagePlusField F η u θ ∂TauCeti.Probability.uniformMeasure 0 1 =
      scaledLineIntegral F 2 η θ := by
  rw [TauCeti.Probability.integral_uniformMeasure zero_le_one, sub_zero, inv_one, one_smul]
  have hf1 : IntervalIntegrable (fun u : ℝ ↦ rampageField F η u θ) volume 0 1 := by
    refine Continuous.intervalIntegrable ?_ 0 1
    exact hF.comp
      (continuous_const.sub ((continuous_const.mul continuous_id).smul continuous_const))
  have hf2 : IntervalIntegrable (fun u : ℝ ↦ rampageField F η (1 - u) θ) volume 0 1 := by
    refine Continuous.intervalIntegrable ?_ 0 1
    exact hF.comp (continuous_const.sub
      ((continuous_const.mul (continuous_const.sub continuous_id)).smul continuous_const))
  have heq : (fun u : ℝ ↦ rampagePlusField F η u θ) =
      fun u ↦ (1 / 2 : ℝ) • (rampageField F η u θ + rampageField F η (1 - u) θ) := by
    funext u; simp [rampagePlusField_apply, rampagePlusAntiMid_apply, rampageField_apply]
  rw [heq, intervalIntegral.integral_smul, intervalIntegral.integral_add hf1 hf2]
  have hflip : ∫ u in (0 : ℝ)..1, rampageField F η (1 - u) θ =
      ∫ u in (0 : ℝ)..1, rampageField F η u θ := by
    simpa using intervalIntegral.integral_comp_sub_left
      (f := fun u : ℝ ↦ rampageField F η u θ) (a := 0) (b := 1) 1
  rw [hflip, ← two_smul ℝ, smul_smul]
  norm_num [scaledLineIntegral_def, rampageField_apply]

variable [CompleteSpace E]

private lemma line_integral_taylor_c3 {F : E → E} (hF : ContDiff ℝ 3 F) (θ : E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η : ℝ, |η| ≤ 1 / 2 →
      ‖scaledLineIntegral F 2 η θ -
          (F θ - η • (fderiv ℝ F θ (F θ)) +
            ((2 / 3 : ℝ) * η ^ 2) • iteratedFDeriv ℝ 2 F θ ![F θ, F θ])‖ ≤
        C * |η| ^ 3 := by
  obtain ⟨C₀, hC₀_nn, hC₀⟩ := taylor_two_sided_line (n := 2) hF θ (F θ)
  refine ⟨8 * C₀, by positivity, fun η hη ↦ ?_⟩
  let J₁ : E := fderiv ℝ F θ (F θ)
  let H₂ : E := iteratedFDeriv ℝ 2 F θ ![F θ, F θ]
  let P : ℝ → E := fun s ↦ F θ - (2 * η * s) • J₁ + (2 * η ^ 2 * s ^ 2) • H₂
  have hP_int : IntervalIntegrable P volume 0 1 := by
    refine Continuous.intervalIntegrable ?_ 0 1
    exact (continuous_const.sub ((continuous_const.mul continuous_id).smul continuous_const)).add
      ((continuous_const.mul (continuous_pow 2)).smul continuous_const)
  have hF_int : IntervalIntegrable (fun s : ℝ ↦ F (θ - (2 * η * s) • F θ)) volume 0 1 := by
    refine Continuous.intervalIntegrable ?_ 0 1
    exact hF.continuous.comp (continuous_const.sub
      ((continuous_const.mul continuous_id).smul continuous_const))
  have hP_eval : ∫ s in (0 : ℝ)..1, P s = F θ - η • J₁ + ((2 / 3 : ℝ) * η ^ 2) • H₂ := by
    have hp1 : IntervalIntegrable (fun _ : ℝ ↦ F θ) volume 0 1 := intervalIntegrable_const
    have hp2 : IntervalIntegrable (fun s : ℝ ↦ (2 * η * s) • J₁) volume 0 1 :=
      ((continuous_const.mul continuous_id).smul continuous_const).intervalIntegrable 0 1
    have hp3 : IntervalIntegrable (fun s : ℝ ↦ (2 * η ^ 2 * s ^ 2) • H₂) volume 0 1 :=
      ((continuous_const.mul (continuous_pow 2)).smul continuous_const).intervalIntegrable 0 1
    have hi1 : ∫ _s in (0 : ℝ)..1, F θ = F θ := by simp
    have hi2 : ∫ s in (0 : ℝ)..1, (2 * η * s) • J₁ = η • J₁ := by
      rw [intervalIntegral.integral_smul_const, intervalIntegral.integral_const_mul, integral_id]
      congr 1; ring
    have hi3 : ∫ s in (0 : ℝ)..1, (2 * η ^ 2 * s ^ 2) • H₂ = ((2 / 3 : ℝ) * η ^ 2) • H₂ := by
      rw [intervalIntegral.integral_smul_const, intervalIntegral.integral_const_mul, integral_pow]
      congr 1; ring
    dsimp only [P]
    rw [intervalIntegral.integral_add (hp1.sub hp2) hp3,
      intervalIntegral.integral_sub hp1 hp2, hi1, hi2, hi3]
  rw [scaledLineIntegral_def, ← hP_eval, ← intervalIntegral.integral_sub hF_int hP_int]
  have hnb : ∀ s ∈ uIoc (0 : ℝ) 1, ‖F (θ - (2 * η * s) • F θ) - P s‖ ≤ 8 * C₀ * |η| ^ 3 := by
    intro s hs
    rw [uIoc_of_le zero_le_one] at hs
    have hmem : 2 * η * s ∈ Icc (-1 : ℝ) 1 := by
      have habs : |2 * η * s| ≤ 1 := by
        rw [abs_mul, abs_mul, abs_of_nonneg zero_le_two, abs_of_nonneg hs.1.le]
        nlinarith [abs_nonneg η, hs.1, hs.2, hη]
      exact abs_le.mp habs
    have hpt := hC₀ (2 * η * s) hmem
    rw [taylor_sum_eval_two] at hpt
    have hs2 : (2 * η * s) ^ 2 / 2 = 2 * η ^ 2 * s ^ 2 := by ring
    have hP_eq : F θ - (2 * η * s) • J₁ + ((2 * η * s) ^ 2 / 2) • H₂ = P s := by
      dsimp only [P]; rw [hs2]
    rw [hP_eq] at hpt
    have hpow_le : |2 * η * s| ^ 3 ≤ 8 * |η| ^ 3 := by
      rw [abs_mul, abs_mul, abs_of_nonneg zero_le_two, abs_of_nonneg hs.1.le]
      have hmul : 2 * |η| * s ≤ 2 * |η| := by nlinarith [abs_nonneg η, hs.2]
      calc (2 * |η| * s) ^ 3 ≤ (2 * |η|) ^ 3 :=
            pow_le_pow_left₀ (mul_nonneg (mul_nonneg zero_le_two (abs_nonneg η)) hs.1.le) hmul 3
        _ = 8 * |η| ^ 3 := by ring
    exact hpt.trans (by
      calc C₀ * |2 * η * s| ^ 3 ≤ C₀ * (8 * |η| ^ 3) := mul_le_mul_of_nonneg_left hpow_le hC₀_nn
        _ = 8 * C₀ * |η| ^ 3 := by ring)
  simpa only [sub_zero, abs_one, mul_one] using
    intervalIntegral.norm_integral_le_of_norm_le_const hnb

/-- Extragradient estimation error: for `ContDiff ℝ 3 F`, `F_EG - I_γ = -(1/6) η² H₂ + O(η³)`
as `η → 0`, and the deterministic Extragradient estimator has zero variance. -/
theorem prop_estimation_error_eg {F : E → E} (hF : ContDiff ℝ 3 F) (θ : E) :
    (fun η : ℝ ↦
        egField F η θ - scaledLineIntegral F 2 η θ +
          ((1 / 6 : ℝ) * η ^ 2) • iteratedFDeriv ℝ 2 F θ ![F θ, F θ]) =O[nhds (0 : ℝ)]
        (fun η : ℝ ↦ η ^ 3) ∧
      ∀ η : ℝ, ∫ _u : ℝ, ‖egField F η θ - egField F η θ‖ ^ 2
        ∂TauCeti.Probability.uniformMeasure 0 1 = 0 := by
  refine ⟨?_, fun η ↦ by simp⟩
  obtain ⟨C₁, _, hC₁⟩ := taylor_two_sided_line (n := 2) hF θ (F θ)
  obtain ⟨C₂, _, hC₂⟩ := line_integral_taylor_c3 hF θ
  rw [Asymptotics.isBigO_iff]
  refine ⟨C₁ + C₂, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with η hη
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hη
  have h1 := hC₁ η (abs_le.mp (show |η| ≤ 1 by linarith))
  have h2 := hC₂ η hη.le
  rw [taylor_sum_eval_two] at h1
  let J₁ : E := fderiv ℝ F θ (F θ)
  let H₂ : E := iteratedFDeriv ℝ 2 F θ ![F θ, F θ]
  have hsplit : egField F η θ - scaledLineIntegral F 2 η θ + ((1 / 6 : ℝ) * η ^ 2) • H₂ =
      (F (θ - η • F θ) - (F θ - η • J₁ + (η ^ 2 / 2) • H₂)) -
        (scaledLineIntegral F 2 η θ - (F θ - η • J₁ + ((2 / 3 : ℝ) * η ^ 2) • H₂)) := by
    rw [egField_apply]
    have hc : ((1 / 6 : ℝ) * η ^ 2) • H₂ = ((2 / 3 : ℝ) * η ^ 2) • H₂ - (η ^ 2 / 2) • H₂ := by
      rw [← sub_smul]; congr 1; ring
    rw [hc]
    abel
  rw [Real.norm_eq_abs (η ^ 3), abs_pow]
  calc ‖egField F η θ - scaledLineIntegral F 2 η θ + ((1 / 6 : ℝ) * η ^ 2) • H₂‖
      ≤ ‖F (θ - η • F θ) - (F θ - η • J₁ + (η ^ 2 / 2) • H₂)‖ +
          ‖scaledLineIntegral F 2 η θ - (F θ - η • J₁ + ((2 / 3 : ℝ) * η ^ 2) • H₂)‖ := by
        rw [hsplit]; exact norm_sub_le _ _
    _ ≤ C₁ * |η| ^ 3 + C₂ * |η| ^ 3 := add_le_add h1 h2
    _ = (C₁ + C₂) * |η| ^ 3 := by ring

/-- Mean-squared estimation error `Bias² + Variance = ‖F_EG - I_γ‖² = (1/36) η⁴ ‖H₂‖² + O(η⁵)`
for Extragradient when `ContDiff ℝ 3 F` (Proposition 1, `prop:estimation_error1`). -/
theorem prop_estimation_error_eg_mse {F : E → E} (hF : ContDiff ℝ 3 F) (θ : E) :
    let H₂ := iteratedFDeriv ℝ 2 F θ ![F θ, F θ]
    (fun η : ℝ ↦
        (∫ _u : ℝ, ‖egField F η θ - scaledLineIntegral F 2 η θ‖ ^ 2
            ∂TauCeti.Probability.uniformMeasure 0 1) -
          (1 / 36 : ℝ) * η ^ 4 * ‖H₂‖ ^ 2) =O[nhds (0 : ℝ)]
      (fun η : ℝ ↦ η ^ 5) := by
  intro H₂
  obtain ⟨C₀, hC₀⟩ := Asymptotics.isBigO_iff.mp (prop_estimation_error_eg hF θ).1
  let C : ℝ := max C₀ 0
  rw [Asymptotics.isBigO_iff]
  refine ⟨C ^ 2 + C * ‖H₂‖ / 3, ?_⟩
  filter_upwards [hC₀, Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with η hη_bigO hη_ball
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hη_ball
  rw [Real.norm_eq_abs (η ^ 3), abs_pow] at hη_bigO
  let r : E := egField F η θ - scaledLineIntegral F 2 η θ + ((1 / 6 : ℝ) * η ^ 2) • H₂
  have hr_le : ‖r‖ ≤ C * |η| ^ 3 :=
    hη_bigO.trans (mul_le_mul_of_nonneg_right (le_max_left C₀ 0) (pow_nonneg (abs_nonneg η) 3))
  have hdiff : egField F η θ - scaledLineIntegral F 2 η θ = r - ((1 / 6 : ℝ) * η ^ 2) • H₂ := by
    dsimp only [r]
    abel
  have hsq :
      ‖egField F η θ - scaledLineIntegral F 2 η θ‖ ^ 2 - (1 / 36 : ℝ) * η ^ 4 * ‖H₂‖ ^ 2 =
        ‖r‖ ^ 2 - (1 / 3 : ℝ) * η ^ 2 * ⟪r, H₂⟫_ℝ := by
    rw [hdiff, norm_sub_sq_real, norm_smul, real_inner_smul_right, Real.norm_eq_abs,
      mul_pow, sq_abs]
    ring
  have hr2 : ‖r‖ ^ 2 ≤ C ^ 2 * |η| ^ 5 := by
    have h65 : |η| ^ 6 ≤ |η| ^ 5 := by
      calc |η| ^ 6 = |η| ^ 5 * |η| := by ring
        _ ≤ |η| ^ 5 * 1 := mul_le_mul_of_nonneg_left hη_ball.le (pow_nonneg (abs_nonneg η) 5)
        _ = |η| ^ 5 := mul_one _
    calc ‖r‖ ^ 2 ≤ (C * |η| ^ 3) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hr_le 2
      _ = C ^ 2 * |η| ^ 6 := by ring
      _ ≤ C ^ 2 * |η| ^ 5 := mul_le_mul_of_nonneg_left h65 (sq_nonneg C)
  have hcross : |(1 / 3 : ℝ) * η ^ 2 * ⟪r, H₂⟫_ℝ| ≤ (C * ‖H₂‖ / 3) * |η| ^ 5 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 3), abs_pow]
    calc (1 / 3 : ℝ) * |η| ^ 2 * |⟪r, H₂⟫_ℝ|
        ≤ (1 / 3 : ℝ) * |η| ^ 2 * (‖r‖ * ‖H₂‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm r H₂)
            (mul_nonneg (by positivity) (pow_nonneg (abs_nonneg η) 2))
      _ ≤ (1 / 3 : ℝ) * |η| ^ 2 * ((C * |η| ^ 3) * ‖H₂‖) := by gcongr
      _ = (C * ‖H₂‖ / 3) * |η| ^ 5 := by ring
  have htri :
      |‖r‖ ^ 2 - (1 / 3 : ℝ) * η ^ 2 * ⟪r, H₂⟫_ℝ| ≤
        ‖r‖ ^ 2 + |(1 / 3 : ℝ) * η ^ 2 * ⟪r, H₂⟫_ℝ| := by
    rw [sub_eq_add_neg]
    exact (abs_add_le _ _).trans_eq (by rw [abs_of_nonneg (sq_nonneg ‖r‖), abs_neg])
  rw [integral_const, probReal_univ, one_smul, hsq, Real.norm_eq_abs (η ^ 5), abs_pow,
    Real.norm_eq_abs]
  calc |‖r‖ ^ 2 - (1 / 3 : ℝ) * η ^ 2 * ⟪r, H₂⟫_ℝ|
      ≤ ‖r‖ ^ 2 + |(1 / 3 : ℝ) * η ^ 2 * ⟪r, H₂⟫_ℝ| := htri
    _ ≤ C ^ 2 * |η| ^ 5 + (C * ‖H₂‖ / 3) * |η| ^ 5 := add_le_add hr2 hcross
    _ = (C ^ 2 + C * ‖H₂‖ / 3) * |η| ^ 5 := by ring

/-- Second-order Taylor approximation for `rampageField`: for `ContDiff ℝ 3 F`, the sampling
error equals its 2nd-order polynomial in `u` up to a uniform `O(η³)` remainder on `[0, 1]`,
whose exact `L²(Unif([0, 1]))` squared norm is `(1/3) η² ‖J₁‖² - (2/3) η³ ⟪J₁, H₂⟫ +
(16/45) η⁴ ‖H₂‖²`. -/
theorem prop_estimation_error_rampage_c3 {F : E → E} (hF : ContDiff ℝ 3 F) (θ : E) :
    let J₁ := fderiv ℝ F θ (F θ)
    let H₂ := iteratedFDeriv ℝ 2 F θ ![F θ, F θ]
    (∃ C : ℝ, 0 ≤ C ∧ ∀ η : ℝ, |η| ≤ 1 / 2 → ∀ u ∈ Icc (0 : ℝ) 1,
        ‖rampageField F η u θ - scaledLineIntegral F 2 η θ -
            ((η * (1 - 2 * u)) • J₁ + (2 * η ^ 2 * (u ^ 2 - 1 / 3)) • H₂)‖ ≤
          C * |η| ^ 3) ∧
      ∀ η : ℝ,
        ∫ u, ‖(η * (1 - 2 * u)) • J₁ + (2 * η ^ 2 * (u ^ 2 - 1 / 3)) • H₂‖ ^ 2
            ∂TauCeti.Probability.uniformMeasure 0 1 =
          (1 / 3 : ℝ) * η ^ 2 * ‖J₁‖ ^ 2 - (2 / 3 : ℝ) * η ^ 3 * ⟪J₁, H₂⟫_ℝ +
            (16 / 45 : ℝ) * η ^ 4 * ‖H₂‖ ^ 2 := by
  intro J₁ H₂
  constructor
  · obtain ⟨C₁, hC₁_nn, hC₁⟩ := taylor_two_sided_line (n := 2) hF θ (F θ)
    obtain ⟨C₂, _, hC₂⟩ := line_integral_taylor_c3 hF θ
    refine ⟨8 * C₁ + C₂, by positivity, fun η hη u hu ↦ ?_⟩
    have hmem : 2 * η * u ∈ Icc (-1 : ℝ) 1 := by
      have habs : |2 * η * u| ≤ 1 := by
        rw [abs_mul, abs_mul, abs_of_nonneg zero_le_two, abs_of_nonneg hu.1]
        nlinarith [abs_nonneg η, hu.1, hu.2, hη]
      exact abs_le.mp habs
    have h1 := hC₁ (2 * η * u) hmem
    have h2 := hC₂ η hη
    rw [taylor_sum_eval_two] at h1
    have h1' : ‖F (θ - (2 * η * u) • F θ) - (F θ - (2 * η * u) • J₁ + (2 * η ^ 2 * u ^ 2) • H₂)‖ ≤
        8 * C₁ * |η| ^ 3 := by
      have hpow_le : |2 * η * u| ^ 3 ≤ 8 * |η| ^ 3 := by
        rw [abs_mul, abs_mul, abs_of_nonneg zero_le_two, abs_of_nonneg hu.1]
        have hmul : 2 * |η| * u ≤ 2 * |η| := by nlinarith [abs_nonneg η, hu.2]
        calc (2 * |η| * u) ^ 3 ≤ (2 * |η|) ^ 3 :=
              pow_le_pow_left₀ (mul_nonneg (mul_nonneg zero_le_two (abs_nonneg η)) hu.1) hmul 3
          _ = 8 * |η| ^ 3 := by ring
      have hs2 : (2 * η * u) ^ 2 / 2 = 2 * η ^ 2 * u ^ 2 := by ring
      calc ‖F (θ - (2 * η * u) • F θ) - (F θ - (2 * η * u) • J₁ + (2 * η ^ 2 * u ^ 2) • H₂)‖
          = ‖F (θ - (2 * η * u) • F θ) -
              (F θ - (2 * η * u) • J₁ + ((2 * η * u) ^ 2 / 2) • H₂)‖ := by rw [hs2]
        _ ≤ C₁ * |2 * η * u| ^ 3 := h1
        _ ≤ C₁ * (8 * |η| ^ 3) := mul_le_mul_of_nonneg_left hpow_le hC₁_nn
        _ = 8 * C₁ * |η| ^ 3 := by ring
    have hdiff_id :
        rampageField F η u θ - scaledLineIntegral F 2 η θ -
            ((η * (1 - 2 * u)) • J₁ + (2 * η ^ 2 * (u ^ 2 - 1 / 3)) • H₂) =
          (F (θ - (2 * η * u) • F θ) - (F θ - (2 * η * u) • J₁ + (2 * η ^ 2 * u ^ 2) • H₂)) -
            (scaledLineIntegral F 2 η θ - (F θ - η • J₁ + ((2 / 3 : ℝ) * η ^ 2) • H₂)) := by
      rw [rampageField_apply]
      have hc1 : (η * (1 - 2 * u)) • J₁ = η • J₁ - (2 * η * u) • J₁ := by
        rw [← sub_smul]; congr 1; ring
      have hc2 : (2 * η ^ 2 * (u ^ 2 - 1 / 3)) • H₂ =
          (2 * η ^ 2 * u ^ 2) • H₂ - ((2 / 3 : ℝ) * η ^ 2) • H₂ := by
        rw [← sub_smul]; congr 1; ring
      rw [hc1, hc2]
      abel
    rw [hdiff_id]
    calc ‖_‖ ≤ 8 * C₁ * |η| ^ 3 + C₂ * |η| ^ 3 := (norm_sub_le _ _).trans (add_le_add h1' h2)
      _ = (8 * C₁ + C₂) * |η| ^ 3 := by ring
  · intro η
    rw [TauCeti.Probability.integral_uniformMeasure zero_le_one, sub_zero, inv_one, one_smul]
    have hexp : (fun u : ℝ ↦ ‖(η * (1 - 2 * u)) • J₁ + (2 * η ^ 2 * (u ^ 2 - 1 / 3)) • H₂‖ ^ 2) =
        fun u ↦ (η ^ 2 * ‖J₁‖ ^ 2) * (1 - 2 * u) ^ 2 +
          (4 * η ^ 3 * ⟪J₁, H₂⟫_ℝ) * ((1 - 2 * u) * (u ^ 2 - 1 / 3)) +
          (4 * η ^ 4 * ‖H₂‖ ^ 2) * (u ^ 2 - 1 / 3) ^ 2 := by
      funext u
      rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
        Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
      ring
    rw [hexp]
    have c1 : Continuous (fun u : ℝ ↦ (1 - 2 * u) ^ 2) :=
      (continuous_const.sub (continuous_const.mul continuous_id)).pow 2
    have c2 : Continuous (fun u : ℝ ↦ (1 - 2 * u) * (u ^ 2 - 1 / 3)) :=
      (continuous_const.sub (continuous_const.mul continuous_id)).mul
        ((continuous_pow 2).sub continuous_const)
    have c3 : Continuous (fun u : ℝ ↦ (u ^ 2 - 1 / 3) ^ 2) :=
      ((continuous_pow 2).sub continuous_const).pow 2
    have i1 : IntervalIntegrable (fun u : ℝ ↦ (η ^ 2 * ‖J₁‖ ^ 2) * (1 - 2 * u) ^ 2)
        volume 0 1 := (continuous_const.mul c1).intervalIntegrable 0 1
    have i2 : IntervalIntegrable
        (fun u : ℝ ↦ (4 * η ^ 3 * ⟪J₁, H₂⟫_ℝ) * ((1 - 2 * u) * (u ^ 2 - 1 / 3)))
        volume 0 1 := (continuous_const.mul c2).intervalIntegrable 0 1
    have i3 : IntervalIntegrable (fun u : ℝ ↦ (4 * η ^ 4 * ‖H₂‖ ^ 2) * (u ^ 2 - 1 / 3) ^ 2)
        volume 0 1 := (continuous_const.mul c3).intervalIntegrable 0 1
    rw [intervalIntegral.integral_add (i1.add i2) i3, intervalIntegral.integral_add i1 i2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_poly_moment_one_sub_two_sq,
      integral_poly_moment_cross, integral_poly_moment_quad_sq]
    ring

omit [CompleteSpace E] in
private lemma norm_sq_three_smul (a b c : ℝ) (x y z : E) :
    ‖a • x + b • y + c • z‖ ^ 2 =
      a ^ 2 * ‖x‖ ^ 2 + 2 * a * b * ⟪x, y⟫_ℝ + b ^ 2 * ‖y‖ ^ 2 +
        2 * a * c * ⟪x, z⟫_ℝ + 2 * b * c * ⟪y, z⟫_ℝ + c ^ 2 * ‖z‖ ^ 2 := by
  rw [norm_add_sq_real, norm_add_sq_real, inner_add_left,
    norm_smul, norm_smul, norm_smul,
    real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_right,
    Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_pow, mul_pow, mul_pow, sq_abs, sq_abs, sq_abs]
  ring

private lemma line_integral_taylor_c4 {F : E → E} (hF : ContDiff ℝ 4 F) (θ : E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η : ℝ, |η| ≤ 1 / 2 →
      ‖scaledLineIntegral F 2 η θ -
          (F θ - η • (fderiv ℝ F θ (F θ)) +
            ((2 / 3 : ℝ) * η ^ 2) • iteratedFDeriv ℝ 2 F θ ![F θ, F θ] -
            ((1 / 3 : ℝ) * η ^ 3) • iteratedFDeriv ℝ 3 F θ ![F θ, F θ, F θ])‖ ≤
        C * |η| ^ 4 := by
  obtain ⟨C₀, hC₀_nn, hC₀⟩ := taylor_two_sided_line (n := 3) hF θ (F θ)
  refine ⟨16 * C₀, by positivity, fun η hη ↦ ?_⟩
  let J₁ : E := fderiv ℝ F θ (F θ)
  let H₂ : E := iteratedFDeriv ℝ 2 F θ ![F θ, F θ]
  let T₃ : E := iteratedFDeriv ℝ 3 F θ ![F θ, F θ, F θ]
  let P : ℝ → E := fun s ↦
    F θ - (2 * η * s) • J₁ + (2 * η ^ 2 * s ^ 2) • H₂ - ((4 / 3 : ℝ) * η ^ 3 * s ^ 3) • T₃
  have hP_int : IntervalIntegrable P volume 0 1 := by
    refine Continuous.intervalIntegrable ?_ 0 1
    exact ((continuous_const.sub ((continuous_const.mul continuous_id).smul continuous_const)).add
      ((continuous_const.mul (continuous_pow 2)).smul continuous_const)).sub
      ((continuous_const.mul (continuous_pow 3)).smul continuous_const)
  have hF_int : IntervalIntegrable (fun s : ℝ ↦ F (θ - (2 * η * s) • F θ)) volume 0 1 := by
    refine Continuous.intervalIntegrable ?_ 0 1
    exact hF.continuous.comp (continuous_const.sub
      ((continuous_const.mul continuous_id).smul continuous_const))
  have hP_eval : ∫ s in (0 : ℝ)..1, P s =
      F θ - η • J₁ + ((2 / 3 : ℝ) * η ^ 2) • H₂ - ((1 / 3 : ℝ) * η ^ 3) • T₃ := by
    have hp1 : IntervalIntegrable (fun _ : ℝ ↦ F θ) volume 0 1 := intervalIntegrable_const
    have hp2 : IntervalIntegrable (fun s : ℝ ↦ (2 * η * s) • J₁) volume 0 1 :=
      ((continuous_const.mul continuous_id).smul continuous_const).intervalIntegrable 0 1
    have hp3 : IntervalIntegrable (fun s : ℝ ↦ (2 * η ^ 2 * s ^ 2) • H₂) volume 0 1 :=
      ((continuous_const.mul (continuous_pow 2)).smul continuous_const).intervalIntegrable 0 1
    have hp4 : IntervalIntegrable (fun s : ℝ ↦ ((4 / 3 : ℝ) * η ^ 3 * s ^ 3) • T₃) volume 0 1 :=
      ((continuous_const.mul (continuous_pow 3)).smul continuous_const).intervalIntegrable 0 1
    have hi1 : ∫ _s in (0 : ℝ)..1, F θ = F θ := by simp
    have hi2 : ∫ s in (0 : ℝ)..1, (2 * η * s) • J₁ = η • J₁ := by
      rw [intervalIntegral.integral_smul_const, intervalIntegral.integral_const_mul, integral_id]
      congr 1; ring
    have hi3 : ∫ s in (0 : ℝ)..1, (2 * η ^ 2 * s ^ 2) • H₂ = ((2 / 3 : ℝ) * η ^ 2) • H₂ := by
      rw [intervalIntegral.integral_smul_const, intervalIntegral.integral_const_mul, integral_pow]
      congr 1; ring
    have hi4 : ∫ s in (0 : ℝ)..1, ((4 / 3 : ℝ) * η ^ 3 * s ^ 3) • T₃ =
        ((1 / 3 : ℝ) * η ^ 3) • T₃ := by
      rw [intervalIntegral.integral_smul_const, intervalIntegral.integral_const_mul, integral_pow]
      congr 1; ring
    dsimp only [P]
    rw [intervalIntegral.integral_sub ((hp1.sub hp2).add hp3) hp4,
      intervalIntegral.integral_add (hp1.sub hp2) hp3,
      intervalIntegral.integral_sub hp1 hp2, hi1, hi2, hi3, hi4]
  rw [scaledLineIntegral_def, ← hP_eval, ← intervalIntegral.integral_sub hF_int hP_int]
  have hnb : ∀ s ∈ uIoc (0 : ℝ) 1, ‖F (θ - (2 * η * s) • F θ) - P s‖ ≤ 16 * C₀ * |η| ^ 4 := by
    intro s hs
    rw [uIoc_of_le zero_le_one] at hs
    have hmem : 2 * η * s ∈ Icc (-1 : ℝ) 1 := by
      have habs : |2 * η * s| ≤ 1 := by
        rw [abs_mul, abs_mul, abs_of_nonneg zero_le_two, abs_of_nonneg hs.1.le]
        nlinarith [abs_nonneg η, hs.1, hs.2, hη]
      exact abs_le.mp habs
    have hpt := hC₀ (2 * η * s) hmem
    rw [taylor_sum_eval_three] at hpt
    have hs2 : (2 * η * s) ^ 2 / 2 = 2 * η ^ 2 * s ^ 2 := by ring
    have hs3 : (2 * η * s) ^ 3 / 6 = (4 / 3 : ℝ) * η ^ 3 * s ^ 3 := by ring
    have hP_eq : F θ - (2 * η * s) • J₁ + ((2 * η * s) ^ 2 / 2) • H₂ -
        ((2 * η * s) ^ 3 / 6) • T₃ = P s := by
      dsimp only [P]; rw [hs2, hs3]
    rw [hP_eq] at hpt
    have hpow_le : |2 * η * s| ^ 4 ≤ 16 * |η| ^ 4 := by
      rw [abs_mul, abs_mul, abs_of_nonneg zero_le_two, abs_of_nonneg hs.1.le]
      have hmul : 2 * |η| * s ≤ 2 * |η| := by nlinarith [abs_nonneg η, hs.2]
      calc (2 * |η| * s) ^ 4 ≤ (2 * |η|) ^ 4 :=
            pow_le_pow_left₀ (mul_nonneg (mul_nonneg zero_le_two (abs_nonneg η)) hs.1.le) hmul 4
        _ = 16 * |η| ^ 4 := by ring
    exact hpt.trans (by
      calc C₀ * |2 * η * s| ^ 4 ≤ C₀ * (16 * |η| ^ 4) := mul_le_mul_of_nonneg_left hpow_le hC₀_nn
        _ = 16 * C₀ * |η| ^ 4 := by ring)
  simpa only [sub_zero, abs_one, mul_one] using
    intervalIntegral.norm_integral_le_of_norm_le_const hnb

/-- Complete `C⁴` variance expansion for `rampageField`: for `ContDiff ℝ 4 F`, the exact `O(η⁵)`
asymptotic variance over `Unif([0, 1])` is `(1/3) η² ‖J₁‖² - (2/3) η³ ⟪J₁, H₂⟫ +
((16/45) ‖H₂‖² + (2/5) ⟪J₁, D³F[F, F, F]⟫) η⁴ + O(η⁵)` as `η → 0`. -/
theorem prop_estimation_error_rampage_c4 {F : E → E} (hF : ContDiff ℝ 4 F) (θ : E) :
    let J₁ := fderiv ℝ F θ (F θ)
    let H₂ := iteratedFDeriv ℝ 2 F θ ![F θ, F θ]
    let T₃ := iteratedFDeriv ℝ 3 F θ ![F θ, F θ, F θ]
    (fun η : ℝ ↦
        (∫ u, ‖rampageField F η u θ - scaledLineIntegral F 2 η θ‖ ^ 2
            ∂TauCeti.Probability.uniformMeasure 0 1) -
          ((1 / 3 : ℝ) * η ^ 2 * ‖J₁‖ ^ 2 - (2 / 3 : ℝ) * η ^ 3 * ⟪J₁, H₂⟫_ℝ +
            ((16 / 45 : ℝ) * ‖H₂‖ ^ 2 + (2 / 5 : ℝ) * ⟪J₁, T₃⟫_ℝ) * η ^ 4)) =O[nhds (0 : ℝ)]
      (fun η : ℝ ↦ η ^ 5) := by
  intro J₁ H₂ T₃
  obtain ⟨C₁, hC₁_nn, hC₁⟩ := taylor_two_sided_line (n := 3) hF θ (F θ)
  obtain ⟨C₂, _, hC₂⟩ := line_integral_taylor_c4 hF θ
  let C_R : ℝ := 16 * C₁ + C₂
  let C_P : ℝ := ‖J₁‖ + ‖H₂‖ + ‖T₃‖
  let P : ℝ → ℝ → E := fun η u ↦
    (η * (1 - 2 * u)) • J₁ + (2 * η ^ 2 * (u ^ 2 - 1 / 3)) • H₂ +
      (η ^ 3 * (1 / 3 - 4 / 3 * u ^ 3)) • T₃
  let Q₅ : ℝ := 2 * C_P * C_R + C_R ^ 2 + 2 * ‖H₂‖ * ‖T₃‖ + ‖T₃‖ ^ 2
  rw [Asymptotics.isBigO_iff]
  refine ⟨Q₅, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with η hη
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hη
  have hη_le : |η| ≤ 1 / 2 := hη.le
  have h_rem : ∀ u ∈ Icc (0 : ℝ) 1,
      ‖rampageField F η u θ - scaledLineIntegral F 2 η θ - P η u‖ ≤ C_R * |η| ^ 4 := by
    intro u hu
    have hmem : 2 * η * u ∈ Icc (-1 : ℝ) 1 := by
      have habs : |2 * η * u| ≤ 1 := by
        rw [abs_mul, abs_mul, abs_of_nonneg zero_le_two, abs_of_nonneg hu.1]
        nlinarith [abs_nonneg η, hu.1, hu.2, hη_le]
      exact abs_le.mp habs
    have h1 := hC₁ (2 * η * u) hmem
    have h2 := hC₂ η hη_le
    rw [taylor_sum_eval_three] at h1
    have h1' :
        ‖F (θ - (2 * η * u) • F θ) -
            (F θ - (2 * η * u) • J₁ + (2 * η ^ 2 * u ^ 2) • H₂ -
              ((4 / 3 : ℝ) * η ^ 3 * u ^ 3) • T₃)‖ ≤
          16 * C₁ * |η| ^ 4 := by
      have hpow_le : |2 * η * u| ^ 4 ≤ 16 * |η| ^ 4 := by
        rw [abs_mul, abs_mul, abs_of_nonneg zero_le_two, abs_of_nonneg hu.1]
        have hmul : 2 * |η| * u ≤ 2 * |η| := by nlinarith [abs_nonneg η, hu.2]
        calc (2 * |η| * u) ^ 4 ≤ (2 * |η|) ^ 4 :=
              pow_le_pow_left₀ (mul_nonneg (mul_nonneg zero_le_two (abs_nonneg η)) hu.1) hmul 4
          _ = 16 * |η| ^ 4 := by ring
      have hs2 : (2 * η * u) ^ 2 / 2 = 2 * η ^ 2 * u ^ 2 := by ring
      have hs3 : (2 * η * u) ^ 3 / 6 = (4 / 3 : ℝ) * η ^ 3 * u ^ 3 := by ring
      calc ‖F (θ - (2 * η * u) • F θ) -
              (F θ - (2 * η * u) • J₁ + (2 * η ^ 2 * u ^ 2) • H₂ -
                ((4 / 3 : ℝ) * η ^ 3 * u ^ 3) • T₃)‖
          = ‖F (θ - (2 * η * u) • F θ) -
              (F θ - (2 * η * u) • J₁ + ((2 * η * u) ^ 2 / 2) • H₂ -
                ((2 * η * u) ^ 3 / 6) • T₃)‖ := by rw [hs2, hs3]
        _ ≤ C₁ * |2 * η * u| ^ 4 := h1
        _ ≤ C₁ * (16 * |η| ^ 4) := mul_le_mul_of_nonneg_left hpow_le hC₁_nn
        _ = 16 * C₁ * |η| ^ 4 := by ring
    have hdiff_id :
        rampageField F η u θ - scaledLineIntegral F 2 η θ - P η u =
          (F (θ - (2 * η * u) • F θ) -
              (F θ - (2 * η * u) • J₁ + (2 * η ^ 2 * u ^ 2) • H₂ -
                ((4 / 3 : ℝ) * η ^ 3 * u ^ 3) • T₃)) -
            (scaledLineIntegral F 2 η θ -
              (F θ - η • J₁ + ((2 / 3 : ℝ) * η ^ 2) • H₂ - ((1 / 3 : ℝ) * η ^ 3) • T₃)) := by
      dsimp only [P]
      rw [rampageField_apply]
      have hc1 : (η * (1 - 2 * u)) • J₁ = η • J₁ - (2 * η * u) • J₁ := by
        rw [← sub_smul]; congr 1; ring
      have hc2 : (2 * η ^ 2 * (u ^ 2 - 1 / 3)) • H₂ =
          (2 * η ^ 2 * u ^ 2) • H₂ - ((2 / 3 : ℝ) * η ^ 2) • H₂ := by
        rw [← sub_smul]; congr 1; ring
      have hc3 : (η ^ 3 * (1 / 3 - 4 / 3 * u ^ 3)) • T₃ =
          ((1 / 3 : ℝ) * η ^ 3) • T₃ - ((4 / 3 : ℝ) * η ^ 3 * u ^ 3) • T₃ := by
        rw [← sub_smul]; congr 1; ring
      rw [hc1, hc2, hc3]
      abel
    rw [hdiff_id]
    calc ‖_‖ ≤ 16 * C₁ * |η| ^ 4 + C₂ * |η| ^ 4 := (norm_sub_le _ _).trans (add_le_add h1' h2)
      _ = C_R * |η| ^ 4 := by dsimp only [C_R]; ring
  have hP_bd : ∀ u ∈ Icc (0 : ℝ) 1, ‖P η u‖ ≤ C_P * |η| := by
    intro u hu
    have hc1 : |η * (1 - 2 * u)| ≤ |η| := by
      rw [abs_mul]
      have h12 : |1 - 2 * u| ≤ 1 := abs_le.mpr ⟨by linarith [hu.2], by linarith [hu.1]⟩
      nlinarith [abs_nonneg η]
    have hc2 : |2 * η ^ 2 * (u ^ 2 - 1 / 3)| ≤ |η| := by
      rw [abs_mul, abs_mul, abs_of_nonneg zero_le_two, abs_pow]
      have hsq : |u ^ 2 - 1 / 3| ≤ 1 := by
        have h0 : 0 ≤ u ^ 2 := sq_nonneg u
        have h1 : u ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have h2η : 2 * |η| ^ 2 ≤ |η| := by nlinarith [abs_nonneg η, hη_le]
      nlinarith [abs_nonneg η, hsq]
    have hc3 : |η ^ 3 * (1 / 3 - 4 / 3 * u ^ 3)| ≤ |η| := by
      rw [abs_mul, abs_pow]
      have hcu : |1 / 3 - 4 / 3 * u ^ 3| ≤ 1 := by
        have h0 : 0 ≤ u ^ 3 := pow_nonneg hu.1 3
        have h1 : u ^ 3 ≤ 1 := pow_le_one₀ hu.1 hu.2
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have h3η : |η| ^ 3 ≤ |η| := by
        have hsq : |η| ^ 2 ≤ 1 := by nlinarith [abs_nonneg η, hη_le]
        calc |η| ^ 3 = |η| * |η| ^ 2 := by ring
          _ ≤ |η| * 1 := mul_le_mul_of_nonneg_left hsq (abs_nonneg η)
          _ = |η| := mul_one _
      calc |η| ^ 3 * |1 / 3 - 4 / 3 * u ^ 3| ≤ |η| * 1 := by gcongr
        _ = |η| := mul_one _
    dsimp only [P]
    have htri :
        ‖(η * (1 - 2 * u)) • J₁ + (2 * η ^ 2 * (u ^ 2 - 1 / 3)) • H₂ +
            (η ^ 3 * (1 / 3 - 4 / 3 * u ^ 3)) • T₃‖ ≤
          ‖(η * (1 - 2 * u)) • J₁‖ + ‖(2 * η ^ 2 * (u ^ 2 - 1 / 3)) • H₂‖ +
            ‖(η ^ 3 * (1 / 3 - 4 / 3 * u ^ 3)) • T₃‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
      at htri
    calc ‖(η * (1 - 2 * u)) • J₁ + (2 * η ^ 2 * (u ^ 2 - 1 / 3)) • H₂ +
            (η ^ 3 * (1 / 3 - 4 / 3 * u ^ 3)) • T₃‖
        ≤ |η * (1 - 2 * u)| * ‖J₁‖ + |2 * η ^ 2 * (u ^ 2 - 1 / 3)| * ‖H₂‖ +
            |η ^ 3 * (1 / 3 - 4 / 3 * u ^ 3)| * ‖T₃‖ := htri
      _ ≤ |η| * ‖J₁‖ + |η| * ‖H₂‖ + |η| * ‖T₃‖ := by gcongr
      _ = C_P * |η| := by dsimp only [C_P]; ring
  have hP_int_eval : ∫ u in (0 : ℝ)..1, ‖P η u‖ ^ 2 =
      (1 / 3 : ℝ) * η ^ 2 * ‖J₁‖ ^ 2 - (2 / 3 : ℝ) * η ^ 3 * ⟪J₁, H₂⟫_ℝ +
        ((16 / 45 : ℝ) * ‖H₂‖ ^ 2 + (2 / 5 : ℝ) * ⟪J₁, T₃⟫_ℝ) * η ^ 4 -
        ((4 / 9 : ℝ) * ⟪H₂, T₃⟫_ℝ) * η ^ 5 + (1 / 7 : ℝ) * ‖T₃‖ ^ 2 * η ^ 6 := by
    have hexp : (fun u : ℝ ↦ ‖P η u‖ ^ 2) = fun u ↦
        (η ^ 2 * ‖J₁‖ ^ 2) * (1 - 2 * u) ^ 2 +
        (4 * η ^ 3 * ⟪J₁, H₂⟫_ℝ) * ((1 - 2 * u) * (u ^ 2 - 1 / 3)) +
        (4 * η ^ 4 * ‖H₂‖ ^ 2) * (u ^ 2 - 1 / 3) ^ 2 +
        (2 * η ^ 4 * ⟪J₁, T₃⟫_ℝ) * ((1 - 2 * u) * (1 / 3 - 4 / 3 * u ^ 3)) +
        (4 * η ^ 5 * ⟪H₂, T₃⟫_ℝ) * ((u ^ 2 - 1 / 3) * (1 / 3 - 4 / 3 * u ^ 3)) +
        (η ^ 6 * ‖T₃‖ ^ 2) * (1 / 3 - 4 / 3 * u ^ 3) ^ 2 := by
      funext u
      dsimp only [P]
      rw [norm_sq_three_smul]
      ring
    rw [hexp]
    have c1 : Continuous (fun u : ℝ ↦ (1 - 2 * u) ^ 2) :=
      (continuous_const.sub (continuous_const.mul continuous_id)).pow 2
    have c2 : Continuous (fun u : ℝ ↦ (1 - 2 * u) * (u ^ 2 - 1 / 3)) :=
      (continuous_const.sub (continuous_const.mul continuous_id)).mul
        ((continuous_pow 2).sub continuous_const)
    have c3 : Continuous (fun u : ℝ ↦ (u ^ 2 - 1 / 3) ^ 2) :=
      ((continuous_pow 2).sub continuous_const).pow 2
    have c4 : Continuous (fun u : ℝ ↦ (1 - 2 * u) * (1 / 3 - 4 / 3 * u ^ 3)) :=
      (continuous_const.sub (continuous_const.mul continuous_id)).mul
        (continuous_const.sub (continuous_const.mul (continuous_pow 3)))
    have c5 : Continuous (fun u : ℝ ↦ (u ^ 2 - 1 / 3) * (1 / 3 - 4 / 3 * u ^ 3)) :=
      ((continuous_pow 2).sub continuous_const).mul
        (continuous_const.sub (continuous_const.mul (continuous_pow 3)))
    have c6 : Continuous (fun u : ℝ ↦ (1 / 3 - 4 / 3 * u ^ 3) ^ 2) :=
      (continuous_const.sub (continuous_const.mul (continuous_pow 3))).pow 2
    have i1 : IntervalIntegrable (fun u : ℝ ↦ (η ^ 2 * ‖J₁‖ ^ 2) * (1 - 2 * u) ^ 2)
        volume 0 1 := (continuous_const.mul c1).intervalIntegrable 0 1
    have i2 : IntervalIntegrable
        (fun u : ℝ ↦ (4 * η ^ 3 * ⟪J₁, H₂⟫_ℝ) * ((1 - 2 * u) * (u ^ 2 - 1 / 3)))
        volume 0 1 := (continuous_const.mul c2).intervalIntegrable 0 1
    have i3 : IntervalIntegrable (fun u : ℝ ↦ (4 * η ^ 4 * ‖H₂‖ ^ 2) * (u ^ 2 - 1 / 3) ^ 2)
        volume 0 1 := (continuous_const.mul c3).intervalIntegrable 0 1
    have i4 : IntervalIntegrable
        (fun u : ℝ ↦ (2 * η ^ 4 * ⟪J₁, T₃⟫_ℝ) * ((1 - 2 * u) * (1 / 3 - 4 / 3 * u ^ 3)))
        volume 0 1 := (continuous_const.mul c4).intervalIntegrable 0 1
    have i5 : IntervalIntegrable
        (fun u : ℝ ↦ (4 * η ^ 5 * ⟪H₂, T₃⟫_ℝ) * ((u ^ 2 - 1 / 3) * (1 / 3 - 4 / 3 * u ^ 3)))
        volume 0 1 := (continuous_const.mul c5).intervalIntegrable 0 1
    have i6 : IntervalIntegrable (fun u : ℝ ↦ (η ^ 6 * ‖T₃‖ ^ 2) * (1 / 3 - 4 / 3 * u ^ 3) ^ 2)
        volume 0 1 := (continuous_const.mul c6).intervalIntegrable 0 1
    rw [intervalIntegral.integral_add ((((i1.add i2).add i3).add i4).add i5) i6,
      intervalIntegral.integral_add (((i1.add i2).add i3).add i4) i5,
      intervalIntegral.integral_add ((i1.add i2).add i3) i4,
      intervalIntegral.integral_add (i1.add i2) i3,
      intervalIntegral.integral_add i1 i2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_poly_moment_one_sub_two_sq, integral_poly_moment_cross,
      integral_poly_moment_quad_sq, integral_poly_moment_lin_cubic,
      integral_poly_moment_quad_cubic, integral_poly_moment_cubic_sq]
    ring
  let err : ℝ → ℝ := fun u ↦ ‖rampageField F η u θ - scaledLineIntegral F 2 η θ‖ ^ 2
  have herr_cont : Continuous err :=
    ((hF.continuous.comp (continuous_const.sub
      ((continuous_const.mul continuous_id).smul continuous_const))).sub continuous_const).norm.pow
      2
  have hP_cont : Continuous (fun u : ℝ ↦ ‖P η u‖ ^ 2) :=
    ((((continuous_const.mul (continuous_const.sub (continuous_const.mul continuous_id))).smul
        continuous_const).add
      ((continuous_const.mul ((continuous_pow 2).sub continuous_const)).smul
        continuous_const)).add
      ((continuous_const.mul (continuous_const.sub (continuous_const.mul
        (continuous_pow 3)))).smul continuous_const)).norm.pow 2
  have h_unif_eq :
      ∫ u, err u ∂TauCeti.Probability.uniformMeasure 0 1 = ∫ u in (0 : ℝ)..1, err u := by
    rw [TauCeti.Probability.integral_uniformMeasure zero_le_one, sub_zero, inv_one, one_smul]
  have hdiff_pt : ∀ u ∈ Icc (0 : ℝ) 1,
      |err u - ‖P η u‖ ^ 2| ≤ (2 * C_P * C_R + C_R ^ 2) * |η| ^ 5 := by
    intro u hu
    let r : E := rampageField F η u θ - scaledLineIntegral F 2 η θ - P η u
    have heq_sum : rampageField F η u θ - scaledLineIntegral F 2 η θ = P η u + r := by
      dsimp only [r]; abel
    have hdiff_sq : err u - ‖P η u‖ ^ 2 = 2 * ⟪P η u, r⟫_ℝ + ‖r‖ ^ 2 := by
      dsimp only [err]; rw [heq_sum, norm_add_sq_real]; ring
    have hr_bd : ‖r‖ ≤ C_R * |η| ^ 4 := h_rem u hu
    have hp_bd : ‖P η u‖ ≤ C_P * |η| := hP_bd u hu
    have hcs : |2 * ⟪P η u, r⟫_ℝ| ≤ 2 * (C_P * |η|) * (C_R * |η| ^ 4) := by
      rw [abs_mul, abs_of_nonneg zero_le_two]
      calc 2 * |⟪P η u, r⟫_ℝ| ≤ 2 * (‖P η u‖ * ‖r‖) :=
            mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) zero_le_two
        _ ≤ 2 * ((C_P * |η|) * (C_R * |η| ^ 4)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hp_bd hr_bd (norm_nonneg _) (by positivity)) zero_le_two
        _ = 2 * (C_P * |η|) * (C_R * |η| ^ 4) := by ring
    have hr2 : ‖r‖ ^ 2 ≤ C_R ^ 2 * |η| ^ 5 := by
      have h85 : |η| ^ 8 ≤ |η| ^ 5 := by
        have h3 : |η| ^ 3 ≤ 1 := pow_le_one₀ (abs_nonneg _) (by linarith)
        calc |η| ^ 8 = |η| ^ 5 * |η| ^ 3 := by ring
          _ ≤ |η| ^ 5 * 1 := mul_le_mul_of_nonneg_left h3 (by positivity)
          _ = |η| ^ 5 := mul_one _
      calc ‖r‖ ^ 2 ≤ (C_R * |η| ^ 4) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hr_bd 2
        _ = C_R ^ 2 * |η| ^ 8 := by ring
        _ ≤ C_R ^ 2 * |η| ^ 5 := mul_le_mul_of_nonneg_left h85 (sq_nonneg _)
    rw [hdiff_sq]
    have htri : |2 * ⟪P η u, r⟫_ℝ + ‖r‖ ^ 2| ≤ |2 * ⟪P η u, r⟫_ℝ| + ‖r‖ ^ 2 :=
      (abs_add_le (2 * ⟪P η u, r⟫_ℝ) (‖r‖ ^ 2)).trans_eq
        (by rw [abs_of_nonneg (sq_nonneg ‖r‖)])
    calc |2 * ⟪P η u, r⟫_ℝ + ‖r‖ ^ 2|
        ≤ |2 * ⟪P η u, r⟫_ℝ| + ‖r‖ ^ 2 := htri
      _ ≤ 2 * (C_P * |η|) * (C_R * |η| ^ 4) + C_R ^ 2 * |η| ^ 5 := add_le_add hcs hr2
      _ = (2 * C_P * C_R + C_R ^ 2) * |η| ^ 5 := by ring
  have hdiff_int : |∫ u in (0 : ℝ)..1, (err u - ‖P η u‖ ^ 2)| ≤
      (2 * C_P * C_R + C_R ^ 2) * |η| ^ 5 := by
    have hnb : ∀ u ∈ uIoc (0 : ℝ) 1,
        ‖err u - ‖P η u‖ ^ 2‖ ≤ (2 * C_P * C_R + C_R ^ 2) * |η| ^ 5 := fun u hu ↦ by
      rw [uIoc_of_le zero_le_one] at hu
      exact hdiff_pt u ⟨hu.1.le, hu.2⟩
    simpa only [Real.norm_eq_abs, sub_zero, abs_one, mul_one] using
      intervalIntegral.norm_integral_le_of_norm_le_const hnb
  have h56 : |-(4 / 9 : ℝ) * ⟪H₂, T₃⟫_ℝ * η ^ 5 + (1 / 7 : ℝ) * ‖T₃‖ ^ 2 * η ^ 6| ≤
      (2 * ‖H₂‖ * ‖T₃‖ + ‖T₃‖ ^ 2) * |η| ^ 5 := by
    have h_inner : |⟪H₂, T₃⟫_ℝ| ≤ ‖H₂‖ * ‖T₃‖ := abs_real_inner_le_norm H₂ T₃
    have ht1 : |-(4 / 9 : ℝ) * ⟪H₂, T₃⟫_ℝ * η ^ 5| ≤ 2 * ‖H₂‖ * ‖T₃‖ * |η| ^ 5 := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 / 9), abs_pow]
      have h49 : (4 / 9 : ℝ) * |⟪H₂, T₃⟫_ℝ| ≤ 2 * ‖H₂‖ * ‖T₃‖ := by
        nlinarith [norm_nonneg H₂, norm_nonneg T₃, h_inner]
      exact mul_le_mul_of_nonneg_right h49 (pow_nonneg (abs_nonneg η) 5)
    have ht2 : |(1 / 7 : ℝ) * ‖T₃‖ ^ 2 * η ^ 6| ≤ ‖T₃‖ ^ 2 * |η| ^ 5 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 7), abs_pow,
        abs_pow, abs_norm]
      have h6_5 : |η| ^ 6 ≤ |η| ^ 5 := by
        calc |η| ^ 6 = |η| ^ 5 * |η| := by ring
          _ ≤ |η| ^ 5 * 1 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = |η| ^ 5 := mul_one _
      calc (1 / 7 : ℝ) * ‖T₃‖ ^ 2 * |η| ^ 6
          ≤ 1 * ‖T₃‖ ^ 2 * |η| ^ 5 :=
            mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)) h6_5
              (by positivity) (by positivity)
        _ = ‖T₃‖ ^ 2 * |η| ^ 5 := by ring
    exact (abs_add_le _ _).trans (by linarith)
  rw [Real.norm_eq_abs (η ^ 5), abs_pow, Real.norm_eq_abs, h_unif_eq]
  have hid :
      (∫ u in (0 : ℝ)..1, err u) -
          ((1 / 3 : ℝ) * η ^ 2 * ‖J₁‖ ^ 2 - (2 / 3 : ℝ) * η ^ 3 * ⟪J₁, H₂⟫_ℝ +
            ((16 / 45 : ℝ) * ‖H₂‖ ^ 2 + (2 / 5 : ℝ) * ⟪J₁, T₃⟫_ℝ) * η ^ 4) =
        (∫ u in (0 : ℝ)..1, (err u - ‖P η u‖ ^ 2)) +
          (-(4 / 9 : ℝ) * ⟪H₂, T₃⟫_ℝ * η ^ 5 + (1 / 7 : ℝ) * ‖T₃‖ ^ 2 * η ^ 6) := by
    rw [intervalIntegral.integral_sub (herr_cont.intervalIntegrable 0 1)
      (hP_cont.intervalIntegrable 0 1), hP_int_eval]
    ring
  rw [hid]
  exact (abs_add_le _ _).trans (by
    calc |∫ u in (0 : ℝ)..1, (err u - ‖P η u‖ ^ 2)| +
            |-(4 / 9 : ℝ) * ⟪H₂, T₃⟫_ℝ * η ^ 5 + (1 / 7 : ℝ) * ‖T₃‖ ^ 2 * η ^ 6|
        ≤ (2 * C_P * C_R + C_R ^ 2) * |η| ^ 5 + (2 * ‖H₂‖ * ‖T₃‖ + ‖T₃‖ ^ 2) * |η| ^ 5 :=
          add_le_add hdiff_int h56
      _ = Q₅ * |η| ^ 5 := by dsimp only [Q₅]; ring)

/-- Variance expansion for `rampagePlusField`: for `ContDiff ℝ 3 F`, antithetic cancellation
eliminates all first-order Jacobian error, yielding variance `(1 / 45) * η⁴ * ‖D²F[F, F]‖² +
O(η⁵)` as `η → 0`. -/
theorem prop_estimation_error_rampage_plus {F : E → E} (hF : ContDiff ℝ 3 F) (θ : E) :
    let H₂ := iteratedFDeriv ℝ 2 F θ ![F θ, F θ]
    (fun η : ℝ ↦
        (∫ u, ‖rampagePlusField F η u θ - scaledLineIntegral F 2 η θ‖ ^ 2
            ∂TauCeti.Probability.uniformMeasure 0 1) -
          (1 / 45 : ℝ) * η ^ 4 * ‖H₂‖ ^ 2) =O[nhds (0 : ℝ)]
      (fun η : ℝ ↦ η ^ 5) := by
  intro H₂
  let J₁ : E := fderiv ℝ F θ (F θ)
  obtain ⟨C₁, hC₁_nn, hC₁⟩ := taylor_two_sided_line (n := 2) hF θ (F θ)
  obtain ⟨C₂, _, hC₂⟩ := line_integral_taylor_c3 hF θ
  let C_R : ℝ := 8 * C₁ + C₂
  let P : ℝ → ℝ → E := fun η u ↦ (η ^ 2 * (2 * u ^ 2 - 2 * u + 1 / 3)) • H₂
  let Q₅ : ℝ := 2 * ‖H₂‖ * C_R + C_R ^ 2
  rw [Asymptotics.isBigO_iff]
  refine ⟨Q₅, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with η hη
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hη
  have hη_le : |η| ≤ 1 / 2 := hη.le
  have h_arm : ∀ s ∈ Icc (0 : ℝ) 1,
      ‖F (θ - (2 * η * s) • F θ) - (F θ - (2 * η * s) • J₁ + (2 * η ^ 2 * s ^ 2) • H₂)‖ ≤
        8 * C₁ * |η| ^ 3 := by
    intro s hs
    have hmem : 2 * η * s ∈ Icc (-1 : ℝ) 1 := by
      have habs : |2 * η * s| ≤ 1 := by
        rw [abs_mul, abs_mul, abs_of_nonneg zero_le_two, abs_of_nonneg hs.1]
        nlinarith [abs_nonneg η, hs.1, hs.2, hη_le]
      exact abs_le.mp habs
    have h1 := hC₁ (2 * η * s) hmem
    rw [taylor_sum_eval_two] at h1
    have hpow_le : |2 * η * s| ^ 3 ≤ 8 * |η| ^ 3 := by
      rw [abs_mul, abs_mul, abs_of_nonneg zero_le_two, abs_of_nonneg hs.1]
      have hmul : 2 * |η| * s ≤ 2 * |η| := by nlinarith [abs_nonneg η, hs.2]
      calc (2 * |η| * s) ^ 3 ≤ (2 * |η|) ^ 3 :=
            pow_le_pow_left₀ (mul_nonneg (mul_nonneg zero_le_two (abs_nonneg η)) hs.1) hmul 3
        _ = 8 * |η| ^ 3 := by ring
    have hs2 : (2 * η * s) ^ 2 / 2 = 2 * η ^ 2 * s ^ 2 := by ring
    calc ‖F (θ - (2 * η * s) • F θ) - (F θ - (2 * η * s) • J₁ + (2 * η ^ 2 * s ^ 2) • H₂)‖
        = ‖F (θ - (2 * η * s) • F θ) -
            (F θ - (2 * η * s) • J₁ + ((2 * η * s) ^ 2 / 2) • H₂)‖ := by rw [hs2]
      _ ≤ C₁ * |2 * η * s| ^ 3 := h1
      _ ≤ C₁ * (8 * |η| ^ 3) := mul_le_mul_of_nonneg_left hpow_le hC₁_nn
      _ = 8 * C₁ * |η| ^ 3 := by ring
  have h_rem : ∀ u ∈ Icc (0 : ℝ) 1,
      ‖rampagePlusField F η u θ - scaledLineIntegral F 2 η θ - P η u‖ ≤ C_R * |η| ^ 3 := by
    intro u hu
    have ha1 := h_arm u hu
    have ha2 := h_arm (1 - u) ⟨sub_nonneg.mpr hu.2, sub_le_self 1 hu.1⟩
    have h2 := hC₂ η hη_le
    have havg :
        ‖(1 / 2 : ℝ) •
            ((F (θ - (2 * η * u) • F θ) - (F θ - (2 * η * u) • J₁ + (2 * η ^ 2 * u ^ 2) • H₂)) +
              (F (θ - (2 * η * (1 - u)) • F θ) -
                (F θ - (2 * η * (1 - u)) • J₁ + (2 * η ^ 2 * (1 - u) ^ 2) • H₂)))‖ ≤
          8 * C₁ * |η| ^ 3 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      have htri := (norm_add_le _ _).trans (add_le_add ha1 ha2)
      nlinarith
    have hid_u :
        rampagePlusField F η u θ - scaledLineIntegral F 2 η θ - P η u =
          (1 / 2 : ℝ) •
            ((F (θ - (2 * η * u) • F θ) - (F θ - (2 * η * u) • J₁ + (2 * η ^ 2 * u ^ 2) • H₂)) +
              (F (θ - (2 * η * (1 - u)) • F θ) -
                (F θ - (2 * η * (1 - u)) • J₁ + (2 * η ^ 2 * (1 - u) ^ 2) • H₂))) -
          (scaledLineIntegral F 2 η θ - (F θ - η • J₁ + ((2 / 3 : ℝ) * η ^ 2) • H₂)) := by
      rw [rampagePlusField_apply, rampageMid_apply, rampagePlusAntiMid_apply]
      dsimp only [P]
      module
    rw [hid_u]
    calc ‖_‖ ≤ 8 * C₁ * |η| ^ 3 + C₂ * |η| ^ 3 := (norm_sub_le _ _).trans (add_le_add havg h2)
      _ = C_R * |η| ^ 3 := by dsimp only [C_R]; ring
  have hP_bd : ∀ u ∈ Icc (0 : ℝ) 1, ‖P η u‖ ≤ ‖H₂‖ * |η| ^ 2 := by
    intro u hu
    dsimp only [P]
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_pow]
    have hq : |2 * u ^ 2 - 2 * u + 1 / 3| ≤ 1 := by
      have h1 : u ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
      exact abs_le.mpr ⟨by nlinarith [sq_nonneg (u - 1 / 2)], by nlinarith [hu.1, hu.2]⟩
    calc |η| ^ 2 * |2 * u ^ 2 - 2 * u + 1 / 3| * ‖H₂‖
        ≤ |η| ^ 2 * 1 * ‖H₂‖ := by gcongr
      _ = ‖H₂‖ * |η| ^ 2 := by ring
  have hP_int_eval : ∫ u in (0 : ℝ)..1, ‖P η u‖ ^ 2 = (1 / 45 : ℝ) * η ^ 4 * ‖H₂‖ ^ 2 := by
    have hexp : (fun u : ℝ ↦ ‖P η u‖ ^ 2) =
        fun u ↦ (η ^ 4 * ‖H₂‖ ^ 2) * (2 * u ^ 2 - 2 * u + 1 / 3) ^ 2 := by
      funext u; dsimp only [P]; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
    rw [hexp, intervalIntegral.integral_const_mul, integral_poly_moment_antithetic_sq]
    ring
  let err : ℝ → ℝ := fun u ↦ ‖rampagePlusField F η u θ - scaledLineIntegral F 2 η θ‖ ^ 2
  have herr_cont : Continuous err :=
    ((((hF.continuous.comp (continuous_const.sub
        ((continuous_const.mul continuous_id).smul continuous_const))).add
      (hF.continuous.comp (continuous_const.sub
        ((continuous_const.mul (continuous_const.sub continuous_id)).smul
          continuous_const)))).const_smul (1 / 2 : ℝ)).sub continuous_const).norm.pow 2
  have hP_cont : Continuous (fun u : ℝ ↦ ‖P η u‖ ^ 2) :=
    ((continuous_const.mul (((continuous_const.mul (continuous_pow 2)).sub
      (continuous_const.mul continuous_id)).add continuous_const)).smul
      continuous_const).norm.pow 2
  have h_unif_eq :
      ∫ u, err u ∂TauCeti.Probability.uniformMeasure 0 1 = ∫ u in (0 : ℝ)..1, err u := by
    rw [TauCeti.Probability.integral_uniformMeasure zero_le_one, sub_zero, inv_one, one_smul]
  have hdiff_pt : ∀ u ∈ Icc (0 : ℝ) 1, |err u - ‖P η u‖ ^ 2| ≤ Q₅ * |η| ^ 5 := by
    intro u hu
    let r : E := rampagePlusField F η u θ - scaledLineIntegral F 2 η θ - P η u
    have heq_sum : rampagePlusField F η u θ - scaledLineIntegral F 2 η θ = P η u + r := by
      dsimp only [r]; abel
    have hdiff_sq : err u - ‖P η u‖ ^ 2 = 2 * ⟪P η u, r⟫_ℝ + ‖r‖ ^ 2 := by
      dsimp only [err]; rw [heq_sum, norm_add_sq_real]; ring
    have hr_bd : ‖r‖ ≤ C_R * |η| ^ 3 := h_rem u hu
    have hp_bd : ‖P η u‖ ≤ ‖H₂‖ * |η| ^ 2 := hP_bd u hu
    have hcs : |2 * ⟪P η u, r⟫_ℝ| ≤ 2 * ‖H₂‖ * C_R * |η| ^ 5 := by
      rw [abs_mul, abs_of_nonneg zero_le_two]
      calc 2 * |⟪P η u, r⟫_ℝ| ≤ 2 * (‖P η u‖ * ‖r‖) :=
            mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) zero_le_two
        _ ≤ 2 * ((‖H₂‖ * |η| ^ 2) * (C_R * |η| ^ 3)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hp_bd hr_bd (norm_nonneg _) (by positivity)) zero_le_two
        _ = 2 * ‖H₂‖ * C_R * |η| ^ 5 := by ring
    have hr2 : ‖r‖ ^ 2 ≤ C_R ^ 2 * |η| ^ 5 := by
      have h65 : |η| ^ 6 ≤ |η| ^ 5 := by
        calc |η| ^ 6 = |η| ^ 5 * |η| := by ring
          _ ≤ |η| ^ 5 * 1 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = |η| ^ 5 := mul_one _
      calc ‖r‖ ^ 2 ≤ (C_R * |η| ^ 3) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hr_bd 2
        _ = C_R ^ 2 * |η| ^ 6 := by ring
        _ ≤ C_R ^ 2 * |η| ^ 5 := mul_le_mul_of_nonneg_left h65 (sq_nonneg _)
    rw [hdiff_sq]
    have htri : |2 * ⟪P η u, r⟫_ℝ + ‖r‖ ^ 2| ≤ |2 * ⟪P η u, r⟫_ℝ| + ‖r‖ ^ 2 :=
      (abs_add_le (2 * ⟪P η u, r⟫_ℝ) (‖r‖ ^ 2)).trans_eq
        (by rw [abs_of_nonneg (sq_nonneg ‖r‖)])
    calc |2 * ⟪P η u, r⟫_ℝ + ‖r‖ ^ 2|
        ≤ |2 * ⟪P η u, r⟫_ℝ| + ‖r‖ ^ 2 := htri
      _ ≤ 2 * ‖H₂‖ * C_R * |η| ^ 5 + C_R ^ 2 * |η| ^ 5 := add_le_add hcs hr2
      _ = Q₅ * |η| ^ 5 := by dsimp only [Q₅]; ring
  rw [Real.norm_eq_abs (η ^ 5), abs_pow, Real.norm_eq_abs, h_unif_eq, ← hP_int_eval,
    ← intervalIntegral.integral_sub (herr_cont.intervalIntegrable 0 1)
      (hP_cont.intervalIntegrable 0 1)]
  have hnb : ∀ u ∈ uIoc (0 : ℝ) 1, ‖err u - ‖P η u‖ ^ 2‖ ≤ Q₅ * |η| ^ 5 := fun u hu ↦ by
    rw [uIoc_of_le zero_le_one] at hu
    exact hdiff_pt u ⟨hu.1.le, hu.2⟩
  simpa only [Real.norm_eq_abs, sub_zero, abs_one, mul_one] using
    intervalIntegral.norm_integral_le_of_norm_le_const hnb

end EstimationProp

end Papers.arxiv_2603_22155
