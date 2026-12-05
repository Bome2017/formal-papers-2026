module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Castillo, S. Sadigova, "The lower
   envelope of ultraspherical polynomials", arXiv:2609.15473, https://arxiv.org/abs/2609.15473.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_15473/README.md.
-/

public import Papers.arxiv_2609_15473.AuxiliaryConnection

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Initial Cells, Laplace Moments, and the Legendre Counterexample

Formalizes Section 5, Appendix B, and the Section 6 Legendre counterexample of K. Castillo and
S. Sadigova, *"The lower envelope of ultraspherical polynomials"* (`arXiv:2609.15473`):

* Normalized Laplace integral representation `U_eq_laplace_expectation` on `[-1, 1]` and
  symmetric Beta even-moment formula `beta_even_moment`, together with explicit algebraic formulas
  for `U α n x` (`2 ≤ n ≤ 6`) in terms of `d = 2 * α + 2`.
* Higher-degree lower bounds `large_initial_degrees_first` (`-1 ≤ x ≤ xi α 1`) and
  `large_initial_degrees_second` (`xi α 1 ≤ x ≤ xi α 2`) for `7 ≤ n`, together with their strict
  refinements `large_initial_degrees_first_strict` and `large_initial_degrees_second_strict`.
* Low-degree (`0 ≤ n ≤ 6`) cell estimates `first_cell` and `second_cell` (Appendix B), along with
  their strict refinements `first_cell_strict_of_pos` and `second_cell_strict_of_pos` for
  `0 < α`.
* The Legendre (`α = 0`, `x = -1 / 3`) counterexample (`legendre_counterexample_values`,
  `legendre_counterexample_tail`, `legendre_counterexample_min_iff`,
  `legendre_counterexample_question_one`, `legendre_counterexample_not_mem_cell`,
  `legendre_counterexample_Q_signs`) refuting de Oliveira Filho's Question 1 and the interval
  condition at `α = 0`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped Nat

namespace Papers.arxiv_2609_15473

section LaplaceMomentsAndExplicitDegrees

/-- Beta normalization constant `Gamma (lam + 1 / 2) / (sqrt pi * Gamma lam)`. -/
noncomputable def betaNormConst (lam : ℝ) : ℝ :=
  Real.Gamma (lam + 1 / 2) / (Real.sqrt Real.pi * Real.Gamma lam)

/-- Definitional expansion of `betaNormConst`. -/
theorem betaNormConst_def (lam : ℝ) :
    betaNormConst lam = Real.Gamma (lam + 1 / 2) / (Real.sqrt Real.pi * Real.Gamma lam) :=
  (rfl)

/-- Positivity `0 < betaNormConst lam` for `0 < lam`. -/
theorem betaNormConst_pos {lam : ℝ} (hlam : 0 < lam) : 0 < betaNormConst lam := by
  rw [betaNormConst_def]
  exact div_pos (Real.Gamma_pos_of_pos (by linarith))
    (mul_pos (Real.sqrt_pos.mpr Real.pi_pos) (Real.Gamma_pos_of_pos hlam))

/-- Normalized Laplace integral representation of `U α n x` on `[-1, 1]` for `0 ≤ α`. -/
theorem U_eq_laplace_expectation {α : ℝ} (hα : 0 ≤ α) (n : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    U α n x = betaNormConst (α + 1 / 2) *
      ∫ s in (-1 : ℝ)..1,
        (((x : ℂ) + Complex.I * (s : ℂ) * (Real.sqrt (1 - x ^ 2) : ℂ)) ^ n).re *
          (1 - s ^ 2) ^ (α - 1 / 2) := by
  have hlap := congrArg Complex.re
    (Polynomial.eval_normJacobiPoly_symm_eq_laplace_integral (by linarith : (-1 : ℝ) / 2 < α) n hx)
  rw [Complex.ofReal_re, Complex.re_ofReal_mul] at hlap
  have hre := Complex.reCLM.intervalIntegral_comp_comm
    (Polynomial.intervalIntegrable_laplaceGegenbauer (by linarith : 0 < α + 1 / 2) x n)
  simp only [Complex.reCLM_apply, Complex.re_mul_ofReal] at hre
  have hexp : α + 1 / 2 - 1 = α - 1 / 2 := by ring
  simp_rw [hexp] at hre
  rw [U_def, hlap, ← hre, betaNormConst_def]
  congr 2
  ring_nf

private lemma intervalIntegrable_pow_mul_one_sub_sq_rpow {lam : ℝ} (hlam : 0 < lam) (m : ℕ) :
    IntervalIntegrable (fun s : ℝ ↦ s ^ m * (1 - s ^ 2) ^ (lam - 1)) volume (-1) 1 := by
  have hw : IntervalIntegrable (fun s : ℝ ↦ (1 - s ^ 2) ^ (lam - 1)) volume (-1) 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (-1 : ℝ) ≤ 1)).mpr
      (TauCeti.integrableOn_Ioo_one_sub_sq_rpow hlam)
  exact hw.continuousOn_mul (continuous_pow m).continuousOn

private lemma hasDerivAt_evenMomentPrimitive {lam : ℝ} (k : ℕ) {s : ℝ}
    (hs : s ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt
      (fun t : ℝ ↦ -(1 / (2 * lam)) * t ^ (2 * k + 1) * (1 - t ^ 2) ^ lam)
      (((2 * lam + 2 * (k : ℝ) + 1) / (2 * lam)) *
          (s ^ (2 * (k + 1)) * (1 - s ^ 2) ^ (lam - 1)) -
        ((2 * (k : ℝ) + 1) / (2 * lam)) * (s ^ (2 * k) * (1 - s ^ 2) ^ (lam - 1)))
      s := by
  have hs2 : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
  have hf1 : HasDerivAt (fun t : ℝ ↦ -(1 / (2 * lam)) * t ^ (2 * k + 1))
      (-(1 / (2 * lam)) * (((2 * k + 1 : ℕ) : ℝ) * s ^ (2 * k))) s := by
    simpa only [Nat.add_sub_cancel] using (hasDerivAt_pow (2 * k + 1) s).const_mul _
  have h1s : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-2 * s) s :=
    ((hasDerivAt_pow 2 s).const_sub 1).congr_deriv (by ring)
  have hf2 : HasDerivAt (fun t : ℝ ↦ (1 - t ^ 2) ^ lam)
      (lam * (1 - s ^ 2) ^ (lam - 1) * (-2 * s)) s :=
    (h1s.rpow_const (p := lam) (Or.inl hs2.ne')).congr_deriv (by ring)
  refine (hf1.mul hf2).congr_deriv ?_
  have hrpow : (1 - s ^ 2) ^ lam = (1 - s ^ 2) * (1 - s ^ 2) ^ (lam - 1) := by
    conv_lhs => rw [show lam = 1 + (lam - 1) by ring, Real.rpow_add hs2, Real.rpow_one]
  rw [hrpow, show 2 * (k + 1) = 2 * k + 2 by ring]
  push_cast
  rcases eq_or_ne lam 0 with rfl | hlam
  · simp
  · field_simp [hlam]
    ring

/-- Even-order moments of the symmetric Beta weight on `[-1, 1]` for `0 < lam`. -/
theorem beta_even_moment {lam : ℝ} (hlam : 0 < lam) (j : ℕ) :
    betaNormConst lam * ∫ s in (-1 : ℝ)..1, s ^ (2 * j) * (1 - s ^ 2) ^ (lam - 1) =
      ((Nat.doubleFactorial (2 * j - 1) : ℕ) : ℝ) /
        ∏ i ∈ Finset.range j, (2 * lam + 1 + 2 * (i : ℝ)) := by
  have hΓlam : 0 < Real.Gamma lam := Real.Gamma_pos_of_pos hlam
  have hΓhalf : 0 < Real.Gamma (lam + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  induction j with
  | zero =>
    have hint0 : ∫ s in (-1 : ℝ)..1, (1 - s ^ 2) ^ (lam - 1) =
        Real.sqrt Real.pi * Real.Gamma lam / Real.Gamma (lam + 1 / 2) := by
      rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
        integral_Ioc_eq_integral_Ioo, TauCeti.integral_Ioo_one_sub_sq_rpow hlam,
        ProbabilityTheory.beta, Real.Gamma_one_half_eq, add_comm (1 / 2 : ℝ) lam]
    simp only [mul_zero, pow_zero, one_mul, Nat.zero_sub, Nat.doubleFactorial, Nat.cast_one,
      Finset.range_zero, Finset.prod_empty, div_one, hint0, betaNormConst_def]
    field_simp [hΓlam.ne', hΓhalf.ne', hpi.ne']
  | succ k ih =>
    let F : ℝ → ℝ := fun t ↦ -(1 / (2 * lam)) * t ^ (2 * k + 1) * (1 - t ^ 2) ^ lam
    let F' : ℝ → ℝ := fun s ↦
      ((2 * lam + 2 * (k : ℝ) + 1) / (2 * lam)) *
          (s ^ (2 * (k + 1)) * (1 - s ^ 2) ^ (lam - 1)) -
        ((2 * (k : ℝ) + 1) / (2 * lam)) * (s ^ (2 * k) * (1 - s ^ 2) ^ (lam - 1))
    have hF_cont : ContinuousOn F (Set.Icc (-1 : ℝ) 1) := by
      have hr : Continuous fun t : ℝ ↦ (1 - t ^ 2) ^ lam :=
        (continuous_const.sub (continuous_pow 2)).rpow_const fun _ ↦ Or.inr hlam.le
      have hF : Continuous F := by dsimp only [F]; fun_prop
      exact hF.continuousOn
    have hF_neg1 : F (-1) = 0 := by simp [F, Real.zero_rpow hlam.ne']
    have hF_pos1 : F 1 = 0 := by simp [F, Real.zero_rpow hlam.ne']
    have hi1 := (intervalIntegrable_pow_mul_one_sub_sq_rpow hlam (2 * (k + 1))).const_mul
      ((2 * lam + 2 * (k : ℝ) + 1) / (2 * lam))
    have hi0 := (intervalIntegrable_pow_mul_one_sub_sq_rpow hlam (2 * k)).const_mul
      ((2 * (k : ℝ) + 1) / (2 * lam))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (f := F) (f' := F') (by norm_num : (-1 : ℝ) ≤ 1) hF_cont
      (fun s hs ↦ hasDerivAt_evenMomentPrimitive k hs) (hi1.sub hi0)
    rw [hF_pos1, hF_neg1, sub_self] at hftc
    dsimp only [F'] at hftc
    rw [intervalIntegral.integral_sub hi1 hi0, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at hftc
    set I1 : ℝ := ∫ s in (-1 : ℝ)..1, s ^ (2 * (k + 1)) * (1 - s ^ 2) ^ (lam - 1)
    set I0 : ℝ := ∫ s in (-1 : ℝ)..1, s ^ (2 * k) * (1 - s ^ 2) ^ (lam - 1)
    have hden_pos : 0 < 2 * lam + 2 * (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hI1 : I1 = ((2 * (k : ℝ) + 1) / (2 * lam + 2 * (k : ℝ) + 1)) * I0 := by
      have hsc : ((2 * lam + 2 * (k : ℝ) + 1) / (2 * lam)) * I1 =
          ((2 * (k : ℝ) + 1) / (2 * lam)) * I0 := by linarith
      field_simp [hlam.ne', hden_pos.ne'] at hsc ⊢
      linarith
    have hdf : ((Nat.doubleFactorial (2 * (k + 1) - 1) : ℕ) : ℝ) =
        (2 * (k : ℝ) + 1) * ((Nat.doubleFactorial (2 * k - 1) : ℕ) : ℝ) := by
      rcases k with _ | m
      · norm_num
      · rw [show 2 * (m + 1 + 1) - 1 = (2 * (m + 1) - 1) + 2 by omega,
          Nat.doubleFactorial_add_two, Nat.cast_mul]
        congr 1
        rw [show 2 * (m + 1) - 1 + 2 = 2 * (m + 1) + 1 by omega]
        push_cast
        ring
    change betaNormConst lam * I1 = _
    rw [hI1, mul_left_comm, ih, Finset.prod_range_succ, hdf]
    have hprod_ne : (∏ i ∈ Finset.range k, (2 * lam + 1 + 2 * (i : ℝ))) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
      have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      linarith
    field_simp [hden_pos.ne', hprod_ne]
    ring

/-- Explicit formula for `U α 2 x` in terms of `d = 2 * α + 2` for `0 ≤ α`. -/
theorem U_two {α : ℝ} (hα : 0 ≤ α) (x : ℝ) :
    let d : ℝ := 2 * α + 2
    U α 2 x = ((d + 1) * x ^ 2 - 1) / d := by
  intro d
  have hrec := ultraspherical_recurrence hα (by omega : 1 ≤ 1) x
  rw [U_one hα, Nat.sub_self, U_zero] at hrec
  have hd : 2 * α + 2 ≠ 0 := by linarith
  dsimp only [d]
  rw [eq_div_iff hd]
  linear_combination hrec

/-- Explicit formula for `U α 3 x` in terms of `d = 2 * α + 2` for `0 ≤ α`. -/
theorem U_three {α : ℝ} (hα : 0 ≤ α) (x : ℝ) :
    let d : ℝ := 2 * α + 2
    U α 3 x = ((d + 3) * x ^ 3 - 3 * x) / d := by
  intro d
  have hrec := ultraspherical_recurrence hα (by omega : 1 ≤ 2) x
  rw [show 2 - 1 = 1 by rfl, U_two hα, U_one hα] at hrec
  have hd : 2 * α + 2 ≠ 0 := by linarith
  have hd1 : 2 * α + 3 ≠ 0 := by linarith
  have hrec' := congrArg (· * (2 * α + 2)) hrec
  field_simp at hrec'
  dsimp only [d]
  rw [eq_div_iff hd]
  apply mul_left_cancel₀ hd1
  ring_nf at hrec' ⊢
  linear_combination hrec'

/-- Explicit formula for `U α 4 x` in terms of `d = 2 * α + 2` for `0 ≤ α`. -/
theorem U_four {α : ℝ} (hα : 0 ≤ α) (x : ℝ) :
    let d : ℝ := 2 * α + 2
    U α 4 x = ((d + 3) * (d + 5) * x ^ 4 - 6 * (d + 3) * x ^ 2 + 3) / (d * (d + 2)) := by
  intro d
  have hrec := ultraspherical_recurrence hα (by omega : 1 ≤ 3) x
  rw [show 3 - 1 = 2 by rfl, U_three hα, U_two hα] at hrec
  have hd : 2 * α + 2 ≠ 0 := by linarith
  have hd2 : 2 * α + 2 + 2 ≠ 0 := by linarith
  dsimp only [d]
  rw [eq_div_iff (mul_ne_zero hd hd2)]
  field_simp at hrec ⊢
  linear_combination hrec

/-- Explicit formula for `U α 5 x` in terms of `d = 2 * α + 2` for `0 ≤ α`. -/
theorem U_five {α : ℝ} (hα : 0 ≤ α) (x : ℝ) :
    let d : ℝ := 2 * α + 2
    U α 5 x =
      ((d + 5) * (d + 7) * x ^ 5 - 10 * (d + 5) * x ^ 3 + 15 * x) / (d * (d + 2)) := by
  intro d
  have hrec := ultraspherical_recurrence hα (by omega : 1 ≤ 4) x
  rw [show 4 - 1 = 3 by rfl, U_four hα, U_three hα] at hrec
  have hd : 2 * α + 2 ≠ 0 := by linarith
  have hd2 : 2 * α + 2 + 2 ≠ 0 := by linarith
  have hd3 : 2 * α + 5 ≠ 0 := by linarith
  have hrec' := congrArg (· * ((2 * α + 2) * (2 * α + 2 + 2))) hrec
  field_simp at hrec'
  dsimp only [d]
  rw [eq_div_iff (mul_ne_zero hd hd2)]
  apply mul_left_cancel₀ hd3
  ring_nf at hrec' ⊢
  linear_combination hrec'

/-- Explicit formula for `U α 6 x` in terms of `d = 2 * α + 2` for `0 ≤ α`. -/
theorem U_six {α : ℝ} (hα : 0 ≤ α) (x : ℝ) :
    let d : ℝ := 2 * α + 2
    U α 6 x =
      ((d + 5) * (d + 7) * (d + 9) * x ^ 6 - 15 * (d + 5) * (d + 7) * x ^ 4 +
        45 * (d + 5) * x ^ 2 - 15) / (d * (d + 2) * (d + 4)) := by
  intro d
  have hrec := ultraspherical_recurrence hα (by omega : 1 ≤ 5) x
  rw [show 5 - 1 = 4 by rfl, U_five hα, U_four hα] at hrec
  have hd : 2 * α + 2 ≠ 0 := by linarith
  have hd2 : 2 * α + 2 + 2 ≠ 0 := by linarith
  have hd4 : 2 * α + 2 + 4 ≠ 0 := by linarith
  dsimp only [d]
  rw [eq_div_iff (mul_ne_zero (mul_ne_zero hd hd2) hd4)]
  field_simp at hrec ⊢
  linear_combination hrec

end LaplaceMomentsAndExplicitDegrees

section LargeInitialDegrees

/-- First breakpoint magnitude `t0 d = 1 / (d + 1)` where `d = 2 * α + 2`. -/
noncomputable def t0 (d : ℝ) : ℝ :=
  1 / (d + 1)

/-- Definitional expansion of `t0`. -/
theorem t0_def (d : ℝ) : t0 d = 1 / (d + 1) :=
  (rfl)

/-- Second breakpoint `t1 d = 1 / (1 + sqrt (d + 4))` where `d = 2 * α + 2`. -/
noncomputable def t1 (d : ℝ) : ℝ :=
  1 / (1 + Real.sqrt (d + 4))

/-- Definitional expansion of `t1`. -/
theorem t1_def (d : ℝ) : t1 d = 1 / (1 + Real.sqrt (d + 4)) :=
  (rfl)

/-- First breakpoint `xi α 1 = -t0 (2 * α + 2)` for `0 ≤ α`. -/
theorem xi_one_eq {α : ℝ} (hα : 0 ≤ α) : xi α 1 = -t0 (2 * α + 2) := by
  rw [xi_one hα, t0_def]
  ring

/-- Second breakpoint `xi α 2 = t1 (2 * α + 2)` for `0 ≤ α`. -/
theorem xi_two_eq {α : ℝ} (hα : 0 ≤ α) : xi α 2 = t1 (2 * α + 2) := by
  rw [xi_two hα, t1_def]
  ring_nf

/-- Moment majorant `majorantM d t = E[(Y_t^3 + Y_t^4) / 2]` for `Y_t = t^2 + (1 - t^2) * S^2`. -/
noncomputable def majorantM (d t : ℝ) : ℝ :=
  (t ^ 6 * (1 + t ^ 2) +
    t ^ 4 * (1 - t ^ 2) * (3 + 4 * t ^ 2) / d +
    9 * t ^ 2 * (1 - t ^ 2) ^ 2 * (1 + 2 * t ^ 2) / (d * (d + 2)) +
    15 * (1 - t ^ 2) ^ 3 * (1 + 4 * t ^ 2) / (d * (d + 2) * (d + 4)) +
    105 * (1 - t ^ 2) ^ 4 / (d * (d + 2) * (d + 4) * (d + 6))) / 2

/-- Definitional expansion of `majorantM`. -/
theorem majorantM_def (d t : ℝ) :
    majorantM d t =
      (t ^ 6 * (1 + t ^ 2) +
        t ^ 4 * (1 - t ^ 2) * (3 + 4 * t ^ 2) / d +
        9 * t ^ 2 * (1 - t ^ 2) ^ 2 * (1 + 2 * t ^ 2) / (d * (d + 2)) +
        15 * (1 - t ^ 2) ^ 3 * (1 + 4 * t ^ 2) / (d * (d + 2) * (d + 4)) +
        105 * (1 - t ^ 2) ^ 4 / (d * (d + 2) * (d + 4) * (d + 6))) / 2 :=
  (rfl)

private lemma intervalIntegrable_majorantIntegrand {α : ℝ} (hα : 0 ≤ α) (t : ℝ) :
    IntervalIntegrable
      (fun s : ℝ ↦
        (((t ^ 2 + (1 - t ^ 2) * s ^ 2) ^ 3 +
          (t ^ 2 + (1 - t ^ 2) * s ^ 2) ^ 4) / 2) * (1 - s ^ 2) ^ (α - 1 / 2))
      volume (-1) 1 := by
  have hc : Continuous fun s : ℝ ↦
      ((t ^ 2 + (1 - t ^ 2) * s ^ 2) ^ 3 + (t ^ 2 + (1 - t ^ 2) * s ^ 2) ^ 4) / 2 := by
    fun_prop
  have hw : IntervalIntegrable (fun s : ℝ ↦ (1 - s ^ 2) ^ (α - 1 / 2)) volume (-1) 1 := by
    simpa only [show α + 1 / 2 - 1 = α - 1 / 2 by ring] using
      (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (-1 : ℝ) ≤ 1)).mpr
        (TauCeti.integrableOn_Ioo_one_sub_sq_rpow (by linarith : 0 < α + 1 / 2))
  exact hw.continuousOn_mul hc.continuousOn

private lemma majorantM_eq_integral {α : ℝ} (hα : 0 ≤ α) (t : ℝ) :
    majorantM (2 * α + 2) t = betaNormConst (α + 1 / 2) *
      ∫ s in (-1 : ℝ)..1,
        (((t ^ 2 + (1 - t ^ 2) * s ^ 2) ^ 3 +
          (t ^ 2 + (1 - t ^ 2) * s ^ 2) ^ 4) / 2) * (1 - s ^ 2) ^ (α - 1 / 2) := by
  set lam : ℝ := α + 1 / 2
  have hlam : 0 < lam := by dsimp [lam]; linarith
  set u : ℝ := t ^ 2
  set v : ℝ := 1 - t ^ 2
  set c0 : ℝ := u ^ 3 * (1 + u) / 2
  set c1 : ℝ := u ^ 2 * v * (3 + 4 * u) / 2
  set c2 : ℝ := 3 * u * v ^ 2 * (1 + 2 * u) / 2
  set c3 : ℝ := v ^ 3 * (1 + 4 * u) / 2
  set c4 : ℝ := v ^ 4 / 2
  let w : ℝ → ℝ := fun s ↦ (1 - s ^ 2) ^ (lam - 1)
  have hexp : ∀ s : ℝ,
      (((u + v * s ^ 2) ^ 3 + (u + v * s ^ 2) ^ 4) / 2) * (1 - s ^ 2) ^ (α - 1 / 2) =
        c0 * (s ^ (2 * 0) * w s) + c1 * (s ^ (2 * 1) * w s) + c2 * (s ^ (2 * 2) * w s) +
          c3 * (s ^ (2 * 3) * w s) + c4 * (s ^ (2 * 4) * w s) := by
    intro s
    have hw : (1 - s ^ 2) ^ (α - 1 / 2) = w s := by
      dsimp [w, lam]; rw [show α + 1 / 2 - 1 = α - 1 / 2 by ring]
    rw [hw]
    dsimp [c0, c1, c2, c3, c4]
    ring
  have hi0 := (intervalIntegrable_pow_mul_one_sub_sq_rpow hlam (2 * 0)).const_mul c0
  have hi1 := (intervalIntegrable_pow_mul_one_sub_sq_rpow hlam (2 * 1)).const_mul c1
  have hi2 := (intervalIntegrable_pow_mul_one_sub_sq_rpow hlam (2 * 2)).const_mul c2
  have hi3 := (intervalIntegrable_pow_mul_one_sub_sq_rpow hlam (2 * 3)).const_mul c3
  have hi4 := (intervalIntegrable_pow_mul_one_sub_sq_rpow hlam (2 * 4)).const_mul c4
  rw [intervalIntegral.integral_congr fun s _ ↦ hexp s,
    intervalIntegral.integral_add (((hi0.add hi1).add hi2).add hi3) hi4,
    intervalIntegral.integral_add ((hi0.add hi1).add hi2) hi3,
    intervalIntegral.integral_add (hi0.add hi1) hi2,
    intervalIntegral.integral_add hi0 hi1,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  simp only [mul_add, ← mul_assoc, mul_comm (betaNormConst lam) c0,
    mul_comm (betaNormConst lam) c1, mul_comm (betaNormConst lam) c2,
    mul_comm (betaNormConst lam) c3, mul_comm (betaNormConst lam) c4]
  simp only [mul_assoc, beta_even_moment hlam 0, beta_even_moment hlam 1,
    beta_even_moment hlam 2, beta_even_moment hlam 3, beta_even_moment hlam 4]
  simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  norm_num [Nat.doubleFactorial]
  set d : ℝ := 2 * α + 2
  have hd0 : d ≠ 0 := by dsimp [d]; linarith
  have hd2 : d + 2 ≠ 0 := by dsimp [d]; linarith
  have hd4 : d + 4 ≠ 0 := by dsimp [d]; linarith
  have hd6 : d + 6 ≠ 0 := by dsimp [d]; linarith
  have h1 : 2 * lam + 1 = d := by dsimp [lam, d]; ring
  rw [h1, majorantM_def]
  dsimp [c0, c1, c2, c3, c4, u, v]
  field_simp [hd0, hd2, hd4, hd6]
  ring

private lemma neg_majorantM_le_U {α : ℝ} (hα : 0 ≤ α) {n : ℕ} (hn : 7 ≤ n) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    -majorantM (2 * α + 2) |x| ≤ U α n x := by
  have hlam : 0 < α + 1 / 2 := by linarith
  rw [majorantM_eq_integral hα |x|, U_eq_laplace_expectation hα n hx, ← mul_neg,
    ← intervalIntegral.integral_neg]
  refine mul_le_mul_of_nonneg_left ?_ (betaNormConst_pos hlam).le
  refine intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1)
    (intervalIntegrable_majorantIntegrand hα |x|).neg
    (by simpa only [show α + 1 / 2 - 1 = α - 1 / 2 by ring] using
      Polynomial.intervalIntegrable_re_laplaceGegenbauer hlam x n) fun s hs ↦ ?_
  have hs2 : 0 ≤ 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
  have hx2 : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hw : 0 ≤ (1 - s ^ 2) ^ (α - 1 / 2) := Real.rpow_nonneg hs2 _
  set y : ℝ := Real.sqrt (1 - x ^ 2)
  set z : ℂ := (x : ℂ) + Complex.I * (s : ℂ) * (y : ℂ)
  have hnsq : Complex.normSq z = x ^ 2 + (s * y) ^ 2 := by
    rw [show z = (x : ℂ) + ((s * y : ℝ) : ℂ) * Complex.I by
      dsimp only [z]; push_cast; ring]
    exact Complex.normSq_add_mul_I x (s * y)
  set Y : ℝ := |x| ^ 2 + (1 - |x| ^ 2) * s ^ 2
  have hznorm_sq : ‖z‖ ^ 2 = Y := by
    rw [← Complex.normSq_eq_norm_sq, hnsq, mul_pow, Real.sq_sqrt hx2]
    dsimp [Y]
    rw [sq_abs]
    ring
  have hY_le : Y ≤ 1 := by
    have hax : |x| ^ 2 ≤ 1 := by rw [sq_abs]; nlinarith [hx.1, hx.2]
    have hs1 : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
    dsimp [Y]
    nlinarith
  have hznorm : ‖z‖ ≤ 1 := by nlinarith [norm_nonneg z]
  have hpow7 : ‖z‖ ^ n ≤ ‖z‖ ^ 7 := pow_le_pow_of_le_one (norm_nonneg z) hznorm hn
  have h7_le : ‖z‖ ^ 7 ≤ (Y ^ 3 + Y ^ 4) / 2 := by
    have h6 : Y ^ 3 = ‖z‖ ^ 6 := by rw [← hznorm_sq]; ring
    have h8 : Y ^ 4 = ‖z‖ ^ 8 := by rw [← hznorm_sq]; ring
    have hsq : 0 ≤ ‖z‖ ^ 6 * (‖z‖ - 1) ^ 2 := by positivity
    linarith
  have hre : -((z ^ n).re) ≤ (Y ^ 3 + Y ^ 4) / 2 := by
    calc -((z ^ n).re)
        ≤ |(z ^ n).re| := neg_le_abs _
      _ ≤ ‖z ^ n‖ := Complex.abs_re_le_norm _
      _ = ‖z‖ ^ n := norm_pow z n
      _ ≤ (Y ^ 3 + Y ^ 4) / 2 := hpow7.trans h7_le
  change -(((Y ^ 3 + Y ^ 4) / 2) * (1 - s ^ 2) ^ (α - 1 / 2)) ≤
    ((z ^ n).re) * (1 - s ^ 2) ^ (α - 1 / 2)
  rw [← neg_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) hw

private lemma majorantM_convexOn {α : ℝ} (hα : 0 ≤ α) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (majorantM (2 * α + 2)) := by
  refine ⟨convex_Icc 0 1, fun t1 ht1 t2 ht2 a b ha hb hab ↦ ?_⟩
  have hlam : 0 < α + 1 / 2 := by linarith
  set t : ℝ := a * t1 + b * t2
  change majorantM (2 * α + 2) t ≤
    a * majorantM (2 * α + 2) t1 + b * majorantM (2 * α + 2) t2
  rw [majorantM_eq_integral hα t, majorantM_eq_integral hα t1, majorantM_eq_integral hα t2]
  have hi1 := (intervalIntegrable_majorantIntegrand hα t1).const_mul a
  have hi2 := (intervalIntegrable_majorantIntegrand hα t2).const_mul b
  rw [mul_left_comm a, mul_left_comm b, ← mul_add, ← intervalIntegral.integral_const_mul a,
    ← intervalIntegral.integral_const_mul b, ← intervalIntegral.integral_add hi1 hi2]
  refine mul_le_mul_of_nonneg_left ?_ (betaNormConst_pos hlam).le
  refine intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1)
    (intervalIntegrable_majorantIntegrand hα t) (hi1.add hi2) fun s hs ↦ ?_
  have hs2 : 0 ≤ 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
  have hw : 0 ≤ (1 - s ^ 2) ^ (α - 1 / 2) := Real.rpow_nonneg hs2 _
  set Y : ℝ := t ^ 2 + (1 - t ^ 2) * s ^ 2
  set Y1 : ℝ := t1 ^ 2 + (1 - t1 ^ 2) * s ^ 2
  set Y2 : ℝ := t2 ^ 2 + (1 - t2 ^ 2) * s ^ 2
  have hY_nonneg : 0 ≤ Y := by dsimp [Y]; nlinarith [sq_nonneg t, sq_nonneg s]
  have hY1_nonneg : 0 ≤ Y1 := by dsimp [Y1]; nlinarith [sq_nonneg t1, sq_nonneg s]
  have hY2_nonneg : 0 ≤ Y2 := by dsimp [Y2]; nlinarith [sq_nonneg t2, sq_nonneg s]
  have htsq : t ^ 2 ≤ a * t1 ^ 2 + b * t2 ^ 2 := by
    have hdiff : (a * t1 ^ 2 + b * t2 ^ 2) - t ^ 2 = a * b * (t1 - t2) ^ 2 := by
      calc (a * t1 ^ 2 + b * t2 ^ 2) - (a * t1 + b * t2) ^ 2
          = (a + b) * (a * t1 ^ 2 + b * t2 ^ 2) - (a * t1 + b * t2) ^ 2 := by rw [hab, one_mul]
        _ = a * b * (t1 - t2) ^ 2 := by ring
    have hpos : 0 ≤ a * b * (t1 - t2) ^ 2 := by positivity
    linarith
  have hY_le : Y ≤ a * Y1 + b * Y2 := by
    have h1 : Y = (1 - s ^ 2) * t ^ 2 + s ^ 2 := by dsimp [Y]; ring
    have h2 : a * Y1 + b * Y2 = (1 - s ^ 2) * (a * t1 ^ 2 + b * t2 ^ 2) + (a + b) * s ^ 2 := by
      dsimp [Y1, Y2]; ring
    rw [h1, h2, hab, one_mul]
    linarith [mul_le_mul_of_nonneg_left htsq hs2]
  have hpow3 : Y ^ 3 ≤ a * Y1 ^ 3 + b * Y2 ^ 3 := by
    have hm : Y ^ 3 ≤ (a * Y1 + b * Y2) ^ 3 := pow_le_pow_left₀ hY_nonneg hY_le 3
    have hc := (convexOn_pow 3).2 (Set.mem_Ici.mpr hY1_nonneg) (Set.mem_Ici.mpr hY2_nonneg)
      ha hb hab
    exact hm.trans hc
  have hpow4 : Y ^ 4 ≤ a * Y1 ^ 4 + b * Y2 ^ 4 := by
    have hm : Y ^ 4 ≤ (a * Y1 + b * Y2) ^ 4 := pow_le_pow_left₀ hY_nonneg hY_le 4
    have hc := (convexOn_pow 4).2 (Set.mem_Ici.mpr hY1_nonneg) (Set.mem_Ici.mpr hY2_nonneg)
      ha hb hab
    exact hm.trans hc
  have hineq : (Y ^ 3 + Y ^ 4) / 2 ≤ a * ((Y1 ^ 3 + Y1 ^ 4) / 2) + b * ((Y2 ^ 3 + Y2 ^ 4) / 2) := by
    linarith
  have hcomb : a * (((Y1 ^ 3 + Y1 ^ 4) / 2) * (1 - s ^ 2) ^ (α - 1 / 2)) +
      b * (((Y2 ^ 3 + Y2 ^ 4) / 2) * (1 - s ^ 2) ^ (α - 1 / 2)) =
      (a * ((Y1 ^ 3 + Y1 ^ 4) / 2) + b * ((Y2 ^ 3 + Y2 ^ 4) / 2)) *
        (1 - s ^ 2) ^ (α - 1 / 2) := by
    ring
  rw [hcomb]
  exact mul_le_mul_of_nonneg_right hineq hw

private lemma majorantM_one (d : ℝ) : majorantM d 1 = 1 := by
  rw [majorantM_def]
  norm_num

private lemma majorantM_t0_lt {d : ℝ} (hd : 2 ≤ d) : majorantM d (t0 d) < t0 d := by
  set a : ℝ := d - 2
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have hd_eq : d = a + 2 := by dsimp [a]; ring
  rw [hd_eq, t0_def, majorantM_def]
  have ha3 : a + 3 ≠ 0 := by linarith
  have ha2 : a + 2 ≠ 0 := by linarith
  have ha4 : a + 4 ≠ 0 := by linarith
  have ha6 : a + 6 ≠ 0 := by linarith
  have ha8 : a + 8 ≠ 0 := by linarith
  have hid :
      1 / (a + 2 + 1) -
        ((1 / (a + 2 + 1)) ^ 6 * (1 + (1 / (a + 2 + 1)) ^ 2) +
          (1 / (a + 2 + 1)) ^ 4 * (1 - (1 / (a + 2 + 1)) ^ 2) *
            (3 + 4 * (1 / (a + 2 + 1)) ^ 2) / (a + 2) +
          9 * (1 / (a + 2 + 1)) ^ 2 * (1 - (1 / (a + 2 + 1)) ^ 2) ^ 2 *
            (1 + 2 * (1 / (a + 2 + 1)) ^ 2) / ((a + 2) * (a + 2 + 2)) +
          15 * (1 - (1 / (a + 2 + 1)) ^ 2) ^ 3 * (1 + 4 * (1 / (a + 2 + 1)) ^ 2) /
            ((a + 2) * (a + 2 + 2) * (a + 2 + 4)) +
          105 * (1 - (1 / (a + 2 + 1)) ^ 2) ^ 4 /
            ((a + 2) * (a + 2 + 2) * (a + 2 + 4) * (a + 2 + 6))) / 2 =
      (2 * a ^ 8 + 64 * a ^ 7 + 855 * a ^ 6 + 6129 * a ^ 5 + 25545 * a ^ 4 +
        62399 * a ^ 3 + 83886 * a ^ 2 + 50144 * a + 3968) /
        (2 * (a + 3) ^ 7 * (a + 6) * (a + 8)) := by
    field_simp [ha3, ha2, ha4, ha6, ha8]
    ring
  have hpos : 0 < (2 * a ^ 8 + 64 * a ^ 7 + 855 * a ^ 6 + 6129 * a ^ 5 + 25545 * a ^ 4 +
      62399 * a ^ 3 + 83886 * a ^ 2 + 50144 * a + 3968) /
      (2 * (a + 3) ^ 7 * (a + 6) * (a + 8)) := by
    positivity
  linarith

private lemma majorantM_lt_of_Ico {α : ℝ} (hα : 0 ≤ α) {t : ℝ}
    (ht1 : t0 (2 * α + 2) ≤ t) (ht2 : t < 1) :
    majorantM (2 * α + 2) t < t := by
  set d : ℝ := 2 * α + 2
  have hd : 2 ≤ d := by dsimp [d]; linarith
  have ht0_pos : 0 < t0 d := by rw [t0_def]; positivity
  have ht0_lt1 : t0 d < 1 := by rw [t0_def, div_lt_one (by linarith)]; linarith
  have hden : 0 < 1 - t0 d := sub_pos.mpr ht0_lt1
  set u : ℝ := (1 - t) / (1 - t0 d)
  set v : ℝ := (t - t0 d) / (1 - t0 d)
  have hu_pos : 0 < u := div_pos (sub_pos.mpr ht2) hden
  have hv_nonneg : 0 ≤ v := div_nonneg (sub_nonneg.mpr ht1) hden.le
  have huv : u + v = 1 := by dsimp [u, v]; field_simp [hden.ne']; ring
  have ht_eq : u * t0 d + v * 1 = t := by dsimp [u, v]; field_simp [hden.ne']; ring
  have hconv := (majorantM_convexOn hα).2
    (⟨ht0_pos.le, ht0_lt1.le⟩ : t0 d ∈ Set.Icc (0 : ℝ) 1)
    (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1)
    hu_pos.le hv_nonneg huv
  simp only [smul_eq_mul] at hconv
  rw [ht_eq, majorantM_one] at hconv
  have hstrict : u * majorantM d (t0 d) < u * t0 d :=
    mul_lt_mul_of_pos_left (majorantM_t0_lt hd) hu_pos
  linarith

/-- Strict lower bound `x < U α n x` for `7 ≤ n` on `(-1, xi α 1]` when `0 ≤ α`. -/
theorem large_initial_degrees_first_strict {α : ℝ} (hα : 0 ≤ α) {n : ℕ} (hn : 7 ≤ n)
    {x : ℝ} (hx1 : -1 < x) (hx2 : x ≤ xi α 1) :
    x < U α n x := by
  rw [xi_one_eq hα, t0_def] at hx2
  have ht0_pos : 0 < 1 / (2 * α + 2 + 1) := by positivity
  have hx_mem : x ∈ Set.Icc (-1 : ℝ) 1 := ⟨hx1.le, by linarith⟩
  have hnegU := neg_majorantM_le_U hα hn hx_mem
  have hx_neg : x < 0 := by linarith
  rw [abs_of_neg hx_neg] at hnegU
  have hM := majorantM_lt_of_Ico hα (by rw [t0_def]; linarith : t0 (2 * α + 2) ≤ -x)
    (by linarith : -x < 1)
  linarith

/-- Lower bound `x ≤ U α n x` for `7 ≤ n` on `[-1, xi α 1]` when `0 ≤ α`. -/
theorem large_initial_degrees_first {α : ℝ} (hα : 0 ≤ α) {n : ℕ} (hn : 7 ≤ n)
    {x : ℝ} (hx1 : -1 ≤ x) (hx2 : x ≤ xi α 1) :
    x ≤ U α n x := by
  rcases eq_or_lt_of_le hx1 with rfl | hlt
  · rw [U_eval_neg_one hα]
    rcases neg_one_pow_eq_or ℝ n with h | h <;> linarith
  · exact (large_initial_degrees_first_strict hα hn hlt hx2).le

private lemma majorantM_sqrt_antitone {α : ℝ} (hα : 0 ≤ α) {y1 y2 : ℝ}
    (hy1 : 0 ≤ y1) (hy12 : y1 ≤ y2) (hy2 : y2 ≤ 1) :
    majorantM (2 * α + 2) (Real.sqrt y1) ≤ majorantM (2 * α + 2) (Real.sqrt y2) := by
  have hlam : 0 < α + 1 / 2 := by linarith
  rw [majorantM_eq_integral hα (Real.sqrt y1), majorantM_eq_integral hα (Real.sqrt y2)]
  refine mul_le_mul_of_nonneg_left ?_ (betaNormConst_pos hlam).le
  refine intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1)
    (intervalIntegrable_majorantIntegrand hα (Real.sqrt y1))
    (intervalIntegrable_majorantIntegrand hα (Real.sqrt y2)) fun s hs ↦ ?_
  have hs2 : 0 ≤ 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
  have hw : 0 ≤ (1 - s ^ 2) ^ (α - 1 / 2) := Real.rpow_nonneg hs2 _
  rw [Real.sq_sqrt hy1, Real.sq_sqrt (hy1.trans hy12)]
  set Y1 : ℝ := y1 + (1 - y1) * s ^ 2
  set Y2 : ℝ := y2 + (1 - y2) * s ^ 2
  have hY1_nonneg : 0 ≤ Y1 := by dsimp [Y1]; nlinarith [sq_nonneg s]
  have hY12 : Y1 ≤ Y2 := by
    have hdiff : Y2 - Y1 = (y2 - y1) * (1 - s ^ 2) := by dsimp [Y1, Y2]; ring
    linarith [mul_nonneg (sub_nonneg.mpr hy12) hs2]
  have hpow3 : Y1 ^ 3 ≤ Y2 ^ 3 := pow_le_pow_left₀ hY1_nonneg hY12 3
  have hpow4 : Y1 ^ 4 ≤ Y2 ^ 4 := pow_le_pow_left₀ hY1_nonneg hY12 4
  exact mul_le_mul_of_nonneg_right (by linarith) hw

private lemma majorantM_le_cube_integral {α : ℝ} (hα : 0 ≤ α) {t : ℝ} (ht : t ^ 2 ≤ 1) :
    majorantM (2 * α + 2) t ≤
      t ^ 6 + 3 * t ^ 4 * (1 - t ^ 2) / (2 * α + 2) +
        9 * t ^ 2 * (1 - t ^ 2) ^ 2 / ((2 * α + 2) * (2 * α + 4)) +
        15 * (1 - t ^ 2) ^ 3 / ((2 * α + 2) * (2 * α + 4) * (2 * α + 6)) := by
  set d : ℝ := 2 * α + 2
  have hd : 2 ≤ d := by dsimp [d]; linarith
  have hlam : 0 < α + 1 / 2 := by linarith
  set u : ℝ := t ^ 2
  set v : ℝ := 1 - t ^ 2
  let w : ℝ → ℝ := fun s ↦ (1 - s ^ 2) ^ (α + 1 / 2 - 1)
  have hc0 := (intervalIntegrable_pow_mul_one_sub_sq_rpow hlam (2 * 0)).const_mul (u ^ 3)
  have hc1 := (intervalIntegrable_pow_mul_one_sub_sq_rpow hlam (2 * 1)).const_mul (3 * u ^ 2 * v)
  have hc2 := (intervalIntegrable_pow_mul_one_sub_sq_rpow hlam (2 * 2)).const_mul (3 * u * v ^ 2)
  have hc3 := (intervalIntegrable_pow_mul_one_sub_sq_rpow hlam (2 * 3)).const_mul (v ^ 3)
  have hcube_eq : ∀ s : ℝ,
      (t ^ 2 + (1 - t ^ 2) * s ^ 2) ^ 3 * (1 - s ^ 2) ^ (α - 1 / 2) =
        u ^ 3 * (s ^ (2 * 0) * w s) + 3 * u ^ 2 * v * (s ^ (2 * 1) * w s) +
          3 * u * v ^ 2 * (s ^ (2 * 2) * w s) + v ^ 3 * (s ^ (2 * 3) * w s) := by
    intro s
    have hw : (1 - s ^ 2) ^ (α - 1 / 2) = w s := by
      dsimp [w]; rw [show α + 1 / 2 - 1 = α - 1 / 2 by ring]
    rw [hw]; dsimp [u, v]; ring
  have hint_cube : IntervalIntegrable
      (fun s : ℝ ↦ (t ^ 2 + (1 - t ^ 2) * s ^ 2) ^ 3 * (1 - s ^ 2) ^ (α - 1 / 2))
      volume (-1) 1 := by
    rw [intervalIntegrable_congr fun s _ ↦ hcube_eq s]
    exact ((hc0.add hc1).add hc2).add hc3
  have hle_int : majorantM d t ≤ betaNormConst (α + 1 / 2) *
      ∫ s in (-1 : ℝ)..1, (t ^ 2 + (1 - t ^ 2) * s ^ 2) ^ 3 * (1 - s ^ 2) ^ (α - 1 / 2) := by
    rw [show majorantM d t = majorantM (2 * α + 2) t from rfl, majorantM_eq_integral hα t]
    refine mul_le_mul_of_nonneg_left ?_ (betaNormConst_pos hlam).le
    refine intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1)
      (intervalIntegrable_majorantIntegrand hα t) hint_cube fun s hs ↦ ?_
    have hs2 : 0 ≤ 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
    have hw : 0 ≤ (1 - s ^ 2) ^ (α - 1 / 2) := Real.rpow_nonneg hs2 _
    set Y : ℝ := t ^ 2 + (1 - t ^ 2) * s ^ 2
    have hY_nonneg : 0 ≤ Y := by dsimp [Y]; nlinarith [sq_nonneg t, sq_nonneg s]
    have hY_le : Y ≤ 1 := by
      have hdiff : 1 - Y = (1 - t ^ 2) * (1 - s ^ 2) := by dsimp [Y]; ring
      nlinarith [sub_nonneg.mpr ht, hs2]
    have hY4 : Y ^ 4 ≤ Y ^ 3 := by
      have hdiff : Y ^ 3 - Y ^ 4 = Y ^ 3 * (1 - Y) := by ring
      nlinarith [pow_nonneg hY_nonneg 3]
    exact mul_le_mul_of_nonneg_right (by linarith) hw
  have hrhs : betaNormConst (α + 1 / 2) *
      ∫ s in (-1 : ℝ)..1, (t ^ 2 + (1 - t ^ 2) * s ^ 2) ^ 3 * (1 - s ^ 2) ^ (α - 1 / 2) =
      t ^ 6 + 3 * t ^ 4 * (1 - t ^ 2) / d +
        9 * t ^ 2 * (1 - t ^ 2) ^ 2 / (d * (d + 2)) +
        15 * (1 - t ^ 2) ^ 3 / (d * (d + 2) * (d + 4)) := by
    rw [intervalIntegral.integral_congr fun s _ ↦ hcube_eq s,
      intervalIntegral.integral_add ((hc0.add hc1).add hc2) hc3,
      intervalIntegral.integral_add (hc0.add hc1) hc2, intervalIntegral.integral_add hc0 hc1,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    simp only [mul_add, ← mul_assoc, mul_comm (betaNormConst (α + 1 / 2)) (u ^ 3),
      mul_comm (betaNormConst (α + 1 / 2)) (3 * u ^ 2 * v),
      mul_comm (betaNormConst (α + 1 / 2)) (3 * u * v ^ 2),
      mul_comm (betaNormConst (α + 1 / 2)) (v ^ 3)]
    simp only [mul_assoc, beta_even_moment hlam 0, beta_even_moment hlam 1,
      beta_even_moment hlam 2, beta_even_moment hlam 3, Finset.prod_range_succ,
      Finset.range_zero, Finset.prod_empty, one_mul, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
    norm_num [Nat.doubleFactorial]
    have hd0 : d ≠ 0 := by linarith
    have hd2 : d + 2 ≠ 0 := by linarith
    have hd4 : d + 4 ≠ 0 := by linarith
    rw [show 2 * (α + 1 / 2) + 1 = d by dsimp [d]; ring]
    dsimp [u, v]; field_simp [hd0, hd2, hd4]; ring
  have hres := hle_int.trans_eq hrhs
  convert hres using 1; dsimp [d]; ring

private lemma quadratic_majorant_t1_pos {α : ℝ} (hα : 0 ≤ α)
    (ht : t0 (2 * α + 2) ≤ t1 (2 * α + 2)) :
    0 < (1 - (2 * α + 3) * t1 (2 * α + 2) ^ 2) / (2 * α + 2) -
      majorantM (2 * α + 2) (t1 (2 * α + 2)) := by
  set d : ℝ := 2 * α + 2
  have hd : 2 ≤ d := by dsimp [d]; linarith
  set ρ : ℝ := Real.sqrt (d + 4)
  have hρ2 : ρ ^ 2 = d + 4 := Real.sq_sqrt (by linarith)
  have hρ_gt : 2 < ρ := by nlinarith [Real.sqrt_nonneg (d + 4)]
  have ht1_sq : t1 d ^ 2 ≤ 1 := by
    rw [t1_def]; change (1 / (1 + ρ)) ^ 2 ≤ 1
    have h0 : 0 ≤ 1 / (1 + ρ) := by positivity
    have h1 : 1 / (1 + ρ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    nlinarith
  have hle := majorantM_le_cube_integral hα ht1_sq
  have hdt : t0 d ≤ t1 d := ht; rw [t0_def, t1_def] at hdt
  have hρ_quad : 0 ≤ ρ ^ 2 - ρ - 4 := by
    have h2 : 1 + ρ ≤ d + 1 := (one_div_le_one_div (by linarith) (by linarith)).mp hdt; linarith
  have hd_eq : d = ρ ^ 2 - 4 := by linarith
  have hid :
      (1 - (d + 1) * (1 / (1 + ρ)) ^ 2) / d -
        ((1 / (1 + ρ)) ^ 6 + 3 * (1 / (1 + ρ)) ^ 4 * (1 - (1 / (1 + ρ)) ^ 2) / d +
          9 * (1 / (1 + ρ)) ^ 2 * (1 - (1 / (1 + ρ)) ^ 2) ^ 2 / (d * (d + 2)) +
          15 * (1 - (1 / (1 + ρ)) ^ 2) ^ 3 / (d * (d + 2) * (d + 4))) =
      2 * ((ρ ^ 2 - ρ - 4) * (ρ ^ 3 + 4 * ρ ^ 2 + 9 * ρ + 6) + 12 * ρ + 20) /
        ((ρ - 2) * (ρ + 1) ^ 5 * (ρ ^ 2 - 2)) := by
    rw [hd_eq]
    have h1 : ρ - 2 ≠ 0 := by linarith
    have h2 : ρ + 1 ≠ 0 := by linarith
    have h3 : ρ ^ 2 - 2 ≠ 0 := by nlinarith
    have h4 : ρ ^ 2 - 4 ≠ 0 := by nlinarith
    have h5 : ρ ^ 2 - 4 + 2 ≠ 0 := by nlinarith
    have h6 : ρ ^ 2 - 4 + 4 ≠ 0 := by nlinarith
    field_simp [h1, h2, h3, h4, h5, h6]; ring
  have hpos : 0 < 2 * ((ρ ^ 2 - ρ - 4) * (ρ ^ 3 + 4 * ρ ^ 2 + 9 * ρ + 6) + 12 * ρ + 20) /
      ((ρ - 2) * (ρ + 1) ^ 5 * (ρ ^ 2 - 2)) := by
    have hcub : 0 < ρ ^ 3 + 4 * ρ ^ 2 + 9 * ρ + 6 := by positivity
    have hnum : 0 < 2 * ((ρ ^ 2 - ρ - 4) * (ρ ^ 3 + 4 * ρ ^ 2 + 9 * ρ + 6) + 12 * ρ + 20) := by
      nlinarith
    have h1 : 0 < ρ - 2 := by linarith
    have h2 : 0 < ρ + 1 := by linarith
    have h3 : 0 < ρ ^ 2 - 2 := by nlinarith
    positivity
  have h1 : 1 - (2 * α + 3) * t1 (2 * α + 2) ^ 2 = 1 - (d + 1) * (1 / (1 + ρ)) ^ 2 := by
    dsimp [d, ρ]; rw [t1_def]; ring
  rw [h1]
  change 0 < (1 - (d + 1) * (1 / (1 + ρ)) ^ 2) / d - majorantM d (t1 d)
  have hle' : majorantM d (t1 d) ≤
      (1 / (1 + ρ)) ^ 6 + 3 * (1 / (1 + ρ)) ^ 4 * (1 - (1 / (1 + ρ)) ^ 2) / d +
        9 * (1 / (1 + ρ)) ^ 2 * (1 - (1 / (1 + ρ)) ^ 2) ^ 2 / (d * (d + 2)) +
        15 * (1 - (1 / (1 + ρ)) ^ 2) ^ 3 / (d * (d + 2) * (d + 4)) := by
    convert hle using 2 <;> dsimp [d, ρ] <;> rw [t1_def] <;> ring
  linarith

/-- Strict lower bound `U α 2 x < U α n x` for `7 ≤ n` on `[xi α 1, xi α 2]` when `0 ≤ α`. -/
theorem large_initial_degrees_second_strict {α : ℝ} (hα : 0 ≤ α) {n : ℕ} (hn : 7 ≤ n)
    {x : ℝ} (hx1 : xi α 1 ≤ x) (hx2 : x ≤ xi α 2) :
    U α 2 x < U α n x := by
  set d : ℝ := 2 * α + 2
  have hd : 2 ≤ d := by dsimp [d]; linarith
  rw [xi_one_eq hα] at hx1; rw [xi_two_eq hα] at hx2
  have ht0_pos : 0 < t0 d := by rw [t0_def]; positivity
  have ht0_lt1 : t0 d < 1 := by rw [t0_def, div_lt_one (by linarith)]; linarith
  have ht1_pos : 0 < t1 d := by rw [t1_def]; positivity
  have ht1_lt1 : t1 d < 1 := by
    have hsqrt : 0 < Real.sqrt (d + 4) := Real.sqrt_pos.mpr (by linarith)
    rw [t1_def, div_lt_one (by linarith)]; linarith
  have hnegU := neg_majorantM_le_U hα hn (⟨by linarith, by linarith⟩ : x ∈ Set.Icc (-1 : ℝ) 1)
  have hU2 : U α 2 x = -((1 - (d + 1) * x ^ 2) / d) := by rw [U_two hα x]; dsimp [d]; ring
  set M0 : ℝ := max (t0 d ^ 2) (t1 d ^ 2)
  have hx2_le : x ^ 2 ≤ M0 := by
    rcases le_total 0 x with hx_nn | hx_np
    · exact le_trans (sq_le_sq' (by linarith) hx2) (le_max_right _ _)
    · exact le_trans (sq_le_sq' (by linarith) (by linarith)) (le_max_left _ _)
  have hM0_le : M0 ≤ 1 := max_le (by nlinarith) (by nlinarith)
  have hanti : (1 - (d + 1) * M0) / d - majorantM d (Real.sqrt M0) ≤
      (1 - (d + 1) * x ^ 2) / d - majorantM d |x| := by
    rw [← Real.sqrt_sq_eq_abs]
    have hM := majorantM_sqrt_antitone hα (sq_nonneg x) hx2_le hM0_le
    have hlin : (1 - (d + 1) * M0) / d ≤ (1 - (d + 1) * x ^ 2) / d :=
      div_le_div_of_nonneg_right (by nlinarith) (by linarith)
    linarith
  have hM0_pos : 0 < (1 - (d + 1) * M0) / d - majorantM d (Real.sqrt M0) := by
    dsimp [M0]
    rcases le_total (t1 d) (t0 d) with h10 | h01
    · have hsq : t1 d ^ 2 ≤ t0 d ^ 2 := sq_le_sq' (by linarith) h10
      rw [max_eq_left hsq, Real.sqrt_sq ht0_pos.le]
      have hid : (1 - (d + 1) * t0 d ^ 2) / d = t0 d := by
        rw [t0_def]; field_simp [(by linarith : d ≠ 0), (by linarith : d + 1 ≠ 0)]; ring
      rw [hid]; linarith [majorantM_t0_lt hd]
    · have hsq : t0 d ^ 2 ≤ t1 d ^ 2 := sq_le_sq' (by linarith) h01
      rw [max_eq_right hsq, Real.sqrt_sq ht1_pos.le]
      have hq := quadratic_majorant_t1_pos hα h01
      convert hq using 2; dsimp [d]; ring
  linarith

/-- Lower bound `U α 2 x ≤ U α n x` for `7 ≤ n` on `[xi α 1, xi α 2]` when `0 ≤ α`. -/
theorem large_initial_degrees_second {α : ℝ} (hα : 0 ≤ α) {n : ℕ} (hn : 7 ≤ n)
    {x : ℝ} (hx1 : xi α 1 ≤ x) (hx2 : x ≤ xi α 2) :
    U α 2 x ≤ U α n x :=
  (large_initial_degrees_second_strict hα hn hx1 hx2).le

end LargeInitialDegrees

section LowDegreeCells

private noncomputable def firstSixthPoly (d t : ℝ) : ℝ :=
  (d + 5) * (d + 7) * (d + 9) * t ^ 6 - 15 * (d + 5) * (d + 7) * t ^ 4 +
    45 * (d + 5) * t ^ 2 - 15 + d * (d + 2) * (d + 4) * t

private lemma firstSixthPoly_mono_d {d1 d2 t : ℝ} (hd1 : 2 ≤ d1) (hd12 : d1 ≤ d2)
    (ht0 : 0 < t) (ht1 : t ≤ 1) :
    firstSixthPoly d1 t ≤ firstSixthPoly d2 t := by
  set a1 : ℝ := d1 - 2
  set a2 : ℝ := d2 - 2
  have ha1 : 0 ≤ a1 := by dsimp [a1]; linarith
  have ha12 : a1 ≤ a2 := by dsimp [a1, a2]; linarith
  have hd1_eq : d1 = a1 + 2 := by dsimp [a1]; ring
  have hd2_eq : d2 = a2 + 2 := by dsimp [a2]; ring
  set p3 : ℝ := t * (1 + t) * (1 - t + t ^ 2 - t ^ 3 + t ^ 4)
  set p2 : ℝ := 3 * t * (1 + t) * (4 - 4 * t + 4 * t ^ 2 - 9 * t ^ 3 + 9 * t ^ 4)
  set p1 : ℝ := t * (1 + t) * (44 + t - t ^ 2 - 239 * t ^ 3 + 239 * t ^ 4)
  have hhexp : ∀ a : ℝ, firstSixthPoly (a + 2) t =
      a ^ 3 * p3 + a ^ 2 * p2 + a * p1 + firstSixthPoly 2 t := by
    intro a; dsimp [firstSixthPoly, p3, p2, p1]; ring
  have ht1m : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
  have ht3m : t ^ 3 * (1 - t) ≤ 27 / 256 := by
    have hfac : 27 - 256 * (t ^ 3 * (1 - t)) = (4 * t - 3) ^ 2 * (16 * t ^ 2 + 8 * t + 3) := by
      ring
    have hpos : 0 ≤ (4 * t - 3) ^ 2 * (16 * t ^ 2 + 8 * t + 3) := by positivity
    linarith
  have hp3 : 0 ≤ p3 := by
    have h1 : p3 = t * (1 + t) * (1 - t * (1 - t) - t ^ 3 * (1 - t)) := by dsimp [p3]; ring
    rw [h1]
    exact mul_nonneg (mul_nonneg ht0.le (by linarith)) (by linarith)
  have hp2 : 0 ≤ p2 := by
    have h1 : p2 = 3 * t * (1 + t) * (4 - 4 * t * (1 - t) - 9 * t ^ 3 * (1 - t)) := by
      dsimp [p2]; ring
    rw [h1]
    exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have hp1 : 0 ≤ p1 := by
    have h1 : p1 = t * (1 + t) * (44 + t * (1 - t) - 239 * t ^ 3 * (1 - t)) := by
      dsimp [p1]; ring
    have h2 : 0 ≤ t * (1 - t) := mul_nonneg ht0.le (by linarith)
    rw [h1]
    exact mul_nonneg (mul_nonneg ht0.le (by linarith)) (by linarith)
  rw [hd1_eq, hd2_eq, hhexp a1, hhexp a2]
  have ha_pow3 : a1 ^ 3 ≤ a2 ^ 3 := pow_le_pow_left₀ ha1 ha12 3
  have ha_pow2 : a1 ^ 2 ≤ a2 ^ 2 := pow_le_pow_left₀ ha1 ha12 2
  nlinarith

private lemma firstSixthPoly_pos {d t : ℝ} (hd : 2 ≤ d) (ht0 : 1 / (d + 1) ≤ t) (ht1 : t ≤ 1) :
    0 < firstSixthPoly d t := by
  have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht0
  rcases le_total (1 / 3) t with hge | hle
  · have hmono := firstSixthPoly_mono_d le_rfl hd (by linarith : (0 : ℝ) < t) ht1
    set u : ℝ := t - 4 / 5
    have hu : 0 < 11 * u + 10 := by dsimp [u]; linarith
    have hid_g : 2 / 3 - (1 - t) * (11 * t ^ 2 - 4) =
        (3 * u ^ 2 * (11 * u + 10) + ((45 * u - 2) ^ 2 + 18) / 125) / 3 := by dsimp [u]; ring
    have hg_pos : 0 < 2 / 3 - (1 - t) * (11 * t ^ 2 - 4) := by
      rw [hid_g]
      have h1 : 0 ≤ 3 * u ^ 2 * (11 * u + 10) := mul_nonneg (by positivity) hu.le
      have h2 : 0 < ((45 * u - 2) ^ 2 + 18) / 125 := by positivity
      linarith
    have hquad : 0 < 21 * t - 5 - 14 * t ^ 2 := by
      have hid_q : 21 * t - 5 - 14 * t ^ 2 =
          14 * (t - 1 / 3) * (1 - t) + (7 / 3) * t - 1 / 3 := by ring
      have h1 : 0 ≤ 14 * (t - 1 / 3) * (1 - t) :=
        mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
      linarith
    have hN2 : firstSixthPoly 2 t =
        3 * (1 + t) * ((21 * t - 5 - 14 * t ^ 2) +
          21 * t ^ 2 * (2 / 3 - (1 - t) * (11 * t ^ 2 - 4))) := by dsimp [firstSixthPoly]; ring
    have hN2_pos : 0 < firstSixthPoly 2 t := by
      rw [hN2]
      have hterm : 0 ≤ 21 * t ^ 2 * (2 / 3 - (1 - t) * (11 * t ^ 2 - 4)) :=
        mul_nonneg (by positivity) hg_pos.le
      exact mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)
    linarith
  · have h2le : 2 ≤ 1 / t - 1 := by
      have h1 : 3 ≤ 1 / t := (le_div_iff₀ ht_pos).mpr (by linarith); linarith
    have hle_d : 1 / t - 1 ≤ d := by
      have h1 : 1 / t ≤ d + 1 := (div_le_iff₀ ht_pos).mpr (by
        have : 1 ≤ t * (d + 1) := (div_le_iff₀ (by linarith : 0 < d + 1)).mp ht0; linarith)
      linarith
    have hmono := firstSixthPoly_mono_d h2le hle_d ht_pos ht1
    have hid_small : firstSixthPoly (1 / t - 1) t =
        ((t - 1) * (t + 1) ^ 2 * (6 * t + 1) / t ^ 2) *
          (32 * t ^ 4 - 20 * t ^ 3 - 7 * t ^ 2 + 4 * t - 1) := by
      dsimp [firstSixthPoly]; field_simp [ht_pos.ne']; ring
    have hf1 : (t - 1) * (t + 1) ^ 2 * (6 * t + 1) / t ^ 2 < 0 := by
      rcases eq_or_lt_of_le hle with rfl | hlt
      · norm_num
      · have hnum : (t - 1) * (t + 1) ^ 2 * (6 * t + 1) < 0 :=
          mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) (by positivity)) (by linarith)
        exact div_neg_of_neg_of_pos hnum (sq_pos_of_pos ht_pos)
    have hf2 : 32 * t ^ 4 - 20 * t ^ 3 - 7 * t ^ 2 + 4 * t - 1 < 0 := by
      have hid2 : 32 * t ^ 4 - 20 * t ^ 3 - 7 * t ^ 2 + 4 * t - 1 =
          4 * t ^ 3 * (8 * t - 5) - (7 * (t - 2 / 7) ^ 2 + 3 / 7) := by ring
      have h1 : 4 * t ^ 3 * (8 * t - 5) < 0 := mul_neg_of_pos_of_neg (by positivity) (by linarith)
      have h2 : 0 < 7 * (t - 2 / 7) ^ 2 + 3 / 7 := by positivity
      linarith
    have hpos_small : 0 < firstSixthPoly (1 / t - 1) t := by
      rw [hid_small]; exact mul_pos_of_neg_of_neg hf1 hf2
    linarith

private lemma first_fourth_poly_pos {d t : ℝ} (hd : 2 ≤ d) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < (d + 3) * (d + 5) * (t ^ 3 - t ^ 2) + (d - 1) * (d + 3) * t + 3 := by
  set a : ℝ := d - 2
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have hid : (d + 3) * (d + 5) * (t ^ 3 - t ^ 2) + (d - 1) * (d + 3) * t + 3 =
      a ^ 2 * t * ((t - 1 / 2) ^ 2 + 3 / 4) + 6 * a * t * (t ^ 2 + (1 - t) ^ 2) +
        (3 + 5 * t - 35 * t ^ 2 * (1 - t)) := by rw [show d = a + 2 by dsimp [a]; ring]; ring
  have ht1 : 0 ≤ a ^ 2 * t * ((t - 1 / 2) ^ 2 + 3 / 4) := by positivity
  have ht2 : 0 ≤ 6 * a * t * (t ^ 2 + (1 - t) ^ 2) := by positivity
  have ht3 : 0 < 3 + 5 * t - 35 * t ^ 2 * (1 - t) := by
    rcases le_total t (3 / 4) with hle34 | hge34
    · have hsq : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
      have hmul : 35 * t ^ 2 * (1 - t) ≤ (35 / 4) * t := by nlinarith
      linarith
    · rcases le_total t (4 / 5) with hle45 | hge45
      · have h12 : t ^ 2 * (1 - t) ≤ (4 / 5) ^ 2 * (1 / 4) :=
          mul_le_mul (by nlinarith) (by linarith) (by linarith) (by positivity)
        linarith
      · have hmul : 35 * t ^ 2 * (1 - t) ≤ 7 * t ^ 2 := by nlinarith
        have hquad : 3 + 5 * t - 7 * t ^ 2 = 7 * t * (1 - t) + (3 - 2 * t) := by ring
        have hq1 : 0 ≤ 7 * t * (1 - t) := mul_nonneg (by linarith) (by linarith)
        linarith
  linarith

private lemma first_cell_aux {α : ℝ} (hα : 0 ≤ α) {n : ℕ} (hn : n ≤ 6) {x : ℝ}
    (hx1 : -1 ≤ x) (hx2 : x ≤ xi α 1) :
    x ≤ U α n x ∧
      (0 < α → n ≠ 1 → -1 < x → ¬ (n = 2 ∧ x = xi α 1) → x < U α n x) := by
  set d : ℝ := 2 * α + 2
  have hd : 2 ≤ d := by dsimp [d]; linarith
  have hd0 : 0 < d := by linarith
  have hd2 : 0 < d + 2 := by linarith
  have hd4 : 0 < d + 4 := by linarith
  rw [xi_one_eq hα, t0_def] at hx2
  set t : ℝ := -x
  have ht0 : 1 / (d + 1) ≤ t := by dsimp [t, d]; linarith
  have ht1 : t ≤ 1 := by dsimp [t]; linarith
  have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht0
  have hx_eq : x = -t := by dsimp [t]; ring
  rw [hx_eq]
  rcases n with _ | _ | _ | _ | _ | _ | _ | n
  · rw [U_zero]; exact ⟨by linarith, fun _ _ _ _ ↦ by linarith⟩
  · rw [U_one hα]; exact ⟨le_rfl, fun _ hn1 _ _ ↦ absurd rfl hn1⟩
  · have hid : U α 2 (-t) + t = (1 + t) * ((d + 1) * t - 1) / d := by
      rw [U_two hα]; dsimp [d]; field_simp [hd0.ne']; ring
    have hge : 0 ≤ (d + 1) * t - 1 := by
      have : 1 ≤ t * (d + 1) := (div_le_iff₀ (by linarith : 0 < d + 1)).mp ht0; linarith
    refine ⟨?_, fun _ _ _ hne ↦ ?_⟩
    · have : 0 ≤ (1 + t) * ((d + 1) * t - 1) / d := by positivity
      linarith
    · have hne' : t ≠ 1 / (d + 1) := fun h ↦ hne ⟨rfl, by
        rw [xi_one_eq hα, t0_def]; dsimp [d, t] at h ⊢; linarith⟩
      have hgt : 0 < (d + 1) * t - 1 := by
        rcases eq_or_lt_of_le hge with h0 | hpos
        · exact absurd (by field_simp [(by linarith : d + 1 ≠ 0)]; linarith : t = 1 / (d + 1)) hne'
        · exact hpos
      have hpos : 0 < (1 + t) * ((d + 1) * t - 1) / d := by positivity
      linarith
  · have hid : U α 3 (-t) + t = t * (d + 3) * (1 - t ^ 2) / d := by
      rw [U_three hα]; dsimp [d]; field_simp [hd0.ne']; ring
    have h1t2 : 0 ≤ 1 - t ^ 2 := by nlinarith
    refine ⟨?_, fun _ _ hx1' _ ↦ ?_⟩
    · have : 0 ≤ t * (d + 3) * (1 - t ^ 2) / d := by positivity
      linarith
    · have hlt1 : t < 1 := by dsimp [t]; linarith
      have hpos1t2 : 0 < 1 - t ^ 2 := by nlinarith
      have hpos : 0 < t * (d + 3) * (1 - t ^ 2) / d := by positivity
      linarith
  · have hid : U α 4 (-t) + t =
        (1 + t) * ((d + 3) * (d + 5) * (t ^ 3 - t ^ 2) + (d - 1) * (d + 3) * t + 3) /
          (d * (d + 2)) := by
      rw [U_four hα]; dsimp [d]; field_simp [hd0.ne', hd2.ne']; ring
    have hp := first_fourth_poly_pos hd ht_pos.le ht1
    have hpos : 0 < U α 4 (-t) + t := by rw [hid]; positivity
    exact ⟨by linarith, fun _ _ _ _ ↦ by linarith⟩
  · have hid : U α 5 (-t) + t =
        t * (d + 5) * (1 - t ^ 2) * ((d + 7) * t ^ 2 + d - 3) / (d * (d + 2)) := by
      rw [U_five hα]; dsimp [d]; field_simp [hd0.ne', hd2.ne']; ring
    have h1t2 : 0 ≤ 1 - t ^ 2 := by nlinarith
    have ht0_pos : 0 < 1 / (d + 1) := by positivity
    have hq_nonneg : 0 ≤ (d + 7) * t ^ 2 + d - 3 := by
      rcases le_total 3 d with hd3 | hd3
      · nlinarith [sq_nonneg t]
      · have htsq : (1 / (d + 1)) ^ 2 ≤ t ^ 2 := sq_le_sq' (by linarith) ht0
        have h1 : (d + 7) * (1 / (d + 1)) ^ 2 + d - 3 =
            (d - 2) * (d - 1) * (d + 2) / (d + 1) ^ 2 := by
          field_simp [(by linarith : d + 1 ≠ 0)]; ring
        have h2 : 0 ≤ (d - 2) * (d - 1) * (d + 2) / (d + 1) ^ 2 := by
          have hd2' : 0 ≤ d - 2 := by linarith
          have hd1' : 0 ≤ d - 1 := by linarith
          positivity
        nlinarith
    refine ⟨?_, fun hα_pos _ hx1' _ ↦ ?_⟩
    · have : 0 ≤ U α 5 (-t) + t := by rw [hid]; positivity
      linarith
    · have hlt1 : t < 1 := by dsimp [t]; linarith
      have hpos1t2 : 0 < 1 - t ^ 2 := by nlinarith
      have hd_gt2 : 2 < d := by dsimp [d]; linarith
      have hq_pos : 0 < (d + 7) * t ^ 2 + d - 3 := by
        rcases le_total 3 d with hd3 | hd3
        · have : 0 < (d + 7) * t ^ 2 := by positivity
          linarith
        · have htsq : (1 / (d + 1)) ^ 2 ≤ t ^ 2 := sq_le_sq' (by linarith) ht0
          have h1 : (d + 7) * (1 / (d + 1)) ^ 2 + d - 3 =
              (d - 2) * (d - 1) * (d + 2) / (d + 1) ^ 2 := by
            field_simp [(by linarith : d + 1 ≠ 0)]; ring
          have h2 : 0 < (d - 2) * (d - 1) * (d + 2) / (d + 1) ^ 2 := by
            have h1' : 0 < d - 2 := by linarith
            have h2' : 0 < d - 1 := by linarith
            positivity
          nlinarith
      have hpos : 0 < U α 5 (-t) + t := by rw [hid]; positivity
      linarith
  · have hid : U α 6 (-t) + t = firstSixthPoly d t / (d * (d + 2) * (d + 4)) := by
      rw [U_six hα, firstSixthPoly]; dsimp [d]; field_simp [hd0.ne', hd2.ne', hd4.ne']
    have hN := firstSixthPoly_pos hd ht0 ht1
    have hpos : 0 < U α 6 (-t) + t := by rw [hid]; positivity
    exact ⟨by linarith, fun _ _ _ _ ↦ by linarith⟩
  · omega

/-- Low-degree (`n ≤ 6`) lower bound on the first cell `[-1, xi α 1]` for `0 ≤ α`. -/
theorem first_cell {α : ℝ} (hα : 0 ≤ α) {n : ℕ} (hn : n ≤ 6) {x : ℝ}
    (hx1 : -1 ≤ x) (hx2 : x ≤ xi α 1) :
    U α n x ≥ x :=
  (first_cell_aux hα hn hx1 hx2).1

/-- Strict low-degree (`n ≤ 6`) lower bound on `(-1, xi α 1]` for `0 < α`. -/
theorem first_cell_strict_of_pos {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : n ≤ 6) (hn1 : n ≠ 1)
    {x : ℝ} (hx1 : -1 < x) (hx2 : x ≤ xi α 1) (hne : ¬ (n = 2 ∧ x = xi α 1)) :
    x < U α n x :=
  (first_cell_aux hα.le hn hx1.le hx2).2 hα hn1 hx1 hne

private lemma second_fifth_poly_nonpos {d x : ℝ} (hd : 2 ≤ d)
    (hx1 : -1 / (d + 1) ≤ x) (hx2 : x ≤ 1 / (1 + Real.sqrt (d + 4))) :
    (d + 5) * (d + 7) * (x ^ 4 + x ^ 3) + (d + 5) * (d - 3) * x ^ 2 -
        (d + 17) * x - (d + 2) ≤ 0 ∧
      (2 < d →
        (d + 5) * (d + 7) * (x ^ 4 + x ^ 3) + (d + 5) * (d - 3) * x ^ 2 -
          (d + 17) * x - (d + 2) < 0) := by
  let H : ℝ → ℝ := fun y ↦
    (d + 5) * (d + 7) * (y ^ 4 + y ^ 3) + (d + 5) * (d - 3) * y ^ 2 -
      (d + 17) * y - (d + 2)
  change H x ≤ 0 ∧ (2 < d → H x < 0)
  set ρ : ℝ := Real.sqrt (d + 4)
  have hρ2 : ρ ^ 2 = d + 4 := Real.sq_sqrt (by linarith)
  have hρ_gt : 2 < ρ := by nlinarith [Real.sqrt_nonneg (d + 4)]
  rcases le_total 0 x with hx_nn | hx_np
  · have hstrict : H x < 0 := by
      rcases le_total d 3 with hd3 | hd3
      · have hx_lt : x < 1 / 3 := by
          have h1 : 1 / (1 + ρ) < 1 / 3 :=
            one_div_lt_one_div_of_lt (by norm_num) (by linarith)
          linarith
        have hx34 : x ^ 4 + x ^ 3 < (1 / 3) ^ 4 + (1 / 3) ^ 3 := by
          have h3 : x ^ 3 < (1 / 3) ^ 3 := pow_lt_pow_left₀ hx_lt hx_nn (by norm_num)
          have h4 : x ^ 4 < (1 / 3) ^ 4 := pow_lt_pow_left₀ hx_lt hx_nn (by norm_num)
          linarith
        have ht1 : (d + 5) * (d + 7) * (x ^ 4 + x ^ 3) < 80 * ((1 / 3) ^ 4 + (1 / 3) ^ 3) := by
          have h80 : (d + 5) * (d + 7) ≤ 80 := by nlinarith
          have hpos : 0 ≤ x ^ 4 + x ^ 3 := by positivity
          nlinarith
        have ht2 : (d + 5) * (d - 3) * x ^ 2 ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by linarith)
            (by linarith)) (sq_nonneg x)
        have ht3 : -(d + 17) * x ≤ 0 := by nlinarith
        dsimp [H]
        linarith
      · set t1 : ℝ := 1 / (1 + ρ)
        have ht1_pos : 0 < t1 := by dsimp [t1]; positivity
        set θ : ℝ := x / t1
        have hθ0 : 0 ≤ θ := div_nonneg hx_nn ht1_pos.le
        have hθ1 : θ ≤ 1 := (div_le_one ht1_pos).mpr hx2
        have hx_eq : x = θ * t1 := by dsimp [θ]; field_simp [ht1_pos.ne']
        have hconv : H x ≤ (1 - θ) * H 0 + θ * H t1 := by
          rw [hx_eq]
          have h4 : (θ * t1) ^ 4 ≤ θ * t1 ^ 4 := by
            have : θ * t1 ^ 4 - (θ * t1) ^ 4 = θ * (1 - θ ^ 3) * t1 ^ 4 := by ring
            have h13 : 0 ≤ 1 - θ ^ 3 := sub_nonneg.mpr (pow_le_one₀ hθ0 hθ1)
            have hp : 0 ≤ θ * (1 - θ ^ 3) * t1 ^ 4 := by positivity
            linarith
          have h3 : (θ * t1) ^ 3 ≤ θ * t1 ^ 3 := by
            have : θ * t1 ^ 3 - (θ * t1) ^ 3 = θ * (1 - θ ^ 2) * t1 ^ 3 := by ring
            have h12 : 0 ≤ 1 - θ ^ 2 := sub_nonneg.mpr (pow_le_one₀ hθ0 hθ1)
            have hp : 0 ≤ θ * (1 - θ ^ 2) * t1 ^ 3 := by positivity
            linarith
          have h2 : (θ * t1) ^ 2 ≤ θ * t1 ^ 2 := by
            have : θ * t1 ^ 2 - (θ * t1) ^ 2 = θ * (1 - θ) * t1 ^ 2 := by ring
            have hp : 0 ≤ θ * (1 - θ) * t1 ^ 2 := mul_nonneg (mul_nonneg hθ0 (by linarith))
              (sq_nonneg t1)
            linarith
          have hc1 : 0 ≤ (d + 5) * (d + 7) := by positivity
          have hc2 : 0 ≤ (d + 5) * (d - 3) := mul_nonneg (by linarith) (by linarith)
          dsimp [H]
          nlinarith
        have hH0 : H 0 < 0 := by dsimp [H]; linarith
        have hHt1 : H t1 < 0 := by
          have hd_eq : d = ρ ^ 2 - 4 := by linarith
          have hid : H t1 =
              -(2 * (ρ + 2) * (ρ ^ 2 + 3) * (ρ ^ 2 + 3 * ρ + 1)) / (ρ + 1) ^ 4 := by
            dsimp [H, t1]; rw [hd_eq]; field_simp [(by linarith : ρ + 1 ≠ 0)]; ring
          rw [hid, neg_div]
          have hpos : 0 < 2 * (ρ + 2) * (ρ ^ 2 + 3) * (ρ ^ 2 + 3 * ρ + 1) / (ρ + 1) ^ 4 := by
            positivity
          linarith
        have hcomb : (1 - θ) * H 0 + θ * H t1 < 0 := by
          rcases eq_or_lt_of_le hθ0 with hθ_eq | hθ_pos
          · rw [← hθ_eq]; linarith
          · have h1 : (1 - θ) * H 0 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hH0.le
            have h2 : θ * H t1 < 0 := mul_neg_of_pos_of_neg hθ_pos hHt1
            linarith
        linarith
    exact ⟨hstrict.le, fun _ ↦ hstrict⟩
  · set u : ℝ := -x
    have hu0 : 0 ≤ u := by dsimp [u]; linarith
    have hu1 : u ≤ 1 / (d + 1) := by
      have hx1' : -(1 / (d + 1)) ≤ x := by simpa only [neg_div] using hx1
      dsimp [u]; linarith
    have hx_eq : x = -u := by dsimp [u]; ring
    let J : ℝ → ℝ := fun y ↦
      (d + 5) * (d + 7) * (y ^ 4 - y ^ 3) + (d + 5) * (d - 3) * y ^ 2 +
        (d + 17) * y - (d + 2)
    have hHJ : H x = J u := by rw [hx_eq]; dsimp [H, J]; ring
    rw [hHJ]
    rcases le_total 3 d with hd3 | hd3
    · have hu_lt1 : u < 1 := lt_of_le_of_lt hu1 (by rw [div_lt_one (by linarith)]; linarith)
      have hu34 : u ^ 4 - u ^ 3 ≤ 0 := by
        have : u ^ 4 - u ^ 3 = u ^ 3 * (u - 1) := by ring
        nlinarith [pow_nonneg hu0 3]
      have hsq : u ^ 2 ≤ (1 / (d + 1)) ^ 2 := sq_le_sq' (by linarith) hu1
      have hJ_le : J u ≤
          (d + 5) * (d + 7) * (u ^ 4 - u ^ 3) - d * (d - 3) * (d + 5) / (d + 1) ^ 2 := by
        have hid : (d + 5) * (d - 3) * (1 / (d + 1)) ^ 2 + (d + 17) * (1 / (d + 1)) - (d + 2) =
            -(d * (d - 3) * (d + 5)) / (d + 1) ^ 2 := by
          field_simp [(by linarith : d + 1 ≠ 0)]; ring
        have hc2 : 0 ≤ (d + 5) * (d - 3) := mul_nonneg (by linarith) (by linarith)
        have hmul_sq : (d + 5) * (d - 3) * u ^ 2 ≤ (d + 5) * (d - 3) * (1 / (d + 1)) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq hc2
        have hmul_lin : (d + 17) * u ≤ (d + 17) * (1 / (d + 1)) :=
          mul_le_mul_of_nonneg_left hu1 (by linarith)
        have hneg : -(d * (d - 3) * (d + 5)) / (d + 1) ^ 2 =
            -(d * (d - 3) * (d + 5) / (d + 1) ^ 2) := neg_div _ _
        dsimp [J]; linarith
      have hterm1 : (d + 5) * (d + 7) * (u ^ 4 - u ^ 3) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hu34
      have hterm2 : 0 ≤ d * (d - 3) * (d + 5) / (d + 1) ^ 2 := by positivity
      refine ⟨by linarith, fun _ ↦ ?_⟩
      rcases eq_or_lt_of_le hd3 with rfl | hd_gt3
      · rcases eq_or_lt_of_le hu0 with hu_eq | hu_pos
        · rw [← hu_eq]; dsimp [J]; norm_num
        · have hu34_lt : u ^ 4 - u ^ 3 < 0 := by
            have : u ^ 4 - u ^ 3 = u ^ 3 * (u - 1) := by ring
            have hp3 : 0 < u ^ 3 := pow_pos hu_pos 3; nlinarith
          have hterm1_lt : ((3 : ℝ) + 5) * (3 + 7) * (u ^ 4 - u ^ 3) < 0 := by nlinarith
          linarith
      · have hterm2_pos : 0 < d * (d - 3) * (d + 5) / (d + 1) ^ 2 := by
          have h3 : 0 < d - 3 := by linarith
          positivity
        linarith
    · let J' : ℝ → ℝ := fun y ↦
        4 * (d + 5) * (d + 7) * y ^ 3 - 3 * (d + 5) * (d + 7) * y ^ 2 +
          2 * (d + 5) * (d - 3) * y + (d + 17)
      have hJ_deriv : ∀ y : ℝ, HasDerivAt J (J' y) y := by
        intro y
        have h4 := hasDerivAt_pow 4 y
        have h3 := hasDerivAt_pow 3 y
        have h2 := hasDerivAt_pow 2 y
        have hall := ((((h4.sub h3).const_mul ((d + 5) * (d + 7))).add
          (h2.const_mul ((d + 5) * (d - 3)))).add
          ((hasDerivAt_id y).const_mul (d + 17))).sub_const (d + 2)
        refine hall.congr_deriv ?_
        dsimp [J']; ring
      have hJ_cont : ContinuousOn J (Set.Icc 0 (1 / 3)) :=
        (continuous_iff_continuousAt.mpr fun y ↦ (hJ_deriv y).continuousAt).continuousOn
      have hJ'_nonneg : ∀ y ∈ interior (Set.Icc (0 : ℝ) (1 / 3)), 0 ≤ J' y := by
        intro y hy; rw [interior_Icc] at hy
        have hcub : -5 / 27 ≤ 4 * y ^ 3 - 3 * y ^ 2 := by
          have hid : 5 / 27 + (4 * y ^ 3 - 3 * y ^ 2) =
              (1 - 3 * y) * (5 + 3 * y * (5 - 12 * y)) / 27 := by ring
          have h1 : 0 ≤ 1 - 3 * y := by linarith [hy.2]
          have h2 : 0 ≤ 5 + 3 * y * (5 - 12 * y) := by nlinarith [hy.1, hy.2]
          have h3 : 0 ≤ (1 - 3 * y) * (5 + 3 * y * (5 - 12 * y)) / 27 := by positivity
          linarith
        have hlin : 2 * (d + 5) * (d - 3) * (1 / 3) ≤ 2 * (d + 5) * (d - 3) * y :=
          mul_le_mul_of_nonpos_left hy.2.le
            (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))
        set a : ℝ := d - 2
        have ha0 : 0 ≤ a := by dsimp [a]; linarith
        have hpoly : -(d + 5) * (d + 7) * (5 / 27) +
            2 * (d + 5) * (d - 3) * (1 / 3) + (d + 17) =
            8 / 3 + (55 / 27) * a + (13 / 27) * a ^ 2 := by
          rw [show d = a + 2 by dsimp [a]; ring]; ring
        have hpoly_pos : 0 ≤ 8 / 3 + (55 / 27) * a + (13 / 27) * a ^ 2 := by positivity
        have hJ'_eq : J' y = (d + 5) * (d + 7) * (4 * y ^ 3 - 3 * y ^ 2) +
            2 * (d + 5) * (d - 3) * y + (d + 17) := by dsimp [J']; ring
        have hmul1 :
            -(d + 5) * (d + 7) * (5 / 27) ≤ (d + 5) * (d + 7) * (4 * y ^ 3 - 3 * y ^ 2) := by
          have hc : 0 ≤ (d + 5) * (d + 7) := by positivity
          have hm := mul_le_mul_of_nonneg_left hcub hc
          linarith
        linarith
      have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 (1 / 3)) hJ_cont
        (fun y _ ↦ (hJ_deriv y).hasDerivWithinAt) hJ'_nonneg
      have ht0_le : 1 / (d + 1) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      have hJu : J u ≤ J (1 / (d + 1)) :=
        hmono ⟨hu0, hu1.trans ht0_le⟩ ⟨by positivity, ht0_le⟩ hu1
      have hid_end : J (1 / (d + 1)) =
          -(d * (d - 2) * (d - 1) * (d + 2) * (d + 5)) / (d + 1) ^ 4 := by
        dsimp [J]; field_simp [(by linarith : d + 1 ≠ 0)]; ring
      rw [hid_end, neg_div] at hJu
      have h1 : 0 ≤ d - 2 := by linarith
      have h2 : 0 ≤ d - 1 := by linarith
      have hnonpos : 0 ≤ d * (d - 2) * (d - 1) * (d + 2) * (d + 5) / (d + 1) ^ 4 := by positivity
      refine ⟨by linarith, fun hd2 ↦ ?_⟩
      have h1' : 0 < d - 2 := by linarith
      have h2' : 0 < d - 1 := by linarith
      have hpos : 0 < d * (d - 2) * (d - 1) * (d + 2) * (d + 5) / (d + 1) ^ 4 := by positivity
      linarith

private lemma second_cell_aux {α : ℝ} (hα : 0 ≤ α) {n : ℕ} (hn : n ≤ 6) {x : ℝ}
    (hx1 : xi α 1 ≤ x) (hx2 : x ≤ xi α 2) :
    U α 2 x ≤ U α n x ∧
      (0 < α → n ≠ 2 → ¬ (n = 1 ∧ x = xi α 1) → ¬ (n = 3 ∧ x = xi α 2) →
        U α 2 x < U α n x) := by
  set d : ℝ := 2 * α + 2
  have hd : 2 ≤ d := by dsimp [d]; linarith
  have hd0 : 0 < d := by linarith
  have hd2 : 0 < d + 2 := by linarith
  have hd4 : 0 < d + 4 := by linarith
  set ρ : ℝ := Real.sqrt (d + 4)
  have hρ2 : ρ ^ 2 = d + 4 := Real.sq_sqrt (by linarith)
  have hρ_gt : 2 < ρ := by nlinarith [Real.sqrt_nonneg (d + 4)]
  rw [xi_one_eq hα, t0_def] at hx1; rw [xi_two_eq hα, t1_def] at hx2
  have hx_lt_one : x < 1 := by
    have h1 : 1 / (1 + ρ) < 1 := (div_lt_one (by linarith)).mpr (by linarith); linarith
  have hx_gt_neg_one : -1 < x := by
    have h1 : 1 / (d + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith); linarith
  have h1mx : 0 < 1 - x := by linarith
  have h1mx2 : 0 < 1 - x ^ 2 := by nlinarith
  have hx2_lt : x ^ 2 < 1 / (d + 1) := by
    have hsq1 : (1 / (d + 1)) ^ 2 < 1 / (d + 1) := by
      rw [one_div_pow]; exact one_div_lt_one_div_of_lt (by linarith) (by nlinarith)
    have hsq2 : (1 / (1 + ρ)) ^ 2 < 1 / (d + 1) := by
      rw [one_div_pow]; exact one_div_lt_one_div_of_lt (by linarith) (by nlinarith)
    rcases le_total 0 x with hx_nn | hx_np
    · exact lt_of_le_of_lt (sq_le_sq' (by linarith) hx2) hsq2
    · exact lt_of_le_of_lt (sq_le_sq' hx1 (by linarith)) hsq1
  have hU2_neg : U α 2 x < 0 := by
    rw [U_two hα]; change ((d + 1) * x ^ 2 - 1) / d < 0
    have hnum : (d + 1) * x ^ 2 - 1 < 0 := by
      have : x ^ 2 * (d + 1) < 1 := (lt_div_iff₀ (by linarith : 0 < d + 1)).mp hx2_lt; linarith
    exact div_neg_of_neg_of_pos hnum hd0
  rcases n with _ | _ | _ | _ | _ | _ | _ | n
  · rw [U_zero]; exact ⟨by linarith, fun _ _ _ _ ↦ by linarith⟩
  · have hid : U α 1 x - U α 2 x = (1 - x) * ((d + 1) * x + 1) / d := by
      rw [U_one hα, U_two hα]; dsimp [d]; field_simp [hd0.ne']; ring
    have hge : 0 ≤ (d + 1) * x + 1 := by
      have : -(1 / (d + 1)) * (d + 1) ≤ x * (d + 1) :=
        mul_le_mul_of_nonneg_right hx1 (by linarith)
      have h1 : -(1 / (d + 1)) * (d + 1) = -1 := by field_simp [(by linarith : d + 1 ≠ 0)]
      linarith
    refine ⟨?_, fun _ _ hne1 _ ↦ ?_⟩
    · have : 0 ≤ (1 - x) * ((d + 1) * x + 1) / d := by positivity
      linarith
    · have hne' : x ≠ -(1 / (d + 1)) := fun h ↦ hne1 ⟨rfl, by rw [xi_one_eq hα, t0_def]; exact h⟩
      have hgt : 0 < (d + 1) * x + 1 := by
        rcases eq_or_lt_of_le hge with h0 | hpos
        · have hx_eq : x = -(1 / (d + 1)) := by
            field_simp [(by linarith : d + 1 ≠ 0)]; linarith
          exact absurd hx_eq hne'
        · exact hpos
      have hpos : 0 < (1 - x) * ((d + 1) * x + 1) / d := by positivity
      linarith
  · exact ⟨le_rfl, fun _ hn2 _ _ ↦ absurd rfl hn2⟩
  · have hd_eq : d = ρ ^ 2 - 4 := by linarith
    have hid : U α 3 x - U α 2 x = (1 - x) * (1 - (ρ + 1) * x) * (1 + (ρ - 1) * x) / d := by
      rw [U_three hα, U_two hα]
      change ((d + 3) * x ^ 3 - 3 * x) / d - ((d + 1) * x ^ 2 - 1) / d = _
      rw [hd_eq]; field_simp [(by nlinarith : ρ ^ 2 - 4 ≠ 0)]; ring
    have hfac1 : 0 ≤ 1 - (ρ + 1) * x := by
      have : x * (1 + ρ) ≤ 1 := (le_div_iff₀ (by linarith : 0 < 1 + ρ)).mp hx2; linarith
    have hfac2 : 0 < 1 + (ρ - 1) * x := by
      have h1 : -(ρ - 1) / (d + 1) ≤ (ρ - 1) * x := by
        have hmul := mul_le_mul_of_nonneg_right hx1 (by linarith : 0 ≤ ρ - 1)
        rw [show -(1 / (d + 1)) * (ρ - 1) = -(ρ - 1) / (d + 1) by ring, mul_comm] at hmul
        exact hmul
      have h2 : 1 + -(ρ - 1) / (d + 1) = (ρ - 2) * (ρ + 1) / (d + 1) := by
        rw [hd_eq]; field_simp [(by nlinarith : ρ ^ 2 - 4 + 1 ≠ 0)]; ring
      have h2' : 0 < ρ - 2 := by linarith
      have h3 : 0 < (ρ - 2) * (ρ + 1) / (d + 1) := by positivity
      linarith
    refine ⟨?_, fun _ _ _ hne3 ↦ ?_⟩
    · have : 0 ≤ (1 - x) * (1 - (ρ + 1) * x) * (1 + (ρ - 1) * x) / d := by positivity
      linarith
    · have hne' : x ≠ 1 / (1 + ρ) := fun h ↦ hne3 ⟨rfl, by rw [xi_two_eq hα, t1_def]; exact h⟩
      have hfac1_pos : 0 < 1 - (ρ + 1) * x := by
        rcases eq_or_lt_of_le hfac1 with h0 | hpos
        · exact absurd (by field_simp [(by linarith : 1 + ρ ≠ 0)]; linarith : x = 1 / (1 + ρ)) hne'
        · exact hpos
      have hpos : 0 < (1 - x) * (1 - (ρ + 1) * x) * (1 + (ρ - 1) * x) / d := by positivity
      linarith
  · have hid : U α 4 x - U α 2 x =
        (d + 5) * (1 - x ^ 2) * (1 - (d + 3) * x ^ 2) / (d * (d + 2)) := by
      rw [U_four hα, U_two hα]
      change ((d + 3) * (d + 5) * x ^ 4 - 6 * (d + 3) * x ^ 2 + 3) / (d * (d + 2)) -
        ((d + 1) * x ^ 2 - 1) / d = _
      field_simp [hd0.ne', hd2.ne']; ring
    have hdx2 : (d + 3) * x ^ 2 < 1 := by
      have h1 : (d + 3) * (1 / (d + 1)) ^ 2 < 1 := by
        rw [one_div_pow, ← div_eq_mul_one_div, div_lt_one (by positivity)]; nlinarith
      have h2 : (d + 3) * (1 / (1 + ρ)) ^ 2 < 1 := by
        rw [one_div_pow, ← div_eq_mul_one_div, div_lt_one (by positivity)]; nlinarith
      rcases le_total 0 x with hx_nn | hx_np
      · have : x ^ 2 ≤ (1 / (1 + ρ)) ^ 2 := sq_le_sq' (by linarith) hx2; nlinarith
      · have : x ^ 2 ≤ (1 / (d + 1)) ^ 2 := sq_le_sq' hx1 (by linarith); nlinarith
    have h1 : 0 < 1 - (d + 3) * x ^ 2 := by linarith
    have hpos : 0 < U α 4 x - U α 2 x := by rw [hid]; positivity
    exact ⟨by linarith, fun _ _ _ _ ↦ by linarith⟩
  · have hid : U α 5 x - U α 2 x =
        (x - 1) * ((d + 5) * (d + 7) * (x ^ 4 + x ^ 3) + (d + 5) * (d - 3) * x ^ 2 -
          (d + 17) * x - (d + 2)) / (d * (d + 2)) := by
      rw [U_five hα, U_two hα]
      change ((d + 5) * (d + 7) * x ^ 5 - 10 * (d + 5) * x ^ 3 + 15 * x) / (d * (d + 2)) -
        ((d + 1) * x ^ 2 - 1) / d = _
      field_simp [hd0.ne', hd2.ne']; ring
    have hx1' : -1 / (d + 1) ≤ x := by simpa only [neg_div] using hx1
    rcases second_fifth_poly_nonpos hd hx1' hx2 with ⟨hnp, hneg⟩
    refine ⟨?_, fun hα_pos _ _ _ ↦ ?_⟩
    · rw [← sub_nonneg, hid]
      exact div_nonneg (mul_nonneg_of_nonpos_of_nonpos (by linarith) hnp) (by positivity)
    · rw [← sub_pos, hid]
      exact div_pos (mul_pos_of_neg_of_neg (by linarith) (hneg (by dsimp [d]; linarith)))
        (by positivity)
  · let L : ℝ → ℝ := fun y ↦ (d + 5) * (d + 9) * y ^ 2 + (d + 5) * (d - 6) * y + 1 - d
    have hid : U α 6 x - U α 2 x =
        (d + 7) * (x ^ 2 - 1) * L (x ^ 2) / (d * (d + 2) * (d + 4)) := by
      rw [U_six hα, U_two hα]
      change ((d + 5) * (d + 7) * (d + 9) * x ^ 6 - 15 * (d + 5) * (d + 7) * x ^ 4 +
        45 * (d + 5) * x ^ 2 - 15) / (d * (d + 2) * (d + 4)) -
        ((d + 1) * x ^ 2 - 1) / d = _
      dsimp [L]; field_simp [hd0.ne', hd2.ne', hd4.ne']; ring
    set M0 : ℝ := max ((1 / (d + 1)) ^ 2) ((1 / (1 + ρ)) ^ 2)
    have hM0_pos : 0 < M0 := lt_of_lt_of_le (by positivity) (le_max_left _ _)
    have hx2_le : x ^ 2 ≤ M0 := by
      rcases le_total 0 x with hx_nn | hx_np
      · exact le_trans (sq_le_sq' (by linarith) hx2) (le_max_right _ _)
      · exact le_trans (sq_le_sq' hx1 (by linarith)) (le_max_left _ _)
    have hL0 : L 0 < 0 := by dsimp [L]; linarith
    have hLM0 : L M0 < 0 := by
      dsimp [M0]
      rcases le_total ((1 / (1 + ρ)) ^ 2) ((1 / (d + 1)) ^ 2) with hle | hle
      · rw [max_eq_left hle]
        have hid1 : L ((1 / (d + 1)) ^ 2) =
            -((d + 2) * (d ^ 4 + d ^ 2 + 26 * d - 8)) / (d + 1) ^ 4 := by
          dsimp [L]; field_simp [(by linarith : d + 1 ≠ 0)]; ring
        rw [hid1, neg_div]
        have hlin : 0 < 26 * d - 8 := by linarith
        have hnum : 0 < (d + 2) * (d ^ 4 + d ^ 2 + (26 * d - 8)) := by positivity
        have hpos : 0 < (d + 2) * (d ^ 4 + d ^ 2 + 26 * d - 8) / (d + 1) ^ 4 := by
          convert div_pos hnum (by positivity : 0 < (d + 1) ^ 4) using 3; ring
        linarith
      · rw [max_eq_right hle]
        have hd_eq : d = ρ ^ 2 - 4 := by linarith
        have hid2 : L ((1 / (1 + ρ)) ^ 2) =
            -(2 * ρ ^ 2 * (ρ ^ 3 + 4 * ρ ^ 2 + ρ - 8)) / (ρ + 1) ^ 4 := by
          dsimp [L]; rw [hd_eq]; field_simp [(by linarith : ρ + 1 ≠ 0)]; ring
        rw [hid2, neg_div]
        have hsub : 0 < ρ - 2 := by linarith
        have hcub : 0 < (ρ - 2) * (ρ ^ 2 + 2 * ρ + 4) + 4 * ρ ^ 2 + ρ := by positivity
        have hnum : 0 < 2 * ρ ^ 2 * ((ρ - 2) * (ρ ^ 2 + 2 * ρ + 4) + 4 * ρ ^ 2 + ρ) := by
          positivity
        have hpos : 0 < 2 * ρ ^ 2 * (ρ ^ 3 + 4 * ρ ^ 2 + ρ - 8) / (ρ + 1) ^ 4 := by
          convert div_pos hnum (by positivity : 0 < (ρ + 1) ^ 4) using 3; ring
        linarith
    set θ : ℝ := x ^ 2 / M0
    have hθ0 : 0 ≤ θ := div_nonneg (sq_nonneg x) hM0_pos.le
    have hθ1 : θ ≤ 1 := (div_le_one hM0_pos).mpr hx2_le
    have hx2_eq : x ^ 2 = θ * M0 := by dsimp [θ]; field_simp [hM0_pos.ne']
    have hL_conv : L (x ^ 2) ≤ (1 - θ) * L 0 + θ * L M0 := by
      rw [hx2_eq]
      have hdiff : (1 - θ) * L 0 + θ * L M0 - L (θ * M0) =
          θ * (1 - θ) * (d + 5) * (d + 9) * M0 ^ 2 := by dsimp [L]; ring
      have h1 : 0 ≤ 1 - θ := by linarith
      have hp : 0 ≤ θ * (1 - θ) * (d + 5) * (d + 9) * M0 ^ 2 := by positivity
      linarith
    have hLx2 : L (x ^ 2) < 0 := by
      have hcomb : (1 - θ) * L 0 + θ * L M0 < 0 := by
        rcases eq_or_lt_of_le hθ0 with hθ_eq | hθ_pos
        · rw [← hθ_eq]; linarith
        · have h1 : (1 - θ) * L 0 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hL0.le
          have h2 : θ * L M0 < 0 := mul_neg_of_pos_of_neg hθ_pos hLM0
          linarith
      linarith
    have hpos : 0 < U α 6 x - U α 2 x := by
      rw [hid]
      exact div_pos (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by linarith) (by linarith)) hLx2)
        (by positivity)
    exact ⟨by linarith, fun _ _ _ _ ↦ by linarith⟩
  · omega

/-- Low-degree (`n ≤ 6`) lower bound on the second cell `[xi α 1, xi α 2]` for `0 ≤ α`. -/
theorem second_cell {α : ℝ} (hα : 0 ≤ α) {n : ℕ} (hn : n ≤ 6) {x : ℝ}
    (hx1 : xi α 1 ≤ x) (hx2 : x ≤ xi α 2) :
    U α 2 x ≤ U α n x :=
  (second_cell_aux hα hn hx1 hx2).1

/-- Strict low-degree (`n ≤ 6`) lower bound on `[xi α 1, xi α 2]` for `0 < α`. -/
theorem second_cell_strict_of_pos {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : n ≤ 6) (hn2 : n ≠ 2)
    {x : ℝ} (hx1 : xi α 1 ≤ x) (hx2 : x ≤ xi α 2)
    (hne1 : ¬ (n = 1 ∧ x = xi α 1)) (hne3 : ¬ (n = 3 ∧ x = xi α 2)) :
    U α 2 x < U α n x :=
  (second_cell_aux hα.le hn hx1 hx2).2 hα hn2 hne1 hne3

end LowDegreeCells

section LegendreCounterexample

/-- Explicit Legendre values `U 0 n (-1 / 3)` for `0 ≤ n ≤ 6`. -/
theorem legendre_counterexample_values :
    U 0 0 (-1 / 3) = 1 ∧
    U 0 1 (-1 / 3) = -1 / 3 ∧
    U 0 2 (-1 / 3) = -1 / 3 ∧
    U 0 3 (-1 / 3) = 11 / 27 ∧
    U 0 4 (-1 / 3) = 1 / 81 ∧
    U 0 5 (-1 / 3) = -1 / 3 ∧
    U 0 6 (-1 / 3) = 47 / 243 := by
  rw [U_zero, U_one le_rfl, U_two le_rfl, U_three le_rfl, U_four le_rfl, U_five le_rfl,
    U_six le_rfl]
  norm_num

/-- Tail lower bound `(-2063 / 6561 : ℝ) ≤ U 0 n (-1 / 3)` and `(-1 / 3 : ℝ) < U 0 n (-1 / 3)`
for `7 ≤ n`. -/
theorem legendre_counterexample_tail {n : ℕ} (hn : 7 ≤ n) :
    (-2063 / 6561 : ℝ) ≤ U 0 n (-1 / 3) ∧ (-1 / 3 : ℝ) < U 0 n (-1 / 3) := by
  have hneg := neg_majorantM_le_U le_rfl hn
    (by norm_num : (-1 / 3 : ℝ) ∈ Set.Icc (-1 : ℝ) 1)
  have hM : majorantM (2 * 0 + 2) |(-1 / 3 : ℝ)| = 2063 / 6561 := by
    rw [show |(-1 / 3 : ℝ)| = 1 / 3 by norm_num, majorantM_def]
    norm_num
  rw [hM] at hneg
  exact ⟨by linarith, by linarith⟩

/-- Minimizer characterization at `(α, x) = (0, -1 / 3)`: `U 0 k (-1 / 3)` attains the global
minimum `-1 / 3` over all `n : ℕ` if and only if `k = 1 ∨ k = 2 ∨ k = 5`. -/
theorem legendre_counterexample_min_iff (k : ℕ) :
    (∀ n : ℕ, U 0 k (-1 / 3) ≤ U 0 n (-1 / 3)) ↔ k = 1 ∨ k = 2 ∨ k = 5 := by
  rcases legendre_counterexample_values with ⟨h0, h1, h2, h3, h4, h5, h6⟩
  have hge : ∀ n : ℕ, -1 / 3 ≤ U 0 n (-1 / 3) := by
    intro n
    rcases lt_or_ge n 7 with hn7 | hn7
    · interval_cases n <;> linarith
    · exact (legendre_counterexample_tail hn7).2.le
  constructor
  · intro hmin
    have hle1 : U 0 k (-1 / 3) ≤ -1 / 3 := by simpa [h1] using hmin 1
    rcases lt_or_ge k 7 with hk7 | hk7
    · interval_cases k <;>
        first | linarith | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)
    · linarith [(legendre_counterexample_tail hk7).2]
  · rintro (rfl | rfl | rfl) n
    · rw [h1]; exact hge n
    · rw [h2]; exact hge n
    · rw [h5]; exact hge n

/-- Counterexample to de Oliveira Filho's Question 1 at `(α, x, k) = (0, -1 / 3, 5)`:
`U 0 5 (-1 / 3)` is a global minimum over `ℕ`, yet `n ↦ U 0 n (-1 / 3)` is not antitone on
`Set.Iic 5` since `U 0 2 (-1 / 3) = -1 / 3 < 11 / 27 = U 0 3 (-1 / 3)`. -/
theorem legendre_counterexample_question_one :
    ∃ (α x : ℝ) (k : ℕ), 0 ≤ α ∧ x ∈ Set.Ioo (-1 : ℝ) 1 ∧
      (∀ n : ℕ, U α k x ≤ U α n x) ∧ ¬ AntitoneOn (fun n ↦ U α n x) (Set.Iic k) := by
  refine ⟨0, -1 / 3, 5, le_rfl, by norm_num,
    (legendre_counterexample_min_iff 5).mpr (Or.inr (Or.inr rfl)), fun hanti ↦ ?_⟩
  have h23 : U 0 3 (-1 / 3) ≤ U 0 2 (-1 / 3) :=
    hanti (by simp : (2 : ℕ) ∈ Set.Iic 5) (by simp : (3 : ℕ) ∈ Set.Iic 5) (by omega)
  rcases legendre_counterexample_values with ⟨_, _, h2, h3, _, _, _⟩
  linarith

/-- Non-membership `(-1 / 3 : ℝ) ∉ Set.Icc (xi 0 4) (xi 0 5)` at `α = 0`:
since `Q 0 4 (1 / 2) = -97 / 640 < 0`, the largest root `xi 0 4` satisfies `1 / 2 < xi 0 4`. -/
theorem legendre_counterexample_not_mem_cell :
    (-1 / 3 : ℝ) ∉ Set.Icc (xi 0 4) (xi 0 5) := by
  have hcd := contiguous_difference le_rfl 4 (1 / 2)
  have hU4 := U_four le_rfl (1 / 2)
  have hU5 := U_five le_rfl (1 / 2)
  have hQ_neg : Q 0 4 (1 / 2) < 0 := by linarith
  have hxi4 : 1 / 2 < xi 0 4 := by
    by_contra hle; push Not at hle
    have hnn := Polynomial.eval_normJacobiPoly_nonneg_of_ge_jacobiLargestZero
      (by norm_num : (-1 : ℝ) < 0 + 1) (by norm_num : (-1 : ℝ) < 0) 4 (fun _ ↦ hle)
    rw [← Q_def] at hnn; linarith
  rintro ⟨h1, _⟩; linarith

/-- Signs of the contiguous difference polynomials `Q 0 4 (-1 / 3)` and `Q 0 5 (-1 / 3)`
at `x = -1 / 3`. -/
theorem legendre_counterexample_Q_signs :
    Q 0 4 (-1 / 3) = 7 / 135 ∧ Q 0 5 (-1 / 3) = -16 / 243 := by
  have hcd4 := contiguous_difference le_rfl 4 (-1 / 3)
  have hcd5 := contiguous_difference le_rfl 5 (-1 / 3)
  rcases legendre_counterexample_values with ⟨_, _, _, _, h4, h5, h6⟩
  constructor <;> linarith

end LegendreCounterexample

end Papers.arxiv_2609_15473
