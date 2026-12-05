module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miroslav Krstic, Iasson Karafyllis, Luke
   Bhan, Carina Veil, "Lotka-Sharpe Neural Operators for Control of Population PDEs",
   arXiv:2604.03892 (v1), https://arxiv.org/abs/2604.03892. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_03892.LotkaSharpeOperator
public import PaperLib.Topology.MetricSpace.LipschitzSeminorm
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Lipschitz Continuity of the Lotka-Sharpe and Explicit Integral Operators

This module formalizes the operator bounds, monotonicity, and Lipschitz continuity analysis of
Krstic, Karafyllis, Bhan, and Veil, *Lotka-Sharpe Neural Operators for Control of Population PDEs*
(`arXiv:2604.03892v1`, Section 5, Section 7.1, and Appendix A.2):

- **Growth-rate bounds and monotonicity**: `one_lt_age_mul_norm`, `lotkaSharpeOp_ge_inv_mul_log`,
  `lotkaSharpeOp_le_two_mul_norm_mul_log`, `lotkaSharpeOp_mul_age_le_norm`,
  `exp_lotkaSharpeOp_mul_age_sub_one_le`, `lotkaSharpeOp_mono`.
- **Compact Lipschitz classes**: `lipschitzSeminorm_ageProfile_eq_sSup`, `HGSet`, `SSet`,
  `nonempty_SSet`, `isLotkaSharpeAdmissible_of_mem_SSet`, `lotkaSharpeOp_mem_Icc_of_mem_SSet`.
- **Theorem 1 (`\ref{thm-LS-Lip}`)**: `lotkaSharpeOp_lipschitzOn` and
  `lotkaSharpeOp_lipschitz_of_bounds` with both `lotkaSharpeOp_lipschitzConst₁` (`L₁`) and the
  exact explicit constant `lotkaSharpeOp_lipschitzConst` (`L`).
- **Lemma 1 (`\ref{lem-Lip-other}`)**: Lipschitz bounds for `gammaOp`, `kappaOp`, and `piOp` via
  parametric differentiation (`hasDerivAt_integral_of_dominated_loc_of_deriv_le`) and MVT on
  general `[ζMin, ζMax]` and `[ζMin, ζMax] ⊆ [0, ∞)`.
-/

@[expose] public section

namespace Papers.arxiv_2604_03892

open MeasureTheory Filter Topology
open scoped NNReal

section Helpers

private lemma continuous_charFn_integrand {A : ℝ} (hA : 0 ≤ A) (k μ : AgeProfile A) (ζ : ℝ) :
    Continuous (fun a ↦ extendProfile hA k a *
      Real.exp (-ζ * a - ∫ s in (0 : ℝ)..a, extendProfile hA μ s)) :=
  (continuous_extendProfile hA k).mul ((continuous_const.mul continuous_id).sub
    (intervalIntegral.continuous_primitive
      (fun x y ↦ intervalIntegrable_extendProfile hA μ x y) 0)).rexp

private lemma continuous_surv_integrand {A : ℝ} (hA : 0 ≤ A) (k μ : AgeProfile A) :
    Continuous (fun a ↦ extendProfile hA k a *
      Real.exp (-∫ s in (0 : ℝ)..a, extendProfile hA μ s)) := by
  simpa using continuous_charFn_integrand hA k μ 0

private lemma continuous_integral_tail {A : ℝ} (hA : 0 ≤ A) (μ : AgeProfile A) (ζ a : ℝ) :
    Continuous (fun s : ℝ ↦ ∫ l in s..a, (ζ + extendProfile hA μ l)) := by
  have hint : ∀ x y, IntervalIntegrable (fun l ↦ ζ + extendProfile hA μ l) volume x y :=
    fun x y ↦ (continuous_const.add (continuous_extendProfile hA μ)).intervalIntegrable x y
  have hrew : (fun s : ℝ ↦ ∫ l in s..a, (ζ + extendProfile hA μ l)) =
      fun s ↦ (∫ l in (0 : ℝ)..a, (ζ + extendProfile hA μ l)) -
        ∫ l in (0 : ℝ)..s, (ζ + extendProfile hA μ l) := by
    ext s; linarith [intervalIntegral.integral_add_adjacent_intervals (hint 0 s) (hint s a)]
  rw [hrew]; exact continuous_const.sub (intervalIntegral.continuous_primitive hint 0)

private lemma integral_const_add_profile {A : ℝ} (hA : 0 ≤ A) (μ : AgeProfile A) (ζ a b : ℝ) :
    ∫ s in a..b, (ζ + extendProfile hA μ s) =
      ζ * (b - a) + ∫ s in a..b, extendProfile hA μ s := by
  rw [intervalIntegral.integral_add intervalIntegrable_const
    (intervalIntegrable_extendProfile hA μ a b), intervalIntegral.integral_const, smul_eq_mul,
    mul_comm]

private lemma integral_mono_cont {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) (h : ∀ x ∈ Set.Icc a b, f x ≤ g x) :
    ∫ x in a..b, f x ≤ ∫ x in a..b, g x :=
  intervalIntegral.integral_mono_on hab (hf.intervalIntegrable a b) (hg.intervalIntegrable a b) h

private lemma integral_exp_neg_mul {ζ A : ℝ} (hζ : ζ ≠ 0) :
    ∫ a in (0 : ℝ)..A, Real.exp (-ζ * a) = (1 - Real.exp (-ζ * A)) / ζ := by
  let F : ℝ → ℝ := fun a ↦ -(Real.exp (-ζ * a)) / ζ
  have hderiv : ∀ a ∈ Set.uIcc 0 A, HasDerivAt F (Real.exp (-ζ * a)) a := fun a _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ -ζ * x) (-ζ) a := by
      simpa using (hasDerivAt_id a).const_mul (-ζ)
    convert h1.exp.neg.div_const ζ using 1; field_simp [hζ]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_const.mul continuous_id).rexp.intervalIntegrable 0 A)]
  simp only [F, mul_zero, Real.exp_zero]; ring

private lemma one_sub_exp_neg_le_div {y : ℝ} (hy : 0 ≤ y) :
    (1 + y / 2) * (1 - Real.exp (-y)) ≤ y := by
  let f : ℝ → ℝ := fun t ↦ (1 + t / 2) * Real.exp (-t) + (t / 2 - 1)
  have hderiv : ∀ t ∈ interior (Set.Icc 0 y),
      HasDerivWithinAt f ((1 - (1 + t) * Real.exp (-t)) / 2) (interior (Set.Icc 0 y)) t :=
    fun t _ ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x / 2) (1 / 2) t := by
        simpa using ((hasDerivAt_id t).div_const 2).const_add 1
      have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-t)) t := by
        simpa using (hasDerivAt_id t).neg.exp
      have h3 : HasDerivAt (fun x : ℝ ↦ x / 2 - 1) (1 / 2) t := by
        simpa using ((hasDerivAt_id t).div_const 2).sub_const 1
      convert ((h1.mul h2).add h3).hasDerivWithinAt using 1; ring
  have hnonneg : ∀ t ∈ interior (Set.Icc 0 y), 0 ≤ (1 - (1 + t) * Real.exp (-t)) / 2 := by
    intro t _
    have hexp : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
    have hmul := mul_le_mul_of_nonneg_right hexp (Real.exp_pos (-t)).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul; linarith
  have hf0 : (0 : ℝ) ≤ (1 + y / 2) * Real.exp (-y) + (y / 2 - 1) := by
    simpa [f] using (monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 y)
      (by dsimp [f]; fun_prop) hderiv hnonneg) ⟨le_rfl, hy⟩ ⟨hy, le_rfl⟩ hy
  linarith

private lemma exp_sub_one_le_two_mul_rpow {y u : ℝ} (hu : 1 ≤ u) (hy_le_two : y ≤ 2 * (u - 1)) :
    Real.exp y - 1 ≤ (2 * u) ^ (2 * u - 1) := by
  have hexp1 : Real.exp 1 < 3 := by
    have hb := Real.exp_bound' (x := (1 : ℝ)) (by norm_num) (by norm_num) (n := 3) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at hb; linarith
  by_cases hu2 : 2 ≤ u
  · have h1_le_log : 1 ≤ Real.log (2 * u) := by
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by linarith)
    have hmul := mul_le_mul_of_nonneg_left h1_le_log (by linarith : 0 ≤ 2 * u - 1)
    have hrpow : Real.exp y ≤ (2 * u) ^ (2 * u - 1) := by
      rw [Real.rpow_def_of_pos (by linarith), mul_comm]; exact Real.exp_le_exp.mpr (by linarith)
    linarith
  · by_cases hu32 : 3 / 2 ≤ u
    · have hexp2 : Real.exp 2 < 9 := by
        have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos 1]
      have h1 : (9 : ℝ) ≤ (2 * u) ^ (2 : ℝ) := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        norm_num
        nlinarith
      have h2 := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ 2 * u)
        (by linarith : (2 : ℝ) ≤ 2 * u - 1)
      linarith [Real.exp_le_exp.mpr (show y ≤ 2 by linarith)]
    · have h2 := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ 2 * u)
        (by linarith : (1 : ℝ) ≤ 2 * u - 1)
      rw [Real.rpow_one] at h2
      linarith [Real.exp_le_exp.mpr (show y ≤ 1 by linarith)]

private lemma abs_exp_neg_sub_exp_neg_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.exp (-x) - Real.exp (-y)| ≤ |x - y| := by
  wlog hxy : x ≤ y
  · rw [abs_sub_comm (Real.exp (-x)), abs_sub_comm x]; exact this hy hx (le_of_not_ge hxy)
  have hexp_le : Real.exp (-y) ≤ Real.exp (-x) := Real.exp_le_exp.mpr (neg_le_neg hxy)
  rw [abs_of_nonneg (sub_nonneg.mpr hexp_le), abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]
  have h1 : 1 - Real.exp (-(y - x)) ≤ y - x := by linarith [Real.one_sub_le_exp_neg (y - x)]
  rw [show Real.exp (-x) - Real.exp (-y) = Real.exp (-x) * (1 - Real.exp (-(y - x))) by
    rw [mul_sub, mul_one, ← Real.exp_add]; ring_nf]
  exact (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans
    ((mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx))
      (sub_nonneg.mpr hxy)).trans (one_mul _).le)

end Helpers

section BoundsAndMonotonicity

/-- For every admissible pair `(k, μ)`, `1 < A * ‖k‖`. -/
theorem one_lt_age_mul_norm {A : ℝ} {hA : 0 ≤ A} {k μ : AgeProfile A}
    (hadm : IsLotkaSharpeAdmissible A hA k μ) : 1 < A * ‖k‖ := by
  have hchar_le : lotkaSharpeCharFn A hA k μ 0 ≤ A * ‖k‖ := by
    rw [lotkaSharpeCharFn_def]
    have hle := integral_mono_cont hA (continuous_charFn_integrand hA k μ 0) continuous_const
      fun a ha ↦ by
        have hμ_nn : 0 ≤ ∫ s in (0 : ℝ)..a, extendProfile hA μ s :=
          intervalIntegral.integral_nonneg ha.1 fun s _ ↦ nonneg_extendProfile hA hadm.nonneg_mu s
        exact (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by linarith))
          (nonneg_extendProfile hA hadm.nonneg_k a)).trans
          (by rw [mul_one]; exact (le_abs_self _).trans (abs_extendProfile_le_norm hA k a))
    simpa [intervalIntegral.integral_const, smul_eq_mul] using hle
  linarith [hadm.one_lt_charFn_zero]

/-- Logarithmic lower bound on the Lotka-Sharpe growth rate:
`A⁻¹ * Real.log (lotkaSharpeCharFn A hA k μ 0) ≤ lotkaSharpeOp A hA k μ`. -/
theorem lotkaSharpeOp_ge_inv_mul_log {A : ℝ} {hA : 0 ≤ A} {k μ : AgeProfile A}
    (hadm : IsLotkaSharpeAdmissible A hA k μ) :
    A⁻¹ * Real.log (lotkaSharpeCharFn A hA k μ 0) ≤ lotkaSharpeOp A hA k μ := by
  set ζ := lotkaSharpeOp A hA k μ
  have hA_pos : 0 < A := hadm.age_pos
  have hbound : Real.exp (-ζ * A) * lotkaSharpeCharFn A hA k μ 0 ≤ 1 := by
    rw [← lotkaSharpeOp_charFn hadm, lotkaSharpeCharFn_def, lotkaSharpeCharFn_def,
      ← intervalIntegral.integral_const_mul]
    refine integral_mono_cont hA (continuous_const.mul (continuous_charFn_integrand hA k μ 0))
      (continuous_charFn_integrand hA k μ ζ) fun a ha ↦ ?_
    have hexp_le : Real.exp (-ζ * A) *
        Real.exp (-0 * a - ∫ s in (0 : ℝ)..a, extendProfile hA μ s) ≤
        Real.exp (-ζ * a - ∫ s in (0 : ℝ)..a, extendProfile hA μ s) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [ha.2, lotkaSharpeOp_pos hadm])
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hexp_le (nonneg_extendProfile hA hadm.nonneg_k a)
  have hchar_le : lotkaSharpeCharFn A hA k μ 0 ≤ Real.exp (ζ * A) := by
    have hmul := mul_le_mul_of_nonneg_left hbound (Real.exp_pos (ζ * A)).le
    rw [← mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_mul,
      mul_one] at hmul
    exact hmul
  have hlog : Real.log (lotkaSharpeCharFn A hA k μ 0) ≤ ζ * A := by
    simpa [Real.log_exp] using Real.log_le_log (zero_lt_one.trans hadm.one_lt_charFn_zero) hchar_le
  exact (mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hA)).trans_eq (by field_simp [hA_pos.ne'])

/-- Logarithmic upper bound on the Lotka-Sharpe growth rate:
`lotkaSharpeOp A hA k μ ≤ 2 * ‖k‖ * Real.log (2 * A * ‖k‖)`. -/
theorem lotkaSharpeOp_le_two_mul_norm_mul_log {A : ℝ} {hA : 0 ≤ A} {k μ : AgeProfile A}
    (hadm : IsLotkaSharpeAdmissible A hA k μ) :
    lotkaSharpeOp A hA k μ ≤ 2 * ‖k‖ * Real.log (2 * A * ‖k‖) := by
  set ζ := lotkaSharpeOp A hA k μ
  have hζ_pos : 0 < ζ := lotkaSharpeOp_pos hadm
  have hA_pos : 0 < A := hadm.age_pos
  have hAk : 1 < A * ‖k‖ := one_lt_age_mul_norm hadm
  have hk_norm_pos : 0 < ‖k‖ := by nlinarith
  set ε := (2 * ‖k‖)⁻¹
  have hε_pos : 0 < ε := inv_pos.mpr (by linarith)
  have hε_lt_A : ε < A := by
    have h1 : A⁻¹ < 2 * ‖k‖ := (inv_lt_iff_one_lt_mul₀ hA_pos).mpr (by linarith)
    simpa [ε] using inv_strictAnti₀ (inv_pos.mpr hA_pos) h1
  have hintζ : IntervalIntegrable _ volume 0 A :=
    (continuous_charFn_integrand hA k μ ζ).intervalIntegrable 0 A
  have h0εA : Set.uIcc 0 ε ⊆ Set.uIcc 0 A := by
    rw [Set.uIcc_of_le hε_pos.le, Set.uIcc_of_le hA]; exact Set.Icc_subset_Icc_right hε_lt_A.le
  have hεAA : Set.uIcc ε A ⊆ Set.uIcc 0 A := by
    rw [Set.uIcc_of_le hε_lt_A.le, Set.uIcc_of_le hA]; exact Set.Icc_subset_Icc_left hε_pos.le
  have hsplit : (1 : ℝ) =
      (∫ a in (0 : ℝ)..ε,
        extendProfile hA k a * Real.exp (-ζ * a - ∫ s in (0 : ℝ)..a, extendProfile hA μ s)) +
      (∫ a in ε..A,
        extendProfile hA k a * Real.exp (-ζ * a - ∫ s in (0 : ℝ)..a, extendProfile hA μ s)) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hintζ.mono_set h0εA)
      (hintζ.mono_set hεAA), ← lotkaSharpeCharFn_def, lotkaSharpeOp_charFn hadm]
  have hI1 : ∫ a in (0 : ℝ)..ε, extendProfile hA k a *
      Real.exp (-ζ * a - ∫ s in (0 : ℝ)..a, extendProfile hA μ s) ≤ 1 / 2 := by
    have hle : ∫ a in (0 : ℝ)..ε, extendProfile hA k a *
        Real.exp (-ζ * a - ∫ s in (0 : ℝ)..a, extendProfile hA μ s) ≤ ∫ _ in (0 : ℝ)..ε, ‖k‖ := by
      refine intervalIntegral.integral_mono_on hε_pos.le (hintζ.mono_set h0εA)
        intervalIntegrable_const fun a ha ↦ ?_
      have hμ_nn : 0 ≤ ∫ s in (0 : ℝ)..a, extendProfile hA μ s :=
        intervalIntegral.integral_nonneg ha.1 fun s _ ↦ nonneg_extendProfile hA hadm.nonneg_mu s
      exact (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by nlinarith [ha.1]))
        (nonneg_extendProfile hA hadm.nonneg_k a)).trans
        (by rw [mul_one]; exact (le_abs_self _).trans (abs_extendProfile_le_norm hA k a))
    have hconst : (∫ _ in (0 : ℝ)..ε, ‖k‖) = 1 / 2 := by
      simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, ε]
      field_simp [hk_norm_pos.ne']
    linarith
  have hI2 : ∫ a in ε..A, extendProfile hA k a *
      Real.exp (-ζ * a - ∫ s in (0 : ℝ)..a, extendProfile hA μ s) ≤
      Real.exp (-ζ * ε) * (A * ‖k‖) := by
    have hle : ∫ a in ε..A, extendProfile hA k a *
        Real.exp (-ζ * a - ∫ s in (0 : ℝ)..a, extendProfile hA μ s) ≤
        ∫ _ in ε..A, Real.exp (-ζ * ε) * ‖k‖ := by
      refine intervalIntegral.integral_mono_on hε_lt_A.le (hintζ.mono_set hεAA)
        intervalIntegrable_const fun a ha ↦ ?_
      have hμ_nn : 0 ≤ ∫ s in (0 : ℝ)..a, extendProfile hA μ s :=
        intervalIntegral.integral_nonneg (hε_pos.le.trans ha.1) fun s _ ↦
          nonneg_extendProfile hA hadm.nonneg_mu s
      exact (mul_le_mul ((le_abs_self _).trans (abs_extendProfile_le_norm hA k a))
        (Real.exp_le_exp.mpr (by nlinarith [ha.1])) (Real.exp_pos _).le (norm_nonneg k)).trans_eq
        (mul_comm _ _)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    exact hle.trans (by nlinarith [Real.exp_pos (-ζ * ε), norm_nonneg k])
  have hexp_le : Real.exp (ζ * ε) ≤ 2 * A * ‖k‖ := by
    have hhalf : 1 / 2 ≤ Real.exp (-ζ * ε) * (A * ‖k‖) := by linarith
    calc Real.exp (ζ * ε) = Real.exp (ζ * ε) * (2 * (1 / 2)) := by ring
      _ ≤ Real.exp (ζ * ε) * (2 * (Real.exp (-ζ * ε) * (A * ‖k‖))) := by gcongr
      _ = 2 * A * ‖k‖ := by
          rw [← mul_assoc, mul_right_comm _ 2, ← mul_assoc, ← Real.exp_add, neg_mul,
            add_neg_cancel, Real.exp_zero, one_mul]
          ring
  have hlog : ζ * ε ≤ Real.log (2 * A * ‖k‖) := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos (ζ * ε)) hexp_le
  calc ζ = ε⁻¹ * (ζ * ε) := by field_simp [hε_pos.ne']
    _ ≤ ε⁻¹ * Real.log (2 * A * ‖k‖) := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hε_pos.le)
    _ = 2 * ‖k‖ * Real.log (2 * A * ‖k‖) := by simp [ε]

/-- Upper linear bounds on `ζ * A` for every admissible `(k, μ)`:
`ζ * A ≤ A * ‖k‖` and `ζ * A ≤ 2 * (A * ‖k‖ - 1)`. -/
theorem lotkaSharpeOp_mul_age_le_norm {A : ℝ} {hA : 0 ≤ A} {k μ : AgeProfile A}
    (hadm : IsLotkaSharpeAdmissible A hA k μ) :
    lotkaSharpeOp A hA k μ * A ≤ A * ‖k‖ ∧
      lotkaSharpeOp A hA k μ * A ≤ 2 * (A * ‖k‖ - 1) := by
  set ζ := lotkaSharpeOp A hA k μ; set y := ζ * A; set u := A * ‖k‖
  have hζ_pos : 0 < ζ := lotkaSharpeOp_pos hadm
  have hA_pos : 0 < A := hadm.age_pos
  have hy_pos : 0 < y := mul_pos hζ_pos hA_pos
  have hu_gt : 1 < u := one_lt_age_mul_norm hadm
  have h1_le : (1 : ℝ) ≤ ‖k‖ * ((1 - Real.exp (-y)) / ζ) := by
    calc (1 : ℝ) = lotkaSharpeCharFn A hA k μ ζ := (lotkaSharpeOp_charFn hadm).symm
      _ ≤ ∫ a in (0 : ℝ)..A, ‖k‖ * Real.exp (-ζ * a) := by
          rw [lotkaSharpeCharFn_def]
          refine integral_mono_cont hA (continuous_charFn_integrand hA k μ ζ)
            (continuous_const.mul (continuous_const.mul continuous_id).rexp) fun a ha ↦ ?_
          have hμ_nn : 0 ≤ ∫ s in (0 : ℝ)..a, extendProfile hA μ s :=
            intervalIntegral.integral_nonneg ha.1 fun s _ ↦ nonneg_extendProfile hA hadm.nonneg_mu s
          exact mul_le_mul ((le_abs_self _).trans (abs_extendProfile_le_norm hA k a))
            (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (norm_nonneg k)
      _ = ‖k‖ * ((1 - Real.exp (-y)) / ζ) := by
          rw [intervalIntegral.integral_const_mul, integral_exp_neg_mul hζ_pos.ne',
            show -ζ * A = -y by dsimp only [y]; ring]
  have hy_le : y ≤ u * (1 - Real.exp (-y)) := by
    have hmul := mul_le_mul_of_nonneg_left h1_le hy_pos.le
    have heq : y * (‖k‖ * ((1 - Real.exp (-y)) / ζ)) = u * (1 - Real.exp (-y)) := by
      dsimp only [y, u]; field_simp [hζ_pos.ne']
    linarith
  have hy_le_u : y ≤ u :=
    hy_le.trans ((mul_le_mul_of_nonneg_left (by linarith [Real.exp_pos (-y)]) (by linarith)).trans
      (mul_one u).le)
  have hy_le_two : y ≤ 2 * (u - 1) := by
    have hmul1 := mul_le_mul_of_nonneg_left hy_le (by positivity : 0 ≤ 1 + y / 2)
    have hmul2 := mul_le_mul_of_nonneg_left (one_sub_exp_neg_le_div hy_pos.le) (by linarith : 0 ≤ u)
    have hdiv : 1 + y / 2 ≤ u := le_of_mul_le_mul_right (by linarith) hy_pos
    linarith
  exact ⟨hy_le_u, hy_le_two⟩

/-- Exponential growth bound on `lotkaSharpeOp A hA k μ * A`:
`Real.exp (lotkaSharpeOp A hA k μ * A) - 1 ≤ (2 * A * ‖k‖) ^ (2 * A * ‖k‖ - 1)`. -/
theorem exp_lotkaSharpeOp_mul_age_sub_one_le {A : ℝ} {hA : 0 ≤ A} {k μ : AgeProfile A}
    (hadm : IsLotkaSharpeAdmissible A hA k μ) :
    Real.exp (lotkaSharpeOp A hA k μ * A) - 1 ≤ (2 * A * ‖k‖) ^ (2 * A * ‖k‖ - 1) := by
  simpa [mul_assoc] using exp_sub_one_le_two_mul_rpow (one_lt_age_mul_norm hadm).le
    (lotkaSharpeOp_mul_age_le_norm hadm).2

/-- Monotonicity of the characteristic integral in `(k, μ)`. -/
theorem lotkaSharpeCharFn_mono {A : ℝ} (hA : 0 ≤ A) {k₁ k₂ μ₁ μ₂ : AgeProfile A}
    (hk₁ : ∀ a, 0 ≤ k₁ a) (hk : ∀ a, k₁ a ≤ k₂ a) (hμ : ∀ a, μ₂ a ≤ μ₁ a) (ζ : ℝ) :
    lotkaSharpeCharFn A hA k₁ μ₁ ζ ≤ lotkaSharpeCharFn A hA k₂ μ₂ ζ := by
  rw [lotkaSharpeCharFn_def, lotkaSharpeCharFn_def]
  refine integral_mono_cont hA (continuous_charFn_integrand hA k₁ μ₁ ζ)
    (continuous_charFn_integrand hA k₂ μ₂ ζ) fun a ha ↦ ?_
  have hk_ext : extendProfile hA k₁ a ≤ extendProfile hA k₂ a := by
    rw [extendProfile_apply_mem hA k₁ ha, extendProfile_apply_mem hA k₂ ha]; exact hk ⟨a, ha⟩
  have hμ_int : ∫ s in (0 : ℝ)..a, extendProfile hA μ₂ s ≤
      ∫ s in (0 : ℝ)..a, extendProfile hA μ₁ s := by
    refine integral_mono_cont ha.1 (continuous_extendProfile hA μ₂) (continuous_extendProfile hA μ₁)
      fun s hs ↦ ?_
    have hs_mem : s ∈ Set.Icc 0 A := ⟨hs.1, hs.2.trans ha.2⟩
    rw [extendProfile_apply_mem hA μ₂ hs_mem, extendProfile_apply_mem hA μ₁ hs_mem]
    exact hμ ⟨s, hs_mem⟩
  exact mul_le_mul hk_ext (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le
    ((nonneg_extendProfile hA hk₁ a).trans hk_ext)

/-- Admissibility is upward-closed in `k` and downward-closed in `μ`. -/
theorem isLotkaSharpeAdmissible_mono {A : ℝ} {hA : 0 ≤ A} {k₁ k₂ μ₁ μ₂ : AgeProfile A}
    (hadm₁ : IsLotkaSharpeAdmissible A hA k₁ μ₁) (hμ₂ : ∀ a, 0 ≤ μ₂ a)
    (hk : ∀ a, k₁ a ≤ k₂ a) (hμ : ∀ a, μ₂ a ≤ μ₁ a) :
    IsLotkaSharpeAdmissible A hA k₂ μ₂ :=
  ⟨fun a ↦ (hadm₁.nonneg_k a).trans (hk a), hμ₂,
    hadm₁.one_lt_charFn_zero.trans_le (lotkaSharpeCharFn_mono hA hadm₁.nonneg_k hk hμ 0)⟩

/-- Monotonicity of `lotkaSharpeOp`: `k₁ ≤ k₂` and `μ₂ ≤ μ₁` imply
`lotkaSharpeOp A hA k₁ μ₁ ≤ lotkaSharpeOp A hA k₂ μ₂`. -/
theorem lotkaSharpeOp_mono {A : ℝ} {hA : 0 ≤ A} {k₁ k₂ μ₁ μ₂ : AgeProfile A}
    (hadm₁ : IsLotkaSharpeAdmissible A hA k₁ μ₁) (hμ₂ : ∀ a, 0 ≤ μ₂ a)
    (hk : ∀ a, k₁ a ≤ k₂ a) (hμ : ∀ a, μ₂ a ≤ μ₁ a) :
    lotkaSharpeOp A hA k₁ μ₁ ≤ lotkaSharpeOp A hA k₂ μ₂ := by
  have hadm₂ := isLotkaSharpeAdmissible_mono hadm₁ hμ₂ hk hμ
  have hanti := lotkaSharpeCharFn_strictAnti (A := A) (hA := hA) (k := k₂) (μ := μ₂)
    hadm₂.nonneg_k (zero_lt_one.trans hadm₂.one_lt_charFn_zero)
  by_contra hlt; push Not at hlt
  have h1 := hanti hlt
  have h2 := lotkaSharpeCharFn_mono hA hadm₁.nonneg_k hk hμ (lotkaSharpeOp A hA k₁ μ₁)
  rw [lotkaSharpeOp_charFn hadm₁] at h2; rw [lotkaSharpeOp_charFn hadm₂] at h1; linarith

/-- Positivity of `kappaOp A hA k μ 0` for every admissible `(k, μ)`. -/
theorem kappaOp_zero_pos {A : ℝ} {hA : 0 ≤ A} {k μ : AgeProfile A}
    (hadm : IsLotkaSharpeAdmissible A hA k μ) : 0 < kappaOp A hA k μ 0 := by
  refine kappaOp_pos hA hadm.nonneg_k ?_ 0
  have hle : lotkaSharpeCharFn A hA k μ 0 ≤ ∫ a in (0 : ℝ)..A, extendProfile hA k a := by
    rw [lotkaSharpeCharFn_def]
    refine integral_mono_cont hA (continuous_charFn_integrand hA k μ 0)
      (continuous_extendProfile hA k) fun a ha ↦ ?_
    have hμ_nn : 0 ≤ ∫ s in (0 : ℝ)..a, extendProfile hA μ s :=
      intervalIntegral.integral_nonneg ha.1 fun s _ ↦ nonneg_extendProfile hA hadm.nonneg_mu s
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by linarith))
      (nonneg_extendProfile hA hadm.nonneg_k a)).trans_eq (mul_one _)
  linarith [hadm.one_lt_charFn_zero]

end BoundsAndMonotonicity

section FunctionSets

/-- Difference-quotient supremum characterization of `Metric.lipschitzSeminorm` on `AgeProfile A`
for `0 < A`. -/
theorem lipschitzSeminorm_ageProfile_eq_sSup {A : ℝ} (hA : 0 < A) {f : AgeProfile A}
    (hf : Metric.IsLipschitz (f : Set.Icc (0 : ℝ) A → ℝ)) :
    Metric.lipschitzSeminorm (f : Set.Icc (0 : ℝ) A → ℝ) =
      sSup {r : ℝ | ∃ a s : Set.Icc (0 : ℝ) A, a ≠ s ∧ r = |f a - f s| / |a.1 - s.1|} := by
  let Q : Set ℝ := {r : ℝ | ∃ a s : Set.Icc (0 : ℝ) A, a ≠ s ∧ r = |f a - f s| / |a.1 - s.1|}
  let a₀ : Set.Icc (0 : ℝ) A := ⟨0, ⟨le_rfl, hA.le⟩⟩
  let aA : Set.Icc (0 : ℝ) A := ⟨A, ⟨hA.le, le_rfl⟩⟩
  have hne0A : a₀ ≠ aA := fun h ↦ hA.ne' (congrArg Subtype.val h).symm
  have hQ_ne : Q.Nonempty := ⟨|f a₀ - f aA| / |a₀.1 - aA.1|, a₀, aA, hne0A, rfl⟩
  have hQ_upper : ∀ r ∈ Q, r ≤ Metric.lipschitzSeminorm (f : Set.Icc (0 : ℝ) A → ℝ) := by
    rintro r ⟨a, s, has, rfl⟩
    have hpos : 0 < |a.1 - s.1| := abs_pos.mpr (sub_ne_zero.mpr fun h ↦ has (Subtype.ext h))
    exact (div_le_iff₀ hpos).mpr (by
      simpa [Real.dist_eq, Subtype.dist_eq] using Metric.dist_le_lipschitzSeminorm_mul_dist hf a s)
  have hQ_bdd : BddAbove Q := ⟨Metric.lipschitzSeminorm (f : Set.Icc (0 : ℝ) A → ℝ), hQ_upper⟩
  have hsSup_le : sSup Q ≤ Metric.lipschitzSeminorm (f : Set.Icc (0 : ℝ) A → ℝ) :=
    csSup_le hQ_ne hQ_upper
  have hsSup_nn : 0 ≤ sSup Q :=
    (show 0 ≤ |f a₀ - f aA| / |a₀.1 - aA.1| by positivity).trans
      (le_csSup hQ_bdd ⟨a₀, aA, hne0A, rfl⟩)
  refine le_antisymm ?_ hsSup_le
  refine Metric.lipschitzSeminorm_le_of_forall hsSup_nn fun a s ↦ ?_
  by_cases has : a = s
  · subst has; simp
  · have hpos : 0 < |a.1 - s.1| := abs_pos.mpr (sub_ne_zero.mpr fun h ↦ has (Subtype.ext h))
    rw [Real.dist_eq, Subtype.dist_eq]
    exact (div_le_iff₀ hpos).mp (le_csSup hQ_bdd ⟨a, s, has, rfl⟩)

/-- Compact-ball class `H_G`: nonnegative Lipschitz functions on `[0, A]` satisfying
`‖f‖ + [f]_{C^{0,1}([0, A])} ≤ G`. -/
def HGSet (A G : ℝ) : Set (AgeProfile A) :=
  {f | (∀ a, 0 ≤ f a) ∧ Metric.IsLipschitz (f : Set.Icc (0 : ℝ) A → ℝ) ∧
    ‖f‖ + Metric.lipschitzSeminorm (f : Set.Icc (0 : ℝ) A → ℝ) ≤ G}

theorem HGSet_def (A G : ℝ) :
    HGSet A G =
      {f : AgeProfile A |
        (∀ a, 0 ≤ f a) ∧ Metric.IsLipschitz (f : Set.Icc (0 : ℝ) A → ℝ) ∧
          ‖f‖ + Metric.lipschitzSeminorm (f : Set.Icc (0 : ℝ) A → ℝ) ≤ G} := rfl

@[simp]
theorem mem_HGSet_iff {A G : ℝ} {f : AgeProfile A} :
    f ∈ HGSet A G ↔
      (∀ a, 0 ≤ f a) ∧ Metric.IsLipschitz (f : Set.Icc (0 : ℝ) A → ℝ) ∧
        ‖f‖ + Metric.lipschitzSeminorm (f : Set.Icc (0 : ℝ) A → ℝ) ≤ G := Iff.rfl

/-- Quotient characterization of `HGSet A G` for `0 < A`, eliminating `sSup` totalization. -/
theorem mem_HGSet_iff_ratio {A G : ℝ} (hA : 0 < A) {f : AgeProfile A} :
    f ∈ HGSet A G ↔
      (∀ a, 0 ≤ f a) ∧ ∀ a s : Set.Icc (0 : ℝ) A, a ≠ s → ‖f‖ + |f a - f s| / |a.1 - s.1| ≤ G := by
  constructor
  · intro hf; refine ⟨hf.1, fun a s has ↦ ?_⟩
    have hpos : 0 < |a.1 - s.1| := abs_pos.mpr (sub_ne_zero.mpr fun h ↦ has (Subtype.ext h))
    have hle : |f a - f s| / |a.1 - s.1| ≤
        Metric.lipschitzSeminorm (f : Set.Icc (0 : ℝ) A → ℝ) :=
      (div_le_iff₀ hpos).mpr (by simpa [Real.dist_eq, Subtype.dist_eq] using
        Metric.dist_le_lipschitzSeminorm_mul_dist hf.2.1 a s)
    linarith [hf.2.2]
  · rintro ⟨hnonneg, hratio⟩
    let a₀ : Set.Icc (0 : ℝ) A := ⟨0, ⟨le_rfl, hA.le⟩⟩
    let aA : Set.Icc (0 : ℝ) A := ⟨A, ⟨hA.le, le_rfl⟩⟩
    have hne0A : a₀ ≠ aA := fun h ↦ hA.ne' (congrArg Subtype.val h).symm
    have hnorm_le_G : ‖f‖ ≤ G := by
      have hq : 0 ≤ |f a₀ - f aA| / |a₀.1 - aA.1| := by positivity
      linarith [hratio a₀ aA hne0A]
    let L : ℝ≥0 := ⟨G - ‖f‖, sub_nonneg.mpr hnorm_le_G⟩
    have hL_coe : (L : ℝ) = G - ‖f‖ := rfl
    have hL : LipschitzWith L (f : Set.Icc (0 : ℝ) A → ℝ) := by
      refine LipschitzWith.of_dist_le_mul fun a s ↦ ?_
      by_cases has : a = s
      · subst has; simp
      · have hpos : 0 < |a.1 - s.1| := abs_pos.mpr (sub_ne_zero.mpr fun h ↦ has (Subtype.ext h))
        have hq : |f a - f s| / |a.1 - s.1| ≤ G - ‖f‖ := by linarith [hratio a s has]
        rw [Real.dist_eq, Subtype.dist_eq, hL_coe]; exact (div_le_iff₀ hpos).mp hq
    have hsemi : Metric.lipschitzSeminorm (f : Set.Icc (0 : ℝ) A → ℝ) ≤ G - ‖f‖ := by
      simpa [hL_coe] using Metric.lipschitzSeminorm_le_coe hL
    exact ⟨hnonneg, hL.isLipschitz, by linarith⟩

/-- Every `f ∈ HGSet A G` is `LipschitzWith` with constant `G`. -/
theorem lipschitzWith_of_mem_HGSet {A G : ℝ} {f : AgeProfile A} (hf : f ∈ HGSet A G) :
    LipschitzWith
      ⟨G, by linarith [norm_nonneg f,
        Metric.lipschitzSeminorm_nonneg (f : Set.Icc (0 : ℝ) A → ℝ), hf.2.2]⟩ f := by
  refine LipschitzWith.of_dist_le_mul fun a s ↦ ?_
  have h1 := Metric.dist_le_lipschitzSeminorm_mul_dist hf.2.1 a s
  have h2 : Metric.lipschitzSeminorm (f : Set.Icc (0 : ℝ) A → ℝ) ≤ G := by
    linarith [norm_nonneg f, hf.2.2]
  exact h1.trans (mul_le_mul_of_nonneg_right h2 dist_nonneg)

/-- Admissible box domain `S`: pairs `(k, μ) ∈ H_G × H_G` sandwiched pointwise between
`(kMin, μMin)` and `(kMax, μMax)`. -/
def SSet (A G : ℝ) (kMin kMax μMin μMax : AgeProfile A) : Set (AgeProfile A × AgeProfile A) :=
  {p | p.1 ∈ HGSet A G ∧ p.2 ∈ HGSet A G ∧
    (∀ a, kMin a ≤ p.1 a ∧ p.1 a ≤ kMax a) ∧ (∀ a, μMin a ≤ p.2 a ∧ p.2 a ≤ μMax a)}

theorem SSet_def (A G : ℝ) (kMin kMax μMin μMax : AgeProfile A) :
    SSet A G kMin kMax μMin μMax =
      {p | p.1 ∈ HGSet A G ∧ p.2 ∈ HGSet A G ∧
        (∀ a, kMin a ≤ p.1 a ∧ p.1 a ≤ kMax a) ∧ (∀ a, μMin a ≤ p.2 a ∧ p.2 a ≤ μMax a)} := rfl

@[simp]
theorem mem_SSet_iff {A G : ℝ} {kMin kMax μMin μMax : AgeProfile A}
    {p : AgeProfile A × AgeProfile A} :
    p ∈ SSet A G kMin kMax μMin μMax ↔
      p.1 ∈ HGSet A G ∧ p.2 ∈ HGSet A G ∧
        (∀ a, kMin a ≤ p.1 a ∧ p.1 a ≤ kMax a) ∧ (∀ a, μMin a ≤ p.2 a ∧ p.2 a ≤ μMax a) :=
  Iff.rfl

/-- Nonemptiness of `SSet` via `(kMin, μMax)`. -/
theorem nonempty_SSet {A G : ℝ} {kMin kMax μMin μMax : AgeProfile A}
    (hkMin : kMin ∈ HGSet A G) (hμMax : μMax ∈ HGSet A G)
    (hk_le : ∀ a, kMin a ≤ kMax a) (hμ_le : ∀ a, μMin a ≤ μMax a) :
    (kMin, μMax) ∈ SSet A G kMin kMax μMin μMax :=
  ⟨hkMin, hμMax, fun a ↦ ⟨le_rfl, hk_le a⟩, fun a ↦ ⟨hμ_le a, le_rfl⟩⟩

/-- Admissibility on a pointwise ordered profile box. -/
theorem isLotkaSharpeAdmissible_of_bounds {A : ℝ} {hA : 0 ≤ A}
    {kMin kMax μMin μMax k μ : AgeProfile A}
    (hkMin : ∀ a, 0 ≤ kMin a) (hadm : 1 < lotkaSharpeCharFn A hA kMin μMax 0)
    (hk : ∀ a, kMin a ≤ k a ∧ k a ≤ kMax a) (hμ : ∀ a, μMin a ≤ μ a ∧ μ a ≤ μMax a)
    (hμ_nonneg : ∀ a, 0 ≤ μ a) :
    IsLotkaSharpeAdmissible A hA k μ :=
  isLotkaSharpeAdmissible_mono ⟨hkMin, fun a ↦ (hμ_nonneg a).trans (hμ a).2, hadm⟩
    hμ_nonneg (fun a ↦ (hk a).1) (fun a ↦ (hμ a).2)

/-- Every `(k, μ) ∈ SSet A G kMin kMax μMin μMax` is Lotka-Sharpe admissible. -/
theorem isLotkaSharpeAdmissible_of_mem_SSet {A G : ℝ} {hA : 0 ≤ A}
    {kMin kMax μMin μMax k μ : AgeProfile A}
    (hkMin : ∀ a, 0 ≤ kMin a) (hadm : 1 < lotkaSharpeCharFn A hA kMin μMax 0)
    (hS : (k, μ) ∈ SSet A G kMin kMax μMin μMax) :
    IsLotkaSharpeAdmissible A hA k μ :=
  isLotkaSharpeAdmissible_of_bounds hkMin hadm hS.2.2.1 hS.2.2.2 hS.2.1.1

/-- Range bound `\mathcal{G}_{\mathrm{LS}}(k, μ) ∈ [ζMin, ζMax]` on an ordered box. -/
theorem lotkaSharpeOp_mem_Icc_of_bounds {A : ℝ} {hA : 0 ≤ A}
    {kMin kMax μMin μMax k μ : AgeProfile A}
    (hkMin : ∀ a, 0 ≤ kMin a) (hμMin : ∀ a, 0 ≤ μMin a)
    (hadm : 1 < lotkaSharpeCharFn A hA kMin μMax 0)
    (hk : ∀ a, kMin a ≤ k a ∧ k a ≤ kMax a) (hμ : ∀ a, μMin a ≤ μ a ∧ μ a ≤ μMax a) :
    lotkaSharpeOp A hA k μ ∈
      Set.Icc (lotkaSharpeOp A hA kMin μMax) (lotkaSharpeOp A hA kMax μMin) := by
  have hμ_nn : ∀ a, 0 ≤ μ a := fun a ↦ (hμMin a).trans (hμ a).1
  have hadm_min : IsLotkaSharpeAdmissible A hA kMin μMax :=
    ⟨hkMin, fun a ↦ (hμ_nn a).trans (hμ a).2, hadm⟩
  have hadm_kμ := isLotkaSharpeAdmissible_of_bounds hkMin hadm hk hμ hμ_nn
  exact ⟨lotkaSharpeOp_mono hadm_min hμ_nn (fun a ↦ (hk a).1) (fun a ↦ (hμ a).2),
    lotkaSharpeOp_mono hadm_kμ hμMin (fun a ↦ (hk a).2) (fun a ↦ (hμ a).1)⟩

/-- Range bound `\mathcal{G}_{\mathrm{LS}}(k, μ) ∈ [ζMin, ζMax]` for `(k, μ) ∈ SSet`. -/
theorem lotkaSharpeOp_mem_Icc_of_mem_SSet {A G : ℝ} {hA : 0 ≤ A}
    {kMin kMax μMin μMax k μ : AgeProfile A}
    (hkMin : ∀ a, 0 ≤ kMin a) (hμMin : ∀ a, 0 ≤ μMin a)
    (hadm : 1 < lotkaSharpeCharFn A hA kMin μMax 0)
    (hS : (k, μ) ∈ SSet A G kMin kMax μMin μMax) :
    lotkaSharpeOp A hA k μ ∈
      Set.Icc (lotkaSharpeOp A hA kMin μMax) (lotkaSharpeOp A hA kMax μMin) :=
  lotkaSharpeOp_mem_Icc_of_bounds hkMin hμMin hadm hS.2.2.1 hS.2.2.2

end FunctionSets

section LipschitzBounds

/-- Intermediate Lipschitz constant `L₁` of `lotkaSharpeOp` in terms of `ζMin` and `ζMax`. -/
noncomputable def lotkaSharpeOp_lipschitzConst₁ (A : ℝ) (hA : 0 ≤ A)
    (kMin kMax μMin μMax : AgeProfile A) : ℝ :=
  (Real.exp (lotkaSharpeOp A hA kMax μMin * A) - 1) /
    (lotkaSharpeOp A hA kMin μMax * kappaOp A hA kMin μMax 0)

theorem lotkaSharpeOp_lipschitzConst₁_def (A : ℝ) (hA : 0 ≤ A)
    (kMin kMax μMin μMax : AgeProfile A) :
    lotkaSharpeOp_lipschitzConst₁ A hA kMin kMax μMin μMax =
      (Real.exp (lotkaSharpeOp A hA kMax μMin * A) - 1) /
        (lotkaSharpeOp A hA kMin μMax * kappaOp A hA kMin μMax 0) := rfl

/-- Explicit Lipschitz constant `L` of `lotkaSharpeOp` expressed directly in terms of `(kMin, kMax,
μMax)`. -/
noncomputable def lotkaSharpeOp_lipschitzConst (A : ℝ) (hA : 0 ≤ A)
    (kMin kMax μMax : AgeProfile A) : ℝ :=
  (A * (2 * A * ‖kMax‖) ^ (2 * A * ‖kMax‖ - 1)) /
    (kappaOp A hA kMin μMax 0 * Real.log (lotkaSharpeCharFn A hA kMin μMax 0))

theorem lotkaSharpeOp_lipschitzConst_def (A : ℝ) (hA : 0 ≤ A)
    (kMin kMax μMax : AgeProfile A) :
    lotkaSharpeOp_lipschitzConst A hA kMin kMax μMax =
      (A * (2 * A * ‖kMax‖) ^ (2 * A * ‖kMax‖ - 1)) /
        (kappaOp A hA kMin μMax 0 * Real.log (lotkaSharpeCharFn A hA kMin μMax 0)) := rfl

/-- Dominance `L₁ ≤ L` between the intermediate and explicit Lipschitz constants. -/
theorem lotkaSharpeOp_lipschitzConst₁_le {A : ℝ} {hA : 0 ≤ A}
    {kMin kMax μMin μMax : AgeProfile A}
    (hkMin : ∀ a, 0 ≤ kMin a) (hμMin : ∀ a, 0 ≤ μMin a) (hμMax : ∀ a, 0 ≤ μMax a)
    (hk_le : ∀ a, kMin a ≤ kMax a) (hμ_le : ∀ a, μMin a ≤ μMax a)
    (hadm : 1 < lotkaSharpeCharFn A hA kMin μMax 0) :
    lotkaSharpeOp_lipschitzConst₁ A hA kMin kMax μMin μMax ≤
      lotkaSharpeOp_lipschitzConst A hA kMin kMax μMax := by
  have hadm_min : IsLotkaSharpeAdmissible A hA kMin μMax := ⟨hkMin, hμMax, hadm⟩
  have hadm_max := isLotkaSharpeAdmissible_mono hadm_min hμMin hk_le hμ_le
  have hA_pos : 0 < A := hadm_min.age_pos
  have hnum := exp_lotkaSharpeOp_mul_age_sub_one_le hadm_max
  have hlog_pos : 0 < Real.log (lotkaSharpeCharFn A hA kMin μMax 0) := Real.log_pos hadm
  have hζmin_lb := lotkaSharpeOp_ge_inv_mul_log hadm_min
  have hκ_pos : 0 < kappaOp A hA kMin μMax 0 := kappaOp_zero_pos hadm_min
  have hden_pos : 0 < A⁻¹ * Real.log (lotkaSharpeCharFn A hA kMin μMax 0) *
      kappaOp A hA kMin μMax 0 := by positivity
  have hdiv : lotkaSharpeOp_lipschitzConst₁ A hA kMin kMax μMin μMax ≤
      (2 * A * ‖kMax‖) ^ (2 * A * ‖kMax‖ - 1) /
        (A⁻¹ * Real.log (lotkaSharpeCharFn A hA kMin μMax 0) * kappaOp A hA kMin μMax 0) := by
    rw [lotkaSharpeOp_lipschitzConst₁_def]
    exact div_le_div₀ (by positivity) hnum hden_pos (mul_le_mul_of_nonneg_right hζmin_lb hκ_pos.le)
  have hrw : (2 * A * ‖kMax‖) ^ (2 * A * ‖kMax‖ - 1) /
      (A⁻¹ * Real.log (lotkaSharpeCharFn A hA kMin μMax 0) * kappaOp A hA kMin μMax 0) =
      lotkaSharpeOp_lipschitzConst A hA kMin kMax μMax := by
    rw [lotkaSharpeOp_lipschitzConst_def]; field_simp [hA_pos.ne']
  linarith

private lemma lotkaSharpeOp_sub_le_of_le {A : ℝ} (hA : 0 < A)
    {kMin kMax μMin μMax k μ kTilde μTilde : AgeProfile A}
    (hkMin : ∀ a, 0 ≤ kMin a) (hμMin : ∀ a, 0 ≤ μMin a)
    (hadm : 1 < lotkaSharpeCharFn A hA.le kMin μMax 0)
    (hk : ∀ a, kMin a ≤ k a ∧ k a ≤ kMax a) (hμ : ∀ a, μMin a ≤ μ a ∧ μ a ≤ μMax a)
    (hkT : ∀ a, kMin a ≤ kTilde a ∧ kTilde a ≤ kMax a)
    (hμT : ∀ a, μMin a ≤ μTilde a ∧ μTilde a ≤ μMax a)
    (hζ_le : lotkaSharpeOp A hA.le k μ ≤ lotkaSharpeOp A hA.le kTilde μTilde) :
    lotkaSharpeOp A hA.le kTilde μTilde - lotkaSharpeOp A hA.le k μ ≤
      lotkaSharpeOp_lipschitzConst₁ A hA.le kMin kMax μMin μMax *
        (‖kTilde - k‖ + ‖kMax‖ * A * ‖μTilde - μ‖) := by
  set ζ := lotkaSharpeOp A hA.le k μ; set ζT := lotkaSharpeOp A hA.le kTilde μTilde
  set ζMin := lotkaSharpeOp A hA.le kMin μMax; set ζMax := lotkaSharpeOp A hA.le kMax μMin
  have hμ_nn : ∀ a, 0 ≤ μ a := fun a ↦ (hμMin a).trans (hμ a).1
  have hμT_nn : ∀ a, 0 ≤ μTilde a := fun a ↦ (hμMin a).trans (hμT a).1
  have hadm_min : IsLotkaSharpeAdmissible A hA.le kMin μMax :=
    ⟨hkMin, fun a ↦ (hμ_nn a).trans (hμ a).2, hadm⟩
  have hadm_kμ := isLotkaSharpeAdmissible_of_bounds hkMin hadm hk hμ hμ_nn
  have hadm_kTμT := isLotkaSharpeAdmissible_of_bounds hkMin hadm hkT hμT hμT_nn
  have hζT_mem := lotkaSharpeOp_mem_Icc_of_bounds hkMin hμMin hadm hkT hμT
  have hζMin_pos : 0 < ζMin := lotkaSharpeOp_pos hadm_min
  have hζT_pos : 0 < ζT := lotkaSharpeOp_pos hadm_kTμT
  have hζMax_pos : 0 < ζMax := lt_of_lt_of_le hζT_pos hζT_mem.2
  let M : ℝ := ‖kTilde - k‖ + ‖kMax‖ * A * ‖μTilde - μ‖
  have hM_nn : 0 ≤ M := by positivity
  have hpt : ∀ r ∈ Set.Icc 0 A,
      |extendProfile hA.le kTilde r *
          Real.exp (-∫ s in (0 : ℝ)..r, extendProfile hA.le μTilde s) -
        extendProfile hA.le k r *
          Real.exp (-∫ s in (0 : ℝ)..r, extendProfile hA.le μ s)| ≤ M := by
    intro r hr
    let Iμ := ∫ s in (0 : ℝ)..r, extendProfile hA.le μ s
    let IμT := ∫ s in (0 : ℝ)..r, extendProfile hA.le μTilde s
    have hIμ_nn : 0 ≤ Iμ :=
      intervalIntegral.integral_nonneg hr.1 fun s _ ↦ nonneg_extendProfile hA.le hμ_nn s
    have hIμT_nn : 0 ≤ IμT :=
      intervalIntegral.integral_nonneg hr.1 fun s _ ↦ nonneg_extendProfile hA.le hμT_nn s
    have hdk : |extendProfile hA.le kTilde r - extendProfile hA.le k r| ≤ ‖kTilde - k‖ := by
      rw [extendProfile_apply_mem hA.le kTilde hr, extendProfile_apply_mem hA.le k hr]
      simpa [Real.norm_eq_abs] using (kTilde - k).norm_coe_le_norm ⟨r, hr⟩
    have hk_max : |extendProfile hA.le k r| ≤ ‖kMax‖ := by
      rw [abs_of_nonneg (nonneg_extendProfile hA.le hadm_kμ.nonneg_k r),
        extendProfile_apply_mem hA.le k hr]
      exact (hk ⟨r, hr⟩).2.trans (by
        simpa [Real.norm_eq_abs] using (le_abs_self _).trans (kMax.norm_coe_le_norm ⟨r, hr⟩))
    have hdI : |IμT - Iμ| ≤ A * ‖μTilde - μ‖ := by
      rw [← intervalIntegral.integral_sub (intervalIntegrable_extendProfile hA.le μTilde 0 r)
        (intervalIntegrable_extendProfile hA.le μ 0 r)]
      have h1 : ‖∫ s in (0 : ℝ)..r,
          (extendProfile hA.le μTilde s - extendProfile hA.le μ s)‖ ≤ ‖μTilde - μ‖ * |r - 0| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
        rw [Set.uIoc_of_le hr.1] at hs
        have hsm : s ∈ Set.Icc 0 A := ⟨hs.1.le, hs.2.trans hr.2⟩
        rw [extendProfile_apply_mem hA.le μTilde hsm, extendProfile_apply_mem hA.le μ hsm]
        simpa [Real.norm_eq_abs] using (μTilde - μ).norm_coe_le_norm ⟨s, hsm⟩
      rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hr.1, mul_comm] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right hr.2 (norm_nonneg _))
    rw [show extendProfile hA.le kTilde r * Real.exp (-IμT) -
        extendProfile hA.le k r * Real.exp (-Iμ) =
        (extendProfile hA.le kTilde r - extendProfile hA.le k r) * Real.exp (-IμT) +
          extendProfile hA.le k r * (Real.exp (-IμT) - Real.exp (-Iμ)) by ring]
    calc |(extendProfile hA.le kTilde r - extendProfile hA.le k r) * Real.exp (-IμT) +
            extendProfile hA.le k r * (Real.exp (-IμT) - Real.exp (-Iμ))|
        ≤ |extendProfile hA.le kTilde r - extendProfile hA.le k r| * Real.exp (-IμT) +
            |extendProfile hA.le k r| * |Real.exp (-IμT) - Real.exp (-Iμ)| := by
          refine (abs_add_le _ _).trans_eq ?_
          rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      _ ≤ ‖kTilde - k‖ * 1 + ‖kMax‖ * (A * ‖μTilde - μ‖) := by
          gcongr
          · exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hIμT_nn)
          · exact (abs_exp_neg_sub_exp_neg_le hIμT_nn hIμ_nn).trans hdI
      _ = M := by simp only [M, mul_one, mul_assoc]
  have hid : ∫ a in (0 : ℝ)..A,
      extendProfile hA.le k a * Real.exp (-∫ s in (0 : ℝ)..a, extendProfile hA.le μ s) *
        (Real.exp (-ζ * a) - Real.exp (-ζT * a)) =
      ∫ a in (0 : ℝ)..A, Real.exp (-ζT * a) *
        (extendProfile hA.le kTilde a *
            Real.exp (-∫ s in (0 : ℝ)..a, extendProfile hA.le μTilde s) -
          extendProfile hA.le k a *
            Real.exp (-∫ s in (0 : ℝ)..a, extendProfile hA.le μ s)) := by
    have heq12 : ∫ a in (0 : ℝ)..A,
        (extendProfile hA.le k a * Real.exp (-ζ * a - ∫ s in (0 : ℝ)..a, extendProfile hA.le μ s) -
          extendProfile hA.le k a *
            Real.exp (-ζT * a - ∫ s in (0 : ℝ)..a, extendProfile hA.le μ s)) =
        ∫ a in (0 : ℝ)..A, (extendProfile hA.le kTilde a *
            Real.exp (-ζT * a - ∫ s in (0 : ℝ)..a, extendProfile hA.le μTilde s) -
          extendProfile hA.le k a *
            Real.exp (-ζT * a - ∫ s in (0 : ℝ)..a, extendProfile hA.le μ s)) := by
      rw [intervalIntegral.integral_sub
          ((continuous_charFn_integrand hA.le k μ ζ).intervalIntegrable 0 A)
          ((continuous_charFn_integrand hA.le k μ ζT).intervalIntegrable 0 A),
        intervalIntegral.integral_sub
          ((continuous_charFn_integrand hA.le kTilde μTilde ζT).intervalIntegrable 0 A)
          ((continuous_charFn_integrand hA.le k μ ζT).intervalIntegrable 0 A),
        ← lotkaSharpeCharFn_def, ← lotkaSharpeCharFn_def, ← lotkaSharpeCharFn_def,
        lotkaSharpeOp_charFn hadm_kμ, lotkaSharpeOp_charFn hadm_kTμT]
    calc ∫ a in (0 : ℝ)..A, extendProfile hA.le k a *
          Real.exp (-∫ s in (0 : ℝ)..a, extendProfile hA.le μ s) *
          (Real.exp (-ζ * a) - Real.exp (-ζT * a))
        = ∫ a in (0 : ℝ)..A,
            (extendProfile hA.le k a *
                Real.exp (-ζ * a - ∫ s in (0 : ℝ)..a, extendProfile hA.le μ s) -
              extendProfile hA.le k a *
                Real.exp (-ζT * a - ∫ s in (0 : ℝ)..a, extendProfile hA.le μ s)) :=
          intervalIntegral.integral_congr fun a _ ↦ by
            rw [sub_eq_add_neg (-ζ * a), Real.exp_add, sub_eq_add_neg (-ζT * a), Real.exp_add]; ring
      _ = _ := heq12
      _ = _ := intervalIntegral.integral_congr fun a _ ↦ by
          simp_rw [sub_eq_add_neg (-ζT * a), Real.exp_add]; ring
  have hlhs_ge : (ζT - ζ) * Real.exp (-ζMax * A) * kappaOp A hA.le kMin μMax 0 ≤
      ∫ a in (0 : ℝ)..A, extendProfile hA.le k a *
        Real.exp (-∫ s in (0 : ℝ)..a, extendProfile hA.le μ s) *
        (Real.exp (-ζ * a) - Real.exp (-ζT * a)) := by
    have hcontL : Continuous (fun a ↦ ((ζT - ζ) * Real.exp (-ζMax * A)) *
        (a * extendProfile hA.le kMin a *
          Real.exp (-∫ s in (0 : ℝ)..a, (0 + extendProfile hA.le μMax s)))) := by
      have hp := intervalIntegral.continuous_primitive
        (fun x y ↦ (intervalIntegrable_const (c := (0 : ℝ))).add
          (intervalIntegrable_extendProfile hA.le μMax x y)) 0
      exact continuous_const.mul ((continuous_id.mul (continuous_extendProfile hA.le kMin)).mul
        hp.neg.rexp)
    have hcontR : Continuous (fun a ↦ extendProfile hA.le k a *
        Real.exp (-∫ s in (0 : ℝ)..a, extendProfile hA.le μ s) *
        (Real.exp (-ζ * a) - Real.exp (-ζT * a))) :=
      (continuous_surv_integrand hA.le k μ).mul
        ((continuous_const.mul continuous_id).rexp.sub (continuous_const.mul continuous_id).rexp)
    rw [kappaOp_def, ← intervalIntegral.integral_const_mul]
    refine integral_mono_cont hA.le hcontL hcontR fun a ha ↦ ?_
    have hk_mono : extendProfile hA.le kMin a ≤ extendProfile hA.le k a := by
      rw [extendProfile_apply_mem hA.le kMin ha, extendProfile_apply_mem hA.le k ha]
      exact (hk ⟨a, ha⟩).1
    have hμ_int : ∫ s in (0 : ℝ)..a, extendProfile hA.le μ s ≤
        ∫ s in (0 : ℝ)..a, (0 + extendProfile hA.le μMax s) := by
      refine integral_mono_cont ha.1 (continuous_extendProfile hA.le μ)
        (continuous_const.add (continuous_extendProfile hA.le μMax)) fun s hs ↦ ?_
      have hsm : s ∈ Set.Icc 0 A := ⟨hs.1, hs.2.trans ha.2⟩
      rw [zero_add, extendProfile_apply_mem hA.le μ hsm, extendProfile_apply_mem hA.le μMax hsm]
      exact (hμ ⟨s, hsm⟩).2
    have hexp_diff : (ζT - ζ) * a * Real.exp (-ζMax * A) ≤
        Real.exp (-ζ * a) - Real.exp (-ζT * a) := by
      have hr : Real.exp (-ζ * a) - Real.exp (-ζT * a) =
          (Real.exp ((ζT - ζ) * a) - 1) * Real.exp (-ζT * a) := by
        rw [sub_mul, one_mul, ← Real.exp_add]; ring_nf
      have h2 : (ζT - ζ) * a * Real.exp (-ζT * a) ≤ Real.exp (-ζ * a) - Real.exp (-ζT * a) := by
        rw [hr]; exact mul_le_mul_of_nonneg_right
          (by linarith [Real.add_one_le_exp ((ζT - ζ) * a)]) (Real.exp_pos _).le
      have h3 : Real.exp (-ζMax * A) ≤ Real.exp (-ζT * a) :=
        Real.exp_le_exp.mpr (by nlinarith [ha.1, ha.2, hζT_mem.2, hζT_pos])
      exact (mul_le_mul_of_nonneg_left h3 (mul_nonneg (sub_nonneg.mpr hζ_le) ha.1)).trans h2
    have hprod := mul_le_mul hk_mono (Real.exp_le_exp.mpr (neg_le_neg hμ_int)) (Real.exp_pos _).le
      ((nonneg_extendProfile hA.le hkMin a).trans hk_mono)
    rw [show ((ζT - ζ) * Real.exp (-ζMax * A)) * (a * extendProfile hA.le kMin a *
        Real.exp (-∫ s in (0 : ℝ)..a, (0 + extendProfile hA.le μMax s))) =
        (extendProfile hA.le kMin a *
          Real.exp (-∫ s in (0 : ℝ)..a, (0 + extendProfile hA.le μMax s))) *
          ((ζT - ζ) * a * Real.exp (-ζMax * A)) by ring]
    exact mul_le_mul hprod hexp_diff
      (mul_nonneg (mul_nonneg (sub_nonneg.mpr hζ_le) ha.1) (Real.exp_pos _).le)
      (mul_nonneg (nonneg_extendProfile hA.le hadm_kμ.nonneg_k a) (Real.exp_pos _).le)
  have hrhs_le : ∫ a in (0 : ℝ)..A, Real.exp (-ζT * a) *
        (extendProfile hA.le kTilde a *
            Real.exp (-∫ s in (0 : ℝ)..a, extendProfile hA.le μTilde s) -
          extendProfile hA.le k a *
            Real.exp (-∫ s in (0 : ℝ)..a, extendProfile hA.le μ s)) ≤
      ((1 - Real.exp (-ζMax * A)) / ζMin) * M := by
    have hcontL : Continuous (fun a ↦ Real.exp (-ζT * a) *
        (extendProfile hA.le kTilde a *
            Real.exp (-∫ s in (0 : ℝ)..a, extendProfile hA.le μTilde s) -
          extendProfile hA.le k a *
            Real.exp (-∫ s in (0 : ℝ)..a, extendProfile hA.le μ s))) :=
      (continuous_const.mul continuous_id).rexp.mul
        ((continuous_surv_integrand hA.le kTilde μTilde).sub (continuous_surv_integrand hA.le k μ))
    have hmono := integral_mono_cont hA.le hcontL
      (show Continuous fun a : ℝ ↦ Real.exp (-ζT * a) * M by fun_prop)
      fun a ha ↦ mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hpt a ha)) (Real.exp_pos _).le
    rw [intervalIntegral.integral_mul_const, integral_exp_neg_mul hζT_pos.ne'] at hmono
    have hfrac : (1 - Real.exp (-ζT * A)) / ζT ≤ (1 - Real.exp (-ζMax * A)) / ζMin :=
      div_le_div₀ (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hζT_pos])))
        (by linarith [Real.exp_le_exp.mpr (by nlinarith [hζT_mem.2] : -ζMax * A ≤ -ζT * A)])
        hζMin_pos hζT_mem.1
    exact hmono.trans (mul_le_mul_of_nonneg_right hfrac hM_nn)
  have hκ_pos : 0 < kappaOp A hA.le kMin μMax 0 := kappaOp_zero_pos hadm_min
  have hden_pos : 0 < Real.exp (-ζMax * A) * kappaOp A hA.le kMin μMax 0 :=
    mul_pos (Real.exp_pos _) hκ_pos
  have hmul_le : (ζT - ζ) * (Real.exp (-ζMax * A) * kappaOp A hA.le kMin μMax 0) ≤
      ((1 - Real.exp (-ζMax * A)) / ζMin) * M := by
    calc (ζT - ζ) * (Real.exp (-ζMax * A) * kappaOp A hA.le kMin μMax 0)
        = (ζT - ζ) * Real.exp (-ζMax * A) * kappaOp A hA.le kMin μMax 0 := by ring
      _ ≤ ((1 - Real.exp (-ζMax * A)) / ζMin) * M := hlhs_ge.trans (hid ▸ hrhs_le)
  have hdiv : ζT - ζ ≤ (((1 - Real.exp (-ζMax * A)) / ζMin) /
      (Real.exp (-ζMax * A) * kappaOp A hA.le kMin μMax 0)) * M := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos]; exact hmul_le
  have hL1_eq : ((1 - Real.exp (-ζMax * A)) / ζMin) /
      (Real.exp (-ζMax * A) * kappaOp A hA.le kMin μMax 0) =
      lotkaSharpeOp_lipschitzConst₁ A hA.le kMin kMax μMin μMax := by
    rw [lotkaSharpeOp_lipschitzConst₁_def]
    have hexp_ne : Real.exp (-ζMax * A) ≠ 0 := (Real.exp_pos _).ne'
    have hmul : (1 - Real.exp (-ζMax * A)) = Real.exp (-ζMax * A) * (Real.exp (ζMax * A) - 1) := by
      rw [mul_sub, mul_one, ← Real.exp_add]; simp
    rw [hmul]; dsimp [ζMin, ζMax]; field_simp [hζMin_pos.ne', hκ_pos.ne', hexp_ne]
  rwa [hL1_eq] at hdiv

/-- Lipschitz continuity of `lotkaSharpeOp` on the pointwise ordered box
`{(k, μ) | kMin ≤ k ≤ kMax ∧ μMin ≤ μ ≤ μMax}` with both constants `L₁` and `L`. -/
theorem lotkaSharpeOp_lipschitz_of_bounds {A : ℝ} (hA : 0 < A)
    {kMin kMax μMin μMax k μ kTilde μTilde : AgeProfile A}
    (hkMin : ∀ a, 0 ≤ kMin a) (hμMin : ∀ a, 0 ≤ μMin a)
    (hadm : 1 < lotkaSharpeCharFn A hA.le kMin μMax 0)
    (hk : ∀ a, kMin a ≤ k a ∧ k a ≤ kMax a) (hμ : ∀ a, μMin a ≤ μ a ∧ μ a ≤ μMax a)
    (hkT : ∀ a, kMin a ≤ kTilde a ∧ kTilde a ≤ kMax a)
    (hμT : ∀ a, μMin a ≤ μTilde a ∧ μTilde a ≤ μMax a) :
    |lotkaSharpeOp A hA.le kTilde μTilde - lotkaSharpeOp A hA.le k μ| ≤
        lotkaSharpeOp_lipschitzConst₁ A hA.le kMin kMax μMin μMax * ‖kTilde - k‖ +
          lotkaSharpeOp_lipschitzConst₁ A hA.le kMin kMax μMin μMax * ‖kMax‖ * A *
            ‖μTilde - μ‖ ∧
      |lotkaSharpeOp A hA.le kTilde μTilde - lotkaSharpeOp A hA.le k μ| ≤
        lotkaSharpeOp_lipschitzConst A hA.le kMin kMax μMax * ‖kTilde - k‖ +
          lotkaSharpeOp_lipschitzConst A hA.le kMin kMax μMax * ‖kMax‖ * A * ‖μTilde - μ‖ := by
  have hL1 : |lotkaSharpeOp A hA.le kTilde μTilde - lotkaSharpeOp A hA.le k μ| ≤
      lotkaSharpeOp_lipschitzConst₁ A hA.le kMin kMax μMin μMax *
        (‖kTilde - k‖ + ‖kMax‖ * A * ‖μTilde - μ‖) := by
    rcases le_total (lotkaSharpeOp A hA.le k μ) (lotkaSharpeOp A hA.le kTilde μTilde) with hle | hle
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      exact lotkaSharpeOp_sub_le_of_le hA hkMin hμMin hadm hk hμ hkT hμT hle
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
      simpa [norm_sub_rev] using lotkaSharpeOp_sub_le_of_le hA hkMin hμMin hadm hkT hμT hk hμ hle
  have hk_le : ∀ a, kMin a ≤ kMax a := fun a ↦ (hk a).1.trans (hk a).2
  have hμ_le : ∀ a, μMin a ≤ μMax a := fun a ↦ (hμ a).1.trans (hμ a).2
  have hL1_le := lotkaSharpeOp_lipschitzConst₁_le hkMin hμMin (fun a ↦ (hμMin a).trans (hμ_le a))
    hk_le hμ_le hadm
  have hL := hL1.trans (mul_le_mul_of_nonneg_right hL1_le (by positivity))
  exact ⟨by linarith, by linarith⟩

/-- Range inclusion and supremum-norm Lipschitz continuity of `lotkaSharpeOp` on
`SSet A G kMin kMax μMin μMax` with both explicit constants `L₁` and `L`. -/
theorem lotkaSharpeOp_lipschitzOn {A G : ℝ} (hA : 0 < A)
    {kMin kMax μMin μMax k μ kTilde μTilde : AgeProfile A}
    (hkMin : ∀ a, 0 ≤ kMin a) (hμMin : ∀ a, 0 ≤ μMin a)
    (hadm : 1 < lotkaSharpeCharFn A hA.le kMin μMax 0)
    (hS : (k, μ) ∈ SSet A G kMin kMax μMin μMax)
    (hSTilde : (kTilde, μTilde) ∈ SSet A G kMin kMax μMin μMax) :
    lotkaSharpeOp A hA.le k μ ∈
        Set.Icc (lotkaSharpeOp A hA.le kMin μMax) (lotkaSharpeOp A hA.le kMax μMin) ∧
      |lotkaSharpeOp A hA.le kTilde μTilde - lotkaSharpeOp A hA.le k μ| ≤
        lotkaSharpeOp_lipschitzConst₁ A hA.le kMin kMax μMin μMax * ‖kTilde - k‖ +
          lotkaSharpeOp_lipschitzConst₁ A hA.le kMin kMax μMin μMax * ‖kMax‖ * A *
            ‖μTilde - μ‖ ∧
      |lotkaSharpeOp A hA.le kTilde μTilde - lotkaSharpeOp A hA.le k μ| ≤
        lotkaSharpeOp_lipschitzConst A hA.le kMin kMax μMax * ‖kTilde - k‖ +
          lotkaSharpeOp_lipschitzConst A hA.le kMin kMax μMax * ‖kMax‖ * A * ‖μTilde - μ‖ :=
  ⟨lotkaSharpeOp_mem_Icc_of_mem_SSet hkMin hμMin hadm hS,
    lotkaSharpeOp_lipschitz_of_bounds hA hkMin hμMin hadm
      hS.2.2.1 hS.2.2.2 hSTilde.2.2.1 hSTilde.2.2.2⟩

end LipschitzBounds

section ExplicitOperatorsLipschitz

private lemma abs_integral_profile_le {A : ℝ} (hA : 0 ≤ A) (μ : AgeProfile A) {a b : ℝ}
    (hab : a ≤ b) (hba : b - a ≤ A) :
    |∫ s in a..b, extendProfile hA μ s| ≤ A * ‖μ‖ := by
  have h1 : ‖∫ s in a..b, extendProfile hA μ s‖ ≤ ‖μ‖ * |b - a| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun s _ ↦ by
      simpa [Real.norm_eq_abs] using abs_extendProfile_le_norm hA μ s
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab), mul_comm] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right hba (norm_nonneg μ))

private lemma hasDerivAt_integral_decay {A : ℝ} (hA : 0 ≤ A) (μ : AgeProfile A) {w : ℝ → ℝ}
    (hw_cont : Continuous w) {W : ℝ} (hW_nn : 0 ≤ W) (hw_bound : ∀ a ∈ Set.Ioc 0 A, |w a| ≤ W)
    (ζ₀ : ℝ) :
    HasDerivAt
      (fun ζ ↦ ∫ a in (0 : ℝ)..A, w a * Real.exp (-∫ s in (0 : ℝ)..a, (ζ + extendProfile hA μ s)))
      (∫ a in (0 : ℝ)..A,
        -(a * w a * Real.exp (-∫ s in (0 : ℝ)..a, (ζ₀ + extendProfile hA μ s)))) ζ₀ := by
  let F : ℝ → ℝ → ℝ := fun ζ a ↦ w a * Real.exp (-∫ s in (0 : ℝ)..a, (ζ + extendProfile hA μ s))
  let F' : ℝ → ℝ → ℝ := fun ζ a ↦
    -(a * w a * Real.exp (-∫ s in (0 : ℝ)..a, (ζ + extendProfile hA μ s)))
  have hprim : ∀ ζ, Continuous (fun a : ℝ ↦ ∫ s in (0 : ℝ)..a, (ζ + extendProfile hA μ s)) :=
    fun ζ ↦ intervalIntegral.continuous_primitive
      (fun x y ↦ (continuous_const.add (continuous_extendProfile hA μ)).intervalIntegrable x y) 0
  have hF_cont : ∀ ζ, Continuous (F ζ) := fun ζ ↦ hw_cont.mul (hprim ζ).neg.rexp
  have hF'_cont : ∀ ζ, Continuous (F' ζ) :=
    fun ζ ↦ ((continuous_id.mul hw_cont).mul (hprim ζ).neg.rexp).neg
  let bound : ℝ → ℝ := fun _ ↦ A * W * Real.exp ((|ζ₀| + 1) * A + A * ‖μ‖)
  have hbound : ∀ᵐ a ∂volume.restrict (Set.Ioc 0 A), ∀ ζ ∈ Metric.ball ζ₀ 1,
      ‖F' ζ a‖ ≤ bound a := by
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun a ha ζ hζ ↦ ?_
    have hζabs : |ζ| ≤ |ζ₀| + 1 := by
      rw [Metric.mem_ball, Real.dist_eq] at hζ; linarith [abs_sub_abs_le_abs_sub ζ ζ₀]
    have hexp_le : -∫ s in (0 : ℝ)..a, (ζ + extendProfile hA μ s) ≤
        (|ζ₀| + 1) * A + A * ‖μ‖ := by
      rw [integral_const_add_profile hA μ ζ 0 a, sub_zero]
      have h1 : -(ζ * a) ≤ (|ζ₀| + 1) * A :=
        (show -(ζ * a) = (-ζ) * a by ring).symm ▸
          (mul_le_mul_of_nonneg_right (neg_le_abs ζ) ha.1.le).trans
            (mul_le_mul hζabs ha.2 ha.1.le (by positivity))
      have h2 : -(∫ s in (0 : ℝ)..a, extendProfile hA μ s) ≤ A * ‖μ‖ :=
        (neg_le_abs _).trans (abs_integral_profile_le hA μ ha.1.le (by linarith [ha.2]))
      linarith
    rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_mul, abs_of_nonneg ha.1.le,
      abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (mul_le_mul ha.2 (hw_bound a ha) (abs_nonneg _) hA)
      (Real.exp_le_exp.mpr hexp_le) (Real.exp_pos _).le (by positivity)
  have hdiff : ∀ᵐ a ∂volume.restrict (Set.Ioc 0 A), ∀ ζ ∈ Metric.ball ζ₀ 1,
      HasDerivAt (fun t ↦ F t a) (F' ζ a) ζ := by
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun a _ ζ _ ↦ ?_
    let I := ∫ s in (0 : ℝ)..a, extendProfile hA μ s
    have hfun : (fun t ↦ F t a) = fun t ↦ w a * Real.exp (-(t * a + I)) := by
      ext t; dsimp only [F]; rw [integral_const_add_profile hA μ t 0 a, sub_zero]
    rw [hfun]
    refine ((((hasDerivAt_id' ζ).mul_const a).add_const I).neg.exp.const_mul (w a)).congr_deriv ?_
    simp only [F', Pi.neg_apply]; rw [integral_const_add_profile hA μ ζ 0 a, sub_zero]; ring
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds ζ₀ one_pos)
    (Eventually.of_forall fun ζ ↦ (hF_cont ζ).aestronglyMeasurable)
    ((hF_cont ζ₀).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
    (hF'_cont ζ₀).aestronglyMeasurable hbound (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    hdiff).2
  simpa only [intervalIntegral.integral_of_le hA] using hmain

/-- Derivative of `ζ ↦ gammaOp A hA g ζ μ` via parametric differentiation under the integral. -/
theorem hasDerivAt_gammaOp {A : ℝ} (hA : 0 ≤ A) (g μ : AgeProfile A) (ζ₀ : ℝ) :
    HasDerivAt (fun ζ ↦ gammaOp A hA g ζ μ)
      (∫ a in (0 : ℝ)..A,
        -(a * extendProfile hA g a *
          Real.exp (-∫ s in (0 : ℝ)..a, (ζ₀ + extendProfile hA μ s)))) ζ₀ := by
  simpa only [gammaOp_def] using
    hasDerivAt_integral_decay hA μ (continuous_extendProfile hA g) (norm_nonneg g)
      (fun a _ ↦ abs_extendProfile_le_norm hA g a) ζ₀

/-- Derivative of `ζ ↦ kappaOp A hA k μ ζ` via parametric differentiation under the integral. -/
theorem hasDerivAt_kappaOp {A : ℝ} (hA : 0 ≤ A) (k μ : AgeProfile A) (ζ₀ : ℝ) :
    HasDerivAt (fun ζ ↦ kappaOp A hA k μ ζ)
      (∫ a in (0 : ℝ)..A,
        -(a ^ 2 * extendProfile hA k a *
          Real.exp (-∫ s in (0 : ℝ)..a, (ζ₀ + extendProfile hA μ s)))) ζ₀ := by
  have hw_bound : ∀ a ∈ Set.Ioc 0 A, |a * extendProfile hA k a| ≤ A * ‖k‖ := fun a ha ↦ by
    rw [abs_mul, abs_of_nonneg ha.1.le]
    exact mul_le_mul ha.2 (abs_extendProfile_le_norm hA k a) (abs_nonneg _) hA
  have h := hasDerivAt_integral_decay hA μ (w := fun a ↦ a * extendProfile hA k a)
    (continuous_id.mul (continuous_extendProfile hA k)) (mul_nonneg hA (norm_nonneg k)) hw_bound ζ₀
  convert h using 1
  · ext ζ; rw [kappaOp_def]
  · refine intervalIntegral.integral_congr fun a _ ↦ ?_; ring

/-- Derivative of `ζ ↦ piOpFun A hA k μ ζ a` via parametric differentiation under the integral. -/
theorem hasDerivAt_piOpFun {A : ℝ} (hA : 0 ≤ A) (k μ : AgeProfile A) {a : ℝ}
    (ha : a ∈ Set.Icc 0 A) (ζ₀ : ℝ) :
    HasDerivAt (fun ζ ↦ piOpFun A hA k μ ζ a)
      (∫ s in a..A,
        -((s - a) * extendProfile hA k s *
          Real.exp (∫ l in s..a, (ζ₀ + extendProfile hA μ l)))) ζ₀ := by
  let F : ℝ → ℝ → ℝ := fun ζ s ↦
    extendProfile hA k s * Real.exp (∫ l in s..a, (ζ + extendProfile hA μ l))
  let F' : ℝ → ℝ → ℝ := fun ζ s ↦
    -((s - a) * extendProfile hA k s * Real.exp (∫ l in s..a, (ζ + extendProfile hA μ l)))
  have hF_cont : ∀ ζ, Continuous (F ζ) :=
    fun ζ ↦ (continuous_extendProfile hA k).mul (continuous_integral_tail hA μ ζ a).rexp
  have hF'_cont : ∀ ζ, Continuous (F' ζ) := fun ζ ↦
    (((continuous_id.sub continuous_const).mul (continuous_extendProfile hA k)).mul
      (continuous_integral_tail hA μ ζ a).rexp).neg
  let bound : ℝ → ℝ := fun _ ↦ A * ‖k‖ * Real.exp ((|ζ₀| + 1) * A + A * ‖μ‖)
  have hbound : ∀ᵐ s ∂volume.restrict (Set.Ioc a A), ∀ ζ ∈ Metric.ball ζ₀ 1,
      ‖F' ζ s‖ ≤ bound s := by
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ζ hζ ↦ ?_
    have hsa_nn : 0 ≤ s - a := sub_nonneg.mpr hs.1.le
    have hsa_le : s - a ≤ A := by linarith [ha.1, hs.2]
    have hζabs : |ζ| ≤ |ζ₀| + 1 := by
      rw [Metric.mem_ball, Real.dist_eq] at hζ; linarith [abs_sub_abs_le_abs_sub ζ ζ₀]
    have hexp_le : ∫ l in s..a, (ζ + extendProfile hA μ l) ≤ (|ζ₀| + 1) * A + A * ‖μ‖ := by
      rw [intervalIntegral.integral_symm, integral_const_add_profile hA μ ζ a s]
      have h1 : -(ζ * (s - a)) ≤ (|ζ₀| + 1) * A :=
        (show -(ζ * (s - a)) = (-ζ) * (s - a) by ring).symm ▸
          (mul_le_mul_of_nonneg_right (neg_le_abs ζ) hsa_nn).trans
            (mul_le_mul hζabs hsa_le hsa_nn (by positivity))
      have h2 : -(∫ l in a..s, extendProfile hA μ l) ≤ A * ‖μ‖ :=
        (neg_le_abs _).trans (abs_integral_profile_le hA μ hs.1.le hsa_le)
      linarith
    rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_mul, abs_of_nonneg hsa_nn,
      abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (mul_le_mul hsa_le (abs_extendProfile_le_norm hA k s) (abs_nonneg _) hA)
      (Real.exp_le_exp.mpr hexp_le) (Real.exp_pos _).le (by positivity)
  have hdiff : ∀ᵐ s ∂volume.restrict (Set.Ioc a A), ∀ ζ ∈ Metric.ball ζ₀ 1,
      HasDerivAt (fun t ↦ F t s) (F' ζ s) ζ := by
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun s _ ζ _ ↦ ?_
    let I := ∫ l in a..s, extendProfile hA μ l
    have hfun : (fun t ↦ F t s) = fun t ↦ extendProfile hA k s * Real.exp (-(t * (s - a) + I)) := by
      ext t; dsimp only [F]
      rw [intervalIntegral.integral_symm, integral_const_add_profile hA μ t a s]
    rw [hfun]
    refine ((((hasDerivAt_id' ζ).mul_const (s - a)).add_const I).neg.exp.const_mul
      (extendProfile hA k s)).congr_deriv ?_
    simp only [F', Pi.neg_apply]; rw [intervalIntegral.integral_symm,
      integral_const_add_profile hA μ ζ a s]; ring
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds ζ₀ one_pos)
    (Eventually.of_forall fun ζ ↦ (hF_cont ζ).aestronglyMeasurable)
    ((hF_cont ζ₀).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
    (hF'_cont ζ₀).aestronglyMeasurable hbound (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    hdiff).2
  have hrew1 : (fun ζ ↦ piOpFun A hA k μ ζ a) = fun ζ ↦ ∫ s in Set.Ioc a A, F ζ s := by
    ext ζ; rw [piOpFun_def, intervalIntegral.integral_of_le ha.2]
  rw [hrew1, intervalIntegral.integral_of_le ha.2]; exact hmain

private lemma integral_decay_lipschitzOn {A : ℝ} (hA : 0 ≤ A) (μ : AgeProfile A)
    (hμ : ∀ a, 0 ≤ μ a) {w : ℝ → ℝ} (hw_cont : Continuous w) {C : ℝ} (hC : 0 ≤ C) (p : ℕ)
    (hw : ∀ a ∈ Set.Icc 0 A, |w a| ≤ C * a ^ p) {ζMin ζMax ζ₁ ζ₂ : ℝ}
    (hζ₁ : ζ₁ ∈ Set.Icc ζMin ζMax) (hζ₂ : ζ₂ ∈ Set.Icc ζMin ζMax) :
    |(∫ a in (0 : ℝ)..A, w a * Real.exp (-∫ s in (0 : ℝ)..a, (ζ₁ + extendProfile hA μ s))) -
      (∫ a in (0 : ℝ)..A, w a * Real.exp (-∫ s in (0 : ℝ)..a, (ζ₂ + extendProfile hA μ s)))| ≤
      (C * (A ^ (p + 2) / (p + 2 : ℝ)) * Real.exp (max (-ζMin) 0 * A)) * |ζ₁ - ζ₂| := by
  let F : ℝ → ℝ := fun ζ ↦
    ∫ a in (0 : ℝ)..A, w a * Real.exp (-∫ s in (0 : ℝ)..a, (ζ + extendProfile hA μ s))
  have hw_ioc : ∀ a ∈ Set.Ioc 0 A, |w a| ≤ C * A ^ p := fun a ha ↦
    (hw a ⟨ha.1.le, ha.2⟩).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.1.le ha.2 p) hC)
  have hder : ∀ ζ, HasDerivAt F (∫ a in (0 : ℝ)..A,
      -(a * w a * Real.exp (-∫ s in (0 : ℝ)..a, (ζ + extendProfile hA μ s)))) ζ :=
    fun ζ ↦ hasDerivAt_integral_decay hA μ hw_cont (mul_nonneg hC (pow_nonneg hA p)) hw_ioc ζ
  have hbound : ∀ ζ ∈ Set.Icc ζMin ζMax,
      ‖deriv F ζ‖ ≤ C * (A ^ (p + 2) / (p + 2 : ℝ)) * Real.exp (max (-ζMin) 0 * A) := by
    intro ζ hζ
    rw [(hder ζ).deriv, Real.norm_eq_abs]
    have hcont_int : Continuous (fun a ↦ -(a * w a *
        Real.exp (-∫ s in (0 : ℝ)..a, (ζ + extendProfile hA μ s)))) :=
      ((continuous_id.mul hw_cont).mul (intervalIntegral.continuous_primitive
        (fun x y ↦ (continuous_const.add (continuous_extendProfile hA μ)).intervalIntegrable x y)
        0).neg.rexp).neg
    have h1 : |∫ a in (0 : ℝ)..A, -(a * w a *
          Real.exp (-∫ s in (0 : ℝ)..a, (ζ + extendProfile hA μ s)))| ≤
        ∫ a in (0 : ℝ)..A, C * Real.exp (max (-ζMin) 0 * A) * a ^ (p + 1) := by
      refine (intervalIntegral.abs_integral_le_integral_abs hA).trans ?_
      refine integral_mono_cont hA hcont_int.abs (continuous_const.mul (continuous_pow (p + 1)))
        fun a ha ↦ ?_
      rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg ha.1, abs_of_pos (Real.exp_pos _)]
      have hμ_nn : 0 ≤ ∫ s in (0 : ℝ)..a, extendProfile hA μ s :=
        intervalIntegral.integral_nonneg ha.1 fun s _ ↦ nonneg_extendProfile hA hμ s
      have hexp_arg : -∫ s in (0 : ℝ)..a, (ζ + extendProfile hA μ s) ≤ max (-ζMin) 0 * A := by
        rw [integral_const_add_profile hA μ ζ 0 a, sub_zero]
        have hmul : (-ζ) * a ≤ max (-ζMin) 0 * A :=
          mul_le_mul ((neg_le_neg hζ.1).trans (le_max_left _ _)) ha.2 ha.1 (le_max_right _ _)
        linarith
      calc a * |w a| * Real.exp (-∫ s in (0 : ℝ)..a, (ζ + extendProfile hA μ s))
          ≤ a * (C * a ^ p) * Real.exp (max (-ζMin) 0 * A) := mul_le_mul
            (mul_le_mul_of_nonneg_left (hw a ha) ha.1) (Real.exp_le_exp.mpr hexp_arg)
            (Real.exp_pos _).le (mul_nonneg ha.1 (mul_nonneg hC (pow_nonneg ha.1 p)))
        _ = C * Real.exp (max (-ζMin) 0 * A) * a ^ (p + 1) := by rw [pow_succ']; ring
    have h2 : ∫ a in (0 : ℝ)..A, C * Real.exp (max (-ζMin) 0 * A) * a ^ (p + 1) =
        C * (A ^ (p + 2) / (p + 2 : ℝ)) * Real.exp (max (-ζMin) 0 * A) := by
      rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (by positivity), sub_zero]
      push_cast; ring
    linarith
  simpa only [F, Real.norm_eq_abs] using
    (convex_Icc ζMin ζMax).norm_image_sub_le_of_norm_deriv_le
      (fun ζ _ ↦ (hder ζ).differentiableAt) hbound hζ₂ hζ₁

/-- General Lipschitz bound for `ζ ↦ gammaOp A hA g ζ μ` on `[ζMin, ζMax]`. -/
theorem gammaOp_lipschitzOn {A : ℝ} (hA : 0 ≤ A) {g μ : AgeProfile A}
    (hμ : ∀ a, 0 ≤ μ a) {ζMin ζMax ζ₁ ζ₂ : ℝ}
    (hζ₁ : ζ₁ ∈ Set.Icc ζMin ζMax) (hζ₂ : ζ₂ ∈ Set.Icc ζMin ζMax) :
    |gammaOp A hA g ζ₁ μ - gammaOp A hA g ζ₂ μ| ≤
      (A ^ 2 / 2 * ‖g‖ * Real.exp (max (-ζMin) 0 * A)) * |ζ₁ - ζ₂| := by
  have h := integral_decay_lipschitzOn hA μ hμ (continuous_extendProfile hA g) (norm_nonneg g) 0
    (fun a _ ↦ by simpa using abs_extendProfile_le_norm hA g a) hζ₁ hζ₂
  rw [gammaOp_def, gammaOp_def]
  convert h using 2; norm_num; ring

/-- General Lipschitz bound for `ζ ↦ kappaOp A hA k μ ζ` on `[ζMin, ζMax]`. -/
theorem kappaOp_lipschitzOn {A : ℝ} (hA : 0 ≤ A) {k μ : AgeProfile A}
    (hμ : ∀ a, 0 ≤ μ a) {ζMin ζMax ζ₁ ζ₂ : ℝ}
    (hζ₁ : ζ₁ ∈ Set.Icc ζMin ζMax) (hζ₂ : ζ₂ ∈ Set.Icc ζMin ζMax) :
    |kappaOp A hA k μ ζ₁ - kappaOp A hA k μ ζ₂| ≤
      (A ^ 3 / 3 * ‖k‖ * Real.exp (max (-ζMin) 0 * A)) * |ζ₁ - ζ₂| := by
  have hw : ∀ a ∈ Set.Icc 0 A, |a * extendProfile hA k a| ≤ ‖k‖ * a ^ 1 := fun a ha ↦ by
    rw [abs_mul, abs_of_nonneg ha.1, pow_one, mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_extendProfile_le_norm hA k a) ha.1
  have h := integral_decay_lipschitzOn hA μ hμ (w := fun a ↦ a * extendProfile hA k a)
    (continuous_id.mul (continuous_extendProfile hA k)) (norm_nonneg k) 1 hw hζ₁ hζ₂
  rw [kappaOp_def, kappaOp_def]
  convert h using 2; norm_num; ring

/-- General Lipschitz bound for `ζ ↦ piOp A hA k μ ζ` on `[ζMin, ζMax]`. -/
theorem piOp_lipschitzOn {A : ℝ} (hA : 0 ≤ A) {k μ : AgeProfile A}
    (hμ : ∀ a, 0 ≤ μ a) {ζMin ζMax ζ₁ ζ₂ : ℝ}
    (hζ₁ : ζ₁ ∈ Set.Icc ζMin ζMax) (hζ₂ : ζ₂ ∈ Set.Icc ζMin ζMax) :
    ‖piOp A hA k μ ζ₁ - piOp A hA k μ ζ₂‖ ≤
      (A ^ 2 / 2 * ‖k‖ * Real.exp (max (-ζMin) 0 * A)) * |ζ₁ - ζ₂| := by
  refine BoundedContinuousFunction.norm_le (by positivity) |>.mpr fun a ↦ ?_
  rw [FunLike.coe_sub, Pi.sub_apply, piOp_apply, piOp_apply, Real.norm_eq_abs]
  let F : ℝ → ℝ := fun ζ ↦ piOpFun A hA k μ ζ a.1
  have hbound : ∀ ζ ∈ Set.Icc ζMin ζMax,
      ‖deriv F ζ‖ ≤ A ^ 2 / 2 * ‖k‖ * Real.exp (max (-ζMin) 0 * A) := by
    intro ζ hζ
    rw [(hasDerivAt_piOpFun hA k μ a.2 ζ).deriv, Real.norm_eq_abs]
    have hcont_int : Continuous (fun s ↦ -((s - a.1) * extendProfile hA k s *
        Real.exp (∫ l in s..a.1, (ζ + extendProfile hA μ l)))) :=
      (((continuous_id.sub continuous_const).mul (continuous_extendProfile hA k)).mul
        (continuous_integral_tail hA μ ζ a.1).rexp).neg
    have h1 : |∫ s in a.1..A, -((s - a.1) * extendProfile hA k s *
          Real.exp (∫ l in s..a.1, (ζ + extendProfile hA μ l)))| ≤
        ∫ s in a.1..A, (s - a.1) * (‖k‖ * Real.exp (max (-ζMin) 0 * A)) := by
      refine (intervalIntegral.abs_integral_le_integral_abs a.2.2).trans ?_
      refine integral_mono_cont a.2.2 hcont_int.abs
        ((continuous_id.sub continuous_const).mul continuous_const) fun s hs ↦ ?_
      have hsa_nn : 0 ≤ s - a.1 := sub_nonneg.mpr hs.1
      have hsa_le : s - a.1 ≤ A := by linarith [a.2.1, hs.2]
      rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg hsa_nn, abs_of_pos (Real.exp_pos _)]
      have hμ_nn : 0 ≤ ∫ l in a.1..s, extendProfile hA μ l :=
        intervalIntegral.integral_nonneg hs.1 fun l _ ↦ nonneg_extendProfile hA hμ l
      have hexp_arg : ∫ l in s..a.1, (ζ + extendProfile hA μ l) ≤ max (-ζMin) 0 * A := by
        rw [intervalIntegral.integral_symm, integral_const_add_profile hA μ ζ a.1 s]
        have hmul : (-ζ) * (s - a.1) ≤ max (-ζMin) 0 * A :=
          mul_le_mul ((neg_le_neg hζ.1).trans (le_max_left _ _)) hsa_le hsa_nn (le_max_right _ _)
        linarith
      calc (s - a.1) * |extendProfile hA k s| * Real.exp (∫ l in s..a.1, (ζ + extendProfile hA μ l))
          ≤ (s - a.1) * ‖k‖ * Real.exp (max (-ζMin) 0 * A) := mul_le_mul
            (mul_le_mul_of_nonneg_left (abs_extendProfile_le_norm hA k s) hsa_nn)
            (Real.exp_le_exp.mpr hexp_arg) (Real.exp_pos _).le (mul_nonneg hsa_nn (norm_nonneg k))
        _ = (s - a.1) * (‖k‖ * Real.exp (max (-ζMin) 0 * A)) := by ring
    have h2 : ∫ s in a.1..A, (s - a.1) * (‖k‖ * Real.exp (max (-ζMin) 0 * A)) =
        (A - a.1) ^ 2 / 2 * ‖k‖ * Real.exp (max (-ζMin) 0 * A) := by
      rw [intervalIntegral.integral_mul_const,
        intervalIntegral.integral_comp_sub_right (fun x : ℝ ↦ x) a.1, sub_self, integral_id]
      ring
    have h3 : (A - a.1) ^ 2 / 2 * ‖k‖ * Real.exp (max (-ζMin) 0 * A) ≤
        A ^ 2 / 2 * ‖k‖ * Real.exp (max (-ζMin) 0 * A) := by
      have hsq : (A - a.1) ^ 2 ≤ A ^ 2 := sq_le_sq' (by linarith [a.2.2]) (by linarith [a.2.1])
      gcongr
    linarith
  simpa only [F, Real.norm_eq_abs] using (convex_Icc ζMin ζMax).norm_image_sub_le_of_norm_deriv_le
    (fun ζ _ ↦ (hasDerivAt_piOpFun hA k μ a.2 ζ).differentiableAt) hbound hζ₂ hζ₁

/-- Combined general Lipschitz theorem on arbitrary compact intervals `[ζMin, ζMax]`. -/
theorem explicitOps_lipschitzOn_general {A : ℝ} (hA : 0 ≤ A) {g k μ : AgeProfile A}
    (hμ : ∀ a, 0 ≤ μ a) {ζMin ζMax ζ₁ ζ₂ : ℝ}
    (hζ₁ : ζ₁ ∈ Set.Icc ζMin ζMax) (hζ₂ : ζ₂ ∈ Set.Icc ζMin ζMax) :
    |gammaOp A hA g ζ₁ μ - gammaOp A hA g ζ₂ μ| ≤
        (A ^ 2 / 2 * ‖g‖ * Real.exp (max (-ζMin) 0 * A)) * |ζ₁ - ζ₂| ∧
      |kappaOp A hA k μ ζ₁ - kappaOp A hA k μ ζ₂| ≤
        (A ^ 3 / 3 * ‖k‖ * Real.exp (max (-ζMin) 0 * A)) * |ζ₁ - ζ₂| ∧
      ‖piOp A hA k μ ζ₁ - piOp A hA k μ ζ₂‖ ≤
        (A ^ 2 / 2 * ‖k‖ * Real.exp (max (-ζMin) 0 * A)) * |ζ₁ - ζ₂| :=
  ⟨gammaOp_lipschitzOn hA hμ hζ₁ hζ₂,
   kappaOp_lipschitzOn hA hμ hζ₁ hζ₂,
   piOp_lipschitzOn hA hμ hζ₁ hζ₂⟩

/-- Sharp non-negative Lipschitz bound for `gammaOp`: `(A^2 / 2) * ‖g‖`. -/
theorem gammaOp_lipschitzOn_sharp {A : ℝ} (hA : 0 ≤ A) {g μ : AgeProfile A}
    (hμ : ∀ a, 0 ≤ μ a) {ζ₁ ζ₂ : ℝ} (hζ₁ : 0 ≤ ζ₁) (hζ₂ : 0 ≤ ζ₂) :
    |gammaOp A hA g ζ₁ μ - gammaOp A hA g ζ₂ μ| ≤ (A ^ 2 / 2 * ‖g‖) * |ζ₁ - ζ₂| := by
  simpa using gammaOp_lipschitzOn hA (g := g) (μ := μ) hμ (ζMin := 0) (ζMax := max ζ₁ ζ₂)
    ⟨hζ₁, le_max_left _ _⟩ ⟨hζ₂, le_max_right _ _⟩

/-- Lipschitz bound for `gammaOp` on `[ζMin, ζMax] ⊆ [0, ∞)` with constant
`(A^2 / 2) * ‖g‖ * Real.exp (ζMax * A)`. -/
theorem gammaOp_lipschitzOn_nonneg {A : ℝ} (hA : 0 ≤ A) {g μ : AgeProfile A}
    (hμ : ∀ a, 0 ≤ μ a) {ζMin ζMax ζ₁ ζ₂ : ℝ} (hζMin : 0 ≤ ζMin)
    (hζ₁ : ζ₁ ∈ Set.Icc ζMin ζMax) (hζ₂ : ζ₂ ∈ Set.Icc ζMin ζMax) :
    |gammaOp A hA g ζ₁ μ - gammaOp A hA g ζ₂ μ| ≤
      (A ^ 2 / 2 * ‖g‖ * Real.exp (ζMax * A)) * |ζ₁ - ζ₂| := by
  have h := gammaOp_lipschitzOn_sharp hA (g := g) (μ := μ) hμ
    (hζMin.trans hζ₁.1) (hζMin.trans hζ₂.1)
  have hexp : 1 ≤ Real.exp (ζMax * A) :=
    Real.one_le_exp (mul_nonneg (hζMin.trans hζ₁.1 |>.trans hζ₁.2) hA)
  calc |gammaOp A hA g ζ₁ μ - gammaOp A hA g ζ₂ μ|
      ≤ (A ^ 2 / 2 * ‖g‖ * 1) * |ζ₁ - ζ₂| := by simpa using h
    _ ≤ (A ^ 2 / 2 * ‖g‖ * Real.exp (ζMax * A)) * |ζ₁ - ζ₂| := by gcongr

/-- Sharp non-negative Lipschitz bound for `kappaOp`: `(A^3 / 3) * ‖k‖`. -/
theorem kappaOp_lipschitzOn_sharp {A : ℝ} (hA : 0 ≤ A) {k μ : AgeProfile A}
    (hμ : ∀ a, 0 ≤ μ a) {ζ₁ ζ₂ : ℝ} (hζ₁ : 0 ≤ ζ₁) (hζ₂ : 0 ≤ ζ₂) :
    |kappaOp A hA k μ ζ₁ - kappaOp A hA k μ ζ₂| ≤ (A ^ 3 / 3 * ‖k‖) * |ζ₁ - ζ₂| := by
  simpa using kappaOp_lipschitzOn hA (k := k) (μ := μ) hμ (ζMin := 0) (ζMax := max ζ₁ ζ₂)
    ⟨hζ₁, le_max_left _ _⟩ ⟨hζ₂, le_max_right _ _⟩

/-- Lipschitz bound for `kappaOp` on `[ζMin, ζMax] ⊆ [0, ∞)` with constant
`(A^3 / 3) * ‖k‖ * Real.exp (ζMax * A)`. -/
theorem kappaOp_lipschitzOn_nonneg {A : ℝ} (hA : 0 ≤ A) {k μ : AgeProfile A}
    (hμ : ∀ a, 0 ≤ μ a) {ζMin ζMax ζ₁ ζ₂ : ℝ} (hζMin : 0 ≤ ζMin)
    (hζ₁ : ζ₁ ∈ Set.Icc ζMin ζMax) (hζ₂ : ζ₂ ∈ Set.Icc ζMin ζMax) :
    |kappaOp A hA k μ ζ₁ - kappaOp A hA k μ ζ₂| ≤
      (A ^ 3 / 3 * ‖k‖ * Real.exp (ζMax * A)) * |ζ₁ - ζ₂| := by
  have h := kappaOp_lipschitzOn_sharp hA (k := k) (μ := μ) hμ
    (hζMin.trans hζ₁.1) (hζMin.trans hζ₂.1)
  have hexp : 1 ≤ Real.exp (ζMax * A) :=
    Real.one_le_exp (mul_nonneg (hζMin.trans hζ₁.1 |>.trans hζ₁.2) hA)
  calc |kappaOp A hA k μ ζ₁ - kappaOp A hA k μ ζ₂|
      ≤ (A ^ 3 / 3 * ‖k‖ * 1) * |ζ₁ - ζ₂| := by simpa using h
    _ ≤ (A ^ 3 / 3 * ‖k‖ * Real.exp (ζMax * A)) * |ζ₁ - ζ₂| := by gcongr

/-- Sharp non-negative Lipschitz bound for `piOp`: `(A^2 / 2) * ‖k‖`. -/
theorem piOp_lipschitzOn_sharp {A : ℝ} (hA : 0 ≤ A) {k μ : AgeProfile A}
    (hμ : ∀ a, 0 ≤ μ a) {ζ₁ ζ₂ : ℝ} (hζ₁ : 0 ≤ ζ₁) (hζ₂ : 0 ≤ ζ₂) :
    ‖piOp A hA k μ ζ₁ - piOp A hA k μ ζ₂‖ ≤ (A ^ 2 / 2 * ‖k‖) * |ζ₁ - ζ₂| := by
  simpa using piOp_lipschitzOn hA (k := k) (μ := μ) hμ (ζMin := 0) (ζMax := max ζ₁ ζ₂)
    ⟨hζ₁, le_max_left _ _⟩ ⟨hζ₂, le_max_right _ _⟩

/-- Lipschitz bound for `piOp` on `[ζMin, ζMax] ⊆ [0, ∞)` with constant
`L_π = (A^2 / 2) * ‖k‖ * Real.exp (ζMax * A)`. -/
theorem piOp_lipschitzOn_nonneg {A : ℝ} (hA : 0 ≤ A) {k μ : AgeProfile A}
    (hμ : ∀ a, 0 ≤ μ a) {ζMin ζMax ζ₁ ζ₂ : ℝ} (hζMin : 0 ≤ ζMin)
    (hζ₁ : ζ₁ ∈ Set.Icc ζMin ζMax) (hζ₂ : ζ₂ ∈ Set.Icc ζMin ζMax) :
    ‖piOp A hA k μ ζ₁ - piOp A hA k μ ζ₂‖ ≤
      (A ^ 2 / 2 * ‖k‖ * Real.exp (ζMax * A)) * |ζ₁ - ζ₂| := by
  have h := piOp_lipschitzOn_sharp hA (k := k) (μ := μ) hμ
    (hζMin.trans hζ₁.1) (hζMin.trans hζ₂.1)
  have hexp : 1 ≤ Real.exp (ζMax * A) :=
    Real.one_le_exp (mul_nonneg (hζMin.trans hζ₁.1 |>.trans hζ₁.2) hA)
  calc ‖piOp A hA k μ ζ₁ - piOp A hA k μ ζ₂‖
      ≤ (A ^ 2 / 2 * ‖k‖ * 1) * |ζ₁ - ζ₂| := by simpa using h
    _ ≤ (A ^ 2 / 2 * ‖k‖ * Real.exp (ζMax * A)) * |ζ₁ - ζ₂| := by gcongr

/-- Combined Lipschitz continuity of `gammaOp`, `kappaOp`, and `piOp` with respect to `ζ` on
`[ζMin, ζMax] ⊆ [0, ∞)`. -/
theorem explicitOps_lipschitzOn {A : ℝ} (hA : 0 ≤ A) {g k μ : AgeProfile A}
    (hμ : ∀ a, 0 ≤ μ a) {ζMin ζMax ζ₁ ζ₂ : ℝ} (hζMin : 0 ≤ ζMin)
    (hζ₁ : ζ₁ ∈ Set.Icc ζMin ζMax) (hζ₂ : ζ₂ ∈ Set.Icc ζMin ζMax) :
    |gammaOp A hA g ζ₁ μ - gammaOp A hA g ζ₂ μ| ≤
        (A ^ 2 / 2 * ‖g‖ * Real.exp (ζMax * A)) * |ζ₁ - ζ₂| ∧
      |kappaOp A hA k μ ζ₁ - kappaOp A hA k μ ζ₂| ≤
        (A ^ 3 / 3 * ‖k‖ * Real.exp (ζMax * A)) * |ζ₁ - ζ₂| ∧
      ‖piOp A hA k μ ζ₁ - piOp A hA k μ ζ₂‖ ≤
        (A ^ 2 / 2 * ‖k‖ * Real.exp (ζMax * A)) * |ζ₁ - ζ₂| :=
  ⟨gammaOp_lipschitzOn_nonneg hA hμ hζMin hζ₁ hζ₂,
   kappaOp_lipschitzOn_nonneg hA hμ hζMin hζ₁ hζ₂,
   piOp_lipschitzOn_nonneg hA hμ hζMin hζ₁ hζ₂⟩

/-- Under `A ≤ 2`, the constant `A * ‖g‖ * Real.exp (ζMax * A)` holds for `gammaOp`. -/
theorem gammaOp_lipschitzOn_paper_of_age_le_two {A : ℝ} (hA : 0 ≤ A) (hA2 : A ≤ 2)
    {g μ : AgeProfile A} (hμ : ∀ a, 0 ≤ μ a) {ζMin ζMax ζ₁ ζ₂ : ℝ} (hζMin : 0 ≤ ζMin)
    (hζ₁ : ζ₁ ∈ Set.Icc ζMin ζMax) (hζ₂ : ζ₂ ∈ Set.Icc ζMin ζMax) :
    |gammaOp A hA g ζ₁ μ - gammaOp A hA g ζ₂ μ| ≤
      (A * ‖g‖ * Real.exp (ζMax * A)) * |ζ₁ - ζ₂| := by
  have h := gammaOp_lipschitzOn_nonneg hA (g := g) (μ := μ) hμ hζMin hζ₁ hζ₂
  have hA_sq : A ^ 2 / 2 ≤ A := by nlinarith
  exact h.trans (by gcongr)

/-- Under `A ≤ 3`, the constant `A^2 * ‖k‖ * Real.exp (ζMax * A)` holds for `kappaOp`. -/
theorem kappaOp_lipschitzOn_paper_of_age_le_three {A : ℝ} (hA : 0 ≤ A) (hA3 : A ≤ 3)
    {k μ : AgeProfile A} (hμ : ∀ a, 0 ≤ μ a) {ζMin ζMax ζ₁ ζ₂ : ℝ} (hζMin : 0 ≤ ζMin)
    (hζ₁ : ζ₁ ∈ Set.Icc ζMin ζMax) (hζ₂ : ζ₂ ∈ Set.Icc ζMin ζMax) :
    |kappaOp A hA k μ ζ₁ - kappaOp A hA k μ ζ₂| ≤
      (A ^ 2 * ‖k‖ * Real.exp (ζMax * A)) * |ζ₁ - ζ₂| := by
  have h := kappaOp_lipschitzOn_nonneg hA (k := k) (μ := μ) hμ hζMin hζ₁ hζ₂
  have hA_cube : A ^ 3 / 3 ≤ A ^ 2 :=
    (show A ^ 3 / 3 = A ^ 2 * (A / 3) by ring).symm ▸
      (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg A)).trans_eq (mul_one _)
  exact h.trans (by gcongr)

end ExplicitOperatorsLipschitz

section ErrataWitnesses

private lemma exp_neg_le_one_sub_add_half_sq {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  let f : ℝ → ℝ := fun t ↦ (1 - t) + t ^ 2 / 2 - Real.exp (-t)
  have hderiv : ∀ t ∈ interior (Set.Icc 0 x),
      HasDerivWithinAt f (Real.exp (-t) - (1 - t)) (interior (Set.Icc 0 x)) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) t := by simpa using (hasDerivAt_id t).const_sub 1
    have h2 : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) t t := by
      simpa using (hasDerivAt_pow 2 t).div_const 2
    have h3 : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_id t).neg.exp
    convert ((h1.add h2).sub h3).hasDerivWithinAt using 1; ring
  have hf0 : (0 : ℝ) ≤ (1 - x) + x ^ 2 / 2 - Real.exp (-x) := by
    simpa [f] using (monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 x)
      (by dsimp [f]; fun_prop) hderiv fun t _ ↦ sub_nonneg.mpr (Real.one_sub_le_exp_neg t))
      ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
  linarith

private lemma erratum_integral_pow_lower (h : (0 : ℝ) ≤ 4) (p : ℕ) :
    (249 / 250 : ℝ) * ((1 / 100 : ℝ) * (4 ^ (p + 2) / (p + 2 : ℝ)) -
        (1 / 20000 : ℝ) * (4 ^ (p + 3) / (p + 3 : ℝ))) ≤
      ∫ a in (0 : ℝ)..4,
        a ^ p * (Real.exp (-((1 / 1000 : ℝ) * a)) * (1 - Real.exp (-((1 / 100 : ℝ) * a)))) := by
  have heval : ∫ a in (0 : ℝ)..4,
      (249 / 250 : ℝ) * ((1 / 100 : ℝ) * a ^ (p + 1) - (1 / 20000 : ℝ) * a ^ (p + 2)) =
      (249 / 250 : ℝ) * ((1 / 100 : ℝ) * (4 ^ (p + 2) / (p + 2 : ℝ)) -
        (1 / 20000 : ℝ) * (4 ^ (p + 3) / (p + 3 : ℝ))) := by
    have hsub := intervalIntegral.integral_sub (μ := volume)
      ((show Continuous fun a : ℝ ↦ (1 / 100 : ℝ) * a ^ (p + 1) by fun_prop).intervalIntegrable 0 4)
      ((show Continuous fun a : ℝ ↦ (1 / 20000 : ℝ) * a ^ (p + 2) by
        fun_prop).intervalIntegrable 0 4)
    rw [intervalIntegral.integral_const_mul, hsub, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_pow, integral_pow,
      zero_pow (by positivity), zero_pow (by positivity), sub_zero, sub_zero]
    push_cast; ring
  rw [← heval]
  refine integral_mono_cont h (by fun_prop) (by fun_prop) fun a ha ↦ ?_
  have h1 : (249 / 250 : ℝ) ≤ Real.exp (-((1 / 1000 : ℝ) * a)) := by
    linarith [Real.one_sub_le_exp_neg ((1 / 1000 : ℝ) * a), ha.2]
  have h2 : (1 / 100 : ℝ) * a - ((1 / 100 : ℝ) * a) ^ 2 / 2 ≤
      1 - Real.exp (-((1 / 100 : ℝ) * a)) := by
    linarith [exp_neg_le_one_sub_add_half_sq (x := (1 / 100 : ℝ) * a) (by linarith [ha.1])]
  have hmul := mul_le_mul_of_nonneg_left
    (mul_le_mul h1 h2 (by nlinarith [ha.1, ha.2]) (Real.exp_pos _).le) (pow_nonneg ha.1 p)
  exact le_of_eq_of_le (by rw [pow_succ, pow_succ]; ring) hmul

/-- Counterexample for `A = 4` on positive profiles showing that the Lipschitz factor
`A * ‖g‖ * Real.exp (ζMax * A)` underbounds `|gammaOp A hA g ζ₁ μ - gammaOp A hA g ζ₂ μ|`. -/
theorem erratum_gammaOp_lipschitzConst :
    let A : ℝ := 4
    let hA : 0 ≤ A := by norm_num
    let g : AgeProfile A := BoundedContinuousFunction.const _ 1
    let μ : AgeProfile A := BoundedContinuousFunction.const _ (1 / 1000)
    (∀ a, 0 ≤ g a) ∧ (∀ a, 0 ≤ μ a) ∧
      (0 < ∫ a in (0 : ℝ)..A, extendProfile hA g a) ∧
      (0 < ∫ a in (0 : ℝ)..A, extendProfile hA μ a) ∧
      (A * ‖g‖ * Real.exp ((1 / 100 : ℝ) * A)) * |(0 : ℝ) - 1 / 100| <
        |gammaOp A hA g 0 μ - gammaOp A hA g (1 / 100) μ| := by
  have hg_ext : ∀ (h : (0 : ℝ) ≤ 4) a,
      extendProfile h (BoundedContinuousFunction.const (Set.Icc (0 : ℝ) 4) 1) a = 1 :=
    fun _ _ ↦ by rw [extendProfile_def]; rfl
  have hμ_ext : ∀ (h : (0 : ℝ) ≤ 4) a,
      extendProfile h (BoundedContinuousFunction.const (Set.Icc (0 : ℝ) 4) (1 / 1000)) a =
        1 / 1000 :=
    fun _ _ ↦ by rw [extendProfile_def]; rfl
  have hne : Nonempty (Set.Icc (0 : ℝ) 4) := ⟨⟨0, ⟨le_rfl, by norm_num⟩⟩⟩
  have hrhs_lt : (4 * ‖BoundedContinuousFunction.const (Set.Icc (0 : ℝ) 4) (1 : ℝ)‖ *
      Real.exp ((1 / 100 : ℝ) * 4)) * |(0 : ℝ) - 1 / 100| < 1 / 20 := by
    have hexp := Real.exp_bound_div_one_sub_of_interval (x := 1 / 25) (by norm_num) (by norm_num)
    norm_num at hexp ⊢; linarith
  have hsub (h : (0 : ℝ) ≤ 4) :
      gammaOp 4 h (BoundedContinuousFunction.const _ 1) 0
          (BoundedContinuousFunction.const _ (1 / 1000)) -
        gammaOp 4 h (BoundedContinuousFunction.const _ 1) (1 / 100)
          (BoundedContinuousFunction.const _ (1 / 1000)) =
      ∫ a in (0 : ℝ)..4, 1 *
        (Real.exp (-((1 / 1000 : ℝ) * a)) * (1 - Real.exp (-((1 / 100 : ℝ) * a)))) := by
    have hc (ζ : ℝ) : Continuous (fun a : ℝ ↦
        extendProfile h (BoundedContinuousFunction.const _ 1) a *
          Real.exp (-∫ s in (0 : ℝ)..a,
            (ζ + extendProfile h (BoundedContinuousFunction.const _ (1 / 1000)) s))) := by
      simp_rw [hg_ext h, hμ_ext h]; fun_prop
    rw [gammaOp_def, gammaOp_def,
      ← intervalIntegral.integral_sub ((hc 0).intervalIntegrable 0 4)
        ((hc (1 / 100)).intervalIntegrable 0 4)]
    refine intervalIntegral.integral_congr fun a _ ↦ ?_
    simp_rw [hg_ext h, hμ_ext h, intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul]
    rw [show -(a * (0 + 1 / 1000)) = -(1 / 1000 * a) by ring,
      show -(a * (1 / 100 + 1 / 1000)) = -(1 / 1000 * a) + -(1 / 100 * a) by ring, Real.exp_add]
    ring
  have hlow (h : (0 : ℝ) ≤ 4) : (1 / 20 : ℝ) <
      gammaOp 4 h (BoundedContinuousFunction.const _ 1) 0
          (BoundedContinuousFunction.const _ (1 / 1000)) -
        gammaOp 4 h (BoundedContinuousFunction.const _ 1) (1 / 100)
          (BoundedContinuousFunction.const _ (1 / 1000)) := by
    have hp := erratum_integral_pow_lower h 0
    simp only [pow_zero] at hp; rw [← hsub h] at hp; norm_num at hp; linarith
  refine ⟨fun _ ↦ by norm_num, fun _ ↦ by norm_num, ?_, ?_,
    (lt_trans hrhs_lt (hlow _)).trans_le (le_abs_self _)⟩
  · simp [hg_ext]
  · simp_rw [hμ_ext]; norm_num

/-- Counterexample for `A = 4` on admissible profiles showing that the Lipschitz factor
`A^2 * ‖k‖ * Real.exp (ζMax * A)` underbounds `|kappaOp A hA k μ ζ₁ - kappaOp A hA k μ ζ₂|`. -/
theorem erratum_kappaOp_lipschitzConst :
    let A : ℝ := 4
    let hA : 0 ≤ A := by norm_num
    let k : AgeProfile A := BoundedContinuousFunction.const _ 1
    let μ : AgeProfile A := BoundedContinuousFunction.const _ (1 / 1000)
    IsLotkaSharpeAdmissible A hA k μ ∧
      (0 < ∫ a in (0 : ℝ)..A, extendProfile hA μ a) ∧
      (A ^ 2 * ‖k‖ * Real.exp ((1 / 100 : ℝ) * A)) * |(0 : ℝ) - 1 / 100| <
        |kappaOp A hA k μ 0 - kappaOp A hA k μ (1 / 100)| := by
  have hk_ext : ∀ (h : (0 : ℝ) ≤ 4) a,
      extendProfile h (BoundedContinuousFunction.const (Set.Icc (0 : ℝ) 4) 1) a = 1 :=
    fun _ _ ↦ by rw [extendProfile_def]; rfl
  have hμ_ext : ∀ (h : (0 : ℝ) ≤ 4) a,
      extendProfile h (BoundedContinuousFunction.const (Set.Icc (0 : ℝ) 4) (1 / 1000)) a =
        1 / 1000 :=
    fun _ _ ↦ by rw [extendProfile_def]; rfl
  have hadm (h : (0 : ℝ) ≤ 4) : IsLotkaSharpeAdmissible 4 h
      (BoundedContinuousFunction.const _ 1) (BoundedContinuousFunction.const _ (1 / 1000)) := by
    refine ⟨fun _ ↦ by norm_num, fun _ ↦ by norm_num, ?_⟩
    rw [lotkaSharpeCharFn_def]
    have hlow := integral_mono_cont h
      (show Continuous fun a : ℝ ↦ 1 - (1 / 1000 : ℝ) * a by fun_prop)
      (continuous_charFn_integrand h
        (BoundedContinuousFunction.const _ 1) (BoundedContinuousFunction.const _ (1 / 1000)) 0)
      fun a _ ↦ by
        simp_rw [hk_ext h, hμ_ext h, intervalIntegral.integral_const, smul_eq_mul,
          sub_zero, one_mul]
        rw [show -0 * a - a * (1 / 1000) = -((1 / 1000 : ℝ) * a) by ring]
        exact Real.one_sub_le_exp_neg ((1 / 1000 : ℝ) * a)
    have heval : ∫ a in (0 : ℝ)..4, (1 - (1 / 1000 : ℝ) * a) = 4 - 8 / 1000 := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const
          ((show Continuous fun a : ℝ ↦ (1 / 1000 : ℝ) * a by fun_prop).intervalIntegrable 0 4),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
      norm_num
    linarith
  have hne : Nonempty (Set.Icc (0 : ℝ) 4) := ⟨⟨0, ⟨le_rfl, by norm_num⟩⟩⟩
  have hrhs_lt : (4 ^ 2 * ‖BoundedContinuousFunction.const (Set.Icc (0 : ℝ) 4) (1 : ℝ)‖ *
      Real.exp ((1 / 100 : ℝ) * 4)) * |(0 : ℝ) - 1 / 100| < 1 / 5 := by
    have hexp := Real.exp_bound_div_one_sub_of_interval (x := 1 / 25) (by norm_num) (by norm_num)
    norm_num at hexp ⊢; linarith
  have hsub (h : (0 : ℝ) ≤ 4) :
      kappaOp 4 h (BoundedContinuousFunction.const _ 1)
          (BoundedContinuousFunction.const _ (1 / 1000)) 0 -
        kappaOp 4 h (BoundedContinuousFunction.const _ 1)
          (BoundedContinuousFunction.const _ (1 / 1000)) (1 / 100) =
      ∫ a in (0 : ℝ)..4, a ^ 1 *
        (Real.exp (-((1 / 1000 : ℝ) * a)) * (1 - Real.exp (-((1 / 100 : ℝ) * a)))) := by
    have hc (ζ : ℝ) : Continuous (fun a : ℝ ↦
        a * extendProfile h (BoundedContinuousFunction.const _ 1) a *
          Real.exp (-∫ s in (0 : ℝ)..a,
            (ζ + extendProfile h (BoundedContinuousFunction.const _ (1 / 1000)) s))) := by
      simp_rw [hk_ext h, hμ_ext h]; fun_prop
    rw [kappaOp_def, kappaOp_def,
      ← intervalIntegral.integral_sub ((hc 0).intervalIntegrable 0 4)
        ((hc (1 / 100)).intervalIntegrable 0 4)]
    refine intervalIntegral.integral_congr fun a _ ↦ ?_
    simp_rw [hk_ext h, hμ_ext h, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]
    rw [show -(a * (0 + 1 / 1000)) = -(1 / 1000 * a) by ring,
      show -(a * (1 / 100 + 1 / 1000)) = -(1 / 1000 * a) + -(1 / 100 * a) by ring, Real.exp_add]
    ring
  have hlow (h : (0 : ℝ) ≤ 4) : (1 / 5 : ℝ) <
      kappaOp 4 h (BoundedContinuousFunction.const _ 1)
          (BoundedContinuousFunction.const _ (1 / 1000)) 0 -
        kappaOp 4 h (BoundedContinuousFunction.const _ 1)
          (BoundedContinuousFunction.const _ (1 / 1000)) (1 / 100) := by
    have hp := erratum_integral_pow_lower h 1
    rw [← hsub h] at hp; norm_num at hp; linarith
  refine ⟨hadm _, ?_, (lt_trans hrhs_lt (hlow _)).trans_le (le_abs_self _)⟩
  simp_rw [hμ_ext]; norm_num

end ErrataWitnesses

end Papers.arxiv_2604_03892

end
