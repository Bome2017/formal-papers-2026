module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Maran, Csaba Szepesvári, "Sharper
   Guarantees for Misspecified Kernelized Bandit Optimization", arXiv:2605.05967 (v1),
   https://arxiv.org/abs/2605.05967. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.Jackson.Direct
public import PaperLib.Analysis.Approximation.SimplexBernstein.PolyApprox
public import Mathlib.Topology.MetricSpace.Holder

import PaperLib.Analysis.Fourier.Summability.Convergence
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Papers.arxiv_2605_05967.RegretFloorCuspIntegral

/-!
# Exact `Θ(1 / √m)` Polynomial Approximation Bounds for `√|u|` on `[-1, 1]`

Develops the Jackson upper bound and Fejér-shift lower bound for `sqrtAbsMap` (`u ↦ √|u|` on
`[-1, 1]`):

- `sqrtAbsMap` (`_apply`): continuous map `u ↦ √|u|` on `[-1, 1]`.
- `abs_sqrt_sub_sqrt_le`: elementary `1/2`-Hölder inequality `|√a - √b| ≤ √|a - b|`.
- `bestPolyErrorIcc_neg_one_one_sqrtAbs_bounds`: exact two-sided `Θ(1 / √k)` uniform polynomial
  approximation rate on `[-1, 1]`.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_05967

open Filter MeasureTheory Metric Set Topology
open scoped NNReal Real

/-- Elementary `1/2`-Hölder inequality for real square roots:
`|Real.sqrt a - Real.sqrt b| ≤ Real.sqrt |a - b|`. -/
lemma abs_sqrt_sub_sqrt_le (a b : ℝ) : |Real.sqrt a - Real.sqrt b| ≤ Real.sqrt |a - b| := by
  by_cases ha : a < 0
  · rw [Real.sqrt_eq_zero_of_nonpos ha.le, zero_sub, abs_neg,
      abs_of_nonneg (Real.sqrt_nonneg b)]
    by_cases hb : 0 ≤ b
    · refine Real.sqrt_le_sqrt ?_
      rw [abs_of_nonpos (by linarith : a - b ≤ 0), neg_sub]
      linarith
    · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hb)]; exact Real.sqrt_nonneg _
  · by_cases hb : b < 0
    · rw [Real.sqrt_eq_zero_of_nonpos hb.le, sub_zero, abs_of_nonneg (Real.sqrt_nonneg a)]
      refine Real.sqrt_le_sqrt ?_
      rw [abs_of_nonneg (by linarith : 0 ≤ a - b)]
      linarith
    · push Not at ha hb
      refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
      rw [sq_abs, Real.sq_sqrt (abs_nonneg _)]
      have hsub : (Real.sqrt a - Real.sqrt b) ^ 2 =
          a + b - 2 * (Real.sqrt a * Real.sqrt b) := by
        rw [sub_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]; ring
      by_cases hab : a ≤ b
      · have hmul : Real.sqrt a * Real.sqrt b ≥ a := by
          calc a = Real.sqrt a * Real.sqrt a := (Real.mul_self_sqrt ha).symm
            _ ≤ Real.sqrt a * Real.sqrt b :=
              mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hab) (Real.sqrt_nonneg _)
        rw [hsub, abs_of_nonpos (sub_nonpos.mpr hab)]; linarith
      · have hba : b ≤ a := le_of_not_ge hab
        have hmul : Real.sqrt a * Real.sqrt b ≥ b := by
          calc b = Real.sqrt b * Real.sqrt b := (Real.mul_self_sqrt hb).symm
            _ ≤ Real.sqrt a * Real.sqrt b :=
              mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hba) (Real.sqrt_nonneg _)
        rw [hsub, abs_of_nonneg (sub_nonneg.mpr hba)]; linarith

/-- Continuous map `u ↦ √|u|` on `[-1, 1]`. -/
def sqrtAbsMap : C(Set.Icc (-1 : ℝ) 1, ℝ) :=
  ⟨fun u ↦ Real.sqrt |u.1|, Real.continuous_sqrt.comp (continuous_abs.comp continuous_subtype_val)⟩

/-- Pointwise evaluation of `sqrtAbsMap`. -/
@[simp, grind =] theorem sqrtAbsMap_apply (u : Set.Icc (-1 : ℝ) 1) :
    sqrtAbsMap u = Real.sqrt |u.1| := by
  unfold sqrtAbsMap; rfl

private lemma fourier_two_pi_arg (j : ℤ) (u : ℝ) :
    2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) * (u : ℂ) / ((2 * Real.pi : ℝ) : ℂ) =
      (((j : ℝ) * u : ℝ) : ℂ) * Complex.I := by
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by
    exact_mod_cast (by positivity : (0 : ℝ) < 2 * Real.pi).ne'
  rw [Complex.ofReal_mul, Complex.ofReal_ofNat]; field_simp [hpi]; push_cast; ring

private lemma bestPolyErrorIcc_neg_one_one_sqrtAbs_upper (k : ℕ) (hk : 1 ≤ k) :
    MvPolynomial.bestPolyErrorIcc (-1) 1 k sqrtAbsMap ≤
      (1 + 1 / Real.sqrt 2) * Real.sqrt (4 * Real.pi) / Real.sqrt k := by
  have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  have hper : Function.Periodic (fun θ : ℝ ↦ ((Real.sqrt |Real.cos θ| : ℝ) : ℂ))
      (2 * Real.pi) := fun θ ↦ by simp [Real.cos_add_two_pi]
  let g : C(AddCircle (2 * Real.pi), ℂ) :=
    AddCircle.liftPeriodic _ hper
      (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp Real.continuous_cos.abs))
  have hholder : ∀ u v : AddCircle (2 * Real.pi),
      ‖g u - g v‖ ≤ 1 * dist u v ^ (1 / 2 : ℝ) := by
    intro u v
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective _ u
    obtain ⟨b, rfl⟩ := QuotientAddGroup.mk'_surjective _ v
    change ‖g (a : AddCircle (2 * Real.pi)) - g (b : AddCircle (2 * Real.pi))‖ ≤
      1 * dist (a : AddCircle (2 * Real.pi)) (b : AddCircle (2 * Real.pi)) ^ (1 / 2 : ℝ)
    rw [one_mul, AddCircle.liftPeriodic_coe, AddCircle.liftPeriodic_coe,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, dist_eq_norm,
      ← AddCircle.coe_sub, AddCircle.norm_eq, ← Real.sqrt_eq_rpow]
    set n : ℤ := round ((2 * Real.pi)⁻¹ * (a - b))
    have hcos_eq : Real.cos a = Real.cos (a - n * (2 * Real.pi)) := by
      simpa [mul_comm] using (Real.cos_sub_int_mul_two_pi a n).symm
    calc |(Real.sqrt |Real.cos a| - Real.sqrt |Real.cos b|)|
        = |(Real.sqrt |Real.cos (a - n * (2 * Real.pi))| - Real.sqrt |Real.cos b|)| := by
            rw [hcos_eq]
      _ ≤ Real.sqrt |(|Real.cos (a - n * (2 * Real.pi))| - |Real.cos b|)| :=
            abs_sqrt_sub_sqrt_le _ _
      _ ≤ Real.sqrt |Real.cos (a - n * (2 * Real.pi)) - Real.cos b| :=
            Real.sqrt_le_sqrt (abs_abs_sub_abs_le_abs_sub _ _)
      _ ≤ Real.sqrt |(a - n * (2 * Real.pi)) - b| := by
            refine Real.sqrt_le_sqrt ?_
            have hl := Real.lipschitzWith_cos.dist_le_mul (a - n * (2 * Real.pi)) b
            simpa [Real.dist_eq, sub_sub, add_comm] using hl
      _ = Real.sqrt |a - b - n * (2 * Real.pi)| := by ring_nf
  have htrig := AddCircle.bestTrigError_le_supModulus (T := 2 * Real.pi) k g
  have hmod : AddCircle.supModulus g (2 * (2 * Real.pi) / ((k : ℝ) + 1)) ≤
      Real.sqrt (2 * (2 * Real.pi) / ((k : ℝ) + 1)) := by
    have hle := AddCircle.supModulus_le_of_norm_sub_le_mul_dist_rpow (α := 1 / 2) (C := 1)
      (by norm_num) zero_le_one hholder (δ := 2 * (2 * Real.pi) / ((k : ℝ) + 1)) (by positivity)
    rwa [one_mul, ← Real.sqrt_eq_rpow] at hle
  obtain ⟨Q, hQ_mem, hQ_dist⟩ := AddCircle.exists_mem_trigPolySubspace_norm_sub_eq k g
  let c : Finset.Icc (-(k : ℤ)) k → ℂ :=
    (AddCircle.trigPolyBasis (T := 2 * Real.pi) k).repr ⟨Q, hQ_mem⟩
  have hQ_eq : Q = ∑ j : Finset.Icc (-(k : ℤ)) k, c j • fourier (T := 2 * Real.pi) j.1 := by
    simpa [c] using (congrArg Subtype.val
      ((AddCircle.trigPolyBasis (T := 2 * Real.pi) k).sum_repr ⟨Q, hQ_mem⟩)).symm
  let p : Polynomial ℝ := ∑ j : Finset.Icc (-(k : ℤ)) k,
    Polynomial.C (c j).re * Polynomial.Chebyshev.T ℝ (Int.natAbs j.1)
  have hp_deg : p.natDegree ≤ k :=
    (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun j _ ↦
      Polynomial.natDegree_mul_le.trans (by
        rw [Polynomial.natDegree_C, zero_add]
        exact (Polynomial.Chebyshev.natDegree_T ℝ (Int.natAbs j.1)).trans_le
          (by have := Finset.mem_Icc.mp j.2; omega)))
  have hp_cos (θ : ℝ) : p.eval (Real.cos θ) =
      ((Q (θ : AddCircle (2 * Real.pi)) + Q ((-θ : ℝ) : AddCircle (2 * Real.pi))).re) / 2 := by
    rw [hQ_eq]
    simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.Chebyshev.T_real_cos, ContinuousMap.coe_sum, Finset.sum_apply,
      ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, ← Finset.sum_add_distrib, Complex.re_sum,
      Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hexp_cos (z : ℂ) : Complex.exp (z * Complex.I) + Complex.exp (-(z * Complex.I)) =
        2 * Complex.cos z := by rw [Complex.cos, neg_mul]; ring
    rw [fourier_coe_apply, fourier_coe_apply, fourier_two_pi_arg, fourier_two_pi_arg,
      show (((j.1 : ℝ) * -θ : ℝ) : ℂ) * Complex.I = -((((j.1 : ℝ) * θ : ℝ) : ℂ) * Complex.I) by
        push_cast; ring,
      ← mul_add, hexp_cos, ← Complex.ofReal_cos, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    have hcos_abs : Real.cos (((Int.natAbs j.1 : ℤ) : ℝ) * θ) = Real.cos ((j.1 : ℝ) * θ) := by
      rcases Int.natAbs_eq j.1 with h | h
      · conv_rhs => rw [h]
      · have hcast : (j.1 : ℝ) = -(((Int.natAbs j.1 : ℤ) : ℝ)) := by exact_mod_cast h
        rw [hcast, neg_mul, Real.cos_neg]
    rw [hcos_abs]; ring
  have hle : MvPolynomial.bestPolyErrorIcc (-1) 1 k sqrtAbsMap ≤ AddCircle.bestTrigError k g := by
    refine (MvPolynomial.bestPolyErrorIcc_le_of_mem sqrtAbsMap
      (MvPolynomial.mem_polySubmoduleIcc_iff.mpr ⟨p, hp_deg, rfl⟩)).trans ?_
    rw [← hQ_dist, ContinuousMap.norm_le _ (norm_nonneg _)]
    intro u; set θ : ℝ := Real.arccos u.1
    rw [ContinuousMap.sub_apply, sqrtAbsMap_apply, MvPolynomial.evalOnIcc_apply, Real.norm_eq_abs,
      ← Real.cos_arccos u.2.1 u.2.2, hp_cos θ]
    have hpt (t : ℝ) : |(g (t : AddCircle (2 * Real.pi)) - Q (t : AddCircle (2 * Real.pi))).re| ≤
        ‖g - Q‖ := (Complex.abs_re_le_norm _).trans ((g - Q).norm_coe_le_norm _)
    have hre1 : (g (θ : AddCircle (2 * Real.pi))).re = Real.sqrt |Real.cos θ| := by
      dsimp only [g]; rw [AddCircle.liftPeriodic_coe]; simp
    have hre2 : (g ((-θ : ℝ) : AddCircle (2 * Real.pi))).re = Real.sqrt |Real.cos θ| := by
      dsimp only [g]; rw [AddCircle.liftPeriodic_coe]; simp [Real.cos_neg]
    rw [show Real.sqrt |Real.cos θ| -
          (Q (θ : AddCircle (2 * Real.pi)) + Q ((-θ : ℝ) : AddCircle (2 * Real.pi))).re / 2 =
          ((g (θ : AddCircle (2 * Real.pi)) - Q (θ : AddCircle (2 * Real.pi))).re +
            (g ((-θ : ℝ) : AddCircle (2 * Real.pi)) -
              Q ((-θ : ℝ) : AddCircle (2 * Real.pi))).re) / 2 by
        simp only [Complex.sub_re, Complex.add_re, hre1, hre2]; ring,
      abs_div, show |(2 : ℝ)| = 2 by norm_num]
    linarith [abs_add_le
      (g (θ : AddCircle (2 * Real.pi)) - Q (θ : AddCircle (2 * Real.pi))).re
      (g ((-θ : ℝ) : AddCircle (2 * Real.pi)) - Q ((-θ : ℝ) : AddCircle (2 * Real.pi))).re,
      hpt θ, hpt (-θ)]
  refine hle.trans (htrig.trans ((mul_le_mul_of_nonneg_left hmod (by positivity)).trans ?_))
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hsqrt_le : Real.sqrt (2 * (2 * Real.pi) / ((k : ℝ) + 1)) ≤
      Real.sqrt (4 * Real.pi) / Real.sqrt (k : ℝ) := by
    rw [← Real.sqrt_div (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    rw [show 2 * (2 * Real.pi) / ((k : ℝ) + 1) = 4 * Real.pi / ((k : ℝ) + 1) by ring]
    exact div_le_div_of_nonneg_left (by positivity) hk_pos (by linarith)
  refine (mul_le_mul_of_nonneg_left hsqrt_le (by positivity)).trans_eq ?_
  ring

private lemma hasDerivAt_sin_mul_div' (a : ℝ) (ha : a ≠ 0) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sin (a * t) / a) (Real.cos (a * x)) x := by
  have hd : HasDerivAt (fun t : ℝ ↦ Real.sin (a * t)) (Real.cos (a * x) * (a * 1)) x :=
    (Real.hasDerivAt_sin (a * x)).comp x ((hasDerivAt_id x).const_mul a)
  convert hd.div_const a using 1; field_simp [ha]

private lemma integral_cos_int_mul_two_pi {a : ℤ} (ha : a ≠ 0) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos ((a : ℝ) * θ) = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ hasDerivAt_sin_mul_div' (a : ℝ) (Int.cast_ne_zero.mpr ha) x)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    show (a : ℝ) * (2 * Real.pi) = ((2 * a : ℤ) : ℝ) * Real.pi by push_cast; ring,
    Real.sin_int_mul_pi]; simp

private lemma integral_cos_pow_mul_cos_eq_zero {r N : ℕ} (hrN : r < N) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.cos θ) ^ r * Real.cos ((N : ℝ) * θ) = 0 := by
  induction r generalizing N with
  | zero => simpa using integral_cos_int_mul_two_pi (a := (N : ℤ)) (by omega)
  | succ r ih =>
    have hsplit : (fun θ : ℝ ↦ (Real.cos θ) ^ (r + 1) * Real.cos ((N : ℝ) * θ)) =
        fun θ ↦ (1 / 2 : ℝ) * ((Real.cos θ) ^ r * Real.cos (((N + 1 : ℕ) : ℝ) * θ)) +
          (1 / 2 : ℝ) * ((Real.cos θ) ^ r * Real.cos (((N - 1 : ℕ) : ℝ) * θ)) := by
      ext θ; have h1N : 1 ≤ N := by omega
      have hprod : Real.cos θ * Real.cos ((N : ℝ) * θ) =
          (Real.cos (((N + 1 : ℕ) : ℝ) * θ) + Real.cos (((N - 1 : ℕ) : ℝ) * θ)) / 2 := by
        rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub h1N, Nat.cast_one]
        have hadd := Real.cos_add ((N : ℝ) * θ) θ; have hsub := Real.cos_sub ((N : ℝ) * θ) θ
        rw [show (N : ℝ) * θ + θ = ((N : ℝ) + 1) * θ by ring] at hadd
        rw [show (N : ℝ) * θ - θ = ((N : ℝ) - 1) * θ by ring] at hsub; linarith
      rw [pow_succ, mul_assoc, hprod]; ring
    rw [hsplit, intervalIntegral.integral_add
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      ih (by omega), ih (by omega)]; ring

private lemma integral_eval_cos_mul_cos_eq_zero {p : Polynomial ℝ} {N : ℕ}
    (hp : p.natDegree < N) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), p.eval (Real.cos θ) * Real.cos ((N : ℝ) * θ) = 0 := by
  rw [show (fun θ : ℝ ↦ p.eval (Real.cos θ) * Real.cos ((N : ℝ) * θ)) =
      fun θ ↦ ∑ r ∈ Finset.range (p.natDegree + 1),
        p.coeff r * ((Real.cos θ) ^ r * Real.cos ((N : ℝ) * θ)) by
      ext θ; rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    intervalIntegral.integral_finsetSum fun _ _ ↦ Continuous.intervalIntegrable (by fun_prop) _ _]
  refine Finset.sum_eq_zero fun r hr ↦ ?_
  have hlt : r < N := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) hp
  rw [intervalIntegral.integral_const_mul, integral_cos_pow_mul_cos_eq_zero hlt, mul_zero]

private lemma fejer_two_pi_re_eq (m : ℕ) (u : ℝ) :
    (AddCircle.circleFejerKernel (T := 2 * Real.pi) m (u : AddCircle (2 * Real.pi))).re =
      ∑ j ∈ Finset.Ioo (-(m : ℤ)) m, (1 - |(j : ℝ)| / m) * Real.cos ((j : ℝ) * u) := by
  simp only [AddCircle.circleFejerKernel_def, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [fourier_coe_apply, fourier_two_pi_arg, Complex.exp_mul_I, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.add_re,
    ← Complex.ofReal_cos, Complex.ofReal_re, ← Complex.ofReal_sin, Complex.mul_re,
    Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, zero_mul,
    sub_self, add_zero]

private lemma fejer_shift_expand (M m : ℕ) (θ : ℝ) :
    Real.cos (2 * (M : ℝ) * θ) *
        (AddCircle.circleFejerKernel (T := 2 * Real.pi) m
          ((2 * θ + Real.pi : ℝ) : AddCircle (2 * Real.pi))).re =
      ∑ j ∈ Finset.Ioo (-(m : ℤ)) m,
        (1 - |(j : ℝ)| / m) * (-1 : ℝ) ^ j * Real.cos (2 * ((M : ℤ) + j : ℝ) * θ) := by
  rw [fejer_two_pi_re_eq, Finset.mul_sum]
  have hterm : ∀ j ∈ Finset.Ioo (-(m : ℤ)) m,
      Real.cos (2 * (M : ℝ) * θ) *
        ((1 - |(j : ℝ)| / m) * Real.cos ((j : ℝ) * (2 * θ + Real.pi))) =
      (1 / 2 : ℝ) * ((1 - |(j : ℝ)| / m) * (-1 : ℝ) ^ j *
        Real.cos (2 * ((M : ℤ) + j : ℝ) * θ)) +
      (1 / 2 : ℝ) * ((1 - |(j : ℝ)| / m) * (-1 : ℝ) ^ j *
        Real.cos (2 * ((M : ℤ) - j : ℝ) * θ)) := fun j _ ↦ by
    have hshift : Real.cos ((j : ℝ) * (2 * θ + Real.pi)) =
        (-1 : ℝ) ^ j * Real.cos (2 * (j : ℝ) * θ) := by
      rw [show (j : ℝ) * (2 * θ + Real.pi) = 2 * (j : ℝ) * θ + (j : ℝ) * Real.pi by ring,
        Real.cos_add_int_mul_pi, mul_comm]
    have hprod : Real.cos (2 * (M : ℝ) * θ) * Real.cos (2 * (j : ℝ) * θ) =
        (Real.cos (2 * ((M : ℤ) + j : ℝ) * θ) + Real.cos (2 * ((M : ℤ) - j : ℝ) * θ)) / 2 := by
      have hadd := Real.cos_add (2 * (M : ℝ) * θ) (2 * (j : ℝ) * θ)
      have hsub := Real.cos_sub (2 * (M : ℝ) * θ) (2 * (j : ℝ) * θ)
      rw [show 2 * (M : ℝ) * θ + 2 * (j : ℝ) * θ = 2 * ((M : ℤ) + j : ℝ) * θ by push_cast; ring]
        at hadd
      rw [show 2 * (M : ℝ) * θ - 2 * (j : ℝ) * θ = 2 * ((M : ℤ) - j : ℝ) * θ by push_cast; ring]
        at hsub; linarith
    rw [hshift]; linear_combination (1 - |(j : ℝ)| / m) * (-1 : ℝ) ^ j * hprod
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  have hsym : ∑ j ∈ Finset.Ioo (-(m : ℤ)) m, (1 / 2 : ℝ) * ((1 - |(j : ℝ)| / m) * (-1 : ℝ) ^ j *
        Real.cos (2 * ((M : ℤ) - j : ℝ) * θ)) =
      ∑ j ∈ Finset.Ioo (-(m : ℤ)) m, (1 / 2 : ℝ) * ((1 - |(j : ℝ)| / m) * (-1 : ℝ) ^ j *
        Real.cos (2 * ((M : ℤ) + j : ℝ) * θ)) := by
    refine Finset.sum_nbij (fun j ↦ -j) (fun j hj ↦ by simp only [Finset.mem_Ioo] at hj ⊢; omega)
      (fun _ _ _ _ h ↦ neg_inj.mp h) (fun j hj ↦ by
        rw [Finset.mem_coe, Finset.mem_Ioo] at hj
        exact ⟨-j, Finset.mem_coe.mpr (Finset.mem_Ioo.mpr (by omega)), neg_neg j⟩) fun j _ ↦ by
      simp only [Int.cast_neg, abs_neg, zpow_neg, ← inv_zpow, inv_neg, inv_one, ← sub_eq_add_neg]
  rw [hsym, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma bestPolyErrorIcc_neg_one_one_sqrtAbs_lower (k : ℕ) (hk : 1 ≤ k) :
    (1 : ℝ) / (3200 * Real.pi * Real.sqrt (k : ℝ)) ≤
      MvPolynomial.bestPolyErrorIcc (-1) 1 k sqrtAbsMap := by
  have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  rw [MvPolynomial.bestPolyErrorIcc_def]
  refine (Metric.le_infDist ⟨0, (MvPolynomial.polySubmoduleIcc (-1) 1 k).zero_mem⟩).mpr
      fun Q hQ ↦ ?_
  rw [dist_eq_norm]; obtain ⟨p, hp_deg, rfl⟩ := MvPolynomial.mem_polySubmoduleIcc_iff.mp hQ
  set M : ℕ := k + 1; set m : ℕ := k / 2 + 1
  have hm : 1 ≤ m := Nat.le_add_left 1 (k / 2)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  let F : ℝ → ℝ := fun u ↦
    (AddCircle.circleFejerKernel (T := 2 * Real.pi) m (u : AddCircle (2 * Real.pi))).re
  have hF_nn (u : ℝ) : 0 ≤ F u := AddCircle.circleFejerKernel_re_nonneg m _
  let ψ : ℝ → ℝ := fun θ ↦ Real.cos (2 * (M : ℝ) * θ) * F (2 * θ + Real.pi)
  have hfreq : ∀ j ∈ Finset.Ioo (-(m : ℤ)) m,
      ∃ n : ℕ, 1 ≤ n ∧ k < 2 * n ∧ n ≤ 2 * k ∧ ((M : ℤ) + j = (n : ℤ)) ∧
        (-1 : ℝ) ^ j * (-1 : ℝ) ^ (n - 1) = (-1 : ℝ) ^ (M - 1) := fun j hj ↦ by
    rw [Finset.mem_Ioo] at hj
    refine ⟨((M : ℤ) + j).toNat, by omega, by omega, by omega,
      (Int.toNat_of_nonneg (by omega : 0 ≤ (M : ℤ) + j)).symm, ?_⟩
    have hparity : (j + (((M : ℤ) + j).toNat - 1 : ℕ) : ℤ) = (M - 1 : ℕ) + 2 * j := by omega
    rw [← zpow_natCast (-1 : ℝ) (((M : ℤ) + j).toNat - 1),
      ← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), hparity,
      zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_natCast, zpow_mul]; norm_num
  have horth : ∫ θ in (0 : ℝ)..(2 * Real.pi), p.eval (Real.cos θ) * ψ θ = 0 := by
    rw [show (fun θ : ℝ ↦ p.eval (Real.cos θ) * ψ θ) = fun θ ↦ ∑ j ∈ Finset.Ioo (-(m : ℤ)) m,
        ((1 - |(j : ℝ)| / m) * (-1 : ℝ) ^ j) *
          (p.eval (Real.cos θ) * Real.cos (2 * ((M : ℤ) + j : ℝ) * θ)) by
        ext θ; rw [show ψ θ = _ from fejer_shift_expand M m θ, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      intervalIntegral.integral_finsetSum fun _ _ ↦ Continuous.intervalIntegrable (by fun_prop) _ _]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    obtain ⟨n, _, hk2n, _, hMn, _⟩ := hfreq j hj
    have hMnR : ((M : ℤ) + j : ℝ) = (n : ℝ) := by exact_mod_cast hMn
    rw [intervalIntegral.integral_const_mul,
      show (fun θ : ℝ ↦ p.eval (Real.cos θ) * Real.cos (2 * ((M : ℤ) + j : ℝ) * θ)) =
          fun θ ↦ p.eval (Real.cos θ) * Real.cos (((2 * n : ℕ) : ℝ) * θ) by
        ext θ; rw [hMnR]; push_cast; ring_nf,
      integral_eval_cos_mul_cos_eq_zero (lt_of_le_of_lt hp_deg hk2n), mul_zero]
  have hF_int : ∫ θ in (0 : ℝ)..(2 * Real.pi), F (2 * θ + Real.pi) = 2 * Real.pi := by
    rw [show (fun θ : ℝ ↦ F (2 * θ + Real.pi)) = fun θ ↦ ∑ j ∈ Finset.Ioo (-(m : ℤ)) m,
        (1 - |(j : ℝ)| / m) * ((-1 : ℝ) ^ j * Real.cos (((2 * j : ℤ) : ℝ) * θ)) by
        ext θ; rw [show F _ = _ from fejer_two_pi_re_eq m _]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [show (j : ℝ) * (2 * θ + Real.pi) = 2 * (j : ℝ) * θ + (j : ℝ) * Real.pi by ring,
          Real.cos_add_int_mul_pi, mul_comm]; push_cast; ring_nf,
      intervalIntegral.integral_finsetSum fun _ _ ↦ Continuous.intervalIntegrable (by fun_prop) _ _]
    rw [Finset.sum_eq_single (0 : ℤ)]
    · simp
    · intro j _ hj0
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_cos_int_mul_two_pi (by omega : (2 * j : ℤ) ≠ 0), mul_zero, mul_zero]
    · intro h0; exact absurd (Finset.mem_Ioo.mpr ⟨by omega, by omega⟩) h0
  have hupper : |∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sqrt |Real.cos θ| * ψ θ| ≤
      2 * Real.pi * ‖sqrtAbsMap - MvPolynomial.evalOnIcc (-1) 1 p‖ := by
    have hsub : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sqrt |Real.cos θ| * ψ θ =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.sqrt |Real.cos θ| - p.eval (Real.cos θ)) * ψ θ := by
      rw [show (fun θ : ℝ ↦ (Real.sqrt |Real.cos θ| - p.eval (Real.cos θ)) * ψ θ) =
          fun θ ↦ Real.sqrt |Real.cos θ| * ψ θ - p.eval (Real.cos θ) * ψ θ by ext; ring,
        intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _), horth, sub_zero]
    rw [hsub]
    calc |∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.sqrt |Real.cos θ| - p.eval (Real.cos θ)) * ψ θ|
        ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi),
            |(Real.sqrt |Real.cos θ| - p.eval (Real.cos θ)) * ψ θ| :=
          intervalIntegral.abs_integral_le_integral_abs (by positivity)
      _ ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi),
            ‖sqrtAbsMap - MvPolynomial.evalOnIcc (-1) 1 p‖ * F (2 * θ + Real.pi) := by
          refine intervalIntegral.integral_mono_on (by positivity)
            (Continuous.intervalIntegrable (by fun_prop) _ _)
            (Continuous.intervalIntegrable (by fun_prop) _ _) fun θ _ ↦ ?_
          rw [abs_mul]
          have h1 : |Real.sqrt |Real.cos θ| - p.eval (Real.cos θ)| ≤
              ‖sqrtAbsMap - MvPolynomial.evalOnIcc (-1) 1 p‖ := by
            simpa [ContinuousMap.sub_apply, sqrtAbsMap_apply, MvPolynomial.evalOnIcc_apply,
              Real.norm_eq_abs] using
              (sqrtAbsMap - MvPolynomial.evalOnIcc (-1) 1 p).norm_coe_le_norm
                ⟨Real.cos θ, Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
          have h2 : |ψ θ| ≤ F (2 * θ + Real.pi) := by
            rw [show ψ θ = Real.cos (2 * (M : ℝ) * θ) * F (2 * θ + Real.pi) from rfl,
              abs_mul, abs_of_nonneg (hF_nn _)]
            exact mul_le_of_le_one_left (hF_nn _) (Real.abs_cos_le_one _)
          exact mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)
      _ = 2 * Real.pi * ‖sqrtAbsMap - MvPolynomial.evalOnIcc (-1) 1 p‖ := by
          rw [intervalIntegral.integral_const_mul, hF_int]; ring
  have hw_nn (j : ℤ) (hj : j ∈ Finset.Ioo (-(m : ℤ)) m) : 0 ≤ 1 - |(j : ℝ)| / m := by
    rw [Finset.mem_Ioo] at hj
    exact sub_nonneg.mpr ((div_le_one hm_pos).mpr
      (abs_le.mpr ⟨by exact_mod_cast hj.1.le, by exact_mod_cast hj.2.le⟩))
  have hlower : (1 : ℝ) / (1600 * Real.sqrt (k : ℝ)) ≤
      |∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sqrt |Real.cos θ| * ψ θ| := by
    have heval : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sqrt |Real.cos θ| * ψ θ =
        (-1 : ℝ) ^ (M - 1) * ∑ j ∈ Finset.Ioo (-(m : ℤ)) m,
          (1 - |(j : ℝ)| / m) *
            ((∫ u in (0 : ℝ)..(Real.pi / 2), cuspIntegrand ((M : ℤ) + j).toNat u) /
              (((M : ℤ) + j : ℝ))) := by
      rw [show (fun θ : ℝ ↦ Real.sqrt |Real.cos θ| * ψ θ) =
          fun θ ↦ ∑ j ∈ Finset.Ioo (-(m : ℤ)) m,
            ((1 - |(j : ℝ)| / m) * (-1 : ℝ) ^ j) *
              (Real.sqrt |Real.cos θ| * Real.cos (2 * ((M : ℤ) + j : ℝ) * θ)) by
          ext θ; rw [show ψ θ = _ from fejer_shift_expand M m θ, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring,
        intervalIntegral.integral_finsetSum fun _ _ ↦
          Continuous.intervalIntegrable (by fun_prop) _ _, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      obtain ⟨n, hn1, _, _, hMn, hsign⟩ := hfreq j hj
      have hn_eq : ((M : ℤ) + j).toNat = n := by omega
      have hMnR : ((M : ℤ) + j : ℝ) = (n : ℝ) := by exact_mod_cast hMn
      rw [intervalIntegral.integral_const_mul, hMnR,
        integral_sqrt_abs_cos_mul_cos_two_mul_eq hn1, hn_eq]
      linear_combination (1 - |(j : ℝ)| / m) *
        ((∫ u in (0 : ℝ)..(Real.pi / 2), cuspIntegrand n u) / (n : ℝ)) * hsign
    rw [heval, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (Finset.sum_nonneg fun j hj ↦ by
        obtain ⟨n, hn1, _, _, hMn, _⟩ := hfreq j hj
        have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
        have hJ_pos : 0 ≤ ∫ u in (0 : ℝ)..(Real.pi / 2), cuspIntegrand n u :=
          le_trans (by positivity) (cusp_integral_lower_bound hn1)
        have hn_eq : ((M : ℤ) + j).toNat = n := by omega
        have hMnR : ((M : ℤ) + j : ℝ) = (n : ℝ) := by exact_mod_cast hMn
        rw [hn_eq, hMnR]
        exact mul_nonneg (hw_nn j hj) (div_nonneg hJ_pos hn_pos.le))]
    have hweights : ∑ j ∈ Finset.Ioo (-(m : ℤ)) m, (1 - |(j : ℝ)| / m) = m := by
      have h0 := congrArg Complex.re
        (AddCircle.circleFejerKernel_zero_right (T := 2 * Real.pi) m)
      rw [AddCircle.circleFejerKernel_def] at h0
      simpa only [fourier_eval_zero, mul_one, ← Complex.ofReal_sum, Complex.ofReal_re,
        Complex.natCast_re] using h0
    have hm_ge : (k : ℝ) / 2 ≤ m := by
      have : (k : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast (show k ≤ 2 * m by omega)
      linarith
    have hterm_lb : ∀ j ∈ Finset.Ioo (-(m : ℤ)) m,
        (1 : ℝ) / (800 * Real.sqrt (k : ℝ) * (k : ℝ)) ≤
          (∫ u in (0 : ℝ)..(Real.pi / 2), cuspIntegrand ((M : ℤ) + j).toNat u) /
            (((M : ℤ) + j : ℝ)) := by
      intro j hj
      obtain ⟨n, hn1, _, hn2k, hMn, _⟩ := hfreq j hj
      have hJ := cusp_integral_lower_bound hn1
      have hn_le_2k : (n : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast hn2k
      have hsqrt_le : Real.sqrt (n : ℝ) ≤ Real.sqrt (2 * (k : ℝ)) := Real.sqrt_le_sqrt hn_le_2k
      have hsqrt_prod : Real.sqrt (n : ℝ) * (n : ℝ) ≤ 4 * Real.sqrt (k : ℝ) * (k : ℝ) := by
        calc Real.sqrt (n : ℝ) * (n : ℝ)
            ≤ Real.sqrt (2 * (k : ℝ)) * (2 * (k : ℝ)) :=
              mul_le_mul hsqrt_le hn_le_2k (by positivity) (by positivity)
          _ = (2 * Real.sqrt 2) * (Real.sqrt (k : ℝ) * (k : ℝ)) := by
              rw [Real.sqrt_mul (by norm_num)]; ring
          _ ≤ 4 * (Real.sqrt (k : ℝ) * (k : ℝ)) := by
              gcongr
              have : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
              linarith
          _ = 4 * Real.sqrt (k : ℝ) * (k : ℝ) := by ring
      have hn_eq : ((M : ℤ) + j).toNat = n := by omega
      have hMnR : ((M : ℤ) + j : ℝ) = (n : ℝ) := by exact_mod_cast hMn
      rw [hn_eq, hMnR]
      have h_div := div_le_div_of_nonneg_right hJ (by positivity : (0 : ℝ) ≤ n)
      refine le_trans ?_ h_div
      rw [div_div, one_div_le_one_div (by positivity) (by positivity)]
      nlinarith
    calc (1 : ℝ) / (1600 * Real.sqrt (k : ℝ))
        = ((k : ℝ) / 2) * (1 / (800 * Real.sqrt (k : ℝ) * (k : ℝ))) := by
          field_simp [hk_pos.ne']; ring
      _ ≤ (m : ℝ) * (1 / (800 * Real.sqrt (k : ℝ) * (k : ℝ))) :=
          mul_le_mul_of_nonneg_right hm_ge (by positivity)
      _ = ∑ j ∈ Finset.Ioo (-(m : ℤ)) m,
            (1 - |(j : ℝ)| / m) * (1 / (800 * Real.sqrt (k : ℝ) * (k : ℝ))) := by
          rw [← Finset.sum_mul, hweights]
      _ ≤ ∑ j ∈ Finset.Ioo (-(m : ℤ)) m,
            (1 - |(j : ℝ)| / m) *
              ((∫ u in (0 : ℝ)..(Real.pi / 2), cuspIntegrand ((M : ℤ) + j).toNat u) /
                (((M : ℤ) + j : ℝ))) :=
          Finset.sum_le_sum fun j hj ↦
            mul_le_mul_of_nonneg_left (hterm_lb j hj) (hw_nn j hj)
  have hpi : 0 < 2 * Real.pi := by positivity
  calc (1 : ℝ) / (3200 * Real.pi * Real.sqrt (k : ℝ))
      = (1 / (1600 * Real.sqrt (k : ℝ))) / (2 * Real.pi) := by
        field_simp [hk_pos.ne', hpi.ne']; ring
    _ ≤ ‖sqrtAbsMap - MvPolynomial.evalOnIcc (-1) 1 p‖ :=
        (div_le_iff₀' hpi).mpr (hlower.trans hupper)

/-- **Exact `Θ(1 / √m)` approximation rate for `√|u|` on `[-1, 1]`**:
there exist constants `c₁, c₂ > 0` such that
`c₁ / √k ≤ bestPolyErrorIcc (-1) 1 k sqrtAbsMap ≤ c₂ / √k` for all `k ≥ 1`. -/
theorem bestPolyErrorIcc_neg_one_one_sqrtAbs_bounds :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ k : ℕ, 1 ≤ k →
      c₁ / Real.sqrt (k : ℝ) ≤ MvPolynomial.bestPolyErrorIcc (-1) 1 k sqrtAbsMap ∧
        MvPolynomial.bestPolyErrorIcc (-1) 1 k sqrtAbsMap ≤ c₂ / Real.sqrt (k : ℝ) :=
  ⟨1 / (3200 * Real.pi), by positivity, (1 + 1 / Real.sqrt 2) * Real.sqrt (4 * Real.pi),
    by positivity, fun k hk ↦ ⟨by
      have hlb := bestPolyErrorIcc_neg_one_one_sqrtAbs_lower k hk
      rwa [show (1 : ℝ) / (3200 * Real.pi * Real.sqrt (k : ℝ)) =
          (1 / (3200 * Real.pi)) / Real.sqrt (k : ℝ) by ring] at hlb,
      bestPolyErrorIcc_neg_one_one_sqrtAbs_upper k hk⟩⟩

end Papers.arxiv_2605_05967

end
