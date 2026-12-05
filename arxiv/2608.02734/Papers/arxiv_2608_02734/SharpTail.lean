module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Pocrnic, Danial Motlagh, "Improved
   constant factors for qubitized Hamiltonian simulation", arXiv:2608.02734,
   https://arxiv.org/abs/2608.02734. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Papers.arxiv_2608_02734.TruncationBounds

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Sharp Degree-$d$ Abel-Summation Remainder and Bounded Parity Polynomials

This module proves that the degree-$d$ Jacobi--Anger polynomial approximation to $e^{-i \tau x}$
satisfies the strict `< ε / 2` uniform remainder bound on $[-1, 1]$ at both
$d = d_{\mathrm{Kapteyn}}(\tau, \epsilon)$ and $d = d_{\mathrm{Watson}}(\tau, \epsilon)$,
using Abel summation against a sharp Dirichlet partial-sum estimate, and packages the rescaled
real even/odd polynomial pair $(Q_{\mathrm{even}}, Q_{\mathrm{odd}})$ of degree $\le d$ with
$Q_{\mathrm{even}}(x)^2 + Q_{\mathrm{odd}}(x)^2 \le 1$ and
$|e^{-i \tau x} - (Q_{\mathrm{even}}(x) + i Q_{\mathrm{odd}}(x))| < \epsilon$ on $[-1, 1]$.

## Main results

* `jacobiAngerNegApprox_err_lt_half_kapteyn`: `< ε / 2` uniform error at `kapteynDegree τ ε`.
* `jacobiAngerNegApprox_err_lt_half_watson`: `< ε / 2` uniform error at `watsonDegree τ ε`
  (under `1 < thetaLoArg τ ε`).
* `exists_bounded_parity_poly_approx_of_err_lt_half`, `exists_bounded_parity_poly_kapteyn`,
  `exists_bounded_parity_poly_watson`: real even/odd polynomials of degree $\le d$ bounded in
  complex modulus by $1$ on $[-1, 1]$ and approximating $e^{-i \tau x}$ within `< ε`.
-/

public section

open Filter Set
open scoped Real Topology

namespace Papers.arxiv_2608_02734

/-! ### Degree-$d$ Jacobi--Anger Polynomial for $e^{-i \tau x}$ -/

/-- Degree-$d$ Jacobi--Anger polynomial approximation to $e^{-i \tau x}$:
$P_d(x) := J_0(\tau) + 2 \sum_{k=1}^{d} (-i)^k J_k(\tau) T_k(x)$. -/
noncomputable def jacobiAngerNegApprox (τ : ℝ) (d : ℕ) (x : ℝ) : ℂ :=
  Complex.besselJ 0 τ +
    2 * ∑ k ∈ Finset.Icc 1 d,
      (-Complex.I) ^ k * Complex.besselJ (k : ℂ) τ *
        (Polynomial.Chebyshev.T ℂ (k : ℤ)).eval (x : ℂ)

theorem jacobiAngerNegApprox_eq (τ : ℝ) (d : ℕ) (x : ℝ) :
    jacobiAngerNegApprox τ d x =
      Complex.besselJ 0 τ +
        2 * ∑ k ∈ Finset.Icc 1 d,
          (-Complex.I) ^ k * Complex.besselJ (k : ℂ) τ *
            (Polynomial.Chebyshev.T ℂ (k : ℤ)).eval (x : ℂ) := by
  rfl

/-! ### Sharp Dirichlet Partial-Sum Estimate and Abel Summation -/

private theorem cos_le_one_sub_sq_div_three {y : ℝ} (hy0 : 0 ≤ y) (hy2 : y ≤ 2) :
    Real.cos y ≤ 1 - y ^ 2 / 3 := by
  have h1 : ∀ t : ℝ, 0 ≤ t → 1 - t ^ 2 / 2 ≤ Real.cos t := by
    intro t ht
    have h0 : ∀ s : ℝ, 0 ≤ s → Real.sin s ≤ s := fun s hs => Real.sin_le hs
    have hm : MonotoneOn (fun s : ℝ => Real.cos s - (1 - s ^ 2 / 2)) (Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
      · exact (Real.continuous_cos.sub (continuous_const.sub
          ((continuous_id.pow 2).div_const 2))).continuousOn
      · exact (Real.differentiable_cos.sub (differentiable_const _ |>.sub
          ((differentiable_id.pow 2).div_const 2))).differentiableOn
      · intro s hs
        rw [interior_Ici] at hs
        have hd : HasDerivAt (fun u : ℝ => Real.cos u - (1 - u ^ 2 / 2)) (s - Real.sin s) s := by
          have ha : HasDerivAt (fun u : ℝ => 1 - u ^ 2 / 2) (-s) s := by
            refine ((hasDerivAt_const s (1 : ℝ)).sub
              ((hasDerivAt_pow 2 s).div_const (2 : ℝ))).congr_deriv ?_; ring
          refine ((Real.hasDerivAt_cos s).sub ha).congr_deriv ?_; ring
        rw [hd.deriv]
        linarith [h0 s hs.le]
    have h := hm (le_refl (0 : ℝ)) ht ht
    simp only [Real.cos_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div, sub_zero, sub_self] at h
    linarith
  have h2 : ∀ t : ℝ, 0 ≤ t → t - t ^ 3 / 6 ≤ Real.sin t := by
    intro t ht
    have hm : MonotoneOn (fun s : ℝ => Real.sin s - (s - s ^ 3 / 6)) (Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
      · exact (Real.continuous_sin.sub (continuous_id.sub
          ((continuous_id.pow 3).div_const 6))).continuousOn
      · exact (Real.differentiable_sin.sub (differentiable_id.sub
          ((differentiable_id.pow 3).div_const 6))).differentiableOn
      · intro s hs
        rw [interior_Ici] at hs
        have hd : HasDerivAt (fun u : ℝ => Real.sin u - (u - u ^ 3 / 6))
            (Real.cos s - (1 - s ^ 2 / 2)) s := by
          have ha : HasDerivAt (fun u : ℝ => u - u ^ 3 / 6) (1 - s ^ 2 / 2) s := by
            refine ((hasDerivAt_id s).sub
              ((hasDerivAt_pow 3 s).div_const (6 : ℝ))).congr_deriv ?_; ring
          exact (Real.hasDerivAt_sin s).sub ha
        rw [hd.deriv]
        linarith [h1 s hs.le]
    have h := hm (le_refl (0 : ℝ)) ht ht
    simp only [Real.sin_zero, zero_pow (by norm_num : 3 ≠ 0), zero_div, sub_self] at h
    linarith
  have h3 : Real.cos y ≤ 1 - y ^ 2 / 2 + y ^ 4 / 24 := by
    have hm : MonotoneOn (fun s : ℝ => 1 - s ^ 2 / 2 + s ^ 4 / 24 - Real.cos s) (Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
      · exact (((continuous_const.sub ((continuous_id.pow 2).div_const 2)).add
          ((continuous_id.pow 4).div_const 24)).sub Real.continuous_cos).continuousOn
      · exact (((differentiable_const _ |>.sub ((differentiable_id.pow 2).div_const 2)).add
          ((differentiable_id.pow 4).div_const 24)).sub Real.differentiable_cos).differentiableOn
      · intro s hs
        rw [interior_Ici] at hs
        have hd : HasDerivAt (fun u : ℝ => 1 - u ^ 2 / 2 + u ^ 4 / 24 - Real.cos u)
            (Real.sin s - (s - s ^ 3 / 6)) s := by
          have ha : HasDerivAt (fun u : ℝ => 1 - u ^ 2 / 2) (-s) s := by
            refine ((hasDerivAt_const s (1 : ℝ)).sub
              ((hasDerivAt_pow 2 s).div_const (2 : ℝ))).congr_deriv ?_; ring
          have hb : HasDerivAt (fun u : ℝ => u ^ 4 / 24) (s ^ 3 / 6) s := by
            refine ((hasDerivAt_pow 4 s).div_const (24 : ℝ)).congr_deriv ?_; ring
          refine ((ha.add hb).sub (Real.hasDerivAt_cos s)).congr_deriv ?_; ring
        rw [hd.deriv]
        linarith [h2 s hs.le]
    have h := hm (le_refl (0 : ℝ)) hy0 hy0
    simp only [zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 4 ≠ 0), zero_div,
      sub_zero, add_zero, Real.cos_zero, sub_self] at h
    linarith
  have hsq : y ^ 2 ≤ 4 := by nlinarith
  have hpoly : y ^ 4 / 24 ≤ y ^ 2 / 6 := by nlinarith [sq_nonneg y]
  linarith

private theorem norm_exp_I_sub_one (α : ℝ) :
    ‖Complex.exp ((α : ℂ) * Complex.I) - 1‖ = 2 * |Real.sin (α / 2)| := by
  have h : Complex.exp ((α : ℂ) * Complex.I) - 1 =
      Complex.exp (((α / 2 : ℝ) : ℂ) * Complex.I) *
        (((2 : ℝ) : ℂ) * (Real.sin (α / 2) : ℂ) * Complex.I) := by
    rw [Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I]
    have hcos : Real.cos α = 1 - 2 * Real.sin (α / 2) ^ 2 := by
      have := Real.cos_two_mul' (α / 2)
      have hsq := Real.sin_sq_add_cos_sq (α / 2)
      rw [show 2 * (α / 2) = α by ring] at this
      linarith
    have hsin : Real.sin α = 2 * Real.sin (α / 2) * Real.cos (α / 2) := by
      have := Real.sin_two_mul (α / 2)
      rw [show 2 * (α / 2) = α by ring] at this
      exact this
    rw [hcos, hsin]
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.mul_im,
        Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.one_re, mul_zero, zero_mul, sub_zero, add_zero, mul_one]
      ring
    · simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.mul_re,
        Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.one_im, mul_zero, zero_mul, sub_zero, add_zero, mul_one]
      ring
  rw [h, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul,
    Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    Real.norm_eq_abs, Complex.norm_I, mul_one]

private theorem norm_geom_cexp_le_inv_sin (N : ℕ) (α : ℝ) (hsin : Real.sin (α / 2) ≠ 0) :
    ‖∑ n ∈ Finset.range N, Complex.exp ((n : ℂ) * (α : ℂ) * Complex.I)‖ ≤
      (|Real.sin (α / 2)|)⁻¹ := by
  set z : ℂ := Complex.exp ((α : ℂ) * Complex.I)
  have hsum : (∑ n ∈ Finset.range N, Complex.exp ((n : ℂ) * (α : ℂ) * Complex.I)) =
      ∑ n ∈ Finset.range N, z ^ n := by
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← Complex.exp_nat_mul]
    congr 1; ring
  rw [hsum]
  have hz_ne : z - 1 ≠ 0 := by
    intro h0
    have hnorm := norm_exp_I_sub_one α
    rw [show z - 1 = Complex.exp ((α : ℂ) * Complex.I) - 1 from rfl, h0, norm_zero] at hnorm
    have habs : |Real.sin (α / 2)| = 0 := by linarith
    exact hsin (abs_eq_zero.mp habs)
  have hgeom : (∑ n ∈ Finset.range N, z ^ n) * (z - 1) = z ^ N - 1 := geom_sum_mul z N
  have hnorm_mul : ‖∑ n ∈ Finset.range N, z ^ n‖ * ‖z - 1‖ = ‖z ^ N - 1‖ := by
    rw [← norm_mul, hgeom]
  have hnum_le : ‖z ^ N - 1‖ ≤ 2 := by
    have hz1 : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I α
    calc
      ‖z ^ N - 1‖ ≤ ‖z ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 1 + 1 := by rw [norm_pow, hz1, one_pow, norm_one]
      _ = 2 := by norm_num
  have hden_eq : ‖z - 1‖ = 2 * |Real.sin (α / 2)| := norm_exp_I_sub_one α
  have hsin_pos : 0 < |Real.sin (α / 2)| := abs_pos.mpr hsin
  rw [← one_div, le_div_iff₀ hsin_pos]
  nlinarith [hnorm_mul, hnum_le, hden_eq]

private theorem norm_geom_cexp_pair_le {N : ℕ} (hN : 1 ≤ N) (φ : ℝ) :
    ‖∑ n ∈ Finset.range N, Complex.exp ((n : ℂ) * (φ : ℂ) * Complex.I)‖ +
      ‖∑ n ∈ Finset.range N, Complex.exp ((n : ℂ) * ((φ + π : ℝ) : ℂ) * Complex.I)‖ ≤
      (N : ℝ) + 1 := by
  have hsym : ∀ α : ℝ,
      |Real.sin (α / 2)| ≤ |Real.cos (α / 2)| →
        ‖∑ n ∈ Finset.range N, Complex.exp ((n : ℂ) * (α : ℂ) * Complex.I)‖ +
          ‖∑ n ∈ Finset.range N, Complex.exp ((n : ℂ) * ((α + π : ℝ) : ℂ) * Complex.I)‖ ≤
          (N : ℝ) + 1 := by
    intro α hle
    have hsin_shift : |Real.sin ((α + π) / 2)| = |Real.cos (α / 2)| := by
      rw [show (α + π) / 2 = α / 2 + π / 2 by ring, Real.sin_add_pi_div_two]
    have hcos_ge : 1 / Real.sqrt 2 ≤ |Real.cos (α / 2)| := by
      have hsq := Real.sin_sq_add_cos_sq (α / 2)
      have h1 : Real.sin (α / 2) ^ 2 ≤ Real.cos (α / 2) ^ 2 := by
        nlinarith [sq_abs (Real.sin (α / 2)), sq_abs (Real.cos (α / 2)),
          abs_nonneg (Real.sin (α / 2)), abs_nonneg (Real.cos (α / 2))]
      have h2 : 1 / 2 ≤ |Real.cos (α / 2)| ^ 2 := by rw [sq_abs]; linarith
      have h3 : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
        rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
      rw [← h3] at h2
      exact le_of_sq_le_sq h2 (abs_nonneg _)
    have hcos_pos : 0 < |Real.cos (α / 2)| := lt_of_lt_of_le (by positivity) hcos_ge
    have hsin_shift_ne : Real.sin ((α + π) / 2) ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at hsin_shift
      linarith
    have hsecond_le :
        ‖∑ n ∈ Finset.range N, Complex.exp ((n : ℂ) * ((α + π : ℝ) : ℂ) * Complex.I)‖ ≤
          (|Real.cos (α / 2)|)⁻¹ := by
      have h := norm_geom_cexp_le_inv_sin N (α + π) hsin_shift_ne
      rwa [hsin_shift] at h
    rcases eq_or_lt_of_le hN with rfl | hN_gt1
    · simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, Complex.exp_zero,
        norm_one, Nat.cast_one]
      norm_num
    rcases eq_or_lt_of_le (show 2 ≤ N by omega) with rfl | hN_gt2
    · have hA : ‖∑ n ∈ Finset.range 2, Complex.exp ((n : ℂ) * (α : ℂ) * Complex.I)‖ =
          2 * |Real.cos (α / 2)| := by
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          Nat.cast_zero, zero_mul, Complex.exp_zero, Nat.cast_one, one_mul]
        have h1 : 1 + Complex.exp ((α : ℂ) * Complex.I) =
            -(Complex.exp (((α + π : ℝ) : ℂ) * Complex.I) - 1) := by
          rw [show ((α + π : ℝ) : ℂ) * Complex.I = (α : ℂ) * Complex.I + (π : ℂ) * Complex.I
            by push_cast; ring, Complex.exp_add, Complex.exp_pi_mul_I]
          ring
        rw [h1, norm_neg, norm_exp_I_sub_one, hsin_shift]
      have hB : ‖∑ n ∈ Finset.range 2, Complex.exp ((n : ℂ) * ((α + π : ℝ) : ℂ) * Complex.I)‖ =
          2 * |Real.sin (α / 2)| := by
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          Nat.cast_zero, zero_mul, Complex.exp_zero, Nat.cast_one, one_mul]
        have h1 : 1 + Complex.exp (((α + π : ℝ) : ℂ) * Complex.I) =
            -(Complex.exp ((α : ℂ) * Complex.I) - 1) := by
          rw [show ((α + π : ℝ) : ℂ) * Complex.I = (α : ℂ) * Complex.I + (π : ℂ) * Complex.I
            by push_cast; ring, Complex.exp_add, Complex.exp_pi_mul_I]
          ring
        rw [h1, norm_neg, norm_exp_I_sub_one]
      rw [hA, hB]
      have hsq : (2 * |Real.cos (α / 2)| + 2 * |Real.sin (α / 2)|) ^ 2 ≤ 8 := by
        have h1 := Real.sin_sq_add_cos_sq (α / 2)
        have h2 : 0 ≤ (|Real.cos (α / 2)| - |Real.sin (α / 2)|) ^ 2 := sq_nonneg _
        nlinarith [sq_abs (Real.cos (α / 2)), sq_abs (Real.sin (α / 2))]
      push_cast
      nlinarith [sq_nonneg (2 * |Real.cos (α / 2)| + 2 * |Real.sin (α / 2)| - 3)]
    -- Now N ≥ 3.
    have hN3 : 3 ≤ N := hN_gt2
    have hNm1_pos : (0 : ℝ) < (N - 1 : ℕ) := by exact_mod_cast (show 0 < N - 1 by omega)
    by_cases hu : ((N - 1 : ℕ) : ℝ)⁻¹ ≤ |Real.sin (α / 2)|
    · have hsin_ne : Real.sin (α / 2) ≠ 0 := by
        intro h0; rw [h0, abs_zero] at hu; linarith [inv_pos.mpr hNm1_pos]
      have hfirst_le := norm_geom_cexp_le_inv_sin N α hsin_ne
      have h1 : (|Real.sin (α / 2)|)⁻¹ ≤ (N - 1 : ℕ) := by
        have := inv_anti₀ (inv_pos.mpr hNm1_pos) hu
        rwa [inv_inv] at this
      have h2 : (|Real.cos (α / 2)|)⁻¹ ≤ Real.sqrt 2 := by
        have := inv_anti₀ (by positivity : (0 : ℝ) < 1 / Real.sqrt 2) hcos_ge
        rwa [one_div, inv_inv] at this
      have hsqrt2 : Real.sqrt 2 < 2 := by
        rw [Real.sqrt_lt' (by norm_num)]; norm_num
      have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
      linarith
    · push Not at hu
      set t : ℝ := Real.arcsin |Real.sin (α / 2)|
      have ht_nn : 0 ≤ t := Real.arcsin_nonneg.mpr (abs_nonneg _)
      have hsin_t : Real.sin t = |Real.sin (α / 2)| :=
        Real.sin_arcsin (by linarith [abs_nonneg (Real.sin (α / 2))]) (Real.abs_sin_le_one _)
      have hcos_t : Real.cos t = |Real.cos (α / 2)| := by
        have h1 : 1 - Real.sin (α / 2) ^ 2 = Real.cos (α / 2) ^ 2 := by
          linarith [Real.sin_sq_add_cos_sq (α / 2)]
        rw [Real.cos_arcsin, sq_abs, h1, Real.sqrt_sq_eq_abs]
      have ht_le_pi4 : t ≤ π / 4 := by
        have h1 : Real.sin t ≤ Real.sin (π / 4) := by
          rw [hsin_t, Real.sin_pi_div_four]
          have hsq := Real.sin_sq_add_cos_sq (α / 2)
          have ha : |Real.sin (α / 2)| ^ 2 ≤ 1 / 2 := by
            have hle2 : |Real.sin (α / 2)| ^ 2 ≤ |Real.cos (α / 2)| ^ 2 := by
              nlinarith [abs_nonneg (Real.sin (α / 2)), abs_nonneg (Real.cos (α / 2))]
            rw [sq_abs, sq_abs] at hle2
            rw [sq_abs]
            linarith
          have hb : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
            rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
          rw [← hb] at ha
          exact le_of_sq_le_sq ha (by positivity)
        have ht_le_pi2 : t ≤ π / 2 := Real.arcsin_le_pi_div_two _
        by_contra hgt
        push Not at hgt
        have := Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) ht_le_pi2 hgt
        linarith
      -- Relate exp(i α) to exp(± 2 i t) so the sum norm equals the sum norm at 2 t.
      have hcos_α : Real.cos α = Real.cos (2 * t) := by
        rw [show α = 2 * (α / 2) by ring, Real.cos_two_mul', Real.cos_two_mul',
          ← sq_abs (Real.sin (α / 2)), ← hsin_t]
        have h1 := Real.sin_sq_add_cos_sq (α / 2)
        have h2 := Real.sin_sq_add_cos_sq t
        rw [← sq_abs (Real.sin (α / 2)), ← hsin_t] at h1
        linarith
      have hsin_α_abs : |Real.sin α| = Real.sin (2 * t) := by
        rw [show α = 2 * (α / 2) by ring, Real.sin_two_mul, Real.sin_two_mul, abs_mul, abs_mul,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), hsin_t, hcos_t]
      have hnorm_eq :
          ‖∑ n ∈ Finset.range N, Complex.exp ((n : ℂ) * (α : ℂ) * Complex.I)‖ =
            ‖∑ n ∈ Finset.range N, Complex.exp ((n : ℂ) * ((2 * t : ℝ) : ℂ) * Complex.I)‖ := by
        have hcases :
            Complex.exp ((α : ℂ) * Complex.I) = Complex.exp (((2 * t : ℝ) : ℂ) * Complex.I) ∨
            Complex.exp ((α : ℂ) * Complex.I) =
              starRingEnd ℂ (Complex.exp (((2 * t : ℝ) : ℂ) * Complex.I)) := by
          rcases le_or_gt 0 (Real.sin α) with hs | hs
          · left
            rw [Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, hcos_α,
              ← abs_of_nonneg hs, hsin_α_abs]
          · right
            rw [Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, map_add, map_mul,
              Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I, hcos_α]
            have hsin_neg : Real.sin α = -Real.sin (2 * t) := by
              rw [← hsin_α_abs, abs_of_neg hs, neg_neg]
            rw [hsin_neg]
            push_cast; ring
        have hpow_sum :
            (∑ n ∈ Finset.range N, Complex.exp ((n : ℂ) * (α : ℂ) * Complex.I)) =
              ∑ n ∈ Finset.range N, (Complex.exp ((α : ℂ) * Complex.I)) ^ n :=
          Finset.sum_congr rfl fun n _ => by rw [← Complex.exp_nat_mul]; congr 1; ring
        have hpow_sum2 :
            (∑ n ∈ Finset.range N, Complex.exp ((n : ℂ) * ((2 * t : ℝ) : ℂ) * Complex.I)) =
              ∑ n ∈ Finset.range N, (Complex.exp (((2 * t : ℝ) : ℂ) * Complex.I)) ^ n :=
          Finset.sum_congr rfl fun n _ => by rw [← Complex.exp_nat_mul]; congr 1; ring
        rw [hpow_sum, hpow_sum2]
        rcases hcases with heq | hconj
        · rw [heq]
        · rw [hconj]
          have hmap : (∑ n ∈ Finset.range N,
              (starRingEnd ℂ (Complex.exp (((2 * t : ℝ) : ℂ) * Complex.I))) ^ n) =
              starRingEnd ℂ (∑ n ∈ Finset.range N,
                (Complex.exp (((2 * t : ℝ) : ℂ) * Complex.I)) ^ n) := by
            rw [map_sum]; refine Finset.sum_congr rfl fun n _ => (map_pow _ _ _).symm
          rw [hmap, Complex.norm_conj]
      -- Bound the sum at 2t by pairing term 0 and term N-1.
      have hfirst_le :
          ‖∑ n ∈ Finset.range N, Complex.exp ((n : ℂ) * ((2 * t : ℝ) : ℂ) * Complex.I)‖ ≤
            (N : ℝ) - 8 / 3 * t ^ 2 := by
        have hsplit : ∑ n ∈ Finset.range N, Complex.exp ((n : ℂ) * ((2 * t : ℝ) : ℂ) * Complex.I) =
            (1 + Complex.exp ((((N - 1 : ℕ) * (2 * t) : ℝ) : ℂ) * Complex.I)) +
              ∑ n ∈ Finset.Ioo 0 (N - 1),
                Complex.exp ((n : ℂ) * ((2 * t : ℝ) : ℂ) * Complex.I) := by
          have hN_eq : N = (N - 1) + 1 := by omega
          conv_lhs => rw [hN_eq, Finset.sum_range_succ]
          have hfirst : Finset.range (N - 1) = insert 0 (Finset.Ioo 0 (N - 1)) := by
            ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]; omega
          rw [hfirst, Finset.sum_insert (by simp)]
          simp only [Nat.cast_zero, zero_mul, Complex.exp_zero]
          have hlast : (((N - 1 : ℕ) : ℂ) * ((2 * t : ℝ) : ℂ) * Complex.I) =
              ((((N - 1 : ℕ) * (2 * t) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
          rw [hlast]
          ring
        have hpair : ‖1 + Complex.exp ((((N - 1 : ℕ) * (2 * t) : ℝ) : ℂ) * Complex.I)‖ =
            2 * |Real.cos ((N - 1 : ℕ) * t)| := by
          have h1 : 1 + Complex.exp ((((N - 1 : ℕ) * (2 * t) : ℝ) : ℂ) * Complex.I) =
              -(Complex.exp (((((N - 1 : ℕ) * (2 * t) + π : ℝ)) : ℂ) * Complex.I) - 1) := by
            rw [show ((((N - 1 : ℕ) * (2 * t) + π : ℝ) : ℂ) * Complex.I) =
                ((((N - 1 : ℕ) * (2 * t) : ℝ) : ℂ) * Complex.I) + (π : ℂ) * Complex.I
              by push_cast; ring, Complex.exp_add, Complex.exp_pi_mul_I]
            ring
          rw [h1, norm_neg, norm_exp_I_sub_one,
            show ((N - 1 : ℕ) * (2 * t) + π) / 2 = (N - 1 : ℕ) * t + π / 2 by ring,
            Real.sin_add_pi_div_two]
        have hmid_le : ‖∑ n ∈ Finset.Ioo 0 (N - 1),
            Complex.exp ((n : ℂ) * ((2 * t : ℝ) : ℂ) * Complex.I)‖ ≤ (N : ℝ) - 2 := by
          refine le_trans (norm_sum_le _ _) ?_
          have h1 : ∑ n ∈ Finset.Ioo 0 (N - 1),
              ‖Complex.exp ((n : ℂ) * ((2 * t : ℝ) : ℂ) * Complex.I)‖ =
              ((Finset.Ioo 0 (N - 1)).card : ℝ) := by
            rw [Finset.sum_congr rfl fun n _ => ?_, Finset.sum_const, nsmul_eq_mul, mul_one]
            rw [show (n : ℂ) * ((2 * t : ℝ) : ℂ) * Complex.I =
                (((n : ℝ) * (2 * t) : ℝ) : ℂ) * Complex.I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I]
          rw [h1, Nat.card_Ioo]
          have : ((N - 1 - 0 - 1 : ℕ) : ℝ) = (N : ℝ) - 2 := by
            have heq : N - 1 - 0 - 1 = N - 2 := by omega
            rw [heq, Nat.cast_sub (by omega : 2 ≤ N), Nat.cast_ofNat]
          linarith
        have ht_mul_le : ((N - 1 : ℕ) : ℝ) * t ≤ π / 2 := by
          have hjordan : (2 / π) * t ≤ Real.sin t :=
            Real.mul_le_sin ht_nn (le_trans ht_le_pi4 (by linarith [Real.pi_pos]))
          rw [hsin_t] at hjordan
          have h2 : (2 / π) * t < ((N - 1 : ℕ) : ℝ)⁻¹ := lt_of_le_of_lt hjordan hu
          have h3 : (π / 2) * ((2 / π) * t) = t := by field_simp [Real.pi_pos.ne']
          have h1 : t < (π / 2) * ((N - 1 : ℕ) : ℝ)⁻¹ := by
            linarith [mul_lt_mul_of_pos_left h2 (show (0 : ℝ) < π / 2 by positivity)]
          have h4 : ((N - 1 : ℕ) : ℝ) * t < ((N - 1 : ℕ) : ℝ) * ((π / 2) * ((N - 1 : ℕ) : ℝ)⁻¹) :=
            mul_lt_mul_of_pos_left h1 hNm1_pos
          have h5 : ((N - 1 : ℕ) : ℝ) * ((π / 2) * ((N - 1 : ℕ) : ℝ)⁻¹) = π / 2 := by
            field_simp [hNm1_pos.ne']
          linarith
        have hcos_nn : 0 ≤ Real.cos ((N - 1 : ℕ) * t) :=
          Real.cos_nonneg_of_mem_Icc ⟨by linarith [mul_nonneg hNm1_pos.le ht_nn, Real.pi_pos],
            ht_mul_le⟩
        have hcos_ub : Real.cos ((N - 1 : ℕ) * t) ≤ 1 - (((N - 1 : ℕ) : ℝ) * t) ^ 2 / 3 :=
          cos_le_one_sub_sq_div_three (mul_nonneg hNm1_pos.le ht_nn)
            (le_trans ht_mul_le (by linarith [Real.pi_lt_four]))
        have hNm1_ge2 : (2 : ℝ) ≤ (N - 1 : ℕ) := by exact_mod_cast (show 2 ≤ N - 1 by omega)
        have hsq_ge : 4 * t ^ 2 ≤ (((N - 1 : ℕ) : ℝ) * t) ^ 2 := by
          have h4 : (4 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) ^ 2 := by nlinarith
          rw [mul_pow]
          nlinarith [sq_nonneg t]
        rw [hsplit]
        refine le_trans (norm_add_le _ _) ?_
        rw [hpair, abs_of_nonneg hcos_nn]
        linarith
      -- Bound 1 / cos t ≤ 1 + t^2 using cos t ≥ 1 - t^2 / 2 and t ≤ 1.
      have hsec_le : (|Real.cos (α / 2)|)⁻¹ ≤ 1 + t ^ 2 := by
        rw [← hcos_t]
        have hcos_lb : 1 - t ^ 2 / 2 ≤ Real.cos t := by
          have hm : MonotoneOn (fun s : ℝ => Real.cos s - (1 - s ^ 2 / 2)) (Ici 0) := by
            refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
            · exact (Real.continuous_cos.sub (continuous_const.sub
                ((continuous_id.pow 2).div_const 2))).continuousOn
            · exact (Real.differentiable_cos.sub (differentiable_const _ |>.sub
                ((differentiable_id.pow 2).div_const 2))).differentiableOn
            · intro s hs
              rw [interior_Ici] at hs
              have hd : HasDerivAt (fun u : ℝ => Real.cos u - (1 - u ^ 2 / 2))
                  (s - Real.sin s) s := by
                have ha : HasDerivAt (fun u : ℝ => 1 - u ^ 2 / 2) (-s) s := by
                  refine ((hasDerivAt_const s (1 : ℝ)).sub
                    ((hasDerivAt_pow 2 s).div_const (2 : ℝ))).congr_deriv ?_; ring
                refine ((Real.hasDerivAt_cos s).sub ha).congr_deriv ?_; ring
              rw [hd.deriv]
              linarith [Real.sin_le hs.le]
          have h := hm (le_refl (0 : ℝ)) ht_nn ht_nn
          simp only [Real.cos_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div, sub_zero,
            sub_self] at h
          linarith
        have ht_le1 : t ≤ 1 := le_trans ht_le_pi4 (by linarith [Real.pi_lt_four])
        have hcos_pos' : 0 < Real.cos t := by rw [hcos_t]; exact hcos_pos
        rw [inv_le_iff_one_le_mul₀ hcos_pos']
        have hprod : (1 + t ^ 2) * (1 - t ^ 2 / 2) = 1 + t ^ 2 / 2 - t ^ 4 / 2 := by ring
        have ht2_le1 : t ^ 2 ≤ 1 := by nlinarith
        have ht4 : t ^ 4 ≤ t ^ 2 := by nlinarith [sq_nonneg t]
        have hmul : (1 + t ^ 2) * (1 - t ^ 2 / 2) ≤ (1 + t ^ 2) * Real.cos t :=
          mul_le_mul_of_nonneg_left hcos_lb (by positivity)
        linarith
      rw [hnorm_eq]
      nlinarith [sq_nonneg t]
  rcases le_total |Real.sin (φ / 2)| |Real.cos (φ / 2)| with hle | hge
  · exact hsym φ hle
  · have hsin_shift : |Real.sin ((φ + π) / 2)| ≤ |Real.cos ((φ + π) / 2)| := by
      rw [show (φ + π) / 2 = φ / 2 + π / 2 by ring, Real.sin_add_pi_div_two,
        Real.cos_add_pi_div_two, abs_neg]
      exact hge
    have h := hsym (φ + π) hsin_shift
    have h2pi : (∑ n ∈ Finset.range N,
        Complex.exp ((n : ℂ) * ((φ + π + π : ℝ) : ℂ) * Complex.I)) =
        ∑ n ∈ Finset.range N, Complex.exp ((n : ℂ) * (φ : ℂ) * Complex.I) := by
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [show (n : ℂ) * ((φ + π + π : ℝ) : ℂ) * Complex.I =
          (n : ℂ) * (φ : ℂ) * Complex.I + (n : ℂ) * (2 * (π : ℂ) * Complex.I) by push_cast; ring,
        Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]
    rw [h2pi, add_comm] at h
    exact h

/-- Sharp Dirichlet partial-sum bound for alternating Chebyshev cosines:
$\left\| \sum_{n=0}^{j} 2 (-i)^{m+n} \cos((m+n)\theta) \right\| \le j + 2$. -/
private theorem norm_dirichlet_alt_cos_sum_le (m j : ℕ) (θ : ℝ) :
    ‖∑ n ∈ Finset.range (j + 1),
        (2 : ℂ) * (-Complex.I) ^ (m + n) * (Real.cos (((m + n : ℕ) : ℝ) * θ) : ℂ)‖ ≤
      (j : ℝ) + 2 := by
  set φ : ℝ := θ - π / 2
  have hterm : ∀ n : ℕ,
      (2 : ℂ) * (-Complex.I) ^ (m + n) * (Real.cos (((m + n : ℕ) : ℝ) * θ) : ℂ) =
        Complex.exp (((m : ℂ) * (φ : ℂ) * Complex.I)) *
            Complex.exp ((n : ℂ) * (φ : ℂ) * Complex.I) +
          Complex.exp (((m : ℂ) * ((-(φ + π) : ℝ) : ℂ) * Complex.I)) *
            Complex.exp ((n : ℂ) * ((-(φ + π) : ℝ) : ℂ) * Complex.I) := by
    intro n
    have hnegI : -Complex.I = Complex.exp (((-(π / 2) : ℝ) : ℂ) * Complex.I) := by
      rw [Complex.exp_ofReal_mul_I, Real.cos_neg, Real.cos_pi_div_two, Real.sin_neg,
        Real.sin_pi_div_two]
      simp
    have hcos_eq : (2 : ℂ) * (Real.cos (((m + n : ℕ) : ℝ) * θ) : ℂ) =
        Complex.exp (((((m + n : ℕ) : ℝ) * θ : ℝ) : ℂ) * Complex.I) +
          Complex.exp (((-((m + n : ℕ) : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
      rw [Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I]
      have h1 : Real.cos (-(((m + n : ℕ) : ℝ) * θ)) = Real.cos (((m + n : ℕ) : ℝ) * θ) :=
        Real.cos_neg _
      have h2 : Real.sin (-(((m + n : ℕ) : ℝ) * θ)) = -Real.sin (((m + n : ℕ) : ℝ) * θ) :=
        Real.sin_neg _
      rw [show -((m + n : ℕ) : ℝ) * θ = -(((m + n : ℕ) : ℝ) * θ) by ring, h1, h2]
      push_cast; ring
    have hpow : (-Complex.I) ^ (m + n) =
        Complex.exp (((m + n : ℕ) : ℂ) * (((-(π / 2) : ℝ) : ℂ) * Complex.I)) := by
      rw [hnegI, ← Complex.exp_nat_mul]
    calc
      (2 : ℂ) * (-Complex.I) ^ (m + n) * (Real.cos (((m + n : ℕ) : ℝ) * θ) : ℂ)
          = (-Complex.I) ^ (m + n) * ((2 : ℂ) * (Real.cos (((m + n : ℕ) : ℝ) * θ) : ℂ)) := by ring
      _ = Complex.exp (((m + n : ℕ) : ℂ) * (((-(π / 2) : ℝ) : ℂ) * Complex.I)) *
            (Complex.exp (((((m + n : ℕ) : ℝ) * θ : ℝ) : ℂ) * Complex.I) +
              Complex.exp (((-((m + n : ℕ) : ℝ) * θ : ℝ) : ℂ) * Complex.I)) := by
            rw [hpow, hcos_eq]
      _ = Complex.exp (((m + n : ℕ) : ℂ) * (φ : ℂ) * Complex.I) +
            Complex.exp (((m + n : ℕ) : ℂ) * ((-(φ + π) : ℝ) : ℂ) * Complex.I) := by
            rw [mul_add, ← Complex.exp_add, ← Complex.exp_add]
            congr 1 <;> (congr 1; simp only [φ]; push_cast; ring)
      _ = Complex.exp (((m : ℂ) * (φ : ℂ) * Complex.I)) *
              Complex.exp ((n : ℂ) * (φ : ℂ) * Complex.I) +
            Complex.exp (((m : ℂ) * ((-(φ + π) : ℝ) : ℂ) * Complex.I)) *
              Complex.exp ((n : ℂ) * ((-(φ + π) : ℝ) : ℂ) * Complex.I) := by
            rw [← Complex.exp_add, ← Complex.exp_add]
            congr 1 <;> (congr 1; push_cast; ring)
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  refine le_trans (norm_add_le _ _) ?_
  rw [norm_mul, norm_mul]
  have h1 : ‖Complex.exp ((m : ℂ) * (φ : ℂ) * Complex.I)‖ = 1 := by
    rw [show (m : ℂ) * (φ : ℂ) * Complex.I = (((m : ℝ) * φ : ℝ) : ℂ) * Complex.I
      by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have h2 : ‖Complex.exp ((m : ℂ) * ((-(φ + π) : ℝ) : ℂ) * Complex.I)‖ = 1 := by
    rw [show (m : ℂ) * ((-(φ + π) : ℝ) : ℂ) * Complex.I =
        (((m : ℝ) * (-(φ + π)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  rw [h1, h2, one_mul, one_mul]
  have hconj : ‖∑ n ∈ Finset.range (j + 1),
      Complex.exp ((n : ℂ) * ((-(φ + π) : ℝ) : ℂ) * Complex.I)‖ =
      ‖∑ n ∈ Finset.range (j + 1),
        Complex.exp ((n : ℂ) * ((φ + π : ℝ) : ℂ) * Complex.I)‖ := by
    have heq : (∑ n ∈ Finset.range (j + 1),
        Complex.exp ((n : ℂ) * ((-(φ + π) : ℝ) : ℂ) * Complex.I)) =
        starRingEnd ℂ (∑ n ∈ Finset.range (j + 1),
          Complex.exp ((n : ℂ) * ((φ + π : ℝ) : ℂ) * Complex.I)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [← Complex.exp_conj]
      congr 1
      simp only [map_mul, Complex.conj_natCast, Complex.conj_ofReal, Complex.conj_I]
      push_cast; ring
    rw [heq, Complex.norm_conj]
  rw [hconj]
  have hpair := norm_geom_cexp_pair_le (Nat.succ_pos j) φ
  push_cast at hpair ⊢
  linarith

private theorem abel_summation_range {a : ℕ → ℝ} {c : ℕ → ℂ} (M : ℕ) :
    ∑ n ∈ Finset.range (M + 1), (a n : ℂ) * c n =
      (a M : ℂ) * (∑ n ∈ Finset.range (M + 1), c n) +
        ∑ j ∈ Finset.range M, ((a j - a (j + 1) : ℝ) : ℂ) * (∑ n ∈ Finset.range (j + 1), c n) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ (n := M + 1), ih]
    rw [Finset.sum_range_succ (f := fun j =>
      ((a j - a (j + 1) : ℝ) : ℂ) * (∑ n ∈ Finset.range (j + 1), c n)) (n := M)]
    rw [Finset.sum_range_succ (f := c) (n := M + 1)]
    push_cast
    ring

private theorem abel_weight_telescope (a : ℕ → ℝ) (M : ℕ) :
    a M * ((M : ℝ) + 2) + ∑ j ∈ Finset.range M, (a j - a (j + 1)) * ((j : ℝ) + 2) =
      a 0 + ∑ n ∈ Finset.range (M + 1), a n := by
  induction M with
  | zero => simp; ring
  | succ M ih =>
    rw [Finset.sum_range_succ (n := M), Finset.sum_range_succ (f := a) (n := M + 1)]
    push_cast
    linarith

/-- Unified sharp degree-$d$ Abel-summation remainder theorem: if $d \ge 1$, $0 < \tau < d$,
and $B > 0$ satisfies $J_{d+1+n}(\tau) \le B r^{n+1}$ for all $n \in \mathbb{N}$ where
$r = e^{-\mathrm{arcosh}(d/\tau)}$ and $2 B / (1 - r) \le \epsilon$, then
$\|e^{-i \tau x} - P_d(x)\| < \epsilon / 2$ uniformly on $[-1, 1]$. -/
theorem jacobiAngerNegApprox_err_lt_half_of_geom {τ ε B : ℝ} {d : ℕ}
    (hτ : 0 < τ) (hd : 1 ≤ d) (hτd : τ < d) (hB : 0 < B)
    (hJ : ∀ n : ℕ, besselJReal (d + 1 + n) τ ≤
      B * (Real.exp (-Real.arcosh ((d : ℝ) / τ))) ^ (n + 1))
    (hε_bd : 2 * B / (1 - Real.exp (-Real.arcosh ((d : ℝ) / τ))) ≤ ε)
    {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    ‖Complex.exp (-Complex.I * τ * x) - jacobiAngerNegApprox τ d x‖ < ε / 2 := by
  have htail := (jacobiAnger_neg_tail_eq (d := d + 1) τ (by omega) hx).tsum_eq.symm
  have happrox_eq : jacobiAngerNegApprox τ d x =
      Complex.besselJ 0 τ +
        2 * ∑ k ∈ Finset.Ico 1 (d + 1),
          (-Complex.I) ^ k * Complex.besselJ (k : ℂ) τ *
            (Polynomial.Chebyshev.T ℂ (k : ℤ)).eval (x : ℂ) := by
    rw [jacobiAngerNegApprox_eq]
    have hIcc : Finset.Icc 1 d = Finset.Ico 1 (d + 1) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    rw [hIcc]
  rw [happrox_eq, htail]
  set θ : ℝ := Real.arccos x
  have hcos_θ : Real.cos θ = x := Real.cos_arccos hx.1 hx.2
  let a : ℕ → ℝ := fun n => besselJReal (d + 1 + n) τ
  let c : ℕ → ℂ := fun n =>
    (2 : ℂ) * (-Complex.I) ^ (d + 1 + n) * (Real.cos (((d + 1 + n : ℕ) : ℝ) * θ) : ℂ)
  have hterm_eq : ∀ n : ℕ,
      2 * (-Complex.I) ^ (d + 1 + n) * Complex.besselJ ((d + 1 + n : ℕ) : ℂ) (τ : ℂ) *
          (Polynomial.Chebyshev.T ℂ ((d + 1 + n : ℕ) : ℤ)).eval (x : ℂ) =
        (a n : ℂ) * c n := fun n => by
    dsimp only [a, c]
    rw [← ofReal_besselJReal]
    have hT : (Polynomial.Chebyshev.T ℂ ((d + 1 + n : ℕ) : ℤ)).eval (x : ℂ) =
        (Real.cos (((d + 1 + n : ℕ) : ℝ) * θ) : ℂ) := by
      conv_lhs => rw [← hcos_θ, Complex.ofReal_cos]
      rw [Polynomial.Chebyshev.T_complex_cos]
      simp [Complex.ofReal_cos]
    rw [hT]
    ring
  simp_rw [hterm_eq]
  have ha_pos : ∀ n : ℕ, 0 < a n := fun n =>
    besselJReal_pos (by omega) hτ
      (lt_of_lt_of_le hτd (by exact_mod_cast (show d ≤ d + 1 + n by omega)))
  have ha_anti : ∀ j : ℕ, a (j + 1) ≤ a j := fun j => by
    dsimp only [a]
    rw [show d + 1 + (j + 1) = (d + 1 + j) + 1 by omega]
    exact besselJReal_antitone (by omega) hτ
      (lt_of_lt_of_le hτd (by exact_mod_cast (show d ≤ d + 1 + j by omega)))
  set r : ℝ := Real.exp (-Real.arcosh ((d : ℝ) / τ))
  have har_pos : 0 < Real.arcosh ((d : ℝ) / τ) := Real.arcosh_pos ((one_lt_div hτ).mpr hτd)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hsum_geom : Summable (fun n : ℕ => B * r ^ (n + 1)) := by
    have := (summable_geometric_of_lt_one hr_pos.le hr_lt).mul_left (B * r)
    refine this.congr fun n => ?_
    rw [pow_succ]; ring
  have hsum_a : Summable a := Summable.of_nonneg_of_le (fun n => (ha_pos n).le) hJ hsum_geom
  have hsum_ac : Summable (fun n : ℕ => (a n : ℂ) * c n) := by
    refine Summable.of_norm_bounded (hsum_a.mul_left 2) fun n => ?_
    dsimp only [c]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (ha_pos n).le,
      Complex.norm_ofNat, norm_pow, norm_neg, Complex.norm_I, one_pow, mul_one,
      Complex.norm_real, Real.norm_eq_abs]
    have hcos1 := Real.abs_cos_le_one (((d + 1 + n : ℕ) : ℝ) * θ)
    nlinarith [ha_pos n]
  have hbound_partial : ∀ M : ℕ,
      ‖∑ n ∈ Finset.range (M + 1), (a n : ℂ) * c n‖ ≤ a 0 + ∑ n ∈ Finset.range (M + 1), a n := by
    intro M
    rw [abel_summation_range M]
    refine le_trans (norm_add_le _ _) ?_
    have h1 : ‖(a M : ℂ) * ∑ n ∈ Finset.range (M + 1), c n‖ ≤ a M * ((M : ℝ) + 2) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (ha_pos M).le]
      exact mul_le_mul_of_nonneg_left (norm_dirichlet_alt_cos_sum_le (d + 1) M θ) (ha_pos M).le
    have h2 : ‖∑ j ∈ Finset.range M,
        ((a j - a (j + 1) : ℝ) : ℂ) * ∑ n ∈ Finset.range (j + 1), c n‖ ≤
        ∑ j ∈ Finset.range M, (a j - a (j + 1)) * ((j : ℝ) + 2) := by
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun j _ => ?_)
      have hdiff_nn : 0 ≤ a j - a (j + 1) := sub_nonneg.mpr (ha_anti j)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hdiff_nn]
      exact mul_le_mul_of_nonneg_left (norm_dirichlet_alt_cos_sum_le (d + 1) j θ) hdiff_nn
    linarith [abel_weight_telescope a M]
  have hlim_lhs : Tendsto (fun M : ℕ => ‖∑ n ∈ Finset.range (M + 1), (a n : ℂ) * c n‖)
      atTop (𝓝 ‖∑' n : ℕ, (a n : ℂ) * c n‖) :=
    ((hsum_ac.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)).norm
  have hlim_rhs : Tendsto (fun M : ℕ => a 0 + ∑ n ∈ Finset.range (M + 1), a n)
      atTop (𝓝 (a 0 + ∑' n : ℕ, a n)) :=
    tendsto_const_nhds.add ((hsum_a.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1))
  have hrem_le : ‖∑' n : ℕ, (a n : ℂ) * c n‖ ≤ a 0 + ∑' n : ℕ, a n :=
    le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Eventually.of_forall hbound_partial)
  have htsum_le : ∑' n : ℕ, a n ≤ B * r / (1 - r) := by
    have h1 := hsum_a.tsum_le_tsum hJ hsum_geom
    have h2 : ∑' n : ℕ, B * r ^ (n + 1) = B * r / (1 - r) := by
      have hrew : (fun n : ℕ => B * r ^ (n + 1)) = fun n : ℕ => (B * r) * r ^ n := by
        funext n; rw [pow_succ]; ring
      rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one hr_pos.le hr_lt, div_eq_mul_inv]
    linarith
  have ha0_le : a 0 ≤ B * r := by simpa using hJ 0
  have hcomb : a 0 + ∑' n : ℕ, a n < (2 * B / (1 - r)) / 2 := by
    have h1mr_pos : 0 < 1 - r := sub_pos.mpr hr_lt
    have hlt : B * r + B * r / (1 - r) < B / (1 - r) := by
      have hdiff : B / (1 - r) - (B * r + B * r / (1 - r)) = B * (1 - r) ^ 2 / (1 - r) := by
        field_simp [h1mr_pos.ne']; ring
      have hpos : 0 < B * (1 - r) ^ 2 / (1 - r) := by positivity
      linarith
    have hEq : (2 * B / (1 - r)) / 2 = B / (1 - r) := by ring
    linarith
  linarith

/-- Sharp degree-$d$ uniform error `< ε / 2` for `kapteynDegree τ ε`. -/
theorem jacobiAngerNegApprox_err_lt_half_kapteyn {τ ε : ℝ}
    (hτ : 0 < τ) (hε0 : 0 < ε) (hε : ε < 1 / 2)
    {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    ‖Complex.exp (-Complex.I * τ * x) - jacobiAngerNegApprox τ (kapteynDegree τ ε) x‖ < ε / 2 := by
  set d : ℕ := kapteynDegree τ ε
  have hτd := kapteynDegree_gt hτ hε0 hε
  have hd1 := kapteynDegree_pos hτ hε0 hε
  set B : ℝ := Real.exp (-kapteynExponent τ d)
  refine jacobiAngerNegApprox_err_lt_half_of_geom (B := B) hτ hd1 hτd (Real.exp_pos _)
    (fun n => ?_) ?_ hx
  · have hkj : 1 ≤ d + 1 + n := by omega
    have hτkj : τ < ((d + 1 + n : ℕ) : ℝ) :=
      lt_of_lt_of_le hτd (by exact_mod_cast (show d ≤ d + 1 + n by omega))
    have hpos := besselJReal_pos hkj hτ hτkj
    have hK := kapteyn_inequality_exp hkj hτ hτkj.le
    rw [← ofReal_besselJReal, Complex.norm_real, Real.norm_of_nonneg hpos.le] at hK
    refine le_trans hK ?_
    have hkap := exp_neg_kapteynExponent_le hτ hτd (n + 1)
    have hcast : d + 1 + n = d + (n + 1) := by omega
    have heq : -((d + 1 + n : ℕ) : ℝ) * Real.arcosh (((d + 1 + n : ℕ) : ℝ) / τ) +
        Real.sqrt (((d + 1 + n : ℕ) : ℝ) ^ 2 - τ ^ 2) =
        -kapteynExponent τ ((d + (n + 1) : ℕ) : ℝ) := by
      rw [hcast, kapteynExponent_eq]; ring
    rw [heq]
    exact hkap
  · have hrew : 2 * B / (1 - Real.exp (-Real.arcosh ((d : ℝ) / τ))) =
        2 * (Real.exp (-(d : ℝ) * Real.arcosh ((d : ℝ) / τ) + Real.sqrt ((d : ℝ) ^ 2 - τ ^ 2)) /
          (1 - Real.exp (-Real.arcosh ((d : ℝ) / τ)))) := by
      have hneg : -kapteynExponent τ d =
          -(d : ℝ) * Real.arcosh ((d : ℝ) / τ) + Real.sqrt ((d : ℝ) ^ 2 - τ ^ 2) := by
        rw [kapteynExponent_eq]; ring
      simp only [B, hneg]; ring
    rw [hrew]
    exact kapteyn_majorant_le_eps hτ hε0 hε le_rfl

/-- Sharp degree-$d$ uniform error `< ε / 2` for `watsonDegree τ ε` under `1 < thetaLoArg τ ε`. -/
theorem jacobiAngerNegApprox_err_lt_half_watson {τ ε : ℝ}
    (hτ : 0 < τ) (hε0 : 0 < ε) (hε : ε < 1 / 2) (hdom : 1 < thetaLoArg τ ε)
    {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    ‖Complex.exp (-Complex.I * τ * x) - jacobiAngerNegApprox τ (watsonDegree τ ε) x‖ < ε / 2 := by
  set d : ℕ := watsonDegree τ ε
  have hτd := watsonDegree_gt hτ hε0 hε hdom
  have hd1 := watsonDegree_pos hτ hε0 hε hdom
  have hdsq_pos : 0 < (d : ℝ) ^ 2 - τ ^ 2 := by nlinarith
  set B : ℝ := Real.exp (-kapteynExponent τ d) / Real.sqrt (2 * π * Real.sqrt ((d : ℝ) ^ 2 - τ ^ 2))
  refine jacobiAngerNegApprox_err_lt_half_of_geom (B := B) hτ hd1 hτd (by positivity)
    (fun n => ?_) ?_ hx
  · have hkj : 1 ≤ d + 1 + n := by omega
    have hτkj : τ < ((d + 1 + n : ℕ) : ℝ) :=
      lt_of_lt_of_le hτd (by exact_mod_cast (show d ≤ d + 1 + n by omega))
    have hW := watson_inequality hkj hτ hτkj
    have hden_le : Real.sqrt (2 * π * Real.sqrt ((d : ℝ) ^ 2 - τ ^ 2)) ≤
        Real.sqrt (2 * π * Real.sqrt (((d + 1 + n : ℕ) : ℝ) ^ 2 - τ ^ 2)) := by
      gcongr
      have hdj : (d : ℝ) ≤ ((d + 1 + n : ℕ) : ℝ) := by
        exact_mod_cast (show d ≤ d + 1 + n by omega)
      nlinarith
    have hkap := exp_neg_kapteynExponent_le hτ hτd (n + 1)
    have hcast : d + 1 + n = d + (n + 1) := by omega
    have heq : -((d + 1 + n : ℕ) : ℝ) * Real.arcosh (((d + 1 + n : ℕ) : ℝ) / τ) +
        Real.sqrt (((d + 1 + n : ℕ) : ℝ) ^ 2 - τ ^ 2) =
        -kapteynExponent τ ((d + (n + 1) : ℕ) : ℝ) := by
      rw [hcast, kapteynExponent_eq]; ring
    rw [heq] at hW
    calc
      besselJReal (d + 1 + n) τ
          ≤ Real.exp (-kapteynExponent τ ((d + (n + 1) : ℕ) : ℝ)) /
              Real.sqrt (2 * π * Real.sqrt (((d + 1 + n : ℕ) : ℝ) ^ 2 - τ ^ 2)) := hW
      _ ≤ (Real.exp (-kapteynExponent τ d) *
              (Real.exp (-Real.arcosh ((d : ℝ) / τ))) ^ (n + 1)) /
            Real.sqrt (2 * π * Real.sqrt ((d : ℝ) ^ 2 - τ ^ 2)) := by gcongr
      _ = B * (Real.exp (-Real.arcosh ((d : ℝ) / τ))) ^ (n + 1) := by simp only [B]; ring
  · have hrew : 2 * B / (1 - Real.exp (-Real.arcosh ((d : ℝ) / τ))) =
        (2 / Real.sqrt (2 * π * Real.sqrt ((d : ℝ) ^ 2 - τ ^ 2))) *
          (Real.exp (-(d : ℝ) * Real.arcosh ((d : ℝ) / τ) + Real.sqrt ((d : ℝ) ^ 2 - τ ^ 2)) /
            (1 - Real.exp (-Real.arcosh ((d : ℝ) / τ)))) := by
      have hneg : -kapteynExponent τ d =
          -(d : ℝ) * Real.arcosh ((d : ℝ) / τ) + Real.sqrt ((d : ℝ) ^ 2 - τ ^ 2) := by
        rw [kapteynExponent_eq]; ring
      simp only [B, hneg]; ring
    rw [hrew]
    exact watson_majorant_le_eps hτ hε0 hε hdom le_rfl

/-! ### Real Even/Odd Parity Decomposition and Bounded Rescaling -/

/-- Even (cosine) real polynomial part of the degree-$d$ Jacobi--Anger approximation to
$e^{-i \tau x}$. -/
noncomputable def jacobiAngerEvenPoly (τ : ℝ) (d : ℕ) : Polynomial ℝ :=
  Polynomial.C (besselJReal 0 τ) +
    ∑ k ∈ Finset.Icc 1 d,
      if Even k then
        Polynomial.C (2 * (-1 : ℝ) ^ (k / 2) * besselJReal k τ) * Polynomial.Chebyshev.T ℝ (k : ℤ)
      else 0

/-- Odd (sine) real polynomial part of the degree-$d$ Jacobi--Anger approximation to
$e^{-i \tau x}$. -/
noncomputable def jacobiAngerOddPoly (τ : ℝ) (d : ℕ) : Polynomial ℝ :=
  ∑ k ∈ Finset.Icc 1 d,
    if Odd k then
      Polynomial.C (2 * (-1 : ℝ) ^ (k / 2 + 1) * besselJReal k τ) * Polynomial.Chebyshev.T ℝ (k : ℤ)
    else 0

private theorem chebyshevT_real_eval_eq_complex (k : ℕ) (x : ℝ) :
    Complex.ofReal ((Polynomial.Chebyshev.T ℝ (k : ℤ)).eval x) =
      (Polynomial.Chebyshev.T ℂ (k : ℤ)).eval (x : ℂ) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => simp
    | 1 => simp
    | k + 2 =>
      have hcast : ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 := by push_cast; ring
      have hcast1 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; ring
      rw [hcast, Polynomial.Chebyshev.T_add_two, Polynomial.Chebyshev.T_add_two]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
        Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat]
      rw [← hcast1, ih (k + 1) (by omega), ih k (by omega)]

private theorem chebyshevT_natDegree_le (k : ℕ) :
    (Polynomial.Chebyshev.T ℝ (k : ℤ)).natDegree ≤ k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => simp
    | 1 => simp
    | k + 2 =>
      have hcast : ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 := by push_cast; ring
      have hcast1 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; ring
      rw [hcast, Polynomial.Chebyshev.T_add_two]
      refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ (le_trans (ih k (by omega))
        (by omega)))
      refine le_trans (Polynomial.natDegree_mul_le) ?_
      have h2X : ((2 : Polynomial ℝ) * Polynomial.X).natDegree ≤ 1 := by
        refine le_trans (Polynomial.natDegree_mul_le) ?_
        simp
      have h1 : (Polynomial.Chebyshev.T ℝ ((k : ℤ) + 1)).natDegree ≤ k + 1 := by
        rw [← hcast1]; exact ih (k + 1) (by omega)
      omega

private theorem chebyshevT_comp_neg_X (k : ℕ) :
    (Polynomial.Chebyshev.T ℝ (k : ℤ)).comp (-Polynomial.X) =
      Polynomial.C ((-1 : ℝ) ^ k) * Polynomial.Chebyshev.T ℝ (k : ℤ) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => simp
    | 1 => simp
    | k + 2 =>
      have hcast : ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 := by push_cast; ring
      have hcast1 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; ring
      rw [hcast, Polynomial.Chebyshev.T_add_two]
      simp only [Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.ofNat_comp, Nat.cast_ofNat,
        Polynomial.X_comp]
      rw [← hcast1, ih (k + 1) (by omega), ih k (by omega)]
      have hpow1 : (-1 : ℝ) ^ (k + 2) = (-1 : ℝ) ^ k := by rw [pow_add]; ring
      have hpow2 : -((-1 : ℝ) ^ (k + 1)) = (-1 : ℝ) ^ k := by rw [pow_succ]; ring
      rw [hpow1]
      have hmul : (2 : Polynomial ℝ) * (-Polynomial.X) *
            (Polynomial.C ((-1 : ℝ) ^ (k + 1)) * Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)) =
          Polynomial.C ((-1 : ℝ) ^ k) *
            ((2 : Polynomial ℝ) * Polynomial.X * Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)) := by
        have : -Polynomial.C ((-1 : ℝ) ^ (k + 1)) = Polynomial.C ((-1 : ℝ) ^ k) := by
          rw [← map_neg, hpow2]
        rw [← this]
        ring
      rw [hmul, ← mul_sub]

theorem jacobiAngerEvenPoly_natDegree_le (τ : ℝ) (d : ℕ) :
    (jacobiAngerEvenPoly τ d).natDegree ≤ d := by
  unfold jacobiAngerEvenPoly
  refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
  split_ifs with he
  · refine le_trans Polynomial.natDegree_mul_le ?_
    simp only [Polynomial.natDegree_C, zero_add]
    exact le_trans (chebyshevT_natDegree_le k) (Finset.mem_Icc.mp hk).2
  · simp

theorem jacobiAngerOddPoly_natDegree_le (τ : ℝ) (d : ℕ) :
    (jacobiAngerOddPoly τ d).natDegree ≤ d := by
  unfold jacobiAngerOddPoly
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
  split_ifs with ho
  · refine le_trans Polynomial.natDegree_mul_le ?_
    simp only [Polynomial.natDegree_C, zero_add]
    exact le_trans (chebyshevT_natDegree_le k) (Finset.mem_Icc.mp hk).2
  · simp

theorem jacobiAngerEvenPoly_even (τ : ℝ) (d : ℕ) :
    (jacobiAngerEvenPoly τ d).comp (-Polynomial.X) = jacobiAngerEvenPoly τ d := by
  unfold jacobiAngerEvenPoly
  rw [Polynomial.add_comp, Polynomial.C_comp, Polynomial.sum_comp]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs with he
  · rw [Polynomial.mul_comp, Polynomial.C_comp, chebyshevT_comp_neg_X, he.neg_one_pow,
      map_one, one_mul]
  · simp

theorem jacobiAngerOddPoly_odd (τ : ℝ) (d : ℕ) :
    (jacobiAngerOddPoly τ d).comp (-Polynomial.X) = -jacobiAngerOddPoly τ d := by
  unfold jacobiAngerOddPoly
  rw [Polynomial.sum_comp, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs with ho
  · rw [Polynomial.mul_comp, Polynomial.C_comp, chebyshevT_comp_neg_X, ho.neg_one_pow,
      map_neg, map_one]
    ring
  · simp

theorem jacobiAngerEvenPoly_add_I_mul_oddPoly (τ : ℝ) (d : ℕ) (x : ℝ) :
    Complex.ofReal ((jacobiAngerEvenPoly τ d).eval x) +
        Complex.I * Complex.ofReal ((jacobiAngerOddPoly τ d).eval x) =
      jacobiAngerNegApprox τ d x := by
  rw [jacobiAngerNegApprox_eq]
  unfold jacobiAngerEvenPoly jacobiAngerOddPoly
  rw [Polynomial.eval_add, Polynomial.eval_C, ← Polynomial.coe_evalRingHom, map_sum, map_sum]
  simp only [Polynomial.coe_evalRingHom, Complex.ofReal_add, Complex.ofReal_sum, Finset.mul_sum]
  have h0 : Complex.ofReal (besselJReal 0 τ) = Complex.besselJ 0 τ := by
    simpa using ofReal_besselJReal 0 τ
  rw [h0, add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases Nat.even_or_odd k with he | ho
  · have hno : ¬Odd k := Nat.not_odd_iff_even.mpr he
    simp only [he, hno, ↓reduceIte, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_zero,
      Complex.ofReal_zero, mul_zero, add_zero, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one,
      chebyshevT_real_eval_eq_complex, ← ofReal_besselJReal]
    obtain ⟨m, rfl⟩ := he
    have hdiv : (m + m) / 2 = m := by omega
    rw [hdiv]
    have hpow : (-Complex.I) ^ (m + m) = (-1 : ℂ) ^ m := by
      rw [show m + m = 2 * m by omega, pow_mul]
      have hsq : (-Complex.I) ^ 2 = -1 := by simp [sq]
      rw [hsq]
    rw [hpow]
    ring
  · have hne : ¬Even k := Nat.not_even_iff_odd.mpr ho
    simp only [hne, ho, ↓reduceIte, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_zero,
      Complex.ofReal_zero, zero_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one,
      chebyshevT_real_eval_eq_complex, ← ofReal_besselJReal]
    obtain ⟨m, rfl⟩ := ho
    have hdiv : (2 * m + 1) / 2 = m := by omega
    rw [hdiv]
    have hpow : (-Complex.I) ^ (2 * m + 1) = Complex.I * (-1 : ℂ) ^ (m + 1) := by
      rw [pow_succ, pow_mul]
      have hsq : (-Complex.I) ^ 2 = -1 := by simp [sq]
      rw [hsq, pow_succ]
      ring
    rw [hpow]
    ring

/-- Rescaling lemma: if the degree-$d$ Jacobi--Anger polynomial approximates $e^{-i \tau x}$
within `< ε / 2` on $[-1, 1]$, then scaling by $(1 + \epsilon / 2)^{-1}$ yields real even/odd
polynomials $Q_{\mathrm{even}}, Q_{\mathrm{odd}}$ of degree $\le d$ satisfying
$Q_{\mathrm{even}}(x)^2 + Q_{\mathrm{odd}}(x)^2 \le 1$ and
$|e^{-i \tau x} - (Q_{\mathrm{even}}(x) + i Q_{\mathrm{odd}}(x))| < \epsilon$ uniformly on
$[-1, 1]$. -/
theorem exists_bounded_parity_poly_approx_of_err_lt_half {τ ε : ℝ} {d : ℕ}
    (hε0 : 0 < ε)
    (herr : ∀ x ∈ Icc (-1 : ℝ) 1,
      ‖Complex.exp (-Complex.I * τ * x) - jacobiAngerNegApprox τ d x‖ < ε / 2) :
    ∃ (pEven pOdd : Polynomial ℝ),
      pEven.natDegree ≤ d ∧
      pOdd.natDegree ≤ d ∧
      pEven.comp (-Polynomial.X) = pEven ∧
      pOdd.comp (-Polynomial.X) = -pOdd ∧
      (∀ x ∈ Icc (-1 : ℝ) 1, pEven.eval x ^ 2 + pOdd.eval x ^ 2 ≤ 1) ∧
      (∀ x ∈ Icc (-1 : ℝ) 1,
        ‖Complex.exp (-Complex.I * τ * x) -
            (Complex.ofReal (pEven.eval x) + Complex.I * Complex.ofReal (pOdd.eval x))‖ < ε) := by
  set s : ℝ := (1 + ε / 2)⁻¹
  have h1e_pos : 0 < 1 + ε / 2 := by linarith
  have hs_pos : 0 < s := inv_pos.mpr h1e_pos
  refine ⟨Polynomial.C s * jacobiAngerEvenPoly τ d, Polynomial.C s * jacobiAngerOddPoly τ d,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine le_trans Polynomial.natDegree_mul_le ?_
    simp only [Polynomial.natDegree_C, zero_add]
    exact jacobiAngerEvenPoly_natDegree_le τ d
  · refine le_trans Polynomial.natDegree_mul_le ?_
    simp only [Polynomial.natDegree_C, zero_add]
    exact jacobiAngerOddPoly_natDegree_le τ d
  · rw [Polynomial.mul_comp, Polynomial.C_comp, jacobiAngerEvenPoly_even]
  · rw [Polynomial.mul_comp, Polynomial.C_comp, jacobiAngerOddPoly_odd, mul_neg]
  · intro x hx
    set P : ℂ := jacobiAngerNegApprox τ d x
    have hP_eq : Complex.ofReal ((jacobiAngerEvenPoly τ d).eval x) +
        Complex.I * Complex.ofReal ((jacobiAngerOddPoly τ d).eval x) = P :=
      jacobiAngerEvenPoly_add_I_mul_oddPoly τ d x
    have hexp_norm : ‖Complex.exp (-Complex.I * (τ : ℂ) * (x : ℂ))‖ = 1 := by
      rw [show -Complex.I * (τ : ℂ) * (x : ℂ) = ((-(τ * x) : ℝ) : ℂ) * Complex.I
        by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    have hP_norm : ‖P‖ < 1 + ε / 2 := by
      have hsub := herr x hx
      have htri : ‖P‖ ≤ ‖Complex.exp (-Complex.I * (τ : ℂ) * (x : ℂ))‖ +
          ‖Complex.exp (-Complex.I * (τ : ℂ) * (x : ℂ)) - P‖ := by
        have : P = Complex.exp (-Complex.I * (τ : ℂ) * (x : ℂ)) -
            (Complex.exp (-Complex.I * (τ : ℂ) * (x : ℂ)) - P) := by ring
        calc
          ‖P‖ = ‖Complex.exp (-Complex.I * (τ : ℂ) * (x : ℂ)) -
              (Complex.exp (-Complex.I * (τ : ℂ) * (x : ℂ)) - P)‖ := by rw [← this]
          _ ≤ ‖Complex.exp (-Complex.I * (τ : ℂ) * (x : ℂ))‖ +
              ‖Complex.exp (-Complex.I * (τ : ℂ) * (x : ℂ)) - P‖ := norm_sub_le _ _
      linarith
    have hnorm_scaled : ‖(s : ℂ) * P‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
      have : s * (1 + ε / 2) = 1 := inv_mul_cancel₀ h1e_pos.ne'
      nlinarith
    have hsq : ((Polynomial.C s * jacobiAngerEvenPoly τ d).eval x) ^ 2 +
        ((Polynomial.C s * jacobiAngerOddPoly τ d).eval x) ^ 2 = ‖(s : ℂ) * P‖ ^ 2 := by
      have hZ : (s : ℂ) * P =
          Complex.ofReal ((Polynomial.C s * jacobiAngerEvenPoly τ d).eval x) +
            Complex.I * Complex.ofReal ((Polynomial.C s * jacobiAngerOddPoly τ d).eval x) := by
        rw [← hP_eq]
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Complex.ofReal_mul]
        ring
      rw [hZ, Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero,
        one_mul, zero_add]
      ring
    rw [hsq]
    nlinarith [norm_nonneg ((s : ℂ) * P)]
  · intro x hx
    set E : ℂ := Complex.exp (-Complex.I * (τ : ℂ) * (x : ℂ))
    set P : ℂ := jacobiAngerNegApprox τ d x
    have hP_eq : Complex.ofReal ((Polynomial.C s * jacobiAngerEvenPoly τ d).eval x) +
        Complex.I * Complex.ofReal ((Polynomial.C s * jacobiAngerOddPoly τ d).eval x) =
        (s : ℂ) * P := by
      dsimp only [P]
      rw [← jacobiAngerEvenPoly_add_I_mul_oddPoly τ d x]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Complex.ofReal_mul]
      ring
    rw [hP_eq]
    have hdecomp : E - (s : ℂ) * P = ((1 - s : ℝ) : ℂ) * E + (s : ℂ) * (E - P) := by
      push_cast; ring
    have hE_norm : ‖E‖ = 1 := by
      dsimp only [E]
      rw [show -Complex.I * (τ : ℂ) * (x : ℂ) = ((-(τ * x) : ℝ) : ℂ) * Complex.I
        by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    have hs_lt1 : s < 1 := by
      dsimp only [s]
      rw [inv_lt_one_iff₀]
      right; linarith
    have h1ms_nn : 0 ≤ 1 - s := by linarith
    have htri : ‖E - (s : ℂ) * P‖ ≤ (1 - s) + s * ‖E - P‖ := by
      rw [hdecomp]
      refine le_trans (norm_add_le _ _) ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg h1ms_nn, Real.norm_of_nonneg hs_pos.le, hE_norm, mul_one]
    have hlt : (1 - s) + s * ‖E - P‖ < (1 - s) + s * (ε / 2) := by
      have := herr x hx
      nlinarith
    have hsum_eq : (1 - s) + s * (ε / 2) = ε / (1 + ε / 2) := by
      dsimp only [s]
      field_simp [h1e_pos.ne']
      ring
    have hfinal : ε / (1 + ε / 2) < ε := by
      rw [div_lt_iff₀ h1e_pos]
      nlinarith
    linarith

/-- Rescaled bounded parity polynomials of degree $\le d_{\mathrm{Kapteyn}}(\tau, \epsilon)$
approximating $e^{-i \tau x}$ within `< ε` on $[-1, 1]$. -/
theorem exists_bounded_parity_poly_kapteyn {τ ε : ℝ}
    (hτ : 0 < τ) (hε0 : 0 < ε) (hε : ε < 1 / 2) :
    ∃ (pEven pOdd : Polynomial ℝ),
      pEven.natDegree ≤ kapteynDegree τ ε ∧
      pOdd.natDegree ≤ kapteynDegree τ ε ∧
      pEven.comp (-Polynomial.X) = pEven ∧
      pOdd.comp (-Polynomial.X) = -pOdd ∧
      (∀ x ∈ Icc (-1 : ℝ) 1, pEven.eval x ^ 2 + pOdd.eval x ^ 2 ≤ 1) ∧
      (∀ x ∈ Icc (-1 : ℝ) 1,
        ‖Complex.exp (-Complex.I * τ * x) -
            (Complex.ofReal (pEven.eval x) + Complex.I * Complex.ofReal (pOdd.eval x))‖ < ε) :=
  exists_bounded_parity_poly_approx_of_err_lt_half hε0
    (fun _ hx => jacobiAngerNegApprox_err_lt_half_kapteyn hτ hε0 hε hx)

/-- Rescaled bounded parity polynomials of degree $\le d_{\mathrm{Watson}}(\tau, \epsilon)$
approximating $e^{-i \tau x}$ within `< ε` on $[-1, 1]$ under `1 < thetaLoArg τ ε`. -/
theorem exists_bounded_parity_poly_watson {τ ε : ℝ}
    (hτ : 0 < τ) (hε0 : 0 < ε) (hε : ε < 1 / 2) (hdom : 1 < thetaLoArg τ ε) :
    ∃ (pEven pOdd : Polynomial ℝ),
      pEven.natDegree ≤ watsonDegree τ ε ∧
      pOdd.natDegree ≤ watsonDegree τ ε ∧
      pEven.comp (-Polynomial.X) = pEven ∧
      pOdd.comp (-Polynomial.X) = -pOdd ∧
      (∀ x ∈ Icc (-1 : ℝ) 1, pEven.eval x ^ 2 + pOdd.eval x ^ 2 ≤ 1) ∧
      (∀ x ∈ Icc (-1 : ℝ) 1,
        ‖Complex.exp (-Complex.I * τ * x) -
            (Complex.ofReal (pEven.eval x) + Complex.I * Complex.ofReal (pOdd.eval x))‖ < ε) :=
  exists_bounded_parity_poly_approx_of_err_lt_half hε0
    (fun _ hx => jacobiAngerNegApprox_err_lt_half_watson hτ hε0 hε hdom hx)

end Papers.arxiv_2608_02734
