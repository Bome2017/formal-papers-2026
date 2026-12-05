module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Loris Arnold, "Uniform Kreiss boundedness
   does not imply strong Cesàro boundedness", arXiv:2609.29679v1,
   https://arxiv.org/abs/2609.29679v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Fintype.BigOperators

/-!
# Lacunary Variation Bound for Shifted Exponential Cesàro Kernels

This module formalizes the uniform variation bound along lacunary phase sequences for the shifted
exponential Cesàro kernel
$$F_m(x) = \frac{1}{m} \sum_{k=1}^m e^{i k x}$$
in Lean with standard Lean axioms. Given a lacunarity ratio $0 < q < 1$, there exists a constant
$V_q > 0$ depending only on $q$ such that for all integers $m, N \ge 1$ and every strictly
decreasing sequence $0 < \theta_N < \dots < \theta_1 \le \pi / 4$ satisfying
$\theta_{j+1} \le q \theta_j$, the discrete variation
$\sum_{j=1}^{N-1} |F_m(\varphi + \theta_{j+1}) - F_m(\varphi + \theta_j)|$ is bounded by $V_q$
uniformly in $\varphi \in \mathbb{R}$.

## Main declarations

- `Papers.«arxiv-2609.29679».cesaroTrigKernel`: the shifted exponential Cesàro kernel $F_m(x)$.
- `Papers.«arxiv-2609.29679».cesaroTrigKernel_def`: definitional unfolding of `cesaroTrigKernel`.
- `Papers.«arxiv-2609.29679».cesaroTrigKernel_eq_sum_circleExp_pow` and
  `Papers.«arxiv-2609.29679».cesaroTrigKernel_eq_sum_cexp_pow`: power-sum representations via
  `Circle.exp` and `Complex.exp`.
- `Papers.«arxiv-2609.29679».norm_cesaroTrigKernel_le_one`: uniform unit bound
  $\|F_m(x)\| \le 1$.
- `Papers.«arxiv-2609.29679».cesaroTrigKernel_add_two_pi_int`: $2\pi\mathbb{Z}$-periodicity of
  $F_m$.
- `Papers.«arxiv-2609.29679».bddAbove_range_lacunary_variation`: boundedness guard for the supremum
  in $\varphi \in \mathbb{R}$.
- `Papers.«arxiv-2609.29679».exists_lacunary_variation_bound`: uniform lacunary variation bound
  expressed via `iSup` over $\varphi \in \mathbb{R}$.
- `Papers.«arxiv-2609.29679».exists_lacunary_variation_bound_pointwise`: pointwise version of the
  uniform lacunary variation bound.

## Source correspondence

- Shifted Cesàro kernel $F_m$ and uniform lacunary variation lemma: `\label{lem:lacunary-variation}`
  and `\label{eq:lacunary-variation}`.
- Averaged Dirichlet kernel $D_m$, size and derivative bounds, reciprocal lacunarity, separated and
  tail variation estimates, and phase-shift product reduction: Appendix A,
  `\label{eq:Dm-size}`–`\label{eq:Dm-variation}`.
-/

public section

namespace Papers.arxiv_2609_29679

/-! ### Shifted exponential Cesàro kernel and basic properties -/

/-- The shifted exponential Cesàro kernel $F_m(x) = m^{-1} \sum_{k=1}^m e^{i k x}$. -/
noncomputable def cesaroTrigKernel (m : ℕ) (x : ℝ) : ℂ :=
  (m : ℂ)⁻¹ * ∑ k ∈ Finset.Icc 1 m, Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))

/-- Definitional unfolding of `cesaroTrigKernel`. -/
theorem cesaroTrigKernel_def (m : ℕ) (x : ℝ) :
    cesaroTrigKernel m x =
      (m : ℂ)⁻¹ * ∑ k ∈ Finset.Icc 1 m, Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) := by
  rfl

/-- Representation of `cesaroTrigKernel` as an average of powers of `Complex.exp (I * x)`. -/
theorem cesaroTrigKernel_eq_sum_cexp_pow (m : ℕ) (x : ℝ) :
    cesaroTrigKernel m x =
      (m : ℂ)⁻¹ * ∑ k ∈ Finset.Icc 1 m, Complex.exp (Complex.I * (x : ℂ)) ^ k := by
  rw [cesaroTrigKernel_def]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Complex.exp_nat_mul]
  ring_nf

/-- Representation of `cesaroTrigKernel` as an average of powers of `Circle.exp x`. -/
theorem cesaroTrigKernel_eq_sum_circleExp_pow (m : ℕ) (x : ℝ) :
    cesaroTrigKernel m x =
      (m : ℂ)⁻¹ * ∑ k ∈ Finset.Icc 1 m, (Circle.exp x : ℂ) ^ k := by
  rw [cesaroTrigKernel_eq_sum_cexp_pow]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Circle.coe_exp, mul_comm (x : ℂ) Complex.I]

private lemma norm_exp_I_mul_nat_mul_ofReal (k : ℕ) (x : ℝ) :
    ‖Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))‖ = 1 := by
  have h : Complex.I * (k : ℂ) * (x : ℂ) = (((k : ℝ) * x : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-- For every $m \ge 1$ and $x \in \mathbb{R}$, the kernel `cesaroTrigKernel m x` has norm at
most $1$. -/
theorem norm_cesaroTrigKernel_le_one {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    ‖cesaroTrigKernel m x‖ ≤ 1 := by
  rw [cesaroTrigKernel_def, norm_mul, norm_inv, Complex.norm_natCast]
  have hsum : ‖∑ k ∈ Finset.Icc 1 m, Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))‖ ≤ (m : ℝ) := by
    calc
      ‖∑ k ∈ Finset.Icc 1 m, Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))‖
        ≤ ∑ k ∈ Finset.Icc 1 m, ‖Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))‖ :=
          norm_sum_le _ _
      _ = ∑ _k ∈ Finset.Icc 1 m, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun k _ ↦ norm_exp_I_mul_nat_mul_ofReal k x
      _ = m := by simp
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  calc
    (m : ℝ)⁻¹ * ‖∑ k ∈ Finset.Icc 1 m, Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))‖
      ≤ (m : ℝ)⁻¹ * m := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hm_pos.le)
    _ = 1 := inv_mul_cancel₀ hm_pos.ne'

private lemma norm_cesaroTrigKernel_le_one_all (m : ℕ) (x : ℝ) :
    ‖cesaroTrigKernel m x‖ ≤ 1 := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [cesaroTrigKernel]
  · exact norm_cesaroTrigKernel_le_one (Nat.one_le_iff_ne_zero.mpr hm) x

/-- The kernel `cesaroTrigKernel m` is periodic under integer multiples of $2\pi$. -/
theorem cesaroTrigKernel_add_two_pi_int (m : ℕ) (x : ℝ) (z : ℤ) :
    cesaroTrigKernel m (x + z * (2 * Real.pi)) = cesaroTrigKernel m x := by
  rw [cesaroTrigKernel_eq_sum_circleExp_pow, cesaroTrigKernel_eq_sum_circleExp_pow]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]

/-- The discrete variation of `cesaroTrigKernel m` along any finite tuple of shifts is bounded
above uniformly in $\varphi \in \mathbb{R}$. -/
theorem bddAbove_range_lacunary_variation (m N : ℕ) (θ : Fin N → ℝ) :
    BddAbove (Set.range fun φ : ℝ ↦ ∑ j : Fin (N - 1),
      ‖cesaroTrigKernel m (φ + θ ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩) -
        cesaroTrigKernel m (φ + θ ⟨j.1, lt_of_lt_of_le j.2 (Nat.sub_le N 1)⟩)‖) := by
  refine ⟨2 * (N - 1 : ℕ), ?_⟩
  rintro _ ⟨φ, rfl⟩
  calc
    ∑ j : Fin (N - 1),
        ‖cesaroTrigKernel m (φ + θ ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩) -
          cesaroTrigKernel m (φ + θ ⟨j.1, lt_of_lt_of_le j.2 (Nat.sub_le N 1)⟩)‖
      ≤ ∑ _j : Fin (N - 1), (2 : ℝ) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        calc
          ‖cesaroTrigKernel m (φ + θ ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩) -
              cesaroTrigKernel m (φ + θ ⟨j.1, lt_of_lt_of_le j.2 (Nat.sub_le N 1)⟩)‖
            ≤ ‖cesaroTrigKernel m (φ + θ ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩)‖ +
                ‖cesaroTrigKernel m (φ + θ ⟨j.1, lt_of_lt_of_le j.2 (Nat.sub_le N 1)⟩)‖ :=
              norm_sub_le _ _
          _ ≤ 1 + 1 := add_le_add (norm_cesaroTrigKernel_le_one_all _ _)
              (norm_cesaroTrigKernel_le_one_all _ _)
          _ = 2 := by norm_num
    _ = 2 * (N - 1 : ℕ) := by simp [mul_comm]

/-! ### Averaged Dirichlet kernel `D_m` and analytic estimates -/

private noncomputable def dirichletAvgKernel (m : ℕ) (x : ℝ) : ℂ :=
  (m : ℂ)⁻¹ * ∑ k ∈ Finset.range m, Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))

private lemma cesaroTrigKernel_eq_exp_mul_dirichletAvgKernel (m : ℕ) (x : ℝ) :
    cesaroTrigKernel m x = Complex.exp (Complex.I * (x : ℂ)) * dirichletAvgKernel m x := by
  rw [cesaroTrigKernel_def, dirichletAvgKernel, ← mul_left_comm]
  congr 1
  rw [Finset.mul_sum, ← Finset.Ico_add_one_right_eq_Icc, ← Nat.Ico_zero_eq_range]
  have hshift := Finset.sum_Ico_add'
    (fun k : ℕ ↦ Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) 0 m 1
  rw [zero_add] at hshift
  rw [← hshift]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma dirichletAvgKernel_eq_sum_circleExp_pow (m : ℕ) (x : ℝ) :
    dirichletAvgKernel m x =
      (m : ℂ)⁻¹ * ∑ k ∈ Finset.range m, (Circle.exp x : ℂ) ^ k := by
  rw [dirichletAvgKernel]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Circle.coe_exp, ← Complex.exp_nat_mul]
  congr 1
  ring

private lemma dirichletAvgKernel_add_two_pi_int (m : ℕ) (x : ℝ) (z : ℤ) :
    dirichletAvgKernel m (x + z * (2 * Real.pi)) = dirichletAvgKernel m x := by
  rw [dirichletAvgKernel_eq_sum_circleExp_pow, dirichletAvgKernel_eq_sum_circleExp_pow]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]

private lemma dirichletAvgKernel_sub_two_pi (m : ℕ) (x : ℝ) :
    dirichletAvgKernel m (x - 2 * Real.pi) = dirichletAvgKernel m x := by
  have h : x - 2 * Real.pi = x + (-1 : ℤ) * (2 * Real.pi) := by push_cast; ring
  rw [h, dirichletAvgKernel_add_two_pi_int]

private lemma norm_dirichletAvgKernel_le_one {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    ‖dirichletAvgKernel m x‖ ≤ 1 := by
  have h := norm_cesaroTrigKernel_le_one hm x
  rwa [cesaroTrigKernel_eq_exp_mul_dirichletAvgKernel, norm_mul,
    show Complex.I * (x : ℂ) = (x : ℂ) * Complex.I by ring,
    Complex.norm_exp_ofReal_mul_I, one_mul] at h

private lemma norm_dirichletAvgKernel_sub_le_two {m : ℕ} (hm : 1 ≤ m) (x y : ℝ) :
    ‖dirichletAvgKernel m x - dirichletAvgKernel m y‖ ≤ 2 := by
  calc
    ‖dirichletAvgKernel m x - dirichletAvgKernel m y‖
      ≤ ‖dirichletAvgKernel m x‖ + ‖dirichletAvgKernel m y‖ := norm_sub_le _ _
    _ ≤ 1 + 1 := add_le_add (norm_dirichletAvgKernel_le_one hm x)
        (norm_dirichletAvgKernel_le_one hm y)
    _ = 2 := by norm_num

private lemma two_div_pi_mul_abs_le_norm_one_sub_exp {x : ℝ} (hx : |x| ≤ Real.pi) :
    2 / Real.pi * |x| ≤ ‖(1 : ℂ) - Complex.exp (Complex.I * (x : ℂ))‖ := by
  have h0 : 0 ≤ |x| / 2 := div_nonneg (abs_nonneg x) zero_le_two
  have hpi : |x| / 2 ≤ Real.pi / 2 := div_le_div_of_nonneg_right hx zero_le_two
  have hnorm : ‖(1 : ℂ) - Complex.exp (Complex.I * (x : ℂ))‖ = 2 * Real.sin (|x| / 2) := by
    rw [norm_sub_rev, Complex.norm_exp_I_mul_ofReal_sub_one]
    simp only [norm_mul, RCLike.norm_ofNat, Real.norm_eq_abs]
    congr 1
    have hsin_nonneg : 0 ≤ Real.sin (|x| / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos])
    rcases le_total 0 x with hx0 | hx0
    · have hpos : x / 2 = |x| / 2 := by rw [abs_of_nonneg hx0]
      rw [hpos, abs_of_nonneg hsin_nonneg]
    · have hneg : x / 2 = -(|x| / 2) := by rw [abs_of_nonpos hx0]; ring
      rw [hneg, Real.sin_neg, abs_neg, abs_of_nonneg hsin_nonneg]
  rw [hnorm]
  have hsin := Real.mul_le_sin h0 hpi
  linarith

private lemma exp_I_mul_ne_one {x : ℝ} (hx0 : 0 < |x|) (hxpi : |x| ≤ Real.pi) :
    Complex.exp (Complex.I * (x : ℂ)) ≠ 1 := by
  intro heq
  have hnorm : ‖(1 : ℂ) - Complex.exp (Complex.I * (x : ℂ))‖ = 0 := by simp [heq]
  have hle := two_div_pi_mul_abs_le_norm_one_sub_exp hxpi
  rw [hnorm] at hle
  have hpos : 0 < 2 / Real.pi * |x| := mul_pos (div_pos zero_lt_two Real.pi_pos) hx0
  linarith

private lemma dirichletAvgKernel_eq_quot {m : ℕ} {x : ℝ}
    (hx0 : 0 < |x|) (hxpi : |x| ≤ Real.pi) :
    dirichletAvgKernel m x =
      (1 - Complex.exp (Complex.I * (m : ℂ) * (x : ℂ))) /
        ((m : ℂ) * (1 - Complex.exp (Complex.I * (x : ℂ)))) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp [dirichletAvgKernel]
  have hexp_ne : Complex.exp (Complex.I * (x : ℂ)) ≠ 1 := exp_I_mul_ne_one hx0 hxpi
  have hsub_ne : (1 : ℂ) - Complex.exp (Complex.I * (x : ℂ)) ≠ 0 := sub_ne_zero.mpr hexp_ne.symm
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
  rw [dirichletAvgKernel]
  have hsum : ∑ k ∈ Finset.range m, Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) =
      ∑ k ∈ Finset.range m, Complex.exp (Complex.I * (x : ℂ)) ^ k := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  rw [hsum, geom_sum_eq hexp_ne m]
  have hpow : Complex.exp (Complex.I * (x : ℂ)) ^ m =
      Complex.exp (Complex.I * (m : ℂ) * (x : ℂ)) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  rw [hpow]
  field_simp [hm_ne, hsub_ne, sub_ne_zero.mpr hexp_ne]
  ring

private lemma norm_dirichletAvgKernel_le_pi_div {m : ℕ} (hm : 1 ≤ m) {x : ℝ}
    (hx0 : 0 < |x|) (hxpi : |x| ≤ Real.pi) :
    ‖dirichletAvgKernel m x‖ ≤ Real.pi / ((m : ℝ) * |x|) := by
  rw [dirichletAvgKernel_eq_quot hx0 hxpi, norm_div, norm_mul, Complex.norm_natCast]
  have hnum : ‖(1 : ℂ) - Complex.exp (Complex.I * (m : ℂ) * (x : ℂ))‖ ≤ 2 := by
    calc
      ‖(1 : ℂ) - Complex.exp (Complex.I * (m : ℂ) * (x : ℂ))‖
        ≤ ‖(1 : ℂ)‖ + ‖Complex.exp (Complex.I * (m : ℂ) * (x : ℂ))‖ := norm_sub_le _ _
      _ = 1 + 1 := by rw [norm_one, norm_exp_I_mul_nat_mul_ofReal]
      _ = 2 := by norm_num
  have hden := two_div_pi_mul_abs_le_norm_one_sub_exp hxpi
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hd_pos : 0 < 2 / Real.pi * |x| := mul_pos (div_pos zero_lt_two hpi_pos) hx0
  calc
    ‖(1 : ℂ) - Complex.exp (Complex.I * (m : ℂ) * (x : ℂ))‖ /
        ((m : ℝ) * ‖(1 : ℂ) - Complex.exp (Complex.I * (x : ℂ))‖)
      ≤ 2 / ((m : ℝ) * (2 / Real.pi * |x|)) := by
        refine div_le_div₀ zero_le_two hnum (mul_pos hm_pos hd_pos) ?_
        exact mul_le_mul_of_nonneg_left hden hm_pos.le
    _ = Real.pi / ((m : ℝ) * |x|) := by
        field_simp [hm_pos.ne', hx0.ne', hpi_pos.ne']

/-! ### Derivatives of `D_m` -/

private lemma hasDerivAt_exp_I_mul_const (c x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * (c : ℂ) * (t : ℂ)))
      (Complex.I * (c : ℂ) * Complex.exp (Complex.I * (c : ℂ) * (x : ℂ))) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ Complex.I * (c : ℂ) * (t : ℂ)) (Complex.I * (c : ℂ)) x := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 x := by
      simpa using HasDerivAt.ofReal_comp (hasDerivAt_id x)
    simpa using h1.const_mul (Complex.I * (c : ℂ))
  simpa [mul_comm, mul_left_comm, mul_assoc] using hlin.cexp

private lemma hasDerivAt_dirichletAvgKernel (m : ℕ) (x : ℝ) :
    HasDerivAt (dirichletAvgKernel m)
      ((m : ℂ)⁻¹ * ∑ k ∈ Finset.range m,
        Complex.I * (k : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) x := by
  unfold dirichletAvgKernel
  refine HasDerivAt.const_mul (m : ℂ)⁻¹ ?_
  exact HasDerivAt.fun_sum fun k (_ : k ∈ Finset.range m) ↦
    hasDerivAt_exp_I_mul_const (k : ℝ) x

private lemma differentiable_dirichletAvgKernel (m : ℕ) :
    Differentiable ℝ (dirichletAvgKernel m) :=
  fun x ↦ (hasDerivAt_dirichletAvgKernel m x).differentiableAt

private lemma norm_deriv_dirichletAvgKernel_le_half_mul {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    ‖deriv (dirichletAvgKernel m) x‖ ≤ (m : ℝ) / 2 := by
  rw [(hasDerivAt_dirichletAvgKernel m x).deriv, norm_mul, norm_inv, Complex.norm_natCast]
  have hsum :
      ‖∑ k ∈ Finset.range m,
          Complex.I * (k : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))‖ ≤
        (m : ℝ) * ((m : ℝ) - 1) / 2 := by
    calc
      ‖∑ k ∈ Finset.range m,
          Complex.I * (k : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))‖
        ≤ ∑ k ∈ Finset.range m,
            ‖Complex.I * (k : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))‖ :=
          norm_sum_le _ _
      _ = ∑ k ∈ Finset.range m, (k : ℝ) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_natCast,
            norm_exp_I_mul_nat_mul_ofReal, mul_one]
      _ = ((∑ k ∈ Finset.range m, k : ℕ) : ℝ) := by push_cast; rfl
      _ = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
          have hg := Finset.sum_range_id_mul_two m
          have hgr : ((∑ k ∈ Finset.range m, k : ℕ) : ℝ) * 2 =
              (m : ℝ) * ((m : ℝ) - 1) := by
            have hsub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
              simpa using (Nat.cast_sub hm : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - (1 : ℕ))
            calc
              ((∑ k ∈ Finset.range m, k : ℕ) : ℝ) * 2
                = (((∑ k ∈ Finset.range m, k) * 2 : ℕ) : ℝ) := by push_cast; rfl
              _ = ((m * (m - 1) : ℕ) : ℝ) := by rw [hg]
              _ = (m : ℝ) * ((m - 1 : ℕ) : ℝ) := by push_cast; rfl
              _ = (m : ℝ) * ((m : ℝ) - 1) := by rw [hsub]
          linarith
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  calc
    (m : ℝ)⁻¹ * ‖∑ k ∈ Finset.range m,
        Complex.I * (k : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))‖
      ≤ (m : ℝ)⁻¹ * ((m : ℝ) * ((m : ℝ) - 1) / 2) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hm_pos.le)
    _ = ((m : ℝ) - 1) / 2 := by field_simp [hm_pos.ne']
    _ ≤ (m : ℝ) / 2 := by linarith

private lemma norm_deriv_dirichletAvgKernel_le_quot {m : ℕ} (hm : 1 ≤ m) {x : ℝ}
    (hx0 : 0 < |x|) (hxpi : |x| ≤ Real.pi) :
    ‖deriv (dirichletAvgKernel m) x‖ ≤
      Real.pi / (2 * |x|) + Real.pi ^ 2 / (2 * (m : ℝ) * |x| ^ 2) := by
  have hexp_ne : Complex.exp (Complex.I * (x : ℂ)) ≠ 1 := exp_I_mul_ne_one hx0 hxpi
  have hsub_ne : (1 : ℂ) - Complex.exp (Complex.I * (x : ℂ)) ≠ 0 := sub_ne_zero.mpr hexp_ne.symm
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let u : ℝ → ℂ := fun t ↦ 1 - Complex.exp (Complex.I * (t : ℂ))
  let v : ℝ → ℂ := fun t ↦ (m : ℂ)⁻¹ * (1 - Complex.exp (Complex.I * (m : ℂ) * (t : ℂ)))
  have hu : HasDerivAt u (-Complex.I * Complex.exp (Complex.I * (x : ℂ))) x := by
    have h1 := hasDerivAt_exp_I_mul_const 1 x
    simp only [Complex.ofReal_one, mul_one] at h1
    simpa [u, neg_mul] using (hasDerivAt_const x (1 : ℂ)).fun_sub h1
  have hv : HasDerivAt v
      (-(m : ℂ)⁻¹ * (Complex.I * (m : ℂ) * Complex.exp (Complex.I * (m : ℂ) * (x : ℂ)))) x := by
    have hm1 := (hasDerivAt_const x (1 : ℂ)).fun_sub (hasDerivAt_exp_I_mul_const (m : ℝ) x)
    simpa [v, neg_mul, mul_assoc] using hm1.const_mul (m : ℂ)⁻¹
  have hv_simp : -(m : ℂ)⁻¹ * (Complex.I * (m : ℂ) * Complex.exp (Complex.I * (m : ℂ) * (x : ℂ))) =
      -Complex.I * Complex.exp (Complex.I * (m : ℂ) * (x : ℂ)) := by
    field_simp [hm_ne]
  rw [hv_simp] at hv
  have hprod_eq : ∀ t : ℝ, u t * dirichletAvgKernel m t = v t := by
    intro t
    simp only [u, v, dirichletAvgKernel]
    rw [← mul_left_comm, ← sub_eq_zero]
    have hsum : ∑ k ∈ Finset.range m, Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) =
        ∑ k ∈ Finset.range m, Complex.exp (Complex.I * (t : ℂ)) ^ k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Complex.exp_nat_mul]
      congr 1
      ring
    have hpow : Complex.exp (Complex.I * (t : ℂ)) ^ m =
        Complex.exp (Complex.I * (m : ℂ) * (t : ℂ)) := by
      rw [← Complex.exp_nat_mul]
      congr 1
      ring
    rw [hsum, ← hpow]
    have hgeom := mul_neg_geom_sum (Complex.exp (Complex.I * (t : ℂ))) m
    calc
      (m : ℂ)⁻¹ * ((1 - Complex.exp (Complex.I * (t : ℂ))) *
          ∑ k ∈ Finset.range m, Complex.exp (Complex.I * (t : ℂ)) ^ k) -
          (m : ℂ)⁻¹ * (1 - Complex.exp (Complex.I * (t : ℂ)) ^ m)
        = (m : ℂ)⁻¹ * (((1 - Complex.exp (Complex.I * (t : ℂ))) *
            ∑ k ∈ Finset.range m, Complex.exp (Complex.I * (t : ℂ)) ^ k) -
            (1 - Complex.exp (Complex.I * (t : ℂ)) ^ m)) := by ring
      _ = 0 := by rw [hgeom, sub_self, mul_zero]
  have hdD : HasDerivAt (dirichletAvgKernel m) (deriv (dirichletAvgKernel m) x) x :=
    (differentiable_dirichletAvgKernel m x).hasDerivAt
  have hprod_deriv : HasDerivAt (fun t ↦ u t * dirichletAvgKernel m t)
      ((-Complex.I * Complex.exp (Complex.I * (x : ℂ))) * dirichletAvgKernel m x +
        u x * deriv (dirichletAvgKernel m) x) x :=
    hu.mul hdD
  have hv' : HasDerivAt (fun t ↦ u t * dirichletAvgKernel m t)
      (-Complex.I * Complex.exp (Complex.I * (m : ℂ) * (x : ℂ))) x := by
    simpa [funext hprod_eq] using hv
  have heq_deriv := hprod_deriv.unique hv'
  have hux_ne : u x ≠ 0 := hsub_ne
  have hderiv_formula :
      deriv (dirichletAvgKernel m) x =
        (-Complex.I * Complex.exp (Complex.I * (m : ℂ) * (x : ℂ)) -
          (-Complex.I * Complex.exp (Complex.I * (x : ℂ))) * dirichletAvgKernel m x) / u x := by
    apply eq_div_of_mul_eq hux_ne
    rw [mul_comm, ← eq_sub_iff_add_eq'.mpr heq_deriv]
  rw [hderiv_formula, norm_div]
  have hnum_le :
      ‖-Complex.I * Complex.exp (Complex.I * (m : ℂ) * (x : ℂ)) -
          (-Complex.I * Complex.exp (Complex.I * (x : ℂ))) * dirichletAvgKernel m x‖ ≤
        1 + Real.pi / ((m : ℝ) * |x|) := by
    calc
      ‖-Complex.I * Complex.exp (Complex.I * (m : ℂ) * (x : ℂ)) -
          (-Complex.I * Complex.exp (Complex.I * (x : ℂ))) * dirichletAvgKernel m x‖
        ≤ ‖-Complex.I * Complex.exp (Complex.I * (m : ℂ) * (x : ℂ))‖ +
            ‖(-Complex.I * Complex.exp (Complex.I * (x : ℂ))) * dirichletAvgKernel m x‖ :=
          norm_sub_le _ _
      _ = 1 + ‖dirichletAvgKernel m x‖ := by
          rw [norm_mul, norm_neg, Complex.norm_I, one_mul, norm_exp_I_mul_nat_mul_ofReal,
            norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul,
            show Complex.I * (x : ℂ) = (x : ℂ) * Complex.I by ring,
            Complex.norm_exp_ofReal_mul_I, one_mul]
      _ ≤ 1 + Real.pi / ((m : ℝ) * |x|) :=
          add_le_add_right (norm_dirichletAvgKernel_le_pi_div hm hx0 hxpi) 1
  have hden := two_div_pi_mul_abs_le_norm_one_sub_exp hxpi
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hd_pos : 0 < 2 / Real.pi * |x| := mul_pos (div_pos zero_lt_two hpi_pos) hx0
  have hnum_nonneg : 0 ≤ 1 + Real.pi / ((m : ℝ) * |x|) := by positivity
  calc
    ‖-Complex.I * Complex.exp (Complex.I * (m : ℂ) * (x : ℂ)) -
        (-Complex.I * Complex.exp (Complex.I * (x : ℂ))) * dirichletAvgKernel m x‖ / ‖u x‖
      ≤ (1 + Real.pi / ((m : ℝ) * |x|)) / (2 / Real.pi * |x|) :=
        div_le_div₀ hnum_nonneg hnum_le hd_pos hden
    _ = Real.pi / (2 * |x|) + Real.pi ^ 2 / (2 * (m : ℝ) * |x| ^ 2) := by
        field_simp [hm_pos.ne', hx0.ne', hpi_pos.ne']

private lemma norm_deriv_dirichletAvgKernel_le_const_div {m : ℕ} (hm : 1 ≤ m) {x : ℝ}
    (hx0 : 0 < |x|) (hxpi : |x| ≤ Real.pi) (hmx : 1 ≤ (m : ℝ) * |x|) :
    ‖deriv (dirichletAvgKernel m) x‖ ≤ (Real.pi + Real.pi ^ 2) / (2 * |x|) := by
  have h1 := norm_deriv_dirichletAvgKernel_le_quot hm hx0 hxpi
  have h2 : Real.pi ^ 2 / (2 * (m : ℝ) * |x| ^ 2) ≤ Real.pi ^ 2 / (2 * |x|) := by
    refine div_le_div_of_nonneg_left (sq_nonneg Real.pi) (mul_pos zero_lt_two hx0) ?_
    calc
      2 * |x| = 2 * |x| * 1 := by ring
      _ ≤ 2 * |x| * ((m : ℝ) * |x|) :=
          mul_le_mul_of_nonneg_left hmx (mul_nonneg zero_le_two hx0.le)
      _ = 2 * (m : ℝ) * |x| ^ 2 := by ring
  calc
    ‖deriv (dirichletAvgKernel m) x‖
      ≤ Real.pi / (2 * |x|) + Real.pi ^ 2 / (2 * (m : ℝ) * |x| ^ 2) := h1
    _ ≤ Real.pi / (2 * |x|) + Real.pi ^ 2 / (2 * |x|) := add_le_add_right h2 _
    _ = (Real.pi + Real.pi ^ 2) / (2 * |x|) := by ring

/-! ### Mean-value Lipschitz and logarithmic variation bounds for `D_m` -/

private lemma norm_dirichletAvgKernel_sub_le_half_mul {m : ℕ} (hm : 1 ≤ m) {x y : ℝ}
    (hxy : x ≤ y) :
    ‖dirichletAvgKernel m y - dirichletAvgKernel m x‖ ≤ (m : ℝ) / 2 * (y - x) := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
    (fun z _ ↦ differentiable_dirichletAvgKernel m z)
    (fun z _ ↦ norm_deriv_dirichletAvgKernel_le_half_mul hm z)
    (convex_Icc x y) (Set.left_mem_Icc.mpr hxy) (Set.right_mem_Icc.mpr hxy)
  rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hxy)] at h

private lemma norm_dirichletAvgKernel_sub_neg_le_log {m : ℕ} (hm : 1 ≤ m) {c u v : ℝ}
    (hcpi : c ≤ Real.pi) (hu0 : 0 ≤ u) (huv : u ≤ v) (hvc : v < c)
    (hmv : 1 ≤ (m : ℝ) * (c - v)) :
    ‖dirichletAvgKernel m (u - c) - dirichletAvgKernel m (v - c)‖ ≤
      (Real.pi + Real.pi ^ 2) / 2 * (Real.log (c - u) - Real.log (c - v)) := by
  set C₀ : ℝ := (Real.pi + Real.pi ^ 2) / 2
  let f : ℝ → ℂ := fun t ↦ dirichletAvgKernel m (v - t - c)
  let B : ℝ → ℝ := fun t ↦ C₀ * (Real.log (c - v + t) - Real.log (c - v))
  let B' : ℝ → ℝ := fun t ↦ C₀ * (c - v + t)⁻¹
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (-deriv (dirichletAvgKernel m) (v - t - c)) t := by
    intro t
    have hlin : HasDerivAt (fun s : ℝ ↦ v - s - c) (-1) t :=
      ((hasDerivAt_id t).const_sub v).sub_const c
    have hd := (differentiable_dirichletAvgKernel m (v - t - c)).hasDerivAt.scomp t hlin
    rwa [neg_one_smul] at hd
  have hB_deriv : ∀ t ∈ Set.Icc (0 : ℝ) (v - u), HasDerivAt B (B' t) t := by
    intro t ht
    have hpos : 0 < c - v + t := by linarith [ht.1]
    have hlin : HasDerivAt (fun s : ℝ ↦ c - v + s) 1 t :=
      (hasDerivAt_id t).const_add (c - v)
    have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (c - v + s)) (c - v + t)⁻¹ t := by
      have hl := hlin.log hpos.ne'
      rwa [one_div] at hl
    exact (hlog.sub_const (Real.log (c - v))).const_mul C₀
  have hbound : ∀ t ∈ Set.Ico (0 : ℝ) (v - u),
      ‖-deriv (dirichletAvgKernel m) (v - t - c)‖ ≤ B' t := by
    intro t ht
    rw [norm_neg]
    have hneg : v - t - c < 0 := by linarith [ht.1]
    have habs : |v - t - c| = c - v + t := by
      rw [abs_of_neg hneg]
      ring
    have hx0 : 0 < |v - t - c| := by
      rw [habs]
      linarith [ht.1]
    have hxpi : |v - t - c| ≤ Real.pi := by
      rw [habs]
      linarith [ht.2]
    have hmx : 1 ≤ (m : ℝ) * |v - t - c| := by
      rw [habs]
      have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have hle : c - v ≤ c - v + t := by linarith [ht.1]
      exact hmv.trans (mul_le_mul_of_nonneg_left hle hm_nn)
    have hd := norm_deriv_dirichletAvgKernel_le_const_div hm hx0 hxpi hmx
    rw [habs] at hd
    calc
      ‖deriv (dirichletAvgKernel m) (v - t - c)‖
        ≤ (Real.pi + Real.pi ^ 2) / (2 * (c - v + t)) := hd
      _ = B' t := by
          simp only [B', C₀]
          rw [div_mul_eq_div_div, div_eq_mul_inv]
  have hf_cont : ContinuousOn f (Set.Icc 0 (v - u)) :=
    fun t _ ↦ (hf_deriv t).continuousAt.continuousWithinAt
  have hf_right : ∀ t ∈ Set.Ico (0 : ℝ) (v - u),
      HasDerivWithinAt f (-deriv (dirichletAvgKernel m) (v - t - c)) (Set.Ici t) t :=
    fun t _ ↦ (hf_deriv t).hasDerivWithinAt
  have hB_cont : ContinuousOn B (Set.Icc 0 (v - u)) :=
    fun t ht ↦ (hB_deriv t ht).continuousAt.continuousWithinAt
  have hB_right : ∀ t ∈ Set.Ico (0 : ℝ) (v - u), HasDerivWithinAt B (B' t) (Set.Ici t) t :=
    fun t ht ↦ (hB_deriv t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt
  let g : ℝ → ℂ := fun t ↦ f t - f 0
  have hg_cont : ContinuousOn g (Set.Icc 0 (v - u)) := hf_cont.sub continuousOn_const
  have hg_right : ∀ t ∈ Set.Ico (0 : ℝ) (v - u),
      HasDerivWithinAt g (-deriv (dirichletAvgKernel m) (v - t - c)) (Set.Ici t) t :=
    fun t ht ↦ by simpa [g] using (hf_right t ht).sub_const (f 0)
  have hg0 : ‖g 0‖ ≤ B 0 := by simp [g, B]
  have hmem : v - u ∈ Set.Icc (0 : ℝ) (v - u) := ⟨sub_nonneg.mpr huv, le_rfl⟩
  have hres := image_norm_le_of_norm_deriv_right_le_deriv_boundary'
    hg_cont hg_right hg0 hB_cont hB_right hbound hmem
  have harg1 : v - (v - u) - c = u - c := by ring
  have harg2 : v - 0 - c = v - c := by ring
  have harg3 : c - v + (v - u) = c - u := by ring
  simpa only [g, f, B, C₀, harg1, harg2, harg3] using hres

/-! ### Reciprocal lacunarity and block variation lemmas -/

private lemma sum_inv_lacunary_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {u : ℕ → ℝ}
    {r s : ℕ} (hrs : r ≤ s) (hpos : ∀ j, r ≤ j → j ≤ s → 0 < u j)
    (hlac : ∀ j, r ≤ j → j < s → u (j + 1) ≤ q * u j) :
    ∑ j ∈ Finset.Icc r s, (u j)⁻¹ ≤ (1 - q)⁻¹ * (u s)⁻¹ := by
  have hpow : ∀ j, r ≤ j → j ≤ s → u s ≤ q ^ (s - j) * u j := by
    intro j hrj hjs
    have hd : ∀ d, j + d ≤ s → u (j + d) ≤ q ^ d * u j := by
      intro d
      induction d with
      | zero =>
        intro _
        simp
      | succ d ih =>
        intro hjds
        have hstep := hlac (j + d) (by omega) (by omega)
        have hih := ih (by omega)
        calc
          u (j + (d + 1)) = u (j + d + 1) := rfl
          _ ≤ q * u (j + d) := hstep
          _ ≤ q * (q ^ d * u j) := mul_le_mul_of_nonneg_left hih hq0.le
          _ = q ^ (d + 1) * u j := by rw [pow_succ']; ring
    have h := hd (s - j) (by omega)
    rwa [Nat.add_sub_of_le hjs] at h
  have hus_pos : 0 < u s := hpos s hrs le_rfl
  calc
    ∑ j ∈ Finset.Icc r s, (u j)⁻¹
      ≤ ∑ j ∈ Finset.Icc r s, q ^ (s - j) * (u s)⁻¹ := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        rw [Finset.mem_Icc] at hj
        have huj_pos : 0 < u j := hpos j hj.1 hj.2
        have hp := hpow j hj.1 hj.2
        rw [inv_eq_one_div, inv_eq_one_div, div_le_iff₀ huj_pos]
        calc
          (1 : ℝ) = u s * (1 / u s) := (mul_one_div_cancel hus_pos.ne').symm
          _ ≤ (q ^ (s - j) * u j) * (1 / u s) :=
              mul_le_mul_of_nonneg_right hp (by positivity)
          _ = q ^ (s - j) * (1 / u s) * u j := by ring
    _ = (∑ j ∈ Finset.Icc r s, q ^ (s - j)) * (u s)⁻¹ := (Finset.sum_mul _ _ _).symm
    _ ≤ (1 - q)⁻¹ * (u s)⁻¹ := by
        refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hus_pos.le)
        obtain ⟨k, rfl⟩ : ∃ k, s = r + k := Nat.exists_eq_add_of_le hrs
        have hsum_eq : ∑ j ∈ Finset.Icc r (r + k), q ^ (r + k - j) =
            ∑ i ∈ Finset.range (k + 1), q ^ i := by
          rw [← Finset.Ico_add_one_right_eq_Icc]
          have h1 := Finset.sum_Ico_add (fun j ↦ q ^ (r + k - j)) 0 (k + 1) r
          have h0r : 0 + r = r := Nat.zero_add r
          have hkr : k + 1 + r = r + k + 1 := by omega
          rw [h0r, hkr] at h1
          rw [← h1, Nat.Ico_zero_eq_range]
          have h2 : ∑ x ∈ Finset.range (k + 1), q ^ (r + k - (r + x)) =
              ∑ x ∈ Finset.range (k + 1), q ^ (k - x) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [Nat.add_sub_add_left]
          rw [h2]
          simpa using Finset.sum_range_reflect (fun i ↦ q ^ i) (k + 1)
        rw [hsum_eq, geom_sum_eq hq1.ne (k + 1)]
        have h1q : 0 < 1 - q := sub_pos.mpr hq1
        have hqk : 0 ≤ q ^ (k + 1) := pow_nonneg hq0.le _
        have hident : (q ^ (k + 1) - 1) / (q - 1) = (1 - q ^ (k + 1)) / (1 - q) := by
          field_simp [sub_ne_zero.mpr hq1.ne, h1q.ne']
          ring
        rw [hident, inv_eq_one_div]
        exact div_le_div_of_nonneg_right (by linarith) h1q.le

private lemma dirichlet_norm_le_of_dist {m : ℕ} (hm : 1 ≤ m) {x b : ℝ} (hb0 : 0 < b)
    (hdist : ∃ z : ℤ, |x + z * (2 * Real.pi)| ≤ Real.pi ∧ b ≤ |x + z * (2 * Real.pi)|) :
    ‖dirichletAvgKernel m x‖ ≤ Real.pi / ((m : ℝ) * b) := by
  rcases hdist with ⟨z, hpi, hble⟩
  rw [← dirichletAvgKernel_add_two_pi_int m x z]
  have hx0 : 0 < |x + z * (2 * Real.pi)| := lt_of_lt_of_le hb0 hble
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  calc
    ‖dirichletAvgKernel m (x + z * (2 * Real.pi))‖
      ≤ Real.pi / ((m : ℝ) * |x + z * (2 * Real.pi)|) :=
        norm_dirichletAvgKernel_le_pi_div hm hx0 hpi
    _ ≤ Real.pi / ((m : ℝ) * b) := by
        refine div_le_div_of_nonneg_left Real.pi_pos.le (mul_pos hm_pos hb0) ?_
        exact mul_le_mul_of_nonneg_left hble hm_pos.le

private lemma separated_block_variation_large {m : ℕ} (hm : 1 ≤ m) {q a φ : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (ha : 0 < a) {u : ℕ → ℝ} {r s : ℕ} (hrs : r ≤ s)
    (hu_pos : ∀ j, r ≤ j → j ≤ s → 0 < u j)
    (hlac : ∀ j, r ≤ j → j < s → u (j + 1) ≤ q * u j)
    (hdist : ∀ j, r ≤ j → j ≤ s →
      ∃ z : ℤ, |φ + u j + z * (2 * Real.pi)| ≤ Real.pi ∧
        a * u j ≤ |φ + u j + z * (2 * Real.pi)|)
    (hlarge : (m : ℝ)⁻¹ ≤ u s) :
    ∑ j ∈ Finset.Ico r s,
      ‖dirichletAvgKernel m (φ + u (j + 1)) - dirichletAvgKernel m (φ + u j)‖ ≤
        2 * Real.pi / (a * (1 - q)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hterm : ∀ j, r ≤ j → j ≤ s →
      ‖dirichletAvgKernel m (φ + u j)‖ ≤ Real.pi / (a * (m : ℝ)) * (u j)⁻¹ := by
    intro j hrj hjs
    have huj : 0 < u j := hu_pos j hrj hjs
    have hd := dirichlet_norm_le_of_dist hm (mul_pos ha huj) (hdist j hrj hjs)
    calc
      ‖dirichletAvgKernel m (φ + u j)‖ ≤ Real.pi / ((m : ℝ) * (a * u j)) := hd
      _ = Real.pi / (a * (m : ℝ)) * (u j)⁻¹ := by
          field_simp [hm_pos.ne', ha.ne', huj.ne']
  calc
    ∑ j ∈ Finset.Ico r s,
        ‖dirichletAvgKernel m (φ + u (j + 1)) - dirichletAvgKernel m (φ + u j)‖
      ≤ ∑ j ∈ Finset.Ico r s,
          (Real.pi / (a * (m : ℝ)) * (u (j + 1))⁻¹ + Real.pi / (a * (m : ℝ)) * (u j)⁻¹) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        rw [Finset.mem_Ico] at hj
        calc
          ‖dirichletAvgKernel m (φ + u (j + 1)) - dirichletAvgKernel m (φ + u j)‖
            ≤ ‖dirichletAvgKernel m (φ + u (j + 1))‖ + ‖dirichletAvgKernel m (φ + u j)‖ :=
              norm_sub_le _ _
          _ ≤ Real.pi / (a * (m : ℝ)) * (u (j + 1))⁻¹ + Real.pi / (a * (m : ℝ)) * (u j)⁻¹ :=
              add_le_add (hterm (j + 1) (by omega) (by omega)) (hterm j hj.1 (by omega))
    _ = Real.pi / (a * (m : ℝ)) *
          (∑ j ∈ Finset.Ico r s, (u (j + 1))⁻¹ + ∑ j ∈ Finset.Ico r s, (u j)⁻¹) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← mul_add]
    _ ≤ Real.pi / (a * (m : ℝ)) * (2 * ∑ j ∈ Finset.Icc r s, (u j)⁻¹) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hsub1 : ∑ j ∈ Finset.Ico r s, (u (j + 1))⁻¹ ≤ ∑ j ∈ Finset.Icc r s, (u j)⁻¹ := by
          have hshift := Finset.sum_Ico_add' (fun j ↦ (u j)⁻¹) r s 1
          rw [hshift]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ ↦ by
            rw [Finset.mem_Icc] at *
            exact inv_nonneg.mpr (hu_pos i (by omega) (by omega)).le)
          intro i hi
          rw [Finset.mem_Ico] at hi
          rw [Finset.mem_Icc]
          omega
        have hsub2 : ∑ j ∈ Finset.Ico r s, (u j)⁻¹ ≤ ∑ j ∈ Finset.Icc r s, (u j)⁻¹ := by
          refine Finset.sum_le_sum_of_subset_of_nonneg Finset.Ico_subset_Icc_self ?_
          intro i hi _
          rw [Finset.mem_Icc] at hi
          exact inv_nonneg.mpr (hu_pos i hi.1 hi.2).le
        linarith
    _ ≤ Real.pi / (a * (m : ℝ)) * (2 * ((1 - q)⁻¹ * (u s)⁻¹)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul_of_nonneg_left (sum_inv_lacunary_le hq0 hq1 hrs hu_pos hlac) zero_le_two
    _ ≤ 2 * Real.pi / (a * (1 - q)) := by
        have hus_pos : 0 < u s := hu_pos s hrs le_rfl
        have hinv : (u s)⁻¹ ≤ m := by
          have h1 := inv_anti₀ (inv_pos.mpr hm_pos) hlarge
          rwa [inv_inv] at h1
        calc
          Real.pi / (a * (m : ℝ)) * (2 * ((1 - q)⁻¹ * (u s)⁻¹))
            ≤ Real.pi / (a * (m : ℝ)) * (2 * ((1 - q)⁻¹ * (m : ℝ))) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              refine mul_le_mul_of_nonneg_left ?_ zero_le_two
              exact mul_le_mul_of_nonneg_left hinv (inv_nonneg.mpr h1q.le)
          _ = 2 * Real.pi / (a * (1 - q)) := by
              field_simp [hm_pos.ne', ha.ne', h1q.ne']

private lemma sum_Ico_sub_rev {f : ℕ → ℝ} {r s : ℕ} (hrs : r ≤ s) :
    ∑ j ∈ Finset.Ico r s, (f j - f (j + 1)) = f r - f s := by
  have h := Finset.sum_Ico_sub (fun j ↦ -f j) hrs
  simp only [neg_sub_neg] at h
  linarith

private lemma separated_block_variation_small {m : ℕ} (hm : 1 ≤ m) {φ : ℝ} {u : ℕ → ℝ}
    {r s : ℕ} (hrs : r ≤ s) (hu_pos : ∀ j, r ≤ j → j ≤ s → 0 < u j)
    (hanti : ∀ j, r ≤ j → j < s → u (j + 1) ≤ u j)
    (hsmall : u r ≤ (m : ℝ)⁻¹) :
    ∑ j ∈ Finset.Ico r s,
      ‖dirichletAvgKernel m (φ + u (j + 1)) - dirichletAvgKernel m (φ + u j)‖ ≤ 1 / 2 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  calc
    ∑ j ∈ Finset.Ico r s,
        ‖dirichletAvgKernel m (φ + u (j + 1)) - dirichletAvgKernel m (φ + u j)‖
      ≤ ∑ j ∈ Finset.Ico r s, (m : ℝ) / 2 * (u j - u (j + 1)) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        rw [Finset.mem_Ico] at hj
        rw [norm_sub_rev]
        have hle : φ + u (j + 1) ≤ φ + u j := add_le_add_right (hanti j hj.1 hj.2) φ
        have hd := norm_dirichletAvgKernel_sub_le_half_mul hm hle
        simpa [add_sub_add_left_eq_sub] using hd
    _ = (m : ℝ) / 2 * ∑ j ∈ Finset.Ico r s, (u j - u (j + 1)) := (Finset.mul_sum _ _ _).symm
    _ = (m : ℝ) / 2 * (u r - u s) := by rw [sum_Ico_sub_rev hrs]
    _ ≤ (m : ℝ) / 2 * (m : ℝ)⁻¹ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hus : 0 < u s := hu_pos s hrs le_rfl
        linarith
    _ = 1 / 2 := by field_simp [hm_pos.ne']

private lemma separated_block_variation {m : ℕ} (hm : 1 ≤ m) {q a φ : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (ha : 0 < a) {u : ℕ → ℝ} {r s : ℕ} (hrs : r ≤ s)
    (hu_pos : ∀ j, r ≤ j → j ≤ s → 0 < u j)
    (hlac : ∀ j, r ≤ j → j < s → u (j + 1) ≤ q * u j)
    (hdist : ∀ j, r ≤ j → j ≤ s →
      ∃ z : ℤ, |φ + u j + z * (2 * Real.pi)| ≤ Real.pi ∧
        a * u j ≤ |φ + u j + z * (2 * Real.pi)|) :
    ∑ j ∈ Finset.Ico r s,
      ‖dirichletAvgKernel m (φ + u (j + 1)) - dirichletAvgKernel m (φ + u j)‖ ≤
        (5 : ℝ) / 2 + 2 * Real.pi / (a * (1 - q)) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hanti : ∀ j, r ≤ j → j < s → u (j + 1) ≤ u j := by
    intro j hrj hjs
    have huj : 0 < u j := hu_pos j hrj (by omega)
    calc
      u (j + 1) ≤ q * u j := hlac j hrj hjs
      _ ≤ 1 * u j := mul_le_mul_of_nonneg_right hq1.le huj.le
      _ = u j := one_mul _
  by_cases h_us : (m : ℝ)⁻¹ ≤ u s
  · have hb := separated_block_variation_large hm hq0 hq1 ha hrs hu_pos hlac hdist h_us
    linarith
  · by_cases h_ur : u r < (m : ℝ)⁻¹
    · have hb := separated_block_variation_small (φ := φ) hm hrs hu_pos hanti h_ur.le
      have hnonneg : 0 ≤ 2 * Real.pi / (a * (1 - q)) := by positivity
      linarith
    · push Not at h_us h_ur
      classical
      let S := (Finset.Icc r s).filter (fun j ↦ (m : ℝ)⁻¹ ≤ u j)
      have hrS : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hrs⟩, h_ur⟩
      let t := S.max' ⟨r, hrS⟩
      have htS : t ∈ S := Finset.max'_mem S ⟨r, hrS⟩
      have ht_mem : r ≤ t ∧ t ≤ s := Finset.mem_Icc.mp (Finset.mem_filter.mp htS).1
      have ht_ge : (m : ℝ)⁻¹ ≤ u t := (Finset.mem_filter.mp htS).2
      have hts_lt : t < s := by
        rcases eq_or_lt_of_le ht_mem.2 with heq | hlt
        · rw [heq] at ht_ge
          exact absurd ht_ge (not_le.mpr h_us)
        · exact hlt
      have ht1_lt : u (t + 1) < (m : ℝ)⁻¹ := by
        by_contra hge
        push Not at hge
        have ht1S : t + 1 ∈ S :=
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hge⟩
        have hle_max := Finset.le_max' S (t + 1) ht1S
        omega
      have hsplit1 := Finset.sum_Ico_consecutive
        (fun j ↦ ‖dirichletAvgKernel m (φ + u (j + 1)) - dirichletAvgKernel m (φ + u j)‖)
        ht_mem.1 (Nat.le_succ t)
      have hsplit2 := Finset.sum_Ico_consecutive
        (fun j ↦ ‖dirichletAvgKernel m (φ + u (j + 1)) - dirichletAvgKernel m (φ + u j)‖)
        (show r ≤ t + 1 by omega) (show t + 1 ≤ s by omega)
      have hmid : ∑ j ∈ Finset.Ico t (t + 1),
          ‖dirichletAvgKernel m (φ + u (j + 1)) - dirichletAvgKernel m (φ + u j)‖ ≤ 2 := by
        rw [Nat.Ico_succ_singleton, Finset.sum_singleton]
        exact norm_dirichletAvgKernel_sub_le_two hm _ _
      have hleft := separated_block_variation_large hm hq0 hq1 ha ht_mem.1
        (fun j hrj hjt ↦ hu_pos j hrj (hjt.trans ht_mem.2))
        (fun j hrj hjt ↦ hlac j hrj (lt_of_lt_of_le hjt ht_mem.2))
        (fun j hrj hjt ↦ hdist j hrj (hjt.trans ht_mem.2))
        ht_ge
      have hright := separated_block_variation_small (φ := φ) hm (show t + 1 ≤ s by omega)
        (fun j htj hjs ↦ hu_pos j (by omega) hjs)
        (fun j htj hjs ↦ hanti j (by omega) hjs)
        ht1_lt.le
      linarith

private lemma tail_block_variation {m : ℕ} (hm : 1 ≤ m) {q c : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hc0 : 0 < c) (hcpi : c ≤ Real.pi)
    {u : ℕ → ℝ} {r s : ℕ} (hrs : r ≤ s)
    (hu_pos : ∀ j, r ≤ j → j ≤ s → 0 < u j)
    (hanti : ∀ j, r ≤ j → j < s → u (j + 1) ≤ u j)
    (hur_le : u r ≤ q * c) :
    ∑ j ∈ Finset.Ico r s,
      ‖dirichletAvgKernel m (u (j + 1) - c) - dirichletAvgKernel m (u j - c)‖ ≤
        q / (2 * (1 - q)) + (Real.pi + Real.pi ^ 2) / 2 * Real.log (1 / (1 - q)) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hlog_nonneg : 0 ≤ Real.log (1 / (1 - q)) := by
    refine Real.log_nonneg ?_
    rw [le_div_iff₀ h1q]
    linarith
  have hrat_nonneg : 0 ≤ q / (2 * (1 - q)) := by positivity
  have hc0_const : 0 ≤ (Real.pi + Real.pi ^ 2) / 2 := by positivity
  have hu_le_ur : ∀ j, r ≤ j → j ≤ s → u j ≤ u r := by
    intro j hrj hjs
    obtain ⟨d, rfl⟩ : ∃ d, j = r + d := Nat.exists_eq_add_of_le hrj
    clear hrj
    induction d with
    | zero => simp
    | succ d ih =>
      exact (hanti (r + d) (by omega) (by omega)).trans (ih (by omega))
  by_cases hmc : (m : ℝ) * (1 - q) * c < 1
  · calc
      ∑ j ∈ Finset.Ico r s,
          ‖dirichletAvgKernel m (u (j + 1) - c) - dirichletAvgKernel m (u j - c)‖
        ≤ ∑ j ∈ Finset.Ico r s, (m : ℝ) / 2 * (u j - u (j + 1)) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [Finset.mem_Ico] at hj
          rw [norm_sub_rev]
          have hle : u (j + 1) - c ≤ u j - c := sub_le_sub_right (hanti j hj.1 hj.2) c
          have hd := norm_dirichletAvgKernel_sub_le_half_mul hm hle
          have hsub : u j - c - (u (j + 1) - c) = u j - u (j + 1) := by ring
          rwa [hsub] at hd
      _ = (m : ℝ) / 2 * ∑ j ∈ Finset.Ico r s, (u j - u (j + 1)) := (Finset.mul_sum _ _ _).symm
      _ = (m : ℝ) / 2 * (u r - u s) := by rw [sum_Ico_sub_rev hrs]
      _ ≤ (m : ℝ) / 2 * (q * c) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hus : 0 < u s := hu_pos s hrs le_rfl
          linarith
      _ ≤ q / (2 * (1 - q)) := by
          rw [le_div_iff₀ (mul_pos zero_lt_two h1q)]
          have h1 : (m : ℝ) / 2 * (q * c) * (2 * (1 - q)) = q * ((m : ℝ) * (1 - q) * c) := by ring
          rw [h1]
          calc
            q * ((m : ℝ) * (1 - q) * c) ≤ q * 1 := mul_le_mul_of_nonneg_left hmc.le hq0.le
            _ = q := mul_one q
      _ ≤ q / (2 * (1 - q)) + (Real.pi + Real.pi ^ 2) / 2 * Real.log (1 / (1 - q)) :=
          le_add_of_nonneg_right (mul_nonneg hc0_const hlog_nonneg)
  · push Not at hmc
    calc
      ∑ j ∈ Finset.Ico r s,
          ‖dirichletAvgKernel m (u (j + 1) - c) - dirichletAvgKernel m (u j - c)‖
        ≤ ∑ j ∈ Finset.Ico r s,
            (Real.pi + Real.pi ^ 2) / 2 *
              (Real.log (c - u (j + 1)) - Real.log (c - u j)) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [Finset.mem_Ico] at hj
          have huj_le_qc : u j ≤ q * c := (hu_le_ur j hj.1 (by omega)).trans hur_le
          have huj_lt_c : u j < c := by nlinarith
          have hmv : 1 ≤ (m : ℝ) * (c - u j) := by
            have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
            have hdiff : (1 - q) * c ≤ c - u j := by linarith
            calc
              (1 : ℝ) ≤ (m : ℝ) * (1 - q) * c := hmc
              _ = (m : ℝ) * ((1 - q) * c) := by ring
              _ ≤ (m : ℝ) * (c - u j) := mul_le_mul_of_nonneg_left hdiff hm_nn
          exact norm_dirichletAvgKernel_sub_neg_le_log hm hcpi
            (hu_pos (j + 1) (by omega) (by omega)).le (hanti j hj.1 hj.2) huj_lt_c hmv
      _ = (Real.pi + Real.pi ^ 2) / 2 *
            ∑ j ∈ Finset.Ico r s, (Real.log (c - u (j + 1)) - Real.log (c - u j)) :=
          (Finset.mul_sum _ _ _).symm
      _ = (Real.pi + Real.pi ^ 2) / 2 * (Real.log (c - u s) - Real.log (c - u r)) := by
          rw [Finset.sum_Ico_sub (fun j ↦ Real.log (c - u j)) hrs]
      _ ≤ (Real.pi + Real.pi ^ 2) / 2 * Real.log (1 / (1 - q)) := by
          refine mul_le_mul_of_nonneg_left ?_ hc0_const
          have hus_pos : 0 < u s := hu_pos s hrs le_rfl
          have hcus_pos : 0 < c - u s := by
            have hus_qc : u s ≤ q * c := (hu_le_ur s hrs le_rfl).trans hur_le
            nlinarith
          have hcur_ge : (1 - q) * c ≤ c - u r := by linarith
          have hcur_pos : 0 < c - u r := lt_of_lt_of_le (mul_pos h1q hc0) hcur_ge
          have hlog1 : Real.log (c - u s) ≤ Real.log c :=
            Real.log_le_log hcus_pos (by linarith)
          have hlog2 : Real.log ((1 - q) * c) ≤ Real.log (c - u r) :=
            Real.log_le_log (mul_pos h1q hc0) hcur_ge
          have hlog_sub : Real.log c - Real.log ((1 - q) * c) = Real.log (1 / (1 - q)) := by
            rw [← Real.log_div hc0.ne' (mul_pos h1q hc0).ne']
            congr 1
            field_simp [hc0.ne', h1q.ne']
          linarith
      _ ≤ q / (2 * (1 - q)) + (Real.pi + Real.pi ^ 2) / 2 * Real.log (1 / (1 - q)) :=
          le_add_of_nonneg_left hrat_nonneg

/-! ### Global variation of `D_m` on `[-π, π]` and phase-shift product step -/

private lemma reduce_mod_two_pi (φ : ℝ) :
    ∃ φ₀ : ℝ, -Real.pi ≤ φ₀ ∧ φ₀ ≤ Real.pi ∧ ∃ z : ℤ, φ₀ = φ + z * (2 * Real.pi) := by
  have h2pi : 0 < 2 * Real.pi := mul_pos zero_lt_two Real.pi_pos
  let t : ℝ := (φ + Real.pi) / (2 * Real.pi)
  let z : ℤ := -⌊t⌋
  let φ₀ : ℝ := φ + z * (2 * Real.pi)
  have hφ₀_eq : φ₀ = Int.fract t * (2 * Real.pi) - Real.pi := by
    simp only [φ₀, z, t, Int.fract]
    push_cast
    field_simp [h2pi.ne']
    ring
  have hf0 : 0 ≤ Int.fract t := Int.fract_nonneg t
  have hf1 : Int.fract t < 1 := Int.fract_lt_one t
  refine ⟨φ₀, ?_, ?_, z, rfl⟩
  · rw [hφ₀_eq]
    nlinarith [Real.pi_pos]
  · rw [hφ₀_eq]
    nlinarith [Real.pi_pos]

private lemma dirichlet_variation_bound_Icc {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N) (θ : Fin N → ℝ)
    (hθ_pos : ∀ j : Fin N, 0 < θ j)
    (hθ_anti : StrictAnti θ)
    (hθ0 : θ ⟨0, hN⟩ ≤ Real.pi / 4)
    (hθ_lac : ∀ (j : ℕ) (hj : j + 1 < N),
      θ ⟨j + 1, hj⟩ ≤ q * θ ⟨j, Nat.lt_of_succ_lt hj⟩)
    {φ : ℝ} (hφ_lo : -Real.pi ≤ φ) (hφ_hi : φ ≤ Real.pi) :
    ∑ j : Fin (N - 1),
      ‖dirichletAvgKernel m (φ + θ ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩) -
        dirichletAvgKernel m (φ + θ ⟨j.1, lt_of_lt_of_le j.2 (Nat.sub_le N 1)⟩)‖ ≤
      ((17 : ℝ) / 2 + 2 * Real.pi / (1 - q) ^ 2) +
        (q / (2 * (1 - q)) + (Real.pi + Real.pi ^ 2) / 2 * Real.log (1 / (1 - q))) := by
  set C_sep : ℝ := (5 : ℝ) / 2 + 2 * Real.pi / (1 - q) ^ 2
  set C_tail : ℝ := q / (2 * (1 - q)) + (Real.pi + Real.pi ^ 2) / 2 * Real.log (1 / (1 - q))
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hlog_nonneg : 0 ≤ Real.log (1 / (1 - q)) := by
    refine Real.log_nonneg ?_
    rw [le_div_iff₀ h1q]
    linarith
  have hCsep_nonneg : 0 ≤ C_sep := by positivity
  have hCtail_nonneg : 0 ≤ C_tail := by
    have h1 : 0 ≤ q / (2 * (1 - q)) := by positivity
    have h2 : 0 ≤ (Real.pi + Real.pi ^ 2) / 2 * Real.log (1 / (1 - q)) :=
      mul_nonneg (by positivity) hlog_nonneg
    exact add_nonneg h1 h2
  have hgoal_rhs :
      ((17 : ℝ) / 2 + 2 * Real.pi / (1 - q) ^ 2) +
        (q / (2 * (1 - q)) + (Real.pi + Real.pi ^ 2) / 2 * Real.log (1 / (1 - q))) =
      6 + C_sep + C_tail := by
    simp only [C_sep, C_tail]
    ring
  rw [hgoal_rhs]
  rcases eq_or_lt_of_le hN with rfl | hN2
  · rw [Finset.sum_eq_zero (fun j _ ↦ absurd j.2 (by omega))]
    linarith
  -- Extend `θ` to `u : ℕ → ℝ` agreeing with `θ` on `0, ..., N - 1`
  let u : ℕ → ℝ := fun j ↦ if hj : j < N then θ ⟨j, hj⟩ else 0
  have hu_eq : ∀ (j : ℕ) (hj : j < N), u j = θ ⟨j, hj⟩ := fun j hj ↦ by
    simp only [u, hj, dite_eq_left]
  have hu_pos : ∀ j, j < N → 0 < u j := fun j hj ↦ by rw [hu_eq j hj]; exact hθ_pos ⟨j, hj⟩
  have hu_le_θ0 : ∀ j, j < N → u j ≤ θ ⟨0, hN⟩ := by
    intro j hj
    rw [hu_eq j hj]
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · exact le_rfl
    · exact (hθ_anti (show (⟨0, hN⟩ : Fin N) < ⟨j, hj⟩ from hjpos)).le
  have hu_anti : ∀ j, j + 1 < N → u (j + 1) ≤ u j := by
    intro j hj
    rw [hu_eq (j + 1) hj, hu_eq j (Nat.lt_of_succ_lt hj)]
    exact (hθ_anti (Nat.lt_succ_self j)).le
  have hu_lac : ∀ j, j + 1 < N → u (j + 1) ≤ q * u j := by
    intro j hj
    rw [hu_eq (j + 1) hj, hu_eq j (Nat.lt_of_succ_lt hj)]
    exact hθ_lac j hj
  -- Rewrite Fin sum as Ico 0 (N - 1) sum on `u`
  have hsum_eq :
      ∑ j : Fin (N - 1),
        ‖dirichletAvgKernel m (φ + θ ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩) -
          dirichletAvgKernel m (φ + θ ⟨j.1, lt_of_lt_of_le j.2 (Nat.sub_le N 1)⟩)‖ =
      ∑ j ∈ Finset.Ico 0 (N - 1),
        ‖dirichletAvgKernel m (φ + u (j + 1)) - dirichletAvgKernel m (φ + u j)‖ := by
    rw [Finset.sum_fin_eq_sum_range, ← Nat.Ico_zero_eq_range]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Ico] at hj
    have hjN1 : j < N - 1 := hj.2
    simp only [hjN1, dite_eq_left]
    rw [hu_eq (j + 1) (Nat.add_lt_of_lt_sub hjN1), hu_eq j (lt_of_lt_of_le hjN1 (Nat.sub_le N 1))]
  rw [hsum_eq]
  -- Three-regime split on `φ ∈ [-π, π]`
  by_cases hφ0 : 0 ≤ φ
  · -- Case 1: `φ ∈ [0, π]`
    have hdist : ∀ j, 0 ≤ j → j ≤ N - 1 →
        ∃ z : ℤ, |φ + u j + z * (2 * Real.pi)| ≤ Real.pi ∧
          1 * u j ≤ |φ + u j + z * (2 * Real.pi)| := by
      intro j _ hjN
      have hj_lt : j < N := by omega
      have huj_pos : 0 < u j := hu_pos j hj_lt
      have huj_pi4 : u j ≤ Real.pi / 4 := (hu_le_θ0 j hj_lt).trans hθ0
      by_cases hsum_pi : φ + u j ≤ Real.pi
      · refine ⟨0, ?_, ?_⟩
        · simp only [Int.cast_zero, zero_mul, add_zero]
          rw [abs_of_nonneg (by linarith)]
          exact hsum_pi
        · simp only [Int.cast_zero, zero_mul, add_zero, one_mul]
          rw [abs_of_nonneg (by linarith)]
          linarith
      · push Not at hsum_pi
        refine ⟨-1, ?_, ?_⟩
        · have hexpr : φ + u j + (-1 : ℤ) * (2 * Real.pi) = φ + u j - 2 * Real.pi := by
            push_cast; ring
          rw [hexpr, abs_of_neg (by linarith [Real.pi_pos])]
          linarith [Real.pi_pos]
        · have hexpr : φ + u j + (-1 : ℤ) * (2 * Real.pi) = φ + u j - 2 * Real.pi := by
            push_cast; ring
          rw [hexpr, abs_of_neg (by linarith [Real.pi_pos]), one_mul]
          linarith [Real.pi_pos]
    have hb := separated_block_variation hm hq0 hq1 zero_lt_one (Nat.zero_le (N - 1))
      (fun j _ hjs ↦ hu_pos j (by omega))
      (fun j _ hjs ↦ hu_lac j (by omega))
      hdist
    have h1_le : 2 * Real.pi / (1 * (1 - q)) ≤ 2 * Real.pi / (1 - q) ^ 2 := by
      rw [one_mul]
      refine div_le_div_of_nonneg_left (mul_nonneg zero_le_two Real.pi_pos.le)
        (sq_pos_of_pos h1q) ?_
      have hle1 : 1 - q ≤ 1 := by linarith
      nlinarith
    dsimp only [C_sep]
    linarith
  · push Not at hφ0
    set L : ℝ := θ ⟨0, hN⟩
    by_cases hφL : φ ≤ -L
    · -- Case 2: `φ ≤ -L`
      set c : ℝ := -φ
      have hcL : L ≤ c := by simp only [c]; linarith
      have hc0 : 0 < c := lt_of_lt_of_le (hθ_pos ⟨0, hN⟩) hcL
      have hcpi : c ≤ Real.pi := by simp only [c]; linarith
      have hsplit := Finset.sum_Ico_consecutive
        (fun j ↦ ‖dirichletAvgKernel m (φ + u (j + 1)) - dirichletAvgKernel m (φ + u j)‖)
        (Nat.zero_le 1) (show 1 ≤ N - 1 by omega)
      have hfirst : ∑ j ∈ Finset.Ico 0 1,
          ‖dirichletAvgKernel m (φ + u (j + 1)) - dirichletAvgKernel m (φ + u j)‖ ≤ 2 := by
        rw [Nat.Ico_succ_singleton, Finset.sum_singleton]
        exact norm_dirichletAvgKernel_sub_le_two hm _ _
      have hu1_le : u 1 ≤ q * c := by
        have h1 := hu_lac 0 hN2
        have h0 : u 0 = L := hu_eq 0 hN
        rw [h0] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left hcL hq0.le)
      have htail_eq : ∑ j ∈ Finset.Ico 1 (N - 1),
          ‖dirichletAvgKernel m (φ + u (j + 1)) - dirichletAvgKernel m (φ + u j)‖ =
        ∑ j ∈ Finset.Ico 1 (N - 1),
          ‖dirichletAvgKernel m (u (j + 1) - c) - dirichletAvgKernel m (u j - c)‖ := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have h1 : φ + u (j + 1) = u (j + 1) - c := by simp only [c]; ring
        have h2 : φ + u j = u j - c := by simp only [c]; ring
        rw [h1, h2]
      rw [← hsplit, htail_eq]
      have htb := tail_block_variation hm hq0 hq1 hc0 hcpi (show 1 ≤ N - 1 by omega)
        (fun j _ hjs ↦ hu_pos j (by omega))
        (fun j _ hjs ↦ hu_anti j (by omega))
        hu1_le
      dsimp only [C_tail]
      linarith
    · -- Case 3: `-L < φ < 0`
      push Not at hφL
      set c : ℝ := -φ
      have hc0 : 0 < c := by simp only [c]; linarith
      have hcL : c < L := by simp only [c]; linarith
      have hcpi : c ≤ Real.pi := by simp only [c]; linarith [hθ0, Real.pi_pos]
      classical
      let S := (Finset.range N).filter (fun j ↦ c < u j)
      have h0S : 0 ∈ S := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hN, ?_⟩
        rwa [hu_eq 0 hN]
      let r0 := S.max' ⟨0, h0S⟩
      have hr0S : r0 ∈ S := Finset.max'_mem S ⟨0, h0S⟩
      have hr0_lt_N : r0 < N := Finset.mem_range.mp (Finset.mem_filter.mp hr0S).1
      have hr0_gt_c : c < u r0 := (Finset.mem_filter.mp hr0S).2
      have hr0_max : ∀ j, r0 < j → j < N → u j ≤ c := by
        intro j hrj hjN
        by_contra hgt
        push Not at hgt
        have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjN, hgt⟩
        have hle := Finset.le_max' S j hjS
        omega
      -- Left block: indices `0 ≤ j < r0 - 1`
      have hleft_bound : ∑ j ∈ Finset.Ico 0 (r0 - 1),
          ‖dirichletAvgKernel m (φ + u (j + 1)) - dirichletAvgKernel m (φ + u j)‖ ≤ C_sep := by
        rcases eq_or_ne r0 0 with hr0z | hr0nz
        · simp [hr0z, hCsep_nonneg]
        · have hr0_sub_lt : r0 - 1 < r0 := by omega
          have hdist : ∀ j, 0 ≤ j → j ≤ r0 - 1 →
              ∃ z : ℤ, |φ + u j + z * (2 * Real.pi)| ≤ Real.pi ∧
                (1 - q) * u j ≤ |φ + u j + z * (2 * Real.pi)| := by
            intro j _ hjr
            have hj1_le : j + 1 ≤ r0 := by omega
            have hj1_lt_N : j + 1 < N := by omega
            have huj1_gt_c : c < u (j + 1) := by
              have hmono : u r0 ≤ u (j + 1) := by
                rcases eq_or_lt_of_le hj1_le with heq | hlt
                · rw [heq]
                · rw [hu_eq r0 hr0_lt_N, hu_eq (j + 1) hj1_lt_N]
                  exact (hθ_anti hlt).le
              exact lt_of_lt_of_le hr0_gt_c hmono
            have hlac_j : u (j + 1) ≤ q * u j := hu_lac j hj1_lt_N
            have hquj_gt_c : c < q * u j := lt_of_lt_of_le huj1_gt_c hlac_j
            have hdiff_pos : (1 - q) * u j ≤ φ + u j := by
              have h1 : φ + u j = u j - c := by simp only [c]; ring
              linarith
            have huj_pos : 0 < u j := hu_pos j (by omega)
            have hsum_pos : 0 < φ + u j := lt_of_lt_of_le (mul_pos h1q huj_pos) hdiff_pos
            have hsum_pi : φ + u j ≤ Real.pi := by
              have huj_pi4 : u j ≤ Real.pi / 4 := (hu_le_θ0 j (by omega)).trans hθ0
              linarith [Real.pi_pos]
            refine ⟨0, ?_, ?_⟩
            · simp only [Int.cast_zero, zero_mul, add_zero, abs_of_pos hsum_pos]
              exact hsum_pi
            · simp only [Int.cast_zero, zero_mul, add_zero, abs_of_pos hsum_pos]
              exact hdiff_pos
          have hb := separated_block_variation hm hq0 hq1 h1q (Nat.zero_le (r0 - 1))
            (fun j _ hjs ↦ hu_pos j (by omega))
            (fun j _ hjs ↦ hu_lac j (by omega))
            hdist
          have hsq : (1 - q) * (1 - q) = (1 - q) ^ 2 := (sq (1 - q)).symm
          rwa [hsq] at hb
      -- Middle block: indices `min (r0 - 1) (N - 1) ≤ j < min (r0 + 2) (N - 1)`
      let mid_lo := min (r0 - 1) (N - 1)
      let mid_hi := min (r0 + 2) (N - 1)
      have hmid_le : mid_lo ≤ mid_hi := by simp only [mid_lo, mid_hi]; omega
      have hleft_eq : Finset.Ico 0 mid_lo = Finset.Ico 0 (r0 - 1) := by
        have hm1 : mid_lo = r0 - 1 := by simp only [mid_lo]; omega
        rw [hm1]
      have hmid_bound : ∑ j ∈ Finset.Ico mid_lo mid_hi,
          ‖dirichletAvgKernel m (φ + u (j + 1)) - dirichletAvgKernel m (φ + u j)‖ ≤ 6 := by
        have hcard : (Finset.Ico mid_lo mid_hi).card ≤ 3 := by
          rw [Nat.card_Ico]
          simp only [mid_lo, mid_hi]
          omega
        calc
          ∑ j ∈ Finset.Ico mid_lo mid_hi,
              ‖dirichletAvgKernel m (φ + u (j + 1)) - dirichletAvgKernel m (φ + u j)‖
            ≤ ∑ _j ∈ Finset.Ico mid_lo mid_hi, (2 : ℝ) :=
              Finset.sum_le_sum fun j _ ↦ norm_dirichletAvgKernel_sub_le_two hm _ _
          _ = ((Finset.Ico mid_lo mid_hi).card : ℝ) * 2 := by simp
          _ ≤ 3 * 2 := by
              have hc3 : ((Finset.Ico mid_lo mid_hi).card : ℝ) ≤ 3 := by exact_mod_cast hcard
              linarith
          _ = 6 := by norm_num
      -- Right tail block: indices `mid_hi ≤ j < N - 1`
      have hright_bound : ∑ j ∈ Finset.Ico mid_hi (N - 1),
          ‖dirichletAvgKernel m (φ + u (j + 1)) - dirichletAvgKernel m (φ + u j)‖ ≤ C_tail := by
        by_cases htail_ne : r0 + 2 < N - 1
        · have hmhi : mid_hi = r0 + 2 := by simp only [mid_hi]; omega
          rw [hmhi]
          have hur1_le_c : u (r0 + 1) ≤ c := hr0_max (r0 + 1) (by omega) (by omega)
          have hur2_le_qc : u (r0 + 2) ≤ q * c := by
            have hl1 := hu_lac (r0 + 1) (by omega)
            exact hl1.trans (mul_le_mul_of_nonneg_left hur1_le_c hq0.le)
          have htail_eq : ∑ j ∈ Finset.Ico (r0 + 2) (N - 1),
              ‖dirichletAvgKernel m (φ + u (j + 1)) - dirichletAvgKernel m (φ + u j)‖ =
            ∑ j ∈ Finset.Ico (r0 + 2) (N - 1),
              ‖dirichletAvgKernel m (u (j + 1) - c) - dirichletAvgKernel m (u j - c)‖ := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have h1 : φ + u (j + 1) = u (j + 1) - c := by simp only [c]; ring
            have h2 : φ + u j = u j - c := by simp only [c]; ring
            rw [h1, h2]
          rw [htail_eq]
          exact tail_block_variation hm hq0 hq1 hc0 hcpi (by omega)
            (fun j _ hjs ↦ hu_pos j (by omega))
            (fun j _ hjs ↦ hu_anti j (by omega))
            hur2_le_qc
        · have hmhi : mid_hi = N - 1 := by simp only [mid_hi]; omega
          rw [hmhi, Finset.Ico_self, Finset.sum_empty]
          exact hCtail_nonneg
      have hsp1 := Finset.sum_Ico_consecutive
        (fun j ↦ ‖dirichletAvgKernel m (φ + u (j + 1)) - dirichletAvgKernel m (φ + u j)‖)
        (Nat.zero_le mid_lo) hmid_le
      have hsp2 := Finset.sum_Ico_consecutive
        (fun j ↦ ‖dirichletAvgKernel m (φ + u (j + 1)) - dirichletAvgKernel m (φ + u j)‖)
        (Nat.zero_le mid_hi) (Nat.min_le_right (r0 + 2) (N - 1))
      rw [← hsp2, ← hsp1, hleft_eq]
      linarith

private lemma norm_exp_I_sub_le (s t : ℝ) :
    ‖Complex.exp (Complex.I * (s : ℂ)) - Complex.exp (Complex.I * (t : ℂ))‖ ≤ |s - t| := by
  have hfactor : Complex.exp (Complex.I * (s : ℂ)) - Complex.exp (Complex.I * (t : ℂ)) =
      Complex.exp (Complex.I * (t : ℂ)) *
        (Complex.exp (Complex.I * ((s - t : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hfactor, norm_mul, show Complex.I * (t : ℂ) = (t : ℂ) * Complex.I by ring,
    Complex.norm_exp_ofReal_mul_I, one_mul]
  simpa [Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := s - t)

private lemma norm_cesaroTrigKernel_sub_le_dirichlet_add {m : ℕ} (hm : 1 ≤ m) (φ s t : ℝ) :
    ‖cesaroTrigKernel m (φ + s) - cesaroTrigKernel m (φ + t)‖ ≤
      ‖dirichletAvgKernel m (φ + s) - dirichletAvgKernel m (φ + t)‖ + |s - t| := by
  rw [cesaroTrigKernel_eq_exp_mul_dirichletAvgKernel,
    cesaroTrigKernel_eq_exp_mul_dirichletAvgKernel]
  have hdecomp :
      Complex.exp (Complex.I * ((φ + s : ℝ) : ℂ)) * dirichletAvgKernel m (φ + s) -
        Complex.exp (Complex.I * ((φ + t : ℝ) : ℂ)) * dirichletAvgKernel m (φ + t) =
      Complex.exp (Complex.I * ((φ + s : ℝ) : ℂ)) *
        (dirichletAvgKernel m (φ + s) - dirichletAvgKernel m (φ + t)) +
      Complex.exp (Complex.I * (φ : ℂ)) *
        (Complex.exp (Complex.I * (s : ℂ)) - Complex.exp (Complex.I * (t : ℂ))) *
        dirichletAvgKernel m (φ + t) := by
    have he1 : Complex.exp (Complex.I * ((φ + s : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (Complex.I * (s : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have he2 : Complex.exp (Complex.I * ((φ + t : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (Complex.I * (t : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [he1, he2]
    ring
  rw [hdecomp]
  calc
    ‖Complex.exp (Complex.I * ((φ + s : ℝ) : ℂ)) *
        (dirichletAvgKernel m (φ + s) - dirichletAvgKernel m (φ + t)) +
      Complex.exp (Complex.I * (φ : ℂ)) *
        (Complex.exp (Complex.I * (s : ℂ)) - Complex.exp (Complex.I * (t : ℂ))) *
        dirichletAvgKernel m (φ + t)‖
      ≤ ‖Complex.exp (Complex.I * ((φ + s : ℝ) : ℂ)) *
          (dirichletAvgKernel m (φ + s) - dirichletAvgKernel m (φ + t))‖ +
        ‖Complex.exp (Complex.I * (φ : ℂ)) *
          (Complex.exp (Complex.I * (s : ℂ)) - Complex.exp (Complex.I * (t : ℂ))) *
          dirichletAvgKernel m (φ + t)‖ := norm_add_le _ _
    _ = ‖dirichletAvgKernel m (φ + s) - dirichletAvgKernel m (φ + t)‖ +
        ‖Complex.exp (Complex.I * (s : ℂ)) - Complex.exp (Complex.I * (t : ℂ))‖ *
          ‖dirichletAvgKernel m (φ + t)‖ := by
        rw [norm_mul, show Complex.I * ((φ + s : ℝ) : ℂ) = ((φ + s : ℝ) : ℂ) * Complex.I by ring,
          Complex.norm_exp_ofReal_mul_I, one_mul,
          norm_mul, norm_mul, show Complex.I * (φ : ℂ) = (φ : ℂ) * Complex.I by ring,
          Complex.norm_exp_ofReal_mul_I, one_mul]
    _ ≤ ‖dirichletAvgKernel m (φ + s) - dirichletAvgKernel m (φ + t)‖ + |s - t| * 1 := by
        refine add_le_add_right ?_ _
        exact mul_le_mul (norm_exp_I_sub_le s t) (norm_dirichletAvgKernel_le_one hm (φ + t))
          (norm_nonneg _) (abs_nonneg _)
    _ = ‖dirichletAvgKernel m (φ + s) - dirichletAvgKernel m (φ + t)‖ + |s - t| := by ring

/-! ### Main uniform lacunary variation theorems -/

/-- Pointwise uniform lacunary variation bound for the shifted exponential Cesàro kernel:
given $0 < q < 1$, there exists $V > 0$ depending only on $q$ such that for all $m, N \ge 1$,
every strictly decreasing sequence $0 < \theta_N < \dots < \theta_1 \le \pi / 4$ satisfying
$\theta_{j+1} \le q \theta_j$, and every phase $\varphi \in \mathbb{R}$, the discrete variation
of `cesaroTrigKernel m` along $\varphi + \theta_j$ is at most $V$. -/
theorem exists_lacunary_variation_bound_pointwise {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ V : ℝ, 0 < V ∧ ∀ (m N : ℕ), 1 ≤ m → ∀ (hN : 1 ≤ N) (θ : Fin N → ℝ),
      (∀ j : Fin N, 0 < θ j) →
      StrictAnti θ →
      θ ⟨0, hN⟩ ≤ Real.pi / 4 →
      (∀ (j : ℕ) (hj : j + 1 < N),
        θ ⟨j + 1, hj⟩ ≤ q * θ ⟨j, Nat.lt_of_succ_lt hj⟩) →
      ∀ φ : ℝ,
        ∑ j : Fin (N - 1),
          ‖cesaroTrigKernel m (φ + θ ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩) -
            cesaroTrigKernel m (φ + θ ⟨j.1, lt_of_lt_of_le j.2 (Nat.sub_le N 1)⟩)‖ ≤ V := by
  let V : ℝ :=
    ((17 : ℝ) / 2 + 2 * Real.pi / (1 - q) ^ 2) +
      (q / (2 * (1 - q)) + (Real.pi + Real.pi ^ 2) / 2 * Real.log (1 / (1 - q))) +
      Real.pi / 4
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hlog_nonneg : 0 ≤ Real.log (1 / (1 - q)) := by
    refine Real.log_nonneg ?_
    rw [le_div_iff₀ h1q]
    linarith
  have hV_pos : 0 < V := by
    have h1 : 0 < (17 : ℝ) / 2 + 2 * Real.pi / (1 - q) ^ 2 := by positivity
    have h2 : 0 ≤ q / (2 * (1 - q)) + (Real.pi + Real.pi ^ 2) / 2 * Real.log (1 / (1 - q)) :=
      add_nonneg (by positivity) (mul_nonneg (by positivity) hlog_nonneg)
    have h3 : 0 < Real.pi / 4 := by positivity
    dsimp only [V]
    linarith
  refine ⟨V, hV_pos, ?_⟩
  intro m N hm hN θ hθ_pos hθ_anti hθ0 hθ_lac φ
  obtain ⟨φ₀, hφ₀_lo, hφ₀_hi, z, hφ₀_eq⟩ := reduce_mod_two_pi φ
  have hper : ∀ x : ℝ, cesaroTrigKernel m (φ + x) = cesaroTrigKernel m (φ₀ + x) := by
    intro x
    have heq : φ₀ + x = (φ + x) + z * (2 * Real.pi) := by rw [hφ₀_eq]; ring
    rw [heq, cesaroTrigKernel_add_two_pi_int]
  have hsum_per :
      ∑ j : Fin (N - 1),
        ‖cesaroTrigKernel m (φ + θ ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩) -
          cesaroTrigKernel m (φ + θ ⟨j.1, lt_of_lt_of_le j.2 (Nat.sub_le N 1)⟩)‖ =
      ∑ j : Fin (N - 1),
        ‖cesaroTrigKernel m (φ₀ + θ ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩) -
          cesaroTrigKernel m (φ₀ + θ ⟨j.1, lt_of_lt_of_le j.2 (Nat.sub_le N 1)⟩)‖ := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hper, hper]
  rw [hsum_per]
  have hDm := dirichlet_variation_bound_Icc hq0 hq1 hm hN θ hθ_pos hθ_anti hθ0 hθ_lac hφ₀_lo hφ₀_hi
  have hexp_sum :
      ∑ j : Fin (N - 1),
        |θ ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ -
          θ ⟨j.1, lt_of_lt_of_le j.2 (Nat.sub_le N 1)⟩| ≤ Real.pi / 4 := by
    rcases eq_or_lt_of_le hN with rfl | hN2
    · rw [Finset.sum_eq_zero (fun j _ ↦ absurd j.2 (by omega))]
      exact div_nonneg Real.pi_pos.le (by norm_num)
    let u : ℕ → ℝ := fun j ↦ if hj : j < N then θ ⟨j, hj⟩ else 0
    have hu_eq : ∀ (j : ℕ) (hj : j < N), u j = θ ⟨j, hj⟩ := fun j hj ↦ by
      simp only [u, hj, dite_eq_left]
    have htel :
        ∑ j : Fin (N - 1),
          |θ ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ -
            θ ⟨j.1, lt_of_lt_of_le j.2 (Nat.sub_le N 1)⟩| =
        ∑ j ∈ Finset.Ico 0 (N - 1), (u j - u (j + 1)) := by
      rw [Finset.sum_fin_eq_sum_range, ← Nat.Ico_zero_eq_range]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Ico] at hj
      have hjN1 : j < N - 1 := hj.2
      simp only [hjN1, dite_eq_left]
      have hlt : θ ⟨j + 1, Nat.add_lt_of_lt_sub hjN1⟩ <
          θ ⟨j, lt_of_lt_of_le hjN1 (Nat.sub_le N 1)⟩ := hθ_anti (Nat.lt_succ_self j)
      rw [abs_of_neg (sub_neg.mpr hlt), neg_sub,
        hu_eq j (lt_of_lt_of_le hjN1 (Nat.sub_le N 1)),
        hu_eq (j + 1) (Nat.add_lt_of_lt_sub hjN1)]
    rw [htel, sum_Ico_sub_rev (Nat.zero_le (N - 1)), hu_eq 0 hN,
      hu_eq (N - 1) (by omega)]
    have hpos_last : 0 < θ ⟨N - 1, by omega⟩ := hθ_pos _
    linarith
  calc
    ∑ j : Fin (N - 1),
        ‖cesaroTrigKernel m (φ₀ + θ ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩) -
          cesaroTrigKernel m (φ₀ + θ ⟨j.1, lt_of_lt_of_le j.2 (Nat.sub_le N 1)⟩)‖
      ≤ ∑ j : Fin (N - 1),
          (‖dirichletAvgKernel m (φ₀ + θ ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩) -
              dirichletAvgKernel m (φ₀ + θ ⟨j.1, lt_of_lt_of_le j.2 (Nat.sub_le N 1)⟩)‖ +
            |θ ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ -
              θ ⟨j.1, lt_of_lt_of_le j.2 (Nat.sub_le N 1)⟩|) :=
        Finset.sum_le_sum fun j _ ↦ norm_cesaroTrigKernel_sub_le_dirichlet_add hm φ₀ _ _
    _ = (∑ j : Fin (N - 1),
          ‖dirichletAvgKernel m (φ₀ + θ ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩) -
            dirichletAvgKernel m (φ₀ + θ ⟨j.1, lt_of_lt_of_le j.2 (Nat.sub_le N 1)⟩)‖) +
        ∑ j : Fin (N - 1),
          |θ ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ -
            θ ⟨j.1, lt_of_lt_of_le j.2 (Nat.sub_le N 1)⟩| := Finset.sum_add_distrib
    _ ≤ V := add_le_add hDm hexp_sum

/-- Uniform lacunary variation bound for the shifted exponential Cesàro kernel:
given $0 < q < 1$, there exists $V > 0$ depending only on $q$ such that for all $m, N \ge 1$
and every strictly decreasing sequence $0 < \theta_N < \dots < \theta_1 \le \pi / 4$ satisfying
$\theta_{j+1} \le q \theta_j$, the supremum over $\varphi \in \mathbb{R}$ of the discrete
variation $\sum_{j=1}^{N-1} |F_m(\varphi + \theta_{j+1}) - F_m(\varphi + \theta_j)|$ is at
most $V$. -/
theorem exists_lacunary_variation_bound {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ V : ℝ, 0 < V ∧ ∀ (m N : ℕ), 1 ≤ m → ∀ (hN : 1 ≤ N) (θ : Fin N → ℝ),
      (∀ j : Fin N, 0 < θ j) →
      StrictAnti θ →
      θ ⟨0, hN⟩ ≤ Real.pi / 4 →
      (∀ (j : ℕ) (hj : j + 1 < N),
        θ ⟨j + 1, hj⟩ ≤ q * θ ⟨j, Nat.lt_of_succ_lt hj⟩) →
      (⨆ φ : ℝ, ∑ j : Fin (N - 1),
        ‖cesaroTrigKernel m (φ + θ ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩) -
          cesaroTrigKernel m (φ + θ ⟨j.1, lt_of_lt_of_le j.2 (Nat.sub_le N 1)⟩)‖) ≤ V := by
  obtain ⟨V, hV_pos, hV_pt⟩ := exists_lacunary_variation_bound_pointwise hq0 hq1
  refine ⟨V, hV_pos, ?_⟩
  intro m N hm hN θ hθ_pos hθ_anti hθ0 hθ_lac
  exact ciSup_le fun φ ↦ hV_pt m N hm hN θ hθ_pos hθ_anti hθ0 hθ_lac φ

end Papers.arxiv_2609_29679
