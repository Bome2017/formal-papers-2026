module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. R. Mane, "Power series for roots of a
   trinomial and Kummer-like identities for higher order hypergeometric series",
   arXiv:2606.23750, https://arxiv.org/abs/2606.23750. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexTransform
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Connection
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexConnection
public import PaperLib.Analysis.Real.CardanoCubic

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Hypergeometric Transformations, Binomial Identities, ODE Uniqueness, and Cubic `₂F₁` Identities

Formalizes the Gauss hypergeometric foundations used in `CC26_4.tex` (arXiv:2606.23750,
Appendix A and supporting cubic identities) under standard Lean axioms:

1. **Kummer transformations** (complex and real Pfaff, Euler, and connection formulas).
2. **Binomial sum and difference identities**: Pochhammer duplication formulas, complex and real
   binomial power series representations for `(1 + z)^(-2a) ± (1 - z)^(-2a)`, and cube-root
   specializations at `a = -1 / 6`.
3. **Hypergeometric ODE uniqueness** on the complex unit disk `Metric.ball 0 1`.
4. **Cubic hypergeometric identities**: Birkeland's algebraic function `birkelandZ`, the cubic
   identities for `₂F₁(-1/6, 1/3; 2/3; w)`, `₂F₁(1/6, 2/3; 4/3; w)`, the quadratic identity
   between `₂F₁(-1/6, 1/6; 1/2; w)` and `₂F₁(1/3, 2/3; 3/2; w)`, and the depressed cubic
   equation satisfied by `₂F₁(1/3, 2/3; 1/2; w)`.

## Main declarations

* `complex_kummer_pfaff_left`, `complex_kummer_pfaff_right`, `complex_kummer_euler`,
  `complex_kummer_connection_one_sub`, `real_kummer_pfaff_left`, `real_kummer_pfaff_right`,
  `real_kummer_euler`, `real_kummer_connection_one_sub`.
* `ascPochhammer_two_mul_eval_two_mul`, `nat_factorial_two_mul_eq`,
  `ascPochhammer_two_mul_add_one_eval_two_mul`, `nat_factorial_two_mul_add_one_eq`,
  `cpow_add_cpow_eq_ordinaryHypergeometric`, `cpow_sub_cpow_eq_ordinaryHypergeometric`,
  `rpow_add_rpow_eq_ordinaryHypergeometric`, `rpow_sub_rpow_eq_ordinaryHypergeometric`,
  `real_cbrt_add_cbrt`, `real_cbrt_sub_cbrt`, `complex_cpow_third_add`, `complex_cpow_third_sub`.
* `eq_ordinaryHypergeometric_of_ode`.
* `birkelandZ`, `birkelandZ_def`, `birkelandZ_apply`,
  `ordinaryHypergeometric_neg_sixth_third_two_thirds`,
  `ordinaryHypergeometric_sixth_two_thirds_four_thirds`,
  `ordinaryHypergeometric_birkeland_prod_eq_one`,
  `ordinaryHypergeometric_birkeland_cube_sum_eq_one`,
  `ordinaryHypergeometric_birkeland_trig_sq`, `real_ordinaryHypergeometric_birkeland_trig_sq`,
  `ordinaryHypergeometric_one_third_two_thirds_half_cubic`,
  `real_ordinaryHypergeometric_one_third_two_thirds_half_cubic`.
-/

public section

noncomputable section

open Filter Finset Polynomial
open scoped Nat Topology

namespace Papers.arxiv_2606_23750

private lemma eval_ascPochhammer_succ_left {R : Type*} [CommSemiring R] (n : ℕ) (a : R) :
    (ascPochhammer R (n + 1)).eval a = a * (ascPochhammer R n).eval (a + 1) := by
  have h1 : (X + 1 : R[X]) = (X + 1 : ℕ[X]).map (algebraMap ℕ R) := by simp
  rw [ascPochhammer_succ_left, eval_mul, eval_X, h1, ascPochhammer_eval_comp]
  simp

private lemma analyticOnNhd_ordinaryHypergeometric_ball (a b : ℂ) {c : ℂ}
    (hc : ∀ n : ℕ, c + n ≠ 0) :
    AnalyticOnNhd ℂ (ordinaryHypergeometric a b c : ℂ → ℂ) (Metric.ball (0 : ℂ) 1) := by
  have hdiff :
      DifferentiableOn ℂ (ordinaryHypergeometric a b c : ℂ → ℂ) (Metric.ball (0 : ℂ) 1) := by
    intro w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    exact (hasDerivAt_ordinaryHypergeometric a b hc hw).differentiableAt.differentiableWithinAt
  exact hdiff.analyticOnNhd Metric.isOpen_ball

/-! ### 1. Kummer Transformations for Gauss's Hypergeometric Function -/

/-- Left-parameter complex Pfaff transformation for `₂F₁`. -/
theorem complex_kummer_pfaff_left (a b : ℂ) {c : ℂ} (hc : ∀ n : ℕ, c + n ≠ 0) {z : ℂ}
    (hz : ‖z‖ < 1) (hz' : ‖z / (z - 1)‖ < 1) :
    ordinaryHypergeometric a b c z =
      (1 - z) ^ (-a) * ordinaryHypergeometric a (c - b) c (z / (z - 1)) :=
  Complex.ordinaryHypergeometric_pfaff_transform a b hc hz hz'

/-- Right-parameter complex Pfaff transformation for `₂F₁`. -/
theorem complex_kummer_pfaff_right (a b : ℂ) {c : ℂ} (hc : ∀ n : ℕ, c + n ≠ 0) {z : ℂ}
    (hz : ‖z‖ < 1) (hz' : ‖z / (z - 1)‖ < 1) :
    ordinaryHypergeometric a b c z =
      (1 - z) ^ (-b) * ordinaryHypergeometric (c - a) b c (z / (z - 1)) :=
  Complex.ordinaryHypergeometric_pfaff_transform_right a b hc hz hz'

/-- Complex Euler transformation for `₂F₁` on the open unit disk. -/
theorem complex_kummer_euler (a b : ℂ) {c : ℂ} (hc : ∀ n : ℕ, c + n ≠ 0) {z : ℂ}
    (hz : ‖z‖ < 1) :
    ordinaryHypergeometric a b c z =
      (1 - z) ^ (c - a - b) * ordinaryHypergeometric (c - a) (c - b) c z :=
  Complex.ordinaryHypergeometric_euler_transform a b hc hz

/-- Complex-parameter Gauss connection formula relating `₂F₁(a, b; c; x)` and `1 - x` on
`(0, 1)`. -/
theorem complex_kummer_connection_one_sub {a b c : ℂ} (hc : ∀ n : ℕ, c + n ≠ 0)
    (hcab : ∀ k : ℤ, c - a - b ≠ k) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    ordinaryHypergeometric a b c (x : ℂ) =
      (Complex.Gamma c * Complex.Gamma (c - a - b) /
          (Complex.Gamma (c - a) * Complex.Gamma (c - b))) *
        ordinaryHypergeometric a b (a + b - c + 1) (1 - (x : ℂ)) +
      ((1 - x : ℝ) : ℂ) ^ (c - a - b) *
        (Complex.Gamma c * Complex.Gamma (a + b - c) / (Complex.Gamma a * Complex.Gamma b)) *
        ordinaryHypergeometric (c - a) (c - b) (c - a - b + 1) (1 - (x : ℂ)) :=
  Complex.ordinaryHypergeometric_connection_one_sub hc hcab hx

/-- Real left-parameter Pfaff transformation for `₂F₁` on `(-1, 1/2)`. -/
theorem real_kummer_pfaff_left (a b : ℝ) {c : ℝ} (hc : ∀ n : ℕ, c + n ≠ 0) {x : ℝ}
    (hx₁ : -1 < x) (hx₂ : x < 1 / 2) :
    ordinaryHypergeometric a b c x =
      (1 - x) ^ (-a) * ordinaryHypergeometric a (c - b) c (x / (x - 1)) :=
  Real.ordinaryHypergeometric_pfaff_transform a b hc hx₁ hx₂

/-- Real right-parameter Pfaff transformation for `₂F₁` on `(-1, 1/2)`. -/
theorem real_kummer_pfaff_right (a b : ℝ) {c : ℝ} (hc : ∀ n : ℕ, c + n ≠ 0) {x : ℝ}
    (hx₁ : -1 < x) (hx₂ : x < 1 / 2) :
    ordinaryHypergeometric a b c x =
      (1 - x) ^ (-b) * ordinaryHypergeometric (c - a) b c (x / (x - 1)) := by
  rw [ordinaryHypergeometric_symm a b c,
    Real.ordinaryHypergeometric_pfaff_transform b a hc hx₁ hx₂,
    ordinaryHypergeometric_symm b (c - a) c]

/-- Real Euler transformation for `₂F₁` on `(-1, 1)`. -/
theorem real_kummer_euler (a b : ℝ) {c x : ℝ} (hc : ∀ n : ℕ, c + n ≠ 0) (hx : |x| < 1) :
    ordinaryHypergeometric a b c x =
      (1 - x) ^ (c - a - b) * ordinaryHypergeometric (c - a) (c - b) c x :=
  Real.ordinaryHypergeometric_euler_transform a b hc hx

/-- Real Gauss connection formula relating `₂F₁(a, b; c; x)` and `1 - x` on `(0, 1)`. -/
theorem real_kummer_connection_one_sub {a b c x : ℝ} (hc : ∀ n : ℕ, c + n ≠ 0)
    (hcab : ∀ k : ℤ, c - a - b ≠ k) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    ordinaryHypergeometric a b c x =
      (Real.Gamma c * Real.Gamma (c - a - b) / (Real.Gamma (c - a) * Real.Gamma (c - b))) *
        ordinaryHypergeometric a b (a + b - c + 1) (1 - x) +
      (1 - x) ^ (c - a - b) *
        (Real.Gamma c * Real.Gamma (a + b - c) / (Real.Gamma a * Real.Gamma b)) *
        ordinaryHypergeometric (c - a) (c - b) (c - a - b + 1) (1 - x) :=
  Real.ordinaryHypergeometric_connection_one_sub hc hcab hx

/-! ### 2. Pochhammer Duplication and Binomial Sum/Difference Identities -/

/-- Even Pochhammer duplication identity `(2a)_{2k} = 2^{2k} (a)_k (a + 1/2)_k` over a
characteristic-zero field. -/
theorem ascPochhammer_two_mul_eval_two_mul {K : Type*} [Field K] [CharZero K] (a : K)
    (k : ℕ) :
    (ascPochhammer K (2 * k)).eval (2 * a) =
      2 ^ (2 * k) * (ascPochhammer K k).eval a * (ascPochhammer K k).eval (a + 1 / 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, ascPochhammer_succ_eval,
      ascPochhammer_succ_eval, ascPochhammer_succ_eval, ascPochhammer_succ_eval, ih]
    push_cast
    field_simp [two_ne_zero]
    ring

/-- Even factorial duplication `(2k)! = 2^{2k} (1/2)_k k!` over a characteristic-zero field. -/
theorem nat_factorial_two_mul_eq {K : Type*} [Field K] [CharZero K] (k : ℕ) :
    ((2 * k)! : K) = 2 ^ (2 * k) * (ascPochhammer K k).eval (1 / 2) * (k ! : K) := by
  have h := ascPochhammer_two_mul_eval_two_mul (K := K) (1 / 2) k
  rw [show 2 * (1 / 2 : K) = 1 by norm_num, show (1 / 2 : K) + 1 / 2 = 1 by norm_num,
    ascPochhammer_eval_one, ascPochhammer_eval_one] at h
  exact h

/-- Odd Pochhammer duplication identity `(2a)_{2k+1} = 2a * 2^{2k} (a + 1/2)_k (a + 1)_k` over a
characteristic-zero field. -/
theorem ascPochhammer_two_mul_add_one_eval_two_mul {K : Type*} [Field K] [CharZero K]
    (a : K) (k : ℕ) :
    (ascPochhammer K (2 * k + 1)).eval (2 * a) =
      2 * a * 2 ^ (2 * k) * (ascPochhammer K k).eval (a + 1 / 2) *
        (ascPochhammer K k).eval (a + 1) := by
  rw [eval_ascPochhammer_succ_left,
    show 2 * a + 1 = 2 * (a + 1 / 2) by ring, ascPochhammer_two_mul_eval_two_mul,
    show a + 1 / 2 + 1 / 2 = a + 1 by ring]
  ring

/-- Odd factorial duplication `(2k + 1)! = 2^{2k} (3/2)_k k!` over a characteristic-zero
field. -/
theorem nat_factorial_two_mul_add_one_eq {K : Type*} [Field K] [CharZero K] (k : ℕ) :
    ((2 * k + 1)! : K) = 2 ^ (2 * k) * (ascPochhammer K k).eval (3 / 2) * (k ! : K) := by
  have h := ascPochhammer_two_mul_add_one_eval_two_mul (K := K) (1 / 2) k
  rw [show 2 * (1 / 2 : K) = 1 by norm_num, show (1 / 2 : K) + 1 / 2 = 1 by norm_num,
    show (1 / 2 : K) + 1 = 3 / 2 by norm_num, ascPochhammer_eval_one,
    ascPochhammer_eval_one] at h
  simpa [one_mul, mul_assoc, mul_comm, mul_left_comm] using h

private lemma ascPochhammer_eval_re_pos_ne_zero (c : ℂ) (hc : 0 < c.re) (k : ℕ) :
    (ascPochhammer ℂ k).eval c ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨j, _, hj⟩
  have hre := congrArg Complex.re hj
  simp only [Complex.natCast_re, Complex.neg_re] at hre
  linarith [Nat.cast_nonneg (α := ℝ) j]

/-- Complex binomial sum identity on `‖z‖ < 1`:
`(1 + z)^(-2a) + (1 - z)^(-2a) = 2 * ₂F₁(a, a + 1/2; 1/2; z^2)`. -/
theorem cpow_add_cpow_eq_ordinaryHypergeometric (a : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    (1 + z) ^ (-2 * a) + (1 - z) ^ (-2 * a) =
      2 * ordinaryHypergeometric a (a + 1 / 2) (1 / 2) (z ^ 2) := by
  have hnz : ‖-z‖ < 1 := by simpa using hz
  have h1 := Complex.hasSum_one_sub_cpow_neg (2 * a) hnz
  have h2 := Complex.hasSum_one_sub_cpow_neg (2 * a) hz
  rw [sub_neg_eq_add, ← neg_mul] at h1
  rw [← neg_mul] at h2
  have hsum := h1.add h2
  have hz2 : ‖z ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg z) hz (by norm_num)
  have hhg := (hasSum_ordinaryHypergeometric a (a + 1 / 2) (1 / 2) hz2).mul_left 2
  have heven : (fun k : ℕ ↦ (ascPochhammer ℂ (2 * k)).eval (2 * a) / ((2 * k)! : ℂ) *
      (-z) ^ (2 * k) + (ascPochhammer ℂ (2 * k)).eval (2 * a) / ((2 * k)! : ℂ) * z ^ (2 * k)) =
      fun k : ℕ ↦ 2 * (ordinaryHypergeometricCoefficient a (a + 1 / 2) (1 / 2) k *
        (z ^ 2) ^ k) := by
    ext k
    have hpow : (-z) ^ (2 * k) = z ^ (2 * k) := by rw [pow_mul, neg_sq, ← pow_mul]
    have hpow2 : (z ^ 2) ^ k = z ^ (2 * k) := by rw [← pow_mul]
    have hhalf_ne : (ascPochhammer ℂ k).eval (1 / 2) ≠ 0 :=
      ascPochhammer_eval_re_pos_ne_zero (1 / 2) (by norm_num) k
    have hk_ne : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have h2k_ne : ((2 * k)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (2 * k).factorial_ne_zero
    rw [hpow, hpow2, ordinaryHypergeometricCoefficient, ascPochhammer_two_mul_eval_two_mul,
      nat_factorial_two_mul_eq]
    field_simp [hhalf_ne, hk_ne, h2k_ne]
    ring
  have hodd : (fun k : ℕ ↦ (ascPochhammer ℂ (2 * k + 1)).eval (2 * a) / ((2 * k + 1)! : ℂ) *
      (-z) ^ (2 * k + 1) + (ascPochhammer ℂ (2 * k + 1)).eval (2 * a) / ((2 * k + 1)! : ℂ) *
      z ^ (2 * k + 1)) = fun _ : ℕ ↦ (0 : ℂ) := by
    ext k
    have hpow : (-z) ^ (2 * k + 1) = -z ^ (2 * k + 1) := by
      rw [pow_succ, pow_mul, neg_sq, ← pow_mul, mul_neg, ← pow_succ]
    rw [hpow]
    ring
  have hs_even : Summable (fun k : ℕ ↦
      (ascPochhammer ℂ (2 * k)).eval (2 * a) / ((2 * k)! : ℂ) * (-z) ^ (2 * k) +
      (ascPochhammer ℂ (2 * k)).eval (2 * a) / ((2 * k)! : ℂ) * z ^ (2 * k)) := by
    rw [heven]; exact hhg.summable
  have hs_odd : Summable (fun k : ℕ ↦
      (ascPochhammer ℂ (2 * k + 1)).eval (2 * a) / ((2 * k + 1)! : ℂ) * (-z) ^ (2 * k + 1) +
      (ascPochhammer ℂ (2 * k + 1)).eval (2 * a) / ((2 * k + 1)! : ℂ) * z ^ (2 * k + 1)) := by
    rw [hodd]; exact summable_zero
  rw [← hsum.tsum_eq, ← tsum_even_add_odd hs_even hs_odd, heven, hodd, tsum_zero, add_zero,
    hhg.tsum_eq]

/-- Complex binomial difference identity on `‖z‖ < 1`:
`(1 + z)^(-2a) - (1 - z)^(-2a) = -4 * a * z * ₂F₁(a + 1/2, a + 1; 3/2; z^2)`. -/
theorem cpow_sub_cpow_eq_ordinaryHypergeometric (a : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    (1 + z) ^ (-2 * a) - (1 - z) ^ (-2 * a) =
      -4 * a * z * ordinaryHypergeometric (a + 1 / 2) (a + 1) (3 / 2) (z ^ 2) := by
  have hnz : ‖-z‖ < 1 := by simpa using hz
  have h1 := Complex.hasSum_one_sub_cpow_neg (2 * a) hnz
  have h2 := Complex.hasSum_one_sub_cpow_neg (2 * a) hz
  rw [sub_neg_eq_add, ← neg_mul] at h1
  rw [← neg_mul] at h2
  have hsub := h1.sub h2
  have hz2 : ‖z ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg z) hz (by norm_num)
  have hhg := (hasSum_ordinaryHypergeometric (a + 1 / 2) (a + 1) (3 / 2) hz2).mul_left
    (-4 * a * z)
  have heven : (fun k : ℕ ↦ (ascPochhammer ℂ (2 * k)).eval (2 * a) / ((2 * k)! : ℂ) *
      (-z) ^ (2 * k) - (ascPochhammer ℂ (2 * k)).eval (2 * a) / ((2 * k)! : ℂ) * z ^ (2 * k)) =
      fun _ : ℕ ↦ (0 : ℂ) := by
    ext k
    have hpow : (-z) ^ (2 * k) = z ^ (2 * k) := by rw [pow_mul, neg_sq, ← pow_mul]
    rw [hpow]
    ring
  have hodd : (fun k : ℕ ↦ (ascPochhammer ℂ (2 * k + 1)).eval (2 * a) / ((2 * k + 1)! : ℂ) *
      (-z) ^ (2 * k + 1) - (ascPochhammer ℂ (2 * k + 1)).eval (2 * a) / ((2 * k + 1)! : ℂ) *
      z ^ (2 * k + 1)) =
      fun k : ℕ ↦ (-4 * a * z) *
        (ordinaryHypergeometricCoefficient (a + 1 / 2) (a + 1) (3 / 2) k * (z ^ 2) ^ k) := by
    ext k
    have hpow : (-z) ^ (2 * k + 1) = -z ^ (2 * k + 1) := by
      rw [pow_succ, pow_mul, neg_sq, ← pow_mul, mul_neg, ← pow_succ]
    have hpow2 : z * (z ^ 2) ^ k = z ^ (2 * k + 1) := by
      rw [← pow_mul, pow_succ']
    have h3half_ne : (ascPochhammer ℂ k).eval (3 / 2) ≠ 0 :=
      ascPochhammer_eval_re_pos_ne_zero (3 / 2) (by norm_num) k
    have hk_ne : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    rw [hpow, ordinaryHypergeometricCoefficient, ascPochhammer_two_mul_add_one_eval_two_mul,
      nat_factorial_two_mul_add_one_eq]
    calc (2 * a * 2 ^ (2 * k) * (ascPochhammer ℂ k).eval (a + 1 / 2) *
            (ascPochhammer ℂ k).eval (a + 1)) /
            (2 ^ (2 * k) * (ascPochhammer ℂ k).eval (3 / 2) * (k ! : ℂ)) * -z ^ (2 * k + 1) -
          (2 * a * 2 ^ (2 * k) * (ascPochhammer ℂ k).eval (a + 1 / 2) *
            (ascPochhammer ℂ k).eval (a + 1)) /
            (2 ^ (2 * k) * (ascPochhammer ℂ k).eval (3 / 2) * (k ! : ℂ)) * z ^ (2 * k + 1)
        = (-4 * a * z ^ (2 * k + 1)) * ((ascPochhammer ℂ k).eval (a + 1 / 2) *
            (ascPochhammer ℂ k).eval (a + 1)) /
            ((ascPochhammer ℂ k).eval (3 / 2) * (k ! : ℂ)) := by
          field_simp [h3half_ne, hk_ne]; ring
      _ = _ := by rw [← hpow2]; field_simp [h3half_ne, hk_ne]
  have hs_even : Summable (fun k : ℕ ↦
      (ascPochhammer ℂ (2 * k)).eval (2 * a) / ((2 * k)! : ℂ) * (-z) ^ (2 * k) -
      (ascPochhammer ℂ (2 * k)).eval (2 * a) / ((2 * k)! : ℂ) * z ^ (2 * k)) := by
    rw [heven]; exact summable_zero
  have hs_odd : Summable (fun k : ℕ ↦
      (ascPochhammer ℂ (2 * k + 1)).eval (2 * a) / ((2 * k + 1)! : ℂ) * (-z) ^ (2 * k + 1) -
      (ascPochhammer ℂ (2 * k + 1)).eval (2 * a) / ((2 * k + 1)! : ℂ) * z ^ (2 * k + 1)) := by
    rw [hodd]; exact hhg.summable
  rw [← hsub.tsum_eq, ← tsum_even_add_odd hs_even hs_odd, heven, hodd, tsum_zero, zero_add,
    hhg.tsum_eq]

/-- Real binomial sum identity on `|x| < 1`:
`(1 + x)^(-2a) + (1 - x)^(-2a) = 2 * ₂F₁(a, a + 1/2; 1/2; x^2)`. -/
theorem rpow_add_rpow_eq_ordinaryHypergeometric (a : ℝ) {x : ℝ} (hx : |x| < 1) :
    (1 + x) ^ (-2 * a) + (1 - x) ^ (-2 * a) =
      2 * ordinaryHypergeometric a (a + 1 / 2) (1 / 2) (x ^ 2) := by
  have hx' := abs_lt.mp hx
  have hxC : ‖(x : ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_eq_abs] using hx
  have hC := cpow_add_cpow_eq_ordinaryHypergeometric (a : ℂ) hxC
  have hp1 : (1 + (x : ℂ)) ^ (-2 * (a : ℂ)) = (((1 + x) ^ (-2 * a) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add,
      show (-2 * (a : ℂ)) = ((-2 * a : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_cpow (by linarith)]
  have hp2 : (1 - (x : ℂ)) ^ (-2 * (a : ℂ)) = (((1 - x) ^ (-2 * a) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub,
      show (-2 * (a : ℂ)) = ((-2 * a : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_cpow (by linarith)]
  have hhg : ordinaryHypergeometric (a : ℂ) ((a : ℂ) + 1 / 2) (1 / 2) ((x : ℂ) ^ 2) =
      ((ordinaryHypergeometric a (a + 1 / 2) (1 / 2) (x ^ 2) : ℝ) : ℂ) := by
    have h := Complex.ordinaryHypergeometric_ofReal a (a + 1 / 2) (1 / 2) (x ^ 2)
    simpa [Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
      Complex.ofReal_pow] using h
  rw [hp1, hp2, hhg] at hC
  exact Complex.ofReal_injective (by push_cast; exact hC)

/-- Real binomial difference identity on `|x| < 1`:
`(1 + x)^(-2a) - (1 - x)^(-2a) = -4 * a * x * ₂F₁(a + 1/2, a + 1; 3/2; x^2)`. -/
theorem rpow_sub_rpow_eq_ordinaryHypergeometric (a : ℝ) {x : ℝ} (hx : |x| < 1) :
    (1 + x) ^ (-2 * a) - (1 - x) ^ (-2 * a) =
      -4 * a * x * ordinaryHypergeometric (a + 1 / 2) (a + 1) (3 / 2) (x ^ 2) := by
  have hx' := abs_lt.mp hx
  have hxC : ‖(x : ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_eq_abs] using hx
  have hC := cpow_sub_cpow_eq_ordinaryHypergeometric (a : ℂ) hxC
  have hp1 : (1 + (x : ℂ)) ^ (-2 * (a : ℂ)) = (((1 + x) ^ (-2 * a) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add,
      show (-2 * (a : ℂ)) = ((-2 * a : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_cpow (by linarith)]
  have hp2 : (1 - (x : ℂ)) ^ (-2 * (a : ℂ)) = (((1 - x) ^ (-2 * a) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub,
      show (-2 * (a : ℂ)) = ((-2 * a : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_cpow (by linarith)]
  have hhg : ordinaryHypergeometric ((a : ℂ) + 1 / 2) ((a : ℂ) + 1) (3 / 2) ((x : ℂ) ^ 2) =
      ((ordinaryHypergeometric (a + 1 / 2) (a + 1) (3 / 2) (x ^ 2) : ℝ) : ℂ) := by
    have h := Complex.ordinaryHypergeometric_ofReal (a + 1 / 2) (a + 1) (3 / 2) (x ^ 2)
    simpa [Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
      Complex.ofReal_pow] using h
  rw [hp1, hp2, hhg] at hC
  exact Complex.ofReal_injective (by push_cast; exact hC)

/-- Real cube-root binomial sum on `|x| < 1`:
`(1 + x)^(1/3) + (1 - x)^(1/3) = 2 * ₂F₁(-1/6, 1/3; 1/2; x^2)`. -/
theorem real_cbrt_add_cbrt {x : ℝ} (hx : |x| < 1) :
    (1 + x) ^ ((1 : ℝ) / 3) + (1 - x) ^ ((1 : ℝ) / 3) =
      2 * ordinaryHypergeometric (-1 / 6 : ℝ) (1 / 3) (1 / 2) (x ^ 2) := by
  have h := rpow_add_rpow_eq_ordinaryHypergeometric (-1 / 6) hx
  rw [show -2 * (-1 / 6 : ℝ) = 1 / 3 by norm_num,
    show (-1 / 6 : ℝ) + 1 / 2 = 1 / 3 by norm_num] at h
  exact h

/-- Real cube-root binomial difference on `|x| < 1`:
`(1 + x)^(1/3) - (1 - x)^(1/3) = (2/3) * x * ₂F₁(1/3, 5/6; 3/2; x^2)`. -/
theorem real_cbrt_sub_cbrt {x : ℝ} (hx : |x| < 1) :
    (1 + x) ^ ((1 : ℝ) / 3) - (1 - x) ^ ((1 : ℝ) / 3) =
      (2 / 3) * x * ordinaryHypergeometric (1 / 3 : ℝ) (5 / 6) (3 / 2) (x ^ 2) := by
  have h := rpow_sub_rpow_eq_ordinaryHypergeometric (-1 / 6) hx
  rw [show -2 * (-1 / 6 : ℝ) = 1 / 3 by norm_num,
    show (-1 / 6 : ℝ) + 1 / 2 = 1 / 3 by norm_num,
    show (-1 / 6 : ℝ) + 1 = 5 / 6 by norm_num,
    show -4 * (-1 / 6 : ℝ) * x = (2 / 3) * x by ring] at h
  exact h

/-- Signed cube-root sum specialization on `|x| < 1`. -/
theorem real_signedCbrt_add_signedCbrt {x : ℝ} (hx : |x| < 1) :
    Real.signedCbrt (1 + x) + Real.signedCbrt (1 - x) =
      2 * ordinaryHypergeometric (-1 / 6 : ℝ) (1 / 3) (1 / 2) (x ^ 2) := by
  have hx' := abs_lt.mp hx
  rw [Real.signedCbrt_of_nonneg (by linarith), Real.signedCbrt_of_nonneg (by linarith)]
  exact real_cbrt_add_cbrt hx

/-- Signed cube-root difference specialization on `|x| < 1`. -/
theorem real_signedCbrt_sub_signedCbrt {x : ℝ} (hx : |x| < 1) :
    Real.signedCbrt (1 + x) - Real.signedCbrt (1 - x) =
      (2 / 3) * x * ordinaryHypergeometric (1 / 3 : ℝ) (5 / 6) (3 / 2) (x ^ 2) := by
  have hx' := abs_lt.mp hx
  rw [Real.signedCbrt_of_nonneg (by linarith), Real.signedCbrt_of_nonneg (by linarith)]
  exact real_cbrt_sub_cbrt hx

/-- Complex cube-root binomial sum on `‖z‖ < 1`:
`(1 + z)^(1/3) + (1 - z)^(1/3) = 2 * ₂F₁(-1/6, 1/3; 1/2; z^2)`. -/
theorem complex_cpow_third_add {z : ℂ} (hz : ‖z‖ < 1) :
    (1 + z) ^ ((1 : ℂ) / 3) + (1 - z) ^ ((1 : ℂ) / 3) =
      2 * ordinaryHypergeometric (-1 / 6 : ℂ) (1 / 3) (1 / 2) (z ^ 2) := by
  have h := cpow_add_cpow_eq_ordinaryHypergeometric (-1 / 6 : ℂ) hz
  rw [show -2 * (-1 / 6 : ℂ) = 1 / 3 by ring, show (-1 / 6 : ℂ) + 1 / 2 = 1 / 3 by ring] at h
  exact h

/-- Complex cube-root binomial difference on `‖z‖ < 1`:
`(1 + z)^(1/3) - (1 - z)^(1/3) = (2/3) * z * ₂F₁(1/3, 5/6; 3/2; z^2)`. -/
theorem complex_cpow_third_sub {z : ℂ} (hz : ‖z‖ < 1) :
    (1 + z) ^ ((1 : ℂ) / 3) - (1 - z) ^ ((1 : ℂ) / 3) =
      (2 / 3) * z * ordinaryHypergeometric (1 / 3 : ℂ) (5 / 6) (3 / 2) (z ^ 2) := by
  have h := cpow_sub_cpow_eq_ordinaryHypergeometric (-1 / 6 : ℂ) hz
  rw [show -2 * (-1 / 6 : ℂ) = 1 / 3 by ring,
    show (-1 / 6 : ℂ) + 1 / 2 = 1 / 3 by ring,
    show (-1 / 6 : ℂ) + 1 = 5 / 6 by ring,
    show -4 * (-1 / 6 : ℂ) * z = (2 / 3) * z by ring] at h
  exact h

/-! ### 3. Uniqueness of Analytic Solutions to Gauss's Hypergeometric ODE -/

private lemma two_mul_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [Nat.choose_succ_succ, Nat.choose_one_right, mul_add, ih]
      simp only [Nat.add_sub_cancel]
      ring

private lemma iteratedDeriv_z_sub_z_sq_zero (i : ℕ) :
    iteratedDeriv i (fun z : ℂ ↦ z * (1 - z)) 0 =
      if i = 1 then 1 else if i = 2 then -2 else 0 := by
  have hfun : (fun z : ℂ ↦ z * (1 - z)) = fun z : ℂ ↦ z - z ^ 2 := by ext z; ring
  rw [hfun, iteratedDeriv_fun_sub (f := fun z : ℂ ↦ z) (g := fun z : ℂ ↦ z ^ 2)
      contDiffAt_id (contDiffAt_id.pow 2),
    iteratedDeriv_fun_id_zero, iteratedDeriv_fun_pow_zero]
  rcases eq_or_ne i 1 with rfl | h1
  · simp
  · rcases eq_or_ne i 2 with rfl | h2
    · simp
    · simp [h1, h2]

private lemma iteratedDeriv_z_one_sub_z_mul_deriv2 {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0)
    (n : ℕ) :
    iteratedDeriv n (fun z : ℂ ↦ z * (1 - z) * deriv (deriv g) z) 0 =
      (n : ℂ) * iteratedDeriv (n + 1) g 0 -
        (n : ℂ) * ((n : ℂ) - 1) * iteratedDeriv n g 0 := by
  have hd2 : AnalyticAt ℂ (deriv (deriv g)) 0 := hg.deriv.deriv
  have hpoly : ∀ m : ℕ, ContDiffAt ℂ m (fun z : ℂ ↦ z * (1 - z)) 0 := fun _ ↦ by fun_prop
  cases n with
  | zero =>
    rw [iteratedDeriv_zero]
    simp
  | succ n =>
    cases n with
    | zero =>
      rw [iteratedDeriv_fun_mul (hpoly 1) hd2.contDiffAt, sum_range_succ, sum_range_one]
      simp [iteratedDeriv_z_sub_z_sq_zero, iteratedDeriv_succ']
    | succ k =>
      rw [iteratedDeriv_fun_mul (hpoly (k + 2)) hd2.contDiffAt]
      rw [sum_range_succ', sum_range_succ', sum_range_succ']
      have hrest : ∑ x ∈ range k, ((k + 2).choose (x + 3) : ℂ) *
          iteratedDeriv (x + 3) (fun z : ℂ ↦ z * (1 - z)) 0 *
          iteratedDeriv (k + 2 - (x + 3)) (deriv (deriv g)) 0 = 0 := by
        refine sum_eq_zero fun x _ ↦ ?_
        rw [iteratedDeriv_z_sub_z_sq_zero]
        simp
      have hch : (((k + 2).choose 2 : ℕ) : ℂ) * (-2) =
          -(((k + 2 : ℕ) : ℂ) * (((k + 2 : ℕ) : ℂ) - 1)) := by
        have hnat : 2 * (k + 2).choose 2 = (k + 2) * (k + 1) := two_mul_choose_two (k + 2)
        have hC : (2 : ℂ) * ((k + 2).choose 2 : ℂ) = ((k + 2 : ℕ) : ℂ) * ((k + 1 : ℕ) : ℂ) := by
          exact_mod_cast hnat
        push_cast at hC ⊢
        linear_combination -hC
      rw [hrest, zero_add]
      simp only [Nat.zero_add, Nat.reduceAdd, Nat.choose_zero_right, Nat.choose_one_right,
        Nat.cast_one, iteratedDeriv_z_sub_z_sq_zero, Nat.sub_zero, Nat.add_sub_cancel_right]
      simp only [show ¬ (0 : ℕ) = 1 by omega, show ¬ (0 : ℕ) = 2 by omega,
        show ¬ (2 : ℕ) = 1 by omega, ↓reduceIte, mul_zero, zero_mul, add_zero, mul_one]
      rw [← iteratedDeriv_succ', ← iteratedDeriv_succ', ← iteratedDeriv_succ',
        ← iteratedDeriv_succ']
      rw [show k + 1 + 1 + 1 = k + 2 + 1 by omega, show k + 1 + 1 = k + 2 by omega,
        show k + 2 - 1 + 1 + 1 = k + 2 + 1 by omega]
      linear_combination (iteratedDeriv (k + 2) g 0) * hch

private lemma iteratedDeriv_lin_mul_deriv (α β : ℂ) {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0)
    (n : ℕ) :
    iteratedDeriv n (fun z : ℂ ↦ (α - β * z) * deriv g z) 0 =
      α * iteratedDeriv (n + 1) g 0 - (n : ℂ) * β * iteratedDeriv n g 0 := by
  have hd1 : AnalyticAt ℂ (deriv g) 0 := hg.deriv
  have hlin_fn : (fun z : ℂ ↦ α - β * z) = fun z : ℂ ↦ α + (-β) * z := by ext z; ring
  have hlin : ∀ i : ℕ, iteratedDeriv i (fun z : ℂ ↦ α - β * z) 0 =
      if i = 0 then α else if i = 1 then -β else 0 := fun i ↦ by
    cases i with
    | zero => simp [iteratedDeriv_zero]
    | succ m =>
      rw [hlin_fn, iteratedDeriv_const_add (Nat.succ_pos m),
        iteratedDeriv_const_mul_field (-β) (fun z : ℂ ↦ z), iteratedDeriv_fun_id_zero]
      cases m with
      | zero => simp
      | succ _ => simp
  have hpoly : ∀ m : ℕ, ContDiffAt ℂ m (fun z : ℂ ↦ α - β * z) 0 := fun _ ↦ by fun_prop
  cases n with
  | zero =>
    rw [iteratedDeriv_zero, iteratedDeriv_one]
    simp
  | succ k =>
    rw [iteratedDeriv_fun_mul (hpoly (k + 1)) hd1.contDiffAt, sum_range_succ', sum_range_succ']
    have hrest : ∑ x ∈ range k, ((k + 1).choose (x + 2) : ℂ) *
        iteratedDeriv (x + 2) (fun z : ℂ ↦ α - β * z) 0 *
        iteratedDeriv (k + 1 - (x + 2)) (deriv g) 0 = 0 := by
      refine sum_eq_zero fun x _ ↦ ?_
      rw [hlin]
      simp
    rw [hrest, zero_add]
    simp only [Nat.zero_add, hlin, Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one,
      one_mul, Nat.sub_zero, Nat.add_sub_cancel_right, ↓reduceIte, show ¬ (1 : ℕ) = 0 by omega]
    rw [← iteratedDeriv_succ', ← iteratedDeriv_succ']
    push_cast
    ring

private lemma iteratedDeriv_succ_of_gauss_ode {a b c : ℂ} {g : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g (Metric.ball 0 1))
    (hode : ∀ z ∈ Metric.ball 0 1,
      z * (1 - z) * deriv (deriv g) z + (c - (a + b + 1) * z) * deriv g z -
        a * b * g z = 0)
    (n : ℕ) :
    (c + n) * iteratedDeriv (n + 1) g 0 = (a + n) * (b + n) * iteratedDeriv n g 0 := by
  have hg0 : AnalyticAt ℂ g 0 := hg 0 (Metric.mem_ball_self zero_lt_one)
  have hev : (fun z : ℂ ↦ z * (1 - z) * deriv (deriv g) z +
      (c - (a + b + 1) * z) * deriv g z - a * b * g z) =ᶠ[𝓝 0] 0 := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one)] with z hz
    exact hode z hz
  have hzero := hev.iteratedDeriv_eq n
  rw [iteratedDeriv_const_zero] at hzero
  have h1 : ContDiffAt ℂ n (fun z : ℂ ↦ z * (1 - z) * deriv (deriv g) z) 0 :=
    ((by fun_prop : ContDiffAt ℂ n (fun z : ℂ ↦ z * (1 - z)) 0).mul hg0.deriv.deriv.contDiffAt)
  have h2 : ContDiffAt ℂ n (fun z : ℂ ↦ (c - (a + b + 1) * z) * deriv g z) 0 :=
    ((by fun_prop : ContDiffAt ℂ n (fun z : ℂ ↦ c - (a + b + 1) * z) 0).mul
      hg0.deriv.contDiffAt)
  have h3 : ContDiffAt ℂ n (fun z : ℂ ↦ a * b * g z) 0 :=
    contDiffAt_const.mul hg0.contDiffAt
  rw [iteratedDeriv_fun_sub (h1.add h2) h3, iteratedDeriv_fun_add h1 h2,
    iteratedDeriv_z_one_sub_z_mul_deriv2 hg0 n,
    iteratedDeriv_lin_mul_deriv c (a + b + 1) hg0 n,
    iteratedDeriv_const_mul_field] at hzero
  linear_combination hzero

/-- **Gauss hypergeometric ODE uniqueness on the unit disk**: if `g` is holomorphic on
`Metric.ball 0 1`, satisfies `g 0 = 1`, `c ∉ -ℕ`, and solves Gauss's hypergeometric differential
equation on `Metric.ball 0 1`, then `g z = ₂F₁(a, b; c; z)` on `Metric.ball 0 1`. -/
theorem eq_ordinaryHypergeometric_of_ode {a b c : ℂ} (hc : ∀ n : ℕ, c + n ≠ 0)
    {g : ℂ → ℂ} (hg_ana : AnalyticOnNhd ℂ g (Metric.ball 0 1)) (hg0 : g 0 = 1)
    (hode : ∀ z ∈ Metric.ball 0 1,
      z * (1 - z) * deriv (deriv g) z + (c - (a + b + 1) * z) * deriv g z -
        a * b * g z = 0)
    {z : ℂ} (hz : z ∈ Metric.ball 0 1) :
    g z = ordinaryHypergeometric a b c z := by
  let f : ℂ → ℂ := ordinaryHypergeometric a b c
  have hf_ana : AnalyticOnNhd ℂ f (Metric.ball 0 1) :=
    analyticOnNhd_ordinaryHypergeometric_ball a b hc
  have hf_ode : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      w * (1 - w) * deriv (deriv f) w + (c - (a + b + 1) * w) * deriv f w -
        a * b * f w = 0 := fun w hw ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hw
    exact ordinaryHypergeometric_ode a b hc hw
  have hiter : ∀ n : ℕ, iteratedDeriv n g 0 = iteratedDeriv n f 0 := by
    intro n
    induction n with
    | zero =>
      simp [iteratedDeriv_zero, hg0, f]
    | succ n ih =>
      have hg_rec := iteratedDeriv_succ_of_gauss_ode hg_ana hode n
      have hf_rec := iteratedDeriv_succ_of_gauss_ode hf_ana hf_ode n
      rw [ih] at hg_rec
      exact mul_left_cancel₀ (hc n) (hg_rec.trans hf_rec.symm)
  have hg_ps := (hg_ana 0 (Metric.mem_ball_self zero_lt_one)).hasFPowerSeriesAt
  have hf_ps := (hf_ana 0 (Metric.mem_ball_self zero_lt_one)).hasFPowerSeriesAt
  obtain ⟨rg, hrg⟩ := hg_ps
  obtain ⟨rf, hrf⟩ := hf_ps
  have hps_eq :
      FormalMultilinearSeries.ofScalars ℂ (fun n ↦ iteratedDeriv n g 0 / n.factorial) =
        FormalMultilinearSeries.ofScalars ℂ (fun n ↦ iteratedDeriv n f 0 / n.factorial) := by
    ext n; simp [hiter n]
  rw [hps_eq] at hrg
  have hr_pos : 0 < min rg rf := lt_min hrg.r_pos hrf.r_pos
  have hev : g =ᶠ[𝓝 (0 : ℂ)] f := by
    filter_upwards [Metric.isOpen_eball.mem_nhds
      (Metric.mem_eball_self hr_pos)] with w hw
    have hwg : w ∈ Metric.eball (0 : ℂ) rg := Metric.eball_subset_eball (min_le_left _ _) hw
    have hwf : w ∈ Metric.eball (0 : ℂ) rf := Metric.eball_subset_eball (min_le_right _ _) hw
    simpa only [zero_add] using (hrg.hasSum hwg).unique (hrf.hasSum hwf)
  exact hg_ana.eqOn_of_preconnected_of_eventuallyEq hf_ana
    (convex_ball (0 : ℂ) 1).isPreconnected (Metric.mem_ball_self zero_lt_one) hev hz

/-! ### 4. Cubic Hypergeometric Identities -/

/-- Birkeland's algebraic function `Z(w) = (1 + (1 - w)^(1/2)) / 2` on `ℂ`. -/
def birkelandZ (w : ℂ) : ℂ :=
  (1 + (1 - w) ^ ((1 : ℂ) / 2)) / 2

/-- Definitional expansion of `birkelandZ`. -/
theorem birkelandZ_def :
    birkelandZ = fun w : ℂ ↦ (1 + (1 - w) ^ ((1 : ℂ) / 2)) / 2 := by rfl

/-- Pointwise evaluation of `birkelandZ`. -/
@[simp]
theorem birkelandZ_apply (w : ℂ) :
    birkelandZ w = (1 + (1 - w) ^ ((1 : ℂ) / 2)) / 2 := by rfl

/-- Evaluation at the origin: `birkelandZ 0 = 1`. -/
theorem birkelandZ_zero : birkelandZ 0 = 1 := by
  simp [birkelandZ_apply]

private lemma cpow_one_div_two_re_pos {u : ℂ} (hu : 0 < u.re) :
    0 < (u ^ ((1 : ℂ) / 2)).re := by
  have hu0 : u ≠ 0 := fun h ↦ by simp [h] at hu
  rw [Complex.cpow_def_of_ne_zero hu0, Complex.exp_re]
  have harg : |u.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hu)
  have him : (Complex.log u * ((1 : ℂ) / 2)).im = u.arg / 2 := by
    have hre : ((1 : ℂ) / 2).re = 1 / 2 := by norm_num
    have him' : ((1 : ℂ) / 2).im = 0 := by norm_num
    rw [Complex.mul_im, Complex.log_im, hre, him']
    ring
  rw [him]
  have hcos : 0 < Real.cos (u.arg / 2) := Real.cos_pos_of_mem_Ioo (by
    obtain ⟨h1, h2⟩ := abs_lt.mp harg
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
  exact mul_pos (Real.exp_pos _) hcos

/-- On `‖w‖ < 1`, `(birkelandZ w).re > 1 / 2`. -/
theorem re_birkelandZ_gt_half {w : ℂ} (hw : ‖w‖ < 1) : 1 / 2 < (birkelandZ w).re := by
  have hre : 0 < ((1 - w) ^ ((1 : ℂ) / 2)).re :=
    cpow_one_div_two_re_pos (Complex.re_one_sub_pos_of_norm_lt_one hw)
  rw [birkelandZ_apply]
  have hcalc : ((1 + (1 - w) ^ ((1 : ℂ) / 2)) / 2).re =
      (1 + ((1 - w) ^ ((1 : ℂ) / 2)).re) / 2 := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_re, Complex.add_re,
      Complex.one_re]
  rw [hcalc]
  linarith

/-- On `‖w‖ < 1`, `birkelandZ w` lies in `Complex.slitPlane`. -/
theorem birkelandZ_slitPlane {w : ℂ} (hw : ‖w‖ < 1) : birkelandZ w ∈ Complex.slitPlane :=
  Or.inl (by linarith [re_birkelandZ_gt_half hw])

/-- On `‖w‖ < 1`, `birkelandZ w ≠ 0`. -/
theorem birkelandZ_ne_zero {w : ℂ} (hw : ‖w‖ < 1) : birkelandZ w ≠ 0 :=
  Complex.slitPlane_ne_zero (birkelandZ_slitPlane hw)

private lemma cpow_half_sq (u : ℂ) : (u ^ ((1 : ℂ) / 2)) ^ 2 = u := by
  by_cases hu : u = 0
  · subst hu; simp
  · rw [sq, ← Complex.cpow_add _ _ hu]
    norm_num

/-- Quadratic equation satisfied by `birkelandZ`: `Z(w)^2 - Z(w) + w / 4 = 0`. -/
theorem birkelandZ_sq_sub_birkelandZ_add (w : ℂ) :
    (birkelandZ w) ^ 2 - birkelandZ w + w / 4 = 0 := by
  rw [birkelandZ_apply]
  have hs := cpow_half_sq (1 - w)
  linear_combination hs / 4

private lemma hasDerivAt_birkelandZ {w : ℂ} (hw : ‖w‖ < 1) :
    HasDerivAt birkelandZ (-1 / (4 * (2 * birkelandZ w - 1))) w := by
  have h1w_slit : 1 - w ∈ Complex.slitPlane := Complex.slitPlane_one_sub_of_norm_lt_one hw
  have h1w_ne : 1 - w ≠ 0 := Complex.slitPlane_ne_zero h1w_slit
  have hs_ne : (1 - w) ^ ((1 : ℂ) / 2) ≠ 0 := by
    intro h0
    have hsq := cpow_half_sq (1 - w)
    rw [h0, zero_pow two_ne_zero] at hsq
    exact h1w_ne hsq.symm
  have hs_eq : 2 * birkelandZ w - 1 = (1 - w) ^ ((1 : ℂ) / 2) := by
    rw [birkelandZ_apply]; ring
  have hcpow : HasDerivAt (fun u : ℂ ↦ (1 - u) ^ ((1 : ℂ) / 2))
      (((1 : ℂ) / 2) * (1 - w) ^ ((1 : ℂ) / 2 - 1) * (-1)) w := by
    have hcomp := (Complex.hasStrictDerivAt_cpow_const h1w_slit (c := (1 : ℂ) / 2)).hasDerivAt.comp
      w ((hasDerivAt_id w).const_sub 1)
    simpa [Function.comp_def] using hcomp
  have hz : HasDerivAt birkelandZ
      (((1 : ℂ) / 2) * (1 - w) ^ ((1 : ℂ) / 2 - 1) * (-1) / 2) w := by
    rw [birkelandZ_def]
    exact (hcpow.const_add 1).div_const 2
  refine hz.congr_deriv ?_
  have hinv : (1 - w) ^ ((1 : ℂ) / 2 - 1) = ((1 - w) ^ ((1 : ℂ) / 2))⁻¹ := by
    rw [show (1 : ℂ) / 2 - 1 = -((1 : ℂ) / 2) by ring, Complex.cpow_neg]
  rw [hinv, hs_eq]
  field_simp [hs_ne]
  norm_num

/-- `birkelandZ` is holomorphic on `Metric.ball 0 1`. -/
theorem analyticOnNhd_birkelandZ : AnalyticOnNhd ℂ birkelandZ (Metric.ball 0 1) := by
  have hdiff : DifferentiableOn ℂ birkelandZ (Metric.ball 0 1) := fun w hw ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hw
    exact (hasDerivAt_birkelandZ hw).differentiableAt.differentiableWithinAt
  exact hdiff.analyticOnNhd Metric.isOpen_ball

private lemma hasDerivAt_birkelandZ_cpow (r : ℂ) {u : ℂ} (hu : ‖u‖ < 1) :
    HasDerivAt (fun v : ℂ ↦ (birkelandZ v) ^ r)
      (-r / (4 * birkelandZ u * (2 * birkelandZ u - 1)) * (birkelandZ u) ^ r) u := by
  have hu_slit : birkelandZ u ∈ Complex.slitPlane := birkelandZ_slitPlane hu
  have hu_ne : birkelandZ u ≠ 0 := birkelandZ_ne_zero hu
  have hcomp := (Complex.hasStrictDerivAt_cpow_const hu_slit (c := r)).hasDerivAt.comp u
    (hasDerivAt_birkelandZ hu)
  refine hcomp.congr_deriv ?_
  have hsub : (birkelandZ u) ^ (r - 1) = (birkelandZ u) ^ r / birkelandZ u := by
    rw [Complex.cpow_sub _ _ hu_ne, Complex.cpow_one]
  have hs_u : 2 * birkelandZ u - 1 ≠ 0 := fun h0 ↦ by
    have hsq : (2 * birkelandZ u - 1) ^ 2 = 1 - u := by
      linear_combination 4 * birkelandZ_sq_sub_birkelandZ_add u
    rw [h0, zero_pow two_ne_zero] at hsq
    exact Complex.slitPlane_ne_zero (Complex.slitPlane_one_sub_of_norm_lt_one hu) hsq.symm
  rw [hsub]
  field_simp [hu_ne, hs_u]

private lemma analyticOnNhd_birkelandZ_cpow (r : ℂ) :
    AnalyticOnNhd ℂ (fun v : ℂ ↦ (birkelandZ v) ^ r) (Metric.ball 0 1) := by
  have hdiff : DifferentiableOn ℂ (fun v : ℂ ↦ (birkelandZ v) ^ r) (Metric.ball 0 1) :=
    fun u hu ↦ by
      rw [Metric.mem_ball, dist_zero_right] at hu
      exact (hasDerivAt_birkelandZ_cpow r hu).differentiableAt.differentiableWithinAt
  exact hdiff.analyticOnNhd Metric.isOpen_ball

private lemma birkelandZ_cpow_derivs (r : ℂ) {w : ℂ} (hw : ‖w‖ < 1) :
    deriv (fun u : ℂ ↦ (birkelandZ u) ^ r) w =
      -r / (4 * birkelandZ w * (2 * birkelandZ w - 1)) * (birkelandZ w) ^ r ∧
    deriv (deriv (fun u : ℂ ↦ (birkelandZ u) ^ r)) w =
      (r * (r - 1) / (16 * (birkelandZ w) ^ 2 * (1 - w)) -
        r / (8 * birkelandZ w * (2 * birkelandZ w - 1) ^ 3)) * (birkelandZ w) ^ r := by
  have hz_ne : birkelandZ w ≠ 0 := birkelandZ_ne_zero hw
  have h1w_ne : 1 - w ≠ 0 := Complex.slitPlane_ne_zero (Complex.slitPlane_one_sub_of_norm_lt_one hw)
  have hs_sq : (2 * birkelandZ w - 1) ^ 2 = 1 - w := by
    linear_combination 4 * birkelandZ_sq_sub_birkelandZ_add w
  have hs_ne : 2 * birkelandZ w - 1 ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow two_ne_zero] at hs_sq
    exact h1w_ne hs_sq.symm
  have hd1 := (hasDerivAt_birkelandZ_cpow r hw).deriv
  have hev : deriv (fun v : ℂ ↦ (birkelandZ v) ^ r) =ᶠ[𝓝 w]
      fun u : ℂ ↦ -r / (4 * birkelandZ u * (2 * birkelandZ u - 1)) * (birkelandZ u) ^ r := by
    filter_upwards [Metric.isOpen_ball.mem_nhds
      (show w ∈ Metric.ball (0 : ℂ) 1 by simpa [Metric.mem_ball, dist_zero_right] using hw)]
      with u hu
    rw [Metric.mem_ball, dist_zero_right] at hu
    exact (hasDerivAt_birkelandZ_cpow r hu).deriv
  have hden : HasDerivAt (fun u : ℂ ↦ 4 * birkelandZ u * (2 * birkelandZ u - 1))
      (4 * (-1 / (4 * (2 * birkelandZ w - 1))) * (2 * birkelandZ w - 1) +
        4 * birkelandZ w * (2 * (-1 / (4 * (2 * birkelandZ w - 1))))) w :=
    ((hasDerivAt_birkelandZ hw).const_mul 4).mul
      (((hasDerivAt_birkelandZ hw).const_mul 2).sub_const 1)
  have hden_ne : 4 * birkelandZ w * (2 * birkelandZ w - 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hz_ne) hs_ne
  have hcoeff := (hden.inv hden_ne).const_mul (-r)
  have hprod := hcoeff.mul (hasDerivAt_birkelandZ_cpow r hw)
  refine ⟨hd1, ((hprod.congr_of_eventuallyEq hev).congr_deriv ?_).deriv⟩
  have hs_ne' : -1 + birkelandZ w * 2 ≠ 0 := fun h ↦ hs_ne (by linear_combination h)
  simp only [Pi.inv_apply]
  rw [← hs_sq]
  field_simp [hz_ne, hs_ne, hs_ne']
  ring

/-- Cubic Birkeland identity: `₂F₁(-1/6, 1/3; 2/3; w) = ((1 + (1 - w)^(1/2)) / 2)^(1/3)` on
`‖w‖ < 1`. -/
theorem ordinaryHypergeometric_neg_sixth_third_two_thirds {w : ℂ} (hw : ‖w‖ < 1) :
    ordinaryHypergeometric (-1 / 6 : ℂ) (1 / 3) (2 / 3) w =
      (birkelandZ w) ^ ((1 : ℂ) / 3) := by
  let g : ℂ → ℂ := fun u ↦ (birkelandZ u) ^ ((1 : ℂ) / 3)
  have hg_ana : AnalyticOnNhd ℂ g (Metric.ball 0 1) := analyticOnNhd_birkelandZ_cpow ((1 : ℂ) / 3)
  have hg0 : g 0 = 1 := by simp [g]
  have hc : ∀ n : ℕ, (2 / 3 : ℂ) + n ≠ 0 := fun n h ↦ by
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at hre
    have h23 : ((2 / 3 : ℂ)).re = 2 / 3 := by norm_num
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hode : ∀ u ∈ Metric.ball (0 : ℂ) 1,
      u * (1 - u) * deriv (deriv g) u +
        ((2 / 3 : ℂ) - ((-1 / 6 : ℂ) + 1 / 3 + 1) * u) * deriv g u -
        (-1 / 6 : ℂ) * (1 / 3) * g u = 0 := by
    intro u hu
    rw [Metric.mem_ball, dist_zero_right] at hu
    obtain ⟨hd1, hd2⟩ := birkelandZ_cpow_derivs ((1 : ℂ) / 3) hu
    have hz_ne : birkelandZ u ≠ 0 := birkelandZ_ne_zero hu
    have h1u_ne : 1 - u ≠ 0 :=
      Complex.slitPlane_ne_zero (Complex.slitPlane_one_sub_of_norm_lt_one hu)
    have hquad := birkelandZ_sq_sub_birkelandZ_add u
    have hs_sq : (2 * birkelandZ u - 1) ^ 2 = 1 - u := by linear_combination 4 * hquad
    have hs_ne : 2 * birkelandZ u - 1 ≠ 0 := fun h0 ↦ by
      rw [h0, zero_pow two_ne_zero] at hs_sq
      exact h1u_ne hs_sq.symm
    change u * (1 - u) * deriv (deriv (fun v ↦ (birkelandZ v) ^ ((1 : ℂ) / 3))) u +
      ((2 / 3 : ℂ) - (-1 / 6 + 1 / 3 + 1) * u) *
        deriv (fun v ↦ (birkelandZ v) ^ ((1 : ℂ) / 3)) u -
      (-1 / 6 : ℂ) * (1 / 3) * g u = 0
    rw [hd1, hd2]
    dsimp only [g]
    generalize (birkelandZ u) ^ ((1 : ℂ) / 3) = zp
    generalize birkelandZ u = z at hz_ne hquad hs_sq hs_ne ⊢
    have hu_eq : u = 4 * z * (1 - z) := by linear_combination 4 * hquad
    have hs_ne' : -1 + z * 2 ≠ 0 := fun h ↦ hs_ne (by linear_combination h)
    rw [← hs_sq, hu_eq]
    field_simp [hz_ne, hs_ne, hs_ne']
    linear_combination -1536 * zp * z * (mul_inv_cancel₀ hs_ne')
  exact (eq_ordinaryHypergeometric_of_ode hc hg_ana hg0 hode
    (by simpa [Metric.mem_ball, dist_zero_right] using hw)).symm

/-- Reciprocal cubic Birkeland identity: `₂F₁(1/6, 2/3; 4/3; w) = ((1 + (1 - w)^(1/2)) / 2)^(-1/3)`
on `‖w‖ < 1`. -/
theorem ordinaryHypergeometric_sixth_two_thirds_four_thirds {w : ℂ} (hw : ‖w‖ < 1) :
    ordinaryHypergeometric (1 / 6 : ℂ) (2 / 3) (4 / 3) w =
      (birkelandZ w) ^ (-(1 : ℂ) / 3) := by
  let g : ℂ → ℂ := fun u ↦ (birkelandZ u) ^ (-(1 : ℂ) / 3)
  have hg_ana : AnalyticOnNhd ℂ g (Metric.ball 0 1) :=
    analyticOnNhd_birkelandZ_cpow (-(1 : ℂ) / 3)
  have hg0 : g 0 = 1 := by simp [g]
  have hc : ∀ n : ℕ, (4 / 3 : ℂ) + n ≠ 0 := fun n h ↦ by
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at hre
    have h43 : ((4 / 3 : ℂ)).re = 4 / 3 := by norm_num
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hode : ∀ u ∈ Metric.ball (0 : ℂ) 1,
      u * (1 - u) * deriv (deriv g) u +
        ((4 / 3 : ℂ) - ((1 / 6 : ℂ) + 2 / 3 + 1) * u) * deriv g u -
        (1 / 6 : ℂ) * (2 / 3) * g u = 0 := by
    intro u hu
    rw [Metric.mem_ball, dist_zero_right] at hu
    obtain ⟨hd1, hd2⟩ := birkelandZ_cpow_derivs (-(1 : ℂ) / 3) hu
    have hz_ne : birkelandZ u ≠ 0 := birkelandZ_ne_zero hu
    have h1u_ne : 1 - u ≠ 0 :=
      Complex.slitPlane_ne_zero (Complex.slitPlane_one_sub_of_norm_lt_one hu)
    have hquad := birkelandZ_sq_sub_birkelandZ_add u
    have hs_sq : (2 * birkelandZ u - 1) ^ 2 = 1 - u := by linear_combination 4 * hquad
    have hs_ne : 2 * birkelandZ u - 1 ≠ 0 := fun h0 ↦ by
      rw [h0, zero_pow two_ne_zero] at hs_sq
      exact h1u_ne hs_sq.symm
    change u * (1 - u) * deriv (deriv (fun v ↦ (birkelandZ v) ^ (-(1 : ℂ) / 3))) u +
      ((4 / 3 : ℂ) - (1 / 6 + 2 / 3 + 1) * u) *
        deriv (fun v ↦ (birkelandZ v) ^ (-(1 : ℂ) / 3)) u -
      (1 / 6 : ℂ) * (2 / 3) * g u = 0
    rw [hd1, hd2]
    dsimp only [g]
    generalize (birkelandZ u) ^ (-(1 : ℂ) / 3) = zp
    generalize birkelandZ u = z at hz_ne hquad hs_sq hs_ne ⊢
    have hu_eq : u = 4 * z * (1 - z) := by linear_combination 4 * hquad
    have hs_ne' : -1 + z * 2 ≠ 0 := fun h ↦ hs_ne (by linear_combination h)
    rw [← hs_sq, hu_eq]
    field_simp [hz_ne, hs_ne, hs_ne']
    linear_combination 768 * zp * z * (mul_inv_cancel₀ hs_ne')
  exact (eq_ordinaryHypergeometric_of_ode hc hg_ana hg0 hode
    (by simpa [Metric.mem_ball, dist_zero_right] using hw)).symm

/-- Product identity on `‖w‖ < 1`: `₂F₁(-1/6, 1/3; 2/3; w) * ₂F₁(1/6, 2/3; 4/3; w) = 1`. -/
theorem ordinaryHypergeometric_birkeland_prod_eq_one {w : ℂ} (hw : ‖w‖ < 1) :
    ordinaryHypergeometric (-1 / 6 : ℂ) (1 / 3) (2 / 3) w *
      ordinaryHypergeometric (1 / 6 : ℂ) (2 / 3) (4 / 3) w = 1 := by
  rw [ordinaryHypergeometric_neg_sixth_third_two_thirds hw,
    ordinaryHypergeometric_sixth_two_thirds_four_thirds hw,
    ← Complex.cpow_add _ _ (birkelandZ_ne_zero hw),
    show (1 : ℂ) / 3 + -(1 : ℂ) / 3 = 0 by ring, Complex.cpow_zero]

/-- Real specialization of the Birkeland product identity on `|x| < 1`. -/
theorem real_ordinaryHypergeometric_birkeland_prod_eq_one {x : ℝ} (hx : |x| < 1) :
    ordinaryHypergeometric (-1 / 6 : ℝ) (1 / 3) (2 / 3) x *
      ordinaryHypergeometric (1 / 6 : ℝ) (2 / 3) (4 / 3) x = 1 := by
  have hxC : ‖(x : ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_eq_abs] using hx
  have hC := ordinaryHypergeometric_birkeland_prod_eq_one hxC
  have h1 : ordinaryHypergeometric (-1 / 6 : ℂ) (1 / 3) (2 / 3) (x : ℂ) =
      ((ordinaryHypergeometric (-1 / 6 : ℝ) (1 / 3) (2 / 3) x : ℝ) : ℂ) := by
    simpa [Complex.ofReal_div, Complex.ofReal_neg] using
      Complex.ordinaryHypergeometric_ofReal (-1 / 6) (1 / 3) (2 / 3) x
  have h2 : ordinaryHypergeometric (1 / 6 : ℂ) (2 / 3) (4 / 3) (x : ℂ) =
      ((ordinaryHypergeometric (1 / 6 : ℝ) (2 / 3) (4 / 3) x : ℝ) : ℂ) := by
    simpa [Complex.ofReal_div] using
      Complex.ordinaryHypergeometric_ofReal (1 / 6) (2 / 3) (4 / 3) x
  rw [h1, h2, ← Complex.ofReal_mul, ← Complex.ofReal_one] at hC
  exact Complex.ofReal_injective hC

private lemma cpow_third_cube {z : ℂ} (hz : z ≠ 0) : (z ^ ((1 : ℂ) / 3)) ^ 3 = z := by
  rw [pow_three, ← mul_assoc, ← Complex.cpow_add _ _ hz, ← Complex.cpow_add _ _ hz]
  norm_num

private lemma cpow_neg_third_cube {z : ℂ} (hz : z ≠ 0) : (z ^ (-(1 : ℂ) / 3)) ^ 3 = z⁻¹ := by
  rw [pow_three, ← mul_assoc, ← Complex.cpow_add _ _ hz, ← Complex.cpow_add _ _ hz,
    show -(1 : ℂ) / 3 + -(1 : ℂ) / 3 + -(1 : ℂ) / 3 = -1 by ring, Complex.cpow_neg_one]

/-- Cubic sum identity on `‖w‖ < 1`:
`(₂F₁(-1/6, 1/3; 2/3; w))^3 + (w / 4) * (₂F₁(1/6, 2/3; 4/3; w))^3 = 1`. -/
theorem ordinaryHypergeometric_birkeland_cube_sum_eq_one {w : ℂ} (hw : ‖w‖ < 1) :
    (ordinaryHypergeometric (-1 / 6 : ℂ) (1 / 3) (2 / 3) w) ^ 3 +
      (w / 4) * (ordinaryHypergeometric (1 / 6 : ℂ) (2 / 3) (4 / 3) w) ^ 3 = 1 := by
  have hz_ne : birkelandZ w ≠ 0 := birkelandZ_ne_zero hw
  rw [ordinaryHypergeometric_neg_sixth_third_two_thirds hw,
    ordinaryHypergeometric_sixth_two_thirds_four_thirds hw,
    cpow_third_cube hz_ne, cpow_neg_third_cube hz_ne]
  have hquad := birkelandZ_sq_sub_birkelandZ_add w
  field_simp [hz_ne]
  linear_combination 4 * hquad

/-- Real specialization of the Birkeland cubic sum identity on `|x| < 1`. -/
theorem real_ordinaryHypergeometric_birkeland_cube_sum_eq_one {x : ℝ} (hx : |x| < 1) :
    (ordinaryHypergeometric (-1 / 6 : ℝ) (1 / 3) (2 / 3) x) ^ 3 +
      (x / 4) * (ordinaryHypergeometric (1 / 6 : ℝ) (2 / 3) (4 / 3) x) ^ 3 = 1 := by
  have hxC : ‖(x : ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_eq_abs] using hx
  have hC := ordinaryHypergeometric_birkeland_cube_sum_eq_one hxC
  have h1 : ordinaryHypergeometric (-1 / 6 : ℂ) (1 / 3) (2 / 3) (x : ℂ) =
      ((ordinaryHypergeometric (-1 / 6 : ℝ) (1 / 3) (2 / 3) x : ℝ) : ℂ) := by
    simpa [Complex.ofReal_div, Complex.ofReal_neg] using
      Complex.ordinaryHypergeometric_ofReal (-1 / 6) (1 / 3) (2 / 3) x
  have h2 : ordinaryHypergeometric (1 / 6 : ℂ) (2 / 3) (4 / 3) (x : ℂ) =
      ((ordinaryHypergeometric (1 / 6 : ℝ) (2 / 3) (4 / 3) x : ℝ) : ℂ) := by
    simpa [Complex.ofReal_div] using
      Complex.ordinaryHypergeometric_ofReal (1 / 6) (2 / 3) (4 / 3) x
  rw [h1, h2] at hC
  exact Complex.ofReal_injective (by push_cast; exact hC)

private lemma ascPochhammer_three_halves_eq (n : ℕ) :
    (ascPochhammer ℂ n).eval (3 / 2 : ℂ) =
      (1 + 2 * (n : ℂ)) * (ascPochhammer ℂ n).eval (1 / 2 : ℂ) := by
  have h := eval_ascPochhammer_succ_left n (1 / 2 : ℂ)
  rw [show (1 / 2 : ℂ) + 1 = 3 / 2 by norm_num, ascPochhammer_succ_eval] at h
  linear_combination -2 * h

/-- Domain-1 Birkeland quadratic identity on `‖w‖ < 1`:
`(₂F₁(-1/6, 1/6; 1/2; w))^2 + (w / 9) * (₂F₁(1/3, 2/3; 3/2; w))^2 = 1`. -/
theorem ordinaryHypergeometric_birkeland_trig_sq {w : ℂ} (hw : ‖w‖ < 1) :
    (ordinaryHypergeometric (-1 / 6 : ℂ) (1 / 6) (1 / 2) w) ^ 2 +
      (w / 9) * (ordinaryHypergeometric (1 / 3 : ℂ) (2 / 3) (3 / 2) w) ^ 2 = 1 := by
  let F₂ : ℂ → ℂ := ordinaryHypergeometric (-1 / 6 : ℂ) (1 / 6) (1 / 2)
  let F₁ : ℂ → ℂ := ordinaryHypergeometric (1 / 3 : ℂ) (2 / 3) (3 / 2)
  let H : ℂ → ℂ := fun u ↦ (F₂ u) ^ 2 + (u / 9) * (F₁ u) ^ 2
  have hc_half : ∀ n : ℕ, (1 / 2 : ℂ) + n ≠ 0 := fun n h ↦ by
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at hre
    have h12 : ((1 / 2 : ℂ)).re = 1 / 2 := by norm_num
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hc_three_halves : ∀ n : ℕ, (3 / 2 : ℂ) + n ≠ 0 := fun n h ↦ by
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at hre
    have h32 : ((3 / 2 : ℂ)).re = 3 / 2 := by norm_num
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hF₂_hasDeriv : ∀ u : ℂ, ‖u‖ < 1 →
      HasDerivAt F₂ ((-1 / 18 : ℂ) * (1 - u) ^ (-(1 : ℂ) / 2) * F₁ u) u := by
    intro u hu
    have h0 := hasDerivAt_ordinaryHypergeometric (-1 / 6 : ℂ) (1 / 6) hc_half hu
    have heul := Complex.ordinaryHypergeometric_euler_transform (5 / 6 : ℂ) (7 / 6)
      hc_three_halves hu
    rw [show (-1 / 6 : ℂ) + 1 = 5 / 6 by norm_num,
      show (1 / 6 : ℂ) + 1 = 7 / 6 by norm_num,
      show (1 / 2 : ℂ) + 1 = 3 / 2 by norm_num,
      show (-1 / 6 : ℂ) * (1 / 6) / (1 / 2) = -1 / 18 by norm_num] at h0
    rw [show (3 / 2 : ℂ) - 5 / 6 - 7 / 6 = -(1 : ℂ) / 2 by norm_num,
      show (3 / 2 : ℂ) - 5 / 6 = 2 / 3 by norm_num,
      show (3 / 2 : ℂ) - 7 / 6 = 1 / 3 by norm_num,
      ordinaryHypergeometric_symm (2 / 3 : ℂ) (1 / 3) (3 / 2)] at heul
    refine h0.congr_deriv ?_
    change (-1 / 18 : ℂ) * ordinaryHypergeometric (5 / 6 : ℂ) (7 / 6) (3 / 2) u =
      (-1 / 18 : ℂ) * (1 - u) ^ (-(1 : ℂ) / 2) * F₁ u
    rw [heul]
    ring
  have hF₁_rel : ∀ u : ℂ, ‖u‖ < 1 →
      F₁ u + 2 * u * deriv F₁ u = (1 - u) ^ (-(1 : ℂ) / 2) * F₂ u := by
    intro u hu
    have hs1 := hasSum_ordinaryHypergeometric (1 / 3 : ℂ) (2 / 3) (3 / 2) hu
    have hs2 := Complex.hasSum_eulerThetaOp_ball (R := 1) zero_lt_one
      (fun v hv ↦ hasSum_ordinaryHypergeometric (1 / 3 : ℂ) (2 / 3) (3 / 2) hv) hu
    have hadd := hs1.add (hs2.mul_left 2)
    have hcoeff : ∀ n : ℕ,
        ordinaryHypergeometricCoefficient (1 / 3 : ℂ) (2 / 3) (1 / 2) n * u ^ n =
        ordinaryHypergeometricCoefficient (1 / 3 : ℂ) (2 / 3) (3 / 2) n * u ^ n +
          2 * ((n : ℂ) * ordinaryHypergeometricCoefficient (1 / 3 : ℂ) (2 / 3) (3 / 2) n *
            u ^ n) := by
      intro n
      have h12_ne : (ascPochhammer ℂ n).eval (1 / 2 : ℂ) ≠ 0 :=
        ascPochhammer_eval_re_pos_ne_zero (1 / 2) (by norm_num) n
      have h12n_ne : 1 + 2 * (n : ℂ) ≠ 0 := fun h ↦ by
        have hre := congrArg Complex.re h
        simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.natCast_re,
          Complex.natCast_im, Complex.zero_re] at hre
        have h2re : ((2 : ℂ)).re = 2 := by norm_num
        have h2im : ((2 : ℂ)).im = 0 := by norm_num
        rw [h2re, h2im] at hre
        linarith [Nat.cast_nonneg (α := ℝ) n]
      simp only [ordinaryHypergeometricCoefficient]
      rw [ascPochhammer_three_halves_eq n]
      field_simp [h12_ne, h12n_ne]
    have heq12 : F₁ u + 2 * u * deriv F₁ u =
        ordinaryHypergeometric (1 / 3 : ℂ) (2 / 3) (1 / 2) u := by
      have h1 := hadd.congr_fun hcoeff
      have heq := (hasSum_ordinaryHypergeometric (1 / 3 : ℂ) (2 / 3) (1 / 2) hu).unique h1
      linear_combination heq.symm
    have heul := Complex.ordinaryHypergeometric_euler_transform (1 / 3 : ℂ) (2 / 3) hc_half hu
    rw [show (1 / 2 : ℂ) - 1 / 3 - 2 / 3 = -(1 : ℂ) / 2 by norm_num,
      show (1 / 2 : ℂ) - 1 / 3 = 1 / 6 by norm_num,
      show (1 / 2 : ℂ) - 2 / 3 = -1 / 6 by norm_num,
      ordinaryHypergeometric_symm (1 / 6 : ℂ) (-1 / 6) (1 / 2)] at heul
    exact heq12.trans heul
  have hH_deriv : ∀ u ∈ Metric.ball (0 : ℂ) 1,
      DifferentiableAt ℂ H u ∧ deriv H u = 0 := by
    intro u hu
    rw [Metric.mem_ball, dist_zero_right] at hu
    have hd2 := hF₂_hasDeriv u hu
    have hd1 := hasDerivAt_ordinaryHypergeometric (1 / 3 : ℂ) (2 / 3) hc_three_halves hu
    have hH : HasDerivAt H
        (2 * F₂ u * ((-1 / 18 : ℂ) * (1 - u) ^ (-(1 : ℂ) / 2) * F₁ u) +
          ((1 / 9 : ℂ) * (F₁ u) ^ 2 + (u / 9) * (2 * F₁ u * deriv F₁ u))) u := by
      have hsq2 := hd2.pow 2
      have hsq1 := hd1.pow 2
      have hlin : HasDerivAt (fun v : ℂ ↦ v / 9) (1 / 9 : ℂ) u := by
        simpa using (hasDerivAt_id u).div_const (9 : ℂ)
      have hmul := hlin.mul hsq1
      refine (hsq2.add hmul).congr_deriv ?_
      simp only [Pi.pow_apply, Nat.add_one_sub_one, pow_one]
      rw [← hd1.deriv]
      dsimp only [F₂, F₁]
      ring
    refine ⟨hH.differentiableAt, ?_⟩
    rw [hH.deriv]
    have hrel := hF₁_rel u hu
    linear_combination (F₁ u / 9) * hrel
  have hconst := Metric.isOpen_ball.is_const_of_deriv_eq_zero
    (convex_ball (0 : ℂ) 1).isPreconnected
    (fun u hu ↦ (hH_deriv u hu).1.differentiableWithinAt)
    (fun u hu ↦ (hH_deriv u hu).2)
    (show w ∈ Metric.ball (0 : ℂ) 1 by simpa [Metric.mem_ball, dist_zero_right] using hw)
    (Metric.mem_ball_self zero_lt_one)
  have h0 : H 0 = 1 := by simp [H, F₂, F₁]
  exact hconst.trans h0

/-- Real specialization of the Domain-1 Birkeland quadratic identity on `|x| < 1`. -/
theorem real_ordinaryHypergeometric_birkeland_trig_sq {x : ℝ} (hx : |x| < 1) :
    (ordinaryHypergeometric (-1 / 6 : ℝ) (1 / 6) (1 / 2) x) ^ 2 +
      (x / 9) * (ordinaryHypergeometric (1 / 3 : ℝ) (2 / 3) (3 / 2) x) ^ 2 = 1 := by
  have hxC : ‖(x : ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_eq_abs] using hx
  have hC := ordinaryHypergeometric_birkeland_trig_sq hxC
  have h1 : ordinaryHypergeometric (-1 / 6 : ℂ) (1 / 6) (1 / 2) (x : ℂ) =
      ((ordinaryHypergeometric (-1 / 6 : ℝ) (1 / 6) (1 / 2) x : ℝ) : ℂ) := by
    simpa [Complex.ofReal_div, Complex.ofReal_neg] using
      Complex.ordinaryHypergeometric_ofReal (-1 / 6) (1 / 6) (1 / 2) x
  have h2 : ordinaryHypergeometric (1 / 3 : ℂ) (2 / 3) (3 / 2) (x : ℂ) =
      ((ordinaryHypergeometric (1 / 3 : ℝ) (2 / 3) (3 / 2) x : ℝ) : ℂ) := by
    simpa [Complex.ofReal_div] using
      Complex.ordinaryHypergeometric_ofReal (1 / 3) (2 / 3) (3 / 2) x
  rw [h1, h2] at hC
  exact Complex.ofReal_injective (by push_cast; exact hC)

private lemma real_cubic_half_on_Ioo {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    let x : ℝ := -s ^ 2 / (1 - s ^ 2)
    4 * (x - 1) * (ordinaryHypergeometric (1 / 3 : ℝ) (2 / 3) (1 / 2) x) ^ 3 +
      3 * ordinaryHypergeometric (1 / 3 : ℝ) (2 / 3) (1 / 2) x + 1 = 0 := by
  intro x
  have hs0 : 0 < s := hs.1
  have hs1 : s < 1 / 2 := hs.2
  have hs_sq_lt : s ^ 2 < 1 / 4 := by nlinarith
  have h1ms2_pos : 0 < 1 - s ^ 2 := by linarith
  have hx_lt_zero : x < 0 := div_neg_of_neg_of_pos (by nlinarith) h1ms2_pos
  have hx_gt_neg1 : -1 < x := by
    rw [lt_div_iff₀ h1ms2_pos]
    linarith [hs_sq_lt]
  have hx_lt_half : x < 1 / 2 := by linarith
  have hc : ∀ n : ℕ, (1 / 2 : ℝ) + n ≠ 0 := fun n ↦ by positivity
  have hpfaff := Real.ordinaryHypergeometric_pfaff_transform (1 / 3 : ℝ) (2 / 3) hc hx_gt_neg1
    hx_lt_half
  have hx_div : x / (x - 1) = s ^ 2 := by
    dsimp only [x]
    field_simp [h1ms2_pos.ne']
    ring
  have h1mx : 1 - x = (1 - s ^ 2)⁻¹ := by
    dsimp only [x]
    field_simp [h1ms2_pos.ne']
    ring
  have hs_abs : |s| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hcbrt := real_cbrt_add_cbrt hs_abs
  rw [show (1 / 2 : ℝ) - 2 / 3 = -1 / 6 by norm_num, hx_div,
    ordinaryHypergeometric_symm (1 / 3 : ℝ) (-1 / 6) (1 / 2), h1mx] at hpfaff
  have hpow1 : ((1 - s ^ 2)⁻¹) ^ (-(1 / 3 : ℝ)) = (1 - s ^ 2) ^ ((1 : ℝ) / 3) := by
    rw [Real.inv_rpow h1ms2_pos.le, ← Real.rpow_neg h1ms2_pos.le, neg_neg]
  rw [hpow1] at hpfaff
  set u : ℝ := (1 + s) ^ ((1 : ℝ) / 3)
  set v : ℝ := (1 - s) ^ ((1 : ℝ) / 3)
  have hu_pos : 0 < 1 + s := by linarith
  have hv_pos : 0 < 1 - s := by linarith
  have hu3 : u ^ 3 = 1 + s := by
    dsimp only [u]
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hu_pos.le]
    norm_num
  have hv3 : v ^ 3 = 1 - s := by
    dsimp only [v]
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hv_pos.le]
    norm_num
  have huv : u * v = (1 - s ^ 2) ^ ((1 : ℝ) / 3) := by
    dsimp only [u, v]
    rw [← Real.mul_rpow hu_pos.le hv_pos.le]
    congr 1; ring
  have hF : ordinaryHypergeometric (1 / 3 : ℝ) (2 / 3) (1 / 2) x = u * v * (u + v) / 2 := by
    rw [hpfaff, ← huv]
    linear_combination -(u * v) / 2 * hcbrt
  have huv3 : (u * v) ^ 3 = 1 - s ^ 2 := by
    rw [mul_pow, hu3, hv3]; ring
  have hx1 : x - 1 = -(1 - s ^ 2)⁻¹ := by linarith [h1mx]
  have hfront : 4 * (x - 1) * (u * v * (u + v) / 2) ^ 3 = -(1 / 2 : ℝ) * (u + v) ^ 3 := by
    rw [hx1]
    have hpow : (u * v * (u + v) / 2) ^ 3 = (u * v) ^ 3 * (u + v) ^ 3 / 8 := by ring
    rw [hpow, huv3]
    field_simp [h1ms2_pos.ne']
    ring
  rw [hF, hfront]
  have huv_sum : (u + v) ^ 3 = u ^ 3 + v ^ 3 + 3 * (u * v) * (u + v) := by ring
  rw [huv_sum, hu3, hv3]
  ring

/-- Cubic algebraic equation satisfied by `₂F₁(1/3, 2/3; 1/2; w)` on `‖w‖ < 1`:
`4 * (w - 1) * (₂F₁(1/3, 2/3; 1/2; w))^3 + 3 * ₂F₁(1/3, 2/3; 1/2; w) + 1 = 0`. -/
theorem ordinaryHypergeometric_one_third_two_thirds_half_cubic {w : ℂ} (hw : ‖w‖ < 1) :
    4 * (w - 1) * (ordinaryHypergeometric (1 / 3 : ℂ) (2 / 3) (1 / 2) w) ^ 3 +
      3 * ordinaryHypergeometric (1 / 3 : ℂ) (2 / 3) (1 / 2) w + 1 = 0 := by
  let Φ : ℂ → ℂ := fun u ↦
    4 * (u - 1) * (ordinaryHypergeometric (1 / 3 : ℂ) (2 / 3) (1 / 2) u) ^ 3 +
      3 * ordinaryHypergeometric (1 / 3 : ℂ) (2 / 3) (1 / 2) u + 1
  have hc_half : ∀ n : ℕ, (1 / 2 : ℂ) + n ≠ 0 := fun n h ↦ by
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at hre
    have h12 : ((1 / 2 : ℂ)).re = 1 / 2 := by norm_num
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hΦ_ana : AnalyticOnNhd ℂ Φ (Metric.ball 0 1) := by
    intro u hu
    have hg := analyticOnNhd_ordinaryHypergeometric_ball (1 / 3 : ℂ) (2 / 3) hc_half u hu
    exact (((analyticAt_const.mul (analyticAt_id.sub analyticAt_const)).mul (hg.pow 3)).add
      (analyticAt_const.mul hg)).add analyticAt_const
  let x : ℝ → ℝ := fun s ↦ -s ^ 2 / (1 - s ^ 2)
  have hzero_Ioo : ∀ s ∈ Set.Ioo (0 : ℝ) (1 / 2), Φ (x s : ℂ) = 0 := fun s hs ↦ by
    have hr := real_cubic_half_on_Ioo hs
    have hhg : ordinaryHypergeometric (1 / 3 : ℂ) (2 / 3) (1 / 2) (x s : ℂ) =
        ((ordinaryHypergeometric (1 / 3 : ℝ) (2 / 3) (1 / 2) (x s) : ℝ) : ℂ) := by
      simpa [Complex.ofReal_div] using
        Complex.ordinaryHypergeometric_ofReal (1 / 3) (2 / 3) (1 / 2) (x s)
    dsimp only [Φ]
    rw [hhg]
    exact_mod_cast hr
  have hx_tend : Tendsto (fun s : ℝ ↦ (x s : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hx_cont : ContinuousAt (fun s : ℝ ↦ (x s : ℂ)) 0 := by
        have hxr : ContinuousAt x 0 :=
          (continuous_id.pow 2).neg.continuousAt.div
            (continuous_const.sub (continuous_id.pow 2)).continuousAt (by norm_num)
        exact Complex.continuous_ofReal.continuousAt.comp hxr
      have hx0 : (x 0 : ℂ) = 0 := by simp [x]
      simpa [hx0] using hx_cont.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with s hs
      have hden : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
      have hnum : -s ^ 2 < 0 := by nlinarith [hs.1]
      exact Complex.ofReal_ne_zero.mpr (div_neg_of_neg_of_pos hnum hden).ne
  have hfreq : ∃ᶠ u in 𝓝[≠] (0 : ℂ), Φ u = 0 := by
    rw [Filter.frequently_iff]
    intro U hU
    have hpre : (fun s : ℝ ↦ (x s : ℂ)) ⁻¹' U ∈ 𝓝[>] (0 : ℝ) := hx_tend hU
    have hinter : ((fun s : ℝ ↦ (x s : ℂ)) ⁻¹' U) ∩ Set.Ioo (0 : ℝ) (1 / 2) ∈
        𝓝[>] (0 : ℝ) :=
      inter_mem hpre (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2))
    obtain ⟨s, hsU, hsIoo⟩ := Filter.nonempty_of_mem hinter
    exact ⟨(x s : ℂ), hsU, hzero_Ioo s hsIoo⟩
  exact hΦ_ana.eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_ball (0 : ℂ) 1).isPreconnected (Metric.mem_ball_self zero_lt_one) hfreq
    (by simpa [Metric.mem_ball, dist_zero_right] using hw)

/-- Real specialization of the cubic equation satisfied by `₂F₁(1/3, 2/3; 1/2; x)` on
`|x| < 1`. -/
theorem real_ordinaryHypergeometric_one_third_two_thirds_half_cubic {x : ℝ} (hx : |x| < 1) :
    4 * (x - 1) * (ordinaryHypergeometric (1 / 3 : ℝ) (2 / 3) (1 / 2) x) ^ 3 +
      3 * ordinaryHypergeometric (1 / 3 : ℝ) (2 / 3) (1 / 2) x + 1 = 0 := by
  have hxC : ‖(x : ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_eq_abs] using hx
  have hC := ordinaryHypergeometric_one_third_two_thirds_half_cubic hxC
  have h1 : ordinaryHypergeometric (1 / 3 : ℂ) (2 / 3) (1 / 2) (x : ℂ) =
      ((ordinaryHypergeometric (1 / 3 : ℝ) (2 / 3) (1 / 2) x : ℝ) : ℂ) := by
    simpa [Complex.ofReal_div] using
      Complex.ordinaryHypergeometric_ofReal (1 / 3) (2 / 3) (1 / 2) x
  rw [h1] at hC
  exact Complex.ofReal_injective (by push_cast; exact hC)

end Papers.arxiv_2606_23750

end
