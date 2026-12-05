module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quansen Jiu, Yuhan Cao, "Periodic Solutions
   to the Steady Viscous Burgers Equation: A Constructive Example", arXiv:2608.05677,
   https://arxiv.org/abs/2608.05677. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.NumberTheory.BernoulliPolynomials

import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Exponentially Decaying Polynomial-Coefficient Fourier Series and Bernoulli Builders

Foundational Fourier-series and polynomial infrastructure for Section 2 of Jiu and Cao,
*Periodic Solutions to the Steady Viscous Burgers Equation: A Constructive Example*
(`arXiv:2608.05677`):

1. **Characteristic roots**: `tRoot = -2 + √3` and `qRoot = -2 - √3` and algebraic identities.
2. **Cosine and sine series with `t^n * P(n)` weights**: `cosFourierSeries` (with constant
   term `c₀ / 2`), `sinFourierSeries`, coefficient summability (`summable_cosFourierSeries_coeff`),
   `ContDiff ℝ ∞` regularity, `2π`-periodicity, termwise derivatives
   (`hasDerivAt_cosFourierSeries`, `hasDerivAt_sinFourierSeries`), and Fourier coefficient
   uniqueness (`cos_tsum_eq_imp`, `sin_tsum_eq_imp`).
3. **Bernoulli prefix-sum and convolution polynomials**: `powPrefixPoly`, `powIccPoly`,
   `polyPrefixSum`, `polyTailShift`, and `polyConvRange`.

## Main declarations

* `Papers.arxiv_2608_05677.tRoot`, `Papers.arxiv_2608_05677.qRoot`
* `Papers.arxiv_2608_05677.cosFourierSeries`, `Papers.arxiv_2608_05677.sinFourierSeries`
* `Papers.arxiv_2608_05677.powPrefixPoly`, `Papers.arxiv_2608_05677.powIccPoly`,
  `Papers.arxiv_2608_05677.polyPrefixSum`, `Papers.arxiv_2608_05677.polyTailShift`,
  `Papers.arxiv_2608_05677.polyConvRange`
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2608_05677

open Filter MeasureTheory Polynomial Set
open scoped Real ContDiff

/-! ### Characteristic roots `t = -2 + √3` and `q = -2 - √3` -/

/-- Characteristic decay root `t = -2 + √3` of the tridiagonal system
`b_{n+1} + 4 b_n + b_{n-1} = 0`. -/
def tRoot : ℝ := -2 + Real.sqrt 3

/-- Companion root `q = -2 - √3 = t⁻¹`. -/
def qRoot : ℝ := -2 - Real.sqrt 3

theorem tRoot_def : tRoot = -2 + Real.sqrt 3 := rfl
theorem qRoot_def : qRoot = -2 - Real.sqrt 3 := rfl

theorem tRoot_sq_add_four_mul_add_one : tRoot ^ 2 + 4 * tRoot + 1 = 0 := by
  rw [tRoot_def]
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith

theorem qRoot_sq_add_four_mul_add_one : qRoot ^ 2 + 4 * qRoot + 1 = 0 := by
  rw [qRoot_def]
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith

theorem tRoot_add_qRoot : tRoot + qRoot = -4 := by
  rw [tRoot_def, qRoot_def]; ring

theorem tRoot_mul_qRoot : tRoot * qRoot = 1 := by
  rw [tRoot_def, qRoot_def]
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith

theorem tRoot_abs_lt_one : |tRoot| < 1 := by
  rw [tRoot_def]
  have h1 : (1 : ℝ) < Real.sqrt 3 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h2 : Real.sqrt 3 < 7 / 4 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  rw [abs_lt]
  constructor <;> linarith

theorem tRoot_ne_zero : tRoot ≠ 0 := by
  intro h
  have h0 := tRoot_sq_add_four_mul_add_one
  rw [h] at h0
  norm_num at h0

theorem qRoot_ne_zero : qRoot ≠ 0 := by
  intro h
  have h0 := tRoot_mul_qRoot
  rw [h, mul_zero] at h0
  norm_num at h0

theorem two_add_tRoot_eq_sqrt_three : 2 + tRoot = Real.sqrt 3 := by
  rw [tRoot_def]; ring

theorem two_add_tRoot_ne_zero : 2 + tRoot ≠ 0 := by
  rw [two_add_tRoot_eq_sqrt_three]
  exact (Real.sqrt_pos.mpr (by norm_num)).ne'

theorem four_add_tRoot_eq_neg_qRoot : 4 + tRoot = -qRoot := by
  linarith [tRoot_add_qRoot]

theorem tRoot_div_qRoot_eq_sq : tRoot / qRoot = tRoot ^ 2 := by
  have hq : qRoot = tRoot⁻¹ := eq_inv_of_mul_eq_one_right tRoot_mul_qRoot
  rw [hq, div_inv_eq_mul, sq]

theorem norm_tRoot_div_qRoot_lt_one : ‖tRoot / qRoot‖ < 1 := by
  rw [tRoot_div_qRoot_eq_sq, Real.norm_eq_abs, abs_pow, sq_lt_one_iff_abs_lt_one]
  simpa using tRoot_abs_lt_one

/-! ### Exponentially weighted polynomial-coefficient Fourier series -/

/-- Even trigonometric Fourier series
`c₀ / 2 + ∑' n, t ^ (n + 1) * P(n + 1) * cos ((n + 1) * x)`. -/
def cosFourierSeries (t c₀ : ℝ) (P : Polynomial ℝ) (x : ℝ) : ℝ :=
  c₀ / 2 + ∑' n : ℕ, t ^ (n + 1) * P.eval ((n + 1 : ℕ) : ℝ) * Real.cos (((n + 1 : ℕ) : ℝ) * x)

/-- Odd trigonometric Fourier series `∑' n, t ^ (n + 1) * P(n + 1) * sin ((n + 1) * x)`. -/
def sinFourierSeries (t : ℝ) (P : Polynomial ℝ) (x : ℝ) : ℝ :=
  ∑' n : ℕ, t ^ (n + 1) * P.eval ((n + 1 : ℕ) : ℝ) * Real.sin (((n + 1 : ℕ) : ℝ) * x)

theorem cosFourierSeries_def (t c₀ : ℝ) (P : Polynomial ℝ) :
    cosFourierSeries t c₀ P = fun x ↦
      c₀ / 2 + ∑' n : ℕ,
        t ^ (n + 1) * P.eval ((n + 1 : ℕ) : ℝ) * Real.cos (((n + 1 : ℕ) : ℝ) * x) := rfl

@[simp, grind =]
theorem cosFourierSeries_apply (t c₀ : ℝ) (P : Polynomial ℝ) (x : ℝ) :
    cosFourierSeries t c₀ P x =
      c₀ / 2 + ∑' n : ℕ,
        t ^ (n + 1) * P.eval ((n + 1 : ℕ) : ℝ) * Real.cos (((n + 1 : ℕ) : ℝ) * x) := rfl

theorem sinFourierSeries_def (t : ℝ) (P : Polynomial ℝ) :
    sinFourierSeries t P = fun x ↦
      ∑' n : ℕ, t ^ (n + 1) * P.eval ((n + 1 : ℕ) : ℝ) * Real.sin (((n + 1 : ℕ) : ℝ) * x) := rfl

@[simp, grind =]
theorem sinFourierSeries_apply (t : ℝ) (P : Polynomial ℝ) (x : ℝ) :
    sinFourierSeries t P x =
      ∑' n : ℕ, t ^ (n + 1) * P.eval ((n + 1 : ℕ) : ℝ) * Real.sin (((n + 1 : ℕ) : ℝ) * x) := rfl

theorem sinFourierSeries_eq_tsum_from_zero (t : ℝ) (P : Polynomial ℝ) (x : ℝ) :
    sinFourierSeries t P x =
      ∑' n : ℕ, t ^ n * P.eval (n : ℝ) * Real.sin ((n : ℝ) * x) := by
  by_cases hs : Summable fun n : ℕ ↦
      t ^ (n + 1) * P.eval ((n + 1 : ℕ) : ℝ) * Real.sin (((n + 1 : ℕ) : ℝ) * x)
  · have hs0 : Summable fun n : ℕ ↦ t ^ n * P.eval (n : ℝ) * Real.sin ((n : ℝ) * x) :=
      (summable_nat_add_iff 1).mp hs
    rw [hs0.tsum_eq_zero_add]
    simp [sinFourierSeries_apply]
  · have hs0 : ¬ Summable fun n : ℕ ↦ t ^ n * P.eval (n : ℝ) * Real.sin ((n : ℝ) * x) :=
      fun h ↦ hs ((summable_nat_add_iff 1).mpr h)
    rw [sinFourierSeries_apply, tsum_eq_zero_of_not_summable hs,
      tsum_eq_zero_of_not_summable hs0]

theorem summable_abs_pow_mul_poly {t : ℝ} (ht : |t| < 1) (P : Polynomial ℝ) (d : ℕ) :
    Summable fun n : ℕ ↦
      |t ^ (n + 1) * P.eval ((n + 1 : ℕ) : ℝ)| * ((n + 1 : ℕ) : ℝ) ^ d := by
  set C : ℝ := ∑ k ∈ Finset.range (P.natDegree + 1), |P.coeff k|
  have hgeom : Summable fun m : ℕ ↦ C * ((m : ℝ) ^ (P.natDegree + d) * |t| ^ m) :=
    (summable_pow_mul_geometric_of_norm_lt_one (P.natDegree + d)
      (by simpa [Real.norm_eq_abs] using ht)).mul_left C
  refine .of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    ((summable_nat_add_iff 1).mpr hgeom)
  have hn_abs : |((n + 1 : ℕ) : ℝ)| = ((n + 1 : ℕ) : ℝ) :=
    abs_of_nonneg (Nat.cast_nonneg _)
  have hdeg : |P.eval ((n + 1 : ℕ) : ℝ)| ≤ C * ((n + 1 : ℕ) : ℝ) ^ P.natDegree := by
    rw [Polynomial.eval_eq_sum_range]
    calc |∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * ((n + 1 : ℕ) : ℝ) ^ i|
        ≤ ∑ i ∈ Finset.range (P.natDegree + 1),
            |P.coeff i| * ((n + 1 : ℕ) : ℝ) ^ i := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
          rw [abs_mul, abs_pow, hn_abs]
      _ ≤ ∑ i ∈ Finset.range (P.natDegree + 1),
            |P.coeff i| * ((n + 1 : ℕ) : ℝ) ^ P.natDegree := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          gcongr
          · exact_mod_cast Nat.succ_pos n
          · exact Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      _ = C * ((n + 1 : ℕ) : ℝ) ^ P.natDegree := by rw [← Finset.sum_mul]
  calc |t ^ (n + 1) * P.eval ((n + 1 : ℕ) : ℝ)| * ((n + 1 : ℕ) : ℝ) ^ d
      = |t| ^ (n + 1) * |P.eval ((n + 1 : ℕ) : ℝ)| * ((n + 1 : ℕ) : ℝ) ^ d := by
        rw [abs_mul, abs_pow]
    _ ≤ |t| ^ (n + 1) * (C * ((n + 1 : ℕ) : ℝ) ^ P.natDegree) * ((n + 1 : ℕ) : ℝ) ^ d := by
        gcongr
    _ = C * (((n + 1 : ℕ) : ℝ) ^ (P.natDegree + d) * |t| ^ (n + 1)) := by
        rw [pow_add]; ring

theorem summable_cosFourierSeries_coeff {t : ℝ} (ht : |t| < 1) (P : Polynomial ℝ) :
    Summable fun n : ℕ ↦ |t ^ (n + 1) * P.eval ((n + 1 : ℕ) : ℝ)| := by
  simpa using summable_abs_pow_mul_poly ht P 0

theorem summable_cos_term {t : ℝ} (ht : |t| < 1) (P : Polynomial ℝ) (x : ℝ) :
    Summable fun n : ℕ ↦
      t ^ (n + 1) * P.eval ((n + 1 : ℕ) : ℝ) * Real.cos (((n + 1 : ℕ) : ℝ) * x) := by
  refine .of_norm_bounded (summable_cosFourierSeries_coeff ht P) fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

theorem summable_sin_term {t : ℝ} (ht : |t| < 1) (P : Polynomial ℝ) (x : ℝ) :
    Summable fun n : ℕ ↦
      t ^ (n + 1) * P.eval ((n + 1 : ℕ) : ℝ) * Real.sin (((n + 1 : ℕ) : ℝ) * x) := by
  refine .of_norm_bounded (summable_cosFourierSeries_coeff ht P) fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)

private lemma iteratedDeriv_cos_shift (a θ : ℝ) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun z : ℝ ↦ Real.cos (a * z + θ)) x =
      a ^ k * Real.cos (a * x + θ + (k : ℝ) * (π / 2)) := by
  induction k generalizing θ x with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ']
    have hderiv : deriv (fun y : ℝ ↦ Real.cos (a * y + θ)) =
        fun y ↦ a * Real.cos (a * y + (θ + π / 2)) := funext fun y ↦ by
      have hlin : HasDerivAt (fun z : ℝ ↦ a * z + θ) a y := by
        simpa using ((hasDerivAt_id y).const_mul a).add_const θ
      have h1 := (Real.hasDerivAt_cos (a * y + θ)).comp y hlin
      have hcomp : (fun y : ℝ ↦ Real.cos (a * y + θ)) = Real.cos ∘ fun z ↦ a * z + θ := rfl
      rw [hcomp, h1.deriv]
      have hcos : Real.cos (a * y + (θ + π / 2)) = -Real.sin (a * y + θ) := by
        rw [show a * y + (θ + π / 2) = (a * y + θ) + π / 2 by ring, Real.cos_add_pi_div_two]
      rw [hcos]
      ring
    rw [hderiv, iteratedDeriv_const_mul_field, ih (θ + π / 2) x, ← mul_assoc, ← pow_succ']
    congr 2
    push_cast
    ring

private lemma norm_iteratedFDeriv_cos_mul (a : ℝ) (k : ℕ) (x : ℝ) :
    ‖iteratedFDeriv ℝ k (fun z : ℝ ↦ Real.cos (a * z)) x‖ ≤ |a| ^ k := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have heq : (fun z : ℝ ↦ Real.cos (a * z)) = fun z : ℝ ↦ Real.cos (a * z + 0) := by
    ext z; simp
  rw [heq, iteratedDeriv_cos_shift a 0 k x, Real.norm_eq_abs, abs_mul, abs_pow]
  exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg _) _) (Real.abs_cos_le_one _)

private lemma norm_iteratedFDeriv_sin_mul (a : ℝ) (k : ℕ) (x : ℝ) :
    ‖iteratedFDeriv ℝ k (fun z : ℝ ↦ Real.sin (a * z)) x‖ ≤ |a| ^ k := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have heq : (fun z : ℝ ↦ Real.sin (a * z)) = fun z : ℝ ↦ Real.cos (a * z + (-(π / 2))) := by
    ext z
    rw [← sub_eq_add_neg, Real.cos_sub_pi_div_two]
  rw [heq, iteratedDeriv_cos_shift a (-(π / 2)) k x, Real.norm_eq_abs, abs_mul, abs_pow]
  exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg _) _) (Real.abs_cos_le_one _)

theorem contDiff_cosFourierSeries {t : ℝ} (ht : |t| < 1) (c₀ : ℝ) (P : Polynomial ℝ) :
    ContDiff ℝ ∞ (cosFourierSeries t c₀ P) := by
  refine contDiff_const.add ?_
  refine contDiff_tsum (v := fun k n ↦ |t ^ (n + 1) * P.eval ((n + 1 : ℕ) : ℝ)| *
      ((n + 1 : ℕ) : ℝ) ^ k) ?_ (fun k _ ↦ summable_abs_pow_mul_poly ht P k) ?_
  · exact fun n ↦ contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
  · intro k n x _
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_const_mul_field,
      Real.norm_eq_abs, abs_mul]
    have hle := norm_iteratedFDeriv_cos_mul ((n + 1 : ℕ) : ℝ) k x
    rw [abs_of_nonneg (Nat.cast_nonneg (n + 1)), norm_iteratedFDeriv_eq_norm_iteratedDeriv,
      Real.norm_eq_abs] at hle
    exact mul_le_mul_of_nonneg_left hle (abs_nonneg _)

theorem contDiff_sinFourierSeries {t : ℝ} (ht : |t| < 1) (P : Polynomial ℝ) :
    ContDiff ℝ ∞ (sinFourierSeries t P) := by
  refine contDiff_tsum (v := fun k n ↦ |t ^ (n + 1) * P.eval ((n + 1 : ℕ) : ℝ)| *
      ((n + 1 : ℕ) : ℝ) ^ k) ?_ (fun k _ ↦ summable_abs_pow_mul_poly ht P k) ?_
  · exact fun n ↦ contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
  · intro k n x _
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_const_mul_field,
      Real.norm_eq_abs, abs_mul]
    have hle := norm_iteratedFDeriv_sin_mul ((n + 1 : ℕ) : ℝ) k x
    rw [abs_of_nonneg (Nat.cast_nonneg (n + 1)), norm_iteratedFDeriv_eq_norm_iteratedDeriv,
      Real.norm_eq_abs] at hle
    exact mul_le_mul_of_nonneg_left hle (abs_nonneg _)

theorem periodic_cosFourierSeries (t c₀ : ℝ) (P : Polynomial ℝ) :
    Function.Periodic (cosFourierSeries t c₀ P) (2 * π) := by
  intro x
  simp only [cosFourierSeries_apply]
  congr 1
  refine tsum_congr fun n ↦ ?_
  have harg : ((n + 1 : ℕ) : ℝ) * (x + 2 * π) =
      ((n + 1 : ℕ) : ℝ) * x + ((n + 1 : ℕ) : ℝ) * (2 * π) := by ring
  rw [harg, Real.cos_add_nat_mul_two_pi]

theorem periodic_sinFourierSeries (t : ℝ) (P : Polynomial ℝ) :
    Function.Periodic (sinFourierSeries t P) (2 * π) := by
  intro x
  simp only [sinFourierSeries_apply]
  refine tsum_congr fun n ↦ ?_
  have harg : ((n + 1 : ℕ) : ℝ) * (x + 2 * π) =
      ((n + 1 : ℕ) : ℝ) * x + ((n + 1 : ℕ) : ℝ) * (2 * π) := by ring
  rw [harg, Real.sin_add_nat_mul_two_pi]

theorem hasDerivAt_cosFourierSeries {t : ℝ} (ht : |t| < 1) (c₀ : ℝ) (P : Polynomial ℝ)
    (x : ℝ) :
    HasDerivAt (cosFourierSeries t c₀ P) (sinFourierSeries t (-Polynomial.X * P) x) x := by
  let g : ℕ → ℝ → ℝ := fun n z ↦
    t ^ (n + 1) * P.eval ((n + 1 : ℕ) : ℝ) * Real.cos (((n + 1 : ℕ) : ℝ) * z)
  let g' : ℕ → ℝ → ℝ := fun n z ↦
    -(t ^ (n + 1) * P.eval ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) *
      Real.sin (((n + 1 : ℕ) : ℝ) * z)
  have hu : Summable fun n : ℕ ↦
      |t ^ (n + 1) * P.eval ((n + 1 : ℕ) : ℝ)| * ((n + 1 : ℕ) : ℝ) ^ 1 :=
    summable_abs_pow_mul_poly ht P 1
  have hg : ∀ n y, HasDerivAt (g n) (g' n y) y := fun n y ↦ by
    have hlin : HasDerivAt (fun z : ℝ ↦ ((n + 1 : ℕ) : ℝ) * z) ((n + 1 : ℕ) : ℝ) y := by
      simpa using (hasDerivAt_id y).const_mul ((n + 1 : ℕ) : ℝ)
    exact (((Real.hasDerivAt_cos (((n + 1 : ℕ) : ℝ) * y)).comp y hlin).const_mul
      (t ^ (n + 1) * P.eval ((n + 1 : ℕ) : ℝ))).congr_deriv (by dsimp [g']; ring)
  have hgb : ∀ n y, ‖g' n y‖ ≤
      |t ^ (n + 1) * P.eval ((n + 1 : ℕ) : ℝ)| * ((n + 1 : ℕ) : ℝ) ^ 1 := fun n y ↦ by
    dsimp [g']
    have hn_abs : |((n + 1 : ℕ) : ℝ)| = ((n + 1 : ℕ) : ℝ) :=
      abs_of_nonneg (Nat.cast_nonneg _)
    rw [abs_mul, abs_neg, abs_mul, hn_abs, pow_one]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
  have hd : HasDerivAt (fun z ↦ ∑' n : ℕ, g n z) (∑' n : ℕ, g' n x) x :=
    hasDerivAt_tsum hu hg hgb (summable_cos_term ht P 0) x
  have hsum : (∑' n : ℕ, g' n x) = sinFourierSeries t (-Polynomial.X * P) x := by
    rw [sinFourierSeries_apply]
    refine tsum_congr fun n ↦ ?_
    simp only [g', Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_X]
    ring
  rw [hsum] at hd
  simpa [cosFourierSeries_def, g] using hd.const_add (c₀ / 2)

theorem deriv_cosFourierSeries {t : ℝ} (ht : |t| < 1) (c₀ : ℝ) (P : Polynomial ℝ) :
    deriv (cosFourierSeries t c₀ P) = sinFourierSeries t (-Polynomial.X * P) :=
  funext fun x ↦ (hasDerivAt_cosFourierSeries ht c₀ P x).deriv

theorem hasDerivAt_sinFourierSeries {t : ℝ} (ht : |t| < 1) (P : Polynomial ℝ) (x : ℝ) :
    HasDerivAt (sinFourierSeries t P) (cosFourierSeries t 0 (Polynomial.X * P) x) x := by
  let g : ℕ → ℝ → ℝ := fun n z ↦
    t ^ (n + 1) * P.eval ((n + 1 : ℕ) : ℝ) * Real.sin (((n + 1 : ℕ) : ℝ) * z)
  let g' : ℕ → ℝ → ℝ := fun n z ↦
    (t ^ (n + 1) * P.eval ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) *
      Real.cos (((n + 1 : ℕ) : ℝ) * z)
  have hu : Summable fun n : ℕ ↦
      |t ^ (n + 1) * P.eval ((n + 1 : ℕ) : ℝ)| * ((n + 1 : ℕ) : ℝ) ^ 1 :=
    summable_abs_pow_mul_poly ht P 1
  have hg : ∀ n y, HasDerivAt (g n) (g' n y) y := fun n y ↦ by
    have hlin : HasDerivAt (fun z : ℝ ↦ ((n + 1 : ℕ) : ℝ) * z) ((n + 1 : ℕ) : ℝ) y := by
      simpa using (hasDerivAt_id y).const_mul ((n + 1 : ℕ) : ℝ)
    exact (((Real.hasDerivAt_sin (((n + 1 : ℕ) : ℝ) * y)).comp y hlin).const_mul
      (t ^ (n + 1) * P.eval ((n + 1 : ℕ) : ℝ))).congr_deriv (by dsimp [g']; ring)
  have hgb : ∀ n y, ‖g' n y‖ ≤
      |t ^ (n + 1) * P.eval ((n + 1 : ℕ) : ℝ)| * ((n + 1 : ℕ) : ℝ) ^ 1 := fun n y ↦ by
    dsimp [g']
    have hn_abs : |((n + 1 : ℕ) : ℝ)| = ((n + 1 : ℕ) : ℝ) :=
      abs_of_nonneg (Nat.cast_nonneg _)
    rw [abs_mul, abs_mul, hn_abs, pow_one]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
  have hd : HasDerivAt (sinFourierSeries t P) (∑' n : ℕ, g' n x) x := by
    simpa [sinFourierSeries_def, g] using hasDerivAt_tsum hu hg hgb (summable_sin_term ht P 0) x
  refine hd.congr_deriv ?_
  rw [cosFourierSeries_apply, zero_div, zero_add]
  refine tsum_congr fun n ↦ ?_
  simp only [g', Polynomial.eval_mul, Polynomial.eval_X]
  ring

theorem deriv_sinFourierSeries {t : ℝ} (ht : |t| < 1) (P : Polynomial ℝ) :
    deriv (sinFourierSeries t P) = cosFourierSeries t 0 (Polynomial.X * P) :=
  funext fun x ↦ (hasDerivAt_sinFourierSeries ht P x).deriv

/-! ### Orthogonality on `[0, 2π]` and Fourier coefficient uniqueness -/

theorem integral_cos_int_two_pi (k : ℤ) :
    ∫ x in (0 : ℝ)..(2 * π), Real.cos ((k : ℝ) * x) = if k = 0 then 2 * π else 0 := by
  split_ifs with hk
  · simp [hk]
  · have hkR : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
    have hcomp := intervalIntegral.integral_comp_mul_left Real.cos hkR (a := (0 : ℝ)) (b := 2 * π)
    have hint : ∫ x in (0 : ℝ)..((k : ℝ) * (2 * π)), Real.cos x =
        Real.sin ((k : ℝ) * (2 * π)) - Real.sin 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ ↦ Real.hasDerivAt_sin x) (Real.continuous_cos.intervalIntegrable _ _)
    simp only [smul_eq_mul, mul_zero] at hcomp
    have hsin : Real.sin ((k : ℝ) * (2 * π)) = 0 := by
      simpa using Real.sin_add_int_mul_two_pi 0 k
    rw [hcomp, hint, hsin, Real.sin_zero, sub_zero, mul_zero]

theorem integral_sin_int_two_pi (k : ℤ) :
    ∫ x in (0 : ℝ)..(2 * π), Real.sin ((k : ℝ) * x) = 0 := by
  by_cases hk : k = 0
  · simp [hk]
  · have hkR : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
    have hcomp := intervalIntegral.integral_comp_mul_left Real.sin hkR (a := (0 : ℝ)) (b := 2 * π)
    have hint : ∫ x in (0 : ℝ)..((k : ℝ) * (2 * π)), Real.sin x =
        (-Real.cos ((k : ℝ) * (2 * π))) - (-Real.cos 0) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ ↦ ((Real.hasDerivAt_cos x).neg).congr_deriv (neg_neg _))
        (Real.continuous_sin.intervalIntegrable _ _)
    simp only [smul_eq_mul, mul_zero] at hcomp
    have hcos : Real.cos ((k : ℝ) * (2 * π)) = 1 := by
      simp
    rw [hcomp, hint, Real.cos_zero, hcos]
    ring

theorem integral_cos_mul_cos_two_pi (m n : ℕ) :
    ∫ x in (0 : ℝ)..(2 * π), Real.cos ((m : ℝ) * x) * Real.cos ((n : ℝ) * x) =
      if m = n then (if m = 0 then 2 * π else π) else 0 := by
  have hprod : (fun x : ℝ ↦ Real.cos ((m : ℝ) * x) * Real.cos ((n : ℝ) * x)) =
      fun x ↦ Real.cos (((m - n : ℤ) : ℝ) * x) / 2 +
        Real.cos (((m + n : ℤ) : ℝ) * x) / 2 := by
    ext x
    push_cast
    rw [sub_mul, add_mul, ← add_div, ← Real.two_mul_cos_mul_cos]
    ring
  rw [hprod, intervalIntegral.integral_add
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_div, intervalIntegral.integral_div,
    integral_cos_int_two_pi, integral_cos_int_two_pi]
  by_cases hmn : m = n
  · subst hmn
    by_cases hm : m = 0
    · subst hm; simp; ring
    · have h1 : (m : ℤ) - m = 0 := sub_self _
      have h2 : (m : ℤ) + m ≠ 0 := by omega
      simp [hm, h2]
  · have h1 : (m : ℤ) - n ≠ 0 := by omega
    have h2 : (m : ℤ) + n ≠ 0 := by omega
    simp [hmn, h1, h2]

theorem integral_sin_mul_sin_two_pi (m n : ℕ) :
    ∫ x in (0 : ℝ)..(2 * π), Real.sin ((m : ℝ) * x) * Real.sin ((n : ℝ) * x) =
      if m = n then (if m = 0 then 0 else π) else 0 := by
  have hprod : (fun x : ℝ ↦ Real.sin ((m : ℝ) * x) * Real.sin ((n : ℝ) * x)) =
      fun x ↦ Real.cos (((m - n : ℤ) : ℝ) * x) / 2 -
        Real.cos (((m + n : ℤ) : ℝ) * x) / 2 := by
    ext x
    push_cast
    rw [sub_mul, add_mul, ← sub_div, ← Real.two_mul_sin_mul_sin]
    ring
  rw [hprod, intervalIntegral.integral_sub
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_div, intervalIntegral.integral_div,
    integral_cos_int_two_pi, integral_cos_int_two_pi]
  by_cases hmn : m = n
  · subst hmn
    by_cases hm : m = 0
    · subst hm; simp
    · have h1 : (m : ℤ) - m = 0 := sub_self _
      have h2 : (m : ℤ) + m ≠ 0 := by omega
      simp [hm, h2]
  · have h1 : (m : ℤ) - n ≠ 0 := by omega
    have h2 : (m : ℤ) + n ≠ 0 := by omega
    simp [hmn, h1, h2]

theorem integral_cos_tsum_eq {a : ℕ → ℝ} (ha : Summable fun n ↦ |a n|) (m : ℕ) :
    ∫ x in (0 : ℝ)..(2 * π), (∑' n : ℕ, a n * Real.cos ((n : ℝ) * x)) * Real.cos ((m : ℝ) * x) =
      if m = 0 then 2 * π * a 0 else π * a m := by
  have h2pi : (0 : ℝ) ≤ 2 * π := by positivity
  have hmul : (fun x : ℝ ↦ (∑' n : ℕ, a n * Real.cos ((n : ℝ) * x)) * Real.cos ((m : ℝ) * x)) =
      fun x ↦ ∑' n : ℕ, a n * Real.cos ((n : ℝ) * x) * Real.cos ((m : ℝ) * x) := by
    ext x
    have hs : Summable fun n : ℕ ↦ a n * Real.cos ((n : ℝ) * x) :=
      .of_norm_bounded ha fun n ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    rw [← hs.tsum_mul_right]
  rw [hmul, intervalIntegral.integral_of_le h2pi]
  set μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (2 * π))
  have hint : ∀ n : ℕ,
      Integrable (fun x ↦ a n * Real.cos ((n : ℝ) * x) * Real.cos ((m : ℝ) * x)) μ :=
    fun n ↦ (by fun_prop : Continuous _).integrableOn_Ioc
  have hnorm : Summable fun n : ℕ ↦
      ∫ x, ‖a n * Real.cos ((n : ℝ) * x) * Real.cos ((m : ℝ) * x)‖ ∂μ := by
    refine .of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_) (ha.mul_right (2 * π))
    calc ∫ x, ‖a n * Real.cos ((n : ℝ) * x) * Real.cos ((m : ℝ) * x)‖ ∂μ
        ≤ ∫ _ in Ioc (0 : ℝ) (2 * π), |a n| ∂volume := by
          refine setIntegral_mono_on (hint n).norm
            (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
            fun x _ ↦ ?_
          rw [Real.norm_eq_abs, abs_mul, abs_mul]
          exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _))
            (Real.abs_cos_le_one _)).trans
            (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
      _ = |a n| * (2 * π) := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le h2pi, sub_zero, mul_comm]
  rw [← integral_tsum_of_summable_integral_norm hint hnorm]
  have hterm : (fun n : ℕ ↦
      ∫ x, a n * Real.cos ((n : ℝ) * x) * Real.cos ((m : ℝ) * x) ∂μ) =
      fun n ↦ a n * (if n = m then (if n = 0 then 2 * π else π) else 0) := by
    ext n
    simp_rw [mul_assoc]
    rw [← intervalIntegral.integral_of_le h2pi, intervalIntegral.integral_const_mul,
      integral_cos_mul_cos_two_pi n m]
  rw [hterm, tsum_eq_single m (fun n hn ↦ by simp [hn])]
  by_cases hm : m = 0
  · subst hm; simp [mul_comm]
  · simp [hm, mul_comm]

theorem integral_sin_tsum_eq {a : ℕ → ℝ} (ha : Summable fun n ↦ |a n|) (m : ℕ) :
    ∫ x in (0 : ℝ)..(2 * π),
        (∑' n : ℕ, a n * Real.sin ((n : ℝ) * x)) * Real.sin (((m + 1 : ℕ) : ℝ) * x) =
      π * a (m + 1) := by
  have h2pi : (0 : ℝ) ≤ 2 * π := by positivity
  have hmul : (fun x : ℝ ↦ (∑' n : ℕ, a n * Real.sin ((n : ℝ) * x)) *
        Real.sin (((m + 1 : ℕ) : ℝ) * x)) =
      fun x ↦ ∑' n : ℕ, a n * Real.sin ((n : ℝ) * x) * Real.sin (((m + 1 : ℕ) : ℝ) * x) := by
    ext x
    have hs : Summable fun n : ℕ ↦ a n * Real.sin ((n : ℝ) * x) :=
      .of_norm_bounded ha fun n ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
    rw [← hs.tsum_mul_right]
  rw [hmul, intervalIntegral.integral_of_le h2pi]
  set μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (2 * π))
  have hint : ∀ n : ℕ, Integrable (fun x ↦
      a n * Real.sin ((n : ℝ) * x) * Real.sin (((m + 1 : ℕ) : ℝ) * x)) μ :=
    fun n ↦ (by fun_prop : Continuous _).integrableOn_Ioc
  have hnorm : Summable fun n : ℕ ↦
      ∫ x, ‖a n * Real.sin ((n : ℝ) * x) * Real.sin (((m + 1 : ℕ) : ℝ) * x)‖ ∂μ := by
    refine .of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_) (ha.mul_right (2 * π))
    calc ∫ x, ‖a n * Real.sin ((n : ℝ) * x) * Real.sin (((m + 1 : ℕ) : ℝ) * x)‖ ∂μ
        ≤ ∫ _ in Ioc (0 : ℝ) (2 * π), |a n| ∂volume := by
          refine setIntegral_mono_on (hint n).norm
            (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
            fun x _ ↦ ?_
          rw [Real.norm_eq_abs, abs_mul, abs_mul]
          exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _))
            (Real.abs_sin_le_one _)).trans
            (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _))
      _ = |a n| * (2 * π) := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le h2pi, sub_zero, mul_comm]
  rw [← integral_tsum_of_summable_integral_norm hint hnorm]
  have hterm : (fun n : ℕ ↦
      ∫ x, a n * Real.sin ((n : ℝ) * x) * Real.sin (((m + 1 : ℕ) : ℝ) * x) ∂μ) =
      fun n ↦ a n * (if n = m + 1 then π else 0) := by
    ext n
    simp_rw [mul_assoc]
    rw [← intervalIntegral.integral_of_le h2pi, intervalIntegral.integral_const_mul,
      integral_sin_mul_sin_two_pi n (m + 1)]
    split_ifs with h1 h2
    · omega
    · rfl
    · rfl
  rw [hterm, tsum_eq_single (m + 1) (fun n hn ↦ by simp [hn])]
  simp [mul_comm]

theorem cos_tsum_eq_imp {a b : ℕ → ℝ} (ha : Summable fun n ↦ |a n|)
    (hb : Summable fun n ↦ |b n|)
    (heq : ∀ x : ℝ, (∑' n : ℕ, a n * Real.cos ((n : ℝ) * x)) =
      ∑' n : ℕ, b n * Real.cos ((n : ℝ) * x)) :
    ∀ n : ℕ, a n = b n := by
  intro m
  have hint : ∫ x in (0 : ℝ)..(2 * π),
        (∑' n : ℕ, a n * Real.cos ((n : ℝ) * x)) * Real.cos ((m : ℝ) * x) =
      ∫ x in (0 : ℝ)..(2 * π),
        (∑' n : ℕ, b n * Real.cos ((n : ℝ) * x)) * Real.cos ((m : ℝ) * x) := by
    congr 1; ext x; rw [heq x]
  rw [integral_cos_tsum_eq ha m, integral_cos_tsum_eq hb m] at hint
  have hpi : π ≠ 0 := Real.pi_ne_zero
  split_ifs at hint with hm
  · subst hm; exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hpi) hint
  · exact mul_left_cancel₀ hpi hint

theorem sin_tsum_eq_imp {a b : ℕ → ℝ} (ha : Summable fun n ↦ |a n|)
    (hb : Summable fun n ↦ |b n|)
    (heq : ∀ x : ℝ, (∑' n : ℕ, a n * Real.sin ((n : ℝ) * x)) =
      ∑' n : ℕ, b n * Real.sin ((n : ℝ) * x)) :
    ∀ n : ℕ, 1 ≤ n → a n = b n := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hint : ∫ x in (0 : ℝ)..(2 * π),
        (∑' k : ℕ, a k * Real.sin ((k : ℝ) * x)) * Real.sin (((m + 1 : ℕ) : ℝ) * x) =
      ∫ x in (0 : ℝ)..(2 * π),
        (∑' k : ℕ, b k * Real.sin ((k : ℝ) * x)) * Real.sin (((m + 1 : ℕ) : ℝ) * x) := by
    congr 1; ext x; rw [heq x]
  rw [integral_sin_tsum_eq ha m, integral_sin_tsum_eq hb m] at hint
  exact mul_left_cancel₀ Real.pi_ne_zero hint

/-! ### Bernoulli prefix-sum and convolution polynomial builders (`Lemma \ref{th-2.1}`) -/

private lemma eval_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (x : ℝ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [ha, ih]

/-- Exact polynomial `Q_p` in `ℝ[X]` satisfying `Q_p(n) = ∑ k ∈ range n, k^p` for all `n : ℕ`. -/
def powPrefixPoly (p : ℕ) : Polynomial ℝ :=
  (1 / ((p + 1 : ℕ) : ℝ)) •
    ((Polynomial.bernoulli (p + 1)).map (algebraMap ℚ ℝ) -
      Polynomial.C (_root_.bernoulli (p + 1) : ℝ))

theorem powPrefixPoly_coeff_succ (p : ℕ) :
    (powPrefixPoly p).coeff (p + 1) = 1 / ((p + 1 : ℕ) : ℝ) := by
  have h0 : (Polynomial.C (_root_.bernoulli (p + 1) : ℝ)).coeff (p + 1) = 0 :=
    Polynomial.coeff_C_of_ne_zero (Nat.succ_ne_zero p)
  have hb : (Polynomial.bernoulli (p + 1)).coeff (p + 1) = 1 := by
    rw [Polynomial.coeff_bernoulli, ite_eq_left le_rfl, Nat.sub_self, _root_.bernoulli_zero,
      Nat.choose_self, Nat.cast_one, mul_one]
  simp [powPrefixPoly, smul_eq_mul, h0, hb]

theorem powPrefixPoly_natDegree (p : ℕ) : (powPrefixPoly p).natDegree = p + 1 := by
  have hle : (powPrefixPoly p).natDegree ≤ p + 1 := by
    refine (Polynomial.natDegree_smul_le _ _).trans ?_
    refine (Polynomial.natDegree_sub_le _ _).trans ?_
    rw [Polynomial.natDegree_C, Nat.max_zero]
    refine (Polynomial.natDegree_map_le).trans (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr ?_)
    intro n hn
    rw [Polynomial.coeff_bernoulli, ite_eq_right (Nat.not_le_of_gt hn)]
  have hge : p + 1 ≤ (powPrefixPoly p).natDegree := by
    refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [powPrefixPoly_coeff_succ]
    positivity
  exact le_antisymm hle hge

theorem powPrefixPoly_eval (p n : ℕ) :
    (powPrefixPoly p).eval (n : ℝ) = ∑ k ∈ Finset.range n, (k : ℝ) ^ p := by
  have hrat := Polynomial.sum_range_pow_eq_bernoulli_sub n p
  have hr : ((p + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero p)
  have hsum : (∑ k ∈ Finset.range n, (k : ℚ) ^ p) =
      (1 / ((p + 1 : ℕ) : ℚ)) * ((Polynomial.bernoulli (p + 1)).eval (n : ℚ) -
        _root_.bernoulli (p + 1)) := by
    have hrat' : ((p + 1 : ℕ) : ℚ) * ∑ k ∈ Finset.range n, (k : ℚ) ^ p =
        (Polynomial.bernoulli (p + 1)).eval (n : ℚ) - _root_.bernoulli (p + 1) := by
      simpa [Nat.cast_succ] using hrat
    rw [← hrat']
    field_simp
  have hmap := congrArg (algebraMap ℚ ℝ) hsum
  simp only [map_sum, map_pow, map_natCast, map_mul, map_div₀, map_one, map_sub] at hmap
  rw [hmap]
  simp only [powPrefixPoly, Polynomial.eval_smul, Polynomial.eval_sub,
    Polynomial.eval_C, smul_eq_mul, eq_ratCast]
  rw [Polynomial.eval_map, Polynomial.eval₂_at_natCast, eq_ratCast]

/-- Polynomial representing `∑ i ∈ Finset.Icc 1 n, (i : ℝ) ^ k` (`Lemma 2.3` / `\ref{th-2.1}`). -/
def powIccPoly (k : ℕ) : Polynomial ℝ :=
  powPrefixPoly k + Polynomial.X ^ k

theorem powIccPoly_natDegree (k : ℕ) : (powIccPoly k).natDegree = k + 1 := by
  have hdeg : (Polynomial.X ^ k : Polynomial ℝ).natDegree = k := Polynomial.natDegree_X_pow k
  have h1 : (powPrefixPoly k).natDegree = k + 1 := powPrefixPoly_natDegree k
  have hlt : (Polynomial.X ^ k : Polynomial ℝ).natDegree < (powPrefixPoly k).natDegree := by
    omega
  rw [powIccPoly, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, h1]

theorem powIccPoly_eval {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (powIccPoly k).eval (n : ℝ) = ∑ i ∈ Finset.Icc 1 n, (i : ℝ) ^ k := by
  rw [powIccPoly, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, powPrefixPoly_eval]
  have hsplit : ∑ i ∈ Finset.range (n + 1), (i : ℝ) ^ k =
      (∑ i ∈ Finset.range n, (i : ℝ) ^ k) + (n : ℝ) ^ k := Finset.sum_range_succ _ n
  rw [← hsplit]
  have h0 : (0 : ℝ) ^ k = 0 := zero_pow (by omega)
  have hzero : ∑ i ∈ Finset.range (n + 1), (i : ℝ) ^ k =
      (0 : ℝ) ^ k + ∑ i ∈ Finset.Icc 1 n, (i : ℝ) ^ k := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos n)]
    simp only [Nat.cast_zero, zero_add, Nat.succ_eq_add_one]
    rfl
  rw [hzero, h0, zero_add]

/-- Polynomial `Q` of degree `≤ P.natDegree + 1` with `Q(0) = 0` and
`Q(n) = ∑ i ∈ Finset.range n, P(i)`. -/
def polyPrefixSum (P : Polynomial ℝ) : Polynomial ℝ :=
  ∑ p ∈ Finset.range (P.natDegree + 1), P.coeff p • powPrefixPoly p

theorem polyPrefixSum_natDegree_le (P : Polynomial ℝ) :
    (polyPrefixSum P).natDegree ≤ P.natDegree + 1 := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun p hp ↦ ?_
  refine (Polynomial.natDegree_smul_le _ _).trans ?_
  rw [powPrefixPoly_natDegree]
  exact Nat.add_le_add_right (Nat.le_of_lt_succ (Finset.mem_range.mp hp)) 1

theorem polyPrefixSum_eval (P : Polynomial ℝ) (n : ℕ) :
    (polyPrefixSum P).eval (n : ℝ) = ∑ k ∈ Finset.range n, P.eval (k : ℝ) := by
  simp only [polyPrefixSum]
  rw [eval_finset_sum]
  simp only [Polynomial.eval_smul, smul_eq_mul, powPrefixPoly_eval]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.eval_eq_sum_range]

theorem polyPrefixSum_eval_zero (P : Polynomial ℝ) : (polyPrefixSum P).eval 0 = 0 := by
  simpa using polyPrefixSum_eval P 0

/-- Polynomial representing `∑' j, w j * Q(j + 1 + x)` as a polynomial in `x`. -/
def polyTailShift (w : ℕ → ℝ) (Q : Polynomial ℝ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (Q.natDegree + 1),
    ∑ m ∈ Finset.range (k + 1),
      Polynomial.C (Q.coeff k * (k.choose m : ℝ) *
        ∑' j : ℕ, w j * ((j + 1 : ℕ) : ℝ) ^ (k - m)) * Polynomial.X ^ m

theorem polyTailShift_natDegree_le (w : ℕ → ℝ) (Q : Polynomial ℝ) :
    (polyTailShift w Q).natDegree ≤ Q.natDegree := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm ↦ ?_
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  rw [Polynomial.natDegree_X_pow]
  exact (Nat.le_of_lt_succ (Finset.mem_range.mp hm)).trans
    (Nat.le_of_lt_succ (Finset.mem_range.mp hk))

theorem polyTailShift_eval {w : ℕ → ℝ}
    (hw : ∀ d : ℕ, Summable fun j : ℕ ↦ |w j| * ((j + 1 : ℕ) : ℝ) ^ d)
    (Q : Polynomial ℝ) (x : ℝ) :
    (polyTailShift w Q).eval x =
      ∑' j : ℕ, w j * Q.eval (((j + 1 : ℕ) : ℝ) + x) := by
  have hsum : ∀ (d : ℕ), Summable fun j : ℕ ↦ w j * ((j + 1 : ℕ) : ℝ) ^ d := fun d ↦
    .of_norm_bounded (hw d) fun j ↦ by
      have hj_abs : |((j + 1 : ℕ) : ℝ)| = ((j + 1 : ℕ) : ℝ) :=
        abs_of_nonneg (Nat.cast_nonneg _)
      rw [Real.norm_eq_abs, abs_mul, abs_pow, hj_abs]
  have hpow : ∀ (k : ℕ),
      (∑' j : ℕ, w j * (((j + 1 : ℕ) : ℝ) + x) ^ k) =
        ∑ m ∈ Finset.range (k + 1),
          (k.choose m : ℝ) * (∑' j : ℕ, w j * ((j + 1 : ℕ) : ℝ) ^ (k - m)) * x ^ m := by
    intro k
    have hpt : (fun j : ℕ ↦ w j * (((j + 1 : ℕ) : ℝ) + x) ^ k) =
        fun j ↦ ∑ m ∈ Finset.range (k + 1),
          ((k.choose m : ℝ) * (w j * ((j + 1 : ℕ) : ℝ) ^ (k - m)) * x ^ m) := by
      ext j
      rw [add_comm ((j + 1 : ℕ) : ℝ) x, add_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hpt, Summable.tsum_finsetSum (fun m _ ↦ ((hsum (k - m)).mul_left _).mul_right _)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [tsum_mul_right, tsum_mul_left]
  have hQ_sum : (fun j : ℕ ↦ w j * Q.eval (((j + 1 : ℕ) : ℝ) + x)) =
      fun j ↦ ∑ k ∈ Finset.range (Q.natDegree + 1),
        (Q.coeff k * (w j * (((j + 1 : ℕ) : ℝ) + x) ^ k)) := by
    ext j
    rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hsumm_k : ∀ k ∈ Finset.range (Q.natDegree + 1),
      Summable fun j : ℕ ↦ Q.coeff k * (w j * (((j + 1 : ℕ) : ℝ) + x) ^ k) := by
    intro k _
    have hinner : (fun j : ℕ ↦ Q.coeff k * (w j * (((j + 1 : ℕ) : ℝ) + x) ^ k)) =
        fun j ↦ ∑ m ∈ Finset.range (k + 1),
          (Q.coeff k * (k.choose m : ℝ) * x ^ m) * (w j * ((j + 1 : ℕ) : ℝ) ^ (k - m)) := by
      ext j
      rw [add_comm ((j + 1 : ℕ) : ℝ) x, add_pow, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hinner]
    exact summable_sum fun m _ ↦ (hsum (k - m)).mul_left _
  rw [hQ_sum, Summable.tsum_finsetSum hsumm_k]
  simp only [polyTailShift]
  rw [eval_finset_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [eval_finset_sum]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  rw [tsum_mul_left, hpow k, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ by ring

/-- Polynomial representing `∑ i ∈ Finset.range n, P(i) * Q(n - i)` for all `n : ℕ`. -/
def polyConvRange (P Q : Polynomial ℝ) : Polynomial ℝ :=
  ∑ a ∈ Finset.range (P.natDegree + 1),
    ∑ b ∈ Finset.range (Q.natDegree + 1),
      ∑ r ∈ Finset.range (b + 1),
        Polynomial.C (P.coeff a * Q.coeff b * (-1 : ℝ) ^ (b - r) * (b.choose r : ℝ)) *
          Polynomial.X ^ r * powPrefixPoly (a + b - r)

theorem polyConvRange_natDegree_le (P Q : Polynomial ℝ) :
    (polyConvRange P Q).natDegree ≤ P.natDegree + Q.natDegree + 1 := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun a ha ↦ ?_
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun b hb ↦ ?_
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun r hr ↦ ?_
  have hr_le : r ≤ b := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
  have ha_le : a ≤ P.natDegree := Nat.le_of_lt_succ (Finset.mem_range.mp ha)
  have hb_le : b ≤ Q.natDegree := Nat.le_of_lt_succ (Finset.mem_range.mp hb)
  refine (Polynomial.natDegree_mul_le).trans ?_
  have h1 : (Polynomial.C (P.coeff a * Q.coeff b * (-1 : ℝ) ^ (b - r) * (b.choose r : ℝ)) *
      Polynomial.X ^ r).natDegree ≤ r :=
    (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow r).le
  have h2 : (powPrefixPoly (a + b - r)).natDegree = a + b - r + 1 := powPrefixPoly_natDegree _
  omega

theorem polyConvRange_eval (P Q : Polynomial ℝ) (n : ℕ) :
    (polyConvRange P Q).eval (n : ℝ) =
      ∑ i ∈ Finset.range n, P.eval (i : ℝ) * Q.eval ((n - i : ℕ) : ℝ) := by
  simp only [polyConvRange]
  rw [eval_finset_sum]
  have hlin : ∀ a ∈ Finset.range (P.natDegree + 1),
      (∑ b ∈ Finset.range (Q.natDegree + 1),
        ∑ r ∈ Finset.range (b + 1),
          Polynomial.C (P.coeff a * Q.coeff b * (-1 : ℝ) ^ (b - r) * (b.choose r : ℝ)) *
            Polynomial.X ^ r * powPrefixPoly (a + b - r)).eval (n : ℝ) =
      ∑ b ∈ Finset.range (Q.natDegree + 1),
        ∑ r ∈ Finset.range (b + 1),
          ∑ i ∈ Finset.range n,
            (P.coeff a * Q.coeff b * (-1 : ℝ) ^ (b - r) * (b.choose r : ℝ)) *
              (n : ℝ) ^ r * (i : ℝ) ^ (a + b - r) := by
    intro a _
    rw [eval_finset_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [eval_finset_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      powPrefixPoly_eval, Finset.mul_sum]
  rw [Finset.sum_congr rfl hlin]
  have hrhs : ∀ i ∈ Finset.range n,
      P.eval (i : ℝ) * Q.eval ((n - i : ℕ) : ℝ) =
        ∑ a ∈ Finset.range (P.natDegree + 1),
          ∑ b ∈ Finset.range (Q.natDegree + 1),
            ∑ r ∈ Finset.range (b + 1),
              (P.coeff a * Q.coeff b * (-1 : ℝ) ^ (b - r) * (b.choose r : ℝ)) *
                (n : ℝ) ^ r * (i : ℝ) ^ (a + b - r) := by
    intro i hi
    have hin : i ≤ n := (Finset.mem_range.mp hi).le
    rw [Nat.cast_sub hin, Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hbin : ((n : ℝ) - (i : ℝ)) ^ b =
        ∑ r ∈ Finset.range (b + 1),
          (-1 : ℝ) ^ (b - r) * (b.choose r : ℝ) * (n : ℝ) ^ r * (i : ℝ) ^ (b - r) := by
      rw [sub_eq_add_neg, add_pow]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [neg_eq_neg_one_mul, mul_pow]
      ring
    rw [hbin, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrb : r ≤ b := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
    have hpow : (i : ℝ) ^ a * (i : ℝ) ^ (b - r) = (i : ℝ) ^ (a + b - r) := by
      rw [← pow_add, show a + (b - r) = a + b - r by omega]
    calc P.coeff a * (i : ℝ) ^ a *
          (Q.coeff b * ((-1 : ℝ) ^ (b - r) * (b.choose r : ℝ) * (n : ℝ) ^ r *
            (i : ℝ) ^ (b - r)))
        = P.coeff a * Q.coeff b * (-1 : ℝ) ^ (b - r) * (b.choose r : ℝ) * (n : ℝ) ^ r *
            ((i : ℝ) ^ a * (i : ℝ) ^ (b - r)) := by ring
      _ = P.coeff a * Q.coeff b * (-1 : ℝ) ^ (b - r) * (b.choose r : ℝ) * (n : ℝ) ^ r *
            (i : ℝ) ^ (a + b - r) := by rw [hpow]
  rw [Finset.sum_congr rfl hrhs]
  conv_rhs =>
    rw [Finset.sum_comm]
    arg 2; ext a
    rw [Finset.sum_comm]
    arg 2; ext b
    rw [Finset.sum_comm]

end Papers.arxiv_2608_05677

end
