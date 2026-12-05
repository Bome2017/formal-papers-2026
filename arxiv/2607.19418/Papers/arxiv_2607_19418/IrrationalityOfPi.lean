module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Lerner, "The Irrationality of $e$ and
   $π$", arXiv:2607.19418 (v1), https://arxiv.org/abs/2607.19418v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.Real.Irrational

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The Irrationality of $\pi$

Formalization of the integral-recurrence proof of the irrationality of $\pi$ from L. Lerner,
"The Irrationality of $e$ and $\pi$" (`arXiv:2607.19418v1`).

## Main declarations

- `piIntegral`: the parametrized integral $R_n(x) = \int_{-1}^{1} (1 - u^2)^n \cos(xu)\,du$.
- `piIntegral_eq_re_complex_integral`: complex exponential representation of $R_n(x)$.
- `piIntegral_zero`, `piIntegral_one`, `piIntegral_recurrence`: base cases and second-order
  recurrence for $R_n(x)$.
- `piNormalizedSeq`: the normalized sequence $Q_n(x)$ with $R_n(x) = 2^{n+1} x^{-(2n+1)} n! Q_n(x)$.
- `piPoly`: integer polynomials $P_n$ of degree at most $n$ evaluating to $Q_n(\pi/2)$ at $\pi/2$.
- `irrational_pi`: irrationality of $\pi$ deduced from the integrality, positivity, and
  asymptotic vanishing of $b^{2n+1} Q_n(\pi/2)$ under a rational assumption $\pi/2 = a/b$.

## Source correspondence

- Formalizes the section "The Irrationality of $\pi$" of `Irrationality_of_e_Math_Mag.tex`
  (`arXiv:2607.19418v1`), including the integral $R_n(x)$, its recurrence, the normalized
  sequence $Q_n(x)$, its polynomial evaluation at $x = \pi/2$, and the irrationality of $\pi$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_19418

open Filter MeasureTheory Topology

/-- The trigonometric integral $R_n(x) = \int_{-1}^{1} (1 - u^2)^n \cos(xu)\,du$. -/
@[expose] noncomputable def piIntegral (n : ℕ) (x : ℝ) : ℝ :=
  ∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ n * Real.cos (x * u)

/-- Definitional unfolding of `piIntegral`. -/
theorem piIntegral_def (n : ℕ) (x : ℝ) :
    piIntegral n x = ∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ n * Real.cos (x * u) := rfl

private lemma intervalIntegrable_piIntegrand (n : ℕ) (x : ℝ) :
    IntervalIntegrable (fun u : ℝ ↦ (1 - u ^ 2) ^ n * Real.cos (x * u)) volume (-1) 1 :=
  (by fun_prop : Continuous fun u : ℝ ↦ (1 - u ^ 2) ^ n * Real.cos (x * u)).intervalIntegrable
    (-1) 1

/-- Complex exponential representation of `piIntegral`. -/
theorem piIntegral_eq_re_complex_integral (n : ℕ) (x : ℝ) :
    piIntegral n x =
      (∫ u in (-1 : ℝ)..1,
        ((1 - u ^ 2 : ℝ) : ℂ) ^ n * Complex.exp (Complex.I * x * u)).re := by
  rw [piIntegral_def]
  have hint : IntervalIntegrable
      (fun u : ℝ ↦ ((1 - u ^ 2 : ℝ) : ℂ) ^ n * Complex.exp (Complex.I * x * u)) volume (-1) 1 :=
    (by fun_prop : Continuous fun u : ℝ ↦
      ((1 - u ^ 2 : ℝ) : ℂ) ^ n * Complex.exp (Complex.I * x * u)).intervalIntegrable (-1) 1
  have hre := Complex.reCLM.intervalIntegral_comp_comm hint
  simp only [Complex.reCLM_apply] at hre
  rw [← hre]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  have hpow : ((1 - u ^ 2 : ℝ) : ℂ) ^ n = (((1 - u ^ 2) ^ n : ℝ) : ℂ) := by push_cast; rfl
  have hexp : Complex.I * (x : ℂ) * (u : ℂ) = ((x * u : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hpow, Complex.re_ofReal_mul, hexp, Complex.exp_ofReal_mul_I_re]

/-- Base value of `piIntegral` at index zero: $x R_0(x) = 2 \sin x$. -/
theorem piIntegral_zero (x : ℝ) : x * piIntegral 0 x = 2 * Real.sin x := by
  rw [piIntegral_def, ← intervalIntegral.integral_const_mul]
  have hderiv : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ Real.sin (x * t))
        (x * ((1 - u ^ 2) ^ 0 * Real.cos (x * u))) u := by
    intro u _
    have hd : HasDerivAt (fun t : ℝ ↦ Real.sin (x * t)) (Real.cos (x * u) * (x * 1)) u :=
      ((hasDerivAt_id u).const_mul x).sin
    convert hd using 1
    ring
  have hint : IntervalIntegrable
      (fun u : ℝ ↦ x * ((1 - u ^ 2) ^ 0 * Real.cos (x * u))) volume (-1) 1 :=
    (by fun_prop : Continuous fun u : ℝ ↦
      x * ((1 - u ^ 2) ^ 0 * Real.cos (x * u))).intervalIntegrable (-1) 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [Real.sin_neg]
  ring

/-- Base value of `piIntegral` at index one: $x^3 R_1(x) = 4(\sin x - x \cos x)$. -/
theorem piIntegral_one (x : ℝ) :
    x ^ 3 * piIntegral 1 x = 4 * (Real.sin x - x * Real.cos x) := by
  rw [piIntegral_def, ← intervalIntegral.integral_const_mul]
  let F : ℝ → ℝ := fun t ↦
    x ^ 2 * (1 - t ^ 2) * Real.sin (x * t) - 2 * x * t * Real.cos (x * t) + 2 * Real.sin (x * t)
  have hderiv : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt F (x ^ 3 * ((1 - u ^ 2) ^ 1 * Real.cos (x * u))) u := by
    intro u _
    have h1 : HasDerivAt (fun t : ℝ ↦ x ^ 2 * (1 - t ^ 2)) (x ^ 2 * (0 - 2 * u ^ 1 * 1)) u :=
      ((hasDerivAt_const u 1).sub ((hasDerivAt_id u).pow 2)).const_mul (x ^ 2)
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.sin (x * t)) (Real.cos (x * u) * (x * 1)) u :=
      ((hasDerivAt_id u).const_mul x).sin
    have h3 : HasDerivAt (fun t : ℝ ↦ 2 * x * t) (2 * x * 1) u :=
      (hasDerivAt_id u).const_mul (2 * x)
    have h4 : HasDerivAt (fun t : ℝ ↦ Real.cos (x * t)) (-Real.sin (x * u) * (x * 1)) u :=
      ((hasDerivAt_id u).const_mul x).cos
    convert ((h1.mul h2).sub (h3.mul h4)).add (h2.const_mul 2) using 1
    ring
  have hint : IntervalIntegrable
      (fun u : ℝ ↦ x ^ 3 * ((1 - u ^ 2) ^ 1 * Real.cos (x * u))) volume (-1) 1 :=
    (by fun_prop : Continuous fun u : ℝ ↦
      x ^ 3 * ((1 - u ^ 2) ^ 1 * Real.cos (x * u))).intervalIntegrable (-1) 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F]
  simp [Real.sin_neg, Real.cos_neg]
  ring

/-- Second-order recurrence satisfied by `piIntegral` for $n \ge 1$. -/
theorem piIntegral_recurrence (n : ℕ) (hn : 1 ≤ n) (x : ℝ) :
    x ^ 2 * piIntegral (n + 1) x =
      2 * (n + 1) * (2 * n + 1) * piIntegral n x - 4 * n * (n + 1) * piIntegral (n - 1) x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Nat.add_sub_cancel]
  let g : ℝ → ℝ := fun u ↦
    (x ^ 2 * (1 - u ^ 2) ^ (k + 2) -
      2 * ((k : ℝ) + 2) * (2 * (k : ℝ) + 3) * (1 - u ^ 2) ^ (k + 1) +
      4 * ((k : ℝ) + 1) * ((k : ℝ) + 2) * (1 - u ^ 2) ^ k) * Real.cos (x * u)
  let G : ℝ → ℝ := fun t ↦
    x * (1 - t ^ 2) ^ (k + 2) * Real.sin (x * t) -
      2 * ((k : ℝ) + 2) * t * (1 - t ^ 2) ^ (k + 1) * Real.cos (x * t)
  have hderiv : ∀ u ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt G (g u) u := by
    intro u _
    have hpoly : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (0 - 2 * u ^ 1 * 1) u :=
      (hasDerivAt_const u 1).sub ((hasDerivAt_id u).pow 2)
    have hp2 : HasDerivAt (fun t : ℝ ↦ x * (1 - t ^ 2) ^ (k + 2))
        (x * ((k + 2 : ℕ) * (1 - u ^ 2) ^ (k + 1) * (0 - 2 * u ^ 1 * 1))) u :=
      (hpoly.pow (k + 2)).const_mul x
    have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin (x * t)) (Real.cos (x * u) * (x * 1)) u :=
      ((hasDerivAt_id u).const_mul x).sin
    have hp1 : HasDerivAt (fun t : ℝ ↦ 2 * ((k : ℝ) + 2) * t * (1 - t ^ 2) ^ (k + 1))
        ((2 * ((k : ℝ) + 2) * 1) * (1 - u ^ 2) ^ (k + 1) +
          (2 * ((k : ℝ) + 2) * u) *
            ((k + 1 : ℕ) * (1 - u ^ 2) ^ k * (0 - 2 * u ^ 1 * 1))) u :=
      ((hasDerivAt_id u).const_mul (2 * ((k : ℝ) + 2))).mul (hpoly.pow (k + 1))
    have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos (x * t)) (-Real.sin (x * u) * (x * 1)) u :=
      ((hasDerivAt_id u).const_mul x).cos
    convert (hp2.mul hsin).sub (hp1.mul hcos) using 1
    simp only [g, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
    have hp_eq2 : (1 - u ^ 2) ^ (k + 2) = (1 - u ^ 2) ^ (k + 1) * (1 - u ^ 2) := by ring
    have hp_eq1 : (1 - u ^ 2) ^ (k + 1) = (1 - u ^ 2) ^ k * (1 - u ^ 2) := by ring
    rw [hp_eq2, hp_eq1]
    ring
  have hint_g : IntervalIntegrable g volume (-1) 1 :=
    (by fun_prop : Continuous g).intervalIntegrable (-1) 1
  have hzero : ∫ u in (-1 : ℝ)..1, g u = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_g]
    simp [G]
  have hsplit : ∫ u in (-1 : ℝ)..1, g u =
      x ^ 2 * piIntegral (k + 2) x -
        (2 * ((k : ℝ) + 2) * (2 * (k : ℝ) + 3) * piIntegral (k + 1) x -
          4 * ((k : ℝ) + 1) * ((k : ℝ) + 2) * piIntegral k x) := by
    have hcongr : ∫ u in (-1 : ℝ)..1, g u =
        ∫ u in (-1 : ℝ)..1,
          (x ^ 2 * ((1 - u ^ 2) ^ (k + 2) * Real.cos (x * u)) -
            (2 * ((k : ℝ) + 2) * (2 * (k : ℝ) + 3) *
              ((1 - u ^ 2) ^ (k + 1) * Real.cos (x * u)) -
              4 * ((k : ℝ) + 1) * ((k : ℝ) + 2) *
                ((1 - u ^ 2) ^ k * Real.cos (x * u)))) := by
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      simp only [g]
      ring
    have i2 := (intervalIntegrable_piIntegrand (k + 2) x).const_mul (x ^ 2)
    have i1 := (intervalIntegrable_piIntegrand (k + 1) x).const_mul
      (2 * ((k : ℝ) + 2) * (2 * (k : ℝ) + 3))
    have i0 := (intervalIntegrable_piIntegrand k x).const_mul
      (4 * ((k : ℝ) + 1) * ((k : ℝ) + 2))
    rw [hcongr, intervalIntegral.integral_sub i2 (i1.sub i0),
      intervalIntegral.integral_sub i1 i0,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    simp only [piIntegral_def]
  push_cast
  linarith

/-- Normalized sequence $Q_n(x)$ satisfying $R_n(x) = 2^{n+1} x^{-(2n+1)} n!\, Q_n(x)$. -/
@[expose] noncomputable def piNormalizedSeq : ℕ → ℝ → ℝ
  | 0, x => Real.sin x
  | 1, x => Real.sin x - x * Real.cos x
  | n + 2, x => (2 * (n : ℝ) + 3) * piNormalizedSeq (n + 1) x - x ^ 2 * piNormalizedSeq n x

/-- Definitional unfolding of `piNormalizedSeq`. -/
theorem piNormalizedSeq_def (n : ℕ) (x : ℝ) :
    piNormalizedSeq n x = match n with
      | 0 => Real.sin x
      | 1 => Real.sin x - x * Real.cos x
      | k + 2 => (2 * (k : ℝ) + 3) * piNormalizedSeq (k + 1) x - x ^ 2 * piNormalizedSeq k x := by
  cases n with
  | zero => rfl
  | succ k => cases k <;> rfl

/-- Base value of `piNormalizedSeq` at index zero. -/
@[simp, grind =]
theorem piNormalizedSeq_zero (x : ℝ) : piNormalizedSeq 0 x = Real.sin x := rfl

/-- Base value of `piNormalizedSeq` at index one. -/
@[simp, grind =]
theorem piNormalizedSeq_one (x : ℝ) :
    piNormalizedSeq 1 x = Real.sin x - x * Real.cos x := rfl

/-- Recursive step of `piNormalizedSeq` at index $n + 2$. -/
@[simp, grind =]
theorem piNormalizedSeq_succ_succ (n : ℕ) (x : ℝ) :
    piNormalizedSeq (n + 2) x =
      (2 * (n : ℝ) + 3) * piNormalizedSeq (n + 1) x - x ^ 2 * piNormalizedSeq n x := rfl

/-- Second-order recurrence for `piNormalizedSeq` at index $n \ge 1$. -/
theorem piNormalizedSeq_recurrence (n : ℕ) (hn : 1 ≤ n) (x : ℝ) :
    piNormalizedSeq (n + 1) x =
      (2 * (n : ℝ) + 1) * piNormalizedSeq n x - x ^ 2 * piNormalizedSeq (n - 1) x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Nat.add_sub_cancel, piNormalizedSeq_succ_succ]
  push_cast
  ring

/-- Closed-form relation expressing `piIntegral` in terms of `piNormalizedSeq` for $x \ne 0$. -/
theorem piIntegral_eq_mul_piNormalizedSeq (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    piIntegral n x =
      2 ^ (n + 1) * x ^ (-(2 * (n : ℤ) + 1)) * (Nat.factorial n : ℝ) * piNormalizedSeq n x := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · have h0 := piIntegral_zero x
      simp only [piNormalizedSeq_zero, pow_one, Nat.cast_zero, mul_zero, zero_add,
        Nat.factorial_zero, Nat.cast_one, mul_one, zpow_neg_one]
      field_simp
      linarith
    · have h1 := piIntegral_one x
      simp only [piNormalizedSeq_one, Nat.reduceAdd, Nat.cast_one, mul_one, Nat.factorial_one]
      rw [show (-(2 + 1 : ℤ)) = -((3 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
      field_simp
      linarith
    · have hk1 : k + 1 < k + 2 := Nat.lt_succ_self (k + 1)
      have hk0 : k < k + 2 := by omega
      have ih1 := ih (k + 1) hk1
      have ih0 := ih k hk0
      have hrec := piIntegral_recurrence (k + 1) (by omega) x
      simp only [Nat.add_sub_cancel] at hrec
      have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
      apply mul_left_cancel₀ hx2
      rw [hrec, ih1, ih0, piNormalizedSeq_succ_succ]
      rw [show (-(2 * ((k + 2 : ℕ) : ℤ) + 1)) = -((2 * k + 5 : ℕ) : ℤ) by push_cast; ring,
        show (-(2 * ((k + 1 : ℕ) : ℤ) + 1)) = -((2 * k + 3 : ℕ) : ℤ) by push_cast; ring,
        show (-(2 * (k : ℤ) + 1)) = -((2 * k + 1 : ℕ) : ℤ) by push_cast; ring,
        zpow_neg, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, zpow_natCast]
      have hfac1 : (Nat.factorial (k + 1) : ℝ) = ((k : ℝ) + 1) * (Nat.factorial k : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hfac2 : (Nat.factorial (k + 2) : ℝ) =
          ((k : ℝ) + 2) * ((k : ℝ) + 1) * (Nat.factorial k : ℝ) := by
        rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
      rw [hfac1, hfac2]
      push_cast
      field_simp
      ring

/-- Integer polynomials $P_n \in \mathbb{Z}[X]$ such that $P_n(\pi/2) = Q_n(\pi/2)$. -/
@[expose] noncomputable def piPoly : ℕ → Polynomial ℤ
  | 0 => 1
  | 1 => 1
  | n + 2 => Polynomial.C (2 * (n : ℤ) + 3) * piPoly (n + 1) - Polynomial.X ^ 2 * piPoly n

/-- Definitional unfolding of `piPoly`. -/
theorem piPoly_def (n : ℕ) :
    piPoly n = match n with
      | 0 => 1
      | 1 => 1
      | k + 2 =>
          Polynomial.C (2 * (k : ℤ) + 3) * piPoly (k + 1) - Polynomial.X ^ 2 * piPoly k := by
  cases n with
  | zero => rfl
  | succ k => cases k <;> rfl

/-- Base value of `piPoly` at index zero. -/
@[simp, grind =]
theorem piPoly_zero : piPoly 0 = 1 := rfl

/-- Base value of `piPoly` at index one. -/
@[simp, grind =]
theorem piPoly_one : piPoly 1 = 1 := rfl

/-- Recursive step of `piPoly` at index $n + 2$. -/
@[simp, grind =]
theorem piPoly_succ_succ (n : ℕ) :
    piPoly (n + 2) =
      Polynomial.C (2 * (n : ℤ) + 3) * piPoly (n + 1) - Polynomial.X ^ 2 * piPoly n := rfl

/-- Degree bound $\deg(P_n) \le n$ for `piPoly`. -/
theorem piPoly_natDegree_le (n : ℕ) : (piPoly n).natDegree ≤ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · simp
    · simp
    · have ih1 : (piPoly (k + 1)).natDegree ≤ k + 1 := ih (k + 1) (by omega)
      have ih0 : (piPoly k).natDegree ≤ k := ih k (by omega)
      rw [piPoly_succ_succ]
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · refine (Polynomial.natDegree_mul_le).trans ?_
        rw [Polynomial.natDegree_C]
        omega
      · refine (Polynomial.natDegree_mul_le).trans ?_
        have hx2 : (Polynomial.X ^ 2 : Polynomial ℤ).natDegree ≤ 2 := by
          simp
        omega

/-- Evaluation of `piPoly n` at $\pi / 2$ equals `piNormalizedSeq n (Real.pi / 2)`. -/
theorem piNormalizedSeq_pi_div_two_eq_eval (n : ℕ) :
    piNormalizedSeq n (Real.pi / 2) = (piPoly n).eval₂ (Int.castRingHom ℝ) (Real.pi / 2) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · simp [Real.sin_pi_div_two]
    · simp [Real.sin_pi_div_two, Real.cos_pi_div_two]
    · have ih1 := ih (k + 1) (by omega)
      have ih0 := ih k (by omega)
      rw [piNormalizedSeq_succ_succ, piPoly_succ_succ, ih1, ih0]
      simp [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X]

/-- Under $\pi / 2 = a / b$, $b^{2n+1} Q_n(\pi / 2)$ is an integer. -/
theorem int_pow_mul_piNormalizedSeq_pi_div_two (n : ℕ) {a b : ℤ} (hb : b ≠ 0)
    (hpi : Real.pi / 2 = (a : ℝ) / b) :
    ∃ z : ℤ, (b : ℝ) ^ (2 * n + 1) * piNormalizedSeq n (Real.pi / 2) = z := by
  rw [piNormalizedSeq_pi_div_two_eq_eval, hpi]
  have hdeg : (piPoly n).natDegree < n + 1 := Nat.lt_succ_of_le (piPoly_natDegree_le n)
  rw [Polynomial.eval₂_eq_sum_range' (hn := hdeg), Finset.mul_sum]
  have hb_real : (b : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hb
  refine ⟨∑ i ∈ Finset.range (n + 1), (piPoly n).coeff i * a ^ i * b ^ (2 * n + 1 - i), ?_⟩
  rw [Int.cast_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_le : i ≤ 2 * n + 1 := by
    have hi_range := Finset.mem_range.mp hi
    omega
  simp only [Int.cast_mul, Int.cast_pow, eq_intCast]
  have hsplit : (b : ℝ) ^ (2 * n + 1) = (b : ℝ) ^ i * (b : ℝ) ^ (2 * n + 1 - i) := by
    rw [← pow_add, Nat.add_sub_cancel' hi_le]
  rw [hsplit, div_pow]
  field_simp

/-- Under $\pi / 2 = a / b$, $b^{2n+1} Q_n(\pi / 2)$ equals the scaled integral $R_n(\pi / 2)$. -/
theorem int_pow_mul_piNormalizedSeq_eq_integral (n : ℕ) {a b : ℤ} (hb : b ≠ 0)
    (hpi : Real.pi / 2 = (a : ℝ) / b) :
    (b : ℝ) ^ (2 * n + 1) * piNormalizedSeq n (Real.pi / 2) =
      ((a : ℝ) ^ (2 * n + 1) / (2 ^ (n + 1) * (Nat.factorial n : ℝ))) *
        piIntegral n (Real.pi / 2) := by
  have hpi_ne : Real.pi / 2 ≠ 0 := by positivity
  have hb_real : (b : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hb
  have ha_real : (a : ℝ) ≠ 0 := by
    intro ha0
    apply hpi_ne
    rw [hpi, ha0, zero_div]
  have hint := piIntegral_eq_mul_piNormalizedSeq n hpi_ne
  rw [hint, hpi]
  rw [show (-(2 * (n : ℤ) + 1)) = -((2 * n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg,
    zpow_natCast, div_pow]
  have hfac_ne : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp

/-- Positivity of `piIntegral n (Real.pi / 2)` for all $n \in \mathbb{N}$. -/
theorem piIntegral_pi_div_two_pos (n : ℕ) : 0 < piIntegral n (Real.pi / 2) := by
  rw [piIntegral_def]
  have hcont : ContinuousOn (fun u : ℝ ↦ (1 - u ^ 2) ^ n * Real.cos (Real.pi / 2 * u))
      (Set.Icc (-1) 1) :=
    (by fun_prop : Continuous fun u : ℝ ↦
      (1 - u ^ 2) ^ n * Real.cos (Real.pi / 2 * u)).continuousOn
  have hnonneg : ∀ u ∈ Set.Ioc (-1 : ℝ) 1,
      0 ≤ (1 - u ^ 2) ^ n * Real.cos (Real.pi / 2 * u) := by
    intro u ⟨hu1, hu2⟩
    have h1 : 0 ≤ (1 - u ^ 2) ^ n := by
      refine pow_nonneg ?_ n
      nlinarith
    have h2 : 0 ≤ Real.cos (Real.pi / 2 * u) := by
      refine Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩
      · nlinarith [Real.pi_pos]
      · nlinarith [Real.pi_pos]
    exact mul_nonneg h1 h2
  have hpos : 0 < (1 - (0 : ℝ) ^ 2) ^ n * Real.cos (Real.pi / 2 * 0) := by
    simp
  exact intervalIntegral.integral_pos (by norm_num) hcont hnonneg ⟨0, by norm_num, hpos⟩

/-- Upper bound `piIntegral n (Real.pi / 2) ≤ 2` for all $n \in \mathbb{N}$. -/
theorem piIntegral_pi_div_two_le (n : ℕ) : piIntegral n (Real.pi / 2) ≤ 2 := by
  rw [piIntegral_def]
  have hle : ∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ n * Real.cos (Real.pi / 2 * u) ≤
      ∫ _ in (-1 : ℝ)..1, (1 : ℝ) := by
    refine intervalIntegral.integral_mono_on (by norm_num)
      (intervalIntegrable_piIntegrand n (Real.pi / 2)) intervalIntegrable_const
      fun u ⟨hu1, hu2⟩ ↦ ?_
    have h1 : (1 - u ^ 2) ^ n ≤ 1 := by
      refine pow_le_one₀ ?_ ?_
      · nlinarith
      · nlinarith
    have h1_nonneg : 0 ≤ (1 - u ^ 2) ^ n := pow_nonneg (by nlinarith) n
    calc
      (1 - u ^ 2) ^ n * Real.cos (Real.pi / 2 * u)
          ≤ (1 - u ^ 2) ^ n * 1 := mul_le_mul_of_nonneg_left (Real.cos_le_one _) h1_nonneg
      _ = (1 - u ^ 2) ^ n := mul_one _
      _ ≤ 1 := h1
  have hconst : ∫ _ in (-1 : ℝ)..1, (1 : ℝ) = 2 := by
    simp
    norm_num
  linarith

/-- Irrationality of $\pi$. -/
theorem irrational_pi : Irrational Real.pi := by
  rw [irrational_iff_ne_rational]
  intro a₀ b₀ hb₀ hab₀
  let a : ℤ := if 0 < b₀ then a₀ else -a₀
  let b : ℤ := if 0 < b₀ then 2 * b₀ else -(2 * b₀)
  have hb_pos : (0 : ℤ) < b := by
    dsimp [b]
    split_ifs <;> omega
  have hb_ne : b ≠ 0 := ne_of_gt hb_pos
  have hpi : Real.pi / 2 = (a : ℝ) / b := by
    rw [hab₀]
    dsimp [a, b]
    split_ifs <;> push_cast <;> ring
  have ha_pos : (0 : ℝ) < (a : ℝ) := by
    have hpi_pos : 0 < Real.pi / 2 := by positivity
    rw [hpi] at hpi_pos
    have hb_rpos : (0 : ℝ) < (b : ℝ) := Int.cast_pos.mpr hb_pos
    exact (div_pos_iff_of_pos_right hb_rpos).mp hpi_pos
  have hlim : Tendsto (fun n : ℕ ↦ (a : ℝ) * (((a : ℝ) ^ 2) ^ n / (Nat.factorial n : ℝ)))
      atTop (𝓝 0) := by
    have h0 := (Real.summable_pow_div_factorial ((a : ℝ) ^ 2)).tendsto_atTop_zero
    simpa using h0.const_mul (a : ℝ)
  obtain ⟨n, hn⟩ := ((tendsto_order.1 hlim).2 1 zero_lt_one).exists
  obtain ⟨z, hz⟩ := int_pow_mul_piNormalizedSeq_pi_div_two n hb_ne hpi
  have heq := int_pow_mul_piNormalizedSeq_eq_integral n hb_ne hpi
  rw [hz] at heq
  have hz_pos : (0 : ℝ) < (z : ℝ) := by
    rw [heq]
    have hint_pos := piIntegral_pi_div_two_pos n
    positivity
  have hz_ge : (1 : ℝ) ≤ (z : ℝ) := by
    have hz_int : (1 : ℤ) ≤ z := Int.cast_pos.mp hz_pos
    exact_mod_cast hz_int
  have hupper : (z : ℝ) ≤ (a : ℝ) * (((a : ℝ) ^ 2) ^ n / (Nat.factorial n : ℝ)) := by
    rw [heq]
    have hint_le := piIntegral_pi_div_two_le n
    have hcoef_nonneg : 0 ≤ (a : ℝ) ^ (2 * n + 1) / (2 ^ (n + 1) * (Nat.factorial n : ℝ)) := by
      positivity
    have hpow_ge : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    calc
      ((a : ℝ) ^ (2 * n + 1) / (2 ^ (n + 1) * (Nat.factorial n : ℝ))) *
          piIntegral n (Real.pi / 2)
          ≤ ((a : ℝ) ^ (2 * n + 1) / (2 ^ (n + 1) * (Nat.factorial n : ℝ))) * 2 :=
            mul_le_mul_of_nonneg_left hint_le hcoef_nonneg
      _ = (a : ℝ) * (((a : ℝ) ^ 2) ^ n / (Nat.factorial n : ℝ)) / 2 ^ n := by
            rw [pow_add, pow_one, pow_mul, pow_succ]
            ring
      _ ≤ (a : ℝ) * (((a : ℝ) ^ 2) ^ n / (Nat.factorial n : ℝ)) / 1 := by
            refine div_le_div_of_nonneg_left ?_ zero_lt_one hpow_ge
            positivity
      _ = (a : ℝ) * (((a : ℝ) ^ 2) ^ n / (Nat.factorial n : ℝ)) := div_one _
  linarith

end Papers.arxiv_2607_19418

end
