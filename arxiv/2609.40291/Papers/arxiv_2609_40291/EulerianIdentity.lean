module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Brandhuber, Graham R. Brown,
   Sebastien MacDonald, Paolo Pichini, Gabriele Travaglini, Pablo Vives Matasan, "The classical
   limit of the Magnus expansion", arXiv:2609.40291 (v1), https://arxiv.org/abs/2609.40291.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Derangements.EulerianSeries
public import PaperLib.Combinatorics.Derangements.Excedance
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Real.Basic
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Papers.arxiv_2609_40291.EulerianProjector

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial

/-!
# Eulerian Number Alternating Binomial-Reciprocal Identity (Appendix F)

This module formalizes Appendix `app:EulerianId` of `arXiv:2609.40291v1`, proving the Eulerian
number identity
$$
  \sum_{k=0}^{n-1} (-1)^k \frac{A(n, k)}{n \binom{n - 1}{k}} = 0 \qquad (n \ge 2),
$$
together with the intermediate Beta integral, Feynman parameter integral, homogenized Eulerian
polynomials `eulerianBetaPoly`, derivative recurrence, formal power series and analytic generating
identities, and the permutation-sum form over `Equiv.Perm (Fin n)`.

## Main declarations

- `Papers.«arxiv-2609.40291».beta_integral_unit_factorial`,
  `Papers.«arxiv-2609.40291».beta_integral_unit`: unit-interval Beta integral for monomials
  $u^k (1 - u)^{n - k}$ over $[0, 1]$.
- `Papers.«arxiv-2609.40291».feynman_param_integral_sq`: two-parameter Feynman integral
  $\int_0^1 (A u + (1 - u) B)^{-2}\, du = (A B)^{-1}$ for $A, B > 0$.
- `Papers.«arxiv-2609.40291».eulerianBetaPoly`: homogenized alternating Eulerian polynomial
  $P_n(u) = \sum_{k=0}^{n-1} (-1)^k A(n, k) u^k (1 - u)^{n - 1 - k}$.
- `Papers.«arxiv-2609.40291».derivative_mul_eulerianBetaPoly`: polynomial differential recurrence
  $\frac{d}{du}\bigl(u (1 - u) P_n(u)\bigr) = P_{n + 1}(u)$ for $n \ge 1$.
- `Papers.«arxiv-2609.40291».eulerianBetaSeries_mul_denom_sq`: formal power series generating
  identity in `(R[X])⟦T⟧` matching $(u + (1 - u) e^{-T})^2 \sum_{n=0}^\infty \frac{T^n}{n!}
  P_{n+1}(u) = e^{-T}$.
- `Papers.«arxiv-2609.40291».tsum_eulerianBetaPoly_eq_feynman_kernel`,
  `Papers.«arxiv-2609.40291».integral_eulerianBetaPoly_eq_zero`: analytic generating identity on
  $|t| < 1$ and $u \in [0, 1]$, and exact integral vanishing for $n \ge 2$.
- `Papers.«arxiv-2609.40291».sum_signed_eulerianNumber_div_choose_eq_zero`,
  `Papers.«arxiv-2609.40291».sum_signed_eulerianNumber_div_choose_eq_one_sub`,
  `Papers.«arxiv-2609.40291».sum_perm_eulerianWeight_raw`: main Appendix F identities over any
  characteristic-zero field `R`.

## Source correspondence

- `arXiv:2609.40291v1`, Appendix `app:EulerianId` (`eq:GoalEulerianSum`, `eq:FeynmanParam`,
  lines 4578–4610).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_40291

open scoped BigOperators ENNReal NNReal Topology

/-! ### Beta function integral on `[0, 1]` -/

private lemma beta_integral_aux (k m : ℕ) :
    ∫ u in (0 : ℝ)..1, u ^ k * (1 - u) ^ m =
      (k.factorial : ℝ) * (m.factorial : ℝ) / ((k + m + 1).factorial : ℝ) := by
  induction k generalizing m with
  | zero =>
    let F : ℝ → ℝ := fun u ↦ -((1 - u) ^ (m + 1)) / ((m + 1 : ℕ) : ℝ)
    have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt F (u ^ 0 * (1 - u) ^ m) u := by
      intro u _
      have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1 : ℝ) u := by
        convert (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id' u) using 1
        norm_num
      have h2 : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ (m + 1))
          (((m + 1 : ℕ) : ℝ) * (1 - u) ^ m * (-1)) u := by
        simpa using h1.fun_pow (m + 1)
      have h3 : HasDerivAt F (-(((m + 1 : ℕ) : ℝ) * (1 - u) ^ m * (-1)) /
          ((m + 1 : ℕ) : ℝ)) u := (h2.fun_neg).div_const _
      have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      convert h3 using 1
      field_simp [hm1]
    have hint : IntervalIntegrable (fun u : ℝ ↦ u ^ 0 * (1 - u) ^ m) MeasureTheory.volume 0 1 :=
      (Continuous.continuousOn (by fun_prop)).intervalIntegrable
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp only [F, sub_self, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true,
      zero_pow, neg_zero, zero_div, sub_zero, one_pow, zero_add, Nat.factorial_zero, Nat.cast_one,
      one_mul]
    rw [Nat.factorial_succ, Nat.cast_mul]
    have hm_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    field_simp [hm_ne, hm1_ne]
    ring
  | succ k ih =>
    let F : ℝ → ℝ := fun u ↦ u ^ (k + 1) * (1 - u) ^ (m + 1)
    have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt F (((k + 1 : ℕ) : ℝ) * (u ^ k * (1 - u) ^ (m + 1)) -
          ((m + 1 : ℕ) : ℝ) * (u ^ (k + 1) * (1 - u) ^ m)) u := by
      intro u _
      have hu : HasDerivAt (fun x : ℝ ↦ x ^ (k + 1))
          (((k + 1 : ℕ) : ℝ) * u ^ k) u := by
        simpa using (hasDerivAt_pow (k + 1) u)
      have hv1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1 : ℝ) u := by
        convert (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id' u) using 1
        norm_num
      have hv : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ (m + 1))
          (((m + 1 : ℕ) : ℝ) * (1 - u) ^ m * (-1)) u := by
        simpa using hv1.fun_pow (m + 1)
      convert hu.fun_mul hv using 1
      ring
    have hint1 : IntervalIntegrable
        (fun u : ℝ ↦ ((k + 1 : ℕ) : ℝ) * (u ^ k * (1 - u) ^ (m + 1)))
        MeasureTheory.volume 0 1 :=
      (Continuous.continuousOn (by fun_prop)).intervalIntegrable
    have hint2 : IntervalIntegrable
        (fun u : ℝ ↦ ((m + 1 : ℕ) : ℝ) * (u ^ (k + 1) * (1 - u) ^ m))
        MeasureTheory.volume 0 1 :=
      (Continuous.continuousOn (by fun_prop)).intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint1.sub hint2)
    have hF0 : F 0 = 0 := by simp [F]
    have hF1 : F 1 = 0 := by simp [F]
    rw [hF0, hF1, sub_zero, intervalIntegral.integral_sub hint1 hint2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hftc
    have heq : ((m + 1 : ℕ) : ℝ) * ∫ u in (0 : ℝ)..1, u ^ (k + 1) * (1 - u) ^ m =
        ((k + 1 : ℕ) : ℝ) * ∫ u in (0 : ℝ)..1, u ^ k * (1 - u) ^ (m + 1) := by
      linarith
    rw [ih (m + 1)] at heq
    have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have hk_eq : ∫ u in (0 : ℝ)..1, u ^ (k + 1) * (1 - u) ^ m =
        (((k + 1 : ℕ) : ℝ) * ((k.factorial : ℝ) * ((m + 1).factorial : ℝ) /
          ((k + (m + 1) + 1).factorial : ℝ))) / ((m + 1 : ℕ) : ℝ) :=
      (eq_div_iff hm1_ne).mpr (by rw [mul_comm]; exact heq)
    rw [hk_eq]
    have hfac_k : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    have hfac_m : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    have hidx : k + (m + 1) + 1 = k + 1 + m + 1 := by omega
    rw [hidx, hfac_k, hfac_m]
    have hden_ne : (((k + 1 + m + 1).factorial : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hm1_ne, hden_ne]

/-- Beta function integral in factorial form on `[0, 1]`: for $k \le n$,
$$
  \int_0^1 u^k (1 - u)^{n - k}\, du = \frac{k! (n - k)!}{(n + 1)!}.
$$ -/
theorem beta_integral_unit_factorial (n k : ℕ) (hk : k ≤ n) :
    ∫ u in (0 : ℝ)..1, u ^ k * (1 - u) ^ (n - k) =
      (k.factorial : ℝ) * ((n - k).factorial : ℝ) / ((n + 1).factorial : ℝ) := by
  have h := beta_integral_aux k (n - k)
  rwa [Nat.add_sub_cancel' hk] at h

/-- Beta function integral in binomial-coefficient form on `[0, 1]`: for $k \le n$,
$$
  \int_0^1 u^k (1 - u)^{n - k}\, du = \frac{1}{(n + 1)\binom{n}{k}}.
$$ -/
theorem beta_integral_unit (n k : ℕ) (hk : k ≤ n) :
    ∫ u in (0 : ℝ)..1, u ^ k * (1 - u) ^ (n - k) =
      1 / (((n + 1 : ℕ) : ℝ) * (n.choose k : ℝ)) := by
  rw [beta_integral_unit_factorial n k hk]
  have hchoose := Nat.choose_mul_factorial_mul_factorial hk
  have hcast : ((n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ)) =
      (n.factorial : ℝ) := by
    exact_mod_cast hchoose
  have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hch : (n.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'
  have hfac : ((n + 1).factorial : ℝ) = ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [hfac, ← hcast]
  field_simp [hn1, hch, hfac_ne]

/-! ### Feynman parameter integral -/

/-- Two-parameter Feynman integral (`eq:FeynmanParam`): for all $A, B > 0$,
$$
  \int_0^1 \frac{du}{(A u + (1 - u) B)^2} = \frac{1}{A B}.
$$ -/
theorem feynman_param_integral_sq {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    ∫ u in (0 : ℝ)..1, 1 / (A * u + (1 - u) * B) ^ 2 = 1 / (A * B) := by
  have hpos : ∀ u ∈ Set.uIcc (0 : ℝ) 1, 0 < A * u + (1 - u) * B := by
    intro u hu
    rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hu
    rcases hu with ⟨hu0, hu1⟩
    by_cases h0 : u = 0
    · subst h0; simpa using hB
    · have hu0' : 0 < u := lt_of_le_of_ne hu0 (Ne.symm h0)
      have h1u : 0 ≤ 1 - u := sub_nonneg.mpr hu1
      exact add_pos_of_pos_of_nonneg (mul_pos hA hu0') (mul_nonneg h1u hB.le)
  let F : ℝ → ℝ := fun u ↦ u / (B * (A * u + (1 - u) * B))
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F (1 / (A * u + (1 - u) * B) ^ 2) u := by
    intro u hu
    have hden_pos : 0 < B * (A * u + (1 - u) * B) := mul_pos hB (hpos u hu)
    have hlin : HasDerivAt (fun x : ℝ ↦ B * (A * x + (1 - x) * B)) (B * (A - B)) u := by
      have ha : HasDerivAt (fun x : ℝ ↦ A * x) A u := by
        simpa using (hasDerivAt_id u).const_mul A
      have hb : HasDerivAt (fun x : ℝ ↦ (1 - x) * B) (-B) u := by
        have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1 : ℝ) u := by
          convert (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id' u) using 1
          norm_num
        simpa using h1.mul_const B
      convert (ha.fun_add hb).const_mul B using 1
    have hq := (hasDerivAt_id u).fun_div hlin hden_pos.ne'
    convert hq using 1
    · ext y; dsimp [F]
    · have hne : A * u + (1 - u) * B ≠ 0 := (hpos u hu).ne'
      dsimp only [id_eq]
      field_simp [hB.ne', hne]
      ring
  have hcont : ContinuousOn (fun u : ℝ ↦ 1 / (A * u + (1 - u) * B) ^ 2) (Set.uIcc 0 1) := by
    refine ContinuousOn.div continuousOn_const ?_ ?_
    · exact Continuous.continuousOn (by fun_prop)
    · intro u hu
      exact pow_ne_zero 2 (hpos u hu).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  simp only [F, zero_div, sub_zero, mul_one, sub_self, zero_mul, add_zero]
  rw [mul_comm B A]

/-! ### Homogenized Eulerian polynomials and derivative recurrence -/

section HomogenizedPoly

open Polynomial

variable (R : Type*) [CommRing R]

/-- Homogenized alternating Eulerian polynomial
$$
  P_n(u) = \sum_{k = 0}^{n - 1} (-1)^k A(n, k)\, u^k (1 - u)^{n - 1 - k} \in R[X].
$$ -/
noncomputable def eulerianBetaPoly (n : ℕ) : R[X] :=
  ∑ k ∈ Finset.range n,
    C ((-1 : R) ^ k * (n.eulerianNumber k : R)) * X ^ k * (1 - X) ^ (n - 1 - k)

/-- Definitional expansion of `eulerianBetaPoly`. -/
lemma eulerianBetaPoly_def (n : ℕ) :
    eulerianBetaPoly R n =
      ∑ k ∈ Finset.range n,
        C ((-1 : R) ^ k * (n.eulerianNumber k : R)) * X ^ k * (1 - X) ^ (n - 1 - k) := by
  rfl

@[simp]
theorem eulerianBetaPoly_zero : eulerianBetaPoly R 0 = 0 := by
  simp [eulerianBetaPoly_def]

@[simp]
theorem eulerianBetaPoly_one : eulerianBetaPoly R 1 = 1 := by
  simp [eulerianBetaPoly_def]

@[simp]
theorem eulerianBetaPoly_two : eulerianBetaPoly R 2 = 1 - 2 * X := by
  simp only [eulerianBetaPoly_def, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add]
  have h0 : Nat.eulerianNumber 2 0 = 1 := Nat.eulerianNumber_zero_right 2
  have h1 : Nat.eulerianNumber 2 1 = 1 := Nat.eulerianNumber_pred (by omega)
  simp only [h0, h1, pow_zero, pow_one, one_mul, mul_one, Nat.cast_one, map_neg, map_one]
  ring

/-- Base-change functoriality for `eulerianBetaPoly`. -/
theorem map_eulerianBetaPoly {S : Type*} [CommRing S] (f : R →+* S) (n : ℕ) :
    (eulerianBetaPoly R n).map f = eulerianBetaPoly S n := by
  simp [eulerianBetaPoly_def, Polynomial.map_sum]

/-- Evaluation of `eulerianBetaPoly R n` at a scalar `u : R`. -/
theorem eval_eulerianBetaPoly (n : ℕ) (u : R) :
    (eulerianBetaPoly R n).eval u =
      ∑ k ∈ Finset.range n,
        (-1 : R) ^ k * (n.eulerianNumber k : R) * u ^ k * (1 - u) ^ (n - 1 - k) := by
  simp [eulerianBetaPoly_def, Polynomial.eval_finsetSum]

/-- Relation between `eulerianBetaPoly` and `Polynomial.hirzebruchEulerianPoly` at
$t = -u / (1 - u)$ over a field when $1 - u \ne 0$ (matching the Appendix F substitution). -/
theorem eval_eulerianBetaPoly_eq_hirzebruch {K : Type*} [Field K] {n : ℕ} (_hn : 1 ≤ n)
    {u : K} (hu : 1 - u ≠ 0) :
    (1 - u) ^ (n - 1) * (hirzebruchEulerianPoly K n).eval (-u / (1 - u)) =
      (eulerianBetaPoly K n).eval u := by
  rw [hirzebruchEulerianPoly_def, eval_finsetSum, eval_eulerianBetaPoly, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n - 1 := Nat.le_pred_of_lt (Finset.mem_range.mp hk)
  simp only [eval_mul, eval_C, eval_pow, eval_X]
  rw [div_pow, neg_eq_neg_one_mul, mul_pow]
  have hpow : (1 - u) ^ (n - 1) = (1 - u) ^ (n - 1 - k) * (1 - u) ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hkn]
  rw [hpow]
  have hpk : (1 - u) ^ k ≠ 0 := pow_ne_zero k hu
  field_simp [hpk]

private lemma derivative_X_pow_mul_one_sub_X_pow (a b : ℕ) :
    derivative (X ^ (a + 1) * (1 - X) ^ (b + 1) : R[X]) =
      C ((a + 1 : ℕ) : R) * X ^ a * (1 - X) ^ (b + 1) -
        C ((b + 1 : ℕ) : R) * X ^ (a + 1) * (1 - X) ^ b := by
  rw [derivative_mul, derivative_X_pow, derivative_pow, derivative_sub, derivative_one,
    derivative_X, zero_sub]
  simp only [Nat.add_sub_cancel, C_eq_natCast]
  ring

/-- Polynomial differential recurrence: for every $n \ge 1$,
$$
  \frac{d}{du}\bigl(u (1 - u) P_n(u)\bigr) = P_{n + 1}(u) \qquad \text{in } R[X].
$$ -/
theorem derivative_mul_eulerianBetaPoly {n : ℕ} (hn : 1 ≤ n) :
    derivative (X * (1 - X) * eulerianBetaPoly R n) =
      eulerianBetaPoly R (n + 1) := by
  have hmul : (X * (1 - X) * eulerianBetaPoly R n : R[X]) =
      ∑ k ∈ Finset.range n,
        C ((-1 : R) ^ k * (n.eulerianNumber k : R)) *
          (X ^ (k + 1) * (1 - X) ^ (n - 1 - k + 1)) := by
    rw [eulerianBetaPoly_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hmul, map_sum]
  have hderiv_sum :
      ∑ k ∈ Finset.range n,
        derivative (C ((-1 : R) ^ k * (n.eulerianNumber k : R)) *
          (X ^ (k + 1) * (1 - X) ^ (n - 1 - k + 1))) =
      ∑ k ∈ Finset.range n,
        C ((-1 : R) ^ k * (n.eulerianNumber k : R) * ((k + 1 : ℕ) : R)) *
          X ^ k * (1 - X) ^ (n - k) +
      ∑ k ∈ Finset.range n,
        C ((-1 : R) ^ (k + 1) * (n.eulerianNumber k : R) * ((n - k : ℕ) : R)) *
          X ^ (k + 1) * (1 - X) ^ (n - 1 - k) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k < n := Finset.mem_range.mp hk
    have hsub : n - 1 - k + 1 = n - k := by omega
    rw [derivative_C_mul, derivative_X_pow_mul_one_sub_X_pow, hsub]
    simp only [map_mul, map_pow, map_neg, map_one, map_natCast]
    ring
  rw [hderiv_sum]
  let f : ℕ → R[X] := fun k ↦
    C ((-1 : R) ^ k * (n.eulerianNumber k : R) * ((k + 1 : ℕ) : R)) *
      X ^ k * (1 - X) ^ (n - k)
  let g : ℕ → R[X] := fun k ↦
    C ((-1 : R) ^ (k + 1) * (n.eulerianNumber k : R) * ((n - k : ℕ) : R)) *
      X ^ (k + 1) * (1 - X) ^ (n - 1 - k)
  change (∑ k ∈ Finset.range n, f k) + (∑ k ∈ Finset.range n, g k) = eulerianBetaPoly R (n + 1)
  have h1 : ∑ k ∈ Finset.range n, f k =
      f 0 + ∑ j ∈ Finset.range (n - 1), f (j + 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, Finset.sum_range_succ']
    rw [add_comm]
  have h2 : ∑ k ∈ Finset.range n, g k =
      (∑ j ∈ Finset.range (n - 1), g j) + g (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, Finset.sum_range_succ]
  rw [h1, h2]
  have hf0 : f 0 =
      C ((-1 : R) ^ 0 * ((n + 1).eulerianNumber 0 : R)) *
        X ^ 0 * (1 - X) ^ (n + 1 - 1 - 0) := by
    simp [f, Nat.eulerianNumber_zero_right]
  have hgn : g (n - 1) =
      C ((-1 : R) ^ n * ((n + 1).eulerianNumber n : R)) *
        X ^ n * (1 - X) ^ (n + 1 - 1 - n) := by
    have hsub1 : n - (n - 1) = 1 := by omega
    have hsub2 : n - 1 + 1 = n := by omega
    have heul1 : n.eulerianNumber (n - 1) = 1 := Nat.eulerianNumber_pred hn
    have heul2 : (n + 1).eulerianNumber n = 1 := Nat.eulerianNumber_pred (by omega)
    simp [g, hsub1, hsub2, heul1, heul2]
  have hmid :
      (∑ j ∈ Finset.range (n - 1), f (j + 1)) + ∑ j ∈ Finset.range (n - 1), g j =
      ∑ j ∈ Finset.range (n - 1),
        C ((-1 : R) ^ (j + 1) * ((n + 1).eulerianNumber (j + 1) : R)) *
          X ^ (j + 1) * (1 - X) ^ (n + 1 - 1 - (j + 1)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : j < n - 1 := Finset.mem_range.mp hj
    have hsub : n - (j + 1) = n + 1 - 1 - (j + 1) := by omega
    have hsub2 : n - 1 - j = n + 1 - 1 - (j + 1) := by omega
    have hrec : ((n + 1).eulerianNumber (j + 1) : R) =
        ((j + 2 : ℕ) : R) * (n.eulerianNumber (j + 1) : R) +
          ((n - j : ℕ) : R) * (n.eulerianNumber j : R) := by
      have hnat := Nat.eulerianNumber_succ_succ n j
      have hc := congr_arg (Nat.cast : ℕ → R) hnat
      simpa using hc
    simp only [f, g, hsub, hsub2]
    have hidx : j + 1 + 1 = j + 2 := by omega
    have hcomb :
        C ((-1 : R) ^ (j + 1) * (n.eulerianNumber (j + 1) : R) * ((j + 1 + 1 : ℕ) : R)) *
            X ^ (j + 1) * (1 - X) ^ (n + 1 - 1 - (j + 1)) +
          C ((-1 : R) ^ (j + 1) * (n.eulerianNumber j : R) * ((n - j : ℕ) : R)) *
            X ^ (j + 1) * (1 - X) ^ (n + 1 - 1 - (j + 1)) =
        C ((-1 : R) ^ (j + 1) * (n.eulerianNumber (j + 1) : R) * ((j + 2 : ℕ) : R) +
            (-1 : R) ^ (j + 1) * (n.eulerianNumber j : R) * ((n - j : ℕ) : R)) *
          X ^ (j + 1) * (1 - X) ^ (n + 1 - 1 - (j + 1)) := by
      rw [hidx]
      calc C ((-1 : R) ^ (j + 1) * (n.eulerianNumber (j + 1) : R) * ((j + 2 : ℕ) : R)) *
              X ^ (j + 1) * (1 - X) ^ (n + 1 - 1 - (j + 1)) +
            C ((-1 : R) ^ (j + 1) * (n.eulerianNumber j : R) * ((n - j : ℕ) : R)) *
              X ^ (j + 1) * (1 - X) ^ (n + 1 - 1 - (j + 1))
          = (C ((-1 : R) ^ (j + 1) * (n.eulerianNumber (j + 1) : R) * ((j + 2 : ℕ) : R)) +
              C ((-1 : R) ^ (j + 1) * (n.eulerianNumber j : R) * ((n - j : ℕ) : R))) *
              X ^ (j + 1) * (1 - X) ^ (n + 1 - 1 - (j + 1)) := by ring
        _ = C ((-1 : R) ^ (j + 1) * (n.eulerianNumber (j + 1) : R) * ((j + 2 : ℕ) : R) +
              (-1 : R) ^ (j + 1) * (n.eulerianNumber j : R) * ((n - j : ℕ) : R)) *
            X ^ (j + 1) * (1 - X) ^ (n + 1 - 1 - (j + 1)) := by rw [← C_add]
    rw [hcomb, hrec]
    congr 2; congr 1
    ring
  rw [show f 0 + (∑ j ∈ Finset.range (n - 1), f (j + 1)) +
      ((∑ j ∈ Finset.range (n - 1), g j) + g (n - 1)) =
      f 0 + ((∑ j ∈ Finset.range (n - 1), f (j + 1)) +
        ∑ j ∈ Finset.range (n - 1), g j) + g (n - 1) by ring]
  rw [hf0, hmid, hgn, eulerianBetaPoly_def]
  conv_rhs =>
    rw [Finset.sum_range_succ, show n = (n - 1) + 1 by omega, Finset.sum_range_succ']
  rw [show (n - 1) + 1 = n by omega]
  ring

end HomogenizedPoly

/-! ### Formal power series generating identity (`lines 4587–4592`) -/

section FormalGeneratingSeries

open scoped Polynomial PowerSeries

variable (R : Type*) [Field R] [CharZero R]

/-- Formal exponential series $e^{-T} \in (R[X])\llbracket T \rrbracket$. -/
noncomputable def polyExpNegT : (R[X])⟦X⟧ :=
  PowerSeries.mk fun n ↦ Polynomial.C (Rat.castHom R ((-1 : ℚ) ^ n / (n.factorial : ℚ)))

/-- Formal denominator $u + (1 - u) e^{-T} \in (R[X])\llbracket T \rrbracket$. -/
noncomputable def polyFeynmanDenom : (R[X])⟦X⟧ :=
  PowerSeries.C Polynomial.X + PowerSeries.C (1 - Polynomial.X) * polyExpNegT R

/-- Generating series
$\sum_{n=0}^\infty \frac{T^n}{n!} P_{n+1}(u) \in (R[X])\llbracket T \rrbracket$. -/
noncomputable def eulerianBetaSeries : (R[X])⟦X⟧ :=
  PowerSeries.mk fun n ↦
    Polynomial.C (Rat.castHom R ((n.factorial : ℚ)⁻¹)) * eulerianBetaPoly R (n + 1)

private lemma coeff_polyExpNegT (n : ℕ) :
    PowerSeries.coeff n (polyExpNegT R) = Polynomial.C ((-1 : R) ^ n / (n.factorial : R)) := by
  simp only [polyExpNegT, PowerSeries.coeff_mk, map_div₀, map_pow, map_neg, map_one, map_natCast]

private lemma constantCoeff_polyExpNegT :
    PowerSeries.constantCoeff (polyExpNegT R) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_polyExpNegT]
  simp

private lemma constantCoeff_polyFeynmanDenom :
    PowerSeries.constantCoeff (polyFeynmanDenom R) = 1 := by
  simp [polyFeynmanDenom, constantCoeff_polyExpNegT]

private lemma derivative_polyExpNegT :
    PowerSeries.derivative (polyExpNegT R) = -polyExpNegT R := by
  ext n
  rw [PowerSeries.coeff_derivative, map_neg, coeff_polyExpNegT, coeff_polyExpNegT]
  have hmulC : Polynomial.C ((-1 : R) ^ (n + 1) / ((n + 1).factorial : R)) *
      ((n : R[X]) + 1) =
      Polynomial.C (((-1 : R) ^ (n + 1) / ((n + 1).factorial : R)) * ((n + 1 : ℕ) : R)) := by
    rw [show (n : R[X]) + 1 = Polynomial.C ((n + 1 : ℕ) : R) by simp, ← Polynomial.C_mul]
  rw [hmulC, ← Polynomial.C_neg]
  congr 1
  have h1 : ((n + 1 : ℕ) : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have h2 : (n.factorial : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
  field_simp [h1, h2]

private noncomputable def coeffDerivU (F : (R[X])⟦X⟧) : (R[X])⟦X⟧ :=
  PowerSeries.mk fun n ↦ Polynomial.derivative (PowerSeries.coeff n F)

omit [CharZero R] in
private lemma coeff_coeffDerivU (F : (R[X])⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (coeffDerivU R F) = Polynomial.derivative (PowerSeries.coeff n F) :=
  PowerSeries.coeff_mk n _

omit [CharZero R] in
private lemma coeffDerivU_add (F G : (R[X])⟦X⟧) :
    coeffDerivU R (F + G) = coeffDerivU R F + coeffDerivU R G := by
  ext n
  simp [coeff_coeffDerivU]

omit [CharZero R] in
private lemma coeffDerivU_mul (F G : (R[X])⟦X⟧) :
    coeffDerivU R (F * G) = coeffDerivU R F * G + F * coeffDerivU R G := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [coeff_coeffDerivU, PowerSeries.coeff_mul, map_sum, map_add,
    PowerSeries.coeff_mul, PowerSeries.coeff_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  rw [Polynomial.derivative_mul, coeff_coeffDerivU, coeff_coeffDerivU]

omit [CharZero R] in
private lemma coeffDerivU_C (p : R[X]) :
    coeffDerivU R (PowerSeries.C p) = PowerSeries.C (Polynomial.derivative p) := by
  ext n
  cases n with
  | zero => simp [coeff_coeffDerivU]
  | succ n => simp [coeff_coeffDerivU]

private lemma coeffDerivU_polyExpNegT :
    coeffDerivU R (polyExpNegT R) = 0 := by
  ext n
  simp [coeff_coeffDerivU, coeff_polyExpNegT]

omit [CharZero R] in
private lemma psDeriv_mul_gen {S : Type*} [CommRing S] (F G : S⟦X⟧) :
    PowerSeries.derivative (F * G) =
      F * PowerSeries.derivative G + G * PowerSeries.derivative F := by
  have h := (PowerSeries.derivative (R := S)).leibniz F G
  rwa [smul_eq_mul, smul_eq_mul] at h

omit [CharZero R] in
private lemma psDeriv_one : PowerSeries.derivative (1 : (R[X])⟦X⟧) = 0 := by
  refine PowerSeries.ext fun n ↦ ?_
  simp

private lemma coeffDerivU_polyFeynmanDenom :
    coeffDerivU R (polyFeynmanDenom R) = 1 - polyExpNegT R := by
  rw [polyFeynmanDenom, coeffDerivU_add, coeffDerivU_mul, coeffDerivU_C, coeffDerivU_C,
    coeffDerivU_polyExpNegT, mul_zero, add_zero]
  simp only [Polynomial.derivative_X, Polynomial.derivative_sub, Polynomial.derivative_one,
    zero_sub, map_one, map_neg]
  ring

private lemma derivative_polyFeynmanDenom :
    PowerSeries.derivative (polyFeynmanDenom R) =
      -PowerSeries.C (1 - Polynomial.X) * polyExpNegT R := by
  rw [polyFeynmanDenom, map_add, PowerSeries.derivative_C, zero_add, psDeriv_mul_gen,
    PowerSeries.derivative_C, mul_zero, add_zero, derivative_polyExpNegT]
  ring

private lemma derivative_eulerianBetaSeries :
    PowerSeries.derivative (eulerianBetaSeries R) =
      coeffDerivU R (PowerSeries.C (Polynomial.X * (1 - Polynomial.X)) *
        eulerianBetaSeries R) := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [PowerSeries.coeff_derivative, coeff_coeffDerivU]
  simp only [eulerianBetaSeries, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk,
    map_inv₀, map_natCast]
  rw [show Polynomial.X * (1 - Polynomial.X) *
      (Polynomial.C ((n.factorial : R)⁻¹) * eulerianBetaPoly R (n + 1)) =
      Polynomial.C ((n.factorial : R)⁻¹) *
        (Polynomial.X * (1 - Polynomial.X) * eulerianBetaPoly R (n + 1)) by ring]
  rw [Polynomial.derivative_C_mul, derivative_mul_eulerianBetaPoly R (Nat.succ_pos n),
    show (n : R[X]) + 1 = Polynomial.C ((n + 1 : ℕ) : R) by simp,
    mul_right_comm, ← Polynomial.C_mul]
  congr 2
  have h1 : ((n + 1 : ℕ) : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have h2 : (n.factorial : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [Nat.factorial_succ, Nat.cast_mul, mul_inv]
  field_simp [h1, h2]

/-- Formal Feynman kernel $e^{-T} / (u + (1 - u) e^{-T})^2 \in (R[X])\llbracket T \rrbracket$. -/
noncomputable def polyFeynmanKernel : (R[X])⟦X⟧ :=
  polyExpNegT R * (PowerSeries.invOfUnit (polyFeynmanDenom R) 1) ^ 2

private lemma polyFeynmanKernel_def :
    polyFeynmanKernel R = polyExpNegT R * (PowerSeries.invOfUnit (polyFeynmanDenom R) 1) ^ 2 := by
  rfl

private lemma derivative_polyFeynmanKernel :
    PowerSeries.derivative (polyFeynmanKernel R) =
      coeffDerivU R (PowerSeries.C (Polynomial.X * (1 - Polynomial.X)) *
        polyFeynmanKernel R) := by
  let D := polyFeynmanDenom R
  let U := PowerSeries.invOfUnit D 1
  have hDU : D * U = 1 :=
    PowerSeries.mul_invOfUnit D 1 (by simp [D, constantCoeff_polyFeynmanDenom])
  have hdT_U : PowerSeries.derivative U =
      PowerSeries.C (1 - Polynomial.X) * polyExpNegT R * U ^ 2 := by
    have h0 := congr_arg PowerSeries.derivative hDU
    rw [psDeriv_mul_gen, psDeriv_one, derivative_polyFeynmanDenom] at h0
    have h1 : D * PowerSeries.derivative U =
        PowerSeries.C (1 - Polynomial.X) * polyExpNegT R * U := by
      linear_combination h0
    calc PowerSeries.derivative U
        = U * (D * PowerSeries.derivative U) := by
          rw [← mul_assoc, mul_comm U D, hDU, one_mul]
      _ = U * (PowerSeries.C (1 - Polynomial.X) * polyExpNegT R * U) := by rw [h1]
      _ = PowerSeries.C (1 - Polynomial.X) * polyExpNegT R * U ^ 2 := by ring
  have hdU_U : coeffDerivU R U = -(1 - polyExpNegT R) * U ^ 2 := by
    have h0 := congr_arg (coeffDerivU R) hDU
    rw [coeffDerivU_mul, coeffDerivU_polyFeynmanDenom] at h0
    have h1 : coeffDerivU R (1 : (R[X])⟦X⟧) = 0 := by
      ext n; cases n <;> simp [coeff_coeffDerivU]
    rw [h1] at h0
    have h2 : D * coeffDerivU R U = -(1 - polyExpNegT R) * U := by
      linear_combination h0
    calc coeffDerivU R U
        = U * (D * coeffDerivU R U) := by
          rw [← mul_assoc, mul_comm U D, hDU, one_mul]
      _ = U * (-(1 - polyExpNegT R) * U) := by rw [h2]
      _ = -(1 - polyExpNegT R) * U ^ 2 := by ring
  have hD_sub : D = PowerSeries.C Polynomial.X + PowerSeries.C (1 - Polynomial.X) *
      polyExpNegT R := rfl
  have hdT_K : PowerSeries.derivative (polyFeynmanKernel R) =
      polyExpNegT R * U ^ 3 * (PowerSeries.C (1 - Polynomial.X) * polyExpNegT R -
        PowerSeries.C Polynomial.X) := by
    change PowerSeries.derivative (polyExpNegT R * U ^ 2) = _
    rw [psDeriv_mul_gen, derivative_polyExpNegT, sq, psDeriv_mul_gen, hdT_U]
    calc polyExpNegT R *
            (U * (PowerSeries.C (1 - Polynomial.X) * polyExpNegT R * U ^ 2) +
              U * (PowerSeries.C (1 - Polynomial.X) * polyExpNegT R * U ^ 2)) +
          U * U * -polyExpNegT R
        = polyExpNegT R * U ^ 2 *
            (2 * (PowerSeries.C (1 - Polynomial.X) * polyExpNegT R) * U - 1) := by ring
      _ = polyExpNegT R * U ^ 2 *
            (2 * (PowerSeries.C (1 - Polynomial.X) * polyExpNegT R) * U - D * U) := by
          rw [hDU]
      _ = polyExpNegT R * U ^ 3 *
            (2 * (PowerSeries.C (1 - Polynomial.X) * polyExpNegT R) - D) := by ring
      _ = polyExpNegT R * U ^ 3 * (PowerSeries.C (1 - Polynomial.X) * polyExpNegT R -
            PowerSeries.C Polynomial.X) := by
          rw [hD_sub]; ring
  have hdU_K : coeffDerivU R (PowerSeries.C (Polynomial.X * (1 - Polynomial.X)) *
      polyFeynmanKernel R) =
      polyExpNegT R * U ^ 3 * (PowerSeries.C (1 - Polynomial.X) * polyExpNegT R -
        PowerSeries.C Polynomial.X) := by
    change coeffDerivU R (PowerSeries.C (Polynomial.X * (1 - Polynomial.X)) *
      (polyExpNegT R * U ^ 2)) = _
    rw [coeffDerivU_mul, coeffDerivU_C, coeffDerivU_mul, coeffDerivU_polyExpNegT, zero_mul,
      zero_add]
    have hd_sq : coeffDerivU R (U ^ 2) = 2 * U * coeffDerivU R U := by
      rw [sq, coeffDerivU_mul]
      ring
    rw [hd_sq, hdU_U]
    have hd_poly : Polynomial.derivative (Polynomial.X * (1 - Polynomial.X) : R[X]) =
        1 - 2 * Polynomial.X := by
      rw [Polynomial.derivative_mul, Polynomial.derivative_X, Polynomial.derivative_sub,
        Polynomial.derivative_one, Polynomial.derivative_X]
      ring
    rw [hd_poly]
    calc PowerSeries.C (1 - 2 * Polynomial.X) * (polyExpNegT R * U ^ 2) +
          PowerSeries.C (Polynomial.X * (1 - Polynomial.X)) *
            (polyExpNegT R * (2 * U * (-(1 - polyExpNegT R) * U ^ 2)))
        = polyExpNegT R * U ^ 2 *
            (PowerSeries.C (1 - 2 * Polynomial.X) * 1 -
              2 * PowerSeries.C (Polynomial.X * (1 - Polynomial.X)) *
                (1 - polyExpNegT R) * U) := by ring
      _ = polyExpNegT R * U ^ 2 *
            (PowerSeries.C (1 - 2 * Polynomial.X) * (D * U) -
              2 * PowerSeries.C (Polynomial.X * (1 - Polynomial.X)) *
                (1 - polyExpNegT R) * U) := by rw [hDU]
      _ = polyExpNegT R * U ^ 3 *
            (PowerSeries.C (1 - 2 * Polynomial.X) * D -
              2 * PowerSeries.C (Polynomial.X * (1 - Polynomial.X)) *
                (1 - polyExpNegT R)) := by ring
      _ = polyExpNegT R * U ^ 3 * (PowerSeries.C (1 - Polynomial.X) * polyExpNegT R -
            PowerSeries.C Polynomial.X) := by
          rw [hD_sub]
          simp only [map_sub, map_mul, map_one, map_ofNat]
          ring
  exact hdT_K.trans hdU_K.symm

/-- Formal power series generating identity matching line 4591 of `arXiv:2609.40291v1`:
in `(R[X])⟦T⟧`,
$$
  \sum_{n=0}^\infty \frac{T^n}{n!} P_{n+1}(u) = \frac{e^{-T}}{(u + (1 - u) e^{-T})^2}.
$$ -/
theorem eulerianBetaSeries_eq_kernel :
    eulerianBetaSeries R = polyFeynmanKernel R := by
  refine PowerSeries.ext fun n ↦ ?_
  induction n with
  | zero =>
    have hP0 : PowerSeries.coeff 0 (eulerianBetaSeries R) = 1 := by
      simp [eulerianBetaSeries]
    have hK0 : PowerSeries.coeff 0 (polyFeynmanKernel R) = 1 := by
      rw [polyFeynmanKernel_def, PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_pow,
        constantCoeff_polyExpNegT, one_mul]
      have hDU : polyFeynmanDenom R * PowerSeries.invOfUnit (polyFeynmanDenom R) 1 = 1 :=
        PowerSeries.mul_invOfUnit _ 1 (by simp [constantCoeff_polyFeynmanDenom])
      have h0 := congr_arg PowerSeries.constantCoeff hDU
      rw [map_mul, constantCoeff_polyFeynmanDenom, one_mul, map_one] at h0
      rw [h0, one_pow]
    exact hP0.trans hK0.symm
  | succ n ih =>
    have hP := congr_arg (PowerSeries.coeff n) (derivative_eulerianBetaSeries R)
    have hK := congr_arg (PowerSeries.coeff n) (derivative_polyFeynmanKernel R)
    rw [PowerSeries.coeff_derivative, coeff_coeffDerivU, PowerSeries.coeff_C_mul] at hP hK
    have hmid :
        Polynomial.derivative (Polynomial.X * (1 - Polynomial.X) *
          PowerSeries.coeff n (eulerianBetaSeries R)) =
        Polynomial.derivative (Polynomial.X * (1 - Polynomial.X) *
          PowerSeries.coeff n (polyFeynmanKernel R)) := by
      rw [ih]
    have hmul : Polynomial.C ((n + 1 : ℕ) : R) *
        PowerSeries.coeff (n + 1) (eulerianBetaSeries R) =
        Polynomial.C ((n + 1 : ℕ) : R) *
        PowerSeries.coeff (n + 1) (polyFeynmanKernel R) := by
      have h1 : (n : R[X]) + 1 = Polynomial.C ((n + 1 : ℕ) : R) := by simp
      have heq := hP.trans (hmid.trans hK.symm)
      rw [h1, mul_comm _ (Polynomial.C ((n + 1 : ℕ) : R)),
        mul_comm _ (Polynomial.C ((n + 1 : ℕ) : R))] at heq
      exact heq
    have hn1 : ((n + 1 : ℕ) : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hinv := congr_arg (Polynomial.C ((n + 1 : ℕ) : R)⁻¹ * ·) hmul
    rw [← mul_assoc, ← mul_assoc, ← Polynomial.C_mul,
      inv_mul_cancel₀ hn1, map_one, one_mul, one_mul] at hinv
    exact hinv

/-- Polynomial-form formal power series identity:
$$
  \Bigl(\sum_{n=0}^\infty \frac{T^n}{n!} P_{n+1}(u)\Bigr)\bigl(u + (1 - u) e^{-T}\bigr)^2 =
    e^{-T}.
$$ -/
theorem eulerianBetaSeries_mul_denom_sq :
    eulerianBetaSeries R * (polyFeynmanDenom R) ^ 2 = polyExpNegT R := by
  rw [eulerianBetaSeries_eq_kernel, polyFeynmanKernel_def]
  have hDU : polyFeynmanDenom R * PowerSeries.invOfUnit (polyFeynmanDenom R) 1 = 1 :=
    PowerSeries.mul_invOfUnit _ 1 (by simp [constantCoeff_polyFeynmanDenom])
  calc polyExpNegT R * (PowerSeries.invOfUnit (polyFeynmanDenom R) 1) ^ 2 *
        (polyFeynmanDenom R) ^ 2
      = polyExpNegT R * (polyFeynmanDenom R *
          PowerSeries.invOfUnit (polyFeynmanDenom R) 1) ^ 2 := by ring
    _ = polyExpNegT R := by rw [hDU, one_pow, mul_one]

end FormalGeneratingSeries

/-! ### Analytic generating identity and Appendix F main theorems -/

private lemma abs_eval_eulerianBetaPoly_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (n : ℕ) :
    |(eulerianBetaPoly ℝ (n + 1)).eval u| ≤ ((n + 1).factorial : ℝ) := by
  rw [eval_eulerianBetaPoly]
  calc |∑ k ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ k * ((n + 1).eulerianNumber k : ℝ) * u ^ k * (1 - u) ^ (n + 1 - 1 - k)|
      ≤ ∑ k ∈ Finset.range (n + 1),
          |(-1 : ℝ) ^ k * ((n + 1).eulerianNumber k : ℝ) * u ^ k * (1 - u) ^ (n + 1 - 1 - k)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range (n + 1), ((n + 1).eulerianNumber k : ℝ) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have h1u : 0 ≤ 1 - u := sub_nonneg.mpr hu1
        have h1u_le : 1 - u ≤ 1 := by linarith
        rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          Nat.abs_cast, abs_pow, abs_of_nonneg hu0, abs_pow, abs_of_nonneg h1u]
        have hpow1 : u ^ k ≤ 1 := pow_le_one₀ hu0 hu1
        have hpow2 : (1 - u) ^ (n + 1 - 1 - k) ≤ 1 := pow_le_one₀ h1u h1u_le
        have heul : (0 : ℝ) ≤ ((n + 1).eulerianNumber k : ℝ) := Nat.cast_nonneg _
        calc ((n + 1).eulerianNumber k : ℝ) * u ^ k * (1 - u) ^ (n + 1 - 1 - k)
            ≤ ((n + 1).eulerianNumber k : ℝ) * 1 * 1 := by
              gcongr
          _ = ((n + 1).eulerianNumber k : ℝ) := by ring
    _ = ((n + 1).factorial : ℝ) := by
        rw [← Nat.cast_sum, Nat.sum_eulerianNumber (Nat.succ_pos n)]

private lemma summable_norm_eulerianBetaTerm {u t : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (ht : |t| < 1) :
    Summable fun n : ℕ ↦ ‖(eulerianBetaPoly ℝ (n + 1)).eval u * t ^ n / (n.factorial : ℝ)‖ := by
  have hgeom : Summable fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * |t| ^ n := by
    have h0 : Summable fun n : ℕ ↦ (n : ℝ) * |t| ^ n := by
      simpa [pow_one] using
        summable_pow_mul_geometric_of_norm_lt_one 1 (by simpa using ht : ‖|t|‖ < 1)
    have h1 : Summable fun n : ℕ ↦ |t| ^ n :=
      summable_geometric_of_lt_one (abs_nonneg t) ht
    simpa [add_mul] using h0.add h1
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hgeom
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, Nat.abs_cast]
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hbound := abs_eval_eulerianBetaPoly_le hu0 hu1 n
  calc |(eulerianBetaPoly ℝ (n + 1)).eval u| * |t| ^ n / (n.factorial : ℝ)
      ≤ ((n + 1).factorial : ℝ) * |t| ^ n / (n.factorial : ℝ) := by gcongr
    _ = ((n + 1 : ℕ) : ℝ) * |t| ^ n := by
        rw [Nat.factorial_succ, Nat.cast_mul]; field_simp [hfac_pos.ne']

private lemma hasSum_polyFeynmanDenom_eval (u t : ℝ) :
    HasSum (fun n : ℕ ↦
        (PowerSeries.coeff n (polyFeynmanDenom ℝ)).eval u * t ^ n)
      (u + (1 - u) * Real.exp (-t)) := by
  have hexp : HasSum (fun n : ℕ ↦ (-t) ^ n / (n.factorial : ℝ)) (Real.exp (-t)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (-t)
  have hexp' : HasSum (fun n : ℕ ↦ (1 - u) * ((-1 : ℝ) ^ n / (n.factorial : ℝ)) * t ^ n)
      ((1 - u) * Real.exp (-t)) := by
    convert (hexp.mul_left (1 - u)) using 1
    ext n
    rw [neg_eq_neg_one_mul t, mul_pow]
    ring
  have hu : HasSum (fun n : ℕ ↦ if n = 0 then u else 0) u := hasSum_ite_eq 0 u
  convert hu.add hexp' using 1
  ext n
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_polyFeynmanDenom,
      Polynomial.eval_one]
    simp
  | succ n =>
    rw [polyFeynmanDenom, map_add, PowerSeries.coeff_C, ite_eq_right (Nat.succ_ne_zero n),
      zero_add, PowerSeries.coeff_C_mul, coeff_polyExpNegT, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_C]
    simp

private lemma summable_norm_polyFeynmanDenom_eval (u t : ℝ) :
    Summable fun n : ℕ ↦
      ‖(PowerSeries.coeff n (polyFeynmanDenom ℝ)).eval u * t ^ n‖ := by
  have hexp : Summable fun n : ℕ ↦ |t| ^ n / (n.factorial : ℝ) := by
    simpa [Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast] using
      (NormedSpace.expSeries_div_hasSum_exp |t|).summable
  have hmul : Summable fun n : ℕ ↦ (|u| + |1 - u|) * (|t| ^ n / (n.factorial : ℝ)) :=
    hexp.mul_left _
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hmul
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  cases n with
  | zero =>
    have h0 : (PowerSeries.coeff 0 (polyFeynmanDenom ℝ)).eval u = 1 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_polyFeynmanDenom,
        Polynomial.eval_one]
    rw [h0, abs_one, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
    simpa using abs_add_le u (1 - u)
  | succ n =>
    have hcoeff : (PowerSeries.coeff (n + 1) (polyFeynmanDenom ℝ)).eval u =
        (1 - u) * ((-1 : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ)) := by
      rw [polyFeynmanDenom, map_add, PowerSeries.coeff_C, ite_eq_right (Nat.succ_ne_zero n),
        zero_add, PowerSeries.coeff_C_mul, coeff_polyExpNegT, Polynomial.eval_mul,
        Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_C]
    rw [hcoeff, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow, Nat.abs_cast]
    have hle : |1 - u| ≤ |u| + |1 - u| := le_add_of_nonneg_left (abs_nonneg u)
    have hfac : (0 : ℝ) ≤ |t| ^ (n + 1) / ((n + 1).factorial : ℝ) := by positivity
    calc |1 - u| * ((1 : ℝ) / ((n + 1).factorial : ℝ)) * |t| ^ (n + 1)
        = |1 - u| * (|t| ^ (n + 1) / ((n + 1).factorial : ℝ)) := by ring
      _ ≤ (|u| + |1 - u|) * (|t| ^ (n + 1) / ((n + 1).factorial : ℝ)) :=
          mul_le_mul_of_nonneg_right hle hfac

/-- Analytic generating identity (line 4591 of `arXiv:2609.40291v1`): for $u \in [0, 1]$ and
$|t| < 1$,
$$
  \sum_{n=0}^\infty \frac{t^n}{n!} P_{n+1}(u) =
    \frac{e^{-t}}{\bigl(u + (1 - u) e^{-t}\bigr)^2}.
$$ -/
theorem tsum_eulerianBetaPoly_eq_feynman_kernel {u t : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (ht : |t| < 1) :
    ∑' n : ℕ, (eulerianBetaPoly ℝ (n + 1)).eval u * t ^ n / (n.factorial : ℝ) =
      Real.exp (-t) / (u + (1 - u) * Real.exp (-t)) ^ 2 := by
  have hP_sum := summable_norm_eulerianBetaTerm hu0 hu1 ht
  have hD_sum := summable_norm_polyFeynmanDenom_eval u t
  have hD_has := hasSum_polyFeynmanDenom_eval u t
  let Dcoef : ℕ → ℝ := fun n ↦ (PowerSeries.coeff n (polyFeynmanDenom ℝ)).eval u * t ^ n
  let D2coef : ℕ → ℝ := fun n ↦ (PowerSeries.coeff n ((polyFeynmanDenom ℝ) ^ 2)).eval u * t ^ n
  let Pcoef : ℕ → ℝ := fun n ↦ (eulerianBetaPoly ℝ (n + 1)).eval u * t ^ n / (n.factorial : ℝ)
  have hD2_tsum : (u + (1 - u) * Real.exp (-t)) ^ 2 = ∑' n : ℕ, D2coef n := by
    rw [sq, ← hD_has.tsum_eq, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hD_sum hD_sum]
    refine tsum_congr fun n ↦ ?_
    simp only [D2coef, sq, PowerSeries.coeff_mul, Polynomial.eval_finsetSum,
      Polynomial.eval_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ij hij ↦ ?_
    rw [Finset.mem_antidiagonal] at hij
    rw [← hij, pow_add]
    ring
  have hD2_norm : Summable fun n : ℕ ↦ ‖D2coef n‖ := by
    have hmul := summable_norm_sum_mul_antidiagonal_of_summable_norm hD_sum hD_sum
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hmul
    have heq : D2coef n = ∑ kl ∈ Finset.antidiagonal n, Dcoef kl.1 * Dcoef kl.2 := by
      simp only [D2coef, Dcoef, sq, PowerSeries.coeff_mul, Polynomial.eval_finsetSum,
        Polynomial.eval_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ij hij ↦ ?_
      rw [Finset.mem_antidiagonal] at hij
      rw [← hij, pow_add]
      ring
    rw [heq]
  have hP_eq : ∀ n, Pcoef n = (PowerSeries.coeff n (eulerianBetaSeries ℝ)).eval u * t ^ n := by
    intro n
    simp only [Pcoef, eulerianBetaSeries, PowerSeries.coeff_mk, Polynomial.eval_mul,
      Polynomial.eval_C, map_inv₀, map_natCast]
    ring
  have hP_norm' : Summable fun n : ℕ ↦
      ‖(PowerSeries.coeff n (eulerianBetaSeries ℝ)).eval u * t ^ n‖ := by
    simpa only [← hP_eq] using hP_sum
  have hprod : (∑' n : ℕ, Pcoef n) * (u + (1 - u) * Real.exp (-t)) ^ 2 = Real.exp (-t) := by
    rw [hD2_tsum]
    simp_rw [hP_eq]
    rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hP_norm' hD2_norm]
    have hcoeff : ∀ n : ℕ,
        ∑ kl ∈ Finset.antidiagonal n,
          ((PowerSeries.coeff kl.1 (eulerianBetaSeries ℝ)).eval u * t ^ kl.1) * D2coef kl.2 =
        (-t) ^ n / (n.factorial : ℝ) := by
      intro n
      have hid := congr_arg (fun F ↦ (PowerSeries.coeff n F).eval u)
        (eulerianBetaSeries_mul_denom_sq ℝ)
      rw [PowerSeries.coeff_mul, Polynomial.eval_finsetSum, coeff_polyExpNegT,
        Polynomial.eval_C] at hid
      have hterm :
          ∑ kl ∈ Finset.antidiagonal n,
            ((PowerSeries.coeff kl.1 (eulerianBetaSeries ℝ)).eval u * t ^ kl.1) * D2coef kl.2 =
          (∑ kl ∈ Finset.antidiagonal n,
            (PowerSeries.coeff kl.1 (eulerianBetaSeries ℝ) *
              PowerSeries.coeff kl.2 ((polyFeynmanDenom ℝ) ^ 2)).eval u) * t ^ n := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun kl hkl ↦ ?_
        rw [Finset.mem_antidiagonal] at hkl
        simp only [D2coef, Polynomial.eval_mul]
        rw [← hkl, pow_add]
        ring
      rw [hterm, hid, neg_eq_neg_one_mul t, mul_pow]
      ring
    simp_rw [hcoeff]
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp (-t)).tsum_eq
  have hden_pos : 0 < u + (1 - u) * Real.exp (-t) := by
    have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos (-t)
    by_cases h0 : u = 0
    · subst h0; simpa using hexp_pos
    · have hu0' : 0 < u := lt_of_le_of_ne hu0 (Ne.symm h0)
      exact add_pos_of_pos_of_nonneg hu0' (mul_nonneg (sub_nonneg.mpr hu1) hexp_pos.le)
  exact (eq_div_iff (pow_ne_zero 2 hden_pos.ne')).mpr hprod

/-- Exact integral vanishing for homogenized Eulerian polynomials (line 4606):
for all $n \in \mathbb{N}$,
$$
  \int_0^1 P_{n+2}(u)\, du = 0,
$$
and for $n = 0$, $\int_0^1 P_1(u)\, du = 1$. -/
theorem integral_eulerianBetaPoly_eq_ite (n : ℕ) :
    ∫ u in (0 : ℝ)..1, (eulerianBetaPoly ℝ (n + 1)).eval u = if n = 0 then 1 else 0 := by
  have hterm : ∀ t : ℝ, |t| < 1 / 2 →
      ∑' m : ℕ, (∫ u in (0 : ℝ)..1,
          (eulerianBetaPoly ℝ (m + 1)).eval u * t ^ m / (m.factorial : ℝ)) =
        1 := by
    intro t ht
    have ht1 : |t| < 1 := lt_trans ht (by norm_num)
    let F : ℕ → C(ℝ, ℝ) := fun m ↦
      ⟨fun u ↦ (eulerianBetaPoly ℝ (m + 1)).eval u * t ^ m / (m.factorial : ℝ),
        ((Polynomial.continuous _).mul continuous_const).div_const _⟩
    have hf_sum : Summable fun m : ℕ ↦
        ‖(F m).restrict (⟨Set.uIcc (0 : ℝ) 1, isCompact_uIcc⟩ : TopologicalSpace.Compacts ℝ)‖ := by
      have hgeom : Summable fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * |t| ^ m := by
        have h0 : Summable fun m : ℕ ↦ (m : ℝ) * |t| ^ m := by
          simpa [pow_one] using
            summable_pow_mul_geometric_of_norm_lt_one 1 (by simpa using ht1 : ‖|t|‖ < 1)
        have h1 : Summable fun m : ℕ ↦ |t| ^ m :=
          summable_geometric_of_lt_one (abs_nonneg t) ht1
        simpa [add_mul] using h0.add h1
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hgeom
      rw [ContinuousMap.norm_le _ (by positivity)]
      intro ⟨u, hu⟩
      have hu' : 0 ≤ u ∧ u ≤ 1 := by simpa [Set.uIcc_of_le zero_le_one] using hu
      simp only [ContinuousMap.restrict_apply, ContinuousMap.coe_mk, F]
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, Nat.abs_cast]
      have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
      have hbound := abs_eval_eulerianBetaPoly_le hu'.1 hu'.2 m
      calc |(eulerianBetaPoly ℝ (m + 1)).eval u| * |t| ^ m / (m.factorial : ℝ)
          ≤ ((m + 1).factorial : ℝ) * |t| ^ m / (m.factorial : ℝ) := by gcongr
        _ = ((m + 1 : ℕ) : ℝ) * |t| ^ m := by
            rw [Nat.factorial_succ, Nat.cast_mul]; field_simp [hfac_pos.ne']
    have hcomm := intervalIntegral.tsum_intervalIntegral_eq_of_summable_norm hf_sum
    simp only [F, ContinuousMap.coe_mk] at hcomm
    rw [hcomm]
    have hcongr : ∫ u in (0 : ℝ)..1,
          (∑' m : ℕ, (eulerianBetaPoly ℝ (m + 1)).eval u * t ^ m / (m.factorial : ℝ)) =
        ∫ u in (0 : ℝ)..1, Real.exp (-t) / (u + (1 - u) * Real.exp (-t)) ^ 2 := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hu
      exact tsum_eulerianBetaPoly_eq_feynman_kernel hu.1 hu.2 ht1
    rw [hcongr]
    have heq : (fun u : ℝ ↦ Real.exp (-t) / (u + (1 - u) * Real.exp (-t)) ^ 2) =
        fun u : ℝ ↦ Real.exp (-t) * (1 / (1 * u + (1 - u) * Real.exp (-t)) ^ 2) := by
      ext u; ring
    rw [heq, intervalIntegral.integral_const_mul,
      feynman_param_integral_sq one_pos (Real.exp_pos (-t))]
    have hexp_ne : Real.exp (-t) ≠ 0 := (Real.exp_pos (-t)).ne'
    field_simp [hexp_ne]
  have hpoly_zero : ∀ t ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2),
      ∑' m : ℕ, ((∫ u in (0 : ℝ)..1, (eulerianBetaPoly ℝ (m + 1)).eval u) *
          (m.factorial : ℝ)⁻¹) * t ^ m = 1 := by
    intro t ht
    have htabs : |t| < 1 / 2 := by
      rw [Set.mem_Ioo] at ht
      exact abs_lt.mpr ⟨by linarith, ht.2⟩
    have h1 := hterm t htabs
    refine Eq.trans ?_ h1
    refine tsum_congr fun m ↦ ?_
    have hsc : (fun u : ℝ ↦ (eulerianBetaPoly ℝ (m + 1)).eval u * t ^ m / (m.factorial : ℝ)) =
        fun u : ℝ ↦ (t ^ m / (m.factorial : ℝ)) * (eulerianBetaPoly ℝ (m + 1)).eval u := by
      ext u; ring
    rw [hsc, intervalIntegral.integral_const_mul]
    ring
  let a : ℕ → ℝ := fun m ↦
    (∫ u in (0 : ℝ)..1, (eulerianBetaPoly ℝ (m + 1)).eval u) * (m.factorial : ℝ)⁻¹
  have hnorm_a : ∀ m : ℕ, ‖a m‖ ≤ ((m + 1 : ℕ) : ℝ) := by
    intro m
    have hint_le : |∫ u in (0 : ℝ)..1, (eulerianBetaPoly ℝ (m + 1)).eval u| ≤
        ((m + 1).factorial : ℝ) := by
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun u : ℝ ↦ (eulerianBetaPoly ℝ (m + 1)).eval u)
        (a := (0 : ℝ)) (b := 1) (C := ((m + 1).factorial : ℝ)) fun u hu ↦ by
          have hu' : 0 ≤ u ∧ u ≤ 1 := by
            rw [Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hu
            exact ⟨hu.1.le, hu.2⟩
          simpa [Real.norm_eq_abs] using abs_eval_eulerianBetaPoly_le hu'.1 hu'.2 m
      simpa [Real.norm_eq_abs] using hle
    rw [Real.norm_eq_abs, abs_mul, abs_inv, Nat.abs_cast]
    have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    calc |∫ u in (0 : ℝ)..1, (eulerianBetaPoly ℝ (m + 1)).eval u| * (m.factorial : ℝ)⁻¹
        ≤ ((m + 1).factorial : ℝ) * (m.factorial : ℝ)⁻¹ := by gcongr
      _ = ((m + 1 : ℕ) : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul, mul_assoc, mul_inv_cancel₀ hfac_pos.ne', mul_one]
  let b : ℕ → ℝ := fun m ↦ if m = 0 then a 0 - 1 else a m
  let q : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ b
  have hpow_le : ∀ m : ℕ, ((m + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ m := by
    intro m
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [pow_succ, Nat.cast_succ]
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
      linarith
  have hp_pos : (0 : ℝ≥0∞) < q.radius := by
    have hrad : ((1 / 2 : NNReal) : ℝ≥0∞) ≤ q.radius := by
      refine FormalMultilinearSeries.le_radius_of_bound q (C := 2) (r := 1 / 2) fun m ↦ ?_
      rw [FormalMultilinearSeries.ofScalars_norm]
      have hbm : ‖b m‖ ≤ 2 * (2 : ℝ) ^ m := by
        by_cases hm : m = 0
        · subst hm
          have h0 := hnorm_a 0
          simp only [b, ↓reduceIte, pow_zero, mul_one]
          calc ‖a 0 - 1‖ ≤ ‖a 0‖ + ‖(1 : ℝ)‖ := norm_sub_le _ _
            _ ≤ 1 + 1 := add_le_add (by simpa using h0) (by norm_num)
            _ = 2 := by norm_num
        · simp only [b, hm, ↓reduceIte]
          calc ‖a m‖ ≤ ((m + 1 : ℕ) : ℝ) := hnorm_a m
            _ ≤ (2 : ℝ) ^ m := hpow_le m
            _ ≤ 2 * (2 : ℝ) ^ m := le_mul_of_one_le_left (by positivity) (by norm_num)
      have hhalf : ((1 / 2 : NNReal) : ℝ) = (1 / 2 : ℝ) := by norm_num
      rw [hhalf]
      calc ‖b m‖ * (1 / 2 : ℝ) ^ m
          ≤ (2 * (2 : ℝ) ^ m) * (1 / 2 : ℝ) ^ m := by gcongr
        _ = 2 * ((2 : ℝ) * (1 / 2 : ℝ)) ^ m := by rw [mul_assoc, ← mul_pow]
        _ = 2 := by norm_num
    exact lt_of_lt_of_le (by norm_num) hrad
  have hfps : HasFPowerSeriesAt q.sum q 0 :=
    (q.hasFPowerSeriesOnBall hp_pos).hasFPowerSeriesAt
  have hq_ev : q.sum =ᶠ[𝓝 (0 : ℝ)] 0 := by
    refine Filter.eventually_of_mem
      (Ioo_mem_nhds (a := (-1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
      fun t ht ↦ ?_
    have hs_a : Summable fun m : ℕ ↦ a m * t ^ m := by
      have htabs : |t| < 1 / 2 := by
        rw [Set.mem_Ioo] at ht
        exact abs_lt.mpr ⟨by linarith, ht.2⟩
      have h2t : Summable fun m : ℕ ↦ (2 * |t|) ^ m :=
        summable_geometric_of_lt_one (by positivity) (by linarith)
      refine .of_norm_bounded h2t fun m ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_pow, mul_pow]
      have ha_m : |a m| ≤ ((m + 1 : ℕ) : ℝ) := by
        simpa [Real.norm_eq_abs] using hnorm_a m
      have ha_le : |a m| ≤ (2 : ℝ) ^ m := ha_m.trans (hpow_le m)
      exact mul_le_mul_of_nonneg_right ha_le (pow_nonneg (abs_nonneg t) m)
    have hs_ite : Summable fun m : ℕ ↦ if m = 0 then (1 : ℝ) else 0 :=
      (hasSum_ite_eq 0 (1 : ℝ)).summable
    have hq_apply : q.sum t = ∑' m : ℕ, b m * t ^ m := by
      rw [FormalMultilinearSeries.sum]
      refine tsum_congr fun m ↦ ?_
      rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
    have hsub_term : ∀ m : ℕ, b m * t ^ m = a m * t ^ m - (if m = 0 then (1 : ℝ) else 0) := by
      intro m
      cases m with
      | zero => simp [b]
      | succ m => simp [b]
    rw [hq_apply]
    simp_rw [hsub_term]
    rw [hs_a.tsum_sub hs_ite, hpoly_zero t ht, tsum_ite_eq, sub_self]
    rfl
  have hq_zero : q = 0 := hfps.eq_zero_of_eventually hq_ev
  have hb_zero : ∀ m : ℕ, b m = 0 := fun m ↦ by
    have hm := DFunLike.congr_fun
      (congr_arg (fun s : FormalMultilinearSeries ℝ ℝ ℝ ↦ s m) hq_zero) (fun _ ↦ (1 : ℝ))
    have h1 : (q m fun _ ↦ (1 : ℝ)) = b m := by
      rw [FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one]
    simpa [h1] using hm
  have ha_eq : a n = if n = 0 then 1 else 0 := by
    by_cases hn : n = 0
    · subst hn; have h0 := hb_zero 0; simp only [b, ↓reduceIte] at h0; simpa using sub_eq_zero.mp h0
    · have hm := hb_zero n; simp only [b, hn, ↓reduceIte] at hm; simp [hn, hm]
  have hfac_ne : (n.factorial : ℝ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
  by_cases hn : n = 0
  · subst hn
    rw [show (0 + 1 : ℕ) = 1 by rfl, eulerianBetaPoly_one]
    simp
  · simp only [hn, ↓reduceIte] at ha_eq ⊢
    exact (mul_eq_zero.mp ha_eq).resolve_right hfac_ne

/-- Integral vanishing of `eulerianBetaPoly ℝ n` for all $n \ge 2$ (`line 4606`). -/
theorem integral_eulerianBetaPoly_eq_zero {n : ℕ} (hn : 2 ≤ n) :
    ∫ u in (0 : ℝ)..1, (eulerianBetaPoly ℝ n).eval u = 0 := by
  have h := integral_eulerianBetaPoly_eq_ite (n - 1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n), ite_eq_right (by omega)] at h
  exact h

private lemma integral_eulerianBetaPoly_succ_eq_sum (n : ℕ) :
    ∫ u in (0 : ℝ)..1, (eulerianBetaPoly ℝ (n + 1)).eval u =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ k * (((n + 1).eulerianNumber k : ℝ) /
          (((n + 1 : ℕ) : ℝ) * (n.choose k : ℝ))) := by
  have hfun : (fun u : ℝ ↦ (eulerianBetaPoly ℝ (n + 1)).eval u) =
      fun u : ℝ ↦ ∑ k ∈ Finset.range (n + 1),
        ((-1 : ℝ) ^ k * ((n + 1).eulerianNumber k : ℝ)) *
          (u ^ k * (1 - u) ^ (n - k)) := by
    ext u
    rw [eval_eulerianBetaPoly]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show n + 1 - 1 - k = n - k by omega]
    ring
  have hcont_term : ∀ k : ℕ, Continuous fun u : ℝ ↦
      ((-1 : ℝ) ^ k * ((n + 1).eulerianNumber k : ℝ)) * (u ^ k * (1 - u) ^ (n - k)) :=
    fun k ↦ continuous_const.mul
      ((continuous_pow k).mul ((continuous_const.sub continuous_id).pow _))
  have hcont_sum : ∀ s : Finset ℕ, Continuous fun u : ℝ ↦ ∑ k ∈ s,
      ((-1 : ℝ) ^ k * ((n + 1).eulerianNumber k : ℝ)) * (u ^ k * (1 - u) ^ (n - k)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hcont_term a).add ih
  have hint_sum : ∀ s : Finset ℕ,
      ∫ u in (0 : ℝ)..1, ∑ k ∈ s,
          ((-1 : ℝ) ^ k * ((n + 1).eulerianNumber k : ℝ)) * (u ^ k * (1 - u) ^ (n - k)) =
        ∑ k ∈ s, ∫ u in (0 : ℝ)..1,
          ((-1 : ℝ) ^ k * ((n + 1).eulerianNumber k : ℝ)) * (u ^ k * (1 - u) ^ (n - k)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [intervalIntegral.integral_add, ih]
      · exact (hcont_term a).continuousOn.intervalIntegrable
      · exact (hcont_sum s).continuousOn.intervalIntegrable
  rw [hfun, hint_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  rw [intervalIntegral.integral_const_mul, beta_integral_unit n k hkn]
  ring

/-- Generalized Appendix F Eulerian identity for all $n \ge 1$ over any field of
characteristic zero:
$$
  \sum_{k=0}^{n-1} (-1)^k \frac{A(n, k)}{n \binom{n - 1}{k}} =
    \begin{cases} 1 & \text{if } n = 1, \\ 0 & \text{if } n \ge 2. \end{cases}
$$ -/
theorem sum_signed_eulerianNumber_div_choose_eq_one_sub
    (R : Type*) [Field R] [CharZero R] {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range n,
        (-1 : R) ^ k * ((n.eulerianNumber k : R) / ((n : R) * ((n - 1).choose k : R))) =
      if n = 1 then 1 else 0 := by
  have hreal :
      ∑ k ∈ Finset.range n,
          (-1 : ℝ) ^ k * ((n.eulerianNumber k : ℝ) / ((n : ℝ) * ((n - 1).choose k : ℝ))) =
        if n = 1 then 1 else 0 := by
    have hsum := integral_eulerianBetaPoly_succ_eq_sum (n - 1)
    have hite := integral_eulerianBetaPoly_eq_ite (n - 1)
    rw [Nat.sub_add_cancel hn] at hsum hite
    refine hsum.symm.trans (hite.trans ?_)
    split_ifs with h1 h2 <;> first | rfl | omega
  have hrat :
      ∑ k ∈ Finset.range n,
          (-1 : ℚ) ^ k * ((n.eulerianNumber k : ℚ) / ((n : ℚ) * ((n - 1).choose k : ℚ))) =
        if n = 1 then (1 : ℚ) else 0 := by
    refine Rat.cast_injective (α := ℝ) ?_
    push_cast
    rw [apply_ite (Rat.cast : ℚ → ℝ), Rat.cast_one, Rat.cast_zero]
    exact hreal
  have hmap := congr_arg (Rat.castHom R) hrat
  rw [apply_ite (Rat.castHom R), map_one, map_zero] at hmap
  simpa using hmap

/-- Main Appendix F Eulerian number identity (`eq:GoalEulerianSum`, line 4583):
for every $n \ge 2$ over any characteristic-zero field `R`,
$$
  \sum_{k=0}^{n-1} (-1)^k \frac{A(n, k)}{n \binom{n - 1}{k}} = 0.
$$ -/
theorem sum_signed_eulerianNumber_div_choose_eq_zero
    (R : Type*) [Field R] [CharZero R] {n : ℕ} (hn : 2 ≤ n) :
    ∑ k ∈ Finset.range n,
        (-1 : R) ^ k * ((n.eulerianNumber k : R) / ((n : R) * ((n - 1).choose k : R))) =
      0 :=
  (sum_signed_eulerianNumber_div_choose_eq_one_sub R (by omega)).trans (ite_eq_right (by omega))

/-- Permutation-sum form of the Appendix F Eulerian number identity (`line 3349`):
for every $n \ge 2$ over any characteristic-zero field `R`,
$$
  \sum_{\rho \in S_n} \frac{(-1)^{d(\rho)}}{n \binom{n - 1}{d(\rho)}} = 0.
$$ -/
theorem sum_perm_eulerianWeight_raw
    (R : Type*) [Field R] [CharZero R] {n : ℕ} (hn : 2 ≤ n) :
    ∑ ρ : Equiv.Perm (Fin n), eulerianWeight R n ρ.descentCount = 0 := by
  have hmaps : ∀ ρ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
      ρ.descentCount ∈ Finset.range n := fun ρ _ ↦ by
    rw [Finset.mem_range]
    exact lt_of_le_of_lt ρ.descentCount_le_pred (by omega)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps
    (fun ρ : Equiv.Perm (Fin n) ↦ eulerianWeight R n ρ.descentCount)]
  calc ∑ k ∈ Finset.range n,
        ∑ ρ ∈ Finset.univ.filter (fun ρ : Equiv.Perm (Fin n) ↦ ρ.descentCount = k),
          eulerianWeight R n ρ.descentCount
      = ∑ k ∈ Finset.range n,
          ∑ _ ∈ Finset.univ.filter (fun ρ : Equiv.Perm (Fin n) ↦ ρ.descentCount = k),
            eulerianWeight R n k := by
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun ρ hρ ↦ ?_
          rw [(Finset.mem_filter.mp hρ).2]
    _ = ∑ k ∈ Finset.range n,
          ((Finset.univ.filter (fun ρ : Equiv.Perm (Fin n) ↦ ρ.descentCount = k)).card : R) *
            eulerianWeight R n k := by
          refine Finset.sum_congr rfl fun k _ ↦ by rw [Finset.sum_const, nsmul_eq_mul]
    _ = ∑ k ∈ Finset.range n,
          (-1 : R) ^ k * ((n.eulerianNumber k : R) / ((n : R) * ((n - 1).choose k : R))) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Equiv.Perm.card_filter_descentCount_eq_eulerianNumber, eulerianWeight_def]
          ring
    _ = 0 := sum_signed_eulerianNumber_div_choose_eq_zero R hn

end Papers.arxiv_2609_40291
