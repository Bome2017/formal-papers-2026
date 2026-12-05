module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Yaqubi, Madjid Mirzavaziri, "Prime
   and Touchard Congruences of Mixed-Type Bell Numbers", arXiv:2608.30097,
   https://arxiv.org/abs/2608.30097. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Papers.arxiv_2608_30097.Defs
public import Papers.arxiv_2608_30097.GeneratingFunctions

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dobiński Formulas, Finite-Difference Errata, and Probabilistic Representations

This module formalizes the unified Dobiński theorem (`thm-unified-dobinski`) of Daniel Yaqubi
and Madjid Mirzavaziri, *Prime and Touchard Congruences of Mixed-Type Bell Numbers*
(`arXiv:2608.30097v1`) under standard Lean axioms, together with counterexample disproofs and
sharp repairs for Parts (2) and (3).

## Main declarations

- **Part (1) — Touchard & General Mixed Bell Dobiński and Poisson representations**:
  `real_hasSum_touchardBellPoly_dobinski`, `complex_hasSum_touchardBellPoly_dobinski`,
  `generalMixedBell_eq_dobinski`, `integrable_pow_poissonMeasure`,
  `touchardBellPoly_eq_integral_poissonMeasure`, `generalMixedBell_eq_integral_poissonMeasure`,
  `bell_eq_integral_poissonMeasure`.
- **Part (2) — Order-`k` Mixed Bell finite-difference errata & sharp repairs**:
  `forwardDiff`, `forwardDiff_def`, `forwardDiff_apply`, `forwardDiff_eq_fwdDiff_iter`,
  `extMixedBellOrder_eq_iterate_derivative_touchardPoly`,
  `mixedBellOrder_eq_iterate_derivative_sub`,
  `forwardDiff_touchardBellPoly_eq_sum_stirlingSecond`, `forwardDiff_touchardBellPoly_eq_dobinski`,
  `mixedBellOrder_eq_iterate_derivative_false_one_one`,
  `iterate_derivative_touchardPoly_eq_forwardDiff_false_two_one`, and
  `mixedBellOrder_dobinski_double_false`.
- **Part (3) — Ordered Bell / Fubini & Mixed Fubini geometric series and Geometric moments**:
  `real_hasSum_orderedBell_geometric`, `integrable_pow_geometricMeasure_half`,
  `orderedBell_eq_integral_geometricMeasure`, `mixedFubini_eq_dobinski_double`,
  `mixedFubini_eq_sum_Icc_integral_geometricMeasure`, `integrable_mixedFubini_geometricMeasure`,
  `mixedFubini_eq_integral_geometricMeasure`.
- **Part (4) — Total Mixed Bell Poisson erratum & product-measure sharp repair**:
  `real_hasSum_pow_mul_two_pow_sub_one_div_factorial`,
  `integrable_pow_mul_two_pow_sub_one_poissonMeasure`,
  `integral_pow_mul_two_pow_sub_one_poissonMeasure`, `totalMixedBell_poisson_rhs_ne`,
  `integrable_add_pow_sub_poisson_prod_geometric`, and
  `totalMixedBell_eq_integral_poisson_prod_geometric`.

## Source correspondence

Source: `Mixed_bellModularv1.tex` (`arXiv:2608.30097v1`):
- `thm-unified-dobinski`(1) (`eq-dobinski-GB`, `eq-touchard-dobinski`): Touchard Dobiński
  series over `ℝ` and `ℂ`, `generalMixedBell` Dobiński sum and `Poisson(k)` moment integral.
- `thm-unified-dobinski`(2) (`eq-MB-finite-difference`, `eq-MB-Dobinski-double`): counterexample
  disproofs of both literal equalities (`mixedBellOrder 1 1 ≠ T_1'(1)`, `T_2'(1) ≠ Δ¹ T_2(0)`,
  and pairwise separation `48, 62, 64` at `n = 4, k = 2`), sharp derivative repair
  `extMixedBellOrder_eq_iterate_derivative_touchardPoly`, and sharp forward-difference Dobiński
  identity.
- `thm-unified-dobinski`(3) (`eq-TB-Poisson`): exact evaluation of the paper's RHS as
  `e * generalMixedBell n 2 - n.bell`, counterexample disproofs against `totalMixedBell n` at
  `n = 0, 1, 2`, and sharp repair on `(poissonMeasure 1).prod (geometricMeasure (1/2))` for
  `1 ≤ n`.
- `thm-unified-dobinski`(4) (`eq-fubini-dobinski-rep`, `eq-MF-Dobinski-double`): ordered Bell
  geometric series and `Geometric(1/2)` moment integral, plus mixed Fubini double-series and
  integral forms.
-/

public section

namespace Papers.arxiv_2608_30097

open Finset MeasureTheory ProbabilityTheory
open scoped NNReal

/-! ### 1. Touchard and general mixed Bell Dobiński formulas and Poisson moments -/

private lemma hasSum_pow_mul_div_factorial_of_hasSum_exp
    {𝕜 : Type*} [NormedField 𝕜] [CharZero 𝕜] (n : ℕ) {y e : 𝕜}
    (he : HasSum (fun r : ℕ ↦ y ^ r / (r.factorial : 𝕜)) e) :
    HasSum (fun r : ℕ ↦ (r : 𝕜) ^ n * y ^ r / (r.factorial : 𝕜))
      (e * Combinatorics.touchardBellPoly n y) := by
  have hterm : ∀ j ∈ Finset.range (n + 1),
      HasSum (fun r : ℕ ↦
          (n.stirlingSecond j : 𝕜) * (r.descFactorial j : 𝕜) * y ^ r / (r.factorial : 𝕜))
        ((n.stirlingSecond j : 𝕜) * y ^ j * e) := by
    intro j _
    let f : ℕ → 𝕜 := fun r ↦ if r < j then 0 else y ^ (r - j) / ((r - j).factorial : 𝕜)
    have hf : HasSum f e := by
      refine (hasSum_nat_add_iff' j).mp ?_
      have h0 : ∑ i ∈ Finset.range j, f i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ ite_eq_left_iff.mpr fun hnot ↦
          absurd (Finset.mem_range.mp hi) hnot
      rw [h0, sub_zero]
      refine he.congr_fun fun m ↦ ?_
      have hm : ¬m + j < j := by omega
      simp [f, hm]
    refine (hf.mul_left ((n.stirlingSecond j : 𝕜) * y ^ j)).congr_fun fun r ↦ ?_
    dsimp only [f]
    split_ifs with hr
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hr]
      simp
    · have hjr : j ≤ r := Nat.le_of_not_lt hr
      have hfac : ((r - j).factorial : 𝕜) * (r.descFactorial j : 𝕜) = (r.factorial : 𝕜) := by
        exact_mod_cast Nat.factorial_mul_descFactorial hjr
      have hpow : y ^ j * y ^ (r - j) = y ^ r := by
        rw [← pow_add, Nat.add_sub_cancel' hjr]
      have hrf : (r.factorial : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
      have hrjf : ((r - j).factorial : 𝕜) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (r - j))
      field_simp [hrf, hrjf]
      rw [← hfac, ← hpow]
      ring
  refine (hasSum_sum hterm).congr_fun (fun r ↦ ?_) |>.trans_eq (congrArg nhds ?_)
  · have hpow : (r : 𝕜) ^ n =
        ∑ j ∈ Finset.range (n + 1), (n.stirlingSecond j : 𝕜) * (r.descFactorial j : 𝕜) := by
      exact_mod_cast Nat.pow_eq_sum_stirlingSecond_mul_descFactorial r n
    calc
      (r : 𝕜) ^ n * y ^ r / (r.factorial : 𝕜)
        = (∑ j ∈ Finset.range (n + 1),
            (n.stirlingSecond j : 𝕜) * (r.descFactorial j : 𝕜)) * y ^ r / (r.factorial : 𝕜) := by
          rw [hpow]
      _ = ∑ j ∈ Finset.range (n + 1),
            (n.stirlingSecond j : 𝕜) * (r.descFactorial j : 𝕜) * y ^ r / (r.factorial : 𝕜) := by
          rw [Finset.sum_mul, Finset.sum_div]
  · rw [Combinatorics.touchardBellPoly_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Classical Dobiński formula for Touchard polynomials over `ℝ`:
$T_n(y) = e^{-y} \sum_{r=0}^{\infty} \frac{r^n y^r}{r!}$ for all $n \in \mathbb{N}$ and
$y \in \mathbb{R}$. -/
theorem real_hasSum_touchardBellPoly_dobinski (n : ℕ) (y : ℝ) :
    HasSum (fun r : ℕ ↦ Real.exp (-y) * ((r : ℝ) ^ n * y ^ r / (r.factorial : ℝ)))
      (Combinatorics.touchardBellPoly n y) := by
  have hexp : HasSum (fun r : ℕ ↦ y ^ r / (r.factorial : ℝ)) (Real.exp y) := by
    simpa [div_eq_inv_mul, Real.exp_eq_exp_ℝ] using NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) y
  have h := (hasSum_pow_mul_div_factorial_of_hasSum_exp n hexp).mul_left (Real.exp (-y))
  refine h.trans_eq ?_
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

/-- Classical Dobiński formula for Touchard polynomials over `ℂ`:
$T_n(y) = e^{-y} \sum_{r=0}^{\infty} \frac{r^n y^r}{r!}$ for all $n \in \mathbb{N}$ and
$y \in \mathbb{C}$. -/
theorem complex_hasSum_touchardBellPoly_dobinski (n : ℕ) (y : ℂ) :
    HasSum (fun r : ℕ ↦ Complex.exp (-y) * ((r : ℂ) ^ n * y ^ r / (r.factorial : ℂ)))
      (Combinatorics.touchardBellPoly n y) := by
  have hexp : HasSum (fun r : ℕ ↦ y ^ r / (r.factorial : ℂ)) (Complex.exp y) := by
    simpa [div_eq_inv_mul, Complex.exp_eq_exp_ℂ] using
      NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) y
  have h := (hasSum_pow_mul_div_factorial_of_hasSum_exp n hexp).mul_left (Complex.exp (-y))
  refine h.trans_eq ?_
  rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]

/-- Dobiński series representation of general mixed Bell numbers
$\mathcal{GB}_n^{(k)} = e^{-k} \sum_{r=0}^{\infty} \frac{r^n k^r}{r!}$ (`eq-dobinski-GB`). -/
theorem generalMixedBell_eq_dobinski (n k : ℕ) :
    HasSum (fun r : ℕ ↦ Real.exp (-(k : ℝ)) * ((r : ℝ) ^ n * (k : ℝ) ^ r / (r.factorial : ℝ)))
      (generalMixedBell n k : ℝ) := by
  rw [generalMixedBell_eq_touchardBellPoly ℝ n k]
  exact real_hasSum_touchardBellPoly_dobinski n (k : ℝ)

/-- Every `n`-th power `m ↦ (m : ℝ) ^ n` is integrable with respect to `poissonMeasure r`. -/
theorem integrable_pow_poissonMeasure (r : ℝ≥0) (n : ℕ) :
    Integrable (fun m : ℕ ↦ (m : ℝ) ^ n) (ProbabilityTheory.poissonMeasure r) := by
  rw [integrable_poissonMeasure_iff]
  refine (real_hasSum_touchardBellPoly_dobinski n (r : ℝ)).summable.congr fun m ↦ ?_
  simp only [Real.norm_eq_abs, abs_pow, Nat.abs_cast]
  ring

/-- Touchard polynomials as moments of `poissonMeasure r`:
$T_n(r) = \mathbb{E}[X_r^n]$ for $X_r \sim \mathrm{Poisson}(r)$. -/
theorem touchardBellPoly_eq_integral_poissonMeasure (r : ℝ≥0) (n : ℕ) :
    Combinatorics.touchardBellPoly n (r : ℝ) =
      ∫ m : ℕ, (m : ℝ) ^ n ∂(ProbabilityTheory.poissonMeasure r) := by
  rw [integral_poissonMeasure]
  refine (real_hasSum_touchardBellPoly_dobinski n (r : ℝ)).tsum_eq.symm.trans ?_
  refine tsum_congr fun m ↦ ?_
  rw [smul_eq_mul]
  ring

/-- Probabilistic Poisson-moment representation of general mixed Bell numbers
$\mathcal{GB}_n^{(k)} = \mathbb{E}[X_k^n]$ for $X_k \sim \mathrm{Poisson}(k)$
(`eq-dobinski-GB`). -/
theorem generalMixedBell_eq_integral_poissonMeasure (n k : ℕ) :
    (generalMixedBell n k : ℝ) =
      ∫ r : ℕ, (r : ℝ) ^ n ∂(ProbabilityTheory.poissonMeasure (k : ℝ≥0)) := by
  rw [generalMixedBell_eq_touchardBellPoly ℝ n k]
  exact touchardBellPoly_eq_integral_poissonMeasure (k : ℝ≥0) n

/-- Specialization of `generalMixedBell_eq_integral_poissonMeasure` at $k = 1$ for Bell numbers:
$B_n = \mathbb{E}[X_1^n]$ for $X_1 \sim \mathrm{Poisson}(1)$. -/
theorem bell_eq_integral_poissonMeasure (n : ℕ) :
    (n.bell : ℝ) = ∫ r : ℕ, (r : ℝ) ^ n ∂(ProbabilityTheory.poissonMeasure 1) := by
  simpa [generalMixedBell_one_right] using generalMixedBell_eq_integral_poissonMeasure n 1

/-! ### 2. Order-`k` mixed Bell derivative, forward-difference repairs, and Case-1 disproofs -/

/-- The $k$-th forward difference operator $\Delta^k f(x) = \sum_{j=0}^k (-1)^{k-j} \binom{k}{j}
f(x + j)$ over any ring `R`. -/
@[expose] def forwardDiff {R : Type*} [Ring R] (k : ℕ) (f : R → R) : R → R :=
  fun x ↦ ∑ j ∈ Finset.range (k + 1), (-1 : R) ^ (k - j) * (k.choose j : R) * f (x + j)

/-- Definitional unfolding of `forwardDiff`. -/
theorem forwardDiff_def {R : Type*} [Ring R] (k : ℕ) (f : R → R) :
    forwardDiff k f =
      fun x ↦ ∑ j ∈ Finset.range (k + 1), (-1 : R) ^ (k - j) * (k.choose j : R) * f (x + j) :=
  rfl

/-- Pointwise evaluation of `forwardDiff`. -/
@[simp]
theorem forwardDiff_apply {R : Type*} [Ring R] (k : ℕ) (f : R → R) (x : R) :
    forwardDiff k f x =
      ∑ j ∈ Finset.range (k + 1), (-1 : R) ^ (k - j) * (k.choose j : R) * f (x + j) :=
  rfl

/-- Agreement of `forwardDiff k f x` with Mathlib's iterated unit forward difference
`(fwdDiff (1 : R))^[k] f x`. -/
theorem forwardDiff_eq_fwdDiff_iter {R : Type*} [Ring R] (k : ℕ) (f : R → R) (x : R) :
    forwardDiff k f x = (fwdDiff (1 : R))^[k] f x := by
  rw [forwardDiff_apply, fwdDiff_iter_eq_sum_shift]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [nsmul_eq_mul, mul_one, zsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    Int.cast_natCast]

/-- Sharp repair for the first equality of `eq-MB-finite-difference`:
evaluating the $k$-th derivative of `Polynomial.touchardPoly R n` at $1$ yields the extended
order-`k` mixed Bell number $\widehat{\mathcal{MB}}_{n,k}$ (not $\mathcal{MB}_{n,k}$). -/
theorem extMixedBellOrder_eq_iterate_derivative_touchardPoly (R : Type*) [Semiring R] (n k : ℕ) :
    (extMixedBellOrder n k : R) =
      (Polynomial.derivative^[k] (Polynomial.touchardPoly R n)).eval 1 := by
  have hdeg : (Polynomial.derivative^[k] (Polynomial.touchardPoly R n)).natDegree < n + 1 := by
    have h1 := Polynomial.natDegree_iterate_derivative (Polynomial.touchardPoly R n) k
    have h2 : (Polynomial.touchardPoly R n).natDegree ≤ n :=
      Polynomial.natDegree_le_of_degree_le (Polynomial.degree_touchardPoly_le R n)
    omega
  rw [Polynomial.eval_eq_sum_range' hdeg, extMixedBellOrder_def, Nat.cast_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Polynomial.coeff_iterate_derivative, Polynomial.coeff_touchardPoly, nsmul_eq_mul, one_pow,
    mul_one, mixedStirlingSecond_def, Nat.descFactorial_eq_factorial_mul_choose]
  norm_cast

/-- Exact derivative formula for $\mathcal{MB}_{n,k}$ over any ring `R`:
$\mathcal{MB}_{n,k} = T_n^{(k)}(1) - k!\, \genfrac{\{}{\}}{0pt}{}{n}{k}$. -/
theorem mixedBellOrder_eq_iterate_derivative_sub (R : Type*) [Ring R] (n k : ℕ) :
    (mixedBellOrder n k : R) =
      (Polynomial.derivative^[k] (Polynomial.touchardPoly R n)).eval 1 -
        (k.factorial : R) * (n.stirlingSecond k : R) := by
  have h := congrArg (Nat.cast (R := R)) (mixedBellOrder_add_factorial_mul_stirlingSecond n k)
  rw [Nat.cast_add, Nat.cast_mul, extMixedBellOrder_eq_iterate_derivative_touchardPoly R n k] at h
  exact eq_sub_of_add_eq h

/-- Sharp repair for the finite-difference operator applied to Touchard polynomials over any
commutative ring `R`:
$\Delta^k T_n(0) = \sum_{m=0}^n k!\, \genfrac{\{}{\}}{0pt}{}{m}{k}
\genfrac{\{}{\}}{0pt}{}{n}{m}$. -/
theorem forwardDiff_touchardBellPoly_eq_sum_stirlingSecond (R : Type*) [CommRing R] (n k : ℕ) :
    forwardDiff k (Combinatorics.touchardBellPoly n) (0 : R) =
      ∑ m ∈ Finset.range (n + 1),
        (k.factorial : R) * (m.stirlingSecond k : R) * (n.stirlingSecond m : R) := by
  rw [forwardDiff_apply]
  simp_rw [zero_add, Combinatorics.touchardBellPoly_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hfactor :
      ∑ j ∈ Finset.range (k + 1),
          (-1 : R) ^ (k - j) * (k.choose j : R) * ((n.stirlingSecond m : R) * (j : R) ^ m) =
        (n.stirlingSecond m : R) *
          ∑ j ∈ Finset.range (k + 1), (-1 : R) ^ (k - j) * (k.choose j : R) * (j : R) ^ m := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have halt :=
    congrArg (Int.castRingHom R) (Nat.factorial_mul_stirlingSecond_eq_alternating_sum m k)
  simp only [eq_intCast, Int.cast_natCast, Int.cast_mul, map_sum, Int.cast_pow, Int.cast_neg,
    Int.cast_one] at halt
  rw [hfactor, ← halt]
  push_cast
  ring

/-- Sharp forward-difference Dobiński identity over `ℝ`:
$\Delta^k T_n(0) = \sum_{j=0}^k (-1)^{k-j}\binom{k}{j} e^{-j} \sum_{r=0}^\infty \frac{r^n j^r}{r!}
= \sum_{m=0}^n k!\, \genfrac{\{}{\}}{0pt}{}{m}{k}\genfrac{\{}{\}}{0pt}{}{n}{m}$. -/
theorem forwardDiff_touchardBellPoly_eq_dobinski (n k : ℕ) :
    forwardDiff k (Combinatorics.touchardBellPoly n) (0 : ℝ) =
      ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ (k - j) * (k.choose j : ℝ) *
        (Real.exp (-(j : ℝ)) * ∑' r : ℕ, (r : ℝ) ^ n * (j : ℝ) ^ r / (r.factorial : ℝ)) := by
  rw [forwardDiff_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [zero_add, ← tsum_mul_left, (real_hasSum_touchardBellPoly_dobinski n (j : ℝ)).tsum_eq]

/-- Disproof of the first equality in `eq-MB-finite-difference` at `(n, k) = (1, 1)`:
$\mathcal{MB}_{1,1} = 0 \ne 1 = T_1'(1)$. -/
theorem mixedBellOrder_eq_iterate_derivative_false_one_one :
    (mixedBellOrder 1 1 : ℝ) = 0 ∧
      (Polynomial.derivative^[1] (Polynomial.touchardPoly ℝ 1)).eval 1 = 1 ∧
      (mixedBellOrder 1 1 : ℝ) ≠
        (Polynomial.derivative^[1] (Polynomial.touchardPoly ℝ 1)).eval 1 := by
  have hL : (mixedBellOrder 1 1 : ℝ) = 0 := by
    exact_mod_cast mixedBellOrder_table2_initial.2.1
  have hR : (Polynomial.derivative^[1] (Polynomial.touchardPoly ℝ 1)).eval 1 = 1 := by
    rw [← extMixedBellOrder_eq_iterate_derivative_touchardPoly ℝ 1 1]
    norm_num [extMixedBellOrder_def]
  exact ⟨hL, hR, by linarith⟩

/-- Disproof of the second equality in `eq-MB-finite-difference` at `(n, k) = (2, 1)`:
$T_2'(1) = 3 \ne 2 = \Delta^1 T_2(0)$. -/
theorem iterate_derivative_touchardPoly_eq_forwardDiff_false_two_one :
    (Polynomial.derivative^[1] (Polynomial.touchardPoly ℝ 2)).eval 1 = 3 ∧
      forwardDiff 1 (fun y : ℝ ↦ (Polynomial.touchardPoly ℝ 2).eval y) 0 = 2 ∧
      (Polynomial.derivative^[1] (Polynomial.touchardPoly ℝ 2)).eval 1 ≠
        ∑ j ∈ Finset.range 2,
          (-1 : ℝ) ^ (1 - j) * ((1 : ℕ).choose j : ℝ) *
            (Polynomial.touchardPoly ℝ 2).eval (j : ℝ) := by
  have hL : (Polynomial.derivative^[1] (Polynomial.touchardPoly ℝ 2)).eval 1 = 3 := by
    rw [← extMixedBellOrder_eq_iterate_derivative_touchardPoly ℝ 2 1]
    have h21 : extMixedBellOrder 2 1 = 3 := by decide
    exact_mod_cast h21
  have hR : forwardDiff 1 (fun y : ℝ ↦ (Polynomial.touchardPoly ℝ 2).eval y) 0 = 2 := by
    have hev : (fun y : ℝ ↦ (Polynomial.touchardPoly ℝ 2).eval y) =
        Combinatorics.touchardBellPoly 2 := by
      ext y
      simp [Polynomial.touchardPoly_def, Combinatorics.touchardBellPoly_def,
        Polynomial.eval_finsetSum]
    rw [hev, forwardDiff_touchardBellPoly_eq_sum_stirlingSecond ℝ 2 1]
    have hs : ∑ m ∈ Finset.range 3,
        (1 : ℕ).factorial * m.stirlingSecond 1 * (2 : ℕ).stirlingSecond m = 2 := by
      decide
    exact_mod_cast hs
  refine ⟨hL, hR, ?_⟩
  simp only [forwardDiff_apply, zero_add, Nat.reduceAdd] at hR
  linarith

/-- Disproof of `eq-MB-Dobinski-double`: fails at `(n, k) = (1, 1)` (`0 ≠ 1`), and at
`(n, k) = (4, 2)` all three quantities $\mathcal{MB}_{4,2} = 48$, $T_4''(1) = 62$, and
$\Delta^2 T_4(0) = 64$ (the Dobiński double series) are pairwise distinct. -/
theorem mixedBellOrder_dobinski_double_false :
    ((mixedBellOrder 1 1 : ℝ) ≠
        ∑ j ∈ Finset.range 2, (-1 : ℝ) ^ (1 - j) * ((1 : ℕ).choose j : ℝ) *
          (Real.exp (-(j : ℝ)) * ∑' r : ℕ, (r : ℝ) ^ 1 * (j : ℝ) ^ r / (r.factorial : ℝ))) ∧
      (mixedBellOrder 4 2 : ℝ) = 48 ∧
      (Polynomial.derivative^[2] (Polynomial.touchardPoly ℝ 4)).eval 1 = 62 ∧
      (∑ j ∈ Finset.range 3, (-1 : ℝ) ^ (2 - j) * ((2 : ℕ).choose j : ℝ) *
          (Real.exp (-(j : ℝ)) * ∑' r : ℕ, (r : ℝ) ^ 4 * (j : ℝ) ^ r / (r.factorial : ℝ)) =
        64) ∧
      (mixedBellOrder 4 2 : ℝ) ≠ (Polynomial.derivative^[2] (Polynomial.touchardPoly ℝ 4)).eval 1 ∧
      (Polynomial.derivative^[2] (Polynomial.touchardPoly ℝ 4)).eval 1 ≠
        ∑ j ∈ Finset.range 3, (-1 : ℝ) ^ (2 - j) * ((2 : ℕ).choose j : ℝ) *
          (Real.exp (-(j : ℝ)) * ∑' r : ℕ, (r : ℝ) ^ 4 * (j : ℝ) ^ r / (r.factorial : ℝ)) ∧
      (mixedBellOrder 4 2 : ℝ) ≠
        ∑ j ∈ Finset.range 3, (-1 : ℝ) ^ (2 - j) * ((2 : ℕ).choose j : ℝ) *
          (Real.exp (-(j : ℝ)) * ∑' r : ℕ, (r : ℝ) ^ 4 * (j : ℝ) ^ r / (r.factorial : ℝ)) := by
  have h11_mb : (mixedBellOrder 1 1 : ℝ) = 0 :=
    mixedBellOrder_eq_iterate_derivative_false_one_one.1
  have h11_dbl :
      ∑ j ∈ Finset.range 2, (-1 : ℝ) ^ (1 - j) * ((1 : ℕ).choose j : ℝ) *
        (Real.exp (-(j : ℝ)) * ∑' r : ℕ, (r : ℝ) ^ 1 * (j : ℝ) ^ r / (r.factorial : ℝ)) = 1 := by
    rw [← forwardDiff_touchardBellPoly_eq_dobinski 1 1,
      forwardDiff_touchardBellPoly_eq_sum_stirlingSecond ℝ 1 1]
    have hs : ∑ m ∈ Finset.range 2,
        (1 : ℕ).factorial * m.stirlingSecond 1 * (1 : ℕ).stirlingSecond m = 1 := by
      decide
    exact_mod_cast hs
  have h42_mb : (mixedBellOrder 4 2 : ℝ) = 48 := by
    exact_mod_cast mixedBellOrder_table2_initial.2.2.2.2.2.2.2.2.2.2.1
  have h42_der : (Polynomial.derivative^[2] (Polynomial.touchardPoly ℝ 4)).eval 1 = 62 := by
    rw [← extMixedBellOrder_eq_iterate_derivative_touchardPoly ℝ 4 2]
    have h42 : extMixedBellOrder 4 2 = 62 := by decide
    exact_mod_cast h42
  have h42_dbl :
      ∑ j ∈ Finset.range 3, (-1 : ℝ) ^ (2 - j) * ((2 : ℕ).choose j : ℝ) *
        (Real.exp (-(j : ℝ)) * ∑' r : ℕ, (r : ℝ) ^ 4 * (j : ℝ) ^ r / (r.factorial : ℝ)) = 64 := by
    rw [← forwardDiff_touchardBellPoly_eq_dobinski 4 2,
      forwardDiff_touchardBellPoly_eq_sum_stirlingSecond ℝ 4 2]
    have hs : ∑ m ∈ Finset.range 5,
        (2 : ℕ).factorial * m.stirlingSecond 2 * (4 : ℕ).stirlingSecond m = 64 := by
      decide
    exact_mod_cast hs
  refine ⟨by linarith, h42_mb, h42_der, h42_dbl, by linarith, by linarith, by linarith⟩

/-! ### 3. Ordered Bell and mixed Fubini geometric series and moments -/

/-- Dobiński-type geometric series for classical Fubini (ordered Bell) numbers:
$\mathcal{F}_s = \frac{1}{2} \sum_{\ell=0}^{\infty} \frac{\ell^s}{2^\ell}$
(`eq-fubini-dobinski-rep`). -/
theorem real_hasSum_orderedBell_geometric (s : ℕ) :
    HasSum (fun l : ℕ ↦ (1 / 2 : ℝ) * ((l : ℝ) ^ s / (2 : ℝ) ^ l)) (Nat.orderedBell s : ℝ) := by
  have hdesc : ∀ k : ℕ,
      HasSum (fun l : ℕ ↦ (l.descFactorial k : ℝ) / (2 : ℝ) ^ l) (2 * (k.factorial : ℝ)) := by
    intro k
    let f : ℕ → ℝ := fun l ↦ (l.descFactorial k : ℝ) / (2 : ℝ) ^ l
    refine (hasSum_nat_add_iff' k).mp ?_
    have h0 : ∑ i ∈ Finset.range k, f i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        simp [f, Nat.descFactorial_eq_zero_iff_lt.mpr (Finset.mem_range.mp hi)]
    rw [h0, sub_zero]
    have hneg : HasSum (fun m : ℕ ↦ ((m + k).choose m : ℝ) * (1 / 2 : ℝ) ^ m)
        ((1 - (1 / 2 : ℝ))⁻¹ ^ (k + 1)) :=
      Real.hasSum_choose_add_mul_pow k (by norm_num : |(1 / 2 : ℝ)| < 1)
    refine (hneg.mul_left ((k.factorial : ℝ) * (1 / 2 : ℝ) ^ k)).congr_fun (fun m ↦ ?_)
        |>.trans_eq (congrArg nhds ?_)
    · have hdesc_eq : ((m + k).descFactorial k : ℝ) =
          (k.factorial : ℝ) * ((m + k).choose m : ℝ) := by
        rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.choose_symm_add]
        push_cast
        ring
      rw [hdesc_eq, div_pow, div_pow, one_pow, pow_add]
      field_simp
      ring
    · rw [show (1 - (1 / 2 : ℝ))⁻¹ = (2 : ℝ) by norm_num, pow_succ', one_div, inv_pow]
      have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
      field_simp [h2k]
  have hterm : ∀ k ∈ Finset.range (s + 1),
      HasSum (fun l : ℕ ↦ (1 / 2 : ℝ) * ((s.stirlingSecond k : ℝ) *
          (l.descFactorial k : ℝ) / (2 : ℝ) ^ l))
        ((k.factorial : ℝ) * (s.stirlingSecond k : ℝ)) := by
    intro k _
    refine ((hdesc k).mul_left ((1 / 2 : ℝ) * (s.stirlingSecond k : ℝ))).congr_fun
      (fun l ↦ by ring) |>.trans_eq (congrArg nhds (by ring))
  refine (hasSum_sum hterm).congr_fun (fun l ↦ ?_) |>.trans_eq (congrArg nhds ?_)
  · have hpow : (l : ℝ) ^ s =
        ∑ k ∈ Finset.range (s + 1), (s.stirlingSecond k : ℝ) * (l.descFactorial k : ℝ) := by
      exact_mod_cast Nat.pow_eq_sum_stirlingSecond_mul_descFactorial l s
    calc
      (1 / 2 : ℝ) * ((l : ℝ) ^ s / (2 : ℝ) ^ l)
        = (1 / 2 : ℝ) * ((∑ k ∈ Finset.range (s + 1),
            (s.stirlingSecond k : ℝ) * (l.descFactorial k : ℝ)) / (2 : ℝ) ^ l) := by
          rw [hpow]
      _ = ∑ k ∈ Finset.range (s + 1),
            (1 / 2 : ℝ) * ((s.stirlingSecond k : ℝ) * (l.descFactorial k : ℝ) / (2 : ℝ) ^ l) := by
          rw [Finset.sum_div, Finset.mul_sum]
  · rw [Nat.orderedBell_eq_sum_factorial_mul_stirlingSecond, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by push_cast; rfl

/-- Every `s`-th power `l ↦ (l : ℝ) ^ s` is integrable with respect to
`geometricMeasure ⟨1 / 2, by norm_num⟩`. -/
theorem integrable_pow_geometricMeasure_half (s : ℕ) :
    Integrable (fun l : ℕ ↦ (l : ℝ) ^ s)
      (ProbabilityTheory.geometricMeasure ⟨1 / 2, by norm_num⟩) := by
  let pHalf : unitInterval := ⟨1 / 2, by norm_num⟩
  have hp : pHalf ≠ 0 := by
    intro h
    have := congrArg Subtype.val h
    norm_num [pHalf] at this
  have hcoe : (pHalf : ℝ) = 1 / 2 := rfl
  have h1m : (1 - (pHalf : ℝ)) = 2⁻¹ := by norm_num [hcoe]
  rw [integrable_geometricMeasure_iff hp]
  refine (real_hasSum_orderedBell_geometric s).summable.congr fun l ↦ ?_
  rw [Real.norm_eq_abs, abs_pow, Nat.abs_cast, h1m, hcoe, one_div, inv_pow]
  ring

/-- Probabilistic Geometric-moment representation of classical Fubini (ordered Bell) numbers:
$\mathcal{F}_s = \mathbb{E}[Y^s]$ for $Y \sim \mathrm{Geometric}(1/2)$. -/
theorem orderedBell_eq_integral_geometricMeasure (s : ℕ) :
    (Nat.orderedBell s : ℝ) =
      ∫ l : ℕ, (l : ℝ) ^ s ∂(ProbabilityTheory.geometricMeasure ⟨1 / 2, by norm_num⟩) := by
  let pHalf : unitInterval := ⟨1 / 2, by norm_num⟩
  have hp : pHalf ≠ 0 := by
    intro h
    have := congrArg Subtype.val h
    norm_num [pHalf] at this
  have hcoe : (pHalf : ℝ) = 1 / 2 := rfl
  have h1m : (1 - (pHalf : ℝ)) = 2⁻¹ := by norm_num [hcoe]
  rw [integral_geometricMeasure hp]
  refine (real_hasSum_orderedBell_geometric s).tsum_eq.symm.trans ?_
  refine tsum_congr fun l ↦ ?_
  rw [smul_eq_mul, h1m, hcoe, one_div, inv_pow]
  ring

/-- Double-series Dobiński representation of mixed Fubini numbers (`eq-MF-Dobinski-double`):
$\mathcal{MF}_{n,m} = \frac{1}{2} \sum_{j=m}^n \binom{n}{j} \genfrac{\{}{\}}{0pt}{}{j}{m}
\sum_{\ell=0}^\infty \frac{\ell^{n-j}}{2^\ell}$. -/
theorem mixedFubini_eq_dobinski_double (n m : ℕ) :
    (mixedFubini n m : ℝ) =
      (1 / 2 : ℝ) * ∑ j ∈ Finset.Icc m n,
        (n.choose j : ℝ) * (j.stirlingSecond m : ℝ) *
          ∑' l : ℕ, (l : ℝ) ^ (n - j) / (2 : ℝ) ^ l := by
  have hnat : mixedFubini n m =
      ∑ j ∈ Finset.Icc m n, n.choose j * j.stirlingSecond m * Nat.orderedBell (n - j) := by
    by_cases hmn : m ≤ n
    · rw [mixedFubini_eq_sum_choose_stirlingSecond_orderedBell]
      have hsp : Finset.range (n + 1) = Finset.range m ∪ Finset.Icc m n := by
        ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
      have hdj : Disjoint (Finset.range m) (Finset.Icc m n) :=
        Finset.disjoint_left.mpr fun j h1 h2 ↦ by
          simp only [Finset.mem_range, Finset.mem_Icc] at h1 h2; omega
      rw [hsp, Finset.sum_union hdj, add_eq_right]
      exact Finset.sum_eq_zero fun j hj ↦ by
        rw [Nat.stirlingSecond_eq_zero_of_lt (Finset.mem_range.mp hj), mul_zero, zero_mul]
    · have hlt : n < m := Nat.lt_of_not_ge hmn
      rw [mixedFubini_eq_zero_of_lt hlt, Finset.Icc_eq_empty (by omega), Finset.sum_empty]
  rw [hnat, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hob : (Nat.orderedBell (n - j) : ℝ) =
      (1 / 2 : ℝ) * ∑' l : ℕ, (l : ℝ) ^ (n - j) / (2 : ℝ) ^ l := by
    rw [← tsum_mul_left, (real_hasSum_orderedBell_geometric (n - j)).tsum_eq]
  push_cast
  rw [hob]
  ring

/-- `Geometric(1/2)` moment-sum form of `mixedFubini_eq_dobinski_double`. -/
theorem mixedFubini_eq_sum_Icc_integral_geometricMeasure (n m : ℕ) :
    (mixedFubini n m : ℝ) =
      ∑ j ∈ Finset.Icc m n, (n.choose j : ℝ) * (j.stirlingSecond m : ℝ) *
        ∫ l : ℕ, (l : ℝ) ^ (n - j) ∂(ProbabilityTheory.geometricMeasure ⟨1 / 2, by norm_num⟩) := by
  rw [mixedFubini_eq_dobinski_double, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hob : (1 / 2 : ℝ) * ∑' l : ℕ, (l : ℝ) ^ (n - j) / (2 : ℝ) ^ l =
      ∫ l : ℕ, (l : ℝ) ^ (n - j) ∂(ProbabilityTheory.geometricMeasure ⟨1 / 2, by norm_num⟩) := by
    rw [← orderedBell_eq_integral_geometricMeasure (n - j), ← tsum_mul_left,
      (real_hasSum_orderedBell_geometric (n - j)).tsum_eq]
  rw [mul_left_comm, hob]

/-- Integrability of the mixed Fubini geometric integrand against `geometricMeasure (1/2)`. -/
theorem integrable_mixedFubini_geometricMeasure (n m : ℕ) :
    Integrable
      (fun l : ℕ ↦ ∑ j ∈ Finset.Icc m n,
        (n.choose j : ℝ) * (j.stirlingSecond m : ℝ) * (l : ℝ) ^ (n - j))
      (ProbabilityTheory.geometricMeasure ⟨1 / 2, by norm_num⟩) :=
  integrable_finsetSum (Finset.Icc m n) fun j _ ↦
    (integrable_pow_geometricMeasure_half (n - j)).const_mul _

/-- Single-integral `Geometric(1/2)` representation of `mixedFubini n m`. -/
theorem mixedFubini_eq_integral_geometricMeasure (n m : ℕ) :
    (mixedFubini n m : ℝ) =
      ∫ l : ℕ,
        (∑ j ∈ Finset.Icc m n, (n.choose j : ℝ) * (j.stirlingSecond m : ℝ) * (l : ℝ) ^ (n - j))
        ∂(ProbabilityTheory.geometricMeasure ⟨1 / 2, by norm_num⟩) := by
  rw [integral_finsetSum _ (fun j _ ↦ (integrable_pow_geometricMeasure_half (n - j)).const_mul _),
    mixedFubini_eq_sum_Icc_integral_geometricMeasure]
  refine Finset.sum_congr rfl fun j _ ↦ (integral_const_mul _ _).symm

/-! ### 4. Total mixed Bell Poisson erratum and product-measure sharp repair -/

/-- Exact value of the series in `eq-TB-Poisson`:
$e^{-1} \sum_{r=0}^{\infty} \frac{r^n (2^r - 1)}{r!} = e \, \mathcal{GB}_n^{(2)} - B_n$. -/
theorem real_hasSum_pow_mul_two_pow_sub_one_div_factorial (n : ℕ) :
    HasSum
      (fun r : ℕ ↦ (Real.exp 1)⁻¹ * ((r : ℝ) ^ n * ((2 : ℝ) ^ r - 1) / (r.factorial : ℝ)))
      (Real.exp 1 * (generalMixedBell n 2 : ℝ) - (n.bell : ℝ)) := by
  have h2 : HasSum
      (fun r : ℕ ↦ (Real.exp 1)⁻¹ * ((r : ℝ) ^ n * (2 : ℝ) ^ r / (r.factorial : ℝ)))
      (Real.exp 1 * (generalMixedBell n 2 : ℝ)) := by
    have h := (generalMixedBell_eq_dobinski n 2).mul_left (Real.exp 1)
    refine h.congr_fun fun r ↦ ?_
    have hexp : Real.exp 1 * Real.exp (-((2 : ℕ) : ℝ)) = (Real.exp 1)⁻¹ := by
      rw [← Real.exp_add, ← Real.exp_neg]
      congr 1
      norm_num
    rw [← mul_assoc, hexp]
    norm_num
  have h1 : HasSum
      (fun r : ℕ ↦ (Real.exp 1)⁻¹ * ((r : ℝ) ^ n / (r.factorial : ℝ)))
      (n.bell : ℝ) := by
    simpa [generalMixedBell_one_right, Real.exp_neg] using generalMixedBell_eq_dobinski n 1
  refine (h2.sub h1).congr_fun fun r ↦ by ring

/-- Integrability of $r \mapsto r^n (2^r - 1)$ with respect to `poissonMeasure 1`. -/
theorem integrable_pow_mul_two_pow_sub_one_poissonMeasure (n : ℕ) :
    Integrable (fun r : ℕ ↦ (r : ℝ) ^ n * ((2 : ℝ) ^ r - 1))
      (ProbabilityTheory.poissonMeasure 1) := by
  rw [integrable_poissonMeasure_iff]
  refine (real_hasSum_pow_mul_two_pow_sub_one_div_factorial n).summable.congr fun r ↦ ?_
  have hnonneg : 0 ≤ (r : ℝ) ^ n * ((2 : ℝ) ^ r - 1) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr (one_le_pow₀ (by norm_num)))
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg, NNReal.coe_one, Real.exp_neg, one_pow, mul_one]
  ring

/-- Exact evaluation of the Poisson expectation in `eq-TB-Poisson`:
$\mathbb{E}[X^n (2^X - 1)] = e \, \mathcal{GB}_n^{(2)} - B_n$ for $X \sim \mathrm{Poisson}(1)$. -/
theorem integral_pow_mul_two_pow_sub_one_poissonMeasure (n : ℕ) :
    ∫ r : ℕ, (r : ℝ) ^ n * ((2 : ℝ) ^ r - 1) ∂(ProbabilityTheory.poissonMeasure 1) =
      Real.exp 1 * (generalMixedBell n 2 : ℝ) - (n.bell : ℝ) := by
  rw [integral_poissonMeasure, ← (real_hasSum_pow_mul_two_pow_sub_one_div_factorial n).tsum_eq]
  refine tsum_congr fun r ↦ ?_
  rw [smul_eq_mul, NNReal.coe_one, Real.exp_neg, one_pow, mul_one]
  ring

/-- Disproof of `eq-TB-Poisson` at `n = 0, 1, 2`:
$\mathcal{TB}_0 = 0 < e - 1$, $\mathcal{TB}_1 = 0 < 2e - 1$, and $\mathcal{TB}_2 = 2 < 6e - 2$. -/
theorem totalMixedBell_poisson_rhs_ne :
    ((totalMixedBell 0 : ℝ) = 0 ∧
      (totalMixedBell 0 : ℝ) <
        ∫ r : ℕ, (r : ℝ) ^ 0 * ((2 : ℝ) ^ r - 1) ∂(ProbabilityTheory.poissonMeasure 1) ∧
      (totalMixedBell 0 : ℝ) ≠
        ∫ r : ℕ, (r : ℝ) ^ 0 * ((2 : ℝ) ^ r - 1) ∂(ProbabilityTheory.poissonMeasure 1) ∧
      (totalMixedBell 0 : ℝ) ≠
        (Real.exp 1)⁻¹ * ∑' r : ℕ, (r : ℝ) ^ 0 * ((2 : ℝ) ^ r - 1) / (r.factorial : ℝ)) ∧
    ((totalMixedBell 1 : ℝ) = 0 ∧
      (totalMixedBell 1 : ℝ) <
        ∫ r : ℕ, (r : ℝ) ^ 1 * ((2 : ℝ) ^ r - 1) ∂(ProbabilityTheory.poissonMeasure 1) ∧
      (totalMixedBell 1 : ℝ) ≠
        ∫ r : ℕ, (r : ℝ) ^ 1 * ((2 : ℝ) ^ r - 1) ∂(ProbabilityTheory.poissonMeasure 1) ∧
      (totalMixedBell 1 : ℝ) ≠
        (Real.exp 1)⁻¹ * ∑' r : ℕ, (r : ℝ) ^ 1 * ((2 : ℝ) ^ r - 1) / (r.factorial : ℝ)) ∧
    ((totalMixedBell 2 : ℝ) = 2 ∧
      (totalMixedBell 2 : ℝ) <
        ∫ r : ℕ, (r : ℝ) ^ 2 * ((2 : ℝ) ^ r - 1) ∂(ProbabilityTheory.poissonMeasure 1) ∧
      (totalMixedBell 2 : ℝ) ≠
        ∫ r : ℕ, (r : ℝ) ^ 2 * ((2 : ℝ) ^ r - 1) ∂(ProbabilityTheory.poissonMeasure 1) ∧
      (totalMixedBell 2 : ℝ) ≠
        (Real.exp 1)⁻¹ * ∑' r : ℕ, (r : ℝ) ^ 2 * ((2 : ℝ) ^ r - 1) / (r.factorial : ℝ)) := by
  have he2 : 2 < Real.exp 1 := Real.exp_one_gt_two
  have htsum : ∀ n : ℕ,
      (Real.exp 1)⁻¹ * ∑' r : ℕ, (r : ℝ) ^ n * ((2 : ℝ) ^ r - 1) / (r.factorial : ℝ) =
        Real.exp 1 * (generalMixedBell n 2 : ℝ) - (n.bell : ℝ) := fun n ↦ by
    rw [← tsum_mul_left]
    exact (real_hasSum_pow_mul_two_pow_sub_one_div_factorial n).tsum_eq
  have hgb0 : generalMixedBell 0 2 = 1 := generalMixedBell_zero_left 2
  have hgb1 : generalMixedBell 1 2 = 2 := generalMixedBell_one_left 2
  have hgb2 : generalMixedBell 2 2 = 6 := by decide
  have hb0 : (0 : ℕ).bell = 1 := by rw [Nat.bell_eq_sum_stirlingSecond]; decide
  have hb1 : (1 : ℕ).bell = 1 := by rw [Nat.bell_eq_sum_stirlingSecond]; decide
  have hb2 : (2 : ℕ).bell = 2 := by rw [Nat.bell_eq_sum_stirlingSecond]; decide
  have htb2 : totalMixedBell 2 = 2 := totalMixedBell_table3_initial.2.2.1
  refine ⟨?_, ?_, ?_⟩
  · rw [integral_pow_mul_two_pow_sub_one_poissonMeasure 0, htsum 0, hgb0, hb0, totalMixedBell_zero]
    push_cast
    exact ⟨by norm_num, by linarith, ne_of_lt (by linarith), ne_of_lt (by linarith)⟩
  · rw [integral_pow_mul_two_pow_sub_one_poissonMeasure 1, htsum 1, hgb1, hb1, totalMixedBell_one]
    push_cast
    exact ⟨by norm_num, by linarith, ne_of_lt (by linarith), ne_of_lt (by linarith)⟩
  · rw [integral_pow_mul_two_pow_sub_one_poissonMeasure 2, htsum 2, hgb2, hb2, htb2]
    push_cast
    exact ⟨by norm_num, by linarith, ne_of_lt (by linarith), ne_of_lt (by linarith)⟩

/-- Integrability of `(p.1 + p.2) ^ n - p.1 ^ n - p.2 ^ n` against the product law
`(poissonMeasure 1).prod (geometricMeasure ⟨1 / 2, by norm_num⟩)`. -/
theorem integrable_add_pow_sub_poisson_prod_geometric (n : ℕ) :
    Integrable (fun p : ℕ × ℕ ↦ (p.1 + p.2 : ℝ) ^ n - (p.1 : ℝ) ^ n - (p.2 : ℝ) ^ n)
      ((ProbabilityTheory.poissonMeasure 1).prod
        (ProbabilityTheory.geometricMeasure ⟨1 / 2, by norm_num⟩)) := by
  let μ := ProbabilityTheory.poissonMeasure 1
  let ν := ProbabilityTheory.geometricMeasure ⟨1 / 2, by norm_num⟩
  have hadd : Integrable (fun p : ℕ × ℕ ↦ (p.1 + p.2 : ℝ) ^ n) (μ.prod ν) := by
    have hsum : Integrable
        (fun p : ℕ × ℕ ↦ ∑ j ∈ Finset.range (n + 1),
          (n.choose j : ℝ) * ((p.1 : ℝ) ^ (n - j) * (p.2 : ℝ) ^ j))
        (μ.prod ν) :=
      integrable_finsetSum (Finset.range (n + 1)) fun j _ ↦
        ((integrable_pow_poissonMeasure 1 (n - j)).mul_prod
          (integrable_pow_geometricMeasure_half j)).const_mul _
    refine hsum.congr (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only
    rw [add_comm (p.1 : ℝ) (p.2 : ℝ), add_pow]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have h1 : Integrable (fun p : ℕ × ℕ ↦ (p.1 : ℝ) ^ n) (μ.prod ν) :=
    (integrable_pow_poissonMeasure 1 n).comp_fst ν
  have h2 : Integrable (fun p : ℕ × ℕ ↦ (p.2 : ℝ) ^ n) (μ.prod ν) :=
    (integrable_pow_geometricMeasure_half n).comp_snd μ
  exact (hadd.sub h1).sub h2

/-- Sharp probabilistic repair of `eq-TB-Poisson`: for $n \ge 1$, independent
$X \sim \mathrm{Poisson}(1)$ and $Y \sim \mathrm{Geometric}(1/2)$ satisfy
$\mathcal{TB}_n = \mathbb{E}\bigl[(X + Y)^n - X^n - Y^n\bigr]$. -/
theorem totalMixedBell_eq_integral_poisson_prod_geometric {n : ℕ} (hn : 1 ≤ n) :
    (totalMixedBell n : ℝ) =
      ∫ p : ℕ × ℕ, ((p.1 + p.2 : ℝ) ^ n - (p.1 : ℝ) ^ n - (p.2 : ℝ) ^ n)
        ∂((ProbabilityTheory.poissonMeasure 1).prod
          (ProbabilityTheory.geometricMeasure ⟨1 / 2, by norm_num⟩)) := by
  let μ := ProbabilityTheory.poissonMeasure 1
  let ν := ProbabilityTheory.geometricMeasure ⟨1 / 2, by norm_num⟩
  have hdecomp :
      (fun p : ℕ × ℕ ↦ (p.1 + p.2 : ℝ) ^ n - (p.1 : ℝ) ^ n - (p.2 : ℝ) ^ n) =
        fun p : ℕ × ℕ ↦
          ∑ j ∈ Finset.Ico 1 n, (n.choose j : ℝ) * ((p.1 : ℝ) ^ (n - j) * (p.2 : ℝ) ^ j) := by
    ext p
    have hsp : Finset.range (n + 1) = insert 0 (Finset.Ico 1 n ∪ {n}) := by
      ext j
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_Ico,
        Finset.mem_singleton]
      omega
    have h0mem : (0 : ℕ) ∉ Finset.Ico 1 n ∪ {n} := by
      simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton]
      omega
    have hdj : Disjoint (Finset.Ico 1 n) {n} :=
      Finset.disjoint_right.mpr fun j hj ↦ by
        simp only [Finset.mem_singleton] at hj
        simp only [hj, Finset.mem_Ico]
        omega
    rw [add_comm (p.1 : ℝ) (p.2 : ℝ), add_pow, hsp, Finset.sum_insert h0mem, Finset.sum_union hdj,
      Finset.sum_singleton]
    simp only [Nat.choose_zero_right, Nat.cast_one, tsub_zero, pow_zero, one_mul, mul_one,
      Nat.choose_self, Nat.sub_self]
    have hmid : ∑ j ∈ Finset.Ico 1 n, (p.2 : ℝ) ^ j * (p.1 : ℝ) ^ (n - j) * (n.choose j : ℝ) =
        ∑ j ∈ Finset.Ico 1 n, (n.choose j : ℝ) * ((p.1 : ℝ) ^ (n - j) * (p.2 : ℝ) ^ j) :=
      Finset.sum_congr rfl fun j _ ↦ by ring
    linarith [hmid]
  rw [hdecomp, integral_finsetSum _ (fun j _ ↦
    ((integrable_pow_poissonMeasure 1 (n - j)).mul_prod
      (integrable_pow_geometricMeasure_half j)).const_mul _)]
  rw [totalMixedBell_eq_sum_Ico_orderedBell_mul_bell, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul,
    integral_prod_mul (fun x : ℕ ↦ (x : ℝ) ^ (n - j)) (fun y : ℕ ↦ (y : ℝ) ^ j),
    ← bell_eq_integral_poissonMeasure (n - j), ← orderedBell_eq_integral_geometricMeasure j]
  push_cast
  ring

end Papers.arxiv_2608_30097

end
