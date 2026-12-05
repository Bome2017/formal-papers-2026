module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pawan Singh Mehta, Biswajyoti Saha,
   "Ramaswami Type translation formulae for the polylogarithm functions", arXiv:2601.02921,
   https://arxiv.org/abs/2601.02921, DOI: https://doi.org/10.1007/s11139-026-01436-z. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_02921.Defs
public import PaperLib.Analysis.SpecialFunctions.ComplexPolylog
public import PaperLib.NumberTheory.LSeries.DirichletEta.Basic
public import PaperLib.NumberTheory.BernoulliPolynomial.HyperbolicGenerating

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.LSeries.Linearity

/-!
# Tangent Numbers and Analytic Continuation of Root-of-Unity Polylogarithms

This module establishes foundational results on the classical tangent numbers $T_n$ and the
analytic continuation of the polylogarithm $\mathrm{Li}_z(s)$ at roots of unity under standard
Lean axioms:

* Formal ODE $\frac{d}{dX}\mathcal{B}_{\mathrm{resc}}(X) = \mathcal{B}_{\mathrm{resc}}(X)^2 - 1$
  in $\mathbb{Q}\llbracket X \rrbracket$, the nonlinear convolution recurrence for $T_n$,
  integrality (`tangentNumberRat_den_eq_one`, `cast_tangentNumber`), positivity
  (`tangentNumber_pos`), explicit values $T_1 = 1$, $T_2 = 2$, $T_3 = 16$, $T_4 = 272$, and the
  Taylor series expansion $\tan x = \sum_{m=0}^{\infty} T_{m+1} x^{2m+1} / (2m+1)!$ on
  $(-\pi/2, \pi/2)$.
* Entire extension of $\mathrm{Li}_z(s)$ via Hurwitz zeta differences for primitive $q$-th roots
  of unity $z$ with $q \ge 2$, agreement of `polylogMeromorphic s z` with `Complex.polylog s z`
  for $\mathrm{Re}(s) > 1$, the identification $\mathrm{Li}_{-1}(s) = -\eta(s) =
  (2^{1-s} - 1)\zeta(s)$, and special values at $s = 0$ and $-n$ ($n \ge 1$).

## Main declarations

- `Papers.arxiv_2601_02921.derivative_rescaledBernoulli`: formal differential equation for
  `PowerSeries.rescaledBernoulli ℚ`.
- `Papers.arxiv_2601_02921.tangentNumberRat_conv_rec`,
  `Papers.arxiv_2601_02921.tangentNumber_conv_rec`: nonlinear convolution recurrences.
- `Papers.arxiv_2601_02921.exists_intCast_eq_tangentNumberRat`,
  `Papers.arxiv_2601_02921.tangentNumberRat_den_eq_one`,
  `Papers.arxiv_2601_02921.cast_tangentNumber`, `Papers.arxiv_2601_02921.tangentNumber_pos`:
  integrality and positivity of tangent numbers.
- `Papers.arxiv_2601_02921.hasSum_tangentNumber_tan`,
  `Papers.arxiv_2601_02921.tsum_tangentNumber_tan`: Taylor series for `Real.tan` on
  $|x| < \pi / 2$.
- `Papers.arxiv_2601_02921.hasEntireExtension_pow_of_isPrimitiveRoot`,
  `Papers.arxiv_2601_02921.differentiable_polylogMeromorphic`,
  `Papers.arxiv_2601_02921.polylogMeromorphic_eq_polylog`: entire continuation of
  $\mathrm{Li}_z(s)$ at primitive roots of unity.
- `Papers.arxiv_2601_02921.polylogMeromorphic_neg_one_eq_neg_dirichletEta`,
  `Papers.arxiv_2601_02921.polylog_neg_one_eq_zeta`,
  `Papers.arxiv_2601_02921.polylogMeromorphic_neg_one_eq_zeta`,
  `Papers.arxiv_2601_02921.polylogMeromorphic_zero_neg_one`,
  `Papers.arxiv_2601_02921.polylogMeromorphic_neg_nat_neg_one`: identities and special values at
  $z = -1$.

## Source correspondence

- `Ramaswami-type-submission.tex` (`arXiv:2601.02921`):
  - Root-of-unity continuation of $\mathrm{Li}_z(s)$ (lines 133–141):
    `polylog_eq_LSeries`, `polylog_one_eq_riemannZeta`,
    `hasEntireExtension_pow_of_isPrimitiveRoot`, `differentiable_polylogMeromorphic`,
    `polylogMeromorphic_eq_polylog`
  - Tangent numbers, integrality, and $\tan x$ Taylor series (lines 154–165, 705–709):
    `derivative_rescaledBernoulli`, `tangentNumberRat_one`, `tangentNumberRat_conv_rec`,
    `exists_intCast_eq_tangentNumberRat`, `tangentNumberRat_den_eq_one`, `cast_tangentNumber`,
    `tangentNumber_conv_rec`, `tangentNumber_pos`, `tangentNumber_one`, `tangentNumber_two`,
    `tangentNumber_three`, `tangentNumber_four`, `hasSum_tangentNumber_tan`,
    `tsum_tangentNumber_tan`
  - Relation between $\mathrm{Li}_{-1}(s)$ and $\zeta(s)$ and special values
    (, lines 576–588): `polylogMeromorphic_neg_one_eq_neg_dirichletEta`,
    `polylog_neg_one_eq_zeta`, `polylogMeromorphic_neg_one_eq_zeta`,
    `polylogMeromorphic_zero_neg_one`, `polylogMeromorphic_neg_nat_neg_one`

## Formalization Notes

None.
-/

public section

open Filter Finset PaperLib.DirichletEta
open scoped BigOperators Nat Topology

namespace Papers.arxiv_2601_02921

/-! ### Tangent Numbers: Formal ODE, Convolution Recurrence, Integrality, and Positivity -/

private lemma derivative_cosh_rat :
    PowerSeries.derivative (PowerSeries.cosh ℚ) = PowerSeries.sinh ℚ := by
  ext n
  rw [PowerSeries.coeff_derivative]
  rcases Nat.even_or_odd n with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [(by omega : j + j + 1 = 2 * j + 1), PowerSeries.coeff_cosh_two_mul_add_one,
      (by omega : j + j = 2 * j), PowerSeries.coeff_sinh_two_mul, zero_mul]
  · rw [(by omega : 2 * j + 1 + 1 = 2 * (j + 1)), PowerSeries.coeff_cosh_two_mul,
      PowerSeries.coeff_sinh_two_mul_add_one]
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
    have hfac : ((2 * (j + 1))! : ℚ) =
        ((2 * j + 1 + 1 : ℕ) : ℚ) * ((2 * j + 1)! : ℚ) := by
      exact_mod_cast Nat.factorial_succ (2 * j + 1)
    have hne : ((2 * j + 1)! : ℚ) ≠ 0 := mod_cast Nat.factorial_ne_zero (2 * j + 1)
    have hne2 : ((2 * j + 1 + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    rw [hfac]
    field_simp [hne, hne2]
    push_cast
    ring

private lemma derivative_sinh_rat :
    PowerSeries.derivative (PowerSeries.sinh ℚ) = PowerSeries.cosh ℚ := by
  ext n
  rw [PowerSeries.coeff_derivative]
  rcases Nat.even_or_odd n with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [(by omega : j + j + 1 = 2 * j + 1), PowerSeries.coeff_sinh_two_mul_add_one,
      (by omega : j + j = 2 * j), PowerSeries.coeff_cosh_two_mul]
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
    have hfac : ((2 * j + 1)! : ℚ) = ((2 * j + 1 : ℕ) : ℚ) * ((2 * j)! : ℚ) := by
      exact_mod_cast Nat.factorial_succ (2 * j)
    have hne : ((2 * j)! : ℚ) ≠ 0 := mod_cast Nat.factorial_ne_zero (2 * j)
    have hne2 : ((2 * j + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    rw [hfac]
    field_simp [hne, hne2]
    push_cast
    ring
  · rw [(by omega : 2 * j + 1 + 1 = 2 * (j + 1)), PowerSeries.coeff_sinh_two_mul,
      PowerSeries.coeff_cosh_two_mul_add_one, zero_mul]

/-- The formal rescaled Bernoulli power series satisfies the Riccati differential equation
$R' = R^2 - 1$ in $\mathbb{Q}\llbracket X \rrbracket$. -/
theorem derivative_rescaledBernoulli :
    PowerSeries.derivative (PowerSeries.rescaledBernoulli ℚ) =
      PowerSeries.rescaledBernoulli ℚ ^ 2 - 1 := by
  set C := PowerSeries.cosh ℚ
  set S := PowerSeries.sinh ℚ
  set R := PowerSeries.rescaledBernoulli ℚ
  have hCR : C * R = -S := PowerSeries.cosh_mul_rescaledBernoulli ℚ
  have hEC : PowerSeries.euler ℚ * C = 1 := PowerSeries.euler_mul_cosh ℚ
  have hd : PowerSeries.derivative (C * R) = PowerSeries.derivative (-S) :=
    congrArg PowerSeries.derivative hCR
  rw [Derivation.leibniz, map_neg, derivative_cosh_rat, derivative_sinh_rat,
    smul_eq_mul, smul_eq_mul] at hd
  have hC2 : C ^ 2 * PowerSeries.derivative R = C ^ 2 * (R ^ 2 - 1) := by
    linear_combination C * hd - C * R * hCR
  have hmul := congrArg (PowerSeries.euler ℚ ^ 2 * ·) hC2
  simpa only [← mul_assoc, ← mul_pow, hEC, one_pow, one_mul] using hmul

/-- Odd-degree coefficient extraction from `PowerSeries.rescaledBernoulli ℚ` in terms of
`tangentNumberRat`: $[X^{2m+1}]\mathcal{B}_{\mathrm{resc}}(X) =
(-1)^{m+1} T_{m+1} / (2m+1)!$. -/
theorem coeff_two_mul_add_one_rescaledBernoulli (m : ℕ) :
    PowerSeries.coeff (2 * m + 1) (PowerSeries.rescaledBernoulli ℚ) =
      (-1 : ℚ) ^ (m + 1) * tangentNumberRat (m + 1) / ((2 * m + 1)! : ℚ) := by
  rw [PowerSeries.coeff_rescaledBernoulli_two_mul_add_one, tangentNumberRat_of_one_le (by omega)]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  have h2 : (2 : ℚ) ^ (2 * (m + 1)) = (4 : ℚ) ^ (m + 1) := by rw [pow_mul]; norm_num
  have h4 : (4 : ℚ) ^ (m + 1) * (1 - (4 : ℚ) ^ (m + 1)) =
      (4 : ℚ) ^ (m + 1) - (16 : ℚ) ^ (m + 1) := by
    rw [mul_sub, mul_one, ← mul_pow]; norm_num
  have hsign : (-1 : ℚ) ^ (m + 1) * (-1 : ℚ) ^ (m + 1) = 1 := by
    rw [← mul_pow]; norm_num
  have hfac : ((2 * m + 2)! : ℚ) = (2 * ((m + 1 : ℕ) : ℚ)) * ((2 * m + 1)! : ℚ) := by
    rw [show 2 * m + 2 = (2 * m + 1) + 1 by omega, Nat.factorial_succ]
    push_cast
    ring
  have hm1 : (2 * ((m + 1 : ℕ) : ℚ)) ≠ 0 := by positivity
  have hfn : ((2 * m + 1)! : ℚ) ≠ 0 := by positivity
  rw [h2, hfac, show 2 * (m + 1) = 2 * m + 2 by omega]
  have h4' : (-1 : ℚ) ^ (m + 1) * ((-1 : ℚ) ^ (m + 1) * (4 : ℚ) ^ (m + 1) *
      (1 - (4 : ℚ) ^ (m + 1))) =
      (4 : ℚ) ^ (m + 1) - (16 : ℚ) ^ (m + 1) := by
    calc
      (-1 : ℚ) ^ (m + 1) * ((-1 : ℚ) ^ (m + 1) * (4 : ℚ) ^ (m + 1) *
          (1 - (4 : ℚ) ^ (m + 1)))
          = ((-1 : ℚ) ^ (m + 1) * (-1 : ℚ) ^ (m + 1)) *
              ((4 : ℚ) ^ (m + 1) * (1 - (4 : ℚ) ^ (m + 1))) := by ring
      _ = (4 : ℚ) ^ (m + 1) - (16 : ℚ) ^ (m + 1) := by rw [hsign, one_mul, h4]
  have hleft : (-1 : ℚ) ^ (m + 1) * ((-1 : ℚ) ^ (m + 1) * (4 : ℚ) ^ (m + 1) *
      (1 - (4 : ℚ) ^ (m + 1)) * _root_.bernoulli (2 * m + 2) /
      (2 * ((m + 1 : ℕ) : ℚ))) / ((2 * m + 1)! : ℚ) =
      _root_.bernoulli (2 * m + 2) * ((4 : ℚ) ^ (m + 1) - (16 : ℚ) ^ (m + 1)) /
        (2 * ((m + 1 : ℕ) : ℚ) * ((2 * m + 1)! : ℚ)) := by
    calc
      (-1 : ℚ) ^ (m + 1) * ((-1 : ℚ) ^ (m + 1) * (4 : ℚ) ^ (m + 1) *
          (1 - (4 : ℚ) ^ (m + 1)) * _root_.bernoulli (2 * m + 2) /
          (2 * ((m + 1 : ℕ) : ℚ))) / ((2 * m + 1)! : ℚ)
          = ((-1 : ℚ) ^ (m + 1) * ((-1 : ℚ) ^ (m + 1) * (4 : ℚ) ^ (m + 1) *
              (1 - (4 : ℚ) ^ (m + 1)))) * _root_.bernoulli (2 * m + 2) /
              (2 * ((m + 1 : ℕ) : ℚ) * ((2 * m + 1)! : ℚ)) := by
            field_simp [hm1, hfn]
      _ = _root_.bernoulli (2 * m + 2) * ((4 : ℚ) ^ (m + 1) - (16 : ℚ) ^ (m + 1)) /
            (2 * ((m + 1 : ℕ) : ℚ) * ((2 * m + 1)! : ℚ)) := by
          rw [h4']
          ring
  exact hleft.symm

/-- Base value of the rational tangent number sequence: $T_1 = 1$. -/
theorem tangentNumberRat_one : tangentNumberRat 1 = 1 := by
  rw [tangentNumberRat_of_one_le le_rfl]
  norm_num [_root_.bernoulli_two]

private lemma choose_cast_eq_factorial_div_rat {n k : ℕ} (h : k ≤ n) :
    (n.choose k : ℚ) = (n ! : ℚ) / ((k ! : ℚ) * ((n - k)! : ℚ)) := by
  have hk : (k ! : ℚ) ≠ 0 := by positivity
  have hnk : ((n - k)! : ℚ) ≠ 0 := by positivity
  field_simp [hk, hnk]
  exact_mod_cast Nat.choose_mul_factorial_mul_factorial h

private lemma sum_range_two_mul_add_one_eq_of_even_zero {M : Type*} [AddCommMonoid M]
    (g : ℕ → M) (heven : ∀ j : ℕ, g (2 * j) = 0) (m : ℕ) :
    (∑ k ∈ Finset.range (2 * m + 1), g k) = ∑ j ∈ Finset.range m, g (2 * j + 1) := by
  induction m with
  | zero => simp [heven 0]
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by omega,
      Finset.sum_range_succ _ (2 * m + 1 + 1), Finset.sum_range_succ _ (2 * m + 1), ih,
      show 2 * m + 1 + 1 = 2 * (m + 1) by omega, heven (m + 1), add_zero,
      Finset.sum_range_succ _ m]

/-- Nonlinear convolution recurrence for rational tangent numbers ($n \ge 2$):
$T_n = \sum_{i=1}^{n-1} \binom{2n-2}{2i-1} T_i T_{n-i}$. -/
theorem tangentNumberRat_conv_rec {n : ℕ} (hn : 2 ≤ n) :
    tangentNumberRat n =
      ∑ i ∈ Finset.Icc 1 (n - 1),
        ((2 * n - 2).choose (2 * i - 1) : ℚ) * tangentNumberRat i * tangentNumberRat (n - i) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  have hc := congrArg (PowerSeries.coeff (2 * m)) derivative_rescaledBernoulli
  rw [PowerSeries.coeff_derivative, show 2 * m + 1 = 2 * m + 1 by rfl,
    coeff_two_mul_add_one_rescaledBernoulli, map_sub, sq, PowerSeries.coeff_mul,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk, PowerSeries.coeff_one,
    ite_eq_right (by omega : 2 * m ≠ 0), sub_zero] at hc
  rw [sum_range_two_mul_add_one_eq_of_even_zero
    (fun k ↦ PowerSeries.coeff k (PowerSeries.rescaledBernoulli ℚ) *
      PowerSeries.coeff (2 * m - k) (PowerSeries.rescaledBernoulli ℚ))
    (fun j ↦ by rw [PowerSeries.coeff_rescaledBernoulli_two_mul, zero_mul]) m] at hc
  have hfac2m : ((2 * m + 1)! : ℚ) = ((2 * m + 1 : ℕ) : ℚ) * ((2 * m)! : ℚ) := by
    exact_mod_cast Nat.factorial_succ (2 * m)
  have hlhs : (-1 : ℚ) ^ (m + 1) * tangentNumberRat (m + 1) / ((2 * m + 1)! : ℚ) *
      (((2 * m : ℕ) : ℚ) + 1) =
      (-1 : ℚ) ^ (m + 1) * tangentNumberRat (m + 1) / ((2 * m)! : ℚ) := by
    have h2m : ((2 * m)! : ℚ) ≠ 0 := by positivity
    have h2m1 : (((2 * m : ℕ) : ℚ) + 1) ≠ 0 := by positivity
    rw [hfac2m]
    push_cast
    field_simp [h2m, h2m1]
  rw [hlhs] at hc
  have hscale := congrArg (((-1 : ℚ) ^ (m + 1) * ((2 * m)! : ℚ)) * ·) hc
  have hleft : (-1 : ℚ) ^ (m + 1) * ((2 * m)! : ℚ) *
      ((-1 : ℚ) ^ (m + 1) * tangentNumberRat (m + 1) / ((2 * m)! : ℚ)) =
      tangentNumberRat (m + 1) := by
    have hsign : (-1 : ℚ) ^ (m + 1) * (-1 : ℚ) ^ (m + 1) = 1 := by
      rw [← mul_pow]; norm_num
    have h2m : ((2 * m)! : ℚ) ≠ 0 := by positivity
    field_simp [h2m]
    linear_combination tangentNumberRat (m + 1) * hsign
  rw [hleft, Finset.mul_sum] at hscale
  rw [hscale, show m + 1 - 1 = m by omega, show 2 * (m + 1) - 2 = 2 * m by omega]
  have hIcc : ∑ i ∈ Finset.Icc 1 m,
      ((2 * m).choose (2 * i - 1) : ℚ) * tangentNumberRat i * tangentNumberRat (m + 1 - i) =
      ∑ j ∈ Finset.range m,
        ((2 * m).choose (2 * j + 1) : ℚ) *
          tangentNumberRat (j + 1) * tangentNumberRat (m - j) := by
    refine Finset.sum_bij (fun i _ ↦ i - 1) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_Icc, Finset.mem_range] at hi ⊢
      omega
    · intro i₁ hi₁ i₂ hi₂ h
      simp only [Finset.mem_Icc] at hi₁ hi₂
      omega
    · intro j hj
      simp only [Finset.mem_range] at hj
      exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro i hi
      simp only [Finset.mem_Icc] at hi
      rw [show 2 * (i - 1) + 1 = 2 * i - 1 by omega, show i - 1 + 1 = i by omega,
        show m - (i - 1) = m + 1 - i by omega]
  rw [hIcc]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjm : j < m := Finset.mem_range.mp hj
  have hdiff : 2 * m - (2 * j + 1) = 2 * (m - 1 - j) + 1 := by omega
  rw [coeff_two_mul_add_one_rescaledBernoulli j, hdiff,
    coeff_two_mul_add_one_rescaledBernoulli (m - 1 - j),
    show m - 1 - j + 1 = m - j by omega,
    choose_cast_eq_factorial_div_rat (by omega : 2 * j + 1 ≤ 2 * m), hdiff]
  have hsign : (-1 : ℚ) ^ (m + 1) * ((-1 : ℚ) ^ (j + 1) * (-1 : ℚ) ^ (m - j)) = 1 := by
    rw [← pow_add, ← pow_add, show m + 1 + (j + 1 + (m - j)) = 2 * (m + 1) by omega,
      pow_mul]
    norm_num
  have hf1 : ((2 * j + 1)! : ℚ) ≠ 0 := by positivity
  have hf2 : ((2 * (m - 1 - j) + 1)! : ℚ) ≠ 0 := by positivity
  symm
  calc
    ((2 * m)! : ℚ) / (((2 * j + 1)! : ℚ) * ((2 * (m - 1 - j) + 1)! : ℚ)) *
        tangentNumberRat (j + 1) * tangentNumberRat (m - j)
        = ((-1 : ℚ) ^ (m + 1) * ((-1 : ℚ) ^ (j + 1) * (-1 : ℚ) ^ (m - j))) *
            (((2 * m)! : ℚ) / (((2 * j + 1)! : ℚ) * ((2 * (m - 1 - j) + 1)! : ℚ)) *
              tangentNumberRat (j + 1) * tangentNumberRat (m - j)) := by
          rw [hsign, one_mul]
    _ = (-1 : ℚ) ^ (m + 1) * ((2 * m)! : ℚ) *
          (((-1 : ℚ) ^ (j + 1) * tangentNumberRat (j + 1) / ((2 * j + 1)! : ℚ)) *
            ((-1 : ℚ) ^ (m - j) * tangentNumberRat (m - j) /
              ((2 * (m - 1 - j) + 1)! : ℚ))) := by
          field_simp [hf1, hf2]

/-- Every rational tangent number `tangentNumberRat n` is an integer. -/
theorem exists_intCast_eq_tangentNumberRat (n : ℕ) :
    ∃ t : ℤ, (t : ℚ) = tangentNumberRat n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => exact ⟨0, by simp⟩
    | 1 => exact ⟨1, by simp [tangentNumberRat_one]⟩
    | n + 2 =>
      have hrec := tangentNumberRat_conv_rec (by omega : 2 ≤ n + 2)
      have hterm : ∀ i ∈ Finset.Icc 1 (n + 1),
          ∃ ti : ℤ, (ti : ℚ) =
            ((2 * (n + 2) - 2).choose (2 * i - 1) : ℚ) *
              tangentNumberRat i * tangentNumberRat (n + 2 - i) := by
        intro i hi
        rw [Finset.mem_Icc] at hi
        obtain ⟨a, ha⟩ := ih i (by omega)
        obtain ⟨b, hb⟩ := ih (n + 2 - i) (by omega)
        refine ⟨((2 * (n + 2) - 2).choose (2 * i - 1) : ℤ) * a * b, ?_⟩
        push_cast
        rw [ha, hb]
      choose t ht using fun i (hi : i ∈ Finset.Icc 1 (n + 1)) ↦ hterm i hi
      refine ⟨∑ i ∈ Finset.Icc 1 (n + 1), if hi : i ∈ Finset.Icc 1 (n + 1) then t i hi else 0, ?_⟩
      rw [hrec, show n + 2 - 1 = n + 1 by omega]
      push_cast
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [dite_eq_left hi, ht i hi]

/-- The rational tangent number `tangentNumberRat n` has denominator `1`. -/
theorem tangentNumberRat_den_eq_one (n : ℕ) : (tangentNumberRat n).den = 1 := by
  obtain ⟨t, ht⟩ := exists_intCast_eq_tangentNumberRat n
  rw [← ht, Rat.den_intCast]

/-- Compatibility between `tangentNumber n` and `tangentNumberRat n`. -/
@[simp, grind =]
theorem cast_tangentNumber (n : ℕ) : (tangentNumber n : ℚ) = tangentNumberRat n := by
  obtain ⟨t, ht⟩ := exists_intCast_eq_tangentNumberRat n
  rw [tangentNumber_def, ← ht, Rat.num_intCast]

/-- Nonlinear convolution recurrence for integer tangent numbers ($n \ge 2$):
$T_n = \sum_{i=1}^{n-1} \binom{2n-2}{2i-1} T_i T_{n-i}$. -/
theorem tangentNumber_conv_rec {n : ℕ} (hn : 2 ≤ n) :
    tangentNumber n =
      ∑ i ∈ Finset.Icc 1 (n - 1),
        ((2 * n - 2).choose (2 * i - 1) : ℤ) * tangentNumber i * tangentNumber (n - i) := by
  refine Int.cast_injective (α := ℚ) ?_
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, cast_tangentNumber]
  exact tangentNumberRat_conv_rec hn

/-- First integer tangent number: $T_1 = 1$. -/
@[simp, grind =]
theorem tangentNumber_one : tangentNumber 1 = 1 :=
  Int.cast_injective (α := ℚ) (by simpa using tangentNumberRat_one)

/-- Positivity of integer tangent numbers: $T_n > 0$ for all $n \ge 1$. -/
theorem tangentNumber_pos {n : ℕ} (hn : 1 ≤ n) : 0 < tangentNumber n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_lt_of_le hn with rfl | hn2
    · simp
    · rw [tangentNumber_conv_rec hn2]
      refine Finset.sum_pos (fun i hi ↦ ?_) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
      rw [Finset.mem_Icc] at hi
      have hc : (0 : ℤ) < ((2 * n - 2).choose (2 * i - 1) : ℤ) := by
        exact_mod_cast Nat.choose_pos (by omega)
      exact mul_pos (mul_pos hc (ih i (by omega) hi.1)) (ih (n - i) (by omega) (by omega))

/-- Second integer tangent number: $T_2 = 2$. -/
theorem tangentNumber_two : tangentNumber 2 = 2 := by
  rw [tangentNumber_conv_rec le_rfl]
  norm_num [Finset.Icc_self]

/-- Third integer tangent number: $T_3 = 16$. -/
theorem tangentNumber_three : tangentNumber 3 = 16 := by
  rw [tangentNumber_conv_rec (by omega : 2 ≤ 3),
    show (Finset.Icc 1 (3 - 1) : Finset ℕ) = {1, 2} by decide,
    Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
  norm_num [tangentNumber_two]

/-- Fourth integer tangent number: $T_4 = 272$. -/
theorem tangentNumber_four : tangentNumber 4 = 272 := by
  rw [tangentNumber_conv_rec (by omega : 2 ≤ 4),
    show (Finset.Icc 1 (4 - 1) : Finset ℕ) = {1, 2, 3} by decide,
    Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
    Finset.sum_pair (by decide : (2 : ℕ) ≠ 3),
    tangentNumber_one, tangentNumber_two, tangentNumber_three]
  decide

/-! ### Taylor Series of $\tan x$ on $(-\pi/2, \pi/2)$ -/

private lemma summable_norm_tangent_series {x : ℝ} (hx : |x| < Real.pi / 2) :
    Summable fun n : ℕ ↦
      ‖if Odd n then (tangentNumber (n / 2 + 1) : ℝ) * x ^ n / (n ! : ℝ) else 0‖ := by
  set r : ℝ := 2 * |x| / Real.pi
  have hr_nonneg : 0 ≤ r := by positivity
  have hr_lt_one : r < 1 := by rw [div_lt_one Real.pi_pos]; linarith
  refine ((summable_geometric_of_lt_one hr_nonneg hr_lt_one).mul_left 4).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hev : ¬ Odd (m + m) := Nat.not_odd_iff_even.mpr ⟨m, rfl⟩
    rw [ite_eq_right hev, norm_zero]
    positivity
  · rw [ite_eq_left (odd_two_mul_add_one m), show (2 * m + 1) / 2 = m by omega, Real.norm_eq_abs,
      abs_div, abs_mul, abs_pow, abs_of_nonneg (a := ((2 * m + 1)! : ℝ)) (Nat.cast_nonneg _)]
    have hTpos : (0 : ℝ) < (tangentNumber (m + 1) : ℝ) := by
      exact_mod_cast tangentNumber_pos (by omega : 1 ≤ m + 1)
    have hT_eq : (tangentNumber (m + 1) : ℝ) / ((2 * m + 1)! : ℝ) =
        |(_root_.bernoulli (2 * m + 2) : ℝ) * ((4 : ℝ) ^ (m + 1) - (16 : ℝ) ^ (m + 1)) /
          ((2 * m + 2)! : ℝ)| := by
      have hq : (tangentNumberRat (m + 1) : ℝ) / ((2 * m + 1)! : ℝ) =
          (-1 : ℝ) ^ (m + 1) *
            ((_root_.bernoulli (2 * m + 2) : ℝ) * ((4 : ℝ) ^ (m + 1) - (16 : ℝ) ^ (m + 1)) /
              ((2 * m + 2)! : ℝ)) := by
        have hc := congrArg (algebraMap ℚ ℝ) (coeff_two_mul_add_one_rescaledBernoulli m)
        rw [PowerSeries.coeff_rescaledBernoulli_two_mul_add_one] at hc
        simp only [Algebra.algebraMap_self, RingHom.id_apply, Algebra.algebraMap_eq_smul_one,
          Rat.smul_one_eq_cast, Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_neg,
          Rat.cast_one, Rat.cast_sub, Rat.cast_ofNat, Rat.cast_natCast] at hc
        have hsign : (-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ (m + 1) = 1 := by
          rw [← mul_pow]; norm_num
        calc
          (tangentNumberRat (m + 1) : ℝ) / ((2 * m + 1)! : ℝ)
              = ((-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ (m + 1)) *
                  ((tangentNumberRat (m + 1) : ℝ) / ((2 * m + 1)! : ℝ)) := by
                rw [hsign, one_mul]
          _ = (-1 : ℝ) ^ (m + 1) *
                ((-1 : ℝ) ^ (m + 1) * (tangentNumberRat (m + 1) : ℝ) /
                  ((2 * m + 1)! : ℝ)) := by ring
          _ = (-1 : ℝ) ^ (m + 1) *
                (_root_.bernoulli (2 * m + 2) * ((4 : ℝ) ^ (m + 1) - (16 : ℝ) ^ (m + 1)) /
                  ((2 * m + 2)! : ℝ)) := by rw [← hc]
      have hcast : (tangentNumber (m + 1) : ℝ) = (tangentNumberRat (m + 1) : ℝ) := by
        exact_mod_cast cast_tangentNumber (m + 1)
      rw [← abs_of_pos (div_pos hTpos (by positivity)), hcast, hq, abs_mul,
        show |(-1 : ℝ) ^ (m + 1)| = 1 by simp, one_mul]
    have hb := Bernoulli.abs_bernoulli_le_factorial (m + 1)
    rw [show 2 * (m + 1) = 2 * m + 2 by omega, show 2 * m + 2 - 1 = 2 * m + 1 by omega] at hb
    have hdiff : |(4 : ℝ) ^ (m + 1) - (16 : ℝ) ^ (m + 1)| ≤ (16 : ℝ) ^ (m + 1) := by
      have hle4 : (4 : ℝ) ^ (m + 1) ≤ (16 : ℝ) ^ (m + 1) :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) (m + 1)
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle4)]
      linarith [show (0 : ℝ) ≤ (4 : ℝ) ^ (m + 1) by positivity]
    have hden : (0 : ℝ) < ((2 * m + 2)! : ℝ) := by positivity
    rw [abs_of_pos hTpos, mul_div_right_comm, hT_eq, abs_div, abs_mul, abs_of_pos hden]
    calc
      |(_root_.bernoulli (2 * m + 2) : ℝ)| * |(4 : ℝ) ^ (m + 1) - (16 : ℝ) ^ (m + 1)| /
          ((2 * m + 2)! : ℝ) * |x| ^ (2 * m + 1)
          ≤ (((2 * m + 2)! : ℝ) / (2 * Real.pi) ^ (2 * m + 1)) * (16 : ℝ) ^ (m + 1) /
              ((2 * m + 2)! : ℝ) * |x| ^ (2 * m + 1) := by gcongr
      _ = 4 * r ^ (2 * m + 1) := by
        have h16 : (16 : ℝ) ^ (m + 1) = 4 * (4 : ℝ) ^ (2 * m + 1) := by
          rw [show (16 : ℝ) = 4 ^ 2 by norm_num, ← pow_mul]; ring
        have h4pow : (4 : ℝ) ^ (2 * m + 1) = (2 : ℝ) ^ (2 * m + 1) * (2 : ℝ) ^ (2 * m + 1) := by
          rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
        rw [h16, mul_pow 2 Real.pi (2 * m + 1), div_pow, mul_pow, h4pow]
        field_simp [hden.ne', Real.pi_pos.ne']

private lemma hasSum_of_odd_zero {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    {f : ℕ → α} {a : α} (heven : ∀ j : ℕ, f (2 * j) = 0)
    (hodd : HasSum (fun m : ℕ ↦ f (2 * m + 1)) a) : HasSum f a := by
  have hι : Function.Injective (fun m : ℕ ↦ 2 * m + 1) := fun _ _ h ↦ by dsimp at h; omega
  refine (hι.hasSum_iff fun n hn ↦ ?_).mp hodd
  rcases Nat.even_or_odd n with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [show j + j = 2 * j by omega]
    exact heven j
  · exact absurd ⟨j, rfl⟩ hn

private lemma hasSum_of_even_zero {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    {f : ℕ → α} {a : α} (hodd : ∀ j : ℕ, f (2 * j + 1) = 0)
    (heven : HasSum (fun m : ℕ ↦ f (2 * m)) a) : HasSum f a := by
  have hι : Function.Injective (fun m : ℕ ↦ 2 * m) := fun _ _ h ↦ by dsimp at h; omega
  refine (hι.hasSum_iff fun n hn ↦ ?_).mp heven
  rcases Nat.even_or_odd n with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · exact absurd ⟨j, by dsimp; omega⟩ hn
  · exact hodd j

private lemma sum_range_two_mul_add_two_eq_of_odd_zero {M : Type*} [AddCommMonoid M]
    (h : ℕ → M) (hodd : ∀ j : ℕ, h (2 * j + 1) = 0) (m : ℕ) :
    (∑ k ∈ Finset.range (2 * m + 2), h k) = ∑ j ∈ Finset.range (m + 1), h (2 * j) := by
  induction m with
  | zero =>
    rw [Nat.mul_zero, zero_add, Finset.sum_range_succ, Finset.sum_range_one,
      Finset.sum_range_one, hodd 0, add_zero]
  | succ m ih =>
    rw [show 2 * (m + 1) + 2 = (2 * m + 2) + 1 + 1 by omega,
      Finset.sum_range_succ _ (2 * m + 2 + 1), Finset.sum_range_succ _ (2 * m + 2), ih,
      show 2 * m + 2 = 2 * (m + 1) by omega, hodd (m + 1), add_zero,
      Finset.sum_range_succ _ (m + 1)]

/-- Convergent Taylor series of `Real.tan x` on the open interval $(-\pi / 2, \pi / 2)$:
$\tan x = \sum_{m=0}^{\infty} T_{m+1} \frac{x^{2m+1}}{(2m+1)!}$. -/
theorem hasSum_tangentNumber_tan {x : ℝ} (hx : |x| < Real.pi / 2) :
    HasSum
      (fun m : ℕ ↦ (tangentNumber (m + 1) : ℝ) * x ^ (2 * m + 1) / ((2 * m + 1)! : ℝ))
      (Real.tan x) := by
  let f : ℕ → ℝ := fun n ↦
    if Even n then (-1 : ℝ) ^ (n / 2) * x ^ n / (n ! : ℝ) else 0
  let g : ℕ → ℝ := fun n ↦
    if Odd n then (tangentNumber (n / 2 + 1) : ℝ) * x ^ n / (n ! : ℝ) else 0
  have hf_norm : Summable (fun n : ℕ ↦ ‖f n‖) := by
    refine (Real.summable_pow_div_factorial |x|).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      fun n ↦ ?_
    dsimp [f]
    split_ifs
    · rw [abs_div, abs_mul, abs_pow, abs_pow, abs_neg, abs_one, one_pow,
        one_mul, abs_of_nonneg (a := (n ! : ℝ)) (Nat.cast_nonneg _)]
    · rw [abs_zero]
      positivity
  have hg_norm : Summable (fun n : ℕ ↦ ‖g n‖) := summable_norm_tangent_series hx
  have hf_sum : HasSum f (Real.cos x) := by
    refine hasSum_of_even_zero (fun j ↦ ?_) ?_
    · dsimp [f]
      exact ite_eq_right (Nat.not_even_two_mul_add_one j)
    · refine (Real.hasSum_cos x).congr_fun fun j ↦ ?_
      dsimp [f]
      rw [ite_eq_left (even_two_mul j), Nat.mul_div_right j two_pos]
  have hcauchy := hasSum_sum_range_mul_of_summable_norm hf_norm hg_norm
  rw [hf_sum.tsum_eq] at hcauchy
  have hprod_sin : HasSum (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1), f k * g (n - k))
      (Real.sin x) := by
    refine hasSum_of_odd_zero (fun j ↦ ?_) ?_
    · refine Finset.sum_eq_zero fun k hk ↦ ?_
      dsimp [f, g]
      rcases Nat.even_or_odd k with hev | hodd
      · have hnot : ¬ Odd (2 * j - k) := by
          rw [Nat.not_odd_iff_even]
          have hkj : k ≤ 2 * j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          rcases hev with ⟨r, rfl⟩
          exact ⟨j - r, by omega⟩
        rw [ite_eq_right hnot, mul_zero]
      · rw [ite_eq_right (Nat.not_even_iff_odd.mpr hodd), zero_mul]
    · refine (Real.hasSum_sin x).congr_fun fun m ↦ ?_
      rw [show 2 * m + 1 + 1 = 2 * m + 2 by omega]
      rw [sum_range_two_mul_add_two_eq_of_odd_zero
        (fun k ↦ f k * g (2 * m + 1 - k))
        (fun j ↦ by
          dsimp [f]
          rw [ite_eq_right (Nat.not_even_two_mul_add_one j), zero_mul]) m]
      have hseries :
          (∑ j ∈ Finset.range (m + 1), f (2 * j) * g (2 * m + 1 - 2 * j)) =
            (-1 : ℝ) ^ (m + 1) * x ^ (2 * m + 1) *
              algebraMap ℚ ℝ (PowerSeries.coeff (2 * m + 1)
                (PowerSeries.cosh ℚ * PowerSeries.rescaledBernoulli ℚ)) := by
        rw [PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk,
          Nat.succ_eq_add_one, show 2 * m + 1 + 1 = 2 * m + 2 by omega,
          sum_range_two_mul_add_two_eq_of_odd_zero
            (fun k ↦ PowerSeries.coeff k (PowerSeries.cosh ℚ) *
              PowerSeries.coeff (2 * m + 1 - k) (PowerSeries.rescaledBernoulli ℚ))
            (fun j ↦ by rw [PowerSeries.coeff_cosh_two_mul_add_one, zero_mul]) m,
          map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hdiff : 2 * m + 1 - 2 * j = 2 * (m - j) + 1 := by omega
        rw [hdiff]
        dsimp [f, g]
        rw [ite_eq_left (even_two_mul j), Nat.mul_div_right j two_pos,
          ite_eq_left (odd_two_mul_add_one (m - j)), show (2 * (m - j) + 1) / 2 = m - j by omega]
        rw [map_mul, PowerSeries.coeff_cosh_two_mul,
          coeff_two_mul_add_one_rescaledBernoulli (m - j)]
        simp only [Algebra.algebraMap_self, RingHom.id_apply, Algebra.algebraMap_eq_smul_one,
          Rat.smul_one_eq_cast, Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_neg,
          Rat.cast_one, Rat.cast_natCast]
        have hcast : (tangentNumber (m - j + 1) : ℝ) = (tangentNumberRat (m - j + 1) : ℝ) := by
          exact_mod_cast cast_tangentNumber (m - j + 1)
        have hpow_x : x ^ (2 * j) * x ^ (2 * (m - j) + 1) = x ^ (2 * m + 1) := by
          rw [← pow_add, show 2 * j + (2 * (m - j) + 1) = 2 * m + 1 by omega]
        have hsign : (-1 : ℝ) ^ j = (-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ (m - j + 1) := by
          rw [← pow_add, show m + 1 + (m - j + 1) = 2 * (m - j + 1) + j by omega,
            pow_add, pow_mul]
          norm_num
        rw [hcast]
        calc
          ((-1 : ℝ) ^ j * x ^ (2 * j) / ((2 * j)! : ℝ)) *
              ((tangentNumberRat (m - j + 1) : ℝ) * x ^ (2 * (m - j) + 1) /
                ((2 * (m - j) + 1)! : ℝ))
              = ((-1 : ℝ) ^ j) * (x ^ (2 * j) * x ^ (2 * (m - j) + 1)) *
                  ((1 / ((2 * j)! : ℝ)) *
                    ((tangentNumberRat (m - j + 1) : ℝ) / ((2 * (m - j) + 1)! : ℝ))) := by
                ring
          _ = (-1 : ℝ) ^ (m + 1) * x ^ (2 * m + 1) *
                ((1 / ((2 * j)! : ℝ)) *
                  ((-1 : ℝ) ^ (m - j + 1) * (tangentNumberRat (m - j + 1) : ℝ) /
                    ((2 * (m - j) + 1)! : ℝ))) := by
                rw [hpow_x, hsign]
                ring
      rw [hseries, PowerSeries.cosh_mul_rescaledBernoulli ℚ, map_neg,
        PowerSeries.coeff_sinh_two_mul_add_one]
      simp only [Algebra.algebraMap_self, RingHom.id_apply, Algebra.algebraMap_eq_smul_one,
        Rat.smul_one_eq_cast]
      push_cast
      rw [show (-1 : ℝ) ^ (m + 1) = (-1 : ℝ) ^ m * (-1 : ℝ) by rw [pow_succ]]
      ring
  have hcos_sin : Real.cos x * (∑' n : ℕ, g n) = Real.sin x := hcauchy.unique hprod_sin
  have hcos_ne : Real.cos x ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo (abs_lt.mp hx)).ne'
  have htsum_eq : (∑' n : ℕ, g n) = Real.tan x := by
    rw [Real.tan_eq_sin_div_cos, eq_div_iff hcos_ne, mul_comm, hcos_sin]
  have hg_sum : HasSum g (Real.tan x) := htsum_eq ▸ hg_norm.of_norm.hasSum
  have hg_odd : HasSum (fun m : ℕ ↦ g (2 * m + 1)) (Real.tan x) := by
    have hι : Function.Injective (fun m : ℕ ↦ 2 * m + 1) := fun _ _ h ↦ by dsimp at h; omega
    refine (hι.hasSum_iff fun n hn ↦ ?_).mpr hg_sum
    rcases Nat.even_or_odd n with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · dsimp [g]
      exact ite_eq_right (Nat.not_odd_iff_even.mpr ⟨j, rfl⟩)
    · exact absurd ⟨j, rfl⟩ hn
  refine hg_odd.congr_fun fun m ↦ ?_
  dsimp [g]
  rw [ite_eq_left (odd_two_mul_add_one m), show (2 * m + 1) / 2 = m by omega]

/-- Series identity for `Real.tan x` on $(-\pi / 2, \pi / 2)$:
$\sum_{m=0}^{\infty} T_{m+1} \frac{x^{2m+1}}{(2m+1)!} = \tan x$. -/
theorem tsum_tangentNumber_tan {x : ℝ} (hx : |x| < Real.pi / 2) :
    (∑' m : ℕ, (tangentNumber (m + 1) : ℝ) * x ^ (2 * m + 1) / ((2 * m + 1)! : ℝ)) =
      Real.tan x :=
  (hasSum_tangentNumber_tan hx).tsum_eq

/-! ### Analytic Continuation of Root-of-Unity Polylogarithms -/

private lemma LSeriesSummable_pow_of_norm_le_one {s z : ℂ} (hs : 1 < s.re) (hz : ‖z‖ ≤ 1) :
    LSeriesSummable (fun n ↦ z ^ n) s := by
  have habs : LSeries.abscissaOfAbsConv (fun n ↦ z ^ n) ≤ 1 :=
    LSeries.abscissaOfAbsConv_le_of_le_const ⟨1, fun n _ ↦ by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg z) hz⟩
  exact LSeriesSummable_of_abscissaOfAbsConv_lt_re
    (habs.trans_lt (EReal.coe_lt_coe_iff.mpr hs))

/-- On the half-plane $\mathrm{Re}(s) > 1$ and closed unit disc $\|z\| \le 1$,
`Complex.polylog s z` coincides with the Dirichlet series `LSeries (fun n ↦ z ^ n) s`. -/
theorem polylog_eq_LSeries {s z : ℂ} (hs : 1 < s.re) (hz : ‖z‖ ≤ 1) :
    Complex.polylog s z = LSeries (fun n ↦ z ^ n) s := by
  have hsum : Summable (LSeries.term (fun n ↦ z ^ n) s) :=
    LSeriesSummable_pow_of_norm_le_one hs hz
  rw [LSeries, hsum.tsum_eq_zero_add, LSeries.term_zero, zero_add, Complex.polylog_def]
  refine tsum_congr fun n ↦ ?_
  simp

/-- On the half-plane $\mathrm{Re}(s) > 1$, `Complex.polylog s 1` equals `riemannZeta s`. -/
theorem polylog_one_eq_riemannZeta {s : ℂ} (hs : 1 < s.re) :
    Complex.polylog s 1 = riemannZeta s := by
  rw [Complex.polylog_def, zeta_eq_tsum_one_div_nat_add_one_cpow hs]
  refine tsum_congr fun n ↦ ?_
  rw [one_pow]

/-- For every primitive $q$-th root of unity $z$ with $q \ge 2$, the Dirichlet series
$s \mapsto \sum_{n=1}^{\infty} z^n / n^s$ extends to an entire function on $\mathbb{C}$. -/
theorem hasEntireExtension_pow_of_isPrimitiveRoot {z : ℂ} {q : ℕ} (hq : 2 ≤ q)
    (hz : IsPrimitiveRoot z q) :
    LSeries.HasEntireExtension (fun n ↦ z ^ n) := by
  have : NeZero q := ⟨by omega⟩
  let F : ℂ → ℂ := fun s ↦
    (q : ℂ) ^ (-s) * ∑ k : Fin q, z ^ (k.val + 1) *
      (HurwitzZeta.hurwitzZeta (((((k.val + 1 : ℕ) : ℝ) / (q : ℝ)) : ℝ) : UnitAddCircle) s -
        HurwitzZeta.hurwitzZeta 0 s)
  have hF_diff : Differentiable ℂ F := by
    have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    refine (differentiable_neg.const_cpow (Or.inl hq_ne)).mul ?_
    refine Differentiable.fun_sum fun k _ ↦ (differentiable_const _).mul ?_
    exact HurwitzZeta.differentiable_hurwitzZeta_sub_hurwitzZeta _ 0
  have hz_norm : ‖z‖ = 1 := by
    have hpow1 : ‖z‖ ^ q = 1 := by
      rw [← norm_pow, hz.pow_eq_one, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) (by omega)).mp hpow1
  have hfin : LSeries.abscissaOfAbsConv (fun n ↦ z ^ n) < ⊤ := by
    have hle : LSeries.abscissaOfAbsConv (fun n ↦ z ^ n) ≤ 1 :=
      LSeries.abscissaOfAbsConv_le_of_le_const ⟨1, fun n _ ↦ by rw [norm_pow, hz_norm, one_pow]⟩
    exact hle.trans_lt (EReal.coe_lt_top 1)
  refine .of_extension_of_eq_on_lt_re (F := F) (c := 1) hfin hF_diff fun {s} hs ↦ ?_
  have hsum_z : ∑ k : Fin q, z ^ (k.val + 1) = 0 := by
    have hpow_sum : ∑ k : Fin q, z ^ (k.val + 1) = z * ∑ k : Fin q, z ^ k.val := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ']
    rw [hpow_sum, Fin.sum_univ_eq_sum_range (fun i ↦ z ^ i),
      hz.geom_sum_eq_zero (by omega : 1 < q), mul_zero]
  have hF_simp : F s =
      ∑ k : Fin q, (q : ℂ) ^ (-s) * z ^ (k.val + 1) *
        HurwitzZeta.hurwitzZeta (((((k.val + 1 : ℕ) : ℝ) / (q : ℝ)) : ℝ) : UnitAddCircle) s := by
    dsimp [F]
    have hsub : (∑ k : Fin q, z ^ (k.val + 1) *
        (HurwitzZeta.hurwitzZeta (((((k.val + 1 : ℕ) : ℝ) / (q : ℝ)) : ℝ) : UnitAddCircle) s -
          HurwitzZeta.hurwitzZeta 0 s)) =
        ∑ k : Fin q, z ^ (k.val + 1) *
          HurwitzZeta.hurwitzZeta
            (((((k.val + 1 : ℕ) : ℝ) / (q : ℝ)) : ℝ) : UnitAddCircle) s := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_z, zero_mul, sub_zero]
    rw [hsub, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hterm_sum : ∀ k : Fin q,
      HasSum (fun m : ℕ ↦ z ^ (q * m + k.val + 1) / ((q * m + k.val + 1 : ℕ) : ℂ) ^ s)
        ((q : ℂ) ^ (-s) * z ^ (k.val + 1) *
          HurwitzZeta.hurwitzZeta
            (((((k.val + 1 : ℕ) : ℝ) / (q : ℝ)) : ℝ) : UnitAddCircle) s) := by
    intro k
    set a : ℝ := ((k.val + 1 : ℕ) : ℝ) / (q : ℝ)
    have ha : a ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨by positivity, div_le_one_of_le₀ ?_ (by positivity)⟩
      exact_mod_cast k.isLt
    have hhz := (HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re ha hs).mul_left
      ((q : ℂ) ^ (-s) * z ^ (k.val + 1))
    refine hhz.congr_fun fun m ↦ ?_
    have hq_nonneg : (0 : ℝ) ≤ (q : ℝ) := by positivity
    have hma_nonneg : (0 : ℝ) ≤ (m : ℝ) + a := by positivity
    have hmul_real : (q : ℝ) * ((m : ℝ) + a) = ((q * m + k.val + 1 : ℕ) : ℝ) := by
      have hq_ne : (q : ℝ) ≠ 0 := by positivity
      dsimp [a]
      rw [mul_add, mul_div_cancel₀ _ hq_ne]
      push_cast
      ring
    have hcpow : ((q : ℝ) : ℂ) ^ s * (((m : ℝ) + a : ℝ) : ℂ) ^ s =
        ((q * m + k.val + 1 : ℕ) : ℂ) ^ s := by
      rw [← Complex.mul_cpow_ofReal_nonneg hq_nonneg hma_nonneg, ← Complex.ofReal_mul, hmul_real,
        Complex.ofReal_natCast]
    have hzpow : z ^ (q * m + k.val + 1) = z ^ (k.val + 1) := by
      rw [add_assoc, pow_add, pow_mul, hz.pow_eq_one, one_pow, one_mul]
    have ha_eq : ((m : ℂ) + (a : ℂ)) ^ s = (((m : ℝ) + a : ℝ) : ℂ) ^ s := by
      rw [Complex.ofReal_add, Complex.ofReal_natCast]
    have hq_eq : (q : ℂ) ^ (-s) = (((q : ℝ) : ℂ) ^ s)⁻¹ := by
      rw [Complex.cpow_neg, Complex.ofReal_natCast]
    rw [hzpow, hq_eq, ha_eq, one_div,
      mul_comm ((((q : ℝ) : ℂ) ^ s)⁻¹) (z ^ (k.val + 1)), mul_assoc, ← mul_inv, hcpow,
      ← div_eq_mul_inv]
  have hF_sum : HasSum
      (fun m : ℕ ↦ ∑ k : Fin q, z ^ (q * m + k.val + 1) / ((q * m + k.val + 1 : ℕ) : ℂ) ^ s)
      (F s) := by
    rw [hF_simp]
    exact hasSum_sum fun k _ ↦ hterm_sum k
  have hL_summable : Summable (fun n : ℕ ↦ z ^ (n + 1) / ((n + 1 : ℕ) : ℂ) ^ s) := by
    have hLs : Summable (LSeries.term (fun n ↦ z ^ n) s) :=
      LSeriesSummable_pow_of_norm_le_one hs hz_norm.le
    refine ((summable_nat_add_iff 1).mpr hLs).congr fun n ↦ ?_
    rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n)]
  have hL_hasSum : HasSum (fun n : ℕ ↦ z ^ (n + 1) / ((n + 1 : ℕ) : ℂ) ^ s)
      (LSeries (fun n ↦ z ^ n) s) := by
    have hEq : (∑' n : ℕ, z ^ (n + 1) / ((n + 1 : ℕ) : ℂ) ^ s) = LSeries (fun n ↦ z ^ n) s := by
      rw [← polylog_eq_LSeries hs hz_norm.le, Complex.polylog_def]
      refine tsum_congr fun n ↦ ?_
      push_cast
      rfl
    exact hEq ▸ hL_summable.hasSum
  have hL_fiber : HasSum
      (fun m : ℕ ↦ ∑ k : Fin q, z ^ (q * m + k.val + 1) / ((q * m + k.val + 1 : ℕ) : ℂ) ^ s)
      (LSeries (fun n ↦ z ^ n) s) := by
    refine ((Nat.divModEquiv q).symm.hasSum_iff.mpr hL_hasSum).prod_fiberwise fun m ↦ ?_
    convert hasSum_fintype _ using 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [Nat.divModEquiv_symm_apply, add_assoc, mul_comm m q]
  exact hF_sum.unique hL_fiber

/-- For any primitive $q$-th root of unity $z$ with $q \ge 2$, `fun s ↦ polylogMeromorphic s z`
is entire on $\mathbb{C}$. -/
theorem differentiable_polylogMeromorphic {z : ℂ} {q : ℕ} (hq : 2 ≤ q)
    (hz : IsPrimitiveRoot z q) :
    Differentiable ℂ (fun s ↦ polylogMeromorphic s z) := by
  have hz_ne : z ≠ 1 := hz.ne_one (by omega)
  have hfun : (fun s ↦ polylogMeromorphic s z) = LSeries.entireExtension (fun n ↦ z ^ n) := by
    ext s
    exact polylogMeromorphic_of_ne_one s hz_ne
  rw [hfun]
  exact (hasEntireExtension_pow_of_isPrimitiveRoot hq hz).differentiable_entireExtension

/-- On $\mathrm{Re}(s) > 1$, `polylogMeromorphic s z` agrees with `Complex.polylog s z` for every
$q$-th root of unity $z$ ($q \ge 1$). -/
theorem polylogMeromorphic_eq_polylog {s z : ℂ} {q : ℕ} (hq : 1 ≤ q)
    (hz : IsPrimitiveRoot z q) (hs : 1 < s.re) :
    polylogMeromorphic s z = Complex.polylog s z := by
  rcases eq_or_lt_of_le hq with rfl | hq2
  · have hz1 : z = 1 := IsPrimitiveRoot.one_right_iff.mp hz
    rw [hz1, polylogMeromorphic_one, polylog_one_eq_riemannZeta hs]
  · have hz_ne : z ≠ 1 := hz.ne_one (by omega)
    have hz_norm : ‖z‖ = 1 := by
      have hpow1 : ‖z‖ ^ q = 1 := by
        rw [← norm_pow, hz.pow_eq_one, norm_one]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) (by omega)).mp hpow1
    have habs : LSeries.abscissaOfAbsConv (fun n ↦ z ^ n) < s.re := by
      have hle : LSeries.abscissaOfAbsConv (fun n ↦ z ^ n) ≤ 1 :=
        LSeries.abscissaOfAbsConv_le_of_le_const ⟨1, fun n _ ↦ by rw [norm_pow, hz_norm, one_pow]⟩
      exact hle.trans_lt (EReal.coe_lt_coe_iff.mpr hs)
    rw [polylogMeromorphic_of_ne_one s hz_ne,
      (hasEntireExtension_pow_of_isPrimitiveRoot hq2 hz).entireExtension_eq_LSeries habs,
      polylog_eq_LSeries hs hz_norm.le]

/-- Global identity $\mathrm{Li}_{-1}(s) = -\eta(s)$ relating the meromorphic polylogarithm at
$z = -1$ to the Dirichlet eta function. -/
theorem polylogMeromorphic_neg_one_eq_neg_dirichletEta (s : ℂ) :
    polylogMeromorphic s (-1) = -dirichletEta s := by
  rw [polylogMeromorphic_of_ne_one s (by norm_num)]
  have hneg : (fun n : ℕ ↦ (-1 : ℂ) ^ n) = -(fun n : ℕ ↦ (-1 : ℂ) ^ (n + 1)) := by
    ext n
    rw [Pi.neg_apply, pow_succ']
    ring
  rw [hneg, LSeries.entireExtension_neg, Pi.neg_apply]
  congr 1
  rcases eq_or_ne s 1 with rfl | hs
  · rw [LSeries.entireExtension_neg_one_pow_add_one_one, dirichletEta_one]
  · rw [LSeries.entireExtension_neg_one_pow_add_one_of_ne_one hs, dirichletEta_eq_of_ne_one hs]

/-- On $\mathrm{Re}(s) > 1$, $\mathrm{Li}_{-1}(s) = (2^{1 - s} - 1)\zeta(s)$. -/
theorem polylog_neg_one_eq_zeta {s : ℂ} (hs : 1 < s.re) :
    Complex.polylog s (-1) = ((2 : ℂ) ^ (1 - s) - 1) * riemannZeta s := by
  have hs1 : s ≠ 1 := fun h ↦ by simp [h] at hs
  rw [polylog_eq_LSeries hs (by norm_num)]
  have hneg : (fun n : ℕ ↦ (-1 : ℂ) ^ n) = -(fun n : ℕ ↦ (-1 : ℂ) ^ (n + 1)) := by
    ext n
    rw [Pi.neg_apply, pow_succ']
    ring
  rw [hneg, LSeries_neg, LSeries_neg_one_pow_add_one_eq_dirichletEta hs,
    dirichletEta_eq_of_ne_one hs1]
  ring

/-- Away from $s = 1$, $\mathrm{Li}_{-1}(s) = (2^{1 - s} - 1)\zeta(s)$. -/
theorem polylogMeromorphic_neg_one_eq_zeta {s : ℂ} (hs : s ≠ 1) :
    polylogMeromorphic s (-1) = ((2 : ℂ) ^ (1 - s) - 1) * riemannZeta s := by
  rw [polylogMeromorphic_neg_one_eq_neg_dirichletEta, dirichletEta_eq_of_ne_one hs]
  ring

/-- Special value at $s = 0$: $\mathrm{Li}_{-1}(0) = B_1 = -1 / 2$. -/
theorem polylogMeromorphic_zero_neg_one :
    polylogMeromorphic 0 (-1) = (_root_.bernoulli 1 : ℂ) := by
  rw [polylogMeromorphic_neg_one_eq_neg_dirichletEta, dirichletEta_zero, _root_.bernoulli_one]
  norm_num

/-- Special values at negative integers $s = -n$ ($n \ge 1$):
$\mathrm{Li}_{-1}(-n) = (1 - 2^{n+1}) \frac{B_{n+1}}{n+1}$. -/
theorem polylogMeromorphic_neg_nat_neg_one {n : ℕ} (hn : 1 ≤ n) :
    polylogMeromorphic (-(n : ℂ)) (-1) =
      (1 - (2 : ℂ) ^ (n + 1)) * (_root_.bernoulli (n + 1) : ℂ) / ((n : ℂ) + 1) := by
  have hne : -(n : ℂ) ≠ 1 := by
    intro h
    have hre := congrArg Complex.re h
    simp only [Complex.neg_re, Complex.natCast_re, Complex.one_re] at hre
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  rw [polylogMeromorphic_neg_one_eq_zeta hne, riemannZeta_neg_nat_eq_bernoulli n,
    show 1 - -(n : ℂ) = ((n + 1 : ℕ) : ℂ) by push_cast; ring, Complex.cpow_natCast]
  rcases Nat.even_or_odd n with hev | hodd
  · have hodd_succ : Odd (n + 1) := hev.add_one
    have hgt : 1 < n + 1 := by omega
    rw [bernoulli_eq_zero_of_odd hodd_succ hgt]
    simp
  · rw [hodd.neg_one_pow]
    ring

end Papers.arxiv_2601_02921

