module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae san Kim, "Study on
   Morgan-Voyce type polynomials with Euler-Seidel algorithm", arXiv:2607.13489,
   https://arxiv.org/abs/2607.13489v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_13489/README.md.
-/

public import PaperLib.Combinatorics.Enumerative.BinomialTransform.Basic
public import Papers.arxiv_2607_13489.DegenerateLogAndStirling

import PaperLib.Combinatorics.Analytic.CompositionalEgf

/-!
# Standard and Degenerate Euler–Seidel Matrices and Classic Morgan–Voyce Polynomials

This module formalizes the standard and degenerate Euler–Seidel matrix frameworks and the classic
Morgan–Voyce polynomials $b_n(x)$ and $B_n(x)$ from Section 2 (lines 142–200) of Taekyun Kim and
Dae San Kim, *Study on Morgan-Voyce type polynomials with Euler-Seidel algorithm*
(`arXiv:2607.13489v1`), under standard Lean axioms, bridging the zeroth column of `eulerSeidel` to
`Combinatorics.binomialTransform` and `Combinatorics.invBinomialTransform`.

## Main declarations

- `Papers.arxiv_2607_13489.eulerSeidel`, `Papers.arxiv_2607_13489.eulerSeidel_eq_sum`,
  `Papers.arxiv_2607_13489.eulerSeidel_col_zero_eq_binomialTransform`,
  `Papers.arxiv_2607_13489.eulerSeidel_inversion_iff`,
  `Papers.arxiv_2607_13489.egf_eulerSeidel_col_zero`,
  `Papers.arxiv_2607_13489.egf_eq_exp_mul_iff`: standard Euler–Seidel matrix, binomial
  transform bridge, inversion equivalence, and Seidel exponential generating function equivalence.
- `Papers.arxiv_2607_13489.degEulerSeidel`, `Papers.arxiv_2607_13489.degEulerSeidel_eq_sum`,
  `Papers.arxiv_2607_13489.degEulerSeidel_col_zero`,
  `Papers.arxiv_2607_13489.degEulerSeidel_inversion_iff`,
  `Papers.arxiv_2607_13489.egf_degEulerSeidel_col_zero`,
  `Papers.arxiv_2607_13489.egf_eq_degExp_mul_iff`: degenerate Euler–Seidel matrix,
  closed binomial-sum formula, bidirectional inversion, and degenerate Seidel exponential
  generating function equivalence.
- `Papers.arxiv_2607_13489.morganVoycePair`, `Papers.arxiv_2607_13489.morganVoyceLower`,
  `Papers.arxiv_2607_13489.morganVoyceUpper`,
  `Papers.arxiv_2607_13489.morganVoyceUpper_succ_eq`,
  `Papers.arxiv_2607_13489.morganVoyceLower_eq_sum`,
  `Papers.arxiv_2607_13489.morganVoyceUpper_eq_sum`: classic Morgan–Voyce polynomials
  $b_n(x)$ and $B_n(x)$, difference and three-term recurrences, and explicit binomial formulas.
- `Papers.arxiv_2607_13489.exists_preliminaries_witness`: non-vacuity and separation witness on
  $\mathbb{Q}$, $\mathbb{Q}[X]$, and $\mathbb{Q}\llbracket X \rrbracket$.

## Source correspondence

Source file: `TK_Kim.tex`, Section 2 (lines 142–200):

- Eqs. (7)–(8) & (11) (lines 142–161, 183–186): `eulerSeidel`, `eulerSeidel_eq_sum`,
  `eulerSeidel_col_zero`, `eulerSeidel_col_zero_eq_binomialTransform`, `eulerSeidel_inversion_iff`,
  `eulerSeidel_zero_row_eq_alternating_sum`, `eulerSeidel_zero_row_eq_invBinomialTransform`,
  `egf_eulerSeidel_col_zero`, `egf_eq_exp_mul_iff`.
- Eqs. (9)–(10) & (12) (lines 162–194): `degEulerSeidel`, `degEulerSeidel_eq_sum`,
  `degEulerSeidel_col_zero`, `degEulerSeidel_inversion_iff`, `egf_degEulerSeidel_col_zero`,
  `egf_eq_degExp_mul_iff`.
- Eq. (13) (lines 195–199): `morganVoycePair`, `morganVoyceLower`, `morganVoyceUpper`,
  `morganVoyceLower_eq_of_pos`, `morganVoyceUpper_eq_of_pos`, `morganVoyceLower_eq_sub`,
  `morganVoyceUpper_succ_eq`, `morganVoyceLower_eq_sum`, `morganVoyceUpper_eq_sum`.

## Formalization Notes

None.
-/

public section

open Finset Polynomial
open scoped PowerSeries

namespace Papers.arxiv_2607_13489

/-! ### Standard and degenerate Euler–Seidel matrices -/

section EulerSeidel

open PaperLib

/-- The standard Euler–Seidel matrix $(a_{k, n})_{k, n \ge 0}$ associated with `a : ℕ → M`. -/
@[expose] def eulerSeidel {M : Type*} [AddCommMonoid M] (a : ℕ → M) : ℕ → ℕ → M
  | 0, n => a n
  | k + 1, n => eulerSeidel a k n + eulerSeidel a k (n + 1)

/-- Pattern-matching characterization of `eulerSeidel`. -/
theorem eulerSeidel_def {M : Type*} [AddCommMonoid M] (a : ℕ → M) (k n : ℕ) :
    eulerSeidel a k n =
      match k with
      | 0 => a n
      | k + 1 => eulerSeidel a k n + eulerSeidel a k (n + 1) := by cases k <;> rfl

/-- Initial row $a_{0, n} = a_n$ of `eulerSeidel`. -/
@[simp, grind =]
theorem eulerSeidel_zero {M : Type*} [AddCommMonoid M] (a : ℕ → M) (n : ℕ) :
    eulerSeidel a 0 n = a n := rfl

/-- Row recurrence $a_{k + 1, n} = a_{k, n} + a_{k, n + 1}$ of `eulerSeidel`. -/
@[simp, grind =]
theorem eulerSeidel_succ {M : Type*} [AddCommMonoid M] (a : ℕ → M) (k n : ℕ) :
    eulerSeidel a (k + 1) n = eulerSeidel a k n + eulerSeidel a k (n + 1) := rfl

/-- Binomial sum formula $a_{k, n} = \sum_{j=0}^{k} \binom{k}{j} a_{n + j}$ for `eulerSeidel`. -/
theorem eulerSeidel_eq_sum {M : Type*} [AddCommMonoid M] (a : ℕ → M) (k n : ℕ) :
    eulerSeidel a k n = ∑ j ∈ Finset.range (k + 1), k.choose j • a (n + j) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [eulerSeidel_succ, ih n, ih (n + 1),
      Finset.sum_range_succ' (fun j ↦ k.choose j • a (n + j)) k,
      Finset.sum_range_succ (fun j ↦ k.choose j • a (n + 1 + j)) k,
      Finset.sum_range_succ (fun j ↦ (k + 1).choose j • a (n + j)) (k + 1),
      Finset.sum_range_succ' (fun j ↦ (k + 1).choose j • a (n + j)) k]
    simp only [Nat.choose_zero_right, one_smul, add_zero, Nat.choose_self]
    have hmid : (∑ j ∈ Finset.range k, k.choose (j + 1) • a (n + (j + 1))) +
          (∑ j ∈ Finset.range k, k.choose j • a (n + 1 + j)) =
          ∑ j ∈ Finset.range k, (k + 1).choose (j + 1) • a (n + (j + 1)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [show n + 1 + j = n + (j + 1) by omega, ← add_smul, add_comm (k.choose (j + 1)),
          ← Nat.choose_succ_succ]
    rw [show n + 1 + k = n + (k + 1) by omega]
    calc
      (∑ j ∈ Finset.range k, k.choose (j + 1) • a (n + (j + 1))) + a n +
          ((∑ j ∈ Finset.range k, k.choose j • a (n + 1 + j)) + a (n + (k + 1)))
        = ((∑ j ∈ Finset.range k, k.choose (j + 1) • a (n + (j + 1))) +
            ∑ j ∈ Finset.range k, k.choose j • a (n + 1 + j)) + a n + a (n + (k + 1)) := by abel
      _ = (∑ j ∈ Finset.range k, (k + 1).choose (j + 1) • a (n + (j + 1))) + a n +
            a (n + (k + 1)) := by rw [hmid]

/-- Initial-column binomial transform $a_{n, 0} = \sum_{k=0}^{n} \binom{n}{k} a_k$. -/
theorem eulerSeidel_col_zero {M : Type*} [AddCommMonoid M] (a : ℕ → M) (n : ℕ) :
    eulerSeidel a n 0 = ∑ k ∈ Finset.range (n + 1), n.choose k • a k := by
  simpa using eulerSeidel_eq_sum a n 0

/-- Over any commutative ring $R$, the zeroth column of `eulerSeidel` equals canonical
`Combinatorics.binomialTransform`. -/
theorem eulerSeidel_col_zero_eq_binomialTransform {R : Type*} [CommRing R] (a : ℕ → R) (n : ℕ) :
    eulerSeidel a n 0 = Combinatorics.binomialTransform a n := by
  rw [eulerSeidel_col_zero, Combinatorics.binomialTransform_apply]
  exact Finset.sum_congr rfl fun k _ ↦ nsmul_eq_mul _ _

private lemma alternating_binomial_inv {M : Type*} [AddCommGroup M] (c : ℤ) (a b : ℕ → M)
    (hb : ∀ n, b n = ∑ k ∈ Finset.range (n + 1), (c ^ (n - k) * (n.choose k : ℤ)) • a k) (n : ℕ) :
    a n = ∑ k ∈ Finset.range (n + 1), ((-c) ^ (n - k) * (n.choose k : ℤ)) • b k := by
  symm
  have horth (j : ℕ) (hjn : j ≤ n) :
      ∑ k ∈ Finset.range (n + 1), (-c) ^ (n - k) * c ^ (k - j) *
        (n.choose k : ℤ) * (k.choose j : ℤ) = if j = n then 1 else 0 := by
    rw [show n + 1 = j + (n - j + 1) by omega, Finset.sum_range_add,
      Finset.sum_eq_zero fun k hk ↦ by simp [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hk)],
      zero_add]
    have hbin : ∑ r ∈ Finset.range (n - j + 1), (-c) ^ (n - (j + r)) * c ^ (j + r - j) *
        (n.choose (j + r) : ℤ) * ((j + r).choose j : ℤ) =
        (n.choose j : ℤ) * (c + -c) ^ (n - j) := by
      rw [add_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hch : n.choose (j + r) * (j + r).choose j = n.choose j * (n - j).choose r := by
        simpa [Nat.add_sub_cancel_left] using
          Nat.choose_mul (n := n) (k := j + r) (s := j) (Nat.le_add_right j r)
      rw [Nat.add_sub_cancel_left, show n - (j + r) = n - j - r by omega,
        mul_assoc (_ * _), ← Int.natCast_mul, hch, Int.natCast_mul]; ring
    rw [hbin, add_neg_cancel]
    by_cases hjeq : j = n
    · subst hjeq; simp
    · simp [hjeq, zero_pow (by omega : n - j ≠ 0)]
  calc
    ∑ k ∈ Finset.range (n + 1), ((-c) ^ (n - k) * (n.choose k : ℤ)) • b k
      = ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
          ((-c) ^ (n - k) * c ^ (k - j) * (n.choose k : ℤ) * (k.choose j : ℤ)) • a j := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [hb k, Finset.smul_sum, Finset.sum_subset (Finset.range_mono (by omega : k + 1 ≤ n + 1))
          fun j _ hj ↦ by simp [Nat.choose_eq_zero_of_lt (by simp at hj; omega : k < j)]]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul]; ring_nf
    _ = ∑ j ∈ Finset.range (n + 1), (if j = n then (1 : ℤ) else 0) • a j := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j hj ↦ by
          rw [← Finset.sum_smul, horth j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
    _ = a n := by simp [ite_smul]

/-- Bidirectional Euler–Seidel binomial inversion over any additive commutative group $M$. -/
theorem eulerSeidel_inversion_iff {M : Type*} [AddCommGroup M] (a b : ℕ → M) :
    (∀ n, b n = ∑ k ∈ Finset.range (n + 1), n.choose k • a k) ↔
      (∀ n, a n = ∑ k ∈ Finset.range (n + 1), ((-1 : ℤ) ^ (n - k) * (n.choose k : ℤ)) • b k) := by
  have h1 (x : M) (n k : ℕ) : (n.choose k : ℕ) • x = ((1 : ℤ) ^ (n - k) * (n.choose k : ℤ)) • x :=
    by rw [one_pow, one_mul, natCast_zsmul]
  refine ⟨fun hb n ↦ alternating_binomial_inv 1 a b
    (fun m ↦ (hb m).trans (Finset.sum_congr rfl fun k _ ↦ h1 _ m k)) n, fun ha n ↦ ?_⟩
  simpa only [neg_neg, ← h1] using alternating_binomial_inv (-1) b a ha n

/-- Initial-row recovery $a_{0, n} = \sum_{k=0}^{n} (-1)^{n - k} \binom{n}{k} a_{k, 0}$. -/
theorem eulerSeidel_zero_row_eq_alternating_sum {M : Type*} [AddCommGroup M] (a : ℕ → M) (n : ℕ) :
    eulerSeidel a 0 n =
      ∑ k ∈ Finset.range (n + 1),
        ((-1 : ℤ) ^ (n - k) * (n.choose k : ℤ)) • eulerSeidel a k 0 :=
  (eulerSeidel_inversion_iff a (fun k ↦ eulerSeidel a k 0)).mp (eulerSeidel_col_zero a) n

/-- Over any commutative ring $R$, the initial row of `eulerSeidel` is recovered by canonical
`Combinatorics.invBinomialTransform` of the zeroth column. -/
theorem eulerSeidel_zero_row_eq_invBinomialTransform {R : Type*} [CommRing R] (a : ℕ → R) (n : ℕ) :
    eulerSeidel a 0 n = Combinatorics.invBinomialTransform (fun k ↦ eulerSeidel a k 0) n := by
  rw [eulerSeidel_zero, ← Combinatorics.invBinomialTransform_binomialTransform a n]
  exact congrArg (fun f ↦ Combinatorics.invBinomialTransform f n)
    (funext fun k ↦ (eulerSeidel_col_zero_eq_binomialTransform a k).symm)

/-- Seidel exponential generating function identity
$\sum_{n=0}^{\infty} a_{n, 0} \frac{X^n}{n!} = e^X \sum_{n=0}^{\infty} a_{0, n} \frac{X^n}{n!}$. -/
theorem egf_eulerSeidel_col_zero {R : Type*} [CommRing R] [Algebra ℚ R] (a : ℕ → R) :
    PowerSeries.egf (fun n ↦ eulerSeidel a n 0) = PowerSeries.exp R * PowerSeries.egf a := by
  rw [← PowerSeries.egf_const_one, PowerSeries.egf_mul]; congr 1; ext n
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, eulerSeidel_col_zero,
    ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [show n + 1 - 1 - k = n - k by omega, Nat.choose_symm hkn, nsmul_eq_mul]; ring

/-- Equivalence between the binomial transform relation and the Seidel exponential generating
function relation $\overline{A}(X) = e^X A(X)$. -/
theorem egf_eq_exp_mul_iff {R : Type*} [CommRing R] [Algebra ℚ R] (a b : ℕ → R) :
    (∀ n, b n = ∑ k ∈ Finset.range (n + 1), (n.choose k : R) * a k) ↔
      PowerSeries.egf b = PowerSeries.exp R * PowerSeries.egf a := by
  rw [← egf_eulerSeidel_col_zero, PowerSeries.egf_eq_iff, funext_iff]
  simp only [eulerSeidel_col_zero, nsmul_eq_mul]

/-- The degenerate Euler–Seidel matrix $(a_{k, n}(\lambda))_{k, n \ge 0}$ over a commutative ring
$R$. -/
@[expose] def degEulerSeidel {R : Type*} [CommRing R] (lam : R) (a : ℕ → R) : ℕ → ℕ → R
  | 0, n => a n
  | k + 1, n =>
      (1 - (((k + 1 : ℕ) : R) - (n : R)) * lam) * degEulerSeidel lam a k n +
        degEulerSeidel lam a k (n + 1)

/-- Pattern-matching characterization of `degEulerSeidel`. -/
theorem degEulerSeidel_def {R : Type*} [CommRing R] (lam : R) (a : ℕ → R) (k n : ℕ) :
    degEulerSeidel lam a k n =
      match k with
      | 0 => a n
      | k + 1 =>
          (1 - (((k + 1 : ℕ) : R) - (n : R)) * lam) * degEulerSeidel lam a k n +
            degEulerSeidel lam a k (n + 1) := by cases k <;> rfl

/-- Initial row $a_{0, n}(\lambda) = a_n$ of `degEulerSeidel`. -/
@[simp, grind =]
theorem degEulerSeidel_zero {R : Type*} [CommRing R] (lam : R) (a : ℕ → R) (n : ℕ) :
    degEulerSeidel lam a 0 n = a n := rfl

/-- Row recurrence of `degEulerSeidel`. -/
@[simp, grind =]
theorem degEulerSeidel_succ {R : Type*} [CommRing R] (lam : R) (a : ℕ → R) (k n : ℕ) :
    degEulerSeidel lam a (k + 1) n =
      (1 - (((k + 1 : ℕ) : R) - (n : R)) * lam) * degEulerSeidel lam a k n +
        degEulerSeidel lam a k (n + 1) := rfl

/-- At $\lambda = 0$, `degEulerSeidel` specializes to `eulerSeidel`. -/
@[simp]
theorem degEulerSeidel_zero_left {R : Type*} [CommRing R] (a : ℕ → R) (k n : ℕ) :
    degEulerSeidel 0 a k n = eulerSeidel a k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [ih]

private lemma degenerateDescFactorial_add_lam_succ {R : Type*} [CommRing R]
    (lam y : R) (m : ℕ) :
    degenerateDescFactorial lam (y + lam) (m + 1) =
      (y + lam) * degenerateDescFactorial lam y m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [degenerateDescFactorial_succ lam (y + lam) (m + 1), ih,
      degenerateDescFactorial_succ lam y m]; push_cast; ring

/-- General closed formula for every entry of the degenerate Euler–Seidel matrix:
$a_{k, n}(\lambda) = \sum_{j=0}^{k} \binom{k}{j} (1 + (n - 1)\lambda)_{k - j, \lambda} a_{n + j}$.
-/
theorem degEulerSeidel_eq_sum {R : Type*} [CommRing R] (lam : R) (a : ℕ → R) (k n : ℕ) :
    degEulerSeidel lam a k n =
      ∑ j ∈ Finset.range (k + 1),
        (k.choose j : R) * degenerateDescFactorial lam (1 + ((n : R) - 1) * lam) (k - j) *
          a (n + j) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    let y : R := 1 + ((n : R) - 1) * lam
    have hy1 : 1 + (((n + 1 : ℕ) : R) - 1) * lam = y + lam := by dsimp [y]; push_cast; ring
    rw [degEulerSeidel_succ, ih n, ih (n + 1)]; simp only [hy1]
    change (1 - (((k + 1 : ℕ) : R) - (n : R)) * lam) *
          (∑ j ∈ Finset.range (k + 1),
            (k.choose j : R) * degenerateDescFactorial lam y (k - j) * a (n + j)) +
        (∑ j ∈ Finset.range (k + 1),
          (k.choose j : R) * degenerateDescFactorial lam (y + lam) (k - j) * a (n + 1 + j)) =
      ∑ j ∈ Finset.range (k + 2),
        ((k + 1).choose j : R) * degenerateDescFactorial lam y (k + 1 - j) * a (n + j)
    rw [Finset.mul_sum,
      Finset.sum_range_succ' (fun j ↦ (1 - (((k + 1 : ℕ) : R) - (n : R)) * lam) *
        ((k.choose j : R) * degenerateDescFactorial lam y (k - j) * a (n + j))) k,
      Finset.sum_range_succ (fun j ↦
        (k.choose j : R) * degenerateDescFactorial lam (y + lam) (k - j) * a (n + 1 + j)) k,
      Finset.sum_range_succ (fun j ↦
        ((k + 1).choose j : R) * degenerateDescFactorial lam y (k + 1 - j) * a (n + j)) (k + 1),
      Finset.sum_range_succ' (fun j ↦
        ((k + 1).choose j : R) * degenerateDescFactorial lam y (k + 1 - j) * a (n + j)) k]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, add_zero,
      Nat.choose_self, Nat.sub_self, degenerateDescFactorial_zero, mul_one,
      Nat.succ_sub_succ_eq_sub]
    have hbot : (1 - (((k + 1 : ℕ) : R) - (n : R)) * lam) *
          (degenerateDescFactorial lam y k * a n) =
        degenerateDescFactorial lam y (k + 1) * a n := by
      rw [degenerateDescFactorial_succ]; dsimp [y]; push_cast; ring
    have hmid :
        (∑ j ∈ Finset.range k, (1 - (((k + 1 : ℕ) : R) - (n : R)) * lam) *
            ((k.choose (j + 1) : R) * degenerateDescFactorial lam y (k - (j + 1)) *
              a (n + (j + 1)))) +
          (∑ j ∈ Finset.range k, (k.choose j : R) *
            degenerateDescFactorial lam (y + lam) (k - j) * a (n + 1 + j)) =
          ∑ j ∈ Finset.range k, ((k + 1).choose (j + 1) : R) *
            degenerateDescFactorial lam y (k - j) * a (n + (j + 1)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j < k := Finset.mem_range.mp hj
      let m : ℕ := k - (j + 1)
      have hkj : k - j = m + 1 := by omega
      have habs : ((j + 1 : ℕ) : R) * (k.choose (j + 1) : R) =
          ((m + 1 : ℕ) : R) * (k.choose j : R) := by
        have hnat : (j + 1) * k.choose (j + 1) = (m + 1) * k.choose j := by
          have h := Nat.choose_succ_right_eq k j; rw [hkj] at h; linarith
        simpa [Nat.cast_mul] using congrArg (Nat.cast (R := R)) hnat
      have hch_sum : (k.choose (j + 1) : R) + (k.choose j : R) =
          ((k + 1).choose (j + 1) : R) := by
        simpa [Nat.cast_add, add_comm] using
          congrArg (Nat.cast (R := R)) (Nat.choose_succ_succ k j).symm
      rw [show n + 1 + j = n + (j + 1) by omega, hkj,
        degenerateDescFactorial_add_lam_succ lam y m, degenerateDescFactorial_succ lam y m]
      have hcoef :
          (1 - (((k + 1 : ℕ) : R) - (n : R)) * lam) * (k.choose (j + 1) : R) +
              (k.choose j : R) * (y + lam) =
            ((k + 1).choose (j + 1) : R) * (y - (m : R) * lam) := by
        have hk1 : ((k + 1 : ℕ) : R) = ((j + 1 : ℕ) : R) + ((m + 1 : ℕ) : R) := by
          simpa [Nat.cast_add] using
            congrArg (Nat.cast (R := R)) (show k + 1 = (j + 1) + (m + 1) by omega)
        dsimp [y]; rw [hk1, ← hch_sum]; push_cast at habs ⊢; linear_combination -lam * habs
      linear_combination degenerateDescFactorial lam y m * a (n + (j + 1)) * hcoef
    rw [hbot, show n + 1 + k = n + (k + 1) by omega]; linear_combination hmid

/-- Zeroth-column formula
$a_{n, 0}(\lambda) = \sum_{k=0}^{n} \binom{n}{k} (1 - \lambda)_{n - k, \lambda} a_k$. -/
theorem degEulerSeidel_col_zero {R : Type*} [CommRing R] (lam : R) (a : ℕ → R) (n : ℕ) :
    degEulerSeidel lam a n 0 =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : R) * degenerateDescFactorial lam (1 - lam) (n - k) * a k := by
  simpa [sub_eq_add_neg, add_comm] using degEulerSeidel_eq_sum lam a n 0

private lemma degBinomial_transform_inv {R : Type*} [CommRing R] (lam x : R) (a b : ℕ → R)
    (hb : ∀ n, b n = ∑ k ∈ Finset.range (n + 1),
      (n.choose k : R) * degenerateDescFactorial lam x (n - k) * a k) (n : ℕ) :
    a n = ∑ k ∈ Finset.range (n + 1),
      (n.choose k : R) * degenerateDescFactorial lam (-x) (n - k) * b k := by
  symm
  have horth (j : ℕ) (hjn : j ≤ n) :
      ∑ k ∈ Finset.range (n + 1), (n.choose k : R) * (k.choose j : R) *
        degenerateDescFactorial lam (-x) (n - k) *
        degenerateDescFactorial lam x (k - j) = if j = n then 1 else 0 := by
    rw [show n + 1 = j + (n - j + 1) by omega, Finset.sum_range_add,
      Finset.sum_eq_zero fun k hk ↦ by simp [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hk)],
      zero_add]
    have hchu : ∑ r ∈ Finset.range (n - j + 1),
        (n.choose (j + r) : R) * ((j + r).choose j : R) *
          degenerateDescFactorial lam (-x) (n - (j + r)) *
          degenerateDescFactorial lam x (j + r - j) =
        (n.choose j : R) * degenerateDescFactorial lam (x + -x) (n - j) := by
      rw [degenerateDescFactorial_add, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hch : n.choose (j + r) * (j + r).choose j = n.choose j * (n - j).choose r := by
        simpa [Nat.add_sub_cancel_left] using
          Nat.choose_mul (n := n) (k := j + r) (s := j) (Nat.le_add_right j r)
      rw [Nat.add_sub_cancel_left, show n - (j + r) = n - j - r by omega,
        ← Nat.cast_mul, hch, Nat.cast_mul]; ring
    rw [hchu, add_neg_cancel]
    by_cases hjeq : j = n
    · subst hjeq; simp
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n - j ≠ 0)
      simp [hjeq, hm]
  calc
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : R) * degenerateDescFactorial lam (-x) (n - k) * b k
      = ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
          (n.choose k : R) * (k.choose j : R) *
            degenerateDescFactorial lam (-x) (n - k) *
            degenerateDescFactorial lam x (k - j) * a j := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [hb k, Finset.mul_sum, Finset.sum_subset (Finset.range_mono (by omega : k + 1 ≤ n + 1))
          fun j _ hj ↦ by simp [Nat.choose_eq_zero_of_lt (by simp at hj; omega : k < j)]]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ j ∈ Finset.range (n + 1), (if j = n then (1 : R) else 0) * a j := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j hj ↦ by
          rw [← Finset.sum_mul, horth j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
    _ = a n := by simp [ite_mul]

/-- Bidirectional degenerate Euler–Seidel binomial inversion over any commutative ring $R$. -/
theorem degEulerSeidel_inversion_iff {R : Type*} [CommRing R] (lam : R) (a b : ℕ → R) :
    (∀ n, b n = ∑ k ∈ Finset.range (n + 1),
        (n.choose k : R) * degenerateDescFactorial lam (1 - lam) (n - k) * a k) ↔
      (∀ n, a n = ∑ k ∈ Finset.range (n + 1),
        (n.choose k : R) * degenerateDescFactorial lam (lam - 1) (n - k) * b k) := by
  constructor
  · intro hb n; simpa [neg_sub] using degBinomial_transform_inv lam (1 - lam) a b hb n
  · intro ha n; simpa [neg_sub] using degBinomial_transform_inv lam (lam - 1) b a ha n

/-- Degenerate Seidel exponential generating function identity
$\sum_{n=0}^{\infty} a_{n, 0}(\lambda) \frac{X^n}{n!} =
e_\lambda^{1 - \lambda}(X) \sum_{n=0}^{\infty} a_{0, n}(\lambda) \frac{X^n}{n!}$. -/
theorem egf_degEulerSeidel_col_zero {R : Type*} [CommRing R] [Algebra ℚ R]
    (lam : R) (a : ℕ → R) :
    PowerSeries.egf (fun n ↦ degEulerSeidel lam a n 0) =
      PowerSeries.degExp lam (1 - lam) * PowerSeries.egf a := by
  rw [degExp_eq_egf, PowerSeries.egf_mul]; congr 1; ext n
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, degEulerSeidel_col_zero,
    ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [show n + 1 - 1 - k = n - k by omega, Nat.sub_sub_self hkn, Nat.choose_symm hkn]

/-- Equivalence between the degenerate binomial transform relation and the degenerate Seidel
exponential generating function relation
$\overline{A}_\lambda(X) = e_\lambda^{1 - \lambda}(X) A_\lambda(X)$. -/
theorem egf_eq_degExp_mul_iff {R : Type*} [CommRing R] [Algebra ℚ R]
    (lam : R) (a b : ℕ → R) :
    (∀ n, b n = ∑ k ∈ Finset.range (n + 1),
        (n.choose k : R) * degenerateDescFactorial lam (1 - lam) (n - k) * a k) ↔
      PowerSeries.egf b = PowerSeries.degExp lam (1 - lam) * PowerSeries.egf a := by
  rw [← egf_degEulerSeidel_col_zero, PowerSeries.egf_eq_iff, funext_iff]
  simp only [degEulerSeidel_col_zero]

end EulerSeidel

/-! ### Classic Morgan–Voyce polynomials -/

section MorganVoyce

/-- Mutual recursive definition of the classic Morgan–Voyce polynomial pair
$(b_n(X), B_n(X)) \in R[X] \times R[X]$ over a commutative ring $R$. -/
@[expose] noncomputable def morganVoycePair (R : Type*) [CommRing R] : ℕ → R[X] × R[X]
  | 0 => (1, 1)
  | n + 1 =>
      (Polynomial.X * (morganVoycePair R n).2 + (morganVoycePair R n).1,
       (Polynomial.X + 1) * (morganVoycePair R n).2 + (morganVoycePair R n).1)

/-- The classic Morgan–Voyce polynomial $b_n(X) \in R[X]$. -/
@[expose] noncomputable def morganVoyceLower (R : Type*) [CommRing R] (n : ℕ) : R[X] :=
  (morganVoycePair R n).1

/-- The classic Morgan–Voyce polynomial $B_n(X) \in R[X]$. -/
@[expose] noncomputable def morganVoyceUpper (R : Type*) [CommRing R] (n : ℕ) : R[X] :=
  (morganVoycePair R n).2

/-- Pattern-matching characterization of `morganVoycePair`. -/
theorem morganVoycePair_def (R : Type*) [CommRing R] (n : ℕ) :
    morganVoycePair R n =
      match n with
      | 0 => (1, 1)
      | n + 1 =>
          (Polynomial.X * (morganVoycePair R n).2 + (morganVoycePair R n).1,
           (Polynomial.X + 1) * (morganVoycePair R n).2 + (morganVoycePair R n).1) := by
  cases n <;> rfl

/-- Definitional unfolding of `morganVoyceLower`. -/
theorem morganVoyceLower_def (R : Type*) [CommRing R] (n : ℕ) :
    morganVoyceLower R n = (morganVoycePair R n).1 := rfl

/-- Definitional unfolding of `morganVoyceUpper`. -/
theorem morganVoyceUpper_def (R : Type*) [CommRing R] (n : ℕ) :
    morganVoyceUpper R n = (morganVoycePair R n).2 := rfl

/-- Base value $b_0(X) = 1$. -/
@[simp, grind =]
theorem morganVoyceLower_zero (R : Type*) [CommRing R] : morganVoyceLower R 0 = 1 := rfl

/-- Base value $B_0(X) = 1$. -/
@[simp, grind =]
theorem morganVoyceUpper_zero (R : Type*) [CommRing R] : morganVoyceUpper R 0 = 1 := rfl

/-- Successor recurrence $b_{n + 1}(X) = X B_n(X) + b_n(X)$. -/
@[simp, grind =]
theorem morganVoyceLower_succ (R : Type*) [CommRing R] (n : ℕ) :
    morganVoyceLower R (n + 1) = Polynomial.X * morganVoyceUpper R n + morganVoyceLower R n := rfl

/-- Successor recurrence $B_{n + 1}(X) = (X + 1) B_n(X) + b_n(X)$. -/
@[simp, grind =]
theorem morganVoyceUpper_succ (R : Type*) [CommRing R] (n : ℕ) :
    morganVoyceUpper R (n + 1) =
      (Polynomial.X + 1) * morganVoyceUpper R n + morganVoyceLower R n := rfl

/-- Predecessor-indexed recurrence $b_n(X) = X B_{n - 1}(X) + b_{n - 1}(X)$ for $n \ge 1$. -/
theorem morganVoyceLower_eq_of_pos (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    morganVoyceLower R n =
      Polynomial.X * morganVoyceUpper R (n - 1) + morganVoyceLower R (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; rfl

/-- Predecessor-indexed recurrence $B_n(X) = (X + 1) B_{n - 1}(X) + b_{n - 1}(X)$ for
$n \ge 1$. -/
theorem morganVoyceUpper_eq_of_pos (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    morganVoyceUpper R n =
      (Polynomial.X + 1) * morganVoyceUpper R (n - 1) + morganVoyceLower R (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; rfl

/-- Difference relation $b_n(X) = B_n(X) - B_{n - 1}(X)$ for all $n \ge 1$. -/
theorem morganVoyceLower_eq_sub (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    morganVoyceLower R n = morganVoyceUpper R n - morganVoyceUpper R (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [morganVoyceLower_succ, morganVoyceUpper_succ, Nat.add_sub_cancel]; ring

/-- Three-term Chebyshev-type recurrence $B_{n + 1}(X) = (X + 2) B_n(X) - B_{n - 1}(X)$ for
$n \ge 1$. -/
theorem morganVoyceUpper_succ_eq (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    morganVoyceUpper R (n + 1) =
      (Polynomial.X + 2) * morganVoyceUpper R n - morganVoyceUpper R (n - 1) := by
  rw [morganVoyceUpper_succ, morganVoyceLower_eq_sub R hn]; ring

private lemma coeff_morganVoyce_pair (R : Type*) [CommRing R] (n : ℕ) :
    (∀ k, (morganVoyceLower R n).coeff k =
        if k ≤ n then ((n + k).choose (n - k) : R) else 0) ∧
      (∀ k, (morganVoyceUpper R n).coeff k =
        if k ≤ n then ((n + k + 1).choose (n - k) : R) else 0) := by
  induction n with
  | zero => constructor <;> intro k <;> cases k <;> simp [Polynomial.coeff_one]
  | succ n ih =>
    obtain ⟨ihL, ihU⟩ := ih
    have hL (k : ℕ) : (morganVoyceLower R (n + 1)).coeff k =
        if k ≤ n + 1 then ((n + 1 + k).choose (n + 1 - k) : R) else 0 := by
      rw [morganVoyceLower_succ, Polynomial.coeff_add]
      cases k with
      | zero => rw [Polynomial.coeff_X_mul_zero, zero_add, ihL 0]; simp
      | succ j =>
        rw [Polynomial.coeff_X_mul, ihU j, ihL (j + 1)]
        rcases lt_trichotomy j n with hlt | rfl | hgt
        · rw [ite_eq_left hlt.le, ite_eq_left (by omega : j + 1 ≤ n),
            ite_eq_left (by omega : j + 1 ≤ n + 1), Nat.succ_sub_succ_eq_sub,
            show n + (j + 1) = n + j + 1 by omega,
            show n + 1 + (j + 1) = (n + j + 1) + 1 by omega,
            show n - j = (n - (j + 1)) + 1 by omega, ← Nat.cast_add, add_comm,
            ← Nat.choose_succ_succ]
        · simp
        · simp [show ¬ j ≤ n by omega, show ¬ j + 1 ≤ n by omega, show ¬ j + 1 ≤ n + 1 by omega]
    refine ⟨hL, fun k ↦ ?_⟩
    have hU_rel : morganVoyceUpper R (n + 1) =
        morganVoyceUpper R n + morganVoyceLower R (n + 1) := by
      rw [morganVoyceUpper_succ, morganVoyceLower_succ]; ring
    rw [hU_rel, Polynomial.coeff_add, ihU k, hL k]
    rcases lt_trichotomy k (n + 1) with hlt | rfl | hgt
    · rw [ite_eq_left (by omega : k ≤ n), ite_eq_left hlt.le, ite_eq_left hlt.le,
        show n + 1 + k = n + k + 1 by omega, show n + 1 - k = (n - k) + 1 by omega,
        ← Nat.cast_add, ← Nat.choose_succ_succ]
    · simp
    · simp [show ¬ k ≤ n by omega, show ¬ k ≤ n + 1 by omega]

/-- Explicit binomial coefficient formula $b_n(X) = \sum_{k=0}^{n} \binom{n + k}{n - k} X^k$. -/
theorem morganVoyceLower_eq_sum (R : Type*) [CommRing R] (n : ℕ) :
    morganVoyceLower R n =
      ∑ k ∈ Finset.range (n + 1), Polynomial.C ((n + k).choose (n - k) : R) * Polynomial.X ^ k := by
  ext k
  rw [(coeff_morganVoyce_pair R n).1 k, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_range, Nat.lt_succ_iff]

/-- Explicit binomial coefficient formula $B_n(X) = \sum_{k=0}^{n} \binom{n + k + 1}{n - k} X^k$. -/
theorem morganVoyceUpper_eq_sum (R : Type*) [CommRing R] (n : ℕ) :
    morganVoyceUpper R n =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C ((n + k + 1).choose (n - k) : R) * Polynomial.X ^ k := by
  ext k
  rw [(coeff_morganVoyce_pair R n).2 k, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_range, Nat.lt_succ_iff]

/-- Ring homomorphisms commute with `morganVoyceLower`. -/
@[simp]
theorem map_morganVoyceLower {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ) :
    (morganVoyceLower R n).map f = morganVoyceLower S n := by
  rw [morganVoyceLower_eq_sum, morganVoyceLower_eq_sum, Polynomial.map_sum]; simp

/-- Ring homomorphisms commute with `morganVoyceUpper`. -/
@[simp]
theorem map_morganVoyceUpper {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ) :
    (morganVoyceUpper R n).map f = morganVoyceUpper S n := by
  rw [morganVoyceUpper_eq_sum, morganVoyceUpper_eq_sum, Polynomial.map_sum]; simp

/-- Non-vacuity and separation witness on `ℚ`, `ℚ[X]`, and `ℚ⟦X⟧` for the Section 2 preliminary
constructions. -/
theorem exists_preliminaries_witness :
    Nontrivial ℚ ∧ Nontrivial ℚ[X] ∧ Nontrivial ℚ⟦X⟧ ∧
      Combinatorics.degUnsignedStirlingFirst (2 : ℚ) 2 1 = -1 ∧
      Combinatorics.degUnsignedStirlingFirst (0 : ℚ) 2 1 = 1 ∧
      degEulerSeidel (2 : ℚ) (fun _ ↦ 1) 1 0 = 0 ∧ eulerSeidel (fun _ : ℕ ↦ (1 : ℚ)) 1 0 = 2 ∧
      (morganVoyceLower ℚ 2).eval 1 = 5 ∧ (morganVoyceUpper ℚ 2).eval 1 = 8 := by
  refine ⟨inferInstance, inferInstance, inferInstance, ?_, by simp [Nat.stirlingFirst],
    by norm_num, by norm_num, by norm_num, by norm_num⟩
  norm_num [Combinatorics.degUnsignedStirlingFirst_succ_succ,
    Combinatorics.degUnsignedStirlingFirst_zero_zero]

end MorganVoyce

end Papers.arxiv_2607_13489
