module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianxi Mao, Lijie Wang, "The Narayana
   transformation", arXiv:2607.01572, https://arxiv.org/abs/2607.01572v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Interlacing.Basic
public import PaperLib.Analysis.OrthogonalPolynomials.Jacobi
public import PaperLib.Combinatorics.Enumerative.Narayana
public import Mathlib.RingTheory.Polynomial.Pochhammer

public import PaperLib.Analysis.OrthogonalPolynomials.JacobiZeros

/-!
# Generalized Narayana Numbers, Polynomials, and Jacobi Root Localization

Formalizes the definitions and basic properties of the type-$A$, type-$B$, and $(n, m)$-generalized
Narayana numbers and polynomials from Sections 1 and 2 of Jianxi Mao and Lijie Wang, *The Narayana
transformation* (`arXiv:2607.01572`), including the binomial-factorial coefficient formula,
palindromic coefficient symmetry, specializations at $m = 1$ and $m = 0$, the exact Jacobi
polynomial identity, and nonpositive real-rootedness of $N_{n,m}(x)$.

## Main declarations

- `narayanaA`, `narayanaB`, `narayanaAPoly`, `narayanaBPoly` (type-$A$ and type-$B$ Narayana
  numbers and polynomials, linked directly to `Nat.narayanaNumber` and
  `Polynomial.modNarayanaPoly`).
- `narayanaGenCoeff`, `narayanaGenPoly` (generalized Narayana coefficients $N_m(n, k)$ and
  polynomials $N_{n,m}(X)$).
- `narayanaGenCoeff_eq_choose_mul_factorial`, `narayanaGenCoeff_symm`,
  `narayanaGenPoly_one_eq_narayanaAPoly`, `narayanaGenPoly_zero_eq_narayanaBPoly`.
- `eval_jacobiPoly_eq_mul_narayanaGenPoly`, `narayanaGenPoly_eq_jacobiReciprocalPoly`,
  `isNonposRealRooted_narayanaGenPoly`, `nodup_and_neg_roots_narayanaGenPoly`.

## Source correspondence

- `MW-Narayana.tex` (`arXiv:2607.01572`):
  - `\eqref{NAB}`: `narayanaA`, `narayanaB`, `narayanaAPoly`, `narayanaBPoly`.
  - `\eqref{eqf}`: `narayanaGenCoeff`, `narayanaGenPoly`, `narayanaGenPoly_one_eq_narayanaAPoly`,
    `narayanaGenPoly_zero_eq_narayanaBPoly`.
  - `\eqref{GM}` & Lemma 2.1 (`\ref{sym}`): `narayanaGenCoeff_eq_choose_mul_factorial`,
    `narayanaGenCoeff_symm`.
  - Lemma 2.2 (`\ref{DJJ}`): `eval_jacobiPoly_eq_mul_narayanaGenPoly`,
    `narayanaGenPoly_eq_jacobiReciprocalPoly`, `isNonposRealRooted_narayanaGenPoly`,
    `nodup_and_neg_roots_narayanaGenPoly`.

## Formalization Notes

None.
-/

public section

open Finset Polynomial PaperLib PaperLib.Polynomial

namespace Papers.arxiv_2607_01572

/-! ### Type-A, Type-B, and generalized Narayana numbers and polynomials -/

section Definitions

/-- Type-$A$ Narayana number `N_A(n, k) = (1 / (n + 1)) * C(n + 1, k) * C(n + 1, k + 1)`,
matching `Nat.narayanaNumber (n + 1) (k + 1)`. -/
noncomputable def narayanaA (n k : ℕ) : ℝ :=
  (Nat.narayanaNumber (n + 1) (k + 1) : ℝ)

lemma narayanaA_def (n k : ℕ) :
    narayanaA n k = (Nat.narayanaNumber (n + 1) (k + 1) : ℝ) := by rfl

/-- Closed-form binomial expression for `narayanaA n k`. -/
@[simp] lemma narayanaA_eq_choose_mul_choose (n k : ℕ) :
    narayanaA n k =
      ((n : ℝ) + 1)⁻¹ * ((n + 1).choose k : ℝ) * ((n + 1).choose (k + 1) : ℝ) := by
  rw [narayanaA_def]
  have hmul := Nat.mul_narayanaNumber (n := n + 1) (k := k + 1) (Nat.succ_pos k)
  rw [Nat.add_sub_cancel] at hmul
  have hmulR : ((n : ℝ) + 1) * (Nat.narayanaNumber (n + 1) (k + 1) : ℝ) =
      ((n + 1).choose (k + 1) : ℝ) * ((n + 1).choose k : ℝ) := by
    exact_mod_cast hmul
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hn1]
  linarith

/-- Type-$B$ Narayana number `N_B(n, k) = C(n, k)^2`. -/
def narayanaB (n k : ℕ) : ℝ :=
  ((n.choose k : ℝ) ^ 2)

lemma narayanaB_def (n k : ℕ) : narayanaB n k = ((n.choose k : ℝ) ^ 2) := by rfl

/-- Type-$B$ Narayana numbers vanish for `n < k`. -/
@[simp] lemma narayanaB_eq_zero_of_lt {n k : ℕ} (hk : n < k) : narayanaB n k = 0 := by
  simp [narayanaB_def, Nat.choose_eq_zero_of_lt hk]

/-- Type-$A$ Narayana polynomial `N_n^A(X)`, identified with `Polynomial.modNarayanaPoly n`. -/
noncomputable def narayanaAPoly (n : ℕ) : ℝ[X] :=
  Polynomial.modNarayanaPoly n

lemma narayanaAPoly_def (n : ℕ) : narayanaAPoly n = Polynomial.modNarayanaPoly n := by rfl

@[simp] lemma coeff_narayanaAPoly (n k : ℕ) : (narayanaAPoly n).coeff k = narayanaA n k := by
  rw [narayanaAPoly_def, coeff_modNarayanaPoly, narayanaA_def]

/-- Type-$A$ Narayana polynomial expanded as a sum with `narayanaA` coefficients. -/
lemma narayanaAPoly_eq_sum (n : ℕ) :
    narayanaAPoly n = ∑ k ∈ range (n + 1), C (narayanaA n k) * X ^ k := by
  rw [narayanaAPoly_def, modNarayanaPoly_def]; rfl

/-- Type-$B$ Narayana polynomial `N_n^B(X) = ∑_{k=0}^n C(n, k)^2 X^k`. -/
noncomputable def narayanaBPoly (n : ℕ) : ℝ[X] :=
  ∑ k ∈ range (n + 1), C (narayanaB n k) * X ^ k

lemma narayanaBPoly_def (n : ℕ) :
    narayanaBPoly n = ∑ k ∈ range (n + 1), C (narayanaB n k) * X ^ k := by rfl

@[simp] lemma coeff_narayanaBPoly (n k : ℕ) : (narayanaBPoly n).coeff k = narayanaB n k := by
  rw [narayanaBPoly_def, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  by_cases hkn : k ≤ n
  · rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [hjk.symm]
    · intro hk; exact (hk (mem_range.mpr (Nat.lt_succ_of_le hkn))).elim
  · rw [Finset.sum_eq_zero fun j hj ↦ ?_, narayanaB_eq_zero_of_lt (Nat.lt_of_not_ge hkn)]
    have := mem_range.mp hj
    simp [show k ≠ j by omega]

/-- Coefficient `N_m(n, k) = (-n)_k (-n - m)_k / ((m + 1)_k k!)` of the generalized Narayana
polynomial `N_{n,m}(X)`. -/
noncomputable def narayanaGenCoeff (m n k : ℕ) : ℝ :=
  (ascPochhammer ℝ k).eval (-(n : ℝ)) * (ascPochhammer ℝ k).eval (-((n : ℝ) + m)) /
    ((ascPochhammer ℝ k).eval ((m : ℝ) + 1) * (k.factorial : ℝ))

lemma narayanaGenCoeff_def (m n k : ℕ) :
    narayanaGenCoeff m n k =
      (ascPochhammer ℝ k).eval (-(n : ℝ)) * (ascPochhammer ℝ k).eval (-((n : ℝ) + m)) /
        ((ascPochhammer ℝ k).eval ((m : ℝ) + 1) * (k.factorial : ℝ)) := by rfl

/-- Generalized Narayana polynomial `N_{n,m}(X) = ∑_{k=0}^n N_m(n, k) X^k`. -/
noncomputable def narayanaGenPoly (n m : ℕ) : ℝ[X] :=
  ∑ k ∈ range (n + 1), C (narayanaGenCoeff m n k) * X ^ k

lemma narayanaGenPoly_def (n m : ℕ) :
    narayanaGenPoly n m = ∑ k ∈ range (n + 1), C (narayanaGenCoeff m n k) * X ^ k := by rfl

@[simp] lemma coeff_narayanaGenPoly (n m k : ℕ) :
    (narayanaGenPoly n m).coeff k = if k ≤ n then narayanaGenCoeff m n k else 0 := by
  rw [narayanaGenPoly_def, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  by_cases hkn : k ≤ n
  · rw [ite_eq_left hkn, Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [hjk.symm]
    · intro hk; exact (hk (mem_range.mpr (Nat.lt_succ_of_le hkn))).elim
  · rw [ite_eq_right hkn]
    exact Finset.sum_eq_zero fun j hj ↦ by
      have := mem_range.mp hj; simp [show k ≠ j by omega]

end Definitions

/-! ### Factorial formula, symmetry, and specializations -/

section CombinatorialIdentities

private lemma ascPochhammer_eval_eq_prod (x : ℝ) (k : ℕ) :
    (ascPochhammer ℝ k).eval x = ∏ j ∈ range k, (x + (j : ℝ)) := by
  induction k with
  | zero => simp
  | succ k ih => rw [ascPochhammer_succ_eval, ih, prod_range_succ]

private lemma ascPochhammer_eval_neg_natCast (n k : ℕ) (hkn : k ≤ n) :
    (ascPochhammer ℝ k).eval (-(n : ℝ)) * ((n - k).factorial : ℝ) =
      (-1 : ℝ) ^ k * (n.factorial : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : k ≤ n := by omega
    rw [ascPochhammer_succ_eval]
    have hstep : -(n : ℝ) + (k : ℝ) = -((n - k : ℕ) : ℝ) := by
      rw [Nat.cast_sub hk]; ring
    have hfac : ((n - k : ℕ).factorial : ℝ) =
        ((n - k : ℕ) : ℝ) * ((n - (k + 1)).factorial : ℝ) := by
      have h := Nat.mul_factorial_pred (by omega : n - k ≠ 0)
      rw [show n - k - 1 = n - (k + 1) by omega] at h
      exact_mod_cast h.symm
    have ihk := ih hk
    calc (ascPochhammer ℝ k).eval (-(n : ℝ)) * (-(n : ℝ) + (k : ℝ)) *
          ((n - (k + 1)).factorial : ℝ)
        = (ascPochhammer ℝ k).eval (-(n : ℝ)) * -(((n - k : ℕ) : ℝ) *
            ((n - (k + 1)).factorial : ℝ)) := by rw [hstep]; ring
      _ = (ascPochhammer ℝ k).eval (-(n : ℝ)) * (-((n - k : ℕ).factorial : ℝ)) := by
            rw [← hfac]
      _ = -((ascPochhammer ℝ k).eval (-(n : ℝ)) * ((n - k).factorial : ℝ)) := by ring
      _ = -((-1 : ℝ) ^ k * (n.factorial : ℝ)) := by rw [ihk]
      _ = (-1 : ℝ) ^ (k + 1) * (n.factorial : ℝ) := by rw [pow_succ]; ring

private lemma ascPochhammer_eval_neg_natCast_eq_zero {n k : ℕ} (hnk : n < k) :
    (ascPochhammer ℝ k).eval (-(n : ℝ)) = 0 := by
  rw [ascPochhammer_eval_eq_prod]
  exact Finset.prod_eq_zero (mem_range.mpr hnk) (by ring)

private lemma ascPochhammer_eval_natCast_add_one (m k : ℕ) :
    (ascPochhammer ℝ k).eval ((m : ℝ) + 1) * (m.factorial : ℝ) = ((m + k).factorial : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval]
    have hfac : (m + (k + 1)).factorial = (m + k + 1) * (m + k).factorial := by
      rw [← add_assoc, Nat.factorial_succ]
    calc (ascPochhammer ℝ k).eval ((m : ℝ) + 1) * ((m : ℝ) + 1 + (k : ℝ)) * (m.factorial : ℝ)
        = ((m : ℝ) + (k : ℝ) + 1) *
            ((ascPochhammer ℝ k).eval ((m : ℝ) + 1) * (m.factorial : ℝ)) := by ring
      _ = ((m : ℝ) + (k : ℝ) + 1) * ((m + k).factorial : ℝ) := by rw [ih]
      _ = ((m + (k + 1)).factorial : ℝ) := by
            have := congrArg (Nat.cast (R := ℝ)) hfac; push_cast at this ⊢; linarith

/-- If `n < k`, then `narayanaGenCoeff m n k = 0`. -/
@[simp] lemma narayanaGenCoeff_eq_zero_of_lt {m n k : ℕ} (hnk : n < k) :
    narayanaGenCoeff m n k = 0 := by
  rw [narayanaGenCoeff_def, ascPochhammer_eval_neg_natCast_eq_zero hnk]; simp

/-- Coefficient of `X^k` in `narayanaGenPoly n m` equals `narayanaGenCoeff m n k` for all `k`. -/
lemma coeff_narayanaGenPoly_eq (n m k : ℕ) :
    (narayanaGenPoly n m).coeff k = narayanaGenCoeff m n k := by
  rw [coeff_narayanaGenPoly]
  split_ifs with hkn
  · rfl
  · exact (narayanaGenCoeff_eq_zero_of_lt (Nat.lt_of_not_ge hkn)).symm

/-- Explicit binomial-factorial formula for `narayanaGenCoeff m n k` when `k ≤ n`. -/
theorem narayanaGenCoeff_eq_choose_mul_factorial (m n k : ℕ) (hkn : k ≤ n) :
    narayanaGenCoeff m n k =
      (n.choose k : ℝ) * (((n + m).factorial * m.factorial : ℕ) : ℝ) /
        (((m + k).factorial * (n + m - k).factorial : ℕ) : ℝ) := by
  rw [narayanaGenCoeff_def]
  have h1 := ascPochhammer_eval_neg_natCast n k hkn
  have h2 := ascPochhammer_eval_neg_natCast (n + m) k (by omega)
  have h3 := ascPochhammer_eval_natCast_add_one m k
  have hden2 : (k.factorial : ℝ) ≠ 0 := by positivity
  have hden3 : ((m + k).factorial : ℝ) ≠ 0 := by positivity
  have hden4 : ((n + m - k).factorial : ℝ) ≠ 0 := by positivity
  have hden5 : ((n - k).factorial : ℝ) ≠ 0 := by positivity
  have hden6 : (m.factorial : ℝ) ≠ 0 := by positivity
  have hch : (n.choose k : ℝ) =
      (n.factorial : ℝ) / ((k.factorial : ℝ) * ((n - k).factorial : ℝ)) := by
    refine (eq_div_iff (by positivity)).mpr ?_
    rw [← mul_assoc]
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have hnm : -((n : ℝ) + (m : ℝ)) = -(((n + m : ℕ) : ℝ)) := by push_cast; ring
  have hm_eq : (ascPochhammer ℝ k).eval ((m : ℝ) + 1) =
      ((m + k).factorial : ℝ) / (m.factorial : ℝ) := (eq_div_iff hden6).mpr h3
  have hn_eq : (ascPochhammer ℝ k).eval (-(n : ℝ)) =
      (-1 : ℝ) ^ k * (n.factorial : ℝ) / ((n - k).factorial : ℝ) := (eq_div_iff hden5).mpr h1
  have hnm_eq : (ascPochhammer ℝ k).eval (-((n : ℝ) + m)) =
      (-1 : ℝ) ^ k * ((n + m).factorial : ℝ) / ((n + m - k).factorial : ℝ) := by
    rw [hnm]; exact (eq_div_iff hden4).mpr h2
  have hpow : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  rw [hm_eq, hn_eq, hnm_eq, hch]
  push_cast
  field_simp [hden2, hden3, hden4, hden5, hden6]
  rw [sq]; exact hpow

/-- Positivity of `narayanaGenCoeff m n k` when `k ≤ n`. -/
lemma narayanaGenCoeff_pos {m n k : ℕ} (hkn : k ≤ n) : 0 < narayanaGenCoeff m n k := by
  rw [narayanaGenCoeff_eq_choose_mul_factorial m n k hkn]
  have hch : (0 : ℝ) < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkn)
  have hf1 : (0 : ℝ) < (((n + m).factorial * m.factorial : ℕ) : ℝ) := by positivity
  have hf2 : (0 : ℝ) < (((m + k).factorial * (n + m - k).factorial : ℕ) : ℝ) := by positivity
  exact div_pos (mul_pos hch hf1) hf2

/-- Nonnegativity of `narayanaGenCoeff m n k` for all `m n k`. -/
lemma narayanaGenCoeff_nonneg (m n k : ℕ) : 0 ≤ narayanaGenCoeff m n k := by
  rcases le_or_gt k n with hkn | hnk
  · exact (narayanaGenCoeff_pos hkn).le
  · rw [narayanaGenCoeff_eq_zero_of_lt hnk]

/-- `narayanaGenCoeff m n 0 = 1`. -/
@[simp] lemma narayanaGenCoeff_zero (m n : ℕ) : narayanaGenCoeff m n 0 = 1 := by
  simp [narayanaGenCoeff_def]

/-- `narayanaGenCoeff m n n = 1`. -/
@[simp] lemma narayanaGenCoeff_self (m n : ℕ) : narayanaGenCoeff m n n = 1 := by
  rw [narayanaGenCoeff_eq_choose_mul_factorial m n n le_rfl, Nat.choose_self, Nat.cast_one,
    one_mul, Nat.add_sub_cancel_left, add_comm n m, mul_comm ((m + n).factorial : ℕ) _]
  exact div_self (by positivity)

/-- Palindromic coefficient symmetry for `narayanaGenPoly`: `N_m(n, k) = N_m(n, n - k)` for
`k ≤ n`. -/
theorem narayanaGenCoeff_symm {m n k : ℕ} (hkn : k ≤ n) :
    narayanaGenCoeff m n k = narayanaGenCoeff m n (n - k) := by
  rw [narayanaGenCoeff_eq_choose_mul_factorial m n k hkn,
    narayanaGenCoeff_eq_choose_mul_factorial m n (n - k) (Nat.sub_le n k),
    Nat.choose_symm hkn, show n + m - (n - k) = m + k by omega,
    show m + (n - k) = n + m - k by omega,
    Nat.mul_comm ((n + m - k).factorial) ((m + k).factorial)]

/-- Specialization `N_{n, 1}(X) = N_n^A(X)` (type-$A$ Narayana polynomial). -/
@[simp] theorem narayanaGenPoly_one_eq_narayanaAPoly (n : ℕ) :
    narayanaGenPoly n 1 = narayanaAPoly n := by
  ext k; rw [coeff_narayanaGenPoly_eq, coeff_narayanaAPoly]
  by_cases hkn : k ≤ n
  · rw [narayanaGenCoeff_eq_choose_mul_factorial 1 n k hkn, narayanaA_eq_choose_mul_choose]
    have hch1 : ((n + 1).choose k : ℝ) =
        ((n + 1).factorial : ℝ) / ((k.factorial : ℝ) * ((n + 1 - k).factorial : ℝ)) := by
      refine (eq_div_iff (by positivity)).mpr ?_
      rw [← mul_assoc]
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ n + 1)
    have hch2 : ((n + 1).choose (k + 1) : ℝ) =
        ((n + 1).factorial : ℝ) / (((k + 1).factorial : ℝ) * ((n - k).factorial : ℝ)) := by
      refine (eq_div_iff (by positivity)).mpr ?_
      rw [← mul_assoc]
      have := Nat.choose_mul_factorial_mul_factorial (by omega : k + 1 ≤ n + 1)
      rw [Nat.succ_sub_succ_eq_sub] at this; exact_mod_cast this
    have hch3 : (n.choose k : ℝ) =
        (n.factorial : ℝ) / ((k.factorial : ℝ) * ((n - k).factorial : ℝ)) := by
      refine (eq_div_iff (by positivity)).mpr ?_
      rw [← mul_assoc]
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
    have hfn1 : ((n : ℝ) + 1) * (n.factorial : ℝ) = ((n + 1).factorial : ℝ) := by
      exact_mod_cast (Nat.factorial_succ n).symm
    have hden : ((n : ℝ) + 1) ≠ 0 := by positivity
    have hd1 : ((k + 1).factorial : ℝ) ≠ 0 := by positivity
    have hd2 : ((n + 1 - k).factorial : ℝ) ≠ 0 := by positivity
    have hd3 : (k.factorial : ℝ) ≠ 0 := by positivity
    have hd4 : ((n - k).factorial : ℝ) ≠ 0 := by positivity
    have h1k : (1 : ℕ) + k = k + 1 := by omega
    rw [h1k, hch1, hch2, hch3]
    push_cast
    simp only [Nat.factorial_one]
    field_simp [hden, hd1, hd2, hd3, hd4]
    rw [← hfn1]
    ring
  · have hlt : n < k := Nat.lt_of_not_ge hkn
    rw [narayanaGenCoeff_eq_zero_of_lt hlt, narayanaA_def,
      Nat.narayanaNumber_eq_zero_of_lt (by omega : n + 1 < k + 1), Nat.cast_zero]

/-- Specialization `N_{n, 0}(X) = N_n^B(X)` (type-$B$ Narayana polynomial). -/
@[simp] theorem narayanaGenPoly_zero_eq_narayanaBPoly (n : ℕ) :
    narayanaGenPoly n 0 = narayanaBPoly n := by
  ext k; rw [coeff_narayanaGenPoly_eq, coeff_narayanaBPoly]
  by_cases hkn : k ≤ n
  · rw [narayanaGenCoeff_eq_choose_mul_factorial 0 n k hkn, narayanaB_def]
    simp only [add_zero, zero_add, Nat.factorial_zero, mul_one, Nat.cast_mul]
    have hch : (n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) =
        (n.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
    have hk : (k.factorial : ℝ) ≠ 0 := by positivity
    have hnk : ((n - k).factorial : ℝ) ≠ 0 := by positivity
    field_simp [hk, hnk]; rw [← hch]; ring
  · have hlt : n < k := Nat.lt_of_not_ge hkn
    rw [narayanaGenCoeff_eq_zero_of_lt hlt, narayanaB_eq_zero_of_lt hlt]

/-- `narayanaGenPoly n m` has degree `n`. -/
@[simp] lemma natDegree_narayanaGenPoly (n m : ℕ) : (narayanaGenPoly n m).natDegree = n := by
  refine le_antisymm ?_ (le_natDegree_of_ne_zero (by rw [coeff_narayanaGenPoly_eq]; simp))
  exact natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
    rw [coeff_narayanaGenPoly_eq]; exact narayanaGenCoeff_eq_zero_of_lt hk

/-- `narayanaGenPoly n m` is monic. -/
lemma monic_narayanaGenPoly (n m : ℕ) : (narayanaGenPoly n m).Monic := by
  rw [Monic, leadingCoeff, natDegree_narayanaGenPoly, coeff_narayanaGenPoly_eq,
    narayanaGenCoeff_self]

/-- `narayanaGenPoly n m` is nonzero. -/
lemma narayanaGenPoly_ne_zero (n m : ℕ) : narayanaGenPoly n m ≠ 0 :=
  (monic_narayanaGenPoly n m).ne_zero

end CombinatorialIdentities

/-! ### Jacobi representation and root localization -/

section JacobiRootLocalization

private lemma multiset_prod_comp (s : Multiset ℝ[X]) (q : ℝ[X]) :
    s.prod.comp q = (s.map fun p ↦ p.comp q).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons p s ih => rw [Multiset.prod_cons, mul_comp, ih, Multiset.map_cons, Multiset.prod_cons]

/-- Evaluation identity linking `narayanaGenPoly n m` to the classical symmetric Jacobi polynomial
`P_n^{(m, m)}` for `x ≠ 1`. -/
theorem eval_jacobiPoly_eq_mul_narayanaGenPoly (n m : ℕ) {x : ℝ} (hx : x ≠ 1) :
    (1 - x) ^ n * (jacobiPoly ℝ m m n).eval ((1 + x) / (1 - x)) =
      ((n + m).choose n : ℝ) * (narayanaGenPoly n m).eval x := by
  have hx1 : 1 - x ≠ 0 := sub_ne_zero.mpr hx.symm
  have h1 : (2 : ℝ)⁻¹ * ((1 + x) / (1 - x) - 1) = x * (1 - x)⁻¹ := by
    field_simp [hx1]; ring
  have h2 : (2 : ℝ)⁻¹ * ((1 + x) / (1 - x) + 1) = (1 - x)⁻¹ := by
    field_simp [hx1]; ring
  rw [jacobiPoly_def, eval_finsetSum, Finset.mul_sum]
  have hsum_lhs : (∑ k ∈ range (n + 1), (1 - x) ^ n *
      (C (Ring.choose ((m : ℝ) + n) k * Ring.choose ((m : ℝ) + n) (n - k)) *
        (C (2 : ℝ)⁻¹ * (X - 1)) ^ (n - k) * (C (2 : ℝ)⁻¹ * (X + 1)) ^ k).eval
          ((1 + x) / (1 - x))) =
      ∑ j ∈ range (n + 1), ((m + n).choose (n - j) * (m + n).choose j : ℝ) * x ^ j := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [mem_range] at hj
    have hjn : j ≤ n := Nat.lt_succ_iff.mp hj
    have hidx : n + 1 - 1 - j = n - j := by omega
    rw [hidx]
    simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_add, eval_X, eval_one, h1, h2]
    have hch1 : Ring.choose ((m : ℝ) + n) (n - j) = ((m + n).choose (n - j) : ℝ) := by
      rw [show (m : ℝ) + n = (((m + n : ℕ) : ℝ)) by push_cast; ring, Ring.choose_natCast]
    have hch2 : Ring.choose ((m : ℝ) + n) (n - (n - j)) = ((m + n).choose j : ℝ) := by
      rw [show n - (n - j) = j by omega,
        show (m : ℝ) + n = (((m + n : ℕ) : ℝ)) by push_cast; ring, Ring.choose_natCast]
    have hpow : (1 - x) ^ n * ((x * (1 - x)⁻¹) ^ j * ((1 - x)⁻¹) ^ (n - j)) = x ^ j := by
      calc (1 - x) ^ n * ((x * (1 - x)⁻¹) ^ j * ((1 - x)⁻¹) ^ (n - j))
          = x ^ j * ((1 - x) ^ n * (((1 - x)⁻¹) ^ j * ((1 - x)⁻¹) ^ (n - j))) := by
              rw [mul_pow]; ring
        _ = x ^ j * ((1 - x) * (1 - x)⁻¹) ^ n := by
              rw [← pow_add, show j + (n - j) = n by omega, ← mul_pow]
        _ = x ^ j := by rw [mul_inv_cancel₀ hx1, one_pow, mul_one]
    rw [hch1, hch2, show n - (n - j) = j by omega]
    calc (1 - x) ^ n * (((m + n).choose (n - j) : ℝ) * ((m + n).choose j : ℝ) *
          (x * (1 - x)⁻¹) ^ j * ((1 - x)⁻¹) ^ (n - j))
        = ((m + n).choose (n - j) : ℝ) * ((m + n).choose j : ℝ) *
            ((1 - x) ^ n * ((x * (1 - x)⁻¹) ^ j * ((1 - x)⁻¹) ^ (n - j))) := by ring
      _ = _ := by rw [hpow]
  rw [hsum_lhs, narayanaGenPoly_def, eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  simp only [eval_mul, eval_C, eval_pow, eval_X]
  rw [narayanaGenCoeff_eq_choose_mul_factorial m n k hkn]
  have hch_nm : (((n + m).choose n : ℕ) : ℝ) * (n.factorial : ℝ) * (m.factorial : ℝ) =
      ((n + m).factorial : ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ n + m)
    rw [Nat.add_sub_cancel_left] at h; exact_mod_cast h
  have hch_nk : ((n.choose k : ℕ) : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) =
      (n.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have hch_mk : (((m + n).choose (n - k) : ℕ) : ℝ) * ((n - k).factorial : ℝ) *
      ((m + k).factorial : ℝ) = ((m + n).factorial : ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (by omega : n - k ≤ m + n)
    rw [show m + n - (n - k) = m + k by omega] at h; exact_mod_cast h
  have hch_k : (((m + n).choose k : ℕ) : ℝ) * (k.factorial : ℝ) *
      ((n + m - k).factorial : ℝ) = ((m + n).factorial : ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ m + n)
    rw [show m + n - k = n + m - k by omega] at h; exact_mod_cast h
  have hd_prod : (k.factorial : ℝ) * ((n - k).factorial : ℝ) *
      ((m + k).factorial : ℝ) * ((n + m - k).factorial : ℝ) *
      (n.factorial : ℝ) * (m.factorial : ℝ) ≠ 0 := by positivity
  apply mul_right_cancel₀ hd_prod
  have hl : ((m + n).choose (n - k) : ℝ) * ((m + n).choose k : ℝ) * x ^ k *
      ((k.factorial : ℝ) * ((n - k).factorial : ℝ) * ((m + k).factorial : ℝ) *
        ((n + m - k).factorial : ℝ) * (n.factorial : ℝ) * (m.factorial : ℝ)) =
      ((m + n).factorial : ℝ) ^ 2 * (n.factorial : ℝ) * (m.factorial : ℝ) * x ^ k := by
    calc ((m + n).choose (n - k) : ℝ) * ((m + n).choose k : ℝ) * x ^ k *
          ((k.factorial : ℝ) * ((n - k).factorial : ℝ) * ((m + k).factorial : ℝ) *
            ((n + m - k).factorial : ℝ) * (n.factorial : ℝ) * (m.factorial : ℝ))
        = (((m + n).choose (n - k) : ℝ) * ((n - k).factorial : ℝ) * ((m + k).factorial : ℝ)) *
            (((m + n).choose k : ℝ) * (k.factorial : ℝ) * ((n + m - k).factorial : ℝ)) *
            (n.factorial : ℝ) * (m.factorial : ℝ) * x ^ k := by ring
      _ = ((m + n).factorial : ℝ) ^ 2 * (n.factorial : ℝ) * (m.factorial : ℝ) * x ^ k := by
            rw [hch_mk, hch_k]; ring
  have hd_inner : (((m + k).factorial * (n + m - k).factorial : ℕ) : ℝ) ≠ 0 := by positivity
  have hr : ((n + m).choose n : ℝ) *
        ((n.choose k : ℝ) * (((n + m).factorial * m.factorial : ℕ) : ℝ) /
          (((m + k).factorial * (n + m - k).factorial : ℕ) : ℝ) * x ^ k) *
      ((k.factorial : ℝ) * ((n - k).factorial : ℝ) * ((m + k).factorial : ℝ) *
        ((n + m - k).factorial : ℝ) * (n.factorial : ℝ) * (m.factorial : ℝ)) =
      ((m + n).factorial : ℝ) ^ 2 * (n.factorial : ℝ) * (m.factorial : ℝ) * x ^ k := by
    push_cast at hd_inner ⊢
    calc ((n + m).choose n : ℝ) *
          ((n.choose k : ℝ) * (((n + m).factorial : ℝ) * (m.factorial : ℝ)) /
            (((m + k).factorial : ℝ) * ((n + m - k).factorial : ℝ)) * x ^ k) *
          ((k.factorial : ℝ) * ((n - k).factorial : ℝ) * ((m + k).factorial : ℝ) *
            ((n + m - k).factorial : ℝ) * (n.factorial : ℝ) * (m.factorial : ℝ))
        = (((n + m).choose n : ℝ) * (n.factorial : ℝ) * (m.factorial : ℝ)) *
            ((n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ)) *
            (((n + m).factorial : ℝ) * (m.factorial : ℝ)) * x ^ k := by
              field_simp [hd_inner]
      _ = ((n + m).factorial : ℝ) * (n.factorial : ℝ) *
            (((n + m).factorial : ℝ) * (m.factorial : ℝ)) * x ^ k := by rw [hch_nm, hch_nk]
      _ = ((m + n).factorial : ℝ) ^ 2 * (n.factorial : ℝ) * (m.factorial : ℝ) * x ^ k := by
            rw [add_comm n m]; ring
  push_cast at hr ⊢
  rw [hl, hr]

/-- Exact polynomial identity equating `narayanaGenPoly n m` with the reflected reciprocal Jacobi
polynomial `(-1)^n * (jacobiReciprocalPoly m m n).comp (1 - X)`. -/
theorem narayanaGenPoly_eq_jacobiReciprocalPoly (n m : ℕ) :
    narayanaGenPoly n m =
      C ((-1 : ℝ) ^ n) * (jacobiReciprocalPoly (m : ℝ) (m : ℝ) n).comp (1 - X) := by
  let P : ℝ[X] := narayanaGenPoly n m
  let Q : ℝ[X] := C ((-1 : ℝ) ^ n) * (jacobiReciprocalPoly (m : ℝ) (m : ℝ) n).comp (1 - X)
  have hev : ∀ x : ℝ, x ≠ 1 → P.eval x = Q.eval x := fun x hx ↦ by
    have hx1 : 1 - x ≠ 0 := sub_ne_zero.mpr hx.symm
    have hm_gt : (-1 : ℝ) < (m : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hJac := eval_jacobiReciprocalPoly_eq hm_gt (m : ℝ) n hx1
    have hneg : 1 - 2 / (1 - x) = -((1 + x) / (1 - x)) := by field_simp [hx1]; ring
    have hev_neg := jacobiPoly_eval_neg ℝ (m : ℝ) (m : ℝ) n ((1 + x) / (1 - x))
    have hpow : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    have hpoch := ascPochhammer_eval_natCast_add_one m n
    have hch : (((n + m).choose n : ℕ) : ℝ) * (n.factorial : ℝ) * (m.factorial : ℝ) =
        ((n + m).factorial : ℝ) := by
      have h := Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ n + m)
      rw [Nat.add_sub_cancel_left] at h; exact_mod_cast h
    have hfac_eq : ((n.factorial : ℝ) / (ascPochhammer ℝ n).eval ((m : ℝ) + 1)) *
        ((n + m).choose n : ℝ) = 1 := by
      have hmn : (m.factorial : ℝ) ≠ 0 := by positivity
      have hm_eq : (ascPochhammer ℝ n).eval ((m : ℝ) + 1) =
          ((m + n).factorial : ℝ) / (m.factorial : ℝ) := (eq_div_iff hmn).mpr hpoch
      rw [hm_eq, add_comm m n]
      have hne1 : ((n + m).factorial : ℝ) ≠ 0 := by positivity
      field_simp [hne1, hmn]; rw [← hch]; ring
    have hQ : Q.eval x = ((n.factorial : ℝ) / (ascPochhammer ℝ n).eval ((m : ℝ) + 1)) *
        ((1 - x) ^ n * (jacobiPoly ℝ m m n).eval ((1 + x) / (1 - x))) := by
      simp only [Q, eval_mul, eval_C, eval_comp, eval_sub, eval_one, eval_X]
      rw [hJac, hneg, hev_neg]
      calc (-1 : ℝ) ^ n * ((n.factorial : ℝ) / (ascPochhammer ℝ n).eval ((m : ℝ) + 1) *
            (1 - x) ^ n * ((-1 : ℝ) ^ n * (jacobiPoly ℝ m m n).eval ((1 + x) / (1 - x))))
          = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) *
              ((n.factorial : ℝ) / (ascPochhammer ℝ n).eval ((m : ℝ) + 1)) *
              ((1 - x) ^ n * (jacobiPoly ℝ m m n).eval ((1 + x) / (1 - x))) := by ring
        _ = _ := by rw [hpow, one_mul]
    rw [hQ, eval_jacobiPoly_eq_mul_narayanaGenPoly n m hx, ← mul_assoc, hfac_eq, one_mul]
  by_contra hne
  have hsub : P - Q ≠ 0 := sub_ne_zero.mpr hne
  let S : Finset ℝ := (Finset.range ((P - Q).natDegree + 1)).image (fun k : ℕ ↦ (k : ℝ) + 2)
  have hsub_roots : S ⊆ (P - Q).roots.toFinset := fun y hy ↦ by
    rcases Finset.mem_image.mp hy with ⟨k, _, rfl⟩
    exact Multiset.mem_toFinset.mpr ((mem_roots hsub).mpr (by
      simp only [IsRoot.def, eval_sub, sub_eq_zero]
      exact hev ((k : ℝ) + 2) (by linarith [Nat.cast_nonneg (α := ℝ) k])))
  have hcard1 : S.card = (P - Q).natDegree + 1 := by
    rw [Finset.card_image_of_injective _ (fun a b hab ↦ by exact_mod_cast (by linarith :
      (a : ℝ) = (b : ℝ))), Finset.card_range]
  have hcard2 := (Finset.card_le_card hsub_roots).trans
    ((Multiset.toFinset_card_le _).trans (card_roots' (P - Q)))
  omega

private lemma narayanaGenPoly_eq_prod_roots (n m : ℕ) :
    narayanaGenPoly n m =
      ((jacobiReciprocalPoly (m : ℝ) (m : ℝ) n).roots.map fun z ↦ X - C (1 - z)).prod := by
  have hm : (-1 : ℝ) < (m : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hspl := splits_jacobiReciprocalPoly hm hm n
  have hmon := jacobiReciprocalPoly_monic (m : ℝ) (m : ℝ) n
  let rts : Multiset ℝ := (jacobiReciprocalPoly (m : ℝ) (m : ℝ) n).roots
  have hcard : rts.card = n := by
    rw [show rts = (jacobiReciprocalPoly (m : ℝ) (m : ℝ) n).roots from rfl,
      hspl.natDegree_eq_card_roots.symm, natDegree_jacobiReciprocalPoly]
  have hprod : jacobiReciprocalPoly (m : ℝ) (m : ℝ) n = (rts.map fun z ↦ X - C z).prod := by
    conv_lhs => rw [hspl.eq_prod_roots, hmon.leadingCoeff, map_one, one_mul]
  have hfac : (rts.map fun z ↦ X - C z).map (fun p : ℝ[X] ↦ p.comp (1 - X)) =
      rts.map fun z ↦ C (-1 : ℝ) * (X - C (1 - z)) := by
    rw [Multiset.map_map]
    refine Multiset.map_congr rfl fun z _ ↦ ?_
    dsimp only [Function.comp_def]
    simp only [sub_comp, X_comp, C_comp, map_sub, map_one, map_neg]
    ring
  conv_lhs => rw [narayanaGenPoly_eq_jacobiReciprocalPoly, hprod, multiset_prod_comp, hfac]
  rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, hcard,
    ← C_pow, ← mul_assoc, ← C_mul,
    show (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 by rw [← pow_add, ← two_mul, pow_mul]; norm_num,
    map_one, one_mul]

/-- Root localization for generalized Narayana polynomials: for all `n, m : ℕ`,
`narayanaGenPoly n m` is nonpositive real-rooted. -/
theorem isNonposRealRooted_narayanaGenPoly (n m : ℕ) :
    (narayanaGenPoly n m).IsNonposRealRooted := by
  have hm : (-1 : ℝ) < (m : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
  rw [narayanaGenPoly_eq_prod_roots]
  have hneg_roots : ∀ z ∈ (jacobiReciprocalPoly (m : ℝ) (m : ℝ) n).roots, 0 ≤ -(1 - z) := by
    intro z hz
    rw [mem_roots_jacobiReciprocalPoly_iff hm hm] at hz
    rcases hz with ⟨k, rfl⟩
    linarith [one_lt_jacobiReciprocalZero hm hm n k]
  suffices h : ∀ s : Multiset ℝ, (∀ z ∈ s, 0 ≤ -(1 - z)) →
      (s.map fun z ↦ X - C (1 - z)).prod.IsNonposRealRooted from
    h _ hneg_roots
  intro s hs
  induction s using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero]
    exact map_one (C : ℝ →+* ℝ[X]) ▸ isNonposRealRooted_C_of_pos one_pos
  | cons z zs ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    refine isNonposRealRooted_mul ?_ (ih fun w hw ↦ hs w (Multiset.mem_cons_of_mem hw))
    have hz : 0 ≤ -(1 - z) := hs z (Multiset.mem_cons_self z zs)
    simpa [sub_eq_add_neg] using isNonposRealRooted_X_add_C_of_nonneg hz

/-- Simplicity and strict negativity of roots of `narayanaGenPoly n m`. -/
lemma nodup_and_neg_roots_narayanaGenPoly (n m : ℕ) :
    (narayanaGenPoly n m).roots.Nodup ∧ ∀ r ∈ (narayanaGenPoly n m).roots, r < 0 := by
  have hm : (-1 : ℝ) < (m : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hm_eq : ((jacobiReciprocalPoly (m : ℝ) (m : ℝ) n).roots.map fun z ↦ X - C (1 - z)) =
      ((jacobiReciprocalPoly (m : ℝ) (m : ℝ) n).roots.map fun z ↦ 1 - z).map
        fun a : ℝ ↦ X - C a := by
    rw [Multiset.map_map]; rfl
  have hroots : (narayanaGenPoly n m).roots =
      (jacobiReciprocalPoly (m : ℝ) (m : ℝ) n).roots.map fun z ↦ 1 - z := by
    rw [narayanaGenPoly_eq_prod_roots, hm_eq, roots_multiset_prod_X_sub_C]
  rw [hroots]
  refine ⟨(nodup_roots_jacobiReciprocalPoly hm hm n).map (fun _ _ h ↦ by linarith), fun r hr ↦ ?_⟩
  rcases Multiset.mem_map.mp hr with ⟨z, hz, rfl⟩
  rw [mem_roots_jacobiReciprocalPoly_iff hm hm] at hz
  rcases hz with ⟨k, rfl⟩
  linarith [one_lt_jacobiReciprocalZero hm hm n k]

end JacobiRootLocalization

end Papers.arxiv_2607_01572
