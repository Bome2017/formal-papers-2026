module

public import Papers.arxiv_2607_07482.ApolarBargmann

import PaperLib.Analysis.SeipSamplingInterpolation.BargmannFock

/-!
# Counterexample to a Degree-Independent Bombieri Inequality for Non-Homogeneous Polynomials

This module formalizes the exponential Taylor counterexample refuting any degree-independent
Bombieri-type multiplicative inequality for non-homogeneous polynomials with respect to the apolar
norm:

1. **Exponential Taylor polynomials and non-homogeneity (`Polynomial`)**: defines the order-`m`
   Taylor polynomials `Polynomial.expTaylorPos t m` (`P_{t, m}(z) = ∑_{k=0}^m t^k / k! z^k`) and
   `Polynomial.expTaylorNeg t m` (`Q_{t, m}(z) = ∑_{k=0}^m (-1)^k t^k / k! z^k`), proves their
   exact coefficient, degree, and evaluation formulas, and shows that for `t ≠ 0` and `m ≥ 1` they
   are non-monomial univariate polynomials whose coordinate lifts `aeval (MvPolynomial.X i)` are
   non-homogeneous of every degree in `MvPolynomial σ ℂ`.
2. **Exact apolar norm identities and factor limit (`Polynomial`)**: proves
   `‖Q_{t, m}‖_a = ‖P_{t, m}‖_a`,
   `‖P_{t, m}‖_a ‖Q_{t, m}‖_a = ‖P_{t, m}‖_a^2 = ∑_{k=0}^m t^{2k}/k!`,
   and `lim_{m → ∞} ‖P_{t, m}‖_a ‖Q_{t, m}‖_a = exp(t^2)`.
3. **Compact uniform convergence and Bargmann limit–integral interchange (`Polynomial`)**: proves
   uniform convergence on compact subsets `K ⊆ ℂ` of `P_{t, m}` to `exp(t z)`, `Q_{t, m}` to
   `exp(-t z)`, and `P_{t, m} Q_{t, m}` to `1`, proves the Gaussian dominating bound
   `‖P_{t, m}(z)‖ ≤ exp(|t| ‖z‖)`, and applies dominated convergence inside Bargmann's integral
   representation to deduce `lim_{m → ∞} ⟨P_{t, m} Q_{t, m}, P_{t, m} Q_{t, m}⟩_a = 1` and
   `lim_{m → ∞} ‖P_{t, m} Q_{t, m}‖_a = 1`.
4. **Refutation of degree-independent non-homogeneous Bombieri inequalities (`Polynomial`,
   `MvPolynomial`)**: proves that no constant `C > 0` satisfies
   `C ‖P Q‖_a ≥ ‖P‖_a ‖Q‖_a` across `P_{t, m}, Q_{t, m}` (`t > 0`, `m ≥ 1`), across non-monomial
   polynomials in `Polynomial ℂ`, or across non-homogeneous polynomials in
   `MvPolynomial (Fin d) ℂ` for any `d ≥ 1`, alongside the concrete cancellation benchmark at
   `t = 1, m = 1` (`‖(1 + z)(1 - z)‖_a = √3 < 2 = ‖1 + z‖_a ‖1 - z‖_a`).

## Main declarations

- `Polynomial.expTaylorPos`, `Polynomial.expTaylorNeg`,
  `Polynomial.expTaylorNeg_eq_expTaylorPos_neg`, `Polynomial.coeff_expTaylorPos`,
  `Polynomial.coeff_expTaylorNeg`, `Polynomial.eval_expTaylorPos`, `Polynomial.eval_expTaylorNeg`,
  `Polynomial.expTaylorPos_ne_monomial`, `Polynomial.expTaylorNeg_ne_monomial`,
  `Polynomial.not_isHomogeneous_aeval_X_expTaylorPos`,
  `Polynomial.not_isHomogeneous_aeval_X_expTaylorNeg`,
  `Polynomial.totalDegree_aeval_X_expTaylorPos`, `Polynomial.totalDegree_aeval_X_expTaylorNeg`
- `Polynomial.apolarNorm_expTaylorNeg`,
  `Polynomial.apolarNorm_expTaylorPos_mul_apolarNorm_expTaylorNeg`,
  `Polynomial.apolarNorm_expTaylorPos_sq`, `Polynomial.apolarNorm_expTaylorPos_mul_eq_sum`,
  `Polynomial.tendsto_apolarNorm_expTaylorPos_mul_expTaylorNeg`
- `Polynomial.tendstoUniformlyOn_expTaylorPos`, `Polynomial.tendstoUniformlyOn_expTaylorNeg`,
  `Polynomial.tendstoUniformlyOn_expTaylorPos_mul_expTaylorNeg`,
  `Polynomial.norm_eval_expTaylorPos_le`, `Polynomial.norm_eval_expTaylorNeg_le`,
  `Polynomial.tendsto_apolarInner_expTaylorPos_mul_expTaylorNeg_self`,
  `Polynomial.tendsto_apolarNorm_expTaylorPos_mul_expTaylorNeg_eq_one`,
  `Polynomial.eventually_apolarNorm_expTaylor_close`
- `Polynomial.exists_expTaylor_apolarNorm_mul_lt`,
  `Polynomial.not_exists_bombieri_const_expTaylor`,
  `Polynomial.not_exists_degree_independent_bombieri_nonhomogeneous_polynomial`,
  `Polynomial.apolarNorm_mul_lt_expTaylor_one_one`,
  `MvPolynomial.exists_nonhomogeneous_apolarNorm_mul_lt`,
  `MvPolynomial.not_exists_degree_independent_bombieri_nonhomogeneous`,
  `MvPolynomial.not_exists_degree_independent_bombieri`

## Source correspondence

- `Non_BombieriForPolys_ArXiv.tex`:
  - Lines 127–140: `Polynomial.expTaylorPos`, `Polynomial.expTaylorNeg`,
    `Polynomial.apolarNorm_expTaylorNeg`,
    `Polynomial.apolarNorm_expTaylorPos_mul_apolarNorm_expTaylorNeg`,
    `Polynomial.apolarNorm_expTaylorPos_sq`, `Polynomial.apolarNorm_expTaylorPos_mul_eq_sum`,
    `Polynomial.tendsto_apolarNorm_expTaylorPos_mul_expTaylorNeg`.
  - Lines 153–160 (via `\label{barg}`): `Polynomial.tendstoUniformlyOn_expTaylorPos`,
    `Polynomial.tendstoUniformlyOn_expTaylorNeg`,
    `Polynomial.tendstoUniformlyOn_expTaylorPos_mul_expTaylorNeg`,
    `Polynomial.norm_eval_expTaylorPos_le`, `Polynomial.norm_eval_expTaylorNeg_le`,
    `Polynomial.tendsto_apolarInner_expTaylorPos_mul_expTaylorNeg_self`,
    `Polynomial.tendsto_apolarNorm_expTaylorPos_mul_expTaylorNeg_eq_one`,
    `Polynomial.eventually_apolarNorm_expTaylor_close`.
  - Title (line 56) and lines 78–90: `Polynomial.exists_expTaylor_apolarNorm_mul_lt`,
    `Polynomial.not_exists_bombieri_const_expTaylor`,
    `Polynomial.not_exists_degree_independent_bombieri_nonhomogeneous_polynomial`,
    `Polynomial.apolarNorm_mul_lt_expTaylor_one_one`,
    `MvPoly.exists_nonhomogeneous_apolarNorm_mul_lt`,
    `MvPoly.not_exists_degree_independent_bombieri_nonhomogeneous`,
    `MvPoly.not_exists_degree_independent_bombieri`.
-/

@[expose] public section

open Filter MeasureTheory Topology

namespace Papers.arxiv_2607_07482

namespace Poly

open Polynomial

/-! ### 1. Exponential Taylor Polynomials and Non-Homogeneity -/

/-- The `m`-th Taylor polynomial `P_{t, m}(z) = ∑_{k=0}^m (t^k / k!) z^k` of `z ↦ exp(t z)`. -/
noncomputable def expTaylorPos (t : ℝ) (m : ℕ) : Polynomial ℂ :=
  ∑ k ∈ Finset.range (m + 1),
    Polynomial.C (((t : ℂ) ^ k) / (k.factorial : ℂ)) * Polynomial.X ^ k

/-- The `m`-th Taylor polynomial `Q_{t, m}(z) = ∑_{k=0}^m ((-1)^k t^k / k!) z^k` of
`z ↦ exp(-t z)`. -/
noncomputable def expTaylorNeg (t : ℝ) (m : ℕ) : Polynomial ℂ :=
  ∑ k ∈ Finset.range (m + 1),
    Polynomial.C (((-1 : ℂ) ^ k * (t : ℂ) ^ k) / (k.factorial : ℂ)) * Polynomial.X ^ k

/-- Definitional expansion of `Polynomial.expTaylorPos`. -/
theorem expTaylorPos_def (t : ℝ) (m : ℕ) :
    expTaylorPos t m =
      ∑ k ∈ Finset.range (m + 1),
        Polynomial.C (((t : ℂ) ^ k) / (k.factorial : ℂ)) * Polynomial.X ^ k := rfl

/-- Definitional expansion of `Polynomial.expTaylorNeg`. -/
theorem expTaylorNeg_def (t : ℝ) (m : ℕ) :
    expTaylorNeg t m =
      ∑ k ∈ Finset.range (m + 1),
        Polynomial.C (((-1 : ℂ) ^ k * (t : ℂ) ^ k) / (k.factorial : ℂ)) * Polynomial.X ^ k := rfl

/-- Symmetry relation `Q_{t, m} = P_{-t, m}` identifying `expTaylorNeg t m` with
`expTaylorPos (-t) m`. -/
theorem expTaylorNeg_eq_expTaylorPos_neg (t : ℝ) (m : ℕ) :
    expTaylorNeg t m = expTaylorPos (-t) m := by
  rw [expTaylorNeg_def, expTaylorPos_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 2
  rw [Complex.ofReal_neg]; ring

private lemma coeff_sum_C_mul_X_pow {n : ℕ} (f : ℕ → ℂ) (k : ℕ) :
    (∑ j ∈ Finset.range n, Polynomial.C (f j) * Polynomial.X ^ j).coeff k =
      if k < n then f k else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Polynomial.coeff_add, ih, Polynomial.C_mul_X_pow_eq_monomial,
      Polynomial.coeff_monomial]
    by_cases hkn : k = n
    · subst hkn; simp
    · have hiff : (k < n + 1) ↔ (k < n) := by omega
      simp [Ne.symm hkn, hiff]

private lemma eval_sum_C_mul_X_pow {n : ℕ} (f : ℕ → ℂ) (z : ℂ) :
    (∑ j ∈ Finset.range n, Polynomial.C (f j) * Polynomial.X ^ j).eval z =
      ∑ j ∈ Finset.range n, f j * z ^ j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Polynomial.eval_add, ih]
    simp

/-- Exact `k`-th coefficient of `Polynomial.expTaylorPos t m`. -/
@[simp, grind =] theorem coeff_expTaylorPos (t : ℝ) (m k : ℕ) :
    (expTaylorPos t m).coeff k = if k ≤ m then ((t : ℂ) ^ k) / (k.factorial : ℂ) else 0 := by
  rw [expTaylorPos_def, coeff_sum_C_mul_X_pow]
  simp only [Nat.lt_succ_iff]

/-- Exact `k`-th coefficient of `Polynomial.expTaylorNeg t m`. -/
@[simp, grind =] theorem coeff_expTaylorNeg (t : ℝ) (m k : ℕ) :
    (expTaylorNeg t m).coeff k =
      if k ≤ m then ((-1 : ℂ) ^ k * (t : ℂ) ^ k) / (k.factorial : ℂ) else 0 := by
  rw [expTaylorNeg_def, coeff_sum_C_mul_X_pow]
  simp only [Nat.lt_succ_iff]

/-- Pointwise evaluation formula `(expTaylorPos t m).eval z = ∑_{k=0}^m (t^k / k!) z^k`. -/
theorem eval_expTaylorPos (t : ℝ) (m : ℕ) (z : ℂ) :
    (expTaylorPos t m).eval z =
      ∑ k ∈ Finset.range (m + 1), (((t : ℂ) ^ k) / (k.factorial : ℂ)) * z ^ k := by
  rw [expTaylorPos_def, eval_sum_C_mul_X_pow]

/-- Pointwise evaluation formula `(expTaylorNeg t m).eval z = ∑_{k=0}^m ((-1)^k t^k / k!) z^k`. -/
theorem eval_expTaylorNeg (t : ℝ) (m : ℕ) (z : ℂ) :
    (expTaylorNeg t m).eval z =
      ∑ k ∈ Finset.range (m + 1), (((-1 : ℂ) ^ k * (t : ℂ) ^ k) / (k.factorial : ℂ)) * z ^ k := by
  rw [expTaylorNeg_def, eval_sum_C_mul_X_pow]

private lemma natDegree_expTaylorPos_le (t : ℝ) (m : ℕ) :
    (expTaylorPos t m).natDegree ≤ m :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
    rw [coeff_expTaylorPos, ite_eq_right (not_le.mpr hk)]

/-- For `t ≠ 0`, `expTaylorPos t m` has exact degree `m`. -/
theorem natDegree_expTaylorPos_of_ne_zero {t : ℝ} (ht : t ≠ 0) (m : ℕ) :
    (expTaylorPos t m).natDegree = m := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (natDegree_expTaylorPos_le t m) ?_
  rw [coeff_expTaylorPos, ite_eq_left le_rfl]
  exact div_ne_zero (pow_ne_zero m (Complex.ofReal_ne_zero.mpr ht))
    (Nat.cast_ne_zero.mpr m.factorial_ne_zero)

/-- For `t ≠ 0`, `expTaylorNeg t m` has exact degree `m`. -/
theorem natDegree_expTaylorNeg_of_ne_zero {t : ℝ} (ht : t ≠ 0) (m : ℕ) :
    (expTaylorNeg t m).natDegree = m := by
  rw [expTaylorNeg_eq_expTaylorPos_neg, natDegree_expTaylorPos_of_ne_zero (neg_ne_zero.mpr ht)]

/-- For `t ≠ 0` and `m ≥ 1`, `expTaylorPos t m` has nonzero constant and linear terms and hence is
not a monomial `c z^n`. -/
theorem expTaylorPos_ne_monomial {t : ℝ} {m : ℕ} (ht : t ≠ 0) (hm : 1 ≤ m) (n : ℕ) (c : ℂ) :
    expTaylorPos t m ≠ Polynomial.monomial n c := by
  intro h
  rcases eq_or_ne n 0 with rfl | hn
  · have h1 := congrArg (fun p : Polynomial ℂ ↦ p.coeff 1) h
    have ht0 : t = 0 := by simpa [hm] using h1
    exact ht ht0
  · have h0 := congrArg (fun p : Polynomial ℂ ↦ p.coeff 0) h
    simp [hn.symm, Polynomial.coeff_monomial] at h0

/-- For `t ≠ 0` and `m ≥ 1`, `expTaylorNeg t m` is not a monomial `c z^n`. -/
theorem expTaylorNeg_ne_monomial {t : ℝ} {m : ℕ} (ht : t ≠ 0) (hm : 1 ≤ m) (n : ℕ) (c : ℂ) :
    expTaylorNeg t m ≠ Polynomial.monomial n c := by
  rw [expTaylorNeg_eq_expTaylorPos_neg]
  exact expTaylorPos_ne_monomial (neg_ne_zero.mpr ht) hm n c

private lemma coeff_aeval_X_single {σ : Type*} (i : σ) (P : Polynomial ℂ) (k : ℕ) :
    (Polynomial.aeval (MvPolynomial.X i : MvPolynomial σ ℂ) P).coeff (Finsupp.single i k) =
      P.coeff k := by
  classical
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq]
  | monomial n a =>
    have hm : Polynomial.monomial n a = Polynomial.C a * Polynomial.X ^ n := by
      rw [Polynomial.C_mul_X_pow_eq_monomial]
    have hmv : Polynomial.aeval (MvPolynomial.X i : MvPolynomial σ ℂ) (Polynomial.monomial n a) =
        MvPolynomial.monomial (Finsupp.single i n) a := by
      rw [hm, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
        MvPolynomial.algebraMap_eq, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial,
        mul_one]
    rw [hmv, MvPolynomial.coeff_monomial, Polynomial.coeff_monomial]
    by_cases hnk : n = k
    · subst hnk; simp
    · have hne : Finsupp.single i n ≠ Finsupp.single i k := fun h ↦
        hnk (by simpa using DFunLike.congr_fun h i)
      simp [hnk, hne]

/-- For `t ≠ 0` and `m ≥ 1`, the multivariate coordinate lift `P_{t, m}(X_i)` is not homogeneous of
any degree `n`. -/
theorem not_isHomogeneous_aeval_X_expTaylorPos {σ : Type*} (i : σ) {t : ℝ} {m : ℕ}
    (ht : t ≠ 0) (hm : 1 ≤ m) (n : ℕ) :
    ¬ (Polynomial.aeval (MvPolynomial.X i : MvPolynomial σ ℂ) (expTaylorPos t m)).IsHomogeneous
        n := by
  intro hhom
  set F := Polynomial.aeval (MvPolynomial.X i : MvPolynomial σ ℂ) (expTaylorPos t m)
  have h0_ne : F.coeff 0 ≠ 0 := by
    rw [← Finsupp.single_zero (a := i), coeff_aeval_X_single, coeff_expTaylorPos,
      ite_eq_left (Nat.zero_le m), pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    exact one_ne_zero
  have h1_ne : F.coeff (Finsupp.single i 1) ≠ 0 := by
    rw [coeff_aeval_X_single, coeff_expTaylorPos, ite_eq_left hm, pow_one, Nat.factorial_one,
      Nat.cast_one, div_one]
    exact Complex.ofReal_ne_zero.mpr ht
  have hn0 : 0 = n := by simpa using hhom h0_ne
  have hn1 : 1 = n := by
    simpa [Finsupp.weight_apply, Finsupp.sum_single_index] using hhom h1_ne
  omega

/-- For `t ≠ 0` and `m ≥ 1`, the multivariate coordinate lift `Q_{t, m}(X_i)` is not homogeneous of
any degree `n`. -/
theorem not_isHomogeneous_aeval_X_expTaylorNeg {σ : Type*} (i : σ) {t : ℝ} {m : ℕ}
    (ht : t ≠ 0) (hm : 1 ≤ m) (n : ℕ) :
    ¬ (Polynomial.aeval (MvPolynomial.X i : MvPolynomial σ ℂ) (expTaylorNeg t m)).IsHomogeneous
        n := by
  rw [expTaylorNeg_eq_expTaylorPos_neg]
  exact not_isHomogeneous_aeval_X_expTaylorPos i (neg_ne_zero.mpr ht) hm n

/-- For `t ≠ 0`, the multivariate coordinate lift `P_{t, m}(X_i)` has total degree `m`. -/
theorem totalDegree_aeval_X_expTaylorPos {σ : Type*} (i : σ) {t : ℝ} (ht : t ≠ 0) (m : ℕ) :
    (Polynomial.aeval (MvPolynomial.X i : MvPolynomial σ ℂ) (expTaylorPos t m)).totalDegree =
      m := by
  apply le_antisymm
  · have hsup : ∀ r : ℕ,
        (Polynomial.aeval (MvPolynomial.X i : MvPolynomial σ ℂ) (expTaylorPos t r)).totalDegree ≤
          r := by
      intro r
      induction r with
      | zero =>
        rw [expTaylorPos_def, Finset.sum_range_one]
        simp
      | succ r ih =>
        rw [expTaylorPos_def, Finset.sum_range_succ, map_add, ← expTaylorPos_def]
        refine (MvPolynomial.totalDegree_add _ _).trans (max_le (ih.trans (Nat.le_succ r)) ?_)
        have hmon : Polynomial.aeval (MvPolynomial.X i : MvPolynomial σ ℂ)
              (Polynomial.C (((t : ℂ) ^ (r + 1)) / ((r + 1).factorial : ℂ)) *
                Polynomial.X ^ (r + 1)) =
            MvPolynomial.monomial (Finsupp.single i (r + 1))
              (((t : ℂ) ^ (r + 1)) / ((r + 1).factorial : ℂ)) := by
          rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
            MvPolynomial.algebraMap_eq, MvPolynomial.X_pow_eq_monomial,
            MvPolynomial.C_mul_monomial, mul_one]
        rw [hmon]
        exact (MvPolynomial.totalDegree_monomial_le _ _).trans
          (by rw [Finsupp.sum_single_index rfl]; rfl)
    exact hsup m
  · have hmem : Finsupp.single i m ∈
        (Polynomial.aeval (MvPolynomial.X i : MvPolynomial σ ℂ) (expTaylorPos t m)).support := by
      rw [MvPolynomial.mem_support_iff, coeff_aeval_X_single, coeff_expTaylorPos,
        ite_eq_left le_rfl]
      exact div_ne_zero (pow_ne_zero m (Complex.ofReal_ne_zero.mpr ht))
        (Nat.cast_ne_zero.mpr m.factorial_ne_zero)
    simpa [Finsupp.sum_single_index] using MvPolynomial.le_totalDegree hmem

/-- For `t ≠ 0`, the multivariate coordinate lift `Q_{t, m}(X_i)` has total degree `m`. -/
theorem totalDegree_aeval_X_expTaylorNeg {σ : Type*} (i : σ) {t : ℝ} (ht : t ≠ 0) (m : ℕ) :
    (Polynomial.aeval (MvPolynomial.X i : MvPolynomial σ ℂ) (expTaylorNeg t m)).totalDegree =
      m := by
  rw [expTaylorNeg_eq_expTaylorPos_neg]
  exact totalDegree_aeval_X_expTaylorPos i (neg_ne_zero.mpr ht) m

/-! ### 2. Exact Apolar Norm Identities and Limit of Factor Norms -/

/-- Exact squared apolar norm `apolarNorm (expTaylorPos t m) ^ 2 = ∑_{k=0}^m t^{2k} / k!`. -/
theorem apolarNorm_expTaylorPos_sq (t : ℝ) (m : ℕ) :
    apolarNorm (expTaylorPos t m) ^ 2 =
      ∑ k ∈ Finset.range (m + 1), t ^ (2 * k) / (k.factorial : ℝ) := by
  rw [apolarNorm_sq_eq_sum_range_of_natDegree_le (expTaylorPos t m)
    (natDegree_expTaylorPos_le t m)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [coeff_expTaylorPos, ite_eq_left hkm, norm_div, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, Complex.norm_natCast, div_pow, ← pow_mul, mul_comm k 2, pow_mul, sq_abs,
    ← pow_mul]
  have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  field_simp [hfac]

/-- Equal apolar norms `apolarNorm (expTaylorNeg t m) = apolarNorm (expTaylorPos t m)`. -/
theorem apolarNorm_expTaylorNeg (t : ℝ) (m : ℕ) :
    apolarNorm (expTaylorNeg t m) = apolarNorm (expTaylorPos t m) := by
  have hsq : apolarNorm (expTaylorNeg t m) ^ 2 = apolarNorm (expTaylorPos t m) ^ 2 := by
    rw [expTaylorNeg_eq_expTaylorPos_neg, apolarNorm_expTaylorPos_sq, apolarNorm_expTaylorPos_sq]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_mul, neg_sq, ← pow_mul]
  rw [← Real.sqrt_sq (apolarNorm_nonneg (expTaylorNeg t m)),
    ← Real.sqrt_sq (apolarNorm_nonneg (expTaylorPos t m)), hsq]

/-- Product-to-square identity
`‖expTaylorPos t m‖_a * ‖expTaylorNeg t m‖_a = ‖expTaylorPos t m‖_a ^ 2`. -/
theorem apolarNorm_expTaylorPos_mul_apolarNorm_expTaylorNeg (t : ℝ) (m : ℕ) :
    apolarNorm (expTaylorPos t m) * apolarNorm (expTaylorNeg t m) =
      apolarNorm (expTaylorPos t m) ^ 2 := by
  rw [apolarNorm_expTaylorNeg, sq]

/-- Exact sum formula `‖expTaylorPos t m‖_a * ‖expTaylorNeg t m‖_a = ∑_{k=0}^m t^{2k} / k!`. -/
theorem apolarNorm_expTaylorPos_mul_eq_sum (t : ℝ) (m : ℕ) :
    apolarNorm (expTaylorPos t m) * apolarNorm (expTaylorNeg t m) =
      ∑ k ∈ Finset.range (m + 1), t ^ (2 * k) / (k.factorial : ℝ) := by
  rw [apolarNorm_expTaylorPos_mul_apolarNorm_expTaylorNeg, apolarNorm_expTaylorPos_sq]

/-- Limit of the product of apolar norms:
`lim_{m → ∞} ‖expTaylorPos t m‖_a * ‖expTaylorNeg t m‖_a = exp(t^2)`. -/
theorem tendsto_apolarNorm_expTaylorPos_mul_expTaylorNeg (t : ℝ) :
    Tendsto (fun m ↦ apolarNorm (expTaylorPos t m) * apolarNorm (expTaylorNeg t m))
      atTop (𝓝 (Real.exp (t ^ 2))) := by
  simp_rw [apolarNorm_expTaylorPos_mul_eq_sum, pow_mul]
  rw [Real.exp_eq_exp_ℝ]
  exact (NormedSpace.expSeries_div_hasSum_exp (t ^ 2)).tendsto_sum_nat.comp
    (tendsto_add_atTop_nat 1)

/-! ### 3. Compact Uniform Convergence and Bargmann Limit–Integral Interchange -/

/-- Pointwise exponential dominating bound `‖(expTaylorPos t m).eval z‖ ≤ exp(|t| * ‖z‖)`. -/
theorem norm_eval_expTaylorPos_le (t : ℝ) (m : ℕ) (z : ℂ) :
    ‖(expTaylorPos t m).eval z‖ ≤ Real.exp (|t| * ‖z‖) := by
  rw [eval_expTaylorPos]
  calc ‖∑ k ∈ Finset.range (m + 1), (((t : ℂ) ^ k) / (k.factorial : ℂ)) * z ^ k‖
      ≤ ∑ k ∈ Finset.range (m + 1), ‖(((t : ℂ) ^ k) / (k.factorial : ℂ)) * z ^ k‖ :=
        norm_sum_le _ _
    _ = ∑ k ∈ Finset.range (m + 1), (|t| * ‖z‖) ^ k / (k.factorial : ℝ) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [norm_mul, norm_div, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_natCast, mul_pow, div_mul_eq_mul_div]
    _ ≤ Real.exp (|t| * ‖z‖) :=
        Real.sum_le_exp_of_nonneg (by positivity) (m + 1)

/-- Pointwise exponential dominating bound `‖(expTaylorNeg t m).eval z‖ ≤ exp(|t| * ‖z‖)`. -/
theorem norm_eval_expTaylorNeg_le (t : ℝ) (m : ℕ) (z : ℂ) :
    ‖(expTaylorNeg t m).eval z‖ ≤ Real.exp (|t| * ‖z‖) := by
  rw [expTaylorNeg_eq_expTaylorPos_neg]
  simpa [abs_neg] using norm_eval_expTaylorPos_le (-t) m z

/-- Uniform convergence of `expTaylorPos t m` to `z ↦ exp(t z)` on every compact set `K ⊆ ℂ`. -/
theorem tendstoUniformlyOn_expTaylorPos (t : ℝ) {K : Set ℂ} (hK : IsCompact K) :
    TendstoUniformlyOn (fun m z ↦ (expTaylorPos t m).eval z)
      (fun z ↦ Complex.exp ((t : ℂ) * z)) atTop K := by
  obtain ⟨R, hRpos, hR⟩ := hK.isBounded.exists_pos_norm_le
  let f : ℕ → ℂ → ℂ := fun k z ↦ (((t : ℂ) ^ k) / (k.factorial : ℂ)) * z ^ k
  let u : ℕ → ℝ := fun k ↦ (|t| * R) ^ k / (k.factorial : ℝ)
  have hu : Summable u := (NormedSpace.expSeries_div_summable (|t| * R))
  have hfu : ∀ k z, z ∈ K → ‖f k z‖ ≤ u k := fun k z hz ↦ by
    dsimp only [f, u]
    rw [norm_mul, norm_div, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_natCast, mul_pow, div_mul_eq_mul_div]
    gcongr
    exact hR z hz
  have hunif := tendstoUniformlyOn_tsum_nat hu hfu
  have hlim : ∀ z : ℂ, (∑' k : ℕ, f k z) = Complex.exp ((t : ℂ) * z) := fun z ↦ by
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
    refine tsum_congr fun k ↦ ?_
    dsimp only [f]
    rw [mul_pow, div_mul_eq_mul_div]
  simp_rw [hlim] at hunif
  intro V hV
  simpa only [eval_expTaylorPos, Function.comp_apply] using
    (tendsto_add_atTop_nat 1).eventually (hunif V hV)

/-- Uniform convergence of `expTaylorNeg t m` to `z ↦ exp(-t z)` on every compact set `K ⊆ ℂ`. -/
theorem tendstoUniformlyOn_expTaylorNeg (t : ℝ) {K : Set ℂ} (hK : IsCompact K) :
    TendstoUniformlyOn (fun m z ↦ (expTaylorNeg t m).eval z)
      (fun z ↦ Complex.exp (-(t : ℂ) * z)) atTop K := by
  simpa only [expTaylorNeg_eq_expTaylorPos_neg, Complex.ofReal_neg] using
    tendstoUniformlyOn_expTaylorPos (-t) hK

/-- Uniform convergence of `(expTaylorPos t m * expTaylorNeg t m)` to the constant function `1` on
every compact set `K ⊆ ℂ`. -/
theorem tendstoUniformlyOn_expTaylorPos_mul_expTaylorNeg (t : ℝ) {K : Set ℂ} (hK : IsCompact K) :
    TendstoUniformlyOn (fun m z ↦ (expTaylorPos t m * expTaylorNeg t m).eval z)
      (fun _ ↦ (1 : ℂ)) atTop K := by
  obtain ⟨R, hRpos, hR⟩ := hK.isBounded.exists_pos_norm_le
  let B : ℝ := Real.exp (|t| * R)
  have hBpos : 0 < B := Real.exp_pos _
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hδ : 0 < ε / (2 * B) := div_pos hε (by positivity)
  have hP := (Metric.tendstoUniformlyOn_iff.mp (tendstoUniformlyOn_expTaylorPos t hK))
    (ε / (2 * B)) hδ
  have hQ := (Metric.tendstoUniformlyOn_iff.mp (tendstoUniformlyOn_expTaylorNeg t hK))
    (ε / (2 * B)) hδ
  filter_upwards [hP, hQ] with m hPm hQm z hz
  have hzR : ‖z‖ ≤ R := hR z hz
  have hP_bd : ‖(expTaylorPos t m).eval z‖ ≤ B :=
    (norm_eval_expTaylorPos_le t m z).trans (Real.exp_le_exp.mpr (by gcongr))
  have hExp_bd : ‖Complex.exp (-(t : ℂ) * z)‖ ≤ B := by
    refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr ?_)
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    gcongr
  have hexp_one : Complex.exp ((t : ℂ) * z) * Complex.exp (-(t : ℂ) * z) = 1 := by
    rw [← Complex.exp_add, show (t : ℂ) * z + -(t : ℂ) * z = 0 by ring, Complex.exp_zero]
  rw [dist_eq_norm, Polynomial.eval_mul, ← hexp_one]
  have hsplit : Complex.exp ((t : ℂ) * z) * Complex.exp (-(t : ℂ) * z) -
        (expTaylorPos t m).eval z * (expTaylorNeg t m).eval z =
      (Complex.exp ((t : ℂ) * z) - (expTaylorPos t m).eval z) * Complex.exp (-(t : ℂ) * z) +
        (expTaylorPos t m).eval z *
          (Complex.exp (-(t : ℂ) * z) - (expTaylorNeg t m).eval z) := by ring
  rw [hsplit]
  have hdP : ‖Complex.exp ((t : ℂ) * z) - (expTaylorPos t m).eval z‖ < ε / (2 * B) := by
    simpa [dist_eq_norm] using hPm z hz
  have hdQ : ‖Complex.exp (-(t : ℂ) * z) - (expTaylorNeg t m).eval z‖ < ε / (2 * B) := by
    simpa [dist_eq_norm] using hQm z hz
  calc ‖(Complex.exp ((t : ℂ) * z) - (expTaylorPos t m).eval z) * Complex.exp (-(t : ℂ) * z) +
        (expTaylorPos t m).eval z *
          (Complex.exp (-(t : ℂ) * z) - (expTaylorNeg t m).eval z)‖
      ≤ ‖Complex.exp ((t : ℂ) * z) - (expTaylorPos t m).eval z‖ *
          ‖Complex.exp (-(t : ℂ) * z)‖ +
        ‖(expTaylorPos t m).eval z‖ *
          ‖Complex.exp (-(t : ℂ) * z) - (expTaylorNeg t m).eval z‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
    _ < (ε / (2 * B)) * B + B * (ε / (2 * B)) := by
        have h1 : ‖Complex.exp ((t : ℂ) * z) - (expTaylorPos t m).eval z‖ *
            ‖Complex.exp (-(t : ℂ) * z)‖ < (ε / (2 * B)) * B := by
          nlinarith [norm_nonneg (Complex.exp ((t : ℂ) * z) - (expTaylorPos t m).eval z),
            norm_nonneg (Complex.exp (-(t : ℂ) * z))]
        have h2 : ‖(expTaylorPos t m).eval z‖ *
            ‖Complex.exp (-(t : ℂ) * z) - (expTaylorNeg t m).eval z‖ < B * (ε / (2 * B)) := by
          nlinarith [norm_nonneg ((expTaylorPos t m).eval z),
            norm_nonneg (Complex.exp (-(t : ℂ) * z) - (expTaylorNeg t m).eval z)]
        linarith
    _ = ε := by field_simp [hBpos.ne']; ring

private lemma tendsto_apolarNorm_sq_expTaylorPos_mul_expTaylorNeg (t : ℝ) :
    Tendsto (fun m ↦ apolarNorm (expTaylorPos t m * expTaylorNeg t m) ^ 2)
      atTop (𝓝 (1 : ℝ)) := by
  let F : ℕ → ℂ → ℝ := fun m z ↦
    ‖(expTaylorPos t m * expTaylorNeg t m).eval z‖ ^ 2 * Real.exp (-‖z‖ ^ 2)
  let Flim : ℂ → ℝ := fun z ↦ ‖(1 : Polynomial ℂ).eval z‖ ^ 2 * Real.exp (-‖z‖ ^ 2)
  let bound : ℂ → ℝ := fun z ↦ Real.exp (8 * t ^ 2) * Real.exp (-(1 / 2 : ℝ) * ‖z‖ ^ 2)
  have h_meas : ∀ m : ℕ, AEStronglyMeasurable (F m) volume := fun m ↦
    (by fun_prop : Continuous (F m)).aestronglyMeasurable
  have h_int_half : Integrable (fun z : ℂ ↦ Real.exp (-(1 / 2 : ℝ) * ‖z‖ ^ 2)) volume := by
    have hpow := Complex.integrable_norm_pow_gaussianPlanarMeasure (α := 1 / 2) (by norm_num) 0
    simp only [pow_zero] at hpow
    have h0 := (Complex.integrable_gaussianPlanarMeasure_iff (α := 1 / 2) (by norm_num)
      (f := fun _ : ℂ ↦ (1 : ℝ))).mp hpow
    have hpi : (2 * Real.pi) * ((1 / 2 : ℝ) / Real.pi) = 1 := by
      field_simp [Real.pi_ne_zero]
    convert h0.const_mul (2 * Real.pi) using 1
    ext z
    simp only [smul_eq_mul, mul_one, ← mul_assoc, hpi, one_mul]
  have h_bound_int : Integrable bound volume := h_int_half.const_mul _
  have h_dom : ∀ m : ℕ, ∀ᵐ z : ℂ ∂volume, ‖F m z‖ ≤ bound z := fun m ↦
    ae_of_all _ fun z ↦ by
      have hF_nn : 0 ≤ F m z := by dsimp only [F]; positivity
      rw [Real.norm_of_nonneg hF_nn]
      have hprod : ‖(expTaylorPos t m * expTaylorNeg t m).eval z‖ ≤ Real.exp (2 * |t| * ‖z‖) := by
        rw [Polynomial.eval_mul, norm_mul]
        calc ‖(expTaylorPos t m).eval z‖ * ‖(expTaylorNeg t m).eval z‖
            ≤ Real.exp (|t| * ‖z‖) * Real.exp (|t| * ‖z‖) :=
              mul_le_mul (norm_eval_expTaylorPos_le t m z) (norm_eval_expTaylorNeg_le t m z)
                (norm_nonneg _) (Real.exp_nonneg _)
          _ = Real.exp (2 * |t| * ‖z‖) := by rw [← Real.exp_add]; ring_nf
      have hsq_bd : ‖(expTaylorPos t m * expTaylorNeg t m).eval z‖ ^ 2 ≤
          Real.exp (4 * |t| * ‖z‖) := by
        calc ‖(expTaylorPos t m * expTaylorNeg t m).eval z‖ ^ 2
            ≤ (Real.exp (2 * |t| * ‖z‖)) ^ 2 :=
              sq_le_sq' (by linarith [norm_nonneg ((expTaylorPos t m * expTaylorNeg t m).eval z),
                Real.exp_pos (2 * |t| * ‖z‖)]) hprod
          _ = Real.exp (4 * |t| * ‖z‖) := by rw [sq, ← Real.exp_add]; ring_nf
      calc F m z ≤ Real.exp (4 * |t| * ‖z‖) * Real.exp (-‖z‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hsq_bd (Real.exp_nonneg _)
        _ = Real.exp (4 * |t| * ‖z‖ - ‖z‖ ^ 2) := by rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp (8 * t ^ 2 + -(1 / 2 : ℝ) * ‖z‖ ^ 2) := by
            refine Real.exp_le_exp.mpr ?_
            have hcomplete : 0 ≤ (‖z‖ - 4 * |t|) ^ 2 := sq_nonneg _
            nlinarith [sq_abs t]
        _ = bound z := by dsimp only [bound]; rw [Real.exp_add]
  have h_pt : ∀ᵐ z : ℂ ∂volume, Tendsto (fun m ↦ F m z) atTop (𝓝 (Flim z)) :=
    ae_of_all _ fun z ↦ by
      have hev : Tendsto (fun m ↦ (expTaylorPos t m * expTaylorNeg t m).eval z)
          atTop (𝓝 (1 : ℂ)) :=
        (tendstoUniformlyOn_expTaylorPos_mul_expTaylorNeg t isCompact_singleton).tendsto_at
          (Set.mem_singleton z)
      have hcont : Continuous (fun w : ℂ ↦ ‖w‖ ^ 2 * Real.exp (-‖z‖ ^ 2)) := by fun_prop
      simpa only [F, Flim, Function.comp_def, Polynomial.eval_one] using (hcont.tendsto 1).comp hev
  have hint_tend := tendsto_integral_of_dominated_convergence bound h_meas h_bound_int h_dom h_pt
  have hmul := hint_tend.const_mul (1 / Real.pi)
  dsimp only [F, Flim] at hmul
  simp_rw [← apolarNorm_sq_eq_bargmann_complex_integral] at hmul
  simpa only [apolarNorm_one, one_pow] using hmul

/-- Bargmann limit–integral interchange:
`lim_{m → ∞} ⟨expTaylorPos t m * expTaylorNeg t m, expTaylorPos t m * expTaylorNeg t m⟩_a = 1`. -/
theorem tendsto_apolarInner_expTaylorPos_mul_expTaylorNeg_self (t : ℝ) :
    Tendsto
      (fun m ↦ apolarInner (expTaylorPos t m * expTaylorNeg t m)
        (expTaylorPos t m * expTaylorNeg t m))
      atTop (𝓝 (1 : ℂ)) := by
  have h := (Complex.continuous_ofReal.tendsto (1 : ℝ)).comp
    (tendsto_apolarNorm_sq_expTaylorPos_mul_expTaylorNeg t)
  simpa only [Function.comp_def, Complex.ofReal_pow, Complex.ofReal_one,
    ← apolarInner_self_eq_ofReal_apolarNorm_sq] using h

/-- Limit of the product's apolar norm:
`lim_{m → ∞} ‖expTaylorPos t m * expTaylorNeg t m‖_a = 1`. -/
theorem tendsto_apolarNorm_expTaylorPos_mul_expTaylorNeg_eq_one (t : ℝ) :
    Tendsto (fun m ↦ apolarNorm (expTaylorPos t m * expTaylorNeg t m)) atTop (𝓝 (1 : ℝ)) := by
  have h := (Real.continuous_sqrt.tendsto 1).comp
    (tendsto_apolarNorm_sq_expTaylorPos_mul_expTaylorNeg t)
  simpa only [Function.comp_def, Real.sqrt_one,
    Real.sqrt_sq (apolarNorm_nonneg _)] using h

/-- Quantitative asymptotic closeness: for every `t : ℝ` and `ε > 0`, eventually `‖P_{t, m}
Q_{t, m}‖_a` is within `ε` of `1` while `‖P_{t, m}‖_a ‖Q_{t, m}‖_a` is within `ε` of `exp(t^2)`. -/
theorem eventually_apolarNorm_expTaylor_close (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in atTop,
      |apolarNorm (expTaylorPos t m * expTaylorNeg t m) - 1| < ε ∧
        |apolarNorm (expTaylorPos t m) * apolarNorm (expTaylorNeg t m) - Real.exp (t ^ 2)| < ε := by
  have h1 := (Metric.tendsto_nhds.mp
    (tendsto_apolarNorm_expTaylorPos_mul_expTaylorNeg_eq_one t)) ε hε
  have h2 := (Metric.tendsto_nhds.mp
    (tendsto_apolarNorm_expTaylorPos_mul_expTaylorNeg t)) ε hε
  filter_upwards [h1, h2] with m hm1 hm2
  simpa only [Real.dist_eq] using And.intro hm1 hm2

/-! ### 4. Impossibility of Degree-Independent Non-Homogeneous Bombieri Inequalities -/

/-- For every constant `C : ℝ`, there exist `t > 0` and `m ≥ 1` such that
`C * ‖P_{t, m} Q_{t, m}‖_a < ‖P_{t, m}‖_a * ‖Q_{t, m}‖_a`. -/
theorem exists_expTaylor_apolarNorm_mul_lt (C : ℝ) :
    ∃ t > (0 : ℝ), ∃ m ≥ 1,
      C * apolarNorm (expTaylorPos t m * expTaylorNeg t m) <
        apolarNorm (expTaylorPos t m) * apolarNorm (expTaylorNeg t m) := by
  let B : ℝ := max C 1
  have hB1 : 1 ≤ B := le_max_right C 1
  have hCB : C ≤ B := le_max_left C 1
  let t : ℝ := B + 1
  have ht : t > 0 := by linarith
  have hexp : 2 * B + 3 ≤ Real.exp (t ^ 2) := by
    have h1 := Real.add_one_le_exp (t ^ 2)
    have h2 : 2 * B + 2 ≤ t ^ 2 := by dsimp only [t]; nlinarith
    linarith
  have hev := (eventually_ge_atTop 1).and
    (eventually_apolarNorm_expTaylor_close t (ε := 1 / 2) (by norm_num))
  obtain ⟨m, hm, hclose1, hclose2⟩ := hev.exists
  refine ⟨t, ht, m, hm, ?_⟩
  have hnorm_nn : 0 ≤ apolarNorm (expTaylorPos t m * expTaylorNeg t m) := apolarNorm_nonneg _
  have hupper : apolarNorm (expTaylorPos t m * expTaylorNeg t m) < 3 / 2 :=
    by linarith [(abs_lt.mp hclose1).2]
  have hlower : Real.exp (t ^ 2) - 1 / 2 <
      apolarNorm (expTaylorPos t m) * apolarNorm (expTaylorNeg t m) :=
    by linarith [(abs_lt.mp hclose2).1]
  nlinarith

/-- Refutation of a degree-independent Bombieri constant along the exponential Taylor family: there
is no `C > 0` such that `C ‖P_{t, m} Q_{t, m}‖_a ≥ ‖P_{t, m}‖_a ‖Q_{t, m}‖_a` for all `t > 0` and
`m ≥ 1`. -/
theorem not_exists_bombieri_const_expTaylor :
    ¬ ∃ C > (0 : ℝ), ∀ t > (0 : ℝ), ∀ m ≥ 1,
      C * apolarNorm (expTaylorPos t m * expTaylorNeg t m) ≥
        apolarNorm (expTaylorPos t m) * apolarNorm (expTaylorNeg t m) := by
  rintro ⟨C, _, hC⟩
  obtain ⟨t, ht, m, hm, hlt⟩ := exists_expTaylor_apolarNorm_mul_lt C
  linarith [hC t ht m hm]

/-- Univariate non-homogeneous impossibility: there is no degree-independent constant `C > 0` such
that `C ‖P Q‖_a ≥ ‖P‖_a ‖Q‖_a` holds for all non-monomial complex polynomials `P, Q`. -/
theorem not_exists_degree_independent_bombieri_nonhomogeneous_polynomial :
    ¬ ∃ C > (0 : ℝ), ∀ P Q : Polynomial ℂ,
      (∀ n c, P ≠ Polynomial.monomial n c) → (∀ n c, Q ≠ Polynomial.monomial n c) →
        C * apolarNorm (P * Q) ≥ apolarNorm P * apolarNorm Q := by
  rintro ⟨C, hCpos, hC⟩
  exact not_exists_bombieri_const_expTaylor ⟨C, hCpos, fun t ht m hm ↦
    hC (expTaylorPos t m) (expTaylorNeg t m)
      (expTaylorPos_ne_monomial ht.ne' hm) (expTaylorNeg_ne_monomial ht.ne' hm)⟩

/-- Concrete factor-norm benchmark at `t = 1, m = 1`:
`‖1 + X‖_a * ‖1 - X‖_a = 2`. -/
theorem apolarNorm_expTaylorPos_one_one_mul :
    apolarNorm (expTaylorPos 1 1) * apolarNorm (expTaylorNeg 1 1) = 2 := by
  rw [apolarNorm_expTaylorPos_mul_eq_sum]
  norm_num [Finset.sum_range_succ]

/-- Concrete product-norm benchmark at `t = 1, m = 1`:
`‖(1 + X)(1 - X)‖_a = ‖1 - X^2‖_a = √3`. -/
theorem apolarNorm_expTaylorPos_mul_expTaylorNeg_one_one :
    apolarNorm (expTaylorPos 1 1 * expTaylorNeg 1 1) = Real.sqrt 3 := by
  have hP : expTaylorPos 1 1 = 1 + Polynomial.X := by
    rw [expTaylorPos_def, Finset.sum_range_succ, Finset.sum_range_one]
    simp
  have hQ : expTaylorNeg 1 1 = 1 - Polynomial.X := by
    rw [expTaylorNeg_def, Finset.sum_range_succ, Finset.sum_range_one]
    simp [sub_eq_add_neg]
  have hprod : expTaylorPos 1 1 * expTaylorNeg 1 1 = 1 - Polynomial.X ^ 2 := by
    rw [hP, hQ]; ring
  have hdeg : (1 - Polynomial.X ^ 2 : Polynomial ℂ).natDegree ≤ 2 := by compute_degree!
  have hsq : apolarNorm (1 - Polynomial.X ^ 2 : Polynomial ℂ) ^ 2 = 3 := by
    rw [apolarNorm_sq_eq_sum_range_of_natDegree_le (1 - Polynomial.X ^ 2 : Polynomial ℂ) hdeg]
    simp [Finset.sum_range_succ, Polynomial.coeff_one, Polynomial.coeff_X_pow]
    norm_num
  rw [hprod, ← Real.sqrt_sq (apolarNorm_nonneg _), hsq]

/-- Concrete strict-cancellation witness at `t = 1, m = 1`:
`‖(1 + X)(1 - X)‖_a = √3 < 2 = ‖1 + X‖_a * ‖1 - X‖_a`. -/
theorem apolarNorm_mul_lt_expTaylor_one_one :
    apolarNorm (expTaylorPos 1 1 * expTaylorNeg 1 1) <
      apolarNorm (expTaylorPos 1 1) * apolarNorm (expTaylorNeg 1 1) := by
  rw [apolarNorm_expTaylorPos_mul_expTaylorNeg_one_one, apolarNorm_expTaylorPos_one_one_mul]
  exact Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)

end Poly

namespace MvPoly

open MvPolynomial

/-- For every dimension `d ≥ 1` and every constant `C : ℝ`, there exist non-homogeneous polynomials
`P, Q : MvPolynomial (Fin d) ℂ` such that `C * ‖P * Q‖_a < ‖P‖_a * ‖Q‖_a`. -/
theorem exists_nonhomogeneous_apolarNorm_mul_lt (d : ℕ) [NeZero d] (C : ℝ) :
    ∃ P Q : MvPolynomial (Fin d) ℂ,
      (∀ n, ¬ P.IsHomogeneous n) ∧ (∀ n, ¬ Q.IsHomogeneous n) ∧
        C * apolarNorm (P * Q) < apolarNorm P * apolarNorm Q := by
  obtain ⟨t, ht, m, hm, hlt⟩ := Poly.exists_expTaylor_apolarNorm_mul_lt C
  refine ⟨Polynomial.aeval (X (0 : Fin d)) (Poly.expTaylorPos t m),
    Polynomial.aeval (X (0 : Fin d)) (Poly.expTaylorNeg t m),
    Poly.not_isHomogeneous_aeval_X_expTaylorPos 0 ht.ne' hm,
    Poly.not_isHomogeneous_aeval_X_expTaylorNeg 0 ht.ne' hm, ?_⟩
  rw [← map_mul, Poly.apolarNorm_aeval_X, Poly.apolarNorm_aeval_X,
    Poly.apolarNorm_aeval_X]
  exact hlt

/-- Main multivariate impossibility result: for every dimension `d ≥ 1`, there is no
degree-independent constant `C > 0` satisfying `C ‖P Q‖_a ≥ ‖P‖_a ‖Q‖_a` for all non-homogeneous
polynomials `P, Q ∈ ℂ[z_1, ..., z_d]`. -/
theorem not_exists_degree_independent_bombieri_nonhomogeneous (d : ℕ) [NeZero d] :
    ¬ ∃ C > (0 : ℝ), ∀ P Q : MvPolynomial (Fin d) ℂ,
      (∀ n, ¬ P.IsHomogeneous n) → (∀ n, ¬ Q.IsHomogeneous n) →
        C * apolarNorm (P * Q) ≥ apolarNorm P * apolarNorm Q := by
  rintro ⟨C, _, hC⟩
  obtain ⟨P, Q, hP, hQ, hlt⟩ := exists_nonhomogeneous_apolarNorm_mul_lt d C
  linarith [hC P Q hP hQ]

/-- Unrestricted multivariate corollary: for every dimension `d ≥ 1`, there is no
degree-independent constant `C > 0` satisfying `C ‖P Q‖_a ≥ ‖P‖_a ‖Q‖_a` for all polynomials
`P, Q ∈ ℂ[z_1, ..., z_d]`. -/
theorem not_exists_degree_independent_bombieri (d : ℕ) [NeZero d] :
    ¬ ∃ C > (0 : ℝ), ∀ P Q : MvPolynomial (Fin d) ℂ,
      C * apolarNorm (P * Q) ≥ apolarNorm P * apolarNorm Q := by
  rintro ⟨C, hCpos, hC⟩
  exact not_exists_degree_independent_bombieri_nonhomogeneous d
    ⟨C, hCpos, fun P Q _ _ ↦ hC P Q⟩

end MvPoly

end Papers.arxiv_2607_07482
