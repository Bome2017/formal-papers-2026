module
/- Source paper attribution (adapted work):
   Adapted from: Mario DeFranco, "On recurrence relations arising from NRS(2)
   applied to a cubic polynomial", arXiv:2602.12494 (v1),
   https://arxiv.org/abs/2602.12494. Copyright (c) 2026 Mario DeFranco,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (CC BY 4.0 Section 5). Modifications: AI-generated Lean 4
   formalization; no endorsement by the original author is implied.
-/

public import Papers.arxiv_2602_12494.TreePositivity
public import Papers.arxiv_2602_12494.TreeRecurrence
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Combinatorial Positivity and Rational-Function Synthesis for Cubic NRS(2)

This module completes the end-to-end synthesis of Mario DeFranco, *"On recurrence relations arising
from NRS(2) applied to a cubic polynomial"* (`arXiv:2602.12494v1`), under standard Lean axioms.

Combining the cubic NRS(2) leading-coefficient recurrences and homogeneous polynomial realization
from `CubicRecurrence` and `TreeRecurrence` with the centered-path positivity formulas in
`TreePositivity`, we establish:
1. Explicit combinatorial expansions of the leading-coefficient error polynomials
   `Papers.arxiv_2602_12494.nrs2ErrLeadZero`, `Papers.arxiv_2602_12494.nrs2ErrLeadOne`, and
   `Papers.arxiv_2602_12494.nrs2ErrLeadNegOne` in $\mathbb{Z}[u_1, u_2]$ over radius-value trees
   and complete homogeneous symmetric polynomials $h_k(u_1, u_2)$.
2. Nonnegativity of all monomial coefficients, strict positivity of the top-degree monomial
   coefficients, and permutation symmetry in $(u_1, u_2)$ for all $n \in \mathbb{N}$.
3. Exact representations of these leading coefficients evaluated at reciprocal zeros
   $(z_1^{-1}, z_2^{-1})$ of $f(z) = (1 - z_1^{-1} z)(1 - z_2^{-1} z)(1 - z_3^{-1} z)$ over any
   field $K$ (including $\mathbb{C}$) as positive-coefficient rational functions
   $P(z_1, z_2) / (z_1 z_2)^t$, together with strict real positivity for positive zeros
   $z_1, z_2 > 0$.
4. Joint intended-domain non-vacuity on the non-degenerate complex cubic
   `Papers.arxiv_2602_12494.cubicFromRecipZeros (2 : ℂ) 3 5`, verifying degree `3`, constant
   term `1`, nonvanishing denominators and Jacobian determinants, and both NRS(2) error-fraction
   equations on $\mathbb{C}$.

## Main declarations

* **Zeros and degree of `Papers.arxiv_2602_12494.cubicFromRecipZeros`**:
  * `Papers.arxiv_2602_12494.natDegree_cubicFromRecipZeros`,
    `Papers.arxiv_2602_12494.natDegree_cubicFromRecipZeros_inv`,
    `Papers.arxiv_2602_12494.eval_cubicFromRecipZeros_inv_left`,
    `Papers.arxiv_2602_12494.eval_cubicFromRecipZeros_inv_mid`,
    `Papers.arxiv_2602_12494.eval_cubicFromRecipZeros_inv_right`.
* **Combinatorial expansions of leading error polynomials**:
  * `Papers.arxiv_2602_12494.PlaneTernaryTree.projL_shift_neg_one_treeSumE_eq_sum_Icc`.
  * `Papers.arxiv_2602_12494.nrs2ErrLeadZero_eq_sum_rvTwoPrimeSet`,
    `Papers.arxiv_2602_12494.nrs2ErrLeadOne_eq_sum_hsymm`,
    `Papers.arxiv_2602_12494.nrs2ErrLeadNegOne_eq_sum_hsymm`.
* **Monomial positivity and symmetry**:
  * `Papers.arxiv_2602_12494.coeff_evalHomog_nonneg`,
    `Papers.arxiv_2602_12494.coeff_single_zero_evalHomog`,
    `Papers.arxiv_2602_12494.isSymmetric_evalHomog`.
  * `Papers.arxiv_2602_12494.coeff_nrs2ErrLeadZero_nonneg`,
    `Papers.arxiv_2602_12494.coeff_nrs2ErrLeadOne_nonneg`,
    `Papers.arxiv_2602_12494.coeff_nrs2ErrLeadNegOne_nonneg`.
  * `Papers.arxiv_2602_12494.coeff_top_nrs2ErrLeadZero_pos`,
    `Papers.arxiv_2602_12494.coeff_top_nrs2ErrLeadOne_pos`,
    `Papers.arxiv_2602_12494.coeff_top_nrs2ErrLeadNegOne_pos`.
  * `Papers.arxiv_2602_12494.isSymmetric_nrs2ErrLeadZero`,
    `Papers.arxiv_2602_12494.isSymmetric_nrs2ErrLeadOne`,
    `Papers.arxiv_2602_12494.isSymmetric_nrs2ErrLeadNegOne`.
* **Positive-coefficient rational functions in the zeros of $f(z)$ and $\mathbb{C}[X]$ witness**:
  * `Papers.arxiv_2602_12494.aeval_inv_of_isHomogeneous_of_isSymmetric`,
    `Papers.arxiv_2602_12494.aeval_inv_nrs2ErrLeadZero`,
    `Papers.arxiv_2602_12494.aeval_inv_nrs2ErrLeadOne`,
    `Papers.arxiv_2602_12494.aeval_inv_nrs2ErrLeadNegOne`.
  * `Papers.arxiv_2602_12494.aeval_nrs2ErrLeadZero_pos`,
    `Papers.arxiv_2602_12494.aeval_nrs2ErrLeadOne_pos`,
    `Papers.arxiv_2602_12494.aeval_nrs2ErrLeadNegOne_pos`,
    `Papers.arxiv_2602_12494.aeval_inv_nrs2ErrLeadZero_pos`,
    `Papers.arxiv_2602_12494.aeval_inv_nrs2ErrLeadOne_pos`,
    `Papers.arxiv_2602_12494.aeval_inv_nrs2ErrLeadNegOne_pos`.
  * `Papers.arxiv_2602_12494.cubicFromRecipZeros_two_three_five_complex_nrs2`.

## Source correspondence

* Abstract (`arXiv:2602.12494v1`, line 52) and Introduction (`arXiv:2602.12494v1`, lines 56–67):
  * Zeros $z_i = u_i^{-1}$ of $f(z) = \prod_{i=1}^3 (1 - u_i z)$:
    `Papers.arxiv_2602_12494.natDegree_cubicFromRecipZeros`,
    `Papers.arxiv_2602_12494.natDegree_cubicFromRecipZeros_inv`,
    `Papers.arxiv_2602_12494.eval_cubicFromRecipZeros_inv_left`,
    `Papers.arxiv_2602_12494.eval_cubicFromRecipZeros_inv_mid`,
    `Papers.arxiv_2602_12494.eval_cubicFromRecipZeros_inv_right`.
  * Positive-coefficient rational functions in the zeros of $f(z)$:
    `Papers.arxiv_2602_12494.aeval_inv_of_isHomogeneous_of_isSymmetric`,
    `Papers.arxiv_2602_12494.aeval_inv_nrs2ErrLeadZero`,
    `Papers.arxiv_2602_12494.aeval_inv_nrs2ErrLeadOne`,
    `Papers.arxiv_2602_12494.aeval_inv_nrs2ErrLeadNegOne`,
    `Papers.arxiv_2602_12494.coeff_nrs2ErrLeadZero_nonneg`,
    `Papers.arxiv_2602_12494.coeff_nrs2ErrLeadOne_nonneg`,
    `Papers.arxiv_2602_12494.coeff_nrs2ErrLeadNegOne_nonneg`,
    `Papers.arxiv_2602_12494.coeff_top_nrs2ErrLeadZero_pos`,
    `Papers.arxiv_2602_12494.coeff_top_nrs2ErrLeadOne_pos`,
    `Papers.arxiv_2602_12494.coeff_top_nrs2ErrLeadNegOne_pos`,
    `Papers.arxiv_2602_12494.aeval_inv_nrs2ErrLeadZero_pos`,
    `Papers.arxiv_2602_12494.aeval_inv_nrs2ErrLeadOne_pos`,
    `Papers.arxiv_2602_12494.aeval_inv_nrs2ErrLeadNegOne_pos`.
* Section 2 (`\label{rr}`,
  `arXiv:2602.12494v1`, lines 69–102):
  `Papers.arxiv_2602_12494.cubicFromRecipZeros_two_three_five_complex_nrs2`.
* Section 5 (`\label{pos}`, `\eqref{sum prime}`,
  `arXiv:2602.12494v1`, lines 608, 623–633, 878–938):
  `Papers.arxiv_2602_12494.PlaneTernaryTree.projL_shift_neg_one_treeSumE_eq_sum_Icc`,
  `Papers.arxiv_2602_12494.nrs2ErrLeadZero_eq_sum_rvTwoPrimeSet`,
  `Papers.arxiv_2602_12494.nrs2ErrLeadOne_eq_sum_hsymm`,
  `Papers.arxiv_2602_12494.nrs2ErrLeadNegOne_eq_sum_hsymm`,
  `Papers.arxiv_2602_12494.coeff_evalHomog_nonneg`,
  `Papers.arxiv_2602_12494.coeff_single_zero_evalHomog`,
  `Papers.arxiv_2602_12494.isSymmetric_evalHomog`,
  `Papers.arxiv_2602_12494.isSymmetric_nrs2ErrLeadZero`,
  `Papers.arxiv_2602_12494.isSymmetric_nrs2ErrLeadOne`,
  `Papers.arxiv_2602_12494.isSymmetric_nrs2ErrLeadNegOne`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_12494

section CubicZeros

open Polynomial

/-- Over a commutative ring with no zero divisors, `cubicFromRecipZeros u₁ u₂ u₃` has degree `3`
whenever the reciprocal zeros `u₁`, `u₂`, and `u₃` are nonzero. -/
theorem natDegree_cubicFromRecipZeros {R : Type*} [CommRing R] [NoZeroDivisors R]
    {u₁ u₂ u₃ : R} (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0) (hu₃ : u₃ ≠ 0) :
    (cubicFromRecipZeros u₁ u₂ u₃).natDegree = 3 := by
  refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦
    coeff_cubicFromRecipZeros_of_three_lt u₁ u₂ u₃ hn) (le_natDegree_of_ne_zero ?_)
  rw [coeff_cubicFromRecipZeros_three]
  exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hu₁ hu₂) hu₃)

section FieldZeros

variable {K : Type*} [Field K]

/-- Over a field, `z₁` is a root of `cubicFromRecipZeros z₁⁻¹ z₂⁻¹ z₃⁻¹` whenever `z₁ ≠ 0`. -/
@[simp, grind =]
theorem eval_cubicFromRecipZeros_inv_left {z₁ : K} (hz₁ : z₁ ≠ 0) (z₂ z₃ : K) :
    eval z₁ (cubicFromRecipZeros z₁⁻¹ z₂⁻¹ z₃⁻¹) = 0 := by
  rw [cubicFromRecipZeros_def]
  simp [hz₁]

/-- Over a field, `z₂` is a root of `cubicFromRecipZeros z₁⁻¹ z₂⁻¹ z₃⁻¹` whenever `z₂ ≠ 0`. -/
@[simp, grind =]
theorem eval_cubicFromRecipZeros_inv_mid (z₁ : K) {z₂ : K} (hz₂ : z₂ ≠ 0) (z₃ : K) :
    eval z₂ (cubicFromRecipZeros z₁⁻¹ z₂⁻¹ z₃⁻¹) = 0 := by
  rw [cubicFromRecipZeros_def]
  simp [hz₂]

/-- Over a field, `z₃` is a root of `cubicFromRecipZeros z₁⁻¹ z₂⁻¹ z₃⁻¹` whenever `z₃ ≠ 0`. -/
@[simp, grind =]
theorem eval_cubicFromRecipZeros_inv_right (z₁ z₂ : K) {z₃ : K} (hz₃ : z₃ ≠ 0) :
    eval z₃ (cubicFromRecipZeros z₁⁻¹ z₂⁻¹ z₃⁻¹) = 0 := by
  rw [cubicFromRecipZeros_def]
  simp [hz₃]

/-- Over a field, `cubicFromRecipZeros z₁⁻¹ z₂⁻¹ z₃⁻¹` has degree `3` whenever `z₁`, `z₂`, and `z₃`
are nonzero. -/
@[simp, grind =]
theorem natDegree_cubicFromRecipZeros_inv {z₁ z₂ z₃ : K}
    (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (hz₃ : z₃ ≠ 0) :
    (cubicFromRecipZeros z₁⁻¹ z₂⁻¹ z₃⁻¹).natDegree = 3 :=
  natDegree_cubicFromRecipZeros (inv_ne_zero hz₁) (inv_ne_zero hz₂) (inv_ne_zero hz₃)

end FieldZeros

end CubicZeros

namespace PlaneTernaryTree

/-- Explicit odd-index $\mathrm{CH}_2$-basis expansion of $L(S_{-1}(E(n)))$ in terms of the
root-value multiplicities `rvPosCoeff`. -/
theorem projL_shift_neg_one_treeSumE_eq_sum_Icc (n : ℕ) :
    TildeCH2.projL (TildeCH2.shift (-1) (treeSumE n)) =
      ∑ m ∈ Finset.Icc (1 : ℕ) (3 ^ n),
        ((rvPosCoeff n (2 * (m : ℤ)) : ℤ) - (rvPosCoeff n (-2 * (m : ℤ)) : ℤ)) •
          CH2.h (2 * m - 1) := by
  have hsup := (CH2.isSupportedParityLe_def (2 * 3 ^ n - 1)
    (TildeCH2.projL (TildeCH2.shift (-1) (treeSumE n)))).mp
      (CH2.isSupportedParityLe_projL_shift_treeSumE n)
  have h3pos : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by decide)
  ext i
  rw [CH2.coeff_sum]
  by_cases hi : i ≤ 2 * 3 ^ n - 1 ∧ i % 2 = 1
  · rcases hi with ⟨hle, hodd⟩
    set m := i / 2 + 1
    have hm_mem : m ∈ Finset.Icc 1 (3 ^ n) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hm_eq : 2 * m - 1 = i := by omega
    rw [Finset.sum_eq_single m
      (fun k hk hkm ↦ by
        rw [Finset.mem_Icc] at hk
        rw [CH2.coeff_smul, CH2.coeff_h, ite_eq_right (by omega : 2 * k - 1 ≠ i), mul_zero])
      (fun hnot ↦ absurd hm_mem hnot)]
    rw [CH2.coeff_smul, CH2.coeff_h, ite_eq_left hm_eq, mul_one,
      coeff_projL_shift_neg_one_treeSumE_eq_sub,
      show (i : ℤ) + 1 = 2 * (m : ℤ) by omega,
      show -(i : ℤ) - 1 = -2 * (m : ℤ) by omega]
  · have hlhs : (TildeCH2.projL (TildeCH2.shift (-1) (treeSumE n))).coeff i = 0 := by
      by_contra hne
      rcases hsup i hne with ⟨hle, hpar⟩
      exact hi ⟨hle, by omega⟩
    rw [hlhs, eq_comm]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    rw [Finset.mem_Icc] at hm
    have hne : 2 * m - 1 ≠ i := by omega
    rw [CH2.coeff_smul, CH2.coeff_h, ite_eq_right hne, mul_zero]

end PlaneTernaryTree

section LeadingErrorPositivity

open MvPolynomial

/-! ### Combinatorial Radius-Value Tree Expansions of Leading Error Polynomials -/

/-- Positive combinatorial expansion of the leading error polynomial
$\mathrm{err}_0(n, 0) \in \mathbb{Z}[u_1, u_2]$ as an unsigned sum over the filtered radius-value
tree set $\mathrm{RV}_{n;2}'$. -/
theorem nrs2ErrLeadZero_eq_sum_rvTwoPrimeSet (n : ℕ) :
    nrs2ErrLeadZero n =
      ∑ T ∈ PlaneTernaryTree.rvTwoPrimeSet n,
        (X 0 * X 1) ^ ((2 * 3 ^ n - T.val.toNat) / 2) *
          MvPolynomial.hsymm (Fin 2) ℤ T.val.toNat := by
  rw [nrs2ErrLeadZero_eq_evalHomog_treeSumE,
    PlaneTernaryTree.projL_treeSumE_eq_sum_rvTwoPrimeSet, map_sum]
  exact Finset.sum_congr rfl fun T _ ↦ CH2.evalHomog_h (2 * 3 ^ n) T.val.toNat

/-- Combinatorial expansion of the leading error polynomial
$\mathrm{err}_0(n, 1) \in \mathbb{Z}[u_1, u_2]$ in the complete homogeneous basis
$h_{2m - 1}(u_1, u_2)$ with coefficients $c_{2m} - c_{-2m}$. -/
theorem nrs2ErrLeadOne_eq_sum_hsymm (n : ℕ) :
    nrs2ErrLeadOne n =
      ∑ m ∈ Finset.Icc (1 : ℕ) (3 ^ n),
        ((PlaneTernaryTree.rvPosCoeff n (2 * (m : ℤ)) : ℤ) -
            (PlaneTernaryTree.rvPosCoeff n (-2 * (m : ℤ)) : ℤ)) •
          ((X 0 * X 1) ^ ((2 * 3 ^ n - 2 * m) / 2) *
            MvPolynomial.hsymm (Fin 2) ℤ (2 * m - 1)) := by
  rw [nrs2ErrLeadOne_eq_evalHomog_shift_treeSumE,
    PlaneTernaryTree.projL_shift_neg_one_treeSumE_eq_sum_Icc, map_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.mem_Icc] at hm
  rw [LinearMap.map_smul, CH2.evalHomog_h,
    show 2 * 3 ^ n - 1 - (2 * m - 1) = 2 * 3 ^ n - 2 * m by omega]

/-- Combinatorial expansion of the denominator leading error polynomial
$\mathrm{err}_0(n, -1) \in \mathbb{Z}[u_1, u_2]$ in the complete homogeneous basis
$h_{2m - 1}(u_1, u_2)$ with coefficients $c_{2m} - c_{-2m}$. -/
theorem nrs2ErrLeadNegOne_eq_sum_hsymm (n : ℕ) :
    nrs2ErrLeadNegOne n =
      ∑ m ∈ Finset.Icc (1 : ℕ) (3 ^ n),
        ((PlaneTernaryTree.rvPosCoeff n (2 * (m : ℤ)) : ℤ) -
            (PlaneTernaryTree.rvPosCoeff n (-2 * (m : ℤ)) : ℤ)) •
          ((X 0 * X 1) ^ ((2 * 3 ^ n - 2 * m) / 2) *
            MvPolynomial.hsymm (Fin 2) ℤ (2 * m - 1)) := by
  rw [nrs2ErrLeadNegOne_eq_nrs2ErrLeadOne, nrs2ErrLeadOne_eq_sum_hsymm]

/-! ### Monomial Coefficient Nonnegativity, Strict Positivity, and Symmetry -/

private lemma X_mul_pow_mul_hsymm_eq_sum_monomial (q i : ℕ) :
    ((X 0 * X 1 : MvPolynomial (Fin 2) ℤ) ^ q * hsymm (Fin 2) ℤ i) =
      ∑ k ∈ Finset.range (i + 1),
        monomial (Finsupp.single 0 (q + (i - k)) + Finsupp.single 1 (q + k)) 1 := by
  rw [hsymm_fin_two_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hmul :
      (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) ^ q * (X 0 ^ (i - k) * X 1 ^ k) =
        X 0 ^ (q + (i - k)) * X 1 ^ (q + k) := by ring
  rw [hmul, X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, mul_one]

private lemma coeff_X_mul_pow_mul_hsymm_nonneg (q i : ℕ) (d : Fin 2 →₀ ℕ) :
    0 ≤ ((X 0 * X 1 : MvPolynomial (Fin 2) ℤ) ^ q * hsymm (Fin 2) ℤ i).coeff d := by
  rw [X_mul_pow_mul_hsymm_eq_sum_monomial, coeff_sum]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  rw [coeff_monomial]
  split_ifs <;> norm_num

private lemma coeff_single_zero_X_mul_pow_mul_hsymm (t i : ℕ) :
    ((X 0 * X 1 : MvPolynomial (Fin 2) ℤ) ^ ((t - i) / 2) * hsymm (Fin 2) ℤ i).coeff
      (Finsupp.single 0 t) =
      if i = t then 1 else 0 := by
  rw [X_mul_pow_mul_hsymm_eq_sum_monomial, coeff_sum]
  by_cases hit : i = t
  · subst hit
    rw [Nat.sub_self, Nat.zero_div, ite_eq_left rfl]
    rw [Finset.sum_eq_single 0
      (fun k _ hk0 ↦ by
        rw [coeff_monomial]
        refine ite_eq_right fun heq ↦ hk0 ?_
        simpa using DFunLike.congr_fun heq 1)
      (fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.zero_lt_succ i)) hnot)]
    simp [coeff_monomial]
  · rw [ite_eq_right hit]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [coeff_monomial]
    refine ite_eq_right fun heq ↦ hit ?_
    have h0 : (t - i) / 2 + (i - k) = t := by simpa using DFunLike.congr_fun heq 0
    have h1 : (t - i) / 2 + k = 0 := by simpa using DFunLike.congr_fun heq 1
    omega

/-- Whenever every $h_i$-coefficient of $x \in \mathrm{CH}_2$ is nonnegative, every monomial
coefficient of its degree-$t$ homogeneous realization `CH2.evalHomog t x` in $\mathbb{Z}[u_1, u_2]$
is nonnegative. -/
theorem coeff_evalHomog_nonneg (t : ℕ) {x : CH2} (hx : ∀ i, 0 ≤ x.coeff i)
    (d : Fin 2 →₀ ℕ) :
    0 ≤ (CH2.evalHomog t x).coeff d := by
  rw [CH2.evalHomog_def, coeff_sum]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rw [smul_eq_C_mul, coeff_C_mul]
  exact mul_nonneg (hx i) (coeff_X_mul_pow_mul_hsymm_nonneg ((t - i) / 2) i d)

/-- The pure $u_1^t$-monomial coefficient of `CH2.evalHomog t x` equals the $h_t$-coefficient of
$x \in \mathrm{CH}_2$. -/
@[simp, grind =]
theorem coeff_single_zero_evalHomog (t : ℕ) (x : CH2) :
    (CH2.evalHomog t x).coeff (Finsupp.single 0 t) = x.coeff t := by
  rw [CH2.evalHomog_def, coeff_sum]
  have hcongr :
      ∑ i ∈ x.support,
          (x.coeff i • ((X 0 * X 1) ^ ((t - i) / 2) * hsymm (Fin 2) ℤ i)).coeff
            (Finsupp.single 0 t) =
        ∑ i ∈ x.support, x.coeff i * (if i = t then 1 else 0) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [smul_eq_C_mul, coeff_C_mul, coeff_single_zero_X_mul_pow_mul_hsymm]
  rw [hcongr]
  by_cases ht : t ∈ x.support
  · rw [Finset.sum_eq_single t
      (fun i _ hit ↦ by rw [ite_eq_right hit, mul_zero])
      (fun hnot ↦ absurd ht hnot)]
    simp
  · rw [Finset.sum_eq_zero fun i hi ↦ by
      have hit : i ≠ t := fun h ↦ ht (h ▸ hi)
      rw [ite_eq_right hit, mul_zero]]
    have hzero : x.coeff t = 0 := by
      by_contra hne
      exact ht (CH2.mem_support_iff.mpr hne)
    exact hzero.symm

private lemma isSymmetric_X_zero_mul_X_one :
    IsSymmetric (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) := by
  intro e
  rw [show (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) = ∏ j : Fin 2, X j from
    (Fin.prod_univ_two X).symm, map_prod]
  simp_rw [rename_X]
  exact Equiv.prod_comp e (fun j : Fin 2 ↦ (X j : MvPolynomial (Fin 2) ℤ))

/-- For every $t \in \mathbb{N}$ and $x \in \mathrm{CH}_2$, the bivariate polynomial realization
`CH2.evalHomog t x` is symmetric in $(u_1, u_2)$. -/
theorem isSymmetric_evalHomog (t : ℕ) (x : CH2) : IsSymmetric (CH2.evalHomog t x) := by
  rw [CH2.evalHomog_def, ← mem_symmetricSubalgebra]
  refine (symmetricSubalgebra (Fin 2) ℤ).sum_mem fun i _ ↦ ?_
  rw [smul_eq_C_mul, mem_symmetricSubalgebra]
  have hpow : IsSymmetric ((X 0 * X 1 : MvPolynomial (Fin 2) ℤ) ^ ((t - i) / 2)) :=
    (symmetricSubalgebra (Fin 2) ℤ).pow_mem isSymmetric_X_zero_mul_X_one ((t - i) / 2)
  exact (IsSymmetric.C (x.coeff i)).mul (hpow.mul (hsymm_isSymmetric (Fin 2) ℤ i))

/-- Every monomial coefficient of `nrs2ErrLeadZero n` in $\mathbb{Z}[u_1, u_2]$ is nonnegative. -/
theorem coeff_nrs2ErrLeadZero_nonneg (n : ℕ) (d : Fin 2 →₀ ℕ) :
    0 ≤ (nrs2ErrLeadZero n).coeff d := by
  rw [nrs2ErrLeadZero_eq_evalHomog_treeSumE]
  exact coeff_evalHomog_nonneg (2 * 3 ^ n) (PlaneTernaryTree.coeff_projL_treeSumE_nonneg n) d

/-- Every monomial coefficient of `nrs2ErrLeadOne n` in $\mathbb{Z}[u_1, u_2]$ is nonnegative. -/
theorem coeff_nrs2ErrLeadOne_nonneg (n : ℕ) (d : Fin 2 →₀ ℕ) :
    0 ≤ (nrs2ErrLeadOne n).coeff d := by
  rw [nrs2ErrLeadOne_eq_evalHomog_shift_treeSumE]
  exact coeff_evalHomog_nonneg (2 * 3 ^ n - 1)
    (PlaneTernaryTree.coeff_projL_shift_neg_one_treeSumE_nonneg n) d

/-- Every monomial coefficient of `nrs2ErrLeadNegOne n` in $\mathbb{Z}[u_1, u_2]$ is
nonnegative. -/
theorem coeff_nrs2ErrLeadNegOne_nonneg (n : ℕ) (d : Fin 2 →₀ ℕ) :
    0 ≤ (nrs2ErrLeadNegOne n).coeff d := by
  rw [nrs2ErrLeadNegOne_eq_nrs2ErrLeadOne]
  exact coeff_nrs2ErrLeadOne_nonneg n d

/-- The pure $u_1^{2 \cdot 3^n}$-monomial coefficient of `nrs2ErrLeadZero n` is strictly
positive. -/
theorem coeff_top_nrs2ErrLeadZero_pos (n : ℕ) :
    0 < (nrs2ErrLeadZero n).coeff (Finsupp.single 0 (2 * 3 ^ n)) := by
  rw [nrs2ErrLeadZero_eq_evalHomog_treeSumE, coeff_single_zero_evalHomog]
  exact PlaneTernaryTree.coeff_projL_treeSumE_top_pos n

/-- The pure $u_1^{2 \cdot 3^n - 1}$-monomial coefficient of `nrs2ErrLeadOne n` is strictly
positive. -/
theorem coeff_top_nrs2ErrLeadOne_pos (n : ℕ) :
    0 < (nrs2ErrLeadOne n).coeff (Finsupp.single 0 (2 * 3 ^ n - 1)) := by
  rw [nrs2ErrLeadOne_eq_evalHomog_shift_treeSumE, coeff_single_zero_evalHomog]
  exact PlaneTernaryTree.coeff_projL_shift_neg_one_treeSumE_top_pos n

/-- The pure $u_1^{2 \cdot 3^n - 1}$-monomial coefficient of `nrs2ErrLeadNegOne n` is strictly
positive. -/
theorem coeff_top_nrs2ErrLeadNegOne_pos (n : ℕ) :
    0 < (nrs2ErrLeadNegOne n).coeff (Finsupp.single 0 (2 * 3 ^ n - 1)) := by
  rw [nrs2ErrLeadNegOne_eq_nrs2ErrLeadOne]
  exact coeff_top_nrs2ErrLeadOne_pos n

/-- Every `nrs2ErrLeadZero n` is symmetric in $(u_1, u_2)$. -/
theorem isSymmetric_nrs2ErrLeadZero (n : ℕ) : IsSymmetric (nrs2ErrLeadZero n) := by
  rw [nrs2ErrLeadZero_eq_evalHomog_treeSumE]
  exact isSymmetric_evalHomog (2 * 3 ^ n) _

/-- Every `nrs2ErrLeadOne n` is symmetric in $(u_1, u_2)$. -/
theorem isSymmetric_nrs2ErrLeadOne (n : ℕ) : IsSymmetric (nrs2ErrLeadOne n) := by
  rw [nrs2ErrLeadOne_eq_evalHomog_shift_treeSumE]
  exact isSymmetric_evalHomog (2 * 3 ^ n - 1) _

/-- Every `nrs2ErrLeadNegOne n` is symmetric in $(u_1, u_2)$. -/
theorem isSymmetric_nrs2ErrLeadNegOne (n : ℕ) : IsSymmetric (nrs2ErrLeadNegOne n) := by
  rw [nrs2ErrLeadNegOne_eq_nrs2ErrLeadOne]
  exact isSymmetric_nrs2ErrLeadOne n

/-! ### Positive-Coefficient Rational Functions in the Zeros of $f(z)$ -/

section ReciprocalEvaluation

variable {K : Type*} [Field K]

private lemma finsupp_fin_two_decomp (d : Fin 2 →₀ ℕ) :
    d = Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1) := by
  ext i
  fin_cases i <;> simp

private lemma monomial_fin_two_eq (d : Fin 2 →₀ ℕ) (c : ℤ) :
    monomial d c = X 0 ^ d 0 * (C c * X 1 ^ d 1) := by
  conv_lhs => rw [finsupp_fin_two_decomp d]
  rw [monomial_single_add, C_mul_X_pow_eq_monomial]

/-- Evaluating a symmetric homogeneous bivariate integer polynomial $P$ of total degree $t$ at
$(z_1^{-1}, z_2^{-1})$ over a field yields $P(z_1, z_2) / (z_1 z_2)^t$ whenever $z_1 \ne 0$ and
$z_2 \ne 0$. -/
theorem aeval_inv_of_isHomogeneous_of_isSymmetric
    {P : MvPolynomial (Fin 2) ℤ} {t : ℕ}
    (hP_hom : P.IsHomogeneous t) (hP_symm : P.IsSymmetric)
    {z₁ z₂ : K} (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) :
    aeval ![z₁⁻¹, z₂⁻¹] P = aeval ![z₁, z₂] P / (z₁ * z₂) ^ t := by
  have hzt : (z₁ * z₂) ^ t ≠ 0 := pow_ne_zero t (mul_ne_zero hz₁ hz₂)
  rw [eq_div_iff hzt]
  have hswap : aeval ![z₁, z₂] P = aeval ![z₂, z₁] P := by
    nth_rw 1 [← hP_symm (Equiv.swap 0 1)]
    rw [aeval_rename]
    congr 1
    ext i
    fin_cases i <;> simp
  rw [hswap]
  clear hP_symm hswap hzt
  induction hP_hom using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add p q _ _ hp hq => rw [map_add, map_add, add_mul, hp, hq]
  | monomial d c hc =>
    have hd_sum : d 0 + d 1 = t := by
      have hw := Finsupp.sum_fintype d (fun i k ↦ k • (1 : Fin 2 → ℕ) i)
        (fun _ ↦ zero_smul ℕ _)
      rw [Finsupp.weight_apply, hw, Fin.sum_univ_two] at hc
      simpa using hc
    rw [monomial_fin_two_eq, map_mul, map_mul, map_pow, map_pow, aeval_X, aeval_X, aeval_C,
      map_mul, map_mul, map_pow, map_pow, aeval_X, aeval_X, aeval_C]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ← hd_sum, pow_add, mul_pow, inv_pow]
    have hz₁_pow : z₁ ^ d 0 ≠ 0 := pow_ne_zero (d 0) hz₁
    have hz₂_pow : z₂ ^ d 1 ≠ 0 := pow_ne_zero (d 1) hz₂
    field_simp [hz₁_pow, hz₂_pow]

/-- Over any field $K$, evaluating `nrs2ErrLeadZero n` at reciprocal zeros $(z_1^{-1}, z_2^{-1})$
equals the positive-coefficient rational function
$\mathrm{err}_0(n, 0)(z_1, z_2) / (z_1 z_2)^{2 \cdot 3^n}$. -/
theorem aeval_inv_nrs2ErrLeadZero (n : ℕ) {z₁ z₂ : K} (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) :
    aeval ![z₁⁻¹, z₂⁻¹] (nrs2ErrLeadZero n) =
      aeval ![z₁, z₂] (nrs2ErrLeadZero n) / (z₁ * z₂) ^ (2 * 3 ^ n) :=
  aeval_inv_of_isHomogeneous_of_isSymmetric
    (isHomogeneous_nrs2ErrLeadZero n) (isSymmetric_nrs2ErrLeadZero n) hz₁ hz₂

/-- Over any field $K$, evaluating `nrs2ErrLeadOne n` at reciprocal zeros $(z_1^{-1}, z_2^{-1})$
equals the positive-coefficient rational function
$\mathrm{err}_0(n, 1)(z_1, z_2) / (z_1 z_2)^{2 \cdot 3^n - 1}$. -/
theorem aeval_inv_nrs2ErrLeadOne (n : ℕ) {z₁ z₂ : K} (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) :
    aeval ![z₁⁻¹, z₂⁻¹] (nrs2ErrLeadOne n) =
      aeval ![z₁, z₂] (nrs2ErrLeadOne n) / (z₁ * z₂) ^ (2 * 3 ^ n - 1) :=
  aeval_inv_of_isHomogeneous_of_isSymmetric
    (isHomogeneous_nrs2ErrLeadOne n) (isSymmetric_nrs2ErrLeadOne n) hz₁ hz₂

/-- Over any field $K$, evaluating `nrs2ErrLeadNegOne n` at reciprocal zeros
$(z_1^{-1}, z_2^{-1})$ equals the positive-coefficient rational function
$\mathrm{err}_0(n, -1)(z_1, z_2) / (z_1 z_2)^{2 \cdot 3^n - 1}$. -/
theorem aeval_inv_nrs2ErrLeadNegOne (n : ℕ) {z₁ z₂ : K} (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) :
    aeval ![z₁⁻¹, z₂⁻¹] (nrs2ErrLeadNegOne n) =
      aeval ![z₁, z₂] (nrs2ErrLeadNegOne n) / (z₁ * z₂) ^ (2 * 3 ^ n - 1) :=
  aeval_inv_of_isHomogeneous_of_isSymmetric
    (isHomogeneous_nrs2ErrLeadNegOne n) (isSymmetric_nrs2ErrLeadNegOne n) hz₁ hz₂

end ReciprocalEvaluation

section RealPositivity

private lemma aeval_real_pos_of_coeff_nonneg_of_coeff_pos
    {P : MvPolynomial (Fin 2) ℤ} {d₀ : Fin 2 →₀ ℕ}
    (hnonneg : ∀ d, 0 ≤ P.coeff d) (hpos : 0 < P.coeff d₀)
    {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) :
    0 < aeval ![x₁, x₂] P := by
  conv_rhs => rw [as_sum P]
  rw [map_sum]
  have hmem : d₀ ∈ P.support := mem_support_iff.mpr (ne_of_gt hpos)
  have hterm_eq : ∀ d : Fin 2 →₀ ℕ,
      aeval ![x₁, x₂] (monomial d (P.coeff d)) =
        (P.coeff d : ℝ) * (x₁ ^ d 0 * x₂ ^ d 1) := fun d ↦ by
    rw [monomial_fin_two_eq, map_mul, map_mul, map_pow, map_pow, aeval_X, aeval_X, aeval_C]
    simp only [eq_intCast, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hd₀_pos : 0 < aeval ![x₁, x₂] (monomial d₀ (P.coeff d₀)) := by
    rw [hterm_eq]
    have hc : (0 : ℝ) < (P.coeff d₀ : ℝ) := Int.cast_pos.mpr hpos
    positivity
  refine lt_of_lt_of_le hd₀_pos
    (Finset.single_le_sum (f := fun d ↦ aeval ![x₁, x₂] (monomial d (P.coeff d)))
      (fun d _ ↦ ?_) hmem)
  rw [hterm_eq]
  have hc : (0 : ℝ) ≤ (P.coeff d : ℝ) := by exact_mod_cast hnonneg d
  positivity

/-- For positive real arguments $z_1, z_2 > 0$, `nrs2ErrLeadZero n` evaluates to a strictly
positive real number. -/
theorem aeval_nrs2ErrLeadZero_pos (n : ℕ) {z₁ z₂ : ℝ} (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) :
    0 < aeval ![z₁, z₂] (nrs2ErrLeadZero n) :=
  aeval_real_pos_of_coeff_nonneg_of_coeff_pos
    (coeff_nrs2ErrLeadZero_nonneg n) (coeff_top_nrs2ErrLeadZero_pos n) hz₁ hz₂

/-- For positive real arguments $z_1, z_2 > 0$, `nrs2ErrLeadOne n` evaluates to a strictly
positive real number. -/
theorem aeval_nrs2ErrLeadOne_pos (n : ℕ) {z₁ z₂ : ℝ} (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) :
    0 < aeval ![z₁, z₂] (nrs2ErrLeadOne n) :=
  aeval_real_pos_of_coeff_nonneg_of_coeff_pos
    (coeff_nrs2ErrLeadOne_nonneg n) (coeff_top_nrs2ErrLeadOne_pos n) hz₁ hz₂

/-- For positive real arguments $z_1, z_2 > 0$, `nrs2ErrLeadNegOne n` evaluates to a strictly
positive real number. -/
theorem aeval_nrs2ErrLeadNegOne_pos (n : ℕ) {z₁ z₂ : ℝ} (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) :
    0 < aeval ![z₁, z₂] (nrs2ErrLeadNegOne n) :=
  aeval_real_pos_of_coeff_nonneg_of_coeff_pos
    (coeff_nrs2ErrLeadNegOne_nonneg n) (coeff_top_nrs2ErrLeadNegOne_pos n) hz₁ hz₂

/-- For positive real zeros $z_1, z_2 > 0$, `nrs2ErrLeadZero n` evaluated at the reciprocal zeros
$(z_1^{-1}, z_2^{-1})$ is strictly positive. -/
theorem aeval_inv_nrs2ErrLeadZero_pos (n : ℕ) {z₁ z₂ : ℝ} (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) :
    0 < aeval ![z₁⁻¹, z₂⁻¹] (nrs2ErrLeadZero n) :=
  aeval_nrs2ErrLeadZero_pos n (inv_pos.mpr hz₁) (inv_pos.mpr hz₂)

/-- For positive real zeros $z_1, z_2 > 0$, `nrs2ErrLeadOne n` evaluated at the reciprocal zeros
$(z_1^{-1}, z_2^{-1})$ is strictly positive. -/
theorem aeval_inv_nrs2ErrLeadOne_pos (n : ℕ) {z₁ z₂ : ℝ} (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) :
    0 < aeval ![z₁⁻¹, z₂⁻¹] (nrs2ErrLeadOne n) :=
  aeval_nrs2ErrLeadOne_pos n (inv_pos.mpr hz₁) (inv_pos.mpr hz₂)

/-- For positive real zeros $z_1, z_2 > 0$, `nrs2ErrLeadNegOne n` evaluated at the reciprocal zeros
$(z_1^{-1}, z_2^{-1})$ is strictly positive. -/
theorem aeval_inv_nrs2ErrLeadNegOne_pos (n : ℕ) {z₁ z₂ : ℝ} (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) :
    0 < aeval ![z₁⁻¹, z₂⁻¹] (nrs2ErrLeadNegOne n) :=
  aeval_nrs2ErrLeadNegOne_pos n (inv_pos.mpr hz₁) (inv_pos.mpr hz₂)

end RealPositivity

/-! ### Non-Degenerate Intended-Domain Cubic Witness in $\mathbb{C}[X]$ -/

section ComplexWitness

private lemma aeval_complex_two_three_five_eq_cast_eval (P : MvPolynomial (Fin 3) ℤ) :
    aeval ![(2 : ℂ), 3, 5] P = ((eval ![(2 : ℤ), 3, 5] P : ℤ) : ℂ) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => fin_cases i <;> simp [hp]

private lemma eval_two_three_five_nrs2ErrOrigNegOne_ne_zero :
    ∀ k ≤ 2, eval ![(2 : ℤ), 3, 5] (nrs2ErrOrigNegOne k) ≠ 0 := by
  let uZ : Fin 3 → ℤ := ![2, 3, 5]
  have he0_0 : eval uZ (nrs2ErrOrigZero 0) = 95 := by
    simp [uZ, nrs2ErrOrigZero_zero]
  have he1_0 : eval uZ (nrs2ErrOrigOne 0) = 250 := by
    simp [uZ, nrs2ErrOrigOne_zero]
  have hem1_0 : eval uZ (nrs2ErrOrigNegOne 0) = 186 := by
    simp [uZ, nrs2ErrOrigNegOne_zero]
  have he0_1 : eval uZ (nrs2ErrOrigZero 1) = 1127032500 := by
    rw [nrs2ErrOrigZero_succ]
    simp only [map_add, map_neg, map_mul, map_pow, eval_X, he0_0, he1_0, hem1_0]
    norm_num [uZ]
  have he1_1 : eval uZ (nrs2ErrOrigOne 1) = 3384375000 := by
    rw [nrs2ErrOrigOne_succ]
    simp only [map_add, map_sub, map_mul, map_pow, eval_X, he0_0, he1_0, hem1_0]
    norm_num [uZ]
  have hem1_1 : eval uZ (nrs2ErrOrigNegOne 1) = 2974374360 := by
    rw [nrs2ErrOrigNegOne_succ]
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, eval_X, he0_0, he1_0, hem1_0]
    norm_num [uZ]
  have hem1_2 : eval uZ (nrs2ErrOrigNegOne 2) ≠ 0 := by
    rw [nrs2ErrOrigNegOne_succ]
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, eval_X, he0_1, he1_1, hem1_1]
    norm_num [uZ]
  intro k hk
  rcases k with _ | _ | _ | k
  · change eval uZ (nrs2ErrOrigNegOne 0) ≠ 0; omega
  · change eval uZ (nrs2ErrOrigNegOne 1) ≠ 0; omega
  · exact hem1_2
  · omega

/-- Joint intended-domain non-vacuity witness for the complex cubic polynomial
`cubicFromRecipZeros (2 : ℂ) 3 5` (`u = ![(2 : ℂ), 3, 5]`): verifies degree `3`, constant term `1`,
nonvanishing coefficients and error denominators for $k \le 2$, nonvanishing NRS(2) Jacobian
determinants for $k \le 1$, and both NRS(2) error-fraction equations on $\mathbb{C}$ for
$k \le 2$. -/
theorem cubicFromRecipZeros_two_three_five_complex_nrs2 :
    let f : Polynomial ℂ := cubicFromRecipZeros (2 : ℂ) 3 5
    let u : Fin 3 → ℂ := ![(2 : ℂ), 3, 5]
    let a₁ : ℂ := -(u 0 + u 1 + u 2)
    let a₂ : ℂ := u 0 * u 1 + u 0 * u 2 + u 1 * u 2
    let a₃ : ℂ := -(u 0 * u 1 * u 2)
    f.natDegree = 3 ∧
      f.coeff 0 = 1 ∧
      u 0 * u 1 ≠ 0 ∧
      a₁ ≠ 0 ∧
      a₂ ≠ 0 ∧
      (∀ k ≤ 2, aeval u (nrs2ErrOrigNegOne k) ≠ 0) ∧
      (∀ k ≤ 1,
        (nrs2Jacobian 1 a₁ a₂ a₃
          (nrs2Iter 1 a₁ a₂ a₃ k 0)
          (nrs2Iter 1 a₁ a₂ a₃ k 1)).det ≠ 0) ∧
      (∀ k ≤ 2,
        (u 0 + u 1) / (u 0 * u 1) - nrs2Iter 1 a₁ a₂ a₃ k 0 =
            aeval u (nrs2ErrOrigZero k) / aeval u (nrs2ErrOrigNegOne k) ∧
          (u 0 + u 1 + u 2) / (u 0 * u 1) - nrs2Iter 1 a₁ a₂ a₃ k 1 =
            aeval u (nrs2ErrOrigOne k) / aeval u (nrs2ErrOrigNegOne k)) := by
  intro f u a₁ a₂ a₃
  have hdeg : f.natDegree = 3 :=
    natDegree_cubicFromRecipZeros (by norm_num) (by norm_num) (by norm_num)
  have hc0 : f.coeff 0 = 1 := coeff_cubicFromRecipZeros_zero (2 : ℂ) 3 5
  have hu01 : u 0 * u 1 ≠ 0 := by norm_num [u]
  have ha1 : a₁ ≠ 0 := by norm_num [a₁, u]
  have ha2 : a₂ ≠ 0 := by norm_num [a₂, u]
  have hne : ∀ k ≤ 2, aeval u (nrs2ErrOrigNegOne k) ≠ 0 := fun k hk ↦ by
    rw [show u = ![(2 : ℂ), 3, 5] from rfl, aeval_complex_two_three_five_eq_cast_eval]
    exact Int.cast_ne_zero.mpr (eval_two_three_five_nrs2ErrOrigNegOne_ne_zero k hk)
  refine ⟨hdeg, hc0, hu01, ha1, ha2, hne, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · exact nrs2Jacobian_det_ne_zero k hu01 ha1 ha2
      (fun j hj ↦ hne j (hj.trans (by omega))) (hne (k + 1) (by omega))
  · exact ⟨nrs2Iter_err_zero k hu01 ha1 ha2 (fun j hj ↦ hne j (hj.trans hk)),
      nrs2Iter_err_one k hu01 ha1 ha2 (fun j hj ↦ hne j (hj.trans hk))⟩

end ComplexWitness

end LeadingErrorPositivity

end Papers.arxiv_2602_12494

end
