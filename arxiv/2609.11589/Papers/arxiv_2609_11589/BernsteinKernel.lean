module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanxin Liu, Jianxi Mao, "Preservation of
   log-concavity under Hadamard products", arXiv:2609.11589, https://arxiv.org/abs/2609.11589.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.RingTheory.Polynomial.Bernstein
public import Papers.arxiv_2609_11589.Defs

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Bernstein Matrices, Integral Transforms, and Binomial Kernel Positivity

This module formalizes the Bernstein degree-elevation and degree-reduction matrices, their iterated
binomial weights, their preservation of LC-NIZ sequences, the continuous Bernstein--Beta integral
transform, and the preservation of LC-NIZ under the binomial kernel $H^{d_1, d_2}$.

## Main declarations

* `Papers.«arxiv-2609.11589».matA`, `Papers.«arxiv-2609.11589».matE`,
  `Papers.«arxiv-2609.11589».matD`: Bernstein elevation and reduction matrices.
* `Papers.«arxiv-2609.11589».bernsteinPolynomial_recurrence`,
  `Papers.«arxiv-2609.11589».sum_bernstein_eq_sum_matE`: Bernstein basis recurrence and elevation.
* `Papers.«arxiv-2609.11589».matEMul`, `Papers.«arxiv-2609.11589».matDMul`: iterated elevation and
  reduction matrices with closed-form binomial entries.
* `Papers.«arxiv-2609.11589».IsLCNIZFin.matE_mulVec`,
  `Papers.«arxiv-2609.11589».IsLCNIZFin.matD_mulVec`: preservation of LC-NIZ by $E_d$ and $D_d$.
* `Papers.«arxiv-2609.11589».bernsteinEval`,
  `Papers.«arxiv-2609.11589».bernsteinBetaTransform`,
  `Papers.«arxiv-2609.11589».isLCNIZFin_bernsteinBetaTransform`: integral transform and LC-NIZ
  preservation.
* `Papers.«arxiv-2609.11589».HMatrix_mulVec_isLCNIZFin`,
  `Papers.«arxiv-2609.11589».HMatrix_transpose_mulVec_isLCNIZFin`: binomial kernel LC-NIZ
  preservation.

## Source correspondence

* `PLC_Hadamard.tex`:
  - Eq. (3.1), Eq. (3.2), Eq. (3.3) -> `matA`, `matE`, `matD`,
    `matD_succ_eq_transpose`, `matE_mulVec`, `matD_succ_mulVec`
  - Eq. (3.4), Lemma 3.1 -> `bernsteinPolynomial_recurrence`,
    `sum_bernstein_eq_sum_matE`
  - Lemma 3.2 -> `matEMul`, `matDMul`, `matDMul_eq_transpose`, `matEMul_apply`,
    `matDMul_apply`, `matDMul_mulVec_ones`
  - Lemma 3.4 -> `IsLCNIZFin.matE_mulVec`, `IsLCNIZFin.matD_mulVec`
  - Proposition 3.5 -> `bernsteinEval`, `bernsteinBetaTransform`,
    `isLCNIZFin_bernsteinBetaTransform`, `bernsteinBetaTransform_pos_of_ne_zero`
  - Corollary 3.6 -> `integral_pow_mul_one_sub_pow`, `HMatrix_mulVec_isLCNIZFin`,
    `HMatrix_transpose_mulVec_isLCNIZFin`, `HMatrix_mulVec_pos_of_ne_zero`,
    `HMatrix_transpose_mulVec_pos_of_ne_zero`
-/

public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2609_11589

/-! ### 1. Bernstein elevation and reduction matrices -/

/-- The $(d + 2) \times (d + 1)$ unnormalized Bernstein elevation matrix $A_d$ with entries
$A_d(i, j) = d + 1 - j$ for $i = j$, $j + 1$ for $i = j + 1$, and $0$ otherwise. -/
@[expose, nolint defsWithUnderscore]
def matA (d : ℕ) : Matrix (Fin (d + 2)) (Fin (d + 1)) ℝ :=
  Matrix.of fun i j ↦
    if i.1 = j.1 then ((d + 1 - j.1 : ℕ) : ℝ)
    else if i.1 = j.1 + 1 then ((j.1 + 1 : ℕ) : ℝ) else 0

theorem matA_def (d : ℕ) :
    matA d = Matrix.of fun i j ↦
      if i.1 = j.1 then ((d + 1 - j.1 : ℕ) : ℝ)
      else if i.1 = j.1 + 1 then ((j.1 + 1 : ℕ) : ℝ) else 0 := rfl

@[simp, grind =]
theorem matA_apply (d : ℕ) (i : Fin (d + 2)) (j : Fin (d + 1)) :
    matA d i j = if i.1 = j.1 then ((d + 1 - j.1 : ℕ) : ℝ)
      else if i.1 = j.1 + 1 then ((j.1 + 1 : ℕ) : ℝ) else 0 := rfl

/-- The $(d + 2) \times (d + 1)$ Bernstein degree-elevation matrix $E_d = (d + 1)^{-1} A_d$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def matE (d : ℕ) : Matrix (Fin (d + 2)) (Fin (d + 1)) ℝ :=
  ((d + 1 : ℝ)⁻¹) • matA d

theorem matE_def (d : ℕ) : matE d = ((d + 1 : ℝ)⁻¹) • matA d := rfl

@[simp, grind =]
theorem matE_apply (d : ℕ) (i : Fin (d + 2)) (j : Fin (d + 1)) :
    matE d i j = ((d + 1 : ℝ)⁻¹) * matA d i j := rfl

/-- The $d \times (d + 1)$ Bernstein degree-reduction matrix $D_d$ with entries
$(d - i)/(d + 1)$ for $j = i$, $(i + 1)/(d + 1)$ for $j = i + 1$, and $0$ otherwise. -/
@[expose, nolint defsWithUnderscore]
noncomputable def matD (d : ℕ) : Matrix (Fin d) (Fin (d + 1)) ℝ :=
  Matrix.of fun i j ↦
    if j.1 = i.1 then ((d - i.1 : ℕ) : ℝ) / ((d : ℝ) + 1)
    else if j.1 = i.1 + 1 then ((i.1 + 1 : ℕ) : ℝ) / ((d : ℝ) + 1) else 0

theorem matD_def (d : ℕ) :
    matD d = Matrix.of fun i j ↦
      if j.1 = i.1 then ((d - i.1 : ℕ) : ℝ) / ((d : ℝ) + 1)
      else if j.1 = i.1 + 1 then ((i.1 + 1 : ℕ) : ℝ) / ((d : ℝ) + 1) else 0 := rfl

@[simp, grind =]
theorem matD_apply (d : ℕ) (i : Fin d) (j : Fin (d + 1)) :
    matD d i j = if j.1 = i.1 then ((d - i.1 : ℕ) : ℝ) / ((d : ℝ) + 1)
      else if j.1 = i.1 + 1 then ((i.1 + 1 : ℕ) : ℝ) / ((d : ℝ) + 1) else 0 := rfl

/-- Transpose relation $D_{d + 1} = \frac{d + 1}{d + 2} E_d^{\mathsf{T}}$. -/
theorem matD_succ_eq_transpose (d : ℕ) :
    matD (d + 1) = (((d + 1 : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ)) • (matE d)ᵀ := by
  ext i j
  simp only [matD_apply, Matrix.smul_apply, Matrix.transpose_apply, matE_apply, matA_apply,
    smul_eq_mul]
  have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
  have hd2 : (d : ℝ) + 2 ≠ 0 := by positivity
  split_ifs <;> [(push_cast; field_simp [hd1, hd2]; ring);
    (push_cast; field_simp [hd1, hd2]; ring); simp]

/-- Action of $E_d$ on $w : \mathrm{Fin}\, (d + 1) \to \mathbb{R}$ expressed via `zeroExtendFin`. -/
theorem matE_mulVec (d : ℕ) (w : Fin (d + 1) → ℝ) (i : Fin (d + 2)) :
    (matE d).mulVec w i =
      ((i.1 : ℝ) * zeroExtendFin w ((i.1 : ℤ) - 1) +
        ((d + 1 - i.1 : ℕ) : ℝ) * zeroExtendFin w (i.1 : ℤ)) / ((d + 1 : ℕ) : ℝ) := by
  rw [Matrix.mulVec, dotProduct]
  have hsum : ∑ j : Fin (d + 1), matE d i j * w j = ((d + 1 : ℝ)⁻¹) *
      ((∑ j : Fin (d + 1), if i.1 = j.1 then ((d + 1 - j.1 : ℕ) : ℝ) * w j else 0) +
       (∑ j : Fin (d + 1), if i.1 = j.1 + 1 then ((j.1 + 1 : ℕ) : ℝ) * w j else 0)) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [matE_apply, matA_apply]; split_ifs <;> [omega; ring; ring; simp]
  rw [hsum]
  have hs1 : (∑ j : Fin (d + 1), if i.1 = j.1 then ((d + 1 - j.1 : ℕ) : ℝ) * w j else 0) =
      ((d + 1 - i.1 : ℕ) : ℝ) * zeroExtendFin w (i.1 : ℤ) := by
    by_cases hi : i.1 < d + 1
    · rw [Finset.sum_eq_single ⟨i.1, hi⟩]
      · simp [zeroExtendFin_natCast w hi]
      · intro j _ hj; exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h.symm) hj
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero]
      · simp [show i.1 = d + 1 by omega]
      · intro j _; exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
  have hs2 : (∑ j : Fin (d + 1), if i.1 = j.1 + 1 then ((j.1 + 1 : ℕ) : ℝ) * w j else 0) =
      (i.1 : ℝ) * zeroExtendFin w ((i.1 : ℤ) - 1) := by
    rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
    · rw [Finset.sum_eq_zero]
      · simp [hi0]
      · intro j _; exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
    · have him1 : i.1 - 1 < d + 1 := by omega
      rw [Finset.sum_eq_single ⟨i.1 - 1, him1⟩]
      · have heq : i.1 = (i.1 - 1) + 1 := by omega
        rw [ite_eq_left_iff.mpr fun h ↦ absurd heq h,
          show ((i.1 : ℤ) - 1) = ((i.1 - 1 : ℕ) : ℤ) by omega, zeroExtendFin_natCast w him1]
        congr 2; exact_mod_cast heq.symm
      · intro j _ hj; exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext (by simp; omega)) hj
      · intro h; exact absurd (Finset.mem_univ _) h
  rw [hs1, hs2]; push_cast; ring

/-- Action of $D_d$ on $w : \mathrm{Fin}\, (d + 1) \to \mathbb{R}$. -/
theorem matD_mulVec (d : ℕ) (w : Fin (d + 1) → ℝ) (i : Fin d) :
    (matD d).mulVec w i =
      (((d - i.1 : ℕ) : ℝ) * w ⟨i.1, by omega⟩ +
        ((i.1 + 1 : ℕ) : ℝ) * w ⟨i.1 + 1, by omega⟩) / ((d + 1 : ℕ) : ℝ) := by
  rw [Matrix.mulVec, dotProduct]
  have hsplit : ∑ j : Fin (d + 1), matD d i j * w j =
      (∑ j : Fin (d + 1), if j.1 = i.1 then (((d - i.1 : ℕ) : ℝ) / ((d : ℝ) + 1)) * w j else 0) +
      (∑ j : Fin (d + 1),
        if j.1 = i.1 + 1 then (((i.1 + 1 : ℕ) : ℝ) / ((d : ℝ) + 1)) * w j else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [matD_apply]; split_ifs <;> [omega; simp; simp; simp]
  rw [hsplit, Finset.sum_eq_single ⟨i.1, by omega⟩, Finset.sum_eq_single ⟨i.1 + 1, by omega⟩]
  · simp only [↓reduceIte, Nat.cast_add, Nat.cast_one]; ring
  · intro j _ hj; exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) hj
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro j _ hj; exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) hj
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Action of $D_{d + 1}$ on $w : \mathrm{Fin}\, (d + 2) \to \mathbb{R}$. -/
theorem matD_succ_mulVec (d : ℕ) (w : Fin (d + 2) → ℝ) (i : Fin (d + 1)) :
    (matD (d + 1)).mulVec w i =
      (((d + 1 - i.1 : ℕ) : ℝ) * w ⟨i.1, by omega⟩ +
        ((i.1 + 1 : ℕ) : ℝ) * w ⟨i.1 + 1, by omega⟩) / ((d + 2 : ℕ) : ℝ) :=
  matD_mulVec (d + 1) w i

/-! ### 2. Bernstein basis degree elevation -/

/-- Degree-elevation recurrence for Bernstein basis polynomials:
$B_{d, i}(X) = \frac{d + 1 - i}{d + 1} B_{d + 1, i}(X) + \frac{i + 1}{d + 1} B_{d + 1, i + 1}(X)$
for $i \le d$. -/
theorem bernsteinPolynomial_recurrence (d i : ℕ) (hi : i ≤ d) :
    bernsteinPolynomial ℝ d i =
      (((d + 1 - i : ℕ) : ℝ) / ((d + 1 : ℕ) : ℝ)) • bernsteinPolynomial ℝ (d + 1) i +
        (((i + 1 : ℕ) : ℝ) / ((d + 1 : ℕ) : ℝ)) • bernsteinPolynomial ℝ (d + 1) (i + 1) := by
  have hd1 : ((d + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hc1 : (((d + 1 - i : ℕ) : ℝ) / ((d + 1 : ℕ) : ℝ)) * (((d + 1).choose i : ℕ) : ℝ) =
      ((d.choose i : ℕ) : ℝ) := by
    rw [div_mul_eq_mul_div, div_eq_iff hd1]
    exact_mod_cast (by linarith [Nat.choose_mul_succ_eq d i] :
      (d + 1 - i) * (d + 1).choose i = d.choose i * (d + 1))
  have hc2 : (((i + 1 : ℕ) : ℝ) / ((d + 1 : ℕ) : ℝ)) * (((d + 1).choose (i + 1) : ℕ) : ℝ) =
      ((d.choose i : ℕ) : ℝ) := by
    rw [div_mul_eq_mul_div, div_eq_iff hd1]
    exact_mod_cast (by linarith [Nat.add_one_mul_choose_eq d i] :
      (i + 1) * (d + 1).choose (i + 1) = d.choose i * (d + 1))
  rw [Algebra.smul_def, Algebra.smul_def, Polynomial.algebraMap_eq]
  simp only [bernsteinPolynomial, Nat.succ_sub_succ_eq_sub]
  have hp1 : Polynomial.C (((d + 1 - i : ℕ) : ℝ) / ((d + 1 : ℕ) : ℝ)) *
      (((d + 1).choose i : ℕ) : ℝ[X]) = ((d.choose i : ℕ) : ℝ[X]) := by
    rw [← Polynomial.C_eq_natCast, ← Polynomial.C_eq_natCast, ← map_mul, hc1]
  have hp2 : Polynomial.C (((i + 1 : ℕ) : ℝ) / ((d + 1 : ℕ) : ℝ)) *
      (((d + 1).choose (i + 1) : ℕ) : ℝ[X]) = ((d.choose i : ℕ) : ℝ[X]) := by
    rw [← Polynomial.C_eq_natCast, ← Polynomial.C_eq_natCast, ← map_mul, hc2]
  calc ((d.choose i : ℕ) : ℝ[X]) * Polynomial.X ^ i * (1 - Polynomial.X) ^ (d - i)
      = ((d.choose i : ℕ) : ℝ[X]) * Polynomial.X ^ i * (1 - Polynomial.X) ^ ((d - i) + 1) +
          ((d.choose i : ℕ) : ℝ[X]) * Polynomial.X ^ (i + 1) * (1 - Polynomial.X) ^ (d - i) := by
        ring
    _ = _ := by
        rw [← mul_assoc (Polynomial.C _), ← mul_assoc (Polynomial.C _),
          ← mul_assoc (Polynomial.C _), ← mul_assoc (Polynomial.C _), hp1, hp2,
          show d + 1 - i = (d - i) + 1 by omega]

/-- Degree-elevation representation of a Bernstein polynomial combination via $E_d$:
$\sum_{i=0}^d w_i B_{d, i}(X) = \sum_{i=0}^{d+1} (E_d w)_i B_{d+1, i}(X)$. -/
theorem sum_bernstein_eq_sum_matE (d : ℕ) (w : Fin (d + 1) → ℝ) :
    ∑ i : Fin (d + 1), Polynomial.C (w i) * bernsteinPolynomial ℝ d i.1 =
      ∑ i : Fin (d + 2),
        Polynomial.C ((matE d).mulVec w i) * bernsteinPolynomial ℝ (d + 1) i.1 := by
  have hstep : ∀ j : Fin (d + 1),
      Polynomial.C (w j) * bernsteinPolynomial ℝ d j.1 =
        ∑ i : Fin (d + 2),
          Polynomial.C (matE d i j * w j) * bernsteinPolynomial ℝ (d + 1) i.1 := by
    intro j
    rw [bernsteinPolynomial_recurrence d j.1 (Nat.lt_succ_iff.mp j.2),
      Algebra.smul_def, Algebra.smul_def, Polynomial.algebraMap_eq, mul_add]
    have hsplit : ∑ i : Fin (d + 2),
          Polynomial.C (matE d i j * w j) * bernsteinPolynomial ℝ (d + 1) i.1 =
        (∑ i : Fin (d + 2), if i.1 = j.1 then
            Polynomial.C ((((d + 1 - j.1 : ℕ) : ℝ) / ((d + 1 : ℕ) : ℝ)) * w j) *
              bernsteinPolynomial ℝ (d + 1) i.1 else 0) +
        (∑ i : Fin (d + 2), if i.1 = j.1 + 1 then
            Polynomial.C ((((j.1 + 1 : ℕ) : ℝ) / ((d + 1 : ℕ) : ℝ)) * w j) *
              bernsteinPolynomial ℝ (d + 1) i.1 else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [matE_apply, matA_apply]
      split_ifs <;> [omega; (rw [add_zero]; congr 2; push_cast; ring);
        (rw [zero_add]; congr 2; push_cast; ring); simp]
    rw [hsplit, Finset.sum_eq_single ⟨j.1, by omega⟩, Finset.sum_eq_single ⟨j.1 + 1, by omega⟩]
    · simp only [↓reduceIte, map_mul]; ring
    · intro i _ hi; exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) hi
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro i _ hi; exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) hi
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hstep]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_mul, ← map_sum]; rfl

/-! ### 3. Iterated elevation and reduction matrices -/

/-- Iterated Bernstein elevation matrix $E^{(d + k)} = E_{d + k - 1} \cdots E_{d + 1} E_d$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def matEMul (d : ℕ) : ∀ k : ℕ, Matrix (Fin (d + k + 1)) (Fin (d + 1)) ℝ
  | 0 => 1
  | k + 1 => matE (d + k) * matEMul d k

@[simp] theorem matEMul_zero (d : ℕ) : matEMul d 0 = 1 := rfl
@[simp] theorem matEMul_succ (d k : ℕ) : matEMul d (k + 1) = matE (d + k) * matEMul d k := rfl

/-- Iterated Bernstein reduction matrix $D^{(m)} = D_{m + 1} D_{m + 2} \cdots D_{m + k}$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def matDMul (m : ℕ) : ∀ k : ℕ, Matrix (Fin (m + 1)) (Fin (m + k + 1)) ℝ
  | 0 => 1
  | k + 1 => matDMul m k * matD (m + k + 1)

@[simp] theorem matDMul_zero (m : ℕ) : matDMul m 0 = 1 := rfl
@[simp] theorem matDMul_succ (m k : ℕ) : matDMul m (k + 1) = matDMul m k * matD (m + k + 1) := rfl

/-- Transpose identity $D^{(m)} = \frac{m + 1}{m + k + 1} (E^{(m)})^{\mathsf{T}}$. -/
theorem matDMul_eq_transpose (m k : ℕ) :
    matDMul m k = (((m + 1 : ℕ) : ℝ) / ((m + k + 1 : ℕ) : ℝ)) • (matEMul m k)ᵀ := by
  induction k with
  | zero =>
    simp only [matDMul_zero, matEMul_zero, Nat.add_zero, Matrix.transpose_one]
    rw [div_self (by positivity : ((m + 1 : ℕ) : ℝ) ≠ 0), one_smul]
  | succ k ih =>
    rw [matDMul_succ, ih, matD_succ_eq_transpose (m + k), matEMul_succ, Matrix.transpose_mul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    have hmk1 : ((m + k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hmk2 : ((m + k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast; field_simp [hmk1, hmk2]; ring

/-- Explicit binomial entries of the iterated elevation matrix `matEMul`:
`matEMul d k i j = \binom{d}{j} \binom{k}{i - j} / \binom{d + k}{i}` for `j ≤ i`, else `0`. -/
theorem matEMul_apply (d k : ℕ) (i : Fin (d + k + 1)) (j : Fin (d + 1)) :
    matEMul d k i j =
      if j.1 ≤ i.1 then
        (((d.choose j.1 * k.choose (i.1 - j.1) : ℕ) : ℝ) / (((d + k).choose i.1 : ℕ) : ℝ))
      else 0 := by
  induction k with
  | zero =>
    simp only [matEMul_zero, Nat.add_zero, Matrix.one_apply, Fin.ext_iff]
    by_cases hji : j.1 ≤ i.1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hji h]
      rcases eq_or_lt_of_le hji with heq | hlt
      · simp only [heq, Nat.sub_self, Nat.choose_zero_right, mul_one, ↓reduceIte]
        exact (div_self (by exact_mod_cast (Nat.choose_pos (Nat.lt_succ_iff.mp i.2)).ne')).symm
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (ne_of_gt hlt),
          Nat.choose_eq_zero_of_lt (by omega : 0 < i.1 - j.1), mul_zero, Nat.cast_zero, zero_div]
    · simp [hji, show i.1 ≠ j.1 by omega]
  | succ k ih =>
    rw [matEMul_succ, Matrix.mul_apply]
    have hsum : ∑ r : Fin (d + k + 1), matE (d + k) i r * matEMul d k r j =
        (((d + k + 1 : ℕ) : ℝ)⁻¹) *
          ((∑ r : Fin (d + k + 1),
              if i.1 = r.1 then ((d + k + 1 - r.1 : ℕ) : ℝ) * matEMul d k r j else 0) +
           (∑ r : Fin (d + k + 1),
              if i.1 = r.1 + 1 then ((r.1 + 1 : ℕ) : ℝ) * matEMul d k r j else 0)) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [matE_apply, matA_apply]; split_ifs <;> [omega; (push_cast; ring); (push_cast; ring); simp]
    rw [hsum]
    have hs1 : (∑ r : Fin (d + k + 1),
        if i.1 = r.1 then ((d + k + 1 - r.1 : ℕ) : ℝ) * matEMul d k r j else 0) =
        if j.1 ≤ i.1 then ((d + k + 1 - i.1 : ℕ) : ℝ) *
          (((d.choose j.1 * k.choose (i.1 - j.1) : ℕ) : ℝ) / (((d + k).choose i.1 : ℕ) : ℝ))
        else 0 := by
      by_cases hi : i.1 < d + k + 1
      · rw [Finset.sum_eq_single ⟨i.1, hi⟩]
        · simp only [↓reduceIte, ih]; split_ifs <;> simp
        · intro r _ hr; exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h.symm) hr
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Finset.sum_eq_zero]
        · simp [show i.1 = d + k + 1 by omega]
        · intro r _; exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
    have hs2 : (∑ r : Fin (d + k + 1),
        if i.1 = r.1 + 1 then ((r.1 + 1 : ℕ) : ℝ) * matEMul d k r j else 0) =
        if j.1 + 1 ≤ i.1 then (i.1 : ℝ) *
          (((d.choose j.1 * k.choose (i.1 - 1 - j.1) : ℕ) : ℝ) /
            (((d + k).choose (i.1 - 1) : ℕ) : ℝ))
        else 0 := by
      rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
      · rw [Finset.sum_eq_zero]
        · simp [hi0]
        · intro r _; exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
      · have him1 : i.1 - 1 < d + k + 1 := by omega
        rw [Finset.sum_eq_single ⟨i.1 - 1, him1⟩]
        · have heq : i.1 = (i.1 - 1) + 1 := by omega
          rw [ite_eq_left_iff.mpr fun h ↦ absurd heq h, ih]
          by_cases hj1 : j.1 + 1 ≤ i.1
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega : j.1 ≤ i.1 - 1) h,
              ite_eq_left_iff.mpr fun h ↦ absurd hj1 h]
            congr 1; exact_mod_cast heq.symm
          · simp [hj1, show ¬ j.1 ≤ i.1 - 1 by omega]
        · intro r _ hr; exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext (by simp; omega)) hr
        · intro h; exact absurd (Finset.mem_univ _) h
    rw [hs1, hs2]
    set iv : ℕ := i.1
    by_cases hji : j.1 ≤ iv
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hji h, ite_eq_left_iff.mpr fun h ↦ absurd hji h]
      have hdk1_ne : ((d + k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hch_ne : (((d + (k + 1)).choose iv : ℕ) : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.choose_pos (by omega : iv ≤ d + (k + 1))).ne'
      rcases eq_or_lt_of_le hji with heq | hlt
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega : ¬ j.1 + 1 ≤ iv), add_zero]
        have hch0_ne : (((d + k).choose iv : ℕ) : ℝ) ≠ 0 := by
          exact_mod_cast (Nat.choose_pos (by have := j.2; omega : iv ≤ d + k)).ne'
        have qt1 : ((d + k + 1 - iv : ℕ) : ℝ) / (((d + k).choose iv : ℕ) : ℝ) =
            ((d + k + 1 : ℕ) : ℝ) / (((d + (k + 1)).choose iv : ℕ) : ℝ) := by
          rw [div_eq_div_iff hch0_ne hch_ne]
          have h := Nat.choose_mul_succ_eq (d + k) iv
          rw [show d + (k + 1) = d + k + 1 by omega]
          exact_mod_cast (by linarith :
            (d + k + 1 - iv) * (d + k + 1).choose iv = (d + k + 1) * (d + k).choose iv)
        rw [heq, Nat.sub_self, Nat.choose_zero_right, Nat.choose_zero_right, mul_one,
          mul_div_left_comm ((d + k + 1 - iv : ℕ) : ℝ), qt1]
        field_simp [hdk1_ne, hch_ne]
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega : j.1 + 1 ≤ iv) h]
        have hchm1_ne : (((d + k).choose (iv - 1) : ℕ) : ℝ) ≠ 0 := by
          exact_mod_cast (Nat.choose_pos (by omega : iv - 1 ≤ d + k)).ne'
        have qt2 : (iv : ℝ) / (((d + k).choose (iv - 1) : ℕ) : ℝ) =
            ((d + k + 1 : ℕ) : ℝ) / (((d + (k + 1)).choose iv : ℕ) : ℝ) := by
          rw [div_eq_div_iff hchm1_ne hch_ne]
          have h := Nat.add_one_mul_choose_eq (d + k) (iv - 1)
          rw [show (iv - 1) + 1 = iv by omega, show d + k + 1 = d + (k + 1) by omega] at h
          exact_mod_cast (by linarith :
            iv * (d + (k + 1)).choose iv = (d + k + 1) * (d + k).choose (iv - 1))
        have hpascal : (k + 1).choose (iv - j.1) =
            k.choose (iv - j.1) + k.choose (iv - 1 - j.1) := by
          rw [show iv - j.1 = (iv - 1 - j.1) + 1 by omega, Nat.choose_succ_succ, add_comm]
        by_cases hi_le : iv ≤ d + k
        · have hch0_ne : (((d + k).choose iv : ℕ) : ℝ) ≠ 0 := by
            exact_mod_cast (Nat.choose_pos hi_le).ne'
          have qt1 : ((d + k + 1 - iv : ℕ) : ℝ) / (((d + k).choose iv : ℕ) : ℝ) =
              ((d + k + 1 : ℕ) : ℝ) / (((d + (k + 1)).choose iv : ℕ) : ℝ) := by
            rw [div_eq_div_iff hch0_ne hch_ne]
            have h := Nat.choose_mul_succ_eq (d + k) iv
            rw [show d + (k + 1) = d + k + 1 by omega]
            exact_mod_cast (by linarith :
              (d + k + 1 - iv) * (d + k + 1).choose iv = (d + k + 1) * (d + k).choose iv)
          rw [mul_div_left_comm ((d + k + 1 - iv : ℕ) : ℝ), qt1,
            mul_div_left_comm (iv : ℝ), qt2, hpascal]
          push_cast; field_simp [hdk1_ne, hch_ne]
        · have hk_lt : k < iv - j.1 := by have := j.2; omega
          rw [Nat.choose_eq_zero_of_lt hk_lt, mul_zero, Nat.cast_zero, zero_div, mul_zero,
            zero_add, hpascal, Nat.choose_eq_zero_of_lt hk_lt, zero_add,
            mul_div_left_comm (iv : ℝ), qt2]
          field_simp [hdk1_ne, hch_ne]
    · simp [hji, show ¬ j.1 + 1 ≤ iv by omega]

/-- Explicit binomial entries of the iterated reduction matrix `matDMul`:
`matDMul m k i j = \binom{j}{i} \binom{m + k - j}{m - i} / \binom{m + k + 1}{m + 1}`
for `i ≤ j`, else `0`. -/
theorem matDMul_apply (m k : ℕ) (i : Fin (m + 1)) (j : Fin (m + k + 1)) :
    matDMul m k i j =
      if i.1 ≤ j.1 then
        (((j.1.choose i.1 * (m + k - j.1).choose (m - i.1) : ℕ) : ℝ) /
          (((m + k + 1).choose (m + 1) : ℕ) : ℝ))
      else 0 := by
  rw [matDMul_eq_transpose, Matrix.smul_apply, Matrix.transpose_apply, matEMul_apply, smul_eq_mul]
  split_ifs with hij
  · by_cases hsub : j.1 - i.1 ≤ k
    · have hij_nat : (m + 1) * (m.choose i.1 * k.choose (j.1 - i.1)) * (m + k + 1).choose (m + 1) =
          (j.1.choose i.1 * (m + k - j.1).choose (m - i.1)) *
            ((m + k + 1) * (m + k).choose j.1) := by
        have h1 : (m + 1) * (m + k + 1).choose (m + 1) = (m + k + 1) * (m + k).choose m := by
          linarith [Nat.add_one_mul_choose_eq (m + k) m]
        have h2 : (m + k).choose m * m.choose i.1 =
            (m + k).choose i.1 * (m + k - i.1).choose (m - i.1) :=
          Nat.choose_mul (Nat.lt_succ_iff.mp i.2)
        have h3 : (m + k - i.1).choose (m - i.1) * k.choose (j.1 - i.1) =
            (m + k - i.1).choose (j.1 - i.1) * (m + k - j.1).choose (m - i.1) := by
          rw [Nat.choose_symm_of_eq_add (by omega : m + k - i.1 = (m - i.1) + k),
            Nat.choose_mul hsub, show m + k - i.1 - (j.1 - i.1) = m + k - j.1 by omega,
            show k - (j.1 - i.1) = (m + k - j.1) - (m - i.1) by omega,
            Nat.choose_symm (by have := j.2; omega : m - i.1 ≤ m + k - j.1)]
        have h4 : (m + k).choose i.1 * (m + k - i.1).choose (j.1 - i.1) =
            (m + k).choose j.1 * j.1.choose i.1 := (Nat.choose_mul hij).symm
        calc (m + 1) * (m.choose i.1 * k.choose (j.1 - i.1)) * (m + k + 1).choose (m + 1)
            = ((m + 1) * (m + k + 1).choose (m + 1)) * m.choose i.1 * k.choose (j.1 - i.1) := by
              ring
          _ = (m + k + 1) * ((m + k).choose m * m.choose i.1) * k.choose (j.1 - i.1) := by
              rw [h1]; ring
          _ = (m + k + 1) * (m + k).choose i.1 *
                ((m + k - i.1).choose (m - i.1) * k.choose (j.1 - i.1)) := by rw [h2]; ring
          _ = (m + k + 1) * ((m + k).choose i.1 * (m + k - i.1).choose (j.1 - i.1)) *
                (m + k - j.1).choose (m - i.1) := by rw [h3]; ring
          _ = (j.1.choose i.1 * (m + k - j.1).choose (m - i.1)) *
                ((m + k + 1) * (m + k).choose j.1) := by rw [h4]; ring
      have hd1 : ((m + k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hd2 : (((m + k).choose j.1 : ℕ) : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.choose_pos (Nat.lt_succ_iff.mp j.2)).ne'
      have hd3 : (((m + k + 1).choose (m + 1) : ℕ) : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.choose_pos (by omega : m + 1 ≤ m + k + 1)).ne'
      rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero hd1 hd2) hd3]
      exact_mod_cast hij_nat
    · simp [Nat.choose_eq_zero_of_lt (by omega : k < j.1 - i.1),
        Nat.choose_eq_zero_of_lt (by have := j.2; omega : m + k - j.1 < m - i.1)]
  · simp

/-- `matD` maps the all-ones vector to the all-ones vector. -/
theorem matD_mulVec_ones (d : ℕ) :
    (matD d).mulVec (fun _ ↦ 1) = fun _ ↦ 1 := by
  ext i
  rw [matD_mulVec]
  have hd : ((d + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  calc (((d - i.1 : ℕ) : ℝ) * 1 + ((i.1 + 1 : ℕ) : ℝ) * 1) / ((d + 1 : ℕ) : ℝ)
      = (((d - i.1) + (i.1 + 1) : ℕ) : ℝ) / ((d + 1 : ℕ) : ℝ) := by push_cast; ring
    _ = 1 := by rw [show (d - i.1) + (i.1 + 1) = d + 1 by omega, div_self hd]

/-- `matDMul` maps the all-ones vector to the all-ones vector (its row sums equal $1$). -/
theorem matDMul_mulVec_ones (m k : ℕ) :
    (matDMul m k).mulVec (fun _ ↦ 1) = fun _ ↦ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [matDMul_succ, ← Matrix.mulVec_mulVec]
    change (matDMul m k).mulVec ((matD (m + k + 1)).mulVec (fun _ ↦ 1)) = fun _ ↦ 1
    rw [matD_mulVec_ones, ih]

/-! ### 4. Preservation of LC-NIZ by elevation and reduction matrices -/

/-- The Bernstein degree-elevation matrix $E_d$ preserves `IsLCNIZFin`. -/
theorem IsLCNIZFin.matE_mulVec {d : ℕ} {w : Fin (d + 1) → ℝ} (hw : IsLCNIZFin w) :
    IsLCNIZFin ((matE d).mulVec w) := by
  rcases hw with ⟨hw0, hnoz, hlc⟩
  have hd_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
  refine ⟨fun i ↦ ?_, fun i j k hij hjk hi hk ↦ ?_, fun k hk ↦ ?_⟩
  · rw [Papers.arxiv_2609_11589.matE_mulVec]
    have h1 := zeroExtendFin_nonneg hw0 ((i.1 : ℤ) - 1)
    have h2 := zeroExtendFin_nonneg hw0 (i.1 : ℤ)
    positivity
  · rw [Papers.arxiv_2609_11589.matE_mulVec, div_pos_iff_of_pos_right hd_pos] at hi hk ⊢
    have hi_or : 0 < zeroExtendFin w ((i.1 : ℤ) - 1) ∨ 0 < zeroExtendFin w (i.1 : ℤ) := by
      by_contra hnot; push Not at hnot
      rw [le_antisymm hnot.1 (zeroExtendFin_nonneg hw0 _),
        le_antisymm hnot.2 (zeroExtendFin_nonneg hw0 _), mul_zero, mul_zero, add_zero] at hi
      exact lt_irrefl 0 hi
    have hk_or : 0 < zeroExtendFin w ((k.1 : ℤ) - 1) ∨ 0 < zeroExtendFin w (k.1 : ℤ) := by
      by_contra hnot; push Not at hnot
      rw [le_antisymm hnot.1 (zeroExtendFin_nonneg hw0 _),
        le_antisymm hnot.2 (zeroExtendFin_nonneg hw0 _), mul_zero, mul_zero, add_zero] at hk
      exact lt_irrefl 0 hk
    obtain ⟨u, hu_pos, hu_le⟩ : ∃ u : ℤ, 0 < zeroExtendFin w u ∧
        (u = (i.1 : ℤ) - 1 ∨ u = (i.1 : ℤ)) :=
      hi_or.elim (fun h ↦ ⟨_, h, .inl rfl⟩) (fun h ↦ ⟨_, h, .inr rfl⟩)
    obtain ⟨v, hv_pos, hv_ge⟩ : ∃ v : ℤ, 0 < zeroExtendFin w v ∧
        (v = (k.1 : ℤ) - 1 ∨ v = (k.1 : ℤ)) :=
      hk_or.elim (fun h ↦ ⟨_, h, .inl rfl⟩) (fun h ↦ ⟨_, h, .inr rfl⟩)
    have hij_val : i.1 ≤ j.1 := Fin.le_iff_val_le_val.mp hij
    have hjk_val : j.1 ≤ k.1 := Fin.le_iff_val_le_val.mp hjk
    rcases eq_or_lt_of_le hij_val with heq_ij | hlt_ij
    · exact Fin.ext heq_ij ▸ hi
    · rcases eq_or_lt_of_le hjk_val with heq_jk | hlt_jk
      · exact Fin.ext heq_jk ▸ hk
      · by_cases hjm1_ge_u : u ≤ (j.1 : ℤ) - 1
        · have hjm1_pos : 0 < zeroExtendFin w ((j.1 : ℤ) - 1) :=
            hnoz.zeroExtendFin hjm1_ge_u (by omega) hu_pos hv_pos
          exact add_pos_of_pos_of_nonneg
            (mul_pos (by exact_mod_cast (by omega : 0 < j.1)) hjm1_pos)
            (mul_nonneg (Nat.cast_nonneg _) (zeroExtendFin_nonneg hw0 _))
        · have hj_wpos : 0 < zeroExtendFin w (j.1 : ℤ) :=
            hnoz.zeroExtendFin (by omega) (by omega) hu_pos hv_pos
          exact add_pos_of_nonneg_of_pos
            (mul_nonneg (Nat.cast_nonneg _) (zeroExtendFin_nonneg hw0 _))
            (mul_pos (by exact_mod_cast (by have := k.2; omega : 0 < d + 1 - j.1)) hj_wpos)
  · rw [Papers.arxiv_2609_11589.matE_mulVec, Papers.arxiv_2609_11589.matE_mulVec,
      Papers.arxiv_2609_11589.matE_mulVec]
    simp only []
    set p : ℝ := (k : ℝ) + 1
    set q : ℝ := (d : ℝ) - (k : ℝ)
    set a : ℝ := zeroExtendFin w ((k : ℤ) - 1)
    set b : ℝ := zeroExtendFin w (k : ℤ)
    set c : ℝ := zeroExtendFin w ((k : ℤ) + 1)
    set e : ℝ := zeroExtendFin w ((k : ℤ) + 2)
    have h1 : ((k : ℝ) * zeroExtendFin w (((k : ℕ) : ℤ) - 1) +
        ((d + 1 - k : ℕ) : ℝ) * zeroExtendFin w ((k : ℕ) : ℤ)) =
        (p - 1) * a + (q + 1) * b := by
      rw [Nat.cast_sub (by omega : k ≤ d + 1)]; push_cast; dsimp [p, q, a, b]; ring
    have h2 : (((k + 2 : ℕ) : ℝ) * zeroExtendFin w (((k + 2 : ℕ) : ℤ) - 1) +
        ((d + 1 - (k + 2) : ℕ) : ℝ) * zeroExtendFin w ((k + 2 : ℕ) : ℤ)) =
        (p + 1) * c + (q - 1) * e := by
      rw [Nat.cast_sub (by omega : k + 2 ≤ d + 1),
        show (((k + 2 : ℕ) : ℤ) - 1) = (k : ℤ) + 1 by omega,
        show ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 by omega]
      push_cast; dsimp [p, q, c, e]; ring
    have h3 : (((k + 1 : ℕ) : ℝ) * zeroExtendFin w (((k + 1 : ℕ) : ℤ) - 1) +
        ((d + 1 - (k + 1) : ℕ) : ℝ) * zeroExtendFin w ((k + 1 : ℕ) : ℤ)) =
        p * b + q * c := by
      rw [Nat.cast_sub (by omega : k + 1 ≤ d + 1),
        show (((k + 1 : ℕ) : ℤ) - 1) = (k : ℤ) by omega,
        show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by omega]
      push_cast; dsimp [p, q, b, c]; ring
    rw [h1, h2, h3, div_mul_div_comm, ← sq (((d + 1 : ℕ) : ℝ)), div_pow,
      div_le_div_iff_of_pos_right (sq_pos_of_pos hd_pos)]
    have hbac : a * c ≤ b ^ 2 := by
      simpa only [sq] using hlc.zeroExtendFin_mul_le hw0 hnoz (le_rfl : (k : ℤ) ≤ (k : ℤ))
    have hcbe : b * e ≤ c ^ 2 := by
      simpa only [sq, add_sub_cancel_right, add_assoc, one_add_one_eq_two] using
        hlc.zeroExtendFin_mul_le hw0 hnoz (le_rfl : (k : ℤ) + 1 ≤ (k : ℤ) + 1)
    have hbae : a * e ≤ b * c := by
      simpa only [add_assoc, one_add_one_eq_two] using
        hlc.zeroExtendFin_mul_le hw0 hnoz (by omega : (k : ℤ) ≤ (k : ℤ) + 1)
    have hp1 : 0 ≤ p - 1 := by dsimp [p]; linarith [Nat.cast_nonneg (α := ℝ) k]
    have hp2 : 0 ≤ p ^ 2 - 1 := by nlinarith
    have hq1 : 0 ≤ q - 1 := by
      dsimp [q]; linarith [(by exact_mod_cast (by omega : k + 1 ≤ d) : (k : ℝ) + 1 ≤ (d : ℝ))]
    have hq2 : 0 ≤ q ^ 2 - 1 := by nlinarith
    have hid : (p * b + q * c) ^ 2 - ((p - 1) * a + (q + 1) * b) * ((p + 1) * c + (q - 1) * e) =
        (p ^ 2 - 1) * (b ^ 2 - a * c) + (q ^ 2 - 1) * (c ^ 2 - b * e) +
          (p - 1) * (q - 1) * (b * c - a * e) + (b - c) ^ 2 := by ring
    linarith [mul_nonneg hp2 (sub_nonneg.mpr hbac), mul_nonneg hq2 (sub_nonneg.mpr hcbe),
      mul_nonneg (mul_nonneg hp1 hq1) (sub_nonneg.mpr hbae), sq_nonneg (b - c)]

/-- The Bernstein degree-reduction matrix $D_d$ preserves `IsLCNIZFin`. -/
theorem IsLCNIZFin.matD_mulVec {d : ℕ} {w : Fin (d + 1) → ℝ} (hw : IsLCNIZFin w) :
    IsLCNIZFin ((matD d).mulVec w) := by
  rcases hw with ⟨hw0, hnoz, hlc⟩
  have hd_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
  refine ⟨fun i ↦ ?_, fun i j k hij hjk hi hk ↦ ?_, fun k hk ↦ ?_⟩
  · rw [Papers.arxiv_2609_11589.matD_mulVec]
    have h1 := hw0 ⟨i.1, by omega⟩; have h2 := hw0 ⟨i.1 + 1, by omega⟩; positivity
  · rw [Papers.arxiv_2609_11589.matD_mulVec, div_pos_iff_of_pos_right hd_pos] at hi hk ⊢
    have hi_or : 0 < w ⟨i.1, by omega⟩ ∨ 0 < w ⟨i.1 + 1, by omega⟩ := by
      by_contra hnot; push Not at hnot
      rw [le_antisymm hnot.1 (hw0 _), le_antisymm hnot.2 (hw0 _),
        mul_zero, mul_zero, add_zero] at hi
      exact lt_irrefl 0 hi
    have hk_or : 0 < w ⟨k.1, by omega⟩ ∨ 0 < w ⟨k.1 + 1, by omega⟩ := by
      by_contra hnot; push Not at hnot
      rw [le_antisymm hnot.1 (hw0 _), le_antisymm hnot.2 (hw0 _),
        mul_zero, mul_zero, add_zero] at hk
      exact lt_irrefl 0 hk
    have hij_val : i.1 ≤ j.1 := Fin.le_iff_val_le_val.mp hij
    have hjk_val : j.1 ≤ k.1 := Fin.le_iff_val_le_val.mp hjk
    rcases eq_or_lt_of_le hij_val with heq_ij | hlt_ij
    · exact Fin.ext heq_ij ▸ hi
    · rcases eq_or_lt_of_le hjk_val with heq_jk | hlt_jk
      · exact Fin.ext heq_jk ▸ hk
      · obtain ⟨u, hu_lt, hu_pos, hu_le⟩ : ∃ u : ℕ, ∃ hu : u < d + 1,
            0 < w ⟨u, hu⟩ ∧ u ≤ i.1 + 1 :=
          hi_or.elim (fun h ↦ ⟨i.1, by omega, h, by omega⟩)
            (fun h ↦ ⟨i.1 + 1, by omega, h, le_rfl⟩)
        obtain ⟨v, hv_lt, hv_pos, hv_ge⟩ : ∃ v : ℕ, ∃ hv : v < d + 1,
            0 < w ⟨v, hv⟩ ∧ k.1 ≤ v :=
          hk_or.elim (fun h ↦ ⟨k.1, by omega, h, le_rfl⟩)
            (fun h ↦ ⟨k.1 + 1, by omega, h, by omega⟩)
        have hj_pos_w : 0 < w ⟨j.1, by omega⟩ :=
          hnoz (Fin.mk_le_mk.mpr (by omega : u ≤ j.1))
            (Fin.mk_le_mk.mpr (by omega : j.1 ≤ v)) hu_pos hv_pos
        exact add_pos_of_pos_of_nonneg
          (mul_pos (by exact_mod_cast (by omega : 0 < d - j.1)) hj_pos_w)
          (mul_nonneg (Nat.cast_nonneg _) (hw0 _))
  · rw [Papers.arxiv_2609_11589.matD_mulVec, Papers.arxiv_2609_11589.matD_mulVec,
      Papers.arxiv_2609_11589.matD_mulVec]
    simp only []
    set p : ℝ := (d : ℝ) - ((k : ℝ) + 1)
    set q : ℝ := (k : ℝ) + 2
    set a : ℝ := zeroExtendFin w (k : ℤ)
    set b : ℝ := zeroExtendFin w ((k : ℤ) + 1)
    set c : ℝ := zeroExtendFin w ((k : ℤ) + 2)
    set e : ℝ := zeroExtendFin w ((k : ℤ) + 3)
    have hwa : w ⟨k, by omega⟩ = a := (zeroExtendFin_natCast w (by omega)).symm
    have hwb : w ⟨k + 1, by omega⟩ = b :=
      (zeroExtendFin_natCast w (by omega)).symm.trans
        (congrArg (zeroExtendFin w) (by omega : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1))
    have hwc : w ⟨k + 2, by omega⟩ = c :=
      (zeroExtendFin_natCast w (by omega)).symm.trans
        (congrArg (zeroExtendFin w) (by omega : ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2))
    have hwe : w ⟨k + 2 + 1, by omega⟩ = e :=
      (zeroExtendFin_natCast w (by omega)).symm.trans
        (congrArg (zeroExtendFin w) (by omega : ((k + 2 + 1 : ℕ) : ℤ) = (k : ℤ) + 3))
    have h1 : ((d - k : ℕ) : ℝ) * w ⟨k, by omega⟩ + ((k + 1 : ℕ) : ℝ) * w ⟨k + 1, by omega⟩ =
        (p + 1) * a + (q - 1) * b := by
      rw [hwa, hwb, Nat.cast_sub (by omega : k ≤ d)]; push_cast; dsimp [p, q]; ring
    have h2 : ((d - (k + 2) : ℕ) : ℝ) * w ⟨k + 2, by omega⟩ +
        ((k + 2 + 1 : ℕ) : ℝ) * w ⟨k + 2 + 1, by omega⟩ = (p - 1) * c + (q + 1) * e := by
      rw [hwc, hwe, Nat.cast_sub (by omega : k + 2 ≤ d)]; push_cast; dsimp [p, q]; ring
    have h3 : ((d - (k + 1) : ℕ) : ℝ) * w ⟨k + 1, by omega⟩ +
        ((k + 1 + 1 : ℕ) : ℝ) * w ⟨k + 1 + 1, by omega⟩ = p * b + q * c := by
      rw [hwb, show w ⟨k + 1 + 1, by omega⟩ = c from hwc, Nat.cast_sub (by omega : k + 1 ≤ d)]
      push_cast; dsimp [p, q]; ring
    rw [h1, h2, h3, div_mul_div_comm, ← sq (((d + 1 : ℕ) : ℝ)), div_pow,
      div_le_div_iff_of_pos_right (sq_pos_of_pos hd_pos)]
    have hbac : a * c ≤ b ^ 2 := by
      simpa only [sq, add_sub_cancel_right, add_assoc, one_add_one_eq_two] using
        hlc.zeroExtendFin_mul_le hw0 hnoz (le_rfl : (k : ℤ) + 1 ≤ (k : ℤ) + 1)
    have hcbe : b * e ≤ c ^ 2 := by
      have h := hlc.zeroExtendFin_mul_le hw0 hnoz (le_rfl : (k : ℤ) + 2 ≤ (k : ℤ) + 2)
      rwa [show (k : ℤ) + 2 - 1 = (k : ℤ) + 1 by omega,
        show (k : ℤ) + 2 + 1 = (k : ℤ) + 3 by omega, ← sq] at h
    have hbae : a * e ≤ b * c := by
      have h := hlc.zeroExtendFin_mul_le hw0 hnoz (by omega : (k : ℤ) + 1 ≤ (k : ℤ) + 2)
      rwa [show (k : ℤ) + 1 - 1 = (k : ℤ) by omega,
        show (k : ℤ) + 2 + 1 = (k : ℤ) + 3 by omega] at h
    have hp_ge1 : 1 ≤ p := by
      have hkd : (k : ℝ) + 2 ≤ (d : ℝ) := by exact_mod_cast (by omega : k + 2 ≤ d)
      dsimp [p]; linarith
    have hq_ge1 : 1 ≤ q := by dsimp [q]; linarith [Nat.cast_nonneg (α := ℝ) k]
    have hp1 : 0 ≤ p + 1 := by linarith
    have hp2 : 0 ≤ p ^ 2 - 1 := by nlinarith
    have hq1 : 0 ≤ q + 1 := by linarith
    have hq2 : 0 ≤ q ^ 2 - 1 := by nlinarith
    have hid : (p * b + q * c) ^ 2 - ((p + 1) * a + (q - 1) * b) * ((p - 1) * c + (q + 1) * e) =
        (p ^ 2 - 1) * (b ^ 2 - a * c) + (q ^ 2 - 1) * (c ^ 2 - b * e) +
          (p + 1) * (q + 1) * (b * c - a * e) + (b - c) ^ 2 := by ring
    linarith [mul_nonneg hp2 (sub_nonneg.mpr hbac), mul_nonneg hq2 (sub_nonneg.mpr hcbe),
      mul_nonneg (mul_nonneg hp1 hq1) (sub_nonneg.mpr hbae), sq_nonneg (b - c)]

/-- Iterated elevation `matEMul` preserves `IsLCNIZFin`. -/
theorem IsLCNIZFin.matEMul_mulVec {d : ℕ} (k : ℕ) {w : Fin (d + 1) → ℝ} (hw : IsLCNIZFin w) :
    IsLCNIZFin ((matEMul d k).mulVec w) := by
  induction k with
  | zero => simpa using hw
  | succ k ih => rw [matEMul_succ, ← Matrix.mulVec_mulVec]; exact ih.matE_mulVec

/-- Iterated reduction `matDMul` preserves `IsLCNIZFin`. -/
theorem IsLCNIZFin.matDMul_mulVec {m k : ℕ} :
    ∀ {w : Fin (m + k + 1) → ℝ}, IsLCNIZFin w → IsLCNIZFin ((matDMul m k).mulVec w) := by
  induction k with
  | zero => intro w hw; simpa using hw
  | succ k ih => intro w hw; rw [matDMul_succ, ← Matrix.mulVec_mulVec]; exact ih hw.matD_mulVec

/-! ### 5. Continuous Bernstein--Beta integral transform -/

/-- Evaluation of the Bernstein combination $F(t) = \sum_{k=0}^d \binom{d}{k} w_k t^k (1-t)^{d-k}$
at $t \in \mathbb{R}$. -/
@[expose, nolint defsWithUnderscore]
def bernsteinEval (d : ℕ) (w : Fin (d + 1) → ℝ) (t : ℝ) : ℝ :=
  ∑ k : Fin (d + 1), (d.choose k.1 : ℝ) * w k * t ^ k.1 * (1 - t) ^ (d - k.1)

theorem bernsteinEval_def (d : ℕ) (w : Fin (d + 1) → ℝ) (t : ℝ) :
    bernsteinEval d w t =
      ∑ k : Fin (d + 1), (d.choose k.1 : ℝ) * w k * t ^ k.1 * (1 - t) ^ (d - k.1) := rfl

@[simp, grind =]
theorem bernsteinEval_apply (d : ℕ) (w : Fin (d + 1) → ℝ) (t : ℝ) :
    bernsteinEval d w t =
      ∑ k : Fin (d + 1), (d.choose k.1 : ℝ) * w k * t ^ k.1 * (1 - t) ^ (d - k.1) := rfl

/-- Continuity of `bernsteinEval d w`. -/
theorem continuous_bernsteinEval (d : ℕ) (w : Fin (d + 1) → ℝ) :
    Continuous (bernsteinEval d w) := by unfold bernsteinEval; fun_prop

/-- Evaluating `bernsteinEval d w` at $1 - t$ reverses the coefficient vector $w$. -/
theorem bernsteinEval_one_sub (d : ℕ) (w : Fin (d + 1) → ℝ) (t : ℝ) :
    bernsteinEval d w (1 - t) = bernsteinEval d (w ∘ Fin.rev) t := by
  simp only [bernsteinEval_apply, sub_sub_cancel, Function.comp_apply]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun k ↦ ?_
  have hk_val : k.rev.1 = d - k.1 := by rw [Fin.val_rev]; omega
  simp only [Fin.revPerm_apply, Fin.rev_rev, hk_val, show d - (d - k.1) = k.1 by omega,
    Nat.choose_symm (Nat.lt_succ_iff.mp k.2)]
  ring

/-- The continuous Bernstein--Beta integral transform
$u_i = (m + 1) \binom{m}{i} \int_0^1 t^i (1 - t)^{m - i} F(t)\, dt$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def bernsteinBetaTransform (d m : ℕ) (w : Fin (d + 1) → ℝ) :
    Fin (m + 1) → ℝ :=
  fun i ↦ ((m + 1 : ℕ) : ℝ) * (m.choose i.1 : ℝ) *
    ∫ t in (0 : ℝ)..1, t ^ i.1 * (1 - t) ^ (m - i.1) * bernsteinEval d w t

theorem bernsteinBetaTransform_def (d m : ℕ) (w : Fin (d + 1) → ℝ) :
    bernsteinBetaTransform d m w =
      fun i ↦ ((m + 1 : ℕ) : ℝ) * (m.choose i.1 : ℝ) *
        ∫ t in (0 : ℝ)..1, t ^ i.1 * (1 - t) ^ (m - i.1) * bernsteinEval d w t := rfl

@[simp, grind =]
theorem bernsteinBetaTransform_apply (d m : ℕ) (w : Fin (d + 1) → ℝ) (i : Fin (m + 1)) :
    bernsteinBetaTransform d m w i =
      ((m + 1 : ℕ) : ℝ) * (m.choose i.1 : ℝ) *
        ∫ t in (0 : ℝ)..1, t ^ i.1 * (1 - t) ^ (m - i.1) * bernsteinEval d w t := rfl

private lemma descFactorial_div_pow_sub_le (r : ℕ) :
    ∀ {j n : ℕ}, j ≤ n → 0 < n →
      |((j.descFactorial r : ℕ) : ℝ) / (n : ℝ) ^ r - ((j : ℝ) / (n : ℝ)) ^ r| ≤
        ((r * r : ℕ) : ℝ) / (n : ℝ) := by
  induction r with
  | zero => intro j n _ _; simp
  | succ r ih =>
    intro j n hjn hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    have hjnR : (j : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hjn)
    have hjn0 : 0 ≤ (j : ℝ) / (n : ℝ) := by positivity
    by_cases hjr : j < r
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : j < r + 1), Nat.cast_zero, zero_div,
        zero_sub, abs_neg, abs_of_nonneg (by positivity)]
      calc ((j : ℝ) / (n : ℝ)) ^ (r + 1)
          = ((j : ℝ) / (n : ℝ)) ^ r * ((j : ℝ) / (n : ℝ)) := pow_succ _ _
        _ ≤ 1 ^ r * ((j : ℝ) / (n : ℝ)) := by gcongr
        _ ≤ (r : ℝ) / (n : ℝ) := by rw [one_pow, one_mul]; gcongr
        _ ≤ (((r + 1) * (r + 1) : ℕ) : ℝ) / (n : ℝ) := by
            gcongr; exact_mod_cast (by nlinarith : r ≤ (r + 1) * (r + 1))
    · have hrj : r ≤ j := not_lt.mp hjr
      have hrew : ((j.descFactorial (r + 1) : ℕ) : ℝ) / (n : ℝ) ^ (r + 1) -
            ((j : ℝ) / (n : ℝ)) ^ (r + 1) =
          (((j : ℝ) - (r : ℝ)) / (n : ℝ)) *
            (((j.descFactorial r : ℕ) : ℝ) / (n : ℝ) ^ r - ((j : ℝ) / (n : ℝ)) ^ r) -
          ((r : ℝ) / (n : ℝ)) * ((j : ℝ) / (n : ℝ)) ^ r := by
        rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hrj, pow_succ (n : ℝ) r,
          pow_succ ((j : ℝ) / (n : ℝ)) r]
        field_simp [hn_ne]; ring
      have hfac : |((j : ℝ) - (r : ℝ)) / (n : ℝ)| ≤ 1 := by
        rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr (by exact_mod_cast hrj)) hn_pos.le)]
        exact (div_le_one hn_pos).mpr
          (by linarith [(by exact_mod_cast hjn : (j : ℝ) ≤ (n : ℝ)), Nat.cast_nonneg (α := ℝ) r])
      have hpow1 : |((j : ℝ) / (n : ℝ)) ^ r| ≤ 1 := by
        rw [abs_of_nonneg (pow_nonneg hjn0 r)]; exact pow_le_one₀ hjn0 hjnR
      calc |((j.descFactorial (r + 1) : ℕ) : ℝ) / (n : ℝ) ^ (r + 1) -
              ((j : ℝ) / (n : ℝ)) ^ (r + 1)|
          ≤ |((j : ℝ) - (r : ℝ)) / (n : ℝ)| *
              |((j.descFactorial r : ℕ) : ℝ) / (n : ℝ) ^ r - ((j : ℝ) / (n : ℝ)) ^ r| +
            |(r : ℝ) / (n : ℝ)| * |((j : ℝ) / (n : ℝ)) ^ r| := by
              rw [hrew]; exact (abs_sub _ _).trans_eq (by rw [abs_mul, abs_mul])
        _ ≤ 1 * (((r * r : ℕ) : ℝ) / (n : ℝ)) + ((r : ℝ) / (n : ℝ)) * 1 := by
              rw [abs_of_nonneg (by positivity : 0 ≤ (r : ℝ) / (n : ℝ))]
              exact add_le_add (mul_le_mul hfac (ih hjn hn) (abs_nonneg _) zero_le_one)
                (mul_le_mul_of_nonneg_left hpow1 (by positivity))
        _ = (((r * r : ℕ) : ℝ) + (r : ℝ)) / (n : ℝ) := by ring
        _ ≤ (((r + 1) * (r + 1) : ℕ) : ℝ) / (n : ℝ) := by
              gcongr; push_cast; linarith

private lemma prod_descFactorial_div_pow_sub_le (a b : ℕ) {j n : ℕ} (hjn : j ≤ n) (hn : 0 < n) :
    |(((j.descFactorial a : ℕ) : ℝ) / (n : ℝ) ^ a) *
        ((((n - j).descFactorial b : ℕ) : ℝ) / (n : ℝ) ^ b) -
      ((j : ℝ) / (n : ℝ)) ^ a * (1 - (j : ℝ) / (n : ℝ)) ^ b| ≤
      ((a * a + b * b : ℕ) : ℝ) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h1_sub : 1 - (j : ℝ) / (n : ℝ) = ((n - j : ℕ) : ℝ) / (n : ℝ) := by
    rw [Nat.cast_sub hjn]; field_simp [hn_pos.ne']
  rw [h1_sub]
  set X1 := ((j.descFactorial a : ℕ) : ℝ) / (n : ℝ) ^ a
  set Y1 := ((j : ℝ) / (n : ℝ)) ^ a
  set X2 := (((n - j).descFactorial b : ℕ) : ℝ) / (n : ℝ) ^ b
  set Y2 := (((n - j : ℕ) : ℝ) / (n : ℝ)) ^ b
  have hX1 : |X1| ≤ 1 := by
    rw [abs_of_nonneg (by dsimp [X1]; positivity), div_le_one (pow_pos hn_pos a)]
    exact_mod_cast (Nat.descFactorial_le_pow j a).trans (Nat.pow_le_pow_left hjn a)
  have hY2 : |Y2| ≤ 1 := by
    have h0 : 0 ≤ ((n - j : ℕ) : ℝ) / (n : ℝ) := by positivity
    have h1 : ((n - j : ℕ) : ℝ) / (n : ℝ) ≤ 1 :=
      (div_le_one hn_pos).mpr (by exact_mod_cast Nat.sub_le n j)
    rw [abs_of_nonneg (pow_nonneg h0 b)]; exact pow_le_one₀ h0 h1
  calc |X1 * X2 - Y1 * Y2|
      ≤ |X1| * |X2 - Y2| + |X1 - Y1| * |Y2| := by
        rw [show X1 * X2 - Y1 * Y2 = X1 * (X2 - Y2) + (X1 - Y1) * Y2 by ring]
        exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
    _ ≤ 1 * (((b * b : ℕ) : ℝ) / (n : ℝ)) + (((a * a : ℕ) : ℝ) / (n : ℝ)) * 1 :=
        add_le_add
          (mul_le_mul hX1 (descFactorial_div_pow_sub_le b (Nat.sub_le n j) hn)
            (abs_nonneg _) zero_le_one)
          (mul_le_mul (descFactorial_div_pow_sub_le a hjn hn) hY2 (abs_nonneg _) (by positivity))
    _ = ((a * a + b * b : ℕ) : ℝ) / (n : ℝ) := by push_cast; ring

private lemma tendsto_descFactorial_self_div_pow (d : ℕ) :
    Filter.Tendsto (fun n : ℕ ↦ ((n.descFactorial d : ℕ) : ℝ) / (n : ℝ) ^ d)
      Filter.atTop (nhds 1) := by
  have h0 : Filter.Tendsto (fun n : ℕ ↦ ((d * d : ℕ) : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm' ?_ h0
  filter_upwards [Filter.eventually_gt_atTop 0] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [Real.norm_eq_abs, show (1 : ℝ) = ((n : ℝ) / (n : ℝ)) ^ d by rw [div_self hn_pos.ne', one_pow]]
  exact descFactorial_div_pow_sub_le d le_rfl hn

private lemma tendsto_succ_descFactorial_div_pow (m : ℕ) :
    Filter.Tendsto (fun n : ℕ ↦ (((n + 1).descFactorial (m + 1) : ℕ) : ℝ) / (n : ℝ) ^ (m + 1))
      Filter.atTop (nhds 1) := by
  have h1 := (tendsto_descFactorial_self_div_pow (m + 1)).comp (Filter.tendsto_add_atTop_nat 1)
  have h2 : Filter.Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ^ (m + 1))
      Filter.atTop (nhds 1) := by
    have hbase : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) + (1 : ℝ) / (n : ℝ))
        Filter.atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat
    rw [add_zero] at hbase
    have hpow := hbase.pow (m + 1); rw [one_pow] at hpow
    refine hpow.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop 0] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    congr 1; push_cast; field_simp [hn_ne]
  simpa only [one_mul] using (h1.mul h2).congr' (by
    filter_upwards [Filter.eventually_gt_atTop 0] with n hn
    dsimp only [Function.comp_apply]
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have hn1_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [div_pow]; field_simp [hn_ne, hn1_ne])

private lemma riemann_sum_tendsto_intervalIntegral {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc 0 1)) :
    Filter.Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ j ∈ Finset.range (n + 1), g ((j : ℝ) / (n : ℝ)))
      Filter.atTop (nhds (∫ t in (0 : ℝ)..1, g t)) := by
  have huc : UniformContinuousOn g (Set.Icc 0 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hg
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  have hM_nn : 0 ≤ M := (norm_nonneg (g 0)).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  rw [Metric.tendsto_atTop]
  intro ε hε
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, huc_δ⟩ := huc (ε / 2) (half_pos hε)
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((1 : ℝ) / δ)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt ((2 * (M + 1)) / ε)
  refine ⟨max (max N₁ N₂) 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have hnN₁ : N₁ ≤ n := le_trans (le_max_left N₁ N₂) (le_of_max_le_left hn)
  have hnN₂ : N₂ ≤ n := le_trans (le_max_right N₁ N₂) (le_of_max_le_left hn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hinv_lt_δ : (1 : ℝ) / (n : ℝ) < δ := by
    rw [div_lt_iff₀ hn_pos]
    linarith [(div_lt_iff₀ hδ).mp hN₁,
      mul_le_mul_of_nonneg_right (by exact_mod_cast hnN₁ : (N₁ : ℝ) ≤ (n : ℝ)) hδ.le]
  let a : ℕ → ℝ := fun j ↦ (j : ℝ) / (n : ℝ)
  have ha0 : a 0 = 0 := by simp [a]
  have han : a n = 1 := by simp [a, hn_ne]
  have hint_adj : ∀ j < n, IntervalIntegrable g MeasureTheory.volume (a j) (a (j + 1)) := by
    intro j hj
    have hj1 : a j ≤ a (j + 1) := by dsimp [a]; gcongr; omega
    refine (hg.mono fun x hx ↦ ⟨?_, ?_⟩).intervalIntegrable_of_Icc hj1
    · exact le_trans (by dsimp [a]; positivity) hx.1
    · exact hx.2.trans ((div_le_one hn_pos).mpr (by exact_mod_cast (by omega : j + 1 ≤ n)))
  have hsum_int : ∫ t in (0 : ℝ)..1, g t = ∑ j ∈ Finset.range n, ∫ t in a j..a (j + 1), g t := by
    rw [← ha0, ← han]; exact (intervalIntegral.sum_integral_adjacent_intervals hint_adj).symm
  have hsplit_sum : (1 / (n : ℝ)) * ∑ j ∈ Finset.range (n + 1), g (a j) =
      (∑ j ∈ Finset.range n, (1 / (n : ℝ)) * g (a j)) + (1 / (n : ℝ)) * g 1 := by
    rw [Finset.sum_range_succ, mul_add, Finset.mul_sum, han]
  rw [Real.dist_eq, hsplit_sum, hsum_int,
    show (∑ j ∈ Finset.range n, (1 / (n : ℝ)) * g (a j) + (1 / (n : ℝ)) * g 1) -
        ∑ j ∈ Finset.range n, ∫ t in a j..a (j + 1), g t =
      (∑ j ∈ Finset.range n, ((1 / (n : ℝ)) * g (a j) - ∫ t in a j..a (j + 1), g t)) +
        (1 / (n : ℝ)) * g 1 by rw [Finset.sum_sub_distrib]; ring]
  have hterm_bound : ∀ j ∈ Finset.range n,
      |(1 / (n : ℝ)) * g (a j) - ∫ t in a j..a (j + 1), g t| ≤ (ε / 2) * (1 / (n : ℝ)) := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hlen : a (j + 1) - a j = 1 / (n : ℝ) := by dsimp [a]; push_cast; field_simp [hn_ne]; ring
    have hconst : (1 / (n : ℝ)) * g (a j) = ∫ _ in a j..a (j + 1), g (a j) := by
      rw [intervalIntegral.integral_const, hlen, smul_eq_mul]
    rw [hconst, ← intervalIntegral.integral_sub intervalIntegrable_const (hint_adj j hj),
      ← Real.norm_eq_abs]
    have hle_a : a j ≤ a (j + 1) := by linarith [hlen, div_pos zero_lt_one hn_pos]
    have hbound := intervalIntegral.norm_integral_le_of_norm_le_const (a := a j) (b := a (j + 1))
      (C := ε / 2) (f := fun t ↦ g (a j) - g t) fun x hx ↦ ?_
    · rwa [hlen, abs_of_pos (by positivity)] at hbound
    · rw [Set.uIoc_of_le hle_a] at hx
      have hxj_mem : a j ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by dsimp [a]; positivity, (div_le_one hn_pos).mpr (by exact_mod_cast hj.le)⟩
      have hx_mem : x ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨hxj_mem.1.trans hx.1.le,
          hx.2.trans ((div_le_one hn_pos).mpr (by exact_mod_cast (by omega : j + 1 ≤ n)))⟩
      have hdist : dist (a j) x < δ := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hx.1)]
        exact (sub_le_sub_right hx.2 (a j)).trans_lt (hlen ▸ hinv_lt_δ)
      exact (huc_δ (a j) hxj_mem x hx_mem hdist).le
  have hsum_le : |∑ j ∈ Finset.range n, ((1 / (n : ℝ)) * g (a j) - ∫ t in a j..a (j + 1), g t)| ≤
      ε / 2 :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum hterm_bound).trans_eq (by simp; field_simp [hn_ne]))
  have htail_lt : |(1 / (n : ℝ)) * g 1| < ε / 2 := by
    rw [abs_mul, abs_of_pos (by positivity), ← Real.norm_eq_abs]
    calc (1 / (n : ℝ)) * ‖g 1‖ ≤ (1 / (n : ℝ)) * M := by gcongr; exact hM 1 ⟨zero_le_one, le_rfl⟩
      _ < (M + 1) / (n : ℝ) := by rw [one_div_mul_eq_div]; gcongr; linarith
      _ < ε / 2 := by
          rw [div_lt_iff₀ hn_pos]
          linarith [(div_lt_iff₀ hε).mp hN₂,
            mul_le_mul_of_nonneg_right (by exact_mod_cast hnN₂ : (N₂ : ℝ) ≤ (n : ℝ)) hε.le]
  exact (abs_add_le _ _).trans_lt
    ((add_lt_add_of_le_of_lt hsum_le htail_lt).trans_eq (add_halves ε))

private lemma matEMul_entry_eq_descFactorial {d n i k : ℕ}
    (hdn : d ≤ n) (hin : i ≤ n) (hkd : k ≤ d) :
    (if k ≤ i then
      (((d.choose k * (n - d).choose (i - k) : ℕ) : ℝ) / ((n.choose i : ℕ) : ℝ))
    else 0) =
      (d.choose k : ℝ) *
        ((((i.descFactorial k : ℕ) : ℝ) / (n : ℝ) ^ k) *
          ((((n - i).descFactorial (d - k) : ℕ) : ℝ) / (n : ℝ) ^ (d - k))) /
        (((n.descFactorial d : ℕ) : ℝ) / (n : ℝ) ^ d) := by
  by_cases hki : k ≤ i
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hki h]
    by_cases hsub : i - k ≤ n - d
    · have hnat : d.choose k * (n - d).choose (i - k) * n.descFactorial d =
          (d.choose k * (i.descFactorial k * (n - i).descFactorial (d - k))) * n.choose i := by
        apply Nat.mul_right_cancel
          (by positivity : 0 < k.factorial * (d - k).factorial * (n - d - (i - k)).factorial)
        apply Nat.mul_right_cancel (Nat.factorial_pos (i - k))
        have e1 := Nat.choose_mul_factorial_mul_factorial hkd
        have e2 := Nat.choose_mul_factorial_mul_factorial hsub
        have e3 := Nat.factorial_mul_descFactorial hdn
        have e4 := Nat.factorial_mul_descFactorial hki
        have e5 := Nat.factorial_mul_descFactorial (by omega : d - k ≤ n - i)
        have e6 : n - d - (i - k) = n - i - (d - k) := by omega
        have e7 := Nat.choose_mul_factorial_mul_factorial hin
        calc d.choose k * (n - d).choose (i - k) * n.descFactorial d *
              (k.factorial * (d - k).factorial * (n - d - (i - k)).factorial) * (i - k).factorial
            = (d.choose k * k.factorial * (d - k).factorial) *
                (((n - d).choose (i - k) * (i - k).factorial * (n - d - (i - k)).factorial) *
                  n.descFactorial d) := by ring
          _ = d.factorial * (n.choose i * i.factorial * (n - i).factorial) := by rw [e1, e2, e3, e7]
          _ = (d.choose k * k.factorial * (d - k).factorial) *
                (n.choose i * ((i - k).factorial * i.descFactorial k) *
                  ((n - i - (d - k)).factorial * (n - i).descFactorial (d - k))) := by
                rw [← e1, ← e4, ← e5]
          _ = (d.choose k * (i.descFactorial k * (n - i).descFactorial (d - k))) * n.choose i *
                (k.factorial * (d - k).factorial * (n - d - (i - k)).factorial) *
                (i - k).factorial := by rw [← e6]; ring
      rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · obtain rfl : d = 0 := by omega
        obtain rfl : i = 0 := by omega
        obtain rfl : k = 0 := by omega
        simp
      · have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast hn_pos.ne'
        have hch_ne : ((n.choose i : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hin).ne'
        have hdesc_ne : ((n.descFactorial d : ℕ) : ℝ) ≠ 0 := by
          exact_mod_cast (Nat.descFactorial_pos.mpr hdn).ne'
        have hfrac : ((((i.descFactorial k : ℕ) : ℝ) / (n : ℝ) ^ k) *
              ((((n - i).descFactorial (d - k) : ℕ) : ℝ) / (n : ℝ) ^ (d - k))) /
            (((n.descFactorial d : ℕ) : ℝ) / (n : ℝ) ^ d) =
            (((i.descFactorial k * (n - i).descFactorial (d - k) : ℕ) : ℝ) /
              ((n.descFactorial d : ℕ) : ℝ)) := by
          rw [div_mul_div_comm, ← pow_add, Nat.add_sub_of_le hkd,
            div_div_div_cancel_right₀ (pow_ne_zero d hn_ne), Nat.cast_mul]
        rw [mul_div_assoc, hfrac, ← mul_div_assoc, div_eq_div_iff hch_ne hdesc_ne]
        exact_mod_cast hnat
    · rw [Nat.choose_eq_zero_of_lt (by omega : n - d < i - k),
        Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : n - i < d - k)]
      simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hki,
      Nat.descFactorial_eq_zero_iff_lt.mpr (not_le.mp hki)]
    simp

private lemma matDMul_entry_mul_n_eq_descFactorial {m n i j : ℕ}
    (hmn : m ≤ n) (him : i ≤ m) (hn : 0 < n) :
    (n : ℝ) *
      (if i ≤ j then
        (((j.choose i * (n - j).choose (m - i) : ℕ) : ℝ) / (((n + 1).choose (m + 1) : ℕ) : ℝ))
      else 0) =
      (((m + 1 : ℕ) : ℝ) * (m.choose i : ℝ)) *
        ((((j.descFactorial i : ℕ) : ℝ) / (n : ℝ) ^ i) *
          ((((n - j).descFactorial (m - i) : ℕ) : ℝ) / (n : ℝ) ^ (m - i))) /
        ((((n + 1).descFactorial (m + 1) : ℕ) : ℝ) / (n : ℝ) ^ (m + 1)) := by
  by_cases hij : i ≤ j
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hij h]
    by_cases hsub : m - i ≤ n - j
    · have hnat : j.choose i * (n - j).choose (m - i) * (n + 1).descFactorial (m + 1) =
          ((m + 1) * m.choose i * (j.descFactorial i * (n - j).descFactorial (m - i))) *
            (n + 1).choose (m + 1) := by
        apply Nat.mul_left_cancel (Nat.mul_pos (Nat.factorial_pos i) (Nat.factorial_pos (m - i)))
        have e1 := (Nat.descFactorial_eq_factorial_mul_choose (n + 1) (m + 1)).symm
        have e2 := (Nat.descFactorial_eq_factorial_mul_choose j i).symm
        have e3 := (Nat.descFactorial_eq_factorial_mul_choose (n - j) (m - i)).symm
        have e4 := Nat.choose_mul_factorial_mul_factorial him
        calc (i.factorial * (m - i).factorial) *
              (j.choose i * (n - j).choose (m - i) * (n + 1).descFactorial (m + 1))
            = (i.factorial * j.choose i) * ((m - i).factorial * (n - j).choose (m - i)) *
                (n + 1).descFactorial (m + 1) := by ring
          _ = j.descFactorial i * (n - j).descFactorial (m - i) *
                ((m + 1) * (m.choose i * i.factorial * (m - i).factorial) *
                  (n + 1).choose (m + 1)) := by rw [e2, e3, ← e1, Nat.factorial_succ, ← e4]
          _ = (i.factorial * (m - i).factorial) *
                (((m + 1) * m.choose i * (j.descFactorial i * (n - j).descFactorial (m - i))) *
                  (n + 1).choose (m + 1)) := by ring
      have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      have hch_ne : (((n + 1).choose (m + 1) : ℕ) : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.choose_pos (by omega : m + 1 ≤ n + 1)).ne'
      have hdesc_ne : (((n + 1).descFactorial (m + 1) : ℕ) : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.descFactorial_pos.mpr (by omega : m + 1 ≤ n + 1)).ne'
      have hpow_eq : (n : ℝ) ^ i * (n : ℝ) ^ (m - i) * (n : ℝ) = (n : ℝ) ^ (m + 1) := by
        rw [← pow_add, Nat.add_sub_of_le him, ← pow_succ]
      have hfrac : ((((j.descFactorial i : ℕ) : ℝ) / (n : ℝ) ^ i) *
            ((((n - j).descFactorial (m - i) : ℕ) : ℝ) / (n : ℝ) ^ (m - i))) /
          ((((n + 1).descFactorial (m + 1) : ℕ) : ℝ) / (n : ℝ) ^ (m + 1)) =
          (n : ℝ) * (((j.descFactorial i * (n - j).descFactorial (m - i) : ℕ) : ℝ) /
            (((n + 1).descFactorial (m + 1) : ℕ) : ℝ)) := by
        rw [div_mul_div_comm, ← hpow_eq]; field_simp [hn_ne, hdesc_ne]; push_cast; ring
      rw [mul_div_assoc (((m + 1 : ℕ) : ℝ) * (m.choose i : ℝ)), hfrac]
      have heq_div : (((j.choose i * (n - j).choose (m - i) : ℕ) : ℝ) /
            (((n + 1).choose (m + 1) : ℕ) : ℝ)) =
          (((m + 1 : ℕ) : ℝ) * (m.choose i : ℝ) *
            ((j.descFactorial i * (n - j).descFactorial (m - i) : ℕ) : ℝ)) /
            (((n + 1).descFactorial (m + 1) : ℕ) : ℝ) := by
        rw [div_eq_div_iff hch_ne hdesc_ne]; exact_mod_cast hnat
      rw [heq_div]; ring
    · rw [Nat.choose_eq_zero_of_lt (by omega : n - j < m - i),
        Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : n - j < m - i)]
      simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij,
      Nat.descFactorial_eq_zero_iff_lt.mpr (not_le.mp hij)]
    simp

private lemma ratio_prod_descFactorial_bound (a b : ℕ) {j n : ℕ}
    (hjn : j ≤ n) (hn : 0 < n) {D : ℝ} (hD : 0 < D) :
    |((((j.descFactorial a : ℕ) : ℝ) / (n : ℝ) ^ a) *
        ((((n - j).descFactorial b : ℕ) : ℝ) / (n : ℝ) ^ b)) / D -
      ((j : ℝ) / (n : ℝ)) ^ a * (1 - (j : ℝ) / (n : ℝ)) ^ b| ≤
      (((a * a + b * b : ℕ) : ℝ) / (n : ℝ)) / D + |1 - D| / D := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  set P := (((j.descFactorial a : ℕ) : ℝ) / (n : ℝ) ^ a) *
    ((((n - j).descFactorial b : ℕ) : ℝ) / (n : ℝ) ^ b)
  set Q := ((j : ℝ) / (n : ℝ)) ^ a * (1 - (j : ℝ) / (n : ℝ)) ^ b
  have hQ_le : |Q| ≤ 1 := by
    have ht0 : 0 ≤ (j : ℝ) / (n : ℝ) := by positivity
    have ht1 : (j : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hnR).mpr (by exact_mod_cast hjn)
    have hs0 : 0 ≤ 1 - (j : ℝ) / (n : ℝ) := sub_nonneg.mpr ht1
    have hs1 : 1 - (j : ℝ) / (n : ℝ) ≤ 1 := by linarith
    rw [abs_of_nonneg (mul_nonneg (pow_nonneg ht0 a) (pow_nonneg hs0 b))]
    exact (mul_le_mul (pow_le_one₀ ht0 ht1) (pow_le_one₀ hs0 hs1) (pow_nonneg hs0 b)
      zero_le_one).trans_eq (one_mul 1)
  have hrew : P / D - Q = (P - Q) / D + Q * ((1 - D) / D) := by field_simp [hD.ne']; ring
  rw [hrew]
  calc |(P - Q) / D + Q * ((1 - D) / D)|
      ≤ |P - Q| / D + |Q| * (|1 - D| / D) := by
        refine (abs_add_le _ _).trans_eq ?_
        rw [abs_div, abs_mul, abs_div, abs_of_pos hD]
    _ ≤ (((a * a + b * b : ℕ) : ℝ) / (n : ℝ)) / D + 1 * (|1 - D| / D) :=
        add_le_add
          (div_le_div_of_nonneg_right (prod_descFactorial_div_pow_sub_le a b hjn hn) hD.le)
          (mul_le_mul_of_nonneg_right hQ_le (by positivity))
    _ = _ := by ring

private lemma ratio_div_tendsto_zero {C : ℝ} {D : ℕ → ℝ}
    (hD : Filter.Tendsto D Filter.atTop (nhds 1)) :
    Filter.Tendsto (fun n : ℕ ↦ (C / (n : ℝ)) / D n + |1 - D n| / D n)
      Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun n : ℕ ↦ (C / (n : ℝ)) / D n) Filter.atTop (nhds (0 / 1)) :=
    (tendsto_const_div_atTop_nhds_zero_nat C).div hD one_ne_zero
  have h2 : Filter.Tendsto (fun n ↦ |1 - D n| / D n) Filter.atTop (nhds (0 / 1)) := by
    have hsub : Filter.Tendsto (fun n ↦ |1 - D n|) Filter.atTop (nhds |(1 : ℝ) - 1|) :=
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hD).abs
    rw [sub_self, abs_zero] at hsub
    exact hsub.div hD one_ne_zero
  simpa using h1.add h2

private lemma discrete_transform_tendsto_bernsteinBetaTransform
    (d m : ℕ) (w : Fin (d + 1) → ℝ) (i : Fin (m + 1)) :
    Filter.Tendsto (fun n : ℕ ↦
      if h : max (max d m) 1 ≤ n then
        let e : Fin (d + (n - d) + 1) ≃ Fin (m + (n - m) + 1) := finCongr (by omega)
        (matDMul m (n - m)).mulVec (fun r ↦ (matEMul d (n - d)).mulVec w (e.symm r)) i
      else 0) Filter.atTop (nhds (bernsteinBetaTransform d m w i)) := by
  let F := bernsteinEval d w
  obtain ⟨M, hM⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (continuous_bernsteinEval d w).continuousOn
  let g : ℝ → ℝ := fun t ↦ t ^ i.1 * (1 - t) ^ (m - i.1) * F t
  have hg_cont : Continuous g := by dsimp [g, F]; have := continuous_bernsteinEval d w; fun_prop
  have hriem := (tendsto_const_nhds (x := ((m + 1 : ℕ) : ℝ) * (m.choose i.1 : ℝ))).mul
    (riemann_sum_tendsto_intervalIntegral hg_cont.continuousOn)
  let D_E : ℕ → ℝ := fun n ↦ ((n.descFactorial d : ℕ) : ℝ) / (n : ℝ) ^ d
  let B_E : ℕ → ℝ := fun n ↦ ∑ k : Fin (d + 1), |(d.choose k.1 : ℝ) * w k| *
    ((((k.1 * k.1 + (d - k.1) * (d - k.1) : ℕ) : ℝ) / (n : ℝ)) / D_E n + |1 - D_E n| / D_E n)
  have hBE_lim : Filter.Tendsto B_E Filter.atTop (nhds 0) := by
    dsimp only [B_E]
    simpa only [Finset.sum_const_zero, mul_zero] using
      tendsto_finsetSum (Finset.univ : Finset (Fin (d + 1))) fun k _ ↦
        (tendsto_const_nhds (x := |(d.choose k.1 : ℝ) * w k|)).mul
          (ratio_div_tendsto_zero
            (C := ((k.1 * k.1 + (d - k.1) * (d - k.1) : ℕ) : ℝ))
            (tendsto_descFactorial_self_div_pow d))
  let D_M : ℕ → ℝ := fun n ↦ (((n + 1).descFactorial (m + 1) : ℕ) : ℝ) / (n : ℝ) ^ (m + 1)
  let B_D : ℕ → ℝ := fun n ↦ (((n : ℝ) + 1) / (n : ℝ)) * M *
    (((m + 1 : ℕ) : ℝ) * (m.choose i.1 : ℝ) *
      ((((i.1 * i.1 + (m - i.1) * (m - i.1) : ℕ) : ℝ) / (n : ℝ)) / D_M n +
        |1 - D_M n| / D_M n))
  have hBD_lim : Filter.Tendsto B_D Filter.atTop (nhds 0) := by
    have hrat : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / (n : ℝ)) Filter.atTop (nhds (1 + 0)) :=
      (tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat).congr' (by
        filter_upwards [Filter.eventually_gt_atTop 0] with n hn
        have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
        field_simp [hn_ne])
    dsimp only [B_D]
    simpa only [mul_zero] using (hrat.mul (tendsto_const_nhds (x := M))).mul
      ((tendsto_const_nhds (x := ((m + 1 : ℕ) : ℝ) * (m.choose i.1 : ℝ))).mul
        (ratio_div_tendsto_zero
          (C := ((i.1 * i.1 + (m - i.1) * (m - i.1) : ℕ) : ℝ))
          (tendsto_succ_descFactorial_div_pow m)))
  have hdiff : Filter.Tendsto (fun n : ℕ ↦
      (if h : max (max d m) 1 ≤ n then
        let e : Fin (d + (n - d) + 1) ≃ Fin (m + (n - m) + 1) := finCongr (by omega)
        (matDMul m (n - m)).mulVec (fun r ↦ (matEMul d (n - d)).mulVec w (e.symm r)) i
      else 0) - (((m + 1 : ℕ) : ℝ) * (m.choose i.1 : ℝ)) *
        ((1 / (n : ℝ)) * ∑ j ∈ Finset.range (n + 1), g ((j : ℝ) / (n : ℝ))))
      Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using hBE_lim.add hBD_lim)
    filter_upwards [Filter.eventually_ge_atTop (max (max d m) 1)] with n hn
    have hdn : d ≤ n := le_trans (le_max_left d m) (le_of_max_le_left hn)
    have hmn : m ≤ n := le_trans (le_max_right d m) (le_of_max_le_left hn)
    have hn_pos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (le_of_max_le_right hn)
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
    have hDE_pos : 0 < D_E n :=
      div_pos (by exact_mod_cast Nat.descFactorial_pos.mpr hdn) (pow_pos hnR d)
    have hDM_pos : 0 < D_M n :=
      div_pos (by exact_mod_cast Nat.descFactorial_pos.mpr (by omega : m + 1 ≤ n + 1))
        (pow_pos hnR (m + 1))
    rw [Real.norm_eq_abs]
    split_ifs with hcond
    swap
    · exact absurd hn hcond
    let e : Fin (d + (n - d) + 1) ≃ Fin (m + (n - m) + 1) := finCongr (by omega)
    let mid : ℝ := (matDMul m (n - m)).mulVec (fun r ↦ F ((r.1 : ℝ) / (n : ℝ))) i
    have hpart1 : |(matDMul m (n - m)).mulVec (fun r ↦ (matEMul d (n - d)).mulVec w (e.symm r)) i -
        mid| ≤ B_E n := by
      have hp_pt : ∀ j : Fin (d + (n - d) + 1),
          |(matEMul d (n - d)).mulVec w j - F ((j.1 : ℝ) / (n : ℝ))| ≤ B_E n := by
        intro j
        have hjn : j.1 ≤ n := by have := j.2; omega
        have hexpr : (matEMul d (n - d)).mulVec w j - F ((j.1 : ℝ) / (n : ℝ)) =
            ∑ k : Fin (d + 1), ((d.choose k.1 : ℝ) * w k) *
              (((((j.1.descFactorial k.1 : ℕ) : ℝ) / (n : ℝ) ^ k.1) *
                  ((((n - j.1).descFactorial (d - k.1) : ℕ) : ℝ) / (n : ℝ) ^ (d - k.1))) / D_E n -
                ((j.1 : ℝ) / (n : ℝ)) ^ k.1 * (1 - (j.1 : ℝ) / (n : ℝ)) ^ (d - k.1)) := by
          dsimp only [F]
          rw [Matrix.mulVec, dotProduct, bernsteinEval_apply, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [matEMul_apply, show (d + (n - d)).choose j.1 = n.choose j.1 from
              congrArg (·.choose j.1) (Nat.add_sub_of_le hdn),
            matEMul_entry_eq_descFactorial hdn hjn (Nat.lt_succ_iff.mp k.2)]
          dsimp [D_E]; ring
        rw [hexpr]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left
          (ratio_prod_descFactorial_bound k.1 (d - k.1) hjn hn_pos hDE_pos) (abs_nonneg _)
      have hD_nn : ∀ r : Fin (m + (n - m) + 1), 0 ≤ matDMul m (n - m) i r := fun r ↦ by
        rw [matDMul_apply]; split_ifs <;> positivity
      have hD_sum : ∑ r : Fin (m + (n - m) + 1), matDMul m (n - m) i r = 1 := by
        simpa [Matrix.mulVec, dotProduct] using congrFun (matDMul_mulVec_ones m (n - m)) i
      dsimp [mid]
      rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun r _ ↦ ?_).trans_eq
        (by rw [← Finset.sum_mul, hD_sum, one_mul]))
      rw [← mul_sub, abs_mul, abs_of_nonneg (hD_nn r)]
      exact mul_le_mul_of_nonneg_left (hp_pt (e.symm r)) (hD_nn r)
    have hpart2 : |mid - (((m + 1 : ℕ) : ℝ) * (m.choose i.1 : ℝ)) *
        ((1 / (n : ℝ)) * ∑ j ∈ Finset.range (n + 1), g ((j : ℝ) / (n : ℝ)))| ≤ B_D n := by
      let e2 : Fin (n + 1) ≃ Fin (m + (n - m) + 1) := finCongr (by omega)
      have hrange_eq : ∑ j ∈ Finset.range (n + 1), g ((j : ℝ) / (n : ℝ)) =
          ∑ r : Fin (m + (n - m) + 1), g ((r.1 : ℝ) / (n : ℝ)) := by
        rw [← Fin.sum_univ_eq_sum_range (fun j ↦ g ((j : ℝ) / (n : ℝ))) (n + 1), ← e2.sum_comp]
        rfl
      dsimp [mid]; rw [hrange_eq, Matrix.mulVec, dotProduct]
      have hsum_diff :
          (∑ r : Fin (m + (n - m) + 1), matDMul m (n - m) i r * F ((r.1 : ℝ) / (n : ℝ))) -
            ((m + 1 : ℕ) : ℝ) * (m.choose i.1 : ℝ) *
              (1 / (n : ℝ) * ∑ r : Fin (m + (n - m) + 1), g ((r.1 : ℝ) / (n : ℝ))) =
          (1 / (n : ℝ)) * ∑ r : Fin (m + (n - m) + 1),
            ((n : ℝ) * matDMul m (n - m) i r - ((m + 1 : ℕ) : ℝ) * (m.choose i.1 : ℝ) *
              (((r.1 : ℝ) / (n : ℝ)) ^ i.1 * (1 - (r.1 : ℝ) / (n : ℝ)) ^ (m - i.1))) *
              F ((r.1 : ℝ) / (n : ℝ)) := by
        simp_rw [Finset.mul_sum]; rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        dsimp [g]; field_simp [hnR.ne']
      rw [hsum_diff, abs_mul, abs_of_pos (by positivity)]
      set K_err := ((m + 1 : ℕ) : ℝ) * (m.choose i.1 : ℝ) *
        ((((i.1 * i.1 + (m - i.1) * (m - i.1) : ℕ) : ℝ) / (n : ℝ)) / D_M n + |1 - D_M n| / D_M n)
      have hK_pt : ∀ r : Fin (m + (n - m) + 1),
          |(n : ℝ) * matDMul m (n - m) i r - ((m + 1 : ℕ) : ℝ) * (m.choose i.1 : ℝ) *
            (((r.1 : ℝ) / (n : ℝ)) ^ i.1 * (1 - (r.1 : ℝ) / (n : ℝ)) ^ (m - i.1))| ≤ K_err := by
        intro r
        have hrn : r.1 ≤ n := by have := r.2; omega
        have hentry : (n : ℝ) * matDMul m (n - m) i r = ((m + 1 : ℕ) : ℝ) * (m.choose i.1 : ℝ) *
            (((((r.1.descFactorial i.1 : ℕ) : ℝ) / (n : ℝ) ^ i.1) *
              ((((n - r.1).descFactorial (m - i.1) : ℕ) : ℝ) / (n : ℝ) ^ (m - i.1))) / D_M n) := by
          rw [matDMul_apply, show m + (n - m) - r.1 = n - r.1 by omega,
            show (m + (n - m) + 1).choose (m + 1) = (n + 1).choose (m + 1) from
              congrArg (fun x ↦ (x + 1).choose (m + 1)) (Nat.add_sub_of_le hmn)]
          exact (matDMul_entry_mul_n_eq_descFactorial hmn (Nat.lt_succ_iff.mp i.2) hn_pos).trans
            (mul_div_assoc _ _ _)
        rw [hentry, ← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left
          (ratio_prod_descFactorial_bound i.1 (m - i.1) hrn hn_pos hDM_pos) (by positivity)
      have hK_nn : 0 ≤ K_err := (abs_nonneg _).trans (hK_pt ⟨0, by omega⟩)
      have hcard : ((Fintype.card (Fin (m + (n - m) + 1)) : ℕ) : ℝ) = (n : ℝ) + 1 := by
        rw [Fintype.card_fin, Nat.add_sub_of_le hmn, Nat.cast_add, Nat.cast_one]
      refine (mul_le_mul_of_nonneg_left
        ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum (g := fun _ ↦ K_err * M) fun r _ ↦ ?_))
        (by positivity)).trans_eq ?_
      · rw [abs_mul]
        refine mul_le_mul (hK_pt r) ?_ (abs_nonneg _) hK_nn
        rw [← Real.norm_eq_abs]
        exact hM _ ⟨by positivity,
          (div_le_one hnR).mpr (by have := r.2; exact_mod_cast (by omega : r.1 ≤ n))⟩
      · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
        dsimp [B_D, K_err]; ring
    exact (abs_sub_le _ mid _).trans (add_le_add hpart1 hpart2)
  dsimp only [g, F] at hriem
  rw [bernsteinBetaTransform_apply]
  simpa only [zero_add] using (hdiff.add hriem).congr (fun _ ↦ sub_add_cancel _ _)

/-- The Bernstein--Beta integral transform maps any nonzero nonnegative sequence $w$ to a strictly
positive sequence. -/
theorem bernsteinBetaTransform_pos_of_ne_zero {d m : ℕ} {w : Fin (d + 1) → ℝ}
    (hw0 : ∀ k, 0 ≤ w k) (hne : w ≠ 0) (i : Fin (m + 1)) :
    0 < bernsteinBetaTransform d m w i := by
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin (d + 1), 0 < w k₀ := by
    by_contra hnot; push Not at hnot
    exact hne (funext fun k ↦ le_antisymm (hnot k) (hw0 k))
  rw [bernsteinBetaTransform_apply]
  refine mul_pos (mul_pos (by positivity)
    (by exact_mod_cast Nat.choose_pos (Nat.lt_succ_iff.mp i.2))) ?_
  let g : ℝ → ℝ := fun t ↦ t ^ i.1 * (1 - t) ^ (m - i.1) * bernsteinEval d w t
  have hg_cont : Continuous g := by dsimp [g]; have := continuous_bernsteinEval d w; fun_prop
  refine intervalIntegral.integral_pos zero_lt_one hg_cont.continuousOn (fun t ht ↦ ?_) ?_
  · have ht0 : 0 ≤ t := ht.1.le
    have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have hF0 : 0 ≤ bernsteinEval d w t := Finset.sum_nonneg fun k _ ↦ by have := hw0 k; positivity
    dsimp [g]
    exact mul_nonneg (mul_nonneg (pow_nonneg ht0 _) (pow_nonneg ht1 _)) hF0
  · refine ⟨(1 : ℝ) / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [bernsteinEval_apply, hhalf]
    refine mul_pos (by positivity) (lt_of_lt_of_le ?_
      (Finset.single_le_sum (fun k _ ↦ ?_) (Finset.mem_univ k₀)))
    · have : (0 : ℝ) < (d.choose k₀.1 : ℝ) :=
        by exact_mod_cast Nat.choose_pos (Nat.lt_succ_iff.mp k₀.2)
      positivity
    · have := hw0 k; positivity

/-- The continuous Bernstein--Beta integral transform preserves `IsLCNIZFin`. -/
theorem isLCNIZFin_bernsteinBetaTransform {d m : ℕ} {w : Fin (d + 1) → ℝ}
    (hw : IsLCNIZFin w) : IsLCNIZFin (bernsteinBetaTransform d m w) := by
  by_cases hw_zero : w = 0
  · subst hw_zero
    have hzero : bernsteinBetaTransform d m 0 = 0 := by
      ext i; simp [bernsteinBetaTransform_apply, bernsteinEval_apply]
    rw [hzero]
    exact ⟨fun _ ↦ le_rfl, hasNoInternalZerosFin_const _ 0, isLogConcaveFin_const _ 0⟩
  · have hpos : ∀ i : Fin (m + 1), 0 < bernsteinBetaTransform d m w i :=
      bernsteinBetaTransform_pos_of_ne_zero hw.1 hw_zero
    refine ⟨fun i ↦ (hpos i).le, hasNoInternalZerosFin_of_pos hpos, fun k hk ↦ ?_⟩
    let v : ℕ → Fin (m + 1) → ℝ := fun n ↦
      if h : max (max d m) 1 ≤ n then
        let e : Fin (d + (n - d) + 1) ≃ Fin (m + (n - m) + 1) := finCongr (by omega)
        (matDMul m (n - m)).mulVec (fun r ↦ (matEMul d (n - d)).mulVec w (e.symm r))
      else 0
    have hv_tendsto : ∀ i : Fin (m + 1),
        Filter.Tendsto (fun n ↦ v n i) Filter.atTop (nhds (bernsteinBetaTransform d m w i)) :=
      fun i ↦ (discrete_transform_tendsto_bernsteinBetaTransform d m w i).congr fun n ↦ by
        dsimp [v]; split_ifs <;> rfl
    have hv_lc : ∀ᶠ n in Filter.atTop,
        v n ⟨k, by omega⟩ * v n ⟨k + 2, hk⟩ ≤ v n ⟨k + 1, by omega⟩ ^ 2 := by
      filter_upwards [Filter.eventually_ge_atTop (max (max d m) 1)] with n hn
      have hv_eq : v n =
          (let e : Fin (d + (n - d) + 1) ≃ Fin (m + (n - m) + 1) := finCongr (by omega);
          (matDMul m (n - m)).mulVec (fun r ↦ (matEMul d (n - d)).mulVec w (e.symm r))) := by
        dsimp only [v]; split_ifs with hcond <;> [rfl; exact absurd hn hcond]
      rw [hv_eq]
      let e : Fin (d + (n - d) + 1) ≃ Fin (m + (n - m) + 1) := finCongr (by omega)
      rcases hw.matEMul_mulVec (n - d) with ⟨he0, henoz, helc⟩
      have hreidx_lc : IsLCNIZFin (fun r : Fin (m + (n - m) + 1) ↦
          (matEMul d (n - d)).mulVec w (e.symm r)) :=
        ⟨fun r ↦ he0 (e.symm r), fun a b c hab hbc ha hc ↦
          henoz (Fin.le_iff_val_le_val.mpr (Fin.le_iff_val_le_val.mp hab))
            (Fin.le_iff_val_le_val.mpr (Fin.le_iff_val_le_val.mp hbc)) ha hc,
          fun r hr ↦ helc r (by omega)⟩
      exact hreidx_lc.matDMul_mulVec.2.2 k hk
    exact le_of_tendsto_of_tendsto
      ((hv_tendsto ⟨k, by omega⟩).mul (hv_tendsto ⟨k + 2, hk⟩))
      ((hv_tendsto ⟨k + 1, by omega⟩).pow 2) hv_lc

/-! ### 6. Beta integral and binomial kernel preservation -/

/-- Exact Beta integral for nonnegative integer exponents:
$\int_0^1 t^a (1 - t)^b\, dt = \frac{a!\, b!}{(a + b + 1)!}$. -/
theorem integral_pow_mul_one_sub_pow (a b : ℕ) :
    ∫ t in (0 : ℝ)..1, t ^ a * (1 - t) ^ b =
      ((a.factorial * b.factorial : ℕ) : ℝ) / (((a + b + 1).factorial : ℕ) : ℝ) := by
  induction b generalizing a with
  | zero =>
    have ha1 : ((a + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ ↦ x ^ (a + 1) / ((a + 1 : ℕ) : ℝ)) (t ^ a) t := fun t _ ↦ by
      convert (hasDerivAt_pow (a + 1) t).div_const ((a + 1 : ℕ) : ℝ) using 1
      simp only [Nat.add_sub_cancel]; field_simp [ha1]
    simp only [pow_zero, mul_one, Nat.add_zero, Nat.factorial_zero, Nat.factorial_succ]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_pow a).intervalIntegrable 0 1)]
    have ha_ne : ((a.factorial : ℕ) : ℝ) ≠ 0 := by positivity
    simp only [one_pow, zero_pow (Nat.succ_ne_zero a), zero_div, sub_zero]
    push_cast; field_simp [ha_ne, ha1]
  | succ b ih =>
    let u : ℝ → ℝ := fun x ↦ (1 - x) ^ (b + 1)
    let u' : ℝ → ℝ := fun x ↦ -(((b + 1 : ℕ) : ℝ) * (1 - x) ^ b)
    let v : ℝ → ℝ := fun x ↦ x ^ (a + 1) / ((a + 1 : ℕ) : ℝ)
    let v' : ℝ → ℝ := fun x ↦ x ^ a
    have ha1_ne : ((a + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hu : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt u (u' x) x := fun x _ ↦ by
      have hsub : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := by
        convert (hasDerivAt_id x).const_sub (1 : ℝ) using 1
        simp
      convert hsub.pow (b + 1) using 1; dsimp [u']; push_cast; ring
    have hv : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt v (v' x) x := fun x _ ↦ by
      convert (hasDerivAt_pow (a + 1) x).div_const ((a + 1 : ℕ) : ℝ) using 1
      dsimp [v']; field_simp [ha1_ne]
    have hu' : IntervalIntegrable u' MeasureTheory.volume 0 1 :=
      (by dsimp [u']; fun_prop : Continuous u').intervalIntegrable 0 1
    have hv' : IntervalIntegrable v' MeasureTheory.volume 0 1 :=
      (continuous_pow a).intervalIntegrable 0 1
    have heq_int : (∫ t in (0 : ℝ)..1, t ^ a * (1 - t) ^ (b + 1)) =
        ∫ x in (0 : ℝ)..1, u x * v' x :=
      intervalIntegral.integral_congr fun x _ ↦ by dsimp [u, v']; ring
    rw [heq_int, intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv']
    have hbdry : u 1 * v 1 - u 0 * v 0 = 0 := by
      dsimp [u, v]; simp [zero_pow (Nat.succ_ne_zero b), zero_pow (Nat.succ_ne_zero a)]
    have hfun : (fun x : ℝ ↦ u' x * v x) =
        fun x : ℝ ↦ (-(((b + 1 : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ))) * (x ^ (a + 1) * (1 - x) ^ b) := by
      ext x; dsimp [u', v]; ring
    rw [hbdry, zero_sub, hfun, intervalIntegral.integral_const_mul, neg_mul, neg_neg, ih (a + 1),
      show a + 1 + b + 1 = a + (b + 1) + 1 by omega, Nat.factorial_succ a, Nat.factorial_succ b]
    have hden_ne : (((a + (b + 1) + 1).factorial : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast; field_simp [ha1_ne, hden_ne]

/-- Representation of `(HMatrix d₁ d₂).mulVec w` as a positive scalar multiple of
`bernsteinBetaTransform d₁ d₂ (w ∘ Fin.rev)`. -/
theorem HMatrix_mulVec_eq_bernsteinBetaTransform (d₁ d₂ : ℕ) (w : Fin (d₁ + 1) → ℝ) :
    (HMatrix d₁ d₂).mulVec w =
      ((((d₁ + d₂ + 1).factorial : ℕ) : ℝ) /
        (((d₁.factorial * d₂.factorial : ℕ) : ℝ) * ((d₂ + 1 : ℕ) : ℝ))) •
        bernsteinBetaTransform d₁ d₂ (w ∘ Fin.rev) := by
  ext i
  rw [Pi.smul_apply, smul_eq_mul, bernsteinBetaTransform_apply, Matrix.mulVec, dotProduct]
  have hexpand : (∫ t in (0 : ℝ)..1, t ^ i.1 * (1 - t) ^ (d₂ - i.1) *
        bernsteinEval d₁ (w ∘ Fin.rev) t) =
      ∑ k : Fin (d₁ + 1), (d₁.choose k.1 : ℝ) * w k.rev *
        ∫ t in (0 : ℝ)..1, t ^ (i.1 + k.1) * (1 - t) ^ (d₂ - i.1 + (d₁ - k.1)) := by
    have hfun : (fun t : ℝ ↦ t ^ i.1 * (1 - t) ^ (d₂ - i.1) * bernsteinEval d₁ (w ∘ Fin.rev) t) =
        fun t : ℝ ↦ ∑ k : Fin (d₁ + 1), ((d₁.choose k.1 : ℝ) * w k.rev) *
          (t ^ (i.1 + k.1) * (1 - t) ^ (d₂ - i.1 + (d₁ - k.1))) := by
      ext t; rw [bernsteinEval_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by simp only [Function.comp_apply, pow_add]; ring
    rw [hfun, intervalIntegral.integral_finsetSum]
    · exact Finset.sum_congr rfl fun k _ ↦ intervalIntegral.integral_const_mul _ _
    · exact fun k _ ↦ (by fun_prop : Continuous _).intervalIntegrable 0 1
  rw [hexpand, Finset.mul_sum, Finset.mul_sum]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun j ↦ ?_
  have hj_rev : j.rev.1 = d₁ - j.1 := by rw [Fin.val_rev]; omega
  have hj_le : j.1 ≤ d₁ := Nat.lt_succ_iff.mp j.2
  have hi_le : i.1 ≤ d₂ := Nat.lt_succ_iff.mp i.2
  simp only [Fin.revPerm_apply, Fin.rev_rev]
  rw [show i.1 + j.rev.1 = d₁ + i.1 - j.1 by omega,
    show d₂ - i.1 + (d₁ - j.rev.1) = d₂ + j.1 - i.1 by omega,
    integral_pow_mul_one_sub_pow,
    show (d₁ + i.1 - j.1) + (d₂ + j.1 - i.1) + 1 = d₁ + d₂ + 1 by omega,
    HMatrix_apply, show d₁.choose j.rev.1 = d₁.choose j.1 by rw [hj_rev, Nat.choose_symm hj_le]]
  have hnat : (d₁ + i.1 - j.1).choose i.1 * (d₂ + j.1 - i.1).choose j.1 *
        (d₁.factorial * d₂.factorial) =
      d₂.choose i.1 * d₁.choose j.1 *
        ((d₁ + i.1 - j.1).factorial * (d₂ + j.1 - i.1).factorial) := by
    apply Nat.mul_right_cancel
      (Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos i.1) (Nat.factorial_pos (d₁ - j.1)))
        (Nat.mul_pos (Nat.factorial_pos j.1) (Nat.factorial_pos (d₂ - i.1))))
    have c1 : (d₁ + i.1 - j.1).choose i.1 * i.1.factorial * (d₁ - j.1).factorial =
        (d₁ + i.1 - j.1).factorial := by
      have := Nat.choose_mul_factorial_mul_factorial (by omega : i.1 ≤ d₁ + i.1 - j.1)
      rwa [show d₁ + i.1 - j.1 - i.1 = d₁ - j.1 by omega] at this
    have c2 : (d₂ + j.1 - i.1).choose j.1 * j.1.factorial * (d₂ - i.1).factorial =
        (d₂ + j.1 - i.1).factorial := by
      have := Nat.choose_mul_factorial_mul_factorial (by omega : j.1 ≤ d₂ + j.1 - i.1)
      rwa [show d₂ + j.1 - i.1 - j.1 = d₂ - i.1 by omega] at this
    have c3 := Nat.choose_mul_factorial_mul_factorial hi_le
    have c4 := Nat.choose_mul_factorial_mul_factorial hj_le
    calc (d₁ + i.1 - j.1).choose i.1 * (d₂ + j.1 - i.1).choose j.1 *
          (d₁.factorial * d₂.factorial) *
          ((i.1.factorial * (d₁ - j.1).factorial) * (j.1.factorial * (d₂ - i.1).factorial))
        = ((d₁ + i.1 - j.1).choose i.1 * i.1.factorial * (d₁ - j.1).factorial) *
            ((d₂ + j.1 - i.1).choose j.1 * j.1.factorial * (d₂ - i.1).factorial) *
            (d₁.factorial * d₂.factorial) := by ring
      _ = (d₁ + i.1 - j.1).factorial * (d₂ + j.1 - i.1).factorial *
            ((d₁.choose j.1 * j.1.factorial * (d₁ - j.1).factorial) *
              (d₂.choose i.1 * i.1.factorial * (d₂ - i.1).factorial)) := by
            rw [c1, c2, ← c3, ← c4]
      _ = d₂.choose i.1 * d₁.choose j.1 *
            ((d₁ + i.1 - j.1).factorial * (d₂ + j.1 - i.1).factorial) *
            ((i.1.factorial * (d₁ - j.1).factorial) *
              (j.1.factorial * (d₂ - i.1).factorial)) := by ring
  have hd_fac_ne : (((d₁.factorial * d₂.factorial : ℕ) : ℝ)) ≠ 0 := by positivity
  have hd2_ne : ((d₂ + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have htot_ne : (((d₁ + d₂ + 1).factorial : ℕ) : ℝ) ≠ 0 := by positivity
  have hnatR : (((d₁ + i.1 - j.1).choose i.1 : ℕ) : ℝ) *
        (((d₂ + j.1 - i.1).choose j.1 : ℕ) : ℝ) * (((d₁.factorial * d₂.factorial : ℕ) : ℝ)) =
      (d₂.choose i.1 : ℝ) * (d₁.choose j.1 : ℝ) *
        ((((d₁ + i.1 - j.1).factorial * (d₂ + j.1 - i.1).factorial : ℕ) : ℝ)) := by
    exact_mod_cast hnat
  field_simp [hd_fac_ne, hd2_ne, htot_ne]
  linear_combination w j * hnatR

/-- The binomial kernel matrix `HMatrix d₁ d₂` preserves `IsLCNIZFin`. -/
theorem HMatrix_mulVec_isLCNIZFin {d₁ d₂ : ℕ} {w : Fin (d₁ + 1) → ℝ} (hw : IsLCNIZFin w) :
    IsLCNIZFin ((HMatrix d₁ d₂).mulVec w) := by
  rw [HMatrix_mulVec_eq_bernsteinBetaTransform]
  set c : ℝ := (((d₁ + d₂ + 1).factorial : ℕ) : ℝ) /
    (((d₁.factorial * d₂.factorial : ℕ) : ℝ) * ((d₂ + 1 : ℕ) : ℝ))
  have hc_pos : 0 < c := by dsimp [c]; positivity
  rcases isLCNIZFin_bernsteinBetaTransform (isLCNIZFin_comp_rev_iff.mpr hw) with
    ⟨hu0, hunoz, hulc⟩
  refine ⟨fun i ↦ mul_nonneg hc_pos.le (hu0 i), fun i j k hij hjk hi hk ↦ ?_,
    hulc.const_mul (sq_nonneg c)⟩
  rw [Pi.smul_apply, smul_eq_mul, mul_pos_iff_of_pos_left hc_pos] at hi hk ⊢
  exact hunoz hij hjk hi hk

/-- The transpose binomial kernel matrix `(HMatrix d₁ d₂)ᵀ` preserves `IsLCNIZFin`. -/
theorem HMatrix_transpose_mulVec_isLCNIZFin {d₁ d₂ : ℕ} {w : Fin (d₂ + 1) → ℝ}
    (hw : IsLCNIZFin w) : IsLCNIZFin ((HMatrix d₁ d₂)ᵀ.mulVec w) := by
  rw [HMatrix_transpose]; exact HMatrix_mulVec_isLCNIZFin hw

/-- `HMatrix d₁ d₂` maps any nonzero nonnegative vector to a strictly positive vector. -/
theorem HMatrix_mulVec_pos_of_ne_zero {d₁ d₂ : ℕ} {w : Fin (d₁ + 1) → ℝ}
    (hw0 : ∀ j, 0 ≤ w j) (hne : w ≠ 0) (i : Fin (d₂ + 1)) :
    0 < (HMatrix d₁ d₂).mulVec w i := by
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin (d₁ + 1), 0 < w j₀ := by
    by_contra hnot; push Not at hnot
    exact hne (funext fun j ↦ le_antisymm (hnot j) (hw0 j))
  rw [Matrix.mulVec, dotProduct]
  exact lt_of_lt_of_le (mul_pos (HMatrix_pos d₁ d₂ i j₀) hj₀)
    (Finset.single_le_sum (fun j _ ↦ mul_nonneg (HMatrix_pos d₁ d₂ i j).le (hw0 j))
      (Finset.mem_univ j₀))

/-- `(HMatrix d₁ d₂)ᵀ` maps any nonzero nonnegative vector to a strictly positive vector. -/
theorem HMatrix_transpose_mulVec_pos_of_ne_zero {d₁ d₂ : ℕ} {w : Fin (d₂ + 1) → ℝ}
    (hw0 : ∀ i, 0 ≤ w i) (hne : w ≠ 0) (j : Fin (d₁ + 1)) :
    0 < (HMatrix d₁ d₂)ᵀ.mulVec w j := by
  rw [HMatrix_transpose]; exact HMatrix_mulVec_pos_of_ne_zero hw0 hne j
end Papers.arxiv_2609_11589
