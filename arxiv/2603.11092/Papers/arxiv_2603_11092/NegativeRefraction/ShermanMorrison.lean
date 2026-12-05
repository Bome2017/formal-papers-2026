module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Haokun Sui, Feida Jiang, "Far field refraction problem with loss of energy in negative
refractive index material", arXiv:2603.11092 (v1), https://arxiv.org/abs/2603.11092v1.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Sherman–Morrison Rank-One Identities and Jacobian Algebra for Negative Refraction

This module formalizes the finite-dimensional matrix, determinant, and vector algebra identities
used in the Monge–Ampère-type Jacobian derivation of the far-field refraction problem in negative
refractive index materials.

## Main declarations

* **Rank-one outer product algebra and Sherman–Morrison identities**:
  `Papers.arxiv_2603_11092.vecMulVec_mulVec`,
  `Papers.arxiv_2603_11092.vecMulVec_mul_vecMulVec`,
  `Papers.arxiv_2603_11092.det_one_add_vecMulVec`,
  `Papers.arxiv_2603_11092.det_one_sub_vecMulVec`,
  `Papers.arxiv_2603_11092.shermanMorrison_one_add_mul_left`,
  `Papers.arxiv_2603_11092.shermanMorrison_one_add_mul_right`,
  `Papers.arxiv_2603_11092.shermanMorrison_smul_one_add_mul_left`,
  `Papers.arxiv_2603_11092.shermanMorrison_smul_one_add_mul_right`.
* **Border-column determinant identity**:
  `Papers.arxiv_2603_11092.det_border_col_eq`.
* **Normal vector and radicand positivity algebra**:
  `Papers.arxiv_2603_11092.tangent_normal_solve`,
  `Papers.arxiv_2603_11092.spherePoint_dot_normal`,
  `Papers.arxiv_2603_11092.tangent_normal_sq_norm`,
  `Papers.arxiv_2603_11092.normalRadicand_pos`,
  `Papers.arxiv_2603_11092.normal_last_sq_eq`,
  `Papers.arxiv_2603_11092.normal_last_abs_eq`.
* **Refractor Jacobian matrix `C`, its inverse `C⁻¹`, and `det C`**:
  `Papers.arxiv_2603_11092.refractorMatC`, `Papers.arxiv_2603_11092.refractorMatC_def`,
  `Papers.arxiv_2603_11092.refractorMatN`, `Papers.arxiv_2603_11092.refractorMatN_def`,
  `Papers.arxiv_2603_11092.refractorMatCInv`,
  `Papers.arxiv_2603_11092.refractorMatCInv_def`,
  `Papers.arxiv_2603_11092.refractorMatC_eq_mul`,
  `Papers.arxiv_2603_11092.refractorMatC_mul_inv`,
  `Papers.arxiv_2603_11092.refractorMatCInv_mul`,
  `Papers.arxiv_2603_11092.det_refractorMatN`,
  `Papers.arxiv_2603_11092.det_refractorMatC`,
  `Papers.arxiv_2603_11092.det_refractorMatCInv`,
  `Papers.arxiv_2603_11092.refractorMatCInv_eq_expanded`,
  `Papers.arxiv_2603_11092.det_inv_smul_refractorMatC_add_mul`.

## Source correspondence

Formalizes the algebraic and matrix identities of `arXiv:2603.11092v1`, Section 5
(`\label{Section 5}` / `\label{thm5.1}`):
* `(5.2)`: `Papers.arxiv_2603_11092.det_border_col_eq`.
* `(5.8)`–`(5.12)`: `Papers.arxiv_2603_11092.tangent_normal_solve`,
  `Papers.arxiv_2603_11092.spherePoint_dot_normal`,
  `Papers.arxiv_2603_11092.tangent_normal_sq_norm`,
  `Papers.arxiv_2603_11092.normalRadicand_pos`,
  `Papers.arxiv_2603_11092.normal_last_sq_eq`,
  `Papers.arxiv_2603_11092.normal_last_abs_eq`.
* `(5.24)`–`(5.29)`: `Papers.arxiv_2603_11092.refractorMatC`,
  `Papers.arxiv_2603_11092.refractorMatN`, `Papers.arxiv_2603_11092.refractorMatCInv`,
  `Papers.arxiv_2603_11092.refractorMatC_eq_mul`,
  `Papers.arxiv_2603_11092.refractorMatC_mul_inv`,
  `Papers.arxiv_2603_11092.refractorMatCInv_mul`,
  `Papers.arxiv_2603_11092.det_refractorMatN`,
  `Papers.arxiv_2603_11092.det_refractorMatC`,
  `Papers.arxiv_2603_11092.det_refractorMatCInv`,
  `Papers.arxiv_2603_11092.refractorMatCInv_eq_expanded`,
  `Papers.arxiv_2603_11092.det_inv_smul_refractorMatC_add_mul`.

## Source notes

None in the formalized identities. In `arXiv:2603.11092v1`, `(5.13)` prints
`(-Dρ + ρ + Dρ · x) x` in place of `(ρ + Dρ · x) x - Dρ`, and the unnumbered display before
`(5.25)` omits the `⁻¹` exponent on `(I + M₂⁻¹ M₁)` (immediately restored in the definition of
`N` and `(5.25)`).
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2603_11092

/-! ### 1. Rank-One Algebra and Sherman–Morrison Identities -/

section RankOneSemiring

variable {R ι : Type*} [CommSemiring R] [Fintype ι]

/-- Action of a rank-one matrix `Matrix.vecMulVec u v` on a vector `w` over a commutative
semiring: `(Matrix.vecMulVec u v) *ᵥ w = (v ⬝ᵥ w) • u`. -/
theorem vecMulVec_mulVec (u v w : ι → R) :
    Matrix.vecMulVec u v *ᵥ w = (v ⬝ᵥ w) • u := by
  rw [Matrix.vecMulVec_mulVec, op_smul_eq_smul]

/-- Product of two rank-one matrices over a commutative semiring:
`(Matrix.vecMulVec a b) * (Matrix.vecMulVec c d) = (b ⬝ᵥ c) • Matrix.vecMulVec a d`. -/
theorem vecMulVec_mul_vecMulVec (a b c d : ι → R) :
    Matrix.vecMulVec a b * Matrix.vecMulVec c d = (b ⬝ᵥ c) • Matrix.vecMulVec a d := by
  rw [Matrix.vecMulVec_mul_vecMulVec, Matrix.vecMulVec_smul]

end RankOneSemiring

section RankOneRing

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

/-- Determinant of a rank-one perturbation of the identity matrix:
`(1 + Matrix.vecMulVec u v).det = 1 + v ⬝ᵥ u`. -/
theorem det_one_add_vecMulVec (u v : ι → R) :
    (1 + Matrix.vecMulVec u v).det = 1 + v ⬝ᵥ u := by
  rw [Matrix.vecMulVec_eq Unit, Matrix.det_one_add_replicateCol_mul_replicateRow]

/-- Determinant of a subtracted rank-one perturbation of the identity matrix:
`(1 - Matrix.vecMulVec u v).det = 1 - v ⬝ᵥ u`. -/
theorem det_one_sub_vecMulVec (u v : ι → R) :
    (1 - Matrix.vecMulVec u v).det = 1 - v ⬝ᵥ u := by
  rw [sub_eq_add_neg, ← Matrix.neg_vecMulVec, det_one_add_vecMulVec, dotProduct_neg,
    ← sub_eq_add_neg]

private lemma one_add_smul_vecMulVec_mul (a b : R) (u v : ι → R) :
    (1 + a • Matrix.vecMulVec u v) * (1 + b • Matrix.vecMulVec u v) =
      1 + (a + b + a * b * (v ⬝ᵥ u)) • Matrix.vecMulVec u v := by
  rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul,
    Matrix.mul_smul, vecMulVec_mul_vecMulVec, smul_smul, smul_smul]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

end RankOneRing

section ShermanMorrison

private lemma smul_one_add_vecMulVec_eq {K ι : Type*} [Field K] [DecidableEq ι]
    {ρ : K} (hρ : ρ ≠ 0) (u v : ι → K) :
    ρ • (1 : Matrix ι ι K) + Matrix.vecMulVec u v =
      ρ • (1 + Matrix.vecMulVec (ρ⁻¹ • u) v) := by
  rw [smul_add, Matrix.smul_vecMulVec, smul_smul, mul_inv_cancel₀ hρ, one_smul]

private lemma one_add_dot_inv_smul_ne_zero {K ι : Type*} [Field K] [Fintype ι]
    {ρ : K} (u v : ι → K) (hρ : ρ ≠ 0) (h : ρ + v ⬝ᵥ u ≠ 0) :
    1 + v ⬝ᵥ (ρ⁻¹ • u) ≠ 0 := by
  rw [dotProduct_smul, smul_eq_mul]
  have h1 : 1 + ρ⁻¹ * (v ⬝ᵥ u) = ρ⁻¹ * (ρ + v ⬝ᵥ u) := by
    rw [mul_add, inv_mul_cancel₀ hρ]
  rw [h1]
  exact mul_ne_zero (inv_ne_zero hρ) h

private lemma inv_one_add_dot_inv_smul {K ι : Type*} [Field K] [Fintype ι]
    {ρ : K} (u v : ι → K) (hρ : ρ ≠ 0) :
    (1 + v ⬝ᵥ (ρ⁻¹ • u))⁻¹ • Matrix.vecMulVec (ρ⁻¹ • u) v =
      (ρ + v ⬝ᵥ u)⁻¹ • Matrix.vecMulVec u v := by
  rw [dotProduct_smul, smul_eq_mul, Matrix.smul_vecMulVec, smul_smul]
  have h1 : 1 + ρ⁻¹ * (v ⬝ᵥ u) = ρ⁻¹ * (ρ + v ⬝ᵥ u) := by
    rw [mul_add, inv_mul_cancel₀ hρ]
  rw [h1, mul_inv, inv_inv, mul_comm ρ, mul_assoc, mul_inv_cancel₀ hρ, mul_one]

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

/-- Right-inverse Sherman–Morrison product for `1 + Matrix.vecMulVec u v`:
if `1 + v ⬝ᵥ u ≠ 0`, then
`(1 + Matrix.vecMulVec u v) * (1 - (1 + v ⬝ᵥ u)⁻¹ • Matrix.vecMulVec u v) = 1`. -/
theorem shermanMorrison_one_add_mul_left {u v : ι → K} (h : 1 + v ⬝ᵥ u ≠ 0) :
    (1 + Matrix.vecMulVec u v) * (1 - (1 + v ⬝ᵥ u)⁻¹ • Matrix.vecMulVec u v) = 1 := by
  have hmul := one_add_smul_vecMulVec_mul (1 : K) (-(1 + v ⬝ᵥ u)⁻¹) u v
  simp only [one_smul, neg_smul, ← sub_eq_add_neg] at hmul
  have hc : (1 : K) - (1 + v ⬝ᵥ u)⁻¹ + 1 * -(1 + v ⬝ᵥ u)⁻¹ * (v ⬝ᵥ u) = 0 := by
    have hfac : (1 : K) - (1 + v ⬝ᵥ u)⁻¹ + 1 * -(1 + v ⬝ᵥ u)⁻¹ * (v ⬝ᵥ u) =
        1 - (1 + v ⬝ᵥ u)⁻¹ * (1 + v ⬝ᵥ u) := by ring
    rw [hfac, inv_mul_cancel₀ h, sub_self]
  rw [hmul, hc, zero_smul, add_zero]

/-- Left-inverse Sherman–Morrison product for `1 + Matrix.vecMulVec u v`:
if `1 + v ⬝ᵥ u ≠ 0`, then
`(1 - (1 + v ⬝ᵥ u)⁻¹ • Matrix.vecMulVec u v) * (1 + Matrix.vecMulVec u v) = 1`. -/
theorem shermanMorrison_one_add_mul_right {u v : ι → K} (h : 1 + v ⬝ᵥ u ≠ 0) :
    (1 - (1 + v ⬝ᵥ u)⁻¹ • Matrix.vecMulVec u v) * (1 + Matrix.vecMulVec u v) = 1 := by
  have hmul := one_add_smul_vecMulVec_mul (-(1 + v ⬝ᵥ u)⁻¹) (1 : K) u v
  simp only [one_smul, neg_smul, ← sub_eq_add_neg] at hmul
  have hc : -(1 + v ⬝ᵥ u)⁻¹ + 1 + -(1 + v ⬝ᵥ u)⁻¹ * 1 * (v ⬝ᵥ u) = 0 := by
    have hfac : -(1 + v ⬝ᵥ u)⁻¹ + 1 + -(1 + v ⬝ᵥ u)⁻¹ * 1 * (v ⬝ᵥ u) =
        1 - (1 + v ⬝ᵥ u)⁻¹ * (1 + v ⬝ᵥ u) := by ring
    rw [hfac, inv_mul_cancel₀ h, sub_self]
  rw [hmul, hc, zero_smul, add_zero]

/-- Right-inverse Sherman–Morrison product for `ρ • 1 + Matrix.vecMulVec u v`:
if `ρ ≠ 0` and `ρ + v ⬝ᵥ u ≠ 0`, then
`(ρ • 1 + Matrix.vecMulVec u v) * (ρ⁻¹ • (1 - (ρ + v ⬝ᵥ u)⁻¹ • Matrix.vecMulVec u v)) = 1`. -/
theorem shermanMorrison_smul_one_add_mul_left {ρ : K} {u v : ι → K}
    (hρ : ρ ≠ 0) (h : ρ + v ⬝ᵥ u ≠ 0) :
    (ρ • (1 : Matrix ι ι K) + Matrix.vecMulVec u v) *
      (ρ⁻¹ • (1 - (ρ + v ⬝ᵥ u)⁻¹ • Matrix.vecMulVec u v)) = 1 := by
  rw [smul_one_add_vecMulVec_eq hρ, ← inv_one_add_dot_inv_smul u v hρ,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hρ, one_smul]
  exact shermanMorrison_one_add_mul_left (one_add_dot_inv_smul_ne_zero u v hρ h)

/-- Left-inverse Sherman–Morrison product for `ρ • 1 + Matrix.vecMulVec u v`:
if `ρ ≠ 0` and `ρ + v ⬝ᵥ u ≠ 0`, then
`(ρ⁻¹ • (1 - (ρ + v ⬝ᵥ u)⁻¹ • Matrix.vecMulVec u v)) * (ρ • 1 + Matrix.vecMulVec u v) = 1`. -/
theorem shermanMorrison_smul_one_add_mul_right {ρ : K} {u v : ι → K}
    (hρ : ρ ≠ 0) (h : ρ + v ⬝ᵥ u ≠ 0) :
    (ρ⁻¹ • (1 - (ρ + v ⬝ᵥ u)⁻¹ • Matrix.vecMulVec u v)) *
      (ρ • (1 : Matrix ι ι K) + Matrix.vecMulVec u v) = 1 := by
  rw [smul_one_add_vecMulVec_eq hρ, ← inv_one_add_dot_inv_smul u v hρ,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hρ, one_smul]
  exact shermanMorrison_one_add_mul_right (one_add_dot_inv_smul_ne_zero u v hρ h)

end ShermanMorrison

/-! ### 2. Border-Column Determinant Identity -/

section BorderDeterminant

/-- Determinant of an `(m + 1) × (m + 1)` matrix whose last column is a unit vector `y`
orthogonal to the remaining columns:
`M.det = (y (Fin.last m))⁻¹ * (M.submatrix Fin.castSucc Fin.castSucc).det`. -/
theorem det_border_col_eq {m : ℕ} {y : Fin (m + 1) → ℝ}
    {M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hyLast : y (Fin.last m) ≠ 0) (hyNorm : y ⬝ᵥ y = 1)
    (hOrtho : ∀ j : Fin m, (∑ i : Fin (m + 1), y i * M i (Fin.castSucc j)) = 0)
    (hCol : ∀ i : Fin (m + 1), M i (Fin.last m) = y i) :
    M.det = (y (Fin.last m))⁻¹ * (M.submatrix Fin.castSucc Fin.castSucc).det := by
  let L : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    Matrix.of fun i j ↦ if i = Fin.last m then y j else if i = j then 1 else 0
  have hLTri : L.IsLowerTriangular := by
    intro i j hij
    have hij' : i < j := hij
    have hi : i ≠ Fin.last m := ne_of_lt (lt_of_lt_of_le hij' (Fin.le_last j))
    simp [L, hi, hij'.ne]
  have hLDet : L.det = y (Fin.last m) := by
    rw [Matrix.det_of_isLowerTriangular L hLTri, Fin.prod_univ_castSucc]
    simp [L, Fin.castSucc_ne_last]
  have hLM_cast :
      ∀ (i : Fin m) (j : Fin (m + 1)), (L * M) (Fin.castSucc i) j = M (Fin.castSucc i) j := by
    intro i j
    simp [L, Matrix.mul_apply, Fin.castSucc_ne_last, eq_comm]
  have hLM_last_cast : ∀ j : Fin m, (L * M) (Fin.last m) (Fin.castSucc j) = 0 := by
    intro j
    simpa [L, Matrix.mul_apply] using hOrtho j
  have hLM_last_last : (L * M) (Fin.last m) (Fin.last m) = 1 := by
    have hsum : (∑ k : Fin (m + 1), y k * M k (Fin.last m)) = y ⬝ᵥ y := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hCol k]
    simpa [L, Matrix.mul_apply] using hsum.trans hyNorm
  have hLMDet : (L * M).det = (M.submatrix Fin.castSucc Fin.castSucc).det := by
    rw [Matrix.det_succ_row (L * M) (Fin.last m), Fin.sum_univ_castSucc]
    have hzero : ∑ j : Fin m, (-1 : ℝ) ^ ((Fin.last m : ℕ) + (Fin.castSucc j : ℕ)) *
        (L * M) (Fin.last m) (Fin.castSucc j) *
        ((L * M).submatrix (Fin.succAbove (Fin.last m)) (Fin.succAbove (Fin.castSucc j))).det =
        0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [hLM_last_cast j, mul_zero, zero_mul]
    rw [hzero, zero_add, hLM_last_last, mul_one, Fin.succAbove_last]
    have hpow : (-1 : ℝ) ^ ((Fin.last m : ℕ) + (Fin.last m : ℕ)) = 1 := by
      rw [← two_mul, pow_mul, neg_one_sq, one_pow]
    have hsub :
        (L * M).submatrix Fin.castSucc Fin.castSucc = M.submatrix Fin.castSucc Fin.castSucc := by
      ext i j
      exact hLM_cast i (Fin.castSucc j)
    rw [hpow, one_mul, hsub]
  have hmul : y (Fin.last m) * M.det = (M.submatrix Fin.castSucc Fin.castSucc).det := by
    rw [← hLDet, ← Matrix.det_mul, hLMDet]
  exact (eq_inv_mul_iff_mul_eq₀ hyLast).mpr hmul

end BorderDeterminant

/-! ### 3. Normal Vector Algebra -/

section NormalAlgebra

/-- Solves the tangential normal equation `(ρ • 1 + vecMulVec p x) *ᵥ ν' = ...` for the
tangential component `ν'` when `x ⬝ᵥ x < 1`, `ρ ≠ 0`, and `ρ + p ⬝ᵥ x ≠ 0`. -/
theorem tangent_normal_solve {ι : Type*} [Fintype ι] [DecidableEq ι]
    {x p : ι → ℝ} {ρ νn : ℝ} {ν' : ι → ℝ}
    (hx : x ⬝ᵥ x < 1) (hρ : ρ ≠ 0) (hden : ρ + p ⬝ᵥ x ≠ 0)
    (heq : (ρ • (1 : Matrix ι ι ℝ) + Matrix.vecMulVec p x) *ᵥ ν' =
      νn • ((ρ / Real.sqrt (1 - x ⬝ᵥ x)) • x - Real.sqrt (1 - x ⬝ᵥ x) • p)) :
    ν' = (νn / Real.sqrt (1 - x ⬝ᵥ x)) • (x - (ρ + p ⬝ᵥ x)⁻¹ • p) := by
  have hden' : ρ + x ⬝ᵥ p ≠ 0 := by rwa [dotProduct_comm]
  have hpos : 0 < 1 - x ⬝ᵥ x := sub_pos.mpr hx
  have hs_ne : Real.sqrt (1 - x ⬝ᵥ x) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hsq : Real.sqrt (1 - x ⬝ᵥ x) ^ 2 = 1 - x ⬝ᵥ x := Real.sq_sqrt hpos.le
  set A : Matrix ι ι ℝ := ρ • (1 : Matrix ι ι ℝ) + Matrix.vecMulVec p x
  set B : Matrix ι ι ℝ := ρ⁻¹ • ((1 : Matrix ι ι ℝ) - (ρ + x ⬝ᵥ p)⁻¹ • Matrix.vecMulVec p x)
  have hBA : B * A = 1 := shermanMorrison_smul_one_add_mul_right hρ hden'
  have hν : ν' = B *ᵥ (A *ᵥ ν') := by
    rw [Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec]
  rw [hν, heq]
  simp only [B, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
    vecMulVec_mulVec, Matrix.mulVec_smul]
  rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    dotProduct_comm x p]
  ext i
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  rw [dotProduct_comm p x]
  field_simp [hρ, hden', hs_ne]
  rw [hsq]
  ring

variable {ι : Type*} [Fintype ι]

/-- Dot product pairing `X · ν` between the sphere point `X = (x, √(1 - x ⬝ᵥ x))` and the
unit normal `(ν', νn)`:
`x ⬝ᵥ ν' + √(1 - x ⬝ᵥ x) * νn = (νn / √(1 - x ⬝ᵥ x)) * (ρ / (ρ + p ⬝ᵥ x))`. -/
theorem spherePoint_dot_normal {x p : ι → ℝ} {ρ νn : ℝ} {ν' : ι → ℝ}
    (hx : x ⬝ᵥ x < 1) (hden : ρ + p ⬝ᵥ x ≠ 0)
    (hν' : ν' = (νn / Real.sqrt (1 - x ⬝ᵥ x)) • (x - (ρ + p ⬝ᵥ x)⁻¹ • p)) :
    x ⬝ᵥ ν' + Real.sqrt (1 - x ⬝ᵥ x) * νn =
      (νn / Real.sqrt (1 - x ⬝ᵥ x)) * (ρ / (ρ + p ⬝ᵥ x)) := by
  have hpos : 0 < 1 - x ⬝ᵥ x := sub_pos.mpr hx
  have hs_ne : Real.sqrt (1 - x ⬝ᵥ x) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hsq : Real.sqrt (1 - x ⬝ᵥ x) ^ 2 = 1 - x ⬝ᵥ x := Real.sq_sqrt hpos.le
  rw [hν', dotProduct_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    dotProduct_comm x p]
  field_simp [hs_ne, hden]
  rw [hsq]
  ring

/-- Squared norm identity for the normal vector `(ν', νn)`:
`ν' ⬝ᵥ ν' + νn ^ 2 =
((ρ ^ 2 - (x ⬝ᵥ p) ^ 2 + p ⬝ᵥ p) / ((1 - x ⬝ᵥ x) * (ρ + p ⬝ᵥ x) ^ 2)) * νn ^ 2`. -/
theorem tangent_normal_sq_norm {x p : ι → ℝ} {ρ νn : ℝ} {ν' : ι → ℝ}
    (hx : x ⬝ᵥ x < 1) (hden : ρ + p ⬝ᵥ x ≠ 0)
    (hν' : ν' = (νn / Real.sqrt (1 - x ⬝ᵥ x)) • (x - (ρ + p ⬝ᵥ x)⁻¹ • p)) :
    ν' ⬝ᵥ ν' + νn ^ 2 =
      ((ρ ^ 2 - (x ⬝ᵥ p) ^ 2 + p ⬝ᵥ p) / ((1 - x ⬝ᵥ x) * (ρ + p ⬝ᵥ x) ^ 2)) * νn ^ 2 := by
  have hpos : 0 < 1 - x ⬝ᵥ x := sub_pos.mpr hx
  have h1x_ne : 1 - x ⬝ᵥ x ≠ 0 := ne_of_gt hpos
  have hs_ne : Real.sqrt (1 - x ⬝ᵥ x) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hsq : Real.sqrt (1 - x ⬝ᵥ x) ^ 2 = 1 - x ⬝ᵥ x := Real.sq_sqrt hpos.le
  have hden' : ρ + x ⬝ᵥ p ≠ 0 := by rwa [dotProduct_comm]
  rw [hν']
  simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul, sub_dotProduct, dotProduct_sub]
  rw [dotProduct_comm p x]
  field_simp [h1x_ne, hs_ne, hden']
  rw [hsq]
  ring

/-- Positivity of the normal-normalization radicand `ρ ^ 2 - (x ⬝ᵥ p) ^ 2 + p ⬝ᵥ p` when
`x ⬝ᵥ x < 1` and `ρ ≠ 0`, proved via Cauchy–Schwarz. -/
theorem normalRadicand_pos {x : ι → ℝ} (p : ι → ℝ) {ρ : ℝ}
    (hx : x ⬝ᵥ x < 1) (hρ : ρ ≠ 0) :
    0 < ρ ^ 2 - (x ⬝ᵥ p) ^ 2 + p ⬝ᵥ p := by
  have hcs : (x ⬝ᵥ p) ^ 2 ≤ (x ⬝ᵥ x) * (p ⬝ᵥ p) := by
    simpa only [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x p
  have hpp : 0 ≤ p ⬝ᵥ p := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (p i)
  have hxx_pp : (x ⬝ᵥ x) * (p ⬝ᵥ p) ≤ p ⬝ᵥ p := mul_le_of_le_one_left hpp hx.le
  have hdiff : 0 ≤ p ⬝ᵥ p - (x ⬝ᵥ p) ^ 2 := sub_nonneg.mpr (hcs.trans hxx_pp)
  have hρ2 : 0 < ρ ^ 2 := sq_pos_of_ne_zero hρ
  linarith

/-- Squared last component `νn ^ 2` of the unit normal `(ν', νn)`. -/
theorem normal_last_sq_eq {x p : ι → ℝ} {ρ νn : ℝ} {ν' : ι → ℝ}
    (hx : x ⬝ᵥ x < 1) (hρ : ρ ≠ 0) (hden : ρ + p ⬝ᵥ x ≠ 0)
    (hν' : ν' = (νn / Real.sqrt (1 - x ⬝ᵥ x)) • (x - (ρ + p ⬝ᵥ x)⁻¹ • p))
    (hunit : ν' ⬝ᵥ ν' + νn ^ 2 = 1) :
    νn ^ 2 = (1 - x ⬝ᵥ x) * (ρ + p ⬝ᵥ x) ^ 2 / (ρ ^ 2 - (x ⬝ᵥ p) ^ 2 + p ⬝ᵥ p) := by
  have hsq := tangent_normal_sq_norm hx hden hν'
  rw [hunit] at hsq
  have hrad : ρ ^ 2 - (x ⬝ᵥ p) ^ 2 + p ⬝ᵥ p ≠ 0 := ne_of_gt (normalRadicand_pos p hx hρ)
  have h1x : 1 - x ⬝ᵥ x ≠ 0 := ne_of_gt (sub_pos.mpr hx)
  field_simp [hrad, h1x, hden] at hsq ⊢
  linarith

/-- Magnitude `|νn|` of the last component of the unit normal `(ν', νn)`. -/
theorem normal_last_abs_eq {x p : ι → ℝ} {ρ νn : ℝ} {ν' : ι → ℝ}
    (hx : x ⬝ᵥ x < 1) (hρ : ρ ≠ 0) (hden : ρ + p ⬝ᵥ x ≠ 0)
    (hν' : ν' = (νn / Real.sqrt (1 - x ⬝ᵥ x)) • (x - (ρ + p ⬝ᵥ x)⁻¹ • p))
    (hunit : ν' ⬝ᵥ ν' + νn ^ 2 = 1) :
    |νn| = |ρ + p ⬝ᵥ x| * Real.sqrt ((1 - x ⬝ᵥ x) / (ρ ^ 2 - (x ⬝ᵥ p) ^ 2 + p ⬝ᵥ p)) := by
  have hsq := normal_last_sq_eq hx hρ hden hν' hunit
  have hrad_nonneg : 0 ≤ ρ ^ 2 - (x ⬝ᵥ p) ^ 2 + p ⬝ᵥ p := (normalRadicand_pos p hx hρ).le
  have h1x_nonneg : 0 ≤ 1 - x ⬝ᵥ x := (sub_pos.mpr hx).le
  rw [← Real.sqrt_sq_eq_abs, hsq, mul_div_right_comm, mul_comm ((1 - x ⬝ᵥ x) / _),
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

end NormalAlgebra

/-! ### 4. Refractor Jacobian Matrix `C`, Inverse `C⁻¹`, and Determinant `det C` -/

section RefractorMatrices

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The matrix `C` appearing in the Monge–Ampère-type refractor Jacobian decomposition
`Dy = κ⁻¹ • (B + C * D²ρ)`. -/
def refractorMatC (x p dph : ι → ℝ) (ρ h : ℝ) : Matrix ι ι ℝ :=
  Matrix.vecMulVec ((-(ρ + p ⬝ᵥ x)) • x + p) dph + h • (1 - Matrix.vecMulVec x x)

/-- Definitional equation for `refractorMatC`. -/
theorem refractorMatC_def (x p dph : ι → ℝ) (ρ h : ℝ) :
    refractorMatC x p dph ρ h =
      Matrix.vecMulVec ((-(ρ + p ⬝ᵥ x)) • x + p) dph + h • (1 - Matrix.vecMulVec x x) :=
  rfl

/-- The Sherman–Morrison inverse factor `N = (1 + M₂⁻¹ M₁)⁻¹` of the refractor matrix `C`. -/
noncomputable def refractorMatN (x p dph : ι → ℝ) (ρ h : ℝ) : Matrix ι ι ℝ :=
  1 + (1 - h⁻¹ * ((ρ / (1 - x ⬝ᵥ x)) • x - p) ⬝ᵥ dph)⁻¹ •
    Matrix.vecMulVec (h⁻¹ • ((ρ / (1 - x ⬝ᵥ x)) • x - p)) dph

/-- Definitional equation for `refractorMatN`. -/
theorem refractorMatN_def (x p dph : ι → ℝ) (ρ h : ℝ) :
    refractorMatN x p dph ρ h =
      1 + (1 - h⁻¹ * ((ρ / (1 - x ⬝ᵥ x)) • x - p) ⬝ᵥ dph)⁻¹ •
        Matrix.vecMulVec (h⁻¹ • ((ρ / (1 - x ⬝ᵥ x)) • x - p)) dph :=
  rfl

/-- The explicit inverse matrix `C⁻¹ = h⁻¹ • (N * (1 + (1 - x ⬝ᵥ x)⁻¹ • vecMulVec x x))`. -/
noncomputable def refractorMatCInv (x p dph : ι → ℝ) (ρ h : ℝ) : Matrix ι ι ℝ :=
  h⁻¹ • (refractorMatN x p dph ρ h * (1 + (1 - x ⬝ᵥ x)⁻¹ • Matrix.vecMulVec x x))

/-- Definitional equation for `refractorMatCInv`. -/
theorem refractorMatCInv_def (x p dph : ι → ℝ) (ρ h : ℝ) :
    refractorMatCInv x p dph ρ h =
      h⁻¹ • (refractorMatN x p dph ρ h * (1 + (1 - x ⬝ᵥ x)⁻¹ • Matrix.vecMulVec x x)) :=
  rfl

private lemma one_sub_vecMulVec_mul_inv {u v : ι → ℝ} (h : 1 - v ⬝ᵥ u ≠ 0) :
    ((1 : Matrix ι ι ℝ) - Matrix.vecMulVec u v) *
      (1 + (1 - v ⬝ᵥ u)⁻¹ • Matrix.vecMulVec u v) = 1 := by
  have h' : 1 + v ⬝ᵥ (-u) ≠ 0 := by rwa [dotProduct_neg, ← sub_eq_add_neg]
  have hsm := shermanMorrison_one_add_mul_left h'
  rwa [Matrix.neg_vecMulVec, ← sub_eq_add_neg, dotProduct_neg, ← sub_eq_add_neg,
    smul_neg, sub_neg_eq_add] at hsm

private lemma inv_mul_one_sub_vecMulVec {u v : ι → ℝ} (h : 1 - v ⬝ᵥ u ≠ 0) :
    ((1 : Matrix ι ι ℝ) + (1 - v ⬝ᵥ u)⁻¹ • Matrix.vecMulVec u v) *
      (1 - Matrix.vecMulVec u v) = 1 := by
  have h' : 1 + v ⬝ᵥ (-u) ≠ 0 := by rwa [dotProduct_neg, ← sub_eq_add_neg]
  have hsm := shermanMorrison_one_add_mul_right h'
  rwa [Matrix.neg_vecMulVec, ← sub_eq_add_neg, dotProduct_neg, ← sub_eq_add_neg,
    smul_neg, sub_neg_eq_add] at hsm

/-- Multiplicative factorization `C = h • (M₂ * (1 - vecMulVec w dph))` where
`M₂ = 1 - vecMulVec x x` and `w = h⁻¹ • ((ρ / (1 - x ⬝ᵥ x)) • x - p)`. -/
theorem refractorMatC_eq_mul {x : ι → ℝ} (p dph : ι → ℝ) (ρ : ℝ) {h : ℝ}
    (hh : h ≠ 0) (hx : 1 - x ⬝ᵥ x ≠ 0) :
    refractorMatC x p dph ρ h =
      h • (((1 : Matrix ι ι ℝ) - Matrix.vecMulVec x x) *
        (1 - Matrix.vecMulVec (h⁻¹ • ((ρ / (1 - x ⬝ᵥ x)) • x - p)) dph)) := by
  set w : ι → ℝ := h⁻¹ • ((ρ / (1 - x ⬝ᵥ x)) • x - p)
  have hvec : w - (x ⬝ᵥ w) • x = h⁻¹ • ((ρ + p ⬝ᵥ x) • x - p) := by
    ext i
    simp only [w, dotProduct_smul, dotProduct_sub, smul_eq_mul, Pi.sub_apply, Pi.smul_apply,
      dotProduct_comm x p]
    field_simp [hh, hx]
    ring
  rw [refractorMatC_def]
  calc
    Matrix.vecMulVec ((-(ρ + p ⬝ᵥ x)) • x + p) dph + h • (1 - Matrix.vecMulVec x x)
        = h • (-(Matrix.vecMulVec (h⁻¹ • ((ρ + p ⬝ᵥ x) • x - p)) dph) +
            (1 - Matrix.vecMulVec x x)) := by
          rw [smul_add, smul_neg, Matrix.smul_vecMulVec, smul_smul, mul_inv_cancel₀ hh,
            one_smul, ← Matrix.neg_vecMulVec]
          congr 2
          ext i
          simp only [Pi.neg_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          ring
    _ = h • ((1 - Matrix.vecMulVec x x) -
          (Matrix.vecMulVec w dph - (x ⬝ᵥ w) • Matrix.vecMulVec x dph)) := by
          rw [← hvec, Matrix.sub_vecMulVec, Matrix.smul_vecMulVec (x ⬝ᵥ w) x dph]
          congr 1
          abel
    _ = h • (((1 : Matrix ι ι ℝ) - Matrix.vecMulVec x x) * (1 - Matrix.vecMulVec w dph)) := by
          rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul,
            vecMulVec_mul_vecMulVec]

/-- Right-inverse identity `refractorMatC * refractorMatCInv = 1`. -/
theorem refractorMatC_mul_inv {x p dph : ι → ℝ} {ρ h : ℝ}
    (hh : h ≠ 0) (hx : 1 - x ⬝ᵥ x ≠ 0)
    (hden : 1 - h⁻¹ * ((ρ / (1 - x ⬝ᵥ x)) • x - p) ⬝ᵥ dph ≠ 0) :
    refractorMatC x p dph ρ h * refractorMatCInv x p dph ρ h = 1 := by
  set w : ι → ℝ := h⁻¹ • ((ρ / (1 - x ⬝ᵥ x)) • x - p)
  have hden' : 1 - dph ⬝ᵥ w ≠ 0 := by
    simpa [w, dotProduct_comm dph, smul_dotProduct, smul_eq_mul] using hden
  have hM2 : ((1 : Matrix ι ι ℝ) - Matrix.vecMulVec x x) *
      (1 + (1 - x ⬝ᵥ x)⁻¹ • Matrix.vecMulVec x x) = 1 := one_sub_vecMulVec_mul_inv hx
  have hN : (1 - Matrix.vecMulVec w dph) * refractorMatN x p dph ρ h = 1 := by
    rw [refractorMatN_def, ← Matrix.smul_vecMulVec]
    have hsm := one_sub_vecMulVec_mul_inv hden'
    simpa [w, dotProduct_comm dph, smul_dotProduct, smul_eq_mul, Matrix.smul_vecMulVec] using hsm
  rw [refractorMatC_eq_mul p dph ρ hh hx, refractorMatCInv_def, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, mul_inv_cancel₀ hh, one_smul]
  calc
    ((1 : Matrix ι ι ℝ) - Matrix.vecMulVec x x) * (1 - Matrix.vecMulVec w dph) *
        (refractorMatN x p dph ρ h * (1 + (1 - x ⬝ᵥ x)⁻¹ • Matrix.vecMulVec x x))
        = ((1 : Matrix ι ι ℝ) - Matrix.vecMulVec x x) *
            (((1 : Matrix ι ι ℝ) - Matrix.vecMulVec w dph) * refractorMatN x p dph ρ h) *
            (1 + (1 - x ⬝ᵥ x)⁻¹ • Matrix.vecMulVec x x) := by
          simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hN, Matrix.mul_one, hM2]

/-- Left-inverse identity `refractorMatCInv * refractorMatC = 1`. -/
theorem refractorMatCInv_mul {x p dph : ι → ℝ} {ρ h : ℝ}
    (hh : h ≠ 0) (hx : 1 - x ⬝ᵥ x ≠ 0)
    (hden : 1 - h⁻¹ * ((ρ / (1 - x ⬝ᵥ x)) • x - p) ⬝ᵥ dph ≠ 0) :
    refractorMatCInv x p dph ρ h * refractorMatC x p dph ρ h = 1 := by
  set w : ι → ℝ := h⁻¹ • ((ρ / (1 - x ⬝ᵥ x)) • x - p)
  have hden' : 1 - dph ⬝ᵥ w ≠ 0 := by
    simpa [w, dotProduct_comm dph, smul_dotProduct, smul_eq_mul] using hden
  have hM2 : ((1 : Matrix ι ι ℝ) + (1 - x ⬝ᵥ x)⁻¹ • Matrix.vecMulVec x x) *
      (1 - Matrix.vecMulVec x x) = 1 := inv_mul_one_sub_vecMulVec hx
  have hN : refractorMatN x p dph ρ h * (1 - Matrix.vecMulVec w dph) = 1 := by
    rw [refractorMatN_def, ← Matrix.smul_vecMulVec]
    have hsm := inv_mul_one_sub_vecMulVec hden'
    simpa [w, dotProduct_comm dph, smul_dotProduct, smul_eq_mul, Matrix.smul_vecMulVec] using hsm
  rw [refractorMatC_eq_mul p dph ρ hh hx, refractorMatCInv_def, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, inv_mul_cancel₀ hh, one_smul]
  calc
    refractorMatN x p dph ρ h * (1 + (1 - x ⬝ᵥ x)⁻¹ • Matrix.vecMulVec x x) *
        (((1 : Matrix ι ι ℝ) - Matrix.vecMulVec x x) * (1 - Matrix.vecMulVec w dph))
        = refractorMatN x p dph ρ h *
            ((1 + (1 - x ⬝ᵥ x)⁻¹ • Matrix.vecMulVec x x) *
              ((1 : Matrix ι ι ℝ) - Matrix.vecMulVec x x)) *
            (1 - Matrix.vecMulVec w dph) := by
          simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hM2, Matrix.mul_one, hN]

/-- Determinant of the Sherman–Morrison factor `refractorMatN`. -/
theorem det_refractorMatN {x p dph : ι → ℝ} {ρ h : ℝ}
    (hden : 1 - h⁻¹ * ((ρ / (1 - x ⬝ᵥ x)) • x - p) ⬝ᵥ dph ≠ 0) :
    (refractorMatN x p dph ρ h).det =
      (1 - h⁻¹ * ((ρ / (1 - x ⬝ᵥ x)) • x - p) ⬝ᵥ dph)⁻¹ := by
  set c : ℝ := 1 - h⁻¹ * ((ρ / (1 - x ⬝ᵥ x)) • x - p) ⬝ᵥ dph
  rw [refractorMatN_def, ← Matrix.smul_vecMulVec, det_one_add_vecMulVec, dotProduct_comm,
    smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  have h1 : c⁻¹ * (h⁻¹ * (((ρ / (1 - x ⬝ᵥ x)) • x - p) ⬝ᵥ dph)) = c⁻¹ * (1 - c) := by
    simp [c]
  rw [h1, mul_sub, mul_one, inv_mul_cancel₀ hden, add_sub_cancel]

/-- Determinant of the refractor matrix `refractorMatC` when `h ≠ 0` and `1 - x ⬝ᵥ x ≠ 0`. -/
theorem det_refractorMatC {x : ι → ℝ} (p dph : ι → ℝ) (ρ : ℝ) {h : ℝ}
    (hh : h ≠ 0) (hx : 1 - x ⬝ᵥ x ≠ 0) :
    (refractorMatC x p dph ρ h).det =
      h ^ Fintype.card ι * (1 - x ⬝ᵥ x) *
        (1 - h⁻¹ * ((ρ / (1 - x ⬝ᵥ x)) • x - p) ⬝ᵥ dph) := by
  rw [refractorMatC_eq_mul p dph ρ hh hx, Matrix.det_smul, Matrix.det_mul,
    det_one_sub_vecMulVec, det_one_sub_vecMulVec, dotProduct_comm dph, smul_dotProduct,
    smul_eq_mul, mul_assoc]

/-- Determinant of `refractorMatCInv` as the reciprocal of `(refractorMatC x p dph ρ h).det`. -/
theorem det_refractorMatCInv {x p dph : ι → ℝ} {ρ h : ℝ}
    (hh : h ≠ 0) (hx : 1 - x ⬝ᵥ x ≠ 0)
    (hden : 1 - h⁻¹ * ((ρ / (1 - x ⬝ᵥ x)) • x - p) ⬝ᵥ dph ≠ 0) :
    (refractorMatCInv x p dph ρ h).det = (refractorMatC x p dph ρ h).det⁻¹ := by
  have hmul : (refractorMatC x p dph ρ h).det * (refractorMatCInv x p dph ρ h).det = 1 := by
    rw [← Matrix.det_mul, refractorMatC_mul_inv hh hx hden, Matrix.det_one]
  exact eq_inv_of_mul_eq_one_right hmul

/-- Expanded form of `refractorMatCInv` separating the rank-one perturbation `A`. -/
theorem refractorMatCInv_eq_expanded (x p dph : ι → ℝ) (ρ : ℝ) {h : ℝ} (hh : h ≠ 0) :
    refractorMatCInv x p dph ρ h =
      h⁻¹ • (1 + (1 - x ⬝ᵥ x)⁻¹ • Matrix.vecMulVec x x +
        (h - (ρ / (1 - x ⬝ᵥ x) * (x ⬝ᵥ dph) - p ⬝ᵥ dph))⁻¹ •
          Matrix.vecMulVec ((ρ / (1 - x ⬝ᵥ x)) • x - p)
            (dph + ((x ⬝ᵥ dph) / (1 - x ⬝ᵥ x)) • x)) := by
  set w₀ : ι → ℝ := (ρ / (1 - x ⬝ᵥ x)) • x - p
  have hden_eq :
      h - (ρ / (1 - x ⬝ᵥ x) * (x ⬝ᵥ dph) - p ⬝ᵥ dph) = h * (1 - h⁻¹ * (w₀ ⬝ᵥ dph)) := by
    simp only [w₀, sub_dotProduct, smul_dotProduct, smul_eq_mul]
    rw [mul_sub, mul_one, ← mul_assoc, mul_inv_cancel₀ hh, one_mul]
  have hcoeff : (1 - h⁻¹ * (w₀ ⬝ᵥ dph))⁻¹ * h⁻¹ =
      (h - (ρ / (1 - x ⬝ᵥ x) * (x ⬝ᵥ dph) - p ⬝ᵥ dph))⁻¹ := by
    rw [hden_eq, mul_inv, mul_comm]
  rw [refractorMatCInv_def, refractorMatN_def]
  change h⁻¹ • ((1 + (1 - h⁻¹ * (w₀ ⬝ᵥ dph))⁻¹ • Matrix.vecMulVec (h⁻¹ • w₀) dph) *
      (1 + (1 - x ⬝ᵥ x)⁻¹ • Matrix.vecMulVec x x)) =
    h⁻¹ • (1 + (1 - x ⬝ᵥ x)⁻¹ • Matrix.vecMulVec x x +
      (h - (ρ / (1 - x ⬝ᵥ x) * (x ⬝ᵥ dph) - p ⬝ᵥ dph))⁻¹ •
        Matrix.vecMulVec w₀ (dph + ((x ⬝ᵥ dph) / (1 - x ⬝ᵥ x)) • x))
  congr 1
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, Matrix.smul_mul,
    Matrix.mul_smul, vecMulVec_mul_vecMulVec]
  simp only [Matrix.smul_vecMulVec, Matrix.vecMulVec_add, Matrix.vecMulVec_smul, smul_add,
    smul_smul]
  congr 2
  · rw [hcoeff]
  · congr 1
    rw [← hcoeff, dotProduct_comm dph x, div_eq_mul_inv]
    ring

/-- Determinant factorization for `κ⁻¹ • (B + C * H)` in terms of `C.det` and
`(C⁻¹ * B + H).det`. -/
theorem det_inv_smul_refractorMatC_add_mul {x p dph : ι → ℝ} {ρ h : ℝ}
    (hh : h ≠ 0) (hx : 1 - x ⬝ᵥ x ≠ 0)
    (hden : 1 - h⁻¹ * ((ρ / (1 - x ⬝ᵥ x)) • x - p) ⬝ᵥ dph ≠ 0)
    (κ : ℝ) (B H : Matrix ι ι ℝ) :
    (κ⁻¹ • (B + refractorMatC x p dph ρ h * H)).det =
      (κ⁻¹) ^ Fintype.card ι * (refractorMatC x p dph ρ h).det *
        (refractorMatCInv x p dph ρ h * B + H).det := by
  have hfac : B + refractorMatC x p dph ρ h * H =
      refractorMatC x p dph ρ h * (refractorMatCInv x p dph ρ h * B + H) := by
    rw [Matrix.mul_add, ← Matrix.mul_assoc, refractorMatC_mul_inv hh hx hden, Matrix.one_mul]
  rw [Matrix.det_smul, hfac, Matrix.det_mul, mul_assoc]

end RefractorMatrices

end Papers.arxiv_2603_11092
