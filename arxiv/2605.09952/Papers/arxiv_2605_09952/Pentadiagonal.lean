module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanwen Zhang, "Fast Evaluation of the
   Azimuthal Fourier Modes of the 3D Helmholtz Green's Function and Their Derivatives",
   arXiv:2605.09952, https://arxiv.org/abs/2605.09952, DOI:
   https://doi.org/10.1016/j.jcp.2026.115464. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import PaperLib.NumericalAnalysis.LinearAlgebra.DiagonalSparsity.Diagonals
public import Papers.arxiv_2605_09952.Basic

import PaperLib.NumericalAnalysis.LinearAlgebra.Householder

/-!
# Pentadiagonal Boundary-Value System and Banded Givens QR Factorization

This module formalizes Section 5 and the five-term recurrence structure of
*Fast Evaluation of the Azimuthal Fourier Modes of the 3D Helmholtz Green's Function and Their
Derivatives* (`arXiv:2605.09952`):
1. The five-term recurrence coefficients `recurCoeffZero`, `recurCoeffPosOne`, `recurCoeffNegOne`,
   `recurCoeffPosTwo`, `recurCoeffNegTwo`, and `recurCoeff`,
   together with dimensionless scaling identities connecting `(k, a, b)` to `(R₀, α, κ)` and
   `refRadius`, `singularityParam`, `dimlessKappa`.
2. The pentadiagonal matrix `pentaMatrix`, proof of `(2, 2)`-bandedness
   (`isBanded_pentaMatrix`), diagonal/subdiagonal/superdiagonal entry formulas, and the boundary
   right-hand sides `pentaRHS` and `pentaRHSForced`.
3. Exact equivalence between `pentaMatrix *ᵥ g_int = pentaRHSForced ... src` and the five-term
   recurrence on `2 ≤ m ≤ M - 2`, together with unique recovery via `(pentaMatrix k a b M)⁻¹`.
4. Strict row diagonal dominance and unconditional low-frequency invertibility via
   `isUnit_of_strictDiagDominant`, exact row-sum estimates, and a concrete coordinate witness.
5. Column-by-column banded Givens QR factorization `exists_givens_qr_isBanded`, proving that an
   `(l, u)`-banded matrix factors as `Q * R` with `Q ∈ Matrix.unitaryGroup` and `R` upper
   triangular and `(0, l + u)`-banded, specialized to `pentaMatrix` (`(0, 4)`-banded `R`).

## Main declarations

* `Papers.arxiv_2605_09952.recurCoeffZero`, `Papers.arxiv_2605_09952.recurCoeffPosOne`,
  `Papers.arxiv_2605_09952.recurCoeffNegOne`, `Papers.arxiv_2605_09952.recurCoeffPosTwo`,
  `Papers.arxiv_2605_09952.recurCoeffNegTwo`, `Papers.arxiv_2605_09952.recurCoeff`
* `Papers.arxiv_2605_09952.pentaMatrix`, `Papers.arxiv_2605_09952.isBanded_pentaMatrix`
* `Papers.arxiv_2605_09952.pentaRHS`, `Papers.arxiv_2605_09952.pentaRHSForced`,
  `Papers.arxiv_2605_09952.pentaRHS_apply_of_ge_eight`
* `Papers.arxiv_2605_09952.pentaMatrix_mulVec_eq_pentaRHSForced_iff`,
  `Papers.arxiv_2605_09952.inv_mulVec_pentaRHSForced_eq`
* `Papers.arxiv_2605_09952.isUnit_of_strictDiagDominant`,
  `Papers.arxiv_2605_09952.strictDiagDominant_pentaMatrix`,
  `Papers.arxiv_2605_09952.isUnit_pentaMatrix_of_lowFreq`,
  `Papers.arxiv_2605_09952.isUnit_pentaMatrix_witness`
* `Papers.arxiv_2605_09952.exists_givens_qr_isBanded`,
  `Papers.arxiv_2605_09952.exists_givens_qr_pentaMatrix`

## Source correspondence

`main1.tex`:
* Section 3.2.1,
  `\label{eq:fiveterm_da}`: `Papers.arxiv_2605_09952.recurCoeff*`,
  `Papers.arxiv_2605_09952.pentaMatrix_mulVec_eq_pentaRHSForced_iff`.
* Section 5, `\label{eq:pentadiag}`:
  `Papers.arxiv_2605_09952.pentaMatrix`, `Papers.arxiv_2605_09952.isBanded_pentaMatrix`,
  `Papers.arxiv_2605_09952.pentaRHS`, `Papers.arxiv_2605_09952.pentaRHS_apply_of_ge_eight`,
  `Papers.arxiv_2605_09952.exists_givens_qr_isBanded`,
  `Papers.arxiv_2605_09952.exists_givens_qr_pentaMatrix`.

## Formalization Notes

None.
-/

public section

open Complex
open scoped Matrix

namespace Papers.arxiv_2605_09952

/-! ### Five-term recurrence coefficients -/

/-- Main-diagonal coefficient $c_0^m = 1 - \frac{k^2 b^2}{8 a (m^2 - 1)}$ of the five-term
recurrence. -/
noncomputable def recurCoeffZero (k a b : ℝ) (m : ℕ) : ℂ :=
  ((1 - k ^ 2 * b ^ 2 / (8 * a * ((m : ℝ) ^ 2 - 1)) : ℝ) : ℂ)

/-- Explicit formula for `recurCoeffZero`. -/
theorem recurCoeffZero_def (k a b : ℝ) (m : ℕ) :
    recurCoeffZero k a b m =
      ((1 - k ^ 2 * b ^ 2 / (8 * a * ((m : ℝ) ^ 2 - 1)) : ℝ) : ℂ) := by rfl

/-- First-superdiagonal coefficient $c_{+1}^m = -\frac{b}{a} \frac{2m + 1}{4m}$ of the five-term
recurrence. -/
noncomputable def recurCoeffPosOne (a b : ℝ) (m : ℕ) : ℂ :=
  ((-(b / a) * ((2 * (m : ℝ) + 1) / (4 * (m : ℝ))) : ℝ) : ℂ)

/-- Explicit formula for `recurCoeffPosOne`. -/
theorem recurCoeffPosOne_def (a b : ℝ) (m : ℕ) :
    recurCoeffPosOne a b m =
      ((-(b / a) * ((2 * (m : ℝ) + 1) / (4 * (m : ℝ))) : ℝ) : ℂ) := by rfl

/-- First-subdiagonal coefficient $c_{-1}^m = -\frac{b}{a} \frac{2m - 1}{4m}$ of the five-term
recurrence. -/
noncomputable def recurCoeffNegOne (a b : ℝ) (m : ℕ) : ℂ :=
  ((-(b / a) * ((2 * (m : ℝ) - 1) / (4 * (m : ℝ))) : ℝ) : ℂ)

/-- Explicit formula for `recurCoeffNegOne`. -/
theorem recurCoeffNegOne_def (a b : ℝ) (m : ℕ) :
    recurCoeffNegOne a b m =
      ((-(b / a) * ((2 * (m : ℝ) - 1) / (4 * (m : ℝ))) : ℝ) : ℂ) := by rfl

/-- Second-superdiagonal coefficient $c_{+2}^m = \frac{k^2 b^2}{16 a m (m + 1)}$ of the five-term
recurrence. -/
noncomputable def recurCoeffPosTwo (k a b : ℝ) (m : ℕ) : ℂ :=
  ((k ^ 2 * b ^ 2 / (16 * a * (m : ℝ) * ((m : ℝ) + 1)) : ℝ) : ℂ)

/-- Explicit formula for `recurCoeffPosTwo`. -/
theorem recurCoeffPosTwo_def (k a b : ℝ) (m : ℕ) :
    recurCoeffPosTwo k a b m = ((k ^ 2 * b ^ 2 / (16 * a * (m : ℝ) * ((m : ℝ) + 1)) : ℝ) : ℂ) := by
  rfl

/-- Second-subdiagonal coefficient $c_{-2}^m = \frac{k^2 b^2}{16 a m (m - 1)}$ of the five-term
recurrence. -/
noncomputable def recurCoeffNegTwo (k a b : ℝ) (m : ℕ) : ℂ :=
  ((k ^ 2 * b ^ 2 / (16 * a * (m : ℝ) * ((m : ℝ) - 1)) : ℝ) : ℂ)

/-- Explicit formula for `recurCoeffNegTwo`. -/
theorem recurCoeffNegTwo_def (k a b : ℝ) (m : ℕ) :
    recurCoeffNegTwo k a b m = ((k ^ 2 * b ^ 2 / (16 * a * (m : ℝ) * ((m : ℝ) - 1)) : ℝ) : ℂ) := by
  rfl

/-- Indexed five-term recurrence coefficient $c_j^m$ returning the corresponding coefficient for
$j \in \{-2, -1, 0, 1, 2\}$ and `0` otherwise. -/
noncomputable def recurCoeff (k a b : ℝ) (m : ℕ) (j : ℤ) : ℂ :=
  if j = -2 then recurCoeffNegTwo k a b m
  else if j = -1 then recurCoeffNegOne a b m
  else if j = 0 then recurCoeffZero k a b m
  else if j = 1 then recurCoeffPosOne a b m
  else if j = 2 then recurCoeffPosTwo k a b m
  else 0

/-- Explicit formula for `recurCoeff`. -/
theorem recurCoeff_def (k a b : ℝ) (m : ℕ) (j : ℤ) :
    recurCoeff k a b m j =
      if j = -2 then recurCoeffNegTwo k a b m
      else if j = -1 then recurCoeffNegOne a b m
      else if j = 0 then recurCoeffZero k a b m
      else if j = 1 then recurCoeffPosOne a b m
      else if j = 2 then recurCoeffPosTwo k a b m
      else 0 := by rfl

@[simp, grind =]
theorem recurCoeff_neg_two (k a b : ℝ) (m : ℕ) :
    recurCoeff k a b m (-2) = recurCoeffNegTwo k a b m := by simp [recurCoeff_def]

@[simp, grind =]
theorem recurCoeff_neg_one (k a b : ℝ) (m : ℕ) :
    recurCoeff k a b m (-1) = recurCoeffNegOne a b m := by simp [recurCoeff_def]

@[simp, grind =]
theorem recurCoeff_zero (k a b : ℝ) (m : ℕ) :
    recurCoeff k a b m 0 = recurCoeffZero k a b m := by simp [recurCoeff_def]

@[simp, grind =]
theorem recurCoeff_one (k a b : ℝ) (m : ℕ) :
    recurCoeff k a b m 1 = recurCoeffPosOne a b m := by simp [recurCoeff_def]

@[simp, grind =]
theorem recurCoeff_two (k a b : ℝ) (m : ℕ) :
    recurCoeff k a b m 2 = recurCoeffPosTwo k a b m := by simp [recurCoeff_def]

/-- Offsets strictly below `-2` give `recurCoeff k a b m j = 0`. -/
theorem recurCoeff_of_lt_neg_two (k a b : ℝ) (m : ℕ) {j : ℤ} (hj : j < -2) :
    recurCoeff k a b m j = 0 := by
  rw [recurCoeff_def]
  simp only [show j ≠ -2 by omega, show j ≠ -1 by omega, show j ≠ 0 by omega,
    show j ≠ 1 by omega, show j ≠ 2 by omega, ↓reduceIte]

/-- Offsets strictly above `2` give `recurCoeff k a b m j = 0`. -/
theorem recurCoeff_of_two_lt (k a b : ℝ) (m : ℕ) {j : ℤ} (hj : 2 < j) :
    recurCoeff k a b m j = 0 := by
  rw [recurCoeff_def]
  simp only [show j ≠ -2 by omega, show j ≠ -1 by omega, show j ≠ 0 by omega,
    show j ≠ 1 by omega, show j ≠ 2 by omega, ↓reduceIte]

/-- Offsets outside `{-2, -1, 0, 1, 2}` vanish in `recurCoeff`. -/
theorem recurCoeff_of_two_lt_natAbs (k a b : ℝ) (m : ℕ) {j : ℤ} (hj : 2 < j.natAbs) :
    recurCoeff k a b m j = 0 := by
  rcases Int.lt_or_gt_of_ne (by omega : j ≠ 0) with hlt | hgt
  · exact recurCoeff_of_lt_neg_two k a b m (by omega)
  · exact recurCoeff_of_two_lt k a b m (by omega)

/-- Dimensionless form of $c_0^m$ under $a = R_0^2$, $b = \alpha R_0^2$, $\kappa = k R_0$. -/
theorem recurCoeffZero_eq_dimless {k a b R₀ α κ : ℝ} (m : ℕ)
    (ha : a = R₀ ^ 2) (hb : b = α * R₀ ^ 2) (hκ : κ = k * R₀) :
    recurCoeffZero k a b m = ((1 - α ^ 2 * κ ^ 2 / (8 * ((m : ℝ) ^ 2 - 1)) : ℝ) : ℂ) := by
  subst ha hb hκ
  rw [recurCoeffZero_def]
  congr 1
  by_cases hR : R₀ = 0
  · subst hR; simp
  · by_cases hm : (m : ℝ) ^ 2 - 1 = 0
    · simp [hm]
    · field_simp

/-- Dimensionless form of $c_{+1}^m$ under $a = R_0^2$, $b = \alpha R_0^2$ ($R_0 \neq 0$). -/
theorem recurCoeffPosOne_eq_dimless {a b R₀ α : ℝ} (m : ℕ)
    (hR₀ : R₀ ≠ 0) (ha : a = R₀ ^ 2) (hb : b = α * R₀ ^ 2) :
    recurCoeffPosOne a b m = ((-α * ((2 * (m : ℝ) + 1) / (4 * (m : ℝ))) : ℝ) : ℂ) := by
  subst ha hb
  rw [recurCoeffPosOne_def]
  congr 1
  rw [mul_div_cancel_right₀ _ (pow_ne_zero 2 hR₀)]

/-- Dimensionless form of $c_{-1}^m$ under $a = R_0^2$, $b = \alpha R_0^2$ ($R_0 \neq 0$). -/
theorem recurCoeffNegOne_eq_dimless {a b R₀ α : ℝ} (m : ℕ)
    (hR₀ : R₀ ≠ 0) (ha : a = R₀ ^ 2) (hb : b = α * R₀ ^ 2) :
    recurCoeffNegOne a b m = ((-α * ((2 * (m : ℝ) - 1) / (4 * (m : ℝ))) : ℝ) : ℂ) := by
  subst ha hb
  rw [recurCoeffNegOne_def]
  congr 1
  rw [mul_div_cancel_right₀ _ (pow_ne_zero 2 hR₀)]

/-- Dimensionless form of $c_{+2}^m$ under $a = R_0^2$, $b = \alpha R_0^2$, $\kappa = k R_0$. -/
theorem recurCoeffPosTwo_eq_dimless {k a b R₀ α κ : ℝ} (m : ℕ)
    (ha : a = R₀ ^ 2) (hb : b = α * R₀ ^ 2) (hκ : κ = k * R₀) :
    recurCoeffPosTwo k a b m = ((α ^ 2 * κ ^ 2 / (16 * (m : ℝ) * ((m : ℝ) + 1)) : ℝ) : ℂ) := by
  subst ha hb hκ
  rw [recurCoeffPosTwo_def]
  congr 1
  by_cases hR : R₀ = 0
  · subst hR; simp
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      field_simp

/-- Dimensionless form of $c_{-2}^m$ under $a = R_0^2$, $b = \alpha R_0^2$, $\kappa = k R_0$. -/
theorem recurCoeffNegTwo_eq_dimless {k a b R₀ α κ : ℝ} (m : ℕ)
    (ha : a = R₀ ^ 2) (hb : b = α * R₀ ^ 2) (hκ : κ = k * R₀) :
    recurCoeffNegTwo k a b m = ((α ^ 2 * κ ^ 2 / (16 * (m : ℝ) * ((m : ℝ) - 1)) : ℝ) : ℂ) := by
  subst ha hb hκ
  rw [recurCoeffNegTwo_def]
  congr 1
  by_cases hR : R₀ = 0
  · subst hR; simp
  · by_cases hm : m ≤ 1
    · interval_cases m <;> simp
    · have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hm1 : (m : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : m ≠ 1))
      field_simp

/-- Unified dimensionless scaling identity for `recurCoeff` under $a = R_0^2$, $b = \alpha R_0^2$,
$\kappa = k R_0$ ($R_0 \neq 0$). -/
theorem recurCoeff_eq_dimless {k a b R₀ α κ : ℝ} (m : ℕ) (j : ℤ)
    (hR₀ : R₀ ≠ 0) (ha : a = R₀ ^ 2) (hb : b = α * R₀ ^ 2) (hκ : κ = k * R₀) :
    recurCoeff k a b m j = recurCoeff κ 1 α m j := by
  rw [recurCoeff_def, recurCoeff_def,
    recurCoeffNegTwo_eq_dimless m ha hb hκ, recurCoeffNegOne_eq_dimless m hR₀ ha hb,
    recurCoeffZero_eq_dimless m ha hb hκ, recurCoeffPosOne_eq_dimless m hR₀ ha hb,
    recurCoeffPosTwo_eq_dimless m ha hb hκ,
    recurCoeffNegTwo_def, recurCoeffNegOne_def, recurCoeffZero_def,
    recurCoeffPosOne_def, recurCoeffPosTwo_def]
  simp only [mul_one, div_one]
  ring_nf

/-- Coordinate-to-dimensionless identity connecting `(a, b) = (R₀^2, 2 r r')` to
`refRadius`, `singularityParam`, and `dimlessKappa` from `Basic.lean`. -/
theorem recurCoeff_coord_eq_dimless {k r z r' z' : ℝ} (m : ℕ) (j : ℤ)
    (hsep : (r, z) ≠ (r', z') ∨ r ≠ 0 ∨ r' ≠ 0) :
    recurCoeff k (refRadius r z r' z' ^ 2) (2 * r * r') m j =
      recurCoeff (dimlessKappa k r z r' z') 1 (singularityParam r z r' z') m j := by
  have hRpos : 0 < refRadius r z r' z' := refRadius_pos hsep
  have hb : 2 * r * r' = singularityParam r z r' z' * refRadius r z r' z' ^ 2 := by
    rw [singularityParam_def]
    field_simp
  exact recurCoeff_eq_dimless m j hRpos.ne' rfl hb (dimlessKappa_def k r z r' z')

/-! ### Pentadiagonal matrix and right-hand side -/

/-- The `(M - 3) × (M - 3)` pentadiagonal matrix of the five-term recurrence, with `(i, j)` entry
$c_{j - i}^{i + 2}$. -/
noncomputable def pentaMatrix (k a b : ℝ) (M : ℕ) : Matrix (Fin (M - 3)) (Fin (M - 3)) ℂ :=
  Matrix.of fun i j ↦ recurCoeff k a b (i.val + 2) ((j.val : ℤ) - (i.val : ℤ))

/-- Explicit formula for `pentaMatrix`. -/
theorem pentaMatrix_def (k a b : ℝ) (M : ℕ) :
    pentaMatrix k a b M =
      Matrix.of fun i j ↦ recurCoeff k a b (i.val + 2) ((j.val : ℤ) - (i.val : ℤ)) := by rfl

@[simp, grind =]
theorem pentaMatrix_apply (k a b : ℝ) (M : ℕ) (i j : Fin (M - 3)) :
    pentaMatrix k a b M i j = recurCoeff k a b (i.val + 2) ((j.val : ℤ) - (i.val : ℤ)) := by rfl

/-- `pentaMatrix k a b M` is `(2, 2)`-banded (`Matrix.IsBanded 2 2`). -/
theorem isBanded_pentaMatrix (k a b : ℝ) (M : ℕ) : (pentaMatrix k a b M).IsBanded 2 2 := by
  rw [Matrix.isBanded_def]
  intro i j hij
  rw [pentaMatrix_apply]
  rcases hij with hlow | hup
  · exact recurCoeff_of_lt_neg_two k a b (i.val + 2) (by omega)
  · exact recurCoeff_of_two_lt k a b (i.val + 2) (by omega)

/-- Main-diagonal entry `(i, i)` of `pentaMatrix`. -/
@[grind =]
theorem pentaMatrix_apply_diag (k a b : ℝ) (M : ℕ) (i : Fin (M - 3)) :
    pentaMatrix k a b M i i = recurCoeffZero k a b (i.val + 2) := by
  simp [pentaMatrix_apply]

/-- First-superdiagonal entry of `pentaMatrix` when `j.val = i.val + 1`. -/
theorem pentaMatrix_apply_superOne (k a b : ℝ) (M : ℕ) {i j : Fin (M - 3)}
    (hij : j.val = i.val + 1) :
    pentaMatrix k a b M i j = recurCoeffPosOne a b (i.val + 2) := by
  rw [pentaMatrix_apply, show (j.val : ℤ) - (i.val : ℤ) = 1 by omega, recurCoeff_one]

/-- First-subdiagonal entry of `pentaMatrix` when `i.val = j.val + 1`. -/
theorem pentaMatrix_apply_subOne (k a b : ℝ) (M : ℕ) {i j : Fin (M - 3)}
    (hij : i.val = j.val + 1) :
    pentaMatrix k a b M i j = recurCoeffNegOne a b (i.val + 2) := by
  rw [pentaMatrix_apply, show (j.val : ℤ) - (i.val : ℤ) = -1 by omega, recurCoeff_neg_one]

/-- Second-superdiagonal entry of `pentaMatrix` when `j.val = i.val + 2`. -/
theorem pentaMatrix_apply_superTwo (k a b : ℝ) (M : ℕ) {i j : Fin (M - 3)}
    (hij : j.val = i.val + 2) :
    pentaMatrix k a b M i j = recurCoeffPosTwo k a b (i.val + 2) := by
  rw [pentaMatrix_apply, show (j.val : ℤ) - (i.val : ℤ) = 2 by omega, recurCoeff_two]

/-- Second-subdiagonal entry of `pentaMatrix` when `i.val = j.val + 2`. -/
theorem pentaMatrix_apply_subTwo (k a b : ℝ) (M : ℕ) {i j : Fin (M - 3)}
    (hij : i.val = j.val + 2) :
    pentaMatrix k a b M i j = recurCoeffNegTwo k a b (i.val + 2) := by
  rw [pentaMatrix_apply, show (j.val : ℤ) - (i.val : ℤ) = -2 by omega, recurCoeff_neg_two]

/-- Entries of `pentaMatrix` strictly outside bandwidth `(2, 2)` vanish. -/
theorem pentaMatrix_apply_of_two_lt_abs (k a b : ℝ) (M : ℕ) {i j : Fin (M - 3)}
    (hij : 2 < ((j.val : ℤ) - (i.val : ℤ)).natAbs) :
    pentaMatrix k a b M i j = 0 := by
  rw [pentaMatrix_apply]
  exact recurCoeff_of_two_lt_natAbs k a b (i.val + 2) hij

/-- Dimensionless scale-invariance of `pentaMatrix` under $a = R_0^2$, $b = \alpha R_0^2$,
$\kappa = k R_0$ ($R_0 \neq 0$). -/
theorem pentaMatrix_eq_dimless {k a b R₀ α κ : ℝ} (M : ℕ)
    (hR₀ : R₀ ≠ 0) (ha : a = R₀ ^ 2) (hb : b = α * R₀ ^ 2) (hκ : κ = k * R₀) :
    pentaMatrix k a b M = pentaMatrix κ 1 α M := by
  ext i j
  simp only [pentaMatrix_apply]
  exact recurCoeff_eq_dimless (i.val + 2) ((j.val : ℤ) - (i.val : ℤ)) hR₀ ha hb hκ

/-- Forced right-hand side vector for the pentadiagonal boundary-value system with interior
forcing `src m` and boundary values `g0, g1, gMm1, gM`. -/
noncomputable def pentaRHSForced (k a b : ℝ) (M : ℕ)
    (g0 g1 gMm1 gM : ℂ) (src : ℕ → ℂ) : Fin (M - 3) → ℂ :=
  fun i ↦
    let m := i.val + 2
    src m
      - (if i.val = 0 then recurCoeffNegTwo k a b m * g0 + recurCoeffNegOne a b m * g1 else 0)
      - (if i.val = 1 then recurCoeffNegTwo k a b m * g1 else 0)
      - (if i.val + 5 = M then recurCoeffPosTwo k a b m * gMm1 else 0)
      - (if i.val + 4 = M then
          recurCoeffPosOne a b m * gMm1 + recurCoeffPosTwo k a b m * gM else 0)

/-- Explicit formula for `pentaRHSForced`. -/
theorem pentaRHSForced_def (k a b : ℝ) (M : ℕ) (g0 g1 gMm1 gM : ℂ) (src : ℕ → ℂ) :
    pentaRHSForced k a b M g0 g1 gMm1 gM src = fun i ↦
      let m := i.val + 2
      src m
        - (if i.val = 0 then recurCoeffNegTwo k a b m * g0 + recurCoeffNegOne a b m * g1 else 0)
        - (if i.val = 1 then recurCoeffNegTwo k a b m * g1 else 0)
        - (if i.val + 5 = M then recurCoeffPosTwo k a b m * gMm1 else 0)
        - (if i.val + 4 = M then
            recurCoeffPosOne a b m * gMm1 + recurCoeffPosTwo k a b m * gM else 0) := by rfl

@[simp, grind =]
theorem pentaRHSForced_apply (k a b : ℝ) (M : ℕ) (g0 g1 gMm1 gM : ℂ) (src : ℕ → ℂ)
    (i : Fin (M - 3)) :
    pentaRHSForced k a b M g0 g1 gMm1 gM src i =
      src (i.val + 2)
        - (if i.val = 0 then
            recurCoeffNegTwo k a b (i.val + 2) * g0 + recurCoeffNegOne a b (i.val + 2) * g1
          else 0)
        - (if i.val = 1 then recurCoeffNegTwo k a b (i.val + 2) * g1 else 0)
        - (if i.val + 5 = M then recurCoeffPosTwo k a b (i.val + 2) * gMm1 else 0)
        - (if i.val + 4 = M then
            recurCoeffPosOne a b (i.val + 2) * gMm1 + recurCoeffPosTwo k a b (i.val + 2) * gM
          else 0) := by rfl

/-- Homogeneous right-hand side vector for the five-term recurrence boundary-value system. -/
noncomputable def pentaRHS (k a b : ℝ) (M : ℕ) (g0 g1 gMm1 gM : ℂ) : Fin (M - 3) → ℂ :=
  pentaRHSForced k a b M g0 g1 gMm1 gM 0

/-- Explicit formula for `pentaRHS`. -/
theorem pentaRHS_def (k a b : ℝ) (M : ℕ) (g0 g1 gMm1 gM : ℂ) :
    pentaRHS k a b M g0 g1 gMm1 gM = pentaRHSForced k a b M g0 g1 gMm1 gM 0 := by rfl

/-- Decomposition `pentaRHSForced ... src i = src (i + 2) + pentaRHS ... i`. -/
theorem pentaRHSForced_eq_add_pentaRHS (k a b : ℝ) (M : ℕ)
    (g0 g1 gMm1 gM : ℂ) (src : ℕ → ℂ) (i : Fin (M - 3)) :
    pentaRHSForced k a b M g0 g1 gMm1 gM src i =
      src (i.val + 2) + pentaRHS k a b M g0 g1 gMm1 gM i := by
  simp only [pentaRHS_def, pentaRHSForced_apply, Pi.zero_apply, zero_sub]
  ring

/-- Unified boundary evaluation of `pentaRHSForced` at row `0`, row `1`, interior rows,
row `M - 5`, and row `M - 4` for all `5 ≤ M`. -/
theorem pentaRHSForced_apply_of_ge_five (k a b : ℝ) {M : ℕ} (hM : 5 ≤ M)
    (g0 g1 gMm1 gM : ℂ) (src : ℕ → ℂ) :
    pentaRHSForced k a b M g0 g1 gMm1 gM src ⟨0, by omega⟩ =
      src 2 - (recurCoeffNegTwo k a b 2 * g0 + recurCoeffNegOne a b 2 * g1) -
        (if M = 5 then recurCoeffPosTwo k a b 2 * gMm1 else 0) ∧
    pentaRHSForced k a b M g0 g1 gMm1 gM src ⟨1, by omega⟩ =
      src 3 - recurCoeffNegTwo k a b 3 * g1 -
        (if M = 6 then recurCoeffPosTwo k a b 3 * gMm1 else 0) -
        (if M = 5 then recurCoeffPosOne a b 3 * gMm1 + recurCoeffPosTwo k a b 3 * gM else 0) ∧
    (∀ i : Fin (M - 3), 2 ≤ i.val → i.val + 5 < M →
      pentaRHSForced k a b M g0 g1 gMm1 gM src i = src (i.val + 2)) ∧
    pentaRHSForced k a b M g0 g1 gMm1 gM src ⟨M - 5, by omega⟩ =
      src (M - 3) -
        (if M = 5 then recurCoeffNegTwo k a b 2 * g0 + recurCoeffNegOne a b 2 * g1 else 0) -
        (if M = 6 then recurCoeffNegTwo k a b 3 * g1 else 0) -
        recurCoeffPosTwo k a b (M - 3) * gMm1 ∧
    pentaRHSForced k a b M g0 g1 gMm1 gM src ⟨M - 4, by omega⟩ =
      src (M - 2) -
        (if M = 5 then recurCoeffNegTwo k a b 3 * g1 else 0) -
        (recurCoeffPosOne a b (M - 2) * gMm1 + recurCoeffPosTwo k a b (M - 2) * gM) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [pentaRHSForced_apply, zero_add, ↓reduceIte, zero_ne_one, sub_zero,
      show (4 = M) = False from eq_false (show 4 ≠ M by omega),
      show (5 = M) ↔ M = 5 from eq_comm]
  · simp only [pentaRHSForced_apply, Nat.reduceAdd, one_ne_zero, ↓reduceIte, sub_zero,
      show (6 = M) ↔ M = 6 from eq_comm, show (5 = M) ↔ M = 5 from eq_comm]
  · intro i hi0 hiM
    simp only [pentaRHSForced_apply, show i.val ≠ 0 by omega, show i.val ≠ 1 by omega,
      show i.val + 5 ≠ M by omega, show i.val + 4 ≠ M by omega, ↓reduceIte, sub_zero]
  · simp only [pentaRHSForced_apply, show M - 5 + 2 = M - 3 by omega,
      show M - 5 + 5 = M by omega, show M - 5 + 4 ≠ M by omega, ↓reduceIte, sub_zero,
      show (M - 5 = 0) ↔ M = 5 by omega, show (M - 5 = 1) ↔ M = 6 by omega]
    by_cases h5 : M = 5
    · subst h5; simp [show (5 - 3 : ℕ) = 2 by rfl]
    · by_cases h6 : M = 6
      · subst h6; simp [show (6 - 3 : ℕ) = 3 by rfl]
      · simp [h5, h6]
  · simp only [pentaRHSForced_apply, show M - 4 + 2 = M - 2 by omega,
      show M - 4 ≠ 0 by omega, show M - 4 + 5 ≠ M by omega, show M - 4 + 4 = M by omega,
      ↓reduceIte, sub_zero, show (M - 4 = 1) ↔ M = 5 by omega]
    by_cases h5 : M = 5
    · subst h5; simp [show (5 - 2 : ℕ) = 3 by rfl]
    · simp [h5]

/-- Componentwise boundary and interior formulas for `pentaRHS` when `8 ≤ M`. -/
theorem pentaRHS_apply_of_ge_eight (k a b : ℝ) {M : ℕ} (hM : 8 ≤ M) (g0 g1 gMm1 gM : ℂ) :
    pentaRHS k a b M g0 g1 gMm1 gM ⟨0, by omega⟩ =
      -(recurCoeffNegTwo k a b 2 * g0 + recurCoeffNegOne a b 2 * g1) ∧
    pentaRHS k a b M g0 g1 gMm1 gM ⟨1, by omega⟩ =
      -(recurCoeffNegTwo k a b 3 * g1) ∧
    (∀ i : Fin (M - 3), 2 ≤ i.val → i.val ≤ M - 6 →
      pentaRHS k a b M g0 g1 gMm1 gM i = 0) ∧
    pentaRHS k a b M g0 g1 gMm1 gM ⟨M - 5, by omega⟩ =
      -(recurCoeffPosTwo k a b (M - 3) * gMm1) ∧
    pentaRHS k a b M g0 g1 gMm1 gM ⟨M - 4, by omega⟩ =
      -(recurCoeffPosOne a b (M - 2) * gMm1 + recurCoeffPosTwo k a b (M - 2) * gM) := by
  have h5 := pentaRHSForced_apply_of_ge_five k a b (by omega : 5 ≤ M) g0 g1 gMm1 gM 0
  have hne5 : M ≠ 5 := by omega
  have hne6 : M ≠ 6 := by omega
  rcases h5 with ⟨h0, h1, hint, hm5, hm4⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [pentaRHS_def, hne5] using h0
  · simpa [pentaRHS_def, hne5, hne6] using h1
  · intro i hi2 hi6
    simpa [pentaRHS_def] using hint i hi2 (by omega)
  · simpa [pentaRHS_def, hne5, hne6] using hm5
  · simpa [pentaRHS_def, hne5] using hm4

/-! ### Exact equivalence with the five-term recurrence -/

private lemma pentaMatrix_eq_ite_sum (k a b : ℝ) (M : ℕ) (i j : Fin (M - 3)) :
    pentaMatrix k a b M i j =
      (if j.val + 2 = i.val then recurCoeffNegTwo k a b (i.val + 2) else 0) +
      (if j.val + 1 = i.val then recurCoeffNegOne a b (i.val + 2) else 0) +
      (if j.val = i.val then recurCoeffZero k a b (i.val + 2) else 0) +
      (if j.val = i.val + 1 then recurCoeffPosOne a b (i.val + 2) else 0) +
      (if j.val = i.val + 2 then recurCoeffPosTwo k a b (i.val + 2) else 0) := by
  by_cases h1 : i.val = j.val + 2
  · rw [pentaMatrix_apply_subTwo k a b M h1]
    simp only [eq_true h1.symm, eq_false (show j.val + 1 ≠ i.val by omega),
      eq_false (show j.val ≠ i.val by omega), eq_false (show j.val ≠ i.val + 1 by omega),
      eq_false (show j.val ≠ i.val + 2 by omega), ↓reduceIte, add_zero]
  · by_cases h2 : i.val = j.val + 1
    · rw [pentaMatrix_apply_subOne k a b M h2]
      simp only [eq_false (show j.val + 2 ≠ i.val by omega), eq_true h2.symm,
        eq_false (show j.val ≠ i.val by omega), eq_false (show j.val ≠ i.val + 1 by omega),
        eq_false (show j.val ≠ i.val + 2 by omega), ↓reduceIte, zero_add, add_zero]
    · by_cases h3 : i.val = j.val
      · have hij : i = j := Fin.ext h3
        subst hij
        rw [pentaMatrix_apply_diag]
        simp only [eq_false (show i.val + 2 ≠ i.val by omega),
          eq_false (show i.val + 1 ≠ i.val by omega), ↓reduceIte,
          eq_false (show i.val ≠ i.val + 1 by omega),
          eq_false (show i.val ≠ i.val + 2 by omega), zero_add, add_zero]
      · by_cases h4 : j.val = i.val + 1
        · rw [pentaMatrix_apply_superOne k a b M h4]
          simp only [eq_false (show j.val + 2 ≠ i.val by omega),
            eq_false (show j.val + 1 ≠ i.val by omega), eq_false (show j.val ≠ i.val by omega),
            eq_true h4, eq_false (show j.val ≠ i.val + 2 by omega), ↓reduceIte, zero_add, add_zero]
        · by_cases h5 : j.val = i.val + 2
          · rw [pentaMatrix_apply_superTwo k a b M h5]
            simp only [eq_false (show j.val + 2 ≠ i.val by omega),
              eq_false (show j.val + 1 ≠ i.val by omega), eq_false (show j.val ≠ i.val by omega),
              eq_false (show j.val ≠ i.val + 1 by omega), eq_true h5, ↓reduceIte, zero_add]
          · rw [pentaMatrix_apply_of_two_lt_abs k a b M (by omega)]
            simp only [eq_false (show j.val + 2 ≠ i.val by omega),
              eq_false (show j.val + 1 ≠ i.val by omega), eq_false (show j.val ≠ i.val by omega),
              eq_false (show j.val ≠ i.val + 1 by omega),
              eq_false (show j.val ≠ i.val + 2 by omega), ↓reduceIte, add_zero]

private lemma sum_fin_add_eq {α : Type*} [AddCommMonoid α] {n : ℕ}
    (i : Fin n) (d : ℕ) (c : α) :
    (∑ j : Fin n, if j.val + d = i.val then c else 0) = if d ≤ i.val then c else 0 := by
  by_cases hi : d ≤ i.val
  · simp only [hi, ↓reduceIte]
    rw [Finset.sum_eq_single ⟨i.val - d, by omega⟩]
    · simp [show i.val - d + d = i.val by omega]
    · intro j _ hj
      have hjv : j.val ≠ i.val - d := Fin.val_ne_of_ne hj
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi]
    exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)

private lemma sum_fin_eq_add {α : Type*} [AddCommMonoid α] {n : ℕ}
    (i : Fin n) (d : ℕ) (c : α) :
    (∑ j : Fin n, if j.val = i.val + d then c else 0) = if i.val + d < n then c else 0 := by
  by_cases hi : i.val + d < n
  · simp only [hi, ↓reduceIte]
    rw [Finset.sum_eq_single ⟨i.val + d, hi⟩]
    · simp
    · intro j _ hj
      have hjv : j.val ≠ i.val + d := Fin.val_ne_of_ne hj
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hjv
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi]
    exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)

private lemma pentaMatrix_mulVec_row_add_boundary (k a b : ℝ) (M : ℕ)
    (g : ℕ → ℂ) (i : Fin (M - 3)) :
    (pentaMatrix k a b M *ᵥ fun j ↦ g (j.val + 2)) i +
      (if i.val = 0 then
          recurCoeffNegTwo k a b (i.val + 2) * g 0 + recurCoeffNegOne a b (i.val + 2) * g 1
        else 0) +
      (if i.val = 1 then recurCoeffNegTwo k a b (i.val + 2) * g 1 else 0) +
      (if i.val + 5 = M then recurCoeffPosTwo k a b (i.val + 2) * g (M - 1) else 0) +
      (if i.val + 4 = M then
          recurCoeffPosOne a b (i.val + 2) * g (M - 1) +
            recurCoeffPosTwo k a b (i.val + 2) * g M
        else 0) =
      recurCoeffZero k a b (i.val + 2) * g (i.val + 2) +
        recurCoeffPosOne a b (i.val + 2) * g (i.val + 2 + 1) +
        recurCoeffNegOne a b (i.val + 2) * g (i.val + 2 - 1) +
        recurCoeffPosTwo k a b (i.val + 2) * g (i.val + 2 + 2) +
        recurCoeffNegTwo k a b (i.val + 2) * g (i.val + 2 - 2) := by
  have hsum : (pentaMatrix k a b M *ᵥ fun j ↦ g (j.val + 2)) i =
      (if 2 ≤ i.val then recurCoeffNegTwo k a b (i.val + 2) * g i.val else 0) +
      (if 1 ≤ i.val then recurCoeffNegOne a b (i.val + 2) * g (i.val + 1) else 0) +
      recurCoeffZero k a b (i.val + 2) * g (i.val + 2) +
      (if i.val + 1 < M - 3 then recurCoeffPosOne a b (i.val + 2) * g (i.val + 3) else 0) +
      (if i.val + 2 < M - 3 then recurCoeffPosTwo k a b (i.val + 2) * g (i.val + 4) else 0) := by
    rw [Matrix.mulVec, dotProduct]
    have hsplit : ∀ j : Fin (M - 3),
        pentaMatrix k a b M i j * g (j.val + 2) =
          (if j.val + 2 = i.val then recurCoeffNegTwo k a b (i.val + 2) * g i.val else 0) +
          (if j.val + 1 = i.val then recurCoeffNegOne a b (i.val + 2) * g (i.val + 1) else 0) +
          (if j.val = i.val then recurCoeffZero k a b (i.val + 2) * g (i.val + 2) else 0) +
          (if j.val = i.val + 1 then recurCoeffPosOne a b (i.val + 2) * g (i.val + 3) else 0) +
          (if j.val = i.val + 2 then
              recurCoeffPosTwo k a b (i.val + 2) * g (i.val + 4) else 0) := by
      intro j
      rw [pentaMatrix_eq_ite_sum]
      simp only [add_mul, ite_mul, zero_mul]
      congr 1
      · congr 1
        · congr 1
          · congr 1
            · by_cases h : j.val + 2 = i.val <;> simp [h]
            · by_cases h : j.val + 1 = i.val
              · simp [h, show j.val + 2 = i.val + 1 by omega]
              · simp [h]
          · by_cases h : j.val = i.val <;> simp [h]
        · by_cases h : j.val = i.val + 1 <;> simp [h]
      · by_cases h : j.val = i.val + 2 <;> simp [h]
    simp_rw [hsplit, Finset.sum_add_distrib]
    rw [sum_fin_add_eq i 2, sum_fin_add_eq i 1,
      show (∑ j : Fin (M - 3),
          if j.val = i.val then recurCoeffZero k a b (i.val + 2) * g (i.val + 2) else 0) =
        recurCoeffZero k a b (i.val + 2) * g (i.val + 2) by
        simpa [i.isLt] using sum_fin_eq_add i 0 (recurCoeffZero k a b (i.val + 2) * g (i.val + 2)),
      sum_fin_eq_add i 1, sum_fin_eq_add i 2]
  rw [hsum]
  have hi_lt : i.val < M - 3 := i.isLt
  have hm2 : (if 2 ≤ i.val then recurCoeffNegTwo k a b (i.val + 2) * g i.val else 0) +
      (if i.val = 0 then
        recurCoeffNegTwo k a b (i.val + 2) * g 0 + recurCoeffNegOne a b (i.val + 2) * g 1
      else 0) +
      (if i.val = 1 then recurCoeffNegTwo k a b (i.val + 2) * g 1 else 0) +
      (if 1 ≤ i.val then recurCoeffNegOne a b (i.val + 2) * g (i.val + 1) else 0) =
      recurCoeffNegOne a b (i.val + 2) * g (i.val + 2 - 1) +
        recurCoeffNegTwo k a b (i.val + 2) * g (i.val + 2 - 2) := by
    by_cases h0 : i.val = 0
    · simp [h0]; ring
    · by_cases h1 : i.val = 1
      · simp [h1]; ring
      · have h2 : 2 ≤ i.val := by omega
        simp only [h0, h1, h2, ↓reduceIte, show 1 ≤ i.val by omega,
          show i.val + 2 - 1 = i.val + 1 by omega, show i.val + 2 - 2 = i.val by omega]
        ring
  have hp2 : (if i.val + 1 < M - 3 then
          recurCoeffPosOne a b (i.val + 2) * g (i.val + 3) else 0) +
      (if i.val + 2 < M - 3 then
          recurCoeffPosTwo k a b (i.val + 2) * g (i.val + 4) else 0) +
      (if i.val + 5 = M then recurCoeffPosTwo k a b (i.val + 2) * g (M - 1) else 0) +
      (if i.val + 4 = M then
          recurCoeffPosOne a b (i.val + 2) * g (M - 1) +
            recurCoeffPosTwo k a b (i.val + 2) * g M
        else 0) =
      recurCoeffPosOne a b (i.val + 2) * g (i.val + 2 + 1) +
        recurCoeffPosTwo k a b (i.val + 2) * g (i.val + 2 + 2) := by
    by_cases h4 : i.val + 4 = M
    · have hc1 : ¬ i.val + 1 < M - 3 := by omega
      have hc2 : ¬ i.val + 2 < M - 3 := by omega
      have hc5 : i.val + 5 ≠ M := by omega
      simp [h4, hc1, hc2, hc5, show i.val + 2 + 1 = M - 1 by omega]
    · by_cases h5 : i.val + 5 = M
      · have hc1 : i.val + 1 < M - 3 := by omega
        have hc2 : ¬ i.val + 2 < M - 3 := by omega
        simp only [h4, h5, hc1, hc2, ↓reduceIte, show i.val + 3 = i.val + 2 + 1 by omega,
          show M - 1 = i.val + 2 + 2 by omega, add_zero]
      · have hc1 : i.val + 1 < M - 3 := by omega
        have hc2 : i.val + 2 < M - 3 := by omega
        simp [h4, h5, hc1, hc2, show i.val + 3 = i.val + 2 + 1 by omega,
          show i.val + 4 = i.val + 2 + 2 by omega]
  linear_combination hm2 + hp2

/-- **Equivalence with the inhomogeneous five-term recurrence**: for any sequences
`g, src : ℕ → ℂ` and any truncation `M : ℕ` (in particular `5 ≤ M`), solving
`pentaMatrix k a b M *ᵥ (fun i ↦ g (i.val + 2)) = pentaRHSForced ...` is equivalent to `g`
satisfying the forced five-term recurrence at every interior mode `2 ≤ m ≤ M - 2`. -/
theorem pentaMatrix_mulVec_eq_pentaRHSForced_iff (k a b : ℝ) (M : ℕ) (g src : ℕ → ℂ) :
    pentaMatrix k a b M *ᵥ (fun i ↦ g (i.val + 2)) =
        pentaRHSForced k a b M (g 0) (g 1) (g (M - 1)) (g M) src ↔
      ∀ m : ℕ, 2 ≤ m → m ≤ M - 2 →
        recurCoeffZero k a b m * g m + recurCoeffPosOne a b m * g (m + 1) +
          recurCoeffNegOne a b m * g (m - 1) + recurCoeffPosTwo k a b m * g (m + 2) +
          recurCoeffNegTwo k a b m * g (m - 2) = src m := by
  have hrow : ∀ i : Fin (M - 3),
      (pentaMatrix k a b M *ᵥ fun j ↦ g (j.val + 2)) i =
          pentaRHSForced k a b M (g 0) (g 1) (g (M - 1)) (g M) src i ↔
        recurCoeffZero k a b (i.val + 2) * g (i.val + 2) +
          recurCoeffPosOne a b (i.val + 2) * g (i.val + 2 + 1) +
          recurCoeffNegOne a b (i.val + 2) * g (i.val + 2 - 1) +
          recurCoeffPosTwo k a b (i.val + 2) * g (i.val + 2 + 2) +
          recurCoeffNegTwo k a b (i.val + 2) * g (i.val + 2 - 2) = src (i.val + 2) := by
    intro i
    have hid := pentaMatrix_mulVec_row_add_boundary k a b M g i
    simp only [pentaRHSForced_apply]
    constructor <;> intro h
    · linear_combination -hid + h
    · linear_combination hid + h
  constructor
  · intro hvec m hm2 hmM
    have hi : m - 2 < M - 3 := by omega
    have h1 := (hrow ⟨m - 2, hi⟩).mp (congrFun hvec ⟨m - 2, hi⟩)
    simpa [show m - 2 + 2 = m by omega] using h1
  · intro hrec
    ext i
    exact (hrow i).mpr (hrec (i.val + 2) (by omega) (by omega))

/-- **Equivalence with the homogeneous five-term recurrence**:
`pentaMatrix k a b M *ᵥ (fun i ↦ g (i.val + 2)) = pentaRHS ...` iff `g` satisfies the homogeneous
five-term recurrence for all `2 ≤ m ≤ M - 2`. -/
theorem pentaMatrix_mulVec_eq_pentaRHS_iff (k a b : ℝ) (M : ℕ) (g : ℕ → ℂ) :
    pentaMatrix k a b M *ᵥ (fun i ↦ g (i.val + 2)) =
        pentaRHS k a b M (g 0) (g 1) (g (M - 1)) (g M) ↔
      ∀ m : ℕ, 2 ≤ m → m ≤ M - 2 →
        recurCoeffZero k a b m * g m + recurCoeffPosOne a b m * g (m + 1) +
          recurCoeffNegOne a b m * g (m - 1) + recurCoeffPosTwo k a b m * g (m + 2) +
          recurCoeffNegTwo k a b m * g (m - 2) = 0 := by
  simpa [pentaRHS_def] using pentaMatrix_mulVec_eq_pentaRHSForced_iff k a b M g 0

/-- **Recovery / uniqueness corollary**: whenever `pentaMatrix k a b M` is a unit and `g`
satisfies the forced five-term recurrence on `2 ≤ m ≤ M - 2`, multiplying `pentaRHSForced` on the
left by `(pentaMatrix k a b M)⁻¹` recovers `fun i ↦ g (i.val + 2)`. -/
theorem inv_mulVec_pentaRHSForced_eq {k a b : ℝ} {M : ℕ}
    (hunit : IsUnit (pentaMatrix k a b M)) (g src : ℕ → ℂ)
    (hrec : ∀ m : ℕ, 2 ≤ m → m ≤ M - 2 →
      recurCoeffZero k a b m * g m + recurCoeffPosOne a b m * g (m + 1) +
        recurCoeffNegOne a b m * g (m - 1) + recurCoeffPosTwo k a b m * g (m + 2) +
        recurCoeffNegTwo k a b m * g (m - 2) = src m) :
    (pentaMatrix k a b M)⁻¹ *ᵥ
        pentaRHSForced k a b M (g 0) (g 1) (g (M - 1)) (g M) src =
      fun i ↦ g (i.val + 2) := by
  have heq := (pentaMatrix_mulVec_eq_pentaRHSForced_iff k a b M g src).mpr hrec
  have hdet : IsUnit (pentaMatrix k a b M).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hunit
  calc (pentaMatrix k a b M)⁻¹ *ᵥ
        pentaRHSForced k a b M (g 0) (g 1) (g (M - 1)) (g M) src
      = (pentaMatrix k a b M)⁻¹ *ᵥ (pentaMatrix k a b M *ᵥ fun i ↦ g (i.val + 2)) := by rw [← heq]
    _ = ((pentaMatrix k a b M)⁻¹ * pentaMatrix k a b M) *ᵥ fun i ↦ g (i.val + 2) := by
        rw [Matrix.mulVec_mulVec]
    _ = fun i ↦ g (i.val + 2) := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- Homogeneous recovery corollary: for a unit pentadiagonal matrix, `(pentaMatrix k a b M)⁻¹ *ᵥ
pentaRHS ...` uniquely recovers the interior Fourier modes `g (i.val + 2)`. -/
theorem inv_mulVec_pentaRHS_eq {k a b : ℝ} {M : ℕ}
    (hunit : IsUnit (pentaMatrix k a b M)) (g : ℕ → ℂ)
    (hrec : ∀ m : ℕ, 2 ≤ m → m ≤ M - 2 →
      recurCoeffZero k a b m * g m + recurCoeffPosOne a b m * g (m + 1) +
        recurCoeffNegOne a b m * g (m - 1) + recurCoeffPosTwo k a b m * g (m + 2) +
        recurCoeffNegTwo k a b m * g (m - 2) = 0) :
    (pentaMatrix k a b M)⁻¹ *ᵥ
        pentaRHS k a b M (g 0) (g 1) (g (M - 1)) (g M) =
      fun i ↦ g (i.val + 2) :=
  inv_mulVec_pentaRHSForced_eq hunit g 0 hrec

/-! ### Strict diagonal dominance and unconditional low-frequency invertibility -/

/-- Any complex square matrix that is strictly row diagonally dominant is a unit. -/
theorem isUnit_of_strictDiagDominant {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ i : Fin n, ∑ j ∈ Finset.univ.erase i, ‖A i j‖ < ‖A i i‖) : IsUnit A :=
  ((Matrix.isStrictlyRowDiagDominant_iff).mpr hA).isUnit

private lemma norm_recurCoeffPosOne_add_negOne (a b : ℝ) (ha : 0 < a) {m : ℕ} (hm : 2 ≤ m) :
    ‖recurCoeffPosOne a b m‖ + ‖recurCoeffNegOne a b m‖ = |b| / a := by
  rw [recurCoeffPosOne_def, recurCoeffNegOne_def]
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hp : 0 < (2 * (m : ℝ) + 1) / (4 * (m : ℝ)) := by positivity
  have hn : 0 < (2 * (m : ℝ) - 1) / (4 * (m : ℝ)) := by
    have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
    exact div_pos (by linarith) (by positivity)
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg, abs_div,
    abs_of_pos ha, abs_of_pos hp, abs_of_pos hn]
  have hsum : (2 * (m : ℝ) + 1) / (4 * (m : ℝ)) + (2 * (m : ℝ) - 1) / (4 * (m : ℝ)) = 1 := by
    field_simp; ring
  calc |b| / a * ((2 * (m : ℝ) + 1) / (4 * (m : ℝ))) +
        |b| / a * ((2 * (m : ℝ) - 1) / (4 * (m : ℝ)))
      = |b| / a * ((2 * (m : ℝ) + 1) / (4 * (m : ℝ)) +
          (2 * (m : ℝ) - 1) / (4 * (m : ℝ))) := by ring
    _ = |b| / a := by rw [hsum, mul_one]

private lemma norm_recurCoeffPosTwo_add_negTwo (k a b : ℝ) (ha : 0 < a) {m : ℕ} (hm : 2 ≤ m) :
    ‖recurCoeffPosTwo k a b m‖ + ‖recurCoeffNegTwo k a b m‖ =
      k ^ 2 * b ^ 2 / (8 * a * ((m : ℝ) ^ 2 - 1)) := by
  rw [recurCoeffPosTwo_def, recurCoeffNegTwo_def, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs]
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hden1 : 0 < 16 * a * (m : ℝ) * ((m : ℝ) + 1) := by positivity
  have hden2 : 0 < 16 * a * (m : ℝ) * ((m : ℝ) - 1) :=
    mul_pos (by positivity) (by linarith)
  have hnum : 0 ≤ k ^ 2 * b ^ 2 := by positivity
  rw [abs_div, abs_div, abs_of_nonneg hnum, abs_of_pos hden1, abs_of_pos hden2]
  have hm0 : (m : ℝ) ≠ 0 := by linarith
  have hm_sub : (m : ℝ) - 1 ≠ 0 := by linarith
  have hm_add : (m : ℝ) + 1 ≠ 0 := by linarith
  have hm_sq : (m : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  field_simp
  ring

private lemma sum_erase_add_eq {α : Type*} [AddCommMonoid α] {n : ℕ}
    (i : Fin n) {d : ℕ} (hd : 0 < d) (c : α) :
    (∑ j ∈ Finset.univ.erase i, if j.val + d = i.val then c else 0) =
      if d ≤ i.val then c else 0 := by
  have hzero : (if i.val + d = i.val then c else 0) = 0 :=
    ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
  have hadd := Finset.add_sum_erase Finset.univ
    (fun j : Fin n ↦ if j.val + d = i.val then c else 0) (Finset.mem_univ i)
  rw [hzero, zero_add] at hadd
  rw [hadd]
  exact sum_fin_add_eq i d c

private lemma sum_erase_eq_add {α : Type*} [AddCommMonoid α] {n : ℕ}
    (i : Fin n) {d : ℕ} (hd : 0 < d) (c : α) :
    (∑ j ∈ Finset.univ.erase i, if j.val = i.val + d then c else 0) =
      if i.val + d < n then c else 0 := by
  have hzero : (if i.val = i.val + d then c else 0) = 0 :=
    ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
  have hadd := Finset.add_sum_erase Finset.univ
    (fun j : Fin n ↦ if j.val = i.val + d then c else 0) (Finset.mem_univ i)
  rw [hzero, zero_add] at hadd
  rw [hadd]
  exact sum_fin_eq_add i d c

private lemma sum_erase_norm_pentaMatrix_eq_ite (k a b : ℝ) (M : ℕ) (i : Fin (M - 3)) :
    ∑ j ∈ Finset.univ.erase i, ‖pentaMatrix k a b M i j‖ =
      (if 2 ≤ i.val then ‖recurCoeffNegTwo k a b (i.val + 2)‖ else 0) +
      (if 1 ≤ i.val then ‖recurCoeffNegOne a b (i.val + 2)‖ else 0) +
      (if i.val + 1 < M - 3 then ‖recurCoeffPosOne a b (i.val + 2)‖ else 0) +
      (if i.val + 2 < M - 3 then ‖recurCoeffPosTwo k a b (i.val + 2)‖ else 0) := by
  let m := i.val + 2
  have hsplit : ∀ j ∈ Finset.univ.erase i,
      ‖pentaMatrix k a b M i j‖ =
        (if j.val + 2 = i.val then ‖recurCoeffNegTwo k a b m‖ else 0) +
        (if j.val + 1 = i.val then ‖recurCoeffNegOne a b m‖ else 0) +
        (if j.val = i.val + 1 then ‖recurCoeffPosOne a b m‖ else 0) +
        (if j.val = i.val + 2 then ‖recurCoeffPosTwo k a b m‖ else 0) := by
    intro j hj
    have hne : j ≠ i := (Finset.mem_erase.mp hj).1
    have hji : j.val ≠ i.val := Fin.val_ne_of_ne hne
    rw [pentaMatrix_eq_ite_sum]
    split_ifs with h1 h2 h3 h4 h5
    all_goals try omega
    all_goals simp [m]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib]
  rw [sum_erase_add_eq i (by omega : 0 < 2), sum_erase_add_eq i (by omega : 0 < 1),
    sum_erase_eq_add i (by omega : 0 < 1), sum_erase_eq_add i (by omega : 0 < 2)]

/-- Exact off-diagonal row-sum formula on interior rows (`2 ≤ i.val` and `i.val + 5 < M`) of
`pentaMatrix k a b M` for `0 < a`. -/
theorem sum_erase_norm_pentaMatrix_eq_of_interior {k a b : ℝ} (ha : 0 < a) {M : ℕ}
    {i : Fin (M - 3)} (hi2 : 2 ≤ i.val) (hiM : i.val + 5 < M) :
    ∑ j ∈ Finset.univ.erase i, ‖pentaMatrix k a b M i j‖ =
      |b| / a + k ^ 2 * b ^ 2 / (8 * a * (((i.val + 2 : ℕ) : ℝ) ^ 2 - 1)) := by
  rw [sum_erase_norm_pentaMatrix_eq_ite]
  have hm : 2 ≤ i.val + 2 := by omega
  simp only [hi2, show 1 ≤ i.val by omega, show i.val + 1 < M - 3 by omega,
    show i.val + 2 < M - 3 by omega, ↓reduceIte]
  calc ‖recurCoeffNegTwo k a b (i.val + 2)‖ + ‖recurCoeffNegOne a b (i.val + 2)‖ +
        ‖recurCoeffPosOne a b (i.val + 2)‖ + ‖recurCoeffPosTwo k a b (i.val + 2)‖
      = (‖recurCoeffPosOne a b (i.val + 2)‖ + ‖recurCoeffNegOne a b (i.val + 2)‖) +
          (‖recurCoeffPosTwo k a b (i.val + 2)‖ + ‖recurCoeffNegTwo k a b (i.val + 2)‖) := by
          ring
    _ = |b| / a + k ^ 2 * b ^ 2 / (8 * a * (((i.val + 2 : ℕ) : ℝ) ^ 2 - 1)) := by
        rw [norm_recurCoeffPosOne_add_negOne a b ha hm,
          norm_recurCoeffPosTwo_add_negTwo k a b ha hm]

/-- Exact upper bound on every off-diagonal row sum of `pentaMatrix k a b M` for `0 < a`. -/
theorem sum_erase_norm_pentaMatrix_le {k a b : ℝ} (ha : 0 < a) (M : ℕ) (i : Fin (M - 3)) :
    ∑ j ∈ Finset.univ.erase i, ‖pentaMatrix k a b M i j‖ ≤
      |b| / a + k ^ 2 * b ^ 2 / (8 * a * (((i.val + 2 : ℕ) : ℝ) ^ 2 - 1)) := by
  let m := i.val + 2
  have hm : 2 ≤ m := by omega
  rw [sum_erase_norm_pentaMatrix_eq_ite]
  have hle_ite : ∀ (p : Prop) [Decidable p] {x : ℝ}, 0 ≤ x → (if p then x else 0) ≤ x := by
    intro p _ x hx
    by_cases hp : p
    · simp [hp]
    · simp [hp, hx]
  have hle1 : (if 2 ≤ i.val then ‖recurCoeffNegTwo k a b m‖ else 0) ≤
      ‖recurCoeffNegTwo k a b m‖ := hle_ite _ (norm_nonneg _)
  have hle2 : (if 1 ≤ i.val then ‖recurCoeffNegOne a b m‖ else 0) ≤
      ‖recurCoeffNegOne a b m‖ := hle_ite _ (norm_nonneg _)
  have hle3 : (if i.val + 1 < M - 3 then ‖recurCoeffPosOne a b m‖ else 0) ≤
      ‖recurCoeffPosOne a b m‖ := hle_ite _ (norm_nonneg _)
  have hle4 : (if i.val + 2 < M - 3 then ‖recurCoeffPosTwo k a b m‖ else 0) ≤
      ‖recurCoeffPosTwo k a b m‖ := hle_ite _ (norm_nonneg _)
  calc (if 2 ≤ i.val then ‖recurCoeffNegTwo k a b m‖ else 0) +
        (if 1 ≤ i.val then ‖recurCoeffNegOne a b m‖ else 0) +
        (if i.val + 1 < M - 3 then ‖recurCoeffPosOne a b m‖ else 0) +
        (if i.val + 2 < M - 3 then ‖recurCoeffPosTwo k a b m‖ else 0)
      ≤ ‖recurCoeffNegTwo k a b m‖ + ‖recurCoeffNegOne a b m‖ +
          ‖recurCoeffPosOne a b m‖ + ‖recurCoeffPosTwo k a b m‖ := by gcongr
    _ = (‖recurCoeffPosOne a b m‖ + ‖recurCoeffNegOne a b m‖) +
          (‖recurCoeffPosTwo k a b m‖ + ‖recurCoeffNegTwo k a b m‖) := by ring
    _ = |b| / a + k ^ 2 * b ^ 2 / (8 * a * ((m : ℝ) ^ 2 - 1)) := by
        rw [norm_recurCoeffPosOne_add_negOne a b ha hm,
          norm_recurCoeffPosTwo_add_negTwo k a b ha hm]

/-- `Matrix.offDiagRowSum` bound for `pentaMatrix k a b M` when `0 < a`. -/
theorem offDiagRowSum_pentaMatrix_le {k a b : ℝ} (ha : 0 < a) (M : ℕ) (i : Fin (M - 3)) :
    (pentaMatrix k a b M).offDiagRowSum i ≤
      |b| / a + k ^ 2 * b ^ 2 / (8 * a * (((i.val + 2 : ℕ) : ℝ) ^ 2 - 1)) := by
  rw [Matrix.offDiagRowSum_def]
  exact sum_erase_norm_pentaMatrix_le ha M i

/-- Strict row diagonal dominance of `pentaMatrix k a b M` for all `M` in the low-frequency
regime $k^2 b^2 < 12 a (1 - |b| / a)$ with $0 < a$ and $|b| < a$. -/
theorem strictDiagDominant_pentaMatrix {k a b : ℝ} (ha : 0 < a) (hba : |b| < a)
    (hk : k ^ 2 * b ^ 2 < 12 * a * (1 - |b| / a)) (M : ℕ) :
    ∀ i : Fin (M - 3),
      ∑ j ∈ Finset.univ.erase i, ‖pentaMatrix k a b M i j‖ < ‖pentaMatrix k a b M i i‖ := by
  intro i
  set m : ℕ := i.val + 2
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast (by omega : 2 ≤ m)
  have hm_sq : (3 : ℝ) ≤ (m : ℝ) ^ 2 - 1 := by nlinarith
  have hden_pos : 0 < 8 * a * ((m : ℝ) ^ 2 - 1) := by nlinarith
  have h4pos : 0 < 4 * a * ((m : ℝ) ^ 2 - 1) := by nlinarith
  have hba_div : |b| / a < 1 := (div_lt_one ha).mpr hba
  have hterm_lt : k ^ 2 * b ^ 2 / (4 * a * ((m : ℝ) ^ 2 - 1)) < 1 - |b| / a := by
    rw [div_lt_iff₀ h4pos]
    have h12 : 12 * a ≤ 4 * a * ((m : ℝ) ^ 2 - 1) := by nlinarith
    have hnonneg : 0 ≤ 1 - |b| / a := by linarith
    nlinarith
  have hhalf : k ^ 2 * b ^ 2 / (8 * a * ((m : ℝ) ^ 2 - 1)) =
      (1 / 2) * (k ^ 2 * b ^ 2 / (4 * a * ((m : ℝ) ^ 2 - 1))) := by
    have h8 : 8 * a * ((m : ℝ) ^ 2 - 1) ≠ 0 := hden_pos.ne'
    have h4 : 4 * a * ((m : ℝ) ^ 2 - 1) ≠ 0 := h4pos.ne'
    field_simp
    ring
  have hdiag_pos : 0 < 1 - k ^ 2 * b ^ 2 / (8 * a * ((m : ℝ) ^ 2 - 1)) := by
    linarith [show (0 : ℝ) ≤ |b| / a from by positivity]
  have hdiag_norm : ‖pentaMatrix k a b M i i‖ =
      1 - k ^ 2 * b ^ 2 / (8 * a * ((m : ℝ) ^ 2 - 1)) := by
    rw [pentaMatrix_apply_diag, recurCoeffZero_def, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hdiag_pos]
  calc ∑ j ∈ Finset.univ.erase i, ‖pentaMatrix k a b M i j‖
      ≤ |b| / a + k ^ 2 * b ^ 2 / (8 * a * ((m : ℝ) ^ 2 - 1)) :=
        sum_erase_norm_pentaMatrix_le ha M i
    _ < 1 - k ^ 2 * b ^ 2 / (8 * a * ((m : ℝ) ^ 2 - 1)) := by linarith
    _ = ‖pentaMatrix k a b M i i‖ := hdiag_norm.symm

/-- `Matrix.IsStrictlyRowDiagDominant` form of `strictDiagDominant_pentaMatrix`. -/
theorem isStrictlyRowDiagDominant_pentaMatrix {k a b : ℝ} (ha : 0 < a) (hba : |b| < a)
    (hk : k ^ 2 * b ^ 2 < 12 * a * (1 - |b| / a)) (M : ℕ) :
    (pentaMatrix k a b M).IsStrictlyRowDiagDominant :=
  (Matrix.isStrictlyRowDiagDominant_iff).mpr (strictDiagDominant_pentaMatrix ha hba hk M)

/-- Unconditional invertibility of `pentaMatrix k a b M` for all `M` in the low-frequency regime
$k^2 b^2 < 12 a (1 - |b| / a)$ with $0 < a$ and $|b| < a$. -/
theorem isUnit_pentaMatrix_of_lowFreq {k a b : ℝ} (ha : 0 < a) (hba : |b| < a)
    (hk : k ^ 2 * b ^ 2 < 12 * a * (1 - |b| / a)) (M : ℕ) :
    IsUnit (pentaMatrix k a b M) :=
  isUnit_of_strictDiagDominant (strictDiagDominant_pentaMatrix ha hba hk M)

/-- Unconditional invertibility of `pentaMatrix 0 a b M` at zero frequency ($k = 0$) whenever
$0 < a$ and $|b| < a$. -/
theorem isUnit_pentaMatrix_zero_freq {a b : ℝ} (ha : 0 < a) (hba : |b| < a) (M : ℕ) :
    IsUnit (pentaMatrix 0 a b M) := by
  refine isUnit_pentaMatrix_of_lowFreq ha hba ?_ M
  have h1 : 0 < 1 - |b| / a := sub_pos.mpr ((div_lt_one ha).mpr hba)
  simpa using mul_pos (by positivity : (0 : ℝ) < 12 * a) h1

/-- Coordinate-level low-frequency invertibility using `refRadius`, `singularityParam`, and
`dimlessKappa` from `Basic.lean`. -/
theorem isUnit_pentaMatrix_of_coord_lowFreq {k r z r' z' : ℝ}
    (hr : 0 ≤ r) (hr' : 0 ≤ r') (hsep : (r, z) ≠ (r', z'))
    (hlow : singularityParam r z r' z' ^ 2 * dimlessKappa k r z r' z' ^ 2 <
      12 * (1 - singularityParam r z r' z')) (M : ℕ) :
    IsUnit (pentaMatrix k (refRadius r z r' z' ^ 2) (2 * r * r') M) := by
  have hRpos : 0 < refRadius r z r' z' := refRadius_pos (Or.inl hsep)
  have ha : 0 < refRadius r z r' z' ^ 2 := sq_pos_of_pos hRpos
  have hα0 : 0 ≤ singularityParam r z r' z' := singularityParam_nonneg hr hr' z z'
  have hα1 : singularityParam r z r' z' < 1 := singularityParam_lt_one hsep
  have hb_nonneg : 0 ≤ 2 * r * r' := by positivity
  have hb_eq : 2 * r * r' = singularityParam r z r' z' * refRadius r z r' z' ^ 2 := by
    rw [singularityParam_def]; field_simp
  have hdiv : |2 * r * r'| / refRadius r z r' z' ^ 2 = singularityParam r z r' z' := by
    rw [abs_of_nonneg hb_nonneg, hb_eq]
    field_simp
  have hba : |2 * r * r'| < refRadius r z r' z' ^ 2 := by
    rw [← div_lt_one ha, hdiv]
    exact hα1
  refine isUnit_pentaMatrix_of_lowFreq ha hba ?_ M
  rw [dimlessKappa_def] at hlow
  rw [hdiv, hb_eq]
  have hmul : k ^ 2 * (singularityParam r z r' z' * refRadius r z r' z' ^ 2) ^ 2 =
      refRadius r z r' z' ^ 2 *
        (singularityParam r z r' z' ^ 2 * (k * refRadius r z r' z') ^ 2) := by ring
  rw [hmul]
  nlinarith

/-- Concrete non-degenerate coordinate witness at `(r, z, r', z', k, M) = (2, 3, 3, 2, 1/10, 6)`:
`refRadius^2 = 14`, `2 r r' = 12`, `singularityParam = 6 / 7`, and `pentaMatrix` is strictly row
diagonally dominant and a unit. -/
theorem isUnit_pentaMatrix_witness :
    let r : ℝ := 2
    let z : ℝ := 3
    let r' : ℝ := 3
    let z' : ℝ := 2
    let k : ℝ := 1 / 10
    let M : ℕ := 6
    let a : ℝ := refRadius r z r' z' ^ 2
    let b : ℝ := 2 * r * r'
    a = 14 ∧ b = 12 ∧ singularityParam r z r' z' = 6 / 7 ∧
      (pentaMatrix k a b M).IsStrictlyRowDiagDominant ∧ IsUnit (pentaMatrix k a b M) := by
  dsimp only
  have ha_eq : refRadius 2 3 3 2 ^ 2 = 14 := by
    rw [refRadius_sq]
    norm_num
  have hb_eq : (2 : ℝ) * 2 * 3 = 12 := by norm_num
  have hα_eq : singularityParam 2 3 3 2 = 6 / 7 := by
    rw [singularityParam_def, ha_eq]
    norm_num
  have hsep : ((2 : ℝ), (3 : ℝ)) ≠ (3, 2) := by norm_num
  have hlow : singularityParam 2 3 3 2 ^ 2 * dimlessKappa (1 / 10) 2 3 3 2 ^ 2 <
      12 * (1 - singularityParam 2 3 3 2) := by
    rw [hα_eq, dimlessKappa_def]
    calc (6 / 7 : ℝ) ^ 2 * ((1 / 10 : ℝ) * refRadius 2 3 3 2) ^ 2
        = (6 / 7 : ℝ) ^ 2 * ((1 / 10 : ℝ) ^ 2 * refRadius 2 3 3 2 ^ 2) := by ring
      _ = (6 / 7 : ℝ) ^ 2 * ((1 / 10 : ℝ) ^ 2 * 14) := by rw [ha_eq]
      _ < 12 * (1 - 6 / 7) := by norm_num
  have ha : (0 : ℝ) < refRadius 2 3 3 2 ^ 2 := by rw [ha_eq]; norm_num
  have hba : |(2 : ℝ) * 2 * 3| < refRadius 2 3 3 2 ^ 2 := by rw [ha_eq, hb_eq]; norm_num
  have hkb : (1 / 10 : ℝ) ^ 2 * ((2 : ℝ) * 2 * 3) ^ 2 <
      12 * refRadius 2 3 3 2 ^ 2 * (1 - |(2 : ℝ) * 2 * 3| / refRadius 2 3 3 2 ^ 2) := by
    rw [ha_eq, hb_eq]; norm_num
  exact ⟨ha_eq, hb_eq, hα_eq,
    isStrictlyRowDiagDominant_pentaMatrix ha hba hkb 6,
    isUnit_pentaMatrix_of_coord_lowFreq (by norm_num) (by norm_num) hsep hlow 6⟩

/-! ### Banded Givens QR factorization and bandwidth bound -/

section BandedGivensQR

private lemma givensMatrix_mul_apply_of_ne {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {p q i : Fin n} (hip : i ≠ p) (hiq : i ≠ q) (c s : 𝕜)
    (B : Matrix (Fin n) (Fin n) 𝕜) (j : Fin n) :
    (Matrix.givensMatrix p q c s * B) i j = B i j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · rw [Matrix.givensMatrix_apply_of_ne_row hip hiq]; simp
  · intro k _ hk
    rw [Matrix.givensMatrix_apply_of_ne_row hip hiq, ite_eq_right_iff.mpr fun h ↦ absurd h hk.symm,
      zero_mul]
  · intro hmem; exact absurd (Finset.mem_univ i) hmem

private lemma givensMatrix_mul_apply_left {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {p q : Fin n} (hpq : p ≠ q) (c s : 𝕜) (B : Matrix (Fin n) (Fin n) 𝕜) (j : Fin n) :
    (Matrix.givensMatrix p q c s * B) p j = c * B p j + s * B q j := by
  rw [Matrix.mul_apply]
  have hsub : ({p, q} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_pair hpq, Matrix.givensMatrix_apply_pp, Matrix.givensMatrix_apply_pq hpq]
  · intro k _ hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    rw [Matrix.givensMatrix_apply_of_ne_col hk.1 hk.2,
      ite_eq_right_iff.mpr fun h ↦ absurd h (Ne.symm hk.1), zero_mul]

private lemma givensMatrix_mul_apply_right {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {p q : Fin n} (hpq : p ≠ q) (c s : 𝕜) (B : Matrix (Fin n) (Fin n) 𝕜) (j : Fin n) :
    (Matrix.givensMatrix p q c s * B) q j = -star s * B p j + star c * B q j := by
  rw [Matrix.mul_apply]
  have hsub : ({p, q} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_pair hpq, Matrix.givensMatrix_apply_qp hpq, Matrix.givensMatrix_apply_qq hpq]
  · intro k _ hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    rw [Matrix.givensMatrix_apply_of_ne_col hk.1 hk.2,
      ite_eq_right_iff.mpr fun h ↦ absurd h (Ne.symm hk.2), zero_mul]

private def BandElimInv {𝕜 : Type*} [Zero 𝕜] {n : ℕ}
    (l u k : ℕ) (B : Matrix (Fin n) (Fin n) 𝕜) : Prop :=
  (∀ i j : Fin n, j.val < k → j.val < i.val → B i j = 0) ∧
  (∀ i j : Fin n, i.val < k → (j : ℤ) - (i : ℤ) > (l + u : ℕ) → B i j = 0) ∧
  (∀ i j : Fin n, k ≤ i.val → (j : ℤ) - (i : ℤ) > (u : ℕ) → B i j = 0) ∧
  (∀ i j : Fin n, (i : ℤ) - (j : ℤ) > (l : ℕ) → B i j = 0)

private def ColElimInv {𝕜 : Type*} [Zero 𝕜] {n : ℕ}
    (l u k t : ℕ) (B : Matrix (Fin n) (Fin n) 𝕜) : Prop :=
  (∀ i j : Fin n, j.val < k → j.val < i.val → B i j = 0) ∧
  (∀ i : Fin n, ∀ hk : k < n, k < i.val → i.val ≤ k + t → B i ⟨k, hk⟩ = 0) ∧
  (∀ i j : Fin n, i.val < k → (j : ℤ) - (i : ℤ) > (l + u : ℕ) → B i j = 0) ∧
  (∀ j : Fin n, ∀ hk : k < n, (j : ℤ) - (k : ℤ) > (t + u : ℕ) → B ⟨k, hk⟩ j = 0) ∧
  (∀ i j : Fin n, k < i.val → (j : ℤ) - (i : ℤ) > (u : ℕ) → B i j = 0) ∧
  (∀ i j : Fin n, (i : ℤ) - (j : ℤ) > (l : ℕ) → B i j = 0)

private lemma colElimInv_zero_of_bandElimInv {𝕜 : Type*} [Zero 𝕜] {n l u k : ℕ}
    {B : Matrix (Fin n) (Fin n) 𝕜} (hB : BandElimInv l u k B) : ColElimInv l u k 0 B :=
  ⟨hB.1, fun _ _ h1 h2 ↦ by omega, hB.2.1,
    fun j hk hj ↦ hB.2.2.1 ⟨k, hk⟩ j le_rfl (by simp only [zero_add] at hj ⊢; exact hj),
    fun i j hi hj ↦ hB.2.2.1 i j hi.le hj, hB.2.2.2⟩

private lemma bandElimInv_succ_of_colElimInv {𝕜 : Type*} [Zero 𝕜] {n l u k : ℕ}
    (hk : k < n) {B : Matrix (Fin n) (Fin n) 𝕜} (hB : ColElimInv l u k l B) :
    BandElimInv l u (k + 1) B := by
  refine ⟨fun i j hj hji ↦ ?_, fun i j hi hj ↦ ?_,
    fun i j hi hj ↦ hB.2.2.2.2.1 i j (by omega) hj, hB.2.2.2.2.2⟩
  · by_cases hjk : j.val < k
    · exact hB.1 i j hjk hji
    · have hj_eq : j = ⟨k, hk⟩ := Fin.ext (show j.val = k by omega)
      subst hj_eq
      by_cases hil : i.val ≤ k + l
      · exact hB.2.1 i hk hji hil
      · exact hB.2.2.2.2.2 i ⟨k, hk⟩ (by dsimp; omega)
  · by_cases hik : i.val < k
    · exact hB.2.2.1 i j hik hj
    · have hi_eq : i = ⟨k, hk⟩ := Fin.ext (show i.val = k by omega)
      subst hi_eq
      exact hB.2.2.2.1 j hk (by dsimp at hj; exact hj)

private lemma colElimInv_step {𝕜 : Type*} [RCLike 𝕜] {n l u k t : ℕ}
    (hk : k < n) (ht1 : t + 1 ≤ l) {B : Matrix (Fin n) (Fin n) 𝕜}
    (hB : ColElimInv l u k t B) :
    ∃ G ∈ Matrix.unitaryGroup (Fin n) 𝕜, ColElimInv l u k (t + 1) (G * B) := by
  rcases hB with ⟨htri_lt, hcol_zero, hupper_lt, hupper_piv, hupper_gt, hlower_all⟩
  by_cases hkt : k + (t + 1) < n
  · let p : Fin n := ⟨k, hk⟩
    let q : Fin n := ⟨k + (t + 1), hkt⟩
    have hpq : p ≠ q := Fin.ne_of_val_ne (by dsimp [p, q]; omega)
    let c : 𝕜 := Matrix.givensCos (B p p) (B q p)
    let s : 𝕜 := Matrix.givensSin (B p p) (B q p)
    let G : Matrix (Fin n) (Fin n) 𝕜 := Matrix.givensMatrix p q c s
    have hG : G ∈ Matrix.unitaryGroup (Fin n) 𝕜 :=
      Matrix.givensMatrix_mem_unitaryGroup hpq
        (Matrix.norm_sq_givensCos_add_norm_sq_givensSin (B p p) (B q p))
    refine ⟨G, hG, ?_⟩
    have h_tri : ∀ i j : Fin n, j.val < k → j.val < i.val → (G * B) i j = 0 := by
      intro i j hj hji
      have hBp : B p j = 0 := htri_lt p j hj (by dsimp [p]; omega)
      have hBq : B q j = 0 := htri_lt q j hj (by dsimp [q]; omega)
      by_cases hip : i = p
      · subst hip; rw [givensMatrix_mul_apply_left hpq, hBp, hBq, mul_zero, mul_zero, add_zero]
      · by_cases hiq : i = q
        · subst hiq; rw [givensMatrix_mul_apply_right hpq, hBp, hBq, mul_zero, mul_zero, add_zero]
        · rw [givensMatrix_mul_apply_of_ne hip hiq]; exact htri_lt i j hj hji
    refine ⟨h_tri, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hk' hki hi_le
      have hne_p : i ≠ p := Fin.ne_of_val_ne (by dsimp [p]; omega)
      by_cases hiq : i = q
      · subst hiq
        rw [show (⟨k, hk'⟩ : Fin n) = p from rfl, givensMatrix_mul_apply_right hpq]
        exact Matrix.neg_star_givensSin_mul_add_star_givensCos_mul (B p p) (B q p)
      · rw [givensMatrix_mul_apply_of_ne hne_p hiq]
        have hi_le' : i.val ≤ k + t := by
          have : i.val ≠ q.val := fun h ↦ hiq (Fin.ext h)
          dsimp [q] at this
          omega
        exact hcol_zero i hk' hki hi_le'
    · intro i j hi hj
      have hip : i ≠ p := Fin.ne_of_val_ne (by dsimp [p]; omega)
      have hiq : i ≠ q := Fin.ne_of_val_ne (by dsimp [q]; omega)
      rw [givensMatrix_mul_apply_of_ne hip hiq]
      exact hupper_lt i j hi hj
    · intro j hk' hj
      rw [show (⟨k, hk'⟩ : Fin n) = p from rfl, givensMatrix_mul_apply_left hpq]
      have hBp : B p j = 0 := hupper_piv j hk' (by omega)
      have hBq : B q j = 0 := hupper_gt q j (by dsimp [q]; omega) (by dsimp [q]; omega)
      rw [hBp, hBq, mul_zero, mul_zero, add_zero]
    · intro i j hki hj
      have hip : i ≠ p := Fin.ne_of_val_ne (by dsimp [p]; omega)
      by_cases hiq : i = q
      · subst hiq
        rw [givensMatrix_mul_apply_right hpq]
        have hBp : B p j = 0 := hupper_piv j hk (by dsimp [q] at hj; omega)
        have hBq : B q j = 0 := hupper_gt q j (by dsimp [q]; omega) hj
        rw [hBp, hBq, mul_zero, mul_zero, add_zero]
      · rw [givensMatrix_mul_apply_of_ne hip hiq]
        exact hupper_gt i j hki hj
    · intro i j hij
      by_cases hip : i = p
      · subst hip
        have hj : j.val < k := by dsimp [p] at hij; omega
        exact h_tri p j hj (by dsimp [p] at hij ⊢; omega)
      · by_cases hiq : i = q
        · subst hiq
          have hj : j.val < k := by dsimp [q] at hij; omega
          exact h_tri q j hj (by dsimp [q] at hij ⊢; omega)
        · rw [givensMatrix_mul_apply_of_ne hip hiq]
          exact hlower_all i j hij
  · refine ⟨1, Submonoid.one_mem _, ?_⟩
    rw [Matrix.one_mul]
    exact ⟨htri_lt, fun i hk' hki hi_le ↦ hcol_zero i hk' hki (by omega),
      hupper_lt, fun j hk' hj ↦ hupper_piv j hk' (by omega), hupper_gt, hlower_all⟩

private lemma exists_banded_col_elim {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (l u k t : ℕ) (hk : k < n) (ht : t ≤ l) (B : Matrix (Fin n) (Fin n) 𝕜)
    (hB : BandElimInv l u k B) :
    ∃ Q ∈ Matrix.unitaryGroup (Fin n) 𝕜, ∃ B' : Matrix (Fin n) (Fin n) 𝕜,
      ColElimInv l u k t B' ∧ B = Q * B' := by
  induction t with
  | zero => exact ⟨1, Submonoid.one_mem _, B, colElimInv_zero_of_bandElimInv hB, by simp⟩
  | succ t ih =>
    obtain ⟨Q₀, hQ₀, B₀, hB₀, hfac₀⟩ := ih (Nat.le_of_succ_le ht)
    obtain ⟨G, hG, hB₁⟩ := colElimInv_step hk ht hB₀
    have hG_adj : Gᴴ ∈ Matrix.unitaryGroup (Fin n) 𝕜 := by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_conjTranspose]
      simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hG
    have hGG : Gᴴ * G = 1 := by
      simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hG
    refine ⟨Q₀ * Gᴴ, Submonoid.mul_mem _ hQ₀ hG_adj, G * B₀, hB₁, ?_⟩
    rw [hfac₀, Matrix.mul_assoc, ← Matrix.mul_assoc Gᴴ G B₀, hGG, Matrix.one_mul]

private lemma exists_banded_prefix_elim {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (l u k : ℕ) (hk : k ≤ n) (A : Matrix (Fin n) (Fin n) 𝕜) (hA : A.IsBanded l u) :
    ∃ Q ∈ Matrix.unitaryGroup (Fin n) 𝕜, ∃ B : Matrix (Fin n) (Fin n) 𝕜,
      BandElimInv l u k B ∧ A = Q * B := by
  induction k with
  | zero =>
    rw [Matrix.isBanded_def] at hA
    refine ⟨1, Submonoid.one_mem _, A, ?_, by simp⟩
    exact ⟨fun _ _ hj _ ↦ by omega, fun _ _ hi _ ↦ by omega,
      fun i j _ hj ↦ hA i j (Or.inr hj), fun i j hij ↦ hA i j (Or.inl hij)⟩
  | succ k ih =>
    obtain ⟨Q₀, hQ₀, B₀, hB₀, hfac₀⟩ := ih (Nat.le_of_succ_le hk)
    obtain ⟨Q₁, hQ₁, B₁, hB₁, hfac₁⟩ := exists_banded_col_elim l u k l hk le_rfl B₀ hB₀
    refine ⟨Q₀ * Q₁, Submonoid.mul_mem _ hQ₀ hQ₁, B₁,
      bandElimInv_succ_of_colElimInv hk hB₁, ?_⟩
    rw [hfac₀, hfac₁, Matrix.mul_assoc]

/-- **Banded Givens QR factorization**: any `(l, u)`-banded square matrix
`A : Matrix (Fin n) (Fin n) 𝕜` over `ℝ` or `ℂ` admits a unitary factorization `A = Q * R` with
`Q ∈ Matrix.unitaryGroup (Fin n) 𝕜` such that `R` is upper triangular and `(0, l + u)`-banded. -/
theorem exists_givens_qr_isBanded {𝕜 : Type*} [RCLike 𝕜] {n l u : ℕ}
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsBanded l u) :
    ∃ Q ∈ Matrix.unitaryGroup (Fin n) 𝕜, ∃ R : Matrix (Fin n) (Fin n) 𝕜,
      R.IsUpperTriangular ∧ R.IsBanded 0 (l + u) ∧ A = Q * R := by
  obtain ⟨Q, hQ, R, hR, hfac⟩ := exists_banded_prefix_elim l u n le_rfl A hA
  have htri : R.IsUpperTriangular := fun i j hji ↦ hR.1 i j j.isLt hji
  have hband : R.IsBanded 0 (l + u) := by
    rw [Matrix.isBanded_def]
    intro i j hij
    rcases hij with hlow | hup
    · exact htri (by omega : j < i)
    · exact hR.2.1 i j i.isLt hup
  exact ⟨Q, hQ, R, htri, hband, hfac⟩

/-- **Banded Givens QR factorization for the pentadiagonal matrix**: applying Givens QR to the
`(2, 2)`-banded matrix `pentaMatrix k a b M` increases its upper bandwidth by two, yielding
`Q ∈ Matrix.unitaryGroup (Fin (M - 3)) ℂ` and an upper-triangular `(0, 4)`-banded factor `R` with
`pentaMatrix k a b M = Q * R`. -/
theorem exists_givens_qr_pentaMatrix (k a b : ℝ) (M : ℕ) :
    ∃ Q ∈ Matrix.unitaryGroup (Fin (M - 3)) ℂ,
      ∃ R : Matrix (Fin (M - 3)) (Fin (M - 3)) ℂ,
        R.IsUpperTriangular ∧ R.IsBanded 0 4 ∧ pentaMatrix k a b M = Q * R :=
  exists_givens_qr_isBanded (isBanded_pentaMatrix k a b M)

/-- Nonsingularity of the `(0, 4)`-banded upper-triangular QR factor `R` in the low-frequency
strictly diagonally dominant regime. -/
theorem exists_givens_qr_pentaMatrix_isUnit {k a b : ℝ} (ha : 0 < a) (hba : |b| < a)
    (hk : k ^ 2 * b ^ 2 < 12 * a * (1 - |b| / a)) (M : ℕ) :
    ∃ Q ∈ Matrix.unitaryGroup (Fin (M - 3)) ℂ,
      ∃ R : Matrix (Fin (M - 3)) (Fin (M - 3)) ℂ,
        R.IsUpperTriangular ∧ R.IsBanded 0 4 ∧ IsUnit R ∧
        (∀ i : Fin (M - 3), R i i ≠ 0) ∧ pentaMatrix k a b M = Q * R := by
  obtain ⟨Q, hQ, R, htri, hband, hfac⟩ := exists_givens_qr_pentaMatrix k a b M
  have hA_unit : IsUnit (pentaMatrix k a b M) := isUnit_pentaMatrix_of_lowFreq ha hba hk M
  have hR_eq : R = Qᴴ * pentaMatrix k a b M := by
    have hQQ : Qᴴ * Q = 1 := by
      simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hQ
    rw [hfac, ← Matrix.mul_assoc, hQQ, Matrix.one_mul]
  have hQ_adj_unit : IsUnit Qᴴ := by
    refine ⟨⟨Qᴴ, Q, ?_, ?_⟩, rfl⟩
    · simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hQ
    · simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hQ
  have hR_unit : IsUnit R := hR_eq ▸ hQ_adj_unit.mul hA_unit
  have hR_det : R.det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det R).mp hR_unit)
  rw [Matrix.det_of_isUpperTriangular htri] at hR_det
  exact ⟨Q, hQ, R, htri, hband, hR_unit,
    fun i ↦ Finset.prod_ne_zero_iff.mp hR_det i (Finset.mem_univ i), hfac⟩

end BandedGivensQR

end Papers.arxiv_2605_09952
