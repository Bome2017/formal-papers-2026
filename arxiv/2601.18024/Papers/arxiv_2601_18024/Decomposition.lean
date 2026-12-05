module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Brearley, Thomas L. Howarth, Ben
   Adcock, "Fourier extensions for matrix-function block encodings with error-independent
   subnormalization bounds", arXiv:2601.18024, https://arxiv.org/abs/2601.18024. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Cartesian, Finite-Difference, and Fourier-LCU Operator Decompositions

This module formalizes Sections 1 and 2 of `arXiv:2601.18024` (staged `main.tex`, titled
*Linear combination of unitaries with exponential convergence*):

- Eq. (2) (`eq:hermitian_definition`): Cartesian decomposition `A = H₁ + i H₂` into Hermitian
  operators, together with operator-norm bounds (`‖H₁‖, ‖H₂‖ ≤ ‖A‖`, `‖A‖ ≤ 2 max(‖H₁‖, ‖H₂‖)`)
  and sparsity preservation (`2s`-sparsity for `s`-sparse `A`, Section 5).
- Eqs. (1), (3), (4), (5): Scalar and matrix finite-difference LCU decompositions of orders
  `p = 2` (`b₁ = 1/2`) and `p = 4` (`b₁ = 2/3`, `b₂ = -1/12`), with explicit quantitative error
  bounds via Taylor remainders and spectral diagonalization.
- Eqs. (6)–(9) (`eq:sine_series`, `eq:hermitian_approximation`, `eq:sin_identity`,
  `eq:fourier_lcu`) and Eq. (10): Matrix sine via complex exponentials of Hermitian operators
  (unitarity of `exp (±i k τ H)`), the `4m`-term Fourier-LCU decomposition of an arbitrary
  operator `A`, exact spectral-norm error bounds for Hermitian and general operators, and the
  subnormalization identity Eq. (14) (`eq:alpha`).
-/

public section

namespace Papers.arxiv_2601_18024

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

section CartesianDecomposition

variable {ι : Type*}

/-- The Hermitian part `H₁ = (A + Aᴴ) / 2` of a complex matrix `A`
(Eq. (2), `eq:hermitian_definition`). -/
noncomputable def hermitianPart (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (2 : ℂ)⁻¹ • (A + Aᴴ)

/-- The Hermitian operator `H₂ = (A - Aᴴ) / (2 i)` appearing in the anti-Hermitian component
`i H₂` of `A = H₁ + i H₂` (Eq. (2), `eq:hermitian_definition`). -/
noncomputable def antiHermitianPart (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (2 * Complex.I)⁻¹ • (A - Aᴴ)

/-- Entrywise formula for `hermitianPart A`. -/
theorem hermitianPart_apply (A : Matrix ι ι ℂ) (i j : ι) :
    hermitianPart A i j = (2 : ℂ)⁻¹ * (A i j + star (A j i)) := by
  simp [hermitianPart, Matrix.conjTranspose_apply]

/-- Entrywise formula for `antiHermitianPart A`. -/
theorem antiHermitianPart_apply (A : Matrix ι ι ℂ) (i j : ι) :
    antiHermitianPart A i j = (2 * Complex.I)⁻¹ * (A i j - star (A j i)) := by
  simp [antiHermitianPart, Matrix.conjTranspose_apply]

/-- `H₁ = (A + Aᴴ) / 2` is Hermitian. -/
theorem hermitianPart_isHermitian (A : Matrix ι ι ℂ) :
    (hermitianPart A).IsHermitian := by
  change ((2 : ℂ)⁻¹ • (A + Aᴴ))ᴴ = (2 : ℂ)⁻¹ • (A + Aᴴ)
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose,
    add_comm]
  congr 1
  simp

/-- `H₂ = (A - Aᴴ) / (2 i)` is Hermitian. -/
theorem antiHermitianPart_isHermitian (A : Matrix ι ι ℂ) :
    (antiHermitianPart A).IsHermitian := by
  change ((2 * Complex.I)⁻¹ • (A - Aᴴ))ᴴ = (2 * Complex.I)⁻¹ • (A - Aᴴ)
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose]
  ext i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, star_inv₀, star_mul',
    Complex.star_def, Complex.conj_I, map_ofNat]
  ring

/-- Cartesian decomposition `A = H₁ + i H₂` (Eq. (2), `eq:hermitian_definition`). -/
theorem eq_hermitianPart_add_I_smul_antiHermitianPart (A : Matrix ι ι ℂ) :
    A = hermitianPart A + Complex.I • antiHermitianPart A := by
  ext i j
  simp only [hermitianPart, antiHermitianPart, Matrix.add_apply, Matrix.smul_apply,
    Matrix.sub_apply, smul_eq_mul]
  have hI : (2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
  field_simp [hI]
  ring

/-- The Hermitian part of a Hermitian matrix is itself. -/
theorem hermitianPart_of_isHermitian {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    hermitianPart H = H := by
  ext i j
  simp only [hermitianPart, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, hH.eq]
  ring

/-- The anti-Hermitian part of a Hermitian matrix vanishes. -/
theorem antiHermitianPart_of_isHermitian {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    antiHermitianPart H = 0 := by
  ext i j
  simp [antiHermitianPart, hH.eq]

/-- Operator-norm bound `‖H₁‖₂ ≤ ‖A‖₂` (Section 5, `main.tex:270,274`). -/
theorem norm_hermitianPart_le [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    ‖hermitianPart A‖ ≤ ‖A‖ := by
  unfold hermitianPart
  rw [norm_smul, norm_inv, Complex.norm_ofNat]
  calc (2 : ℝ)⁻¹ * ‖A + Aᴴ‖
      ≤ (2 : ℝ)⁻¹ * (‖A‖ + ‖Aᴴ‖) := by gcongr; exact norm_add_le A Aᴴ
    _ = (2 : ℝ)⁻¹ * (‖A‖ + ‖A‖) := by rw [Matrix.l2_opNorm_conjTranspose]
    _ = ‖A‖ := by ring

/-- Operator-norm bound `‖H₂‖₂ ≤ ‖A‖₂` (Section 5, `main.tex:270,274`). -/
theorem norm_antiHermitianPart_le [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    ‖antiHermitianPart A‖ ≤ ‖A‖ := by
  unfold antiHermitianPart
  rw [norm_smul, norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
  calc (2 : ℝ)⁻¹ * ‖A - Aᴴ‖
      ≤ (2 : ℝ)⁻¹ * (‖A‖ + ‖Aᴴ‖) := by gcongr; exact norm_sub_le A Aᴴ
    _ = (2 : ℝ)⁻¹ * (‖A‖ + ‖A‖) := by rw [Matrix.l2_opNorm_conjTranspose]
    _ = ‖A‖ := by ring

/-- Operator scale upper bound `max ‖H₁‖₂ ‖H₂‖₂ ≤ ‖A‖₂`. -/
theorem max_norm_hermitianPart_antiHermitianPart_le [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) :
    max ‖hermitianPart A‖ ‖antiHermitianPart A‖ ≤ ‖A‖ :=
  max_le (norm_hermitianPart_le A) (norm_antiHermitianPart_le A)

/-- Operator scale lower bound `‖A‖₂ ≤ 2 max ‖H₁‖₂ ‖H₂‖₂`. -/
theorem norm_le_two_mul_max_hermitian_parts [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) :
    ‖A‖ ≤ 2 * max ‖hermitianPart A‖ ‖antiHermitianPart A‖ := by
  conv_lhs => rw [eq_hermitianPart_add_I_smul_antiHermitianPart A]
  calc ‖hermitianPart A + Complex.I • antiHermitianPart A‖
      ≤ ‖hermitianPart A‖ + ‖Complex.I • antiHermitianPart A‖ := norm_add_le _ _
    _ = ‖hermitianPart A‖ + ‖antiHermitianPart A‖ := by rw [norm_smul, Complex.norm_I, one_mul]
    _ ≤ max ‖hermitianPart A‖ ‖antiHermitianPart A‖ +
          max ‖hermitianPart A‖ ‖antiHermitianPart A‖ := add_le_add (le_max_left _ _)
            (le_max_right _ _)
    _ = 2 * max ‖hermitianPart A‖ ‖antiHermitianPart A‖ := by ring

/-- A matrix `A` is `s`-sparse if every row and every column has at most `s` nonzero entries
(Section 5, `main.tex:270`). -/
def IsMatrixSparse [Fintype ι] (s : ℕ) (A : Matrix ι ι ℂ) : Prop :=
  (∀ i : ι, (Finset.univ.filter fun j ↦ A i j ≠ 0).card ≤ s) ∧
  (∀ j : ι, (Finset.univ.filter fun i ↦ A i j ≠ 0).card ≤ s)

/-- Constructor for `IsMatrixSparse` from row and column nonzero-count bounds. -/
theorem isMatrixSparse_of_bounds [Fintype ι] {s : ℕ} {A : Matrix ι ι ℂ}
    (hrow : ∀ i : ι, (Finset.univ.filter fun j ↦ A i j ≠ 0).card ≤ s)
    (hcol : ∀ j : ι, (Finset.univ.filter fun i ↦ A i j ≠ 0).card ≤ s) :
    IsMatrixSparse s A :=
  ⟨hrow, hcol⟩

/-- If `A` is `s`-sparse, then its Hermitian part `H₁ = (A + Aᴴ) / 2` is `2s`-sparse
(Section 5, `main.tex:270`). -/
theorem isMatrixSparse_hermitianPart [Fintype ι] {s : ℕ} {A : Matrix ι ι ℂ}
    (hA : IsMatrixSparse s A) :
    IsMatrixSparse (2 * s) (hermitianPart A) := by
  classical
  constructor
  · intro i
    have hsub : (Finset.univ.filter fun j ↦ hermitianPart A i j ≠ 0) ⊆
        (Finset.univ.filter fun j ↦ A i j ≠ 0) ∪ (Finset.univ.filter fun j ↦ A j i ≠ 0) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hj ⊢
      by_contra h
      push Not at h
      apply hj
      simp [hermitianPart, h.1, h.2]
    calc (Finset.univ.filter fun j ↦ hermitianPart A i j ≠ 0).card
        ≤ ((Finset.univ.filter fun j ↦ A i j ≠ 0) ∪
            (Finset.univ.filter fun j ↦ A j i ≠ 0)).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ.filter fun j ↦ A i j ≠ 0).card +
            (Finset.univ.filter fun j ↦ A j i ≠ 0).card := Finset.card_union_le _ _
      _ ≤ s + s := add_le_add (hA.1 i) (hA.2 i)
      _ = 2 * s := by ring
  · intro j
    have hsub : (Finset.univ.filter fun i ↦ hermitianPart A i j ≠ 0) ⊆
        (Finset.univ.filter fun i ↦ A i j ≠ 0) ∪ (Finset.univ.filter fun i ↦ A j i ≠ 0) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hi ⊢
      by_contra h
      push Not at h
      apply hi
      simp [hermitianPart, h.1, h.2]
    calc (Finset.univ.filter fun i ↦ hermitianPart A i j ≠ 0).card
        ≤ ((Finset.univ.filter fun i ↦ A i j ≠ 0) ∪
            (Finset.univ.filter fun i ↦ A j i ≠ 0)).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ.filter fun i ↦ A i j ≠ 0).card +
            (Finset.univ.filter fun i ↦ A j i ≠ 0).card := Finset.card_union_le _ _
      _ ≤ s + s := add_le_add (hA.2 j) (hA.1 j)
      _ = 2 * s := by ring

/-- If `A` is `s`-sparse, then its anti-Hermitian part `H₂ = (A - Aᴴ) / (2 i)` is `2s`-sparse
(Section 5, `main.tex:270`). -/
theorem isMatrixSparse_antiHermitianPart [Fintype ι] {s : ℕ} {A : Matrix ι ι ℂ}
    (hA : IsMatrixSparse s A) :
    IsMatrixSparse (2 * s) (antiHermitianPart A) := by
  classical
  constructor
  · intro i
    have hsub : (Finset.univ.filter fun j ↦ antiHermitianPart A i j ≠ 0) ⊆
        (Finset.univ.filter fun j ↦ A i j ≠ 0) ∪ (Finset.univ.filter fun j ↦ A j i ≠ 0) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hj ⊢
      by_contra h
      push Not at h
      apply hj
      simp [antiHermitianPart, h.1, h.2]
    calc (Finset.univ.filter fun j ↦ antiHermitianPart A i j ≠ 0).card
        ≤ ((Finset.univ.filter fun j ↦ A i j ≠ 0) ∪
            (Finset.univ.filter fun j ↦ A j i ≠ 0)).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ.filter fun j ↦ A i j ≠ 0).card +
            (Finset.univ.filter fun j ↦ A j i ≠ 0).card := Finset.card_union_le _ _
      _ ≤ s + s := add_le_add (hA.1 i) (hA.2 i)
      _ = 2 * s := by ring
  · intro j
    have hsub : (Finset.univ.filter fun i ↦ antiHermitianPart A i j ≠ 0) ⊆
        (Finset.univ.filter fun i ↦ A i j ≠ 0) ∪ (Finset.univ.filter fun i ↦ A j i ≠ 0) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hi ⊢
      by_contra h
      push Not at h
      apply hi
      simp [antiHermitianPart, h.1, h.2]
    calc (Finset.univ.filter fun i ↦ antiHermitianPart A i j ≠ 0).card
        ≤ ((Finset.univ.filter fun i ↦ A i j ≠ 0) ∪
            (Finset.univ.filter fun i ↦ A j i ≠ 0)).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ.filter fun i ↦ A i j ≠ 0).card +
            (Finset.univ.filter fun i ↦ A j i ≠ 0).card := Finset.card_union_le _ _
      _ ≤ s + s := add_le_add (hA.2 j) (hA.1 j)
      _ = 2 * s := by ring

end CartesianDecomposition

section MatrixTrigonometry

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For a Hermitian matrix `H` and real scalar `t`, `exp (i t H)` is unitary. -/
theorem exp_I_mul_real_smul_mem_unitaryGroup {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ) :
    NormedSpace.exp ((Complex.I * (t : ℂ)) • H) ∈ Matrix.unitaryGroup ι ℂ := by
  set X : Matrix ι ι ℂ := (Complex.I * (t : ℂ)) • H
  have hskew : Xᴴ = -X := by
    dsimp [X]
    rw [Matrix.conjTranspose_smul, hH.eq]
    ext i j
    simp
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, ← Matrix.exp_conjTranspose,
    hskew, ← Matrix.exp_add_of_commute (-X) X (Commute.neg_left (Commute.refl X)),
    neg_add_cancel, NormedSpace.exp_zero]

/-- Unitary conjugation preserves the L2 operator norm. -/
theorem l2_opNorm_conjStarAlgAut (U : Matrix.unitaryGroup ι ℂ) (M : Matrix ι ι ℂ) :
    ‖Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) U M‖ = ‖M‖ := by
  have hU_le : ‖(U : Matrix ι ι ℂ)‖ ≤ 1 := by
    have hsq : ‖(U : Matrix ι ι ℂ)‖ * ‖(U : Matrix ι ι ℂ)‖ ≤ 1 := by
      rw [← Matrix.l2_opNorm_conjTranspose_mul_self]
      have h1 : (U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ) = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self U
      rw [h1]
      exact Matrix.l2_opNorm_one_le
    nlinarith [norm_nonneg (U : Matrix ι ι ℂ)]
  have hUs_le : ‖star (U : Matrix ι ι ℂ)‖ ≤ 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.l2_opNorm_conjTranspose] using hU_le
  refine le_antisymm ?_ ?_
  · rw [Unitary.conjStarAlgAut_apply]
    calc ‖(U : Matrix ι ι ℂ) * M * star (U : Matrix ι ι ℂ)‖
        ≤ ‖(U : Matrix ι ι ℂ) * M‖ * ‖star (U : Matrix ι ι ℂ)‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖(U : Matrix ι ι ℂ)‖ * ‖M‖) * 1 := by
            gcongr; exact Matrix.l2_opNorm_mul _ _
      _ ≤ (1 * ‖M‖) * 1 := by gcongr
      _ = ‖M‖ := by ring
  · have hback : M = star (U : Matrix ι ι ℂ) *
        Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) U M * (U : Matrix ι ι ℂ) := by
      rw [Unitary.conjStarAlgAut_apply]
      have h1 : star (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ) = 1 := Unitary.coe_star_mul_self U
      calc M = 1 * M * 1 := by simp
        _ = (star (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ)) * M *
              (star (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ)) := by rw [h1]
        _ = star (U : Matrix ι ι ℂ) * ((U : Matrix ι ι ℂ) * M * star (U : Matrix ι ι ℂ)) *
              (U : Matrix ι ι ℂ) := by simp only [Matrix.mul_assoc]
    conv_lhs => rw [hback]
    calc ‖star (U : Matrix ι ι ℂ) * Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) U M *
            (U : Matrix ι ι ℂ)‖
        ≤ ‖star (U : Matrix ι ι ℂ) * Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) U M‖ *
            ‖(U : Matrix ι ι ℂ)‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖star (U : Matrix ι ι ℂ)‖ * ‖Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) U M‖) * 1 := by
            gcongr; exact Matrix.l2_opNorm_mul _ _
      _ ≤ (1 * ‖Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) U M‖) * 1 := by gcongr
      _ = ‖Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) U M‖ := by ring

/-- Spectral decomposition of `exp (c • H)` for a Hermitian matrix `H` and scalar `c : ℂ`. -/
theorem exp_smul_of_isHermitian {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (c : ℂ) :
    NormedSpace.exp (c • H) = Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) hH.eigenvectorUnitary
      (Matrix.diagonal fun j ↦ Complex.exp (c * (hH.eigenvalues j : ℂ))) := by
  set U := hH.eigenvectorUnitary
  let u : (Matrix ι ι ℂ)ˣ := Unitary.toUnits U
  have hdiag : c • Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) =
      Matrix.diagonal (fun j ↦ c * (hH.eigenvalues j : ℂ)) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [Function.comp_def]
    · simp [Matrix.diagonal_apply_ne _ hij]
  have hspec : c • H = (u : Matrix ι ι ℂ) *
      Matrix.diagonal (fun j ↦ c * (hH.eigenvalues j : ℂ)) * (↑u⁻¹ : Matrix ι ι ℂ) := by
    have h1 := congrArg (c • ·) hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, ← Matrix.smul_mul, ← Matrix.mul_smul, hdiag] at h1
    simpa [u, Matrix.mul_assoc] using h1
  rw [hspec, Matrix.exp_units_conj, Matrix.exp_diagonal, Unitary.conjStarAlgAut_apply]
  have hexp : NormedSpace.exp (fun j : ι ↦ c * (hH.eigenvalues j : ℂ)) =
      fun j : ι ↦ Complex.exp (c * (hH.eigenvalues j : ℂ)) := by
    funext j
    rw [Pi.coe_exp, Complex.exp_eq_exp_ℂ]
  rw [hexp]
  rfl

/-- Matrix sine defined via complex exponentials:
`sin(H) = (exp (i H) - exp (-i H)) / (2 i)` (Eq. (8), `eq:sin_identity`). -/
noncomputable def matrixSin (H : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (2 * Complex.I)⁻¹ • (NormedSpace.exp (Complex.I • H) - NormedSpace.exp ((-Complex.I) • H))

/-- Spectral decomposition of `matrixSin (t • H)` for Hermitian `H` and real `t`. -/
theorem matrixSin_real_smul_of_isHermitian {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ) :
    matrixSin ((t : ℂ) • H) = Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) hH.eigenvectorUnitary
      (Matrix.diagonal fun j ↦ (Real.sin (t * hH.eigenvalues j) : ℂ)) := by
  unfold matrixSin
  have h1 : Complex.I • ((t : ℂ) • H) = (Complex.I * (t : ℂ)) • H := smul_smul _ _ _
  have h2 : (-Complex.I) • ((t : ℂ) • H) = ((-Complex.I) * (t : ℂ)) • H := smul_smul _ _ _
  rw [h1, h2, exp_smul_of_isHermitian hH, exp_smul_of_isHermitian hH, ← map_sub, ← map_smul]
  congr 1
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.diagonal_apply_eq, smul_eq_mul]
    rw [Complex.ofReal_sin, Complex.ofReal_mul, Complex.sin]
    have harg1 : Complex.I * (t : ℂ) * (hH.eigenvalues i : ℂ) =
        ((t : ℂ) * (hH.eigenvalues i : ℂ)) * Complex.I := by ring
    have harg2 : (-Complex.I) * (t : ℂ) * (hH.eigenvalues i : ℂ) =
        -(((t : ℂ) * (hH.eigenvalues i : ℂ)) * Complex.I) := by ring
    rw [harg1, harg2]
    have hI : (2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
    field_simp [hI]
    simp only [Complex.I_sq]
    ring
  · simp [Matrix.diagonal_apply_ne _ hij]

/-- `matrixSin (t • H)` is Hermitian whenever `H` is Hermitian and `t ∈ ℝ`. -/
theorem matrixSin_real_smul_isHermitian {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ) :
    (matrixSin ((t : ℂ) • H)).IsHermitian := by
  rw [matrixSin_real_smul_of_isHermitian hH t]
  change (Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) hH.eigenvectorUnitary _)ᴴ = _
  rw [← Matrix.star_eq_conjTranspose, ← map_star]
  congr 1
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq,
      Complex.star_def, Complex.conj_ofReal]
  · simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.diagonal_apply_ne _ (Ne.symm hij), Matrix.diagonal_apply_ne _ hij, star_zero]

/-- Every eigenvalue of a Hermitian matrix `H` satisfies `|λ_j| ≤ ‖H‖₂`. -/
theorem abs_eigenvalue_le_l2_opNorm {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (j : ι) :
    |hH.eigenvalues j| ≤ ‖H‖ := by
  rw [hH.l2_opNorm_eq_norm_eigenvalues]
  exact norm_le_pi_norm hH.eigenvalues j

end MatrixTrigonometry

section FiniteDifferenceAndFourierLCU

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Fourier-extension sine series `∑_{k=1}^m a_k sin(k τ)` (Eq. (6), `eq:sine_series`). -/
noncomputable def sineSeries {m : ℕ} (a : Fin m → ℝ) (τ : ℝ) : ℝ :=
  ∑ k : Fin m, a k * Real.sin (((k : ℕ) + 1 : ℝ) * τ)

/-- Explicit finite-sum expansion of `sineSeries`. -/
theorem sineSeries_eq_sum {m : ℕ} (a : Fin m → ℝ) (τ : ℝ) :
    sineSeries a τ = ∑ k : Fin m, a k * Real.sin (((k : ℕ) + 1 : ℝ) * τ) := by rfl

/-- Continuity of `τ ↦ sineSeries a τ`. -/
@[fun_prop]
theorem continuous_sineSeries {m : ℕ} (a : Fin m → ℝ) : Continuous (sineSeries a) := by
  unfold sineSeries
  fun_prop

/-- If every coefficient vanishes, `sineSeries a τ = 0`. -/
theorem sineSeries_eq_zero_of_forall_zero {m : ℕ} {a : Fin m → ℝ}
    (ha : ∀ k : Fin m, a k = 0) (τ : ℝ) :
    sineSeries a τ = 0 := by
  simp [sineSeries, ha]

/-- `sineSeries a 0 = 0`. -/
@[simp]
theorem sineSeries_zero {m : ℕ} (a : Fin m → ℝ) : sineSeries a 0 = 0 := by
  simp [sineSeries]

/-- `sineSeries a` is an odd function: `sineSeries a (-τ) = -sineSeries a τ`. -/
theorem sineSeries_neg {m : ℕ} (a : Fin m → ℝ) (τ : ℝ) :
    sineSeries a (-τ) = -sineSeries a τ := by
  simp [sineSeries, mul_neg, Real.sin_neg, Finset.sum_neg_distrib]

/-- `sineSeries a` is `2π`-periodic. -/
theorem sineSeries_periodic {m : ℕ} (a : Fin m → ℝ) :
    Function.Periodic (sineSeries a) (2 * Real.pi) := by
  intro τ
  unfold sineSeries
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have harg : (((k : ℕ) + 1 : ℝ) * (τ + 2 * Real.pi)) =
      (((k : ℕ) + 1 : ℝ) * τ) + ((k : ℕ) + 1 : ℕ) * (2 * Real.pi) := by push_cast; ring
  rw [harg, Real.sin_add_nat_mul_two_pi]

/-- Scalar finite-difference identity `sin(τ θ) / τ = (e^{i τ θ} - e^{-i τ θ}) / (2 τ i)`
(Eq. (3), `eq:finite_difference_approximation`). -/
theorem sin_div_eq_exp_sub_exp (τ θ : ℝ) :
    ((Real.sin (τ * θ) / τ : ℝ) : ℂ) =
      (Complex.exp (Complex.I * (τ : ℂ) * (θ : ℂ)) -
        Complex.exp (-Complex.I * (τ : ℂ) * (θ : ℂ))) / (2 * (τ : ℂ) * Complex.I) := by
  by_cases hτ : τ = 0
  · subst hτ; simp
  · rw [Complex.ofReal_div, Complex.ofReal_sin, Complex.ofReal_mul, Complex.sin]
    have h1 : Complex.I * (τ : ℂ) * (θ : ℂ) = ((τ : ℂ) * (θ : ℂ)) * Complex.I := by ring
    have h2 : -Complex.I * (τ : ℂ) * (θ : ℂ) = -(((τ : ℂ) * (θ : ℂ)) * Complex.I) := by ring
    rw [h1, h2]
    have hτc : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ
    have hI : (2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
    field_simp [hτc, hI]
    simp only [Complex.I_sq]
    ring

private theorem one_sub_cos_bounds (u : ℝ) :
    0 ≤ 1 - Real.cos u ∧ 1 - Real.cos u ≤ u ^ 2 / 2 := by
  constructor
  · linarith [Real.cos_le_one u]
  · have h2 : 1 - Real.cos u = 2 * Real.sin (u / 2) ^ 2 := by
      have hcos := Real.cos_two_mul' (u / 2)
      have hsq := Real.sin_sq_add_cos_sq (u / 2)
      have h2u : 2 * (u / 2) = u := by ring
      rw [h2u] at hcos
      linarith
    rw [h2]
    have hsin : |Real.sin (u / 2)| ≤ |u / 2| := Real.abs_sin_le_abs
    have hsq : Real.sin (u / 2) ^ 2 ≤ (u / 2) ^ 2 := by
      nlinarith [sq_abs (Real.sin (u / 2)), sq_abs (u / 2), abs_nonneg (Real.sin (u / 2)),
        abs_nonneg (u / 2)]
    linarith

private theorem abs_sin_sub_self_le_cube (x : ℝ) : |Real.sin x - x| ≤ |x| ^ 3 / 6 := by
  suffices hnonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ t - Real.sin t ∧ t - Real.sin t ≤ t ^ 3 / 6 by
    rcases le_total 0 x with hx | hx
    · have ⟨h1, h2⟩ := hnonneg x hx
      rw [abs_of_nonneg hx, abs_sub_comm, abs_of_nonneg h1]
      exact h2
    · have ⟨h1, h2⟩ := hnonneg (-x) (neg_nonneg.mpr hx)
      rw [Real.sin_neg] at h1 h2
      have heq : Real.sin x - x = -x - -Real.sin x := by ring
      rw [heq, abs_of_nonneg h1, abs_of_nonpos hx]
      exact h2
  intro t ht
  constructor
  · linarith [Real.sin_le ht]
  · have hg : ∀ s : ℝ, HasDerivAt (fun s : ℝ ↦ s ^ 3 / 6 - (s - Real.sin s))
        (s ^ 2 / 2 - (1 - Real.cos s)) s := fun s ↦ by
      have hd1 : HasDerivAt (fun s : ℝ ↦ s ^ 3 / 6) (s ^ 2 / 2) s := by
        simpa [show (3 : ℝ) * s ^ 2 / 6 = s ^ 2 / 2 by ring] using
          (hasDerivAt_pow 3 s).div_const (6 : ℝ)
      have hd2 : HasDerivAt (fun s : ℝ ↦ s - Real.sin s) (1 - Real.cos s) s :=
        (hasDerivAt_id s).sub (Real.hasDerivAt_sin s)
      exact hd1.sub hd2
    have hmono : MonotoneOn (fun s : ℝ ↦ s ^ 3 / 6 - (s - Real.sin s)) (Set.Icc 0 t) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      · exact Continuous.continuousOn (by fun_prop)
      · exact fun s _ ↦ (hg s).differentiableAt.differentiableWithinAt
      · intro s _
        rw [(hg s).deriv]
        linarith [(one_sub_cos_bounds s).2]
    have h0 := hmono (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, Real.sin_zero,
      sub_self] at h0
    linarith

/-- Quantitative second-order scalar finite-difference bound
`|sin(τ θ) / τ - θ| ≤ τ^2 |θ|^3 / 6` (Eq. (3), `eq:finite_difference_approximation`). -/
theorem abs_sin_div_sub_le {τ : ℝ} (hτ : 0 < τ) (θ : ℝ) :
    |Real.sin (τ * θ) / τ - θ| ≤ τ ^ 2 * |θ| ^ 3 / 6 := by
  have h1 : Real.sin (τ * θ) / τ - θ = (Real.sin (τ * θ) - τ * θ) / τ := by
    field_simp [hτ.ne']
  rw [h1, abs_div, abs_of_pos hτ]
  calc |Real.sin (τ * θ) - τ * θ| / τ
      ≤ (|τ * θ| ^ 3 / 6) / τ := by gcongr; exact abs_sin_sub_self_le_cube (τ * θ)
    _ = ((τ * |θ|) ^ 3 / 6) / τ := by rw [abs_mul, abs_of_pos hτ]
    _ = τ ^ 2 * |θ| ^ 3 / 6 := by field_simp [hτ.ne']

/-- Quantitative fourth-order scalar finite-difference bound (Eq. (5) for `p = 4` with
`b₁ = 2/3, b₂ = -1/12`, `main.tex:80-83`):
`|(4/3 sin(τ θ) - 1/6 sin(2 τ θ)) / τ - θ| ≤ τ^4 |θ|^5 / 30`. -/
theorem abs_fourthOrder_sin_div_sub_le {τ : ℝ} (hτ : 0 < τ) (θ : ℝ) :
    |((4 / 3 : ℝ) * Real.sin (τ * θ) - (1 / 6 : ℝ) * Real.sin (2 * τ * θ)) / τ - θ| ≤
      τ ^ 4 * |θ| ^ 5 / 30 := by
  suffices h5 : ∀ x : ℝ, |(4 / 3 : ℝ) * Real.sin x - (1 / 6 : ℝ) * Real.sin (2 * x) - x| ≤
      |x| ^ 5 / 30 by
    have heq : ((4 / 3 : ℝ) * Real.sin (τ * θ) - (1 / 6 : ℝ) * Real.sin (2 * τ * θ)) / τ - θ =
        ((4 / 3 : ℝ) * Real.sin (τ * θ) - (1 / 6 : ℝ) * Real.sin (2 * (τ * θ)) - τ * θ) / τ := by
      have h2 : 2 * τ * θ = 2 * (τ * θ) := mul_assoc 2 τ θ
      rw [h2]
      field_simp [hτ.ne']
    rw [heq, abs_div, abs_of_pos hτ]
    calc |(4 / 3 : ℝ) * Real.sin (τ * θ) - (1 / 6 : ℝ) * Real.sin (2 * (τ * θ)) - τ * θ| / τ
        ≤ (|τ * θ| ^ 5 / 30) / τ := by gcongr; exact h5 (τ * θ)
      _ = ((τ * |θ|) ^ 5 / 30) / τ := by rw [abs_mul, abs_of_pos hτ]
      _ = τ ^ 4 * |θ| ^ 5 / 30 := by field_simp [hτ.ne']
  have hpos : ∀ t : ℝ, 0 ≤ t →
      0 ≤ t - ((4 / 3 : ℝ) * Real.sin t - (1 / 6 : ℝ) * Real.sin (2 * t)) ∧
      t - ((4 / 3 : ℝ) * Real.sin t - (1 / 6 : ℝ) * Real.sin (2 * t)) ≤ t ^ 5 / 30 := by
    intro t ht
    have hg : ∀ s : ℝ, HasDerivAt
        (fun s : ℝ ↦ s - ((4 / 3 : ℝ) * Real.sin s - (1 / 6 : ℝ) * Real.sin (2 * s)))
        ((2 / 3 : ℝ) * (1 - Real.cos s) ^ 2) s := by
      intro s
      have hd1 : HasDerivAt (fun s : ℝ ↦ (4 / 3 : ℝ) * Real.sin s)
          ((4 / 3 : ℝ) * Real.cos s) s := (Real.hasDerivAt_sin s).const_mul (4 / 3)
      have hd2 : HasDerivAt (fun s : ℝ ↦ (1 / 6 : ℝ) * Real.sin (2 * s))
          ((1 / 6 : ℝ) * (Real.cos (2 * s) * 2)) s := by
        have h2s : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 s := by
          simpa using (hasDerivAt_id s).const_mul (2 : ℝ)
        exact ((Real.hasDerivAt_sin (2 * s)).comp s h2s).const_mul (1 / 6)
      have hsub := (hasDerivAt_id s).sub (hd1.sub hd2)
      have hderiv_eq : 1 - ((4 / 3 : ℝ) * Real.cos s - (1 / 6 : ℝ) * (Real.cos (2 * s) * 2)) =
          (2 / 3 : ℝ) * (1 - Real.cos s) ^ 2 := by
        rw [Real.cos_two_mul]; ring
      rw [hderiv_eq] at hsub
      exact hsub
    constructor
    · have hmono : MonotoneOn
          (fun s : ℝ ↦ s - ((4 / 3 : ℝ) * Real.sin s - (1 / 6 : ℝ) * Real.sin (2 * s)))
          (Set.Icc 0 t) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
        · exact Continuous.continuousOn (by fun_prop)
        · exact fun s _ ↦ (hg s).differentiableAt.differentiableWithinAt
        · intro s _
          rw [(hg s).deriv]
          positivity
      have h0 := hmono (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht
      simp only [Real.sin_zero, mul_zero, sub_self] at h0
      exact h0
    · have hdiff : ∀ s : ℝ, HasDerivAt
          (fun s : ℝ ↦ s ^ 5 / 30 -
            (s - ((4 / 3 : ℝ) * Real.sin s - (1 / 6 : ℝ) * Real.sin (2 * s))))
          (s ^ 4 / 6 - (2 / 3 : ℝ) * (1 - Real.cos s) ^ 2) s := by
        intro s
        have hd5 : HasDerivAt (fun s : ℝ ↦ s ^ 5 / 30) (s ^ 4 / 6) s := by
          simpa [show (5 : ℝ) * s ^ 4 / 30 = s ^ 4 / 6 by ring] using
            (hasDerivAt_pow 5 s).div_const (30 : ℝ)
        exact hd5.sub (hg s)
      have hmono : MonotoneOn
          (fun s : ℝ ↦ s ^ 5 / 30 -
            (s - ((4 / 3 : ℝ) * Real.sin s - (1 / 6 : ℝ) * Real.sin (2 * s))))
          (Set.Icc 0 t) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
        · exact Continuous.continuousOn (by fun_prop)
        · exact fun s _ ↦ (hdiff s).differentiableAt.differentiableWithinAt
        · intro s _
          rw [(hdiff s).deriv]
          have ⟨hc0, hc1⟩ := one_sub_cos_bounds s
          have hsq : (1 - Real.cos s) ^ 2 ≤ (s ^ 2 / 2) ^ 2 := by nlinarith
          linarith
      have h0 := hmono (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, mul_zero,
        Real.sin_zero, sub_self] at h0
      linarith
  intro x
  rcases le_total 0 x with hx | hx
  · have ⟨h1, h2⟩ := hpos x hx
    rw [abs_of_nonneg hx, abs_sub_comm, abs_of_nonneg h1]
    exact h2
  · have ⟨h1, h2⟩ := hpos (-x) (neg_nonneg.mpr hx)
    rw [mul_neg, Real.sin_neg, Real.sin_neg] at h1 h2
    have heq : (4 / 3 : ℝ) * Real.sin x - (1 / 6 : ℝ) * Real.sin (2 * x) - x =
        -x - ((4 / 3 : ℝ) * -Real.sin x - (1 / 6 : ℝ) * -Real.sin (2 * x)) := by ring
    rw [heq, abs_of_nonneg h1, abs_of_nonpos hx]
    exact h2

/-- Hermitian Fourier-LCU approximation `(1/τ) ∑_{k=1}^m a_k sin(k τ H)`
(Eq. (7), `eq:hermitian_approximation`). -/
noncomputable def hermitianFourierApprox {m : ℕ} (a : Fin m → ℝ) (τ : ℝ)
    (H : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ((τ : ℂ)⁻¹) • ∑ k : Fin m, (a k : ℂ) • matrixSin ((((k : ℕ) + 1 : ℝ) * τ : ℂ) • H)

/-- Spectral representation of `hermitianFourierApprox` for Hermitian `H`. -/
theorem hermitianFourierApprox_spectral {m : ℕ} (a : Fin m → ℝ) (τ : ℝ)
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    hermitianFourierApprox a τ H =
      Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) hH.eigenvectorUnitary
        (Matrix.diagonal fun j ↦ ((sineSeries a (τ * hH.eigenvalues j) / τ : ℝ) : ℂ)) := by
  unfold hermitianFourierApprox
  have hterm : ∀ k : Fin m,
      (a k : ℂ) • matrixSin ((((k : ℕ) + 1 : ℝ) * τ : ℂ) • H) =
        Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) hH.eigenvectorUnitary
          (Matrix.diagonal fun j ↦
            ((a k * Real.sin (((k : ℕ) + 1 : ℝ) * (τ * hH.eigenvalues j)) : ℝ) : ℂ)) := by
    intro k
    have hcast : (((k : ℕ) + 1 : ℝ) * τ : ℂ) = ((((k : ℕ) + 1 : ℝ) * τ : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, matrixSin_real_smul_of_isHermitian hH (((k : ℕ) + 1 : ℝ) * τ), ← map_smul]
    congr 1
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul, Complex.ofReal_mul,
        mul_assoc]
    · simp [Matrix.diagonal_apply_ne _ hij]
  simp_rw [hterm, ← map_sum, ← map_smul]
  congr 1
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.diagonal_apply_eq, smul_eq_mul,
      sineSeries]
    push_cast
    rw [div_eq_inv_mul]
  · simp [Matrix.sum_apply, Matrix.diagonal_apply_ne _ hij]

/-- Exact spectral-norm error identity for Hermitian Fourier-LCU approximation (Eq. (7)):
`‖H - (1/τ) ∑ a_k sin(k τ H)‖₂ = max_j |λ_j - sineSeries a (τ λ_j) / τ|`. -/
theorem norm_sub_hermitianFourierApprox_eq {m : ℕ} (a : Fin m → ℝ) (τ : ℝ)
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    ‖H - hermitianFourierApprox a τ H‖ =
      ‖fun j : ι ↦ hH.eigenvalues j - sineSeries a (τ * hH.eigenvalues j) / τ‖ := by
  have hdiff : H - hermitianFourierApprox a τ H =
      Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) hH.eigenvectorUnitary
        (Matrix.diagonal fun j ↦
          ((hH.eigenvalues j - sineSeries a (τ * hH.eigenvalues j) / τ : ℝ) : ℂ)) := by
    conv_lhs =>
      arg 1
      rw [hH.spectral_theorem]
    conv_lhs =>
      arg 2
      rw [hermitianFourierApprox_spectral a τ hH]
    rw [← map_sub]
    congr 1
    ext i j
    by_cases hij : i = j
    · subst hij; simp [Function.comp_def]
    · simp [Matrix.diagonal_apply_ne _ hij]
  rw [hdiff, l2_opNorm_conjStarAlgAut, Matrix.l2_opNorm_diagonal]
  simp only [Pi.norm_def, Complex.nnNorm_real]

/-- Operator-norm error bound for Hermitian Fourier-LCU approximation (Eq. (7),
`eq:hermitian_approximation`): if `τ ‖H‖₂ ≤ π / η` and `|θ - ∑ a_k sin(k θ)| ≤ δ` on
`[-π/η, π/η]`, then `‖H - hermitianFourierApprox a τ H‖₂ ≤ δ / τ`. -/
theorem norm_sub_hermitianFourierApprox_le {m : ℕ} (a : Fin m → ℝ) {τ η δ : ℝ}
    (hτ : 0 < τ) (hδ : 0 ≤ δ) {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (hspec : τ * ‖H‖ ≤ Real.pi / η)
    (happrox : ∀ θ ∈ Set.Icc (-(Real.pi / η)) (Real.pi / η), |θ - sineSeries a θ| ≤ δ) :
    ‖H - hermitianFourierApprox a τ H‖ ≤ δ / τ := by
  rw [norm_sub_hermitianFourierApprox_eq a τ hH]
  refine (pi_norm_le_iff_of_nonneg (div_nonneg hδ hτ.le)).mpr fun j ↦ ?_
  have hmem : τ * hH.eigenvalues j ∈ Set.Icc (-(Real.pi / η)) (Real.pi / η) := by
    have habs : |τ * hH.eigenvalues j| ≤ Real.pi / η := by
      rw [abs_mul, abs_of_pos hτ]
      exact (mul_le_mul_of_nonneg_left (abs_eigenvalue_le_l2_opNorm hH j) hτ.le).trans hspec
    exact abs_le.mp habs
  have hEq : hH.eigenvalues j - sineSeries a (τ * hH.eigenvalues j) / τ =
      (τ * hH.eigenvalues j - sineSeries a (τ * hH.eigenvalues j)) / τ := by
    field_simp [hτ.ne']
  rw [Real.norm_eq_abs, hEq, abs_div, abs_of_pos hτ]
  exact div_le_div_of_nonneg_right (happrox _ hmem) hτ.le

/-- Second-order Hermitian LCU error bound (Eq. (4), `eq:hermitian_identity`):
`‖H - (exp (i τ H) - exp (-i τ H)) / (2 τ i)‖₂ ≤ τ^2 ‖H‖₂^3 / 6`. -/
theorem norm_sub_secondOrder_hermitian_le {τ : ℝ} (hτ : 0 < τ)
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    ‖H - ((2 * (τ : ℂ) * Complex.I)⁻¹ •
      (NormedSpace.exp ((Complex.I * (τ : ℂ)) • H) -
        NormedSpace.exp ((-Complex.I * (τ : ℂ)) • H)))‖ ≤ τ ^ 2 * ‖H‖ ^ 3 / 6 := by
  have heq : ((2 * (τ : ℂ) * Complex.I)⁻¹ •
      (NormedSpace.exp ((Complex.I * (τ : ℂ)) • H) -
        NormedSpace.exp ((-Complex.I * (τ : ℂ)) • H))) =
      hermitianFourierApprox (fun _ : Fin 1 ↦ (1 : ℝ)) τ H := by
    unfold hermitianFourierApprox matrixSin
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Fin.val_zero,
      CharP.cast_eq_zero, zero_add, one_mul, Complex.ofReal_one, smul_smul]
    congr 1
    have hI : (2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
    have hτc : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
    field_simp [hI, hτc]
  rw [heq, norm_sub_hermitianFourierApprox_eq _ τ hH]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j ↦ ?_
  have hs : sineSeries (fun _ : Fin 1 ↦ (1 : ℝ)) (τ * hH.eigenvalues j) =
      Real.sin (τ * hH.eigenvalues j) := by
    simp [sineSeries]
  rw [Real.norm_eq_abs, hs, abs_sub_comm]
  calc |Real.sin (τ * hH.eigenvalues j) / τ - hH.eigenvalues j|
      ≤ τ ^ 2 * |hH.eigenvalues j| ^ 3 / 6 := abs_sin_div_sub_le hτ (hH.eigenvalues j)
    _ ≤ τ ^ 2 * ‖H‖ ^ 3 / 6 := by
          gcongr
          exact abs_eigenvalue_le_l2_opNorm hH j

/-- The Fourier-LCU approximation of an arbitrary operator `A` as a linear combination of `4m`
unitaries (Eq. (9), `eq:fourier_lcu`):
`∑_{k=1}^m (a_k / (2 τ)) (i e^{-i k τ H₁} - e^{-i k τ H₂} - i e^{i k τ H₁} + e^{i k τ H₂})`. -/
noncomputable def fourierLCUApprox {m : ℕ} (a : Fin m → ℝ) (τ : ℝ)
    (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  let H₁ := hermitianPart A
  let H₂ := antiHermitianPart A
  ∑ k : Fin m, ((a k / (2 * τ) : ℝ) : ℂ) •
    (Complex.I • NormedSpace.exp ((-Complex.I * (((k : ℕ) + 1 : ℝ) * τ : ℂ)) • H₁) -
      NormedSpace.exp ((-Complex.I * (((k : ℕ) + 1 : ℝ) * τ : ℂ)) • H₂) -
      Complex.I • NormedSpace.exp ((Complex.I * (((k : ℕ) + 1 : ℝ) * τ : ℂ)) • H₁) +
      NormedSpace.exp ((Complex.I * (((k : ℕ) + 1 : ℝ) * τ : ℂ)) • H₂))

/-- Exact equivalence between Eq. (9) (`eq:fourier_lcu`) and the sum of the Hermitian Fourier
approximations (Eq. (7)) for `H₁` and `i H₂`. -/
theorem fourierLCUApprox_eq_hermitian_add_I_smul {m : ℕ} (a : Fin m → ℝ) {τ : ℝ} (hτ : τ ≠ 0)
    (A : Matrix ι ι ℂ) :
    fourierLCUApprox a τ A =
      hermitianFourierApprox a τ (hermitianPart A) +
        Complex.I • hermitianFourierApprox a τ (antiHermitianPart A) := by
  unfold fourierLCUApprox hermitianFourierApprox matrixSin
  rw [Finset.smul_sum, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  set t : ℂ := (((k : ℕ) + 1 : ℝ) * τ : ℂ)
  have h1p : Complex.I • (t • hermitianPart A) = (Complex.I * t) • hermitianPart A :=
    smul_smul _ _ _
  have h1m : (-Complex.I) • (t • hermitianPart A) = (-Complex.I * t) • hermitianPart A :=
    smul_smul _ _ _
  have h2p : Complex.I • (t • antiHermitianPart A) = (Complex.I * t) • antiHermitianPart A :=
    smul_smul _ _ _
  have h2m : (-Complex.I) • (t • antiHermitianPart A) = (-Complex.I * t) • antiHermitianPart A :=
    smul_smul _ _ _
  rw [h1p, h1m, h2p, h2m]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
  have hτc : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  field_simp [hτc, hI]
  ring_nf
  simp only [Complex.I_sq]
  ring

private theorem sub_fourierLCUApprox_split {m : ℕ} (a : Fin m → ℝ) {τ : ℝ} (hτ : τ ≠ 0)
    (A : Matrix ι ι ℂ) :
    A - fourierLCUApprox a τ A =
      (hermitianPart A - hermitianFourierApprox a τ (hermitianPart A)) +
      Complex.I • (antiHermitianPart A - hermitianFourierApprox a τ (antiHermitianPart A)) := by
  rw [fourierLCUApprox_eq_hermitian_add_I_smul a hτ A]
  conv_lhs =>
    arg 1
    rw [eq_hermitianPart_add_I_smul_antiHermitianPart A]
  rw [smul_sub]
  abel

/-- Operator-norm error bound for the Fourier-LCU decomposition of an arbitrary operator `A`
(Eq. (9), `eq:fourier_lcu`):
if `τ max(‖H₁‖₂, ‖H₂‖₂) ≤ π / η` and `|θ - ∑ a_k sin(k θ)| ≤ δ` on `[-π/η, π/η]`, then
`‖A - fourierLCUApprox a τ A‖₂ ≤ (2 / τ) * δ`. -/
theorem norm_sub_fourierLCUApprox_le {m : ℕ} (a : Fin m → ℝ) {τ η δ : ℝ}
    (hτ : 0 < τ) (hδ : 0 ≤ δ) (A : Matrix ι ι ℂ)
    (hspec : τ * max ‖hermitianPart A‖ ‖antiHermitianPart A‖ ≤ Real.pi / η)
    (happrox : ∀ θ ∈ Set.Icc (-(Real.pi / η)) (Real.pi / η), |θ - sineSeries a θ| ≤ δ) :
    ‖A - fourierLCUApprox a τ A‖ ≤ (2 / τ) * δ := by
  rw [sub_fourierLCUApprox_split a hτ.ne' A]
  have h1 : τ * ‖hermitianPart A‖ ≤ Real.pi / η :=
    (mul_le_mul_of_nonneg_left (le_max_left _ _) hτ.le).trans hspec
  have h2 : τ * ‖antiHermitianPart A‖ ≤ Real.pi / η :=
    (mul_le_mul_of_nonneg_left (le_max_right _ _) hτ.le).trans hspec
  calc ‖(hermitianPart A - hermitianFourierApprox a τ (hermitianPart A)) +
        Complex.I • (antiHermitianPart A - hermitianFourierApprox a τ (antiHermitianPart A))‖
      ≤ ‖hermitianPart A - hermitianFourierApprox a τ (hermitianPart A)‖ +
          ‖Complex.I • (antiHermitianPart A -
            hermitianFourierApprox a τ (antiHermitianPart A))‖ := norm_add_le _ _
    _ = ‖hermitianPart A - hermitianFourierApprox a τ (hermitianPart A)‖ +
          ‖antiHermitianPart A - hermitianFourierApprox a τ (antiHermitianPart A)‖ := by
            rw [norm_smul, Complex.norm_I, one_mul]
    _ ≤ δ / τ + δ / τ := add_le_add
          (norm_sub_hermitianFourierApprox_le a hτ hδ (hermitianPart_isHermitian A) h1 happrox)
          (norm_sub_hermitianFourierApprox_le a hτ hδ (antiHermitianPart_isHermitian A) h2 happrox)
    _ = (2 / τ) * δ := by ring

/-- Optimal choice `τ = π / (η max(‖H₁‖₂, ‖H₂‖₂))` satisfies the spectral enclosure
`τ max(‖H₁‖₂, ‖H₂‖₂) ≤ π / η` (Section 2, `main.tex:112`). -/
theorem optimalTau_spec {η : ℝ} (hη : 0 < η) (A : Matrix ι ι ℂ)
    (hA : max ‖hermitianPart A‖ ‖antiHermitianPart A‖ ≠ 0) :
    (Real.pi / (η * max ‖hermitianPart A‖ ‖antiHermitianPart A‖)) *
      max ‖hermitianPart A‖ ‖antiHermitianPart A‖ = Real.pi / η := by
  field_simp [hη.ne', hA]

/-- Second-order 4-unitary LCU error bound for an arbitrary operator `A` (Eq. (1),
`eq:second_order_lcu`):
`‖A - fourierLCUApprox ![1] τ A‖₂ ≤ (τ^2 / 6) (‖H₁‖₂^3 + ‖H₂‖₂^3)`. -/
theorem norm_sub_secondOrder_lcu_le {τ : ℝ} (hτ : 0 < τ) (A : Matrix ι ι ℂ) :
    ‖A - fourierLCUApprox (fun _ : Fin 1 ↦ (1 : ℝ)) τ A‖ ≤
      τ ^ 2 / 6 * (‖hermitianPart A‖ ^ 3 + ‖antiHermitianPart A‖ ^ 3) := by
  rw [sub_fourierLCUApprox_split _ hτ.ne' A]
  have hbound : ∀ (H : Matrix ι ι ℂ), H.IsHermitian →
      ‖H - hermitianFourierApprox (fun _ : Fin 1 ↦ (1 : ℝ)) τ H‖ ≤ τ ^ 2 * ‖H‖ ^ 3 / 6 := by
    intro H hH
    rw [norm_sub_hermitianFourierApprox_eq _ τ hH]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j ↦ ?_
    have hs : sineSeries (fun _ : Fin 1 ↦ (1 : ℝ)) (τ * hH.eigenvalues j) =
        Real.sin (τ * hH.eigenvalues j) := by simp [sineSeries]
    rw [Real.norm_eq_abs, hs, abs_sub_comm]
    calc |Real.sin (τ * hH.eigenvalues j) / τ - hH.eigenvalues j|
        ≤ τ ^ 2 * |hH.eigenvalues j| ^ 3 / 6 := abs_sin_div_sub_le hτ _
      _ ≤ τ ^ 2 * ‖H‖ ^ 3 / 6 := by gcongr; exact abs_eigenvalue_le_l2_opNorm hH j
  calc ‖(hermitianPart A - hermitianFourierApprox _ τ (hermitianPart A)) +
        Complex.I • (antiHermitianPart A - hermitianFourierApprox _ τ (antiHermitianPart A))‖
      ≤ ‖hermitianPart A - hermitianFourierApprox _ τ (hermitianPart A)‖ +
          ‖antiHermitianPart A - hermitianFourierApprox _ τ (antiHermitianPart A)‖ := by
            simpa [norm_smul, Complex.norm_I] using norm_add_le
              (hermitianPart A - hermitianFourierApprox (fun _ : Fin 1 ↦ (1 : ℝ)) τ
                (hermitianPart A))
              (Complex.I • (antiHermitianPart A - hermitianFourierApprox (fun _ : Fin 1 ↦ (1 : ℝ))
                τ (antiHermitianPart A)))
    _ ≤ τ ^ 2 * ‖hermitianPart A‖ ^ 3 / 6 + τ ^ 2 * ‖antiHermitianPart A‖ ^ 3 / 6 :=
          add_le_add (hbound _ (hermitianPart_isHermitian A))
            (hbound _ (antiHermitianPart_isHermitian A))
    _ = τ ^ 2 / 6 * (‖hermitianPart A‖ ^ 3 + ‖antiHermitianPart A‖ ^ 3) := by ring

/-- Fourth-order central finite-difference LCU error bound (Eq. (5), `eq:high_order_lcu`, `p = 4`,
`b₁ = 2/3, b₂ = -1/12`, corresponding to Fourier weights `a₁ = 4/3, a₂ = -1/6`):
`‖A - fourierLCUApprox ![4/3, -1/6] τ A‖₂ ≤ (τ^4 / 30) (‖H₁‖₂^5 + ‖H₂‖₂^5)`. -/
theorem norm_sub_fourthOrder_lcu_le {τ : ℝ} (hτ : 0 < τ) (A : Matrix ι ι ℂ) :
    ‖A - fourierLCUApprox (fun k : Fin 2 ↦ if k.1 = 0 then (4 / 3 : ℝ) else (-1 / 6 : ℝ))
        τ A‖ ≤
      τ ^ 4 / 30 * (‖hermitianPart A‖ ^ 5 + ‖antiHermitianPart A‖ ^ 5) := by
  let a4 : Fin 2 → ℝ := fun k ↦ if k.1 = 0 then (4 / 3 : ℝ) else (-1 / 6 : ℝ)
  change ‖A - fourierLCUApprox a4 τ A‖ ≤ _
  rw [sub_fourierLCUApprox_split a4 hτ.ne' A]
  have hbound : ∀ (H : Matrix ι ι ℂ), H.IsHermitian →
      ‖H - hermitianFourierApprox a4 τ H‖ ≤ τ ^ 4 * ‖H‖ ^ 5 / 30 := by
    intro H hH
    rw [norm_sub_hermitianFourierApprox_eq a4 τ hH]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j ↦ ?_
    have hs : sineSeries a4 (τ * hH.eigenvalues j) =
        (4 / 3 : ℝ) * Real.sin (τ * hH.eigenvalues j) -
        (1 / 6 : ℝ) * Real.sin (2 * τ * hH.eigenvalues j) := by
      simp only [sineSeries, a4, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, CharP.cast_eq_zero,
        zero_add, one_mul, Nat.cast_one, one_add_one_eq_two, ↓reduceIte, one_ne_zero]
      ring_nf
    rw [Real.norm_eq_abs, hs, abs_sub_comm]
    calc |((4 / 3 : ℝ) * Real.sin (τ * hH.eigenvalues j) -
            (1 / 6 : ℝ) * Real.sin (2 * τ * hH.eigenvalues j)) / τ - hH.eigenvalues j|
        ≤ τ ^ 4 * |hH.eigenvalues j| ^ 5 / 30 := abs_fourthOrder_sin_div_sub_le hτ _
      _ ≤ τ ^ 4 * ‖H‖ ^ 5 / 30 := by gcongr; exact abs_eigenvalue_le_l2_opNorm hH j
  calc ‖(hermitianPart A - hermitianFourierApprox a4 τ (hermitianPart A)) +
        Complex.I • (antiHermitianPart A - hermitianFourierApprox a4 τ (antiHermitianPart A))‖
      ≤ ‖hermitianPart A - hermitianFourierApprox a4 τ (hermitianPart A)‖ +
          ‖antiHermitianPart A - hermitianFourierApprox a4 τ (antiHermitianPart A)‖ := by
            simpa [norm_smul, Complex.norm_I] using norm_add_le
              (hermitianPart A - hermitianFourierApprox a4 τ (hermitianPart A))
              (Complex.I • (antiHermitianPart A -
                hermitianFourierApprox a4 τ (antiHermitianPart A)))
    _ ≤ τ ^ 4 * ‖hermitianPart A‖ ^ 5 / 30 + τ ^ 4 * ‖antiHermitianPart A‖ ^ 5 / 30 :=
          add_le_add (hbound _ (hermitianPart_isHermitian A))
            (hbound _ (antiHermitianPart_isHermitian A))
    _ = τ ^ 4 / 30 * (‖hermitianPart A‖ ^ 5 + ‖antiHermitianPart A‖ ^ 5) := by ring

/-- The `4m` scalar LCU weights `κ_j = (a_{⌈j/4⌉} / (2 τ)) e^{i π j / 2}` for 0-indexed
`j : Fin (4 * m)` (representing 1-indexed `j + 1 ∈ {1, ..., 4m}`, Eq. (10), `main.tex:119`). -/
noncomputable def fourierLCUCoeff {m : ℕ} (a : Fin m → ℝ) (τ : ℝ) (j : Fin (4 * m)) : ℂ :=
  ((a ⟨j.1 / 4, by omega⟩ / (2 * τ) : ℝ) : ℂ) *
    Complex.exp (Complex.I * (Real.pi / 2) * ((j.1 + 1 : ℕ) : ℂ))

/-- The `4m` unitary operators `U_j` appearing in Eq. (9)–(10) (`main.tex:109,117`):
for `j = 4(k-1) + r` (`r ∈ {0, 1, 2, 3}`), these are `e^{-ikτH₁}`, `e^{-ikτH₂}`, `e^{ikτH₁}`,
and `e^{ikτH₂}` respectively. -/
noncomputable def fourierLCUUnitary {m : ℕ} (A : Matrix ι ι ℂ) (τ : ℝ) (j : Fin (4 * m)) :
    Matrix.unitaryGroup ι ℂ :=
  let k : ℕ := j.1 / 4 + 1
  let H₁ := hermitianPart A
  let H₂ := antiHermitianPart A
  match j.1 % 4 with
  | 0 => ⟨NormedSpace.exp ((Complex.I * (-(k : ℝ) * τ : ℝ)) • H₁),
            exp_I_mul_real_smul_mem_unitaryGroup (hermitianPart_isHermitian A) _⟩
  | 1 => ⟨NormedSpace.exp ((Complex.I * (-(k : ℝ) * τ : ℝ)) • H₂),
            exp_I_mul_real_smul_mem_unitaryGroup (antiHermitianPart_isHermitian A) _⟩
  | 2 => ⟨NormedSpace.exp ((Complex.I * ((k : ℝ) * τ : ℝ)) • H₁),
            exp_I_mul_real_smul_mem_unitaryGroup (hermitianPart_isHermitian A) _⟩
  | _ => ⟨NormedSpace.exp ((Complex.I * ((k : ℝ) * τ : ℝ)) • H₂),
            exp_I_mul_real_smul_mem_unitaryGroup (antiHermitianPart_isHermitian A) _⟩

private theorem exp_I_pi_div_two_mul_nat (n : ℕ) :
    Complex.exp (Complex.I * (Real.pi / 2) * (n : ℂ)) = Complex.I ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    rw [mul_add, mul_one, Complex.exp_add, ih, pow_succ]
    congr 1
    have h1 : Complex.I * (Real.pi / 2 : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h1, Complex.exp_mul_I]
    simp

/-- Exact norm of each Fourier-LCU weight `κ_j` when `τ > 0`:
`‖κ_j‖ = |a_{j/4}| / (2 τ)`. -/
theorem norm_fourierLCUCoeff {m : ℕ} (a : Fin m → ℝ) {τ : ℝ} (hτ : 0 < τ) (j : Fin (4 * m)) :
    ‖fourierLCUCoeff a τ j‖ = |a ⟨j.1 / 4, by omega⟩| / (2 * τ) := by
  unfold fourierLCUCoeff
  rw [norm_mul, exp_I_pi_div_two_mul_nat, norm_pow, Complex.norm_I, one_pow, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < 2 * τ)]

/-- The `L¹` norm of the sine-series coefficients `S_m = ∑_{k=1}^m |a_k|`
(Section 4.1, `main.tex:181`). -/
def coeffL1Norm {m : ℕ} (a : Fin m → ℝ) : ℝ :=
  ∑ k : Fin m, |a k|

/-- Explicit finite-sum expansion of `coeffL1Norm`. -/
theorem coeffL1Norm_eq_sum {m : ℕ} (a : Fin m → ℝ) :
    coeffL1Norm a = ∑ k : Fin m, |a k| := by rfl

/-- `coeffL1Norm a ≥ 0`. -/
theorem coeffL1Norm_nonneg {m : ℕ} (a : Fin m → ℝ) : 0 ≤ coeffL1Norm a :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Each coordinate magnitude is bounded by `coeffL1Norm`. -/
theorem abs_le_coeffL1Norm {m : ℕ} (a : Fin m → ℝ) (k : Fin m) :
    |a k| ≤ coeffL1Norm a :=
  Finset.single_le_sum (f := fun j ↦ |a j|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ k)

/-- The `ℓ^∞` (`Pi`) norm of `a : Fin m → ℝ` is bounded by `coeffL1Norm a`. -/
theorem norm_le_coeffL1Norm {m : ℕ} (a : Fin m → ℝ) : ‖a‖ ≤ coeffL1Norm a := by
  refine (pi_norm_le_iff_of_nonneg (coeffL1Norm_nonneg a)).mpr fun k ↦ ?_
  rw [Real.norm_eq_abs]
  exact abs_le_coeffL1Norm a k

/-- Continuity of `coeffL1Norm` on `Fin m → ℝ`. -/
@[fun_prop]
theorem continuous_coeffL1Norm {m : ℕ} : Continuous (coeffL1Norm (m := m)) := by
  unfold coeffL1Norm
  fun_prop

/-- Exact Fourier-LCU subnormalization formula (Eq. (14), `eq:alpha`, `main.tex:156`):
`∑_{j=1}^{4m} |κ_j| = (2 / τ) ∑_{k=1}^m |a_k|`. -/
theorem sum_norm_fourierLCUCoeff {m : ℕ} (a : Fin m → ℝ) {τ : ℝ} (hτ : 0 < τ) :
    ∑ j : Fin (4 * m), ‖fourierLCUCoeff a τ j‖ = (2 / τ) * coeffL1Norm a := by
  simp_rw [norm_fourierLCUCoeff a hτ]
  have hreindex : ∑ j : Fin (4 * m), |a ⟨j.1 / 4, by omega⟩| / (2 * τ) =
      ∑ k : Fin m, ∑ _r : Fin 4, |a k| / (2 * τ) := by
    let e : Fin m × Fin 4 ≃ Fin (4 * m) :=
      { toFun := fun p ↦ ⟨4 * p.1.1 + p.2.1, by omega⟩
        invFun := fun j ↦ (⟨j.1 / 4, by omega⟩, ⟨j.1 % 4, by omega⟩)
        left_inv := fun ⟨⟨k, hk⟩, ⟨r, hr⟩⟩ ↦ by ext <;> simp only <;> omega
        right_inv := fun ⟨j, hj⟩ ↦ by ext; simp only; omega }
    rw [← Fintype.sum_equiv e (fun p ↦ |a p.1| / (2 * τ))
      (fun j ↦ |a ⟨j.1 / 4, by omega⟩| / (2 * τ))]
    · rw [Fintype.sum_prod_type]
    · intro ⟨⟨k, hk⟩, ⟨r, hr⟩⟩
      have hdiv : (4 * k + r) / 4 = k := by omega
      have hfin : (⟨(4 * k + r) / 4, by omega⟩ : Fin m) = ⟨k, hk⟩ := Fin.ext hdiv
      simp only [e, Equiv.coe_fn_mk, hfin]
  rw [hreindex]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat,
    coeffL1Norm]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  field_simp [hτ.ne']
  ring

/-- With the optimal `τ = π / (η * scale)` (`η > 0`, `scale > 0`), the subnormalization satisfies
`(2 / τ) ∑ |a_k| = (2 η / π) * scale * ∑ |a_k|` (Eq. (14), `eq:alpha`). -/
theorem subnorm_of_optimalTau {m : ℕ} (a : Fin m → ℝ) {η scale : ℝ}
    (hη : 0 < η) (hscale : 0 < scale) :
    (2 / (Real.pi / (η * scale))) * coeffL1Norm a =
      (2 * η / Real.pi) * scale * coeffL1Norm a := by
  field_simp [hη.ne', hscale.ne', Real.pi_ne_zero]

/-- Exact equality between `fourierLCUApprox a τ A` (Eq. (9)) and the indexed `4m`-term linear
combination of unitaries `∑_{j=1}^{4m} κ_j U_j` (Eq. (10), `main.tex:117-120`). -/
theorem sum_fourierLCUCoeff_smul_unitary {m : ℕ} (a : Fin m → ℝ) (τ : ℝ) (A : Matrix ι ι ℂ) :
    ∑ j : Fin (4 * m), fourierLCUCoeff a τ j • (fourierLCUUnitary A τ j : Matrix ι ι ℂ) =
      fourierLCUApprox a τ A := by
  let e : Fin m × Fin 4 ≃ Fin (4 * m) :=
    { toFun := fun p ↦ ⟨4 * p.1.1 + p.2.1, by omega⟩
      invFun := fun j ↦ (⟨j.1 / 4, by omega⟩, ⟨j.1 % 4, by omega⟩)
      left_inv := fun ⟨⟨k, hk⟩, ⟨r, hr⟩⟩ ↦ by ext <;> simp only <;> omega
      right_inv := fun ⟨j, hj⟩ ↦ by ext; simp only; omega }
  rw [← Fintype.sum_equiv e
    (fun p ↦ fourierLCUCoeff a τ (e p) • (fourierLCUUnitary A τ (e p) : Matrix ι ι ℂ))
    (fun j ↦ fourierLCUCoeff a τ j • (fourierLCUUnitary A τ j : Matrix ι ι ℂ))
    (fun _ ↦ rfl)]
  rw [Fintype.sum_prod_type]
  unfold fourierLCUApprox
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Fin.sum_univ_four]
  have hdiv : ∀ r : Fin 4, (4 * k.1 + r.1) / 4 = k.1 := fun ⟨r, hr⟩ ↦ by omega
  have hmod : ∀ r : Fin 4, (4 * k.1 + r.1) % 4 = r.1 := fun ⟨r, hr⟩ ↦ by omega
  have hIpow : ∀ r : ℕ, Complex.I ^ (4 * k.1 + r) = Complex.I ^ r := by
    intro r
    rw [pow_add, pow_mul, show (Complex.I : ℂ) ^ 4 = 1 by norm_num, one_pow, one_mul]
  have hphase : ∀ r : ℕ,
      Complex.exp (Complex.I * (Real.pi / 2) * (((4 * k.1 + r) + 1 : ℕ) : ℂ)) =
        Complex.I ^ (r + 1) := by
    intro r
    rw [exp_I_pi_div_two_mul_nat, add_assoc, hIpow]
  have h0 : fourierLCUCoeff a τ (e (k, 0)) =
      ((a k / (2 * τ) : ℝ) : ℂ) * Complex.I := by
    unfold fourierLCUCoeff
    change ((a ⟨(4 * k.1 + 0) / 4, _⟩ / (2 * τ) : ℝ) : ℂ) *
      Complex.exp (Complex.I * (Real.pi / 2) * (((4 * k.1 + 0) + 1 : ℕ) : ℂ)) = _
    rw [hphase 0]
    have hk0 : (⟨(4 * k.1 + 0) / 4, by omega⟩ : Fin m) = k := Fin.ext (by dsimp; omega)
    rw [hk0]; simp
  have h1 : fourierLCUCoeff a τ (e (k, 1)) =
      ((a k / (2 * τ) : ℝ) : ℂ) * (-1) := by
    unfold fourierLCUCoeff
    change ((a ⟨(4 * k.1 + 1) / 4, _⟩ / (2 * τ) : ℝ) : ℂ) *
      Complex.exp (Complex.I * (Real.pi / 2) * (((4 * k.1 + 1) + 1 : ℕ) : ℂ)) = _
    rw [hphase 1]
    have hk1 : (⟨(4 * k.1 + 1) / 4, by omega⟩ : Fin m) = k := Fin.ext (by dsimp; omega)
    rw [hk1]; simp [Complex.I_sq]
  have h2 : fourierLCUCoeff a τ (e (k, 2)) =
      ((a k / (2 * τ) : ℝ) : ℂ) * (-Complex.I) := by
    unfold fourierLCUCoeff
    change ((a ⟨(4 * k.1 + 2) / 4, _⟩ / (2 * τ) : ℝ) : ℂ) *
      Complex.exp (Complex.I * (Real.pi / 2) * (((4 * k.1 + 2) + 1 : ℕ) : ℂ)) = _
    rw [hphase 2]
    have hk2 : (⟨(4 * k.1 + 2) / 4, by omega⟩ : Fin m) = k := Fin.ext (by dsimp; omega)
    rw [hk2]; simp [pow_succ]
  have h3 : fourierLCUCoeff a τ (e (k, 3)) =
      ((a k / (2 * τ) : ℝ) : ℂ) * 1 := by
    unfold fourierLCUCoeff
    change ((a ⟨(4 * k.1 + 3) / 4, _⟩ / (2 * τ) : ℝ) : ℂ) *
      Complex.exp (Complex.I * (Real.pi / 2) * (((4 * k.1 + 3) + 1 : ℕ) : ℂ)) = _
    rw [hphase 3]
    have hk3 : (⟨(4 * k.1 + 3) / 4, by omega⟩ : Fin m) = k := Fin.ext (by dsimp; omega)
    rw [hk3]; norm_num
  have hu0 : (fourierLCUUnitary A τ (e (k, 0)) : Matrix ι ι ℂ) =
      NormedSpace.exp ((-Complex.I * (((k : ℕ) + 1 : ℝ) * τ : ℂ)) • hermitianPart A) := by
    unfold fourierLCUUnitary
    have hm : (e (k, 0)).1 % 4 = 0 := hmod 0
    have hd : (e (k, 0)).1 / 4 = k.1 := hdiv 0
    simp only [hm, hd]
    congr 2; push_cast; ring
  have hu1 : (fourierLCUUnitary A τ (e (k, 1)) : Matrix ι ι ℂ) =
      NormedSpace.exp ((-Complex.I * (((k : ℕ) + 1 : ℝ) * τ : ℂ)) • antiHermitianPart A) := by
    unfold fourierLCUUnitary
    have hm : (e (k, 1)).1 % 4 = 1 := hmod 1
    have hd : (e (k, 1)).1 / 4 = k.1 := hdiv 1
    simp only [hm, hd]
    congr 2; push_cast; ring
  have hu2 : (fourierLCUUnitary A τ (e (k, 2)) : Matrix ι ι ℂ) =
      NormedSpace.exp ((Complex.I * (((k : ℕ) + 1 : ℝ) * τ : ℂ)) • hermitianPart A) := by
    unfold fourierLCUUnitary
    have hm : (e (k, 2)).1 % 4 = 2 := hmod 2
    have hd : (e (k, 2)).1 / 4 = k.1 := hdiv 2
    simp only [hm, hd]
    congr 2; push_cast; ring
  have hu3 : (fourierLCUUnitary A τ (e (k, 3)) : Matrix ι ι ℂ) =
      NormedSpace.exp ((Complex.I * (((k : ℕ) + 1 : ℝ) * τ : ℂ)) • antiHermitianPart A) := by
    unfold fourierLCUUnitary
    have hm : (e (k, 3)).1 % 4 = 3 := hmod 3
    have hd : (e (k, 3)).1 / 4 = k.1 := hdiv 3
    simp only [hm, hd]
    congr 2; push_cast; ring
  rw [h0, h1, h2, h3, hu0, hu1, hu2, hu3]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

end FiniteDifferenceAndFourierLCU

end Papers.arxiv_2601_18024
