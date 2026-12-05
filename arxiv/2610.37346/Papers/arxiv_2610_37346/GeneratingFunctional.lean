module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu. N. Berdinsky, "Algebraic Completeness
   of Feynman Premeasures: The Henstock-Kurzweil Path Integral and Operator Wick Calculus in
   Lean 4", arXiv:2610.37346 (v1), https://arxiv.org/abs/2610.37346v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_37346.FresnelFreeField
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Non-Diagonal Free Field, Generating Functional, and Two-Point Function

Formalization of Section 7 of Yu. N. Berdinsky, *"Algebraic Completeness of Feynman Premeasures:
The Henstock–Kurzweil Path Integral and Operator Wick Calculus in Lean 4"* (`arXiv:2610.37346v1`).

## Main declarations

- `Papers.arxiv_2610_37346.eigenRotation`, `Papers.arxiv_2610_37346.eigenModes`,
  `Papers.arxiv_2610_37346.eigenRotation_spec`,
  `Papers.arxiv_2610_37346.measurePreserving_mulVec_add`,
  `Papers.arxiv_2610_37346.measurableEmbedding_mulVec_add`: orthogonal spectral diagonalization
  of real symmetric positive-definite matrices and Lebesgue invariance of orthogonal affine maps.
- `Papers.arxiv_2610_37346.quadAction`, `Papers.arxiv_2610_37346.quadKernel`,
  `Papers.arxiv_2610_37346.fresnelValueGeneral`, `Papers.arxiv_2610_37346.adaptedCube`,
  `Papers.arxiv_2610_37346.freeField_fresnel_formula_general`,
  `Papers.arxiv_2610_37346.freeField_fresnel_formula_of_orthogonal`: Fresnel determinant formula
  for a general real symmetric positive-definite action along eigenbasis-adapted cubes.
- `Papers.arxiv_2610_37346.quadAction_shift`, `Papers.arxiv_2610_37346.sourceAction`,
  `Papers.arxiv_2610_37346.sourceKernel`,
  `Papers.arxiv_2610_37346.freeFieldGeneratingFunctional`,
  `Papers.arxiv_2610_37346.freeFieldGeneratingFunctional_tendsto`,
  `Papers.arxiv_2610_37346.freeFieldGeneratingFunctional_value`,
  `Papers.arxiv_2610_37346.freeFieldGeneratingFunctional_zero`,
  `Papers.arxiv_2610_37346.freeFieldGeneratingFunctional_zero_ne_zero`,
  `Papers.arxiv_2610_37346.fresnelValueGeneral_ne_zero`: completing the square and closed-form
  evaluation of the free-field generating functional `Z(j)`.
- `Papers.arxiv_2610_37346.normalizedGeneratingFunctional`,
  `Papers.arxiv_2610_37346.deriv_two_normalizedGeneratingFunctional`,
  `Papers.arxiv_2610_37346.freeFieldTwoPoint`, `Papers.arxiv_2610_37346.freeFieldTwoPointHK`,
  `Papers.arxiv_2610_37346.freeField_two_point_HK`: the real-time two-point correlation function
  `⟨y_p y_q⟩ = i (A⁻¹)_{pq}`.

## Source correspondence

`InfiniteHK3F_en.tex` (`arXiv:2610.37346v1`, Section 7):
- `\label{eq:spectral}`, `\label{eq:adapted}`: `eigenRotation`, `eigenModes`, `eigenRotation_spec`,
  `adaptedCube`.
- `\label{thm:fresnelgeneral}`: `fresnelValueGeneral`, `setIntegral_adaptedCube`,
  `freeField_fresnel_formula_general`, `freeField_fresnel_formula_of_orthogonal`.
- `\label{eq:genfunc}`, `\label{thm:genfunc}`: `quadAction_shift`,
  `sourceAction`, `sourceKernel`, `freeFieldGeneratingFunctional`,
  `freeFieldGeneratingFunctional_tendsto`, `freeFieldGeneratingFunctional_value`,
  `freeFieldGeneratingFunctional_zero`, `freeFieldGeneratingFunctional_zero_ne_zero`,
  `fresnelValueGeneral_ne_zero`.
- `\label{eq:secondderiv}`, `\label{thm:twopoint}`: `normalizedGeneratingFunctional`,
  `deriv_two_normalizedGeneratingFunctional`, `freeFieldTwoPoint`, `freeFieldTwoPointHK`,
  `freeField_two_point_HK`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter Matrix MeasureTheory Topology

namespace Papers.arxiv_2610_37346

section OrthogonalDiagonalization

variable {k : ℕ}

/-- Orthogonal diagonalizing matrix `O = Uᵀ` for a real symmetric matrix `A`. -/
def eigenRotation (A : Matrix (Fin k) (Fin k) ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  if h : A.IsHermitian then
    star ((h.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℝ)) else 1

/-- Definitional unfolding of `eigenRotation`. -/
theorem eigenRotation_def (A : Matrix (Fin k) (Fin k) ℝ) :
    eigenRotation A =
      if h : A.IsHermitian then
        star ((h.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℝ)) else 1 :=
  by rfl

/-- Eigenvalue family of a real symmetric matrix `A`. -/
def eigenModes (A : Matrix (Fin k) (Fin k) ℝ) : Fin k → ℝ :=
  if h : A.IsHermitian then h.eigenvalues else fun _ ↦ 1

/-- Definitional unfolding of `eigenModes`. -/
theorem eigenModes_def (A : Matrix (Fin k) (Fin k) ℝ) :
    eigenModes A = if h : A.IsHermitian then h.eigenvalues else fun _ ↦ 1 :=
  by rfl

/-- Spectral decomposition of a real symmetric positive-definite matrix `A`: `O = eigenRotation A`
satisfies `|det O| = 1`, `0 < eigenModes A i`, `⟨y, A y⟩ = ∑ i, aᵢ (O y)ᵢ²`, and
`det A = ∏ i, aᵢ`. -/
theorem eigenRotation_spec (A : Matrix (Fin k) (Fin k) ℝ) (hA : A.PosDef) :
    |(eigenRotation A).det| = 1 ∧ (∀ i, 0 < eigenModes A i) ∧
      (∀ y, y ⬝ᵥ A.mulVec y = ∑ i, eigenModes A i * ((eigenRotation A).mulVec y i) ^ 2) ∧
      A.det = ∏ i, eigenModes A i := by
  have hH := hA.isHermitian
  have key : ∃ (V : Matrix (Fin k) (Fin k) ℝ) (a : Fin k → ℝ),
      V = (hH.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℝ) ∧ a = hH.eigenvalues ∧
        V * star V = 1 ∧ (∀ i, 0 < a i) ∧ A = V * Matrix.diagonal a * star V := by
    refine ⟨_, _, rfl, rfl, (Unitary.mem_iff.1 hH.eigenvectorUnitary.2).2,
      fun i ↦ hA.eigenvalues_pos i, ?_⟩
    conv_lhs => rw [hH.spectral_theorem]
    change (Unitary.conjStarAlgAut ℝ (Matrix (Fin k) (Fin k) ℝ) hH.eigenvectorUnitary)
        (diagonal (RCLike.ofReal ∘ hH.eigenvalues)) = _
    rw [Unitary.conjStarAlgAut_apply]
    norm_num [Function.comp_def]
  obtain ⟨V, a, hVU, haE, hUU, hpos, hspec⟩ := key
  rw [eigenRotation_def, eigenModes_def, dite_eq_left hH, dite_eq_left hH, ← hVU, ← haE]
  clear hA hH hVU haE
  subst hspec
  have hdetU : V.det * V.det = 1 := by
    have h := congrArg Matrix.det hUU
    rw [Matrix.det_mul, Matrix.det_one, show star V = Vᵀ from rfl, Matrix.det_transpose] at h
    exact h
  refine ⟨?_, hpos, ?_, ?_⟩
  · rw [show star V = Vᵀ from rfl, Matrix.det_transpose]
    nlinarith [abs_nonneg V.det, abs_mul V.det V.det, sq_abs V.det]
  · intro y
    rw [show (V * Matrix.diagonal a * star V).mulVec y
        = V.mulVec ((Matrix.diagonal a).mulVec ((star V).mulVec y)) by
      simp [Matrix.mulVec_mulVec, mul_assoc]]
    rw [Matrix.dotProduct_mulVec]
    rw [show y ᵥ* V = (star V).mulVec y by
      rw [show star V = Vᵀ from rfl, Matrix.mulVec_transpose]]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  · rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal,
      show star V = Vᵀ from rfl, Matrix.det_transpose]
    rw [show V.det * (∏ i, a i) * V.det = (V.det * V.det) * ∏ i, a i by ring]
    rw [hdetU, one_mul]

/-- Linear transformations of unit absolute determinant composed with translations preserve
Lebesgue measure on `Fin k → ℝ`. -/
theorem measurePreserving_mulVec_add (O : Matrix (Fin k) (Fin k) ℝ) (hO : |O.det| = 1)
    (c : Fin k → ℝ) :
    MeasurePreserving (fun y : Fin k → ℝ ↦ O.mulVec (y + c)) volume volume := by
  have hd : O.det ≠ 0 := by
    intro h0
    rw [h0] at hO
    simp at hO
  have hlin : MeasurePreserving (fun y : Fin k → ℝ ↦ O.mulVec y) volume volume := by
    refine ⟨(Matrix.toLin' O).continuous_of_finiteDimensional.measurable, ?_⟩
    rw [show (fun y : Fin k → ℝ ↦ O.mulVec y) = ⇑(Matrix.toLin' O) from rfl,
      Real.map_matrix_volume_pi_eq_smul_volume_pi hd, abs_inv, hO]
    simp
  exact hlin.comp (measurePreserving_add_right volume c)

/-- Linear transformations of unit absolute determinant composed with translations are measurable
embeddings of `Fin k → ℝ`. -/
theorem measurableEmbedding_mulVec_add (O : Matrix (Fin k) (Fin k) ℝ) (hO : |O.det| = 1)
    (c : Fin k → ℝ) :
    MeasurableEmbedding (fun y : Fin k → ℝ ↦ O.mulVec (y + c)) := by
  have hd : O.det ≠ 0 := by
    intro h0
    rw [h0] at hO
    simp at hO
  have inv : Invertible O := O.invertibleOfIsUnitDet (isUnit_iff_ne_zero.2 hd)
  have hlin : MeasurableEmbedding (fun y : Fin k → ℝ ↦ O.mulVec y) := by
    have he : (fun y : Fin k → ℝ ↦ O.mulVec y) = ⇑(Matrix.toLinearEquiv' O inv) := rfl
    rw [he]
    exact ((Matrix.toLinearEquiv' O inv).toContinuousLinearEquiv.toHomeomorph).measurableEmbedding
  exact hlin.comp (Homeomorph.addRight c).measurableEmbedding

end OrthogonalDiagonalization

section GeneralFresnelAndGeneratingFunctional

variable {k : ℕ}

/-- Quadratic free-field action `(1 / 2) ⟨y, A y⟩` for a matrix `A`. -/
def quadAction (A : Matrix (Fin k) (Fin k) ℝ) (y : Fin k → ℝ) : ℝ :=
  1 / 2 * (y ⬝ᵥ A.mulVec y)

/-- Definitional unfolding of `quadAction`. -/
theorem quadAction_def (A : Matrix (Fin k) (Fin k) ℝ) (y : Fin k → ℝ) :
    quadAction A y = 1 / 2 * (y ⬝ᵥ A.mulVec y) :=
  by rfl

/-- Oscillating Feynman kernel `exp((i / 2) ⟨y, A y⟩)` for a matrix `A`. -/
def quadKernel (A : Matrix (Fin k) (Fin k) ℝ) (y : Fin k → ℝ) : ℂ :=
  Complex.exp (Complex.I * (quadAction A y : ℂ))

/-- Definitional unfolding of `quadKernel`. -/
theorem quadKernel_def (A : Matrix (Fin k) (Fin k) ℝ) (y : Fin k → ℝ) :
    quadKernel A y = Complex.exp (Complex.I * (quadAction A y : ℂ)) :=
  by rfl

/-- General finite-dimensional Fresnel value `(2π)^{k/2} exp(iπ k / 4) (det A)^{-1/2}`. -/
def fresnelValueGeneral (A : Matrix (Fin k) (Fin k) ℝ) : ℂ :=
  (((Real.sqrt (2 * Real.pi)) ^ k / Real.sqrt A.det : ℝ) : ℂ)
    * Complex.exp (Complex.I * (Real.pi / 4)) ^ k

/-- Definitional unfolding of `fresnelValueGeneral`. -/
theorem fresnelValueGeneral_def (A : Matrix (Fin k) (Fin k) ℝ) :
    fresnelValueGeneral A =
      (((Real.sqrt (2 * Real.pi)) ^ k / Real.sqrt A.det : ℝ) : ℂ)
        * Complex.exp (Complex.I * (Real.pi / 4)) ^ k :=
  by rfl

/-- Non-vanishing of `fresnelValueGeneral A` for a positive-definite matrix `A`. -/
theorem fresnelValueGeneral_ne_zero (A : Matrix (Fin k) (Fin k) ℝ) (hA : A.PosDef) :
    fresnelValueGeneral A ≠ 0 := by
  rw [fresnelValueGeneral_def]
  refine mul_ne_zero ?_ (pow_ne_zero _ (Complex.exp_ne_zero _))
  simp only [ne_eq, Complex.ofReal_eq_zero, div_eq_zero_iff, pow_eq_zero_iff', not_or]
  constructor
  · intro h
    exact absurd (Real.sqrt_eq_zero'.1 h.1) (by nlinarith [Real.pi_pos])
  · exact (Real.sqrt_pos.2 hA.det_pos).ne'

/-- Cube `Q_R(A, c) = {y ∈ ℝᵏ | O (y + c) ∈ [-R, R]^k}` adapted to the eigenbasis of `A` and
centered at `-c`. -/
def adaptedCube (A : Matrix (Fin k) (Fin k) ℝ) (c : Fin k → ℝ) (R : ℝ) : Set (Fin k → ℝ) :=
  (fun y ↦ (eigenRotation A).mulVec (y + c)) ⁻¹' (Set.univ.pi fun _ : Fin k ↦ Set.Icc (-R) R)

/-- Definitional unfolding of `adaptedCube`. -/
theorem adaptedCube_def (A : Matrix (Fin k) (Fin k) ℝ) (c : Fin k → ℝ) (R : ℝ) :
    adaptedCube A c R =
      (fun y ↦ (eigenRotation A).mulVec (y + c)) ⁻¹'
        (Set.univ.pi fun _ : Fin k ↦ Set.Icc (-R) R) :=
  by rfl

/-- Reduction of `quadKernel A y` to the diagonal `oscKernel` in eigenbasis coordinates. -/
theorem quadKernel_eq_oscKernel (A : Matrix (Fin k) (Fin k) ℝ) (hA : A.PosDef) (y : Fin k → ℝ) :
    quadKernel A y = oscKernel (eigenModes A) ((eigenRotation A).mulVec y) := by
  obtain ⟨-, -, hq, -⟩ := eigenRotation_spec A hA
  rw [quadKernel_def, oscKernel_eq, quadAction_def, hq y]

/-- Identification of `fresnelValueGeneral A` with the diagonal product
`fresnelValue (eigenModes A)`. -/
theorem fresnelValueGeneral_eq (A : Matrix (Fin k) (Fin k) ℝ) (hA : A.PosDef) :
    fresnelValueGeneral A = fresnelValue (eigenModes A) := by
  obtain ⟨-, hpos, -, hdet⟩ := eigenRotation_spec A hA
  rw [fresnelValue_eq _ hpos, fresnelValueGeneral_def, Matrix.det_diagonal, hdet]

/-- Change-of-variables identity transforming integrals over `adaptedCube A c R` into integrals
over `[-R, R]^k`. -/
theorem setIntegral_adaptedCube (A : Matrix (Fin k) (Fin k) ℝ) (hA : A.PosDef)
    (c : Fin k → ℝ) (R : ℝ) (f : (Fin k → ℝ) → ℂ) :
    ∫ y in adaptedCube A c R, f ((eigenRotation A).mulVec (y + c))
      = ∫ z in Set.univ.pi (fun _ : Fin k ↦ Set.Icc (-R) R), f z := by
  obtain ⟨hO, -, -, -⟩ := eigenRotation_spec A hA
  rw [adaptedCube_def]
  exact (measurePreserving_mulVec_add (eigenRotation A) hO c).setIntegral_preimage_emb
    (measurableEmbedding_mulVec_add (eigenRotation A) hO c) f _

/-- Fresnel determinant formula for a general real symmetric positive-definite action:
`lim_{R → ∞} ∫_{Q_R(A, 0)} exp((i / 2) ⟨y, A y⟩) dy = (2π)^{k/2} exp(iπ k / 4) (det A)^{-1/2}`. -/
theorem freeField_fresnel_formula_general (A : Matrix (Fin k) (Fin k) ℝ) (hA : A.PosDef) :
    Tendsto (fun R : ℝ ↦ ∫ y in adaptedCube A 0 R, quadKernel A y) atTop
      (𝓝 (fresnelValueGeneral A)) := by
  obtain ⟨hO, hpos, -, -⟩ := eigenRotation_spec A hA
  have hEq : ∀ R : ℝ, (∫ y in adaptedCube A 0 R, quadKernel A y)
      = ∫ z in Set.univ.pi (fun _ : Fin k ↦ Set.Icc (-R) R), oscKernel (eigenModes A) z := by
    intro R
    rw [← setIntegral_adaptedCube A hA 0 R (oscKernel (eigenModes A))]
    have hmeas : MeasurableSet (adaptedCube A 0 R) := by
      rw [adaptedCube_def]
      exact (measurePreserving_mulVec_add (eigenRotation A) hO 0).measurable
        (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)
    refine setIntegral_congr_fun hmeas fun y _ ↦ ?_
    rw [quadKernel_eq_oscKernel A hA, add_zero]
  simp_rw [hEq, fresnelValueGeneral_eq A hA]
  exact fresnel_multi _ hpos

/-- Basis-independent Fresnel formula: for any matrix `O` with `|det O| = 1` diagonalizing `A`
with positive eigenvalues `a`, the integral over `{y | O y ∈ [-R, R]^k}` converges to
`fresnelValueGeneral A`. -/
theorem freeField_fresnel_formula_of_orthogonal (A O : Matrix (Fin k) (Fin k) ℝ)
    (hO : |O.det| = 1) (a : Fin k → ℝ) (ha : ∀ i, 0 < a i)
    (hdiag : ∀ y, y ⬝ᵥ A.mulVec y = ∑ i, a i * (O.mulVec y i) ^ 2)
    (hdet : A.det = ∏ i, a i) :
    Tendsto (fun R : ℝ ↦
        ∫ y in (fun y ↦ O.mulVec y) ⁻¹' (Set.univ.pi fun _ : Fin k ↦ Set.Icc (-R) R),
          quadKernel A y)
      atTop (𝓝 (fresnelValueGeneral A)) := by
  have hval : fresnelValueGeneral A = fresnelValue a := by
    rw [fresnelValue_eq a ha, fresnelValueGeneral_def, Matrix.det_diagonal, hdet]
  have hEq : ∀ R : ℝ,
      (∫ y in (fun y ↦ O.mulVec y) ⁻¹' (Set.univ.pi fun _ : Fin k ↦ Set.Icc (-R) R),
        quadKernel A y) =
      ∫ z in Set.univ.pi (fun _ : Fin k ↦ Set.Icc (-R) R), oscKernel a z := by
    intro R
    have hmp : MeasurePreserving (fun y : Fin k → ℝ ↦ O.mulVec y) volume volume := by
      simpa only [add_zero] using measurePreserving_mulVec_add O hO 0
    have hemb : MeasurableEmbedding (fun y : Fin k → ℝ ↦ O.mulVec y) := by
      simpa only [add_zero] using measurableEmbedding_mulVec_add O hO 0
    rw [← hmp.setIntegral_preimage_emb hemb (oscKernel a)]
    have hmeas : MeasurableSet
        ((fun y ↦ O.mulVec y) ⁻¹' (Set.univ.pi fun _ : Fin k ↦ Set.Icc (-R) R)) :=
      hmp.measurable (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)
    refine setIntegral_congr_fun hmeas fun y _ ↦ ?_
    rw [quadKernel_def, oscKernel_eq, quadAction_def, hdiag y]
  simp_rw [hEq, hval]
  exact fresnel_multi a ha

/-- Symmetry `Aᵀ = A` of a real positive-definite matrix `A`. -/
theorem transpose_eq_of_posDef (A : Matrix (Fin k) (Fin k) ℝ) (hA : A.PosDef) : Aᵀ = A := by
  have h := hA.isHermitian
  rw [Matrix.IsHermitian] at h
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h

/-- Completing the square for a real symmetric positive-definite action:
`(1 / 2) ⟨y + A⁻¹ j, A (y + A⁻¹ j)⟩ = (1 / 2) ⟨y, A y⟩ + ⟨j, y⟩ + (1 / 2) ⟨j, A⁻¹ j⟩`. -/
theorem quadAction_shift (A : Matrix (Fin k) (Fin k) ℝ) (hA : A.PosDef) (j y : Fin k → ℝ) :
    quadAction A (y + A⁻¹.mulVec j)
      = quadAction A y + j ⬝ᵥ y + 1 / 2 * (j ⬝ᵥ A⁻¹.mulVec j) := by
  have hAT : Aᵀ = A := transpose_eq_of_posDef A hA
  have hinv : A.mulVec (A⁻¹.mulVec j) = j := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hA.det_pos.ne'),
      Matrix.one_mulVec]
  have hsym : ∀ v w : Fin k → ℝ, v ⬝ᵥ A.mulVec w = (A.mulVec v) ⬝ᵥ w := by
    intro v w
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hAT]
  have hinvsym : (A⁻¹.mulVec j) ⬝ᵥ j = j ⬝ᵥ A⁻¹.mulVec j := dotProduct_comm _ _
  simp only [quadAction_def]
  rw [Matrix.mulVec_add, hinv, dotProduct_add, add_dotProduct, add_dotProduct,
    hsym (A⁻¹.mulVec j) y, hinv, hinvsym, dotProduct_comm y j]
  ring

/-- Action with an external source `j`: `S_j(y) = (1 / 2) ⟨y, A y⟩ + ⟨j, y⟩`. -/
def sourceAction (A : Matrix (Fin k) (Fin k) ℝ) (j y : Fin k → ℝ) : ℝ :=
  quadAction A y + j ⬝ᵥ y

/-- Definitional unfolding of `sourceAction`. -/
theorem sourceAction_def (A : Matrix (Fin k) (Fin k) ℝ) (j y : Fin k → ℝ) :
    sourceAction A j y = quadAction A y + j ⬝ᵥ y :=
  by rfl

/-- Feynman kernel with an external source `j`: `exp(i S_j(y))`. -/
def sourceKernel (A : Matrix (Fin k) (Fin k) ℝ) (j y : Fin k → ℝ) : ℂ :=
  Complex.exp (Complex.I * (sourceAction A j y : ℂ))

/-- Definitional unfolding of `sourceKernel`. -/
theorem sourceKernel_def (A : Matrix (Fin k) (Fin k) ℝ) (j y : Fin k → ℝ) :
    sourceKernel A j y = Complex.exp (Complex.I * (sourceAction A j y : ℂ)) :=
  by rfl

/-- Generating functional `Z(j)` of the free field, defined as the limit as `R → ∞` of the
integrals of `exp(i S_j(y))` over the shifted adapted cubes `Q_R(A, A⁻¹ j)`. -/
def freeFieldGeneratingFunctional (A : Matrix (Fin k) (Fin k) ℝ) (j : Fin k → ℝ) : ℂ :=
  limUnder atTop (fun R : ℝ ↦ ∫ y in adaptedCube A (A⁻¹.mulVec j) R, sourceKernel A j y)

/-- Definitional unfolding of `freeFieldGeneratingFunctional`. -/
theorem freeFieldGeneratingFunctional_def (A : Matrix (Fin k) (Fin k) ℝ) (j : Fin k → ℝ) :
    freeFieldGeneratingFunctional A j =
      limUnder atTop (fun R : ℝ ↦ ∫ y in adaptedCube A (A⁻¹.mulVec j) R, sourceKernel A j y) :=
  by rfl

/-- Convergence of the shifted adapted-cube integrals to
`(2π)^{k/2} exp(iπ k / 4) (det A)^{-1/2} exp(-(i / 2) ⟨j, A⁻¹ j⟩)`. -/
theorem freeFieldGeneratingFunctional_tendsto (A : Matrix (Fin k) (Fin k) ℝ) (hA : A.PosDef)
    (j : Fin k → ℝ) :
    Tendsto (fun R : ℝ ↦ ∫ y in adaptedCube A (A⁻¹.mulVec j) R, sourceKernel A j y) atTop
      (𝓝 (fresnelValueGeneral A
            * Complex.exp (-(Complex.I / 2) * ((j ⬝ᵥ A⁻¹.mulVec j : ℝ) : ℂ)))) := by
  obtain ⟨hO, hpos, -, -⟩ := eigenRotation_spec A hA
  set c : Fin k → ℝ := A⁻¹.mulVec j with hc
  have hker : ∀ y : Fin k → ℝ, sourceKernel A j y
      = Complex.exp (-(Complex.I / 2) * ((j ⬝ᵥ A⁻¹.mulVec j : ℝ) : ℂ))
        * oscKernel (eigenModes A) ((eigenRotation A).mulVec (y + c)) := by
    intro y
    rw [← quadKernel_eq_oscKernel A hA, quadKernel_def, quadAction_shift A hA j y, ← hc,
      sourceKernel_def, ← Complex.exp_add, sourceAction_def]
    congr 1
    push_cast
    ring
  have hEq : ∀ R : ℝ, (∫ y in adaptedCube A c R, sourceKernel A j y)
      = Complex.exp (-(Complex.I / 2) * ((j ⬝ᵥ A⁻¹.mulVec j : ℝ) : ℂ))
        * ∫ z in Set.univ.pi (fun _ : Fin k ↦ Set.Icc (-R) R), oscKernel (eigenModes A) z := by
    intro R
    rw [← setIntegral_adaptedCube A hA c R (oscKernel (eigenModes A)),
      ← MeasureTheory.integral_const_mul]
    have hmeas : MeasurableSet (adaptedCube A c R) := by
      rw [adaptedCube_def]
      exact (measurePreserving_mulVec_add (eigenRotation A) hO c).measurable
        (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)
    exact setIntegral_congr_fun hmeas fun y _ ↦ hker y
  simp_rw [hEq]
  rw [mul_comm (fresnelValueGeneral A)]
  refine Tendsto.const_mul _ ?_
  rw [fresnelValueGeneral_eq A hA]
  exact fresnel_multi _ hpos

/-- Closed-form value of the free-field generating functional:
`Z(j) = (2π)^{k/2} exp(iπ k / 4) (det A)^{-1/2} exp(-(i / 2) ⟨j, A⁻¹ j⟩)`. -/
theorem freeFieldGeneratingFunctional_value (A : Matrix (Fin k) (Fin k) ℝ) (hA : A.PosDef)
    (j : Fin k → ℝ) :
    freeFieldGeneratingFunctional A j
      = fresnelValueGeneral A
        * Complex.exp (-(Complex.I / 2) * ((j ⬝ᵥ A⁻¹.mulVec j : ℝ) : ℂ)) := by
  rw [freeFieldGeneratingFunctional_def]
  exact (freeFieldGeneratingFunctional_tendsto A hA j).limUnder_eq

/-- Value of the generating functional at zero external source: `Z(0) = fresnelValueGeneral A`. -/
theorem freeFieldGeneratingFunctional_zero (A : Matrix (Fin k) (Fin k) ℝ) (hA : A.PosDef) :
    freeFieldGeneratingFunctional A 0 = fresnelValueGeneral A := by
  rw [freeFieldGeneratingFunctional_value A hA]
  simp

/-- Non-vanishing of the free-field partition function `Z(0) ≠ 0`. -/
theorem freeFieldGeneratingFunctional_zero_ne_zero (A : Matrix (Fin k) (Fin k) ℝ)
    (hA : A.PosDef) :
    freeFieldGeneratingFunctional A 0 ≠ 0 := by
  rw [freeFieldGeneratingFunctional_zero A hA]
  exact fresnelValueGeneral_ne_zero A hA

end GeneralFresnelAndGeneratingFunctional

section TwoPointFunction

variable {k : ℕ}

/-- Normalized generating functional `Ẑ(j) = exp(-(i / 2) ⟨j, A⁻¹ j⟩) = Z(j) / Z(0)`. -/
def normalizedGeneratingFunctional (A : Matrix (Fin k) (Fin k) ℝ) (j : Fin k → ℝ) : ℂ :=
  Complex.exp (-(Complex.I / 2) * ((j ⬝ᵥ A⁻¹.mulVec j : ℝ) : ℂ))

/-- Definitional unfolding of `normalizedGeneratingFunctional`. -/
theorem normalizedGeneratingFunctional_def (A : Matrix (Fin k) (Fin k) ℝ) (j : Fin k → ℝ) :
    normalizedGeneratingFunctional A j =
      Complex.exp (-(Complex.I / 2) * ((j ⬝ᵥ A⁻¹.mulVec j : ℝ) : ℂ)) :=
  by rfl

/-- Quotient identity `Ẑ(j) = Z(j) / Z(0)` for positive-definite `A`. -/
theorem normalizedGeneratingFunctional_eq (A : Matrix (Fin k) (Fin k) ℝ) (hA : A.PosDef)
    (j : Fin k → ℝ) :
    normalizedGeneratingFunctional A j
      = freeFieldGeneratingFunctional A j / freeFieldGeneratingFunctional A 0 := by
  rw [freeFieldGeneratingFunctional_value A hA, freeFieldGeneratingFunctional_zero A hA,
    normalizedGeneratingFunctional_def]
  have hF := fresnelValueGeneral_ne_zero A hA
  rw [mul_comm (fresnelValueGeneral A)]
  field_simp

/-- Directional second derivative `(d² / dt²)|_{t=0} Ẑ(t v) = -i ⟨v, A⁻¹ v⟩`. -/
theorem deriv_two_normalizedGeneratingFunctional (A : Matrix (Fin k) (Fin k) ℝ)
    (v : Fin k → ℝ) :
    deriv (deriv (fun t : ℝ ↦ normalizedGeneratingFunctional A (t • v))) 0
      = -Complex.I * ((v ⬝ᵥ A⁻¹.mulVec v : ℝ) : ℂ) := by
  set Q : ℝ := v ⬝ᵥ A⁻¹.mulVec v with hQ
  set c : ℂ := -(Complex.I / 2) * (Q : ℂ) with hcdef
  have hfun : (fun t : ℝ ↦ normalizedGeneratingFunctional A (t • v))
      = fun t : ℝ ↦ Complex.exp (c * (t : ℂ) ^ 2) := by
    funext t
    rw [normalizedGeneratingFunctional_def, hcdef]
    congr 1
    have : (t • v) ⬝ᵥ A⁻¹.mulVec (t • v) = t ^ 2 * Q := by
      rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, hQ]
      simp [smul_eq_mul]
      ring
    rw [this]
    push_cast
    ring
  rw [hfun]
  have hof : ∀ t : ℝ, HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 t :=
    fun t ↦ Complex.ofRealCLM.hasDerivAt (x := t)
  have h1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ) ^ 2))
      (c * (2 * (t : ℂ)) * Complex.exp (c * (t : ℂ) ^ 2)) t := by
    intro t
    have h := (((hof t).pow 2).const_mul c).cexp
    simp only [Pi.pow_apply] at h
    convert h using 1
    ring
  have hderiv : deriv (fun t : ℝ ↦ Complex.exp (c * (t : ℂ) ^ 2))
      = fun t : ℝ ↦ c * (2 * (t : ℂ)) * Complex.exp (c * (t : ℂ) ^ 2) := by
    funext t
    exact (h1 t).deriv
  rw [hderiv]
  have h2 : HasDerivAt (fun t : ℝ ↦ c * (2 * (t : ℂ)) * Complex.exp (c * (t : ℂ) ^ 2))
      (2 * c) 0 := by
    have hA' : HasDerivAt (fun t : ℝ ↦ c * (2 * (t : ℂ))) (c * 2) 0 := by
      simpa using ((hof 0).const_mul 2).const_mul c
    have h := hA'.mul (h1 0)
    simp only [Pi.mul_def] at h
    convert h using 1
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, add_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    ring
  rw [h2.deriv, hcdef]
  ring

/-- Inverse covariance entry `(A⁻¹)_{pq}`. -/
def freeFieldTwoPoint (A : Matrix (Fin k) (Fin k) ℝ) (p q : Fin k) : ℝ :=
  A⁻¹ p q

/-- Definitional unfolding of `freeFieldTwoPoint`. -/
theorem freeFieldTwoPoint_eq_inv (A : Matrix (Fin k) (Fin k) ℝ) (p q : Fin k) :
    freeFieldTwoPoint A p q = A⁻¹ p q :=
  by rfl

/-- Two-point correlation `⟨y_p y_q⟩` defined via polarization of the second directional
derivative of the normalized generating functional `Ẑ` at zero source. -/
def freeFieldTwoPointHK (A : Matrix (Fin k) (Fin k) ℝ) (p q : Fin k) : ℂ :=
  -((deriv (deriv (fun t : ℝ ↦
        normalizedGeneratingFunctional A
          (t • ((Pi.single p 1 : Fin k → ℝ) + (Pi.single q 1 : Fin k → ℝ))))) 0
      - deriv (deriv (fun t : ℝ ↦
          normalizedGeneratingFunctional A (t • (Pi.single p 1 : Fin k → ℝ)))) 0
      - deriv (deriv (fun t : ℝ ↦
          normalizedGeneratingFunctional A (t • (Pi.single q 1 : Fin k → ℝ)))) 0) / 2)

/-- Definitional unfolding of `freeFieldTwoPointHK`. -/
theorem freeFieldTwoPointHK_def (A : Matrix (Fin k) (Fin k) ℝ) (p q : Fin k) :
    freeFieldTwoPointHK A p q =
      -((deriv (deriv (fun t : ℝ ↦
            normalizedGeneratingFunctional A
              (t • ((Pi.single p 1 : Fin k → ℝ) + (Pi.single q 1 : Fin k → ℝ))))) 0
          - deriv (deriv (fun t : ℝ ↦
              normalizedGeneratingFunctional A (t • (Pi.single p 1 : Fin k → ℝ)))) 0
          - deriv (deriv (fun t : ℝ ↦
              normalizedGeneratingFunctional A (t • (Pi.single q 1 : Fin k → ℝ)))) 0) / 2) :=
  by rfl

private theorem single_dotProduct_mulVec_single (A : Matrix (Fin k) (Fin k) ℝ) (p q : Fin k) :
    (Pi.single p 1 : Fin k → ℝ) ⬝ᵥ A.mulVec (Pi.single q 1 : Fin k → ℝ) = A p q := by
  simp [Matrix.mulVec_single]

/-- Real-time two-point correlation function of the free field: `⟨y_p y_q⟩ = i (A⁻¹)_{pq}` for a
real symmetric positive-definite matrix `A`. -/
theorem freeField_two_point_HK (A : Matrix (Fin k) (Fin k) ℝ) (hA : A.PosDef) (p q : Fin k) :
    freeFieldTwoPointHK A p q = Complex.I * (freeFieldTwoPoint A p q : ℂ) := by
  have hsym : A⁻¹ q p = A⁻¹ p q := by
    have h2 := hA.inv.isHermitian.apply q p
    simpa using h2.symm
  rw [freeFieldTwoPointHK_def, deriv_two_normalizedGeneratingFunctional,
    deriv_two_normalizedGeneratingFunctional, deriv_two_normalizedGeneratingFunctional]
  have hexp : ((Pi.single p 1 : Fin k → ℝ) + (Pi.single q 1 : Fin k → ℝ)) ⬝ᵥ
      A⁻¹.mulVec ((Pi.single p 1 : Fin k → ℝ) + (Pi.single q 1 : Fin k → ℝ))
      = A⁻¹ p p + A⁻¹ p q + A⁻¹ q p + A⁻¹ q q := by
    rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct,
      single_dotProduct_mulVec_single, single_dotProduct_mulVec_single,
      single_dotProduct_mulVec_single, single_dotProduct_mulVec_single]
    ring
  rw [hexp, single_dotProduct_mulVec_single, single_dotProduct_mulVec_single, hsym,
    freeFieldTwoPoint_eq_inv]
  push_cast
  ring

end TwoPointFunction

end Papers.arxiv_2610_37346
