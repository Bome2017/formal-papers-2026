module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aagashram Neelakandan, Karsten Albe,
   Bernhard Eidel, "Atomistic-Continuum Coupling by Homogenization", arXiv:2605.25286 (v1),
   https://arxiv.org/abs/2605.25286v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.ContinuumStrain
public import TauCeti.Analysis.Matrix.Polar

import TauCeti.Analysis.Matrix.LDL
import TauCeti.Analysis.Matrix.Triangular
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# QR Factorization, Right Polar Decomposition, and Nanoscale Cell Kinematics

Kinematic decompositions for finite-strain atomistic-continuum coupling proved under standard
Lean axioms: upper-triangular positive-diagonal stretch matrices (`IsUpperTriangularPosDiag`) and
their trivial intersection with $\mathrm{O}(n)$; canonical positive-diagonal QR factorization
$\bm{F} = \bm{Q}\,\bm{R}_{\mathrm{qr}}$ (`qrRot`, `qrStretch`) with $\mathrm{SO}(n)$
specialization ($\det\bm{F} > 0$), strain invariance, and periodic nanoscale cell update
$\bm{H}(\bm{R}_{\mathrm{qr}}) = \bm{R}_{\mathrm{qr}}\bm{H}_0$ (`deformedCellMatrix`); right polar
decomposition $\bm{F} = \bm{R}_{\mathrm{p}}\bm{U}$ (`rightPolarRot`, `rightPolarStretch`) and its
factorization $\bm{R}_{\mathrm{p}} = \bm{Q}\bm{W}$ via $\bm{R}_{\mathrm{qr}} = \bm{W}\bm{U}$; and
the two-path unit-hypercube deformation equivalence together with the planar sheared deformation
diagram example (`planarShearedDeformation`).

## Main declarations

- `IsUpperTriangularPosDiag`, `isUpperTriangularPosDiag_iff`, `isUpperTriangularPosDiag_one`,
  `IsUpperTriangularPosDiag.det_pos`, `IsUpperTriangularPosDiag.isUnit`,
  `IsUpperTriangularPosDiag.mul`, `IsUpperTriangularPosDiag.inv`,
  `eq_one_of_mem_orthogonalGroup_of_isUpperTriangularPosDiag`.
- `existsUnique_qr_posDiag`, `qrRot`, `qrStretch`, `qrRot_mem_orthogonalGroup`,
  `isUpperTriangularPosDiag_qrStretch`, `qrRot_mul_qrStretch`, `qrRot_mem_specialOrthogonalGroup`,
  `det_qrStretch_of_det_pos`, `eq_qrRot_and_eq_qrStretch_of_mul_eq`,
  `qrRot_mul_of_mem_orthogonalGroup`, `qrStretch_mul_of_mem_orthogonalGroup`,
  `rightCauchyGreen_qrStretch`, `greenStVenant_qrStretch`, `deformedCellMatrix`,
  `det_deformedCellMatrix_qrStretch`, `deformedCellMatrix_mulVec_inv_mulVec`.
- `existsUnique_rightPolar`, `rightPolarRot`, `rightPolarStretch`,
  `rightPolarRot_mem_orthogonalGroup`, `rightPolarRot_mem_specialOrthogonalGroup`,
  `posDef_rightPolarStretch`, `isSymm_rightPolarStretch`, `rightPolarStretch_mul_self`,
  `rightPolar_of_qr_and_triangular_polar`, `rightPolarRot_eq_qrRot_mul`,
  `rightPolarStretch_qrStretch`, `qrStretch_eq_rightPolarRot_qrStretch_mul_rightPolarStretch`,
  `rightPolarRot_qrStretch_mem_specialOrthogonalGroup`.
- `unitCubeImage_polar_eq_qr_via_triangular`, `qrStretch_mulVec_basisZero_fin_two`,
  `planarShearedDeformation`, `planarShearedDeformation_properties`.

## Source correspondence

- `antrag_text.tex` (`arXiv:2605.25286v1`), Subsection 4.2:
  `IsUpperTriangularPosDiag`, `existsUnique_qr_posDiag`, `qrRot`, `qrStretch`,
  `qrRot_mem_specialOrthogonalGroup`, `rightCauchyGreen_qrStretch`, `greenStVenant_qrStretch`,
  `deformedCellMatrix`, `det_deformedCellMatrix_qrStretch`,
  `deformedCellMatrix_mulVec_inv_mulVec`.
- `appendix_Data.tex` (`arXiv:2605.25286v1`), Appendix A (lines
  53–181) and TikZ diagram `\label{fig:QR-vs-Polar}`: `existsUnique_rightPolar`, `rightPolarRot`,
  `rightPolarStretch`, `rightPolar_of_qr_and_triangular_polar`, `rightPolarRot_eq_qrRot_mul`,
  `rightPolarStretch_qrStretch`, `qrStretch_eq_rightPolarRot_qrStretch_mul_rightPolarStretch`,
  `rightPolarRot_qrStretch_mem_specialOrthogonalGroup`,
  `unitCubeImage_polar_eq_qr_via_triangular`, `qrStretch_mulVec_basisZero_fin_two`,
  `planarShearedDeformation`, `planarShearedDeformation_properties`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_25286

open scoped Matrix MatrixOrder

/-! ### 1. Upper-Triangular Stretch Matrices with Positive Diagonal -/

section UpperTriangularPosDiag

variable {n : ℕ}

/-- Upper-triangular real `n × n` matrix with strictly positive diagonal entries, modeling the
canonical stretch factor $\bm{R}_{\mathrm{qr}}$ in $\bm{F} = \bm{Q}\,\bm{R}_{\mathrm{qr}}$. -/
def IsUpperTriangularPosDiag (R : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  R.BlockTriangular id ∧ ∀ i : Fin n, 0 < R i i

theorem isUpperTriangularPosDiag_def (R : Matrix (Fin n) (Fin n) ℝ) :
    IsUpperTriangularPosDiag R = (R.BlockTriangular id ∧ ∀ i : Fin n, 0 < R i i) := by rfl

@[simp, grind =] theorem isUpperTriangularPosDiag_iff {R : Matrix (Fin n) (Fin n) ℝ} :
    IsUpperTriangularPosDiag R ↔ R.BlockTriangular id ∧ ∀ i : Fin n, 0 < R i i := Iff.rfl

/-- An `IsUpperTriangularPosDiag` matrix is upper triangular (`BlockTriangular id`). -/
theorem IsUpperTriangularPosDiag.blockTriangular {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : IsUpperTriangularPosDiag R) : R.BlockTriangular id := hR.1

/-- Every diagonal entry of an `IsUpperTriangularPosDiag` matrix is strictly positive. -/
theorem IsUpperTriangularPosDiag.diag_pos {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : IsUpperTriangularPosDiag R) (i : Fin n) : 0 < R i i := hR.2 i

/-- The `n × n` identity matrix is upper triangular with strictly positive diagonal. -/
theorem isUpperTriangularPosDiag_one : IsUpperTriangularPosDiag (1 : Matrix (Fin n) (Fin n) ℝ) :=
  ⟨Matrix.blockTriangular_one, fun _ ↦ by simp⟩

/-- Every `IsUpperTriangularPosDiag` matrix has strictly positive determinant. -/
theorem IsUpperTriangularPosDiag.det_pos {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : IsUpperTriangularPosDiag R) : 0 < R.det := by
  rw [Matrix.det_of_isUpperTriangular hR.1]; exact Finset.prod_pos fun i _ ↦ hR.2 i

/-- Every `IsUpperTriangularPosDiag` matrix is invertible in `Matrix (Fin n) (Fin n) ℝ`. -/
theorem IsUpperTriangularPosDiag.isUnit {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : IsUpperTriangularPosDiag R) : IsUnit R :=
  (Matrix.isUnit_iff_isUnit_det R).mpr (isUnit_iff_ne_zero.mpr hR.det_pos.ne')

/-- Upper-triangular matrices with positive diagonal are closed under matrix multiplication. -/
theorem IsUpperTriangularPosDiag.mul {R₁ R₂ : Matrix (Fin n) (Fin n) ℝ}
    (h₁ : IsUpperTriangularPosDiag R₁) (h₂ : IsUpperTriangularPosDiag R₂) :
    IsUpperTriangularPosDiag (R₁ * R₂) := by
  refine ⟨h₁.1.mul h₂.1, fun i ↦ ?_⟩
  rw [Matrix.mul_apply_diag_of_isUpperTriangular h₁.1 h₂.1]
  exact mul_pos (h₁.2 i) (h₂.2 i)

/-- Upper-triangular matrices with positive diagonal are closed under nonsingular inversion. -/
theorem IsUpperTriangularPosDiag.inv {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : IsUpperTriangularPosDiag R) : IsUpperTriangularPosDiag R⁻¹ := by
  let _ : Invertible R := hR.isUnit.invertible
  refine ⟨Matrix.blockTriangular_inv_of_blockTriangular hR.1, fun i ↦ ?_⟩
  rw [eq_inv_of_mul_eq_one_left (Matrix.inv_apply_diag_mul_of_isUpperTriangular hR.1 i)]
  exact inv_pos.mpr (hR.2 i)

/-- The orthogonal group `O(n)` intersects upper-triangular positive-diagonal matrices trivially:
if `Q ∈ Matrix.orthogonalGroup (Fin n) ℝ` and `IsUpperTriangularPosDiag Q`, then `Q = 1`. -/
theorem eq_one_of_mem_orthogonalGroup_of_isUpperTriangularPosDiag
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hR : IsUpperTriangularPosDiag Q) : Q = 1 :=
  Matrix.IsUpperTriangular.eq_one_of_mem_unitaryGroup hR.1 hQ hR.2

end UpperTriangularPosDiag

/-! ### 2. Canonical Positive-Diagonal QR Factorization and Nanoscale Cell Update -/

section QRFactorization

variable {n : ℕ}

private lemma transpose_mul_self_of_mem_orthogonalGroup {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) : Qᵀ * Q = 1 := by
  simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.mem_unitaryGroup_iff'.mp hQ

private lemma isUnit_of_mem_orthogonalGroup {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) : IsUnit Q :=
  (Unitary.toUnits (⟨Q, hQ⟩ : Matrix.orthogonalGroup (Fin n) ℝ)).isUnit

private lemma isUnit_of_det_pos {F : Matrix (Fin n) (Fin n) ℝ} (hF : 0 < F.det) : IsUnit F :=
  (Matrix.isUnit_iff_isUnit_det F).mpr (isUnit_iff_ne_zero.mpr hF.ne')

private lemma det_sq_eq_one_of_mem_orthogonalGroup {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) : Q.det * Q.det = 1 := by
  simpa only [Unitary.mem_iff, star_trivial, and_self] using Matrix.det_of_mem_unitary hQ

/-- Existence and uniqueness of the positive-diagonal QR factorization: every invertible real
matrix `F` factors uniquely as `F = Q * R` with `Q ∈ Matrix.orthogonalGroup (Fin n) ℝ` and
`IsUpperTriangularPosDiag R`. -/
theorem existsUnique_qr_posDiag {F : Matrix (Fin n) (Fin n) ℝ} (hF : IsUnit F) :
    ∃! QR : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ,
      QR.1 ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧ IsUpperTriangularPosDiag QR.2 ∧
        QR.1 * QR.2 = F := by
  have hC : (Fᴴ * F).PosDef :=
    Matrix.PosDef.conjTranspose_mul_self F (Matrix.mulVec_injective_iff_isUnit.mpr hF)
  obtain ⟨R, hRtri, hRpos, hRR⟩ := hC.exists_isUpperTriangular_conjTranspose_mul_self_eq
  simp only [Matrix.conjTranspose_eq_transpose_of_trivial] at hRR
  have hR : IsUpperTriangularPosDiag R := ⟨hRtri, hRpos⟩
  have hRdet : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR.isUnit
  have hQ : F * R⁻¹ ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul]
    calc R⁻¹ᵀ * Fᵀ * (F * R⁻¹) = R⁻¹ᵀ * (Fᵀ * F) * R⁻¹ := by simp only [Matrix.mul_assoc]
      _ = (R * R⁻¹)ᵀ * (R * R⁻¹) := by
          rw [← hRR]; simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.mul_nonsing_inv R hRdet, Matrix.transpose_one, Matrix.one_mul]
  have hmul : F * R⁻¹ * R = F := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul R hRdet, Matrix.mul_one]
  refine ⟨(F * R⁻¹, R), ⟨hQ, hR, hmul⟩, ?_⟩
  rintro ⟨Q₁, R₁⟩ ⟨hQ₁, hR₁, hQR₁⟩
  have hR₁det : IsUnit R₁.det := (Matrix.isUnit_iff_isUnit_det R₁).mp hR₁.isUnit
  have hQtQ : (F * R⁻¹)ᵀ * Q₁ = R * R₁⁻¹ := by
    calc (F * R⁻¹)ᵀ * Q₁ = (F * R⁻¹)ᵀ * (Q₁ * R₁ * R₁⁻¹) := by
          rw [Matrix.mul_assoc Q₁ R₁, Matrix.mul_nonsing_inv R₁ hR₁det, Matrix.mul_one]
      _ = (F * R⁻¹)ᵀ * (F * R⁻¹ * R * R₁⁻¹) := by rw [hQR₁, hmul]
      _ = ((F * R⁻¹)ᵀ * (F * R⁻¹)) * (R * R₁⁻¹) := by simp only [Matrix.mul_assoc]
      _ = R * R₁⁻¹ := by rw [transpose_mul_self_of_mem_orthogonalGroup hQ, Matrix.one_mul]
  have hQtQ_orth : (F * R⁻¹)ᵀ * Q₁ ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
    Submonoid.mul_mem _ (Matrix.transpose_mem_unitaryGroup_iff.mpr hQ) hQ₁
  have hRR₁_one : R * R₁⁻¹ = 1 :=
    eq_one_of_mem_orthogonalGroup_of_isUpperTriangularPosDiag (hQtQ ▸ hQtQ_orth) (hR.mul hR₁.inv)
  have hR_eq : R₁ = R := by
    calc R₁ = R * R₁⁻¹ * R₁ := by rw [hRR₁_one, Matrix.one_mul]
      _ = R := by rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul R₁ hR₁det, Matrix.mul_one]
  have hQ_eq : Q₁ = F * R⁻¹ := by
    calc Q₁ = Q₁ * R₁ * R₁⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv R₁ hR₁det, Matrix.mul_one]
      _ = F * R⁻¹ := by rw [hQR₁, hR_eq]
  exact Prod.ext hQ_eq hR_eq

/-- Canonical orthogonal factor $\bm{Q}$ in the positive-diagonal QR factorization
$\bm{F} = \bm{Q}\,\bm{R}_{\mathrm{qr}}$ of `F : Matrix (Fin n) (Fin n) ℝ`. -/
noncomputable def qrRot (F : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (Classical.epsilon fun QR : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦
    QR.1 ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧ IsUpperTriangularPosDiag QR.2 ∧ QR.1 * QR.2 = F).1

theorem qrRot_def (F : Matrix (Fin n) (Fin n) ℝ) :
    qrRot F = (Classical.epsilon fun QR : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦
      QR.1 ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧ IsUpperTriangularPosDiag QR.2 ∧
        QR.1 * QR.2 = F).1 := by rfl

/-- Canonical upper-triangular positive-diagonal stretch factor $\bm{R}_{\mathrm{qr}}$ in the QR
factorization $\bm{F} = \bm{Q}\,\bm{R}_{\mathrm{qr}}$ of `F : Matrix (Fin n) (Fin n) ℝ`. -/
noncomputable def qrStretch (F : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (Classical.epsilon fun QR : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦
    QR.1 ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧ IsUpperTriangularPosDiag QR.2 ∧ QR.1 * QR.2 = F).2

theorem qrStretch_def (F : Matrix (Fin n) (Fin n) ℝ) :
    qrStretch F =
      (Classical.epsilon fun QR : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦
        QR.1 ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧ IsUpperTriangularPosDiag QR.2 ∧
          QR.1 * QR.2 = F).2 := by rfl

private theorem qr_spec {F : Matrix (Fin n) (Fin n) ℝ} (hF : IsUnit F) :
    qrRot F ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧ IsUpperTriangularPosDiag (qrStretch F) ∧
      qrRot F * qrStretch F = F :=
  Classical.epsilon_spec (existsUnique_qr_posDiag hF).exists

/-- For invertible `F`, `qrRot F` lies in `Matrix.orthogonalGroup (Fin n) ℝ`. -/
theorem qrRot_mem_orthogonalGroup {F : Matrix (Fin n) (Fin n) ℝ} (hF : IsUnit F) :
    qrRot F ∈ Matrix.orthogonalGroup (Fin n) ℝ := (qr_spec hF).1

/-- For invertible `F`, `qrStretch F` is upper triangular with strictly positive diagonal. -/
theorem isUpperTriangularPosDiag_qrStretch {F : Matrix (Fin n) (Fin n) ℝ} (hF : IsUnit F) :
    IsUpperTriangularPosDiag (qrStretch F) := (qr_spec hF).2.1

/-- For invertible `F`, `qrRot F * qrStretch F = F`. -/
theorem qrRot_mul_qrStretch {F : Matrix (Fin n) (Fin n) ℝ} (hF : IsUnit F) :
    qrRot F * qrStretch F = F := (qr_spec hF).2.2

/-- For invertible `F`, `qrStretch F` is invertible. -/
theorem isUnit_qrStretch {F : Matrix (Fin n) (Fin n) ℝ} (hF : IsUnit F) : IsUnit (qrStretch F) :=
  (isUpperTriangularPosDiag_qrStretch hF).isUnit

/-- Uniqueness characterization of `(qrRot F, qrStretch F)` from `Q ∈ O(n)`,
`IsUpperTriangularPosDiag R`, and `Q * R = F`. -/
theorem eq_qrRot_and_eq_qrStretch_of_mul_eq {F Q R : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) (hR : IsUpperTriangularPosDiag R)
    (hQR : Q * R = F) : Q = qrRot F ∧ R = qrStretch F := by
  have hF : IsUnit F := hQR ▸ (isUnit_of_mem_orthogonalGroup hQ).mul hR.isUnit
  have heq := (existsUnique_qr_posDiag hF).unique
    (y₁ := (Q, R)) (y₂ := (qrRot F, qrStretch F)) ⟨hQ, hR, hQR⟩ (qr_spec hF)
  exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩

/-- Bidirectional uniqueness characterization of `(qrRot F, qrStretch F)` for invertible `F`. -/
theorem mul_eq_iff_eq_qrRot_and_eq_qrStretch {F Q R : Matrix (Fin n) (Fin n) ℝ} (hF : IsUnit F)
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) (hR : IsUpperTriangularPosDiag R) :
    Q * R = F ↔ Q = qrRot F ∧ R = qrStretch F :=
  ⟨eq_qrRot_and_eq_qrStretch_of_mul_eq hQ hR, fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ qrRot_mul_qrStretch hF⟩

/-- For invertible `F`, `(qrStretch F).det = |F.det|`. -/
theorem det_qrStretch {F : Matrix (Fin n) (Fin n) ℝ} (hF : IsUnit F) :
    (qrStretch F).det = |F.det| := by
  have hmul : (qrRot F).det * (qrStretch F).det = F.det := by
    rw [← Matrix.det_mul, qrRot_mul_qrStretch hF]
  have hsq : |(qrRot F).det| ^ 2 = 1 := by
    rw [sq_abs, sq, det_sq_eq_one_of_mem_orthogonalGroup (qrRot_mem_orthogonalGroup hF)]
  have hQabs : |(qrRot F).det| = 1 := by nlinarith [abs_nonneg (qrRot F).det]
  rw [← hmul, abs_mul, hQabs, one_mul, abs_of_pos (isUpperTriangularPosDiag_qrStretch hF).det_pos]

/-- When `0 < F.det`, the QR stretch factor preserves the Jacobian:
`(qrStretch F).det = F.det`. -/
theorem det_qrStretch_of_det_pos {F : Matrix (Fin n) (Fin n) ℝ} (hF : 0 < F.det) :
    (qrStretch F).det = F.det := by
  rw [det_qrStretch (isUnit_of_det_pos hF), abs_of_pos hF]

/-- When `0 < F.det`, the QR rotation factor has unit determinant: `(qrRot F).det = 1`. -/
theorem det_qrRot_of_det_pos {F : Matrix (Fin n) (Fin n) ℝ} (hF : 0 < F.det) :
    (qrRot F).det = 1 := by
  have hmul : (qrRot F).det * (qrStretch F).det = F.det := by
    rw [← Matrix.det_mul, qrRot_mul_qrStretch (isUnit_of_det_pos hF)]
  rw [det_qrStretch_of_det_pos hF] at hmul
  exact mul_right_cancel₀ hF.ne' (hmul.trans (one_mul F.det).symm)

/-- When `0 < F.det`, `qrRot F` lies in `Matrix.specialOrthogonalGroup (Fin n) ℝ`. -/
theorem qrRot_mem_specialOrthogonalGroup {F : Matrix (Fin n) (Fin n) ℝ} (hF : 0 < F.det) :
    qrRot F ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ :=
  Matrix.mem_specialOrthogonalGroup_iff.mpr
    ⟨qrRot_mem_orthogonalGroup (isUnit_of_det_pos hF), det_qrRot_of_det_pos hF⟩

@[simp, grind =] theorem qrRot_one : qrRot (1 : Matrix (Fin n) (Fin n) ℝ) = 1 :=
  (eq_qrRot_and_eq_qrStretch_of_mul_eq (Submonoid.one_mem _) isUpperTriangularPosDiag_one
    (Matrix.one_mul 1)).1.symm

@[simp, grind =] theorem qrStretch_one : qrStretch (1 : Matrix (Fin n) (Fin n) ℝ) = 1 :=
  (eq_qrRot_and_eq_qrStretch_of_mul_eq (Submonoid.one_mem _) isUpperTriangularPosDiag_one
    (Matrix.one_mul 1)).2.symm

/-- Left-orthogonal equivariance of `qrRot`: for `Q₀ ∈ O(n)` and invertible `F`,
`qrRot (Q₀ * F) = Q₀ * qrRot F`. -/
theorem qrRot_mul_of_mem_orthogonalGroup {Q₀ F : Matrix (Fin n) (Fin n) ℝ}
    (hQ₀ : Q₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ) (hF : IsUnit F) :
    qrRot (Q₀ * F) = Q₀ * qrRot F := by
  refine (eq_qrRot_and_eq_qrStretch_of_mul_eq
    (Submonoid.mul_mem _ hQ₀ (qrRot_mem_orthogonalGroup hF))
    (isUpperTriangularPosDiag_qrStretch hF) ?_).1.symm
  rw [Matrix.mul_assoc, qrRot_mul_qrStretch hF]

/-- Left-orthogonal invariance of `qrStretch`: for `Q₀ ∈ O(n)` and invertible `F`,
`qrStretch (Q₀ * F) = qrStretch F`. -/
theorem qrStretch_mul_of_mem_orthogonalGroup {Q₀ F : Matrix (Fin n) (Fin n) ℝ}
    (hQ₀ : Q₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ) (hF : IsUnit F) :
    qrStretch (Q₀ * F) = qrStretch F := by
  refine (eq_qrRot_and_eq_qrStretch_of_mul_eq
    (Submonoid.mul_mem _ hQ₀ (qrRot_mem_orthogonalGroup hF))
    (isUpperTriangularPosDiag_qrStretch hF) ?_).2.symm
  rw [Matrix.mul_assoc, qrRot_mul_qrStretch hF]

/-- Omitting the rigid QR rotation `qrRot F` preserves `Matrix.rightCauchyGreen`. -/
theorem rightCauchyGreen_qrStretch {F : Matrix (Fin n) (Fin n) ℝ} (hF : IsUnit F) :
    Matrix.rightCauchyGreen (qrStretch F) = Matrix.rightCauchyGreen F := by
  conv_rhs => rw [← qrRot_mul_qrStretch hF]
  exact (Matrix.rightCauchyGreen_mul_of_mem_orthogonalGroup
    (qrRot_mem_orthogonalGroup hF) (qrStretch F)).symm

/-- Omitting the rigid QR rotation `qrRot F` preserves `Matrix.greenStVenant`. -/
theorem greenStVenant_qrStretch {F : Matrix (Fin n) (Fin n) ℝ} (hF : IsUnit F) :
    Matrix.greenStVenant (qrStretch F) = Matrix.greenStVenant F := by
  conv_rhs => rw [← qrRot_mul_qrStretch hF]
  exact (Matrix.greenStVenant_mul_of_mem_orthogonalGroup
    (qrRot_mem_orthogonalGroup hF) (qrStretch F)).symm

/-- Deformed periodic nanoscale cell matrix
$\bm{H}(\bm{R}_{\mathrm{qr}}) := \bm{R}_{\mathrm{qr}}\bm{H}_0$ obtained by left-multiplying a
reference cell matrix `H₀` by an upper-triangular stretch factor `Rqr`. -/
def deformedCellMatrix (Rqr H₀ : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ := Rqr * H₀

theorem deformedCellMatrix_def (Rqr H₀ : Matrix (Fin n) (Fin n) ℝ) :
    deformedCellMatrix Rqr H₀ = Rqr * H₀ := by rfl

@[simp, grind =] theorem deformedCellMatrix_apply (Rqr H₀ : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) : deformedCellMatrix Rqr H₀ i j = ∑ k : Fin n, Rqr i k * H₀ k j := by
  simp only [deformedCellMatrix_def, Matrix.mul_apply]

@[simp, grind =] theorem deformedCellMatrix_one_left (H₀ : Matrix (Fin n) (Fin n) ℝ) :
    deformedCellMatrix 1 H₀ = H₀ := Matrix.one_mul H₀

@[simp, grind =] theorem deformedCellMatrix_one_right (Rqr : Matrix (Fin n) (Fin n) ℝ) :
    deformedCellMatrix Rqr 1 = Rqr := Matrix.mul_one Rqr

/-- Determinant of the updated cell matrix:
`(deformedCellMatrix Rqr H₀).det = Rqr.det * H₀.det`. -/
theorem det_deformedCellMatrix (Rqr H₀ : Matrix (Fin n) (Fin n) ℝ) :
    (deformedCellMatrix Rqr H₀).det = Rqr.det * H₀.det := Matrix.det_mul Rqr H₀

/-- Volume transformation under QR cell deformation when `0 < F.det`. -/
theorem det_deformedCellMatrix_qrStretch {F : Matrix (Fin n) (Fin n) ℝ} (hF : 0 < F.det)
    (H₀ : Matrix (Fin n) (Fin n) ℝ) :
    (deformedCellMatrix (qrStretch F) H₀).det = F.det * H₀.det := by
  rw [det_deformedCellMatrix, det_qrStretch_of_det_pos hF]

/-- Volume positivity of the QR-updated cell matrix when `0 < F.det` and `0 < H₀.det`. -/
theorem det_deformedCellMatrix_qrStretch_pos {F H₀ : Matrix (Fin n) (Fin n) ℝ}
    (hF : 0 < F.det) (hH₀ : 0 < H₀.det) : 0 < (deformedCellMatrix (qrStretch F) H₀).det := by
  rw [det_deformedCellMatrix_qrStretch hF H₀]; exact mul_pos hF hH₀

/-- Reduced-coordinate evaluation of the updated cell matrix. -/
theorem deformedCellMatrix_mulVec (Rqr H₀ : Matrix (Fin n) (Fin n) ℝ) (s : Fin n → ℝ) :
    (deformedCellMatrix Rqr H₀).mulVec s = Rqr.mulVec (H₀.mulVec s) := by
  rw [deformedCellMatrix_def, Matrix.mulVec_mulVec]

/-- Equivalence of the affine predictor $\bm{x}^{(0)} = \bm{R}_{\mathrm{qr}}\bm{X}$ with keeping
reduced coordinates $\bm{s} = \bm{H}_0^{-1}\bm{X}$ fixed inside $\bm{H}(\bm{R}_{\mathrm{qr}})$. -/
theorem deformedCellMatrix_mulVec_inv_mulVec (Rqr : Matrix (Fin n) (Fin n) ℝ)
    {H₀ : Matrix (Fin n) (Fin n) ℝ} (hH₀ : IsUnit H₀) (X : Fin n → ℝ) :
    (deformedCellMatrix Rqr H₀).mulVec (H₀⁻¹.mulVec X) = Rqr.mulVec X := by
  have hdet : IsUnit H₀.det := (Matrix.isUnit_iff_isUnit_det H₀).mp hH₀
  rw [deformedCellMatrix_mulVec, Matrix.mulVec_mulVec X H₀ H₀⁻¹, Matrix.mul_nonsing_inv H₀ hdet,
    Matrix.one_mulVec]

end QRFactorization

/-! ### 3. Right Polar Decomposition and Triangular-to-Polar Bridge -/

section RightPolar

variable {n : ℕ}

/-- Canonical symmetric positive-semidefinite right stretch factor
$\bm{U} := \sqrt{\bm{F}^{\mathrm{T}}\bm{F}}$ of `F : Matrix (Fin n) (Fin n) ℝ`. -/
noncomputable def rightPolarStretch (F : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  CFC.sqrt (Matrix.rightCauchyGreen F)

theorem rightPolarStretch_def (F : Matrix (Fin n) (Fin n) ℝ) :
    rightPolarStretch F = CFC.sqrt (Matrix.rightCauchyGreen F) := by rfl

/-- Canonical right polar rotation factor $\bm{R}_{\mathrm{p}} := \bm{F}\,\bm{U}^{-1}$ in
$\bm{F} = \bm{R}_{\mathrm{p}}\bm{U}$ for invertible `F : Matrix (Fin n) (Fin n) ℝ`. -/
noncomputable def rightPolarRot (F : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  F * (rightPolarStretch F)⁻¹

theorem rightPolarRot_def (F : Matrix (Fin n) (Fin n) ℝ) :
    rightPolarRot F = F * (rightPolarStretch F)⁻¹ := by rfl

/-- `rightPolarStretch F` is positive semidefinite for every `F`. -/
theorem posSemidef_rightPolarStretch (F : Matrix (Fin n) (Fin n) ℝ) :
    (rightPolarStretch F).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Matrix.rightCauchyGreen F))

/-- `rightPolarStretch F` is symmetric (`U = Uᵀ`) for every `F`. -/
theorem isSymm_rightPolarStretch (F : Matrix (Fin n) (Fin n) ℝ) :
    (rightPolarStretch F).IsSymm := by
  rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (posSemidef_rightPolarStretch F).isHermitian

/-- Quadratic reconstruction identity $\bm{U}^2 = \bm{F}^{\mathrm{T}}\bm{F} = \bm{C}$. -/
theorem rightPolarStretch_mul_self (F : Matrix (Fin n) (Fin n) ℝ) :
    rightPolarStretch F * rightPolarStretch F = Matrix.rightCauchyGreen F :=
  rightPolarStretch_def F ▸ CFC.sqrt_mul_sqrt_self (Matrix.rightCauchyGreen F)
    (Matrix.nonneg_iff_posSemidef.mpr (Matrix.posSemidef_rightCauchyGreen F))

private lemma rightCauchyGreen_eq_star_mul (F : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.rightCauchyGreen F = star F * F := by
  rw [Matrix.rightCauchyGreen_def, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial]

/-- For invertible `F`, `rightPolarStretch F` is positive definite (`U ≻ 0`). -/
theorem posDef_rightPolarStretch {F : Matrix (Fin n) (Fin n) ℝ} (hF : IsUnit F) :
    (rightPolarStretch F).PosDef := by
  let a : (Matrix (Fin n) (Fin n) ℝ)ˣ := hF.unit
  have ha : (a : Matrix (Fin n) (Fin n) ℝ) = F := IsUnit.unit_spec hF
  rw [rightPolarStretch_def, rightCauchyGreen_eq_star_mul, ← ha]
  exact Matrix.isStrictlyPositive_iff_posDef.mp (Units.isStrictlyPositive_sqrt_star_mul a)

/-- For invertible `F`, `rightPolarRot F` agrees with `Units.polarUnitary hF.unit`. -/
theorem rightPolarRot_eq_polarUnitary {F : Matrix (Fin n) (Fin n) ℝ} (hF : IsUnit F) :
    rightPolarRot F = (hF.unit.polarUnitary : Matrix (Fin n) (Fin n) ℝ) := by
  let a : (Matrix (Fin n) (Fin n) ℝ)ˣ := hF.unit
  have ha : (a : Matrix (Fin n) (Fin n) ℝ) = F := IsUnit.unit_spec hF
  have hmul : (a.polarUnitary : Matrix (Fin n) (Fin n) ℝ) * rightPolarStretch F = F := by
    rw [rightPolarStretch_def, rightCauchyGreen_eq_star_mul, ← ha]
    exact Units.polarUnitary_mul_sqrt_star_mul a
  have hUdet : IsUnit (rightPolarStretch F).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (posDef_rightPolarStretch hF).isUnit
  calc rightPolarRot F = F * (rightPolarStretch F)⁻¹ := rightPolarRot_def F
    _ = (a.polarUnitary : Matrix (Fin n) (Fin n) ℝ) * rightPolarStretch F *
          (rightPolarStretch F)⁻¹ := by rw [hmul]
    _ = (a.polarUnitary : Matrix (Fin n) (Fin n) ℝ) := by
          rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv (rightPolarStretch F) hUdet,
            Matrix.mul_one]

/-- For invertible `F`, `rightPolarRot F` lies in `Matrix.orthogonalGroup (Fin n) ℝ`. -/
theorem rightPolarRot_mem_orthogonalGroup {F : Matrix (Fin n) (Fin n) ℝ} (hF : IsUnit F) :
    rightPolarRot F ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  rw [rightPolarRot_eq_polarUnitary hF]; exact hF.unit.polarUnitary.2

/-- Right polar reconstruction `rightPolarRot F * rightPolarStretch F = F` for invertible `F`. -/
theorem rightPolarRot_mul_rightPolarStretch {F : Matrix (Fin n) (Fin n) ℝ} (hF : IsUnit F) :
    rightPolarRot F * rightPolarStretch F = F := by
  have hUdet : IsUnit (rightPolarStretch F).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (posDef_rightPolarStretch hF).isUnit
  rw [rightPolarRot_def, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hUdet, Matrix.mul_one]

/-- Existence and uniqueness of the right polar decomposition: every invertible real matrix `F`
factors uniquely as `F = R * U` with `R ∈ Matrix.orthogonalGroup (Fin n) ℝ` and `U.PosDef`. -/
theorem existsUnique_rightPolar {F : Matrix (Fin n) (Fin n) ℝ} (hF : IsUnit F) :
    ∃! RU : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ,
      RU.1 ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧ RU.2.PosDef ∧ RU.1 * RU.2 = F := by
  refine ⟨(rightPolarRot F, rightPolarStretch F),
    ⟨rightPolarRot_mem_orthogonalGroup hF, posDef_rightPolarStretch hF,
      rightPolarRot_mul_rightPolarStretch hF⟩, ?_⟩
  rintro ⟨R, U⟩ ⟨hR, hU, hRU⟩
  let a : (Matrix (Fin n) (Fin n) ℝ)ˣ := hF.unit
  have ha : (a : Matrix (Fin n) (Fin n) ℝ) = F := IsUnit.unit_spec hF
  have hUnonneg : 0 ≤ U := Matrix.nonneg_iff_posSemidef.mpr hU.posSemidef
  let v : unitary (Matrix (Fin n) (Fin n) ℝ) := ⟨R, hR⟩
  have hvU : (v : Matrix (Fin n) (Fin n) ℝ) * U = a := hRU.trans ha.symm
  have hReq : R = rightPolarRot F := by
    rw [rightPolarRot_eq_polarUnitary hF]
    exact (congrArg Subtype.val (Units.polarUnitary_eq_of_mul_eq' a hUnonneg hvU)).symm
  have hUeq : U = rightPolarStretch F := by
    rw [rightPolarStretch_def, rightCauchyGreen_eq_star_mul, ← ha]
    exact (Units.sqrt_star_mul_eq_of_mul_eq a hUnonneg hvU).symm
  exact Prod.ext hReq hUeq

/-- Uniqueness characterization of `(rightPolarRot F, rightPolarStretch F)` from `R ∈ O(n)`,
`U.PosDef`, and `R * U = F`. -/
theorem eq_rightPolarRot_and_eq_rightPolarStretch_of_mul_eq {F R U : Matrix (Fin n) (Fin n) ℝ}
    (hR : R ∈ Matrix.orthogonalGroup (Fin n) ℝ) (hU : U.PosDef) (hRU : R * U = F) :
    R = rightPolarRot F ∧ U = rightPolarStretch F := by
  have hF : IsUnit F := hRU ▸ (isUnit_of_mem_orthogonalGroup hR).mul hU.isUnit
  have heq := (existsUnique_rightPolar hF).unique
    (y₁ := (R, U)) (y₂ := (rightPolarRot F, rightPolarStretch F)) ⟨hR, hU, hRU⟩
    ⟨rightPolarRot_mem_orthogonalGroup hF, posDef_rightPolarStretch hF,
      rightPolarRot_mul_rightPolarStretch hF⟩
  exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩

/-- Bidirectional uniqueness characterization of `(rightPolarRot F, rightPolarStretch F)` for
invertible `F`. -/
theorem mul_eq_iff_eq_rightPolarRot_and_eq_rightPolarStretch {F R U : Matrix (Fin n) (Fin n) ℝ}
    (hF : IsUnit F) (hR : R ∈ Matrix.orthogonalGroup (Fin n) ℝ) (hU : U.PosDef) :
    R * U = F ↔ R = rightPolarRot F ∧ U = rightPolarStretch F :=
  ⟨eq_rightPolarRot_and_eq_rightPolarStretch_of_mul_eq hR hU,
    fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ rightPolarRot_mul_rightPolarStretch hF⟩

/-- When `0 < F.det`, `rightPolarRot F` has determinant `1`. -/
theorem det_rightPolarRot_of_det_pos {F : Matrix (Fin n) (Fin n) ℝ} (hF : 0 < F.det) :
    (rightPolarRot F).det = 1 := by
  have hFu : IsUnit F := isUnit_of_det_pos hF
  rw [rightPolarRot_eq_polarUnitary hFu, Matrix.GeneralLinearGroup.det_polarUnitary hFu.unit,
    IsUnit.unit_spec hFu]
  simp [abs_of_pos hF, hF.ne']

/-- When `0 < F.det`, `rightPolarStretch F` has determinant `F.det`. -/
theorem det_rightPolarStretch_of_det_pos {F : Matrix (Fin n) (Fin n) ℝ} (hF : 0 < F.det) :
    (rightPolarStretch F).det = F.det := by
  have hmul : (rightPolarRot F).det * (rightPolarStretch F).det = F.det := by
    rw [← Matrix.det_mul, rightPolarRot_mul_rightPolarStretch (isUnit_of_det_pos hF)]
  rwa [det_rightPolarRot_of_det_pos hF, one_mul] at hmul

/-- When `0 < F.det`, `rightPolarRot F` lies in `Matrix.specialOrthogonalGroup (Fin n) ℝ`. -/
theorem rightPolarRot_mem_specialOrthogonalGroup {F : Matrix (Fin n) (Fin n) ℝ} (hF : 0 < F.det) :
    rightPolarRot F ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ :=
  Matrix.mem_specialOrthogonalGroup_iff.mpr
    ⟨rightPolarRot_mem_orthogonalGroup (isUnit_of_det_pos hF), det_rightPolarRot_of_det_pos hF⟩

@[simp, grind =] theorem rightPolarStretch_one :
    rightPolarStretch (1 : Matrix (Fin n) (Fin n) ℝ) = 1 :=
  (eq_rightPolarRot_and_eq_rightPolarStretch_of_mul_eq (Submonoid.one_mem _) Matrix.PosDef.one
    (Matrix.one_mul 1)).2.symm

@[simp, grind =] theorem rightPolarRot_one : rightPolarRot (1 : Matrix (Fin n) (Fin n) ℝ) = 1 :=
  (eq_rightPolarRot_and_eq_rightPolarStretch_of_mul_eq (Submonoid.one_mem _) Matrix.PosDef.one
    (Matrix.one_mul 1)).1.symm

/-- **Relation of QR factorization with right polar decomposition** (general factor form):
if `F = Q * Rqr` with `Q ∈ O(n)` and `Rqr = W * U` with `W ∈ O(n)` and `U.PosDef`, then `F` is
invertible and its right polar decomposition is `F = (Q * W) * U` with
`rightPolarRot F = Q * W ∈ O(n)` and `rightPolarStretch F = U`. -/
theorem rightPolar_of_qr_and_triangular_polar {F Q Rqr W U : Matrix (Fin n) (Fin n) ℝ}
    (hF : F = Q * Rqr) (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hRqr : Rqr = W * U) (hW : W ∈ Matrix.orthogonalGroup (Fin n) ℝ) (hU : U.PosDef) :
    IsUnit F ∧ Q * W ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧ F = (Q * W) * U ∧
      rightPolarRot F = Q * W ∧ rightPolarStretch F = U := by
  have hQW : Q * W ∈ Matrix.orthogonalGroup (Fin n) ℝ := Submonoid.mul_mem _ hQ hW
  have hF_eq : F = (Q * W) * U := by rw [hF, hRqr, Matrix.mul_assoc]
  have hFu : IsUnit F := hF_eq ▸ (isUnit_of_mem_orthogonalGroup hQW).mul hU.isUnit
  obtain ⟨hRot, hStretch⟩ :=
    eq_rightPolarRot_and_eq_rightPolarStretch_of_mul_eq hQW hU hF_eq.symm
  exact ⟨hFu, hQW, hF_eq, hRot.symm, hStretch.symm⟩

/-- Canonical QR-to-polar rotation decomposition: for invertible `F`,
`rightPolarRot F = qrRot F * rightPolarRot (qrStretch F)`
($\bm{R}_{\mathrm{p}} = \bm{Q}\bm{W}$). -/
theorem rightPolarRot_eq_qrRot_mul {F : Matrix (Fin n) (Fin n) ℝ} (hF : IsUnit F) :
    rightPolarRot F = qrRot F * rightPolarRot (qrStretch F) := by
  have hR : IsUnit (qrStretch F) := isUnit_qrStretch hF
  exact (rightPolar_of_qr_and_triangular_polar (qrRot_mul_qrStretch hF).symm
    (qrRot_mem_orthogonalGroup hF) (rightPolarRot_mul_rightPolarStretch hR).symm
    (rightPolarRot_mem_orthogonalGroup hR) (posDef_rightPolarStretch hR)).2.2.2.1

/-- Canonical QR-to-polar stretch invariance: for invertible `F`,
`rightPolarStretch (qrStretch F) = rightPolarStretch F`. -/
theorem rightPolarStretch_qrStretch {F : Matrix (Fin n) (Fin n) ℝ} (hF : IsUnit F) :
    rightPolarStretch (qrStretch F) = rightPolarStretch F := by
  have hR : IsUnit (qrStretch F) := isUnit_qrStretch hF
  exact (rightPolar_of_qr_and_triangular_polar (qrRot_mul_qrStretch hF).symm
    (qrRot_mem_orthogonalGroup hF) (rightPolarRot_mul_rightPolarStretch hR).symm
    (rightPolarRot_mem_orthogonalGroup hR) (posDef_rightPolarStretch hR)).2.2.2.2.symm

/-- The intermediate orthogonal factor $\bm{W} = \mathrm{rightPolarRot}(\bm{R}_{\mathrm{qr}})$
maps the symmetric stretch $\bm{U}$ into the upper-triangular QR factor $\bm{R}_{\mathrm{qr}}$. -/
theorem qrStretch_eq_rightPolarRot_qrStretch_mul_rightPolarStretch
    {F : Matrix (Fin n) (Fin n) ℝ} (hF : IsUnit F) :
    qrStretch F = rightPolarRot (qrStretch F) * rightPolarStretch F := by
  rw [← rightPolarStretch_qrStretch hF, rightPolarRot_mul_rightPolarStretch (isUnit_qrStretch hF)]

/-- When `0 < F.det`, `rightPolarRot (qrStretch F)` also lies in `SO(n)`. -/
theorem rightPolarRot_qrStretch_mem_specialOrthogonalGroup
    {F : Matrix (Fin n) (Fin n) ℝ} (hF : 0 < F.det) :
    rightPolarRot (qrStretch F) ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ :=
  rightPolarRot_mem_specialOrthogonalGroup (by rwa [det_qrStretch_of_det_pos hF])

end RightPolar

/-! ### 4. Two-Path Unit-Cube Deformation Equivalence and Planar Sheared Diagram -/

section UnitCubeAndPlanarDiagram

private lemma image_mulVec_comp {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (S : Set (Fin n → ℝ)) :
    (fun x ↦ A.mulVec x) '' ((fun x ↦ B.mulVec x) '' S) = (fun x ↦ (A * B).mulVec x) '' S := by
  rw [Set.image_image]
  congr 1; funext x
  exact Matrix.mulVec_mulVec x A B

/-- **Two-path unit-hypercube deformation identity**: for any invertible deformation gradient
`F : Matrix (Fin n) (Fin n) ℝ`, the deformed unit hypercube `F [0, 1]^n` coincides both with
applying the symmetric stretch `rightPolarStretch F` followed by the polar rotation
`rightPolarRot F`, and with applying `rightPolarStretch F`, then the intermediate orthogonal
rotation `rightPolarRot (qrStretch F)` producing the upper-triangular parallelotope
`(qrStretch F) [0, 1]^n`, and finally the QR rotation `qrRot F`. -/
theorem unitCubeImage_polar_eq_qr_via_triangular {n : ℕ} {F : Matrix (Fin n) (Fin n) ℝ}
    (hF : IsUnit F) :
    (fun x ↦ F.mulVec x) '' Set.Icc (0 : Fin n → ℝ) 1 =
      (fun x ↦ (rightPolarRot F).mulVec x) ''
        ((fun x ↦ (rightPolarStretch F).mulVec x) '' Set.Icc (0 : Fin n → ℝ) 1) ∧
    (fun x ↦ (rightPolarRot (qrStretch F)).mulVec x) ''
      ((fun x ↦ (rightPolarStretch F).mulVec x) '' Set.Icc (0 : Fin n → ℝ) 1) =
      (fun x ↦ (qrStretch F).mulVec x) '' Set.Icc (0 : Fin n → ℝ) 1 ∧
    (fun x ↦ F.mulVec x) '' Set.Icc (0 : Fin n → ℝ) 1 =
      (fun x ↦ (qrRot F).mulVec x) ''
        ((fun x ↦ (rightPolarRot (qrStretch F)).mulVec x) ''
          ((fun x ↦ (rightPolarStretch F).mulVec x) '' Set.Icc (0 : Fin n → ℝ) 1)) := by
  have hinter :
      (fun x ↦ (rightPolarRot (qrStretch F)).mulVec x) ''
        ((fun x ↦ (rightPolarStretch F).mulVec x) '' Set.Icc (0 : Fin n → ℝ) 1) =
      (fun x ↦ (qrStretch F).mulVec x) '' Set.Icc (0 : Fin n → ℝ) 1 := by
    rw [image_mulVec_comp, ← qrStretch_eq_rightPolarRot_qrStretch_mul_rightPolarStretch hF]
  refine ⟨?_, hinter, ?_⟩
  · rw [image_mulVec_comp, rightPolarRot_mul_rightPolarStretch hF]
  · rw [hinter, image_mulVec_comp, qrRot_mul_qrStretch hF]

/-- For any invertible planar deformation `F : Matrix (Fin 2) (Fin 2) ℝ`, the first edge
`(qrStretch F).mulVec ![1, 0]` of the intermediate parallelogram `(qrStretch F) [0, 1]^2` lies
strictly along the positive first coordinate axis, and both diagonal stretches are positive. -/
theorem qrStretch_mulVec_basisZero_fin_two {F : Matrix (Fin 2) (Fin 2) ℝ} (hF : IsUnit F) :
    (qrStretch F).mulVec ![1, 0] = ![(qrStretch F) 0 0, 0] ∧
      0 < (qrStretch F) 0 0 ∧ 0 < (qrStretch F) 1 1 := by
  have hR := isUpperTriangularPosDiag_qrStretch hF
  have h10 : (qrStretch F) 1 0 = 0 := hR.blockTriangular (by decide : id (0 : Fin 2) < id 1)
  refine ⟨?_, hR.diag_pos 0, hR.diag_pos 1⟩
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h10]

/-- Concrete planar sheared-and-rotated deformation gradient
$\bm{F} = \begin{pmatrix} 6/5 & 7/10 \\ 3/10 & 11/10 \end{pmatrix}$ mapping the unit-square basis
vectors to $(6/5, 3/10)$ and $(7/10, 11/10)$. -/
noncomputable def planarShearedDeformation : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(6 / 5 : ℝ), 7 / 10], ![3 / 10, 11 / 10]]

theorem planarShearedDeformation_def :
    planarShearedDeformation = Matrix.of ![![(6 / 5 : ℝ), 7 / 10], ![3 / 10, 11 / 10]] := by rfl

@[simp, grind =] theorem planarShearedDeformation_apply (i j : Fin 2) :
    planarShearedDeformation i j = ![![(6 / 5 : ℝ), 7 / 10], ![3 / 10, 11 / 10]] i j := by rfl

/-- Exact algebraic properties of `planarShearedDeformation`: strictly positive Jacobian
`111 / 100`, asymmetry, horizontal first edge of length $\sqrt{153 / 100}$ in the upper-triangular
QR factor, nontrivial QR rotation `qrRot F ≠ 1`, nontrivial intermediate triangularization
rotation `rightPolarRot (qrStretch F) ≠ 1`, distinctness `qrRot F ≠ rightPolarRot F`, and the
combined rotation identity `rightPolarRot F = qrRot F * rightPolarRot (qrStretch F)`. -/
theorem planarShearedDeformation_properties :
    planarShearedDeformation.det = 111 / 100 ∧
      0 < planarShearedDeformation.det ∧
      ¬ planarShearedDeformation.IsSymm ∧
      (qrStretch planarShearedDeformation) 0 0 = Real.sqrt (153 / 100) ∧
      (qrStretch planarShearedDeformation) 1 0 = 0 ∧
      qrRot planarShearedDeformation ≠ 1 ∧
      rightPolarRot (qrStretch planarShearedDeformation) ≠ 1 ∧
      qrRot planarShearedDeformation ≠ rightPolarRot planarShearedDeformation ∧
      rightPolarRot planarShearedDeformation =
        qrRot planarShearedDeformation * rightPolarRot (qrStretch planarShearedDeformation) := by
  let F := planarShearedDeformation
  have hdet : F.det = 111 / 100 := by
    norm_num [F, Matrix.det_fin_two, planarShearedDeformation_apply]
  have hdet_pos : 0 < F.det := by linarith
  have hFu : IsUnit F := isUnit_of_det_pos hdet_pos
  have hnot_symm : ¬ F.IsSymm := fun hsymm ↦ by
    have h01 := hsymm.apply 0 1
    norm_num [F, planarShearedDeformation_apply] at h01
  have hR := isUpperTriangularPosDiag_qrStretch hFu
  have hR10 : (qrStretch F) 1 0 = 0 := hR.blockTriangular (by decide : id (0 : Fin 2) < id 1)
  have hC : Matrix.rightCauchyGreen (qrStretch F) = Matrix.rightCauchyGreen F :=
    rightCauchyGreen_qrStretch hFu
  have hC00 : (qrStretch F) 0 0 ^ 2 = 153 / 100 := by
    have h00 := congrFun (congrFun hC 0) 0
    simp only [Matrix.rightCauchyGreen_apply, Fin.sum_univ_two, hR10, F,
      planarShearedDeformation_apply] at h00
    norm_num at h00
    nlinarith
  have hR00 : (qrStretch F) 0 0 = Real.sqrt (153 / 100) := by
    rw [← hC00, Real.sqrt_sq (le_of_lt (hR.diag_pos 0))]
  have hR01_ne : (qrStretch F) 0 1 ≠ 0 := by
    intro h01
    have hC01 := congrFun (congrFun hC 0) 1
    simp only [Matrix.rightCauchyGreen_apply, Fin.sum_univ_two, hR10, h01, F,
      planarShearedDeformation_apply] at hC01
    norm_num at hC01
  have hQ_ne_one : qrRot F ≠ 1 := fun hQ1 ↦ by
    have hF_eq := qrRot_mul_qrStretch hFu
    rw [hQ1, Matrix.one_mul] at hF_eq
    have hF10 := congrFun (congrFun hF_eq 1) 0
    rw [hR10] at hF10
    norm_num [F, planarShearedDeformation_apply] at hF10
  have hW_ne_one : rightPolarRot (qrStretch F) ≠ 1 := fun hW1 ↦ by
    have hR_eq := rightPolarRot_mul_rightPolarStretch (isUnit_qrStretch hFu)
    rw [hW1, Matrix.one_mul] at hR_eq
    have hsymmR : (qrStretch F).IsSymm := hR_eq ▸ isSymm_rightPolarStretch (qrStretch F)
    have h01_eq : (qrStretch F) 0 1 = (qrStretch F) 1 0 := (hsymmR.apply 1 0)
    exact hR01_ne (h01_eq.trans hR10)
  have hpolar_eq := rightPolarRot_eq_qrRot_mul hFu
  have hQ_ne_Rp : qrRot F ≠ rightPolarRot F := fun hsame ↦ hW_ne_one <| by
    have hQtQ := transpose_mul_self_of_mem_orthogonalGroup (qrRot_mem_orthogonalGroup hFu)
    calc rightPolarRot (qrStretch F)
        = ((qrRot F)ᵀ * qrRot F) * rightPolarRot (qrStretch F) := by rw [hQtQ, Matrix.one_mul]
      _ = (qrRot F)ᵀ * rightPolarRot F := by rw [Matrix.mul_assoc, ← hpolar_eq]
      _ = 1 := by rw [← hsame, hQtQ]
  exact ⟨hdet, hdet_pos, hnot_symm, hR00, hR10, hQ_ne_one, hW_ne_one, hQ_ne_Rp, hpolar_eq⟩

end UnitCubeAndPlanarDiagram

end Papers.arxiv_2605_25286
