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

public import Papers.arxiv_2605_25286.QRPolar

/-!
# Objective Cauchy Stress Push-Forward, Piola Pull-Back, and von Mises Invariance

Objective multiscale stress-transfer operators and benchmark deformation identities for
finite-strain atomistic-continuum coupling proved under standard Lean axioms: first and second
Piola–Kirchhoff stress pull-backs (`pk1FromCauchy`, `pk2FromCauchy`) and inverse Piola relations;
spatial Cauchy stress push-forward (`spatialCauchyPushforward`) from the unrotated nanoscale frame
to the rotated continuum frame; exact cancellation of the QR orthogonal factor under composition
of spatial push-forward with second Piola–Kirchhoff pull-back; $\mathrm{SO}(n)$ material frame
indifference of the coupled constitutive law; $\mathrm{O}(3)$ conjugation invariance of the 3D von
Mises stress (`vonMisesSq`, `vonMisesStress`); and a non-symmetric sheared $3 \times 3$
deformation benchmark (`shearedDeformationFinThree`) distinguishing the QR and right polar
rotations.

## Main declarations

- `pk1FromCauchy`, `pk2FromCauchy`, `spatialCauchyPushforward`, `spatialCauchyPushforward_mul`,
  `isSymm_spatialCauchyPushforward`, `isSymm_pk2FromCauchy`,
  `pk2FromCauchy_eq_inv_mul_pk1FromCauchy`, `cauchy_eq_det_inv_pk1_mul_transpose`,
  `eq_pk1FromCauchy_iff`.
- `pk2FromCauchy_mul_spatialCauchyPushforward`, `pk2FromCauchy_qr_spatialCauchyPushforward`,
  `pk2FromCauchy_qr_spatialCauchyPushforward_eq_qrStretch`,
  `spatialCauchyPushforward_qr_mul_of_mem_orthogonalGroup`,
  `pk2FromCauchy_qr_mul_of_mem_specialOrthogonalGroup`,
  `pk2FromCauchy_qr_mul_eq_qrStretch_of_det_pos`.
- `vonMisesSq`, `vonMisesStress`, `vonMisesSq_nonneg`, `vonMisesStress_nonneg`,
  `vonMisesSq_eq_trace_of_isSymm`, `vonMisesSq_spatialCauchyPushforward`,
  `vonMisesStress_spatialCauchyPushforward`, `vonMisesStress_qr_spatialCauchyPushforward`.
- `shearedDeformationFinThree`, `shearedDeformationFinThree_qr_ne_rightPolar`.

## Source correspondence

- `antrag_text.tex` (`arXiv:2605.25286v1`), Section 2: `pk1FromCauchy`,
  `pk2FromCauchy`, `isSymm_pk2FromCauchy`, `pk2FromCauchy_eq_inv_mul_pk1FromCauchy`,
  `cauchy_eq_det_inv_pk1_mul_transpose`, `eq_pk1FromCauchy_iff`.
- `antrag_text.tex` (`arXiv:2605.25286v1`), Section 5 and Subsection 6.2:
  `spatialCauchyPushforward`,
  `spatialCauchyPushforward_mul`, `isSymm_spatialCauchyPushforward`,
  `pk2FromCauchy_mul_spatialCauchyPushforward`, `pk2FromCauchy_qr_spatialCauchyPushforward`,
  `pk2FromCauchy_qr_spatialCauchyPushforward_eq_qrStretch`,
  `spatialCauchyPushforward_qr_mul_of_mem_orthogonalGroup`,
  `pk2FromCauchy_qr_mul_of_mem_specialOrthogonalGroup`,
  `pk2FromCauchy_qr_mul_eq_qrStretch_of_det_pos`, `vonMisesSq`, `vonMisesStress`,
  `vonMisesSq_nonneg`, `vonMisesStress_nonneg`, `vonMisesSq_eq_trace_of_isSymm`,
  `vonMisesSq_spatialCauchyPushforward`, `vonMisesStress_spatialCauchyPushforward`,
  `vonMisesStress_qr_spatialCauchyPushforward`.
- `appendix_Data.tex` (`arXiv:2605.25286v1`), Appendix A:
  `shearedDeformationFinThree`, `shearedDeformationFinThree_qr_ne_rightPolar`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_25286

open scoped Matrix MatrixOrder

/-! ### 1. Objective Cauchy Push-Forward and Piola–Kirchhoff Pull-Back -/

section StressOperators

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

/-- First Piola–Kirchhoff stress tensor
$\bm{P} := (\det \bm{F})\,\bm{\sigma}\,\bm{F}^{-\mathrm{T}}$ obtained from a spatial Cauchy stress
`σ` and deformation gradient `F`. -/
noncomputable def pk1FromCauchy (F σ : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  F.det • (σ * F⁻¹ᵀ)

theorem pk1FromCauchy_def (F σ : Matrix (Fin n) (Fin n) ℝ) :
    pk1FromCauchy F σ = F.det • (σ * F⁻¹ᵀ) := by rfl

@[simp, grind =] theorem pk1FromCauchy_apply (F σ : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    pk1FromCauchy F σ i j = F.det * ∑ k : Fin n, σ i k * F⁻¹ j k := by
  simp only [pk1FromCauchy_def, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
    smul_eq_mul]

@[simp, grind =] theorem pk1FromCauchy_one_left (σ : Matrix (Fin n) (Fin n) ℝ) :
    pk1FromCauchy 1 σ = σ := by simp [pk1FromCauchy_def]

@[simp, grind =] theorem pk1FromCauchy_zero_right (F : Matrix (Fin n) (Fin n) ℝ) :
    pk1FromCauchy F 0 = 0 := by simp [pk1FromCauchy_def]

/-- Second Piola–Kirchhoff stress tensor
$\bm{S} := (\det \bm{F})\,\bm{F}^{-1}\,\bm{\sigma}\,\bm{F}^{-\mathrm{T}}$ pulled back from a
spatial Cauchy stress `σ` along `F`. -/
noncomputable def pk2FromCauchy (F σ : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  F.det • (F⁻¹ * σ * F⁻¹ᵀ)

theorem pk2FromCauchy_def (F σ : Matrix (Fin n) (Fin n) ℝ) :
    pk2FromCauchy F σ = F.det • (F⁻¹ * σ * F⁻¹ᵀ) := by rfl

@[simp, grind =] theorem pk2FromCauchy_apply (F σ : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    pk2FromCauchy F σ i j = F.det * ∑ k : Fin n, (∑ l : Fin n, F⁻¹ i l * σ l k) * F⁻¹ j k := by
  simp only [pk2FromCauchy_def, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
    smul_eq_mul]

@[simp, grind =] theorem pk2FromCauchy_one_left (σ : Matrix (Fin n) (Fin n) ℝ) :
    pk2FromCauchy 1 σ = σ := by simp [pk2FromCauchy_def]

@[simp, grind =] theorem pk2FromCauchy_zero_right (F : Matrix (Fin n) (Fin n) ℝ) :
    pk2FromCauchy F 0 = 0 := by simp [pk2FromCauchy_def]

/-- Objective spatial Cauchy stress push-forward
$\bm{\sigma}_{\mathrm{FEM}} := \bm{Q}\,\bm{\sigma}_{\mathrm{MS}}\,\bm{Q}^{\mathrm{T}}$ mapping a
nanoscale Cauchy stress `σMS` to the rotated spatial continuum frame via `Q`. -/
def spatialCauchyPushforward (Q σMS : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Q * σMS * Qᵀ

theorem spatialCauchyPushforward_def (Q σMS : Matrix (Fin n) (Fin n) ℝ) :
    spatialCauchyPushforward Q σMS = Q * σMS * Qᵀ := by rfl

@[simp, grind =] theorem spatialCauchyPushforward_apply (Q σMS : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) :
    spatialCauchyPushforward Q σMS i j = ∑ k : Fin n, (∑ l : Fin n, Q i l * σMS l k) * Q j k := by
  simp only [spatialCauchyPushforward_def, Matrix.mul_apply, Matrix.transpose_apply]

@[simp, grind =] theorem spatialCauchyPushforward_one_left (σMS : Matrix (Fin n) (Fin n) ℝ) :
    spatialCauchyPushforward 1 σMS = σMS := by simp [spatialCauchyPushforward_def]

@[simp, grind =] theorem spatialCauchyPushforward_zero_right (Q : Matrix (Fin n) (Fin n) ℝ) :
    spatialCauchyPushforward Q 0 = 0 := by simp [spatialCauchyPushforward_def]

/-- Composition law for `spatialCauchyPushforward`. -/
theorem spatialCauchyPushforward_mul (Q₁ Q₂ σMS : Matrix (Fin n) (Fin n) ℝ) :
    spatialCauchyPushforward (Q₁ * Q₂) σMS =
      spatialCauchyPushforward Q₁ (spatialCauchyPushforward Q₂ σMS) := by
  simp only [spatialCauchyPushforward_def, Matrix.transpose_mul, Matrix.mul_assoc]

/-- Pushing forward a symmetric Cauchy stress preserves symmetry. -/
theorem isSymm_spatialCauchyPushforward (Q : Matrix (Fin n) (Fin n) ℝ)
    {σMS : Matrix (Fin n) (Fin n) ℝ} (hσ : σMS.IsSymm) :
    (spatialCauchyPushforward Q σMS).IsSymm := by
  rw [Matrix.IsSymm, spatialCauchyPushforward_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hσ.eq, Matrix.mul_assoc]

/-- Pulling back a symmetric Cauchy stress via `pk2FromCauchy` yields a symmetric second
Piola–Kirchhoff stress. -/
theorem isSymm_pk2FromCauchy (F : Matrix (Fin n) (Fin n) ℝ)
    {σ : Matrix (Fin n) (Fin n) ℝ} (hσ : σ.IsSymm) : (pk2FromCauchy F σ).IsSymm := by
  rw [Matrix.IsSymm, pk2FromCauchy_def, Matrix.transpose_smul, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, hσ.eq, Matrix.mul_assoc]

/-- Relation $\bm{S} = \bm{F}^{-1}\bm{P}$ between second and first Piola–Kirchhoff pull-backs. -/
theorem pk2FromCauchy_eq_inv_mul_pk1FromCauchy (F σ : Matrix (Fin n) (Fin n) ℝ) :
    pk2FromCauchy F σ = F⁻¹ * pk1FromCauchy F σ := by
  rw [pk2FromCauchy_def, pk1FromCauchy_def, Matrix.mul_smul, Matrix.mul_assoc]

/-- Inverse Piola relation $\bm{\sigma} = (\det \bm{F})^{-1}\,\bm{P}\,\bm{F}^{\mathrm{T}}$
recovering `σ` from `pk1FromCauchy F σ` when `IsUnit F`. -/
theorem cauchy_eq_det_inv_pk1_mul_transpose {F : Matrix (Fin n) (Fin n) ℝ} (hF : IsUnit F)
    (σ : Matrix (Fin n) (Fin n) ℝ) : σ = (F.det)⁻¹ • (pk1FromCauchy F σ * Fᵀ) := by
  have hdet : IsUnit F.det := (Matrix.isUnit_iff_isUnit_det F).mp hF
  have hinvT : F⁻¹ᵀ * Fᵀ = 1 := by
    rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv F hdet, Matrix.transpose_one]
  rw [pk1FromCauchy_def, Matrix.smul_mul, Matrix.mul_assoc, hinvT, Matrix.mul_one, smul_smul,
    inv_mul_cancel₀ (isUnit_iff_ne_zero.mp hdet), one_smul]

/-- Bijective equivalence between `P = pk1FromCauchy F σ` and `σ = (F.det)⁻¹ • (P * Fᵀ)` for
invertible `F`. -/
theorem eq_pk1FromCauchy_iff {F : Matrix (Fin n) (Fin n) ℝ} (hF : IsUnit F)
    (P σ : Matrix (Fin n) (Fin n) ℝ) :
    P = pk1FromCauchy F σ ↔ σ = (F.det)⁻¹ • (P * Fᵀ) := by
  refine ⟨fun hP ↦ hP ▸ cauchy_eq_det_inv_pk1_mul_transpose hF σ, fun hσ ↦ ?_⟩
  have hdet : IsUnit F.det := (Matrix.isUnit_iff_isUnit_det F).mp hF
  have hTinv : Fᵀ * F⁻¹ᵀ = 1 := by
    rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul F hdet, Matrix.transpose_one]
  rw [hσ, pk1FromCauchy_def, Matrix.smul_mul, smul_smul,
    mul_inv_cancel₀ (isUnit_iff_ne_zero.mp hdet), one_smul, Matrix.mul_assoc, hTinv,
    Matrix.mul_one]

/-- **Back-rotation and Piola pull-back cancellation**: for `Q ∈ Matrix.orthogonalGroup (Fin n) ℝ`
and invertible `Rqr`, the orthogonal factor `Q` cancels identically when pulling
`spatialCauchyPushforward Q σMS` back along `Q * Rqr`. -/
theorem pk2FromCauchy_mul_spatialCauchyPushforward {Q Rqr : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) (hR : IsUnit Rqr)
    (σMS : Matrix (Fin n) (Fin n) ℝ) :
    pk2FromCauchy (Q * Rqr) (spatialCauchyPushforward Q σMS) =
      (Q * Rqr).det • (Rqr⁻¹ * σMS * Rqr⁻¹ᵀ) := by
  have hQtQ : Qᵀ * Q = 1 := transpose_mul_self_of_mem_orthogonalGroup hQ
  have hRdet : IsUnit Rqr.det := (Matrix.isUnit_iff_isUnit_det Rqr).mp hR
  have hQRinv : (Q * Rqr)⁻¹ = Rqr⁻¹ * Qᵀ := Matrix.inv_eq_left_inv <| by
    calc (Rqr⁻¹ * Qᵀ) * (Q * Rqr) = Rqr⁻¹ * (Qᵀ * Q) * Rqr := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hQtQ, Matrix.mul_one, Matrix.nonsing_inv_mul Rqr hRdet]
  rw [pk2FromCauchy_def, spatialCauchyPushforward_def, hQRinv, Matrix.transpose_mul,
    Matrix.transpose_transpose]
  congr 1
  calc Rqr⁻¹ * Qᵀ * (Q * σMS * Qᵀ) * (Q * Rqr⁻¹ᵀ)
      = Rqr⁻¹ * (Qᵀ * Q) * σMS * (Qᵀ * Q) * Rqr⁻¹ᵀ := by simp only [Matrix.mul_assoc]
    _ = Rqr⁻¹ * σMS * Rqr⁻¹ᵀ := by rw [hQtQ, Matrix.mul_one, Matrix.mul_one]

/-- Canonical QR specialization of back-rotation and Piola pull-back cancellation for invertible
`F`. -/
theorem pk2FromCauchy_qr_spatialCauchyPushforward {F : Matrix (Fin n) (Fin n) ℝ} (hF : IsUnit F)
    (σMS : Matrix (Fin n) (Fin n) ℝ) :
    pk2FromCauchy F (spatialCauchyPushforward (qrRot F) σMS) =
      F.det • ((qrStretch F)⁻¹ * σMS * (qrStretch F)⁻¹ᵀ) := by
  have h := pk2FromCauchy_mul_spatialCauchyPushforward
    (qrRot_mem_orthogonalGroup hF) (isUnit_qrStretch hF) σMS
  rwa [qrRot_mul_qrStretch hF] at h

/-- Orientation-preserving QR back-rotation and Piola pull-back identity: when `0 < F.det`,
pulling the rotated spatial Cauchy stress back along `F` equals pulling `σMS` back directly along
`qrStretch F`. -/
theorem pk2FromCauchy_qr_spatialCauchyPushforward_eq_qrStretch {F : Matrix (Fin n) (Fin n) ℝ}
    (hF : 0 < F.det) (σMS : Matrix (Fin n) (Fin n) ℝ) :
    pk2FromCauchy F (spatialCauchyPushforward (qrRot F) σMS) =
      pk2FromCauchy (qrStretch F) σMS := by
  rw [pk2FromCauchy_qr_spatialCauchyPushforward (isUnit_of_det_pos hF) σMS, pk2FromCauchy_def,
    det_qrStretch_of_det_pos hF]

/-- Spatial objectivity of `F ↦ spatialCauchyPushforward (qrRot F) (f (qrStretch F))` under left
multiplication by `Q₀ ∈ O(n)`. -/
theorem spatialCauchyPushforward_qr_mul_of_mem_orthogonalGroup {Q₀ F : Matrix (Fin n) (Fin n) ℝ}
    (hQ₀ : Q₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ) (hF : IsUnit F)
    (f : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) :
    spatialCauchyPushforward (qrRot (Q₀ * F)) (f (qrStretch (Q₀ * F))) =
      spatialCauchyPushforward Q₀ (spatialCauchyPushforward (qrRot F) (f (qrStretch F))) := by
  rw [qrRot_mul_of_mem_orthogonalGroup hQ₀ hF, qrStretch_mul_of_mem_orthogonalGroup hQ₀ hF,
    spatialCauchyPushforward_mul]

/-- Material frame indifference of the coupled second Piola–Kirchhoff constitutive law under
superposed rigid rotations `Q₀ ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ`. -/
theorem pk2FromCauchy_qr_mul_of_mem_specialOrthogonalGroup {Q₀ F : Matrix (Fin n) (Fin n) ℝ}
    (hQ₀ : Q₀ ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) (hF : IsUnit F)
    (f : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) :
    pk2FromCauchy (Q₀ * F) (spatialCauchyPushforward (qrRot (Q₀ * F)) (f (qrStretch (Q₀ * F)))) =
      pk2FromCauchy F (spatialCauchyPushforward (qrRot F) (f (qrStretch F))) := by
  obtain ⟨hQ₀_orth, hQ₀_det⟩ := Matrix.mem_specialOrthogonalGroup_iff.mp hQ₀
  have hQ₀F : IsUnit (Q₀ * F) := (isUnit_of_mem_orthogonalGroup hQ₀_orth).mul hF
  rw [pk2FromCauchy_qr_spatialCauchyPushforward hQ₀F,
    pk2FromCauchy_qr_spatialCauchyPushforward hF,
    qrStretch_mul_of_mem_orthogonalGroup hQ₀_orth hF, Matrix.det_mul, hQ₀_det, one_mul]

/-- Orientation-preserving frame indifference: for `Q₀ ∈ SO(n)` and `0 < F.det`, the coupled
second Piola–Kirchhoff stress at `Q₀ * F` equals
`pk2FromCauchy (qrStretch F) (f (qrStretch F))`. -/
theorem pk2FromCauchy_qr_mul_eq_qrStretch_of_det_pos {Q₀ F : Matrix (Fin n) (Fin n) ℝ}
    (hQ₀ : Q₀ ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) (hF : 0 < F.det)
    (f : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) :
    pk2FromCauchy (Q₀ * F) (spatialCauchyPushforward (qrRot (Q₀ * F)) (f (qrStretch (Q₀ * F)))) =
      pk2FromCauchy (qrStretch F) (f (qrStretch F)) := by
  rw [pk2FromCauchy_qr_mul_of_mem_specialOrthogonalGroup hQ₀ (isUnit_of_det_pos hF) f,
    pk2FromCauchy_qr_spatialCauchyPushforward_eq_qrStretch hF]

private lemma trace_spatialCauchyPushforward_of_mem_orthogonalGroup {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) (σ : Matrix (Fin n) (Fin n) ℝ) :
    (spatialCauchyPushforward Q σ).trace = σ.trace := by
  rw [spatialCauchyPushforward_def, Matrix.trace_mul_comm (Q * σ) Qᵀ, ← Matrix.mul_assoc,
    transpose_mul_self_of_mem_orthogonalGroup hQ, Matrix.one_mul]

private lemma spatialCauchyPushforward_mul_self_of_mem_orthogonalGroup
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (σ : Matrix (Fin n) (Fin n) ℝ) :
    spatialCauchyPushforward Q σ * spatialCauchyPushforward Q σ =
      spatialCauchyPushforward Q (σ * σ) := by
  have hQtQ : Qᵀ * Q = 1 := transpose_mul_self_of_mem_orthogonalGroup hQ
  rw [spatialCauchyPushforward_def, spatialCauchyPushforward_def]
  calc Q * σ * Qᵀ * (Q * σ * Qᵀ)
      = Q * (σ * (Qᵀ * Q) * σ) * Qᵀ := by simp only [Matrix.mul_assoc]
    _ = Q * (σ * σ) * Qᵀ := by rw [hQtQ, Matrix.mul_one]

end StressOperators

/-! ### 2. 3D von Mises Stress and Orthogonal Conjugation Invariance -/

section VonMises

/-- Squared 3D von Mises stress
$\sigma_{\mathrm{vM}}^2 = \frac{1}{2}\bigl((\sigma_{00}-\sigma_{11})^2 +
(\sigma_{11}-\sigma_{22})^2 + (\sigma_{22}-\sigma_{00})^2 +
6(\sigma_{01}^2 + \sigma_{12}^2 + \sigma_{20}^2)\bigr)$ of `σ : Matrix (Fin 3) (Fin 3) ℝ`. -/
noncomputable def vonMisesSq (σ : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  ((σ 0 0 - σ 1 1) ^ 2 + (σ 1 1 - σ 2 2) ^ 2 + (σ 2 2 - σ 0 0) ^ 2 +
    6 * (σ 0 1 ^ 2 + σ 1 2 ^ 2 + σ 2 0 ^ 2)) / 2

theorem vonMisesSq_def (σ : Matrix (Fin 3) (Fin 3) ℝ) :
    vonMisesSq σ = ((σ 0 0 - σ 1 1) ^ 2 + (σ 1 1 - σ 2 2) ^ 2 + (σ 2 2 - σ 0 0) ^ 2 +
      6 * (σ 0 1 ^ 2 + σ 1 2 ^ 2 + σ 2 0 ^ 2)) / 2 := by rfl

/-- Equivalent 3D von Mises stress $\sigma_{\mathrm{vM}} := \sqrt{\sigma_{\mathrm{vM}}^2}$ of a
`3 × 3` Cauchy stress tensor. -/
noncomputable def vonMisesStress (σ : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := Real.sqrt (vonMisesSq σ)

theorem vonMisesStress_def (σ : Matrix (Fin 3) (Fin 3) ℝ) :
    vonMisesStress σ = Real.sqrt (vonMisesSq σ) := by rfl

/-- `vonMisesSq σ` is nonnegative for every `3 × 3` matrix `σ`. -/
theorem vonMisesSq_nonneg (σ : Matrix (Fin 3) (Fin 3) ℝ) : 0 ≤ vonMisesSq σ := by
  rw [vonMisesSq_def]; positivity

/-- `vonMisesStress σ` is nonnegative for every `3 × 3` matrix `σ`. -/
theorem vonMisesStress_nonneg (σ : Matrix (Fin 3) (Fin 3) ℝ) : 0 ≤ vonMisesStress σ :=
  Real.sqrt_nonneg (vonMisesSq σ)

@[simp, grind =] theorem vonMisesStress_sq (σ : Matrix (Fin 3) (Fin 3) ℝ) :
    vonMisesStress σ ^ 2 = vonMisesSq σ := Real.sq_sqrt (vonMisesSq_nonneg σ)

@[simp, grind =] theorem vonMisesSq_zero : vonMisesSq 0 = 0 := by norm_num [vonMisesSq_def]

@[simp, grind =] theorem vonMisesStress_zero : vonMisesStress 0 = 0 := by
  simp [vonMisesStress_def]

@[simp, grind =] theorem vonMisesSq_smul_one (p : ℝ) :
    vonMisesSq (p • (1 : Matrix (Fin 3) (Fin 3) ℝ)) = 0 := by norm_num [vonMisesSq_def]

@[simp, grind =] theorem vonMisesStress_smul_one (p : ℝ) :
    vonMisesStress (p • (1 : Matrix (Fin 3) (Fin 3) ℝ)) = 0 := by simp [vonMisesStress_def]

/-- Trace-invariant representation of `vonMisesSq` for symmetric `3 × 3` stress tensors:
`vonMisesSq σ = (3 / 2) * (σ * σ).trace - (1 / 2) * σ.trace ^ 2`. -/
theorem vonMisesSq_eq_trace_of_isSymm {σ : Matrix (Fin 3) (Fin 3) ℝ} (hσ : σ.IsSymm) :
    vonMisesSq σ = (3 / 2 : ℝ) * (σ * σ).trace - (1 / 2 : ℝ) * σ.trace ^ 2 := by
  have h10 : σ 1 0 = σ 0 1 := hσ.apply 0 1
  have h02 : σ 0 2 = σ 2 0 := hσ.apply 2 0
  have h21 : σ 2 1 = σ 1 2 := hσ.apply 1 2
  simp only [vonMisesSq_def, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Fin.sum_univ_three, h10, h02, h21]
  ring

/-- **`O(3)` conjugation invariance of `vonMisesSq`** for symmetric `3 × 3` Cauchy stresses. -/
theorem vonMisesSq_spatialCauchyPushforward {Q σ : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (hσ : σ.IsSymm) :
    vonMisesSq (spatialCauchyPushforward Q σ) = vonMisesSq σ := by
  rw [vonMisesSq_eq_trace_of_isSymm (isSymm_spatialCauchyPushforward Q hσ),
    spatialCauchyPushforward_mul_self_of_mem_orthogonalGroup hQ σ,
    trace_spatialCauchyPushforward_of_mem_orthogonalGroup hQ (σ * σ),
    trace_spatialCauchyPushforward_of_mem_orthogonalGroup hQ σ,
    ← vonMisesSq_eq_trace_of_isSymm hσ]

/-- **`O(3)` conjugation invariance of `vonMisesStress`** for symmetric `3 × 3` Cauchy
stresses. -/
theorem vonMisesStress_spatialCauchyPushforward {Q σ : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (hσ : σ.IsSymm) :
    vonMisesStress (spatialCauchyPushforward Q σ) = vonMisesStress σ := by
  rw [vonMisesStress_def, vonMisesStress_def, vonMisesSq_spatialCauchyPushforward hQ hσ]

/-- Pushing a symmetric Cauchy stress `σMS` forward by `qrRot F` preserves `vonMisesStress` for
every invertible `F`. -/
theorem vonMisesStress_qr_spatialCauchyPushforward {F σMS : Matrix (Fin 3) (Fin 3) ℝ}
    (hF : IsUnit F) (hσ : σMS.IsSymm) :
    vonMisesStress (spatialCauchyPushforward (qrRot F) σMS) = vonMisesStress σMS :=
  vonMisesStress_spatialCauchyPushforward (qrRot_mem_orthogonalGroup hF) hσ

end VonMises

/-! ### 3. Non-Diagonal 3D Sheared Deformation Gradient Benchmark -/

section BenchmarkFinThree

/-- Non-symmetric sheared-and-rotated `3 × 3` deformation gradient
$\bm{F} = \begin{pmatrix} 0 & -7/5 & 0 \\ 5 & 24/5 & 0 \\ 0 & 0 & 1 \end{pmatrix}$ with exact
rational QR and right polar factors and nontrivial intermediate rotation $\bm{W} \ne \bm{I}$. -/
noncomputable def shearedDeformationFinThree : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, -(7 / 5 : ℝ), 0], ![5, (24 / 5 : ℝ), 0], ![0, 0, 1]]

theorem shearedDeformationFinThree_def : shearedDeformationFinThree =
    Matrix.of ![![0, -(7 / 5 : ℝ), 0], ![5, (24 / 5 : ℝ), 0], ![0, 0, 1]] := by rfl

@[simp, grind =] theorem shearedDeformationFinThree_apply (i j : Fin 3) :
    shearedDeformationFinThree i j =
      ![![0, -(7 / 5 : ℝ), 0], ![5, (24 / 5 : ℝ), 0], ![0, 0, 1]] i j := by rfl

private def shearedQrRot : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, -1, 0], ![1, 0, 0], ![0, 0, 1]]
private noncomputable def shearedQrStretch : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![5, (24 / 5 : ℝ), 0], ![0, (7 / 5 : ℝ), 0], ![0, 0, 1]]
private noncomputable def shearedTriangularRot : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![(4 / 5 : ℝ), (3 / 5 : ℝ), 0], ![-(3 / 5 : ℝ), (4 / 5 : ℝ), 0], ![0, 0, 1]]
private def shearedPolarStretch : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![4, 3, 0], ![3, 4, 0], ![0, 0, 1]]

private lemma shearedQrRot_mem_orthogonalGroup :
    shearedQrRot ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [shearedQrRot, Matrix.mul_apply, Fin.sum_univ_three]

private lemma isUpperTriangularPosDiag_shearedQrStretch :
    IsUpperTriangularPosDiag shearedQrStretch :=
  isUpperTriangularPosDiag_iff.mpr
    ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [shearedQrStretch],
      fun i ↦ by fin_cases i <;> norm_num [shearedQrStretch]⟩

private lemma shearedTriangularRot_mem_orthogonalGroup :
    shearedTriangularRot ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [shearedTriangularRot, Matrix.mul_apply, Fin.sum_univ_three]

private lemma posDef_shearedPolarStretch : shearedPolarStretch.PosDef := by
  have hH : shearedPolarStretch.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [shearedPolarStretch]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hH fun x hx ↦ ?_
  have hquad : star x ⬝ᵥ (shearedPolarStretch *ᵥ x) =
      (2 * x 0 + (3 / 2 : ℝ) * x 1) ^ 2 + (7 / 4 : ℝ) * x 1 ^ 2 + x 2 ^ 2 := by
    norm_num [dotProduct, Matrix.mulVec, Fin.sum_univ_three, shearedPolarStretch]; ring
  rw [hquad]; by_contra hle; push Not at hle
  have hzero : (2 * x 0 + (3 / 2 : ℝ) * x 1) ^ 2 + (7 / 4 : ℝ) * x 1 ^ 2 + x 2 ^ 2 = 0 :=
    le_antisymm hle (by positivity)
  have hx2 : x 2 = 0 := by nlinarith [sq_nonneg (2 * x 0 + (3 / 2 : ℝ) * x 1), sq_nonneg (x 1)]
  have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (2 * x 0 + (3 / 2 : ℝ) * x 1), sq_nonneg (x 2)]
  have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]
  exact hx (funext fun i ↦ by fin_cases i <;> assumption)

/-- Concrete non-diagonal `Fin 3` benchmark verifying that `shearedDeformationFinThree` is
non-symmetric with strictly positive Jacobian `shearedDeformationFinThree.det = 7 > 0`, has
nontrivial QR rotation `qrRot F ≠ 1` and nontrivial intermediate rotation
`rightPolarRot (qrStretch F) ≠ 1`, satisfies `qrRot F ≠ rightPolarRot F`, and obeys
`rightPolarRot F = qrRot F * rightPolarRot (qrStretch F)`. -/
theorem shearedDeformationFinThree_qr_ne_rightPolar :
    0 < shearedDeformationFinThree.det ∧ ¬ shearedDeformationFinThree.IsSymm ∧
      qrRot shearedDeformationFinThree ≠ 1 ∧
      rightPolarRot (qrStretch shearedDeformationFinThree) ≠ 1 ∧
      qrRot shearedDeformationFinThree ≠ rightPolarRot shearedDeformationFinThree ∧
      rightPolarRot shearedDeformationFinThree =
        qrRot shearedDeformationFinThree *
          rightPolarRot (qrStretch shearedDeformationFinThree) := by
  have hdet_pos : 0 < shearedDeformationFinThree.det := by
    norm_num [Matrix.det_fin_three, shearedDeformationFinThree_apply]
  have hnot_symm : ¬ shearedDeformationFinThree.IsSymm := fun hsymm ↦ by
    have h01 := hsymm.apply 0 1; norm_num [shearedDeformationFinThree_apply] at h01
  have hQR_mul : shearedQrRot * shearedQrStretch = shearedDeformationFinThree := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [shearedQrRot, shearedQrStretch, shearedDeformationFinThree_apply,
        Matrix.mul_apply, Fin.sum_univ_three]
  obtain ⟨hQ_eq, hR_eq⟩ := eq_qrRot_and_eq_qrStretch_of_mul_eq
    shearedQrRot_mem_orthogonalGroup isUpperTriangularPosDiag_shearedQrStretch hQR_mul
  have hWU_mul : shearedTriangularRot * shearedPolarStretch = shearedQrStretch := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [shearedTriangularRot, shearedPolarStretch, shearedQrStretch,
        Matrix.mul_apply, Fin.sum_univ_three]
  have hW_eq : rightPolarRot (qrStretch shearedDeformationFinThree) = shearedTriangularRot :=
    hR_eq ▸ (eq_rightPolarRot_and_eq_rightPolarStretch_of_mul_eq
      shearedTriangularRot_mem_orthogonalGroup posDef_shearedPolarStretch hWU_mul).1.symm
  have hQ_ne_one : qrRot shearedDeformationFinThree ≠ 1 := fun h1 ↦ by
    rw [← hQ_eq] at h1; have h00 := congrFun (congrFun h1 0) 0; norm_num [shearedQrRot] at h00
  have hW_ne_one : rightPolarRot (qrStretch shearedDeformationFinThree) ≠ 1 := fun h1 ↦ by
    rw [hW_eq] at h1
    have h01 := congrFun (congrFun h1 0) 1
    norm_num [shearedTriangularRot] at h01
  have hpolar_eq := rightPolarRot_eq_qrRot_mul (isUnit_of_det_pos hdet_pos)
  have hQ_ne_Rp : qrRot shearedDeformationFinThree ≠ rightPolarRot shearedDeformationFinThree :=
    fun hsame ↦ hW_ne_one <| by
      have hQtQ := transpose_mul_self_of_mem_orthogonalGroup
        (qrRot_mem_orthogonalGroup (isUnit_of_det_pos hdet_pos))
      calc rightPolarRot (qrStretch shearedDeformationFinThree)
          = ((qrRot shearedDeformationFinThree)ᵀ * qrRot shearedDeformationFinThree) *
              rightPolarRot (qrStretch shearedDeformationFinThree) := by rw [hQtQ, Matrix.one_mul]
        _ = (qrRot shearedDeformationFinThree)ᵀ * rightPolarRot shearedDeformationFinThree := by
            rw [Matrix.mul_assoc, ← hpolar_eq]
        _ = 1 := by rw [← hsame, hQtQ]
  exact ⟨hdet_pos, hnot_symm, hQ_ne_one, hW_ne_one, hQ_ne_Rp, hpolar_eq⟩

end BenchmarkFinThree

end Papers.arxiv_2605_25286
