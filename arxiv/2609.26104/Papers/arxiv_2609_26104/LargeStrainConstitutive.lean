module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mian Xie, Pedro Navas, Susana López-Querol,
   "An implicit locking-free B-spline Material Point Method for large strain geotechnical
   modelling", arXiv:2609.26104v1, https://arxiv.org/abs/2609.26104v1, DOI:
   https://doi.org/10.1002/nag.3599. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Elasticity.BiotPoroelasticity
public import PaperLib.Analysis.Elasticity.Orthotropic
public import PaperLib.Analysis.Elasticity.Poromechanics
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus

import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Large Strain Constitutive Framework for B-Spline Material Point Method

Formalization of Section 2.2 (large strain constitutive framework) and the isotropic Hooke,
Mohr–Coulomb, and Tresca constitutive relations of Xie, Navas, and López-Querol
(`arXiv:2609.26104`).

1. **Deformation gradient and left elastic Cauchy–Green tensor update**: reuses
   `Continuum.displacement`, `Continuum.deformationGrad`, `Continuum.deformationGrad_eq_add_id`,
   `Matrix.deformationMatrix`, `Matrix.displacementMatrix`, and
   `Matrix.deformationMatrix_eq_add_one` from `PaperLib.Analysis.Matrix.ContinuumStrain` for
   the finite kinematics $F = I + \partial u / \partial X$, defines `leftCauchyGreen` ($b = F F^T$)
   and `cauchyGreenUpdate` ($b^e(t+\mathrm{d}t) = \Delta F \, b^e(t) \, \Delta F^T$), and proves
   symmetry, positive (semi)definiteness preservation, determinant scaling, the multiplicative
   cocycle law, and orthogonal frame objectivity.
2. **Elastic logarithmic (Hencky) strain tensor**: defines `henckyStrain` via Mathlib's
   continuous functional calculus as $\varepsilon^e = \frac{1}{2} \ln b^e$ (`cfc Real.log b`),
   and proves symmetry, identity normalization, exact volumetric/deviatoric scaling split under
   scalar dilation, the trace–log-determinant identity
   $\mathrm{tr}(\varepsilon^e) = \frac{1}{2}\ln\det b^e$ (and $\ln\det F$ for $b^e = F F^T$),
   orthogonal frame objectivity, explicit evaluation on positive diagonal tensors, and exact
   exponential inversion `cfc Real.exp (2 • henckyStrain b) = b`.
3. **Kirchhoff stress, Voigt consistent tangents, volumetric locking, and Cauchy stress recovery**:
   builds `kirchhoffStress` on `Elasticity.hookeStress`, `Elasticity.lameFirstParam`, and
   `Elasticity.shearModulus` (including explicit diagonal coaxiality `kirchhoffStress_diagonal`),
   defines the 3D and 2D plane-strain isotropic Voigt consistent tangents
   (`isotropicVoigtTangent`, `planeStrainVoigtTangent`) and engineering-shear strain vectors
   (`voigtStrainVec3D`, `voigtStrainVec2D`), proves exact equivalence with `kirchhoffStress`,
   symmetry, positive definiteness for $E > 0$ and $-1 < \nu < 1/2$, volumetric-locking
   divergence $\lambda(E,\nu) \to +\infty$ as $\nu \to (1/2)^-$ while $\mu_s(E,\nu) \to E/3$,
   and Cauchy stress recovery `cauchyStress` ($\sigma = J^{-1} \tau$) with symmetry, objectivity,
   and isochoric invariance.
4. **Frame-objective Mohr–Coulomb and Tresca yield criteria and non-degenerate witnesses**:
   defines scalar principal-stress yield criteria `mohrCoulombYield` and `trescaYield` (exact
   zero-friction reduction, hydrostatic compression admissibility, convexity), lifts them via
   Mathlib's `spectrum ℝ τ` to $O(\iota)$-objective spectral principal stresses
   (`maxPrincipalStress`, `minPrincipalStress`) and tensor-valued yield functionals
   (`mohrCoulombMatrixYield`, `trescaMatrixYield`), proves exact agreement with Hermitian
   eigenvalue extrema, $O(\iota)$ frame objectivity, exact diagonal and 2D pure-shear evaluations,
   and constructs non-degenerate 2D and 3D constitutive-update witnesses with strictly yielding
   trial stress ($0 < \Phi(\tau_{\mathrm{tr}})$) genuinely exercising the plastic return-mapping
   branch and `Elasticity.IsKuhnTuckerPlastic`.

## Main declarations

- `BSplineMPM.leftCauchyGreen`, `BSplineMPM.cauchyGreenUpdate`,
  `BSplineMPM.isSymm_cauchyGreenUpdate`, `BSplineMPM.posSemidef_cauchyGreenUpdate`,
  `BSplineMPM.posDef_cauchyGreenUpdate`, `BSplineMPM.det_cauchyGreenUpdate`,
  `BSplineMPM.cauchyGreenUpdate_mul`, `BSplineMPM.cauchyGreenUpdate_mul_left`,
  `BSplineMPM.cauchyGreenUpdate_one_right`, `BSplineMPM.cauchyGreenUpdate_orthogonal_conj`,
  `BSplineMPM.leftCauchyGreen_right_orthogonal`.
- `BSplineMPM.henckyStrain`, `BSplineMPM.isHermitian_henckyStrain`,
  `BSplineMPM.isSymm_henckyStrain`, `BSplineMPM.henckyStrain_one`,
  `BSplineMPM.henckyStrain_smul`, `BSplineMPM.trace_henckyStrain`,
  `BSplineMPM.trace_henckyStrain_leftCauchyGreen`, `BSplineMPM.henckyStrain_orthogonal_conj`,
  `BSplineMPM.henckyStrain_diagonal`, `BSplineMPM.cfc_exp_two_smul_henckyStrain`.
- `BSplineMPM.kirchhoffStress`, `BSplineMPM.kirchhoffStress_diagonal`,
  `BSplineMPM.voigtStrainVec3D`, `BSplineMPM.voigtStrainVec2D`,
  `BSplineMPM.voigtStressVec2D`, `BSplineMPM.isotropicNormalBlock`,
  `BSplineMPM.isotropicVoigtTangent`, `BSplineMPM.planeStrainVoigtTangent`,
  `BSplineMPM.isotropicVoigtTangent_mulVec_voigtStrainVec3D`,
  `BSplineMPM.planeStrainVoigtTangent_mulVec_voigtStrainVec2D`,
  `BSplineMPM.isSymm_isotropicVoigtTangent`, `BSplineMPM.posDef_isotropicVoigtTangent`,
  `BSplineMPM.isSymm_planeStrainVoigtTangent`, `BSplineMPM.posDef_planeStrainVoigtTangent`,
  `BSplineMPM.tendsto_lameFirstParam_atTop`, `BSplineMPM.tendsto_shearModulus_half`,
  `BSplineMPM.cauchyStress`, `BSplineMPM.isSymm_cauchyStress`,
  `BSplineMPM.smul_cauchyStress_eq_kirchhoff`, `BSplineMPM.kirchhoffStress_orthogonal_conj`,
  `BSplineMPM.cauchyStress_orthogonal_conj`,
  `BSplineMPM.cauchyStress_kirchhoffStress_orthogonal_conj`,
  `BSplineMPM.cauchyStress_eq_kirchhoff_of_isochoric`.
- `BSplineMPM.mohrCoulombYield`, `BSplineMPM.trescaYield`,
  `BSplineMPM.mohrCoulombYield_zero_friction`, `BSplineMPM.mohrCoulombYield_hydrostatic_nonpos`,
  `BSplineMPM.mohrCoulombYield_convex`, `BSplineMPM.maxPrincipalStress`,
  `BSplineMPM.minPrincipalStress`, `BSplineMPM.mohrCoulombMatrixYield`,
  `BSplineMPM.trescaMatrixYield`, `BSplineMPM.mohrCoulombMatrixYield_zero_friction`,
  `BSplineMPM.maxPrincipalStress_orthogonal_conj`, `BSplineMPM.minPrincipalStress_orthogonal_conj`,
  `BSplineMPM.mohrCoulombMatrixYield_orthogonal_conj`,
  `BSplineMPM.trescaMatrixYield_orthogonal_conj`,
  `BSplineMPM.maxPrincipalStress_eq_sup'_eigenvalues`,
  `BSplineMPM.minPrincipalStress_eq_inf'_eigenvalues`,
  `BSplineMPM.minPrincipalStress_le_maxPrincipalStress`,
  `BSplineMPM.maxPrincipalStress_diagonal`, `BSplineMPM.minPrincipalStress_diagonal`,
  `BSplineMPM.mohrCoulombMatrixYield_smul_one_nonpos`,
  `BSplineMPM.trescaMatrixYield_pureShear_fin_two`,
  `BSplineMPM.exists_constitutiveUpdate_fin_two_witness`,
  `BSplineMPM.exists_constitutiveUpdate_fin_three_witness`.

## Source correspondence

- `NAG-BSMPM.tex`, Section 2.2 (`\label{subsec:22}`):
  - Eq. (`\ref{eq7}`): `BSplineMPM.leftCauchyGreen`, `BSplineMPM.cauchyGreenUpdate`,
    `BSplineMPM.isSymm_cauchyGreenUpdate`, `BSplineMPM.posSemidef_cauchyGreenUpdate`,
    `BSplineMPM.posDef_cauchyGreenUpdate`, `BSplineMPM.det_cauchyGreenUpdate`,
    `BSplineMPM.cauchyGreenUpdate_mul`, `BSplineMPM.cauchyGreenUpdate_orthogonal_conj`.
  - Eq. (`\ref{eq7b}`): reused `Matrix.deformationMatrix_eq_add_one` and
    `Continuum.deformationGrad_eq_add_id` from `PaperLib.Analysis.Matrix.ContinuumStrain`.
  - Eq. (`\ref{eq8}`): `BSplineMPM.henckyStrain`, `BSplineMPM.isHermitian_henckyStrain`,
    `BSplineMPM.isSymm_henckyStrain`, `BSplineMPM.henckyStrain_one`,
    `BSplineMPM.henckyStrain_smul`, `BSplineMPM.trace_henckyStrain`,
    `BSplineMPM.trace_henckyStrain_leftCauchyGreen`, `BSplineMPM.henckyStrain_orthogonal_conj`,
    `BSplineMPM.henckyStrain_diagonal`, `BSplineMPM.cfc_exp_two_smul_henckyStrain`.
  - Eq. (`\ref{eq9}`): `BSplineMPM.kirchhoffStress`, `BSplineMPM.kirchhoffStress_diagonal`,
    `BSplineMPM.isotropicVoigtTangent`, `BSplineMPM.planeStrainVoigtTangent`,
    `BSplineMPM.isotropicVoigtTangent_mulVec_voigtStrainVec3D`,
    `BSplineMPM.planeStrainVoigtTangent_mulVec_voigtStrainVec2D`,
    `BSplineMPM.posDef_isotropicVoigtTangent`, `BSplineMPM.posDef_planeStrainVoigtTangent`,
    `BSplineMPM.tendsto_lameFirstParam_atTop`.
  - Eq. (`\ref{eq10}`): `BSplineMPM.cauchyStress`, `BSplineMPM.smul_cauchyStress_eq_kirchhoff`,
    `BSplineMPM.cauchyStress_orthogonal_conj`, `BSplineMPM.cauchyStress_eq_kirchhoff_of_isochoric`.
- `NAG-BSMPM.tex`, Section 3 (`\label{sec:3}`), Table 1
  (`\label{tab:1}`): `BSplineMPM.mohrCoulombYield`, `BSplineMPM.trescaYield`,
  `BSplineMPM.mohrCoulombYield_zero_friction`, `BSplineMPM.mohrCoulombYield_hydrostatic_nonpos`,
  `BSplineMPM.mohrCoulombYield_convex`, `BSplineMPM.maxPrincipalStress`,
  `BSplineMPM.minPrincipalStress`, `BSplineMPM.mohrCoulombMatrixYield`,
  `BSplineMPM.trescaMatrixYield`, `BSplineMPM.mohrCoulombMatrixYield_zero_friction`,
  `BSplineMPM.mohrCoulombMatrixYield_orthogonal_conj`,
  `BSplineMPM.trescaMatrixYield_orthogonal_conj`,
  `BSplineMPM.trescaMatrixYield_pureShear_fin_two`.

-/

@[expose] public section

namespace Papers.arxiv_2609_26104

open Elasticity Filter Matrix Unitary
open scoped Matrix Topology

/-! ### 1. Deformation Gradient and Left Elastic Cauchy–Green Tensor Update -/

section LeftCauchyGreen

variable {ι : Type*} [Fintype ι]

/-- Left Cauchy–Green deformation tensor $b = F F^T$ of a real square matrix $F$. -/
def leftCauchyGreen (F : Matrix ι ι ℝ) : Matrix ι ι ℝ := F * Fᵀ

/-- Definitional unfolding of `BSplineMPM.leftCauchyGreen`. -/
theorem leftCauchyGreen_def (F : Matrix ι ι ℝ) : leftCauchyGreen F = F * Fᵀ := rfl

@[simp, grind =]
theorem leftCauchyGreen_apply (F : Matrix ι ι ℝ) (i j : ι) :
    leftCauchyGreen F i j = ∑ k : ι, F i k * F j k := by
  simp only [leftCauchyGreen_def, Matrix.mul_apply, transpose_apply]

@[simp, grind =]
theorem leftCauchyGreen_zero : leftCauchyGreen (0 : Matrix ι ι ℝ) = 0 := by
  simp [leftCauchyGreen_def]

@[simp, grind =]
theorem leftCauchyGreen_one [DecidableEq ι] : leftCauchyGreen (1 : Matrix ι ι ℝ) = 1 := by
  simp [leftCauchyGreen_def]

/-- The left Cauchy–Green tensor $F F^T$ is symmetric. -/
theorem isSymm_leftCauchyGreen (F : Matrix ι ι ℝ) : (leftCauchyGreen F).IsSymm := by
  rw [IsSymm, leftCauchyGreen_def, transpose_mul, transpose_transpose]

/-- The left Cauchy–Green tensor $F F^T$ is positive semidefinite. -/
theorem posSemidef_leftCauchyGreen (F : Matrix ι ι ℝ) : (leftCauchyGreen F).PosSemidef := by
  rw [leftCauchyGreen_def, ← conjTranspose_eq_transpose_of_trivial]
  exact posSemidef_self_mul_conjTranspose F

/-- For an invertible deformation gradient ($\det F \ne 0$), $F F^T$ is positive definite. -/
theorem posDef_leftCauchyGreen [DecidableEq ι] {F : Matrix ι ι ℝ} (hF : F.det ≠ 0) :
    (leftCauchyGreen F).PosDef := by
  have hU : IsUnit F := (isUnit_iff_isUnit_det F).mpr (isUnit_iff_ne_zero.mpr hF)
  rw [leftCauchyGreen_def, ← conjTranspose_eq_transpose_of_trivial]
  exact PosDef.mul_conjTranspose_self F (vecMul_injective_of_isUnit hU)

/-- Determinant of the left Cauchy–Green tensor: $\det(F F^T) = (\det F)^2$. -/
@[simp, grind =]
theorem det_leftCauchyGreen [DecidableEq ι] (F : Matrix ι ι ℝ) :
    (leftCauchyGreen F).det = F.det ^ 2 := by
  rw [leftCauchyGreen_def, det_mul, det_transpose, sq]

/-- Right orthogonal invariance of the left Cauchy–Green tensor:
$b(F Q) = b(F)$ for $Q \in O(\iota)$. -/
theorem leftCauchyGreen_right_orthogonal [DecidableEq ι] {Q : Matrix ι ι ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup ι ℝ) (F : Matrix ι ι ℝ) :
    leftCauchyGreen (F * Q) = leftCauchyGreen F := by
  have hQQ : Q * Qᵀ = 1 := by
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      (mem_unitaryGroup_iff.mp hQ)
  rw [leftCauchyGreen_def, leftCauchyGreen_def, transpose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc Q Qᵀ Fᵀ, hQQ, Matrix.one_mul]

/-- Incremental push-forward update of the left elastic Cauchy–Green tensor:
$b^e(t + \mathrm{d}t) = \Delta F \, b^e(t) \, \Delta F^T$. -/
def cauchyGreenUpdate (dF b : Matrix ι ι ℝ) : Matrix ι ι ℝ := dF * b * dFᵀ

/-- Definitional unfolding of `BSplineMPM.cauchyGreenUpdate`. -/
theorem cauchyGreenUpdate_def (dF b : Matrix ι ι ℝ) :
    cauchyGreenUpdate dF b = dF * b * dFᵀ := rfl

@[simp, grind =]
theorem cauchyGreenUpdate_apply (dF b : Matrix ι ι ℝ) (i j : ι) :
    cauchyGreenUpdate dF b i j = ∑ k : ι, (∑ l : ι, dF i l * b l k) * dF j k := by
  simp only [cauchyGreenUpdate_def, Matrix.mul_apply, transpose_apply]

@[simp, grind =]
theorem cauchyGreenUpdate_one_left [DecidableEq ι] (b : Matrix ι ι ℝ) :
    cauchyGreenUpdate 1 b = b := by
  simp [cauchyGreenUpdate_def]

@[simp, grind =]
theorem cauchyGreenUpdate_one_right [DecidableEq ι] (F : Matrix ι ι ℝ) :
    cauchyGreenUpdate F 1 = leftCauchyGreen F := by
  simp [cauchyGreenUpdate_def, leftCauchyGreen_def]

/-- The incremental push-forward update preserves symmetry. -/
theorem isSymm_cauchyGreenUpdate {dF b : Matrix ι ι ℝ} (hb : b.IsSymm) :
    (cauchyGreenUpdate dF b).IsSymm := by
  rw [IsSymm, cauchyGreenUpdate_def, transpose_mul, transpose_mul, transpose_transpose, hb.eq,
    Matrix.mul_assoc]

/-- The incremental push-forward update preserves positive semidefiniteness. -/
theorem posSemidef_cauchyGreenUpdate {dF b : Matrix ι ι ℝ} (hb : b.PosSemidef) :
    (cauchyGreenUpdate dF b).PosSemidef := by
  rw [cauchyGreenUpdate_def, ← conjTranspose_eq_transpose_of_trivial]
  exact hb.mul_mul_conjTranspose_same dF

/-- The incremental push-forward update preserves positive definiteness whenever
$\det(\Delta F) \ne 0$. -/
theorem posDef_cauchyGreenUpdate [DecidableEq ι] {dF b : Matrix ι ι ℝ}
    (hb : b.PosDef) (hdF : dF.det ≠ 0) :
    (cauchyGreenUpdate dF b).PosDef := by
  have hU : IsUnit dF := (isUnit_iff_isUnit_det dF).mpr (isUnit_iff_ne_zero.mpr hdF)
  rw [cauchyGreenUpdate_def, ← conjTranspose_eq_transpose_of_trivial]
  exact hb.mul_mul_conjTranspose_same (vecMul_injective_of_isUnit hU)

/-- Determinant scaling law for the incremental Cauchy–Green update:
$\det(\Delta F \, b \, \Delta F^T) = (\det \Delta F)^2 \det b$. -/
@[simp, grind =]
theorem det_cauchyGreenUpdate [DecidableEq ι] (dF b : Matrix ι ι ℝ) :
    (cauchyGreenUpdate dF b).det = dF.det ^ 2 * b.det := by
  rw [cauchyGreenUpdate_def, det_mul, det_mul, det_transpose]
  ring

/-- Multiplicative cocycle law for consecutive incremental deformation gradient updates:
`cauchyGreenUpdate dF₂ (cauchyGreenUpdate dF₁ b) = cauchyGreenUpdate (dF₂ * dF₁) b`. -/
theorem cauchyGreenUpdate_mul (dF₁ dF₂ b : Matrix ι ι ℝ) :
    cauchyGreenUpdate dF₂ (cauchyGreenUpdate dF₁ b) = cauchyGreenUpdate (dF₂ * dF₁) b := by
  simp only [cauchyGreenUpdate_def, transpose_mul, Matrix.mul_assoc]

/-- General left-multiplication transformation of the Cauchy–Green push-forward update:
`cauchyGreenUpdate (A * dF) b = A * cauchyGreenUpdate dF b * Aᵀ`. -/
theorem cauchyGreenUpdate_mul_left (A dF b : Matrix ι ι ℝ) :
    cauchyGreenUpdate (A * dF) b = A * cauchyGreenUpdate dF b * Aᵀ := by
  simp only [cauchyGreenUpdate_def, transpose_mul, Matrix.mul_assoc]

/-- Frame objectivity of the Cauchy–Green push-forward update under spatial orthogonal rotations
$Q \in O(\iota)$: `cauchyGreenUpdate (Q * dF) b = Q * cauchyGreenUpdate dF b * Qᵀ`. -/
theorem cauchyGreenUpdate_orthogonal_conj [DecidableEq ι] (Q : Matrix.orthogonalGroup ι ℝ)
    (dF b : Matrix ι ι ℝ) :
    cauchyGreenUpdate ((Q : Matrix ι ι ℝ) * dF) b =
      (Q : Matrix ι ι ℝ) * cauchyGreenUpdate dF b * (Q : Matrix ι ι ℝ)ᵀ :=
  cauchyGreenUpdate_mul_left (Q : Matrix ι ι ℝ) dF b

end LeftCauchyGreen

/-! ### 2. Elastic Logarithmic (Hencky) Strain Tensor via Continuous Functional Calculus -/

section HenckyStrain

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Elastic logarithmic (Hencky) strain tensor $\varepsilon^e = \frac{1}{2} \ln b^e$, defined via
Mathlib's continuous functional calculus `cfc Real.log`. -/
noncomputable def henckyStrain (b : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (1 / 2 : ℝ) • cfc Real.log b

/-- Definitional unfolding of `BSplineMPM.henckyStrain`. -/
theorem henckyStrain_def (b : Matrix ι ι ℝ) :
    henckyStrain b = (1 / 2 : ℝ) • cfc Real.log b := rfl

/-- The Hencky strain tensor is always Hermitian (self-adjoint). -/
theorem isHermitian_henckyStrain (b : Matrix ι ι ℝ) : (henckyStrain b).IsHermitian := by
  have hlog : IsSelfAdjoint (cfc Real.log b) := cfc_predicate Real.log b
  rw [henckyStrain_def]
  exact IsSelfAdjoint.smul (IsSelfAdjoint.of_nonneg (by positivity)) hlog

/-- The Hencky strain tensor is always symmetric. -/
theorem isSymm_henckyStrain (b : Matrix ι ι ℝ) : (henckyStrain b).IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp (isHermitian_henckyStrain b)

/-- The Hencky strain of the identity deformation tensor vanishes: $\frac{1}{2}\ln I = 0$. -/
@[simp, grind =]
theorem henckyStrain_one : henckyStrain (1 : Matrix ι ι ℝ) = 0 := by
  rw [henckyStrain_def, cfc_apply_one, Real.log_one, map_zero, smul_zero]

private lemma spectrum_pos_of_posDef {b : Matrix ι ι ℝ} (hb : b.PosDef) :
    ∀ x ∈ spectrum ℝ b, 0 < x := by
  intro x hx
  have hspec := hb.isHermitian.spectrum_real_eq_range_eigenvalues
  rw [hspec] at hx
  rcases hx with ⟨i, rfl⟩
  exact hb.eigenvalues_pos i

private lemma spectrum_ne_zero_of_posDef {b : Matrix ι ι ℝ} (hb : b.PosDef) :
    ∀ x ∈ spectrum ℝ b, x ≠ 0 :=
  fun x hx ↦ (spectrum_pos_of_posDef hb x hx).ne'

/-- Volumetric–deviatoric additive split of Hencky strain under positive scalar scaling:
for $c > 0$ and positive definite $b$,
$\frac{1}{2}\ln(c b) = \frac{\ln c}{2} I + \frac{1}{2}\ln b$. -/
theorem henckyStrain_smul {b : Matrix ι ι ℝ} (hb : b.PosDef) {c : ℝ} (hc : 0 < c) :
    henckyStrain (c • b) = (Real.log c / 2) • (1 : Matrix ι ι ℝ) + henckyStrain b := by
  have hlog_smul : cfc Real.log (c • b) = algebraMap ℝ (Matrix ι ι ℝ) (Real.log c) +
      cfc Real.log b := by
    have hcont_log : ContinuousOn Real.log (spectrum ℝ b) :=
      Real.continuousOn_log.mono fun x hx ↦ spectrum_ne_zero_of_posDef hb x hx
    have hcont_mul : ContinuousOn Real.log ((c • ·) '' spectrum ℝ b) := by
      refine Real.continuousOn_log.mono ?_
      rintro y ⟨x, hx, rfl⟩
      exact mul_ne_zero hc.ne' (spectrum_ne_zero_of_posDef hb x hx)
    have hself : IsSelfAdjoint b := hb.isHermitian
    rw [← cfc_smul_id (R := ℝ) c b hself,
      ← cfc_comp' Real.log (c • ·) b hcont_mul (by fun_prop) hself]
    calc cfc (Real.log ∘ (c • ·)) b
        = cfc (fun z : ℝ ↦ Real.log c + Real.log z) b :=
          cfc_congr fun z hz ↦ by
            simp only [Function.comp_apply, smul_eq_mul]
            exact Real.log_mul hc.ne' (spectrum_ne_zero_of_posDef hb z hz)
      _ = algebraMap ℝ (Matrix ι ι ℝ) (Real.log c) + cfc Real.log b :=
          cfc_const_add (Real.log c) Real.log b hcont_log hself
  rw [henckyStrain_def, henckyStrain_def, hlog_smul, smul_add, Algebra.algebraMap_eq_smul_one,
    smul_smul]
  congr 2
  ring

/-- Trace of the Hencky strain tensor equals half the log-determinant:
$\mathrm{tr}(\varepsilon^e) = \frac{1}{2} \ln \det b^e$ for positive definite $b^e$. -/
theorem trace_henckyStrain {b : Matrix ι ι ℝ} (hb : b.PosDef) :
    (henckyStrain b).trace = (1 / 2 : ℝ) * Real.log b.det := by
  have hH : b.IsHermitian := hb.isHermitian
  rw [henckyStrain_def, trace_smul, smul_eq_mul, hH.cfc_eq Real.log]
  simp only [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  rw [trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul, trace_diagonal]
  simp only [Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq]
  rw [hH.det_eq_prod_eigenvalues]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [Real.log_prod fun i _ ↦ (hb.eigenvalues_pos i).ne']

/-- Volumetric Hencky strain identity for $b^e = F F^T$:
$\mathrm{tr}\!\left(\frac{1}{2}\ln(F F^T)\right) = \ln \det F$ whenever $\det F > 0$. -/
theorem trace_henckyStrain_leftCauchyGreen {F : Matrix ι ι ℝ} (hF : 0 < F.det) :
    (henckyStrain (leftCauchyGreen F)).trace = Real.log F.det := by
  rw [trace_henckyStrain (posDef_leftCauchyGreen hF.ne'), det_leftCauchyGreen,
    Real.log_pow]
  push_cast
  ring

/-- Frame objectivity of the Hencky strain tensor under orthogonal conjugation $Q \in O(\iota)$:
$\varepsilon^e(Q b Q^T) = Q \, \varepsilon^e(b) \, Q^T$ for positive definite $b$. -/
theorem henckyStrain_orthogonal_conj {b Q : Matrix ι ι ℝ} (hb : b.PosDef)
    (hQ : Q ∈ Matrix.orthogonalGroup ι ℝ) :
    henckyStrain (Q * b * Qᵀ) = Q * henckyStrain b * Qᵀ := by
  let U : unitary (Matrix ι ι ℝ) := ⟨Q, hQ⟩
  let φ : Matrix ι ι ℝ ≃⋆ₐ[ℝ] Matrix ι ι ℝ := Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ) U
  have hφ_apply : ∀ A : Matrix ι ι ℝ, φ A = Q * A * Qᵀ := fun A ↦ by
    simp [φ, U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose]
  have hcont_log : ContinuousOn Real.log (spectrum ℝ b) :=
    Real.continuousOn_log.mono fun x hx ↦ spectrum_ne_zero_of_posDef hb x hx
  have hcont_φ : Continuous φ := by
    have hfun : (φ : Matrix ι ι ℝ → Matrix ι ι ℝ) = fun A ↦ Q * A * Qᵀ := funext hφ_apply
    rw [hfun]
    fun_prop
  have hself_b : IsSelfAdjoint b := hb.isHermitian
  have hself_φb : IsSelfAdjoint (φ b) := hself_b.map φ
  have hcfc : φ (cfc Real.log b) = cfc Real.log (φ b) :=
    StarAlgHomClass.map_cfc φ Real.log b hcont_log hcont_φ hself_b hself_φb
  rw [henckyStrain_def, henckyStrain_def, ← hφ_apply b, ← hcfc, hφ_apply, Matrix.mul_smul,
    Matrix.smul_mul]

/-- Explicit evaluation of `henckyStrain` on a positive diagonal matrix:
$\varepsilon^e(\mathrm{diag}(d)) = \mathrm{diag}\!\left(\frac{1}{2}\ln d_i\right)$. -/
theorem henckyStrain_diagonal {d : ι → ℝ} (hd : ∀ i, 0 < d i) :
    henckyStrain (Matrix.diagonal d) = Matrix.diagonal (fun i ↦ (1 / 2 : ℝ) * Real.log (d i)) := by
  have hpos : (Matrix.diagonal d).PosDef := Matrix.PosDef.diagonal hd
  have hself : IsSelfAdjoint (Matrix.diagonal d) := hpos.isHermitian
  have hd_mem : ∀ i : ι, d i ∈ spectrum ℝ (Matrix.diagonal d) := fun i ↦ by
    rw [spectrum_diagonal]
    exact ⟨i, rfl⟩
  have hcont_log : ContinuousOn Real.log (spectrum ℝ (Matrix.diagonal d)) := by
    rw [spectrum_diagonal]
    refine Real.continuousOn_log.mono ?_
    rintro _ ⟨i, rfl⟩
    exact (hd i).ne'
  let diagHom : C(spectrum ℝ (Matrix.diagonal d), ℝ) →⋆ₐ[ℝ] Matrix ι ι ℝ :=
    { toFun := fun g ↦ Matrix.diagonal fun i ↦ g ⟨d i, hd_mem i⟩
      map_one' := by simp [Matrix.diagonal_one]
      map_mul' := fun f g ↦ by simp [Matrix.diagonal_mul_diagonal]
      map_zero' := by simp
      map_add' := fun f g ↦
        (Matrix.diagonal_add (fun i ↦ f ⟨d i, hd_mem i⟩) (fun i ↦ g ⟨d i, hd_mem i⟩)).symm
      commutes' := fun r ↦ by
        ext i j
        by_cases h : i = j
        · subst h; simp [Algebra.algebraMap_eq_smul_one]
        · simp [Algebra.algebraMap_eq_smul_one, Matrix.diagonal_apply_ne _ h,
            Matrix.one_apply_ne h]
      map_star' := fun f ↦ by
        simp only [star_trivial, star_eq_conjTranspose, Matrix.diagonal_conjTranspose] }
  have hcont_diagHom : Continuous diagHom := by
    refine continuous_matrix fun i j ↦ ?_
    change Continuous fun g : C(spectrum ℝ (Matrix.diagonal d), ℝ) ↦
      Matrix.diagonal (fun k ↦ g ⟨d k, hd_mem k⟩) i j
    by_cases h : i = j
    · subst h
      simpa [Matrix.diagonal_apply_eq] using
        continuous_eval_const (⟨d i, hd_mem i⟩ : spectrum ℝ (Matrix.diagonal d))
    · simpa [Matrix.diagonal_apply_ne _ h] using continuous_const
  have hhom_eq : cfcHom hself = diagHom :=
    cfcHom_eq_of_continuous_of_map_id hself diagHom hcont_diagHom rfl
  have hlog_eq : cfc Real.log (Matrix.diagonal d) = Matrix.diagonal (fun i ↦ Real.log (d i)) := by
    rw [cfc_apply Real.log (Matrix.diagonal d) hself hcont_log, hhom_eq]; rfl
  rw [henckyStrain_def, hlog_eq]
  ext i j
  by_cases h : i = j
  · subst h; simp
  · simp [Matrix.diagonal_apply_ne _ h]

/-- Exact exponential inversion of the Hencky strain tensor:
$\exp(2 \varepsilon^e) = b^e$ for every positive definite $b^e$. -/
theorem cfc_exp_two_smul_henckyStrain {b : Matrix ι ι ℝ} (hb : b.PosDef) :
    cfc Real.exp ((2 : ℝ) • henckyStrain b) = b := by
  have htwo : (2 : ℝ) • henckyStrain b = cfc Real.log b := by
    rw [henckyStrain_def, smul_smul]
    norm_num
  have hself : IsSelfAdjoint b := hb.isHermitian
  have hcont_log : ContinuousOn Real.log (spectrum ℝ b) :=
    Real.continuousOn_log.mono fun x hx ↦ spectrum_ne_zero_of_posDef hb x hx
  rw [htwo, ← cfc_comp' Real.exp Real.log b (by fun_prop) hcont_log hself]
  calc cfc (Real.exp ∘ Real.log) b
      = cfc (id : ℝ → ℝ) b :=
        cfc_congr fun x hx ↦ Real.exp_log (spectrum_pos_of_posDef hb x hx)
    _ = b := cfc_id ℝ b hself

end HenckyStrain

/-! ### 3. Kirchhoff Stress, Voigt Consistent Tangents, Volumetric Locking, and Cauchy Stress -/

section KirchhoffAndVoigt

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Isotropic linear elastic Kirchhoff stress tensor $\tau = D^e \varepsilon^e =
2\mu_s \varepsilon^e + \lambda (\mathrm{tr}\,\varepsilon^e) I$ in terms of Young's modulus $E$ and
Poisson's ratio $\nu$, reusing `Elasticity.hookeStress`. -/
noncomputable def kirchhoffStress (E ν : ℝ) (ε : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Elasticity.hookeStress (Elasticity.lameFirstParam E ν) (Elasticity.shearModulus E ν) ε

/-- Definitional unfolding of `BSplineMPM.kirchhoffStress`. -/
theorem kirchhoffStress_def (E ν : ℝ) (ε : Matrix ι ι ℝ) :
    kirchhoffStress E ν ε =
      Elasticity.hookeStress (Elasticity.lameFirstParam E ν) (Elasticity.shearModulus E ν) ε := rfl

@[simp, grind =]
theorem kirchhoffStress_apply (E ν : ℝ) (ε : Matrix ι ι ℝ) (i j : ι) :
    kirchhoffStress E ν ε i j =
      2 * Elasticity.shearModulus E ν * ε i j +
        Elasticity.lameFirstParam E ν * ε.trace * (1 : Matrix ι ι ℝ) i j := rfl

/-- The Kirchhoff stress tensor is symmetric whenever the elastic strain $\varepsilon$ is
symmetric. -/
theorem isSymm_kirchhoffStress {E ν : ℝ} {ε : Matrix ι ι ℝ} (hε : ε.IsSymm) :
    (kirchhoffStress E ν ε).IsSymm :=
  Elasticity.isSymm_hookeStress hε

/-- Frame objectivity of isotropic linear elastic Kirchhoff stress under $Q \in O(\iota)$:
$\tau(Q \varepsilon Q^T) = Q \, \tau(\varepsilon) \, Q^T$. -/
theorem kirchhoffStress_orthogonal_conj {Q : Matrix ι ι ℝ} (hQ : Q ∈ Matrix.orthogonalGroup ι ℝ)
    (E ν : ℝ) (ε : Matrix ι ι ℝ) :
    kirchhoffStress E ν (Q * ε * Qᵀ) = Q * kirchhoffStress E ν ε * Qᵀ := by
  have hQQ : Q * Qᵀ = 1 := by
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      (mem_unitaryGroup_iff.mp hQ)
  have hQQ' : Qᵀ * Q = 1 := by
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      (mem_unitaryGroup_iff'.mp hQ)
  have htr : (Q * ε * Qᵀ).trace = ε.trace := by
    rw [trace_mul_cycle, hQQ', Matrix.one_mul]
  rw [kirchhoffStress_def, kirchhoffStress_def, Elasticity.hookeStress_def,
    Elasticity.hookeStress_def, htr, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, hQQ]

/-- Explicit evaluation of isotropic linear elastic Kirchhoff stress on a diagonal strain matrix:
$\tau(\mathrm{diag}(d)) = \mathrm{diag}\!\left(2\mu_s d_i + \lambda \sum_j d_j\right)$. -/
theorem kirchhoffStress_diagonal (E ν : ℝ) (d : ι → ℝ) :
    kirchhoffStress E ν (Matrix.diagonal d) =
      Matrix.diagonal fun i ↦
        2 * Elasticity.shearModulus E ν * d i + Elasticity.lameFirstParam E ν * ∑ j : ι, d j := by
  ext i j
  by_cases h : i = j
  · subst h
    simp [kirchhoffStress_apply, Matrix.trace_diagonal]
  · simp [kirchhoffStress_apply, Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]

/-- Engineering-shear 3D Voigt strain vector
$(\varepsilon_{00}, \varepsilon_{11}, \varepsilon_{22}, 2\varepsilon_{12}, 2\varepsilon_{02},
2\varepsilon_{01})$ matching `Elasticity.voigtVec` index ordering. -/
def voigtStrainVec3D (ε : Matrix (Fin 3) (Fin 3) ℝ) : Fin 6 → ℝ :=
  ![ε 0 0, ε 1 1, ε 2 2, 2 * ε 1 2, 2 * ε 0 2, 2 * ε 0 1]

/-- Definitional unfolding of `BSplineMPM.voigtStrainVec3D`. -/
theorem voigtStrainVec3D_def (ε : Matrix (Fin 3) (Fin 3) ℝ) :
    voigtStrainVec3D ε = ![ε 0 0, ε 1 1, ε 2 2, 2 * ε 1 2, 2 * ε 0 2, 2 * ε 0 1] := rfl

@[simp, grind =]
theorem voigtStrainVec3D_zero (ε : Matrix (Fin 3) (Fin 3) ℝ) : voigtStrainVec3D ε 0 = ε 0 0 := rfl
@[simp, grind =]
theorem voigtStrainVec3D_one (ε : Matrix (Fin 3) (Fin 3) ℝ) : voigtStrainVec3D ε 1 = ε 1 1 := rfl
@[simp, grind =]
theorem voigtStrainVec3D_two (ε : Matrix (Fin 3) (Fin 3) ℝ) : voigtStrainVec3D ε 2 = ε 2 2 := rfl
@[simp, grind =]
theorem voigtStrainVec3D_three (ε : Matrix (Fin 3) (Fin 3) ℝ) :
    voigtStrainVec3D ε 3 = 2 * ε 1 2 := rfl
@[simp, grind =]
theorem voigtStrainVec3D_four (ε : Matrix (Fin 3) (Fin 3) ℝ) :
    voigtStrainVec3D ε 4 = 2 * ε 0 2 := rfl
@[simp, grind =]
theorem voigtStrainVec3D_five (ε : Matrix (Fin 3) (Fin 3) ℝ) :
    voigtStrainVec3D ε 5 = 2 * ε 0 1 := rfl

/-- Engineering-shear 2D plane-strain Voigt strain vector
$(\varepsilon_{00}, \varepsilon_{11}, 2\varepsilon_{01})$. -/
def voigtStrainVec2D (ε : Matrix (Fin 2) (Fin 2) ℝ) : Fin 3 → ℝ :=
  ![ε 0 0, ε 1 1, 2 * ε 0 1]

/-- Definitional unfolding of `BSplineMPM.voigtStrainVec2D`. -/
theorem voigtStrainVec2D_def (ε : Matrix (Fin 2) (Fin 2) ℝ) :
    voigtStrainVec2D ε = ![ε 0 0, ε 1 1, 2 * ε 0 1] := rfl

@[simp, grind =]
theorem voigtStrainVec2D_zero (ε : Matrix (Fin 2) (Fin 2) ℝ) : voigtStrainVec2D ε 0 = ε 0 0 := rfl
@[simp, grind =]
theorem voigtStrainVec2D_one (ε : Matrix (Fin 2) (Fin 2) ℝ) : voigtStrainVec2D ε 1 = ε 1 1 := rfl
@[simp, grind =]
theorem voigtStrainVec2D_two (ε : Matrix (Fin 2) (Fin 2) ℝ) :
    voigtStrainVec2D ε 2 = 2 * ε 0 1 := rfl

/-- 2D Voigt stress vector $(\tau_{00}, \tau_{11}, \tau_{01})$ of a `2 × 2` stress matrix. -/
def voigtStressVec2D (τ : Matrix (Fin 2) (Fin 2) ℝ) : Fin 3 → ℝ :=
  ![τ 0 0, τ 1 1, τ 0 1]

/-- Definitional unfolding of `BSplineMPM.voigtStressVec2D`. -/
theorem voigtStressVec2D_def (τ : Matrix (Fin 2) (Fin 2) ℝ) :
    voigtStressVec2D τ = ![τ 0 0, τ 1 1, τ 0 1] := rfl

@[simp, grind =]
theorem voigtStressVec2D_zero (τ : Matrix (Fin 2) (Fin 2) ℝ) : voigtStressVec2D τ 0 = τ 0 0 := rfl
@[simp, grind =]
theorem voigtStressVec2D_one (τ : Matrix (Fin 2) (Fin 2) ℝ) : voigtStressVec2D τ 1 = τ 1 1 := rfl
@[simp, grind =]
theorem voigtStressVec2D_two (τ : Matrix (Fin 2) (Fin 2) ℝ) : voigtStressVec2D τ 2 = τ 0 1 := rfl

/-- The `3 × 3` isotropic normal stiffness block with diagonal $\lambda + 2\mu_s$ and off-diagonal
$\lambda$. -/
noncomputable def isotropicNormalBlock (E ν : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = j then Elasticity.lameFirstParam E ν + 2 * Elasticity.shearModulus E ν
    else Elasticity.lameFirstParam E ν

/-- Definitional unfolding of `BSplineMPM.isotropicNormalBlock`. -/
theorem isotropicNormalBlock_def (E ν : ℝ) :
    isotropicNormalBlock E ν =
      Matrix.of fun i j ↦
        if i = j then Elasticity.lameFirstParam E ν + 2 * Elasticity.shearModulus E ν
        else Elasticity.lameFirstParam E ν := rfl

/-- 3D isotropic linear elastic consistent tangent matrix $D^e \in \mathbb{R}^{6 \times 6}$ in Voigt
notation, built as a block-diagonal `Elasticity.orthotropicBlockMatrix` with normal block
$\lambda \mathbf{1}\mathbf{1}^T + 2\mu_s I_3$ and shear diagonal $(\mu_s, \mu_s, \mu_s)$. -/
noncomputable def isotropicVoigtTangent (E ν : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Elasticity.orthotropicBlockMatrix (isotropicNormalBlock E ν)
    (Elasticity.shearModulus E ν) (Elasticity.shearModulus E ν) (Elasticity.shearModulus E ν)

/-- Definitional unfolding of `BSplineMPM.isotropicVoigtTangent`. -/
theorem isotropicVoigtTangent_def (E ν : ℝ) :
    isotropicVoigtTangent E ν =
      Elasticity.orthotropicBlockMatrix (isotropicNormalBlock E ν)
        (Elasticity.shearModulus E ν) (Elasticity.shearModulus E ν)
        (Elasticity.shearModulus E ν) := rfl

/-- 2D plane-strain isotropic linear elastic consistent tangent matrix
$D^e_{\mathrm{2D}} \in \mathbb{R}^{3 \times 3}$ in Voigt notation with entries
$\mathrm{diag}(\lambda + 2\mu_s, \lambda + 2\mu_s, \mu_s)$ and normal coupling $\lambda$. -/
noncomputable def planeStrainVoigtTangent (E ν : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let lam := Elasticity.lameFirstParam E ν
  let mu := Elasticity.shearModulus E ν
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => lam + 2 * mu | 0, 1 => lam          | 0, 2 => 0
    | 1, 0 => lam          | 1, 1 => lam + 2 * mu | 1, 2 => 0
    | 2, 0 => 0            | 2, 1 => 0            | 2, 2 => mu

/-- Definitional unfolding of `BSplineMPM.planeStrainVoigtTangent`. -/
theorem planeStrainVoigtTangent_def (E ν : ℝ) :
    planeStrainVoigtTangent E ν =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => Elasticity.lameFirstParam E ν + 2 * Elasticity.shearModulus E ν
        | 0, 1 => Elasticity.lameFirstParam E ν
        | 0, 2 => 0
        | 1, 0 => Elasticity.lameFirstParam E ν
        | 1, 1 => Elasticity.lameFirstParam E ν + 2 * Elasticity.shearModulus E ν
        | 1, 2 => 0
        | 2, 0 => 0
        | 2, 1 => 0
        | 2, 2 => Elasticity.shearModulus E ν := rfl

/-- Exact 3D Voigt equivalence: multiplying `isotropicVoigtTangent E ν` by the engineering-shear
Voigt strain vector recovers `Elasticity.voigtVec (kirchhoffStress E ν ε)`. -/
theorem isotropicVoigtTangent_mulVec_voigtStrainVec3D (E ν : ℝ)
    (ε : Matrix (Fin 3) (Fin 3) ℝ) :
    isotropicVoigtTangent E ν *ᵥ voigtStrainVec3D ε =
      Elasticity.voigtVec (kirchhoffStress E ν ε) := by
  have htr : ε.trace = ε 0 0 + ε 1 1 + ε 2 2 := by
    simp [Matrix.trace, Fin.sum_univ_three]
  ext k
  fin_cases k <;>
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_six, isotropicVoigtTangent_def,
      isotropicNormalBlock_def, Elasticity.orthotropicBlockMatrix_def, Matrix.of_apply,
      voigtStrainVec3D_zero, voigtStrainVec3D_one, voigtStrainVec3D_two, voigtStrainVec3D_three,
      voigtStrainVec3D_four, voigtStrainVec3D_five, Elasticity.voigtVec_apply,
      kirchhoffStress_apply, htr, Matrix.one_apply, Fin.isValue]
    norm_num; ring

/-- Exact 2D plane-strain Voigt equivalence: multiplying `planeStrainVoigtTangent E ν` by
`voigtStrainVec2D ε` recovers `voigtStressVec2D (kirchhoffStress E ν ε)`. -/
theorem planeStrainVoigtTangent_mulVec_voigtStrainVec2D (E ν : ℝ)
    (ε : Matrix (Fin 2) (Fin 2) ℝ) :
    planeStrainVoigtTangent E ν *ᵥ voigtStrainVec2D ε =
      voigtStressVec2D (kirchhoffStress E ν ε) := by
  have htr : ε.trace = ε 0 0 + ε 1 1 := by
    simp [Matrix.trace, Fin.sum_univ_two]
  ext k
  fin_cases k <;>
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, planeStrainVoigtTangent_def,
      Matrix.of_apply, voigtStrainVec2D_zero, voigtStrainVec2D_one, voigtStrainVec2D_two,
      voigtStressVec2D_def, kirchhoffStress_apply, htr, Matrix.one_apply, Fin.isValue]
    norm_num; ring

private lemma isSymm_isotropicNormalBlock (E ν : ℝ) : (isotropicNormalBlock E ν).IsSymm := by
  ext i j
  simp only [isotropicNormalBlock_def, transpose_apply, Matrix.of_apply]
  by_cases h : i = j
  · subst h; rfl
  · simp [h, Ne.symm h]

/-- The 3D isotropic Voigt tangent matrix is symmetric. -/
theorem isSymm_isotropicVoigtTangent (E ν : ℝ) : (isotropicVoigtTangent E ν).IsSymm := by
  rw [isotropicVoigtTangent_def, Elasticity.orthotropicBlockMatrix_isSymm_iff]
  exact isSymm_isotropicNormalBlock E ν

/-- The 2D plane-strain isotropic Voigt tangent matrix is symmetric. -/
theorem isSymm_planeStrainVoigtTangent (E ν : ℝ) : (planeStrainVoigtTangent E ν).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private lemma lame_plus_two_mu_eq {E ν : ℝ} (h1 : 1 + ν ≠ 0) (h2 : 1 - 2 * ν ≠ 0) :
    Elasticity.lameFirstParam E ν + 2 * Elasticity.shearModulus E ν =
      E * (1 - ν) / ((1 + ν) * (1 - 2 * ν)) := by
  rw [Elasticity.lameFirstParam_def, Elasticity.two_mul_shearModulus_eq]
  have h12 : (1 + ν) * (1 - 2 * ν) ≠ 0 := mul_ne_zero h1 h2
  rw [div_add_div _ _ h12 h1, div_eq_div_iff (mul_ne_zero h12 h1) h12]
  ring

private lemma three_lame_plus_two_mu_eq {E ν : ℝ} (h1 : 1 + ν ≠ 0) (h2 : 1 - 2 * ν ≠ 0) :
    3 * Elasticity.lameFirstParam E ν + 2 * Elasticity.shearModulus E ν = E / (1 - 2 * ν) := by
  rw [Elasticity.lameFirstParam_def, Elasticity.two_mul_shearModulus_eq, mul_div_assoc']
  have h12 : (1 + ν) * (1 - 2 * ν) ≠ 0 := mul_ne_zero h1 h2
  rw [div_add_div _ _ h12 h1, div_eq_div_iff (mul_ne_zero h12 h1) h2]
  ring

private lemma two_lame_plus_two_mu_eq {E ν : ℝ} (h1 : 1 + ν ≠ 0) (h2 : 1 - 2 * ν ≠ 0) :
    2 * Elasticity.lameFirstParam E ν + 2 * Elasticity.shearModulus E ν =
      E / ((1 + ν) * (1 - 2 * ν)) := by
  rw [Elasticity.lameFirstParam_def, Elasticity.two_mul_shearModulus_eq, mul_div_assoc']
  have h12 : (1 + ν) * (1 - 2 * ν) ≠ 0 := mul_ne_zero h1 h2
  rw [div_add_div _ _ h12 h1, div_eq_div_iff (mul_ne_zero h12 h1) h12]
  ring

/-- The 3D isotropic Voigt consistent tangent matrix is positive definite for $E > 0$ and
$-1 < \nu < 1/2$. -/
theorem posDef_isotropicVoigtTangent {E ν : ℝ} (hE : 0 < E) (hν₀ : -1 < ν) (hν₁ : ν < 1 / 2) :
    (isotropicVoigtTangent E ν).PosDef := by
  have h1 : 0 < 1 + ν := by linarith
  have h2 : 0 < 1 - 2 * ν := by linarith
  have hmu : 0 < Elasticity.shearModulus E ν := Elasticity.shearModulus_pos hE hν₀
  have hdiag : 0 < Elasticity.lameFirstParam E ν + 2 * Elasticity.shearModulus E ν := by
    rw [lame_plus_two_mu_eq h1.ne' h2.ne']
    exact div_pos (mul_pos hE (by linarith)) (mul_pos h1 h2)
  have h2sum : 0 < 2 * Elasticity.lameFirstParam E ν + 2 * Elasticity.shearModulus E ν := by
    rw [two_lame_plus_two_mu_eq h1.ne' h2.ne']
    exact div_pos hE (mul_pos h1 h2)
  have h3sum : 0 < 3 * Elasticity.lameFirstParam E ν + 2 * Elasticity.shearModulus E ν := by
    rw [three_lame_plus_two_mu_eq h1.ne' h2.ne']
    exact div_pos hE h2
  rw [isotropicVoigtTangent_def, Elasticity.posDef_orthotropicBlockMatrix_iff]
  refine ⟨?_, hmu, hmu, hmu⟩
  rw [Elasticity.posDef_iff_isSylvesterPosDef3, Elasticity.isSylvesterPosDef3_iff]
  refine ⟨isSymm_isotropicNormalBlock E ν, ?_, ?_, ?_⟩
  · simpa [isotropicNormalBlock_def] using hdiag
  · have hminor :
        isotropicNormalBlock E ν 0 0 * isotropicNormalBlock E ν 1 1 -
          isotropicNormalBlock E ν 0 1 * isotropicNormalBlock E ν 1 0 =
        2 * Elasticity.shearModulus E ν *
          (2 * Elasticity.lameFirstParam E ν + 2 * Elasticity.shearModulus E ν) := by
      simp only [isotropicNormalBlock_def, Matrix.of_apply, Fin.isValue]
      norm_num
      ring
    rw [hminor]
    positivity
  · have hdet :
        (isotropicNormalBlock E ν).det =
          (2 * Elasticity.shearModulus E ν) ^ 2 *
            (3 * Elasticity.lameFirstParam E ν + 2 * Elasticity.shearModulus E ν) := by
      rw [Matrix.det_fin_three]
      simp only [isotropicNormalBlock_def, Matrix.of_apply, Fin.isValue]
      norm_num
      ring
    rw [hdet]
    positivity

/-- The 2D plane-strain isotropic Voigt consistent tangent matrix is positive definite for
$E > 0$ and $-1 < \nu < 1/2$. -/
theorem posDef_planeStrainVoigtTangent {E ν : ℝ} (hE : 0 < E) (hν₀ : -1 < ν) (hν₁ : ν < 1 / 2) :
    (planeStrainVoigtTangent E ν).PosDef := by
  have h1 : 0 < 1 + ν := by linarith
  have h2 : 0 < 1 - 2 * ν := by linarith
  have hmu : 0 < Elasticity.shearModulus E ν := Elasticity.shearModulus_pos hE hν₀
  have hdiag : 0 < Elasticity.lameFirstParam E ν + 2 * Elasticity.shearModulus E ν := by
    rw [lame_plus_two_mu_eq h1.ne' h2.ne']
    exact div_pos (mul_pos hE (by linarith)) (mul_pos h1 h2)
  have h2sum : 0 < 2 * Elasticity.lameFirstParam E ν + 2 * Elasticity.shearModulus E ν := by
    rw [two_lame_plus_two_mu_eq h1.ne' h2.ne']
    exact div_pos hE (mul_pos h1 h2)
  rw [Elasticity.posDef_iff_isSylvesterPosDef3, Elasticity.isSylvesterPosDef3_iff]
  refine ⟨isSymm_planeStrainVoigtTangent E ν, ?_, ?_, ?_⟩
  · simpa [planeStrainVoigtTangent_def] using hdiag
  · have hminor :
        planeStrainVoigtTangent E ν 0 0 * planeStrainVoigtTangent E ν 1 1 -
          planeStrainVoigtTangent E ν 0 1 * planeStrainVoigtTangent E ν 1 0 =
        2 * Elasticity.shearModulus E ν *
          (2 * Elasticity.lameFirstParam E ν + 2 * Elasticity.shearModulus E ν) := by
      simp only [planeStrainVoigtTangent_def, Matrix.of_apply]
      ring
    rw [hminor]
    positivity
  · have hdet :
        (planeStrainVoigtTangent E ν).det =
          Elasticity.shearModulus E ν * (2 * Elasticity.shearModulus E ν) *
            (2 * Elasticity.lameFirstParam E ν + 2 * Elasticity.shearModulus E ν) := by
      rw [Matrix.det_fin_three]
      simp only [planeStrainVoigtTangent_def, Matrix.of_apply]
      ring
    rw [hdet]
    positivity

/-- Volumetric locking divergence: for any $E > 0$, the Lamé first parameter
$\lambda(E, \nu) = E \nu / ((1 + \nu)(1 - 2\nu))$ diverges to $+\infty$ as $\nu \to (1/2)^-$. -/
theorem tendsto_lameFirstParam_atTop {E : ℝ} (hE : 0 < E) :
    Tendsto (fun ν : ℝ ↦ Elasticity.lameFirstParam E ν) (𝓝[<] (1 / 2 : ℝ)) atTop := by
  have hnum : Tendsto (fun ν : ℝ ↦ E * ν / (1 + ν)) (𝓝[<] (1 / 2 : ℝ)) (𝓝 (E / 3)) := by
    have hcont : ContinuousAt (fun ν : ℝ ↦ E * ν / (1 + ν)) (1 / 2 : ℝ) := by
      refine ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
    have hval : E * (1 / 2 : ℝ) / (1 + (1 / 2 : ℝ)) = E / 3 := by ring
    exact hval ▸ hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hden : Tendsto (fun ν : ℝ ↦ 1 - 2 * ν) (𝓝[<] (1 / 2 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : ContinuousAt (fun ν : ℝ ↦ 1 - 2 * ν) (1 / 2 : ℝ) := by fun_prop
      have hval : (1 : ℝ) - 2 * (1 / 2 : ℝ) = 0 := by norm_num
      exact hval ▸ hcont.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ν hν
      change 0 < 1 - 2 * ν
      linarith [Set.mem_Iio.mp hν]
  have hinv : Tendsto (fun ν : ℝ ↦ (1 - 2 * ν)⁻¹) (𝓝[<] (1 / 2 : ℝ)) atTop :=
    tendsto_inv_nhdsGT_zero.comp hden
  have hprod := Filter.Tendsto.pos_mul_atTop (div_pos hE (by norm_num : (0 : ℝ) < 3)) hnum hinv
  refine hprod.congr fun ν ↦ ?_
  rw [Elasticity.lameFirstParam_def, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  ring

/-- Regular shear limit in the incompressible limit:
$\mu_s(E, \nu) \to E / 3$ as $\nu \to (1/2)^-$. -/
theorem tendsto_shearModulus_half (E : ℝ) :
    Tendsto (fun ν : ℝ ↦ Elasticity.shearModulus E ν) (𝓝[<] (1 / 2 : ℝ)) (𝓝 (E / 3)) := by
  have hcont : ContinuousAt (fun ν : ℝ ↦ E / (2 * (1 + ν))) (1 / 2 : ℝ) :=
    ContinuousAt.div continuousAt_const (by fun_prop) (by norm_num)
  have hval : E / (2 * (1 + (1 / 2 : ℝ))) = E / 3 := by ring
  simpa only [Elasticity.shearModulus_def, hval] using hcont.tendsto.mono_left nhdsWithin_le_nhds

end KirchhoffAndVoigt

section CauchyStress

variable {ι : Type*}

/-- Cauchy stress tensor recovered from Kirchhoff stress $\tau$ and Jacobian $J = \det F$:
$\sigma = J^{-1} \tau$. -/
noncomputable def cauchyStress (τ : Matrix ι ι ℝ) (J : ℝ) : Matrix ι ι ℝ := J⁻¹ • τ

/-- Definitional unfolding of `BSplineMPM.cauchyStress`. -/
theorem cauchyStress_def (τ : Matrix ι ι ℝ) (J : ℝ) : cauchyStress τ J = J⁻¹ • τ := rfl

@[simp, grind =]
theorem cauchyStress_apply (τ : Matrix ι ι ℝ) (J : ℝ) (i j : ι) :
    cauchyStress τ J i j = J⁻¹ * τ i j := rfl

/-- Cauchy stress recovery preserves symmetry. -/
theorem isSymm_cauchyStress {τ : Matrix ι ι ℝ} (hτ : τ.IsSymm) (J : ℝ) :
    (cauchyStress τ J).IsSymm :=
  hτ.smul J⁻¹

/-- Exact Kirchhoff stress recovery $J \sigma = \tau$ whenever $J \ne 0$. -/
theorem smul_cauchyStress_eq_kirchhoff {J : ℝ} (hJ : J ≠ 0) (τ : Matrix ι ι ℝ) :
    J • cauchyStress τ J = τ := by
  rw [cauchyStress_def, smul_smul, mul_inv_cancel₀ hJ, one_smul]

/-- Frame objectivity of Cauchy stress recovery under $Q \in O(\iota)$:
$\sigma(Q \tau Q^T, J) = Q \, \sigma(\tau, J) \, Q^T$. -/
theorem cauchyStress_orthogonal_conj [Fintype ι] [DecidableEq ι]
    (Q : Matrix.orthogonalGroup ι ℝ) (τ : Matrix ι ι ℝ) (J : ℝ) :
    cauchyStress ((Q : Matrix ι ι ℝ) * τ * (Q : Matrix ι ι ℝ)ᵀ) J =
      (Q : Matrix ι ι ℝ) * cauchyStress τ J * (Q : Matrix ι ι ℝ)ᵀ := by
  rw [cauchyStress_def, cauchyStress_def, Matrix.mul_smul, Matrix.smul_mul]

/-- End-to-end frame objectivity of the isotropic linear elastic Cauchy stress recovery
$\sigma(\tau(Q \varepsilon Q^T), J) = Q \, \sigma(\tau(\varepsilon), J) \, Q^T$ for
$Q \in O(\iota)$. -/
theorem cauchyStress_kirchhoffStress_orthogonal_conj [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℝ} (hQ : Q ∈ Matrix.orthogonalGroup ι ℝ) (E ν J : ℝ)
    (ε : Matrix ι ι ℝ) :
    cauchyStress (kirchhoffStress E ν (Q * ε * Qᵀ)) J =
      Q * cauchyStress (kirchhoffStress E ν ε) J * Qᵀ := by
  rw [kirchhoffStress_orthogonal_conj hQ, cauchyStress_def, cauchyStress_def,
    Matrix.mul_smul, Matrix.smul_mul]

/-- Under isochoric deformation ($J = 1$), Cauchy stress coincides with Kirchhoff stress. -/
@[simp, grind =]
theorem cauchyStress_eq_kirchhoff_of_isochoric (τ : Matrix ι ι ℝ) :
    cauchyStress τ 1 = τ := by
  rw [cauchyStress_def, inv_one, one_smul]

end CauchyStress

/-! ### 4. Mohr–Coulomb and Tresca Yield Criteria and Non-Degenerate Witnesses -/

section YieldCriteria

/-- Mohr–Coulomb yield function in terms of cohesion $c$, friction angle $\phi$, and major/minor
principal stresses $(\sigma_1, \sigma_3)$ (tension-positive convention):
$\Phi_{\mathrm{MC}}(\sigma_1, \sigma_3) = (\sigma_1 - \sigma_3) + (\sigma_1 + \sigma_3)\sin\phi
- 2 c \cos\phi$. -/
noncomputable def mohrCoulombYield (c φ σ₁ σ₃ : ℝ) : ℝ :=
  (σ₁ - σ₃) + (σ₁ + σ₃) * Real.sin φ - 2 * c * Real.cos φ

/-- Definitional unfolding of `BSplineMPM.mohrCoulombYield`. -/
theorem mohrCoulombYield_def (c φ σ₁ σ₃ : ℝ) :
    mohrCoulombYield c φ σ₁ σ₃ =
      (σ₁ - σ₃) + (σ₁ + σ₃) * Real.sin φ - 2 * c * Real.cos φ := rfl

/-- Tresca yield function in terms of cohesion (undrained shear strength) $c$ and major/minor
principal stresses $(\sigma_1, \sigma_3)$:
$\Phi_{\mathrm{T}}(\sigma_1, \sigma_3) = (\sigma_1 - \sigma_3) - 2 c$. -/
def trescaYield (c σ₁ σ₃ : ℝ) : ℝ := (σ₁ - σ₃) - 2 * c

/-- Definitional unfolding of `BSplineMPM.trescaYield`. -/
theorem trescaYield_def (c σ₁ σ₃ : ℝ) : trescaYield c σ₁ σ₃ = (σ₁ - σ₃) - 2 * c := rfl

/-- Exact specialization of Mohr–Coulomb to Tresca at zero friction angle $\phi = 0$. -/
@[simp, grind =]
theorem mohrCoulombYield_zero_friction (c σ₁ σ₃ : ℝ) :
    mohrCoulombYield c 0 σ₁ σ₃ = trescaYield c σ₁ σ₃ := by
  rw [mohrCoulombYield_def, trescaYield_def, Real.sin_zero, Real.cos_zero]
  ring

/-- Hydrostatic compression ($\sigma_1 = \sigma_3 \le 0$) is plastically admissible under
Mohr–Coulomb whenever $c \ge 0$ and $\phi \in [0, \pi / 2)$. -/
theorem mohrCoulombYield_hydrostatic_nonpos {c φ p : ℝ} (hc : 0 ≤ c) (hφ₀ : 0 ≤ φ)
    (hφ₁ : φ < Real.pi / 2) (hp : p ≤ 0) :
    mohrCoulombYield c φ p p ≤ 0 := by
  rw [mohrCoulombYield_def]
  have hsin : 0 ≤ Real.sin φ := Real.sin_nonneg_of_nonneg_of_le_pi hφ₀ (by linarith [Real.pi_pos])
  have hcos : 0 ≤ Real.cos φ := (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφ₁⟩).le
  have h1 : (p + p) * Real.sin φ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hsin
  have h2 : 0 ≤ 2 * c * Real.cos φ := by positivity
  linarith

/-- The Mohr–Coulomb yield function is convex (in fact affine) on $\mathbb{R} \times \mathbb{R}$
in the principal stress pair $(\sigma_1, \sigma_3)$. -/
theorem mohrCoulombYield_convex (c φ : ℝ) :
    ConvexOn ℝ Set.univ (fun σ : ℝ × ℝ ↦ mohrCoulombYield c φ σ.1 σ.2) := by
  refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩
  simp only [mohrCoulombYield_def, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul]
  have hlin :
      (a * x.1 + b * y.1 - (a * x.2 + b * y.2)) +
          (a * x.1 + b * y.1 + (a * x.2 + b * y.2)) * Real.sin φ - 2 * c * Real.cos φ =
        a * ((x.1 - x.2) + (x.1 + x.2) * Real.sin φ - 2 * c * Real.cos φ) +
          b * ((y.1 - y.2) + (y.1 + y.2) * Real.sin φ - 2 * c * Real.cos φ) +
          (a + b - 1) * (2 * c * Real.cos φ) := by
    ring
  rw [hlin, hab]
  linarith

end YieldCriteria

section PrincipalStressYield

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Frame-objective major (maximum) principal stress of a real stress tensor $\tau$, defined as the
supremum of its real spectrum $\sigma_1(\tau) = \sup \mathrm{sp}_{\mathbb{R}}(\tau)$. -/
noncomputable def maxPrincipalStress (τ : Matrix ι ι ℝ) : ℝ := sSup (spectrum ℝ τ)

/-- Definitional unfolding of `BSplineMPM.maxPrincipalStress`. -/
theorem maxPrincipalStress_def (τ : Matrix ι ι ℝ) :
    maxPrincipalStress τ = sSup (spectrum ℝ τ) := rfl

/-- Frame-objective minor (minimum) principal stress of a real stress tensor $\tau$, defined as the
infimum of its real spectrum $\sigma_3(\tau) = \inf \mathrm{sp}_{\mathbb{R}}(\tau)$. -/
noncomputable def minPrincipalStress (τ : Matrix ι ι ℝ) : ℝ := sInf (spectrum ℝ τ)

/-- Definitional unfolding of `BSplineMPM.minPrincipalStress`. -/
theorem minPrincipalStress_def (τ : Matrix ι ι ℝ) :
    minPrincipalStress τ = sInf (spectrum ℝ τ) := rfl

/-- Frame-objective tensor-valued Mohr–Coulomb yield functional
$\Phi_{\mathrm{MC}}(c, \phi, \tau) = \Phi_{\mathrm{MC}}(c, \phi, \sigma_1(\tau), \sigma_3(\tau))$
evaluated on the extreme spectral principal stresses of $\tau$. -/
noncomputable def mohrCoulombMatrixYield (c φ : ℝ) (τ : Matrix ι ι ℝ) : ℝ :=
  mohrCoulombYield c φ (maxPrincipalStress τ) (minPrincipalStress τ)

/-- Definitional unfolding of `BSplineMPM.mohrCoulombMatrixYield`. -/
theorem mohrCoulombMatrixYield_def (c φ : ℝ) (τ : Matrix ι ι ℝ) :
    mohrCoulombMatrixYield c φ τ =
      mohrCoulombYield c φ (maxPrincipalStress τ) (minPrincipalStress τ) := rfl

/-- Frame-objective tensor-valued Tresca yield functional
$\Phi_{\mathrm{T}}(c, \tau) = (\sigma_1(\tau) - \sigma_3(\tau)) - 2 c$ evaluated on the extreme
spectral principal stresses of $\tau$. -/
noncomputable def trescaMatrixYield (c : ℝ) (τ : Matrix ι ι ℝ) : ℝ :=
  trescaYield c (maxPrincipalStress τ) (minPrincipalStress τ)

/-- Definitional unfolding of `BSplineMPM.trescaMatrixYield`. -/
theorem trescaMatrixYield_def (c : ℝ) (τ : Matrix ι ι ℝ) :
    trescaMatrixYield c τ = trescaYield c (maxPrincipalStress τ) (minPrincipalStress τ) := rfl

/-- Exact specialization of tensor-valued Mohr–Coulomb yield to Tresca yield at zero friction angle
$\phi = 0$. -/
@[simp, grind =]
theorem mohrCoulombMatrixYield_zero_friction (c : ℝ) (τ : Matrix ι ι ℝ) :
    mohrCoulombMatrixYield c 0 τ = trescaMatrixYield c τ := by
  rw [mohrCoulombMatrixYield_def, trescaMatrixYield_def, mohrCoulombYield_zero_friction]

private lemma spectrum_orthogonal_conj {Q : Matrix ι ι ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup ι ℝ) (τ : Matrix ι ι ℝ) :
    spectrum ℝ (Q * τ * Qᵀ) = spectrum ℝ τ := by
  let U : unitary (Matrix ι ι ℝ) := ⟨Q, hQ⟩
  let φ : Matrix ι ι ℝ ≃⋆ₐ[ℝ] Matrix ι ι ℝ := Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ) U
  have hφ : φ τ = Q * τ * Qᵀ := by
    simp [φ, U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose]
  rw [← hφ]
  exact AlgEquiv.spectrum_eq φ.toAlgEquiv τ

/-- Full $O(\iota)$ frame objectivity of the major principal stress:
$\sigma_1(Q \tau Q^T) = \sigma_1(\tau)$ for every $Q \in O(\iota)$. -/
theorem maxPrincipalStress_orthogonal_conj {Q : Matrix ι ι ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup ι ℝ) (τ : Matrix ι ι ℝ) :
    maxPrincipalStress (Q * τ * Qᵀ) = maxPrincipalStress τ := by
  rw [maxPrincipalStress_def, maxPrincipalStress_def, spectrum_orthogonal_conj hQ]

/-- Full $O(\iota)$ frame objectivity of the minor principal stress:
$\sigma_3(Q \tau Q^T) = \sigma_3(\tau)$ for every $Q \in O(\iota)$. -/
theorem minPrincipalStress_orthogonal_conj {Q : Matrix ι ι ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup ι ℝ) (τ : Matrix ι ι ℝ) :
    minPrincipalStress (Q * τ * Qᵀ) = minPrincipalStress τ := by
  rw [minPrincipalStress_def, minPrincipalStress_def, spectrum_orthogonal_conj hQ]

/-- Full $O(\iota)$ frame objectivity of the tensor-valued Mohr–Coulomb yield functional:
$\Phi_{\mathrm{MC}}(c, \phi, Q \tau Q^T) = \Phi_{\mathrm{MC}}(c, \phi, \tau)$ for every
$Q \in O(\iota)$. -/
theorem mohrCoulombMatrixYield_orthogonal_conj {Q : Matrix ι ι ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup ι ℝ) (c φ : ℝ) (τ : Matrix ι ι ℝ) :
    mohrCoulombMatrixYield c φ (Q * τ * Qᵀ) = mohrCoulombMatrixYield c φ τ := by
  rw [mohrCoulombMatrixYield_def, mohrCoulombMatrixYield_def,
    maxPrincipalStress_orthogonal_conj hQ, minPrincipalStress_orthogonal_conj hQ]

/-- Full $O(\iota)$ frame objectivity of the tensor-valued Tresca yield functional:
$\Phi_{\mathrm{T}}(c, Q \tau Q^T) = \Phi_{\mathrm{T}}(c, \tau)$ for every $Q \in O(\iota)$. -/
theorem trescaMatrixYield_orthogonal_conj {Q : Matrix ι ι ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup ι ℝ) (c : ℝ) (τ : Matrix ι ι ℝ) :
    trescaMatrixYield c (Q * τ * Qᵀ) = trescaMatrixYield c τ := by
  rw [trescaMatrixYield_def, trescaMatrixYield_def,
    maxPrincipalStress_orthogonal_conj hQ, minPrincipalStress_orthogonal_conj hQ]

end PrincipalStressYield

section PrincipalStressSpectral

private lemma sSup_range_eq_sup' {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ) :
    sSup (Set.range f) = Finset.univ.sup' Finset.univ_nonempty f := by
  refine le_antisymm ?_ ?_
  · refine csSup_le (Set.range_nonempty f) ?_
    rintro _ ⟨i, rfl⟩
    exact Finset.le_sup' f (Finset.mem_univ i)
  · refine Finset.sup'_le _ _ fun i _ ↦ ?_
    exact le_csSup (Set.finite_range f).bddAbove ⟨i, rfl⟩

private lemma sInf_range_eq_inf' {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ) :
    sInf (Set.range f) = Finset.univ.inf' Finset.univ_nonempty f := by
  refine le_antisymm ?_ ?_
  · refine Finset.le_inf' _ _ fun i _ ↦ ?_
    exact csInf_le (Set.finite_range f).bddBelow ⟨i, rfl⟩
  · refine le_csInf (Set.range_nonempty f) ?_
    rintro _ ⟨i, rfl⟩
    exact Finset.inf'_le f (Finset.mem_univ i)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- For any real symmetric (Hermitian) stress tensor $\tau$ on a nonempty finite index type,
`BSplineMPM.maxPrincipalStress τ` equals the finite maximum of its eigenvalues. -/
theorem maxPrincipalStress_eq_sup'_eigenvalues {τ : Matrix ι ι ℝ} (hτ : τ.IsHermitian) :
    maxPrincipalStress τ = Finset.univ.sup' Finset.univ_nonempty hτ.eigenvalues := by
  rw [maxPrincipalStress_def, hτ.spectrum_real_eq_range_eigenvalues, sSup_range_eq_sup']

/-- For any real symmetric (Hermitian) stress tensor $\tau$ on a nonempty finite index type,
`BSplineMPM.minPrincipalStress τ` equals the finite minimum of its eigenvalues. -/
theorem minPrincipalStress_eq_inf'_eigenvalues {τ : Matrix ι ι ℝ} (hτ : τ.IsHermitian) :
    minPrincipalStress τ = Finset.univ.inf' Finset.univ_nonempty hτ.eigenvalues := by
  rw [minPrincipalStress_def, hτ.spectrum_real_eq_range_eigenvalues, sInf_range_eq_inf']

/-- Ordering of extreme principal stresses $\sigma_3(\tau) \le \sigma_1(\tau)$ for any real
symmetric (Hermitian) stress tensor $\tau$ on a nonempty finite index type. -/
theorem minPrincipalStress_le_maxPrincipalStress {τ : Matrix ι ι ℝ} (hτ : τ.IsHermitian) :
    minPrincipalStress τ ≤ maxPrincipalStress τ := by
  rw [minPrincipalStress_eq_inf'_eigenvalues hτ, maxPrincipalStress_eq_sup'_eigenvalues hτ]
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact le_trans (Finset.inf'_le hτ.eigenvalues (Finset.mem_univ i))
    (Finset.le_sup' hτ.eigenvalues (Finset.mem_univ i))

/-- Exact evaluation of `BSplineMPM.maxPrincipalStress` on a real diagonal stress matrix:
$\sigma_1(\mathrm{diag}(d)) = \max_i d_i$. -/
theorem maxPrincipalStress_diagonal (d : ι → ℝ) :
    maxPrincipalStress (Matrix.diagonal d) = Finset.univ.sup' Finset.univ_nonempty d := by
  rw [maxPrincipalStress_def, spectrum_diagonal, sSup_range_eq_sup']

/-- Exact evaluation of `BSplineMPM.minPrincipalStress` on a real diagonal stress matrix:
$\sigma_3(\mathrm{diag}(d)) = \min_i d_i$. -/
theorem minPrincipalStress_diagonal (d : ι → ℝ) :
    minPrincipalStress (Matrix.diagonal d) = Finset.univ.inf' Finset.univ_nonempty d := by
  rw [minPrincipalStress_def, spectrum_diagonal, sInf_range_eq_inf']

/-- Hydrostatic compression $p I$ ($p \le 0$) is plastically admissible under the tensor-valued
Mohr–Coulomb yield functional whenever $c \ge 0$ and $\phi \in [0, \pi / 2)$. -/
theorem mohrCoulombMatrixYield_smul_one_nonpos {c φ p : ℝ} (hc : 0 ≤ c) (hφ₀ : 0 ≤ φ)
    (hφ₁ : φ < Real.pi / 2) (hp : p ≤ 0) :
    mohrCoulombMatrixYield c φ (p • (1 : Matrix ι ι ℝ)) ≤ 0 := by
  have hdiag : p • (1 : Matrix ι ι ℝ) = Matrix.diagonal (fun _ : ι ↦ p) := by
    ext i j
    by_cases h : i = j
    · subst h; simp
    · simp [Matrix.one_apply_ne h, Matrix.diagonal_apply_ne _ h]
  rw [mohrCoulombMatrixYield_def, hdiag, maxPrincipalStress_diagonal, minPrincipalStress_diagonal,
    Finset.sup'_const, Finset.inf'_const]
  exact mohrCoulombYield_hydrostatic_nonpos hc hφ₀ hφ₁ hp

end PrincipalStressSpectral

section ConstitutiveWitnesses

private lemma inv_sqrt_two_mul_self : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  norm_num

private lemma inv_sqrt_two_mul_mid (x : ℝ) : (Real.sqrt 2)⁻¹ * x * (Real.sqrt 2)⁻¹ = x / 2 := by
  rw [mul_right_comm, inv_sqrt_two_mul_self]
  ring

private lemma sup'_fin2_of_ge {a b : ℝ} (h : b ≤ a) :
    Finset.univ.sup' Finset.univ_nonempty (![a, b] : Fin 2 → ℝ) = a := by
  refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_)
    (Finset.le_sup' (![a, b] : Fin 2 → ℝ) (Finset.mem_univ (0 : Fin 2)))
  fin_cases i <;> simp [h]

private lemma inf'_fin2_of_ge {a b : ℝ} (h : b ≤ a) :
    Finset.univ.inf' Finset.univ_nonempty (![a, b] : Fin 2 → ℝ) = b := by
  refine le_antisymm
    (Finset.inf'_le (![a, b] : Fin 2 → ℝ) (Finset.mem_univ (1 : Fin 2)))
    (Finset.le_inf' _ _ fun i _ ↦ ?_)
  fin_cases i <;> simp [h]

private lemma sup'_fin3_of_ge {a b c : ℝ} (hba : b ≤ a) (hca : c ≤ a) :
    Finset.univ.sup' Finset.univ_nonempty (![a, b, c] : Fin 3 → ℝ) = a := by
  refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_)
    (Finset.le_sup' (![a, b, c] : Fin 3 → ℝ) (Finset.mem_univ (0 : Fin 3)))
  fin_cases i <;> simp [hba, hca]

private lemma inf'_fin3_of_ge {a b c : ℝ} (hca : c ≤ a) (hcb : c ≤ b) :
    Finset.univ.inf' Finset.univ_nonempty (![a, b, c] : Fin 3 → ℝ) = c := by
  refine le_antisymm
    (Finset.inf'_le (![a, b, c] : Fin 3 → ℝ) (Finset.mem_univ (2 : Fin 3)))
    (Finset.le_inf' _ _ fun i _ ↦ ?_)
  fin_cases i <;> simp [hca, hcb]

private noncomputable def hadamard2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1 / Real.sqrt 2 | 0, 1 => 1 / Real.sqrt 2
    | 1, 0 => 1 / Real.sqrt 2 | 1, 1 => -(1 / Real.sqrt 2)

private lemma hadamard2_transpose : hadamard2ᵀ = hadamard2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private lemma hadamard2_mul_self : hadamard2 * hadamard2 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hadamard2, Matrix.mul_apply, Fin.sum_univ_two, inv_sqrt_two_mul_self] <;>
    norm_num

private lemma hadamard2_mem_orthogonalGroup : hadamard2 ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
  rw [mem_unitaryGroup_iff]
  simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, hadamard2_transpose]
    using hadamard2_mul_self

private lemma hadamard2_conj_diagonal (a b : ℝ) :
    hadamard2 * Matrix.diagonal ![a, b] * hadamard2ᵀ =
      Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => (a + b) / 2 | 0, 1 => (a - b) / 2
        | 1, 0 => (a - b) / 2 | 1, 1 => (a + b) / 2 := by
  rw [hadamard2_transpose]
  ext i j
  fin_cases i <;> fin_cases j <;>
  · simp [hadamard2, Matrix.mul_apply, Fin.sum_univ_two, inv_sqrt_two_mul_mid]
    ring

/-- Exact evaluation of `BSplineMPM.trescaMatrixYield` on a 2D pure shear stress tensor with
off-diagonal shear stress $s \ge 0$: the principal stresses are $\pm s$, yielding $2 s - 2 c$ and
directly detecting off-diagonal shear stress. -/
theorem trescaMatrixYield_pureShear_fin_two (c : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    trescaMatrixYield c
      (Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => 0 | 0, 1 => s
        | 1, 0 => s | 1, 1 => 0) = 2 * s - 2 * c := by
  let S : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦
      match i, j with
      | 0, 0 => 0 | 0, 1 => s
      | 1, 0 => s | 1, 1 => 0
  change trescaMatrixYield c S = 2 * s - 2 * c
  have hshear : S = hadamard2 * Matrix.diagonal ![s, -s] * hadamard2ᵀ := by
    rw [hadamard2_conj_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [S]
  rw [hshear, trescaMatrixYield_orthogonal_conj hadamard2_mem_orthogonalGroup,
    trescaMatrixYield_def, trescaYield_def, maxPrincipalStress_diagonal,
    minPrincipalStress_diagonal, sup'_fin2_of_ge (by linarith), inf'_fin2_of_ge (by linarith)]
  ring

private noncomputable def hadamard3 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1 / Real.sqrt 2 | 0, 1 => 1 / Real.sqrt 2    | 0, 2 => 0
    | 1, 0 => 1 / Real.sqrt 2 | 1, 1 => -(1 / Real.sqrt 2) | 1, 2 => 0
    | 2, 0 => 0               | 2, 1 => 0                  | 2, 2 => 1

private lemma hadamard3_transpose : hadamard3ᵀ = hadamard3 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private lemma hadamard3_mul_self : hadamard3 * hadamard3 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hadamard3, Matrix.mul_apply, Fin.sum_univ_three, inv_sqrt_two_mul_self] <;>
    norm_num

private lemma hadamard3_mem_orthogonalGroup : hadamard3 ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
  rw [mem_unitaryGroup_iff]
  simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, hadamard3_transpose]
    using hadamard3_mul_self

private lemma hadamard3_conj_diagonal_01 (a b c : ℝ) :
    (hadamard3 * Matrix.diagonal ![a, b, c] * hadamard3ᵀ) 0 1 = (a - b) / 2 := by
  rw [hadamard3_transpose]
  simp [hadamard3, Matrix.mul_apply, Fin.sum_univ_three, inv_sqrt_two_mul_mid]
  ring

private lemma det_exp_conj_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℝ} (hQ : Q ∈ Matrix.orthogonalGroup ι ℝ) (e : ι → ℝ) :
    0 < (Q * Matrix.diagonal (fun i ↦ Real.exp (e i)) * Qᵀ).det := by
  have hQQ : Q * Qᵀ = 1 := by
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      (mem_unitaryGroup_iff.mp hQ)
  have hdet :
      (Q * Matrix.diagonal (fun i ↦ Real.exp (e i)) * Qᵀ).det = ∏ i : ι, Real.exp (e i) := by
    rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hQQ, Matrix.det_one,
      one_mul, Matrix.det_diagonal]
  rw [hdet]
  exact Finset.prod_pos fun i _ ↦ Real.exp_pos (e i)

private lemma kirchhoffStress_henckyStrain_exp_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℝ} (hQ : Q ∈ Matrix.orthogonalGroup ι ℝ) (E ν : ℝ) (e : ι → ℝ) :
    kirchhoffStress E ν
      (henckyStrain (cauchyGreenUpdate
        (Q * Matrix.diagonal (fun i ↦ Real.exp (e i)) * Qᵀ) 1)) =
      Q * Matrix.diagonal (fun i ↦
        2 * Elasticity.shearModulus E ν * e i +
          Elasticity.lameFirstParam E ν * ∑ j : ι, e j) * Qᵀ := by
  have hQQ' : Qᵀ * Q = 1 := by
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      (mem_unitaryGroup_iff'.mp hQ)
  let D : Matrix ι ι ℝ := Matrix.diagonal fun i ↦ Real.exp (e i)
  have hcg :
      cauchyGreenUpdate (Q * D * Qᵀ) 1 =
        Q * Matrix.diagonal (fun i ↦ Real.exp (e i + e i)) * Qᵀ := by
    rw [cauchyGreenUpdate_one_right, leftCauchyGreen_def, transpose_mul, transpose_mul,
      transpose_transpose, Matrix.diagonal_transpose]
    change Q * D * Qᵀ * (Q * (D * Qᵀ)) = Q * Matrix.diagonal (fun i ↦ Real.exp (e i + e i)) * Qᵀ
    have hmul : Q * D * Qᵀ * (Q * (D * Qᵀ)) = Q * (D * D) * Qᵀ := by
      calc Q * D * Qᵀ * (Q * (D * Qᵀ))
          = Q * D * (Qᵀ * Q) * D * Qᵀ := by simp only [Matrix.mul_assoc]
        _ = Q * (D * D) * Qᵀ := by rw [hQQ', Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hmul]
    congr 2
    simp only [D, Matrix.diagonal_mul_diagonal, Real.exp_add]
  have hε :
      henckyStrain (cauchyGreenUpdate (Q * D * Qᵀ) 1) = Q * Matrix.diagonal e * Qᵀ := by
    rw [hcg, henckyStrain_orthogonal_conj (Matrix.PosDef.diagonal fun i ↦ Real.exp_pos _) hQ,
      henckyStrain_diagonal fun i ↦ Real.exp_pos _]
    congr 2
    ext i j
    by_cases h : i = j
    · subst h; simp only [Matrix.diagonal_apply_eq, Real.log_exp]; ring
    · simp only [Matrix.diagonal_apply_ne _ h]
  rw [hε, kirchhoffStress_orthogonal_conj hQ, kirchhoffStress_diagonal]

/-- Non-degenerate 2D large-strain constitutive-update witness with non-diagonal shear-plus-stretch
deformation gradient $F$, strictly positive definite $b^e = F I F^T$, exact Hencky strain trace
$\ln \det F$, symmetric Kirchhoff and Cauchy stresses, positive definite 2D plane-strain tangent,
and a strictly yielding trial stress under the frame-objective `BSplineMPM.trescaMatrixYield`
functional genuinely exercising the plastic return-mapping branch and
`Elasticity.IsKuhnTuckerPlastic`. -/
theorem exists_constitutiveUpdate_fin_two_witness :
    ∃ (F : Matrix (Fin 2) (Fin 2) ℝ) (E ν c γ_ret : ℝ)
      (σ_ret : Matrix (Fin 2) (Fin 2) ℝ),
      F 0 1 ≠ 0 ∧ 0 < F.det ∧
      (cauchyGreenUpdate F 1).PosDef ∧
      (henckyStrain (cauchyGreenUpdate F 1)).trace = Real.log F.det ∧
      (kirchhoffStress E ν (henckyStrain (cauchyGreenUpdate F 1))).IsSymm ∧
      (cauchyStress (kirchhoffStress E ν (henckyStrain (cauchyGreenUpdate F 1))) F.det).IsSymm ∧
      (planeStrainVoigtTangent E ν).PosDef ∧
      let Φ : Matrix (Fin 2) (Fin 2) ℝ → ℝ := trescaMatrixYield c
      let τ_tr := kirchhoffStress E ν (henckyStrain (cauchyGreenUpdate F 1))
      0 < Φ τ_tr ∧
      0 < γ_ret ∧
      Elasticity.returnMapMultiplier Φ τ_tr γ_ret = γ_ret ∧
      Elasticity.returnMapStress Φ τ_tr σ_ret = σ_ret ∧
      Φ σ_ret = 0 ∧
      Elasticity.IsKuhnTuckerPlastic
        (Elasticity.returnMapMultiplier Φ τ_tr γ_ret)
        (Φ (Elasticity.returnMapStress Φ τ_tr σ_ret)) := by
  let e : Fin 2 → ℝ := ![2, 1]
  let F : Matrix (Fin 2) (Fin 2) ℝ :=
    hadamard2 * Matrix.diagonal (fun i ↦ Real.exp (e i)) * hadamard2ᵀ
  have hF01 : F 0 1 ≠ 0 := by
    have hdiag : (fun i : Fin 2 ↦ Real.exp (e i)) = ![Real.exp 2, Real.exp 1] := by
      ext i; fin_cases i <;> rfl
    have hval : F 0 1 = (Real.exp 2 - Real.exp 1) / 2 := by
      simp only [F, hdiag, hadamard2_conj_diagonal, Matrix.of_apply]
    rw [hval]
    have hlt : Real.exp 1 < Real.exp 2 := Real.exp_lt_exp.mpr (by norm_num)
    linarith
  have hFpos : 0 < F.det := det_exp_conj_pos hadamard2_mem_orthogonalGroup e
  have hb : (cauchyGreenUpdate F 1).PosDef :=
    posDef_cauchyGreenUpdate Matrix.PosDef.one hFpos.ne'
  have htr : (henckyStrain (cauchyGreenUpdate F 1)).trace = Real.log F.det := by
    rw [cauchyGreenUpdate_one_right]
    exact trace_henckyStrain_leftCauchyGreen hFpos
  have hτsym : (kirchhoffStress 100 (3 / 10) (henckyStrain (cauchyGreenUpdate F 1))).IsSymm :=
    isSymm_kirchhoffStress (isSymm_henckyStrain _)
  have hσsym :
      (cauchyStress (kirchhoffStress 100 (3 / 10) (henckyStrain (cauchyGreenUpdate F 1)))
        F.det).IsSymm :=
    isSymm_cauchyStress hτsym F.det
  have hD : (planeStrainVoigtTangent 100 (3 / 10)).PosDef :=
    posDef_planeStrainVoigtTangent (by norm_num) (by norm_num) (by norm_num)
  let μ : ℝ := Elasticity.shearModulus 100 (3 / 10)
  let lam : ℝ := Elasticity.lameFirstParam 100 (3 / 10)
  have hμ : μ = 500 / 13 := by
    simp only [μ, Elasticity.shearModulus_def]
    norm_num
  let τ_tr : Matrix (Fin 2) (Fin 2) ℝ :=
    kirchhoffStress 100 (3 / 10) (henckyStrain (cauchyGreenUpdate F 1))
  have hΦ_tr : 0 < trescaMatrixYield 1 τ_tr := by
    have hτ_eq :
        τ_tr = hadamard2 * Matrix.diagonal ![4 * μ + 3 * lam, 2 * μ + 3 * lam] * hadamard2ᵀ := by
      rw [show τ_tr = kirchhoffStress 100 (3 / 10) (henckyStrain (cauchyGreenUpdate F 1)) from rfl,
        show F = hadamard2 * Matrix.diagonal (fun i ↦ Real.exp (e i)) * hadamard2ᵀ from rfl,
        kirchhoffStress_henckyStrain_exp_conj hadamard2_mem_orthogonalGroup 100 (3 / 10) e]
      congr 3
      ext i
      fin_cases i <;> simp [e, μ, lam, Fin.sum_univ_two] <;> ring
    rw [hτ_eq, trescaMatrixYield_orthogonal_conj hadamard2_mem_orthogonalGroup,
      trescaMatrixYield_def, trescaYield_def, maxPrincipalStress_diagonal,
      minPrincipalStress_diagonal, sup'_fin2_of_ge (by linarith), inf'_fin2_of_ge (by linarith)]
    linarith [hμ]
  let σ_ret : Matrix (Fin 2) (Fin 2) ℝ :=
    hadamard2 * Matrix.diagonal ![3 * μ + 3 * lam + 1, 3 * μ + 3 * lam - 1] * hadamard2ᵀ
  have hΦ_ret : trescaMatrixYield 1 σ_ret = 0 := by
    rw [trescaMatrixYield_orthogonal_conj hadamard2_mem_orthogonalGroup, trescaMatrixYield_def,
      trescaYield_def, maxPrincipalStress_diagonal, minPrincipalStress_diagonal,
      sup'_fin2_of_ge (by linarith), inf'_fin2_of_ge (by linarith)]
    ring
  refine ⟨F, 100, 3 / 10, 1, 1, σ_ret, hF01, hFpos, hb, htr, hτsym, hσsym, hD, hΦ_tr,
    by norm_num, Elasticity.returnMapMultiplier_of_pos hΦ_tr,
    Elasticity.returnMapStress_of_pos hΦ_tr, hΦ_ret, ?_⟩
  exact Elasticity.isKuhnTuckerPlastic_returnMap (fun _ ↦ by norm_num) (fun _ ↦ hΦ_ret)

/-- Non-degenerate 3D large-strain constitutive-update witness with non-diagonal shear-plus-stretch
deformation gradient $F$, strictly positive definite $b^e$, positive definite 3D isotropic Voigt
tangent (for nearly incompressible parameters $E = 100$, $\nu = 0.495$, cohesion $c = 1$), exact
Voigt–Hooke stress consistency, and a strictly yielding trial stress under the frame-objective
`BSplineMPM.mohrCoulombMatrixYield` functional at $\phi = 0$ genuinely exercising the plastic
return-mapping branch and `Elasticity.IsKuhnTuckerPlastic`. -/
theorem exists_constitutiveUpdate_fin_three_witness :
    ∃ (F : Matrix (Fin 3) (Fin 3) ℝ) (E ν c γ_ret : ℝ)
      (σ_ret : Matrix (Fin 3) (Fin 3) ℝ),
      F 0 1 ≠ 0 ∧ 0 < F.det ∧
      (cauchyGreenUpdate F 1).PosDef ∧
      (henckyStrain (cauchyGreenUpdate F 1)).trace = Real.log F.det ∧
      (isotropicVoigtTangent E ν).PosDef ∧
      isotropicVoigtTangent E ν *ᵥ voigtStrainVec3D (henckyStrain (cauchyGreenUpdate F 1)) =
        Elasticity.voigtVec (kirchhoffStress E ν (henckyStrain (cauchyGreenUpdate F 1))) ∧
      F.det • cauchyStress (kirchhoffStress E ν (henckyStrain (cauchyGreenUpdate F 1))) F.det =
        kirchhoffStress E ν (henckyStrain (cauchyGreenUpdate F 1)) ∧
      let Φ : Matrix (Fin 3) (Fin 3) ℝ → ℝ := mohrCoulombMatrixYield c 0
      let τ_tr := kirchhoffStress E ν (henckyStrain (cauchyGreenUpdate F 1))
      0 < Φ τ_tr ∧
      0 < γ_ret ∧
      Elasticity.returnMapMultiplier Φ τ_tr γ_ret = γ_ret ∧
      Elasticity.returnMapStress Φ τ_tr σ_ret = σ_ret ∧
      Φ σ_ret = 0 ∧
      Elasticity.IsKuhnTuckerPlastic
        (Elasticity.returnMapMultiplier Φ τ_tr γ_ret)
        (Φ (Elasticity.returnMapStress Φ τ_tr σ_ret)) := by
  let e : Fin 3 → ℝ := ![2, 1, 0]
  let F : Matrix (Fin 3) (Fin 3) ℝ :=
    hadamard3 * Matrix.diagonal (fun i ↦ Real.exp (e i)) * hadamard3ᵀ
  have hF01 : F 0 1 ≠ 0 := by
    have hdiag : (fun i : Fin 3 ↦ Real.exp (e i)) = ![Real.exp 2, Real.exp 1, Real.exp 0] := by
      ext i; fin_cases i <;> rfl
    have hval : F 0 1 = (Real.exp 2 - Real.exp 1) / 2 := by
      simp only [F, hdiag, hadamard3_conj_diagonal_01]
    rw [hval]
    have hlt : Real.exp 1 < Real.exp 2 := Real.exp_lt_exp.mpr (by norm_num)
    linarith
  have hFpos : 0 < F.det := det_exp_conj_pos hadamard3_mem_orthogonalGroup e
  have hb : (cauchyGreenUpdate F 1).PosDef :=
    posDef_cauchyGreenUpdate Matrix.PosDef.one hFpos.ne'
  have htr : (henckyStrain (cauchyGreenUpdate F 1)).trace = Real.log F.det := by
    rw [cauchyGreenUpdate_one_right]
    exact trace_henckyStrain_leftCauchyGreen hFpos
  have hD : (isotropicVoigtTangent 100 (495 / 1000)).PosDef :=
    posDef_isotropicVoigtTangent (by norm_num) (by norm_num) (by norm_num)
  let μ : ℝ := Elasticity.shearModulus 100 (495 / 1000)
  let lam : ℝ := Elasticity.lameFirstParam 100 (495 / 1000)
  have hμ : μ = 10000 / 299 := by
    simp only [μ, Elasticity.shearModulus_def]
    norm_num
  let τ_tr : Matrix (Fin 3) (Fin 3) ℝ :=
    kirchhoffStress 100 (495 / 1000) (henckyStrain (cauchyGreenUpdate F 1))
  have hΦ_tr : 0 < mohrCoulombMatrixYield 1 0 τ_tr := by
    have hτ_eq :
        τ_tr = hadamard3 *
          Matrix.diagonal ![4 * μ + 3 * lam, 2 * μ + 3 * lam, 3 * lam] * hadamard3ᵀ := by
      rw [show τ_tr = kirchhoffStress 100 (495 / 1000)
          (henckyStrain (cauchyGreenUpdate F 1)) from rfl,
        show F = hadamard3 * Matrix.diagonal (fun i ↦ Real.exp (e i)) * hadamard3ᵀ from rfl,
        kirchhoffStress_henckyStrain_exp_conj hadamard3_mem_orthogonalGroup 100 (495 / 1000) e]
      congr 3
      ext i
      fin_cases i <;> simp [e, μ, lam, Fin.sum_univ_three] <;> ring
    rw [mohrCoulombMatrixYield_zero_friction, hτ_eq,
      trescaMatrixYield_orthogonal_conj hadamard3_mem_orthogonalGroup,
      trescaMatrixYield_def, trescaYield_def, maxPrincipalStress_diagonal,
      minPrincipalStress_diagonal,
      sup'_fin3_of_ge (by linarith) (by linarith),
      inf'_fin3_of_ge (by linarith) (by linarith)]
    linarith [hμ]
  let σ_ret : Matrix (Fin 3) (Fin 3) ℝ :=
    hadamard3 * Matrix.diagonal ![2 * μ + 3 * lam + 1, 2 * μ + 3 * lam, 2 * μ + 3 * lam - 1] *
      hadamard3ᵀ
  have hΦ_ret : mohrCoulombMatrixYield 1 0 σ_ret = 0 := by
    rw [mohrCoulombMatrixYield_zero_friction,
      trescaMatrixYield_orthogonal_conj hadamard3_mem_orthogonalGroup, trescaMatrixYield_def,
      trescaYield_def, maxPrincipalStress_diagonal, minPrincipalStress_diagonal,
      sup'_fin3_of_ge (by linarith) (by linarith),
      inf'_fin3_of_ge (by linarith) (by linarith)]
    ring
  refine ⟨F, 100, 495 / 1000, 1, 1, σ_ret, hF01, hFpos, hb, htr, hD,
    isotropicVoigtTangent_mulVec_voigtStrainVec3D _ _ _,
    smul_cauchyStress_eq_kirchhoff hFpos.ne' _, hΦ_tr, by norm_num,
    Elasticity.returnMapMultiplier_of_pos hΦ_tr, Elasticity.returnMapStress_of_pos hΦ_tr,
    hΦ_ret, ?_⟩
  exact Elasticity.isKuhnTuckerPlastic_returnMap (fun _ ↦ by norm_num) (fun _ ↦ hΦ_ret)

end ConstitutiveWitnesses

end Papers.arxiv_2609_26104
