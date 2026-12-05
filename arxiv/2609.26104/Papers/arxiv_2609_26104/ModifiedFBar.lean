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

public import PaperLib.Analysis.Elasticity.IncompressibleKinematics

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Positivity

/-!
# The F-Bar and Modified F-Bar Methods for Volumetric Locking in B-Spline MPM

Algebraic, spectral, and positivity-preserving foundations for the multiplicative
isochoric–volumetric deformation-gradient split, the F-bar and incremental F-bar
deformation-gradient modifications, the mass-weighted particle-to-grid–grid-to-particle
(P2G–G2P) mapping–remapping smoothing operator, and the modified F-bar left elastic
Cauchy–Green strain update for B-spline Material Point Method (BSMPM) formulations.

## Main declarations

- Multiplicative isochoric–volumetric split: `BSplineMPM.devDeformationGrad`,
  `BSplineMPM.volDeformationGrad`, `BSplineMPM.devDeformationGrad_mul_volDeformationGrad`,
  `BSplineMPM.volDeformationGrad_mul_devDeformationGrad`, `BSplineMPM.det_devDeformationGrad`,
  `BSplineMPM.isVolumePreserving_devDeformationGrad`, `BSplineMPM.det_volDeformationGrad`,
  `BSplineMPM.devDeformationGrad_smul`, `BSplineMPM.devDeformationGrad_one`,
  `BSplineMPM.volDeformationGrad_one`, `BSplineMPM.devDeformationGrad_mul`,
  `BSplineMPM.devDeformationGrad_mul_of_det_eq_one`, `BSplineMPM.devDeformationGrad_idem`.
- F-bar and incremental F-bar modification: `BSplineMPM.fBarGrad`,
  `BSplineMPM.fBarGrad_eq_dev_mul_vol`, `BSplineMPM.fBarGrad_det_eq_dev_mul_vol`,
  `BSplineMPM.det_fBarGrad`, `BSplineMPM.devDeformationGrad_fBarGrad`, `BSplineMPM.fBarGrad_self`,
  `BSplineMPM.fBarGrad_mul_left_of_det_eq_one`.
- Mass-weighted P2G–G2P mapping–remapping smoothing operator: `BSplineMPM.nodalMass`,
  `BSplineMPM.p2gWeighted`, `BSplineMPM.nodalAvg`, `BSplineMPM.massRemap`,
  `BSplineMPM.remapKernel`, `BSplineMPM.nodalMass_nonneg`, `BSplineMPM.nodalMass_pos_of_ne_zero`,
  `BSplineMPM.nodalMass_ne_zero_of_ne_zero`, `BSplineMPM.massRemap_eq_sum_remapKernel`,
  `BSplineMPM.remapKernel_nonneg`, `BSplineMPM.sum_remapKernel_eq_one`,
  `BSplineMPM.massRemap_zero`, `BSplineMPM.massRemap_add`, `BSplineMPM.massRemap_smul`,
  `BSplineMPM.massRemap_const`, `BSplineMPM.massRemap_pos`, `BSplineMPM.le_massRemap_of_le`,
  `BSplineMPM.massRemap_le_of_le`, `BSplineMPM.sum_mass_mul_massRemap`,
  `BSplineMPM.massInner_massRemap_eq`, `BSplineMPM.massInner_massRemap_symm`,
  `BSplineMPM.sum_mass_mul_massRemap_sq_le`, `BSplineMPM.isSymm_massRemap`,
  `BSplineMPM.posSemidef_massRemap`, `BSplineMPM.posDef_massRemap`.
- Modified F-bar Cauchy–Green update and 2-particle 2-node 2D witness:
  `BSplineMPM.modifiedFBarCauchyGreen`, `BSplineMPM.isSymm_modifiedFBarCauchyGreen`,
  `BSplineMPM.posSemidef_modifiedFBarCauchyGreen`, `BSplineMPM.posDef_modifiedFBarCauchyGreen`,
  `BSplineMPM.det_modifiedFBarCauchyGreen`, `BSplineMPM.modifiedFBarCauchyGreen_const`,
  `BSplineMPM.witnessShape`, `BSplineMPM.witnessMass`, `BSplineMPM.witnessDeformationInc`,
  `BSplineMPM.witnessCauchyGreen`, `BSplineMPM.witness_strict_oscillation_reduction`,
  `BSplineMPM.witness_mass_conservation`, `BSplineMPM.witness_det_fBarGrad`,
  `BSplineMPM.witness_modifiedFBarCauchyGreen_posDef`.

## Source correspondence

- `NAG-BSMPM.tex`, Section 2.3 (`\label{subsec:23}`),
  Eqs. `\ref{eq12}`–`\ref{eq20}`:
  - Eqs. `\ref{eq12}`–`\ref{eq13}`: multiplicative split `F = F_d F_v` via
    `BSplineMPM.devDeformationGrad` and `BSplineMPM.volDeformationGrad`.
  - Eqs. `\ref{eq14}`–`\ref{eq15}`: F-bar and incremental F-bar modification via
    `BSplineMPM.fBarGrad`, `BSplineMPM.fBarGrad_eq_dev_mul_vol`, and `BSplineMPM.det_fBarGrad`.
  - Eqs. `\ref{eq16}`–`\ref{eq18}`, `\ref{eq20}`: mass-weighted P2G–G2P mapping–remapping
    operator via `BSplineMPM.p2gWeighted`, `BSplineMPM.nodalAvg`, and `BSplineMPM.massRemap`,
    together with Markov kernel, integral conservation, self-adjointness, `ℓ²` damping, and SPD
    preservation properties.
  - Eq. `\ref{eq19}`: modified F-bar left elastic Cauchy–Green update via
    `BSplineMPM.modifiedFBarCauchyGreen`, its SPD preservation, determinant evolution, and uniform
    reduction.

-/

@[expose] public section

namespace Papers.arxiv_2609_26104

open Matrix
open scoped Matrix

/-! ### Multiplicative Isochoric–Volumetric Split of the Deformation Gradient -/

section IsochoricVolumetricSplit

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The deviatoric (isochoric) part `det(F)^(-1/d) • F` of a deformation gradient
`F : Matrix ι ι ℝ` in `d = Fintype.card ι` spatial dimensions. -/
noncomputable def devDeformationGrad (F : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (F.det ^ (-(1 : ℝ) / Fintype.card ι)) • F

/-- Definitional unfolding of `devDeformationGrad`. -/
theorem devDeformationGrad_def (F : Matrix ι ι ℝ) :
    devDeformationGrad F = (F.det ^ (-(1 : ℝ) / Fintype.card ι)) • F := by rfl

/-- Entrywise formula for `devDeformationGrad F`. -/
@[simp, grind =]
theorem devDeformationGrad_apply (F : Matrix ι ι ℝ) (i j : ι) :
    devDeformationGrad F i j = F.det ^ (-(1 : ℝ) / Fintype.card ι) * F i j := by
  simp only [devDeformationGrad_def, Matrix.smul_apply, smul_eq_mul]

/-- The volumetric (dilatational) part `det(F)^(1/d) • 1` of a deformation gradient
`F : Matrix ι ι ℝ` in `d = Fintype.card ι` spatial dimensions. -/
noncomputable def volDeformationGrad (F : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (F.det ^ ((1 : ℝ) / Fintype.card ι)) • (1 : Matrix ι ι ℝ)

/-- Definitional unfolding of `volDeformationGrad`. -/
theorem volDeformationGrad_def (F : Matrix ι ι ℝ) :
    volDeformationGrad F = (F.det ^ ((1 : ℝ) / Fintype.card ι)) • (1 : Matrix ι ι ℝ) := by rfl

/-- Entrywise formula for `volDeformationGrad F`. -/
@[simp, grind =]
theorem volDeformationGrad_apply (F : Matrix ι ι ℝ) (i j : ι) :
    volDeformationGrad F i j =
      F.det ^ ((1 : ℝ) / Fintype.card ι) * (1 : Matrix ι ι ℝ) i j := by
  simp only [volDeformationGrad_def, Matrix.smul_apply, smul_eq_mul]

/-- The deviatoric part of the identity deformation gradient is the identity matrix. -/
@[simp, grind =]
theorem devDeformationGrad_one : devDeformationGrad (1 : Matrix ι ι ℝ) = 1 := by
  rw [devDeformationGrad_def, Matrix.det_one, Real.one_rpow, one_smul]

/-- The volumetric part of the identity deformation gradient is the identity matrix. -/
@[simp, grind =]
theorem volDeformationGrad_one : volDeformationGrad (1 : Matrix ι ι ℝ) = 1 := by
  rw [volDeformationGrad_def, Matrix.det_one, Real.one_rpow, one_smul]

/-- Multiplicative isochoric–volumetric decomposition `F_d * F_v = F` for a deformation gradient
with strictly positive determinant in positive spatial dimension. -/
theorem devDeformationGrad_mul_volDeformationGrad [Nonempty ι] {F : Matrix ι ι ℝ}
    (hF : 0 < F.det) :
    devDeformationGrad F * volDeformationGrad F = F := by
  have hd : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [devDeformationGrad_def, volDeformationGrad_def, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_one, smul_smul, ← Real.rpow_add hF]
  have hexp : -(1 : ℝ) / Fintype.card ι + (1 : ℝ) / Fintype.card ι = 0 := by
    field_simp [hd]; ring
  rw [hexp, Real.rpow_zero, one_smul]

/-- Commuted multiplicative isochoric–volumetric decomposition `F_v * F_d = F` for a deformation
gradient with strictly positive determinant in positive spatial dimension. -/
theorem volDeformationGrad_mul_devDeformationGrad [Nonempty ι] {F : Matrix ι ι ℝ}
    (hF : 0 < F.det) :
    volDeformationGrad F * devDeformationGrad F = F := by
  have hd : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [volDeformationGrad_def, devDeformationGrad_def, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, smul_smul, ← Real.rpow_add hF]
  have hexp : (1 : ℝ) / Fintype.card ι + -(1 : ℝ) / Fintype.card ι = 0 := by
    field_simp [hd]; ring
  rw [hexp, Real.rpow_zero, one_smul]

/-- The deviatoric deformation gradient has unit determinant whenever `0 < F.det` and
`Nonempty ι`. -/
theorem det_devDeformationGrad [Nonempty ι] {F : Matrix ι ι ℝ} (hF : 0 < F.det) :
    (devDeformationGrad F).det = 1 := by
  have hd : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [devDeformationGrad_def, Matrix.det_smul, ← Real.rpow_natCast, ← Real.rpow_mul hF.le,
    div_mul_cancel₀ _ hd, Real.rpow_neg_one, inv_mul_cancel₀ hF.ne']

/-- The deviatoric deformation gradient is volume-preserving whenever `0 < F.det` and
`Nonempty ι`. -/
theorem isVolumePreserving_devDeformationGrad [Nonempty ι] {F : Matrix ι ι ℝ} (hF : 0 < F.det) :
    Elasticity.IsVolumePreserving (devDeformationGrad F) :=
  Elasticity.isVolumePreserving_iff.mpr (det_devDeformationGrad hF)

/-- The volumetric deformation gradient carries the full determinant `det(F_v) = det(F)` whenever
`0 < F.det` and `Nonempty ι`. -/
theorem det_volDeformationGrad [Nonempty ι] {F : Matrix ι ι ℝ} (hF : 0 < F.det) :
    (volDeformationGrad F).det = F.det := by
  have hd : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [volDeformationGrad_def, Matrix.det_smul, Matrix.det_one, mul_one, ← Real.rpow_natCast,
    ← Real.rpow_mul hF.le, div_mul_cancel₀ _ hd, Real.rpow_one]

/-- Positive scalar dilation invariance of the deviatoric deformation gradient:
`devDeformationGrad (c • F) = devDeformationGrad F` for `0 < c`, `0 < F.det`, and
`Nonempty ι`. -/
theorem devDeformationGrad_smul [Nonempty ι] {c : ℝ} {F : Matrix ι ι ℝ}
    (hc : 0 < c) (hF : 0 < F.det) :
    devDeformationGrad (c • F) = devDeformationGrad F := by
  have hd : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [devDeformationGrad_def, devDeformationGrad_def, Matrix.det_smul,
    Real.mul_rpow (pow_nonneg hc.le _) hF.le, ← Real.rpow_natCast, ← Real.rpow_mul hc.le]
  have hexp : (Fintype.card ι : ℝ) * (-(1 : ℝ) / Fintype.card ι) = -1 := by
    field_simp [hd]
  rw [hexp, Real.rpow_neg_one, smul_smul, mul_assoc, mul_comm (F.det ^ _), ← mul_assoc,
    inv_mul_cancel₀ hc.ne', one_mul]

/-- Multiplicativity of the deviatoric projection on matrices with positive determinant. -/
theorem devDeformationGrad_mul {F G : Matrix ι ι ℝ} (hF : 0 < F.det) (hG : 0 < G.det) :
    devDeformationGrad (F * G) = devDeformationGrad F * devDeformationGrad G := by
  rw [devDeformationGrad_def, devDeformationGrad_def, devDeformationGrad_def, Matrix.det_mul,
    Real.mul_rpow hF.le hG.le, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

/-- Left invariance of the deviatoric projection under any matrix `Q` with unit determinant (in
particular, every proper rotation in `SO(d)`). -/
theorem devDeformationGrad_mul_of_det_eq_one {Q F : Matrix ι ι ℝ} (hQ : Q.det = 1) :
    devDeformationGrad (Q * F) = Q * devDeformationGrad F := by
  rw [devDeformationGrad_def, devDeformationGrad_def, Matrix.det_mul, hQ, one_mul,
    Matrix.mul_smul]

/-- Idempotence of the deviatoric projection when `0 < F.det` and `Nonempty ι`. -/
theorem devDeformationGrad_idem [Nonempty ι] {F : Matrix ι ι ℝ} (hF : 0 < F.det) :
    devDeformationGrad (devDeformationGrad F) = devDeformationGrad F := by
  rw [devDeformationGrad_def, det_devDeformationGrad hF, Real.one_rpow, one_smul]

end IsochoricVolumetricSplit

/-! ### F-Bar and Incremental F-Bar Deformation Gradient -/

section FBarGrad

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The F-bar (or incremental F-bar) modified deformation gradient
`(JBar / det(F))^(1/d) • F`, replacing the volumetric determinant `det(F)` by an averaged target
Jacobian `JBar` in `d = Fintype.card ι` spatial dimensions. -/
noncomputable def fBarGrad (F : Matrix ι ι ℝ) (JBar : ℝ) : Matrix ι ι ℝ :=
  ((JBar / F.det) ^ ((1 : ℝ) / Fintype.card ι)) • F

/-- Definitional unfolding of `fBarGrad`. -/
theorem fBarGrad_def (F : Matrix ι ι ℝ) (JBar : ℝ) :
    fBarGrad F JBar = ((JBar / F.det) ^ ((1 : ℝ) / Fintype.card ι)) • F := by rfl

/-- Entrywise formula for `fBarGrad F JBar`. -/
@[simp, grind =]
theorem fBarGrad_apply (F : Matrix ι ι ℝ) (JBar : ℝ) (i j : ι) :
    fBarGrad F JBar i j = (JBar / F.det) ^ ((1 : ℝ) / Fintype.card ι) * F i j := by
  simp only [fBarGrad_def, Matrix.smul_apply, smul_eq_mul]

/-- Equivalence between the ratio formula and the multiplicative deviatoric–volumetric product
formula for the F-bar deformation gradient when `0 < F.det` and `0 < JBar`. -/
theorem fBarGrad_eq_dev_mul_vol {F : Matrix ι ι ℝ} {JBar : ℝ}
    (hF : 0 < F.det) (hJ : 0 < JBar) :
    fBarGrad F JBar =
      devDeformationGrad F * ((JBar ^ ((1 : ℝ) / Fintype.card ι)) • (1 : Matrix ι ι ℝ)) := by
  rw [fBarGrad_def, devDeformationGrad_def, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one,
    smul_smul, Real.div_rpow hJ.le hF.le, div_eq_mul_inv, ← Real.rpow_neg hF.le, neg_div, mul_comm]

/-- Specialization of the F-bar multiplicative factorization to `JBar = F₀.det`:
`fBarGrad F F₀.det = devDeformationGrad F * volDeformationGrad F₀`. -/
theorem fBarGrad_det_eq_dev_mul_vol {F F₀ : Matrix ι ι ℝ}
    (hF : 0 < F.det) (hF₀ : 0 < F₀.det) :
    fBarGrad F F₀.det = devDeformationGrad F * volDeformationGrad F₀ := by
  rw [fBarGrad_eq_dev_mul_vol hF hF₀, volDeformationGrad_def]

/-- Exact Jacobian replacement property: the determinant of `fBarGrad F JBar` equals `JBar`
whenever `0 < F.det`, `0 < JBar`, and `Nonempty ι`. -/
theorem det_fBarGrad [Nonempty ι] {F : Matrix ι ι ℝ} {JBar : ℝ}
    (hF : 0 < F.det) (hJ : 0 < JBar) :
    (fBarGrad F JBar).det = JBar := by
  have hd : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [fBarGrad_eq_dev_mul_vol hF hJ, Matrix.det_mul, det_devDeformationGrad hF, one_mul,
    Matrix.det_smul, Matrix.det_one, mul_one, ← Real.rpow_natCast, ← Real.rpow_mul hJ.le,
    div_mul_cancel₀ _ hd, Real.rpow_one]

/-- Exact preservation of deviatoric kinematics: `fBarGrad F JBar` has the same deviatoric part
as `F` whenever `0 < F.det`, `0 < JBar`, and `Nonempty ι`. -/
theorem devDeformationGrad_fBarGrad [Nonempty ι] {F : Matrix ι ι ℝ} {JBar : ℝ}
    (hF : 0 < F.det) (hJ : 0 < JBar) :
    devDeformationGrad (fBarGrad F JBar) = devDeformationGrad F :=
  devDeformationGrad_smul (Real.rpow_pos_of_pos (div_pos hJ hF) _) hF

/-- Consistency of `fBarGrad`: when the target Jacobian equals `F.det` (with `0 < F.det`), the
F-bar modification reduces identically to `F`. -/
theorem fBarGrad_self {F : Matrix ι ι ℝ} (hF : 0 < F.det) : fBarGrad F F.det = F := by
  rw [fBarGrad_def, div_self hF.ne', Real.one_rpow, one_smul]

/-- Frame objectivity of `fBarGrad`: left multiplication by any matrix `Q` with `Q.det = 1`
commutes with `fBarGrad · JBar`. -/
theorem fBarGrad_mul_left_of_det_eq_one {Q F : Matrix ι ι ℝ} (hQ : Q.det = 1) (JBar : ℝ) :
    fBarGrad (Q * F) JBar = Q * fBarGrad F JBar := by
  rw [fBarGrad_def, fBarGrad_def, Matrix.det_mul, hQ, one_mul, Matrix.mul_smul]

end FBarGrad

/-! ### Mass-Weighted P2G–G2P Mapping–Remapping Smoothing Operator -/

section NodalProjection

variable {P G E : Type*} [Fintype P]

/-- The lumped nodal mass `m_I = ∑ p, N I p * m p` obtained by projecting particle masses `m`
onto grid node `I` via shape function values `N`. -/
noncomputable def nodalMass (N : G → P → ℝ) (m : P → ℝ) (I : G) : ℝ :=
  ∑ p, N I p * m p

/-- Definitional unfolding of `nodalMass`. -/
theorem nodalMass_def (N : G → P → ℝ) (m : P → ℝ) (I : G) :
    nodalMass N m I = ∑ p, N I p * m p := by rfl

/-- Zero particle masses produce zero nodal mass at every grid node. -/
@[simp, grind =]
theorem nodalMass_zero_mass (N : G → P → ℝ) (I : G) : nodalMass N 0 I = 0 := by
  simp [nodalMass_def]

/-- The particle-to-grid (P2G) mass-weighted nodal quantity `∑ p, (N I p * m p) • q p`
associated to a particle field `q : P → E` at grid node `I`. -/
noncomputable def p2gWeighted [AddCommGroup E] [Module ℝ E]
    (N : G → P → ℝ) (m : P → ℝ) (q : P → E) (I : G) : E :=
  ∑ p, (N I p * m p) • q p

/-- Definitional unfolding of `p2gWeighted`. -/
theorem p2gWeighted_def [AddCommGroup E] [Module ℝ E]
    (N : G → P → ℝ) (m : P → ℝ) (q : P → E) (I : G) :
    p2gWeighted N m q I = ∑ p, (N I p * m p) • q p := by rfl

/-- The P2G mass-weighted projection of the zero field vanishes. -/
@[simp, grind =]
theorem p2gWeighted_zero [AddCommGroup E] [Module ℝ E] (N : G → P → ℝ) (m : P → ℝ) (I : G) :
    p2gWeighted N m (0 : P → E) I = 0 := by
  simp [p2gWeighted_def]

/-- The nodal mass-averaged value `(nodalMass N m I)⁻¹ • p2gWeighted N m q I` at grid node `I`. -/
noncomputable def nodalAvg [AddCommGroup E] [Module ℝ E]
    (N : G → P → ℝ) (m : P → ℝ) (q : P → E) (I : G) : E :=
  (nodalMass N m I)⁻¹ • p2gWeighted N m q I

/-- Definitional unfolding of `nodalAvg`. -/
theorem nodalAvg_def [AddCommGroup E] [Module ℝ E]
    (N : G → P → ℝ) (m : P → ℝ) (q : P → E) (I : G) :
    nodalAvg N m q I = (nodalMass N m I)⁻¹ • p2gWeighted N m q I := by rfl

/-- The nodal mass-average of the zero field vanishes. -/
@[simp, grind =]
theorem nodalAvg_zero [AddCommGroup E] [Module ℝ E] (N : G → P → ℝ) (m : P → ℝ) (I : G) :
    nodalAvg N m (0 : P → E) I = 0 := by
  simp [nodalAvg_def]

/-- Nonnegativity of nodal masses under nonnegative shape functions and particle masses. -/
theorem nodalMass_nonneg {N : G → P → ℝ} {m : P → ℝ}
    (hN : ∀ I p, 0 ≤ N I p) (hm : ∀ p, 0 ≤ m p) (I : G) :
    0 ≤ nodalMass N m I :=
  Finset.sum_nonneg fun p _ ↦ mul_nonneg (hN I p) (hm p)

/-- Active-node positivity: if shape functions are nonnegative and all particle masses are
strictly positive, then every grid node with `N I p ≠ 0` has strictly positive nodal mass. -/
theorem nodalMass_pos_of_ne_zero {N : G → P → ℝ} {m : P → ℝ}
    (hN : ∀ I p, 0 ≤ N I p) (hm : ∀ p, 0 < m p) {I : G} {p : P} (hNp : N I p ≠ 0) :
    0 < nodalMass N m I := by
  have hterm : 0 < N I p * m p :=
    mul_pos (lt_of_le_of_ne (hN I p) (Ne.symm hNp)) (hm p)
  exact lt_of_lt_of_le hterm
    (Finset.single_le_sum (f := fun r ↦ N I r * m r)
      (fun r _ ↦ mul_nonneg (hN I r) (hm r).le) (Finset.mem_univ p))

/-- Active-node non-vanishing derived from nonnegative shape functions and strictly positive
particle masses. -/
theorem nodalMass_ne_zero_of_ne_zero {N : G → P → ℝ} {m : P → ℝ}
    (hN : ∀ I p, 0 ≤ N I p) (hm : ∀ p, 0 < m p) (I : G) (p : P) (hNp : N I p ≠ 0) :
    nodalMass N m I ≠ 0 :=
  (nodalMass_pos_of_ne_zero hN hm hNp).ne'

end NodalProjection

section MassRemapOperator

variable {P G E : Type*} [Fintype P] [Fintype G]

/-- The composite mass-weighted P2G–G2P mapping–remapping smoothing operator sending a particle
field `q : P → E` to `∑ I, N I p • nodalAvg N m q I` at particle `p`. -/
noncomputable def massRemap [AddCommGroup E] [Module ℝ E]
    (N : G → P → ℝ) (m : P → ℝ) (q : P → E) (p : P) : E :=
  ∑ I, N I p • nodalAvg N m q I

/-- Definitional unfolding of `massRemap`. -/
theorem massRemap_def [AddCommGroup E] [Module ℝ E]
    (N : G → P → ℝ) (m : P → ℝ) (q : P → E) (p : P) :
    massRemap N m q p = ∑ I, N I p • nodalAvg N m q I := by rfl

/-- The effective particle-to-particle smoothing kernel
`K(p, r) = ∑ I, N I p * (nodalMass N m I)⁻¹ * N I r * m r` of the P2G–G2P remapping operator. -/
noncomputable def remapKernel (N : G → P → ℝ) (m : P → ℝ) (p r : P) : ℝ :=
  ∑ I, N I p * (nodalMass N m I)⁻¹ * N I r * m r

/-- Definitional unfolding of `remapKernel`. -/
theorem remapKernel_def (N : G → P → ℝ) (m : P → ℝ) (p r : P) :
    remapKernel N m p r = ∑ I, N I p * (nodalMass N m I)⁻¹ * N I r * m r := by rfl

/-- Zero particle masses yield a vanishing remapping kernel. -/
@[simp, grind =]
theorem remapKernel_zero_mass (N : G → P → ℝ) (p r : P) : remapKernel N 0 p r = 0 := by
  simp [remapKernel_def]

/-- Kernel representation of the P2G–G2P mapping–remapping operator in any real vector space `E`:
`massRemap N m q p = ∑ r, remapKernel N m p r • q r`. -/
theorem massRemap_eq_sum_remapKernel [AddCommGroup E] [Module ℝ E]
    (N : G → P → ℝ) (m : P → ℝ) (q : P → E) (p : P) :
    massRemap N m q p = ∑ r, remapKernel N m p r • q r := by
  simp only [massRemap_def, nodalAvg_def, p2gWeighted_def, remapKernel_def,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  ring_nf

/-- Nonnegativity of the particle-to-particle remapping kernel entries under nonnegative shape
functions and nonnegative particle masses. -/
theorem remapKernel_nonneg {N : G → P → ℝ} {m : P → ℝ}
    (hN : ∀ I p, 0 ≤ N I p) (hm : ∀ p, 0 ≤ m p) (p r : P) :
    0 ≤ remapKernel N m p r :=
  Finset.sum_nonneg fun I _ ↦
    mul_nonneg (mul_nonneg (mul_nonneg (hN I p) (inv_nonneg.mpr (nodalMass_nonneg hN hm I)))
      (hN I r)) (hm r)

/-- Row-stochastic (Markov) property of the remapping kernel: each row sums to `1` whenever
every active node has nonzero nodal mass and the shape functions form a partition of unity. -/
theorem sum_remapKernel_eq_one {N : G → P → ℝ} {m : P → ℝ}
    (hact : ∀ I p, N I p ≠ 0 → nodalMass N m I ≠ 0)
    (hpou : ∀ p, ∑ I, N I p = 1) (p : P) :
    ∑ r, remapKernel N m p r = 1 := by
  simp only [remapKernel_def]
  rw [Finset.sum_comm]
  calc ∑ I : G, ∑ r : P, N I p * (nodalMass N m I)⁻¹ * N I r * m r
      = ∑ I : G, N I p * (nodalMass N m I)⁻¹ * nodalMass N m I := by
        refine Finset.sum_congr rfl fun I _ ↦ ?_
        rw [nodalMass_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ by ring
    _ = ∑ I : G, N I p := by
        refine Finset.sum_congr rfl fun I _ ↦ ?_
        by_cases hNp : N I p = 0
        · simp [hNp]
        · rw [mul_assoc, inv_mul_cancel₀ (hact I p hNp), mul_one]
    _ = 1 := hpou p

/-- The mapping–remapping operator preserves the zero field. -/
@[simp, grind =]
theorem massRemap_zero [AddCommGroup E] [Module ℝ E]
    (N : G → P → ℝ) (m : P → ℝ) (p : P) :
    massRemap N m (0 : P → E) p = 0 := by
  simp [massRemap_eq_sum_remapKernel]

/-- Additivity of the mapping–remapping operator in any real vector space `E`. -/
theorem massRemap_add [AddCommGroup E] [Module ℝ E]
    (N : G → P → ℝ) (m : P → ℝ) (q₁ q₂ : P → E) (p : P) :
    massRemap N m (q₁ + q₂) p = massRemap N m q₁ p + massRemap N m q₂ p := by
  simp only [massRemap_eq_sum_remapKernel, Pi.add_apply, smul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of the mapping–remapping operator in any real vector space `E`. -/
theorem massRemap_smul [AddCommGroup E] [Module ℝ E]
    (N : G → P → ℝ) (m : P → ℝ) (c : ℝ) (q : P → E) (p : P) :
    massRemap N m (c • q) p = c • massRemap N m q p := by
  simp only [massRemap_eq_sum_remapKernel, Pi.smul_apply, Finset.smul_sum, smul_comm _ c]

/-- Exact reproduction of spatially constant fields under active-node non-vanishing and partition
of unity. -/
theorem massRemap_const [AddCommGroup E] [Module ℝ E] {N : G → P → ℝ} {m : P → ℝ}
    (hact : ∀ I p, N I p ≠ 0 → nodalMass N m I ≠ 0)
    (hpou : ∀ p, ∑ I, N I p = 1) (c : E) (p : P) :
    massRemap N m (fun _ ↦ c) p = c := by
  rw [massRemap_eq_sum_remapKernel, ← Finset.sum_smul, sum_remapKernel_eq_one hact hpou p,
    one_smul]

/-- Strict positivity preservation for scalar particle fields under the mapping–remapping
operator. -/
theorem massRemap_pos {N : G → P → ℝ} {m q : P → ℝ}
    (hN : ∀ I p, 0 ≤ N I p) (hm : ∀ p, 0 ≤ m p)
    (hact : ∀ I p, N I p ≠ 0 → nodalMass N m I ≠ 0)
    (hpou : ∀ p, ∑ I, N I p = 1) (hq : ∀ r, 0 < q r) (p : P) :
    0 < massRemap N m q p := by
  have hsum : ∑ r, remapKernel N m p r = 1 := sum_remapKernel_eq_one hact hpou p
  have hex : ∃ r₀ : P, remapKernel N m p r₀ ≠ 0 := by
    by_contra h
    push Not at h
    simp [h] at hsum
  obtain ⟨r₀, hr₀⟩ := hex
  have hr₀_pos : 0 < remapKernel N m p r₀ :=
    lt_of_le_of_ne (remapKernel_nonneg hN hm p r₀) (Ne.symm hr₀)
  rw [massRemap_eq_sum_remapKernel]
  simp only [smul_eq_mul]
  exact Finset.sum_pos'
    (fun r _ ↦ mul_nonneg (remapKernel_nonneg hN hm p r) (hq r).le)
    ⟨r₀, Finset.mem_univ r₀, mul_pos hr₀_pos (hq r₀)⟩

/-- Discrete minimum principle: if `a ≤ q r` for every particle `r`, then
`a ≤ massRemap N m q p`. -/
theorem le_massRemap_of_le {N : G → P → ℝ} {m q : P → ℝ} {a : ℝ}
    (hN : ∀ I p, 0 ≤ N I p) (hm : ∀ p, 0 ≤ m p)
    (hact : ∀ I p, N I p ≠ 0 → nodalMass N m I ≠ 0)
    (hpou : ∀ p, ∑ I, N I p = 1) (hq : ∀ r, a ≤ q r) (p : P) :
    a ≤ massRemap N m q p := by
  calc a = a * 1 := (mul_one a).symm
    _ = a * ∑ r, remapKernel N m p r := by rw [sum_remapKernel_eq_one hact hpou p]
    _ = ∑ r, remapKernel N m p r * a := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
    _ ≤ ∑ r, remapKernel N m p r * q r :=
        Finset.sum_le_sum fun r _ ↦
          mul_le_mul_of_nonneg_left (hq r) (remapKernel_nonneg hN hm p r)
    _ = massRemap N m q p := by
        rw [massRemap_eq_sum_remapKernel]
        simp only [smul_eq_mul]

/-- Discrete maximum principle: if `q r ≤ b` for every particle `r`, then
`massRemap N m q p ≤ b`. -/
theorem massRemap_le_of_le {N : G → P → ℝ} {m q : P → ℝ} {b : ℝ}
    (hN : ∀ I p, 0 ≤ N I p) (hm : ∀ p, 0 ≤ m p)
    (hact : ∀ I p, N I p ≠ 0 → nodalMass N m I ≠ 0)
    (hpou : ∀ p, ∑ I, N I p = 1) (hq : ∀ r, q r ≤ b) (p : P) :
    massRemap N m q p ≤ b := by
  calc massRemap N m q p
      = ∑ r, remapKernel N m p r * q r := by
        rw [massRemap_eq_sum_remapKernel]
        simp only [smul_eq_mul]
    _ ≤ ∑ r, remapKernel N m p r * b :=
        Finset.sum_le_sum fun r _ ↦
          mul_le_mul_of_nonneg_left (hq r) (remapKernel_nonneg hN hm p r)
    _ = (∑ r, remapKernel N m p r) * b := (Finset.sum_mul _ _ _).symm
    _ = b := by rw [sum_remapKernel_eq_one hact hpou p, one_mul]

/-- Exact global mass-weighted integral conservation in any real vector space `E`:
`∑ p, m p • massRemap N m q p = ∑ p, m p • q p`. -/
theorem sum_mass_mul_massRemap [AddCommGroup E] [Module ℝ E] {N : G → P → ℝ} {m : P → ℝ}
    (hact : ∀ I p, N I p ≠ 0 → nodalMass N m I ≠ 0)
    (hpou : ∀ p, ∑ I, N I p = 1) (q : P → E) :
    ∑ p, m p • massRemap N m q p = ∑ p, m p • q p := by
  simp only [massRemap_def, nodalAvg_def, p2gWeighted_def, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  calc ∑ I : G, ∑ p : P, ∑ r : P,
          (m p * (N I p * ((nodalMass N m I)⁻¹ * (N I r * m r)))) • q r
      = ∑ I : G, ∑ r : P,
          (nodalMass N m I * (nodalMass N m I)⁻¹ * (N I r * m r)) • q r := by
        refine Finset.sum_congr rfl fun I _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [← Finset.sum_smul, nodalMass_def, Finset.sum_mul, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun p _ ↦ by ring
    _ = ∑ I : G, ∑ r : P, (N I r * m r) • q r := by
        refine Finset.sum_congr rfl fun I _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
        by_cases hNr : N I r = 0
        · simp [hNr]
        · rw [mul_inv_cancel₀ (hact I r hNr), one_mul]
    _ = ∑ r : P, m r • q r := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [← Finset.sum_smul, ← Finset.sum_mul, hpou r, one_mul]

/-- Explicit symmetric bilinear expansion of the mass-weighted inner product against `massRemap`:
`∑ p, m p * (u p * massRemap N m v p)` equals
`∑ I, (nodalMass N m I)⁻¹ * (∑ p, N I p * m p * u p) * (∑ r, N I r * m r * v r)`. -/
theorem massInner_massRemap_eq (N : G → P → ℝ) (m u v : P → ℝ) :
    ∑ p, m p * (u p * massRemap N m v p) =
      ∑ I, (nodalMass N m I)⁻¹ * (∑ p, N I p * m p * u p) * (∑ r, N I r * m r * v r) := by
  calc ∑ p, m p * (u p * massRemap N m v p)
      = ∑ p, ∑ I, ∑ r,
          m p * (u p * (N I p * ((nodalMass N m I)⁻¹ * (N I r * m r * v r)))) := by
        simp only [massRemap_def, nodalAvg_def, p2gWeighted_def, smul_eq_mul, Finset.mul_sum]
    _ = ∑ I, ∑ p, ∑ r,
          ((nodalMass N m I)⁻¹ * (N I p * m p * u p)) * (N I r * m r * v r) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun I _ ↦ Finset.sum_congr rfl fun p _ ↦
          Finset.sum_congr rfl fun r _ ↦ by ring
    _ = ∑ I, (nodalMass N m I)⁻¹ * (∑ p, N I p * m p * u p) * (∑ r, N I r * m r * v r) := by
        refine Finset.sum_congr rfl fun I _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul]

/-- Self-adjointness of the mapping–remapping operator with respect to the mass-weighted inner
product on `P → ℝ`. -/
theorem massInner_massRemap_symm (N : G → P → ℝ) (m u v : P → ℝ) :
    ∑ p, m p * (u p * massRemap N m v p) = ∑ p, m p * (massRemap N m u p * v p) := by
  have h1 := massInner_massRemap_eq N m u v
  have h2 := massInner_massRemap_eq N m v u
  have hcomm : ∑ p, m p * (massRemap N m u p * v p) = ∑ p, m p * (v p * massRemap N m u p) :=
    Finset.sum_congr rfl fun p _ ↦ by ring
  rw [h1, hcomm, h2]
  exact Finset.sum_congr rfl fun I _ ↦ by ring

private lemma weighted_sq_le {α : Type*} [Fintype α] {w f : α → ℝ} {W a : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hW : ∑ i, w i = W) (ha : ∑ i, w i * f i = W * a) :
    W * a ^ 2 ≤ ∑ i, w i * (f i) ^ 2 := by
  have hvar : 0 ≤ ∑ i : α, w i * (f i - a) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (sq_nonneg _)
  have hexp :
      ∑ i : α, w i * (f i - a) ^ 2 = (∑ i : α, w i * (f i) ^ 2) - W * a ^ 2 := by
    have hterm :
        ∑ i : α, w i * (f i - a) ^ 2 =
          (∑ i : α, w i * (f i) ^ 2) - 2 * a * (∑ i : α, w i * f i) + a ^ 2 * (∑ i : α, w i) := by
      simp only [sub_sq, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.mul_sum]
      congr 1
      · congr 1
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      · exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hterm, ha, hW]
    ring
  linarith

/-- Mass-weighted `ℓ²` contraction (discrete energy / oscillation variance damping):
`∑ p, m p * (massRemap N m q p) ^ 2 ≤ ∑ p, m p * (q p) ^ 2` under nonnegative shape functions,
nonnegative particle masses, and partition of unity. -/
theorem sum_mass_mul_massRemap_sq_le {N : G → P → ℝ} {m q : P → ℝ}
    (hN : ∀ I p, 0 ≤ N I p) (hm : ∀ p, 0 ≤ m p)
    (hpou : ∀ p, ∑ I, N I p = 1) :
    ∑ p, m p * (massRemap N m q p) ^ 2 ≤ ∑ p, m p * (q p) ^ 2 := by
  have hg2p : ∀ p : P, (massRemap N m q p) ^ 2 ≤ ∑ I, N I p * (nodalAvg N m q I) ^ 2 := by
    intro p
    simpa only [one_mul] using weighted_sq_le (w := fun I ↦ N I p) (f := nodalAvg N m q)
      (W := 1) (a := massRemap N m q p) (fun I ↦ hN I p) (hpou p)
      (by simp only [massRemap_def, smul_eq_mul, one_mul])
  have hp2g : ∀ I : G, nodalMass N m I * (nodalAvg N m q I) ^ 2 ≤
      ∑ r : P, N I r * m r * (q r) ^ 2 := by
    intro I
    by_cases hM : nodalMass N m I = 0
    · rw [hM, zero_mul]
      exact Finset.sum_nonneg fun r _ ↦ mul_nonneg (mul_nonneg (hN I r) (hm r)) (sq_nonneg _)
    · exact weighted_sq_le (w := fun r ↦ N I r * m r) (f := q) (W := nodalMass N m I)
        (a := nodalAvg N m q I) (fun r ↦ mul_nonneg (hN I r) (hm r)) (nodalMass_def N m I).symm
        (by
          simp only [nodalAvg_def, p2gWeighted_def, smul_eq_mul]
          rw [← mul_assoc, mul_inv_cancel₀ hM, one_mul])
  calc ∑ p : P, m p * (massRemap N m q p) ^ 2
      ≤ ∑ p : P, m p * (∑ I : G, N I p * (nodalAvg N m q I) ^ 2) :=
        Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left (hg2p p) (hm p)
    _ = ∑ I : G, nodalMass N m I * (nodalAvg N m q I) ^ 2 := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun I _ ↦ ?_
        rw [nodalMass_def, Finset.sum_mul]
        exact Finset.sum_congr rfl fun p _ ↦ by ring
    _ ≤ ∑ I : G, ∑ r : P, N I r * m r * (q r) ^ 2 := Finset.sum_le_sum fun I _ ↦ hp2g I
    _ = ∑ r : P, m r * (q r) ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hfac : ∑ I : G, N I r * m r * (q r) ^ 2 = (∑ I : G, N I r) * (m r * (q r) ^ 2) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun I _ ↦ by ring
        rw [hfac, hpou r, one_mul]

/-- Symmetry preservation of matrix-valued particle fields under `massRemap`. -/
theorem isSymm_massRemap {ι : Type*} {N : G → P → ℝ} {m : P → ℝ} {b : P → Matrix ι ι ℝ}
    (hb : ∀ r, (b r).IsSymm) (p : P) :
    (massRemap N m b p).IsSymm := by
  rw [Matrix.IsSymm, massRemap_eq_sum_remapKernel, Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Matrix.transpose_smul, (hb r).eq]

/-- Positive semidefiniteness preservation of matrix-valued particle fields under `massRemap`. -/
theorem posSemidef_massRemap {ι : Type*} {N : G → P → ℝ} {m : P → ℝ} {b : P → Matrix ι ι ℝ}
    (hN : ∀ I p, 0 ≤ N I p) (hm : ∀ p, 0 ≤ m p)
    (hb : ∀ r, (b r).PosSemidef) (p : P) :
    (massRemap N m b p).PosSemidef := by
  rw [massRemap_eq_sum_remapKernel]
  exact Matrix.posSemidef_sum Finset.univ fun r _ ↦
    (hb r).smul (remapKernel_nonneg hN hm p r)

/-- Positive definiteness preservation of matrix-valued particle fields under `massRemap`:
any convex combination of symmetric positive definite tensors produced by the P2G–G2P kernel is
symmetric positive definite. -/
theorem posDef_massRemap {ι : Type*} {N : G → P → ℝ} {m : P → ℝ} {b : P → Matrix ι ι ℝ}
    (hN : ∀ I p, 0 ≤ N I p) (hm : ∀ p, 0 ≤ m p)
    (hact : ∀ I p, N I p ≠ 0 → nodalMass N m I ≠ 0)
    (hpou : ∀ p, ∑ I, N I p = 1) (hb : ∀ r, (b r).PosDef) (p : P) :
    (massRemap N m b p).PosDef := by
  classical
  have hsum : ∑ r, remapKernel N m p r = 1 := sum_remapKernel_eq_one hact hpou p
  have hex : ∃ r₀ : P, remapKernel N m p r₀ ≠ 0 := by
    by_contra h
    push Not at h
    simp [h] at hsum
  obtain ⟨r₀, hr₀⟩ := hex
  have hr₀_pos : 0 < remapKernel N m p r₀ :=
    lt_of_le_of_ne (remapKernel_nonneg hN hm p r₀) (Ne.symm hr₀)
  rw [massRemap_eq_sum_remapKernel, ← Finset.add_sum_erase _ _ (Finset.mem_univ r₀)]
  exact ((hb r₀).smul hr₀_pos).add_posSemidef
    (Matrix.posSemidef_sum _ fun r _ ↦
      (hb r).posSemidef.smul (remapKernel_nonneg hN hm p r))

end MassRemapOperator

/-! ### Modified F-Bar Left Elastic Cauchy–Green Update -/

section ModifiedFBarCauchyGreen

variable {ι P G : Type*} [Fintype ι] [DecidableEq ι] [Fintype P] [Fintype G]

/-- The modified F-bar left elastic Cauchy–Green strain tensor update
`ΔF̄_p * b̄^e_p * (ΔF̄_p)ᵀ`, combining the incremental F-bar deformation gradient built from the
mass-remapped Jacobian `ΔJ̄_p` with the mass-remapped left elastic Cauchy–Green tensor `b̄^e_p`. -/
noncomputable def modifiedFBarCauchyGreen
    (dF : P → Matrix ι ι ℝ) (N : G → P → ℝ) (m : P → ℝ)
    (b : P → Matrix ι ι ℝ) (p : P) : Matrix ι ι ℝ :=
  let dFBar := fBarGrad (dF p) (massRemap N m (fun r ↦ (dF r).det) p)
  dFBar * massRemap N m b p * dFBarᵀ

/-- Definitional unfolding of `modifiedFBarCauchyGreen`. -/
theorem modifiedFBarCauchyGreen_def
    (dF : P → Matrix ι ι ℝ) (N : G → P → ℝ) (m : P → ℝ)
    (b : P → Matrix ι ι ℝ) (p : P) :
    modifiedFBarCauchyGreen dF N m b p =
      fBarGrad (dF p) (massRemap N m (fun r ↦ (dF r).det) p) *
        massRemap N m b p *
        (fBarGrad (dF p) (massRemap N m (fun r ↦ (dF r).det) p))ᵀ := by rfl

/-- The modified F-bar Cauchy–Green update of the zero tensor field vanishes. -/
@[simp, grind =]
theorem modifiedFBarCauchyGreen_zero
    (dF : P → Matrix ι ι ℝ) (N : G → P → ℝ) (m : P → ℝ) (p : P) :
    modifiedFBarCauchyGreen dF N m 0 p = 0 := by
  simp [modifiedFBarCauchyGreen_def]

/-- The modified F-bar Cauchy–Green update preserves matrix symmetry. -/
theorem isSymm_modifiedFBarCauchyGreen
    {dF : P → Matrix ι ι ℝ} {N : G → P → ℝ} {m : P → ℝ} {b : P → Matrix ι ι ℝ}
    (hb : ∀ r, (b r).IsSymm) (p : P) :
    (modifiedFBarCauchyGreen dF N m b p).IsSymm := by
  rw [Matrix.IsSymm, modifiedFBarCauchyGreen_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, (isSymm_massRemap hb p).eq, Matrix.mul_assoc]

/-- The modified F-bar Cauchy–Green update preserves positive semidefiniteness whenever all input
Cauchy–Green tensors are positive semidefinite and shape functions and masses are nonnegative. -/
theorem posSemidef_modifiedFBarCauchyGreen
    {dF : P → Matrix ι ι ℝ} {N : G → P → ℝ} {m : P → ℝ} {b : P → Matrix ι ι ℝ}
    (hN : ∀ I p, 0 ≤ N I p) (hm : ∀ p, 0 ≤ m p)
    (hb : ∀ r, (b r).PosSemidef) (p : P) :
    (modifiedFBarCauchyGreen dF N m b p).PosSemidef := by
  rw [modifiedFBarCauchyGreen_def, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (posSemidef_massRemap hN hm hb p).mul_mul_conjTranspose_same _

/-- Guaranteed symmetric positive definiteness of the modified F-bar Cauchy–Green update whenever
all particle Cauchy–Green tensors are positive definite and all incremental deformation gradients
have strictly positive determinants. -/
theorem posDef_modifiedFBarCauchyGreen [Nonempty ι]
    {dF : P → Matrix ι ι ℝ} {N : G → P → ℝ} {m : P → ℝ} {b : P → Matrix ι ι ℝ}
    (hN : ∀ I p, 0 ≤ N I p) (hm : ∀ p, 0 ≤ m p)
    (hact : ∀ I p, N I p ≠ 0 → nodalMass N m I ≠ 0)
    (hpou : ∀ p, ∑ I, N I p = 1)
    (hdF : ∀ r, 0 < (dF r).det) (hb : ∀ r, (b r).PosDef) (p : P) :
    (modifiedFBarCauchyGreen dF N m b p).PosDef := by
  have hJBar : 0 < massRemap N m (fun r ↦ (dF r).det) p :=
    massRemap_pos hN hm hact hpou hdF p
  have hbBar : (massRemap N m b p).PosDef :=
    posDef_massRemap hN hm hact hpou hb p
  set dFBar := fBarGrad (dF p) (massRemap N m (fun r ↦ (dF r).det) p)
  have hdet : dFBar.det = massRemap N m (fun r ↦ (dF r).det) p :=
    det_fBarGrad (hdF p) hJBar
  have hunit : IsUnit dFBar :=
    (Matrix.isUnit_iff_isUnit_det dFBar).mpr (isUnit_iff_ne_zero.mpr (hdet.symm ▸ hJBar.ne'))
  rw [modifiedFBarCauchyGreen_def, ← Matrix.conjTranspose_eq_transpose_of_trivial,
    ← Matrix.star_eq_conjTranspose]
  exact (Matrix.IsUnit.posDef_star_right_conjugate_iff hunit).mpr hbBar

/-- Exact determinant evolution under the modified F-bar Cauchy–Green update:
`det(b^e(t + dt)) = (ΔJ̄_p)^2 * det(b̄^e_p(t))`. -/
theorem det_modifiedFBarCauchyGreen [Nonempty ι]
    {dF : P → Matrix ι ι ℝ} {N : G → P → ℝ} {m : P → ℝ}
    (hN : ∀ I p, 0 ≤ N I p) (hm : ∀ p, 0 ≤ m p)
    (hact : ∀ I p, N I p ≠ 0 → nodalMass N m I ≠ 0)
    (hpou : ∀ p, ∑ I, N I p = 1)
    (hdF : ∀ r, 0 < (dF r).det) (b : P → Matrix ι ι ℝ) (p : P) :
    (modifiedFBarCauchyGreen dF N m b p).det =
      (massRemap N m (fun r ↦ (dF r).det) p) ^ 2 * (massRemap N m b p).det := by
  have hJBar : 0 < massRemap N m (fun r ↦ (dF r).det) p :=
    massRemap_pos hN hm hact hpou hdF p
  rw [modifiedFBarCauchyGreen_def, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    det_fBarGrad (hdF p) hJBar]
  ring

/-- Consistency on spatially uniform fields: for constant `(dF₀, b₀)` with `0 < dF₀.det`, the
modified F-bar update reduces identically to the standard update `dF₀ * b₀ * dF₀ᵀ`. -/
theorem modifiedFBarCauchyGreen_const
    {N : G → P → ℝ} {m : P → ℝ}
    (hact : ∀ I p, N I p ≠ 0 → nodalMass N m I ≠ 0)
    (hpou : ∀ p, ∑ I, N I p = 1)
    {dF₀ : Matrix ι ι ℝ} (hdF₀ : 0 < dF₀.det) (b₀ : Matrix ι ι ℝ) (p : P) :
    modifiedFBarCauchyGreen (fun _ ↦ dF₀) N m (fun _ ↦ b₀) p = dF₀ * b₀ * dF₀ᵀ := by
  rw [modifiedFBarCauchyGreen_def, massRemap_const hact hpou dF₀.det p,
    massRemap_const hact hpou b₀ p, fBarGrad_self hdF₀]

end ModifiedFBarCauchyGreen

/-! ### Concrete 2-Particle, 2-Node, 2D Witness -/

section ConcreteWitness2D

/-- Shape-function matrix for two particles at `x = 1/4, 3/4` on a two-node `[0, 1]` element:
`N(0, 0) = 3/4`, `N(0, 1) = 1/4`, `N(1, 0) = 1/4`, `N(1, 1) = 3/4`. -/
noncomputable def witnessShape (I p : Fin 2) : ℝ :=
  if I = p then 3 / 4 else 1 / 4

/-- Definitional unfolding of `witnessShape`. -/
theorem witnessShape_def (I p : Fin 2) :
    witnessShape I p = if I = p then 3 / 4 else 1 / 4 := by rfl

/-- Evaluation formula for `witnessShape`. -/
@[simp, grind =]
theorem witnessShape_apply (I p : Fin 2) :
    witnessShape I p = if I = p then 3 / 4 else 1 / 4 := by rfl

/-- Distinct strictly positive particle masses `m₀ = 1`, `m₁ = 2` for the 2-particle witness. -/
noncomputable def witnessMass (p : Fin 2) : ℝ :=
  if p = 0 then 1 else 2

/-- Definitional unfolding of `witnessMass`. -/
theorem witnessMass_def (p : Fin 2) :
    witnessMass p = if p = 0 then 1 else 2 := by rfl

/-- Evaluation formula for `witnessMass`. -/
@[simp, grind =]
theorem witnessMass_apply (p : Fin 2) :
    witnessMass p = if p = 0 then 1 else 2 := by rfl

/-- Non-diagonal 2D incremental deformation gradients with oscillating Jacobians
`det(ΔF₀) = 1/2` (compression) and `det(ΔF₁) = 3/2` (dilation). -/
noncomputable def witnessDeformationInc (p : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ :=
  if p = 0 then
    Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then 1
      else if i = 0 ∧ j = 1 then 1 / 2
      else if i = 1 ∧ j = 1 then 1 / 2
      else 0
  else
    Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then 3 / 2
      else if i = 0 ∧ j = 1 then 1 / 4
      else if i = 1 ∧ j = 1 then 1
      else 0

/-- Definitional unfolding of `witnessDeformationInc`. -/
theorem witnessDeformationInc_def (p : Fin 2) :
    witnessDeformationInc p =
      if p = 0 then
        Matrix.of fun i j ↦
          if i = 0 ∧ j = 0 then 1
          else if i = 0 ∧ j = 1 then 1 / 2
          else if i = 1 ∧ j = 1 then 1 / 2
          else 0
      else
        Matrix.of fun i j ↦
          if i = 0 ∧ j = 0 then 3 / 2
          else if i = 0 ∧ j = 1 then 1 / 4
          else if i = 1 ∧ j = 1 then 1
          else 0 := by rfl

/-- Distinct non-diagonal symmetric positive definite 2D left elastic Cauchy–Green tensors for the
two particles: `[[2, 1], [1, 2]]` at `p = 0` and `[[3, -1], [-1, 2]]` at `p = 1`. -/
noncomputable def witnessCauchyGreen (p : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ :=
  if p = 0 then
    Matrix.of fun i j ↦ if i = j then 2 else 1
  else
    Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then 3
      else if i = 1 ∧ j = 1 then 2
      else -1

/-- Definitional unfolding of `witnessCauchyGreen`. -/
theorem witnessCauchyGreen_def (p : Fin 2) :
    witnessCauchyGreen p =
      if p = 0 then
        Matrix.of fun i j ↦ if i = j then 2 else 1
      else
        Matrix.of fun i j ↦
          if i = 0 ∧ j = 0 then 3
          else if i = 1 ∧ j = 1 then 2
          else -1 := by rfl

/-- Nonnegativity of `witnessShape`. -/
theorem witnessShape_nonneg (I p : Fin 2) : 0 ≤ witnessShape I p := by
  fin_cases I <;> fin_cases p <;> norm_num [witnessShape_apply]

/-- Partition of unity for `witnessShape`. -/
theorem witnessShape_pou (p : Fin 2) : ∑ I : Fin 2, witnessShape I p = 1 := by
  fin_cases p <;> norm_num [Fin.sum_univ_two, witnessShape_apply]

/-- Strict positivity of `witnessMass`. -/
theorem witnessMass_pos (p : Fin 2) : 0 < witnessMass p := by
  fin_cases p <;> norm_num [witnessMass_apply]

/-- Exact nodal masses `m_0 = 5/4` and `m_1 = 7/4` for the 2-particle 2-node witness. -/
theorem witness_nodalMass :
    nodalMass witnessShape witnessMass 0 = 5 / 4 ∧
      nodalMass witnessShape witnessMass 1 = 7 / 4 := by
  constructor <;> norm_num [nodalMass_def, Fin.sum_univ_two, witnessShape_apply, witnessMass_apply]

/-- Exact Jacobians `det(ΔF₀) = 1/2` and `det(ΔF₁) = 3/2` for the 2-particle witness. -/
theorem witnessDeformationInc_det :
    (witnessDeformationInc 0).det = 1 / 2 ∧ (witnessDeformationInc 1).det = 3 / 2 := by
  constructor <;> simp [witnessDeformationInc_def, Matrix.det_fin_two]

/-- Strict positivity of both witness incremental Jacobians. -/
theorem witnessDeformationInc_det_pos (p : Fin 2) : 0 < (witnessDeformationInc p).det := by
  obtain ⟨h0, h1⟩ := witnessDeformationInc_det
  fin_cases p
  · change 0 < (witnessDeformationInc 0).det; linarith
  · change 0 < (witnessDeformationInc 1).det; linarith

private lemma fin2_ne_zero_iff {x : Fin 2 → ℝ} (hx : x ≠ 0) : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
  by_contra h
  push Not at h
  apply hx
  ext i
  fin_cases i
  · exact h.1
  · exact h.2

/-- Both witness left elastic Cauchy–Green tensors are symmetric positive definite. -/
theorem witnessCauchyGreen_posDef (p : Fin 2) : (witnessCauchyGreen p).PosDef := by
  fin_cases p
  · change (witnessCauchyGreen 0).PosDef
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun x hx ↦ ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [witnessCauchyGreen_def]
    · have hquad :
          star x ⬝ᵥ witnessCauchyGreen 0 *ᵥ x =
            (x 0 + x 1) ^ 2 + x 0 ^ 2 + x 1 ^ 2 := by
        simp [dotProduct, mulVec, Fin.sum_univ_two, witnessCauchyGreen_def]
        ring
      rw [hquad]
      rcases fin2_ne_zero_iff hx with h0 | h1
      · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 0 + x 1), sq_nonneg (x 1)]
      · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (x 0 + x 1), sq_nonneg (x 0)]
  · change (witnessCauchyGreen 1).PosDef
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun x hx ↦ ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [witnessCauchyGreen_def]
    · have hquad :
          star x ⬝ᵥ witnessCauchyGreen 1 *ᵥ x =
            (x 0 - x 1) ^ 2 + 2 * x 0 ^ 2 + x 1 ^ 2 := by
        simp [dotProduct, mulVec, Fin.sum_univ_two, witnessCauchyGreen_def]
        ring
      rw [hquad]
      rcases fin2_ne_zero_iff hx with h0 | h1
      · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 0 - x 1), sq_nonneg (x 1)]
      · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (x 0 - x 1), sq_nonneg (x 0)]

/-- Exact remapped Jacobians `ΔJ̄₀ = 71/70` and `ΔJ̄₁ = 87/70` in the 2-particle 2-node witness. -/
theorem witness_massRemap_det_values :
    massRemap witnessShape witnessMass (fun r ↦ (witnessDeformationInc r).det) 0 = 71 / 70 ∧
      massRemap witnessShape witnessMass (fun r ↦ (witnessDeformationInc r).det) 1 = 87 / 70 := by
  obtain ⟨hm0, hm1⟩ := witness_nodalMass
  obtain ⟨hd0, hd1⟩ := witnessDeformationInc_det
  constructor <;>
    simp only [massRemap_def, nodalAvg_def, p2gWeighted_def, Fin.sum_univ_two, smul_eq_mul,
      hm0, hm1, hd0, hd1, witnessShape_apply, witnessMass_apply] <;>
    norm_num

/-- Strict oscillation reduction in the 2-particle 2-node 2D witness:
`|ΔJ̄₀ - ΔJ̄₁| = 8/35 < 1 = |ΔJ₀ - ΔJ₁|`. -/
theorem witness_strict_oscillation_reduction :
    |massRemap witnessShape witnessMass (fun r ↦ (witnessDeformationInc r).det) 0 -
        massRemap witnessShape witnessMass (fun r ↦ (witnessDeformationInc r).det) 1| <
      |(witnessDeformationInc 0).det - (witnessDeformationInc 1).det| := by
  obtain ⟨hj0, hj1⟩ := witness_massRemap_det_values
  obtain ⟨hd0, hd1⟩ := witnessDeformationInc_det
  rw [hj0, hj1, hd0, hd1]
  norm_num

/-- Exact mass-weighted conservation of the incremental Jacobian in the 2-particle 2-node 2D
witness. -/
theorem witness_mass_conservation :
    ∑ p : Fin 2,
        witnessMass p *
          massRemap witnessShape witnessMass (fun r ↦ (witnessDeformationInc r).det) p =
      ∑ p : Fin 2, witnessMass p * (witnessDeformationInc p).det := by
  simpa only [smul_eq_mul] using
    sum_mass_mul_massRemap
      (nodalMass_ne_zero_of_ne_zero witnessShape_nonneg witnessMass_pos)
      witnessShape_pou (fun r ↦ (witnessDeformationInc r).det)

/-- Exact determinant identity `det(ΔF̄_p) = ΔJ̄_p` at both particles in the 2D witness. -/
theorem witness_det_fBarGrad (p : Fin 2) :
    (fBarGrad (witnessDeformationInc p)
        (massRemap witnessShape witnessMass (fun r ↦ (witnessDeformationInc r).det) p)).det =
      massRemap witnessShape witnessMass (fun r ↦ (witnessDeformationInc r).det) p :=
  det_fBarGrad (witnessDeformationInc_det_pos p)
    (massRemap_pos witnessShape_nonneg (fun r ↦ (witnessMass_pos r).le)
      (nodalMass_ne_zero_of_ne_zero witnessShape_nonneg witnessMass_pos)
      witnessShape_pou witnessDeformationInc_det_pos p)

/-- The modified F-bar left elastic Cauchy–Green tensor update is strictly symmetric positive
definite at both particles in the 2-particle 2-node 2D witness. -/
theorem witness_modifiedFBarCauchyGreen_posDef (p : Fin 2) :
    (modifiedFBarCauchyGreen witnessDeformationInc witnessShape witnessMass
      witnessCauchyGreen p).PosDef :=
  posDef_modifiedFBarCauchyGreen witnessShape_nonneg (fun r ↦ (witnessMass_pos r).le)
    (nodalMass_ne_zero_of_ne_zero witnessShape_nonneg witnessMass_pos)
    witnessShape_pou witnessDeformationInc_det_pos witnessCauchyGreen_posDef p

end ConcreteWitness2D

end Papers.arxiv_2609_26104
