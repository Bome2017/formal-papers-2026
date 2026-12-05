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

public import PaperLib.NumericalAnalysis.TimeIntegration.Newmark
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.LinearAlgebra.Matrix.SchurComplement

/-!
# Implicit B-Spline MPM Algorithm, Broyden Quasi-Newton Analysis, and Benchmark Bounds

This module formalizes Section 2.4 (Proposed implicit B-spline MPM algorithm, Steps (1)–(11)) and
Section 3 (Numerical examples: Table 1 material parameterizations, discretization counts, shear
strength reduction, and analytical bearing capacity bounds) of Xie, Navas, and López-Querol
(`arXiv:2609.26104`).

## Main declarations

* **Constant-average-acceleration Newmark integration**: `BSplineMPM.newmarkAccelUpdate`,
  `BSplineMPM.newmarkVelUpdate`, `BSplineMPM.outOfBalanceForce`,
  `BSplineMPM.newmarkAccelUpdate_eq_displToAccel`, `BSplineMPM.newmarkVelUpdate_eq_displToVel`,
  `BSplineMPM.newmarkVelUpdate_eq_trapezoidal`, `BSplineMPM.displUpdate_newmarkAccelUpdate`,
  `BSplineMPM.newmark_linear_energy_conservation`, `BSplineMPM.outOfBalanceForce_eq_zero_iff`,
  `BSplineMPM.outOfBalanceForce_mass_zero`.
* **Spatial shape gradient & initial global stiffness**: `BSplineMPM.spatialGrad`,
  `BSplineMPM.spatialGrad_one`, `BSplineMPM.spatialGrad_vecMul_dF`,
  `BSplineMPM.initialGlobalStiffness`, `BSplineMPM.initialGlobalStiffness_mass_zero`,
  `BSplineMPM.isSymm_initialGlobalStiffness`, `BSplineMPM.posSemidef_initialGlobalStiffness`,
  `BSplineMPM.posDef_initialGlobalStiffness`, `BSplineMPM.isUnit_initialGlobalStiffness`.
* **Broyden quasi-Newton update & convergence criterion**: `BSplineMPM.broydenUpdate`,
  `BSplineMPM.broydenUpdate_mulVec_self`, `BSplineMPM.broydenUpdate_mulVec_of_dotProduct_eq_zero`,
  `BSplineMPM.frobenius_norm_sq_broydenUpdate_le`, `BSplineMPM.paperBroydenUpdate`,
  `BSplineMPM.paperBroydenUpdate_eq_broydenUpdate`, `BSplineMPM.paperBroydenUpdate_mulVec_self`,
  `BSplineMPM.isUnit_paperBroydenUpdate_iff`, `BSplineMPM.inv_paperBroydenUpdate`,
  `BSplineMPM.exists_paperBroydenUpdate_not_secant_of_inexact`, `BSplineMPM.convergenceRatio`.
* **Numerical benchmarks, strength reduction & bearing capacity bounds**:
  `BSplineMPM.MaterialParams`, `BSplineMPM.MaterialParams.IsPhysicallyAdmissible`,
  `BSplineMPM.granularCollapseParams`, `BSplineMPM.slopeStabilityParams`,
  `BSplineMPM.stripFootingParams`, `BSplineMPM.stripFooting_isTresca`,
  `BSplineMPM.gridMaterialPointCount`, `BSplineMPM.uniformTimeStepCount`,
  `BSplineMPM.reducedCohesion`, `BSplineMPM.reducedFrictionAngle`,
  `BSplineMPM.normalizedSlopeDispl`, `BSplineMPM.prandtlBound`, `BSplineMPM.meyerhofBound`.

## Source correspondence

Anchored to `NAG-BSMPM.tex`:
* `\label{subsec:24}` Steps (5b), (10a), (10b), (11d) and `\label{sec:3}` quasi-static mass-zero
  reduction: `BSplineMPM.newmarkAccelUpdate`, `BSplineMPM.newmarkVelUpdate`,
  `BSplineMPM.outOfBalanceForce`, `BSplineMPM.newmarkAccelUpdate_eq_displToAccel`,
  `BSplineMPM.newmarkVelUpdate_eq_displToVel`, `BSplineMPM.newmarkVelUpdate_eq_trapezoidal`,
  `BSplineMPM.newmarkVelUpdate_eq_velUpdate`, `BSplineMPM.displUpdate_newmarkAccelUpdate`,
  `BSplineMPM.newmark_linear_energy_conservation`, `BSplineMPM.outOfBalanceForce_eq_zero_iff`,
  `BSplineMPM.outOfBalanceForce_mass_zero`.
* `\label{subsec:24}` Steps (5a), (6) (`k = 0`), (7) and `\label{sec:3}` quasi-static reduction:
  `BSplineMPM.spatialGrad`, `BSplineMPM.spatialGrad_one`, `BSplineMPM.spatialGrad_vecMul_dF`,
  `BSplineMPM.initialGlobalStiffness`, `BSplineMPM.initialGlobalStiffness_mass_zero`,
  `BSplineMPM.initialGlobalStiffness_eq_effectiveMassMatrix`,
  `BSplineMPM.isSymm_initialGlobalStiffness`, `BSplineMPM.posSemidef_initialGlobalStiffness`,
  `BSplineMPM.posDef_initialGlobalStiffness`, `BSplineMPM.isUnit_initialGlobalStiffness`,
  `BSplineMPM.det_initialGlobalStiffness_pos`.
* `\label{subsec:24}` Steps (6) (`k > 0`), (7)–(9): `BSplineMPM.broydenUpdate`,
  `BSplineMPM.broydenUpdate_mulVec`, `BSplineMPM.broydenUpdate_mulVec_self`,
  `BSplineMPM.broydenUpdate_mulVec_of_dotProduct_eq_zero`,
  `BSplineMPM.frobenius_norm_sq_sub_eq_add`, `BSplineMPM.frobenius_norm_sq_broydenUpdate_le`,
  `BSplineMPM.eq_broydenUpdate_of_frobenius_norm_sq_eq`, `BSplineMPM.paperBroydenUpdate`,
  `BSplineMPM.paperBroydenUpdate_eq_broydenUpdate`, `BSplineMPM.paperBroydenUpdate_mulVec_self`,
  `BSplineMPM.paperBroydenUpdate_mulVec_self_eq_iff`,
  `BSplineMPM.paperBroydenUpdate_mulVec_of_dotProduct_eq_zero`,
  `BSplineMPM.isUnit_paperBroydenUpdate_iff`, `BSplineMPM.inv_paperBroydenUpdate`,
  `BSplineMPM.exists_paperBroydenUpdate_not_secant_of_inexact`, `BSplineMPM.convergenceRatio`,
  `BSplineMPM.convergenceRatio_nonneg`, `BSplineMPM.convergenceRatio_self_eq_one`,
  `BSplineMPM.convergenceRatio_eq_zero_of_foob_eq_zero`.
* `\label{sec:3}`, `\label{tab:1}`, `\label{subsec:31}`, `\label{subsec:32}`, `\label{subsec:33}`:
  `BSplineMPM.MaterialParams`, `BSplineMPM.MaterialParams.IsPhysicallyAdmissible`,
  `BSplineMPM.granularCollapseParams`, `BSplineMPM.slopeStabilityParams`,
  `BSplineMPM.stripFootingParams`, `BSplineMPM.isPhysicallyAdmissible_granularCollapseParams`,
  `BSplineMPM.isPhysicallyAdmissible_slopeStabilityParams`,
  `BSplineMPM.isPhysicallyAdmissible_stripFootingParams`, `BSplineMPM.stripFooting_isTresca`,
  `BSplineMPM.gridMaterialPointCount`, `BSplineMPM.uniformTimeStepCount`,
  `BSplineMPM.granularCollapse_gridPatchCount`, `BSplineMPM.granularCollapse_materialPointCount`,
  `BSplineMPM.granularCollapse_stepCount`, `BSplineMPM.slopeStability_dimensionlessCohesion`,
  `BSplineMPM.stripFooting_materialPointCount`,
  `BSplineMPM.reducedCohesion`, `BSplineMPM.reducedCohesion_one`,
  `BSplineMPM.reducedCohesion_nonneg`, `BSplineMPM.reducedCohesion_antitone`,
  `BSplineMPM.reducedCohesion_le_of_le`, `BSplineMPM.reducedFrictionAngle`,
  `BSplineMPM.reducedFrictionAngle_one`, `BSplineMPM.tan_reducedFrictionAngle`,
  `BSplineMPM.reducedFrictionAngle_antitone`, `BSplineMPM.reducedFrictionAngle_le_of_le`,
  `BSplineMPM.reducedFrictionAngle_mem_Ico`, `BSplineMPM.normalizedSlopeDispl`,
  `BSplineMPM.normalizedSlopeDispl_nonneg`, `BSplineMPM.prandtlBound`, `BSplineMPM.meyerhofBound`,
  `BSplineMPM.prandtlBound_pos`, `BSplineMPM.meyerhofBound_pos`,
  `BSplineMPM.prandtlBound_lt_meyerhofBound`, `BSplineMPM.prandtlBound_gt`,
  `BSplineMPM.prandtlBound_lt`, `BSplineMPM.meyerhofBound_gt`, `BSplineMPM.meyerhofBound_lt`.

-/

@[expose] public section

open Matrix
open scoped Matrix

namespace Papers.arxiv_2609_26104

/-! ### Constant-Average-Acceleration Newmark Time Integration -/

section NewmarkTimeIntegration

section VectorUpdates

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Constant-average-acceleration Newmark nodal acceleration update
$a_{n+1} = \frac{4}{\Delta t^2} u - \frac{4}{\Delta t} v_n - a_n$ for an MPM grid reset with
initial nodal displacement $u_n = 0$. -/
noncomputable def newmarkAccelUpdate (dt : ℝ) (u v_n a_n : E) : E :=
  (4 / dt ^ 2) • u - (4 / dt) • v_n - a_n
/-- Function-level unfolding of `BSplineMPM.newmarkAccelUpdate`. -/
lemma newmarkAccelUpdate_def (dt : ℝ) :
    newmarkAccelUpdate (E := E) dt = fun u v_n a_n ↦ (4 / dt ^ 2) • u - (4 / dt) • v_n - a_n := rfl
/-- Pointwise evaluation of `BSplineMPM.newmarkAccelUpdate`. -/
@[grind =] lemma newmarkAccelUpdate_apply (dt : ℝ) (u v_n a_n : E) :
    newmarkAccelUpdate dt u v_n a_n = (4 / dt ^ 2) • u - (4 / dt) • v_n - a_n := rfl
/-- Zero-state evaluation of `BSplineMPM.newmarkAccelUpdate`. -/
@[simp, grind =] lemma newmarkAccelUpdate_zero (dt : ℝ) :
    newmarkAccelUpdate dt (0 : E) 0 0 = 0 := by simp [newmarkAccelUpdate_apply]

/-- Constant-average-acceleration Newmark nodal velocity update
$v_{n+1} = \frac{2}{\Delta t} u - v_n$ for an MPM grid reset with initial nodal displacement
$u_n = 0$. -/
noncomputable def newmarkVelUpdate (dt : ℝ) (u v_n : E) : E := (2 / dt) • u - v_n
/-- Function-level unfolding of `BSplineMPM.newmarkVelUpdate`. -/
lemma newmarkVelUpdate_def (dt : ℝ) :
    newmarkVelUpdate (E := E) dt = fun u v_n ↦ (2 / dt) • u - v_n := rfl
/-- Pointwise evaluation of `BSplineMPM.newmarkVelUpdate`. -/
@[grind =] lemma newmarkVelUpdate_apply (dt : ℝ) (u v_n : E) :
    newmarkVelUpdate dt u v_n = (2 / dt) • u - v_n := rfl
/-- Zero-state evaluation of `BSplineMPM.newmarkVelUpdate`. -/
@[simp, grind =] lemma newmarkVelUpdate_zero (dt : ℝ) :
    newmarkVelUpdate dt (0 : E) 0 = 0 := by simp [newmarkVelUpdate_apply]

/-- For `dt ≠ 0`, `newmarkAccelUpdate` coincides with the displacement-to-acceleration corrector
map `GeneralizedAlphaScheme.displToAccel` of `averageAccelerationScheme dt` from reset displacement
$u_n = 0$. -/
theorem newmarkAccelUpdate_eq_displToAccel {dt : ℝ} (hdt : dt ≠ 0) (u v_n a_n : E) :
    newmarkAccelUpdate dt u v_n a_n =
      (averageAccelerationScheme dt).displToAccel
        ((averageAccelerationScheme dt).displPred 0 v_n a_n) u := by
  have hc1 : (1 : ℝ) / ((1 / 4 : ℝ) * dt ^ 2) = 4 / dt ^ 2 := by field_simp [hdt]
  have hc2 : (4 / dt ^ 2) * dt = 4 / dt := by field_simp [hdt]
  have hc3 : (4 / dt ^ 2) * (dt ^ 2 / 2 * (1 - 2 * (1 / 4 : ℝ))) = 1 := by
    field_simp [hdt]; ring
  rw [newmarkAccelUpdate_apply, GeneralizedAlphaScheme.displToAccel_apply,
    GeneralizedAlphaScheme.displPred_apply, averageAccelerationScheme_beta,
    averageAccelerationScheme_dt, zero_add, hc1, smul_sub, smul_add, smul_smul, smul_smul,
    hc2, hc3, one_smul, sub_add_eq_sub_sub]

/-- For `dt ≠ 0`, `newmarkVelUpdate` coincides with the displacement-to-velocity corrector map
`GeneralizedAlphaScheme.displToVel` of `averageAccelerationScheme dt` from reset displacement
$u_n = 0$. -/
theorem newmarkVelUpdate_eq_displToVel {dt : ℝ} (hdt : dt ≠ 0) (u v_n a_n : E) :
    newmarkVelUpdate dt u v_n =
      (averageAccelerationScheme dt).displToVel
        ((averageAccelerationScheme dt).displPred 0 v_n a_n)
        ((averageAccelerationScheme dt).velPred v_n a_n) u := by
  have hc1 : ((1 / 2 : ℝ) / ((1 / 4 : ℝ) * dt)) = 2 / dt := by field_simp [hdt]; ring
  have hc2 : (2 / dt) * dt = 2 := by field_simp [hdt]
  have hc3 : (2 / dt) * (dt ^ 2 / 2 * (1 - 2 * (1 / 4 : ℝ))) = dt * (1 - (1 / 2 : ℝ)) := by
    field_simp [hdt]; ring
  rw [newmarkVelUpdate_apply, GeneralizedAlphaScheme.displToVel_apply,
    GeneralizedAlphaScheme.displPred_apply, GeneralizedAlphaScheme.velPred_apply,
    averageAccelerationScheme_beta, averageAccelerationScheme_gamma, averageAccelerationScheme_dt,
    zero_add, hc1, smul_sub, smul_add, smul_smul, smul_smul, hc2, hc3]
  have hv : v_n - (2 : ℝ) • v_n = -v_n := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, add_smul, one_smul]; abel
  calc
    (2 / dt) • u - v_n = (2 / dt) • u + (v_n - (2 : ℝ) • v_n) := by rw [hv, sub_eq_add_neg]
    _ = v_n + (dt * (1 - 1 / 2)) • a_n +
        ((2 / dt) • u - ((2 : ℝ) • v_n + (dt * (1 - 1 / 2)) • a_n)) := by abel

/-- Exact trapezoidal velocity consistency: for `dt ≠ 0`, the nodal velocity update equals the
trapezoidal rule $v_n + \frac{\Delta t}{2}(a_n + a_{n+1})$ using `newmarkAccelUpdate`. -/
theorem newmarkVelUpdate_eq_trapezoidal {dt : ℝ} (hdt : dt ≠ 0) (u v_n a_n : E) :
    newmarkVelUpdate dt u v_n = v_n + (dt / 2) • (a_n + newmarkAccelUpdate dt u v_n a_n) := by
  have hc1 : (dt / 2) * (4 / dt ^ 2) = 2 / dt := by field_simp [hdt]; ring
  have hc2 : (dt / 2) * (4 / dt) = 2 := by field_simp [hdt]; ring
  have hcancel : a_n + ((4 / dt ^ 2) • u - (4 / dt) • v_n - a_n) =
      (4 / dt ^ 2) • u - (4 / dt) • v_n := by abel
  have hv : v_n - (2 : ℝ) • v_n = -v_n := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, add_smul, one_smul]; abel
  rw [newmarkVelUpdate_apply, newmarkAccelUpdate_apply, hcancel, smul_sub, smul_smul, smul_smul,
    hc1, hc2]
  calc
    (2 / dt) • u - v_n = (2 / dt) • u + (v_n - (2 : ℝ) • v_n) := by rw [hv, sub_eq_add_neg]
    _ = v_n + ((2 / dt) • u - (2 : ℝ) • v_n) := by abel

/-- For `dt ≠ 0`, `newmarkVelUpdate` agrees with `GeneralizedAlphaScheme.velUpdate` of
`averageAccelerationScheme dt` evaluated at `newmarkAccelUpdate`. -/
theorem newmarkVelUpdate_eq_velUpdate {dt : ℝ} (hdt : dt ≠ 0) (u v_n a_n : E) :
    newmarkVelUpdate dt u v_n =
      (averageAccelerationScheme dt).velUpdate v_n a_n (newmarkAccelUpdate dt u v_n a_n) := by
  have htrap := velUpdate_averageAccelerationScheme_sub dt v_n a_n (newmarkAccelUpdate dt u v_n a_n)
  rw [newmarkVelUpdate_eq_trapezoidal hdt u v_n a_n, ← htrap]
  abel

/-- Recovering the incremental displacement: substituting `newmarkAccelUpdate` into
`GeneralizedAlphaScheme.displUpdate` of `averageAccelerationScheme dt` from $u_n = 0$ returns `u`.
-/
theorem displUpdate_newmarkAccelUpdate {dt : ℝ} (hdt : dt ≠ 0) (u v_n a_n : E) :
    (averageAccelerationScheme dt).displUpdate 0 v_n a_n (newmarkAccelUpdate dt u v_n a_n) = u := by
  have hbeta : (averageAccelerationScheme dt).beta ≠ 0 := by
    rw [averageAccelerationScheme_beta]; norm_num
  have hdt' : (averageAccelerationScheme dt).dt ≠ 0 := by
    rw [averageAccelerationScheme_dt]; exact hdt
  rw [(averageAccelerationScheme dt).displUpdate_eq_displCorr_displPred,
    newmarkAccelUpdate_eq_displToAccel hdt,
    (averageAccelerationScheme dt).displCorr_displToAccel hbeta hdt']

/-- Shifting the starting displacement by `u_n`: substituting `newmarkAccelUpdate dt du v_n a_n`
into `GeneralizedAlphaScheme.displUpdate` from `u_n` produces `u_n + du`. -/
theorem displUpdate_add_newmarkAccelUpdate {dt : ℝ} (hdt : dt ≠ 0) (u_n du v_n a_n : E) :
    (averageAccelerationScheme dt).displUpdate u_n v_n a_n (newmarkAccelUpdate dt du v_n a_n) =
      u_n + du := by
  have h0 := displUpdate_newmarkAccelUpdate hdt du v_n a_n
  rw [GeneralizedAlphaScheme.displUpdate_apply] at h0 ⊢
  rw [zero_add] at h0
  rw [add_assoc, h0]

end VectorUpdates

section EquilibriumAndEnergy

variable {ι : Type*} [Fintype ι]

/-- **Unconditional discrete mechanical energy conservation** for an undamped linear system
$M a_k + K u_k = 0$ integrated with `newmarkAccelUpdate` and `newmarkVelUpdate` on an incremental
displacement `du` (so $u_{n+1} = u_n + \mathrm{du}$), for symmetric mass $M$ and stiffness $K$ and
any nonzero step size `dt`. -/
theorem newmark_linear_energy_conservation {M K : Matrix ι ι ℝ}
    (hM : M.IsSymm) (hK : K.IsSymm) {dt : ℝ} (hdt : dt ≠ 0)
    {u_n v_n a_n du : ι → ℝ}
    (hbal_n : M *ᵥ a_n + K *ᵥ u_n = 0)
    (hbal_n1 : M *ᵥ newmarkAccelUpdate dt du v_n a_n + K *ᵥ (u_n + du) = 0) :
    discreteMechanicalEnergy M K (u_n + du) (newmarkVelUpdate dt du v_n) =
      discreteMechanicalEnergy M K u_n v_n :=
  discreteMechanicalEnergy_averageAccelerationScheme_eq_of_damping_zero hM hK dt
    (displUpdate_add_newmarkAccelUpdate hdt u_n du v_n a_n).symm
    (newmarkVelUpdate_eq_velUpdate hdt du v_n a_n)
    hbal_n hbal_n1

/-- Global nodal out-of-balance force vector
$\mathbf{F}_{\mathrm{oob}} = \mathbf{F}_{\mathrm{ext}} - \mathbf{F}_{\mathrm{int}} -
\mathbf{M}\,a_{\mathrm{Newmark}}(\Delta t, u, v_n, a_n)$. -/
noncomputable def outOfBalanceForce (dt : ℝ) (M : Matrix ι ι ℝ)
    (fext fint u v_n a_n : ι → ℝ) : ι → ℝ :=
  fext - fint - M *ᵥ newmarkAccelUpdate dt u v_n a_n
/-- Function-level unfolding of `BSplineMPM.outOfBalanceForce`. -/
lemma outOfBalanceForce_def (dt : ℝ) (M : Matrix ι ι ℝ) :
    outOfBalanceForce dt M = fun fext fint u v_n a_n ↦
      fext - fint - M *ᵥ newmarkAccelUpdate dt u v_n a_n := rfl
/-- Pointwise evaluation of `BSplineMPM.outOfBalanceForce`. -/
@[grind =] lemma outOfBalanceForce_apply (dt : ℝ) (M : Matrix ι ι ℝ)
    (fext fint u v_n a_n : ι → ℝ) :
    outOfBalanceForce dt M fext fint u v_n a_n =
      fext - fint - M *ᵥ newmarkAccelUpdate dt u v_n a_n := rfl

/-- Dynamic equilibrium characterization: the out-of-balance force vanishes if and only if
$\mathbf{M} a_{n+1} + \mathbf{F}_{\mathrm{int}} = \mathbf{F}_{\mathrm{ext}}$. -/
theorem outOfBalanceForce_eq_zero_iff (dt : ℝ) (M : Matrix ι ι ℝ)
    (fext fint u v_n a_n : ι → ℝ) :
    outOfBalanceForce dt M fext fint u v_n a_n = 0 ↔
      M *ᵥ newmarkAccelUpdate dt u v_n a_n + fint = fext := by
  rw [outOfBalanceForce_apply, sub_eq_zero, sub_eq_iff_eq_add, add_comm]
  exact eq_comm

/-- Quasi-static reduction: setting the nodal mass matrix to zero reduces the out-of-balance force
to the static residual $\mathbf{F}_{\mathrm{ext}} - \mathbf{F}_{\mathrm{int}}$. -/
@[simp, grind =]
theorem outOfBalanceForce_mass_zero (dt : ℝ) (fext fint u v_n a_n : ι → ℝ) :
    outOfBalanceForce dt (0 : Matrix ι ι ℝ) fext fint u v_n a_n = fext - fint := by
  simp [outOfBalanceForce_apply]

end EquilibriumAndEnergy

end NewmarkTimeIntegration

/-! ### Spatial Shape Gradient and Initial Global Stiffness Assembly -/

section SpatialGradientAndStiffness

/-- Updated spatial shape-function gradient $\nabla_x N = \nabla N \, [\Delta \mathbf{F}]^{-1}$
computed from the reference gradient `gradN` and incremental deformation gradient `dF`. -/
noncomputable def spatialGrad {d : ℕ} (gradN : Fin d → ℝ)
    (dF : Matrix (Fin d) (Fin d) ℝ) : Fin d → ℝ := gradN ᵥ* dF⁻¹
/-- Function-level unfolding of `BSplineMPM.spatialGrad`. -/
lemma spatialGrad_def {d : ℕ} :
    spatialGrad (d := d) = fun gradN dF ↦ gradN ᵥ* dF⁻¹ := rfl
/-- Pointwise evaluation of `BSplineMPM.spatialGrad`. -/
@[grind =] lemma spatialGrad_apply {d : ℕ} (gradN : Fin d → ℝ) (dF : Matrix (Fin d) (Fin d) ℝ) :
    spatialGrad gradN dF = gradN ᵥ* dF⁻¹ := rfl

/-- At the identity incremental deformation gradient $\Delta \mathbf{F} = \mathbf{I}$, the spatial
gradient coincides with the reference gradient $\nabla N$. -/
@[simp, grind =]
theorem spatialGrad_one {d : ℕ} (gradN : Fin d → ℝ) :
    spatialGrad gradN (1 : Matrix (Fin d) (Fin d) ℝ) = gradN := by
  rw [spatialGrad_apply, inv_one, Matrix.vecMul_one]

/-- Pullback consistency of the spatial gradient: whenever $\det(\Delta \mathbf{F}) \ne 0$,
right-multiplying `spatialGrad gradN dF` by $\Delta \mathbf{F}$ recovers `gradN`. -/
theorem spatialGrad_vecMul_dF {d : ℕ} (gradN : Fin d → ℝ) {dF : Matrix (Fin d) (Fin d) ℝ}
    (hdF : dF.det ≠ 0) :
    spatialGrad gradN dF ᵥ* dF = gradN := by
  rw [spatialGrad_apply, Matrix.vecMul_vecMul,
    Matrix.nonsing_inv_mul dF (isUnit_iff_ne_zero.mpr hdF), Matrix.vecMul_one]

section StiffnessAssembly

variable {ι s P : Type*} [Fintype s] [Fintype P]

/-- Initial global tangent stiffness matrix at quasi-Newton iteration $k = 0$:
$\mathbf{K}^0 = \frac{4}{\Delta t^2}\mathbf{M} + \sum_{p} V_p \mathbf{G}_p^\top \mathbf{D}_p
\mathbf{G}_p$. -/
noncomputable def initialGlobalStiffness (dt : ℝ) (M : Matrix ι ι ℝ) (G : P → Matrix s ι ℝ)
    (D : P → Matrix s s ℝ) (V : P → ℝ) : Matrix ι ι ℝ :=
  (4 / dt ^ 2) • M + ∑ p, V p • ((G p)ᵀ * D p * G p)
/-- Function-level unfolding of `BSplineMPM.initialGlobalStiffness`. -/
lemma initialGlobalStiffness_def (dt : ℝ) (M : Matrix ι ι ℝ) (G : P → Matrix s ι ℝ)
    (D : P → Matrix s s ℝ) (V : P → ℝ) :
    initialGlobalStiffness dt M G D V = (4 / dt ^ 2) • M + ∑ p, V p • ((G p)ᵀ * D p * G p) := rfl
/-- Entrywise evaluation of `BSplineMPM.initialGlobalStiffness`. -/
@[grind =] lemma initialGlobalStiffness_apply (dt : ℝ) (M : Matrix ι ι ℝ) (G : P → Matrix s ι ℝ)
    (D : P → Matrix s s ℝ) (V : P → ℝ) (i j : ι) :
    initialGlobalStiffness dt M G D V i j =
      (4 / dt ^ 2) * M i j + ∑ p, V p * ((G p)ᵀ * D p * G p) i j := by
  simp [initialGlobalStiffness_def, Matrix.sum_apply]

/-- Quasi-static reduction of the initial global stiffness matrix: setting $\mathbf{M} = 0$ leaves
the purely material stiffness assembly $\sum_p V_p \mathbf{G}_p^\top \mathbf{D}_p \mathbf{G}_p$. -/
@[simp, grind =]
theorem initialGlobalStiffness_mass_zero (dt : ℝ) (G : P → Matrix s ι ℝ)
    (D : P → Matrix s s ℝ) (V : P → ℝ) :
    initialGlobalStiffness dt (0 : Matrix ι ι ℝ) G D V = ∑ p, V p • ((G p)ᵀ * D p * G p) := by
  simp [initialGlobalStiffness_def]

/-- Equivalence with the undamped constant-average-acceleration effective mass operator
`GeneralizedAlphaScheme.effectiveMassMatrix` applied to the assembled elastic stiffness matrix. -/
theorem initialGlobalStiffness_eq_effectiveMassMatrix (dt : ℝ) (M : Matrix ι ι ℝ)
    (G : P → Matrix s ι ℝ) (D : P → Matrix s s ℝ) (V : P → ℝ) :
    initialGlobalStiffness dt M G D V =
      (averageAccelerationScheme dt).effectiveMassMatrix M 0
        (∑ p, V p • ((G p)ᵀ * D p * G p)) := by
  simp only [initialGlobalStiffness_def, GeneralizedAlphaScheme.effectiveMassMatrix_apply,
    averageAccelerationScheme_alphaM, averageAccelerationScheme_alphaF,
    averageAccelerationScheme_beta, averageAccelerationScheme_dt, sub_zero, one_smul, smul_zero,
    add_zero]
  congr 2
  by_cases hdt : dt = 0
  · simp [hdt]
  · field_simp [hdt]

/-- Symmetry of the assembled initial global stiffness matrix whenever $\mathbf{M}$ and every
material tangent modulus $\mathbf{D}_p$ are symmetric. -/
theorem isSymm_initialGlobalStiffness (dt : ℝ) {M : Matrix ι ι ℝ} (hM : M.IsSymm)
    (G : P → Matrix s ι ℝ) {D : P → Matrix s s ℝ} (hD : ∀ p, (D p).IsSymm) (V : P → ℝ) :
    (initialGlobalStiffness dt M G D V).IsSymm := by
  rw [IsSymm, initialGlobalStiffness_def, Matrix.transpose_add, Matrix.transpose_smul, hM.eq,
    Matrix.transpose_sum]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    (hD p).eq, Matrix.mul_assoc]

/-- Positive semidefiniteness of the assembled initial global stiffness matrix whenever
$\mathbf{M}$ and every $\mathbf{D}_p$ are positive semidefinite and every particle volume $V_p$ is
nonnegative. -/
theorem posSemidef_initialGlobalStiffness [Finite ι] (dt : ℝ) {M : Matrix ι ι ℝ}
    (hM : M.PosSemidef) (G : P → Matrix s ι ℝ) {D : P → Matrix s s ℝ}
    (hD : ∀ p, (D p).PosSemidef) {V : P → ℝ} (hV : ∀ p, 0 ≤ V p) :
    (initialGlobalStiffness dt M G D V).PosSemidef := by
  rw [initialGlobalStiffness_def]
  refine (hM.smul (by positivity)).add (Matrix.posSemidef_sum Finset.univ fun p _ ↦ ?_)
  have hterm : ((G p)ᵀ * D p * G p).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (hD p).conjTranspose_mul_mul_same (G p)
  exact hterm.smul (hV p)

/-- **Strict positive definiteness of the initial global stiffness matrix**: when $\mathbf{M}$ is
positive definite, every material modulus $\mathbf{D}_p$ is positive semidefinite, every volume
$V_p \ge 0$, and $\Delta t \ne 0$, the initial global stiffness matrix is positive definite. -/
theorem posDef_initialGlobalStiffness [Finite ι] {dt : ℝ} (hdt : dt ≠ 0) {M : Matrix ι ι ℝ}
    (hM : M.PosDef) (G : P → Matrix s ι ℝ) {D : P → Matrix s s ℝ}
    (hD : ∀ p, (D p).PosSemidef) {V : P → ℝ} (hV : ∀ p, 0 ≤ V p) :
    (initialGlobalStiffness dt M G D V).PosDef := by
  rw [initialGlobalStiffness_def]
  have hcoeff : 0 < 4 / dt ^ 2 := div_pos (by norm_num) (sq_pos_of_ne_zero hdt)
  refine (hM.smul hcoeff).add_posSemidef (Matrix.posSemidef_sum Finset.univ fun p _ ↦ ?_)
  have hterm : ((G p)ᵀ * D p * G p).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (hD p).conjTranspose_mul_mul_same (G p)
  exact hterm.smul (hV p)

/-- Invertibility (unique solvability of the initial quasi-Newton linear system) of
`initialGlobalStiffness` under positive definite $\mathbf{M}$, positive semidefinite
$\mathbf{D}_p$, nonnegative volumes $V_p$, and $\Delta t \ne 0$. -/
theorem isUnit_initialGlobalStiffness [Fintype ι] [DecidableEq ι] {dt : ℝ} (hdt : dt ≠ 0)
    {M : Matrix ι ι ℝ} (hM : M.PosDef) (G : P → Matrix s ι ℝ) {D : P → Matrix s s ℝ}
    (hD : ∀ p, (D p).PosSemidef) {V : P → ℝ} (hV : ∀ p, 0 ≤ V p) :
    IsUnit (initialGlobalStiffness dt M G D V) :=
  (posDef_initialGlobalStiffness hdt hM G hD hV).isUnit

/-- Strict positivity of the determinant of `initialGlobalStiffness` under positive definite
$\mathbf{M}$, positive semidefinite $\mathbf{D}_p$, nonnegative volumes $V_p$, and $\Delta t \ne 0$.
-/
theorem det_initialGlobalStiffness_pos [Fintype ι] [DecidableEq ι] {dt : ℝ} (hdt : dt ≠ 0)
    {M : Matrix ι ι ℝ} (hM : M.PosDef) (G : P → Matrix s ι ℝ) {D : P → Matrix s s ℝ}
    (hD : ∀ p, (D p).PosSemidef) {V : P → ℝ} (hV : ∀ p, 0 ≤ V p) :
    0 < (initialGlobalStiffness dt M G D V).det :=
  (posDef_initialGlobalStiffness hdt hM G hD hV).det_pos

end StiffnessAssembly

end SpatialGradientAndStiffness

/-! ### Broyden Quasi-Newton Stiffness Update and Secant Analysis -/

section BroydenQuasiNewton

variable {ι : Type*} [Fintype ι]

private lemma dotProduct_self_pos_of_ne_zero {v : ι → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ v := by
  simpa only [star_trivial] using (dotProduct_self_star_pos_iff (v := v)).mpr hv

/-- General good-Broyden rank-one stiffness update
$\mathbf{K}^+ = \mathbf{K} + \frac{1}{s \cdot s}(y - \mathbf{K} s) s^\top$. -/
noncomputable def broydenUpdate (K : Matrix ι ι ℝ) (s y : ι → ℝ) : Matrix ι ι ℝ :=
  K + (1 / (s ⬝ᵥ s)) • Matrix.vecMulVec (y - K *ᵥ s) s
/-- Definitional unfolding of `BSplineMPM.broydenUpdate`. -/
lemma broydenUpdate_def (K : Matrix ι ι ℝ) (s y : ι → ℝ) :
    broydenUpdate K s y = K + (1 / (s ⬝ᵥ s)) • Matrix.vecMulVec (y - K *ᵥ s) s := rfl
/-- Entrywise evaluation of `BSplineMPM.broydenUpdate`. -/
@[simp, grind =] lemma broydenUpdate_apply (K : Matrix ι ι ℝ) (s y : ι → ℝ) (i j : ι) :
    broydenUpdate K s y i j = K i j + (1 / (s ⬝ᵥ s)) * ((y - K *ᵥ s) i * s j) := rfl

/-- Matrix-vector action of `BSplineMPM.broydenUpdate`. -/
theorem broydenUpdate_mulVec (K : Matrix ι ι ℝ) (s y v : ι → ℝ) :
    broydenUpdate K s y *ᵥ v = K *ᵥ v + ((s ⬝ᵥ v) / (s ⬝ᵥ s)) • (y - K *ᵥ s) := by
  rw [broydenUpdate_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec,
    op_smul_eq_smul, smul_smul, one_div, inv_mul_eq_div]

/-- **Broyden exact secant equation**: for every nonzero step `s ≠ 0`,
`broydenUpdate K s y *ᵥ s = y`. -/
theorem broydenUpdate_mulVec_self (K : Matrix ι ι ℝ) {s : ι → ℝ} (hs : s ≠ 0) (y : ι → ℝ) :
    broydenUpdate K s y *ᵥ s = y := by
  have hss : s ⬝ᵥ s ≠ 0 := (dotProduct_self_pos_of_ne_zero hs).ne'
  rw [broydenUpdate_mulVec, div_self hss, one_smul, add_sub_cancel]

/-- **Broyden orthogonal invariance**: on any vector `v` orthogonal to `s`, `broydenUpdate K s y`
agrees with `K`. -/
theorem broydenUpdate_mulVec_of_dotProduct_eq_zero (K : Matrix ι ι ℝ) {s v : ι → ℝ}
    (hv : s ⬝ᵥ v = 0) (y : ι → ℝ) :
    broydenUpdate K s y *ᵥ v = K *ᵥ v := by
  rw [broydenUpdate_mulVec, hv, zero_div, zero_smul, add_zero]

section FrobeniusOptimality

open scoped Matrix.Norms.Frobenius RealInnerProductSpace

/-- **Frobenius Pythagorean decomposition for Broyden's update**: for any matrix `B` satisfying the
secant equation `B *ᵥ s = y` with `s ≠ 0`, the update `broydenUpdate K s y - K` is Frobenius-
orthogonal to `B - broydenUpdate K s y`, yielding
$\|B - K\|_F^2 = \|K^+ - K\|_F^2 + \|B - K^+\|_F^2$. -/
theorem frobenius_norm_sq_sub_eq_add (K B : Matrix ι ι ℝ) {s y : ι → ℝ}
    (hs : s ≠ 0) (hB : B *ᵥ s = y) :
    ‖B - K‖ ^ 2 = ‖broydenUpdate K s y - K‖ ^ 2 + ‖B - broydenUpdate K s y‖ ^ 2 := by
  set Kplus : Matrix ι ι ℝ := broydenUpdate K s y
  set Δ₁ : Matrix ι ι ℝ := Kplus - K
  set E : Matrix ι ι ℝ := B - Kplus
  have hEs : E *ᵥ s = 0 := by
    rw [Matrix.sub_mulVec, hB, broydenUpdate_mulVec_self K hs y, sub_self]
  have hΔ₁ : Δ₁ = (1 / (s ⬝ᵥ s)) • Matrix.vecMulVec (y - K *ᵥ s) s := by
    simp [Δ₁, Kplus, broydenUpdate_def]
  have horth : ⟪Δ₁, E⟫ = 0 := by
    rw [Matrix.frobenius_real_inner_eq_sum_mul, hΔ₁]
    have hrewrite :
        ∑ i, ∑ j, (((1 / (s ⬝ᵥ s)) • Matrix.vecMulVec (y - K *ᵥ s) s) i j * E i j) =
          (1 / (s ⬝ᵥ s)) * ∑ i, (y - K *ᵥ s) i * (E *ᵥ s) i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, mulVec, dotProduct,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hrewrite, hEs]
    simp
  have hdecomp : B - K = Δ₁ + E := by
    dsimp only [Δ₁, E]; abel
  rw [hdecomp, norm_add_sq_real, horth]
  ring

/-- **Broyden minimal Frobenius-norm update theorem**: among all matrices `B` satisfying the secant
equation `B *ᵥ s = y` (`s ≠ 0`), `broydenUpdate K s y` uniquely minimizes the Frobenius change
$\|B - K\|_F^2$. -/
theorem frobenius_norm_sq_broydenUpdate_le (K B : Matrix ι ι ℝ) {s y : ι → ℝ}
    (hs : s ≠ 0) (hB : B *ᵥ s = y) :
    ‖broydenUpdate K s y - K‖ ^ 2 ≤ ‖B - K‖ ^ 2 := by
  rw [frobenius_norm_sq_sub_eq_add K B hs hB]
  linarith [sq_nonneg ‖B - broydenUpdate K s y‖]

/-- **Uniqueness of the Frobenius-minimal secant update**: any secant matrix `B` achieving the same
Frobenius change as `broydenUpdate K s y` equals `broydenUpdate K s y`. -/
theorem eq_broydenUpdate_of_frobenius_norm_sq_eq (K B : Matrix ι ι ℝ) {s y : ι → ℝ}
    (hs : s ≠ 0) (hB : B *ᵥ s = y)
    (heq : ‖B - K‖ ^ 2 = ‖broydenUpdate K s y - K‖ ^ 2) :
    B = broydenUpdate K s y := by
  have hpyth := frobenius_norm_sq_sub_eq_add K B hs hB
  have hsq : ‖B - broydenUpdate K s y‖ ^ 2 = 0 := by linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))

end FrobeniusOptimality

/-- Simplified residual-only Broyden update
$\mathbf{K}^+ = \mathbf{K} - \frac{1}{\delta u \cdot \delta u}\,\mathbf{F}_{\mathrm{oob}}^+
(\delta u)^\top$ used for $k > 0$ in the implicit B-spline MPM algorithm. -/
noncomputable def paperBroydenUpdate (K : Matrix ι ι ℝ) (du foobNext : ι → ℝ) : Matrix ι ι ℝ :=
  K - (1 / (du ⬝ᵥ du)) • Matrix.vecMulVec foobNext du
/-- Definitional unfolding of `BSplineMPM.paperBroydenUpdate`. -/
lemma paperBroydenUpdate_def (K : Matrix ι ι ℝ) (du foobNext : ι → ℝ) :
    paperBroydenUpdate K du foobNext = K - (1 / (du ⬝ᵥ du)) • Matrix.vecMulVec foobNext du := rfl
/-- Entrywise evaluation of `BSplineMPM.paperBroydenUpdate`. -/
@[simp, grind =] lemma paperBroydenUpdate_apply (K : Matrix ι ι ℝ) (du foobNext : ι → ℝ) (i j : ι) :
    paperBroydenUpdate K du foobNext i j = K i j - (1 / (du ⬝ᵥ du)) * (foobNext i * du j) := rfl

/-- **Exact equivalence with general Broyden update**: whenever the prior linear solve
$\mathbf{K} \delta u = \mathbf{F}_{\mathrm{oob}}^{\mathrm{prev}}$ holds, `paperBroydenUpdate`
coincides identically with `broydenUpdate K du (foobPrev - foobNext)`. -/
theorem paperBroydenUpdate_eq_broydenUpdate {K : Matrix ι ι ℝ} {du foobPrev : ι → ℝ}
    (hsolve : K *ᵥ du = foobPrev) (foobNext : ι → ℝ) :
    paperBroydenUpdate K du foobNext = broydenUpdate K du (foobPrev - foobNext) := by
  ext i j
  have hres : (foobPrev - foobNext - K *ᵥ du) i = -foobNext i := by
    rw [hsolve]; simp
  simp only [paperBroydenUpdate_apply, broydenUpdate_apply, hres]
  ring

/-- Exact secant property of `paperBroydenUpdate` when
$\mathbf{K}\delta u = \mathbf{F}_{\mathrm{oob}}^{\mathrm{prev}}$ and $\delta u \ne 0$. -/
theorem paperBroydenUpdate_mulVec_self {K : Matrix ι ι ℝ} {du foobPrev : ι → ℝ}
    (hsolve : K *ᵥ du = foobPrev) (hdu : du ≠ 0) (foobNext : ι → ℝ) :
    paperBroydenUpdate K du foobNext *ᵥ du = foobPrev - foobNext := by
  rw [paperBroydenUpdate_eq_broydenUpdate hsolve, broydenUpdate_mulVec_self K hdu]

/-- Exact characterization of the secant condition for `paperBroydenUpdate`: for `du ≠ 0`,
`paperBroydenUpdate K du foobNext *ᵥ du = foobPrev - foobNext` holds if and only if
`K *ᵥ du = foobPrev`. -/
theorem paperBroydenUpdate_mulVec_self_eq_iff (K : Matrix ι ι ℝ) {du : ι → ℝ} (hdu : du ≠ 0)
    (foobPrev foobNext : ι → ℝ) :
    paperBroydenUpdate K du foobNext *ᵥ du = foobPrev - foobNext ↔ K *ᵥ du = foobPrev := by
  have hdd : du ⬝ᵥ du ≠ 0 := (dotProduct_self_pos_of_ne_zero hdu).ne'
  have hmul : paperBroydenUpdate K du foobNext *ᵥ du = K *ᵥ du - foobNext := by
    rw [paperBroydenUpdate_def, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec,
      op_smul_eq_smul, smul_smul, one_div, inv_mul_cancel₀ hdd, one_smul]
  rw [hmul, sub_left_inj]

/-- Orthogonal invariance of `paperBroydenUpdate`: directions orthogonal to `du` are preserved. -/
theorem paperBroydenUpdate_mulVec_of_dotProduct_eq_zero (K : Matrix ι ι ℝ) {du v : ι → ℝ}
    (hv : du ⬝ᵥ v = 0) (foobNext : ι → ℝ) :
    paperBroydenUpdate K du foobNext *ᵥ v = K *ᵥ v := by
  rw [paperBroydenUpdate_def, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec,
    hv, op_smul_eq_smul, zero_smul, smul_zero, sub_zero]

private lemma paperBroydenUpdate_eq_add_vecMulVec (K : Matrix ι ι ℝ) (du foobNext : ι → ℝ) :
    paperBroydenUpdate K du foobNext =
      K + Matrix.vecMulVec ((-(1 / (du ⬝ᵥ du))) • foobNext) du := by
  ext i j
  simp only [paperBroydenUpdate_apply, Matrix.add_apply, Matrix.vecMulVec_apply, Pi.smul_apply,
    smul_eq_mul]
  ring

section ShermanMorrison

variable [DecidableEq ι]

private lemma shermanMorrison_denom_eq (K : Matrix ι ι ℝ) {du : ι → ℝ} (hdu : du ≠ 0)
    (foobNext : ι → ℝ) :
    1 + du ⬝ᵥ (K⁻¹ *ᵥ ((-(1 / (du ⬝ᵥ du))) • foobNext)) =
      (du ⬝ᵥ (du - K⁻¹ *ᵥ foobNext)) / (du ⬝ᵥ du) := by
  have hdd : du ⬝ᵥ du ≠ 0 := (dotProduct_self_pos_of_ne_zero hdu).ne'
  rw [Matrix.mulVec_smul, dotProduct_smul, dotProduct_sub, smul_eq_mul]
  field_simp [hdd]
  ring

/-- **Sherman–Morrison invertibility criterion for `paperBroydenUpdate`**: when `K` is invertible
and `du ≠ 0`, `paperBroydenUpdate K du foobNext` is invertible if and only if
$\delta u \cdot (\delta u - \mathbf{K}^{-1} \mathbf{F}_{\mathrm{oob}}^+) \ne 0$. -/
theorem isUnit_paperBroydenUpdate_iff {K : Matrix ι ι ℝ} (hK : IsUnit K)
    {du : ι → ℝ} (hdu : du ≠ 0) (foobNext : ι → ℝ) :
    IsUnit (paperBroydenUpdate K du foobNext) ↔ du ⬝ᵥ (du - K⁻¹ *ᵥ foobNext) ≠ 0 := by
  have hdd : du ⬝ᵥ du ≠ 0 := (dotProduct_self_pos_of_ne_zero hdu).ne'
  rw [paperBroydenUpdate_eq_add_vecMulVec, Matrix.isUnit_add_vecMulVec_iff K hK,
    shermanMorrison_denom_eq K hdu foobNext, isUnit_iff_ne_zero, div_ne_zero_iff]
  simp [hdd]

/-- **Sherman–Morrison inverse formula for `paperBroydenUpdate`**: when `K` is invertible,
`du ≠ 0`, and $\delta u \cdot (\delta u - \mathbf{K}^{-1} \mathbf{F}_{\mathrm{oob}}^+) \ne 0$,
$(\mathbf{K}^+)^{-1} = \mathbf{K}^{-1} +
\frac{1}{\delta u \cdot (\delta u - \mathbf{K}^{-1}\mathbf{F}_{\mathrm{oob}}^+)}
(\mathbf{K}^{-1}\mathbf{F}_{\mathrm{oob}}^+)(\delta u^\top \mathbf{K}^{-1})$. -/
theorem inv_paperBroydenUpdate {K : Matrix ι ι ℝ} (hK : IsUnit K)
    {du : ι → ℝ} (hdu : du ≠ 0) {foobNext : ι → ℝ}
    (hden : du ⬝ᵥ (du - K⁻¹ *ᵥ foobNext) ≠ 0) :
    (paperBroydenUpdate K du foobNext)⁻¹ =
      K⁻¹ + (1 / (du ⬝ᵥ (du - K⁻¹ *ᵥ foobNext))) •
        Matrix.vecMulVec (K⁻¹ *ᵥ foobNext) (du ᵥ* K⁻¹) := by
  have hdd : du ⬝ᵥ du ≠ 0 := (dotProduct_self_pos_of_ne_zero hdu).ne'
  have hδ : IsUnit (1 + du ⬝ᵥ (K⁻¹ *ᵥ ((-(1 / (du ⬝ᵥ du))) • foobNext))) := by
    rw [shermanMorrison_denom_eq K hdu foobNext, isUnit_iff_ne_zero]
    exact div_ne_zero hden hdd
  rw [paperBroydenUpdate_eq_add_vecMulVec, Matrix.inv_add_vecMulVec K hK _ du hδ,
    shermanMorrison_denom_eq K hdu foobNext, Ring.inverse_eq_inv', Matrix.mulVec_smul,
    Matrix.smul_vecMulVec, smul_smul]
  have hc : -(((du ⬝ᵥ (du - K⁻¹ *ᵥ foobNext)) / (du ⬝ᵥ du))⁻¹ * -(1 / (du ⬝ᵥ du))) =
      1 / (du ⬝ᵥ (du - K⁻¹ *ᵥ foobNext)) := by
    field_simp [hdd, hden]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [sub_eq_add_neg, ← neg_mul, hc]

end ShermanMorrison

/-- **Erratum witness (inexact base matrix violates secant equation)**: concrete non-degenerate
`Fin 2` counterexample showing that if the base stiffness matrix `K` fails `K *ᵥ du = foobPrev`
(for example, if `K` is taken from the previous time step rather than quasi-Newton iterate `k - 1`),
then `paperBroydenUpdate K du foobNext` fails the secant equation
`K⁺ *ᵥ du = foobPrev - foobNext`. -/
theorem exists_paperBroydenUpdate_not_secant_of_inexact :
    ∃ (K : Matrix (Fin 2) (Fin 2) ℝ) (du foobPrev foobNext : Fin 2 → ℝ),
      K.PosDef ∧ du ≠ 0 ∧ foobPrev ≠ 0 ∧ foobNext ≠ 0 ∧
        K *ᵥ du ≠ foobPrev ∧
        paperBroydenUpdate K du foobNext *ᵥ du ≠ foobPrev - foobNext := by
  let K : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let du : Fin 2 → ℝ := ![1, 0]
  let foobPrev : Fin 2 → ℝ := ![1, 0]
  let foobNext : Fin 2 → ℝ := ![1 / 2, 0]
  have hK : K.PosDef := Matrix.PosDef.one.smul (by norm_num)
  have hdu : du ≠ 0 := fun h ↦ by have h0 := congr_fun h 0; simp [du] at h0
  have hprev : foobPrev ≠ 0 := fun h ↦ by have h0 := congr_fun h 0; simp [foobPrev] at h0
  have hnext : foobNext ≠ 0 := fun h ↦ by have h0 := congr_fun h 0; norm_num [foobNext] at h0
  have hinexact : K *ᵥ du ≠ foobPrev := by
    intro h
    have h0 := congr_fun h 0
    simp only [K, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, du, foobPrev,
      Matrix.cons_val_zero] at h0
    norm_num at h0
  refine ⟨K, du, foobPrev, foobNext, hK, hdu, hprev, hnext, hinexact, ?_⟩
  rw [ne_eq, paperBroydenUpdate_mulVec_self_eq_iff K hdu]
  exact hinexact

/-- Energy convergence criterion ratio
$f^{k+1} = |\delta u^{k+1} \cdot \mathbf{F}_{\mathrm{oob}}^{k+1}| /
|\delta u^{1} \cdot \mathbf{F}_{\mathrm{oob}}^{1}|$ for the quasi-Newton loop. -/
noncomputable def convergenceRatio (du foob du₁ foob₁ : ι → ℝ) : ℝ :=
  |du ⬝ᵥ foob| / |du₁ ⬝ᵥ foob₁|
/-- Function-level unfolding of `BSplineMPM.convergenceRatio`. -/
lemma convergenceRatio_def :
    convergenceRatio (ι := ι) = fun du foob du₁ foob₁ ↦ |du ⬝ᵥ foob| / |du₁ ⬝ᵥ foob₁| := rfl
/-- Pointwise evaluation of `BSplineMPM.convergenceRatio`. -/
@[grind =] lemma convergenceRatio_apply (du foob du₁ foob₁ : ι → ℝ) :
    convergenceRatio du foob du₁ foob₁ = |du ⬝ᵥ foob| / |du₁ ⬝ᵥ foob₁| := rfl

/-- Nonnegativity of `BSplineMPM.convergenceRatio`. -/
theorem convergenceRatio_nonneg (du foob du₁ foob₁ : ι → ℝ) :
    0 ≤ convergenceRatio du foob du₁ foob₁ :=
  div_nonneg (abs_nonneg _) (abs_nonneg _)

/-- At the first iteration ($k + 1 = 1$), `convergenceRatio` equals $1$ whenever the reference work
inner product $\delta u^1 \cdot \mathbf{F}_{\mathrm{oob}}^1$ is nonzero. -/
theorem convergenceRatio_self_eq_one {du₁ foob₁ : ι → ℝ} (h : du₁ ⬝ᵥ foob₁ ≠ 0) :
    convergenceRatio du₁ foob₁ du₁ foob₁ = 1 :=
  div_self (abs_ne_zero.mpr h)

/-- Exact equilibrium ($\mathbf{F}_{\mathrm{oob}} = 0$) achieves zero convergence ratio. -/
@[simp, grind =]
theorem convergenceRatio_eq_zero_of_foob_eq_zero (du du₁ foob₁ : ι → ℝ) :
    convergenceRatio du 0 du₁ foob₁ = 0 := by
  simp [convergenceRatio_apply]

end BroydenQuasiNewton

/-! ### Benchmark Material Parameters, Shear Strength Reduction, and Bearing Capacity Bounds -/

section NumericalBenchmarks

/-- Mohr–Coulomb elastoplastic material parameters $(\gamma, E, \nu, \phi, c, \psi)$ with unit
weight $\gamma$ ($\mathrm{kN}/\mathrm{m}^3$), Young's modulus $E$ ($\mathrm{kPa}$), Poisson's
ratio $\nu$, friction angle $\phi$ (degrees), cohesion $c$ ($\mathrm{kPa}$), and dilation angle
$\psi$ (degrees). -/
@[ext] structure MaterialParams where
  /-- Unit weight $\gamma$ ($\mathrm{kN}/\mathrm{m}^3$). -/
  unitWeight : ℝ
  /-- Young's modulus $E$ ($\mathrm{kPa}$). -/
  youngsModulus : ℝ
  /-- Poisson's ratio $\nu$. -/
  poissonsRatio : ℝ
  /-- Friction angle $\phi$ (degrees). -/
  frictionAngleDeg : ℝ
  /-- Cohesion $c$ ($\mathrm{kPa}$). -/
  cohesion : ℝ
  /-- Dilation angle $\psi$ (degrees). -/
  dilationAngleDeg : ℝ

/-- Physical admissibility predicate for a Mohr–Coulomb material parameter set:
$E > 0$, $-1 < \nu < 1/2$, $c \ge 0$, and $0 \le \phi < 90^\circ$. -/
def MaterialParams.IsPhysicallyAdmissible (m : MaterialParams) : Prop :=
  0 < m.youngsModulus ∧ -1 < m.poissonsRatio ∧ m.poissonsRatio < 1 / 2 ∧
    0 ≤ m.cohesion ∧ 0 ≤ m.frictionAngleDeg ∧ m.frictionAngleDeg < 90
/-- Definitional unfolding of `BSplineMPM.MaterialParams.IsPhysicallyAdmissible`. -/
lemma MaterialParams.isPhysicallyAdmissible_def (m : MaterialParams) :
    m.IsPhysicallyAdmissible =
      (0 < m.youngsModulus ∧ -1 < m.poissonsRatio ∧ m.poissonsRatio < 1 / 2 ∧
        0 ≤ m.cohesion ∧ 0 ≤ m.frictionAngleDeg ∧ m.frictionAngleDeg < 90) := rfl
/-- Characterization of `BSplineMPM.MaterialParams.IsPhysicallyAdmissible`. -/
@[simp, grind =] lemma MaterialParams.isPhysicallyAdmissible_iff (m : MaterialParams) :
    m.IsPhysicallyAdmissible ↔
      0 < m.youngsModulus ∧ -1 < m.poissonsRatio ∧ m.poissonsRatio < 1 / 2 ∧
        0 ≤ m.cohesion ∧ 0 ≤ m.frictionAngleDeg ∧ m.frictionAngleDeg < 90 := Iff.rfl

/-- Material parameters for the granular column collapse benchmark:
$\gamma = 20.4\,\mathrm{kN}/\mathrm{m}^3$, $E = 5840\,\mathrm{kPa}$, $\nu = 0.3$,
$\phi = 21.9^\circ$, $c = 0\,\mathrm{kPa}$, $\psi = 0^\circ$. -/
def granularCollapseParams : MaterialParams := ⟨20.4, 5840, 0.3, 21.9, 0, 0⟩
/-- Definitional unfolding of `BSplineMPM.granularCollapseParams`. -/
lemma granularCollapseParams_def :
    granularCollapseParams = ⟨20.4, 5840, 0.3, 21.9, 0, 0⟩ := rfl
/-- Unit weight of `granularCollapseParams`. -/
@[simp, grind =] lemma granularCollapseParams_unitWeight :
    granularCollapseParams.unitWeight = 20.4 := rfl
/-- Young's modulus of `granularCollapseParams`. -/
@[simp, grind =] lemma granularCollapseParams_youngsModulus :
    granularCollapseParams.youngsModulus = 5840 := rfl
/-- Poisson's ratio of `granularCollapseParams`. -/
@[simp, grind =] lemma granularCollapseParams_poissonsRatio :
    granularCollapseParams.poissonsRatio = 0.3 := rfl
/-- Friction angle of `granularCollapseParams`. -/
@[simp, grind =] lemma granularCollapseParams_frictionAngleDeg :
    granularCollapseParams.frictionAngleDeg = 21.9 := rfl
/-- Cohesion of `granularCollapseParams`. -/
@[simp, grind =] lemma granularCollapseParams_cohesion : granularCollapseParams.cohesion = 0 := rfl
/-- Dilation angle of `granularCollapseParams`. -/
@[simp, grind =] lemma granularCollapseParams_dilationAngleDeg :
    granularCollapseParams.dilationAngleDeg = 0 := rfl

/-- Material parameters for the slope stability benchmark:
$\gamma = 20\,\mathrm{kN}/\mathrm{m}^3$, $E = 100{,}000\,\mathrm{kPa}$, $\nu = 0.3$,
$\phi = 20^\circ$, $c = 10\,\mathrm{kPa}$, $\psi = 0^\circ$. -/
def slopeStabilityParams : MaterialParams := ⟨20, 100000, 0.3, 20, 10, 0⟩
/-- Definitional unfolding of `BSplineMPM.slopeStabilityParams`. -/
lemma slopeStabilityParams_def : slopeStabilityParams = ⟨20, 100000, 0.3, 20, 10, 0⟩ := rfl
/-- Unit weight of `slopeStabilityParams`. -/
@[simp, grind =] lemma slopeStabilityParams_unitWeight : slopeStabilityParams.unitWeight = 20 := rfl
/-- Young's modulus of `slopeStabilityParams`. -/
@[simp, grind =] lemma slopeStabilityParams_youngsModulus :
    slopeStabilityParams.youngsModulus = 100000 := rfl
/-- Poisson's ratio of `slopeStabilityParams`. -/
@[simp, grind =] lemma slopeStabilityParams_poissonsRatio :
    slopeStabilityParams.poissonsRatio = 0.3 := rfl
/-- Friction angle of `slopeStabilityParams`. -/
@[simp, grind =] lemma slopeStabilityParams_frictionAngleDeg :
    slopeStabilityParams.frictionAngleDeg = 20 := rfl
/-- Cohesion of `slopeStabilityParams`. -/
@[simp, grind =] lemma slopeStabilityParams_cohesion : slopeStabilityParams.cohesion = 10 := rfl
/-- Dilation angle of `slopeStabilityParams`. -/
@[simp, grind =] lemma slopeStabilityParams_dilationAngleDeg :
    slopeStabilityParams.dilationAngleDeg = 0 := rfl

/-- Material parameters for the rigid strip footing benchmark:
weightless nearly incompressible Tresca soil with $\gamma = 0\,\mathrm{kN}/\mathrm{m}^3$,
$E = 100\,\mathrm{kPa}$, $\nu = 0.495$, $\phi = 0^\circ$, $c = 1\,\mathrm{kPa}$, $\psi = 0^\circ$.
-/
def stripFootingParams : MaterialParams := ⟨0, 100, 0.495, 0, 1, 0⟩
/-- Definitional unfolding of `BSplineMPM.stripFootingParams`. -/
lemma stripFootingParams_def : stripFootingParams = ⟨0, 100, 0.495, 0, 1, 0⟩ := rfl
/-- Unit weight of `stripFootingParams`. -/
@[simp, grind =] lemma stripFootingParams_unitWeight : stripFootingParams.unitWeight = 0 := rfl
/-- Young's modulus of `stripFootingParams`. -/
@[simp, grind =] lemma stripFootingParams_youngsModulus :
    stripFootingParams.youngsModulus = 100 := rfl
/-- Poisson's ratio of `stripFootingParams`. -/
@[simp, grind =] lemma stripFootingParams_poissonsRatio :
    stripFootingParams.poissonsRatio = 0.495 := rfl
/-- Friction angle of `stripFootingParams`. -/
@[simp, grind =] lemma stripFootingParams_frictionAngleDeg :
    stripFootingParams.frictionAngleDeg = 0 := rfl
/-- Cohesion of `stripFootingParams`. -/
@[simp, grind =] lemma stripFootingParams_cohesion : stripFootingParams.cohesion = 1 := rfl
/-- Dilation angle of `stripFootingParams`. -/
@[simp, grind =] lemma stripFootingParams_dilationAngleDeg :
    stripFootingParams.dilationAngleDeg = 0 := rfl

/-- Physical admissibility of `granularCollapseParams`. -/
theorem isPhysicallyAdmissible_granularCollapseParams :
    granularCollapseParams.IsPhysicallyAdmissible := by
  simp only [MaterialParams.isPhysicallyAdmissible_iff, granularCollapseParams_youngsModulus,
    granularCollapseParams_poissonsRatio, granularCollapseParams_cohesion,
    granularCollapseParams_frictionAngleDeg]
  norm_num

/-- Physical admissibility of `slopeStabilityParams`. -/
theorem isPhysicallyAdmissible_slopeStabilityParams :
    slopeStabilityParams.IsPhysicallyAdmissible := by
  simp only [MaterialParams.isPhysicallyAdmissible_iff, slopeStabilityParams_youngsModulus,
    slopeStabilityParams_poissonsRatio, slopeStabilityParams_cohesion,
    slopeStabilityParams_frictionAngleDeg]
  norm_num

/-- Physical admissibility of `stripFootingParams`. -/
theorem isPhysicallyAdmissible_stripFootingParams :
    stripFootingParams.IsPhysicallyAdmissible := by
  simp only [MaterialParams.isPhysicallyAdmissible_iff, stripFootingParams_youngsModulus,
    stripFootingParams_poissonsRatio, stripFootingParams_cohesion,
    stripFootingParams_frictionAngleDeg]
  norm_num

/-- Weightless Tresca specialization for the strip footing benchmark: zero friction angle, zero
dilation angle, and zero unit weight. -/
theorem stripFooting_isTresca :
    stripFootingParams.frictionAngleDeg = 0 ∧
      stripFootingParams.dilationAngleDeg = 0 ∧
      stripFootingParams.unitWeight = 0 := ⟨rfl, rfl, rfl⟩
/-- Total number of material points on a uniform rectangular grid of `nx × ny` parametric patches
with `mpsPerPatch` material points per patch. -/
def gridMaterialPointCount (nx ny mpsPerPatch : ℕ) : ℕ := nx * ny * mpsPerPatch
/-- Function-level unfolding of `BSplineMPM.gridMaterialPointCount`. -/
lemma gridMaterialPointCount_def :
    gridMaterialPointCount = fun nx ny mpsPerPatch ↦ nx * ny * mpsPerPatch := rfl
/-- Pointwise evaluation of `BSplineMPM.gridMaterialPointCount`. -/
@[simp, grind =] lemma gridMaterialPointCount_apply (nx ny mpsPerPatch : ℕ) :
    gridMaterialPointCount nx ny mpsPerPatch = nx * ny * mpsPerPatch := rfl

/-- Number of uniform increments `totalTime / dt` spanning an interval of size `totalTime` with
step size `dt`. -/
noncomputable def uniformTimeStepCount (totalTime dt : ℝ) : ℝ := totalTime / dt
/-- Function-level unfolding of `BSplineMPM.uniformTimeStepCount`. -/
lemma uniformTimeStepCount_def :
    uniformTimeStepCount = fun totalTime dt ↦ totalTime / dt := rfl
/-- Pointwise evaluation of `BSplineMPM.uniformTimeStepCount`. -/
@[simp, grind =] lemma uniformTimeStepCount_apply (totalTime dt : ℝ) :
    uniformTimeStepCount totalTime dt = totalTime / dt := rfl

/-- Parametric grid patch counts for the granular column collapse benchmark
($200\,\mathrm{mm} \times 100\,\mathrm{mm}$ column discretized with $2.5\,\mathrm{mm}$ patches):
$80$ patches horizontally and $40$ patches vertically. -/
theorem granularCollapse_gridPatchCount :
    uniformTimeStepCount 200 2.5 = 80 ∧ uniformTimeStepCount 100 2.5 = 40 := by
  simp only [uniformTimeStepCount_apply]
  norm_num

/-- Exact material-point discretization count for the granular column collapse benchmark
($80 \times 40$ patches with $6^2 = 36$ material points per patch). -/
theorem granularCollapse_materialPointCount :
    gridMaterialPointCount 80 40 36 = 115200 := by
  simp only [gridMaterialPointCount_apply]

/-- Exact time-step count for the granular column collapse benchmark ($0.607\,\mathrm{s}$ duration
with $\Delta t = 0.00025\,\mathrm{s}$). -/
theorem granularCollapse_stepCount : uniformTimeStepCount 0.607 0.00025 = 2428 := by
  simp only [uniformTimeStepCount_apply]
  norm_num

/-- Dimensionless cohesion ratio $c / (\gamma H) = 0.05$ for the $H = 10\,\mathrm{m}$ slope
stability benchmark. -/
theorem slopeStability_dimensionlessCohesion :
    slopeStabilityParams.cohesion / (slopeStabilityParams.unitWeight * 10) = 0.05 := by
  simp only [slopeStabilityParams_cohesion, slopeStabilityParams_unitWeight]
  norm_num

/-- Exact material-point discretization count for the rigid strip footing benchmark
($100 \times 100 = 10{,}000$ patches with $6^2 = 36$ material points per patch). -/
theorem stripFooting_materialPointCount : gridMaterialPointCount 100 100 36 = 360000 := by
  simp only [gridMaterialPointCount_apply]

/-! #### Shear Strength Reduction -/

/-- Factored cohesion $c_f = c / \mathrm{SRF}$ in the shear strength reduction method. -/
noncomputable def reducedCohesion (c srf : ℝ) : ℝ := c / srf
/-- Function-level unfolding of `BSplineMPM.reducedCohesion`. -/
lemma reducedCohesion_def : reducedCohesion = fun c srf ↦ c / srf := rfl
/-- Pointwise evaluation of `BSplineMPM.reducedCohesion`. -/
@[grind =] lemma reducedCohesion_apply (c srf : ℝ) : reducedCohesion c srf = c / srf := rfl

/-- At unit shear strength reduction factor $\mathrm{SRF} = 1$, reduced cohesion equals $c$. -/
@[simp, grind =]
theorem reducedCohesion_one (c : ℝ) : reducedCohesion c 1 = c := by
  rw [reducedCohesion_apply, div_one]

/-- Nonnegativity of `reducedCohesion` for $c \ge 0$ and $\mathrm{SRF} > 0$. -/
theorem reducedCohesion_nonneg {c srf : ℝ} (hc : 0 ≤ c) (hsrf : 0 < srf) :
    0 ≤ reducedCohesion c srf :=
  div_nonneg hc hsrf.le

/-- Monotone decrease of `reducedCohesion` on $(0, \infty)$ for nonnegative cohesion $c \ge 0$. -/
theorem reducedCohesion_antitone {c : ℝ} (hc : 0 ≤ c) :
    AntitoneOn (reducedCohesion c) (Set.Ioi 0) :=
  fun _ hsrf₁ _ _ hle ↦ div_le_div_of_nonneg_left hc hsrf₁ hle

/-- Pointwise antitonicity of `reducedCohesion`: for $c \ge 0$ and $0 < \mathrm{SRF}_1 \le
\mathrm{SRF}_2$, $c / \mathrm{SRF}_2 \le c / \mathrm{SRF}_1$. -/
theorem reducedCohesion_le_of_le {c srf₁ srf₂ : ℝ} (hc : 0 ≤ c) (hsrf₁ : 0 < srf₁)
    (hle : srf₁ ≤ srf₂) :
    reducedCohesion c srf₂ ≤ reducedCohesion c srf₁ :=
  reducedCohesion_antitone hc hsrf₁ (lt_of_lt_of_le hsrf₁ hle) hle

/-- Factored friction angle $\phi_f = \arctan(\tan \phi / \mathrm{SRF})$ (in radians) in the shear
strength reduction method. -/
noncomputable def reducedFrictionAngle (φ srf : ℝ) : ℝ := Real.arctan (Real.tan φ / srf)
/-- Function-level unfolding of `BSplineMPM.reducedFrictionAngle`. -/
lemma reducedFrictionAngle_def :
    reducedFrictionAngle = fun φ srf ↦ Real.arctan (Real.tan φ / srf) := rfl
/-- Pointwise evaluation of `BSplineMPM.reducedFrictionAngle`. -/
@[grind =] lemma reducedFrictionAngle_apply (φ srf : ℝ) :
    reducedFrictionAngle φ srf = Real.arctan (Real.tan φ / srf) := rfl

/-- At unit shear strength reduction factor $\mathrm{SRF} = 1$, `reducedFrictionAngle φ 1 = φ` for
every angle $\phi \in (-\pi/2, \pi/2)$. -/
theorem reducedFrictionAngle_one {φ : ℝ} (hφ₁ : -(Real.pi / 2) < φ) (hφ₂ : φ < Real.pi / 2) :
    reducedFrictionAngle φ 1 = φ := by
  rw [reducedFrictionAngle_apply, div_one, Real.arctan_tan hφ₁ hφ₂]

/-- Tangent identity $\tan(\phi_f) = \tan(\phi) / \mathrm{SRF}$ for `reducedFrictionAngle`. -/
@[simp, grind =]
theorem tan_reducedFrictionAngle (φ srf : ℝ) :
    Real.tan (reducedFrictionAngle φ srf) = Real.tan φ / srf :=
  Real.tan_arctan (Real.tan φ / srf)

private lemma tan_nonneg_of_mem_Ico {φ : ℝ} (hφ0 : 0 ≤ φ) (hφ : φ < Real.pi / 2) :
    0 ≤ Real.tan φ := by
  rw [Real.tan_eq_sin_div_cos]
  have hsin : 0 ≤ Real.sin φ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hφ0 (by linarith [Real.pi_pos])
  have hcos : 0 < Real.cos φ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφ⟩
  exact div_nonneg hsin hcos.le

/-- Monotone decrease of `reducedFrictionAngle` on $(0, \infty)$ for $\phi \in [0, \pi/2)$. -/
theorem reducedFrictionAngle_antitone {φ : ℝ} (hφ0 : 0 ≤ φ) (hφ : φ < Real.pi / 2) :
    AntitoneOn (reducedFrictionAngle φ) (Set.Ioi 0) :=
  fun _ hsrf₁ _ _ hle ↦
    Real.arctan_mono (div_le_div_of_nonneg_left (tan_nonneg_of_mem_Ico hφ0 hφ) hsrf₁ hle)

/-- Pointwise antitonicity of `reducedFrictionAngle` for $\phi \in [0, \pi/2)$ and
$0 < \mathrm{SRF}_1 \le \mathrm{SRF}_2$. -/
theorem reducedFrictionAngle_le_of_le {φ srf₁ srf₂ : ℝ} (hφ0 : 0 ≤ φ) (hφ : φ < Real.pi / 2)
    (hsrf₁ : 0 < srf₁) (hle : srf₁ ≤ srf₂) :
    reducedFrictionAngle φ srf₂ ≤ reducedFrictionAngle φ srf₁ :=
  reducedFrictionAngle_antitone hφ0 hφ hsrf₁ (lt_of_lt_of_le hsrf₁ hle) hle

/-- Range preservation for `reducedFrictionAngle`: whenever $\phi \in [0, \pi/2)$ and
$\mathrm{SRF} > 0$, the reduced friction angle lies in $[0, \pi/2)$. -/
theorem reducedFrictionAngle_mem_Ico {φ srf : ℝ} (hφ0 : 0 ≤ φ) (hφ : φ < Real.pi / 2)
    (hsrf : 0 < srf) :
    reducedFrictionAngle φ srf ∈ Set.Ico 0 (Real.pi / 2) :=
  ⟨Real.arctan_nonneg.mpr (div_nonneg (tan_nonneg_of_mem_Ico hφ0 hφ) hsrf.le),
    Real.arctan_lt_pi_div_two _⟩

/-- Dimensionless normalized maximum slope displacement $E \delta_{\max} / (\gamma H^2)$. -/
noncomputable def normalizedSlopeDispl (E δmax γ H : ℝ) : ℝ := E * δmax / (γ * H ^ 2)
/-- Function-level unfolding of `BSplineMPM.normalizedSlopeDispl`. -/
lemma normalizedSlopeDispl_def :
    normalizedSlopeDispl = fun E δmax γ H ↦ E * δmax / (γ * H ^ 2) := rfl
/-- Pointwise evaluation of `BSplineMPM.normalizedSlopeDispl`. -/
@[grind =] lemma normalizedSlopeDispl_apply (E δmax γ H : ℝ) :
    normalizedSlopeDispl E δmax γ H = E * δmax / (γ * H ^ 2) := rfl

/-- Nonnegativity of `normalizedSlopeDispl` for nonnegative stiffness and displacement and positive
unit weight and slope height. -/
theorem normalizedSlopeDispl_nonneg {E δmax γ H : ℝ} (hE : 0 ≤ E) (hδ : 0 ≤ δmax)
    (hγ : 0 < γ) (hH : 0 < H) :
    0 ≤ normalizedSlopeDispl E δmax γ H :=
  div_nonneg (mul_nonneg hE hδ) (mul_pos hγ (sq_pos_of_pos hH)).le

/-! #### Analytical Bearing Capacity Bounds for a Rigid Strip Footing -/

/-- Prandtl lower-bound bearing capacity $(\pi + 2) c$ for a smooth rigid strip footing on a
weightless Tresca soil with undrained cohesion $c$. -/
noncomputable def prandtlBound (c : ℝ) : ℝ := (Real.pi + 2) * c
/-- Function-level unfolding of `BSplineMPM.prandtlBound`. -/
lemma prandtlBound_def : prandtlBound = fun c ↦ (Real.pi + 2) * c := rfl
/-- Pointwise evaluation of `BSplineMPM.prandtlBound`. -/
@[grind =] lemma prandtlBound_apply (c : ℝ) : prandtlBound c = (Real.pi + 2) * c := rfl

/-- Meyerhof upper-bound bearing capacity $(2\pi + 2) c$ for a deeply embedded rigid strip footing
on a weightless Tresca soil with undrained cohesion $c$. -/
noncomputable def meyerhofBound (c : ℝ) : ℝ := (2 * Real.pi + 2) * c
/-- Function-level unfolding of `BSplineMPM.meyerhofBound`. -/
lemma meyerhofBound_def : meyerhofBound = fun c ↦ (2 * Real.pi + 2) * c := rfl
/-- Pointwise evaluation of `BSplineMPM.meyerhofBound`. -/
@[grind =] lemma meyerhofBound_apply (c : ℝ) : meyerhofBound c = (2 * Real.pi + 2) * c := rfl

/-- Strict positivity of `prandtlBound` for positive cohesion $c > 0$. -/
theorem prandtlBound_pos {c : ℝ} (hc : 0 < c) : 0 < prandtlBound c :=
  mul_pos (by linarith [Real.pi_pos]) hc
/-- Strict positivity of `meyerhofBound` for positive cohesion $c > 0$. -/
theorem meyerhofBound_pos {c : ℝ} (hc : 0 < c) : 0 < meyerhofBound c :=
  mul_pos (by linarith [Real.pi_pos]) hc
/-- Strict ordering between the Prandtl lower bound and the Meyerhof upper bound for $c > 0$. -/
theorem prandtlBound_lt_meyerhofBound {c : ℝ} (hc : 0 < c) :
    prandtlBound c < meyerhofBound c :=
  mul_lt_mul_of_pos_right (by linarith [Real.pi_pos]) hc
/-- Sharp lower numerical bracket $5.14\,c < (\pi + 2) c$ for $c > 0$. -/
theorem prandtlBound_gt {c : ℝ} (hc : 0 < c) : 5.14 * c < prandtlBound c :=
  mul_lt_mul_of_pos_right (by linarith [Real.pi_gt_d2]) hc
/-- Sharp upper numerical bracket $(\pi + 2) c < 5.15\,c$ for $c > 0$. -/
theorem prandtlBound_lt {c : ℝ} (hc : 0 < c) : prandtlBound c < 5.15 * c :=
  mul_lt_mul_of_pos_right (by linarith [Real.pi_lt_d2]) hc
/-- Sharp lower numerical bracket $8.28\,c < (2\pi + 2) c$ for $c > 0$. -/
theorem meyerhofBound_gt {c : ℝ} (hc : 0 < c) : 8.28 * c < meyerhofBound c :=
  mul_lt_mul_of_pos_right (by linarith [Real.pi_gt_d2]) hc
/-- Sharp upper numerical bracket $(2\pi + 2) c < 8.29\,c$ for $c > 0$. -/
theorem meyerhofBound_lt {c : ℝ} (hc : 0 < c) : meyerhofBound c < 8.29 * c :=
  mul_lt_mul_of_pos_right (by linarith [Real.pi_lt_d4]) hc

end NumericalBenchmarks

end Papers.arxiv_2609_26104
