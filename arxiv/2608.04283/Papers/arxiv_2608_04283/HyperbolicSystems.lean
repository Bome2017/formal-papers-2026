module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael W. Brown, Jehanzeb Chaudhry, John
   N. Shadid, "A Weighted Upwind Vector Kinetic Lattice Boltzmann Method For Hyperbolic
   Conservation Laws", arXiv:2608.04283 (v1), https://arxiv.org/abs/2608.04283v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_04283.KineticFramework
public import PaperLib.Analysis.PDE.CompressibleEuler
public import PaperLib.LinearAlgebra.Matrix.Diagonalizable.Basic
public import PaperLib.LinearAlgebra.HomogeneousMap

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hyperbolic Systems: Shallow Water, Compressible Euler, and Ideal MHD-DC

Formalization of the three hyperbolic conservation law systems studied in Section 5 of
`arXiv:2608.04283v1`, together with their flux Jacobians, eigenstructures, degree-1 homogeneity
properties, classical exact solutions, and benchmark initial conditions.

## Main declarations

* Shallow water (`Section 5.1`): `shallowWaterFlux`, `shallowWaterJacobian`,
  `hasFDerivAt_shallowWaterFlux`, `shallowWaterEigenvalues`, `shallowWaterFroudeNumber`,
  `shallowWaterRightEigenvectors`, `shallowWaterJacobian_mul_rightEigenvectors`,
  `shallowWaterJacobian_isDiagonalizable`, `not_isDiagonalizable_shallowWaterJacobian_zero_gravity`,
  `not_isHomogeneousMap_shallowWaterFlux`, `shallowWaterSmoothIC`, `shallowWaterDamBreakIC`,
  `shallowWaterHydraulicFlowIC`, and `shallowWaterCompressionFlowIC`.
* Compressible Euler (`Section 5.2`): `eulerFlux_isHomogeneousMap`, `normalFlux_isHomogeneousMap`,
  `eulerSinusoidalEntropyWave`, `eulerSinusoidalEntropyWave_isPhysical`,
  `eulerSinusoidalEntropyWave_isClassicalEulerSolution`, `eulerSmoothVortex`,
  `eulerSmoothVortex_isClassicalEulerSolution`, `eulerSodIC`, `eulerLeblancIC`, and
  `eulerSonicIC`.
* Ideal MHD-DC (`Section 5.3`): `idealMhdPressure`, `idealMhdIsPhysical`, `idealMhdPrimToCons`,
  `idealMhdFlux`, `not_isHomogeneousMap_idealMhdFlux`, `brioWuIC`, `orzsagTangIC`, and
  `orzsagTangIC_div_B_eq_zero`.

## Source correspondence

* Section `\label{s:5}` (`Rough_Draft_Weighted_Upwinding.tex`, `arXiv:2608.04283v1`):
  - Shallow Water (lines 946--1107): `\eqref{eq: shallow_water_system}`,
    `\eqref{eq: shallow_water_smooth_ic}`,
    Table 1, and the degree-1 non-homogeneity
    remark (line 933).
  - Euler Gas Dynamics (`\label{ss: euler_gas_dynamics}`, lines 1109--1365):
    `\eqref{eq: euler_system_of_equations}`, `\eqref{eq: sinusoidal_solution_euler}`,
    `\eqref{eq: exact_solution_euler_sinusoidal_solution}`, `\eqref{eq: euler_smooth_vortex}`,
    and Table 2.
  - Ideal Magnetohydrodynamics (`\label{ss: ideal_MHD}`, lines 1367--1470):
    `\eqref{eq: ideal_mhd_system}`, `\eqref{eq: brio_wu_ic}`, `\eqref{eq: orzsag_tang}`, and the
    degree-1 non-homogeneity remark (line 933).

## Formalization notes

* Strict hyperbolicity of the 1D shallow water system requires positive gravity $g > 0$ in addition
  to positive water height $h > 0$ (`not_isDiagonalizable_shallowWaterJacobian_zero_gravity` shows
  diagonalizability fails at $g = 0$).
* Global positivity of the smooth Euler vortex temperature $T > 0$ holds under the sharp amplitude
  bound $(\gamma - 1)\varepsilon^2 e < 8 \gamma \pi^2$ (satisfied e.g. for air $\gamma = 7 / 5$ and
  $\varepsilon = 5$).
* Directional ideal MHD-DC fluxes follow the standard Faraday induction row-contraction
  $\mathbf{e}_d \cdot (\mathbf{u} \otimes \mathbf{B} - \mathbf{B} \otimes \mathbf{u}) +
  \psi \mathbf{e}_d = u_d \mathbf{B} - B_d \mathbf{u} + \psi \mathbf{e}_d$.

## Formalization Notes

None.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2608_04283

/-! ### Section 5.1: One-Dimensional Shallow Water Equations -/

section ShallowWater

/-- Conservative flux $F(U) = (hu, (hu)^2 / h + \frac{1}{2} g h^2)^T$ for the 1D shallow water
equations on state $U = (h, hu)^T$ with gravitational constant $g$. -/
@[expose]
noncomputable def shallowWaterFlux (g : ℝ) (U : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![U 1, U 1 ^ 2 / U 0 + (1 / 2) * g * U 0 ^ 2]

theorem shallowWaterFlux_def (g : ℝ) (U : Fin 2 → ℝ) :
    shallowWaterFlux g U = ![U 1, U 1 ^ 2 / U 0 + (1 / 2) * g * U 0 ^ 2] := rfl

@[simp] theorem shallowWaterFlux_zero (g : ℝ) (U : Fin 2 → ℝ) :
    shallowWaterFlux g U 0 = U 1 := rfl

@[simp] theorem shallowWaterFlux_one (g : ℝ) (U : Fin 2 → ℝ) :
    shallowWaterFlux g U 1 = U 1 ^ 2 / U 0 + (1 / 2) * g * U 0 ^ 2 := rfl

/-- Discrete D1Q3 centered equilibrium of the shallow water flux satisfies both moment
conditions for $\xi \neq 0$. -/
theorem centeredEq1D_shallowWaterFlux_moments {ξ : ℝ} (hξ : ξ ≠ 0) (g : ℝ) :
    HasFirstMoment (centeredEq1D ξ (shallowWaterFlux g)) ∧
      HasSecondMoment (fun q (_ : Fin 1) ↦ d1q3Velocities ξ q)
        (centeredEq1D ξ (shallowWaterFlux g)) (fun U (_ : Fin 1) ↦ shallowWaterFlux g U) :=
  ⟨centeredEq1D_firstMoment ξ (shallowWaterFlux g),
    centeredEq1D_secondMoment hξ (shallowWaterFlux g)⟩

/-- Exact $2 \times 2$ flux Jacobian $\partial_U F(U)$ of the 1D shallow water system. -/
@[expose]
noncomputable def shallowWaterJacobian (g : ℝ) (U : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, 1], ![-(U 1 / U 0) ^ 2 + g * U 0, 2 * (U 1 / U 0)]]

theorem shallowWaterJacobian_def (g : ℝ) (U : Fin 2 → ℝ) :
    shallowWaterJacobian g U =
      Matrix.of ![![0, 1], ![-(U 1 / U 0) ^ 2 + g * U 0, 2 * (U 1 / U 0)]] := rfl

@[simp] theorem shallowWaterJacobian_zero_zero (g : ℝ) (U : Fin 2 → ℝ) :
    shallowWaterJacobian g U 0 0 = 0 := rfl

@[simp] theorem shallowWaterJacobian_zero_one (g : ℝ) (U : Fin 2 → ℝ) :
    shallowWaterJacobian g U 0 1 = 1 := rfl

@[simp] theorem shallowWaterJacobian_one_zero (g : ℝ) (U : Fin 2 → ℝ) :
    shallowWaterJacobian g U 1 0 = -(U 1 / U 0) ^ 2 + g * U 0 := rfl

@[simp] theorem shallowWaterJacobian_one_one (g : ℝ) (U : Fin 2 → ℝ) :
    shallowWaterJacobian g U 1 1 = 2 * (U 1 / U 0) := rfl

private abbrev proj2 (i : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i

private lemma hasFDerivAt_eq_of_apply₂ {f : (Fin 2 → ℝ) → ℝ} {f' g' : (Fin 2 → ℝ) →L[ℝ] ℝ}
    {U : Fin 2 → ℝ} (hf : HasFDerivAt f f' U) (h : ∀ v, f' v = g' v) : HasFDerivAt f g' U :=
  (ContinuousLinearMap.ext h) ▸ hf

/-- `shallowWaterJacobian g U` is the exact Fréchet derivative of `shallowWaterFlux g` whenever
the water height satisfies $h = U_0 \neq 0$. -/
theorem hasFDerivAt_shallowWaterFlux (g : ℝ) {U : Fin 2 → ℝ} (hU : U 0 ≠ 0) :
    HasFDerivAt (shallowWaterFlux g)
      (Matrix.toLin' (shallowWaterJacobian g U)).toContinuousLinearMap U := by
  have h0 : HasFDerivAt (fun V ↦ shallowWaterFlux g V 0)
      ((proj2 0).comp (Matrix.toLin' (shallowWaterJacobian g U)).toContinuousLinearMap) U :=
    hasFDerivAt_eq_of_apply₂ (proj2 1).hasFDerivAt fun v ↦ by
      simp [proj2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h1 : HasFDerivAt (fun V ↦ shallowWaterFlux g V 1)
      ((proj2 1).comp (Matrix.toLin' (shallowWaterJacobian g U)).toContinuousLinearMap) U := by
    have hp0 := (proj2 0).hasFDerivAt (x := U)
    have hp1 := (proj2 1).hasFDerivAt (x := U)
    have hinv : HasFDerivAt (fun V : Fin 2 → ℝ ↦ (V 0)⁻¹) ((-(U 0 ^ 2)⁻¹) • proj2 0) U :=
      hasFDerivAt_eq_of_apply₂ ((hasFDerivAt_inv hU).comp U hp0) fun v ↦ by
        simp [proj2]; ring
    have hq := (hp1.pow 2).mul hinv
    have hgrav := (hp0.pow 2).const_mul ((1 / 2 : ℝ) * g)
    have hfun : (fun V : Fin 2 → ℝ ↦ V 1 ^ 2 * (V 0)⁻¹ + (1 / 2 : ℝ) * g * V 0 ^ 2) =
        fun V ↦ shallowWaterFlux g V 1 := by
      ext V; simp [div_eq_mul_inv]
    rw [← hfun]
    refine hasFDerivAt_eq_of_apply₂ (hq.add hgrav) fun v ↦ ?_
    simp [proj2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    field_simp [hU]; ring
  have hpi : HasFDerivAt (shallowWaterFlux g) (ContinuousLinearMap.pi fun i : Fin 2 ↦
      (proj2 i).comp (Matrix.toLin' (shallowWaterJacobian g U)).toContinuousLinearMap) U :=
    hasFDerivAt_pi.mpr fun i ↦ match i with | 0 => h0 | 1 => h1
  have heq : ContinuousLinearMap.pi (fun i : Fin 2 ↦
      (proj2 i).comp (Matrix.toLin' (shallowWaterJacobian g U)).toContinuousLinearMap) =
      (Matrix.toLin' (shallowWaterJacobian g U)).toContinuousLinearMap := by
    ext v i; rfl
  rwa [← heq]

/-- Characteristic wave speeds $u \mp \sqrt{gh}$ of the 1D shallow water system. -/
@[expose]
noncomputable def shallowWaterEigenvalues (g : ℝ) (U : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![U 1 / U 0 - Real.sqrt (g * U 0), U 1 / U 0 + Real.sqrt (g * U 0)]

theorem shallowWaterEigenvalues_def (g : ℝ) (U : Fin 2 → ℝ) :
    shallowWaterEigenvalues g U =
      ![U 1 / U 0 - Real.sqrt (g * U 0), U 1 / U 0 + Real.sqrt (g * U 0)] := rfl

@[simp] theorem shallowWaterEigenvalues_zero (g : ℝ) (U : Fin 2 → ℝ) :
    shallowWaterEigenvalues g U 0 = U 1 / U 0 - Real.sqrt (g * U 0) := rfl

@[simp] theorem shallowWaterEigenvalues_one (g : ℝ) (U : Fin 2 → ℝ) :
    shallowWaterEigenvalues g U 1 = U 1 / U 0 + Real.sqrt (g * U 0) := rfl

/-- Strict hyperbolicity: when $g > 0$ and $h = U_0 > 0$, the two shallow water characteristic
speeds are strictly ordered ($\lambda_0 < \lambda_1$). -/
theorem shallowWaterEigenvalues_strictMono {g : ℝ} (hg : 0 < g) {U : Fin 2 → ℝ} (hh : 0 < U 0) :
    shallowWaterEigenvalues g U 0 < shallowWaterEigenvalues g U 1 := by
  have hpos : 0 < Real.sqrt (g * U 0) := Real.sqrt_pos.mpr (mul_pos hg hh)
  simp only [shallowWaterEigenvalues_zero, shallowWaterEigenvalues_one]
  linarith

/-- Right eigenvector matrix $P$ whose columns are $(1, \lambda_0)^T$ and $(1, \lambda_1)^T$. -/
@[expose]
noncomputable def shallowWaterRightEigenvectors (g : ℝ) (U : Fin 2 → ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, 1], ![shallowWaterEigenvalues g U 0, shallowWaterEigenvalues g U 1]]

theorem shallowWaterRightEigenvectors_def (g : ℝ) (U : Fin 2 → ℝ) :
    shallowWaterRightEigenvectors g U =
      Matrix.of ![![1, 1], ![shallowWaterEigenvalues g U 0, shallowWaterEigenvalues g U 1]] := rfl

@[simp] theorem shallowWaterRightEigenvectors_zero_zero (g : ℝ) (U : Fin 2 → ℝ) :
    shallowWaterRightEigenvectors g U 0 0 = 1 := rfl

@[simp] theorem shallowWaterRightEigenvectors_zero_one (g : ℝ) (U : Fin 2 → ℝ) :
    shallowWaterRightEigenvectors g U 0 1 = 1 := rfl

@[simp] theorem shallowWaterRightEigenvectors_one_zero (g : ℝ) (U : Fin 2 → ℝ) :
    shallowWaterRightEigenvectors g U 1 0 = shallowWaterEigenvalues g U 0 := rfl

@[simp] theorem shallowWaterRightEigenvectors_one_one (g : ℝ) (U : Fin 2 → ℝ) :
    shallowWaterRightEigenvectors g U 1 1 = shallowWaterEigenvalues g U 1 := rfl

/-- Determinant of the shallow water right eigenvector matrix equals $2\sqrt{g h}$. -/
theorem shallowWaterRightEigenvectors_det (g : ℝ) (U : Fin 2 → ℝ) :
    (shallowWaterRightEigenvectors g U).det = 2 * Real.sqrt (g * U 0) := by
  rw [Matrix.det_fin_two]
  simp only [shallowWaterRightEigenvectors_zero_zero, shallowWaterRightEigenvectors_one_one,
    shallowWaterRightEigenvectors_zero_one, shallowWaterRightEigenvectors_one_zero,
    shallowWaterEigenvalues_zero, shallowWaterEigenvalues_one]
  ring

/-- The right eigenvector matrix has invertible determinant whenever $g > 0$ and $h = U_0 > 0$. -/
theorem isUnit_det_shallowWaterRightEigenvectors {g : ℝ} (hg : 0 < g) {U : Fin 2 → ℝ}
    (hh : 0 < U 0) :
    IsUnit (shallowWaterRightEigenvectors g U).det := by
  rw [shallowWaterRightEigenvectors_det]
  exact IsUnit.mk0 _ (ne_of_gt (mul_pos two_pos (Real.sqrt_pos.mpr (mul_pos hg hh))))

/-- Right-eigenvector intertwining identity $J(U) P = P \Lambda(U)$ for $g > 0$ and $U_0 > 0$. -/
theorem shallowWaterJacobian_mul_rightEigenvectors {g : ℝ} (hg : 0 < g) {U : Fin 2 → ℝ}
    (hh : 0 < U 0) :
    shallowWaterJacobian g U * shallowWaterRightEigenvectors g U =
      shallowWaterRightEigenvectors g U * Matrix.diagonal (shallowWaterEigenvalues g U) := by
  have hsq : Real.sqrt (g * U 0) ^ 2 = g * U 0 := Real.sq_sqrt (mul_pos hg hh).le
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_diagonal, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, shallowWaterJacobian_zero_zero,
      shallowWaterJacobian_zero_one, shallowWaterJacobian_one_zero, shallowWaterJacobian_one_one,
      shallowWaterRightEigenvectors_zero_zero, shallowWaterRightEigenvectors_zero_one,
      shallowWaterRightEigenvectors_one_zero, shallowWaterRightEigenvectors_one_one,
      shallowWaterEigenvalues_zero, shallowWaterEigenvalues_one]
  · ring
  · ring
  · linear_combination -hsq
  · linear_combination -hsq

/-- For $g > 0$ and $h = U_0 > 0$, the 1D shallow water Jacobian is similarity diagonalizable. -/
theorem shallowWaterJacobian_isDiagonalizable {g : ℝ} (hg : 0 < g) {U : Fin 2 → ℝ}
    (hh : 0 < U 0) :
    (shallowWaterJacobian g U).IsDiagonalizable :=
  (PaperLib.Matrix.isDiagonalizable_iff_exists_isUnit_det (shallowWaterJacobian g U)).mpr
    ⟨shallowWaterRightEigenvectors g U, shallowWaterEigenvalues g U,
      isUnit_det_shallowWaterRightEigenvectors hg hh,
      shallowWaterJacobian_mul_rightEigenvectors hg hh⟩

/-- Sharpness witness for $g > 0$: when gravity vanishes ($g = 0$), the shallow water Jacobian
has a single repeated eigenvalue $u = U_1 / U_0$ with nontrivial nilpotent shift and is not
diagonalizable. -/
theorem not_isDiagonalizable_shallowWaterJacobian_zero_gravity (U : Fin 2 → ℝ) :
    ¬ (shallowWaterJacobian 0 U).IsDiagonalizable := by
  intro hdiag
  let u : ℝ := U 1 / U 0
  let N : Matrix (Fin 2) (Fin 2) ℝ :=
    shallowWaterJacobian 0 U - u • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hNdiag : N.IsDiagonalizable :=
    (PaperLib.Matrix.isDiagonalizable_sub_smul_one_iff (shallowWaterJacobian 0 U) u).mpr hdiag
  have hNsq : N ^ 2 = 0 := by
    rw [sq]; ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply]
    fin_cases i <;> fin_cases j <;> simp [N, u] <;> ring
  have hN0 : N = 0 := hNdiag.eq_zero_of_isNilpotent ⟨2, hNsq⟩
  have h01 : N 0 1 = 0 := by rw [hN0]; rfl
  simp [N] at h01

/-- For every nonzero gravitational constant $g \neq 0$, the shallow water flux is not
homogeneous of degree $1$. -/
theorem not_isHomogeneousMap_shallowWaterFlux {g : ℝ} (hg : g ≠ 0) :
    ¬ IsHomogeneousMap ℝ (shallowWaterFlux g) := by
  intro hhom
  have h1 := congr_fun (hhom 2 ![1, 0]) 1
  simp only [Pi.smul_apply, smul_eq_mul, shallowWaterFlux_one, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h1
  apply hg; linarith

/-- Smooth initial condition for the 1D shallow water characteristic boundary test with zero
initial velocity and smooth perturbation on $[-1, 1]$. -/
@[expose]
noncomputable def shallowWaterSmoothIC (x : ℝ) : Fin 2 → ℝ :=
  ![if x ∈ Set.Icc (-1 : ℝ) 1 then
      1 + (3 / 10 : ℝ) * ((1 - Real.cos (Real.pi * (x + 1))) / 2) ^ 2
    else 1, 0]

theorem shallowWaterSmoothIC_def (x : ℝ) :
    shallowWaterSmoothIC x =
      ![if x ∈ Set.Icc (-1 : ℝ) 1 then
          1 + (3 / 10 : ℝ) * ((1 - Real.cos (Real.pi * (x + 1))) / 2) ^ 2
        else 1, 0] := rfl

/-- Water height in `shallowWaterSmoothIC` is everywhere at least $1$ (hence strictly
positive). -/
theorem shallowWaterSmoothIC_height_ge_one (x : ℝ) :
    1 ≤ shallowWaterSmoothIC x 0 := by
  rw [shallowWaterSmoothIC_def]
  simp only [Matrix.cons_val_zero]
  split_ifs
  · have hsq : 0 ≤ ((1 - Real.cos (Real.pi * (x + 1))) / 2) ^ 2 := sq_nonneg _
    linarith
  · exact le_rfl

/-- Continuity of `shallowWaterSmoothIC` across the matching points $x = \pm 1$. -/
theorem shallowWaterSmoothIC_continuous : Continuous shallowWaterSmoothIC := by
  let h : ℝ → ℝ := fun x ↦ 1 + (3 / 10 : ℝ) * ((1 - Real.cos (Real.pi * (x + 1))) / 2) ^ 2
  have hh : Continuous h := by fun_prop
  have hif : Continuous (fun x : ℝ ↦ if x ∈ Set.Icc (-1 : ℝ) 1 then h x else 1) := by
    refine Continuous.if (fun x hx ↦ ?_) hh continuous_const
    change x ∈ frontier (Set.Icc (-1 : ℝ) 1) at hx
    rw [frontier_Icc (by norm_num : (-1 : ℝ) ≤ 1)] at hx
    rcases hx with rfl | rfl
    · simp [h]
    · simp [h, show Real.pi * (1 + 1) = 2 * Real.pi by ring, Real.cos_two_pi]
  have hvec : shallowWaterSmoothIC =
      fun x ↦ ![if x ∈ Set.Icc (-1 : ℝ) 1 then h x else 1, 0] := rfl
  rw [hvec, continuous_pi_iff]
  intro i; fin_cases i
  · exact hif
  · exact continuous_const

/-- Initial datum for the standard dam-break shallow water Riemann problem. -/
@[expose] noncomputable def shallowWaterDamBreakIC (x : ℝ) : Fin 2 → ℝ :=
  if x < 0 then ![3, 0] else ![1, 0]

/-- Initial datum for the hydraulic flow shallow water Riemann problem. -/
@[expose] noncomputable def shallowWaterHydraulicFlowIC (x : ℝ) : Fin 2 → ℝ :=
  if x < 0 then ![10, 0] else ![1, 0]

/-- Initial datum for the compression flow shallow water Riemann problem. -/
@[expose] noncomputable def shallowWaterCompressionFlowIC (x : ℝ) : Fin 2 → ℝ :=
  if x < 0 then ![1, 1] else ![1, -1]

/-- Dimensionless Froude number $\mathrm{Fr} = (U_1 / U_0) / \sqrt{g U_0} = u / \sqrt{g h}$ for a
1D shallow water state $U = (h, h u)^T$. -/
noncomputable def shallowWaterFroudeNumber (g : ℝ) (U : Fin 2 → ℝ) : ℝ :=
  (U 1 / U 0) / Real.sqrt (g * U 0)

theorem shallowWaterFroudeNumber_def (g : ℝ) (U : Fin 2 → ℝ) :
    shallowWaterFroudeNumber g U = (U 1 / U 0) / Real.sqrt (g * U 0) := by rfl

@[simp]
theorem shallowWaterFroudeNumber_apply (g : ℝ) (U : Fin 2 → ℝ) :
    shallowWaterFroudeNumber g U = (U 1 / U 0) / Real.sqrt (g * U 0) := by rfl

/-- Sonic Froude transition: for $g > 0$ and $h = U_0 > 0$, the first characteristic speed
$\lambda_0 = u - \sqrt{g h}$ vanishes if and only if $\mathrm{Fr} = 1$. -/
theorem shallowWaterEigenvalues_zero_eq_zero_iff_froude {g : ℝ} (hg : 0 < g) {U : Fin 2 → ℝ}
    (hh : 0 < U 0) :
    shallowWaterEigenvalues g U 0 = 0 ↔ shallowWaterFroudeNumber g U = 1 := by
  have hc : 0 < Real.sqrt (g * U 0) := Real.sqrt_pos.mpr (mul_pos hg hh)
  rw [shallowWaterEigenvalues_zero, shallowWaterFroudeNumber_apply, sub_eq_zero,
    div_eq_one_iff_eq hc.ne']

/-- Subcritical Froude regime: for $g > 0$ and $h = U_0 > 0$, $\lambda_0 < 0$ if and only if
$\mathrm{Fr} < 1$. -/
theorem shallowWaterEigenvalues_zero_neg_iff_froude_lt_one {g : ℝ} (hg : 0 < g) {U : Fin 2 → ℝ}
    (hh : 0 < U 0) :
    shallowWaterEigenvalues g U 0 < 0 ↔ shallowWaterFroudeNumber g U < 1 := by
  have hc : 0 < Real.sqrt (g * U 0) := Real.sqrt_pos.mpr (mul_pos hg hh)
  rw [shallowWaterEigenvalues_zero, shallowWaterFroudeNumber_apply, sub_lt_zero, div_lt_one hc]

/-- Supercritical Froude regime: for $g > 0$ and $h = U_0 > 0$, $0 < \lambda_0$ if and only if
$1 < \mathrm{Fr}$. -/
theorem shallowWaterEigenvalues_zero_pos_iff_one_lt_froude {g : ℝ} (hg : 0 < g) {U : Fin 2 → ℝ}
    (hh : 0 < U 0) :
    0 < shallowWaterEigenvalues g U 0 ↔ 1 < shallowWaterFroudeNumber g U := by
  have hc : 0 < Real.sqrt (g * U 0) := Real.sqrt_pos.mpr (mul_pos hg hh)
  rw [shallowWaterEigenvalues_zero, shallowWaterFroudeNumber_apply, sub_pos, one_lt_div hc]

theorem shallowWaterDamBreakIC_def (x : ℝ) :
    shallowWaterDamBreakIC x = if x < 0 then ![3, 0] else ![1, 0] := rfl

theorem shallowWaterHydraulicFlowIC_def (x : ℝ) :
    shallowWaterHydraulicFlowIC x = if x < 0 then ![10, 0] else ![1, 0] := rfl

theorem shallowWaterCompressionFlowIC_def (x : ℝ) :
    shallowWaterCompressionFlowIC x = if x < 0 then ![1, 1] else ![1, -1] := rfl

/-- In the standard dam-break problem ($g = 1$), both states have one strictly negative and one
strictly positive characteristic speed. -/
theorem shallowWaterDamBreakIC_eigenvalues_sign (x : ℝ) :
    shallowWaterEigenvalues 1 (shallowWaterDamBreakIC x) 0 < 0 ∧
      0 < shallowWaterEigenvalues 1 (shallowWaterDamBreakIC x) 1 := by
  rw [shallowWaterDamBreakIC_def]
  split_ifs
  · simp only [shallowWaterEigenvalues_zero, shallowWaterEigenvalues_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, zero_div, zero_sub, zero_add, one_mul, neg_lt_zero, Real.sqrt_pos]
    norm_num
  · simp only [shallowWaterEigenvalues_zero, shallowWaterEigenvalues_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, zero_div, zero_sub, zero_add, one_mul, Real.sqrt_one]
    norm_num

/-- In the hydraulic-flow Riemann problem ($g = 1$), water height is strictly positive everywhere
and both initial left and right states are subcritical ($\mathrm{Fr} = 0 < 1$, with $\lambda_0 < 0$
and $0 < \lambda_1$). -/
theorem shallowWaterHydraulicFlowIC_height_pos_and_eigenvalues_sign (x : ℝ) :
    0 < shallowWaterHydraulicFlowIC x 0 ∧
      shallowWaterFroudeNumber 1 (shallowWaterHydraulicFlowIC x) = 0 ∧
      shallowWaterEigenvalues 1 (shallowWaterHydraulicFlowIC x) 0 < 0 ∧
      0 < shallowWaterEigenvalues 1 (shallowWaterHydraulicFlowIC x) 1 := by
  rw [shallowWaterHydraulicFlowIC_def]
  split_ifs
  · refine ⟨by norm_num, ?_, ?_, ?_⟩
    · simp [shallowWaterFroudeNumber_apply]
    · simp only [shallowWaterEigenvalues_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
        zero_div, zero_sub, one_mul, neg_lt_zero, Real.sqrt_pos]
      norm_num
    · simp only [shallowWaterEigenvalues_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        zero_div, zero_add, one_mul, Real.sqrt_pos]
      norm_num
  · refine ⟨by norm_num, ?_, ?_, ?_⟩
    · simp [shallowWaterFroudeNumber_apply]
    · simp only [shallowWaterEigenvalues_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
        zero_div, zero_sub, one_mul, Real.sqrt_one]
      norm_num
    · simp only [shallowWaterEigenvalues_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        zero_div, zero_add, one_mul, Real.sqrt_one]
      norm_num

/-- Left compression-flow state $U = (1, 1)^T$ with $g = 1$ has zero first eigenvalue. -/
theorem shallowWaterCompressionFlow_eigenvalue_zero_left :
    shallowWaterEigenvalues 1 ![1, 1] 0 = 0 := by
  simp [shallowWaterEigenvalues_zero]

/-- Right compression-flow state $U = (1, -1)^T$ with $g = 1$ has zero second eigenvalue. -/
theorem shallowWaterCompressionFlow_eigenvalue_zero_right :
    shallowWaterEigenvalues 1 ![1, -1] 1 = 0 := by
  simp [shallowWaterEigenvalues_one]

/-- Every point of the compression-flow initial condition ($g = 1$) has a vanishing eigenvalue. -/
theorem shallowWaterCompressionFlowIC_has_zero_eigenvalue (x : ℝ) :
    ∃ k : Fin 2, shallowWaterEigenvalues 1 (shallowWaterCompressionFlowIC x) k = 0 := by
  rw [shallowWaterCompressionFlowIC_def]
  split_ifs
  · exact ⟨0, shallowWaterCompressionFlow_eigenvalue_zero_left⟩
  · exact ⟨1, shallowWaterCompressionFlow_eigenvalue_zero_right⟩

end ShallowWater

/-! ### Section 5.2: Three-Dimensional Compressible Euler Equations -/

section CompressibleEuler

open TauCeti.PDE.CompressibleEuler

private lemma kineticEnergy_smul (r : ℝ) (Q : Fin 5 → ℝ) :
    kineticEnergy (r • Q) = r * kineticEnergy Q := by
  rw [kineticEnergy_def, kineticEnergy_def]
  by_cases hr : r = 0
  · subst hr; simp
  by_cases hρ : Q 0 = 0
  · simp [hρ]
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp [hr, hρ]

private lemma pressure_smul (γ r : ℝ) (Q : Fin 5 → ℝ) :
    pressure γ (r • Q) = r * pressure γ Q := by
  rw [pressure_def, pressure_def, kineticEnergy_smul]
  simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- Global degree-1 homogeneity of each directional ideal-gas Euler flux $Q \mapsto f_d(Q)$
on $\mathbb{R}^5$ (including totalized division at $Q_0 = 0$). -/
theorem eulerFlux_isHomogeneousMap (γ : ℝ) (d : Fin 3) :
    IsHomogeneousMap ℝ (fun Q ↦ eulerFlux γ Q d) := by
  intro r Q; ext i
  by_cases hr : r = 0
  · subst hr
    match d with
    | 0 => fin_cases i <;> simp [pressure_def, kineticEnergy_def]
    | 1 => fin_cases i <;> simp [pressure_def, kineticEnergy_def]
    | 2 => fin_cases i <;> simp [pressure_def, kineticEnergy_def]
  by_cases hρ : Q 0 = 0
  · match d with
    | 0 => fin_cases i <;> simp [pressure_smul, hρ]
    | 1 => fin_cases i <;> simp [pressure_smul, hρ]
    | 2 => fin_cases i <;> simp [pressure_smul, hρ]
  match d with
  | 0 => fin_cases i <;> simp [pressure_smul] <;> field_simp [hr, hρ]
  | 1 => fin_cases i <;> simp [pressure_smul] <;> field_simp [hr, hρ]
  | 2 => fin_cases i <;> simp [pressure_smul] <;> field_simp [hr, hρ]

/-- Global degree-1 homogeneity of the normal Euler flux $Q \mapsto F_n(Q)$ in any direction
$n \in \mathbb{R}^3$. -/
theorem normalFlux_isHomogeneousMap (γ : ℝ) (n : Fin 3 → ℝ) :
    IsHomogeneousMap ℝ (fun Q ↦ normalFlux γ Q n) := by
  intro r Q; dsimp only
  rw [normalFlux_def, normalFlux_def, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [(eulerFlux_isHomogeneousMap γ 0 r Q), (eulerFlux_isHomogeneousMap γ 1 r Q),
    (eulerFlux_isHomogeneousMap γ 2 r Q)]
  ext i; simp only [Fin.isValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Discrete D2Q5 centered equilibrium for the planar 2D Euler flux satisfies both moment
conditions for $\xi \neq 0$. -/
theorem centeredEq2D_eulerFlux_moments {ξ : ℝ} (hξ : ξ ≠ 0) (γ : ℝ) :
    HasFirstMoment (centeredEq2D ξ (fun Q (d : Fin 2) ↦ eulerFlux γ Q d.castSucc)) ∧
      HasSecondMoment (d2q5Velocities ξ)
        (centeredEq2D ξ (fun Q (d : Fin 2) ↦ eulerFlux γ Q d.castSucc))
        (fun Q (d : Fin 2) ↦ eulerFlux γ Q d.castSucc) :=
  ⟨centeredEq2D_firstMoment ξ _, centeredEq2D_secondMoment hξ _⟩

/-- Exact conservative state of the 2D sinusoidal entropy wave solution embedded in 3D, with
$\rho(x, y, t) = 1 + 0.1 \sin(2\pi(x + y - 2t))$, $u = v = 1$, $w = 0$, and $p = 1$. -/
@[expose]
noncomputable def eulerSinusoidalEntropyWave (γ : ℝ) (x : Fin 3 → ℝ) (t : ℝ) : Fin 5 → ℝ :=
  primToCons γ
    ![1 + (1 / 10 : ℝ) * Real.sin (2 * Real.pi * (x 0 + x 1 - 2 * t)), 1, 1, 0, 1]

theorem eulerSinusoidalEntropyWave_def (γ : ℝ) (x : Fin 3 → ℝ) (t : ℝ) :
    eulerSinusoidalEntropyWave γ x t =
      primToCons γ
        ![1 + (1 / 10 : ℝ) * Real.sin (2 * Real.pi * (x 0 + x 1 - 2 * t)), 1, 1, 0, 1] := rfl

/-- Density of `eulerSinusoidalEntropyWave` satisfies $0.9 \le \rho \le 1.1$ everywhere. -/
theorem eulerSinusoidalEntropyWave_density_bounds (γ : ℝ) (x : Fin 3 → ℝ) (t : ℝ) :
    (9 / 10 : ℝ) ≤ density (eulerSinusoidalEntropyWave γ x t) ∧
      density (eulerSinusoidalEntropyWave γ x t) ≤ (11 / 10 : ℝ) := by
  rw [eulerSinusoidalEntropyWave_def, density_primToCons]
  simp only [Matrix.cons_val_zero]
  have h1 := Real.neg_one_le_sin (2 * Real.pi * (x 0 + x 1 - 2 * t))
  have h2 := Real.sin_le_one (2 * Real.pi * (x 0 + x 1 - 2 * t))
  constructor <;> linarith

/-- Physical admissibility of `eulerSinusoidalEntropyWave` for every $\gamma > 1$. -/
theorem eulerSinusoidalEntropyWave_isPhysical {γ : ℝ} (hγ : 1 < γ) (x : Fin 3 → ℝ) (t : ℝ) :
    IsPhysical γ (eulerSinusoidalEntropyWave γ x t) := by
  rw [eulerSinusoidalEntropyWave_def, isPhysical_primToCons_iff]
  have hlo := (eulerSinusoidalEntropyWave_density_bounds γ x t).1
  rw [eulerSinusoidalEntropyWave_def, density_primToCons] at hlo
  exact ⟨hγ, by linarith, zero_lt_one⟩

/-- Squared Mach number of `eulerSinusoidalEntropyWave` for air ($\gamma = 7 / 5$) lies in
$[9/7, 11/7]$ everywhere. -/
theorem eulerSinusoidalEntropyWave_mach_sq_bounds (x : Fin 3 → ℝ) (t : ℝ) :
    let Q := eulerSinusoidalEntropyWave (7 / 5) x t
    (9 / 7 : ℝ) ≤ (velocity Q ⬝ᵥ velocity Q) / (soundSpeed (7 / 5) Q) ^ 2 ∧
      (velocity Q ⬝ᵥ velocity Q) / (soundSpeed (7 / 5) Q) ^ 2 ≤ (11 / 7 : ℝ) := by
  intro Q
  have hQ : IsPhysical (7 / 5) Q := eulerSinusoidalEntropyWave_isPhysical (by norm_num) x t
  have hρ_ne : (![1 + (1 / 10 : ℝ) * Real.sin (2 * Real.pi * (x 0 + x 1 - 2 * t)),
      1, 1, 0, 1] : Fin 5 → ℝ) 0 ≠ 0 := by
    simpa [Q, eulerSinusoidalEntropyWave_def] using hQ.density_ne_zero
  have hvel : velocity Q = ![1, 1, 0] := by
    rw [show Q = primToCons (7 / 5) ![1 + (1 / 10 : ℝ) *
        Real.sin (2 * Real.pi * (x 0 + x 1 - 2 * t)), 1, 1, 0, 1] from rfl]
    rw [velocity_primToCons (γ := 7 / 5) hρ_ne]
    simp
  have hp : pressure (7 / 5) Q = 1 := by
    rw [show Q = primToCons (7 / 5) ![1 + (1 / 10 : ℝ) *
        Real.sin (2 * Real.pi * (x 0 + x 1 - 2 * t)), 1, 1, 0, 1] from rfl]
    rw [pressure_primToCons (γ := 7 / 5) (by norm_num) hρ_ne]
    simp
  have hcsq : (soundSpeed (7 / 5) Q) ^ 2 = (7 / 5 : ℝ) / Q 0 := by
    rw [soundSpeed_sq hQ, hp, mul_one]
  have hvdot : velocity Q ⬝ᵥ velocity Q = 2 := by
    rw [hvel]; simp [dotProduct, Fin.sum_univ_three]; norm_num
  have hratio : (velocity Q ⬝ᵥ velocity Q) / (soundSpeed (7 / 5) Q) ^ 2 =
      (10 / 7 : ℝ) * density Q := by
    rw [hvdot, hcsq, density_def]; field_simp [hQ.density_ne_zero]; ring
  rw [hratio]
  obtain ⟨hlo, hhi⟩ := eulerSinusoidalEntropyWave_density_bounds (7 / 5) x t
  constructor <;> linarith

private lemma hasDerivAt_entropyWave_line {γ : ℝ} (hγ : γ ≠ 1) {ξ : ℝ → ℝ} {dξ s : ℝ}
    (hξ : HasDerivAt ξ dξ s) :
    let ρ r := 1 + (1 / 10 : ℝ) * Real.sin (2 * Real.pi * ξ r)
    let dρ := dξ * ((1 / 10 : ℝ) * (Real.cos (2 * Real.pi * ξ s) * (2 * Real.pi)))
    HasDerivAt (fun r ↦ primToCons γ ![ρ r, 1, 1, 0, 1]) ![dρ, dρ, dρ, 0, dρ] s ∧
      HasDerivAt (fun r ↦ eulerFlux γ (primToCons γ ![ρ r, 1, 1, 0, 1]) 0)
        ![dρ, dρ, dρ, 0, dρ] s ∧
      HasDerivAt (fun r ↦ eulerFlux γ (primToCons γ ![ρ r, 1, 1, 0, 1]) 1)
        ![dρ, dρ, dρ, 0, dρ] s := by
  intro ρ dρ
  have hsin : HasDerivAt (fun r ↦ Real.sin (2 * Real.pi * ξ r))
      (Real.cos (2 * Real.pi * ξ s) * (2 * Real.pi * dξ)) s :=
    (hξ.const_mul (2 * Real.pi)).sin
  have hρ : HasDerivAt ρ dρ s := by
    convert (hsin.const_mul (1 / 10 : ℝ)).const_add 1 using 1
    dsimp only [dρ]; ring
  have hρ_pos : ∀ r, 0 < ρ r := fun r ↦ by
    have hs := Real.neg_one_le_sin (2 * Real.pi * ξ r); dsimp only [ρ]; linarith
  have hE : HasDerivAt (fun r ↦ (1 : ℝ) / (γ - 1) + ρ r * (1 ^ 2 + 1 ^ 2 + 0 ^ 2) / 2) dρ s := by
    rw [show (fun r ↦ (1 : ℝ) / (γ - 1) + ρ r * (1 ^ 2 + 1 ^ 2 + 0 ^ 2) / 2) =
        fun r ↦ 1 / (γ - 1) + ρ r from funext fun r ↦ by ring]
    simpa using hρ.const_add (1 / (γ - 1))
  refine ⟨?_, ?_, ?_⟩
  · rw [hasDerivAt_pi]; intro i; fin_cases i
    · simpa [primToCons_zero] using hρ
    · simpa [primToCons_one, mul_one] using hρ
    · simpa [primToCons_two, mul_one] using hρ
    · simpa [primToCons_three, mul_zero] using hasDerivAt_const s (0 : ℝ)
    · simpa [primToCons_four] using hE
  · have hfun : (fun r ↦ eulerFlux γ (primToCons γ ![ρ r, 1, 1, 0, 1]) 0) =
        fun r ↦ ![ρ r, ρ r + 1, ρ r, 0, ρ r + (1 / (γ - 1) + 1)] := by
      ext r i; rw [eulerFlux_primToCons_zero hγ (ne_of_gt (hρ_pos r))]
      fin_cases i <;> simp [primToCons_four]; ring
    rw [hfun, hasDerivAt_pi]; intro i; fin_cases i
    · simpa using hρ
    · simpa using hρ.add_const 1
    · simpa using hρ
    · simpa using hasDerivAt_const s (0 : ℝ)
    · simpa using hρ.add_const (1 / (γ - 1) + 1)
  · have hfun : (fun r ↦ eulerFlux γ (primToCons γ ![ρ r, 1, 1, 0, 1]) 1) =
        fun r ↦ ![ρ r, ρ r, ρ r + 1, 0, ρ r + (1 / (γ - 1) + 1)] := by
      ext r i; rw [eulerFlux_primToCons_one hγ (ne_of_gt (hρ_pos r))]
      fin_cases i <;> simp [primToCons_four]; ring
    rw [hfun, hasDerivAt_pi]; intro i; fin_cases i
    · simpa using hρ
    · simpa using hρ
    · simpa using hρ.add_const 1
    · simpa using hasDerivAt_const s (0 : ℝ)
    · simpa using hρ.add_const (1 / (γ - 1) + 1)

/-- The 2D sinusoidal entropy wave is an exact global classical solution of the compressible Euler
equations on $\mathbb{R}^3 \times \mathbb{R}$ for every $\gamma > 1$. -/
theorem eulerSinusoidalEntropyWave_isClassicalEulerSolution {γ : ℝ} (hγ : 1 < γ) :
    IsClassicalEulerSolution γ (eulerSinusoidalEntropyWave γ) Set.univ := by
  apply isClassicalEulerSolution_of_hasDerivAt
  intro x t _
  have hγ1 : γ ≠ 1 := ne_of_gt hγ
  let dρ := (1 / 10 : ℝ) * (Real.cos (2 * Real.pi * (x 0 + x 1 - 2 * t)) * (2 * Real.pi))
  have hdt := (hasDerivAt_entropyWave_line hγ1 (ξ := fun r ↦ x 0 + x 1 - 2 * r) (dξ := -2)
    (s := t) (by simpa using ((hasDerivAt_id t).const_mul (2 : ℝ)).const_sub (x 0 + x 1))).1
  have hdx0 := (hasDerivAt_entropyWave_line hγ1 (ξ := fun r ↦ r + x 1 - 2 * t) (dξ := 1)
    (s := x 0) (by simpa using ((hasDerivAt_id (x 0)).add_const (x 1)).sub_const (2 * t))).2.1
  have hdx1 := (hasDerivAt_entropyWave_line hγ1 (ξ := fun r ↦ x 0 + r - 2 * t) (dξ := 1)
    (s := x 1) (by simpa using ((hasDerivAt_id (x 1)).const_add (x 0)).sub_const (2 * t))).2.2
  have hdx2 : HasDerivAt
      (fun s ↦ eulerFlux γ (eulerSinusoidalEntropyWave γ (Function.update x 2 s) t) 2)
      0 (x 2) := by
    rw [show (fun s ↦ eulerFlux γ (eulerSinusoidalEntropyWave γ (Function.update x 2 s) t) 2) =
        fun _ ↦ eulerFlux γ (eulerSinusoidalEntropyWave γ x t) 2 from by
      ext s i; simp [eulerSinusoidalEntropyWave_def]]
    exact hasDerivAt_const (x 2) _
  change HasDerivAt (fun s ↦ eulerSinusoidalEntropyWave γ x s) _ t at hdt
  rw [show (fun r ↦ eulerFlux γ (primToCons γ ![1 + (1 / 10 : ℝ) *
      Real.sin (2 * Real.pi * (r + x 1 - 2 * t)), 1, 1, 0, 1]) 0) =
      fun s ↦ eulerFlux γ (eulerSinusoidalEntropyWave γ (Function.update x 0 s) t) 0 from by
    ext s i; simp [eulerSinusoidalEntropyWave_def]] at hdx0
  rw [show (fun r ↦ eulerFlux γ (primToCons γ ![1 + (1 / 10 : ℝ) *
      Real.sin (2 * Real.pi * (x 0 + r - 2 * t)), 1, 1, 0, 1]) 1) =
      fun s ↦ eulerFlux γ (eulerSinusoidalEntropyWave γ (Function.update x 1 s) t) 1 from by
    ext s i; simp [eulerSinusoidalEntropyWave_def]] at hdx1
  refine ⟨eulerSinusoidalEntropyWave_isPhysical hγ x t, ![-2 * dρ, -2 * dρ, -2 * dρ, 0, -2 * dρ],
    ![![dρ, dρ, dρ, 0, dρ], ![dρ, dρ, dρ, 0, dρ], 0], hdt, ?_, ?_⟩
  · intro j; match j with
    | 0 => simpa [dρ] using hdx0
    | 1 => simpa [dρ] using hdx1
    | 2 => exact hdx2
  · rw [Fin.sum_univ_three]; ext i; fin_cases i <;> simp <;> ring

/-- Conservative state of the smooth convected 2D isentropic Euler vortex centered at $(0, 0)$
with background velocity $(1, 1, 0)$, reusing `TauCeti.PDE.CompressibleEuler.shuVortex`. -/
@[expose]
noncomputable def eulerSmoothVortex (γ ε : ℝ) (x : Fin 3 → ℝ) (t : ℝ) : Fin 5 → ℝ :=
  shuVortex γ ε ![1, 1, 0] 0 0 x t

theorem eulerSmoothVortex_def (γ ε : ℝ) (x : Fin 3 → ℝ) (t : ℝ) :
    eulerSmoothVortex γ ε x t = shuVortex γ ε ![1, 1, 0] 0 0 x t := rfl

/-- At $t = 0$, `eulerSmoothVortex` recovers the polytropic pressure law $p = \rho^\gamma$ and
vortex velocity profile whenever the temperature $T$ is positive and $\gamma > 1$. -/
theorem eulerSmoothVortex_at_zero {γ ε : ℝ} (hγ : 1 < γ)
    (hε : (γ - 1) * ε ^ 2 * Real.exp 1 < 8 * γ * Real.pi ^ 2) (x : Fin 3 → ℝ) :
    let Q := eulerSmoothVortex γ ε x 0
    let rSq := x 0 ^ 2 + x 1 ^ 2
    let E := Real.exp ((1 - rSq) / 2)
    pressure γ Q = (density Q) ^ γ ∧
      velocity Q = ![1 - ε / (2 * Real.pi) * E * x 1, 1 + ε / (2 * Real.pi) * E * x 0, 0] := by
  intro Q rSq E
  have hT : 0 < shuVortexTemp γ ε ![1, 1, 0] 0 0 x 0 := shuVortexTemp_pos hγ hε x 0
  have hρ_pos : 0 < shuVortexTemp γ ε ![1, 1, 0] 0 0 x 0 ^ (1 / (γ - 1)) :=
    Real.rpow_pos_of_pos hT _
  have hprim : Q = primToCons γ (shuVortexPrim γ ε ![1, 1, 0] 0 0 x 0) := rfl
  have hp : pressure γ Q = shuVortexPrim γ ε ![1, 1, 0] 0 0 x 0 4 := by
    rw [hprim, pressure_primToCons (ne_of_gt hγ) (ne_of_gt hρ_pos)]
  have hdens : density Q = shuVortexTemp γ ε ![1, 1, 0] 0 0 x 0 ^ (1 / (γ - 1)) := by
    rw [hprim, density_primToCons]; rfl
  have hpow : (shuVortexTemp γ ε ![1, 1, 0] 0 0 x 0 ^ (1 / (γ - 1))) ^ γ =
      shuVortexTemp γ ε ![1, 1, 0] 0 0 x 0 ^ (γ / (γ - 1)) := by
    rw [← Real.rpow_mul hT.le]; congr 1; ring
  refine ⟨?_, ?_⟩
  · rw [hp, hdens, hpow]; rfl
  · rw [hprim, velocity_primToCons (ne_of_gt hρ_pos)]; simp [shuVortexPrim_def, rSq, E]

/-- Under the sharp amplitude bound $(\gamma - 1)\varepsilon^2 e < 8 \gamma \pi^2$,
`eulerSmoothVortex` is an exact global classical solution of the compressible Euler equations on
$\mathbb{R}^3 \times \mathbb{R}$. -/
theorem eulerSmoothVortex_isClassicalEulerSolution {γ ε : ℝ} (hγ : 1 < γ)
    (hε : (γ - 1) * ε ^ 2 * Real.exp 1 < 8 * γ * Real.pi ^ 2) :
    IsClassicalEulerSolution γ (eulerSmoothVortex γ ε) Set.univ :=
  shuVortex_isClassicalEulerSolution hγ hε

/-- Air ($\gamma = 7/5$) translating smooth vortex with strength $\varepsilon = 5$ is an exact
classical Euler solution on $\mathbb{R}^3 \times \mathbb{R}$. -/
theorem eulerSmoothVortex_air_isClassicalEulerSolution :
    IsClassicalEulerSolution (7 / 5) (eulerSmoothVortex (7 / 5) 5) Set.univ :=
  shuVortex_air_translating_isClassicalEulerSolution

/-- Initial datum for the 1D Sod shock tube problem ($\gamma = 7 / 5$). -/
@[expose] noncomputable def eulerSodIC (x : ℝ) : Fin 5 → ℝ :=
  if x < 0 then primToCons (7 / 5) ![1, 0, 0, 0, 1]
  else primToCons (7 / 5) ![1 / 8, 0, 0, 0, 1 / 10]

/-- Initial datum for the 1D Leblanc shock tube problem ($\gamma = 5 / 3$, $x_0 = 3$). -/
@[expose] noncomputable def eulerLeblancIC (x : ℝ) : Fin 5 → ℝ :=
  if x < 3 then primToCons (5 / 3) ![1, 0, 0, 0, 6667 / 100000]
  else primToCons (5 / 3) ![1 / 1000, 0, 0, 0, 6667 / 1000000000000]

/-- Initial datum for the 1D sonic fixed point shock tube problem ($\gamma = 7 / 5$,
$x_0 = -2 / 5$). -/
@[expose] noncomputable def eulerSonicIC (x : ℝ) : Fin 5 → ℝ :=
  if x < -2 / 5 then primToCons (7 / 5) ![1, 3 / 4, 0, 0, 1]
  else primToCons (7 / 5) ![1 / 8, 3 / 4, 0, 0, 1 / 10]

theorem eulerSodIC_def (x : ℝ) :
    eulerSodIC x = if x < 0 then primToCons (7 / 5) ![1, 0, 0, 0, 1]
      else primToCons (7 / 5) ![1 / 8, 0, 0, 0, 1 / 10] := rfl

theorem eulerLeblancIC_def (x : ℝ) :
    eulerLeblancIC x = if x < 3 then primToCons (5 / 3) ![1, 0, 0, 0, 6667 / 100000]
      else primToCons (5 / 3) ![1 / 1000, 0, 0, 0, 6667 / 1000000000000] := rfl

theorem eulerSonicIC_def (x : ℝ) :
    eulerSonicIC x = if x < -2 / 5 then primToCons (7 / 5) ![1, 3 / 4, 0, 0, 1]
      else primToCons (7 / 5) ![1 / 8, 3 / 4, 0, 0, 1 / 10] := rfl

/-- All three 1D Euler Riemann initial conditions (`eulerSodIC`, `eulerLeblancIC`,
`eulerSonicIC`) are physically admissible everywhere. -/
theorem eulerRiemannIC_isPhysical (x : ℝ) :
    IsPhysical (7 / 5) (eulerSodIC x) ∧ IsPhysical (5 / 3) (eulerLeblancIC x) ∧
      IsPhysical (7 / 5) (eulerSonicIC x) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [eulerSodIC_def]; split_ifs <;> rw [isPhysical_primToCons_iff] <;> norm_num
  · rw [eulerLeblancIC_def]; split_ifs <;> rw [isPhysical_primToCons_iff] <;> norm_num
  · rw [eulerSonicIC_def]; split_ifs <;> rw [isPhysical_primToCons_iff] <;> norm_num

end CompressibleEuler

/-! ### Section 5.3: Ideal Magnetohydrodynamics with Hyperbolic Divergence Cleaning -/

section IdealMhd

/-- Ideal-gas thermal pressure
$p = (\gamma - 1)\left(E - \frac{\|\mathbf{m}\|^2}{2\rho} - \frac{\|\mathbf{B}\|^2}{2}\right)$
for a 9-component conservative MHD-DC state
$U = (\rho, m_1, m_2, m_3, E, B_1, B_2, B_3, \psi)$. -/
@[expose]
noncomputable def idealMhdPressure (γ : ℝ) (U : Fin 9 → ℝ) : ℝ :=
  (γ - 1) * (U 4 - (U 1 ^ 2 + U 2 ^ 2 + U 3 ^ 2) / (2 * U 0) -
    (U 5 ^ 2 + U 6 ^ 2 + U 7 ^ 2) / 2)

theorem idealMhdPressure_def (γ : ℝ) (U : Fin 9 → ℝ) :
    idealMhdPressure γ U =
      (γ - 1) * (U 4 - (U 1 ^ 2 + U 2 ^ 2 + U 3 ^ 2) / (2 * U 0) -
        (U 5 ^ 2 + U 6 ^ 2 + U 7 ^ 2) / 2) := rfl

/-- Physical admissibility predicate for a 9-component ideal MHD-DC state: $\gamma > 1$,
$\rho > 0$, and thermal pressure $p > 0$. -/
def idealMhdIsPhysical (γ : ℝ) (U : Fin 9 → ℝ) : Prop :=
  1 < γ ∧ 0 < U 0 ∧ 0 < idealMhdPressure γ U

@[simp]
theorem idealMhdIsPhysical_iff (γ : ℝ) (U : Fin 9 → ℝ) :
    idealMhdIsPhysical γ U ↔ 1 < γ ∧ 0 < U 0 ∧ 0 < idealMhdPressure γ U := Iff.rfl

/-- Map from primitive ideal MHD-DC variables $(\rho, u, v, w, p, B_1, B_2, B_3, \psi)$ to
conservative variables $(\rho, \rho u, \rho v, \rho w, E, B_1, B_2, B_3, \psi)$. -/
@[expose]
noncomputable def idealMhdPrimToCons (γ : ℝ) (V : Fin 9 → ℝ) : Fin 9 → ℝ :=
  ![V 0, V 0 * V 1, V 0 * V 2, V 0 * V 3,
    V 4 / (γ - 1) + V 0 * (V 1 ^ 2 + V 2 ^ 2 + V 3 ^ 2) / 2 +
      (V 5 ^ 2 + V 6 ^ 2 + V 7 ^ 2) / 2,
    V 5, V 6, V 7, V 8]

theorem idealMhdPrimToCons_def (γ : ℝ) (V : Fin 9 → ℝ) :
    idealMhdPrimToCons γ V =
      ![V 0, V 0 * V 1, V 0 * V 2, V 0 * V 3,
        V 4 / (γ - 1) + V 0 * (V 1 ^ 2 + V 2 ^ 2 + V 3 ^ 2) / 2 +
          (V 5 ^ 2 + V 6 ^ 2 + V 7 ^ 2) / 2,
        V 5, V 6, V 7, V 8] := rfl

/-- Recovering thermal pressure from `idealMhdPrimToCons` whenever $\gamma \neq 1$. -/
theorem idealMhdPressure_primToCons {γ : ℝ} (V : Fin 9 → ℝ) (hγ : γ ≠ 1) :
    idealMhdPressure γ (idealMhdPrimToCons γ V) = V 4 := by
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  change (γ - 1) * ((V 4 / (γ - 1) + V 0 * (V 1 ^ 2 + V 2 ^ 2 + V 3 ^ 2) / 2 +
      (V 5 ^ 2 + V 6 ^ 2 + V 7 ^ 2) / 2) -
    ((V 0 * V 1) ^ 2 + (V 0 * V 2) ^ 2 + (V 0 * V 3) ^ 2) / (2 * V 0) -
    (V 5 ^ 2 + V 6 ^ 2 + V 7 ^ 2) / 2) = V 4
  by_cases hρ : V 0 = 0
  · simp [hρ]
    field_simp [hγ1]
  · field_simp [hγ1, hρ]
    ring

/-- Physical admissibility of `idealMhdPrimToCons γ V` iff $\gamma > 1$, $\rho > 0$, $p > 0$. -/
theorem idealMhdIsPhysical_primToCons_iff {γ : ℝ} {V : Fin 9 → ℝ} :
    idealMhdIsPhysical γ (idealMhdPrimToCons γ V) ↔ 1 < γ ∧ 0 < V 0 ∧ 0 < V 4 := by
  constructor
  · rintro ⟨hγ, hρ, hp⟩
    have hρ' : 0 < V 0 := by simpa [idealMhdPrimToCons_def] using hρ
    rw [idealMhdPressure_primToCons V (ne_of_gt hγ)] at hp
    exact ⟨hγ, hρ', hp⟩
  · rintro ⟨hγ, hρ, hp⟩
    refine ⟨hγ, by simpa [idealMhdPrimToCons_def] using hρ, ?_⟩
    rwa [idealMhdPressure_primToCons V (ne_of_gt hγ)]

/-- Directional flux $F^{(d)}(U)$ for the 9-component ideal MHD system with hyperbolic divergence
cleaning speed $c_h$ in coordinate directions $d \in \{0, 1, 2\}$. -/
@[expose]
noncomputable def idealMhdFlux (γ ch : ℝ) (d : Fin 3) (U : Fin 9 → ℝ) : Fin 9 → ℝ :=
  let pTot := idealMhdPressure γ U + (U 5 ^ 2 + U 6 ^ 2 + U 7 ^ 2) / 2
  let bDotU := (U 5 * U 1 + U 6 * U 2 + U 7 * U 3) / U 0
  ![![U 1, U 1 * U 1 / U 0 + pTot - U 5 ^ 2, U 1 * U 2 / U 0 - U 5 * U 6,
      U 1 * U 3 / U 0 - U 5 * U 7, (U 4 + pTot) * (U 1 / U 0) - bDotU * U 5,
      U 8, (U 1 / U 0) * U 6 - U 5 * (U 2 / U 0), (U 1 / U 0) * U 7 - U 5 * (U 3 / U 0),
      ch ^ 2 * U 5],
    ![U 2, U 2 * U 1 / U 0 - U 6 * U 5, U 2 * U 2 / U 0 + pTot - U 6 ^ 2,
      U 2 * U 3 / U 0 - U 6 * U 7, (U 4 + pTot) * (U 2 / U 0) - bDotU * U 6,
      (U 2 / U 0) * U 5 - U 6 * (U 1 / U 0), U 8, (U 2 / U 0) * U 7 - U 6 * (U 3 / U 0),
      ch ^ 2 * U 6],
    ![U 3, U 3 * U 1 / U 0 - U 7 * U 5, U 3 * U 2 / U 0 - U 7 * U 6,
      U 3 * U 3 / U 0 + pTot - U 7 ^ 2, (U 4 + pTot) * (U 3 / U 0) - bDotU * U 7,
      (U 3 / U 0) * U 5 - U 7 * (U 1 / U 0), (U 3 / U 0) * U 6 - U 7 * (U 2 / U 0), U 8,
      ch ^ 2 * U 7]] d

@[simp] theorem idealMhdFlux_zero (γ ch : ℝ) (U : Fin 9 → ℝ) :
    idealMhdFlux γ ch 0 U =
      let pTot := idealMhdPressure γ U + (U 5 ^ 2 + U 6 ^ 2 + U 7 ^ 2) / 2
      let bDotU := (U 5 * U 1 + U 6 * U 2 + U 7 * U 3) / U 0
      ![U 1, U 1 * U 1 / U 0 + pTot - U 5 ^ 2, U 1 * U 2 / U 0 - U 5 * U 6,
        U 1 * U 3 / U 0 - U 5 * U 7, (U 4 + pTot) * (U 1 / U 0) - bDotU * U 5,
        U 8, (U 1 / U 0) * U 6 - U 5 * (U 2 / U 0), (U 1 / U 0) * U 7 - U 5 * (U 3 / U 0),
        ch ^ 2 * U 5] := rfl

@[simp] theorem idealMhdFlux_one (γ ch : ℝ) (U : Fin 9 → ℝ) :
    idealMhdFlux γ ch 1 U =
      let pTot := idealMhdPressure γ U + (U 5 ^ 2 + U 6 ^ 2 + U 7 ^ 2) / 2
      let bDotU := (U 5 * U 1 + U 6 * U 2 + U 7 * U 3) / U 0
      ![U 2, U 2 * U 1 / U 0 - U 6 * U 5, U 2 * U 2 / U 0 + pTot - U 6 ^ 2,
        U 2 * U 3 / U 0 - U 6 * U 7, (U 4 + pTot) * (U 2 / U 0) - bDotU * U 6,
        (U 2 / U 0) * U 5 - U 6 * (U 1 / U 0), U 8, (U 2 / U 0) * U 7 - U 6 * (U 3 / U 0),
        ch ^ 2 * U 6] := rfl

@[simp] theorem idealMhdFlux_two (γ ch : ℝ) (U : Fin 9 → ℝ) :
    idealMhdFlux γ ch 2 U =
      let pTot := idealMhdPressure γ U + (U 5 ^ 2 + U 6 ^ 2 + U 7 ^ 2) / 2
      let bDotU := (U 5 * U 1 + U 6 * U 2 + U 7 * U 3) / U 0
      ![U 3, U 3 * U 1 / U 0 - U 7 * U 5, U 3 * U 2 / U 0 - U 7 * U 6,
        U 3 * U 3 / U 0 + pTot - U 7 ^ 2, (U 4 + pTot) * (U 3 / U 0) - bDotU * U 7,
        (U 3 / U 0) * U 5 - U 7 * (U 1 / U 0), (U 3 / U 0) * U 6 - U 7 * (U 2 / U 0), U 8,
        ch ^ 2 * U 7] := rfl

/-- Hydrodynamic limit: when the magnetic field $\mathbf{B} = 0$, the first five components of
`idealMhdFlux` coincide with `eulerFlux`. -/
theorem idealMhdFlux_eq_eulerFlux_of_magnetic_zero (γ ch : ℝ) (d : Fin 3) {U : Fin 9 → ℝ}
    (hB0 : U 5 = 0) (hB1 : U 6 = 0) (hB2 : U 7 = 0) (i : Fin 5) :
    idealMhdFlux γ ch d U (Fin.castAdd 4 i) =
      TauCeti.PDE.CompressibleEuler.eulerFlux γ ![U 0, U 1, U 2, U 3, U 4] d i := by
  have hp : idealMhdPressure γ U =
      TauCeti.PDE.CompressibleEuler.pressure γ ![U 0, U 1, U 2, U 3, U 4] := by
    simp [idealMhdPressure_def, TauCeti.PDE.CompressibleEuler.pressure_def,
      TauCeti.PDE.CompressibleEuler.kineticEnergy_def, hB0, hB1, hB2]
  match d with
  | 0 => fin_cases i <;> simp [hp, hB0, hB1, hB2]; ring
  | 1 => fin_cases i <;> simp [hp, hB0, hB1, hB2]; ring
  | 2 => fin_cases i <;> simp [hp, hB0, hB1, hB2]; ring

/-- For every $\gamma, c_h \in \mathbb{R}$ and every direction $d \in \mathrm{Fin}\,3$, the
ideal MHD-DC flux fails to be homogeneous of degree $1$ (witnessed on a physically admissible
state for $\gamma > 1$). -/
theorem not_isHomogeneousMap_idealMhdFlux (γ ch : ℝ) (d : Fin 3) :
    ¬ IsHomogeneousMap ℝ (idealMhdFlux γ ch d) := by
  intro hhom
  let U : Fin 9 → ℝ := ![1, 0, 0, 0, 2, 1, 1, 1, 0]
  have h2 := hhom 2 U
  match d with
  | 0 => have hc := congr_fun h2 2; norm_num [U] at hc
  | 1 => have hc := congr_fun h2 1; norm_num [U] at hc
  | 2 => have hc := congr_fun h2 1; norm_num [U] at hc

/-- Initial datum for the 1D Brio--Wu MHD shock tube benchmark ($\gamma = 2$, $x_0 = 0$). -/
@[expose] noncomputable def brioWuIC (x : ℝ) : Fin 9 → ℝ :=
  if x < 0 then idealMhdPrimToCons 2 ![1, 0, 0, 0, 1, 3 / 4, 1, 0, 0]
  else idealMhdPrimToCons 2 ![1 / 8, 0, 0, 0, 1 / 10, 3 / 4, -1, 0, 0]

theorem brioWuIC_def (x : ℝ) :
    brioWuIC x = if x < 0 then idealMhdPrimToCons 2 ![1, 0, 0, 0, 1, 3 / 4, 1, 0, 0]
      else idealMhdPrimToCons 2 ![1 / 8, 0, 0, 0, 1 / 10, 3 / 4, -1, 0, 0] := rfl

/-- The Brio--Wu initial condition is physically admissible everywhere and maintains constant
normal magnetic field $B_x = 3 / 4$. -/
theorem brioWuIC_isPhysical_and_bx (x : ℝ) :
    idealMhdIsPhysical 2 (brioWuIC x) ∧ brioWuIC x 5 = 3 / 4 := by
  rw [brioWuIC_def]
  split_ifs
  · exact ⟨idealMhdIsPhysical_primToCons_iff.mpr (by norm_num), rfl⟩
  · exact ⟨idealMhdIsPhysical_primToCons_iff.mpr (by norm_num), rfl⟩

/-- Initial datum for the 2D Orszag--Tang ideal MHD benchmark ($\gamma = 5 / 3$) on $[0, 1]^2$. -/
@[expose]
noncomputable def orzsagTangIC (x : Fin 2 → ℝ) : Fin 9 → ℝ :=
  idealMhdPrimToCons (5 / 3)
    ![25 / (36 * Real.pi),
      -Real.sin (2 * Real.pi * x 1), Real.sin (2 * Real.pi * x 0), 0,
      5 / (12 * Real.pi),
      -Real.sin (2 * Real.pi * x 1), Real.sin (4 * Real.pi * x 0), 0, 0]

theorem orzsagTangIC_def (x : Fin 2 → ℝ) :
    orzsagTangIC x =
      idealMhdPrimToCons (5 / 3)
        ![25 / (36 * Real.pi),
          -Real.sin (2 * Real.pi * x 1), Real.sin (2 * Real.pi * x 0), 0,
          5 / (12 * Real.pi),
          -Real.sin (2 * Real.pi * x 1), Real.sin (4 * Real.pi * x 0), 0, 0] := rfl

/-- The Orszag--Tang initial condition is physically admissible everywhere on $\mathbb{R}^2$. -/
theorem orzsagTangIC_isPhysical (x : Fin 2 → ℝ) :
    idealMhdIsPhysical (5 / 3) (orzsagTangIC x) := by
  rw [orzsagTangIC_def, idealMhdIsPhysical_primToCons_iff]
  change 1 < (5 / 3 : ℝ) ∧ 0 < 25 / (36 * Real.pi) ∧ 0 < 5 / (12 * Real.pi)
  exact ⟨by norm_num, div_pos (by norm_num) (mul_pos (by norm_num) Real.pi_pos),
    div_pos (by norm_num) (mul_pos (by norm_num) Real.pi_pos)⟩

/-- The Orszag--Tang magnetic field is divergence-free: $\partial_x B_x + \partial_y B_y = 0$. -/
theorem orzsagTangIC_div_B_eq_zero (x : Fin 2 → ℝ) :
    deriv (fun s ↦ orzsagTangIC ![s, x 1] 5) (x 0) +
      deriv (fun s ↦ orzsagTangIC ![x 0, s] 6) (x 1) = 0 := by
  have hx : (fun s ↦ orzsagTangIC ![s, x 1] 5) = fun _ ↦ -Real.sin (2 * Real.pi * x 1) := rfl
  have hy : (fun s ↦ orzsagTangIC ![x 0, s] 6) = fun _ ↦ Real.sin (4 * Real.pi * x 0) := rfl
  rw [hx, hy, deriv_const', deriv_const', add_zero]

end IdealMhd

end Papers.arxiv_2608_04283
