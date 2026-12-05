module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silke Glas, Alexander Heinlein, Harald
   Monsuur, Hongliang Mu, "Model reduction of port-Hamiltonian systems via neural networks",
   arXiv:2608.30788v1, https://arxiv.org/abs/2608.30788v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.ModelReduction.PortHamiltonian
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# State-Dependent Nonlinear Port-Hamiltonian Systems and Nonlinear Mass-Spring-Damper Benchmark

Formalization under standard Lean axioms of the state-dependent nonlinear port-Hamiltonian
full-order model, power-balance and Willems passivity theory, and the $n$-mass nonlinear
mass-spring-damper benchmark system with snapshot data augmentation and discrete trajectory error
metrics from Sections 1 and 4 of Glas, Heinlein, Monsuur, and Mu (`arXiv:2608.30788`).

## Main declarations

- **Section 1 — State-dependent nonlinear port-Hamiltonian systems**:
  `HasMinimumCondition`, `gradH_eq_zero_of_forall_le`, `hasMinimumCondition_iff_exists_forall_le`,
  `IsStateDepPH`, `IsBoundedBelowStateDepPH`, `IsStateDepPH.isBoundedBelowStateDepPH`,
  `IsStateDepPH.isPortHamiltonian_shift`, `IsStateDepPH.isTimeVaryingPortHamiltonian_shift`,
  `IsBoundedBelowStateDepPH.exists_isTimeVaryingPortHamiltonian_shift`,
  `IsNonsingularStateDepPH`, `isNonsingularStateDepPH_iff_forall_isUnit`,
  `isNonsingularStateDepPH_iff_forall_isUnit_transpose`,
  `det_sub_ne_zero_of_skewSymm_of_posDef`, `isNonsingularStateDepPH_of_skewSymm_of_posDef`,
  `stateDepPHVectorField`, `stateDepPHOutput`, `IsStateDepPHTrajectoryOn`,
  `IsStateDepPHIVPSolutionOn`, `stateDepPH_power_balance_pointwise`,
  `hasDerivAt_H_along_stateDepPHTrajectory`, `IsStateDepPH.hasDerivAt_H_along_trajectory`,
  `stateDepPH_power_rate_le_supply`, `stateDepPH_integral_energy_balance`,
  `stateDepPH_dissipation_inequality`, `stateDepPH_dissipation_inequality_of_continuous`,
  `stateDepPH_available_storage_le_supply`, `stateDepPH_unforced_monotone`,
  `stateDepPH_conservative_energy_eq`, `stateDepPH_equilibrium_trajectory`.
- **Section 4 — Nonlinear mass-spring-damper benchmark system**:
  `msdLiteralDamping`, `msdLiteralDamping_eq_const`, `msdRelVelDamping`,
  `exists_msdRelVelDamping_ne_zero_c₂`, `msdR22`, `msdR22_dotProduct_mulVec`, `msdR22_isSymm`,
  `msdR22_posSemidef`, `msdR22_posDef`, `msdR22_wall_zero_mulVec_ones`, `msdHamiltonian`,
  `msdGradH`, `hasFDerivAt_msdHamiltonian`, `hasMinimumCondition_msdHamiltonian`,
  `msdHamiltonian_quad_lower_bound`, `msdHamiltonian_eq_zero_iff`,
  `tendsto_msdHamiltonian_cocompact_atTop`, `msdJ`, `msdR`, `msdPortB`, `msd_isStateDepPH`,
  `msd_J_sub_R_eq_fromBlocks`, `msd_det_J_sub_R`, `msd_inv_J_sub_R`,
  `msd_isNonsingularStateDepPH`, `msd_unit_mass_vectorField`, `msdBenchmarkInput`,
  `discreteRelError`, `romStateRelError`, `romOutputRelError`, `interpSnapshots₁`,
  `interpSnapshots₁_def`, `interpSnapshots₂`, `interpSnapshots₂_def`, `interpSnapshots₃`,
  `interpSnapshots₃_def`, `unperturbedSnapshots`, `perturbedSnapshots`, `extendedSnapshots`,
  `range_extendedSnapshots_zero_noise`.

## Source correspondence

- `pH_GMG_NN.tex` (`arXiv:2608.30788`):
  - Section 1 (`\eqref{equ:Nonlinear_FOM_pH}`, `\eqref{equ:Ham-condition}`, lines 124--178):
    state-dependent port-Hamiltonian system predicates, nonsingularity, power balance, and Willems
    passivity.
  - Section 4 (`\label{Sec:Num_examp}`, `\label{fig:NLmsd_sys}`, `\label{fig:MSD_comp_FOM}`,
    lines 725--984): nonlinear mass-spring-damper benchmark system, block inverse, sinusoidal
    excitation, discrete relative errors, and extended snapshot augmentation.

## Formalization notes

- In Section 4 (`pH_GMG_NN.tex`, line 838, `arXiv:2608.30788`), the bond damping formula is
  printed as $d_i(\mathbf{x}) = c_1 + c_2(\mathbf{x}_{n+i} - \mathbf{x}_{n+i})^2 / 4$, in which
  both velocity indices equal $n+i$, causing the quadratic term to cancel identically so that
  $d_i(\mathbf{x}) = c_1$ (`msdLiteralDamping_eq_const`). Both `msdLiteralDamping` and the physical
  relative-velocity formula from Figure 1 and line 782 (`msdRelVelDamping`) are formalized. In
  addition, `msdR22` takes a wall-damping parameter `c_wall : ℝ` so that `c_wall = 0` matches the
  displayed matrix $\mathbf{R}_{22}(\mathbf{x})$ on lines 827--836 while `c_wall = c₁` includes the
  linear wall damper attached to mass $n$ in Figure 1 and line 785.
-/

public section

open Matrix MeasureTheory intervalIntegral
open scoped Matrix

namespace Papers.arxiv_2608_30788

/-! ### 1. Section 1: State-dependent nonlinear port-Hamiltonian systems -/

section StateDepPH

/-- Global minimum condition on `H`: `∃ x_e, gradH x_e = 0 ∧ ∀ x, H x_e ≤ H x`. -/
def HasMinimumCondition {N : Type*} (H : (N → ℝ) → ℝ) (gradH : (N → ℝ) → (N → ℝ)) : Prop :=
  ∃ x_e : N → ℝ, gradH x_e = 0 ∧ ∀ x : N → ℝ, H x_e ≤ H x
/-- Definitional expansion of `HasMinimumCondition`. -/
theorem hasMinimumCondition_def {N : Type*} (H : (N → ℝ) → ℝ) (gradH : (N → ℝ) → (N → ℝ)) :
    HasMinimumCondition H gradH = (∃ x_e, gradH x_e = 0 ∧ ∀ x, H x_e ≤ H x) := by rfl
@[simp, grind =] theorem hasMinimumCondition_iff {N : Type*} {H : (N → ℝ) → ℝ}
    {gradH : (N → ℝ) → (N → ℝ)} :
    HasMinimumCondition H gradH ↔ ∃ x_e, gradH x_e = 0 ∧ ∀ x, H x_e ≤ H x := by rfl
/-- Fermat's stationarity condition `gradH x_e = 0` at a global minimizer `x_e` of `H`. -/
theorem gradH_eq_zero_of_forall_le {N : Type*} [Fintype N] {H : (N → ℝ) → ℝ}
    {gradH : (N → ℝ) → (N → ℝ)} {x_e : N → ℝ}
    (hH : HasFDerivAt H (Dynamics.dotProductCLM (gradH x_e)) x_e)
    (hmin : ∀ x : N → ℝ, H x_e ≤ H x) : gradH x_e = 0 := by
  classical
  have hf0 := IsLocalMin.hasFDerivAt_eq_zero (Filter.Eventually.of_forall hmin) hH
  ext i; simpa only [Dynamics.dotProductCLM_apply, dotProduct_single, mul_one, zero_apply,
    Pi.zero_apply] using ContinuousLinearMap.ext_iff.mp hf0 (Pi.single i 1)
/-- For differentiable `H` with gradient `gradH`, `HasMinimumCondition H gradH` holds iff `H`
attains a global minimum. -/
theorem hasMinimumCondition_iff_exists_forall_le {N : Type*} [Fintype N] {H : (N → ℝ) → ℝ}
    {gradH : (N → ℝ) → (N → ℝ)}
    (hH : ∀ x : N → ℝ, HasFDerivAt H (Dynamics.dotProductCLM (gradH x)) x) :
    HasMinimumCondition H gradH ↔ ∃ x_e : N → ℝ, ∀ x : N → ℝ, H x_e ≤ H x :=
  ⟨fun ⟨x_e, _, hle⟩ ↦ ⟨x_e, hle⟩,
    fun ⟨x_e, hle⟩ ↦ ⟨x_e, gradH_eq_zero_of_forall_le (hH x_e) hle, hle⟩⟩

/-- Predicate for a state-dependent nonlinear port-Hamiltonian system `(J, R, H, gradH)`. -/
def IsStateDepPH {N : Type*} [Fintype N] (J R : (N → ℝ) → Matrix N N ℝ)
    (H : (N → ℝ) → ℝ) (gradH : (N → ℝ) → (N → ℝ)) : Prop :=
  (∀ x, (J x)ᵀ = -J x) ∧ (∀ x, (R x).PosSemidef) ∧
    (∀ x, HasFDerivAt H (Dynamics.dotProductCLM (gradH x)) x) ∧ HasMinimumCondition H gradH
/-- Definitional expansion of `IsStateDepPH`. -/
theorem isStateDepPH_def {N : Type*} [Fintype N] (J R : (N → ℝ) → Matrix N N ℝ)
    (H : (N → ℝ) → ℝ) (gradH : (N → ℝ) → (N → ℝ)) :
    IsStateDepPH J R H gradH = ((∀ x, (J x)ᵀ = -J x) ∧ (∀ x, (R x).PosSemidef) ∧
      (∀ x, HasFDerivAt H (Dynamics.dotProductCLM (gradH x)) x) ∧
      HasMinimumCondition H gradH) := by rfl
@[simp, grind =] theorem isStateDepPH_iff {N : Type*} [Fintype N] {J R : (N → ℝ) → Matrix N N ℝ}
    {H : (N → ℝ) → ℝ} {gradH : (N → ℝ) → (N → ℝ)} :
    IsStateDepPH J R H gradH ↔ (∀ x, (J x)ᵀ = -J x) ∧ (∀ x, (R x).PosSemidef) ∧
      (∀ x, HasFDerivAt H (Dynamics.dotProductCLM (gradH x)) x) ∧
      HasMinimumCondition H gradH := by rfl

/-- Relaxed predicate for a state-dependent port-Hamiltonian system with bounded-below `H`. -/
def IsBoundedBelowStateDepPH {N : Type*} [Fintype N] (J R : (N → ℝ) → Matrix N N ℝ)
    (H : (N → ℝ) → ℝ) (gradH : (N → ℝ) → (N → ℝ)) : Prop :=
  (∀ x, (J x)ᵀ = -J x) ∧ (∀ x, (R x).PosSemidef) ∧
    (∀ x, HasFDerivAt H (Dynamics.dotProductCLM (gradH x)) x) ∧ BddBelow (Set.range H)
/-- Definitional expansion of `IsBoundedBelowStateDepPH`. -/
theorem isBoundedBelowStateDepPH_def {N : Type*} [Fintype N] (J R : (N → ℝ) → Matrix N N ℝ)
    (H : (N → ℝ) → ℝ) (gradH : (N → ℝ) → (N → ℝ)) :
    IsBoundedBelowStateDepPH J R H gradH = ((∀ x, (J x)ᵀ = -J x) ∧ (∀ x, (R x).PosSemidef) ∧
      (∀ x, HasFDerivAt H (Dynamics.dotProductCLM (gradH x)) x) ∧ BddBelow (Set.range H)) := by
  rfl
@[simp, grind =] theorem isBoundedBelowStateDepPH_iff {N : Type*} [Fintype N]
    {J R : (N → ℝ) → Matrix N N ℝ} {H : (N → ℝ) → ℝ} {gradH : (N → ℝ) → (N → ℝ)} :
    IsBoundedBelowStateDepPH J R H gradH ↔ (∀ x, (J x)ᵀ = -J x) ∧ (∀ x, (R x).PosSemidef) ∧
      (∀ x, HasFDerivAt H (Dynamics.dotProductCLM (gradH x)) x) ∧ BddBelow (Set.range H) := by rfl
/-- Every `IsStateDepPH` system satisfies `IsBoundedBelowStateDepPH`. -/
theorem IsStateDepPH.isBoundedBelowStateDepPH {N : Type*} [Fintype N]
    {J R : (N → ℝ) → Matrix N N ℝ} {H : (N → ℝ) → ℝ} {gradH : (N → ℝ) → (N → ℝ)}
    (h : IsStateDepPH J R H gradH) : IsBoundedBelowStateDepPH J R H gradH := by
  obtain ⟨x_e, _, hle⟩ := h.2.2.2
  exact ⟨h.1, h.2.1, h.2.2.1, ⟨H x_e, by rintro _ ⟨x, rfl⟩; exact hle x⟩⟩
/-- Shifting `H` by `-H x_e` at a global minimizer `x_e` yields `Dynamics.IsPortHamiltonian` at
every frozen state `z`. -/
theorem IsStateDepPH.isPortHamiltonian_shift {N : Type*} [Fintype N]
    {J R : (N → ℝ) → Matrix N N ℝ} {H : (N → ℝ) → ℝ} {gradH : (N → ℝ) → (N → ℝ)}
    (h : IsStateDepPH J R H gradH) {x_e : N → ℝ} (hmin : ∀ x : N → ℝ, H x_e ≤ H x) (z : N → ℝ) :
    Dynamics.IsPortHamiltonian (J z) (R z) (fun x ↦ H x - H x_e) gradH := by
  rw [Dynamics.isPortHamiltonian_iff]
  exact ⟨h.1 z, h.2.1 z, fun x ↦ by simpa only [sub_zero] using (h.2.2.1 x).sub_const (H x_e),
    fun x ↦ sub_nonneg.mpr (hmin x)⟩
/-- Shifting `H` by `-H x_e` embeds `IsStateDepPH` into `Dynamics.IsTimeVaryingPortHamiltonian`. -/
theorem IsStateDepPH.isTimeVaryingPortHamiltonian_shift {N : Type*} (m : Type*) [Fintype N]
    {J R : (N → ℝ) → Matrix N N ℝ} {H : (N → ℝ) → ℝ} {gradH : (N → ℝ) → (N → ℝ)}
    (h : IsStateDepPH J R H gradH) {x_e : N → ℝ} (hmin : ∀ x : N → ℝ, H x_e ≤ H x) :
    Dynamics.IsTimeVaryingPortHamiltonian (m := m)
      (fun x _ _ ↦ J x) (fun x _ _ ↦ R x) (fun x ↦ H x - H x_e) gradH := by
  rw [Dynamics.isTimeVaryingPortHamiltonian_iff]
  exact ⟨fun x _ _ ↦ h.1 x, fun x _ _ ↦ h.2.1 x,
    fun x ↦ by simpa only [sub_zero] using (h.2.2.1 x).sub_const (H x_e),
    fun x ↦ sub_nonneg.mpr (hmin x)⟩
/-- Every `IsBoundedBelowStateDepPH` system admits a constant shift embedding it into
`Dynamics.IsTimeVaryingPortHamiltonian`. -/
theorem IsBoundedBelowStateDepPH.exists_isTimeVaryingPortHamiltonian_shift {N : Type*}
    (m : Type*) [Fintype N] {J R : (N → ℝ) → Matrix N N ℝ} {H : (N → ℝ) → ℝ}
    {gradH : (N → ℝ) → (N → ℝ)} (h : IsBoundedBelowStateDepPH J R H gradH) :
    ∃ c : ℝ, Dynamics.IsTimeVaryingPortHamiltonian (m := m)
      (fun x _ _ ↦ J x) (fun x _ _ ↦ R x) (fun x ↦ H x - c) gradH := by
  obtain ⟨c, hc⟩ := h.2.2.2; refine ⟨c, ?_⟩; rw [Dynamics.isTimeVaryingPortHamiltonian_iff]
  exact ⟨fun x _ _ ↦ h.1 x, fun x _ _ ↦ h.2.1 x,
    fun x ↦ by simpa only [sub_zero] using (h.2.2.1 x).sub_const c,
    fun x ↦ sub_nonneg.mpr (hc ⟨x, rfl⟩)⟩

/-- Pointwise nonsingularity condition `∀ x, (J x - R x).det ≠ 0`. -/
def IsNonsingularStateDepPH {N : Type*} [Fintype N] [DecidableEq N]
    (J R : (N → ℝ) → Matrix N N ℝ) : Prop := ∀ x : N → ℝ, (J x - R x).det ≠ 0
/-- Definitional expansion of `IsNonsingularStateDepPH`. -/
theorem isNonsingularStateDepPH_def {N : Type*} [Fintype N] [DecidableEq N]
    (J R : (N → ℝ) → Matrix N N ℝ) :
    IsNonsingularStateDepPH J R = ∀ x : N → ℝ, (J x - R x).det ≠ 0 := by rfl
@[simp, grind =] theorem isNonsingularStateDepPH_iff {N : Type*} [Fintype N] [DecidableEq N]
    {J R : (N → ℝ) → Matrix N N ℝ} :
    IsNonsingularStateDepPH J R ↔ ∀ x : N → ℝ, (J x - R x).det ≠ 0 := by rfl
/-- `IsNonsingularStateDepPH J R` holds iff `J x - R x` is a unit for every `x`. -/
theorem isNonsingularStateDepPH_iff_forall_isUnit {N : Type*} [Fintype N] [DecidableEq N]
    {J R : (N → ℝ) → Matrix N N ℝ} :
    IsNonsingularStateDepPH J R ↔ ∀ x : N → ℝ, IsUnit (J x - R x) := by
  simp only [isNonsingularStateDepPH_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
/-- `IsNonsingularStateDepPH J R` holds iff `(J x - R x)ᵀ` is a unit for every `x`. -/
theorem isNonsingularStateDepPH_iff_forall_isUnit_transpose {N : Type*} [Fintype N]
    [DecidableEq N] {J R : (N → ℝ) → Matrix N N ℝ} :
    IsNonsingularStateDepPH J R ↔ ∀ x : N → ℝ, IsUnit (J x - R x)ᵀ := by
  simp only [isNonsingularStateDepPH_iff, Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose,
    isUnit_iff_ne_zero]
private lemma skewSymm_dotProduct_mulVec_eq_zero {N : Type*} [Fintype N]
    {J : Matrix N N ℝ} (hJ : Jᵀ = -J) (v : N → ℝ) : v ⬝ᵥ J *ᵥ v = 0 := by
  have h : v ⬝ᵥ J *ᵥ v = -(v ⬝ᵥ J *ᵥ v) := by
    calc v ⬝ᵥ J *ᵥ v = (Jᵀ *ᵥ v) ⬝ᵥ v := by rw [dotProduct_mulVec, ← mulVec_transpose]
      _ = -(v ⬝ᵥ J *ᵥ v) := by rw [hJ, neg_mulVec, neg_dotProduct, dotProduct_comm]
  linarith
/-- A skew-symmetric matrix `J` minus a positive definite matrix `R` has nonzero determinant. -/
theorem det_sub_ne_zero_of_skewSymm_of_posDef {N : Type*} [Fintype N] [DecidableEq N]
    {J R : Matrix N N ℝ} (hJ : Jᵀ = -J) (hR : R.PosDef) : (J - R).det ≠ 0 := by
  intro hdet; obtain ⟨v, hv_ne, hv_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hpos : 0 < v ⬝ᵥ R *ᵥ v := by simpa only [star_trivial] using hR.dotProduct_mulVec_pos hv_ne
  have hzero : v ⬝ᵥ (J - R) *ᵥ v = 0 := by rw [hv_eq, dotProduct_zero]
  rw [sub_mulVec, dotProduct_sub, skewSymm_dotProduct_mulVec_eq_zero hJ] at hzero; linarith
/-- Pointwise skew-symmetric `J x` and positive definite `R x` imply `IsNonsingularStateDepPH`. -/
theorem isNonsingularStateDepPH_of_skewSymm_of_posDef {N : Type*} [Fintype N] [DecidableEq N]
    {J R : (N → ℝ) → Matrix N N ℝ} (hJ : ∀ x, (J x)ᵀ = -J x) (hR : ∀ x, (R x).PosDef) :
    IsNonsingularStateDepPH J R := fun x ↦ det_sub_ne_zero_of_skewSymm_of_posDef (hJ x) (hR x)

/-- Vector field `(J x - R x) *ᵥ gradH x + B *ᵥ u` of a state-dependent port-Hamiltonian system. -/
def stateDepPHVectorField {N m : Type*} [Fintype N] [Fintype m]
    (J R : (N → ℝ) → Matrix N N ℝ) (B : Matrix N m ℝ)
    (gradH : (N → ℝ) → (N → ℝ)) (x : N → ℝ) (u : m → ℝ) : N → ℝ :=
  (J x - R x) *ᵥ gradH x + B *ᵥ u
/-- Definitional expansion of `stateDepPHVectorField`. -/
theorem stateDepPHVectorField_def {N m : Type*} [Fintype N] [Fintype m]
    (J R : (N → ℝ) → Matrix N N ℝ) (B : Matrix N m ℝ)
    (gradH : (N → ℝ) → (N → ℝ)) (x : N → ℝ) (u : m → ℝ) :
    stateDepPHVectorField J R B gradH x u = (J x - R x) *ᵥ gradH x + B *ᵥ u := by rfl
@[simp, grind =] theorem stateDepPHVectorField_apply {N m : Type*} [Fintype N] [Fintype m]
    (J R : (N → ℝ) → Matrix N N ℝ) (B : Matrix N m ℝ)
    (gradH : (N → ℝ) → (N → ℝ)) (x : N → ℝ) (u : m → ℝ) (i : N) :
    stateDepPHVectorField J R B gradH x u i = ((J x - R x) *ᵥ gradH x) i + (B *ᵥ u) i := by rfl
/-- Compatibility of `stateDepPHVectorField` with `Dynamics.phVectorField` at state `x`. -/
theorem stateDepPHVectorField_eq_phVectorField {N m : Type*} [Fintype N] [Fintype m]
    (J R : (N → ℝ) → Matrix N N ℝ) (B : Matrix N m ℝ)
    (gradH : (N → ℝ) → (N → ℝ)) (x : N → ℝ) (u : m → ℝ) :
    stateDepPHVectorField J R B gradH x u = Dynamics.phVectorField (J x) (R x) B gradH x u := by
  rw [stateDepPHVectorField_def, Dynamics.phVectorField_def]

/-- Collocated output `Bᵀ *ᵥ gradH x` of a state-dependent port-Hamiltonian system. -/
def stateDepPHOutput {N m : Type*} [Fintype N] (B : Matrix N m ℝ)
    (gradH : (N → ℝ) → (N → ℝ)) (x : N → ℝ) : m → ℝ := Bᵀ *ᵥ gradH x
/-- Definitional expansion of `stateDepPHOutput`. -/
theorem stateDepPHOutput_def {N m : Type*} [Fintype N] (B : Matrix N m ℝ)
    (gradH : (N → ℝ) → (N → ℝ)) (x : N → ℝ) : stateDepPHOutput B gradH x = Bᵀ *ᵥ gradH x := by rfl
@[simp, grind =] theorem stateDepPHOutput_apply {N m : Type*} [Fintype N] (B : Matrix N m ℝ)
    (gradH : (N → ℝ) → (N → ℝ)) (x : N → ℝ) (j : m) :
    stateDepPHOutput B gradH x j = (Bᵀ *ᵥ gradH x) j := by rfl
/-- Compatibility of `stateDepPHOutput` with `Dynamics.phOutput`. -/
theorem stateDepPHOutput_eq_phOutput {N m : Type*} [Fintype N] (B : Matrix N m ℝ)
    (gradH : (N → ℝ) → (N → ℝ)) (x : N → ℝ) :
    stateDepPHOutput B gradH x = Dynamics.phOutput B gradH x := by
  rw [stateDepPHOutput_def, Dynamics.phOutput_def]

/-- Trajectory predicate for the state-dependent port-Hamiltonian ODE on `s` with input `u`. -/
def IsStateDepPHTrajectoryOn {N m : Type*} [Fintype N] [Fintype m]
    (J R : (N → ℝ) → Matrix N N ℝ) (B : Matrix N m ℝ) (gradH : (N → ℝ) → (N → ℝ))
    (x : ℝ → N → ℝ) (u : ℝ → m → ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, HasDerivAt x (stateDepPHVectorField J R B gradH (x t) (u t)) t
/-- Definitional expansion of `IsStateDepPHTrajectoryOn`. -/
theorem isStateDepPHTrajectoryOn_def {N m : Type*} [Fintype N] [Fintype m]
    (J R : (N → ℝ) → Matrix N N ℝ) (B : Matrix N m ℝ) (gradH : (N → ℝ) → (N → ℝ))
    (x : ℝ → N → ℝ) (u : ℝ → m → ℝ) (s : Set ℝ) :
    IsStateDepPHTrajectoryOn J R B gradH x u s =
      ∀ t ∈ s, HasDerivAt x (stateDepPHVectorField J R B gradH (x t) (u t)) t := by rfl
@[simp, grind =] theorem isStateDepPHTrajectoryOn_iff {N m : Type*} [Fintype N] [Fintype m]
    {J R : (N → ℝ) → Matrix N N ℝ} {B : Matrix N m ℝ} {gradH : (N → ℝ) → (N → ℝ)}
    {x : ℝ → N → ℝ} {u : ℝ → m → ℝ} {s : Set ℝ} :
    IsStateDepPHTrajectoryOn J R B gradH x u s ↔
      ∀ t ∈ s, HasDerivAt x (stateDepPHVectorField J R B gradH (x t) (u t)) t := by rfl
/-- Initial-value problem solution predicate for the state-dependent port-Hamiltonian ODE on `s`
with initial state `x 0 = x₀`. -/
def IsStateDepPHIVPSolutionOn {N m : Type*} [Fintype N] [Fintype m]
    (J R : (N → ℝ) → Matrix N N ℝ) (B : Matrix N m ℝ) (gradH : (N → ℝ) → (N → ℝ))
    (x₀ : N → ℝ) (x : ℝ → N → ℝ) (u : ℝ → m → ℝ) (s : Set ℝ) : Prop :=
  IsStateDepPHTrajectoryOn J R B gradH x u s ∧ x 0 = x₀
/-- Definitional expansion of `IsStateDepPHIVPSolutionOn`. -/
theorem isStateDepPHIVPSolutionOn_def {N m : Type*} [Fintype N] [Fintype m]
    (J R : (N → ℝ) → Matrix N N ℝ) (B : Matrix N m ℝ) (gradH : (N → ℝ) → (N → ℝ))
    (x₀ : N → ℝ) (x : ℝ → N → ℝ) (u : ℝ → m → ℝ) (s : Set ℝ) :
    IsStateDepPHIVPSolutionOn J R B gradH x₀ x u s =
      (IsStateDepPHTrajectoryOn J R B gradH x u s ∧ x 0 = x₀) := by rfl
@[simp, grind =] theorem isStateDepPHIVPSolutionOn_iff {N m : Type*} [Fintype N] [Fintype m]
    {J R : (N → ℝ) → Matrix N N ℝ} {B : Matrix N m ℝ} {gradH : (N → ℝ) → (N → ℝ)}
    {x₀ : N → ℝ} {x : ℝ → N → ℝ} {u : ℝ → m → ℝ} {s : Set ℝ} :
    IsStateDepPHIVPSolutionOn J R B gradH x₀ x u s ↔
      IsStateDepPHTrajectoryOn J R B gradH x u s ∧ x 0 = x₀ := by rfl

/-- Pointwise algebraic power balance for skew-symmetric `J x`. -/
theorem stateDepPH_power_balance_pointwise {N m : Type*} [Fintype N] [Fintype m]
    {J R : (N → ℝ) → Matrix N N ℝ} (B : Matrix N m ℝ) (gradH : (N → ℝ) → (N → ℝ))
    {x : N → ℝ} (hJ : (J x)ᵀ = -J x) (u : m → ℝ) :
    gradH x ⬝ᵥ stateDepPHVectorField J R B gradH x u =
      stateDepPHOutput B gradH x ⬝ᵥ u - gradH x ⬝ᵥ (R x) *ᵥ gradH x := by
  rw [stateDepPHVectorField_eq_phVectorField, stateDepPHOutput_eq_phOutput]
  exact Dynamics.dotProduct_gradH_phVectorField hJ B gradH x u
/-- Instantaneous power-balance equation along a state-dependent port-Hamiltonian trajectory. -/
theorem hasDerivAt_H_along_stateDepPHTrajectory {N m : Type*} [Fintype N] [Fintype m]
    {J R : (N → ℝ) → Matrix N N ℝ} {B : Matrix N m ℝ} {H : (N → ℝ) → ℝ}
    {gradH : (N → ℝ) → (N → ℝ)} {x : ℝ → N → ℝ} {u : ℝ → m → ℝ} {s : Set ℝ}
    (hJ : ∀ z, (J z)ᵀ = -J z) (hH : ∀ z, HasFDerivAt H (Dynamics.dotProductCLM (gradH z)) z)
    (htraj : IsStateDepPHTrajectoryOn J R B gradH x u s) {t : ℝ} (ht : t ∈ s) :
    HasDerivAt (fun τ ↦ H (x τ))
      (stateDepPHOutput B gradH (x t) ⬝ᵥ u t - gradH (x t) ⬝ᵥ (R (x t)) *ᵥ gradH (x t)) t := by
  rw [← stateDepPH_power_balance_pointwise B gradH (hJ (x t)) (u t)]
  exact Dynamics.hasDerivAt_comp_of_hasFDerivAt_dotProductCLM (htraj t ht) (hH (x t))
/-- Specialization of `hasDerivAt_H_along_stateDepPHTrajectory` under `IsStateDepPH`. -/
theorem IsStateDepPH.hasDerivAt_H_along_trajectory {N m : Type*} [Fintype N] [Fintype m]
    {J R : (N → ℝ) → Matrix N N ℝ} {B : Matrix N m ℝ} {H : (N → ℝ) → ℝ}
    {gradH : (N → ℝ) → (N → ℝ)} {x : ℝ → N → ℝ} {u : ℝ → m → ℝ} {s : Set ℝ}
    (hPH : IsStateDepPH J R H gradH)
    (htraj : IsStateDepPHTrajectoryOn J R B gradH x u s) {t : ℝ} (ht : t ∈ s) :
    HasDerivAt (fun τ ↦ H (x τ))
      (stateDepPHOutput B gradH (x t) ⬝ᵥ u t - gradH (x t) ⬝ᵥ (R (x t)) *ᵥ gradH (x t)) t :=
  hasDerivAt_H_along_stateDepPHTrajectory hPH.1 hPH.2.2.1 htraj ht
/-- Instantaneous passivity inequality when `(R (x t)).PosSemidef`. -/
theorem stateDepPH_power_rate_le_supply {N m : Type*} [Fintype N] [Fintype m]
    {R : (N → ℝ) → Matrix N N ℝ} (B : Matrix N m ℝ) (gradH : (N → ℝ) → (N → ℝ))
    (x : ℝ → N → ℝ) (u : ℝ → m → ℝ) (t : ℝ) (hR : (R (x t)).PosSemidef) :
    stateDepPHOutput B gradH (x t) ⬝ᵥ u t - gradH (x t) ⬝ᵥ (R (x t)) *ᵥ gradH (x t) ≤
      stateDepPHOutput B gradH (x t) ⬝ᵥ u t := by
  linarith [show 0 ≤ gradH (x t) ⬝ᵥ (R (x t)) *ᵥ gradH (x t) by
    simpa only [star_trivial] using hR.dotProduct_mulVec_nonneg (gradH (x t))]

/-- Integral energy-dissipation balance on `[t₀, t₁]` for a state-dependent port-Hamiltonian
trajectory. -/
theorem stateDepPH_integral_energy_balance {N m : Type*} [Fintype N] [Fintype m]
    {J R : (N → ℝ) → Matrix N N ℝ} {B : Matrix N m ℝ} {H : (N → ℝ) → ℝ}
    {gradH : (N → ℝ) → (N → ℝ)} {x : ℝ → N → ℝ} {u : ℝ → m → ℝ} {t₀ t₁ : ℝ}
    (hJ : ∀ z, (J z)ᵀ = -J z) (hH : ∀ z, HasFDerivAt H (Dynamics.dotProductCLM (gradH z)) z)
    (htraj : IsStateDepPHTrajectoryOn J R B gradH x u (Set.uIcc t₀ t₁))
    (hsup : IntervalIntegrable (fun t ↦ stateDepPHOutput B gradH (x t) ⬝ᵥ u t) volume t₀ t₁)
    (hdiss : IntervalIntegrable (fun t ↦ gradH (x t) ⬝ᵥ (R (x t)) *ᵥ gradH (x t)) volume t₀ t₁) :
    H (x t₁) - H (x t₀) = (∫ t in t₀..t₁, stateDepPHOutput B gradH (x t) ⬝ᵥ u t) -
      ∫ t in t₀..t₁, gradH (x t) ⬝ᵥ (R (x t)) *ᵥ gradH (x t) := by
  rw [← integral_sub hsup hdiss]
  exact (integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ hasDerivAt_H_along_stateDepPHTrajectory hJ hH htraj ht) (hsup.sub hdiss)).symm
/-- Willems' integral dissipation inequality (passivity) on `[t₀, t₁]`. -/
theorem stateDepPH_dissipation_inequality {N m : Type*} [Fintype N] [Fintype m]
    {J R : (N → ℝ) → Matrix N N ℝ} {B : Matrix N m ℝ} {H : (N → ℝ) → ℝ}
    {gradH : (N → ℝ) → (N → ℝ)} {x : ℝ → N → ℝ} {u : ℝ → m → ℝ} {t₀ t₁ : ℝ}
    (ht : t₀ ≤ t₁) (hJ : ∀ z, (J z)ᵀ = -J z) (hR : ∀ z, (R z).PosSemidef)
    (hH : ∀ z, HasFDerivAt H (Dynamics.dotProductCLM (gradH z)) z)
    (htraj : IsStateDepPHTrajectoryOn J R B gradH x u (Set.Icc t₀ t₁))
    (hsup : IntervalIntegrable (fun t ↦ stateDepPHOutput B gradH (x t) ⬝ᵥ u t) volume t₀ t₁)
    (hdiss : IntervalIntegrable (fun t ↦ gradH (x t) ⬝ᵥ (R (x t)) *ᵥ gradH (x t)) volume t₀ t₁) :
    H (x t₁) - H (x t₀) ≤ ∫ t in t₀..t₁, stateDepPHOutput B gradH (x t) ⬝ᵥ u t := by
  have hbal := stateDepPH_integral_energy_balance hJ hH (by rwa [Set.uIcc_of_le ht]) hsup hdiss
  have hnn : 0 ≤ ∫ t in t₀..t₁, gradH (x t) ⬝ᵥ (R (x t)) *ᵥ gradH (x t) :=
    integral_nonneg ht fun t _ ↦ by
      simpa only [star_trivial] using (hR (x t)).dotProduct_mulVec_nonneg (gradH (x t))
  linarith
/-- Willems' integral dissipation inequality from continuity on `[t₀, t₁]`. -/
theorem stateDepPH_dissipation_inequality_of_continuous {N m : Type*} [Fintype N] [Fintype m]
    {J R : (N → ℝ) → Matrix N N ℝ} {B : Matrix N m ℝ} {H : (N → ℝ) → ℝ}
    {gradH : (N → ℝ) → (N → ℝ)} {x : ℝ → N → ℝ} {u : ℝ → m → ℝ} {t₀ t₁ : ℝ}
    (ht : t₀ ≤ t₁) (hPH : IsBoundedBelowStateDepPH J R H gradH)
    (htraj : IsStateDepPHTrajectoryOn J R B gradH x u (Set.Icc t₀ t₁))
    (hgrad : ContinuousOn (fun t ↦ gradH (x t)) (Set.Icc t₀ t₁))
    (hRg : ContinuousOn (fun t ↦ (R (x t)) *ᵥ gradH (x t)) (Set.Icc t₀ t₁))
    (hu : ContinuousOn u (Set.Icc t₀ t₁)) :
    H (x t₁) - H (x t₀) ≤ ∫ t in t₀..t₁, stateDepPHOutput B gradH (x t) ⬝ᵥ u t := by
  have hy : ContinuousOn (fun t ↦ stateDepPHOutput B gradH (x t)) (Set.Icc t₀ t₁) := by
    simpa only [Function.comp_def, Dynamics.mulVecCLM_apply, ← stateDepPHOutput_def] using
      (Dynamics.mulVecCLM Bᵀ).continuous.comp_continuousOn hgrad
  exact stateDepPH_dissipation_inequality ht hPH.1 hPH.2.1 hPH.2.2.1 htraj
    ((Dynamics.continuousOn_dotProduct hy hu).intervalIntegrable_of_Icc ht)
    ((Dynamics.continuousOn_dotProduct hgrad hRg).intervalIntegrable_of_Icc ht)
/-- Available-storage lower bound `H x_e - H (x t₀) ≤ ∫ t in t₀..t₁, y(t) ⬝ᵥ u(t)` under
`IsStateDepPH`. -/
theorem stateDepPH_available_storage_le_supply {N m : Type*} [Fintype N] [Fintype m]
    {J R : (N → ℝ) → Matrix N N ℝ} {B : Matrix N m ℝ} {H : (N → ℝ) → ℝ}
    {gradH : (N → ℝ) → (N → ℝ)} {x : ℝ → N → ℝ} {u : ℝ → m → ℝ} {x_e : N → ℝ} {t₀ t₁ : ℝ}
    (ht : t₀ ≤ t₁) (hPH : IsStateDepPH J R H gradH) (hmin : ∀ z, H x_e ≤ H z)
    (htraj : IsStateDepPHTrajectoryOn J R B gradH x u (Set.Icc t₀ t₁))
    (hsup : IntervalIntegrable (fun t ↦ stateDepPHOutput B gradH (x t) ⬝ᵥ u t) volume t₀ t₁)
    (hdiss : IntervalIntegrable (fun t ↦ gradH (x t) ⬝ᵥ (R (x t)) *ᵥ gradH (x t)) volume t₀ t₁) :
    H x_e - H (x t₀) ≤ ∫ t in t₀..t₁, stateDepPHOutput B gradH (x t) ⬝ᵥ u t := by
  linarith [stateDepPH_dissipation_inequality ht hPH.1 hPH.2.1 hPH.2.2.1 htraj hsup hdiss,
    hmin (x t₁)]
/-- Unforced Lyapunov monotonicity: for zero input on `[t₀, t₁]`, `H (x t₁) ≤ H (x t₀)`. -/
theorem stateDepPH_unforced_monotone {N m : Type*} [Fintype N] [Fintype m]
    {J R : (N → ℝ) → Matrix N N ℝ} {B : Matrix N m ℝ} {H : (N → ℝ) → ℝ}
    {gradH : (N → ℝ) → (N → ℝ)} {x : ℝ → N → ℝ} {u : ℝ → m → ℝ} {t₀ t₁ : ℝ}
    (ht : t₀ ≤ t₁) (hJ : ∀ z, (J z)ᵀ = -J z) (hR : ∀ z, (R z).PosSemidef)
    (hH : ∀ z, HasFDerivAt H (Dynamics.dotProductCLM (gradH z)) z)
    (htraj : IsStateDepPHTrajectoryOn J R B gradH x u (Set.Icc t₀ t₁))
    (hu : ∀ t ∈ Set.Icc t₀ t₁, u t = 0)
    (hdiss : IntervalIntegrable (fun t ↦ gradH (x t) ⬝ᵥ (R (x t)) *ᵥ gradH (x t)) volume t₀ t₁) :
    H (x t₁) ≤ H (x t₀) := by
  have hsup0 : ∀ t ∈ Set.uIcc t₀ t₁, stateDepPHOutput B gradH (x t) ⬝ᵥ u t = 0 := fun t ht' ↦ by
    rw [Set.uIcc_of_le ht] at ht'; rw [hu t ht', dotProduct_zero]
  have hsup : IntervalIntegrable (fun t ↦ stateDepPHOutput B gradH (x t) ⬝ᵥ u t) volume t₀ t₁ :=
    (intervalIntegrable_const (c := (0 : ℝ))).congr fun t ht' ↦
      (hsup0 t (Set.uIoc_subset_uIcc ht')).symm
  have hint0 : ∫ t in t₀..t₁, stateDepPHOutput B gradH (x t) ⬝ᵥ u t = 0 := by
    rw [integral_congr fun t ht' ↦ hsup0 t ht', intervalIntegral.integral_zero]
  linarith [stateDepPH_dissipation_inequality ht hJ hR hH htraj hsup hdiss]
/-- Energy conservation `H (x t₁) = H (x t₀)` when `R = 0` and `B = 0`. -/
theorem stateDepPH_conservative_energy_eq {N m : Type*} [Fintype N] [Fintype m]
    {J : (N → ℝ) → Matrix N N ℝ} {H : (N → ℝ) → ℝ} {gradH : (N → ℝ) → (N → ℝ)}
    {x : ℝ → N → ℝ} {u : ℝ → m → ℝ} {t₀ t₁ : ℝ}
    (hJ : ∀ z, (J z)ᵀ = -J z) (hH : ∀ z, HasFDerivAt H (Dynamics.dotProductCLM (gradH z)) z)
    (htraj : IsStateDepPHTrajectoryOn J (fun _ ↦ 0) (0 : Matrix N m ℝ) gradH x u
      (Set.uIcc t₀ t₁)) : H (x t₁) = H (x t₀) := by
  have hsup0 : (fun t ↦ stateDepPHOutput (0 : Matrix N m ℝ) gradH (x t) ⬝ᵥ u t) = fun _ ↦ 0 := by
    ext t; simp [stateDepPHOutput_def]
  have hdiss0 : (fun t ↦ gradH (x t) ⬝ᵥ (0 : Matrix N N ℝ) *ᵥ gradH (x t)) = fun _ ↦ 0 := by
    ext t; simp
  have hbal := stateDepPH_integral_energy_balance hJ hH htraj
    (by rw [hsup0]; exact intervalIntegrable_const)
    (by rw [hdiss0]; exact intervalIntegrable_const)
  rw [hsup0, hdiss0, intervalIntegral.integral_zero, sub_self] at hbal; linarith
/-- At any `x_e` with `gradH x_e = 0`, the constant trajectory `fun _ ↦ x_e` solves the unforced
(`u = 0`) IVP on every set `s` with zero output. -/
theorem stateDepPH_equilibrium_trajectory {N m : Type*} [Fintype N] [Fintype m]
    (J R : (N → ℝ) → Matrix N N ℝ) (B : Matrix N m ℝ) {gradH : (N → ℝ) → (N → ℝ)}
    {x_e : N → ℝ} (hgrad : gradH x_e = 0) (s : Set ℝ) :
    IsStateDepPHIVPSolutionOn J R B gradH x_e (fun _ ↦ x_e) (fun _ ↦ 0) s ∧
      stateDepPHOutput B gradH x_e = 0 := by
  refine ⟨⟨fun t _ ↦ ?_, rfl⟩, by simp [stateDepPHOutput_def, hgrad]⟩
  have hv : stateDepPHVectorField J R B gradH x_e 0 = 0 := by
    simp [stateDepPHVectorField_def, hgrad]
  rw [hv]; exact hasDerivAt_const t x_e

end StateDepPH

/-! ### 2. Section 4: Nonlinear mass-spring-damper benchmark system -/

section MSDDamping

private lemma sum_fin_ite_eq {m : ℕ} (a : ℕ) (f : Fin m → ℝ) :
    (∑ k : Fin m, if k.val = a then f k else 0) = if h : a < m then f ⟨a, h⟩ else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨a, h⟩]
    · simp
    · intro k _ hk; split_ifs with hv <;> [exact absurd (Fin.ext hv) hk; rfl]
    · intro ha; exact absurd (Finset.mem_univ _) ha
  · refine Finset.sum_eq_zero fun k _ ↦ ?_; split_ifs with hv <;> [omega; rfl]

/-- Literal bond-damping expression `c₁ + c₂ * (x (Sum.inr i) - x (Sum.inr i)) ^ 2 / 4` with
repeated velocity index. -/
noncomputable def msdLiteralDamping (n : ℕ) (c₁ c₂ : ℝ) (x : Fin n ⊕ Fin n → ℝ) (i : Fin n) : ℝ :=
  c₁ + c₂ * (x (Sum.inr i) - x (Sum.inr i)) ^ 2 / 4
/-- Definitional expansion of `msdLiteralDamping`. -/
theorem msdLiteralDamping_def (n : ℕ) (c₁ c₂ : ℝ) (x : Fin n ⊕ Fin n → ℝ) (i : Fin n) :
    msdLiteralDamping n c₁ c₂ x i = c₁ + c₂ * (x (Sum.inr i) - x (Sum.inr i)) ^ 2 / 4 := by rfl
/-- `msdLiteralDamping` simplifies identically to `c₁`, independent of `x` and `c₂`. -/
@[simp, grind =] theorem msdLiteralDamping_eq_const (n : ℕ) (c₁ c₂ : ℝ)
    (x : Fin n ⊕ Fin n → ℝ) (i : Fin n) : msdLiteralDamping n c₁ c₂ x i = c₁ := by
  rw [msdLiteralDamping_def, sub_self]; ring

/-- Physical relative-velocity bond-damping coefficient `c₁ + c₂ * (v_{i+1} - v_i)^2` for interior
bonds `i.val + 1 < n` (defaulting to `c₁` at the boundary index). -/
def msdRelVelDamping (n : ℕ) (c₁ c₂ : ℝ) (x : Fin n ⊕ Fin n → ℝ) (i : Fin n) : ℝ :=
  if h : i.val + 1 < n then c₁ + c₂ * (x (Sum.inr ⟨i.val + 1, h⟩) - x (Sum.inr i)) ^ 2 else c₁
/-- Definitional expansion of `msdRelVelDamping`. -/
theorem msdRelVelDamping_def (n : ℕ) (c₁ c₂ : ℝ) (x : Fin n ⊕ Fin n → ℝ) (i : Fin n) :
    msdRelVelDamping n c₁ c₂ x i =
      if h : i.val + 1 < n then c₁ + c₂ * (x (Sum.inr ⟨i.val + 1, h⟩) - x (Sum.inr i)) ^ 2
      else c₁ := by rfl
@[simp, grind =] theorem msdRelVelDamping_of_lt {n : ℕ} (c₁ c₂ : ℝ) (x : Fin n ⊕ Fin n → ℝ)
    (i : Fin n) (h : i.val + 1 < n) :
    msdRelVelDamping n c₁ c₂ x i = c₁ + c₂ * (x (Sum.inr ⟨i.val + 1, h⟩) - x (Sum.inr i)) ^ 2 := by
  rw [msdRelVelDamping_def]; split_ifs; rfl
/-- Nonnegativity of `msdRelVelDamping` whenever `0 ≤ c₁` and `0 ≤ c₂`. -/
theorem msdRelVelDamping_nonneg {n : ℕ} {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (x : Fin n ⊕ Fin n → ℝ) (i : Fin n) : 0 ≤ msdRelVelDamping n c₁ c₂ x i := by
  rw [msdRelVelDamping_def]
  split_ifs <;> [exact add_nonneg hc₁ (mul_nonneg hc₂ (sq_nonneg _)); exact hc₁]
/-- Strict positivity of `msdRelVelDamping` whenever `0 < c₁` and `0 ≤ c₂`. -/
theorem msdRelVelDamping_pos {n : ℕ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂)
    (x : Fin n ⊕ Fin n → ℝ) (i : Fin n) : 0 < msdRelVelDamping n c₁ c₂ x i := by
  rw [msdRelVelDamping_def]
  split_ifs <;> [exact add_pos_of_pos_of_nonneg hc₁ (mul_nonneg hc₂ (sq_nonneg _)); exact hc₁]
/-- For `2 ≤ n` and `c₂ ≠ 0`, `msdRelVelDamping` genuinely depends on `c₂`. -/
theorem exists_msdRelVelDamping_ne_zero_c₂ {n : ℕ} (hn : 2 ≤ n) (c₁ : ℝ) {c₂ : ℝ} (hc₂ : c₂ ≠ 0) :
    ∃ (x : Fin n ⊕ Fin n → ℝ) (i : Fin n),
      i.val + 1 < n ∧ msdRelVelDamping n c₁ c₂ x i ≠ msdRelVelDamping n c₁ 0 x i := by
  have h01 : (⟨0, by omega⟩ : Fin n).val + 1 < n := by simp; omega
  refine ⟨Sum.elim 0 (fun j ↦ if j.val = 0 then 1 else 0), ⟨0, by omega⟩, h01, ?_⟩
  rw [msdRelVelDamping_of_lt _ _ _ _ h01, msdRelVelDamping_of_lt _ _ _ _ h01]
  simp only [Sum.elim_inr, zero_add, Nat.one_ne_zero, ↓reduceIte, zero_sub, even_two,
    Even.neg_pow, one_pow, mul_one, add_zero]
  intro heq; apply hc₂; linarith

/-- Tridiagonal velocity-dissipation block `R_{22}` with interior bond weights `d` and wall-damper
weight `c_wall` at `(n - 1, n - 1)`. -/
def msdR22 {n : ℕ} (d : Fin n → ℝ) (c_wall : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if i = j then
      (if i.val + 1 < n then d i else 0) + (if hL : 0 < i.val then d ⟨i.val - 1, by omega⟩ else 0) +
        (if i.val + 1 = n then c_wall else 0)
    else if h1 : j.val = i.val + 1 then -d ⟨i.val, by omega⟩
    else if h2 : i.val = j.val + 1 then -d ⟨j.val, by omega⟩ else 0
/-- Definitional expansion of `msdR22`. -/
theorem msdR22_def {n : ℕ} (d : Fin n → ℝ) (c_wall : ℝ) :
    msdR22 d c_wall = Matrix.of fun i j ↦
      if i = j then (if i.val + 1 < n then d i else 0) +
        (if hL : 0 < i.val then d ⟨i.val - 1, by omega⟩ else 0) +
        (if i.val + 1 = n then c_wall else 0)
      else if h1 : j.val = i.val + 1 then -d ⟨i.val, by omega⟩
      else if h2 : i.val = j.val + 1 then -d ⟨j.val, by omega⟩ else 0 := by rfl
@[simp, grind =] theorem msdR22_apply {n : ℕ} (d : Fin n → ℝ) (c_wall : ℝ) (i j : Fin n) :
    msdR22 d c_wall i j =
      if i = j then (if i.val + 1 < n then d i else 0) +
        (if hL : 0 < i.val then d ⟨i.val - 1, by omega⟩ else 0) +
        (if i.val + 1 = n then c_wall else 0)
      else if h1 : j.val = i.val + 1 then -d ⟨i.val, by omega⟩
      else if h2 : i.val = j.val + 1 then -d ⟨j.val, by omega⟩ else 0 := by rfl
/-- Symmetry of `msdR22 d c_wall`. -/
theorem msdR22_isSymm {n : ℕ} (d : Fin n → ℝ) (c_wall : ℝ) : (msdR22 d c_wall).IsSymm := by
  ext i j; simp only [transpose_apply, msdR22_apply]
  by_cases hij : j = i
  · subst hij; simp
  · simp only [hij, Ne.symm hij, ↓reduceIte]; split_ifs <;> [omega; rfl; rfl; rfl]

private def msdBondVec {n : ℕ} (k : Fin (n - 1)) (i : Fin n) : ℝ :=
  (if i.val = k.val + 1 then 1 else 0) - (if i.val = k.val then 1 else 0)
private lemma msdBondVec_dotProduct {n : ℕ} (k : Fin (n - 1)) (v : Fin n → ℝ) :
    msdBondVec k ⬝ᵥ v = v ⟨k.val + 1, by omega⟩ - v ⟨k.val, by omega⟩ := by
  simp only [dotProduct, msdBondVec, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
    sum_fin_ite_eq]
  have h1 : k.val + 1 < n := by omega
  have h2 : k.val < n := by omega
  simp [h1, h2]
private lemma msdR22_eq_sum_bonds {n : ℕ} (d : Fin n → ℝ) (c_wall : ℝ) (i j : Fin n) :
    msdR22 d c_wall i j =
      (∑ k : Fin (n - 1), d ⟨k.val, by omega⟩ * (msdBondVec k i * msdBondVec k j)) +
        (if i = j ∧ i.val + 1 = n then c_wall else 0) := by
  rw [msdR22_apply]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte, true_and]
    have hsq : ∀ k : Fin (n - 1), d ⟨k.val, by omega⟩ * (msdBondVec k i * msdBondVec k i) =
        (if k.val = i.val then d ⟨k.val, by omega⟩ else 0) +
          (if k.val = i.val - 1 ∧ 0 < i.val then d ⟨k.val, by omega⟩ else 0) := fun k ↦ by
      simp only [msdBondVec]; split_ifs <;> first | omega | ring
    simp_rw [hsq, Finset.sum_add_distrib, sum_fin_ite_eq]
    have hs2 : (∑ k : Fin (n - 1),
        if k.val = i.val - 1 ∧ 0 < i.val then d ⟨k.val, by omega⟩ else 0) =
        if hL : 0 < i.val then d ⟨i.val - 1, by omega⟩ else 0 := by
      by_cases hL : 0 < i.val
      · have hlt : i.val - 1 < n - 1 := by omega
        simp only [hL, and_true, sum_fin_ite_eq, hlt, ↓reduceDIte]
      · simp [hL]
    rw [hs2]; split_ifs <;> first | omega | ring
  · simp only [hij, false_and, ↓reduceIte, add_zero]
    by_cases h1 : j.val = i.val + 1
    · simp only [h1, ↓reduceDIte]
      have ht : ∀ k : Fin (n - 1), d ⟨k.val, by omega⟩ * (msdBondVec k i * msdBondVec k j) =
          if k.val = i.val then -d ⟨k.val, by omega⟩ else 0 := fun k ↦ by
        simp only [msdBondVec]; split_ifs <;> first | omega | ring
      have hlt : i.val < n - 1 := by omega
      simp_rw [ht]; rw [sum_fin_ite_eq]; simp only [hlt, ↓reduceDIte]
    · simp only [h1, ↓reduceDIte]
      by_cases h2 : i.val = j.val + 1
      · simp only [h2, ↓reduceDIte]
        have ht : ∀ k : Fin (n - 1), d ⟨k.val, by omega⟩ * (msdBondVec k i * msdBondVec k j) =
            if k.val = j.val then -d ⟨k.val, by omega⟩ else 0 := fun k ↦ by
          simp only [msdBondVec]; split_ifs <;> first | omega | ring
        have hlt : j.val < n - 1 := by omega
        simp_rw [ht]; rw [sum_fin_ite_eq]; simp only [hlt, ↓reduceDIte]
      · simp only [h2, ↓reduceDIte]; symm; refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hne : i.val ≠ j.val := fun hv ↦ hij (Fin.ext hv)
        simp only [msdBondVec]; split_ifs <;> first | omega | ring

/-- Quadratic-form identity for `msdR22`. -/
theorem msdR22_dotProduct_mulVec {n : ℕ} (d : Fin n → ℝ) (c_wall : ℝ) (v : Fin n → ℝ) :
    v ⬝ᵥ msdR22 d c_wall *ᵥ v =
      (∑ k : Fin (n - 1),
        d ⟨k.val, by omega⟩ * (v ⟨k.val + 1, by omega⟩ - v ⟨k.val, by omega⟩) ^ 2) +
      (if h : 0 < n then c_wall * v ⟨n - 1, Nat.sub_lt h zero_lt_one⟩ ^ 2 else 0) := by
  simp only [dotProduct, mulVec]
  calc ∑ i : Fin n, v i * ∑ j : Fin n, msdR22 d c_wall i j * v j
      = ∑ i : Fin n, ∑ j : Fin n,
          ((∑ k : Fin (n - 1),
              d ⟨k.val, by omega⟩ * (msdBondVec k i * v i) * (msdBondVec k j * v j)) +
            (if i = j ∧ i.val + 1 = n then c_wall * v i ^ 2 else 0)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [msdR22_eq_sum_bonds]
        have hw : v i * ((if i = j ∧ i.val + 1 = n then c_wall else 0) * v j) =
            if i = j ∧ i.val + 1 = n then c_wall * v i ^ 2 else 0 := by
          split_ifs with h <;> [rcases h with ⟨rfl, _⟩; skip] <;> ring
        rw [add_mul, mul_add, hw, Finset.sum_mul, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ = _ := by
        simp only [Finset.sum_add_distrib]; congr 1
        · rw [Finset.sum_comm]; conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Finset.sum_comm]
          have hfact : (∑ i : Fin n, ∑ j : Fin n,
                d ⟨k.val, by omega⟩ * (msdBondVec k i * v i) * (msdBondVec k j * v j)) =
              d ⟨k.val, by omega⟩ * (msdBondVec k ⬝ᵥ v) * (msdBondVec k ⬝ᵥ v) := by
            simp only [dotProduct, Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
          rw [hfact, msdBondVec_dotProduct]; ring
        · have hin : ∀ i : Fin n,
              (∑ j : Fin n, if i = j ∧ i.val + 1 = n then c_wall * v i ^ 2 else 0) =
              if i.val = n - 1 ∧ 0 < n then c_wall * v i ^ 2 else 0 := fun i ↦ by
            by_cases hw : i.val + 1 = n
            · rw [Finset.sum_eq_single i]
              · split_ifs <;> first | omega | rfl
              · intro j _ hj; simp [Ne.symm hj]
              · intro ha; exact absurd (Finset.mem_univ _) ha
            · have hne : ¬ (i.val = n - 1 ∧ 0 < n) := by omega
              simp [hw, hne]
          simp_rw [hin]
          by_cases hn : 0 < n
          · have hlt : n - 1 < n := Nat.sub_lt hn zero_lt_one
            simp [hn, sum_fin_ite_eq, hlt]
          · simp [hn]

/-- `msdR22 d c_wall` is positive semidefinite for nonnegative bond and wall weights. -/
theorem msdR22_posSemidef {n : ℕ} {d : Fin n → ℝ} {c_wall : ℝ}
    (hd : ∀ i : Fin n, i.val + 1 < n → 0 ≤ d i) (hc : 0 ≤ c_wall) :
    (msdR22 d c_wall).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (by simpa only [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using
      (msdR22_isSymm d c_wall).eq) fun v ↦ ?_
  simp only [star_trivial, msdR22_dotProduct_mulVec]
  refine add_nonneg (Finset.sum_nonneg fun k _ ↦ ?_) ?_
  · have hk : (⟨k.val, by omega⟩ : Fin n).val + 1 < n := by simp; omega
    exact mul_nonneg (hd ⟨k.val, by omega⟩ hk) (sq_nonneg _)
  · split_ifs <;> [exact mul_nonneg hc (sq_nonneg _); exact le_rfl]

/-- `msdR22 d c_wall` is positive definite for strictly positive interior bond and wall weights. -/
theorem msdR22_posDef {n : ℕ} {d : Fin n → ℝ} {c_wall : ℝ}
    (hd : ∀ i : Fin n, i.val + 1 < n → 0 < d i) (hc : 0 < c_wall) :
    (msdR22 d c_wall).PosDef := by
  have hpsd := msdR22_posSemidef (fun i hi ↦ (hd i hi).le) hc.le
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hpsd.isHermitian fun v hv ↦ ?_
  simp only [star_trivial]
  refine lt_of_le_of_ne (by simpa only [star_trivial] using hpsd.dotProduct_mulVec_nonneg v)
    fun heq ↦ hv ?_
  symm at heq; rw [msdR22_dotProduct_mulVec] at heq
  by_cases hn : 0 < n
  · simp only [hn, ↓reduceDIte] at heq
    have hlt : n - 1 < n := Nat.sub_lt hn zero_lt_one
    have hbd_pos : ∀ k : Fin (n - 1), 0 < d ⟨k.val, by omega⟩ := fun k ↦
      hd ⟨k.val, by omega⟩ (by simp; omega)
    have hsum_nn : 0 ≤ ∑ k : Fin (n - 1),
        d ⟨k.val, by omega⟩ * (v ⟨k.val + 1, by omega⟩ - v ⟨k.val, by omega⟩) ^ 2 :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (hbd_pos k).le (sq_nonneg _)
    have hwall_nn : 0 ≤ c_wall * v ⟨n - 1, hlt⟩ ^ 2 := mul_nonneg hc.le (sq_nonneg _)
    have hlast : v ⟨n - 1, hlt⟩ = 0 := by
      rcases mul_eq_zero.mp (by linarith : c_wall * v ⟨n - 1, hlt⟩ ^ 2 = 0) with hc0 | hv2
      · linarith
      · exact sq_eq_zero_iff.mp hv2
    have hstep : ∀ k : Fin (n - 1), v ⟨k.val, by omega⟩ = v ⟨k.val + 1, by omega⟩ := fun k ↦ by
      have hk0 := (Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦
        mul_nonneg (hbd_pos m).le (sq_nonneg _)).mp (by linarith) k (Finset.mem_univ k)
      rcases mul_eq_zero.mp hk0 with hd0 | hsq0
      · linarith [hbd_pos k]
      · linarith [sq_eq_zero_iff.mp hsq0]
    have hall : ∀ m : ℕ, ∀ i : Fin n, i.val + m = n - 1 → v i = 0 := by
      intro m; induction m with
      | zero => intro i hi; rw [show i = ⟨n - 1, hlt⟩ from Fin.ext (by omega), hlast]
      | succ m ih =>
        intro i hi; have hk : i.val < n - 1 := by omega
        have hi_eq : i = ⟨(⟨i.val, hk⟩ : Fin (n - 1)).val, by omega⟩ := rfl
        rw [hi_eq, hstep ⟨i.val, hk⟩]; exact ih ⟨i.val + 1, by omega⟩ (by simp; omega)
    ext i; exact hall (n - 1 - i.val) i (by omega)
  · obtain rfl : n = 0 := by omega
    ext i; exact Fin.elim0 i

/-- When `c_wall = 0`, the uniform vector `fun _ ↦ 1` lies in the kernel of `msdR22 d 0`. -/
theorem msdR22_wall_zero_mulVec_ones {n : ℕ} (d : Fin n → ℝ) :
    msdR22 d 0 *ᵥ (fun _ : Fin n ↦ (1 : ℝ)) = 0 := by
  ext i
  simp only [mulVec, dotProduct, mul_one, Pi.zero_apply, msdR22_eq_sum_bonds, ite_self, add_zero]
  calc ∑ j : Fin n, ∑ k : Fin (n - 1), d ⟨k.val, by omega⟩ * (msdBondVec k i * msdBondVec k j)
      = ∑ k : Fin (n - 1), d ⟨k.val, by omega⟩ * msdBondVec k i *
          (msdBondVec k ⬝ᵥ fun _ ↦ (1 : ℝ)) := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [dotProduct, mul_one, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = 0 := by simp [msdBondVec_dotProduct]

end MSDDamping

/-! ### 3. MSD Hamiltonian, gradient, coercivity, and nonsingular block structure -/

section MSDSystem

/-- Hamiltonian (kinetic plus cubic-spring potential energy) of the `n`-mass nonlinear
mass-spring-damper chain on `Fin n ⊕ Fin n → ℝ`. -/
noncomputable def msdHamiltonian {n : ℕ} (mass : Fin n → ℝ) (k₁ k₂ : ℝ)
    (x : Fin n ⊕ Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, (1 / 2 : ℝ) * mass i * x (Sum.inr i) ^ 2) +
    (∑ k : Fin (n - 1),
      ((1 / 2 : ℝ) * k₁ *
          (x (Sum.inl ⟨k.val + 1, by omega⟩) - x (Sum.inl ⟨k.val, by omega⟩)) ^ 2 +
        (1 / 4 : ℝ) * k₂ *
          (x (Sum.inl ⟨k.val + 1, by omega⟩) - x (Sum.inl ⟨k.val, by omega⟩)) ^ 4)) +
    (if h : 0 < n then
      (1 / 2 : ℝ) * k₁ * x (Sum.inl ⟨n - 1, Nat.sub_lt h zero_lt_one⟩) ^ 2 else 0)
/-- Definitional expansion of `msdHamiltonian`. -/
theorem msdHamiltonian_def {n : ℕ} (mass : Fin n → ℝ) (k₁ k₂ : ℝ) (x : Fin n ⊕ Fin n → ℝ) :
    msdHamiltonian mass k₁ k₂ x =
      (∑ i : Fin n, (1 / 2 : ℝ) * mass i * x (Sum.inr i) ^ 2) +
        (∑ k : Fin (n - 1),
          ((1 / 2 : ℝ) * k₁ *
              (x (Sum.inl ⟨k.val + 1, by omega⟩) - x (Sum.inl ⟨k.val, by omega⟩)) ^ 2 +
            (1 / 4 : ℝ) * k₂ *
              (x (Sum.inl ⟨k.val + 1, by omega⟩) - x (Sum.inl ⟨k.val, by omega⟩)) ^ 4)) +
        (if h : 0 < n then (1 / 2 : ℝ) * k₁ * x (Sum.inl ⟨n - 1, Nat.sub_lt h zero_lt_one⟩) ^ 2
          else 0) := by rfl
@[simp, grind =] theorem msdHamiltonian_zero {n : ℕ} (mass : Fin n → ℝ) (k₁ k₂ : ℝ) :
    msdHamiltonian mass k₁ k₂ 0 = 0 := by simp [msdHamiltonian_def]

/-- Gradient vector field `∇_x H(x)` of `msdHamiltonian` on `Fin n ⊕ Fin n → ℝ`. -/
def msdGradH {n : ℕ} (mass : Fin n → ℝ) (k₁ k₂ : ℝ) (x : Fin n ⊕ Fin n → ℝ) :
    Fin n ⊕ Fin n → ℝ :=
  Sum.elim
    (fun i ↦
      (if hL : 0 < i.val then
        k₁ * (x (Sum.inl i) - x (Sum.inl ⟨i.val - 1, by omega⟩)) +
          k₂ * (x (Sum.inl i) - x (Sum.inl ⟨i.val - 1, by omega⟩)) ^ 3 else 0) -
      (if hR : i.val + 1 < n then
        k₁ * (x (Sum.inl ⟨i.val + 1, hR⟩) - x (Sum.inl i)) +
          k₂ * (x (Sum.inl ⟨i.val + 1, hR⟩) - x (Sum.inl i)) ^ 3 else 0) +
      (if i.val + 1 = n then k₁ * x (Sum.inl i) else 0))
    (fun i ↦ mass i * x (Sum.inr i))
/-- Definitional expansion of `msdGradH`. -/
theorem msdGradH_def {n : ℕ} (mass : Fin n → ℝ) (k₁ k₂ : ℝ) (x : Fin n ⊕ Fin n → ℝ) :
    msdGradH mass k₁ k₂ x = Sum.elim
      (fun i ↦
        (if hL : 0 < i.val then
          k₁ * (x (Sum.inl i) - x (Sum.inl ⟨i.val - 1, by omega⟩)) +
            k₂ * (x (Sum.inl i) - x (Sum.inl ⟨i.val - 1, by omega⟩)) ^ 3 else 0) -
        (if hR : i.val + 1 < n then
          k₁ * (x (Sum.inl ⟨i.val + 1, hR⟩) - x (Sum.inl i)) +
            k₂ * (x (Sum.inl ⟨i.val + 1, hR⟩) - x (Sum.inl i)) ^ 3 else 0) +
        (if i.val + 1 = n then k₁ * x (Sum.inl i) else 0))
      (fun i ↦ mass i * x (Sum.inr i)) := by rfl
@[simp, grind =] theorem msdGradH_inl {n : ℕ} (mass : Fin n → ℝ) (k₁ k₂ : ℝ)
    (x : Fin n ⊕ Fin n → ℝ) (i : Fin n) :
    msdGradH mass k₁ k₂ x (Sum.inl i) =
      (if hL : 0 < i.val then
        k₁ * (x (Sum.inl i) - x (Sum.inl ⟨i.val - 1, by omega⟩)) +
          k₂ * (x (Sum.inl i) - x (Sum.inl ⟨i.val - 1, by omega⟩)) ^ 3 else 0) -
      (if hR : i.val + 1 < n then
        k₁ * (x (Sum.inl ⟨i.val + 1, hR⟩) - x (Sum.inl i)) +
          k₂ * (x (Sum.inl ⟨i.val + 1, hR⟩) - x (Sum.inl i)) ^ 3 else 0) +
      (if i.val + 1 = n then k₁ * x (Sum.inl i) else 0) := by rfl
@[simp, grind =] theorem msdGradH_inr {n : ℕ} (mass : Fin n → ℝ) (k₁ k₂ : ℝ)
    (x : Fin n ⊕ Fin n → ℝ) (i : Fin n) :
    msdGradH mass k₁ k₂ x (Sum.inr i) = mass i * x (Sum.inr i) := by rfl
@[simp, grind =] theorem msdGradH_zero {n : ℕ} (mass : Fin n → ℝ) (k₁ k₂ : ℝ) :
    msdGradH mass k₁ k₂ 0 = 0 := by ext (i | i) <;> simp

private lemma hasFDerivAt_clm_sq {n : ℕ} (c : ℝ) (L : (Fin n ⊕ Fin n → ℝ) →L[ℝ] ℝ)
    (x : Fin n ⊕ Fin n → ℝ) :
    HasFDerivAt (fun y : Fin n ⊕ Fin n → ℝ ↦ (1 / 2 : ℝ) * c * L y ^ 2) ((c * L x) • L) x := by
  have hL : HasFDerivAt (fun y : Fin n ⊕ Fin n → ℝ ↦ L y) L x := L.hasFDerivAt
  have h2 : HasFDerivAt (fun y : Fin n ⊕ Fin n → ℝ ↦ L y ^ 2) ((2 * L x) • L) x := by
    simpa only [sq, two_mul, add_smul] using hL.fun_mul hL
  refine (h2.const_mul ((1 / 2 : ℝ) * c)).congr_fderiv ?_
  ext h; simp only [smul_apply, smul_eq_mul]; ring

private lemma hasFDerivAt_spring_bond {n : ℕ} (k₁ k₂ : ℝ) (a b : Fin n ⊕ Fin n)
    (x : Fin n ⊕ Fin n → ℝ) :
    HasFDerivAt
      (fun y : Fin n ⊕ Fin n → ℝ ↦
        (1 / 2 : ℝ) * k₁ * (y b - y a) ^ 2 + (1 / 4 : ℝ) * k₂ * (y b - y a) ^ 4)
      ((k₁ * (x b - x a) + k₂ * (x b - x a) ^ 3) •
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ⊕ Fin n ↦ ℝ) b -
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ⊕ Fin n ↦ ℝ) a)) x := by
  let L : (Fin n ⊕ Fin n → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ⊕ Fin n ↦ ℝ) b -
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ⊕ Fin n ↦ ℝ) a
  have hL : HasFDerivAt (fun y : Fin n ⊕ Fin n → ℝ ↦ L y) L x := L.hasFDerivAt
  have h2 : HasFDerivAt (fun y : Fin n ⊕ Fin n → ℝ ↦ L y ^ 2) ((2 * L x) • L) x := by
    simpa only [sq, two_mul, add_smul] using hL.fun_mul hL
  have h4 : HasFDerivAt (fun y : Fin n ⊕ Fin n → ℝ ↦ (1 / 4 : ℝ) * k₂ * L y ^ 4)
      ((k₂ * L x ^ 3) • L) x := by
    have hsq := (h2.fun_mul h2).const_mul ((1 / 4 : ℝ) * k₂)
    have hfun : (fun y : Fin n ⊕ Fin n → ℝ ↦ (1 / 4 : ℝ) * k₂ * (L y ^ 2 * L y ^ 2)) =
        (fun y : Fin n ⊕ Fin n → ℝ ↦ (1 / 4 : ℝ) * k₂ * L y ^ 4) := by ext y; ring
    rw [hfun] at hsq
    refine hsq.congr_fderiv ?_
    ext h; simp only [smul_apply, add_apply, smul_eq_mul]; ring
  refine ((hasFDerivAt_clm_sq k₁ L x).add h4).congr_fderiv ?_
  ext h; simp only [L, add_apply, smul_apply, sub_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul]; ring

private lemma msdPotential_fderiv_eq {n : ℕ} (mass : Fin n → ℝ) (k₁ k₂ : ℝ)
    (x h : Fin n ⊕ Fin n → ℝ) :
    (∑ i : Fin n, mass i * x (Sum.inr i) * h (Sum.inr i)) +
      (∑ k : Fin (n - 1),
        (k₁ * (x (Sum.inl ⟨k.val + 1, by omega⟩) - x (Sum.inl ⟨k.val, by omega⟩)) +
          k₂ * (x (Sum.inl ⟨k.val + 1, by omega⟩) - x (Sum.inl ⟨k.val, by omega⟩)) ^ 3) *
          (h (Sum.inl ⟨k.val + 1, by omega⟩) - h (Sum.inl ⟨k.val, by omega⟩))) +
      (if hn : 0 < n then
        k₁ * x (Sum.inl ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) *
          h (Sum.inl ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)
      else 0) =
    msdGradH mass k₁ k₂ x ⬝ᵥ h := by
  set s : Fin (n - 1) → ℝ := fun k ↦
    k₁ * (x (Sum.inl ⟨k.val + 1, by omega⟩) - x (Sum.inl ⟨k.val, by omega⟩)) +
      k₂ * (x (Sum.inl ⟨k.val + 1, by omega⟩) - x (Sum.inl ⟨k.val, by omega⟩)) ^ 3
  have htel : (∑ k : Fin (n - 1),
        s k * (h (Sum.inl ⟨k.val + 1, by omega⟩) - h (Sum.inl ⟨k.val, by omega⟩))) =
      (∑ i : Fin n, (if hL : 0 < i.val then s ⟨i.val - 1, by omega⟩ else 0) * h (Sum.inl i)) -
        (∑ i : Fin n, (if hR : i.val + 1 < n then s ⟨i.val, by omega⟩ else 0) * h (Sum.inl i)) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]; congr 1
    · symm
      have heq1 : ∀ i : Fin n,
          (if hL : 0 < i.val then s ⟨i.val - 1, by omega⟩ else 0) * h (Sum.inl i) =
          ∑ k : Fin (n - 1), if k.val = i.val - 1 ∧ 0 < i.val then s k * h (Sum.inl i) else 0 :=
        fun i ↦ by
          by_cases hL : 0 < i.val
          · have hlt : i.val - 1 < n - 1 := by omega
            simp only [hL, ↓reduceDIte, and_true, sum_fin_ite_eq, hlt]
          · simp [hL]
      simp_rw [heq1]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk_eq : ∀ i : Fin n,
          (if k.val = i.val - 1 ∧ 0 < i.val then s k * h (Sum.inl i) else 0) =
          (if i.val = k.val + 1 then s k * h (Sum.inl i) else 0) := fun i ↦ by
        split_ifs <;> [rfl; omega; omega; rfl]
      have hlt : k.val + 1 < n := by omega
      simp_rw [hk_eq]; rw [sum_fin_ite_eq]; simp only [hlt, ↓reduceDIte]
    · symm
      have heq2 : ∀ i : Fin n,
          (if hR : i.val + 1 < n then s ⟨i.val, by omega⟩ else 0) * h (Sum.inl i) =
          ∑ k : Fin (n - 1), if k.val = i.val then s k * h (Sum.inl i) else 0 := fun i ↦ by
        rw [sum_fin_ite_eq]; split_ifs <;> [rfl; omega; omega; ring]
      simp_rw [heq2]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk_eq : ∀ i : Fin n, (if k.val = i.val then s k * h (Sum.inl i) else 0) =
          (if i.val = k.val then s k * h (Sum.inl i) else 0) := fun i ↦ by
        split_ifs <;> [rfl; omega; omega; rfl]
      have hlt : k.val < n := by omega
      simp_rw [hk_eq]; rw [sum_fin_ite_eq]; simp only [hlt, ↓reduceDIte]
  have hwall_eq :
      (if hn : 0 < n then
        k₁ * x (Sum.inl ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) *
          h (Sum.inl ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)
      else 0) =
      ∑ i : Fin n, (if i.val + 1 = n then k₁ * x (Sum.inl i) else 0) * h (Sum.inl i) := by
    by_cases hn : 0 < n
    · have hlt : n - 1 < n := Nat.sub_lt hn zero_lt_one
      simp only [hn, ↓reduceDIte]
      have hw : ∀ i : Fin n, (if i.val + 1 = n then k₁ * x (Sum.inl i) else 0) * h (Sum.inl i) =
          if i.val = n - 1 then k₁ * x (Sum.inl i) * h (Sum.inl i) else 0 := fun i ↦ by
        split_ifs <;> first | omega | ring
      simp_rw [hw]; rw [sum_fin_ite_eq]; simp only [hlt, ↓reduceDIte]
    · simp only [hn, ↓reduceDIte]; symm
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      split_ifs <;> [omega; ring]
  rw [htel, hwall_eq]
  simp only [dotProduct, Fintype.sum_sum_type, msdGradH_inl, msdGradH_inr]
  have hsL : ∀ i : Fin n, (if hL : 0 < i.val then s ⟨i.val - 1, by omega⟩ else 0) =
      if hL : 0 < i.val then k₁ * (x (Sum.inl i) - x (Sum.inl ⟨i.val - 1, by omega⟩)) +
        k₂ * (x (Sum.inl i) - x (Sum.inl ⟨i.val - 1, by omega⟩)) ^ 3 else 0 := fun i ↦ by
    split_ifs with hL
    · dsimp only [s]
      rw [show (⟨i.val - 1 + 1, by omega⟩ : Fin n) = i from Fin.ext (by simp; omega)]
    · rfl
  simp_rw [hsL]
  have hrhs : ∀ f g w : Fin n → ℝ,
      (∑ i : Fin n, (f i - g i + w i) * h (Sum.inl i)) =
        (∑ i : Fin n, f i * h (Sum.inl i)) - (∑ i : Fin n, g i * h (Sum.inl i)) +
          ∑ i : Fin n, w i * h (Sum.inl i) := fun f g w ↦ by
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hrhs]; ring

/-- Exact Fréchet derivative of `msdHamiltonian` on `Fin n ⊕ Fin n → ℝ`. -/
theorem hasFDerivAt_msdHamiltonian {n : ℕ} (mass : Fin n → ℝ) (k₁ k₂ : ℝ)
    (x : Fin n ⊕ Fin n → ℝ) :
    HasFDerivAt (msdHamiltonian mass k₁ k₂)
      (Dynamics.dotProductCLM (msdGradH mass k₁ k₂ x)) x := by
  have hkin : HasFDerivAt
      (fun y : Fin n ⊕ Fin n → ℝ ↦ ∑ i : Fin n, (1 / 2 : ℝ) * mass i * y (Sum.inr i) ^ 2)
      (∑ i : Fin n, (mass i * x (Sum.inr i)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ⊕ Fin n ↦ ℝ) (Sum.inr i)) x :=
    HasFDerivAt.fun_sum fun i _ ↦ hasFDerivAt_clm_sq (mass i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ⊕ Fin n ↦ ℝ) (Sum.inr i)) x
  have hpot : HasFDerivAt
      (fun y : Fin n ⊕ Fin n → ℝ ↦ ∑ k : Fin (n - 1),
        ((1 / 2 : ℝ) * k₁ *
            (y (Sum.inl ⟨k.val + 1, by omega⟩) - y (Sum.inl ⟨k.val, by omega⟩)) ^ 2 +
          (1 / 4 : ℝ) * k₂ *
            (y (Sum.inl ⟨k.val + 1, by omega⟩) - y (Sum.inl ⟨k.val, by omega⟩)) ^ 4))
      (∑ k : Fin (n - 1),
        (k₁ * (x (Sum.inl ⟨k.val + 1, by omega⟩) - x (Sum.inl ⟨k.val, by omega⟩)) +
          k₂ * (x (Sum.inl ⟨k.val + 1, by omega⟩) - x (Sum.inl ⟨k.val, by omega⟩)) ^ 3) •
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ⊕ Fin n ↦ ℝ)
              (Sum.inl ⟨k.val + 1, by omega⟩) -
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ⊕ Fin n ↦ ℝ)
              (Sum.inl ⟨k.val, by omega⟩))) x :=
    HasFDerivAt.fun_sum fun k _ ↦
      hasFDerivAt_spring_bond k₁ k₂ (Sum.inl ⟨k.val, by omega⟩) (Sum.inl ⟨k.val + 1, by omega⟩) x
  have hwall : HasFDerivAt
      (fun y : Fin n ⊕ Fin n → ℝ ↦
        if h : 0 < n then (1 / 2 : ℝ) * k₁ * y (Sum.inl ⟨n - 1, Nat.sub_lt h zero_lt_one⟩) ^ 2
        else 0)
      (if h : 0 < n then
        (k₁ * x (Sum.inl ⟨n - 1, Nat.sub_lt h zero_lt_one⟩)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ⊕ Fin n ↦ ℝ)
            (Sum.inl ⟨n - 1, Nat.sub_lt h zero_lt_one⟩)
      else 0) x := by
    by_cases hn : 0 < n
    · simp only [hn, ↓reduceDIte]
      exact hasFDerivAt_clm_sq k₁
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ⊕ Fin n ↦ ℝ)
          (Sum.inl ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)) x
    · simp only [hn, ↓reduceDIte]; exact hasFDerivAt_const 0 x
  refine ((hkin.add hpot).add hwall).congr_fderiv ?_
  ext h
  simp only [Dynamics.dotProductCLM_apply, add_apply, sum_apply, smul_apply, sub_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  rw [← msdPotential_fderiv_eq mass k₁ k₂ x h]
  congr 1
  by_cases hn : 0 < n <;> simp [hn]

/-- Nonnegativity of `msdHamiltonian` for nonnegative masses and `k₁, k₂ ≥ 0`. -/
theorem msdHamiltonian_nonneg {n : ℕ} {mass : Fin n → ℝ} {k₁ k₂ : ℝ}
    (hm : ∀ i, 0 ≤ mass i) (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂) (x : Fin n ⊕ Fin n → ℝ) :
    0 ≤ msdHamiltonian mass k₁ k₂ x := by
  rw [msdHamiltonian_def]
  refine add_nonneg (add_nonneg (Finset.sum_nonneg fun i _ ↦
    mul_nonneg (mul_nonneg (by norm_num) (hm i)) (sq_nonneg _))
    (Finset.sum_nonneg fun k _ ↦ add_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) hk₁) (sq_nonneg _))
      (mul_nonneg (mul_nonneg (by norm_num) hk₂) (by positivity)))) ?_
  split_ifs <;> [exact mul_nonneg (mul_nonneg (by norm_num) hk₁) (sq_nonneg _); exact le_rfl]

/-- `msdHamiltonian` satisfies `HasMinimumCondition` at `x_e = 0` for `mass i, k₁, k₂ ≥ 0`. -/
theorem hasMinimumCondition_msdHamiltonian {n : ℕ} {mass : Fin n → ℝ} {k₁ k₂ : ℝ}
    (hm : ∀ i, 0 ≤ mass i) (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂) :
    HasMinimumCondition (msdHamiltonian mass k₁ k₂) (msdGradH mass k₁ k₂) :=
  ⟨0, msdGradH_zero mass k₁ k₂, fun x ↦ by
    rw [msdHamiltonian_zero]; exact msdHamiltonian_nonneg hm hk₁ hk₂ x⟩

private lemma chain_sq_le_four_pow {n : ℕ} (hn : 0 < n) (ξ : Fin n → ℝ) :
    ∀ (d : ℕ) (i : Fin n), i.val + d = n - 1 →
      ξ i ^ 2 ≤ (4 : ℝ) ^ d *
        ((∑ k : Fin (n - 1), (ξ ⟨k.val + 1, by omega⟩ - ξ ⟨k.val, by omega⟩) ^ 2) +
          ξ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ ^ 2) := by
  have hlt_last : n - 1 < n := Nat.sub_lt hn zero_lt_one
  let f : Fin (n - 1) → ℝ := fun k ↦ (ξ ⟨k.val + 1, by omega⟩ - ξ ⟨k.val, by omega⟩) ^ 2
  set S := (∑ k : Fin (n - 1), f k) + ξ ⟨n - 1, hlt_last⟩ ^ 2
  have hf_nn : ∀ k ∈ (Finset.univ : Finset (Fin (n - 1))), 0 ≤ f k := fun _ _ ↦ sq_nonneg _
  have hS_nn : 0 ≤ S := add_nonneg (Finset.sum_nonneg hf_nn) (sq_nonneg _)
  intro d; induction d with
  | zero =>
    intro i hi
    rw [show i = ⟨n - 1, hlt_last⟩ from Fin.ext (by omega), pow_zero, one_mul]
    linarith [Finset.sum_nonneg hf_nn]
  | succ d ih =>
    intro i hi
    have hlt : i.val + 1 < n := by omega
    let i' : Fin n := ⟨i.val + 1, hlt⟩
    let k₀ : Fin (n - 1) := ⟨i.val, by omega⟩
    have hstep : ξ i ^ 2 ≤ 2 * ξ i' ^ 2 + 2 * f k₀ := by
      simpa only [f, i', k₀] using
        show ξ i ^ 2 ≤ 2 * ξ i' ^ 2 + 2 * (ξ i' - ξ i) ^ 2 by
          nlinarith [sq_nonneg (ξ i' + (ξ i' - ξ i))]
    have hbond : f k₀ ≤ S := by
      have h1 : f k₀ ≤ ∑ k : Fin (n - 1), f k :=
        Finset.single_le_sum (f := f) hf_nn (Finset.mem_univ k₀)
      linarith [sq_nonneg (ξ ⟨n - 1, hlt_last⟩)]
    have hih := ih i' (by simp [i']; omega)
    have hpow : (1 : ℝ) ≤ (4 : ℝ) ^ d := one_le_pow₀ (by norm_num)
    calc ξ i ^ 2 ≤ 2 * ((4 : ℝ) ^ d * S) + 2 * S := by linarith
      _ ≤ 2 * ((4 : ℝ) ^ d * S) + 2 * ((4 : ℝ) ^ d * S) := by nlinarith
      _ = (4 : ℝ) ^ (d + 1) * S := by rw [pow_succ]; ring

/-- Uniform quadratic lower bound `α * (x ⬝ᵥ x) ≤ msdHamiltonian mass k₁ k₂ x` when all masses and
`k₁` are strictly positive and `0 ≤ k₂`. -/
theorem msdHamiltonian_quad_lower_bound {n : ℕ} {mass : Fin n → ℝ} {k₁ k₂ : ℝ}
    (hm : ∀ i, 0 < mass i) (hk₁ : 0 < k₁) (hk₂ : 0 ≤ k₂) :
    ∃ α > 0, ∀ x : Fin n ⊕ Fin n → ℝ, α * (x ⬝ᵥ x) ≤ msdHamiltonian mass k₁ k₂ x := by
  by_cases hn : 0 < n
  · have hlt_last : n - 1 < n := Nat.sub_lt hn zero_lt_one
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    let m_min : ℝ := Finset.univ.inf' hne mass
    have hm_pos : 0 < m_min := (Finset.lt_inf'_iff hne).mpr fun i _ ↦ hm i
    have hm_le : ∀ i : Fin n, m_min ≤ mass i := fun i ↦ Finset.inf'_le mass (Finset.mem_univ i)
    let c_pos : ℝ := (1 / 2 : ℝ) * k₁ / ((n : ℝ) * (4 : ℝ) ^ n)
    have hden_pos : 0 < (n : ℝ) * (4 : ℝ) ^ n := by positivity
    have hc_pos : 0 < c_pos := div_pos (by linarith) hden_pos
    refine ⟨min ((1 / 2 : ℝ) * m_min) c_pos, lt_min (by linarith) hc_pos, fun x ↦ ?_⟩
    set S := (∑ k : Fin (n - 1),
        (x (Sum.inl ⟨k.val + 1, by omega⟩) - x (Sum.inl ⟨k.val, by omega⟩)) ^ 2) +
      x (Sum.inl ⟨n - 1, hlt_last⟩) ^ 2
    have hS_nn : 0 ≤ S := add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)
    have hpos_sum : (∑ i : Fin n, x (Sum.inl i) ^ 2) ≤ (n : ℝ) * (4 : ℝ) ^ n * S := by
      calc ∑ i : Fin n, x (Sum.inl i) ^ 2
          ≤ ∑ _i : Fin n, (4 : ℝ) ^ n * S := Finset.sum_le_sum fun i _ ↦
              (chain_sq_le_four_pow hn (fun j ↦ x (Sum.inl j)) (n - 1 - i.val) i
                (by omega)).trans
                (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) hS_nn)
        _ = (n : ℝ) * (4 : ℝ) ^ n * S := by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    have hpot_lb : c_pos * (∑ i : Fin n, x (Sum.inl i) ^ 2) ≤ (1 / 2 : ℝ) * k₁ * S := by
      calc c_pos * (∑ i : Fin n, x (Sum.inl i) ^ 2)
          ≤ c_pos * ((n : ℝ) * (4 : ℝ) ^ n * S) := mul_le_mul_of_nonneg_left hpos_sum hc_pos.le
        _ = (1 / 2 : ℝ) * k₁ * S := by simp only [c_pos]; field_simp [hden_pos.ne']
    have hkin_lb : ((1 / 2 : ℝ) * m_min) * (∑ i : Fin n, x (Sum.inr i) ^ 2) ≤
        ∑ i : Fin n, (1 / 2 : ℝ) * mass i * x (Sum.inr i) ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (by linarith [hm_le i]) (sq_nonneg _)
    have hquart_nn : 0 ≤ ∑ k : Fin (n - 1),
        (1 / 4 : ℝ) * k₂ *
          (x (Sum.inl ⟨k.val + 1, by omega⟩) - x (Sum.inl ⟨k.val, by omega⟩)) ^ 4 :=
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (mul_nonneg (by norm_num) hk₂) (by positivity)
    have hH_lb : (1 / 2 : ℝ) * k₁ * S + (∑ i : Fin n, (1 / 2 : ℝ) * mass i * x (Sum.inr i) ^ 2) ≤
        msdHamiltonian mass k₁ k₂ x := by
      rw [msdHamiltonian_def]; simp only [hn, ↓reduceDIte]
      have hsp : (∑ k : Fin (n - 1),
            ((1 / 2 : ℝ) * k₁ *
                (x (Sum.inl ⟨k.val + 1, by omega⟩) - x (Sum.inl ⟨k.val, by omega⟩)) ^ 2 +
              (1 / 4 : ℝ) * k₂ *
                (x (Sum.inl ⟨k.val + 1, by omega⟩) - x (Sum.inl ⟨k.val, by omega⟩)) ^ 4)) =
          (1 / 2 : ℝ) * k₁ * (∑ k : Fin (n - 1),
            (x (Sum.inl ⟨k.val + 1, by omega⟩) - x (Sum.inl ⟨k.val, by omega⟩)) ^ 2) +
          ∑ k : Fin (n - 1), (1 / 4 : ℝ) * k₂ *
            (x (Sum.inl ⟨k.val + 1, by omega⟩) - x (Sum.inl ⟨k.val, by omega⟩)) ^ 4 := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
      rw [hsp]; linarith
    have hdot : x ⬝ᵥ x = (∑ i : Fin n, x (Sum.inl i) ^ 2) + ∑ i : Fin n, x (Sum.inr i) ^ 2 := by
      simp only [dotProduct, Fintype.sum_sum_type, sq]
    have h1 : min ((1 / 2 : ℝ) * m_min) c_pos * (∑ i : Fin n, x (Sum.inl i) ^ 2) ≤
        c_pos * (∑ i : Fin n, x (Sum.inl i) ^ 2) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have h2 : min ((1 / 2 : ℝ) * m_min) c_pos * (∑ i : Fin n, x (Sum.inr i) ^ 2) ≤
        ((1 / 2 : ℝ) * m_min) * (∑ i : Fin n, x (Sum.inr i) ^ 2) :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    rw [hdot, mul_add]; linarith
  · refine ⟨1, zero_lt_one, fun x ↦ ?_⟩
    obtain rfl : n = 0 := by omega
    simp [msdHamiltonian_def, dotProduct]

/-- For strictly positive masses, `0 < k₁`, and `0 ≤ k₂`, `msdHamiltonian` vanishes iff `x = 0`. -/
theorem msdHamiltonian_eq_zero_iff {n : ℕ} {mass : Fin n → ℝ} {k₁ k₂ : ℝ}
    (hm : ∀ i, 0 < mass i) (hk₁ : 0 < k₁) (hk₂ : 0 ≤ k₂) (x : Fin n ⊕ Fin n → ℝ) :
    msdHamiltonian mass k₁ k₂ x = 0 ↔ x = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hx ↦ by rw [hx, msdHamiltonian_zero]⟩
  obtain ⟨α, hα, hlb⟩ := msdHamiltonian_quad_lower_bound hm hk₁ hk₂
  have hxx_nn : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_self_nonneg (x i)).mp
    (by nlinarith [hlb x] : x ⬝ᵥ x = 0)
  ext i; exact mul_self_eq_zero.mp (hall i (Finset.mem_univ i))

/-- Coercivity of `msdHamiltonian` when `∀ i, 0 < mass i`, `0 < k₁`, and `0 ≤ k₂`. -/
theorem tendsto_msdHamiltonian_cocompact_atTop {n : ℕ} {mass : Fin n → ℝ} {k₁ k₂ : ℝ}
    (hm : ∀ i, 0 < mass i) (hk₁ : 0 < k₁) (hk₂ : 0 ≤ k₂) :
    Filter.Tendsto (msdHamiltonian mass k₁ k₂)
      (Filter.cocompact (Fin n ⊕ Fin n → ℝ)) Filter.atTop := by
  obtain ⟨α, hα, hlb⟩ := msdHamiltonian_quad_lower_bound hm hk₁ hk₂
  have hnorm_sq : ∀ x : Fin n ⊕ Fin n → ℝ, ‖x‖ ^ 2 ≤ x ⬝ᵥ x := fun x ↦ by
    have hnn : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (x j)
    have hle : ‖x‖ ≤ Real.sqrt (x ⬝ᵥ x) :=
      (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i ↦ by
        rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]; refine Real.sqrt_le_sqrt ?_
        simpa only [sq, dotProduct] using
          Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (x j)) (Finset.mem_univ i)
    have hmul := mul_self_le_mul_self (norm_nonneg x) hle
    rw [Real.mul_self_sqrt hnn] at hmul; linarith [sq ‖x‖]
  have hnorm_cocomp : Filter.Tendsto (fun x : Fin n ⊕ Fin n → ℝ ↦ ‖x‖)
      (Filter.cocompact (Fin n ⊕ Fin n → ℝ)) Filter.atTop :=
    Filter.tendsto_atTop.mpr fun B ↦
      Filter.mem_cocompact.mpr ⟨Metric.closedBall 0 B, isCompact_closedBall 0 B,
        fun x hx ↦ le_of_not_ge fun hle ↦ hx (by rwa [Metric.mem_closedBall, dist_zero_right])⟩
  exact Filter.tendsto_atTop_mono
    (fun x ↦ (mul_le_mul_of_nonneg_left (hnorm_sq x) hα.le).trans (hlb x))
    (Filter.Tendsto.const_mul_atTop hα
      ((Filter.tendsto_pow_atTop (Nat.succ_ne_zero 1)).comp hnorm_cocomp))

/-- Canonical Poisson interconnection matrix `[[0, I_n], [-I_n, 0]]` of the `n`-mass chain. -/
def msdJ (n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := Matrix.fromBlocks 0 1 (-1) 0
/-- Definitional expansion of `msdJ`. -/
theorem msdJ_def (n : ℕ) : msdJ n = Matrix.fromBlocks 0 1 (-1) 0 := by rfl
/-- Skew-symmetry of `msdJ n`. -/
theorem msdJ_skewSymm (n : ℕ) : (msdJ n)ᵀ = -msdJ n := by
  rw [msdJ_def, fromBlocks_transpose, fromBlocks_neg, transpose_zero, transpose_one,
    transpose_neg, transpose_one, neg_zero, neg_neg]

/-- State-dependent dissipation matrix `[[0, 0], [0, R_{22}(x)]]` of the `n`-mass chain. -/
def msdR {n : ℕ} (d : (Fin n ⊕ Fin n → ℝ) → Fin n → ℝ) (c_wall : ℝ)
    (x : Fin n ⊕ Fin n → ℝ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks 0 0 0 (msdR22 (d x) c_wall)
/-- Definitional expansion of `msdR`. -/
theorem msdR_def {n : ℕ} (d : (Fin n ⊕ Fin n → ℝ) → Fin n → ℝ) (c_wall : ℝ)
    (x : Fin n ⊕ Fin n → ℝ) :
    msdR d c_wall x = Matrix.fromBlocks 0 0 0 (msdR22 (d x) c_wall) := by rfl
/-- Symmetry of `msdR d c_wall x`. -/
theorem msdR_isSymm {n : ℕ} (d : (Fin n ⊕ Fin n → ℝ) → Fin n → ℝ) (c_wall : ℝ)
    (x : Fin n ⊕ Fin n → ℝ) : (msdR d c_wall x).IsSymm := by
  rw [Matrix.IsSymm, msdR_def, fromBlocks_transpose, transpose_zero, (msdR22_isSymm (d x) c_wall)]
/-- Positive semidefiniteness of `msdR d c_wall x` for nonnegative bond and wall weights. -/
theorem msdR_posSemidef {n : ℕ} {d : (Fin n ⊕ Fin n → ℝ) → Fin n → ℝ} {c_wall : ℝ}
    {x : Fin n ⊕ Fin n → ℝ} (hd : ∀ i : Fin n, i.val + 1 < n → 0 ≤ d x i) (hc : 0 ≤ c_wall) :
    (msdR d c_wall x).PosSemidef := by
  have hR22 := msdR22_posSemidef hd hc
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (by simpa only [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using
      (msdR_isSymm d c_wall x).eq) fun z ↦ ?_
  simp only [star_trivial, msdR_def]
  have hz : z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) := by ext (i | j) <;> rfl
  rw [hz, fromBlocks_mulVec]
  simp only [zero_mulVec, add_zero, zero_add, dotProduct, Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr, Sum.elim_comp_inr, Function.comp_apply, Pi.zero_apply, mul_zero,
    Finset.sum_const_zero]
  simpa only [star_trivial, dotProduct, Function.comp_apply] using
    hR22.dotProduct_mulVec_nonneg (z ∘ Sum.inr)

/-- Single-input port matrix `B ∈ ℝ^{(2n) × 1}` actuating the first mass (`Sum.inr 0`). -/
def msdPortB (n : ℕ) [NeZero n] : Matrix (Fin n ⊕ Fin n) (Fin 1) ℝ :=
  Matrix.of (Sum.elim (fun _ _ ↦ 0) (fun i _ ↦ if i = 0 then 1 else 0))
/-- Definitional expansion of `msdPortB`. -/
theorem msdPortB_def (n : ℕ) [NeZero n] :
    msdPortB n = Matrix.of (Sum.elim (fun _ _ ↦ 0) (fun i _ ↦ if i = 0 then 1 else 0)) := by rfl
@[simp, grind =] theorem msdPortB_inl (n : ℕ) [NeZero n] (i : Fin n) (j : Fin 1) :
    msdPortB n (Sum.inl i) j = 0 := by rfl
@[simp, grind =] theorem msdPortB_inr (n : ℕ) [NeZero n] (i : Fin n) (j : Fin 1) :
    msdPortB n (Sum.inr i) j = if i = 0 then 1 else 0 := by rfl
/-- Orthonormality `(msdPortB n)ᵀ * msdPortB n = 1` of the port matrix. -/
theorem msdPortB_transpose_mul_self (n : ℕ) [NeZero n] : (msdPortB n)ᵀ * msdPortB n = 1 := by
  ext j₁ j₂; rw [Subsingleton.elim j₁ 0, Subsingleton.elim j₂ 0]
  simp only [Matrix.mul_apply, transpose_apply, Fintype.sum_sum_type, msdPortB_inl, msdPortB_inr,
    mul_zero, Finset.sum_const_zero, zero_add, Matrix.one_apply_eq]
  rw [Finset.sum_eq_single 0] <;> [simp; (intro i _ hi; simp [hi]);
    (intro ha; exact absurd (Finset.mem_univ _) ha)]
/-- Full column rank (`Function.Injective (msdPortB n).mulVec`) of `msdPortB n`. -/
theorem msdPortB_mulVec_injective (n : ℕ) [NeZero n] : Function.Injective (msdPortB n).mulVec :=
  fun _ _ hu ↦ by
    simpa only [mulVec_mulVec, msdPortB_transpose_mul_self, one_mulVec] using
      congrArg (msdPortB n)ᵀ.mulVec hu
/-- Collocated output of the `n`-mass system equals `mass 0 * x (Sum.inr 0)`. -/
theorem msd_output_eq (n : ℕ) [NeZero n] (mass : Fin n → ℝ) (k₁ k₂ : ℝ)
    (x : Fin n ⊕ Fin n → ℝ) :
    stateDepPHOutput (msdPortB n) (msdGradH mass k₁ k₂) x = fun _ ↦ mass 0 * x (Sum.inr 0) := by
  ext j
  simp only [stateDepPHOutput_apply, mulVec, dotProduct, transpose_apply, Fintype.sum_sum_type,
    msdPortB_inl, msdPortB_inr, zero_mul, Finset.sum_const_zero, zero_add, msdGradH_inr]
  rw [Finset.sum_eq_single 0] <;> [simp; (intro i _ hi; simp [hi]);
    (intro ha; exact absurd (Finset.mem_univ _) ha)]

/-- The `n`-mass nonlinear mass-spring-damper chain satisfies `IsStateDepPH`. -/
theorem msd_isStateDepPH {n : ℕ} {mass : Fin n → ℝ} {k₁ k₂ c_wall : ℝ}
    {d : (Fin n ⊕ Fin n → ℝ) → Fin n → ℝ}
    (hm : ∀ i, 0 ≤ mass i) (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂)
    (hd : ∀ (x : Fin n ⊕ Fin n → ℝ) (i : Fin n), i.val + 1 < n → 0 ≤ d x i) (hc : 0 ≤ c_wall) :
    IsStateDepPH (fun _ ↦ msdJ n) (msdR d c_wall)
      (msdHamiltonian mass k₁ k₂) (msdGradH mass k₁ k₂) :=
  ⟨fun _ ↦ msdJ_skewSymm n, fun x ↦ msdR_posSemidef (hd x) hc,
    hasFDerivAt_msdHamiltonian mass k₁ k₂, hasMinimumCondition_msdHamiltonian hm hk₁ hk₂⟩

private lemma fromBlocks_J_sub_R_mul_inv {n : ℕ} (R₂₂ : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) ℝ) 1 (-1) (-R₂₂) *
      Matrix.fromBlocks (-R₂₂) (-1) 1 0 = 1 := by simp [fromBlocks_multiply, fromBlocks_one]

/-- Block representation of `msdJ n - msdR d c_wall x`. -/
theorem msd_J_sub_R_eq_fromBlocks {n : ℕ} (d : (Fin n ⊕ Fin n → ℝ) → Fin n → ℝ) (c_wall : ℝ)
    (x : Fin n ⊕ Fin n → ℝ) :
    msdJ n - msdR d c_wall x = Matrix.fromBlocks 0 1 (-1) (-msdR22 (d x) c_wall) := by
  simp [msdJ_def, msdR_def, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
/-- Unit determinant `(msdJ n - msdR d c_wall x).det = 1` for all parameters and states `x`. -/
theorem msd_det_J_sub_R {n : ℕ} (d : (Fin n ⊕ Fin n → ℝ) → Fin n → ℝ) (c_wall : ℝ)
    (x : Fin n ⊕ Fin n → ℝ) : (msdJ n - msdR d c_wall x).det = 1 := by
  set R₂₂ := msdR22 (d x) c_wall
  have hfact : Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) ℝ) 1 (-1) (-R₂₂) =
      (Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) 1 0 1 *
        Matrix.fromBlocks 1 0 (-1) 1 * Matrix.fromBlocks 1 1 0 1) *
      Matrix.fromBlocks 1 R₂₂ 0 1 := by simp [fromBlocks_multiply]
  rw [msd_J_sub_R_eq_fromBlocks, hfact]; simp [det_mul]
/-- Closed-form inverse `(msdJ n - msdR d c_wall x)⁻¹ = [[-R_{22}(x), -I_n], [I_n, 0]]`. -/
theorem msd_inv_J_sub_R {n : ℕ} (d : (Fin n ⊕ Fin n → ℝ) → Fin n → ℝ) (c_wall : ℝ)
    (x : Fin n ⊕ Fin n → ℝ) :
    (msdJ n - msdR d c_wall x)⁻¹ = Matrix.fromBlocks (-msdR22 (d x) c_wall) (-1) 1 0 := by
  rw [msd_J_sub_R_eq_fromBlocks]
  exact Matrix.inv_eq_right_inv (fromBlocks_J_sub_R_mul_inv (msdR22 (d x) c_wall))
/-- The `n`-mass chain satisfies `IsNonsingularStateDepPH` for all `d` and `c_wall`. -/
theorem msd_isNonsingularStateDepPH {n : ℕ} (d : (Fin n ⊕ Fin n → ℝ) → Fin n → ℝ) (c_wall : ℝ) :
    IsNonsingularStateDepPH (fun _ ↦ msdJ n) (msdR d c_wall) := fun x ↦ by
  rw [msd_det_J_sub_R]; exact one_ne_zero

/-- At unit masses `mass = fun _ ↦ 1`, `stateDepPHVectorField` reproduces exact velocity
kinematics `ξ' = v` and Newton's second law `v' = -∇_ξ V(ξ) - R_{22}(x) v + e_1 u`. -/
theorem msd_unit_mass_vectorField {n : ℕ} [NeZero n] (k₁ k₂ c_wall : ℝ)
    (d : (Fin n ⊕ Fin n → ℝ) → Fin n → ℝ) (x : Fin n ⊕ Fin n → ℝ) (u : Fin 1 → ℝ) :
    stateDepPHVectorField (fun _ ↦ msdJ n) (msdR d c_wall) (msdPortB n)
      (msdGradH (fun _ ↦ 1) k₁ k₂) x u =
      Sum.elim (fun i ↦ x (Sum.inr i))
        (fun i ↦ -msdGradH (fun _ ↦ 1) k₁ k₂ x (Sum.inl i) -
          (msdR22 (d x) c_wall *ᵥ (x ∘ Sum.inr)) i + if i = 0 then u 0 else 0) := by
  have hg : msdGradH (fun _ ↦ 1) k₁ k₂ x =
      Sum.elim (fun i ↦ msdGradH (fun _ ↦ 1) k₁ k₂ x (Sum.inl i)) (x ∘ Sum.inr) := by
    ext (i | i) <;> simp
  rw [stateDepPHVectorField_def, msd_J_sub_R_eq_fromBlocks, hg, fromBlocks_mulVec]
  ext (i | i)
  · simp [mulVec, dotProduct]
  · simp only [Pi.add_apply, Sum.elim_inr, Sum.elim_inl, Function.comp_apply, neg_mulVec,
      one_mulVec, Pi.neg_apply, mulVec, dotProduct, Fin.sum_univ_one, Fin.isValue,
      msdPortB_inr, ite_mul, one_mul, zero_mul]
    ring

end MSDSystem

/-! ### 4. Benchmark input, discrete trajectory relative errors, and snapshot augmentation -/

section BenchmarkAndAugmentation

/-- Sinusoidal benchmark input `u(t) = 10 * (sin t + sin (2 * t))` on `Fin 1`. -/
noncomputable def msdBenchmarkInput (t : ℝ) : Fin 1 → ℝ :=
  fun _ ↦ 10 * (Real.sin t + Real.sin (2 * t))
/-- Definitional expansion of `msdBenchmarkInput`. -/
theorem msdBenchmarkInput_def (t : ℝ) :
    msdBenchmarkInput t = fun _ ↦ 10 * (Real.sin t + Real.sin (2 * t)) := by rfl
@[simp, grind =] theorem msdBenchmarkInput_apply (t : ℝ) (j : Fin 1) :
    msdBenchmarkInput t j = 10 * (Real.sin t + Real.sin (2 * t)) := by rfl
/-- Continuity of `msdBenchmarkInput`. -/
theorem continuous_msdBenchmarkInput : Continuous msdBenchmarkInput := by
  unfold msdBenchmarkInput; fun_prop

/-- Discrete relative $\ell_2$ trajectory error over `n_t + 1` time steps. -/
noncomputable def discreteRelError {n_t : ℕ} {d : Type*} [Fintype d]
    (x x_hat : Fin (n_t + 1) → d → ℝ) : ℝ :=
  Real.sqrt ((∑ i : Fin (n_t + 1), (x i - x_hat i) ⬝ᵥ (x i - x_hat i)) /
    ∑ i : Fin (n_t + 1), x i ⬝ᵥ x i)
/-- Definitional expansion of `discreteRelError`. -/
theorem discreteRelError_def {n_t : ℕ} {d : Type*} [Fintype d]
    (x x_hat : Fin (n_t + 1) → d → ℝ) :
    discreteRelError x x_hat =
      Real.sqrt ((∑ i : Fin (n_t + 1), (x i - x_hat i) ⬝ᵥ (x i - x_hat i)) /
        ∑ i : Fin (n_t + 1), x i ⬝ᵥ x i) := by rfl
/-- Equivalence of `discreteRelError` with the `PiLp 2` Euclidean norm formulation. -/
theorem discreteRelError_eq_euclideanNorm {n_t : ℕ} {d : Type*} [Fintype d]
    (x x_hat : Fin (n_t + 1) → d → ℝ) :
    discreteRelError x x_hat =
      Real.sqrt ((∑ i : Fin (n_t + 1), ‖WithLp.toLp 2 (x i - x_hat i)‖ ^ 2) /
        ∑ i : Fin (n_t + 1), ‖WithLp.toLp 2 (x i)‖ ^ 2) := by
  have hlp : ∀ v : d → ℝ, v ⬝ᵥ v = ‖WithLp.toLp 2 v‖ ^ 2 := fun v ↦ by
    rw [PiLp.norm_sq_eq_of_L2]; simp [dotProduct, sq]
  simp_rw [discreteRelError_def, hlp]
/-- Nonnegativity of `discreteRelError`. -/
theorem discreteRelError_nonneg {n_t : ℕ} {d : Type*} [Fintype d]
    (x x_hat : Fin (n_t + 1) → d → ℝ) : 0 ≤ discreteRelError x x_hat := Real.sqrt_nonneg _
@[simp, grind =] theorem discreteRelError_self_eq_zero {n_t : ℕ} {d : Type*} [Fintype d]
    (x : Fin (n_t + 1) → d → ℝ) : discreteRelError x x = 0 := by simp [discreteRelError_def]
/-- For `∃ i, x i ≠ 0`, `discreteRelError x x_hat = 0` holds iff `x = x_hat`. -/
theorem discreteRelError_eq_zero_iff {n_t : ℕ} {d : Type*} [Fintype d]
    {x x_hat : Fin (n_t + 1) → d → ℝ} (hx : ∃ i, x i ≠ 0) :
    discreteRelError x x_hat = 0 ↔ x = x_hat := by
  obtain ⟨i₀, hi₀⟩ := hx
  have hxi₀_pos : 0 < x i₀ ⬝ᵥ x i₀ :=
    lt_of_le_of_ne (Finset.sum_nonneg fun k _ ↦ mul_self_nonneg (x i₀ k))
      (Ne.symm fun h0 ↦ hi₀ <| by
        have hall := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ mul_self_nonneg (x i₀ k)).mp h0
        ext k; exact mul_self_eq_zero.mp (hall k (Finset.mem_univ k)))
  have hden_pos : 0 < ∑ i : Fin (n_t + 1), x i ⬝ᵥ x i :=
    lt_of_lt_of_le hxi₀_pos
      (Finset.single_le_sum (fun i _ ↦ Finset.sum_nonneg fun k _ ↦ mul_self_nonneg (x i k))
        (Finset.mem_univ i₀))
  have hnum_nn : 0 ≤ ∑ i : Fin (n_t + 1), (x i - x_hat i) ⬝ᵥ (x i - x_hat i) :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun k _ ↦ mul_self_nonneg ((x i - x_hat i) k)
  rw [discreteRelError_def, Real.sqrt_eq_zero (div_nonneg hnum_nn hden_pos.le), div_eq_zero_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; left; simp⟩
  rcases h with hnum0 | hden0
  · have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      Finset.sum_nonneg fun k _ ↦ mul_self_nonneg ((x i - x_hat i) k)).mp hnum0
    ext i k
    have hik := (Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦
      mul_self_nonneg ((x i - x_hat i) m)).mp (hall i (Finset.mem_univ i)) k (Finset.mem_univ k)
    exact sub_eq_zero.mp (mul_self_eq_zero.mp hik)
  · linarith
/-- Relative state reconstruction error `error_{x,red}` against `i ↦ φ (x_red i)`. -/
noncomputable def romStateRelError {n_t : ℕ} {N r : Type*} [Fintype N]
    (φ : (r → ℝ) → (N → ℝ)) (x : Fin (n_t + 1) → N → ℝ) (x_red : Fin (n_t + 1) → r → ℝ) : ℝ :=
  discreteRelError x (fun i ↦ φ (x_red i))
/-- Definitional expansion of `romStateRelError`. -/
theorem romStateRelError_def {n_t : ℕ} {N r : Type*} [Fintype N]
    (φ : (r → ℝ) → (N → ℝ)) (x : Fin (n_t + 1) → N → ℝ) (x_red : Fin (n_t + 1) → r → ℝ) :
    romStateRelError φ x x_red = discreteRelError x (fun i ↦ φ (x_red i)) := by rfl
/-- Zero characterization of `romStateRelError` for `∃ i, x i ≠ 0`. -/
theorem romStateRelError_eq_zero_iff {n_t : ℕ} {N r : Type*} [Fintype N]
    (φ : (r → ℝ) → (N → ℝ)) {x : Fin (n_t + 1) → N → ℝ} (hx : ∃ i, x i ≠ 0)
    (x_red : Fin (n_t + 1) → r → ℝ) :
    romStateRelError φ x x_red = 0 ↔ ∀ i, x i = φ (x_red i) := by
  rw [romStateRelError_def, discreteRelError_eq_zero_iff hx, funext_iff]
/-- Relative output error `error_y` comparing `y` against `y_red`. -/
noncomputable def romOutputRelError {n_t : ℕ} {m : Type*} [Fintype m]
    (y y_red : Fin (n_t + 1) → m → ℝ) : ℝ := discreteRelError y y_red
/-- Definitional expansion of `romOutputRelError`. -/
theorem romOutputRelError_def {n_t : ℕ} {m : Type*} [Fintype m]
    (y y_red : Fin (n_t + 1) → m → ℝ) :
    romOutputRelError y y_red = discreteRelError y y_red := by rfl
/-- Zero characterization of `romOutputRelError` for `∃ i, y i ≠ 0`. -/
theorem romOutputRelError_eq_zero_iff {n_t : ℕ} {m : Type*} [Fintype m]
    {y y_red : Fin (n_t + 1) → m → ℝ} (hy : ∃ i, y i ≠ 0) :
    romOutputRelError y y_red = 0 ↔ y = y_red := discreteRelError_eq_zero_iff hy

/-- First quarter-step interpolated snapshot matrix `(3/4) X[:, 1:n_t] + (1/4) X[:, 2:n_t+1]`. -/
noncomputable def interpSnapshots₁ {r : Type*} {n_t : ℕ}
    (X_red : Matrix r (Fin (n_t + 1)) ℝ) : Matrix r (Fin n_t) ℝ :=
  Matrix.of fun j i ↦ (3 / 4 : ℝ) * X_red j i.castSucc + (1 / 4 : ℝ) * X_red j i.succ
/-- Definitional expansion of `interpSnapshots₁`. -/
theorem interpSnapshots₁_def {r : Type*} {n_t : ℕ} (X_red : Matrix r (Fin (n_t + 1)) ℝ) :
    interpSnapshots₁ X_red =
      Matrix.of fun j i ↦ (3 / 4 : ℝ) * X_red j i.castSucc + (1 / 4 : ℝ) * X_red j i.succ := by rfl
@[simp, grind =] theorem interpSnapshots₁_apply {r : Type*} {n_t : ℕ}
    (X_red : Matrix r (Fin (n_t + 1)) ℝ) (j : r) (i : Fin n_t) :
    interpSnapshots₁ X_red j i =
      (3 / 4 : ℝ) * X_red j i.castSucc + (1 / 4 : ℝ) * X_red j i.succ := by rfl
/-- Midpoint interpolated snapshot matrix `(1/2) X[:, 1:n_t] + (1/2) X[:, 2:n_t+1]`. -/
noncomputable def interpSnapshots₂ {r : Type*} {n_t : ℕ}
    (X_red : Matrix r (Fin (n_t + 1)) ℝ) : Matrix r (Fin n_t) ℝ :=
  Matrix.of fun j i ↦ (1 / 2 : ℝ) * X_red j i.castSucc + (1 / 2 : ℝ) * X_red j i.succ
/-- Definitional expansion of `interpSnapshots₂`. -/
theorem interpSnapshots₂_def {r : Type*} {n_t : ℕ} (X_red : Matrix r (Fin (n_t + 1)) ℝ) :
    interpSnapshots₂ X_red =
      Matrix.of fun j i ↦ (1 / 2 : ℝ) * X_red j i.castSucc + (1 / 2 : ℝ) * X_red j i.succ := by rfl
@[simp, grind =] theorem interpSnapshots₂_apply {r : Type*} {n_t : ℕ}
    (X_red : Matrix r (Fin (n_t + 1)) ℝ) (j : r) (i : Fin n_t) :
    interpSnapshots₂ X_red j i =
      (1 / 2 : ℝ) * X_red j i.castSucc + (1 / 2 : ℝ) * X_red j i.succ := by rfl
/-- Third quarter-step interpolated snapshot matrix `(1/4) X[:, 1:n_t] + (3/4) X[:, 2:n_t+1]`. -/
noncomputable def interpSnapshots₃ {r : Type*} {n_t : ℕ}
    (X_red : Matrix r (Fin (n_t + 1)) ℝ) : Matrix r (Fin n_t) ℝ :=
  Matrix.of fun j i ↦ (1 / 4 : ℝ) * X_red j i.castSucc + (3 / 4 : ℝ) * X_red j i.succ
/-- Definitional expansion of `interpSnapshots₃`. -/
theorem interpSnapshots₃_def {r : Type*} {n_t : ℕ} (X_red : Matrix r (Fin (n_t + 1)) ℝ) :
    interpSnapshots₃ X_red =
      Matrix.of fun j i ↦ (1 / 4 : ℝ) * X_red j i.castSucc + (3 / 4 : ℝ) * X_red j i.succ := by rfl
@[simp, grind =] theorem interpSnapshots₃_apply {r : Type*} {n_t : ℕ}
    (X_red : Matrix r (Fin (n_t + 1)) ℝ) (j : r) (i : Fin n_t) :
    interpSnapshots₃ X_red j i =
      (1 / 4 : ℝ) * X_red j i.castSucc + (3 / 4 : ℝ) * X_red j i.succ := by rfl

private lemma convex_combo_col_mem {r : Type*} {n_t : ℕ} (X_red : Matrix r (Fin (n_t + 1)) ℝ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (i : Fin n_t) :
    (fun j ↦ a * X_red j i.castSucc + b * X_red j i.succ) ∈
      convexHull ℝ (Set.range X_redᵀ) ∧
    (fun j ↦ a * X_red j i.castSucc + b * X_red j i.succ) ∈
      LinearMap.range X_red.mulVecLin := by
  have hcol : (fun j ↦ a * X_red j i.castSucc + b * X_red j i.succ) =
      a • X_redᵀ i.castSucc + b • X_redᵀ i.succ := by
    ext j; simp [transpose_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨?_, ⟨a • Pi.single i.castSucc 1 + b • Pi.single i.succ 1, ?_⟩⟩
  · rw [hcol]
    exact (convex_convexHull ℝ (Set.range X_redᵀ))
      (subset_convexHull ℝ _ ⟨i.castSucc, rfl⟩) (subset_convexHull ℝ _ ⟨i.succ, rfl⟩) ha hb hab
  · ext j; simp [mulVec_add, mulVec_smul, mulVec_single]
/-- Every column of `interpSnapshots₁ X_red` lies in `convexHull ℝ (range X_redᵀ)` and in
`LinearMap.range X_red.mulVecLin`. -/
theorem interpSnapshots₁_col_mem_convexHull_and_range {r : Type*} {n_t : ℕ}
    (X_red : Matrix r (Fin (n_t + 1)) ℝ) (i : Fin n_t) :
    (interpSnapshots₁ X_red)ᵀ i ∈ convexHull ℝ (Set.range X_redᵀ) ∧
      (interpSnapshots₁ X_red)ᵀ i ∈ LinearMap.range X_red.mulVecLin :=
  convex_combo_col_mem X_red (by norm_num) (by norm_num) (by norm_num) i
/-- Every column of `interpSnapshots₂ X_red` lies in `convexHull ℝ (range X_redᵀ)` and in
`LinearMap.range X_red.mulVecLin`. -/
theorem interpSnapshots₂_col_mem_convexHull_and_range {r : Type*} {n_t : ℕ}
    (X_red : Matrix r (Fin (n_t + 1)) ℝ) (i : Fin n_t) :
    (interpSnapshots₂ X_red)ᵀ i ∈ convexHull ℝ (Set.range X_redᵀ) ∧
      (interpSnapshots₂ X_red)ᵀ i ∈ LinearMap.range X_red.mulVecLin :=
  convex_combo_col_mem X_red (by norm_num) (by norm_num) (by norm_num) i
/-- Every column of `interpSnapshots₃ X_red` lies in `convexHull ℝ (range X_redᵀ)` and in
`LinearMap.range X_red.mulVecLin`. -/
theorem interpSnapshots₃_col_mem_convexHull_and_range {r : Type*} {n_t : ℕ}
    (X_red : Matrix r (Fin (n_t + 1)) ℝ) (i : Fin n_t) :
    (interpSnapshots₃ X_red)ᵀ i ∈ convexHull ℝ (Set.range X_redᵀ) ∧
      (interpSnapshots₃ X_red)ᵀ i ∈ LinearMap.range X_red.mulVecLin :=
  convex_combo_col_mem X_red (by norm_num) (by norm_num) (by norm_num) i

/-- Unperturbed concatenated snapshot block `(X_red, X_red_1, X_red_2, X_red_3)` with `4 * n_t + 1`
columns. -/
noncomputable def unperturbedSnapshots {r : Type*} {n_t : ℕ}
    (X_red : Matrix r (Fin (n_t + 1)) ℝ) : Matrix r (Fin (4 * n_t + 1)) ℝ :=
  Matrix.of fun j k ↦
    if h0 : k.val < n_t + 1 then X_red j ⟨k.val, h0⟩
    else if h1 : k.val < 2 * n_t + 1 then interpSnapshots₁ X_red j ⟨k.val - (n_t + 1), by omega⟩
    else if h2 : k.val < 3 * n_t + 1 then interpSnapshots₂ X_red j ⟨k.val - (2 * n_t + 1), by omega⟩
    else interpSnapshots₃ X_red j ⟨k.val - (3 * n_t + 1), by omega⟩
/-- Definitional expansion of `unperturbedSnapshots`. -/
theorem unperturbedSnapshots_def {r : Type*} {n_t : ℕ} (X_red : Matrix r (Fin (n_t + 1)) ℝ) :
    unperturbedSnapshots X_red = Matrix.of fun j k ↦
      if h0 : k.val < n_t + 1 then X_red j ⟨k.val, h0⟩
      else if h1 : k.val < 2 * n_t + 1 then interpSnapshots₁ X_red j ⟨k.val - (n_t + 1), by omega⟩
      else if h2 : k.val < 3 * n_t + 1 then
        interpSnapshots₂ X_red j ⟨k.val - (2 * n_t + 1), by omega⟩
      else interpSnapshots₃ X_red j ⟨k.val - (3 * n_t + 1), by omega⟩ := by rfl
@[simp, grind =] theorem unperturbedSnapshots_apply {r : Type*} {n_t : ℕ}
    (X_red : Matrix r (Fin (n_t + 1)) ℝ) (j : r) (k : Fin (4 * n_t + 1)) :
    unperturbedSnapshots X_red j k =
      if h0 : k.val < n_t + 1 then X_red j ⟨k.val, h0⟩
      else if h1 : k.val < 2 * n_t + 1 then interpSnapshots₁ X_red j ⟨k.val - (n_t + 1), by omega⟩
      else if h2 : k.val < 3 * n_t + 1 then
        interpSnapshots₂ X_red j ⟨k.val - (2 * n_t + 1), by omega⟩
      else interpSnapshots₃ X_red j ⟨k.val - (3 * n_t + 1), by omega⟩ := by rfl

/-- Perturbed snapshot block `X_red_per = unperturbedSnapshots X_red + ε • E`. -/
noncomputable def perturbedSnapshots {r : Type*} {n_t : ℕ}
    (X_red : Matrix r (Fin (n_t + 1)) ℝ) (ε : ℝ) (E : Matrix r (Fin (4 * n_t + 1)) ℝ) :
    Matrix r (Fin (4 * n_t + 1)) ℝ := unperturbedSnapshots X_red + ε • E
/-- Definitional expansion of `perturbedSnapshots`. -/
theorem perturbedSnapshots_def {r : Type*} {n_t : ℕ}
    (X_red : Matrix r (Fin (n_t + 1)) ℝ) (ε : ℝ) (E : Matrix r (Fin (4 * n_t + 1)) ℝ) :
    perturbedSnapshots X_red ε E = unperturbedSnapshots X_red + ε • E := by rfl
@[simp, grind =] theorem perturbedSnapshots_apply {r : Type*} {n_t : ℕ}
    (X_red : Matrix r (Fin (n_t + 1)) ℝ) (ε : ℝ) (E : Matrix r (Fin (4 * n_t + 1)) ℝ)
    (j : r) (k : Fin (4 * n_t + 1)) :
    perturbedSnapshots X_red ε E j k = unperturbedSnapshots X_red j k + ε * E j k := by rfl

/-- Extended snapshot matrix `X_red_ex` of size `r × (8 * n_t + 2)`. -/
noncomputable def extendedSnapshots {r : Type*} {n_t : ℕ}
    (X_red : Matrix r (Fin (n_t + 1)) ℝ) (ε : ℝ) (E : Matrix r (Fin (4 * n_t + 1)) ℝ) :
    Matrix r (Fin (8 * n_t + 2)) ℝ :=
  Matrix.of fun j k ↦
    if h : k.val < 4 * n_t + 1 then unperturbedSnapshots X_red j ⟨k.val, h⟩
    else perturbedSnapshots X_red ε E j ⟨k.val - (4 * n_t + 1), by omega⟩
/-- Definitional expansion of `extendedSnapshots`. -/
theorem extendedSnapshots_def {r : Type*} {n_t : ℕ}
    (X_red : Matrix r (Fin (n_t + 1)) ℝ) (ε : ℝ) (E : Matrix r (Fin (4 * n_t + 1)) ℝ) :
    extendedSnapshots X_red ε E = Matrix.of fun j k ↦
      if h : k.val < 4 * n_t + 1 then unperturbedSnapshots X_red j ⟨k.val, h⟩
      else perturbedSnapshots X_red ε E j ⟨k.val - (4 * n_t + 1), by omega⟩ := by rfl
@[simp, grind =] theorem extendedSnapshots_apply {r : Type*} {n_t : ℕ}
    (X_red : Matrix r (Fin (n_t + 1)) ℝ) (ε : ℝ) (E : Matrix r (Fin (4 * n_t + 1)) ℝ)
    (j : r) (k : Fin (8 * n_t + 2)) :
    extendedSnapshots X_red ε E j k =
      if h : k.val < 4 * n_t + 1 then unperturbedSnapshots X_red j ⟨k.val, h⟩
      else perturbedSnapshots X_red ε E j ⟨k.val - (4 * n_t + 1), by omega⟩ := by rfl
private lemma unperturbedSnapshots_col_mem_range {r : Type*} {n_t : ℕ}
    (X_red : Matrix r (Fin (n_t + 1)) ℝ) (k : Fin (4 * n_t + 1)) :
    (unperturbedSnapshots X_red)ᵀ k ∈ LinearMap.range X_red.mulVecLin := by
  by_cases h0 : k.val < n_t + 1
  · refine ⟨Pi.single ⟨k.val, h0⟩ 1, ?_⟩
    ext j; simp only [mulVecLin_apply, mulVec_single, MulOpposite.op_one, one_smul, col_apply,
      transpose_apply, unperturbedSnapshots_apply, h0, ↓reduceDIte]
  · by_cases h1 : k.val < 2 * n_t + 1
    · convert (interpSnapshots₁_col_mem_convexHull_and_range X_red
        ⟨k.val - (n_t + 1), by omega⟩).2 using 1
      ext j; simp only [transpose_apply, unperturbedSnapshots_apply, h0, h1, ↓reduceDIte]
    · by_cases h2 : k.val < 3 * n_t + 1
      · convert (interpSnapshots₂_col_mem_convexHull_and_range X_red
          ⟨k.val - (2 * n_t + 1), by omega⟩).2 using 1
        ext j; simp only [transpose_apply, unperturbedSnapshots_apply, h0, h1, h2, ↓reduceDIte]
      · convert (interpSnapshots₃_col_mem_convexHull_and_range X_red
          ⟨k.val - (3 * n_t + 1), by omega⟩).2 using 1
        ext j; simp only [transpose_apply, unperturbedSnapshots_apply, h0, h1, h2, ↓reduceDIte]

/-- Exact column-span preservation of `extendedSnapshots` when `E = 0`. -/
theorem range_extendedSnapshots_zero_noise {r : Type*} {n_t : ℕ}
    (X_red : Matrix r (Fin (n_t + 1)) ℝ) (ε : ℝ) :
    LinearMap.range (extendedSnapshots X_red ε 0).mulVecLin =
      LinearMap.range X_red.mulVecLin := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨w, rfl⟩
    have hw : (extendedSnapshots X_red ε 0).mulVecLin w =
        ∑ k : Fin (8 * n_t + 2), w k • (extendedSnapshots X_red ε 0)ᵀ k := by
      ext j; simp only [mulVecLin_apply, mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply,
        transpose_apply, smul_eq_mul, mul_comm]
    rw [hw]; refine Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ (w k) ?_
    by_cases hk : k.val < 4 * n_t + 1
    · convert unperturbedSnapshots_col_mem_range X_red ⟨k.val, hk⟩ using 1
      ext j; simp only [transpose_apply, extendedSnapshots_apply, hk, ↓reduceDIte]
    · convert unperturbedSnapshots_col_mem_range X_red ⟨k.val - (4 * n_t + 1), by omega⟩ using 1
      ext j; simp only [transpose_apply, extendedSnapshots_apply, hk, ↓reduceDIte,
        perturbedSnapshots_apply, Matrix.zero_apply, mul_zero, add_zero]
  · rintro _ ⟨v, rfl⟩
    have hv : X_red.mulVecLin v = ∑ i : Fin (n_t + 1), v i • X_redᵀ i := by
      ext j; simp only [mulVecLin_apply, mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply,
        transpose_apply, smul_eq_mul, mul_comm]
    rw [hv]; refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (v i) ?_
    refine ⟨Pi.single ⟨i.val, by omega⟩ 1, ?_⟩
    have h0 : i.val < n_t + 1 := i.isLt
    have h4 : i.val < 4 * n_t + 1 := by omega
    ext j; simp only [mulVecLin_apply, mulVec_single, MulOpposite.op_one, one_smul, col_apply,
      transpose_apply, extendedSnapshots_apply, h4, ↓reduceDIte, unperturbedSnapshots_apply, h0]

end BenchmarkAndAugmentation

end Papers.arxiv_2608_30788
