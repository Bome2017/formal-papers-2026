module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josip Tambača, Ninoslav Truhar, "Optimal
   placement and tuning of pointwise dampers for vibrating strings via a Lyapunov framework",
   arXiv:2606.17748, https://arxiv.org/abs/2606.17748. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_17748.FEMString
public import PaperLib.NumericalAnalysis.LinearAlgebra.Sylvester
public import PaperLib.Optimization.Control.Controllability.ContinuousGramian
public import Mathlib.LinearAlgebra.Matrix.Block

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Phase-Space Formulation, Lyapunov Equations, and Optimization Criteria

Modal simultaneous diagonalization of mass and stiffness matrices, transformation of the damped
second-order finite element ODE into a first-order phase-space system, mechanical energy and
dissipation identities, primal and dual Lyapunov algebraic duality, and the three trace-based
damping optimization criteria (Average Total Energy, Average Total Displacements, and Fixed
Initial Condition Energy).

## Main declarations (`Papers.«arxiv-2606.17748»`)

* Simultaneous diagonalization: `IsSimulDiag`, `isSimulDiag_mul_inv_phi`,
  `isSimulDiag_inv_phi_mul`, `isSimulDiag_stiff_mul_phi`, `isSimulDiag_mass_eq`,
  `isSimulDiag_stiff_eq`, `posDef_mass_of_isSimulDiag`, `posDef_stiff_of_isSimulDiag`.
* Phase-space transformation & ODE equivalence: `phaseSpaceVec`, `phaseSpaceVec_def`,
  `phaseSpaceVec_inl`, `phaseSpaceVec_inr`, `projectedDamping`, `projectedDamping_def`,
  `phaseSpaceMatrix`, `phaseSpaceMatrix_def`, `phaseSpaceMatrix_mulVec_inl`,
  `phaseSpaceMatrix_mulVec_inr`, `secondOrderODE_iff_phaseSpaceODE`,
  `phaseSpaceVec_dotProduct_self`, `dotProduct_phaseSpaceMatrix_mulVec`.
* Primal & dual Lyapunov equations: `PrimalLyapEq`, `primalLyapEq_def`,
  `primalLyapEq_iff_sylvesterAddLinearMap`, `DualLyapEq`, `dualLyapEq_def`,
  `dualLyapEq_iff_sylvesterAddLinearMap`, `trace_mul_eq_of_lyap`,
  `trace_mul_eq_trace_of_lyap_one`, `eq_of_primalLyapEq_of_injective`, `isSymm_of_primalLyapEq`.
* Optimization criteria:
  * Average Total Energy (ATE): `ateModeProjector`, `ateModeProjector_def`,
    `ateModeProjector_apply`, `ateModeProjector_self_eq_one`, `ateWeightMatrix`,
    `ateWeightMatrix_def`, `ateDuality_trace_eq`.
  * Average Total Displacements (ATD): `atdStiffnessInv`, `atdStiffnessInv_def`,
    `atdRhsMatrix`, `atdRhsMatrix_def`, `atd_quadratic_eq_norm_sq`, `atdDuality_trace_eq`.
  * Fixed Initial Condition Energy: `fixedInitWeightMatrix`, `fixedInitWeightMatrix_def`,
    `fixedInitWeightMatrix_apply`, `fixedInitEnergy_eq_trace`, `fixedInitDuality_trace_eq`,
    `integral_norm_sq_exp_mulVec_eq_sub`.

## Source correspondence

* `StringZAMM2026.tex`:
  * Simultaneous diagonalization (`\label{sec:introduction_preliminaries}`): `IsSimulDiag`,
    `isSimulDiag_stiff_mul_phi`, `isSimulDiag_mass_eq`, `isSimulDiag_stiff_eq`,
    `posDef_mass_of_isSimulDiag`, `posDef_stiff_of_isSimulDiag`
  * `\eqref{Def:PhaseSpacevec}`–`\eqref{eq:PhaseSpaceSystem}`: `phaseSpaceVec`,
    `projectedDamping`, `phaseSpaceMatrix`, `secondOrderODE_iff_phaseSpaceODE`
  * Energy identity (`\label{subsec_average_total_energy}`): `phaseSpaceVec_dotProduct_self`,
    `dotProduct_phaseSpaceMatrix_mulVec`
  * `\eqref{Trace_Energy}`–`\eqref{Trace_Dual_Energy}`, `\eqref{eq:Lyap_grad_main0}`:
    `PrimalLyapEq`, `DualLyapEq`, `trace_mul_eq_of_lyap`, `trace_mul_eq_trace_of_lyap_one`,
    `eq_of_primalLyapEq_of_injective`, `isSymm_of_primalLyapEq`, `ateModeProjector`,
    `ateWeightMatrix`, `ateDuality_trace_eq`
  * `\eqref{Def_K_Hat}` (`\label{subsec_average_total_displacements}`): `atdStiffnessInv`,
    `atdRhsMatrix`, `atd_quadratic_eq_norm_sq`, `atdDuality_trace_eq`
  * `\eqref{eq:ode_first_order}`–`\eqref{eq:energy_y0}`
    (`\label{subsec_Energy-based optimization}`): `fixedInitWeightMatrix`,
    `fixedInitEnergy_eq_trace`, `fixedInitDuality_trace_eq`, `integral_norm_sq_exp_mulVec_eq_sub`
-/

public section

noncomputable section

open Matrix MeasureTheory intervalIntegral

namespace Papers.arxiv_2606_17748

/-! ### 1. Simultaneous Diagonalization of Mass and Stiffness Matrices -/

/-- Simultaneous diagonalization `Φᵀ M Φ = I` and `Φᵀ K Φ = diag(ω₁², ..., ωₙ²)` by an
invertible modal matrix `Φ` with strictly positive natural frequencies `ω_i > 0`. -/
structure IsSimulDiag {n : ℕ} (M K Φ : Matrix (Fin n) (Fin n) ℝ) (ω : Fin n → ℝ) : Prop where
  /-- Invertibility of the modal eigenvector matrix `Φ`. -/
  isUnit_phi : IsUnit Φ
  /-- Mass normalization `Φᵀ * M * Φ = 1`. -/
  diag_mass : Φᵀ * M * Φ = 1
  /-- Stiffness diagonalization `Φᵀ * K * Φ = diag(ω_i²)`. -/
  diag_stiff : Φᵀ * K * Φ = diagonal (fun i ↦ ω i ^ 2)
  /-- Strict positivity of natural eigenfrequencies `ω_i > 0`. -/
  omega_pos : ∀ i, 0 < ω i

/-- Right inverse identity `Φ * Φ⁻¹ = 1` from simultaneous diagonalization. -/
theorem isSimulDiag_mul_inv_phi {n : ℕ} {M K Φ : Matrix (Fin n) (Fin n) ℝ} {ω : Fin n → ℝ}
    (h : IsSimulDiag M K Φ ω) : Φ * Φ⁻¹ = 1 :=
  Matrix.mul_nonsing_inv Φ ((Matrix.isUnit_iff_isUnit_det Φ).mp h.isUnit_phi)

/-- Left inverse identity `Φ⁻¹ * Φ = 1` from simultaneous diagonalization. -/
theorem isSimulDiag_inv_phi_mul {n : ℕ} {M K Φ : Matrix (Fin n) (Fin n) ℝ} {ω : Fin n → ℝ}
    (h : IsSimulDiag M K Φ ω) : Φ⁻¹ * Φ = 1 :=
  Matrix.nonsing_inv_mul Φ ((Matrix.isUnit_iff_isUnit_det Φ).mp h.isUnit_phi)

private lemma transpose_inv_mul_transpose_of_isUnit {n : ℕ} {Φ : Matrix (Fin n) (Fin n) ℝ}
    (hΦ : IsUnit Φ) : (Φ⁻¹)ᵀ * Φᵀ = 1 := by
  rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv Φ ((Matrix.isUnit_iff_isUnit_det Φ).mp hΦ),
    Matrix.transpose_one]

/-- Generalized eigenvalue relation `K * Φ = M * Φ * diag(ω_i²)` implied by simultaneous
diagonalization. -/
theorem isSimulDiag_stiff_mul_phi {n : ℕ} {M K Φ : Matrix (Fin n) (Fin n) ℝ} {ω : Fin n → ℝ}
    (h : IsSimulDiag M K Φ ω) :
    K * Φ = M * Φ * diagonal (fun i ↦ ω i ^ 2) := by
  have hL := transpose_inv_mul_transpose_of_isUnit h.isUnit_phi
  calc
    K * Φ = 1 * (K * Φ) := by rw [Matrix.one_mul]
    _ = ((Φ⁻¹)ᵀ * Φᵀ) * (K * Φ) := by rw [hL]
    _ = (Φ⁻¹)ᵀ * (Φᵀ * K * Φ) := by simp only [Matrix.mul_assoc]
    _ = (Φ⁻¹)ᵀ * (1 * diagonal (fun i ↦ ω i ^ 2)) := by rw [h.diag_stiff, Matrix.one_mul]
    _ = (Φ⁻¹)ᵀ * ((Φᵀ * M * Φ) * diagonal (fun i ↦ ω i ^ 2)) := by rw [h.diag_mass]
    _ = ((Φ⁻¹)ᵀ * Φᵀ) * (M * Φ * diagonal (fun i ↦ ω i ^ 2)) := by simp only [Matrix.mul_assoc]
    _ = M * Φ * diagonal (fun i ↦ ω i ^ 2) := by rw [hL, Matrix.one_mul]

/-- Factorization `M = (Φ⁻¹)ᵀ * Φ⁻¹` of the mass matrix from simultaneous diagonalization. -/
theorem isSimulDiag_mass_eq {n : ℕ} {M K Φ : Matrix (Fin n) (Fin n) ℝ} {ω : Fin n → ℝ}
    (h : IsSimulDiag M K Φ ω) :
    M = (Φ⁻¹)ᵀ * Φ⁻¹ := by
  have hL := transpose_inv_mul_transpose_of_isUnit h.isUnit_phi
  calc
    M = 1 * M * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
    _ = ((Φ⁻¹)ᵀ * Φᵀ) * M * (Φ * Φ⁻¹) := by rw [hL, isSimulDiag_mul_inv_phi h]
    _ = (Φ⁻¹)ᵀ * (Φᵀ * M * Φ) * Φ⁻¹ := by simp only [Matrix.mul_assoc]
    _ = (Φ⁻¹)ᵀ * Φ⁻¹ := by rw [h.diag_mass, Matrix.mul_one]

/-- Factorization `K = (Φ⁻¹)ᵀ * diag(ω_i²) * Φ⁻¹` of the stiffness matrix from simultaneous
diagonalization. -/
theorem isSimulDiag_stiff_eq {n : ℕ} {M K Φ : Matrix (Fin n) (Fin n) ℝ} {ω : Fin n → ℝ}
    (h : IsSimulDiag M K Φ ω) :
    K = (Φ⁻¹)ᵀ * diagonal (fun i ↦ ω i ^ 2) * Φ⁻¹ := by
  have hL := transpose_inv_mul_transpose_of_isUnit h.isUnit_phi
  calc
    K = 1 * K * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
    _ = ((Φ⁻¹)ᵀ * Φᵀ) * K * (Φ * Φ⁻¹) := by rw [hL, isSimulDiag_mul_inv_phi h]
    _ = (Φ⁻¹)ᵀ * (Φᵀ * K * Φ) * Φ⁻¹ := by simp only [Matrix.mul_assoc]
    _ = (Φ⁻¹)ᵀ * diagonal (fun i ↦ ω i ^ 2) * Φ⁻¹ := by rw [h.diag_stiff]

private lemma phi_mulVec_inv_phi {n : ℕ} {M K Φ : Matrix (Fin n) (Fin n) ℝ} {ω : Fin n → ℝ}
    (h : IsSimulDiag M K Φ ω) (x : Fin n → ℝ) : Φ *ᵥ (Φ⁻¹ *ᵥ x) = x := by
  rw [mulVec_mulVec, isSimulDiag_mul_inv_phi h, one_mulVec]

private lemma inv_phi_mulVec_ne_zero {n : ℕ} {Φ : Matrix (Fin n) (Fin n) ℝ}
    (hΦ : IsUnit Φ) {x : Fin n → ℝ} (hx : x ≠ 0) : Φ⁻¹ *ᵥ x ≠ 0 := by
  intro hzero
  apply hx
  calc
    x = 1 *ᵥ x := (one_mulVec x).symm
    _ = (Φ * Φ⁻¹) *ᵥ x := by
      rw [Matrix.mul_nonsing_inv Φ ((Matrix.isUnit_iff_isUnit_det Φ).mp hΦ)]
    _ = Φ *ᵥ (Φ⁻¹ *ᵥ x) := by rw [mulVec_mulVec]
    _ = 0 := by rw [hzero, mulVec_zero]

/-- Positive definiteness of the mass matrix `M` implied by simultaneous diagonalization. -/
theorem posDef_mass_of_isSimulDiag {n : ℕ} {M K Φ : Matrix (Fin n) (Fin n) ℝ} {ω : Fin n → ℝ}
    (h : IsSimulDiag M K Φ ω) : M.PosDef := by
  rw [posDef_iff_dotProduct_mulVec]
  have hsymm : M.IsHermitian := by
    rw [isSimulDiag_mass_eq h]
    ext i j
    simp [Matrix.mul_apply, mul_comm]
  refine ⟨hsymm, fun x hx ↦ ?_⟩
  rw [star_trivial, isSimulDiag_mass_eq h, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose,
    dotProduct_comm]
  have hy : Φ⁻¹ *ᵥ x ≠ 0 := inv_phi_mulVec_ne_zero h.isUnit_phi hx
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hy
  exact Finset.sum_pos' (fun i _ ↦ mul_self_nonneg _) ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩

/-- Positive definiteness of the stiffness matrix `K` implied by simultaneous diagonalization. -/
theorem posDef_stiff_of_isSimulDiag {n : ℕ} {M K Φ : Matrix (Fin n) (Fin n) ℝ} {ω : Fin n → ℝ}
    (h : IsSimulDiag M K Φ ω) : K.PosDef := by
  rw [posDef_iff_dotProduct_mulVec]
  have hsymm : K.IsHermitian := by
    rw [isSimulDiag_stiff_eq h]
    ext i j
    simp only [conjTranspose_apply, star_trivial, transpose_apply, Matrix.mul_apply,
      diagonal_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hkj : k = j <;> by_cases hki : k = i <;> simp [hkj, hki] <;> ring
  refine ⟨hsymm, fun x hx ↦ ?_⟩
  rw [star_trivial, isSimulDiag_stiff_eq h, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
    vecMul_transpose]
  have hy : Φ⁻¹ *ᵥ x ≠ 0 := inv_phi_mulVec_ne_zero h.isUnit_phi hx
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hy
  simp only [dotProduct, mulVec_diagonal]
  have hsq : ∀ i : Fin n, (Φ⁻¹ *ᵥ x) i * (ω i ^ 2 * (Φ⁻¹ *ᵥ x) i) = (ω i * (Φ⁻¹ *ᵥ x) i) ^ 2 :=
    fun i ↦ by ring
  simp_rw [hsq]
  refine Finset.sum_pos' (fun i _ ↦ sq_nonneg _) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  exact sq_pos_iff.mpr (mul_ne_zero (h.omega_pos i₀).ne' hi₀)

/-! ### 2. Phase-Space Transformation, First-Order ODE Equivalence, and Energy Identities -/

/-- Phase-space state vector `y = [Ω Φ⁻¹ x; Φ⁻¹ x'] : Fin n ⊕ Fin n → ℝ`. -/
@[expose] def phaseSpaceVec {n : ℕ} (Φ : Matrix (Fin n) (Fin n) ℝ) (ω : Fin n → ℝ)
    (x x' : Fin n → ℝ) : Fin n ⊕ Fin n → ℝ :=
  Sum.elim (diagonal ω *ᵥ (Φ⁻¹ *ᵥ x)) (Φ⁻¹ *ᵥ x')

/-- Definitional unfolding of `phaseSpaceVec`. -/
theorem phaseSpaceVec_def {n : ℕ} (Φ : Matrix (Fin n) (Fin n) ℝ) (ω : Fin n → ℝ)
    (x x' : Fin n → ℝ) :
    phaseSpaceVec Φ ω x x' = Sum.elim (diagonal ω *ᵥ (Φ⁻¹ *ᵥ x)) (Φ⁻¹ *ᵥ x') := rfl

/-- First block component `(phaseSpaceVec Φ ω x x') (Sum.inl i) = ω_i (Φ⁻¹ x)_i`. -/
@[simp, grind =]
theorem phaseSpaceVec_inl {n : ℕ} (Φ : Matrix (Fin n) (Fin n) ℝ) (ω : Fin n → ℝ)
    (x x' : Fin n → ℝ) (i : Fin n) :
    phaseSpaceVec Φ ω x x' (Sum.inl i) = ω i * (Φ⁻¹ *ᵥ x) i := by
  rw [phaseSpaceVec, Sum.elim_inl, mulVec_diagonal]

/-- Second block component `(phaseSpaceVec Φ ω x x') (Sum.inr i) = (Φ⁻¹ x')_i`. -/
@[simp, grind =]
theorem phaseSpaceVec_inr {n : ℕ} (Φ : Matrix (Fin n) (Fin n) ℝ) (ω : Fin n → ℝ)
    (x x' : Fin n → ℝ) (i : Fin n) :
    phaseSpaceVec Φ ω x x' (Sum.inr i) = (Φ⁻¹ *ᵥ x') i := rfl

/-- Modal-projected damping matrix `C_Φ = Φᵀ D Φ`. -/
@[expose] def projectedDamping {n : ℕ} (Φ D : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Φᵀ * D * Φ

/-- Definitional unfolding of `projectedDamping`. -/
theorem projectedDamping_def {n : ℕ} (Φ D : Matrix (Fin n) (Fin n) ℝ) :
    projectedDamping Φ D = Φᵀ * D * Φ := rfl

/-- First-order phase-space system matrix `A = [[0, Ω], [-Ω, -C_Φ]]`. -/
@[expose] def phaseSpaceMatrix {n : ℕ} (ω : Fin n → ℝ) (CΦ : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks 0 (diagonal ω) (-diagonal ω) (-CΦ)

/-- Definitional unfolding of `phaseSpaceMatrix`. -/
theorem phaseSpaceMatrix_def {n : ℕ} (ω : Fin n → ℝ) (CΦ : Matrix (Fin n) (Fin n) ℝ) :
    phaseSpaceMatrix ω CΦ = Matrix.fromBlocks 0 (diagonal ω) (-diagonal ω) (-CΦ) := rfl

/-- First block row of `phaseSpaceMatrix ω CΦ *ᵥ y`. -/
@[simp, grind =]
theorem phaseSpaceMatrix_mulVec_inl {n : ℕ} (ω : Fin n → ℝ) (CΦ : Matrix (Fin n) (Fin n) ℝ)
    (y : Fin n ⊕ Fin n → ℝ) (i : Fin n) :
    (phaseSpaceMatrix ω CΦ *ᵥ y) (Sum.inl i) = ω i * y (Sum.inr i) := by
  simp [phaseSpaceMatrix, mulVec, dotProduct, Fintype.sum_sum_type, diagonal_apply]

/-- Second block row of `phaseSpaceMatrix ω CΦ *ᵥ y`. -/
@[simp, grind =]
theorem phaseSpaceMatrix_mulVec_inr {n : ℕ} (ω : Fin n → ℝ) (CΦ : Matrix (Fin n) (Fin n) ℝ)
    (y : Fin n ⊕ Fin n → ℝ) (i : Fin n) :
    (phaseSpaceMatrix ω CΦ *ᵥ y) (Sum.inr i) =
      -(ω i * y (Sum.inl i)) - (CΦ *ᵥ (y ∘ Sum.inr)) i := by
  simp [phaseSpaceMatrix, mulVec, dotProduct, Fintype.sum_sum_type, diagonal_apply,
    sub_eq_add_neg]

private noncomputable def sumElimLeftCLM (n : ℕ) :
    (Fin n → ℝ) →L[ℝ] (Fin n ⊕ Fin n → ℝ) :=
  ({ toFun := fun u ↦ Sum.elim u 0
     map_add' := fun u₁ u₂ ↦ by ext (i | i) <;> simp
     map_smul' := fun c u ↦ by ext (i | i) <;> simp } :
    (Fin n → ℝ) →ₗ[ℝ] (Fin n ⊕ Fin n → ℝ)).toContinuousLinearMap

private noncomputable def sumElimRightCLM (n : ℕ) :
    (Fin n → ℝ) →L[ℝ] (Fin n ⊕ Fin n → ℝ) :=
  ({ toFun := fun v ↦ Sum.elim 0 v
     map_add' := fun v₁ v₂ ↦ by ext (i | i) <;> simp
     map_smul' := fun c v ↦ by ext (i | i) <;> simp } :
    (Fin n → ℝ) →ₗ[ℝ] (Fin n ⊕ Fin n → ℝ)).toContinuousLinearMap

private lemma hasDerivAt_mulVec_const {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    {x x' : ℝ → Fin n → ℝ} (hx : ∀ t, HasDerivAt x (x' t) t) (t : ℝ) :
    HasDerivAt (fun s ↦ M *ᵥ x s) (M *ᵥ x' t) t :=
  M.mulVecLin.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hx t)

private lemma hasDerivAt_phaseSpaceVec {n : ℕ} (Φ : Matrix (Fin n) (Fin n) ℝ) (ω : Fin n → ℝ)
    {x x' x'' : ℝ → Fin n → ℝ} (hx : ∀ t, HasDerivAt x (x' t) t)
    (hx' : ∀ t, HasDerivAt x' (x'' t) t) (t : ℝ) :
    HasDerivAt (fun s ↦ phaseSpaceVec Φ ω (x s) (x' s))
      (Sum.elim (diagonal ω *ᵥ (Φ⁻¹ *ᵥ x' t)) (Φ⁻¹ *ᵥ x'' t)) t := by
  have h1 := (sumElimLeftCLM n).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_mulVec_const (diagonal ω * Φ⁻¹) hx t)
  have h2 := (sumElimRightCLM n).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_mulVec_const Φ⁻¹ hx' t)
  have hsum := h1.add h2
  convert hsum using 1
  · ext s (i | i) <;> simp [sumElimLeftCLM, sumElimRightCLM, phaseSpaceVec, mulVec_mulVec]
  · ext (i | i) <;> simp [sumElimLeftCLM, sumElimRightCLM, mulVec_mulVec]

/-- Equivalence between the second-order damped mechanical ODE `M x'' + D x' + K x = 0` and the
first-order phase-space system `y' = A y` under simultaneous diagonalization. -/
theorem secondOrderODE_iff_phaseSpaceODE {n : ℕ} {M K Φ D : Matrix (Fin n) (Fin n) ℝ}
    {ω : Fin n → ℝ} (h : IsSimulDiag M K Φ ω) {x x' x'' : ℝ → Fin n → ℝ}
    (hx : ∀ t, HasDerivAt x (x' t) t) (hx' : ∀ t, HasDerivAt x' (x'' t) t) (t : ℝ) :
    HasDerivAt (fun s ↦ phaseSpaceVec Φ ω (x s) (x' s))
      (phaseSpaceMatrix ω (projectedDamping Φ D) *ᵥ phaseSpaceVec Φ ω (x t) (x' t)) t ↔
      M *ᵥ x'' t + D *ᵥ x' t + K *ᵥ x t = 0 := by
  set y : ℝ → Fin n ⊕ Fin n → ℝ := fun s ↦ phaseSpaceVec Φ ω (x s) (x' s)
  set A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := phaseSpaceMatrix ω (projectedDamping Φ D)
  set ydot : Fin n ⊕ Fin n → ℝ := Sum.elim (diagonal ω *ᵥ (Φ⁻¹ *ᵥ x' t)) (Φ⁻¹ *ᵥ x'' t)
  have hyd : HasDerivAt y ydot t := hasDerivAt_phaseSpaceVec Φ ω hx hx' t
  have hderiv_iff : HasDerivAt y (A *ᵥ y t) t ↔ A *ᵥ y t = ydot :=
    ⟨fun hAy ↦ hAy.unique hyd, fun heq ↦ heq ▸ hyd⟩
  rw [hderiv_iff]
  have hcomp_iff : A *ᵥ y t = ydot ↔
      (∀ i : Fin n, (A *ᵥ y t) (Sum.inr i) = (Φ⁻¹ *ᵥ x'' t) i) := by
    constructor
    · intro heq i
      exact congrFun heq (Sum.inr i)
    · intro hinr
      ext (i | i)
      · simp only [A, y, ydot, phaseSpaceMatrix_mulVec_inl, phaseSpaceVec_inr, Sum.elim_inl,
          mulVec_diagonal]
      · exact hinr i
  rw [hcomp_iff]
  have hsq_diag : diagonal ω * diagonal ω = Φᵀ * K * Φ := by
    rw [h.diag_stiff, diagonal_mul_diagonal]
    congr 1
    funext i
    ring
  have h_omega_sq : diagonal ω *ᵥ (diagonal ω *ᵥ (Φ⁻¹ *ᵥ x t)) = Φᵀ *ᵥ (K *ᵥ x t) := by
    rw [mulVec_mulVec, hsq_diag, ← mulVec_mulVec, ← mulVec_mulVec, phi_mulVec_inv_phi h]
  have h_damp : projectedDamping Φ D *ᵥ (Φ⁻¹ *ᵥ x' t) = Φᵀ *ᵥ (D *ᵥ x' t) := by
    rw [projectedDamping_def, ← mulVec_mulVec, ← mulVec_mulVec, phi_mulVec_inv_phi h]
  have h_mass : Φ⁻¹ *ᵥ x'' t = Φᵀ *ᵥ (M *ᵥ x'' t) := by
    calc
      Φ⁻¹ *ᵥ x'' t = (1 * Φ⁻¹) *ᵥ x'' t := by rw [Matrix.one_mul]
      _ = ((Φᵀ * M * Φ) * Φ⁻¹) *ᵥ x'' t := by rw [h.diag_mass]
      _ = (Φᵀ * M * (Φ * Φ⁻¹)) *ᵥ x'' t := by simp only [Matrix.mul_assoc]
      _ = (Φᵀ * M) *ᵥ x'' t := by rw [isSimulDiag_mul_inv_phi h, Matrix.mul_one]
      _ = Φᵀ *ᵥ (M *ᵥ x'' t) := by rw [← mulVec_mulVec]
  have hrow : ∀ i : Fin n, (A *ᵥ y t) (Sum.inr i) =
      -(Φᵀ *ᵥ (K *ᵥ x t)) i - (Φᵀ *ᵥ (D *ᵥ x' t)) i := by
    intro i
    have h1 : ω i * (ω i * (Φ⁻¹ *ᵥ x t) i) =
        (diagonal ω *ᵥ (diagonal ω *ᵥ (Φ⁻¹ *ᵥ x t))) i := by
      simp only [mulVec_diagonal]
    have h2 : (projectedDamping Φ D *ᵥ ((y t) ∘ Sum.inr)) i = (Φᵀ *ᵥ (D *ᵥ x' t)) i := by
      have hyinr : (y t) ∘ Sum.inr = Φ⁻¹ *ᵥ x' t := rfl
      rw [hyinr, h_damp]
    simp only [A, y, phaseSpaceMatrix_mulVec_inr, phaseSpaceVec_inl, h1, h_omega_sq, h2]
  simp_rw [hrow, h_mass]
  constructor
  · intro hall
    have hΦT : Φᵀ *ᵥ (M *ᵥ x'' t + D *ᵥ x' t + K *ᵥ x t) = 0 := by
      ext i
      have hi := hall i
      simp only [mulVec_add, Pi.add_apply, Pi.zero_apply] at hi ⊢
      linarith
    calc
      M *ᵥ x'' t + D *ᵥ x' t + K *ᵥ x t = 1 *ᵥ (M *ᵥ x'' t + D *ᵥ x' t + K *ᵥ x t) :=
        (one_mulVec _).symm
      _ = ((Φ⁻¹)ᵀ * Φᵀ) *ᵥ (M *ᵥ x'' t + D *ᵥ x' t + K *ᵥ x t) := by
        rw [transpose_inv_mul_transpose_of_isUnit h.isUnit_phi]
      _ = (Φ⁻¹)ᵀ *ᵥ (Φᵀ *ᵥ (M *ᵥ x'' t + D *ᵥ x' t + K *ᵥ x t)) := by rw [mulVec_mulVec]
      _ = 0 := by rw [hΦT, mulVec_zero]
  · intro hode i
    have hΦT : Φᵀ *ᵥ (M *ᵥ x'' t + D *ᵥ x' t + K *ᵥ x t) = 0 := by rw [hode, mulVec_zero]
    have hi : (Φᵀ *ᵥ (M *ᵥ x'' t)) i + (Φᵀ *ᵥ (D *ᵥ x' t)) i + (Φᵀ *ᵥ (K *ᵥ x t)) i = 0 := by
      simpa [mulVec_add] using congrFun hΦT i
    linarith

/-- Total mechanical energy identity `yᵀ y = xᵀ K x + x'ᵀ M x' = 2 E(t)`. -/
theorem phaseSpaceVec_dotProduct_self {n : ℕ} {M K Φ : Matrix (Fin n) (Fin n) ℝ} {ω : Fin n → ℝ}
    (h : IsSimulDiag M K Φ ω) (x x' : Fin n → ℝ) :
    dotProduct (phaseSpaceVec Φ ω x x') (phaseSpaceVec Φ ω x x') =
      dotProduct x (K *ᵥ x) + dotProduct x' (M *ᵥ x') := by
  have hK : dotProduct x (K *ᵥ x) =
      dotProduct (Φ⁻¹ *ᵥ x) (diagonal (fun i ↦ ω i ^ 2) *ᵥ (Φ⁻¹ *ᵥ x)) := by
    rw [isSimulDiag_stiff_eq h, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
      vecMul_transpose, dotProduct_comm]
  have hM : dotProduct x' (M *ᵥ x') = dotProduct (Φ⁻¹ *ᵥ x') (Φ⁻¹ *ᵥ x') := by
    rw [isSimulDiag_mass_eq h, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose,
      dotProduct_comm]
  rw [hK, hM]
  simp only [dotProduct, Fintype.sum_sum_type, phaseSpaceVec_inl, phaseSpaceVec_inr,
    mulVec_diagonal]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Energy dissipation quadratic form `yᵀ A y = - y₂ᵀ C_Φ y₂` for the phase-space matrix
`A = [[0, Ω], [-Ω, -C_Φ]]`. -/
theorem dotProduct_phaseSpaceMatrix_mulVec {n : ℕ} (ω : Fin n → ℝ)
    (CΦ : Matrix (Fin n) (Fin n) ℝ) (y : Fin n ⊕ Fin n → ℝ) :
    dotProduct y (phaseSpaceMatrix ω CΦ *ᵥ y) =
      - dotProduct (y ∘ Sum.inr) (CΦ *ᵥ (y ∘ Sum.inr)) := by
  simp only [dotProduct, Fintype.sum_sum_type, phaseSpaceMatrix_mulVec_inl,
    phaseSpaceMatrix_mulVec_inr, Function.comp_apply]
  rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-! ### 3. Primal & Dual Lyapunov Equations and Algebraic Duality -/

/-- Primal continuous-time Lyapunov equation `Aᵀ X + X A = -R_hs`. -/
@[expose] def PrimalLyapEq {m : Type*} [Fintype m]
    (A Rhs X : Matrix m m ℝ) : Prop :=
  Aᵀ * X + X * A = -Rhs

/-- Definitional characterization of `PrimalLyapEq`. -/
theorem primalLyapEq_def {m : Type*} [Fintype m] (A Rhs X : Matrix m m ℝ) :
    PrimalLyapEq A Rhs X ↔ Aᵀ * X + X * A = -Rhs := Iff.rfl

/-- Equivalence between `PrimalLyapEq A Rhs X` and `Matrix.sylvesterAddLinearMap Aᵀ Aᵀ X = -Rhs`. -/
theorem primalLyapEq_iff_sylvesterAddLinearMap {m : Type*} [Fintype m]
    (A Rhs X : Matrix m m ℝ) :
    PrimalLyapEq A Rhs X ↔ Matrix.sylvesterAddLinearMap Aᵀ Aᵀ X = -Rhs := by
  rw [primalLyapEq_def, Matrix.sylvesterAddLinearMap_apply, Matrix.transpose_transpose]

/-- Dual continuous-time Lyapunov equation `A Y + Y Aᵀ = -Z`. -/
@[expose] def DualLyapEq {m : Type*} [Fintype m]
    (A Z Y : Matrix m m ℝ) : Prop :=
  A * Y + Y * Aᵀ = -Z

/-- Definitional characterization of `DualLyapEq`. -/
theorem dualLyapEq_def {m : Type*} [Fintype m] (A Z Y : Matrix m m ℝ) :
    DualLyapEq A Z Y ↔ A * Y + Y * Aᵀ = -Z := Iff.rfl

/-- Equivalence between `DualLyapEq A Z Y` and `Matrix.sylvesterAddLinearMap A A Y = -Z`. -/
theorem dualLyapEq_iff_sylvesterAddLinearMap {m : Type*} [Fintype m]
    (A Z Y : Matrix m m ℝ) :
    DualLyapEq A Z Y ↔ Matrix.sylvesterAddLinearMap A A Y = -Z := by
  rw [dualLyapEq_def, Matrix.sylvesterAddLinearMap_apply]

/-- Algebraic trace duality `tr(Z X) = tr(R_hs Y)` between solutions of the primal Lyapunov
equation `Aᵀ X + X A = -R_hs` and dual Lyapunov equation `A Y + Y Aᵀ = -Z`. -/
theorem trace_mul_eq_of_lyap {m : Type*} [Fintype m]
    {A Rhs Z X Y : Matrix m m ℝ} (hX : PrimalLyapEq A Rhs X) (hY : DualLyapEq A Z Y) :
    Matrix.trace (Z * X) = Matrix.trace (Rhs * Y) := by
  have h1 : -Matrix.trace (Z * X) =
      Matrix.trace (A * Y * X) + Matrix.trace (Y * Aᵀ * X) := by
    calc
      -Matrix.trace (Z * X) = Matrix.trace ((-Z) * X) := by rw [neg_mul, Matrix.trace_neg]
      _ = Matrix.trace ((A * Y + Y * Aᵀ) * X) := by rw [← hY]
      _ = Matrix.trace (A * Y * X + Y * Aᵀ * X) := by rw [add_mul]
      _ = Matrix.trace (A * Y * X) + Matrix.trace (Y * Aᵀ * X) := Matrix.trace_add _ _
  have h2 : -Matrix.trace (Rhs * Y) =
      Matrix.trace (Aᵀ * X * Y) + Matrix.trace (X * A * Y) := by
    calc
      -Matrix.trace (Rhs * Y) = Matrix.trace ((-Rhs) * Y) := by rw [neg_mul, Matrix.trace_neg]
      _ = Matrix.trace ((Aᵀ * X + X * A) * Y) := by rw [← hX]
      _ = Matrix.trace (Aᵀ * X * Y + X * A * Y) := by rw [add_mul]
      _ = Matrix.trace (Aᵀ * X * Y) + Matrix.trace (X * A * Y) := Matrix.trace_add _ _
  have hc1 : Matrix.trace (A * Y * X) = Matrix.trace (X * A * Y) :=
    Matrix.trace_mul_cycle A Y X
  have hc2 : Matrix.trace (Y * Aᵀ * X) = Matrix.trace (Aᵀ * X * Y) := by
    rw [Matrix.mul_assoc Y Aᵀ X, Matrix.trace_mul_comm Y (Aᵀ * X)]
  linarith

/-- Specialization of `trace_mul_eq_of_lyap` when `R_hs = 1`: `tr(Z X) = tr(Y)`. -/
theorem trace_mul_eq_trace_of_lyap_one {m : Type*} [Fintype m] [DecidableEq m]
    {A Z X Y : Matrix m m ℝ} (hX : PrimalLyapEq A 1 X) (hY : DualLyapEq A Z Y) :
    Matrix.trace (Z * X) = Matrix.trace Y := by
  simpa only [Matrix.one_mul] using trace_mul_eq_of_lyap hX hY

/-- Uniqueness of primal Lyapunov solutions when `X ↦ Aᵀ X + X A` is injective. -/
theorem eq_of_primalLyapEq_of_injective {m : Type*} [Fintype m]
    {A Rhs X₁ X₂ : Matrix m m ℝ}
    (hinj : Function.Injective (Matrix.sylvesterAddLinearMap Aᵀ Aᵀ))
    (hX₁ : PrimalLyapEq A Rhs X₁) (hX₂ : PrimalLyapEq A Rhs X₂) :
    X₁ = X₂ := by
  rw [primalLyapEq_iff_sylvesterAddLinearMap] at hX₁ hX₂
  exact hinj (hX₁.trans hX₂.symm)

/-- Symmetry of the primal Lyapunov solution `X` when `R_hs` is symmetric and `X ↦ Aᵀ X + X A` is
injective. -/
theorem isSymm_of_primalLyapEq {m : Type*} [Fintype m]
    {A Rhs X : Matrix m m ℝ}
    (hinj : Function.Injective (Matrix.sylvesterAddLinearMap Aᵀ Aᵀ))
    (hRhs : Rhs.IsSymm) (hX : PrimalLyapEq A Rhs X) :
    X.IsSymm := by
  have hXT : PrimalLyapEq A Rhs Xᵀ := by
    rw [primalLyapEq_def] at hX ⊢
    have ht := congrArg Matrix.transpose hX
    simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_neg, hRhs.eq] at ht
    rwa [add_comm] at ht
  exact eq_of_primalLyapEq_of_injective hinj hXT hX

/-! ### 4. Three Optimization Criteria (ATE, ATD, and Fixed Initial Condition) -/

/-- Orthogonal projector `Z_{s₀} = diag(I_{s₀}, 0)` onto the first `s₀` eigenmodes. -/
@[expose] def ateModeProjector (n s₀ : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  diagonal fun i : Fin n ↦ if (i : ℕ) < s₀ then 1 else 0

/-- Definitional unfolding of `ateModeProjector`. -/
theorem ateModeProjector_def (n s₀ : ℕ) :
    ateModeProjector n s₀ = diagonal fun i : Fin n ↦ if (i : ℕ) < s₀ then 1 else 0 := rfl

/-- Entrywise evaluation of `ateModeProjector`. -/
@[simp, grind =]
theorem ateModeProjector_apply (n s₀ : ℕ) (i j : Fin n) :
    ateModeProjector n s₀ i j = if i = j then (if (i : ℕ) < s₀ then 1 else 0) else 0 := by
  simp [ateModeProjector, diagonal_apply]

/-- Controlling all `n` modes yields the identity projector `Z_n = I`. -/
theorem ateModeProjector_self_eq_one (n : ℕ) : ateModeProjector n n = 1 := by
  ext i j
  simp [ateModeProjector_apply, Matrix.one_apply, i.isLt]

/-- Block-diagonal weighting matrix `Z = Z_{s₀} ⊕ Z_{s₀}` for the Average Total Energy criterion. -/
@[expose] def ateWeightMatrix (n s₀ : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks (ateModeProjector n s₀) 0 0 (ateModeProjector n s₀)

/-- Definitional unfolding of `ateWeightMatrix`. -/
theorem ateWeightMatrix_def (n s₀ : ℕ) :
    ateWeightMatrix n s₀ =
      Matrix.fromBlocks (ateModeProjector n s₀) 0 0 (ateModeProjector n s₀) := rfl

/-- Primal-dual trace identity `tr(Z X) = tr(Y)` for the Average Total Energy criterion. -/
theorem ateDuality_trace_eq {n s₀ : ℕ} {A X Y : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hX : PrimalLyapEq A 1 X) (hY : DualLyapEq A (ateWeightMatrix n s₀) Y) :
    Matrix.trace (ateWeightMatrix n s₀ * X) = Matrix.trace Y :=
  trace_mul_eq_trace_of_lyap_one hX hY

/-- Transformed inverse stiffness matrix `K̂⁻¹ = Ω⁻¹ Φᵀ Φ Ω⁻¹` for the Average Total
Displacements criterion. -/
@[expose] def atdStiffnessInv {n : ℕ} (Φ : Matrix (Fin n) (Fin n) ℝ) (ω : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  diagonal (fun i ↦ (ω i)⁻¹) * Φᵀ * Φ * diagonal (fun i ↦ (ω i)⁻¹)

/-- Definitional unfolding of `atdStiffnessInv`. -/
theorem atdStiffnessInv_def {n : ℕ} (Φ : Matrix (Fin n) (Fin n) ℝ) (ω : Fin n → ℝ) :
    atdStiffnessInv Φ ω =
      diagonal (fun i ↦ (ω i)⁻¹) * Φᵀ * Φ * diagonal (fun i ↦ (ω i)⁻¹) := rfl

/-- Primal Lyapunov right-hand side `Z_{ds} = [[K̂⁻¹, 0], [0, 0]]` for the Average Total
Displacements criterion. -/
@[expose] def atdRhsMatrix {n : ℕ} (Φ : Matrix (Fin n) (Fin n) ℝ) (ω : Fin n → ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks (atdStiffnessInv Φ ω) 0 0 0

/-- Definitional unfolding of `atdRhsMatrix`. -/
theorem atdRhsMatrix_def {n : ℕ} (Φ : Matrix (Fin n) (Fin n) ℝ) (ω : Fin n → ℝ) :
    atdRhsMatrix Φ ω = Matrix.fromBlocks (atdStiffnessInv Φ ω) 0 0 0 := rfl

/-- Quadratic form identity `y₁ᵀ K̂⁻¹ y₁ = xᵀ x` for `y₁ = Ω Φ⁻¹ x`. -/
theorem atd_quadratic_eq_norm_sq {n : ℕ} {M K Φ : Matrix (Fin n) (Fin n) ℝ} {ω : Fin n → ℝ}
    (h : IsSimulDiag M K Φ ω) (x : Fin n → ℝ) :
    dotProduct (diagonal ω *ᵥ (Φ⁻¹ *ᵥ x))
        (atdStiffnessInv Φ ω *ᵥ (diagonal ω *ᵥ (Φ⁻¹ *ᵥ x))) =
      dotProduct x x := by
  have hinv_mul : diagonal (fun i ↦ (ω i)⁻¹) * diagonal ω = 1 := by
    rw [diagonal_mul_diagonal]
    ext i j
    simp only [diagonal_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      simp [inv_mul_cancel₀ (h.omega_pos i).ne']
    · simp [hij]
  have h1 : diagonal (fun i ↦ (ω i)⁻¹) *ᵥ (diagonal ω *ᵥ (Φ⁻¹ *ᵥ x)) = Φ⁻¹ *ᵥ x := by
    rw [mulVec_mulVec, hinv_mul, one_mulVec]
  have h2 : atdStiffnessInv Φ ω *ᵥ (diagonal ω *ᵥ (Φ⁻¹ *ᵥ x)) =
      (diagonal (fun i ↦ (ω i)⁻¹) * Φᵀ) *ᵥ x := by
    rw [atdStiffnessInv_def, ← mulVec_mulVec, h1, ← mulVec_mulVec, phi_mulVec_inv_phi h]
  rw [h2, ← dotProduct_transpose_mulVec, Matrix.transpose_mul, Matrix.transpose_transpose,
    diagonal_transpose, ← mulVec_mulVec, h1, phi_mulVec_inv_phi h]

/-- Primal-dual trace identity `tr(X) = tr(Z_{ds} Y)` for the Average Total Displacements
criterion with dual right-hand side `Z_{sh} = I`. -/
theorem atdDuality_trace_eq {n : ℕ} {A X Y : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    {Φ : Matrix (Fin n) (Fin n) ℝ} {ω : Fin n → ℝ}
    (hX : PrimalLyapEq A (atdRhsMatrix Φ ω) X) (hY : DualLyapEq A 1 Y) :
    Matrix.trace X = Matrix.trace (atdRhsMatrix Φ ω * Y) := by
  simpa only [Matrix.one_mul] using trace_mul_eq_of_lyap hX hY

/-- Rank-one weighting matrix `Z_E = y₀ y₀ᵀ` for the Fixed Initial Condition Energy criterion. -/
@[expose] def fixedInitWeightMatrix {m : Type*} (y₀ : m → ℝ) : Matrix m m ℝ :=
  vecMulVec y₀ y₀

/-- Definitional unfolding of `fixedInitWeightMatrix`. -/
theorem fixedInitWeightMatrix_def {m : Type*} (y₀ : m → ℝ) :
    fixedInitWeightMatrix y₀ = vecMulVec y₀ y₀ := rfl

/-- Entrywise evaluation of `fixedInitWeightMatrix`. -/
@[simp, grind =]
theorem fixedInitWeightMatrix_apply {m : Type*} (y₀ : m → ℝ) (i j : m) :
    fixedInitWeightMatrix y₀ i j = y₀ i * y₀ j := rfl

/-- Trace representation `y₀ᵀ X y₀ = tr((y₀ y₀ᵀ) X)` of the fixed initial condition energy. -/
theorem fixedInitEnergy_eq_trace {m : Type*} [Fintype m] (y₀ : m → ℝ) (X : Matrix m m ℝ) :
    dotProduct y₀ (X *ᵥ y₀) = Matrix.trace (fixedInitWeightMatrix y₀ * X) := by
  simp only [dotProduct, mulVec, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    fixedInitWeightMatrix_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

/-- Primal-dual trace identity `y₀ᵀ X y₀ = tr(Y)` for the Fixed Initial Condition Energy
criterion. -/
theorem fixedInitDuality_trace_eq {m : Type*} [Fintype m] [DecidableEq m]
    {A X Y : Matrix m m ℝ} {y₀ : m → ℝ}
    (hX : PrimalLyapEq A 1 X) (hY : DualLyapEq A (fixedInitWeightMatrix y₀) Y) :
    dotProduct y₀ (X *ᵥ y₀) = Matrix.trace Y := by
  rw [fixedInitEnergy_eq_trace, trace_mul_eq_trace_of_lyap_one hX hY]

/-- Finite-time energy integral
`∫_0^T ‖e^{t A} y₀‖² dt = y₀ᵀ X y₀ - (e^{T A} y₀)ᵀ X (e^{T A} y₀)`
for any solution `X` of `Aᵀ X + X A = -I`. -/
theorem integral_norm_sq_exp_mulVec_eq_sub {m : Type*} [Fintype m] [DecidableEq m]
    {A X : Matrix m m ℝ} (hX : PrimalLyapEq A 1 X) (y₀ : m → ℝ) (T : ℝ) :
    (∫ t in (0 : ℝ)..T,
      dotProduct (NormedSpace.exp (t • A) *ᵥ y₀) (NormedSpace.exp (t • A) *ᵥ y₀)) =
      dotProduct y₀ (X *ᵥ y₀) -
        dotProduct (NormedSpace.exp (T • A) *ᵥ y₀)
          (X *ᵥ (NormedSpace.exp (T • A) *ᵥ y₀)) := by
  set y : ℝ → m → ℝ := fun t ↦ NormedSpace.exp (t • A) *ᵥ y₀
  have hy_deriv : ∀ t : ℝ, HasDerivAt y (A *ᵥ y t) t := by
    intro t
    simpa [y, mulVec_mulVec] using Matrix.hasDerivAt_exp_smul_mulVec A y₀ t
  have hg_deriv : ∀ t : ℝ,
      HasDerivAt (fun s ↦ -(dotProduct (y s) (X *ᵥ y s))) (dotProduct (y t) (y t)) t := by
    intro t
    have hcomp : ∀ i : m, HasDerivAt (fun s ↦ y s i) ((A *ᵥ y t) i) t := fun i ↦
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : m ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt t
        (hy_deriv t)
    have hq : HasDerivAt (fun s ↦ ∑ i : m, ∑ j : m, y s i * (X i j * y s j))
        (∑ i : m, ∑ j : m,
          ((A *ᵥ y t) i * (X i j * y t j) + y t i * (X i j * (A *ᵥ y t) j))) t := by
      convert HasDerivAt.sum (u := Finset.univ) fun i _ ↦
        HasDerivAt.sum (u := Finset.univ) fun j _ ↦
          (hcomp i).mul ((hcomp j).const_mul (X i j)) using 1
      ext s
      simp [Finset.sum_apply]
    have hq' : HasDerivAt (fun s ↦ dotProduct (y s) (X *ᵥ y s))
        (-dotProduct (y t) (y t)) t := by
      have hderiv_eq : (∑ i : m, ∑ j : m,
          ((A *ᵥ y t) i * (X i j * y t j) + y t i * (X i j * (A *ᵥ y t) j))) =
          -dotProduct (y t) (y t) := by
        have hsum_eq : (∑ i : m, ∑ j : m,
            ((A *ᵥ y t) i * (X i j * y t j) + y t i * (X i j * (A *ᵥ y t) j))) =
            dotProduct (y t) ((Aᵀ * X + X * A) *ᵥ y t) := by
          have hL : dotProduct (A *ᵥ y t) (X *ᵥ y t) = dotProduct (y t) ((Aᵀ * X) *ᵥ y t) := by
            have hT : Xᵀ * A = (Aᵀ * X)ᵀ := by
              rw [Matrix.transpose_mul, Matrix.transpose_transpose]
            rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hT,
              dotProduct_comm, dotProduct_transpose_mulVec, dotProduct_comm]
          have hR : dotProduct (y t) (X *ᵥ (A *ᵥ y t)) = dotProduct (y t) ((X * A) *ᵥ y t) := by
            rw [mulVec_mulVec]
          rw [add_mulVec, dotProduct_add, ← hL, ← hR]
          simp only [dotProduct, mulVec, Finset.mul_sum, Finset.sum_add_distrib]
        rw [hsum_eq, hX, neg_mulVec, one_mulVec, dotProduct_neg]
      simpa only [dotProduct, mulVec, Finset.mul_sum] using hq.congr_deriv hderiv_eq
    exact neg_neg (dotProduct (y t) (y t)) ▸ hq'.neg
  have hint : IntervalIntegrable (fun t ↦ dotProduct (y t) (y t)) volume 0 T := by
    refine Continuous.intervalIntegrable ?_ 0 T
    have hy_cont : Continuous y := continuous_iff_continuousAt.mpr fun t ↦ (hy_deriv t).continuousAt
    change Continuous fun t ↦ ∑ i : m, y t i * y t i
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hg_deriv t) hint]
  simp only [y, zero_smul, NormedSpace.exp_zero, one_mulVec]
  ring

end Papers.arxiv_2606_17748

end

end
