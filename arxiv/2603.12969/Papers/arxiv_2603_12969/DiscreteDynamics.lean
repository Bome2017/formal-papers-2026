module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Mattuschka, Jacopo Bonari, Max von
   Danwitz, Alexander Popp, "Rapid Identification of Moving Contaminant Sources Through
   Physics-Based Modelling", arXiv:2603.12969, https://arxiv.org/abs/2603.12969. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Discrete Implicit-Euler SUPG Forward-Adjoint Dynamics and Space-Time Duality

This module formalizes the finite-element and implicit-Euler streamline-upwind Petrov-Galerkin
(SUPG) forward and adjoint discretizations, discrete observation and parameter-to-observable linear
operators, exact space-time summation-by-parts duality, and the discrete adjoint boundary-condition
separation analysis for `arXiv:2603.12969v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2603_12969.IsAccretiveMatrix`, `forwardStepMatrix`, `supgTestMass`,
  `adjointStepMatrix`: accretivity predicate `0 ≤ c ⬝ᵥ (A *ᵥ c)`, implicit-Euler SUPG forward step
  matrix `M + Δt V + (Δt κ) K + (Δt τ) S + τ Vᵀ`, Petrov-Galerkin right-hand side test-mass matrix
  `M + τ Vᵀ`, and discrete adjoint step matrix `M + Δt̄ Vᵀ + (Δt̄ κ) K + (Δt̄ τ) Sᵀ + τ V`, together
  with skew-symmetric and positive-semidefinite accretivity, exact transpose identities, quadratic
  mass-coercivity bounds, and unconditional matrix invertibility (`IsUnit`).
* `Papers.arxiv_2603_12969.IsDiscreteForwardSolution`, `discreteForwardTrajectory`,
  `discreteForwardLM`, `discreteObsLM`, `discretePtoLM`: implicit-Euler SUPG forward trajectory,
  existence and uniqueness of discrete forward solutions, temporal causality, linearity packaged as
  `discreteForwardLM`, mass-matrix sensor observation operator `discreteObsLM` (`ℬ^h`), and composed
  discrete parameter-to-observable operator `discretePtoLM` (`ℱ^h`).
* `Papers.arxiv_2603_12969.adjointNodalMisfit`, `IsDiscreteAdjointSolution`,
  `discreteAdjointTrajectory`, `discreteAdjointLM`, `discreteAdjointComponent`: backward-in-time
  discrete SUPG adjoint problem with terminal condition `q^{N_T} = 0`, unique backward solvability,
  and linear misfit-to-adjoint operators `𝒬^h` and `𝒬_n^h`.
* `Papers.arxiv_2603_12969.discreteSpaceTimeGreenIdentity`,
  `discretePtoLM_inner_eq_adjoint_pairing`, `discretePtoLM_inner_eq_adjoint_pairing_galerkin`:
  discrete space-time Lagrange-Green summation-by-parts identity and exact SUPG and Galerkin
  (`τ = 0`) adjoint duality identities `⟪ℱ^h(m), y⟫_ℝ = ∑ n, Δt (m^n ⬝ᵥ ((M + τ V) *ᵥ (𝒬^h y)^n))`.
* `Papers.arxiv_2603_12969.IsDiscreteAdjointLiteralInit`, `fem2Mass`, `fem2Stiffness`,
  `fem2Advection`, `fem2Supg`, `fem2_not_exists_terminal_and_literalInit`,
  `fem2_literalInit_duality_fails_nt1`, `fem2_literalInit_duality_fails_nt2`: separation theorems
  and genuine two-degree-of-freedom piecewise-linear SUPG finite-element witnesses comparing the
  literal prose condition `q_{n=0} = 0` against the terminal condition `q^{N_T} = 0`.

## Source correspondence

* Section 2.2, Equation `\label{eq:forward_equation_d}`: `forwardStepMatrix`, `supgTestMass`,
  `IsDiscreteForwardSolution`, `discreteForwardTrajectory`, `discreteForwardLM`,
  `existsUnique_isDiscreteForwardSolution`.
* Section 2.2, discrete observation operator `ℬ^h` and parameter-to-observable map `ℱ^h`
  (lines 245--246): `discreteObsLM`, `discretePtoLM`.
* Section 2.2, Equation `\label{eq:dis_adj}` and component projection `𝒬_n^h` (lines 265--271):
  `adjointStepMatrix`, `adjointNodalMisfit`, `IsDiscreteAdjointSolution`,
  `discreteAdjointTrajectory`, `discreteAdjointLM`, `discreteAdjointComponent`,
  `discretePtoLM_inner_eq_adjoint_pairing`, `discretePtoLM_inner_eq_adjoint_pairing_galerkin`.

## Formalization Notes

* Following Equation `\label{eq:dis_adj}` in `arXiv:2603.12969v1` (Section 2.2, line 270), the text
  writes *"with initial `q_{n=0} = 0`"*, whereas the continuous adjoint PDE
  `\label{eq:adjoint_equation}` imposes the terminal condition `q(T, ·) = 0` and the discrete
  backward step `(M + Δt̄ Vᵀ + ⋯) q^n = (M + τ V) q^{n+1} + M y^{n+1}` marches backward from
  `n = N_T` to `n = 0`. Imposing both `q_{n=0} = 0` and `q^{N_T} = 0` overdetermines the system and
  admits no solution for `N_T = 1` whenever `y^1 ≠ 0` and `M` is nonsingular
  (`not_exists_terminal_and_isDiscreteAdjointLiteralInit`,
  `fem2_not_exists_terminal_and_literalInit`); dropping `q^{N_T} = 0` in favor of `q_{n=0} = 0`
  (`IsDiscreteAdjointLiteralInit`) leaves the terminal boundary term
  `- (u^{N_T} ⬝ᵥ ((M + τ V) *ᵥ q^{N_T}))` uncanceled in summation by parts
  (`discretePtoLM_inner_sub_literalInit_pairing`), violating discrete adjoint duality on genuine
  positive-definite SUPG finite-element systems (`fem2_literalInit_duality_fails_nt1`,
  `fem2_literalInit_duality_fails_nt2`). Replacing `q_{n=0} = 0` by `q^{N_T} = 0`
  (`IsDiscreteAdjointSolution`) restores unique backward solvability and exact discrete space-time
  duality (`discretePtoLM_inner_eq_adjoint_pairing`).
-/

public section
noncomputable section

namespace Papers.arxiv_2603_12969

open Matrix
open scoped InnerProductSpace

/-! ### 1. Accretive Matrices, SUPG Step Matrices, Transpose Symmetry, and Invertibility -/

section StepMatrices

variable {ndof : ℕ}

/-- Transpose pairing identity for real square matrices:
`x ⬝ᵥ (Aᵀ *ᵥ y) = y ⬝ᵥ (A *ᵥ x)` for all nodal vectors `x, y : Fin ndof → ℝ`. -/
private theorem dotProduct_transpose_mulVec (A : Matrix (Fin ndof) (Fin ndof) ℝ)
    (x y : Fin ndof → ℝ) : x ⬝ᵥ (Aᵀ *ᵥ y) = y ⬝ᵥ (A *ᵥ x) := by
  rw [mulVec_transpose, dotProduct_comm, dotProduct_mulVec]

/-- Quadratic-form invariance under matrix transposition:
`c ⬝ᵥ (Aᵀ *ᵥ c) = c ⬝ᵥ (A *ᵥ c)` for every nodal vector `c : Fin ndof → ℝ`. -/
private theorem quadForm_transpose_eq (A : Matrix (Fin ndof) (Fin ndof) ℝ) (c : Fin ndof → ℝ) :
    c ⬝ᵥ (Aᵀ *ᵥ c) = c ⬝ᵥ (A *ᵥ c) :=
  dotProduct_transpose_mulVec A c c

/-- Predicate that a real square matrix `A` has nonnegative quadratic form
`0 ≤ c ⬝ᵥ (A *ᵥ c)` on all nodal vectors `c : Fin ndof → ℝ`, without requiring `A` to be symmetric.
This covers symmetric positive-semidefinite matrices, skew-symmetric advection matrices, and
streamline-diffusion SUPG matrices simultaneously. -/
def IsAccretiveMatrix (A : Matrix (Fin ndof) (Fin ndof) ℝ) : Prop :=
  ∀ c : Fin ndof → ℝ, 0 ≤ c ⬝ᵥ (A *ᵥ c)

theorem isAccretiveMatrix_def (A : Matrix (Fin ndof) (Fin ndof) ℝ) :
    IsAccretiveMatrix A = ∀ c : Fin ndof → ℝ, 0 ≤ c ⬝ᵥ (A *ᵥ c) := by rfl

@[simp, grind =]
theorem isAccretiveMatrix_iff {A : Matrix (Fin ndof) (Fin ndof) ℝ} :
    IsAccretiveMatrix A ↔ ∀ c : Fin ndof → ℝ, 0 ≤ c ⬝ᵥ (A *ᵥ c) := by rfl

theorem IsAccretiveMatrix.quadForm_nonneg {A : Matrix (Fin ndof) (Fin ndof) ℝ}
    (hA : IsAccretiveMatrix A) (c : Fin ndof → ℝ) : 0 ≤ c ⬝ᵥ (A *ᵥ c) :=
  hA c

theorem isAccretiveMatrix_zero : IsAccretiveMatrix (0 : Matrix (Fin ndof) (Fin ndof) ℝ) := by
  intro c; simp

theorem isAccretiveMatrix_add {A B : Matrix (Fin ndof) (Fin ndof) ℝ}
    (hA : IsAccretiveMatrix A) (hB : IsAccretiveMatrix B) : IsAccretiveMatrix (A + B) := by
  intro c; rw [add_mulVec, dotProduct_add]; exact add_nonneg (hA c) (hB c)

theorem isAccretiveMatrix_smul {A : Matrix (Fin ndof) (Fin ndof) ℝ} {α : ℝ}
    (hα : 0 ≤ α) (hA : IsAccretiveMatrix A) : IsAccretiveMatrix (α • A) := by
  intro c; rw [smul_mulVec, dotProduct_smul, smul_eq_mul]; exact mul_nonneg hα (hA c)

/-- Accretivity of a square real matrix is invariant under matrix transposition. -/
theorem isAccretiveMatrix_transpose_iff {A : Matrix (Fin ndof) (Fin ndof) ℝ} :
    IsAccretiveMatrix Aᵀ ↔ IsAccretiveMatrix A := by
  simp_rw [isAccretiveMatrix_iff, quadForm_transpose_eq]

/-- Every skew-symmetric real matrix has identically vanishing quadratic form. -/
theorem quadForm_eq_zero_of_skewSymm {V : Matrix (Fin ndof) (Fin ndof) ℝ}
    (hV : Vᵀ = -V) (c : Fin ndof → ℝ) : c ⬝ᵥ (V *ᵥ c) = 0 := by
  have h := quadForm_transpose_eq V c
  rw [hV, neg_mulVec, dotProduct_neg] at h
  linarith

/-- Every skew-symmetric real matrix (`Vᵀ = -V`) is accretive. -/
theorem isAccretiveMatrix_of_skewSymm {V : Matrix (Fin ndof) (Fin ndof) ℝ}
    (hV : Vᵀ = -V) : IsAccretiveMatrix V := by
  intro c; rw [quadForm_eq_zero_of_skewSymm hV c]

/-- Every positive-semidefinite real matrix is accretive. -/
theorem isAccretiveMatrix_of_posSemidef {K : Matrix (Fin ndof) (Fin ndof) ℝ}
    (hK : K.PosSemidef) : IsAccretiveMatrix K := by
  intro c; simpa using hK.dotProduct_mulVec_nonneg c

/-- Every positive-definite real matrix is accretive. -/
theorem isAccretiveMatrix_of_posDef {M : Matrix (Fin ndof) (Fin ndof) ℝ}
    (hM : M.PosDef) : IsAccretiveMatrix M :=
  isAccretiveMatrix_of_posSemidef hM.posSemidef

private theorem isSymm_of_posSemidef {K : Matrix (Fin ndof) (Fin ndof) ℝ}
    (hK : K.PosSemidef) : K.IsSymm := by
  simpa [IsHermitian, IsSymm] using hK.isHermitian

private theorem isSymm_of_posDef {M : Matrix (Fin ndof) (Fin ndof) ℝ}
    (hM : M.PosDef) : M.IsSymm :=
  isSymm_of_posSemidef hM.posSemidef

/-- Implicit-Euler SUPG forward step matrix
`M + dt • V + (dt * κ) • K + (dt * τ) • S + τ • Vᵀ`. -/
def forwardStepMatrix (M V K S : Matrix (Fin ndof) (Fin ndof) ℝ) (dt κ τ : ℝ) :
    Matrix (Fin ndof) (Fin ndof) ℝ :=
  M + dt • V + (dt * κ) • K + (dt * τ) • S + τ • Vᵀ

theorem forwardStepMatrix_def (M V K S : Matrix (Fin ndof) (Fin ndof) ℝ) (dt κ τ : ℝ) :
    forwardStepMatrix M V K S dt κ τ =
      M + dt • V + (dt * κ) • K + (dt * τ) • S + τ • Vᵀ := by rfl

@[simp, grind =]
theorem forwardStepMatrix_apply (M V K S : Matrix (Fin ndof) (Fin ndof) ℝ) (dt κ τ : ℝ)
    (i j : Fin ndof) :
    forwardStepMatrix M V K S dt κ τ i j =
      M i j + dt * V i j + dt * κ * K i j + dt * τ * S i j + τ * V j i := by
  simp [forwardStepMatrix]

theorem forwardStepMatrix_zero_tau (M V K S : Matrix (Fin ndof) (Fin ndof) ℝ) (dt κ : ℝ) :
    forwardStepMatrix M V K S dt κ 0 = M + dt • V + (dt * κ) • K := by
  simp [forwardStepMatrix]

theorem forwardStepMatrix_zero_dt (M V K S : Matrix (Fin ndof) (Fin ndof) ℝ) (κ τ : ℝ) :
    forwardStepMatrix M V K S 0 κ τ = M + τ • Vᵀ := by
  simp [forwardStepMatrix]

/-- Petrov-Galerkin SUPG right-hand side test-mass matrix `M + τ • Vᵀ`. -/
def supgTestMass (M V : Matrix (Fin ndof) (Fin ndof) ℝ) (τ : ℝ) :
    Matrix (Fin ndof) (Fin ndof) ℝ :=
  M + τ • Vᵀ

theorem supgTestMass_def (M V : Matrix (Fin ndof) (Fin ndof) ℝ) (τ : ℝ) :
    supgTestMass M V τ = M + τ • Vᵀ := by rfl

@[simp, grind =]
theorem supgTestMass_apply (M V : Matrix (Fin ndof) (Fin ndof) ℝ) (τ : ℝ) (i j : Fin ndof) :
    supgTestMass M V τ i j = M i j + τ * V j i := by
  simp [supgTestMass]

theorem supgTestMass_zero_tau (M V : Matrix (Fin ndof) (Fin ndof) ℝ) :
    supgTestMass M V 0 = M := by
  simp [supgTestMass]

/-- Backward-Euler SUPG discrete adjoint step matrix
`M + dtBar • Vᵀ + (dtBar * κ) • K + (dtBar * τ) • Sᵀ + τ • V`. -/
def adjointStepMatrix (M V K S : Matrix (Fin ndof) (Fin ndof) ℝ) (dtBar κ τ : ℝ) :
    Matrix (Fin ndof) (Fin ndof) ℝ :=
  M + dtBar • Vᵀ + (dtBar * κ) • K + (dtBar * τ) • Sᵀ + τ • V

theorem adjointStepMatrix_def (M V K S : Matrix (Fin ndof) (Fin ndof) ℝ) (dtBar κ τ : ℝ) :
    adjointStepMatrix M V K S dtBar κ τ =
      M + dtBar • Vᵀ + (dtBar * κ) • K + (dtBar * τ) • Sᵀ + τ • V := by rfl

@[simp, grind =]
theorem adjointStepMatrix_apply (M V K S : Matrix (Fin ndof) (Fin ndof) ℝ) (dtBar κ τ : ℝ)
    (i j : Fin ndof) :
    adjointStepMatrix M V K S dtBar κ τ i j =
      M i j + dtBar * V j i + dtBar * κ * K i j + dtBar * τ * S j i + τ * V i j := by
  simp [adjointStepMatrix]

theorem adjointStepMatrix_zero_tau (M V K S : Matrix (Fin ndof) (Fin ndof) ℝ) (dtBar κ : ℝ) :
    adjointStepMatrix M V K S dtBar κ 0 = M + dtBar • Vᵀ + (dtBar * κ) • K := by
  simp [adjointStepMatrix]

theorem adjointStepMatrix_zero_dtBar (M V K S : Matrix (Fin ndof) (Fin ndof) ℝ) (κ τ : ℝ) :
    adjointStepMatrix M V K S 0 κ τ = M + τ • V := by
  simp [adjointStepMatrix]

/-- Exact transpose identity relating the SUPG right-hand side matrix `M + τ • Vᵀ` and the adjoint
state coupling matrix `M + τ • V` whenever `M` is symmetric. -/
theorem transpose_supgTestMass {M : Matrix (Fin ndof) (Fin ndof) ℝ} (hM : M.IsSymm)
    (V : Matrix (Fin ndof) (Fin ndof) ℝ) (τ : ℝ) :
    (supgTestMass M V τ)ᵀ = M + τ • V := by
  rw [supgTestMass_def, transpose_add, hM.eq, transpose_smul, transpose_transpose]

/-- Symmetric form `M + τ • V = (supgTestMass M V τ)ᵀ` when `M.IsSymm`. -/
theorem add_smul_eq_transpose_supgTestMass {M : Matrix (Fin ndof) (Fin ndof) ℝ} (hM : M.IsSymm)
    (V : Matrix (Fin ndof) (Fin ndof) ℝ) (τ : ℝ) :
    M + τ • V = (supgTestMass M V τ)ᵀ :=
  (transpose_supgTestMass hM V τ).symm

/-- Exact transpose symmetry between the forward and adjoint SUPG step matrices: when `M` and `K`
are symmetric and `dtBar = dt`, `adjointStepMatrix` equals `(forwardStepMatrix M V K S dt κ τ)ᵀ`. -/
theorem adjointStepMatrix_eq_transpose_forwardStepMatrix
    {M K : Matrix (Fin ndof) (Fin ndof) ℝ} (hM : M.IsSymm) (hK : K.IsSymm)
    (V S : Matrix (Fin ndof) (Fin ndof) ℝ) (dt κ τ : ℝ) :
    adjointStepMatrix M V K S dt κ τ = (forwardStepMatrix M V K S dt κ τ)ᵀ := by
  rw [forwardStepMatrix_def, adjointStepMatrix_def]
  simp only [transpose_add, transpose_smul, transpose_transpose, hM.eq, hK.eq]

/-- Converse transpose identity `(adjointStepMatrix M V K S dt κ τ)ᵀ = forwardStepMatrix ...` when
`M` and `K` are symmetric. -/
theorem transpose_adjointStepMatrix_eq_forwardStepMatrix
    {M K : Matrix (Fin ndof) (Fin ndof) ℝ} (hM : M.IsSymm) (hK : K.IsSymm)
    (V S : Matrix (Fin ndof) (Fin ndof) ℝ) (dt κ τ : ℝ) :
    (adjointStepMatrix M V K S dt κ τ)ᵀ = forwardStepMatrix M V K S dt κ τ := by
  rw [adjointStepMatrix_eq_transpose_forwardStepMatrix hM hK, transpose_transpose]

/-- Explicit decomposition of the quadratic form of `forwardStepMatrix`. -/
theorem quadForm_forwardStepMatrix (M V K S : Matrix (Fin ndof) (Fin ndof) ℝ) (dt κ τ : ℝ)
    (c : Fin ndof → ℝ) :
    c ⬝ᵥ (forwardStepMatrix M V K S dt κ τ *ᵥ c) =
      c ⬝ᵥ (M *ᵥ c) + (dt + τ) * (c ⬝ᵥ (V *ᵥ c)) +
        (dt * κ) * (c ⬝ᵥ (K *ᵥ c)) + (dt * τ) * (c ⬝ᵥ (S *ᵥ c)) := by
  rw [forwardStepMatrix_def]
  simp only [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
    quadForm_transpose_eq]
  ring

/-- Explicit decomposition of the quadratic form of `adjointStepMatrix`. -/
theorem quadForm_adjointStepMatrix (M V K S : Matrix (Fin ndof) (Fin ndof) ℝ) (dtBar κ τ : ℝ)
    (c : Fin ndof → ℝ) :
    c ⬝ᵥ (adjointStepMatrix M V K S dtBar κ τ *ᵥ c) =
      c ⬝ᵥ (M *ᵥ c) + (dtBar + τ) * (c ⬝ᵥ (V *ᵥ c)) +
        (dtBar * κ) * (c ⬝ᵥ (K *ᵥ c)) + (dtBar * τ) * (c ⬝ᵥ (S *ᵥ c)) := by
  rw [adjointStepMatrix_def]
  simp only [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
    quadForm_transpose_eq]
  ring

/-- Quadratic mass-coercivity of `forwardStepMatrix`: when `K`, `S`, and `V` are accretive and
`0 ≤ dt`, `0 ≤ κ`, `0 ≤ τ`, `c ⬝ᵥ (M *ᵥ c) ≤ c ⬝ᵥ (forwardStepMatrix M V K S dt κ τ *ᵥ c)`. -/
theorem quadForm_forwardStepMatrix_ge_mass (M : Matrix (Fin ndof) (Fin ndof) ℝ)
    {V K S : Matrix (Fin ndof) (Fin ndof) ℝ} {dt κ τ : ℝ}
    (hK : IsAccretiveMatrix K) (hS : IsAccretiveMatrix S) (hV : IsAccretiveMatrix V)
    (hdt : 0 ≤ dt) (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (c : Fin ndof → ℝ) :
    c ⬝ᵥ (M *ᵥ c) ≤ c ⬝ᵥ (forwardStepMatrix M V K S dt κ τ *ᵥ c) := by
  rw [quadForm_forwardStepMatrix]
  have h1 : 0 ≤ (dt + τ) * (c ⬝ᵥ (V *ᵥ c)) := mul_nonneg (add_nonneg hdt hτ) (hV c)
  have h2 : 0 ≤ (dt * κ) * (c ⬝ᵥ (K *ᵥ c)) := mul_nonneg (mul_nonneg hdt hκ) (hK c)
  have h3 : 0 ≤ (dt * τ) * (c ⬝ᵥ (S *ᵥ c)) := mul_nonneg (mul_nonneg hdt hτ) (hS c)
  linarith

/-- Quadratic mass-coercivity of `adjointStepMatrix`: when `K`, `S`, and `V` are accretive and
`0 ≤ dtBar`, `0 ≤ κ`, `0 ≤ τ`, `c ⬝ᵥ (M *ᵥ c) ≤ c ⬝ᵥ (adjointStepMatrix M V K S dtBar κ τ *ᵥ c)`. -/
theorem quadForm_adjointStepMatrix_ge_mass (M : Matrix (Fin ndof) (Fin ndof) ℝ)
    {V K S : Matrix (Fin ndof) (Fin ndof) ℝ} {dtBar κ τ : ℝ}
    (hK : IsAccretiveMatrix K) (hS : IsAccretiveMatrix S) (hV : IsAccretiveMatrix V)
    (hdt : 0 ≤ dtBar) (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (c : Fin ndof → ℝ) :
    c ⬝ᵥ (M *ᵥ c) ≤ c ⬝ᵥ (adjointStepMatrix M V K S dtBar κ τ *ᵥ c) := by
  rw [quadForm_adjointStepMatrix]
  have h1 : 0 ≤ (dtBar + τ) * (c ⬝ᵥ (V *ᵥ c)) := mul_nonneg (add_nonneg hdt hτ) (hV c)
  have h2 : 0 ≤ (dtBar * κ) * (c ⬝ᵥ (K *ᵥ c)) := mul_nonneg (mul_nonneg hdt hκ) (hK c)
  have h3 : 0 ≤ (dtBar * τ) * (c ⬝ᵥ (S *ᵥ c)) := mul_nonneg (mul_nonneg hdt hτ) (hS c)
  linarith

/-- Quadratic mass-coercivity of `supgTestMass M V τ` when `V` is accretive and `0 ≤ τ`. -/
theorem quadForm_supgTestMass_ge_mass (M : Matrix (Fin ndof) (Fin ndof) ℝ)
    {V : Matrix (Fin ndof) (Fin ndof) ℝ} {τ : ℝ}
    (hV : IsAccretiveMatrix V) (hτ : 0 ≤ τ) (c : Fin ndof → ℝ) :
    c ⬝ᵥ (M *ᵥ c) ≤ c ⬝ᵥ (supgTestMass M V τ *ᵥ c) := by
  rw [supgTestMass_def, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
    quadForm_transpose_eq]
  linarith [mul_nonneg hτ (hV c)]

/-- Any real square matrix whose quadratic form dominates that of a positive-definite matrix `M` is
invertible (`IsUnit`), even when `A` itself is nonsymmetric. -/
theorem isUnit_of_quadForm_ge_posDef {M A : Matrix (Fin ndof) (Fin ndof) ℝ}
    (hM : M.PosDef) (hcoerc : ∀ c : Fin ndof → ℝ, c ⬝ᵥ (M *ᵥ c) ≤ c ⬝ᵥ (A *ᵥ c)) :
    IsUnit A := by
  refine mulVec_injective_iff_isUnit.mp fun x y hxy ↦ ?_
  by_contra hne
  have hpos : 0 < (x - y) ⬝ᵥ (M *ᵥ (x - y)) := by
    simpa using hM.dotProduct_mulVec_pos (sub_ne_zero_of_ne hne)
  have hzero : (x - y) ⬝ᵥ (A *ᵥ (x - y)) = 0 := by
    rw [mulVec_sub, hxy, sub_self, dotProduct_zero]
  linarith [hcoerc (x - y)]

/-- Unconditional invertibility of `forwardStepMatrix` whenever `M` is positive definite, `K` is
positive semidefinite, `S` and `V` are accretive, and `0 ≤ dt`, `0 ≤ κ`, `0 ≤ τ`. -/
theorem isUnit_forwardStepMatrix {M V K S : Matrix (Fin ndof) (Fin ndof) ℝ} {dt κ τ : ℝ}
    (hM : M.PosDef) (hK : K.PosSemidef) (hS : IsAccretiveMatrix S) (hV : IsAccretiveMatrix V)
    (hdt : 0 ≤ dt) (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) :
    IsUnit (forwardStepMatrix M V K S dt κ τ) :=
  isUnit_of_quadForm_ge_posDef hM
    (quadForm_forwardStepMatrix_ge_mass M (isAccretiveMatrix_of_posSemidef hK) hS hV hdt hκ hτ)

/-- Unconditional invertibility of `adjointStepMatrix` whenever `M` is positive definite, `K` is
positive semidefinite, `S` and `V` are accretive, and `0 ≤ dtBar`, `0 ≤ κ`, `0 ≤ τ`. -/
theorem isUnit_adjointStepMatrix {M V K S : Matrix (Fin ndof) (Fin ndof) ℝ} {dtBar κ τ : ℝ}
    (hM : M.PosDef) (hK : K.PosSemidef) (hS : IsAccretiveMatrix S) (hV : IsAccretiveMatrix V)
    (hdt : 0 ≤ dtBar) (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) :
    IsUnit (adjointStepMatrix M V K S dtBar κ τ) :=
  isUnit_of_quadForm_ge_posDef hM
    (quadForm_adjointStepMatrix_ge_mass M (isAccretiveMatrix_of_posSemidef hK) hS hV hdt hκ hτ)

/-- Invertibility of `supgTestMass M V τ` whenever `M.PosDef`, `IsAccretiveMatrix V`, and
`0 ≤ τ`. -/
theorem isUnit_supgTestMass {M V : Matrix (Fin ndof) (Fin ndof) ℝ} {τ : ℝ}
    (hM : M.PosDef) (hV : IsAccretiveMatrix V) (hτ : 0 ≤ τ) :
    IsUnit (supgTestMass M V τ) :=
  isUnit_of_quadForm_ge_posDef hM (quadForm_supgTestMass_ge_mass M hV hτ)

/-- Invertibility of the adjoint state-coupling matrix `M + τ • V` whenever `M.PosDef`,
`IsAccretiveMatrix V`, and `0 ≤ τ`. -/
theorem isUnit_mass_add_smul_advection {M V : Matrix (Fin ndof) (Fin ndof) ℝ} {τ : ℝ}
    (hM : M.PosDef) (hV : IsAccretiveMatrix V) (hτ : 0 ≤ τ) :
    IsUnit (M + τ • V) := by
  refine isUnit_of_quadForm_ge_posDef hM fun c ↦ ?_
  rw [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  linarith [mul_nonneg hτ (hV c)]

/-- Transpose transfer of invertibility from `forwardStepMatrix` to `adjointStepMatrix` when `M` and
`K` are symmetric. -/
theorem isUnit_adjointStepMatrix_of_isUnit_forwardStepMatrix
    {M V K S : Matrix (Fin ndof) (Fin ndof) ℝ} {dt κ τ : ℝ}
    (hM : M.IsSymm) (hK : K.IsSymm) (hA : IsUnit (forwardStepMatrix M V K S dt κ τ)) :
    IsUnit (adjointStepMatrix M V K S dt κ τ) := by
  rw [adjointStepMatrix_eq_transpose_forwardStepMatrix hM hK, isUnit_iff_isUnit_det, det_transpose,
    ← isUnit_iff_isUnit_det]
  exact hA

private theorem mulVec_nonsing_inv_cancel {A : Matrix (Fin ndof) (Fin ndof) ℝ}
    (hA : IsUnit A) (v : Fin ndof → ℝ) : A *ᵥ (A⁻¹ *ᵥ v) = v := by
  rw [mulVec_mulVec, mul_nonsing_inv A (isUnit_iff_isUnit_det _ |>.mp hA), one_mulVec]

private theorem nonsing_inv_mulVec_cancel {A : Matrix (Fin ndof) (Fin ndof) ℝ}
    (hA : IsUnit A) (v : Fin ndof → ℝ) : A⁻¹ *ᵥ (A *ᵥ v) = v := by
  rw [mulVec_mulVec, nonsing_inv_mul A (isUnit_iff_isUnit_det _ |>.mp hA), one_mulVec]

end StepMatrices

/-! ### 2. Discrete Implicit-Euler SUPG Forward Problem, Observation, and PTO Operators -/

section ForwardProblem

variable {ndof NT Nobs : ℕ}

/-- Predicate that a discrete space-time trajectory `u : Fin (NT + 1) → Fin ndof → ℝ` solves the
implicit-Euler SUPG forward problem for source `m : Fin (NT + 1) → Fin ndof → ℝ` with homogeneous
initial condition `u 0 = 0`. -/
def IsDiscreteForwardSolution (M V K S : Matrix (Fin ndof) (Fin ndof) ℝ) (dt κ τ : ℝ)
    (m u : Fin (NT + 1) → Fin ndof → ℝ) : Prop :=
  u 0 = 0 ∧ ∀ n : Fin NT,
    forwardStepMatrix M V K S dt κ τ *ᵥ u n.succ =
      supgTestMass M V τ *ᵥ (u n.castSucc + dt • m n.castSucc)

theorem isDiscreteForwardSolution_def (M V K S : Matrix (Fin ndof) (Fin ndof) ℝ) (dt κ τ : ℝ)
    (m u : Fin (NT + 1) → Fin ndof → ℝ) :
    IsDiscreteForwardSolution M V K S dt κ τ m u =
      (u 0 = 0 ∧ ∀ n : Fin NT,
        forwardStepMatrix M V K S dt κ τ *ᵥ u n.succ =
          supgTestMass M V τ *ᵥ (u n.castSucc + dt • m n.castSucc)) := by rfl

@[simp, grind =]
theorem isDiscreteForwardSolution_iff {M V K S : Matrix (Fin ndof) (Fin ndof) ℝ} {dt κ τ : ℝ}
    {m u : Fin (NT + 1) → Fin ndof → ℝ} :
    IsDiscreteForwardSolution M V K S dt κ τ m u ↔
      u 0 = 0 ∧ ∀ n : Fin NT,
        forwardStepMatrix M V K S dt κ τ *ᵥ u n.succ =
          supgTestMass M V τ *ᵥ (u n.castSucc + dt • m n.castSucc) := by rfl

theorem isDiscreteForwardSolution_zero (M V K S : Matrix (Fin ndof) (Fin ndof) ℝ) (dt κ τ : ℝ) :
    IsDiscreteForwardSolution M V K S dt κ τ
      (0 : Fin (NT + 1) → Fin ndof → ℝ) (0 : Fin (NT + 1) → Fin ndof → ℝ) :=
  ⟨rfl, fun _ ↦ by simp⟩

theorem IsDiscreteForwardSolution.add {M V K S : Matrix (Fin ndof) (Fin ndof) ℝ} {dt κ τ : ℝ}
    {m₁ u₁ m₂ u₂ : Fin (NT + 1) → Fin ndof → ℝ}
    (h₁ : IsDiscreteForwardSolution M V K S dt κ τ m₁ u₁)
    (h₂ : IsDiscreteForwardSolution M V K S dt κ τ m₂ u₂) :
    IsDiscreteForwardSolution M V K S dt κ τ (m₁ + m₂) (u₁ + u₂) := by
  refine ⟨by simp [h₁.1, h₂.1], fun n ↦ ?_⟩
  change forwardStepMatrix M V K S dt κ τ *ᵥ (u₁ n.succ + u₂ n.succ) =
    supgTestMass M V τ *ᵥ ((u₁ n.castSucc + u₂ n.castSucc) + dt • (m₁ n.castSucc + m₂ n.castSucc))
  rw [mulVec_add, h₁.2 n, h₂.2 n, ← mulVec_add, smul_add]
  congr 1; abel

theorem IsDiscreteForwardSolution.smul {M V K S : Matrix (Fin ndof) (Fin ndof) ℝ} {dt κ τ : ℝ}
    {m u : Fin (NT + 1) → Fin ndof → ℝ} (c : ℝ)
    (h : IsDiscreteForwardSolution M V K S dt κ τ m u) :
    IsDiscreteForwardSolution M V K S dt κ τ (c • m) (c • u) := by
  refine ⟨by simp [h.1], fun n ↦ ?_⟩
  change forwardStepMatrix M V K S dt κ τ *ᵥ (c • u n.succ) =
    supgTestMass M V τ *ᵥ (c • u n.castSucc + dt • (c • m n.castSucc))
  rw [mulVec_smul, h.2 n, ← mulVec_smul, smul_add, smul_comm dt c]

/-- Recursive discrete forward trajectory `u : Fin (NT + 1) → Fin ndof → ℝ` defined by `u 0 = 0`
and step map `(forwardStepMatrix M V K S dt κ τ)⁻¹ *ᵥ (supgTestMass M V τ *ᵥ (u_n + dt • m_n))`. -/
def discreteForwardTrajectory (M V K S : Matrix (Fin ndof) (Fin ndof) ℝ) (dt κ τ : ℝ)
    (m : Fin (NT + 1) → Fin ndof → ℝ) : Fin (NT + 1) → Fin ndof → ℝ :=
  Fin.induction 0 fun n uPrev ↦
    (forwardStepMatrix M V K S dt κ τ)⁻¹ *ᵥ (supgTestMass M V τ *ᵥ (uPrev + dt • m n.castSucc))

theorem discreteForwardTrajectory_def (M V K S : Matrix (Fin ndof) (Fin ndof) ℝ) (dt κ τ : ℝ)
    (m : Fin (NT + 1) → Fin ndof → ℝ) :
    discreteForwardTrajectory M V K S dt κ τ m =
      Fin.induction 0 fun n uPrev ↦
        (forwardStepMatrix M V K S dt κ τ)⁻¹ *ᵥ
          (supgTestMass M V τ *ᵥ (uPrev + dt • m n.castSucc)) := by rfl

@[simp, grind =]
theorem discreteForwardTrajectory_zero (M V K S : Matrix (Fin ndof) (Fin ndof) ℝ) (dt κ τ : ℝ)
    (m : Fin (NT + 1) → Fin ndof → ℝ) :
    discreteForwardTrajectory M V K S dt κ τ m 0 = 0 :=
  Fin.induction_zero _ _

@[simp, grind =]
theorem discreteForwardTrajectory_succ (M V K S : Matrix (Fin ndof) (Fin ndof) ℝ) (dt κ τ : ℝ)
    (m : Fin (NT + 1) → Fin ndof → ℝ) (n : Fin NT) :
    discreteForwardTrajectory M V K S dt κ τ m n.succ =
      (forwardStepMatrix M V K S dt κ τ)⁻¹ *ᵥ
        (supgTestMass M V τ *ᵥ
          (discreteForwardTrajectory M V K S dt κ τ m n.castSucc + dt • m n.castSucc)) :=
  Fin.induction_succ _ _ n

/-- When `forwardStepMatrix M V K S dt κ τ` is invertible, `discreteForwardTrajectory` solves the
discrete implicit-Euler SUPG forward problem. -/
theorem isDiscreteForwardSolution_discreteForwardTrajectory
    {M V K S : Matrix (Fin ndof) (Fin ndof) ℝ} {dt κ τ : ℝ}
    (hA : IsUnit (forwardStepMatrix M V K S dt κ τ))
    (m : Fin (NT + 1) → Fin ndof → ℝ) :
    IsDiscreteForwardSolution M V K S dt κ τ m (discreteForwardTrajectory M V K S dt κ τ m) := by
  refine ⟨discreteForwardTrajectory_zero M V K S dt κ τ m, fun n ↦ ?_⟩
  rw [discreteForwardTrajectory_succ, mulVec_nonsing_inv_cancel hA]

/-- Uniqueness of the discrete forward trajectory when `forwardStepMatrix` is invertible. -/
theorem eq_discreteForwardTrajectory_of_isDiscreteForwardSolution
    {M V K S : Matrix (Fin ndof) (Fin ndof) ℝ} {dt κ τ : ℝ}
    (hA : IsUnit (forwardStepMatrix M V K S dt κ τ))
    {m u : Fin (NT + 1) → Fin ndof → ℝ}
    (hu : IsDiscreteForwardSolution M V K S dt κ τ m u) :
    u = discreteForwardTrajectory M V K S dt κ τ m := by
  funext k
  induction k using Fin.induction with
  | zero => rw [hu.1, discreteForwardTrajectory_zero]
  | succ n ih =>
    have hstep := congrArg ((forwardStepMatrix M V K S dt κ τ)⁻¹ *ᵥ ·) (hu.2 n)
    rw [nonsing_inv_mulVec_cancel hA, ih] at hstep
    rw [hstep, discreteForwardTrajectory_succ]

/-- Characterization of `IsDiscreteForwardSolution` as equality with `discreteForwardTrajectory`. -/
theorem isDiscreteForwardSolution_iff_eq_discreteForwardTrajectory
    {M V K S : Matrix (Fin ndof) (Fin ndof) ℝ} {dt κ τ : ℝ}
    (hA : IsUnit (forwardStepMatrix M V K S dt κ τ))
    {m u : Fin (NT + 1) → Fin ndof → ℝ} :
    IsDiscreteForwardSolution M V K S dt κ τ m u ↔
      u = discreteForwardTrajectory M V K S dt κ τ m :=
  ⟨eq_discreteForwardTrajectory_of_isDiscreteForwardSolution hA,
    fun h ↦ h ▸ isDiscreteForwardSolution_discreteForwardTrajectory hA m⟩

/-- Existence and uniqueness of a discrete implicit-Euler SUPG forward solution whenever
`forwardStepMatrix M V K S dt κ τ` is invertible. -/
theorem existsUnique_isDiscreteForwardSolution
    {M V K S : Matrix (Fin ndof) (Fin ndof) ℝ} {dt κ τ : ℝ}
    (hA : IsUnit (forwardStepMatrix M V K S dt κ τ))
    (m : Fin (NT + 1) → Fin ndof → ℝ) :
    ∃! u : Fin (NT + 1) → Fin ndof → ℝ, IsDiscreteForwardSolution M V K S dt κ τ m u :=
  ⟨discreteForwardTrajectory M V K S dt κ τ m,
    isDiscreteForwardSolution_discreteForwardTrajectory hA m,
    fun _ hu ↦ eq_discreteForwardTrajectory_of_isDiscreteForwardSolution hA hu⟩

/-- Unconditional existence and uniqueness of a discrete forward solution under positive-definite
mass matrix, positive-semidefinite stiffness matrix, and accretive advection and SUPG matrices. -/
theorem existsUnique_isDiscreteForwardSolution_of_posDef
    {M V K S : Matrix (Fin ndof) (Fin ndof) ℝ} {dt κ τ : ℝ}
    (hM : M.PosDef) (hK : K.PosSemidef) (hS : IsAccretiveMatrix S) (hV : IsAccretiveMatrix V)
    (hdt : 0 ≤ dt) (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (m : Fin (NT + 1) → Fin ndof → ℝ) :
    ∃! u : Fin (NT + 1) → Fin ndof → ℝ, IsDiscreteForwardSolution M V K S dt κ τ m u :=
  existsUnique_isDiscreteForwardSolution (isUnit_forwardStepMatrix hM hK hS hV hdt hκ hτ) m

/-- Strict temporal causality of `discreteForwardTrajectory`: the state at step `k` depends only on
source values `m j` at strictly earlier time indices `j.1 < k.1`. -/
theorem discreteForwardTrajectory_congr_lt (M V K S : Matrix (Fin ndof) (Fin ndof) ℝ) (dt κ τ : ℝ)
    {m₁ m₂ : Fin (NT + 1) → Fin ndof → ℝ} (k : Fin (NT + 1))
    (hm : ∀ j : Fin (NT + 1), j.1 < k.1 → m₁ j = m₂ j) :
    discreteForwardTrajectory M V K S dt κ τ m₁ k =
      discreteForwardTrajectory M V K S dt κ τ m₂ k := by
  induction k using Fin.induction with
  | zero => simp
  | succ n ih =>
    have hprev := ih fun j hj ↦ hm j (Nat.lt_succ_of_lt (by simpa [Fin.val_castSucc] using hj))
    have hcur := hm n.castSucc (by simp [Fin.val_castSucc])
    simp [hprev, hcur]

/-- Changing the terminal source component `m (Fin.last NT)` leaves `discreteForwardTrajectory`
unchanged at all discrete time steps `0, ..., NT`. -/
theorem discreteForwardTrajectory_congr_ne_last (M V K S : Matrix (Fin ndof) (Fin ndof) ℝ)
    (dt κ τ : ℝ) {m₁ m₂ : Fin (NT + 1) → Fin ndof → ℝ}
    (hm : ∀ n : Fin NT, m₁ n.castSucc = m₂ n.castSucc) :
    discreteForwardTrajectory M V K S dt κ τ m₁ =
      discreteForwardTrajectory M V K S dt κ τ m₂ := by
  funext k
  refine discreteForwardTrajectory_congr_lt M V K S dt κ τ k fun j hj ↦ ?_
  have hj_lt : j.1 < NT := lt_of_lt_of_le hj (Nat.le_of_lt_succ k.2)
  have hj_eq : j = (⟨j.1, hj_lt⟩ : Fin NT).castSucc := by ext; rfl
  rw [hj_eq]
  exact hm ⟨j.1, hj_lt⟩

@[simp]
theorem discreteForwardTrajectory_zero_source (M V K S : Matrix (Fin ndof) (Fin ndof) ℝ)
    (dt κ τ : ℝ) :
    discreteForwardTrajectory M V K S dt κ τ (0 : Fin (NT + 1) → Fin ndof → ℝ) = 0 := by
  funext k
  induction k using Fin.induction with
  | zero => simp
  | succ n ih =>
    change discreteForwardTrajectory M V K S dt κ τ 0 n.succ = 0
    simp [ih]

theorem discreteForwardTrajectory_add (M V K S : Matrix (Fin ndof) (Fin ndof) ℝ) (dt κ τ : ℝ)
    (m₁ m₂ : Fin (NT + 1) → Fin ndof → ℝ) :
    discreteForwardTrajectory M V K S dt κ τ (m₁ + m₂) =
      discreteForwardTrajectory M V K S dt κ τ m₁ +
        discreteForwardTrajectory M V K S dt κ τ m₂ := by
  funext k
  induction k using Fin.induction with
  | zero => simp
  | succ n ih =>
    change discreteForwardTrajectory M V K S dt κ τ (m₁ + m₂) n.succ =
      discreteForwardTrajectory M V K S dt κ τ m₁ n.succ +
        discreteForwardTrajectory M V K S dt κ τ m₂ n.succ
    rw [discreteForwardTrajectory_succ, discreteForwardTrajectory_succ,
      discreteForwardTrajectory_succ, ih]
    simp only [Pi.add_apply, smul_add, ← mulVec_add]
    congr 2; abel

theorem discreteForwardTrajectory_smul (M V K S : Matrix (Fin ndof) (Fin ndof) ℝ) (dt κ τ : ℝ)
    (c : ℝ) (m : Fin (NT + 1) → Fin ndof → ℝ) :
    discreteForwardTrajectory M V K S dt κ τ (c • m) =
      c • discreteForwardTrajectory M V K S dt κ τ m := by
  funext k
  induction k using Fin.induction with
  | zero => simp
  | succ n ih =>
    change discreteForwardTrajectory M V K S dt κ τ (c • m) n.succ =
      c • discreteForwardTrajectory M V K S dt κ τ m n.succ
    rw [discreteForwardTrajectory_succ, discreteForwardTrajectory_succ, ih]
    simp only [Pi.smul_apply, smul_comm dt c, ← smul_add, mulVec_smul]

/-- Discrete parameter-to-state linear operator `𝒦^h` mapping a discrete space-time source
`m : Fin (NT + 1) → Fin ndof → ℝ` to `discreteForwardTrajectory M V K S dt κ τ m`. -/
def discreteForwardLM (M V K S : Matrix (Fin ndof) (Fin ndof) ℝ) (dt κ τ : ℝ) (NT : ℕ) :
    (Fin (NT + 1) → Fin ndof → ℝ) →ₗ[ℝ] (Fin (NT + 1) → Fin ndof → ℝ) where
  toFun := discreteForwardTrajectory M V K S dt κ τ
  map_add' := discreteForwardTrajectory_add M V K S dt κ τ
  map_smul' := discreteForwardTrajectory_smul M V K S dt κ τ

theorem discreteForwardLM_def (M V K S : Matrix (Fin ndof) (Fin ndof) ℝ) (dt κ τ : ℝ) (NT : ℕ) :
    (discreteForwardLM M V K S dt κ τ NT :
      (Fin (NT + 1) → Fin ndof → ℝ) → (Fin (NT + 1) → Fin ndof → ℝ)) =
      discreteForwardTrajectory M V K S dt κ τ := by rfl

@[simp, grind =]
theorem discreteForwardLM_apply (M V K S : Matrix (Fin ndof) (Fin ndof) ℝ) (dt κ τ : ℝ)
    (NT : ℕ) (m : Fin (NT + 1) → Fin ndof → ℝ) :
    discreteForwardLM M V K S dt κ τ NT m = discreteForwardTrajectory M V K S dt κ τ m := by rfl

theorem isDiscreteForwardSolution_discreteForwardLM
    {M V K S : Matrix (Fin ndof) (Fin ndof) ℝ} {dt κ τ : ℝ}
    (hA : IsUnit (forwardStepMatrix M V K S dt κ τ)) (m : Fin (NT + 1) → Fin ndof → ℝ) :
    IsDiscreteForwardSolution M V K S dt κ τ m (discreteForwardLM M V K S dt κ τ NT m) :=
  isDiscreteForwardSolution_discreteForwardTrajectory hA m

/-- A source supported solely at `Fin.last NT` produces the zero forward state. -/
theorem discreteForwardLM_single_last (M V K S : Matrix (Fin ndof) (Fin ndof) ℝ) (dt κ τ : ℝ)
    (NT : ℕ) (v : Fin ndof → ℝ) :
    discreteForwardLM M V K S dt κ τ NT (Pi.single (Fin.last NT) v) = 0 := by
  rw [discreteForwardLM_apply, ← discreteForwardTrajectory_zero_source M V K S dt κ τ]
  refine discreteForwardTrajectory_congr_ne_last M V K S dt κ τ fun n ↦ ?_
  simp [(Fin.castSucc_lt_last n).ne]

/-- Discrete space-time observation linear operator `ℬ^h` evaluating finite-element projected sensor
kernels `ηProj : Fin Nobs → Fin NT → Fin ndof → ℝ` against positive-step states `u k.succ` via the
mass matrix `M`. -/
def discreteObsLM (M : Matrix (Fin ndof) (Fin ndof) ℝ)
    (ηProj : Fin Nobs → Fin NT → Fin ndof → ℝ) :
    (Fin (NT + 1) → Fin ndof → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin Nobs) where
  toFun u := WithLp.toLp 2 fun i ↦ ∑ k : Fin NT, u k.succ ⬝ᵥ (M *ᵥ ηProj i k)
  map_add' u₁ u₂ := by ext i; simp [add_dotProduct, Finset.sum_add_distrib]
  map_smul' c u := by ext i; simp [smul_dotProduct, Finset.mul_sum]

theorem discreteObsLM_def (M : Matrix (Fin ndof) (Fin ndof) ℝ)
    (ηProj : Fin Nobs → Fin NT → Fin ndof → ℝ) (u : Fin (NT + 1) → Fin ndof → ℝ) :
    discreteObsLM M ηProj u =
      WithLp.toLp 2 (fun i ↦ ∑ k : Fin NT, u k.succ ⬝ᵥ (M *ᵥ ηProj i k)) := by rfl

@[simp, grind =]
theorem discreteObsLM_apply (M : Matrix (Fin ndof) (Fin ndof) ℝ)
    (ηProj : Fin Nobs → Fin NT → Fin ndof → ℝ)
    (u : Fin (NT + 1) → Fin ndof → ℝ) (i : Fin Nobs) :
    discreteObsLM M ηProj u i = ∑ k : Fin NT, u k.succ ⬝ᵥ (M *ᵥ ηProj i k) := by rfl

/-- Discrete parameter-to-observable linear operator `ℱ^h = ℬ^h ∘ 𝒦^h`. -/
def discretePtoLM (M V K S : Matrix (Fin ndof) (Fin ndof) ℝ) (dt κ τ : ℝ)
    (ηProj : Fin Nobs → Fin NT → Fin ndof → ℝ) :
    (Fin (NT + 1) → Fin ndof → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin Nobs) :=
  (discreteObsLM M ηProj).comp (discreteForwardLM M V K S dt κ τ NT)

theorem discretePtoLM_def (M V K S : Matrix (Fin ndof) (Fin ndof) ℝ) (dt κ τ : ℝ)
    (ηProj : Fin Nobs → Fin NT → Fin ndof → ℝ) :
    discretePtoLM M V K S dt κ τ ηProj =
      (discreteObsLM M ηProj).comp (discreteForwardLM M V K S dt κ τ NT) := by rfl

@[simp, grind =]
theorem discretePtoLM_apply (M V K S : Matrix (Fin ndof) (Fin ndof) ℝ) (dt κ τ : ℝ)
    (ηProj : Fin Nobs → Fin NT → Fin ndof → ℝ)
    (m : Fin (NT + 1) → Fin ndof → ℝ) (i : Fin Nobs) :
    discretePtoLM M V K S dt κ τ ηProj m i =
      ∑ k : Fin NT, discreteForwardTrajectory M V K S dt κ τ m k.succ ⬝ᵥ (M *ᵥ ηProj i k) := by
  rfl

theorem discretePtoLM_eq_comp_apply (M V K S : Matrix (Fin ndof) (Fin ndof) ℝ) (dt κ τ : ℝ)
    (ηProj : Fin Nobs → Fin NT → Fin ndof → ℝ) (m : Fin (NT + 1) → Fin ndof → ℝ) :
    discretePtoLM M V K S dt κ τ ηProj m =
      discreteObsLM M ηProj (discreteForwardLM M V K S dt κ τ NT m) := by rfl

/-- A source impulse at the terminal step `Fin.last NT` lies in the kernel of `discretePtoLM`. -/
theorem discretePtoLM_single_last (M V K S : Matrix (Fin ndof) (Fin ndof) ℝ) (dt κ τ : ℝ)
    (ηProj : Fin Nobs → Fin NT → Fin ndof → ℝ) (v : Fin ndof → ℝ) :
    discretePtoLM M V K S dt κ τ ηProj (Pi.single (Fin.last NT) v) = 0 := by
  rw [discretePtoLM_eq_comp_apply, discreteForwardLM_single_last, map_zero]

/-- Continuity of the finite-dimensional linear map `discretePtoLM`. -/
theorem continuous_discretePtoLM (M V K S : Matrix (Fin ndof) (Fin ndof) ℝ) (dt κ τ : ℝ)
    (ηProj : Fin Nobs → Fin NT → Fin ndof → ℝ) :
    Continuous (discretePtoLM M V K S dt κ τ ηProj) :=
  (discretePtoLM M V K S dt κ τ ηProj).continuous_of_finiteDimensional

end ForwardProblem

/-! ### 3. Discrete SUPG Adjoint Problem and Misfit-to-Adjoint Operators -/

section AdjointProblem

variable {ndof NT Nobs : ℕ}

/-- Space-time nodal misfit forcing `yField n = ∑ i, yMisfit i • ηProj i n` entering step `n` of the
discrete adjoint system. -/
def adjointNodalMisfit (ηProj : Fin Nobs → Fin NT → Fin ndof → ℝ)
    (yMisfit : EuclideanSpace ℝ (Fin Nobs)) : Fin NT → Fin ndof → ℝ :=
  fun n ↦ ∑ i : Fin Nobs, yMisfit i • ηProj i n

theorem adjointNodalMisfit_def (ηProj : Fin Nobs → Fin NT → Fin ndof → ℝ)
    (yMisfit : EuclideanSpace ℝ (Fin Nobs)) :
    adjointNodalMisfit ηProj yMisfit = fun n ↦ ∑ i : Fin Nobs, yMisfit i • ηProj i n := by rfl

@[simp, grind =]
theorem adjointNodalMisfit_apply (ηProj : Fin Nobs → Fin NT → Fin ndof → ℝ)
    (yMisfit : EuclideanSpace ℝ (Fin Nobs)) (n : Fin NT) :
    adjointNodalMisfit ηProj yMisfit n = ∑ i : Fin Nobs, yMisfit i • ηProj i n := by rfl

theorem adjointNodalMisfit_apply_node (ηProj : Fin Nobs → Fin NT → Fin ndof → ℝ)
    (yMisfit : EuclideanSpace ℝ (Fin Nobs)) (n : Fin NT) (j : Fin ndof) :
    adjointNodalMisfit ηProj yMisfit n j = ∑ i : Fin Nobs, yMisfit i * ηProj i n j := by
  simp [adjointNodalMisfit]

@[simp]
theorem adjointNodalMisfit_zero (ηProj : Fin Nobs → Fin NT → Fin ndof → ℝ) :
    adjointNodalMisfit ηProj 0 = 0 := by
  ext n j; simp

theorem adjointNodalMisfit_add (ηProj : Fin Nobs → Fin NT → Fin ndof → ℝ)
    (y₁ y₂ : EuclideanSpace ℝ (Fin Nobs)) :
    adjointNodalMisfit ηProj (y₁ + y₂) =
      adjointNodalMisfit ηProj y₁ + adjointNodalMisfit ηProj y₂ := by
  ext n j; simp [add_mul, Finset.sum_add_distrib]

theorem adjointNodalMisfit_smul (ηProj : Fin Nobs → Fin NT → Fin ndof → ℝ)
    (c : ℝ) (y : EuclideanSpace ℝ (Fin Nobs)) :
    adjointNodalMisfit ηProj (c • y) = c • adjointNodalMisfit ηProj y := by
  ext n j; simp [mul_assoc, Finset.mul_sum]

/-- Inner product of `discreteObsLM M ηProj u` with `yMisfit` expressed as a space-time nodal sum
against `M *ᵥ adjointNodalMisfit ηProj yMisfit k`. -/
theorem discreteObsLM_inner_eq (M : Matrix (Fin ndof) (Fin ndof) ℝ)
    (ηProj : Fin Nobs → Fin NT → Fin ndof → ℝ)
    (u : Fin (NT + 1) → Fin ndof → ℝ) (yMisfit : EuclideanSpace ℝ (Fin Nobs)) :
    ⟪discreteObsLM M ηProj u, yMisfit⟫_ℝ =
      ∑ k : Fin NT, u k.succ ⬝ᵥ (M *ᵥ adjointNodalMisfit ηProj yMisfit k) := by
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, discreteObsLM_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [adjointNodalMisfit_apply, mulVec_sum, dotProduct_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [mulVec_smul, dotProduct_smul, smul_eq_mul]

/-- Predicate that `q : Fin (NT + 1) → Fin ndof → ℝ` solves the backward-in-time discrete SUPG
adjoint problem with terminal condition `q (Fin.last NT) = 0`. -/
def IsDiscreteAdjointSolution (M V K S : Matrix (Fin ndof) (Fin ndof) ℝ) (dtBar κ τ : ℝ)
    (yField : Fin NT → Fin ndof → ℝ) (q : Fin (NT + 1) → Fin ndof → ℝ) : Prop :=
  q (Fin.last NT) = 0 ∧ ∀ n : Fin NT,
    adjointStepMatrix M V K S dtBar κ τ *ᵥ q n.castSucc =
      (M + τ • V) *ᵥ q n.succ + M *ᵥ yField n

theorem isDiscreteAdjointSolution_def (M V K S : Matrix (Fin ndof) (Fin ndof) ℝ) (dtBar κ τ : ℝ)
    (yField : Fin NT → Fin ndof → ℝ) (q : Fin (NT + 1) → Fin ndof → ℝ) :
    IsDiscreteAdjointSolution M V K S dtBar κ τ yField q =
      (q (Fin.last NT) = 0 ∧ ∀ n : Fin NT,
        adjointStepMatrix M V K S dtBar κ τ *ᵥ q n.castSucc =
          (M + τ • V) *ᵥ q n.succ + M *ᵥ yField n) := by rfl

@[simp, grind =]
theorem isDiscreteAdjointSolution_iff {M V K S : Matrix (Fin ndof) (Fin ndof) ℝ} {dtBar κ τ : ℝ}
    {yField : Fin NT → Fin ndof → ℝ} {q : Fin (NT + 1) → Fin ndof → ℝ} :
    IsDiscreteAdjointSolution M V K S dtBar κ τ yField q ↔
      q (Fin.last NT) = 0 ∧ ∀ n : Fin NT,
        adjointStepMatrix M V K S dtBar κ τ *ᵥ q n.castSucc =
          (M + τ • V) *ᵥ q n.succ + M *ᵥ yField n := by rfl

theorem isDiscreteAdjointSolution_zero (M V K S : Matrix (Fin ndof) (Fin ndof) ℝ) (dtBar κ τ : ℝ) :
    IsDiscreteAdjointSolution M V K S dtBar κ τ
      (0 : Fin NT → Fin ndof → ℝ) (0 : Fin (NT + 1) → Fin ndof → ℝ) :=
  ⟨rfl, fun _ ↦ by simp⟩

/-- Backward-recursive discrete adjoint trajectory `q : Fin (NT + 1) → Fin ndof → ℝ` initialized at
`q (Fin.last NT) = 0` and marched backward via `(adjointStepMatrix M V K S dtBar κ τ)⁻¹`. -/
def discreteAdjointTrajectory (M V K S : Matrix (Fin ndof) (Fin ndof) ℝ) (dtBar κ τ : ℝ)
    (yField : Fin NT → Fin ndof → ℝ) : Fin (NT + 1) → Fin ndof → ℝ :=
  Fin.reverseInduction 0 fun n qNext ↦
    (adjointStepMatrix M V K S dtBar κ τ)⁻¹ *ᵥ ((M + τ • V) *ᵥ qNext + M *ᵥ yField n)

theorem discreteAdjointTrajectory_def (M V K S : Matrix (Fin ndof) (Fin ndof) ℝ) (dtBar κ τ : ℝ)
    (yField : Fin NT → Fin ndof → ℝ) :
    discreteAdjointTrajectory M V K S dtBar κ τ yField =
      Fin.reverseInduction 0 fun n qNext ↦
        (adjointStepMatrix M V K S dtBar κ τ)⁻¹ *ᵥ
          ((M + τ • V) *ᵥ qNext + M *ᵥ yField n) := by rfl

@[simp, grind =]
theorem discreteAdjointTrajectory_last (M V K S : Matrix (Fin ndof) (Fin ndof) ℝ) (dtBar κ τ : ℝ)
    (yField : Fin NT → Fin ndof → ℝ) :
    discreteAdjointTrajectory M V K S dtBar κ τ yField (Fin.last NT) = 0 :=
  Fin.reverseInduction_last

@[simp, grind =]
theorem discreteAdjointTrajectory_castSucc (M V K S : Matrix (Fin ndof) (Fin ndof) ℝ)
    (dtBar κ τ : ℝ) (yField : Fin NT → Fin ndof → ℝ) (n : Fin NT) :
    discreteAdjointTrajectory M V K S dtBar κ τ yField n.castSucc =
      (adjointStepMatrix M V K S dtBar κ τ)⁻¹ *ᵥ
        ((M + τ • V) *ᵥ discreteAdjointTrajectory M V K S dtBar κ τ yField n.succ +
          M *ᵥ yField n) :=
  Fin.reverseInduction_castSucc n

/-- When `adjointStepMatrix M V K S dtBar κ τ` is invertible, `discreteAdjointTrajectory` solves the
discrete SUPG adjoint problem. -/
theorem isDiscreteAdjointSolution_discreteAdjointTrajectory
    {M V K S : Matrix (Fin ndof) (Fin ndof) ℝ} {dtBar κ τ : ℝ}
    (hAdj : IsUnit (adjointStepMatrix M V K S dtBar κ τ))
    (yField : Fin NT → Fin ndof → ℝ) :
    IsDiscreteAdjointSolution M V K S dtBar κ τ yField
      (discreteAdjointTrajectory M V K S dtBar κ τ yField) := by
  refine ⟨discreteAdjointTrajectory_last M V K S dtBar κ τ yField, fun n ↦ ?_⟩
  rw [discreteAdjointTrajectory_castSucc, mulVec_nonsing_inv_cancel hAdj]

/-- Uniqueness of `discreteAdjointTrajectory` when `adjointStepMatrix` is invertible. -/
theorem eq_discreteAdjointTrajectory_of_isDiscreteAdjointSolution
    {M V K S : Matrix (Fin ndof) (Fin ndof) ℝ} {dtBar κ τ : ℝ}
    (hAdj : IsUnit (adjointStepMatrix M V K S dtBar κ τ))
    {yField : Fin NT → Fin ndof → ℝ} {q : Fin (NT + 1) → Fin ndof → ℝ}
    (hq : IsDiscreteAdjointSolution M V K S dtBar κ τ yField q) :
    q = discreteAdjointTrajectory M V K S dtBar κ τ yField := by
  funext k
  induction k using Fin.reverseInduction with
  | last => rw [hq.1, discreteAdjointTrajectory_last]
  | cast n ih =>
    have hstep := congrArg ((adjointStepMatrix M V K S dtBar κ τ)⁻¹ *ᵥ ·) (hq.2 n)
    rw [nonsing_inv_mulVec_cancel hAdj, ih] at hstep
    rw [hstep, discreteAdjointTrajectory_castSucc]

/-- Characterization of `IsDiscreteAdjointSolution` as equality with `discreteAdjointTrajectory`. -/
theorem isDiscreteAdjointSolution_iff_eq_discreteAdjointTrajectory
    {M V K S : Matrix (Fin ndof) (Fin ndof) ℝ} {dtBar κ τ : ℝ}
    (hAdj : IsUnit (adjointStepMatrix M V K S dtBar κ τ))
    {yField : Fin NT → Fin ndof → ℝ} {q : Fin (NT + 1) → Fin ndof → ℝ} :
    IsDiscreteAdjointSolution M V K S dtBar κ τ yField q ↔
      q = discreteAdjointTrajectory M V K S dtBar κ τ yField :=
  ⟨eq_discreteAdjointTrajectory_of_isDiscreteAdjointSolution hAdj,
    fun h ↦ h ▸ isDiscreteAdjointSolution_discreteAdjointTrajectory hAdj yField⟩

/-- Existence and uniqueness of a discrete SUPG adjoint solution whenever `adjointStepMatrix` is
invertible. -/
theorem existsUnique_isDiscreteAdjointSolution
    {M V K S : Matrix (Fin ndof) (Fin ndof) ℝ} {dtBar κ τ : ℝ}
    (hAdj : IsUnit (adjointStepMatrix M V K S dtBar κ τ))
    (yField : Fin NT → Fin ndof → ℝ) :
    ∃! q : Fin (NT + 1) → Fin ndof → ℝ, IsDiscreteAdjointSolution M V K S dtBar κ τ yField q :=
  ⟨discreteAdjointTrajectory M V K S dtBar κ τ yField,
    isDiscreteAdjointSolution_discreteAdjointTrajectory hAdj yField,
    fun _ hq ↦ eq_discreteAdjointTrajectory_of_isDiscreteAdjointSolution hAdj hq⟩

/-- Unconditional existence and uniqueness of a discrete SUPG adjoint solution under
positive-definite `M`, positive-semidefinite `K`, and accretive `S` and `V`. -/
theorem existsUnique_isDiscreteAdjointSolution_of_posDef
    {M V K S : Matrix (Fin ndof) (Fin ndof) ℝ} {dtBar κ τ : ℝ}
    (hM : M.PosDef) (hK : K.PosSemidef) (hS : IsAccretiveMatrix S) (hV : IsAccretiveMatrix V)
    (hdt : 0 ≤ dtBar) (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (yField : Fin NT → Fin ndof → ℝ) :
    ∃! q : Fin (NT + 1) → Fin ndof → ℝ, IsDiscreteAdjointSolution M V K S dtBar κ τ yField q :=
  existsUnique_isDiscreteAdjointSolution (isUnit_adjointStepMatrix hM hK hS hV hdt hκ hτ) yField

@[simp]
theorem discreteAdjointTrajectory_zero_rhs (M V K S : Matrix (Fin ndof) (Fin ndof) ℝ)
    (dtBar κ τ : ℝ) :
    discreteAdjointTrajectory M V K S dtBar κ τ (0 : Fin NT → Fin ndof → ℝ) = 0 := by
  funext k
  induction k using Fin.reverseInduction with
  | last => simp
  | cast n ih =>
    change discreteAdjointTrajectory M V K S dtBar κ τ 0 n.castSucc = 0
    simp [ih]

theorem discreteAdjointTrajectory_add (M V K S : Matrix (Fin ndof) (Fin ndof) ℝ) (dtBar κ τ : ℝ)
    (y₁ y₂ : Fin NT → Fin ndof → ℝ) :
    discreteAdjointTrajectory M V K S dtBar κ τ (y₁ + y₂) =
      discreteAdjointTrajectory M V K S dtBar κ τ y₁ +
        discreteAdjointTrajectory M V K S dtBar κ τ y₂ := by
  funext k
  induction k using Fin.reverseInduction with
  | last => simp
  | cast n ih =>
    change discreteAdjointTrajectory M V K S dtBar κ τ (y₁ + y₂) n.castSucc =
      discreteAdjointTrajectory M V K S dtBar κ τ y₁ n.castSucc +
        discreteAdjointTrajectory M V K S dtBar κ τ y₂ n.castSucc
    rw [discreteAdjointTrajectory_castSucc, discreteAdjointTrajectory_castSucc,
      discreteAdjointTrajectory_castSucc, ih]
    change (adjointStepMatrix M V K S dtBar κ τ)⁻¹ *ᵥ
        ((M + τ • V) *ᵥ
            (discreteAdjointTrajectory M V K S dtBar κ τ y₁ n.succ +
              discreteAdjointTrajectory M V K S dtBar κ τ y₂ n.succ) +
          M *ᵥ (y₁ n + y₂ n)) = _
    rw [mulVec_add (M + τ • V), mulVec_add M,
      ← mulVec_add (adjointStepMatrix M V K S dtBar κ τ)⁻¹]
    congr 1; abel

theorem discreteAdjointTrajectory_smul (M V K S : Matrix (Fin ndof) (Fin ndof) ℝ) (dtBar κ τ : ℝ)
    (c : ℝ) (yField : Fin NT → Fin ndof → ℝ) :
    discreteAdjointTrajectory M V K S dtBar κ τ (c • yField) =
      c • discreteAdjointTrajectory M V K S dtBar κ τ yField := by
  funext k
  induction k using Fin.reverseInduction with
  | last => simp
  | cast n ih =>
    change discreteAdjointTrajectory M V K S dtBar κ τ (c • yField) n.castSucc =
      c • discreteAdjointTrajectory M V K S dtBar κ τ yField n.castSucc
    rw [discreteAdjointTrajectory_castSucc, discreteAdjointTrajectory_castSucc, ih]
    simp only [Pi.smul_apply, mulVec_smul, ← smul_add]

/-- Discrete misfit-to-adjoint linear operator `𝒬^h` mapping a sensor misfit vector
`yMisfit : EuclideanSpace ℝ (Fin Nobs)` to its backward SUPG adjoint trajectory. -/
def discreteAdjointLM (M V K S : Matrix (Fin ndof) (Fin ndof) ℝ) (dtBar κ τ : ℝ)
    (ηProj : Fin Nobs → Fin NT → Fin ndof → ℝ) :
    EuclideanSpace ℝ (Fin Nobs) →ₗ[ℝ] (Fin (NT + 1) → Fin ndof → ℝ) where
  toFun yMisfit := discreteAdjointTrajectory M V K S dtBar κ τ (adjointNodalMisfit ηProj yMisfit)
  map_add' y₁ y₂ := by rw [adjointNodalMisfit_add, discreteAdjointTrajectory_add]
  map_smul' c y := by rw [adjointNodalMisfit_smul, discreteAdjointTrajectory_smul]; rfl

theorem discreteAdjointLM_def (M V K S : Matrix (Fin ndof) (Fin ndof) ℝ) (dtBar κ τ : ℝ)
    (ηProj : Fin Nobs → Fin NT → Fin ndof → ℝ) (yMisfit : EuclideanSpace ℝ (Fin Nobs)) :
    discreteAdjointLM M V K S dtBar κ τ ηProj yMisfit =
      discreteAdjointTrajectory M V K S dtBar κ τ (adjointNodalMisfit ηProj yMisfit) := by rfl

@[simp, grind =]
theorem discreteAdjointLM_apply (M V K S : Matrix (Fin ndof) (Fin ndof) ℝ) (dtBar κ τ : ℝ)
    (ηProj : Fin Nobs → Fin NT → Fin ndof → ℝ)
    (yMisfit : EuclideanSpace ℝ (Fin Nobs)) (k : Fin (NT + 1)) :
    discreteAdjointLM M V K S dtBar κ τ ηProj yMisfit k =
      discreteAdjointTrajectory M V K S dtBar κ τ (adjointNodalMisfit ηProj yMisfit) k := by rfl

theorem isDiscreteAdjointSolution_discreteAdjointLM
    {M V K S : Matrix (Fin ndof) (Fin ndof) ℝ} {dtBar κ τ : ℝ}
    (hAdj : IsUnit (adjointStepMatrix M V K S dtBar κ τ))
    (ηProj : Fin Nobs → Fin NT → Fin ndof → ℝ) (yMisfit : EuclideanSpace ℝ (Fin Nobs)) :
    IsDiscreteAdjointSolution M V K S dtBar κ τ (adjointNodalMisfit ηProj yMisfit)
      (discreteAdjointLM M V K S dtBar κ τ ηProj yMisfit) :=
  isDiscreteAdjointSolution_discreteAdjointTrajectory hAdj (adjointNodalMisfit ηProj yMisfit)

/-- Step-projection linear operator `𝒬_n^h` projecting `discreteAdjointLM` onto time step `n`. -/
def discreteAdjointComponent (M V K S : Matrix (Fin ndof) (Fin ndof) ℝ) (dtBar κ τ : ℝ)
    (ηProj : Fin Nobs → Fin NT → Fin ndof → ℝ) (n : Fin (NT + 1)) :
    EuclideanSpace ℝ (Fin Nobs) →ₗ[ℝ] (Fin ndof → ℝ) :=
  (LinearMap.proj n).comp (discreteAdjointLM M V K S dtBar κ τ ηProj)

theorem discreteAdjointComponent_def (M V K S : Matrix (Fin ndof) (Fin ndof) ℝ) (dtBar κ τ : ℝ)
    (ηProj : Fin Nobs → Fin NT → Fin ndof → ℝ) (n : Fin (NT + 1)) :
    discreteAdjointComponent M V K S dtBar κ τ ηProj n =
      (LinearMap.proj n).comp (discreteAdjointLM M V K S dtBar κ τ ηProj) := by rfl

@[simp, grind =]
theorem discreteAdjointComponent_apply (M V K S : Matrix (Fin ndof) (Fin ndof) ℝ) (dtBar κ τ : ℝ)
    (ηProj : Fin Nobs → Fin NT → Fin ndof → ℝ) (n : Fin (NT + 1))
    (yMisfit : EuclideanSpace ℝ (Fin Nobs)) :
    discreteAdjointComponent M V K S dtBar κ τ ηProj n yMisfit =
      discreteAdjointTrajectory M V K S dtBar κ τ (adjointNodalMisfit ηProj yMisfit) n := by rfl

theorem discreteAdjointComponent_last (M V K S : Matrix (Fin ndof) (Fin ndof) ℝ) (dtBar κ τ : ℝ)
    (ηProj : Fin Nobs → Fin NT → Fin ndof → ℝ) (yMisfit : EuclideanSpace ℝ (Fin Nobs)) :
    discreteAdjointComponent M V K S dtBar κ τ ηProj (Fin.last NT) yMisfit = 0 := by simp

end AdjointProblem

/-! ### 4. Exact Discrete Space-Time Summation-by-Parts and Adjoint Duality -/

section AdjointDuality

variable {ndof NT Nobs : ℕ}

/-- Telescoping difference identity on `Fin (NT + 1)`:
`∑ n : Fin NT, (φ n.castSucc - φ n.succ) = φ 0 - φ (Fin.last NT)`. -/
private theorem sum_castSucc_sub_succ {NT : ℕ} (φ : Fin (NT + 1) → ℝ) :
    (∑ n : Fin NT, (φ n.castSucc - φ n.succ)) = φ 0 - φ (Fin.last NT) := by
  induction NT with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    have hcast : ∀ i : Fin k,
        φ i.castSucc.castSucc - φ i.castSucc.succ =
          (fun j : Fin (k + 1) ↦ φ j.castSucc) i.castSucc -
            (fun j : Fin (k + 1) ↦ φ j.castSucc) i.succ := fun i ↦ by rw [Fin.succ_castSucc]
    simp_rw [hcast]
    rw [ih (fun j : Fin (k + 1) ↦ φ j.castSucc)]
    simp only [Fin.castSucc_zero, Fin.succ_last]
    ring

/-- General discrete space-time Lagrange-Green summation-by-parts identity for arbitrary forward
and adjoint trajectories satisfying the step recurrences (without assuming homogeneous initial or
terminal values): the difference between the observation pairing and the source-adjoint pairing is
given explicitly by the temporal boundary pairing at `0` and `Fin.last NT`. -/
theorem discreteSpaceTimeGreenIdentity
    {M V K S : Matrix (Fin ndof) (Fin ndof) ℝ} {dt κ τ : ℝ}
    (hM : M.IsSymm) (hK : K.IsSymm)
    {m u : Fin (NT + 1) → Fin ndof → ℝ}
    {yField : Fin NT → Fin ndof → ℝ} {q : Fin (NT + 1) → Fin ndof → ℝ}
    (hu : ∀ n : Fin NT,
      forwardStepMatrix M V K S dt κ τ *ᵥ u n.succ =
        supgTestMass M V τ *ᵥ (u n.castSucc + dt • m n.castSucc))
    (hq : ∀ n : Fin NT,
      adjointStepMatrix M V K S dt κ τ *ᵥ q n.castSucc =
        (M + τ • V) *ᵥ q n.succ + M *ᵥ yField n) :
    (∑ n : Fin NT, u n.succ ⬝ᵥ (M *ᵥ yField n)) =
      (u 0 ⬝ᵥ ((M + τ • V) *ᵥ q 0) -
          u (Fin.last NT) ⬝ᵥ ((M + τ • V) *ᵥ q (Fin.last NT))) +
        ∑ n : Fin NT, dt * (m n.castSucc ⬝ᵥ ((M + τ • V) *ᵥ q n.castSucc)) := by
  let φ : Fin (NT + 1) → ℝ := fun k ↦ u k ⬝ᵥ ((M + τ • V) *ᵥ q k)
  have hterm : ∀ n : Fin NT,
      u n.succ ⬝ᵥ (M *ᵥ yField n) =
        (φ n.castSucc - φ n.succ) +
          dt * (m n.castSucc ⬝ᵥ ((M + τ • V) *ᵥ q n.castSucc)) := fun n ↦ by
    have hMy : M *ᵥ yField n =
        (forwardStepMatrix M V K S dt κ τ)ᵀ *ᵥ q n.castSucc - (M + τ • V) *ᵥ q n.succ := by
      rw [← adjointStepMatrix_eq_transpose_forwardStepMatrix hM hK]
      exact eq_sub_of_add_eq' (hq n).symm
    rw [hMy, dotProduct_sub, dotProduct_transpose_mulVec, hu n, mulVec_add, mulVec_smul,
      dotProduct_add, dotProduct_smul, smul_eq_mul]
    have hB_u : q n.castSucc ⬝ᵥ (supgTestMass M V τ *ᵥ u n.castSucc) = φ n.castSucc := by
      rw [← dotProduct_transpose_mulVec, transpose_supgTestMass hM]
    have hB_m : q n.castSucc ⬝ᵥ (supgTestMass M V τ *ᵥ m n.castSucc) =
        m n.castSucc ⬝ᵥ ((M + τ • V) *ᵥ q n.castSucc) := by
      rw [← dotProduct_transpose_mulVec, transpose_supgTestMass hM]
    rw [hB_u, hB_m]; dsimp [φ]; ring
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, sum_castSucc_sub_succ φ]

/-- Exact discrete SUPG space-time adjoint duality theorem: when `M` and `K` are symmetric and
`forwardStepMatrix M V K S dt κ τ` is invertible, for every discrete source `m` and misfit vector
`yMisfit`, the Euclidean inner product `⟪discretePtoLM M V K S dt κ τ ηProj m, yMisfit⟫_ℝ` equals
`∑ n : Fin NT, dt * (m n.castSucc ⬝ᵥ ((M + τ • V) *ᵥ (𝒬^h yMisfit) n.castSucc))`. -/
theorem discretePtoLM_inner_eq_adjoint_pairing
    {M V K S : Matrix (Fin ndof) (Fin ndof) ℝ} {dt κ τ : ℝ}
    (hM : M.IsSymm) (hK : K.IsSymm) (hA : IsUnit (forwardStepMatrix M V K S dt κ τ))
    (ηProj : Fin Nobs → Fin NT → Fin ndof → ℝ)
    (m : Fin (NT + 1) → Fin ndof → ℝ) (yMisfit : EuclideanSpace ℝ (Fin Nobs)) :
    ⟪discretePtoLM M V K S dt κ τ ηProj m, yMisfit⟫_ℝ =
      ∑ n : Fin NT,
        dt * (m n.castSucc ⬝ᵥ
          ((M + τ • V) *ᵥ discreteAdjointLM M V K S dt κ τ ηProj yMisfit n.castSucc)) := by
  have hAdj := isUnit_adjointStepMatrix_of_isUnit_forwardStepMatrix hM hK hA
  have hu := isDiscreteForwardSolution_discreteForwardLM (NT := NT) hA m
  have hq := isDiscreteAdjointSolution_discreteAdjointLM hAdj ηProj yMisfit
  rw [discretePtoLM_eq_comp_apply, discreteObsLM_inner_eq,
    discreteSpaceTimeGreenIdentity hM hK hu.2 hq.2, hu.1, hq.1]
  simp

/-- Unconditional discrete SUPG adjoint duality under `M.PosDef`, `K.PosSemidef`, accretive `S` and
`V`, and `0 ≤ dt`, `0 ≤ κ`, `0 ≤ τ`. -/
theorem discretePtoLM_inner_eq_adjoint_pairing_of_posDef
    {M V K S : Matrix (Fin ndof) (Fin ndof) ℝ} {dt κ τ : ℝ}
    (hM : M.PosDef) (hK : K.PosSemidef) (hS : IsAccretiveMatrix S) (hV : IsAccretiveMatrix V)
    (hdt : 0 ≤ dt) (hκ : 0 ≤ κ) (hτ : 0 ≤ τ)
    (ηProj : Fin Nobs → Fin NT → Fin ndof → ℝ)
    (m : Fin (NT + 1) → Fin ndof → ℝ) (yMisfit : EuclideanSpace ℝ (Fin Nobs)) :
    ⟪discretePtoLM M V K S dt κ τ ηProj m, yMisfit⟫_ℝ =
      ∑ n : Fin NT,
        dt * (m n.castSucc ⬝ᵥ
          ((M + τ • V) *ᵥ discreteAdjointLM M V K S dt κ τ ηProj yMisfit n.castSucc)) :=
  discretePtoLM_inner_eq_adjoint_pairing (isSymm_of_posDef hM) (isSymm_of_posSemidef hK)
    (isUnit_forwardStepMatrix hM hK hS hV hdt hκ hτ) ηProj m yMisfit

/-- Equivalent full-horizon formulation of discrete SUPG adjoint duality summed over all
`k : Fin (NT + 1)` via `discreteAdjointComponent`, using `(𝒬^h_{N_T})(y) = 0`. -/
theorem discretePtoLM_inner_eq_sum_univ_adjointComponent
    {M V K S : Matrix (Fin ndof) (Fin ndof) ℝ} {dt κ τ : ℝ}
    (hM : M.IsSymm) (hK : K.IsSymm) (hA : IsUnit (forwardStepMatrix M V K S dt κ τ))
    (ηProj : Fin Nobs → Fin NT → Fin ndof → ℝ)
    (m : Fin (NT + 1) → Fin ndof → ℝ) (yMisfit : EuclideanSpace ℝ (Fin Nobs)) :
    ⟪discretePtoLM M V K S dt κ τ ηProj m, yMisfit⟫_ℝ =
      ∑ k : Fin (NT + 1),
        dt * (m k ⬝ᵥ ((M + τ • V) *ᵥ discreteAdjointComponent M V K S dt κ τ ηProj k yMisfit)) := by
  rw [Fin.sum_univ_castSucc, discreteAdjointComponent_last, mulVec_zero, dotProduct_zero, mul_zero,
    add_zero, discretePtoLM_inner_eq_adjoint_pairing hM hK hA]
  rfl

/-- Standard Galerkin (`τ = 0`) specialization of discrete space-time adjoint duality pairing
`M *ᵥ m n.castSucc` directly against the discrete adjoint state. -/
theorem discretePtoLM_inner_eq_adjoint_pairing_galerkin
    {M V K S : Matrix (Fin ndof) (Fin ndof) ℝ} {dt κ : ℝ}
    (hM : M.IsSymm) (hK : K.IsSymm) (hA : IsUnit (forwardStepMatrix M V K S dt κ 0))
    (ηProj : Fin Nobs → Fin NT → Fin ndof → ℝ)
    (m : Fin (NT + 1) → Fin ndof → ℝ) (yMisfit : EuclideanSpace ℝ (Fin Nobs)) :
    ⟪discretePtoLM M V K S dt κ 0 ηProj m, yMisfit⟫_ℝ =
      ∑ n : Fin NT,
        dt * ((M *ᵥ m n.castSucc) ⬝ᵥ
          discreteAdjointLM M V K S dt κ 0 ηProj yMisfit n.castSucc) := by
  rw [discretePtoLM_inner_eq_adjoint_pairing hM hK hA]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [zero_smul, add_zero, ← hM.eq, dotProduct_transpose_mulVec, dotProduct_comm, hM.eq]

/-- Single-step pulse duality formula for a source `Pi.single k₀ v` localized at time step `k₀`. -/
theorem discretePtoLM_inner_single_eq
    {M V K S : Matrix (Fin ndof) (Fin ndof) ℝ} {dt κ τ : ℝ}
    (hM : M.IsSymm) (hK : K.IsSymm) (hA : IsUnit (forwardStepMatrix M V K S dt κ τ))
    (ηProj : Fin Nobs → Fin NT → Fin ndof → ℝ)
    (k₀ : Fin (NT + 1)) (v : Fin ndof → ℝ) (yMisfit : EuclideanSpace ℝ (Fin Nobs)) :
    ⟪discretePtoLM M V K S dt κ τ ηProj (Pi.single k₀ v), yMisfit⟫_ℝ =
      dt * (v ⬝ᵥ ((M + τ • V) *ᵥ discreteAdjointComponent M V K S dt κ τ ηProj k₀ yMisfit)) := by
  rw [discretePtoLM_inner_eq_sum_univ_adjointComponent hM hK hA, Finset.sum_eq_single k₀]
  · simp
  · intro k _ hk; simp [Pi.single_eq_of_ne hk]
  · intro hk₀; exact (hk₀ (Finset.mem_univ k₀)).elim

/-- Galerkin (`τ = 0`) single-step pulse duality formula matching the active-point dual pairing
`(M *ᵥ v) ⬝ᵥ 𝒬_{k₀}^h(yMisfit)`. -/
theorem discretePtoLM_inner_single_eq_galerkin
    {M V K S : Matrix (Fin ndof) (Fin ndof) ℝ} {dt κ : ℝ}
    (hM : M.IsSymm) (hK : K.IsSymm) (hA : IsUnit (forwardStepMatrix M V K S dt κ 0))
    (ηProj : Fin Nobs → Fin NT → Fin ndof → ℝ)
    (k₀ : Fin (NT + 1)) (v : Fin ndof → ℝ) (yMisfit : EuclideanSpace ℝ (Fin Nobs)) :
    ⟪discretePtoLM M V K S dt κ 0 ηProj (Pi.single k₀ v), yMisfit⟫_ℝ =
      dt * ((M *ᵥ v) ⬝ᵥ discreteAdjointComponent M V K S dt κ 0 ηProj k₀ yMisfit) := by
  rw [discretePtoLM_inner_single_eq hM hK hA, zero_smul, add_zero]
  conv_lhs => rw [← hM.eq]
  rw [dotProduct_transpose_mulVec, dotProduct_comm, hM.eq]

end AdjointDuality

/-! ### 5. Literal Initial Condition `q_{n=0} = 0` vs. Terminal Condition `q^{N_T} = 0` -/

section LiteralInitSeparation

variable {ndof NT Nobs : ℕ}

/-- Literal prose variant of the discrete adjoint system imposing `q 0 = 0` (*"with initial
`q_{n=0} = 0`"*) alongside the discrete adjoint step recurrence. -/
def IsDiscreteAdjointLiteralInit (M V K S : Matrix (Fin ndof) (Fin ndof) ℝ) (dtBar κ τ : ℝ)
    (yField : Fin NT → Fin ndof → ℝ) (q : Fin (NT + 1) → Fin ndof → ℝ) : Prop :=
  q 0 = 0 ∧ ∀ n : Fin NT,
    adjointStepMatrix M V K S dtBar κ τ *ᵥ q n.castSucc =
      (M + τ • V) *ᵥ q n.succ + M *ᵥ yField n

theorem isDiscreteAdjointLiteralInit_def (M V K S : Matrix (Fin ndof) (Fin ndof) ℝ)
    (dtBar κ τ : ℝ) (yField : Fin NT → Fin ndof → ℝ) (q : Fin (NT + 1) → Fin ndof → ℝ) :
    IsDiscreteAdjointLiteralInit M V K S dtBar κ τ yField q =
      (q 0 = 0 ∧ ∀ n : Fin NT,
        adjointStepMatrix M V K S dtBar κ τ *ᵥ q n.castSucc =
          (M + τ • V) *ᵥ q n.succ + M *ᵥ yField n) := by rfl

@[simp, grind =]
theorem isDiscreteAdjointLiteralInit_iff {M V K S : Matrix (Fin ndof) (Fin ndof) ℝ} {dtBar κ τ : ℝ}
    {yField : Fin NT → Fin ndof → ℝ} {q : Fin (NT + 1) → Fin ndof → ℝ} :
    IsDiscreteAdjointLiteralInit M V K S dtBar κ τ yField q ↔
      q 0 = 0 ∧ ∀ n : Fin NT,
        adjointStepMatrix M V K S dtBar κ τ *ᵥ q n.castSucc =
          (M + τ • V) *ᵥ q n.succ + M *ᵥ yField n := by rfl

/-- Imposing both `q 0 = 0` and `q (Fin.last 1) = 0` at `NT = 1` overdetermines the discrete
adjoint equation and admits no solution whenever `M` is invertible and `yField 0 ≠ 0`. -/
theorem not_exists_terminal_and_isDiscreteAdjointLiteralInit
    {M V K S : Matrix (Fin ndof) (Fin ndof) ℝ} {dtBar κ τ : ℝ}
    (hM : IsUnit M) {yField : Fin 1 → Fin ndof → ℝ} (hy : yField 0 ≠ 0) :
    ¬ ∃ q : Fin 2 → Fin ndof → ℝ,
      q (Fin.last 1) = 0 ∧ IsDiscreteAdjointLiteralInit M V K S dtBar κ τ yField q := by
  rintro ⟨q, hlast, hzero, hstep⟩
  have h0 := hstep 0
  have hcs : (0 : Fin 1).castSucc = (0 : Fin 2) := rfl
  have hsc : (0 : Fin 1).succ = Fin.last 1 := rfl
  rw [hcs, hsc, hzero, hlast, mulVec_zero, mulVec_zero, zero_add] at h0
  exact hy (mulVec_injective_of_isUnit hM (h0.symm.trans (mulVec_zero M).symm))

/-- Forward-marched trajectory solving `IsDiscreteAdjointLiteralInit` when `M + τ • V` holds
`IsUnit`, starting from `q 0 = 0`. -/
def discreteAdjointLiteralTrajectory (M V K S : Matrix (Fin ndof) (Fin ndof) ℝ) (dtBar κ τ : ℝ)
    (yField : Fin NT → Fin ndof → ℝ) : Fin (NT + 1) → Fin ndof → ℝ :=
  Fin.induction 0 fun n qPrev ↦
    (M + τ • V)⁻¹ *ᵥ (adjointStepMatrix M V K S dtBar κ τ *ᵥ qPrev - M *ᵥ yField n)

theorem discreteAdjointLiteralTrajectory_def (M V K S : Matrix (Fin ndof) (Fin ndof) ℝ)
    (dtBar κ τ : ℝ) (yField : Fin NT → Fin ndof → ℝ) :
    discreteAdjointLiteralTrajectory M V K S dtBar κ τ yField =
      Fin.induction 0 fun n qPrev ↦
        (M + τ • V)⁻¹ *ᵥ (adjointStepMatrix M V K S dtBar κ τ *ᵥ qPrev - M *ᵥ yField n) := by rfl

@[simp, grind =]
theorem discreteAdjointLiteralTrajectory_zero (M V K S : Matrix (Fin ndof) (Fin ndof) ℝ)
    (dtBar κ τ : ℝ) (yField : Fin NT → Fin ndof → ℝ) :
    discreteAdjointLiteralTrajectory M V K S dtBar κ τ yField 0 = 0 :=
  Fin.induction_zero _ _

@[simp, grind =]
theorem discreteAdjointLiteralTrajectory_succ (M V K S : Matrix (Fin ndof) (Fin ndof) ℝ)
    (dtBar κ τ : ℝ) (yField : Fin NT → Fin ndof → ℝ) (n : Fin NT) :
    discreteAdjointLiteralTrajectory M V K S dtBar κ τ yField n.succ =
      (M + τ • V)⁻¹ *ᵥ
        (adjointStepMatrix M V K S dtBar κ τ *ᵥ
          discreteAdjointLiteralTrajectory M V K S dtBar κ τ yField n.castSucc -
            M *ᵥ yField n) :=
  Fin.induction_succ _ _ n

theorem isDiscreteAdjointLiteralInit_discreteAdjointLiteralTrajectory
    {M V K S : Matrix (Fin ndof) (Fin ndof) ℝ} {dtBar κ τ : ℝ}
    (hMV : IsUnit (M + τ • V)) (yField : Fin NT → Fin ndof → ℝ) :
    IsDiscreteAdjointLiteralInit M V K S dtBar κ τ yField
      (discreteAdjointLiteralTrajectory M V K S dtBar κ τ yField) := by
  refine ⟨discreteAdjointLiteralTrajectory_zero M V K S dtBar κ τ yField, fun n ↦ ?_⟩
  rw [discreteAdjointLiteralTrajectory_succ, mulVec_nonsing_inv_cancel hMV, sub_add_cancel]

theorem existsUnique_isDiscreteAdjointLiteralInit
    {M V K S : Matrix (Fin ndof) (Fin ndof) ℝ} {dtBar κ τ : ℝ}
    (hMV : IsUnit (M + τ • V)) (yField : Fin NT → Fin ndof → ℝ) :
    ∃! q : Fin (NT + 1) → Fin ndof → ℝ,
      IsDiscreteAdjointLiteralInit M V K S dtBar κ τ yField q := by
  refine ⟨discreteAdjointLiteralTrajectory M V K S dtBar κ τ yField,
    isDiscreteAdjointLiteralInit_discreteAdjointLiteralTrajectory hMV yField, fun q hq ↦ ?_⟩
  funext k
  induction k using Fin.induction with
  | zero => rw [hq.1, discreteAdjointLiteralTrajectory_zero]
  | succ n ih =>
    have hsub : (M + τ • V) *ᵥ q n.succ =
        adjointStepMatrix M V K S dtBar κ τ *ᵥ q n.castSucc - M *ᵥ yField n :=
      eq_sub_of_add_eq (hq.2 n).symm
    have hstep := congrArg ((M + τ • V)⁻¹ *ᵥ ·) hsub
    rw [nonsing_inv_mulVec_cancel hMV, ih] at hstep
    rw [hstep, discreteAdjointLiteralTrajectory_succ]

/-- Exact duality-defect formula for any solution `qLit` of `IsDiscreteAdjointLiteralInit`:
replacing `q (Fin.last NT) = 0` by `q 0 = 0` leaves the uncanceled terminal boundary defect
`- (u (Fin.last NT) ⬝ᵥ ((M + τ • V) *ᵥ qLit (Fin.last NT)))`. -/
theorem discretePtoLM_inner_sub_literalInit_pairing
    {M V K S : Matrix (Fin ndof) (Fin ndof) ℝ} {dt κ τ : ℝ}
    (hM : M.IsSymm) (hK : K.IsSymm) (hA : IsUnit (forwardStepMatrix M V K S dt κ τ))
    (ηProj : Fin Nobs → Fin NT → Fin ndof → ℝ)
    (m : Fin (NT + 1) → Fin ndof → ℝ) (yMisfit : EuclideanSpace ℝ (Fin Nobs))
    {qLit : Fin (NT + 1) → Fin ndof → ℝ}
    (hqLit : IsDiscreteAdjointLiteralInit M V K S dt κ τ
      (adjointNodalMisfit ηProj yMisfit) qLit) :
    ⟪discretePtoLM M V K S dt κ τ ηProj m, yMisfit⟫_ℝ -
      (∑ n : Fin NT, dt * (m n.castSucc ⬝ᵥ ((M + τ • V) *ᵥ qLit n.castSucc))) =
      -(discreteForwardTrajectory M V K S dt κ τ m (Fin.last NT) ⬝ᵥ
        ((M + τ • V) *ᵥ qLit (Fin.last NT))) := by
  have hu := isDiscreteForwardSolution_discreteForwardTrajectory hA m
  rw [discretePtoLM_eq_comp_apply, discreteForwardLM_apply, discreteObsLM_inner_eq,
    discreteSpaceTimeGreenIdentity hM hK hu.2 hqLit.2, hu.1]
  simp

/-- General duality-failure criterion for `IsDiscreteAdjointLiteralInit` on positive horizon
`NT = k + 1`: whenever `(M + τ • V) *ᵥ qLit (Fin.last (k + 1)) ≠ 0`, a penultimate-step source
pulse yields a strict inequality in discrete adjoint duality. -/
theorem exists_source_duality_ne_of_terminal_ne_zero
    {k : ℕ} {M V K S : Matrix (Fin ndof) (Fin ndof) ℝ} {dt κ τ : ℝ}
    (hM : M.IsSymm) (hK : K.IsSymm)
    (hA : IsUnit (forwardStepMatrix M V K S dt κ τ))
    (hB : IsUnit (supgTestMass M V τ)) (hdt : 0 < dt)
    (ηProj : Fin Nobs → Fin (k + 1) → Fin ndof → ℝ)
    (yMisfit : EuclideanSpace ℝ (Fin Nobs))
    {qLit : Fin (k + 2) → Fin ndof → ℝ}
    (hqLit : IsDiscreteAdjointLiteralInit M V K S dt κ τ
      (adjointNodalMisfit ηProj yMisfit) qLit)
    (hw_ne : (M + τ • V) *ᵥ qLit (Fin.last (k + 1)) ≠ 0) :
    ∃ m : Fin (k + 2) → Fin ndof → ℝ,
      ⟪discretePtoLM M V K S dt κ τ ηProj m, yMisfit⟫_ℝ ≠
        ∑ n : Fin (k + 1), dt * (m n.castSucc ⬝ᵥ ((M + τ • V) *ᵥ qLit n.castSucc)) := by
  let w := (M + τ • V) *ᵥ qLit (Fin.last (k + 1))
  let idx : Fin (k + 2) := (Fin.last k).castSucc
  let m : Fin (k + 2) → Fin ndof → ℝ :=
    Pi.single idx (dt⁻¹ • ((supgTestMass M V τ)⁻¹ *ᵥ (forwardStepMatrix M V K S dt κ τ *ᵥ w)))
  refine ⟨m, fun heq ↦ ?_⟩
  have hdiff := discretePtoLM_inner_sub_literalInit_pairing hM hK hA ηProj m yMisfit hqLit
  rw [heq, sub_self] at hdiff
  have hu_prev : discreteForwardTrajectory M V K S dt κ τ m idx = 0 := by
    calc
      discreteForwardTrajectory M V K S dt κ τ m idx
          = discreteForwardTrajectory M V K S dt κ τ 0 idx :=
            discreteForwardTrajectory_congr_lt M V K S dt κ τ idx fun j hj ↦ by
              simp [m, (Fin.lt_def.mpr hj).ne]
      _ = 0 := by rw [discreteForwardTrajectory_zero_source]; rfl
  have hu_last : discreteForwardTrajectory M V K S dt κ τ m (Fin.last (k + 1)) = w := by
    rw [← Fin.succ_last k, discreteForwardTrajectory_succ]
    change (forwardStepMatrix M V K S dt κ τ)⁻¹ *ᵥ
      (supgTestMass M V τ *ᵥ
        (discreteForwardTrajectory M V K S dt κ τ m idx + dt • m idx)) = w
    have hm_idx : m idx =
        dt⁻¹ • ((supgTestMass M V τ)⁻¹ *ᵥ (forwardStepMatrix M V K S dt κ τ *ᵥ w)) := by
      simp [m]
    rw [hu_prev, zero_add, hm_idx, smul_smul, mul_inv_cancel₀ hdt.ne', one_smul,
      mulVec_nonsing_inv_cancel hB, nonsing_inv_mulVec_cancel hA]
  rw [hu_last] at hdiff
  exact hw_ne (dotProduct_self_eq_zero.mp (neg_eq_zero.mp hdiff.symm))

/-! #### Concrete Two-DOF Piecewise-Linear (`P₁`) SUPG Finite-Element Matrices on `[0, 1]` -/

/-- Exact two-interior-node `P₁` finite-element mass matrix `(1 / 18) • !![4, 1; 1, 4]` on `[0, 1]`
with uniform mesh size `h = 1 / 3` and homogeneous Dirichlet boundary conditions. -/
def fem2Mass : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 18 : ℝ) • !![(4 : ℝ), 1; 1, 4]

theorem fem2Mass_def : fem2Mass = (1 / 18 : ℝ) • !![(4 : ℝ), 1; 1, 4] := by rfl

/-- Exact two-interior-node `P₁` finite-element stiffness matrix `!![6, -3; -3, 6]` on `[0, 1]`
with uniform mesh size `h = 1 / 3`. -/
def fem2Stiffness : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(6 : ℝ), -3; -3, 6]

theorem fem2Stiffness_def : fem2Stiffness = !![(6 : ℝ), -3; -3, 6] := by rfl

/-- Exact two-interior-node `P₁` skew-symmetric advection matrix `!![0, 1 / 2; -(1 / 2), 0]` on
`[0, 1]` for constant unit velocity `v = 1`. -/
def fem2Advection : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(0 : ℝ), 1 / 2; -(1 / 2), 0]

theorem fem2Advection_def : fem2Advection = !![(0 : ℝ), 1 / 2; -(1 / 2), 0] := by rfl

/-- Exact elementwise `P₁` SUPG streamline-diffusion stabilization matrix on `[0, 1]` for unit
velocity `v = 1` (where elementwise second derivatives of linear hat functions vanish). -/
def fem2Supg : Matrix (Fin 2) (Fin 2) ℝ :=
  fem2Stiffness

theorem fem2Supg_def : fem2Supg = fem2Stiffness := by rfl

private theorem fin2_ne_zero_or {x : Fin 2 → ℝ} (hx : x ≠ 0) : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
  by_contra h; push Not at h; apply hx; ext i; fin_cases i <;> simp [h]

theorem isSymm_fem2Mass : fem2Mass.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [fem2Mass]

theorem posDef_fem2Mass : fem2Mass.PosDef := by
  have hH : fem2Mass.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact isSymm_fem2Mass.eq
  refine PosDef.of_dotProduct_mulVec_pos hH fun x hx ↦ ?_
  have hq : star x ⬝ᵥ (fem2Mass *ᵥ x) =
      (1 / 18 : ℝ) * (3 * x 0 ^ 2 + (x 0 + x 1) ^ 2 + 3 * x 1 ^ 2) := by
    simp [Fin.sum_univ_two, dotProduct, mulVec, fem2Mass]; ring
  rw [hq]
  rcases fin2_ne_zero_or hx with h0 | h1
  · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 0 + x 1), sq_nonneg (x 1)]
  · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (x 0 + x 1), sq_nonneg (x 0)]

theorem isSymm_fem2Stiffness : fem2Stiffness.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [fem2Stiffness]

theorem posDef_fem2Stiffness : fem2Stiffness.PosDef := by
  have hH : fem2Stiffness.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact isSymm_fem2Stiffness.eq
  refine PosDef.of_dotProduct_mulVec_pos hH fun x hx ↦ ?_
  have hq : star x ⬝ᵥ (fem2Stiffness *ᵥ x) =
      3 * x 0 ^ 2 + 3 * (x 0 - x 1) ^ 2 + 3 * x 1 ^ 2 := by
    simp [Fin.sum_univ_two, dotProduct, mulVec, fem2Stiffness]; ring
  rw [hq]
  rcases fin2_ne_zero_or hx with h0 | h1
  · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 0 - x 1), sq_nonneg (x 1)]
  · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (x 0 - x 1), sq_nonneg (x 0)]

theorem posSemidef_fem2Stiffness : fem2Stiffness.PosSemidef :=
  posDef_fem2Stiffness.posSemidef

theorem skewSymm_fem2Advection : fem2Advectionᵀ = -fem2Advection := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [fem2Advection]

theorem fem2Advection_ne_zero : fem2Advection ≠ 0 := by
  intro h; have h01 := congrFun (congrFun h 0) 1; norm_num [fem2Advection] at h01

theorem isAccretiveMatrix_fem2Advection : IsAccretiveMatrix fem2Advection :=
  isAccretiveMatrix_of_skewSymm skewSymm_fem2Advection

theorem isAccretiveMatrix_fem2Supg : IsAccretiveMatrix fem2Supg :=
  isAccretiveMatrix_of_posSemidef posSemidef_fem2Stiffness

/-- Separation witness (Part 1) on the concrete two-DOF `P₁` SUPG finite-element matrices: for any
`dtBar, κ, τ : ℝ` and any nodal forcing `yField : Fin 1 → Fin 2 → ℝ` with `yField 0 ≠ 0`, imposing
both `q (Fin.last 1) = 0` and `q 0 = 0` admits no solution. -/
theorem fem2_not_exists_terminal_and_literalInit (dtBar κ τ : ℝ)
    {yField : Fin 1 → Fin 2 → ℝ} (hy : yField 0 ≠ 0) :
    ¬ ∃ q : Fin 2 → Fin 2 → ℝ,
      q (Fin.last 1) = 0 ∧
        IsDiscreteAdjointLiteralInit fem2Mass fem2Advection fem2Stiffness fem2Supg dtBar κ τ
          yField q :=
  not_exists_terminal_and_isDiscreteAdjointLiteralInit posDef_fem2Mass.isUnit hy

/-- Separation witness (Part 2, `NT = 1`) on the concrete two-DOF `P₁` SUPG finite-element matrices
(`dt = 1`, `κ = 1 / 10`, `τ = 1 / 3`): `IsDiscreteAdjointLiteralInit` has a unique solution `qLit`,
yet discrete adjoint duality strictly fails for `qLit` while holding identically for
`discreteAdjointLM`. -/
theorem fem2_literalInit_duality_fails_nt1 :
    let dt : ℝ := 1
    let κ : ℝ := 1 / 10
    let τ : ℝ := 1 / 3
    let ηProj : Fin 1 → Fin 1 → Fin 2 → ℝ := fun _ _ ↦ ![1, 0]
    let yMisfit : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    (∃! qLit : Fin 2 → Fin 2 → ℝ,
      IsDiscreteAdjointLiteralInit fem2Mass fem2Advection fem2Stiffness fem2Supg dt κ τ
        (adjointNodalMisfit ηProj yMisfit) qLit) ∧
    ∀ qLit : Fin 2 → Fin 2 → ℝ,
      IsDiscreteAdjointLiteralInit fem2Mass fem2Advection fem2Stiffness fem2Supg dt κ τ
        (adjointNodalMisfit ηProj yMisfit) qLit →
      ∃ m : Fin 2 → Fin 2 → ℝ,
        ⟪discretePtoLM fem2Mass fem2Advection fem2Stiffness fem2Supg dt κ τ ηProj m, yMisfit⟫_ℝ ≠
          ∑ n : Fin 1,
            dt * (m n.castSucc ⬝ᵥ ((fem2Mass + τ • fem2Advection) *ᵥ qLit n.castSucc)) := by
  intro dt κ τ ηProj yMisfit
  have hdt_pos : 0 < dt := by norm_num [dt]
  have hκ_nonneg : 0 ≤ κ := by norm_num [κ]
  have hτ_nonneg : 0 ≤ τ := by norm_num [τ]
  have hA := isUnit_forwardStepMatrix posDef_fem2Mass posSemidef_fem2Stiffness
    isAccretiveMatrix_fem2Supg isAccretiveMatrix_fem2Advection hdt_pos.le hκ_nonneg hτ_nonneg
  have hB := isUnit_supgTestMass posDef_fem2Mass isAccretiveMatrix_fem2Advection hτ_nonneg
  have hMV := isUnit_mass_add_smul_advection posDef_fem2Mass isAccretiveMatrix_fem2Advection
    hτ_nonneg
  refine ⟨existsUnique_isDiscreteAdjointLiteralInit hMV _, fun qLit hqLit ↦ ?_⟩
  refine exists_source_duality_ne_of_terminal_ne_zero isSymm_fem2Mass isSymm_fem2Stiffness
    hA hB hdt_pos ηProj yMisfit hqLit ?_
  have hy0_ne : adjointNodalMisfit ηProj yMisfit 0 ≠ 0 := fun h0 ↦ by
    simpa [ηProj, yMisfit] using congrFun h0 0
  have hstep := hqLit.2 0
  have hcs : (0 : Fin 1).castSucc = (0 : Fin 2) := rfl
  have hsc : (0 : Fin 1).succ = Fin.last 1 := rfl
  rw [hcs, hsc, hqLit.1, mulVec_zero] at hstep
  rw [eq_neg_of_add_eq_zero_left hstep.symm, neg_ne_zero]
  exact fun hMw ↦ hy0_ne (posDef_fem2Mass.mulVec_injective (hMw.trans (mulVec_zero _).symm))

/-- Separation witness (Part 2, multi-step `NT = 2`) on the concrete two-DOF `P₁` SUPG
finite-element matrices (`dt = 1`, `κ = 1 / 10`, `τ = 1 / 3`): `qLit` is nonzero at the
intermediate step `n = 1` (`qLit 1 ≠ 0`) yet still violates discrete space-time adjoint duality. -/
theorem fem2_literalInit_duality_fails_nt2 :
    let dt : ℝ := 1
    let κ : ℝ := 1 / 10
    let τ : ℝ := 1 / 3
    let ηProj : Fin 1 → Fin 2 → Fin 2 → ℝ := fun _ n ↦ if n = 0 then ![1, 0] else 0
    let yMisfit : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    (∃! qLit : Fin 3 → Fin 2 → ℝ,
      IsDiscreteAdjointLiteralInit fem2Mass fem2Advection fem2Stiffness fem2Supg dt κ τ
        (adjointNodalMisfit ηProj yMisfit) qLit) ∧
    ∀ qLit : Fin 3 → Fin 2 → ℝ,
      IsDiscreteAdjointLiteralInit fem2Mass fem2Advection fem2Stiffness fem2Supg dt κ τ
        (adjointNodalMisfit ηProj yMisfit) qLit →
      qLit 1 ≠ 0 ∧
      ∃ m : Fin 3 → Fin 2 → ℝ,
        ⟪discretePtoLM fem2Mass fem2Advection fem2Stiffness fem2Supg dt κ τ ηProj m, yMisfit⟫_ℝ ≠
          ∑ n : Fin 2,
            dt * (m n.castSucc ⬝ᵥ ((fem2Mass + τ • fem2Advection) *ᵥ qLit n.castSucc)) := by
  intro dt κ τ ηProj yMisfit
  have hdt_pos : 0 < dt := by norm_num [dt]
  have hκ_nonneg : 0 ≤ κ := by norm_num [κ]
  have hτ_nonneg : 0 ≤ τ := by norm_num [τ]
  have hA := isUnit_forwardStepMatrix posDef_fem2Mass posSemidef_fem2Stiffness
    isAccretiveMatrix_fem2Supg isAccretiveMatrix_fem2Advection hdt_pos.le hκ_nonneg hτ_nonneg
  have hAdj := isUnit_adjointStepMatrix posDef_fem2Mass posSemidef_fem2Stiffness
    isAccretiveMatrix_fem2Supg isAccretiveMatrix_fem2Advection hdt_pos.le hκ_nonneg hτ_nonneg
  have hB := isUnit_supgTestMass posDef_fem2Mass isAccretiveMatrix_fem2Advection hτ_nonneg
  have hMV := isUnit_mass_add_smul_advection posDef_fem2Mass isAccretiveMatrix_fem2Advection
    hτ_nonneg
  refine ⟨existsUnique_isDiscreteAdjointLiteralInit hMV _, fun qLit hqLit ↦ ?_⟩
  have hy0_ne : adjointNodalMisfit ηProj yMisfit 0 ≠ 0 := fun h0 ↦ by
    simpa [ηProj, yMisfit] using congrFun h0 0
  have hy1_eq : adjointNodalMisfit ηProj yMisfit 1 = 0 := by ext j; simp [ηProj]
  have hq1_ne : qLit 1 ≠ 0 := fun hq1 ↦ by
    have hstep0 := hqLit.2 0
    have hcs0 : (0 : Fin 2).castSucc = (0 : Fin 3) := rfl
    have hsc0 : (0 : Fin 2).succ = (1 : Fin 3) := rfl
    rw [hcs0, hsc0, hqLit.1, hq1, mulVec_zero, mulVec_zero, zero_add] at hstep0
    exact hy0_ne (posDef_fem2Mass.mulVec_injective (hstep0.symm.trans (mulVec_zero _).symm))
  refine ⟨hq1_ne, exists_source_duality_ne_of_terminal_ne_zero isSymm_fem2Mass isSymm_fem2Stiffness
    hA hB hdt_pos ηProj yMisfit hqLit ?_⟩
  have hstep1 := hqLit.2 1
  have hcs1 : (1 : Fin 2).castSucc = (1 : Fin 3) := rfl
  have hsc1 : (1 : Fin 2).succ = Fin.last 2 := rfl
  rw [hcs1, hsc1, hy1_eq, mulVec_zero, add_zero] at hstep1
  rw [← hstep1]
  exact fun hAw ↦ hq1_ne (mulVec_injective_of_isUnit hAdj (hAw.trans (mulVec_zero _).symm))

end LiteralInitSeparation

end Papers.arxiv_2603_12969
