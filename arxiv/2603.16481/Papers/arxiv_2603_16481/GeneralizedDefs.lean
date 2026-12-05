module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amon Lahr, Anna Scampicchio, Johannes
   Köhler, Melanie N. Zeilinger, "Optimal uncertainty bounds for multivariate kernel regression
   under bounded noise: A Gaussian process-based dual function", arXiv:2603.16481 (v3),
   https://arxiv.org/abs/2603.16481. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2603_16481.Defs

/-!
# Generalized Uncertainty Bound Setup and Coordinate Transformation API (Appendix E)

This module defines the generalized finite-dimensional convex program, Assumptions 3–5, and the
dual objectives of Appendix E
(`main.tex:1128–1570`) of Lahr et al. (2026) (`arXiv:2603.16481v3`).
-/

@[expose] public section

open Matrix Set

namespace Papers.arxiv_2603_16481

/-! ### Generalized Finite-Dimensional Problem and Standing Assumptions -/

section GeneralizedProblem

variable {n_α n m : ℕ}

/-- Open positive orthant `ℝ_{>0}^m`. -/
def genPosOrthant (m : ℕ) : Set (Fin m → ℝ) :=
  { lam | ∀ j : Fin m, 0 < lam j }

/-- Membership characterization for `genPosOrthant`. -/
@[simp]
theorem mem_genPosOrthant_iff {m : ℕ} {lam : Fin m → ℝ} :
    lam ∈ genPosOrthant m ↔ ∀ j : Fin m, 0 < lam j :=
  Iff.rfl

/-- **Assumption 3** (`\label{ass:app_noise}`, `main.tex:1178–1182`):
Each constraint matrix `Q_j` is positive semidefinite and their sum `∑ j, Q_j` is positive
definite. -/
def GenNoiseAssump (Q : Fin m → Matrix (Fin n_α) (Fin n_α) ℝ) : Prop :=
  (∀ j : Fin m, (Q j).PosSemidef) ∧ (∑ j : Fin m, Q j).PosDef

/-- Definitional unfolding of `GenNoiseAssump`. -/
theorem genNoiseAssump_def (Q : Fin m → Matrix (Fin n_α) (Fin n_α) ℝ) :
    GenNoiseAssump Q = ((∀ j : Fin m, (Q j).PosSemidef) ∧ (∑ j : Fin m, Q j).PosDef) :=
  rfl

/-- **Assumption 4** (`\label{ass:app_strong_duality}`, `main.tex:1183–1187`):
Slater's condition for Problem: there exists `α₀`
satisfying the equality constraint `Aᵀ α₀ = y` and strictly satisfying all quadratic bounds
`α₀ᵀ Q_j α₀ < Γ_j²`. -/
def GenSlaterAssump (A : Matrix (Fin n_α) (Fin n) ℝ) (y : Fin n → ℝ)
    (Q : Fin m → Matrix (Fin n_α) (Fin n_α) ℝ) (Γ : Fin m → ℝ) : Prop :=
  ∃ α₀ : Fin n_α → ℝ, Aᵀ *ᵥ α₀ = y ∧ ∀ j : Fin m, α₀ ⬝ᵥ (Q j *ᵥ α₀) < (Γ j) ^ 2

/-- Definitional unfolding of `GenSlaterAssump`. -/
theorem genSlaterAssump_def (A : Matrix (Fin n_α) (Fin n) ℝ) (y : Fin n → ℝ)
    (Q : Fin m → Matrix (Fin n_α) (Fin n_α) ℝ) (Γ : Fin m → ℝ) :
    GenSlaterAssump A y Q Γ =
      (∃ α₀ : Fin n_α → ℝ, Aᵀ *ᵥ α₀ = y ∧ ∀ j : Fin m, α₀ ⬝ᵥ (Q j *ᵥ α₀) < (Γ j) ^ 2) :=
  rfl

/-- Feasible set `{α ∈ ℝ^{n_α} | Aᵀ α = y ∧ ∀ j, αᵀ Q_j α ≤ Γ_j²}` of Problem (22). -/
def genFeasibleSet (A : Matrix (Fin n_α) (Fin n) ℝ) (y : Fin n → ℝ)
    (Q : Fin m → Matrix (Fin n_α) (Fin n_α) ℝ) (Γ : Fin m → ℝ) : Set (Fin n_α → ℝ) :=
  { α | Aᵀ *ᵥ α = y ∧ ∀ j : Fin m, α ⬝ᵥ (Q j *ᵥ α) ≤ (Γ j) ^ 2 }

/-- Membership characterization for `genFeasibleSet`. -/
@[simp]
theorem mem_genFeasibleSet_iff {A : Matrix (Fin n_α) (Fin n) ℝ} {y : Fin n → ℝ}
    {Q : Fin m → Matrix (Fin n_α) (Fin n_α) ℝ} {Γ : Fin m → ℝ} {α : Fin n_α → ℝ} :
    α ∈ genFeasibleSet A y Q Γ ↔
      Aᵀ *ᵥ α = y ∧ ∀ j : Fin m, α ⬝ᵥ (Q j *ᵥ α) ≤ (Γ j) ^ 2 :=
  Iff.rfl

/-- Optimal generalized worst-case bound `\overline{α}_p`
(`\label{eq:uncertainty_bound_ocp_findim}`, `main.tex:1147–1155`). -/
noncomputable def genWorstCaseBound (p : Fin n_α → ℝ) (A : Matrix (Fin n_α) (Fin n) ℝ)
    (y : Fin n → ℝ) (Q : Fin m → Matrix (Fin n_α) (Fin n_α) ℝ) (Γ : Fin m → ℝ) : ℝ :=
  sSup ((fun α : Fin n_α → ℝ ↦ p ⬝ᵥ α) '' genFeasibleSet A y Q Γ)

/-- Definitional unfolding of `genWorstCaseBound`. -/
theorem genWorstCaseBound_def (p : Fin n_α → ℝ) (A : Matrix (Fin n_α) (Fin n) ℝ)
    (y : Fin n → ℝ) (Q : Fin m → Matrix (Fin n_α) (Fin n_α) ℝ) (Γ : Fin m → ℝ) :
    genWorstCaseBound p A y Q Γ =
      sSup ((fun α : Fin n_α → ℝ ↦ p ⬝ᵥ α) '' genFeasibleSet A y Q Γ) :=
  rfl

end GeneralizedProblem

/-! ### Generalized Dual Quantities (`Q_λ`, `M_λ`, `Γ_λ²`, `m_λ`, `S_λ`, `β_λ`, `R_λ`) -/

section GeneralizedDualDefs

variable {n_α n m : ℕ}

/-- Weighted quadratic constraint matrix `Q_λ = ∑_{j=1}^m λ_j Q_j` (`main.tex:1192`). -/
def genQMat (Q : Fin m → Matrix (Fin n_α) (Fin n_α) ℝ) (lam : Fin m → ℝ) :
    Matrix (Fin n_α) (Fin n_α) ℝ :=
  ∑ j : Fin m, lam j • Q j

/-- Definitional unfolding of `genQMat`. -/
theorem genQMat_def (Q : Fin m → Matrix (Fin n_α) (Fin n_α) ℝ) (lam : Fin m → ℝ) :
    genQMat Q lam = ∑ j : Fin m, lam j • Q j :=
  rfl

/-- Generalized Gram matrix `M_λ = Aᵀ Q_λ⁻¹ A` (`main.tex:1193`). -/
noncomputable def genMMat (A : Matrix (Fin n_α) (Fin n) ℝ)
    (Q : Fin m → Matrix (Fin n_α) (Fin n_α) ℝ) (lam : Fin m → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Aᵀ * (genQMat Q lam)⁻¹ * A

/-- Definitional unfolding of `genMMat`. -/
theorem genMMat_def (A : Matrix (Fin n_α) (Fin n) ℝ)
    (Q : Fin m → Matrix (Fin n_α) (Fin n_α) ℝ) (lam : Fin m → ℝ) :
    genMMat A Q lam = Aᵀ * (genQMat Q lam)⁻¹ * A :=
  rfl

/-- Weighted squared radius `Γ_λ² = ∑_{j=1}^m λ_j Γ_j²` (note `main.tex:1194` omits the square on
the LHS while `main.tex:1204,1235,1259,1478` use `Γ_λ² = ∑_j λ_j Γ_j²`). -/
def genGammaSq (Γ : Fin m → ℝ) (lam : Fin m → ℝ) : ℝ :=
  ∑ j : Fin m, lam j * (Γ j) ^ 2

/-- Definitional unfolding of `genGammaSq`. -/
theorem genGammaSq_def (Γ : Fin m → ℝ) (lam : Fin m → ℝ) :
    genGammaSq Γ lam = ∑ j : Fin m, lam j * (Γ j) ^ 2 :=
  rfl

/-- Generalized GP mean vector `m_λ = Q_λ⁻¹ A M_λ⁻¹ y`. -/
noncomputable def genMeanVec (A : Matrix (Fin n_α) (Fin n) ℝ) (y : Fin n → ℝ)
    (Q : Fin m → Matrix (Fin n_α) (Fin n_α) ℝ) (lam : Fin m → ℝ) : Fin n_α → ℝ :=
  (genQMat Q lam)⁻¹ *ᵥ (A *ᵥ ((genMMat A Q lam)⁻¹ *ᵥ y))

/-- Definitional unfolding of `genMeanVec`. -/
theorem genMeanVec_def (A : Matrix (Fin n_α) (Fin n) ℝ) (y : Fin n → ℝ)
    (Q : Fin m → Matrix (Fin n_α) (Fin n_α) ℝ) (lam : Fin m → ℝ) :
    genMeanVec A y Q lam = (genQMat Q lam)⁻¹ *ᵥ (A *ᵥ ((genMMat A Q lam)⁻¹ *ᵥ y)) :=
  rfl

/-- Generalized GP covariance `S_λ = Q_λ⁻¹ - Q_λ⁻¹ A M_λ⁻¹ Aᵀ Q_λ⁻¹`. -/
noncomputable def genCovMat (A : Matrix (Fin n_α) (Fin n) ℝ)
    (Q : Fin m → Matrix (Fin n_α) (Fin n_α) ℝ) (lam : Fin m → ℝ) :
    Matrix (Fin n_α) (Fin n_α) ℝ :=
  (genQMat Q lam)⁻¹ - (genQMat Q lam)⁻¹ * A * (genMMat A Q lam)⁻¹ * Aᵀ * (genQMat Q lam)⁻¹

/-- Definitional unfolding of `genCovMat`. -/
theorem genCovMat_def (A : Matrix (Fin n_α) (Fin n) ℝ)
    (Q : Fin m → Matrix (Fin n_α) (Fin n_α) ℝ) (lam : Fin m → ℝ) :
    genCovMat A Q lam =
      (genQMat Q lam)⁻¹ - (genQMat Q lam)⁻¹ * A * (genMMat A Q lam)⁻¹ * Aᵀ * (genQMat Q lam)⁻¹ :=
  rfl

/-- Generalized scaling factor `β_λ = √(Γ_λ² - ‖y‖_{M_λ⁻¹}²)`. -/
noncomputable def genBeta (A : Matrix (Fin n_α) (Fin n) ℝ) (y : Fin n → ℝ)
    (Q : Fin m → Matrix (Fin n_α) (Fin n_α) ℝ) (Γ : Fin m → ℝ) (lam : Fin m → ℝ) : ℝ :=
  Real.sqrt (genGammaSq Γ lam - y ⬝ᵥ ((genMMat A Q lam)⁻¹ *ᵥ y))

/-- Definitional unfolding of `genBeta`. -/
theorem genBeta_def (A : Matrix (Fin n_α) (Fin n) ℝ) (y : Fin n → ℝ)
    (Q : Fin m → Matrix (Fin n_α) (Fin n_α) ℝ) (Γ : Fin m → ℝ) (lam : Fin m → ℝ) :
    genBeta A y Q Γ lam = Real.sqrt (genGammaSq Γ lam - y ⬝ᵥ ((genMMat A Q lam)⁻¹ *ᵥ y)) :=
  rfl

/-- KKT saddle matrix `R_λ = [[Q_λ, A], [Aᵀ, 0]]` (`\label{thm:app_optimal_convex}`,
`main.tex:1242–1245`). -/
def genSaddleMat (A : Matrix (Fin n_α) (Fin n) ℝ)
    (Q : Fin m → Matrix (Fin n_α) (Fin n_α) ℝ) (lam : Fin m → ℝ) :
    Matrix (Fin n_α ⊕ Fin n) (Fin n_α ⊕ Fin n) ℝ :=
  Matrix.fromBlocks (genQMat Q lam) A Aᵀ 0

/-- Definitional unfolding of `genSaddleMat`. -/
theorem genSaddleMat_def (A : Matrix (Fin n_α) (Fin n) ℝ)
    (Q : Fin m → Matrix (Fin n_α) (Fin n_α) ℝ) (lam : Fin m → ℝ) :
    genSaddleMat A Q lam = Matrix.fromBlocks (genQMat Q lam) A Aᵀ 0 :=
  rfl

/-- Convex generalized dual objective `d_α(λ) = pᵀ m_λ + (‖p‖_{S_λ}² + β_λ²) / 2`. -/
noncomputable def genConvexDualObj (p : Fin n_α → ℝ) (A : Matrix (Fin n_α) (Fin n) ℝ)
    (y : Fin n → ℝ) (Q : Fin m → Matrix (Fin n_α) (Fin n_α) ℝ) (Γ : Fin m → ℝ)
    (lam : Fin m → ℝ) : ℝ :=
  p ⬝ᵥ genMeanVec A y Q lam +
    (p ⬝ᵥ (genCovMat A Q lam *ᵥ p) + (genBeta A y Q Γ lam) ^ 2) / 2

/-- Definitional unfolding of `genConvexDualObj`. -/
theorem genConvexDualObj_def (p : Fin n_α → ℝ) (A : Matrix (Fin n_α) (Fin n) ℝ)
    (y : Fin n → ℝ) (Q : Fin m → Matrix (Fin n_α) (Fin n_α) ℝ) (Γ : Fin m → ℝ)
    (lam : Fin m → ℝ) :
    genConvexDualObj p A y Q Γ lam =
      p ⬝ᵥ genMeanVec A y Q lam +
        (p ⬝ᵥ (genCovMat A Q lam *ᵥ p) + (genBeta A y Q Γ lam) ^ 2) / 2 :=
  rfl

/-- Radial invex generalized dual objective `pᵀ m_λ + β_λ √(pᵀ S_λ p)`
(`\label{eq:app_optimal_invex_d_alpha}`, evaluated along `λ = ρ(φ)`). -/
noncomputable def genInvexDualObj (p : Fin n_α → ℝ) (A : Matrix (Fin n_α) (Fin n) ℝ)
    (y : Fin n → ℝ) (Q : Fin m → Matrix (Fin n_α) (Fin n_α) ℝ) (Γ : Fin m → ℝ)
    (lam : Fin m → ℝ) : ℝ :=
  p ⬝ᵥ genMeanVec A y Q lam +
    genBeta A y Q Γ lam * Real.sqrt (p ⬝ᵥ (genCovMat A Q lam *ᵥ p))

/-- Definitional unfolding of `genInvexDualObj`. -/
theorem genInvexDualObj_def (p : Fin n_α → ℝ) (A : Matrix (Fin n_α) (Fin n) ℝ)
    (y : Fin n → ℝ) (Q : Fin m → Matrix (Fin n_α) (Fin n_α) ℝ) (Γ : Fin m → ℝ)
    (lam : Fin m → ℝ) :
    genInvexDualObj p A y Q Γ lam =
      p ⬝ᵥ genMeanVec A y Q lam +
        genBeta A y Q Γ lam * Real.sqrt (p ⬝ᵥ (genCovMat A Q lam *ᵥ p)) :=
  rfl

end GeneralizedDualDefs

/-! ### Invexity-Preserving Radial Coordinate Transformation (Assumption 5) -/

section CoordinateTrafo

/-- **Assumption 5** (`\label{ass:invexity_coordinate_trafo}`, `main.tex:1406–1424`):
Radial coordinate decomposition `λ = κ_λ(λ) ρ(φ_λ(λ))` on the positive orthant `ℝ_{>0}^m` with
open parameter domain `Ω ⊆ ℝ^{m-1}` and invertible `[ρ(φ)  ∂ρ/∂φ]` for every `φ ∈ Ω`. -/
structure GenInvexTrafo (m : ℕ) (hm : 0 < m) where
  /-- Open reduced parameter domain `Ω ⊆ ℝ^{m-1}`. -/
  Ω : Set (Fin (m - 1) → ℝ)
  /-- Positive scalar radial map `κ_λ : ℝ_{>0}^m → ℝ_{>0}`. -/
  κ_lam : (Fin m → ℝ) → ℝ
  /-- Reduced coordinate map `φ_λ : ℝ_{>0}^m → Ω`. -/
  φ_lam : (Fin m → ℝ) → (Fin (m - 1) → ℝ)
  /-- Ray section map `ρ : Ω → ℝ_{>0}^m`. -/
  ρ : (Fin (m - 1) → ℝ) → (Fin m → ℝ)
  isOpen_Ω : IsOpen Ω
  kappa_pos : ∀ lam ∈ genPosOrthant m, 0 < κ_lam lam
  phi_mem : ∀ lam ∈ genPosOrthant m, φ_lam lam ∈ Ω
  rho_pos : ∀ φ ∈ Ω, ρ φ ∈ genPosOrthant m
  kappa_diff : DifferentiableOn ℝ κ_lam (genPosOrthant m)
  phi_diff : DifferentiableOn ℝ φ_lam (genPosOrthant m)
  rho_diff : DifferentiableOn ℝ ρ Ω
  recon : ∀ lam ∈ genPosOrthant m, κ_lam lam • ρ (φ_lam lam) = lam
  jac_bijective : ∀ φ ∈ Ω,
    Function.Bijective (fun q : ℝ × (Fin (m - 1) → ℝ) ↦ q.1 • ρ φ + fderiv ℝ ρ φ q.2)

/-- Augmented Jacobian matrix `[ρ(φ)  ∂ρ/∂φ] ∈ ℝ^{m × (1 + (m - 1))}`. -/
noncomputable def trafoJacobianMatrix {m : ℕ} (ρ : (Fin (m - 1) → ℝ) → (Fin m → ℝ))
    (φ : Fin (m - 1) → ℝ) : Matrix (Fin m) (Fin 1 ⊕ Fin (m - 1)) ℝ :=
  Matrix.of fun i col ↦ match col with
    | Sum.inl _ => ρ φ i
    | Sum.inr k => fderiv ℝ ρ φ (Pi.single k 1) i

end CoordinateTrafo

end Papers.arxiv_2603_16481
