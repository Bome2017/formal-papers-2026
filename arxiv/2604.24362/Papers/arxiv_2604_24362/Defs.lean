module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lennart Binkowski, "Practical lower bounds
   for hybrid quantum interior point methods in linear programming", arXiv:2604.24362,
   https://arxiv.org/abs/2604.24362. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Bipartite
public import CslibFrontier.Foundations.Quantum.Measurement
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import TauCeti.Analysis.Normed.Ring.StableSequence

/-!
# Core Definitions for Hybrid QIPM Lower Bounds (`arXiv:2604.24362`)

This module defines the mathematical objects appearing in Lennart Binkowski's preprint
*Practical lower bounds for hybrid quantum interior point methods in linear programming*
(`arXiv:2604.24362`):

## Main definitions

- `PrimalFeasible`, `DualFeasible`: feasibility predicates for standard-form linear programs
  and their duals (`equation:LinearProgram`, `equation:DualProgram`).
- `NewtonSystem`: primal-dual path-following Newton system (`equation:NewtonSystem`).
- `nesScalingSq`, `nesMatrix`, `nesRhs`, `nesDualUpdate`, `nesPrimalUpdate`: the Normal Equation
  System (NES, `equation:NormalEquationSystem`, `equation:NormalEquationSystemUpdates`).
- `basicBlock`, `nonbasicBlock`, `reducedMatrix`, `reducedNonbasic`, `mnesMatrix`, `mnesRhs`,
  `mnesDualYUpdate`, `mnesPrimalXUpdate`: the Modified Normal Equation System
  (MNES, `equation:ModifiedNormalEquationSystem`).
- `nullSpaceMatrix`, `ossMatrix`, `ossSquareMatrix`, `ossRhs`: the Orthogonal Subspace System
  (OSS, `equation:NullSpaceMatrix`, `equation:OrthogonalSubspaceSystem`).
- `rowSparsity`, `colSparsity`, `matrixSparsity`, `hermitianDilation`: matrix sparsity and
  non-Hermitian dilation (Footnote 2, Section 4.3).
- `matrixSigmaMax`, `matrixSigmaMin`, `matrixCondNumber`: extremal singular values and
  `ℓ²`-condition number reusing `LinearMap.singularValues` and `TauCeti.conditionNumber`.
- `amplitudeState`, `flagSuccessState`, `sparseIndexOracle`, `sparseEntryOracle`: quantum
  amplitude encoding, flag-qubit post-selection state, and sparse matrix access oracles
  (Section 3.2, `lemma:QueryCount`).
- `chebyshevInnerCeil`, `chebyshevOuterCeil`, `effectiveDifficulty`, `chebyshevQueryCount`,
  `quantumCycleLowerBound`: the Chebyshev-based QLSA query count (`lemma:QueryCount`) and
  single-solve quantum cycle lower bound (`equation:QuantumCost`).
-/

public section

namespace Papers.arxiv_2604_24362

open Matrix
open scoped ComplexOrder

section LinearProgramDefs

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Primal feasibility predicate for a linear program in standard form
`A x = b`, `x ≥ 0` (`equation:LinearProgram`, `main.tex:162-168`). -/
@[expose] def PrimalFeasible (A : Matrix ι κ ℝ) (b : ι → ℝ) (x : κ → ℝ) : Prop :=
  A *ᵥ x = b ∧ 0 ≤ x

/-- Dual feasibility predicate for the dual linear program `Aᵀ y + s = c`, `s ≥ 0`
(`equation:DualProgram`, `main.tex:173-179`). -/
@[expose] def DualFeasible (A : Matrix ι κ ℝ) (c : κ → ℝ) (y : ι → ℝ) (s : κ → ℝ) : Prop :=
  Aᵀ *ᵥ y + s = c ∧ 0 ≤ s

/-- Primal-dual path-following Newton system (`equation:NewtonSystem`, `main.tex:182-188`)
for step `(dx, dy, ds)` at iterate `(x, y, s)` with centering parameter `β` and duality-gap
target `μ`. -/
@[expose] def NewtonSystem (A : Matrix ι κ ℝ) (b : ι → ℝ) (c : κ → ℝ)
    (x : κ → ℝ) (y : ι → ℝ) (s : κ → ℝ) (β μ : ℝ)
    (dx : κ → ℝ) (dy : ι → ℝ) (ds : κ → ℝ) : Prop :=
  A *ᵥ dx = b - A *ᵥ x ∧
    Aᵀ *ᵥ dy + ds = c - Aᵀ *ᵥ y - s ∧
    ∀ i : κ, x i * ds i + s i * dx i = β * μ - x i * s i

end LinearProgramDefs

section NESDefs

/-- Squared scaling diagonal matrix `D² = X S⁻¹ = diag(xᵢ / sᵢ)` appearing in the NES
(`main.tex:201-202`). -/
noncomputable def nesScalingSq {κ : Type*} [DecidableEq κ] (x s : κ → ℝ) : Matrix κ κ ℝ :=
  diagonal (fun i ↦ x i / s i)

/-- Normal Equation System (NES) matrix `M = A D² Aᵀ = A X S⁻¹ Aᵀ`
(`equation:NormalEquationSystem`, `main.tex:202`). -/
noncomputable def nesMatrix {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ ℝ) (x s : κ → ℝ) : Matrix ι ι ℝ :=
  A * nesScalingSq x s * Aᵀ

/-- Normal Equation System (NES) right-hand side
`σ = A D² c - M y - β μ A S⁻¹ 1 + b - A x` (`main.tex:203`). -/
noncomputable def nesRhs {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ ℝ) (b : ι → ℝ) (c : κ → ℝ)
    (x : κ → ℝ) (y : ι → ℝ) (s : κ → ℝ) (β μ : ℝ) : ι → ℝ :=
  A *ᵥ (nesScalingSq x s *ᵥ c) - nesMatrix A x s *ᵥ y -
    (β * μ) • (A *ᵥ (fun i ↦ (s i)⁻¹)) + b - A *ᵥ x

/-- Postprocessing formula for the dual slack update `Δs = c - Aᵀ y - s - Aᵀ Δy`
(`equation:NormalEquationSystemUpdates`, `main.tex:212`). -/
def nesDualUpdate {ι κ : Type*} [Fintype ι] (A : Matrix ι κ ℝ) (c : κ → ℝ)
    (y : ι → ℝ) (s : κ → ℝ) (dy : ι → ℝ) : κ → ℝ :=
  c - Aᵀ *ᵥ y - s - Aᵀ *ᵥ dy

/-- Postprocessing formula for the primal update `Δx = β μ S⁻¹ 1 - x - D² Δs`
(`equation:NormalEquationSystemUpdates`, `main.tex:213`). -/
noncomputable def nesPrimalUpdate {κ : Type*} [Fintype κ] [DecidableEq κ]
    (x s : κ → ℝ) (β μ : ℝ) (ds : κ → ℝ) : κ → ℝ :=
  (fun i ↦ β * μ * (s i)⁻¹) - x - nesScalingSq x s *ᵥ ds

/-- Diagonal characterization of `nesScalingSq`. -/
theorem nesScalingSq_eq_diagonal {κ : Type*} [DecidableEq κ] (x s : κ → ℝ) :
    nesScalingSq x s = diagonal (fun i ↦ x i / s i) := by
  rfl

/-- Factored characterization of `nesMatrix`. -/
theorem nesMatrix_eq_mul {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ ℝ) (x s : κ → ℝ) :
    nesMatrix A x s = A * nesScalingSq x s * Aᵀ := by
  rfl

/-- Characterization of `nesRhs`. -/
theorem nesRhs_eq {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ ℝ) (b : ι → ℝ) (c : κ → ℝ)
    (x : κ → ℝ) (y : ι → ℝ) (s : κ → ℝ) (β μ : ℝ) :
    nesRhs A b c x y s β μ =
      A *ᵥ (nesScalingSq x s *ᵥ c) - nesMatrix A x s *ᵥ y -
        (β * μ) • (A *ᵥ (fun i ↦ (s i)⁻¹)) + b - A *ᵥ x := by
  rfl

/-- Characterization of `nesDualUpdate`. -/
theorem nesDualUpdate_eq {ι κ : Type*} [Fintype ι] (A : Matrix ι κ ℝ) (c : κ → ℝ)
    (y : ι → ℝ) (s : κ → ℝ) (dy : ι → ℝ) :
    nesDualUpdate A c y s dy = c - Aᵀ *ᵥ y - s - Aᵀ *ᵥ dy := by
  rfl

/-- Characterization of `nesPrimalUpdate`. -/
theorem nesPrimalUpdate_eq {κ : Type*} [Fintype κ] [DecidableEq κ]
    (x s : κ → ℝ) (β μ : ℝ) (ds : κ → ℝ) :
    nesPrimalUpdate x s β μ ds = (fun i ↦ β * μ * (s i)⁻¹) - x - nesScalingSq x s *ᵥ ds := by
  rfl

end NESDefs

section BasisAndMNESDefs

/-- Basic square submatrix `A_B` obtained by selecting the `ι`-indexed basic columns of `A`
via a column partition `e : ι ⊕ ν ≃ κ` (`main.tex:220`). -/
def basicBlock {ι ν κ : Type*} (A : Matrix ι κ ℝ) (e : ι ⊕ ν ≃ κ) : Matrix ι ι ℝ :=
  A.submatrix id (e ∘ Sum.inl)

/-- Non-basic submatrix `A_N` obtained by selecting the `ν`-indexed non-basic columns of `A`
via a column partition `e : ι ⊕ ν ≃ κ` (`main.tex:238`). -/
def nonbasicBlock {ι ν κ : Type*} (A : Matrix ι κ ℝ) (e : ι ⊕ ν ≃ κ) : Matrix ι ν ℝ :=
  A.submatrix id (e ∘ Sum.inr)

/-- Preprocessed constraint matrix `Â = A_B⁻¹ A` (`main.tex:222`). -/
noncomputable def reducedMatrix {ι ν κ : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι κ ℝ) (e : ι ⊕ ν ≃ κ) : Matrix ι κ ℝ :=
  (basicBlock A e)⁻¹ * A

/-- Reduced non-basic block `F̄ = A_B⁻¹ A_N` (`main.tex:243`, `main.tex:524`). -/
noncomputable def reducedNonbasic {ι ν κ : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι κ ℝ) (e : ι ⊕ ν ≃ κ) : Matrix ι ν ℝ :=
  (basicBlock A e)⁻¹ * nonbasicBlock A e

/-- Basic diagonal scaling matrix `D_B = diag(√(x_B / s_B))` (`main.tex:229`). -/
noncomputable def basicScaling {ι ν κ : Type*} [DecidableEq ι]
    (e : ι ⊕ ν ≃ κ) (x s : κ → ℝ) : Matrix ι ι ℝ :=
  diagonal (fun i ↦ Real.sqrt (x (e (.inl i)) / s (e (.inl i))))

/-- Inverse basic diagonal scaling matrix `D_B⁻¹ = diag((√(x_B / s_B))⁻¹)` (`main.tex:230`). -/
noncomputable def basicScalingInv {ι ν κ : Type*} [DecidableEq ι]
    (e : ι ⊕ ν ≃ κ) (x s : κ → ℝ) : Matrix ι ι ℝ :=
  diagonal (fun i ↦ (Real.sqrt (x (e (.inl i)) / s (e (.inl i))))⁻¹)

/-- Modified Normal Equation System (MNES) matrix
`M̂ = D_B⁻¹ A_B⁻¹ M (D_B⁻¹ A_B⁻¹)ᵀ` (`equation:ModifiedNormalEquationSystem`, `main.tex:230`). -/
noncomputable def mnesMatrix {ι ν κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (A : Matrix ι κ ℝ) (e : ι ⊕ ν ≃ κ)
    (x s : κ → ℝ) : Matrix ι ι ℝ :=
  let P := basicScalingInv e x s * (basicBlock A e)⁻¹
  P * nesMatrix A x s * Pᵀ

/-- Modified Normal Equation System (MNES) right-hand side `σ̂ = D_B⁻¹ A_B⁻¹ σ`
(`main.tex:231`). -/
noncomputable def mnesRhs {ι ν κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (A : Matrix ι κ ℝ) (e : ι ⊕ ν ≃ κ)
    (b : ι → ℝ) (c : κ → ℝ) (x : κ → ℝ) (y : ι → ℝ) (s : κ → ℝ) (β μ : ℝ) : ι → ℝ :=
  (basicScalingInv e x s * (basicBlock A e)⁻¹) *ᵥ nesRhs A b c x y s β μ

/-- Residual-transfer correction vector `v = (D_B r̂, 0)` supported on the basic coordinates
(`main.tex:234`). -/
noncomputable def mnesResidualCorrection {ι ν κ : Type*} [Fintype ι] [DecidableEq ι]
    (e : ι ⊕ ν ≃ κ) (x s : κ → ℝ) (rHat : ι → ℝ) : κ → ℝ :=
  fun k ↦ match e.symm k with
    | .inl i => (basicScaling e x s *ᵥ rHat) i
    | .inr _ => 0

/-- MNES dual variable update `Δ̃y = (D_B⁻¹ A_B⁻¹)ᵀ z̃` (`main.tex:234`). -/
noncomputable def mnesDualYUpdate {ι ν κ : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι κ ℝ) (e : ι ⊕ ν ≃ κ) (x s : κ → ℝ) (z : ι → ℝ) : ι → ℝ :=
  (basicScalingInv e x s * (basicBlock A e)⁻¹)ᵀ *ᵥ z

/-- MNES primal update `Δ̃x = β μ S⁻¹ 1 - x - D² Δ̃s - v` (`main.tex:234`). -/
noncomputable def mnesPrimalXUpdate {ι ν κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (e : ι ⊕ ν ≃ κ)
    (x s : κ → ℝ) (β μ : ℝ) (ds : κ → ℝ) (rHat : ι → ℝ) : κ → ℝ :=
  nesPrimalUpdate x s β μ ds - mnesResidualCorrection e x s rHat

/-- Entry evaluation of `basicBlock`. -/
theorem basicBlock_apply {ι ν κ : Type*} (A : Matrix ι κ ℝ) (e : ι ⊕ ν ≃ κ) (r i : ι) :
    basicBlock A e r i = A r (e (.inl i)) := by
  rfl

/-- Entry evaluation of `nonbasicBlock`. -/
theorem nonbasicBlock_apply {ι ν κ : Type*} (A : Matrix ι κ ℝ) (e : ι ⊕ ν ≃ κ) (r : ι) (j : ν) :
    nonbasicBlock A e r j = A r (e (.inr j)) := by
  rfl

/-- Factorization of `reducedMatrix`. -/
theorem reducedMatrix_eq_mul {ι ν κ : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι κ ℝ) (e : ι ⊕ ν ≃ κ) :
    reducedMatrix A e = (basicBlock A e)⁻¹ * A := by
  rfl

/-- Factorization of `reducedNonbasic`. -/
theorem reducedNonbasic_eq_mul {ι ν κ : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι κ ℝ) (e : ι ⊕ ν ≃ κ) :
    reducedNonbasic A e = (basicBlock A e)⁻¹ * nonbasicBlock A e := by
  rfl

/-- Diagonal characterization of `basicScaling`. -/
theorem basicScaling_eq_diagonal {ι ν κ : Type*} [DecidableEq ι]
    (e : ι ⊕ ν ≃ κ) (x s : κ → ℝ) :
    basicScaling e x s = diagonal (fun i ↦ Real.sqrt (x (e (.inl i)) / s (e (.inl i)))) := by
  rfl

/-- Diagonal characterization of `basicScalingInv`. -/
theorem basicScalingInv_eq_diagonal {ι ν κ : Type*} [DecidableEq ι]
    (e : ι ⊕ ν ≃ κ) (x s : κ → ℝ) :
    basicScalingInv e x s =
      diagonal (fun i ↦ (Real.sqrt (x (e (.inl i)) / s (e (.inl i))))⁻¹) := by
  rfl

/-- Matrix factorization of `mnesMatrix`. -/
theorem mnesMatrix_eq_mul {ι ν κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (A : Matrix ι κ ℝ) (e : ι ⊕ ν ≃ κ) (x s : κ → ℝ) :
    mnesMatrix A e x s =
      (basicScalingInv e x s * (basicBlock A e)⁻¹) * nesMatrix A x s *
        (basicScalingInv e x s * (basicBlock A e)⁻¹)ᵀ := by
  rfl

/-- Matrix-vector characterization of `mnesRhs`. -/
theorem mnesRhs_eq_mulVec {ι ν κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (A : Matrix ι κ ℝ) (e : ι ⊕ ν ≃ κ)
    (b : ι → ℝ) (c : κ → ℝ) (x : κ → ℝ) (y : ι → ℝ) (s : κ → ℝ) (β μ : ℝ) :
    mnesRhs A e b c x y s β μ =
      (basicScalingInv e x s * (basicBlock A e)⁻¹) *ᵥ nesRhs A b c x y s β μ := by
  rfl

/-- Basic-coordinate evaluation of `mnesResidualCorrection`. -/
theorem mnesResidualCorrection_apply_inl {ι ν κ : Type*} [Fintype ι] [DecidableEq ι]
    (e : ι ⊕ ν ≃ κ) (x s : κ → ℝ) (rHat : ι → ℝ) (i : ι) :
    mnesResidualCorrection e x s rHat (e (.inl i)) = (basicScaling e x s *ᵥ rHat) i := by
  unfold mnesResidualCorrection
  simp

/-- Non-basic-coordinate evaluation of `mnesResidualCorrection`. -/
theorem mnesResidualCorrection_apply_inr {ι ν κ : Type*} [Fintype ι] [DecidableEq ι]
    (e : ι ⊕ ν ≃ κ) (x s : κ → ℝ) (rHat : ι → ℝ) (j : ν) :
    mnesResidualCorrection e x s rHat (e (.inr j)) = 0 := by
  unfold mnesResidualCorrection
  simp

/-- Matrix-vector characterization of `mnesDualYUpdate`. -/
theorem mnesDualYUpdate_eq_mulVec {ι ν κ : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι κ ℝ) (e : ι ⊕ ν ≃ κ) (x s : κ → ℝ) (z : ι → ℝ) :
    mnesDualYUpdate A e x s z = (basicScalingInv e x s * (basicBlock A e)⁻¹)ᵀ *ᵥ z := by
  rfl

/-- Difference characterization of `mnesPrimalXUpdate`. -/
theorem mnesPrimalXUpdate_eq_sub {ι ν κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (e : ι ⊕ ν ≃ κ)
    (x s : κ → ℝ) (β μ : ℝ) (ds : κ → ℝ) (rHat : ι → ℝ) :
    mnesPrimalXUpdate e x s β μ ds rHat =
      nesPrimalUpdate x s β μ ds - mnesResidualCorrection e x s rHat := by
  rfl

end BasisAndMNESDefs

section OSSDefs

/-- Null-space basis matrix `V` with basic block `A_B⁻¹ A_N` and non-basic block `-I`
(`equation:NullSpaceMatrix`, `main.tex:240-246`). -/
noncomputable def nullSpaceMatrix {ι ν κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq ν]
    (A : Matrix ι κ ℝ) (e : ι ⊕ ν ≃ κ) : Matrix κ ν ℝ :=
  Matrix.of fun k j ↦ match e.symm k with
    | .inl i => reducedNonbasic A e i j
    | .inr j' => -(1 : Matrix ν ν ℝ) j' j

/-- Orthogonal Subspace System (OSS) matrix `O = [-X Aᵀ | S V]` with columns indexed by `ι ⊕ ν`
(`equation:OrthogonalSubspaceSystem`, `main.tex:256`). -/
noncomputable def ossMatrix {ι ν κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq ν]
    (A : Matrix ι κ ℝ) (e : ι ⊕ ν ≃ κ) (x s : κ → ℝ) : Matrix κ (ι ⊕ ν) ℝ :=
  Matrix.of fun k c ↦ match c with
    | .inl i => -(x k * A i k)
    | .inr j => s k * nullSpaceMatrix A e k j

/-- Square `κ × κ` reindexing of the OSS matrix `O` using the column equivalence `e : ι ⊕ ν ≃ κ`
(`equation:OrthogonalSubspaceSystem`, `main.tex:256`). -/
noncomputable def ossSquareMatrix {ι ν κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq ν]
    (A : Matrix ι κ ℝ) (e : ι ⊕ ν ≃ κ) (x s : κ → ℝ) : Matrix κ κ ℝ :=
  (ossMatrix A e x s).submatrix id e.symm

/-- Orthogonal Subspace System (OSS) right-hand side `τ = β μ 1 - X s` (`main.tex:257`). -/
def ossRhs {κ : Type*} (x s : κ → ℝ) (β μ : ℝ) : κ → ℝ :=
  fun k ↦ β * μ - x k * s k

/-- Canonical strictly positive infeasible-start iterate `x₀ = 1_n` (`main.tex:467`). -/
def canonicalInitX (κ : Type*) : κ → ℝ := fun _ ↦ 1

/-- Canonical initial dual iterate `y₀ = 0_m` (`main.tex:467`). -/
def canonicalInitY (ι : Type*) : ι → ℝ := fun _ ↦ 0

/-- Canonical initial dual slack iterate `s₀ = 1_n` (`main.tex:467`). -/
def canonicalInitS (κ : Type*) : κ → ℝ := fun _ ↦ 1

/-- Entries of `nullSpaceMatrix A e` on basic coordinates equal `F̄ = A_B⁻¹ A_N`. -/
theorem nullSpaceMatrix_apply_inl {ι ν κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq ν]
    (A : Matrix ι κ ℝ) (e : ι ⊕ ν ≃ κ) (i : ι) (j : ν) :
    nullSpaceMatrix A e (e (.inl i)) j = reducedNonbasic A e i j := by
  unfold nullSpaceMatrix
  simp

/-- Entries of `nullSpaceMatrix A e` on non-basic coordinates equal `-I`. -/
theorem nullSpaceMatrix_apply_inr {ι ν κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq ν]
    (A : Matrix ι κ ℝ) (e : ι ⊕ ν ≃ κ) (j₁ j₂ : ν) :
    nullSpaceMatrix A e (e (.inr j₁)) j₂ = -(1 : Matrix ν ν ℝ) j₁ j₂ := by
  unfold nullSpaceMatrix
  simp

/-- Left-block entries of `ossMatrix`. -/
theorem ossMatrix_apply_inl {ι ν κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq ν]
    (A : Matrix ι κ ℝ) (e : ι ⊕ ν ≃ κ) (x s : κ → ℝ) (k : κ) (i : ι) :
    ossMatrix A e x s k (.inl i) = -(x k * A i k) := by
  rfl

/-- Right-block entries of `ossMatrix`. -/
theorem ossMatrix_apply_inr {ι ν κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq ν]
    (A : Matrix ι κ ℝ) (e : ι ⊕ ν ≃ κ) (x s : κ → ℝ) (k : κ) (j : ν) :
    ossMatrix A e x s k (.inr j) = s k * nullSpaceMatrix A e k j := by
  rfl

/-- Entry evaluation of `ossSquareMatrix`. -/
theorem ossSquareMatrix_apply {ι ν κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq ν]
    (A : Matrix ι κ ℝ) (e : ι ⊕ ν ≃ κ) (x s : κ → ℝ) (k₁ k₂ : κ) :
    ossSquareMatrix A e x s k₁ k₂ = ossMatrix A e x s k₁ (e.symm k₂) := by
  rfl

/-- Entry evaluation of `ossRhs`. -/
theorem ossRhs_apply {κ : Type*} (x s : κ → ℝ) (β μ : ℝ) (k : κ) :
    ossRhs x s β μ k = β * μ - x k * s k := by
  rfl

/-- Entry evaluation of `canonicalInitX`. -/
theorem canonicalInitX_apply {κ : Type*} (k : κ) :
    canonicalInitX κ k = 1 := by
  rfl

/-- Entry evaluation of `canonicalInitY`. -/
theorem canonicalInitY_apply {ι : Type*} (i : ι) :
    canonicalInitY ι i = 0 := by
  rfl

/-- Entry evaluation of `canonicalInitS`. -/
theorem canonicalInitS_apply {κ : Type*} (k : κ) :
    canonicalInitS κ k = 1 := by
  rfl

end OSSDefs

section SparsityAndDilationDefs

/-- Number of non-zero entries in row `i` of a matrix `M`. -/
noncomputable def rowSparsity {ι κ R : Type*} [Fintype κ] [Zero R]
    (M : Matrix ι κ R) (i : ι) : ℕ := by
  classical
  exact (Finset.univ.filter fun j ↦ M i j ≠ 0).card

/-- Number of non-zero entries in column `j` of a matrix `M`. -/
noncomputable def colSparsity {ι κ R : Type*} [Fintype ι] [Zero R]
    (M : Matrix ι κ R) (j : κ) : ℕ := by
  classical
  exact (Finset.univ.filter fun i ↦ M i j ≠ 0).card

/-- Sparsity `s(M)` of a matrix `M`, defined as the maximum over all row and column sparsities
(`main.tex:423`, `main.tex:502`). -/
noncomputable def matrixSparsity {ι κ R : Type*} [Fintype ι] [Fintype κ] [Zero R]
    (M : Matrix ι κ R) : ℕ :=
  max (Finset.univ.sup (rowSparsity M)) (Finset.univ.sup (colSparsity M))

/-- Hermitian dilation `M̃ = [[0, M], [Mᴴ, 0]]` of a square matrix `M`
(Footnote 2, `main.tex:423`). -/
def hermitianDilation {ι 𝕜 : Type*} [RCLike 𝕜] (M : Matrix ι ι 𝕜) :
    Matrix (ι ⊕ ι) (ι ⊕ ι) 𝕜 :=
  Matrix.fromBlocks 0 M Mᴴ 0

/-- Characterization of `rowSparsity` as the cardinality of nonzero column indices. -/
theorem rowSparsity_eq_card {ι κ R : Type*} [Fintype κ] [Zero R] [DecidableEq R]
    (M : Matrix ι κ R) (i : ι) :
    rowSparsity M i = (Finset.univ.filter fun j ↦ M i j ≠ 0).card := by
  classical
  unfold rowSparsity
  congr 1
  ext j
  simp

/-- Characterization of `colSparsity` as the cardinality of nonzero row indices. -/
theorem colSparsity_eq_card {ι κ R : Type*} [Fintype ι] [Zero R] [DecidableEq R]
    (M : Matrix ι κ R) (j : κ) :
    colSparsity M j = (Finset.univ.filter fun i ↦ M i j ≠ 0).card := by
  classical
  unfold colSparsity
  congr 1
  ext i
  simp

/-- Expansion of `matrixSparsity` as the maximum of row and column maxima. -/
theorem matrixSparsity_eq_max {ι κ R : Type*} [Fintype ι] [Fintype κ] [Zero R]
    (M : Matrix ι κ R) :
    matrixSparsity M = max (Finset.univ.sup (rowSparsity M))
      (Finset.univ.sup (colSparsity M)) := by
  rfl

/-- Block-matrix characterization of `hermitianDilation`. -/
theorem hermitianDilation_eq_fromBlocks {ι 𝕜 : Type*} [RCLike 𝕜] (M : Matrix ι ι 𝕜) :
    hermitianDilation M = Matrix.fromBlocks 0 M Mᴴ 0 := by
  rfl

/-- Top-left block entries of `hermitianDilation M` vanish. -/
theorem hermitianDilation_apply_inl_inl {ι 𝕜 : Type*} [RCLike 𝕜] (M : Matrix ι ι 𝕜) (i j : ι) :
    hermitianDilation M (.inl i) (.inl j) = 0 := by
  rfl

/-- Top-right block entries of `hermitianDilation M` equal `M i j`. -/
theorem hermitianDilation_apply_inl_inr {ι 𝕜 : Type*} [RCLike 𝕜] (M : Matrix ι ι 𝕜) (i j : ι) :
    hermitianDilation M (.inl i) (.inr j) = M i j := by
  rfl

/-- Bottom-left block entries of `hermitianDilation M` equal `Mᴴ i j`. -/
theorem hermitianDilation_apply_inr_inl {ι 𝕜 : Type*} [RCLike 𝕜] (M : Matrix ι ι 𝕜) (i j : ι) :
    hermitianDilation M (.inr i) (.inl j) = Mᴴ i j := by
  rfl

/-- Bottom-right block entries of `hermitianDilation M` vanish. -/
theorem hermitianDilation_apply_inr_inr {ι 𝕜 : Type*} [RCLike 𝕜] (M : Matrix ι ι 𝕜) (i j : ι) :
    hermitianDilation M (.inr i) (.inr j) = 0 := by
  rfl

end SparsityAndDilationDefs

section SpectralAndConditionDefs

variable {ι κ 𝕜 : Type*} [RCLike 𝕜] [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- Largest singular value `σ_max(M)` of a matrix `M` via `LinearMap.singularValues`. -/
noncomputable def matrixSigmaMax (M : Matrix ι κ 𝕜) : ℝ :=
  M.toEuclideanLin.singularValues 0

/-- Smallest singular value `σ_min(M)` of a matrix `M` at index `min(|ι|, |κ|) - 1`. -/
noncomputable def matrixSigmaMin (M : Matrix ι κ 𝕜) : ℝ :=
  M.toEuclideanLin.singularValues (min (Fintype.card ι) (Fintype.card κ) - 1)

/-- Evaluation lemma for `matrixSigmaMax`. -/
theorem matrixSigmaMax_eq (M : Matrix ι κ 𝕜) :
    matrixSigmaMax M = M.toEuclideanLin.singularValues 0 := by
  rfl

/-- Evaluation lemma for `matrixSigmaMin`. -/
theorem matrixSigmaMin_eq (M : Matrix ι κ 𝕜) :
    matrixSigmaMin M =
      M.toEuclideanLin.singularValues (min (Fintype.card ι) (Fintype.card κ) - 1) := by
  rfl

/-- Euclidean (`ℓ²`) condition number `κ(M)` of a square matrix `M`, defined directly via
`TauCeti.conditionNumber` on `Matrix.toEuclideanCLM M`. -/
noncomputable def matrixCondNumber [DecidableEq ι] (M : Matrix ι ι 𝕜) : ℝ :=
  TauCeti.conditionNumber (Matrix.toEuclideanCLM (n := ι) (𝕜 := 𝕜) M)

/-- Evaluation lemma for `matrixCondNumber`. -/
theorem matrixCondNumber_eq [DecidableEq ι] (M : Matrix ι ι 𝕜) :
    matrixCondNumber M = TauCeti.conditionNumber (Matrix.toEuclideanCLM (n := ι) (𝕜 := 𝕜) M) := by
  rfl

end SpectralAndConditionDefs

section QuantumAndCostDefs

/-- Amplitude-encoded quantum state `|v⟩ = ‖v‖⁻¹ ∑ᵢ vᵢ |i⟩` in `ℂᵈ`
(`equation:AmplitudeEncoding`, `main.tex:294-296`), built on `Cslib.Quantum.ket`. -/
noncomputable def amplitudeState {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : EuclideanSpace ℝ ι) : EuclideanSpace ℂ ι :=
  ((‖v‖⁻¹ : ℝ) : ℂ) • ∑ i : ι, (v.ofLp i : ℂ) • Cslib.Quantum.ket i

/-- Flag-qubit heralded quantum state `|η⟩ = |0⟩|ψ⟩ + |1⟩|φ⟩ ∈ ℂ² ⊗ ℂᵈ`
(`main.tex:383-385`), built on `Cslib.Quantum.prodState` and `Cslib.Quantum.ket`. -/
noncomputable def flagSuccessState {ι : Type*}
    (ψ φ : EuclideanSpace ℂ ι) : EuclideanSpace ℂ (Fin 2 × ι) :=
  Cslib.Quantum.prodState (Cslib.Quantum.ket (0 : Fin 2)) ψ +
    Cslib.Quantum.prodState (Cslib.Quantum.ket (1 : Fin 2)) φ

/-- Sparse matrix-entry query oracle `O_M : |j, k, z⟩ ↦ |j, k, z ⊕ M_{jk}⟩` on an additive
abelian 2-torsion bitstring register `Z` (`lemma:QueryCount`, `main.tex:430`). -/
def sparseEntryOracle {ι Z : Type*} [AddGroup Z]
    (M : ι → ι → Z) (p : ι × ι × Z) : ι × ι × Z :=
  (p.1, p.2.1, p.2.2 + M p.1 p.2.1)

/-- Sparse row-index query oracle `O_F : |j, l⟩ ↦ |j, ι(j, l)⟩`
(`lemma:QueryCount`, `main.tex:430`). -/
def sparseIndexOracle {ι κ : Type*} (idx : ι → κ → κ) (p : ι × κ) : ι × κ :=
  (p.1, idx p.1 p.2)

/-- Inner ceiling `⌈γ² · log₂(γ / ε)⌉` in Lemma 1 (`lemma:QueryCount`) and Equation (10)
(`equation:QuantumCost`, `main.tex:426`, `main.tex:444`). -/
noncomputable def chebyshevInnerCeil (γ ε : ℝ) : ℕ :=
  ⌈γ ^ 2 * Real.logb 2 (γ / ε)⌉₊

/-- Outer ceiling `⌈√(K · log₂((4 / ε) · K))⌉` with `K = chebyshevInnerCeil γ ε`
(`main.tex:426`, `main.tex:444`). -/
noncomputable def chebyshevOuterCeil (γ ε : ℝ) : ℕ :=
  let K : ℝ := (chebyshevInnerCeil γ ε : ℝ)
  ⌈Real.sqrt (K * Real.logb 2 (4 / ε * K))⌉₊

/-- Effective difficulty `γ = s · κ` of a linear system (`main.tex:446`). -/
def effectiveDifficulty (s κ : ℝ) : ℝ :=
  s * κ

/-- Chebyshev-based functional QLSA query count formula `Q(s, κ, ε, n_QAA)` from Lemma 1
(`lemma:QueryCount`, `main.tex:422-433`, citing Lefterovici et al. Lemma 5). -/
noncomputable def chebyshevQueryCount (s κ ε nQAA : ℝ) : ℝ :=
  8 * (chebyshevOuterCeil (effectiveDifficulty s κ) ε : ℝ) * nQAA

/-- Total quantum processor cycle lower bound for solving a `d`-dimensional linear system with
effective difficulty `γ = s · κ` to precision `ε` under copy-access tomography and `n_QAA = 1`
(`equation:QuantumCost`, `main.tex:443-446`). -/
noncomputable def quantumCycleLowerBound (d : ℕ) (γ ε : ℝ) : ℝ :=
  8 * ((d : ℝ) - 1) / ε ^ 2 * (chebyshevOuterCeil γ ε : ℝ)

/-- Evaluation of `sparseEntryOracle`. -/
theorem sparseEntryOracle_apply {ι Z : Type*} [AddGroup Z]
    (M : ι → ι → Z) (j k : ι) (z : Z) :
    sparseEntryOracle M (j, k, z) = (j, k, z + M j k) := by
  rfl

/-- Evaluation of `sparseIndexOracle`. -/
theorem sparseIndexOracle_apply {ι κ : Type*} (idx : ι → κ → κ) (j : ι) (l : κ) :
    sparseIndexOracle idx (j, l) = (j, idx j l) := by
  rfl

/-- Product characterization of `effectiveDifficulty`. -/
theorem effectiveDifficulty_eq_mul (s κ : ℝ) :
    effectiveDifficulty s κ = s * κ := by
  rfl

/-- Expansion of `chebyshevInnerCeil`. -/
theorem chebyshevInnerCeil_eq (γ ε : ℝ) :
    chebyshevInnerCeil γ ε = ⌈γ ^ 2 * Real.logb 2 (γ / ε)⌉₊ := by
  rfl

/-- Expansion of `chebyshevOuterCeil`. -/
theorem chebyshevOuterCeil_eq (γ ε : ℝ) :
    chebyshevOuterCeil γ ε =
      ⌈Real.sqrt ((chebyshevInnerCeil γ ε : ℝ) *
        Real.logb 2 (4 / ε * (chebyshevInnerCeil γ ε : ℝ)))⌉₊ := by
  rfl

/-- Expansion of `chebyshevQueryCount`. -/
theorem chebyshevQueryCount_eq (s κ ε nQAA : ℝ) :
    chebyshevQueryCount s κ ε nQAA =
      8 * (chebyshevOuterCeil (effectiveDifficulty s κ) ε : ℝ) * nQAA := by
  rfl

/-- Expansion of `quantumCycleLowerBound`. -/
theorem quantumCycleLowerBound_eq (d : ℕ) (γ ε : ℝ) :
    quantumCycleLowerBound d γ ε =
      8 * ((d : ℝ) - 1) / ε ^ 2 * (chebyshevOuterCeil γ ε : ℝ) := by
  rfl

/-- Evaluation of `amplitudeState`. -/
theorem amplitudeState_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : EuclideanSpace ℝ ι) :
    amplitudeState v =
      ((‖v‖⁻¹ : ℝ) : ℂ) • ∑ i : ι, (v.ofLp i : ℂ) • Cslib.Quantum.ket i := by
  rfl

/-- Evaluation of `flagSuccessState`. -/
theorem flagSuccessState_eq {ι : Type*} (ψ φ : EuclideanSpace ℂ ι) :
    flagSuccessState ψ φ =
      Cslib.Quantum.prodState (Cslib.Quantum.ket (0 : Fin 2)) ψ +
        Cslib.Quantum.prodState (Cslib.Quantum.ket (1 : Fin 2)) φ := by
  rfl

end QuantumAndCostDefs

end Papers.arxiv_2604_24362

end
