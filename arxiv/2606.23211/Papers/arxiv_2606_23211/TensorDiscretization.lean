module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angela Monti, Fasma Diele, Carmela Marangi,
   "Turing-region preservation in matrix-oriented splitting methods for reaction-diffusion
   systems", arXiv:2606.23211, https://arxiv.org/abs/2606.23211. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import PaperLib.NumericalAnalysis.FiniteDifference.NeumannLaplacian
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exp

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Tensor-Product Discretizations, Matrix-Oriented MOL, and Diffusive Subflows

Splitting scheme enumerations, Kronecker-sum vs matrix-oriented method-of-lines equivalence
(`\eqref{eq:MOL_intro}`, `\eqref{eq:A_intro}`, `\eqref{eq:MOLmatricial}`), rank-one tensor
eigenmodes, ECDF Neumann Laplacian eigenpairs (`\eqref{eq:mu_modes}`), and the exact and
implicit-Euler diffusive Sylvester steps (`arXiv:2606.23211`,
Sections `\ref{sec:1}`–`\ref{sec:turing}`).

## Main declarations

* `DiffusionScheme`, `ReactionScheme`, `ReactionClass`, `ReactionScheme.IsSymplecticFamily`,
  `ReactionScheme.reactionClass`.
* `kronDiffOperator`, `matrixDiffOperator`, `vec_matrixDiffOperator_eq_kronDiffOperator_mulVec`,
  `tensorMode`, `vec_tensorMode`, `matrixDiffOperator_tensor`, `kronDiffOperator_mulVec_tensor`,
  `ecdfNeumannModeEig`, `ecdfNeumannModeEig_nonneg`, `ecdfNeumannLaplacian_eigenpair`.
* `entrywiseMap`, `mol_matricial_iff_vec`, `hasDerivAt_mol_matricial_iff_vec`.
* `exactDiffFlow`, `hasDerivAt_exactDiffFlow_apply`, `IsIEDiffStep`,
  `isIEDiffStep_iff_sylvesterMap`, `exactDiffFlow_tensor`, `isIEDiffStep_tensor`.

## Source correspondence

- `main_arxiv.tex` (`arXiv:2606.23211`):
  `\label{sec:1}` (`\eqref{eq:MOL_intro}`, `\eqref{eq:A_intro}`, `\eqref{eq:MOLmatricial}`),
  `\label{sec:first_order_families}` (Table `\ref{tab:reaction_variants}`),
  `\label{sec:motivating_examples}` (ECDF Neumann discretization), and `\label{sec:turing}`
  (`\eqref{eq:mu_modes}`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2606_23211

open Matrix NormedSpace
open scoped Kronecker

/-! ### 1. First-Order Diffusion and Reaction Splitting Families -/

/-- Diffusive-step discretization type: implicit Euler (`IE`) or exact matrix exponential (`EX`).
-/
inductive DiffusionScheme : Type
  | ie : DiffusionScheme
  | ex : DiffusionScheme
  deriving DecidableEq, Repr

/-- Local first-order reaction integrators (`EE` plus the eight schemes of `\mathfrak S`). -/
inductive ReactionScheme : Type
  | ee : ReactionScheme
  | se : ReactionScheme
  | evse : ReactionScheme
  | ase : ReactionScheme
  | evase : ReactionScheme
  | pe : ReactionScheme
  | evpe : ReactionScheme
  | ape : ReactionScheme
  | evape : ReactionScheme
  deriving DecidableEq, Repr

/-- The five linearly distinct reaction Jacobian classes (`EE, ASE/APE, SE/PE, EVSE/EVPE,
EVASE/EVAPE`). -/
inductive ReactionClass : Type
  | ee : ReactionClass
  | ase : ReactionClass
  | se : ReactionClass
  | evse : ReactionClass
  | evase : ReactionClass
  deriving DecidableEq, Repr

/-- Predicate identifying the eight symplectic/Poisson reaction schemes `\mathfrak S`. -/
def ReactionScheme.IsSymplecticFamily (s : ReactionScheme) : Prop := s ≠ .ee

/-- Definitional characterization of `ReactionScheme.IsSymplecticFamily`. -/
theorem ReactionScheme.isSymplecticFamily_iff (s : ReactionScheme) :
    s.IsSymplecticFamily ↔ s ≠ .ee := Iff.rfl

/-- Canonical map from all nine reaction schemes to the five Jacobian classes. -/
def ReactionScheme.reactionClass : ReactionScheme → ReactionClass
  | .ee => .ee
  | .se => .se
  | .pe => .se
  | .ase => .ase
  | .ape => .ase
  | .evse => .evse
  | .evpe => .evse
  | .evase => .evase
  | .evape => .evase

/-- Definitional unfolding of `ReactionScheme.reactionClass`. -/
theorem ReactionScheme.reactionClass_def (s : ReactionScheme) :
    s.reactionClass = match s with
      | .ee => .ee
      | .se => .se
      | .pe => .se
      | .ase => .ase
      | .ape => .ase
      | .evse => .evse
      | .evpe => .evse
      | .evase => .evase
      | .evape => .evase := by
  cases s <;> rfl

@[simp, grind =] theorem ReactionScheme.reactionClass_ee :
    ReactionScheme.ee.reactionClass = .ee := rfl
@[simp, grind =] theorem ReactionScheme.reactionClass_se :
    ReactionScheme.se.reactionClass = .se := rfl
@[simp, grind =] theorem ReactionScheme.reactionClass_pe :
    ReactionScheme.pe.reactionClass = .se := rfl
@[simp, grind =] theorem ReactionScheme.reactionClass_ase :
    ReactionScheme.ase.reactionClass = .ase := rfl
@[simp, grind =] theorem ReactionScheme.reactionClass_ape :
    ReactionScheme.ape.reactionClass = .ase := rfl
@[simp, grind =] theorem ReactionScheme.reactionClass_evse :
    ReactionScheme.evse.reactionClass = .evse := rfl
@[simp, grind =] theorem ReactionScheme.reactionClass_evpe :
    ReactionScheme.evpe.reactionClass = .evse := rfl
@[simp, grind =] theorem ReactionScheme.reactionClass_evase :
    ReactionScheme.evase.reactionClass = .evase := rfl
@[simp, grind =] theorem ReactionScheme.reactionClass_evape :
    ReactionScheme.evape.reactionClass = .evase := rfl

/-! ### 2. Tensor-Product Semi-Discretization and Discrete Laplacian Modes -/

section TensorOperators

/-- Kronecker tensor-product semi-discrete diffusion operator
`I_y ⊗ T₁ + T₂ᵀ ⊗ I_x = kroneckerSum T₂ᵀ T₁`. -/
def kronDiffOperator {Nx Ny : Type*} [DecidableEq Nx] [DecidableEq Ny]
    (T₁ : Matrix Nx Nx ℝ) (T₂ : Matrix Ny Ny ℝ) :
    Matrix (Ny × Nx) (Ny × Nx) ℝ :=
  (1 : Matrix Ny Ny ℝ) ⊗ₖ T₁ + T₂ᵀ ⊗ₖ (1 : Matrix Nx Nx ℝ)

/-- Matrix-oriented semi-discrete diffusion operator `U ↦ T₁ * U + U * T₂`. -/
def matrixDiffOperator {Nx Ny : Type*} [Fintype Nx] [Fintype Ny]
    (T₁ : Matrix Nx Nx ℝ) (T₂ : Matrix Ny Ny ℝ) (U : Matrix Nx Ny ℝ) :
    Matrix Nx Ny ℝ :=
  T₁ * U + U * T₂

/-- Definitional unfolding of `kronDiffOperator`. -/
theorem kronDiffOperator_def {Nx Ny : Type*} [DecidableEq Nx] [DecidableEq Ny]
    (T₁ : Matrix Nx Nx ℝ) (T₂ : Matrix Ny Ny ℝ) :
    kronDiffOperator T₁ T₂ = (1 : Matrix Ny Ny ℝ) ⊗ₖ T₁ + T₂ᵀ ⊗ₖ (1 : Matrix Nx Nx ℝ) := rfl

/-- Definitional unfolding of `matrixDiffOperator`. -/
theorem matrixDiffOperator_def {Nx Ny : Type*} [Fintype Nx] [Fintype Ny]
    (T₁ : Matrix Nx Nx ℝ) (T₂ : Matrix Ny Ny ℝ) (U : Matrix Nx Ny ℝ) :
    matrixDiffOperator T₁ T₂ U = T₁ * U + U * T₂ := rfl

/-- `kronDiffOperator T₁ T₂` equals `Matrix.kroneckerSum T₂ᵀ T₁`. -/
theorem kronDiffOperator_eq_kroneckerSum {Nx Ny : Type*} [DecidableEq Nx] [DecidableEq Ny]
    (T₁ : Matrix Nx Nx ℝ) (T₂ : Matrix Ny Ny ℝ) :
    kronDiffOperator T₁ T₂ = Matrix.kroneckerSum T₂ᵀ T₁ := by
  rw [kronDiffOperator_def, Matrix.kroneckerSum_def, add_comm]

/-- Equivalence between vector semi-discretization `\eqref{eq:MOL_intro}` (`A *ᵥ U.vec`) and
matrix differential equation `\eqref{eq:MOLmatricial}` (`(T₁ * U + U * T₂).vec`). -/
theorem vec_matrixDiffOperator_eq_kronDiffOperator_mulVec {Nx Ny : Type*}
    [Fintype Nx] [DecidableEq Nx] [Fintype Ny] [DecidableEq Ny]
    (T₁ : Matrix Nx Nx ℝ) (T₂ : Matrix Ny Ny ℝ) (U : Matrix Nx Ny ℝ) :
    (matrixDiffOperator T₁ T₂ U).vec = kronDiffOperator T₁ T₂ *ᵥ U.vec := by
  rw [matrixDiffOperator_def, kronDiffOperator_eq_kroneckerSum]
  have h := Matrix.vec_add_mul_transpose_eq_kroneckerSum_mulVec T₁ T₂ᵀ U
  rwa [Matrix.transpose_transpose] at h

/-- Rank-1 tensor mode `vₓ ⊗ vᵧ` as an `Nx × Ny` spatial matrix. -/
def tensorMode {Nx Ny : Type*} (vₓ : Nx → ℝ) (vᵧ : Ny → ℝ) : Matrix Nx Ny ℝ :=
  Matrix.of fun i j ↦ vₓ i * vᵧ j

@[simp, grind =] theorem tensorMode_apply {Nx Ny : Type*}
    (vₓ : Nx → ℝ) (vᵧ : Ny → ℝ) (i : Nx) (j : Ny) :
    tensorMode vₓ vᵧ i j = vₓ i * vᵧ j := rfl

/-- Vectorization of `tensorMode vₓ vᵧ` is the product vector `ji ↦ vᵧ ji.1 * vₓ ji.2`. -/
theorem vec_tensorMode {Nx Ny : Type*} (vₓ : Nx → ℝ) (vᵧ : Ny → ℝ) :
    (tensorMode vₓ vᵧ).vec = fun ji : Ny × Nx ↦ vᵧ ji.1 * vₓ ji.2 := by
  ext ⟨j, i⟩; simp [Matrix.vec, tensorMode_apply, mul_comm]

private lemma mul_tensorMode_left {Nx Ny : Type*} [Fintype Nx]
    (M : Matrix Nx Nx ℝ) (vₓ : Nx → ℝ) (vᵧ : Ny → ℝ) :
    M * tensorMode vₓ vᵧ = tensorMode (M *ᵥ vₓ) vᵧ := by
  ext i j
  simp only [Matrix.mul_apply, tensorMode_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma tensorMode_mul_right {Nx Ny : Type*} [Fintype Ny]
    (vₓ : Nx → ℝ) (vᵧ : Ny → ℝ) (N : Matrix Ny Ny ℝ) :
    tensorMode vₓ vᵧ * N = tensorMode vₓ (Nᵀ *ᵥ vᵧ) := by
  ext i j
  simp only [Matrix.mul_apply, tensorMode_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Tensor eigenmode action of `matrixDiffOperator` for `T₁ = D • Tₓ` and `T₂ = D • Tᵧ`. -/
theorem matrixDiffOperator_tensor {Nx Ny : Type*} [Fintype Nx] [Fintype Ny]
    {Tₓ : Matrix Nx Nx ℝ} {Tᵧ : Matrix Ny Ny ℝ}
    {vₓ : Nx → ℝ} {vᵧ : Ny → ℝ} {lamX lamY : ℝ}
    (hx : Tₓ *ᵥ vₓ = lamX • vₓ) (hy : Tᵧᵀ *ᵥ vᵧ = lamY • vᵧ) (D : ℝ) :
    matrixDiffOperator (D • Tₓ) (D • Tᵧ) (tensorMode vₓ vᵧ) =
      (-(D * (-(lamX + lamY)))) • tensorMode vₓ vᵧ := by
  rw [matrixDiffOperator_def, Matrix.smul_mul, Matrix.mul_smul, mul_tensorMode_left,
    tensorMode_mul_right, hx, hy]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, tensorMode_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Tensor eigenmode action of `kronDiffOperator` (`\eqref{eq:mu_modes}`). -/
theorem kronDiffOperator_mulVec_tensor {Nx Ny : Type*}
    [Fintype Nx] [DecidableEq Nx] [Fintype Ny] [DecidableEq Ny]
    {Tₓ : Matrix Nx Nx ℝ} {Tᵧ : Matrix Ny Ny ℝ}
    {vₓ : Nx → ℝ} {vᵧ : Ny → ℝ} {lamX lamY : ℝ}
    (hx : Tₓ *ᵥ vₓ = lamX • vₓ) (hy : Tᵧᵀ *ᵥ vᵧ = lamY • vᵧ) (D : ℝ) :
    kronDiffOperator (D • Tₓ) (D • Tᵧ) *ᵥ (tensorMode vₓ vᵧ).vec =
      (-(D * (-(lamX + lamY)))) • (tensorMode vₓ vᵧ).vec := by
  rw [← vec_matrixDiffOperator_eq_kronDiffOperator_mulVec,
    matrixDiffOperator_tensor hx hy D, Matrix.vec_smul]

end TensorOperators

/-- Continuous-scaled ECDF Neumann tensor mode eigenvalue
`μ_{ij} = -(λ_i^x + λ_j^y) = hₓ⁻² λ_i(Lₓ) + hᵧ⁻² λ_j(Lᵧ) ≥ 0` via
`Matrix.neumannLaplacian1D`. -/
def ecdfNeumannModeEig (Nx Ny : ℕ) (hₓ hᵧ : ℝ) (i : Fin Nx) (j : Fin Ny) : ℝ :=
  hₓ ^ (-2 : ℤ) * Matrix.neumannLaplacian1DEig Nx i +
    hᵧ ^ (-2 : ℤ) * Matrix.neumannLaplacian1DEig Ny j

/-- Definitional unfolding of `ecdfNeumannModeEig`. -/
theorem ecdfNeumannModeEig_def (Nx Ny : ℕ) (hₓ hᵧ : ℝ) (i : Fin Nx) (j : Fin Ny) :
    ecdfNeumannModeEig Nx Ny hₓ hᵧ i j =
      hₓ ^ (-2 : ℤ) * Matrix.neumannLaplacian1DEig Nx i +
        hᵧ ^ (-2 : ℤ) * Matrix.neumannLaplacian1DEig Ny j := rfl

/-- Nonnegativity of `ecdfNeumannModeEig` for all modes `(i, j)`. -/
theorem ecdfNeumannModeEig_nonneg (Nx Ny : ℕ) (hₓ hᵧ : ℝ) (i : Fin Nx) (j : Fin Ny) :
    0 ≤ ecdfNeumannModeEig Nx Ny hₓ hᵧ i j := by
  rw [ecdfNeumannModeEig_def, _root_.zpow_neg, _root_.zpow_neg]
  exact add_nonneg
    (mul_nonneg (inv_nonneg.mpr (by positivity)) (neumannLaplacian1DEig_nonneg Nx i))
    (mul_nonneg (inv_nonneg.mpr (by positivity)) (neumannLaplacian1DEig_nonneg Ny j))

/-- The ECDF Neumann discrete Laplacian `Tₓ = -(hₓ⁻² • Lₓ)` and `Tᵧ = -(hᵧ⁻² • Lᵧ)` satisfy
`Tₓ *ᵥ φᵢ = -(hₓ⁻² λᵢ) • φᵢ` and `Tᵧᵀ *ᵥ φⱼ = -(hᵧ⁻² λⱼ) • φⱼ`, yielding mode eigenvalue
`ecdfNeumannModeEig`. -/
theorem ecdfNeumannLaplacian_eigenpair (Nx Ny : ℕ) (hₓ hᵧ : ℝ) (i : Fin Nx) (j : Fin Ny) :
    let Tₓ : Matrix (Fin Nx) (Fin Nx) ℝ := -(hₓ ^ (-2 : ℤ) • Matrix.neumannLaplacian1D Nx)
    let Tᵧ : Matrix (Fin Ny) (Fin Ny) ℝ := -(hᵧ ^ (-2 : ℤ) • Matrix.neumannLaplacian1D Ny)
    let vₓ : Fin Nx → ℝ := Matrix.discreteCosineMode Nx i
    let vᵧ : Fin Ny → ℝ := Matrix.discreteCosineMode Ny j
    Tₓ *ᵥ vₓ = (-(hₓ ^ (-2 : ℤ) * Matrix.neumannLaplacian1DEig Nx i)) • vₓ ∧
      Tᵧᵀ *ᵥ vᵧ = (-(hᵧ ^ (-2 : ℤ) * Matrix.neumannLaplacian1DEig Ny j)) • vᵧ ∧
      matrixDiffOperator Tₓ Tᵧ (tensorMode vₓ vᵧ) =
        (-ecdfNeumannModeEig Nx Ny hₓ hᵧ i j) • tensorMode vₓ vᵧ := by
  dsimp only
  set Tₓ := -(hₓ ^ (-2 : ℤ) • Matrix.neumannLaplacian1D Nx)
  set Tᵧ := -(hᵧ ^ (-2 : ℤ) • Matrix.neumannLaplacian1D Ny)
  set vₓ := Matrix.discreteCosineMode Nx i
  set vᵧ := Matrix.discreteCosineMode Ny j
  have hx : Tₓ *ᵥ vₓ = (-(hₓ ^ (-2 : ℤ) * Matrix.neumannLaplacian1DEig Nx i)) • vₓ := by
    dsimp [Tₓ]
    rw [Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.mulVec_neumannLaplacian1D_discreteCosineMode,
      smul_smul, neg_smul]
  have hyT : Tᵧᵀ = Tᵧ := by
    dsimp [Tᵧ]
    rw [(Matrix.isSymm_neumannLaplacian1D Ny).eq]
  have hy : Tᵧᵀ *ᵥ vᵧ = (-(hᵧ ^ (-2 : ℤ) * Matrix.neumannLaplacian1DEig Ny j)) • vᵧ := by
    rw [hyT]; dsimp [Tᵧ]
    rw [Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.mulVec_neumannLaplacian1D_discreteCosineMode,
      smul_smul, neg_smul]
  refine ⟨hx, hy, ?_⟩
  have hm := matrixDiffOperator_tensor (Tₓ := Tₓ) (Tᵧ := Tᵧ) hx hy 1
  simp only [one_smul, ecdfNeumannModeEig] at hm ⊢
  convert hm using 2
  ring

/-! ### 3. Entrywise Nonlinear Maps and Vector-vs-Matrix MOL Equivalence -/

/-- Entrywise nonlinear reaction matrix `φ(U, V)` with `(φ(U, V))_{ij} = φ(U_{ij}, V_{ij})`. -/
def entrywiseMap {Nx Ny : Type*} (φ : ℝ → ℝ → ℝ)
    (U V : Matrix Nx Ny ℝ) : Matrix Nx Ny ℝ :=
  Matrix.of fun i j ↦ φ (U i j) (V i j)

/-- Definitional unfolding of `entrywiseMap`. -/
theorem entrywiseMap_def {Nx Ny : Type*} (φ : ℝ → ℝ → ℝ) (U V : Matrix Nx Ny ℝ) :
    entrywiseMap φ U V = Matrix.of fun i j ↦ φ (U i j) (V i j) := rfl

@[simp, grind =] theorem entrywiseMap_apply {Nx Ny : Type*} (φ : ℝ → ℝ → ℝ)
    (U V : Matrix Nx Ny ℝ) (i : Nx) (j : Ny) :
    entrywiseMap φ U V i j = φ (U i j) (V i j) := rfl

/-- Vectorization of an entrywise reaction matrix `entrywiseMap φ U V`. -/
theorem vec_entrywiseMap_eq {Nx Ny : Type*} (φ : ℝ → ℝ → ℝ) (U V : Matrix Nx Ny ℝ) :
    (entrywiseMap φ U V).vec = fun ji : Ny × Nx ↦ φ (U ji.2 ji.1) (V ji.2 ji.1) := rfl

/-- Equivalence between the Kronecker vector semi-discretization `\eqref{eq:MOL_intro}` and the
differential matrix equation `\eqref{eq:MOLmatricial}`. -/
theorem mol_matricial_iff_vec {Nx Ny : Type*} [Fintype Nx] [DecidableEq Nx]
    [Fintype Ny] [DecidableEq Ny]
    (T₁₁ : Matrix Nx Nx ℝ) (T₁₂ : Matrix Ny Ny ℝ)
    (T₂₁ : Matrix Nx Nx ℝ) (T₂₂ : Matrix Ny Ny ℝ)
    (f g : ℝ → ℝ → ℝ) (U V U' V' : Matrix Nx Ny ℝ) :
    (U' = matrixDiffOperator T₁₁ T₁₂ U + entrywiseMap f U V ∧
      V' = matrixDiffOperator T₂₁ T₂₂ V + entrywiseMap g U V) ↔
      (U'.vec = kronDiffOperator T₁₁ T₁₂ *ᵥ U.vec + (entrywiseMap f U V).vec ∧
        V'.vec = kronDiffOperator T₂₁ T₂₂ *ᵥ V.vec + (entrywiseMap g U V).vec) := by
  have heq : ∀ (A₁₁ : Matrix Nx Nx ℝ) (A₁₂ : Matrix Ny Ny ℝ)
      (X X' R : Matrix Nx Ny ℝ),
      X' = matrixDiffOperator A₁₁ A₁₂ X + R ↔
        X'.vec = kronDiffOperator A₁₁ A₁₂ *ᵥ X.vec + R.vec := by
    intro A₁₁ A₁₂ X X' R
    rw [← vec_matrixDiffOperator_eq_kronDiffOperator_mulVec]
    constructor
    · intro h; rw [h]; rfl
    · intro h
      ext i j
      exact congrFun h (j, i)
  exact and_congr (heq T₁₁ T₁₂ U U' (entrywiseMap f U V))
    (heq T₂₁ T₂₂ V V' (entrywiseMap g U V))

/-- Time-derivative equivalence between the matricial MOL ODE `\eqref{eq:MOLmatricial}` and the
vector Kronecker ODE `\eqref{eq:MOL_intro}`. -/
theorem hasDerivAt_mol_matricial_iff_vec {Nx Ny : Type*} [Fintype Nx] [DecidableEq Nx]
    [Fintype Ny] [DecidableEq Ny]
    (T₁₁ : Matrix Nx Nx ℝ) (T₁₂ : Matrix Ny Ny ℝ)
    (T₂₁ : Matrix Nx Nx ℝ) (T₂₂ : Matrix Ny Ny ℝ)
    (f g : ℝ → ℝ → ℝ) (U V : ℝ → Matrix Nx Ny ℝ) (t : ℝ) :
    ((∀ i j, HasDerivAt (fun s ↦ U s i j)
        ((matrixDiffOperator T₁₁ T₁₂ (U t) + entrywiseMap f (U t) (V t)) i j) t) ∧
      (∀ i j, HasDerivAt (fun s ↦ V s i j)
        ((matrixDiffOperator T₂₁ T₂₂ (V t) + entrywiseMap g (U t) (V t)) i j) t)) ↔
      ((∀ ji, HasDerivAt (fun s ↦ (U s).vec ji)
          ((kronDiffOperator T₁₁ T₁₂ *ᵥ (U t).vec +
            (entrywiseMap f (U t) (V t)).vec) ji) t) ∧
        (∀ ji, HasDerivAt (fun s ↦ (V s).vec ji)
          ((kronDiffOperator T₂₁ T₂₂ *ᵥ (V t).vec +
            (entrywiseMap g (U t) (V t)).vec) ji) t)) := by
  have heq : ∀ (A₁₁ : Matrix Nx Nx ℝ) (A₁₂ : Matrix Ny Ny ℝ)
      (X : ℝ → Matrix Nx Ny ℝ) (R : Matrix Nx Ny ℝ),
      (∀ i j, HasDerivAt (fun s ↦ X s i j)
          ((matrixDiffOperator A₁₁ A₁₂ (X t) + R) i j) t) ↔
        (∀ ji : Ny × Nx, HasDerivAt (fun s ↦ (X s).vec ji)
          ((kronDiffOperator A₁₁ A₁₂ *ᵥ (X t).vec + R.vec) ji) t) := by
    intro A₁₁ A₁₂ X R
    rw [← vec_matrixDiffOperator_eq_kronDiffOperator_mulVec]
    constructor
    · intro h ⟨j, i⟩; exact h i j
    · intro h i j; exact h (j, i)
  exact and_congr (heq T₁₁ T₁₂ U (entrywiseMap f (U t) (V t)))
    (heq T₂₁ T₂₂ V (entrywiseMap g (U t) (V t)))

/-! ### 4. Diffusive Flows `φ^{[D]}` and `Φ^{[D,IE]}` -/

section DiffusiveFlows

/-- Exact diffusive matrix flow `φ_{h_t}^{[D]}(U) = exp(h_t T₁) * U * exp(h_t T₂)`. -/
def exactDiffFlow {Nx Ny : Type*} [Fintype Nx] [DecidableEq Nx] [Fintype Ny] [DecidableEq Ny]
    (T₁ : Matrix Nx Nx ℝ) (T₂ : Matrix Ny Ny ℝ) (h_t : ℝ)
    (U : Matrix Nx Ny ℝ) : Matrix Nx Ny ℝ :=
  NormedSpace.exp (h_t • T₁) * U * NormedSpace.exp (h_t • T₂)

/-- Definitional unfolding of `exactDiffFlow`. -/
theorem exactDiffFlow_def {Nx Ny : Type*} [Fintype Nx] [DecidableEq Nx] [Fintype Ny]
    [DecidableEq Ny] (T₁ : Matrix Nx Nx ℝ) (T₂ : Matrix Ny Ny ℝ) (h_t : ℝ)
    (U : Matrix Nx Ny ℝ) :
    exactDiffFlow T₁ T₂ h_t U =
      NormedSpace.exp (h_t • T₁) * U * NormedSpace.exp (h_t • T₂) := rfl

private lemma hasDerivAt_exp_smul_entry_right {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℝ) (t : ℝ) (i j : m) :
    HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • A) i j)
      ((NormedSpace.exp (t • A) * A) i j) t := by
  open scoped Matrix.Norms.Operator in
  let φ : Matrix m m ℝ →L[ℝ] ℝ :=
    { toLinearMap := Matrix.entryLinearMap ℝ ℝ i j
      cont := continuous_id.matrix_elem i j }
  exact φ.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const (𝕂 := ℝ) A t)

private lemma hasDerivAt_exp_smul_entry_left {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℝ) (t : ℝ) (i j : m) :
    HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • A) i j)
      ((A * NormedSpace.exp (t • A)) i j) t := by
  open scoped Matrix.Norms.Operator in
  let φ : Matrix m m ℝ →L[ℝ] ℝ :=
    { toLinearMap := Matrix.entryLinearMap ℝ ℝ i j
      cont := continuous_id.matrix_elem i j }
  exact φ.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' (𝕂 := ℝ) A t)

/-- Verification that `exactDiffFlow` satisfies the diffusive Sylvester ODE
`\dot X = T₁ X + X T₂` entrywise. -/
theorem hasDerivAt_exactDiffFlow_apply {Nx Ny : Type*} [Fintype Nx] [DecidableEq Nx]
    [Fintype Ny] [DecidableEq Ny] (T₁ : Matrix Nx Nx ℝ) (T₂ : Matrix Ny Ny ℝ)
    (U : Matrix Nx Ny ℝ) (t : ℝ) (i : Nx) (j : Ny) :
    HasDerivAt (fun u : ℝ ↦ exactDiffFlow T₁ T₂ u U i j)
      ((T₁ * exactDiffFlow T₁ T₂ t U + exactDiffFlow T₁ T₂ t U * T₂) i j) t := by
  have hentry : ∀ u : ℝ, exactDiffFlow T₁ T₂ u U i j =
      ∑ k : Nx, ∑ l : Ny,
        (NormedSpace.exp (u • T₁) i k * U k l) * NormedSpace.exp (u • T₂) l j := by
    intro u
    simp only [exactDiffFlow_def, Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  simp_rw [hentry]
  have hd : ∀ (k : Nx) (l : Ny),
      HasDerivAt
        (fun u : ℝ ↦ (NormedSpace.exp (u • T₁) i k * U k l) * NormedSpace.exp (u • T₂) l j)
        ((T₁ * NormedSpace.exp (t • T₁)) i k * U k l * NormedSpace.exp (t • T₂) l j +
          (NormedSpace.exp (t • T₁) i k * U k l) * (NormedSpace.exp (t • T₂) * T₂) l j) t := by
    intro k l
    exact ((hasDerivAt_exp_smul_entry_left T₁ t i k).mul_const (U k l)).fun_mul
      (hasDerivAt_exp_smul_entry_right T₂ t l j)
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦
    HasDerivAt.fun_sum (u := Finset.univ) fun l _ ↦ hd k l
  convert hsum using 1
  have hassoc : T₁ * exactDiffFlow T₁ T₂ t U + exactDiffFlow T₁ T₂ t U * T₂ =
      ((T₁ * NormedSpace.exp (t • T₁)) * U * NormedSpace.exp (t • T₂)) +
        (NormedSpace.exp (t • T₁) * U * (NormedSpace.exp (t • T₂) * T₂)) := by
    simp only [exactDiffFlow_def, Matrix.mul_assoc]
  rw [hassoc, Matrix.add_apply]
  have hLsum : ((T₁ * NormedSpace.exp (t • T₁)) * U * NormedSpace.exp (t • T₂)) i j =
      ∑ k : Nx, ∑ l : Ny,
        (T₁ * NormedSpace.exp (t • T₁)) i k * U k l * NormedSpace.exp (t • T₂) l j := by
    simp only [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
  have hRsum : (NormedSpace.exp (t • T₁) * U * (NormedSpace.exp (t • T₂) * T₂)) i j =
      ∑ k : Nx, ∑ l : Ny,
        (NormedSpace.exp (t • T₁) i k * U k l) * (NormedSpace.exp (t • T₂) * T₂) l j := by
    simp only [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
  rw [hLsum, hRsum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_add_distrib]

/-- Implicit Euler diffusive Sylvester relation
`U_next - U_prev = h_t • (T₁ * U_next + U_next * T₂)`. -/
def IsIEDiffStep {Nx Ny : Type*} [Fintype Nx] [Fintype Ny]
    (T₁ : Matrix Nx Nx ℝ) (T₂ : Matrix Ny Ny ℝ) (h_t : ℝ)
    (U_prev U_next : Matrix Nx Ny ℝ) : Prop :=
  U_next - U_prev = h_t • (T₁ * U_next + U_next * T₂)

/-- Definitional unfolding of `IsIEDiffStep`. -/
theorem isIEDiffStep_def {Nx Ny : Type*} [Fintype Nx] [Fintype Ny]
    (T₁ : Matrix Nx Nx ℝ) (T₂ : Matrix Ny Ny ℝ) (h_t : ℝ)
    (U_prev U_next : Matrix Nx Ny ℝ) :
    IsIEDiffStep T₁ T₂ h_t U_prev U_next =
      (U_next - U_prev = h_t • (T₁ * U_next + U_next * T₂)) := rfl

/-- Equivalence of `IsIEDiffStep` with the `Matrix.sylvesterMap` equation
`(1 - h_t • T₁) * U_next - U_next * (h_t • T₂) = U_prev`. -/
theorem isIEDiffStep_iff_sylvesterMap {Nx Ny : Type*} [Fintype Nx] [DecidableEq Nx] [Fintype Ny]
    (T₁ : Matrix Nx Nx ℝ) (T₂ : Matrix Ny Ny ℝ) (h_t : ℝ)
    (U_prev U_next : Matrix Nx Ny ℝ) :
    IsIEDiffStep T₁ T₂ h_t U_prev U_next ↔
      Matrix.sylvesterMap (1 - h_t • T₁) (h_t • T₂) U_next = U_prev := by
  rw [isIEDiffStep_def, Matrix.sylvesterMap_apply, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul,
    Matrix.mul_smul]
  constructor <;> intro h <;> ext i j <;>
    have hij := congrFun (congrFun h i) j <;> simp at hij ⊢ <;> linarith

private lemma exp_smul_mulVec_of_mulVec_eq_smul {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℝ} {v : m → ℝ} {lam : ℝ} (hAv : A *ᵥ v = lam • v) (t : ℝ) :
    NormedSpace.exp (t • A) *ᵥ v = Real.exp (t * lam) • v := by
  ext i
  let h : ℝ → ℝ := fun s ↦ (NormedSpace.exp (s • A) *ᵥ v) i
  have hh : ∀ s : ℝ, HasDerivAt h (lam * h s) s := by
    intro s
    have hd : HasDerivAt h (∑ j : m, (NormedSpace.exp (s • A) * A) i j * v j) s :=
      HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
        (hasDerivAt_exp_smul_entry_right A s i j).mul_const (v j)
    refine hd.congr_deriv ?_
    calc (∑ j : m, (NormedSpace.exp (s • A) * A) i j * v j)
        = ((NormedSpace.exp (s • A) * A) *ᵥ v) i := rfl
      _ = (NormedSpace.exp (s • A) *ᵥ (A *ᵥ v)) i := by rw [Matrix.mulVec_mulVec]
      _ = (NormedSpace.exp (s • A) *ᵥ (lam • v)) i := by rw [hAv]
      _ = lam * h s := by rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  let g : ℝ → ℝ := fun s ↦ Real.exp (-lam * s) * h s
  have hg : ∀ s : ℝ, HasDerivAt g 0 s := by
    intro s
    have he : HasDerivAt (fun u ↦ Real.exp (-lam * u)) (-lam * Real.exp (-lam * s)) s := by
      have hid : HasDerivAt (fun u : ℝ ↦ -lam * u) (-lam) s := by
        simpa using (hasDerivAt_id s).const_mul (-lam)
      exact ((Real.hasDerivAt_exp (-lam * s)).comp s hid).congr_deriv (by ring)
    have hm := he.fun_mul (hh s)
    convert hm using 1
    ring
  have hconst : g t = g 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hg s).differentiableAt) (fun s ↦ (hg s).deriv) t 0
  have hg0 : g 0 = v i := by
    dsimp [g, h]
    open scoped Matrix.Norms.Operator in
    rw [mul_zero, Real.exp_zero, one_mul, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec]
  calc (NormedSpace.exp (t • A) *ᵥ v) i
      = Real.exp (t * lam) * g t := by
        dsimp [g, h]; rw [← mul_assoc, ← Real.exp_add, show t * lam + -lam * t = 0 by ring,
          Real.exp_zero, one_mul]
    _ = Real.exp (t * lam) * v i := by rw [hconst, hg0]
    _ = (Real.exp (t * lam) • v) i := rfl

/-- Action of `exactDiffFlow (D • Tₓ) (D • Tᵧ) h_t` on a tensor eigenmode `tensorMode vₓ vᵧ`. -/
theorem exactDiffFlow_tensor {Nx Ny : Type*} [Fintype Nx] [DecidableEq Nx] [Fintype Ny]
    [DecidableEq Ny] {Tₓ : Matrix Nx Nx ℝ} {Tᵧ : Matrix Ny Ny ℝ}
    {vₓ : Nx → ℝ} {vᵧ : Ny → ℝ} {lamX lamY : ℝ}
    (hx : Tₓ *ᵥ vₓ = lamX • vₓ) (hy : Tᵧᵀ *ᵥ vᵧ = lamY • vᵧ) (D h_t c : ℝ) :
    exactDiffFlow (D • Tₓ) (D • Tᵧ) h_t (c • tensorMode vₓ vᵧ) =
      (Real.exp (-h_t * D * (-(lamX + lamY))) * c) • tensorMode vₓ vᵧ := by
  have hL : NormedSpace.exp (h_t • (D • Tₓ)) *ᵥ vₓ = Real.exp (h_t * (D * lamX)) • vₓ :=
    exp_smul_mulVec_of_mulVec_eq_smul (by rw [Matrix.smul_mulVec, hx, smul_smul]) h_t
  have hR : (NormedSpace.exp (h_t • (D • Tᵧ)))ᵀ *ᵥ vᵧ = Real.exp (h_t * (D * lamY)) • vᵧ := by
    rw [← Matrix.exp_transpose, Matrix.transpose_smul, Matrix.transpose_smul]
    exact exp_smul_mulVec_of_mulVec_eq_smul (by rw [Matrix.smul_mulVec, hy, smul_smul]) h_t
  rw [exactDiffFlow_def, Matrix.mul_smul, Matrix.smul_mul, mul_tensorMode_left, hL,
    tensorMode_mul_right, hR]
  ext i j
  simp only [Matrix.smul_apply, tensorMode_apply, Pi.smul_apply, smul_eq_mul]
  have hexp : Real.exp (h_t * (D * lamX)) * Real.exp (h_t * (D * lamY)) =
      Real.exp (-h_t * D * (-(lamX + lamY))) := by
    rw [← Real.exp_add]; congr 1; ring
  calc c * (Real.exp (h_t * (D * lamX)) * vₓ i * (Real.exp (h_t * (D * lamY)) * vᵧ j))
      = (Real.exp (h_t * (D * lamX)) * Real.exp (h_t * (D * lamY)) * c) *
          (vₓ i * vᵧ j) := by ring
    _ = Real.exp (-h_t * D * (-(lamX + lamY))) * c * (vₓ i * vᵧ j) := by rw [hexp]

/-- Modal reduction of `IsIEDiffStep (D • Tₓ) (D • Tᵧ) h_t` on a nonzero tensor eigenmode
`tensorMode vₓ vᵧ`. -/
theorem isIEDiffStep_tensor {Nx Ny : Type*} [Fintype Nx] [Fintype Ny]
    {Tₓ : Matrix Nx Nx ℝ} {Tᵧ : Matrix Ny Ny ℝ}
    {vₓ : Nx → ℝ} {vᵧ : Ny → ℝ} {lamX lamY : ℝ}
    (hx : Tₓ *ᵥ vₓ = lamX • vₓ) (hy : Tᵧᵀ *ᵥ vᵧ = lamY • vᵧ) (D h_t c c_next : ℝ)
    (hne : tensorMode vₓ vᵧ ≠ 0) :
    IsIEDiffStep (D • Tₓ) (D • Tᵧ) h_t (c • tensorMode vₓ vᵧ) (c_next • tensorMode vₓ vᵧ) ↔
      (1 + h_t * D * (-(lamX + lamY))) * c_next = c := by
  rw [isIEDiffStep_def, ← matrixDiffOperator_def]
  have hact : matrixDiffOperator (D • Tₓ) (D • Tᵧ) (c_next • tensorMode vₓ vᵧ) =
      (c_next * (-(D * (-(lamX + lamY))))) • tensorMode vₓ vᵧ := by
    have hm : matrixDiffOperator (D • Tₓ) (D • Tᵧ) (c_next • tensorMode vₓ vᵧ) =
        c_next • matrixDiffOperator (D • Tₓ) (D • Tᵧ) (tensorMode vₓ vᵧ) := by
      simp only [matrixDiffOperator_def, Matrix.mul_smul, Matrix.smul_mul, smul_add]
      ext i j; simp; ring
    rw [hm, matrixDiffOperator_tensor hx hy D, smul_smul]
  rw [hact, smul_smul]
  have hsub : c_next • tensorMode vₓ vᵧ - c • tensorMode vₓ vᵧ =
      (c_next - c) • tensorMode vₓ vᵧ := by
    rw [← sub_smul]
  rw [hsub]
  have hinj : ∀ a b : ℝ, a • tensorMode vₓ vᵧ = b • tensorMode vₓ vᵧ → a = b := by
    intro a b hab
    by_contra hne_ab
    have h0 : (a - b) • tensorMode vₓ vᵧ = 0 := by rw [sub_smul, hab, sub_self]
    exact hne ((smul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hne_ab))
  constructor
  · intro h; linarith [hinj _ _ h]
  · intro h; congr 1; linarith

end DiffusiveFlows

end Papers.arxiv_2606_23211
