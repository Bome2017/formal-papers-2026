module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Bemporad, "Towards A
   Goldfarb-Idnani Variant for Strongly Monotone Linear-Quadratic Games", arXiv:2605.16002v1,
   https://arxiv.org/abs/2605.16002v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.VariationalInequality
public import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import TauCeti.Analysis.Convex.Polyhedron.Basic

import Mathlib.Analysis.Normed.Lp.ProdLp

/-!
# Linear-Quadratic Generalized Nash Equilibrium Problems (`arXiv:2605.16002v1`)

This module formalizes the core problem formulation of Section 2 of Alberto Bemporad, *Towards A
Goldfarb-Idnani Variant for Strongly Monotone Linear-Quadratic Games* (`arXiv:2605.16002v1`):

1. **Block-vector coordinates**: projection `blockVec`, unilateral strategy replacement
   `blockUpdate`, single-player injection `blockSingle`, and currying equivalence
   `blockCurryEquiv` on joint strategy spaces `(Σ i, act i) → ℝ`.
2. **Symmetric part and LQ-GNEP model**: `symPartMatrix` $M_s = \frac{1}{2}(M + M^\top)$ and
   `LinearQuadraticGame` representing an $N$-player game with quadratic costs
   $\frac{1}{2} x^\top Q^{(i)} x + (c^{(i)})^\top x$ subject to shared affine inequalities
   $A x \le b$ and equalities $E x = f$, with symmetry `IsSymmetricCosts` and strict diagonal
   block convexity `IsStrictBlockDiagPosDef`.
3. **Pseudogradient and equilibrium predicates**: the block-assembled pseudogradient `G`, `g`,
   and affine operator `pseudogradient` $F(x) = G x + g$, polyhedral feasibility `IsFeasible`,
   `feasibleSet`, and `feasibleSetEuclidean` (proved to be a closed convex polyhedron via
   `TauCeti.IsConvexPolyhedron`), generalized Nash equilibria (`IsGNE`), variational inequality
   equilibria (`IsVariationalInequalityGNE`), joint KKT conditions (`IsJointKKT`), per-player KKT
   conditions (`HasPlayerKKT`), and shared-multiplier GNEs (`HasSharedMultipliersGNE`).

## Main declarations

- `Papers.arxiv_2605_16002.blockVec`, `Papers.arxiv_2605_16002.blockUpdate`,
  `Papers.arxiv_2605_16002.blockSingle`, `Papers.arxiv_2605_16002.blockCurryEquiv`,
  `Papers.arxiv_2605_16002.blockUncurry`: block-vector coordinates and unilateral deviations.
- `Papers.arxiv_2605_16002.symPartMatrix`, `Papers.arxiv_2605_16002.symPartMatrix_posDef_iff`:
  symmetric part of a square real matrix and positive definiteness via quadratic forms.
- `Papers.arxiv_2605_16002.LinearQuadraticGame`,
  `Papers.arxiv_2605_16002.LinearQuadraticGame.diagBlock`,
  `Papers.arxiv_2605_16002.LinearQuadraticGame.IsSymmetricCosts`,
  `Papers.arxiv_2605_16002.LinearQuadraticGame.IsStrictBlockDiagPosDef`,
  `Papers.arxiv_2605_16002.LinearQuadraticGame.G`,
  `Papers.arxiv_2605_16002.LinearQuadraticGame.g`,
  `Papers.arxiv_2605_16002.LinearQuadraticGame.symPartG`,
  `Papers.arxiv_2605_16002.LinearQuadraticGame.pseudogradient`,
  `Papers.arxiv_2605_16002.LinearQuadraticGame.pseudogradientEuclidean`,
  `Papers.arxiv_2605_16002.LinearQuadraticGame.playerCost`,
  `Papers.arxiv_2605_16002.LinearQuadraticGame.playerCost_blockUpdate_sub`,
  `Papers.arxiv_2605_16002.LinearQuadraticGame.playerCost_blockUpdate_eq_qpObj`.
- `Papers.arxiv_2605_16002.LinearQuadraticGame.IsFeasible`,
  `Papers.arxiv_2605_16002.LinearQuadraticGame.feasibleSet`,
  `Papers.arxiv_2605_16002.LinearQuadraticGame.feasibleSetEuclidean`,
  `Papers.arxiv_2605_16002.LinearQuadraticGame.isConvexPolyhedron_feasibleSet`,
  `Papers.arxiv_2605_16002.LinearQuadraticGame.isConvexPolyhedron_feasibleSetEuclidean`,
  `Papers.arxiv_2605_16002.LinearQuadraticGame.isClosed_feasibleSetEuclidean`,
  `Papers.arxiv_2605_16002.LinearQuadraticGame.convex_feasibleSetEuclidean`.
- `Papers.arxiv_2605_16002.LinearQuadraticGame.IsGNE`,
  `Papers.arxiv_2605_16002.LinearQuadraticGame.IsVariationalInequalityGNE`,
  `Papers.arxiv_2605_16002.LinearQuadraticGame.IsJointKKT`,
  `Papers.arxiv_2605_16002.LinearQuadraticGame.HasPlayerKKT`,
  `Papers.arxiv_2605_16002.LinearQuadraticGame.HasSharedMultipliersGNE`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2605.16002v1`), Section 2
(`\label{sec:problem}`):
- `\eqref{eq:QPi}` (lines 154–164): `LinearQuadraticGame`, `playerCost`, `IsFeasible`,
  `IsSymmetricCosts`, `IsStrictBlockDiagPosDef`.
- `\eqref{eq:Gg_assembly}` (lines 166–174): `G`, `g`, `pseudogradient`, `pseudogradientEuclidean`.
- GNE, v-GNE, and joint KKT `\eqref{eq:KKT}` (lines 176–188): `IsGNE`,
  `IsVariationalInequalityGNE`, `IsJointKKT`, `HasPlayerKKT`, `HasSharedMultipliersGNE`.
-/

@[expose] public section

namespace Papers.arxiv_2605_16002

open Matrix Set
open scoped BigOperators InnerProductSpace Matrix

/-! ### Block Vector Infrastructure -/

section BlockVectors

variable {ι : Type*} {act : ι → Type*}

/-- Extract player `i`'s decision block from a joint strategy vector `x`. -/
def blockVec (x : (Σ i, act i) → ℝ) (i : ι) : act i → ℝ := fun a ↦ x ⟨i, a⟩

lemma blockVec_def (x : (Σ i, act i) → ℝ) (i : ι) :
    blockVec x i = fun a ↦ x ⟨i, a⟩ := rfl

@[simp, grind =] lemma blockVec_apply (x : (Σ i, act i) → ℝ) (i : ι) (a : act i) :
    blockVec x i a = x ⟨i, a⟩ := rfl

@[simp] lemma blockVec_zero (i : ι) : blockVec (0 : (Σ j, act j) → ℝ) i = 0 := rfl

@[simp] lemma blockVec_add (x y : (Σ i, act i) → ℝ) (i : ι) :
    blockVec (x + y) i = blockVec x i + blockVec y i := rfl

@[simp] lemma blockVec_sub (x y : (Σ i, act i) → ℝ) (i : ι) :
    blockVec (x - y) i = blockVec x i - blockVec y i := rfl

@[simp] lemma blockVec_smul (r : ℝ) (x : (Σ i, act i) → ℝ) (i : ι) :
    blockVec (r • x) i = r • blockVec x i := rfl

/-- Uncurrying a per-player tuple of vectors `∀ i, act i → ℝ` into `(Σ i, act i) → ℝ`. -/
def blockUncurry (x : ∀ i, act i → ℝ) : (Σ i, act i) → ℝ := fun p ↦ x p.1 p.2

/-- Currying equivalence between joint vectors `(Σ i, act i) → ℝ` and per-player tuples. -/
def blockCurryEquiv : ((Σ i, act i) → ℝ) ≃ ∀ i, act i → ℝ where
  toFun := blockVec
  invFun := blockUncurry
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] lemma blockCurryEquiv_apply (x : (Σ i, act i) → ℝ) :
    blockCurryEquiv x = blockVec x := rfl

@[simp] lemma blockCurryEquiv_symm_apply (x : ∀ i, act i → ℝ) :
    blockCurryEquiv.symm x = blockUncurry x := rfl

@[simp, grind =] lemma blockUncurry_apply (x : ∀ i, act i → ℝ) (p : Σ i, act i) :
    blockUncurry x p = x p.1 p.2 := rfl

@[simp] lemma blockUncurry_blockVec (x : (Σ i, act i) → ℝ) :
    blockUncurry (blockVec x) = x := rfl

@[simp] lemma blockVec_blockUncurry (x : ∀ i, act i → ℝ) :
    blockVec (blockUncurry x) = x := rfl

/-- Replace player `i`'s block of `x` with `yi`, leaving all other blocks `x_{-i}` fixed. -/
def blockUpdate [DecidableEq ι] (x : (Σ i, act i) → ℝ) (i : ι) (yi : act i → ℝ) :
    (Σ j, act j) → ℝ :=
  fun p ↦ if h : p.1 = i then yi (h ▸ p.2) else x p

lemma blockUpdate_def [DecidableEq ι] (x : (Σ i, act i) → ℝ) (i : ι) (yi : act i → ℝ) :
    blockUpdate x i yi = fun p ↦ if h : p.1 = i then yi (h ▸ p.2) else x p := rfl

@[simp, grind =] lemma blockUpdate_same [DecidableEq ι] (x : (Σ i, act i) → ℝ) (i : ι)
    (yi : act i → ℝ) (a : act i) :
    blockUpdate x i yi ⟨i, a⟩ = yi a := by simp [blockUpdate]

@[simp] lemma blockUpdate_of_ne [DecidableEq ι] (x : (Σ i, act i) → ℝ) {i j : ι}
    (hij : j ≠ i) (yi : act i → ℝ) (a : act j) :
    blockUpdate x i yi ⟨j, a⟩ = x ⟨j, a⟩ := by simp [blockUpdate, hij]

@[simp] lemma blockVec_blockUpdate_self [DecidableEq ι] (x : (Σ i, act i) → ℝ) (i : ι)
    (yi : act i → ℝ) :
    blockVec (blockUpdate x i yi) i = yi := by ext a; simp

@[simp] lemma blockVec_blockUpdate_of_ne [DecidableEq ι] (x : (Σ i, act i) → ℝ) {i j : ι}
    (hij : j ≠ i) (yi : act i → ℝ) :
    blockVec (blockUpdate x i yi) j = blockVec x j := by ext a; simp [hij]

@[simp] lemma blockUpdate_blockVec_self [DecidableEq ι] (x : (Σ i, act i) → ℝ) (i : ι) :
    blockUpdate x i (blockVec x i) = x := by
  ext ⟨j, a⟩; rcases eq_or_ne j i with rfl | h <;> simp [*]

lemma blockVec_blockUpdate_eq_function_update [DecidableEq ι] (x : (Σ i, act i) → ℝ) (i : ι)
    (yi : act i → ℝ) :
    blockVec (blockUpdate x i yi) = Function.update (blockVec x) i yi := by
  ext j a; rcases eq_or_ne j i with rfl | h <;> simp [*]

lemma blockUncurry_function_update [DecidableEq ι] (x : ∀ i, act i → ℝ) (i : ι)
    (yi : act i → ℝ) :
    blockUncurry (Function.update x i yi) = blockUpdate (blockUncurry x) i yi := by
  ext ⟨j, a⟩; rcases eq_or_ne j i with rfl | h <;> simp [*]

/-- Vector supported exclusively in player `i`'s block with values `vi`. -/
def blockSingle [DecidableEq ι] (i : ι) (vi : act i → ℝ) : (Σ j, act j) → ℝ :=
  blockUpdate 0 i vi

lemma blockSingle_def [DecidableEq ι] (i : ι) (vi : act i → ℝ) :
    blockSingle i vi = blockUpdate 0 i vi := rfl

@[simp, grind =] lemma blockSingle_same [DecidableEq ι] (i : ι) (vi : act i → ℝ) (a : act i) :
    blockSingle i vi ⟨i, a⟩ = vi a := blockUpdate_same 0 i vi a

@[simp] lemma blockSingle_of_ne [DecidableEq ι] {i j : ι} (hij : j ≠ i) (vi : act i → ℝ)
    (a : act j) :
    blockSingle i vi ⟨j, a⟩ = 0 := blockUpdate_of_ne 0 hij vi a

@[simp] lemma blockSingle_zero [DecidableEq ι] (i : ι) :
    blockSingle (act := act) i 0 = 0 := by
  ext ⟨j, a⟩; rcases eq_or_ne j i with rfl | h <;> simp [*]

lemma blockSingle_add [DecidableEq ι] (i : ι) (v w : act i → ℝ) :
    blockSingle i (v + w) = blockSingle i v + blockSingle i w := by
  ext ⟨j, a⟩; rcases eq_or_ne j i with rfl | h <;> simp [*]

lemma blockSingle_sub [DecidableEq ι] (i : ι) (v w : act i → ℝ) :
    blockSingle i (v - w) = blockSingle i v - blockSingle i w := by
  ext ⟨j, a⟩; rcases eq_or_ne j i with rfl | h <;> simp [*]

lemma blockSingle_smul [DecidableEq ι] (i : ι) (r : ℝ) (v : act i → ℝ) :
    blockSingle i (r • v) = r • blockSingle i v := by
  ext ⟨j, a⟩; rcases eq_or_ne j i with rfl | h <;> simp [*]

lemma blockSingle_eq_zero_iff [DecidableEq ι] {i : ι} {v : act i → ℝ} :
    blockSingle i v = 0 ↔ v = 0 :=
  ⟨fun h ↦ funext fun a ↦ by simpa using congrFun h ⟨i, a⟩, fun h ↦ by simp [h]⟩

lemma blockUpdate_sub_self [DecidableEq ι] (x : (Σ i, act i) → ℝ) (i : ι) (yi : act i → ℝ) :
    blockUpdate x i yi - x = blockSingle i (yi - blockVec x i) := by
  ext ⟨j, a⟩; rcases eq_or_ne j i with rfl | h <;> simp [*]

lemma blockUpdate_eq_add_blockSingle [DecidableEq ι] (x : (Σ i, act i) → ℝ) (i : ι)
    (yi : act i → ℝ) :
    blockUpdate x i yi = blockUpdate x i 0 + blockSingle i yi := by
  ext ⟨j, a⟩; rcases eq_or_ne j i with rfl | h <;> simp [*]

section FintypeBlockDots

variable [Fintype ι] [∀ i, Fintype (act i)]

lemma dotProduct_block_eq_sum (x y : (Σ i, act i) → ℝ) :
    x ⬝ᵥ y = ∑ i : ι, blockVec x i ⬝ᵥ blockVec y i := by
  simp only [dotProduct, Fintype.sum_sigma, blockVec_apply]

lemma dotProduct_blockSingle_right [DecidableEq ι] (x : (Σ j, act j) → ℝ) (i : ι)
    (v : act i → ℝ) :
    x ⬝ᵥ blockSingle i v = blockVec x i ⬝ᵥ v := by
  rw [dotProduct_block_eq_sum]
  refine (Finset.sum_eq_single i (fun j _ hji ↦ ?_) (by simp)).trans ?_
  · rw [blockSingle_def, blockVec_blockUpdate_of_ne _ hji, blockVec_zero, dotProduct_zero]
  · rw [blockSingle_def, blockVec_blockUpdate_self]

lemma dotProduct_blockSingle_left [DecidableEq ι] (i : ι) (v : act i → ℝ)
    (x : (Σ j, act j) → ℝ) :
    blockSingle i v ⬝ᵥ x = v ⬝ᵥ blockVec x i := by
  rw [dotProduct_comm, dotProduct_blockSingle_right, dotProduct_comm]

lemma mulVec_blockSingle [DecidableEq ι] {σ : Type*} (M : Matrix σ (Σ j, act j) ℝ)
    (i : ι) (v : act i → ℝ) :
    M *ᵥ blockSingle i v = (M.submatrix id (Sigma.mk i)) *ᵥ v := by
  ext r; exact dotProduct_blockSingle_right (M r) i v

lemma blockVec_submatrix_mulVec [DecidableEq ι] (M : Matrix (Σ j, act j) (Σ j, act j) ℝ)
    (i j : ι) (v : act i → ℝ) :
    blockVec (M *ᵥ blockSingle i v) j =
      (M.submatrix (Sigma.mk j) (Sigma.mk i)) *ᵥ v := by
  ext a; rw [blockVec_apply, mulVec_blockSingle]; rfl

end FintypeBlockDots

lemma transpose_mulVec_blockVec {σ : Type*} [Fintype σ]
    (M : Matrix σ (Σ j, act j) ℝ) (i : ι) (w : σ → ℝ) :
    blockVec (Mᵀ *ᵥ w) i = (M.submatrix id (Sigma.mk i))ᵀ *ᵥ w := by
  ext a; simp [mulVec, dotProduct]

end BlockVectors

/-! ### Symmetric Part of a Square Matrix -/

/-- The symmetric part `M_s = (1 / 2) • (M + Mᵀ)` of a square real matrix `M`. -/
noncomputable def symPartMatrix {α : Type*} (M : Matrix α α ℝ) : Matrix α α ℝ :=
  (1 / 2 : ℝ) • (M + Mᵀ)

lemma symPartMatrix_def {α : Type*} (M : Matrix α α ℝ) :
    symPartMatrix M = (1 / 2 : ℝ) • (M + Mᵀ) := rfl

@[simp, grind =] lemma symPartMatrix_apply {α : Type*} (M : Matrix α α ℝ) (i j : α) :
    symPartMatrix M i j = (1 / 2 : ℝ) * (M i j + M j i) := rfl

lemma isSymm_symPartMatrix {α : Type*} (M : Matrix α α ℝ) :
    (symPartMatrix M).IsSymm := by
  ext i j
  simp only [transpose_apply, symPartMatrix_apply]
  ring

lemma isHermitian_symPartMatrix {α : Type*} (M : Matrix α α ℝ) :
    (symPartMatrix M).IsHermitian :=
  isSymm_symPartMatrix M

lemma symPartMatrix_eq_self_of_isSymm {α : Type*} {M : Matrix α α ℝ} (hM : M.IsSymm) :
    symPartMatrix M = M := by
  ext i j
  have hij := congrFun (congrFun hM i) j
  simp only [transpose_apply] at hij
  simp only [symPartMatrix_apply, hij]
  ring

lemma dotProduct_symPartMatrix_mulVec {α : Type*} [Fintype α] (M : Matrix α α ℝ)
    (x : α → ℝ) :
    x ⬝ᵥ (symPartMatrix M *ᵥ x) = x ⬝ᵥ (M *ᵥ x) := by
  have hT : x ⬝ᵥ (Mᵀ *ᵥ x) = x ⬝ᵥ (M *ᵥ x) := by
    rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  rw [symPartMatrix_def, smul_mulVec, add_mulVec, dotProduct_smul, dotProduct_add, hT,
    smul_eq_mul]
  ring

lemma symPartMatrix_posDef_iff {α : Type*} [Fintype α] (M : Matrix α α ℝ) :
    (symPartMatrix M).PosDef ↔ ∀ x : α → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (M *ᵥ x) := by
  refine ⟨fun h x hx ↦ ?_, fun h ↦ ?_⟩
  · rw [← dotProduct_symPartMatrix_mulVec]
    simpa using h.dotProduct_mulVec_pos hx
  · refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_symPartMatrix M) fun x hx ↦ ?_
    simpa [dotProduct_symPartMatrix_mulVec] using h x hx

/-! ### Core Linear-Quadratic Game Model -/

/-- Canonical `N`-player linear-quadratic generalized Nash equilibrium problem (`LQ-GNEP`)
with quadratic costs `(1 / 2) xᵀ Q^{(i)} x + (c^{(i)})ᵀ x` and shared polyhedral constraints
`A x ≤ b` (`κ`) and `E x = f` (`ρ`). -/
@[ext]
structure LinearQuadraticGame (ι : Type*) (act : ι → Type*) (κ ρ : Type*) where
  /-- Player Hessian matrices `Q^{(i)}`. -/
  Q : ι → Matrix (Σ i, act i) (Σ i, act i) ℝ
  /-- Player linear cost vectors `c^{(i)}`. -/
  c : ι → (Σ i, act i) → ℝ
  /-- Shared inequality constraint matrix `A`. -/
  A : Matrix κ (Σ i, act i) ℝ
  /-- Shared inequality right-hand side `b`. -/
  b : κ → ℝ
  /-- Shared equality constraint matrix `E`. -/
  E : Matrix ρ (Σ i, act i) ℝ
  /-- Shared equality right-hand side `f`. -/
  f : ρ → ℝ

namespace LinearQuadraticGame

section BasicDefs

variable {ι : Type*} {act : ι → Type*} {κ ρ : Type*}

/-- Player `i`'s diagonal Hessian block `Q^{(i)}_{ii}`. -/
def diagBlock (game : LinearQuadraticGame ι act κ ρ) (i : ι) :
    Matrix (act i) (act i) ℝ :=
  (game.Q i).submatrix (Sigma.mk i) (Sigma.mk i)

lemma diagBlock_def (game : LinearQuadraticGame ι act κ ρ) (i : ι) :
    game.diagBlock i = (game.Q i).submatrix (Sigma.mk i) (Sigma.mk i) := rfl

@[simp, grind =] lemma diagBlock_apply (game : LinearQuadraticGame ι act κ ρ) (i : ι)
    (a₁ a₂ : act i) :
    game.diagBlock i a₁ a₂ = game.Q i ⟨i, a₁⟩ ⟨i, a₂⟩ := rfl

/-- Standing symmetry hypothesis `Q^{(i)} = (Q^{(i)})ᵀ` for every player `i`. -/
def IsSymmetricCosts (game : LinearQuadraticGame ι act κ ρ) : Prop :=
  ∀ i, (game.Q i).IsSymm

lemma isSymmetricCosts_def (game : LinearQuadraticGame ι act κ ρ) :
    game.IsSymmetricCosts = ∀ i, (game.Q i).IsSymm := rfl

@[simp, grind =] lemma isSymmetricCosts_iff {game : LinearQuadraticGame ι act κ ρ} :
    game.IsSymmetricCosts ↔ ∀ i, (game.Q i).IsSymm := Iff.rfl

/-- Strict convexity hypothesis `Q^{(i)}_{ii} ≻ 0` on every player's diagonal block. -/
def IsStrictBlockDiagPosDef (game : LinearQuadraticGame ι act κ ρ) : Prop :=
  ∀ i, (game.diagBlock i).PosDef

lemma isStrictBlockDiagPosDef_def (game : LinearQuadraticGame ι act κ ρ) :
    game.IsStrictBlockDiagPosDef = ∀ i, (game.diagBlock i).PosDef := rfl

@[simp, grind =] lemma isStrictBlockDiagPosDef_iff
    {game : LinearQuadraticGame ι act κ ρ} :
    game.IsStrictBlockDiagPosDef ↔ ∀ i, (game.diagBlock i).PosDef := Iff.rfl

/-- Block-assembled pseudogradient matrix `G` with `G_{i, :} = Q^{(i)}_{i, :}`. -/
def G (game : LinearQuadraticGame ι act κ ρ) :
    Matrix (Σ i, act i) (Σ i, act i) ℝ :=
  Matrix.of fun p q ↦ game.Q p.1 p q

lemma G_def (game : LinearQuadraticGame ι act κ ρ) :
    game.G = Matrix.of fun p q ↦ game.Q p.1 p q := rfl

@[simp, grind =] lemma G_apply (game : LinearQuadraticGame ι act κ ρ)
    (p q : Σ i, act i) :
    game.G p q = game.Q p.1 p q := rfl

/-- Block-assembled pseudogradient linear term `g` with `g_i = c^{(i)}_i`. -/
def g (game : LinearQuadraticGame ι act κ ρ) : (Σ i, act i) → ℝ :=
  fun p ↦ game.c p.1 p

lemma g_def (game : LinearQuadraticGame ι act κ ρ) :
    game.g = fun p ↦ game.c p.1 p := rfl

@[simp, grind =] lemma g_apply (game : LinearQuadraticGame ι act κ ρ) (p : Σ i, act i) :
    game.g p = game.c p.1 p := rfl

/-- Symmetric part `G_s = (1 / 2) (G + Gᵀ)` of the pseudogradient matrix `G`. -/
noncomputable def symPartG (game : LinearQuadraticGame ι act κ ρ) :
    Matrix (Σ i, act i) (Σ i, act i) ℝ :=
  symPartMatrix game.G

lemma symPartG_def (game : LinearQuadraticGame ι act κ ρ) :
    game.symPartG = symPartMatrix game.G := rfl

@[simp, grind =] lemma symPartG_apply (game : LinearQuadraticGame ι act κ ρ)
    (p q : Σ i, act i) :
    game.symPartG p q = (1 / 2 : ℝ) * (game.G p q + game.G q p) := rfl

end BasicDefs

section EvaluationsAndCost

variable {ι : Type*} {act : ι → Type*} {κ ρ : Type*}
variable [Fintype ι] [∀ i, Fintype (act i)]

/-- Affine pseudogradient map `F(x) = G x + g`. -/
def pseudogradient (game : LinearQuadraticGame ι act κ ρ)
    (x : (Σ i, act i) → ℝ) : (Σ i, act i) → ℝ :=
  game.G *ᵥ x + game.g

lemma pseudogradient_def (game : LinearQuadraticGame ι act κ ρ) :
    game.pseudogradient = fun x ↦ game.G *ᵥ x + game.g := rfl

@[simp, grind =] lemma pseudogradient_apply (game : LinearQuadraticGame ι act κ ρ)
    (x : (Σ i, act i) → ℝ) :
    game.pseudogradient x = game.G *ᵥ x + game.g := rfl

lemma blockVec_pseudogradient (game : LinearQuadraticGame ι act κ ρ)
    (x : (Σ i, act i) → ℝ) (i : ι) :
    blockVec (game.pseudogradient x) i = blockVec (game.Q i *ᵥ x + game.c i) i := by
  ext a
  simp [pseudogradient, mulVec, dotProduct]

/-- Euclidean-space view of the affine pseudogradient map `F(x) = G x + g`. -/
noncomputable def pseudogradientEuclidean (game : LinearQuadraticGame ι act κ ρ)
    (x : EuclideanSpace ℝ (Σ i, act i)) : EuclideanSpace ℝ (Σ i, act i) :=
  WithLp.toLp 2 (game.pseudogradient x.ofLp)

lemma pseudogradientEuclidean_def (game : LinearQuadraticGame ι act κ ρ) :
    game.pseudogradientEuclidean =
      fun x ↦ WithLp.toLp 2 (game.pseudogradient x.ofLp) := rfl

@[simp, grind =] lemma ofLp_pseudogradientEuclidean (game : LinearQuadraticGame ι act κ ρ)
    (x : EuclideanSpace ℝ (Σ i, act i)) :
    (game.pseudogradientEuclidean x).ofLp = game.G *ᵥ x.ofLp + game.g := rfl

/-- Player `i`'s quadratic objective `(1 / 2) xᵀ Q^{(i)} x + (c^{(i)})ᵀ x`. -/
noncomputable def playerCost (game : LinearQuadraticGame ι act κ ρ) (i : ι)
    (x : (Σ j, act j) → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (x ⬝ᵥ (game.Q i *ᵥ x)) + game.c i ⬝ᵥ x

lemma playerCost_def (game : LinearQuadraticGame ι act κ ρ) (i : ι)
    (x : (Σ j, act j) → ℝ) :
    game.playerCost i x = (1 / 2 : ℝ) * (x ⬝ᵥ (game.Q i *ᵥ x)) + game.c i ⬝ᵥ x := rfl

/-- Exact Taylor increment identity for player `i`'s cost along unilateral deviations. -/
theorem playerCost_blockUpdate_sub (game : LinearQuadraticGame ι act κ ρ)
    (hsymm : game.IsSymmetricCosts) (x : (Σ j, act j) → ℝ) (i : ι) (yi : act i → ℝ)
    [DecidableEq ι] :
    game.playerCost i (blockUpdate x i yi) - game.playerCost i x =
      blockVec (game.pseudogradient x) i ⬝ᵥ (yi - blockVec x i) +
        (1 / 2 : ℝ) *
          ((yi - blockVec x i) ⬝ᵥ (game.diagBlock i *ᵥ (yi - blockVec x i))) := by
  let d : act i → ℝ := yi - blockVec x i
  have hy : blockUpdate x i yi = x + blockSingle i d := by
    rw [← blockUpdate_sub_self x i yi]; abel
  have hQsymm : (game.Q i).IsSymm := hsymm i
  have hQswap : x ⬝ᵥ (game.Q i *ᵥ blockSingle i d) = (game.Q i *ᵥ x) ⬝ᵥ blockSingle i d := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hQsymm.eq]
  have hcost : game.playerCost i (x + blockSingle i d) - game.playerCost i x =
      (game.Q i *ᵥ x + game.c i) ⬝ᵥ blockSingle i d +
        (1 / 2 : ℝ) * (blockSingle i d ⬝ᵥ (game.Q i *ᵥ blockSingle i d)) := by
    simp only [playerCost_def, mulVec_add, dotProduct_add, add_dotProduct, hQswap,
      dotProduct_comm (blockSingle i d) (game.Q i *ᵥ x)]
    ring
  rw [hy, hcost, dotProduct_blockSingle_right, blockVec_pseudogradient,
    dotProduct_blockSingle_left, blockVec_submatrix_mulVec]
  rfl

/-- Unilateral player-`i` objective expressed directly as `Optimization.qpObj` in `yi`. -/
theorem playerCost_blockUpdate_eq_qpObj (game : LinearQuadraticGame ι act κ ρ)
    (hsymm : game.IsSymmetricCosts) (x : (Σ j, act j) → ℝ) (i : ι) (yi : act i → ℝ)
    [DecidableEq ι] :
    game.playerCost i (blockUpdate x i yi) =
      Optimization.qpObj (game.diagBlock i)
        (blockVec (game.Q i *ᵥ blockUpdate x i 0 + game.c i) i) yi +
        game.playerCost i (blockUpdate x i 0) := by
  have h := game.playerCost_blockUpdate_sub hsymm (blockUpdate x i 0) i yi
  have hupd : blockUpdate (blockUpdate x i 0) i yi = blockUpdate x i yi := by
    ext ⟨j, a⟩
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  have hzero : blockVec (blockUpdate x i 0) i = 0 := by
    ext a; simp
  rw [hupd, hzero, sub_zero, blockVec_pseudogradient] at h
  rw [Optimization.qpObj_def]
  linarith

/-- Shared polyhedral feasibility `A x ≤ b` and `E x = f`. -/
def IsFeasible (game : LinearQuadraticGame ι act κ ρ)
    (x : (Σ i, act i) → ℝ) : Prop :=
  (∀ k, (game.A *ᵥ x) k ≤ game.b k) ∧ game.E *ᵥ x = game.f

lemma isFeasible_def (game : LinearQuadraticGame ι act κ ρ)
    (x : (Σ i, act i) → ℝ) :
    game.IsFeasible x =
      ((∀ k, (game.A *ᵥ x) k ≤ game.b k) ∧ game.E *ᵥ x = game.f) := rfl

@[simp, grind =] lemma isFeasible_iff {game : LinearQuadraticGame ι act κ ρ}
    {x : (Σ i, act i) → ℝ} :
    game.IsFeasible x ↔
      (∀ k, (game.A *ᵥ x) k ≤ game.b k) ∧ game.E *ᵥ x = game.f := Iff.rfl

/-- Shared feasible polyhedron `X = {x | A x ≤ b ∧ E x = f}`. -/
def feasibleSet (game : LinearQuadraticGame ι act κ ρ) :
    Set ((Σ i, act i) → ℝ) :=
  {x | game.IsFeasible x}

lemma feasibleSet_def (game : LinearQuadraticGame ι act κ ρ) :
    game.feasibleSet = {x | game.IsFeasible x} := rfl

@[simp, grind =] lemma mem_feasibleSet_iff {game : LinearQuadraticGame ι act κ ρ}
    {x : (Σ i, act i) → ℝ} :
    x ∈ game.feasibleSet ↔ game.IsFeasible x := Iff.rfl

/-- Shared feasible polyhedron in `EuclideanSpace ℝ (Σ i, act i)`. -/
def feasibleSetEuclidean (game : LinearQuadraticGame ι act κ ρ) :
    Set (EuclideanSpace ℝ (Σ i, act i)) :=
  {x | game.IsFeasible x.ofLp}

lemma feasibleSetEuclidean_def (game : LinearQuadraticGame ι act κ ρ) :
    game.feasibleSetEuclidean = {x | game.IsFeasible x.ofLp} := rfl

@[simp, grind =] lemma mem_feasibleSetEuclidean_iff
    {game : LinearQuadraticGame ι act κ ρ} {x : EuclideanSpace ℝ (Σ i, act i)} :
    x ∈ game.feasibleSetEuclidean ↔ game.IsFeasible x.ofLp := Iff.rfl

private def linFunctional (row : (Σ i, act i) → ℝ) (rhs : ℝ) :
    ((Σ i, act i) → ℝ) →ᴬ[ℝ] ℝ where
  toFun x := row ⬝ᵥ x - rhs
  linear :=
    { toFun := fun x ↦ row ⬝ᵥ x
      map_add' := fun x y ↦ dotProduct_add row x y
      map_smul' := fun r x ↦ dotProduct_smul r row x }
  map_vadd' x y := by
    simp only [vadd_eq_add, LinearMap.coe_mk, AddHom.coe_mk, dotProduct_add]
    ring
  cont := by
    have hcont : Continuous (fun x : (Σ i, act i) → ℝ ↦ ∑ p, row p * x p) :=
      continuous_finsetSum _ fun p _ ↦ continuous_const.mul (continuous_apply p)
    exact hcont.sub continuous_const

/-- The shared feasible set `game.feasibleSet` is a convex polyhedron. -/
theorem isConvexPolyhedron_feasibleSet [Finite κ] [Finite ρ]
    (game : LinearQuadraticGame ι act κ ρ) :
    TauCeti.IsConvexPolyhedron game.feasibleSet := by
  let gAll : κ ⊕ ρ ⊕ ρ → ((Σ i, act i) → ℝ) →ᴬ[ℝ] ℝ :=
    Sum.elim (fun k ↦ linFunctional (game.A k) (game.b k))
      (Sum.elim (fun r ↦ linFunctional (game.E r) (game.f r))
        (fun r ↦ linFunctional (-game.E r) (-game.f r)))
  have hset : game.feasibleSet = {x | ∀ j, gAll j x ≤ 0} := by
    ext x
    simp only [mem_feasibleSet_iff, isFeasible_iff, Set.mem_ofPred_eq, Sum.forall]
    change ((∀ k, (game.A *ᵥ x) k ≤ game.b k) ∧ game.E *ᵥ x = game.f) ↔
      (∀ k, game.A k ⬝ᵥ x - game.b k ≤ 0) ∧
        (∀ r, game.E r ⬝ᵥ x - game.f r ≤ 0) ∧
        (∀ r, (-game.E r) ⬝ᵥ x - (-game.f r) ≤ 0)
    refine and_congr (forall_congr' fun k ↦ ?_) ?_
    · change (game.A k ⬝ᵥ x ≤ game.b k) ↔ game.A k ⬝ᵥ x - game.b k ≤ 0
      rw [sub_nonpos]
    · constructor
      · intro hE
        refine ⟨fun r ↦ ?_, fun r ↦ ?_⟩
        · have hr := congrFun hE r
          change game.E r ⬝ᵥ x = game.f r at hr
          linarith
        · have hr := congrFun hE r
          change game.E r ⬝ᵥ x = game.f r at hr
          simp [neg_dotProduct]; linarith
      · rintro ⟨h1, h2⟩
        ext r
        have h1r : game.E r ⬝ᵥ x - game.f r ≤ 0 := h1 r
        have h2r : (-game.E r) ⬝ᵥ x - (-game.f r) ≤ 0 := h2 r
        rw [neg_dotProduct] at h2r
        change game.E r ⬝ᵥ x = game.f r
        linarith
  rw [hset]
  exact TauCeti.isConvexPolyhedron_setOf_forall gAll

/-- The shared Euclidean feasible set `game.feasibleSetEuclidean` is a convex polyhedron. -/
theorem isConvexPolyhedron_feasibleSetEuclidean [Finite κ] [Finite ρ]
    (game : LinearQuadraticGame ι act κ ρ) :
    TauCeti.IsConvexPolyhedron game.feasibleSetEuclidean := by
  have hpre : game.feasibleSetEuclidean =
      (EuclideanSpace.equiv (Σ i, act i) ℝ).toContinuousLinearMap.toContinuousAffineMap ⁻¹'
        game.feasibleSet := by
    ext x; rfl
  rw [hpre]
  exact (isConvexPolyhedron_feasibleSet game).preimage _

/-- The shared Euclidean feasible set is closed. -/
theorem isClosed_feasibleSetEuclidean [Finite κ] [Finite ρ]
    (game : LinearQuadraticGame ι act κ ρ) :
    IsClosed game.feasibleSetEuclidean :=
  (isConvexPolyhedron_feasibleSetEuclidean game).isClosed

/-- The shared Euclidean feasible set is convex. -/
theorem convex_feasibleSetEuclidean [Finite κ] [Finite ρ]
    (game : LinearQuadraticGame ι act κ ρ) :
    Convex ℝ game.feasibleSetEuclidean :=
  (isConvexPolyhedron_feasibleSetEuclidean game).convex

end EvaluationsAndCost

/-! ### Equilibrium and Joint KKT Definitions -/

section EquilibriumDefs

variable {ι : Type*} {act : ι → Type*} {κ ρ : Type*}
variable [Fintype ι] [∀ i, Fintype (act i)]

/-- Generalized Nash equilibrium (`GNE`): `x ∈ X` and each `x_i` minimizes player `i`'s
quadratic cost given `x_{-i}` over feasible deviations `blockUpdate x i yi ∈ X`. -/
def IsGNE [DecidableEq ι] (game : LinearQuadraticGame ι act κ ρ)
    (x : (Σ i, act i) → ℝ) : Prop :=
  game.IsFeasible x ∧
    ∀ i (yi : act i → ℝ), game.IsFeasible (blockUpdate x i yi) →
      game.playerCost i x ≤ game.playerCost i (blockUpdate x i yi)

lemma isGNE_def [DecidableEq ι] (game : LinearQuadraticGame ι act κ ρ)
    (x : (Σ i, act i) → ℝ) :
    game.IsGNE x =
      (game.IsFeasible x ∧
        ∀ i (yi : act i → ℝ), game.IsFeasible (blockUpdate x i yi) →
          game.playerCost i x ≤ game.playerCost i (blockUpdate x i yi)) := rfl

@[simp, grind =] lemma isGNE_iff [DecidableEq ι] {game : LinearQuadraticGame ι act κ ρ}
    {x : (Σ i, act i) → ℝ} :
    game.IsGNE x ↔
      game.IsFeasible x ∧
        ∀ i (yi : act i → ℝ), game.IsFeasible (blockUpdate x i yi) →
          game.playerCost i x ≤ game.playerCost i (blockUpdate x i yi) := Iff.rfl

/-- Variational GNE defined via the affine variational inequality `VI(X, F)`. -/
def IsVariationalInequalityGNE (game : LinearQuadraticGame ι act κ ρ)
    (x : (Σ i, act i) → ℝ) : Prop :=
  GameTheory.IsVariationalInequalitySol game.feasibleSetEuclidean
    game.pseudogradientEuclidean (WithLp.toLp 2 x)

lemma isVariationalInequalityGNE_def (game : LinearQuadraticGame ι act κ ρ)
    (x : (Σ i, act i) → ℝ) :
    game.IsVariationalInequalityGNE x =
      GameTheory.IsVariationalInequalitySol game.feasibleSetEuclidean
        game.pseudogradientEuclidean (WithLp.toLp 2 x) := rfl

private lemma euclidean_inner_eq_dot (u v : EuclideanSpace ℝ (Σ i, act i)) :
    ⟪u, v⟫_ℝ = u.ofLp ⬝ᵥ v.ofLp := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Coordinate characterization of `IsVariationalInequalityGNE` in dot-product form. -/
@[simp, grind =] theorem isVariationalInequalityGNE_iff
    {game : LinearQuadraticGame ι act κ ρ} {x : (Σ i, act i) → ℝ} :
    game.IsVariationalInequalityGNE x ↔
      game.IsFeasible x ∧ ∀ y : (Σ i, act i) → ℝ, game.IsFeasible y →
        0 ≤ (game.G *ᵥ x + game.g) ⬝ᵥ (y - x) := by
  rw [isVariationalInequalityGNE_def, GameTheory.isVariationalInequalitySol_iff]
  constructor
  · rintro ⟨hx, hvi⟩
    refine ⟨hx, fun y hy ↦ ?_⟩
    have h := hvi (WithLp.toLp 2 y) hy
    rwa [euclidean_inner_eq_dot] at h
  · rintro ⟨hx, hdot⟩
    refine ⟨hx, fun y hy ↦ ?_⟩
    rw [euclidean_inner_eq_dot]
    exact hdot y.ofLp hy

/-- Joint Karush–Kuhn–Tucker conditions `\eqref{eq:KKT}` for `(x, lam, nu)`. -/
def IsJointKKT [Fintype κ] [Fintype ρ] (game : LinearQuadraticGame ι act κ ρ)
    (x : (Σ i, act i) → ℝ) (lam : κ → ℝ) (nu : ρ → ℝ) : Prop :=
  game.G *ᵥ x + game.g + game.Aᵀ *ᵥ lam + game.Eᵀ *ᵥ nu = 0 ∧
    game.E *ᵥ x = game.f ∧
    (∀ k, (game.A *ᵥ x) k ≤ game.b k) ∧
    (∀ k, 0 ≤ lam k) ∧
    lam ⬝ᵥ (game.A *ᵥ x - game.b) = 0

lemma isJointKKT_def [Fintype κ] [Fintype ρ] (game : LinearQuadraticGame ι act κ ρ)
    (x : (Σ i, act i) → ℝ) (lam : κ → ℝ) (nu : ρ → ℝ) :
    game.IsJointKKT x lam nu =
      (game.G *ᵥ x + game.g + game.Aᵀ *ᵥ lam + game.Eᵀ *ᵥ nu = 0 ∧
        game.E *ᵥ x = game.f ∧
        (∀ k, (game.A *ᵥ x) k ≤ game.b k) ∧
        (∀ k, 0 ≤ lam k) ∧
        lam ⬝ᵥ (game.A *ᵥ x - game.b) = 0) := rfl

section JointKKTAPI

variable [Fintype κ] [Fintype ρ] {game : LinearQuadraticGame ι act κ ρ}
  {x : (Σ i, act i) → ℝ} {lam : κ → ℝ} {nu : ρ → ℝ}

@[simp, grind =] lemma isJointKKT_iff :
    game.IsJointKKT x lam nu ↔
      game.G *ᵥ x + game.g + game.Aᵀ *ᵥ lam + game.Eᵀ *ᵥ nu = 0 ∧
        game.E *ᵥ x = game.f ∧
        (∀ k, (game.A *ᵥ x) k ≤ game.b k) ∧
        (∀ k, 0 ≤ lam k) ∧
        lam ⬝ᵥ (game.A *ᵥ x - game.b) = 0 := Iff.rfl

lemma IsJointKKT.stationarity (h : game.IsJointKKT x lam nu) :
    game.G *ᵥ x + game.g + game.Aᵀ *ᵥ lam + game.Eᵀ *ᵥ nu = 0 := h.1

lemma IsJointKKT.feasible (h : game.IsJointKKT x lam nu) : game.IsFeasible x :=
  ⟨h.2.2.1, h.2.1⟩

lemma IsJointKKT.lam_nonneg (h : game.IsJointKKT x lam nu) (k : κ) : 0 ≤ lam k :=
  h.2.2.2.1 k

lemma IsJointKKT.comp_slack (h : game.IsJointKKT x lam nu) :
    lam ⬝ᵥ (game.A *ᵥ x - game.b) = 0 := h.2.2.2.2

/-- Coordinatewise complementary slackness deduced from dot-product complementarity. -/
lemma comp_slack_coord_of_dot {α : Type*} [Fintype α] {lam s : α → ℝ}
    (hlam : ∀ k, 0 ≤ lam k) (hs : ∀ k, s k ≤ 0) (hdot : lam ⬝ᵥ s = 0) (k : α) :
    lam k * s k = 0 := by
  have hnn : ∀ j, 0 ≤ -(lam j * s j) := fun j ↦
    neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hlam j) (hs j))
  have hsum : ∑ j : α, -(lam j * s j) = 0 := by
    rw [Finset.sum_neg_distrib, ← dotProduct]; exact neg_eq_zero.mpr hdot
  exact neg_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hnn j).mp hsum k
    (Finset.mem_univ k))

/-- Componentwise complementary slackness deduced from `IsJointKKT`. -/
theorem IsJointKKT.comp_slack_coord (h : game.IsJointKKT x lam nu) (k : κ) :
    lam k * ((game.A *ᵥ x) k - game.b k) = 0 :=
  comp_slack_coord_of_dot h.lam_nonneg (fun j ↦ sub_nonpos.mpr (h.2.2.1 j)) h.comp_slack k

/-- Alternative characterization of `IsJointKKT` with coordinatewise complementary slackness. -/
theorem isJointKKT_iff_coord_comp :
    game.IsJointKKT x lam nu ↔
      game.G *ᵥ x + game.g + game.Aᵀ *ᵥ lam + game.Eᵀ *ᵥ nu = 0 ∧
        game.E *ᵥ x = game.f ∧
        (∀ k, (game.A *ᵥ x) k ≤ game.b k) ∧
        (∀ k, 0 ≤ lam k) ∧
        (∀ k, lam k * ((game.A *ᵥ x) k - game.b k) = 0) := by
  refine ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.comp_slack_coord⟩, ?_⟩
  rintro ⟨hs, he, hp, hd, hc⟩
  exact ⟨hs, he, hp, hd, Finset.sum_eq_zero fun k _ ↦ hc k⟩

end JointKKTAPI

/-- Player `i`'s KKT conditions for subproblem `\eqref{eq:QPi}` at profile `x`. -/
def HasPlayerKKT [Fintype κ] [Fintype ρ] (game : LinearQuadraticGame ι act κ ρ) (i : ι)
    (x : (Σ j, act j) → ℝ) (lam : κ → ℝ) (nu : ρ → ℝ) : Prop :=
  game.IsFeasible x ∧
    (∀ k, 0 ≤ lam k) ∧
    lam ⬝ᵥ (game.A *ᵥ x - game.b) = 0 ∧
    blockVec (game.Q i *ᵥ x + game.c i + game.Aᵀ *ᵥ lam + game.Eᵀ *ᵥ nu) i = 0

lemma hasPlayerKKT_def [Fintype κ] [Fintype ρ] (game : LinearQuadraticGame ι act κ ρ) (i : ι)
    (x : (Σ j, act j) → ℝ) (lam : κ → ℝ) (nu : ρ → ℝ) :
    game.HasPlayerKKT i x lam nu =
      (game.IsFeasible x ∧ (∀ k, 0 ≤ lam k) ∧ lam ⬝ᵥ (game.A *ᵥ x - game.b) = 0 ∧
        blockVec (game.Q i *ᵥ x + game.c i + game.Aᵀ *ᵥ lam + game.Eᵀ *ᵥ nu) i = 0) := rfl

@[simp, grind =] lemma hasPlayerKKT_iff [Fintype κ] [Fintype ρ]
    {game : LinearQuadraticGame ι act κ ρ} {i : ι} {x : (Σ j, act j) → ℝ}
    {lam : κ → ℝ} {nu : ρ → ℝ} :
    game.HasPlayerKKT i x lam nu ↔
      game.IsFeasible x ∧ (∀ k, 0 ≤ lam k) ∧ lam ⬝ᵥ (game.A *ᵥ x - game.b) = 0 ∧
        blockVec (game.Q i *ᵥ x + game.c i + game.Aᵀ *ᵥ lam + game.Eᵀ *ᵥ nu) i = 0 := Iff.rfl

/-- Shared-multiplier GNE: `x ∈ X` and there exist shared Lagrange multipliers `(lam, nu)`
satisfying every player's subproblem KKT conditions simultaneously. -/
def HasSharedMultipliersGNE [Fintype κ] [Fintype ρ] (game : LinearQuadraticGame ι act κ ρ)
    (x : (Σ i, act i) → ℝ) : Prop :=
  game.IsFeasible x ∧ ∃ (lam : κ → ℝ) (nu : ρ → ℝ), ∀ i, game.HasPlayerKKT i x lam nu

lemma hasSharedMultipliersGNE_def [Fintype κ] [Fintype ρ]
    (game : LinearQuadraticGame ι act κ ρ) (x : (Σ i, act i) → ℝ) :
    game.HasSharedMultipliersGNE x =
      (game.IsFeasible x ∧
        ∃ (lam : κ → ℝ) (nu : ρ → ℝ), ∀ i, game.HasPlayerKKT i x lam nu) := rfl

@[simp, grind =] lemma hasSharedMultipliersGNE_iff [Fintype κ] [Fintype ρ]
    {game : LinearQuadraticGame ι act κ ρ} {x : (Σ i, act i) → ℝ} :
    game.HasSharedMultipliersGNE x ↔
      game.IsFeasible x ∧
        ∃ (lam : κ → ℝ) (nu : ρ → ℝ), ∀ i, game.HasPlayerKKT i x lam nu := Iff.rfl

end EquilibriumDefs

end LinearQuadraticGame

end Papers.arxiv_2605_16002
