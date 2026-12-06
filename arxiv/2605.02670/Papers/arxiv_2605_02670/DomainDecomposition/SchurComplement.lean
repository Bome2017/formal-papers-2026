module

/- Source paper attribution (adapted work):
Title: Efficient generation of Gaussian random fields on metric graphs via domain decomposition
and mass matrix lumping
Authors: Mihály Kovács, Gyula Molnár, Máté András Száraz
Source: arXiv:2605.02670v1 (2026-05-04), https://arxiv.org/abs/2605.02670v1
Copyright: Copyright (c) 2026 Mihály Kovács, Gyula Molnár, Máté András Száraz
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2605_02670.FEMDiscretization
public import PaperLib.LinearAlgebra.Matrix.SchurComplement

/-!
# Metric-Graph Domain Decomposition and Global Schur Complement

Formalization of the non-overlapping domain-decomposition block partition and global Schur
complement reduction of Sections 2.4 (Eq. (6)) and 2.6 (Eq. (8)) of `arXiv:2605.02670v1`
(*Efficient generation of Gaussian random fields on metric graphs via domain decomposition and
mass matrix lumping*):

1. **Interface–interior decomposition**: equivalence `graphMeshNodeEquivSum` splitting
   `GraphMeshNode V BEdge n` into topological interface vertices $\Gamma = V$ (`Sum.inl`) and
   strictly interior edge nodes $I = \bigsqcup_{e \in E} I_e$ (`Sum.inr`), together with block
   extractions `globalInteriorBlock` ($A_{II}$), `globalInteriorBoundaryBlock` ($A_{I\Gamma}$),
   `globalBoundaryInteriorBlock` ($A_{\Gamma I}$), `globalBoundaryBlock` ($A_{\Gamma\Gamma}$),
   `globalInteriorVec` ($W_I$), and `globalBoundaryVec` ($W_\Gamma$).
2. **Global Schur complement and condensed right-hand side**: `globalSchurComplement`
   ($S = A_{\Gamma\Gamma} - A_{\Gamma I} A_{II}^{-1} A_{I\Gamma}$), its identification with
   `Matrix.genSchurComplement₁₁`, and `globalCondensedRhs`
   ($g_\Gamma = W_\Gamma - A_{\Gamma I} A_{II}^{-1} W_I$).
3. **Symmetry, positive definiteness, and edge-block-diagonal decoupling**:
   `isSymm_globalInteriorBlock`, `isSymm_globalSchurComplement`, `posDef_globalInteriorBlock`,
   `posDef_globalSchurComplement` via quadratic-form minimization, specializations to
   `femLinearMatrix` and `femLumpedLinearMatrix`, and edge-wise block-diagonal decoupling
   `globalInteriorBlock_femLinearMatrix_eq_zero_of_edge_ne`,
   `globalInteriorBlock_femLumpedLinearMatrix_eq_zero_of_edge_ne`, and
   `inv_globalInteriorBlock_eq_zero_of_edge_ne`.
4. **Exact Schur elimination equivalence**: `globalSchur_solve_iff` characterizing $A u = W$ via
   $S u_\Gamma = g_\Gamma$ and $u_I = A_{II}^{-1}(W_I - A_{I\Gamma} u_\Gamma)$, and explicit
   componentwise formulas `inv_mulVec_inl` and `inv_mulVec_inr` for $A^{-1} W$.

## Main declarations

* `DomainDecomposition.graphMeshNodeEquivSum`, `DomainDecomposition.globalInteriorBlock`,
  `DomainDecomposition.globalInteriorBoundaryBlock`,
  `DomainDecomposition.globalBoundaryInteriorBlock`, `DomainDecomposition.globalBoundaryBlock`,
  `DomainDecomposition.globalInteriorVec`, `DomainDecomposition.globalBoundaryVec`.
* `DomainDecomposition.globalSchurComplement`, `DomainDecomposition.globalCondensedRhs`,
  `DomainDecomposition.globalSchurComplement_eq_genSchurComplement₁₁`.
* `DomainDecomposition.isSymm_globalInteriorBlock`,
  `DomainDecomposition.isSymm_globalSchurComplement`,
  `DomainDecomposition.dotProduct_mulVec_globalSchurComplement`,
  `DomainDecomposition.posDef_globalInteriorBlock`,
  `DomainDecomposition.posDef_globalSchurComplement`,
  `DomainDecomposition.posDef_globalInteriorBlock_femLinearMatrix`,
  `DomainDecomposition.posDef_globalSchurComplement_femLinearMatrix`,
  `DomainDecomposition.posDef_globalInteriorBlock_femLumpedLinearMatrix`,
  `DomainDecomposition.posDef_globalSchurComplement_femLumpedLinearMatrix`.
* `DomainDecomposition.globalInteriorBlock_femLinearMatrix_eq_zero_of_edge_ne`,
  `DomainDecomposition.globalInteriorBlock_femLumpedLinearMatrix_eq_zero_of_edge_ne`,
  `DomainDecomposition.inv_globalInteriorBlock_eq_blockDiagonal'`,
  `DomainDecomposition.inv_globalInteriorBlock_eq_zero_of_edge_ne`.
* `DomainDecomposition.globalSchur_solve_iff`, `DomainDecomposition.inv_mulVec_inl`,
  `DomainDecomposition.inv_mulVec_inr`.

## Source correspondence

* `main.tex`: Section 2.4 (Eq. (6), line 178), Section 2.6 (Eq. (8), line 211).
-/

public section

noncomputable section

namespace Papers.arxiv_2605_02670.DomainDecomposition

open Papers.arxiv_2605_02670.FEM MetricGraph Matrix
open scoped Matrix

/-! ### 1. Interface–Interior Mesh Decomposition and Block Extractions -/

section BlockExtractions

variable {V BEdge : Type*} {n : BEdge → ℕ}

/-- Canonical equivalence decomposing global finite-element mesh nodes `GraphMeshNode V BEdge n`
into interface topological vertices `Sum.inl v` (`v : V`) and strictly interior edge nodes
`Sum.inr ⟨e, i⟩` (`e : BEdge`, `i : Fin (n e - 1)`). -/
@[expose, nolint defsWithUnderscore] def graphMeshNodeEquivSum (n : BEdge → ℕ) :
    GraphMeshNode V BEdge n ≃ V ⊕ (Σ e : BEdge, Fin (n e - 1)) :=
  Equiv.refl _

/-- Definitional unfolding of `DomainDecomposition.graphMeshNodeEquivSum`. -/
theorem graphMeshNodeEquivSum_def (n : BEdge → ℕ) :
    graphMeshNodeEquivSum (V := V) n = Equiv.refl _ :=
  rfl

/-- Forward evaluation of `DomainDecomposition.graphMeshNodeEquivSum`. -/
@[simp, grind =]
theorem graphMeshNodeEquivSum_apply (n : BEdge → ℕ) (x : GraphMeshNode V BEdge n) :
    graphMeshNodeEquivSum n x = x :=
  rfl

/-- Inverse evaluation of `DomainDecomposition.graphMeshNodeEquivSum`. -/
@[simp, grind =]
theorem graphMeshNodeEquivSum_symm_apply (n : BEdge → ℕ)
    (x : V ⊕ (Σ e : BEdge, Fin (n e - 1))) :
    (graphMeshNodeEquivSum n).symm x = x :=
  rfl

/-- Interior–interior block $A_{II}$ of a global mesh matrix `A`, indexed by strictly interior
edge nodes `Σ e : BEdge, Fin (n e - 1)`. -/
@[expose, nolint defsWithUnderscore] def globalInteriorBlock
    (A : Matrix (GraphMeshNode V BEdge n) (GraphMeshNode V BEdge n) ℝ) :
    Matrix (Σ e : BEdge, Fin (n e - 1)) (Σ e : BEdge, Fin (n e - 1)) ℝ :=
  A.submatrix Sum.inr Sum.inr

/-- Definitional unfolding of `DomainDecomposition.globalInteriorBlock`. -/
theorem globalInteriorBlock_def
    (A : Matrix (GraphMeshNode V BEdge n) (GraphMeshNode V BEdge n) ℝ) :
    globalInteriorBlock A = A.submatrix Sum.inr Sum.inr :=
  rfl

/-- Entrywise formula for `DomainDecomposition.globalInteriorBlock`. -/
@[simp, grind =]
theorem globalInteriorBlock_apply
    (A : Matrix (GraphMeshNode V BEdge n) (GraphMeshNode V BEdge n) ℝ)
    (i j : Σ e : BEdge, Fin (n e - 1)) :
    globalInteriorBlock A i j = A (Sum.inr i) (Sum.inr j) :=
  rfl

/-- Interior–boundary coupling block $A_{I\Gamma}$ of a global mesh matrix `A`. -/
@[expose, nolint defsWithUnderscore] def globalInteriorBoundaryBlock
    (A : Matrix (GraphMeshNode V BEdge n) (GraphMeshNode V BEdge n) ℝ) :
    Matrix (Σ e : BEdge, Fin (n e - 1)) V ℝ :=
  A.submatrix Sum.inr Sum.inl

/-- Definitional unfolding of `DomainDecomposition.globalInteriorBoundaryBlock`. -/
theorem globalInteriorBoundaryBlock_def
    (A : Matrix (GraphMeshNode V BEdge n) (GraphMeshNode V BEdge n) ℝ) :
    globalInteriorBoundaryBlock A = A.submatrix Sum.inr Sum.inl :=
  rfl

/-- Entrywise formula for `DomainDecomposition.globalInteriorBoundaryBlock`. -/
@[simp, grind =]
theorem globalInteriorBoundaryBlock_apply
    (A : Matrix (GraphMeshNode V BEdge n) (GraphMeshNode V BEdge n) ℝ)
    (i : Σ e : BEdge, Fin (n e - 1)) (v : V) :
    globalInteriorBoundaryBlock A i v = A (Sum.inr i) (Sum.inl v) :=
  rfl

/-- Boundary–interior coupling block $A_{\Gamma I}$ of a global mesh matrix `A`. -/
@[expose, nolint defsWithUnderscore] def globalBoundaryInteriorBlock
    (A : Matrix (GraphMeshNode V BEdge n) (GraphMeshNode V BEdge n) ℝ) :
    Matrix V (Σ e : BEdge, Fin (n e - 1)) ℝ :=
  A.submatrix Sum.inl Sum.inr

/-- Definitional unfolding of `DomainDecomposition.globalBoundaryInteriorBlock`. -/
theorem globalBoundaryInteriorBlock_def
    (A : Matrix (GraphMeshNode V BEdge n) (GraphMeshNode V BEdge n) ℝ) :
    globalBoundaryInteriorBlock A = A.submatrix Sum.inl Sum.inr :=
  rfl

/-- Entrywise formula for `DomainDecomposition.globalBoundaryInteriorBlock`. -/
@[simp, grind =]
theorem globalBoundaryInteriorBlock_apply
    (A : Matrix (GraphMeshNode V BEdge n) (GraphMeshNode V BEdge n) ℝ)
    (v : V) (j : Σ e : BEdge, Fin (n e - 1)) :
    globalBoundaryInteriorBlock A v j = A (Sum.inl v) (Sum.inr j) :=
  rfl

/-- Boundary–boundary interface block $A_{\Gamma\Gamma}$ of a global mesh matrix `A`, indexed by
topological vertices `V`. -/
@[expose, nolint defsWithUnderscore] def globalBoundaryBlock
    (A : Matrix (GraphMeshNode V BEdge n) (GraphMeshNode V BEdge n) ℝ) :
    Matrix V V ℝ :=
  A.submatrix Sum.inl Sum.inl

/-- Definitional unfolding of `DomainDecomposition.globalBoundaryBlock`. -/
theorem globalBoundaryBlock_def
    (A : Matrix (GraphMeshNode V BEdge n) (GraphMeshNode V BEdge n) ℝ) :
    globalBoundaryBlock A = A.submatrix Sum.inl Sum.inl :=
  rfl

/-- Entrywise formula for `DomainDecomposition.globalBoundaryBlock`. -/
@[simp, grind =]
theorem globalBoundaryBlock_apply
    (A : Matrix (GraphMeshNode V BEdge n) (GraphMeshNode V BEdge n) ℝ)
    (v w : V) :
    globalBoundaryBlock A v w = A (Sum.inl v) (Sum.inl w) :=
  rfl

/-- Interior component vector $W_I$ restricted to strictly interior edge nodes. -/
@[expose, nolint defsWithUnderscore] def globalInteriorVec (W : GraphMeshNode V BEdge n → ℝ) :
    (Σ e : BEdge, Fin (n e - 1)) → ℝ :=
  fun i ↦ W (Sum.inr i)

/-- Definitional unfolding of `DomainDecomposition.globalInteriorVec`. -/
theorem globalInteriorVec_def (W : GraphMeshNode V BEdge n → ℝ) :
    globalInteriorVec W = fun i ↦ W (Sum.inr i) :=
  rfl

/-- Entrywise formula for `DomainDecomposition.globalInteriorVec`. -/
@[simp, grind =]
theorem globalInteriorVec_apply (W : GraphMeshNode V BEdge n → ℝ)
    (i : Σ e : BEdge, Fin (n e - 1)) :
    globalInteriorVec W i = W (Sum.inr i) :=
  rfl

/-- Boundary interface component vector $W_\Gamma$ restricted to topological vertices `V`. -/
@[expose, nolint defsWithUnderscore]
def globalBoundaryVec (W : GraphMeshNode V BEdge n → ℝ) : V → ℝ :=
  fun v ↦ W (Sum.inl v)

/-- Definitional unfolding of `DomainDecomposition.globalBoundaryVec`. -/
theorem globalBoundaryVec_def (W : GraphMeshNode V BEdge n → ℝ) :
    globalBoundaryVec W = fun v ↦ W (Sum.inl v) :=
  rfl

/-- Entrywise formula for `DomainDecomposition.globalBoundaryVec`. -/
@[simp, grind =]
theorem globalBoundaryVec_apply (W : GraphMeshNode V BEdge n → ℝ) (v : V) :
    globalBoundaryVec W v = W (Sum.inl v) :=
  rfl

/-- Reindexing `A` by `graphMeshNodeEquivSum n` exhibits `A` in `2 × 2` block form
`fromBlocks (globalBoundaryBlock A) (globalBoundaryInteriorBlock A)
(globalInteriorBoundaryBlock A) (globalInteriorBlock A)`. -/
theorem reindex_graphMeshNodeEquivSum_eq_fromBlocks
    (A : Matrix (GraphMeshNode V BEdge n) (GraphMeshNode V BEdge n) ℝ) :
    A.reindex (graphMeshNodeEquivSum n) (graphMeshNodeEquivSum n) =
      fromBlocks (globalBoundaryBlock A) (globalBoundaryInteriorBlock A)
        (globalInteriorBoundaryBlock A) (globalInteriorBlock A) := by
  ext (v | i) (w | j) <;> rfl

/-- Swapping the vertex and interior summands exhibits `A` with `globalInteriorBlock A` in the
`(1, 1)` position, matching Eq. (6). -/
theorem reindex_swap_eq_fromBlocks
    (A : Matrix (GraphMeshNode V BEdge n) (GraphMeshNode V BEdge n) ℝ) :
    A.reindex ((graphMeshNodeEquivSum n).trans (Equiv.sumComm V _))
        ((graphMeshNodeEquivSum n).trans (Equiv.sumComm V _)) =
      fromBlocks (globalInteriorBlock A) (globalInteriorBoundaryBlock A)
        (globalBoundaryInteriorBlock A) (globalBoundaryBlock A) := by
  ext (i | v) (j | w) <;> rfl

/-- Boundary row of block matrix-vector multiplication `(A *ᵥ u)_\Gamma`. -/
theorem globalBoundaryVec_mulVec [Fintype V] [Fintype BEdge]
    (A : Matrix (GraphMeshNode V BEdge n) (GraphMeshNode V BEdge n) ℝ)
    (u : GraphMeshNode V BEdge n → ℝ) :
    globalBoundaryVec (A *ᵥ u) =
      globalBoundaryBlock A *ᵥ globalBoundaryVec u +
        globalBoundaryInteriorBlock A *ᵥ globalInteriorVec u := by
  ext v
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

/-- Interior row of block matrix-vector multiplication `(A *ᵥ u)_I`. -/
theorem globalInteriorVec_mulVec [Fintype V] [Fintype BEdge]
    (A : Matrix (GraphMeshNode V BEdge n) (GraphMeshNode V BEdge n) ℝ)
    (u : GraphMeshNode V BEdge n → ℝ) :
    globalInteriorVec (A *ᵥ u) =
      globalInteriorBoundaryBlock A *ᵥ globalBoundaryVec u +
        globalInteriorBlock A *ᵥ globalInteriorVec u := by
  ext i
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

/-- Symmetry of `A` implies `(globalInteriorBoundaryBlock A)ᵀ = globalBoundaryInteriorBlock A`. -/
theorem transpose_globalInteriorBoundaryBlock_of_isSymm
    {A : Matrix (GraphMeshNode V BEdge n) (GraphMeshNode V BEdge n) ℝ} (hA : A.IsSymm) :
    (globalInteriorBoundaryBlock A)ᵀ = globalBoundaryInteriorBlock A := by
  ext v i
  simp [hA.apply]

/-- Symmetry of `A` implies `(globalBoundaryInteriorBlock A)ᵀ = globalInteriorBoundaryBlock A`. -/
theorem transpose_globalBoundaryInteriorBlock_of_isSymm
    {A : Matrix (GraphMeshNode V BEdge n) (GraphMeshNode V BEdge n) ℝ} (hA : A.IsSymm) :
    (globalBoundaryInteriorBlock A)ᵀ = globalInteriorBoundaryBlock A := by
  ext i v
  simp [hA.apply]

/-- Symmetry of `globalBoundaryBlock A` when `A` is symmetric. -/
theorem isSymm_globalBoundaryBlock
    {A : Matrix (GraphMeshNode V BEdge n) (GraphMeshNode V BEdge n) ℝ} (hA : A.IsSymm) :
    (globalBoundaryBlock A).IsSymm := by
  ext v w
  simp [hA.apply]

end BlockExtractions

/-! ### 2. Global Schur Complement and Condensed Right-Hand Side -/

section GlobalSchurDefs

variable {V BEdge : Type*} {n : BEdge → ℕ} [Fintype BEdge] [DecidableEq BEdge]

/-- Global Schur complement matrix
$S = A_{\Gamma\Gamma} - A_{\Gamma I} A_{II}^{-1} A_{I\Gamma}$ on the interface vertices $\Gamma = V$
from Section 2.6 (Eq. (8)). -/
@[expose, nolint defsWithUnderscore] def globalSchurComplement
    (A : Matrix (GraphMeshNode V BEdge n) (GraphMeshNode V BEdge n) ℝ) :
    Matrix V V ℝ :=
  globalBoundaryBlock A -
    globalBoundaryInteriorBlock A * (globalInteriorBlock A)⁻¹ * globalInteriorBoundaryBlock A

/-- Definitional unfolding of `DomainDecomposition.globalSchurComplement`. -/
theorem globalSchurComplement_def
    (A : Matrix (GraphMeshNode V BEdge n) (GraphMeshNode V BEdge n) ℝ) :
    globalSchurComplement A =
      globalBoundaryBlock A -
        globalBoundaryInteriorBlock A * (globalInteriorBlock A)⁻¹ *
          globalInteriorBoundaryBlock A :=
  rfl

/-- Entrywise formula for `DomainDecomposition.globalSchurComplement`. -/
@[simp, grind =]
theorem globalSchurComplement_apply
    (A : Matrix (GraphMeshNode V BEdge n) (GraphMeshNode V BEdge n) ℝ) (v w : V) :
    globalSchurComplement A v w =
      globalBoundaryBlock A v w -
        (globalBoundaryInteriorBlock A * (globalInteriorBlock A)⁻¹ *
          globalInteriorBoundaryBlock A) v w :=
  rfl

/-- Identification of `globalSchurComplement A` with the generalized `(1, 1)` Schur complement
`Matrix.genSchurComplement₁₁` of the interior-first `2 × 2` block partition. -/
theorem globalSchurComplement_eq_genSchurComplement₁₁
    (A : Matrix (GraphMeshNode V BEdge n) (GraphMeshNode V BEdge n) ℝ) :
    globalSchurComplement A =
      Matrix.genSchurComplement₁₁ (globalInteriorBoundaryBlock A)
        (globalBoundaryInteriorBlock A) (globalBoundaryBlock A)
        (globalInteriorBlock A)⁻¹ :=
  rfl

/-- Condensed interface right-hand side $g_\Gamma = W_\Gamma - A_{\Gamma I} A_{II}^{-1} W_I$ from
Section 2.6 (Eq. (8)). -/
@[expose, nolint defsWithUnderscore] def globalCondensedRhs
    (A : Matrix (GraphMeshNode V BEdge n) (GraphMeshNode V BEdge n) ℝ)
    (W : GraphMeshNode V BEdge n → ℝ) : V → ℝ :=
  globalBoundaryVec W -
    (globalBoundaryInteriorBlock A * (globalInteriorBlock A)⁻¹) *ᵥ globalInteriorVec W

/-- Definitional unfolding of `DomainDecomposition.globalCondensedRhs`. -/
theorem globalCondensedRhs_def
    (A : Matrix (GraphMeshNode V BEdge n) (GraphMeshNode V BEdge n) ℝ)
    (W : GraphMeshNode V BEdge n → ℝ) :
    globalCondensedRhs A W =
      globalBoundaryVec W -
        (globalBoundaryInteriorBlock A * (globalInteriorBlock A)⁻¹) *ᵥ
          globalInteriorVec W :=
  rfl

/-- Entrywise formula for `DomainDecomposition.globalCondensedRhs`. -/
@[simp, grind =]
theorem globalCondensedRhs_apply
    (A : Matrix (GraphMeshNode V BEdge n) (GraphMeshNode V BEdge n) ℝ)
    (W : GraphMeshNode V BEdge n → ℝ) (v : V) :
    globalCondensedRhs A W v =
      globalBoundaryVec W v -
        ((globalBoundaryInteriorBlock A * (globalInteriorBlock A)⁻¹) *ᵥ
          globalInteriorVec W) v :=
  rfl

end GlobalSchurDefs

/-! ### 3. Symmetry and Positive Definiteness of `globalInteriorBlock` and
`globalSchurComplement` -/

section SymmetryAndPosDef

variable {V BEdge : Type*} {n : BEdge → ℕ}

/-- Symmetry of `globalInteriorBlock A` when `A` is symmetric. -/
theorem isSymm_globalInteriorBlock
    {A : Matrix (GraphMeshNode V BEdge n) (GraphMeshNode V BEdge n) ℝ} (hA : A.IsSymm) :
    (globalInteriorBlock A).IsSymm := by
  ext i j
  simp [hA.apply]

/-- Symmetry of `globalSchurComplement A` when `A` is symmetric. -/
theorem isSymm_globalSchurComplement [Fintype BEdge] [DecidableEq BEdge]
    {A : Matrix (GraphMeshNode V BEdge n) (GraphMeshNode V BEdge n) ℝ} (hA : A.IsSymm) :
    (globalSchurComplement A).IsSymm := by
  rw [Matrix.IsSymm, globalSchurComplement_def, Matrix.transpose_sub, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_nonsing_inv,
    transpose_globalInteriorBoundaryBlock_of_isSymm hA,
    transpose_globalBoundaryInteriorBlock_of_isSymm hA,
    (isSymm_globalBoundaryBlock hA).eq, (isSymm_globalInteriorBlock hA).eq,
    Matrix.mul_assoc]

/-- Quadratic-form minimization identity for the global Schur complement: for symmetric `A` with
invertible interior block `A_{II}` and any boundary vector `x_Γ`, extending `x_Γ` by the
harmonic interior lift `x_I = -A_{II}⁻¹ A_{IΓ} x_Γ` satisfies
`x_Γ ⬝ᵥ (S *ᵥ x_Γ) = x ⬝ᵥ (A *ᵥ x)`. -/
theorem dotProduct_mulVec_globalSchurComplement [Fintype V] [Fintype BEdge] [DecidableEq BEdge]
    {A : Matrix (GraphMeshNode V BEdge n) (GraphMeshNode V BEdge n) ℝ}
    (hII : IsUnit (globalInteriorBlock A)) (xΓ : V → ℝ) :
    xΓ ⬝ᵥ (globalSchurComplement A *ᵥ xΓ) =
      let x : GraphMeshNode V BEdge n → ℝ :=
        Sum.elim xΓ (-((globalInteriorBlock A)⁻¹ *ᵥ (globalInteriorBoundaryBlock A *ᵥ xΓ)))
      x ⬝ᵥ (A *ᵥ x) := by
  dsimp only
  set x : GraphMeshNode V BEdge n → ℝ :=
    Sum.elim xΓ (-((globalInteriorBlock A)⁻¹ *ᵥ (globalInteriorBoundaryBlock A *ᵥ xΓ)))
  have hxΓ : globalBoundaryVec x = xΓ := rfl
  have hxI : globalInteriorVec x =
      -((globalInteriorBlock A)⁻¹ *ᵥ (globalInteriorBoundaryBlock A *ᵥ xΓ)) := rfl
  have hII_cancel : globalInteriorBoundaryBlock A *ᵥ xΓ +
      globalInteriorBlock A *ᵥ globalInteriorVec x = 0 := by
    rw [hxI, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det (globalInteriorBlock A)).mp hII),
      Matrix.one_mulVec, add_neg_cancel]
  have hx_split : x ⬝ᵥ (A *ᵥ x) =
      xΓ ⬝ᵥ globalBoundaryVec (A *ᵥ x) +
        globalInteriorVec x ⬝ᵥ globalInteriorVec (A *ᵥ x) := by
    simp [x, dotProduct, Fintype.sum_sum_type]
  rw [hx_split, globalBoundaryVec_mulVec, globalInteriorVec_mulVec, hxΓ, hII_cancel,
    dotProduct_zero, add_zero, hxI, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
    globalSchurComplement_def, Matrix.sub_mulVec, Matrix.mulVec_mulVec, sub_eq_add_neg]

/-- Positive definiteness of the interior block `globalInteriorBlock A` whenever `A.PosDef`. -/
theorem posDef_globalInteriorBlock
    {A : Matrix (GraphMeshNode V BEdge n) (GraphMeshNode V BEdge n) ℝ} (hA : A.PosDef) :
    (globalInteriorBlock A).PosDef :=
  hA.submatrix Sum.inr_injective

/-- Positive definiteness of the global Schur complement `globalSchurComplement A` whenever
`A.PosDef`. -/
theorem posDef_globalSchurComplement [Finite V] [Fintype BEdge] [DecidableEq BEdge]
    {A : Matrix (GraphMeshNode V BEdge n) (GraphMeshNode V BEdge n) ℝ}
    (hA : A.PosDef) :
    (globalSchurComplement A).PosDef := by
  cases nonempty_fintype V
  have hSymm : A.IsSymm := Matrix.isHermitian_iff_isSymm.mp hA.isHermitian
  have hII : IsUnit (globalInteriorBlock A) := (posDef_globalInteriorBlock hA).isUnit
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (isSymm_globalSchurComplement hSymm), ?_⟩
  intro xΓ hxΓ
  rw [star_trivial, dotProduct_mulVec_globalSchurComplement hII xΓ]
  dsimp only
  set x : GraphMeshNode V BEdge n → ℝ :=
    Sum.elim xΓ (-((globalInteriorBlock A)⁻¹ *ᵥ (globalInteriorBoundaryBlock A *ᵥ xΓ)))
  have hx : x ≠ 0 := by
    intro hx0
    apply hxΓ
    ext v
    exact congrFun hx0 (Sum.inl v)
  have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hA).2 hx
  simpa only [star_trivial] using hpos

/-- Positive definiteness of the interior block of the consistent shifted FEM operator
`femLinearMatrix G n hn cI cL` for `0 < cI`, `0 ≤ cL`, and every vertex having an incident
half-edge. -/
theorem posDef_globalInteriorBlock_femLinearMatrix [Finite V] [Fintype BEdge]
    [DecidableEq V] [DecidableEq BEdge] (G : MetricGraph V BEdge Empty) (n : BEdge → ℕ)
    (hn : ∀ e, 1 ≤ n e) (hinc : ∀ v : V, Nonempty (G.IncidHalfEdge v))
    {cI cL : ℝ} (hcI : 0 < cI) (hcL : 0 ≤ cL) :
    (globalInteriorBlock (femLinearMatrix G n hn cI cL)).PosDef :=
  posDef_globalInteriorBlock (posDef_femLinearMatrix G n hn hinc hcI hcL)

/-- Positive definiteness of the global Schur complement of the consistent shifted FEM operator
`femLinearMatrix G n hn cI cL` for `0 < cI`, `0 ≤ cL`, and every vertex having an incident
half-edge. -/
theorem posDef_globalSchurComplement_femLinearMatrix [Finite V] [Fintype BEdge]
    [DecidableEq V] [DecidableEq BEdge] (G : MetricGraph V BEdge Empty)
    (n : BEdge → ℕ) (hn : ∀ e, 1 ≤ n e) (hinc : ∀ v : V, Nonempty (G.IncidHalfEdge v))
    {cI cL : ℝ} (hcI : 0 < cI) (hcL : 0 ≤ cL) :
    (globalSchurComplement (femLinearMatrix G n hn cI cL)).PosDef :=
  posDef_globalSchurComplement (posDef_femLinearMatrix G n hn hinc hcI hcL)

/-- Positive definiteness of the interior block of the lumped shifted FEM operator
`femLumpedLinearMatrix G n hn cI cL` for `0 < cI`, `0 ≤ cL`, and every vertex having an incident
half-edge. -/
theorem posDef_globalInteriorBlock_femLumpedLinearMatrix [Fintype V] [Fintype BEdge]
    [DecidableEq V] [DecidableEq BEdge] (G : MetricGraph V BEdge Empty) (n : BEdge → ℕ)
    (hn : ∀ e, 1 ≤ n e) (hinc : ∀ v : V, Nonempty (G.IncidHalfEdge v))
    {cI cL : ℝ} (hcI : 0 < cI) (hcL : 0 ≤ cL) :
    (globalInteriorBlock (femLumpedLinearMatrix G n hn cI cL)).PosDef :=
  posDef_globalInteriorBlock (posDef_femLumpedLinearMatrix G n hn hinc hcI hcL)

/-- Positive definiteness of the global Schur complement of the lumped shifted FEM operator
`femLumpedLinearMatrix G n hn cI cL` for `0 < cI`, `0 ≤ cL`, and every vertex having an incident
half-edge. -/
theorem posDef_globalSchurComplement_femLumpedLinearMatrix [Fintype V] [Fintype BEdge]
    [DecidableEq V] [DecidableEq BEdge] (G : MetricGraph V BEdge Empty)
    (n : BEdge → ℕ) (hn : ∀ e, 1 ≤ n e) (hinc : ∀ v : V, Nonempty (G.IncidHalfEdge v))
    {cI cL : ℝ} (hcI : 0 < cI) (hcL : 0 ≤ cL) :
    (globalSchurComplement (femLumpedLinearMatrix G n hn cI cL)).PosDef :=
  posDef_globalSchurComplement (posDef_femLumpedLinearMatrix G n hn hinc hcI hcL)

end SymmetryAndPosDef

/-! ### 4. Edge-Wise Block-Diagonal Structure of $A_{II}$ and $A_{II}^{-1}$ -/

section EdgeBlockDiagonal

variable {V BEdge : Type*} {n : BEdge → ℕ}

private lemma consistentMassMatrix_interior_eq_zero_of_edge_ne [Fintype BEdge]
    [DecidableEq V] [DecidableEq BEdge] (G : MetricGraph V BEdge Empty) (n : BEdge → ℕ)
    (hn : ∀ e, 1 ≤ n e) {e₁ e₂ : BEdge} (he : e₁ ≠ e₂)
    (i₁ : Fin (n e₁ - 1)) (i₂ : Fin (n e₂ - 1)) :
    consistentMassMatrix G n hn (Sum.inr ⟨e₁, i₁⟩) (Sum.inr ⟨e₂, i₂⟩) = 0 := by
  rw [consistentMassMatrix_eq_sum]
  refine Finset.sum_eq_zero fun e _ ↦ Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
  by_cases h1 : edgeLocalToGlobal G n hn e j = Sum.inr ⟨e₁, i₁⟩
  · obtain ⟨rfl, _⟩ := (edgeLocalToGlobal_eq_inr_iff G).mp h1
    have h2 : edgeLocalToGlobal G n hn e l ≠ Sum.inr ⟨e₂, i₂⟩ := fun h ↦ by
      obtain ⟨h', _⟩ := (edgeLocalToGlobal_eq_inr_iff G).mp h
      exact he h'
    simp [h2]
  · simp [h1]

private lemma graphStiffnessMatrix_interior_eq_zero_of_edge_ne [Fintype BEdge]
    [DecidableEq V] [DecidableEq BEdge] (G : MetricGraph V BEdge Empty) (n : BEdge → ℕ)
    (hn : ∀ e, 1 ≤ n e) {e₁ e₂ : BEdge} (he : e₁ ≠ e₂)
    (i₁ : Fin (n e₁ - 1)) (i₂ : Fin (n e₂ - 1)) :
    graphStiffnessMatrix G n hn (Sum.inr ⟨e₁, i₁⟩) (Sum.inr ⟨e₂, i₂⟩) = 0 := by
  rw [graphStiffnessMatrix_eq_sum]
  refine Finset.sum_eq_zero fun e _ ↦ Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
  by_cases h1 : edgeLocalToGlobal G n hn e j = Sum.inr ⟨e₁, i₁⟩
  · obtain ⟨rfl, _⟩ := (edgeLocalToGlobal_eq_inr_iff G).mp h1
    have h2 : edgeLocalToGlobal G n hn e l ≠ Sum.inr ⟨e₂, i₂⟩ := fun h ↦ by
      obtain ⟨h', _⟩ := (edgeLocalToGlobal_eq_inr_iff G).mp h
      exact he h'
    simp [h2]
  · simp [h1]

/-- Interior nodes belonging to distinct edges `e₁ ≠ e₂` have zero matrix coupling in the
consistent shifted FEM operator `femLinearMatrix G n hn cI cL`. -/
theorem globalInteriorBlock_femLinearMatrix_eq_zero_of_edge_ne [Fintype BEdge]
    [DecidableEq V] [DecidableEq BEdge] (G : MetricGraph V BEdge Empty) (n : BEdge → ℕ)
    (hn : ∀ e, 1 ≤ n e) (cI cL : ℝ) {e₁ e₂ : BEdge} (he : e₁ ≠ e₂)
    (i₁ : Fin (n e₁ - 1)) (i₂ : Fin (n e₂ - 1)) :
    globalInteriorBlock (femLinearMatrix G n hn cI cL) ⟨e₁, i₁⟩ ⟨e₂, i₂⟩ = 0 := by
  rw [globalInteriorBlock_apply, femLinearMatrix_def]
  simp [consistentMassMatrix_interior_eq_zero_of_edge_ne G n hn he i₁ i₂,
    graphStiffnessMatrix_interior_eq_zero_of_edge_ne G n hn he i₁ i₂]

/-- Interior nodes belonging to distinct edges `e₁ ≠ e₂` have zero matrix coupling in the
lumped shifted FEM operator `femLumpedLinearMatrix G n hn cI cL`. -/
theorem globalInteriorBlock_femLumpedLinearMatrix_eq_zero_of_edge_ne [Fintype V] [Fintype BEdge]
    [DecidableEq V] [DecidableEq BEdge] (G : MetricGraph V BEdge Empty) (n : BEdge → ℕ)
    (hn : ∀ e, 1 ≤ n e) (cI cL : ℝ) {e₁ e₂ : BEdge} (he : e₁ ≠ e₂)
    (i₁ : Fin (n e₁ - 1)) (i₂ : Fin (n e₂ - 1)) :
    globalInteriorBlock (femLumpedLinearMatrix G n hn cI cL) ⟨e₁, i₁⟩ ⟨e₂, i₂⟩ = 0 := by
  have hne : (Sum.inr ⟨e₁, i₁⟩ : GraphMeshNode V BEdge n) ≠ Sum.inr ⟨e₂, i₂⟩ := fun h ↦
    he (congrArg Sigma.fst (Sum.inr.inj h))
  rw [globalInteriorBlock_apply, femLumpedLinearMatrix_def, lumpedMassMatrix_def]
  simp [Matrix.diagonal_apply_ne _ hne,
    graphStiffnessMatrix_interior_eq_zero_of_edge_ne G n hn he i₁ i₂]

private lemma eq_blockDiagonal'_of_off_eq_zero {ι : Type*} [DecidableEq ι] {α : ι → Type*}
    {M : Matrix (Σ e : ι, α e) (Σ e : ι, α e) ℝ}
    (hoff : ∀ e₁ e₂ i₁ i₂, e₁ ≠ e₂ → M ⟨e₁, i₁⟩ ⟨e₂, i₂⟩ = 0) :
    M = Matrix.blockDiagonal' (Matrix.blockDiag' M) := by
  ext ⟨e₁, i₁⟩ ⟨e₂, i₂⟩
  by_cases he : e₁ = e₂
  · subst he
    rw [Matrix.blockDiagonal'_apply_eq, Matrix.blockDiag'_apply]
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ he, hoff e₁ e₂ i₁ i₂ he]

/-- If `globalInteriorBlock A` is block-diagonal across edges `e : BEdge` and invertible, then
`(globalInteriorBlock A)⁻¹` decomposes into independent per-edge diagonal blocks
`Matrix.blockDiagonal' (fun e ↦ (Matrix.blockDiag' (globalInteriorBlock A) e)⁻¹)`. -/
theorem inv_globalInteriorBlock_eq_blockDiagonal' [Fintype BEdge] [DecidableEq BEdge]
    {A : Matrix (GraphMeshNode V BEdge n) (GraphMeshNode V BEdge n) ℝ}
    (hII : IsUnit (globalInteriorBlock A))
    (hoff : ∀ e₁ e₂ i₁ i₂, e₁ ≠ e₂ →
      globalInteriorBlock A ⟨e₁, i₁⟩ ⟨e₂, i₂⟩ = 0) :
    (globalInteriorBlock A)⁻¹ =
      Matrix.blockDiagonal' fun e ↦ (Matrix.blockDiag' (globalInteriorBlock A) e)⁻¹ := by
  set M := globalInteriorBlock A
  have hM_diag : M = Matrix.blockDiagonal' (Matrix.blockDiag' M) :=
    eq_blockDiagonal'_of_off_eq_zero hoff
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hII
  have hmul : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hdet
  have hblock_mul : ∀ e : BEdge, Matrix.blockDiag' M e * Matrix.blockDiag' M⁻¹ e = 1 := by
    intro e
    ext i j
    have hij := congrFun (congrFun hmul ⟨e, i⟩) ⟨e, j⟩
    rw [Matrix.mul_apply, ← Finset.univ_sigma_univ, Finset.sum_sigma,
      Finset.sum_eq_single e] at hij
    · simpa [Matrix.mul_apply, Matrix.blockDiag'_apply, Matrix.one_apply] using hij
    · intro e' _ he'
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [hoff e e' i k he'.symm, zero_mul]
    · intro he
      exact absurd (Finset.mem_univ e) he
  have hblock_det : ∀ e : BEdge, IsUnit (Matrix.blockDiag' M e).det := fun e ↦ by
    have hd := congrArg Matrix.det (hblock_mul e)
    rw [Matrix.det_mul, Matrix.det_one] at hd
    exact isUnit_iff_exists_inv.mpr ⟨(Matrix.blockDiag' M⁻¹ e).det, hd⟩
  refine Matrix.inv_eq_right_inv ?_
  calc
    M * Matrix.blockDiagonal' (fun e ↦ (Matrix.blockDiag' M e)⁻¹)
        = Matrix.blockDiagonal' (Matrix.blockDiag' M) *
            Matrix.blockDiagonal' (fun e ↦ (Matrix.blockDiag' M e)⁻¹) := by
          nth_rw 1 [hM_diag]
    _ = Matrix.blockDiagonal' (fun e ↦ Matrix.blockDiag' M e * (Matrix.blockDiag' M e)⁻¹) := by
          rw [← Matrix.blockDiagonal'_mul]
    _ = Matrix.blockDiagonal'
          (fun _ : BEdge ↦ (1 : Matrix (Fin (n _ - 1)) (Fin (n _ - 1)) ℝ)) := by
          refine congrArg Matrix.blockDiagonal' (funext fun e ↦ ?_)
          exact Matrix.mul_nonsing_inv _ (hblock_det e)
    _ = 1 := Matrix.blockDiagonal'_one

/-- Whenever `globalInteriorBlock A` has zero coupling between interior nodes on distinct edges
`e₁ ≠ e₂`, its inverse `(globalInteriorBlock A)⁻¹` is also edge-block-diagonal:
`(globalInteriorBlock A)⁻¹ ⟨e₁, i₁⟩ ⟨e₂, i₂⟩ = 0` for `e₁ ≠ e₂`. -/
theorem inv_globalInteriorBlock_eq_zero_of_edge_ne [Fintype BEdge] [DecidableEq BEdge]
    {A : Matrix (GraphMeshNode V BEdge n) (GraphMeshNode V BEdge n) ℝ}
    (hoff : ∀ e₁ e₂ i₁ i₂, e₁ ≠ e₂ →
      globalInteriorBlock A ⟨e₁, i₁⟩ ⟨e₂, i₂⟩ = 0)
    {e₁ e₂ : BEdge} (he : e₁ ≠ e₂) (i₁ : Fin (n e₁ - 1)) (i₂ : Fin (n e₂ - 1)) :
    (globalInteriorBlock A)⁻¹ ⟨e₁, i₁⟩ ⟨e₂, i₂⟩ = 0 := by
  by_cases hdet : IsUnit (globalInteriorBlock A).det
  · rw [inv_globalInteriorBlock_eq_blockDiagonal'
        ((Matrix.isUnit_iff_isUnit_det (globalInteriorBlock A)).mpr hdet) hoff,
      Matrix.blockDiagonal'_apply_ne _ _ _ he]
  · rw [Matrix.nonsing_inv_apply_not_isUnit _ hdet, Matrix.zero_apply]

/-- Inverse interior block of `femLinearMatrix G n hn cI cL` is block-diagonal across edges. -/
theorem inv_globalInteriorBlock_femLinearMatrix_eq_zero_of_edge_ne [Fintype BEdge]
    [DecidableEq V] [DecidableEq BEdge] (G : MetricGraph V BEdge Empty) (n : BEdge → ℕ)
    (hn : ∀ e, 1 ≤ n e) (cI cL : ℝ) {e₁ e₂ : BEdge} (he : e₁ ≠ e₂)
    (i₁ : Fin (n e₁ - 1)) (i₂ : Fin (n e₂ - 1)) :
    (globalInteriorBlock (femLinearMatrix G n hn cI cL))⁻¹ ⟨e₁, i₁⟩ ⟨e₂, i₂⟩ = 0 :=
  inv_globalInteriorBlock_eq_zero_of_edge_ne
    (fun _ _ _ _ hne ↦
      globalInteriorBlock_femLinearMatrix_eq_zero_of_edge_ne G n hn cI cL hne _ _)
    he i₁ i₂

/-- Inverse interior block of `femLumpedLinearMatrix G n hn cI cL` is block-diagonal across
edges. -/
theorem inv_globalInteriorBlock_femLumpedLinearMatrix_eq_zero_of_edge_ne
    [Fintype V] [Fintype BEdge] [DecidableEq V] [DecidableEq BEdge]
    (G : MetricGraph V BEdge Empty) (n : BEdge → ℕ)
    (hn : ∀ e, 1 ≤ n e) (cI cL : ℝ) {e₁ e₂ : BEdge} (he : e₁ ≠ e₂)
    (i₁ : Fin (n e₁ - 1)) (i₂ : Fin (n e₂ - 1)) :
    (globalInteriorBlock (femLumpedLinearMatrix G n hn cI cL))⁻¹ ⟨e₁, i₁⟩ ⟨e₂, i₂⟩ = 0 :=
  inv_globalInteriorBlock_eq_zero_of_edge_ne
    (fun _ _ _ _ hne ↦
      globalInteriorBlock_femLumpedLinearMatrix_eq_zero_of_edge_ne G n hn cI cL hne _ _)
    he i₁ i₂

end EdgeBlockDiagonal

/-! ### 5. Exact Block Schur Complement Elimination Equivalence -/

section SchurElimination

variable {V BEdge : Type*} {n : BEdge → ℕ} [Fintype V] [Fintype BEdge] [DecidableEq BEdge]

/-- Exact block Schur complement elimination equivalence for any linear system `A *ᵥ u = W` whose
interior block `globalInteriorBlock A` is invertible. -/
theorem globalSchur_solve_iff_of_isUnit
    {A : Matrix (GraphMeshNode V BEdge n) (GraphMeshNode V BEdge n) ℝ}
    (hII : IsUnit (globalInteriorBlock A))
    (u W : GraphMeshNode V BEdge n → ℝ) :
    A *ᵥ u = W ↔
      globalSchurComplement A *ᵥ globalBoundaryVec u = globalCondensedRhs A W ∧
        globalInteriorVec u =
          (globalInteriorBlock A)⁻¹ *ᵥ
            (globalInteriorVec W - globalInteriorBoundaryBlock A *ᵥ globalBoundaryVec u) := by
  have hdet : IsUnit (globalInteriorBlock A).det :=
    (Matrix.isUnit_iff_isUnit_det (globalInteriorBlock A)).mp hII
  have hmul_inv : globalInteriorBlock A * (globalInteriorBlock A)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ hdet
  have hinv_mul : (globalInteriorBlock A)⁻¹ * globalInteriorBlock A = 1 :=
    Matrix.nonsing_inv_mul _ hdet
  have hsplit : A *ᵥ u = W ↔
      globalBoundaryVec (A *ᵥ u) = globalBoundaryVec W ∧
        globalInteriorVec (A *ᵥ u) = globalInteriorVec W := by
    constructor
    · intro h; subst h; exact ⟨rfl, rfl⟩
    · rintro ⟨hΓ, hI⟩
      ext (v | i)
      · exact congrFun hΓ v
      · exact congrFun hI i
  rw [hsplit, globalBoundaryVec_mulVec, globalInteriorVec_mulVec]
  have hI_iff : globalInteriorBoundaryBlock A *ᵥ globalBoundaryVec u +
      globalInteriorBlock A *ᵥ globalInteriorVec u = globalInteriorVec W ↔
      globalInteriorVec u =
        (globalInteriorBlock A)⁻¹ *ᵥ
          (globalInteriorVec W - globalInteriorBoundaryBlock A *ᵥ globalBoundaryVec u) := by
    constructor
    · intro h
      have hsub : globalInteriorBlock A *ᵥ globalInteriorVec u =
          globalInteriorVec W - globalInteriorBoundaryBlock A *ᵥ globalBoundaryVec u :=
        eq_sub_of_add_eq' h
      calc
        globalInteriorVec u = 1 *ᵥ globalInteriorVec u := (Matrix.one_mulVec _).symm
        _ = ((globalInteriorBlock A)⁻¹ * globalInteriorBlock A) *ᵥ globalInteriorVec u := by
              rw [hinv_mul]
        _ = (globalInteriorBlock A)⁻¹ *ᵥ (globalInteriorBlock A *ᵥ globalInteriorVec u) := by
              rw [Matrix.mulVec_mulVec]
        _ = (globalInteriorBlock A)⁻¹ *ᵥ
              (globalInteriorVec W - globalInteriorBoundaryBlock A *ᵥ globalBoundaryVec u) := by
              rw [hsub]
    · intro h
      rw [h, Matrix.mulVec_mulVec, hmul_inv, Matrix.one_mulVec, add_sub_cancel]
  constructor
  · rintro ⟨hΓ, hI⟩
    have hI' := hI_iff.mp hI
    refine ⟨?_, hI'⟩
    rw [hI', Matrix.mulVec_mulVec, Matrix.mulVec_sub, Matrix.mulVec_mulVec] at hΓ
    rw [globalSchurComplement_def, globalCondensedRhs_def, Matrix.sub_mulVec]
    ext v
    have hv := congrFun hΓ v
    dsimp at hv ⊢
    linarith
  · rintro ⟨hS, hI'⟩
    have hI := hI_iff.mpr hI'
    refine ⟨?_, hI⟩
    rw [hI', Matrix.mulVec_mulVec, Matrix.mulVec_sub, Matrix.mulVec_mulVec]
    rw [globalSchurComplement_def, globalCondensedRhs_def, Matrix.sub_mulVec] at hS
    ext v
    have hv := congrFun hS v
    dsimp at hv ⊢
    linarith

/-- Exact block Schur complement elimination equivalence (Eq. (8)) for a
positive-definite global FEM system matrix `A.PosDef`. -/
theorem globalSchur_solve_iff
    {A : Matrix (GraphMeshNode V BEdge n) (GraphMeshNode V BEdge n) ℝ}
    (hA : A.PosDef) (u W : GraphMeshNode V BEdge n → ℝ) :
    A *ᵥ u = W ↔
      globalSchurComplement A *ᵥ globalBoundaryVec u = globalCondensedRhs A W ∧
        globalInteriorVec u =
          (globalInteriorBlock A)⁻¹ *ᵥ
            (globalInteriorVec W - globalInteriorBoundaryBlock A *ᵥ globalBoundaryVec u) :=
  globalSchur_solve_iff_of_isUnit (posDef_globalInteriorBlock hA).isUnit u W

/-- Explicit boundary interface component `(A⁻¹ *ᵥ W) (Sum.inl v)` of the block system solution
(Eq. (6)) in terms of the global Schur complement inverse (Eq. (8)). -/
theorem inv_mulVec_inl [DecidableEq V]
    {A : Matrix (GraphMeshNode V BEdge n) (GraphMeshNode V BEdge n) ℝ}
    (hA : A.PosDef) (W : GraphMeshNode V BEdge n → ℝ) (v : V) :
    (A⁻¹ *ᵥ W) (Sum.inl v) =
      ((globalSchurComplement A)⁻¹ *ᵥ globalCondensedRhs A W) v := by
  have hsolve : A *ᵥ (A⁻¹ *ᵥ W) = W := by
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit),
      Matrix.one_mulVec]
  have hS_eq := ((globalSchur_solve_iff hA (A⁻¹ *ᵥ W) W).mp hsolve).1
  have hS_unit : IsUnit (globalSchurComplement A) := (posDef_globalSchurComplement hA).isUnit
  have hS_det : IsUnit (globalSchurComplement A).det :=
    (Matrix.isUnit_iff_isUnit_det (globalSchurComplement A)).mp hS_unit
  have hΓ : globalBoundaryVec (A⁻¹ *ᵥ W) =
      (globalSchurComplement A)⁻¹ *ᵥ globalCondensedRhs A W := by
    calc
      globalBoundaryVec (A⁻¹ *ᵥ W)
          = 1 *ᵥ globalBoundaryVec (A⁻¹ *ᵥ W) := (Matrix.one_mulVec _).symm
      _ = ((globalSchurComplement A)⁻¹ * globalSchurComplement A) *ᵥ
            globalBoundaryVec (A⁻¹ *ᵥ W) := by
            rw [Matrix.nonsing_inv_mul _ hS_det]
      _ = (globalSchurComplement A)⁻¹ *ᵥ
            (globalSchurComplement A *ᵥ globalBoundaryVec (A⁻¹ *ᵥ W)) := by
            rw [Matrix.mulVec_mulVec]
      _ = (globalSchurComplement A)⁻¹ *ᵥ globalCondensedRhs A W := by
            rw [hS_eq]
  exact congrFun hΓ v

/-- Explicit interior edge-node component `(A⁻¹ *ᵥ W) (Sum.inr ⟨e, i⟩)` of the block system
solution (Eq. (6)) obtained by back-substitution into the interior block solve. -/
theorem inv_mulVec_inr [DecidableEq V]
    {A : Matrix (GraphMeshNode V BEdge n) (GraphMeshNode V BEdge n) ℝ}
    (hA : A.PosDef) (W : GraphMeshNode V BEdge n → ℝ) (e : BEdge) (i : Fin (n e - 1)) :
    (A⁻¹ *ᵥ W) (Sum.inr ⟨e, i⟩) =
      ((globalInteriorBlock A)⁻¹ *ᵥ
        (globalInteriorVec W -
          globalInteriorBoundaryBlock A *ᵥ
            ((globalSchurComplement A)⁻¹ *ᵥ globalCondensedRhs A W))) ⟨e, i⟩ := by
  have hsolve : A *ᵥ (A⁻¹ *ᵥ W) = W := by
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit),
      Matrix.one_mulVec]
  have hI_eq := ((globalSchur_solve_iff hA (A⁻¹ *ᵥ W) W).mp hsolve).2
  have hΓ : globalBoundaryVec (A⁻¹ *ᵥ W) =
      (globalSchurComplement A)⁻¹ *ᵥ globalCondensedRhs A W := by
    ext v
    exact inv_mulVec_inl hA W v
  rw [hΓ] at hI_eq
  exact congrFun hI_eq ⟨e, i⟩

end SchurElimination

end Papers.arxiv_2605_02670.DomainDecomposition
