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

public import Papers.arxiv_2605_02670.DomainDecomposition.SchurComplement
public import Papers.arxiv_2605_02670.DomainDecomposition.ThomasAlgorithm
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.ConjugateGradient
import Mathlib.Analysis.Matrix.Order

/-!
# Matrix-Free Dirichlet Step, Neumann–Neumann Preconditioner, and PCG Solver

Formalization of Section 3.3 (`\eqref{eq:local_reduced_schur}`, lines 329–338) and Section 3.4
(`\eqref{eq:goal_func_1}`–`\eqref{eq:induced_displacements}`, lines 339–397) of
`arXiv:2605.02670` (*Efficient generation of Gaussian random fields on metric graphs via domain
decomposition and mass matrix lumping*):

1. **Local-to-global boundary restriction and scatter-add operators**: `edgeBoundaryRestrict`,
   `edgeBoundaryScatter`, `edgeBoundaryMatrixScatter`, and the action identity
   `edgeBoundaryMatrixScatter_mulVec`.
2. **Local condensed right-hand side and global assembly**: `edgeCondensedRhs`
   ($g_\Gamma^{(l, e)} = W_\Gamma^{(l, e)} - A_{\Gamma I}^{(l, e)} w^{(l, e)}$), two-entry sparse
   formulas `edgeCondensedRhs_zero` and `edgeCondensedRhs_one`, and global assembly identities
   `globalCondensedRhs_consistent_eq_sum`, `globalCondensedRhs_lumped_eq_sum`,
   `globalSchurComplement_consistent_eq_sum`, and `globalSchurComplement_lumped_eq_sum`.
3. **Matrix-free Dirichlet step**: direct gradient `schurObjectiveGradDirect` ($\nabla J_1$),
   local matrix-free Schur action `edgeDirichletLocalAction` (`\eqref{eq:matrix_free_local}`),
   matrix-free gradient `schurObjectiveGradMatrixFree` ($\nabla J_2$, `\eqref{eq:goalfunction}`),
   `edgeDirichletLocalAction_eq_edgeSchurComplement_mulVec`, and exact gradient equivalence
   `schurObjectiveGradMatrixFree_consistent_eq_direct` and
   `schurObjectiveGradMatrixFree_lumped_eq_direct`.
4. **Neumann step and Neumann–Neumann preconditioner**: half-edge vertex degree
   `vertexHalfEdgeDegree`, diagonal degree matrix `vertexDegreeMatrix`, degree-scaled residual
   `edgeNeumannScaledResidual` (`\eqref{eq:distribute_dv}`), Neumann boundary displacement
   `edgeNeumannBoundaryDisp` (`\eqref{eq:neumann_block}`–`\eqref{eq:neumann_block_tridiag}`),
   averaged displacement `neumannNeumannStep` (`\eqref{eq:induced_displacements}`),
   preconditioner inverse `neumannNeumannPreconditionerInv`, equivalence
   `neumannNeumannStep_consistent_eq_mulVec` / `neumannNeumannStep_lumped_eq_mulVec`, and
   positive definiteness `posDef_neumannNeumannPreconditionerInv_consistent` /
   `posDef_neumannNeumannPreconditionerInv_lumped`.
5. **Symmetric split-preconditioned Schur system and PCG convergence**:
   `preconditionedSchurMatrix`, `posDef_preconditionedSchurMatrix`, finite termination
   `preconditionedSchur_cgIterate_eq_inv_mulVec_of_card_le`, and Chebyshev / condition-number
   bounds via `Matrix.energyNorm_cgIterate_sub_le_chebyshev` and
   `Matrix.energyNorm_cgIterate_sub_le_l2CondNumber`.

## Main declarations

* Boundary restriction/scatter: `DomainDecomposition.edgeBoundaryRestrict`,
  `DomainDecomposition.edgeBoundaryScatter`, `DomainDecomposition.edgeBoundaryMatrixScatter`,
  `DomainDecomposition.edgeBoundaryMatrixScatter_mulVec`.
* Condensed RHS & Schur assembly: `DomainDecomposition.edgeCondensedRhs`,
  `DomainDecomposition.edgeCondensedRhs_zero`, `DomainDecomposition.edgeCondensedRhs_one`,
  `DomainDecomposition.globalCondensedRhs_consistent_eq_sum`,
  `DomainDecomposition.globalCondensedRhs_lumped_eq_sum`,
  `DomainDecomposition.globalSchurComplement_consistent_eq_sum`,
  `DomainDecomposition.globalSchurComplement_lumped_eq_sum`.
* Matrix-free Dirichlet step: `DomainDecomposition.schurObjectiveGradDirect`,
  `DomainDecomposition.edgeDirichletLocalAction`,
  `DomainDecomposition.schurObjectiveGradMatrixFree`,
  `DomainDecomposition.edgeDirichletLocalAction_eq_edgeSchurComplement_mulVec`,
  `DomainDecomposition.schurObjectiveGradMatrixFree_consistent_eq_direct`,
  `DomainDecomposition.schurObjectiveGradMatrixFree_lumped_eq_direct`.
* Neumann step & preconditioner: `DomainDecomposition.vertexHalfEdgeDegree`,
  `DomainDecomposition.vertexDegreeMatrix`, `DomainDecomposition.posDef_vertexDegreeMatrix`,
  `DomainDecomposition.inv_vertexDegreeMatrix`, `DomainDecomposition.edgeNeumannScaledResidual`,
  `DomainDecomposition.edgeNeumannBoundaryDisp`, `DomainDecomposition.neumannNeumannStep`,
  `DomainDecomposition.neumannNeumannPreconditionerInv`,
  `DomainDecomposition.neumannNeumannStep_consistent_eq_mulVec`,
  `DomainDecomposition.neumannNeumannStep_lumped_eq_mulVec`,
  `DomainDecomposition.posDef_neumannNeumannPreconditionerInv_consistent`,
  `DomainDecomposition.posDef_neumannNeumannPreconditionerInv_lumped`.
* Preconditioned Schur CG: `DomainDecomposition.preconditionedSchurMatrix`,
  `DomainDecomposition.posDef_preconditionedSchurMatrix`,
  `DomainDecomposition.preconditionedSchurCgIterate`,
  `DomainDecomposition.preconditionedSchur_cgIterate_eq_inv_mulVec_of_card_le`,
  `DomainDecomposition.energyNorm_preconditionedSchurCgIterate_sub_le_chebyshev`,
  `DomainDecomposition.energyNorm_preconditionedSchurCgIterate_sub_le_l2CondNumber`.

## Source correspondence

* `main.tex`:
  * Section 3.3 (`\label{eq:local_reduced_schur}`, lines 329–338),
  * Section 3.4 (`\label{eq:goal_func_1}`–`\label{eq:induced_displacements}`, lines 339–397).
-/

public section

noncomputable section

namespace Papers.arxiv_2605_02670.DomainDecomposition

open Papers.arxiv_2605_02670.FEM MetricGraph Matrix
open scoped Matrix InnerProductSpace MatrixOrder

/-! ### 1. Local-to-Global Boundary Restriction and Scatter-Add Operators -/

section BoundaryOperators

variable {V BEdge : Type*} (G : MetricGraph V BEdge Empty)

/-- Local-to-global vertex boundary restriction $\mathscr{C}_e(u) \in \mathbb{R}^2$ extracting
the values `(u (G.src e), u (G.tgt e))` at the two endpoints of edge `e`. -/
@[expose] def edgeBoundaryRestrict (e : BEdge) (u : V → ℝ) : Fin 2 → ℝ :=
  fun b ↦ if b = 0 then u (G.src e) else u (G.tgt e)

/-- Definitional unfolding of `edgeBoundaryRestrict`. -/
theorem edgeBoundaryRestrict_def (e : BEdge) (u : V → ℝ) :
    edgeBoundaryRestrict G e u = fun b ↦ if b = 0 then u (G.src e) else u (G.tgt e) := rfl

/-- Entrywise evaluation of `edgeBoundaryRestrict`. -/
@[simp] theorem edgeBoundaryRestrict_apply (e : BEdge) (u : V → ℝ) (b : Fin 2) :
    edgeBoundaryRestrict G e u b = if b = 0 then u (G.src e) else u (G.tgt e) := rfl

/-- Left endpoint value `edgeBoundaryRestrict G e u 0 = u (G.src e)`. -/
theorem edgeBoundaryRestrict_zero (e : BEdge) (u : V → ℝ) :
    edgeBoundaryRestrict G e u 0 = u (G.src e) := rfl

/-- Right endpoint value `edgeBoundaryRestrict G e u 1 = u (G.tgt e)`. -/
theorem edgeBoundaryRestrict_one (e : BEdge) (u : V → ℝ) :
    edgeBoundaryRestrict G e u 1 = u (G.tgt e) := rfl

/-- Vector scatter-add operator $\mathscr{S}_e : \mathbb{R}^2 \to \mathbb{R}^{|V|}$ (line 337)
routing a two-component edge boundary vector `y` to `G.src e` and `G.tgt e` with zero fill-in. -/
@[expose] def edgeBoundaryScatter [DecidableEq V] (e : BEdge) (y : Fin 2 → ℝ) : V → ℝ :=
  fun v ↦ (if G.src e = v then y 0 else 0) + (if G.tgt e = v then y 1 else 0)

/-- Definitional unfolding of `edgeBoundaryScatter`. -/
theorem edgeBoundaryScatter_def [DecidableEq V] (e : BEdge) (y : Fin 2 → ℝ) :
    edgeBoundaryScatter G e y =
      fun v ↦ (if G.src e = v then y 0 else 0) + (if G.tgt e = v then y 1 else 0) := rfl

/-- Entrywise evaluation of `edgeBoundaryScatter`. -/
@[simp] theorem edgeBoundaryScatter_apply [DecidableEq V] (e : BEdge) (y : Fin 2 → ℝ) (v : V) :
    edgeBoundaryScatter G e y v =
      (if G.src e = v then y 0 else 0) + (if G.tgt e = v then y 1 else 0) := rfl

private lemma edgeBoundaryScatter_eq_sum [DecidableEq V] (e : BEdge) (y : Fin 2 → ℝ) (v : V) :
    edgeBoundaryScatter G e y v =
      ∑ b : Fin 2, (if (if b = 0 then G.src e else G.tgt e) = v then 1 else 0) * y b := by
  rw [Fin.sum_univ_two]
  simp [edgeBoundaryScatter_apply]

/-- Matrix scatter-add operator $\mathscr{S}_e : \mathbb{R}^{2 \times 2} \to
\mathbb{R}^{|V| \times |V|}$ (`\eqref{eq:goal_func_1}`) embedding a local `2 × 2` boundary matrix
into the global topological vertex space `V` with zero fill-in. -/
@[expose] def edgeBoundaryMatrixScatter [DecidableEq V] (e : BEdge) (B : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix V V ℝ :=
  fun v w ↦ ∑ b : Fin 2, ∑ c : Fin 2,
    (if (if b = 0 then G.src e else G.tgt e) = v then 1 else 0) *
      (if (if c = 0 then G.src e else G.tgt e) = w then 1 else 0) * B b c

/-- Definitional unfolding of `edgeBoundaryMatrixScatter`. -/
theorem edgeBoundaryMatrixScatter_def [DecidableEq V] (e : BEdge)
    (B : Matrix (Fin 2) (Fin 2) ℝ) :
    edgeBoundaryMatrixScatter G e B = fun v w ↦ ∑ b : Fin 2, ∑ c : Fin 2,
      (if (if b = 0 then G.src e else G.tgt e) = v then 1 else 0) *
        (if (if c = 0 then G.src e else G.tgt e) = w then 1 else 0) * B b c := rfl

/-- Entrywise formula for `edgeBoundaryMatrixScatter`. -/
@[simp] theorem edgeBoundaryMatrixScatter_apply [DecidableEq V] (e : BEdge)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (v w : V) :
    edgeBoundaryMatrixScatter G e B v w = ∑ b : Fin 2, ∑ c : Fin 2,
      (if (if b = 0 then G.src e else G.tgt e) = v then 1 else 0) *
        (if (if c = 0 then G.src e else G.tgt e) = w then 1 else 0) * B b c := rfl

/-- Fundamental scatter-restrict action identity
$\mathscr{S}_e(B) u = \mathscr{S}_e(B \, \mathscr{C}_e(u))$ (`\eqref{eq:goal_func_1}`). -/
theorem edgeBoundaryMatrixScatter_mulVec [Fintype V] [DecidableEq V] (e : BEdge)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (u : V → ℝ) :
    edgeBoundaryMatrixScatter G e B *ᵥ u =
      edgeBoundaryScatter G e (B *ᵥ edgeBoundaryRestrict G e u) := by
  ext v
  rw [Matrix.mulVec, dotProduct, edgeBoundaryScatter_eq_sum]
  simp_rw [edgeBoundaryMatrixScatter_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_comm, Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hw : (∑ w : V,
      (if (if b = 0 then G.src e else G.tgt e) = v then (1 : ℝ) else 0) *
        (if (if c = 0 then G.src e else G.tgt e) = w then 1 else 0) * B b c * u w) =
      (if (if b = 0 then G.src e else G.tgt e) = v then 1 else 0) * B b c *
        ∑ w : V, if (if c = 0 then G.src e else G.tgt e) = w then u w else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    split_ifs <;> ring
  rw [hw, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _), edgeBoundaryRestrict_apply,
    apply_ite u]
  ring

private lemma isSymm_edgeBoundaryMatrixScatter [DecidableEq V] (e : BEdge)
    {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : B.IsSymm) :
    (edgeBoundaryMatrixScatter G e B).IsSymm := by
  ext v w
  simp only [Matrix.transpose_apply, edgeBoundaryMatrixScatter_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  rw [hB.apply b c]
  ring

private lemma dotProduct_mulVec_edgeBoundaryMatrixScatter [Fintype V] [DecidableEq V] (e : BEdge)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (x : V → ℝ) :
    x ⬝ᵥ (edgeBoundaryMatrixScatter G e B *ᵥ x) =
      edgeBoundaryRestrict G e x ⬝ᵥ (B *ᵥ edgeBoundaryRestrict G e x) := by
  rw [edgeBoundaryMatrixScatter_mulVec, dotProduct, dotProduct]
  simp_rw [edgeBoundaryScatter_eq_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hv : (∑ v : V, x v *
      ((if (if b = 0 then G.src e else G.tgt e) = v then (1 : ℝ) else 0) *
        (B *ᵥ edgeBoundaryRestrict G e x) b)) =
      (∑ v : V, if (if b = 0 then G.src e else G.tgt e) = v then x v else 0) *
        (B *ᵥ edgeBoundaryRestrict G e x) b := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    split_ifs <;> ring
  rw [hv, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _), edgeBoundaryRestrict_apply,
    apply_ite x]

end BoundaryOperators

/-! ### 2. Local Condensed Right-Hand Side and Global Assembly -/

section LocalCondensedAndAssembly

/-- Local condensed boundary right-hand side
$g_\Gamma^{(l, e)} = W_\Gamma^{(l, e)} - A_{\Gamma I}^{(l, e)} w^{(l, e)}$
(`\eqref{eq:local_reduced_schur}`, lines 331–335), where $w^{(l, e)}$ solves
$A_{II}^{(l, e)} w^{(l, e)} = W_I^{(l, e)}$ via `thomasSolve`. -/
@[expose] def edgeCondensedRhs {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (wI : Fin (m - 1) → ℝ) (wΓ : Fin 2 → ℝ) : Fin 2 → ℝ :=
  wΓ - edgeBoundaryInteriorBlock A *ᵥ
    thomasSolve (edgeInteriorDiag A) (edgeInteriorLower A) (edgeInteriorUpper A) wI

/-- Definitional unfolding of `edgeCondensedRhs`. -/
theorem edgeCondensedRhs_def {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (wI : Fin (m - 1) → ℝ) (wΓ : Fin 2 → ℝ) :
    edgeCondensedRhs A wI wΓ = wΓ - edgeBoundaryInteriorBlock A *ᵥ
      thomasSolve (edgeInteriorDiag A) (edgeInteriorLower A) (edgeInteriorUpper A) wI := rfl

/-- Entrywise evaluation of `edgeCondensedRhs`. -/
@[simp] theorem edgeCondensedRhs_apply {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (wI : Fin (m - 1) → ℝ) (wΓ : Fin 2 → ℝ) (b : Fin 2) :
    edgeCondensedRhs A wI wΓ b = wΓ b - (edgeBoundaryInteriorBlock A *ᵥ
      thomasSolve (edgeInteriorDiag A) (edgeInteriorLower A) (edgeInteriorUpper A) wI) b := rfl

/-- First component of `edgeCondensedRhs` (line 333):
$g_{\Gamma, 1}^{(l,e)} = W_{\Gamma, 1}^{(l,e)} - (A_{\Gamma I}^{(l,e)})_{1,1} w_1^{(l,e)}$ for
`edgeLocalOperator G n e cI cL` when `2 ≤ n e`. -/
theorem edgeCondensedRhs_zero {V BEdge : Type*} (G : MetricGraph V BEdge Empty)
    (n : BEdge → ℕ) {e : BEdge} (hn : 2 ≤ n e) (cI cL : ℝ)
    (wI : Fin (n e - 1) → ℝ) (wΓ : Fin 2 → ℝ) :
    edgeCondensedRhs (edgeLocalOperator G n e cI cL) wI wΓ 0 =
      wΓ 0 - edgeBoundaryInteriorBlock (edgeLocalOperator G n e cI cL) 0 ⟨0, by omega⟩ *
        thomasSolve (edgeInteriorDiag (edgeLocalOperator G n e cI cL))
          (edgeInteriorLower (edgeLocalOperator G n e cI cL))
          (edgeInteriorUpper (edgeLocalOperator G n e cI cL)) wI ⟨0, by omega⟩ := by
  rw [edgeCondensedRhs_apply, Matrix.mulVec, dotProduct]
  congr 1
  refine Finset.sum_eq_single (⟨0, by omega⟩ : Fin (n e - 1))
    (fun i _ hi ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)
  have hi0 : i.1 ≠ 0 := fun h0 ↦ hi (Fin.ext h0)
  rw [edgeBoundaryInteriorBlock_edgeLocalOperator_eq_zero G n e cI cL 0 i (by simp [hi0]), zero_mul]

/-- Second component of `edgeCondensedRhs` (line 334):
$g_{\Gamma, 2}^{(l,e)} = W_{\Gamma, 2}^{(l,e)} - (A_{\Gamma I}^{(l,e)})_{2,N_e-2} w_{N_e-2}^{(l,e)}$
for `edgeLocalOperator G n e cI cL` when `2 ≤ n e`. -/
theorem edgeCondensedRhs_one {V BEdge : Type*} (G : MetricGraph V BEdge Empty)
    (n : BEdge → ℕ) {e : BEdge} (hn : 2 ≤ n e) (cI cL : ℝ)
    (wI : Fin (n e - 1) → ℝ) (wΓ : Fin 2 → ℝ) :
    edgeCondensedRhs (edgeLocalOperator G n e cI cL) wI wΓ 1 =
      wΓ 1 - edgeBoundaryInteriorBlock (edgeLocalOperator G n e cI cL) 1 ⟨n e - 2, by omega⟩ *
        thomasSolve (edgeInteriorDiag (edgeLocalOperator G n e cI cL))
          (edgeInteriorLower (edgeLocalOperator G n e cI cL))
          (edgeInteriorUpper (edgeLocalOperator G n e cI cL)) wI ⟨n e - 2, by omega⟩ := by
  rw [edgeCondensedRhs_apply, Matrix.mulVec, dotProduct]
  congr 1
  refine Finset.sum_eq_single (⟨n e - 2, by omega⟩ : Fin (n e - 1))
    (fun i _ hi ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)
  have hil : i.1 + 2 ≠ n e := fun h ↦ hi (Fin.ext (by dsimp; omega))
  rw [edgeBoundaryInteriorBlock_edgeLocalOperator_eq_zero G n e cI cL 1 i (by simp [hil]), zero_mul]

private lemma thomasSolve_edgeInteriorBlock_lumped_eq_inv_mulVec {V BEdge : Type*}
    (G : MetricGraph V BEdge Empty) (n : BEdge → ℕ) {e : BEdge} (hn : 1 ≤ n e)
    {cI cL : ℝ} (hcI : 0 < cI) (hcL : 0 ≤ cL) (b : Fin (n e - 1) → ℝ) :
    thomasSolve (edgeInteriorDiag (edgeLumpedLocalOperator G n e cI cL))
        (edgeInteriorLower (edgeLumpedLocalOperator G n e cI cL))
        (edgeInteriorUpper (edgeLumpedLocalOperator G n e cI cL)) b =
      (edgeInteriorBlock (edgeLumpedLocalOperator G n e cI cL))⁻¹ *ᵥ b := by
  have hh : 0 < localMeshStep G n e := localMeshStep_pos G hn
  have hX : 0 < cI * localMeshStep G n e := mul_pos hcI hh
  have hY : 0 ≤ cL * (1 / localMeshStep G n e) := mul_nonneg hcL (one_div_nonneg.mpr hh.le)
  have hd : ∀ i : Fin (n e - 1),
      edgeInteriorDiag (edgeLumpedLocalOperator G n e cI cL) i =
        cI * localMeshStep G n e + cL * (2 / localMeshStep G n e) := fun i ↦ by
    have h2 : (⟨i.1 + 1, by omega⟩ : Fin (n e + 1)).1 ≠ n e := by have := i.isLt; dsimp; omega
    rw [← tridiagMatrix_apply_self (edgeInteriorDiag _) (edgeInteriorLower _)
      (edgeInteriorUpper _), ← edgeInteriorBlock_edgeLumpedLocalOperator_eq_tridiagMatrix]
    simp [edgeLumpedLocalOperator_apply, edgeLumpedMassMatrix_apply_self G n hn,
      edgeStiffnessEntry_def, h2]
  have hoff : ∀ k : Fin (n e - 1 - 1),
      edgeInteriorLower (edgeLumpedLocalOperator G n e cI cL) k =
        -(cL * (1 / localMeshStep G n e)) ∧
      edgeInteriorUpper (edgeLumpedLocalOperator G n e cI cL) k =
        -(cL * (1 / localMeshStep G n e)) := fun k ↦ by
    have hne : (⟨(⟨k.1 + 1, by omega⟩ : Fin (n e - 1)).1 + 1, by omega⟩ : Fin (n e + 1)) ≠
        ⟨(⟨k.1, by omega⟩ : Fin (n e - 1)).1 + 1, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    refine ⟨?_, ?_⟩
    · rw [← tridiagMatrix_apply_subdiag (edgeInteriorDiag _) (edgeInteriorLower _)
        (edgeInteriorUpper _), ← edgeInteriorBlock_edgeLumpedLocalOperator_eq_tridiagMatrix]
      simp [edgeLumpedLocalOperator_apply, edgeStiffnessEntry_def, hne, one_div]
    · rw [← tridiagMatrix_apply_supdiag (edgeInteriorDiag _) (edgeInteriorLower _)
        (edgeInteriorUpper _), ← edgeInteriorBlock_edgeLumpedLocalOperator_eq_tridiagMatrix]
      simp [edgeLumpedLocalOperator_apply, edgeStiffnessEntry_def, hne.symm, one_div]
  have h2Y : cI * localMeshStep G n e + cL * (2 / localMeshStep G n e) =
      cI * localMeshStep G n e + 2 * (cL * (1 / localMeshStep G n e)) := by ring
  have hpiv := (pos_thomasDiagPivot_of_strictDiagDom (m := n e - 1)
    (d := edgeInteriorDiag (edgeLumpedLocalOperator G n e cI cL))
    (d_lo := edgeInteriorLower (edgeLumpedLocalOperator G n e cI cL))
    (d_up := edgeInteriorUpper (edgeLumpedLocalOperator G n e cI cL))
    (fun _ ↦ by rw [hd]; linarith)
    (fun _ ↦ by rw [hd, (hoff _).2, abs_neg, abs_of_nonneg hY]; linarith)
    (fun k hk ↦ by rw [hd, (hoff _).1, (hoff _).2, abs_neg, abs_of_nonneg hY]; linarith)
    (fun _ ↦ by rw [hd, (hoff _).1, abs_neg, abs_of_nonneg hY]; linarith)).2
  rw [edgeInteriorBlock_edgeLumpedLocalOperator_eq_tridiagMatrix]
  exact thomasSolve_eq_inv_mulVec (fun i ↦ (hpiv i).ne') b

private lemma femLinearMatrix_apply_eq_sum {V BEdge : Type*} [Fintype BEdge]
    [DecidableEq V] [DecidableEq BEdge] (G : MetricGraph V BEdge Empty) (n : BEdge → ℕ)
    (hn : ∀ e, 1 ≤ n e) (cI cL : ℝ) (a b : GraphMeshNode V BEdge n) :
    femLinearMatrix G n hn cI cL a b =
      ∑ e : BEdge, ∑ j : Fin (n e + 1), ∑ l : Fin (n e + 1),
        (if edgeLocalToGlobal G n hn e j = a then (1 : ℝ) else 0) *
          (if edgeLocalToGlobal G n hn e l = b then 1 else 0) *
          edgeLocalOperator G n e cI cL j l := by
  rw [femLinearMatrix_def, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
    smul_eq_mul, smul_eq_mul, consistentMassMatrix_eq_sum, graphStiffnessMatrix_eq_sum,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [edgeLocalOperator_apply]; ring

private lemma femLumpedLinearMatrix_apply_eq_sum {V BEdge : Type*} [Fintype V] [Fintype BEdge]
    [DecidableEq V] [DecidableEq BEdge] (G : MetricGraph V BEdge Empty) (n : BEdge → ℕ)
    (hn : ∀ e, 1 ≤ n e) (cI cL : ℝ) (a b : GraphMeshNode V BEdge n) :
    femLumpedLinearMatrix G n hn cI cL a b =
      ∑ e : BEdge, ∑ j : Fin (n e + 1), ∑ l : Fin (n e + 1),
        (if edgeLocalToGlobal G n hn e j = a then (1 : ℝ) else 0) *
          (if edgeLocalToGlobal G n hn e l = b then 1 else 0) *
          edgeLumpedLocalOperator G n e cI cL j l := by
  have hmass : lumpedMassMatrix G n hn a b =
      ∑ e : BEdge, ∑ j : Fin (n e + 1), ∑ l : Fin (n e + 1),
        (if edgeLocalToGlobal G n hn e j = a then (1 : ℝ) else 0) *
          (if edgeLocalToGlobal G n hn e l = b then 1 else 0) *
          edgeLumpedMassMatrix G n e j l := by
    have hdiag : ∀ e : BEdge, ∀ j : Fin (n e + 1),
        (∑ l : Fin (n e + 1),
          (if edgeLocalToGlobal G n hn e j = a then (1 : ℝ) else 0) *
            (if edgeLocalToGlobal G n hn e l = b then 1 else 0) *
            edgeLumpedMassMatrix G n e j l) =
        (if edgeLocalToGlobal G n hn e j = a then (1 : ℝ) else 0) *
          (if edgeLocalToGlobal G n hn e j = b then 1 else 0) *
          (if j.1 = 0 ∨ j.1 = n e then localMeshStep G n e / 2 else localMeshStep G n e) := by
      intro e j; rw [Finset.sum_eq_single j]
      · simp [edgeLumpedMassMatrix_apply_self G n (hn e)]
      · intro l _ hlj; simp [edgeLumpedMassMatrix_apply_of_ne G n e hlj.symm]
      · intro h; exact absurd (Finset.mem_univ j) h
    simp_rw [hdiag]
    by_cases hab : a = b
    · subst hab
      rw [lumpedMassMatrix_apply_self G n hn a, sum_consistentMassMatrix_row G n hn a]
      refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> ring
    · rw [lumpedMassMatrix_def, Matrix.diagonal_apply_ne _ hab]; symm
      refine Finset.sum_eq_zero fun e _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases h1 : edgeLocalToGlobal G n hn e j = a
      · simp [h1, hab]
      · simp [h1]
  rw [femLumpedLinearMatrix_def, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
    smul_eq_mul, smul_eq_mul, hmass, graphStiffnessMatrix_eq_sum,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [edgeLumpedLocalOperator_apply]; ring

private lemma sum_edgeBoundary_indicator {V BEdge : Type*} [DecidableEq V] [DecidableEq BEdge]
    (G : MetricGraph V BEdge Empty) (n : BEdge → ℕ) (hn : ∀ e, 1 ≤ n e) (e : BEdge)
    (v : V) (f : Fin (n e + 1) → ℝ) :
    (∑ j : Fin (n e + 1),
      (if edgeLocalToGlobal G n hn e j = Sum.inl v then (1 : ℝ) else 0) * f j) =
      ∑ b : Fin 2, (if (if b = 0 then G.src e else G.tgt e) = v then 1 else 0) *
        f (edgeBoundaryIdx b) := by
  have hne0 : n e ≠ 0 := by have := hn e; omega
  have h0neL : (Fin.last (n e) : Fin (n e + 1)) ≠ 0 :=
    fun h ↦ hne0 (by simpa [Fin.ext_iff] using h)
  have hsplit : ∀ j : Fin (n e + 1),
      (if edgeLocalToGlobal G n hn e j = Sum.inl v then (1 : ℝ) else 0) * f j =
      ∑ b : Fin 2, if j = edgeBoundaryIdx b then
        (if (if b = 0 then G.src e else G.tgt e) = v then 1 else 0) *
          f (edgeBoundaryIdx b) else 0 := fun j ↦ by
    by_cases hj0 : j = 0
    · subst hj0; rw [Fin.sum_univ_two]; simp [edgeLocalToGlobal_zero, hne0]
    · by_cases hjL : j = Fin.last (n e)
      · subst hjL; rw [Fin.sum_univ_two]; simp [h0neL, edgeLocalToGlobal_last]
      · have hne : edgeLocalToGlobal G n hn e j ≠ Sum.inl v := by
          rw [ne_eq, edgeLocalToGlobal_eq_inl_iff]; simp [hj0, hjL]
        rw [Fin.sum_univ_two]; simp [hne, hj0, hjL]
  simp_rw [hsplit]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ ↦ by rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]

private lemma globalBoundaryBlock_eq_sum_of_edgeSum {V BEdge : Type*} [Fintype BEdge]
    [DecidableEq V] [DecidableEq BEdge] (G : MetricGraph V BEdge Empty) (n : BEdge → ℕ)
    (hn : ∀ e, 1 ≤ n e)
    {A : Matrix (GraphMeshNode V BEdge n) (GraphMeshNode V BEdge n) ℝ}
    (A_edge : ∀ e : BEdge, Matrix (Fin (n e + 1)) (Fin (n e + 1)) ℝ)
    (hA : ∀ a b, A a b = ∑ e : BEdge, ∑ j : Fin (n e + 1), ∑ l : Fin (n e + 1),
      (if edgeLocalToGlobal G n hn e j = a then 1 else 0) *
        (if edgeLocalToGlobal G n hn e l = b then 1 else 0) * A_edge e j l) :
    globalBoundaryBlock A =
      ∑ e : BEdge, edgeBoundaryMatrixScatter G e (edgeBoundaryBlock (A_edge e)) := by
  ext v w; rw [globalBoundaryBlock_apply, hA, Matrix.sum_apply v w]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [edgeBoundaryMatrixScatter_apply]
  have hcol : ∀ j : Fin (n e + 1),
      (∑ l : Fin (n e + 1),
        (if edgeLocalToGlobal G n hn e j = Sum.inl v then (1 : ℝ) else 0) *
          (if edgeLocalToGlobal G n hn e l = Sum.inl w then 1 else 0) * A_edge e j l) =
      ∑ c : Fin 2, (if edgeLocalToGlobal G n hn e j = Sum.inl v then (1 : ℝ) else 0) *
        (if (if c = 0 then G.src e else G.tgt e) = w then 1 else 0) *
        A_edge e j (edgeBoundaryIdx c) := fun j ↦ by
    have hmul : ∀ l : Fin (n e + 1),
        (if edgeLocalToGlobal G n hn e j = Sum.inl v then (1 : ℝ) else 0) *
          (if edgeLocalToGlobal G n hn e l = Sum.inl w then 1 else 0) * A_edge e j l =
        (if edgeLocalToGlobal G n hn e l = Sum.inl w then (1 : ℝ) else 0) *
          ((if edgeLocalToGlobal G n hn e j = Sum.inl v then (1 : ℝ) else 0) *
            A_edge e j l) := fun l ↦ by ring
    simp_rw [hmul, sum_edgeBoundary_indicator]; exact Finset.sum_congr rfl fun c _ ↦ by ring
  simp_rw [hcol]; rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hmul : ∀ j : Fin (n e + 1),
      (if edgeLocalToGlobal G n hn e j = Sum.inl v then (1 : ℝ) else 0) *
        (if (if c = 0 then G.src e else G.tgt e) = w then 1 else 0) *
        A_edge e j (edgeBoundaryIdx c) =
      (if edgeLocalToGlobal G n hn e j = Sum.inl v then (1 : ℝ) else 0) *
        ((if (if c = 0 then G.src e else G.tgt e) = w then 1 else 0) *
          A_edge e j (edgeBoundaryIdx c)) := fun j ↦ by ring
  simp_rw [hmul, sum_edgeBoundary_indicator]
  exact Finset.sum_congr rfl fun b _ ↦ by simp only [edgeBoundaryBlock_apply]; ring

private lemma globalBoundaryInteriorBlock_apply_of_edgeSum {V BEdge : Type*} [Fintype BEdge]
    [DecidableEq V] [DecidableEq BEdge] (G : MetricGraph V BEdge Empty) (n : BEdge → ℕ)
    (hn : ∀ e, 1 ≤ n e)
    {A : Matrix (GraphMeshNode V BEdge n) (GraphMeshNode V BEdge n) ℝ}
    (A_edge : ∀ e : BEdge, Matrix (Fin (n e + 1)) (Fin (n e + 1)) ℝ)
    (hA : ∀ a b, A a b = ∑ e : BEdge, ∑ j : Fin (n e + 1), ∑ l : Fin (n e + 1),
      (if edgeLocalToGlobal G n hn e j = a then 1 else 0) *
        (if edgeLocalToGlobal G n hn e l = b then 1 else 0) * A_edge e j l)
    (v : V) (e : BEdge) (i : Fin (n e - 1)) :
    globalBoundaryInteriorBlock A v ⟨e, i⟩ =
      ∑ b : Fin 2, (if (if b = 0 then G.src e else G.tgt e) = v then 1 else 0) *
        edgeBoundaryInteriorBlock (A_edge e) b i := by
  rw [globalBoundaryInteriorBlock_apply A, hA, Finset.sum_eq_single e]
  · let l0 : Fin (n e + 1) := edgeInteriorIdx i
    rw [Finset.sum_comm, Finset.sum_eq_single l0]
    · rw [show edgeLocalToGlobal G n hn e l0 = Sum.inr ⟨e, i⟩ from
        edgeLocalToGlobal_interior G n hn e i]
      simp only [↓reduceIte]
      have hmul : ∀ j : Fin (n e + 1),
          (if edgeLocalToGlobal G n hn e j = Sum.inl v then (1 : ℝ) else 0) * 1 *
            A_edge e j l0 =
          (if edgeLocalToGlobal G n hn e j = Sum.inl v then (1 : ℝ) else 0) *
            A_edge e j (edgeInteriorIdx i) := fun j ↦ by ring
      simp_rw [hmul, sum_edgeBoundary_indicator, edgeBoundaryInteriorBlock_apply,
        edgeInteriorIdx_def]
    · intro l _ hl
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : edgeLocalToGlobal G n hn e l ≠ Sum.inr ⟨e, i⟩ := fun h ↦ by
        obtain ⟨_, rfl⟩ := (edgeLocalToGlobal_eq_inr_iff G).mp h; exact hl rfl
      simp [hne]
    · intro hl; exact absurd (Finset.mem_univ l0) hl
  · intro e' _ he'
    refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
    have hne : edgeLocalToGlobal G n hn e' l ≠ Sum.inr ⟨e, i⟩ := fun h ↦ by
      obtain ⟨rfl, _⟩ := (edgeLocalToGlobal_eq_inr_iff G).mp h; exact he' rfl
    simp [hne]
  · intro he; exact absurd (Finset.mem_univ e) he

private lemma globalInteriorBoundaryBlock_apply_of_edgeSum {V BEdge : Type*} [Fintype BEdge]
    [DecidableEq V] [DecidableEq BEdge] (G : MetricGraph V BEdge Empty) (n : BEdge → ℕ)
    (hn : ∀ e, 1 ≤ n e)
    {A : Matrix (GraphMeshNode V BEdge n) (GraphMeshNode V BEdge n) ℝ} (hSymm : A.IsSymm)
    (A_edge : ∀ e : BEdge, Matrix (Fin (n e + 1)) (Fin (n e + 1)) ℝ)
    (hEdgeSymm : ∀ e : BEdge, (A_edge e).IsSymm)
    (hA : ∀ a b, A a b = ∑ e : BEdge, ∑ j : Fin (n e + 1), ∑ l : Fin (n e + 1),
      (if edgeLocalToGlobal G n hn e j = a then 1 else 0) *
        (if edgeLocalToGlobal G n hn e l = b then 1 else 0) * A_edge e j l)
    (e : BEdge) (i : Fin (n e - 1)) (w : V) :
    globalInteriorBoundaryBlock A ⟨e, i⟩ w =
      ∑ c : Fin 2, (if (if c = 0 then G.src e else G.tgt e) = w then 1 else 0) *
        edgeInteriorBoundaryBlock (A_edge e) i c := by
  rw [globalInteriorBoundaryBlock_apply A, hSymm.apply, ← globalBoundaryInteriorBlock_apply A,
    globalBoundaryInteriorBlock_apply_of_edgeSum G n hn A_edge hA w e i]
  exact Finset.sum_congr rfl fun c _ ↦ by
    simp only [edgeBoundaryInteriorBlock_apply, edgeInteriorBoundaryBlock_apply,
      (hEdgeSymm e).apply]

private lemma blockDiag'_globalInteriorBlock_of_edgeSum {V BEdge : Type*} [Fintype BEdge]
    [DecidableEq V] [DecidableEq BEdge] (G : MetricGraph V BEdge Empty) (n : BEdge → ℕ)
    (hn : ∀ e, 1 ≤ n e)
    {A : Matrix (GraphMeshNode V BEdge n) (GraphMeshNode V BEdge n) ℝ}
    (A_edge : ∀ e : BEdge, Matrix (Fin (n e + 1)) (Fin (n e + 1)) ℝ)
    (hA : ∀ a b, A a b = ∑ e : BEdge, ∑ j : Fin (n e + 1), ∑ l : Fin (n e + 1),
      (if edgeLocalToGlobal G n hn e j = a then 1 else 0) *
        (if edgeLocalToGlobal G n hn e l = b then 1 else 0) * A_edge e j l)
    (e : BEdge) :
    Matrix.blockDiag' (globalInteriorBlock A) e = edgeInteriorBlock (A_edge e) := by
  ext i j; rw [Matrix.blockDiag'_apply, globalInteriorBlock_apply, hA, Finset.sum_eq_single e]
  · rw [Finset.sum_eq_single (⟨i.1 + 1, by omega⟩ : Fin (n e + 1))]
    · rw [Finset.sum_eq_single (⟨j.1 + 1, by omega⟩ : Fin (n e + 1))]
      · simp [edgeLocalToGlobal_interior, edgeInteriorBlock_apply]
      · intro l' _ hl'; have hne : edgeLocalToGlobal G n hn e l' ≠ Sum.inr ⟨e, j⟩ := fun h ↦ by
          obtain ⟨_, rfl⟩ := (edgeLocalToGlobal_eq_inr_iff G).mp h; exact hl' rfl
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro j' _ hj'; refine Finset.sum_eq_zero fun l' _ ↦ ?_
      have hne : edgeLocalToGlobal G n hn e j' ≠ Sum.inr ⟨e, i⟩ := fun h ↦ by
        obtain ⟨_, rfl⟩ := (edgeLocalToGlobal_eq_inr_iff G).mp h; exact hj' rfl
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro e' _ he'; refine Finset.sum_eq_zero fun j' _ ↦ Finset.sum_eq_zero fun l' _ ↦ ?_
    have hne : edgeLocalToGlobal G n hn e' j' ≠ Sum.inr ⟨e, i⟩ := fun h ↦ by
      obtain ⟨rfl, _⟩ := (edgeLocalToGlobal_eq_inr_iff G).mp h; exact he' rfl
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ e) h

private lemma isUnit_of_blockDiagonal'_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ e, Fintype (α e)] [∀ e, DecidableEq (α e)]
    {M : Matrix (Σ e : ι, α e) (Σ e : ι, α e) ℝ}
    (hoff : ∀ e₁ e₂ i₁ i₂, e₁ ≠ e₂ → M ⟨e₁, i₁⟩ ⟨e₂, i₂⟩ = 0)
    (hdiag : ∀ e, (Matrix.blockDiag' M e).PosDef) : IsUnit M := by
  refine Matrix.PosDef.isUnit ?_
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr ?_, fun x hx ↦ ?_⟩
  · ext ⟨e₁, i₁⟩ ⟨e₂, i₂⟩
    by_cases he : e₁ = e₂
    · subst he
      simpa [Matrix.blockDiag'_apply] using
        ((Matrix.isHermitian_iff_isSymm.mp (hdiag e₁).1).apply i₂ i₁).symm
    · rw [Matrix.transpose_apply, hoff e₂ e₁ i₂ i₁ (Ne.symm he), hoff e₁ e₂ i₁ i₂ he]
  · rw [star_trivial, dotProduct, ← Finset.univ_sigma_univ, Finset.sum_sigma]
    have hterm : ∀ e : ι,
        (∑ i : α e, x ⟨e, i⟩ * (M *ᵥ x) ⟨e, i⟩) =
          (fun i ↦ x ⟨e, i⟩) ⬝ᵥ (Matrix.blockDiag' M e *ᵥ fun i ↦ x ⟨e, i⟩) := fun e ↦ by
      simp only [dotProduct, Matrix.mulVec, ← Finset.univ_sigma_univ, Finset.sum_sigma]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1; rw [Finset.sum_eq_single e]
      · simp [Matrix.blockDiag'_apply]
      · intro e' _ he'; exact Finset.sum_eq_zero fun j _ ↦ by rw [hoff e e' i j he'.symm, zero_mul]
      · intro h; exact absurd (Finset.mem_univ e) h
    simp_rw [hterm]
    obtain ⟨⟨e₀, i₀⟩, hi₀⟩ : ∃ p : Σ e : ι, α e, x p ≠ 0 := Function.ne_iff.mp hx
    have hx₀ : (fun i ↦ x ⟨e₀, i⟩) ≠ 0 := fun h ↦ hi₀ (congrFun h i₀)
    exact Finset.sum_pos' (fun e _ ↦ (hdiag e).posSemidef.dotProduct_mulVec_nonneg _)
      ⟨e₀, Finset.mem_univ e₀,
        by simpa using (Matrix.posDef_iff_dotProduct_mulVec.mp (hdiag e₀)).2 hx₀⟩

private lemma inv_globalInteriorBlock_consistent_eq {V BEdge : Type*} [Finite V] [Fintype BEdge]
    [DecidableEq V] [DecidableEq BEdge] (G : MetricGraph V BEdge Empty) (n : BEdge → ℕ)
    (hn : ∀ e, 1 ≤ n e) {cI cL : ℝ} (hcI : 0 < cI) (hcL : 0 ≤ cL) :
    (globalInteriorBlock (femLinearMatrix G n hn cI cL))⁻¹ =
      Matrix.blockDiagonal' fun e ↦
        (edgeInteriorBlock (edgeLocalOperator G n e cI cL))⁻¹ := by
  cases nonempty_fintype V
  have hdiag : ∀ e, Matrix.blockDiag' (globalInteriorBlock (femLinearMatrix G n hn cI cL)) e =
      edgeInteriorBlock (edgeLocalOperator G n e cI cL) :=
    blockDiag'_globalInteriorBlock_of_edgeSum G n hn _ (femLinearMatrix_apply_eq_sum G n hn cI cL)
  rw [inv_globalInteriorBlock_eq_blockDiagonal'
    (isUnit_of_blockDiagonal'_posDef
      (fun _ _ _ _ he ↦ globalInteriorBlock_femLinearMatrix_eq_zero_of_edge_ne G n hn cI cL he _ _)
      fun e ↦ by
        rw [hdiag e]; exact edgeInteriorBlock_posDef (posDef_edgeLocalOperator G n (hn e) hcI hcL))
    (fun _ _ _ _ he ↦ globalInteriorBlock_femLinearMatrix_eq_zero_of_edge_ne G n hn cI cL he _ _)]
  congr 1; ext e; rw [hdiag e]

private lemma inv_globalInteriorBlock_lumped_eq {V BEdge : Type*} [Fintype V] [Fintype BEdge]
    [DecidableEq V] [DecidableEq BEdge] (G : MetricGraph V BEdge Empty) (n : BEdge → ℕ)
    (hn : ∀ e, 1 ≤ n e) {cI cL : ℝ} (hcI : 0 < cI) (hcL : 0 ≤ cL) :
    (globalInteriorBlock (femLumpedLinearMatrix G n hn cI cL))⁻¹ =
      Matrix.blockDiagonal' fun e ↦
        (edgeInteriorBlock (edgeLumpedLocalOperator G n e cI cL))⁻¹ := by
  have hdiag : ∀ e,
      Matrix.blockDiag' (globalInteriorBlock (femLumpedLinearMatrix G n hn cI cL)) e =
        edgeInteriorBlock (edgeLumpedLocalOperator G n e cI cL) :=
    blockDiag'_globalInteriorBlock_of_edgeSum G n hn _
      (femLumpedLinearMatrix_apply_eq_sum G n hn cI cL)
  rw [inv_globalInteriorBlock_eq_blockDiagonal'
    (isUnit_of_blockDiagonal'_posDef
      (fun _ _ _ _ he ↦
        globalInteriorBlock_femLumpedLinearMatrix_eq_zero_of_edge_ne G n hn cI cL he _ _)
      fun e ↦ by
        rw [hdiag e]
        exact edgeInteriorBlock_posDef (posDef_edgeLumpedLocalOperator G n (hn e) hcI hcL))
    (fun _ _ _ _ he ↦
      globalInteriorBlock_femLumpedLinearMatrix_eq_zero_of_edge_ne G n hn cI cL he _ _)]
  congr 1; ext e; rw [hdiag e]

private lemma boundaryInterior_inv_interior_mulVec_eq_sum {V BEdge : Type*} [Finite V]
    [Fintype BEdge] [DecidableEq V] [DecidableEq BEdge] (G : MetricGraph V BEdge Empty)
    (n : BEdge → ℕ)
    {A : Matrix (GraphMeshNode V BEdge n) (GraphMeshNode V BEdge n) ℝ}
    (A_edge : ∀ e : BEdge, Matrix (Fin (n e + 1)) (Fin (n e + 1)) ℝ)
    (hBI : ∀ v e i, globalBoundaryInteriorBlock A v ⟨e, i⟩ =
      ∑ b : Fin 2, (if (if b = 0 then G.src e else G.tgt e) = v then 1 else 0) *
        edgeBoundaryInteriorBlock (A_edge e) b i)
    (hinv : (globalInteriorBlock A)⁻¹ =
      Matrix.blockDiagonal' fun e ↦ (edgeInteriorBlock (A_edge e))⁻¹)
    (wI : (Σ e : BEdge, Fin (n e - 1)) → ℝ) :
    (globalBoundaryInteriorBlock A * (globalInteriorBlock A)⁻¹) *ᵥ wI =
      ∑ e : BEdge, edgeBoundaryScatter G e
        (edgeBoundaryInteriorBlock (A_edge e) *ᵥ
          ((edgeInteriorBlock (A_edge e))⁻¹ *ᵥ fun i ↦ wI ⟨e, i⟩)) := by
  cases nonempty_fintype V; ext v
  rw [Finset.sum_apply v, Matrix.mulVec, dotProduct, ← Finset.univ_sigma_univ, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [edgeBoundaryScatter_eq_sum]
  have hrow : ∀ i : Fin (n e - 1),
      (globalBoundaryInteriorBlock A * (globalInteriorBlock A)⁻¹) v ⟨e, i⟩ =
        ∑ b : Fin 2, (if (if b = 0 then G.src e else G.tgt e) = v then 1 else 0) *
          (edgeBoundaryInteriorBlock (A_edge e) * (edgeInteriorBlock (A_edge e))⁻¹) b i := by
    intro i
    rw [Matrix.mul_apply, ← Finset.univ_sigma_univ, Finset.sum_sigma, Finset.sum_eq_single e]
    · simp_rw [hinv, Matrix.blockDiagonal'_apply_eq, hBI, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    · intro e' _ he'
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [hinv, Matrix.blockDiagonal'_apply_ne _ _ _ he', mul_zero]
    · intro he; exact absurd (Finset.mem_univ e) he
  simp_rw [hrow, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Matrix.mulVec_mulVec (fun i ↦ wI ⟨e, i⟩) (edgeBoundaryInteriorBlock (A_edge e))
    (edgeInteriorBlock (A_edge e))⁻¹, Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by ring

/-- Global assembly of the condensed interface right-hand side (`\eqref{eq:local_reduced_schur}`,
line 337) for the consistent shifted FEM operator when `∀ e, 2 ≤ n e`, `0 < cI`, `0 ≤ cL`:
$g_\Gamma^{(l)} = \sum_{e \in E} \mathscr{S}_e(g_\Gamma^{(l, e)})$. -/
theorem globalCondensedRhs_consistent_eq_sum {V BEdge : Type*} [Finite V] [Fintype BEdge]
    [DecidableEq V] [DecidableEq BEdge] (G : MetricGraph V BEdge Empty) (n : BEdge → ℕ)
    (hn : ∀ e, 2 ≤ n e) {cI cL : ℝ} (hcI : 0 < cI) (hcL : 0 ≤ cL)
    (W : GraphMeshNode V BEdge n → ℝ) (wΓ : BEdge → Fin 2 → ℝ)
    (hWΓ : globalBoundaryVec W = ∑ e : BEdge, edgeBoundaryScatter G e (wΓ e)) :
    globalCondensedRhs (femLinearMatrix G n (fun e ↦ Nat.le_of_succ_le (hn e)) cI cL) W =
      ∑ e : BEdge, edgeBoundaryScatter G e
        (edgeCondensedRhs (edgeLocalOperator G n e cI cL)
          (fun i ↦ globalInteriorVec W ⟨e, i⟩) (wΓ e)) := by
  cases nonempty_fintype V
  let hn1 : ∀ e, 1 ≤ n e := fun e ↦ Nat.le_of_succ_le (hn e)
  rw [globalCondensedRhs_def, hWΓ,
    boundaryInterior_inv_interior_mulVec_eq_sum G n (fun e ↦ edgeLocalOperator G n e cI cL)
      (globalBoundaryInteriorBlock_apply_of_edgeSum G n hn1 _
        (femLinearMatrix_apply_eq_sum G n hn1 cI cL))
      (inv_globalInteriorBlock_consistent_eq G n hn1 hcI hcL),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  ext v
  simp only [Pi.sub_apply, edgeBoundaryScatter_apply, edgeCondensedRhs_apply,
    thomasSolve_edgeInteriorBlock_eq_inv_mulVec G n (hn1 e) hcI hcL]
  split_ifs <;> ring

/-- Global assembly of the condensed interface right-hand side (`\eqref{eq:local_reduced_schur}`,
line 337) for the lumped shifted FEM operator when `∀ e, 2 ≤ n e`, `0 < cI`, `0 ≤ cL`:
$g_\Gamma^{(l)} = \sum_{e \in E} \mathscr{S}_e(g_\Gamma^{(l, e)})$. -/
theorem globalCondensedRhs_lumped_eq_sum {V BEdge : Type*} [Fintype V] [Fintype BEdge]
    [DecidableEq V] [DecidableEq BEdge] (G : MetricGraph V BEdge Empty) (n : BEdge → ℕ)
    (hn : ∀ e, 2 ≤ n e) {cI cL : ℝ} (hcI : 0 < cI) (hcL : 0 ≤ cL)
    (W : GraphMeshNode V BEdge n → ℝ) (wΓ : BEdge → Fin 2 → ℝ)
    (hWΓ : globalBoundaryVec W = ∑ e : BEdge, edgeBoundaryScatter G e (wΓ e)) :
    globalCondensedRhs (femLumpedLinearMatrix G n (fun e ↦ Nat.le_of_succ_le (hn e)) cI cL) W =
      ∑ e : BEdge, edgeBoundaryScatter G e
        (edgeCondensedRhs (edgeLumpedLocalOperator G n e cI cL)
          (fun i ↦ globalInteriorVec W ⟨e, i⟩) (wΓ e)) := by
  let hn1 : ∀ e, 1 ≤ n e := fun e ↦ Nat.le_of_succ_le (hn e)
  rw [globalCondensedRhs_def, hWΓ,
    boundaryInterior_inv_interior_mulVec_eq_sum G n (fun e ↦ edgeLumpedLocalOperator G n e cI cL)
      (globalBoundaryInteriorBlock_apply_of_edgeSum G n hn1 _
        (femLumpedLinearMatrix_apply_eq_sum G n hn1 cI cL))
      (inv_globalInteriorBlock_lumped_eq G n hn1 hcI hcL),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  ext v
  simp only [Pi.sub_apply, edgeBoundaryScatter_apply, edgeCondensedRhs_apply,
    thomasSolve_edgeInteriorBlock_lumped_eq_inv_mulVec G n (hn1 e) hcI hcL]
  split_ifs <;> ring

private lemma globalSchurComplement_eq_sum_of_blocks {V BEdge : Type*} [Finite V] [Fintype BEdge]
    [DecidableEq V] [DecidableEq BEdge] (G : MetricGraph V BEdge Empty) (n : BEdge → ℕ)
    {A : Matrix (GraphMeshNode V BEdge n) (GraphMeshNode V BEdge n) ℝ}
    (A_edge : ∀ e : BEdge, Matrix (Fin (n e + 1)) (Fin (n e + 1)) ℝ)
    (hBB : globalBoundaryBlock A =
      ∑ e : BEdge, edgeBoundaryMatrixScatter G e (edgeBoundaryBlock (A_edge e)))
    (hBI : ∀ v e i, globalBoundaryInteriorBlock A v ⟨e, i⟩ =
      ∑ b : Fin 2, (if (if b = 0 then G.src e else G.tgt e) = v then 1 else 0) *
        edgeBoundaryInteriorBlock (A_edge e) b i)
    (hIB : ∀ e i w, globalInteriorBoundaryBlock A ⟨e, i⟩ w =
      ∑ c : Fin 2, (if (if c = 0 then G.src e else G.tgt e) = w then 1 else 0) *
        edgeInteriorBoundaryBlock (A_edge e) i c)
    (hinv : (globalInteriorBlock A)⁻¹ =
      Matrix.blockDiagonal' fun e ↦ (edgeInteriorBlock (A_edge e))⁻¹) :
    globalSchurComplement A =
      ∑ e : BEdge, edgeBoundaryMatrixScatter G e (edgeSchurComplement (A_edge e)) := by
  cases nonempty_fintype V
  rw [globalSchurComplement_def, hBB]
  ext v w
  rw [Matrix.sub_apply, Matrix.sum_apply v w, Matrix.sum_apply v w]
  have htriple : (globalBoundaryInteriorBlock A * (globalInteriorBlock A)⁻¹ *
      globalInteriorBoundaryBlock A) v w =
      ∑ e : BEdge, edgeBoundaryMatrixScatter G e
        (edgeBoundaryInteriorBlock (A_edge e) * (edgeInteriorBlock (A_edge e))⁻¹ *
          edgeInteriorBoundaryBlock (A_edge e)) v w := by
    rw [Matrix.mul_apply, ← Finset.univ_sigma_univ, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [edgeBoundaryMatrixScatter_apply]
    have hrow : ∀ i : Fin (n e - 1),
        (globalBoundaryInteriorBlock A * (globalInteriorBlock A)⁻¹) v ⟨e, i⟩ =
          ∑ b : Fin 2, (if (if b = 0 then G.src e else G.tgt e) = v then 1 else 0) *
            (edgeBoundaryInteriorBlock (A_edge e) * (edgeInteriorBlock (A_edge e))⁻¹) b i := by
      intro i
      rw [Matrix.mul_apply, ← Finset.univ_sigma_univ, Finset.sum_sigma, Finset.sum_eq_single e]
      · simp_rw [hinv, Matrix.blockDiagonal'_apply_eq, hBI, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b _ ↦ by
          rw [Matrix.mul_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      · intro e' _ he'; exact Finset.sum_eq_zero fun j _ ↦ by
          rw [hinv, Matrix.blockDiagonal'_apply_ne _ _ _ he', mul_zero]
      · intro he; exact absurd (Finset.mem_univ e) he
    simp_rw [hrow, hIB, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [htriple, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun e _ ↦ by
    simp only [edgeBoundaryMatrixScatter_apply, edgeSchurComplement_def, Matrix.sub_apply, mul_sub,
      Finset.sum_sub_distrib]

/-- Global Schur complement assembly (`\eqref{eq:goal_func_1}`) for the consistent shifted FEM
operator when `∀ e, 2 ≤ n e`, `0 < cI`, `0 ≤ cL`:
$S^{(l)} = \sum_{e \in E} \mathscr{S}_e(S^{(l, e)})$. -/
theorem globalSchurComplement_consistent_eq_sum {V BEdge : Type*} [Finite V] [Fintype BEdge]
    [DecidableEq V] [DecidableEq BEdge] (G : MetricGraph V BEdge Empty) (n : BEdge → ℕ)
    (hn : ∀ e, 2 ≤ n e) {cI cL : ℝ} (hcI : 0 < cI) (hcL : 0 ≤ cL) :
    globalSchurComplement (femLinearMatrix G n (fun e ↦ Nat.le_of_succ_le (hn e)) cI cL) =
      ∑ e : BEdge, edgeBoundaryMatrixScatter G e
        (edgeSchurComplement (edgeLocalOperator G n e cI cL)) := by
  cases nonempty_fintype V
  let hn1 : ∀ e, 1 ≤ n e := fun e ↦ Nat.le_of_succ_le (hn e)
  have hsum := femLinearMatrix_apply_eq_sum G n hn1 cI cL
  have hsymm : (femLinearMatrix G n hn1 cI cL).IsSymm :=
    (isSymm_consistentMassMatrix G n hn1).smul cI |>.add
      ((isSymm_graphStiffnessMatrix G n hn1).smul cL)
  have hEsymm : ∀ e, (edgeLocalOperator G n e cI cL).IsSymm := fun e ↦
    Matrix.isHermitian_iff_isSymm.mp (posDef_edgeLocalOperator G n (hn1 e) hcI hcL).1
  exact globalSchurComplement_eq_sum_of_blocks G n (fun e ↦ edgeLocalOperator G n e cI cL)
    (globalBoundaryBlock_eq_sum_of_edgeSum G n hn1 _ hsum)
    (globalBoundaryInteriorBlock_apply_of_edgeSum G n hn1 _ hsum)
    (globalInteriorBoundaryBlock_apply_of_edgeSum G n hn1 hsymm _ hEsymm hsum)
    (inv_globalInteriorBlock_consistent_eq G n hn1 hcI hcL)

/-- Global Schur complement assembly (`\eqref{eq:goal_func_1}`) for the lumped shifted FEM
operator when `∀ e, 2 ≤ n e`, `0 < cI`, `0 ≤ cL`:
$S^{(l)} = \sum_{e \in E} \mathscr{S}_e(S^{(l, e)})$. -/
theorem globalSchurComplement_lumped_eq_sum {V BEdge : Type*} [Fintype V] [Fintype BEdge]
    [DecidableEq V] [DecidableEq BEdge] (G : MetricGraph V BEdge Empty) (n : BEdge → ℕ)
    (hn : ∀ e, 2 ≤ n e) {cI cL : ℝ} (hcI : 0 < cI) (hcL : 0 ≤ cL) :
    globalSchurComplement (femLumpedLinearMatrix G n (fun e ↦ Nat.le_of_succ_le (hn e)) cI cL) =
      ∑ e : BEdge, edgeBoundaryMatrixScatter G e
        (edgeSchurComplement (edgeLumpedLocalOperator G n e cI cL)) := by
  let hn1 : ∀ e, 1 ≤ n e := fun e ↦ Nat.le_of_succ_le (hn e)
  have hsum := femLumpedLinearMatrix_apply_eq_sum G n hn1 cI cL
  have hsymm : (femLumpedLinearMatrix G n hn1 cI cL).IsSymm :=
    (Matrix.isSymm_diagonal _).smul cI |>.add ((isSymm_graphStiffnessMatrix G n hn1).smul cL)
  have hEsymm : ∀ e, (edgeLumpedLocalOperator G n e cI cL).IsSymm := fun e ↦
    Matrix.isHermitian_iff_isSymm.mp (posDef_edgeLumpedLocalOperator G n (hn1 e) hcI hcL).1
  exact globalSchurComplement_eq_sum_of_blocks G n (fun e ↦ edgeLumpedLocalOperator G n e cI cL)
    (globalBoundaryBlock_eq_sum_of_edgeSum G n hn1 _ hsum)
    (globalBoundaryInteriorBlock_apply_of_edgeSum G n hn1 _ hsum)
    (globalInteriorBoundaryBlock_apply_of_edgeSum G n hn1 hsymm _ hEsymm hsum)
    (inv_globalInteriorBlock_lumped_eq G n hn1 hcI hcL)

end LocalCondensedAndAssembly

/-! ### 3. Matrix-Free Dirichlet Step (`\eqref{eq:goal_func_1}`–`\eqref{eq:goalfunction}`) -/

section DirichletStep

/-- Direct Schur complement objective gradient $\nabla J_1(u_\Gamma) = S u_\Gamma - g_\Gamma$
(`\eqref{eq:goal_func_1}`). -/
@[expose] def schurObjectiveGradDirect {V : Type*} [Fintype V] (S : Matrix V V ℝ)
    (g u : V → ℝ) : V → ℝ :=
  S *ᵥ u - g

/-- Definitional unfolding of `schurObjectiveGradDirect`. -/
theorem schurObjectiveGradDirect_def {V : Type*} [Fintype V] (S : Matrix V V ℝ)
    (g u : V → ℝ) : schurObjectiveGradDirect S g u = S *ᵥ u - g := rfl

/-- Entrywise evaluation of `schurObjectiveGradDirect`. -/
@[simp] theorem schurObjectiveGradDirect_apply {V : Type*} [Fintype V] (S : Matrix V V ℝ)
    (g u : V → ℝ) (v : V) : schurObjectiveGradDirect S g u v = (S *ᵥ u) v - g v := rfl

/-- Local matrix-free Schur complement action
$y^{(l, e)} = A_{\Gamma\Gamma}^{(l, e)} u_\Gamma^{(l, e)} - A_{\Gamma I}^{(l, e)} z^{(l, e)}$
(`\eqref{eq:matrix_free_local}`), where $z^{(l, e)}$ solves
$A_{II}^{(l, e)} z^{(l, e)} = A_{I\Gamma}^{(l, e)} u_\Gamma^{(l, e)}$ via `thomasSolve`. -/
@[expose] def edgeDirichletLocalAction {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (uΓ : Fin 2 → ℝ) : Fin 2 → ℝ :=
  edgeBoundaryBlock A *ᵥ uΓ -
    edgeBoundaryInteriorBlock A *ᵥ
      thomasSolve (edgeInteriorDiag A) (edgeInteriorLower A) (edgeInteriorUpper A)
        (edgeInteriorBoundaryBlock A *ᵥ uΓ)

/-- Definitional unfolding of `edgeDirichletLocalAction`. -/
theorem edgeDirichletLocalAction_def {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (uΓ : Fin 2 → ℝ) :
    edgeDirichletLocalAction A uΓ = edgeBoundaryBlock A *ᵥ uΓ -
      edgeBoundaryInteriorBlock A *ᵥ
        thomasSolve (edgeInteriorDiag A) (edgeInteriorLower A) (edgeInteriorUpper A)
          (edgeInteriorBoundaryBlock A *ᵥ uΓ) := rfl

/-- Entrywise evaluation of `edgeDirichletLocalAction`. -/
@[simp] theorem edgeDirichletLocalAction_apply {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (uΓ : Fin 2 → ℝ) (b : Fin 2) :
    edgeDirichletLocalAction A uΓ b = (edgeBoundaryBlock A *ᵥ uΓ) b -
      (edgeBoundaryInteriorBlock A *ᵥ
        thomasSolve (edgeInteriorDiag A) (edgeInteriorLower A) (edgeInteriorUpper A)
          (edgeInteriorBoundaryBlock A *ᵥ uΓ)) b := rfl

/-- Matrix-free Dirichlet objective gradient
$\nabla J_2(u_\Gamma) = \sum_{e \in E} \mathscr{S}_e(y^{(l, e)}) - g_\Gamma$
(`\eqref{eq:goalfunction}`). -/
@[expose] def schurObjectiveGradMatrixFree {V BEdge : Type*} [Fintype BEdge] [DecidableEq V]
    (G : MetricGraph V BEdge Empty) (n : BEdge → ℕ)
    (A_edge : ∀ e : BEdge, Matrix (Fin (n e + 1)) (Fin (n e + 1)) ℝ)
    (gΓ uΓ : V → ℝ) : V → ℝ :=
  (∑ e : BEdge, edgeBoundaryScatter G e
    (edgeDirichletLocalAction (A_edge e) (edgeBoundaryRestrict G e uΓ))) - gΓ

/-- Definitional unfolding of `schurObjectiveGradMatrixFree`. -/
theorem schurObjectiveGradMatrixFree_def {V BEdge : Type*} [Fintype BEdge] [DecidableEq V]
    (G : MetricGraph V BEdge Empty) (n : BEdge → ℕ)
    (A_edge : ∀ e : BEdge, Matrix (Fin (n e + 1)) (Fin (n e + 1)) ℝ)
    (gΓ uΓ : V → ℝ) :
    schurObjectiveGradMatrixFree G n A_edge gΓ uΓ =
      (∑ e : BEdge, edgeBoundaryScatter G e
        (edgeDirichletLocalAction (A_edge e) (edgeBoundaryRestrict G e uΓ))) - gΓ := rfl

/-- Entrywise evaluation of `schurObjectiveGradMatrixFree`. -/
@[simp] theorem schurObjectiveGradMatrixFree_apply {V BEdge : Type*} [Fintype BEdge] [DecidableEq V]
    (G : MetricGraph V BEdge Empty) (n : BEdge → ℕ)
    (A_edge : ∀ e : BEdge, Matrix (Fin (n e + 1)) (Fin (n e + 1)) ℝ)
    (gΓ uΓ : V → ℝ) (v : V) :
    schurObjectiveGradMatrixFree G n A_edge gΓ uΓ v =
      (∑ e : BEdge, edgeBoundaryScatter G e
        (edgeDirichletLocalAction (A_edge e) (edgeBoundaryRestrict G e uΓ)) v) - gΓ v := by
  simp [schurObjectiveGradMatrixFree_def]

/-- Exact equivalence `edgeDirichletLocalAction = edgeSchurComplement *ᵥ uΓ`
(`\eqref{eq:matrix_free_local}`) for the consistent local edge operator `edgeLocalOperator`. -/
theorem edgeDirichletLocalAction_eq_edgeSchurComplement_mulVec {V BEdge : Type*}
    (G : MetricGraph V BEdge Empty) (n : BEdge → ℕ) {e : BEdge} (hn : 1 ≤ n e)
    {cI cL : ℝ} (hcI : 0 < cI) (hcL : 0 ≤ cL) (uΓ : Fin 2 → ℝ) :
    edgeDirichletLocalAction (edgeLocalOperator G n e cI cL) uΓ =
      edgeSchurComplement (edgeLocalOperator G n e cI cL) *ᵥ uΓ := by
  rw [edgeDirichletLocalAction_def, thomasSolve_edgeInteriorBlock_eq_inv_mulVec G n hn hcI hcL,
    edgeSchurComplement_def, Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

private lemma edgeDirichletLocalAction_lumped_eq_edgeSchurComplement_mulVec {V BEdge : Type*}
    (G : MetricGraph V BEdge Empty) (n : BEdge → ℕ) {e : BEdge} (hn : 1 ≤ n e)
    {cI cL : ℝ} (hcI : 0 < cI) (hcL : 0 ≤ cL) (uΓ : Fin 2 → ℝ) :
    edgeDirichletLocalAction (edgeLumpedLocalOperator G n e cI cL) uΓ =
      edgeSchurComplement (edgeLumpedLocalOperator G n e cI cL) *ᵥ uΓ := by
  rw [edgeDirichletLocalAction_def,
    thomasSolve_edgeInteriorBlock_lumped_eq_inv_mulVec G n hn hcI hcL,
    edgeSchurComplement_def, Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

/-- Exact algebraic equivalence $\nabla J_2(u_\Gamma) = \nabla J_1(u_\Gamma)$
(`\eqref{eq:goal_func_1}`–`\eqref{eq:goalfunction}`) between the matrix-free Dirichlet step and
the assembled global Schur complement gradient for the consistent shifted FEM operator. -/
theorem schurObjectiveGradMatrixFree_consistent_eq_direct {V BEdge : Type*} [Fintype V]
    [Fintype BEdge] [DecidableEq V] [DecidableEq BEdge] (G : MetricGraph V BEdge Empty)
    (n : BEdge → ℕ) (hn : ∀ e, 2 ≤ n e) {cI cL : ℝ} (hcI : 0 < cI) (hcL : 0 ≤ cL)
    (gΓ uΓ : V → ℝ) :
    schurObjectiveGradMatrixFree G n (fun e ↦ edgeLocalOperator G n e cI cL) gΓ uΓ =
      schurObjectiveGradDirect
        (globalSchurComplement (femLinearMatrix G n (fun e ↦ Nat.le_of_succ_le (hn e)) cI cL))
        gΓ uΓ := by
  let hn1 : ∀ e, 1 ≤ n e := fun e ↦ Nat.le_of_succ_le (hn e)
  rw [schurObjectiveGradMatrixFree_def, schurObjectiveGradDirect_def,
    globalSchurComplement_consistent_eq_sum G n hn hcI hcL, Matrix.sum_mulVec]
  congr 1
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [edgeDirichletLocalAction_eq_edgeSchurComplement_mulVec G n (hn1 e) hcI hcL,
    edgeBoundaryMatrixScatter_mulVec]

/-- Exact algebraic equivalence $\nabla J_2(u_\Gamma) = \nabla J_1(u_\Gamma)$
(`\eqref{eq:goal_func_1}`–`\eqref{eq:goalfunction}`) between the matrix-free Dirichlet step and
the assembled global Schur complement gradient for the lumped shifted FEM operator. -/
theorem schurObjectiveGradMatrixFree_lumped_eq_direct {V BEdge : Type*} [Fintype V]
    [Fintype BEdge] [DecidableEq V] [DecidableEq BEdge] (G : MetricGraph V BEdge Empty)
    (n : BEdge → ℕ) (hn : ∀ e, 2 ≤ n e) {cI cL : ℝ} (hcI : 0 < cI) (hcL : 0 ≤ cL)
    (gΓ uΓ : V → ℝ) :
    schurObjectiveGradMatrixFree G n (fun e ↦ edgeLumpedLocalOperator G n e cI cL) gΓ uΓ =
      schurObjectiveGradDirect
        (globalSchurComplement
          (femLumpedLinearMatrix G n (fun e ↦ Nat.le_of_succ_le (hn e)) cI cL))
        gΓ uΓ := by
  let hn1 : ∀ e, 1 ≤ n e := fun e ↦ Nat.le_of_succ_le (hn e)
  rw [schurObjectiveGradMatrixFree_def, schurObjectiveGradDirect_def,
    globalSchurComplement_lumped_eq_sum G n hn hcI hcL, Matrix.sum_mulVec]
  congr 1
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [edgeDirichletLocalAction_lumped_eq_edgeSchurComplement_mulVec G n (hn1 e) hcI hcL,
    edgeBoundaryMatrixScatter_mulVec]

end DirichletStep

/-! ### 4. Neumann Step and Neumann–Neumann Preconditioner -/

section NeumannStep

/-- Half-edge degree $d_v = |\mathrm{IncidHalfEdge}(v)|$ of vertex `v` in `G` (line 359;
self-loops contribute `2`). -/
@[expose] def vertexHalfEdgeDegree {V BEdge : Type*} [Fintype BEdge] [DecidableEq V]
    (G : MetricGraph V BEdge Empty) (v : V) : ℕ :=
  Fintype.card (G.IncidHalfEdge v)

/-- Definitional unfolding of `vertexHalfEdgeDegree`. -/
theorem vertexHalfEdgeDegree_def {V BEdge : Type*} [Fintype BEdge] [DecidableEq V]
    (G : MetricGraph V BEdge Empty) (v : V) :
    vertexHalfEdgeDegree G v = Fintype.card (G.IncidHalfEdge v) := rfl

/-- Diagonal vertex-degree scaling matrix $D_\Gamma = \mathrm{diag}(d_v)_{v \in V}$ (line 396). -/
@[expose] def vertexDegreeMatrix {V BEdge : Type*} [Fintype BEdge] [DecidableEq V]
    (G : MetricGraph V BEdge Empty) : Matrix V V ℝ :=
  Matrix.diagonal fun v ↦ (vertexHalfEdgeDegree G v : ℝ)

/-- Definitional unfolding of `vertexDegreeMatrix`. -/
theorem vertexDegreeMatrix_def {V BEdge : Type*} [Fintype BEdge] [DecidableEq V]
    (G : MetricGraph V BEdge Empty) :
    vertexDegreeMatrix G = Matrix.diagonal fun v ↦ (vertexHalfEdgeDegree G v : ℝ) := rfl

/-- Diagonal entry of `vertexDegreeMatrix`. -/
@[simp] theorem vertexDegreeMatrix_apply_self {V BEdge : Type*} [Fintype BEdge] [DecidableEq V]
    (G : MetricGraph V BEdge Empty) (v : V) :
    vertexDegreeMatrix G v v = (vertexHalfEdgeDegree G v : ℝ) :=
  Matrix.diagonal_apply_eq _ v

/-- Off-diagonal entries of `vertexDegreeMatrix` vanish. -/
@[simp] theorem vertexDegreeMatrix_apply_of_ne {V BEdge : Type*} [Fintype BEdge] [DecidableEq V]
    (G : MetricGraph V BEdge Empty) {v w : V} (hvw : v ≠ w) :
    vertexDegreeMatrix G v w = 0 :=
  Matrix.diagonal_apply_ne _ hvw

/-- Positive definiteness of `vertexDegreeMatrix G` when every vertex has at least one incident
half-edge. -/
theorem posDef_vertexDegreeMatrix {V BEdge : Type*} [Finite V] [Fintype BEdge] [DecidableEq V]
    (G : MetricGraph V BEdge Empty) (hinc : ∀ v : V, Nonempty (G.IncidHalfEdge v)) :
    (vertexDegreeMatrix G).PosDef := by
  cases nonempty_fintype V
  rw [vertexDegreeMatrix_def]
  refine Matrix.PosDef.diagonal fun v ↦ ?_
  have : Nonempty (G.IncidHalfEdge v) := hinc v
  exact Nat.cast_pos.mpr Fintype.card_pos

/-- Explicit inverse $D_\Gamma^{-1} = \mathrm{diag}(1 / d_v)_{v \in V}$ of `vertexDegreeMatrix G`
when every vertex has at least one incident half-edge. -/
theorem inv_vertexDegreeMatrix {V BEdge : Type*} [Fintype V] [Fintype BEdge] [DecidableEq V]
    (G : MetricGraph V BEdge Empty) (hinc : ∀ v : V, Nonempty (G.IncidHalfEdge v)) :
    (vertexDegreeMatrix G)⁻¹ =
      Matrix.diagonal fun v ↦ ((vertexHalfEdgeDegree G v : ℝ))⁻¹ := by
  apply Matrix.inv_eq_right_inv
  ext v w
  rw [vertexDegreeMatrix_def, Matrix.diagonal_mul_diagonal, Matrix.one_apply]
  by_cases hvw : v = w
  · subst hvw
    have hpos : (0 : ℝ) < vertexHalfEdgeDegree G v := by
      have : Nonempty (G.IncidHalfEdge v) := hinc v
      exact Nat.cast_pos.mpr Fintype.card_pos
    simp [mul_inv_cancel₀ hpos.ne']
  · simp [hvw]

/-- Degree-scaled local edge boundary residual
$\tilde{r}_\Gamma^{(l, e)} = \mathscr{C}_e(D_\Gamma^{-1} r_\Gamma^{(l)})$
(`\eqref{eq:distribute_dv}`). -/
@[expose] def edgeNeumannScaledResidual {V BEdge : Type*} [Fintype V] [Fintype BEdge]
    [DecidableEq V] (G : MetricGraph V BEdge Empty) (e : BEdge) (rΓ : V → ℝ) : Fin 2 → ℝ :=
  edgeBoundaryRestrict G e ((vertexDegreeMatrix G)⁻¹ *ᵥ rΓ)

/-- Definitional unfolding of `edgeNeumannScaledResidual`. -/
theorem edgeNeumannScaledResidual_def {V BEdge : Type*} [Fintype V] [Fintype BEdge] [DecidableEq V]
    (G : MetricGraph V BEdge Empty) (e : BEdge) (rΓ : V → ℝ) :
    edgeNeumannScaledResidual G e rΓ =
      edgeBoundaryRestrict G e ((vertexDegreeMatrix G)⁻¹ *ᵥ rΓ) := rfl

/-- Entrywise evaluation of `edgeNeumannScaledResidual`. -/
@[simp] theorem edgeNeumannScaledResidual_apply {V BEdge : Type*} [Fintype V] [Fintype BEdge]
    [DecidableEq V] (G : MetricGraph V BEdge Empty) (e : BEdge) (rΓ : V → ℝ) (b : Fin 2) :
    edgeNeumannScaledResidual G e rΓ b =
      edgeBoundaryRestrict G e ((vertexDegreeMatrix G)⁻¹ *ᵥ rΓ) b := rfl

/-- Local Neumann boundary displacement
$\delta_\Gamma^{(l, e)} = (\delta_{\Gamma,\mathrm{left}}^{(l, e)},
\delta_{\Gamma,\mathrm{right}}^{(l, e)})^T$ computed by solving the reordered tridiagonal system
`edgeReorderedTridiag hm A` with right-hand side `edgeNeumannReorderedRhs (m - 1) r` via
`thomasSolve` (`\eqref{eq:neumann_block}`–`\eqref{eq:neumann_block_tridiag}`, line 390). -/
@[expose] def edgeNeumannBoundaryDisp {m : ℕ} (hm : 1 ≤ m)
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (r : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun b : Fin 2 ↦
    thomasSolve (edgeReorderedDiag hm A) (edgeReorderedLower hm A) (edgeReorderedUpper hm A)
      (edgeNeumannReorderedRhs (m - 1) r) ((edgeNodeReorderEquiv (m - 1)).symm (Sum.inr b))

/-- Definitional unfolding of `edgeNeumannBoundaryDisp`. -/
theorem edgeNeumannBoundaryDisp_def {m : ℕ} (hm : 1 ≤ m)
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (r : Fin 2 → ℝ) :
    edgeNeumannBoundaryDisp hm A r = fun b : Fin 2 ↦
      thomasSolve (edgeReorderedDiag hm A) (edgeReorderedLower hm A) (edgeReorderedUpper hm A)
        (edgeNeumannReorderedRhs (m - 1) r)
          ((edgeNodeReorderEquiv (m - 1)).symm (Sum.inr b)) := rfl

/-- Entrywise evaluation of `edgeNeumannBoundaryDisp`. -/
@[simp] theorem edgeNeumannBoundaryDisp_apply {m : ℕ} (hm : 1 ≤ m)
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (r : Fin 2 → ℝ) (b : Fin 2) :
    edgeNeumannBoundaryDisp hm A r b =
      thomasSolve (edgeReorderedDiag hm A) (edgeReorderedLower hm A) (edgeReorderedUpper hm A)
        (edgeNeumannReorderedRhs (m - 1) r)
          ((edgeNodeReorderEquiv (m - 1)).symm (Sum.inr b)) := rfl

/-- Averaged boundary displacement $w_\Gamma^{(l)}$ produced by the Neumann step
(`\eqref{eq:induced_displacements}`): distributes $r_\Gamma^{(l)}$ via $D_\Gamma^{-1}$, solves
each local Neumann tridiagonal system via `edgeNeumannBoundaryDisp`, scatters back to $V$, and
averages by $D_\Gamma^{-1}$. -/
@[expose] def neumannNeumannStep {V BEdge : Type*} [Fintype V] [Fintype BEdge] [DecidableEq V]
    (G : MetricGraph V BEdge Empty) (n : BEdge → ℕ) (hn : ∀ e, 1 ≤ n e)
    (A_edge : ∀ e : BEdge, Matrix (Fin (n e + 1)) (Fin (n e + 1)) ℝ)
    (rΓ : V → ℝ) : V → ℝ :=
  (vertexDegreeMatrix G)⁻¹ *ᵥ
    ∑ e : BEdge, edgeBoundaryScatter G e
      (edgeNeumannBoundaryDisp (hn e) (A_edge e) (edgeNeumannScaledResidual G e rΓ))

/-- Definitional unfolding of `neumannNeumannStep`. -/
theorem neumannNeumannStep_def {V BEdge : Type*} [Fintype V] [Fintype BEdge] [DecidableEq V]
    (G : MetricGraph V BEdge Empty) (n : BEdge → ℕ) (hn : ∀ e, 1 ≤ n e)
    (A_edge : ∀ e : BEdge, Matrix (Fin (n e + 1)) (Fin (n e + 1)) ℝ)
    (rΓ : V → ℝ) :
    neumannNeumannStep G n hn A_edge rΓ = (vertexDegreeMatrix G)⁻¹ *ᵥ
      ∑ e : BEdge, edgeBoundaryScatter G e
        (edgeNeumannBoundaryDisp (hn e) (A_edge e) (edgeNeumannScaledResidual G e rΓ)) := rfl

/-- Entrywise evaluation of `neumannNeumannStep`. -/
@[simp] theorem neumannNeumannStep_apply {V BEdge : Type*} [Fintype V] [Fintype BEdge]
    [DecidableEq V] (G : MetricGraph V BEdge Empty) (n : BEdge → ℕ) (hn : ∀ e, 1 ≤ n e)
    (A_edge : ∀ e : BEdge, Matrix (Fin (n e + 1)) (Fin (n e + 1)) ℝ)
    (rΓ : V → ℝ) (v : V) :
    neumannNeumannStep G n hn A_edge rΓ v = ((vertexDegreeMatrix G)⁻¹ *ᵥ
      ∑ e : BEdge, edgeBoundaryScatter G e
        (edgeNeumannBoundaryDisp (hn e) (A_edge e) (edgeNeumannScaledResidual G e rΓ))) v := rfl

/-- Equivalence of `neumannNeumannStep` with the endpoint-scaled scatter-sum formula
$\sum_{e \in E} \mathscr{S}_e(\mathrm{diag}(1/d_{\mathrm{left}}, 1/d_{\mathrm{right}})
\delta_\Gamma^{(l, e)})$ (`\eqref{eq:induced_displacements}`). -/
theorem neumannNeumannStep_eq_sum_localScaled {V BEdge : Type*} [Fintype V] [Fintype BEdge]
    [DecidableEq V] (G : MetricGraph V BEdge Empty) (n : BEdge → ℕ) (hn : ∀ e, 1 ≤ n e)
    (hinc : ∀ v : V, Nonempty (G.IncidHalfEdge v))
    (A_edge : ∀ e : BEdge, Matrix (Fin (n e + 1)) (Fin (n e + 1)) ℝ)
    (rΓ : V → ℝ) :
    neumannNeumannStep G n hn A_edge rΓ =
      ∑ e : BEdge, edgeBoundaryScatter G e
        (fun b ↦ ((vertexHalfEdgeDegree G (if b = 0 then G.src e else G.tgt e) : ℝ))⁻¹ *
          edgeNeumannBoundaryDisp (hn e) (A_edge e)
            (edgeNeumannScaledResidual G e rΓ) b) := by
  ext v
  simp only [neumannNeumannStep_apply, inv_vertexDegreeMatrix G hinc, Matrix.mulVec_diagonal,
    Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  simp only [edgeBoundaryScatter_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
  split_ifs with h1 h2 <;> simp_all [Fin.isValue, mul_add]

/-- Neumann–Neumann preconditioner inverse operator
$M_{NN}^{-1} = D_\Gamma^{-1} (\sum_{e \in E} \mathscr{S}_e((S^{(l, e)})^{-1})) D_\Gamma^{-1}$
(line 396). -/
@[expose] def neumannNeumannPreconditionerInv {V BEdge : Type*} [Fintype V] [Fintype BEdge]
    [DecidableEq V] (G : MetricGraph V BEdge Empty) (n : BEdge → ℕ)
    (A_edge : ∀ e : BEdge, Matrix (Fin (n e + 1)) (Fin (n e + 1)) ℝ) : Matrix V V ℝ :=
  (vertexDegreeMatrix G)⁻¹ *
    (∑ e : BEdge, edgeBoundaryMatrixScatter G e (edgeSchurComplement (A_edge e))⁻¹) *
    (vertexDegreeMatrix G)⁻¹

/-- Definitional unfolding of `neumannNeumannPreconditionerInv`. -/
theorem neumannNeumannPreconditionerInv_def {V BEdge : Type*} [Fintype V] [Fintype BEdge]
    [DecidableEq V] (G : MetricGraph V BEdge Empty) (n : BEdge → ℕ)
    (A_edge : ∀ e : BEdge, Matrix (Fin (n e + 1)) (Fin (n e + 1)) ℝ) :
    neumannNeumannPreconditionerInv G n A_edge =
      (vertexDegreeMatrix G)⁻¹ *
        (∑ e : BEdge, edgeBoundaryMatrixScatter G e (edgeSchurComplement (A_edge e))⁻¹) *
        (vertexDegreeMatrix G)⁻¹ := rfl

/-- Entrywise evaluation of `neumannNeumannPreconditionerInv`. -/
@[simp] theorem neumannNeumannPreconditionerInv_apply {V BEdge : Type*} [Fintype V] [Fintype BEdge]
    [DecidableEq V] (G : MetricGraph V BEdge Empty) (n : BEdge → ℕ)
    (A_edge : ∀ e : BEdge, Matrix (Fin (n e + 1)) (Fin (n e + 1)) ℝ) (v w : V) :
    neumannNeumannPreconditionerInv G n A_edge v w =
      ((vertexDegreeMatrix G)⁻¹ *
        (∑ e : BEdge, edgeBoundaryMatrixScatter G e (edgeSchurComplement (A_edge e))⁻¹) *
        (vertexDegreeMatrix G)⁻¹) v w := rfl

/-- Exact operator equivalence $w_\Gamma^{(l)} = M_{NN}^{-1} r_\Gamma^{(l)}$ (line 396) between
the algorithmic Neumann step and the Neumann–Neumann preconditioner inverse for the consistent
shifted FEM operator. -/
theorem neumannNeumannStep_consistent_eq_mulVec {V BEdge : Type*} [Fintype V] [Fintype BEdge]
    [DecidableEq V] (G : MetricGraph V BEdge Empty) (n : BEdge → ℕ) (hn : ∀ e, 2 ≤ n e)
    {cI cL : ℝ} (hcI : 0 < cI) (hcL : 0 ≤ cL) (rΓ : V → ℝ) :
    neumannNeumannStep G n (fun e ↦ Nat.le_of_succ_le (hn e))
        (fun e ↦ edgeLocalOperator G n e cI cL) rΓ =
      neumannNeumannPreconditionerInv G n (fun e ↦ edgeLocalOperator G n e cI cL) *ᵥ rΓ := by
  let hn1 : ∀ e, 1 ≤ n e := fun e ↦ Nat.le_of_succ_le (hn e)
  rw [neumannNeumannStep_def, neumannNeumannPreconditionerInv_def, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, Matrix.sum_mulVec]
  congr 1; refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [edgeNeumannBoundaryDisp_def,
    thomasSolve_edgeReorderedTridiag_boundary_eq_inv_schurComplement_mulVec G n (hn1 e) hcI hcL,
    edgeNeumannScaledResidual_def, edgeBoundaryMatrixScatter_mulVec]

/-- Exact operator equivalence $w_\Gamma^{(l)} = M_{NN}^{-1} r_\Gamma^{(l)}$ (line 396) between
the algorithmic Neumann step and the Neumann–Neumann preconditioner inverse for the lumped
shifted FEM operator. -/
theorem neumannNeumannStep_lumped_eq_mulVec {V BEdge : Type*} [Fintype V] [Fintype BEdge]
    [DecidableEq V] (G : MetricGraph V BEdge Empty) (n : BEdge → ℕ) (hn : ∀ e, 2 ≤ n e)
    {cI cL : ℝ} (hcI : 0 < cI) (hcL : 0 ≤ cL) (rΓ : V → ℝ) :
    neumannNeumannStep G n (fun e ↦ Nat.le_of_succ_le (hn e))
        (fun e ↦ edgeLumpedLocalOperator G n e cI cL) rΓ =
      neumannNeumannPreconditionerInv G n
        (fun e ↦ edgeLumpedLocalOperator G n e cI cL) *ᵥ rΓ := by
  let hn1 : ∀ e, 1 ≤ n e := fun e ↦ Nat.le_of_succ_le (hn e)
  rw [neumannNeumannStep_def, neumannNeumannPreconditionerInv_def, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, Matrix.sum_mulVec]
  congr 1; refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [edgeNeumannBoundaryDisp_def,
    thomasSolve_edgeReorderedTridiag_lumped_boundary_eq_inv_schurComplement_mulVec G n (hn1 e) hcI
      hcL,
    edgeNeumannScaledResidual_def, edgeBoundaryMatrixScatter_mulVec]

private lemma posDef_congruence {I : Type*} [Fintype I] [DecidableEq I]
    {C M : Matrix I I ℝ} (hC : IsUnit C) (hM : M.PosDef) :
    (C * M * Cᵀ).PosDef := by
  have hsymm : (C * M * Cᵀ).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      (Matrix.isHermitian_iff_isSymm.mp hM.1).eq, Matrix.mul_assoc]
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr hsymm, fun x hx ↦ ?_⟩
  rw [star_trivial]
  have hCdet : IsUnit Cᵀ.det := by
    rw [Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det C).mp hC
  have hCx : Cᵀ *ᵥ x ≠ 0 := fun h0 ↦ hx <| by
    calc x = 1 *ᵥ x := (Matrix.one_mulVec x).symm
      _ = (Cᵀ⁻¹ * Cᵀ) *ᵥ x := by rw [Matrix.nonsing_inv_mul _ hCdet]
      _ = Cᵀ⁻¹ *ᵥ (Cᵀ *ᵥ x) := (Matrix.mulVec_mulVec x Cᵀ⁻¹ Cᵀ).symm
      _ = 0 := by rw [h0, Matrix.mulVec_zero]
  have hv : x ᵥ* C = Cᵀ *ᵥ x := by
    ext i; simp [Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm]
  have hquad : x ⬝ᵥ ((C * M * Cᵀ) *ᵥ x) = (Cᵀ *ᵥ x) ⬝ᵥ (M *ᵥ (Cᵀ *ᵥ x)) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hv]
  rw [hquad]
  simpa using (Matrix.posDef_iff_dotProduct_mulVec.mp hM).2 hCx

private lemma posDef_inv_of_posDef {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosDef) :
    A⁻¹.PosDef := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have hunit : IsUnit A⁻¹ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_nonsing_inv]; exact hdet.ringInverse
  have heq : A⁻¹ = A⁻¹ * A * A⁻¹ᵀ := by
    rw [Matrix.transpose_nonsing_inv, (Matrix.isHermitian_iff_isSymm.mp hA.1).eq,
      Matrix.nonsing_inv_mul A hdet, Matrix.one_mul]
  rw [heq]; exact posDef_congruence hunit hA

private lemma posDef_neumannNeumannPreconditionerInv_of_schur {V BEdge : Type*} [Fintype V]
    [Fintype BEdge] [DecidableEq V] (G : MetricGraph V BEdge Empty) (n : BEdge → ℕ)
    (hinc : ∀ v : V, Nonempty (G.IncidHalfEdge v))
    (A_edge : ∀ e : BEdge, Matrix (Fin (n e + 1)) (Fin (n e + 1)) ℝ)
    (hS : ∀ e : BEdge, (edgeSchurComplement (A_edge e)).PosDef) :
    (neumannNeumannPreconditionerInv G n A_edge).PosDef := by
  let M : Matrix V V ℝ :=
    ∑ e : BEdge, edgeBoundaryMatrixScatter G e (edgeSchurComplement (A_edge e))⁻¹
  have hM : M.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr ?_, fun x hx ↦ ?_⟩
    · rw [Matrix.IsSymm, Matrix.transpose_sum]
      exact Finset.sum_congr rfl fun e _ ↦ isSymm_edgeBoundaryMatrixScatter G e
        (Matrix.isHermitian_iff_isSymm.mp (posDef_inv_of_posDef (hS e)).1)
    · rw [star_trivial, Matrix.sum_mulVec, dotProduct_sum]
      simp_rw [dotProduct_mulVec_edgeBoundaryMatrixScatter]
      obtain ⟨v, hv⟩ : ∃ v : V, x v ≠ 0 := Function.ne_iff.mp hx
      obtain ⟨h⟩ := hinc v
      obtain ⟨e, he⟩ : ∃ e : BEdge, G.src e = v ∨ G.tgt e = v := by
        cases h with
        | outEdge e' hsrc => exact ⟨e', Or.inl hsrc⟩
        | inEdge e' htgt => exact ⟨e', Or.inr htgt⟩
        | ray r _ => exact r.elim
      have hre : edgeBoundaryRestrict G e x ≠ 0 := by
        rcases he with hsrc | htgt
        · intro h0; exact hv (by simpa [hsrc] using congrFun h0 0)
        · intro h0; exact hv (by simpa [htgt] using congrFun h0 1)
      exact Finset.sum_pos'
        (fun e' _ ↦ (posDef_inv_of_posDef (hS e')).posSemidef.dotProduct_mulVec_nonneg _)
        ⟨e, Finset.mem_univ e, by simpa using
          (Matrix.posDef_iff_dotProduct_mulVec.mp (posDef_inv_of_posDef (hS e))).2 hre⟩
  let Dinv := (vertexDegreeMatrix G)⁻¹
  have hDinv_symm : Dinvᵀ = Dinv := by
    dsimp only [Dinv]; rw [inv_vertexDegreeMatrix G hinc, Matrix.diagonal_transpose]
  have hDinv_unit : IsUnit Dinv := by
    have hD_det : IsUnit (vertexDegreeMatrix G).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (posDef_vertexDegreeMatrix G hinc).isUnit
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_nonsing_inv]
    exact hD_det.ringInverse
  rw [neumannNeumannPreconditionerInv_def]
  have heq : Dinv * M * Dinv = Dinv * M * Dinvᵀ := by rw [hDinv_symm]
  rw [heq]; exact posDef_congruence hDinv_unit hM

/-- Symmetric positive definiteness of the Neumann–Neumann preconditioner inverse
$M_{NN}^{-1}$ for the consistent shifted FEM operator when `∀ e, 2 ≤ n e`, `0 < cI`, `0 ≤ cL`,
and every vertex has at least one incident half-edge. -/
theorem posDef_neumannNeumannPreconditionerInv_consistent {V BEdge : Type*} [Fintype V]
    [Fintype BEdge] [DecidableEq V] (G : MetricGraph V BEdge Empty) (n : BEdge → ℕ)
    (hn : ∀ e, 2 ≤ n e) (hinc : ∀ v : V, Nonempty (G.IncidHalfEdge v))
    {cI cL : ℝ} (hcI : 0 < cI) (hcL : 0 ≤ cL) :
    (neumannNeumannPreconditionerInv G n (fun e ↦ edgeLocalOperator G n e cI cL)).PosDef :=
  posDef_neumannNeumannPreconditionerInv_of_schur G n hinc _ fun e ↦
    edgeSchurComplement_posDef (Nat.le_of_succ_le (hn e))
      (posDef_edgeLocalOperator G n (Nat.le_of_succ_le (hn e)) hcI hcL)

/-- Symmetric positive definiteness of the Neumann–Neumann preconditioner inverse
$M_{NN}^{-1}$ for the lumped shifted FEM operator when `∀ e, 2 ≤ n e`, `0 < cI`, `0 ≤ cL`, and
every vertex has at least one incident half-edge. -/
theorem posDef_neumannNeumannPreconditionerInv_lumped {V BEdge : Type*} [Fintype V]
    [Fintype BEdge] [DecidableEq V] (G : MetricGraph V BEdge Empty) (n : BEdge → ℕ)
    (hn : ∀ e, 2 ≤ n e) (hinc : ∀ v : V, Nonempty (G.IncidHalfEdge v))
    {cI cL : ℝ} (hcI : 0 < cI) (hcL : 0 ≤ cL) :
    (neumannNeumannPreconditionerInv G n
      (fun e ↦ edgeLumpedLocalOperator G n e cI cL)).PosDef :=
  posDef_neumannNeumannPreconditionerInv_of_schur G n hinc _ fun e ↦
    edgeSchurComplement_posDef (Nat.le_of_succ_le (hn e))
      (posDef_edgeLumpedLocalOperator G n (Nat.le_of_succ_le (hn e)) hcI hcL)

end NeumannStep

/-! ### 5. Symmetric Split-Preconditioned Schur System and PCG Convergence -/

section PreconditionedCG

/-- Symmetric split-preconditioned Schur complement matrix
$\widehat{S} = M_{NN}^{-1/2} S M_{NN}^{-1/2}$ using the positive square root `CFC.sqrt Minv`. -/
@[expose] def preconditionedSchurMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (Minv S : Matrix V V ℝ) : Matrix V V ℝ :=
  CFC.sqrt Minv * S * CFC.sqrt Minv

/-- Definitional unfolding of `preconditionedSchurMatrix`. -/
theorem preconditionedSchurMatrix_def {V : Type*} [Fintype V] [DecidableEq V]
    (Minv S : Matrix V V ℝ) :
    preconditionedSchurMatrix Minv S = CFC.sqrt Minv * S * CFC.sqrt Minv := rfl

/-- Entrywise evaluation of `preconditionedSchurMatrix`. -/
@[simp] theorem preconditionedSchurMatrix_apply {V : Type*} [Fintype V] [DecidableEq V]
    (Minv S : Matrix V V ℝ) (v w : V) :
    preconditionedSchurMatrix Minv S v w = (CFC.sqrt Minv * S * CFC.sqrt Minv) v w := rfl

private lemma isUnit_sqrt_of_posDef' {V : Type*} [Fintype V] [DecidableEq V]
    {Minv : Matrix V V ℝ} (hMinv : Minv.PosDef) : IsUnit (CFC.sqrt Minv) := by
  have hdet_sq : (CFC.sqrt Minv).det * (CFC.sqrt Minv).det = Minv.det := by
    rw [← Matrix.det_mul, CFC.sqrt_mul_sqrt_self Minv hMinv.posSemidef.nonneg]
  rw [Matrix.isUnit_iff_isUnit_det]
  exact isUnit_of_mul_isUnit_left
    (hdet_sq.symm ▸ (Matrix.isUnit_iff_isUnit_det Minv).mp hMinv.isUnit)

/-- Positive definiteness of the symmetric split-preconditioned Schur complement
`preconditionedSchurMatrix Minv S` whenever `Minv.PosDef` and `S.PosDef`. -/
theorem posDef_preconditionedSchurMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {Minv S : Matrix V V ℝ} (hMinv : Minv.PosDef) (hS : S.PosDef) :
    (preconditionedSchurMatrix Minv S).PosDef := by
  rw [preconditionedSchurMatrix_def]
  have hsymm : (CFC.sqrt Minv).IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Minv)).1
  have heq : CFC.sqrt Minv * S * CFC.sqrt Minv = CFC.sqrt Minv * S * (CFC.sqrt Minv)ᵀ := by
    rw [hsymm.eq]
  rw [heq]; exact posDef_congruence (isUnit_sqrt_of_posDef' hMinv) hS

/-- `k`-th Preconditioned Conjugate Gradient (PCG) iterate $u_k$ for $S u = g$ with symmetric
positive-definite preconditioner $M_{NN}^{-1}$, obtained by mapping the `k`-th CG iterate of the
split-preconditioned system $\widehat{S} \widehat{u} = M_{NN}^{-1/2} g$ starting from
$\widehat{u}_0 = M_{NN}^{1/2} u_0$ back via $u_k = M_{NN}^{-1/2} \widehat{u}_k$. -/
@[expose] def preconditionedSchurCgIterate {V : Type*} [Fintype V] [DecidableEq V]
    (Minv S : Matrix V V ℝ) (g u₀ : EuclideanSpace ℝ V) (k : ℕ) :
    EuclideanSpace ℝ V :=
  let C := CFC.sqrt Minv
  C.toEuclideanLin
    ((preconditionedSchurMatrix Minv S).cgIterate (C.toEuclideanLin g)
      (C⁻¹.toEuclideanLin u₀) k)

/-- Definitional unfolding of `preconditionedSchurCgIterate`. -/
theorem preconditionedSchurCgIterate_def {V : Type*} [Fintype V] [DecidableEq V]
    (Minv S : Matrix V V ℝ) (g u₀ : EuclideanSpace ℝ V) (k : ℕ) :
    preconditionedSchurCgIterate Minv S g u₀ k =
      (CFC.sqrt Minv).toEuclideanLin
        ((preconditionedSchurMatrix Minv S).cgIterate ((CFC.sqrt Minv).toEuclideanLin g)
          ((CFC.sqrt Minv)⁻¹.toEuclideanLin u₀) k) := rfl

/-- At `k = 0`, `preconditionedSchurCgIterate Minv S g u₀ 0 = u₀` whenever `Minv.PosDef`. -/
@[simp] theorem preconditionedSchurCgIterate_zero {V : Type*} [Fintype V] [DecidableEq V]
    {Minv : Matrix V V ℝ} (hMinv : Minv.PosDef) (S : Matrix V V ℝ)
    (g u₀ : EuclideanSpace ℝ V) :
    preconditionedSchurCgIterate Minv S g u₀ 0 = u₀ := by
  rw [preconditionedSchurCgIterate_def, Matrix.cgIterate_zero]
  have hdet : IsUnit (CFC.sqrt Minv).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_sqrt_of_posDef' hMinv)
  simp only [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
    Matrix.mul_nonsing_inv _ hdet, Matrix.toLpLin_one, LinearMap.id_apply]

private lemma inv_preconditionedSchurMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {Minv S : Matrix V V ℝ} (hMinv : Minv.PosDef) (hS : S.PosDef) :
    (preconditionedSchurMatrix Minv S)⁻¹ = (CFC.sqrt Minv)⁻¹ * S⁻¹ * (CFC.sqrt Minv)⁻¹ := by
  have hC : IsUnit (CFC.sqrt Minv).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_sqrt_of_posDef' hMinv)
  have hS_det : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit
  apply Matrix.inv_eq_right_inv
  calc preconditionedSchurMatrix Minv S * ((CFC.sqrt Minv)⁻¹ * S⁻¹ * (CFC.sqrt Minv)⁻¹)
      = CFC.sqrt Minv * (S * (CFC.sqrt Minv * (CFC.sqrt Minv)⁻¹) * S⁻¹) * (CFC.sqrt Minv)⁻¹ := by
        simp only [preconditionedSchurMatrix_def, Matrix.mul_assoc]
    _ = 1 := by
        rw [Matrix.mul_nonsing_inv _ hC, Matrix.mul_one, Matrix.mul_nonsing_inv S hS_det,
          Matrix.mul_one, Matrix.mul_nonsing_inv _ hC]

private lemma sqrt_mul_inv_self {V : Type*} [Fintype V] [DecidableEq V]
    {Minv : Matrix V V ℝ} (hMinv : Minv.PosDef) (S : Matrix V V ℝ) :
    CFC.sqrt Minv * ((CFC.sqrt Minv)⁻¹ * S⁻¹ * (CFC.sqrt Minv)⁻¹ * CFC.sqrt Minv) = S⁻¹ := by
  have hC : IsUnit (CFC.sqrt Minv).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_sqrt_of_posDef' hMinv)
  calc CFC.sqrt Minv * ((CFC.sqrt Minv)⁻¹ * S⁻¹ * (CFC.sqrt Minv)⁻¹ * CFC.sqrt Minv)
      = (CFC.sqrt Minv * (CFC.sqrt Minv)⁻¹) * S⁻¹ * ((CFC.sqrt Minv)⁻¹ * CFC.sqrt Minv) := by
        simp only [Matrix.mul_assoc]
    _ = S⁻¹ := by
        rw [Matrix.mul_nonsing_inv _ hC, Matrix.nonsing_inv_mul _ hC, Matrix.one_mul,
          Matrix.mul_one]

/-- Exact finite-step termination of PCG in at most `Fintype.card V` iterations: for any
`k ≥ Fintype.card V`, `preconditionedSchurCgIterate Minv S g u₀ k` recovers the exact Schur
complement solution $u_\Gamma^{(l)} = (S^{(l)})^{-1} g_\Gamma^{(l)}$. -/
theorem preconditionedSchur_cgIterate_eq_inv_mulVec_of_card_le {V : Type*} [Fintype V]
    [DecidableEq V] {Minv S : Matrix V V ℝ} (hMinv : Minv.PosDef) (hS : S.PosDef)
    (g u₀ : EuclideanSpace ℝ V) {k : ℕ} (hk : Fintype.card V ≤ k) :
    WithLp.ofLp (preconditionedSchurCgIterate Minv S g u₀ k) = S⁻¹ *ᵥ WithLp.ofLp g := by
  rw [preconditionedSchurCgIterate_def,
    Matrix.cgIterate_eq_of_card_le (posDef_preconditionedSchurMatrix hMinv hS)
      ((CFC.sqrt Minv).toEuclideanLin g) ((CFC.sqrt Minv)⁻¹.toEuclideanLin u₀) hk,
    inv_preconditionedSchurMatrix hMinv hS]
  simp only [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
    sqrt_mul_inv_self hMinv S]
  rfl

private lemma energyNorm_preconditionedSchur_eq_energyNorm_sqrt {V : Type*} [Fintype V]
    [DecidableEq V] {Minv S : Matrix V V ℝ} (v : EuclideanSpace ℝ V) :
    (preconditionedSchurMatrix Minv S).energyNorm v =
      S.energyNorm ((CFC.sqrt Minv).toEuclideanLin v) := by
  let C := CFC.sqrt Minv
  have hsymm : C.IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Minv)).1
  rw [Matrix.energyNorm_def, Matrix.energyNorm_def, preconditionedSchurMatrix_def]
  congr 2
  have hcomp : (C * S * C).toEuclideanLin v = C.toEuclideanLin ((S * C).toEuclideanLin v) := by
    simp only [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      Matrix.mul_assoc]
  have hmul : (S * C).toEuclideanLin v = S.toEuclideanLin (C.toEuclideanLin v) := by
    simp only [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same]
  rw [hcomp, ← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    Matrix.conjTranspose_eq_transpose_of_trivial, hsymm.eq, hmul]

private lemma energyNorm_cgIterate_hat_eq {V : Type*} [Fintype V] [DecidableEq V]
    {Minv S : Matrix V V ℝ} (hMinv : Minv.PosDef) (hS : S.PosDef)
    (g u₀ : EuclideanSpace ℝ V) (k : ℕ) :
    (preconditionedSchurMatrix Minv S).energyNorm
        ((preconditionedSchurMatrix Minv S).cgIterate ((CFC.sqrt Minv).toEuclideanLin g)
          ((CFC.sqrt Minv)⁻¹.toEuclideanLin u₀) k -
          (preconditionedSchurMatrix Minv S)⁻¹.toEuclideanLin ((CFC.sqrt Minv).toEuclideanLin g)) =
      S.energyNorm (preconditionedSchurCgIterate Minv S g u₀ k - S⁻¹.toEuclideanLin g) ∧
    (preconditionedSchurMatrix Minv S).energyNorm
        ((CFC.sqrt Minv)⁻¹.toEuclideanLin u₀ -
          (preconditionedSchurMatrix Minv S)⁻¹.toEuclideanLin ((CFC.sqrt Minv).toEuclideanLin g)) =
      S.energyNorm (u₀ - S⁻¹.toEuclideanLin g) := by
  let C := CFC.sqrt Minv
  have hC : IsUnit C.det := (Matrix.isUnit_iff_isUnit_det C).mp (isUnit_sqrt_of_posDef' hMinv)
  have hinv : C.toEuclideanLin
      ((preconditionedSchurMatrix Minv S)⁻¹.toEuclideanLin (C.toEuclideanLin g)) =
      S⁻¹.toEuclideanLin g := by
    dsimp only [C]
    rw [inv_preconditionedSchurMatrix hMinv hS]
    simp only [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      sqrt_mul_inv_self hMinv S]
  have hu₀ : C.toEuclideanLin (C⁻¹.toEuclideanLin u₀) = u₀ := by
    simp only [C, Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      Matrix.mul_nonsing_inv _ hC, Matrix.toLpLin_one, LinearMap.id_apply]
  exact ⟨by rw [energyNorm_preconditionedSchur_eq_energyNorm_sqrt, map_sub, hinv,
      preconditionedSchurCgIterate_def],
    by rw [energyNorm_preconditionedSchur_eq_energyNorm_sqrt, map_sub, hinv, hu₀]⟩

/-- **Chebyshev PCG convergence bound** in the $S$-energy norm when the eigenvalues of the
preconditioned Schur complement $\widehat{S} = M_{NN}^{-1/2} S M_{NN}^{-1/2}$ lie in
$[\mu, L]$ with $0 < \mu \le L$ and $\kappa = L / \mu$:
$$\|u_k - S^{-1} g\|_S \le 2 \left(\frac{\sqrt{\kappa} - 1}{\sqrt{\kappa} + 1}\right)^k
\|u_0 - S^{-1} g\|_S.$$ -/
theorem energyNorm_preconditionedSchurCgIterate_sub_le_chebyshev {V : Type*} [Fintype V]
    [DecidableEq V] {Minv S : Matrix V V ℝ} (hMinv : Minv.PosDef) (hS : S.PosDef)
    {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (heig : ∀ v : V,
      IsHermitian.eigenvalues (posDef_preconditionedSchurMatrix hMinv hS).isHermitian v ∈
        Set.Icc μ L)
    (g u₀ : EuclideanSpace ℝ V) (k : ℕ) :
    S.energyNorm (preconditionedSchurCgIterate Minv S g u₀ k - S⁻¹.toEuclideanLin g) ≤
      2 * ((Real.sqrt (L / μ) - 1) / (Real.sqrt (L / μ) + 1)) ^ k *
        S.energyNorm (u₀ - S⁻¹.toEuclideanLin g) := by
  have hbound := Matrix.energyNorm_cgIterate_sub_le_chebyshev
    (posDef_preconditionedSchurMatrix hMinv hS) hμ hμL heig
    ((CFC.sqrt Minv).toEuclideanLin g) ((CFC.sqrt Minv)⁻¹.toEuclideanLin u₀) k
  obtain ⟨h1, h2⟩ := energyNorm_cgIterate_hat_eq hMinv hS g u₀ k
  simpa only [h1, h2] using hbound

/-- **Spectral condition-number PCG convergence bound** in the $S$-energy norm with
$\kappa = \kappa_2(M_{NN}^{-1/2} S M_{NN}^{-1/2})$:
$$\|u_k - S^{-1} g\|_S \le 2 \left(\frac{\sqrt{\kappa_2(\widehat{S})} - 1}
{\sqrt{\kappa_2(\widehat{S})} + 1}\right)^k \|u_0 - S^{-1} g\|_S.$$ -/
theorem energyNorm_preconditionedSchurCgIterate_sub_le_l2CondNumber {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] {Minv S : Matrix V V ℝ} (hMinv : Minv.PosDef) (hS : S.PosDef)
    (g u₀ : EuclideanSpace ℝ V) (k : ℕ) :
    S.energyNorm (preconditionedSchurCgIterate Minv S g u₀ k - S⁻¹.toEuclideanLin g) ≤
      2 * ((Real.sqrt (preconditionedSchurMatrix Minv S).l2CondNumber - 1) /
        (Real.sqrt (preconditionedSchurMatrix Minv S).l2CondNumber + 1)) ^ k *
        S.energyNorm (u₀ - S⁻¹.toEuclideanLin g) := by
  have hbound := Matrix.energyNorm_cgIterate_sub_le_l2CondNumber
    (posDef_preconditionedSchurMatrix hMinv hS)
    ((CFC.sqrt Minv).toEuclideanLin g) ((CFC.sqrt Minv)⁻¹.toEuclideanLin u₀) k
  obtain ⟨h1, h2⟩ := energyNorm_cgIterate_hat_eq hMinv hS g u₀ k
  simpa only [h1, h2] using hbound

end PreconditionedCG

end Papers.arxiv_2605_02670.DomainDecomposition
