module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boon Suan Ho, "The Ferrers bound for
   spanning trees in bipartite graphs", arXiv:2603.17997, https://arxiv.org/abs/2603.17997.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2603_17997.Basic
public import Papers.arxiv_2603_17997.MatrixTreeBridge

import Mathlib.Algebra.Order.Star.Real

/-!
# Bipartite Laplacian Schur Complement and Determinant Reduction

Formalizes the bipartite block decomposition of the graph Laplacian, the Schur complement
`L_X = A - B C⁻¹ Bᵀ` on the left part `X`, its decomposition into neighborhood orthogonal
projections `P_{T_y}`, the characterization of its kernel and eigenvalues, and the rank-one
reduction to the positive definite matrix `M = L_X + (|Y| / |X|) J` (`arXiv:2603.17997`).

## Main declarations

* Bipartite block decomposition: `bipartiteEquiv`, `bipartiteEquiv_apply_inl`,
  `bipartiteEquiv_apply_inr`, `degProd_eq_prod_bipartition`, `biadjMatrix`, `biadjMatrix_def`,
  `biadjMatrix_apply`, `degDiag`, `degDiag_def`, `isUnit_degDiag`,
  `lapMatrix_submatrix_bipartiteEquiv`.
* Schur complement and projection sum: `schurLaplacian`, `schurLaplacian_def`,
  `schurLaplacian_eq_sum_projDiff`.
* Kernel and spectrum of `L_X`: `isSymm_schurLaplacian`, `isHermitian_schurLaplacian`,
  `posSemidef_schurLaplacian`, `dotProduct_schurLaplacian_mulVec`,
  `schurLaplacian_mulVec_ones`, `sum_row_schurLaplacian_eq_zero`,
  `sum_col_schurLaplacian_eq_zero`, `schurLaplacian_mulVec_eq_zero_iff`,
  `ker_schurLaplacian_eq_span_ones`, `rank_schurLaplacian`,
  `eigenvalues₀_schurLaplacian_nonneg`, `eigenvalues₀_schurLaplacian_last_eq_zero`,
  `eigenvalues₀_schurLaplacian_pos`.
* Reduced matrix `M` and determinant reduction: `reducedMatrix`, `reducedMatrix_def`,
  `isSymm_reducedMatrix`, `isHermitian_reducedMatrix`, `posDef_reducedMatrix`,
  `eigenvalues₀_reducedMatrix_pos`, `charpoly_reducedMatrix`,
  `spanningTreeCount_eq_det_reducedMatrix`, `ferrers_bound_iff_det_reducedMatrix_le`,
  `ferrers_bound_eq_iff_det_reducedMatrix_eq`.

## Source correspondence

`ferrers.tex` (Section 2, *The Schur complement on X*):
* Block decomposition of $L(G)$, $A$, $B$, $C$: `bipartiteEquiv`, `biadjMatrix`, `degDiag`,
  `lapMatrix_submatrix_bipartiteEquiv`.
* `\label{eq:L-sumP}`: `schurLaplacian`, `schurLaplacian_eq_sum_projDiff`.
* `\label{lem:kernel}`: `posSemidef_schurLaplacian`, `schurLaplacian_mulVec_ones`,
  `schurLaplacian_mulVec_eq_zero_iff`, `ker_schurLaplacian_eq_span_ones`, `rank_schurLaplacian`,
  `eigenvalues₀_schurLaplacian_nonneg`, `eigenvalues₀_schurLaplacian_last_eq_zero`,
  `eigenvalues₀_schurLaplacian_pos`.
* `\label{prop:reduction}`: `reducedMatrix`,
  `posDef_reducedMatrix`, `eigenvalues₀_reducedMatrix_pos`, `charpoly_reducedMatrix`,
  `spanningTreeCount_eq_det_reducedMatrix`, `ferrers_bound_iff_det_reducedMatrix_le`,
  `ferrers_bound_eq_iff_det_reducedMatrix_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_17997

open scoped BigOperators Matrix

/-! ### 1. Bipartite block decomposition -/

section BipartiteBlock

/-- Equivalence `X ⊕ Y ≃ V` induced by a bipartition `(X, Y)` covering `Finset.univ`. -/
def bipartiteEquiv {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {X Y : Finset V} (hbip : G.IsBipartiteWith X Y) (huniv : X ∪ Y = Finset.univ) :
    X ⊕ Y ≃ V where
  toFun := Sum.elim Subtype.val Subtype.val
  invFun v :=
    if hv : v ∈ X then Sum.inl ⟨v, hv⟩
    else Sum.inr ⟨v, (Finset.mem_union.mp (huniv ▸ Finset.mem_univ v)).resolve_left hv⟩
  left_inv
    | Sum.inl ⟨v, hv⟩ => by simp [hv]
    | Sum.inr ⟨v, hv⟩ => by
        have hnv : v ∉ X := Set.disjoint_right.mp hbip.disjoint hv
        simp [hnv]
  right_inv v := by
    by_cases hv : v ∈ X <;> simp [hv]

/-- Applying `bipartiteEquiv` to `Sum.inl x` returns the underlying vertex `x.1`. -/
@[simp]
theorem bipartiteEquiv_apply_inl {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {X Y : Finset V} (hbip : G.IsBipartiteWith X Y) (huniv : X ∪ Y = Finset.univ) (x : X) :
    bipartiteEquiv hbip huniv (Sum.inl x) = x.1 := rfl

/-- Applying `bipartiteEquiv` to `Sum.inr y` returns the underlying vertex `y.1`. -/
@[simp]
theorem bipartiteEquiv_apply_inr {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {X Y : Finset V} (hbip : G.IsBipartiteWith X Y) (huniv : X ∪ Y = Finset.univ) (y : Y) :
    bipartiteEquiv hbip huniv (Sum.inr y) = y.1 := rfl

/-- Product of all vertex degrees factored over the bipartition `(X, Y)`. -/
theorem degProd_eq_prod_bipartition {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [∀ v, Fintype ↑(G.neighborSet v)] {X Y : Finset V}
    (hbip : G.IsBipartiteWith X Y) (huniv : X ∪ Y = Finset.univ) :
    degProd G = (∏ x : X, G.degree x.1) * (∏ y : Y, G.degree y.1) := by
  rw [degProd_eq_prod_degree]
  simp only [← SimpleGraph.ncard_neighborSet]
  rw [← Equiv.prod_comp (bipartiteEquiv hbip huniv), Fintype.prod_sum_type]
  simp only [bipartiteEquiv_apply_inl, bipartiteEquiv_apply_inr]

/-- Biadjacency matrix `B : Matrix X Y ℝ` with `B x y = 1` when `G.Adj x.1 y.1` and `0`
otherwise. -/
def biadjMatrix {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V) :
    Matrix X Y ℝ :=
  Matrix.of fun x y ↦ if G.Adj x.1 y.1 then 1 else 0

/-- Definitional formula for `biadjMatrix`. -/
theorem biadjMatrix_def {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V) :
    biadjMatrix G X Y = Matrix.of fun x y ↦ if G.Adj x.1 y.1 then 1 else 0 := rfl

/-- Entrywise formula for `biadjMatrix`. -/
@[simp]
theorem biadjMatrix_apply {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V)
    (x : X) (y : Y) :
    biadjMatrix G X Y x y = if G.Adj x.1 y.1 then 1 else 0 := rfl

/-- Diagonal matrix of vertex degrees on a vertex subset `X : Finset V`. -/
def degDiag {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [∀ v, Fintype ↑(G.neighborSet v)] (X : Finset V) : Matrix X X ℝ :=
  Matrix.diagonal fun x : X ↦ (G.degree x.1 : ℝ)

/-- Definitional formula for `degDiag`. -/
theorem degDiag_def {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [∀ v, Fintype ↑(G.neighborSet v)] (X : Finset V) :
    degDiag G X = Matrix.diagonal fun x : X ↦ (G.degree x.1 : ℝ) := rfl

/-- `degDiag G X` is a unit whenever every vertex in `X` has positive degree. -/
theorem isUnit_degDiag {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [∀ v, Fintype ↑(G.neighborSet v)] {X : Finset V} (hdeg : ∀ x ∈ X, 0 < G.degree x) :
    IsUnit (degDiag G X) := by
  rw [degDiag_def, Matrix.isUnit_diagonal, Pi.isUnit_iff]
  intro x
  exact isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (hdeg x.1 x.2).ne')

/-- Block decomposition of the Laplacian matrix `G.lapMatrix ℝ` under `bipartiteEquiv`. -/
theorem lapMatrix_submatrix_bipartiteEquiv {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {X Y : Finset V}
    (hbip : G.IsBipartiteWith X Y) (huniv : X ∪ Y = Finset.univ) :
    (G.lapMatrix ℝ).submatrix (bipartiteEquiv hbip huniv) (bipartiteEquiv hbip huniv) =
      Matrix.fromBlocks (degDiag G X) (-biadjMatrix G X Y) (-(biadjMatrix G X Y)ᵀ)
        (degDiag G Y) := by
  ext (x | y) (x' | y')
  · have hno : ¬G.Adj x.1 x'.1 := fun hadj ↦
      Set.disjoint_left.mp hbip.disjoint x'.2 (hbip.mem_of_mem_adj x.2 hadj)
    rw [Matrix.submatrix_apply, bipartiteEquiv_apply_inl, bipartiteEquiv_apply_inl,
      SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix, SimpleGraph.adjMatrix,
      Matrix.of_apply, Matrix.fromBlocks_apply₁₁, degDiag_def]
    simp only [hno, ↓reduceIte, sub_zero]
    by_cases hxx' : x = x'
    · subst hxx'
      simp [Matrix.diagonal_apply_eq]
    · have hne : x.1 ≠ x'.1 := fun h ↦ hxx' (Subtype.ext h)
      rw [Matrix.diagonal_apply_ne _ hne, Matrix.diagonal_apply_ne _ hxx']
  · have hne : x.1 ≠ y'.1 := fun h ↦ Set.disjoint_left.mp hbip.disjoint x.2 (h ▸ y'.2)
    simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix,
      Matrix.diagonal_apply_ne _ hne]
  · have hne : y.1 ≠ x'.1 := fun h ↦ Set.disjoint_right.mp hbip.disjoint y.2 (h ▸ x'.2)
    simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix,
      Matrix.diagonal_apply_ne _ hne, G.adj_comm]
  · have hno : ¬G.Adj y.1 y'.1 := fun hadj ↦
      Set.disjoint_right.mp hbip.disjoint y'.2 (hbip.mem_of_mem_adj' y.2 hadj.symm)
    rw [Matrix.submatrix_apply, bipartiteEquiv_apply_inr, bipartiteEquiv_apply_inr,
      SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix, SimpleGraph.adjMatrix,
      Matrix.of_apply, Matrix.fromBlocks_apply₂₂, degDiag_def]
    simp only [hno, ↓reduceIte, sub_zero]
    by_cases hyy' : y = y'
    · subst hyy'
      simp [Matrix.diagonal_apply_eq]
    · have hne : y.1 ≠ y'.1 := fun h ↦ hyy' (Subtype.ext h)
      rw [Matrix.diagonal_apply_ne _ hne, Matrix.diagonal_apply_ne _ hyy']

end BipartiteBlock

/-! ### 2. Schur complement `L_X` and projection sum identity -/

section SchurComplement

/-- Schur complement of `G.lapMatrix ℝ` on the left part `X`:
`L_X = degDiag G X - biadjMatrix G X Y * (degDiag G Y)⁻¹ * (biadjMatrix G X Y)ᵀ`. -/
noncomputable def schurLaplacian {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (X Y : Finset V) : Matrix X X ℝ :=
  degDiag G X - biadjMatrix G X Y * (degDiag G Y)⁻¹ * (biadjMatrix G X Y)ᵀ

/-- Definitional formula for `schurLaplacian`. -/
theorem schurLaplacian_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (X Y : Finset V) :
    schurLaplacian G X Y =
      degDiag G X - biadjMatrix G X Y * (degDiag G Y)⁻¹ * (biadjMatrix G X Y)ᵀ := rfl

private lemma degree_pos_right_of_connected {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {X Y : Finset V} (hbip : G.IsBipartiteWith X Y) (hconn : G.Connected)
    (hX : X.Nonempty) : ∀ y ∈ Y, 0 < G.degree y := by
  intro y hy
  rw [← card_nbhdLeft_eq_degree hbip hy]
  exact Finset.card_pos.mpr (nbhdLeft_nonempty_of_connected hbip hconn hX hy)

private lemma degDiag_inv_eq {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {Y : Finset V} (hdeg : ∀ y ∈ Y, 0 < G.degree y) :
    (degDiag G Y)⁻¹ = Matrix.diagonal fun y : Y ↦ (G.degree y.1 : ℝ)⁻¹ := by
  refine Matrix.inv_eq_left_inv ?_
  rw [degDiag_def, Matrix.diagonal_mul_diagonal]
  have h1 : (fun y : Y ↦ (G.degree y.1 : ℝ)⁻¹ * (G.degree y.1 : ℝ)) = fun _ ↦ 1 := by
    ext y
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (hdeg y.1 y.2).ne')
  rw [h1, Matrix.diagonal_one]

/-- Decomposition of the Schur complement `schurLaplacian G X Y` as the sum over `y ∈ Y` of the
neighborhood projections `projDiff (nbhdLeft G X y)`. -/
theorem schurLaplacian_eq_sum_projDiff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Finset V}
    (hbip : G.IsBipartiteWith X Y) (hconn : G.Connected) (hX : X.Nonempty) :
    schurLaplacian G X Y = ∑ y : Y, projDiff (nbhdLeft G X y.1) := by
  have hdegY := degree_pos_right_of_connected hbip hconn hX
  have hinv := degDiag_inv_eq hdegY
  have hdegX : degDiag G X = ∑ y : Y, diagIndicator (nbhdLeft G X y.1) := by
    ext x z
    rw [Matrix.sum_apply, degDiag_def]
    by_cases hxz : x = z
    · subst hxz
      rw [Matrix.diagonal_apply_eq]
      have hcard : G.degree x.1 = ∑ y : Y, (if x ∈ nbhdLeft G X y.1 then 1 else 0) := by
        rw [← G.card_neighborFinset_eq_degree, G.isBipartiteWith_neighborFinset hbip x.2]
        have hbij : (Finset.filter (fun w ↦ G.Adj x.1 w) Y).card =
            (Finset.univ.filter fun y : Y ↦ x ∈ nbhdLeft G X y.1).card := by
          refine Finset.card_bij (fun w hw ↦ ⟨w, (Finset.mem_filter.mp hw).1⟩) ?_
            (fun _ _ _ _ h ↦ congrArg Subtype.val h) ?_
          · intro w hw
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_nbhdLeft]
            exact (Finset.mem_filter.mp hw).2
          · intro y hy
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_nbhdLeft] at hy
            exact ⟨y.1, Finset.mem_filter.mpr ⟨y.2, hy⟩, Subtype.ext rfl⟩
        rw [hbij, Finset.card_filter]
      have hcast := congrArg (Nat.cast : ℕ → ℝ) hcard
      push_cast at hcast
      rw [hcast]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [diagIndicator_apply_same]
    · rw [Matrix.diagonal_apply_ne _ hxz]
      exact (Finset.sum_eq_zero fun y _ ↦ diagIndicator_apply_ne _ hxz).symm
  have hcross : biadjMatrix G X Y * (degDiag G Y)⁻¹ * (biadjMatrix G X Y)ᵀ =
      ∑ y : Y, ((nbhdLeft G X y.1).card : ℝ)⁻¹ • allOnesSubmatrix (nbhdLeft G X y.1) := by
    ext x z
    rw [Matrix.sum_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Matrix.mul_apply]
    have hsingle : (∑ k : Y, biadjMatrix G X Y x k * (degDiag G Y)⁻¹ k y) =
        biadjMatrix G X Y x y * (G.degree y.1 : ℝ)⁻¹ := by
      rw [hinv, Finset.sum_eq_single y]
      · simp
      · intro k _ hky
        simp [Matrix.diagonal_apply_ne _ hky]
      · intro hy
        exact absurd (Finset.mem_univ y) hy
    rw [hsingle, Matrix.transpose_apply, biadjMatrix_apply, biadjMatrix_apply,
      Matrix.smul_apply, smul_eq_mul, allOnesSubmatrix_apply, card_nbhdLeft_eq_degree hbip y.2]
    simp only [mem_nbhdLeft, G.adj_comm z.1 y.1]
    ring
  rw [schurLaplacian_def, hdegX, hcross, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ (projDiff_def _).symm

end SchurComplement

/-! ### 3. Kernel and spectrum of `L_X` -/

section KernelAndSpectrum

/-- `schurLaplacian G X Y` is symmetric. -/
theorem isSymm_schurLaplacian {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (X Y : Finset V) : (schurLaplacian G X Y).IsSymm := by
  rw [schurLaplacian_def]
  refine (Matrix.isSymm_diagonal _).sub ?_
  have hinv : (degDiag G Y)⁻¹ᵀ = (degDiag G Y)⁻¹ := (Matrix.isSymm_diagonal _).inv.eq
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hinv, Matrix.mul_assoc]

/-- `schurLaplacian G X Y` is Hermitian. -/
theorem isHermitian_schurLaplacian {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (X Y : Finset V) : (schurLaplacian G X Y).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_schurLaplacian G X Y)

/-- `schurLaplacian G X Y` is positive semidefinite when `G` is connected bipartite with `X`
nonempty. -/
theorem posSemidef_schurLaplacian {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {X Y : Finset V} (hbip : G.IsBipartiteWith X Y) (hconn : G.Connected)
    (hX : X.Nonempty) : (schurLaplacian G X Y).PosSemidef := by
  rw [schurLaplacian_eq_sum_projDiff hbip hconn hX]
  exact Matrix.posSemidef_sum Finset.univ fun y _ ↦
    posSemidef_projDiff (nbhdLeft_nonempty_of_connected hbip hconn hX y.2)

/-- Quadratic form identity for `schurLaplacian G X Y`:
`u ⬝ᵥ (L_X *ᵥ u) = ∑ y : Y, (P_{T_y} *ᵥ u) ⬝ᵥ (P_{T_y} *ᵥ u)`. -/
theorem dotProduct_schurLaplacian_mulVec {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Finset V}
    (hbip : G.IsBipartiteWith X Y) (hconn : G.Connected) (hX : X.Nonempty) (u : X → ℝ) :
    u ⬝ᵥ (schurLaplacian G X Y *ᵥ u) =
      ∑ y : Y, (projDiff (nbhdLeft G X y.1) *ᵥ u) ⬝ᵥ (projDiff (nbhdLeft G X y.1) *ᵥ u) := by
  rw [schurLaplacian_eq_sum_projDiff hbip hconn hX, Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hT := nbhdLeft_nonempty_of_connected hbip hconn hX y.2
  calc
    u ⬝ᵥ (projDiff (nbhdLeft G X y.1) *ᵥ u)
        = u ⬝ᵥ ((projDiff (nbhdLeft G X y.1) * projDiff (nbhdLeft G X y.1)) *ᵥ u) := by
          rw [projDiff_mul_projDiff hT]
    _ = u ⬝ᵥ (projDiff (nbhdLeft G X y.1) *ᵥ (projDiff (nbhdLeft G X y.1) *ᵥ u)) := by
          rw [Matrix.mulVec_mulVec]
    _ = (u ᵥ* projDiff (nbhdLeft G X y.1)) ⬝ᵥ (projDiff (nbhdLeft G X y.1) *ᵥ u) := by
          rw [Matrix.dotProduct_mulVec]
    _ = (projDiff (nbhdLeft G X y.1) *ᵥ u) ⬝ᵥ (projDiff (nbhdLeft G X y.1) *ᵥ u) := by
          rw [← Matrix.mulVec_transpose, (isSymm_projDiff _).eq]

/-- `schurLaplacian G X Y` annihilates the all-ones vector on `X`. -/
theorem schurLaplacian_mulVec_ones {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {X Y : Finset V} (hbip : G.IsBipartiteWith X Y) (hconn : G.Connected)
    (hX : X.Nonempty) : schurLaplacian G X Y *ᵥ onesVec X = 0 := by
  rw [schurLaplacian_eq_sum_projDiff hbip hconn hX, Matrix.sum_mulVec]
  exact Finset.sum_eq_zero fun y _ ↦
    projDiff_mulVec_ones (nbhdLeft_nonempty_of_connected hbip hconn hX y.2)

/-- Every row of `schurLaplacian G X Y` sums to `0`. -/
theorem sum_row_schurLaplacian_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Finset V}
    (hbip : G.IsBipartiteWith X Y) (hconn : G.Connected) (hX : X.Nonempty) (x : X) :
    ∑ z : X, schurLaplacian G X Y x z = 0 := by
  have h := congrFun (schurLaplacian_mulVec_ones hbip hconn hX) x
  simpa [Matrix.mulVec, dotProduct] using h

/-- Every column of `schurLaplacian G X Y` sums to `0`. -/
theorem sum_col_schurLaplacian_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Finset V}
    (hbip : G.IsBipartiteWith X Y) (hconn : G.Connected) (hX : X.Nonempty) (z : X) :
    ∑ x : X, schurLaplacian G X Y x z = 0 := by
  have hsymm := isSymm_schurLaplacian G X Y
  have hrow := sum_row_schurLaplacian_eq_zero hbip hconn hX z
  refine (Finset.sum_congr rfl fun x _ ↦ ?_).trans hrow
  have hxz := congrFun (congrFun hsymm.eq z) x
  simpa [Matrix.transpose_apply] using hxz

/-- Kernel characterization of `schurLaplacian G X Y`: `L_X *ᵥ u = 0` iff `u` is a scalar
multiple of `onesVec X`. -/
theorem schurLaplacian_mulVec_eq_zero_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Finset V}
    (hbip : G.IsBipartiteWith X Y) (huniv : X ∪ Y = Finset.univ) (hconn : G.Connected)
    (hX : X.Nonempty) (u : X → ℝ) :
    schurLaplacian G X Y *ᵥ u = 0 ↔ u ∈ Submodule.span ℝ {onesVec X} := by
  constructor
  · intro hu
    let e := bipartiteEquiv hbip huniv
    let B := biadjMatrix G X Y
    let C := degDiag G Y
    have hC : IsUnit C := isUnit_degDiag (degree_pos_right_of_connected hbip hconn hX)
    let v : Y → ℝ := C⁻¹ *ᵥ (Bᵀ *ᵥ u)
    let uv : X ⊕ Y → ℝ := Sum.elim u v
    have huv : Matrix.fromBlocks (degDiag G X) (-B) (-Bᵀ) C *ᵥ uv = 0 := by
      ext (x | y)
      · rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Pi.zero_apply]
        have h1 : (∑ x' : X, Matrix.fromBlocks (degDiag G X) (-B) (-Bᵀ) C (Sum.inl x)
            (Sum.inl x') * uv (Sum.inl x')) = (degDiag G X *ᵥ u) x := by
          simp [Matrix.mulVec, dotProduct, uv]
        have h2 : (∑ y' : Y, Matrix.fromBlocks (degDiag G X) (-B) (-Bᵀ) C (Sum.inl x)
            (Sum.inr y') * uv (Sum.inr y')) = -((B * C⁻¹ * Bᵀ) *ᵥ u) x := by
          simp only [Matrix.fromBlocks_apply₁₂, Matrix.neg_apply, neg_mul,
            Finset.sum_neg_distrib, uv, Sum.elim_inr, v, Matrix.mul_assoc,
            ← Matrix.mulVec_mulVec]
          rfl
        rw [h1, h2, ← sub_eq_add_neg, ← Pi.sub_apply, ← Matrix.sub_mulVec]
        exact congrFun hu x
      · rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Pi.zero_apply]
        have h1 : (∑ x' : X, Matrix.fromBlocks (degDiag G X) (-B) (-Bᵀ) C (Sum.inr y)
            (Sum.inl x') * uv (Sum.inl x')) = -(Bᵀ *ᵥ u) y := by
          simp [Matrix.mulVec, dotProduct, uv]
        have h2 : (∑ y' : Y, Matrix.fromBlocks (degDiag G X) (-B) (-Bᵀ) C (Sum.inr y)
            (Sum.inr y') * uv (Sum.inr y')) = (Bᵀ *ᵥ u) y := by
          have hCmul : C * C⁻¹ = 1 :=
            Matrix.mul_nonsing_inv C ((Matrix.isUnit_iff_isUnit_det C).mp hC)
          have hCvec : C *ᵥ v = Bᵀ *ᵥ u := by
            rw [show v = C⁻¹ *ᵥ (Bᵀ *ᵥ u) from rfl, Matrix.mulVec_mulVec, hCmul, Matrix.one_mulVec]
          simpa [Matrix.mulVec, dotProduct, uv] using congrFun hCvec y
        rw [h1, h2, neg_add_cancel]
    have hLsub : (G.lapMatrix ℝ).submatrix e e *ᵥ uv = 0 := by
      rw [lapMatrix_submatrix_bipartiteEquiv G hbip huniv]
      exact huv
    have hL : G.lapMatrix ℝ *ᵥ (uv ∘ e.symm) = 0 := by
      ext w
      have hpt := congrFun hLsub (e.symm w)
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Pi.zero_apply] at hpt ⊢
      rw [← Equiv.sum_comp e fun w' : V ↦ G.lapMatrix ℝ w w' * (uv ∘ e.symm) w']
      simpa [e.apply_symm_apply] using hpt
    have hreach := G.lapMatrix_mulVec_eq_zero_iff_forall_reachable.mp hL
    obtain ⟨x₀, hx₀⟩ := hX
    rw [Submodule.mem_span_singleton]
    refine ⟨u ⟨x₀, hx₀⟩, ?_⟩
    ext x
    have hval := hreach x₀ x.1 (hconn x₀ x.1)
    have h1 : e.symm x₀ = Sum.inl ⟨x₀, hx₀⟩ := e.symm_apply_eq.mpr rfl
    have h2 : e.symm x.1 = Sum.inl x := e.symm_apply_eq.mpr rfl
    simp only [Function.comp_apply, h1, h2, uv, Sum.elim_inl] at hval
    simp [hval]
  · intro hu
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
    rw [Matrix.mulVec_smul, schurLaplacian_mulVec_ones hbip hconn hX, smul_zero]

/-- Kernel submodule characterization: `ker L_X.mulVecLin = span {1}`. -/
theorem ker_schurLaplacian_eq_span_ones {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Finset V}
    (hbip : G.IsBipartiteWith X Y) (huniv : X ∪ Y = Finset.univ) (hconn : G.Connected)
    (hX : X.Nonempty) :
    LinearMap.ker (schurLaplacian G X Y).mulVecLin = Submodule.span ℝ {onesVec X} := by
  ext u
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  exact schurLaplacian_mulVec_eq_zero_iff hbip huniv hconn hX u

/-- Rank-nullity identity for `schurLaplacian G X Y`: `rank L_X + 1 = |X|`. -/
theorem rank_schurLaplacian {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {X Y : Finset V} (hbip : G.IsBipartiteWith X Y)
    (huniv : X ∪ Y = Finset.univ) (hconn : G.Connected) (hX : X.Nonempty) :
    (schurLaplacian G X Y).rank + 1 = Fintype.card X := by
  obtain ⟨x₀, hx₀⟩ := hX
  have hones : onesVec X ≠ 0 := fun h ↦ one_ne_zero (congrFun h ⟨x₀, hx₀⟩)
  have hker : Module.finrank ℝ (LinearMap.ker (schurLaplacian G X Y).mulVecLin) = 1 := by
    rw [ker_schurLaplacian_eq_span_ones hbip huniv hconn ⟨x₀, hx₀⟩, finrank_span_singleton hones]
  have hrn := (schurLaplacian G X Y).mulVecLin.finrank_range_add_finrank_ker
  change (schurLaplacian G X Y).rank +
      Module.finrank ℝ (LinearMap.ker (schurLaplacian G X Y).mulVecLin) =
      Module.finrank ℝ (X → ℝ) at hrn
  rw [hker, Module.finrank_fintype_fun_eq_card] at hrn
  exact hrn

/-- Every eigenvalue of `schurLaplacian G X Y` is nonnegative. -/
theorem eigenvalues₀_schurLaplacian_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Finset V}
    (hbip : G.IsBipartiteWith X Y) (hconn : G.Connected) (hX : X.Nonempty)
    (i : Fin (Fintype.card X)) :
    0 ≤ (isHermitian_schurLaplacian G X Y).eigenvalues₀ i := by
  let hL := isHermitian_schurLaplacian G X Y
  let e : Fin (Fintype.card X) ≃ X := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card X))
  have heq : hL.eigenvalues₀ i = hL.eigenvalues (e i) := by
    simp [Matrix.IsHermitian.eigenvalues, e]
  rw [heq]
  exact (posSemidef_schurLaplacian hbip hconn hX).eigenvalues_nonneg (e i)

private lemma card_nonzero_eigenvalues₀ {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    Fintype.card {i : Fin (Fintype.card n) // hA.eigenvalues₀ i ≠ 0} = A.rank := by
  let e : Fin (Fintype.card n) ≃ n := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  rw [hA.rank_eq_card_non_zero_eigs]
  refine Fintype.card_congr ⟨fun i ↦ ⟨e i.1, ?_⟩, fun j ↦ ⟨e.symm j.1, ?_⟩, ?_, ?_⟩
  · simpa [Matrix.IsHermitian.eigenvalues, e] using i.2
  · simpa [Matrix.IsHermitian.eigenvalues, e] using j.2
  · intro i; ext; simp
  · intro j; ext; simp

/-- The smallest eigenvalue of `schurLaplacian G X Y` (at index `|X| - 1`) is `0`. -/
theorem eigenvalues₀_schurLaplacian_last_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Finset V}
    (hbip : G.IsBipartiteWith X Y) (huniv : X ∪ Y = Finset.univ) (hconn : G.Connected)
    (hX : X.Nonempty) :
    (isHermitian_schurLaplacian G X Y).eigenvalues₀
      ⟨Fintype.card X - 1, Nat.sub_lt (Fintype.card_pos_iff.mpr hX.coe_sort) Nat.zero_lt_one⟩ =
      0 := by
  let hL := isHermitian_schurLaplacian G X Y
  have hpos : 0 < Fintype.card X := Fintype.card_pos_iff.mpr hX.coe_sort
  let last : Fin (Fintype.card X) := ⟨Fintype.card X - 1, Nat.sub_lt hpos Nat.zero_lt_one⟩
  by_contra hne
  have hlast_pos : 0 < hL.eigenvalues₀ last :=
    lt_of_le_of_ne (eigenvalues₀_schurLaplacian_nonneg hbip hconn hX last) (Ne.symm hne)
  have hall : ∀ i : Fin (Fintype.card X), hL.eigenvalues₀ i ≠ 0 := fun i ↦ by
    have hle : i ≤ last := Fin.le_def.mpr (Nat.le_sub_one_of_lt i.isLt)
    exact (lt_of_lt_of_le hlast_pos (hL.eigenvalues₀_antitone hle)).ne'
  have hcard : Fintype.card {i : Fin (Fintype.card X) // hL.eigenvalues₀ i ≠ 0} =
      Fintype.card X := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
    have hzero : Fintype.card {i : Fin (Fintype.card X) // hL.eigenvalues₀ i = 0} = 0 :=
      Fintype.card_eq_zero_iff.mpr ⟨fun i ↦ absurd i.2 (hall i.1)⟩
    simp only [hzero, Nat.sub_zero]
  have hrank := rank_schurLaplacian hbip huniv hconn hX
  rw [← card_nonzero_eigenvalues₀ hL, hcard] at hrank
  omega

/-- All eigenvalues of `schurLaplacian G X Y` other than the last one are strictly positive. -/
theorem eigenvalues₀_schurLaplacian_pos {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Finset V}
    (hbip : G.IsBipartiteWith X Y) (huniv : X ∪ Y = Finset.univ) (hconn : G.Connected)
    (hX : X.Nonempty) {i : Fin (Fintype.card X)} (hi : i.val < Fintype.card X - 1) :
    0 < (isHermitian_schurLaplacian G X Y).eigenvalues₀ i := by
  let hL := isHermitian_schurLaplacian G X Y
  by_contra hle
  push Not at hle
  have hi0 : hL.eigenvalues₀ i = 0 :=
    le_antisymm hle (eigenvalues₀_schurLaplacian_nonneg hbip hconn hX i)
  have hvanish : ∀ j : Fin (Fintype.card X), i ≤ j → hL.eigenvalues₀ j = 0 := fun j hij ↦
    le_antisymm ((hL.eigenvalues₀_antitone hij).trans_eq hi0)
      (eigenvalues₀_schurLaplacian_nonneg hbip hconn hX j)
  let f : {j : Fin (Fintype.card X) // hL.eigenvalues₀ j ≠ 0} → Fin i.val := fun j ↦
    ⟨j.1.val, by
      by_contra hge
      push Not at hge
      exact j.2 (hvanish j.1 (Fin.le_def.mpr hge))⟩
  have hfinj : Function.Injective f := fun a b hab ↦
    Subtype.ext (Fin.ext (Fin.mk.inj hab))
  have hle_card := Fintype.card_le_of_injective f hfinj
  rw [Fintype.card_fin, card_nonzero_eigenvalues₀ hL] at hle_card
  have hrank := rank_schurLaplacian hbip huniv hconn hX
  omega

end KernelAndSpectrum

/-! ### 4. Reduced matrix `M` and determinant reduction -/

section ReducedMatrix

/-- Positive definite rank-one perturbation `M = L_X + (|Y| / |X|) J` on `X`. -/
noncomputable def reducedMatrix {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (X Y : Finset V) : Matrix X X ℝ :=
  schurLaplacian G X Y + ((Y.card : ℝ) / (X.card : ℝ)) • allOnesMatrix X

/-- Definitional formula for `reducedMatrix`. -/
theorem reducedMatrix_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (X Y : Finset V) :
    reducedMatrix G X Y =
      schurLaplacian G X Y + ((Y.card : ℝ) / (X.card : ℝ)) • allOnesMatrix X := rfl

/-- `reducedMatrix G X Y` is symmetric. -/
theorem isSymm_reducedMatrix {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (X Y : Finset V) : (reducedMatrix G X Y).IsSymm := by
  rw [reducedMatrix_def]
  have hJ : (allOnesMatrix X).IsSymm := by ext x z; rfl
  exact (isSymm_schurLaplacian G X Y).add (hJ.smul _)

/-- `reducedMatrix G X Y` is Hermitian. -/
theorem isHermitian_reducedMatrix {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (X Y : Finset V) : (reducedMatrix G X Y).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_reducedMatrix G X Y)

/-- `reducedMatrix G X Y` is positive definite when `G` is connected bipartite with nonempty
parts `X` and `Y`. -/
theorem posDef_reducedMatrix {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {X Y : Finset V} (hbip : G.IsBipartiteWith X Y)
    (huniv : X ∪ Y = Finset.univ) (hconn : G.Connected) (hX : X.Nonempty) (hY : Y.Nonempty) :
    (reducedMatrix G X Y).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_reducedMatrix G X Y) fun u hu ↦ ?_
  have hL_psd := posSemidef_schurLaplacian hbip hconn hX
  have hL_nn : 0 ≤ u ⬝ᵥ (schurLaplacian G X Y *ᵥ u) := by
    simpa only [star_trivial] using hL_psd.dotProduct_mulVec_nonneg u
  have hJ_quad : u ⬝ᵥ (allOnesMatrix X *ᵥ u) = (∑ x : X, u x) ^ 2 := by
    rw [allOnesMatrix_mulVec, dotProduct_smul, smul_eq_mul, sq]
    congr 1
    simp [dotProduct]
  have hc_pos : 0 < (Y.card : ℝ) / (X.card : ℝ) :=
    div_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr hY))
      (Nat.cast_pos.mpr (Finset.card_pos.mpr hX))
  have hM_quad : star u ⬝ᵥ (reducedMatrix G X Y *ᵥ u) =
      u ⬝ᵥ (schurLaplacian G X Y *ᵥ u) + ((Y.card : ℝ) / (X.card : ℝ)) * (∑ x : X, u x) ^ 2 := by
    rw [star_trivial, reducedMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul, hJ_quad]
  rw [hM_quad]
  have hsq_nn : 0 ≤ ((Y.card : ℝ) / (X.card : ℝ)) * (∑ x : X, u x) ^ 2 :=
    mul_nonneg hc_pos.le (sq_nonneg _)
  by_contra hle
  push Not at hle
  have hL0 : u ⬝ᵥ (schurLaplacian G X Y *ᵥ u) = 0 := by linarith
  have hJ0 : ((Y.card : ℝ) / (X.card : ℝ)) * (∑ x : X, u x) ^ 2 = 0 := by linarith
  have hLu : schurLaplacian G X Y *ᵥ u = 0 :=
    hL_psd.dotProduct_mulVec_zero_iff.mp (by simpa only [star_trivial] using hL0)
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp
    ((schurLaplacian_mulVec_eq_zero_iff hbip huniv hconn hX u).mp hLu)
  have hsum0 : ∑ x : X, (c • onesVec X) x = 0 := by
    have hsq0 : (∑ x : X, (c • onesVec X) x) ^ 2 = 0 :=
      (mul_eq_zero.mp hJ0).resolve_left hc_pos.ne'
    exact sq_eq_zero_iff.mp hsq0
  have hc0 : c = 0 := by
    simp only [Pi.smul_apply, smul_eq_mul, onesVec_apply, mul_one, Finset.sum_const,
      Finset.card_univ, Fintype.card_coe, nsmul_eq_mul] at hsum0
    exact (mul_eq_zero.mp hsum0).resolve_left
      (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hX).ne')
  exact hu (by simp [hc0])

/-- Every eigenvalue of `reducedMatrix G X Y` is strictly positive. -/
theorem eigenvalues₀_reducedMatrix_pos {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Finset V} (hbip : G.IsBipartiteWith X Y)
    (huniv : X ∪ Y = Finset.univ) (hconn : G.Connected) (hX : X.Nonempty) (hY : Y.Nonempty)
    (i : Fin (Fintype.card X)) :
    0 < (isHermitian_reducedMatrix G X Y).eigenvalues₀ i := by
  let hM := isHermitian_reducedMatrix G X Y
  let e : Fin (Fintype.card X) ≃ X := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card X))
  have heq : hM.eigenvalues₀ i = hM.eigenvalues (e i) := by
    simp [Matrix.IsHermitian.eigenvalues, e]
  rw [heq]
  exact (posDef_reducedMatrix hbip huniv hconn hX hY).eigenvalues_pos (e i)

/-- Characteristic polynomial relation between `reducedMatrix G X Y` and `schurLaplacian G X Y`. -/
theorem charpoly_reducedMatrix {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {X Y : Finset V} (hbip : G.IsBipartiteWith X Y)
    (hconn : G.Connected) (hX : X.Nonempty) :
    Polynomial.X * (reducedMatrix G X Y).charpoly =
      (Polynomial.X - Polynomial.C (Y.card : ℝ)) * (schurLaplacian G X Y).charpoly := by
  have : Nonempty X := hX.coe_sort
  have hXne : (X.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hX).ne'
  have hch := charpoly_add_smul_allOnes_of_sum_zero
    (sum_row_schurLaplacian_eq_zero hbip hconn hX)
    (sum_col_schurLaplacian_eq_zero hbip hconn hX)
    ((Y.card : ℝ) / (X.card : ℝ))
  have hcard : (Fintype.card X : ℝ) * ((Y.card : ℝ) / (X.card : ℝ)) = (Y.card : ℝ) := by
    rw [Fintype.card_coe, mul_div_cancel₀ _ hXne]
  rw [hcard] at hch
  simpa only [reducedMatrix_def, allOnesMatrix_def] using hch

/-- Determinant reduction formula relating the spanning-tree count `spanningTreeCount G` to
`(reducedMatrix G X Y).det`. -/
theorem spanningTreeCount_eq_det_reducedMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Finset V} (hbip : G.IsBipartiteWith X Y)
    (huniv : X ∪ Y = Finset.univ) (hconn : G.Connected) (hX : X.Nonempty) (hY : Y.Nonempty) :
    (spanningTreeCount G : ℝ) =
      ((∏ y : Y, (G.degree y.1 : ℝ)) / ((X.card : ℝ) * (Y.card : ℝ))) *
        (reducedMatrix G X Y).det := by
  have ⟨x₀, hx₀⟩ := hX
  let x₀' : X := ⟨x₀, hx₀⟩
  let X' := {x : X // x ≠ x₀'}
  let V' := {v : V // v ≠ x₀}
  have : Nonempty X := ⟨x₀'⟩
  let e := bipartiteEquiv hbip huniv
  let e' : X' ⊕ Y ≃ V' :=
    { toFun := Sum.elim
        (fun x ↦ ⟨x.1.1, fun h ↦ x.2 (Subtype.ext h)⟩)
        (fun y ↦ ⟨y.1, fun h ↦ Set.disjoint_left.mp hbip.disjoint hx₀ (h ▸ y.2)⟩)
      invFun := fun v ↦
        match h : e.symm v.1 with
        | Sum.inl x => Sum.inl ⟨x, fun hx ↦ v.2 (by
            have hv := e.symm_apply_eq.mp h
            rw [hx] at hv
            exact hv)⟩
        | Sum.inr y => Sum.inr y
      left_inv := fun z ↦ by
        rcases z with ⟨x, hx⟩ | y
        · dsimp only
          split
          · rename_i x₁ h
            have h1 : x.1 = x₁.1 := e.symm_apply_eq.mp h
            exact congrArg Sum.inl (Subtype.ext (Subtype.ext h1.symm))
          · rename_i y h
            have h1 : x.1 = y.1 := e.symm_apply_eq.mp h
            exact absurd (h1 ▸ y.2) (Set.disjoint_left.mp hbip.disjoint x.2)
        · dsimp only
          split
          · rename_i x h
            have h1 : y.1 = x.1 := e.symm_apply_eq.mp h
            exact absurd (h1 ▸ x.2) (Set.disjoint_right.mp hbip.disjoint y.2)
          · rename_i y₁ h
            have h1 : y.1 = y₁.1 := e.symm_apply_eq.mp h
            exact congrArg Sum.inr (Subtype.ext h1.symm)
      right_inv := fun v ↦ by
        dsimp only
        split
        · rename_i x h
          ext
          exact (e.symm_apply_eq.mp h).symm
        · rename_i y h
          ext
          exact (e.symm_apply_eq.mp h).symm }
  have hcomp : (Subtype.val : V' → V) ∘ e' = e ∘ Sum.map (Subtype.val : X' → X) id := by
    ext z
    rcases z with x | y <;> rfl
  have hsub_eq : ((G.lapMatrix ℝ).submatrix (Subtype.val : V' → V) Subtype.val).submatrix e' e' =
      Matrix.fromBlocks ((degDiag G X).submatrix (Subtype.val : X' → X) Subtype.val)
        ((-biadjMatrix G X Y).submatrix (Subtype.val : X' → X) id)
        ((-(biadjMatrix G X Y)ᵀ).submatrix id (Subtype.val : X' → X))
        (degDiag G Y) := by
    rw [Matrix.submatrix_submatrix, hcomp, ← Matrix.submatrix_submatrix,
      lapMatrix_submatrix_bipartiteEquiv G hbip huniv]
    ext (x | y) (x' | y') <;> rfl
  have hdegY := degree_pos_right_of_connected hbip hconn hX
  have hCY : IsUnit (degDiag G Y) := isUnit_degDiag hdegY
  have hschur_sub :
      (degDiag G X).submatrix (Subtype.val : X' → X) Subtype.val -
        (-biadjMatrix G X Y).submatrix (Subtype.val : X' → X) id * (degDiag G Y)⁻¹ *
          (-(biadjMatrix G X Y)ᵀ).submatrix id (Subtype.val : X' → X) =
        (schurLaplacian G X Y).submatrix (Subtype.val : X' → X) Subtype.val := by
    ext x₁ x₂
    simp only [schurLaplacian_def, Matrix.sub_apply, Matrix.submatrix_apply, Matrix.mul_apply,
      Matrix.neg_apply, id_eq, neg_mul, mul_neg, Finset.sum_neg_distrib, neg_neg]
  have hdet_C : (degDiag G Y).det = ∏ y : Y, (G.degree y.1 : ℝ) := by
    rw [degDiag_def, Matrix.det_diagonal]
  have htau : (spanningTreeCount G : ℝ) =
      (∏ y : Y, (G.degree y.1 : ℝ)) * (schurLaplacian G X Y).adjugate x₀' x₀' := by
    rw [spanningTreeCount_def, ← kirchhoff_matrix_tree G x₀,
      ← Matrix.det_submatrix_equiv_self e', hsub_eq, schur_complement_det hCY,
      hschur_sub, det_submatrix_ne_eq_adjugate, hdet_C]
  have hM_det := det_add_smul_allOnes_eq_of_sum_zero
    (sum_row_schurLaplacian_eq_zero hbip hconn hX)
    (sum_col_schurLaplacian_eq_zero hbip hconn hX)
    ((Y.card : ℝ) / (X.card : ℝ)) x₀'
  have hM_eq : schurLaplacian G X Y +
      ((Y.card : ℝ) / (X.card : ℝ)) • Matrix.of (fun _ _ : X ↦ (1 : ℝ)) =
      reducedMatrix G X Y := by
    rw [reducedMatrix_def, allOnesMatrix_def]
  rw [hM_eq, Fintype.card_coe] at hM_det
  have hXne : (X.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hX).ne'
  have hYne : (Y.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hY).ne'
  have hden : (X.card : ℝ) * (Y.card : ℝ) ≠ 0 := mul_ne_zero hXne hYne
  have hM_det' : (reducedMatrix G X Y).det =
      ((X.card : ℝ) * (Y.card : ℝ)) * (schurLaplacian G X Y).adjugate x₀' x₀' := by
    rw [hM_det]
    field_simp [hXne]
  rw [htau, hM_det']
  field_simp [hden]

private lemma ferrersInvariant_eq_factor_mul_prod {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [∀ v, Fintype ↑(G.neighborSet v)] {X Y : Finset V}
    (hbip : G.IsBipartiteWith X Y) (huniv : X ∪ Y = Finset.univ) :
    ferrersInvariant G X Y =
      ((∏ y : Y, (G.degree y.1 : ℝ)) / ((X.card : ℝ) * (Y.card : ℝ))) *
        ∏ x : X, (G.degree x.1 : ℝ) := by
  rw [ferrersInvariant_def, degProd_eq_prod_bipartition hbip huniv]
  push_cast
  ring

private lemma factor_pos {V : Type*} {G : SimpleGraph V}
    [∀ v, Fintype ↑(G.neighborSet v)] {X Y : Finset V} (hbip : G.IsBipartiteWith X Y)
    (hconn : G.Connected) (hX : X.Nonempty) (hY : Y.Nonempty) :
    0 < (∏ y : Y, (G.degree y.1 : ℝ)) / ((X.card : ℝ) * (Y.card : ℝ)) := by
  have hnt := nontrivial_of_isBipartiteWith_nonempty hbip hX hY
  have hnum : 0 < ∏ y : Y, (G.degree y.1 : ℝ) :=
    Finset.prod_pos fun y _ ↦ Nat.cast_pos.mpr (degree_pos_of_connected hconn hnt y.1)
  have hden : 0 < (X.card : ℝ) * (Y.card : ℝ) :=
    mul_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr hX))
      (Nat.cast_pos.mpr (Finset.card_pos.mpr hY))
  exact div_pos hnum hden

/-- Equivalence between Ehrenborg's spanning-tree bound and the determinant inequality on
`reducedMatrix G X Y`. -/
theorem ferrers_bound_iff_det_reducedMatrix_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Finset V} (hbip : G.IsBipartiteWith X Y)
    (huniv : X ∪ Y = Finset.univ) (hconn : G.Connected) (hX : X.Nonempty) (hY : Y.Nonempty) :
    (spanningTreeCount G : ℝ) ≤ ferrersInvariant G X Y ↔
      (reducedMatrix G X Y).det ≤ ∏ x : X, (G.degree x.1 : ℝ) := by
  rw [spanningTreeCount_eq_det_reducedMatrix hbip huniv hconn hX hY,
    ferrersInvariant_eq_factor_mul_prod hbip huniv]
  exact mul_le_mul_iff_right₀ (factor_pos hbip hconn hX hY)

/-- Equivalence between equality in Ehrenborg's spanning-tree bound and determinant equality on
`reducedMatrix G X Y`. -/
theorem ferrers_bound_eq_iff_det_reducedMatrix_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Finset V} (hbip : G.IsBipartiteWith X Y)
    (huniv : X ∪ Y = Finset.univ) (hconn : G.Connected) (hX : X.Nonempty) (hY : Y.Nonempty) :
    (spanningTreeCount G : ℝ) = ferrersInvariant G X Y ↔
      (reducedMatrix G X Y).det = ∏ x : X, (G.degree x.1 : ℝ) := by
  rw [spanningTreeCount_eq_det_reducedMatrix hbip huniv hconn hX hY,
    ferrersInvariant_eq_factor_mul_prod hbip huniv]
  exact mul_right_inj' (factor_pos hbip hconn hX hY).ne'

end ReducedMatrix

end Papers.arxiv_2603_17997
