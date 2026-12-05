module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Metrose Metsidik,
   "A Unified Spectral Framework for Weighted Adjacency-Degree Matrices of Dendrimer and Bethe
   Trees", arXiv:2610.10107 (v1), https://arxiv.org/abs/2610.10107. Original paper copyright (c)
   2026 Metrose Metsidik, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.BranchingNumber.TreeStructure
public import PaperLib.Combinatorics.SpectralGraph.NormalizedLaplacian
public import PaperLib.Combinatorics.SpectralGraph.SignlessLaplacian
public import PaperLib.Combinatorics.WeightedSpectrum.DegreeWeighted
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.Polynomial.Chebyshev

import Mathlib.Data.Set.Card

/-!
# Weighted Adjacency-Degree Matrices, Tree Recurrence Polynomials, and Dendrimer and Bethe Trees

This module formalizes Section 2 of `arXiv:2610.10107v1`:

1. **Weighted adjacency-degree matrix $A_{fg}(G)$**: `SimpleGraph.weightedAdjDegMatrix`, its
   diagonal-plus-weighted-adjacency decomposition, symmetry, Hermitianness, trace, isomorphism
   invariance, and all thirteen classical matrix specializations (`SimpleGraph.normLapWeight`,
   `SimpleGraph.aAlphaMatrix`, and `SimpleGraph.weightedAdjDegMatrix_*`).
2. **Tree recurrence polynomial sequence $P_{fg,n}$ and Chebyshev-II formulas**:
   `SimpleGraph.treeRecPoly`, its classical specializations, monicity and exact degree, complex and
   real characteristic-root closed forms (`SimpleGraph.treeRecCharRootPos`,
   `SimpleGraph.treeRecCharRootNeg`), Chebyshev-II reductions, and the alternating monomial sum
   `Polynomial.Chebyshev.U_eq_sum_monomial`.
3. **Canonical dendrimer trees $D_{n,k}$, Bethe trees $B_{n,k}$, and level parameters**:
   `SimpleGraph.dendrimerTree` and `SimpleGraph.betheTree`, finiteness and decidable adjacency
   instances, tree structure, exact vertex degrees, level cardinalities, bottom-up counts $N_s$ and
   $N'_s$, level ratios $m_s$ and $m'_s$, consecutive level differences, and vertex/edge counts.

## Main declarations

- **Weighted adjacency-degree matrices (`SimpleGraph`)**: `weightedAdjDegMatrix`,
  `weightedAdjDegMatrix_eq_diagonal_add_weightedAdjMatrix`, `isSymm_weightedAdjDegMatrix`,
  `isHermitian_weightedAdjDegMatrix`, `trace_weightedAdjDegMatrix`,
  `Iso.weightedAdjDegMatrix_reindex`, `Iso.charpoly_weightedAdjDegMatrix_eq`,
  `weightedAdjDegMatrix_zero`, `weightedAdjDegMatrix_one`, `weightedAdjDegMatrix_degMatrix`,
  `weightedAdjDegMatrix_adjMatrix`, `weightedAdjDegMatrix_const_one_zero`,
  `weightedAdjDegMatrix_lapMatrix`, `weightedAdjDegMatrix_signlessLapMatrix`, `normLapWeight`,
  `weightedAdjDegMatrix_normLapMatrix`, `weightedAdjDegMatrix_randic`, `weightedAdjDegMatrix_abc`,
  `weightedAdjDegMatrix_sombor`, `aAlphaMatrix`,
  `aAlphaMatrix_eq_smul_degMatrix_add_smul_adjMatrix`, `aAlphaMatrix_zero`, `aAlphaMatrix_half`,
  `aAlphaMatrix_one`, `weightedAdjDegMatrix_weightedAdjMatrix`, `weightedAdjDegMatrix_diagonal`.
- **Tree recurrence polynomials and Chebyshev-II expansions (`SimpleGraph`,
  `Polynomial.Chebyshev`)**: `treeRecPoly`, `monic_treeRecPoly`, `natDegree_treeRecPoly`,
  `treeRecPoly_ne_zero`, `lapTreeRecPoly`, `treeRecPoly_neg_one_id_eq_lapTreeRecPoly`,
  `adjTreeRecPoly`, `aAlphaTreeRecPoly`, `abcTreeRecPoly`, `randicTreeRecPoly`,
  `treeRecCharRootPos`, `treeRecCharRootNeg`, `treeRecCharRootPos_add_neg`,
  `treeRecCharRootPos_mul_neg`, `treeRecCharRootPos_eq_neg_iff`,
  `eval_treeRecPoly_of_charRoot_ne`, `eval_treeRecPoly_of_four_mul_lt_sq`,
  `eval_treeRecPoly_of_disc_eq_zero`, `eval_treeRecPoly_of_charRoot_eq_ne_zero`,
  `eval_treeRecPoly_eq_zero_of_charRoot_eq_zero`, `treeRecPoly_eq_chebyshevU`,
  `lapTreeRecPoly_eq_chebyshevU`, `eval_lapTreeRecPoly_eq_chebyshevU`,
  `Polynomial.Chebyshev.U_eq_sum_monomial`, `Polynomial.Chebyshev.U_eval_eq_sum_monomial`.
- **Dendrimer trees, Bethe trees, degrees, and level parameters (`SimpleGraph`)**:
  `dendrimerBranching`, `betheBranching`, `DendrimerVertex`, `dendrimerTree`, `BetheVertex`,
  `betheTree`, `isTree_dendrimerTree`, `isTree_betheTree`, `degree_dendrimerTree_of_lt`,
  `degree_dendrimerTree_of_eq`, `degree_betheTree_of_eq_zero`, `degree_betheTree_of_pos_of_lt`,
  `degree_betheTree_of_eq`, `dendrimerLevelCard`, `dendrimerBottomLevelCount`,
  `dendrimerLevelRatio`, `betheLevelCard`, `betheBottomLevelCount`, `betheLevelRatio`,
  `card_dendrimerVertex`, `card_betheVertex`, `card_edgeFinset_dendrimerTree_add_one`,
  `card_edgeFinset_betheTree_add_one`.

## Source correspondence

Corresponds to Section 2 of `arXiv:2610.10107v1`:
- Section 2.1 (`\label{def:weighted-adj}`, `\label{tab:special-cases}`):
  `SimpleGraph.weightedAdjDegMatrix`, `SimpleGraph.normLapWeight`, `SimpleGraph.aAlphaMatrix`, and
  the thirteen specialization identities `SimpleGraph.weightedAdjDegMatrix_*` and
  `SimpleGraph.aAlphaMatrix_*`.
- Section 2.2 (`\label{def:Pfg}`, `\label{lem:Pfg-explicit}`):
  `SimpleGraph.treeRecPoly`, `SimpleGraph.lapTreeRecPoly`, `SimpleGraph.adjTreeRecPoly`,
  `SimpleGraph.aAlphaTreeRecPoly`, `SimpleGraph.abcTreeRecPoly`, `SimpleGraph.randicTreeRecPoly`,
  `SimpleGraph.treeRecCharRootPos`, `SimpleGraph.treeRecCharRootNeg`,
  `SimpleGraph.eval_treeRecPoly_of_charRoot_ne`, `SimpleGraph.eval_treeRecPoly_of_four_mul_lt_sq`,
  `SimpleGraph.eval_treeRecPoly_of_disc_eq_zero`,
  `SimpleGraph.eval_treeRecPoly_eq_zero_of_charRoot_eq_zero`,
  `SimpleGraph.lapTreeRecPoly_eq_chebyshevU`, `SimpleGraph.eval_lapTreeRecPoly_eq_chebyshevU`,
  `Polynomial.Chebyshev.U_eq_sum_monomial`, `Polynomial.Chebyshev.U_eval_eq_sum_monomial`.
- Section 2.3 (level parameters of $D_{n,k}$ and $B_{n,k}$):
  `SimpleGraph.dendrimerBranching`, `SimpleGraph.betheBranching`, `SimpleGraph.DendrimerVertex`,
  `SimpleGraph.dendrimerTree`, `SimpleGraph.BetheVertex`, `SimpleGraph.betheTree`,
  `SimpleGraph.dendrimerLevelCard`, `SimpleGraph.dendrimerBottomLevelCount`,
  `SimpleGraph.dendrimerLevelRatio`, `SimpleGraph.betheLevelCard`,
  `SimpleGraph.betheBottomLevelCount`, `SimpleGraph.betheLevelRatio`, and their closed-form, ratio,
  difference, and vertex/edge-count identities.
-/

@[expose] public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2610_10107

open _root_.SimpleGraph

namespace SimpleGraph

/-! ### Section 2.1: Weighted Adjacency-Degree Matrix and Classical Specializations -/

section WeightedAdjDegMatrix

variable {V : Type*} [Fintype V]

/-- The **weighted adjacency-degree matrix** $A_{fg}(G)$ of a finite simple graph `G` with edge
weight function `f : ℝ → ℝ → ℝ` and diagonal function `g : ℝ → ℝ`, having diagonal entries
`g (G.degree i)`, adjacent off-diagonal entries `f (G.degree i) (G.degree j)`, and `0` elsewhere. -/
noncomputable def weightedAdjDegMatrix (G : SimpleGraph V) (f : ℝ → ℝ → ℝ) (g : ℝ → ℝ) :
    Matrix V V ℝ := by
  classical
  exact Matrix.of fun i j ↦
    if i = j then g (G.degree i)
    else if G.Adj i j then f (G.degree i) (G.degree j)
    else 0

private lemma degree_eq_ncard_neighborSet (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    G.degree v = (G.neighborSet v).ncard := (G.ncard_neighborSet v).symm

/-- Entrywise expansion of `SimpleGraph.weightedAdjDegMatrix` for any `DecidableEq V` and
`DecidableRel G.Adj`. -/
theorem weightedAdjDegMatrix_def [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : ℝ → ℝ → ℝ) (g : ℝ → ℝ) :
    weightedAdjDegMatrix G f g =
      Matrix.of fun i j ↦
        if i = j then g (G.degree i)
        else if G.Adj i j then f (G.degree i) (G.degree j)
        else 0 := by
  ext i j; unfold weightedAdjDegMatrix; simp only [Matrix.of_apply]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte, degree_eq_ncard_neighborSet]
  · simp only [hij, ↓reduceIte]
    by_cases hadj : G.Adj i j <;> simp only [hadj, ↓reduceIte, degree_eq_ncard_neighborSet]

@[simp, grind =]
theorem weightedAdjDegMatrix_apply_self (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : ℝ → ℝ → ℝ) (g : ℝ → ℝ) (i : V) :
    weightedAdjDegMatrix G f g i i = g (G.degree i) := by
  classical rw [weightedAdjDegMatrix_def G f g]; simp only [Matrix.of_apply, ↓reduceIte]

theorem weightedAdjDegMatrix_apply_of_adj {G : SimpleGraph V} [DecidableRel G.Adj]
    (f : ℝ → ℝ → ℝ) (g : ℝ → ℝ) {i j : V} (h : G.Adj i j) :
    weightedAdjDegMatrix G f g i j = f (G.degree i) (G.degree j) := by
  classical rw [weightedAdjDegMatrix_def G f g]; simp only [Matrix.of_apply, h.ne, ↓reduceIte, h]

theorem weightedAdjDegMatrix_apply_of_ne_of_not_adj {G : SimpleGraph V}
    (f : ℝ → ℝ → ℝ) (g : ℝ → ℝ) {i j : V} (hne : i ≠ j) (hnadj : ¬ G.Adj i j) :
    weightedAdjDegMatrix G f g i j = 0 := by
  classical rw [weightedAdjDegMatrix_def G f g]; simp only [Matrix.of_apply, hne, ↓reduceIte, hnadj]

/-- Decomposition of `weightedAdjDegMatrix G f g` into the diagonal matrix `i ↦ g (G.degree i)` plus
`G.weightedAdjMatrix f`. -/
theorem weightedAdjDegMatrix_eq_diagonal_add_weightedAdjMatrix [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : ℝ → ℝ → ℝ) (g : ℝ → ℝ) :
    weightedAdjDegMatrix G f g =
      Matrix.diagonal (fun i ↦ g (G.degree i)) + G.weightedAdjMatrix f := by
  ext i j
  rw [weightedAdjDegMatrix_def G f g, Matrix.add_apply, Matrix.of_apply, weightedAdjMatrix_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- If `f` is symmetric, then `weightedAdjDegMatrix G f g` is symmetric. -/
theorem isSymm_weightedAdjDegMatrix (G : SimpleGraph V) {f : ℝ → ℝ → ℝ} (g : ℝ → ℝ)
    (hf : ∀ x y, f x y = f y x) : (weightedAdjDegMatrix G f g).IsSymm := by
  classical
  rw [weightedAdjDegMatrix_eq_diagonal_add_weightedAdjMatrix G f g]
  exact (Matrix.isSymm_diagonal _).add (G.isSymm_weightedAdjMatrix f hf)

/-- If `f` is symmetric, then `weightedAdjDegMatrix G f g` is real Hermitian. -/
theorem isHermitian_weightedAdjDegMatrix (G : SimpleGraph V) {f : ℝ → ℝ → ℝ} (g : ℝ → ℝ)
    (hf : ∀ x y, f x y = f y x) : (weightedAdjDegMatrix G f g).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_weightedAdjDegMatrix G g hf)

/-- The trace of `weightedAdjDegMatrix G f g` equals `∑ i : V, g (G.degree i)`. -/
@[simp]
theorem trace_weightedAdjDegMatrix (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : ℝ → ℝ → ℝ) (g : ℝ → ℝ) :
    (weightedAdjDegMatrix G f g).trace = ∑ i : V, g (G.degree i) := by
  simp [Matrix.trace]

/-- Reindexing `weightedAdjDegMatrix G f g` along a graph isomorphism `e : G ≃g H` yields
`weightedAdjDegMatrix H f g`. -/
theorem Iso.weightedAdjDegMatrix_reindex {W : Type*} [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (f : ℝ → ℝ → ℝ) (g : ℝ → ℝ) :
    (weightedAdjDegMatrix G f g).reindex e.toEquiv e.toEquiv = weightedAdjDegMatrix H f g := by
  classical
  ext u v
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, weightedAdjDegMatrix_def G f g,
    weightedAdjDegMatrix_def H f g, Matrix.of_apply, Matrix.of_apply]
  have heq : e.toEquiv.symm u = e.toEquiv.symm v ↔ u = v := e.toEquiv.symm.injective.eq_iff
  have hadj : G.Adj (e.toEquiv.symm u) (e.toEquiv.symm v) ↔ H.Adj u v := e.symm.map_adj_iff
  have hdeg : ∀ w : W, G.degree (e.toEquiv.symm w) = H.degree w := fun w ↦ by
    have h := (e.degree_eq (e.symm w)).symm; rwa [e.apply_symm_apply] at h
  simp only [heq, hadj, hdeg u, hdeg v]

/-- Isomorphic finite simple graphs have equal characteristic polynomials for
`weightedAdjDegMatrix f g`. -/
theorem Iso.charpoly_weightedAdjDegMatrix_eq {W : Type*} [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (f : ℝ → ℝ → ℝ) (g : ℝ → ℝ) :
    (weightedAdjDegMatrix G f g).charpoly = (weightedAdjDegMatrix H f g).charpoly := by
  rw [← Iso.weightedAdjDegMatrix_reindex e f g, Matrix.charpoly_reindex]

/-! #### Thirteen Special Cases of `weightedAdjDegMatrix` -/

/-- Special case 1 (zero matrix): $f = 0, g = 0$ gives `0`. -/
@[simp]
theorem weightedAdjDegMatrix_zero (G : SimpleGraph V) : weightedAdjDegMatrix G 0 0 = 0 := by
  classical
  rw [weightedAdjDegMatrix_eq_diagonal_add_weightedAdjMatrix G]
  ext i j; by_cases hij : i = j <;> simp [hij, weightedAdjMatrix_apply]

/-- Special case 2 (identity matrix): $f = 0, g = 1$ gives `1`. -/
@[simp]
theorem weightedAdjDegMatrix_one [DecidableEq V] (G : SimpleGraph V) :
    weightedAdjDegMatrix G 0 (fun _ ↦ 1) = 1 := by
  classical
  ext i j; rw [weightedAdjDegMatrix_def G]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Matrix.one_apply_ne hij]

/-- Special case 3 (degree matrix): $f = 0, g = \mathrm{id}$ gives `G.degMatrix ℝ`. -/
theorem weightedAdjDegMatrix_degMatrix [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    weightedAdjDegMatrix G 0 id = G.degMatrix ℝ := by
  rw [weightedAdjDegMatrix_eq_diagonal_add_weightedAdjMatrix G]
  have hz : G.weightedAdjMatrix 0 = 0 := by ext i j; simp [weightedAdjMatrix_apply]
  rw [hz, add_zero]; rfl

/-- Special case 4a (adjacency matrix via `adjWeight`): $f = \phi_A, g = 0$ gives `G.adjMatrix ℝ`.
-/
theorem weightedAdjDegMatrix_adjMatrix (G : SimpleGraph V) [DecidableRel G.Adj] :
    weightedAdjDegMatrix G adjWeight 0 = G.adjMatrix ℝ := by
  classical
  rw [weightedAdjDegMatrix_eq_diagonal_add_weightedAdjMatrix G,
    G.weightedAdjMatrix_adjWeight_eq_adjMatrix]; simp

/-- Special case 4b (adjacency matrix via literals): $f \equiv 1, g \equiv 0$ gives
`G.adjMatrix ℝ`. -/
theorem weightedAdjDegMatrix_const_one_zero (G : SimpleGraph V) [DecidableRel G.Adj] :
    weightedAdjDegMatrix G (fun _ _ ↦ 1) (fun _ ↦ 0) = G.adjMatrix ℝ :=
  weightedAdjDegMatrix_adjMatrix G

/-- Special case 5 (Laplacian matrix): $f \equiv -1, g = \mathrm{id}$ gives `G.lapMatrix ℝ`. -/
theorem weightedAdjDegMatrix_lapMatrix [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    weightedAdjDegMatrix G (fun _ _ ↦ -1) id = G.lapMatrix ℝ := by
  rw [weightedAdjDegMatrix_eq_diagonal_add_weightedAdjMatrix G, lapMatrix, sub_eq_add_neg]
  congr 1; ext i j
  by_cases hadj : G.Adj i j <;> simp [hadj, weightedAdjMatrix_apply, adjMatrix_apply]

/-- Special case 6 (signless Laplacian matrix): $f \equiv 1, g = \mathrm{id}$ gives
`G.signlessLapMatrix ℝ`. -/
theorem weightedAdjDegMatrix_signlessLapMatrix [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    weightedAdjDegMatrix G (fun _ _ ↦ 1) id = G.signlessLapMatrix ℝ := by
  rw [weightedAdjDegMatrix_eq_diagonal_add_weightedAdjMatrix G, signlessLapMatrix_def,
    G.weightedAdjMatrix_eq_adjMatrix_of_eq_one _ fun _ _ _ ↦ rfl]; rfl

/-- Off-diagonal edge weight `-(1 / √(x * y))` for the normalized Laplacian matrix. -/
noncomputable def normLapWeight (x y : ℝ) : ℝ := -(1 / Real.sqrt (x * y))

theorem normLapWeight_def (x y : ℝ) : normLapWeight x y = -(1 / Real.sqrt (x * y)) := rfl

/-- Symmetry of `SimpleGraph.normLapWeight`. -/
theorem normLapWeight_comm (x y : ℝ) : normLapWeight x y = normLapWeight y x := by
  rw [normLapWeight_def, normLapWeight_def, mul_comm]

/-- `SimpleGraph.normLapWeight` is the negation of `SimpleGraph.randicWeight`. -/
theorem normLapWeight_eq_neg_randicWeight (x y : ℝ) : normLapWeight x y = -randicWeight x y := by
  rw [normLapWeight_def, randicWeight_def]

/-- Special case 7 (normalized Laplacian matrix): for every graph without isolated vertices,
`weightedAdjDegMatrix G normLapWeight (fun _ ↦ 1)` coincides with `G.normLapMatrix`. -/
theorem weightedAdjDegMatrix_normLapMatrix [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hdeg : ∀ v : V, G.degree v ≠ 0) :
    weightedAdjDegMatrix G normLapWeight (fun _ ↦ 1) = G.normLapMatrix := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [hdeg i]
  · by_cases hadj : G.Adj i j
    · rw [weightedAdjDegMatrix_apply_of_adj normLapWeight (fun _ ↦ 1) hadj,
        G.normLapMatrix_apply_of_adj hadj, normLapWeight_def, one_div]
    · rw [weightedAdjDegMatrix_apply_of_ne_of_not_adj normLapWeight (fun _ ↦ 1) hij hadj,
        G.normLapMatrix_apply_of_ne_not_adj hij hadj]

/-- Special case 8 (Randić matrix): $f = \phi_R, g = 0$ gives `G.weightedAdjMatrix randicWeight`. -/
theorem weightedAdjDegMatrix_randic (G : SimpleGraph V) [DecidableRel G.Adj] :
    weightedAdjDegMatrix G randicWeight 0 = G.weightedAdjMatrix randicWeight := by
  classical rw [weightedAdjDegMatrix_eq_diagonal_add_weightedAdjMatrix G]; simp

/-- Special case 9 (ABC matrix): $f = \phi_{ABC}, g = 0$ gives `G.weightedAdjMatrix abcWeight`. -/
theorem weightedAdjDegMatrix_abc (G : SimpleGraph V) [DecidableRel G.Adj] :
    weightedAdjDegMatrix G abcWeight 0 = G.weightedAdjMatrix abcWeight := by
  classical rw [weightedAdjDegMatrix_eq_diagonal_add_weightedAdjMatrix G]; simp

/-- Special case 10 (Sombor matrix): $f = \phi_S, g = 0$ gives `G.weightedAdjMatrix somborWeight`.
-/
theorem weightedAdjDegMatrix_sombor (G : SimpleGraph V) [DecidableRel G.Adj] :
    weightedAdjDegMatrix G somborWeight 0 = G.weightedAdjMatrix somborWeight := by
  classical rw [weightedAdjDegMatrix_eq_diagonal_add_weightedAdjMatrix G]; simp

/-- Nikiforov's **$A_\alpha$ matrix** $\alpha D(G) + (1 - \alpha) A(G)$ of a finite simple graph `G`
for parameter `α : ℝ`, realized as `weightedAdjDegMatrix G (fun _ _ ↦ 1 - α) (fun d ↦ α * d)`. -/
noncomputable def aAlphaMatrix (G : SimpleGraph V) (α : ℝ) : Matrix V V ℝ :=
  weightedAdjDegMatrix G (fun _ _ ↦ 1 - α) (fun d ↦ α * d)

theorem aAlphaMatrix_def (G : SimpleGraph V) (α : ℝ) :
    aAlphaMatrix G α = weightedAdjDegMatrix G (fun _ _ ↦ 1 - α) (fun d ↦ α * d) := rfl

/-- The $A_\alpha$ matrix `aAlphaMatrix G α` is symmetric. -/
theorem isSymm_aAlphaMatrix (G : SimpleGraph V) (α : ℝ) : (aAlphaMatrix G α).IsSymm :=
  isSymm_weightedAdjDegMatrix G (fun d ↦ α * d) fun _ _ ↦ rfl

/-- The $A_\alpha$ matrix `aAlphaMatrix G α` is real Hermitian. -/
theorem isHermitian_aAlphaMatrix (G : SimpleGraph V) (α : ℝ) : (aAlphaMatrix G α).IsHermitian :=
  isHermitian_weightedAdjDegMatrix G (fun d ↦ α * d) fun _ _ ↦ rfl

/-- Special case 11 ($A_\alpha$ matrix): `aAlphaMatrix G α = α • G.degMatrix ℝ + (1 - α) •
G.adjMatrix ℝ`. -/
theorem aAlphaMatrix_eq_smul_degMatrix_add_smul_adjMatrix [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (α : ℝ) :
    aAlphaMatrix G α = α • G.degMatrix ℝ + (1 - α) • G.adjMatrix ℝ := by
  rw [aAlphaMatrix_def, weightedAdjDegMatrix_eq_diagonal_add_weightedAdjMatrix G]
  congr 1
  · ext i j; by_cases hij : i = j <;> simp [hij, degMatrix]
  · ext i j; by_cases hadj : G.Adj i j <;> simp [hadj, weightedAdjMatrix_apply, adjMatrix_apply]

/-- At `α = 0`, `aAlphaMatrix G 0` equals `G.adjMatrix ℝ`. -/
@[simp]
theorem aAlphaMatrix_zero (G : SimpleGraph V) [DecidableRel G.Adj] :
    aAlphaMatrix G 0 = G.adjMatrix ℝ := by
  classical rw [aAlphaMatrix_eq_smul_degMatrix_add_smul_adjMatrix G 0]; simp

/-- At `α = 1 / 2`, `aAlphaMatrix G (1 / 2)` equals `(1 / 2 : ℝ) • G.signlessLapMatrix ℝ`. -/
theorem aAlphaMatrix_half [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    aAlphaMatrix G (1 / 2) = (1 / 2 : ℝ) • G.signlessLapMatrix ℝ := by
  rw [aAlphaMatrix_eq_smul_degMatrix_add_smul_adjMatrix G (1 / 2), signlessLapMatrix_def,
    show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, smul_add]

/-- At `α = 1`, `aAlphaMatrix G 1` equals `G.degMatrix ℝ`. -/
@[simp]
theorem aAlphaMatrix_one [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    aAlphaMatrix G 1 = G.degMatrix ℝ := by
  rw [aAlphaMatrix_eq_smul_degMatrix_add_smul_adjMatrix G 1]; simp

/-- Special case 12 (degree-weighted adjacency matrix): $g = 0$ gives `G.weightedAdjMatrix f`. -/
theorem weightedAdjDegMatrix_weightedAdjMatrix (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : ℝ → ℝ → ℝ) : weightedAdjDegMatrix G f 0 = G.weightedAdjMatrix f := by
  classical rw [weightedAdjDegMatrix_eq_diagonal_add_weightedAdjMatrix G]; simp

/-- Special case 13 (diagonal degree-weighted matrix): $f = 0$ gives
`Matrix.diagonal (fun i ↦ g (G.degree i))`. -/
theorem weightedAdjDegMatrix_diagonal [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (g : ℝ → ℝ) :
    weightedAdjDegMatrix G 0 g = Matrix.diagonal (fun i ↦ g (G.degree i)) := by
  rw [weightedAdjDegMatrix_eq_diagonal_add_weightedAdjMatrix G]
  have hz : G.weightedAdjMatrix 0 = 0 := by ext i j; simp [weightedAdjMatrix_apply]
  rw [hz, add_zero]

end WeightedAdjDegMatrix

/-! ### Section 2.2: Tree Recurrence Polynomials and Explicit / Chebyshev Formulas -/

section TreeRecPoly

open Polynomial

/-- The recursive polynomial sequence $P_{fg,n}(\lambda) \in \mathbb{R}[X]$ governing the
characteristic-polynomial factorizations of $A_{fg}(D_{n,k})$ and $A_{fg}(B_{n,k})$. -/
noncomputable def treeRecPoly (f : ℝ → ℝ → ℝ) (g : ℝ → ℝ) (k : ℕ) : ℕ → ℝ[X]
  | 0 => X - C (g 1)
  | 1 => (X - C (g k)) * (X - C (g 1)) - C (f 1 k ^ 2 * ((k : ℝ) - 1))
  | n + 2 =>
    (X - C (g k)) * treeRecPoly f g k (n + 1) -
      C (f k k ^ 2 * ((k : ℝ) - 1)) * treeRecPoly f g k n

@[simp, grind =]
theorem treeRecPoly_zero (f : ℝ → ℝ → ℝ) (g : ℝ → ℝ) (k : ℕ) :
    treeRecPoly f g k 0 = X - C (g 1) := rfl

@[simp, grind =]
theorem treeRecPoly_one (f : ℝ → ℝ → ℝ) (g : ℝ → ℝ) (k : ℕ) :
    treeRecPoly f g k 1 = (X - C (g k)) * (X - C (g 1)) - C (f 1 k ^ 2 * ((k : ℝ) - 1)) := rfl

@[simp, grind =]
theorem treeRecPoly_add_two (f : ℝ → ℝ → ℝ) (g : ℝ → ℝ) (k n : ℕ) :
    treeRecPoly f g k (n + 2) =
      (X - C (g k)) * treeRecPoly f g k (n + 1) -
        C (f k k ^ 2 * ((k : ℝ) - 1)) * treeRecPoly f g k n := rfl

/-- Evaluation of `treeRecPoly f g k 0` at `lam`. -/
theorem eval_treeRecPoly_zero (f : ℝ → ℝ → ℝ) (g : ℝ → ℝ) (k : ℕ) (lam : ℝ) :
    (treeRecPoly f g k 0).eval lam = lam - g 1 := by simp

/-- Evaluation of `treeRecPoly f g k 1` at `lam`. -/
theorem eval_treeRecPoly_one (f : ℝ → ℝ → ℝ) (g : ℝ → ℝ) (k : ℕ) (lam : ℝ) :
    (treeRecPoly f g k 1).eval lam = (lam - g k) * (lam - g 1) - f 1 k ^ 2 * ((k : ℝ) - 1) := by
  simp

/-- Two-step recurrence for `(treeRecPoly f g k (n + 2)).eval lam`. -/
theorem eval_treeRecPoly_add_two (f : ℝ → ℝ → ℝ) (g : ℝ → ℝ) (k n : ℕ) (lam : ℝ) :
    (treeRecPoly f g k (n + 2)).eval lam =
      (lam - g k) * (treeRecPoly f g k (n + 1)).eval lam -
        f k k ^ 2 * ((k : ℝ) - 1) * (treeRecPoly f g k n).eval lam := by simp

/-- Parameter congruence for `treeRecPoly`: the sequence depends only on `g 1`, `g k`, `f 1 k ^ 2`,
and `f k k ^ 2`. -/
theorem treeRecPoly_congr {f₁ f₂ : ℝ → ℝ → ℝ} {g₁ g₂ : ℝ → ℝ} {k : ℕ}
    (hg1 : g₁ 1 = g₂ 1) (hgk : g₁ k = g₂ k)
    (hf1k : f₁ 1 k ^ 2 = f₂ 1 k ^ 2) (hfkk : f₁ k k ^ 2 = f₂ k k ^ 2) (n : ℕ) :
    treeRecPoly f₁ g₁ k n = treeRecPoly f₂ g₂ k n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [hg1]
  | one => simp [hg1, hgk, hf1k]
  | more n ih0 ih1 => simp [hgk, hfkk, ih0, ih1]

private lemma monic_and_natDegree_treeRecPoly (f : ℝ → ℝ → ℝ) (g : ℝ → ℝ) (k n : ℕ) :
    (treeRecPoly f g k n).Monic ∧ (treeRecPoly f g k n).natDegree = n + 1 := by
  induction n using Nat.twoStepInduction with
  | zero => exact ⟨monic_X_sub_C (g 1), natDegree_X_sub_C (g 1)⟩
  | one =>
    have hm : ((X - C (g k)) * (X - C (g 1))).Monic :=
      (monic_X_sub_C (g k)).mul (monic_X_sub_C (g 1))
    have hd : ((X - C (g k)) * (X - C (g 1))).natDegree = 2 := by
      rw [(monic_X_sub_C (g k)).natDegree_mul (monic_X_sub_C (g 1)),
        natDegree_X_sub_C, natDegree_X_sub_C]
    have hlt : (C (f 1 k ^ 2 * ((k : ℝ) - 1))).degree <
        ((X - C (g k)) * (X - C (g 1))).degree := by
      rw [degree_eq_natDegree hm.ne_zero, hd]
      exact lt_of_le_of_lt degree_C_le (by norm_cast)
    rw [treeRecPoly_one]
    exact ⟨hm.sub_of_left hlt,
      (natDegree_sub_eq_left_of_natDegree_lt (by rw [hd, natDegree_C]; omega)).trans hd⟩
  | more n ih0 ih1 =>
    have hm : ((X - C (g k)) * treeRecPoly f g k (n + 1)).Monic :=
      (monic_X_sub_C (g k)).mul ih1.1
    have hd : ((X - C (g k)) * treeRecPoly f g k (n + 1)).natDegree = n + 3 := by
      rw [(monic_X_sub_C (g k)).natDegree_mul ih1.1, natDegree_X_sub_C, ih1.2]; omega
    have hdeg_rhs :
        (C (f k k ^ 2 * ((k : ℝ) - 1)) * treeRecPoly f g k n).degree <
          ((X - C (g k)) * treeRecPoly f g k (n + 1)).degree := by
      rw [degree_eq_natDegree hm.ne_zero, hd]
      refine lt_of_le_of_lt (degree_mul_le _ _) ?_
      refine lt_of_le_of_lt
        (add_le_add degree_C_le (le_of_eq (degree_eq_natDegree ih0.1.ne_zero))) ?_
      rw [zero_add, ih0.2]; norm_cast; omega
    have hnd_rhs :
        (C (f k k ^ 2 * ((k : ℝ) - 1)) * treeRecPoly f g k n).natDegree <
          ((X - C (g k)) * treeRecPoly f g k (n + 1)).natDegree := by
      rw [hd]
      exact lt_of_le_of_lt natDegree_mul_le (by rw [natDegree_C, zero_add, ih0.2]; omega)
    rw [treeRecPoly_add_two]
    exact ⟨hm.sub_of_left hdeg_rhs, (natDegree_sub_eq_left_of_natDegree_lt hnd_rhs).trans hd⟩

/-- Every polynomial `treeRecPoly f g k n` is monic. -/
theorem monic_treeRecPoly (f : ℝ → ℝ → ℝ) (g : ℝ → ℝ) (k n : ℕ) :
    (treeRecPoly f g k n).Monic := (monic_and_natDegree_treeRecPoly f g k n).1

/-- Every polynomial `treeRecPoly f g k n` has degree `n + 1`. -/
@[simp]
theorem natDegree_treeRecPoly (f : ℝ → ℝ → ℝ) (g : ℝ → ℝ) (k n : ℕ) :
    (treeRecPoly f g k n).natDegree = n + 1 := (monic_and_natDegree_treeRecPoly f g k n).2

/-- Every polynomial `treeRecPoly f g k n` is nonzero. -/
theorem treeRecPoly_ne_zero (f : ℝ → ℝ → ℝ) (g : ℝ → ℝ) (k n : ℕ) :
    treeRecPoly f g k n ≠ 0 := (monic_treeRecPoly f g k n).ne_zero

/-! #### Classical Specializations of `treeRecPoly` -/

/-- The Laplacian / signless-Laplacian tree recurrence polynomial $P_{L,n}$. -/
noncomputable def lapTreeRecPoly (k n : ℕ) : ℝ[X] := treeRecPoly (fun _ _ ↦ 1) id k n

theorem lapTreeRecPoly_def (k n : ℕ) : lapTreeRecPoly k n = treeRecPoly (fun _ _ ↦ 1) id k n := rfl

/-- The Laplacian choice `f ≡ -1, g = id` yields the same recurrence polynomial as `f ≡ 1, g = id`.
-/
theorem treeRecPoly_neg_one_id_eq_lapTreeRecPoly (k n : ℕ) :
    treeRecPoly (fun _ _ ↦ -1) id k n = lapTreeRecPoly k n :=
  treeRecPoly_congr rfl rfl (by norm_num) (by norm_num) n

/-- The adjacency tree recurrence polynomial $P_{A,n}$. -/
noncomputable def adjTreeRecPoly (k n : ℕ) : ℝ[X] := treeRecPoly adjWeight 0 k n

theorem adjTreeRecPoly_def (k n : ℕ) : adjTreeRecPoly k n = treeRecPoly adjWeight 0 k n := rfl

/-- The $A_\alpha$ tree recurrence polynomial $P_{\alpha,n}$. -/
noncomputable def aAlphaTreeRecPoly (α : ℝ) (k n : ℕ) : ℝ[X] :=
  treeRecPoly (fun _ _ ↦ 1 - α) (fun d ↦ α * d) k n

theorem aAlphaTreeRecPoly_def (α : ℝ) (k n : ℕ) :
    aAlphaTreeRecPoly α k n = treeRecPoly (fun _ _ ↦ 1 - α) (fun d ↦ α * d) k n := rfl

/-- The ABC tree recurrence polynomial $P_{ABC,n}$. -/
noncomputable def abcTreeRecPoly (k n : ℕ) : ℝ[X] := treeRecPoly abcWeight 0 k n

theorem abcTreeRecPoly_def (k n : ℕ) : abcTreeRecPoly k n = treeRecPoly abcWeight 0 k n := rfl

/-- The Randić tree recurrence polynomial $P_{R,n}$. -/
noncomputable def randicTreeRecPoly (k n : ℕ) : ℝ[X] := treeRecPoly randicWeight 0 k n

theorem randicTreeRecPoly_def (k n : ℕ) :
    randicTreeRecPoly k n = treeRecPoly randicWeight 0 k n := rfl

/-! #### Explicit Characteristic-Root Formulas for `treeRecPoly` -/

private noncomputable def realDiscSqrt (Δ : ℝ) : ℂ :=
  if 0 ≤ Δ then (Real.sqrt Δ : ℂ) else Complex.I * (Real.sqrt (-Δ) : ℂ)

private lemma realDiscSqrt_sq (Δ : ℝ) : realDiscSqrt Δ ^ 2 = (Δ : ℂ) := by
  unfold realDiscSqrt; split_ifs with hΔ
  · rw [← Complex.ofReal_pow, Real.sq_sqrt hΔ]
  · rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]; push_cast; ring

private lemma realDiscSqrt_eq_zero_iff (Δ : ℝ) : realDiscSqrt Δ = 0 ↔ Δ = 0 := by
  unfold realDiscSqrt; split_ifs with hΔ
  · rw [Complex.ofReal_eq_zero, Real.sqrt_eq_zero hΔ]
  · have hpos : 0 < -Δ := by linarith
    have hne : Complex.I * (Real.sqrt (-Δ) : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos).ne')
    exact ⟨fun h ↦ absurd h hne, fun h ↦ absurd h (by linarith)⟩

/-- Positive-branch complex characteristic root
$a = \bigl(\lambda - g(k) + \sqrt{(\lambda - g(k))^2 - 4 d}\bigr) / 2$ of `treeRecPoly f g k`. -/
noncomputable def treeRecCharRootPos (f : ℝ → ℝ → ℝ) (g : ℝ → ℝ) (k : ℕ) (lam : ℝ) : ℂ :=
  let Δ : ℝ := (lam - g k) ^ 2 - 4 * (f k k ^ 2 * ((k : ℝ) - 1))
  (((lam - g k : ℝ) : ℂ) +
    (if 0 ≤ Δ then (Real.sqrt Δ : ℂ) else Complex.I * (Real.sqrt (-Δ) : ℂ))) / 2

/-- Negative-branch complex characteristic root
$b = \bigl(\lambda - g(k) - \sqrt{(\lambda - g(k))^2 - 4 d}\bigr) / 2$ of `treeRecPoly f g k`. -/
noncomputable def treeRecCharRootNeg (f : ℝ → ℝ → ℝ) (g : ℝ → ℝ) (k : ℕ) (lam : ℝ) : ℂ :=
  let Δ : ℝ := (lam - g k) ^ 2 - 4 * (f k k ^ 2 * ((k : ℝ) - 1))
  (((lam - g k : ℝ) : ℂ) -
    (if 0 ≤ Δ then (Real.sqrt Δ : ℂ) else Complex.I * (Real.sqrt (-Δ) : ℂ))) / 2

theorem treeRecCharRootPos_def (f : ℝ → ℝ → ℝ) (g : ℝ → ℝ) (k : ℕ) (lam : ℝ) :
    treeRecCharRootPos f g k lam =
      let Δ : ℝ := (lam - g k) ^ 2 - 4 * (f k k ^ 2 * ((k : ℝ) - 1))
      (((lam - g k : ℝ) : ℂ) +
        (if 0 ≤ Δ then (Real.sqrt Δ : ℂ) else Complex.I * (Real.sqrt (-Δ) : ℂ))) / 2 := rfl

theorem treeRecCharRootNeg_def (f : ℝ → ℝ → ℝ) (g : ℝ → ℝ) (k : ℕ) (lam : ℝ) :
    treeRecCharRootNeg f g k lam =
      let Δ : ℝ := (lam - g k) ^ 2 - 4 * (f k k ^ 2 * ((k : ℝ) - 1))
      (((lam - g k : ℝ) : ℂ) -
        (if 0 ≤ Δ then (Real.sqrt Δ : ℂ) else Complex.I * (Real.sqrt (-Δ) : ℂ))) / 2 := rfl

/-- Sum of the characteristic roots: `a + b = lam - g k`. -/
theorem treeRecCharRootPos_add_neg (f : ℝ → ℝ → ℝ) (g : ℝ → ℝ) (k : ℕ) (lam : ℝ) :
    treeRecCharRootPos f g k lam + treeRecCharRootNeg f g k lam = ((lam - g k : ℝ) : ℂ) := by
  unfold treeRecCharRootPos treeRecCharRootNeg; dsimp only; ring

/-- Product of the characteristic roots: `a * b = f k k ^ 2 * (k - 1)`. -/
theorem treeRecCharRootPos_mul_neg (f : ℝ → ℝ → ℝ) (g : ℝ → ℝ) (k : ℕ) (lam : ℝ) :
    treeRecCharRootPos f g k lam * treeRecCharRootNeg f g k lam =
      ((f k k ^ 2 * ((k : ℝ) - 1) : ℝ) : ℂ) := by
  let Δ : ℝ := (lam - g k) ^ 2 - 4 * (f k k ^ 2 * ((k : ℝ) - 1))
  change (((lam - g k : ℝ) : ℂ) + realDiscSqrt Δ) / 2 *
    ((((lam - g k : ℝ) : ℂ) - realDiscSqrt Δ) / 2) = _
  have hring :
      (((lam - g k : ℝ) : ℂ) + realDiscSqrt Δ) / 2 *
        ((((lam - g k : ℝ) : ℂ) - realDiscSqrt Δ) / 2) =
        (((lam - g k : ℝ) : ℂ) ^ 2 - realDiscSqrt Δ ^ 2) / 4 := by ring
  rw [hring, realDiscSqrt_sq]; dsimp only [Δ]; push_cast; ring

/-- The characteristic roots coincide iff `(lam - g k) ^ 2 = 4 * (f k k ^ 2 * (k - 1))`. -/
theorem treeRecCharRootPos_eq_neg_iff (f : ℝ → ℝ → ℝ) (g : ℝ → ℝ) (k : ℕ) (lam : ℝ) :
    treeRecCharRootPos f g k lam = treeRecCharRootNeg f g k lam ↔
      (lam - g k) ^ 2 = 4 * (f k k ^ 2 * ((k : ℝ) - 1)) := by
  let Δ : ℝ := (lam - g k) ^ 2 - 4 * (f k k ^ 2 * ((k : ℝ) - 1))
  have hdiff : treeRecCharRootPos f g k lam - treeRecCharRootNeg f g k lam = realDiscSqrt Δ := by
    change (((lam - g k : ℝ) : ℂ) + realDiscSqrt Δ) / 2 -
      ((((lam - g k : ℝ) : ℂ) - realDiscSqrt Δ) / 2) = realDiscSqrt Δ; ring
  rw [← sub_eq_zero, hdiff, realDiscSqrt_eq_zero_iff]; exact sub_eq_zero

private lemma eval_treeRecPoly_mul_sub_charRoot (f : ℝ → ℝ → ℝ) (g : ℝ → ℝ) (k n : ℕ) (lam : ℝ) :
    let a := treeRecCharRootPos f g k lam
    let b := treeRecCharRootNeg f g k lam
    (((treeRecPoly f g k n).eval lam : ℝ) : ℂ) * (a - b) =
      ((lam - g 1 : ℝ) : ℂ) * (a ^ (n + 1) - b ^ (n + 1)) -
        ((f 1 k ^ 2 * ((k : ℝ) - 1) : ℝ) : ℂ) * (a ^ n - b ^ n) := by
  intro a b
  have hsum : a + b = ((lam - g k : ℝ) : ℂ) := treeRecCharRootPos_add_neg f g k lam
  have hprod : a * b = ((f k k ^ 2 * ((k : ℝ) - 1) : ℝ) : ℂ) :=
    treeRecCharRootPos_mul_neg f g k lam
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [eval_treeRecPoly_zero]
    simp only [zero_add, pow_one, pow_zero, sub_self, mul_zero, sub_zero]
  | one =>
    rw [eval_treeRecPoly_one]
    push_cast at hsum ⊢
    rw [← hsum]
    ring
  | more n ih0 ih1 =>
    rw [eval_treeRecPoly_add_two]
    push_cast at hsum hprod ih0 ih1 ⊢
    rw [← hsum, ← hprod]
    linear_combination (a + b) * ih1 - a * b * ih0

/-- Explicit closed form of `P_{fg,n}(lam)` over `ℂ` when the characteristic roots `a, b` are
distinct (`a ≠ b`). -/
theorem eval_treeRecPoly_of_charRoot_ne (f : ℝ → ℝ → ℝ) (g : ℝ → ℝ) (k n : ℕ) (lam : ℝ)
    (hab : treeRecCharRootPos f g k lam ≠ treeRecCharRootNeg f g k lam) :
    let a := treeRecCharRootPos f g k lam
    let b := treeRecCharRootNeg f g k lam
    (((treeRecPoly f g k n).eval lam : ℝ) : ℂ) =
      (((lam - g 1 : ℝ) : ℂ) * (a ^ (n + 1) - b ^ (n + 1)) -
        ((f 1 k ^ 2 * ((k : ℝ) - 1) : ℝ) : ℂ) * (a ^ n - b ^ n)) / (a - b) := by
  intro a b
  exact (eq_div_iff (sub_ne_zero.mpr hab)).mpr (eval_treeRecPoly_mul_sub_charRoot f g k n lam)

/-- Explicit real closed form of `P_{fg,n}(lam)` when `4 * (f k k ^ 2 * (k - 1)) < (lam - g k) ^ 2`.
-/
theorem eval_treeRecPoly_of_four_mul_lt_sq (f : ℝ → ℝ → ℝ) (g : ℝ → ℝ) (k n : ℕ) (lam : ℝ)
    (hdisc : 4 * (f k k ^ 2 * ((k : ℝ) - 1)) < (lam - g k) ^ 2) :
    let Δ := (lam - g k) ^ 2 - 4 * (f k k ^ 2 * ((k : ℝ) - 1))
    let a := (lam - g k + Real.sqrt Δ) / 2
    let b := (lam - g k - Real.sqrt Δ) / 2
    (treeRecPoly f g k n).eval lam =
      ((lam - g 1) * (a ^ (n + 1) - b ^ (n + 1)) -
        f 1 k ^ 2 * ((k : ℝ) - 1) * (a ^ n - b ^ n)) / (a - b) := by
  intro Δ a b
  have hΔ_pos : 0 < Δ := by dsimp only [Δ]; linarith
  have h0 : 0 ≤ (lam - g k) ^ 2 - 4 * (f k k ^ 2 * ((k : ℝ) - 1)) := hΔ_pos.le
  have haC : treeRecCharRootPos f g k lam = (a : ℂ) := by
    rw [treeRecCharRootPos_def]; dsimp only
    rw [ite_eq_left_iff.mpr fun h ↦ absurd h0 h]; push_cast [a, Δ]; ring
  have hbC : treeRecCharRootNeg f g k lam = (b : ℂ) := by
    rw [treeRecCharRootNeg_def]; dsimp only
    rw [ite_eq_left_iff.mpr fun h ↦ absurd h0 h]; push_cast [b, Δ]; ring
  have hab_real : a ≠ b := by
    have hs : 0 < Real.sqrt Δ := Real.sqrt_pos.mpr hΔ_pos
    dsimp only [a, b]; linarith
  have habC : treeRecCharRootPos f g k lam ≠ treeRecCharRootNeg f g k lam := by
    rw [haC, hbC]; exact fun h ↦ hab_real (Complex.ofReal_injective h)
  have hC := eval_treeRecPoly_of_charRoot_ne f g k n lam habC
  dsimp only at hC; rw [haC, hbC] at hC
  exact Complex.ofReal_injective (by simpa using hC)

/-- Explicit closed form of `P_{fg,n}(lam)` in the repeated nonzero characteristic-root case
`(lam - g k) ^ 2 = 4 * (f k k ^ 2 * (k - 1))` and `lam ≠ g k`. -/
theorem eval_treeRecPoly_of_disc_eq_zero (f : ℝ → ℝ → ℝ) (g : ℝ → ℝ) (k n : ℕ) (lam : ℝ)
    (hdisc : (lam - g k) ^ 2 = 4 * (f k k ^ 2 * ((k : ℝ) - 1))) (hlam : lam ≠ g k) :
    let a₀ := (lam - g k) / 2
    let P₀ := (treeRecPoly f g k 0).eval lam
    let P₁ := (treeRecPoly f g k 1).eval lam
    (treeRecPoly f g k n).eval lam = (P₀ + (P₁ / a₀ - P₀) * (n : ℝ)) * a₀ ^ n := by
  intro a₀ P₀ P₁
  have ha₀ : a₀ ≠ 0 := div_ne_zero (sub_ne_zero.mpr hlam) two_ne_zero
  have hd : f k k ^ 2 * ((k : ℝ) - 1) = a₀ ^ 2 := by dsimp only [a₀]; linarith
  have h2a : lam - g k = 2 * a₀ := by dsimp only [a₀]; ring
  induction n using Nat.twoStepInduction with
  | zero => simp [P₀]
  | one =>
    simp only [Nat.cast_one, mul_one, pow_one, add_sub_cancel]
    exact (div_mul_cancel₀ P₁ ha₀).symm
  | more m ih0 ih1 => rw [eval_treeRecPoly_add_two, h2a, hd, ih1, ih0]; push_cast; ring

/-- Complex formulation of the repeated nonzero root formula (`a = b` and `a ≠ 0`). -/
theorem eval_treeRecPoly_of_charRoot_eq_ne_zero (f : ℝ → ℝ → ℝ) (g : ℝ → ℝ) (k n : ℕ) (lam : ℝ)
    (hab : treeRecCharRootPos f g k lam = treeRecCharRootNeg f g k lam)
    (ha0 : treeRecCharRootPos f g k lam ≠ 0) :
    let a₀ := (lam - g k) / 2
    let P₀ := (treeRecPoly f g k 0).eval lam
    let P₁ := (treeRecPoly f g k 1).eval lam
    (treeRecPoly f g k n).eval lam = (P₀ + (P₁ / a₀ - P₀) * (n : ℝ)) * a₀ ^ n := by
  have hdisc := (treeRecCharRootPos_eq_neg_iff f g k lam).mp hab
  have hlam : lam ≠ g k := by
    rintro rfl
    have hsum := treeRecCharRootPos_add_neg f g k (g k)
    rw [← hab, sub_self, Complex.ofReal_zero] at hsum
    have htwo : (2 : ℂ) * treeRecCharRootPos f g k (g k) = 0 := by linear_combination hsum
    exact ha0 ((mul_eq_zero.mp htwo).resolve_left two_ne_zero)
  exact eval_treeRecPoly_of_disc_eq_zero f g k n lam hdisc hlam

/-- Degenerate zero-root case: if both characteristic roots vanish (`a = b = 0`), then
`(treeRecPoly f g k n).eval lam = 0` for all `2 ≤ n`. -/
theorem eval_treeRecPoly_eq_zero_of_charRoot_eq_zero (f : ℝ → ℝ → ℝ) (g : ℝ → ℝ) (k n : ℕ)
    (lam : ℝ) (ha : treeRecCharRootPos f g k lam = 0) (hb : treeRecCharRootNeg f g k lam = 0)
    (hn : 2 ≤ n) :
    (treeRecPoly f g k n).eval lam = 0 := by
  have hsum := treeRecCharRootPos_add_neg f g k lam
  rw [ha, hb, add_zero] at hsum
  have hlam : lam - g k = 0 := Complex.ofReal_eq_zero.mp hsum.symm
  have hprod := treeRecCharRootPos_mul_neg f g k lam
  rw [ha, zero_mul] at hprod
  have hd : f k k ^ 2 * ((k : ℝ) - 1) = 0 := Complex.ofReal_eq_zero.mp hprod.symm
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [eval_treeRecPoly_add_two, hlam, hd, zero_mul, zero_mul, sub_zero]

/-! #### Chebyshev-II Reductions and Explicit Monomial Sum -/

/-- General Chebyshev-II polynomial identity for `treeRecPoly` when `f 1 k ^ 2 = f k k ^ 2` and
`0 < f k k ^ 2 * (k - 1)`. -/
theorem treeRecPoly_eq_chebyshevU (f : ℝ → ℝ → ℝ) (g : ℝ → ℝ) (k n : ℕ)
    (hf : f 1 k ^ 2 = f k k ^ 2) (hr : 0 < f k k ^ 2 * ((k : ℝ) - 1)) :
    let s := Real.sqrt (f k k ^ 2 * ((k : ℝ) - 1))
    let δ := (g k - g 1) / s
    let lin := (X - C (g k)) * C (1 / (2 * s))
    treeRecPoly f g k n =
      C (s ^ (n + 1)) *
        ((Polynomial.Chebyshev.U ℝ (n + 1 : ℤ)).comp lin +
          C δ * (Polynomial.Chebyshev.U ℝ (n : ℤ)).comp lin) := by
  intro s δ lin
  have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
  have hs_sq : s ^ 2 = f k k ^ 2 * ((k : ℝ) - 1) := Real.sq_sqrt hr.le
  have hkey : C s * ((2 : ℝ[X]) * lin) = X - C (g k) := by
    dsimp only [lin]
    rw [show (2 : ℝ[X]) = C 2 by rw [C_ofNat], ← mul_assoc (C s), ← C_mul,
      mul_comm (C (s * 2)), mul_assoc, ← C_mul]
    have hc : 1 / (2 * s) * (s * 2) = 1 := by field_simp [hs_ne]
    rw [hc, map_one, mul_one]
  have hsδ : C s * C δ = C (g k) - C (g 1) := by
    rw [← C_mul, mul_div_cancel₀ _ hs_ne, C_sub]
  induction n using Nat.twoStepInduction with
  | zero =>
    have h1 : Polynomial.Chebyshev.U ℝ ((0 : ℕ) + 1 : ℤ) = 2 * X := Polynomial.Chebyshev.U_one ℝ
    have h0 : Polynomial.Chebyshev.U ℝ ((0 : ℕ) : ℤ) = 1 := Polynomial.Chebyshev.U_zero ℝ
    rw [treeRecPoly_zero, zero_add, pow_one, h1, h0]
    simp only [mul_comp, ofNat_comp, X_comp, one_comp, mul_one]
    linear_combination -hkey - hsδ
  | one =>
    have h2 : Polynomial.Chebyshev.U ℝ ((1 : ℕ) + 1 : ℤ) = 2 * X * (2 * X) - 1 := by
      change Polynomial.Chebyshev.U ℝ (0 + 2) = _
      rw [Polynomial.Chebyshev.U_add_two, zero_add, Polynomial.Chebyshev.U_one,
        Polynomial.Chebyshev.U_zero]
    have h1 : Polynomial.Chebyshev.U ℝ ((1 : ℕ) : ℤ) = 2 * X := Polynomial.Chebyshev.U_one ℝ
    rw [treeRecPoly_one, hf, ← hs_sq, h2, h1, show s ^ (1 + 1) = s * s by ring, C_mul]
    simp only [sub_comp, mul_comp, ofNat_comp, Nat.cast_ofNat, X_comp, one_comp]
    have hstep :
        C s * C s * (2 * lin * (2 * lin) - 1 + C δ * (2 * lin)) =
          C s * (2 * lin) * (C s * (2 * lin)) - C (s * s) +
            C s * C δ * (C s * (2 * lin)) := by rw [C_mul]; ring
    rw [hstep, hkey, hsδ, ← C_mul]
    ring
  | more m ih0 ih1 =>
    rw [treeRecPoly_add_two, ← hs_sq, ih1, ih0]
    have hrec1 :
        Polynomial.Chebyshev.U ℝ ((m + 2 : ℕ) + 1 : ℤ) =
          2 * X * Polynomial.Chebyshev.U ℝ ((m + 1 : ℕ) + 1 : ℤ) -
            Polynomial.Chebyshev.U ℝ ((m + 1 : ℕ) : ℤ) := by
      change Polynomial.Chebyshev.U ℝ (((m : ℤ) + 1) + 2) =
        2 * X * Polynomial.Chebyshev.U ℝ (((m : ℤ) + 1) + 1) -
          Polynomial.Chebyshev.U ℝ ((m : ℤ) + 1)
      exact Polynomial.Chebyshev.U_add_two ℝ ((m : ℤ) + 1)
    have hrec0 :
        Polynomial.Chebyshev.U ℝ ((m + 2 : ℕ) : ℤ) =
          2 * X * Polynomial.Chebyshev.U ℝ ((m + 1 : ℕ) : ℤ) -
            Polynomial.Chebyshev.U ℝ (m : ℤ) :=
      Polynomial.Chebyshev.U_add_two ℝ (m : ℤ)
    rw [hrec1, hrec0, show s ^ (m + 2 + 1) = s * s ^ (m + 1 + 1) by ring, C_mul]
    simp only [sub_comp, mul_comp, ofNat_comp, Nat.cast_ofNat, X_comp]
    have hs3 : C s * C (s ^ (m + 1 + 1)) = C (s ^ 2) * C (s ^ (m + 1)) := by
      rw [← C_mul, ← C_mul]; congr 1; ring
    have hstep :
        C s * C (s ^ (m + 1 + 1)) *
            (2 * lin * (Polynomial.Chebyshev.U ℝ ((m + 1 : ℕ) + 1 : ℤ)).comp lin -
              (Polynomial.Chebyshev.U ℝ ((m + 1 : ℕ) : ℤ)).comp lin +
              C δ * (2 * lin * (Polynomial.Chebyshev.U ℝ ((m + 1 : ℕ) : ℤ)).comp lin -
                (Polynomial.Chebyshev.U ℝ (m : ℤ)).comp lin)) =
          C s * (2 * lin) *
              (C (s ^ (m + 1 + 1)) *
                ((Polynomial.Chebyshev.U ℝ ((m + 1 : ℕ) + 1 : ℤ)).comp lin +
                  C δ * (Polynomial.Chebyshev.U ℝ ((m + 1 : ℕ) : ℤ)).comp lin)) -
            (C s * C (s ^ (m + 1 + 1))) *
              ((Polynomial.Chebyshev.U ℝ ((m + 1 : ℕ) : ℤ)).comp lin +
                C δ * (Polynomial.Chebyshev.U ℝ (m : ℤ)).comp lin) := by ring
    rw [hstep, hkey, hs3, mul_assoc (C (s ^ 2))]
    push_cast; rfl

/-- Chebyshev-II polynomial representation of `lapTreeRecPoly k n` for `2 ≤ k`. -/
theorem lapTreeRecPoly_eq_chebyshevU {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    let s := Real.sqrt ((k : ℝ) - 1)
    let lin := (X - C (k : ℝ)) * C (1 / (2 * s))
    lapTreeRecPoly k n =
      C (s ^ (n + 1)) *
        ((Polynomial.Chebyshev.U ℝ (n + 1 : ℤ)).comp lin +
          C s * (Polynomial.Chebyshev.U ℝ (n : ℤ)).comp lin) := by
  intro s lin
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hr : 0 < (1 : ℝ) ^ 2 * ((k : ℝ) - 1) := by linarith
  have h := treeRecPoly_eq_chebyshevU (fun _ _ ↦ 1) id k n rfl hr
  dsimp only [id_eq] at h
  have hs_eq : Real.sqrt ((1 : ℝ) ^ 2 * ((k : ℝ) - 1)) = s := by
    dsimp only [s]; rw [one_pow, one_mul]
  have hδ_eq : ((k : ℝ) - 1) / s = s := by
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
    rw [div_eq_iff hs_pos.ne']
    exact (Real.mul_self_sqrt (by linarith)).symm
  rw [lapTreeRecPoly_def, h, hs_eq, hδ_eq]

/-- Pointwise Chebyshev-II reduction for `lapTreeRecPoly k n` (`2 ≤ k`):
`P_{L,n}(lam) = (k - 1) ^ ((n + 1) / 2) * (U_{n+1}(x_L) + s * U_n(x_L))`. -/
theorem eval_lapTreeRecPoly_eq_chebyshevU {k : ℕ} (hk : 2 ≤ k) (n : ℕ) (lam : ℝ) :
    let s := Real.sqrt ((k : ℝ) - 1)
    let xL := (lam - (k : ℝ)) / (2 * s)
    (lapTreeRecPoly k n).eval lam =
      ((k : ℝ) - 1) ^ (((n : ℝ) + 1) / 2) *
        ((Polynomial.Chebyshev.U ℝ (n + 1 : ℤ)).eval xL +
          s * (Polynomial.Chebyshev.U ℝ (n : ℤ)).eval xL) := by
  intro s xL
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hr_nn : 0 ≤ (k : ℝ) - 1 := by linarith
  have hpoly := congrArg (Polynomial.eval lam) (lapTreeRecPoly_eq_chebyshevU hk n)
  simp only [eval_mul, eval_add, eval_C, eval_comp, eval_sub, eval_X] at hpoly
  have hpow : s ^ (n + 1) = ((k : ℝ) - 1) ^ (((n : ℝ) + 1) / 2) := by
    dsimp only [s]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (_ ^ (1 / 2 : ℝ)) (n + 1), ← Real.rpow_mul hr_nn]
    congr 1; push_cast; ring
  have hxL : (lam - (k : ℝ)) * (1 / (2 * s)) = xL :=
    (div_eq_mul_one_div (lam - (k : ℝ)) (2 * s)).symm
  rw [hpoly, hpow, hxL]

end TreeRecPoly

end SimpleGraph

namespace Polynomial.Chebyshev

open _root_.Polynomial _root_.Polynomial.Chebyshev

/-- Explicit alternating monomial expansion of the Chebyshev polynomial of the second kind
$U_n(X) = \sum_{j=0}^{\lfloor n / 2 \rfloor} (-1)^j \binom{n - j}{j} (2X)^{n - 2j}$. -/
theorem U_eq_sum_monomial (n : ℕ) :
    U ℝ (n : ℤ) =
      ∑ j ∈ Finset.range (n / 2 + 1),
        (-1 : ℝ[X]) ^ j * C (Nat.choose (n - j) j : ℝ) * (2 * X) ^ (n - 2 * j) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    have hrec : U ℝ ((n + 2 : ℕ) : ℤ) = 2 * X * U ℝ ((n + 1 : ℕ) : ℤ) - U ℝ (n : ℤ) :=
      U_add_two ℝ (n : ℤ)
    rw [hrec, ih1, ih0, Nat.add_div_right n two_pos, Finset.sum_range_succ' _ (n / 2 + 1)]
    simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, map_one,
      mul_zero]
    have hstep :
        ∑ k ∈ Finset.range (n / 2 + 1),
            (-1 : ℝ[X]) ^ (k + 1) * C (Nat.choose (n + 2 - (k + 1)) (k + 1) : ℝ) *
              (2 * X) ^ (n + 2 - 2 * (k + 1)) =
          ∑ k ∈ Finset.range (n / 2 + 1),
            (-1 : ℝ[X]) ^ (k + 1) * C (Nat.choose (n - k) (k + 1) : ℝ) *
              (2 * X) ^ (n - 2 * k) -
          ∑ k ∈ Finset.range (n / 2 + 1),
            (-1 : ℝ[X]) ^ k * C (Nat.choose (n - k) k : ℝ) * (2 * X) ^ (n - 2 * k) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [show n + 2 - (k + 1) = (n - k) + 1 by omega,
        show n + 2 - 2 * (k + 1) = n - 2 * k by omega,
        Nat.choose_succ_succ, Nat.cast_add, map_add, pow_succ (-1 : ℝ[X])]
      ring
    have hlhs :
        (2 * X : ℝ[X]) * ∑ j ∈ Finset.range ((n + 1) / 2 + 1),
            (-1 : ℝ[X]) ^ j * C (Nat.choose (n + 1 - j) j : ℝ) *
              (2 * X) ^ (n + 1 - 2 * j) =
          (∑ k ∈ Finset.range ((n + 1) / 2),
            (-1 : ℝ[X]) ^ (k + 1) * C (Nat.choose (n - k) (k + 1) : ℝ) *
              (2 * X) ^ (n - 2 * k)) + (2 * X) ^ (n + 2) := by
      rw [Finset.sum_range_succ' _ ((n + 1) / 2), mul_add, Finset.mul_sum]
      simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, map_one,
        mul_zero]
      congr 1
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hlt : k < (n + 1) / 2 := Finset.mem_range.mp hk
        have hexp : 1 + (n + 1 - 2 * (k + 1)) = n - 2 * k := by omega
        rw [show n + 1 - (k + 1) = n - k by omega]
        calc
          (2 * X : ℝ[X]) * ((-1) ^ (k + 1) * C (Nat.choose (n - k) (k + 1) : ℝ) *
              (2 * X) ^ (n + 1 - 2 * (k + 1)))
            = (-1 : ℝ[X]) ^ (k + 1) * C (Nat.choose (n - k) (k + 1) : ℝ) *
                ((2 * X) ^ 1 * (2 * X) ^ (n + 1 - 2 * (k + 1))) := by ring
          _ = (-1 : ℝ[X]) ^ (k + 1) * C (Nat.choose (n - k) (k + 1) : ℝ) *
                (2 * X) ^ (n - 2 * k) := by rw [← pow_add, hexp]
      · ring
    have hsum_eq :
        ∑ k ∈ Finset.range ((n + 1) / 2),
            (-1 : ℝ[X]) ^ (k + 1) * C (Nat.choose (n - k) (k + 1) : ℝ) *
              (2 * X) ^ (n - 2 * k) =
          ∑ k ∈ Finset.range (n / 2 + 1),
            (-1 : ℝ[X]) ^ (k + 1) * C (Nat.choose (n - k) (k + 1) : ℝ) *
              (2 * X) ^ (n - 2 * k) := by
      rcases Nat.even_or_odd' n with ⟨q, rfl | rfl⟩
      · rw [show (2 * q + 1) / 2 = q by omega, show (2 * q) / 2 = q by omega, Finset.sum_range_succ,
          Nat.choose_eq_zero_of_lt (by omega : 2 * q - q < q + 1)]
        simp
      · rw [show (2 * q + 1 + 1) / 2 = q + 1 by omega, show (2 * q + 1) / 2 + 1 = q + 1 by omega]
    rw [hstep, hlhs, hsum_eq]; ring

/-- Pointwise evaluation of the explicit alternating monomial expansion of `U ℝ (n : ℤ)`. -/
theorem U_eval_eq_sum_monomial (n : ℕ) (x : ℝ) :
    (U ℝ (n : ℤ)).eval x =
      ∑ j ∈ Finset.range (n / 2 + 1),
        (-1 : ℝ) ^ j * (Nat.choose (n - j) j : ℝ) * (2 * x) ^ (n - 2 * j) := by
  rw [U_eq_sum_monomial]
  change (evalRingHom x) _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [evalRingHom]

end Polynomial.Chebyshev

namespace SimpleGraph

/-! ### Section 2.3: Canonical Dendrimer Trees, Bethe Trees, Vertex Degrees, and Level Parameters -/

section DendrimerAndBetheTrees

/-- Level-`j` downward branching count of the `n`-layer dendrimer tree $D_{n,k}$. -/
def dendrimerBranching (n k : ℕ) (j : ℕ) : ℕ :=
  if n = 0 then 0 else if j = 0 then k else if j < n then k - 1 else 0

theorem dendrimerBranching_def (n k j : ℕ) :
    dendrimerBranching n k j =
      if n = 0 then 0 else if j = 0 then k else if j < n then k - 1 else 0 := rfl

/-- Level-`j` downward branching count of the `n`-layer Bethe tree $B_{n,k}$. -/
def betheBranching (n k : ℕ) (j : ℕ) : ℕ :=
  if j < n then k - 1 else 0

theorem betheBranching_def (n k j : ℕ) :
    betheBranching n k j = if j < n then k - 1 else 0 := rfl

@[simp]
theorem dendrimerBranching_self (n k : ℕ) : dendrimerBranching n k n = 0 := by
  rw [dendrimerBranching_def]; split_ifs <;> omega

@[simp]
theorem betheBranching_self (n k : ℕ) : betheBranching n k n = 0 := by simp [betheBranching_def]

/-- Vertex type of the canonical `n`-layer dendrimer tree $D_{n,k}$. -/
abbrev DendrimerVertex (n k : ℕ) : Type :=
  SphericallySymmetricVertex (dendrimerBranching n k)

/-- The canonical `n`-layer dendrimer tree $D_{n,k}$. -/
def dendrimerTree (n k : ℕ) : SimpleGraph (DendrimerVertex n k) :=
  sphericallySymmetricTree (dendrimerBranching n k)

theorem dendrimerTree_def (n k : ℕ) :
    dendrimerTree n k = sphericallySymmetricTree (dendrimerBranching n k) := rfl

/-- Vertex type of the canonical `n`-layer Bethe tree $B_{n,k}$. -/
abbrev BetheVertex (n k : ℕ) : Type :=
  SphericallySymmetricVertex (betheBranching n k)

/-- The canonical `n`-layer Bethe tree $B_{n,k}$. -/
def betheTree (n k : ℕ) : SimpleGraph (BetheVertex n k) :=
  sphericallySymmetricTree (betheBranching n k)

theorem betheTree_def (n k : ℕ) :
    betheTree n k = sphericallySymmetricTree (betheBranching n k) := rfl

private lemma length_le_of_deg_eq_zero {deg : ℕ → ℕ} {n : ℕ} (hdeg : deg n = 0)
    (v : SphericallySymmetricVertex deg) : v.1.length ≤ n := by
  by_contra hgt
  have hlt : v.1[n]'(by omega) < deg n := v.2 n (by omega)
  omega

/-- Every vertex of `DendrimerVertex n k` has depth `v.1.length ≤ n`. -/
theorem DendrimerVertex.length_le (n k : ℕ) (v : DendrimerVertex n k) : v.1.length ≤ n :=
  length_le_of_deg_eq_zero (dendrimerBranching_self n k) v

/-- Every vertex of `BetheVertex n k` has depth `v.1.length ≤ n`. -/
theorem BetheVertex.length_le (n k : ℕ) (v : BetheVertex n k) : v.1.length ≤ n :=
  length_le_of_deg_eq_zero (betheBranching_self n k) v

private lemma sphericallySymmetricTree_adj_iff_parent {deg : ℕ → ℕ}
    (u v : SphericallySymmetricVertex deg) :
    (sphericallySymmetricTree deg).Adj u v ↔
      (v ≠ .root deg ∧ v.parent = u) ∨ (u ≠ .root deg ∧ u.parent = v) := by
  rw [sphericallySymmetricTree_adj, SphericallySymmetricVertex.eq_snoc_parent_iff,
    SphericallySymmetricVertex.eq_snoc_parent_iff]

/-- Computable decidability of adjacency in `dendrimerTree n k`. -/
instance instDecidableRelDendrimerTreeAdj (n k : ℕ) : DecidableRel (dendrimerTree n k).Adj :=
  fun u v ↦ decidable_of_iff
    ((v ≠ .root _ ∧ v.parent = u) ∨ (u ≠ .root _ ∧ u.parent = v))
    (by rw [dendrimerTree_def]; exact (sphericallySymmetricTree_adj_iff_parent u v).symm)

/-- Computable decidability of adjacency in `betheTree n k`. -/
instance instDecidableRelBetheTreeAdj (n k : ℕ) : DecidableRel (betheTree n k).Adj :=
  fun u v ↦ decidable_of_iff
    ((v ≠ .root _ ∧ v.parent = u) ∨ (u ≠ .root _ ∧ u.parent = v))
    (by rw [betheTree_def]; exact (sphericallySymmetricTree_adj_iff_parent u v).symm)

/-- Finiteness instance on `DendrimerVertex n k` realized via the closed root ball of radius `n`. -/
noncomputable instance instFintypeDendrimerVertex (n k : ℕ) : Fintype (DendrimerVertex n k) where
  elems := (isTree_sphericallySymmetricTree (dendrimerBranching n k)).ballFinset
    (SphericallySymmetricVertex.root _) n
  complete v := by
    rw [IsTree.mem_ballFinset_iff, vertexLength_def, dist_root_sphericallySymmetricTree]
    exact DendrimerVertex.length_le n k v

/-- Finiteness instance on `BetheVertex n k` realized via the closed root ball of radius `n`. -/
noncomputable instance instFintypeBetheVertex (n k : ℕ) : Fintype (BetheVertex n k) where
  elems := (isTree_sphericallySymmetricTree (betheBranching n k)).ballFinset
    (SphericallySymmetricVertex.root _) n
  complete v := by
    rw [IsTree.mem_ballFinset_iff, vertexLength_def, dist_root_sphericallySymmetricTree]
    exact BetheVertex.length_le n k v

/-- The canonical dendrimer graph `dendrimerTree n k` is a tree. -/
theorem isTree_dendrimerTree (n k : ℕ) : (dendrimerTree n k).IsTree := by
  rw [dendrimerTree_def]; exact isTree_sphericallySymmetricTree _

/-- The canonical Bethe graph `betheTree n k` is a tree. -/
theorem isTree_betheTree (n k : ℕ) : (betheTree n k).IsTree := by
  rw [betheTree_def]; exact isTree_sphericallySymmetricTree _

@[simp]
theorem dist_root_dendrimerTree (n k : ℕ) (v : DendrimerVertex n k) :
    (dendrimerTree n k).dist (.root _) v = v.1.length := by
  rw [dendrimerTree_def]; exact dist_root_sphericallySymmetricTree _ v

@[simp]
theorem dist_root_betheTree (n k : ℕ) (v : BetheVertex n k) :
    (betheTree n k).dist (.root _) v = v.1.length := by
  rw [betheTree_def]; exact dist_root_sphericallySymmetricTree _ v

/-- Vertices at the same level of `dendrimerTree n k` are never adjacent. -/
theorem not_adj_dendrimerTree_of_length_eq {n k : ℕ} {u v : DendrimerVertex n k}
    (h : u.1.length = v.1.length) : ¬ (dendrimerTree n k).Adj u v := by
  rw [dendrimerTree_def, sphericallySymmetricTree_adj]
  rintro (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) <;> simp at h

/-- Vertices at the same level of `betheTree n k` are never adjacent. -/
theorem not_adj_betheTree_of_length_eq {n k : ℕ} {u v : BetheVertex n k}
    (h : u.1.length = v.1.length) : ¬ (betheTree n k).Adj u v := by
  rw [betheTree_def, sphericallySymmetricTree_adj]
  rintro (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) <;> simp at h

/-! #### Exact Vertex Degree Formulas -/

private lemma ncard_neighborSet_sphericallySymmetricTree (deg : ℕ → ℕ)
    (v : SphericallySymmetricVertex deg) :
    ((sphericallySymmetricTree deg).neighborSet v).ncard =
      if v.1.length = 0 then deg 0 else deg v.1.length + 1 := by
  rw [(sphericallySymmetricTree deg).ncard_neighborSet v,
    ← (sphericallySymmetricTree deg).card_neighborFinset_eq_degree v]
  by_cases hv0 : v.1.length = 0
  · have hv_root : v = .root deg := Subtype.ext (List.eq_nil_of_length_eq_zero hv0)
    subst hv_root
    simp only [SphericallySymmetricVertex.root_val, List.length_nil, ↓reduceIte]
    have hset : (sphericallySymmetricTree deg).neighborFinset (.root deg) =
        (isTree_sphericallySymmetricTree deg).childrenFinset (.root deg) (.root deg) := by
      ext w
      rw [mem_neighborFinset, IsTree.mem_childrenFinset_iff, isChild_sphericallySymmetricTree_iff,
        sphericallySymmetricTree_adj]
      refine ⟨fun h ↦ ?_, fun h ↦ Or.inl h⟩
      rcases h with h | ⟨_, _, hroot⟩
      · exact h
      · have hlen := congrArg (fun x : SphericallySymmetricVertex deg ↦ x.1.length) hroot
        simp at hlen
    rw [hset, card_childrenFinset_sphericallySymmetricTree]; rfl
  · simp only [hv0, ↓reduceIte]
    have hne_root : v ≠ .root deg := fun h ↦ by
      rw [h, SphericallySymmetricVertex.root_val, List.length_nil] at hv0; exact hv0 rfl
    have hset : (sphericallySymmetricTree deg).neighborFinset v =
        insert v.parent ((isTree_sphericallySymmetricTree deg).childrenFinset (.root deg) v) := by
      classical
      ext w
      rw [mem_neighborFinset, Finset.mem_insert, IsTree.mem_childrenFinset_iff,
        isChild_sphericallySymmetricTree_iff, sphericallySymmetricTree_adj,
        SphericallySymmetricVertex.eq_snoc_parent_iff,
        SphericallySymmetricVertex.eq_snoc_parent_iff]
      simp only [@eq_comm _ w v.parent]
      tauto
    have hnot_mem : v.parent ∉
        (isTree_sphericallySymmetricTree deg).childrenFinset (.root deg) v := by
      rw [IsTree.mem_childrenFinset_iff, isChild_sphericallySymmetricTree_iff]
      rintro ⟨_, _, hpar⟩
      have hlen := congrArg (fun x : SphericallySymmetricVertex deg ↦ x.1.length) hpar
      simp only [SphericallySymmetricVertex.parent_val, List.length_dropLast,
        SphericallySymmetricVertex.snoc_val, List.length_append, List.length_singleton] at hlen
      omega
    classical
    rw [hset, Finset.card_insert_of_notMem hnot_mem, card_childrenFinset_sphericallySymmetricTree,
      add_comm]

/-- Every internal vertex (`v.1.length < n`) of `dendrimerTree n k` (`1 ≤ n`, `2 ≤ k`) has degree
`k`. -/
theorem degree_dendrimerTree_of_lt {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k)
    {v : DendrimerVertex n k} (hv : v.1.length < n) :
    (dendrimerTree n k).degree v = k := by
  rw [← (dendrimerTree n k).ncard_neighborSet v, dendrimerTree_def,
    ncard_neighborSet_sphericallySymmetricTree]
  split_ifs with h0
  · simp [dendrimerBranching_def, show n ≠ 0 by omega]
  · simp only [dendrimerBranching_def, show n ≠ 0 by omega, h0, hv, ↓reduceIte]; omega

/-- Every pendant vertex (`v.1.length = n`) of `dendrimerTree n k` (`1 ≤ n`) has degree `1`. -/
theorem degree_dendrimerTree_of_eq {n k : ℕ} (hn : 1 ≤ n)
    {v : DendrimerVertex n k} (hv : v.1.length = n) :
    (dendrimerTree n k).degree v = 1 := by
  rw [← (dendrimerTree n k).ncard_neighborSet v, dendrimerTree_def,
    ncard_neighborSet_sphericallySymmetricTree, hv]
  simp [show n ≠ 0 by omega]

/-- The root (`v.1.length = 0`) of `betheTree n k` (`1 ≤ n`) has degree `k - 1`. -/
theorem degree_betheTree_of_eq_zero {n k : ℕ} (hn : 1 ≤ n)
    {v : BetheVertex n k} (hv : v.1.length = 0) :
    (betheTree n k).degree v = k - 1 := by
  rw [← (betheTree n k).ncard_neighborSet v, betheTree_def,
    ncard_neighborSet_sphericallySymmetricTree]
  simp [hv, betheBranching_def, show 0 < n by omega]

/-- Every non-root internal vertex (`1 ≤ v.1.length` and `v.1.length < n`) of `betheTree n k`
(`2 ≤ k`) has degree `k`. -/
theorem degree_betheTree_of_pos_of_lt {n k : ℕ} (hk : 2 ≤ k)
    {v : BetheVertex n k} (hv0 : 1 ≤ v.1.length) (hvn : v.1.length < n) :
    (betheTree n k).degree v = k := by
  rw [← (betheTree n k).ncard_neighborSet v, betheTree_def,
    ncard_neighborSet_sphericallySymmetricTree]
  simp only [show v.1.length ≠ 0 by omega, betheBranching_def, hvn, ↓reduceIte]; omega

/-- Every pendant vertex (`v.1.length = n`) of `betheTree n k` (`1 ≤ n`) has degree `1`. -/
theorem degree_betheTree_of_eq {n k : ℕ} (hn : 1 ≤ n)
    {v : BetheVertex n k} (hv : v.1.length = n) :
    (betheTree n k).degree v = 1 := by
  rw [← (betheTree n k).ncard_neighborSet v, betheTree_def,
    ncard_neighborSet_sphericallySymmetricTree, hv]
  simp [show n ≠ 0 by omega]

/-! #### Level Parameters, Ratios, Differences, and Total Vertex / Edge Counts -/

/-- Number of vertices at level `j` from the root of `dendrimerTree n k`. -/
noncomputable def dendrimerLevelCard (n k j : ℕ) : ℕ :=
  ((isTree_dendrimerTree n k).levelFinset (SphericallySymmetricVertex.root _) j).card

theorem dendrimerLevelCard_def (n k j : ℕ) :
    dendrimerLevelCard n k j =
      ((isTree_dendrimerTree n k).levelFinset (SphericallySymmetricVertex.root _) j).card := rfl

/-- Bottom-up level vertex count $N_s = \mathrm{dendrimerLevelCard}\; n\; k\; (n - s)$ of
`dendrimerTree n k`, so that $N_{n - j}$ counts vertices at level `j` for `j ≤ n`. -/
noncomputable def dendrimerBottomLevelCount (n k s : ℕ) : ℕ :=
  dendrimerLevelCard n k (n - s)

theorem dendrimerBottomLevelCount_def (n k s : ℕ) :
    dendrimerBottomLevelCount n k s = dendrimerLevelCard n k (n - s) := rfl

/-- Adjacent-level ratio $m_s = N_s / N_{s+1}$ of `dendrimerTree n k`. -/
noncomputable def dendrimerLevelRatio (n k s : ℕ) : ℕ :=
  dendrimerBottomLevelCount n k s / dendrimerBottomLevelCount n k (s + 1)

theorem dendrimerLevelRatio_def (n k s : ℕ) :
    dendrimerLevelRatio n k s =
      dendrimerBottomLevelCount n k s / dendrimerBottomLevelCount n k (s + 1) := rfl

/-- Number of vertices at level `j` from the root of `betheTree n k`. -/
noncomputable def betheLevelCard (n k j : ℕ) : ℕ :=
  ((isTree_betheTree n k).levelFinset (SphericallySymmetricVertex.root _) j).card

theorem betheLevelCard_def (n k j : ℕ) :
    betheLevelCard n k j =
      ((isTree_betheTree n k).levelFinset (SphericallySymmetricVertex.root _) j).card := rfl

/-- Bottom-up level vertex count $N'_s = \mathrm{betheLevelCard}\; n\; k\; (n - s)$ of
`betheTree n k`, so that $N'_{n - j}$ counts vertices at level `j` for `j ≤ n`. -/
noncomputable def betheBottomLevelCount (n k s : ℕ) : ℕ :=
  betheLevelCard n k (n - s)

theorem betheBottomLevelCount_def (n k s : ℕ) :
    betheBottomLevelCount n k s = betheLevelCard n k (n - s) := rfl

/-- Adjacent-level ratio $m'_s = N'_s / N'_{s+1}$ of `betheTree n k`. -/
noncomputable def betheLevelRatio (n k s : ℕ) : ℕ :=
  betheBottomLevelCount n k s / betheBottomLevelCount n k (s + 1)

theorem betheLevelRatio_def (n k s : ℕ) :
    betheLevelRatio n k s =
      betheBottomLevelCount n k s / betheBottomLevelCount n k (s + 1) := rfl

private lemma dendrimerLevelCard_eq_prod (n k j : ℕ) :
    dendrimerLevelCard n k j = ∏ i ∈ Finset.range j, dendrimerBranching n k i := by
  rw [dendrimerLevelCard_def, ← card_levelFinset_sphericallySymmetricTree]
  congr 1

private lemma betheLevelCard_eq_prod (n k j : ℕ) :
    betheLevelCard n k j = ∏ i ∈ Finset.range j, betheBranching n k i := by
  rw [betheLevelCard_def, ← card_levelFinset_sphericallySymmetricTree]
  congr 1

@[simp]
theorem dendrimerLevelCard_zero (n k : ℕ) : dendrimerLevelCard n k 0 = 1 := by
  rw [dendrimerLevelCard_eq_prod, Finset.prod_range_zero]

/-- For `1 ≤ n` and `1 ≤ j ≤ n`, level `j` of `dendrimerTree n k` has `k * (k - 1) ^ (j - 1)`
vertices. -/
theorem dendrimerLevelCard_eq_mul_pow {n k j : ℕ} (hn : 1 ≤ n) (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    dendrimerLevelCard n k j = k * (k - 1) ^ (j - 1) := by
  rw [dendrimerLevelCard_eq_prod]
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  rw [Finset.prod_range_succ', Nat.add_sub_cancel]
  have h0 : dendrimerBranching n k 0 = k := by simp [dendrimerBranching_def, show n ≠ 0 by omega]
  have hrest : ∏ i ∈ Finset.range m, dendrimerBranching n k (i + 1) = (k - 1) ^ m := by
    calc
      ∏ i ∈ Finset.range m, dendrimerBranching n k (i + 1)
        = ∏ _i ∈ Finset.range m, (k - 1) := Finset.prod_congr rfl fun i hi ↦ by
            have hlt : i < m := Finset.mem_range.mp hi
            simp [dendrimerBranching_def, show n ≠ 0 by omega, show i + 1 < n by omega]
      _ = (k - 1) ^ m := by rw [Finset.prod_const, Finset.card_range]
  rw [h0, hrest, mul_comm]

/-- For `j ≤ n`, the bottom-indexed dendrimer level count `N_{n - j}` equals the depth-`j` level
cardinality `dendrimerLevelCard n k j`. -/
theorem dendrimerBottomLevelCount_sub_eq {n j : ℕ} (k : ℕ) (hjn : j ≤ n) :
    dendrimerBottomLevelCount n k (n - j) = dendrimerLevelCard n k j := by
  rw [dendrimerBottomLevelCount_def, Nat.sub_sub_self hjn]

@[simp]
theorem dendrimerBottomLevelCount_self (n k : ℕ) : dendrimerBottomLevelCount n k n = 1 := by
  rw [dendrimerBottomLevelCount_def, Nat.sub_self, dendrimerLevelCard_zero]

/-- For `1 ≤ n` and `1 ≤ j ≤ n`, $N_{n - j} = k (k - 1)^{j - 1}$. -/
theorem dendrimerBottomLevelCount_sub_eq_mul_pow {n k j : ℕ} (hn : 1 ≤ n) (hj1 : 1 ≤ j)
    (hjn : j ≤ n) :
    dendrimerBottomLevelCount n k (n - j) = k * (k - 1) ^ (j - 1) := by
  rw [dendrimerBottomLevelCount_sub_eq k hjn, dendrimerLevelCard_eq_mul_pow hn hj1 hjn]

/-- Closed form of $N_s$ for `s < n`: `dendrimerBottomLevelCount n k s = k * (k - 1) ^ (n - 1 - s)`.
-/
theorem dendrimerBottomLevelCount_eq_mul_pow {n k s : ℕ} (hs : s < n) :
    dendrimerBottomLevelCount n k s = k * (k - 1) ^ (n - 1 - s) := by
  rw [dendrimerBottomLevelCount_def,
    dendrimerLevelCard_eq_mul_pow (by omega) (by omega) (Nat.sub_le n s)]
  congr 2; omega

/-- Every bottom-indexed dendrimer level count `N_s` (`s ≤ n`) is positive when `2 ≤ k`. -/
theorem dendrimerBottomLevelCount_pos {n k s : ℕ} (hk : 2 ≤ k) (hs : s ≤ n) :
    0 < dendrimerBottomLevelCount n k s := by
  rcases eq_or_lt_of_le hs with rfl | hlt
  · simp
  · rw [dendrimerBottomLevelCount_eq_mul_pow hlt]; exact mul_pos (by omega) (Nat.pow_pos (by omega))

/-- At `s = n - 1` (`1 ≤ n`), the top dendrimer level ratio satisfies $m_{n - 1} = k$. -/
theorem dendrimerLevelRatio_pred {n : ℕ} (k : ℕ) (hn : 1 ≤ n) :
    dendrimerLevelRatio n k (n - 1) = k := by
  rw [dendrimerLevelRatio_def, show n - 1 + 1 = n by omega, dendrimerBottomLevelCount_self,
    Nat.div_one, dendrimerBottomLevelCount_eq_mul_pow (by omega)]; simp

/-- For `2 ≤ k` and `s + 2 ≤ n`, the dendrimer level ratio satisfies $m_s = k - 1$. -/
theorem dendrimerLevelRatio_of_add_two_le {n k s : ℕ} (hk : 2 ≤ k) (hs : s + 2 ≤ n) :
    dendrimerLevelRatio n k s = k - 1 := by
  rw [dendrimerLevelRatio_def, dendrimerBottomLevelCount_eq_mul_pow (by omega),
    dendrimerBottomLevelCount_eq_mul_pow (by omega)]
  have hexp : n - 1 - s = (n - 1 - (s + 1)) + 1 := by omega
  have hpos : 0 < k * (k - 1) ^ (n - 1 - (s + 1)) := mul_pos (by omega) (Nat.pow_pos (by omega))
  rw [hexp, pow_succ, ← mul_assoc, mul_comm (k * _), Nat.mul_div_cancel _ hpos]

/-- Exact multiplicative relation $N_s = m_s N_{s + 1}$ for `2 ≤ k` and `s < n`. -/
theorem dendrimerBottomLevelCount_eq_levelRatio_mul {n k s : ℕ} (hk : 2 ≤ k) (hs : s < n) :
    dendrimerBottomLevelCount n k s =
      dendrimerLevelRatio n k s * dendrimerBottomLevelCount n k (s + 1) := by
  by_cases hs2 : s + 2 ≤ n
  · rw [dendrimerLevelRatio_of_add_two_le hk hs2, dendrimerBottomLevelCount_eq_mul_pow hs,
      dendrimerBottomLevelCount_eq_mul_pow (by omega),
      show n - 1 - s = (n - 1 - (s + 1)) + 1 by omega, pow_succ]; ring
  · have hsn : s = n - 1 := by omega
    subst hsn
    rw [dendrimerLevelRatio_pred k (by omega), show n - 1 + 1 = n by omega,
      dendrimerBottomLevelCount_self, mul_one, dendrimerBottomLevelCount_eq_mul_pow (by omega)]
    simp

/-- First dendrimer level difference $N_{n - 1} - N_n = k - 1$ for `1 ≤ n`. -/
theorem dendrimerBottomLevelCount_pred_sub_self {n : ℕ} (k : ℕ) (hn : 1 ≤ n) :
    dendrimerBottomLevelCount n k (n - 1) - dendrimerBottomLevelCount n k n = k - 1 := by
  rw [dendrimerBottomLevelCount_self, dendrimerBottomLevelCount_eq_mul_pow (by omega)]; simp

/-- General dendrimer level difference $N_{n - j} - N_{n - j + 1} = k (k - 1)^{j - 2} (k - 2)$ for
`2 ≤ k` and `2 ≤ j ≤ n`. -/
theorem dendrimerBottomLevelCount_sub_sub {n k j : ℕ} (hk : 2 ≤ k) (hj2 : 2 ≤ j) (hjn : j ≤ n) :
    dendrimerBottomLevelCount n k (n - j) - dendrimerBottomLevelCount n k (n - j + 1) =
      k * (k - 1) ^ (j - 2) * (k - 2) := by
  rw [show n - j + 1 = n - (j - 1) by omega,
    dendrimerBottomLevelCount_sub_eq_mul_pow (by omega) (by omega) hjn,
    dendrimerBottomLevelCount_sub_eq_mul_pow (by omega) (by omega) (by omega),
    show j - 1 - 1 = j - 2 by omega, show j - 1 = (j - 2) + 1 by omega, pow_succ, ← mul_assoc]
  conv_lhs => enter [2]; rw [← mul_one (k * (k - 1) ^ (j - 2))]
  rw [← Nat.mul_sub_left_distrib, show k - 1 - 1 = k - 2 by omega]

@[simp]
theorem betheLevelCard_zero (n k : ℕ) : betheLevelCard n k 0 = 1 := by
  rw [betheLevelCard_eq_prod, Finset.prod_range_zero]

/-- For `j ≤ n`, level `j` of `betheTree n k` has `(k - 1) ^ j` vertices. -/
theorem betheLevelCard_eq_pow {n k j : ℕ} (hjn : j ≤ n) :
    betheLevelCard n k j = (k - 1) ^ j := by
  rw [betheLevelCard_eq_prod]
  calc
    ∏ i ∈ Finset.range j, betheBranching n k i
      = ∏ _i ∈ Finset.range j, (k - 1) := Finset.prod_congr rfl fun i hi ↦ by
          have hlt : i < j := Finset.mem_range.mp hi
          simp [betheBranching_def, show i < n by omega]
    _ = (k - 1) ^ j := by rw [Finset.prod_const, Finset.card_range]

/-- For `j ≤ n`, the bottom-indexed Bethe level count `N'_{n - j}` equals the depth-`j` level
cardinality `betheLevelCard n k j`. -/
theorem betheBottomLevelCount_sub_eq {n j : ℕ} (k : ℕ) (hjn : j ≤ n) :
    betheBottomLevelCount n k (n - j) = betheLevelCard n k j := by
  rw [betheBottomLevelCount_def, Nat.sub_sub_self hjn]

/-- For `j ≤ n`, $N'_{n - j} = (k - 1)^j$. -/
theorem betheBottomLevelCount_sub_eq_pow {n k j : ℕ} (hjn : j ≤ n) :
    betheBottomLevelCount n k (n - j) = (k - 1) ^ j := by
  rw [betheBottomLevelCount_sub_eq k hjn, betheLevelCard_eq_pow hjn]

/-- Closed form of $N'_s$: `betheBottomLevelCount n k s = (k - 1) ^ (n - s)`. -/
theorem betheBottomLevelCount_eq_pow (n k s : ℕ) :
    betheBottomLevelCount n k s = (k - 1) ^ (n - s) := by
  rw [betheBottomLevelCount_def, betheLevelCard_eq_pow (Nat.sub_le n s)]

/-- Every bottom-indexed Bethe level count `N'_s` is positive when `2 ≤ k`. -/
theorem betheBottomLevelCount_pos {n k : ℕ} (s : ℕ) (hk : 2 ≤ k) :
    0 < betheBottomLevelCount n k s := by
  rw [betheBottomLevelCount_eq_pow]; exact Nat.pow_pos (by omega)

/-- Exact multiplicative relation $N'_s = (k - 1) N'_{s + 1}$ for `s < n`. -/
theorem betheBottomLevelCount_eq_mul_succ {n k s : ℕ} (hs : s < n) :
    betheBottomLevelCount n k s = (k - 1) * betheBottomLevelCount n k (s + 1) := by
  rw [betheBottomLevelCount_eq_pow, betheBottomLevelCount_eq_pow,
    show n - s = (n - (s + 1)) + 1 by omega, pow_succ']

/-- For `2 ≤ k` and `s < n`, the Bethe level ratio satisfies $m'_s = k - 1$. -/
theorem betheLevelRatio_eq {n k s : ℕ} (hk : 2 ≤ k) (hs : s < n) :
    betheLevelRatio n k s = k - 1 := by
  rw [betheLevelRatio_def, betheBottomLevelCount_eq_mul_succ hs,
    Nat.mul_div_cancel _ (betheBottomLevelCount_pos (s + 1) hk)]

/-- Bethe level difference $N'_{n - j} - N'_{n - j + 1} = (k - 1)^{j - 1} (k - 2)$ for `2 ≤ k` and
`1 ≤ j ≤ n`. -/
theorem betheBottomLevelCount_sub_sub {n k j : ℕ} (hk : 2 ≤ k) (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    betheBottomLevelCount n k (n - j) - betheBottomLevelCount n k (n - j + 1) =
      (k - 1) ^ (j - 1) * (k - 2) := by
  rw [show n - j + 1 = n - (j - 1) by omega, betheBottomLevelCount_sub_eq_pow hjn,
    betheBottomLevelCount_sub_eq_pow (by omega)]
  have hexp : j = (j - 1) + 1 := by omega
  conv_lhs => enter [1]; rw [hexp, pow_succ]
  conv_lhs => enter [2]; rw [← mul_one ((k - 1) ^ (j - 1))]
  rw [← Nat.mul_sub_left_distrib, show k - 1 - 1 = k - 2 by omega]

/-- Total vertex count of `DendrimerVertex n k` as the sum of its `n + 1` level cardinalities. -/
theorem card_dendrimerVertex (n k : ℕ) :
    Fintype.card (DendrimerVertex n k) =
      ∑ j ∈ Finset.range (n + 1), dendrimerLevelCard n k j := by
  have huniv :
      (Finset.univ : Finset (DendrimerVertex n k)) =
        (Finset.range (n + 1)).biUnion
          ((isTree_dendrimerTree n k).levelFinset (SphericallySymmetricVertex.root _)) := by
    ext v
    simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, IsTree.mem_levelFinset_iff,
      dist_root_dendrimerTree, true_iff]
    exact ⟨v.1.length, Nat.lt_succ_of_le (DendrimerVertex.length_le n k v), rfl⟩
  rw [← Finset.card_univ, huniv, Finset.card_biUnion]
  · rfl
  · exact fun _ _ _ _ hij ↦
      (isTree_dendrimerTree n k).disjoint_levelFinset_of_ne (SphericallySymmetricVertex.root _) hij

/-- Total vertex count of `BetheVertex n k` equals $\sum_{j=0}^n (k - 1)^j$. -/
theorem card_betheVertex (n k : ℕ) :
    Fintype.card (BetheVertex n k) = ∑ j ∈ Finset.range (n + 1), (k - 1) ^ j := by
  have huniv :
      (Finset.univ : Finset (BetheVertex n k)) =
        (Finset.range (n + 1)).biUnion
          ((isTree_betheTree n k).levelFinset (SphericallySymmetricVertex.root _)) := by
    ext v
    simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, IsTree.mem_levelFinset_iff,
      dist_root_betheTree, true_iff]
    exact ⟨v.1.length, Nat.lt_succ_of_le (BetheVertex.length_le n k v), rfl⟩
  rw [← Finset.card_univ, huniv, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun j hj ↦
      betheLevelCard_eq_pow (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  · exact fun _ _ _ _ hij ↦
      (isTree_betheTree n k).disjoint_levelFinset_of_ne (SphericallySymmetricVertex.root _) hij

/-- Tree edge-vertex relation `|E(D_{n,k})| + 1 = |V(D_{n,k})|` on `dendrimerTree n k`. -/
theorem card_edgeFinset_dendrimerTree_add_one (n k : ℕ) :
    (dendrimerTree n k).edgeFinset.card + 1 = Fintype.card (DendrimerVertex n k) :=
  (isTree_dendrimerTree n k).card_edgeFinset

/-- Tree edge-vertex relation `|E(B_{n,k})| + 1 = |V(B_{n,k})|` on `betheTree n k`. -/
theorem card_edgeFinset_betheTree_add_one (n k : ℕ) :
    (betheTree n k).edgeFinset.card + 1 = Fintype.card (BetheVertex n k) :=
  (isTree_betheTree n k).card_edgeFinset

end DendrimerAndBetheTrees

end SimpleGraph

end Papers.arxiv_2610_10107
