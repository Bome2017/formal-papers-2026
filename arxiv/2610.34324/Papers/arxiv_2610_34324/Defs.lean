module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avinash Bhardwaj, Vishnu Narayanan,
   "Optimal solution ranks in the Max-Cut semidefinite relaxation", arXiv:2610.34324,
   https://arxiv.org/abs/2610.34324. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Elliptope.ExtremePoints
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix

import Mathlib.Analysis.Convex.KreinMilman

/-!
# Max-Cut Semidefinite Relaxation, Optimal Face, and Barvinok–Pataki Bound

This module develops the foundational definitions and Section 1 results for the Goemans–Williamson
semidefinite relaxation of Max-Cut on finite weighted graphs:

1. **Weighted graphs and unweighted embedding**: `MaxCut.WeightedGraph` models graphs with
   symmetric, loopless, nonnegative real edge weights, together with the empty weighted graph
   `MaxCut.WeightedGraph.bot`, vertex reindexing `MaxCut.WeightedGraph.reindex`, and the faithful
   embedding `MaxCut.WeightedGraph.ofSimpleGraph` of simple graphs as `{0, 1}`-weighted graphs.
2. **Weighted Laplacian**: `MaxCut.WeightedGraph.laplacian` defines `L = Diag(A 1) - A`, proves
   symmetry, Hermiticity, `L *ᵥ 1 = 0`, the quadratic-form identity
   `x ⬝ᵥ (L *ᵥ x) = (1 / 2) ∑_{i, j} a_{ij} (x_i - x_j)^2`, positive semidefiniteness, and
   compatibility with `SimpleGraph.lapMatrix` and vertex reindexing.
3. **Max-Cut SDP objective and combinatorial cuts**: `MaxCut.WeightedGraph.sdpObj` defines
   `(1 / 4) ⟨L, X⟩`, establishing linearity, continuity, trace and off-diagonal representations,
   nonnegativity and upper bounds on the elliptope, cut Gram matrices `MaxCut.cutGram`, the rank-1
   elliptope characterization `MaxCut.mem_elliptope_and_rank_eq_one_iff`, combinatorial cut values
   `MaxCut.WeightedGraph.cutValue`, and `MaxCut.WeightedGraph.maxCut ≤ MaxCut.WeightedGraph.sdpVal`.
4. **Optimal value, optimal face, optimal rank, and uniqueness**: `MaxCut.WeightedGraph.sdpVal`,
   `MaxCut.WeightedGraph.optFace`, `MaxCut.WeightedGraph.optRank`, and
   `MaxCut.WeightedGraph.IsUniqueOpt`, proving compactness, convexity, extremality, exactness at
   rank `1` (`MaxCut.WeightedGraph.optRank_eq_one_iff_maxCut_eq_sdpVal`), and isomorphism
   invariance.
5. **Barvinok–Pataki rank bound**: `MaxCut.rbp` defines the Barvinok–Pataki threshold
   `max {r : r (r + 1) / 2 ≤ n}`, evaluates it at triangular numbers and as
   `⌊(√(8n + 1) - 1) / 2⌋`, proves that `optFace` contains an extreme point of the elliptope, and
   deduces `MaxCut.WeightedGraph.optRank_le_rbp` (`G.optRank ≤ rbp n`).

## Main declarations

* `MaxCut.WeightedGraph`, `MaxCut.WeightedGraph.bot`, `MaxCut.WeightedGraph.ofSimpleGraph`,
  `MaxCut.WeightedGraph.reindex`: symmetric nonnegative loopless weighted graphs and simple graph
  embeddings.
* `MaxCut.WeightedGraph.laplacian`: weighted graph Laplacian and positive semidefiniteness.
* `MaxCut.WeightedGraph.sdpObj`, `MaxCut.cutGram`, `MaxCut.WeightedGraph.cutValue`,
  `MaxCut.WeightedGraph.maxCut`: Max-Cut SDP objective, cut Gram matrices, and maximum cut value.
* `MaxCut.WeightedGraph.sdpVal`, `MaxCut.WeightedGraph.optFace`,
  `MaxCut.WeightedGraph.optRank`, `MaxCut.WeightedGraph.IsUniqueOpt`: SDP optimal value, optimal
  face, minimum optimal rank, and uniqueness predicate.
* `MaxCut.rbp`, `MaxCut.rbp_eq_floor_sqrt`,
  `MaxCut.WeightedGraph.exists_mem_elliptopeExtremePoints_mem_optFace`,
  `MaxCut.WeightedGraph.optRank_le_rbp`: Barvinok–Pataki rank bound.

## Source correspondence

Corresponds to `kneser.tex`, Section 1:
* `\label{sec:intro}` definitions: `MaxCut.WeightedGraph`, `MaxCut.WeightedGraph.laplacian`,
  `MaxCut.WeightedGraph.sdpObj`, `MaxCut.cutGram`, `MaxCut.mem_elliptope_and_rank_eq_one_iff`,
  `MaxCut.WeightedGraph.sdpVal`, `MaxCut.WeightedGraph.optFace`,
  `MaxCut.WeightedGraph.optRank`, `MaxCut.WeightedGraph.IsUniqueOpt`,
  `MaxCut.WeightedGraph.optRank_eq_one_iff_maxCut_eq_sdpVal`.
* `\label{eq:bp}`: `MaxCut.rbp`, `MaxCut.rbp_eq_floor_sqrt`, `MaxCut.rbp_choose_two`,
  `MaxCut.WeightedGraph.exists_mem_elliptopeExtremePoints_mem_optFace`,
  `MaxCut.WeightedGraph.optRank_le_rbp`.

## Formalization Notes

None.
-/

@[expose] public section

namespace MaxCut

open Matrix

noncomputable section

/-! ### 1. Weighted graphs and simple graph embedding -/

/-- A graph on vertex type `V` equipped with symmetric, loopless, nonnegative real edge weights. -/
@[ext]
structure WeightedGraph (V : Type*) where
  /-- Edge weight function between vertices. -/
  adj : V → V → ℝ
  /-- Symmetry of edge weights. -/
  symm : ∀ u v, adj u v = adj v u
  /-- Zero edge weight on self-loops. -/
  loopless : ∀ v, adj v v = 0
  /-- Nonnegativity of edge weights. -/
  nonneg : ∀ u v, 0 ≤ adj u v

namespace WeightedGraph

@[simp, grind =]
theorem adj_self {V : Type*} (G : WeightedGraph V) (v : V) : G.adj v v = 0 :=
  G.loopless v

/-- Edge weights are symmetric. -/
theorem adj_comm {V : Type*} (G : WeightedGraph V) (u v : V) : G.adj u v = G.adj v u :=
  G.symm u v

/-- Edge weights are nonnegative. -/
theorem adj_nonneg {V : Type*} (G : WeightedGraph V) (u v : V) : 0 ≤ G.adj u v :=
  G.nonneg u v

/-- The empty weighted graph on `V` with all edge weights equal to `0`. -/
def bot (V : Type*) : WeightedGraph V where
  adj _ _ := 0
  symm _ _ := rfl
  loopless _ := rfl
  nonneg _ _ := le_rfl

/-- Default empty weighted graph instance. -/
instance {V : Type*} : Inhabited (WeightedGraph V) :=
  ⟨bot V⟩

@[simp, grind =]
theorem bot_adj {V : Type*} (u v : V) : (bot V).adj u v = 0 :=
  rfl

/-- Embed a simple graph `G` as a `{0, 1}`-weighted graph with unit weight on each edge. -/
def ofSimpleGraph {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] : WeightedGraph V where
  adj u v := if G.Adj u v then 1 else 0
  symm u v := by simp only [G.adj_comm]
  loopless v := by simp
  nonneg u v := by split_ifs <;> norm_num

/-- Definitional equation for `WeightedGraph.ofSimpleGraph`. -/
theorem ofSimpleGraph_def {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] :
    (ofSimpleGraph G).adj = fun u v ↦ if G.Adj u v then 1 else 0 :=
  rfl

@[simp, grind =]
theorem ofSimpleGraph_adj {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    (ofSimpleGraph G).adj u v = if G.Adj u v then 1 else 0 :=
  rfl

/-- `WeightedGraph.ofSimpleGraph` is injective as a map from simple graphs on `V`. -/
theorem ofSimpleGraph_injective {V : Type*} {G H : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (h : ofSimpleGraph G = ofSimpleGraph H) : G = H := by
  ext u v
  have hadj := congrArg (fun K ↦ K.adj u v) h
  simp only [ofSimpleGraph_adj] at hadj
  by_cases hG : G.Adj u v <;> by_cases hH : H.Adj u v <;> simp [hG, hH] at hadj
  · exact iff_of_true hG hH
  · exact iff_of_false hG hH

/-- Reindex the vertex set of a weighted graph along an equivalence `e : V ≃ W`. -/
def reindex {V W : Type*} (e : V ≃ W) (G : WeightedGraph V) : WeightedGraph W where
  adj u v := G.adj (e.symm u) (e.symm v)
  symm u v := G.symm (e.symm u) (e.symm v)
  loopless v := G.loopless (e.symm v)
  nonneg u v := G.nonneg (e.symm u) (e.symm v)

/-- Definitional equation for `WeightedGraph.reindex`. -/
theorem reindex_def {V W : Type*} (e : V ≃ W) (G : WeightedGraph V) :
    (G.reindex e).adj = fun u v ↦ G.adj (e.symm u) (e.symm v) :=
  rfl

@[simp, grind =]
theorem reindex_adj {V W : Type*} (e : V ≃ W) (G : WeightedGraph V) (u v : W) :
    (G.reindex e).adj u v = G.adj (e.symm u) (e.symm v) :=
  rfl

/-- Reindexing an unweighted simple graph along a graph isomorphism gives the image graph. -/
theorem reindex_ofSimpleGraph_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (φ : G ≃g H) :
    (ofSimpleGraph G).reindex φ.toEquiv = ofSimpleGraph H := by
  ext u v
  simp only [reindex_adj, ofSimpleGraph_adj]
  have hiff : G.Adj (φ.toEquiv.symm u) (φ.toEquiv.symm v) ↔ H.Adj u v := φ.symm.map_rel_iff
  by_cases hG : G.Adj (φ.toEquiv.symm u) (φ.toEquiv.symm v) <;> by_cases hH : H.Adj u v
  · simp [hG, hH]
  · exact absurd (hiff.mp hG) hH
  · exact absurd (hiff.mpr hH) hG
  · simp [hG, hH]

end WeightedGraph

/-! ### 2. Weighted Laplacian -/

namespace WeightedGraph

/-- The weighted graph Laplacian `L = Diag(A 1) - A` on a finite vertex type `V`. -/
def laplacian {V : Type*} [Fintype V] [DecidableEq V] (G : WeightedGraph V) :
    Matrix V V ℝ :=
  Matrix.diagonal (fun i ↦ ∑ k, G.adj i k) - Matrix.of G.adj

/-- Definitional equation for `WeightedGraph.laplacian`. -/
theorem laplacian_def {V : Type*} [Fintype V] [DecidableEq V] (G : WeightedGraph V) :
    G.laplacian = Matrix.diagonal (fun i ↦ ∑ k, G.adj i k) - Matrix.of G.adj :=
  rfl

@[simp, grind =]
theorem laplacian_apply {V : Type*} [Fintype V] [DecidableEq V] (G : WeightedGraph V)
    (i j : V) :
    G.laplacian i j = (if i = j then ∑ k, G.adj i k else 0) - G.adj i j := by
  simp [laplacian, Matrix.diagonal_apply]

/-- Diagonal entries of the weighted Laplacian equal the weighted vertex degrees. -/
theorem laplacian_apply_eq {V : Type*} [Fintype V] [DecidableEq V] (G : WeightedGraph V)
    (i : V) :
    G.laplacian i i = ∑ k, G.adj i k := by
  simp

/-- Off-diagonal entries of the weighted Laplacian equal negated edge weights. -/
theorem laplacian_apply_ne {V : Type*} [Fintype V] [DecidableEq V] (G : WeightedGraph V)
    {i j : V} (h : i ≠ j) :
    G.laplacian i j = -G.adj i j := by
  simp [h]

/-- The weighted graph Laplacian is symmetric. -/
theorem laplacian_isSymm {V : Type*} [Fintype V] [DecidableEq V] (G : WeightedGraph V) :
    G.laplacian.IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, laplacian_apply, laplacian_apply, G.adj_comm j i]
  by_cases hij : j = i
  · subst hij; simp
  · simp [hij, Ne.symm hij]

/-- The weighted graph Laplacian is Hermitian. -/
theorem laplacian_isHermitian {V : Type*} [Fintype V] [DecidableEq V] (G : WeightedGraph V) :
    G.laplacian.IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr G.laplacian_isSymm

/-- The all-ones vector lies in the kernel of the weighted graph Laplacian. -/
theorem laplacian_mulVec_one {V : Type*} [Fintype V] [DecidableEq V] (G : WeightedGraph V) :
    G.laplacian *ᵥ (1 : V → ℝ) = 0 := by
  ext i
  simp [Matrix.mulVec, dotProduct, laplacian_apply]

/-- Quadratic form identity `x ⬝ᵥ (L *ᵥ x) = (1 / 2) * ∑_{i, j} a_{ij} (x_i - x_j)^2`. -/
theorem dotProduct_laplacian_mulVec {V : Type*} [Fintype V] [DecidableEq V]
    (G : WeightedGraph V) (x : V → ℝ) :
    x ⬝ᵥ (G.laplacian *ᵥ x) = (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, G.adj i j * (x i - x j) ^ 2 := by
  have hlhs : x ⬝ᵥ (G.laplacian *ᵥ x) =
      ∑ i : V, ∑ j : V, G.adj i j * (x i * x i - x i * x j) := by
    simp only [dotProduct, Matrix.mulVec, laplacian_apply, sub_mul, ite_mul, zero_mul,
      Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul, mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hrhs1 : ∑ i : V, ∑ j : V, G.adj i j * x j ^ 2 =
      ∑ i : V, ∑ j : V, G.adj i j * x i ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [G.adj_comm j i]
  have hrhs2 : (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, G.adj i j * (x i - x j) ^ 2 =
      ∑ i : V, ∑ j : V, G.adj i j * (x i * x i - x i * x j) := by
    have hexp : ∑ i : V, ∑ j : V, G.adj i j * (x i - x j) ^ 2 =
        ∑ i : V, ∑ j : V, G.adj i j * x i ^ 2 +
          ∑ i : V, ∑ j : V, G.adj i j * x j ^ 2 -
          2 * ∑ i : V, ∑ j : V, G.adj i j * (x i * x j) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hexp, hrhs1]
    have hdiff : ∑ i : V, ∑ j : V, G.adj i j * x i ^ 2 -
        ∑ i : V, ∑ j : V, G.adj i j * (x i * x j) =
        ∑ i : V, ∑ j : V, G.adj i j * (x i * x i - x i * x j) := by
      simp only [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    linarith
  rw [hlhs, hrhs2]

/-- The weighted graph Laplacian is positive semidefinite. -/
theorem laplacian_posSemidef {V : Type*} [Fintype V] [DecidableEq V] (G : WeightedGraph V) :
    G.laplacian.PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨G.laplacian_isHermitian, fun x ↦ ?_⟩
  rw [star_trivial, G.dotProduct_laplacian_mulVec]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
  exact mul_nonneg (G.adj_nonneg i j) (sq_nonneg _)

/-- The weighted Laplacian of `ofSimpleGraph G` equals Mathlib's `G.lapMatrix ℝ`. -/
theorem laplacian_ofSimpleGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (ofSimpleGraph G).laplacian = G.lapMatrix ℝ := by
  ext i j
  simp only [laplacian_apply, ofSimpleGraph_adj, SimpleGraph.lapMatrix, Matrix.sub_apply,
    SimpleGraph.degMatrix, Matrix.diagonal_apply, SimpleGraph.degree_eq_sum_if_adj,
    SimpleGraph.adjMatrix_apply]

/-- Reindexing a weighted graph conjugates its Laplacian matrix by the permutation. -/
theorem laplacian_reindex {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (e : V ≃ W) (G : WeightedGraph V) :
    (G.reindex e).laplacian = G.laplacian.reindex e e := by
  ext u v
  simp only [laplacian_apply, Matrix.reindex_apply, Matrix.submatrix_apply, reindex_adj]
  have hsum : ∑ k : W, G.adj (e.symm u) (e.symm k) = ∑ k : V, G.adj (e.symm u) k :=
    Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl
  rw [hsum]
  by_cases huv : u = v
  · subst huv; simp
  · have he : e.symm u ≠ e.symm v := fun h ↦ huv (e.symm.injective h)
    simp [huv, he]

end WeightedGraph

/-! ### 3. Max-Cut SDP objective, cut Gram matrices, and `maxCut` -/

namespace WeightedGraph

/-- The Goemans–Williamson Max-Cut SDP objective `(1 / 4) ⟨L, X⟩`. -/
def sdpObj {n : ℕ} (G : WeightedGraph (Fin n)) (X : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (1 / 4 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, G.laplacian i j * X i j

/-- Definitional equation for `WeightedGraph.sdpObj`. -/
theorem sdpObj_def {n : ℕ} (G : WeightedGraph (Fin n)) (X : Matrix (Fin n) (Fin n) ℝ) :
    G.sdpObj X = (1 / 4 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, G.laplacian i j * X i j :=
  rfl

/-- `G.sdpObj` distributes over matrix addition. -/
theorem sdpObj_add {n : ℕ} (G : WeightedGraph (Fin n))
    (X Y : Matrix (Fin n) (Fin n) ℝ) :
    G.sdpObj (X + Y) = G.sdpObj X + G.sdpObj Y := by
  simp only [sdpObj, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

/-- `G.sdpObj` distributes over matrix subtraction. -/
theorem sdpObj_sub {n : ℕ} (G : WeightedGraph (Fin n))
    (X Y : Matrix (Fin n) (Fin n) ℝ) :
    G.sdpObj (X - Y) = G.sdpObj X - G.sdpObj Y := by
  simp only [sdpObj, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- `G.sdpObj` commutes with scalar multiplication. -/
theorem sdpObj_smul {n : ℕ} (G : WeightedGraph (Fin n)) (c : ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    G.sdpObj (c • X) = c * G.sdpObj X := by
  rw [sdpObj_def, sdpObj_def]
  simp only [Matrix.smul_apply, smul_eq_mul]
  have hterm : ∑ i : Fin n, ∑ j : Fin n, G.laplacian i j * (c * X i j) =
      c * ∑ i : Fin n, ∑ j : Fin n, G.laplacian i j * X i j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hterm]
  ring

/-- `G.sdpObj` is continuous on `Matrix (Fin n) (Fin n) ℝ`. -/
theorem continuous_sdpObj {n : ℕ} (G : WeightedGraph (Fin n)) :
    Continuous G.sdpObj := by
  unfold sdpObj
  fun_prop

/-- On symmetric matrices, `G.sdpObj X = (1 / 4) * tr(G.laplacian * X)`. -/
theorem sdpObj_eq_trace_of_isSymm {n : ℕ} (G : WeightedGraph (Fin n))
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.IsSymm) :
    G.sdpObj X = (1 / 4 : ℝ) * (G.laplacian * X).trace := by
  rw [sdpObj_def, Matrix.trace]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hX.apply i j]

/-- For a standardized matrix `X`, `G.sdpObj X = (1 / 4) ∑_{i, j} a_{ij} (1 - X_{ij})`. -/
theorem sdpObj_eq_sum_one_sub {n : ℕ} (G : WeightedGraph (Fin n))
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.IsStandardized) :
    G.sdpObj X = (1 / 4 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, G.adj i j * (1 - X i j) := by
  rw [sdpObj_def]
  congr 1
  simp only [laplacian_apply, sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_sub, mul_one]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hX.diag_apply i, mul_one]

/-- For a standardized matrix `X`, `G.sdpObj X = (1 / 4) ∑_{i, j} a_{ij} - (1 / 4) ⟨A, X⟩`. -/
theorem sdpObj_eq_totalWeight_sub {n : ℕ} (G : WeightedGraph (Fin n))
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.IsStandardized) :
    G.sdpObj X = (1 / 4 : ℝ) * (∑ i : Fin n, ∑ j : Fin n, G.adj i j) -
      (1 / 4 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, G.adj i j * X i j := by
  rw [G.sdpObj_eq_sum_one_sub hX]
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib]

/-- For `X ∈ elliptope n`, `G.sdpObj X` sums `(1 / 2) a_{ij} (1 - X_{ij})` over `i < j`. -/
theorem sdpObj_eq_sum_lt {n : ℕ} (G : WeightedGraph (Fin n))
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : X ∈ Matrix.elliptope n) :
    G.sdpObj X = (1 / 2 : ℝ) *
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), G.adj i j * (1 - X i j) := by
  rw [G.sdpObj_eq_sum_one_sub (Matrix.isStandardized_of_mem_elliptope hX)]
  let f : Fin n → Fin n → ℝ := fun i j ↦ G.adj i j * (1 - X i j)
  have hsymm : ∀ i j, f j i = f i j := fun i j ↦ by
    simp only [f, G.adj_comm j i, (Matrix.isSymm_of_mem_elliptope hX).apply i j]
  have hdiag : ∀ i, f i i = 0 := fun i ↦ by simp [f]
  have hsplit : ∑ i : Fin n, ∑ j : Fin n, f i j =
      (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), f i j) +
      (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j ↦ j < i), f i j) := by
    have hrow : ∀ i : Fin n, ∑ j : Fin n, f i j =
        (∑ j ∈ Finset.univ.filter (fun j ↦ i < j), f i j) +
        (∑ j ∈ Finset.univ.filter (fun j ↦ j < i), f i j) := fun i ↦ by
      have hpart1 : ∑ j : Fin n, f i j =
          (∑ j ∈ Finset.univ.filter (fun j ↦ i < j), f i j) +
          (∑ j ∈ Finset.univ.filter (fun j ↦ ¬ i < j), f i j) :=
        (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ i < j) (f i)).symm
      have hpart2 : ∑ j ∈ Finset.univ.filter (fun j ↦ ¬ i < j), f i j =
          (∑ j ∈ Finset.univ.filter (fun j ↦ j < i), f i j) +
          (∑ j ∈ Finset.univ.filter (fun j ↦ j = i), f i j) := by
        have hdisj : Disjoint (Finset.univ.filter (fun j ↦ j < i))
            (Finset.univ.filter (fun j ↦ j = i)) := by
          rw [Finset.disjoint_filter]
          intro j _ h1 h2
          exact ne_of_lt h1 h2
        have hunion : Finset.univ.filter (fun j ↦ ¬ i < j) =
            Finset.univ.filter (fun j ↦ j < i) ∪ Finset.univ.filter (fun j ↦ j = i) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
          exact ⟨fun h ↦ lt_or_eq_of_le (not_lt.mp h), fun h ↦ by rcases h with h | rfl <;> omega⟩
        rw [hunion, Finset.sum_union hdisj]
      have hzero : ∑ j ∈ Finset.univ.filter (fun j ↦ j = i), f i j = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          rw [Finset.mem_filter] at hj
          rw [hj.2, hdiag]
      rw [hpart1, hpart2, hzero, add_zero]
    simp_rw [hrow, Finset.sum_add_distrib]
  have hswap : ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j ↦ j < i), f i j =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), f i j := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hsymm j i]
  rw [hsplit, hswap]
  ring

/-- The Max-Cut SDP objective is nonnegative on the elliptope. -/
theorem sdpObj_nonneg {n : ℕ} (G : WeightedGraph (Fin n))
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : X ∈ Matrix.elliptope n) :
    0 ≤ G.sdpObj X := by
  rw [G.sdpObj_eq_sum_one_sub (Matrix.isStandardized_of_mem_elliptope hX)]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
  have hle : X i j ≤ 1 := (Matrix.mem_Icc_of_mem_elliptope hX i j).2
  exact mul_nonneg (G.adj_nonneg i j) (sub_nonneg.mpr hle)

/-- Every point of the elliptope satisfies `G.sdpObj X ≤ (1 / 2) ∑_{i, j} a_{ij}`. -/
theorem sdpObj_le_half_sum_adj {n : ℕ} (G : WeightedGraph (Fin n))
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : X ∈ Matrix.elliptope n) :
    G.sdpObj X ≤ (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, G.adj i j := by
  rw [G.sdpObj_eq_sum_one_sub (Matrix.isStandardized_of_mem_elliptope hX)]
  have hsum : ∑ i : Fin n, ∑ j : Fin n, G.adj i j * (1 - X i j) ≤
      ∑ i : Fin n, ∑ j : Fin n, G.adj i j * 2 := by
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    have hge : -1 ≤ X i j := (Matrix.mem_Icc_of_mem_elliptope hX i j).1
    exact mul_le_mul_of_nonneg_left (by linarith) (G.adj_nonneg i j)
  have h2 : ∑ i : Fin n, ∑ j : Fin n, G.adj i j * 2 =
      2 * ∑ i : Fin n, ∑ j : Fin n, G.adj i j := by
    simp only [← Finset.sum_mul]
    ring
  linarith

/-- Reindexing preserves the Max-Cut SDP objective. -/
theorem sdpObj_reindex {n m : ℕ} (e : Fin n ≃ Fin m) (G : WeightedGraph (Fin n))
    (X : Matrix (Fin n) (Fin n) ℝ) :
    (G.reindex e).sdpObj (X.reindex e e) = G.sdpObj X := by
  rw [sdpObj_def, laplacian_reindex, sdpObj_def]
  congr 1
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [Equiv.sum_comp e.symm (fun i ↦ ∑ j : Fin m, G.laplacian i (e.symm j) * X i (e.symm j))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact Equiv.sum_comp e.symm (fun j ↦ G.laplacian i j * X i j)

end WeightedGraph

/-- The rank-one Gram matrix `x xᵀ` associated with a vector `x : Fin n → ℝ`. -/
def cutGram {n : ℕ} (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ x i * x j

/-- Definitional equation for `MaxCut.cutGram`. -/
theorem cutGram_def {n : ℕ} (x : Fin n → ℝ) :
    cutGram x = Matrix.of fun i j ↦ x i * x j :=
  rfl

@[simp, grind =]
theorem cutGram_apply {n : ℕ} (x : Fin n → ℝ) (i j : Fin n) :
    cutGram x i j = x i * x j :=
  rfl

/-- Any `{±1}`-valued sign vector yields a correlation matrix `cutGram x ∈ Matrix.elliptope n`. -/
theorem cutGram_mem_elliptope {n : ℕ} {x : Fin n → ℝ}
    (hx : ∀ i, x i = 1 ∨ x i = -1) : cutGram x ∈ Matrix.elliptope n := by
  let A : Matrix (Fin n) (Fin 1) ℝ := Matrix.of fun i _ ↦ x i
  have hA : A ∈ Matrix.unitRowMatrices n 1 := by
    rw [Matrix.mem_unitRowMatrices_iff]
    intro i
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, A, Matrix.of_apply]
    rcases hx i with h1 | h1 <;> simp [h1]
  have hgram : A * Aᵀ = cutGram x := by
    ext i j
    simp [A, Matrix.mul_apply]
  rw [← hgram]
  exact Matrix.mul_transpose_self_mem_elliptope hA

/-- For `1 ≤ n`, the Gram matrix of any `{±1}`-valued vector has rank `1`. -/
theorem cutGram_rank_eq_one {n : ℕ} (hn : 1 ≤ n) {x : Fin n → ℝ}
    (hx : ∀ i, x i = 1 ∨ x i = -1) : (cutGram x).rank = 1 := by
  let A : Matrix (Fin n) (Fin 1) ℝ := Matrix.of fun i _ ↦ x i
  have hgram : cutGram x = A * Aᵀ := by
    ext i j
    simp [A, Matrix.mul_apply]
  have hle : (cutGram x).rank ≤ 1 := by
    rw [hgram]
    exact (Matrix.rank_mul_le_left A Aᵀ).trans (by simpa using A.rank_le_width)
  have hge : 1 ≤ (cutGram x).rank :=
    Matrix.rank_pos_of_mem_elliptope hn (cutGram_mem_elliptope hx)
  omega

/-- For `1 ≤ n`, rank-one points of the elliptope are precisely the cut Gram matrices `x xᵀ` with
`x ∈ {±1}^n`. -/
theorem mem_elliptope_and_rank_eq_one_iff {n : ℕ} (hn : 1 ≤ n)
    {X : Matrix (Fin n) (Fin n) ℝ} :
    X ∈ Matrix.elliptope n ∧ X.rank = 1 ↔
      ∃ x : Fin n → ℝ, (∀ i, x i = 1 ∨ x i = -1) ∧ X = cutGram x := by
  constructor
  · intro h
    obtain ⟨A, hA_unit, hdec⟩ :=
      Matrix.mem_elliptope_and_rank_eq_iff_exists_unitRowMatrices.mp h
    let x : Fin n → ℝ := fun i ↦ A i 0
    refine ⟨x, fun i ↦ ?_, ?_⟩
    · have hrow := (Matrix.mem_unitRowMatrices_iff.mp hA_unit) i
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hrow
      exact sq_eq_one_iff.mp hrow
    · rw [hdec.eq_mul_transpose]
      ext i j
      simp [x, Matrix.mul_apply]
  · rintro ⟨x, hx, rfl⟩
    exact ⟨cutGram_mem_elliptope hx, cutGram_rank_eq_one hn hx⟩

namespace WeightedGraph

/-- The total weight of edges crossing the cut `(S, Sᶜ)`. -/
def cutValue {n : ℕ} (G : WeightedGraph (Fin n)) (S : Finset (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, if (i ∈ S ↔ j ∉ S) then G.adj i j else 0

/-- Definitional equation for `WeightedGraph.cutValue`. -/
theorem cutValue_def {n : ℕ} (G : WeightedGraph (Fin n)) (S : Finset (Fin n)) :
    G.cutValue S =
      (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, if (i ∈ S ↔ j ∉ S) then G.adj i j else 0 :=
  rfl

/-- Directed sum formula `G.cutValue S = ∑ i ∈ S, ∑ j ∈ univ \ S, G.adj i j`. -/
theorem cutValue_eq_sum_mem_notMem {n : ℕ} (G : WeightedGraph (Fin n)) (S : Finset (Fin n)) :
    G.cutValue S = ∑ i ∈ S, ∑ j ∈ Finset.univ \ S, G.adj i j := by
  rw [cutValue_def]
  have hterm : ∀ i j : Fin n,
      (if (i ∈ S ↔ j ∉ S) then G.adj i j else 0) =
        (if i ∈ S ∧ j ∉ S then G.adj i j else 0) +
          (if i ∉ S ∧ j ∈ S then G.adj i j else 0) := fun i j ↦ by
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [hi, hj]
  simp_rw [hterm, Finset.sum_add_distrib]
  have h1 : ∑ i : Fin n, ∑ j : Fin n, (if i ∈ S ∧ j ∉ S then G.adj i j else 0) =
      ∑ i ∈ S, ∑ j ∈ Finset.univ \ S, G.adj i j := by
    have hrow1 : ∀ i : Fin n,
        ∑ j : Fin n, (if i ∈ S ∧ j ∉ S then G.adj i j else 0) =
          if i ∈ S then ∑ j ∈ Finset.univ \ S, G.adj i j else 0 := fun i ↦ by
      by_cases hi : i ∈ S
      · simp only [hi, true_and]
        rw [← Finset.sum_filter]
        congr 1
        ext j
        simp
      · simp [hi]
    simp_rw [hrow1, ← Finset.sum_filter]
    congr 1
    ext i
    simp
  have h2 : ∑ i : Fin n, ∑ j : Fin n, (if i ∉ S ∧ j ∈ S then G.adj i j else 0) =
      ∑ i ∈ S, ∑ j ∈ Finset.univ \ S, G.adj i j := by
    rw [Finset.sum_comm]
    have hrow2 : ∀ j : Fin n,
        ∑ i : Fin n, (if i ∉ S ∧ j ∈ S then G.adj i j else 0) =
          if j ∈ S then ∑ i ∈ Finset.univ \ S, G.adj j i else 0 := fun j ↦ by
      by_cases hj : j ∈ S
      · simp only [hj, and_true]
        rw [← Finset.sum_filter]
        refine Finset.sum_congr (by ext i; simp) fun i _ ↦ G.adj_comm i j
      · simp [hj]
    simp_rw [hrow2, ← Finset.sum_filter]
    congr 1
    ext j
    simp
  rw [h1, h2]
  ring

/-- Evaluating `sdpObj` on the cut Gram matrix of `S` recovers `cutValue S`. -/
theorem sdpObj_cutGram_eq_cutValue {n : ℕ} (G : WeightedGraph (Fin n)) (S : Finset (Fin n)) :
    G.sdpObj (cutGram fun i ↦ if i ∈ S then (1 : ℝ) else -1) = G.cutValue S := by
  let x : Fin n → ℝ := fun i ↦ if i ∈ S then 1 else -1
  have hx : ∀ i, x i = 1 ∨ x i = -1 := fun i ↦ by
    dsimp only [x]
    split_ifs <;> simp
  rw [G.sdpObj_eq_sum_one_sub (Matrix.isStandardized_of_mem_elliptope (cutGram_mem_elliptope hx)),
    cutValue_def]
  have hsum : ∑ i : Fin n, ∑ j : Fin n, G.adj i j * (1 - cutGram x i j) =
      2 * ∑ i : Fin n, ∑ j : Fin n, (if (i ∈ S ↔ j ∉ S) then G.adj i j else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [cutGram_apply, x]
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [hi, hj] <;> ring
  rw [hsum]
  ring

/-- For any `{±1}`-valued vector `x`, `G.sdpObj (cutGram x)` equals the cut value of
`{i | x i = 1}`. -/
theorem sdpObj_cutGram_eq_cutValue_of_sign {n : ℕ} (G : WeightedGraph (Fin n))
    {x : Fin n → ℝ} (hx : ∀ i, x i = 1 ∨ x i = -1) :
    G.sdpObj (cutGram x) = G.cutValue (Finset.univ.filter fun i ↦ x i = 1) := by
  have hx_eq : x = fun i ↦ if i ∈ Finset.univ.filter (fun i ↦ x i = 1) then (1 : ℝ) else -1 := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hx i with h1 | h1 <;> simp [h1]
  conv_lhs => rw [hx_eq]
  exact G.sdpObj_cutGram_eq_cutValue (Finset.univ.filter fun i ↦ x i = 1)

/-- The maximum combinatorial cut value of a weighted graph. -/
def maxCut {n : ℕ} (G : WeightedGraph (Fin n)) : ℝ :=
  sSup (Set.range G.cutValue)

/-- Definitional equation for `WeightedGraph.maxCut`. -/
theorem maxCut_def {n : ℕ} (G : WeightedGraph (Fin n)) :
    G.maxCut = sSup (Set.range G.cutValue) :=
  rfl

/-- Every cut value is at most `G.maxCut`. -/
theorem cutValue_le_maxCut {n : ℕ} (G : WeightedGraph (Fin n)) (S : Finset (Fin n)) :
    G.cutValue S ≤ G.maxCut :=
  le_csSup (Set.finite_range G.cutValue).bddAbove ⟨S, rfl⟩

/-- The maximum cut value is attained by some vertex subset `S`. -/
theorem exists_cutValue_eq_maxCut {n : ℕ} (G : WeightedGraph (Fin n)) :
    ∃ S : Finset (Fin n), G.cutValue S = G.maxCut := by
  obtain ⟨S, _, hmax⟩ := Finset.exists_max_image Finset.univ G.cutValue Finset.univ_nonempty
  refine ⟨S, le_antisymm (G.cutValue_le_maxCut S) ?_⟩
  rw [maxCut_def]
  refine csSup_le ⟨G.cutValue ∅, ∅, rfl⟩ ?_
  rintro _ ⟨T, rfl⟩
  exact hmax T (Finset.mem_univ T)

end WeightedGraph

/-! ### 4. Optimal value, optimal face, optimal rank, and uniqueness -/

namespace WeightedGraph

/-- The optimal value `sdp(G)` of the Max-Cut semidefinite relaxation. -/
def sdpVal {n : ℕ} (G : WeightedGraph (Fin n)) : ℝ :=
  sSup (G.sdpObj '' Matrix.elliptope n)

/-- Definitional equation for `WeightedGraph.sdpVal`. -/
theorem sdpVal_def {n : ℕ} (G : WeightedGraph (Fin n)) :
    G.sdpVal = sSup (G.sdpObj '' Matrix.elliptope n) :=
  rfl

/-- Every feasible correlation matrix satisfies `G.sdpObj X ≤ G.sdpVal`. -/
theorem sdpObj_le_sdpVal {n : ℕ} (G : WeightedGraph (Fin n))
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : X ∈ Matrix.elliptope n) :
    G.sdpObj X ≤ G.sdpVal := by
  have hbdd : BddAbove (G.sdpObj '' Matrix.elliptope n) :=
    ((Matrix.isCompact_elliptope n).image G.continuous_sdpObj).bddAbove
  exact le_csSup hbdd ⟨X, hX, rfl⟩

/-- The set `F(G)` of optimal solutions of the Max-Cut semidefinite relaxation. -/
def optFace {n : ℕ} (G : WeightedGraph (Fin n)) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {X ∈ Matrix.elliptope n | G.sdpObj X = G.sdpVal}

/-- Definitional equation for `WeightedGraph.optFace`. -/
theorem optFace_def {n : ℕ} (G : WeightedGraph (Fin n)) :
    G.optFace = {X ∈ Matrix.elliptope n | G.sdpObj X = G.sdpVal} :=
  rfl

@[simp, grind =]
theorem mem_optFace_iff {n : ℕ} (G : WeightedGraph (Fin n))
    {X : Matrix (Fin n) (Fin n) ℝ} :
    X ∈ G.optFace ↔ X ∈ Matrix.elliptope n ∧ G.sdpObj X = G.sdpVal :=
  Iff.rfl

/-- The Max-Cut SDP optimal value is attained by a matrix in `Matrix.elliptope n`. -/
theorem exists_mem_optFace {n : ℕ} (G : WeightedGraph (Fin n)) :
    ∃ X ∈ Matrix.elliptope n, G.sdpObj X = G.sdpVal := by
  have hcpt : IsCompact (G.sdpObj '' Matrix.elliptope n) :=
    (Matrix.isCompact_elliptope n).image G.continuous_sdpObj
  have hne : (G.sdpObj '' Matrix.elliptope n).Nonempty :=
    (Matrix.elliptope_nonempty n).image G.sdpObj
  exact hcpt.sSup_mem hne

/-- The optimal face `G.optFace` is nonempty. -/
theorem optFace_nonempty {n : ℕ} (G : WeightedGraph (Fin n)) :
    G.optFace.Nonempty :=
  G.exists_mem_optFace

/-- The optimal face `G.optFace` is a subset of `Matrix.elliptope n`. -/
theorem optFace_subset_elliptope {n : ℕ} (G : WeightedGraph (Fin n)) :
    G.optFace ⊆ Matrix.elliptope n :=
  fun _ h ↦ h.1

/-- The optimal face `G.optFace` is closed. -/
theorem isClosed_optFace {n : ℕ} (G : WeightedGraph (Fin n)) :
    IsClosed G.optFace := by
  have heq : G.optFace = Matrix.elliptope n ∩ G.sdpObj ⁻¹' {G.sdpVal} := by
    ext X
    simp
  rw [heq]
  exact (Matrix.isClosed_elliptope n).inter (isClosed_singleton.preimage G.continuous_sdpObj)

/-- The optimal face `G.optFace` is compact. -/
theorem isCompact_optFace {n : ℕ} (G : WeightedGraph (Fin n)) :
    IsCompact G.optFace :=
  (Matrix.isCompact_elliptope n).of_isClosed_subset G.isClosed_optFace G.optFace_subset_elliptope

/-- The optimal face `G.optFace` is convex. -/
theorem convex_optFace {n : ℕ} (G : WeightedGraph (Fin n)) :
    Convex ℝ G.optFace := by
  intro X hX Y hY a b ha hb hab
  refine ⟨Matrix.convex_elliptope n hX.1 hY.1 ha hb hab, ?_⟩
  rw [G.sdpObj_add, G.sdpObj_smul, G.sdpObj_smul, hX.2, hY.2]
  linear_combination G.sdpVal * hab

/-- `G.optFace` is an extreme face of `Matrix.elliptope n`. -/
theorem isExtreme_optFace {n : ℕ} (G : WeightedGraph (Fin n)) :
    IsExtreme ℝ (Matrix.elliptope n) G.optFace := by
  refine ⟨G.optFace_subset_elliptope, fun X₁ hX₁ X₂ hX₂ Z hZ hseg ↦ ?_⟩
  rcases hseg with ⟨a, b, ha, hb, hab, hcomb⟩
  have h1 : G.sdpObj X₁ ≤ G.sdpVal := G.sdpObj_le_sdpVal hX₁
  have h2 : G.sdpObj X₂ ≤ G.sdpVal := G.sdpObj_le_sdpVal hX₂
  have hobj : a * G.sdpObj X₁ + b * G.sdpObj X₂ = G.sdpVal := by
    rw [← hZ.2, ← hcomb, G.sdpObj_add, G.sdpObj_smul, G.sdpObj_smul]
  have hzero : a * (G.sdpVal - G.sdpObj X₁) + b * (G.sdpVal - G.sdpObj X₂) = 0 := by
    linear_combination -hobj + G.sdpVal * hab
  have ha_nonneg : 0 ≤ a * (G.sdpVal - G.sdpObj X₁) := mul_nonneg ha.le (sub_nonneg.mpr h1)
  have hb_nonneg : 0 ≤ b * (G.sdpVal - G.sdpObj X₂) := mul_nonneg hb.le (sub_nonneg.mpr h2)
  have ha_zero : a * (G.sdpVal - G.sdpObj X₁) = 0 := by linarith
  rcases mul_eq_zero.mp ha_zero with ha0 | hsub0
  · exact absurd ha0 (ne_of_gt ha)
  · exact ⟨hX₁, (sub_eq_zero.mp hsub0).symm⟩

/-- Every cut value is at most the Max-Cut SDP optimal value. -/
theorem maxCut_le_sdpVal {n : ℕ} (G : WeightedGraph (Fin n)) :
    G.maxCut ≤ G.sdpVal := by
  obtain ⟨S, hS⟩ := G.exists_cutValue_eq_maxCut
  let x : Fin n → ℝ := fun i ↦ if i ∈ S then 1 else -1
  have hx : ∀ i, x i = 1 ∨ x i = -1 := fun i ↦ by
    dsimp only [x]
    split_ifs <;> simp
  calc
    G.maxCut = G.cutValue S := hS.symm
    _ = G.sdpObj (cutGram x) := (G.sdpObj_cutGram_eq_cutValue S).symm
    _ ≤ G.sdpVal := G.sdpObj_le_sdpVal (cutGram_mem_elliptope hx)

/-- If every `X ∈ Matrix.elliptope n` has `G.sdpObj X ≤ c` and some `X₀ ∈ Matrix.elliptope n`
attains `c`, then `G.sdpVal = c`. -/
theorem sdpVal_eq_of_forall_le {n : ℕ} (G : WeightedGraph (Fin n)) {c : ℝ}
    (hle : ∀ X ∈ Matrix.elliptope n, G.sdpObj X ≤ c)
    {X₀ : Matrix (Fin n) (Fin n) ℝ} (hX₀ : X₀ ∈ Matrix.elliptope n) (hval : G.sdpObj X₀ = c) :
    G.sdpVal = c := by
  refine le_antisymm ?_ (hval ▸ G.sdpObj_le_sdpVal hX₀)
  refine csSup_le ((Matrix.elliptope_nonempty n).image G.sdpObj) ?_
  rintro _ ⟨X, hX, rfl⟩
  exact hle X hX

/-- If `G.sdpVal = c`, then `G.optFace` consists of the points of `Matrix.elliptope n` achieving
objective `c`. -/
theorem optFace_eq_of_sdpVal_eq {n : ℕ} (G : WeightedGraph (Fin n)) {c : ℝ}
    (hval : G.sdpVal = c) :
    G.optFace = {X ∈ Matrix.elliptope n | G.sdpObj X = c} := by
  ext X
  simp [hval]

/-- If `G.sdpVal ≤ c` and some `X₀ ∈ Matrix.elliptope n` attains at least `c`, then `G.optFace`
consists of the points of `Matrix.elliptope n` achieving objective `c`. -/
theorem optFace_eq_of_sdpVal_le {n : ℕ} (G : WeightedGraph (Fin n)) {c : ℝ}
    (hle : G.sdpVal ≤ c) {X₀ : Matrix (Fin n) (Fin n) ℝ}
    (hX₀ : X₀ ∈ Matrix.elliptope n) (hval : c ≤ G.sdpObj X₀) :
    G.optFace = {X ∈ Matrix.elliptope n | G.sdpObj X = c} := by
  have hsdp : G.sdpVal = c :=
    le_antisymm hle (hval.trans (G.sdpObj_le_sdpVal hX₀))
  exact G.optFace_eq_of_sdpVal_eq hsdp

/-- The optimal rank `ρ(G) = min {rank X : X ∈ F(G)}`. -/
def optRank {n : ℕ} (G : WeightedGraph (Fin n)) : ℕ :=
  sInf (Matrix.rank '' G.optFace)

/-- Definitional equation for `WeightedGraph.optRank`. -/
theorem optRank_def {n : ℕ} (G : WeightedGraph (Fin n)) :
    G.optRank = sInf (Matrix.rank '' G.optFace) :=
  rfl

/-- The optimal rank `G.optRank` is attained by some optimal matrix in `G.optFace`. -/
theorem optRank_mem_rank_image {n : ℕ} (G : WeightedGraph (Fin n)) :
    ∃ X ∈ G.optFace, X.rank = G.optRank :=
  Nat.sInf_mem (G.optFace_nonempty.image Matrix.rank)

/-- Every optimal solution has rank at least `G.optRank`. -/
theorem optRank_le_of_mem_optFace {n : ℕ} (G : WeightedGraph (Fin n))
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : X ∈ G.optFace) :
    G.optRank ≤ X.rank :=
  Nat.sInf_le ⟨X, hX, rfl⟩

/-- `k ≤ G.optRank` if and only if every optimal solution has rank at least `k`. -/
theorem le_optRank_iff {n : ℕ} (G : WeightedGraph (Fin n)) {k : ℕ} :
    k ≤ G.optRank ↔ ∀ X ∈ G.optFace, k ≤ X.rank := by
  constructor
  · intro hk X hX
    exact hk.trans (G.optRank_le_of_mem_optFace hX)
  · intro h
    obtain ⟨X, hX, hrk⟩ := G.optRank_mem_rank_image
    exact hrk ▸ h X hX

/-- For `1 ≤ n`, every weighted graph on `Fin n` has optimal rank at least `1`. -/
theorem one_le_optRank {n : ℕ} (hn : 1 ≤ n) (G : WeightedGraph (Fin n)) :
    1 ≤ G.optRank := by
  obtain ⟨X, hX, hrk⟩ := G.optRank_mem_rank_image
  rw [← hrk]
  exact Matrix.rank_pos_of_mem_elliptope hn (G.optFace_subset_elliptope hX)

/-- Uniqueness predicate asserting that `X` is the sole optimal solution of `G`'s Max-Cut SDP. -/
def IsUniqueOpt {n : ℕ} (G : WeightedGraph (Fin n)) (X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  G.optFace = {X}

/-- Definitional equation for `WeightedGraph.IsUniqueOpt`. -/
theorem isUniqueOpt_def {n : ℕ} (G : WeightedGraph (Fin n)) (X : Matrix (Fin n) (Fin n) ℝ) :
    G.IsUniqueOpt X ↔ G.optFace = {X} :=
  Iff.rfl

@[simp, grind =]
theorem isUniqueOpt_iff {n : ℕ} (G : WeightedGraph (Fin n)) {X : Matrix (Fin n) (Fin n) ℝ} :
    G.IsUniqueOpt X ↔ G.optFace = {X} :=
  Iff.rfl

/-- If `X` is the unique optimal solution, then `G.optRank = X.rank`. -/
theorem optRank_eq_of_isUniqueOpt {n : ℕ} (G : WeightedGraph (Fin n))
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : G.IsUniqueOpt X) :
    G.optRank = X.rank := by
  rw [optRank_def, (isUniqueOpt_iff G).mp hX, Set.image_singleton, csInf_singleton]

/-- For `1 ≤ n`, the Max-Cut SDP relaxation has optimal rank `1` if and only if it is exact
(`G.maxCut = G.sdpVal`). -/
theorem optRank_eq_one_iff_maxCut_eq_sdpVal {n : ℕ} (hn : 1 ≤ n) (G : WeightedGraph (Fin n)) :
    G.optRank = 1 ↔ G.maxCut = G.sdpVal := by
  constructor
  · intro hrk1
    obtain ⟨X, hX, hrkX⟩ := G.optRank_mem_rank_image
    have hX_rk1 : X ∈ Matrix.elliptope n ∧ X.rank = 1 :=
      ⟨G.optFace_subset_elliptope hX, hrkX.trans hrk1⟩
    obtain ⟨x, hx, rfl⟩ := (mem_elliptope_and_rank_eq_one_iff hn).mp hX_rk1
    let S : Finset (Fin n) := Finset.univ.filter fun i ↦ x i = 1
    have hcut : G.cutValue S = G.sdpVal := by
      rw [← G.sdpObj_cutGram_eq_cutValue_of_sign hx]
      exact hX.2
    exact le_antisymm G.maxCut_le_sdpVal (hcut ▸ G.cutValue_le_maxCut S)
  · intro hexact
    obtain ⟨S, hS⟩ := G.exists_cutValue_eq_maxCut
    let x : Fin n → ℝ := fun i ↦ if i ∈ S then 1 else -1
    have hx : ∀ i, x i = 1 ∨ x i = -1 := fun i ↦ by
      dsimp only [x]
      split_ifs <;> simp
    have hmem : cutGram x ∈ G.optFace := by
      refine ⟨cutGram_mem_elliptope hx, ?_⟩
      rw [G.sdpObj_cutGram_eq_cutValue S, hS, hexact]
    have hle : G.optRank ≤ 1 := by
      calc
        G.optRank ≤ (cutGram x).rank := G.optRank_le_of_mem_optFace hmem
        _ = 1 := cutGram_rank_eq_one hn hx
    exact le_antisymm hle (G.one_le_optRank hn)

private theorem reindex_mem_elliptope_iff {n m : ℕ} (e : Fin n ≃ Fin m)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    X.reindex e e ∈ Matrix.elliptope m ↔ X ∈ Matrix.elliptope n := by
  rw [Matrix.mem_elliptope_iff, Matrix.mem_elliptope_iff, Matrix.reindex_apply,
    Matrix.posSemidef_submatrix_equiv, ← Matrix.reindex_apply, Matrix.isStandardized_reindex_iff]

/-- Reindexing a weighted graph preserves its Max-Cut SDP optimal value. -/
theorem sdpVal_reindex {n m : ℕ} (e : Fin n ≃ Fin m) (G : WeightedGraph (Fin n)) :
    (G.reindex e).sdpVal = G.sdpVal := by
  rw [sdpVal_def, sdpVal_def]
  congr 1
  ext y
  constructor
  · rintro ⟨Y, hY, rfl⟩
    refine ⟨Y.reindex e.symm e.symm, (reindex_mem_elliptope_iff e.symm Y).mpr hY, ?_⟩
    have hre : (Y.reindex e.symm e.symm).reindex e e = Y := by
      ext i j
      simp [Matrix.reindex_apply]
    conv_rhs => rw [← hre, G.sdpObj_reindex e]
  · rintro ⟨X, hX, rfl⟩
    exact ⟨X.reindex e e, (reindex_mem_elliptope_iff e X).mpr hX, G.sdpObj_reindex e X⟩

/-- Reindexing a weighted graph maps its optimal face by matrix reindexing. -/
theorem optFace_reindex {n m : ℕ} (e : Fin n ≃ Fin m) (G : WeightedGraph (Fin n)) :
    (G.reindex e).optFace = (fun X ↦ X.reindex e e) '' G.optFace := by
  ext Y
  constructor
  · intro hY
    refine ⟨Y.reindex e.symm e.symm, ⟨(reindex_mem_elliptope_iff e.symm Y).mpr hY.1, ?_⟩, ?_⟩
    · have hre : (Y.reindex e.symm e.symm).reindex e e = Y := by
        ext i j
        simp [Matrix.reindex_apply]
      rw [← G.sdpObj_reindex e, hre, hY.2, G.sdpVal_reindex e]
    · ext i j
      simp [Matrix.reindex_apply]
  · rintro ⟨X, hX, rfl⟩
    exact ⟨(reindex_mem_elliptope_iff e X).mpr hX.1,
      (G.sdpObj_reindex e X).trans (hX.2.trans (G.sdpVal_reindex e).symm)⟩

/-- Reindexing a weighted graph preserves its Max-Cut SDP optimal rank. -/
theorem optRank_reindex {n m : ℕ} (e : Fin n ≃ Fin m) (G : WeightedGraph (Fin n)) :
    (G.reindex e).optRank = G.optRank := by
  rw [optRank_def, optFace_reindex, Set.image_image, optRank_def]
  congr 1
  ext k
  simp

/-- Reindexing preserves uniqueness of the optimal Max-Cut SDP solution. -/
theorem isUniqueOpt_reindex {n m : ℕ} (e : Fin n ≃ Fin m) (G : WeightedGraph (Fin n))
    (X : Matrix (Fin n) (Fin n) ℝ) :
    (G.reindex e).IsUniqueOpt (X.reindex e e) ↔ G.IsUniqueOpt X := by
  have hinj : Function.Injective (fun Y : Matrix (Fin n) (Fin n) ℝ ↦ Y.reindex e e) := by
    intro Y₁ Y₂ h
    ext i j
    have h' := congrFun₂ h (e i) (e j)
    simpa [Matrix.reindex_apply] using h'
  rw [isUniqueOpt_iff, isUniqueOpt_iff, optFace_reindex, ← Set.image_singleton]
  exact (Set.image_injective.mpr hinj).eq_iff

/-- Isomorphic simple graphs have equal Max-Cut SDP optimal ranks. -/
theorem optRank_ofSimpleGraph_eq_of_iso {n m : ℕ}
    {G : SimpleGraph (Fin n)} {H : SimpleGraph (Fin m)}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (φ : G ≃g H) :
    (ofSimpleGraph G).optRank = (ofSimpleGraph H).optRank := by
  rw [← reindex_ofSimpleGraph_iso φ, optRank_reindex]

/-- Existence of a unique Max-Cut SDP optimum is preserved under simple graph isomorphism. -/
theorem isUniqueOpt_ofSimpleGraph_exists_iff_of_iso {n m : ℕ}
    {G : SimpleGraph (Fin n)} {H : SimpleGraph (Fin m)}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (φ : G ≃g H) :
    (∃ X, (ofSimpleGraph G).IsUniqueOpt X) ↔ ∃ Y, (ofSimpleGraph H).IsUniqueOpt Y := by
  rw [← reindex_ofSimpleGraph_iso φ]
  constructor
  · rintro ⟨X, hX⟩
    exact ⟨X.reindex φ.toEquiv φ.toEquiv, (isUniqueOpt_reindex φ.toEquiv _ X).mpr hX⟩
  · rintro ⟨Y, hY⟩
    refine ⟨Y.reindex φ.toEquiv.symm φ.toEquiv.symm, (isUniqueOpt_reindex φ.toEquiv _ _).mp ?_⟩
    have hre : (Y.reindex φ.toEquiv.symm φ.toEquiv.symm).reindex φ.toEquiv φ.toEquiv = Y := by
      ext i j
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        Equiv.apply_symm_apply]
    rwa [hre]

end WeightedGraph

/-! ### 5. Barvinok–Pataki bound -/

/-- The Barvinok–Pataki rank bound `r_BP(n) = max {r : r (r + 1) / 2 ≤ n}`. -/
def rbp (n : ℕ) : ℕ :=
  Matrix.maxExtremeRank n

/-- Definitional equation for `MaxCut.rbp`. -/
theorem rbp_def (n : ℕ) : rbp n = Matrix.maxExtremeRank n :=
  rfl

/-- `rbp n` satisfies the triangular inequality `rbp n * (rbp n + 1) / 2 ≤ n`. -/
theorem rbp_spec (n : ℕ) : rbp n * (rbp n + 1) / 2 ≤ n :=
  Matrix.maxExtremeRank_spec n

/-- Any `r : ℕ` with `r * (r + 1) / 2 ≤ n` satisfies `r ≤ rbp n`. -/
theorem le_rbp_of_le {n r : ℕ} (h : r * (r + 1) / 2 ≤ n) : r ≤ rbp n :=
  Matrix.le_maxExtremeRank_of_le h

/-- `r ≤ rbp n` if and only if `r * (r + 1) / 2 ≤ n`. -/
theorem le_rbp_iff {n r : ℕ} : r ≤ rbp n ↔ r * (r + 1) / 2 ≤ n := by
  refine ⟨fun hr ↦ ?_, le_rbp_of_le⟩
  have hmul : r * (r + 1) ≤ rbp n * (rbp n + 1) :=
    Nat.mul_le_mul hr (Nat.add_le_add_right hr 1)
  exact (Nat.div_le_div_right hmul).trans (rbp_spec n)

/-- For `1 ≤ n`, `1 ≤ rbp n`. -/
theorem one_le_rbp {n : ℕ} (hn : 1 ≤ n) : 1 ≤ rbp n :=
  Matrix.one_le_maxExtremeRank hn

/-- On triangular orders `n = m * (m - 1) / 2` with `1 ≤ m`, `rbp n = m - 1`. -/
theorem rbp_choose_two {m : ℕ} (hm : 1 ≤ m) : rbp (m * (m - 1) / 2) = m - 1 := by
  have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel hm
  have hlow : m - 1 ≤ rbp (m * (m - 1) / 2) := by
    refine le_rbp_of_le ?_
    rw [hm1, mul_comm]
  have hhigh : rbp (m * (m - 1) / 2) ≤ m - 1 := by
    by_contra hlt
    have hge : m ≤ rbp (m * (m - 1) / 2) := by omega
    have htri := le_rbp_iff.mp hge
    have hdiv : m * (m + 1) / 2 = m * (m - 1) / 2 + m := by
      have heq : m * (m + 1) = m * (m - 1) + 2 * m := by
        calc
          m * (m + 1) = m * (m - 1 + 1 + 1) := by rw [hm1]
          _ = m * (m - 1) + 2 * m := by ring
      rw [heq, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]
    omega
  exact le_antisymm hhigh hlow

private lemma two_mul_tri_div_two (k : ℕ) : 2 * (k * (k + 1) / 2) = k * (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have heq : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by ring
    rw [heq, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]
    omega

/-- Closed-form radical expression `rbp n = ⌊(√(8n + 1) - 1) / 2⌋`. -/
theorem rbp_eq_floor_sqrt (n : ℕ) :
    rbp n = Nat.floor ((Real.sqrt (8 * (n : ℝ) + 1) - 1) / 2) := by
  symm
  have hs_nonneg : 0 ≤ (Real.sqrt (8 * (n : ℝ) + 1) - 1) / 2 := by
    have h1 : (1 : ℝ) ≤ Real.sqrt (8 * (n : ℝ) + 1) :=
      Real.one_le_sqrt.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
    linarith
  rw [Nat.floor_eq_iff hs_nonneg]
  set r := rbp n
  constructor
  · have htri : r * (r + 1) ≤ 2 * n := by
      have hspec := rbp_spec n
      have h2 := two_mul_tri_div_two r
      linarith
    have hsq : (2 * (r : ℝ) + 1) ^ 2 ≤ 8 * (n : ℝ) + 1 := by
      have htri_r : (r : ℝ) * ((r : ℝ) + 1) ≤ 2 * (n : ℝ) := by exact_mod_cast htri
      linarith
    have hsqrt : 2 * (r : ℝ) + 1 ≤ Real.sqrt (8 * (n : ℝ) + 1) :=
      Real.le_sqrt_of_sq_le hsq
    linarith
  · have hnot : ¬ r + 1 ≤ rbp n := Nat.not_succ_le_self r
    have hlt_div : n < (r + 1) * (r + 2) / 2 := Nat.lt_of_not_ge (mt le_rbp_of_le hnot)
    have hlt_nat : 2 * n < (r + 1) * (r + 2) := by
      have h2 := two_mul_tri_div_two (r + 1)
      have h2' : 2 * ((r + 1) * (r + 2) / 2) = (r + 1) * (r + 2) := by
        simpa only [add_assoc] using h2
      have hlt2 : 2 * n < 2 * ((r + 1) * (r + 2) / 2) := by omega
      linarith
    have hsq : 8 * (n : ℝ) + 1 < (2 * ((r : ℝ) + 1) + 1) ^ 2 := by
      have hlt_r : 2 * (n : ℝ) < ((r : ℝ) + 1) * ((r : ℝ) + 2) := by exact_mod_cast hlt_nat
      linarith
    have hsqrt : Real.sqrt (8 * (n : ℝ) + 1) < 2 * ((r : ℝ) + 1) + 1 :=
      Real.sqrt_lt' (by positivity) |>.mpr hsq
    linarith

namespace WeightedGraph

/-- Every weighted graph's optimal face contains an extreme point of the elliptope. -/
theorem exists_mem_elliptopeExtremePoints_mem_optFace {n : ℕ} (G : WeightedGraph (Fin n)) :
    ∃ X ∈ Matrix.elliptopeExtremePoints n, X ∈ G.optFace := by
  let _ := Matrix.normedAddCommGroup (m := Fin n) (n := Fin n) (α := ℝ)
  let _ := Matrix.normedSpace (R := ℝ) (m := Fin n) (n := Fin n) (α := ℝ)
  have hloc : LocallyConvexSpace ℝ (Matrix (Fin n) (Fin n) ℝ) :=
    NormedSpace.toLocallyConvexSpace' ℝ
  obtain ⟨X, hX⟩ := G.isCompact_optFace.extremePoints_nonempty G.optFace_nonempty
  exact ⟨X, G.isExtreme_optFace.extremePoints_subset_extremePoints hX, extremePoints_subset hX⟩

/-- **Barvinok–Pataki bound (`\eqref{eq:bp}`)**: every weighted graph on `n` vertices satisfies
`G.optRank ≤ rbp n`. -/
theorem optRank_le_rbp {n : ℕ} (G : WeightedGraph (Fin n)) : G.optRank ≤ rbp n := by
  obtain ⟨X, hX_ext, hX_opt⟩ := G.exists_mem_elliptopeExtremePoints_mem_optFace
  exact (G.optRank_le_of_mem_optFace hX_opt).trans
    (Matrix.rank_le_maxExtremeRank_of_mem_elliptopeExtremePoints hX_ext)

end WeightedGraph

/-! ### 6. Non-degenerate weighted witness -/

/-- Explicit `Fin 2` weighted graph with edge weight `2`, showing `WeightedGraph` strictly
generalizes simple `{0, 1}`-weighted graphs. -/
def weightTwoGraph : WeightedGraph (Fin 2) where
  adj i j := if i = j then 0 else 2
  symm i j := by fin_cases i <;> fin_cases j <;> simp
  loopless i := by simp
  nonneg i j := by split_ifs <;> norm_num

/-- Non-vacuity and separation witness for `WeightedGraph`: `weightTwoGraph` has edge weight `2`,
is distinct from every `WeightedGraph.ofSimpleGraph H`, and satisfies `maxCut = sdpVal = 2` with
optimal rank `1`. -/
theorem exists_weightedGraph_witness :
    weightTwoGraph.adj 0 1 = 2 ∧
    (∀ (H : SimpleGraph (Fin 2)) [DecidableRel H.Adj],
      weightTwoGraph ≠ WeightedGraph.ofSimpleGraph H) ∧
    weightTwoGraph.maxCut = 2 ∧
    weightTwoGraph.sdpVal = 2 ∧
    weightTwoGraph.optRank = 1 := by
  have hadj01 : weightTwoGraph.adj 0 1 = 2 := by simp [weightTwoGraph]
  have hne : ∀ (H : SimpleGraph (Fin 2)) [DecidableRel H.Adj],
      weightTwoGraph ≠ WeightedGraph.ofSimpleGraph H := by
    intro H _ heq
    have h01 := congrArg (fun K ↦ K.adj 0 1) heq
    have hne01 : (0 : Fin 2) ≠ 1 := by decide
    simp only [weightTwoGraph, WeightedGraph.ofSimpleGraph_adj, hne01, ↓reduceIte] at h01
    split_ifs at h01 <;> norm_num at h01
  have hcut : weightTwoGraph.cutValue ({0} : Finset (Fin 2)) = 2 := by
    rw [WeightedGraph.cutValue_eq_sum_mem_notMem]
    simp [weightTwoGraph]
  have hsdp_ub : ∀ X ∈ Matrix.elliptope 2, weightTwoGraph.sdpObj X ≤ 2 := by
    intro X hX
    have hle := weightTwoGraph.sdpObj_le_half_sum_adj hX
    have hsum : ∑ i : Fin 2, ∑ j : Fin 2, weightTwoGraph.adj i j = 4 := by
      simp [Fin.sum_univ_two, weightTwoGraph]
      norm_num
    linarith
  have hmem : cutGram (fun i : Fin 2 ↦ if i ∈ ({0} : Finset (Fin 2)) then (1 : ℝ) else -1) ∈
      Matrix.elliptope 2 :=
    cutGram_mem_elliptope fun i ↦ by fin_cases i <;> simp
  have hval : weightTwoGraph.sdpObj
      (cutGram fun i : Fin 2 ↦ if i ∈ ({0} : Finset (Fin 2)) then (1 : ℝ) else -1) = 2 := by
    rw [WeightedGraph.sdpObj_cutGram_eq_cutValue, hcut]
  have hsdp : weightTwoGraph.sdpVal = 2 :=
    weightTwoGraph.sdpVal_eq_of_forall_le hsdp_ub hmem hval
  have hmaxcut : weightTwoGraph.maxCut = 2 :=
    le_antisymm (weightTwoGraph.maxCut_le_sdpVal.trans_eq hsdp)
      (hcut ▸ weightTwoGraph.cutValue_le_maxCut {0})
  have hrk : weightTwoGraph.optRank = 1 :=
    (weightTwoGraph.optRank_eq_one_iff_maxCut_eq_sdpVal (by norm_num)).mpr (hmaxcut.trans hsdp.symm)
  exact ⟨hadj01, hne, hmaxcut, hsdp, hrk⟩

end

end MaxCut
