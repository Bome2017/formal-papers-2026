module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meixia Lin, Ziyang Zeng, Yangjing Zhang,
   "Graph-Guided Fused Regularization for Single- and Multi-Task Regression on Spatiotemporal Data",
   arXiv:2602.14480 (2026-02-16), https://arxiv.org/abs/2602.14480v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4 (licensed
   under Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2602_14480/README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Basic.Real.Sign
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.UniformSpace.Matrix
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Topology.Instances.Matrix

import Mathlib.Analysis.Matrix.Order

/-!
# Single- and Multi-Task Graph-Guided Fused Lasso Models

This module formalizes the mathematical carriers, linear prediction operator, temporal and spatial
difference operators, single-task GGFL objective, multi-task MultiGGFL objective, convexity and
well-posedness (existence and uniqueness of global minimizers), and the relation to graph total
variation (GTV) via Kronecker sums from Sections 1 and 2 of `GGFL_arxiv.tex` (`arXiv:2602.14480v1`).

## Main declarations

* **Carriers & accessors**: `MultiTensor`, `tensorVecEquiv`, `SpatialEdge`,
  `spatialEdgeEquivEdgeSet`, `predOp`, `predOp_adjoint_apply`, `predOp_adjoint_comp_apply`,
  `tempDiffRow`, `spatialDiffCol`, `taskTube`.
* **GGFL & MultiGGFL objectives**: `ggflObj`, `multiGgflObj`,
  `multiGgflObj_eq_combined`, `multiGgflObj_lam2_zero`, `multiGgflObj_fin_one`,
  `multiGgflObj_fin_one_eq`.
* **Convexity, continuity & minimizers**: `convexOn_ggflObj`, `convexOn_multiGgflObj`,
  `continuous_ggflObj`, `continuous_multiGgflObj`,
  `injective_predOp_iff_forall_ne_zero`, `injective_predOp_of_coercive`,
  `exists_pos_mul_norm_sq_le_predOp_sq_of_injective`, `strictConvexOn_ggflObj`,
  `strictConvexOn_multiGgflObj`, `strictConvexOn_multiGgflObj_of_coercive`,
  `exists_isMinOn_multiGgflObj`, `exists_isMinOn_multiGgflObj_of_coercive`,
  `existsUnique_isMinOn_multiGgflObj`,
  `existsUnique_isMinOn_multiGgflObj_of_coercive`.
* **GTV relation & Kronecker sum decoupling**: `gtvPenalty`, `gtvObj`,
  `gtvPenalty_kroneckerSum_eq`, `gtvPenalty_eq_ggfl_l1_of_halved_mul`,
  `gtvPenalty_eq_ggfl_l1_of_halved`, `exists_gtv_unhalved_spatial_counterexample_fin2`.
* **Non-vacuity benchmark witness**: `fin2BasisPredictors`,
  `injective_predOp_fin2BasisPredictors`, `exists_nondegenerate_ggfl_minimizer_fin2`.

## Source correspondence

Corresponds to `GGFL_arxiv.tex`:
* `\label{sec: intro}`:
  `MultiTensor`, `predOp`.
* `\label{sec:singletask}`:
  `SpatialEdge`, `spatialEdgeEquivEdgeSet`, `tempDiffRow`, `spatialDiffCol`,
  `ggflObj`, `convexOn_ggflObj`, `continuous_ggflObj`, `strictConvexOn_ggflObj`.
* `\label{eq: gtv}` (GTV comparison):
  `gtvPenalty`, `gtvObj`, `gtvPenalty_kroneckerSum_eq`, `gtvPenalty_eq_ggfl_l1_of_halved_mul`,
  `gtvPenalty_eq_ggfl_l1_of_halved`, `exists_gtv_unhalved_spatial_counterexample_fin2`.
* `\label{sec:multitask}`:
  `taskTube`, `multiGgflObj`, `multiGgflObj_eq_combined`,
  `multiGgflObj_lam2_zero`, `multiGgflObj_fin_one`, `convexOn_multiGgflObj`,
  `continuous_multiGgflObj`, `strictConvexOn_multiGgflObj`,
  `strictConvexOn_multiGgflObj_of_coercive`, `exists_isMinOn_multiGgflObj`,
  `exists_isMinOn_multiGgflObj_of_coercive`, `existsUnique_isMinOn_multiGgflObj`,
  `existsUnique_isMinOn_multiGgflObj_of_coercive`.

## Formalization Notes

* In Section 2.1 (`GGFL_arxiv.tex`, lines 268–272), the spatial covariance block entry
  `(\Sigma_s)_{jj'}` for `(j, j') \in \mathcal{E}` is written as `(\lambda_g w_{jj'})^2`,
  omitting the factor `1/2` inside the square. Because the GTV double sum runs over all ordered
  pairs `(j, j')` while the GGFL spatial sum runs over undirected edges `j < j'` and `\Sigma_s`
  is symmetric, setting `(\Sigma_s)_{jj'} = (\lambda_g w_{jj'})^2` produces twice the GGFL spatial
  penalty (`exists_gtv_unhalved_spatial_counterexample_fin2`); replacing it with
  `(\lambda_g w_{jj'} / 2)^2` (matching the temporal block's `(\lambda_t / 2)^2`) yields exact
  equality (`gtvPenalty_eq_ggfl_l1_of_halved`).
-/

@[expose] public section

namespace Papers.arxiv_2602_14480

open scoped Matrix.Norms.Frobenius ENNReal InnerProductSpace Kronecker

/-! ### 1. Carriers, Equivalences, Prediction Operator, and Difference Accessors -/

/-- Exposed `InnerProductSpace ℝ` instance on finite real matrices compatible with
`Matrix.frobeniusInnerProductSpace` and `Matrix.frobeniusNormedSpace` (`TauCeti`'s
`Matrix.frobeniusInnerProductSpace` is not `@[expose]`). -/
@[instance_reducible]
noncomputable def instFrobeniusInnerProductSpaceReal {m n : Type*}
    [Fintype m] [Fintype n] : InnerProductSpace ℝ (Matrix m n ℝ) where
  toInner := Matrix.frobeniusInnerProductSpace.toInner
  norm_sq_eq_re_inner A := by rw [← real_inner_self_eq_norm_sq]; rfl
  conj_inner_symm A B := inner_conj_symm A B
  add_left A B C := inner_add_left A B C
  smul_left A B r := Matrix.frobenius_inner_smul_left r A B

scoped[Papers.arxiv_2602_14480] attribute [instance 1100]
  Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace
  instFrobeniusInnerProductSpaceReal

open scoped Matrix.Norms.Frobenius Papers.arxiv_2602_14480

/-- Third-order coefficient tensor `Θ ∈ ℝ^{t × s × m}` represented as `m` matrix slices of size
`t × s` endowed with the `ℓ₂` (Frobenius) norm. -/
abbrev MultiTensor (t s m : ℕ) : Type :=
  PiLp 2 (fun _ : Fin m ↦ Matrix (Fin t) (Fin s) ℝ)

/-- Vectorization isometry identifying `MultiTensor t s m` with
`EuclideanSpace ℝ (Fin m × Fin t × Fin s)` by mapping entry `Θ r i j` to coordinate `(r, i, j)`. -/
noncomputable def tensorVecEquiv (t s m : ℕ) :
    MultiTensor t s m ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m × Fin t × Fin s) where
  toFun Θ := WithLp.toLp 2 (fun p ↦ Θ p.1 p.2.1 p.2.2)
  invFun v := WithLp.toLp 2 (fun r ↦ Matrix.of (fun i j ↦ v (r, i, j)))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  norm_map' Θ := by
    have hsq : ‖WithLp.toLp 2 (fun p : Fin m × Fin t × Fin s ↦ Θ p.1 p.2.1 p.2.2)‖ ^ 2 =
        ‖Θ‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      rw [PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
      simp_rw [sq]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Definitional expansion of `tensorVecEquiv`. -/
theorem tensorVecEquiv_def (t s m : ℕ) :
    (tensorVecEquiv t s m :
        MultiTensor t s m → EuclideanSpace ℝ (Fin m × Fin t × Fin s)) =
      fun Θ ↦ WithLp.toLp 2 (fun p ↦ Θ p.1 p.2.1 p.2.2) := rfl

/-- Evaluation of `tensorVecEquiv t s m Θ` at `(r, i, j)` equals `Θ r i j`. -/
@[simp, grind =]
theorem tensorVecEquiv_apply {t s m : ℕ} (Θ : MultiTensor t s m) (p : Fin m × Fin t × Fin s) :
    tensorVecEquiv t s m Θ p = Θ p.1 p.2.1 p.2.2 := rfl

/-- Evaluation of `(tensorVecEquiv t s m).symm v` at slice `r` and entry `(i, j)` equals
`v (r, i, j)`. -/
@[simp, grind =]
theorem tensorVecEquiv_symm_apply {t s m : ℕ}
    (v : EuclideanSpace ℝ (Fin m × Fin t × Fin s)) (r : Fin m) (i : Fin t) (j : Fin s) :
    (tensorVecEquiv t s m).symm v r i j = v (r, i, j) := rfl

/-- Directed representative `(j, j')` with `j < j'` for an undirected edge of a simple graph
`G` on `Fin s`. -/
abbrev SpatialEdge {s : ℕ} (G : SimpleGraph (Fin s)) : Type :=
  {e : Fin s × Fin s // e.1 < e.2 ∧ G.Adj e.1 e.2}

/-- Canonical equivalence between `SpatialEdge G` and the undirected edge set `G.edgeSet`. -/
def spatialEdgeEquivEdgeSet {s : ℕ} (G : SimpleGraph (Fin s)) : SpatialEdge G ≃ G.edgeSet where
  toFun e := ⟨s(e.1.1, e.1.2), G.mem_edgeSet.mpr e.2.2⟩
  invFun e :=
    ⟨Sym2.lift ⟨fun a b ↦ (min a b, max a b), fun a b ↦ by dsimp only; rw [min_comm, max_comm]⟩
      e.1, by
      rcases e with ⟨e, he⟩
      induction e using Sym2.ind with
      | _ a b =>
        have hadj : G.Adj a b := G.mem_edgeSet.mp he
        rcases lt_trichotomy a b with hab | rfl | hab
        · simp [min_eq_left hab.le, max_eq_right hab.le, hab, hadj]
        · exact absurd rfl (G.ne_of_adj hadj)
        · simp [min_eq_right hab.le, max_eq_left hab.le, hab, hadj.symm]⟩
  left_inv e := by
    rcases e with ⟨⟨a, b⟩, hab, hadj⟩
    ext <;> simp [min_eq_left hab.le, max_eq_right hab.le]
  right_inv e := by
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ a b =>
      apply Subtype.ext
      change s(min a b, max a b) = s(a, b)
      rcases le_total a b with hab | hab
      · simp [min_eq_left hab, max_eq_right hab]
      · rw [min_eq_right hab, max_eq_left hab]; exact Sym2.eq_swap

/-- Definitional expansion of the forward map of `spatialEdgeEquivEdgeSet`. -/
theorem spatialEdgeEquivEdgeSet_def {s : ℕ} (G : SimpleGraph (Fin s)) :
    (spatialEdgeEquivEdgeSet G : SpatialEdge G → G.edgeSet) =
      fun e ↦ ⟨s(e.1.1, e.1.2), G.mem_edgeSet.mpr e.2.2⟩ := rfl

/-- Evaluation of `spatialEdgeEquivEdgeSet G e` returns
`⟨s(e.1.1, e.1.2), G.mem_edgeSet.mpr e.2.2⟩`. -/
@[simp, grind =]
theorem spatialEdgeEquivEdgeSet_apply {s : ℕ} (G : SimpleGraph (Fin s)) (e : SpatialEdge G) :
    spatialEdgeEquivEdgeSet G e = ⟨s(e.1.1, e.1.2), G.mem_edgeSet.mpr e.2.2⟩ := rfl

/-- Coercing `spatialEdgeEquivEdgeSet G e` to `Sym2 (Fin s)` gives `s(e.1.1, e.1.2)`. -/
@[simp, grind =]
theorem coe_spatialEdgeEquivEdgeSet_apply {s : ℕ} (G : SimpleGraph (Fin s)) (e : SpatialEdge G) :
    ((spatialEdgeEquivEdgeSet G e : G.edgeSet) : Sym2 (Fin s)) = s(e.1.1, e.1.2) := rfl

/-- Inverse of `spatialEdgeEquivEdgeSet` on an oriented edge `s(j, j')` with `j < j'`. -/
@[simp, grind =]
theorem spatialEdgeEquivEdgeSet_symm_apply {s : ℕ} (G : SimpleGraph (Fin s)) {j j' : Fin s}
    (hlt : j < j') (hadj : G.Adj j j') :
    (spatialEdgeEquivEdgeSet G).symm ⟨s(j, j'), G.mem_edgeSet.mpr hadj⟩ = ⟨(j, j'), hlt, hadj⟩ := by
  apply (spatialEdgeEquivEdgeSet G).injective
  rw [Equiv.apply_symm_apply, spatialEdgeEquivEdgeSet_apply]

/-- Continuous linear prediction operator `θ ↦ [⟪X_1, θ⟫, ..., ⟪X_n, θ⟫]ᵀ` associated with
shared matrix predictors `X : Fin n → Matrix (Fin t) (Fin s) ℝ`. -/
noncomputable def predOp {t s n : ℕ} (X : Fin n → Matrix (Fin t) (Fin s) ℝ) :
    Matrix (Fin t) (Fin s) ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  let L : Matrix (Fin t) (Fin s) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun θ ↦ WithLp.toLp 2 (fun k ↦ ⟪X k, θ⟫_ℝ)
      map_add' := fun θ₁ θ₂ ↦ by ext k; simp [inner_add_right]
      map_smul' := fun c θ ↦ by ext k; simp [inner_smul_right] }
  L.mkContinuous (∑ k : Fin n, ‖X k‖) fun θ ↦ by
    have hnn : 0 ≤ (∑ k : Fin n, ‖X k‖) * ‖θ‖ :=
      mul_nonneg (Finset.sum_nonneg fun k _ ↦ norm_nonneg (X k)) (norm_nonneg θ)
    have hsq : ‖L θ‖ ^ 2 ≤ (∑ k : Fin n, ‖X k‖ * ‖θ‖) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      calc
        ∑ k : Fin n, (⟪X k, θ⟫_ℝ) ^ 2 ≤ ∑ k : Fin n, (‖X k‖ * ‖θ‖) ^ 2 := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [← sq_abs (⟪X k, θ⟫_ℝ)]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (X k) θ) 2
        _ ≤ (∑ k : Fin n, ‖X k‖ * ‖θ‖) ^ 2 :=
          Finset.sum_sq_le_sq_sum_of_nonneg fun k _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
    rw [← Finset.sum_mul] at hsq
    exact (sq_le_sq₀ (norm_nonneg _) hnn).mp hsq

/-- Definitional expansion of `predOp`. -/
theorem predOp_def {t s n : ℕ} (X : Fin n → Matrix (Fin t) (Fin s) ℝ)
    (θ : Matrix (Fin t) (Fin s) ℝ) :
    predOp X θ = WithLp.toLp 2 (fun k ↦ ⟪X k, θ⟫_ℝ) := rfl

/-- Coordinate `k` of `predOp X θ` is the Frobenius inner product `⟪X k, θ⟫_ℝ`. -/
@[simp, grind =]
theorem predOp_apply {t s n : ℕ} (X : Fin n → Matrix (Fin t) (Fin s) ℝ)
    (θ : Matrix (Fin t) (Fin s) ℝ) (k : Fin n) :
    predOp X θ k = ⟪X k, θ⟫_ℝ := rfl

/-- The Hilbert adjoint `(predOp X).adjoint` maps `v : EuclideanSpace ℝ (Fin n)` to
`∑ k, v k • X k`. -/
@[simp]
theorem predOp_adjoint_apply {t s n : ℕ} (X : Fin n → Matrix (Fin t) (Fin s) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    (predOp X).adjoint v = ∑ k : Fin n, v k • X k := by
  refine ext_inner_right ℝ fun θ ↦ ?_
  refine (ContinuousLinearMap.adjoint_inner_left (predOp X) θ v).trans ?_
  rw [PiLp.inner_apply, sum_inner]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  change ⟪v k, ⟪X k, θ⟫_ℝ⟫_ℝ = ⟪v k • X k, θ⟫_ℝ
  rw [real_inner_smul_left, RCLike.inner_apply', conj_trivial]

/-- The normal operator `(predOp X).adjoint ∘L predOp X` maps `θ` to `∑ k, ⟪X k, θ⟫_ℝ • X k`. -/
theorem predOp_adjoint_comp_apply {t s n : ℕ} (X : Fin n → Matrix (Fin t) (Fin s) ℝ)
    (θ : Matrix (Fin t) (Fin s) ℝ) :
    ((predOp X).adjoint ∘L predOp X) θ = ∑ k : Fin n, ⟪X k, θ⟫_ℝ • X k := by
  change (predOp X).adjoint (predOp X θ) = _
  rw [predOp_adjoint_apply]
  exact Finset.sum_congr rfl fun k _ ↦ rfl

/-- Temporal row difference `Δ_t^i θ = θ_{i·} - θ_{(i+1)·}` for `i : Fin (t - 1)`. -/
def tempDiffRow {t s : ℕ} (θ : Matrix (Fin t) (Fin s) ℝ) (i : Fin (t - 1)) : Fin s → ℝ :=
  fun j ↦ θ (Fin.mk i.1 (by omega)) j - θ (Fin.mk (i.1 + 1) (by omega)) j

/-- Definitional expansion of `tempDiffRow`. -/
theorem tempDiffRow_def {t s : ℕ} (θ : Matrix (Fin t) (Fin s) ℝ) (i : Fin (t - 1)) :
    tempDiffRow θ i = fun j ↦ θ (Fin.mk i.1 (by omega)) j - θ (Fin.mk (i.1 + 1) (by omega)) j := rfl

/-- Entrywise evaluation of `tempDiffRow`. -/
@[simp, grind =]
theorem tempDiffRow_apply {t s : ℕ} (θ : Matrix (Fin t) (Fin s) ℝ) (i : Fin (t - 1)) (j : Fin s) :
    tempDiffRow θ i j = θ (Fin.mk i.1 (by omega)) j - θ (Fin.mk (i.1 + 1) (by omega)) j := rfl

@[simp]
theorem tempDiffRow_zero {t s : ℕ} (i : Fin (t - 1)) :
    tempDiffRow (0 : Matrix (Fin t) (Fin s) ℝ) i = 0 := by ext j; simp

@[simp]
theorem tempDiffRow_add {t s : ℕ} (θ₁ θ₂ : Matrix (Fin t) (Fin s) ℝ) (i : Fin (t - 1)) :
    tempDiffRow (θ₁ + θ₂) i = tempDiffRow θ₁ i + tempDiffRow θ₂ i := by
  ext j; simp only [tempDiffRow_apply, Matrix.add_apply, Pi.add_apply]; ring

@[simp]
theorem tempDiffRow_sub {t s : ℕ} (θ₁ θ₂ : Matrix (Fin t) (Fin s) ℝ) (i : Fin (t - 1)) :
    tempDiffRow (θ₁ - θ₂) i = tempDiffRow θ₁ i - tempDiffRow θ₂ i := by
  ext j; simp only [tempDiffRow_apply, Matrix.sub_apply, Pi.sub_apply]; ring

@[simp]
theorem tempDiffRow_neg {t s : ℕ} (θ : Matrix (Fin t) (Fin s) ℝ) (i : Fin (t - 1)) :
    tempDiffRow (-θ) i = -tempDiffRow θ i := by
  ext j; simp only [tempDiffRow_apply, Matrix.neg_apply, Pi.neg_apply]; ring

@[simp]
theorem tempDiffRow_smul {t s : ℕ} (c : ℝ) (θ : Matrix (Fin t) (Fin s) ℝ) (i : Fin (t - 1)) :
    tempDiffRow (c • θ) i = c • tempDiffRow θ i := by
  ext j; simp only [tempDiffRow_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Spatial column difference `Δ_g^{jj'} θ = θ_{·j} - θ_{·j'}`. -/
def spatialDiffCol {t s : ℕ} (θ : Matrix (Fin t) (Fin s) ℝ) (j j' : Fin s) : Fin t → ℝ :=
  fun i ↦ θ i j - θ i j'

/-- Definitional expansion of `spatialDiffCol`. -/
theorem spatialDiffCol_def {t s : ℕ} (θ : Matrix (Fin t) (Fin s) ℝ) (j j' : Fin s) :
    spatialDiffCol θ j j' = fun i ↦ θ i j - θ i j' := rfl

/-- Entrywise evaluation of `spatialDiffCol`. -/
@[simp, grind =]
theorem spatialDiffCol_apply {t s : ℕ} (θ : Matrix (Fin t) (Fin s) ℝ) (j j' : Fin s) (i : Fin t) :
    spatialDiffCol θ j j' i = θ i j - θ i j' := rfl

@[simp]
theorem spatialDiffCol_zero {t s : ℕ} (j j' : Fin s) :
    spatialDiffCol (0 : Matrix (Fin t) (Fin s) ℝ) j j' = 0 := by ext i; simp

@[simp]
theorem spatialDiffCol_add {t s : ℕ} (θ₁ θ₂ : Matrix (Fin t) (Fin s) ℝ) (j j' : Fin s) :
    spatialDiffCol (θ₁ + θ₂) j j' = spatialDiffCol θ₁ j j' + spatialDiffCol θ₂ j j' := by
  ext i; simp only [spatialDiffCol_apply, Matrix.add_apply, Pi.add_apply]; ring

@[simp]
theorem spatialDiffCol_sub {t s : ℕ} (θ₁ θ₂ : Matrix (Fin t) (Fin s) ℝ) (j j' : Fin s) :
    spatialDiffCol (θ₁ - θ₂) j j' = spatialDiffCol θ₁ j j' - spatialDiffCol θ₂ j j' := by
  ext i; simp only [spatialDiffCol_apply, Matrix.sub_apply, Pi.sub_apply]; ring

@[simp]
theorem spatialDiffCol_neg {t s : ℕ} (θ : Matrix (Fin t) (Fin s) ℝ) (j j' : Fin s) :
    spatialDiffCol (-θ) j j' = -spatialDiffCol θ j j' := by
  ext i; simp only [spatialDiffCol_apply, Matrix.neg_apply, Pi.neg_apply]; ring

@[simp]
theorem spatialDiffCol_smul {t s : ℕ} (c : ℝ) (θ : Matrix (Fin t) (Fin s) ℝ) (j j' : Fin s) :
    spatialDiffCol (c • θ) j j' = c • spatialDiffCol θ j j' := by
  ext i; simp only [spatialDiffCol_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Cross-task coefficient tube `Θ_{[ij]} ∈ ℝ^m` at time lag `i` and spatial location `j`. -/
noncomputable def taskTube {t s m : ℕ} (Θ : MultiTensor t s m) (i : Fin t) (j : Fin s) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun r ↦ Θ r i j)

/-- Definitional expansion of `taskTube`. -/
theorem taskTube_def {t s m : ℕ} (Θ : MultiTensor t s m) (i : Fin t) (j : Fin s) :
    taskTube Θ i j = WithLp.toLp 2 (fun r ↦ Θ r i j) := rfl

/-- Entrywise evaluation of `taskTube`. -/
@[simp, grind =]
theorem taskTube_apply {t s m : ℕ} (Θ : MultiTensor t s m) (i : Fin t) (j : Fin s) (r : Fin m) :
    taskTube Θ i j r = Θ r i j := rfl

@[simp]
theorem taskTube_zero {t s m : ℕ} (i : Fin t) (j : Fin s) :
    taskTube (0 : MultiTensor t s m) i j = 0 := by ext r; simp

@[simp]
theorem taskTube_add {t s m : ℕ} (Θ₁ Θ₂ : MultiTensor t s m) (i : Fin t) (j : Fin s) :
    taskTube (Θ₁ + Θ₂) i j = taskTube Θ₁ i j + taskTube Θ₂ i j := by ext r; simp

@[simp]
theorem taskTube_sub {t s m : ℕ} (Θ₁ Θ₂ : MultiTensor t s m) (i : Fin t) (j : Fin s) :
    taskTube (Θ₁ - Θ₂) i j = taskTube Θ₁ i j - taskTube Θ₂ i j := by ext r; simp

@[simp]
theorem taskTube_neg {t s m : ℕ} (Θ : MultiTensor t s m) (i : Fin t) (j : Fin s) :
    taskTube (-Θ) i j = -taskTube Θ i j := by ext r; simp

@[simp]
theorem taskTube_smul {t s m : ℕ} (c : ℝ) (Θ : MultiTensor t s m) (i : Fin t) (j : Fin s) :
    taskTube (c • Θ) i j = c • taskTube Θ i j := by ext r; simp

/-! ### 2. GGFL and MultiGGFL Objectives, Convexity, and Minimizers -/

/-- Single-task graph-guided (group) fused lasso (GGFL) objective function. -/
noncomputable def ggflObj {t s n : ℕ} (p q : ℝ≥0∞) (G : SimpleGraph (Fin s))
    [DecidableRel G.Adj] (w : SpatialEdge G → ℝ) (X : Fin n → Matrix (Fin t) (Fin s) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (lam1 lamt lamg : ℝ)
    (θ : Matrix (Fin t) (Fin s) ℝ) : ℝ :=
  1 / 2 * ‖y - predOp X θ‖ ^ 2 +
    lam1 * ∑ i : Fin t, ∑ j : Fin s, |θ i j| +
    lamt * ∑ i : Fin (t - 1), ‖WithLp.toLp p (tempDiffRow θ i)‖ +
    lamg * ∑ e : SpatialEdge G, w e * ‖WithLp.toLp q (spatialDiffCol θ e.1.1 e.1.2)‖

/-- Definitional expansion of `ggflObj`. -/
theorem ggflObj_def {t s n : ℕ} (p q : ℝ≥0∞) (G : SimpleGraph (Fin s))
    [DecidableRel G.Adj] (w : SpatialEdge G → ℝ) (X : Fin n → Matrix (Fin t) (Fin s) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (lam1 lamt lamg : ℝ)
    (θ : Matrix (Fin t) (Fin s) ℝ) :
    ggflObj p q G w X y lam1 lamt lamg θ =
      1 / 2 * ‖y - predOp X θ‖ ^ 2 +
        lam1 * ∑ i : Fin t, ∑ j : Fin s, |θ i j| +
        lamt * ∑ i : Fin (t - 1), ‖WithLp.toLp p (tempDiffRow θ i)‖ +
        lamg * ∑ e : SpatialEdge G, w e * ‖WithLp.toLp q (spatialDiffCol θ e.1.1 e.1.2)‖ :=
  rfl

/-- Multi-task graph-guided (group) fused lasso (MultiGGFL) objective function. -/
noncomputable def multiGgflObj {t s m n : ℕ} (p q : ℝ≥0∞) (G : SimpleGraph (Fin s))
    [DecidableRel G.Adj] (w : SpatialEdge G → ℝ) (X : Fin n → Matrix (Fin t) (Fin s) ℝ)
    (y : Fin m → EuclideanSpace ℝ (Fin n)) (lam1 lam2 lamt lamg : ℝ)
    (Θ : MultiTensor t s m) : ℝ :=
  ∑ r : Fin m, ggflObj p q G w X (y r) lam1 lamt lamg (Θ r) +
    lam2 * ∑ i : Fin t, ∑ j : Fin s, ‖taskTube Θ i j‖

/-- Definitional expansion of `multiGgflObj`. -/
theorem multiGgflObj_def {t s m n : ℕ} (p q : ℝ≥0∞) (G : SimpleGraph (Fin s))
    [DecidableRel G.Adj] (w : SpatialEdge G → ℝ) (X : Fin n → Matrix (Fin t) (Fin s) ℝ)
    (y : Fin m → EuclideanSpace ℝ (Fin n)) (lam1 lam2 lamt lamg : ℝ)
    (Θ : MultiTensor t s m) :
    multiGgflObj p q G w X y lam1 lam2 lamt lamg Θ =
      ∑ r : Fin m, ggflObj p q G w X (y r) lam1 lamt lamg (Θ r) +
        lam2 * ∑ i : Fin t, ∑ j : Fin s, ‖taskTube Θ i j‖ :=
  rfl

/-- Equivalent combined formulation of `multiGgflObj` regrouping the `ℓ₁` penalty across
tasks into cross-task tubes `‖Θ_{[ij]}‖₁`. -/
theorem multiGgflObj_eq_combined {t s m n : ℕ} (p q : ℝ≥0∞) (G : SimpleGraph (Fin s))
    [DecidableRel G.Adj] (w : SpatialEdge G → ℝ) (X : Fin n → Matrix (Fin t) (Fin s) ℝ)
    (y : Fin m → EuclideanSpace ℝ (Fin n)) (lam1 lam2 lamt lamg : ℝ)
    (Θ : MultiTensor t s m) :
    multiGgflObj p q G w X y lam1 lam2 lamt lamg Θ =
      (∑ r : Fin m, 1 / 2 * ‖y r - predOp X (Θ r)‖ ^ 2) +
        lamt * ∑ r : Fin m, ∑ i : Fin (t - 1), ‖WithLp.toLp p (tempDiffRow (Θ r) i)‖ +
        lamg * ∑ r : Fin m,
          ∑ e : SpatialEdge G, w e * ‖WithLp.toLp q (spatialDiffCol (Θ r) e.1.1 e.1.2)‖ +
        lam1 * ∑ i : Fin t, ∑ j : Fin s, ‖WithLp.toLp 1 (taskTube Θ i j).ofLp‖ +
        lam2 * ∑ i : Fin t, ∑ j : Fin s, ‖taskTube Θ i j‖ := by
  have hl1 : (∑ r : Fin m, ∑ i : Fin t, ∑ j : Fin s, |Θ r i j|) =
      ∑ i : Fin t, ∑ j : Fin s, ‖WithLp.toLp 1 (taskTube Θ i j).ofLp‖ := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [PiLp.norm_eq_of_L1]
    simp [Real.norm_eq_abs]
  rw [multiGgflObj_def]
  simp only [ggflObj_def, Finset.sum_add_distrib]
  simp_rw [← Finset.mul_sum, hl1]
  ring

/-- When `λ₂ = 0`, `multiGgflObj` decouples into `m` independent single-task GGFL
objectives. -/
theorem multiGgflObj_lam2_zero {t s m n : ℕ} (p q : ℝ≥0∞) (G : SimpleGraph (Fin s))
    [DecidableRel G.Adj] (w : SpatialEdge G → ℝ) (X : Fin n → Matrix (Fin t) (Fin s) ℝ)
    (y : Fin m → EuclideanSpace ℝ (Fin n)) (lam1 lamt lamg : ℝ)
    (Θ : MultiTensor t s m) :
    multiGgflObj p q G w X y lam1 0 lamt lamg Θ =
      ∑ r : Fin m, ggflObj p q G w X (y r) lam1 lamt lamg (Θ r) := by
  simp [multiGgflObj_def]

/-- For a single task `m = 1`, `multiGgflObj` reduces to `ggflObj` with combined sparsity
parameter `λ₁ + λ₂`. -/
theorem multiGgflObj_fin_one_eq {t s n : ℕ} (p q : ℝ≥0∞) (G : SimpleGraph (Fin s))
    [DecidableRel G.Adj] (w : SpatialEdge G → ℝ) (X : Fin n → Matrix (Fin t) (Fin s) ℝ)
    (y : Fin 1 → EuclideanSpace ℝ (Fin n)) (lam1 lam2 lamt lamg : ℝ)
    (Θ : MultiTensor t s 1) :
    multiGgflObj p q G w X y lam1 lam2 lamt lamg Θ =
      ggflObj p q G w X (y 0) (lam1 + lam2) lamt lamg (Θ 0) := by
  have htube (i : Fin t) (j : Fin s) : ‖taskTube Θ i j‖ = |Θ 0 i j| := by
    rw [PiLp.norm_eq_of_L2]
    simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
  simp only [multiGgflObj_def, ggflObj_def, Fin.sum_univ_one, htube]
  ring

/-- For a single task `m = 1` and `λ₂ = 0`, `multiGgflObj` reduces to `ggflObj`. -/
theorem multiGgflObj_fin_one {t s n : ℕ} (p q : ℝ≥0∞) (G : SimpleGraph (Fin s))
    [DecidableRel G.Adj] (w : SpatialEdge G → ℝ) (X : Fin n → Matrix (Fin t) (Fin s) ℝ)
    (y : Fin 1 → EuclideanSpace ℝ (Fin n)) (lam1 lamt lamg : ℝ)
    (Θ : MultiTensor t s 1) :
    multiGgflObj p q G w X y lam1 0 lamt lamg Θ =
      ggflObj p q G w X (y 0) lam1 lamt lamg (Θ 0) := by
  simpa using multiGgflObj_fin_one_eq p q G w X y lam1 0 lamt lamg Θ

private lemma strictConvexOn_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    StrictConvexOn ℝ Set.univ (fun x : E ↦ ‖x‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have hdiff : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - ‖a • x + b • y‖ ^ 2 =
      a * b * ‖x - y‖ ^ 2 := by
    have hnorm : ∀ z : E, ‖z‖ ^ 2 = ⟪z, z⟫_ℝ := fun z ↦ by
      rw [real_inner_self_eq_norm_sq]
    have hexpand1 : ⟪a • x + b • y, a • x + b • y⟫_ℝ =
        a ^ 2 * ⟪x, x⟫_ℝ + 2 * a * b * ⟪x, y⟫_ℝ + b ^ 2 * ⟪y, y⟫_ℝ := by
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_comm y x]
      ring
    have hexpand2 : ⟪x - y, x - y⟫_ℝ = ⟪x, x⟫_ℝ - 2 * ⟪x, y⟫_ℝ + ⟪y, y⟫_ℝ := by
      simp only [inner_sub_left, inner_sub_right, real_inner_comm y x]
      ring
    rw [hnorm (a • x + b • y), hnorm x, hnorm y, hnorm (x - y), hexpand1, hexpand2]
    have ha' : a = 1 - b := by linarith
    rw [ha']
    ring
  have hpos : 0 < a * b * ‖x - y‖ ^ 2 :=
    mul_pos (mul_pos ha hb) (sq_pos_of_pos (norm_sub_pos_iff.mpr hxy))
  simp only [smul_eq_mul]
  linarith

private lemma convexOn_ggflPenalty {t s : ℕ} (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] (w : SpatialEdge G → ℝ)
    {lam1 lamt lamg : ℝ} (hlam1 : 0 ≤ lam1) (hlamt : 0 ≤ lamt) (hlamg : 0 ≤ lamg)
    (hw : ∀ e, 0 ≤ w e) :
    ConvexOn ℝ Set.univ (fun θ : Matrix (Fin t) (Fin s) ℝ ↦
      lam1 * ∑ i : Fin t, ∑ j : Fin s, |θ i j| +
      lamt * ∑ i : Fin (t - 1), ‖WithLp.toLp p (tempDiffRow θ i)‖ +
      lamg * ∑ e : SpatialEdge G, w e * ‖WithLp.toLp q (spatialDiffCol θ e.1.1 e.1.2)‖) := by
  refine ⟨convex_univ, fun θ₁ _ θ₂ _ a b ha hb hab ↦ ?_⟩
  have hl1 : (∑ i : Fin t, ∑ j : Fin s, |(a • θ₁ + b • θ₂) i j|) ≤
      a * (∑ i : Fin t, ∑ j : Fin s, |θ₁ i j|) +
        b * (∑ i : Fin t, ∑ j : Fin s, |θ₂ i j|) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    calc
      |a * θ₁ i j + b * θ₂ i j| ≤ |a * θ₁ i j| + |b * θ₂ i j| := abs_add_le _ _
      _ = a * |θ₁ i j| + b * |θ₂ i j| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have hlt : (∑ i : Fin (t - 1), ‖WithLp.toLp p (tempDiffRow (a • θ₁ + b • θ₂) i)‖) ≤
      a * (∑ i : Fin (t - 1), ‖WithLp.toLp p (tempDiffRow θ₁ i)‖) +
        b * (∑ i : Fin (t - 1), ‖WithLp.toLp p (tempDiffRow θ₂ i)‖) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    let u₁ : PiLp p (fun _ : Fin s ↦ ℝ) := WithLp.toLp p (tempDiffRow θ₁ i)
    let u₂ : PiLp p (fun _ : Fin s ↦ ℝ) := WithLp.toLp p (tempDiffRow θ₂ i)
    have heq : WithLp.toLp p (tempDiffRow (a • θ₁ + b • θ₂) i) = a • u₁ + b • u₂ := by
      rw [tempDiffRow_add, tempDiffRow_smul, tempDiffRow_smul]
      rfl
    rw [heq]
    exact convexOn_univ_norm.2 (Set.mem_univ u₁) (Set.mem_univ u₂) ha hb hab
  have hlg : (∑ e : SpatialEdge G, w e *
        ‖WithLp.toLp q (spatialDiffCol (a • θ₁ + b • θ₂) e.1.1 e.1.2)‖) ≤
      a * (∑ e : SpatialEdge G, w e * ‖WithLp.toLp q (spatialDiffCol θ₁ e.1.1 e.1.2)‖) +
        b * (∑ e : SpatialEdge G, w e * ‖WithLp.toLp q (spatialDiffCol θ₂ e.1.1 e.1.2)‖) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    let v₁ : PiLp q (fun _ : Fin t ↦ ℝ) := WithLp.toLp q (spatialDiffCol θ₁ e.1.1 e.1.2)
    let v₂ : PiLp q (fun _ : Fin t ↦ ℝ) := WithLp.toLp q (spatialDiffCol θ₂ e.1.1 e.1.2)
    have heq : WithLp.toLp q (spatialDiffCol (a • θ₁ + b • θ₂) e.1.1 e.1.2) =
        a • v₁ + b • v₂ := by
      rw [spatialDiffCol_add, spatialDiffCol_smul, spatialDiffCol_smul]
      rfl
    have hnorm := convexOn_univ_norm.2 (Set.mem_univ v₁) (Set.mem_univ v₂) ha hb hab
    have hw_mul := mul_le_mul_of_nonneg_left hnorm (hw e)
    rw [heq]
    simp only [smul_eq_mul] at hw_mul ⊢
    linarith
  have m1 := mul_le_mul_of_nonneg_left hl1 hlam1
  have mt1 := mul_le_mul_of_nonneg_left hlt hlamt
  have mg1 := mul_le_mul_of_nonneg_left hlg hlamg
  simp only [smul_eq_mul]
  linarith

/-- The single-task GGFL objective `ggflObj` is convex on the matrix space whenever
`1 ≤ p`, `1 ≤ q`, and all penalty parameters and edge weights are nonnegative. -/
theorem convexOn_ggflObj {t s n : ℕ} (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] (w : SpatialEdge G → ℝ)
    (X : Fin n → Matrix (Fin t) (Fin s) ℝ) (y : EuclideanSpace ℝ (Fin n))
    {lam1 lamt lamg : ℝ} (hlam1 : 0 ≤ lam1) (hlamt : 0 ≤ lamt) (hlamg : 0 ≤ lamg)
    (hw : ∀ e, 0 ≤ w e) :
    ConvexOn ℝ Set.univ (ggflObj p q G w X y lam1 lamt lamg) := by
  have hdata : ConvexOn ℝ Set.univ
      (fun θ : Matrix (Fin t) (Fin s) ℝ ↦ 1 / 2 * ‖y - predOp X θ‖ ^ 2) := by
    refine ⟨convex_univ, fun θ₁ _ θ₂ _ a b ha hb hab ↦ ?_⟩
    have hlin : y - predOp X (a • θ₁ + b • θ₂) =
        a • (y - predOp X θ₁) + b • (y - predOp X θ₂) := by
      rw [map_add, map_smul, map_smul, smul_sub, smul_sub]
      calc
        y - (a • predOp X θ₁ + b • predOp X θ₂)
            = (a + b) • y - (a • predOp X θ₁ + b • predOp X θ₂) := by rw [hab, one_smul]
        _ = (a • y - a • predOp X θ₁) + (b • y - b • predOp X θ₂) := by rw [add_smul]; abel
    have hsq := strictConvexOn_norm_sq.convexOn.2 (Set.mem_univ (y - predOp X θ₁))
      (Set.mem_univ (y - predOp X θ₂)) ha hb hab
    dsimp only at hsq ⊢
    rw [hlin]
    simp only [smul_eq_mul] at hsq ⊢
    linarith
  exact (hdata.add (convexOn_ggflPenalty p q G w hlam1 hlamt hlamg hw)).congr fun θ _ ↦ by
    simp only [Pi.add_apply, ggflObj_def]; ring

/-- The multi-task GGFL objective `multiGgflObj` is convex on `MultiTensor t s m` whenever
`1 ≤ p`, `1 ≤ q`, and all penalty parameters and edge weights are nonnegative. -/
theorem convexOn_multiGgflObj {t s m n : ℕ} (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] (w : SpatialEdge G → ℝ)
    (X : Fin n → Matrix (Fin t) (Fin s) ℝ) (y : Fin m → EuclideanSpace ℝ (Fin n))
    {lam1 lam2 lamt lamg : ℝ} (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2)
    (hlamt : 0 ≤ lamt) (hlamg : 0 ≤ lamg) (hw : ∀ e, 0 ≤ w e) :
    ConvexOn ℝ Set.univ (multiGgflObj p q G w X y lam1 lam2 lamt lamg) := by
  refine ⟨convex_univ, fun Θ₁ _ Θ₂ _ a b ha hb hab ↦ ?_⟩
  have h1 : (∑ r : Fin m, ggflObj p q G w X (y r) lam1 lamt lamg ((a • Θ₁ + b • Θ₂) r)) ≤
      a * (∑ r : Fin m, ggflObj p q G w X (y r) lam1 lamt lamg (Θ₁ r)) +
        b * (∑ r : Fin m, ggflObj p q G w X (y r) lam1 lamt lamg (Θ₂ r)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
      (convexOn_ggflObj p q G w X (y r) hlam1 hlamt hlamg hw).2
        (Set.mem_univ (Θ₁ r)) (Set.mem_univ (Θ₂ r)) ha hb hab
  have h2 : (∑ i : Fin t, ∑ j : Fin s, ‖taskTube (a • Θ₁ + b • Θ₂) i j‖) ≤
      a * (∑ i : Fin t, ∑ j : Fin s, ‖taskTube Θ₁ i j‖) +
        b * (∑ i : Fin t, ∑ j : Fin s, ‖taskTube Θ₂ i j‖) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [taskTube_add, taskTube_smul, taskTube_smul]
    exact convexOn_univ_norm.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  have m2 := mul_le_mul_of_nonneg_left h2 hlam2
  simp only [multiGgflObj_def, smul_eq_mul]
  linarith

/-- Continuity of the single-task GGFL objective `ggflObj` for `1 ≤ p` and `1 ≤ q`. -/
@[continuity, fun_prop]
theorem continuous_ggflObj {t s n : ℕ} (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] (w : SpatialEdge G → ℝ)
    (X : Fin n → Matrix (Fin t) (Fin s) ℝ) (y : EuclideanSpace ℝ (Fin n))
    (lam1 lamt lamg : ℝ) :
    Continuous (ggflObj p q G w X y lam1 lamt lamg) := by
  have hdata : Continuous (fun θ : Matrix (Fin t) (Fin s) ℝ ↦ 1 / 2 * ‖y - predOp X θ‖ ^ 2) :=
    continuous_const.mul ((continuous_const.sub (predOp X).continuous).norm.pow 2)
  have hl1 : Continuous (fun θ : Matrix (Fin t) (Fin s) ℝ ↦
      lam1 * ∑ i : Fin t, ∑ j : Fin s, |θ i j|) := by
    refine continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦
      continuous_finsetSum Finset.univ fun j _ ↦ ?_)
    exact (continuous_id.matrix_elem i j).abs
  have hlt : Continuous (fun θ : Matrix (Fin t) (Fin s) ℝ ↦
      lamt * ∑ i : Fin (t - 1), ‖WithLp.toLp p (tempDiffRow θ i)‖) := by
    refine continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦ ?_)
    have hcont : Continuous (fun θ : Matrix (Fin t) (Fin s) ℝ ↦ tempDiffRow θ i) :=
      continuous_pi fun j ↦
        (continuous_id.matrix_elem _ j).sub (continuous_id.matrix_elem _ j)
    exact ((PiLp.continuous_toLp p (fun _ : Fin s ↦ ℝ)).comp hcont).norm
  have hlg : Continuous (fun θ : Matrix (Fin t) (Fin s) ℝ ↦
      lamg * ∑ e : SpatialEdge G, w e * ‖WithLp.toLp q (spatialDiffCol θ e.1.1 e.1.2)‖) := by
    refine continuous_const.mul (continuous_finsetSum Finset.univ fun e _ ↦
      continuous_const.mul ?_)
    have hcont : Continuous (fun θ : Matrix (Fin t) (Fin s) ℝ ↦ spatialDiffCol θ e.1.1 e.1.2) :=
      continuous_pi fun i ↦
        (continuous_id.matrix_elem i e.1.1).sub (continuous_id.matrix_elem i e.1.2)
    exact ((PiLp.continuous_toLp q (fun _ : Fin t ↦ ℝ)).comp hcont).norm
  exact (((hdata.add hl1).add hlt).add hlg).congr fun θ ↦ rfl

/-- Continuity of the multi-task GGFL objective `multiGgflObj` for `1 ≤ p` and `1 ≤ q`. -/
@[continuity, fun_prop]
theorem continuous_multiGgflObj {t s m n : ℕ} (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] (w : SpatialEdge G → ℝ)
    (X : Fin n → Matrix (Fin t) (Fin s) ℝ) (y : Fin m → EuclideanSpace ℝ (Fin n))
    (lam1 lam2 lamt lamg : ℝ) :
    Continuous (multiGgflObj p q G w X y lam1 lam2 lamt lamg) := by
  have h1 : Continuous
      (fun Θ : MultiTensor t s m ↦ ∑ r : Fin m, ggflObj p q G w X (y r) lam1 lamt lamg (Θ r)) :=
    continuous_finsetSum Finset.univ fun r _ ↦
      (continuous_ggflObj p q G w X (y r) lam1 lamt lamg).comp (PiLp.continuous_apply 2 _ r)
  have h2 : Continuous
      (fun Θ : MultiTensor t s m ↦ lam2 * ∑ i : Fin t, ∑ j : Fin s, ‖taskTube Θ i j‖) := by
    refine continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦
      continuous_finsetSum Finset.univ fun j _ ↦ ?_)
    have hcont : Continuous (fun Θ : MultiTensor t s m ↦ fun r : Fin m ↦ Θ r i j) :=
      continuous_pi fun r ↦ (PiLp.continuous_apply 2 _ r).matrix_elem i j
    exact ((PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).comp hcont).norm
  exact (h1.add h2).congr fun Θ ↦ rfl

/-- Injectivity of `predOp X` is equivalent to strict positivity of `‖predOp X θ‖` for all
nonzero matrices `θ`. -/
theorem injective_predOp_iff_forall_ne_zero {t s n : ℕ}
    (X : Fin n → Matrix (Fin t) (Fin s) ℝ) :
    Function.Injective (predOp X) ↔ ∀ θ : Matrix (Fin t) (Fin s) ℝ, θ ≠ 0 → 0 < ‖predOp X θ‖ := by
  rw [injective_iff_map_eq_zero (predOp X)]
  refine ⟨fun h θ hne ↦ norm_pos_iff.mpr (mt (h θ) hne), fun h θ h0 ↦ ?_⟩
  by_contra hne
  exact (h θ hne).ne' (by simp [h0])

/-- Quadratic coercivity `c * ‖θ‖^2 ≤ ‖predOp X θ‖^2` with `c > 0` implies injectivity of
`predOp X`. -/
theorem injective_predOp_of_coercive {t s n : ℕ}
    (X : Fin n → Matrix (Fin t) (Fin s) ℝ)
    (hcoerc : ∃ c : ℝ, 0 < c ∧ ∀ θ : Matrix (Fin t) (Fin s) ℝ, c * ‖θ‖ ^ 2 ≤ ‖predOp X θ‖ ^ 2) :
    Function.Injective (predOp X) := by
  obtain ⟨c, hc, hbound⟩ := hcoerc
  rw [injective_predOp_iff_forall_ne_zero]
  intro θ hθ
  have hpos : 0 < c * ‖θ‖ ^ 2 := mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr hθ))
  have hsq : 0 < ‖predOp X θ‖ ^ 2 := hpos.trans_le (hbound θ)
  exact lt_of_le_of_ne (norm_nonneg _) (Ne.symm (sq_pos_iff.mp hsq))

/-- Injectivity of `predOp X` on the finite-dimensional matrix space implies quadratic
coercivity `∃ c > 0, ∀ θ, c * ‖θ‖^2 ≤ ‖predOp X θ‖^2`. -/
theorem exists_pos_mul_norm_sq_le_predOp_sq_of_injective {t s n : ℕ}
    (X : Fin n → Matrix (Fin t) (Fin s) ℝ) (hX : Function.Injective (predOp X)) :
    ∃ c : ℝ, 0 < c ∧ ∀ θ : Matrix (Fin t) (Fin s) ℝ, c * ‖θ‖ ^ 2 ≤ ‖predOp X θ‖ ^ 2 := by
  by_cases hdim : Nonempty (Fin t × Fin s)
  · rcases hdim with ⟨⟨i₀, j₀⟩⟩
    let S : Set (EuclideanSpace ℝ (Fin 1 × Fin t × Fin s)) := Metric.sphere 0 1
    let e := tensorVecEquiv t s 1
    let v₁ : EuclideanSpace ℝ (Fin 1 × Fin t × Fin s) := EuclideanSpace.single (0, i₀, j₀) 1
    have hv₁_norm : ‖v₁‖ = 1 := by simp [v₁]
    have hS_ne : S.Nonempty := ⟨v₁, mem_sphere_zero_iff_norm.mpr hv₁_norm⟩
    have hS_cpct : IsCompact S := isCompact_sphere 0 1
    let f : EuclideanSpace ℝ (Fin 1 × Fin t × Fin s) → ℝ :=
      fun v ↦ ‖predOp X ((e.symm v) 0)‖ ^ 2
    have hf_cont : Continuous f := by
      have hproj : Continuous (fun v : EuclideanSpace ℝ (Fin 1 × Fin t × Fin s) ↦ (e.symm v) 0) :=
        (PiLp.continuous_apply 2 _ 0).comp e.symm.continuous
      exact ((predOp X).continuous.comp hproj).norm.pow 2
    obtain ⟨v₀, hv₀S, hv₀_min⟩ := hS_cpct.exists_isMinOn hS_ne hf_cont.continuousOn
    have hv₀_ne : (e.symm v₀) 0 ≠ 0 := by
      intro hzero
      have hnorm0 : ‖e.symm v₀‖ = 0 := by
        rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one, hzero, norm_zero, sq, mul_zero, Real.sqrt_zero]
      rw [e.symm.norm_map] at hnorm0
      have hv₀_norm : ‖v₀‖ = 1 := mem_sphere_zero_iff_norm.mp hv₀S
      linarith
    have hc_pos : 0 < f v₀ := by
      have hlt : 0 < ‖predOp X ((e.symm v₀) 0)‖ :=
        (injective_predOp_iff_forall_ne_zero X).mp hX _ hv₀_ne
      exact sq_pos_of_pos hlt
    refine ⟨f v₀, hc_pos, fun θ ↦ ?_⟩
    by_cases hθ : θ = 0
    · simp [hθ]
    · have hθ_pos : 0 < ‖θ‖ := norm_pos_iff.mpr hθ
      let Θ : MultiTensor t s 1 := WithLp.toLp 2 (fun _ ↦ ‖θ‖⁻¹ • θ)
      let v : EuclideanSpace ℝ (Fin 1 × Fin t × Fin s) := e Θ
      have hv_norm : ‖v‖ = 1 := by
        rw [e.norm_map, PiLp.norm_eq_of_L2, Fin.sum_univ_one]
        have hscaled : ‖(‖θ‖⁻¹ • θ)‖ = 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hθ_pos.le), inv_mul_cancel₀ hθ_pos.ne']
        simp [Θ, hscaled]
      have hle : f v₀ ≤ f v := hv₀_min (mem_sphere_zero_iff_norm.mpr hv_norm)
      have hv_eval : (e.symm v) 0 = ‖θ‖⁻¹ • θ := by simp [v, Θ]
      have hfv : f v = (‖θ‖⁻¹) ^ 2 * ‖predOp X θ‖ ^ 2 := by
        simp only [f, hv_eval, map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hθ_pos.le),
          mul_pow]
      rw [hfv] at hle
      have hmul := mul_le_mul_of_nonneg_right hle (sq_nonneg ‖θ‖)
      have hcancel : (‖θ‖⁻¹) ^ 2 * ‖predOp X θ‖ ^ 2 * ‖θ‖ ^ 2 = ‖predOp X θ‖ ^ 2 := by
        field_simp [hθ_pos.ne']
      linarith
  · refine ⟨1, one_pos, fun θ ↦ ?_⟩
    have hempty : IsEmpty (Fin t × Fin s) := not_nonempty_iff.mp hdim
    have hθ_eq : θ = 0 := by
      ext i j
      exact False.elim (hempty.false (i, j))
    simp [hθ_eq]

/-- Strict convexity of `ggflObj` when `predOp X` is injective, `1 ≤ p`, `1 ≤ q`, and
all penalty parameters and edge weights are nonnegative. -/
theorem strictConvexOn_ggflObj {t s n : ℕ} (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] (w : SpatialEdge G → ℝ)
    (X : Fin n → Matrix (Fin t) (Fin s) ℝ) (hX : Function.Injective (predOp X))
    (y : EuclideanSpace ℝ (Fin n)) {lam1 lamt lamg : ℝ}
    (hlam1 : 0 ≤ lam1) (hlamt : 0 ≤ lamt) (hlamg : 0 ≤ lamg) (hw : ∀ e, 0 ≤ w e) :
    StrictConvexOn ℝ Set.univ (ggflObj p q G w X y lam1 lamt lamg) := by
  have hdata : StrictConvexOn ℝ Set.univ
      (fun θ : Matrix (Fin t) (Fin s) ℝ ↦ 1 / 2 * ‖y - predOp X θ‖ ^ 2) := by
    refine ⟨convex_univ, fun θ₁ _ θ₂ _ hne a b ha hb hab ↦ ?_⟩
    have hyne : y - predOp X θ₁ ≠ y - predOp X θ₂ := fun heq ↦
      hne (hX (sub_right_injective heq))
    have hlin : y - predOp X (a • θ₁ + b • θ₂) =
        a • (y - predOp X θ₁) + b • (y - predOp X θ₂) := by
      rw [map_add, map_smul, map_smul, smul_sub, smul_sub]
      calc
        y - (a • predOp X θ₁ + b • predOp X θ₂)
            = (a + b) • y - (a • predOp X θ₁ + b • predOp X θ₂) := by rw [hab, one_smul]
        _ = (a • y - a • predOp X θ₁) + (b • y - b • predOp X θ₂) := by rw [add_smul]; abel
    have hsq := strictConvexOn_norm_sq.2 (Set.mem_univ (y - predOp X θ₁))
      (Set.mem_univ (y - predOp X θ₂)) hyne ha hb hab
    dsimp only at hsq ⊢
    rw [hlin]
    simp only [smul_eq_mul] at hsq ⊢
    linarith
  exact (hdata.add_convexOn (convexOn_ggflPenalty p q G w hlam1 hlamt hlamg hw)).congr
    fun θ _ ↦ by simp only [Pi.add_apply, ggflObj_def]; ring

/-- Strict convexity of `multiGgflObj` when `predOp X` is injective, `1 ≤ p`, `1 ≤ q`,
and all penalty parameters and edge weights are nonnegative. -/
theorem strictConvexOn_multiGgflObj {t s m n : ℕ} (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] (w : SpatialEdge G → ℝ)
    (X : Fin n → Matrix (Fin t) (Fin s) ℝ) (hX : Function.Injective (predOp X))
    (y : Fin m → EuclideanSpace ℝ (Fin n)) {lam1 lam2 lamt lamg : ℝ}
    (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2) (hlamt : 0 ≤ lamt) (hlamg : 0 ≤ lamg)
    (hw : ∀ e, 0 ≤ w e) :
    StrictConvexOn ℝ Set.univ (multiGgflObj p q G w X y lam1 lam2 lamt lamg) := by
  refine ⟨convex_univ, fun Θ₁ _ Θ₂ _ hne a b ha hb hab ↦ ?_⟩
  have hdiff : ∃ r₀ : Fin m, Θ₁ r₀ ≠ Θ₂ r₀ := by
    by_contra hall
    push Not at hall
    exact hne (PiLp.ext hall)
  obtain ⟨r₀, hr₀⟩ := hdiff
  have hstrict : ggflObj p q G w X (y r₀) lam1 lamt lamg ((a • Θ₁ + b • Θ₂) r₀) <
      a * ggflObj p q G w X (y r₀) lam1 lamt lamg (Θ₁ r₀) +
        b * ggflObj p q G w X (y r₀) lam1 lamt lamg (Θ₂ r₀) := by
    simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
      (strictConvexOn_ggflObj p q G w X hX (y r₀) hlam1 hlamt hlamg hw).2
        (Set.mem_univ (Θ₁ r₀)) (Set.mem_univ (Θ₂ r₀)) hr₀ ha hb hab
  have hle : ∀ r : Fin m,
      ggflObj p q G w X (y r) lam1 lamt lamg ((a • Θ₁ + b • Θ₂) r) ≤
      a * ggflObj p q G w X (y r) lam1 lamt lamg (Θ₁ r) +
        b * ggflObj p q G w X (y r) lam1 lamt lamg (Θ₂ r) := fun r ↦ by
    simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
      (convexOn_ggflObj p q G w X (y r) hlam1 hlamt hlamg hw).2
        (Set.mem_univ (Θ₁ r)) (Set.mem_univ (Θ₂ r)) ha.le hb.le hab
  have hsum_lt := Finset.sum_lt_sum (fun r _ ↦ hle r) ⟨r₀, Finset.mem_univ r₀, hstrict⟩
  have h2 : (∑ i : Fin t, ∑ j : Fin s, ‖taskTube (a • Θ₁ + b • Θ₂) i j‖) ≤
      a * (∑ i : Fin t, ∑ j : Fin s, ‖taskTube Θ₁ i j‖) +
        b * (∑ i : Fin t, ∑ j : Fin s, ‖taskTube Θ₂ i j‖) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [taskTube_add, taskTube_smul, taskTube_smul]
    exact convexOn_univ_norm.2 (Set.mem_univ _) (Set.mem_univ _) ha.le hb.le hab
  have htube := mul_le_mul_of_nonneg_left h2 hlam2
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_lt
  simp only [multiGgflObj_def, smul_eq_mul]
  linarith

private lemma isCompact_closedBall_multiTensor {t s m : ℕ} (R : ℝ) :
    IsCompact (Metric.closedBall (0 : MultiTensor t s m) R) := by
  let e := tensorVecEquiv t s m
  have himg : Metric.closedBall (0 : MultiTensor t s m) R =
      e.symm '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin m × Fin t × Fin s)) R := by
    ext Θ
    simp only [Metric.mem_closedBall, dist_zero_right, Set.mem_image]
    refine ⟨fun h ↦ ⟨e Θ, ?_, e.symm_apply_apply Θ⟩, fun ⟨v, hv, hvΘ⟩ ↦ ?_⟩
    · simpa [e.norm_map] using h
    · rw [← hvΘ, e.symm.norm_map]; exact hv
  rw [himg]
  exact (isCompact_closedBall _ R).image e.symm.continuous

private lemma multiGgflObj_ge_lam1_norm {t s m n : ℕ} (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] (w : SpatialEdge G → ℝ)
    (X : Fin n → Matrix (Fin t) (Fin s) ℝ) (y : Fin m → EuclideanSpace ℝ (Fin n))
    {lam1 lam2 lamt lamg : ℝ} (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2)
    (hlamt : 0 ≤ lamt) (hlamg : 0 ≤ lamg) (hw : ∀ e, 0 ≤ w e) (Θ : MultiTensor t s m) :
    lam1 * ‖Θ‖ ≤ multiGgflObj p q G w X y lam1 lam2 lamt lamg Θ := by
  have hnorm_le_l1 : ‖Θ‖ ≤ ∑ r : Fin m, ∑ i : Fin t, ∑ j : Fin s, |Θ r i j| := by
    have hsq : ‖Θ‖ ^ 2 ≤ (∑ r : Fin m, ∑ i : Fin t, ∑ j : Fin s, |Θ r i j|) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      have hmat (r : Fin m) : ‖Θ r‖ ^ 2 = ∑ i : Fin t, ∑ j : Fin s, |Θ r i j| ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [sq_abs, sq]
      simp_rw [hmat]
      calc
        ∑ r : Fin m, (∑ i : Fin t, ∑ j : Fin s, |Θ r i j| ^ 2)
            ≤ ∑ r : Fin m, (∑ i : Fin t, (∑ j : Fin s, |Θ r i j|) ^ 2) :=
          Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦
            Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ abs_nonneg _
        _ ≤ ∑ r : Fin m, (∑ i : Fin t, ∑ j : Fin s, |Θ r i j|) ^ 2 :=
          Finset.sum_le_sum fun _ _ ↦ Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦
            Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        _ ≤ (∑ r : Fin m, ∑ i : Fin t, ∑ j : Fin s, |Θ r i j|) ^ 2 :=
          Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦
            Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    exact (sq_le_sq₀ (norm_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).mp hsq
  have h1 : lam1 * ‖Θ‖ ≤ ∑ r : Fin m, ggflObj p q G w X (y r) lam1 lamt lamg (Θ r) := by
    have hmul : lam1 * ‖Θ‖ ≤ ∑ r : Fin m, lam1 * ∑ i : Fin t, ∑ j : Fin s, |Θ r i j| := by
      rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hnorm_le_l1 hlam1
    refine hmul.trans (Finset.sum_le_sum fun r _ ↦ ?_)
    rw [ggflObj_def]
    have hdata : 0 ≤ 1 / 2 * ‖y r - predOp X (Θ r)‖ ^ 2 := by positivity
    have ht : 0 ≤ lamt * ∑ i : Fin (t - 1),
        ‖(WithLp.toLp p (tempDiffRow (Θ r) i) : PiLp p (fun _ : Fin s ↦ ℝ))‖ :=
      mul_nonneg hlamt (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    have hg : 0 ≤ lamg * ∑ e : SpatialEdge G,
        w e * ‖(WithLp.toLp q (spatialDiffCol (Θ r) e.1.1 e.1.2) : PiLp q (fun _ : Fin t ↦ ℝ))‖ :=
      mul_nonneg hlamg (Finset.sum_nonneg fun e _ ↦ mul_nonneg (hw e) (norm_nonneg _))
    linarith
  have hl2 : 0 ≤ lam2 * ∑ i : Fin t, ∑ j : Fin s, ‖taskTube Θ i j‖ :=
    mul_nonneg hlam2 (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  rw [multiGgflObj_def]; linarith

private lemma multiGgflObj_ge_quad_coercive {t s m n : ℕ} (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] (w : SpatialEdge G → ℝ)
    (X : Fin n → Matrix (Fin t) (Fin s) ℝ) (y : Fin m → EuclideanSpace ℝ (Fin n))
    {lam1 lam2 lamt lamg c : ℝ}
    (hX : ∀ θ : Matrix (Fin t) (Fin s) ℝ, c * ‖θ‖ ^ 2 ≤ ‖predOp X θ‖ ^ 2)
    (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2) (hlamt : 0 ≤ lamt) (hlamg : 0 ≤ lamg)
    (hw : ∀ e, 0 ≤ w e) (Θ : MultiTensor t s m) :
    (c / 4) * ‖Θ‖ ^ 2 - ∑ r : Fin m, 1 / 2 * ‖y r‖ ^ 2 ≤
      multiGgflObj p q G w X y lam1 lam2 lamt lamg Θ := by
  have hsingle : ∀ r : Fin m,
      (c / 4) * ‖Θ r‖ ^ 2 - 1 / 2 * ‖y r‖ ^ 2 ≤
        ggflObj p q G w X (y r) lam1 lamt lamg (Θ r) := fun r ↦ by
    have htri : ‖predOp X (Θ r)‖ ≤ ‖y r - predOp X (Θ r)‖ + ‖y r‖ := by
      calc
        ‖predOp X (Θ r)‖ = ‖y r - (y r - predOp X (Θ r))‖ := by abel_nf
        _ ≤ ‖y r‖ + ‖y r - predOp X (Θ r)‖ := norm_sub_le _ _
        _ = ‖y r - predOp X (Θ r)‖ + ‖y r‖ := add_comm _ _
    have hsq1 : ‖predOp X (Θ r)‖ ^ 2 ≤ (‖y r - predOp X (Θ r)‖ + ‖y r‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hsq2 : (‖y r - predOp X (Θ r)‖ + ‖y r‖) ^ 2 ≤
        2 * ‖y r - predOp X (Θ r)‖ ^ 2 + 2 * ‖y r‖ ^ 2 := by
      nlinarith [sq_nonneg (‖y r - predOp X (Θ r)‖ - ‖y r‖)]
    have hcx := hX (Θ r)
    have hl1 : 0 ≤ lam1 * ∑ i : Fin t, ∑ j : Fin s, |Θ r i j| :=
      mul_nonneg hlam1 (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    have ht : 0 ≤ lamt * ∑ i : Fin (t - 1),
        ‖(WithLp.toLp p (tempDiffRow (Θ r) i) : PiLp p (fun _ : Fin s ↦ ℝ))‖ :=
      mul_nonneg hlamt (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    have hg : 0 ≤ lamg * ∑ e : SpatialEdge G,
        w e * ‖(WithLp.toLp q (spatialDiffCol (Θ r) e.1.1 e.1.2) : PiLp q (fun _ : Fin t ↦ ℝ))‖ :=
      mul_nonneg hlamg (Finset.sum_nonneg fun e _ ↦ mul_nonneg (hw e) (norm_nonneg _))
    rw [ggflObj_def]
    linarith
  have hsum : (c / 4) * ‖Θ‖ ^ 2 - ∑ r : Fin m, 1 / 2 * ‖y r‖ ^ 2 ≤
      ∑ r : Fin m, ggflObj p q G w X (y r) lam1 lamt lamg (Θ r) := by
    rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun r _ ↦ hsingle r
  have hl2 : 0 ≤ lam2 * ∑ i : Fin t, ∑ j : Fin s, ‖taskTube Θ i j‖ :=
    mul_nonneg hlam2 (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  rw [multiGgflObj_def]
  linarith

private lemma exists_isMinOn_of_coercive_multiTensor {t s m : ℕ}
    {f : MultiTensor t s m → ℝ} (hf : Continuous f)
    (hcoerc : ∃ R : ℝ, 0 ≤ R ∧ ∀ Θ : MultiTensor t s m, R < ‖Θ‖ → f 0 ≤ f Θ) :
    ∃ Θ₀ : MultiTensor t s m, IsMinOn f Set.univ Θ₀ := by
  obtain ⟨R, hR, htail⟩ := hcoerc
  have hne : (Metric.closedBall (0 : MultiTensor t s m) R).Nonempty :=
    ⟨0, Metric.mem_closedBall_self hR⟩
  obtain ⟨Θ₀, _, hmin⟩ :=
    (isCompact_closedBall_multiTensor R).exists_isMinOn hne hf.continuousOn
  refine ⟨Θ₀, fun Θ _ ↦ ?_⟩
  by_cases hmem : Θ ∈ Metric.closedBall (0 : MultiTensor t s m) R
  · exact hmin hmem
  · simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hmem
    exact (hmin (Metric.mem_closedBall_self hR)).trans (htail Θ hmem)

/-- Existence of a global minimizer for `multiGgflObj` whenever `1 ≤ p`, `1 ≤ q`, all
regularization parameters and edge weights are nonnegative, and either `0 < λ₁` or `predOp X`
is injective. -/
theorem exists_isMinOn_multiGgflObj {t s m n : ℕ} (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] (w : SpatialEdge G → ℝ)
    (X : Fin n → Matrix (Fin t) (Fin s) ℝ) (y : Fin m → EuclideanSpace ℝ (Fin n))
    {lam1 lam2 lamt lamg : ℝ} (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2)
    (hlamt : 0 ≤ lamt) (hlamg : 0 ≤ lamg) (hw : ∀ e, 0 ≤ w e)
    (hcoerc : 0 < lam1 ∨ Function.Injective (predOp X)) :
    ∃ Θ₀ : MultiTensor t s m,
      IsMinOn (multiGgflObj p q G w X y lam1 lam2 lamt lamg) Set.univ Θ₀ := by
  refine exists_isMinOn_of_coercive_multiTensor
    (continuous_multiGgflObj p q G w X y lam1 lam2 lamt lamg) ?_
  rcases hcoerc with hlam1_pos | hX
  · let M := multiGgflObj p q G w X y lam1 lam2 lamt lamg 0
    refine ⟨max 0 (M / lam1), le_max_left _ _, fun Θ hΘ ↦ ?_⟩
    have hM_lt : M / lam1 < ‖Θ‖ := (le_max_right 0 (M / lam1)).trans_lt hΘ
    have hmul : M < lam1 * ‖Θ‖ := by
      have := (div_lt_iff₀' hlam1_pos).mp hM_lt
      linarith
    exact hmul.le.trans (multiGgflObj_ge_lam1_norm p q G w X y hlam1 hlam2 hlamt hlamg hw Θ)
  · obtain ⟨c, hc, hbound⟩ := exists_pos_mul_norm_sq_le_predOp_sq_of_injective X hX
    let M := multiGgflObj p q G w X y lam1 lam2 lamt lamg 0
    let C := ∑ r : Fin m, 1 / 2 * ‖y r‖ ^ 2
    let R := Real.sqrt (max 0 (4 * (M + C) / c))
    refine ⟨R, Real.sqrt_nonneg _, fun Θ hΘ ↦ ?_⟩
    have hR2 : max 0 (4 * (M + C) / c) < ‖Θ‖ ^ 2 := by
      have hpos_R : R ^ 2 < ‖Θ‖ ^ 2 :=
        pow_lt_pow_left₀ hΘ (Real.sqrt_nonneg _) two_ne_zero
      rwa [Real.sq_sqrt (le_max_left _ _)] at hpos_R
    have hbound2 : 4 * (M + C) / c < ‖Θ‖ ^ 2 := (le_max_right 0 _).trans_lt hR2
    have hquad : M < (c / 4) * ‖Θ‖ ^ 2 - C := by
      have hc4 : 0 < c / 4 := by positivity
      have := (div_lt_iff₀ hc4).mp (by
        have hrew : 4 * (M + C) / c = (M + C) / (c / 4) := by ring
        rwa [← hrew])
      linarith
    exact hquad.le.trans
      (multiGgflObj_ge_quad_coercive p q G w X y hbound hlam1 hlam2 hlamt hlamg hw Θ)

/-- Existence and uniqueness of the global minimizer of `multiGgflObj` when `predOp X`
is injective, `1 ≤ p`, `1 ≤ q`, and all regularization parameters and edge weights are nonnegative.
-/
theorem existsUnique_isMinOn_multiGgflObj {t s m n : ℕ} (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] (w : SpatialEdge G → ℝ)
    (X : Fin n → Matrix (Fin t) (Fin s) ℝ) (hX : Function.Injective (predOp X))
    (y : Fin m → EuclideanSpace ℝ (Fin n)) {lam1 lam2 lamt lamg : ℝ}
    (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2) (hlamt : 0 ≤ lamt) (hlamg : 0 ≤ lamg)
    (hw : ∀ e, 0 ≤ w e) :
    ∃! Θ₀ : MultiTensor t s m,
      IsMinOn (multiGgflObj p q G w X y lam1 lam2 lamt lamg) Set.univ Θ₀ := by
  obtain ⟨Θ₀, hmin₀⟩ := exists_isMinOn_multiGgflObj p q G w X y hlam1 hlam2 hlamt hlamg hw
    (Or.inr hX)
  refine ⟨Θ₀, hmin₀, fun Θ₁ hmin₁ ↦ ?_⟩
  by_contra hne
  have hsc := (strictConvexOn_multiGgflObj p q G w X hX y hlam1 hlam2 hlamt hlamg hw).2
    (Set.mem_univ Θ₁) (Set.mem_univ Θ₀) hne (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have heq : multiGgflObj p q G w X y lam1 lam2 lamt lamg Θ₁ =
      multiGgflObj p q G w X y lam1 lam2 lamt lamg Θ₀ :=
    le_antisymm (hmin₁ (Set.mem_univ Θ₀)) (hmin₀ (Set.mem_univ Θ₁))
  simp only [smul_eq_mul, heq] at hsc
  have hge := hmin₀ (Set.mem_univ ((1 / 2 : ℝ) • Θ₁ + (1 / 2 : ℝ) • Θ₀))
  change multiGgflObj p q G w X y lam1 lam2 lamt lamg Θ₀ ≤
    multiGgflObj p q G w X y lam1 lam2 lamt lamg ((1 / 2 : ℝ) • Θ₁ + (1 / 2 : ℝ) • Θ₀) at hge
  linarith

/-- Strict convexity of `multiGgflObj` under quadratic coercivity of `predOp X`. -/
theorem strictConvexOn_multiGgflObj_of_coercive {t s m n : ℕ} (p q : ℝ≥0∞) [Fact (1 ≤ p)]
    [Fact (1 ≤ q)] (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] (w : SpatialEdge G → ℝ)
    (X : Fin n → Matrix (Fin t) (Fin s) ℝ)
    (hcoerc : ∃ c : ℝ, 0 < c ∧ ∀ θ : Matrix (Fin t) (Fin s) ℝ, c * ‖θ‖ ^ 2 ≤ ‖predOp X θ‖ ^ 2)
    (y : Fin m → EuclideanSpace ℝ (Fin n)) {lam1 lam2 lamt lamg : ℝ}
    (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2) (hlamt : 0 ≤ lamt) (hlamg : 0 ≤ lamg)
    (hw : ∀ e, 0 ≤ w e) :
    StrictConvexOn ℝ Set.univ (multiGgflObj p q G w X y lam1 lam2 lamt lamg) :=
  strictConvexOn_multiGgflObj p q G w X (injective_predOp_of_coercive X hcoerc)
    y hlam1 hlam2 hlamt hlamg hw

/-- Existence of a global minimizer for `multiGgflObj` under `0 < λ₁` or quadratic coercivity
of `predOp X`. -/
theorem exists_isMinOn_multiGgflObj_of_coercive {t s m n : ℕ} (p q : ℝ≥0∞) [Fact (1 ≤ p)]
    [Fact (1 ≤ q)] (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] (w : SpatialEdge G → ℝ)
    (X : Fin n → Matrix (Fin t) (Fin s) ℝ) (y : Fin m → EuclideanSpace ℝ (Fin n))
    {lam1 lam2 lamt lamg : ℝ} (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2)
    (hlamt : 0 ≤ lamt) (hlamg : 0 ≤ lamg) (hw : ∀ e, 0 ≤ w e)
    (hcoerc : 0 < lam1 ∨
      ∃ c : ℝ, 0 < c ∧ ∀ θ : Matrix (Fin t) (Fin s) ℝ, c * ‖θ‖ ^ 2 ≤ ‖predOp X θ‖ ^ 2) :
    ∃ Θ₀ : MultiTensor t s m,
      IsMinOn (multiGgflObj p q G w X y lam1 lam2 lamt lamg) Set.univ Θ₀ :=
  exists_isMinOn_multiGgflObj p q G w X y hlam1 hlam2 hlamt hlamg hw
    (hcoerc.imp_right (injective_predOp_of_coercive X))

/-- Existence and uniqueness of the global minimizer of `multiGgflObj` under quadratic
coercivity of `predOp X`. -/
theorem existsUnique_isMinOn_multiGgflObj_of_coercive {t s m n : ℕ} (p q : ℝ≥0∞) [Fact (1 ≤ p)]
    [Fact (1 ≤ q)] (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] (w : SpatialEdge G → ℝ)
    (X : Fin n → Matrix (Fin t) (Fin s) ℝ)
    (hcoerc : ∃ c : ℝ, 0 < c ∧ ∀ θ : Matrix (Fin t) (Fin s) ℝ, c * ‖θ‖ ^ 2 ≤ ‖predOp X θ‖ ^ 2)
    (y : Fin m → EuclideanSpace ℝ (Fin n)) {lam1 lam2 lamt lamg : ℝ}
    (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2) (hlamt : 0 ≤ lamt) (hlamg : 0 ≤ lamg)
    (hw : ∀ e, 0 ≤ w e) :
    ∃! Θ₀ : MultiTensor t s m,
      IsMinOn (multiGgflObj p q G w X y lam1 lam2 lamt lamg) Set.univ Θ₀ :=
  existsUnique_isMinOn_multiGgflObj p q G w X (injective_predOp_of_coercive X hcoerc)
    y hlam1 hlam2 hlamt hlamg hw

/-! ### 3. Graph Total Variation (GTV) Objective and Kronecker-Sum Equivalence -/

private lemma sqrt_abs_mul_sub_real_sign_self {a : ℝ} (ha : 0 ≤ a) (x : ℝ) :
    Real.sqrt |a| * |x - Real.sign a * x| = 0 := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp [Real.sign_zero]
  · simp [Real.sign_of_pos ha_pos]

/-- Graph total variation (GTV) penalty term associated with covariance matrix
`Σ : Matrix (Fin s × Fin t) (Fin s × Fin t) ℝ`. -/
noncomputable def gtvPenalty {t s : ℕ} (lamtv : ℝ)
    (Sigma : Matrix (Fin s × Fin t) (Fin s × Fin t) ℝ) (θ : Matrix (Fin t) (Fin s) ℝ) : ℝ :=
  lamtv * ∑ u : Fin s × Fin t, ∑ v : Fin s × Fin t,
    Real.sqrt |Sigma u v| * |θ u.2 u.1 - Real.sign (Sigma u v) * θ v.2 v.1|

/-- Definitional expansion of `gtvPenalty`. -/
theorem gtvPenalty_def {t s : ℕ} (lamtv : ℝ)
    (Sigma : Matrix (Fin s × Fin t) (Fin s × Fin t) ℝ) (θ : Matrix (Fin t) (Fin s) ℝ) :
    gtvPenalty lamtv Sigma θ =
      lamtv * ∑ u : Fin s × Fin t, ∑ v : Fin s × Fin t,
        Real.sqrt |Sigma u v| * |θ u.2 u.1 - Real.sign (Sigma u v) * θ v.2 v.1| := rfl

/-- Graph total variation (GTV) single-task regression objective. -/
noncomputable def gtvObj {t s n : ℕ} (X : Fin n → Matrix (Fin t) (Fin s) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (lam1 lamtv : ℝ)
    (Sigma : Matrix (Fin s × Fin t) (Fin s × Fin t) ℝ) (θ : Matrix (Fin t) (Fin s) ℝ) : ℝ :=
  1 / (n : ℝ) * ‖y - predOp X θ‖ ^ 2 + lam1 * ∑ i : Fin t, ∑ j : Fin s, |θ i j| +
    gtvPenalty lamtv Sigma θ

/-- Definitional expansion of `gtvObj`. -/
theorem gtvObj_def {t s n : ℕ} (X : Fin n → Matrix (Fin t) (Fin s) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (lam1 lamtv : ℝ)
    (Sigma : Matrix (Fin s × Fin t) (Fin s × Fin t) ℝ) (θ : Matrix (Fin t) (Fin s) ℝ) :
    gtvObj X y lam1 lamtv Sigma θ =
      1 / (n : ℝ) * ‖y - predOp X θ‖ ^ 2 + lam1 * ∑ i : Fin t, ∑ j : Fin s, |θ i j| +
        gtvPenalty lamtv Sigma θ := rfl

/-- When the predictor covariance matrix admits a Kronecker sum decomposition
`Σ = Σ_s ⊗ₖ 1 + 1 ⊗ₖ Σ_t` with nonnegative diagonals on `Σ_t` and `Σ_s`, the GTV penalty
decouples additively into temporal and spatial `ℓ₁` total variation sums. -/
theorem gtvPenalty_kroneckerSum_eq {t s : ℕ} (lamtv : ℝ)
    (Sigma_s : Matrix (Fin s) (Fin s) ℝ) (Sigma_t : Matrix (Fin t) (Fin t) ℝ)
    (hSigma_t_diag : ∀ i : Fin t, 0 ≤ Sigma_t i i)
    (hSigma_s_diag : ∀ j : Fin s, 0 ≤ Sigma_s j j) (θ : Matrix (Fin t) (Fin s) ℝ) :
    gtvPenalty lamtv (Matrix.kroneckerSum Sigma_s Sigma_t) θ =
      lamtv * ∑ i : Fin t, ∑ i' : Fin t, Real.sqrt |Sigma_t i i'| *
        ‖WithLp.toLp 1 (fun j : Fin s ↦ θ i j - Real.sign (Sigma_t i i') * θ i' j)‖ +
      lamtv * ∑ j : Fin s, ∑ j' : Fin s, Real.sqrt |Sigma_s j j'| *
        ‖WithLp.toLp 1 (fun i : Fin t ↦ θ i j - Real.sign (Sigma_s j j') * θ i j')‖ := by
  classical
  let term (j : Fin s) (i : Fin t) (j' : Fin s) (i' : Fin t) : ℝ :=
    Real.sqrt |Matrix.kroneckerSum Sigma_s Sigma_t (j, i) (j', i')| *
      |θ i j - Real.sign (Matrix.kroneckerSum Sigma_s Sigma_t (j, i) (j', i')) * θ i' j'|
  have hsplit (j j' : Fin s) (i i' : Fin t) :
      term j i j' i' =
        (if j = j' ∧ i ≠ i' then
          Real.sqrt |Sigma_t i i'| * |θ i j - Real.sign (Sigma_t i i') * θ i' j| else 0) +
        (if j ≠ j' ∧ i = i' then
          Real.sqrt |Sigma_s j j'| * |θ i j - Real.sign (Sigma_s j j') * θ i j'| else 0) := by
    dsimp [term]
    by_cases hj : j = j' <;> by_cases hi : i = i'
    · subst hj hi
      simp [Matrix.kroneckerSum_apply, sqrt_abs_mul_sub_real_sign_self
        (add_nonneg (hSigma_s_diag j) (hSigma_t_diag i)) (θ i j)]
    · subst hj; simp [Matrix.kroneckerSum_apply, hi]
    · subst hi; simp [Matrix.kroneckerSum_apply, hj]
    · simp [Matrix.kroneckerSum_apply, hj, hi]
  have hL :
      (∑ u : Fin s × Fin t, ∑ v : Fin s × Fin t,
        Real.sqrt |Matrix.kroneckerSum Sigma_s Sigma_t u v| *
          |θ u.2 u.1 - Real.sign (Matrix.kroneckerSum Sigma_s Sigma_t u v) * θ v.2 v.1|) =
      (∑ j : Fin s, ∑ i : Fin t, ∑ j' : Fin s, ∑ i' : Fin t, term j i j' i') := by
    simp_rw [Fintype.sum_prod_type]; rfl
  rw [gtvPenalty_def, hL]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have ht_eq :
      (∑ j : Fin s, ∑ i : Fin t, ∑ j' : Fin s, ∑ i' : Fin t,
        if j = j' ∧ i ≠ i' then
          Real.sqrt |Sigma_t i i'| * |θ i j - Real.sign (Sigma_t i i') * θ i' j| else 0) =
      ∑ i : Fin t, ∑ i' : Fin t, Real.sqrt |Sigma_t i i'| *
        ‖WithLp.toLp 1 (fun j : Fin s ↦ θ i j - Real.sign (Sigma_t i i') * θ i' j)‖ := by
    have hinner (j : Fin s) (i : Fin t) :
        (∑ j' : Fin s, ∑ i' : Fin t,
          if j = j' ∧ i ≠ i' then
            Real.sqrt |Sigma_t i i'| * |θ i j - Real.sign (Sigma_t i i') * θ i' j| else 0) =
        ∑ i' : Fin t, Real.sqrt |Sigma_t i i'| * |θ i j - Real.sign (Sigma_t i i') * θ i' j| := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i' _ ↦ ?_
      by_cases hi : i = i'
      · subst hi; simp [sqrt_abs_mul_sub_real_sign_self (hSigma_t_diag i) (θ i j)]
      · have hcongr (j' : Fin s) :
            (if j = j' ∧ i ≠ i' then
              Real.sqrt |Sigma_t i i'| * |θ i j - Real.sign (Sigma_t i i') * θ i' j| else 0) =
            if j' = j then
              Real.sqrt |Sigma_t i i'| * |θ i j - Real.sign (Sigma_t i i') * θ i' j| else 0 := by
          simp [hi, eq_comm]
        simp_rw [hcongr]; simp
    simp_rw [hinner]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i' _ ↦ ?_
    rw [PiLp.norm_eq_of_L1, Finset.mul_sum]; simp [Real.norm_eq_abs]
  have hs_eq :
      (∑ j : Fin s, ∑ i : Fin t, ∑ j' : Fin s, ∑ i' : Fin t,
        if j ≠ j' ∧ i = i' then
          Real.sqrt |Sigma_s j j'| * |θ i j - Real.sign (Sigma_s j j') * θ i j'| else 0) =
      ∑ j : Fin s, ∑ j' : Fin s, Real.sqrt |Sigma_s j j'| *
        ‖WithLp.toLp 1 (fun i : Fin t ↦ θ i j - Real.sign (Sigma_s j j') * θ i j')‖ := by
    have hinner (j : Fin s) (i : Fin t) :
        (∑ j' : Fin s, ∑ i' : Fin t,
          if j ≠ j' ∧ i = i' then
            Real.sqrt |Sigma_s j j'| * |θ i j - Real.sign (Sigma_s j j') * θ i j'| else 0) =
        ∑ j' : Fin s, Real.sqrt |Sigma_s j j'| * |θ i j - Real.sign (Sigma_s j j') * θ i j'| := by
      refine Finset.sum_congr rfl fun j' _ ↦ ?_
      by_cases hj : j = j'
      · subst hj; simp [sqrt_abs_mul_sub_real_sign_self (hSigma_s_diag j) (θ i j)]
      · have hcongr (i' : Fin t) :
            (if j ≠ j' ∧ i = i' then
              Real.sqrt |Sigma_s j j'| * |θ i j - Real.sign (Sigma_s j j') * θ i j'| else 0) =
            if i' = i then
              Real.sqrt |Sigma_s j j'| * |θ i j - Real.sign (Sigma_s j j') * θ i j'| else 0 := by
          simp [hj, eq_comm]
        simp_rw [hcongr]; simp
    simp_rw [hinner]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j' _ ↦ ?_
    rw [PiLp.norm_eq_of_L1, Finset.mul_sum]; simp [Real.norm_eq_abs]
  rw [ht_eq, hs_eq, mul_add]

private lemma gtv_temporal_halved_eq {t s : ℕ} {lamt : ℝ} (hlamt : 0 ≤ lamt)
    (Sigma_t : Matrix (Fin t) (Fin t) ℝ)
    (hSigma_t_diag : ∀ i : Fin t, 0 ≤ Sigma_t i i)
    (hSigma_t_adj : ∀ i i' : Fin t, Int.natAbs ((i : ℤ) - i') = 1 → Sigma_t i i' = (lamt / 2) ^ 2)
    (hSigma_t_far : ∀ i i' : Fin t, 1 < Int.natAbs ((i : ℤ) - i') → Sigma_t i i' = 0)
    (θ : Matrix (Fin t) (Fin s) ℝ) :
    (∑ i : Fin t, ∑ i' : Fin t, Real.sqrt |Sigma_t i i'| *
      ‖WithLp.toLp 1 (fun j : Fin s ↦ θ i j - Real.sign (Sigma_t i i') * θ i' j)‖) =
      lamt * ∑ i : Fin (t - 1), ‖WithLp.toLp 1 (tempDiffRow θ i)‖ := by
  have hterm (i i' : Fin t) :
      Real.sqrt |Sigma_t i i'| *
        ‖WithLp.toLp 1 (fun j : Fin s ↦ θ i j - Real.sign (Sigma_t i i') * θ i' j)‖ =
      if i.1 + 1 = i'.1 then (lamt / 2) * ‖WithLp.toLp 1 (fun j : Fin s ↦ θ i j - θ i' j)‖
      else if i'.1 + 1 = i.1 then (lamt / 2) * ‖WithLp.toLp 1 (fun j : Fin s ↦ θ i' j - θ i j)‖
      else 0 := by
    have hcases : i = i' ∨ Int.natAbs ((i : ℤ) - i') = 1 ∨
        1 < Int.natAbs ((i : ℤ) - i') := by omega
    rcases hcases with rfl | hadj | hfar
    · have h0 : Real.sqrt |Sigma_t i i| *
          ‖WithLp.toLp 1 (fun j : Fin s ↦ θ i j - Real.sign (Sigma_t i i) * θ i j)‖ = 0 := by
        rw [PiLp.norm_eq_of_L1, Finset.mul_sum]
        exact Finset.sum_eq_zero fun j _ ↦ by
          simpa [Real.norm_eq_abs] using sqrt_abs_mul_sub_real_sign_self (hSigma_t_diag i) (θ i j)
      have hne1 : i.1 + 1 ≠ i.1 := by omega
      rw [ite_eq_right hne1, ite_eq_right hne1, h0]
    · have hsig : Sigma_t i i' = (lamt / 2) ^ 2 := hSigma_t_adj i i' hadj
      have hsqrt : Real.sqrt |Sigma_t i i'| = lamt / 2 := by
        rw [hsig, abs_of_nonneg (sq_nonneg _), Real.sqrt_sq (by linarith)]
      have hdir : (i.1 + 1 = i'.1 ∧ ¬ i'.1 + 1 = i.1) ∨
          (¬ i.1 + 1 = i'.1 ∧ i'.1 + 1 = i.1) := by omega
      rcases hlamt.eq_or_lt with rfl | hlamt_pos
      · rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [hsqrt, h1, h2]
      · have hsgn : Real.sign (Sigma_t i i') = 1 := by
          rw [hsig]; exact Real.sign_of_pos (sq_pos_of_pos (by linarith))
        rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simp [hsqrt, hsgn, h1]
        · have hrev : ‖WithLp.toLp 1 (fun j : Fin s ↦ θ i j - θ i' j)‖ =
              ‖WithLp.toLp 1 (fun j : Fin s ↦ θ i' j - θ i j)‖ := by
            simp only [PiLp.norm_eq_of_L1, Real.norm_eq_abs]
            exact Finset.sum_congr rfl fun j _ ↦ abs_sub_comm _ _
          simp [hsqrt, hsgn, h1, h2, hrev]
    · have hne1 : ¬ i.1 + 1 = i'.1 := by omega
      have hne2 : ¬ i'.1 + 1 = i.1 := by omega
      simp [hSigma_t_far i i' hfar, hne1, hne2]
  simp_rw [hterm]
  cases t with
  | zero => simp
  | succ t' =>
    have hsplit (i i' : Fin (t' + 1)) :
        (if i.1 + 1 = i'.1 then (lamt / 2) * ‖WithLp.toLp 1 (fun j : Fin s ↦ θ i j - θ i' j)‖
         else if i'.1 + 1 = i.1 then (lamt / 2) * ‖WithLp.toLp 1 (fun j : Fin s ↦ θ i' j - θ i j)‖
         else 0) =
        (if i.1 + 1 = i'.1 then (lamt / 2) * ‖WithLp.toLp 1 (fun j : Fin s ↦ θ i j - θ i' j)‖
         else 0) +
        (if i'.1 + 1 = i.1 then (lamt / 2) * ‖WithLp.toLp 1 (fun j : Fin s ↦ θ i' j - θ i j)‖
         else 0) := by split_ifs <;> [omega; ring; ring; ring]
    have hfwd :
        (∑ i : Fin (t' + 1), ∑ i' : Fin (t' + 1),
          if i.1 + 1 = i'.1 then (lamt / 2) * ‖WithLp.toLp 1 (fun j : Fin s ↦ θ i j - θ i' j)‖
          else 0) = ∑ k : Fin t', (lamt / 2) * ‖WithLp.toLp 1 (tempDiffRow θ k)‖ := by
      rw [Fin.sum_univ_castSucc]
      have hlast : (∑ i' : Fin (t' + 1),
          if (Fin.last t').1 + 1 = i'.1 then
            (lamt / 2) * ‖WithLp.toLp 1 (fun j : Fin s ↦ θ (Fin.last t') j - θ i' j)‖ else 0) =
          0 := Finset.sum_eq_zero fun i' _ ↦ ite_eq_right (by simp only [Fin.val_last]; omega)
      rw [hlast, add_zero]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_eq_single k.succ]
      · rw [ite_eq_left (by simp [Fin.val_castSucc])]; rfl
      · intro i' _ hi'
        exact ite_eq_right fun heq ↦ hi' (Fin.ext (by simpa [Fin.val_castSucc] using heq.symm))
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have hbwd :
        (∑ i : Fin (t' + 1), ∑ i' : Fin (t' + 1),
          if i'.1 + 1 = i.1 then (lamt / 2) * ‖WithLp.toLp 1 (fun j : Fin s ↦ θ i' j - θ i j)‖
          else 0) = ∑ k : Fin t', (lamt / 2) * ‖WithLp.toLp 1 (tempDiffRow θ k)‖ := by
      rw [Finset.sum_comm, hfwd]
    simp_rw [hsplit, Finset.sum_add_distrib]
    rw [hfwd, hbwd, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma gtv_spatial_halved_eq {t s : ℕ} (G : SimpleGraph (Fin s)) [DecidableRel G.Adj]
    {lamg : ℝ} (hlamg : 0 ≤ lamg) (w' : Fin s → Fin s → ℝ)
    (hw'_nonneg : ∀ j j' : Fin s, 0 ≤ w' j j')
    (hw'_symm : ∀ j j' : Fin s, w' j j' = w' j' j)
    (Sigma_s : Matrix (Fin s) (Fin s) ℝ)
    (hSigma_s_diag : ∀ j : Fin s, 0 ≤ Sigma_s j j)
    (hSigma_s_adj : ∀ j j' : Fin s, G.Adj j j' → Sigma_s j j' = (lamg * w' j j' / 2) ^ 2)
    (hSigma_s_nonadj : ∀ j j' : Fin s, ¬G.Adj j j' → j ≠ j' → Sigma_s j j' = 0)
    (θ : Matrix (Fin t) (Fin s) ℝ) :
    (∑ j : Fin s, ∑ j' : Fin s,
      Real.sqrt |Sigma_s j j'| *
        ‖WithLp.toLp 1 (fun i : Fin t ↦ θ i j - Real.sign (Sigma_s j j') * θ i j')‖) =
      lamg * ∑ e : SpatialEdge G,
        w' e.1.1 e.1.2 * ‖WithLp.toLp 1 (spatialDiffCol θ e.1.1 e.1.2)‖ := by
  have hterm (j j' : Fin s) :
      Real.sqrt |Sigma_s j j'| *
        ‖WithLp.toLp 1 (fun i : Fin t ↦ θ i j - Real.sign (Sigma_s j j') * θ i j')‖ =
      (if j < j' ∧ G.Adj j j' then (lamg * w' j j' / 2) * ‖WithLp.toLp 1 (spatialDiffCol θ j j')‖
       else 0) +
      (if j' < j ∧ G.Adj j j' then (lamg * w' j j' / 2) * ‖WithLp.toLp 1 (spatialDiffCol θ j' j)‖
       else 0) := by
    by_cases hjj' : j = j'
    · subst hjj'
      have h0 : Real.sqrt |Sigma_s j j| *
          ‖WithLp.toLp 1 (fun i : Fin t ↦ θ i j - Real.sign (Sigma_s j j) * θ i j)‖ = 0 := by
        rw [PiLp.norm_eq_of_L1, Finset.mul_sum]
        exact Finset.sum_eq_zero fun i _ ↦ by
          simpa [Real.norm_eq_abs] using sqrt_abs_mul_sub_real_sign_self (hSigma_s_diag j) (θ i j)
      simp [h0]
    · by_cases hadj : G.Adj j j'
      · have hsig : Sigma_s j j' = (lamg * w' j j' / 2) ^ 2 := hSigma_s_adj j j' hadj
        have hnn : 0 ≤ lamg * w' j j' / 2 := by have := hw'_nonneg j j'; positivity
        have hsqrt : Real.sqrt |Sigma_s j j'| = lamg * w' j j' / 2 := by
          rw [hsig, abs_of_nonneg (sq_nonneg _), Real.sqrt_sq hnn]
        have hlt : j < j' ∨ j' < j := lt_or_gt_of_ne hjj'
        rcases hnn.eq_or_lt with h0 | hpos
        · rcases hlt with h1 | h1 <;> simp [hsqrt, ← h0, h1, not_lt.mpr h1.le]
        · have hsgn : Real.sign (Sigma_s j j') = 1 := by
            rw [hsig]; exact Real.sign_of_pos (sq_pos_of_pos hpos)
          rcases hlt with h1 | h1
          · simp [hsqrt, hsgn, hadj, h1, not_lt.mpr h1.le, spatialDiffCol_def]
          · have hrev : ‖WithLp.toLp 1 (fun i : Fin t ↦ θ i j - θ i j')‖ =
                ‖WithLp.toLp 1 (spatialDiffCol θ j' j)‖ := by
              simp only [PiLp.norm_eq_of_L1, Real.norm_eq_abs, spatialDiffCol_apply]
              exact Finset.sum_congr rfl fun i _ ↦ abs_sub_comm _ _
            simp [hsqrt, hsgn, hadj, h1, not_lt.mpr h1.le, hrev]
      · simp [hSigma_s_nonadj j j' hadj hjj', hadj]
  simp_rw [hterm, Finset.sum_add_distrib]
  have hbwd :
      (∑ j : Fin s, ∑ j' : Fin s,
        if j' < j ∧ G.Adj j j' then (lamg * w' j j' / 2) * ‖WithLp.toLp 1 (spatialDiffCol θ j' j)‖
        else 0) =
      ∑ j : Fin s, ∑ j' : Fin s,
        if j < j' ∧ G.Adj j j' then (lamg * w' j j' / 2) * ‖WithLp.toLp 1 (spatialDiffCol θ j j')‖
        else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
    simp [G.adj_comm, hw'_symm j' j]
  rw [hbwd]
  have hcombine :
      (∑ j : Fin s, ∑ j' : Fin s,
        if j < j' ∧ G.Adj j j' then (lamg * w' j j' / 2) * ‖WithLp.toLp 1 (spatialDiffCol θ j j')‖
        else 0) +
      (∑ j : Fin s, ∑ j' : Fin s,
        if j < j' ∧ G.Adj j j' then (lamg * w' j j' / 2) * ‖WithLp.toLp 1 (spatialDiffCol θ j j')‖
        else 0) =
      lamg * ∑ p : Fin s × Fin s,
        if p.1 < p.2 ∧ G.Adj p.1 p.2 then
          w' p.1 p.2 * ‖WithLp.toLp 1 (spatialDiffCol θ p.1 p.2)‖ else 0 := by
    rw [Finset.mul_sum, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j' _ ↦ ?_
    dsimp only; split_ifs <;> ring
  rw [hcombine]
  congr 1
  rw [← Finset.sum_filter, Finset.sum_subtype _ (fun _ ↦ Finset.mem_filter_univ _)]

/-- Scaled Kronecker-sum GTV penalty decomposition for general `λ_tv` under halved off-diagonal
block standard deviations `λ_t / 2` and `λ_g w'_{jj'} / 2`. -/
theorem gtvPenalty_eq_ggfl_l1_of_halved_mul {t s : ℕ} (G : SimpleGraph (Fin s)) [DecidableRel G.Adj]
    {lamt lamg : ℝ} (hlamt : 0 ≤ lamt) (hlamg : 0 ≤ lamg)
    (w' : Fin s → Fin s → ℝ) (hw'_nonneg : ∀ j j' : Fin s, 0 ≤ w' j j')
    (hw'_symm : ∀ j j' : Fin s, w' j j' = w' j' j)
    (Sigma_t : Matrix (Fin t) (Fin t) ℝ) (Sigma_s : Matrix (Fin s) (Fin s) ℝ)
    (hSigma_t_diag : ∀ i : Fin t, 0 ≤ Sigma_t i i)
    (hSigma_t_adj : ∀ i i' : Fin t, Int.natAbs ((i : ℤ) - i') = 1 → Sigma_t i i' = (lamt / 2) ^ 2)
    (hSigma_t_far : ∀ i i' : Fin t, 1 < Int.natAbs ((i : ℤ) - i') → Sigma_t i i' = 0)
    (hSigma_s_diag : ∀ j : Fin s, 0 ≤ Sigma_s j j)
    (hSigma_s_adj : ∀ j j' : Fin s, G.Adj j j' → Sigma_s j j' = (lamg * w' j j' / 2) ^ 2)
    (hSigma_s_nonadj : ∀ j j' : Fin s, ¬G.Adj j j' → j ≠ j' → Sigma_s j j' = 0)
    (lamtv : ℝ) (θ : Matrix (Fin t) (Fin s) ℝ) :
    gtvPenalty lamtv (Matrix.kroneckerSum Sigma_s Sigma_t) θ =
      lamtv * (lamt * ∑ i : Fin (t - 1), ‖WithLp.toLp 1 (tempDiffRow θ i)‖ +
        lamg * ∑ e : SpatialEdge G,
          w' e.1.1 e.1.2 * ‖WithLp.toLp 1 (spatialDiffCol θ e.1.1 e.1.2)‖) := by
  rw [gtvPenalty_kroneckerSum_eq lamtv Sigma_s Sigma_t hSigma_t_diag hSigma_s_diag θ,
    gtv_temporal_halved_eq hlamt Sigma_t hSigma_t_diag hSigma_t_adj hSigma_t_far θ,
    gtv_spatial_halved_eq G hlamg w' hw'_nonneg hw'_symm Sigma_s hSigma_s_diag hSigma_s_adj
      hSigma_s_nonadj θ, mul_add]

/-- Exact penalty equivalence between the Kronecker-sum GTV penalty (with `λ_tv = 1` and halved
off-diagonal standard deviations `λ_t / 2` and `λ_g w'_{jj'} / 2`) and the `p = q = 1` GGFL
temporal and spatial penalties. -/
theorem gtvPenalty_eq_ggfl_l1_of_halved {t s : ℕ} (G : SimpleGraph (Fin s)) [DecidableRel G.Adj]
    {lamt lamg : ℝ} (hlamt : 0 ≤ lamt) (hlamg : 0 ≤ lamg)
    (w' : Fin s → Fin s → ℝ) (hw'_nonneg : ∀ j j' : Fin s, 0 ≤ w' j j')
    (hw'_symm : ∀ j j' : Fin s, w' j j' = w' j' j)
    (Sigma_t : Matrix (Fin t) (Fin t) ℝ) (Sigma_s : Matrix (Fin s) (Fin s) ℝ)
    (hSigma_t_diag : ∀ i : Fin t, 0 ≤ Sigma_t i i)
    (hSigma_t_adj : ∀ i i' : Fin t, Int.natAbs ((i : ℤ) - i') = 1 → Sigma_t i i' = (lamt / 2) ^ 2)
    (hSigma_t_far : ∀ i i' : Fin t, 1 < Int.natAbs ((i : ℤ) - i') → Sigma_t i i' = 0)
    (hSigma_s_diag : ∀ j : Fin s, 0 ≤ Sigma_s j j)
    (hSigma_s_adj : ∀ j j' : Fin s, G.Adj j j' → Sigma_s j j' = (lamg * w' j j' / 2) ^ 2)
    (hSigma_s_nonadj : ∀ j j' : Fin s, ¬G.Adj j j' → j ≠ j' → Sigma_s j j' = 0)
    (θ : Matrix (Fin t) (Fin s) ℝ) :
    gtvPenalty 1 (Matrix.kroneckerSum Sigma_s Sigma_t) θ =
      lamt * ∑ i : Fin (t - 1), ‖WithLp.toLp 1 (tempDiffRow θ i)‖ +
        lamg * ∑ e : SpatialEdge G,
          w' e.1.1 e.1.2 * ‖WithLp.toLp 1 (spatialDiffCol θ e.1.1 e.1.2)‖ := by
  simpa using gtvPenalty_eq_ggfl_l1_of_halved_mul G hlamt hlamg w' hw'_nonneg hw'_symm
    Sigma_t Sigma_s hSigma_t_diag hSigma_t_adj hSigma_t_far hSigma_s_diag hSigma_s_adj
    hSigma_s_nonadj 1 θ

/-- PSD counterexample showing the unhalved spatial block `(Σ_s)_{jj'} = (λ_g w_{jj'})^2` in
`GGFL_arxiv.tex` (lines 268–272) doubles the spatial GTV penalty (`4` vs `2`) for `t = s = 2`,
`G = ⊤`, `w ≡ 1`, `λ₁ = λ_t = λ_g = λ_{tv} = 1` (`gtvObj` exceeds `ggflObj` by `2`). -/
theorem exists_gtv_unhalved_spatial_counterexample_fin2 :
    ∃ (Sigma_t Sigma_s θ : Matrix (Fin 2) (Fin 2) ℝ),
      Sigma_t.PosSemidef ∧ Sigma_s.PosSemidef ∧ (Sigma_s.kroneckerSum Sigma_t).PosSemidef ∧
      (∀ i i' : Fin 2, Int.natAbs ((i : ℤ) - i') = 1 → Sigma_t i i' = (1 / 2 : ℝ) ^ 2) ∧
      (∀ j j' : Fin 2, (⊤ : SimpleGraph (Fin 2)).Adj j j' → Sigma_s j j' = (1 * 1 : ℝ) ^ 2) ∧
      gtvPenalty 1 (Sigma_s.kroneckerSum Sigma_t) θ = 4 ∧
      ∀ (X : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (y : EuclideanSpace ℝ (Fin 2)),
        gtvObj X y 1 1 (Sigma_s.kroneckerSum Sigma_t) θ ≠
          ggflObj 1 1 (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ 1) X y 1 1 1 θ := by
  let St : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 1 else 1 / 4
  let Ss : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
  let θ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  have hT : St.PosSemidef := Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨by ext i j; simp [St, eq_comm], fun x ↦ by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, St, Matrix.of_apply,
        ↓reduceIte, Fin.zero_ne_one, Fin.zero_ne_one.symm]
      nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0), sq_nonneg (x 1)]⟩
  have hS : Ss.PosSemidef := Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨by ext _ _; simp [Ss], fun x ↦ by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Ss, Matrix.of_apply]
      nlinarith [sq_nonneg (x 0 + x 1)]⟩
  have hK : (Ss.kroneckerSum St).PosSemidef := Matrix.kroneckerSum_def Ss St ▸
    (hS.kronecker Matrix.PosSemidef.one).add (Matrix.PosSemidef.one.kronecker hT)
  have hpen : gtvPenalty 1 (Ss.kroneckerSum St) θ = 4 := by
    rw [gtvPenalty_kroneckerSum_eq 1 Ss St (fun i ↦ by simp [St]) (fun j ↦ by simp [Ss]) θ]
    have ht0 : ∀ i i' : Fin 2, ‖WithLp.toLp 1 fun j : Fin 2 ↦
        θ i j - Real.sign (St i i') * θ i' j‖ = 0 := fun i i' ↦ by
      fin_cases i <;> fin_cases i' <;>
        simp [St, θ, PiLp.norm_eq_of_L1, Real.sign_of_pos (by norm_num : (0 : ℝ) < 4)]
    simp_rw [ht0]
    simp only [mul_zero, Finset.sum_const_zero, one_mul, zero_add, Fin.sum_univ_two,
      PiLp.norm_eq_of_L1, Real.norm_eq_abs, Ss, θ, Matrix.of_apply, Real.sign_one,
      ↓reduceIte, Fin.zero_ne_one.symm]
    norm_num
  refine ⟨St, Ss, θ, hT, hS, hK, fun i i' h ↦ ?_, fun _ _ _ ↦ by norm_num [Ss], hpen, ?_⟩
  · have hne : i ≠ i' := fun e ↦ by subst e; simp at h
    simp only [St, Matrix.of_apply, hne, ↓reduceIte]; norm_num
  · intro X y heq
    have hsp : ∑ e : SpatialEdge (⊤ : SimpleGraph (Fin 2)),
        (1 : ℝ) * ‖WithLp.toLp 1 (spatialDiffCol θ e.1.1 e.1.2)‖ = 2 := by
      rw [Fintype.sum_eq_single ⟨(0, 1), Fin.zero_lt_one, zero_ne_one⟩]
      · simp only [PiLp.norm_eq_of_L1, Real.norm_eq_abs, Fin.sum_univ_two, spatialDiffCol_apply,
          θ, Matrix.of_apply, ↓reduceIte]; norm_num
      · rintro ⟨⟨a, b⟩, hab, _⟩ hne
        exact absurd (Subtype.ext (by
          fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab (by simp)))
          hne
    rw [gtvObj_def, ggflObj_def, hpen, hsp] at heq
    have htemp : ∑ i : Fin (2 - 1), ‖WithLp.toLp 1 (tempDiffRow θ i)‖ = 0 := by
      simp [tempDiffRow_apply, θ, PiLp.norm_eq_of_L1]
    have hl1 : ∑ i : Fin 2, ∑ j : Fin 2, |θ i j| = 2 := by
      simp only [Fin.sum_univ_two, θ, Matrix.of_apply, ↓reduceIte, Fin.zero_ne_one.symm]; norm_num
    rw [htemp, hl1] at heq
    linarith

/-! ### 4. Non-Vacuity Benchmark Witness -/

/-- Four standard `2 × 2` matrix basis predictors `E_{00}, E_{01}, E_{10}, E_{11}`. -/
def fin2BasisPredictors (k : Fin 4) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i.1 * 2 + j.1 = k.1 then 1 else 0

/-- Definitional expansion of `fin2BasisPredictors`. -/
theorem fin2BasisPredictors_def (k : Fin 4) :
    fin2BasisPredictors k = Matrix.of fun i j ↦ if i.1 * 2 + j.1 = k.1 then 1 else 0 := rfl

/-- Entrywise evaluation of `fin2BasisPredictors`. -/
@[simp, grind =]
theorem fin2BasisPredictors_apply (k : Fin 4) (i j : Fin 2) :
    fin2BasisPredictors k i j = if i.1 * 2 + j.1 = k.1 then 1 else 0 := rfl

/-- The prediction operator of the four standard `2 × 2` matrix basis vectors is injective. -/
theorem injective_predOp_fin2BasisPredictors :
    Function.Injective (predOp fin2BasisPredictors) := by
  rw [injective_predOp_iff_forall_ne_zero]
  intro θ hθ
  by_contra hle
  have hzero : predOp fin2BasisPredictors θ = 0 :=
    norm_eq_zero.mp (le_antisymm (not_lt.mp hle) (norm_nonneg _))
  apply hθ; ext i j
  have hk := congr_arg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v ⟨i.1 * 2 + j.1, by omega⟩) hzero
  rw [predOp_apply, PiLp.zero_apply, Matrix.frobenius_real_inner_eq_sum_mul] at hk
  fin_cases i <;> fin_cases j <;> simpa [fin2BasisPredictors, Fin.sum_univ_two] using hk

/-- Non-vacuity benchmark witness: for `t = 2, s = 2, m = 2, n = 4`, the complete graph `⊤` on
`Fin 2`, unit weights, `λ₁ = λ₂ = λ_t = λ_g = 1`, `p = q = 2`, and the four standard `2 × 2`
matrix basis predictors, `predOp` is injective and `multiGgflObj` admits a unique global
minimizer for any task responses `y`. -/
theorem exists_nondegenerate_ggfl_minimizer_fin2 (y : Fin 2 → EuclideanSpace ℝ (Fin 4)) :
    Function.Injective (predOp fin2BasisPredictors) ∧
      ∃! Θ₀ : MultiTensor 2 2 2,
        IsMinOn (multiGgflObj 2 2 (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ 1)
          fin2BasisPredictors y 1 1 1 1) Set.univ Θ₀ :=
  ⟨injective_predOp_fin2BasisPredictors, existsUnique_isMinOn_multiGgflObj 2 2
    (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ 1) fin2BasisPredictors
    injective_predOp_fin2BasisPredictors y zero_le_one zero_le_one zero_le_one zero_le_one
    fun _ ↦ zero_le_one⟩

end Papers.arxiv_2602_14480
