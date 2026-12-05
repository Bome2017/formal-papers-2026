module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Della Pia, Lucia Russo, Ioannis
   Kevrekidis, Constantinos Siettos, "Autoencoders vs. Numerical Analysis--Informed Manifold
   Learning for Navier--Stokes Flows", arXiv:2609.24332 (v1), https://arxiv.org/abs/2609.24332v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Basic
public import Mathlib.Geometry.Manifold.Instances.Real

import PaperLib.Analysis.Convex.HessianTaylor

/-!
# Pointwise Consistency of the Convex $K$-Nearest-Neighbor Pre-Image Map

Formalization of the convex $K$-nearest-neighbor ($K$-NN) pre-image (lifting/decoding) operator
on Euclidean spaces and its pointwise consistency and second-order error asymptotics on
$d$-dimensional $C^2$ embedded submanifolds of $\mathbb{R}^N$, proved under standard Lean axioms.

Given latent coordinates $\mathbf{y} \in \mathbb{R}^d$, $K$ latent neighbors
$\mathbf{y}_1, \dots, \mathbf{y}_K \in \mathbb{R}^d$ corresponding to high-dimensional manifold
snapshots $\mathbf{x}_1, \dots, \mathbf{x}_K \in \mathcal{M} \subseteq \mathbb{R}^N$ under a local
$C^2$ coordinate chart $\Phi : \mathcal{W} \to \mathcal{U}$, and convex weights
$b_1, \dots, b_K \ge 0$ summing to $1$, the convex $K$-NN pre-image approximation
$\Gamma_M(\mathbf{y}) = \sum_{j=1}^K b_j \mathbf{x}_j$ preserves linear invariants, admits global
minimizers for the simplex-constrained local least-squares objective when $K \ge 1$, and satisfies
the quantitative error estimate
$$
  \|\Gamma_M(\mathbf{y}) - \Gamma(\mathbf{y})\|_2 \le C_{\mathbf{y}} \bigl(q_M(\mathbf{y}) +
    h_M(\mathbf{y})^2\bigr),
$$
pointwise convergence $\Gamma_M(\mathbf{y}) \to \Gamma(\mathbf{y})$ as $h_M(\mathbf{y}) \to 0$,
and second-order convergence $\|\Gamma_M(\mathbf{y}) - \Gamma(\mathbf{y})\|_2 =
\mathcal{O}(h_M(\mathbf{y})^2)$ whenever the latent local linear reconstruction residual satisfies
$q_M(\mathbf{y}) = \mathcal{O}(h_M(\mathbf{y})^2)$.

This module develops the intrinsic manifold formulation (`ChartedSpace` + `IsManifold` +
`Manifold.IsSmoothEmbedding`). The ambient slice-chart bridge (`Manifold.IsEmbeddedSubmanifold` +
`TauCeti.IsSliceChart`) and the curved elliptic-paraboloid sharpness witness in $\mathbb{R}^3$
live in `PreimageSliceChart.lean`.

## Main declarations

* **Convex $K$-NN pre-image operator, simplex least-squares attainment, and latent residuals**:
  `Papers.arxiv_2609_24332.knnConvexPreimage`,
  `Papers.arxiv_2609_24332.knnConvexPreimage_def`,
  `Papers.arxiv_2609_24332.knnConvexPreimage_apply`,
  `Papers.arxiv_2609_24332.map_knnConvexPreimage`,
  `Papers.arxiv_2609_24332.map_knnConvexPreimage_of_sum_eq_one`,
  `Papers.arxiv_2609_24332.knnConvexPreimage_const_of_sum_eq_one`,
  `Papers.arxiv_2609_24332.IsSimplexWeights`,
  `Papers.arxiv_2609_24332.isSimplexWeights_def`,
  `Papers.arxiv_2609_24332.isSimplexWeights_iff`,
  `Papers.arxiv_2609_24332.pos_of_isSimplexWeights`,
  `Papers.arxiv_2609_24332.isCompact_setOf_isSimplexWeights`,
  `Papers.arxiv_2609_24332.convex_setOf_isSimplexWeights`,
  `Papers.arxiv_2609_24332.nonempty_setOf_isSimplexWeights`,
  `Papers.arxiv_2609_24332.knnLocalLeastSquaresObj`,
  `Papers.arxiv_2609_24332.exists_isMinOn_knnLocalLeastSquaresObj`,
  `Papers.arxiv_2609_24332.knnLatentResidual`,
  `Papers.arxiv_2609_24332.knnLatentMeshSize`,
  `Papers.arxiv_2609_24332.norm_sub_le_knnLatentMeshSize`,
  `Papers.arxiv_2609_24332.knnLatentMeshSize_le_iff`,
  `Papers.arxiv_2609_24332.knnLatentMeshSize_nonneg`,
  `Papers.arxiv_2609_24332.knnLatentResidual_le_knnLatentMeshSize`.
* **Inverse chart parametrization and pointwise consistency (intrinsic manifold form)**:
  `Papers.arxiv_2609_24332.chartInverseParam`,
  `Papers.arxiv_2609_24332.chartInverseParam_def`,
  `Papers.arxiv_2609_24332.chartInverseParam_chart`,
  `Papers.arxiv_2609_24332.contDiffOn_chartInverseParam`,
  `Papers.arxiv_2609_24332.exists_knnConvexPreimage_sub_chartInverseParam_le`,
  `Papers.arxiv_2609_24332.tendsto_knnConvexPreimage_chartInverseParam`,
  `Papers.arxiv_2609_24332.isBigO_knnConvexPreimage_sub_chartInverseParam`,
  `Papers.arxiv_2609_24332.isBigO_norm_knnConvexPreimage_sub_chartInverseParam`,
  `Papers.arxiv_2609_24332.knn_preimage_consistency`.

## Source correspondence

* `paper.tex` (`arXiv:2609.24332v1`):
  - `\label{sec:kNN}` (Section 2.5, convex $K$-NN pre-image operator, simplex local least-squares
    formulation, and linear-invariant conservation remark):
    `Papers.arxiv_2609_24332.knnConvexPreimage`,
    `Papers.arxiv_2609_24332.IsSimplexWeights`,
    `Papers.arxiv_2609_24332.knnLocalLeastSquaresObj`,
    `Papers.arxiv_2609_24332.exists_isMinOn_knnLocalLeastSquaresObj`,
    `Papers.arxiv_2609_24332.map_knnConvexPreimage_of_sum_eq_one`.
  - `\label{prop:knn_preimage_consistency}` (Proposition 2.1, pointwise consistency and second-order
    error asymptotics):
    `Papers.arxiv_2609_24332.knnLatentResidual`,
    `Papers.arxiv_2609_24332.knnLatentMeshSize`,
    `Papers.arxiv_2609_24332.knnLatentResidual_le_knnLatentMeshSize`,
    `Papers.arxiv_2609_24332.chartInverseParam`,
    `Papers.arxiv_2609_24332.contDiffOn_chartInverseParam`,
    `Papers.arxiv_2609_24332.exists_knnConvexPreimage_sub_chartInverseParam_le`,
    `Papers.arxiv_2609_24332.tendsto_knnConvexPreimage_chartInverseParam`,
    `Papers.arxiv_2609_24332.isBigO_knnConvexPreimage_sub_chartInverseParam`,
    `Papers.arxiv_2609_24332.isBigO_norm_knnConvexPreimage_sub_chartInverseParam`,
    `Papers.arxiv_2609_24332.knn_preimage_consistency`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Asymptotics Filter Function Metric Set Topology
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2609_24332

/-! ### 1. Convex $K$-NN pre-image operator, simplex weights, and latent residuals -/

section PreimageOperators

/-- The convex $K$-nearest-neighbor pre-image (lifting) operator reconstructing a vector in
`EuclideanSpace ℝ (Fin N)` as a weighted combination of `K` neighboring snapshots `xNbr`. -/
def knnConvexPreimage {N K : ℕ} (b : Fin K → ℝ)
    (xNbr : Fin K → EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  ∑ j : Fin K, b j • xNbr j

/-- Definitional unfolding of `Papers.arxiv_2609_24332.knnConvexPreimage`. -/
theorem knnConvexPreimage_def {N K : ℕ} (b : Fin K → ℝ)
    (xNbr : Fin K → EuclideanSpace ℝ (Fin N)) :
    knnConvexPreimage b xNbr = ∑ j : Fin K, b j • xNbr j := by
  rw [knnConvexPreimage]

/-- Coordinatewise evaluation of `Papers.arxiv_2609_24332.knnConvexPreimage`. -/
@[simp, grind =]
theorem knnConvexPreimage_apply {N K : ℕ} (b : Fin K → ℝ)
    (xNbr : Fin K → EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    knnConvexPreimage b xNbr i = ∑ j : Fin K, b j * xNbr j i := by
  rw [knnConvexPreimage_def, WithLp.ofLp_sum, Finset.sum_apply]
  rfl

@[simp, grind =]
theorem knnConvexPreimage_zero_left {N K : ℕ}
    (xNbr : Fin K → EuclideanSpace ℝ (Fin N)) :
    knnConvexPreimage (0 : Fin K → ℝ) xNbr = 0 := by
  simp [knnConvexPreimage_def]

@[simp, grind =]
theorem knnConvexPreimage_zero_right {N K : ℕ} (b : Fin K → ℝ) :
    knnConvexPreimage b (0 : Fin K → EuclideanSpace ℝ (Fin N)) = 0 := by
  simp [knnConvexPreimage_def]

/-- Every `ℝ`-linear functional or operator commutes with `knnConvexPreimage`. -/
theorem map_knnConvexPreimage {N K : ℕ} {F : Type*} [AddCommMonoid F] [Module ℝ F]
    (L : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] F) (b : Fin K → ℝ)
    (xNbr : Fin K → EuclideanSpace ℝ (Fin N)) :
    L (knnConvexPreimage b xNbr) = ∑ j : Fin K, b j • L (xNbr j) := by
  rw [knnConvexPreimage_def, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ L.map_smul (b j) (xNbr j)

/-- Conservation of linear invariants under affine/convex $K$-NN lifting: if `∑ j, b j = 1` and all
neighboring snapshots `xNbr j` share the same value `c` under a linear map `L` (such as discretized
total mass), then `knnConvexPreimage b xNbr` also has `L`-value `c`. -/
theorem map_knnConvexPreimage_of_sum_eq_one {N K : ℕ} {F : Type*} [AddCommMonoid F] [Module ℝ F]
    (L : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] F) {b : Fin K → ℝ} (hb : ∑ j : Fin K, b j = 1)
    {xNbr : Fin K → EuclideanSpace ℝ (Fin N)} {c : F} (hL : ∀ j : Fin K, L (xNbr j) = c) :
    L (knnConvexPreimage b xNbr) = c := by
  rw [map_knnConvexPreimage]
  simp_rw [hL, ← Finset.sum_smul, hb, one_smul]

/-- Reconstructing a constant snapshot family with unit-sum weights returns that snapshot. -/
theorem knnConvexPreimage_const_of_sum_eq_one {N K : ℕ} {b : Fin K → ℝ}
    (hb : ∑ j : Fin K, b j = 1) (x : EuclideanSpace ℝ (Fin N)) :
    knnConvexPreimage b (fun _ ↦ x) = x :=
  map_knnConvexPreimage_of_sum_eq_one LinearMap.id hb fun _ ↦ rfl

/-- Predicate stating that `b : Fin K → ℝ` lies in the probability simplex: all entries are
nonnegative and sum to `1`. -/
def IsSimplexWeights {K : ℕ} (b : Fin K → ℝ) : Prop :=
  (∀ j : Fin K, 0 ≤ b j) ∧ ∑ j : Fin K, b j = 1

/-- Definitional unfolding of `Papers.arxiv_2609_24332.IsSimplexWeights`. -/
theorem isSimplexWeights_def {K : ℕ} (b : Fin K → ℝ) :
    IsSimplexWeights b ↔ (∀ j : Fin K, 0 ≤ b j) ∧ ∑ j : Fin K, b j = 1 := by
  rw [IsSimplexWeights]

@[simp, grind =]
theorem isSimplexWeights_iff {K : ℕ} {b : Fin K → ℝ} :
    IsSimplexWeights b ↔ (∀ j : Fin K, 0 ≤ b j) ∧ ∑ j : Fin K, b j = 1 := by
  rw [IsSimplexWeights]

/-- Every coordinate of a simplex weight vector is nonnegative. -/
theorem IsSimplexWeights.nonneg {K : ℕ} {b : Fin K → ℝ} (hb : IsSimplexWeights b) (j : Fin K) :
    0 ≤ b j :=
  hb.1 j

/-- The coordinates of a simplex weight vector sum to `1`. -/
theorem IsSimplexWeights.sum_eq_one {K : ℕ} {b : Fin K → ℝ} (hb : IsSimplexWeights b) :
    ∑ j : Fin K, b j = 1 :=
  hb.2

/-- Every coordinate of a simplex weight vector is at most `1`. -/
theorem IsSimplexWeights.le_one {K : ℕ} {b : Fin K → ℝ} (hb : IsSimplexWeights b) (j : Fin K) :
    b j ≤ 1 := by
  rw [← hb.2]
  exact Finset.single_le_sum (fun i _ ↦ hb.1 i) (Finset.mem_univ j)

/-- Existence of simplex weights forces `0 < K` (a sum over `Fin 0` cannot equal `1`). -/
theorem pos_of_isSimplexWeights {K : ℕ} {b : Fin K → ℝ} (hb : IsSimplexWeights b) :
    0 < K := by
  refine Nat.pos_of_ne_zero fun hK ↦ ?_
  subst hK
  exact zero_ne_one hb.2

/-- The set of simplex weight vectors `{b : Fin K → ℝ | IsSimplexWeights b}` is compact. -/
theorem isCompact_setOf_isSimplexWeights (K : ℕ) :
    IsCompact {b : Fin K → ℝ | IsSimplexWeights b} := by
  have hclosed : IsClosed {b : Fin K → ℝ | IsSimplexWeights b} := by
    have heq : {b : Fin K → ℝ | IsSimplexWeights b} =
        (⋂ j : Fin K, {b : Fin K → ℝ | 0 ≤ b j}) ∩ {b : Fin K → ℝ | ∑ j : Fin K, b j = 1} := by
      ext b
      simp only [Set.mem_ofPred_eq, isSimplexWeights_iff, mem_inter_iff, mem_iInter]
    rw [heq]
    exact (isClosed_iInter fun j ↦ isClosed_le continuous_const (continuous_apply j)).inter
      (isClosed_eq (by fun_prop) continuous_const)
  refine IsCompact.of_isClosed_subset (isCompact_Icc (a := (0 : Fin K → ℝ)) (b := 1)) hclosed
    fun b hb ↦ ⟨fun j ↦ hb.nonneg j, fun j ↦ hb.le_one j⟩

/-- The set of simplex weight vectors `{b : Fin K → ℝ | IsSimplexWeights b}` is convex. -/
theorem convex_setOf_isSimplexWeights (K : ℕ) :
    Convex ℝ {b : Fin K → ℝ | IsSimplexWeights b} := by
  intro b₁ hb₁ b₂ hb₂ u v hu hv huv
  refine ⟨fun j ↦ add_nonneg (mul_nonneg hu (hb₁.1 j)) (mul_nonneg hv (hb₂.1 j)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hb₁.2, hb₂.2, mul_one, huv]

/-- When `K ≠ 0`, the simplex `{b : Fin K → ℝ | IsSimplexWeights b}` is nonempty. -/
theorem nonempty_setOf_isSimplexWeights (K : ℕ) [NeZero K] :
    ({b : Fin K → ℝ | IsSimplexWeights b}).Nonempty := by
  refine ⟨Pi.single (0 : Fin K) 1, fun j ↦ ?_, by simp⟩
  by_cases hj : j = 0
  · subst hj; simp
  · simp [hj]

/-- Squared Euclidean residual objective `‖y - ∑ j, b j • yNbr j‖ ^ 2` for the simplex-constrained
local least-squares weight selection problem in latent space `EuclideanSpace ℝ (Fin d)`. -/
def knnLocalLeastSquaresObj {d K : ℕ} (y : EuclideanSpace ℝ (Fin d))
    (yNbr : Fin K → EuclideanSpace ℝ (Fin d)) (b : Fin K → ℝ) : ℝ :=
  ‖y - ∑ j : Fin K, b j • yNbr j‖ ^ 2

/-- Definitional unfolding of `Papers.arxiv_2609_24332.knnLocalLeastSquaresObj`. -/
theorem knnLocalLeastSquaresObj_def {d K : ℕ} (y : EuclideanSpace ℝ (Fin d))
    (yNbr : Fin K → EuclideanSpace ℝ (Fin d)) (b : Fin K → ℝ) :
    knnLocalLeastSquaresObj y yNbr b = ‖y - ∑ j : Fin K, b j • yNbr j‖ ^ 2 := by
  rw [knnLocalLeastSquaresObj]

/-- Nonnegativity of `Papers.arxiv_2609_24332.knnLocalLeastSquaresObj`. -/
theorem knnLocalLeastSquaresObj_nonneg {d K : ℕ} (y : EuclideanSpace ℝ (Fin d))
    (yNbr : Fin K → EuclideanSpace ℝ (Fin d)) (b : Fin K → ℝ) :
    0 ≤ knnLocalLeastSquaresObj y yNbr b :=
  sq_nonneg _

/-- For `K ≥ 1` (`[NeZero K]`), the simplex-constrained local least-squares problem attains a
global minimum on `{b : Fin K → ℝ | IsSimplexWeights b}`. -/
theorem exists_isMinOn_knnLocalLeastSquaresObj {d K : ℕ} [NeZero K]
    (y : EuclideanSpace ℝ (Fin d)) (yNbr : Fin K → EuclideanSpace ℝ (Fin d)) :
    ∃ b : Fin K → ℝ, IsSimplexWeights b ∧
      IsMinOn (knnLocalLeastSquaresObj y yNbr) {b' : Fin K → ℝ | IsSimplexWeights b'} b := by
  have hcont : Continuous (knnLocalLeastSquaresObj y yNbr) := by
    rw [show knnLocalLeastSquaresObj y yNbr = fun b ↦ ‖y - ∑ j : Fin K, b j • yNbr j‖ ^ 2 from rfl]
    fun_prop
  obtain ⟨b, hb, hmin⟩ := (isCompact_setOf_isSimplexWeights K).exists_isMinOn
    (nonempty_setOf_isSimplexWeights K) hcont.continuousOn
  exact ⟨b, hb, hmin⟩

/-- The latent convex-combination residual `‖y - ∑ j, b j • yNbr j‖` measuring how accurately the
weights `b` reconstruct the query point `y` from its `K` latent neighbors `yNbr`. -/
def knnLatentResidual {d K : ℕ} (y : EuclideanSpace ℝ (Fin d)) (b : Fin K → ℝ)
    (yNbr : Fin K → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖y - ∑ j : Fin K, b j • yNbr j‖

/-- Definitional unfolding of `Papers.arxiv_2609_24332.knnLatentResidual`. -/
theorem knnLatentResidual_def {d K : ℕ} (y : EuclideanSpace ℝ (Fin d)) (b : Fin K → ℝ)
    (yNbr : Fin K → EuclideanSpace ℝ (Fin d)) :
    knnLatentResidual y b yNbr = ‖y - ∑ j : Fin K, b j • yNbr j‖ := by
  rw [knnLatentResidual]

/-- Nonnegativity of `Papers.arxiv_2609_24332.knnLatentResidual`. -/
theorem knnLatentResidual_nonneg {d K : ℕ} (y : EuclideanSpace ℝ (Fin d)) (b : Fin K → ℝ)
    (yNbr : Fin K → EuclideanSpace ℝ (Fin d)) :
    0 ≤ knnLatentResidual y b yNbr :=
  norm_nonneg _

@[simp, grind =]
theorem knnLatentResidual_eq_zero_iff {d K : ℕ} {y : EuclideanSpace ℝ (Fin d)} {b : Fin K → ℝ}
    {yNbr : Fin K → EuclideanSpace ℝ (Fin d)} :
    knnLatentResidual y b yNbr = 0 ↔ ∑ j : Fin K, b j • yNbr j = y := by
  rw [knnLatentResidual_def, norm_sub_eq_zero_iff, eq_comm]

/-- `knnLocalLeastSquaresObj` is the square of `knnLatentResidual`. -/
theorem knnLocalLeastSquaresObj_eq_knnLatentResidual_sq {d K : ℕ} (y : EuclideanSpace ℝ (Fin d))
    (yNbr : Fin K → EuclideanSpace ℝ (Fin d)) (b : Fin K → ℝ) :
    knnLocalLeastSquaresObj y yNbr b = knnLatentResidual y b yNbr ^ 2 := by
  rw [knnLocalLeastSquaresObj_def, knnLatentResidual_def]

/-- The local latent neighbor radius (mesh size) `max_{1 ≤ j ≤ K} ‖yNbr j - y‖` around `y`. -/
def knnLatentMeshSize {d K : ℕ} [NeZero K] (y : EuclideanSpace ℝ (Fin d))
    (yNbr : Fin K → EuclideanSpace ℝ (Fin d)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j : Fin K ↦ ‖yNbr j - y‖)

/-- Definitional unfolding of `Papers.arxiv_2609_24332.knnLatentMeshSize`. -/
theorem knnLatentMeshSize_def {d K : ℕ} [NeZero K] (y : EuclideanSpace ℝ (Fin d))
    (yNbr : Fin K → EuclideanSpace ℝ (Fin d)) :
    knnLatentMeshSize y yNbr =
      Finset.univ.sup' Finset.univ_nonempty (fun j : Fin K ↦ ‖yNbr j - y‖) := by
  rw [knnLatentMeshSize]

/-- Every neighbor distance `‖yNbr j - y‖` is bounded above by `knnLatentMeshSize y yNbr`. -/
theorem norm_sub_le_knnLatentMeshSize {d K : ℕ} [NeZero K] (y : EuclideanSpace ℝ (Fin d))
    (yNbr : Fin K → EuclideanSpace ℝ (Fin d)) (j : Fin K) :
    ‖yNbr j - y‖ ≤ knnLatentMeshSize y yNbr :=
  Finset.le_sup' (fun i : Fin K ↦ ‖yNbr i - y‖) (Finset.mem_univ j)

@[simp, grind =]
theorem knnLatentMeshSize_le_iff {d K : ℕ} [NeZero K] {y : EuclideanSpace ℝ (Fin d)}
    {yNbr : Fin K → EuclideanSpace ℝ (Fin d)} {r : ℝ} :
    knnLatentMeshSize y yNbr ≤ r ↔ ∀ j : Fin K, ‖yNbr j - y‖ ≤ r := by
  rw [knnLatentMeshSize_def, Finset.sup'_le_iff]
  simp

theorem knnLatentMeshSize_lt_iff {d K : ℕ} [NeZero K] {y : EuclideanSpace ℝ (Fin d)}
    {yNbr : Fin K → EuclideanSpace ℝ (Fin d)} {r : ℝ} :
    knnLatentMeshSize y yNbr < r ↔ ∀ j : Fin K, ‖yNbr j - y‖ < r := by
  rw [knnLatentMeshSize_def, Finset.sup'_lt_iff]
  simp

/-- Nonnegativity of `Papers.arxiv_2609_24332.knnLatentMeshSize`. -/
theorem knnLatentMeshSize_nonneg {d K : ℕ} [NeZero K] (y : EuclideanSpace ℝ (Fin d))
    (yNbr : Fin K → EuclideanSpace ℝ (Fin d)) :
    0 ≤ knnLatentMeshSize y yNbr :=
  (norm_nonneg (yNbr 0 - y)).trans (norm_sub_le_knnLatentMeshSize y yNbr 0)

/-- For any simplex weight vector `b`, the latent convex-combination residual is bounded above by
the latent neighbor mesh size: `knnLatentResidual y b yNbr ≤ knnLatentMeshSize y yNbr`. -/
theorem knnLatentResidual_le_knnLatentMeshSize {d K : ℕ} [NeZero K]
    (y : EuclideanSpace ℝ (Fin d)) {b : Fin K → ℝ} (hb : IsSimplexWeights b)
    (yNbr : Fin K → EuclideanSpace ℝ (Fin d)) :
    knnLatentResidual y b yNbr ≤ knnLatentMeshSize y yNbr := by
  have hdecomp : y - ∑ j : Fin K, b j • yNbr j = ∑ j : Fin K, b j • (y - yNbr j) := by
    simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hb.2, one_smul]
  rw [knnLatentResidual_def, hdecomp]
  calc ‖∑ j : Fin K, b j • (y - yNbr j)‖
      ≤ ∑ j : Fin K, ‖b j • (y - yNbr j)‖ := norm_sum_le _ _
    _ = ∑ j : Fin K, b j * ‖yNbr j - y‖ := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [norm_smul, Real.norm_of_nonneg (hb.1 j), norm_sub_rev]
    _ ≤ ∑ j : Fin K, b j * knnLatentMeshSize y yNbr :=
        Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (norm_sub_le_knnLatentMeshSize y yNbr j) (hb.1 j)
    _ = (∑ j : Fin K, b j) * knnLatentMeshSize y yNbr := (Finset.sum_mul _ _ _).symm
    _ = knnLatentMeshSize y yNbr := by rw [hb.2, one_mul]

end PreimageOperators

/-! ### 2. Inverse chart parametrization and pointwise consistency (intrinsic manifold form) -/

section IntrinsicManifoldConsistency

/-- The ambient inverse chart parametrization `z ↦ (Φ.symm z : EuclideanSpace ℝ (Fin N))` sending
latent coordinates in `Φ.target ⊆ ℝ^d` back to the embedded submanifold `M ⊆ ℝ^N`. -/
def chartInverseParam {N d : ℕ} {M : Set (EuclideanSpace ℝ (Fin N))}
    (Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin d)))
    (z : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin N) :=
  (Φ.symm z : EuclideanSpace ℝ (Fin N))

/-- Definitional unfolding of `Papers.arxiv_2609_24332.chartInverseParam`. -/
theorem chartInverseParam_def {N d : ℕ} {M : Set (EuclideanSpace ℝ (Fin N))}
    (Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin d)))
    (z : EuclideanSpace ℝ (Fin d)) :
    chartInverseParam Φ z = (Φ.symm z : EuclideanSpace ℝ (Fin N)) := by
  rw [chartInverseParam]

/-- Every value of `chartInverseParam Φ` lies in the manifold subset `M`. -/
@[simp]
theorem chartInverseParam_mem {N d : ℕ} {M : Set (EuclideanSpace ℝ (Fin N))}
    (Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin d)))
    (z : EuclideanSpace ℝ (Fin d)) :
    chartInverseParam Φ z ∈ M :=
  (Φ.symm z).2

/-- On `Φ.source`, `chartInverseParam Φ` is a left inverse to `Φ` into the ambient Euclidean space:
`chartInverseParam Φ (Φ x) = x`. -/
theorem chartInverseParam_chart {N d : ℕ} {M : Set (EuclideanSpace ℝ (Fin N))}
    (Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin d))) {x : M} (hx : x ∈ Φ.source) :
    chartInverseParam Φ (Φ x) = (x : EuclideanSpace ℝ (Fin N)) :=
  congrArg Subtype.val (Φ.left_inv hx)

/-- If `M ⊆ ℝ^N` is a `C^r` smoothly embedded `d`-dimensional manifold and `Φ` belongs to its `C^r`
maximal atlas, then the inverse chart parametrization `chartInverseParam Φ` is `C^r` on the open
chart target `Φ.target`. -/
theorem contDiffOn_chartInverseParam {N d : ℕ} {r : ℕ∞ω} {M : Set (EuclideanSpace ℝ (Fin N))}
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    (hM : Manifold.IsSmoothEmbedding (𝓡 d) (𝓡 N) r (Subtype.val : M → EuclideanSpace ℝ (Fin N)))
    {Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin d))}
    (hΦ : Φ ∈ IsManifold.maximalAtlas (𝓡 d) r M) :
    ContDiffOn ℝ r (chartInverseParam Φ) Φ.target :=
  contMDiffOn_iff_contDiffOn.mp
    (hM.contMDiff.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas hΦ))

/-- Quantitative error estimate for convex $K$-NN pre-image reconstruction on a $d$-dimensional
$C^2$ embedded manifold `M ⊆ ℝ^N`: when the latent neighbor mesh size tends to `0`, there exist
`C > 0` and `M₀ : ℕ` such that for all `m ≥ M₀`, the reconstruction error is bounded by
`C * (knnLatentResidual y (b m) (yNbr m) + knnLatentMeshSize y (yNbr m) ^ 2)`. -/
theorem exists_knnConvexPreimage_sub_chartInverseParam_le {N d K : ℕ} [NeZero K]
    {M : Set (EuclideanSpace ℝ (Fin N))}
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    (hM : Manifold.IsSmoothEmbedding (𝓡 d) (𝓡 N) 2 (Subtype.val : M → EuclideanSpace ℝ (Fin N)))
    {Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin d))}
    (hΦ : Φ ∈ IsManifold.maximalAtlas (𝓡 d) 2 M)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ Φ.target)
    {xNbr : ℕ → Fin K → M} (hx : ∀ m j, xNbr m j ∈ Φ.source)
    {yNbr : ℕ → Fin K → EuclideanSpace ℝ (Fin d)} (hyNbr : ∀ m j, yNbr m j = Φ (xNbr m j))
    {b : ℕ → Fin K → ℝ} (hb : ∀ m, IsSimplexWeights (b m))
    (hh : Tendsto (fun m ↦ knnLatentMeshSize y (yNbr m)) atTop (𝓝 0)) :
    ∃ C > 0, ∃ M₀ : ℕ, ∀ m ≥ M₀,
      ‖knnConvexPreimage (b m) (fun j ↦ (xNbr m j : EuclideanSpace ℝ (Fin N))) -
          chartInverseParam Φ y‖ ≤
        C * (knnLatentResidual y (b m) (yNbr m) + knnLatentMeshSize y (yNbr m) ^ 2) := by
  let Γ := chartInverseParam Φ
  have hΓ : ContDiffOn ℝ 2 Γ Φ.target := contDiffOn_chartInverseParam hM hΦ
  obtain ⟨ρ, hρ, hball⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp (Φ.open_target.mem_nhds hy)
  have hcont2 : ContinuousOn (fun z ↦ ‖fderiv ℝ (fderiv ℝ Γ) z‖) (closedBall y ρ) := fun z hz ↦ by
    have hΓz : ContDiffAt ℝ 2 Γ z := hΓ.contDiffAt (Φ.open_target.mem_nhds (hball hz))
    exact (((hΓz.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0)
      (by norm_num)).continuousAt).norm.continuousWithinAt
  obtain ⟨z₀, hz₀, hmax⟩ := (isCompact_closedBall y ρ).exists_isMaxOn
    (nonempty_closedBall.mpr hρ.le) hcont2
  let M₂ : ℝ := ‖fderiv ℝ (fderiv ℝ Γ) z₀‖
  have hM₂_nonneg : 0 ≤ M₂ := norm_nonneg (fderiv ℝ (fderiv ℝ Γ) z₀)
  have hM₂ : ∀ z ∈ closedBall y ρ, ‖fderiv ℝ (fderiv ℝ Γ) z‖ ≤ M₂ := fun z hz ↦ hmax hz
  let C_R : ℝ := M₂ / 2
  have hCR_nonneg : 0 ≤ C_R := div_nonneg hM₂_nonneg zero_le_two
  let C : ℝ := max 1 (max ‖fderiv ℝ Γ y‖ C_R)
  have hC_pos : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  have hDΓ_le : ‖fderiv ℝ Γ y‖ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCR_le : C_R ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp (hh.eventually (gt_mem_nhds hρ))
  refine ⟨C, hC_pos, M₀, fun m hm ↦ ?_⟩
  have hhm_lt : knnLatentMeshSize y (yNbr m) < ρ := hM₀ m hm
  have hy_ball : y ∈ closedBall y ρ := mem_closedBall_self hρ.le
  have hyNbr_ball : ∀ j : Fin K, yNbr m j ∈ closedBall y ρ := fun j ↦ by
    rw [mem_closedBall, dist_eq_norm]
    exact (norm_sub_le_knnLatentMeshSize y (yNbr m) j).trans hhm_lt.le
  have hrem_bound : ∀ j : Fin K,
      ‖Convex.taylorRemainder Γ (yNbr m j) y‖ ≤ C_R * ‖yNbr m j - y‖ ^ 2 := fun j ↦
    Convex.norm_taylorRemainder_le_of_convex Φ.open_target hΓ (convex_closedBall y ρ) hball hM₂
      (hyNbr_ball j) hy_ball
  have hx_eq : ∀ j : Fin K, (xNbr m j : EuclideanSpace ℝ (Fin N)) =
      Γ y + fderiv ℝ Γ y (yNbr m j - y) + Convex.taylorRemainder Γ (yNbr m j) y := fun j ↦ by
    have hinv : Γ (yNbr m j) = (xNbr m j : EuclideanSpace ℝ (Fin N)) := by
      rw [hyNbr m j]
      exact chartInverseParam_chart Φ (hx m j)
    rw [← hinv, Convex.taylorRemainder_def]
    abel
  have herr_decomp :
      knnConvexPreimage (b m) (fun j ↦ (xNbr m j : EuclideanSpace ℝ (Fin N))) - Γ y =
        fderiv ℝ Γ y ((∑ j : Fin K, b m j • yNbr m j) - y) +
          ∑ j : Fin K, b m j • Convex.taylorRemainder Γ (yNbr m j) y := by
    rw [knnConvexPreimage_def]
    simp_rw [hx_eq, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, (hb m).2, one_smul]
    have hlin : ∑ j : Fin K, b m j • fderiv ℝ Γ y (yNbr m j - y) =
        fderiv ℝ Γ y ((∑ j : Fin K, b m j • yNbr m j) - y) := by
      have hy1 : (∑ j : Fin K, b m j • yNbr m j) - y =
          ∑ j : Fin K, b m j • (yNbr m j - y) := by
        simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, (hb m).2, one_smul]
      rw [hy1, map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ ((fderiv ℝ Γ y).map_smul _ _).symm
    rw [hlin]
    abel
  have hterm1 :
      ‖fderiv ℝ Γ y ((∑ j : Fin K, b m j • yNbr m j) - y)‖ ≤
        ‖fderiv ℝ Γ y‖ * knnLatentResidual y (b m) (yNbr m) := by
    calc ‖fderiv ℝ Γ y ((∑ j : Fin K, b m j • yNbr m j) - y)‖
        ≤ ‖fderiv ℝ Γ y‖ * ‖(∑ j : Fin K, b m j • yNbr m j) - y‖ :=
          (fderiv ℝ Γ y).le_opNorm _
      _ = ‖fderiv ℝ Γ y‖ * knnLatentResidual y (b m) (yNbr m) := by
          rw [knnLatentResidual_def, norm_sub_rev]
  have hterm2 :
      ‖∑ j : Fin K, b m j • Convex.taylorRemainder Γ (yNbr m j) y‖ ≤
        C_R * knnLatentMeshSize y (yNbr m) ^ 2 := by
    calc ‖∑ j : Fin K, b m j • Convex.taylorRemainder Γ (yNbr m j) y‖
        ≤ ∑ j : Fin K, ‖b m j • Convex.taylorRemainder Γ (yNbr m j) y‖ := norm_sum_le _ _
      _ = ∑ j : Fin K, b m j * ‖Convex.taylorRemainder Γ (yNbr m j) y‖ := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [norm_smul, Real.norm_of_nonneg ((hb m).1 j)]
      _ ≤ ∑ j : Fin K, b m j * (C_R * ‖yNbr m j - y‖ ^ 2) :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hrem_bound j) ((hb m).1 j)
      _ ≤ ∑ j : Fin K, b m j * (C_R * knnLatentMeshSize y (yNbr m) ^ 2) := by
          refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ ((hb m).1 j)
          refine mul_le_mul_of_nonneg_left ?_ hCR_nonneg
          exact pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_knnLatentMeshSize y (yNbr m) j) 2
      _ = (∑ j : Fin K, b m j) * (C_R * knnLatentMeshSize y (yNbr m) ^ 2) :=
          (Finset.sum_mul _ _ _).symm
      _ = C_R * knnLatentMeshSize y (yNbr m) ^ 2 := by rw [(hb m).2, one_mul]
  rw [herr_decomp]
  calc ‖fderiv ℝ Γ y ((∑ j : Fin K, b m j • yNbr m j) - y) +
          ∑ j : Fin K, b m j • Convex.taylorRemainder Γ (yNbr m j) y‖
      ≤ ‖fderiv ℝ Γ y ((∑ j : Fin K, b m j • yNbr m j) - y)‖ +
          ‖∑ j : Fin K, b m j • Convex.taylorRemainder Γ (yNbr m j) y‖ := norm_add_le _ _
    _ ≤ ‖fderiv ℝ Γ y‖ * knnLatentResidual y (b m) (yNbr m) +
          C_R * knnLatentMeshSize y (yNbr m) ^ 2 := add_le_add hterm1 hterm2
    _ ≤ C * knnLatentResidual y (b m) (yNbr m) + C * knnLatentMeshSize y (yNbr m) ^ 2 :=
        add_le_add
          (mul_le_mul_of_nonneg_right hDΓ_le (knnLatentResidual_nonneg y (b m) (yNbr m)))
          (mul_le_mul_of_nonneg_right hCR_le (sq_nonneg _))
    _ = C * (knnLatentResidual y (b m) (yNbr m) + knnLatentMeshSize y (yNbr m) ^ 2) := by ring

/-- Pointwise consistency of the convex $K$-NN pre-image map on a $d$-dimensional $C^2$ embedded
manifold `M ⊆ ℝ^N`: as the latent neighbor mesh size tends to `0`, the convex combination of
neighboring manifold snapshots converges to `chartInverseParam Φ y`. -/
theorem tendsto_knnConvexPreimage_chartInverseParam {N d K : ℕ} [NeZero K]
    {M : Set (EuclideanSpace ℝ (Fin N))}
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    (hM : Manifold.IsSmoothEmbedding (𝓡 d) (𝓡 N) 2 (Subtype.val : M → EuclideanSpace ℝ (Fin N)))
    {Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin d))}
    (hΦ : Φ ∈ IsManifold.maximalAtlas (𝓡 d) 2 M)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ Φ.target)
    {xNbr : ℕ → Fin K → M} (hx : ∀ m j, xNbr m j ∈ Φ.source)
    {yNbr : ℕ → Fin K → EuclideanSpace ℝ (Fin d)} (hyNbr : ∀ m j, yNbr m j = Φ (xNbr m j))
    {b : ℕ → Fin K → ℝ} (hb : ∀ m, IsSimplexWeights (b m))
    (hh : Tendsto (fun m ↦ knnLatentMeshSize y (yNbr m)) atTop (𝓝 0)) :
    Tendsto (fun m ↦ knnConvexPreimage (b m) (fun j ↦ (xNbr m j : EuclideanSpace ℝ (Fin N))))
      atTop (𝓝 (chartInverseParam Φ y)) := by
  obtain ⟨C, _, M₀, hbound⟩ :=
    exists_knnConvexPreimage_sub_chartInverseParam_le hM hΦ hy hx hyNbr hb hh
  have hq : Tendsto (fun m ↦ knnLatentResidual y (b m) (yNbr m)) atTop (𝓝 0) :=
    squeeze_zero (fun m ↦ knnLatentResidual_nonneg y (b m) (yNbr m))
      (fun m ↦ knnLatentResidual_le_knnLatentMeshSize y (hb m) (yNbr m)) hh
  have hh2 : Tendsto (fun m ↦ knnLatentMeshSize y (yNbr m) ^ 2) atTop (𝓝 0) := by
    simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using hh.pow 2
  have hrhs : Tendsto
      (fun m ↦ C * (knnLatentResidual y (b m) (yNbr m) + knnLatentMeshSize y (yNbr m) ^ 2))
      atTop (𝓝 0) := by
    simpa only [add_zero, mul_zero] using (hq.add hh2).const_mul C
  rw [← tendsto_sub_nhds_zero_iff]
  exact squeeze_zero_norm' (Filter.eventually_atTop.mpr ⟨M₀, hbound⟩) hrhs

/-- Second-order vector asymptotic rate for the convex $K$-NN pre-image map: if the latent local
linear reconstruction residual is `O(h_m ^ 2)`, then the ambient pre-image error vector is also
`O(h_m ^ 2)` as `m → ∞`. -/
theorem isBigO_knnConvexPreimage_sub_chartInverseParam {N d K : ℕ} [NeZero K]
    {M : Set (EuclideanSpace ℝ (Fin N))}
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    (hM : Manifold.IsSmoothEmbedding (𝓡 d) (𝓡 N) 2 (Subtype.val : M → EuclideanSpace ℝ (Fin N)))
    {Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin d))}
    (hΦ : Φ ∈ IsManifold.maximalAtlas (𝓡 d) 2 M)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ Φ.target)
    {xNbr : ℕ → Fin K → M} (hx : ∀ m j, xNbr m j ∈ Φ.source)
    {yNbr : ℕ → Fin K → EuclideanSpace ℝ (Fin d)} (hyNbr : ∀ m j, yNbr m j = Φ (xNbr m j))
    {b : ℕ → Fin K → ℝ} (hb : ∀ m, IsSimplexWeights (b m))
    (hh : Tendsto (fun m ↦ knnLatentMeshSize y (yNbr m)) atTop (𝓝 0))
    (hq : (fun m ↦ knnLatentResidual y (b m) (yNbr m)) =O[atTop]
      (fun m ↦ knnLatentMeshSize y (yNbr m) ^ 2)) :
    (fun m ↦ knnConvexPreimage (b m) (fun j ↦ (xNbr m j : EuclideanSpace ℝ (Fin N))) -
        chartInverseParam Φ y) =O[atTop]
      (fun m ↦ knnLatentMeshSize y (yNbr m) ^ 2) := by
  obtain ⟨C, hC, M₀, hbound⟩ :=
    exists_knnConvexPreimage_sub_chartInverseParam_le hM hΦ hy hx hyNbr hb hh
  obtain ⟨C₁, _, hC₁⟩ := isBigO_iff'.mp hq
  refine IsBigO.of_bound (C * (C₁ + 1)) ?_
  filter_upwards [Filter.eventually_ge_atTop M₀, hC₁] with m hm hqm
  have hqm' : knnLatentResidual y (b m) (yNbr m) ≤ C₁ * knnLatentMeshSize y (yNbr m) ^ 2 := by
    simpa only [Real.norm_of_nonneg (knnLatentResidual_nonneg y (b m) (yNbr m)),
      Real.norm_of_nonneg (sq_nonneg _)] using hqm
  calc ‖knnConvexPreimage (b m) (fun j ↦ (xNbr m j : EuclideanSpace ℝ (Fin N))) -
          chartInverseParam Φ y‖
      ≤ C * (knnLatentResidual y (b m) (yNbr m) + knnLatentMeshSize y (yNbr m) ^ 2) :=
        hbound m hm
    _ ≤ C * (C₁ * knnLatentMeshSize y (yNbr m) ^ 2 + knnLatentMeshSize y (yNbr m) ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add hqm' le_rfl) hC.le
    _ = C * (C₁ + 1) * ‖knnLatentMeshSize y (yNbr m) ^ 2‖ := by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        ring

/-- Second-order norm asymptotic rate for the convex $K$-NN pre-image map: if the latent local
linear reconstruction residual is `O(h_m ^ 2)`, then the Euclidean norm of the ambient pre-image
reconstruction error is `O(h_m ^ 2)` as `m → ∞`. -/
theorem isBigO_norm_knnConvexPreimage_sub_chartInverseParam {N d K : ℕ} [NeZero K]
    {M : Set (EuclideanSpace ℝ (Fin N))}
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    (hM : Manifold.IsSmoothEmbedding (𝓡 d) (𝓡 N) 2 (Subtype.val : M → EuclideanSpace ℝ (Fin N)))
    {Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin d))}
    (hΦ : Φ ∈ IsManifold.maximalAtlas (𝓡 d) 2 M)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ Φ.target)
    {xNbr : ℕ → Fin K → M} (hx : ∀ m j, xNbr m j ∈ Φ.source)
    {yNbr : ℕ → Fin K → EuclideanSpace ℝ (Fin d)} (hyNbr : ∀ m j, yNbr m j = Φ (xNbr m j))
    {b : ℕ → Fin K → ℝ} (hb : ∀ m, IsSimplexWeights (b m))
    (hh : Tendsto (fun m ↦ knnLatentMeshSize y (yNbr m)) atTop (𝓝 0))
    (hq : (fun m ↦ knnLatentResidual y (b m) (yNbr m)) =O[atTop]
      (fun m ↦ knnLatentMeshSize y (yNbr m) ^ 2)) :
    (fun m ↦ ‖knnConvexPreimage (b m) (fun j ↦ (xNbr m j : EuclideanSpace ℝ (Fin N))) -
        chartInverseParam Φ y‖) =O[atTop]
      (fun m ↦ knnLatentMeshSize y (yNbr m) ^ 2) := by
  obtain ⟨c, hc⟩ := isBigO_iff.mp
    (isBigO_knnConvexPreimage_sub_chartInverseParam hM hΦ hy hx hyNbr hb hh hq)
  exact IsBigO.of_bound c (hc.mono fun m hm ↦ by simpa only [norm_norm] using hm)

/-- Combined pointwise consistency theorem for the convex $K$-NN pre-image map on a $d$-dimensional
$C^2$ embedded manifold `M ⊆ ℝ^N`: establishes (1) the quantitative `q_m + h_m ^ 2` error bound,
(2) pointwise convergence to `chartInverseParam Φ y`, and (3) the second-order `O(h_m ^ 2)` rate
under `q_m = O(h_m ^ 2)`. -/
theorem knn_preimage_consistency {N d K : ℕ} [NeZero K]
    {M : Set (EuclideanSpace ℝ (Fin N))}
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    (hM : Manifold.IsSmoothEmbedding (𝓡 d) (𝓡 N) 2 (Subtype.val : M → EuclideanSpace ℝ (Fin N)))
    {Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin d))}
    (hΦ : Φ ∈ IsManifold.maximalAtlas (𝓡 d) 2 M)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ Φ.target)
    {xNbr : ℕ → Fin K → M} (hx : ∀ m j, xNbr m j ∈ Φ.source)
    {yNbr : ℕ → Fin K → EuclideanSpace ℝ (Fin d)} (hyNbr : ∀ m j, yNbr m j = Φ (xNbr m j))
    {b : ℕ → Fin K → ℝ} (hb : ∀ m, IsSimplexWeights (b m))
    (hh : Tendsto (fun m ↦ knnLatentMeshSize y (yNbr m)) atTop (𝓝 0)) :
    (∃ C > 0, ∃ M₀ : ℕ, ∀ m ≥ M₀,
      ‖knnConvexPreimage (b m) (fun j ↦ (xNbr m j : EuclideanSpace ℝ (Fin N))) -
          chartInverseParam Φ y‖ ≤
        C * (knnLatentResidual y (b m) (yNbr m) + knnLatentMeshSize y (yNbr m) ^ 2)) ∧
    Tendsto (fun m ↦ knnConvexPreimage (b m) (fun j ↦ (xNbr m j : EuclideanSpace ℝ (Fin N))))
      atTop (𝓝 (chartInverseParam Φ y)) ∧
    (((fun m ↦ knnLatentResidual y (b m) (yNbr m)) =O[atTop]
        (fun m ↦ knnLatentMeshSize y (yNbr m) ^ 2)) →
      (fun m ↦ ‖knnConvexPreimage (b m) (fun j ↦ (xNbr m j : EuclideanSpace ℝ (Fin N))) -
          chartInverseParam Φ y‖) =O[atTop]
        (fun m ↦ knnLatentMeshSize y (yNbr m) ^ 2)) :=
  ⟨exists_knnConvexPreimage_sub_chartInverseParam_le hM hΦ hy hx hyNbr hb hh,
   tendsto_knnConvexPreimage_chartInverseParam hM hΦ hy hx hyNbr hb hh,
   isBigO_norm_knnConvexPreimage_sub_chartInverseParam hM hΦ hy hx hyNbr hb hh⟩

end IntrinsicManifoldConsistency

end Papers.arxiv_2609_24332
