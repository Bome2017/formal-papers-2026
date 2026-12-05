module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serena Landers, Sahil Pontula, Shiekh Zia
   Uddin, Sachin Vaidya, Marin Soljačić, Steven G. Johnson, "CLUSTER: Derivative-free
   optimization of smooth functions with parameter-change costs", arXiv:2606.20498,
   https://arxiv.org/abs/2606.20498. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.TrustRegion.CauchyReduction
public import PaperLib.Optimization.TrustRegion.QuadraticModel
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.List.Sort
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Topology.Order.Compact

/-!
# Core Definitions for the CLUSTER Trust-Region Algorithm

Foundational algebraic, geometric, and combinatorial definitions and structural theorems for the
CLUSTER derivative-free optimization algorithm on `EuclideanSpace ℝ (Fin n)` in Lean with standard
axioms:

1. Squared Frobenius norm on `n × n` real matrices and the continuous linear Hessian operator
   bridge `hessCLM` to `EuclideanSpace ℝ (Fin n)`.
2. Centered quadratic trust-region interpolation polynomials `CenteredQuadPoly`, exact global
   trust-region ball minimizer `trBallMinimizer`, and the explicit Powell–Conn Cauchy
   fraction-of-decrease bound `cauchyPoint_decrease_ge`.
3. Disjoint coordinate cluster partitions `ClusterPartition` (with canonical single-cluster,
   coordinate-singleton, and six-parameter optical-pair instances), orthogonal coordinate-cluster
   projections `clusterProj`, partial vector overwrites `clusterOverwrite`, and descending
   projected-step norm sorting `sortClusters` with leading-cluster positivity.
4. Parameter-change cost metrics `changedCoordCount`, `changedClusterCount`, sequential evaluation
   trace cost `traceCoordChanges`, and parameter-change `speedupFactor`.
5. Remaining-coordinates subspace trust-region feasible set `subspaceFeasibleSet`, modified
   subspace trust-region radius `modifiedTRRadius`, exact algebraic reduction to the unfixed
   subspace, and global subspace minimizer `subspaceTRMinimizer`.

## Main declarations

- **Frobenius norm & Euclidean Hessian bridge**: `frobeniusNormSq`, `hessCLM`,
  `isSymmetric_hessCLM_iff`, `opNorm_hessCLM_le_sqrt_frobeniusNormSq`.
- **Centered quadratic polynomials & trust-region minimization**: `CenteredQuadPoly`,
  `CenteredQuadPoly.eval`, `CenteredQuadPoly.gradient_eval`,
  `CenteredQuadPoly.lipschitzWith_gradient_eval`, `trBallMinimizer`,
  `isMinOn_trBallMinimizer`, `cauchyPoint_decrease_ge`, `eval_xc_sub_trBallMinimizer_ge`.
- **Coordinate clusters, projections, overwrites & sorting**: `ClusterPartition`,
  `singleClusterPartition`, `coordClusterPartition`, `opticalPairPartition`, `clusterProj`,
  `clusterProjCLM`, `sum_norm_clusterProj_sq`, `clusterOverwrite`, `sortClusters`,
  `pairwise_ge_sortClusters`, `pos_norm_head_sortClusters`.
- **Parameter-change cost metrics**: `changedCoordCount`, `changedClusterCount`,
  `traceCoordChanges`, `speedupFactor`.
- **Subspace trust-region reduction**: `subspaceFeasibleSet`, `modifiedTRRadius`,
  `mem_subspaceFeasibleSet_iff_norm_compl_le`, `eval_eq_reduced_on_subspace`,
  `subspaceTRMinimizer`, `isMinOn_subspaceTRMinimizer`.

## Source correspondence

- `article.tex`:
  - ,  (lines 85–103): `frobeniusNormSq`, `hessCLM`,
    `CenteredQuadPoly`, `CenteredQuadPoly.eval`, `trBallMinimizer`, `cauchyPoint_decrease_ge`,
    `ClusterPartition`.
  - ,  (lines 104–194): `singleClusterPartition`,
    `clusterProj`, `clusterOverwrite`, `sortClusters`, `pos_norm_head_sortClusters`,
    `subspaceFeasibleSet`, `modifiedTRRadius`, `mem_subspaceFeasibleSet_iff_norm_compl_le`,
    `eval_eq_reduced_on_subspace`, `subspaceTRMinimizer`.
  - ,  (lines 195–230): `coordClusterPartition`,
    `opticalPairPartition`, `changedCoordCount`, `changedClusterCount`, `traceCoordChanges`,
    `speedupFactor`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Gradient InnerProductSpace Matrix

namespace Papers.arxiv_2606_20498

/-! ### Squared Frobenius Norm and Euclidean Hessian Bridge -/

/-- Squared Frobenius norm `∑ i, ∑ j, (M i j) ^ 2` of an `n × n` real matrix `M`. -/
def frobeniusNormSq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i, ∑ j, (M i j) ^ 2

lemma frobeniusNormSq_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    frobeniusNormSq M = ∑ i, ∑ j, (M i j) ^ 2 := rfl

@[simp, grind =]
lemma frobeniusNormSq_zero {n : ℕ} : frobeniusNormSq (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
  simp [frobeniusNormSq]

lemma frobeniusNormSq_nonneg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ frobeniusNormSq M :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

@[simp]
lemma frobeniusNormSq_eq_zero_iff {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} :
    frobeniusNormSq M = 0 ↔ M = 0 := by
  rw [frobeniusNormSq_def]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hrow := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    Finset.sum_nonneg fun j _ ↦ sq_nonneg (M i j)).mp h
  ext i j
  exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg (M i k)).mp
    (hrow i (Finset.mem_univ i)) j (Finset.mem_univ j))

lemma frobeniusNormSq_pos_iff {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} :
    0 < frobeniusNormSq M ↔ M ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (frobeniusNormSq_nonneg M), ne_comm,
    Ne, frobeniusNormSq_eq_zero_iff]

@[simp, grind =]
lemma frobeniusNormSq_transpose {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    frobeniusNormSq Mᵀ = frobeniusNormSq M := by
  rw [frobeniusNormSq_def, frobeniusNormSq_def, Finset.sum_comm]; rfl

@[simp, grind =]
lemma frobeniusNormSq_neg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    frobeniusNormSq (-M) = frobeniusNormSq M := by
  simp [frobeniusNormSq]

lemma frobeniusNormSq_smul {n : ℕ} (c : ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    frobeniusNormSq (c • M) = c ^ 2 * frobeniusNormSq M := by
  rw [frobeniusNormSq_def, frobeniusNormSq_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by simp only [Matrix.smul_apply, smul_eq_mul, mul_pow]

/-- Continuous linear operator on `EuclideanSpace ℝ (Fin n)` associated with an `n × n` real
Hessian matrix `H`. -/
noncomputable def hessCLM {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (Matrix.toEuclideanLin H).toContinuousLinearMap

lemma hessCLM_def {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) :
    hessCLM H = (Matrix.toEuclideanLin H).toContinuousLinearMap := rfl

@[simp, grind =]
lemma hessCLM_zero {n : ℕ} : hessCLM (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
  ext v i; simp [hessCLM]

@[simp, grind =]
lemma hessCLM_add {n : ℕ} (H₁ H₂ : Matrix (Fin n) (Fin n) ℝ) :
    hessCLM (H₁ + H₂) = hessCLM H₁ + hessCLM H₂ := by
  ext v i; simp [hessCLM]

@[simp, grind =]
lemma hessCLM_sub {n : ℕ} (H₁ H₂ : Matrix (Fin n) (Fin n) ℝ) :
    hessCLM (H₁ - H₂) = hessCLM H₁ - hessCLM H₂ := by
  ext v i; simp [hessCLM]

@[simp, grind =]
lemma hessCLM_neg {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) : hessCLM (-H) = -hessCLM H := by
  ext v i; simp [hessCLM]

@[simp, grind =]
lemma hessCLM_smul {n : ℕ} (c : ℝ) (H : Matrix (Fin n) (Fin n) ℝ) :
    hessCLM (c • H) = c • hessCLM H := by
  ext v i; simp [hessCLM]

@[simp, grind =]
lemma hessCLM_ofLp {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (hessCLM H v).ofLp i = ∑ j, H i j * v.ofLp j := by
  simp [hessCLM, Matrix.mulVec, dotProduct]

/-- Euclidean inner product with `hessCLM H v` expanded in coordinates. -/
lemma inner_hessCLM_eq {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪u, hessCLM H v⟫_ℝ = ∑ i, ∑ j, u.ofLp i * H i j * v.ofLp j := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, hessCLM_ofLp, mul_comm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- `hessCLM H` is symmetric as a linear operator on `EuclideanSpace ℝ (Fin n)` if and only if
the matrix `H` is symmetric. -/
@[simp]
theorem isSymmetric_hessCLM_iff {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) :
    (hessCLM H : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).IsSymmetric ↔
      H.IsSymm := by
  have hcoe : (hessCLM H : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) =
      Matrix.toEuclideanLin H := rfl
  rw [hcoe, Matrix.isSymmetric_toEuclideanLin_iff]
  simp [Matrix.IsHermitian, Matrix.IsSymm]

private lemma norm_sq_eq_sum_ofLp {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ‖v‖ ^ 2 = ∑ i, (v.ofLp i) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [RCLike.inner_apply, conj_trivial, sq]

/-- Operator-norm bound `‖hessCLM H‖ ≤ √(frobeniusNormSq H)` via row-wise Cauchy–Schwarz. -/
theorem opNorm_hessCLM_le_sqrt_frobeniusNormSq {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) :
    ‖hessCLM H‖ ≤ Real.sqrt (frobeniusNormSq H) := by
  refine ContinuousLinearMap.opNorm_le_bound (hessCLM H) (Real.sqrt_nonneg _) fun v ↦ ?_
  have hrhs_nonneg : 0 ≤ Real.sqrt (frobeniusNormSq H) * ‖v‖ :=
    mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg v)
  have hsq : ‖hessCLM H v‖ ^ 2 ≤ (Real.sqrt (frobeniusNormSq H) * ‖v‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (frobeniusNormSq_nonneg H), norm_sq_eq_sum_ofLp,
      frobeniusNormSq_def, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    let row : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (H i)
    have hinner : (hessCLM H v).ofLp i = ⟪row, v⟫_ℝ := by
      rw [hessCLM_ofLp, PiLp.inner_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [RCLike.inner_apply, conj_trivial, mul_comm]
    calc ((hessCLM H v).ofLp i) ^ 2 = |⟪row, v⟫_ℝ| ^ 2 := by rw [hinner, sq_abs]
      _ ≤ (‖row‖ * ‖v‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm row v) 2
      _ = (∑ j, (H i j) ^ 2) * ‖v‖ ^ 2 := by rw [mul_pow, norm_sq_eq_sum_ofLp row]
  nlinarith [norm_nonneg (hessCLM H v)]

/-! ### Centered Quadratic Trust-Region Polynomials and Cauchy Decrease -/

/-- Centered quadratic polynomial `q(x) = c + ⟪g, x - xc⟫ + (1 / 2) ⟪x - xc, H (x - xc)⟫` on
`EuclideanSpace ℝ (Fin n)` with symmetric Hessian matrix `H`. -/
@[ext]
structure CenteredQuadPoly (n : ℕ) where
  /-- Trust-region center `xc`. -/
  xc : EuclideanSpace ℝ (Fin n)
  /-- Value `q(xc)` at the center. -/
  c : ℝ
  /-- Gradient `∇q(xc)` at the center. -/
  g : EuclideanSpace ℝ (Fin n)
  /-- Symmetric Hessian matrix of `q`. -/
  H : Matrix (Fin n) (Fin n) ℝ
  /-- Symmetry of the Hessian matrix `Hᵀ = H`. -/
  hSymm : H.IsSymm

namespace CenteredQuadPoly

/-- Symmetry of `hessCLM q.H` as a linear operator on `EuclideanSpace ℝ (Fin n)`. -/
lemma isSymmetric_hessCLM {n : ℕ} (q : CenteredQuadPoly n) :
    (hessCLM q.H : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).IsSymmetric :=
  (isSymmetric_hessCLM_iff q.H).mpr q.hSymm

/-- Evaluates the centered quadratic polynomial `q` at `x : EuclideanSpace ℝ (Fin n)`. -/
noncomputable def eval {n : ℕ} (q : CenteredQuadPoly n) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Optimization.quadraticModel q.c q.g (hessCLM q.H) q.xc x

lemma eval_def {n : ℕ} (q : CenteredQuadPoly n) (x : EuclideanSpace ℝ (Fin n)) :
    q.eval x = Optimization.quadraticModel q.c q.g (hessCLM q.H) q.xc x := rfl

@[simp, grind =]
lemma eval_xc {n : ℕ} (q : CenteredQuadPoly n) : q.eval q.xc = q.c := by
  rw [eval_def, Optimization.quadraticModel_self]

/-- Step expansion `q(xc + s) = c + ⟪g, s⟫ + (1 / 2) ⟪s, hessCLM H s⟫` around the center. -/
lemma eval_add_step {n : ℕ} (q : CenteredQuadPoly n) (s : EuclideanSpace ℝ (Fin n)) :
    q.eval (q.xc + s) = q.c + ⟪q.g, s⟫_ℝ + (1 / 2 : ℝ) * ⟪s, hessCLM q.H s⟫_ℝ := by
  rw [eval_def, Optimization.quadraticModel_add]

/-- Displacement expansion `q(x) - c = ⟪g, x - xc⟫ + (1 / 2) ⟪x - xc, hessCLM H (x - xc)⟫`. -/
lemma eval_sub_xc {n : ℕ} (q : CenteredQuadPoly n) (x : EuclideanSpace ℝ (Fin n)) :
    q.eval x - q.c =
      ⟪q.g, x - q.xc⟫_ℝ + (1 / 2 : ℝ) * ⟪x - q.xc, hessCLM q.H (x - q.xc)⟫_ℝ := by
  rw [eval_def, Optimization.quadraticModel_sub_self]

/-- Recentering identity `q(x) - q(y) = ⟪g + H(y - xc), x - y⟫ + (1 / 2) ⟪x - y, H(x - y)⟫`. -/
lemma eval_diff_eq {n : ℕ} (q : CenteredQuadPoly n) (x y : EuclideanSpace ℝ (Fin n)) :
    q.eval x - q.eval y =
      ⟪q.g + hessCLM q.H (y - q.xc), x - y⟫_ℝ +
        (1 / 2 : ℝ) * ⟪x - y, hessCLM q.H (x - y)⟫_ℝ := by
  rw [eval_def, eval_def]
  exact Optimization.quadraticModel_diff_eq q.c q.g q.isSymmetric_hessCLM q.xc x y

/-- Fréchet derivative of `q.eval` at `x`. -/
lemma hasFDerivAt_eval {n : ℕ} (q : CenteredQuadPoly n) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt q.eval (innerSL ℝ (q.g + hessCLM q.H (x - q.xc))) x :=
  Optimization.hasFDerivAt_quadraticModel q.c q.g q.isSymmetric_hessCLM q.xc x

/-- Global differentiability of `q.eval`. -/
lemma differentiable_eval {n : ℕ} (q : CenteredQuadPoly n) : Differentiable ℝ q.eval :=
  fun x ↦ (q.hasFDerivAt_eval x).differentiableAt

/-- Continuity of `q.eval`. -/
lemma continuous_eval {n : ℕ} (q : CenteredQuadPoly n) : Continuous q.eval :=
  q.differentiable_eval.continuous

/-- `HasGradientAt` formula for `q.eval` at `x`. -/
lemma hasGradientAt_eval {n : ℕ} (q : CenteredQuadPoly n) (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt q.eval (q.g + hessCLM q.H (x - q.xc)) x :=
  Optimization.hasGradientAt_quadraticModel q.c q.g q.isSymmetric_hessCLM q.xc x

/-- Exact gradient `∇ q.eval x = q.g + hessCLM q.H (x - q.xc)`. -/
@[simp, grind =]
lemma gradient_eval {n : ℕ} (q : CenteredQuadPoly n) (x : EuclideanSpace ℝ (Fin n)) :
    gradient q.eval x = q.g + hessCLM q.H (x - q.xc) :=
  Optimization.gradient_quadraticModel q.c q.g q.isSymmetric_hessCLM q.xc x

/-- `gradient q.eval` is `‖hessCLM q.H‖₊`-Lipschitz on `EuclideanSpace ℝ (Fin n)`. -/
lemma lipschitzWith_gradient_eval {n : ℕ} (q : CenteredQuadPoly n) :
    LipschitzWith ‖hessCLM q.H‖₊ (gradient q.eval) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [gradient_eval, gradient_eval, dist_eq_norm, dist_eq_norm]
  have hdiff : (q.g + hessCLM q.H (x - q.xc)) - (q.g + hessCLM q.H (y - q.xc)) =
      hessCLM q.H (x - y) := by
    have hxy : (x - q.xc) - (y - q.xc) = x - y := by abel
    rw [add_sub_add_left_eq_sub, ← map_sub, hxy]
  rw [hdiff, coe_nnNorm]
  exact (hessCLM q.H).le_opNorm (x - y)

end CenteredQuadPoly

/-- Existence of a global minimizer of `q.eval` over `Metric.closedBall q.xc R` for `0 ≤ R`. -/
theorem exists_isMinOn_closedBall {n : ℕ} (q : CenteredQuadPoly n) {R : ℝ} (hR : 0 ≤ R) :
    ∃ x ∈ Metric.closedBall q.xc R, IsMinOn q.eval (Metric.closedBall q.xc R) x :=
  (isCompact_closedBall q.xc R).exists_isMinOn
    (Metric.nonempty_closedBall.mpr hR) q.continuous_eval.continuousOn

/-- Global minimizer of `q.eval` over the closed trust-region ball `Metric.closedBall q.xc R`
when `0 ≤ R`, defaulting to `q.xc` when `R < 0`. -/
noncomputable def trBallMinimizer {n : ℕ} (q : CenteredQuadPoly n) (R : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  @dite _ (0 ≤ R) (Classical.propDecidable _)
    (fun hR ↦ (exists_isMinOn_closedBall q hR).choose) (fun _ ↦ q.xc)

lemma trBallMinimizer_def {n : ℕ} (q : CenteredQuadPoly n) (R : ℝ) :
    trBallMinimizer q R =
      @dite _ (0 ≤ R) (Classical.propDecidable _)
        (fun hR ↦ (exists_isMinOn_closedBall q hR).choose) (fun _ ↦ q.xc) := rfl

lemma trBallMinimizer_of_lt_zero {n : ℕ} (q : CenteredQuadPoly n) {R : ℝ} (hR : R < 0) :
    trBallMinimizer q R = q.xc := by
  rw [trBallMinimizer_def, dite_eq_right_of_eq_false (eq_false (not_le.mpr hR))]

/-- For `0 ≤ R`, `trBallMinimizer q R` lies in `Metric.closedBall q.xc R`. -/
theorem trBallMinimizer_mem_closedBall {n : ℕ} (q : CenteredQuadPoly n) {R : ℝ} (hR : 0 ≤ R) :
    trBallMinimizer q R ∈ Metric.closedBall q.xc R := by
  rw [trBallMinimizer_def, dite_eq_left_of_eq_true (eq_true hR)]
  exact (exists_isMinOn_closedBall q hR).choose_spec.1

/-- Norm bound `‖trBallMinimizer q R - q.xc‖ ≤ R` for `0 ≤ R`. -/
theorem norm_trBallMinimizer_sub_xc_le {n : ℕ} (q : CenteredQuadPoly n) {R : ℝ} (hR : 0 ≤ R) :
    ‖trBallMinimizer q R - q.xc‖ ≤ R :=
  mem_closedBall_iff_norm.mp (trBallMinimizer_mem_closedBall q hR)

/-- For `0 ≤ R`, `trBallMinimizer q R` globally minimizes `q.eval` over
`Metric.closedBall q.xc R`. -/
theorem isMinOn_trBallMinimizer {n : ℕ} (q : CenteredQuadPoly n) {R : ℝ} (hR : 0 ≤ R) :
    IsMinOn q.eval (Metric.closedBall q.xc R) (trBallMinimizer q R) := by
  rw [trBallMinimizer_def, dite_eq_left_of_eq_true (eq_true hR)]
  exact (exists_isMinOn_closedBall q hR).choose_spec.2

/-- For `0 ≤ R`, `q.eval (trBallMinimizer q R) ≤ q.c`. -/
theorem eval_trBallMinimizer_le_xc {n : ℕ} (q : CenteredQuadPoly n) {R : ℝ} (hR : 0 ≤ R) :
    q.eval (trBallMinimizer q R) ≤ q.c := by
  have hle : q.eval (trBallMinimizer q R) ≤ q.eval q.xc :=
    isMinOn_trBallMinimizer q hR (Metric.mem_closedBall_self hR)
  rwa [q.eval_xc] at hle

/-- Exact trust-region ball minimization achieves at least as much model decrease as the
Cauchy step `Optimization.cauchyPoint (hessCLM q.H) q.g R`. -/
theorem eval_xc_sub_trBallMinimizer_ge_cauchyPoint {n : ℕ} (q : CenteredQuadPoly n)
    {R : ℝ} (hR : 0 ≤ R) :
    q.eval q.xc - q.eval (q.xc + Optimization.cauchyPoint (hessCLM q.H) q.g R) ≤
      q.eval q.xc - q.eval (trBallMinimizer q R) := by
  have hmem :
      q.xc + Optimization.cauchyPoint (hessCLM q.H) q.g R ∈ Metric.closedBall q.xc R := by
    rw [mem_closedBall_iff_norm, add_sub_cancel_left]
    exact Optimization.norm_cauchyPoint_le (hessCLM q.H) q.g hR
  have hmin : q.eval (trBallMinimizer q R) ≤
      q.eval (q.xc + Optimization.cauchyPoint (hessCLM q.H) q.g R) :=
    isMinOn_trBallMinimizer q hR hmem
  linarith

/-- **Powell–Conn Cauchy fraction-of-decrease bound**: for any bounded linear operator `B` on
`EuclideanSpace ℝ (Fin n)`, gradient `g`, and radius `0 ≤ R`, the Cauchy point achieves decrease
at least `(1 / 2) * ‖g‖ * min R (‖g‖ / max ‖B‖ 1)`. -/
theorem cauchyPoint_decrease_ge {n : ℕ}
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 ≤ R) :
    (1 / 2 : ℝ) * ‖g‖ * min R (‖g‖ / max ‖B‖ 1) ≤
      -Optimization.quadraticModel 0 g B 0 (Optimization.cauchyPoint B g R) := by
  by_cases hg : g = 0
  · rw [hg, norm_zero, mul_zero, zero_mul, Optimization.cauchyPoint_zero_grad,
      Optimization.quadraticModel_self, neg_zero]
  · have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg
    have hg_ne : ‖g‖ ≠ 0 := hg_pos.ne'
    set M : ℝ := max ‖B‖ 1
    have hM_pos : 0 < M := zero_lt_one.trans_le (le_max_right ‖B‖ 1)
    have hB_le_M : ‖B‖ ≤ M := le_max_left ‖B‖ 1
    set Δ' : ℝ := min R (‖g‖ / M)
    have hΔ'_nonneg : 0 ≤ Δ' := le_min hR (div_nonneg hg_pos.le hM_pos.le)
    have hMΔ' : M * Δ' ≤ ‖g‖ := by
      have hmul := mul_le_mul_of_nonneg_left (min_le_right R (‖g‖ / M)) hM_pos.le
      rwa [mul_div_cancel₀ ‖g‖ hM_pos.ne'] at hmul
    set t : ℝ := Δ' / ‖g‖
    have ht0 : 0 ≤ t := div_nonneg hΔ'_nonneg hg_pos.le
    have htR : ‖(-t) • g‖ ≤ R := by
      rw [norm_smul, norm_neg, Real.norm_of_nonneg ht0, div_mul_cancel₀ Δ' hg_ne]
      exact min_le_left R (‖g‖ / M)
    have hray := Optimization.quadraticModel_cauchyPoint_le_ray B g R ht0 htR
    have hval : Optimization.quadraticModel 0 g B 0 ((-t) • g) =
        -‖g‖ * Δ' + (1 / 2 : ℝ) * t ^ 2 * ⟪g, B g⟫_ℝ := by
      rw [Optimization.quadraticModel_def, sub_zero, zero_add, map_smul,
        inner_smul_right, inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq]
      simp only [conj_trivial, t]; field_simp [hg_ne]
    have hcurv : ⟪g, B g⟫_ℝ ≤ M * ‖g‖ ^ 2 := by
      calc ⟪g, B g⟫_ℝ ≤ |⟪g, B g⟫_ℝ| := le_abs_self _
        _ ≤ ‖g‖ * ‖B g‖ := abs_real_inner_le_norm g (B g)
        _ ≤ ‖g‖ * (‖B‖ * ‖g‖) := mul_le_mul_of_nonneg_left (B.le_opNorm g) hg_pos.le
        _ = ‖B‖ * ‖g‖ ^ 2 := by ring
        _ ≤ M * ‖g‖ ^ 2 := mul_le_mul_of_nonneg_right hB_le_M (sq_nonneg ‖g‖)
    have hquad : (1 / 2 : ℝ) * t ^ 2 * ⟪g, B g⟫_ℝ ≤ (1 / 2 : ℝ) * ‖g‖ * Δ' := by
      have h1 := mul_le_mul_of_nonneg_left hcurv (show 0 ≤ (1 / 2 : ℝ) * t ^ 2 by positivity)
      have h2 : (1 / 2 : ℝ) * t ^ 2 * (M * ‖g‖ ^ 2) = (1 / 2 : ℝ) * (M * Δ') * Δ' := by
        dsimp only [t]; field_simp [hg_ne]
      have h3 : (1 / 2 : ℝ) * (M * Δ') * Δ' ≤ (1 / 2 : ℝ) * ‖g‖ * Δ' :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMΔ' (by norm_num)) hΔ'_nonneg
      exact (h1.trans_eq h2).trans h3
    linarith

/-- Powell–Conn Cauchy decrease bound specialized to a centered quadratic polynomial `q`. -/
theorem eval_xc_sub_cauchyPoint_ge {n : ℕ} (q : CenteredQuadPoly n) {R : ℝ} (hR : 0 ≤ R) :
    (1 / 2 : ℝ) * ‖q.g‖ * min R (‖q.g‖ / max ‖hessCLM q.H‖ 1) ≤
      q.eval q.xc - q.eval (q.xc + Optimization.cauchyPoint (hessCLM q.H) q.g R) := by
  have hc := cauchyPoint_decrease_ge (hessCLM q.H) q.g hR
  have heq : q.eval q.xc - q.eval (q.xc + Optimization.cauchyPoint (hessCLM q.H) q.g R) =
      -Optimization.quadraticModel 0 q.g (hessCLM q.H) 0
        (Optimization.cauchyPoint (hessCLM q.H) q.g R) := by
    rw [q.eval_xc, q.eval_add_step, Optimization.quadraticModel_def, sub_zero, zero_add]; ring
  rwa [heq]

/-- Global trust-region minimizer decrease bound: for `0 ≤ R`, `trBallMinimizer q R` achieves at
least the Powell–Conn Cauchy decrease `(1 / 2) * ‖q.g‖ * min R (‖q.g‖ / max ‖hessCLM q.H‖ 1)`. -/
theorem eval_xc_sub_trBallMinimizer_ge {n : ℕ} (q : CenteredQuadPoly n) {R : ℝ} (hR : 0 ≤ R) :
    (1 / 2 : ℝ) * ‖q.g‖ * min R (‖q.g‖ / max ‖hessCLM q.H‖ 1) ≤
      q.eval q.xc - q.eval (trBallMinimizer q R) :=
  (eval_xc_sub_cauchyPoint_ge q hR).trans (eval_xc_sub_trBallMinimizer_ge_cauchyPoint q hR)

/-! ### Coordinate Clusters, Projections, Overwrites, and Descending Norm Sorting -/

/-- Ordered partition of the coordinate set `Fin n` into nonempty pairwise disjoint clusters
covering all `n` coordinates. -/
@[ext]
structure ClusterPartition (n : ℕ) where
  /-- Ordered list of coordinate clusters. -/
  clusters : List (Finset (Fin n))
  /-- Every cluster is nonempty. -/
  nonempty_mem : ∀ C ∈ clusters, C.Nonempty
  /-- Distinct entries of `clusters` have empty intersection. -/
  disjoint_inter : ∀ ⦃i j : ℕ⦄ (hi : i < clusters.length) (hj : j < clusters.length),
    i ≠ j → clusters[i] ∩ clusters[j] = ∅
  /-- Every coordinate `k : Fin n` belongs to at least one cluster. -/
  cover : ∀ k : Fin n, ∃ C ∈ clusters, k ∈ C

namespace ClusterPartition

/-- The list of clusters in a `ClusterPartition` is pairwise `Disjoint`. -/
theorem pairwise_disjoint {n : ℕ} (P : ClusterPartition n) : P.clusters.Pairwise Disjoint := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  exact Finset.disjoint_iff_inter_eq_empty.mpr (P.disjoint_inter hi hj (ne_of_lt hij))

/-- No cluster appears more than once in `P.clusters`. -/
theorem nodup_clusters {n : ℕ} (P : ClusterPartition n) : P.clusters.Nodup := by
  rw [List.Nodup, List.pairwise_iff_getElem]
  intro i j hi hj hij heq
  have hinter := P.disjoint_inter hi hj (ne_of_lt hij)
  rw [← heq, Finset.inter_self] at hinter
  exact (P.nonempty_mem P.clusters[i] (List.getElem_mem hi)).ne_empty hinter

/-- Any two clusters in `P.clusters` that share a coordinate are equal. -/
theorem eq_of_mem_of_mem {n : ℕ} (P : ClusterPartition n) {C₁ C₂ : Finset (Fin n)}
    (h₁ : C₁ ∈ P.clusters) (h₂ : C₂ ∈ P.clusters) {k : Fin n}
    (hk₁ : k ∈ C₁) (hk₂ : k ∈ C₂) : C₁ = C₂ := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h₁
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h₂
  by_contra hne
  have hij : i ≠ j := fun h ↦ hne (by subst h; rfl)
  have hmem : k ∈ P.clusters[i] ∩ P.clusters[j] := Finset.mem_inter.mpr ⟨hk₁, hk₂⟩
  rw [P.disjoint_inter hi hj hij] at hmem
  exact Finset.notMem_empty k hmem

/-- Distinct clusters in `P.clusters` are disjoint. -/
theorem disjoint_of_mem {n : ℕ} (P : ClusterPartition n) {C₁ C₂ : Finset (Fin n)}
    (h₁ : C₁ ∈ P.clusters) (h₂ : C₂ ∈ P.clusters) (hne : C₁ ≠ C₂) : Disjoint C₁ C₂ :=
  Finset.disjoint_left.mpr fun _ hk₁ hk₂ ↦ hne (P.eq_of_mem_of_mem h₁ h₂ hk₁ hk₂)

/-- The union of all clusters in `P` equals `Finset.univ`. -/
theorem biUnion_toFinset_eq_univ {n : ℕ} (P : ClusterPartition n) :
    P.clusters.toFinset.biUnion id = Finset.univ := by
  refine Finset.eq_univ_iff_forall.mpr fun k ↦ ?_
  obtain ⟨C, hC, hk⟩ := P.cover k
  exact Finset.mem_biUnion.mpr ⟨C, List.mem_toFinset.mpr hC, hk⟩

/-- The cardinalities of all clusters in `P` sum to the ambient dimension `n`. -/
theorem sum_card_clusters {n : ℕ} (P : ClusterPartition n) :
    (P.clusters.map Finset.card).sum = n := by
  have hpw : (P.clusters.toFinset : Set (Finset (Fin n))).PairwiseDisjoint id :=
    fun C₁ h₁ C₂ h₂ hne ↦ P.disjoint_of_mem (List.mem_toFinset.mp h₁) (List.mem_toFinset.mp h₂) hne
  have hbi := Finset.card_biUnion hpw
  dsimp only [id] at hbi
  rw [← List.sum_toFinset Finset.card P.nodup_clusters, ← hbi, P.biUnion_toFinset_eq_univ,
    Finset.card_fin]

/-- When `0 < n`, `P.clusters` is nonempty. -/
theorem clusters_ne_nil {n : ℕ} (P : ClusterPartition n) (hn : 0 < n) : P.clusters ≠ [] := by
  intro hnil
  have hsum := P.sum_card_clusters
  rw [hnil, List.map_nil, List.sum_nil] at hsum
  omega

end ClusterPartition

/-- Trivial single-cluster partition `[Finset.univ]` for `0 < n`, under which CLUSTER reduces to
standard full-vector trust-region evaluation. -/
def singleClusterPartition (n : ℕ) (hn : 0 < n) : ClusterPartition n where
  clusters := [Finset.univ]
  nonempty_mem := by
    intro C hC; simp only [List.mem_singleton] at hC; rw [hC]
    exact ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  disjoint_inter := by intro i j hi hj hij; simp only [List.length_singleton] at hi hj; omega
  cover := by intro k; exact ⟨Finset.univ, List.mem_singleton.mpr rfl, Finset.mem_univ k⟩

@[simp, grind =]
lemma singleClusterPartition_clusters (n : ℕ) (hn : 0 < n) :
    (singleClusterPartition n hn).clusters = [Finset.univ] := rfl

/-- Coordinate-singleton partition `[{0}, {1}, ..., {n - 1}]`, placing each coordinate in its own
cluster. -/
def coordClusterPartition (n : ℕ) : ClusterPartition n where
  clusters := (List.finRange n).map ({·})
  nonempty_mem := by
    intro C hC; obtain ⟨k, _, rfl⟩ := List.mem_map.mp hC; exact Finset.singleton_nonempty k
  disjoint_inter := by
    intro i j hi hj hij
    simp only [List.length_map, List.length_finRange] at hi hj
    simp only [List.getElem_map, List.getElem_finRange]
    rw [Finset.singleton_inter_of_notMem]
    simp only [Finset.mem_singleton, Fin.ext_iff, Fin.val_cast]
    exact hij
  cover := by
    intro k
    exact ⟨{k}, List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩, Finset.mem_singleton_self k⟩

@[simp, grind =]
lemma coordClusterPartition_clusters (n : ℕ) :
    (coordClusterPartition n).clusters = (List.finRange n).map ({·}) := rfl

/-- Six-parameter optical alignment partition `[{0, 1}, {2, 3}, {4, 5}]` grouping the tip/tilt
knob pairs of two mirrors and a fiber coupler into three two-parameter clusters. -/
def opticalPairPartition : ClusterPartition 6 where
  clusters := [{0, 1}, {2, 3}, {4, 5}]
  nonempty_mem := by
    intro C hC
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl | rfl <;> simp
  disjoint_inter := by
    intro i j hi hj hij
    simp only [List.length_cons, List.length_nil] at hi hj
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
      first | exact absurd rfl hij | decide +revert
  cover := by
    intro k
    fin_cases k
    · exact ⟨{0, 1}, by simp, by simp⟩
    · exact ⟨{0, 1}, by simp, by simp⟩
    · exact ⟨{2, 3}, by simp, by simp⟩
    · exact ⟨{2, 3}, by simp, by simp⟩
    · exact ⟨{4, 5}, by simp, by simp⟩
    · exact ⟨{4, 5}, by simp, by simp⟩

@[simp, grind =]
lemma opticalPairPartition_clusters :
    opticalPairPartition.clusters = [{0, 1}, {2, 3}, {4, 5}] := rfl

/-- Orthogonal coordinate projection onto a cluster `C : Finset (Fin n)` in
`EuclideanSpace ℝ (Fin n)`. -/
def clusterProj {n : ℕ} (C : Finset (Fin n)) (v : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ if i ∈ C then v.ofLp i else 0)

lemma clusterProj_def {n : ℕ} (C : Finset (Fin n)) (v : EuclideanSpace ℝ (Fin n)) :
    clusterProj C v = WithLp.toLp 2 (fun i ↦ if i ∈ C then v.ofLp i else 0) := rfl

@[simp, grind =]
lemma clusterProj_ofLp {n : ℕ} (C : Finset (Fin n)) (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (clusterProj C v).ofLp i = if i ∈ C then v.ofLp i else 0 := rfl

lemma clusterProj_ofLp_of_mem {n : ℕ} {C : Finset (Fin n)} {i : Fin n} (hi : i ∈ C)
    (v : EuclideanSpace ℝ (Fin n)) : (clusterProj C v).ofLp i = v.ofLp i := by simp [hi]

lemma clusterProj_ofLp_of_notMem {n : ℕ} {C : Finset (Fin n)} {i : Fin n} (hi : i ∉ C)
    (v : EuclideanSpace ℝ (Fin n)) : (clusterProj C v).ofLp i = 0 := by simp [hi]

@[simp, grind =]
lemma clusterProj_empty {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) : clusterProj ∅ v = 0 := by
  ext i; simp

@[simp, grind =]
lemma clusterProj_univ {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    clusterProj Finset.univ v = v := by ext i; simp

@[simp, grind =]
lemma clusterProj_zero {n : ℕ} (C : Finset (Fin n)) :
    clusterProj C (0 : EuclideanSpace ℝ (Fin n)) = 0 := by ext i; simp

@[simp, grind =]
lemma clusterProj_add {n : ℕ} (C : Finset (Fin n)) (u v : EuclideanSpace ℝ (Fin n)) :
    clusterProj C (u + v) = clusterProj C u + clusterProj C v := by
  ext i; by_cases hi : i ∈ C <;> simp [hi]

@[simp, grind =]
lemma clusterProj_sub {n : ℕ} (C : Finset (Fin n)) (u v : EuclideanSpace ℝ (Fin n)) :
    clusterProj C (u - v) = clusterProj C u - clusterProj C v := by
  ext i; by_cases hi : i ∈ C <;> simp [hi]

@[simp, grind =]
lemma clusterProj_neg {n : ℕ} (C : Finset (Fin n)) (v : EuclideanSpace ℝ (Fin n)) :
    clusterProj C (-v) = -clusterProj C v := by
  ext i; by_cases hi : i ∈ C <;> simp [hi]

@[simp, grind =]
lemma clusterProj_smul {n : ℕ} (C : Finset (Fin n)) (t : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    clusterProj C (t • v) = t • clusterProj C v := by
  ext i; by_cases hi : i ∈ C <;> simp [hi]

lemma clusterProj_inter {n : ℕ} (C₁ C₂ : Finset (Fin n)) (v : EuclideanSpace ℝ (Fin n)) :
    clusterProj C₁ (clusterProj C₂ v) = clusterProj (C₁ ∩ C₂) v := by
  ext i; by_cases h₁ : i ∈ C₁ <;> by_cases h₂ : i ∈ C₂ <;> simp [h₁, h₂]

@[simp, grind =]
lemma clusterProj_idem {n : ℕ} (C : Finset (Fin n)) (v : EuclideanSpace ℝ (Fin n)) :
    clusterProj C (clusterProj C v) = clusterProj C v := by
  rw [clusterProj_inter, Finset.inter_self]

lemma clusterProj_eq_zero_of_disjoint {n : ℕ} {C₁ C₂ : Finset (Fin n)}
    (h : Disjoint C₁ C₂) (v : EuclideanSpace ℝ (Fin n)) :
    clusterProj C₁ (clusterProj C₂ v) = 0 := by
  rw [clusterProj_inter, Finset.disjoint_iff_inter_eq_empty.mp h, clusterProj_empty]

lemma clusterProj_add_compl {n : ℕ} (C : Finset (Fin n)) (v : EuclideanSpace ℝ (Fin n)) :
    clusterProj C v + clusterProj Cᶜ v = v := by
  ext i; by_cases hi : i ∈ C <;> simp [hi]

lemma inner_clusterProj_left {n : ℕ} (C : Finset (Fin n)) (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪clusterProj C u, v⟫_ℝ = ∑ i ∈ C, u.ofLp i * v.ofLp i := by
  rw [PiLp.inner_apply, ← Finset.sum_subset (Finset.subset_univ C)]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [RCLike.inner_apply, conj_trivial, clusterProj_ofLp_of_mem hi, mul_comm]
  · intro i _ hi
    rw [RCLike.inner_apply, conj_trivial, clusterProj_ofLp_of_notMem hi, mul_zero]

lemma inner_clusterProj_right {n : ℕ} (C : Finset (Fin n)) (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪u, clusterProj C v⟫_ℝ = ∑ i ∈ C, u.ofLp i * v.ofLp i := by
  rw [real_inner_comm, inner_clusterProj_left]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

lemma inner_clusterProj_comm {n : ℕ} (C : Finset (Fin n)) (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪clusterProj C u, v⟫_ℝ = ⟪u, clusterProj C v⟫_ℝ := by
  rw [inner_clusterProj_left, inner_clusterProj_right]

lemma inner_clusterProj_of_disjoint {n : ℕ} {C₁ C₂ : Finset (Fin n)}
    (h : Disjoint C₁ C₂) (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪clusterProj C₁ u, clusterProj C₂ v⟫_ℝ = 0 := by
  rw [inner_clusterProj_comm, clusterProj_eq_zero_of_disjoint h, inner_zero_right]

/-- Squared Euclidean norm `‖clusterProj C v‖ ^ 2 = ∑ i ∈ C, (v.ofLp i) ^ 2`. -/
lemma norm_clusterProj_sq {n : ℕ} (C : Finset (Fin n)) (v : EuclideanSpace ℝ (Fin n)) :
    ‖clusterProj C v‖ ^ 2 = ∑ i ∈ C, (v.ofLp i) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_clusterProj_left]
  exact Finset.sum_congr rfl fun i hi ↦ by rw [clusterProj_ofLp_of_mem hi, ← sq]

/-- Coordinate projection is nonexpansive: `‖clusterProj C v‖ ≤ ‖v‖`. -/
lemma norm_clusterProj_le {n : ℕ} (C : Finset (Fin n)) (v : EuclideanSpace ℝ (Fin n)) :
    ‖clusterProj C v‖ ≤ ‖v‖ := by
  have hsq : ‖clusterProj C v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [norm_clusterProj_sq, norm_sq_eq_sum_ofLp]
    exact Finset.sum_le_univ_sum_of_nonneg fun i ↦ sq_nonneg (v.ofLp i)
  nlinarith [norm_nonneg (clusterProj C v), norm_nonneg v]

/-- Continuous linear map wrapper around `clusterProj C`. -/
noncomputable def clusterProjCLM {n : ℕ} (C : Finset (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := clusterProj C
      map_add' := clusterProj_add C
      map_smul' := clusterProj_smul C }

@[simp, grind =]
lemma clusterProjCLM_apply {n : ℕ} (C : Finset (Fin n)) (v : EuclideanSpace ℝ (Fin n)) :
    clusterProjCLM C v = clusterProj C v := rfl

lemma isSymmetric_clusterProjCLM {n : ℕ} (C : Finset (Fin n)) :
    (clusterProjCLM C : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).IsSymmetric :=
  fun u v ↦ inner_clusterProj_comm C u v

lemma opNorm_clusterProjCLM_le_one {n : ℕ} (C : Finset (Fin n)) : ‖clusterProjCLM C‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound (clusterProjCLM C) zero_le_one fun v ↦ ?_
  rw [one_mul, clusterProjCLM_apply]; exact norm_clusterProj_le C v

/-- Orthogonal complement Pythagorean identity `‖clusterProj C v‖² + ‖clusterProj Cᶜ v‖² = ‖v‖²`. -/
theorem norm_clusterProj_sq_add_compl {n : ℕ} (C : Finset (Fin n))
    (v : EuclideanSpace ℝ (Fin n)) :
    ‖clusterProj C v‖ ^ 2 + ‖clusterProj Cᶜ v‖ ^ 2 = ‖v‖ ^ 2 := by
  rw [norm_clusterProj_sq, norm_clusterProj_sq, norm_sq_eq_sum_ofLp, Finset.sum_add_sum_compl]

/-- Pythagorean cluster-partition identity: summing `‖clusterProj C v‖ ^ 2` across all clusters
in `P : ClusterPartition n` recovers `‖v‖ ^ 2`. -/
theorem sum_norm_clusterProj_sq {n : ℕ} (P : ClusterPartition n)
    (v : EuclideanSpace ℝ (Fin n)) :
    (P.clusters.map (fun C ↦ ‖clusterProj C v‖ ^ 2)).sum = ‖v‖ ^ 2 := by
  have hpw : (P.clusters.toFinset : Set (Finset (Fin n))).PairwiseDisjoint id :=
    fun C₁ h₁ C₂ h₂ hne ↦ P.disjoint_of_mem (List.mem_toFinset.mp h₁) (List.mem_toFinset.mp h₂) hne
  have hbi := Finset.sum_biUnion (f := fun i ↦ (v.ofLp i) ^ 2) hpw
  dsimp only [id] at hbi
  rw [← List.sum_toFinset (fun C ↦ ‖clusterProj C v‖ ^ 2) P.nodup_clusters]
  simp_rw [norm_clusterProj_sq]
  rw [← hbi, P.biUnion_toFinset_eq_univ, norm_sq_eq_sum_ofLp]

/-- Partial coordinate overwrite `x[C] ← y[C]`, setting coordinates in `C` to `y` and retaining
coordinates outside `C` from `x`. -/
def clusterOverwrite {n : ℕ} (C : Finset (Fin n))
    (x y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ if i ∈ C then y.ofLp i else x.ofLp i)

lemma clusterOverwrite_def {n : ℕ} (C : Finset (Fin n)) (x y : EuclideanSpace ℝ (Fin n)) :
    clusterOverwrite C x y = WithLp.toLp 2 (fun i ↦ if i ∈ C then y.ofLp i else x.ofLp i) := rfl

@[simp, grind =]
lemma clusterOverwrite_apply {n : ℕ} (C : Finset (Fin n))
    (x y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (clusterOverwrite C x y).ofLp i = if i ∈ C then y.ofLp i else x.ofLp i := rfl

lemma clusterOverwrite_apply_of_mem {n : ℕ} {C : Finset (Fin n)} {i : Fin n} (hi : i ∈ C)
    (x y : EuclideanSpace ℝ (Fin n)) : (clusterOverwrite C x y).ofLp i = y.ofLp i := by simp [hi]

lemma clusterOverwrite_apply_of_notMem {n : ℕ} {C : Finset (Fin n)} {i : Fin n} (hi : i ∉ C)
    (x y : EuclideanSpace ℝ (Fin n)) : (clusterOverwrite C x y).ofLp i = x.ofLp i := by simp [hi]

@[simp, grind =]
lemma clusterOverwrite_empty {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    clusterOverwrite ∅ x y = x := by ext i; simp

@[simp, grind =]
lemma clusterOverwrite_univ {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    clusterOverwrite Finset.univ x y = y := by ext i; simp

@[simp, grind =]
lemma clusterOverwrite_self {n : ℕ} (C : Finset (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    clusterOverwrite C x x = x := by ext i; simp

@[simp, grind =]
lemma clusterOverwrite_overwrite_left {n : ℕ} (C : Finset (Fin n))
    (x y z : EuclideanSpace ℝ (Fin n)) :
    clusterOverwrite C (clusterOverwrite C x y) z = clusterOverwrite C x z := by
  ext i; by_cases hi : i ∈ C <;> simp [hi]

lemma clusterOverwrite_idem {n : ℕ} (C : Finset (Fin n)) (x y : EuclideanSpace ℝ (Fin n)) :
    clusterOverwrite C (clusterOverwrite C x y) y = clusterOverwrite C x y :=
  clusterOverwrite_overwrite_left C x y y

lemma clusterOverwrite_comm_of_disjoint {n : ℕ} {C₁ C₂ : Finset (Fin n)}
    (h : Disjoint C₁ C₂) (x y₁ y₂ : EuclideanSpace ℝ (Fin n)) :
    clusterOverwrite C₁ (clusterOverwrite C₂ x y₂) y₁ =
      clusterOverwrite C₂ (clusterOverwrite C₁ x y₁) y₂ := by
  ext i
  by_cases h₁ : i ∈ C₁
  · simp [h₁, Finset.disjoint_left.mp h h₁]
  · by_cases h₂ : i ∈ C₂ <;> simp [h₁, h₂]

lemma clusterOverwrite_union {n : ℕ} (C₁ C₂ : Finset (Fin n)) (x y : EuclideanSpace ℝ (Fin n)) :
    clusterOverwrite C₂ (clusterOverwrite C₁ x y) y = clusterOverwrite (C₁ ∪ C₂) x y := by
  ext i; by_cases h₁ : i ∈ C₁ <;> by_cases h₂ : i ∈ C₂ <;> simp [h₁, h₂]

@[simp, grind =]
lemma clusterOverwrite_sub_self {n : ℕ} (C : Finset (Fin n)) (x y : EuclideanSpace ℝ (Fin n)) :
    clusterOverwrite C x y - x = clusterProj C (y - x) := by
  ext i; by_cases hi : i ∈ C <;> simp [hi]

lemma norm_clusterOverwrite_sub {n : ℕ} (C : Finset (Fin n)) (x y : EuclideanSpace ℝ (Fin n)) :
    ‖clusterOverwrite C x y - x‖ = ‖clusterProj C (y - x)‖ := by
  rw [clusterOverwrite_sub_self]

/-- Sorts the clusters of `P` in descending order of the projected potential-step norm
`‖clusterProj C (xPot - xc)‖`. -/
noncomputable def sortClusters {n : ℕ} (P : ClusterPartition n)
    (xPot xc : EuclideanSpace ℝ (Fin n)) : List (Finset (Fin n)) :=
  P.clusters.mergeSort (fun C₁ C₂ ↦
    ‖clusterProj C₂ (xPot - xc)‖ ≤ ‖clusterProj C₁ (xPot - xc)‖)

lemma sortClusters_def {n : ℕ} (P : ClusterPartition n) (xPot xc : EuclideanSpace ℝ (Fin n)) :
    sortClusters P xPot xc =
      P.clusters.mergeSort (fun C₁ C₂ ↦
        ‖clusterProj C₂ (xPot - xc)‖ ≤ ‖clusterProj C₁ (xPot - xc)‖) := rfl

lemma perm_sortClusters {n : ℕ} (P : ClusterPartition n) (xPot xc : EuclideanSpace ℝ (Fin n)) :
    (sortClusters P xPot xc).Perm P.clusters := List.mergeSort_perm _ _

@[simp, grind =]
lemma length_sortClusters {n : ℕ} (P : ClusterPartition n) (xPot xc : EuclideanSpace ℝ (Fin n)) :
    (sortClusters P xPot xc).length = P.clusters.length := List.length_mergeSort _

@[simp, grind =]
lemma mem_sortClusters {n : ℕ} {P : ClusterPartition n}
    {xPot xc : EuclideanSpace ℝ (Fin n)} {C : Finset (Fin n)} :
    C ∈ sortClusters P xPot xc ↔ C ∈ P.clusters := (perm_sortClusters P xPot xc).mem_iff

lemma nodup_sortClusters {n : ℕ} (P : ClusterPartition n) (xPot xc : EuclideanSpace ℝ (Fin n)) :
    (sortClusters P xPot xc).Nodup :=
  (perm_sortClusters P xPot xc).nodup_iff.mpr P.nodup_clusters

lemma pairwise_disjoint_sortClusters {n : ℕ} (P : ClusterPartition n)
    (xPot xc : EuclideanSpace ℝ (Fin n)) :
    (sortClusters P xPot xc).Pairwise Disjoint :=
  P.pairwise_disjoint.perm (perm_sortClusters P xPot xc).symm fun h ↦ h.symm

lemma pairwise_ge_sortClusters {n : ℕ} (P : ClusterPartition n)
    (xPot xc : EuclideanSpace ℝ (Fin n)) :
    (sortClusters P xPot xc).Pairwise
      (fun C₁ C₂ ↦ ‖clusterProj C₂ (xPot - xc)‖ ≤ ‖clusterProj C₁ (xPot - xc)‖) := by
  have hp := List.pairwise_mergeSort
    (le := fun C₁ C₂ : Finset (Fin n) ↦
      decide (‖clusterProj C₂ (xPot - xc)‖ ≤ ‖clusterProj C₁ (xPot - xc)‖))
    (fun a b c hab hbc ↦ by simp only [decide_eq_true_eq] at hab hbc ⊢; exact le_trans hbc hab)
    (fun a b ↦ by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _)
    P.clusters
  simpa only [decide_eq_true_eq, sortClusters_def] using hp

@[simp, grind =]
lemma sortClusters_singleClusterPartition (n : ℕ) (hn : 0 < n)
    (xPot xc : EuclideanSpace ℝ (Fin n)) :
    sortClusters (singleClusterPartition n hn) xPot xc = [Finset.univ] := by simp [sortClusters]

lemma sortClusters_ne_nil {n : ℕ} (P : ClusterPartition n) (hn : 0 < n)
    (xPot xc : EuclideanSpace ℝ (Fin n)) : sortClusters P xPot xc ≠ [] := by
  intro hnil
  have hlen := length_sortClusters P xPot xc
  rw [hnil, List.length_nil] at hlen
  exact P.clusters_ne_nil hn (List.length_eq_zero_iff.mp hlen.symm)

/-- When `xPot ≠ xc` and `sortClusters P xPot xc = C₀ :: cs`, the leading cluster `C₀` has
strictly positive projected step norm `0 < ‖clusterProj C₀ (xPot - xc)‖`. -/
theorem pos_norm_of_sortClusters_eq_cons {n : ℕ} (P : ClusterPartition n)
    {xPot xc : EuclideanSpace ℝ (Fin n)} (hne : xPot ≠ xc)
    {C₀ : Finset (Fin n)} {cs : List (Finset (Fin n))}
    (hsort : sortClusters P xPot xc = C₀ :: cs) :
    0 < ‖clusterProj C₀ (xPot - xc)‖ := by
  have hsq_pos : 0 < ‖xPot - xc‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  rw [← sum_norm_clusterProj_sq P (xPot - xc)] at hsq_pos
  have hex : ∃ C ∈ P.clusters, 0 < ‖clusterProj C (xPot - xc)‖ := by
    by_contra! hall
    have hzero : (P.clusters.map (fun C ↦ ‖clusterProj C (xPot - xc)‖ ^ 2)).sum = 0 := by
      refine List.sum_eq_zero fun r hr ↦ ?_
      obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hr
      rw [le_antisymm (hall C hC) (norm_nonneg _), sq, zero_mul]
    linarith
  obtain ⟨C, hC, hC_pos⟩ := hex
  have hC_mem : C ∈ C₀ :: cs := by rwa [← hsort, mem_sortClusters]
  have hpw := pairwise_ge_sortClusters P xPot xc
  rw [hsort, List.pairwise_cons] at hpw
  rcases List.mem_cons.mp hC_mem with rfl | hmem_cs
  · exact hC_pos
  · exact hC_pos.trans_le (hpw.1 C hmem_cs)

/-- **Leading-cluster positivity**: if `0 < n` and `xPot ≠ xc`, the first cluster in
`sortClusters P xPot xc` has strictly positive projected step norm. -/
theorem pos_norm_head_sortClusters {n : ℕ} (P : ClusterPartition n) (hn : 0 < n)
    {xPot xc : EuclideanSpace ℝ (Fin n)} (hne : xPot ≠ xc) :
    0 < ‖clusterProj
      ((sortClusters P xPot xc).head (sortClusters_ne_nil P hn xPot xc)) (xPot - xc)‖ := by
  set l := sortClusters P xPot xc with hl
  obtain ⟨C₀, cs, hcons⟩ := List.exists_cons_of_ne_nil (sortClusters_ne_nil P hn xPot xc)
  simpa only [hcons, List.head_cons] using
    pos_norm_of_sortClusters_eq_cons P hne (hl.symm.trans hcons)

/-- Overwriting `xc` on the leading sorted cluster by `xPot` strictly moves away from `xc`
whenever `xPot ≠ xc`. -/
theorem clusterOverwrite_head_sortClusters_ne {n : ℕ} (P : ClusterPartition n) (hn : 0 < n)
    {xPot xc : EuclideanSpace ℝ (Fin n)} (hne : xPot ≠ xc) :
    clusterOverwrite
      ((sortClusters P xPot xc).head (sortClusters_ne_nil P hn xPot xc)) xc xPot ≠ xc := by
  intro heq
  have hpos := pos_norm_head_sortClusters P hn hne
  have hzero : ‖clusterProj
      ((sortClusters P xPot xc).head (sortClusters_ne_nil P hn xPot xc)) (xPot - xc)‖ = 0 := by
    rw [← norm_clusterOverwrite_sub, heq, sub_self, norm_zero]
  linarith

/-! ### Parameter-Change Cost Metric and Speedup Factor -/

/-- Number of coordinates at which `x` and `y` differ. -/
noncomputable def changedCoordCount {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) : ℕ :=
  (Finset.univ.filter (fun i : Fin n ↦ x.ofLp i ≠ y.ofLp i)).card

lemma changedCoordCount_def {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    changedCoordCount x y =
      (Finset.univ.filter (fun i : Fin n ↦ x.ofLp i ≠ y.ofLp i)).card := rfl

@[simp, grind =]
lemma changedCoordCount_self {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    changedCoordCount x x = 0 := by simp [changedCoordCount]

@[simp]
lemma changedCoordCount_eq_zero_iff {n : ℕ} {x y : EuclideanSpace ℝ (Fin n)} :
    changedCoordCount x y = 0 ↔ x = y := by
  rw [changedCoordCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  refine ⟨fun h ↦ ?_, ?_⟩
  · ext i; exact not_ne_iff.mp (h (Finset.mem_univ i))
  · rintro rfl i _; exact not_not.mpr rfl

lemma changedCoordCount_pos_iff {n : ℕ} {x y : EuclideanSpace ℝ (Fin n)} :
    0 < changedCoordCount x y ↔ x ≠ y := by
  rw [Nat.pos_iff_ne_zero, Ne, changedCoordCount_eq_zero_iff]

lemma changedCoordCount_comm {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    changedCoordCount x y = changedCoordCount y x := by
  rw [changedCoordCount_def, changedCoordCount_def]
  congr 1; ext i; simp [ne_comm]

lemma changedCoordCount_triangle {n : ℕ} (x y z : EuclideanSpace ℝ (Fin n)) :
    changedCoordCount x z ≤ changedCoordCount x y + changedCoordCount y z := by
  rw [changedCoordCount_def, changedCoordCount_def, changedCoordCount_def]
  have hsub : Finset.univ.filter (fun i : Fin n ↦ x.ofLp i ≠ z.ofLp i) ⊆
      Finset.univ.filter (fun i : Fin n ↦ x.ofLp i ≠ y.ofLp i) ∪
        Finset.univ.filter (fun i : Fin n ↦ y.ofLp i ≠ z.ofLp i) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hi ⊢
    by_contra! h; exact hi (h.1.trans h.2)
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

lemma changedCoordCount_le_dim {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    changedCoordCount x y ≤ n :=
  (Finset.card_filter_le _ _).trans_eq (Finset.card_fin n)

lemma changedCoordCount_eq_dim_of_forall_ne {n : ℕ} {x y : EuclideanSpace ℝ (Fin n)}
    (h : ∀ i : Fin n, x.ofLp i ≠ y.ofLp i) : changedCoordCount x y = n := by
  rw [changedCoordCount_def, Finset.filter_true_of_mem fun i _ ↦ h i, Finset.card_fin]

lemma changedCoordCount_clusterOverwrite_le_card {n : ℕ} (C : Finset (Fin n))
    (x y : EuclideanSpace ℝ (Fin n)) :
    changedCoordCount x (clusterOverwrite C x y) ≤ C.card := by
  rw [changedCoordCount_def]
  refine Finset.card_le_card fun i hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, clusterOverwrite_apply] at hi
  by_contra hnot; simp [hnot] at hi

lemma changedCoordCount_clusterOverwrite_pos_iff {n : ℕ} (C : Finset (Fin n))
    (x y : EuclideanSpace ℝ (Fin n)) :
    0 < changedCoordCount x (clusterOverwrite C x y) ↔ clusterProj C (y - x) ≠ 0 := by
  rw [changedCoordCount_pos_iff, ne_comm, ← sub_ne_zero, clusterOverwrite_sub_self]

/-- Number of clusters in `P` on which `x` and `y` differ. -/
noncomputable def changedClusterCount {n : ℕ} (P : ClusterPartition n)
    (x y : EuclideanSpace ℝ (Fin n)) : ℕ :=
  (P.clusters.toFinset.filter (fun C ↦ clusterProj C x ≠ clusterProj C y)).card

lemma changedClusterCount_def {n : ℕ} (P : ClusterPartition n)
    (x y : EuclideanSpace ℝ (Fin n)) :
    changedClusterCount P x y =
      (P.clusters.toFinset.filter (fun C ↦ clusterProj C x ≠ clusterProj C y)).card := rfl

@[simp, grind =]
lemma changedClusterCount_self {n : ℕ} (P : ClusterPartition n)
    (x : EuclideanSpace ℝ (Fin n)) : changedClusterCount P x x = 0 := by
  simp [changedClusterCount]

lemma changedClusterCount_comm {n : ℕ} (P : ClusterPartition n)
    (x y : EuclideanSpace ℝ (Fin n)) :
    changedClusterCount P x y = changedClusterCount P y x := by
  rw [changedClusterCount_def, changedClusterCount_def]
  congr 1; ext C; simp [ne_comm]

lemma changedClusterCount_le_length {n : ℕ} (P : ClusterPartition n)
    (x y : EuclideanSpace ℝ (Fin n)) :
    changedClusterCount P x y ≤ P.clusters.length :=
  (Finset.card_filter_le _ _).trans (List.toFinset_card_le P.clusters)

/-- On `coordClusterPartition n`, cluster-change count coincides with coordinate-change count. -/
theorem changedClusterCount_coordClusterPartition {n : ℕ}
    (x y : EuclideanSpace ℝ (Fin n)) :
    changedClusterCount (coordClusterPartition n) x y = changedCoordCount x y := by
  symm
  rw [changedClusterCount_def, changedCoordCount_def]
  refine Finset.card_bij (fun k _ ↦ ({k} : Finset (Fin n))) ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    rw [Finset.mem_filter, List.mem_toFinset]
    refine ⟨List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩, fun heq ↦ hk ?_⟩
    simpa using congr_arg (fun v ↦ v.ofLp k) heq
  · intro k₁ _ k₂ _ heq
    exact Finset.singleton_injective heq
  · intro C hC
    rw [Finset.mem_filter, List.mem_toFinset, coordClusterPartition_clusters, List.mem_map] at hC
    obtain ⟨⟨k, _, rfl⟩, hne⟩ := hC
    refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, fun hk ↦ hne ?_⟩, rfl⟩
    ext i
    by_cases hi : i = k
    · subst hi; simp [hk]
    · simp [hi]

/-- Overwriting a single cluster `C ∈ P.clusters` modifies at most one cluster in `P`. -/
theorem changedClusterCount_clusterOverwrite_le_one {n : ℕ} (P : ClusterPartition n)
    {C : Finset (Fin n)} (hC : C ∈ P.clusters) (x y : EuclideanSpace ℝ (Fin n)) :
    changedClusterCount P x (clusterOverwrite C x y) ≤ 1 := by
  rw [changedClusterCount_def]
  have hsub : P.clusters.toFinset.filter
      (fun C' ↦ clusterProj C' x ≠ clusterProj C' (clusterOverwrite C x y)) ⊆ {C} := by
    intro C' hC'
    simp only [Finset.mem_filter, List.mem_toFinset] at hC'
    rw [Finset.mem_singleton]
    by_contra hne
    have hdisj : Disjoint C' C := P.disjoint_of_mem hC'.1 hC hne
    apply hC'.2; ext i
    by_cases hi : i ∈ C'
    · simp [hi, Finset.disjoint_left.mp hdisj hi]
    · simp [hi]
  exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton C)

/-- Cumulative number of coordinate changes along a sequential trace `[x₀, x₁, ..., xₘ]` of
evaluated points. -/
noncomputable def traceCoordChanges {n : ℕ} : List (EuclideanSpace ℝ (Fin n)) → ℕ
  | [] => 0
  | [_] => 0
  | x :: y :: rest => changedCoordCount x y + traceCoordChanges (y :: rest)

@[simp, grind =]
lemma traceCoordChanges_nil {n : ℕ} :
    traceCoordChanges ([] : List (EuclideanSpace ℝ (Fin n))) = 0 := rfl

@[simp, grind =]
lemma traceCoordChanges_singleton {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    traceCoordChanges [x] = 0 := rfl

@[simp, grind =]
lemma traceCoordChanges_cons_cons {n : ℕ} (x y : EuclideanSpace ℝ (Fin n))
    (rest : List (EuclideanSpace ℝ (Fin n))) :
    traceCoordChanges (x :: y :: rest) = changedCoordCount x y + traceCoordChanges (y :: rest) :=
  rfl

lemma traceCoordChanges_pair {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    traceCoordChanges [x, y] = changedCoordCount x y := by simp

lemma traceCoordChanges_append_cons {n : ℕ}
    (xs : List (EuclideanSpace ℝ (Fin n))) (y : EuclideanSpace ℝ (Fin n))
    (ys : List (EuclideanSpace ℝ (Fin n))) :
    traceCoordChanges (xs ++ y :: ys) =
      traceCoordChanges (xs ++ [y]) + traceCoordChanges (y :: ys) := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    cases rest with
    | nil => simp
    | cons z tail =>
      simp only [List.cons_append, traceCoordChanges_cons_cons]
      rw [← List.cons_append, ih, List.cons_append, add_assoc]

/-- Parameter-change speedup factor `(origChanges : ℝ) / (clusterChanges : ℝ)`. Defaults to `0`
when `clusterChanges = 0`; use `one_lt_speedupFactor_iff` with `0 < clusterChanges`. -/
noncomputable def speedupFactor (origChanges clusterChanges : ℕ) : ℝ :=
  (origChanges : ℝ) / (clusterChanges : ℝ)

lemma speedupFactor_def (origChanges clusterChanges : ℕ) :
    speedupFactor origChanges clusterChanges = (origChanges : ℝ) / (clusterChanges : ℝ) := rfl

lemma speedupFactor_nonneg (origChanges clusterChanges : ℕ) :
    0 ≤ speedupFactor origChanges clusterChanges := by
  rw [speedupFactor_def]; positivity

lemma one_lt_speedupFactor_iff {origChanges clusterChanges : ℕ} (hpos : 0 < clusterChanges) :
    1 < speedupFactor origChanges clusterChanges ↔ clusterChanges < origChanges := by
  rw [speedupFactor_def, one_lt_div (Nat.cast_pos.mpr hpos), Nat.cast_lt]

lemma one_le_speedupFactor_iff {origChanges clusterChanges : ℕ} (hpos : 0 < clusterChanges) :
    1 ≤ speedupFactor origChanges clusterChanges ↔ clusterChanges ≤ origChanges := by
  rw [speedupFactor_def, one_le_div (Nat.cast_pos.mpr hpos), Nat.cast_le]

/-! ### Remaining-Coordinates Subspace Trust-Region Reduction -/

/-- Subspace trust-region feasible set of vectors in `Metric.closedBall xc R` whose already
updated coordinates `F` are fixed to `xCur`. -/
def subspaceFeasibleSet {n : ℕ} (xc xCur : EuclideanSpace ℝ (Fin n)) (R : ℝ)
    (F : Finset (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ Metric.closedBall xc R | ∀ i ∈ F, x.ofLp i = xCur.ofLp i}

lemma subspaceFeasibleSet_def {n : ℕ} (xc xCur : EuclideanSpace ℝ (Fin n)) (R : ℝ)
    (F : Finset (Fin n)) :
    subspaceFeasibleSet xc xCur R F =
      {x ∈ Metric.closedBall xc R | ∀ i ∈ F, x.ofLp i = xCur.ofLp i} := rfl

@[simp, grind =]
lemma mem_subspaceFeasibleSet_iff {n : ℕ} {xc xCur x : EuclideanSpace ℝ (Fin n)}
    {R : ℝ} {F : Finset (Fin n)} :
    x ∈ subspaceFeasibleSet xc xCur R F ↔
      x ∈ Metric.closedBall xc R ∧ ∀ i ∈ F, x.ofLp i = xCur.ofLp i := Iff.rfl

/-- Modified trust-region radius `√(R² - ‖clusterProj F (xCur - xc)‖²)` for optimizing over
the remaining unfixed coordinates `Fᶜ`. -/
noncomputable def modifiedTRRadius {n : ℕ} (xc xCur : EuclideanSpace ℝ (Fin n)) (R : ℝ)
    (F : Finset (Fin n)) : ℝ :=
  Real.sqrt (R ^ 2 - ‖clusterProj F (xCur - xc)‖ ^ 2)

lemma modifiedTRRadius_def {n : ℕ} (xc xCur : EuclideanSpace ℝ (Fin n)) (R : ℝ)
    (F : Finset (Fin n)) :
    modifiedTRRadius xc xCur R F = Real.sqrt (R ^ 2 - ‖clusterProj F (xCur - xc)‖ ^ 2) := rfl

lemma modifiedTRRadius_nonneg {n : ℕ} (xc xCur : EuclideanSpace ℝ (Fin n)) (R : ℝ)
    (F : Finset (Fin n)) : 0 ≤ modifiedTRRadius xc xCur R F := Real.sqrt_nonneg _

lemma modifiedTRRadius_empty {n : ℕ} (xc xCur : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 ≤ R) :
    modifiedTRRadius xc xCur R ∅ = R := by
  rw [modifiedTRRadius_def, clusterProj_empty, norm_zero]; simp [Real.sqrt_sq hR]

lemma sq_modifiedTRRadius {n : ℕ} {xc xCur : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    {F : Finset (Fin n)} (hF : ‖clusterProj F (xCur - xc)‖ ≤ R) :
    (modifiedTRRadius xc xCur R F) ^ 2 = R ^ 2 - ‖clusterProj F (xCur - xc)‖ ^ 2 := by
  rw [modifiedTRRadius_def, Real.sq_sqrt]
  have hpow := pow_le_pow_left₀ (norm_nonneg _) hF 2
  linarith

lemma modifiedTRRadius_le {n : ℕ} (xc xCur : EuclideanSpace ℝ (Fin n)) {R : ℝ}
    (hR : 0 ≤ R) (F : Finset (Fin n)) : modifiedTRRadius xc xCur R F ≤ R := by
  rw [modifiedTRRadius_def]
  exact (Real.sqrt_le_sqrt (sub_le_self _ (sq_nonneg _))).trans_eq (Real.sqrt_sq hR)

/-- Base point feasibility: when `‖clusterProj F (xCur - xc)‖ ≤ R`, setting the coordinates in `F`
to `xCur` and all remaining coordinates to `xc` yields a point in `subspaceFeasibleSet`. -/
theorem clusterOverwrite_mem_subspaceFeasibleSet {n : ℕ}
    {xc xCur : EuclideanSpace ℝ (Fin n)} {R : ℝ} {F : Finset (Fin n)}
    (hF : ‖clusterProj F (xCur - xc)‖ ≤ R) :
    clusterOverwrite F xc xCur ∈ subspaceFeasibleSet xc xCur R F := by
  refine ⟨?_, fun i hi ↦ clusterOverwrite_apply_of_mem hi xc xCur⟩
  rw [mem_closedBall_iff_norm, norm_clusterOverwrite_sub]; exact hF

/-- Nonemptiness of `subspaceFeasibleSet xc xCur R F` whenever
`‖clusterProj F (xCur - xc)‖ ≤ R`. -/
theorem nonempty_subspaceFeasibleSet {n : ℕ}
    {xc xCur : EuclideanSpace ℝ (Fin n)} {R : ℝ} {F : Finset (Fin n)}
    (hF : ‖clusterProj F (xCur - xc)‖ ≤ R) :
    (subspaceFeasibleSet xc xCur R F).Nonempty :=
  ⟨clusterOverwrite F xc xCur, clusterOverwrite_mem_subspaceFeasibleSet hF⟩

/-- **Subspace trust-region ball reduction**: for any `x` whose coordinates on `F` agree with
`xCur`, `x ∈ Metric.closedBall xc R` if and only if the remaining-coordinates step
`clusterProj Fᶜ (x - xc)` lies within `modifiedTRRadius xc xCur R F`. -/
theorem mem_subspaceFeasibleSet_iff_norm_compl_le {n : ℕ}
    {xc xCur x : EuclideanSpace ℝ (Fin n)} {R : ℝ} {F : Finset (Fin n)}
    (hF : ‖clusterProj F (xCur - xc)‖ ≤ R)
    (hxF : ∀ i ∈ F, x.ofLp i = xCur.ofLp i) :
    x ∈ Metric.closedBall xc R ↔
      ‖clusterProj Fᶜ (x - xc)‖ ≤ modifiedTRRadius xc xCur R F := by
  have hR : 0 ≤ R := (norm_nonneg _).trans hF
  have hproj_eq : clusterProj F (x - xc) = clusterProj F (xCur - xc) := by
    ext i; by_cases hi : i ∈ F <;> simp [hi, hxF]
  have hpyth : ‖x - xc‖ ^ 2 = ‖clusterProj F (xCur - xc)‖ ^ 2 + ‖clusterProj Fᶜ (x - xc)‖ ^ 2 := by
    rw [← norm_clusterProj_sq_add_compl F (x - xc), hproj_eq]
  have hsq_rad := sq_modifiedTRRadius hF
  have hrad_nonneg : 0 ≤ modifiedTRRadius xc xCur R F := modifiedTRRadius_nonneg xc xCur R F
  rw [mem_closedBall_iff_norm]
  constructor
  · intro hxR
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hxR 2
    have hrem_sq : ‖clusterProj Fᶜ (x - xc)‖ ^ 2 ≤ (modifiedTRRadius xc xCur R F) ^ 2 := by
      linarith
    nlinarith [norm_nonneg (clusterProj Fᶜ (x - xc))]
  · intro hrem
    have hrem_sq := pow_le_pow_left₀ (norm_nonneg _) hrem 2
    have hsq : ‖x - xc‖ ^ 2 ≤ R ^ 2 := by linarith
    nlinarith [norm_nonneg (x - xc)]

/-- **Exact quadratic model reduction on the remaining coordinates**: for any `x` agreeing with
`xCur` on `F`, writing `sRem = clusterProj Fᶜ (x - q.xc)` and
`xBase = clusterOverwrite F q.xc xCur`, `q.eval x` reduces to a quadratic model in `sRem` alone. -/
theorem eval_eq_reduced_on_subspace {n : ℕ} (q : CenteredQuadPoly n)
    {xCur x : EuclideanSpace ℝ (Fin n)} {F : Finset (Fin n)}
    (hxF : ∀ i ∈ F, x.ofLp i = xCur.ofLp i) :
    q.eval x =
      q.eval (clusterOverwrite F q.xc xCur) +
        ⟪clusterProj Fᶜ (q.g + hessCLM q.H (clusterProj F (xCur - q.xc))),
          clusterProj Fᶜ (x - q.xc)⟫_ℝ +
        (1 / 2 : ℝ) * ⟪clusterProj Fᶜ (x - q.xc),
          hessCLM q.H (clusterProj Fᶜ (x - q.xc))⟫_ℝ := by
  set xBase : EuclideanSpace ℝ (Fin n) := clusterOverwrite F q.xc xCur
  set sRem : EuclideanSpace ℝ (Fin n) := clusterProj Fᶜ (x - q.xc)
  have hsub_base : x - xBase = sRem := by
    ext i; by_cases hi : i ∈ F <;> simp [xBase, sRem, hi, hxF]
  have hdiff := q.eval_diff_eq x xBase
  rw [hsub_base, clusterOverwrite_sub_self F q.xc xCur] at hdiff
  have hsRem_idem : clusterProj Fᶜ sRem = sRem := clusterProj_idem Fᶜ (x - q.xc)
  have hproj_inner :
      ⟪q.g + hessCLM q.H (clusterProj F (xCur - q.xc)), sRem⟫_ℝ =
        ⟪clusterProj Fᶜ (q.g + hessCLM q.H (clusterProj F (xCur - q.xc))), sRem⟫_ℝ := by
    conv_lhs => rw [← hsRem_idem]
    rw [← inner_clusterProj_comm]
  linarith

/-- Compactness of `subspaceFeasibleSet xc xCur R F` in `EuclideanSpace ℝ (Fin n)`. -/
theorem isCompact_subspaceFeasibleSet {n : ℕ} (xc xCur : EuclideanSpace ℝ (Fin n))
    (R : ℝ) (F : Finset (Fin n)) : IsCompact (subspaceFeasibleSet xc xCur R F) := by
  have hclosed_fixed :
      IsClosed {x : EuclideanSpace ℝ (Fin n) | ∀ i ∈ F, x.ofLp i = xCur.ofLp i} := by
    have heq : {x : EuclideanSpace ℝ (Fin n) | ∀ i ∈ F, x.ofLp i = xCur.ofLp i} =
        ⋂ i ∈ F, {x : EuclideanSpace ℝ (Fin n) | x.ofLp i = xCur.ofLp i} := by ext x; simp
    rw [heq]
    exact isClosed_biInter fun i _ ↦
      isClosed_eq ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)) continuous_const
  exact (isCompact_closedBall xc R).inter_right hclosed_fixed

/-- Existence of a global minimizer of `q.eval` on `subspaceFeasibleSet q.xc xCur R F` whenever
nonempty. -/
theorem exists_isMinOn_subspaceFeasibleSet {n : ℕ} (q : CenteredQuadPoly n)
    (xCur : EuclideanSpace ℝ (Fin n)) (R : ℝ) (F : Finset (Fin n))
    (hne : (subspaceFeasibleSet q.xc xCur R F).Nonempty) :
    ∃ x ∈ subspaceFeasibleSet q.xc xCur R F,
      IsMinOn q.eval (subspaceFeasibleSet q.xc xCur R F) x :=
  (isCompact_subspaceFeasibleSet q.xc xCur R F).exists_isMinOn hne q.continuous_eval.continuousOn

/-- Global minimizer of `q.eval` over `subspaceFeasibleSet q.xc xCur R F` when nonempty,
defaulting to `clusterOverwrite F q.xc xCur` otherwise. -/
noncomputable def subspaceTRMinimizer {n : ℕ} (q : CenteredQuadPoly n)
    (xCur : EuclideanSpace ℝ (Fin n)) (R : ℝ) (F : Finset (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  @dite _ ((subspaceFeasibleSet q.xc xCur R F).Nonempty) (Classical.propDecidable _)
    (fun hne ↦ (exists_isMinOn_subspaceFeasibleSet q xCur R F hne).choose)
    (fun _ ↦ clusterOverwrite F q.xc xCur)

lemma subspaceTRMinimizer_def {n : ℕ} (q : CenteredQuadPoly n)
    (xCur : EuclideanSpace ℝ (Fin n)) (R : ℝ) (F : Finset (Fin n)) :
    subspaceTRMinimizer q xCur R F =
      @dite _ ((subspaceFeasibleSet q.xc xCur R F).Nonempty) (Classical.propDecidable _)
        (fun hne ↦ (exists_isMinOn_subspaceFeasibleSet q xCur R F hne).choose)
        (fun _ ↦ clusterOverwrite F q.xc xCur) := rfl

/-- Unconditional coordinate preservation: `subspaceTRMinimizer` always retains `xCur` on `F`. -/
@[simp, grind =]
theorem subspaceTRMinimizer_fixed_coords {n : ℕ} (q : CenteredQuadPoly n)
    (xCur : EuclideanSpace ℝ (Fin n)) (R : ℝ) (F : Finset (Fin n)) {i : Fin n} (hi : i ∈ F) :
    (subspaceTRMinimizer q xCur R F).ofLp i = xCur.ofLp i := by
  rw [subspaceTRMinimizer_def]
  by_cases hne : (subspaceFeasibleSet q.xc xCur R F).Nonempty
  · rw [dite_eq_left_of_eq_true (eq_true hne)]
    exact (exists_isMinOn_subspaceFeasibleSet q xCur R F hne).choose_spec.1.2 i hi
  · rw [dite_eq_right_of_eq_false (eq_false hne)]
    exact clusterOverwrite_apply_of_mem hi q.xc xCur

/-- Feasibility of `subspaceTRMinimizer` whenever `‖clusterProj F (xCur - q.xc)‖ ≤ R`. -/
theorem subspaceTRMinimizer_mem {n : ℕ} (q : CenteredQuadPoly n)
    {xCur : EuclideanSpace ℝ (Fin n)} {R : ℝ} {F : Finset (Fin n)}
    (hF : ‖clusterProj F (xCur - q.xc)‖ ≤ R) :
    subspaceTRMinimizer q xCur R F ∈ subspaceFeasibleSet q.xc xCur R F := by
  have hne := nonempty_subspaceFeasibleSet hF
  rw [subspaceTRMinimizer_def, dite_eq_left_of_eq_true (eq_true hne)]
  exact (exists_isMinOn_subspaceFeasibleSet q xCur R F hne).choose_spec.1

/-- Global optimality of `subspaceTRMinimizer` on `subspaceFeasibleSet q.xc xCur R F` whenever
`‖clusterProj F (xCur - q.xc)‖ ≤ R`. -/
theorem isMinOn_subspaceTRMinimizer {n : ℕ} (q : CenteredQuadPoly n)
    {xCur : EuclideanSpace ℝ (Fin n)} {R : ℝ} {F : Finset (Fin n)}
    (hF : ‖clusterProj F (xCur - q.xc)‖ ≤ R) :
    IsMinOn q.eval (subspaceFeasibleSet q.xc xCur R F) (subspaceTRMinimizer q xCur R F) := by
  have hne := nonempty_subspaceFeasibleSet hF
  rw [subspaceTRMinimizer_def, dite_eq_left_of_eq_true (eq_true hne)]
  exact (exists_isMinOn_subspaceFeasibleSet q xCur R F hne).choose_spec.2

/-- `subspaceTRMinimizer` achieves a quadratic model value at most that of the base point
`clusterOverwrite F q.xc xCur` whenever `‖clusterProj F (xCur - q.xc)‖ ≤ R`. -/
theorem eval_subspaceTRMinimizer_le_clusterOverwrite {n : ℕ} (q : CenteredQuadPoly n)
    {xCur : EuclideanSpace ℝ (Fin n)} {R : ℝ} {F : Finset (Fin n)}
    (hF : ‖clusterProj F (xCur - q.xc)‖ ≤ R) :
    q.eval (subspaceTRMinimizer q xCur R F) ≤ q.eval (clusterOverwrite F q.xc xCur) :=
  isMinOn_subspaceTRMinimizer q hF (clusterOverwrite_mem_subspaceFeasibleSet hF)

end Papers.arxiv_2606_20498
