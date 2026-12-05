module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao-Tian Wu, "A singular profile for the
   relativistic heat cost and the special Lagrangian curvature equation", arXiv:2607.26970,
   https://arxiv.org/abs/2607.26970. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.EReal.Operations
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.Algebra.Module.Determinant
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.Topology.Semicontinuity.Defs
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Preliminaries for the Relativistic Heat Cost Optimal Transport Equation

This module establishes the foundational coordinate splitting, $C^{1,\alpha}$ Hölder regularity
interface, and optimal-transport preliminaries for the relativistic heat cost in Lean with standard
axioms.

## Main declarations

* `Papers.arxiv_2607_26970.spatialPart`, `Papers.arxiv_2607_26970.timeCoord`,
  `Papers.arxiv_2607_26970.joinCoords`: Euclidean coordinate splitting $x = (x', t)$ on
  $\mathbb{R}^n \cong \mathbb{R}^{n-1} \times \mathbb{R}$, together with the linear isometry
  equivalence `splitCoordsLIE`, measure-preserving equivalence `splitCoordsMeasurableEquiv`, and
  Tonelli time-slicing formula `volume_eq_lintegral_timeSlice`.
* `Papers.arxiv_2607_26970.IsC1HolderOn`: $C^{1,\alpha}$ Hölder regularity on a subset of
  $\mathbb{R}^n$, with Fréchet-derivative and `HolderOnWith` characterizations.
* `Papers.arxiv_2607_26970.relativisticCost`, `Papers.arxiv_2607_26970.IsCLinear`,
  `Papers.arxiv_2607_26970.IsCSupportAt`, `Papers.arxiv_2607_26970.IsCConvexOn`: the
  relativistic transport cost $c(x, y) = \sqrt{a^2 - |x - y|^2}$ for $|x - y| < a$ (and $-\infty$
  otherwise), $c$-linear functions, $c$-supports, and $c$-convexity.
* `Papers.arxiv_2607_26970.cNormalSet`, `Papers.arxiv_2607_26970.cNormalMap`,
  `Papers.arxiv_2607_26970.cNormalSet_eq_singleton_cNormalMap`: the set-valued $c$-normal map
  $T_\varphi$ and its single-valued explicit formula $x + \frac{a \nabla \varphi(x)}{\sqrt{1 +
  |\nabla \varphi(x)|^2}}$ on differentiable $c$-convex potentials.
* `Papers.arxiv_2607_26970.mongeAmpereMeasure`,
  `Papers.arxiv_2607_26970.IsGeneralizedSolution`,
  `Papers.arxiv_2607_26970.hessianMatrix`, `Papers.arxiv_2607_26970.otPDEMatrix`,
  `Papers.arxiv_2607_26970.IsSmoothOTSolution`,
  `Papers.arxiv_2607_26970.cNormalMap_fderiv_det_eq_otPDEMatrix_det`: Aleksandrov generalized
  solutions $\mu_u = \lambda\,dx$, the classical prescribed-Jacobian PDE matrix, and the exact
  Jacobian determinant bridge $\det(D T_u) = \det(\mathrm{otPDEMatrix})$.
* `Papers.arxiv_2607_26970.sqrt_add_sq_sub_norm_add_sq_ge`: the Lorentzian reverse triangle
  inequality for $(p, v) \mapsto \sqrt{p^2 - |v|^2}$ on the forward cone $|v| \le p$.

## Source correspondence

* Section 1 (`\label{eq:cost}`, Notation):
  `relativisticCost`, `cNormalMap`, `otPDEMatrix`, `IsSmoothOTSolution`, `spatialPart`,
  `timeCoord`, `joinCoords`, `IsC1HolderOn`.
* Section 2.1: `IsCLinear`, `IsCSupportAt`, `IsCConvexOn`, `cNormalSet`,
  `cNormalSet_eq_singleton_cNormalMap`.
* Section 2.2: `mongeAmpereMeasure`,
  `IsGeneralizedSolution`.
* Section 2.3:
  `sqrt_add_sq_sub_norm_add_sq_ge_of_nonneg`, `sqrt_add_sq_sub_norm_add_sq_ge`.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff Topology NNReal ENNReal RealInnerProductSpace

namespace Papers.arxiv_2607_26970

/-! ### Euclidean Coordinate Splitting $x = (x', t)$ -/

/-- Spatial projection $x \mapsto x' \in \mathbb{R}^{n-1}$ taking the first $n - 1$ coordinates of
$x \in \mathbb{R}^n$. -/
def spatialPart {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin (n - 1)) :=
  WithLp.toLp 2 (fun i : Fin (n - 1) ↦ x ⟨i.1, by omega⟩)

/-- Time coordinate $x \mapsto t \in \mathbb{R}$ taking the last coordinate $x_{n-1}$ of
$x \in \mathbb{R}^n$ when $n \ge 1$ (and $0$ when $n = 0$). -/
def timeCoord {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if h : 0 < n then x ⟨n - 1, Nat.sub_lt h Nat.zero_lt_one⟩ else 0

/-- Coordinate assembly $(x', t) \mapsto x \in \mathbb{R}^n$ placing $x' \in \mathbb{R}^{n-1}$ in
the first $n - 1$ coordinates and $t \in \mathbb{R}$ in the last coordinate. -/
def joinCoords {n : ℕ} (x' : EuclideanSpace ℝ (Fin (n - 1))) (t : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n ↦ if h : i.1 < n - 1 then x' ⟨i.1, h⟩ else t)

theorem spatialPart_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    spatialPart x = WithLp.toLp 2 (fun i : Fin (n - 1) ↦ x ⟨i.1, by omega⟩) := by rfl

theorem timeCoord_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    timeCoord x = if h : 0 < n then x ⟨n - 1, Nat.sub_lt h Nat.zero_lt_one⟩ else 0 := by rfl

theorem joinCoords_def {n : ℕ} (x' : EuclideanSpace ℝ (Fin (n - 1))) (t : ℝ) :
    joinCoords x' t =
      WithLp.toLp 2 (fun i : Fin n ↦ if h : i.1 < n - 1 then x' ⟨i.1, h⟩ else t) := by rfl

@[simp]
theorem spatialPart_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin (n - 1)) :
    spatialPart x i = x ⟨i.1, by omega⟩ := by rfl

theorem timeCoord_of_pos {n : ℕ} (hn : 0 < n) (x : EuclideanSpace ℝ (Fin n)) :
    timeCoord x = x ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ := by simp [timeCoord, hn]

theorem joinCoords_apply_of_lt {n : ℕ} (x' : EuclideanSpace ℝ (Fin (n - 1))) (t : ℝ)
    {i : Fin n} (hi : i.1 < n - 1) :
    joinCoords x' t i = x' ⟨i.1, hi⟩ := by simp [joinCoords, hi]

theorem joinCoords_apply_of_ge {n : ℕ} (x' : EuclideanSpace ℝ (Fin (n - 1))) (t : ℝ)
    {i : Fin n} (hi : n - 1 ≤ i.1) :
    joinCoords x' t i = t := by
  have hnot : ¬ i.1 < n - 1 := Nat.not_lt.mpr hi
  simp [joinCoords, hnot]

@[simp]
theorem spatialPart_joinCoords {n : ℕ} (x' : EuclideanSpace ℝ (Fin (n - 1))) (t : ℝ) :
    spatialPart (joinCoords x' t) = x' := by ext i; simp [spatialPart, joinCoords]

@[simp]
theorem timeCoord_joinCoords {n : ℕ} (hn : 1 ≤ n) (x' : EuclideanSpace ℝ (Fin (n - 1))) (t : ℝ) :
    timeCoord (joinCoords x' t) = t := by
  have hpos : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn
  rw [timeCoord_of_pos hpos, joinCoords_apply_of_ge _ _ le_rfl]

@[simp]
theorem joinCoords_spatialPart_timeCoord {n : ℕ} (hn : 1 ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    joinCoords (spatialPart x) (timeCoord x) = x := by
  have hpos : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn
  ext i
  by_cases hi : i.1 < n - 1
  · rw [joinCoords_apply_of_lt _ _ hi, spatialPart_apply]
  · have hieq : i = ⟨n - 1, Nat.sub_lt hpos Nat.zero_lt_one⟩ := by
      ext; simp only; have hi2 := i.2; omega
    rw [joinCoords_apply_of_ge _ _ (Nat.not_lt.mp hi), timeCoord_of_pos hpos, hieq]

@[simp]
theorem spatialPart_zero {n : ℕ} : spatialPart (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  ext i; rfl

@[simp]
theorem timeCoord_zero {n : ℕ} : timeCoord (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  simp [timeCoord]

@[simp]
theorem joinCoords_zero_zero {n : ℕ} :
    joinCoords (0 : EuclideanSpace ℝ (Fin (n - 1))) 0 = (0 : EuclideanSpace ℝ (Fin n)) := by
  ext i; simp [joinCoords]

@[simp]
theorem spatialPart_add {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    spatialPart (x + y) = spatialPart x + spatialPart y := by ext i; rfl

@[simp]
theorem spatialPart_smul {n : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    spatialPart (c • x) = c • spatialPart x := by ext i; rfl

@[simp]
theorem spatialPart_neg {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    spatialPart (-x) = -spatialPart x := by ext i; rfl

@[simp]
theorem spatialPart_sub {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    spatialPart (x - y) = spatialPart x - spatialPart y := by ext i; rfl

@[simp]
theorem timeCoord_add {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    timeCoord (x + y) = timeCoord x + timeCoord y := by
  unfold timeCoord; split_ifs with h <;> simp

@[simp]
theorem timeCoord_smul {n : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    timeCoord (c • x) = c * timeCoord x := by
  unfold timeCoord; split_ifs with h <;> simp

@[simp]
theorem timeCoord_neg {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    timeCoord (-x) = -timeCoord x := by
  unfold timeCoord; split_ifs with h <;> simp

@[simp]
theorem timeCoord_sub {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    timeCoord (x - y) = timeCoord x - timeCoord y := by
  unfold timeCoord; split_ifs with h <;> simp

theorem joinCoords_add {n : ℕ} (x' y' : EuclideanSpace ℝ (Fin (n - 1))) (t s : ℝ) :
    joinCoords (x' + y') (t + s) = joinCoords x' t + joinCoords y' s := by
  ext i
  change (if h : i.1 < n - 1 then (x' + y') ⟨i.1, h⟩ else t + s) =
    (if h : i.1 < n - 1 then x' ⟨i.1, h⟩ else t) + (if h : i.1 < n - 1 then y' ⟨i.1, h⟩ else s)
  split_ifs <;> rfl

theorem joinCoords_smul {n : ℕ} (c : ℝ) (x' : EuclideanSpace ℝ (Fin (n - 1))) (t : ℝ) :
    joinCoords (c • x') (c * t) = c • joinCoords x' t := by
  ext i
  change (if h : i.1 < n - 1 then (c • x') ⟨i.1, h⟩ else c * t) =
    c * (if h : i.1 < n - 1 then x' ⟨i.1, h⟩ else t)
  split_ifs <;> rfl

theorem joinCoords_neg {n : ℕ} (x' : EuclideanSpace ℝ (Fin (n - 1))) (t : ℝ) :
    joinCoords (-x') (-t) = -joinCoords x' t := by
  ext i
  change (if h : i.1 < n - 1 then (-x') ⟨i.1, h⟩ else -t) =
    -(if h : i.1 < n - 1 then x' ⟨i.1, h⟩ else t)
  split_ifs <;> rfl

theorem joinCoords_sub {n : ℕ} (x' y' : EuclideanSpace ℝ (Fin (n - 1))) (t s : ℝ) :
    joinCoords (x' - y') (t - s) = joinCoords x' t - joinCoords y' s := by
  ext i
  change (if h : i.1 < n - 1 then (x' - y') ⟨i.1, h⟩ else t - s) =
    (if h : i.1 < n - 1 then x' ⟨i.1, h⟩ else t) - (if h : i.1 < n - 1 then y' ⟨i.1, h⟩ else s)
  split_ifs <;> rfl

/-- Orthogonal decomposition of the Euclidean inner product under $x = (x', t)$. -/
theorem inner_eq_spatialPart_add_timeCoord {n : ℕ} (hn : 1 ≤ n)
    (x y : EuclideanSpace ℝ (Fin n)) :
    inner ℝ x y = inner ℝ (spatialPart x) (spatialPart y) + timeCoord x * timeCoord y := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.mpr hn
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [Fin.sum_univ_castSucc, timeCoord_of_pos (Nat.succ_pos m), timeCoord_of_pos (Nat.succ_pos m)]
  have hsum : (∑ i : Fin m, y.ofLp i.castSucc * x.ofLp i.castSucc) =
      ∑ i : Fin m, (spatialPart y).ofLp i * (spatialPart x).ofLp i := rfl
  rw [hsum, mul_comm (y.ofLp (Fin.last m)) (x.ofLp (Fin.last m))]
  rfl

/-- Orthogonal decomposition of the squared Euclidean norm under $x = (x', t)$. -/
theorem norm_sq_eq_spatialPart_add_timeCoord {n : ℕ} (hn : 1 ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ ^ 2 = ‖spatialPart x‖ ^ 2 + timeCoord x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    inner_eq_spatialPart_add_timeCoord hn x x, sq]

/-- Squared Euclidean norm of `joinCoords x' t`. -/
theorem norm_sq_joinCoords {n : ℕ} (hn : 1 ≤ n)
    (x' : EuclideanSpace ℝ (Fin (n - 1))) (t : ℝ) :
    ‖joinCoords x' t‖ ^ 2 = ‖x'‖ ^ 2 + t ^ 2 := by
  rw [norm_sq_eq_spatialPart_add_timeCoord hn, spatialPart_joinCoords, timeCoord_joinCoords hn]

/-- Euclidean inner product of two assembled vectors `joinCoords x' t` and `joinCoords y' s`. -/
theorem inner_joinCoords {n : ℕ} (hn : 1 ≤ n)
    (x' y' : EuclideanSpace ℝ (Fin (n - 1))) (t s : ℝ) :
    inner ℝ (joinCoords x' t) (joinCoords y' s) = inner ℝ x' y' + t * s := by
  rw [inner_eq_spatialPart_add_timeCoord hn, spatialPart_joinCoords, spatialPart_joinCoords,
    timeCoord_joinCoords hn, timeCoord_joinCoords hn]

/-- The spatial projection does not increase the Euclidean norm. -/
theorem norm_spatialPart_le {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ‖spatialPart x‖ ≤ ‖x‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hzero : spatialPart x = 0 := by
      ext i
      exact absurd i.2 (by omega)
    rw [hzero, norm_zero]
    exact norm_nonneg x
  · have hsq : ‖spatialPart x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [norm_sq_eq_spatialPart_add_timeCoord hn x]
      linarith [sq_nonneg (timeCoord x)]
    nlinarith [norm_nonneg (spatialPart x), norm_nonneg x]

/-- The magnitude of the time coordinate is bounded by the Euclidean norm. -/
theorem abs_timeCoord_le {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    |timeCoord x| ≤ ‖x‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [timeCoord]
  · have hsq : |timeCoord x| ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [sq_abs, norm_sq_eq_spatialPart_add_timeCoord hn x]
      linarith [sq_nonneg ‖spatialPart x‖]
    nlinarith [abs_nonneg (timeCoord x), norm_nonneg x]

/-- Spatial norm bound for points in the open ball $B_\eta(0)$. -/
theorem norm_spatialPart_lt_of_mem_ball {n : ℕ} {η : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) η) :
    ‖spatialPart x‖ < η :=
  (norm_spatialPart_le x).trans_lt (by simpa [dist_zero_right] using hx)

/-- Time-coordinate magnitude bound for points in the open ball $B_\eta(0)$. -/
theorem abs_timeCoord_lt_of_mem_ball {n : ℕ} {η : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) η) :
    |timeCoord x| < η :=
  (abs_timeCoord_le x).trans_lt (by simpa [dist_zero_right] using hx)

/-- Time-coordinate open-interval membership for points in the open ball $B_\eta(0)$. -/
theorem timeCoord_mem_Ioo_of_mem_ball {n : ℕ} {η : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) η) :
    timeCoord x ∈ Set.Ioo (-η) η :=
  abs_lt.mp (abs_timeCoord_lt_of_mem_ball hx)

/-- Time-coordinate closed-interval membership for points in the open ball $B_\eta(0)$. -/
theorem timeCoord_mem_Icc_of_mem_ball {n : ℕ} {η : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) η) :
    timeCoord x ∈ Set.Icc (-η) η :=
  Set.Ioo_subset_Icc_self (timeCoord_mem_Ioo_of_mem_ball hx)

/-- Characterization of open-ball membership for assembled coordinates $(x', t)$. -/
theorem joinCoords_mem_ball_iff {n : ℕ} (hn : 1 ≤ n) {η : ℝ} (hη : 0 < η)
    {x' : EuclideanSpace ℝ (Fin (n - 1))} {t : ℝ} :
    joinCoords x' t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) η ↔ ‖x'‖ ^ 2 + t ^ 2 < η ^ 2 := by
  rw [Metric.mem_ball, dist_zero_right, ← sq_lt_sq₀ (norm_nonneg _) hη.le, norm_sq_joinCoords hn]

/-- Linear isometry equivalence splitting $\mathbb{R}^n$ into the $\ell^2$-product
$\mathbb{R}^{n-1} \times_2 \mathbb{R}$ for $n \ge 1$. -/
def splitCoordsLIE {n : ℕ} (hn : 1 ≤ n) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ) where
  toFun x := WithLp.toLp 2 (spatialPart x, timeCoord x)
  invFun p := joinCoords p.ofLp.1 p.ofLp.2
  map_add' x y := by apply WithLp.ofLp_injective 2; ext <;> simp
  map_smul' c x := by apply WithLp.ofLp_injective 2; ext <;> simp
  left_inv x := joinCoords_spatialPart_timeCoord hn x
  right_inv p := by apply WithLp.ofLp_injective 2; ext <;> simp [hn]
  norm_map' x := by
    change ‖WithLp.toLp 2 (spatialPart x, timeCoord x)‖ = ‖x‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      Real.norm_eq_abs, sq_abs, norm_sq_eq_spatialPart_add_timeCoord hn]
    rfl

@[simp]
theorem splitCoordsLIE_apply {n : ℕ} (hn : 1 ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    splitCoordsLIE hn x = WithLp.toLp 2 (spatialPart x, timeCoord x) := by rfl

@[simp]
theorem splitCoordsLIE_symm_apply {n : ℕ} (hn : 1 ≤ n)
    (p : WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)) :
    (splitCoordsLIE hn).symm p = joinCoords p.ofLp.1 p.ofLp.2 := by rfl

/-- Continuous linear map wrapper for `spatialPart`. -/
def spatialPartCLM (n : ℕ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n - 1)) :=
  LinearMap.mkContinuous
    { toFun := spatialPart, map_add' := spatialPart_add, map_smul' := spatialPart_smul }
    1 (fun x ↦ by simpa using norm_spatialPart_le x)

@[simp]
theorem spatialPartCLM_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    spatialPartCLM n x = spatialPart x := by rfl

/-- Continuous linear map wrapper for `timeCoord`. -/
def timeCoordCLM (n : ℕ) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := timeCoord, map_add' := timeCoord_add, map_smul' := timeCoord_smul }
    1 (fun x ↦ by simpa [Real.norm_eq_abs] using abs_timeCoord_le x)

@[simp]
theorem timeCoordCLM_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    timeCoordCLM n x = timeCoord x := by rfl

/-- Continuous linear map wrapper for uncurried `joinCoords`. -/
def joinCoordsCLM (n : ℕ) :
    (EuclideanSpace ℝ (Fin (n - 1)) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.mkContinuous
    { toFun := fun p ↦ joinCoords p.1 p.2
      map_add' := fun p q ↦ joinCoords_add p.1 q.1 p.2 q.2
      map_smul' := fun c p ↦ joinCoords_smul c p.1 p.2 }
    2 (fun p ↦ by
      change ‖joinCoords p.1 p.2‖ ≤ 2 * ‖p‖
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · have hzero : joinCoords p.1 p.2 = 0 := by ext i; exact absurd i.2 (by omega)
        rw [hzero, norm_zero]; positivity
      · have h1 : ‖p.1‖ ≤ ‖p‖ := norm_fst_le p
        have h2 : |p.2| ≤ ‖p‖ := by simpa [Real.norm_eq_abs] using norm_snd_le p
        have hsq : ‖joinCoords p.1 p.2‖ ^ 2 ≤ (2 * ‖p‖) ^ 2 := by
          rw [norm_sq_joinCoords hn, ← sq_abs p.2]
          nlinarith [norm_nonneg p.1, abs_nonneg p.2, norm_nonneg p]
        nlinarith [norm_nonneg (joinCoords p.1 p.2), norm_nonneg p])

@[simp]
theorem joinCoordsCLM_apply {n : ℕ} (p : EuclideanSpace ℝ (Fin (n - 1)) × ℝ) :
    joinCoordsCLM n p = joinCoords p.1 p.2 := by rfl

theorem hasFDerivAt_spatialPart {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt spatialPart (spatialPartCLM n) x := (spatialPartCLM n).hasFDerivAt

theorem hasFDerivAt_timeCoord {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt timeCoord (timeCoordCLM n) x := (timeCoordCLM n).hasFDerivAt

theorem contDiff_spatialPart {n : ℕ} {k : WithTop ℕ∞} :
    ContDiff ℝ k (spatialPart (n := n)) := (spatialPartCLM n).contDiff

theorem contDiff_timeCoord {n : ℕ} {k : WithTop ℕ∞} :
    ContDiff ℝ k (timeCoord (n := n)) := (timeCoordCLM n).contDiff

theorem contDiff_joinCoords {n : ℕ} {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun p : EuclideanSpace ℝ (Fin (n - 1)) × ℝ ↦ joinCoords p.1 p.2) :=
  (joinCoordsCLM n).contDiff

theorem hasFDerivAt_joinCoords {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → EuclideanSpace ℝ (Fin (n - 1))} {f' : E →L[ℝ] EuclideanSpace ℝ (Fin (n - 1))}
    {g : E → ℝ} {g' : E →L[ℝ] ℝ} {x : E}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) :
    HasFDerivAt (fun y ↦ joinCoords (f y) (g y)) ((joinCoordsCLM n).comp (f'.prod g')) x :=
  (joinCoordsCLM n).hasFDerivAt.comp x (hf.prodMk hg)

/-! ### Measure-Preserving Coordinate Splitting and Tonelli Time-Slicing -/

/-- Measurable equivalence splitting $\mathbb{R}^n$ into $\mathbb{R}^{n-1} \times \mathbb{R}$ via
$x \mapsto (x', t)$ for $n \ge 1$. -/
def splitCoordsMeasurableEquiv {n : ℕ} (hn : 1 ≤ n) :
    EuclideanSpace ℝ (Fin n) ≃ᵐ EuclideanSpace ℝ (Fin (n - 1)) × ℝ :=
  (splitCoordsLIE hn).toMeasurableEquiv.trans
    (MeasurableEquiv.toLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)).symm

@[simp]
theorem splitCoordsMeasurableEquiv_apply {n : ℕ} (hn : 1 ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    splitCoordsMeasurableEquiv hn x = (spatialPart x, timeCoord x) := by rfl

@[simp]
theorem splitCoordsMeasurableEquiv_symm_apply {n : ℕ} (hn : 1 ≤ n)
    (p : EuclideanSpace ℝ (Fin (n - 1)) × ℝ) :
    (splitCoordsMeasurableEquiv hn).symm p = joinCoords p.1 p.2 := by rfl

/-- The coordinate splitting equivalence preserves Lebesgue volume for $n \ge 1$. -/
theorem measurePreserving_splitCoordsMeasurableEquiv {n : ℕ} (hn : 1 ≤ n) :
    MeasurePreserving (splitCoordsMeasurableEquiv hn) volume (volume.prod volume) :=
  (WithLp.volume_preserving_symm_measurableEquiv_toLp_prod
    (EuclideanSpace ℝ (Fin (n - 1))) ℝ).comp
    (LinearIsometryEquiv.measurePreserving (splitCoordsLIE hn))

/-- Every horizontal time-slice of a measurable set in $\mathbb{R}^n$ is measurable in
$\mathbb{R}^{n-1}$. -/
theorem measurableSet_timeSlice {n : ℕ} (hn : 1 ≤ n) {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS : MeasurableSet S) (t : ℝ) :
    MeasurableSet {x' : EuclideanSpace ℝ (Fin (n - 1)) | joinCoords x' t ∈ S} :=
  measurable_prodMk_right ((splitCoordsMeasurableEquiv hn).symm.measurable hS)

/-- The slice-volume function $t \mapsto |\{x' \in \mathbb{R}^{n-1} : (x', t) \in S\}|$ is
measurable for any measurable set $S \subseteq \mathbb{R}^n$. -/
theorem measurable_timeSlice {n : ℕ} (hn : 1 ≤ n) {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS : MeasurableSet S) :
    Measurable (fun t : ℝ ↦ volume {x' : EuclideanSpace ℝ (Fin (n - 1)) | joinCoords x' t ∈ S}) :=
  measurable_measure_prodMk_right ((splitCoordsMeasurableEquiv hn).symm.measurable hS)

/-- Tonelli horizontal slicing formula for Lebesgue volume on $\mathbb{R}^n$:
$|S| = \int_{\mathbb{R}} |\{x' \in \mathbb{R}^{n-1} : (x', t) \in S\}|\,dt$. -/
theorem volume_eq_lintegral_timeSlice {n : ℕ} (hn : 1 ≤ n) {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS : MeasurableSet S) :
    volume S =
      ∫⁻ t : ℝ, volume {x' : EuclideanSpace ℝ (Fin (n - 1)) | joinCoords x' t ∈ S} := by
  have hmp := (measurePreserving_splitCoordsMeasurableEquiv hn).symm
  have hS' : MeasurableSet ((splitCoordsMeasurableEquiv hn).symm ⁻¹' S) :=
    (splitCoordsMeasurableEquiv hn).symm.measurable hS
  rw [← hmp.map_eq, Measure.map_apply hmp.measurable hS, Measure.prod_apply_symm hS']
  rfl

/-- Homogeneous scaling of Lebesgue volume on $\mathbb{R}^m$ ($m \ge 1$) under non-negative scalar
multiplication $x' \mapsto c x'$, covering both $c > 0$ and the degenerate case $c = 0$. -/
theorem volume_smul_image_of_nonneg {m : ℕ} (hm : 1 ≤ m) {c : ℝ} (hc : 0 ≤ c)
    (S : Set (EuclideanSpace ℝ (Fin m))) :
    volume ((c • ·) '' S) = ENNReal.ofReal (c ^ m) * volume S := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · have hm_pos : 0 < m := Nat.lt_of_lt_of_le Nat.zero_lt_one hm
    rw [zero_pow hm_pos.ne', ENNReal.ofReal_zero, zero_mul]
    have hsub : ((0 : ℝ) • ·) '' S ⊆ ({0} : Set (EuclideanSpace ℝ (Fin m))) := by
      rintro _ ⟨x, _, rfl⟩
      simp
    have hfin : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) := by
      simpa [finrank_euclideanSpace] using hm_pos
    have : Nontrivial (EuclideanSpace ℝ (Fin m)) := Module.nontrivial_of_finrank_pos hfin
    exact measure_mono_null hsub (measure_singleton 0)
  · rw [Set.image_smul, Measure.addHaar_smul volume c S, finrank_euclideanSpace, Fintype.card_fin,
      abs_of_pos (pow_pos hc_pos m)]

/-! ### $C^{1,\alpha}$ Hölder Regularity Class -/

/-- A function $u : \mathbb{R}^n \to \mathbb{R}$ belongs to $C^{1,\alpha}(\Omega)$ if $u$ is $C^1$
on $\Omega$ and its gradient satisfies a uniform $\alpha$-Hölder bound on $\Omega$. -/
def IsC1HolderOn {n : ℕ} (α : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ContDiffOn ℝ 1 u Ω ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Ω, ∀ y ∈ Ω, ‖gradient u x - gradient u y‖ ≤ C * ‖x - y‖ ^ α

theorem isC1HolderOn_def {n : ℕ} (α : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsC1HolderOn α Ω u ↔
      ContDiffOn ℝ 1 u Ω ∧
        ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Ω, ∀ y ∈ Ω, ‖gradient u x - gradient u y‖ ≤ C * ‖x - y‖ ^ α :=
  Iff.rfl

/-- Equivalence of `IsC1HolderOn` with the $\alpha$-Hölder estimate written in terms of the
Fréchet derivative `fderiv ℝ u`. -/
theorem isC1HolderOn_iff_fderiv {n : ℕ} {α : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsC1HolderOn α Ω u ↔
      ContDiffOn ℝ 1 u Ω ∧
        ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Ω, ∀ y ∈ Ω, ‖fderiv ℝ u x - fderiv ℝ u y‖ ≤ C * ‖x - y‖ ^ α := by
  have hnorm : ∀ x y : EuclideanSpace ℝ (Fin n),
      ‖gradient u x - gradient u y‖ = ‖fderiv ℝ u x - fderiv ℝ u y‖ := fun x y ↦ by
    rw [gradient, gradient, ← map_sub]
    exact LinearIsometryEquiv.norm_map (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
      (fderiv ℝ u x - fderiv ℝ u y)
  simp_rw [IsC1HolderOn, hnorm]

/-- For $\alpha \ge 0$, `IsC1HolderOn α Ω u` is equivalent to $C^1$ regularity on $\Omega$
together with `HolderOnWith C α.toNNReal (gradient u) Ω` for some $C : \mathbb{R}_{\ge 0}$. -/
theorem isC1HolderOn_iff_holderOnWith {n : ℕ} {α : ℝ} (hα : 0 ≤ α)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsC1HolderOn α Ω u ↔
      ContDiffOn ℝ 1 u Ω ∧ ∃ C : ℝ≥0, HolderOnWith C α.toNNReal (gradient u) Ω := by
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨C, hC, hest⟩
    let Cnn : ℝ≥0 := ⟨C, hC⟩
    refine ⟨Cnn, fun x hx y hy ↦ ?_⟩
    have hCnn : (Cnn : ℝ≥0∞) = ENNReal.ofReal C := (ENNReal.ofReal_eq_coe_nnreal hC).symm
    rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, Real.coe_toNNReal α hα,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hα, hCnn, ← ENNReal.ofReal_mul hC]
    exact ENNReal.ofReal_le_ofReal (hest x hx y hy)
  · rintro ⟨C, hhold⟩
    refine ⟨C, C.coe_nonneg, fun x hx y hy ↦ ?_⟩
    have hd := hhold.dist_le hx hy
    simpa [dist_eq_norm, Real.coe_toNNReal α hα] using hd

/-- Restriction of $C^{1,\alpha}$ regularity to a smaller subset. -/
theorem IsC1HolderOn.mono {n : ℕ} {α : ℝ} {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsC1HolderOn α Ω₂ u) (hsub : Ω₁ ⊆ Ω₂) :
    IsC1HolderOn α Ω₁ u := by
  rcases hu with ⟨hc1, C, hC, hest⟩
  exact ⟨hc1.mono hsub, C, hC, fun x hx y hy ↦ hest x (hsub hx) y (hsub hy)⟩

/-- Coordinatewise Hölder bound extracted from `IsC1HolderOn`. -/
theorem IsC1HolderOn.abs_gradient_apply_sub_le {n : ℕ} {α : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsC1HolderOn α Ω u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Ω, ∀ y ∈ Ω, ∀ i : Fin n,
      |gradient u x i - gradient u y i| ≤ C * ‖x - y‖ ^ α := by
  rcases hu with ⟨_, C, hC, hest⟩
  refine ⟨C, hC, fun x hx y hy i ↦ ?_⟩
  have hi : |gradient u x i - gradient u y i| ≤ ‖gradient u x - gradient u y‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (gradient u x - gradient u y) i
  exact hi.trans (hest x hx y hy)

/-- Time-component gradient Hölder bound extracted from `IsC1HolderOn`. -/
theorem IsC1HolderOn.abs_timeCoord_gradient_sub_le {n : ℕ} {α : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsC1HolderOn α Ω u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Ω, ∀ y ∈ Ω,
      |timeCoord (gradient u x) - timeCoord (gradient u y)| ≤ C * ‖x - y‖ ^ α := by
  rcases hu with ⟨_, C, hC, hest⟩
  refine ⟨C, hC, fun x hx y hy ↦ ?_⟩
  rw [← timeCoord_sub]
  exact (abs_timeCoord_le _).trans (hest x hx y hy)

/-! ### Relativistic Cost, $c$-Convexity, and the $c$-Normal Map -/

/-- Relativistic transport cost $c(x, y) = \sqrt{a^2 - |x - y|^2}$ for $|x - y| < a$, extended by
$-\infty$ (`⊥ : EReal`) for $|x - y| \ge a$. -/
def relativisticCost {n : ℕ} (a : ℝ) (x y : EuclideanSpace ℝ (Fin n)) : EReal :=
  if ‖x - y‖ < a then (√(a ^ 2 - ‖x - y‖ ^ 2) : EReal) else ⊥

theorem relativisticCost_def {n : ℕ} (a : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    relativisticCost a x y = if ‖x - y‖ < a then (√(a ^ 2 - ‖x - y‖ ^ 2) : EReal) else ⊥ := by
  rfl

theorem relativisticCost_of_lt {n : ℕ} {a : ℝ} {x y : EuclideanSpace ℝ (Fin n)}
    (h : ‖x - y‖ < a) :
    relativisticCost a x y = (√(a ^ 2 - ‖x - y‖ ^ 2) : EReal) := by
  simp [relativisticCost, h]

theorem relativisticCost_of_le {n : ℕ} {a : ℝ} {x y : EuclideanSpace ℝ (Fin n)}
    (h : a ≤ ‖x - y‖) :
    relativisticCost a x y = ⊥ := by
  have hnot : ¬ ‖x - y‖ < a := not_lt.mpr h
  simp [relativisticCost, hnot]

theorem relativisticCost_symm {n : ℕ} (a : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    relativisticCost a x y = relativisticCost a y x := by
  simp [relativisticCost, norm_sub_rev]

@[simp]
theorem relativisticCost_self {n : ℕ} {a : ℝ} (ha : 0 < a) (x : EuclideanSpace ℝ (Fin n)) :
    relativisticCost a x x = (a : EReal) := by
  rw [relativisticCost_of_lt (by simpa using ha)]
  simp [Real.sqrt_sq ha.le]

theorem relativisticCost_ne_top {n : ℕ} (a : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    relativisticCost a x y ≠ ⊤ := by
  unfold relativisticCost
  split_ifs <;> simp

theorem relativisticCost_ne_bot_iff {n : ℕ} {a : ℝ} {x y : EuclideanSpace ℝ (Fin n)} :
    relativisticCost a x y ≠ ⊥ ↔ ‖x - y‖ < a := by
  unfold relativisticCost
  split_ifs with h <;> simp [h]

/-- A function $\ell : \mathbb{R}^n \to \mathbb{R} \cup \{\pm\infty\}$ is $c$-linear if
$\ell(x) = c(x, y) + b$ for some center $y \in \mathbb{R}^n$ and shift $b \in \mathbb{R}$. -/
def IsCLinear {n : ℕ} (a : ℝ) (ℓ : EuclideanSpace ℝ (Fin n) → EReal) : Prop :=
  ∃ (y : EuclideanSpace ℝ (Fin n)) (b : ℝ), ∀ x, ℓ x = relativisticCost a x y + (b : EReal)

theorem isCLinear_def {n : ℕ} (a : ℝ) (ℓ : EuclideanSpace ℝ (Fin n) → EReal) :
    IsCLinear a ℓ ↔
      ∃ (y : EuclideanSpace ℝ (Fin n)) (b : ℝ), ∀ x, ℓ x = relativisticCost a x y + (b : EReal) :=
  Iff.rfl

/-- A function $\ell$ is a $c$-support of $\varphi$ from below at $x_0$ on $\Omega$ if $\ell$ is
$c$-linear, $\ell \le \varphi$ throughout $\Omega$, and $\ell(x_0) = \varphi(x_0)$. -/
def IsCSupportAt {n : ℕ} (a : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (ℓ : EuclideanSpace ℝ (Fin n) → EReal) : Prop :=
  IsCLinear a ℓ ∧ (∀ x ∈ Ω, ℓ x ≤ (φ x : EReal)) ∧ ℓ x₀ = (φ x₀ : EReal)

theorem isCSupportAt_def {n : ℕ} (a : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (ℓ : EuclideanSpace ℝ (Fin n) → EReal) :
    IsCSupportAt a Ω φ x₀ ℓ ↔
      IsCLinear a ℓ ∧ (∀ x ∈ Ω, ℓ x ≤ (φ x : EReal)) ∧ ℓ x₀ = (φ x₀ : EReal) :=
  Iff.rfl

/-- A function $\varphi : \mathbb{R}^n \to \mathbb{R}$ is $c$-convex on $\Omega$ if it is lower
semicontinuous on $\Omega$ and admits a $c$-support from below at every point $x_0 \in \Omega$. -/
def IsCConvexOn {n : ℕ} (a : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  LowerSemicontinuousOn φ Ω ∧ ∀ x₀ ∈ Ω, ∃ ℓ, IsCSupportAt a Ω φ x₀ ℓ

theorem isCConvexOn_def {n : ℕ} (a : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsCConvexOn a Ω φ ↔ LowerSemicontinuousOn φ Ω ∧ ∀ x₀ ∈ Ω, ∃ ℓ, IsCSupportAt a Ω φ x₀ ℓ :=
  Iff.rfl

/-- The set-valued $c$-normal map $T_\varphi(x_0) \subseteq \mathbb{R}^n$, consisting of all
centers $y_0 \in \mathbb{R}^n$ for which $x \mapsto c(x, y_0) + b$ supports $\varphi$ at $x_0$
on $\Omega$ for some $b \in \mathbb{R}$. -/
def cNormalSet {n : ℕ} (a : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {y₀ | ∃ b : ℝ, IsCSupportAt a Ω φ x₀ (fun x ↦ relativisticCost a x y₀ + (b : EReal))}

theorem cNormalSet_def {n : ℕ} (a : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    cNormalSet a Ω φ x₀ =
      {y₀ | ∃ b : ℝ, IsCSupportAt a Ω φ x₀ (fun x ↦ relativisticCost a x y₀ + (b : EReal))} := by
  rfl

@[simp]
theorem mem_cNormalSet_iff {n : ℕ} {a : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ y₀ : EuclideanSpace ℝ (Fin n)} :
    y₀ ∈ cNormalSet a Ω φ x₀ ↔
      ∃ b : ℝ, IsCSupportAt a Ω φ x₀ (fun x ↦ relativisticCost a x y₀ + (b : EReal)) :=
  Iff.rfl

/-- Explicit single-valued $c$-normal map
$T_u(x) = x + \frac{a}{\sqrt{1 + |\nabla u(x)|^2}} \nabla u(x)$ associated with the relativistic
transport cost. -/
def cNormalMap {n : ℕ} (a : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  x + (a / √(1 + ‖gradient u x‖ ^ 2)) • gradient u x

theorem cNormalMap_def {n : ℕ} (a : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    cNormalMap a u x = x + (a / √(1 + ‖gradient u x‖ ^ 2)) • gradient u x := by
  rfl

/-- At every point $x_0 \in \Omega$ of a $c$-convex function $\varphi$, the $c$-normal set
$T_\varphi(x_0)$ is nonempty. -/
theorem cNormalSet_nonempty_of_isCConvexOn {n : ℕ} {a : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hconv : IsCConvexOn a Ω φ) {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ Ω) :
    (cNormalSet a Ω φ x₀).Nonempty := by
  obtain ⟨ℓ, ⟨⟨y₀, b, hℓ⟩, hle, heq⟩⟩ := hconv.2 x₀ hx₀
  have hfun : ℓ = fun x ↦ relativisticCost a x y₀ + (b : EReal) := funext hℓ
  subst hfun
  exact ⟨y₀, b, ⟨y₀, b, fun _ ↦ rfl⟩, hle, heq⟩

/-- Every $c$-normal point $y_0 \in T_\varphi(x_0)$ of a function differentiable at an interior
point $x_0 \in \Omega$ coincides with `cNormalMap a φ x₀`. -/
theorem eq_cNormalMap_of_mem_cNormalSet {n : ℕ} {a : ℝ} (ha : 0 < a)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ y₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ Ω) (hdiff : DifferentiableAt ℝ φ x₀)
    (hy₀ : y₀ ∈ cNormalSet a Ω φ x₀) :
    y₀ = cNormalMap a φ x₀ := by
  rcases hy₀ with ⟨b, _, hle, heq⟩
  dsimp only at heq
  have hlt : ‖x₀ - y₀‖ < a := by
    by_contra hge
    rw [relativisticCost_of_le (not_lt.mp hge), EReal.bot_add] at heq
    exact EReal.coe_ne_bot (φ x₀) heq.symm
  have hrad_pos : 0 < a ^ 2 - ‖x₀ - y₀‖ ^ 2 := by
    nlinarith [norm_nonneg (x₀ - y₀)]
  set S : ℝ := √(a ^ 2 - ‖x₀ - y₀‖ ^ 2)
  have hS_pos : 0 < S := Real.sqrt_pos.mpr hrad_pos
  have heq_real : S + b = φ x₀ := by
    rw [relativisticCost_of_lt hlt, ← EReal.coe_add, EReal.coe_eq_coe_iff] at heq
    exact heq
  let U : Set (EuclideanSpace ℝ (Fin n)) := Ω ∩ Metric.ball y₀ a
  have hU_open : IsOpen U := hΩ.inter Metric.isOpen_ball
  have hx₀U : x₀ ∈ U := ⟨hx₀, by simpa [Metric.mem_ball, dist_eq_norm] using hlt⟩
  let ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ φ x - √(a ^ 2 - ‖x - y₀‖ ^ 2)
  have hmin : IsLocalMin ψ x₀ := by
    refine Filter.eventually_of_mem (hU_open.mem_nhds hx₀U) fun x hx ↦ ?_
    have hlt_x : ‖x - y₀‖ < a := by simpa [Metric.mem_ball, dist_eq_norm] using hx.2
    have hle_x := hle x hx.1
    dsimp only at hle_x
    rw [relativisticCost_of_lt hlt_x, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle_x
    change φ x₀ - S ≤ φ x - √(a ^ 2 - ‖x - y₀‖ ^ 2)
    linarith
  have hf_sub : HasFDerivAt (fun x ↦ x - y₀) (ContinuousLinearMap.id ℝ _) x₀ :=
    (hasFDerivAt_id x₀).sub_const y₀
  have hf_nsq : HasFDerivAt (fun x ↦ ‖x - y₀‖ ^ 2) ((2 : ℝ) • innerSL ℝ (x₀ - y₀)) x₀ := by
    convert hf_sub.norm_sq using 1
    ext v
    simp [two_smul]
  have hf_rad : HasFDerivAt (fun x ↦ a ^ 2 - ‖x - y₀‖ ^ 2)
      (-((2 : ℝ) • innerSL ℝ (x₀ - y₀))) x₀ := by
    convert (hasFDerivAt_const (a ^ 2) x₀).sub hf_nsq using 1
    simp
  have hf_sqrt : HasFDerivAt (fun x ↦ √(a ^ 2 - ‖x - y₀‖ ^ 2))
      ((1 / (2 * S)) • (-((2 : ℝ) • innerSL ℝ (x₀ - y₀)))) x₀ :=
    (Real.hasDerivAt_sqrt hrad_pos.ne').comp_hasFDerivAt x₀ hf_rad
  have hf_ψ := hdiff.hasGradientAt.hasFDerivAt.sub hf_sqrt
  have hzero := hmin.hasFDerivAt_eq_zero hf_ψ
  have hgrad : gradient φ x₀ = (1 / S) • (y₀ - x₀) := by
    apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective
    ext v
    have hv := DFunLike.congr_fun hzero v
    simp only [sub_apply, zero_apply, InnerProductSpace.toDual_apply_apply, smul_apply, neg_apply,
      innerSL_apply_apply, smul_eq_mul, inner_smul_left, RCLike.conj_to_real] at hv ⊢
    have hinner : inner ℝ (y₀ - x₀) v = -inner ℝ (x₀ - y₀) v := by
      rw [← neg_sub x₀ y₀, inner_neg_left]
    rw [hinner]
    have hS_ne : S ≠ 0 := hS_pos.ne'
    field_simp [hS_ne] at hv ⊢
    linarith
  set g := gradient φ x₀
  have hyx : y₀ - x₀ = S • g := by
    rw [hgrad, smul_smul, mul_one_div_cancel hS_pos.ne', one_smul]
  have hnorm_yx : ‖x₀ - y₀‖ ^ 2 = S ^ 2 * ‖g‖ ^ 2 := by
    rw [norm_sub_rev, hyx, norm_smul, Real.norm_of_nonneg hS_pos.le, mul_pow]
  have hS_sq : S ^ 2 * (1 + ‖g‖ ^ 2) = a ^ 2 := by
    have hsq : S ^ 2 = a ^ 2 - ‖x₀ - y₀‖ ^ 2 := Real.sq_sqrt hrad_pos.le
    linarith
  have h1g_pos : 0 < 1 + ‖g‖ ^ 2 := by positivity
  have hS_val : S = a / √(1 + ‖g‖ ^ 2) := by
    have hdiv_pos : 0 < a / √(1 + ‖g‖ ^ 2) := div_pos ha (Real.sqrt_pos.mpr h1g_pos)
    rw [← sq_eq_sq₀ hS_pos.le hdiv_pos.le, div_pow, Real.sq_sqrt h1g_pos.le,
      eq_div_iff h1g_pos.ne']
    exact hS_sq
  calc
    y₀ = x₀ + (y₀ - x₀) := (add_sub_cancel x₀ y₀).symm
    _ = x₀ + S • g := by rw [hyx]
    _ = cNormalMap a φ x₀ := by rw [hS_val, cNormalMap]

/-- If a $c$-convex function $\varphi$ on an open set $\Omega$ is differentiable on $\Omega$, then
its $c$-normal set at every $x_0 \in \Omega$ is the singleton `{cNormalMap a φ x₀}`. -/
theorem cNormalSet_eq_singleton_cNormalMap {n : ℕ} {a : ℝ} (ha : 0 < a)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hconv : IsCConvexOn a Ω φ)
    (hdiff : DifferentiableOn ℝ φ Ω) {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ Ω) :
    cNormalSet a Ω φ x₀ = {cNormalMap a φ x₀} := by
  obtain ⟨y₁, hy₁⟩ := cNormalSet_nonempty_of_isCConvexOn hconv hx₀
  have hdiff_at : DifferentiableAt ℝ φ x₀ := hdiff.differentiableAt (hΩ.mem_nhds hx₀)
  ext y
  simp only [Set.mem_singleton_iff]
  refine ⟨eq_cNormalMap_of_mem_cNormalSet ha hΩ hx₀ hdiff_at, ?_⟩
  rintro rfl
  have hy₁_eq := eq_cNormalMap_of_mem_cNormalSet ha hΩ hx₀ hdiff_at hy₁
  rwa [← hy₁_eq]

/-- On any subset $E \subseteq \Omega$ of an open domain where a $c$-convex potential $\varphi$ is
differentiable, the set-valued image $\bigcup_{x \in E} T_\varphi(x)$ coincides with the point
image `cNormalMap a φ '' E`. -/
theorem iUnion_cNormalSet_eq_image_cNormalMap {n : ℕ} {a : ℝ} (ha : 0 < a)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hconv : IsCConvexOn a Ω φ)
    (hdiff : DifferentiableOn ℝ φ Ω) {E : Set (EuclideanSpace ℝ (Fin n))} (hE : E ⊆ Ω) :
    (⋃ x ∈ E, cNormalSet a Ω φ x) = cNormalMap a φ '' E := by
  ext y
  simp only [Set.mem_iUnion, Set.mem_image]
  constructor
  · rintro ⟨x, hxE, hy⟩
    rw [cNormalSet_eq_singleton_cNormalMap ha hΩ hconv hdiff (hE hxE), Set.mem_singleton_iff] at hy
    exact ⟨x, hxE, hy.symm⟩
  · rintro ⟨x, hxE, rfl⟩
    refine ⟨x, hxE, ?_⟩
    rw [cNormalSet_eq_singleton_cNormalMap ha hΩ hconv hdiff (hE hxE)]
    exact Set.mem_singleton _

/-! ### Monge–Ampère Measure and Aleksandrov Generalized Solutions -/

/-- Relativistic Monge–Ampère outer measure assignment $\mu_u(E) = |\bigcup_{x \in E} T_u(x)|$ for
subsets $E \subseteq \mathbb{R}^n$. -/
def mongeAmpereMeasure {n : ℕ} (a : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (E : Set (EuclideanSpace ℝ (Fin n))) : ℝ≥0∞ :=
  volume (⋃ x ∈ E, cNormalSet a Ω u x)

theorem mongeAmpereMeasure_def {n : ℕ} (a : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (E : Set (EuclideanSpace ℝ (Fin n))) :
    mongeAmpereMeasure a Ω u E = volume (⋃ x ∈ E, cNormalSet a Ω u x) := by
  rfl

/-- For a differentiable $c$-convex potential $u$ on an open set $\Omega$, the Monge–Ampère measure
of $E \subseteq \Omega$ is the Lebesgue volume of the image `cNormalMap a u '' E`. -/
theorem mongeAmpereMeasure_eq_volume_image_cNormalMap {n : ℕ} {a : ℝ} (ha : 0 < a)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hconv : IsCConvexOn a Ω u)
    (hdiff : DifferentiableOn ℝ u Ω) {E : Set (EuclideanSpace ℝ (Fin n))} (hE : E ⊆ Ω) :
    mongeAmpereMeasure a Ω u E = volume (cNormalMap a u '' E) := by
  rw [mongeAmpereMeasure, iUnion_cNormalSet_eq_image_cNormalMap ha hΩ hconv hdiff hE]

/-- Aleksandrov generalized solution of the relativistic optimal transport equation on $\Omega$:
$u$ is $c$-convex on $\Omega$ and satisfies $|T_u(E)| = \lambda |E|$ for every Borel measurable set
$E \subseteq \Omega$. -/
def IsGeneralizedSolution {n : ℕ} (a lam : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  IsCConvexOn a Ω u ∧
    ∀ E ⊆ Ω, MeasurableSet E → mongeAmpereMeasure a Ω u E = ENNReal.ofReal lam * volume E

theorem isGeneralizedSolution_def {n : ℕ} (a lam : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsGeneralizedSolution a lam Ω u ↔
      IsCConvexOn a Ω u ∧
        ∀ E ⊆ Ω, MeasurableSet E → mongeAmpereMeasure a Ω u E = ENNReal.ofReal lam * volume E :=
  Iff.rfl

/-! ### Classical Monge–Ampère PDE and Jacobian Determinant Bridge -/

/-- Coordinate Hessian matrix $(D^2 u(x))_{ij} = \partial_j (\partial_i u)(x)$ of
$u : \mathbb{R}^n \to \mathbb{R}$ at $x$. -/
def hessianMatrix {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ (fun y ↦ gradient u y i) x (EuclideanSpace.single j 1)

theorem hessianMatrix_def {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    hessianMatrix u x =
      Matrix.of fun i j ↦ fderiv ℝ (fun y ↦ gradient u y i) x (EuclideanSpace.single j 1) := by
  rfl

@[simp]
theorem hessianMatrix_apply {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    hessianMatrix u x i j = fderiv ℝ (fun y ↦ gradient u y i) x (EuclideanSpace.single j 1) := by
  rfl

/-- Matrix inside the classical relativistic optimal transport Monge–Ampère equation:
$\frac{a}{\sqrt{1 + |\nabla u|^2}} \left(I - \frac{\nabla u \otimes \nabla u}{1 + |\nabla u|^2}
\right) D^2 u + I$. -/
def otPDEMatrix {n : ℕ} (a : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  let g := gradient u x
  (a / √(1 + ‖g‖ ^ 2)) • ((1 - (1 / (1 + ‖g‖ ^ 2)) • Matrix.vecMulVec g.ofLp g.ofLp) *
    hessianMatrix u x) + 1

theorem otPDEMatrix_def {n : ℕ} (a : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    otPDEMatrix a u x =
      let g := gradient u x
      (a / √(1 + ‖g‖ ^ 2)) • ((1 - (1 / (1 + ‖g‖ ^ 2)) • Matrix.vecMulVec g.ofLp g.ofLp) *
        hessianMatrix u x) + 1 := by
  rfl

/-- Smooth classical solution of the relativistic optimal transport Monge–Ampère PDE on $\Omega$:
$u \in C^\infty(\Omega)$ and $\det(\mathrm{otPDEMatrix}(a, u, x)) = \lambda$ on $\Omega$. -/
def IsSmoothOTSolution {n : ℕ} (a lam : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ContDiffOn ℝ ∞ u Ω ∧ ∀ x ∈ Ω, (otPDEMatrix a u x).det = lam

theorem isSmoothOTSolution_def {n : ℕ} (a lam : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsSmoothOTSolution a lam Ω u ↔
      ContDiffOn ℝ ∞ u Ω ∧ ∀ x ∈ Ω, (otPDEMatrix a u x).det = lam :=
  Iff.rfl

private theorem gradient_apply_eq_fderiv_single {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    gradient u y i = fderiv ℝ u y (EuclideanSpace.single i 1) := by
  have h1 : fderiv ℝ u y (EuclideanSpace.single i 1) =
      inner ℝ (gradient u y) (EuclideanSpace.single i 1) := by
    rw [← toDual_gradient]
    rfl
  rw [h1, ← EuclideanSpace.basisFun_apply, EuclideanSpace.inner_basisFun_real]

private theorem differentiableAt_gradient_of_contDiffAt_two {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hu : ContDiffAt ℝ 2 u x) :
    DifferentiableAt ℝ (gradient u) x := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  change DifferentiableAt ℝ
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ∘ fderiv ℝ u) x
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.differentiableAt.comp x hdf

private theorem hessianMatrix_apply_eq_fderiv_gradient {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hu : ContDiffAt ℝ 2 u x) (i j : Fin n) :
    hessianMatrix u x i j = fderiv ℝ (gradient u) x (EuclideanSpace.single j 1) i := by
  have hg : DifferentiableAt ℝ (gradient u) x := differentiableAt_gradient_of_contDiffAt_two hu
  let pr : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin n ↦ ℝ) i
  have hproj : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) pr (gradient u x) :=
    pr.hasFDerivAt
  have hcomp : HasFDerivAt (fun y ↦ gradient u y i)
      (pr.comp (fderiv ℝ (gradient u) x)) x :=
    hproj.comp x hg.hasFDerivAt
  rw [hessianMatrix_apply, hcomp.fderiv]
  rfl

private theorem hessianMatrix_apply_eq_snd_fderiv {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hu : ContDiffAt ℝ 2 u x) (i j : Fin n) :
    hessianMatrix u x i j =
      fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  let ev : (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)
  have hcomp : HasFDerivAt (fun y ↦ fderiv ℝ u y (EuclideanSpace.single i 1))
      (ev.comp (fderiv ℝ (fderiv ℝ u) x)) x :=
    ev.hasFDerivAt.comp x hdf.hasFDerivAt
  have hfun : (fun y ↦ gradient u y i) = fun y ↦ fderiv ℝ u y (EuclideanSpace.single i 1) := by
    ext y
    exact gradient_apply_eq_fderiv_single u y i
  rw [hessianMatrix_apply, hfun, hcomp.fderiv]
  rfl

/-- Symmetry of the Hessian matrix `hessianMatrix u x` when $u$ is $C^2$ at $x$. -/
theorem hessianMatrix_isSymm {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x) :
    (hessianMatrix u x).IsSymm := by
  refine Matrix.ext fun i j ↦ ?_
  rw [Matrix.transpose_apply, hessianMatrix_apply_eq_snd_fderiv hu j i,
    hessianMatrix_apply_eq_snd_fderiv hu i j]
  exact hu.isSymmSndFDerivAt (by simp) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

/-- Matrix representation of the Fréchet derivative of `cNormalMap a u` at a $C^2$ point $x$ in the
standard orthonormal basis equals `otPDEMatrix a u x`. -/
theorem toMatrix_fderiv_cNormalMap_eq_otPDEMatrix {n : ℕ} (a : ℝ)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hu : ContDiffAt ℝ 2 u x) :
    LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (fderiv ℝ (cNormalMap a u) x).toLinearMap = otPDEMatrix a u x := by
  set g := gradient u x with hg_def
  set G := fderiv ℝ (gradient u) x
  set q : ℝ := 1 + ‖g‖ ^ 2 with hq_def
  have hq_pos : 0 < q := by positivity
  set S : ℝ := √q with hS_def
  have hS_pos : 0 < S := Real.sqrt_pos.mpr hq_pos
  have hS_sq : S ^ 2 = q := Real.sq_sqrt hq_pos.le
  have hg_fderiv : HasFDerivAt (gradient u) G x :=
    (differentiableAt_gradient_of_contDiffAt_two hu).hasFDerivAt
  have hg_nsq : HasFDerivAt (fun y ↦ ‖gradient u y‖ ^ 2) ((2 : ℝ) • (innerSL ℝ g).comp G) x := by
    convert hg_fderiv.norm_sq using 1
    ext v
    simp [two_smul, g]
  have hnorm_fderiv : HasFDerivAt (fun y ↦ 1 + ‖gradient u y‖ ^ 2)
      ((2 : ℝ) • (innerSL ℝ g).comp G) x := by
    convert (hasFDerivAt_const (1 : ℝ) x).add hg_nsq using 1
    simp
  have hsqrt_fderiv : HasFDerivAt (fun y ↦ √(1 + ‖gradient u y‖ ^ 2))
      ((1 / (2 * S)) • ((2 : ℝ) • (innerSL ℝ g).comp G)) x :=
    (Real.hasDerivAt_sqrt hq_pos.ne').comp_hasFDerivAt x hnorm_fderiv
  have hinv_fderiv : HasFDerivAt (fun y ↦ (√(1 + ‖gradient u y‖ ^ 2))⁻¹)
      (-(S ^ 2)⁻¹ • ((1 / (2 * S)) • ((2 : ℝ) • (innerSL ℝ g).comp G))) x :=
    (hasDerivAt_inv hS_pos.ne').comp_hasFDerivAt x hsqrt_fderiv
  have hcoef_fderiv : HasFDerivAt (fun y ↦ a / √(1 + ‖gradient u y‖ ^ 2))
      (a • (-(S ^ 2)⁻¹ • ((1 / (2 * S)) • ((2 : ℝ) • (innerSL ℝ g).comp G)))) x := by
    simpa [div_eq_mul_inv] using hinv_fderiv.const_mul a
  have hT_fderiv : HasFDerivAt (cNormalMap a u)
      (ContinuousLinearMap.id ℝ _ +
        ((a / S) • G +
          (a • (-(S ^ 2)⁻¹ • ((1 / (2 * S)) •
            ((2 : ℝ) • (innerSL ℝ g).comp G)))).smulRight g)) x :=
    (hasFDerivAt_id x).add (hcoef_fderiv.smul hg_fderiv)
  refine Matrix.ext fun i j ↦ ?_
  rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr, OrthonormalBasis.coe_toBasis,
    EuclideanSpace.basisFun_apply, ContinuousLinearMap.coe_coe, hT_fderiv.fderiv]
  set ej : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j 1
  have hG_ej : ∀ k : Fin n, G ej k = hessianMatrix u x k j := fun k ↦
    (hessianMatrix_apply_eq_fderiv_gradient hu k j).symm
  have hinner_ej : inner ℝ g (G ej) = ∑ k : Fin n, g k * hessianMatrix u x k j := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hG_ej k, mul_comm]
  have hej_apply : ej i = (1 : Matrix (Fin n) (Fin n) ℝ) i j := by
    simp [ej, PiLp.single_apply, Matrix.one_apply]
  simp only [add_apply, ContinuousLinearMap.id_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hot_ij : otPDEMatrix a u x i j =
      (a / S) * (hessianMatrix u x i j -
        (1 / q) * g i * ∑ k : Fin n, g k * hessianMatrix u x k j) +
      (1 : Matrix (Fin n) (Fin n) ℝ) i j := by
    rw [otPDEMatrix_def]
    dsimp only
    rw [← hg_def, ← hq_def, ← hS_def]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.sub_apply,
      Matrix.one_apply, Matrix.vecMulVec_apply, smul_eq_mul, sub_mul]
    have hsum_id : (∑ k : Fin n, (if i = k then (1 : ℝ) else 0) * hessianMatrix u x k j) =
        hessianMatrix u x i j := by
      simp
    have hsum_vec : (∑ k : Fin n, 1 / q * (g.ofLp i * g.ofLp k) * hessianMatrix u x k j) =
        (1 / q) * g i * ∑ k : Fin n, g k * hessianMatrix u x k j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change 1 / q * (g i * g k) * hessianMatrix u x k j =
        1 / q * g i * (g k * hessianMatrix u x k j)
      ring
    rw [hsum_id, hsum_vec]
  rw [hej_apply, hG_ej i, hinner_ej, hot_ij, ← hS_sq]
  have hS_ne : S ≠ 0 := hS_pos.ne'
  field_simp [hS_ne]
  ring

/-- The Jacobian determinant `(fderiv ℝ (cNormalMap a u) x).det` coincides with
`(otPDEMatrix a u x).det` whenever $u$ is $C^2$ at $x$. -/
theorem cNormalMap_fderiv_det_eq_otPDEMatrix_det {n : ℕ} (a : ℝ)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hu : ContDiffAt ℝ 2 u x) :
    (fderiv ℝ (cNormalMap a u) x).det = (otPDEMatrix a u x).det := by
  rw [ContinuousLinearMap.det,
    ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis,
    toMatrix_fderiv_cNormalMap_eq_otPDEMatrix a hu]

/-- On an open set $\Omega$, a function $u$ is a smooth classical solution of the relativistic
optimal transport equation if and only if $u \in C^\infty(\Omega)$ and
$\det(D T_u(x)) = \lambda$ for every $x \in \Omega$. -/
theorem isSmoothOTSolution_iff_cNormalMap_fderiv_det {n : ℕ} {a lam : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsSmoothOTSolution a lam Ω u ↔
      ContDiffOn ℝ ∞ u Ω ∧ ∀ x ∈ Ω, (fderiv ℝ (cNormalMap a u) x).det = lam := by
  refine and_congr_right fun hu ↦ forall₂_congr fun x hx ↦ ?_
  have hu2 : ContDiffAt ℝ 2 u x := (hu.contDiffAt (hΩ.mem_nhds hx)).of_le (by simp)
  rw [cNormalMap_fderiv_det_eq_otPDEMatrix_det a hu2]

/-! ### Lorentzian Reverse Triangle Inequality for the Relativistic Cost -/

/-- Superadditivity of $(p, v) \mapsto \sqrt{p^2 - |v|^2}$ on the closed forward cone
$\{|v| \le p,\ p \ge 0\}$ in $\mathbb{R}^m$. -/
theorem sqrt_add_sq_sub_norm_add_sq_ge_of_nonneg {m : ℕ} {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    {v w : EuclideanSpace ℝ (Fin m)} (hv : ‖v‖ ≤ p) (hw : ‖w‖ ≤ q) :
    √(p ^ 2 - ‖v‖ ^ 2) + √(q ^ 2 - ‖w‖ ^ 2) ≤ √((p + q) ^ 2 - ‖v + w‖ ^ 2) := by
  have hpv : 0 ≤ p ^ 2 - ‖v‖ ^ 2 := by nlinarith [norm_nonneg v]
  have hqw : 0 ≤ q ^ 2 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  apply Real.le_sqrt_of_sq_le
  have hlhs_sq : (√(p ^ 2 - ‖v‖ ^ 2) + √(q ^ 2 - ‖w‖ ^ 2)) ^ 2 =
      (p ^ 2 - ‖v‖ ^ 2) + (q ^ 2 - ‖w‖ ^ 2) +
        2 * (√(p ^ 2 - ‖v‖ ^ 2) * √(q ^ 2 - ‖w‖ ^ 2)) := by
    calc
      (√(p ^ 2 - ‖v‖ ^ 2) + √(q ^ 2 - ‖w‖ ^ 2)) ^ 2
          = √(p ^ 2 - ‖v‖ ^ 2) ^ 2 + √(q ^ 2 - ‖w‖ ^ 2) ^ 2 +
              2 * (√(p ^ 2 - ‖v‖ ^ 2) * √(q ^ 2 - ‖w‖ ^ 2)) := by ring
      _ = (p ^ 2 - ‖v‖ ^ 2) + (q ^ 2 - ‖w‖ ^ 2) +
              2 * (√(p ^ 2 - ‖v‖ ^ 2) * √(q ^ 2 - ‖w‖ ^ 2)) := by
            rw [Real.sq_sqrt hpv, Real.sq_sqrt hqw]
  have hrhs_sq : (p + q) ^ 2 - ‖v + w‖ ^ 2 =
      (p ^ 2 - ‖v‖ ^ 2) + (q ^ 2 - ‖w‖ ^ 2) + 2 * (p * q - inner ℝ v w) := by
    rw [norm_add_sq_real]
    ring
  rw [hlhs_sq, hrhs_sq]
  suffices hprod : √(p ^ 2 - ‖v‖ ^ 2) * √(q ^ 2 - ‖w‖ ^ 2) ≤ p * q - inner ℝ v w by linarith
  have hcs : p * q - ‖v‖ * ‖w‖ ≤ p * q - inner ℝ v w := by linarith [real_inner_le_norm v w]
  refine le_trans ?_ hcs
  have hvw_le_pq : ‖v‖ * ‖w‖ ≤ p * q := mul_le_mul hv hw (norm_nonneg w) hp
  have hdiff_nonneg : 0 ≤ p * q - ‖v‖ * ‖w‖ := sub_nonneg.mpr hvw_le_pq
  have h_nonneg_pq : 0 ≤ p + q := add_nonneg hp hq
  rw [← Real.sqrt_mul hpv]
  refine Real.sqrt_le_iff.mpr ⟨hdiff_nonneg, ?_⟩
  nlinarith [sq_nonneg (p * ‖w‖ - q * ‖v‖), h_nonneg_pq]

/-- Reverse triangle inequality for the relativistic cost profile: for $p, q > 0$ and
$v, w \in \mathbb{R}^m$ with $|v| \le p$ and $|w| \le q$,
$\sqrt{p^2 - |v|^2} + \sqrt{q^2 - |w|^2} \le \sqrt{(p + q)^2 - |v + w|^2}$. -/
theorem sqrt_add_sq_sub_norm_add_sq_ge {m : ℕ} {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    {v w : EuclideanSpace ℝ (Fin m)} (hv : ‖v‖ ≤ p) (hw : ‖w‖ ≤ q) :
    √(p ^ 2 - ‖v‖ ^ 2) + √(q ^ 2 - ‖w‖ ^ 2) ≤ √((p + q) ^ 2 - ‖v + w‖ ^ 2) :=
  sqrt_add_sq_sub_norm_add_sq_ge_of_nonneg hp.le hq.le hv hw

/-! ### Canonical Benchmark Verification: Constant Potential on Open Domains -/

/-- Any constant potential $u(x) = c_0$ on a set $\Omega \subseteq \mathbb{R}^n$ is $c$-convex for
every cutoff $a > 0$, supported at each $x_0 \in \Omega$ by $x \mapsto c(x, x_0) + (c_0 - a)$. -/
theorem isCConvexOn_const {n : ℕ} {a : ℝ} (ha : 0 < a)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (c₀ : ℝ) :
    IsCConvexOn a Ω (fun _ ↦ c₀) := by
  refine ⟨continuousOn_const.lowerSemicontinuousOn, fun x₀ _ ↦ ?_⟩
  refine ⟨fun x ↦ relativisticCost a x x₀ + ((c₀ - a : ℝ) : EReal),
    ⟨x₀, c₀ - a, fun _ ↦ rfl⟩, fun x _ ↦ ?_, ?_⟩
  · dsimp only
    by_cases hlt : ‖x - x₀‖ < a
    · rw [relativisticCost_of_lt hlt, ← EReal.coe_add, EReal.coe_le_coe_iff]
      have hle_a : √(a ^ 2 - ‖x - x₀‖ ^ 2) ≤ a :=
        Real.sqrt_le_iff.mpr ⟨ha.le, by nlinarith [sq_nonneg ‖x - x₀‖]⟩
      linarith
    · rw [relativisticCost_of_le (not_lt.mp hlt), EReal.bot_add]
      exact bot_le
  · dsimp only
    rw [relativisticCost_self ha x₀, ← EReal.coe_add]
    congr 1
    ring

/-- On any open set $\Omega \subseteq \mathbb{R}^n$ and for any cutoff $a > 0$, a constant
potential $u(x) = c_0$ is simultaneously a smooth classical solution (`IsSmoothOTSolution`) and an
Aleksandrov generalized solution (`IsGeneralizedSolution`) with unit density $\lambda = 1$. -/
theorem isSmoothAndGeneralizedSolution_const {n : ℕ} {a : ℝ} (ha : 0 < a)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) (c₀ : ℝ) :
    IsSmoothOTSolution a 1 Ω (fun _ ↦ c₀) ∧ IsGeneralizedSolution a 1 Ω (fun _ ↦ c₀) := by
  have hgrad : gradient (fun _ : EuclideanSpace ℝ (Fin n) ↦ c₀) = 0 := by
    ext x i
    simp [gradient]
  have hT : cNormalMap a (fun _ : EuclideanSpace ℝ (Fin n) ↦ c₀) = id := by
    ext x i
    simp [cNormalMap, hgrad]
  have hconv : IsCConvexOn a Ω (fun _ ↦ c₀) := isCConvexOn_const ha Ω c₀
  refine ⟨⟨contDiffOn_const, fun x _ ↦ ?_⟩, ⟨hconv, fun E hE _ ↦ ?_⟩⟩
  · have hu2 : ContDiffAt ℝ 2 (fun _ : EuclideanSpace ℝ (Fin n) ↦ c₀) x := contDiffAt_const
    rw [← cNormalMap_fderiv_det_eq_otPDEMatrix_det a hu2, hT, fderiv_id]
    exact LinearMap.det_id
  · rw [mongeAmpereMeasure_eq_volume_image_cNormalMap ha hΩ hconv (differentiableOn_const c₀) hE,
      hT, Set.image_id, ENNReal.ofReal_one, one_mul]

end Papers.arxiv_2607_26970
