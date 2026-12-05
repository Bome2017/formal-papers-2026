module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Harks, "A Robust Perceptron Cycling
   Theorem and Applications", arXiv:2609.18342 (v2), https://arxiv.org/abs/2609.18342. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import PaperLib.Optimization.GameTheory.VariationalInequality
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2609_18342.ExplicitSymmetric
public import Papers.arxiv_2609_18342.MainTheorem
public import Papers.arxiv_2609_18342.ReciprocalSchedule

import Mathlib.Topology.MetricSpace.Bounded

/-!
# Affine Relative-Interior Frank–Wolfe Rates and Quadratic Saddle-Point Application

This module formalizes Section 1.2 and Section 4.1 (`\label{subsec:affine-fw-app}`) of Tobias
Harks, *A Robust Perceptron Cycling Theorem and Applications* (`arXiv:2609.18342v2`):

1. **Theorem 3 (`\label{thm:app-affine-fw}`)**: harmonic vertex-returning Frank–Wolfe last-iterate
   rate `‖x k - x_star‖ ≤ C * (1 + B_bar) / k` (`k ≥ 1`) for affine variational inequalities with
   a relative-interior solution, with constant `C ≥ 1` depending only on `(K, L, x_star)`, in
   explicit upper-bound, `BddAbove` + `ciSup`, exact-oracle (`B_bar = 0`), and quantized vertex
   score (`δ k = η k + 2 * ε k`) forms.
2. **Proposition 2 (`\label{prop:affine-fw-schedules}`)**: finite-horizon weighted bound
   `\label{eq:fw-reciprocal-horizon}`, exact-oracle rate `O((k + 1) ^ (-min α 1))`
   `\label{eq:fw-reciprocal-exact}`, polynomially decaying oracle error rate
   `O((1 + D) * (k + 1) ^ (-min α (min 1 p)))` `\label{eq:fw-reciprocal-inexact}` for reciprocal
   step sizes `γ k = α / (k + β)` (`0 < α ≤ β`, without any bound on `δ 0`), and the explicit
   `γ k = 2 / (k + 2)` horizon estimate `2 * C_w * (Metric.diam K + T) / (T * (T + 1))` for
   `T ≥ 2`.
3. **Quadratic saddle-point illustration (`\label{ex:saddle}`)**: on
   `WithLp 2 (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q))`, coercivity of the block
   saddle operator `L = [[Q, M], [-Mᵀ, R]]` with modulus
   `μ = min (minEigenvalue Q) (minEigenvalue R)` independent of the coupling `M`, equivalence
   between saddle points of `ℒ` on `X × Y` and `GameTheory.IsVariationalInequalitySol`,
   product-polytope / extreme-point / intrinsic-interior / separable-LMO characterizations, and
   the resulting `O(k⁻¹)` harmonic Frank–Wolfe last-iterate rate.

## Main declarations

* `Papers.«arxiv-2609.18342».affine_fw_harmonic_rate`,
  `Papers.«arxiv-2609.18342».affine_fw_harmonic_rate_ciSup`,
  `Papers.«arxiv-2609.18342».affine_fw_harmonic_rate_exact`,
  `Papers.«arxiv-2609.18342».affine_fw_harmonic_rate_quantized`:
  Theorem 3 in explicit `B_bar`, `ciSup`, exact-oracle, and quantized-score forms.
* `Papers.«arxiv-2609.18342».affine_fw_reciprocal_horizon_bound`,
  `Papers.«arxiv-2609.18342».affine_fw_reciprocal_horizon_sup'_bound`,
  `Papers.«arxiv-2609.18342».affine_fw_reciprocal_exact_rate`,
  `Papers.«arxiv-2609.18342».affine_fw_reciprocal_inexact_rate`,
  `Papers.«arxiv-2609.18342».reciprocalWeight_two_two_sup'`,
  `Papers.«arxiv-2609.18342».affine_fw_step_two_two_rate`:
  Proposition 2 finite-horizon weighted estimate, exact and inexact reciprocal step-size rates,
  and explicit `γ k = 2 / (k + 2)` bound.
* `Papers.«arxiv-2609.18342».isPolytope_toLp_prod`,
  `Papers.«arxiv-2609.18342».extremePoints_toLp_prod`,
  `Papers.«arxiv-2609.18342».mem_extremePoints_toLp_prod_iff`,
  `Papers.«arxiv-2609.18342».intrinsicInterior_toLp_prod`,
  `Papers.«arxiv-2609.18342».mem_intrinsicInterior_toLp_prod_iff`,
  `Papers.«arxiv-2609.18342».sInf_inner_toLp_prod`,
  `Papers.«arxiv-2609.18342».separable_lmo_approx`,
  `Papers.«arxiv-2609.18342».separable_lmo_exact_iff`:
  `L²`-product polytope, extreme points, intrinsic interior, and separable LMO characterizations.
* `Papers.«arxiv-2609.18342».IsSaddlePointOn`,
  `Papers.«arxiv-2609.18342».quadraticSaddleLagrangian`,
  `Papers.«arxiv-2609.18342».saddleBlockLinear`,
  `Papers.«arxiv-2609.18342».saddleAffineOp`,
  `Papers.«arxiv-2609.18342».inner_saddleBlockLinear_self`,
  `Papers.«arxiv-2609.18342».symmPart_saddleBlockLinear`,
  `Papers.«arxiv-2609.18342».saddleBlockLinear_coercive_minEigenvalue`,
  `Papers.«arxiv-2609.18342».isCoerciveLinearMap_saddleBlockLinear`,
* `Papers.«arxiv-2609.18342».isSaddlePointOn_quadraticSaddleLagrangian_iff_viSol`,
  `Papers.«arxiv-2609.18342».saddle_fw_harmonic_rate`,
  `Papers.«arxiv-2609.18342».saddle_fw_harmonic_rate_ciSup`,
  `Papers.«arxiv-2609.18342».saddle_fw_harmonic_rate_separable`:
  quadratic saddle-point model, coercivity, VI equivalence, and `O(k⁻¹)` harmonic FW rates.

## Source correspondence

Formalized from `arXiv:2609.18342v2`:
* `\label{thm:app-affine-fw}`, `\label{eq:affine-fw}`, `\label{eq:affine-fw-oracle}`:
  `affine_fw_harmonic_rate`, `affine_fw_harmonic_rate_ciSup`, `affine_fw_harmonic_rate_exact`,
  `affine_fw_harmonic_rate_quantized`.
* `\label{prop:affine-fw-schedules}`, `\label{eq:fw-reciprocal-update}`,
  `\label{eq:fw-reciprocal-exact}`, `\label{eq:fw-reciprocal-inexact}`,
  `\label{eq:fw-reciprocal-horizon}`: `affine_fw_reciprocal_horizon_bound`,
  `affine_fw_reciprocal_horizon_sup'_bound`, `affine_fw_reciprocal_exact_rate`,
  `affine_fw_reciprocal_inexact_rate`, `reciprocalWeight_two_two_sup'`,
  `affine_fw_step_two_two_rate`.
* `\label{ex:saddle}`, `\label{eq:quadratic-saddle-model}`, `\label{eq:saddle-operator}`:
  `IsSaddlePointOn`, `quadraticSaddleLagrangian`, `saddleBlockLinear`, `saddleAffineOp`,
  `inner_saddleBlockLinear_self`, `symmPart_saddleBlockLinear`,
  `saddleBlockLinear_coercive_minEigenvalue`, `isCoerciveLinearMap_saddleBlockLinear`,
  `isSaddlePointOn_quadraticSaddleLagrangian_iff_viSol`,
  `saddle_fw_harmonic_rate`, `saddle_fw_harmonic_rate_ciSup`,
  `saddle_fw_harmonic_rate_separable`.
-/

public section

open scoped InnerProductSpace Matrix Pointwise

namespace Papers.arxiv_2609_18342

/-! ### Section 4.1: Theorem 3 (Affine relative-interior Frank–Wolfe rate) -/

section Theorem3

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem harmonic_update_eq_reciprocalStep {x s : E} (k : ℕ) :
    x + ((k : ℝ) + 1)⁻¹ • (s - x) =
      (1 - reciprocalStep 1 1 k) • x + reciprocalStep 1 1 k • s := by
  rw [reciprocalStep_apply, one_div, smul_sub, sub_smul, one_smul]; abel

private theorem mem_of_harmonic_fw_update {K : Set E} (hK : Convex ℝ K) {x s : ℕ → E}
    (hx0 : x 0 ∈ K) (hs : ∀ k, s k ∈ K)
    (hstep : ∀ k, x (k + 1) = x k + ((k : ℝ) + 1)⁻¹ • (s k - x k)) (k : ℕ) : x k ∈ K :=
  mem_of_reciprocal_fw_update hK zero_lt_one le_rfl hx0 hs
    (fun j ↦ (hstep j).trans (harmonic_update_eq_reciprocalStep j)) k

private theorem inner_le_of_forall_extremePoints {K : Set E} (hK : Convex.IsPolytope K)
    {c s₀ : E} {δ : ℝ} (hvert : ∀ v ∈ K.extremePoints ℝ, ⟪c, s₀⟫_ℝ ≤ ⟪c, v⟫_ℝ + δ)
    {s : E} (hs : s ∈ K) : ⟪c, s₀⟫_ℝ ≤ ⟪c, s⟫_ℝ + δ := by
  let V : Finset E := hK.extremePoints_finite.toFinset
  have hs_hull : s ∈ convexHull ℝ (V : Set E) := by
    rw [hK.extremePoints_finite.coe_toFinset, ← hK.convexHull_extremePoints]; exact hs
  obtain ⟨w, hw0, hw1, hsum⟩ := Finset.mem_convexHull'.mp hs_hull
  rw [← hsum, inner_sum]
  calc
    ⟪c, s₀⟫_ℝ = ∑ v ∈ V, w v * ⟪c, s₀⟫_ℝ := by rw [← Finset.sum_mul, hw1, one_mul]
    _ ≤ ∑ v ∈ V, w v * (⟪c, v⟫_ℝ + δ) := Finset.sum_le_sum fun v hv ↦
      mul_le_mul_of_nonneg_left (hvert v (hK.extremePoints_finite.mem_toFinset.mp hv)) (hw0 v hv)
    _ = (∑ v ∈ V, w v * ⟪c, v⟫_ℝ) + (∑ v ∈ V, w v) * δ := by
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
    _ = (∑ v ∈ V, ⟪c, w v • v⟫_ℝ) + δ := by
      rw [hw1, one_mul]; congr 1
      exact Finset.sum_congr rfl fun v _ ↦ (real_inner_smul_right c v (w v)).symm

variable [FiniteDimensional ℝ E]

/-- **Theorem 3** (Affine relative-interior Frank–Wolfe rate, explicit `B_bar` form): for a
compact convex polytope `K`, linear map `L` coercive on `vectorSpan ℝ K`, and
`x_star ∈ intrinsicInterior ℝ K`, there exists `C ≥ 1` depending only on `(K, L, x_star)`
(independent of the affine shift `a`, initial iterate `x 0`, vertex choices `s`, errors `δ`, and
bound `B_bar`) such that every harmonic vertex-returning Frank–Wolfe trajectory for
`Φ(x) = L x + a` with `x_star` solving `VI(K, Φ)` and `(k : ℝ) * δ k ≤ B_bar` (`k ≥ 1`) satisfies
`‖x k - x_star‖ ≤ C * (1 + B_bar) / k` for all `k ≥ 1`. -/
theorem affine_fw_harmonic_rate (K : Set E) (hK : Convex.IsPolytope K) (L : E →ₗ[ℝ] E) {μ : ℝ}
    (hμ : 0 < μ) (hcoer : ∀ h ∈ vectorSpan ℝ K, μ * ‖h‖ ^ 2 ≤ ⟪L h, h⟫_ℝ) (x_star : E)
    (hx_int : x_star ∈ intrinsicInterior ℝ K) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (a : E), GameTheory.IsVariationalInequalitySol K (fun y ↦ L y + a) x_star →
      ∀ (x s : ℕ → E) (δ : ℕ → ℝ) (B_bar : ℝ),
        x 0 ∈ K → (∀ k, s k ∈ K.extremePoints ℝ) →
        (∀ k, x (k + 1) = x k + ((k : ℝ) + 1)⁻¹ • (s k - x k)) →
        (∀ k, 0 ≤ δ k) →
        (∀ k, ∀ s' ∈ K, ⟪L (x k) + a, s k⟫_ℝ ≤ ⟪L (x k) + a, s'⟫_ℝ + δ k) →
        (∀ k : ℕ, 1 ≤ k → (k : ℝ) * δ k ≤ B_bar) →
        ∀ k : ℕ, 1 ≤ k → ‖x k - x_star‖ ≤ C * (1 + B_bar) / (k : ℝ) := by
  have hx_star : x_star ∈ K := intrinsicInterior_subset hx_int
  let U_star : Finset (vectorSpan ℝ K) := shiftedVertices hK hx_star
  let A_star : vectorSpan ℝ K →ₗ[ℝ] vectorSpan ℝ K := tangentOperator K L
  obtain ⟨C, hC⟩ := exists_hasCyclingBound U_star (shiftedVertices_nonempty hK hx_star)
    (zero_mem_convexHull_shiftedVertices hK hx_star) A_star
    (isCoerciveLinearMap_tangentOperator hμ hcoer)
  refine ⟨C, hC.one_le, fun a hvi x s δ B_bar hx0 hs hstep hδ hopt hB k hk ↦ ?_⟩
  have hx_mem : ∀ j, x j ∈ K :=
    mem_of_harmonic_fw_update hK.convex hx0 (fun j ↦ extremePoints_subset (hs j)) hstep
  have hB_nonneg : 0 ≤ B_bar := by
    have h1 := hB 1 le_rfl
    have h2 := hδ 1
    simp only [Nat.cast_one, one_mul] at h1
    exact h2.trans h1
  let z : ℕ → vectorSpan ℝ K :=
    fun j ↦ (j : ℝ) • ⟨x j - x_star, vsub_mem_vectorSpan ℝ (hx_mem j) hx_star⟩
  let u : ℕ → vectorSpan ℝ K :=
    fun j ↦ ⟨s j - x_star, vsub_mem_vectorSpan ℝ (extremePoints_subset (hs j)) hx_star⟩
  have hz0 : z 0 = 0 := by simp [z]
  have htraj : IsApproxTrajectory U_star A_star B_bar z u := by
    refine (isApproxTrajectory_iff _ _ _ _ _).mpr ⟨(isPerceptronTrajectory_iff _ _ _).mpr
      fun j ↦ ⟨mk_sub_mem_shiftedVertices hK hx_star (hs j), Subtype.ext ?_⟩, fun j ↦ ?_⟩
    · simpa [z, u] using harmonic_smul_sub_succ (x_star := x_star) (hstep j)
    · by_cases hj : j = 0
      · subst hj; simp [hz0, hB_nonneg]
      · have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj
        have hscore : ⟪A_star (z j), u j⟫_ℝ ≤
            minLinearScore U_star (A_star (z j)) + (j : ℝ) * δ j :=
          inner_tangentOperator_le_minLinearScore_of_forall_mem hK hx_int hvi
            (hx_mem j) (extremePoints_subset (hs j)) (Nat.cast_nonneg j) (hopt j)
        linarith [hB j hj1]
  have hbound : ‖z k‖ ≤ C * (1 + B_bar) := by
    simpa [hz0] using hC.norm_le hB_nonneg htraj k
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hzk_norm : ‖z k‖ = (k : ℝ) * ‖x k - x_star‖ := by
    rw [show ‖z k‖ = ‖(k : ℝ) • (x k - x_star)‖ from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_pos hk_pos]
  rw [le_div_iff₀ hk_pos, mul_comm, ← hzk_norm]
  exact hbound

/-- **Theorem 3** (`BddAbove` + `ciSup` form): with `B_bar = ⨆ j : {j : ℕ // 1 ≤ j}, j * δ j`,
if the transformed tolerances `j * δ j` (`j ≥ 1`) are bounded above, then
`‖x k - x_star‖ ≤ C * (1 + ⨆ j : {j : ℕ // 1 ≤ j}, (j.1 : ℝ) * δ j.1) / k` for all `k ≥ 1`. -/
theorem affine_fw_harmonic_rate_ciSup (K : Set E) (hK : Convex.IsPolytope K) (L : E →ₗ[ℝ] E)
    {μ : ℝ} (hμ : 0 < μ) (hcoer : ∀ h ∈ vectorSpan ℝ K, μ * ‖h‖ ^ 2 ≤ ⟪L h, h⟫_ℝ) (x_star : E)
    (hx_int : x_star ∈ intrinsicInterior ℝ K) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (a : E), GameTheory.IsVariationalInequalitySol K (fun y ↦ L y + a) x_star →
      ∀ (x s : ℕ → E) (δ : ℕ → ℝ),
        x 0 ∈ K → (∀ k, s k ∈ K.extremePoints ℝ) →
        (∀ k, x (k + 1) = x k + ((k : ℝ) + 1)⁻¹ • (s k - x k)) →
        (∀ k, 0 ≤ δ k) →
        (∀ k, ∀ s' ∈ K, ⟪L (x k) + a, s k⟫_ℝ ≤ ⟪L (x k) + a, s'⟫_ℝ + δ k) →
        BddAbove (Set.range (fun j : {j : ℕ // 1 ≤ j} ↦ (j.1 : ℝ) * δ j.1)) →
        ∀ k : ℕ, 1 ≤ k →
          ‖x k - x_star‖ ≤
            C * (1 + ⨆ j : {j : ℕ // 1 ≤ j}, (j.1 : ℝ) * δ j.1) / (k : ℝ) := by
  obtain ⟨C, hC1, hrate⟩ := affine_fw_harmonic_rate K hK L hμ hcoer x_star hx_int
  refine ⟨C, hC1, fun a hvi x s δ hx0 hs hstep hδ hopt hbdd k hk ↦ ?_⟩
  exact hrate a hvi x s δ (⨆ j : {j : ℕ // 1 ≤ j}, (j.1 : ℝ) * δ j.1) hx0 hs hstep hδ hopt
    (fun j hj ↦ le_ciSup hbdd ⟨j, hj⟩) k hk

/-- **Theorem 3** (Exact-oracle specialization, `B_bar = 0`): when each vertex `s k` minimizes
`⟪L (x k) + a, ·⟫_ℝ` exactly over `K`, `‖x k - x_star‖ ≤ C / k` for all `k ≥ 1`. -/
theorem affine_fw_harmonic_rate_exact (K : Set E) (hK : Convex.IsPolytope K) (L : E →ₗ[ℝ] E)
    {μ : ℝ} (hμ : 0 < μ) (hcoer : ∀ h ∈ vectorSpan ℝ K, μ * ‖h‖ ^ 2 ≤ ⟪L h, h⟫_ℝ) (x_star : E)
    (hx_int : x_star ∈ intrinsicInterior ℝ K) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (a : E), GameTheory.IsVariationalInequalitySol K (fun y ↦ L y + a) x_star →
      ∀ (x s : ℕ → E),
        x 0 ∈ K → (∀ k, s k ∈ K.extremePoints ℝ) →
        (∀ k, x (k + 1) = x k + ((k : ℝ) + 1)⁻¹ • (s k - x k)) →
        (∀ k, ∀ s' ∈ K, ⟪L (x k) + a, s k⟫_ℝ ≤ ⟪L (x k) + a, s'⟫_ℝ) →
        ∀ k : ℕ, 1 ≤ k → ‖x k - x_star‖ ≤ C / (k : ℝ) := by
  obtain ⟨C, hC1, hrate⟩ := affine_fw_harmonic_rate K hK L hμ hcoer x_star hx_int
  refine ⟨C, hC1, fun a hvi x s hx0 hs hstep hopt k hk ↦ ?_⟩
  simpa using hrate a hvi x s (fun _ ↦ 0) 0 hx0 hs hstep (fun _ ↦ le_rfl)
    (fun j s' hs' ↦ by simpa using hopt j s' hs') (fun _ _ ↦ by simp) k hk

/-- **Theorem 3** (Quantized-score harmonic Frank–Wolfe corollary): if at each iteration `k`,
available vertex scores `score k v` differ from `⟪L (x k) + a, v⟫_ℝ` by at most `ε k ≥ 0` and
the selected vertex `s k` minimizes `score k` over `K.extremePoints ℝ` up to `η k ≥ 0`, then
`δ k = η k + 2 * ε k` is an admissible Frank–Wolfe oracle tolerance and
`‖x k - x_star‖ ≤ C * (1 + B_bar) / k` whenever `k * (η k + 2 * ε k) ≤ B_bar` for all `k ≥ 1`. -/
theorem affine_fw_harmonic_rate_quantized (K : Set E) (hK : Convex.IsPolytope K) (L : E →ₗ[ℝ] E)
    {μ : ℝ} (hμ : 0 < μ) (hcoer : ∀ h ∈ vectorSpan ℝ K, μ * ‖h‖ ^ 2 ≤ ⟪L h, h⟫_ℝ) (x_star : E)
    (hx_int : x_star ∈ intrinsicInterior ℝ K) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (a : E), GameTheory.IsVariationalInequalitySol K (fun y ↦ L y + a) x_star →
      ∀ (x s : ℕ → E) (score : ℕ → E → ℝ) (ε η : ℕ → ℝ) (B_bar : ℝ),
        x 0 ∈ K → (∀ k, s k ∈ K.extremePoints ℝ) →
        (∀ k, x (k + 1) = x k + ((k : ℝ) + 1)⁻¹ • (s k - x k)) →
        (∀ k, 0 ≤ ε k) → (∀ k, 0 ≤ η k) →
        (∀ k, ∀ v ∈ K.extremePoints ℝ, |score k v - ⟪L (x k) + a, v⟫_ℝ| ≤ ε k) →
        (∀ k, ∀ v ∈ K.extremePoints ℝ, score k (s k) ≤ score k v + η k) →
        (∀ k : ℕ, 1 ≤ k → (k : ℝ) * (η k + 2 * ε k) ≤ B_bar) →
        ∀ k : ℕ, 1 ≤ k → ‖x k - x_star‖ ≤ C * (1 + B_bar) / (k : ℝ) := by
  obtain ⟨C, hC1, hrate⟩ := affine_fw_harmonic_rate K hK L hμ hcoer x_star hx_int
  refine ⟨C, hC1, fun a hvi x s score ε η B_bar hx0 hs hstep hε hη hscore hsel hB k hk ↦ ?_⟩
  refine hrate a hvi x s (fun j ↦ η j + 2 * ε j) B_bar hx0 hs hstep
    (fun j ↦ add_nonneg (hη j) (mul_nonneg zero_le_two (hε j))) (fun j s' hs' ↦ ?_) hB k hk
  refine inner_le_of_forall_extremePoints hK (fun v hv ↦ ?_) hs'
  have hsk := (abs_le.mp (hscore j (s j) (hs j))).1
  have hv_err := (abs_le.mp (hscore j v hv)).2
  have hmin := hsel j v hv
  linarith

end Theorem3

/-! ### Section 4.1: Proposition 2 (Other reciprocal step sizes and oracle accuracies) -/

section Proposition2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Finite-horizon weighted bound `\label{eq:fw-reciprocal-horizon}` for reciprocal step sizes
`γ k = α / (k + β)` (`0 < α ≤ β`): given any weighted cycling constant `C_w` for
`(T_K, U_*, A_*)`, any horizon `T ≥ 1`, and upper bounds `w_bar ≥ 0`, `B ≥ 0` on
`reciprocalWeight α β k` and `reciprocalScale α β k * δ k` over `1 ≤ k < T`,
`‖x T - x_star‖ ≤ C_w * (Metric.diam K + w_bar + B) / reciprocalScale α β T`. No oracle condition
at `k = 0` is required. -/
theorem affine_fw_reciprocal_horizon_bound {K : Set E} (hK : Convex.IsPolytope K) {L : E →ₗ[ℝ] E}
    {x_star : E} (hx_int : x_star ∈ intrinsicInterior ℝ K) {C_w : ℝ}
    (hCw : HasWeightedCyclingBound (vectorSpan ℝ K)
      (shiftedVertices hK (intrinsicInterior_subset hx_int)) (tangentOperator K L) C_w)
    {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) {a : E}
    (hvi : GameTheory.IsVariationalInequalitySol K (fun y ↦ L y + a) x_star)
    {x s : ℕ → E} {δ : ℕ → ℝ} (hx0 : x 0 ∈ K) (hs : ∀ k, s k ∈ K.extremePoints ℝ)
    (hstep : ∀ k, x (k + 1) = (1 - reciprocalStep α β k) • x k + reciprocalStep α β k • s k)
    (hopt : ∀ k, 1 ≤ k → ∀ s' ∈ K, ⟪L (x k) + a, s k⟫_ℝ ≤ ⟪L (x k) + a, s'⟫_ℝ + δ k)
    {T : ℕ} (hT : 1 ≤ T) {w_bar B : ℝ} (hw_nonneg : 0 ≤ w_bar) (hB_nonneg : 0 ≤ B)
    (hw_bar : ∀ k, 1 ≤ k → k < T → reciprocalWeight α β k ≤ w_bar)
    (hB_bar : ∀ k, 1 ≤ k → k < T → reciprocalScale α β k * δ k ≤ B) :
    ‖x T - x_star‖ ≤ C_w * (Metric.diam K + w_bar + B) / reciprocalScale α β T := by
  have hx_star : x_star ∈ K := intrinsicInterior_subset hx_int
  have hx_mem : ∀ k, x k ∈ K :=
    mem_of_reciprocal_fw_update hK.convex hα hαβ hx0 (fun k ↦ extremePoints_subset (hs k)) hstep
  let z : ℕ → vectorSpan ℝ K := fun k ↦
    reciprocalScale α β k • ⟨x k - x_star, vsub_mem_vectorSpan ℝ (hx_mem k) hx_star⟩
  let u : ℕ → vectorSpan ℝ K :=
    fun k ↦ ⟨s k - x_star, vsub_mem_vectorSpan ℝ (extremePoints_subset (hs k)) hx_star⟩
  have hseg : IsWeightedApproxSegment (shiftedVertices hK hx_star) (tangentOperator K L)
      w_bar B 1 T z (reciprocalWeight α β) u := by
    refine (isWeightedApproxSegment_iff _ _ _ _ _ _ _ _ _).mpr ⟨hT, fun k hk1 hkT ↦ ?_⟩
    refine ⟨mk_sub_mem_shiftedVertices hK hx_star (hs k), (reciprocalWeight_pos hα hαβ k).le,
      hw_bar k hk1 hkT, Subtype.ext ?_, ?_⟩
    · simpa [z, u] using reciprocalScale_smul_sub_succ hα hαβ hk1 (hstep k)
    · have hscore : ⟪tangentOperator K L (z k), u k⟫_ℝ ≤
          minLinearScore (shiftedVertices hK hx_star) (tangentOperator K L (z k)) +
            reciprocalScale α β k * δ k :=
        inner_tangentOperator_le_minLinearScore_of_forall_mem hK hx_int hvi
          (hx_mem k) (extremePoints_subset (hs k)) (reciprocalScale_pos hα hαβ k).le (hopt k hk1)
      linarith [hB_bar k hk1 hkT]
  have hz1_le : ‖z 1‖ ≤ Metric.diam K := by
    have h1 : ‖z 1‖ = dist (x 1) x_star := by
      simp [z, dist_eq_norm]
    rw [h1]
    exact Metric.dist_le_diam_of_mem hK.isCompact.isBounded (hx_mem 1) hx_star
  have hbound : ‖z T‖ ≤ C_w * (Metric.diam K + w_bar + B) := by
    have hseg_bd := hCw.norm_le_segment hw_nonneg hB_nonneg hseg hT le_rfl
    have hCw_nonneg : 0 ≤ C_w := by linarith [hCw.one_le]
    calc
      ‖z T‖ ≤ C_w * (w_bar + ‖z 1‖ + B) := hseg_bd
      _ ≤ C_w * (Metric.diam K + w_bar + B) :=
        mul_le_mul_of_nonneg_left (by linarith) hCw_nonneg
  have hρT_pos : 0 < reciprocalScale α β T := reciprocalScale_pos hα hαβ T
  have hzT_norm : ‖z T‖ = reciprocalScale α β T * ‖x T - x_star‖ := by
    rw [show ‖z T‖ = ‖reciprocalScale α β T • (x T - x_star)‖ from rfl, norm_smul,
      Real.norm_eq_abs, abs_of_pos hρT_pos]
  rw [le_div_iff₀ hρT_pos, mul_comm, ← hzT_norm]
  exact hbound

/-- Finite-horizon weighted bound `\label{eq:fw-reciprocal-horizon}` in exact finite-maximum form
over `1 ≤ k < T` (`T ≥ 2`). -/
theorem affine_fw_reciprocal_horizon_sup'_bound {K : Set E} (hK : Convex.IsPolytope K)
    {L : E →ₗ[ℝ] E} {x_star : E} (hx_int : x_star ∈ intrinsicInterior ℝ K) {C_w : ℝ}
    (hCw : HasWeightedCyclingBound (vectorSpan ℝ K)
      (shiftedVertices hK (intrinsicInterior_subset hx_int)) (tangentOperator K L) C_w)
    {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) {a : E}
    (hvi : GameTheory.IsVariationalInequalitySol K (fun y ↦ L y + a) x_star)
    {x s : ℕ → E} {δ : ℕ → ℝ} (hx0 : x 0 ∈ K) (hs : ∀ k, s k ∈ K.extremePoints ℝ)
    (hstep : ∀ k, x (k + 1) = (1 - reciprocalStep α β k) • x k + reciprocalStep α β k • s k)
    (hδ_nonneg : ∀ k, 1 ≤ k → 0 ≤ δ k)
    (hopt : ∀ k, 1 ≤ k → ∀ s' ∈ K, ⟪L (x k) + a, s k⟫_ℝ ≤ ⟪L (x k) + a, s'⟫_ℝ + δ k)
    {T : ℕ} (hT : 2 ≤ T) :
    let hne : (Finset.Ico 1 T).Nonempty := ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
    let w_bar_T : ℝ := (Finset.Ico 1 T).sup' hne (reciprocalWeight α β)
    let B_T : ℝ := (Finset.Ico 1 T).sup' hne (fun k ↦ reciprocalScale α β k * δ k)
    ‖x T - x_star‖ ≤ C_w * (Metric.diam K + w_bar_T + B_T) / reciprocalScale α β T := by
  intro hne w_bar_T B_T
  have h1mem : 1 ∈ Finset.Ico 1 T := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
  have hw0 : 0 ≤ w_bar_T :=
    (reciprocalWeight_pos hα hαβ 1).le.trans (Finset.le_sup' (reciprocalWeight α β) h1mem)
  have hB0 : 0 ≤ B_T :=
    (mul_nonneg (reciprocalScale_pos hα hαβ 1).le (hδ_nonneg 1 le_rfl)).trans
      (Finset.le_sup' (fun k ↦ reciprocalScale α β k * δ k) h1mem)
  exact affine_fw_reciprocal_horizon_bound hK hx_int hCw hα hαβ hvi hx0 hs hstep hopt
    (by omega : 1 ≤ T) hw0 hB0
    (fun k hk1 hkT ↦ Finset.le_sup' (reciprocalWeight α β) (Finset.mem_Ico.mpr ⟨hk1, hkT⟩))
    (fun k hk1 hkT ↦ Finset.le_sup' (fun j ↦ reciprocalScale α β j * δ j)
      (Finset.mem_Ico.mpr ⟨hk1, hkT⟩))

private theorem rpow_max_sub_div_rpow {x : ℝ} (hx : 1 ≤ x) (α r : ℝ) :
    x ^ max (α - r) 0 / x ^ α = 1 / x ^ min α r := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hexp : max (α - r) 0 - α = -min α r := by
    rcases le_total α r with h | h
    · rw [min_eq_left h, max_eq_right (by linarith)]; ring
    · rw [min_eq_right h, max_eq_left (by linarith)]; ring
  rw [← Real.rpow_sub hx0, hexp, Real.rpow_neg hx0.le, one_div]

private theorem one_div_rpow_le_of_le {x : ℝ} (hx : 1 ≤ x) {a b : ℝ} (hab : a ≤ b) :
    1 / x ^ b ≤ 1 / x ^ a := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hx0 a)
    (Real.rpow_le_rpow_of_exponent_le hx hab)

private theorem rpow_le_rpow_max_of_le {k T : ℕ} (hkT : k < T) (e : ℝ) :
    ((k : ℝ) + 1) ^ e ≤ ((T : ℝ) + 1) ^ max e 0 := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hkT_r : (k : ℝ) + 1 ≤ (T : ℝ) + 1 := by exact_mod_cast (by omega : k + 1 ≤ T + 1)
  exact (Real.rpow_le_rpow_of_exponent_le hk1 (le_max_left e 0)).trans
    (Real.rpow_le_rpow (by linarith) hkT_r (le_max_right e 0))

/-- **Proposition 2** (Exact-oracle reciprocal step-size rate `\label{eq:fw-reciprocal-exact}`):
for `0 < α ≤ β`, there exists `C_ex > 0` depending only on `(K, L, x_star, α, β)` (independent of
`a`, `x 0`, and vertex choices `s`, with no oracle condition at `k = 0`) such that every exact
reciprocal Frank–Wolfe trajectory satisfies
`‖x k - x_star‖ ≤ C_ex / ((k : ℝ) + 1) ^ min α 1` for all `k ≥ 1`. -/
theorem affine_fw_reciprocal_exact_rate (K : Set E) (hK : Convex.IsPolytope K) (L : E →ₗ[ℝ] E)
    {μ : ℝ} (hμ : 0 < μ) (hcoer : ∀ h ∈ vectorSpan ℝ K, μ * ‖h‖ ^ 2 ≤ ⟪L h, h⟫_ℝ) (x_star : E)
    (hx_int : x_star ∈ intrinsicInterior ℝ K) {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) :
    ∃ C_ex : ℝ, 0 < C_ex ∧
      ∀ (a : E), GameTheory.IsVariationalInequalitySol K (fun y ↦ L y + a) x_star →
      ∀ (x s : ℕ → E),
        x 0 ∈ K → (∀ k, s k ∈ K.extremePoints ℝ) →
        (∀ k, x (k + 1) = (1 - reciprocalStep α β k) • x k + reciprocalStep α β k • s k) →
        (∀ k, 1 ≤ k → ∀ s' ∈ K, ⟪L (x k) + a, s k⟫_ℝ ≤ ⟪L (x k) + a, s'⟫_ℝ) →
        ∀ k, 1 ≤ k → ‖x k - x_star‖ ≤ C_ex / ((k : ℝ) + 1) ^ min α 1 := by
  have hx_star : x_star ∈ K := intrinsicInterior_subset hx_int
  obtain ⟨C_w, hCw⟩ := exists_hasWeightedCyclingBound (shiftedVertices hK hx_star)
    (shiftedVertices_nonempty hK hx_star) (zero_mem_convexHull_shiftedVertices hK hx_star)
    (tangentOperator K L) (isCoerciveLinearMap_tangentOperator hμ hcoer)
  obtain ⟨c₀, hc₀, _, _, c₂, hc₂, hgrowth⟩ := exists_reciprocalScale_bounds hα hαβ
  have hCw_pos : 0 < C_w := lt_of_lt_of_le zero_lt_one hCw.one_le
  have hd_nonneg : 0 ≤ Metric.diam K := Metric.diam_nonneg
  let C_main : ℝ := C_w * (Metric.diam K + c₂) / c₀
  let C_ex : ℝ := max C_main (Metric.diam K * (2 : ℝ) ^ min α 1)
  have hC_main_pos : 0 < C_main := div_pos (mul_pos hCw_pos (by linarith)) hc₀
  refine ⟨C_ex, lt_of_lt_of_le hC_main_pos (le_max_left _ _),
    fun a hvi x s hx0 hs hstep hopt k hk ↦ ?_⟩
  have hx_mem : ∀ j, x j ∈ K :=
    mem_of_reciprocal_fw_update hK.convex hα hαβ hx0 (fun j ↦ extremePoints_subset (hs j)) hstep
  by_cases hk1 : k = 1
  · subst hk1
    have hdist : ‖x 1 - x_star‖ ≤ Metric.diam K := by
      simpa [dist_eq_norm] using
        Metric.dist_le_diam_of_mem hK.isCompact.isBounded (hx_mem 1) hx_star
    have h2pos : (0 : ℝ) < ((1 : ℕ) + 1 : ℝ) ^ min α 1 := Real.rpow_pos_of_pos (by norm_num) _
    rw [le_div_iff₀ h2pos]
    calc
      ‖x 1 - x_star‖ * ((1 : ℕ) + 1 : ℝ) ^ min α 1
          ≤ Metric.diam K * ((1 : ℕ) + 1 : ℝ) ^ min α 1 :=
        mul_le_mul_of_nonneg_right hdist h2pos.le
      _ = Metric.diam K * (2 : ℝ) ^ min α 1 := by norm_num
      _ ≤ C_ex := le_max_right _ _
  · let xk : ℝ := (k : ℝ) + 1
    have hxk1 : 1 ≤ xk := by dsimp [xk]; linarith [Nat.cast_nonneg (α := ℝ) k]
    have hxk0 : 0 < xk := lt_of_lt_of_le zero_lt_one hxk1
    let w_bar : ℝ := c₂ * xk ^ max (α - 1) 0
    have hw_nonneg : 0 ≤ w_bar := mul_nonneg hc₂.le (Real.rpow_nonneg hxk0.le _)
    have hhor := affine_fw_reciprocal_horizon_bound hK hx_int hCw hα hαβ hvi hx0 hs hstep
      (δ := fun _ ↦ 0) (fun j hj s' hs' ↦ by simpa using hopt j hj s' hs') hk hw_nonneg le_rfl
      (fun j hj1 hjk ↦ (hgrowth j hj1).2.2.trans
        (mul_le_mul_of_nonneg_left (rpow_le_rpow_max_of_le hjk (α - 1)) hc₂.le))
      (fun _ _ _ ↦ by simp)
    have hρk_ge : c₀ * xk ^ α ≤ reciprocalScale α β k := (hgrowth k hk).1
    have hnum_nonneg : 0 ≤ C_w * (Metric.diam K + w_bar) := by positivity
    have hdiv1 : C_w * (Metric.diam K + w_bar + 0) / reciprocalScale α β k ≤
        C_w * (Metric.diam K + w_bar) / (c₀ * xk ^ α) := by
      rw [add_zero]
      exact div_le_div_of_nonneg_left hnum_nonneg
        (mul_pos hc₀ (Real.rpow_pos_of_pos hxk0 α)) hρk_ge
    have hsplit : C_w * (Metric.diam K + w_bar) / (c₀ * xk ^ α) =
        (C_w * Metric.diam K / c₀) * (1 / xk ^ α) +
          (C_w * c₂ / c₀) * (xk ^ max (α - 1) 0 / xk ^ α) := by
      dsimp [w_bar]; field_simp [hc₀.ne', (Real.rpow_pos_of_pos hxk0 α).ne']
    have hterm1 : 1 / xk ^ α ≤ 1 / xk ^ min α 1 := one_div_rpow_le_of_le hxk1 (min_le_left α 1)
    have hterm2 : xk ^ max (α - 1) 0 / xk ^ α = 1 / xk ^ min α 1 := rpow_max_sub_div_rpow hxk1 α 1
    calc
      ‖x k - x_star‖ ≤ C_w * (Metric.diam K + w_bar) / (c₀ * xk ^ α) := hhor.trans hdiv1
      _ = (C_w * Metric.diam K / c₀) * (1 / xk ^ α) +
            (C_w * c₂ / c₀) * (1 / xk ^ min α 1) := by rw [hsplit, hterm2]
      _ ≤ (C_w * Metric.diam K / c₀) * (1 / xk ^ min α 1) +
            (C_w * c₂ / c₀) * (1 / xk ^ min α 1) := by gcongr
      _ = C_main / xk ^ min α 1 := by dsimp [C_main]; ring
      _ ≤ C_ex / xk ^ min α 1 :=
        div_le_div_of_nonneg_right (le_max_left _ _) (Real.rpow_pos_of_pos hxk0 _).le

/-- **Proposition 2** (Inexact-oracle reciprocal step-size rate
`\label{eq:fw-reciprocal-inexact}`): for `0 < α ≤ β` and any `p : ℝ` (in particular `p > 0`),
there exists `C_p > 0` depending only on `(K, L, x_star, α, β, p)` (independent of `a`, `D`,
`x 0`, vertex choices `s`, and `δ`, with no condition on `δ 0`) such that for every `D ≥ 0`, if
`δ k ≤ D * ((k : ℝ) + 1) ^ (-p)` for all `k ≥ 1`, then
`‖x k - x_star‖ ≤ C_p * (1 + D) / ((k : ℝ) + 1) ^ min α (min 1 p)` for all `k ≥ 1`. -/
theorem affine_fw_reciprocal_inexact_rate (K : Set E) (hK : Convex.IsPolytope K) (L : E →ₗ[ℝ] E)
    {μ : ℝ} (hμ : 0 < μ) (hcoer : ∀ h ∈ vectorSpan ℝ K, μ * ‖h‖ ^ 2 ≤ ⟪L h, h⟫_ℝ) (x_star : E)
    (hx_int : x_star ∈ intrinsicInterior ℝ K) {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) (p : ℝ) :
    ∃ C_p : ℝ, 0 < C_p ∧
      ∀ (a : E), GameTheory.IsVariationalInequalitySol K (fun y ↦ L y + a) x_star →
      ∀ (D : ℝ), 0 ≤ D → ∀ (x s : ℕ → E) (δ : ℕ → ℝ),
        x 0 ∈ K → (∀ k, s k ∈ K.extremePoints ℝ) →
        (∀ k, x (k + 1) = (1 - reciprocalStep α β k) • x k + reciprocalStep α β k • s k) →
        (∀ k, 1 ≤ k → ∀ s' ∈ K, ⟪L (x k) + a, s k⟫_ℝ ≤ ⟪L (x k) + a, s'⟫_ℝ + δ k) →
        (∀ k, 1 ≤ k → δ k ≤ D * ((k : ℝ) + 1) ^ (-p)) →
        ∀ k, 1 ≤ k → ‖x k - x_star‖ ≤ C_p * (1 + D) / ((k : ℝ) + 1) ^ min α (min 1 p) := by
  have hx_star : x_star ∈ K := intrinsicInterior_subset hx_int
  obtain ⟨C_w, hCw⟩ := exists_hasWeightedCyclingBound (shiftedVertices hK hx_star)
    (shiftedVertices_nonempty hK hx_star) (zero_mem_convexHull_shiftedVertices hK hx_star)
    (tangentOperator K L) (isCoerciveLinearMap_tangentOperator hμ hcoer)
  obtain ⟨c₀, hc₀, c₁, hc₁, c₂, hc₂, hgrowth⟩ := exists_reciprocalScale_bounds hα hαβ
  have hCw_pos : 0 < C_w := lt_of_lt_of_le zero_lt_one hCw.one_le
  have hd_nonneg : 0 ≤ Metric.diam K := Metric.diam_nonneg
  let C₁ : ℝ := C_w * (Metric.diam K + c₂) / c₀
  let C₂ : ℝ := C_w * c₁ / c₀
  let C_p : ℝ := max (max C₁ C₂) (Metric.diam K * (2 : ℝ) ^ min α (min 1 p))
  have hC₁_pos : 0 < C₁ := div_pos (mul_pos hCw_pos (by linarith)) hc₀
  have hC_p_pos : 0 < C_p := lt_of_lt_of_le hC₁_pos ((le_max_left C₁ C₂).trans (le_max_left _ _))
  refine ⟨C_p, hC_p_pos, fun a hvi D hD x s δ hx0 hs hstep hopt hδ k hk ↦ ?_⟩
  have hx_mem : ∀ j, x j ∈ K :=
    mem_of_reciprocal_fw_update hK.convex hα hαβ hx0 (fun j ↦ extremePoints_subset (hs j)) hstep
  by_cases hk1 : k = 1
  · subst hk1
    have hdist : ‖x 1 - x_star‖ ≤ Metric.diam K := by
      simpa [dist_eq_norm] using
        Metric.dist_le_diam_of_mem hK.isCompact.isBounded (hx_mem 1) hx_star
    have h2pos : (0 : ℝ) < ((1 : ℕ) + 1 : ℝ) ^ min α (min 1 p) :=
      Real.rpow_pos_of_pos (by norm_num) _
    rw [le_div_iff₀ h2pos]
    calc
      ‖x 1 - x_star‖ * ((1 : ℕ) + 1 : ℝ) ^ min α (min 1 p)
          ≤ Metric.diam K * ((1 : ℕ) + 1 : ℝ) ^ min α (min 1 p) :=
        mul_le_mul_of_nonneg_right hdist h2pos.le
      _ = Metric.diam K * (2 : ℝ) ^ min α (min 1 p) := by norm_num
      _ ≤ C_p := le_max_right _ _
      _ ≤ C_p * (1 + D) := by nlinarith [hC_p_pos, hD]
  · let xk : ℝ := (k : ℝ) + 1
    have hxk1 : 1 ≤ xk := by dsimp [xk]; linarith [Nat.cast_nonneg (α := ℝ) k]
    have hxk0 : 0 < xk := lt_of_lt_of_le zero_lt_one hxk1
    let w_bar : ℝ := c₂ * xk ^ max (α - 1) 0
    let B_k : ℝ := c₁ * D * xk ^ max (α - p) 0
    have hw_nonneg : 0 ≤ w_bar := mul_nonneg hc₂.le (Real.rpow_nonneg hxk0.le _)
    have hB_nonneg : 0 ≤ B_k := mul_nonneg (mul_nonneg hc₁.le hD) (Real.rpow_nonneg hxk0.le _)
    have hhor := affine_fw_reciprocal_horizon_bound hK hx_int hCw hα hαβ hvi hx0 hs hstep hopt
      hk hw_nonneg hB_nonneg
      (fun j hj1 hjk ↦ (hgrowth j hj1).2.2.trans
        (mul_le_mul_of_nonneg_left (rpow_le_rpow_max_of_le hjk (α - 1)) hc₂.le))
      (fun j hj1 hjk ↦ by
        have hj1_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
        have hstep1 : reciprocalScale α β j * δ j ≤
            (c₁ * ((j : ℝ) + 1) ^ α) * (D * ((j : ℝ) + 1) ^ (-p)) := by
          have h1 := mul_le_mul_of_nonneg_left (hδ j hj1) (reciprocalScale_pos hα hαβ j).le
          have h2 := mul_le_mul_of_nonneg_right (hgrowth j hj1).2.1
            (mul_nonneg hD (Real.rpow_nonneg hj1_pos.le (-p)))
          exact h1.trans h2
        have hcomb : (c₁ * ((j : ℝ) + 1) ^ α) * (D * ((j : ℝ) + 1) ^ (-p)) =
            c₁ * D * ((j : ℝ) + 1) ^ (α - p) := by
          rw [show (c₁ * ((j : ℝ) + 1) ^ α) * (D * ((j : ℝ) + 1) ^ (-p)) =
            c₁ * D * (((j : ℝ) + 1) ^ α * ((j : ℝ) + 1) ^ (-p)) by ring,
            ← Real.rpow_add hj1_pos, sub_eq_add_neg]
        exact hstep1.trans (hcomb.le.trans (mul_le_mul_of_nonneg_left
          (rpow_le_rpow_max_of_le hjk (α - p)) (mul_nonneg hc₁.le hD))))
    have hρk_ge : c₀ * xk ^ α ≤ reciprocalScale α β k := (hgrowth k hk).1
    have hdiv1 : C_w * (Metric.diam K + w_bar + B_k) / reciprocalScale α β k ≤
        C_w * (Metric.diam K + w_bar + B_k) / (c₀ * xk ^ α) :=
      div_le_div_of_nonneg_left (by positivity)
        (mul_pos hc₀ (Real.rpow_pos_of_pos hxk0 α)) hρk_ge
    have hsplit : C_w * (Metric.diam K + w_bar + B_k) / (c₀ * xk ^ α) =
        (C_w * Metric.diam K / c₀) * (1 / xk ^ α) +
          (C_w * c₂ / c₀) * (xk ^ max (α - 1) 0 / xk ^ α) +
          (C₂ * D) * (xk ^ max (α - p) 0 / xk ^ α) := by
      dsimp [w_bar, B_k, C₂]; field_simp [hc₀.ne', (Real.rpow_pos_of_pos hxk0 α).ne']
    let e_min : ℝ := min α (min 1 p)
    have h1 : 1 / xk ^ α ≤ 1 / xk ^ e_min := one_div_rpow_le_of_le hxk1 (min_le_left _ _)
    have h2 : xk ^ max (α - 1) 0 / xk ^ α ≤ 1 / xk ^ e_min := by
      rw [rpow_max_sub_div_rpow hxk1 α 1]
      exact one_div_rpow_le_of_le hxk1
        (le_min (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _)))
    have h3 : xk ^ max (α - p) 0 / xk ^ α ≤ 1 / xk ^ e_min := by
      rw [rpow_max_sub_div_rpow hxk1 α p]
      exact one_div_rpow_le_of_le hxk1
        (le_min (min_le_left _ _) ((min_le_right _ _).trans (min_le_right _ _)))
    have hC₁_le : C₁ ≤ C_p := (le_max_left C₁ C₂).trans (le_max_left _ _)
    have hC₂_le : C₂ ≤ C_p := (le_max_right C₁ C₂).trans (le_max_left _ _)
    have hmain_le : C_w * (Metric.diam K + w_bar + B_k) / (c₀ * xk ^ α) ≤
        C_p * (1 + D) / xk ^ e_min := by
      calc
        C_w * (Metric.diam K + w_bar + B_k) / (c₀ * xk ^ α)
            = (C_w * Metric.diam K / c₀) * (1 / xk ^ α) +
                (C_w * c₂ / c₀) * (xk ^ max (α - 1) 0 / xk ^ α) +
                (C₂ * D) * (xk ^ max (α - p) 0 / xk ^ α) := hsplit
        _ ≤ (C_w * Metric.diam K / c₀) * (1 / xk ^ e_min) +
              (C_w * c₂ / c₀) * (1 / xk ^ e_min) +
              (C₂ * D) * (1 / xk ^ e_min) := by gcongr
        _ = (C₁ + C₂ * D) / xk ^ e_min := by dsimp [C₁]; ring
        _ ≤ (C_p + C_p * D) / xk ^ e_min :=
            div_le_div_of_nonneg_right (by nlinarith) (Real.rpow_pos_of_pos hxk0 e_min).le
        _ = C_p * (1 + D) / xk ^ e_min := by ring
    exact (hhor.trans hdiv1).trans hmain_le

/-- Exact maximum weight over `1 ≤ k < T` (`T ≥ 2`) for the schedule `γ k = 2 / (k + 2)`:
`max_{1 ≤ k < T} reciprocalWeight 2 2 k = T`. -/
theorem reciprocalWeight_two_two_sup' {T : ℕ} (hT : 2 ≤ T) :
    (Finset.Ico 1 T).sup' ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩ (reciprocalWeight 2 2) =
      (T : ℝ) := by
  let hne : (Finset.Ico 1 T).Nonempty := ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  refine le_antisymm ((Finset.sup'_le_iff hne _).mpr fun k hk ↦ ?_) ?_
  · rw [Finset.mem_Ico] at hk
    rw [reciprocalWeight_two_two k hk.1]
    exact_mod_cast (by omega : k + 1 ≤ T)
  · have hmem : T - 1 ∈ Finset.Ico 1 T := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hval : reciprocalWeight 2 2 (T - 1) = (T : ℝ) := by
      rw [reciprocalWeight_two_two (T - 1) (by omega), Nat.cast_sub (by omega : 1 ≤ T)]; simp
    exact hval.symm.le.trans (Finset.le_sup' (reciprocalWeight 2 2) hmem)

/-- Explicit horizon bound for `γ k = 2 / (k + 2)` and exact oracles: with the weighted cycling
constant `C_w` of Corollary 1, `‖x T - x_star‖ ≤ 2 * C_w * (Metric.diam K + T) / (T * (T + 1))`
for every integer `T ≥ 2`. -/
theorem affine_fw_step_two_two_rate {K : Set E} (hK : Convex.IsPolytope K) {L : E →ₗ[ℝ] E}
    {x_star : E} (hx_int : x_star ∈ intrinsicInterior ℝ K) {C_w : ℝ}
    (hCw : HasWeightedCyclingBound (vectorSpan ℝ K)
      (shiftedVertices hK (intrinsicInterior_subset hx_int)) (tangentOperator K L) C_w)
    {a : E} (hvi : GameTheory.IsVariationalInequalitySol K (fun y ↦ L y + a) x_star)
    {x s : ℕ → E} (hx0 : x 0 ∈ K) (hs : ∀ k, s k ∈ K.extremePoints ℝ)
    (hstep : ∀ k, x (k + 1) = (1 - reciprocalStep 2 2 k) • x k + reciprocalStep 2 2 k • s k)
    (hopt : ∀ k, 1 ≤ k → ∀ s' ∈ K, ⟪L (x k) + a, s k⟫_ℝ ≤ ⟪L (x k) + a, s'⟫_ℝ)
    {T : ℕ} (hT : 2 ≤ T) :
    ‖x T - x_star‖ ≤ 2 * C_w * (Metric.diam K + (T : ℝ)) / ((T : ℝ) * ((T : ℝ) + 1)) := by
  have hhor := affine_fw_reciprocal_horizon_bound hK hx_int hCw zero_lt_two le_rfl hvi hx0 hs
    hstep (δ := fun _ ↦ 0) (fun k hk s' hs' ↦ by simpa using hopt k hk s' hs') (by omega : 1 ≤ T)
    (Nat.cast_nonneg T) le_rfl
    (fun k hk1 hkT ↦ by
      rw [reciprocalWeight_two_two k hk1]; exact_mod_cast (by omega : k + 1 ≤ T))
    (fun _ _ _ ↦ by simp)
  rw [reciprocalScale_two_two T (by omega), add_zero] at hhor
  have hT_ne : (T : ℝ) ≠ 0 := by positivity
  have hT1_ne : (T : ℝ) + 1 ≠ 0 := by positivity
  refine hhor.trans_eq ?_
  field_simp [hT_ne, hT1_ne]

end Proposition2

/-! ### Section 4.1: Quadratic saddle-point illustration -/

section ProductPolytope

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]

/-- The `L²`-product image `WithLp.toLp 2 '' (X ×ˢ Y)` of two convex polytopes is a convex
polytope. -/
theorem isPolytope_toLp_prod {X : Set E₁} {Y : Set E₂} (hX : Convex.IsPolytope X)
    (hY : Convex.IsPolytope Y) :
    Convex.IsPolytope (WithLp.toLp 2 '' (X ×ˢ Y)) := by
  have hprod : X ×ˢ Y =
      (LinearMap.inl ℝ E₁ E₂ '' X) + (LinearMap.inr ℝ E₁ E₂ '' Y) := by
    ext ⟨x, y⟩
    simp only [Set.mem_prod, Set.mem_add, Set.mem_image, LinearMap.coe_inl, LinearMap.coe_inr]
    refine ⟨fun ⟨hx, hy⟩ ↦ ⟨(x, 0), ⟨x, hx, rfl⟩, (0, y), ⟨y, hy, rfl⟩, by simp⟩, ?_⟩
    rintro ⟨_, ⟨x', hx', rfl⟩, _, ⟨y', hy', rfl⟩, hxy⟩
    simp only [Prod.mk_add_mk, add_zero, zero_add, Prod.mk.injEq] at hxy
    exact ⟨hxy.1 ▸ hx', hxy.2 ▸ hy'⟩
  have hXY : Convex.IsPolytope (X ×ˢ Y) := by
    rw [hprod]
    exact (hX.image_linearMap (LinearMap.inl ℝ E₁ E₂)).add
      (hY.image_linearMap (LinearMap.inr ℝ E₁ E₂))
  exact hXY.image_linearMap (WithLp.linearEquiv 2 ℝ (E₁ × E₂)).symm.toLinearMap

/-- The extreme points of `WithLp.toLp 2 '' (X ×ˢ Y)` are the images of pairs of extreme points
of `X` and `Y`. -/
theorem extremePoints_toLp_prod (X : Set E₁) (Y : Set E₂) :
    (WithLp.toLp 2 '' (X ×ˢ Y)).extremePoints ℝ =
      WithLp.toLp 2 '' (X.extremePoints ℝ ×ˢ Y.extremePoints ℝ) := by
  rw [← extremePoints_prod]
  exact (image_extremePoints (WithLp.linearEquiv 2 ℝ (E₁ × E₂)).symm (X ×ˢ Y)).symm

/-- Membership of `WithLp.toLp 2 (s_x, s_y)` in the extreme points of
`WithLp.toLp 2 '' (X ×ˢ Y)`. -/
theorem mem_extremePoints_toLp_prod_iff {X : Set E₁} {Y : Set E₂}
    {s_x : E₁} {s_y : E₂} :
    WithLp.toLp 2 (s_x, s_y) ∈ (WithLp.toLp 2 '' (X ×ˢ Y)).extremePoints ℝ ↔
      s_x ∈ X.extremePoints ℝ ∧ s_y ∈ Y.extremePoints ℝ := by
  rw [extremePoints_toLp_prod, (WithLp.toLp_injective 2).mem_set_image, Set.mem_prod]

/-- The intrinsic interior of `WithLp.toLp 2 '' (X ×ˢ Y)` is the image of
`intrinsicInterior ℝ X ×ˢ intrinsicInterior ℝ Y`. -/
theorem intrinsicInterior_toLp_prod (X : Set E₁) (Y : Set E₂) :
    intrinsicInterior ℝ (WithLp.toLp 2 '' (X ×ˢ Y)) =
      WithLp.toLp 2 '' (intrinsicInterior ℝ X ×ˢ intrinsicInterior ℝ Y) := by
  let e := (WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).symm.toContinuousAffineEquiv
  change intrinsicInterior ℝ (e '' (X ×ˢ Y)) =
    e '' (intrinsicInterior ℝ X ×ˢ intrinsicInterior ℝ Y)
  rw [e.intrinsicInterior_image, intrinsicInterior_prod_eq]

/-- Membership of `WithLp.toLp 2 (x, y)` in the intrinsic interior of
`WithLp.toLp 2 '' (X ×ˢ Y)`. -/
theorem mem_intrinsicInterior_toLp_prod_iff {X : Set E₁} {Y : Set E₂}
    {x : E₁} {y : E₂} :
    WithLp.toLp 2 (x, y) ∈ intrinsicInterior ℝ (WithLp.toLp 2 '' (X ×ˢ Y)) ↔
      x ∈ intrinsicInterior ℝ X ∧ y ∈ intrinsicInterior ℝ Y := by
  rw [intrinsicInterior_toLp_prod, (WithLp.toLp_injective 2).mem_set_image, Set.mem_prod]

/-- Separable approximate LMO: factorwise approximate linear minimizers over `X` and `Y` with
tolerances `δ₁` and `δ₂` combine to a `(δ₁ + δ₂)`-approximate linear minimizer over
`WithLp.toLp 2 '' (X ×ˢ Y)`. -/
theorem separable_lmo_approx {X : Set E₁} {Y : Set E₂} {g₁ s_x : E₁} {g₂ s_y : E₂} {δ₁ δ₂ : ℝ}
    (hx : ∀ x ∈ X, ⟪g₁, s_x⟫_ℝ ≤ ⟪g₁, x⟫_ℝ + δ₁)
    (hy : ∀ y ∈ Y, ⟪g₂, s_y⟫_ℝ ≤ ⟪g₂, y⟫_ℝ + δ₂) :
    ∀ ξ ∈ WithLp.toLp 2 '' (X ×ˢ Y),
      ⟪WithLp.toLp 2 (g₁, g₂), WithLp.toLp 2 (s_x, s_y)⟫_ℝ ≤
        ⟪WithLp.toLp 2 (g₁, g₂), ξ⟫_ℝ + (δ₁ + δ₂) := by
  rintro _ ⟨⟨x, y⟩, ⟨hx_mem, hy_mem⟩, rfl⟩
  simp only [WithLp.prod_inner_apply]
  linarith [hx x hx_mem, hy y hy_mem]

/-- Separable exact LMO characterization: for `s_x ∈ X` and `s_y ∈ Y`, `WithLp.toLp 2 (s_x, s_y)`
minimizes `⟪WithLp.toLp 2 (g₁, g₂), ·⟫_ℝ` over `WithLp.toLp 2 '' (X ×ˢ Y)` if and only if `s_x`
minimizes `⟪g₁, ·⟫_ℝ` over `X` and `s_y` minimizes `⟪g₂, ·⟫_ℝ` over `Y`. -/
theorem separable_lmo_exact_iff {X : Set E₁} {Y : Set E₂} {g₁ s_x : E₁} {g₂ s_y : E₂}
    (hsx : s_x ∈ X) (hsy : s_y ∈ Y) :
    (∀ ξ ∈ WithLp.toLp 2 '' (X ×ˢ Y),
        ⟪WithLp.toLp 2 (g₁, g₂), WithLp.toLp 2 (s_x, s_y)⟫_ℝ ≤ ⟪WithLp.toLp 2 (g₁, g₂), ξ⟫_ℝ) ↔
      (∀ x ∈ X, ⟪g₁, s_x⟫_ℝ ≤ ⟪g₁, x⟫_ℝ) ∧ (∀ y ∈ Y, ⟪g₂, s_y⟫_ℝ ≤ ⟪g₂, y⟫_ℝ) := by
  refine ⟨fun h ↦ ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩, fun ⟨hx, hy⟩ ↦ ?_⟩
  · have h1 := h (WithLp.toLp 2 (x, s_y)) ⟨(x, s_y), ⟨hx, hsy⟩, rfl⟩
    simp only [WithLp.prod_inner_apply] at h1; linarith
  · have h1 := h (WithLp.toLp 2 (s_x, y)) ⟨(s_x, y), ⟨hsx, hy⟩, rfl⟩
    simp only [WithLp.prod_inner_apply] at h1; linarith
  · simpa using separable_lmo_approx (δ₁ := 0) (δ₂ := 0) (fun x hx' ↦ by simpa using hx x hx')
      (fun y hy' ↦ by simpa using hy y hy')

/-- Separation of the linear minimization infimum across the `L²`-product of nonempty compact
sets `X` and `Y`. -/
theorem sInf_inner_toLp_prod {X : Set E₁} {Y : Set E₂} (hXne : X.Nonempty) (hXcomp : IsCompact X)
    (hYne : Y.Nonempty) (hYcomp : IsCompact Y) (g₁ : E₁) (g₂ : E₂) :
    sInf ((fun ξ ↦ ⟪WithLp.toLp 2 (g₁, g₂), ξ⟫_ℝ) '' (WithLp.toLp 2 '' (X ×ˢ Y))) =
      sInf ((fun x ↦ ⟪g₁, x⟫_ℝ) '' X) + sInf ((fun y ↦ ⟪g₂, y⟫_ℝ) '' Y) := by
  have hcontX : Continuous (fun x : E₁ ↦ ⟪g₁, x⟫_ℝ) := continuous_const.inner continuous_id
  have hcontY : Continuous (fun y : E₂ ↦ ⟪g₂, y⟫_ℝ) := continuous_const.inner continuous_id
  obtain ⟨x₀, hx₀, hx₀_min⟩ := hXcomp.exists_isMinOn hXne hcontX.continuousOn
  obtain ⟨y₀, hy₀, hy₀_min⟩ := hYcomp.exists_isMinOn hYne hcontY.continuousOn
  have hX_inf : sInf ((fun x ↦ ⟪g₁, x⟫_ℝ) '' X) = ⟪g₁, x₀⟫_ℝ :=
    le_antisymm (csInf_le (hXcomp.image hcontX).bddBelow (Set.mem_image_of_mem _ hx₀))
      (le_csInf (hXne.image _) (by rintro _ ⟨x, hx, rfl⟩; exact hx₀_min hx))
  have hY_inf : sInf ((fun y ↦ ⟪g₂, y⟫_ℝ) '' Y) = ⟪g₂, y₀⟫_ℝ :=
    le_antisymm (csInf_le (hYcomp.image hcontY).bddBelow (Set.mem_image_of_mem _ hy₀))
      (le_csInf (hYne.image _) (by rintro _ ⟨y, hy, rfl⟩; exact hy₀_min hy))
  have hlb : ∀ r ∈ (fun ξ ↦ ⟪WithLp.toLp 2 (g₁, g₂), ξ⟫_ℝ) '' (WithLp.toLp 2 '' (X ×ˢ Y)),
      ⟪g₁, x₀⟫_ℝ + ⟪g₂, y₀⟫_ℝ ≤ r := by
    rintro _ ⟨_, ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩, rfl⟩
    simp only [WithLp.prod_inner_apply]
    exact add_le_add (hx₀_min hx) (hy₀_min hy)
  rw [hX_inf, hY_inf]
  refine le_antisymm (csInf_le ⟨_, hlb⟩ ⟨WithLp.toLp 2 (x₀, y₀),
      ⟨(x₀, y₀), ⟨hx₀, hy₀⟩, rfl⟩, by simp⟩)
    (le_csInf ((hXne.prod hYne).image _ |>.image _) hlb)

end ProductPolytope

section QuadraticSaddlePoint

/-- A pair `(x_star, y_star)` is a saddle point of `L : α → β → ℝ` on `X × Y` if `x_star ∈ X`,
`y_star ∈ Y`, and `L x_star y ≤ L x_star y_star ≤ L x y_star` for all `x ∈ X` and `y ∈ Y`. -/
def IsSaddlePointOn {α β : Type*} (X : Set α) (Y : Set β) (L : α → β → ℝ)
    (x_star : α) (y_star : β) : Prop :=
  x_star ∈ X ∧ y_star ∈ Y ∧
    (∀ y ∈ Y, L x_star y ≤ L x_star y_star) ∧
    (∀ x ∈ X, L x_star y_star ≤ L x y_star)

theorem isSaddlePointOn_def {α β : Type*} (X : Set α) (Y : Set β) (L : α → β → ℝ)
    (x_star : α) (y_star : β) :
    IsSaddlePointOn X Y L x_star y_star =
      (x_star ∈ X ∧ y_star ∈ Y ∧
        (∀ y ∈ Y, L x_star y ≤ L x_star y_star) ∧
        (∀ x ∈ X, L x_star y_star ≤ L x y_star)) := by
  unfold IsSaddlePointOn; rfl

@[simp, grind =] theorem isSaddlePointOn_iff {α β : Type*} (X : Set α) (Y : Set β) (L : α → β → ℝ)
    (x_star : α) (y_star : β) :
    IsSaddlePointOn X Y L x_star y_star ↔
      x_star ∈ X ∧ y_star ∈ Y ∧
        (∀ y ∈ Y, L x_star y ≤ L x_star y_star) ∧
        (∀ x ∈ X, L x_star y_star ≤ L x y_star) := by
  unfold IsSaddlePointOn; rfl

/-- Quadratic saddle-point Lagrangian `\label{eq:quadratic-saddle-model}`:
`ℒ(x, y) = (1/2) ⟪Q x, x⟫_ℝ + ⟪x, M y⟫_ℝ - (1/2) ⟪R y, y⟫_ℝ + ⟪b, x⟫_ℝ - ⟪c, y⟫_ℝ`. -/
noncomputable def quadraticSaddleLagrangian {p q : ℕ}
    (Q : Matrix (Fin p) (Fin p) ℝ) (R : Matrix (Fin q) (Fin q) ℝ)
    (M : Matrix (Fin p) (Fin q) ℝ) (b : EuclideanSpace ℝ (Fin p))
    (c : EuclideanSpace ℝ (Fin q)) (x : EuclideanSpace ℝ (Fin p))
    (y : EuclideanSpace ℝ (Fin q)) : ℝ :=
  (1 / 2 : ℝ) * ⟪Matrix.toEuclideanLin Q x, x⟫_ℝ +
    ⟪x, Matrix.toEuclideanLin M y⟫_ℝ -
    (1 / 2 : ℝ) * ⟪Matrix.toEuclideanLin R y, y⟫_ℝ +
    ⟪b, x⟫_ℝ - ⟪c, y⟫_ℝ

theorem quadraticSaddleLagrangian_def {p q : ℕ}
    (Q : Matrix (Fin p) (Fin p) ℝ) (R : Matrix (Fin q) (Fin q) ℝ)
    (M : Matrix (Fin p) (Fin q) ℝ) (b : EuclideanSpace ℝ (Fin p))
    (c : EuclideanSpace ℝ (Fin q)) (x : EuclideanSpace ℝ (Fin p))
    (y : EuclideanSpace ℝ (Fin q)) :
    quadraticSaddleLagrangian Q R M b c x y =
      (1 / 2 : ℝ) * ⟪Matrix.toEuclideanLin Q x, x⟫_ℝ +
        ⟪x, Matrix.toEuclideanLin M y⟫_ℝ -
        (1 / 2 : ℝ) * ⟪Matrix.toEuclideanLin R y, y⟫_ℝ +
        ⟪b, x⟫_ℝ - ⟪c, y⟫_ℝ := by
  unfold quadraticSaddleLagrangian; rfl

@[simp, grind =] theorem quadraticSaddleLagrangian_apply {p q : ℕ}
    (Q : Matrix (Fin p) (Fin p) ℝ) (R : Matrix (Fin q) (Fin q) ℝ)
    (M : Matrix (Fin p) (Fin q) ℝ) (b : EuclideanSpace ℝ (Fin p))
    (c : EuclideanSpace ℝ (Fin q)) (x : EuclideanSpace ℝ (Fin p))
    (y : EuclideanSpace ℝ (Fin q)) :
    quadraticSaddleLagrangian Q R M b c x y =
      (1 / 2 : ℝ) * ⟪Matrix.toEuclideanLin Q x, x⟫_ℝ +
        ⟪x, Matrix.toEuclideanLin M y⟫_ℝ -
        (1 / 2 : ℝ) * ⟪Matrix.toEuclideanLin R y, y⟫_ℝ +
        ⟪b, x⟫_ℝ - ⟪c, y⟫_ℝ := by
  unfold quadraticSaddleLagrangian; rfl

/-- Linear block saddle operator `L(x, y) = (Q x + M y, -Mᵀ x + R y)` from
`\label{eq:saddle-operator}` on
`WithLp 2 (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q))`. -/
noncomputable def saddleBlockLinear {p q : ℕ}
    (Q : Matrix (Fin p) (Fin p) ℝ) (R : Matrix (Fin q) (Fin q) ℝ)
    (M : Matrix (Fin p) (Fin q) ℝ) :
    WithLp 2 (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) →ₗ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) where
  toFun ξ := WithLp.toLp 2
    (Matrix.toEuclideanLin Q (WithLp.ofLp ξ).1 + Matrix.toEuclideanLin M (WithLp.ofLp ξ).2,
      -Matrix.toEuclideanLin Mᵀ (WithLp.ofLp ξ).1 + Matrix.toEuclideanLin R (WithLp.ofLp ξ).2)
  map_add' ξ₁ ξ₂ := by
    apply (WithLp.ofLp_injective 2)
    ext <;> simp [map_add] <;> abel
  map_smul' r ξ := by
    apply (WithLp.ofLp_injective 2)
    ext <;> simp [map_smul, smul_add, smul_neg]

theorem saddleBlockLinear_def {p q : ℕ}
    (Q : Matrix (Fin p) (Fin p) ℝ) (R : Matrix (Fin q) (Fin q) ℝ)
    (M : Matrix (Fin p) (Fin q) ℝ)
    (ξ : WithLp 2 (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q))) :
    saddleBlockLinear Q R M ξ = WithLp.toLp 2
      (Matrix.toEuclideanLin Q (WithLp.ofLp ξ).1 + Matrix.toEuclideanLin M (WithLp.ofLp ξ).2,
        -Matrix.toEuclideanLin Mᵀ (WithLp.ofLp ξ).1 + Matrix.toEuclideanLin R (WithLp.ofLp ξ).2)
      := by
  unfold saddleBlockLinear; rfl

@[simp, grind =] theorem saddleBlockLinear_apply {p q : ℕ}
    (Q : Matrix (Fin p) (Fin p) ℝ) (R : Matrix (Fin q) (Fin q) ℝ)
    (M : Matrix (Fin p) (Fin q) ℝ)
    (x : EuclideanSpace ℝ (Fin p)) (y : EuclideanSpace ℝ (Fin q)) :
    saddleBlockLinear Q R M (WithLp.toLp 2 (x, y)) = WithLp.toLp 2
      (Matrix.toEuclideanLin Q x + Matrix.toEuclideanLin M y,
        -Matrix.toEuclideanLin Mᵀ x + Matrix.toEuclideanLin R y) := by
  rw [saddleBlockLinear_def]

/-- Affine saddle operator `Φ(ξ) = L ξ + (b, c)` from `\label{eq:saddle-operator}`. -/
noncomputable def saddleAffineOp {p q : ℕ}
    (Q : Matrix (Fin p) (Fin p) ℝ) (R : Matrix (Fin q) (Fin q) ℝ)
    (M : Matrix (Fin p) (Fin q) ℝ) (b : EuclideanSpace ℝ (Fin p))
    (c : EuclideanSpace ℝ (Fin q))
    (ξ : WithLp 2 (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q))) :
    WithLp 2 (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) :=
  saddleBlockLinear Q R M ξ + WithLp.toLp 2 (b, c)

theorem saddleAffineOp_def {p q : ℕ}
    (Q : Matrix (Fin p) (Fin p) ℝ) (R : Matrix (Fin q) (Fin q) ℝ)
    (M : Matrix (Fin p) (Fin q) ℝ) (b : EuclideanSpace ℝ (Fin p))
    (c : EuclideanSpace ℝ (Fin q))
    (ξ : WithLp 2 (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q))) :
    saddleAffineOp Q R M b c ξ = saddleBlockLinear Q R M ξ + WithLp.toLp 2 (b, c) := by
  unfold saddleAffineOp; rfl

@[simp, grind =] theorem saddleAffineOp_apply {p q : ℕ}
    (Q : Matrix (Fin p) (Fin p) ℝ) (R : Matrix (Fin q) (Fin q) ℝ)
    (M : Matrix (Fin p) (Fin q) ℝ) (b : EuclideanSpace ℝ (Fin p))
    (c : EuclideanSpace ℝ (Fin q))
    (x : EuclideanSpace ℝ (Fin p)) (y : EuclideanSpace ℝ (Fin q)) :
    saddleAffineOp Q R M b c (WithLp.toLp 2 (x, y)) = WithLp.toLp 2
      (Matrix.toEuclideanLin Q x + Matrix.toEuclideanLin M y + b,
        -Matrix.toEuclideanLin Mᵀ x + Matrix.toEuclideanLin R y + c) := by
  rw [saddleAffineOp_def, saddleBlockLinear_apply]
  apply WithLp.ofLp_injective 2
  ext <;> simp

/-- Real transpose–adjoint inner product identity for `Matrix.toEuclideanLin`. -/
theorem inner_toEuclideanLin_transpose {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ)
    (x : EuclideanSpace ℝ (Fin p)) (y : EuclideanSpace ℝ (Fin q)) :
    ⟪Matrix.toEuclideanLin M y, x⟫_ℝ = ⟪y, Matrix.toEuclideanLin Mᵀ x⟫_ℝ := by
  have hadj : Matrix.toEuclideanLin Mᵀ = LinearMap.adjoint (Matrix.toEuclideanLin M) := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint M
  rw [hadj, LinearMap.adjoint_inner_right]

/-- A real Hermitian (symmetric) matrix induces a symmetric endomorphism of `EuclideanSpace`. -/
theorem isSymmetric_toEuclideanLin_of_isHermitian {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) : (Matrix.toEuclideanLin A).IsSymmetric := by
  intro x y
  have hAt : Aᵀ = A := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.eq
  simpa [hAt] using inner_toEuclideanLin_transpose A y x

private theorem inner_toEuclideanLin_pos_of_posDef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    0 < ⟪Matrix.toEuclideanLin A x, x⟫_ℝ := by
  have hx_ofLp : x.ofLp ≠ 0 := fun h0 ↦ hx (by ext i; exact congrFun h0 i)
  have hdot : ⟪Matrix.toEuclideanLin A x, x⟫_ℝ = x.ofLp ⬝ᵥ (A *ᵥ x.ofLp) := by
    rw [PiLp.inner_apply, dotProduct]
    exact Finset.sum_congr rfl fun _ _ ↦ rfl
  rw [hdot]
  simpa only [star_trivial] using hA.dotProduct_mulVec_pos hx_ofLp

private theorem inner_toEuclideanLin_nonneg_of_posDef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ ⟪Matrix.toEuclideanLin A x, x⟫_ℝ := by
  by_cases hx : x = 0
  · simp [hx]
  · exact (inner_toEuclideanLin_pos_of_posDef hA hx).le

/-- Quadratic-form cancellation: `⟪saddleBlockLinear Q R M ξ, ξ⟫_ℝ = ⟪Q x, x⟫_ℝ + ⟪R y, y⟫_ℝ`,
completely independent of the bilinear coupling `M`. -/
theorem inner_saddleBlockLinear_self {p q : ℕ}
    (Q : Matrix (Fin p) (Fin p) ℝ) (R : Matrix (Fin q) (Fin q) ℝ)
    (M : Matrix (Fin p) (Fin q) ℝ)
    (ξ : WithLp 2 (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q))) :
    ⟪saddleBlockLinear Q R M ξ, ξ⟫_ℝ =
      ⟪Matrix.toEuclideanLin Q (WithLp.ofLp ξ).1, (WithLp.ofLp ξ).1⟫_ℝ +
        ⟪Matrix.toEuclideanLin R (WithLp.ofLp ξ).2, (WithLp.ofLp ξ).2⟫_ℝ := by
  rw [saddleBlockLinear_def, WithLp.prod_inner_apply]
  simp only [inner_add_left, inner_neg_left]
  have hcancel : ⟪Matrix.toEuclideanLin M (WithLp.ofLp ξ).2, (WithLp.ofLp ξ).1⟫_ℝ =
      ⟪Matrix.toEuclideanLin Mᵀ (WithLp.ofLp ξ).1, (WithLp.ofLp ξ).2⟫_ℝ := by
    rw [inner_toEuclideanLin_transpose, real_inner_comm]
  linarith

/-- Symmetric part of `saddleBlockLinear Q R M`: for symmetric `Q` and `R`,
`(1 / 2 : ℝ) • (L + L^*) = saddleBlockLinear Q R 0 = diag(Q, R)`. -/
theorem symmPart_saddleBlockLinear {p q : ℕ}
    {Q : Matrix (Fin p) (Fin p) ℝ} (hQ : Q.IsHermitian)
    {R : Matrix (Fin q) (Fin q) ℝ} (hR : R.IsHermitian)
    (M : Matrix (Fin p) (Fin q) ℝ) :
    (1 / 2 : ℝ) • (saddleBlockLinear Q R M + LinearMap.adjoint (saddleBlockLinear Q R M)) =
      saddleBlockLinear Q R 0 := by
  have hadj : LinearMap.adjoint (saddleBlockLinear Q R M) = saddleBlockLinear Q R (-M) := by
    refine (LinearMap.eq_adjoint_iff (saddleBlockLinear Q R (-M))
      (saddleBlockLinear Q R M)).mpr (fun ξ₁ ξ₂ ↦ ?_) |>.symm
    rw [saddleBlockLinear_def, saddleBlockLinear_def, WithLp.prod_inner_apply,
      WithLp.prod_inner_apply]
    simp only [inner_add_left, inner_add_right, inner_neg_left, inner_neg_right,
      Matrix.transpose_neg, map_neg, LinearMap.neg_apply, neg_neg]
    have hQ_eq :=
      isSymmetric_toEuclideanLin_of_isHermitian hQ (WithLp.ofLp ξ₁).1 (WithLp.ofLp ξ₂).1
    have hR_eq :=
      isSymmetric_toEuclideanLin_of_isHermitian hR (WithLp.ofLp ξ₁).2 (WithLp.ofLp ξ₂).2
    have hM1 : ⟪Matrix.toEuclideanLin M (WithLp.ofLp ξ₁).2, (WithLp.ofLp ξ₂).1⟫_ℝ =
        ⟪(WithLp.ofLp ξ₁).2, Matrix.toEuclideanLin Mᵀ (WithLp.ofLp ξ₂).1⟫_ℝ :=
      inner_toEuclideanLin_transpose M (WithLp.ofLp ξ₂).1 (WithLp.ofLp ξ₁).2
    have hM2 : ⟪(WithLp.ofLp ξ₁).1, Matrix.toEuclideanLin M (WithLp.ofLp ξ₂).2⟫_ℝ =
        ⟪Matrix.toEuclideanLin Mᵀ (WithLp.ofLp ξ₁).1, (WithLp.ofLp ξ₂).2⟫_ℝ := by
      rw [real_inner_comm, inner_toEuclideanLin_transpose, real_inner_comm]
    rw [hQ_eq, hR_eq, hM1, hM2]
    ring
  rw [hadj]
  ext ξ
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_) <;>
    · simp only [LinearMap.smul_apply, LinearMap.add_apply, saddleBlockLinear_def,
        WithLp.ofLp_smul, WithLp.ofLp_add, WithLp.ofLp_toLp, map_neg, LinearMap.neg_apply]
      ext i; simp; ring

private theorem nontrivial_euclideanSpace_of_neZero (n : ℕ) [NeZero n] :
    Nontrivial (EuclideanSpace ℝ (Fin n)) := by
  refine ⟨⟨EuclideanSpace.single ⟨0, NeZero.pos n⟩ 1, 0, fun h0 ↦ ?_⟩⟩
  have := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, NeZero.pos n⟩) h0
  simp at this

/-- Coercivity of `saddleBlockLinear Q R M` with explicit modulus
`μ = min (minEigenvalue Q) (minEigenvalue R) > 0`, completely independent of the coupling `M`. -/
theorem saddleBlockLinear_coercive_minEigenvalue {p q : ℕ} [NeZero p] [NeZero q]
    {Q : Matrix (Fin p) (Fin p) ℝ} (hQ : Q.PosDef)
    {R : Matrix (Fin q) (Fin q) ℝ} (hR : R.PosDef)
    (M : Matrix (Fin p) (Fin q) ℝ) :
    let μ := min (minEigenvalue (isSymmetric_toEuclideanLin_of_isHermitian hQ.isHermitian))
      (minEigenvalue (isSymmetric_toEuclideanLin_of_isHermitian hR.isHermitian))
    0 < μ ∧ ∀ ξ : WithLp 2 (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)),
      μ * ‖ξ‖ ^ 2 ≤ ⟪saddleBlockLinear Q R M ξ, ξ⟫_ℝ := by
  intro μ
  have : Nontrivial (EuclideanSpace ℝ (Fin p)) := nontrivial_euclideanSpace_of_neZero p
  have : Nontrivial (EuclideanSpace ℝ (Fin q)) := nontrivial_euclideanSpace_of_neZero q
  have hQ_pos : 0 < minEigenvalue (isSymmetric_toEuclideanLin_of_isHermitian hQ.isHermitian) :=
    minEigenvalue_pos _ (fun x hx ↦ inner_toEuclideanLin_pos_of_posDef hQ hx)
  have hR_pos : 0 < minEigenvalue (isSymmetric_toEuclideanLin_of_isHermitian hR.isHermitian) :=
    minEigenvalue_pos _ (fun y hy ↦ inner_toEuclideanLin_pos_of_posDef hR hy)
  refine ⟨lt_min hQ_pos hR_pos, fun ξ ↦ ?_⟩
  rw [inner_saddleBlockLinear_self, WithLp.prod_norm_sq_eq_of_L2, mul_add]
  have h1 : μ * ‖(WithLp.ofLp ξ).1‖ ^ 2 ≤
      ⟪Matrix.toEuclideanLin Q (WithLp.ofLp ξ).1, (WithLp.ofLp ξ).1⟫_ℝ :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans
      (minEigenvalue_mul_norm_sq_le_inner _ _)
  have h2 : μ * ‖(WithLp.ofLp ξ).2‖ ^ 2 ≤
      ⟪Matrix.toEuclideanLin R (WithLp.ofLp ξ).2, (WithLp.ofLp ξ).2⟫_ℝ :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans
      (minEigenvalue_mul_norm_sq_le_inner _ _)
  exact add_le_add h1 h2

/-- For any dimensions `p, q : ℕ`, SPD matrices `Q`, `R`, and arbitrary coupling `M`,
`saddleBlockLinear Q R M` is coercive on
`WithLp 2 (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q))`. -/
theorem isCoerciveLinearMap_saddleBlockLinear {p q : ℕ}
    {Q : Matrix (Fin p) (Fin p) ℝ} (hQ : Q.PosDef)
    {R : Matrix (Fin q) (Fin q) ℝ} (hR : R.PosDef)
    (M : Matrix (Fin p) (Fin q) ℝ) :
    IsCoerciveLinearMap (saddleBlockLinear Q R M) := by
  have hQ_coer : ∃ μ₁ > 0, ∀ x : EuclideanSpace ℝ (Fin p),
      μ₁ * ‖x‖ ^ 2 ≤ ⟪Matrix.toEuclideanLin Q x, x⟫_ℝ := by
    by_cases hp : p = 0
    · subst hp; exact ⟨1, zero_lt_one, fun x ↦ by rw [Subsingleton.elim x 0]; simp⟩
    · have : NeZero p := ⟨hp⟩
      have : Nontrivial (EuclideanSpace ℝ (Fin p)) := nontrivial_euclideanSpace_of_neZero p
      exact ⟨minEigenvalue (isSymmetric_toEuclideanLin_of_isHermitian hQ.isHermitian),
        minEigenvalue_pos _ (fun x hx ↦ inner_toEuclideanLin_pos_of_posDef hQ hx),
        minEigenvalue_mul_norm_sq_le_inner _⟩
  have hR_coer : ∃ μ₂ > 0, ∀ y : EuclideanSpace ℝ (Fin q),
      μ₂ * ‖y‖ ^ 2 ≤ ⟪Matrix.toEuclideanLin R y, y⟫_ℝ := by
    by_cases hq : q = 0
    · subst hq; exact ⟨1, zero_lt_one, fun y ↦ by rw [Subsingleton.elim y 0]; simp⟩
    · have : NeZero q := ⟨hq⟩
      have : Nontrivial (EuclideanSpace ℝ (Fin q)) := nontrivial_euclideanSpace_of_neZero q
      exact ⟨minEigenvalue (isSymmetric_toEuclideanLin_of_isHermitian hR.isHermitian),
        minEigenvalue_pos _ (fun y hy ↦ inner_toEuclideanLin_pos_of_posDef hR hy),
        minEigenvalue_mul_norm_sq_le_inner _⟩
  obtain ⟨μ₁, hμ₁, h1⟩ := hQ_coer
  obtain ⟨μ₂, hμ₂, h2⟩ := hR_coer
  refine (isCoerciveLinearMap_iff _).mpr ⟨min μ₁ μ₂, lt_min hμ₁ hμ₂, fun ξ ↦ ?_⟩
  rw [inner_saddleBlockLinear_self, WithLp.prod_norm_sq_eq_of_L2, mul_add]
  exact add_le_add
    ((mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans (h1 _))
    ((mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans (h2 _))

private theorem quadraticSaddleLagrangian_sub_left {p q : ℕ}
    {Q : Matrix (Fin p) (Fin p) ℝ} (hQ : Q.IsHermitian)
    (R : Matrix (Fin q) (Fin q) ℝ) (M : Matrix (Fin p) (Fin q) ℝ)
    (b : EuclideanSpace ℝ (Fin p)) (c : EuclideanSpace ℝ (Fin q))
    (x x_star : EuclideanSpace ℝ (Fin p)) (y_star : EuclideanSpace ℝ (Fin q)) :
    quadraticSaddleLagrangian Q R M b c x y_star -
        quadraticSaddleLagrangian Q R M b c x_star y_star =
      ⟪Matrix.toEuclideanLin Q x_star + Matrix.toEuclideanLin M y_star + b, x - x_star⟫_ℝ +
        (1 / 2 : ℝ) * ⟪Matrix.toEuclideanLin Q (x - x_star), x - x_star⟫_ℝ := by
  have hQsym : ⟪Matrix.toEuclideanLin Q x, x_star⟫_ℝ = ⟪Matrix.toEuclideanLin Q x_star, x⟫_ℝ := by
    rw [isSymmetric_toEuclideanLin_of_isHermitian hQ x x_star, real_inner_comm]
  simp only [quadraticSaddleLagrangian_apply, map_sub, inner_add_left, inner_sub_left,
    inner_sub_right]
  rw [real_inner_comm x (Matrix.toEuclideanLin M y_star),
    real_inner_comm x_star (Matrix.toEuclideanLin M y_star), hQsym]
  ring

private theorem quadraticSaddleLagrangian_sub_right {p q : ℕ}
    (Q : Matrix (Fin p) (Fin p) ℝ) {R : Matrix (Fin q) (Fin q) ℝ} (hR : R.IsHermitian)
    (M : Matrix (Fin p) (Fin q) ℝ)
    (b : EuclideanSpace ℝ (Fin p)) (c : EuclideanSpace ℝ (Fin q))
    (x_star : EuclideanSpace ℝ (Fin p)) (y y_star : EuclideanSpace ℝ (Fin q)) :
    quadraticSaddleLagrangian Q R M b c x_star y_star -
        quadraticSaddleLagrangian Q R M b c x_star y =
      ⟪-Matrix.toEuclideanLin Mᵀ x_star + Matrix.toEuclideanLin R y_star + c, y - y_star⟫_ℝ +
        (1 / 2 : ℝ) * ⟪Matrix.toEuclideanLin R (y - y_star), y - y_star⟫_ℝ := by
  have hRsym : ⟪Matrix.toEuclideanLin R y, y_star⟫_ℝ = ⟪Matrix.toEuclideanLin R y_star, y⟫_ℝ := by
    rw [isSymmetric_toEuclideanLin_of_isHermitian hR y y_star, real_inner_comm]
  have hMy : ⟪x_star, Matrix.toEuclideanLin M y⟫_ℝ = ⟪Matrix.toEuclideanLin Mᵀ x_star, y⟫_ℝ := by
    rw [real_inner_comm, inner_toEuclideanLin_transpose, real_inner_comm]
  have hMy_star : ⟪x_star, Matrix.toEuclideanLin M y_star⟫_ℝ =
      ⟪Matrix.toEuclideanLin Mᵀ x_star, y_star⟫_ℝ := by
    rw [real_inner_comm, inner_toEuclideanLin_transpose, real_inner_comm]
  simp only [quadraticSaddleLagrangian_apply, map_sub, inner_add_left, inner_neg_left,
    inner_sub_left, inner_sub_right]
  rw [hRsym, hMy, hMy_star]
  ring

private theorem nonneg_of_quadratic_segment_nonneg {a q : ℝ} (hq : 0 ≤ q)
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 → 0 ≤ t * a + (1 / 2 : ℝ) * t ^ 2 * q) : 0 ≤ a := by
  by_contra hlt
  push Not at hlt
  let t : ℝ := min 1 ((-a) / (q + 1))
  have ht_pos : 0 < t := lt_min zero_lt_one (div_pos (by linarith) (by linarith))
  have ht_le_one : t ≤ 1 := min_le_left _ _
  have ht_le_div : t ≤ (-a) / (q + 1) := min_le_right _ _
  have htq : t * q ≤ -a := by
    have hmul := (le_div_iff₀ (by linarith : 0 < q + 1)).mp ht_le_div
    nlinarith
  have hseg := h t ht_pos ht_le_one
  nlinarith

/-- Convex–concave first-order equivalence: for convex sets `X ⊆ ℝ^p`, `Y ⊆ ℝ^q` and SPD matrices
`Q`, `R`, `(x_star, y_star)` is a saddle point of `quadraticSaddleLagrangian Q R M b c` on `X × Y`
if and only if `WithLp.toLp 2 (x_star, y_star)` solves `GameTheory.IsVariationalInequalitySol`
for `saddleAffineOp Q R M b c` on `WithLp.toLp 2 '' (X ×ˢ Y)`. -/
theorem isSaddlePointOn_quadraticSaddleLagrangian_iff_viSol
    {p q : ℕ} {X : Set (EuclideanSpace ℝ (Fin p))} {Y : Set (EuclideanSpace ℝ (Fin q))}
    (hX : Convex ℝ X) (hY : Convex ℝ Y)
    {Q : Matrix (Fin p) (Fin p) ℝ} (hQ : Q.PosDef)
    {R : Matrix (Fin q) (Fin q) ℝ} (hR : R.PosDef)
    (M : Matrix (Fin p) (Fin q) ℝ)
    (b : EuclideanSpace ℝ (Fin p)) (c : EuclideanSpace ℝ (Fin q))
    (x_star : EuclideanSpace ℝ (Fin p)) (y_star : EuclideanSpace ℝ (Fin q)) :
    IsSaddlePointOn X Y (quadraticSaddleLagrangian Q R M b c) x_star y_star ↔
      GameTheory.IsVariationalInequalitySol (WithLp.toLp 2 '' (X ×ˢ Y))
        (saddleAffineOp Q R M b c) (WithLp.toLp 2 (x_star, y_star)) := by
  rw [isSaddlePointOn_iff, GameTheory.isVariationalInequalitySol_iff]
  refine ⟨fun ⟨hx_mem, hy_mem, hmax, hmin⟩ ↦ ⟨⟨(x_star, y_star), ⟨hx_mem, hy_mem⟩, rfl⟩, ?_⟩,
    fun ⟨hmem, hvi⟩ ↦ ?_⟩
  · rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    have hgx : 0 ≤ ⟪Matrix.toEuclideanLin Q x_star + Matrix.toEuclideanLin M y_star + b,
        x - x_star⟫_ℝ := by
      refine nonneg_of_quadratic_segment_nonneg
        (inner_toEuclideanLin_nonneg_of_posDef hQ (x - x_star)) fun t ht0 ht1 ↦ ?_
      have hxt : (1 - t) • x_star + t • x ∈ X := hX hx_mem hx (by linarith) ht0.le (by ring)
      have hdiff : ((1 - t) • x_star + t • x) - x_star = t • (x - x_star) := by
        rw [sub_smul, one_smul, smul_sub]; abel
      have hle := sub_nonneg.mpr (hmin _ hxt)
      rw [quadraticSaddleLagrangian_sub_left hQ.isHermitian, hdiff, map_smul,
        real_inner_smul_right, real_inner_smul_left, real_inner_smul_right] at hle
      linarith
    have hgy : 0 ≤ ⟪-Matrix.toEuclideanLin Mᵀ x_star + Matrix.toEuclideanLin R y_star + c,
        y - y_star⟫_ℝ := by
      refine nonneg_of_quadratic_segment_nonneg
        (inner_toEuclideanLin_nonneg_of_posDef hR (y - y_star)) fun t ht0 ht1 ↦ ?_
      have hyt : (1 - t) • y_star + t • y ∈ Y := hY hy_mem hy (by linarith) ht0.le (by ring)
      have hdiff : ((1 - t) • y_star + t • y) - y_star = t • (y - y_star) := by
        rw [sub_smul, one_smul, smul_sub]; abel
      have hle := sub_nonneg.mpr (hmax _ hyt)
      rw [quadraticSaddleLagrangian_sub_right Q hR.isHermitian, hdiff, map_smul,
        real_inner_smul_right, real_inner_smul_left, real_inner_smul_right] at hle
      linarith
    simp only [saddleAffineOp_apply, WithLp.prod_inner_apply, WithLp.ofLp_sub, Prod.fst_sub,
      Prod.snd_sub]
    exact add_nonneg hgx hgy
  · rcases (WithLp.toLp_injective 2).mem_set_image.mp hmem with ⟨hx_mem, hy_mem⟩
    refine ⟨hx_mem, hy_mem, fun y hy ↦ ?_, fun x hx ↦ ?_⟩
    · have h1 := hvi (WithLp.toLp 2 (x_star, y)) ⟨(x_star, y), ⟨hx_mem, hy⟩, rfl⟩
      simp only [saddleAffineOp_apply, WithLp.prod_inner_apply, WithLp.ofLp_sub, Prod.fst_sub,
        Prod.snd_sub, sub_self, inner_zero_right, zero_add] at h1
      have hsub := quadraticSaddleLagrangian_sub_right Q hR.isHermitian M b c x_star y y_star
      have hquad := inner_toEuclideanLin_nonneg_of_posDef hR (y - y_star)
      linarith
    · have h1 := hvi (WithLp.toLp 2 (x, y_star)) ⟨(x, y_star), ⟨hx, hy_mem⟩, rfl⟩
      simp only [saddleAffineOp_apply, WithLp.prod_inner_apply, WithLp.ofLp_sub, Prod.fst_sub,
        Prod.snd_sub, sub_self, inner_zero_right, add_zero] at h1
      have hsub := quadraticSaddleLagrangian_sub_left hQ.isHermitian R M b c x x_star y_star
      have hquad := inner_toEuclideanLin_nonneg_of_posDef hQ (x - x_star)
      linarith

/-- **Quadratic saddle-point Frank–Wolfe rate** (`\label{ex:saddle}`, explicit `B_bar` form):
for compact polytopes `X ⊆ ℝ^p`, `Y ⊆ ℝ^q`, SPD `Q`, `R`, arbitrary coupling `M` (with no
smallness condition on `M`), and relative-interior point `(x_star, y_star)`, there exists `C ≥ 1`
depending only on `(X, Y, Q, R, M, x_star, y_star)` such that whenever `(x_star, y_star)` is a
saddle point of `quadraticSaddleLagrangian Q R M b c`, every harmonic vertex-returning FW
trajectory on `WithLp.toLp 2 '' (X ×ˢ Y)` with `k * δ k ≤ B_bar` (`k ≥ 1`) satisfies
`‖ξ k - WithLp.toLp 2 (x_star, y_star)‖ ≤ C * (1 + B_bar) / k` for all `k ≥ 1`. -/
theorem saddle_fw_harmonic_rate {p q : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin p))) (hX : Convex.IsPolytope X)
    (Y : Set (EuclideanSpace ℝ (Fin q))) (hY : Convex.IsPolytope Y)
    (Q : Matrix (Fin p) (Fin p) ℝ) (hQ : Q.PosDef)
    (R : Matrix (Fin q) (Fin q) ℝ) (hR : R.PosDef)
    (M : Matrix (Fin p) (Fin q) ℝ)
    (x_star : EuclideanSpace ℝ (Fin p)) (hx_int : x_star ∈ intrinsicInterior ℝ X)
    (y_star : EuclideanSpace ℝ (Fin q)) (hy_int : y_star ∈ intrinsicInterior ℝ Y) :
    let K := WithLp.toLp 2 '' (X ×ˢ Y)
    let ξ_star := WithLp.toLp 2 (x_star, y_star)
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (b : EuclideanSpace ℝ (Fin p)) (c : EuclideanSpace ℝ (Fin q)),
        IsSaddlePointOn X Y (quadraticSaddleLagrangian Q R M b c) x_star y_star →
      ∀ (ξ s : ℕ → WithLp 2 (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)))
        (δ : ℕ → ℝ) (B_bar : ℝ),
        ξ 0 ∈ K → (∀ k, s k ∈ K.extremePoints ℝ) →
        (∀ k, ξ (k + 1) = ξ k + ((k : ℝ) + 1)⁻¹ • (s k - ξ k)) →
        (∀ k, 0 ≤ δ k) →
        (∀ k, ∀ s' ∈ K,
          ⟪saddleAffineOp Q R M b c (ξ k), s k⟫_ℝ ≤
            ⟪saddleAffineOp Q R M b c (ξ k), s'⟫_ℝ + δ k) →
        (∀ k : ℕ, 1 ≤ k → (k : ℝ) * δ k ≤ B_bar) →
        ∀ k : ℕ, 1 ≤ k → ‖ξ k - ξ_star‖ ≤ C * (1 + B_bar) / (k : ℝ) := by
  intro K ξ_star
  obtain ⟨μ, hμ, hcoer⟩ := (isCoerciveLinearMap_iff _).mp
    (isCoerciveLinearMap_saddleBlockLinear hQ hR M)
  have hK : Convex.IsPolytope K := isPolytope_toLp_prod hX hY
  have hξ_int : ξ_star ∈ intrinsicInterior ℝ K :=
    mem_intrinsicInterior_toLp_prod_iff.mpr ⟨hx_int, hy_int⟩
  obtain ⟨C, hC1, hrate⟩ := affine_fw_harmonic_rate K hK (saddleBlockLinear Q R M) hμ
    (fun h _ ↦ hcoer h) ξ_star hξ_int
  refine ⟨C, hC1, fun b c hsaddle ξ s δ B_bar hξ0 hs hstep hδ hopt hB k hk ↦ ?_⟩
  have hvi : GameTheory.IsVariationalInequalitySol K
      (fun ζ ↦ saddleBlockLinear Q R M ζ + WithLp.toLp 2 (b, c)) ξ_star :=
    (isSaddlePointOn_quadraticSaddleLagrangian_iff_viSol
      hX.convex hY.convex hQ hR M b c x_star y_star).mp hsaddle
  exact hrate (WithLp.toLp 2 (b, c)) hvi ξ s δ B_bar hξ0 hs hstep hδ hopt hB k hk

/-- **Quadratic saddle-point Frank–Wolfe rate** (`BddAbove` + `ciSup` form). -/
theorem saddle_fw_harmonic_rate_ciSup {p q : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin p))) (hX : Convex.IsPolytope X)
    (Y : Set (EuclideanSpace ℝ (Fin q))) (hY : Convex.IsPolytope Y)
    (Q : Matrix (Fin p) (Fin p) ℝ) (hQ : Q.PosDef)
    (R : Matrix (Fin q) (Fin q) ℝ) (hR : R.PosDef)
    (M : Matrix (Fin p) (Fin q) ℝ)
    (x_star : EuclideanSpace ℝ (Fin p)) (hx_int : x_star ∈ intrinsicInterior ℝ X)
    (y_star : EuclideanSpace ℝ (Fin q)) (hy_int : y_star ∈ intrinsicInterior ℝ Y) :
    let K := WithLp.toLp 2 '' (X ×ˢ Y)
    let ξ_star := WithLp.toLp 2 (x_star, y_star)
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (b : EuclideanSpace ℝ (Fin p)) (c : EuclideanSpace ℝ (Fin q)),
        IsSaddlePointOn X Y (quadraticSaddleLagrangian Q R M b c) x_star y_star →
      ∀ (ξ s : ℕ → WithLp 2 (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)))
        (δ : ℕ → ℝ),
        ξ 0 ∈ K → (∀ k, s k ∈ K.extremePoints ℝ) →
        (∀ k, ξ (k + 1) = ξ k + ((k : ℝ) + 1)⁻¹ • (s k - ξ k)) →
        (∀ k, 0 ≤ δ k) →
        (∀ k, ∀ s' ∈ K,
          ⟪saddleAffineOp Q R M b c (ξ k), s k⟫_ℝ ≤
            ⟪saddleAffineOp Q R M b c (ξ k), s'⟫_ℝ + δ k) →
        BddAbove (Set.range (fun j : {j : ℕ // 1 ≤ j} ↦ (j.1 : ℝ) * δ j.1)) →
        ∀ k : ℕ, 1 ≤ k →
          ‖ξ k - ξ_star‖ ≤
            C * (1 + ⨆ j : {j : ℕ // 1 ≤ j}, (j.1 : ℝ) * δ j.1) / (k : ℝ) := by
  intro K ξ_star
  obtain ⟨C, hC1, hrate⟩ :=
    saddle_fw_harmonic_rate X hX Y hY Q hQ R hR M x_star hx_int y_star hy_int
  refine ⟨C, hC1, fun b c hsaddle ξ s δ hξ0 hs hstep hδ hopt hbdd k hk ↦ ?_⟩
  exact hrate b c hsaddle ξ s δ (⨆ j : {j : ℕ // 1 ≤ j}, (j.1 : ℝ) * δ j.1) hξ0 hs hstep hδ hopt
    (fun j hj ↦ le_ciSup hbdd ⟨j, hj⟩) k hk

/-- **Quadratic saddle-point Frank–Wolfe rate with factorwise separated LMOs**: when each factor
independently updates along an approximate extreme-point linear minimizer over `X` (tolerance
`δ_x k`) and `Y` (tolerance `δ_y k`), the joint iterate satisfies
`‖WithLp.toLp 2 (x k, y k) - WithLp.toLp 2 (x_star, y_star)‖ ≤ C * (1 + B_bar) / k` whenever
`k * (δ_x k + δ_y k) ≤ B_bar` for all `k ≥ 1`. -/
theorem saddle_fw_harmonic_rate_separable {p q : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin p))) (hX : Convex.IsPolytope X)
    (Y : Set (EuclideanSpace ℝ (Fin q))) (hY : Convex.IsPolytope Y)
    (Q : Matrix (Fin p) (Fin p) ℝ) (hQ : Q.PosDef)
    (R : Matrix (Fin q) (Fin q) ℝ) (hR : R.PosDef)
    (M : Matrix (Fin p) (Fin q) ℝ)
    (x_star : EuclideanSpace ℝ (Fin p)) (hx_int : x_star ∈ intrinsicInterior ℝ X)
    (y_star : EuclideanSpace ℝ (Fin q)) (hy_int : y_star ∈ intrinsicInterior ℝ Y) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (b : EuclideanSpace ℝ (Fin p)) (c : EuclideanSpace ℝ (Fin q)),
        IsSaddlePointOn X Y (quadraticSaddleLagrangian Q R M b c) x_star y_star →
      ∀ (x s_x : ℕ → EuclideanSpace ℝ (Fin p)) (y s_y : ℕ → EuclideanSpace ℝ (Fin q))
        (δ_x δ_y : ℕ → ℝ) (B_bar : ℝ),
        x 0 ∈ X → y 0 ∈ Y →
        (∀ k, s_x k ∈ X.extremePoints ℝ) → (∀ k, s_y k ∈ Y.extremePoints ℝ) →
        (∀ k, x (k + 1) = x k + ((k : ℝ) + 1)⁻¹ • (s_x k - x k)) →
        (∀ k, y (k + 1) = y k + ((k : ℝ) + 1)⁻¹ • (s_y k - y k)) →
        (∀ k, 0 ≤ δ_x k) → (∀ k, 0 ≤ δ_y k) →
        (∀ k, ∀ x' ∈ X,
          ⟪Matrix.toEuclideanLin Q (x k) + Matrix.toEuclideanLin M (y k) + b, s_x k⟫_ℝ ≤
            ⟪Matrix.toEuclideanLin Q (x k) + Matrix.toEuclideanLin M (y k) + b, x'⟫_ℝ + δ_x k) →
        (∀ k, ∀ y' ∈ Y,
          ⟪-Matrix.toEuclideanLin Mᵀ (x k) + Matrix.toEuclideanLin R (y k) + c, s_y k⟫_ℝ ≤
            ⟪-Matrix.toEuclideanLin Mᵀ (x k) + Matrix.toEuclideanLin R (y k) + c, y'⟫_ℝ +
              δ_y k) →
        (∀ k : ℕ, 1 ≤ k → (k : ℝ) * (δ_x k + δ_y k) ≤ B_bar) →
        ∀ k : ℕ, 1 ≤ k →
          ‖WithLp.toLp 2 (x k, y k) - WithLp.toLp 2 (x_star, y_star)‖ ≤
            C * (1 + B_bar) / (k : ℝ) := by
  obtain ⟨C, hC1, hrate⟩ :=
    saddle_fw_harmonic_rate X hX Y hY Q hQ R hR M x_star hx_int y_star hy_int
  refine ⟨C, hC1, fun b c hsaddle x s_x y s_y δ_x δ_y B_bar hx0 hy0 hsx hsy hstepx hstepy hδx hδy
    hoptx hopty hB k hk ↦ ?_⟩
  refine hrate b c hsaddle (fun j ↦ WithLp.toLp 2 (x j, y j))
    (fun j ↦ WithLp.toLp 2 (s_x j, s_y j)) (fun j ↦ δ_x j + δ_y j) B_bar
    ⟨(x 0, y 0), ⟨hx0, hy0⟩, rfl⟩
    (fun j ↦ mem_extremePoints_toLp_prod_iff.mpr ⟨hsx j, hsy j⟩)
    (fun j ↦ by
      apply WithLp.ofLp_injective 2
      ext <;> simp [hstepx j, hstepy j])
    (fun j ↦ add_nonneg (hδx j) (hδy j))
    (fun j ↦ by
      simpa only [saddleAffineOp_apply] using separable_lmo_approx (hoptx j) (hopty j))
    hB k hk

end QuadraticSaddlePoint

end Papers.arxiv_2609_18342
