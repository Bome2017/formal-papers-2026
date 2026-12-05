module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Kania, Abhinav Chakraborty, Edward
   Kennedy, Larry Wasserman, Sivaraman Balakrishnan, "Optimal Inference with Black-box
   Predictions", arXiv:2608.10155, https://arxiv.org/abs/2608.10155. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_10155.ProjTests

import Mathlib.Analysis.Convex.PathConnected
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Spherical-Cap, Closest-Point, and Worst-Cosine Geometry (`arXiv:2608.10155`)

This module establishes the Euclidean, half-space, closest-point, and spherical-cap projection
geometry underlying Sections 3–5 and Appendices C–E of `arXiv:2608.10155`, proved under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2608_10155.remark_A_plus_definition`: Remark 1.
* `Papers.arxiv_2608_10155.altParamSet_nonempty_iff_not_subset_openSepBall`,
  `Papers.arxiv_2608_10155.altParamSet_eq_predBall_of_disjoint`,
  `Papers.arxiv_2608_10155.closestBallPoint_variational`: non-vacuity, disjoint-neighborhood
  reduction, and minimum-norm characterization of $\theta_*(r)$.
* `Papers.arxiv_2608_10155.lemma_Astar`,
  `Papers.arxiv_2608_10155.minProjNorm_le_norm_predProj`,
  `Papers.arxiv_2608_10155.minProjNorm_sq_le_inner_minProjVec`,
  `Papers.arxiv_2608_10155.worstCosineSim_eq_div`: Lemma C.2 and worst
  cosine similarity identity.

## Source correspondence

* `guess.tex`: `\label{remark:A_plus_definition}`,
  `\label{eq:projection_prediction_span}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_10155

open MeasureTheory ProbabilityTheory Metric Submodule
open scoped ENNReal NNReal Matrix Matrix.Norms.L2Operator RealInnerProductSpace

/-! ### 1. Predicted Directions, Subspace Rank, and Matrix Representations -/

/-- Each predicted direction $\hat{u}_i = \hat{\theta}_i / \|\hat{\theta}_i\|_2$ has unit norm when
$\hat{\theta}_i \neq 0$. -/
theorem norm_predDir {d m : ℕ} {θHat : Fin m → EuclideanSpace ℝ (Fin d)}
    (hNz : IsNonzeroPredictions θHat) (i : Fin m) :
    ‖predDir θHat i‖ = 1 := by
  have hi : θHat i ≠ 0 := isNonzeroPredictions_iff.mp hNz i
  rw [predDir_apply, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hi)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hi)]

/-- Scaling $\hat{u}_i$ by $h_i = \|\hat{\theta}_i\|_2$ recovers $\hat{\theta}_i$. -/
theorem predNorm_smul_predDir {d m : ℕ} (θHat : Fin m → EuclideanSpace ℝ (Fin d)) (i : Fin m) :
    predNorm θHat i • predDir θHat i = θHat i := by
  by_cases hi : θHat i = 0
  · simp [hi]
  · rw [predNorm_apply, predDir_apply, smul_smul,
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr hi), one_smul]

/-- Every predicted direction $\hat{u}_i$ belongs to `predSpan θHat`. -/
theorem predDir_mem_predSpan {d m : ℕ} (θHat : Fin m → EuclideanSpace ℝ (Fin d)) (i : Fin m) :
    predDir θHat i ∈ predSpan θHat := by
  rw [predSpan_def]
  exact Submodule.subset_span ⟨i, rfl⟩

/-- Every prediction $\hat{\theta}_i$ belongs to `predSpan θHat`. -/
theorem θHat_mem_predSpan {d m : ℕ} (θHat : Fin m → EuclideanSpace ℝ (Fin d)) (i : Fin m) :
    θHat i ∈ predSpan θHat := by
  rw [← predNorm_smul_predDir θHat i]
  exact (predSpan θHat).smul_mem _ (predDir_mem_predSpan θHat i)

/-- Every span projection `predProj θHat x` belongs to `predSpan θHat`. -/
theorem predProj_mem_predSpan {d m : ℕ} (θHat : Fin m → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    predProj θHat x ∈ predSpan θHat := by
  rw [predProj_apply]
  exact Submodule.starProjection_apply_mem (predSpan θHat) x

/-- Projecting an orthogonal-complement vector onto `predSpan θHat` gives `0`. -/
theorem predProj_eq_zero_of_mem_orthogonal {d m : ℕ}
    {θHat : Fin m → EuclideanSpace ℝ (Fin d)} {z : EuclideanSpace ℝ (Fin d)}
    (hz : z ∈ (predSpan θHat)ᗮ) :
    predProj θHat z = 0 := by
  have hMem : (predSpan θHat).starProjection z ∈ predSpan θHat :=
    Submodule.starProjection_apply_mem (predSpan θHat) z
  have hInner : ⟪(predSpan θHat).starProjection z, (predSpan θHat).starProjection z⟫ = 0 := by
    rw [Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr hMem]
    exact (Submodule.mem_orthogonal' (predSpan θHat) z).mp hz _ hMem
  rw [predProj_apply]
  exact inner_self_eq_zero.mp hInner

/-- Projecting onto `predSpan θHat` preserves inner products with every predicted direction. -/
theorem inner_predProj_predDir {d m : ℕ} (θHat : Fin m → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin m) :
    ⟪predProj θHat x, predDir θHat i⟫ = ⟪x, predDir θHat i⟫ := by
  rw [predProj_apply, Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr (predDir_mem_predSpan θHat i)]

/-- Orthogonal-complement vectors are orthogonal to every predicted direction. -/
theorem inner_predDir_of_mem_orthogonal {d m : ℕ} {θHat : Fin m → EuclideanSpace ℝ (Fin d)}
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ (predSpan θHat)ᗮ) (i : Fin m) :
    ⟪z, predDir θHat i⟫ = 0 :=
  (Submodule.mem_orthogonal' (predSpan θHat) z).mp hz _ (predDir_mem_predSpan θHat i)

/-- Column expansion of `(predDirMatrix θHat).toEuclideanLin`. -/
theorem predDirMatrix_toEuclideanLin_apply {d m : ℕ} (θHat : Fin m → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin m)) :
    (predDirMatrix θHat).toEuclideanLin y = ∑ i : Fin m, y.ofLp i • predDir θHat i := by
  ext j
  change (WithLp.toLp 2 ((predDirMatrix θHat).mulVec y.ofLp)).ofLp j = _
  simp [Matrix.mulVec, dotProduct, predDirMatrix_apply, mul_comm]

/-- Coordinate formula `[Ûᵀ x]_i = ⟪x, û_i⟫` for `(predDirMatrix θHat)ᵀ.toEuclideanLin`. -/
@[simp]
theorem predDirMatrix_transpose_toEuclideanLin_apply {d m : ℕ}
    (θHat : Fin m → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) (i : Fin m) :
    ((predDirMatrix θHat)ᵀ.toEuclideanLin x).ofLp i = ⟪x, predDir θHat i⟫ := by
  rw [PiLp.inner_apply]
  change (WithLp.toLp 2 ((predDirMatrix θHat)ᵀ.mulVec x.ofLp)).ofLp i = _
  simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, predDirMatrix_apply, mul_comm]

/-- `(predDirMatrix θHat)ᵀ x` depends on `x` only through `predProj θHat x`. -/
theorem predDirMatrix_transpose_toEuclideanLin_predProj {d m : ℕ}
    (θHat : Fin m → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    (predDirMatrix θHat)ᵀ.toEuclideanLin (predProj θHat x) =
      (predDirMatrix θHat)ᵀ.toEuclideanLin x := by
  ext i
  rw [predDirMatrix_transpose_toEuclideanLin_apply, predDirMatrix_transpose_toEuclideanLin_apply,
    inner_predProj_predDir]

/-- The range of `(predDirMatrix θHat).toEuclideanLin` equals `predSpan θHat`. -/
theorem range_predDirMatrix_toEuclideanLin {d m : ℕ} (θHat : Fin m → EuclideanSpace ℝ (Fin d)) :
    LinearMap.range (predDirMatrix θHat).toEuclideanLin = predSpan θHat := by
  apply le_antisymm
  · rintro _ ⟨y, rfl⟩
    rw [predDirMatrix_toEuclideanLin_apply]
    exact (predSpan θHat).sum_mem fun i _ ↦ (predSpan θHat).smul_mem _ (predDir_mem_predSpan θHat i)
  · rw [predSpan_def, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine ⟨WithLp.toLp 2 (Pi.single i 1), ?_⟩
    rw [predDirMatrix_toEuclideanLin_apply]
    simp [Pi.single_apply]

/-- Matrix rank of $\hat{U}$ equals `Module.finrank ℝ (predSpan θHat)`. -/
theorem rank_predDirMatrix_eq_finrank_predSpan {d m : ℕ}
    (θHat : Fin m → EuclideanSpace ℝ (Fin d)) :
    (predDirMatrix θHat).rank = Module.finrank ℝ (predSpan θHat) := by
  rw [Matrix.rank_eq_finrank_range_toEuclideanLin, range_predDirMatrix_toEuclideanLin]

/-- Dimension bound $\mathrm{rank}\,\hat{U} \le \min(m, d)$. -/
theorem finrank_predSpan_le_min {d m : ℕ} (θHat : Fin m → EuclideanSpace ℝ (Fin d)) :
    Module.finrank ℝ (predSpan θHat) ≤ min m d := by
  refine le_min ?_ ?_
  · rw [← range_predDirMatrix_toEuclideanLin]
    exact (LinearMap.finrank_range_le (predDirMatrix θHat).toEuclideanLin).trans (by simp)
  · exact (Submodule.finrank_le (predSpan θHat)).trans (by simp)

/-- Orthogonal-complement dimension
$\dim(\mathrm{span}(\hat{U})^\perp) = d - \mathrm{rank}\,\hat{U}$. -/
theorem finrank_predSpan_orth_eq {d m : ℕ} (θHat : Fin m → EuclideanSpace ℝ (Fin d)) :
    Module.finrank ℝ (predSpan θHat)ᗮ = d - Module.finrank ℝ (predSpan θHat) := by
  have hSum := Submodule.finrank_add_finrank_orthogonal (predSpan θHat)
  rw [finrank_euclideanSpace_fin] at hSum
  omega

/-- Orthogonal norm decomposition
$\|x\|_2^2 = \|\Pi_{\hat{U}} x\|_2^2 + \|\Pi_{\hat{U}^\perp} x\|_2^2$. -/
theorem norm_sq_eq_proj_add_orthProj {d m : ℕ} (θHat : Fin m → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖x‖ ^ 2 = ‖predProj θHat x‖ ^ 2 + ‖predOrthProj θHat x‖ ^ 2 := by
  rw [predProj_apply, predOrthProj_apply]
  exact Submodule.norm_sq_eq_add_norm_sq_projection x (predSpan θHat)

/-! ### 2. Remark 1, Spherical-Cap Half-Spaces, and Closest-Point Geometry -/

private lemma norm_sub_θHat_sq {d m : ℕ} (θHat : Fin m → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) (i : Fin m) :
    ‖θ - θHat i‖ ^ 2 =
      ‖θ‖ ^ 2 + predNorm θHat i ^ 2 - 2 * predNorm θHat i * ⟪θ, predDir θHat i⟫ := by
  by_cases hi : θHat i = 0
  · simp [hi]
  · have hNz : ‖predDir θHat i‖ = 1 := by
      rw [predDir_apply, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hi)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hi)]
    conv_lhs => rw [← predNorm_smul_predDir θHat i]
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by simp [predNorm_apply]),
      hNz, mul_one, inner_smul_right]
    ring

/-- Half-space characterization of $B_r$ on $S_\epsilon$: when all predictions are nonzero and
$\|\theta\|_2 = \epsilon$, $\theta \in B_r \iff \forall i, A_i(\epsilon, r) \le \langle \theta,
\hat{u}_i \rangle$. -/
theorem mem_predBall_iff_inner_ge_of_norm_eq {d m : ℕ}
    {θHat : Fin m → EuclideanSpace ℝ (Fin d)} (hNz : IsNonzeroPredictions θHat)
    {ε : ℝ} {r : Fin m → ℝ≥0} {θ : EuclideanSpace ℝ (Fin d)} (hNorm : ‖θ‖ = ε) :
    θ ∈ predBall θHat r ↔ ∀ i, coordLowerBound θHat ε r i ≤ ⟪θ, predDir θHat i⟫ := by
  rw [mem_predBall_iff]
  refine forall_congr' fun i ↦ ?_
  have hi_pos : 0 < predNorm θHat i := by
    rw [predNorm_apply]
    exact norm_pos_iff.mpr (isNonzeroPredictions_iff.mp hNz i)
  have hSqIff : ‖θ - θHat i‖ ≤ (r i : ℝ) ↔ ‖θ - θHat i‖ ^ 2 ≤ (r i : ℝ) ^ 2 :=
    ⟨fun h ↦ sq_le_sq' (by linarith [norm_nonneg (θ - θHat i), (r i).coe_nonneg]) h,
      fun h ↦ le_of_sq_le_sq h (r i).coe_nonneg⟩
  rw [hSqIff, norm_sub_θHat_sq, hNorm, coordLowerBound_def, div_le_iff₀ (by positivity)]
  constructor <;> intro h <;> nlinarith

/-- Every $\theta \in H_1(\epsilon, r)$ with $\epsilon \ge 0$ satisfies
$A_i(\epsilon, r) \le \langle \theta, \hat{u}_i \rangle$. -/
theorem coordLowerBound_le_inner_of_mem_altParamSet {d m : ℕ}
    {θHat : Fin m → EuclideanSpace ℝ (Fin d)} {ε : ℝ} {r : Fin m → ℝ≥0}
    {θ : EuclideanSpace ℝ (Fin d)} (hε : 0 ≤ ε) (hθ : θ ∈ altParamSet θHat ε r) (i : Fin m) :
    coordLowerBound θHat ε r i ≤ ⟪θ, predDir θHat i⟫ := by
  by_cases hi : θHat i = 0
  · simp [coordLowerBound_def, hi]
  · obtain ⟨hNormGe, hBall⟩ := mem_altParamSet_iff.mp hθ
    have hDist := mem_predBall_iff.mp hBall i
    have hDistSq : ‖θ - θHat i‖ ^ 2 ≤ (r i : ℝ) ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (θ - θHat i), (r i).coe_nonneg]) hDist
    rw [norm_sub_θHat_sq] at hDistSq
    have hεSq : ε ^ 2 ≤ ‖θ‖ ^ 2 := sq_le_sq' (by linarith) hNormGe
    have hi_pos : 0 < predNorm θHat i := by rw [predNorm_apply]; exact norm_pos_iff.mpr hi
    rw [coordLowerBound_def, div_le_iff₀ (by positivity)]
    nlinarith

/-- **Remark 1**: for nonzero predictions, $\epsilon \ge 0$,
and any $\theta \in H_1(\epsilon, r)$, $A_i(\epsilon, r) \le \langle \theta, \hat{u}_i \rangle$ and
$\|\Pi_{\hat{u}_i} \theta\|_2^2 \ge A_{i,+}(\epsilon, r)^2$ for every $i \in [m]$. -/
theorem remark_A_plus_definition {d m : ℕ} {θHat : Fin m → EuclideanSpace ℝ (Fin d)}
    (hNz : IsNonzeroPredictions θHat) {ε : ℝ} (hε : 0 ≤ ε) {r : Fin m → ℝ≥0}
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ altParamSet θHat ε r) (i : Fin m) :
    coordLowerBound θHat ε r i ≤ ⟪θ, predDir θHat i⟫ ∧
      coordLowerBoundPos θHat ε r i ^ 2 ≤ ‖(ℝ ∙ predDir θHat i).starProjection θ‖ ^ 2 := by
  have hInner := coordLowerBound_le_inner_of_mem_altParamSet hε hθ i
  refine ⟨hInner, ?_⟩
  have hUnit : ‖predDir θHat i‖ = 1 := norm_predDir hNz i
  have hProj : (ℝ ∙ predDir θHat i).starProjection θ = ⟪predDir θHat i, θ⟫ • predDir θHat i := by
    rw [Submodule.starProjection_singleton, hUnit]
    simp [real_inner_comm]
  have hNormSq : ‖(ℝ ∙ predDir θHat i).starProjection θ‖ ^ 2 = ⟪θ, predDir θHat i⟫ ^ 2 := by
    rw [hProj, norm_smul, Real.norm_eq_abs, hUnit, mul_one, sq_abs, real_inner_comm]
  rw [hNormSq, coordLowerBoundPos_def]
  rcases le_total (coordLowerBound θHat ε r i) 0 with hle | hge
  · rw [max_eq_left hle, zero_pow two_ne_zero]
    exact sq_nonneg _
  · rw [max_eq_right hge]
    exact sq_le_sq' (by linarith) hInner

/-- Convexity of the prediction neighborhood intersection $B_r$. -/
theorem convex_predBall {d m : ℕ} (θHat : Fin m → EuclideanSpace ℝ (Fin d)) (r : Fin m → ℝ≥0) :
    Convex ℝ (predBall θHat r) := by
  rw [predBall_def]
  exact convex_iInter fun i ↦ convex_closedBall (θHat i) (r i)

/-- Orthogonal projection onto `predSpan θHat` maps $B_r$ into $B_r$. -/
theorem predProj_mem_predBall {d m : ℕ} {θHat : Fin m → EuclideanSpace ℝ (Fin d)}
    {r : Fin m → ℝ≥0} {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ predBall θHat r) :
    predProj θHat θ ∈ predBall θHat r := by
  rw [mem_predBall_iff] at hθ ⊢
  intro i
  have hFix : predProj θHat (θHat i) = θHat i := by
    rw [predProj_apply]
    exact Submodule.starProjection_eq_self_iff.mpr (θHat_mem_predSpan θHat i)
  calc
    ‖predProj θHat θ - θHat i‖ = ‖predProj θHat (θ - θHat i)‖ := by rw [map_sub, hFix]
    _ ≤ ‖θ - θHat i‖ := by
      rw [predProj_apply]
      exact Submodule.norm_starProjection_apply_le (predSpan θHat) (θ - θHat i)
    _ ≤ r i := hθ i

/-- Non-vacuity equivalence:
$H_1(\epsilon, r) \neq \emptyset \iff B_r \not\subseteq B_\epsilon^\circ$. -/
theorem altParamSet_nonempty_iff_not_subset_openSepBall {d m : ℕ}
    (θHat : Fin m → EuclideanSpace ℝ (Fin d)) (ε : ℝ) (r : Fin m → ℝ≥0) :
    (altParamSet θHat ε r).Nonempty ↔ ¬ predBall θHat r ⊆ openSepBall d ε := by
  simp only [Set.Nonempty, mem_altParamSet_iff, Set.subset_def, mem_openSepBall_iff, not_forall,
    not_lt]
  exact ⟨fun ⟨θ, hε, hB⟩ ↦ ⟨θ, hB, hε⟩, fun ⟨θ, hB, hε⟩ ↦ ⟨θ, hε, hB⟩⟩

/-- Variational inequality and uniqueness of minimum-norm elements on convex sets. -/
theorem min_norm_convex_variational {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hConv : Convex ℝ K) {v : EuclideanSpace ℝ (Fin d)} (hv : v ∈ K)
    (hMin : ∀ w ∈ K, ‖v‖ ≤ ‖w‖) :
    (∀ w ∈ K, ‖v‖ ^ 2 ≤ ⟪w, v⟫) ∧ (∀ w ∈ K, ‖w‖ ≤ ‖v‖ → w = v) := by
  have hVar : ∀ w ∈ K, ‖v‖ ^ 2 ≤ ⟪w, v⟫ := by
    intro w hw
    by_contra hlt
    push Not at hlt
    rw [real_inner_comm v w] at hlt
    set δ : ℝ := ‖v‖ ^ 2 - ⟪v, w⟫
    have hδ_pos : 0 < δ := by dsimp [δ]; linarith
    set t : ℝ := min 1 (δ / (‖w - v‖ ^ 2 + 1))
    have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hδ_pos (by positivity))
    have ht_le_one : t ≤ 1 := min_le_left _ _
    have ht_le_div : t ≤ δ / (‖w - v‖ ^ 2 + 1) := min_le_right _ _
    have hCombMem : (1 - t) • v + t • w ∈ K :=
      hConv hv hw (by linarith) ht_pos.le (by ring)
    have hCombEq : (1 - t) • v + t • w = v + t • (w - v) := by module
    have hNormSq : ‖v‖ ^ 2 ≤ ‖v + t • (w - v)‖ ^ 2 := by
      rw [← hCombEq]
      exact sq_le_sq' (by linarith [norm_nonneg v, norm_nonneg ((1 - t) • v + t • w)])
        (hMin _ hCombMem)
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, mul_pow,
      inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq] at hNormSq
    have ht_mul : t * (‖w - v‖ ^ 2 + 1) ≤ δ := (le_div_iff₀ (by positivity)).mp ht_le_div
    have hStrict : t * ‖w - v‖ ^ 2 < δ := by nlinarith
    dsimp only [δ] at hStrict
    nlinarith
  refine ⟨hVar, fun w hw hle ↦ ?_⟩
  have hSubSq : ‖w - v‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq_real]
    have h1 := hVar w hw
    have h2 : ‖w‖ ^ 2 ≤ ‖v‖ ^ 2 := sq_le_sq' (by linarith [norm_nonneg w, norm_nonneg v]) hle
    linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
    (by nlinarith [norm_nonneg (w - v)]) (norm_nonneg _)))

/-- Variational inequality, uniqueness, and span membership of $\theta_*(r) =
\mathrm{closestBallPoint}\,\hat{\theta}\,r$ when $B_r \neq \emptyset$. -/
theorem closestBallPoint_variational {d m : ℕ} (θHat : Fin m → EuclideanSpace ℝ (Fin d))
    (r : Fin m → ℝ≥0) (hNe : (predBall θHat r).Nonempty) :
    closestBallPoint θHat r ∈ predBall θHat r ∧
      closestBallPoint θHat r ∈ predSpan θHat ∧
      (∀ θ ∈ predBall θHat r, ‖closestBallPoint θHat r‖ ≤ ‖predProj θHat θ‖) ∧
      (∀ θ ∈ predBall θHat r, ‖closestBallPoint θHat r‖ ^ 2 ≤ ⟪θ, closestBallPoint θHat r⟫) ∧
      (∀ θ ∈ predBall θHat r, ‖θ‖ ≤ ‖closestBallPoint θHat r‖ →
        θ = closestBallPoint θHat r) := by
  obtain ⟨hMem, hMin⟩ := closestBallPoint_spec θHat r hNe
  obtain ⟨hVar, hUniq⟩ := min_norm_convex_variational (convex_predBall θHat r) hMem hMin
  have hProjMem : predProj θHat (closestBallPoint θHat r) ∈ predBall θHat r :=
    predProj_mem_predBall hMem
  have hProjNorm : ‖predProj θHat (closestBallPoint θHat r)‖ ≤ ‖closestBallPoint θHat r‖ := by
    rw [predProj_apply]
    exact Submodule.norm_starProjection_apply_le _ _
  have hProjEq : predProj θHat (closestBallPoint θHat r) = closestBallPoint θHat r :=
    hUniq _ hProjMem hProjNorm
  have hSpan : closestBallPoint θHat r ∈ predSpan θHat := by
    rw [← hProjEq]
    exact predProj_mem_predSpan θHat _
  exact ⟨hMem, hSpan, fun θ hθ ↦ hMin _ (predProj_mem_predBall hθ), hVar, hUniq⟩

/-- Disjoint-neighborhood reduction: if $H_1(\epsilon, r) \neq \emptyset$ and
$S_\epsilon \cap B_r = \emptyset$, then every $\theta \in B_r$ satisfies $\|\theta\|_2 > \epsilon$,
$H_1(\epsilon, r) = B_r$, and $\epsilon < \|\theta_*(r)\|_2$. -/
theorem altParamSet_eq_predBall_of_disjoint {d m : ℕ}
    {θHat : Fin m → EuclideanSpace ℝ (Fin d)} {ε : ℝ} {r : Fin m → ℝ≥0}
    (hAltNe : (altParamSet θHat ε r).Nonempty)
    (hDisj : ¬ (sepSphere d ε ∩ predBall θHat r).Nonempty) :
    (predBall θHat r).Nonempty ∧
      altParamSet θHat ε r = predBall θHat r ∧
      ε < ‖closestBallPoint θHat r‖ ∧
      ∀ θ ∈ predBall θHat r, ε < ‖θ‖ := by
  obtain ⟨θ₁, hθ₁⟩ := hAltNe
  obtain ⟨hε₁, hB₁⟩ := mem_altParamSet_iff.mp hθ₁
  have hBNe : (predBall θHat r).Nonempty := ⟨θ₁, hB₁⟩
  have hAllGt : ∀ θ ∈ predBall θHat r, ε < ‖θ‖ := by
    intro θ₀ hB₀
    by_contra hNotGt
    push Not at hNotGt
    have hPre : IsPreconnected (predBall θHat r) := (convex_predBall θHat r).isPreconnected
    have hMemIcc : ε ∈ Set.Icc ‖θ₀‖ ‖θ₁‖ := ⟨hNotGt, hε₁⟩
    obtain ⟨θ, hB, hNormEq⟩ :=
      hPre.intermediate_value hB₀ hB₁ continuous_norm.continuousOn hMemIcc
    exact hDisj ⟨θ, mem_sepSphere_iff.mpr hNormEq, hB⟩
  have hAltEq : altParamSet θHat ε r = predBall θHat r := by
    ext θ
    simp only [mem_altParamSet_iff, and_iff_right_iff_imp]
    exact fun hB ↦ (hAllGt θ hB).le
  have hClosestGt : ε < ‖closestBallPoint θHat r‖ :=
    hAllGt _ (closestBallPoint_spec θHat r hBNe).1
  exact ⟨hBNe, hAltEq, hClosestGt, hAllGt⟩

/-! ### 3. Lemma C.2 and Worst-Case Cosine Similarity -/

/-- Polyhedral projection half-space intersection
$\mathcal{P}(\epsilon, r) = \{w \in \mathrm{span}(\hat{U}) : \forall i, A_i(\epsilon, r) \le
\langle w, \hat{u}_i \rangle\}$. -/
def projHalfspaceSet {d m : ℕ} (θHat : Fin m → EuclideanSpace ℝ (Fin d))
    (ε : ℝ) (r : Fin m → ℝ≥0) : Set (EuclideanSpace ℝ (Fin d)) :=
  {w | w ∈ predSpan θHat ∧ ∀ i, coordLowerBound θHat ε r i ≤ ⟪w, predDir θHat i⟫}

@[simp, grind =]
lemma mem_projHalfspaceSet_iff {d m : ℕ} {θHat : Fin m → EuclideanSpace ℝ (Fin d)}
    {ε : ℝ} {r : Fin m → ℝ≥0} {w : EuclideanSpace ℝ (Fin d)} :
    w ∈ projHalfspaceSet θHat ε r ↔
      w ∈ predSpan θHat ∧ ∀ i, coordLowerBound θHat ε r i ≤ ⟪w, predDir θHat i⟫ := by rfl

private lemma convex_projHalfspaceSet {d m : ℕ} (θHat : Fin m → EuclideanSpace ℝ (Fin d))
    (ε : ℝ) (r : Fin m → ℝ≥0) : Convex ℝ (projHalfspaceSet θHat ε r) := by
  intro x hx y hy a b ha hb hab
  refine ⟨(predSpan θHat).add_mem ((predSpan θHat).smul_mem a hx.1)
    ((predSpan θHat).smul_mem b hy.1), fun i ↦ ?_⟩
  rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real]
  calc
    coordLowerBound θHat ε r i = (a + b) * coordLowerBound θHat ε r i := by rw [hab, one_mul]
    _ = a * coordLowerBound θHat ε r i + b * coordLowerBound θHat ε r i := add_mul a b _
    _ ≤ a * ⟪x, predDir θHat i⟫ + b * ⟪y, predDir θHat i⟫ :=
        add_le_add (mul_le_mul_of_nonneg_left (hx.2 i) ha) (mul_le_mul_of_nonneg_left (hy.2 i) hb)

private lemma isClosed_projHalfspaceSet {d m : ℕ} (θHat : Fin m → EuclideanSpace ℝ (Fin d))
    (ε : ℝ) (r : Fin m → ℝ≥0) : IsClosed (projHalfspaceSet θHat ε r) := by
  have hSub : IsClosed (predSpan θHat : Set (EuclideanSpace ℝ (Fin d))) :=
    Submodule.isClosed_of_finiteDimensional (predSpan θHat)
  have hHalf : IsClosed {w : EuclideanSpace ℝ (Fin d) |
      ∀ i, coordLowerBound θHat ε r i ≤ ⟪w, predDir θHat i⟫} := by
    have hEq : {w : EuclideanSpace ℝ (Fin d) |
        ∀ i, coordLowerBound θHat ε r i ≤ ⟪w, predDir θHat i⟫} =
        ⋂ i, {w | coordLowerBound θHat ε r i ≤ ⟪predDir θHat i, w⟫} := by
      ext w
      simp [real_inner_comm]
    rw [hEq]
    exact isClosed_iInter fun i ↦
      isClosed_le continuous_const (innerSL ℝ (predDir θHat i)).continuous
  exact hSub.inter hHalf

/-- **Lemma C.2**: if $\mathrm{rank}\,\hat{U} < d$ and
$S_\epsilon \cap B_r \neq \emptyset$, then the projected spherical cap
$\mathcal{A}(\epsilon, r) = \{\Pi_{\hat{U}} \theta : \theta \in S_\epsilon \cap B_r\}$ equals the
nonempty compact convex set $\{w \in \mathrm{span}(\hat{U}) : \|w\|_2 \le \epsilon \text{ and }
\forall i, A_i(\epsilon, r) \le \langle w, \hat{u}_i \rangle\}$, and `minProjVec θHat ε r` is its
unique minimum-norm element, attaining `‖minProjVec θHat ε r‖ = minProjNorm θHat ε r ≤ ε`. -/
theorem lemma_Astar {d m : ℕ} {θHat : Fin m → EuclideanSpace ℝ (Fin d)}
    {ε : ℝ} {r : Fin m → ℝ≥0}
    (hRank : Module.finrank ℝ (predSpan θHat) < d)
    (hNe : (sepSphere d ε ∩ predBall θHat r).Nonempty) :
    (predProj θHat) '' (sepSphere d ε ∩ predBall θHat r) =
        projHalfspaceSet θHat ε r ∩ Metric.closedBall 0 ε ∧
      minProjVec θHat ε r ∈ (predProj θHat) '' (sepSphere d ε ∩ predBall θHat r) ∧
      ‖minProjVec θHat ε r‖ = minProjNorm θHat ε r ∧
      minProjNorm θHat ε r ≤ ε ∧
      (∀ w ∈ (predProj θHat) '' (sepSphere d ε ∩ predBall θHat r),
        ‖w‖ ≤ minProjNorm θHat ε r → w = minProjVec θHat ε r) := by
  obtain ⟨θ₀, hS₀, hB₀⟩ := hNe
  have hε_nonneg : 0 ≤ ε := by rw [← mem_sepSphere_iff.mp hS₀]; exact norm_nonneg θ₀
  have hOrthRank : 0 < Module.finrank ℝ (predSpan θHat)ᗮ := by
    rw [finrank_predSpan_orth_eq]
    omega
  have : Nontrivial (predSpan θHat)ᗮ := Module.nontrivial_of_finrank_pos hOrthRank
  obtain ⟨⟨z₀, hz₀_mem⟩, hz₀_ne⟩ := exists_ne (0 : (predSpan θHat)ᗮ)
  have hz₀_val_ne : z₀ ≠ 0 := fun h ↦ hz₀_ne (Subtype.ext h)
  set z : EuclideanSpace ℝ (Fin d) := (‖z₀‖)⁻¹ • z₀
  have hz_mem : z ∈ (predSpan θHat)ᗮ := (predSpan θHat)ᗮ.smul_mem _ hz₀_mem
  have hz_norm : ‖z‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hz₀_val_ne)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz₀_val_ne)]
  have hSetEq : (predProj θHat) '' (sepSphere d ε ∩ predBall θHat r) =
      projHalfspaceSet θHat ε r ∩ Metric.closedBall 0 ε := by
    apply Set.Subset.antisymm
    · rintro _ ⟨θ, ⟨hS, hB⟩, rfl⟩
      have hNormθ : ‖θ‖ = ε := mem_sepSphere_iff.mp hS
      have hAlt : θ ∈ altParamSet θHat ε r := mem_altParamSet_iff.mpr ⟨hNormθ.ge, hB⟩
      refine ⟨⟨predProj_mem_predSpan θHat θ, fun i ↦ ?_⟩, ?_⟩
      · rw [inner_predProj_predDir]
        exact coordLowerBound_le_inner_of_mem_altParamSet hε_nonneg hAlt i
      · simp only [Metric.mem_closedBall, dist_zero_right, predProj_apply]
        exact (Submodule.norm_starProjection_apply_le _ θ).trans hNormθ.le
    · rintro w ⟨⟨hw_span, hw_half⟩, hw_ball⟩
      simp only [Metric.mem_closedBall, dist_zero_right] at hw_ball
      have hDiffNonneg : 0 ≤ ε ^ 2 - ‖w‖ ^ 2 :=
        sub_nonneg.mpr (sq_le_sq' (by linarith [norm_nonneg w]) hw_ball)
      set ρ := Real.sqrt (ε ^ 2 - ‖w‖ ^ 2)
      set θ := w + ρ • z
      have hOrthWZ : ⟪w, ρ • z⟫ = 0 := by
        rw [inner_smul_right, real_inner_comm z w,
          (Submodule.mem_orthogonal' _ z).mp hz_mem w hw_span, mul_zero]
      have hNormθSq : ‖θ‖ ^ 2 = ε ^ 2 := by
        rw [norm_add_sq_real, hOrthWZ, mul_zero, add_zero, norm_smul, Real.norm_eq_abs, hz_norm,
          mul_one, sq_abs, Real.sq_sqrt hDiffNonneg, add_sub_cancel]
      have hNormθ : ‖θ‖ = ε := by
        have h := congrArg Real.sqrt hNormθSq
        rwa [Real.sqrt_sq (norm_nonneg θ), Real.sqrt_sq hε_nonneg] at h
      have hBallθ : θ ∈ predBall θHat r := by
        rw [mem_predBall_iff]
        intro i
        by_cases hi : θHat i = 0
        · have h0 := mem_predBall_iff.mp hB₀ i
          simpa [hi, hNormθ, mem_sepSphere_iff.mp hS₀] using h0
        · have hi_pos : 0 < predNorm θHat i := by rw [predNorm_apply]; exact norm_pos_iff.mpr hi
          have hInnerθ : ⟪θ, predDir θHat i⟫ = ⟪w, predDir θHat i⟫ := by
            rw [inner_add_left, inner_smul_left, inner_predDir_of_mem_orthogonal hz_mem i,
              mul_zero, add_zero]
          have hHi0 := hw_half i
          rw [coordLowerBound_def] at hHi0
          have hHi := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * predNorm θHat i)).mp hHi0
          have hSqLe : ‖θ - θHat i‖ ^ 2 ≤ (r i : ℝ) ^ 2 := by
            rw [norm_sub_θHat_sq, hNormθ, hInnerθ]
            linarith
          exact le_of_sq_le_sq hSqLe (r i).coe_nonneg
      have hProjθ : predProj θHat θ = w := by
        rw [map_add, map_smul, predProj_eq_zero_of_mem_orthogonal hz_mem, smul_zero, add_zero,
          predProj_apply, Submodule.starProjection_eq_self_iff.mpr hw_span]
      exact ⟨θ, ⟨mem_sepSphere_iff.mpr hNormθ, hBallθ⟩, hProjθ⟩
  have hClosedImg : IsClosed ((predProj θHat) '' (sepSphere d ε ∩ predBall θHat r)) := by
    rw [hSetEq]
    exact (isClosed_projHalfspaceSet θHat ε r).inter isClosed_closedBall
  have hConvImg : Convex ℝ ((predProj θHat) '' (sepSphere d ε ∩ predBall θHat r)) := by
    rw [hSetEq]
    exact (convex_projHalfspaceSet θHat ε r).inter (convex_closedBall 0 ε)
  have hClosEq : closure ((predProj θHat) '' (sepSphere d ε ∩ predBall θHat r)) =
      (predProj θHat) '' (sepSphere d ε ∩ predBall θHat r) := hClosedImg.closure_eq
  have hImgNe : ((predProj θHat) '' (sepSphere d ε ∩ predBall θHat r)).Nonempty :=
    Set.Nonempty.image _ ⟨θ₀, hS₀, hB₀⟩
  obtain ⟨hMinMem, hMinLe⟩ := minProjVec_spec θHat ε r (by rw [hClosEq]; exact hImgNe)
  rw [hClosEq] at hMinMem hMinLe
  obtain ⟨_, hUniq⟩ := min_norm_convex_variational hConvImg hMinMem hMinLe
  have hNormSetEq : (fun θ ↦ ‖predProj θHat θ‖) '' (sepSphere d ε ∩ predBall θHat r) =
      norm '' ((predProj θHat) '' (sepSphere d ε ∩ predBall θHat r)) := by
    rw [Set.image_image]
  have hNormEq : ‖minProjVec θHat ε r‖ = minProjNorm θHat ε r := by
    rw [minProjNorm_def, hNormSetEq]
    apply le_antisymm
    · exact le_csInf (Set.Nonempty.image norm hImgNe)
        (by rintro _ ⟨w, hw, rfl⟩; exact hMinLe w hw)
    · exact csInf_le ⟨0, by rintro _ ⟨w, _, rfl⟩; exact norm_nonneg w⟩ ⟨_, hMinMem, rfl⟩
  have hLeEps : minProjNorm θHat ε r ≤ ε := by
    rw [← hNormEq]
    have hw₀ : predProj θHat θ₀ ∈ (predProj θHat) '' (sepSphere d ε ∩ predBall θHat r) :=
      ⟨θ₀, ⟨hS₀, hB₀⟩, rfl⟩
    have hProjLe : ‖predProj θHat θ₀‖ ≤ ‖θ₀‖ := by
      rw [predProj_apply]
      exact Submodule.norm_starProjection_apply_le _ θ₀
    exact (hMinLe _ hw₀).trans (hProjLe.trans (mem_sepSphere_iff.mp hS₀).le)
  exact ⟨hSetEq, hMinMem, hNormEq, hLeEps, fun w hw hle ↦ hUniq w hw (by rwa [hNormEq])⟩

/-- Uniform projection norm bound over the entire localized alternative set $H_1(\epsilon, r)$:
when $\mathrm{rank}\,\hat{U} < d$ and $S_\epsilon \cap B_r \neq \emptyset$, every
$\theta \in H_1(\epsilon, r)$ satisfies $\gamma_*(\epsilon, r) \le \|\Pi_{\hat{U}} \theta\|_2$. -/
theorem minProjNorm_le_norm_predProj {d m : ℕ} {θHat : Fin m → EuclideanSpace ℝ (Fin d)}
    {ε : ℝ} {r : Fin m → ℝ≥0}
    (hRank : Module.finrank ℝ (predSpan θHat) < d)
    (hNe : (sepSphere d ε ∩ predBall θHat r).Nonempty)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ altParamSet θHat ε r) :
    minProjNorm θHat ε r ≤ ‖predProj θHat θ‖ := by
  obtain ⟨hSetEq, _, hNormEq, hLeEps, _⟩ := lemma_Astar hRank hNe
  obtain ⟨θ₀, hS₀, hB₀⟩ := hNe
  have hε_nonneg : 0 ≤ ε := by rw [← mem_sepSphere_iff.mp hS₀]; exact norm_nonneg θ₀
  by_cases hle : ‖predProj θHat θ‖ ≤ ε
  · have hwMem : predProj θHat θ ∈ (predProj θHat) '' (sepSphere d ε ∩ predBall θHat r) := by
      rw [hSetEq]
      refine ⟨⟨predProj_mem_predSpan θHat θ, fun i ↦ ?_⟩, ?_⟩
      · rw [inner_predProj_predDir]
        exact coordLowerBound_le_inner_of_mem_altParamSet hε_nonneg hθ i
      · simpa using hle
    have hClosEq : closure ((predProj θHat) '' (sepSphere d ε ∩ predBall θHat r)) =
        (predProj θHat) '' (sepSphere d ε ∩ predBall θHat r) := by
      rw [hSetEq]
      exact ((isClosed_projHalfspaceSet θHat ε r).inter isClosed_closedBall).closure_eq
    have hImgNe : ((predProj θHat) '' (sepSphere d ε ∩ predBall θHat r)).Nonempty :=
      Set.Nonempty.image _ ⟨θ₀, hS₀, hB₀⟩
    have hSpec := (minProjVec_spec θHat ε r (by rw [hClosEq]; exact hImgNe)).2
    rw [hClosEq] at hSpec
    rw [← hNormEq]
    exact hSpec _ hwMem
  · exact hLeEps.trans (le_of_not_ge hle)

/-- Uniform directional alignment bound over the entire localized alternative set $H_1(\epsilon, r)$
(`guess.tex:940-950`): when $\mathrm{rank}\,\hat{U} < d$ and $S_\epsilon \cap B_r \neq \emptyset$,
every $\theta \in H_1(\epsilon, r)$ satisfies $\gamma_*(\epsilon, r)^2 \le \langle \theta,
\mathrm{minProjVec}\,\hat{\theta}\,\epsilon\,r \rangle$. -/
theorem minProjNorm_sq_le_inner_minProjVec {d m : ℕ}
    {θHat : Fin m → EuclideanSpace ℝ (Fin d)} {ε : ℝ} {r : Fin m → ℝ≥0}
    (hRank : Module.finrank ℝ (predSpan θHat) < d)
    (hNe : (sepSphere d ε ∩ predBall θHat r).Nonempty)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ altParamSet θHat ε r) :
    minProjNorm θHat ε r ^ 2 ≤ ⟪θ, minProjVec θHat ε r⟫ := by
  obtain ⟨hSetEq, hMinMem, hNormEq, hLeEps, _⟩ := lemma_Astar hRank hNe
  obtain ⟨θ₀, hS₀, hB₀⟩ := hNe
  have hε_nonneg : 0 ≤ ε := by rw [← mem_sepSphere_iff.mp hS₀]; exact norm_nonneg θ₀
  have hMinInHalf : minProjVec θHat ε r ∈ projHalfspaceSet θHat ε r := by
    rw [hSetEq] at hMinMem
    exact hMinMem.1
  have hImgNe : ((predProj θHat) '' (sepSphere d ε ∩ predBall θHat r)).Nonempty :=
    Set.Nonempty.image _ ⟨θ₀, hS₀, hB₀⟩
  have hMinOverHalf : ∀ w ∈ projHalfspaceSet θHat ε r, ‖minProjVec θHat ε r‖ ≤ ‖w‖ := by
    intro w hw
    by_cases hle : ‖w‖ ≤ ε
    · have hwImg : w ∈ (predProj θHat) '' (sepSphere d ε ∩ predBall θHat r) := by
        rw [hSetEq]
        exact ⟨hw, by simpa using hle⟩
      have hClosEq : closure ((predProj θHat) '' (sepSphere d ε ∩ predBall θHat r)) =
          (predProj θHat) '' (sepSphere d ε ∩ predBall θHat r) := by
        rw [hSetEq]
        exact ((isClosed_projHalfspaceSet θHat ε r).inter isClosed_closedBall).closure_eq
      have hSpec := (minProjVec_spec θHat ε r (by rw [hClosEq]; exact hImgNe)).2
      rw [hClosEq] at hSpec
      exact hSpec w hwImg
    · rw [hNormEq]
      exact hLeEps.trans (le_of_not_ge hle)
  have hVar := (min_norm_convex_variational (convex_projHalfspaceSet θHat ε r)
    hMinInHalf hMinOverHalf).1
  have hwθ : predProj θHat θ ∈ projHalfspaceSet θHat ε r := by
    refine ⟨predProj_mem_predSpan θHat θ, fun i ↦ ?_⟩
    rw [inner_predProj_predDir]
    exact coordLowerBound_le_inner_of_mem_altParamSet hε_nonneg hθ i
  have h1 := hVar (predProj θHat θ) hwθ
  rw [hNormEq, predProj_apply, Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr hMinInHalf.1] at h1
  exact h1

/-- Worst-case cosine similarity identity (`\label{eq:worst_correlation}`, `guess.tex:371`):
when $\epsilon > 0$ and $S_\epsilon \cap B_r \neq \emptyset$,
$\mathrm{CS}(\epsilon, r) = \gamma_*(\epsilon, r) / \epsilon$. -/
theorem worstCosineSim_eq_div {d m : ℕ} (θHat : Fin m → EuclideanSpace ℝ (Fin d))
    {ε : ℝ} (hε : 0 < ε) (r : Fin m → ℝ≥0)
    (hNe : (sepSphere d ε ∩ predBall θHat r).Nonempty) :
    worstCosineSim θHat ε r = minProjNorm θHat ε r / ε := by
  have hPointwise : ∀ θ ∈ sepSphere d ε ∩ predBall θHat r,
      cosineSimilarity (predProj θHat θ) θ = ‖predProj θHat θ‖ / ε := by
    intro θ ⟨hS, _⟩
    have hNorm : ‖θ‖ = ε := mem_sepSphere_iff.mp hS
    rw [cosineSimilarity_eq_div, hNorm]
    have hInner : ⟪predProj θHat θ, θ⟫ = ‖predProj θHat θ‖ ^ 2 := by
      rw [predProj_apply, real_inner_comm]
      calc
        ⟪θ, (predSpan θHat).starProjection θ⟫
          = ⟪(predSpan θHat).starProjection θ, (predSpan θHat).starProjection θ⟫ := by
            conv_lhs => rw [← Submodule.starProjection_eq_self_iff.mpr
              (Submodule.starProjection_apply_mem (predSpan θHat) θ)]
            exact (Submodule.inner_starProjection_left_eq_right (K := predSpan θHat)
              θ ((predSpan θHat).starProjection θ)).symm
        _ = ‖(predSpan θHat).starProjection θ‖ ^ 2 := real_inner_self_eq_norm_sq _
    rw [hInner]
    by_cases hp : ‖predProj θHat θ‖ = 0
    · rw [hp, zero_pow two_ne_zero, zero_mul, zero_div, zero_div]
    · field_simp [hp, hε.ne']
  rw [worstCosineSim_def, minProjNorm_def]
  have hBdd1 : BddBelow ((fun θ ↦ cosineSimilarity (predProj θHat θ) θ) ''
      (sepSphere d ε ∩ predBall θHat r)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨θ, hθ, rfl⟩
    change 0 ≤ cosineSimilarity (predProj θHat θ) θ
    rw [hPointwise θ hθ]
    exact div_nonneg (norm_nonneg _) hε.le
  have hBdd2 : BddBelow ((fun θ ↦ ‖predProj θHat θ‖) ''
      (sepSphere d ε ∩ predBall θHat r)) := ⟨0, by rintro _ ⟨θ, _, rfl⟩; exact norm_nonneg _⟩
  apply le_antisymm
  · rw [le_div_iff₀ hε]
    refine le_csInf (Set.Nonempty.image _ hNe) ?_
    rintro _ ⟨θ, hθ, rfl⟩
    have hle : sInf ((fun z ↦ cosineSimilarity (predProj θHat z) z) ''
        (sepSphere d ε ∩ predBall θHat r)) ≤ ‖predProj θHat θ‖ / ε := by
      rw [← hPointwise θ hθ]
      exact csInf_le hBdd1 ⟨θ, hθ, rfl⟩
    exact (le_div_iff₀ hε).mp hle
  · refine le_csInf (Set.Nonempty.image _ hNe) ?_
    rintro _ ⟨θ, hθ, rfl⟩
    change _ ≤ cosineSimilarity (predProj θHat θ) θ
    rw [hPointwise θ hθ]
    exact div_le_div_of_nonneg_right (csInf_le hBdd2 ⟨θ, hθ, rfl⟩) hε.le

end Papers.arxiv_2608_10155
