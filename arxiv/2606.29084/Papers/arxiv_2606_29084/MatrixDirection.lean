module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Morteza Kimiaei, Saman Babaie-Kafaki, Zohre
   Aminifard, "An Approximate Conjugate Subgradient Algorithm with Matrix Parameter for
   Derivative-Free Nonsmooth Optimization Problems", arXiv:2606.29084,
   https://arxiv.org/abs/2606.29084. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonsmoothOptimization.WeakConvexity
public import PaperLib.Optimization.VariationalAnalysis.NearestPoint
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Convex.Combination

/-!
# Matrix Conjugate Subgradient Directions, Bounded-Angle Safeguards, and Armijo Decrease

Formalization under standard Lean axioms of the minimal-norm quadratic programming model,
matrix conjugate subgradient (`MatCSG`) recurrence, bounded-angle safeguard and steepest-descent
fallback, Armijo decrease under directional model-error consistency, normalization and positive
scaling invariance, relative objective-reduction benchmarking ratio, and pre-correction bounded
archive-median diagonal scaling from `arXiv:2606.29084v1`.

## Main declarations

- **Closed-convex & finite-sample minimal-norm projections and simplex QP**:
  `minNormSetElem`, `goldsteinMinNorm`, `goldsteinSteepestDir`, `minNormElem`, `probSimplex`,
  `sampleCombo`, `sampleMatrix`, `gramMatrix`, `qpObjective`, `posSemidef_gramMatrix`,
  `qpObjective_eq_half_norm_sq`, `convexOn_qpObjective`, `convexHull_range_eq_image_probSimplex`,
  `exists_probSimplex_isMinOn_qpObjective`, `sampleCombo_eq_of_isMinOn_qpObjective`,
  `exists_nonunique_qpObjective_minimizer_of_dependent`.
- **Matrix conjugate subgradient recurrence & bounded-angle correction**:
  `matCSGDir`, `scalarCGDir`, `matCSGDir_scalar_eq`, `subgradDisp`, `angleCosine`, `angleAuxW`,
  `angleStepWeight`, `rawCorrectedDir`, `safeguardedMatCSGDir`, `fallbackMatCSGDir`,
  `inner_div_norm_rawCorrectedDir_eq_neg`, `bounded_angle_safeguardedMatCSGDir`,
  `rawCorrectedDir_eq_zero_of_pos_smul`, `safeguardedMatCSGDir_eq_zero_of_pos_smul`,
  `bounded_angle_fallbackMatCSGDir`.
- **Directional model error, Armijo decrease, normalization & positive scaling**:
  `IsDirModelConsistent`, `exists_Ioc_armijo_step_of_bounded_angle`,
  `exists_armijo_step_of_bounded_angle`, `mul_norm_le_theta_abs_inner_of_bounded_angle`,
  `exists_armijo_step_safeguardedMatCSGDir`, `exists_armijo_step_fallbackMatCSGDir`,
  `normalizeDir`, `norm_normalizeDir`, `inner_normalizeDir_le`, `angleCosine_smul_right_of_pos`,
  `mul_norm_scaled_ge`, `exists_nontrivial_isDirModelConsistent`.
- **Benchmarking ratio & pre-correction bounded diagonal scaling**:
  `relObjReduction`, `clipScale`, `diagScaleMatrix`, `clippedDiagScaleMatrix`,
  `norm_clippedDiagScaleMatrix_ge`, `norm_clippedDiagScaleMatrix_le`,
  `isUnit_clippedDiagScaleMatrix`, `bounded_angle_fallback_clippedDiagScale`,
  `sortedListMedian`, `archiveRawScale`, `archiveDiagScaleMatrix`,
  `archiveRawScale_nil`, `archiveRawScale_singleton`, `bounded_angle_fallback_archiveDiagScale`,
  `exists_post_correction_clippedDiagScale_violation`.

## Source correspondence

Anchored to `MatrixCG.tex` (`arXiv:2606.29084v1`):

- Section 2.6 (`\label{subsec:min_norm_qp}`, `\label{eq:min_norm_dg_projection}`,
  `\label{eq:prob_vk_goldstein}`, `\label{QPalpha}`) & Section 2.7 (`\label{subsec:approx_descent}`,
  `\label{eq:prob1}`): `minNormSetElem`, `goldsteinMinNorm`, `goldsteinSteepestDir`,
  `inner_goldsteinSteepestDir_le`, `toReal_clarkeDirDeriv_goldsteinSteepestDir_le`, `minNormElem`,
  `probSimplex`, `sampleCombo`, `sampleMatrix`, `gramMatrix`, `qpObjective`, and QP equivalence /
  non-uniqueness theorems.
- Section 3 (`\label{MainCSG}`, `\label{dk1}`, `\label{dkB1}`, `\label{dkCSG}`,
  `\label{thm.angle-enforce}`, `\label{eq:omega12}`, `\label{e.dcorr}`, `\label{e.lambda}`,
  `\label{e.angle}`): `matCSGDir`, `scalarCGDir`, `subgradDisp`, `angleCosine`, `angleAuxW`,
  `angleStepWeight`, `rawCorrectedDir`, `safeguardedMatCSGDir`, `fallbackMatCSGDir`,
  `inner_div_norm_rawCorrectedDir_eq_neg`, `bounded_angle_safeguardedMatCSGDir`, and
  `bounded_angle_fallbackMatCSGDir`.
- Section 4.1 (`\label{subsecTPLS}`, `(A5)` `\label{eq:dir_error_bound}`,
  `\label{eq:dir_error_small}`,
  `\label{prop:MatCSG-armijo-final}`, `\label{rem:error-condition}`, `\label{cor:descent-armijo}`,
  `\label{par:direction_normalization_scaling}`, `\label{eq:normalized_MatCSG_direction}`,
  `\label{eq:scaled_MatCSG_direction}`, `\label{eq:successful_step_lower_bound}`):
  `IsDirModelConsistent`, `exists_Ioc_armijo_step_of_bounded_angle`,
  `exists_armijo_step_of_bounded_angle`, `mul_norm_le_theta_abs_inner_of_bounded_angle`,
  `exists_armijo_step_safeguardedMatCSGDir`, `exists_armijo_step_fallbackMatCSGDir`,
  `normalizeDir`, scaling lemmas, and `exists_nontrivial_isDirModelConsistent`.
- Sections 7.1–7.2 (`\label{e.qs}`, `\label{sec:diag}`): `relObjReduction`, `clipScale`,
  `diagScaleMatrix`, `clippedDiagScaleMatrix`, `bounded_angle_fallback_clippedDiagScale`,
  `sortedListMedian`, `archiveRawScale`, `archiveDiagScaleMatrix`,
  `bounded_angle_fallback_archiveDiagScale`, and
  `exists_post_correction_clippedDiagScale_violation`.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2606_29084

/-! ### Closed-Convex Minimal-Norm Projection and Goldstein Steepest Descent -/

section MinNormSet

/-- Minimal-norm element (projection of the origin) onto a nonempty closed convex subset `S` of
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def minNormSetElem {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n)))
    (hne : S.Nonempty) (hcl : IsClosed S) (hconv : Convex ℝ S) : EuclideanSpace ℝ (Fin n) :=
  (VariationalAnalysis.existsUnique_mem_nearestPts_of_isClosed_convex hne hcl hconv 0).exists.choose

/-- Definitional unfolding of `minNormSetElem`. -/
theorem minNormSetElem_def {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n)))
    (hne : S.Nonempty) (hcl : IsClosed S) (hconv : Convex ℝ S) :
    minNormSetElem S hne hcl hconv =
      (VariationalAnalysis.existsUnique_mem_nearestPts_of_isClosed_convex
        hne hcl hconv 0).exists.choose := rfl

private lemma minNormSetElem_mem_nearestPts {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n)))
    (hne : S.Nonempty) (hcl : IsClosed S) (hconv : Convex ℝ S) :
    minNormSetElem S hne hcl hconv ∈ VariationalAnalysis.nearestPts S 0 :=
  (VariationalAnalysis.existsUnique_mem_nearestPts_of_isClosed_convex
    hne hcl hconv 0).exists.choose_spec

/-- `minNormSetElem S hne hcl hconv` belongs to `S`. -/
theorem minNormSetElem_mem {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n)))
    (hne : S.Nonempty) (hcl : IsClosed S) (hconv : Convex ℝ S) :
    minNormSetElem S hne hcl hconv ∈ S :=
  (minNormSetElem_mem_nearestPts S hne hcl hconv).1

/-- `minNormSetElem S hne hcl hconv` has norm at most `‖u‖` for every `u ∈ S`. -/
theorem norm_minNormSetElem_le {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n)))
    (hne : S.Nonempty) (hcl : IsClosed S) (hconv : Convex ℝ S) :
    ∀ u ∈ S, ‖minNormSetElem S hne hcl hconv‖ ≤ ‖u‖ := fun u hu ↦ by
  simpa only [dist_zero_left] using (minNormSetElem_mem_nearestPts S hne hcl hconv).2 u hu

/-- Uniqueness of the minimal-norm element of a nonempty closed convex set `S`. -/
theorem minNormSetElem_unique {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n)))
    (hne : S.Nonempty) (hcl : IsClosed S) (hconv : Convex ℝ S) :
    ∀ v ∈ S, (∀ u ∈ S, ‖v‖ ≤ ‖u‖) → v = minNormSetElem S hne hcl hconv := fun v hv hmin ↦ by
  have hv_near : v ∈ VariationalAnalysis.nearestPts S 0 :=
    VariationalAnalysis.mem_nearestPts_iff.2 ⟨hv, fun z hz ↦ by
      simpa only [dist_zero_left] using hmin z hz⟩
  exact VariationalAnalysis.subsingleton_nearestPts_of_convex hconv 0 hv_near
    (minNormSetElem_mem_nearestPts S hne hcl hconv)

/-- The norm of `minNormSetElem S hne hcl hconv` equals `Metric.infDist 0 S`. -/
theorem norm_minNormSetElem_eq_infDist {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n)))
    (hne : S.Nonempty) (hcl : IsClosed S) (hconv : Convex ℝ S) :
    ‖minNormSetElem S hne hcl hconv‖ = Metric.infDist 0 S := by
  simpa only [dist_zero_left] using
    (VariationalAnalysis.mem_nearestPts_iff_dist_eq_infDist.1
      (minNormSetElem_mem_nearestPts S hne hcl hconv)).2

/-- Variational inequality for `minNormSetElem`: `‖v̂‖ ^ 2 ≤ ⟪v̂, u⟫_ℝ` for every `u ∈ S`. -/
theorem norm_minNormSetElem_sq_le_inner {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n)))
    (hne : S.Nonempty) (hcl : IsClosed S) (hconv : Convex ℝ S) :
    ∀ u ∈ S, ‖minNormSetElem S hne hcl hconv‖ ^ 2 ≤ ⟪minNormSetElem S hne hcl hconv, u⟫_ℝ := by
  intro u hu
  set vHat := minNormSetElem S hne hcl hconv
  have hvi : ⟪0 - vHat, u - vHat⟫_ℝ ≤ 0 :=
    ((VariationalAnalysis.mem_nearestPts_iff_inner_le_zero_of_convex hconv).1
      (minNormSetElem_mem_nearestPts S hne hcl hconv)).2 u hu
  rw [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq] at hvi
  linarith

/-- For `0 ≤ ε`, the Clarke generalized gradient at `x` is contained in the Goldstein
`ε`-subdifferential at `x`. -/
theorem clarkeGradSet_subset_goldsteinSubdiff {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) (x : EuclideanSpace ℝ (Fin n)) :
    NonsmoothOptimization.clarkeGradSet f x ⊆ NonsmoothOptimization.goldsteinSubdiff f ε x :=
  fun _ hg ↦ NonsmoothOptimization.clarkeGradBall_subset_goldsteinSubdiff f ε x
    (NonsmoothOptimization.mem_clarkeGradBall_iff.2 ⟨x, Metric.mem_closedBall_self hε, hg⟩)

/-- For a locally Lipschitz function `f` and `0 ≤ ε`, `goldsteinSubdiff f ε x` is nonempty. -/
theorem nonempty_goldsteinSubdiff_of_locallyLipschitz {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : LocallyLipschitz f) {ε : ℝ} (hε : 0 ≤ ε)
    (x : EuclideanSpace ℝ (Fin n)) :
    (NonsmoothOptimization.goldsteinSubdiff f ε x).Nonempty := by
  have hloc := VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 hf x
  obtain ⟨g, hg⟩ := NonsmoothOptimization.nonempty_clarkeGradSet_of_isLocallyLipschitzAt hloc
  exact ⟨g, clarkeGradSet_subset_goldsteinSubdiff f hε x hg⟩

/-- Minimal-norm element of the Goldstein `ε`-subdifferential `∂_ε f(x)` for locally Lipschitz `f`
and `0 ≤ ε`. -/
noncomputable def goldsteinMinNorm {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : LocallyLipschitz f) {ε : ℝ} (hε : 0 ≤ ε) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  minNormSetElem (NonsmoothOptimization.goldsteinSubdiff f ε x)
    (nonempty_goldsteinSubdiff_of_locallyLipschitz hf hε x)
    isClosed_closure
    (convex_convexHull ℝ _).closure

/-- Definitional unfolding of `goldsteinMinNorm`. -/
theorem goldsteinMinNorm_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : LocallyLipschitz f) {ε : ℝ} (hε : 0 ≤ ε) (x : EuclideanSpace ℝ (Fin n)) :
    goldsteinMinNorm f hf hε x =
      minNormSetElem (NonsmoothOptimization.goldsteinSubdiff f ε x)
        (nonempty_goldsteinSubdiff_of_locallyLipschitz hf hε x)
        isClosed_closure
        (convex_convexHull ℝ _).closure := rfl

/-- Normalized Goldstein `ε`-steepest-descent direction `-‖v̂‖⁻¹ • v̂` associated with
`v̂ = goldsteinMinNorm f hf hε x`. -/
noncomputable def goldsteinSteepestDir {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : LocallyLipschitz f) {ε : ℝ} (hε : 0 ≤ ε) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  -‖goldsteinMinNorm f hf hε x‖⁻¹ • goldsteinMinNorm f hf hε x

/-- Definitional unfolding of `goldsteinSteepestDir`. -/
theorem goldsteinSteepestDir_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : LocallyLipschitz f) {ε : ℝ} (hε : 0 ≤ ε) (x : EuclideanSpace ℝ (Fin n)) :
    goldsteinSteepestDir f hf hε x =
      -‖goldsteinMinNorm f hf hε x‖⁻¹ • goldsteinMinNorm f hf hε x := rfl

/-- When `goldsteinMinNorm f hf hε x ≠ 0`, `goldsteinSteepestDir f hf hε x` has unit norm. -/
theorem norm_goldsteinSteepestDir {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : LocallyLipschitz f) {ε : ℝ} (hε : 0 ≤ ε) {x : EuclideanSpace ℝ (Fin n)}
    (hv : goldsteinMinNorm f hf hε x ≠ 0) :
    ‖goldsteinSteepestDir f hf hε x‖ = 1 := by
  rw [goldsteinSteepestDir_def, norm_smul, norm_neg, Real.norm_eq_abs,
    abs_of_pos (inv_pos.2 (norm_pos_iff.2 hv)), inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]

/-- Uniform Goldstein steepest-descent inner-product bound: when `v̂ = goldsteinMinNorm f hf hε x`
is nonzero, every `v ∈ goldsteinSubdiff f ε x` satisfies `⟪v, d_s⟫_ℝ ≤ -‖v̂‖ < 0`. -/
theorem inner_goldsteinSteepestDir_le {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : LocallyLipschitz f) {ε : ℝ} (hε : 0 ≤ ε) {x : EuclideanSpace ℝ (Fin n)}
    (hv : goldsteinMinNorm f hf hε x ≠ 0) {v : EuclideanSpace ℝ (Fin n)}
    (hmem : v ∈ NonsmoothOptimization.goldsteinSubdiff f ε x) :
    ⟪v, goldsteinSteepestDir f hf hε x⟫_ℝ ≤ -‖goldsteinMinNorm f hf hε x‖ ∧
      -‖goldsteinMinNorm f hf hε x‖ < 0 := by
  set vHat := goldsteinMinNorm f hf hε x
  have hn_pos : 0 < ‖vHat‖ := norm_pos_iff.2 hv
  refine ⟨?_, neg_lt_zero.2 hn_pos⟩
  have hvi := norm_minNormSetElem_sq_le_inner (NonsmoothOptimization.goldsteinSubdiff f ε x)
    (nonempty_goldsteinSubdiff_of_locallyLipschitz hf hε x)
    isClosed_closure (convex_convexHull ℝ _).closure v hmem
  change ‖vHat‖ ^ 2 ≤ ⟪vHat, v⟫_ℝ at hvi
  rw [goldsteinSteepestDir_def, real_inner_smul_right, neg_mul]
  change -(‖vHat‖⁻¹ * ⟪v, vHat⟫_ℝ) ≤ -‖vHat‖
  rw [real_inner_comm vHat v]
  have hmul := mul_le_mul_of_nonneg_left hvi (inv_pos.2 hn_pos).le
  have hcancel : ‖vHat‖⁻¹ * ‖vHat‖ ^ 2 = ‖vHat‖ := by
    rw [sq, ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
  linarith

/-- Clarke directional derivative bound along the Goldstein steepest-descent direction:
`(clarkeDirDeriv f x d_s).toReal ≤ -‖goldsteinMinNorm f hf hε x‖`. -/
theorem toReal_clarkeDirDeriv_goldsteinSteepestDir_le {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : LocallyLipschitz f) {ε : ℝ} (hε : 0 ≤ ε)
    {x : EuclideanSpace ℝ (Fin n)} (hv : goldsteinMinNorm f hf hε x ≠ 0) :
    (VariationalAnalysis.clarkeDirDeriv f x (goldsteinSteepestDir f hf hε x)).toReal ≤
      -‖goldsteinMinNorm f hf hε x‖ := by
  obtain ⟨K, hK⟩ := VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 hf x
  set d_s := goldsteinSteepestDir f hf hε x
  obtain ⟨ξ, hξ, heq⟩ := hK.exists_mem_clarkeSubdiff_apply_eq d_s
  set g := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ξ
  have hg_clarke : g ∈ NonsmoothOptimization.clarkeGradSet f x := by
    rw [NonsmoothOptimization.mem_clarkeGradSet_iff, LinearIsometryEquiv.apply_symm_apply]
    exact hξ
  have hg_gold : g ∈ NonsmoothOptimization.goldsteinSubdiff f ε x :=
    clarkeGradSet_subset_goldsteinSubdiff f hε x hg_clarke
  have hval : (VariationalAnalysis.clarkeDirDeriv f x d_s).toReal = ⟪g, d_s⟫_ℝ := by
    rw [← heq, EReal.toReal_coe]
    have hdual : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) g = ξ :=
      LinearIsometryEquiv.apply_symm_apply _ ξ
    simpa only [InnerProductSpace.toDual_apply_apply] using
      congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ L d_s) hdual.symm
  rw [hval]
  exact (inner_goldsteinSteepestDir_le hf hε hv hg_gold).1

end MinNormSet

/-! ### Finite-Sample Minimal-Norm Element and Simplex-Constrained Convex QP -/

section MinNormElemAndQP

/-- Minimal-norm element of the convex hull `convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin n)))`
of a nonempty finite sample `V`. -/
noncomputable def minNormElem {n : ℕ} (V : Finset (EuclideanSpace ℝ (Fin n)))
    (hV : V.Nonempty) : EuclideanSpace ℝ (Fin n) :=
  minNormSetElem (convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin n))))
    ((Finset.coe_nonempty.2 hV).convexHull) (V.finite_toSet.isClosed_convexHull ℝ)
    (convex_convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin n))))

/-- Definitional unfolding of `minNormElem`. -/
theorem minNormElem_def {n : ℕ} (V : Finset (EuclideanSpace ℝ (Fin n))) (hV : V.Nonempty) :
    minNormElem V hV =
      minNormSetElem (convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin n))))
        ((Finset.coe_nonempty.2 hV).convexHull) (V.finite_toSet.isClosed_convexHull ℝ)
        (convex_convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin n)))) := rfl

/-- `minNormElem V hV` belongs to `convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin n)))`. -/
theorem minNormElem_mem {n : ℕ} (V : Finset (EuclideanSpace ℝ (Fin n))) (hV : V.Nonempty) :
    minNormElem V hV ∈ convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin n))) :=
  minNormSetElem_mem _ _ _ _

/-- `minNormElem V hV` minimizes the Euclidean norm over `convexHull ℝ (V : Set _)`. -/
theorem norm_minNormElem_le {n : ℕ} (V : Finset (EuclideanSpace ℝ (Fin n))) (hV : V.Nonempty) :
    ∀ u ∈ convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin n))), ‖minNormElem V hV‖ ≤ ‖u‖ :=
  norm_minNormSetElem_le _ _ _ _

/-- For every sampled vector `g ∈ V`, `‖minNormElem V hV‖ ≤ ‖g‖`. -/
theorem norm_minNormElem_le_of_mem {n : ℕ} (V : Finset (EuclideanSpace ℝ (Fin n)))
    (hV : V.Nonempty) : ∀ g ∈ V, ‖minNormElem V hV‖ ≤ ‖g‖ := fun g hg ↦
  norm_minNormElem_le V hV g (subset_convexHull ℝ _ (Finset.mem_coe.2 hg))

/-- Uniqueness of `minNormElem V hV` among minimal-norm vectors in `convexHull ℝ (V : Set _)`. -/
theorem minNormElem_unique {n : ℕ} (V : Finset (EuclideanSpace ℝ (Fin n))) (hV : V.Nonempty) :
    ∀ v ∈ convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin n))),
      (∀ u ∈ convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin n))), ‖v‖ ≤ ‖u‖) →
        v = minNormElem V hV :=
  minNormSetElem_unique _ _ _ _

/-- The norm of `minNormElem V hV` equals the distance from `0` to `convexHull ℝ (V : Set _)`. -/
theorem norm_minNormElem_eq_infDist {n : ℕ} (V : Finset (EuclideanSpace ℝ (Fin n)))
    (hV : V.Nonempty) :
    ‖minNormElem V hV‖ = Metric.infDist 0 (convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin n)))) :=
  norm_minNormSetElem_eq_infDist _ _ _ _

/-- Stationarity-threshold characterization: `‖minNormElem V hV‖ ≤ δ` if and only if some element
of `convexHull ℝ (V : Set _)` has norm at most `δ`. -/
theorem norm_minNormElem_le_iff_exists {n : ℕ} (V : Finset (EuclideanSpace ℝ (Fin n)))
    (hV : V.Nonempty) {δ : ℝ} :
    ‖minNormElem V hV‖ ≤ δ ↔
      ∃ v ∈ convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin n))), ‖v‖ ≤ δ :=
  ⟨fun h ↦ ⟨minNormElem V hV, minNormElem_mem V hV, h⟩,
    fun ⟨v, hv, hle⟩ ↦ (norm_minNormElem_le V hV v hv).trans hle⟩

/-- The probability simplex `{p : Fin m → ℝ | (∀ ℓ, 0 ≤ p ℓ) ∧ ∑ ℓ, p ℓ = 1}` in `ℝ^m`. -/
def probSimplex (m : ℕ) : Set (Fin m → ℝ) := {p | (∀ ℓ, 0 ≤ p ℓ) ∧ ∑ ℓ, p ℓ = 1}
/-- Definitional unfolding of `probSimplex`. -/
theorem probSimplex_def (m : ℕ) : probSimplex m = {p | (∀ ℓ, 0 ≤ p ℓ) ∧ ∑ ℓ, p ℓ = 1} := rfl
/-- Membership characterization for `probSimplex`. -/
@[simp, grind =] theorem mem_probSimplex_iff {m : ℕ} {p : Fin m → ℝ} :
    p ∈ probSimplex m ↔ (∀ ℓ, 0 ≤ p ℓ) ∧ ∑ ℓ, p ℓ = 1 := Iff.rfl

/-- Identification of `probSimplex m` with the weight vectors of `Convexity.StdSimplex ℝ (Fin m)`.
-/
theorem probSimplex_eq_range_stdSimplex_weights (m : ℕ) :
    probSimplex m =
      Set.range (fun t : Convexity.StdSimplex ℝ (Fin m) ↦ (t.weights : Fin m → ℝ)) := by
  rw [Convexity.StdSimplex.range_toFun_comp_weights]; ext p; simp [probSimplex]

/-- `probSimplex m` is convex in `Fin m → ℝ`. -/
theorem convex_probSimplex (m : ℕ) : Convex ℝ (probSimplex m) := by
  intro p hp q hq a b ha hb hab
  refine ⟨fun ℓ ↦ add_nonneg (mul_nonneg ha (hp.1 ℓ)) (mul_nonneg hb (hq.1 ℓ)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hp.2, hq.2, mul_one, hab]

/-- `probSimplex m` is compact in `Fin m → ℝ`. -/
theorem isCompact_probSimplex (m : ℕ) : IsCompact (probSimplex m) := by
  rw [probSimplex_eq_range_stdSimplex_weights]
  exact isCompact_range
    (continuous_pi fun i ↦ Convexity.StdSimplex.continuous_weights_apply ℝ i)

/-- Standard basis vector `Pi.single i 1` belongs to `probSimplex m`. -/
theorem single_mem_probSimplex {m : ℕ} (i : Fin m) : Pi.single i (1 : ℝ) ∈ probSimplex m := by
  refine ⟨fun ℓ ↦ ?_, by simp⟩
  by_cases h : ℓ = i
  · subst h; simp
  · simp [Pi.single_eq_of_ne h]

/-- Linear combination `∑ ℓ, p ℓ • g ℓ` of sampled vectors `g : Fin m → EuclideanSpace ℝ (Fin n)`.
-/
def sampleCombo {n m : ℕ} (g : Fin m → EuclideanSpace ℝ (Fin n)) (p : Fin m → ℝ) :
    EuclideanSpace ℝ (Fin n) := ∑ ℓ, p ℓ • g ℓ
/-- Definitional unfolding of `sampleCombo`. -/
@[simp, grind =] theorem sampleCombo_apply {n m : ℕ} (g : Fin m → EuclideanSpace ℝ (Fin n))
    (p : Fin m → ℝ) : sampleCombo g p = ∑ ℓ, p ℓ • g ℓ := rfl

/-- Sample matrix `V ∈ ℝ^{n × m}` whose columns are the sampled vectors `g ℓ`. -/
def sampleMatrix {n m : ℕ} (g : Fin m → EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun i ℓ ↦ g ℓ i
/-- Entrywise unfolding of `sampleMatrix`. -/
@[simp, grind =] theorem sampleMatrix_apply {n m : ℕ} (g : Fin m → EuclideanSpace ℝ (Fin n))
    (i : Fin n) (ℓ : Fin m) : sampleMatrix g i ℓ = g ℓ i := rfl

/-- Gram matrix `G = Vᵀ * V ∈ ℝ^{m × m}` associated with sampled vectors `g`. -/
def gramMatrix {n m : ℕ} (g : Fin m → EuclideanSpace ℝ (Fin n)) : Matrix (Fin m) (Fin m) ℝ :=
  (sampleMatrix g)ᵀ * sampleMatrix g
/-- Definitional unfolding of `gramMatrix`. -/
theorem gramMatrix_def {n m : ℕ} (g : Fin m → EuclideanSpace ℝ (Fin n)) :
    gramMatrix g = (sampleMatrix g)ᵀ * sampleMatrix g := rfl

/-- Convex quadratic-program objective `(1 / 2) * pᵀ G p` on `Fin m → ℝ`. -/
noncomputable def qpObjective {n m : ℕ} (g : Fin m → EuclideanSpace ℝ (Fin n))
    (p : Fin m → ℝ) : ℝ := (1 / 2) * dotProduct p (gramMatrix g *ᵥ p)
/-- Definitional unfolding of `qpObjective`. -/
@[simp, grind =] theorem qpObjective_apply {n m : ℕ} (g : Fin m → EuclideanSpace ℝ (Fin n))
    (p : Fin m → ℝ) : qpObjective g p = (1 / 2) * dotProduct p (gramMatrix g *ᵥ p) := rfl

/-- Matrix-vector product `sampleMatrix g *ᵥ p` agrees coordinatewise with `sampleCombo g p`. -/
theorem sampleMatrix_mulVec_eq_sampleCombo {n m : ℕ} (g : Fin m → EuclideanSpace ℝ (Fin n))
    (p : Fin m → ℝ) (i : Fin n) : (sampleMatrix g *ᵥ p) i = (sampleCombo g p) i := by
  simp only [Matrix.mulVec, dotProduct, sampleMatrix_apply, sampleCombo_apply]
  have hsum : (∑ ℓ : Fin m, p ℓ • g ℓ) i = ∑ ℓ : Fin m, p ℓ * g ℓ i := by
    let evalCoord : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ :=
      { toFun := fun x ↦ x i, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    exact map_sum evalCoord (fun ℓ ↦ p ℓ • g ℓ) Finset.univ
  rw [hsum]
  exact Finset.sum_congr rfl fun ℓ _ ↦ mul_comm (g ℓ i) (p ℓ)

/-- Each entry `(gramMatrix g) i j` equals the Euclidean inner product `⟪g i, g j⟫_ℝ`. -/
@[simp, grind =] theorem gramMatrix_apply {n m : ℕ} (g : Fin m → EuclideanSpace ℝ (Fin n))
    (i j : Fin m) : gramMatrix g i j = ⟪g i, g j⟫_ℝ := by
  simp only [gramMatrix_def, Matrix.mul_apply, Matrix.transpose_apply, sampleMatrix_apply,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun r _ ↦ mul_comm (g i r) (g j r)

/-- The Gram matrix `gramMatrix g = (sampleMatrix g)ᵀ * sampleMatrix g` is positive semidefinite.
-/
theorem posSemidef_gramMatrix {n m : ℕ} (g : Fin m → EuclideanSpace ℝ (Fin n)) :
    (gramMatrix g).PosSemidef := by
  rw [gramMatrix_def, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  refine .of_dotProduct_mulVec_nonneg (Matrix.isHermitian_conjTranspose_mul_self _) fun x ↦ ?_
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star]
  exact Finset.sum_nonneg fun i _ ↦ star_trivial ((sampleMatrix g *ᵥ x) i) ▸ mul_self_nonneg _

/-- Quadratic identity `qpObjective g p = (1 / 2) * ‖sampleCombo g p‖ ^ 2`. -/
theorem qpObjective_eq_half_norm_sq {n m : ℕ} (g : Fin m → EuclideanSpace ℝ (Fin n))
    (p : Fin m → ℝ) : qpObjective g p = (1 / 2) * ‖sampleCombo g p‖ ^ 2 := by
  rw [qpObjective_apply, gramMatrix_def, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose, EuclideanSpace.norm_sq_eq]
  congr 1; simp only [dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sampleMatrix_mulVec_eq_sampleCombo, Real.norm_eq_abs, sq_abs, sq]

private def sampleComboLinearMap {n m : ℕ} (g : Fin m → EuclideanSpace ℝ (Fin n)) :
    (Fin m → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun := sampleCombo g
  map_add' p q := by simp [sampleCombo, add_smul, Finset.sum_add_distrib]
  map_smul' c p := by simp [sampleCombo, mul_smul, Finset.smul_sum]

/-- `qpObjective g` is convex on the standard probability simplex `probSimplex m`. -/
theorem convexOn_qpObjective {n m : ℕ} (g : Fin m → EuclideanSpace ℝ (Fin n)) :
    ConvexOn ℝ (probSimplex m) (qpObjective g) := by
  have hnorm_sq : ConvexOn ℝ Set.univ (fun u : EuclideanSpace ℝ (Fin n) ↦ (1 / 2) * ‖u‖ ^ 2) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have hcomb : ‖a • x + b • y‖ ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
        mul_pow, mul_pow, real_inner_smul_left, real_inner_smul_right]
      have hsub : 0 ≤ a * b * ‖x - y‖ ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg ‖x - y‖)
      rw [norm_sub_sq_real] at hsub
      have ha1 : a * ‖x‖ ^ 2 = a * (a + b) * ‖x‖ ^ 2 := by rw [hab, mul_one]
      have hb1 : b * ‖y‖ ^ 2 = b * (a + b) * ‖y‖ ^ 2 := by rw [hab, mul_one]
      nlinarith
    linarith
  have huniv : ConvexOn ℝ Set.univ (qpObjective g) := by
    convert hnorm_sq.comp_linearMap (sampleComboLinearMap g) using 1
    · simp
    · ext p; exact qpObjective_eq_half_norm_sq g p
  exact huniv.subset (subset_univ _) (convex_probSimplex m)

/-- Simplicial parametrization of the convex hull:
`convexHull ℝ (Set.range g) = sampleCombo g '' probSimplex m`. -/
theorem convexHull_range_eq_image_probSimplex {n m : ℕ}
    (g : Fin m → EuclideanSpace ℝ (Fin n)) :
    convexHull ℝ (Set.range g) = sampleCombo g '' probSimplex m := by
  refine Subset.antisymm (convexHull_min ?_ ?_) ?_
  · rintro _ ⟨ℓ, rfl⟩
    refine ⟨Pi.single ℓ 1, single_mem_probSimplex ℓ, ?_⟩
    simp only [sampleCombo_apply]; rw [Finset.sum_eq_single ℓ]
    · simp
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · intro h; exact False.elim (h (Finset.mem_univ ℓ))
  · exact (convex_probSimplex m).linear_image (sampleComboLinearMap g)
  · rintro _ ⟨p, hp, rfl⟩
    exact mem_convexHull_of_exists_fintype p g hp.1 hp.2 (fun ℓ ↦ ⟨ℓ, rfl⟩) rfl

/-- When `[NeZero m]`, `qpObjective g` attains its minimum on `probSimplex m` at some
`pStar ∈ probSimplex m`, and `sampleCombo g pStar` coincides with `minNormElem` of the sampled
set `Finset.univ.image g`. -/
theorem exists_probSimplex_isMinOn_qpObjective {n m : ℕ} [NeZero m]
    (g : Fin m → EuclideanSpace ℝ (Fin n)) :
    ∃ pStar ∈ probSimplex m,
      IsMinOn (qpObjective g) (probSimplex m) pStar ∧
        sampleCombo g pStar =
          minNormElem (Finset.univ.image g) (Finset.univ_nonempty.image g) := by
  set V := Finset.univ.image g
  have hV : V.Nonempty := Finset.univ_nonempty.image g
  have hV_coe : (V : Set (EuclideanSpace ℝ (Fin n))) = Set.range g := by simp [V]
  have hmem : minNormElem V hV ∈ sampleCombo g '' probSimplex m := by
    rw [← convexHull_range_eq_image_probSimplex, ← hV_coe]; exact minNormElem_mem V hV
  obtain ⟨pStar, hpStar, hcombo⟩ := hmem
  refine ⟨pStar, hpStar, fun p hp ↦ ?_, hcombo⟩
  change qpObjective g pStar ≤ qpObjective g p
  rw [qpObjective_eq_half_norm_sq, qpObjective_eq_half_norm_sq, hcombo]
  have hp_mem : sampleCombo g p ∈ convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin n))) := by
    rw [hV_coe, convexHull_range_eq_image_probSimplex]; exact ⟨p, hp, rfl⟩
  have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_minNormElem_le V hV _ hp_mem) 2
  linarith

/-- Every minimizer `p ∈ probSimplex m` of `qpObjective g` on `probSimplex m` induces the unique
minimal-norm vector `minNormElem (Finset.univ.image g) _`. -/
theorem sampleCombo_eq_minNormElem_of_isMinOn_qpObjective {n m : ℕ} [NeZero m]
    (g : Fin m → EuclideanSpace ℝ (Fin n)) {p : Fin m → ℝ} (hp : p ∈ probSimplex m)
    (hmin : IsMinOn (qpObjective g) (probSimplex m) p) :
    sampleCombo g p = minNormElem (Finset.univ.image g) (Finset.univ_nonempty.image g) := by
  set V := Finset.univ.image g
  have hV : V.Nonempty := Finset.univ_nonempty.image g
  have hV_coe : (V : Set (EuclideanSpace ℝ (Fin n))) = Set.range g := by simp [V]
  refine minNormElem_unique V hV (sampleCombo g p) ?_ fun u hu ↦ ?_
  · rw [hV_coe, convexHull_range_eq_image_probSimplex]; exact ⟨p, hp, rfl⟩
  · rw [hV_coe, convexHull_range_eq_image_probSimplex] at hu
    obtain ⟨q, hq, rfl⟩ := hu
    have hqp : qpObjective g p ≤ qpObjective g q := hmin hq
    rw [qpObjective_eq_half_norm_sq, qpObjective_eq_half_norm_sq] at hqp
    exact (abs_le_of_sq_le_sq' (by linarith) (norm_nonneg _)).2

/-- Any two minimizers `p₁, p₂ ∈ probSimplex m` of `qpObjective g` yield the same minimal-norm
combination `sampleCombo g p₁ = sampleCombo g p₂`. -/
theorem sampleCombo_eq_of_isMinOn_qpObjective {n m : ℕ}
    (g : Fin m → EuclideanSpace ℝ (Fin n)) {p₁ p₂ : Fin m → ℝ}
    (hp₁ : p₁ ∈ probSimplex m) (hmin₁ : IsMinOn (qpObjective g) (probSimplex m) p₁)
    (hp₂ : p₂ ∈ probSimplex m) (hmin₂ : IsMinOn (qpObjective g) (probSimplex m) p₂) :
    sampleCombo g p₁ = sampleCombo g p₂ := by
  have hm : NeZero m := ⟨by intro hm0; subst hm0; have hsum := hp₁.2; simp at hsum⟩
  rw [sampleCombo_eq_minNormElem_of_isMinOn_qpObjective g hp₁ hmin₁,
    sampleCombo_eq_minNormElem_of_isMinOn_qpObjective g hp₂ hmin₂]

/-- Non-uniqueness of the simplex QP coefficient vector under column linear dependence: for every
`n` with `[NeZero n]`, there exist `g : Fin 2 → EuclideanSpace ℝ (Fin n)` with linearly dependent
nonzero columns (`g 0 = g 1 ≠ 0`) and distinct simplex minimizers `p₁ ≠ p₂` of `qpObjective g`. -/
theorem exists_nonunique_qpObjective_minimizer_of_dependent (n : ℕ) [NeZero n] :
    ∃ (g : Fin 2 → EuclideanSpace ℝ (Fin n)) (p₁ p₂ : Fin 2 → ℝ),
      g 0 ≠ 0 ∧ g 0 = g 1 ∧ ¬ LinearIndependent ℝ g ∧
        p₁ ∈ probSimplex 2 ∧ p₂ ∈ probSimplex 2 ∧ p₁ ≠ p₂ ∧
        IsMinOn (qpObjective g) (probSimplex 2) p₁ ∧
        IsMinOn (qpObjective g) (probSimplex 2) p₂ := by
  let v₀ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pi.single (0 : Fin n) (1 : ℝ))
  have hv₀ : v₀ ≠ 0 := fun h0 ↦ by
    have hcoord : v₀ 0 = 0 := congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x 0) h0
    simp [v₀] at hcoord
  let g : Fin 2 → EuclideanSpace ℝ (Fin n) := fun _ ↦ v₀
  have hnot_li : ¬ LinearIndependent ℝ g := fun hli ↦ by
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    exact h01 (hli.injective rfl)
  have hconst : ∀ p ∈ probSimplex 2, sampleCombo g p = v₀ := fun p hp ↦ by
    simp only [sampleCombo_apply, g, ← Finset.sum_smul, hp.2, one_smul]
  refine ⟨g, Pi.single 0 1, Pi.single 1 1, hv₀, rfl, hnot_li,
    single_mem_probSimplex 0, single_mem_probSimplex 1, ?_, ?_, ?_⟩
  · intro heq
    have h0 := congrArg (fun p : Fin 2 → ℝ ↦ p 0) heq; simp at h0
  · intro p hp; change qpObjective g (Pi.single 0 1) ≤ qpObjective g p
    rw [qpObjective_eq_half_norm_sq, qpObjective_eq_half_norm_sq,
      hconst _ (single_mem_probSimplex 0), hconst p hp]
  · intro p hp; change qpObjective g (Pi.single 1 1) ≤ qpObjective g p
    rw [qpObjective_eq_half_norm_sq, qpObjective_eq_half_norm_sq,
      hconst _ (single_mem_probSimplex 1), hconst p hp]

end MinNormElemAndQP

/-! ### Matrix Conjugate Subgradient Recurrence and Bounded-Angle Safeguard -/

section MatCSGAndAngle

/-- Recursive matrix conjugate subgradient search direction sequence:
`matCSGDir v B 0 = -v 0` and `matCSGDir v B (k + 1) = -v (k + 1) + B_k * d_k`. -/
noncomputable def matCSGDir {n : ℕ} (v : ℕ → EuclideanSpace ℝ (Fin n))
    (B : ℕ → Matrix (Fin n) (Fin n) ℝ) : ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => -v 0
  | k + 1 => -v (k + 1) + Matrix.toEuclideanLin (B k) (matCSGDir v B k)
/-- Initial step of `matCSGDir`. -/
@[simp, grind =] theorem matCSGDir_zero {n : ℕ} (v : ℕ → EuclideanSpace ℝ (Fin n))
    (B : ℕ → Matrix (Fin n) (Fin n) ℝ) : matCSGDir v B 0 = -v 0 := rfl
/-- Recurrence step of `matCSGDir`. -/
@[simp, grind =] theorem matCSGDir_succ {n : ℕ} (v : ℕ → EuclideanSpace ℝ (Fin n))
    (B : ℕ → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    matCSGDir v B (k + 1) = -v (k + 1) + Matrix.toEuclideanLin (B k) (matCSGDir v B k) := rfl

/-- Classical scalar conjugate-subgradient recurrence `d_0 = -v_0`, `d_{k+1} = -v_{k+1} + β_k d_k`.
-/
def scalarCGDir {n : ℕ} (v : ℕ → EuclideanSpace ℝ (Fin n)) (β : ℕ → ℝ) :
    ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => -v 0
  | k + 1 => -v (k + 1) + β k • scalarCGDir v β k
/-- Initial step of `scalarCGDir`. -/
@[simp, grind =] theorem scalarCGDir_zero {n : ℕ} (v : ℕ → EuclideanSpace ℝ (Fin n))
    (β : ℕ → ℝ) : scalarCGDir v β 0 = -v 0 := rfl
/-- Recurrence step of `scalarCGDir`. -/
@[simp, grind =] theorem scalarCGDir_succ {n : ℕ} (v : ℕ → EuclideanSpace ℝ (Fin n))
    (β : ℕ → ℝ) (k : ℕ) :
    scalarCGDir v β (k + 1) = -v (k + 1) + β k • scalarCGDir v β k := rfl

/-- Specializing `matCSGDir` to scalar multiples `β k • 1` of the identity matrix recovers
`scalarCGDir`. -/
theorem matCSGDir_scalar_eq {n : ℕ} (v : ℕ → EuclideanSpace ℝ (Fin n)) (β : ℕ → ℝ) :
    matCSGDir v (fun k ↦ β k • (1 : Matrix (Fin n) (Fin n) ℝ)) = scalarCGDir v β := by
  funext k; induction k with
  | zero => rfl
  | succ k ih =>
    rw [matCSGDir_succ, scalarCGDir_succ, ih, map_smul, LinearMap.smul_apply]
    congr 2; ext i; simp [Matrix.toEuclideanLin]

/-- Subgradient model displacement vector `q_k = v_{k+1} - v_k`. -/
def subgradDisp {n : ℕ} (v : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  v (k + 1) - v k
/-- Definitional unfolding of `subgradDisp`. -/
@[simp, grind =] theorem subgradDisp_apply {n : ℕ} (v : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    subgradDisp v k = v (k + 1) - v k := rfl

/-- Cosine `⟪v, d⟫_ℝ / √(‖v‖² * ‖d‖²)` of the angle between `v` and `d`. -/
noncomputable def angleCosine {n : ℕ} (v d : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪v, d⟫_ℝ / Real.sqrt (‖v‖ ^ 2 * ‖d‖ ^ 2)
/-- Definitional unfolding of `angleCosine`. -/
theorem angleCosine_def {n : ℕ} (v d : EuclideanSpace ℝ (Fin n)) :
    angleCosine v d = ⟪v, d⟫_ℝ / Real.sqrt (‖v‖ ^ 2 * ‖d‖ ^ 2) := rfl

/-- Auxiliary quantity `‖v‖² * ‖d‖² * (1 - angleCosine v d ^ 2) / (1 - ϱ ^ 2)` used in the
bounded-angle correction step. -/
noncomputable def angleAuxW {n : ℕ} (ϱ : ℝ) (v d : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖v‖ ^ 2 * ‖d‖ ^ 2 * (1 - angleCosine v d ^ 2) / (1 - ϱ ^ 2)
/-- Definitional unfolding of `angleAuxW`. -/
theorem angleAuxW_def {n : ℕ} (ϱ : ℝ) (v d : EuclideanSpace ℝ (Fin n)) :
    angleAuxW ϱ v d = ‖v‖ ^ 2 * ‖d‖ ^ 2 * (1 - angleCosine v d ^ 2) / (1 - ϱ ^ 2) := rfl

/-- Correction step weight `(⟪v, d⟫_ℝ + ϱ * √(angleAuxW ϱ v d)) / ‖v‖²`. -/
noncomputable def angleStepWeight {n : ℕ} (ϱ : ℝ) (v d : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (⟪v, d⟫_ℝ + ϱ * Real.sqrt (angleAuxW ϱ v d)) / ‖v‖ ^ 2
/-- Definitional unfolding of `angleStepWeight`. -/
theorem angleStepWeight_def {n : ℕ} (ϱ : ℝ) (v d : EuclideanSpace ℝ (Fin n)) :
    angleStepWeight ϱ v d = (⟪v, d⟫_ℝ + ϱ * Real.sqrt (angleAuxW ϱ v d)) / ‖v‖ ^ 2 := rfl

/-- Unconditional shift `d - angleStepWeight ϱ v d • v` from the bounded-angle correction formula.
-/
noncomputable def rawCorrectedDir {n : ℕ} (ϱ : ℝ) (v d : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) := d - angleStepWeight ϱ v d • v
/-- Definitional unfolding of `rawCorrectedDir`. -/
theorem rawCorrectedDir_def {n : ℕ} (ϱ : ℝ) (v d : EuclideanSpace ℝ (Fin n)) :
    rawCorrectedDir ϱ v d = d - angleStepWeight ϱ v d • v := rfl

/-- Piecewise safeguarded search direction keeping `d` when `⟪v, d⟫_ℝ ≤ -ϱ * √(‖v‖² * ‖d‖²)`
and applying `rawCorrectedDir ϱ v d` otherwise. -/
noncomputable def safeguardedMatCSGDir {n : ℕ} (ϱ : ℝ) (v d : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  if ⟪v, d⟫_ℝ ≤ -ϱ * Real.sqrt (‖v‖ ^ 2 * ‖d‖ ^ 2) then d else rawCorrectedDir ϱ v d
/-- Definitional unfolding of `safeguardedMatCSGDir`. -/
theorem safeguardedMatCSGDir_def {n : ℕ} (ϱ : ℝ) (v d : EuclideanSpace ℝ (Fin n)) :
    safeguardedMatCSGDir ϱ v d =
      if ⟪v, d⟫_ℝ ≤ -ϱ * Real.sqrt (‖v‖ ^ 2 * ‖d‖ ^ 2) then d else rawCorrectedDir ϱ v d := rfl

/-- Safeguarded search direction with steepest-descent fallback `-v` along the positively collinear
ray `angleCosine v d = 1`. -/
noncomputable def fallbackMatCSGDir {n : ℕ} (ϱ : ℝ) (v d : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  if ⟪v, d⟫_ℝ ≤ -ϱ * Real.sqrt (‖v‖ ^ 2 * ‖d‖ ^ 2) then d
  else if angleCosine v d = 1 then -v
  else rawCorrectedDir ϱ v d
/-- Definitional unfolding of `fallbackMatCSGDir`. -/
theorem fallbackMatCSGDir_def {n : ℕ} (ϱ : ℝ) (v d : EuclideanSpace ℝ (Fin n)) :
    fallbackMatCSGDir ϱ v d =
      if ⟪v, d⟫_ℝ ≤ -ϱ * Real.sqrt (‖v‖ ^ 2 * ‖d‖ ^ 2) then d
      else if angleCosine v d = 1 then -v
      else rawCorrectedDir ϱ v d := rfl

private lemma sqrt_norm_sq_mul_norm_sq {n : ℕ} (v d : EuclideanSpace ℝ (Fin n)) :
    Real.sqrt (‖v‖ ^ 2 * ‖d‖ ^ 2) = ‖v‖ * ‖d‖ := by
  rw [← mul_pow, Real.sqrt_sq (mul_nonneg (norm_nonneg v) (norm_nonneg d))]

/-- Simplified norm-product formula `angleCosine v d = ⟪v, d⟫_ℝ / (‖v‖ * ‖d‖)`. -/
theorem angleCosine_eq_inner_div_mul_norm {n : ℕ} (v d : EuclideanSpace ℝ (Fin n)) :
    angleCosine v d = ⟪v, d⟫_ℝ / (‖v‖ * ‖d‖) := by
  rw [angleCosine_def, sqrt_norm_sq_mul_norm_sq]

/-- Cauchy–Schwarz bound `angleCosine v d ∈ [-1, 1]` for nonzero `v, d`. -/
theorem angleCosine_mem_Icc {n : ℕ} {v d : EuclideanSpace ℝ (Fin n)}
    (hv : v ≠ 0) (hd : d ≠ 0) : angleCosine v d ∈ Set.Icc (-1) 1 := by
  have hprod : 0 < ‖v‖ * ‖d‖ := mul_pos (norm_pos_iff.2 hv) (norm_pos_iff.2 hd)
  rw [angleCosine_eq_inner_div_mul_norm, Set.mem_Icc, le_div_iff₀ hprod, div_le_iff₀ hprod]
  have hcs := abs_real_inner_le_norm v d
  exact ⟨by linarith [(neg_le_abs _).trans hcs], by linarith [(le_abs_self _).trans hcs]⟩

/-- For `ϱ ∈ (0, 1)`, `angleAuxW ϱ v d` is always nonnegative. -/
theorem angleAuxW_nonneg {n : ℕ} {ϱ : ℝ} (hϱ : ϱ ∈ Set.Ioo (0 : ℝ) 1)
    (v d : EuclideanSpace ℝ (Fin n)) : 0 ≤ angleAuxW ϱ v d := by
  by_cases hv : v = 0
  · simp [angleAuxW_def, hv]
  by_cases hd : d = 0
  · simp [angleAuxW_def, hd]
  have hc := angleCosine_mem_Icc hv hd
  have hc2 : angleCosine v d ^ 2 ≤ 1 := by nlinarith [hc.1, hc.2]
  have hden : 0 < 1 - ϱ ^ 2 := by nlinarith [hϱ.1, hϱ.2]
  rw [angleAuxW_def]
  exact div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sub_nonneg.2 hc2)) hden.le

private lemma angleAuxW_mul_one_sub_sq {n : ℕ} {ϱ : ℝ} (hϱ : ϱ ∈ Set.Ioo (0 : ℝ) 1)
    {v d : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0) (hd : d ≠ 0) :
    angleAuxW ϱ v d * (1 - ϱ ^ 2) = ‖v‖ ^ 2 * ‖d‖ ^ 2 - ⟪v, d⟫_ℝ ^ 2 := by
  have hden : 1 - ϱ ^ 2 ≠ 0 := (by nlinarith [hϱ.1, hϱ.2] : 0 < 1 - ϱ ^ 2).ne'
  have hv2 : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hv)
  have hd2 : ‖d‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hd)
  rw [angleAuxW_def, div_mul_cancel₀ _ hden, angleCosine_eq_inner_div_mul_norm, div_pow, mul_pow]
  field_simp

private lemma inner_rawCorrectedDir {n : ℕ} (ϱ : ℝ) {v : EuclideanSpace ℝ (Fin n)}
    (hv : v ≠ 0) (d : EuclideanSpace ℝ (Fin n)) :
    ⟪v, rawCorrectedDir ϱ v d⟫_ℝ = -ϱ * Real.sqrt (angleAuxW ϱ v d) := by
  have hv2 : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hv)
  rw [rawCorrectedDir_def, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    angleStepWeight_def, div_mul_cancel₀ _ hv2]
  ring

/-- Exact squared-norm identity `‖rawCorrectedDir ϱ v d‖ ^ 2 = angleAuxW ϱ v d / ‖v‖ ^ 2` for
nonzero `v, d` and `ϱ ∈ (0, 1)`. -/
theorem norm_rawCorrectedDir_sq {n : ℕ} {ϱ : ℝ} (hϱ : ϱ ∈ Set.Ioo (0 : ℝ) 1)
    {v d : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0) (hd : d ≠ 0) :
    ‖rawCorrectedDir ϱ v d‖ ^ 2 = angleAuxW ϱ v d / ‖v‖ ^ 2 := by
  set w := angleAuxW ϱ v d
  set ϖ := angleStepWeight ϱ v d
  have hv2_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hv)
  have hw_nonneg : 0 ≤ w := angleAuxW_nonneg hϱ v d
  have hstep : ⟪v, d⟫_ℝ - ϖ * ‖v‖ ^ 2 = -ϱ * Real.sqrt w := by
    dsimp [ϖ]
    rw [angleStepWeight_def, div_mul_cancel₀ _ hv2_pos.ne']
    ring
  have hstep_sq : (⟪v, d⟫_ℝ - ϖ * ‖v‖ ^ 2) ^ 2 = ϱ ^ 2 * w := by
    rw [hstep, mul_pow, neg_sq, Real.sq_sqrt hw_nonneg]
  have hw_id := angleAuxW_mul_one_sub_sq hϱ hv hd
  change w * (1 - ϱ ^ 2) = ‖v‖ ^ 2 * ‖d‖ ^ 2 - ⟪v, d⟫_ℝ ^ 2 at hw_id
  have hexp : ‖rawCorrectedDir ϱ v d‖ ^ 2 * ‖v‖ ^ 2 = w := by
    rw [rawCorrectedDir_def, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_right, real_inner_comm v d]
    change (‖d‖ ^ 2 - 2 * (ϖ * ⟪v, d⟫_ℝ) + ϖ ^ 2 * ‖v‖ ^ 2) * ‖v‖ ^ 2 = w
    nlinarith [hw_id, hstep_sq]
  exact (eq_div_iff hv2_pos.ne').2 hexp

/-- Strict positivity of `angleAuxW ϱ v d` in the non-collinear correction regime
`-ϱ * √(‖v‖² * ‖d‖²) < ⟪v, d⟫_ℝ` and `angleCosine v d < 1`. -/
theorem angleAuxW_pos_of_lt_one {n : ℕ} {ϱ : ℝ} (hϱ : ϱ ∈ Set.Ioo (0 : ℝ) 1)
    {v d : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0) (hd : d ≠ 0)
    (hbranch : -ϱ * Real.sqrt (‖v‖ ^ 2 * ‖d‖ ^ 2) < ⟪v, d⟫_ℝ)
    (hc : angleCosine v d < 1) : 0 < angleAuxW ϱ v d := by
  have hprod : 0 < ‖v‖ * ‖d‖ := mul_pos (norm_pos_iff.2 hv) (norm_pos_iff.2 hd)
  rw [sqrt_norm_sq_mul_norm_sq] at hbranch
  have hc_gt : -1 < angleCosine v d := by
    rw [angleCosine_eq_inner_div_mul_norm, lt_div_iff₀ hprod]
    nlinarith [hϱ.2, hprod]
  have hc2 : angleCosine v d ^ 2 < 1 := by nlinarith [hc_gt, hc]
  have hden : 0 < 1 - ϱ ^ 2 := by nlinarith [hϱ.1, hϱ.2]
  rw [angleAuxW_def]
  exact div_pos (mul_pos (mul_pos (sq_pos_of_pos (norm_pos_iff.2 hv))
    (sq_pos_of_pos (norm_pos_iff.2 hd))) (sub_pos.2 hc2)) hden

/-- Exact bounded-angle enforcement for `rawCorrectedDir` when `angleCosine v d < 1`: in the
correction branch `-ϱ * √(‖v‖² * ‖d‖²) < ⟪v, d⟫_ℝ`, `rawCorrectedDir ϱ v d` is nonzero, strictly
descent-oriented relative to `v`, and satisfies `⟪v, d̃⟫_ℝ / (‖v‖ * ‖d̃‖) = -ϱ`. -/
theorem inner_div_norm_rawCorrectedDir_eq_neg {n : ℕ} {ϱ : ℝ} (hϱ : ϱ ∈ Set.Ioo (0 : ℝ) 1)
    {v d : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0) (hd : d ≠ 0)
    (hbranch : -ϱ * Real.sqrt (‖v‖ ^ 2 * ‖d‖ ^ 2) < ⟪v, d⟫_ℝ)
    (hc : angleCosine v d < 1) :
    rawCorrectedDir ϱ v d ≠ 0 ∧
      ⟪v, rawCorrectedDir ϱ v d⟫_ℝ < 0 ∧
      ⟪v, rawCorrectedDir ϱ v d⟫_ℝ / (‖v‖ * ‖rawCorrectedDir ϱ v d‖) = -ϱ := by
  have hw_pos : 0 < angleAuxW ϱ v d := angleAuxW_pos_of_lt_one hϱ hv hd hbranch hc
  have hsq := norm_rawCorrectedDir_sq hϱ hv hd
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hnorm_prod : ‖v‖ * ‖rawCorrectedDir ϱ v d‖ = Real.sqrt (angleAuxW ϱ v d) := by
    have h1 : (‖v‖ * ‖rawCorrectedDir ϱ v d‖) ^ 2 = angleAuxW ϱ v d := by
      rw [mul_pow, hsq, mul_div_cancel₀ _ (pow_ne_zero 2 hv_pos.ne')]
    rw [← Real.sqrt_sq (mul_nonneg hv_pos.le (norm_nonneg _)), h1]
  have hsqrt_pos : 0 < Real.sqrt (angleAuxW ϱ v d) := Real.sqrt_pos.2 hw_pos
  have hd_ne : rawCorrectedDir ϱ v d ≠ 0 := by
    intro h0
    rw [h0, norm_zero, mul_zero] at hnorm_prod
    linarith
  have hinner := inner_rawCorrectedDir ϱ hv d
  refine ⟨hd_ne, ?_, ?_⟩
  · rw [hinner]
    nlinarith [hϱ.1, hsqrt_pos]
  · rw [hinner, hnorm_prod, mul_div_cancel_right₀ _ hsqrt_pos.ne']

/-- Unified bounded-angle theorem for `safeguardedMatCSGDir` under `angleCosine v d < 1`. -/
theorem bounded_angle_safeguardedMatCSGDir {n : ℕ} {ϱ : ℝ} (hϱ : ϱ ∈ Set.Ioo (0 : ℝ) 1)
    {v d : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0) (hd : d ≠ 0)
    (hc : angleCosine v d < 1) :
    safeguardedMatCSGDir ϱ v d ≠ 0 ∧
      ⟪v, safeguardedMatCSGDir ϱ v d⟫_ℝ ≤ -ϱ * ‖v‖ * ‖safeguardedMatCSGDir ϱ v d‖ := by
  rw [safeguardedMatCSGDir_def]
  split_ifs with hle
  · refine ⟨hd, ?_⟩
    rw [sqrt_norm_sq_mul_norm_sq, ← mul_assoc] at hle
    exact hle
  · push Not at hle
    obtain ⟨hne, _, hrat⟩ := inner_div_norm_rawCorrectedDir_eq_neg hϱ hv hd hle hc
    have hprod : 0 < ‖v‖ * ‖rawCorrectedDir ϱ v d‖ :=
      mul_pos (norm_pos_iff.2 hv) (norm_pos_iff.2 hne)
    refine ⟨hne, ?_⟩
    have heq := (div_eq_iff hprod.ne').1 hrat
    linarith

/-- Positive-collinearity collapse of `rawCorrectedDir`: when `v ≠ 0`, `0 < α`, `d = α • v`, and
`ϱ ∈ (0, 1)`, the correction branch is entered with `angleCosine v d = 1`, `angleAuxW ϱ v d = 0`,
`angleStepWeight ϱ v d = α`, and `rawCorrectedDir ϱ v d = 0`. -/
theorem rawCorrectedDir_eq_zero_of_pos_smul {n : ℕ} {ϱ α : ℝ} (hϱ : ϱ ∈ Set.Ioo (0 : ℝ) 1)
    (hα : 0 < α) {v d : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0) (hd : d = α • v) :
    -ϱ * Real.sqrt (‖v‖ ^ 2 * ‖d‖ ^ 2) < ⟪v, d⟫_ℝ ∧
      angleCosine v d = 1 ∧
      angleAuxW ϱ v d = 0 ∧
      angleStepWeight ϱ v d = α ∧
      rawCorrectedDir ϱ v d = 0 := by
  subst hd
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hv2_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos hv_pos
  have hnorm : ‖α • v‖ = α * ‖v‖ := by rw [norm_smul, Real.norm_of_nonneg hα.le]
  have hinner : ⟪v, α • v⟫_ℝ = α * ‖v‖ ^ 2 := by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hbranch : -ϱ * Real.sqrt (‖v‖ ^ 2 * ‖α • v‖ ^ 2) < ⟪v, α • v⟫_ℝ := by
    rw [sqrt_norm_sq_mul_norm_sq, hnorm, hinner]
    have hprod_pos : 0 < ϱ * (‖v‖ * (α * ‖v‖)) :=
      mul_pos hϱ.1 (mul_pos hv_pos (mul_pos hα hv_pos))
    have hpos : 0 < α * ‖v‖ ^ 2 := mul_pos hα hv2_pos
    linarith
  have hcos : angleCosine v (α • v) = 1 := by
    rw [angleCosine_eq_inner_div_mul_norm, hinner, hnorm,
      show ‖v‖ * (α * ‖v‖) = α * ‖v‖ ^ 2 by ring, div_self (mul_pos hα hv2_pos).ne']
  have hw : angleAuxW ϱ v (α • v) = 0 := by
    rw [angleAuxW_def, hcos]; ring
  have hstep : angleStepWeight ϱ v (α • v) = α := by
    rw [angleStepWeight_def, hinner, hw, Real.sqrt_zero, mul_zero, add_zero,
      mul_div_cancel_right₀ _ hv2_pos.ne']
  have hraw : rawCorrectedDir ϱ v (α • v) = 0 := by
    rw [rawCorrectedDir_def, hstep, sub_self]
  exact ⟨hbranch, hcos, hw, hstep, hraw⟩

/-- Along any positive scalar multiple `d = α • v` (`v ≠ 0`, `0 < α`), `safeguardedMatCSGDir ϱ v d`
vanishes and fails to produce a negative directional inner product with `v`. -/
theorem safeguardedMatCSGDir_eq_zero_of_pos_smul {n : ℕ} {ϱ α : ℝ} (hϱ : ϱ ∈ Set.Ioo (0 : ℝ) 1)
    (hα : 0 < α) {v d : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0) (hd : d = α • v) :
    safeguardedMatCSGDir ϱ v d = 0 ∧ ⟪v, safeguardedMatCSGDir ϱ v d⟫_ℝ = 0 := by
  obtain ⟨hbranch, _, _, _, hraw⟩ := rawCorrectedDir_eq_zero_of_pos_smul hϱ hα hv hd
  have hsafe : safeguardedMatCSGDir ϱ v d = 0 := by
    rw [safeguardedMatCSGDir_def]
    split_ifs with hle
    · linarith
    · exact hraw
  exact ⟨hsafe, by simp [hsafe]⟩

/-- Unconditional bounded-angle guarantee for `fallbackMatCSGDir`: for all nonzero `v, d` and
`ϱ ∈ (0, 1)`, `fallbackMatCSGDir ϱ v d` is nonzero and satisfies
`⟪v, fallbackMatCSGDir ϱ v d⟫_ℝ ≤ -ϱ * ‖v‖ * ‖fallbackMatCSGDir ϱ v d‖`. -/
theorem bounded_angle_fallbackMatCSGDir {n : ℕ} {ϱ : ℝ} (hϱ : ϱ ∈ Set.Ioo (0 : ℝ) 1)
    {v d : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0) (hd : d ≠ 0) :
    fallbackMatCSGDir ϱ v d ≠ 0 ∧
      ⟪v, fallbackMatCSGDir ϱ v d⟫_ℝ ≤ -ϱ * ‖v‖ * ‖fallbackMatCSGDir ϱ v d‖ := by
  rw [fallbackMatCSGDir_def]
  split_ifs with hle hc1
  · refine ⟨hd, ?_⟩
    rw [sqrt_norm_sq_mul_norm_sq, ← mul_assoc] at hle
    exact hle
  · refine ⟨neg_ne_zero.2 hv, ?_⟩
    rw [inner_neg_right, real_inner_self_eq_norm_sq, norm_neg]
    have hv2_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hv)
    nlinarith [hϱ.2, hv2_pos]
  · push Not at hle
    have hc_lt : angleCosine v d < 1 :=
      lt_of_le_of_ne (angleCosine_mem_Icc hv hd).2 hc1
    obtain ⟨hne, _, hrat⟩ := inner_div_norm_rawCorrectedDir_eq_neg hϱ hv hd hle hc_lt
    have hprod : 0 < ‖v‖ * ‖rawCorrectedDir ϱ v d‖ :=
      mul_pos (norm_pos_iff.2 hv) (norm_pos_iff.2 hne)
    refine ⟨hne, ?_⟩
    have heq := (div_eq_iff hprod.ne').1 hrat
    linarith

end MatCSGAndAngle

/-! ### Directional Model Error, Armijo Admissibility, Normalization, and Scaling -/

section ArmijoAndScaling

/-- Directional model-error consistency predicate between the Clarke directional derivative
`(clarkeDirDeriv f x d).toReal` and the linear model `⟪v, d⟫_ℝ`. -/
def IsDirModelConsistent {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x v d : EuclideanSpace ℝ (Fin n)) (ϱ θ ξ : ℝ) : Prop :=
  0 ≤ ξ ∧ |(VariationalAnalysis.clarkeDirDeriv f x d).toReal - ⟪v, d⟫_ℝ| ≤ ξ * ‖d‖ ∧
    ξ ≤ θ * ϱ * ‖v‖

/-- Definitional unfolding of `IsDirModelConsistent`. -/
theorem isDirModelConsistent_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x v d : EuclideanSpace ℝ (Fin n)) (ϱ θ ξ : ℝ) :
    IsDirModelConsistent f x v d ϱ θ ξ =
      (0 ≤ ξ ∧ |(VariationalAnalysis.clarkeDirDeriv f x d).toReal - ⟪v, d⟫_ℝ| ≤ ξ * ‖d‖ ∧
        ξ ≤ θ * ϱ * ‖v‖) := rfl

/-- Logical characterization of `IsDirModelConsistent`. -/
@[simp, grind =] theorem isDirModelConsistent_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x v d : EuclideanSpace ℝ (Fin n)} {ϱ θ ξ : ℝ} :
    IsDirModelConsistent f x v d ϱ θ ξ ↔
      0 ≤ ξ ∧ |(VariationalAnalysis.clarkeDirDeriv f x d).toReal - ⟪v, d⟫_ℝ| ≤ ξ * ‖d‖ ∧
        ξ ≤ θ * ϱ * ‖v‖ := Iff.rfl

/-- Relative directional error bound: under `0 ≤ θ`, `ξ ≤ θ * ϱ * ‖v‖`, and the bounded-angle
condition `⟪v, d⟫_ℝ ≤ -ϱ * ‖v‖ * ‖d‖`, one has `ξ * ‖d‖ ≤ θ * |⟪v, d⟫_ℝ|`. -/
theorem mul_norm_le_theta_abs_inner_of_bounded_angle {n : ℕ}
    {v d : EuclideanSpace ℝ (Fin n)} {ϱ θ ξ : ℝ}
    (hθ : 0 ≤ θ) (hξ : ξ ≤ θ * ϱ * ‖v‖) (hangle : ⟪v, d⟫_ℝ ≤ -ϱ * ‖v‖ * ‖d‖) :
    ξ * ‖d‖ ≤ θ * |⟪v, d⟫_ℝ| := by
  have habs : ϱ * ‖v‖ * ‖d‖ ≤ |⟪v, d⟫_ℝ| :=
    (by linarith : ϱ * ‖v‖ * ‖d‖ ≤ -⟪v, d⟫_ℝ).trans (neg_le_abs _)
  calc ξ * ‖d‖
      ≤ (θ * ϱ * ‖v‖) * ‖d‖ := mul_le_mul_of_nonneg_right hξ (norm_nonneg d)
    _ = θ * (ϱ * ‖v‖ * ‖d‖) := by ring
    _ ≤ θ * |⟪v, d⟫_ℝ| := mul_le_mul_of_nonneg_left habs hθ

/-- Uniform interval Armijo decrease: for locally Lipschitz `f`, nonzero `v, d` satisfying
`⟪v, d⟫_ℝ ≤ -ϱ * ‖v‖ * ‖d‖` with `ϱ, θ ∈ (0, 1)`, `IsDirModelConsistent f x v d ϱ θ ξ`, and
`μ₁ ∈ (0, 1 - θ)`, there exists `tBar > 0` such that `f (x + t • d) ≤ f x + μ₁ * t * ⟪v, d⟫_ℝ`
for every `t ∈ (0, tBar]`. -/
theorem exists_Ioc_armijo_step_of_bounded_angle {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : LocallyLipschitz f) {x v d : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0) (hd : d ≠ 0)
    {ϱ θ ξ μ₁ : ℝ} (hϱ : ϱ ∈ Set.Ioo (0 : ℝ) 1) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (herr : IsDirModelConsistent f x v d ϱ θ ξ)
    (hangle : ⟪v, d⟫_ℝ ≤ -ϱ * ‖v‖ * ‖d‖)
    (hμ₁ : μ₁ ∈ Set.Ioo (0 : ℝ) (1 - θ)) :
    ∃ tBar > 0, ∀ t ∈ Set.Ioc 0 tBar, f (x + t • d) ≤ f x + μ₁ * t * ⟪v, d⟫_ℝ := by
  have hvd_neg : ⟪v, d⟫_ℝ < 0 := by
    have hpos : 0 < ϱ * ‖v‖ * ‖d‖ :=
      mul_pos (mul_pos hϱ.1 (norm_pos_iff.2 hv)) (norm_pos_iff.2 hd)
    linarith
  have hξd : ξ * ‖d‖ ≤ -θ * ⟪v, d⟫_ℝ := by
    have h1 : ξ * ‖d‖ ≤ (θ * ϱ * ‖v‖) * ‖d‖ :=
      mul_le_mul_of_nonneg_right herr.2.2 (norm_nonneg d)
    have h2 : θ * (ϱ * ‖v‖ * ‖d‖) ≤ θ * (-⟪v, d⟫_ℝ) :=
      mul_le_mul_of_nonneg_left (by linarith) hθ.1.le
    linarith
  have hdir_le : (VariationalAnalysis.clarkeDirDeriv f x d).toReal ≤ (1 - θ) * ⟪v, d⟫_ℝ := by
    have herr_ub : (VariationalAnalysis.clarkeDirDeriv f x d).toReal - ⟪v, d⟫_ℝ ≤ ξ * ‖d‖ :=
      (abs_le.1 herr.2.1).2
    linarith
  have hdir_lt : (VariationalAnalysis.clarkeDirDeriv f x d).toReal < μ₁ * ⟪v, d⟫_ℝ :=
    hdir_le.trans_lt (mul_lt_mul_of_neg_right hμ₁.2 hvd_neg)
  obtain ⟨K, hK⟩ := VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 hf x
  have hlim_lt : VariationalAnalysis.clarkeDirDeriv f x d < ((μ₁ * ⟪v, d⟫_ℝ : ℝ) : EReal) := by
    rw [← hK.coe_toReal_clarkeDirDeriv d, EReal.coe_lt_coe_iff]
    exact hdir_lt
  have hev_prod := Filter.eventually_lt_of_limsup_lt (VariationalAnalysis.clarkeDirDeriv_def f x d
    ▸ hlim_lt)
  have hslice : Tendsto (fun t : ℝ ↦ (x, t)) (𝓝[>] (0 : ℝ)) (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) :=
    tendsto_const_nhds.prodMk tendsto_id
  have hev_t : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), (f (x + t • d) - f x) / t < μ₁ * ⟪v, d⟫_ℝ :=
    (hslice.eventually hev_prod).mono fun t ht ↦ EReal.coe_lt_coe_iff.1 ht
  obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev_t
  refine ⟨r / 2, half_pos hr_pos, fun t ht ↦ ?_⟩
  have ht_mem : t ∈ Metric.ball (0 : ℝ) r ∩ Set.Ioi (0 : ℝ) := by
    refine ⟨?_, ht.1⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]
    exact ht.2.trans_lt (half_lt_self hr_pos)
  have hquot : (f (x + t • d) - f x) / t < μ₁ * ⟪v, d⟫_ℝ := hball ht_mem
  have hstep := (div_lt_iff₀ ht.1).1 hquot
  linarith

/-- Existence of a positive Armijo step `t > 0` for any bounded-angle direction satisfying
`IsDirModelConsistent`. -/
theorem exists_armijo_step_of_bounded_angle {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : LocallyLipschitz f) {x v d : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0) (hd : d ≠ 0)
    {ϱ θ ξ μ₁ : ℝ} (hϱ : ϱ ∈ Set.Ioo (0 : ℝ) 1) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (herr : IsDirModelConsistent f x v d ϱ θ ξ)
    (hangle : ⟪v, d⟫_ℝ ≤ -ϱ * ‖v‖ * ‖d‖)
    (hμ₁ : μ₁ ∈ Set.Ioo (0 : ℝ) (1 - θ)) :
    ∃ t > 0, f (x + t • d) ≤ f x + μ₁ * t * ⟪v, d⟫_ℝ := by
  obtain ⟨tBar, htBar, hIoc⟩ :=
    exists_Ioc_armijo_step_of_bounded_angle hf hv hd hϱ hθ herr hangle hμ₁
  exact ⟨tBar, htBar, hIoc tBar ⟨htBar, le_rfl⟩⟩

/-- Armijo admissibility for `safeguardedMatCSGDir ϱ v d` under `angleCosine v d < 1`. -/
theorem exists_armijo_step_safeguardedMatCSGDir {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : LocallyLipschitz f) {x v d : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0) (hd : d ≠ 0)
    {ϱ θ ξ μ₁ : ℝ} (hϱ : ϱ ∈ Set.Ioo (0 : ℝ) 1) (hc : angleCosine v d < 1)
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (herr : IsDirModelConsistent f x v (safeguardedMatCSGDir ϱ v d) ϱ θ ξ)
    (hμ₁ : μ₁ ∈ Set.Ioo (0 : ℝ) (1 - θ)) :
    ∃ t > 0, f (x + t • safeguardedMatCSGDir ϱ v d) ≤
      f x + μ₁ * t * ⟪v, safeguardedMatCSGDir ϱ v d⟫_ℝ := by
  obtain ⟨hd_ne, hangle⟩ := bounded_angle_safeguardedMatCSGDir hϱ hv hd hc
  exact exists_armijo_step_of_bounded_angle hf hv hd_ne hϱ hθ herr hangle hμ₁

/-- Unconditional Armijo admissibility for `fallbackMatCSGDir ϱ v d` for all nonzero `v, d`. -/
theorem exists_armijo_step_fallbackMatCSGDir {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : LocallyLipschitz f) {x v d : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0) (hd : d ≠ 0)
    {ϱ θ ξ μ₁ : ℝ} (hϱ : ϱ ∈ Set.Ioo (0 : ℝ) 1) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (herr : IsDirModelConsistent f x v (fallbackMatCSGDir ϱ v d) ϱ θ ξ)
    (hμ₁ : μ₁ ∈ Set.Ioo (0 : ℝ) (1 - θ)) :
    ∃ t > 0, f (x + t • fallbackMatCSGDir ϱ v d) ≤
      f x + μ₁ * t * ⟪v, fallbackMatCSGDir ϱ v d⟫_ℝ := by
  obtain ⟨hd_ne, hangle⟩ := bounded_angle_fallbackMatCSGDir hϱ hv hd
  exact exists_armijo_step_of_bounded_angle hf hv hd_ne hϱ hθ herr hangle hμ₁

/-- Unit normalization `‖d‖⁻¹ • d` of a search direction `d`. -/
noncomputable def normalizeDir {n : ℕ} (d : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  ‖d‖⁻¹ • d

/-- Definitional unfolding of `normalizeDir`. -/
theorem normalizeDir_def {n : ℕ} (d : EuclideanSpace ℝ (Fin n)) :
    normalizeDir d = ‖d‖⁻¹ • d := rfl

/-- For any nonzero vector `d`, `‖normalizeDir d‖ = 1`. -/
theorem norm_normalizeDir {n : ℕ} {d : EuclideanSpace ℝ (Fin n)} (hd : d ≠ 0) :
    ‖normalizeDir d‖ = 1 := by
  rw [normalizeDir_def, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.2 (norm_pos_iff.2 hd)), inv_mul_cancel₀ (norm_ne_zero_iff.2 hd)]

/-- Normalization preserves the bounded-angle descent inequality: if `d ≠ 0` and
`⟪v, d⟫_ℝ ≤ -ϱ * ‖v‖ * ‖d‖`, then `⟪v, normalizeDir d⟫_ℝ ≤ -ϱ * ‖v‖`. -/
theorem inner_normalizeDir_le {n : ℕ} {v d : EuclideanSpace ℝ (Fin n)} {ϱ : ℝ}
    (hd : d ≠ 0) (hangle : ⟪v, d⟫_ℝ ≤ -ϱ * ‖v‖ * ‖d‖) :
    ⟪v, normalizeDir d⟫_ℝ ≤ -ϱ * ‖v‖ := by
  have hd_pos : 0 < ‖d‖ := norm_pos_iff.2 hd
  rw [normalizeDir_def, real_inner_smul_right]
  have hmul := mul_le_mul_of_nonneg_left hangle (inv_pos.2 hd_pos).le
  have hcancel : ‖d‖⁻¹ * (-ϱ * ‖v‖ * ‖d‖) = -ϱ * ‖v‖ := by
    rw [mul_comm, mul_assoc, mul_inv_cancel₀ hd_pos.ne', mul_one]
  linarith

/-- Positive scalar scaling leaves `angleCosine` invariant: for `0 < α`,
`angleCosine v (α • d) = angleCosine v d`. -/
theorem angleCosine_smul_right_of_pos {n : ℕ} (v d : EuclideanSpace ℝ (Fin n)) {α : ℝ}
    (hα : 0 < α) : angleCosine v (α • d) = angleCosine v d := by
  rw [angleCosine_eq_inner_div_mul_norm, angleCosine_eq_inner_div_mul_norm,
    real_inner_smul_right, norm_smul, Real.norm_of_nonneg hα.le,
    show ‖v‖ * (α * ‖d‖) = α * (‖v‖ * ‖d‖) by ring, mul_div_mul_left _ _ hα.ne']

/-- Lower bound on accepted step displacement under positive direction scaling: if `0 < αMin ≤ αk`,
`0 < tLow ≤ tk`, and `d ≠ 0`, then `αMin * tLow ≤ tk * ‖αk • normalizeDir d‖`. -/
theorem mul_norm_scaled_ge {n : ℕ} {αMin αk tLow tk : ℝ} {d : EuclideanSpace ℝ (Fin n)}
    (hαMin : 0 < αMin) (hα : αMin ≤ αk) (htLow : 0 < tLow) (ht : tLow ≤ tk) (hd : d ≠ 0) :
    αMin * tLow ≤ tk * ‖αk • normalizeDir d‖ := by
  have hαk_pos : 0 < αk := hαMin.trans_le hα
  rw [norm_smul, Real.norm_of_nonneg hαk_pos.le, norm_normalizeDir hd, mul_one, mul_comm tk αk]
  exact mul_le_mul hα ht htLow.le hαk_pos.le

/-- Intended-domain nonsmooth witness for `IsDirModelConsistent`: for every `n` with `[NeZero n]`,
there exist a globally Lipschitz nonsmooth function `f` (whose Clarke subdifferential at `0` is
nontrivial), nonzero `v, d`, and parameters `ϱ, θ ∈ (0, 1)` and `ξ > 0` jointly satisfying
`IsDirModelConsistent f 0 v d ϱ θ ξ` and `⟪v, d⟫_ℝ ≤ -ϱ * ‖v‖ * ‖d‖`. -/
theorem exists_nontrivial_isDirModelConsistent (n : ℕ) [NeZero n] :
    ∃ (f : EuclideanSpace ℝ (Fin n) → ℝ) (v d : EuclideanSpace ℝ (Fin n)) (ϱ θ ξ : ℝ),
      LocallyLipschitz f ∧ (VariationalAnalysis.clarkeSubdiff f 0).Nontrivial ∧
      v ≠ 0 ∧ d ≠ 0 ∧ ϱ ∈ Set.Ioo (0 : ℝ) 1 ∧ θ ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < ξ ∧
      IsDirModelConsistent f 0 v d ϱ θ ξ ∧ ⟪v, d⟫_ℝ ≤ -ϱ * ‖v‖ * ‖d‖ := by
  let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pi.single (0 : Fin n) (1 : ℝ))
  have hv_norm : ‖v‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      Finset.sum_eq_single (0 : Fin n)]
    · simp [v]
    · intro j _ hj; simp [v, Pi.single_eq_of_ne hj]
    · intro h; exact False.elim (h (Finset.mem_univ 0))
  have hv : v ≠ 0 := norm_ne_zero_iff.1 (hv_norm.symm ▸ one_ne_zero)
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := InnerProductSpace.toDual ℝ _ v
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ (1 / 8 : ℝ) * ‖z‖
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ L z + g z
  have hg_lip : LipschitzWith 1 g := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
    have hdiff : |‖x‖ - ‖y‖| ≤ ‖x - y‖ := abs_norm_sub_norm_le x y
    linarith [abs_nonneg (‖x‖ - ‖y‖),
      show |g x - g y| = (1 / 8 : ℝ) * |‖x‖ - ‖y‖| by
        dsimp [g]; rw [← mul_sub, abs_mul, abs_of_pos (by norm_num)]]
  have hf_lip : LocallyLipschitz f := (L.lipschitzWith.add hg_lip).locallyLipschitz
  have hg_dir : ∀ w : EuclideanSpace ℝ (Fin n),
      VariationalAnalysis.clarkeDirDeriv g 0 w = (((1 / 8 : ℝ) * ‖w‖ : ℝ) : EReal) := fun w ↦ by
    change VariationalAnalysis.clarkeDirDeriv ((1 / 8 : ℝ) • fun z ↦ ‖z‖) 0 w = _
    rw [VariationalAnalysis.clarkeDirDeriv_smul_left_of_pos (by norm_num : (0 : ℝ) < 1 / 8) 0 w,
      VariationalAnalysis.clarkeDirDeriv_norm_zero, ← EReal.coe_mul]
  have hf_dir : ∀ w : EuclideanSpace ℝ (Fin n),
      VariationalAnalysis.clarkeDirDeriv f 0 w = ((L w + (1 / 8 : ℝ) * ‖w‖ : ℝ) : EReal) := by
    intro w
    have hle₁ : VariationalAnalysis.clarkeDirDeriv f 0 w ≤
        ((L w + (1 / 8 : ℝ) * ‖w‖ : ℝ) : EReal) := by
      have hsum := VariationalAnalysis.clarkeDirDeriv_add_le (f := ⇑L) (g := g) (x := 0)
        (.inr (VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.1
          hg_lip.locallyLipschitz 0)) w
      rw [L.hasStrictFDerivAt.clarkeDirDeriv_eq w, hg_dir w, ← EReal.coe_add] at hsum
      exact hsum
    have hle₂ : (((1 / 8 : ℝ) * ‖w‖ : ℝ) : EReal) ≤
        VariationalAnalysis.clarkeDirDeriv f 0 w + ((-L) w : EReal) := by
      rw [← hg_dir w]
      have hsum := VariationalAnalysis.clarkeDirDeriv_add_le (f := f) (g := ⇑(-L))
        (.inl (VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 hf_lip 0)) w
      have hfg : (f + ⇑(-L)) = g := by ext z; simp [f]
      rw [hfg, (-L).hasStrictFDerivAt.clarkeDirDeriv_eq w] at hsum
      exact hsum
    refine le_antisymm hle₁ ?_
    have hadd := add_le_add_left hle₂ (L w : EReal)
    rw [← EReal.coe_add, add_assoc, neg_apply, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero,
      add_zero, add_comm ((1 / 8 : ℝ) * ‖w‖) (L w)] at hadd
    exact hadd
  have hnt : (VariationalAnalysis.clarkeSubdiff f 0).Nontrivial := by
    have : Nontrivial (EuclideanSpace ℝ (Fin n)) := ⟨⟨0, v, hv.symm⟩⟩
    obtain ⟨ξ₁, hξ₁, ξ₂, hξ₂, hne⟩ := VariationalAnalysis.nontrivial_clarkeSubdiff_norm_zero
      (E := EuclideanSpace ℝ (Fin n))
    refine ⟨L + (1 / 8 : ℝ) • ξ₁, fun w ↦ ?_, L + (1 / 8 : ℝ) • ξ₂, fun w ↦ ?_, fun heq ↦ hne ?_⟩
    · rw [hf_dir, add_apply, smul_apply, smul_eq_mul, EReal.coe_le_coe_iff]
      have hw := EReal.coe_le_coe_iff.1 (VariationalAnalysis.clarkeDirDeriv_norm_zero w ▸ hξ₁ w)
      linarith
    · rw [hf_dir, add_apply, smul_apply, smul_eq_mul, EReal.coe_le_coe_iff]
      have hw := EReal.coe_le_coe_iff.1 (VariationalAnalysis.clarkeDirDeriv_norm_zero w ▸ hξ₂ w)
      linarith
    · have hsub : (1 / 8 : ℝ) • ξ₁ = (1 / 8 : ℝ) • ξ₂ := add_left_cancel heq
      exact smul_right_injective _ (by norm_num : (1 / 8 : ℝ) ≠ 0) hsub
  refine ⟨f, v, -v, 1 / 2, 1 / 2, 1 / 8, hf_lip, hnt, hv, neg_ne_zero.2 hv,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, ?_, ?_⟩
  · refine ⟨by norm_num, ?_, ?_⟩
    · rw [hf_dir (-v), EReal.toReal_coe]
      have hLv : L (-v) = ⟪v, -v⟫_ℝ := rfl
      rw [hLv, inner_neg_right, real_inner_self_eq_norm_sq, norm_neg, hv_norm]; norm_num
    · rw [hv_norm]; norm_num
  · rw [inner_neg_right, real_inner_self_eq_norm_sq, norm_neg, hv_norm]; norm_num

end ArmijoAndScaling

/-! ### Benchmarking Relative Objective Reduction and Bounded Diagonal Scaling -/

section BenchmarkAndDiagScaling

/-- Relative objective reduction ratio `(fs - fOpt) / (f₀ - fOpt)` used to benchmark solver
progress from initial value `f₀` toward reference value `fOpt`. -/
noncomputable def relObjReduction (fs f₀ fOpt : ℝ) : ℝ := (fs - fOpt) / (f₀ - fOpt)
/-- Definitional unfolding of `relObjReduction`. -/
theorem relObjReduction_def (fs f₀ fOpt : ℝ) :
    relObjReduction fs f₀ fOpt = (fs - fOpt) / (f₀ - fOpt) := rfl

/-- At the initial value `fs = f₀` with `fOpt < f₀`, `relObjReduction f₀ f₀ fOpt = 1`. -/
theorem relObjReduction_self_init {f₀ fOpt : ℝ} (h : fOpt < f₀) :
    relObjReduction f₀ f₀ fOpt = 1 := div_self (sub_ne_zero.2 h.ne')

/-- At `fs = fOpt`, `relObjReduction fOpt f₀ fOpt = 0`. -/
@[simp, grind =] theorem relObjReduction_opt (f₀ fOpt : ℝ) :
    relObjReduction fOpt f₀ fOpt = 0 := by simp [relObjReduction]

/-- Stopping-criterion equivalence: when `fOpt < f₀`, `relObjReduction fs f₀ fOpt ≤ ε` holds if and
only if `fs - fOpt ≤ ε * (f₀ - fOpt)`. -/
theorem relObjReduction_le_iff {fs f₀ fOpt ε : ℝ} (h : fOpt < f₀) :
    relObjReduction fs f₀ fOpt ≤ ε ↔ fs - fOpt ≤ ε * (f₀ - fOpt) := div_le_iff₀ (sub_pos.2 h)

/-- Scalar clipping operator `min sMax (max sMin s)` onto `[sMin, sMax]`. -/
def clipScale (sMin sMax s : ℝ) : ℝ := min sMax (max sMin s)
/-- Definitional unfolding of `clipScale`. -/
@[simp, grind =] theorem clipScale_apply (sMin sMax s : ℝ) :
    clipScale sMin sMax s = min sMax (max sMin s) := rfl

/-- Diagonal scaling matrix `Matrix.diagonal sVec` associated with `sVec : Fin n → ℝ`. -/
def diagScaleMatrix {n : ℕ} (sVec : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun j ↦ sVec j
/-- Definitional unfolding of `diagScaleMatrix`. -/
theorem diagScaleMatrix_def {n : ℕ} (sVec : Fin n → ℝ) :
    diagScaleMatrix sVec = Matrix.diagonal fun j ↦ sVec j := rfl

/-- Clipped positive diagonal scaling matrix replacing nonpositive entries of `rawScale` by `1` and
clipping each coordinate onto `[sMin, sMax]`. -/
noncomputable def clippedDiagScaleMatrix {n : ℕ} (sMin sMax : ℝ) (rawScale : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  diagScaleMatrix fun j ↦ clipScale sMin sMax (if rawScale j ≤ 0 then 1 else rawScale j)
/-- Definitional unfolding of `clippedDiagScaleMatrix`. -/
theorem clippedDiagScaleMatrix_def {n : ℕ} (sMin sMax : ℝ) (rawScale : Fin n → ℝ) :
    clippedDiagScaleMatrix sMin sMax rawScale =
      diagScaleMatrix fun j ↦ clipScale sMin sMax (if rawScale j ≤ 0 then 1 else rawScale j) := rfl

/-- Coordinatewise action of `Matrix.toEuclideanLin (diagScaleMatrix sVec)`. -/
@[simp, grind =] theorem toEuclideanLin_diagScaleMatrix_apply {n : ℕ} (sVec : Fin n → ℝ)
    (d : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    (Matrix.toEuclideanLin (diagScaleMatrix sVec) d) j = sVec j * d j := by
  simp [diagScaleMatrix_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]

/-- When `sMin ≤ sMax`, `clipScale sMin sMax s` lies in `[sMin, sMax]`. -/
theorem clipScale_mem_Icc {sMin sMax : ℝ} (hle : sMin ≤ sMax) (s : ℝ) :
    clipScale sMin sMax s ∈ Set.Icc sMin sMax :=
  ⟨le_min hle (le_max_left sMin s), min_le_left sMax _⟩

/-- Uniform lower operator bound `sMin * ‖d‖ ≤ ‖S d‖` for `clippedDiagScaleMatrix` when
`0 < sMin ≤ sMax`. -/
theorem norm_clippedDiagScaleMatrix_ge {n : ℕ} {sMin sMax : ℝ}
    (hsMin : 0 < sMin) (hle : sMin ≤ sMax) (rawScale : Fin n → ℝ)
    (d : EuclideanSpace ℝ (Fin n)) :
    sMin * ‖d‖ ≤ ‖Matrix.toEuclideanLin (clippedDiagScaleMatrix sMin sMax rawScale) d‖ := by
  have hsq : (sMin * ‖d‖) ^ 2 ≤
      ‖Matrix.toEuclideanLin (clippedDiagScaleMatrix sMin sMax rawScale) d‖ ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [clippedDiagScaleMatrix_def, toEuclideanLin_diagScaleMatrix_apply,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, mul_pow]
    have hmem := clipScale_mem_Icc hle (if rawScale j ≤ 0 then 1 else rawScale j)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hsMin.le hmem.1 2) (sq_nonneg _)
  exact (abs_le_of_sq_le_sq' hsq (norm_nonneg _)).2

/-- Uniform upper operator bound `‖S d‖ ≤ sMax * ‖d‖` for `clippedDiagScaleMatrix` when
`0 < sMin ≤ sMax`. -/
theorem norm_clippedDiagScaleMatrix_le {n : ℕ} {sMin sMax : ℝ}
    (hsMin : 0 < sMin) (hle : sMin ≤ sMax) (rawScale : Fin n → ℝ)
    (d : EuclideanSpace ℝ (Fin n)) :
    ‖Matrix.toEuclideanLin (clippedDiagScaleMatrix sMin sMax rawScale) d‖ ≤ sMax * ‖d‖ := by
  have hsMax : 0 ≤ sMax := (hsMin.trans_le hle).le
  have hsq : ‖Matrix.toEuclideanLin (clippedDiagScaleMatrix sMin sMax rawScale) d‖ ^ 2 ≤
      (sMax * ‖d‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [clippedDiagScaleMatrix_def, toEuclideanLin_diagScaleMatrix_apply,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, mul_pow]
    have hmem := clipScale_mem_Icc hle (if rawScale j ≤ 0 then 1 else rawScale j)
    have hpos : 0 ≤ clipScale sMin sMax (if rawScale j ≤ 0 then 1 else rawScale j) :=
      hsMin.le.trans hmem.1
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hpos hmem.2 2) (sq_nonneg _)
  exact (abs_le_of_sq_le_sq' hsq (mul_nonneg hsMax (norm_nonneg d))).2

/-- Uniform nonsingularity: when `0 < sMin ≤ sMax`, `clippedDiagScaleMatrix sMin sMax rawScale` is
an invertible matrix (`IsUnit`). -/
theorem isUnit_clippedDiagScaleMatrix {n : ℕ} {sMin sMax : ℝ}
    (hsMin : 0 < sMin) (hle : sMin ≤ sMax) (rawScale : Fin n → ℝ) :
    IsUnit (clippedDiagScaleMatrix sMin sMax rawScale) := by
  let sVec : Fin n → ℝ := fun j ↦ clipScale sMin sMax (if rawScale j ≤ 0 then 1 else rawScale j)
  have hs_ne : ∀ j : Fin n, sVec j ≠ 0 := fun j ↦
    (hsMin.trans_le (clipScale_mem_Icc hle _).1).ne'
  refine ⟨⟨clippedDiagScaleMatrix sMin sMax rawScale, Matrix.diagonal (fun j ↦ (sVec j)⁻¹),
    ?_, ?_⟩, rfl⟩
  · rw [clippedDiagScaleMatrix_def, diagScaleMatrix_def, Matrix.diagonal_mul_diagonal]
    have hmul : (fun i : Fin n ↦ sVec i * (sVec i)⁻¹) = fun _ ↦ 1 :=
      funext fun j ↦ mul_inv_cancel₀ (hs_ne j)
    rw [hmul, Matrix.diagonal_one]
  · rw [clippedDiagScaleMatrix_def, diagScaleMatrix_def, Matrix.diagonal_mul_diagonal]
    have hmul : (fun i : Fin n ↦ (sVec i)⁻¹ * sVec i) = fun _ ↦ 1 :=
      funext fun j ↦ inv_mul_cancel₀ (hs_ne j)
    rw [hmul, Matrix.diagonal_one]

/-- When `0 < sMin ≤ sMax`, `Matrix.toEuclideanLin (clippedDiagScaleMatrix sMin sMax rawScale) d`
is nonzero if and only if `d ≠ 0`. -/
theorem toEuclideanLin_clippedDiagScaleMatrix_ne_zero_iff {n : ℕ} {sMin sMax : ℝ}
    (hsMin : 0 < sMin) (hle : sMin ≤ sMax) (rawScale : Fin n → ℝ)
    (d : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanLin (clippedDiagScaleMatrix sMin sMax rawScale) d ≠ 0 ↔ d ≠ 0 := by
  refine ⟨fun h hd ↦ h (by simp [hd]), fun hd hzero ↦ ?_⟩
  have hge := norm_clippedDiagScaleMatrix_ge hsMin hle rawScale d
  rw [hzero, norm_zero] at hge
  have hpos : 0 < sMin * ‖d‖ := mul_pos hsMin (norm_pos_iff.2 hd)
  linarith

/-- Pre-correction diagonal scaling preserves the bounded-angle guarantee: when `0 < sMin ≤ sMax`,
`v ≠ 0`, `d ≠ 0`, and `ϱ ∈ (0, 1)`, applying `clippedDiagScaleMatrix` before `fallbackMatCSGDir`
and normalizing yields a unit direction satisfying `⟪v, d̂⟫_ℝ ≤ -ϱ * ‖v‖`. -/
theorem bounded_angle_fallback_clippedDiagScale {n : ℕ} {sMin sMax ϱ : ℝ}
    (hsMin : 0 < sMin) (hle : sMin ≤ sMax) (hϱ : ϱ ∈ Set.Ioo (0 : ℝ) 1)
    (rawScale : Fin n → ℝ) {v d : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0) (hd : d ≠ 0) :
    let dScaled := Matrix.toEuclideanLin (clippedDiagScaleMatrix sMin sMax rawScale) d
    fallbackMatCSGDir ϱ v dScaled ≠ 0 ∧
      ⟪v, normalizeDir (fallbackMatCSGDir ϱ v dScaled)⟫_ℝ ≤ -ϱ * ‖v‖ := by
  set dScaled := Matrix.toEuclideanLin (clippedDiagScaleMatrix sMin sMax rawScale) d
  have hdScaled : dScaled ≠ 0 :=
    (toEuclideanLin_clippedDiagScaleMatrix_ne_zero_iff hsMin hle rawScale d).2 hd
  obtain ⟨hfb_ne, hangle⟩ := bounded_angle_fallbackMatCSGDir hϱ hv hdScaled
  exact ⟨hfb_ne, inner_normalizeDir_le hfb_ne hangle⟩

/-- Standard middle/even-average median of a sorted real list, returning `1` on the empty list and
`(l[(l.length - 1) / 2] + l[l.length / 2]) / 2` on any nonempty list `l`. -/
noncomputable def sortedListMedian (l : List ℝ) : ℝ :=
  if hl : l = [] then 1
  else (l[(l.length - 1) / 2]'(by have := List.length_pos_iff.2 hl; omega) +
    l[l.length / 2]'(by have := List.length_pos_iff.2 hl; omega)) / 2
/-- Definitional unfolding of `sortedListMedian`. -/
theorem sortedListMedian_def (l : List ℝ) :
    sortedListMedian l =
      if hl : l = [] then 1
      else (l[(l.length - 1) / 2]'(by have := List.length_pos_iff.2 hl; omega) +
        l[l.length / 2]'(by have := List.length_pos_iff.2 hl; omega)) / 2 := rfl
/-- On the empty list, `sortedListMedian [] = 1`. -/
@[simp, grind =] theorem sortedListMedian_nil : sortedListMedian [] = 1 := rfl
/-- On a singleton list, `sortedListMedian [a] = a`. -/
@[simp, grind =] theorem sortedListMedian_singleton (a : ℝ) : sortedListMedian [a] = a := by
  simp [sortedListMedian]
/-- On a two-element list, `sortedListMedian [a, b] = (a + b) / 2`. -/
@[simp, grind =] theorem sortedListMedian_pair (a b : ℝ) :
    sortedListMedian [a, b] = (a + b) / 2 := by simp [sortedListMedian]

/-- On any list of odd length, `sortedListMedian l` equals the middle element `l[l.length / 2]`. -/
theorem sortedListMedian_of_odd_length {l : List ℝ} (hodd : l.length % 2 = 1) :
    sortedListMedian l = l[l.length / 2]'(by omega) := by
  rw [sortedListMedian_def]; split_ifs with hl
  · simp [hl] at hodd
  · have hidx : (l.length - 1) / 2 = l.length / 2 := by omega
    simp [hidx]

/-- Coordinatewise raw scaling factor computed from an archive of accepted best points ordered with
best point `x₁` at the head: returns `1` when fewer than two points are stored, and otherwise takes
the median of sorted absolute coordinate deviations `|x j - x₁ j|` over the remaining archive
points, replacing nonpositive values by `1`. -/
noncomputable def archiveRawScale {n : ℕ} (archive : List (EuclideanSpace ℝ (Fin n)))
    (j : Fin n) : ℝ :=
  match archive with
  | [] => 1
  | x₁ :: tail =>
    if tail = [] then 1
    else
      let diffs := (tail.map fun x ↦ |x j - x₁ j|).mergeSort (by classical exact (· ≤ ·))
      let m := sortedListMedian diffs
      if m ≤ 0 then 1 else m
/-- Definitional unfolding of `archiveRawScale`. -/
theorem archiveRawScale_def {n : ℕ} (archive : List (EuclideanSpace ℝ (Fin n))) (j : Fin n) :
    archiveRawScale archive j =
      match archive with
      | [] => 1
      | x₁ :: tail =>
        if tail = [] then 1
        else
          let diffs := (tail.map fun x ↦ |x j - x₁ j|).mergeSort (by classical exact (· ≤ ·))
          let m := sortedListMedian diffs
          if m ≤ 0 then 1 else m := rfl
/-- Fallback value `archiveRawScale [] j = 1` on an empty best-point archive. -/
@[simp, grind =] theorem archiveRawScale_nil {n : ℕ} (j : Fin n) :
    archiveRawScale ([] : List (EuclideanSpace ℝ (Fin n))) j = 1 := rfl
/-- Fallback value `archiveRawScale [x₁] j = 1` when only one best point is stored. -/
@[simp, grind =] theorem archiveRawScale_singleton {n : ℕ} (x₁ : EuclideanSpace ℝ (Fin n))
    (j : Fin n) : archiveRawScale [x₁] j = 1 := rfl

/-- Whenever fewer than two best points are stored (`archive.length < 2`),
`archiveRawScale archive j = 1`. -/
theorem archiveRawScale_eq_one_of_length_lt_two {n : ℕ}
    {archive : List (EuclideanSpace ℝ (Fin n))} (h : archive.length < 2) (j : Fin n) :
    archiveRawScale archive j = 1 := by
  match archive with | [] => rfl | [_] => rfl | _ :: _ :: _ => simp at h

/-- Every coordinate of `archiveRawScale archive` is strictly positive. -/
theorem archiveRawScale_pos {n : ℕ} (archive : List (EuclideanSpace ℝ (Fin n))) (j : Fin n) :
    0 < archiveRawScale archive j := by
  match archive with
  | [] => norm_num
  | x₁ :: tail =>
    simp only [archiveRawScale_def]; split_ifs with hnil hm <;> linarith

/-- Explicit two-point archive formula: for `archive = [x₁, x₂]`, `archiveRawScale` equals
`|x₂ j - x₁ j|` when nonzero and `1` otherwise. -/
theorem archiveRawScale_pair {n : ℕ} (x₁ x₂ : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    archiveRawScale [x₁, x₂] j = if |x₂ j - x₁ j| ≤ 0 then 1 else |x₂ j - x₁ j| := by
  simp [archiveRawScale]

/-- Explicit three-point archive formula: for `archive = [x₁, x₂, x₃]`, `archiveRawScale` equals
`(|x₂ j - x₁ j| + |x₃ j - x₁ j|) / 2` when positive and `1` otherwise. -/
theorem archiveRawScale_triple {n : ℕ} (x₁ x₂ x₃ : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    archiveRawScale [x₁, x₂, x₃] j =
      if (|x₂ j - x₁ j| + |x₃ j - x₁ j|) / 2 ≤ 0 then 1
      else (|x₂ j - x₁ j| + |x₃ j - x₁ j|) / 2 := by
  have hmed :
      sortedListMedian
          ([|x₂ j - x₁ j|, |x₃ j - x₁ j|].mergeSort (by classical exact (· ≤ ·))) =
        (|x₂ j - x₁ j| + |x₃ j - x₁ j|) / 2 := by
    rw [List.mergeSort_pair]; split_ifs <;> simp [add_comm]
  simp only [archiveRawScale, List.cons_ne_nil, ↓reduceIte, List.map_cons, List.map_nil, hmed]

/-- Bounded positive diagonal scaling matrix constructed from the stored best-point archive by
clipping `archiveRawScale archive` onto `[sMin, sMax]`. -/
noncomputable def archiveDiagScaleMatrix {n : ℕ} (sMin sMax : ℝ)
    (archive : List (EuclideanSpace ℝ (Fin n))) : Matrix (Fin n) (Fin n) ℝ :=
  clippedDiagScaleMatrix sMin sMax (archiveRawScale archive)
/-- Definitional unfolding of `archiveDiagScaleMatrix`. -/
theorem archiveDiagScaleMatrix_def {n : ℕ} (sMin sMax : ℝ)
    (archive : List (EuclideanSpace ℝ (Fin n))) :
    archiveDiagScaleMatrix sMin sMax archive =
      clippedDiagScaleMatrix sMin sMax (archiveRawScale archive) := rfl

/-- Uniform nonsingularity, operator bounds on `[sMin, sMax]`, and preservation of the
pre-correction bounded-angle condition for `archiveDiagScaleMatrix`. -/
theorem bounded_angle_fallback_archiveDiagScale {n : ℕ} {sMin sMax ϱ : ℝ}
    (hsMin : 0 < sMin) (hle : sMin ≤ sMax) (hϱ : ϱ ∈ Set.Ioo (0 : ℝ) 1)
    (archive : List (EuclideanSpace ℝ (Fin n)))
    {v d : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0) (hd : d ≠ 0) :
    let S := archiveDiagScaleMatrix sMin sMax archive
    let dScaled := Matrix.toEuclideanLin S d
    IsUnit S ∧ sMin * ‖d‖ ≤ ‖dScaled‖ ∧ ‖dScaled‖ ≤ sMax * ‖d‖ ∧
      fallbackMatCSGDir ϱ v dScaled ≠ 0 ∧
      ⟪v, normalizeDir (fallbackMatCSGDir ϱ v dScaled)⟫_ℝ ≤ -ϱ * ‖v‖ :=
  ⟨isUnit_clippedDiagScaleMatrix hsMin hle _, norm_clippedDiagScaleMatrix_ge hsMin hle _ d,
    norm_clippedDiagScaleMatrix_le hsMin hle _ d,
    bounded_angle_fallback_clippedDiagScale hsMin hle hϱ (archiveRawScale archive) hv hd⟩

private def euclVec2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![a, b]

private lemma norm_euclVec2 (a b : ℝ) : ‖euclVec2 a b‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [euclVec2, Real.norm_eq_abs, sq_abs]

private lemma inner_euclVec2 (a₁ b₁ a₂ b₂ : ℝ) :
    ⟪euclVec2 a₁ b₁, euclVec2 a₂ b₂⟫_ℝ = a₁ * a₂ + b₁ * b₂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [euclVec2, mul_comm]

/-- Post-correction diagonal scaling can destroy the bounded-angle property (and even descent):
there exist `0 < sMin ≤ sMax`, `rawScale : Fin 2 → ℝ`, `ϱ ∈ (0, 1)`, and nonzero
`v, d : EuclideanSpace ℝ (Fin 2)` such that `d = fallbackMatCSGDir ϱ v d` satisfies
`⟪v, d⟫_ℝ ≤ -ϱ * ‖v‖ * ‖d‖`, yet applying `clippedDiagScaleMatrix sMin sMax rawScale` after
correction yields `0 < ⟪v, S d⟫_ℝ` and violates `⟪v, S d⟫_ℝ ≤ -ϱ * ‖v‖ * ‖S d‖`. -/
theorem exists_post_correction_clippedDiagScale_violation :
    ∃ (sMin sMax ϱ : ℝ) (rawScale : Fin 2 → ℝ) (v d : EuclideanSpace ℝ (Fin 2)),
      0 < sMin ∧ sMin ≤ sMax ∧ ϱ ∈ Set.Ioo (0 : ℝ) 1 ∧ v ≠ 0 ∧ d ≠ 0 ∧
      fallbackMatCSGDir ϱ v d = d ∧ ⟪v, d⟫_ℝ ≤ -ϱ * ‖v‖ * ‖d‖ ∧
      0 < ⟪v, Matrix.toEuclideanLin (clippedDiagScaleMatrix sMin sMax rawScale)
        (fallbackMatCSGDir ϱ v d)⟫_ℝ ∧
      ¬ (⟪v, Matrix.toEuclideanLin (clippedDiagScaleMatrix sMin sMax rawScale)
          (fallbackMatCSGDir ϱ v d)⟫_ℝ ≤
        -ϱ * ‖v‖ * ‖Matrix.toEuclideanLin (clippedDiagScaleMatrix sMin sMax rawScale)
          (fallbackMatCSGDir ϱ v d)‖) := by
  let v := euclVec2 4 3
  let d := euclVec2 (-4) 3
  let rawScale : Fin 2 → ℝ := ![1, 3]
  have hv_norm : ‖v‖ = 5 := by
    rw [norm_euclVec2, show (4 : ℝ) ^ 2 + 3 ^ 2 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hd_norm : ‖d‖ = 5 := by
    rw [norm_euclVec2, show (-4 : ℝ) ^ 2 + 3 ^ 2 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hv_ne : v ≠ 0 := by rw [← norm_ne_zero_iff, hv_norm]; norm_num
  have hd_ne : d ≠ 0 := by rw [← norm_ne_zero_iff, hd_norm]; norm_num
  have hvd : ⟪v, d⟫_ℝ = -7 := by
    change ⟪euclVec2 4 3, euclVec2 (-4) 3⟫_ℝ = -7; rw [inner_euclVec2]; norm_num
  have hangle : ⟪v, d⟫_ℝ ≤ -(1 / 5 : ℝ) * ‖v‖ * ‖d‖ := by rw [hvd, hv_norm, hd_norm]; norm_num
  have hfb : fallbackMatCSGDir (1 / 5 : ℝ) v d = d := by
    rw [fallbackMatCSGDir_def, sqrt_norm_sq_mul_norm_sq]
    split_ifs with hle
    · rfl
    · exfalso; apply hle; rw [hvd, hv_norm, hd_norm]; norm_num
    · exfalso; apply hle; rw [hvd, hv_norm, hd_norm]; norm_num
  have hSd_eq : Matrix.toEuclideanLin (clippedDiagScaleMatrix 1 3 rawScale) d =
      euclVec2 (-4) 9 := by
    rw [clippedDiagScaleMatrix_def]; ext j; rw [toEuclideanLin_diagScaleMatrix_apply]
    fin_cases j <;> norm_num [clipScale, rawScale, d, euclVec2]
  have hpos_inner : 0 < ⟪v, Matrix.toEuclideanLin (clippedDiagScaleMatrix 1 3 rawScale)
      (fallbackMatCSGDir (1 / 5 : ℝ) v d)⟫_ℝ := by
    rw [hfb, hSd_eq]; change 0 < ⟪euclVec2 4 3, euclVec2 (-4) 9⟫_ℝ; rw [inner_euclVec2]; norm_num
  refine ⟨1, 3, 1 / 5, rawScale, v, d, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩,
    hv_ne, hd_ne, hfb, hangle, hpos_inner, fun hbad ↦ ?_⟩
  have hrhs_nonpos : -(1 / 5 : ℝ) * ‖v‖ *
      ‖Matrix.toEuclideanLin (clippedDiagScaleMatrix 1 3 rawScale)
        (fallbackMatCSGDir (1 / 5 : ℝ) v d)‖ ≤ 0 := by
    have hnonneg : 0 ≤ (1 / 5 : ℝ) * ‖v‖ *
        ‖Matrix.toEuclideanLin (clippedDiagScaleMatrix 1 3 rawScale)
          (fallbackMatCSGDir (1 / 5 : ℝ) v d)‖ := by positivity
    linarith
  linarith

end BenchmarkAndDiagScaling

end Papers.arxiv_2606_29084
