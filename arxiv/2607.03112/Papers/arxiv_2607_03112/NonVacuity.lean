module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthijs Ebbens, Jie Lu, Alexander
   Munteanu, "Dimension Reduction for Curves: Simplified and Generalized", arXiv:2607.03112,
   https://arxiv.org/abs/2607.03112. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_03112.FrechetAndDissimilarity
public import Papers.arxiv_2607_03112.VoronoiRealization
public import Papers.arxiv_2607_03112.AmbientVoronoi
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Intended-Domain Non-Vacuity Witnesses

This module constructs concrete, non-degenerate witnesses on intended-domain objects (non-zero
rank-2 matrices in `ℝ^{4 × 2}` and `ℝ^{4 × 6}`, distinct 3-vertex polygonal curves in `ℝ^3` with
positive continuous Fréchet distance, distinct 2-dimensional piecewise linear surfaces in `ℝ^4`
with positive `L^1` integral and Hausdorff distances, and a 3×3 discrete traversal with a diagonal
step realized by an orientable homeomorphism) jointly satisfying all hypotheses of every headline
theorem in `Papers.arxiv_2607_03112`.

## Main results

* `Papers.arxiv_2607_03112.nonvacuity_subspaceEmbedding_woodruff`
* `Papers.arxiv_2607_03112.nonvacuity_kSparseSubspaceEmbedding`
* `Papers.arxiv_2607_03112.nonvacuity_dimRed_continuousFrechet`
* `Papers.arxiv_2607_03112.nonvacuity_dimRed_surfaces`
* `Papers.arxiv_2607_03112.nonvacuity_voronoi_traversal_realization`
* `Papers.arxiv_2607_03112.nonvacuity_ambient_curve_voronoi`
-/

public section

open scoped ENNReal
open MeasureTheory Set

namespace Papers.arxiv_2607_03112

/-! ### Subspace embeddings (Theorems 2 & 3) -/

/-- Non-degenerate witness for Theorem 2 (`subspaceEmbedding_woodruff`): a rank-2 matrix
`A ∈ ℝ^{4 × 2}` with non-zero image vector `A e₀`, `ε = 1/2`, `δ = 1/2`, yielding a distribution
`D` achieving `(1 ± 1/2)` norm preservation with probability at least `1/2`. -/
theorem nonvacuity_subspaceEmbedding_woodruff :
    ∃ (t : ℕ) (D : PMF (Matrix (Fin t) (Fin 4) ℝ)) (A : Matrix (Fin 4) (Fin 2) ℝ)
      (x : EuclideanSpace ℝ (Fin 2)),
      0 < ‖A.toEuclideanLin x‖ ∧
      ENNReal.ofReal (1 - (1 / 2 : ℝ)) ≤
        D.toOuterMeasure {S | ∀ y : EuclideanSpace ℝ (Fin 2),
          (1 - (1 / 2 : ℝ)) * ‖A.toEuclideanLin y‖ ≤ ‖(S * A).toEuclideanLin y‖ ∧
          ‖(S * A).toEuclideanLin y‖ ≤ (1 + (1 / 2 : ℝ)) * ‖A.toEuclideanLin y‖} := by
  obtain ⟨_, _, hSE⟩ := subspaceEmbedding_woodruff
  obtain ⟨t, D, _, hD⟩ := hSE 4 2 (ε := 1 / 2) (δ := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let A : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of fun i j => if i.1 = j.1 then 1 else 0
  let x : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hAx_pos : 0 < ‖A.toEuclideanLin x‖ := by
    rw [norm_pos_iff]
    intro hzero
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) hzero
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      EuclideanSpace.single, PiLp.single_apply, PiLp.zero_apply, A, x, Matrix.of_apply] at h0
    norm_num at h0
  exact ⟨t, D, A, x, hAx_pos, hD A⟩

/-- Non-degenerate witness for Theorem 3 (`kSparseSubspaceEmbedding`): `d = 4`, `N = 6`, `k = 2`,
`ε = 1/2`, `δ = 1/2` (`N / (δ k) = 6 ≥ 2`), with a concrete 2-sparse vector `x ∈ kSparse 6 2`
having strictly positive image norm `‖A x‖ > 0`. -/
theorem nonvacuity_kSparseSubspaceEmbedding :
    ∃ (t : ℕ) (D : PMF (Matrix (Fin t) (Fin 4) ℝ)) (A : Matrix (Fin 4) (Fin 6) ℝ)
      (x : EuclideanSpace ℝ (Fin 6)),
      x ∈ kSparse 6 2 ∧
      0 < ‖A.toEuclideanLin x‖ ∧
      ENNReal.ofReal (1 - (1 / 2 : ℝ)) ≤
        D.toOuterMeasure {S | ∀ y ∈ kSparse 6 2,
          (1 - (1 / 2 : ℝ)) * ‖A.toEuclideanLin y‖ ≤ ‖(S * A).toEuclideanLin y‖ ∧
          ‖(S * A).toEuclideanLin y‖ ≤ (1 + (1 / 2 : ℝ)) * ‖A.toEuclideanLin y‖} := by
  obtain ⟨_, _, hkSE⟩ := kSparseSubspaceEmbedding
  obtain ⟨t, D, _, hD⟩ := hkSE 4 6 2 (ε := 1 / 2) (δ := 1 / 2)
    (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let A : Matrix (Fin 4) (Fin 6) ℝ := Matrix.of fun i j => if i.1 = j.1 then 1 else 0
  let x : EuclideanSpace ℝ (Fin 6) := EuclideanSpace.single 0 1
  have hx_sparse : x ∈ kSparse 6 2 := by
    rw [mem_kSparse_iff]
    have hsub : (Finset.univ.filter fun c : Fin 6 => x c ≠ 0) ⊆ ({0} : Finset (Fin 6)) := by
      intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hc ⊢
      by_contra hne
      exact hc (by simp [x, EuclideanSpace.single, hne])
    exact (Finset.card_le_card hsub).trans (by simp)
  have hAx_pos : 0 < ‖A.toEuclideanLin x‖ := by
    rw [norm_pos_iff]
    intro hzero
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) hzero
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_six,
      EuclideanSpace.single, PiLp.single_apply, PiLp.zero_apply, A, x, Matrix.of_apply] at h0
    norm_num at h0
  exact ⟨t, D, A, x, hx_sparse, hAx_pos, hD A⟩

/-! ### Continuous Fréchet distance (Proposition 4) -/

/-- Non-degenerate witness for Proposition 4 (`dimRed_continuousFrechet`): two distinct 3-vertex
polygonal curves `σ 0, σ 1` in `ℝ^3` with strictly positive continuous Fréchet distance
`continuousFrechetDist (σ 0).toFun (σ 1).toFun ≥ 1`, preserved up to `(1 ± 1/2)` with probability
at least `1/2`. -/
theorem nonvacuity_dimRed_continuousFrechet :
    ∃ (t : ℕ) (D : PMF (EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin t)))
      (σ : Fin 2 → PolygonalCurve 3 3),
      1 ≤ continuousFrechetDist (σ 0).toFun (σ 1).toFun ∧
      ENNReal.ofReal (1 - (1 / 2 : ℝ)) ≤
        D.toOuterMeasure {f | ∀ i j : Fin 2, i < j →
          (1 - (1 / 2 : ℝ)) * continuousFrechetDist (σ i).toFun (σ j).toFun ≤
            continuousFrechetDist ((σ i).map f).toFun ((σ j).map f).toFun ∧
          continuousFrechetDist ((σ i).map f).toFun ((σ j).map f).toFun ≤
            (1 + (1 / 2 : ℝ)) * continuousFrechetDist (σ i).toFun (σ j).toFun} := by
  obtain ⟨_, _, hCF⟩ := dimRed_continuousFrechet
  obtain ⟨t, D, _, hD⟩ := hCF 3 2 3 (ε := 1 / 2) (δ := 1 / 2)
    (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let e0 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  let e2 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
  let c0 : PolygonalCurve 3 3 := PolygonalCurve.ofVertices (by omega) ![0, e0, e0 + e1]
  let c1 : PolygonalCurve 3 3 := PolygonalCurve.ofVertices (by omega) ![e2, e0 + e2, e0 + e1 + e2]
  let σ : Fin 2 → PolygonalCurve 3 3 := ![c0, c1]
  have hdist_ge : 1 ≤ continuousFrechetDist (σ 0).toFun (σ 1).toFun := by
    have h0 : 1 ≤ ‖(σ 0).toFun 0 - (σ 1).toFun 0‖ := by
      have hσ0 : (σ 0).toFun 0 = 0 := by
        change c0.toFun 0 = 0
        rw [c0.toFun_zero]
        exact PolygonalCurve.ofVertices_vertex (by omega) _ 0
      have hσ1 : (σ 1).toFun 0 = e2 := by
        change c1.toFun 0 = e2
        rw [c1.toFun_zero]
        exact PolygonalCurve.ofVertices_vertex (by omega) _ 0
      rw [hσ0, hσ1, zero_sub, norm_neg]
      simp [e2]
    exact h0.trans
      (norm_sub_zero_le_continuousFrechetDist (σ 0).continuous_toFun (σ 1).continuous_toFun)
  exact ⟨t, D, σ, hdist_ge, hD σ⟩

/-! ### Generalized `L^q` surfaces and Hausdorff distance (Theorem 1) -/

/-- Non-degenerate witness for Theorem 1 (`dimRed_surfaces_eLpNorm`, `dimRed_surfaces_integral`,
`dimRed_surfaces_hausdorff`): two distinct 2-dimensional piecewise linear surfaces (`γ = 2, m = 2`)
in `ℝ^4` (parallel unit squares separated by distance `1` along coordinate `2`), jointly satisfying
all integrability and measurability hypotheses for `q = 1`, product Lebesgue measure `μ` on
`[0, 1]^2`, and `T = {(id, id)}`, with strictly positive `surfaceIntegralDist` and
`Metric.hausdorffDist`. -/
theorem nonvacuity_dimRed_surfaces :
    let μ₁ : Measure unitInterval := Measure.comap Subtype.val (volume : Measure ℝ)
    let μ : Measure (Fin 2 → unitInterval) := Measure.pi fun _ => μ₁
    ∃ (σ : Fin 2 → PiecewiseLinearSurface 4 2 2)
      (T : Set (SurfaceTraversal 2)),
      T.Nonempty ∧
      (∀ i j : Fin 2, i < j → ∀ p ∈ T,
        Integrable (fun r => ‖(σ i).toFun (p.1 r) - (σ j).toFun (p.2 r)‖ ^ (1 : ℝ)) μ) ∧
      (∀ i j : Fin 2, i < j → ∀ p ∈ T,
        AEStronglyMeasurable (fun r => (σ i).toFun (p.1 r) - (σ j).toFun (p.2 r)) μ) ∧
      0 < surfaceIntegralDist μ 1 T (σ 0).toFun (σ 1).toFun ∧
      1 ≤ Metric.hausdorffDist (Set.range (σ 0).toFun) (Set.range (σ 1).toFun) := by
  dsimp only
  let μ₁ : Measure unitInterval := Measure.comap Subtype.val (volume : Measure ℝ)
  let μ : Measure (Fin 2 → unitInterval) := Measure.pi fun _ => μ₁
  let e0 : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 1 1
  let e2 : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 2 1
  let P₀ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 4)) :=
    affineSpan ℝ ({(0 : EuclideanSpace ℝ (Fin 4)), e0, e1} : Set _)
  let P₁ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 4)) :=
    affineSpan ℝ ({e2, e2 + e0, e2 + e1} : Set _)
  have hP0_dim : Module.finrank ℝ P₀.direction ≤ 2 := by
    rw [direction_affineSpan]
    have hle : vectorSpan ℝ ({(0 : EuclideanSpace ℝ (Fin 4)), e0, e1} : Set _) ≤
        Submodule.span ℝ ({e0, e1} : Set _) := by
      rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨x, hx, y, hy, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      have he0 : e0 ∈ Submodule.span ℝ ({e0, e1} : Set _) := Submodule.subset_span (by simp)
      have he1 : e1 ∈ Submodule.span ℝ ({e0, e1} : Set _) := Submodule.subset_span (by simp)
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
        simp [vsub_eq_sub, Submodule.sub_mem, he0, he1]
    exact (Submodule.finrank_mono hle).trans
      ((finrank_span_le_card ({e0, e1} : Set _)).trans
        (by simpa [Set.toFinset_insert] using Finset.card_insert_le e0 {e1}))
  have hP1_dim : Module.finrank ℝ P₁.direction ≤ 2 := by
    rw [direction_affineSpan]
    have hle : vectorSpan ℝ ({e2, e2 + e0, e2 + e1} : Set _) ≤
        Submodule.span ℝ ({e0, e1} : Set _) := by
      rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨x, hx, y, hy, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      have he0 : e0 ∈ Submodule.span ℝ ({e0, e1} : Set _) := Submodule.subset_span (by simp)
      have he1 : e1 ∈ Submodule.span ℝ ({e0, e1} : Set _) := Submodule.subset_span (by simp)
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
        simp [vsub_eq_sub, Submodule.sub_mem, he0, he1]
    exact (Submodule.finrank_mono hle).trans
      ((finrank_span_le_card ({e0, e1} : Set _)).trans
        (by simpa [Set.toFinset_insert] using Finset.card_insert_le e0 {e1}))
  let s0 : PiecewiseLinearSurface 4 2 2 :=
    { toFun := fun r => (r 0 : ℝ) • e0 + (r 1 : ℝ) • e1
      continuous_toFun := by fun_prop
      pieceAff := fun _ => P₀
      pieceAff_finrank := fun _ => hP0_dim
      range_subset_pieces := by
        rintro _ ⟨r, rfl⟩
        simp only [Set.mem_iUnion, SetLike.mem_coe]
        refine ⟨0, ?_⟩
        have h0 : (0 : EuclideanSpace ℝ (Fin 4)) ∈ P₀ := subset_affineSpan ℝ _ (by simp)
        have h1 : e0 ∈ P₀ := subset_affineSpan ℝ _ (by simp)
        have h2 : e1 ∈ P₀ := subset_affineSpan ℝ _ (by simp)
        have hv1 : e0 ∈ P₀.direction := by
          simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction h1 h0
        have hv2 : e1 ∈ P₀.direction := by
          simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction h2 h0
        have hv : (r 0 : ℝ) • e0 + (r 1 : ℝ) • e1 ∈ P₀.direction :=
          P₀.direction.add_mem (P₀.direction.smul_mem _ hv1) (P₀.direction.smul_mem _ hv2)
        simpa [vadd_eq_add] using AffineSubspace.vadd_mem_of_mem_direction hv h0 }
  let s1 : PiecewiseLinearSurface 4 2 2 :=
    { toFun := fun r => e2 + (r 0 : ℝ) • e0 + (r 1 : ℝ) • e1
      continuous_toFun := by fun_prop
      pieceAff := fun _ => P₁
      pieceAff_finrank := fun _ => hP1_dim
      range_subset_pieces := by
        rintro _ ⟨r, rfl⟩
        simp only [Set.mem_iUnion, SetLike.mem_coe]
        refine ⟨0, ?_⟩
        have h0 : e2 ∈ P₁ := subset_affineSpan ℝ _ (by simp)
        have h1 : e2 + e0 ∈ P₁ := subset_affineSpan ℝ _ (by simp)
        have h2 : e2 + e1 ∈ P₁ := subset_affineSpan ℝ _ (by simp)
        have hv1 : e0 ∈ P₁.direction := by
          simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction h1 h0
        have hv2 : e1 ∈ P₁.direction := by
          simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction h2 h0
        have hv : (r 0 : ℝ) • e0 + (r 1 : ℝ) • e1 ∈ P₁.direction :=
          P₁.direction.add_mem (P₁.direction.smul_mem _ hv1) (P₁.direction.smul_mem _ hv2)
        have hmem := AffineSubspace.vadd_mem_of_mem_direction hv h0
        simpa [vadd_eq_add, add_assoc, add_comm, add_left_comm] using hmem }
  let σ : Fin 2 → PiecewiseLinearSurface 4 2 2 := ![s0, s1]
  let T : Set (SurfaceTraversal 2) := {(id, id)}
  have hdiff : ∀ r : Fin 2 → unitInterval, (σ 0).toFun r - (σ 1).toFun r = -e2 := by
    intro r
    change ((r 0 : ℝ) • e0 + (r 1 : ℝ) • e1) - (e2 + (r 0 : ℝ) • e0 + (r 1 : ℝ) • e1) = -e2
    abel
  have hnorm_diff : ∀ r : Fin 2 → unitInterval, ‖(σ 0).toFun r - (σ 1).toFun r‖ = 1 := by
    intro r; rw [hdiff r, norm_neg]; simp [e2]
  have hvol_unit : μ Set.univ = 1 := by
    have : IsProbabilityMeasure μ₁ := by
      constructor
      have hemb : MeasurableEmbedding (Subtype.val : unitInterval → ℝ) :=
        MeasurableEmbedding.subtype_coe measurableSet_Icc
      rw [Measure.comap_apply Subtype.val Subtype.val_injective
        (fun s hs => hemb.measurableSet_image.2 hs) _ MeasurableSet.univ]
      rw [Set.image_univ, Subtype.range_coe]
      change (volume : Measure ℝ) (Set.Icc (0 : ℝ) 1) = 1
      simp [Real.volume_Icc]
    have : IsProbabilityMeasure μ := Measure.pi.instIsProbabilityMeasure _
    exact measure_univ
  have : IsFiniteMeasure μ := ⟨by rw [hvol_unit]; exact ENNReal.one_lt_top⟩
  refine ⟨σ, T, ⟨(id, id), rfl⟩, ?_, ?_, ?_, ?_⟩
  · intro i j hij p hp
    have hi : i = 0 := by omega
    have hj : j = 1 := by omega
    subst hi hj
    rcases Set.mem_singleton_iff.1 hp with rfl
    dsimp only [id]
    have hfun : (fun r : Fin 2 → unitInterval =>
        ‖(σ 0).toFun r - (σ 1).toFun r‖ ^ (1 : ℝ)) = fun _ => (1 : ℝ) := by
      ext r; simp [hnorm_diff r]
    rw [hfun]
    exact integrable_const (1 : ℝ)
  · intro i j hij p hp
    have hi : i = 0 := by omega
    have hj : j = 1 := by omega
    subst hi hj
    rcases Set.mem_singleton_iff.1 hp with rfl
    dsimp only [id]
    have hfun :
        (fun r : Fin 2 → unitInterval => (σ 0).toFun r - (σ 1).toFun r) = fun _ => -e2 :=
      funext hdiff
    rw [hfun]
    exact aestronglyMeasurable_const
  · rw [surfaceIntegralDist_singleton]
    have hfun : (fun r : Fin 2 → unitInterval =>
        ‖(σ 0).toFun r - (σ 1).toFun r‖ ^ (1 : ℝ)) = fun _ => (1 : ℝ) := by
      ext r; simp [hnorm_diff r]
    change 0 < (∫ r, ‖(σ 0).toFun r - (σ 1).toFun r‖ ^ (1 : ℝ) ∂μ) ^ (1 / (1 : ℝ))
    rw [hfun, integral_const, Measure.real_def, hvol_unit]
    norm_num
  · -- For every `r, s`, the 2nd coordinate of `σ 0 r - σ 1 s` is `-1`, so `dist ≥ 1`.
    have hdist_ge1 : ∀ r s : Fin 2 → unitInterval, 1 ≤ dist ((σ 0).toFun r) ((σ 1).toFun s) := by
      intro r s
      rw [dist_eq_norm]
      have hcoord : |((σ 0).toFun r - (σ 1).toFun s) (2 : Fin 4)| ≤
          ‖(σ 0).toFun r - (σ 1).toFun s‖ :=
        PiLp.norm_apply_le ((σ 0).toFun r - (σ 1).toFun s) (2 : Fin 4)
      have hval : ((σ 0).toFun r - (σ 1).toFun s) 2 = -1 := by
        change (((r 0 : ℝ) • e0 + (r 1 : ℝ) • e1) - (e2 + (s 0 : ℝ) • e0 + (s 1 : ℝ) • e1)) 2 = -1
        simp [e0, e1, e2, EuclideanSpace.single]
      rw [hval, abs_neg, abs_one] at hcoord
      exact hcoord
    have hinf_ge1 : (1 : ℝ≥0∞) ≤ Metric.infEDist ((σ 0).toFun 0) (Set.range (σ 1).toFun) := by
      rw [Metric.le_infEDist]
      rintro _ ⟨s, rfl⟩
      rw [edist_dist]
      exact ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (hdist_ge1 0 s)
    have hcomp0 : IsCompact (Set.range (σ 0).toFun) := isCompact_range (σ 0).continuous_toFun
    have hcomp1 : IsCompact (Set.range (σ 1).toFun) := isCompact_range (σ 1).continuous_toFun
    have hfin : Metric.hausdorffEDist (Set.range (σ 0).toFun) (Set.range (σ 1).toFun) ≠ ⊤ :=
      Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
        (Set.range_nonempty _) (Set.range_nonempty _) hcomp0.isBounded hcomp1.isBounded
    have hed_ge1 : (1 : ℝ≥0∞) ≤
        Metric.hausdorffEDist (Set.range (σ 0).toFun) (Set.range (σ 1).toFun) :=
      hinf_ge1.trans (Metric.infEDist_le_hausdorffEDist_of_mem (Set.mem_range_self 0))
    rw [Metric.hausdorffDist]
    simpa using ENNReal.toReal_mono hfin hed_ge1

/-- End-to-end instantiation of `dimRed_surfaces_eLpNorm`, `dimRed_surfaces_integral`, and
`dimRed_surfaces_hausdorff` on the non-degenerate 2D surface witness from
`nonvacuity_dimRed_surfaces`. -/
theorem nonvacuity_dimRed_surfaces_all :
    let μ₁ : Measure unitInterval := Measure.comap Subtype.val (volume : Measure ℝ)
    let μ : Measure (Fin 2 → unitInterval) := Measure.pi fun _ => μ₁
    ∃ (σ : Fin 2 → PiecewiseLinearSurface 4 2 2) (T : Set (SurfaceTraversal 2)),
      0 < surfaceIntegralDist μ 1 T (σ 0).toFun (σ 1).toFun ∧
      1 ≤ Metric.hausdorffDist (Set.range (σ 0).toFun) (Set.range (σ 1).toFun) ∧
      (∃ (t : ℕ) (D : PMF (EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin t))),
        ENNReal.ofReal (1 - (1 / 2 : ℝ)) ≤
          D.toOuterMeasure {f | ∀ i j : Fin 2, i < j →
            ENNReal.ofReal (1 - (1 / 2 : ℝ)) *
              surfaceLpDist μ 1 T (σ i).toFun (σ j).toFun ≤
              surfaceLpDist μ 1 T ((σ i).map f).toFun ((σ j).map f).toFun ∧
            surfaceLpDist μ 1 T ((σ i).map f).toFun ((σ j).map f).toFun ≤
              ENNReal.ofReal (1 + (1 / 2 : ℝ)) *
                surfaceLpDist μ 1 T (σ i).toFun (σ j).toFun}) ∧
      (∃ (t : ℕ) (D : PMF (EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin t))),
        ENNReal.ofReal (1 - (1 / 2 : ℝ)) ≤
          D.toOuterMeasure {f | ∀ i j : Fin 2, i < j →
            (1 - (1 / 2 : ℝ)) *
              surfaceIntegralDist μ 1 T (σ i).toFun (σ j).toFun ≤
              surfaceIntegralDist μ 1 T ((σ i).map f).toFun ((σ j).map f).toFun ∧
            surfaceIntegralDist μ 1 T ((σ i).map f).toFun ((σ j).map f).toFun ≤
              (1 + (1 / 2 : ℝ)) *
                surfaceIntegralDist μ 1 T (σ i).toFun (σ j).toFun}) ∧
      (∃ (t : ℕ) (D : PMF (EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin t))),
        ENNReal.ofReal (1 - (1 / 2 : ℝ)) ≤
          D.toOuterMeasure {f | ∀ i j : Fin 2, i < j →
            (1 - (1 / 2 : ℝ)) * Metric.hausdorffDist (Set.range (σ i).toFun)
                (Set.range (σ j).toFun) ≤
              Metric.hausdorffDist (Set.range ((σ i).map f).toFun)
                (Set.range ((σ j).map f).toFun) ∧
            Metric.hausdorffDist (Set.range ((σ i).map f).toFun)
                (Set.range ((σ j).map f).toFun) ≤
              (1 + (1 / 2 : ℝ)) * Metric.hausdorffDist (Set.range (σ i).toFun)
                (Set.range (σ j).toFun)}) := by
  dsimp only
  let μ₁ : Measure unitInterval := Measure.comap Subtype.val (volume : Measure ℝ)
  let μ : Measure (Fin 2 → unitInterval) := Measure.pi fun _ => μ₁
  obtain ⟨σ, T, hT, hint, hmeas, hpos, hhaus⟩ := nonvacuity_dimRed_surfaces
  obtain ⟨_, _, hLp⟩ := dimRed_surfaces_eLpNorm
  obtain ⟨t1, D1, _, hD1⟩ := hLp 4 2 2 2 (ε := 1 / 2) (δ := 1 / 2)
    (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨_, _, hInt⟩ := dimRed_surfaces_integral
  obtain ⟨t2, D2, _, hD2⟩ := hInt 4 2 2 2 (ε := 1 / 2) (δ := 1 / 2)
    (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨_, _, hH⟩ := dimRed_surfaces_hausdorff
  obtain ⟨t3, D3, _, hD3⟩ := hH 4 2 2 2 (ε := 1 / 2) (δ := 1 / 2)
    (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨σ, T, hpos, hhaus,
    ⟨t1, D1, hD1 σ μ 1 T⟩,
    ⟨t2, D2, hD2 σ μ (by norm_num) hT hint hmeas⟩,
    ⟨t3, D3, hD3 σ⟩⟩

/-! ### Discrete traversals and Voronoi realization (Appendix A & Proposition 5) -/

/-- Non-degenerate witness for Appendix A (`isTraversalSet_iff_exists_seq`) and Proposition 5
(`inducedTraversal_isTraversalSet`, `exists_homeo_inducedTraversal_eq_iff`): on `3 × 3` grids with
uniform knots `s = ![0, 1/2, 1]`, the traversal `T = {(0, 0), (1, 1), (2, 1), (2, 2)}` has size
`4 ≤ 3 + 3 - 2`, satisfies `IsTraversalSet`, is realized by a unique `IsTraversalSeq`, and equals
`inducedTraversal s s h` for an orientable homeomorphism `h`. -/
theorem nonvacuity_voronoi_traversal_realization :
    let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    let s : Fin 3 → unitInterval := ![0, half, 1]
    let T : Finset (Fin 3 × Fin 3) := {((0 : Fin 3), (0 : Fin 3)), (1, 1), (2, 1), (2, 2)}
    StrictMono s ∧
    IsTraversalSet (by omega : 0 < 3) (by omega : 0 < 3) T ∧
    (∃ L : List (Fin 3 × Fin 3),
      IsTraversalSeq (by omega : 0 < 3) (by omega : 0 < 3) L ∧ L.toFinset = T) ∧
    (∃ h : OrientableIntervalHomeo, inducedTraversal s s h = T) := by
  dsimp only
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let s : Fin 3 → unitInterval := ![0, half, 1]
  let T : Finset (Fin 3 × Fin 3) := {((0 : Fin 3), (0 : Fin 3)), (1, 1), (2, 1), (2, 2)}
  have hs : StrictMono s := by
    intro a b hab
    have hlt : a.1 < b.1 := hab
    change (s a : ℝ) < (s b : ℝ)
    rcases a with ⟨_ | _ | _ | _, ha⟩ <;> rcases b with ⟨_ | _ | _ | _, hb⟩ <;>
      dsimp only at hlt <;>
      first | omega | (simp [s, half]; done) | (simp [s, half]; norm_num)
  have hT : IsTraversalSet (by omega : 0 < 3) (by omega : 0 < 3) T := by
    rw [isTraversalSet_iff]
    refine ⟨by simp [T], by simp [T], ?_, ?_⟩
    · intro p hp hne
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact ⟨(1, 1), by simp [T], isTraversalStep_iff.2 (by decide)⟩
      · exact ⟨(2, 1), by simp [T], isTraversalStep_iff.2 (by decide)⟩
      · exact ⟨(2, 2), by simp [T], isTraversalStep_iff.2 (by decide)⟩
      · exact (hne rfl).elim
    · intro i hi j hj hp hq
      have hi_cases : i = 0 ∨ i = 1 := by omega
      have hj_cases : j = 0 ∨ j = 1 := by omega
      rcases hi_cases with rfl | rfl <;> rcases hj_cases with rfl | rfl <;>
        simp [T] at hp hq
  have hseq : ∃ L : List (Fin 3 × Fin 3),
      IsTraversalSeq (by omega : 0 < 3) (by omega : 0 < 3) L ∧ L.toFinset = T :=
    (isTraversalSet_iff_exists_seq (by omega : 0 < 3) (by omega : 0 < 3) T).1 hT
  have hcard : T.card ≤ 3 + 3 - 2 := by
    have : T.card = 4 := by decide
    omega
  have hreal : ∃ h : OrientableIntervalHomeo, inducedTraversal s s h = T :=
    (exists_homeo_inducedTraversal_eq_iff (m' := 3) (m'' := 3) (by omega) (by omega)
      hs hs rfl rfl rfl rfl hT).2 hcard
  exact ⟨hs, hT, hseq, hreal⟩

/-- Non-degenerate witness for ambient `ℝ^d` polygonal-curve Voronoi traversals
(`intrinsicInducedTraversal_isTraversalSet`, `exists_curveHomeo_intrinsicInducedTraversal_eq_iff`,
and `ambientInducedTraversal_eq_inducedTraversal_of_metric_compat`): two disjoint, injective,
constant-speed 3-vertex polygonal curves `f, g` in `ℝ^3` and an ambient `OrientableCurveHomeo f g`
realizing `T = {(0, 0), (1, 1), (2, 1), (2, 2)}` both intrinsically and under ambient Euclidean
Voronoi cells. -/
theorem nonvacuity_ambient_curve_voronoi :
    let e0 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    let e1 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
    let f : PolygonalCurve 3 3 := PolygonalCurve.ofVertices (by omega) ![0, e0, (2 : ℝ) • e0]
    let g : PolygonalCurve 3 3 :=
      PolygonalCurve.ofVertices (by omega) ![e1, e1 + e0, e1 + (2 : ℝ) • e0]
    let T : Finset (Fin 3 × Fin 3) := {((0 : Fin 3), (0 : Fin 3)), (1, 1), (2, 1), (2, 2)}
    StrictMono f.knots ∧ StrictMono g.knots ∧
    Function.Injective f.toFun ∧ Function.Injective g.toFun ∧
    ∃ (hsf : StrictMono f.knots) (hsg : StrictMono g.knots)
      (hf : Function.Injective f.toFun) (hg : Function.Injective g.toFun)
      (H : OrientableCurveHomeo f g),
      intrinsicInducedTraversal (by omega : 2 ≤ 3) (by omega : 2 ≤ 3)
        f g hsf hsg hf hg H = T ∧
      ambientInducedTraversal f g H =
        inducedTraversal f.knots g.knots (H.toIntervalHomeo hf hg) := by
  dsimp only
  let e0 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  let u : Fin 3 → EuclideanSpace ℝ (Fin 3) := ![0, e0, (2 : ℝ) • e0]
  let v : Fin 3 → EuclideanSpace ℝ (Fin 3) := ![e1, e1 + e0, e1 + (2 : ℝ) • e0]
  let f : PolygonalCurve 3 3 := PolygonalCurve.ofVertices (by omega) u
  let g : PolygonalCurve 3 3 := PolygonalCurve.ofVertices (by omega) v
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let T : Finset (Fin 3 × Fin 3) := {((0 : Fin 3), (0 : Fin 3)), (1, 1), (2, 1), (2, 2)}
  have hf_knots0 : f.knots ⟨0, by omega⟩ = 0 := f.knots_zero
  have hf_knots1 : f.knots ⟨1, by omega⟩ = half := by
    ext; simp [f, PolygonalCurve.ofVertices_knots_val, half]
  have hf_knots2 : f.knots ⟨2, by omega⟩ = 1 := f.knots_last (by omega)
  have hg_knots0 : g.knots ⟨0, by omega⟩ = 0 := g.knots_zero
  have hg_knots1 : g.knots ⟨1, by omega⟩ = half := by
    ext; simp [g, PolygonalCurve.ofVertices_knots_val, half]
  have hg_knots2 : g.knots ⟨2, by omega⟩ = 1 := g.knots_last (by omega)
  have hf_formula : ∀ r : unitInterval, f.toFun r = (2 * (r : ℝ)) • e0 := by
    intro r
    rcases le_total r half with hr | hr
    · have hseg := f.apply_segment_eq (i := 0) (by omega) (r := r)
        (by rw [hf_knots0]; exact r.2.1) (by rw [hf_knots1]; exact hr)
        (by simp [f, PolygonalCurve.ofVertices_knots_val])
      simp only [f, PolygonalCurve.ofVertices_knots_val, PolygonalCurve.ofVertices_vertex,
        Nat.cast_zero, zero_div, sub_zero] at hseg
      have hdiv : (r : ℝ) / (((0 + 1 : ℕ) : ℝ) / ((3 - 1 : ℕ) : ℝ)) = 2 * (r : ℝ) := by
        norm_num; ring
      rw [hseg, hdiv]
      simp [u]
    · have hseg := f.apply_segment_eq (i := 1) (by omega) (r := r)
        (by rw [hf_knots1]; exact hr) (by rw [hf_knots2]; exact r.2.2)
        (by simp [f, PolygonalCurve.ofVertices_knots_val]; norm_num)
      simp only [f, PolygonalCurve.ofVertices_knots_val, PolygonalCurve.ofVertices_vertex,
        Nat.cast_one] at hseg
      have hdiv : ((r : ℝ) - 1 / ((3 - 1 : ℕ) : ℝ)) /
          (((1 + 1 : ℕ) : ℝ) / ((3 - 1 : ℕ) : ℝ) - 1 / ((3 - 1 : ℕ) : ℝ)) =
          2 * (r : ℝ) - 1 := by norm_num; ring
      rw [hseg, hdiv]
      ext c
      fin_cases c
      · simp [u, e0, EuclideanSpace.single]; ring
      · simp [u, e0, EuclideanSpace.single]
      · simp [u, e0, EuclideanSpace.single]
  have hg_formula : ∀ r : unitInterval, g.toFun r = e1 + (2 * (r : ℝ)) • e0 := by
    intro r
    rcases le_total r half with hr | hr
    · have hseg := g.apply_segment_eq (i := 0) (by omega) (r := r)
        (by rw [hg_knots0]; exact r.2.1) (by rw [hg_knots1]; exact hr)
        (by simp [g, PolygonalCurve.ofVertices_knots_val])
      simp only [g, PolygonalCurve.ofVertices_knots_val, PolygonalCurve.ofVertices_vertex,
        Nat.cast_zero, zero_div, sub_zero] at hseg
      have hdiv : (r : ℝ) / (((0 + 1 : ℕ) : ℝ) / ((3 - 1 : ℕ) : ℝ)) = 2 * (r : ℝ) := by
        norm_num; ring
      rw [hseg, hdiv]
      ext c
      fin_cases c
      · simp [v, e0, e1, EuclideanSpace.single]
      · simp [v, e0, e1, EuclideanSpace.single]
      · simp [v, e0, e1, EuclideanSpace.single]
    · have hseg := g.apply_segment_eq (i := 1) (by omega) (r := r)
        (by rw [hg_knots1]; exact hr) (by rw [hg_knots2]; exact r.2.2)
        (by simp [g, PolygonalCurve.ofVertices_knots_val]; norm_num)
      simp only [g, PolygonalCurve.ofVertices_knots_val, PolygonalCurve.ofVertices_vertex,
        Nat.cast_one] at hseg
      have hdiv : ((r : ℝ) - 1 / ((3 - 1 : ℕ) : ℝ)) /
          (((1 + 1 : ℕ) : ℝ) / ((3 - 1 : ℕ) : ℝ) - 1 / ((3 - 1 : ℕ) : ℝ)) =
          2 * (r : ℝ) - 1 := by norm_num; ring
      rw [hseg, hdiv]
      ext c
      fin_cases c
      · simp [v, e0, e1, EuclideanSpace.single]; ring
      · simp [v, e0, e1, EuclideanSpace.single]
      · simp [v, e0, e1, EuclideanSpace.single]
  have hf_inj : Function.Injective f.toFun := by
    intro r₁ r₂ heq
    have hc0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) heq
    rw [hf_formula r₁, hf_formula r₂] at hc0
    simp [e0, EuclideanSpace.single] at hc0
    ext; linarith
  have hg_inj : Function.Injective g.toFun := by
    intro r₁ r₂ heq
    have hc0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) heq
    rw [hg_formula r₁, hg_formula r₂] at hc0
    simp [e0, e1, EuclideanSpace.single] at hc0
    ext; linarith
  have hsf : StrictMono f.knots := PolygonalCurve.ofVertices_strictMono_knots (by omega) u
  have hsg : StrictMono g.knots := PolygonalCurve.ofVertices_strictMono_knots (by omega) v
  have hfc : ∀ r (i : Fin 3), ‖f.toFun r - f.vertex i‖ = 2 * |(r : ℝ) - (f.knots i : ℝ)| := by
    intro r i
    have hv_eq : f.toFun r - f.vertex i = (2 * ((r : ℝ) - (f.knots i : ℝ))) • e0 := by
      rw [hf_formula r, show f.vertex i = u i from PolygonalCurve.ofVertices_vertex (by omega) u i]
      fin_cases i
      · rw [hf_knots0]; simp [u]
      · rw [hf_knots1]; simp [u, half]; module
      · rw [hf_knots2]; simp [u]; module
    rw [hv_eq, norm_smul, Real.norm_eq_abs, abs_mul, show |(2 : ℝ)| = 2 by norm_num,
      show ‖e0‖ = 1 by simp [e0]]
    ring
  have hgc : ∀ s (j : Fin 3), ‖g.toFun s - g.vertex j‖ = 2 * |(s : ℝ) - (g.knots j : ℝ)| := by
    intro s j
    have hv_eq : g.toFun s - g.vertex j = (2 * ((s : ℝ) - (g.knots j : ℝ))) • e0 := by
      rw [hg_formula s, show g.vertex j = v j from PolygonalCurve.ofVertices_vertex (by omega) v j]
      fin_cases j
      · rw [hg_knots0]; simp [v]
      · rw [hg_knots1]; simp [v, half]; module
      · rw [hg_knots2]; simp [v]; module
    rw [hv_eq, norm_smul, Real.norm_eq_abs, abs_mul, show |(2 : ℝ)| = 2 by norm_num,
      show ‖e0‖ = 1 by simp [e0]]
    ring
  obtain ⟨_, hT, _, _⟩ := nonvacuity_voronoi_traversal_realization
  have hcard : T.card ≤ 3 + 3 - 2 := by
    have : T.card = 4 := by decide
    omega
  obtain ⟨H, hH⟩ := (exists_curveHomeo_intrinsicInducedTraversal_eq_iff (by omega : 2 ≤ 3)
    (by omega : 2 ≤ 3) f g hsf hsg hf_inj hg_inj hT).2 hcard
  exact ⟨hsf, hsg, hf_inj, hg_inj, hsf, hsg, hf_inj, hg_inj, H, hH,
    ambientInducedTraversal_eq_inducedTraversal_of_metric_compat f g hf_inj hg_inj
      (by norm_num) (by norm_num) hfc hgc H⟩

end Papers.arxiv_2607_03112
