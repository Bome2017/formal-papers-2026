module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susovan Pal, "Identifiability of the
   Unnormalized Graph Laplace Operators", arXiv:2601.19589, https://arxiv.org/abs/2601.19589.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_19589.Operators

import Mathlib.Geometry.Manifold.Metrizable

/-!
# Identifiability of Intrinsic Continuous Graph Laplacians

This module formalizes Section 2 (`\label{scn:intrinsic-GL}`) of arXiv:2601.19589:
1. Determination of a Riemannian metric by its geodesic distance (`distance_determines_metric`,
   `finite_distance_determines_metric`).
2. Identifiability of the Riemannian metric `g` from the intrinsic continuous graph Laplace
   operator `L^{(g)}_{t,p}` for fixed bandwidth `t > 0` and strictly positive density `p ∈ C(M)`
   (`intrinsic_metric_identifiable`).
3. Identifiability of the strictly positive sampling density `p` from `L^{(g)}_{t,p}` for fixed
   `t > 0` and metric `g` (`intrinsic_density_identifiable`).
4. Joint identifiability of the pair `(g, p)` from `L^{(g)}_{t,p}` for fixed `t > 0`
   (`intrinsic_joint_identifiable`).

## Main declarations

- `Papers.arxiv_2601_19589.distance_determines_metric`: a Riemannian metric is uniquely
  determined by its geodesic extended distance `g.edist`.
- `Papers.arxiv_2601_19589.finite_distance_determines_metric`: on a connected manifold, a
  Riemannian metric is uniquely determined by its real-valued geodesic distance
  `(g.edist x y).toReal`.
- `Papers.arxiv_2601_19589.intrinsic_metric_identifiable`: `L^{(g₁)}_{t,p} = L^{(g₂)}_{t,p}`
  implies `g₁ = g₂`.
- `Papers.arxiv_2601_19589.intrinsic_density_identifiable`: `L^{(g)}_{t,p₁} = L^{(g)}_{t,p₂}`
  implies `p₁ = p₂`.
- `Papers.arxiv_2601_19589.intrinsic_joint_identifiable`: `L^{(g₁)}_{t,p₁} = L^{(g₂)}_{t,p₂}`
  implies `g₁ = g₂` and `p₁ = p₂`.

## Source correspondence

- `main.tex` (`arXiv:2601.19589`, Section 2):
  - `\label{lem:distance_determines_metric}`: `distance_determines_metric`,
    `finite_distance_determines_metric`.
  - `\label{thm:intrinsic_metric_identifiable}`: `intrinsic_metric_identifiable`.
  - `\label{thm:intrinsic_density_identifiable}`: `intrinsic_density_identifiable`.
  - `\label{thm:intrinsic_joint_identifiable}`: `intrinsic_joint_identifiable`.
-/

public section

open Bundle Filter Manifold MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

noncomputable section

namespace Papers.arxiv_2601_19589

/-! ### 1. Geodesic distance determines the Riemannian metric -/

section DistanceDeterminesMetric

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {n : ℕ∞ω}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [RegularSpace M]

/-- **Lemma 2.1 (Geodesic distance determines the Riemannian metric)**: if two Riemannian
metrics `g₁, g₂` on a boundaryless regular `C^1` manifold induce the same geodesic extended
distance `g₁.edist = g₂.edist`, then `g₁ = g₂`. -/
theorem distance_determines_metric
    {g₁ g₂ : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)}
    (hd : g₁.edist = g₂.edist) : g₁ = g₂ :=
  ContMDiffRiemannianMetric.edist_eq_iff.mp hd

/-- **Lemma 2.1 (Finite geodesic distance version on connected manifolds)**: if `M` is connected
and `(g₁.edist x y).toReal = (g₂.edist x y).toReal` for all `x, y : M`, then `g₁ = g₂`. -/
theorem finite_distance_determines_metric [ConnectedSpace M]
    {g₁ g₂ : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)}
    (hd : ∀ x y : M, (g₁.edist x y).toReal = (g₂.edist x y).toReal) : g₁ = g₂ := by
  refine distance_determines_metric ?_
  ext x y
  have h1 : g₁.edist x y < ⊤ := by
    have huniv : {p : M × M | g₁.edist p.1 p.2 < ⊤} = univ :=
      g₁.isClopen_setOf_edist_lt_top.eq_univ ⟨(x, x), by simp⟩
    change (x, y) ∈ {p : M × M | g₁.edist p.1 p.2 < ⊤}
    rw [huniv]
    trivial
  have h2 : g₂.edist x y < ⊤ := by
    have huniv : {p : M × M | g₂.edist p.1 p.2 < ⊤} = univ :=
      g₂.isClopen_setOf_edist_lt_top.eq_univ ⟨(x, x), by simp⟩
    change (x, y) ∈ {p : M × M | g₂.edist p.1 p.2 < ⊤}
    rw [huniv]
    trivial
  rw [← ENNReal.ofReal_toReal h1.ne, ← ENNReal.ofReal_toReal h2.ne, hd x y]

end DistanceDeterminesMetric

/-! ### 2. Identifiability from the intrinsic continuous graph Laplace operator -/

section IntrinsicIdentifiability

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {n : ℕ∞ω}
  [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I 1 M]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

omit [I.Boundaryless] in
private lemma intrinsic_kernel_volume_identity
    {g₁ g₂ : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)}
    {t : ℝ} (ht : 0 < t) {p₁ p₂ : C(M, ℝ)}
    (hp₁ : ∀ x : M, 0 < p₁ x) (hp₂ : ∀ x : M, 0 < p₂ x)
    (hop : intrinsicGraphLaplacian g₁ t p₁ = intrinsicGraphLaplacian g₂ t p₂) (x y : M) :
    intrinsicGaussianKernel g₁ t x y * p₁ y =
      g₁.volumeRatio g₂ y * (intrinsicGaussianKernel g₂ t x y * p₂ y) := by
  have hscale_pos : 0 < t ^ ((Module.finrank ℝ E : ℝ) / 2 + 1) := Real.rpow_pos_of_pos ht _
  have hdiff : ∀ f : C(M, ℝ),
      ∫ z, (f x - f z) * (intrinsicGaussianKernel g₁ t x z * p₁ z) ∂g₁.volume =
        ∫ z, (f x - f z) * (intrinsicGaussianKernel g₂ t x z * p₂ z) ∂g₂.volume := by
    intro f
    have hfx := congrArg (fun L : C(M, ℝ) →ₗ[ℝ] C(M, ℝ) ↦ L f x) hop
    simp only [intrinsicGraphLaplacian_apply] at hfx
    have hcancel := mul_left_cancel₀ (inv_ne_zero hscale_pos.ne') hfx
    simpa [mul_assoc, mul_left_comm, mul_comm] using hcancel
  let w₁ : M → ℝ := fun z ↦ intrinsicGaussianKernel g₁ t x z * p₁ z
  let w₂ : M → ℝ := fun z ↦ intrinsicGaussianKernel g₂ t x z * p₂ z
  have hw₁_cont : Continuous w₁ :=
    ((continuous_intrinsicGaussianKernel g₁ t).comp (continuous_const.prodMk continuous_id)).mul
      p₁.continuous
  have hw₂_cont : Continuous w₂ :=
    ((continuous_intrinsicGaussianKernel g₂ t).comp (continuous_const.prodMk continuous_id)).mul
      p₂.continuous
  have hw₁_nn : ∀ z, 0 ≤ w₁ z := fun z ↦
    mul_nonneg (intrinsicGaussianKernel_nonneg g₁ t x z) (hp₁ z).le
  have hw₂_nn : ∀ z, 0 ≤ w₂ z := fun z ↦
    mul_nonneg (intrinsicGaussianKernel_nonneg g₂ t x z) (hp₂ z).le
  have _ : MetrizableSpace M := Manifold.metrizableSpace I M
  have hmeas := weighted_measure_eq_of_diff_integral_eq hw₁_cont hw₂_cont hw₁_nn hw₂_nn x hdiff
  rw [g₁.volume_eq_withDensity_volumeRatio g₂,
    ← withDensity_mul _ (g₁.continuous_volumeRatio g₂).measurable.ennreal_ofReal
      hw₂_cont.measurable.ennreal_ofReal] at hmeas
  have hmeas' :
      g₁.volume.withDensity (fun z ↦ ENNReal.ofReal (w₁ z)) =
        g₁.volume.withDensity (fun z ↦ ENNReal.ofReal (g₁.volumeRatio g₂ z * w₂ z)) := by
    refine hmeas.trans (withDensity_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_))
    dsimp only [Pi.mul_apply]
    rw [ENNReal.ofReal_mul (g₁.volumeRatio_nonneg g₂ z)]
  have hfn_eq := eq_of_withDensity_ofReal_eq_of_isOpenPosMeasure hw₁_cont
    ((g₁.continuous_volumeRatio g₂).mul hw₂_cont) hw₁_nn
    (fun z ↦ mul_nonneg (g₁.volumeRatio_nonneg g₂ z) (hw₂_nn z)) hmeas'
  exact congrFun hfn_eq y

/-- **Theorem 2.2 (Intrinsic operator identifies the Riemannian metric)**: for fixed bandwidth
`t > 0` and strictly positive continuous density `p : C(M, ℝ)`, equality of the continuous
intrinsic graph Laplace operators `L^{(g₁)}_{t,p} = L^{(g₂)}_{t,p}` on `C(M, ℝ)` implies
`g₁ = g₂`. -/
theorem intrinsic_metric_identifiable
    {t : ℝ} (ht : 0 < t) {p : C(M, ℝ)} (hp : ∀ x : M, 0 < p x)
    {g₁ g₂ : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)}
    (hop : intrinsicGraphLaplacian g₁ t p = intrinsicGraphLaplacian g₂ t p) :
    g₁ = g₂ := by
  have hid := intrinsic_kernel_volume_identity ht hp hp hop
  have hw_one : ∀ x : M, g₁.volumeRatio g₂ x = 1 := by
    intro x
    have hdiag := hid x x
    simp only [intrinsicGaussianKernel_self, one_mul] at hdiag
    exact mul_right_cancel₀ (hp x).ne' (hdiag.symm.trans (one_mul _).symm)
  have hk_eq : intrinsicGaussianKernel g₁ t = intrinsicGaussianKernel g₂ t := by
    ext x y
    have hxy := hid x y
    rw [hw_one y, one_mul] at hxy
    exact mul_right_cancel₀ (hp y).ne' hxy
  have _ : MetrizableSpace M := Manifold.metrizableSpace I M
  exact distance_determines_metric ((intrinsicGaussianKernel_eq_iff_edist_eq ht).mp hk_eq)

omit [I.Boundaryless] in
/-- **Theorem 2.3 (Intrinsic operator identifies the positive density)**: for fixed bandwidth
`t > 0` and Riemannian metric `g`, equality of the continuous intrinsic graph Laplace operators
`L^{(g)}_{t,p₁} = L^{(g)}_{t,p₂}` on `C(M, ℝ)` for strictly positive continuous densities
`p₁, p₂` implies `p₁ = p₂`. -/
theorem intrinsic_density_identifiable
    {t : ℝ} (ht : 0 < t)
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    {p₁ p₂ : C(M, ℝ)} (hp₁ : ∀ x : M, 0 < p₁ x) (hp₂ : ∀ x : M, 0 < p₂ x)
    (hop : intrinsicGraphLaplacian g t p₁ = intrinsicGraphLaplacian g t p₂) :
    p₁ = p₂ := by
  ext x
  have hdiag := intrinsic_kernel_volume_identity ht hp₁ hp₂ hop x x
  simpa only [intrinsicGaussianKernel_self, g.volumeRatio_self, one_mul] using hdiag

/-- **Theorem 2.4 (Intrinsic operator jointly identifies `(g, p)`)**: for fixed bandwidth `t > 0`,
equality of `L^{(g₁)}_{t,p₁} = L^{(g₂)}_{t,p₂}` on `C(M, ℝ)` for Riemannian metrics `g₁, g₂` and
strictly positive continuous densities `p₁, p₂` implies `g₁ = g₂` and `p₁ = p₂`. -/
theorem intrinsic_joint_identifiable
    {t : ℝ} (ht : 0 < t)
    {g₁ g₂ : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)}
    {p₁ p₂ : C(M, ℝ)} (hp₁ : ∀ x : M, 0 < p₁ x) (hp₂ : ∀ x : M, 0 < p₂ x)
    (hop : intrinsicGraphLaplacian g₁ t p₁ = intrinsicGraphLaplacian g₂ t p₂) :
    g₁ = g₂ ∧ p₁ = p₂ := by
  have hid := intrinsic_kernel_volume_identity ht hp₁ hp₂ hop
  have hp_rel : ∀ x : M, p₁ x = g₁.volumeRatio g₂ x * p₂ x := by
    intro x
    have hdiag := hid x x
    simpa only [intrinsicGaussianKernel_self, one_mul] using hdiag
  have hk_eq : intrinsicGaussianKernel g₁ t = intrinsicGaussianKernel g₂ t := by
    ext x y
    have hxy := hid x y
    rw [hp_rel y] at hxy
    have hpos : 0 < g₁.volumeRatio g₂ y * p₂ y :=
      mul_pos (g₁.volumeRatio_pos g₂ y) (hp₂ y)
    have hxy' :
        intrinsicGaussianKernel g₁ t x y * (g₁.volumeRatio g₂ y * p₂ y) =
          intrinsicGaussianKernel g₂ t x y * (g₁.volumeRatio g₂ y * p₂ y) := by
      linarith
    exact mul_right_cancel₀ hpos.ne' hxy'
  have _ : MetrizableSpace M := Manifold.metrizableSpace I M
  have hg : g₁ = g₂ :=
    distance_determines_metric ((intrinsicGaussianKernel_eq_iff_edist_eq ht).mp hk_eq)
  subst hg
  exact ⟨rfl, intrinsic_density_identifiable ht g₁ hp₁ hp₂ hop⟩

end IntrinsicIdentifiability

end Papers.arxiv_2601_19589
