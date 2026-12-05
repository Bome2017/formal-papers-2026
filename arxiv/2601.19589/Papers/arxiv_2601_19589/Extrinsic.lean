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
# Identifiability of Extrinsic Continuous Graph Laplacians

This module formalizes Section 3 (`\label{scn:extrinsic-GL}`) of arXiv:2601.19589:
1. For a fixed embedding `ι : M → ℝ^D` and bandwidth `t > 0`, the extrinsic continuous graph
   Laplace operator `L^{\mathrm{ext}}_{t,p}(g; ι)` uniquely identifies the sampling measure
   `m = p μ_g` (`extrinsic_identifies_measure`), and consequently identifies the Riemannian
   volume measure `μ_g` for fixed `p > 0` (`extrinsic_identifies_volume`) and the density `p`
   for fixed `g` (`extrinsic_identifies_density`).
2. When `g_i = ι_i^* ⟨·, ·⟩_{\mathbb{R}^D}` is induced by a `C^2` embedding `ι_i : M → ℝ^D`,
   `L^{\mathrm{ext}}_{t,p}(g_1; ι_1) = L^{\mathrm{ext}}_{t,p}(g_2; ι_2)` uniquely identifies all
   ambient pairwise distances `‖ι_1(x) - ι_1(y)‖ = ‖ι_2(x) - ι_2(y)‖` and the induced Riemannian
   metric `g_1 = g_2` (`extrinsic_induced_metric_identifiable`).
3. For a fixed embedding and induced metric, `L^{\mathrm{ext}}_{t,p}(g; ι)` uniquely identifies
   the positive density `p` (`extrinsic_fixed_embedding_identifies_density`), and jointly
   identifies `(g, μ_g, p)` when both `ι_i` and `p_i` vary
   (`extrinsic_joint_identifies_metric_and_density`).

## Main declarations

- `Papers.arxiv_2601_19589.extrinsic_identifies_measure`: `L^{\mathrm{ext}}_{t,p_1}(g_1; ι) =
  L^{\mathrm{ext}}_{t,p_2}(g_2; ι)` implies `p_1 μ_{g_1} = p_2 μ_{g_2}`.
- `Papers.arxiv_2601_19589.extrinsic_identifies_volume`: fixed `(t, ι, p)` identifies `μ_g`.
- `Papers.arxiv_2601_19589.extrinsic_identifies_density`: fixed `(t, ι, g)` identifies `p`.
- `Papers.arxiv_2601_19589.extrinsic_induced_metric_identifiable`: for induced metrics
  `g_i = ι_i^* ⟨·, ·⟩`, `L^{\mathrm{ext}}_{t,p}(g_1; ι_1) = L^{\mathrm{ext}}_{t,p}(g_2; ι_2)`
  implies `‖ι_1 x - ι_1 y‖ = ‖ι_2 x - ι_2 y‖` for all `x, y` and `g_1 = g_2`.
- `Papers.arxiv_2601_19589.extrinsic_fixed_embedding_identifies_density`: fixed `(t, ι)` with
  induced metric `g` identifies `p`.
- `Papers.arxiv_2601_19589.extrinsic_joint_identifies_metric_and_density`: for induced metrics
  `g_i = ι_i^* ⟨·, ·⟩`, `L^{\mathrm{ext}}_{t,p_1}(g_1; ι_1) = L^{\mathrm{ext}}_{t,p_2}(g_2; ι_2)`
  implies `‖ι_1 x - ι_1 y‖ = ‖ι_2 x - ι_2 y‖`, `g_1 = g_2`, `μ_{g_1} = μ_{g_2}`, and `p_1 = p_2`.

## Source correspondence

- `main.tex` (`arXiv:2601.19589`, Section 3):
  - `\label{thm:extrinsic_identifies_measure}`: `extrinsic_identifies_measure`.
  - `\label{cor:extrinsic_identifies_volume}`: `extrinsic_identifies_volume`.
  - `\label{cor:extrinsic_identifies_density}`: `extrinsic_identifies_density`.
  - `\label{thm:extrinsic_induced_metric_identifiable}`:
    `extrinsic_induced_metric_identifiable`.
  - `\label{thm:extrinsic_fixed_embedding_identifies_density}`:
    `extrinsic_fixed_embedding_identifies_density`.
  - `\label{thm:extrinsic_joint_identifies_metric_and_density}`:
    `extrinsic_joint_identifies_metric_and_density`.
-/

public section

open Bundle Filter Manifold MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

noncomputable section

namespace Papers.arxiv_2601_19589

/-! ### 1. Fixed-embedding identifiability of the sampling measure, volume, and density -/

section FixedEmbedding

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {n : ℕ∞ω}
  [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I 1 M]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

private lemma extrinsic_kernel_volume_identity {D : ℕ}
    {ι₁ ι₂ : M → EuclideanSpace ℝ (Fin D)} (hι₁ : Continuous ι₁) (hι₂ : Continuous ι₂)
    {g₁ g₂ : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)}
    {t : ℝ} (ht : 0 < t) {p₁ p₂ : C(M, ℝ)}
    (hp₁ : ∀ x : M, 0 < p₁ x) (hp₂ : ∀ x : M, 0 < p₂ x)
    (hop : extrinsicGraphLaplacian g₁ ι₁ hι₁ t p₁ = extrinsicGraphLaplacian g₂ ι₂ hι₂ t p₂)
    (x y : M) :
    extrinsicGaussianKernel ι₁ t x y * p₁ y =
      g₁.volumeRatio g₂ y * (extrinsicGaussianKernel ι₂ t x y * p₂ y) := by
  have hscale_pos : 0 < t ^ ((Module.finrank ℝ E : ℝ) / 2 + 1) := Real.rpow_pos_of_pos ht _
  have hdiff : ∀ f : C(M, ℝ),
      ∫ z, (f x - f z) * (extrinsicGaussianKernel ι₁ t x z * p₁ z) ∂g₁.volume =
        ∫ z, (f x - f z) * (extrinsicGaussianKernel ι₂ t x z * p₂ z) ∂g₂.volume := by
    intro f
    have hfx := congrArg (fun L : C(M, ℝ) →ₗ[ℝ] C(M, ℝ) ↦ L f x) hop
    simp only [extrinsicGraphLaplacian_apply] at hfx
    have hcancel := mul_left_cancel₀ (inv_ne_zero hscale_pos.ne') hfx
    simpa [mul_assoc, mul_left_comm, mul_comm] using hcancel
  let w₁ : M → ℝ := fun z ↦ extrinsicGaussianKernel ι₁ t x z * p₁ z
  let w₂ : M → ℝ := fun z ↦ extrinsicGaussianKernel ι₂ t x z * p₂ z
  have hw₁_cont : Continuous w₁ :=
    ((continuous_extrinsicGaussianKernel hι₁ t).comp (continuous_const.prodMk continuous_id)).mul
      p₁.continuous
  have hw₂_cont : Continuous w₂ :=
    ((continuous_extrinsicGaussianKernel hι₂ t).comp (continuous_const.prodMk continuous_id)).mul
      p₂.continuous
  have hw₁_nn : ∀ z, 0 ≤ w₁ z := fun z ↦
    mul_nonneg (extrinsicGaussianKernel_pos ι₁ t x z).le (hp₁ z).le
  have hw₂_nn : ∀ z, 0 ≤ w₂ z := fun z ↦
    mul_nonneg (extrinsicGaussianKernel_pos ι₂ t x z).le (hp₂ z).le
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

/-- **Theorem 3.1 (Extrinsic operator identifies the sampling measure `m = p μ_g`)**: for fixed
bandwidth `t > 0` and smooth embedding `ι : M → ℝ^D`, equality of
`L^{\mathrm{ext}}_{t,p_1}(g_1; ι) = L^{\mathrm{ext}}_{t,p_2}(g_2; ι)` on `C(M, ℝ)` implies
equality of the weighted sampling measures `p_1 μ_{g_1} = p_2 μ_{g_2}`. -/
theorem extrinsic_identifies_measure {D : ℕ} {m : ℕ∞ω}
    {t : ℝ} (ht : 0 < t)
    {ι : M → EuclideanSpace ℝ (Fin D)}
    (hι : IsSmoothEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) m ι)
    {g₁ g₂ : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)}
    {p₁ p₂ : C(M, ℝ)} (hp₁ : ∀ x : M, 0 < p₁ x) (hp₂ : ∀ x : M, 0 < p₂ x)
    (hop : extrinsicGraphLaplacian g₁ ι hι.contMDiff.continuous t p₁ =
      extrinsicGraphLaplacian g₂ ι hι.contMDiff.continuous t p₂) :
    g₁.volume.withDensity (fun y ↦ ENNReal.ofReal (p₁ y)) =
      g₂.volume.withDensity (fun y ↦ ENNReal.ofReal (p₂ y)) := by
  have hcont := hι.contMDiff.continuous
  have hid := extrinsic_kernel_volume_identity hcont hcont ht hp₁ hp₂ hop
  have hq_eq : ∀ y : M, p₁ y = g₁.volumeRatio g₂ y * p₂ y := by
    intro y
    have hy := hid y y
    simp only [extrinsicGaussianKernel_self, one_mul] at hy
    exact hy
  rw [g₁.volume_eq_withDensity_volumeRatio g₂,
    ← withDensity_mul _ (g₁.continuous_volumeRatio g₂).measurable.ennreal_ofReal
      p₂.continuous.measurable.ennreal_ofReal]
  refine withDensity_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only [Pi.mul_apply]
  rw [hq_eq y, ENNReal.ofReal_mul (g₁.volumeRatio_nonneg g₂ y)]

/-- **Corollary 3.2 (Fixed embedding and fixed density: extrinsic operator identifies volume)**:
for fixed `t > 0`, smooth embedding `ι`, and strictly positive continuous density `p`,
`L^{\mathrm{ext}}_{t,p}(g_1; ι) = L^{\mathrm{ext}}_{t,p}(g_2; ι)` implies `μ_{g_1} = μ_{g_2}`. -/
theorem extrinsic_identifies_volume {D : ℕ} {m : ℕ∞ω}
    {t : ℝ} (ht : 0 < t)
    {ι : M → EuclideanSpace ℝ (Fin D)}
    (hι : IsSmoothEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) m ι)
    {p : C(M, ℝ)} (hp : ∀ x : M, 0 < p x)
    {g₁ g₂ : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)}
    (hop : extrinsicGraphLaplacian g₁ ι hι.contMDiff.continuous t p =
      extrinsicGraphLaplacian g₂ ι hι.contMDiff.continuous t p) :
    g₁.volume = g₂.volume := by
  have hm := extrinsic_identifies_measure ht hι hp hp hop
  have hinv_meas : Measurable (fun y : M ↦ ENNReal.ofReal (p y)⁻¹) :=
    (p.continuous.inv₀ fun y ↦ (hp y).ne').measurable.ennreal_ofReal
  have hm' := congrArg (fun ν : Measure M ↦ ν.withDensity (fun y ↦ ENNReal.ofReal (p y)⁻¹)) hm
  rw [← withDensity_mul _ p.continuous.measurable.ennreal_ofReal hinv_meas,
    ← withDensity_mul _ p.continuous.measurable.ennreal_ofReal hinv_meas] at hm'
  have hone (ν : Measure M) :
      ν.withDensity ((fun y ↦ ENNReal.ofReal (p y)) * fun y ↦ ENNReal.ofReal (p y)⁻¹) = ν := by
    have hcongr :
        ν.withDensity ((fun y ↦ ENNReal.ofReal (p y)) * fun y ↦ ENNReal.ofReal (p y)⁻¹) =
          ν.withDensity (fun _ ↦ 1) := by
      refine withDensity_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      dsimp only [Pi.mul_apply]
      rw [← ENNReal.ofReal_mul (hp y).le, mul_inv_cancel₀ (hp y).ne', ENNReal.ofReal_one]
    have h1 : (fun _ : M ↦ (1 : ℝ≥0∞)) = 1 := rfl
    rw [hcongr, h1, withDensity_one]
  rwa [hone g₁.volume, hone g₂.volume] at hm'

/-- **Corollary 3.3 (Fixed embedding and fixed metric: extrinsic operator identifies density)**:
for fixed `t > 0`, smooth embedding `ι`, and metric `g`,
`L^{\mathrm{ext}}_{t,p_1}(g; ι) = L^{\mathrm{ext}}_{t,p_2}(g; ι)` implies `p_1 = p_2`. -/
theorem extrinsic_identifies_density {D : ℕ} {m : ℕ∞ω}
    {t : ℝ} (ht : 0 < t)
    {ι : M → EuclideanSpace ℝ (Fin D)}
    (hι : IsSmoothEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) m ι)
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    {p₁ p₂ : C(M, ℝ)} (hp₁ : ∀ x : M, 0 < p₁ x) (hp₂ : ∀ x : M, 0 < p₂ x)
    (hop : extrinsicGraphLaplacian g ι hι.contMDiff.continuous t p₁ =
      extrinsicGraphLaplacian g ι hι.contMDiff.continuous t p₂) :
    p₁ = p₂ := by
  ext x
  exact congrFun (eq_of_withDensity_ofReal_eq_of_isOpenPosMeasure p₁.continuous p₂.continuous
    (fun y ↦ (hp₁ y).le) (fun y ↦ (hp₂ y).le)
    (extrinsic_identifies_measure ht hι hp₁ hp₂ hop)) x

end FixedEmbedding

/-! ### 2. Embedding-induced metrics and joint identifiability -/

section InducedMetricIdentifiability

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {n : ℕ∞ω}
  [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I 1 M]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

omit [Nontrivial E] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- Step 3 of Theorem 3.6: if two differentiable maps `ι₁, ι₂ : M → ℝ^D` into Euclidean space
induce the same pairwise chord distances `‖ι₁ x - ι₁ y‖ = ‖ι₂ x - ι₂ y‖` for all `x, y ∈ M`, then
their pullback metrics on `M` coincide (`g₁ = g₂`). -/
private lemma inducedEuclideanMetric_eq_of_dist_eq {D : ℕ}
    {ι₁ ι₂ : M → EuclideanSpace ℝ (Fin D)}
    (hι₁_smooth : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) (n + 1) ι₁)
    (hι₁_inj : ∀ x : M, Function.Injective (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ι₁ x))
    (hι₂_smooth : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) (n + 1) ι₂)
    (hι₂_inj : ∀ x : M, Function.Injective (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ι₂ x))
    (hdist : ∀ x y : M, ‖ι₁ x - ι₁ y‖ = ‖ι₂ x - ι₂ y‖) :
    inducedEuclideanMetric ι₁ hι₁_smooth hι₁_inj =
      inducedEuclideanMetric ι₂ hι₂_smooth hι₂_inj := by
  have hnorm_diff (x₀ : M) (v : TangentSpace I x₀) :
      @norm (EuclideanSpace ℝ (Fin D)) _ (mvfderiv I ι₁ x₀ v) =
        @norm (EuclideanSpace ℝ (Fin D)) _ (mvfderiv I ι₂ x₀ v) := by
    let u : E := mvfderiv I (extChartAt I x₀) x₀ v
    let η : ℝ → E := fun s ↦ extChartAt I x₀ x₀ + s • u
    let ray : ℝ → M := (extChartAt I x₀).symm ∘ η
    have hη_deriv : HasDerivAt η u 0 :=
      (((hasDerivAt_id (0 : ℝ)).smul_const u).const_add (extChartAt I x₀ x₀)).congr_deriv
        (one_smul ℝ u)
    have hη0 : η 0 = extChartAt I x₀ x₀ := by simp [η]
    have hray_zero : ray 0 = x₀ := by
      simp only [ray, η, Function.comp_apply, zero_smul, add_zero]
      exact (extChartAt I x₀).left_inv (mem_extChartAt_source x₀)
    have hray_mfderiv (ι : M → EuclideanSpace ℝ (Fin D))
        (hι_diff : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ι x₀) :
        HasDerivAt (ι ∘ ray) (mvfderiv I ι x₀ v) 0 := by
      have h2 := hι_diff.hasMFDerivAt.2
      rw [← hη0] at h2
      have hderiv := h2.comp_hasDerivAt 0 hη_deriv
        (Filter.Eventually.of_forall fun _ ↦ by rw [I.range_eq_univ]; trivial)
      refine hderiv.congr_deriv ?_
      have hu_id : u = (tangentSpaceCastModel I x₀) v := by
        change mvfderiv I (extChartAt I x₀) x₀ v = (tangentSpaceCastModel I x₀) v
        rw [mvfderiv_apply_eq_mfderiv_apply (extChartAt I x₀) x₀ v, mfderiv_extChartAt_self]
        rfl
      rw [hu_id]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.symm_apply_apply]
      rfl
    have htend₁ := (hasDerivAt_iff_tendsto_slope_zero.mp
      (hray_mfderiv ι₁ (hι₁_smooth.mdifferentiable (by simp) x₀))).norm
    have htend₂ := (hasDerivAt_iff_tendsto_slope_zero.mp
      (hray_mfderiv ι₂ (hι₂_smooth.mdifferentiable (by simp) x₀))).norm
    have heq_slope :
        (fun s : ℝ ↦ ‖s⁻¹ • ((ι₁ ∘ ray) (0 + s) - (ι₁ ∘ ray) 0)‖) =
          fun s : ℝ ↦ ‖s⁻¹ • ((ι₂ ∘ ray) (0 + s) - (ι₂ ∘ ray) 0)‖ := by
      ext s
      simp only [Function.comp_apply, hray_zero, norm_smul, Real.norm_eq_abs,
        hdist (ray (0 + s)) x₀]
    rw [heq_slope] at htend₁
    exact tendsto_nhds_unique htend₁ htend₂
  refine ContMDiffRiemannianMetric.ext fun x₀ v w ↦ ?_
  simp only [inducedEuclideanMetric_inner]
  have hsq (u : TangentSpace I x₀) :
      inner ℝ (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ι₁ x₀ u)
        (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ι₁ x₀ u) =
      inner ℝ (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ι₂ x₀ u)
        (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ι₂ x₀ u) := by
    have hinner_eq (ι : M → EuclideanSpace ℝ (Fin D)) :
        inner ℝ (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ι x₀ u)
          (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ι x₀ u) =
        inner ℝ (mvfderiv I ι x₀ u) (mvfderiv I ι x₀ u) := rfl
    rw [hinner_eq ι₁, hinner_eq ι₂, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    exact congrArg (· ^ 2) (hnorm_diff x₀ u)
  have hpol₁ : 2 * inner ℝ (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ι₁ x₀ v)
      (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ι₁ x₀ w) =
      inner ℝ (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ι₁ x₀ (v + w))
        (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ι₁ x₀ (v + w)) -
      inner ℝ (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ι₁ x₀ v)
        (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ι₁ x₀ v) -
      inner ℝ (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ι₁ x₀ w)
        (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ι₁ x₀ w) := by
    rw [map_add, inner_add_left, inner_add_right, inner_add_right, real_inner_comm]
    ring
  have hpol₂ : 2 * inner ℝ (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ι₂ x₀ v)
      (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ι₂ x₀ w) =
      inner ℝ (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ι₂ x₀ (v + w))
        (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ι₂ x₀ (v + w)) -
      inner ℝ (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ι₂ x₀ v)
        (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ι₂ x₀ v) -
      inner ℝ (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ι₂ x₀ w)
        (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ι₂ x₀ w) := by
    rw [map_add, inner_add_left, inner_add_right, inner_add_right, real_inner_comm]
    ring
  rw [hsq (v + w), hsq v, hsq w] at hpol₁
  linarith

/-- **Theorem 3.6 (Extrinsic operator identifies the embedding-induced Riemannian metric)**:
for fixed bandwidth `t > 0`, strictly positive continuous density `p : C(M, ℝ)`, and `C^{n+1}`
embeddings `ι₁, ι₂ : M → ℝ^D` with induced metrics `g_i = ι_i^* ⟨·, ·⟩_{\mathbb{R}^D}`, equality
`L^{\mathrm{ext}}_{t,p}(g_1; ι_1) = L^{\mathrm{ext}}_{t,p}(g_2; ι_2)` on `C(M, ℝ)` implies
`‖ι_1(x) - ι_1(y)‖ = ‖ι_2(x) - ι_2(y)‖` for all `x, y ∈ M`, and consequently `g_1 = g_2`. -/
theorem extrinsic_induced_metric_identifiable {D : ℕ}
    {t : ℝ} (ht : 0 < t) {p : C(M, ℝ)} (hp : ∀ x : M, 0 < p x)
    {ι₁ ι₂ : M → EuclideanSpace ℝ (Fin D)}
    (hι₁ : IsSmoothEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) (n + 1) ι₁)
    (hι₂ : IsSmoothEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) (n + 1) ι₂)
    (hop :
      extrinsicGraphLaplacian
          (inducedEuclideanMetric ι₁ hι₁.contMDiff (hι₁.isImmersion.mfderiv_injective (by simp)))
          ι₁ hι₁.contMDiff.continuous t p =
        extrinsicGraphLaplacian
          (inducedEuclideanMetric ι₂ hι₂.contMDiff (hι₂.isImmersion.mfderiv_injective (by simp)))
          ι₂ hι₂.contMDiff.continuous t p) :
    (∀ x y : M, ‖ι₁ x - ι₁ y‖ = ‖ι₂ x - ι₂ y‖) ∧
      inducedEuclideanMetric ι₁ hι₁.contMDiff (hι₁.isImmersion.mfderiv_injective (by simp)) =
        inducedEuclideanMetric ι₂ hι₂.contMDiff
          (hι₂.isImmersion.mfderiv_injective (by simp)) := by
  let g₁ := inducedEuclideanMetric ι₁ hι₁.contMDiff (hι₁.isImmersion.mfderiv_injective (by simp))
  let g₂ := inducedEuclideanMetric ι₂ hι₂.contMDiff (hι₂.isImmersion.mfderiv_injective (by simp))
  have hid := extrinsic_kernel_volume_identity hι₁.contMDiff.continuous hι₂.contMDiff.continuous
    ht hp hp hop
  have hw_one : ∀ x : M, g₁.volumeRatio g₂ x = 1 := by
    intro x
    have hdiag := hid x x
    simp only [extrinsicGaussianKernel_self, one_mul] at hdiag
    exact mul_right_cancel₀ (hp x).ne' (hdiag.symm.trans (one_mul _).symm)
  have hdist : ∀ x y : M, ‖ι₁ x - ι₁ y‖ = ‖ι₂ x - ι₂ y‖ := by
    intro x y
    have hxy := hid x y
    rw [hw_one y, one_mul] at hxy
    have hk_eq : extrinsicGaussianKernel ι₁ t x y = extrinsicGaussianKernel ι₂ t x y :=
      mul_right_cancel₀ (hp y).ne' hxy
    simp only [extrinsicGaussianKernel_def] at hk_eq
    have hexp := Real.exp_injective hk_eq
    have hsq : ‖ι₁ x - ι₁ y‖ ^ 2 = ‖ι₂ x - ι₂ y‖ ^ 2 := by
      have hmul := congrArg (fun r ↦ -(r * t)) hexp
      field_simp [ht.ne'] at hmul
      linarith
    nlinarith [norm_nonneg (ι₁ x - ι₁ y), norm_nonneg (ι₂ x - ι₂ y)]
  exact ⟨hdist, inducedEuclideanMetric_eq_of_dist_eq
    hι₁.contMDiff (hι₁.isImmersion.mfderiv_injective (by simp))
    hι₂.contMDiff (hι₂.isImmersion.mfderiv_injective (by simp)) hdist⟩

omit [I.Boundaryless] in
/-- **Theorem 3.7 (Fixed embedding with induced metric: extrinsic operator identifies density)**:
for fixed `t > 0`, `C^{n+1}` embedding `ι : M → ℝ^D` with induced metric `g`, and strictly
positive continuous densities `p₁, p₂`,
`L^{\mathrm{ext}}_{t,p_1}(g; ι) = L^{\mathrm{ext}}_{t,p_2}(g; ι)` implies `p_1 = p_2`. -/
theorem extrinsic_fixed_embedding_identifies_density {D : ℕ}
    {t : ℝ} (ht : 0 < t)
    {ι : M → EuclideanSpace ℝ (Fin D)}
    (hι : IsSmoothEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) (n + 1) ι)
    {p₁ p₂ : C(M, ℝ)} (hp₁ : ∀ x : M, 0 < p₁ x) (hp₂ : ∀ x : M, 0 < p₂ x)
    (hop :
      extrinsicGraphLaplacian
          (inducedEuclideanMetric ι hι.contMDiff (hι.isImmersion.mfderiv_injective (by simp)))
          ι hι.contMDiff.continuous t p₁ =
        extrinsicGraphLaplacian
          (inducedEuclideanMetric ι hι.contMDiff (hι.isImmersion.mfderiv_injective (by simp)))
          ι hι.contMDiff.continuous t p₂) :
    p₁ = p₂ :=
  extrinsic_identifies_density ht hι
    (inducedEuclideanMetric ι hι.contMDiff (hι.isImmersion.mfderiv_injective (by simp)))
    hp₁ hp₂ hop

/-- **Theorem 3.8 (Extrinsic operator jointly identifies density and embedding-induced metric)**:
for fixed bandwidth `t > 0`, `C^{n+1}` embeddings `ι₁, ι₂ : M → ℝ^D` with induced metrics
`g_i = ι_i^* ⟨·, ·⟩_{\mathbb{R}^D}`, and strictly positive continuous densities `p₁, p₂`, equality
`L^{\mathrm{ext}}_{t,p_1}(g_1; ι_1) = L^{\mathrm{ext}}_{t,p_2}(g_2; ι_2)` on `C(M, ℝ)` implies
`‖ι_1(x) - ι_1(y)‖ = ‖ι_2(x) - ι_2(y)‖` for all `x, y ∈ M`, `g_1 = g_2`, `μ_{g_1} = μ_{g_2}`,
and `p_1 = p_2`. -/
theorem extrinsic_joint_identifies_metric_and_density {D : ℕ}
    {t : ℝ} (ht : 0 < t)
    {ι₁ ι₂ : M → EuclideanSpace ℝ (Fin D)}
    (hι₁ : IsSmoothEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) (n + 1) ι₁)
    (hι₂ : IsSmoothEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) (n + 1) ι₂)
    {p₁ p₂ : C(M, ℝ)} (hp₁ : ∀ x : M, 0 < p₁ x) (hp₂ : ∀ x : M, 0 < p₂ x)
    (hop :
      extrinsicGraphLaplacian
          (inducedEuclideanMetric ι₁ hι₁.contMDiff (hι₁.isImmersion.mfderiv_injective (by simp)))
          ι₁ hι₁.contMDiff.continuous t p₁ =
        extrinsicGraphLaplacian
          (inducedEuclideanMetric ι₂ hι₂.contMDiff (hι₂.isImmersion.mfderiv_injective (by simp)))
          ι₂ hι₂.contMDiff.continuous t p₂) :
    (∀ x y : M, ‖ι₁ x - ι₁ y‖ = ‖ι₂ x - ι₂ y‖) ∧
      (inducedEuclideanMetric ι₁ hι₁.contMDiff (hι₁.isImmersion.mfderiv_injective (by simp)) =
        inducedEuclideanMetric ι₂ hι₂.contMDiff
          (hι₂.isImmersion.mfderiv_injective (by simp))) ∧
      ((inducedEuclideanMetric ι₁ hι₁.contMDiff
          (hι₁.isImmersion.mfderiv_injective (by simp))).volume =
        (inducedEuclideanMetric ι₂ hι₂.contMDiff
          (hι₂.isImmersion.mfderiv_injective (by simp))).volume) ∧
      (p₁ = p₂) := by
  let g₁ := inducedEuclideanMetric ι₁ hι₁.contMDiff (hι₁.isImmersion.mfderiv_injective (by simp))
  let g₂ := inducedEuclideanMetric ι₂ hι₂.contMDiff (hι₂.isImmersion.mfderiv_injective (by simp))
  have hid := extrinsic_kernel_volume_identity hι₁.contMDiff.continuous hι₂.contMDiff.continuous
    ht hp₁ hp₂ hop
  have hp_rel : ∀ y : M, p₁ y = g₁.volumeRatio g₂ y * p₂ y := by
    intro y
    have hdiag := hid y y
    simp only [extrinsicGaussianKernel_self, one_mul] at hdiag
    exact hdiag
  have hdist : ∀ x y : M, ‖ι₁ x - ι₁ y‖ = ‖ι₂ x - ι₂ y‖ := by
    intro x y
    have hxy := hid x y
    rw [hp_rel y] at hxy
    have hpos : 0 < g₁.volumeRatio g₂ y * p₂ y :=
      mul_pos (g₁.volumeRatio_pos g₂ y) (hp₂ y)
    have hxy' :
        extrinsicGaussianKernel ι₁ t x y * (g₁.volumeRatio g₂ y * p₂ y) =
          extrinsicGaussianKernel ι₂ t x y * (g₁.volumeRatio g₂ y * p₂ y) := by
      linarith
    have hk_eq : extrinsicGaussianKernel ι₁ t x y = extrinsicGaussianKernel ι₂ t x y :=
      mul_right_cancel₀ hpos.ne' hxy'
    simp only [extrinsicGaussianKernel_def] at hk_eq
    have hexp := Real.exp_injective hk_eq
    have hsq : ‖ι₁ x - ι₁ y‖ ^ 2 = ‖ι₂ x - ι₂ y‖ ^ 2 := by
      have hmul := congrArg (fun r ↦ -(r * t)) hexp
      field_simp [ht.ne'] at hmul
      linarith
    nlinarith [norm_nonneg (ι₁ x - ι₁ y), norm_nonneg (ι₂ x - ι₂ y)]
  have hg : g₁ = g₂ := inducedEuclideanMetric_eq_of_dist_eq
    hι₁.contMDiff (hι₁.isImmersion.mfderiv_injective (by simp))
    hι₂.contMDiff (hι₂.isImmersion.mfderiv_injective (by simp)) hdist
  have hvol : g₁.volume = g₂.volume := congrArg ContMDiffRiemannianMetric.volume hg
  have hp_eq : p₁ = p₂ := by
    ext y
    have hratio : g₁.volumeRatio g₂ y = 1 := by
      rw [hg, g₂.volumeRatio_self]
    rw [hp_rel y, hratio, one_mul]
  exact ⟨hdist, hg, hvol, hp_eq⟩

end InducedMetricIdentifiability

end Papers.arxiv_2601_19589
