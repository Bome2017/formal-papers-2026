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

public import PaperLib.Geometry.RiemannianMetric.DistanceVolume
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import Mathlib.Topology.ContinuousMap.Algebra
public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic

import PaperLib.MeasureTheory.Measure.SignedRieszMarkov
import Mathlib.Topology.Metrizable.Uniformity

/-!
# Unnormalized Graph Laplace Operators and Measure Identification Reduction

This module formalizes the discrete and continuous unnormalized graph Laplace operators with
Gaussian kernels on a compact Riemannian manifold without boundary, in both the intrinsic
(geodesic distance) and extrinsic (ambient Euclidean embedding) settings, together with the
common operator-to-measure reduction step via the Riesz–Markov–Kakutani representation theorem.

## Main declarations

- `Papers.arxiv_2601_19589.discreteGraphLaplacian`: discrete unnormalized graph Laplace
  operator `L_{n,t}` for a sample `(X_j)_{j=1}^n` and distance `ℓ`.
- `Papers.arxiv_2601_19589.continuousGraphLaplacian`: continuous unnormalized graph Laplace
  operator `L_t` associated to a measure `μ`, density `p`, and distance `ℓ`.
- `Papers.arxiv_2601_19589.intrinsicGaussianKernel`,
  `Papers.arxiv_2601_19589.intrinsicGraphLaplacian`: intrinsic continuous graph Laplace
  operator `L^{(g)}_{t,p} : C(M, ℝ) →ₗ[ℝ] C(M, ℝ)` using geodesic distance `d_g`, together with
  `intrinsicGraphLaplacian_eq_continuousGraphLaplacian` linking it to `continuousGraphLaplacian`
  on connected manifolds.
- `Papers.arxiv_2601_19589.extrinsicGaussianKernel`,
  `Papers.arxiv_2601_19589.extrinsicGraphLaplacian`: extrinsic continuous graph Laplace
  operator `L^{\mathrm{ext}}_{t,p}(g; ι) : C(M, ℝ) →ₗ[ℝ] C(M, ℝ)` using ambient Euclidean
  distance `‖ι x - ι y‖`, together with `extrinsicGraphLaplacian_eq_continuousGraphLaplacian`
  linking it to `continuousGraphLaplacian`.
- `Papers.arxiv_2601_19589.inducedEuclideanMetric`: Riemannian metric `ι^* ⟨·, ·⟩_{\mathbb{R}^D}`
  induced by a `C^{n+1}` embedding `ι : M → EuclideanSpace ℝ (Fin D)`.
- `Papers.arxiv_2601_19589.weighted_measure_eq_of_diff_integral_eq`: common Step 1 reduction
  showing that equality of two unnormalized graph Laplace operators on `C(M, ℝ)` implies equality
  of the weighted kernel measures `w₁ dν₁ = w₂ dν₂` for every `x ∈ M`.

## Source correspondence

- `main.tex` (`arXiv:2601.19589`):
  - `\label{eq:discrete_GL}`: `discreteGraphLaplacian`.
  - `\label{eq:continuous_GL}`: `continuousGraphLaplacian`, `intrinsicGraphLaplacian`,
    `intrinsicGraphLaplacian_eq_continuousGraphLaplacian`,
    `extrinsicGraphLaplacian_eq_continuousGraphLaplacian`.
  - `\label{eq:extrinsic_L}`: `extrinsicGraphLaplacian`.
  - Step 1 of `\label{thm:intrinsic_metric_identifiable}` and
    `\label{thm:extrinsic_identifies_measure}`: `weighted_measure_eq_of_diff_integral_eq`.
-/

public section

open Bundle Filter Manifold MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

noncomputable section

namespace Papers.arxiv_2601_19589

/-! ### 1. Discrete and general continuous unnormalized graph Laplace operators -/

section GeneralOperators

variable {M : Type*}

/-- The discrete unnormalized graph Laplace operator `(L_{n,t} f)(x)` associated to a sample
`X : Fin n → M`, bandwidth `t > 0`, ambient dimension `d`, and distance function `ℓ : M → M → ℝ`:
`(L_{n,t} f)(x) = (n * t^(d / 2 + 1))⁻¹ * ∑ j, exp (-ℓ(x, X j)^2 / t) * (f x - f (X j))`. -/
def discreteGraphLaplacian {n : ℕ} (d : ℕ) (ℓ : M → M → ℝ) (t : ℝ) (X : Fin n → M)
    (f : M → ℝ) (x : M) : ℝ :=
  ((n : ℝ) * t ^ ((d : ℝ) / 2 + 1))⁻¹ *
    ∑ j : Fin n, Real.exp (-(ℓ x (X j)) ^ 2 / t) * (f x - f (X j))

/-- Unfolding lemma for `discreteGraphLaplacian`. -/
theorem discreteGraphLaplacian_def {n : ℕ} (d : ℕ) (ℓ : M → M → ℝ) (t : ℝ) (X : Fin n → M)
    (f : M → ℝ) (x : M) :
    discreteGraphLaplacian d ℓ t X f x =
      ((n : ℝ) * t ^ ((d : ℝ) / 2 + 1))⁻¹ *
        ∑ j : Fin n, Real.exp (-(ℓ x (X j)) ^ 2 / t) * (f x - f (X j)) := by
  rw [discreteGraphLaplacian]

/-- The discrete unnormalized graph Laplace operator annihilates constant functions. -/
@[simp]
theorem discreteGraphLaplacian_const {n : ℕ} (d : ℕ) (ℓ : M → M → ℝ) (t : ℝ) (X : Fin n → M)
    (c : ℝ) (x : M) :
    discreteGraphLaplacian d ℓ t X (fun _ ↦ c) x = 0 := by
  simp [discreteGraphLaplacian_def]

/-- Pointwise formula for the continuous unnormalized graph Laplace operator `(L_t f)(x)`
associated to a measure `μ`, density `p : M → ℝ`, distance `ℓ : M → M → ℝ`, bandwidth `t`, and
dimension `d`. -/
def continuousGraphLaplacian [MeasurableSpace M] (μ : Measure M) (d : ℕ) (ℓ : M → M → ℝ)
    (t : ℝ) (p : M → ℝ) (f : M → ℝ) (x : M) : ℝ :=
  (t ^ ((d : ℝ) / 2 + 1))⁻¹ *
    ∫ y, Real.exp (-(ℓ x y) ^ 2 / t) * (f x - f y) * p y ∂μ

/-- Unfolding lemma for `continuousGraphLaplacian`. -/
theorem continuousGraphLaplacian_def [MeasurableSpace M] (μ : Measure M) (d : ℕ)
    (ℓ : M → M → ℝ) (t : ℝ) (p : M → ℝ) (f : M → ℝ) (x : M) :
    continuousGraphLaplacian μ d ℓ t p f x =
      (t ^ ((d : ℝ) / 2 + 1))⁻¹ *
        ∫ y, Real.exp (-(ℓ x y) ^ 2 / t) * (f x - f y) * p y ∂μ := by
  rw [continuousGraphLaplacian]

/-- The continuous unnormalized graph Laplace operator annihilates constant functions. -/
@[simp]
theorem continuousGraphLaplacian_const [MeasurableSpace M] (μ : Measure M) (d : ℕ)
    (ℓ : M → M → ℝ) (t : ℝ) (p : M → ℝ) (c : ℝ) (x : M) :
    continuousGraphLaplacian μ d ℓ t p (fun _ ↦ c) x = 0 := by
  simp [continuousGraphLaplacian_def]

/-- The extrinsic Gaussian kernel `K_ι(x, y) = exp (-‖ι x - ι y‖^2 / t)` for a map `ι : M → F`
into a normed space `F`. -/
def extrinsicGaussianKernel {F : Type*} [NormedAddCommGroup F]
    (ι : M → F) (t : ℝ) (x y : M) : ℝ :=
  Real.exp (-(‖ι x - ι y‖ ^ 2) / t)

/-- Unfolding lemma for `extrinsicGaussianKernel`. -/
theorem extrinsicGaussianKernel_def {F : Type*} [NormedAddCommGroup F]
    (ι : M → F) (t : ℝ) (x y : M) :
    extrinsicGaussianKernel ι t x y = Real.exp (-(‖ι x - ι y‖ ^ 2) / t) := by
  rw [extrinsicGaussianKernel]

/-- On the diagonal `(x, x)`, the extrinsic Gaussian kernel equals `1`. -/
@[simp]
theorem extrinsicGaussianKernel_self {F : Type*} [NormedAddCommGroup F]
    (ι : M → F) (t : ℝ) (x : M) :
    extrinsicGaussianKernel ι t x x = 1 := by
  simp [extrinsicGaussianKernel_def]

/-- Strict positivity of `extrinsicGaussianKernel`. -/
theorem extrinsicGaussianKernel_pos {F : Type*} [NormedAddCommGroup F]
    (ι : M → F) (t : ℝ) (x y : M) :
    0 < extrinsicGaussianKernel ι t x y :=
  Real.exp_pos _

/-- Joint continuity of `extrinsicGaussianKernel ι t` on `M × M` when `ι` is continuous. -/
theorem continuous_extrinsicGaussianKernel [TopologicalSpace M] {F : Type*} [NormedAddCommGroup F]
    {ι : M → F} (hι : Continuous ι) (t : ℝ) :
    Continuous (fun q : M × M ↦ extrinsicGaussianKernel ι t q.1 q.2) := by
  unfold extrinsicGaussianKernel
  fun_prop

end GeneralOperators

/-! ### 2. Intrinsic kernels and induced Euclidean metrics -/

section IntrinsicKernel

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {n : ℕ∞ω}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- The intrinsic Gaussian kernel `K_g(x, y) = exp (-d_g(x, y)^2 / t)` on a Riemannian manifold,
extended by `0` when `x` and `y` lie in distinct connected components (`g.edist x y = ⊤`). -/
def intrinsicGaussianKernel
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    (t : ℝ) (x y : M) : ℝ :=
  if g.edist x y = ⊤ then 0 else Real.exp (-((g.edist x y).toReal ^ 2) / t)

/-- Unfolding lemma for `intrinsicGaussianKernel`. -/
theorem intrinsicGaussianKernel_def
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    (t : ℝ) (x y : M) :
    intrinsicGaussianKernel g t x y =
      if g.edist x y = ⊤ then 0 else Real.exp (-((g.edist x y).toReal ^ 2) / t) := by
  rw [intrinsicGaussianKernel]

/-- On the diagonal `(x, x)`, the intrinsic Gaussian kernel equals `1`. -/
@[simp]
theorem intrinsicGaussianKernel_self
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    (t : ℝ) (x : M) :
    intrinsicGaussianKernel g t x x = 1 := by
  simp [intrinsicGaussianKernel_def]

/-- Symmetry of the intrinsic Gaussian kernel in `(x, y)`. -/
theorem intrinsicGaussianKernel_comm
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    (t : ℝ) (x y : M) :
    intrinsicGaussianKernel g t x y = intrinsicGaussianKernel g t y x := by
  simp [intrinsicGaussianKernel_def, g.edist_comm x y]

/-- Nonnegativity of `intrinsicGaussianKernel`. -/
theorem intrinsicGaussianKernel_nonneg
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    (t : ℝ) (x y : M) :
    0 ≤ intrinsicGaussianKernel g t x y := by
  rw [intrinsicGaussianKernel_def]
  split_ifs
  · exact le_rfl
  · exact Real.exp_nonneg _

/-- Joint continuity of `intrinsicGaussianKernel g t` on `M × M`. -/
theorem continuous_intrinsicGaussianKernel
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) (t : ℝ) :
    Continuous (fun q : M × M ↦ intrinsicGaussianKernel g t q.1 q.2) := by
  have hclopen := g.isClopen_setOf_edist_lt_top
  have hcont_on : ContinuousOn
      (fun q : M × M ↦ Real.exp (-((g.edist q.1 q.2).toReal ^ 2) / t))
      {q : M × M | g.edist q.1 q.2 < ⊤} :=
    Real.continuous_exp.comp_continuousOn
      (((g.continuousOn_toReal_edist.pow 2).neg).div_const t)
  rw [continuous_iff_continuousAt]
  intro q
  by_cases hq : g.edist q.1 q.2 < ⊤
  · have hnhds : {p : M × M | g.edist p.1 p.2 < ⊤} ∈ 𝓝 q := hclopen.2.mem_nhds hq
    refine (hcont_on.continuousAt hnhds).congr ?_
    filter_upwards [hnhds] with p hp
    simp [intrinsicGaussianKernel_def, hp.ne]
  · have hnhds : {p : M × M | g.edist p.1 p.2 < ⊤}ᶜ ∈ 𝓝 q := hclopen.1.isOpen_compl.mem_nhds hq
    refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [hnhds] with p hp
    have hptop : g.edist p.1 p.2 = ⊤ := eq_top_iff.mpr (not_lt.mp hp)
    simp [intrinsicGaussianKernel_def, hptop]

/-- Equality of intrinsic Gaussian kernels for `t > 0` is equivalent to equality of the
Riemannian geodesic extended distances. -/
theorem intrinsicGaussianKernel_eq_iff_edist_eq
    {g₁ g₂ : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)}
    {t : ℝ} (ht : 0 < t) :
    intrinsicGaussianKernel g₁ t = intrinsicGaussianKernel g₂ t ↔ g₁.edist = g₂.edist := by
  refine ⟨fun hk ↦ ?_, fun hd ↦ by ext x y; simp [intrinsicGaussianKernel_def, hd]⟩
  ext x y
  have hxy : intrinsicGaussianKernel g₁ t x y = intrinsicGaussianKernel g₂ t x y :=
    congrFun (congrFun hk x) y
  rw [intrinsicGaussianKernel_def, intrinsicGaussianKernel_def] at hxy
  split_ifs at hxy with h1 h2 h2
  · exact h1.trans h2.symm
  · exact absurd hxy (ne_of_lt (Real.exp_pos _))
  · exact absurd hxy (ne_of_gt (Real.exp_pos _))
  · have hexp : -((g₁.edist x y).toReal ^ 2) / t = -((g₂.edist x y).toReal ^ 2) / t :=
      Real.exp_injective hxy
    have hsq : (g₁.edist x y).toReal ^ 2 = (g₂.edist x y).toReal ^ 2 := by
      have hmul := congrArg (fun r ↦ -(r * t)) hexp
      field_simp [ht.ne'] at hmul
      linarith
    have htoReal : (g₁.edist x y).toReal = (g₂.edist x y).toReal := by
      nlinarith [ENNReal.toReal_nonneg (a := g₁.edist x y),
        ENNReal.toReal_nonneg (a := g₂.edist x y)]
    rw [← ENNReal.ofReal_toReal h1, ← ENNReal.ofReal_toReal h2, htoReal]

/-- The Riemannian metric `ι^* ⟨·, ·⟩_{\mathbb{R}^D}` on `M` induced by a `C^{n+1}` immersion
`ι : M → EuclideanSpace ℝ (Fin D)`. -/
def inducedEuclideanMetric [FiniteDimensional ℝ E] {D : ℕ}
    (ι : M → EuclideanSpace ℝ (Fin D))
    (hι_smooth : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) (n + 1) ι)
    (hι_inj : ∀ x : M, Function.Injective (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ι x)) :
    ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x) :=
  ((riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin D))).ofLE (le_top : n ≤ ω)).pullback
    ι hι_smooth hι_inj

/-- Inner-product evaluation formula for `inducedEuclideanMetric`. -/
@[simp]
theorem inducedEuclideanMetric_inner [FiniteDimensional ℝ E] {D : ℕ}
    (ι : M → EuclideanSpace ℝ (Fin D))
    (hι_smooth : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) (n + 1) ι)
    (hι_inj : ∀ x : M, Function.Injective (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ι x))
    (x : M) (v w : TangentSpace I x) :
    (inducedEuclideanMetric ι hι_smooth hι_inj).inner x v w =
      inner ℝ (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ι x v)
        (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ι x w) := by
  rw [inducedEuclideanMetric, ContMDiffRiemannianMetric.pullback_inner,
    ContMDiffRiemannianMetric.ofLE_inner]
  rfl

end IntrinsicKernel

/-! ### 3. Continuous graph Laplace operators on `C(M, ℝ)` -/

section CompactOperators

/-- Continuity of the parametric integral `x ↦ c * ∫ y, K (x, y) * (f x - f y) * p y ∂μ` on a
compact topological space `M` with finite Borel measure `μ` and jointly continuous kernel `K`. -/
theorem continuous_kernelIntegral {M : Type*} [TopologicalSpace M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M]
    (μ : Measure M) [IsFiniteMeasure μ]
    {K : M × M → ℝ} (hK : Continuous K) (p f : C(M, ℝ)) (c : ℝ) :
    Continuous (fun x : M ↦ c * ∫ y, K (x, y) * (f x - f y) * p y ∂μ) := by
  refine continuous_const.mul ?_
  let F : M → M → ℝ := fun x y ↦ K (x, y) * (f x - f y) * p y
  have hF_joint : Continuous (fun q : M × M ↦ F q.1 q.2) :=
    (hK.mul ((f.continuous.comp continuous_fst).sub (f.continuous.comp continuous_snd))).mul
      (p.continuous.comp continuous_snd)
  have hFx_int (x : M) : Integrable (F x) μ :=
    (hF_joint.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [continuous_iff_continuousAt]
  intro x₀
  change Tendsto (fun x ↦ ∫ y, F x y ∂μ) (𝓝 x₀) (𝓝 (∫ y, F x₀ y ∂μ))
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ : ℝ := ε / (2 * (μ.real univ + 1))
  have hδ : 0 < δ := div_pos hε (by positivity)
  let N : Set (M × M) := {q : M × M | |F q.1 q.2 - F x₀ q.2| < δ}
  have hN_open : IsOpen N :=
    isOpen_lt
      (hF_joint.sub (hF_joint.comp (continuous_const.prodMk continuous_snd))).abs
      continuous_const
  have hsub : ({x₀} : Set M) ×ˢ (univ : Set M) ⊆ N := by
    rintro ⟨x, y⟩ ⟨hx, _⟩
    have hx' : x = x₀ := mem_singleton_iff.mp hx
    simpa [N, hx'] using hδ
  obtain ⟨U, V, hU_open, -, hx₀U, hV_univ, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hN_open hsub
  refine Filter.eventually_iff_exists_mem.mpr ⟨U, hU_open.mem_nhds (hx₀U rfl), fun x hxU ↦ ?_⟩
  rw [Real.dist_eq, ← integral_sub (hFx_int x) (hFx_int x₀)]
  calc
    |∫ y, (F x y - F x₀ y) ∂μ|
      ≤ ∫ y, |F x y - F x₀ y| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ _ : M, δ ∂μ :=
      integral_mono ((hFx_int x).sub (hFx_int x₀)).abs (integrable_const δ)
        fun y ↦ (hUV (mk_mem_prod hxU (hV_univ (mem_univ y)))).le
    _ = δ * μ.real univ := by simp [mul_comm]
    _ < ε := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [measureReal_nonneg (μ := μ) (s := univ)]

private lemma integrable_kernel_diff_mul {M : Type*} [TopologicalSpace M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] (μ : Measure M) [IsFiniteMeasure μ]
    {K : M → ℝ} (hK : Continuous K) (c : ℝ) (f p : C(M, ℝ)) :
    Integrable (fun y ↦ K y * (c - f y) * p y) μ := by
  have hc : Continuous (fun y ↦ K y * (c - f y) * p y) :=
    (hK.mul ((continuous_const (y := c)).sub f.continuous)).mul p.continuous
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Common construction of the continuous unnormalized graph Laplace operator on `C(M, ℝ)` for a
jointly continuous kernel `K : M × M → ℝ` and finite Borel measure `μ`. -/
@[expose]
def kernelGraphLaplacian {M : Type*} [TopologicalSpace M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] (μ : Measure M) [IsFiniteMeasure μ]
    (d : ℕ) (K : M × M → ℝ) (hK : Continuous K) (t : ℝ) (p : C(M, ℝ)) :
    C(M, ℝ) →ₗ[ℝ] C(M, ℝ) where
  toFun f :=
    ⟨fun x ↦ (t ^ ((d : ℝ) / 2 + 1))⁻¹ * ∫ y, K (x, y) * (f x - f y) * p y ∂μ,
      continuous_kernelIntegral μ hK p f _⟩
  map_add' f₁ f₂ := by
    ext x
    dsimp only [ContinuousMap.coe_mk]
    have hKx : Continuous (fun y ↦ K (x, y)) :=
      hK.comp (Continuous.prodMk continuous_const continuous_id)
    have hsum :
        (fun y ↦ K (x, y) * ((f₁ + f₂) x - (f₁ + f₂) y) * p y) =
          fun y ↦ K (x, y) * (f₁ x - f₁ y) * p y + K (x, y) * (f₂ x - f₂ y) * p y := by
      ext y; dsimp only [ContinuousMap.add_apply]; ring
    rw [hsum, integral_add
      (integrable_kernel_diff_mul μ hKx (f₁ x) f₁ p)
      (integrable_kernel_diff_mul μ hKx (f₂ x) f₂ p), mul_add]
    rfl
  map_smul' r f := by
    ext x
    dsimp only [ContinuousMap.coe_mk, ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply]
    have hsmul :
        (fun y ↦ K (x, y) * (r * f x - r * f y) * p y) =
          fun y ↦ r * (K (x, y) * (f x - f y) * p y) := by
      ext y; ring
    rw [hsmul, integral_const_mul]
    ring

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {n : ℕ∞ω}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- The continuous intrinsic graph Laplace operator `L^{(g)}_{t,p} : C(M, ℝ) →ₗ[ℝ] C(M, ℝ)` on a
compact Riemannian manifold `(M, g)`. -/
@[expose]
def intrinsicGraphLaplacian
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    (t : ℝ) (p : C(M, ℝ)) : C(M, ℝ) →ₗ[ℝ] C(M, ℝ) :=
  kernelGraphLaplacian g.volume (Module.finrank ℝ E)
    (fun q : M × M ↦ intrinsicGaussianKernel g t q.1 q.2)
    (continuous_intrinsicGaussianKernel g t) t p

/-- Pointwise evaluation formula for `intrinsicGraphLaplacian`. -/
@[simp]
theorem intrinsicGraphLaplacian_apply
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    (t : ℝ) (p f : C(M, ℝ)) (x : M) :
    intrinsicGraphLaplacian g t p f x =
      (t ^ ((Module.finrank ℝ E : ℝ) / 2 + 1))⁻¹ *
        ∫ y, intrinsicGaussianKernel g t x y * (f x - f y) * p y ∂g.volume :=
  rfl

/-- The continuous extrinsic graph Laplace operator `L^{\mathrm{ext}}_{t,p}(g; ι)` on a compact
Riemannian manifold `(M, g)` mapped into `EuclideanSpace ℝ (Fin D)` by a continuous map `ι`. -/
@[expose]
def extrinsicGraphLaplacian {D : ℕ}
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    (ι : M → EuclideanSpace ℝ (Fin D)) (hι : Continuous ι)
    (t : ℝ) (p : C(M, ℝ)) : C(M, ℝ) →ₗ[ℝ] C(M, ℝ) :=
  kernelGraphLaplacian g.volume (Module.finrank ℝ E)
    (fun q : M × M ↦ extrinsicGaussianKernel ι t q.1 q.2)
    (continuous_extrinsicGaussianKernel hι t) t p

/-- Pointwise evaluation formula for `extrinsicGraphLaplacian`. -/
@[simp]
theorem extrinsicGraphLaplacian_apply {D : ℕ}
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    (ι : M → EuclideanSpace ℝ (Fin D)) (hι : Continuous ι)
    (t : ℝ) (p f : C(M, ℝ)) (x : M) :
    extrinsicGraphLaplacian g ι hι t p f x =
      (t ^ ((Module.finrank ℝ E : ℝ) / 2 + 1))⁻¹ *
        ∫ y, extrinsicGaussianKernel ι t x y * (f x - f y) * p y ∂g.volume :=
  rfl

/-- On a connected compact Riemannian manifold `(M, g)`, `intrinsicGraphLaplacian` coincides
pointwise with `continuousGraphLaplacian` for the Riemannian volume `g.volume`, dimension
`Module.finrank ℝ E`, and geodesic distance `(g.edist · ·).toReal`. -/
theorem intrinsicGraphLaplacian_eq_continuousGraphLaplacian [ConnectedSpace M]
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    (t : ℝ) (p f : C(M, ℝ)) (x : M) :
    intrinsicGraphLaplacian g t p f x =
      continuousGraphLaplacian g.volume (Module.finrank ℝ E)
        (fun u v ↦ (g.edist u v).toReal) t p f x := by
  have huniv : {q : M × M | g.edist q.1 q.2 < ⊤} = Set.univ :=
    g.isClopen_setOf_edist_lt_top.eq_univ ⟨(x, x), by simp⟩
  have hker (y : M) :
      intrinsicGaussianKernel g t x y = Real.exp (-((g.edist x y).toReal ^ 2) / t) := by
    have hlt : g.edist x y < ⊤ := by
      have hmem : (x, y) ∈ ({q : M × M | g.edist q.1 q.2 < ⊤} : Set (M × M)) :=
        huniv ▸ Set.mem_univ (x, y)
      exact hmem
    simp [intrinsicGaussianKernel_def, hlt.ne]
  simp only [intrinsicGraphLaplacian_apply, continuousGraphLaplacian_def, hker]

/-- On a compact Riemannian manifold `(M, g)` mapped continuously into `EuclideanSpace ℝ (Fin D)`,
`extrinsicGraphLaplacian` coincides pointwise with `continuousGraphLaplacian` for the Riemannian
volume `g.volume`, dimension `Module.finrank ℝ E`, and ambient Euclidean distance
`‖ι · - ι ·‖`. -/
theorem extrinsicGraphLaplacian_eq_continuousGraphLaplacian {D : ℕ}
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    (ι : M → EuclideanSpace ℝ (Fin D)) (hι : Continuous ι)
    (t : ℝ) (p f : C(M, ℝ)) (x : M) :
    extrinsicGraphLaplacian g ι hι t p f x =
      continuousGraphLaplacian g.volume (Module.finrank ℝ E)
        (fun u v ↦ ‖ι u - ι v‖) t p f x := by
  simp only [extrinsicGraphLaplacian_apply, continuousGraphLaplacian_def,
    extrinsicGaussianKernel_def]

end CompactOperators

/-! ### 4. Riesz–Markov–Kakutani operator-to-measure reduction (Step 1) -/

section RieszReduction

private lemma integrable_cont_mul {M : Type*} [TopologicalSpace M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] {ν : Measure M} [IsFiniteMeasure ν]
    {h : M → ℝ} (hh : Continuous h) (f : C(M, ℝ)) :
    Integrable (fun y ↦ f y * h y) ν :=
  (f.continuous.mul hh).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma integral_withDensity_cont {M : Type*} [TopologicalSpace M]
    [MeasurableSpace M] [BorelSpace M] {ν : Measure M}
    {h : M → ℝ} (hh : Continuous h) (hh_nonneg : ∀ y, 0 ≤ h y) (f : C(M, ℝ)) :
    ∫ y, f y ∂(ν.withDensity fun y ↦ ENNReal.ofReal (h y)) = ∫ y, f y * h y ∂ν := by
  rw [integral_withDensity_eq_integral_toReal_smul hh.measurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (hh_nonneg y), smul_eq_mul, mul_comm]

private lemma isFiniteMeasure_withDensity_cont {M : Type*} [TopologicalSpace M] [CompactSpace M]
    [MeasurableSpace M] {ν : Measure M} [IsFiniteMeasure ν]
    {w : M → ℝ} (hw : Continuous w) :
    IsFiniteMeasure (ν.withDensity fun y ↦ ENNReal.ofReal (w y)) := by
  obtain ⟨B, hB⟩ := isCompact_univ.bddAbove_image hw.continuousOn
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ]
  have hle : ∀ y ∈ (Set.univ : Set M),
      ENNReal.ofReal (w y) ≤ ENNReal.ofReal (max B 0) := fun y _ ↦
    ENNReal.ofReal_le_ofReal ((hB ⟨y, mem_univ _, rfl⟩).trans (le_max_left B 0))
  refine (setLIntegral_mono' MeasurableSet.univ hle).trans_lt ?_
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ν _)

/-- **Common Step 1 reduction (Riesz–Markov–Kakutani + Dirac atomlessness)**: if two finite
atomless Borel measures `ν₁, ν₂` on a compact metrizable space `M` and nonnegative continuous weight
functions `w₁, w₂` produce the same difference-kernel integral
`∫ y, (f x - f y) * w₁ y ∂ν₁ = ∫ y, (f x - f y) * w₂ y ∂ν₂` for all `f ∈ C(M, ℝ)`, then the
weighted Borel measures `w₁ · ν₁` and `w₂ · ν₂` coincide. -/
theorem weighted_measure_eq_of_diff_integral_eq
    {M : Type*} [TopologicalSpace M] [MetrizableSpace M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M]
    {ν₁ ν₂ : Measure M} [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    [NullSingletonClass ν₁] [NullSingletonClass ν₂]
    {w₁ w₂ : M → ℝ} (hw₁ : Continuous w₁) (hw₂ : Continuous w₂)
    (hw₁_nn : ∀ y, 0 ≤ w₁ y) (hw₂_nn : ∀ y, 0 ≤ w₂ y) (x : M)
    (hdiff : ∀ f : C(M, ℝ),
      ∫ y, (f x - f y) * w₁ y ∂ν₁ = ∫ y, (f x - f y) * w₂ y ∂ν₂) :
    ν₁.withDensity (fun y ↦ ENNReal.ofReal (w₁ y)) =
      ν₂.withDensity (fun y ↦ ENNReal.ofReal (w₂ y)) := by
  let m₁ : Measure M := ν₁.withDensity (fun y ↦ ENNReal.ofReal (w₁ y))
  let m₂ : Measure M := ν₂.withDensity (fun y ↦ ENNReal.ofReal (w₂ y))
  have hm₁_fin : IsFiniteMeasure m₁ := isFiniteMeasure_withDensity_cont hw₁
  have hm₂_fin : IsFiniteMeasure m₂ := isFiniteMeasure_withDensity_cont hw₂
  have h1_int (f : C(M, ℝ)) :
      ∫ y, (f x - f y) * w₁ y ∂ν₁ = (∫ y, w₁ y ∂ν₁) * f x - ∫ y, f y ∂m₁ := by
    have ha : Integrable (fun _ : M ↦ f x * w₁ ‹_›) ν₁ := by
      simpa [mul_comm] using integrable_cont_mul hw₁ (ContinuousMap.const M (f x))
    have hb : Integrable (fun y ↦ f y * w₁ y) ν₁ := integrable_cont_mul hw₁ f
    have hsplit : (fun y ↦ (f x - f y) * w₁ y) = fun y ↦ f x * w₁ y - f y * w₁ y := by
      ext y; ring
    rw [hsplit, integral_sub ha hb, integral_const_mul, integral_withDensity_cont hw₁ hw₁_nn f,
      mul_comm (f x)]
  have h2_int (f : C(M, ℝ)) :
      ∫ y, (f x - f y) * w₂ y ∂ν₂ = (∫ y, w₂ y ∂ν₂) * f x - ∫ y, f y ∂m₂ := by
    have ha : Integrable (fun _ : M ↦ f x * w₂ ‹_›) ν₂ := by
      simpa [mul_comm] using integrable_cont_mul hw₂ (ContinuousMap.const M (f x))
    have hb : Integrable (fun y ↦ f y * w₂ y) ν₂ := integrable_cont_mul hw₂ f
    have hsplit : (fun y ↦ (f x - f y) * w₂ y) = fun y ↦ f x * w₂ y - f y * w₂ y := by
      ext y; ring
    rw [hsplit, integral_sub ha hb, integral_const_mul, integral_withDensity_cont hw₂ hw₂_nn f,
      mul_comm (f x)]
  let a : ℝ := (∫ y, w₁ y ∂ν₁) - (∫ y, w₂ y ∂ν₂)
  have hriesz_fun : ∀ f : C(M, ℝ), ∫ y, f y ∂m₁ - ∫ y, f y ∂m₂ = a * f x := by
    intro f
    have h := hdiff f
    rw [h1_int f, h2_int f] at h
    dsimp [a]
    linarith
  let m₀ : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  have hm₀_top :
      ‹TopologicalSpace M› = m₀.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace := by
    with_reducible_and_instances rfl
  let _ : MetricSpace M := m₀.replaceTopology hm₀_top
  let μ_lhs : RadonSignedMeasure M :=
    RadonSignedMeasure.ofMeasure m₁ - RadonSignedMeasure.ofMeasure m₂
  let μ_rhs : RadonSignedMeasure M := a • RadonSignedMeasure.dirac x
  have hdual : RadonSignedMeasure.toContinuousMapDual μ_lhs =
      RadonSignedMeasure.toContinuousMapDual μ_rhs := by
    ext f
    dsimp only [μ_lhs, μ_rhs]
    rw [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul,
      RadonSignedMeasure.toContinuousMapDual_ofMeasure,
      RadonSignedMeasure.toContinuousMapDual_ofMeasure,
      RadonSignedMeasure.toContinuousMapDual_dirac]
    exact hriesz_fun f
  have hmeas_eq : μ_lhs = μ_rhs := RadonSignedMeasure.toContinuousMapDual.injective hdual
  have hsing : μ_lhs {x} = μ_rhs {x} := congrArg (fun μ : RadonSignedMeasure M ↦ μ {x}) hmeas_eq
  have hm₁_sing : m₁ {x} = 0 := by
    rw [withDensity_apply _ (measurableSet_singleton x), lintegral_singleton]
    simp [measure_singleton]
  have hm₂_sing : m₂ {x} = 0 := by
    rw [withDensity_apply _ (measurableSet_singleton x), lintegral_singleton]
    simp [measure_singleton]
  have ha_zero : a = 0 := by
    dsimp only [μ_lhs, μ_rhs] at hsing
    rw [RadonSignedMeasure.sub_apply, RadonSignedMeasure.smul_apply,
      RadonSignedMeasure.ofMeasure_apply (measurableSet_singleton x),
      RadonSignedMeasure.ofMeasure_apply (measurableSet_singleton x),
      RadonSignedMeasure.dirac_apply x (measurableSet_singleton x)] at hsing
    simp [measureReal_def, hm₁_sing, hm₂_sing] at hsing
    exact hsing.symm
  have hμ_zero : μ_lhs = 0 := by
    rw [hmeas_eq]
    dsimp only [μ_rhs]
    rw [ha_zero, zero_smul]
  ext s hs
  have hs_eq : μ_lhs s = 0 := by rw [hμ_zero, RadonSignedMeasure.zero_apply]
  dsimp only [μ_lhs] at hs_eq
  rw [RadonSignedMeasure.sub_apply, RadonSignedMeasure.ofMeasure_apply hs,
    RadonSignedMeasure.ofMeasure_apply hs, sub_eq_zero, measureReal_def, measureReal_def] at hs_eq
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top m₁ s) (measure_ne_top m₂ s)).mp hs_eq

/-- If a Borel measure `ν` on a topological space `M` has full support (`IsOpenPosMeasure ν`)
and two nonnegative continuous functions `h₁, h₂ : M → ℝ` define the same weighted measure
`ν.withDensity (ENNReal.ofReal ∘ h₁) = ν.withDensity (ENNReal.ofReal ∘ h₂)`, then `h₁ = h₂`
pointwise everywhere on `M`. -/
theorem eq_of_withDensity_ofReal_eq_of_isOpenPosMeasure
    {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
    {ν : Measure M} [IsFiniteMeasure ν] [Measure.IsOpenPosMeasure ν]
    {h₁ h₂ : M → ℝ} (hh₁ : Continuous h₁) (hh₂ : Continuous h₂)
    (hh₁_nn : ∀ y, 0 ≤ h₁ y) (hh₂_nn : ∀ y, 0 ≤ h₂ y)
    (heq : ν.withDensity (fun y ↦ ENNReal.ofReal (h₁ y)) =
      ν.withDensity (fun y ↦ ENNReal.ofReal (h₂ y))) :
    h₁ = h₂ := by
  have hae : (fun y ↦ ENNReal.ofReal (h₁ y)) =ᵐ[ν] (fun y ↦ ENNReal.ofReal (h₂ y)) :=
    (withDensity_eq_iff_of_sigmaFinite hh₁.measurable.ennreal_ofReal.aemeasurable
      hh₂.measurable.ennreal_ofReal.aemeasurable).mp heq
  have hae_real : h₁ =ᵐ[ν] h₂ := by
    filter_upwards [hae] with y hy
    have h1 := congrArg ENNReal.toReal hy
    rwa [ENNReal.toReal_ofReal (hh₁_nn y), ENNReal.toReal_ofReal (hh₂_nn y)] at h1
  exact Continuous.ae_eq_iff_eq ν hh₁ hh₂ |>.mp hae_real

end RieszReduction

end Papers.arxiv_2601_19589
