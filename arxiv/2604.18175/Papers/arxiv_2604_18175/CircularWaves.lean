module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Moiola, Nicola Galante, Emile
   Parolin, "Trefftz methods with evanescent plane waves", arXiv:2604.18175,
   https://arxiv.org/abs/2604.18175. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2604_18175.EvanescentPlaneWaves
import PaperLib.Analysis.PlanarElasticScattering.AnalyticRegularity.Helmholtz
import PaperLib.Analysis.PlanarElasticScattering.HerglotzWave
import Mathlib.Algebra.Order.Chebyshev

/-!
# $H^1(B)$ Calculus and Lifted Planar Circular Wave Modes (`arXiv:2604.18175`, §2)

This module provides the Sobolev $H^1(B)$ calculus on the unit ball $B \subset \mathbb{R}^n$ and
the lifted planar circular Herglotz wave modes used to prove Theorem 1 of
Andrea Moiola, Nicola Galante, and Emile Parolin, *Trefftz methods with evanescent plane waves*,
`arXiv:2604.18175`:

1. **$H^1(B)$ norm and inner-product calculus**:
   - Linearity of `coordPartial` and `h1BallInner`, Cauchy--Schwarz (`abs_re_h1BallInner_le`),
     triangle inequalities (`h1BallNorm_add_le`, `h1BallNorm_sub_le`), and the approximation lower
     bound `one_sub_le_norm_h1BallInner_of_approx`.
   - $\ell^1$/$\ell^2$ coefficient comparison `coeffL1Norm_le_sqrt_mul_coeffNorm`, smoothness of
     `ppwCombo`, and strict positivity `h1BallNorm_ppw_pos`.
2. **Lifted planar circular wave modes**:
   - Orthogonal projection `proj2D`, 2D circular Herglotz waves `circularWave2D`, lifted modes
     `helmholtzMode`, and $H^1(B)$-normalized modes `normalizedHelmholtzMode`.
   - Exact Cartesian partial-derivative ladder identities, global Helmholtz solution property
     (`isHelmholtzSolution_helmholtzMode`, `isHelmholtzSolution_normalizedHelmholtzMode`), and
     strictly positive $H^1(B)$ norm (`h1BallNorm_helmholtzMode_pos`).

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2604_18175

open MeasureTheory Complex Filter InnerProductSpace Laplacian Set
open scoped RealInnerProductSpace Topology ContDiff

/-! ## §1. Elementary $H^1(B)$ Calculus, Energy Bounds, and PPW Properties -/

/-- Additivity of the $i$-th Cartesian partial derivative. -/
theorem coordPartial_add {n : ℕ} (i : Fin n) {u v : EuclideanSpace ℝ (Fin n) → ℂ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    coordPartial i (u + v) x = coordPartial i u x + coordPartial i v x := by
  rw [coordPartial_def, coordPartial_def, coordPartial_def, fderiv_add hu hv]
  rfl

/-- Subtractivity of the $i$-th Cartesian partial derivative. -/
theorem coordPartial_sub {n : ℕ} (i : Fin n) {u v : EuclideanSpace ℝ (Fin n) → ℂ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    coordPartial i (u - v) x = coordPartial i u x - coordPartial i v x := by
  rw [coordPartial_def, coordPartial_def, coordPartial_def, fderiv_sub hu hv]
  rfl

/-- Complex scalar homogeneity of the $i$-th Cartesian partial derivative. -/
theorem coordPartial_const_mul {n : ℕ} (i : Fin n) (c : ℂ)
    (u : EuclideanSpace ℝ (Fin n) → ℂ) (x : EuclideanSpace ℝ (Fin n)) :
    coordPartial i (fun y ↦ c * u y) x = c * coordPartial i u x := by
  have heq : (fun y ↦ c * u y) = c • u := rfl
  rw [coordPartial_def, coordPartial_def, heq]
  have h := congr_fun (fderiv_const_smul_field (𝕜 := ℝ) (f := u) c) x
  simpa using congr_arg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ ↦
    L (EuclideanSpace.single i 1)) h

/-- Finite additivity of the $i$-th Cartesian partial derivative. -/
theorem coordPartial_sum {n : ℕ} {ι : Type*} (s : Finset ι) (i : Fin n)
    {f : ι → EuclideanSpace ℝ (Fin n) → ℂ} {x : EuclideanSpace ℝ (Fin n)}
    (hf : ∀ p ∈ s, DifferentiableAt ℝ (f p) x) :
    coordPartial i (fun y ↦ ∑ p ∈ s, f p y) x = ∑ p ∈ s, coordPartial i (f p) x := by
  rw [coordPartial_def, fderiv_fun_sum hf]
  simp [coordPartial_def]

/-- Every continuous function on $\mathbb{R}^n$ is integrable on the open unit ball $B$. -/
theorem integrableOn_unitBall_of_continuous {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    {f : EuclideanSpace ℝ (Fin n) → E} (hf : Continuous f) :
    IntegrableOn f (unitBall n) volume := by
  rw [unitBall_def]
  exact (hf.continuousOn.integrableOn_compact
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).mono_set
    Metric.ball_subset_closedBall

private lemma continuous_sum_finset {ι X E : Type*} [TopologicalSpace X] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] (s : Finset ι) {f : ι → X → E}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integrable_sum_finset {ι X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] (s : Finset ι) {f : ι → X → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_finset {ι X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset ι) {f : ι → X → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    have hint_s := integrable_sum_finset s (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    rw [hfun, integral_add (hf a (Finset.mem_insert_self a s)) hint_s, Finset.sum_insert ha,
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

/-- Continuity of the $i$-th Cartesian partial derivative of a $C^1$ function. -/
theorem continuous_coordPartial_of_contDiff {n : ℕ} (i : Fin n)
    {u : EuclideanSpace ℝ (Fin n) → ℂ} (hu : ContDiff ℝ 1 u) :
    Continuous (coordPartial i u) := by
  have hcont : Continuous (fderiv ℝ u) := hu.continuous_fderiv (by simp)
  have heq : coordPartial i u =
      fun x ↦ (ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single i 1)) (fderiv ℝ u x) := by
    ext x; rw [coordPartial_def]; rfl
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single i 1)).continuous.comp hcont

/-- Continuity of the pointwise $H^1$ energy density for a $C^1$ function. -/
theorem continuous_h1PointwiseNormSq {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℂ}
    (hu : ContDiff ℝ 1 u) : Continuous (h1PointwiseNormSq u) := by
  have h1 : Continuous (fun x ↦ ‖u x‖ ^ 2) := (hu.continuous.norm).pow 2
  have h2 : Continuous (fun x ↦ ∑ i : Fin n, ‖coordPartial i u x‖ ^ 2) :=
    continuous_sum_finset _ fun i _ ↦ ((continuous_coordPartial_of_contDiff i hu).norm).pow 2
  have heq : h1PointwiseNormSq u =
      fun x ↦ ‖u x‖ ^ 2 + ∑ i : Fin n, ‖coordPartial i u x‖ ^ 2 := by
    ext x; exact h1PointwiseNormSq_def u x
  rw [heq]
  exact h1.add h2

/-- Continuity of the pointwise $H^1$ inner-product density for $C^1$ functions. -/
theorem continuous_h1PointwiseInner {n : ℕ} {u v : EuclideanSpace ℝ (Fin n) → ℂ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) : Continuous (h1PointwiseInner u v) := by
  have h1 : Continuous (fun x ↦ u x * starRingEnd ℂ (v x)) :=
    hu.continuous.mul (Complex.continuous_conj.comp hv.continuous)
  have h2 : Continuous (fun x ↦ ∑ i : Fin n,
      coordPartial i u x * starRingEnd ℂ (coordPartial i v x)) :=
    continuous_sum_finset _ fun i _ ↦
      (continuous_coordPartial_of_contDiff i hu).mul
        (Complex.continuous_conj.comp (continuous_coordPartial_of_contDiff i hv))
  have heq : h1PointwiseInner u v =
      fun x ↦ u x * starRingEnd ℂ (v x) +
        ∑ i : Fin n, coordPartial i u x * starRingEnd ℂ (coordPartial i v x) := by
    ext x; exact h1PointwiseInner_def u v x
  rw [heq]
  exact h1.add h2

/-- Pointwise nonnegativity of the $H^1$ energy density. -/
theorem h1PointwiseNormSq_nonneg {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℂ)
    (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ h1PointwiseNormSq u x := by
  rw [h1PointwiseNormSq_def]
  exact add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Nonnegativity of the squared $H^1(B)$ norm. -/
theorem h1BallNormSq_nonneg {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℂ) :
    0 ≤ h1BallNormSq u := by
  rw [h1BallNormSq_def]
  exact integral_nonneg fun x ↦ h1PointwiseNormSq_nonneg u x

/-- Nonnegativity of the $H^1(B)$ norm. -/
theorem h1BallNorm_nonneg {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℂ) :
    0 ≤ h1BallNorm u := by
  rw [h1BallNorm_def]; exact Real.sqrt_nonneg _

/-- The square of `h1BallNorm` equals `h1BallNormSq`. -/
theorem h1BallNorm_sq {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℂ) :
    h1BallNorm u ^ 2 = h1BallNormSq u := by
  rw [h1BallNorm_def, Real.sq_sqrt (h1BallNormSq_nonneg u)]

/-- Homogeneity of the squared $H^1(B)$ norm under complex scalar multiplication. -/
theorem h1BallNormSq_const_mul {n : ℕ} (c : ℂ) (u : EuclideanSpace ℝ (Fin n) → ℂ) :
    h1BallNormSq (fun x ↦ c * u x) = ‖c‖ ^ 2 * h1BallNormSq u := by
  rw [h1BallNormSq_def, h1BallNormSq_def, ← integral_const_mul]
  congr 1; ext x
  simp only [h1PointwiseNormSq_def, coordPartial_const_mul, norm_mul, mul_pow,
    ← Finset.mul_sum, mul_add]

/-- Homogeneity of the $H^1(B)$ norm under complex scalar multiplication. -/
theorem h1BallNorm_const_mul {n : ℕ} (c : ℂ) (u : EuclideanSpace ℝ (Fin n) → ℂ) :
    h1BallNorm (fun x ↦ c * u x) = ‖c‖ * h1BallNorm u := by
  rw [h1BallNorm_def, h1BallNormSq_const_mul, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (norm_nonneg _), h1BallNorm_def]

private lemma h1PointwiseInner_add_left {n : ℕ} {u₁ u₂ v : EuclideanSpace ℝ (Fin n) → ℂ}
    {x : EuclideanSpace ℝ (Fin n)} (hu₁ : DifferentiableAt ℝ u₁ x)
    (hu₂ : DifferentiableAt ℝ u₂ x) :
    h1PointwiseInner (u₁ + u₂) v x = h1PointwiseInner u₁ v x + h1PointwiseInner u₂ v x := by
  simp only [h1PointwiseInner_def, Pi.add_apply, coordPartial_add _ hu₁ hu₂, add_mul,
    Finset.sum_add_distrib]
  ring

private lemma h1PointwiseInner_sub_left {n : ℕ} {u₁ u₂ v : EuclideanSpace ℝ (Fin n) → ℂ}
    {x : EuclideanSpace ℝ (Fin n)} (hu₁ : DifferentiableAt ℝ u₁ x)
    (hu₂ : DifferentiableAt ℝ u₂ x) :
    h1PointwiseInner (u₁ - u₂) v x = h1PointwiseInner u₁ v x - h1PointwiseInner u₂ v x := by
  simp only [h1PointwiseInner_def, Pi.sub_apply, coordPartial_sub _ hu₁ hu₂, sub_mul,
    Finset.sum_sub_distrib]
  ring

private lemma h1PointwiseInner_const_mul_left {n : ℕ} (c : ℂ)
    (u v : EuclideanSpace ℝ (Fin n) → ℂ) (x : EuclideanSpace ℝ (Fin n)) :
    h1PointwiseInner (fun y ↦ c * u y) v x = c * h1PointwiseInner u v x := by
  simp only [h1PointwiseInner_def, coordPartial_const_mul, mul_assoc, ← Finset.mul_sum, mul_add]

private lemma h1PointwiseInner_self {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℂ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (h1PointwiseInner u u x).re = h1PointwiseNormSq u x := by
  simp only [h1PointwiseInner_def, h1PointwiseNormSq_def, Complex.add_re, Complex.re_sum]
  congr 1
  · rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- Left additivity of the $H^1(B)$ inner product on $C^1$ functions. -/
theorem h1BallInner_add_left {n : ℕ} {u₁ u₂ v : EuclideanSpace ℝ (Fin n) → ℂ}
    (hu₁ : ContDiff ℝ 1 u₁) (hu₂ : ContDiff ℝ 1 u₂) (hv : ContDiff ℝ 1 v) :
    h1BallInner (u₁ + u₂) v = h1BallInner u₁ v + h1BallInner u₂ v := by
  rw [h1BallInner_def, h1BallInner_def, h1BallInner_def,
    ← integral_add (integrableOn_unitBall_of_continuous (continuous_h1PointwiseInner hu₁ hv))
      (integrableOn_unitBall_of_continuous (continuous_h1PointwiseInner hu₂ hv))]
  congr 1; ext x
  exact h1PointwiseInner_add_left (hu₁.differentiable (by simp) x) (hu₂.differentiable (by simp) x)

/-- Left subtractivity of the $H^1(B)$ inner product on $C^1$ functions. -/
theorem h1BallInner_sub_left {n : ℕ} {u₁ u₂ v : EuclideanSpace ℝ (Fin n) → ℂ}
    (hu₁ : ContDiff ℝ 1 u₁) (hu₂ : ContDiff ℝ 1 u₂) (hv : ContDiff ℝ 1 v) :
    h1BallInner (u₁ - u₂) v = h1BallInner u₁ v - h1BallInner u₂ v := by
  rw [h1BallInner_def, h1BallInner_def, h1BallInner_def,
    ← integral_sub (integrableOn_unitBall_of_continuous (continuous_h1PointwiseInner hu₁ hv))
      (integrableOn_unitBall_of_continuous (continuous_h1PointwiseInner hu₂ hv))]
  congr 1; ext x
  exact h1PointwiseInner_sub_left (hu₁.differentiable (by simp) x) (hu₂.differentiable (by simp) x)

/-- Left complex homogeneity of the $H^1(B)$ inner product. -/
theorem h1BallInner_const_mul_left {n : ℕ} (c : ℂ) (u v : EuclideanSpace ℝ (Fin n) → ℂ) :
    h1BallInner (fun y ↦ c * u y) v = c * h1BallInner u v := by
  rw [h1BallInner_def, h1BallInner_def, ← integral_const_mul]
  congr 1; ext x
  exact h1PointwiseInner_const_mul_left c u v x

/-- Finite left additivity of the $H^1(B)$ inner product on $C^1$ functions. -/
theorem h1BallInner_sum_left {n : ℕ} {ι : Type*} (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin n) → ℂ} {v : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : ∀ p ∈ s, ContDiff ℝ 1 (f p)) (hv : ContDiff ℝ 1 v) :
    h1BallInner (fun y ↦ ∑ p ∈ s, f p y) v = ∑ p ∈ s, h1BallInner (f p) v := by
  rw [h1BallInner_def]
  have hint : ∀ p ∈ s, Integrable (h1PointwiseInner (f p) v) (volume.restrict (unitBall n)) :=
    fun p hp ↦ integrableOn_unitBall_of_continuous (continuous_h1PointwiseInner (hf p hp) hv)
  simp_rw [h1BallInner_def]
  rw [← integral_sum_finset s hint]
  congr 1; ext x
  simp only [h1PointwiseInner_def,
    coordPartial_sum s _ (fun p hp ↦ (hf p hp).differentiable (by simp) x),
    Finset.sum_mul, Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_comm

private lemma norm_sq_add_complex (a b : ℂ) :
    ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + 2 * (a * starRingEnd ℂ b).re + ‖b‖ ^ 2 := by
  have h1 : ‖a + b‖ ^ 2 = ((a + b) * starRingEnd ℂ (a + b)).re := by
    rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [h1, map_add, add_mul, mul_add, mul_add]
  have hba : (b * starRingEnd ℂ a).re = (a * starRingEnd ℂ b).re := by
    rw [← Complex.conj_re (a * starRingEnd ℂ b)]
    simp [map_mul, mul_comm]
  simp only [Complex.add_re, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re, hba]
  ring

private lemma h1BallNormSq_add_real_mul {n : ℕ} {u v : EuclideanSpace ℝ (Fin n) → ℂ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) (t : ℝ) :
    h1BallNormSq (fun x ↦ u x + (t : ℂ) * v x) =
      h1BallNormSq u + 2 * t * (h1BallInner u v).re + t ^ 2 * h1BallNormSq v := by
  have hre : (h1BallInner u v).re = ∫ x in unitBall n, (h1PointwiseInner u v x).re := by
    rw [h1BallInner_def]
    exact (Complex.reCLM.integral_comp_comm
      (integrableOn_unitBall_of_continuous (continuous_h1PointwiseInner hu hv))).symm
  have hint_u := integrableOn_unitBall_of_continuous (continuous_h1PointwiseNormSq hu)
  have hint_v := integrableOn_unitBall_of_continuous (continuous_h1PointwiseNormSq hv)
  have hint_uv : IntegrableOn (fun x ↦ (h1PointwiseInner u v x).re) (unitBall n) volume :=
    integrableOn_unitBall_of_continuous
      (Complex.continuous_re.comp (continuous_h1PointwiseInner hu hv))
  rw [h1BallNormSq_def, h1BallNormSq_def, h1BallNormSq_def, hre,
    ← integral_const_mul (2 * t), ← integral_const_mul (t ^ 2)]
  have hadd1 : (∫ x in unitBall n, h1PointwiseNormSq u x) +
      ∫ x in unitBall n, 2 * t * (h1PointwiseInner u v x).re =
      ∫ x in unitBall n, (h1PointwiseNormSq u x + 2 * t * (h1PointwiseInner u v x).re) :=
    (integral_add hint_u (hint_uv.const_mul (2 * t))).symm
  have hadd2 : (∫ x in unitBall n,
        (h1PointwiseNormSq u x + 2 * t * (h1PointwiseInner u v x).re)) +
      ∫ x in unitBall n, t ^ 2 * h1PointwiseNormSq v x =
      ∫ x in unitBall n,
        (h1PointwiseNormSq u x + 2 * t * (h1PointwiseInner u v x).re +
          t ^ 2 * h1PointwiseNormSq v x) :=
    (integral_add (hint_u.add (hint_uv.const_mul (2 * t))) (hint_v.const_mul (t ^ 2))).symm
  rw [hadd1, hadd2]
  congr 1; ext x
  have hdiff_u := hu.differentiable (by simp) x
  have hdiff_tv : DifferentiableAt ℝ (fun y ↦ (t : ℂ) * v y) x :=
    (hv.differentiable (by simp) x).const_mul (t : ℂ)
  have hpt : ∀ i : Fin n, coordPartial i (fun y ↦ u y + (t : ℂ) * v y) x =
      coordPartial i u x + (t : ℂ) * coordPartial i v x := fun i ↦ by
    have hfun : (fun y ↦ u y + (t : ℂ) * v y) = u + fun y ↦ (t : ℂ) * v y := rfl
    rw [hfun, coordPartial_add i hdiff_u hdiff_tv, coordPartial_const_mul]
  simp only [h1PointwiseNormSq_def, h1PointwiseInner_def, hpt, norm_sq_add_complex,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, Complex.add_re,
    Complex.re_sum, map_mul, Complex.conj_ofReal]
  have hmul : ∀ a b : ℂ, (a * ((t : ℂ) * starRingEnd ℂ b)).re = t * (a * starRingEnd ℂ b).re := by
    intro a b
    rw [show a * ((t : ℂ) * starRingEnd ℂ b) = (t : ℂ) * (a * starRingEnd ℂ b) by ring,
      Complex.re_ofReal_mul]
  simp_rw [hmul]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- Cauchy--Schwarz inequality for the real part of the $H^1(B)$ inner product. -/
theorem abs_re_h1BallInner_le {n : ℕ} {u v : EuclideanSpace ℝ (Fin n) → ℂ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) :
    |(h1BallInner u v).re| ≤ h1BallNorm u * h1BallNorm v := by
  have hquad : ∀ t : ℝ,
      0 ≤ h1BallNormSq v * (t * t) + (2 * (h1BallInner u v).re) * t + h1BallNormSq u := by
    intro t
    have h0 := h1BallNormSq_nonneg (fun x ↦ u x + (t : ℂ) * v x)
    rw [h1BallNormSq_add_real_mul hu hv t] at h0
    linarith
  have hdisc := discrim_le_zero hquad
  rw [discrim] at hdisc
  have hsq : ((h1BallInner u v).re) ^ 2 ≤ h1BallNormSq u * h1BallNormSq v := by linarith
  have hprod : h1BallNormSq u * h1BallNormSq v = (h1BallNorm u * h1BallNorm v) ^ 2 := by
    rw [mul_pow, h1BallNorm_sq, h1BallNorm_sq]
  rw [hprod] at hsq
  have hnn : 0 ≤ h1BallNorm u * h1BallNorm v :=
    mul_nonneg (h1BallNorm_nonneg u) (h1BallNorm_nonneg v)
  nlinarith [sq_abs (h1BallInner u v).re, abs_nonneg (h1BallInner u v).re]

/-- Triangle inequality for the $H^1(B)$ norm on $C^1$ functions. -/
theorem h1BallNorm_add_le {n : ℕ} {u v : EuclideanSpace ℝ (Fin n) → ℂ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) :
    h1BallNorm (u + v) ≤ h1BallNorm u + h1BallNorm v := by
  have heq : u + v = fun x ↦ u x + ((1 : ℝ) : ℂ) * v x := by ext x; simp
  have h1 : h1BallNormSq (u + v) =
      h1BallNormSq u + 2 * (h1BallInner u v).re + h1BallNormSq v := by
    rw [heq, h1BallNormSq_add_real_mul hu hv 1]
    ring
  have hcs := le_trans (le_abs_self _) (abs_re_h1BallInner_le hu hv)
  have hsq : h1BallNorm (u + v) ^ 2 ≤ (h1BallNorm u + h1BallNorm v) ^ 2 := by
    rw [h1BallNorm_sq, h1]
    nlinarith [h1BallNorm_sq u, h1BallNorm_sq v]
  nlinarith [h1BallNorm_nonneg (u + v), h1BallNorm_nonneg u, h1BallNorm_nonneg v]

/-- Difference triangle inequality for the $H^1(B)$ norm on $C^1$ functions. -/
theorem h1BallNorm_sub_le {n : ℕ} {u v : EuclideanSpace ℝ (Fin n) → ℂ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) :
    h1BallNorm (u - v) ≤ h1BallNorm u + h1BallNorm v := by
  have hneg : h1BallNorm (-v) = h1BallNorm v := by
    have heq : (-v : EuclideanSpace ℝ (Fin n) → ℂ) = fun x ↦ (-1 : ℂ) * v x := by ext x; simp
    rw [heq, h1BallNorm_const_mul]; simp
  rw [sub_eq_add_neg, ← hneg]
  exact h1BallNorm_add_le hu hv.neg

/-- Lower bound on $|\langle v, u \rangle_{H^1(B)}|$ from an $H^1(B)$ approximation of a
unit-norm function $u$. -/
theorem one_sub_le_norm_h1BallInner_of_approx {n : ℕ} {u v : EuclideanSpace ℝ (Fin n) → ℂ}
    {δ : ℝ} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) (hnorm : h1BallNorm u = 1)
    (happrox : h1BallNorm (u - v) ≤ δ) :
    1 - δ ≤ ‖h1BallInner v u‖ := by
  have hself : (h1BallInner u u).re = h1BallNormSq u := by
    rw [h1BallInner_def, h1BallNormSq_def]
    have hre : (∫ x in unitBall n, h1PointwiseInner u u x).re =
        ∫ x in unitBall n, (h1PointwiseInner u u x).re :=
      (Complex.reCLM.integral_comp_comm
        (integrableOn_unitBall_of_continuous (continuous_h1PointwiseInner hu hu))).symm
    rw [hre]
    congr 1; ext x; exact h1PointwiseInner_self u x
  have hsub : h1BallInner (u - v) u = h1BallInner u u - h1BallInner v u :=
    h1BallInner_sub_left hu hv hu
  have hcs : (h1BallInner (u - v) u).re ≤ δ := by
    calc (h1BallInner (u - v) u).re
        ≤ |(h1BallInner (u - v) u).re| := le_abs_self _
      _ ≤ h1BallNorm (u - v) * h1BallNorm u := abs_re_h1BallInner_le (hu.sub hv) hu
      _ ≤ δ * 1 := by rw [hnorm]; exact mul_le_mul_of_nonneg_right happrox zero_le_one
      _ = δ := mul_one δ
  have hu1 : h1BallNormSq u = 1 := by rw [← h1BallNorm_sq, hnorm]; norm_num
  have hre : 1 - δ ≤ (h1BallInner v u).re := by
    have h := congr_arg Complex.re hsub
    simp only [Complex.sub_re, hself, hu1] at h
    linarith
  exact le_trans hre (Complex.re_le_norm _)

/-- Cauchy--Schwarz comparison $\|\boldsymbol{\mu}\|_{\ell^1} \le \sqrt{P}
\|\boldsymbol{\mu}\|_{\mathbb{C}^P}$. -/
theorem coeffL1Norm_le_sqrt_mul_coeffNorm (P : ℕ) (μ : Fin P → ℂ) :
    coeffL1Norm P μ ≤ Real.sqrt (P : ℝ) * coeffNorm P μ := by
  rw [coeffL1Norm_def, coeffNorm_def]
  have hcs : (∑ p : Fin P, ‖μ p‖) ^ 2 ≤ (P : ℝ) * ∑ p : Fin P, ‖μ p‖ ^ 2 := by
    simpa [Finset.card_univ, Fintype.card_fin] using
      sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin P))) (f := fun p ↦ ‖μ p‖)
  have hnn_l : 0 ≤ ∑ p : Fin P, ‖μ p‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hnn_r : 0 ≤ ∑ p : Fin P, ‖μ p‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hprod_nn : 0 ≤ Real.sqrt (P : ℝ) * Real.sqrt (∑ p : Fin P, ‖μ p‖ ^ 2) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hsq : (∑ p : Fin P, ‖μ p‖) ^ 2 ≤
      (Real.sqrt (P : ℝ) * Real.sqrt (∑ p : Fin P, ‖μ p‖ ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg P), Real.sq_sqrt hnn_r]
    exact hcs
  nlinarith

/-- Every finite linear combination of propagative plane waves is smooth ($C^\infty$). -/
theorem contDiff_ppwCombo {n : ℕ} (κ : ℝ) (P : ℕ) (μ : Fin P → ℂ)
    (d : Fin P → EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ ⊤ (ppwCombo κ P μ d) := by
  have heq : ppwCombo κ P μ d = fun x ↦ ∑ p : Fin P, μ p * ppw κ (d p) x := by ext x; simp
  rw [heq]
  exact ContDiff.sum fun p _ ↦ contDiff_const.mul (contDiff_ppw κ (d p))

/-- Every propagative plane wave with unit direction has strictly positive $H^1(B)$ norm. -/
theorem h1BallNorm_ppw_pos {n : ℕ} (κ : ℝ) {d : EuclideanSpace ℝ (Fin n)}
    (hd : d ∈ unitSphere n) : 0 < h1BallNorm (ppw κ d) := by
  rw [h1BallNorm_def]
  apply Real.sqrt_pos.mpr
  rw [h1BallNormSq_def]
  have hpt : ∀ x : EuclideanSpace ℝ (Fin n), h1PointwiseNormSq (ppw κ d) x = 1 + κ ^ 2 := by
    intro x
    have h1 : ∑ i : Fin n, d i ^ 2 = 1 := by
      have h := (mem_unitSphere_iff d).mp hd
      have hsq : ‖d‖ ^ 2 = 1 := by rw [h]; norm_num
      rw [EuclideanSpace.norm_sq_eq] at hsq
      simpa [Real.norm_eq_abs, sq_abs] using hsq
    simp only [h1PointwiseNormSq_def, norm_ppw, one_pow, coordPartial_ppw, norm_mul,
      Complex.norm_I, one_mul, mul_one, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
      ← Finset.mul_sum, h1, mul_one]
  simp_rw [hpt]
  rw [setIntegral_const, smul_eq_mul]
  have hvol : 0 < volume.real (unitBall n) := by
    rw [Measure.real, unitBall_def]
    exact ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne'
      (measure_ball_lt_top.ne)
  positivity

/-! ## §2. Lifted Planar Circular Wave Modes -/

/-- Orthogonal coordinate projection from $\mathbb{R}^n$ ($n \ge 2$) onto the first two
coordinates $\mathbb{R}^2$. -/
noncomputable def proj2D {n : ℕ} (hn : 2 ≤ n) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 ![x ⟨0, by omega⟩, x ⟨1, by omega⟩]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp }

/-- First coordinate of `proj2D`. -/
theorem proj2D_apply_zero {n : ℕ} (hn : 2 ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    proj2D hn x 0 = x ⟨0, by omega⟩ := by rfl

/-- Second coordinate of `proj2D`. -/
theorem proj2D_apply_one {n : ℕ} (hn : 2 ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    proj2D hn x 1 = x ⟨1, by omega⟩ := by rfl

private lemma proj2D_single_zero {n : ℕ} (hn : 2 ≤ n) :
    proj2D hn (EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)) = Elasticity.planarBasis 0 := by
  ext j; fin_cases j <;> simp [proj2D_apply_zero, proj2D_apply_one]

private lemma proj2D_single_one {n : ℕ} (hn : 2 ≤ n) :
    proj2D hn (EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ)) = Elasticity.planarBasis 1 := by
  ext j; fin_cases j <;> simp [proj2D_apply_zero, proj2D_apply_one]

private lemma proj2D_single_of_ge_two {n : ℕ} (hn : 2 ≤ n) {i : Fin n} (hi : 2 ≤ i.1) :
    proj2D hn (EuclideanSpace.single i (1 : ℝ)) = 0 := by
  ext j
  fin_cases j
  · change proj2D hn (EuclideanSpace.single i (1 : ℝ)) 0 = 0
    rw [proj2D_apply_zero, PiLp.single_apply]
    simp [Fin.ext_iff, show (0 : ℕ) ≠ i.1 by omega]
  · change proj2D hn (EuclideanSpace.single i (1 : ℝ)) 1 = 0
    rw [proj2D_apply_one, PiLp.single_apply]
    simp [Fin.ext_iff, show (1 : ℕ) ≠ i.1 by omega]

/-- The $m$-th planar circular Herglotz wave
$u_m(\mathbf{y}) = \frac{1}{2\pi} \int_0^{2\pi} e^{i \kappa (y_0 \cos\theta + y_1 \sin\theta)}
e^{i m \theta}\,d\theta$ on $\mathbb{R}^2$. -/
noncomputable def circularWave2D (κ : ℝ) (m : ℤ) (y : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
    Elasticity.scalarHerglotzWave κ (fun θ ↦ Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))) y

/-- Integral formula for `circularWave2D` over $[0, 2\pi]$. -/
theorem circularWave2D_eq_integral (κ : ℝ) (m : ℤ) (y : EuclideanSpace ℝ (Fin 2)) :
    circularWave2D κ m y = ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (Complex.I * (κ : ℂ) *
          ((Real.cos θ * y 0 + Real.sin θ * y 1 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) := by
  rw [circularWave2D, Elasticity.scalarHerglotzWave_eq_integral_cos_sin]

private lemma integrableOn_exp_mode (m : ℤ) :
    IntegrableOn (fun θ : ℝ ↦ Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)))
      (Ioc 0 (2 * Real.pi)) volume :=
  (Complex.continuous_exp.comp
    (continuous_const.mul Complex.continuous_ofReal)).integrableOn_Ioc

/-- Every 2D circular Herglotz wave is smooth ($C^\infty$) on $\mathbb{R}^2$. -/
theorem contDiff_circularWave2D (κ : ℝ) (m : ℤ) : ContDiff ℝ ⊤ (circularWave2D κ m) := by
  exact contDiff_const.mul (Elasticity.contDiff_scalarHerglotzWave κ (integrableOn_exp_mode m) ⊤)

private lemma planarPartial_circularWave2D_zero (κ : ℝ) (m : ℤ)
    (y : EuclideanSpace ℝ (Fin 2)) :
    Elasticity.planarPartial 0 (circularWave2D κ m) y =
      Complex.I * (κ : ℂ) / 2 * (circularWave2D κ (m + 1) y + circularWave2D κ (m - 1) y) := by
  have hcos : ∀ θ : ℝ, ((Elasticity.unitCircleDir θ 0 : ℝ) : ℂ) *
      Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) =
      (2 : ℂ)⁻¹ * (Complex.exp (Complex.I * ((m + 1 : ℤ) : ℂ) * (θ : ℂ)) +
        Complex.exp (Complex.I * ((m - 1 : ℤ) : ℂ) * (θ : ℂ))) := fun θ ↦ by
    rw [Elasticity.unitCircleDir_zero_apply, Complex.ofReal_cos, Complex.cos]
    push_cast
    rw [show (Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-(θ : ℂ) * Complex.I)) / 2 *
          Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) =
        (2 : ℂ)⁻¹ * (Complex.exp ((θ : ℂ) * Complex.I) *
            Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) +
          Complex.exp (-(θ : ℂ) * Complex.I) *
            Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))) by ring]
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 2 <;> congr 1 <;> ring
  have h1 := Elasticity.planarPartial_const_mul 0 ((2 * Real.pi : ℝ) : ℂ)⁻¹
    (Elasticity.scalarHerglotzWave κ (fun θ ↦ Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)))) y
  rw [Elasticity.planarPartial_scalarHerglotzWave κ (integrableOn_exp_mode m) 0 y] at h1
  have h2 : Elasticity.scalarHerglotzWave κ
      (fun θ ↦ ((Elasticity.unitCircleDir θ 0 : ℝ) : ℂ) *
        Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))) y =
      (2 : ℂ)⁻¹ * (Elasticity.scalarHerglotzWave κ
          (fun θ ↦ Complex.exp (Complex.I * ((m + 1 : ℤ) : ℂ) * (θ : ℂ))) y +
        Elasticity.scalarHerglotzWave κ
          (fun θ ↦ Complex.exp (Complex.I * ((m - 1 : ℤ) : ℂ) * (θ : ℂ))) y) := by
    simp_rw [hcos]
    rw [Elasticity.scalarHerglotzWave_const_mul,
      Elasticity.scalarHerglotzWave_add κ (integrableOn_exp_mode (m + 1))
        (integrableOn_exp_mode (m - 1))]
  change Elasticity.planarPartial 0 (fun z ↦ ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
    Elasticity.scalarHerglotzWave κ (fun θ ↦ Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))) z) y = _
  rw [h1, h2]
  simp only [circularWave2D]
  ring

private lemma planarPartial_circularWave2D_one (κ : ℝ) (m : ℤ)
    (y : EuclideanSpace ℝ (Fin 2)) :
    Elasticity.planarPartial 1 (circularWave2D κ m) y =
      (κ : ℂ) / 2 * (circularWave2D κ (m + 1) y - circularWave2D κ (m - 1) y) := by
  have hsin : ∀ θ : ℝ, ((Elasticity.unitCircleDir θ 1 : ℝ) : ℂ) *
      Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) =
      (2 * Complex.I)⁻¹ * (Complex.exp (Complex.I * ((m + 1 : ℤ) : ℂ) * (θ : ℂ)) -
        Complex.exp (Complex.I * ((m - 1 : ℤ) : ℂ) * (θ : ℂ))) := fun θ ↦ by
    rw [Elasticity.unitCircleDir_one_apply, Complex.ofReal_sin, Complex.sin]
    push_cast
    have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
    have hmul : (Complex.exp (-(θ : ℂ) * Complex.I) - Complex.exp ((θ : ℂ) * Complex.I)) *
          Complex.I / 2 * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) =
        (2 * Complex.I)⁻¹ * (Complex.exp ((θ : ℂ) * Complex.I) *
            Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) -
          Complex.exp (-(θ : ℂ) * Complex.I) *
            Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))) := by
      field_simp [hI]
      ring_nf
      simp [Complex.I_sq]
    rw [hmul, ← Complex.exp_add, ← Complex.exp_add]
    congr 2 <;> congr 1 <;> ring
  have h1 := Elasticity.planarPartial_const_mul 1 ((2 * Real.pi : ℝ) : ℂ)⁻¹
    (Elasticity.scalarHerglotzWave κ (fun θ ↦ Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)))) y
  rw [Elasticity.planarPartial_scalarHerglotzWave κ (integrableOn_exp_mode m) 1 y] at h1
  have h2 : Elasticity.scalarHerglotzWave κ
      (fun θ ↦ ((Elasticity.unitCircleDir θ 1 : ℝ) : ℂ) *
        Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))) y =
      (2 * Complex.I)⁻¹ * (Elasticity.scalarHerglotzWave κ
          (fun θ ↦ Complex.exp (Complex.I * ((m + 1 : ℤ) : ℂ) * (θ : ℂ))) y -
        Elasticity.scalarHerglotzWave κ
          (fun θ ↦ Complex.exp (Complex.I * ((m - 1 : ℤ) : ℂ) * (θ : ℂ))) y) := by
    simp_rw [hsin]
    rw [Elasticity.scalarHerglotzWave_const_mul,
      Elasticity.scalarHerglotzWave_sub κ (integrableOn_exp_mode (m + 1))
        (integrableOn_exp_mode (m - 1))]
  change Elasticity.planarPartial 1 (fun z ↦ ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
    Elasticity.scalarHerglotzWave κ (fun θ ↦ Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))) z) y = _
  rw [h1, h2]
  simp only [circularWave2D]
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  field_simp [hI]

/-- The $m$-th lifted circular wave mode on $\mathbb{R}^n$ ($n \ge 2$), obtained by composing
`circularWave2D` with `proj2D`. -/
noncomputable def helmholtzMode {n : ℕ} (hn : 2 ≤ n) (κ : ℝ) (m : ℤ)
    (x : EuclideanSpace ℝ (Fin n)) : ℂ :=
  circularWave2D κ m (proj2D hn x)

/-- Defining equation of `helmholtzMode`. -/
theorem helmholtzMode_def {n : ℕ} (hn : 2 ≤ n) (κ : ℝ) (m : ℤ) (x : EuclideanSpace ℝ (Fin n)) :
    helmholtzMode hn κ m x = circularWave2D κ m (proj2D hn x) := by rfl

/-- Every lifted circular wave mode is smooth ($C^\infty$) on $\mathbb{R}^n$. -/
theorem contDiff_helmholtzMode {n : ℕ} (hn : 2 ≤ n) (κ : ℝ) (m : ℤ) :
    ContDiff ℝ ⊤ (helmholtzMode hn κ m) :=
  (contDiff_circularWave2D κ m).comp (proj2D hn).contDiff

private lemma coordPartial_comp_proj2D {n : ℕ} (hn : 2 ≤ n) {f : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hf : Differentiable ℝ f) (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    coordPartial i (fun y ↦ f (proj2D hn y)) x =
      fderiv ℝ f (proj2D hn x) (proj2D hn (EuclideanSpace.single i 1)) := by
  rw [coordPartial_def]
  have hc := fderiv_comp x (hf (proj2D hn x)) (proj2D hn).differentiableAt
  have hclm : fderiv ℝ (proj2D hn) x = proj2D hn := (proj2D hn).fderiv
  have hfun : (fun y ↦ f (proj2D hn y)) = f ∘ (proj2D hn) := rfl
  rw [hfun, hc, hclm]
  rfl

/-- First coordinate partial derivative of `helmholtzMode`. -/
theorem coordPartial_helmholtzMode_zero {n : ℕ} (hn : 2 ≤ n) (κ : ℝ) (m : ℤ)
    (x : EuclideanSpace ℝ (Fin n)) :
    coordPartial ⟨0, by omega⟩ (helmholtzMode hn κ m) x =
      Complex.I * (κ : ℂ) / 2 *
        (helmholtzMode hn κ (m + 1) x + helmholtzMode hn κ (m - 1) x) := by
  have hdiff : Differentiable ℝ (circularWave2D κ m) :=
    (contDiff_circularWave2D κ m).differentiable (by simp)
  have hfun : helmholtzMode hn κ m = fun y ↦ circularWave2D κ m (proj2D hn y) := rfl
  rw [hfun, coordPartial_comp_proj2D hn hdiff, proj2D_single_zero,
    ← Elasticity.planarPartial_def, planarPartial_circularWave2D_zero]
  rfl

/-- Second coordinate partial derivative of `helmholtzMode`. -/
theorem coordPartial_helmholtzMode_one {n : ℕ} (hn : 2 ≤ n) (κ : ℝ) (m : ℤ)
    (x : EuclideanSpace ℝ (Fin n)) :
    coordPartial ⟨1, by omega⟩ (helmholtzMode hn κ m) x =
      (κ : ℂ) / 2 * (helmholtzMode hn κ (m + 1) x - helmholtzMode hn κ (m - 1) x) := by
  have hdiff : Differentiable ℝ (circularWave2D κ m) :=
    (contDiff_circularWave2D κ m).differentiable (by simp)
  have hfun : helmholtzMode hn κ m = fun y ↦ circularWave2D κ m (proj2D hn y) := rfl
  rw [hfun, coordPartial_comp_proj2D hn hdiff, proj2D_single_one,
    ← Elasticity.planarPartial_def, planarPartial_circularWave2D_one]
  rfl

/-- Higher coordinate partial derivatives ($i \ge 2$) of `helmholtzMode` vanish identically. -/
theorem coordPartial_helmholtzMode_of_ge_two {n : ℕ} (hn : 2 ≤ n) (κ : ℝ) (m : ℤ)
    {i : Fin n} (hi : 2 ≤ i.1) (x : EuclideanSpace ℝ (Fin n)) :
    coordPartial i (helmholtzMode hn κ m) x = 0 := by
  have hdiff : Differentiable ℝ (circularWave2D κ m) :=
    (contDiff_circularWave2D κ m).differentiable (by simp)
  have hfun : helmholtzMode hn κ m = fun y ↦ circularWave2D κ m (proj2D hn y) := rfl
  rw [hfun, coordPartial_comp_proj2D hn hdiff, proj2D_single_of_ge_two hn hi, map_zero]

/-- Every lifted circular wave mode is a global smooth solution of the Helmholtz equation. -/
theorem isHelmholtzSolution_helmholtzMode {n : ℕ} (hn : 2 ≤ n) (κ : ℝ) (m : ℤ) :
    IsHelmholtzSolution κ (helmholtzMode hn κ m) := by
  rw [isHelmholtzSolution_iff]
  refine ⟨contDiff_helmholtzMode hn κ m, fun x ↦ ?_⟩
  rw [helmholtzOp_apply]
  have hdiff2 : DifferentiableAt ℝ (fderiv ℝ (helmholtzMode hn κ m)) x :=
    ((contDiff_helmholtzMode hn κ m).fderiv_right (m := 1) (by simp)).differentiable (by simp) x
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin n) ℝ) hdiff2]
  have hdiff_c : Differentiable ℝ (circularWave2D κ m) :=
    (contDiff_circularWave2D κ m).differentiable (by simp)
  have hdiff_p0 : Differentiable ℝ (Elasticity.planarPartial 0 (circularWave2D κ m)) := by
    have heq : Elasticity.planarPartial 0 (circularWave2D κ m) =
        fun y ↦ Complex.I * (κ : ℂ) / 2 *
          (circularWave2D κ (m + 1) y + circularWave2D κ (m - 1) y) := by
      ext y; exact planarPartial_circularWave2D_zero κ m y
    rw [heq]
    exact (((contDiff_circularWave2D κ (m + 1)).differentiable (by simp)).add
      ((contDiff_circularWave2D κ (m - 1)).differentiable (by simp))).const_mul _
  have hdiff_p1 : Differentiable ℝ (Elasticity.planarPartial 1 (circularWave2D κ m)) := by
    have heq : Elasticity.planarPartial 1 (circularWave2D κ m) =
        fun y ↦ (κ : ℂ) / 2 * (circularWave2D κ (m + 1) y - circularWave2D κ (m - 1) y) := by
      ext y; exact planarPartial_circularWave2D_one κ m y
    rw [heq]
    exact (((contDiff_circularWave2D κ (m + 1)).differentiable (by simp)).sub
      ((contDiff_circularWave2D κ (m - 1)).differentiable (by simp))).const_mul _
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have hzero_other : ∀ i : Fin n, i ∉ ({i0, i1} : Finset (Fin n)) →
      fderiv ℝ (fun y ↦ fderiv ℝ (helmholtzMode hn κ m) y (EuclideanSpace.basisFun (Fin n) ℝ i)) x
        (EuclideanSpace.basisFun (Fin n) ℝ i) = 0 := by
    intro i hi
    have hge : 2 ≤ i.1 := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or, i0, i1, Fin.ext_iff] at hi
      omega
    have hfun : (fun y ↦ fderiv ℝ (helmholtzMode hn κ m) y
        (EuclideanSpace.basisFun (Fin n) ℝ i)) = fun _ ↦ (0 : ℂ) := by
      ext y
      simpa [EuclideanSpace.basisFun_apply, coordPartial_def] using
        coordPartial_helmholtzMode_of_ge_two hn κ m hge y
    rw [hfun]; simp
  rw [← Finset.sum_subset (Finset.subset_univ ({i0, i1} : Finset (Fin n)))
      (fun i _ hi ↦ hzero_other i hi), Finset.sum_pair h01]
  have hmode : helmholtzMode hn κ m = fun y ↦ circularWave2D κ m (proj2D hn y) := rfl
  have ht0 : fderiv ℝ (fun y ↦ fderiv ℝ (helmholtzMode hn κ m) y
      (EuclideanSpace.basisFun (Fin n) ℝ i0)) x (EuclideanSpace.basisFun (Fin n) ℝ i0) =
      Elasticity.planarPartial 0 (Elasticity.planarPartial 0 (circularWave2D κ m))
        (proj2D hn x) := by
    have hfun : (fun y ↦ fderiv ℝ (helmholtzMode hn κ m) y
        (EuclideanSpace.basisFun (Fin n) ℝ i0)) =
        fun y ↦ Elasticity.planarPartial 0 (circularWave2D κ m) (proj2D hn y) := by
      ext y
      have h1 := coordPartial_comp_proj2D hn hdiff_c i0 y
      rw [← hmode, coordPartial_def, proj2D_single_zero, ← Elasticity.planarPartial_def] at h1
      simpa [EuclideanSpace.basisFun_apply] using h1
    rw [hfun]
    have h2 := coordPartial_comp_proj2D hn hdiff_p0 i0 x
    rw [coordPartial_def, proj2D_single_zero, ← Elasticity.planarPartial_def] at h2
    simpa [EuclideanSpace.basisFun_apply] using h2
  have ht1 : fderiv ℝ (fun y ↦ fderiv ℝ (helmholtzMode hn κ m) y
      (EuclideanSpace.basisFun (Fin n) ℝ i1)) x (EuclideanSpace.basisFun (Fin n) ℝ i1) =
      Elasticity.planarPartial 1 (Elasticity.planarPartial 1 (circularWave2D κ m))
        (proj2D hn x) := by
    have hfun : (fun y ↦ fderiv ℝ (helmholtzMode hn κ m) y
        (EuclideanSpace.basisFun (Fin n) ℝ i1)) =
        fun y ↦ Elasticity.planarPartial 1 (circularWave2D κ m) (proj2D hn y) := by
      ext y
      have h1 := coordPartial_comp_proj2D hn hdiff_c i1 y
      rw [← hmode, coordPartial_def, proj2D_single_one, ← Elasticity.planarPartial_def] at h1
      simpa [EuclideanSpace.basisFun_apply] using h1
    rw [hfun]
    have h2 := coordPartial_comp_proj2D hn hdiff_p1 i1 x
    rw [coordPartial_def, proj2D_single_one, ← Elasticity.planarPartial_def] at h2
    simpa [EuclideanSpace.basisFun_apply] using h2
  rw [ht0, ht1, ← Elasticity.planarScalarLaplacian_def]
  have hlap : Elasticity.planarScalarLaplacian (circularWave2D κ m) (proj2D hn x) =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * Elasticity.planarScalarLaplacian
        (Elasticity.scalarHerglotzWave κ (fun θ ↦ Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))))
        (proj2D hn x) := by
    simp only [Elasticity.planarScalarLaplacian_def]
    change Elasticity.planarPartial 0 (Elasticity.planarPartial 0 (fun y ↦
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ * Elasticity.scalarHerglotzWave κ _ y)) _ +
      Elasticity.planarPartial 1 (Elasticity.planarPartial 1 (fun y ↦
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ * Elasticity.scalarHerglotzWave κ _ y)) _ = _
    have hp0 : Elasticity.planarPartial 0 (fun y ↦
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ * Elasticity.scalarHerglotzWave κ
          (fun θ ↦ Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))) y) =
        fun y ↦ ((2 * Real.pi : ℝ) : ℂ)⁻¹ * Elasticity.planarPartial 0
          (Elasticity.scalarHerglotzWave κ
            (fun θ ↦ Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)))) y :=
      funext fun y ↦ Elasticity.planarPartial_const_mul 0 _ _ y
    have hp1 : Elasticity.planarPartial 1 (fun y ↦
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ * Elasticity.scalarHerglotzWave κ
          (fun θ ↦ Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))) y) =
        fun y ↦ ((2 * Real.pi : ℝ) : ℂ)⁻¹ * Elasticity.planarPartial 1
          (Elasticity.scalarHerglotzWave κ
            (fun θ ↦ Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)))) y :=
      funext fun y ↦ Elasticity.planarPartial_const_mul 1 _ _ y
    rw [hp0, hp1, Elasticity.planarPartial_const_mul, Elasticity.planarPartial_const_mul]
    ring
  rw [hlap, helmholtzMode, circularWave2D]
  have hhelm := Elasticity.helmholtz_scalarHerglotzWave κ (integrableOn_exp_mode m) (proj2D hn x)
  linear_combination ((2 * Real.pi : ℝ) : ℂ)⁻¹ * hhelm

/-- Every lifted circular wave mode has strictly positive $H^1(B)$ norm for $\kappa > 0$. -/
theorem h1BallNorm_helmholtzMode_pos {n : ℕ} (hn : 2 ≤ n) {κ : ℝ} (hκ : 0 < κ) (m : ℤ) :
    0 < h1BallNorm (helmholtzMode hn κ m) := by
  rw [h1BallNorm_def]
  apply Real.sqrt_pos.mpr
  rw [h1BallNormSq_def]
  have hne_ae : ¬ ((fun θ : ℝ ↦ Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))) =ᵐ[
      volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))] 0) := by
    intro hae
    have hzero : volume.restrict (Ioc (0 : ℝ) (2 * Real.pi)) Set.univ = 0 := by
      have hcompl : {θ : ℝ | Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) ≠ 0} = Set.univ :=
        Set.eq_univ_iff_forall.mpr fun θ ↦ Complex.exp_ne_zero _
      rw [← hcompl]
      exact measure_mono_null (fun θ hθ ↦ hθ) hae
    rw [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.ofReal_eq_zero] at hzero
    linarith [Real.pi_pos]
  have hnot_ball : ¬ ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2 : ℝ),
      Elasticity.scalarHerglotzWave κ (fun θ ↦ Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))) y = 0 :=
    fun h ↦ hne_ae ((Elasticity.scalarHerglotzWave_eqOn_zero_ball_iff hκ.ne'
      (integrableOn_exp_mode m) (by norm_num : (0 : ℝ) < 1 / 2)).mp h)
  push Not at hnot_ball
  rcases hnot_ball with ⟨y₀, hy₀_ball, hy₀_ne⟩
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let x₀ : EuclideanSpace ℝ (Fin n) :=
    y₀ 0 • EuclideanSpace.single i0 1 + y₀ 1 • EuclideanSpace.single i1 1
  have hproj_x₀ : proj2D hn x₀ = y₀ := by
    ext j
    fin_cases j
    · simp [x₀, proj2D_apply_zero, i0, i1]
    · simp [x₀, proj2D_apply_one, i0, i1]
  have hx₀_ball : x₀ ∈ unitBall n := by
    rw [mem_unitBall_iff]
    have hnorm_eq : ‖x₀‖ ^ 2 = ‖y₀‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
      have hzero : ∀ i : Fin n, i ∉ ({i0, i1} : Finset (Fin n)) → ‖x₀ i‖ ^ 2 = 0 := by
        intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        simp [x₀, hi.1, hi.2]
      rw [← Finset.sum_subset (Finset.subset_univ ({i0, i1} : Finset (Fin n)))
          (fun i _ hi ↦ hzero i hi), Finset.sum_pair h01]
      simp [x₀, i0, i1]
    have hy₀_lt : ‖y₀‖ < 1 / 2 := by simpa [Metric.mem_ball] using hy₀_ball
    nlinarith [norm_nonneg x₀, norm_nonneg y₀]
  have hf_cont : Continuous (h1PointwiseNormSq (helmholtzMode hn κ m)) :=
    continuous_h1PointwiseNormSq ((contDiff_helmholtzMode hn κ m).of_le (by simp))
  have hf_int : IntegrableOn (h1PointwiseNormSq (helmholtzMode hn κ m)) (unitBall n) volume :=
    integrableOn_unitBall_of_continuous hf_cont
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall (h1PointwiseNormSq_nonneg _)) hf_int]
  have hpos_x₀ : 0 < h1PointwiseNormSq (helmholtzMode hn κ m) x₀ := by
    rw [h1PointwiseNormSq_def]
    have hne_c : circularWave2D κ m y₀ ≠ 0 := by
      simp only [circularWave2D]
      refine mul_ne_zero (inv_ne_zero ?_) hy₀_ne
      exact Complex.ofReal_ne_zero.mpr (by positivity)
    have hne : helmholtzMode hn κ m x₀ ≠ 0 := by rw [helmholtzMode, hproj_x₀]; exact hne_c
    have hsq : 0 < ‖helmholtzMode hn κ m x₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
    linarith [Finset.sum_nonneg (s := Finset.univ)
      (f := fun i : Fin n ↦ ‖coordPartial i (helmholtzMode hn κ m) x₀‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _)]
  have hopen : IsOpen (Function.support (h1PointwiseNormSq (helmholtzMode hn κ m)) ∩ unitBall n) :=
    (hf_cont.isOpen_support).inter (by rw [unitBall_def]; exact Metric.isOpen_ball)
  exact hopen.measure_pos volume ⟨x₀, hpos_x₀.ne', hx₀_ball⟩

/-- The $H^1(B)$-normalized $m$-th lifted circular wave mode on $\mathbb{R}^n$ ($n \ge 2$). -/
noncomputable def normalizedHelmholtzMode {n : ℕ} (hn : 2 ≤ n) (κ : ℝ) (m : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ((h1BallNorm (helmholtzMode hn κ (m : ℤ)) : ℝ) : ℂ)⁻¹ * helmholtzMode hn κ (m : ℤ) x

/-- Defining equation of `normalizedHelmholtzMode`. -/
theorem normalizedHelmholtzMode_def {n : ℕ} (hn : 2 ≤ n) (κ : ℝ) (m : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) :
    normalizedHelmholtzMode hn κ m x =
      ((h1BallNorm (helmholtzMode hn κ (m : ℤ)) : ℝ) : ℂ)⁻¹ * helmholtzMode hn κ (m : ℤ) x := by
  rfl

/-- Every normalized circular wave mode is smooth ($C^\infty$) on $\mathbb{R}^n$. -/
theorem contDiff_normalizedHelmholtzMode {n : ℕ} (hn : 2 ≤ n) (κ : ℝ) (m : ℕ) :
    ContDiff ℝ ⊤ (normalizedHelmholtzMode hn κ m) :=
  contDiff_const.mul (contDiff_helmholtzMode hn κ (m : ℤ))

/-- Every normalized circular wave mode is a global smooth Helmholtz solution. -/
theorem isHelmholtzSolution_normalizedHelmholtzMode {n : ℕ} (hn : 2 ≤ n) (κ : ℝ) (m : ℕ) :
    IsHelmholtzSolution κ (normalizedHelmholtzMode hn κ m) := by
  have heq : normalizedHelmholtzMode hn κ m =
      fun x ↦ ((h1BallNorm (helmholtzMode hn κ (m : ℤ)) : ℝ) : ℂ)⁻¹ *
        helmholtzMode hn κ (m : ℤ) x := rfl
  rw [heq]
  exact isHelmholtzSolution_const_mul _ (isHelmholtzSolution_helmholtzMode hn κ (m : ℤ))

/-- Every normalized circular wave mode has unit $H^1(B)$ norm for $\kappa > 0$. -/
theorem h1BallNorm_normalizedHelmholtzMode {n : ℕ} (hn : 2 ≤ n) {κ : ℝ} (hκ : 0 < κ)
    (m : ℕ) : h1BallNorm (normalizedHelmholtzMode hn κ m) = 1 := by
  have hpos := h1BallNorm_helmholtzMode_pos hn hκ (m : ℤ)
  have hfun : normalizedHelmholtzMode hn κ m =
      fun x ↦ ((h1BallNorm (helmholtzMode hn κ (m : ℤ)) : ℝ) : ℂ)⁻¹ *
        helmholtzMode hn κ (m : ℤ) x := rfl
  rw [hfun, h1BallNorm_const_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg hpos.le, inv_mul_cancel₀ hpos.ne']

end Papers.arxiv_2604_18175
