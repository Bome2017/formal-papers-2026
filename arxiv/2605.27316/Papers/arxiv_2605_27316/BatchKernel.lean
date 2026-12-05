module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kukyoung Jang, Taehyun Cho, Junrui Zhang,
   Ping Xu, Kyungjae Lee, "Probabilistic Smoothing with Ratio-Monotone Transforms for Global
   Optimization", arXiv:2605.27316 (v1), https://arxiv.org/abs/2605.27316. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_27316.ObjectiveSmoothness
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.Probability.Kernel.WithDensity

import Mathlib.MeasureTheory.Integral.Pi

/-!
# Batch Smoothing Kernel, Smoothness Constants, and Monte Carlo Score Moments

This module formalizes the i.i.d. `B`-sample batch product measure and conditional Markov kernel
`batchKernel`, objective boundedness and measurability of `truncObj`, anisotropic and isotropic
gradient Lipschitz constants (`lem:lip_grad_GNs`, `eq:Ltheta-dimwise`), and exact unbiasedness,
variance decomposition, and second-moment bounds for `mcScoreEstimator` (`lem:mc_second_moment`)
in `arXiv:2605.27316v1`. All results are proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2605.27316».batchMeasure`, `Papers.«arxiv-2605.27316».batchDensity`,
  `Papers.«arxiv-2605.27316».batchKernel`, `Papers.«arxiv-2605.27316».batchKernel_apply_eq`,
  `Papers.«arxiv-2605.27316».isMarkovKernel_batchKernel`: i.i.d. `B`-sample product measure and
  Markov kernel.
- `Papers.«arxiv-2605.27316».measurable_truncObj`,
  `Papers.«arxiv-2605.27316».g_bounds_of_globalMax`,
  `Papers.«arxiv-2605.27316».smoothedObj_bounds`: truncated objective measurability and bounds.
- `Papers.«arxiv-2605.27316».lem_lip_grad_aniso`, `Papers.«arxiv-2605.27316».lem_lip_grad_GNs`:
  anisotropic and isotropic `TauCeti.HasLipschitzGrad` smoothness witnesses.
- `Papers.«arxiv-2605.27316».integrable_norm_sq_scoreVec_prodKernelMeasure`,
  `Papers.«arxiv-2605.27316».integrable_truncObj_smul_scoreVec`,
  `Papers.«arxiv-2605.27316».integral_truncObj_smul_scoreVec_eq`,
  `Papers.«arxiv-2605.27316».integral_mcScoreEstimator`,
  `Papers.«arxiv-2605.27316».integral_norm_sq_mcScoreEstimator_eq`,
  `Papers.«arxiv-2605.27316».integral_norm_sq_mcScoreEstimator_sub_le`,
  `Papers.«arxiv-2605.27316».lem_mc_second_moment_aniso`,
  `Papers.«arxiv-2605.27316».lem_mc_second_moment`,
  `Papers.«arxiv-2605.27316».measurable_mcScoreEstimator`: score-estimator integrability,
  unbiasedness, variance decomposition, and uniform second-moment bounds.

## Source correspondence

- `arXiv:2605.27316v1`, Section 4 (`\label{lem:lip_grad_GNs}`, `\label{lem:mc_second_moment}`,
  `\label{eq:Ltheta-dimwise}`) and Appendix B.3–B.4 (`\label{app:lip_grad_GNs}`,
  `\label{app:mc_second_moment}`, `\label{app:dimwise-rate}`).
-/

public section

namespace Papers.arxiv_2605_27316

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators RealInnerProductSpace Topology ENNReal

section BatchMeasureAndBounds

/-- Product measure of `B` i.i.d. samples from `prodKernelMeasure d p μ σ`. -/
noncomputable def batchMeasure (d B : ℕ) (p : ℝ → ℝ) (μ : EuclideanSpace ℝ (Fin d))
    (σ : Fin d → ℝ) : Measure (Fin B → EuclideanSpace ℝ (Fin d)) :=
  Measure.pi fun _ : Fin B ↦ prodKernelMeasure d p μ σ

lemma batchMeasure_def (d B : ℕ) (p : ℝ → ℝ) (μ : EuclideanSpace ℝ (Fin d)) (σ : Fin d → ℝ) :
    batchMeasure d B p μ σ = Measure.pi fun _ : Fin B ↦ prodKernelMeasure d p μ σ := by rfl

/-- Joint product density `(μ, X) ↦ ∏ k, ENNReal.ofReal (prodKernel d p μ σ (X k))`. -/
noncomputable def batchDensity (d B : ℕ) (p : ℝ → ℝ) (σ : Fin d → ℝ)
    (μ : EuclideanSpace ℝ (Fin d)) (X : Fin B → EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ∏ k : Fin B, ENNReal.ofReal (prodKernel d p μ σ (X k))

lemma batchDensity_def (d B : ℕ) (p : ℝ → ℝ) (σ : Fin d → ℝ)
    (μ : EuclideanSpace ℝ (Fin d)) (X : Fin B → EuclideanSpace ℝ (Fin d)) :
    batchDensity d B p σ μ X = ∏ k : Fin B, ENNReal.ofReal (prodKernel d p μ σ (X k)) := by rfl

/-- Conditional batch sampling kernel `μ ↦ batchMeasure d B p μ σ`. -/
noncomputable def batchKernel (d B : ℕ) (p : ℝ → ℝ) (σ : Fin d → ℝ) :
    ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin d)) (Fin B → EuclideanSpace ℝ (Fin d)) :=
  ProbabilityTheory.Kernel.withDensity
    (ProbabilityTheory.Kernel.const _
      (Measure.pi fun _ : Fin B ↦ (volume : Measure (EuclideanSpace ℝ (Fin d)))))
    (batchDensity d B p σ)

private lemma continuous_prodKernel_pair {d : ℕ} {p : ℝ → ℝ} (hp : Continuous p)
    (σ : Fin d → ℝ) :
    Continuous (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      prodKernel d p z.1 σ z.2) := by
  have hfun : (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      prodKernel d p z.1 σ z.2) =
      fun z ↦ ∏ i : Fin d, (σ i)⁻¹ * p ((z.2 i - z.1 i) / σ i) :=
    funext fun z ↦ prodKernel_def d p z.1 σ z.2
  rw [hfun]
  refine continuous_finsetProd _ fun i _ ↦ continuous_const.mul ?_
  have h2 : Continuous (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ z.2 i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp continuous_snd
  have h1 : Continuous (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ z.1 i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp continuous_fst
  exact hp.comp ((h2.sub h1).div_const _)

private lemma measurable_batchDensity {d B : ℕ} {p : ℝ → ℝ} (hp : Continuous p)
    (σ : Fin d → ℝ) : Measurable (Function.uncurry (batchDensity d B p σ)) := by
  rw [show Function.uncurry (batchDensity d B p σ) =
      fun z : EuclideanSpace ℝ (Fin d) × (Fin B → EuclideanSpace ℝ (Fin d)) ↦
        ∏ k : Fin B, ENNReal.ofReal (prodKernel d p z.1 σ (z.2 k)) from
    funext fun z ↦ batchDensity_def d B p σ z.1 z.2]
  refine Finset.measurable_prod Finset.univ fun k _ ↦ ENNReal.measurable_ofReal.comp ?_
  exact (continuous_prodKernel_pair hp σ).measurable.comp
    (measurable_fst.prodMk ((measurable_pi_apply k).comp measurable_snd))

private lemma lintegral_fin_nat_prod_eq_prod {E : Type*} [MeasurableSpace E]
    (μ₀ : Measure E) [SigmaFinite μ₀] :
    ∀ {n : ℕ} (φ : Fin n → E → ℝ≥0∞), (∀ i : Fin n, Measurable (φ i)) →
      ∫⁻ X : Fin n → E, ∏ i : Fin n, φ i (X i) ∂(Measure.pi fun _ : Fin n ↦ μ₀) =
        ∏ i : Fin n, ∫⁻ x : E, φ i x ∂μ₀ := by
  intro n
  induction n with
  | zero =>
    intro φ _
    rw [Measure.pi_of_empty (fun _ : Fin 0 ↦ μ₀), lintegral_dirac, Finset.univ_eq_empty,
      Finset.prod_empty, Finset.prod_empty]
  | succ n ih =>
    intro φ hφ
    have hcomp : ∫⁻ X : Fin (n + 1) → E, ∏ i : Fin (n + 1), φ i (X i)
          ∂(Measure.pi fun _ : Fin (n + 1) ↦ μ₀) =
        ∫⁻ x : E × (Fin n → E), φ 0 x.1 * ∏ j : Fin n, φ (Fin.succ j) (x.2 j)
          ∂(μ₀.prod (Measure.pi fun _ : Fin n ↦ μ₀)) := by
      have hmeas : AEMeasurable (fun X : Fin (n + 1) → E ↦ ∏ i : Fin (n + 1), φ i (X i))
          (Measure.pi fun _ : Fin (n + 1) ↦ μ₀) :=
        (Finset.measurable_prod Finset.univ fun i _ ↦
          (hφ i).comp (measurable_pi_apply i)).aemeasurable
      rw [← ((measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ₀) 0).symm).lintegral_comp'
        hmeas]
      refine lintegral_congr_ae (ae_of_all _ fun ⟨x, f⟩ ↦ ?_)
      simp [Fin.prod_univ_succ]
    have hmul : ∫⁻ x : E × (Fin n → E), φ 0 x.1 * ∏ j : Fin n, φ (Fin.succ j) (x.2 j)
          ∂(μ₀.prod (Measure.pi fun _ : Fin n ↦ μ₀)) =
        (∫⁻ x : E, φ 0 x ∂μ₀) *
          ∫⁻ y : Fin n → E, ∏ j : Fin n, φ (Fin.succ j) (y j) ∂(Measure.pi fun _ : Fin n ↦ μ₀) :=
      lintegral_prod_mul (f := φ 0) (g := fun y : Fin n → E ↦ ∏ j : Fin n, φ (Fin.succ j) (y j))
        (hφ 0).aemeasurable
        (Finset.measurable_prod Finset.univ fun j _ ↦
          (hφ (Fin.succ j)).comp (measurable_pi_apply j)).aemeasurable
    rw [hcomp, hmul, ih (fun j ↦ φ (Fin.succ j)) fun j ↦ hφ (Fin.succ j), Fin.prod_univ_succ]

/-- Evaluating `batchKernel d B p σ` at `μ` yields `batchMeasure d B p μ σ`. -/
theorem batchKernel_apply_eq {d B : ℕ} {p : ℝ → ℝ} {I K : ℝ}
    (hreg : IsFisherRegularKernel p I K) (μ : EuclideanSpace ℝ (Fin d))
    {σ : Fin d → ℝ} (hσ : ∀ i : Fin d, 0 < σ i) :
    batchKernel d B p σ μ = batchMeasure d B p μ σ := by
  have hr := isFisherRegularKernel_iff.mp hreg
  have hmeas : Measurable (Function.uncurry (batchDensity d B p σ)) :=
    measurable_batchDensity hr.1.continuous σ
  have := isProbabilityMeasure_prodKernelMeasure hreg μ hσ
  rw [batchKernel, ProbabilityTheory.Kernel.withDensity_apply _ hmeas μ, Kernel.const_apply,
    batchMeasure_def]
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [withDensity_apply' _ (Set.univ.pi s)]
  have heq : (Set.univ.pi s).indicator (batchDensity d B p σ μ) =
      fun X ↦ ∏ k : Fin B,
        (s k).indicator (fun x ↦ ENNReal.ofReal (prodKernel d p μ σ x)) (X k) := by
    ext X
    by_cases hX : X ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hX, batchDensity_def]
      exact Finset.prod_congr rfl fun k _ ↦
        (Set.indicator_of_mem (hX k (Set.mem_univ k))
          (fun x ↦ ENNReal.ofReal (prodKernel d p μ σ x))).symm
    · rw [Set.indicator_of_notMem hX]
      simp only [Set.mem_univ_pi, not_forall] at hX
      obtain ⟨k₀, hk₀⟩ := hX
      exact (Finset.prod_eq_zero (Finset.mem_univ k₀)
        (Set.indicator_of_notMem hk₀ (fun x ↦ ENNReal.ofReal (prodKernel d p μ σ x)))).symm
  have hrect : ∫⁻ X in Set.univ.pi s, batchDensity d B p σ μ X
        ∂(Measure.pi fun _ : Fin B ↦ (volume : Measure (EuclideanSpace ℝ (Fin d)))) =
      ∫⁻ X : Fin B → EuclideanSpace ℝ (Fin d),
        (Set.univ.pi s).indicator (batchDensity d B p σ μ) X
        ∂(Measure.pi fun _ : Fin B ↦ (volume : Measure (EuclideanSpace ℝ (Fin d)))) :=
    (lintegral_indicator (MeasurableSet.univ_pi hs) _).symm
  rw [hrect, heq]
  dsimp only
  rw [lintegral_fin_nat_prod_eq_prod (volume : Measure (EuclideanSpace ℝ (Fin d)))
    (fun k x ↦ (s k).indicator (fun y ↦ ENNReal.ofReal (prodKernel d p μ σ y)) x)
    fun k ↦ (ENNReal.measurable_ofReal.comp
      (continuous_prodKernel hr.1.continuous μ σ).measurable).indicator (hs k)]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [lintegral_indicator (hs k), prodKernelMeasure_def, withDensity_apply' _ (s k)]

/-- For a Fisher-regular kernel and positive scales, `batchKernel` is a Markov kernel. -/
theorem isMarkovKernel_batchKernel {d B : ℕ} {p : ℝ → ℝ} {I K : ℝ}
    (hreg : IsFisherRegularKernel p I K) {σ : Fin d → ℝ} (hσ : ∀ i : Fin d, 0 < σ i) :
    IsMarkovKernel (batchKernel d B p σ) := by
  refine ⟨fun μ ↦ ?_⟩
  have := isProbabilityMeasure_prodKernelMeasure hreg μ hσ
  rw [batchKernel_apply_eq hreg μ hσ, batchMeasure_def]
  infer_instance

/-- Under `batchMeasure`, coordinate evaluation `X ↦ X k` preserves probability measure. -/
lemma measurePreserving_eval_batchMeasure {d B : ℕ} {p : ℝ → ℝ} {I K : ℝ}
    (hreg : IsFisherRegularKernel p I K) (μ : EuclideanSpace ℝ (Fin d))
    {σ : Fin d → ℝ} (hσ : ∀ i : Fin d, 0 < σ i) (k : Fin B) :
    MeasurePreserving (Function.eval k) (batchMeasure d B p μ σ) (prodKernelMeasure d p μ σ) := by
  have := isProbabilityMeasure_prodKernelMeasure hreg μ hσ
  rw [batchMeasure_def]
  exact measurePreserving_eval (fun _ : Fin B ↦ prodKernelMeasure d p μ σ) k

/-- Measurability of the truncated transformed objective `truncObj` on compact `S`. -/
lemma measurable_truncObj {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {g : ℝ → ℝ → ℝ} {θ : ℝ}
    (hS : IsCompact S) (hf : ContinuousOn f S) (hg : Monotone (g θ)) :
    Measurable (truncObj S f g θ) := by
  have heq : truncObj S f g θ =
      Function.extend (Subtype.val : S → EuclideanSpace ℝ (Fin d))
        (fun x : S ↦ g θ (f x)) (fun _ ↦ 0) := by
    ext x
    by_cases hx : x ∈ S
    · rw [truncObj_of_mem hx]
      exact (Subtype.coe_injective.extend_apply (fun x : S ↦ g θ (f x)) (fun _ ↦ 0) ⟨x, hx⟩).symm
    · rw [truncObj_of_notMem hx]
      exact (Function.extend_apply' (fun x : S ↦ g θ (f x)) (fun _ ↦ 0) x
        (by rintro ⟨y, rfl⟩; exact hx y.2)).symm
  rw [heq]
  exact (MeasurableEmbedding.subtype_coe hS.measurableSet).measurable_extend
    (hg.measurable.comp (continuousOn_iff_continuous_domRestrict.mp hf).measurable)
    measurable_const

/-- Pointwise bounds on `g θ (f x)` over `S` from global maximality and nonnegativity. -/
lemma g_bounds_of_globalMax {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {xStar : EuclideanSpace ℝ (Fin d)}
    {g : ℝ → ℝ → ℝ} {θ : ℝ} (hmax : IsGlobalMaxOn S f xStar)
    (hg_mono : IsMonotoneTransform g) (hg_nn : IsNonnegTransform g) (hθ : 0 < θ) :
    0 ≤ g θ (f xStar) ∧ ∀ x ∈ S, 0 ≤ g θ (f x) ∧ g θ (f x) ≤ g θ (f xStar) :=
  ⟨(isNonnegTransform_iff.mp hg_nn) θ hθ (f xStar), fun x hx ↦
    ⟨(isNonnegTransform_iff.mp hg_nn) θ hθ (f x),
      ((isMonotoneTransform_iff.mp hg_mono) θ hθ).monotone (hmax.le hx)⟩⟩

/-- Global nonnegativity and upper bound `0 ≤ smoothedObj ≤ gMax` when `0 ≤ g ≤ gMax` on `S`. -/
lemma smoothedObj_bounds {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {p : ℝ → ℝ} {I K : ℝ} {g : ℝ → ℝ → ℝ} {θ gMax : ℝ}
    {σ : Fin d → ℝ} (hS : IsCompact S) (hf : ContinuousOn f S)
    (hreg : IsFisherRegularKernel p I K) (hg_mono : Monotone (g θ))
    (hgMax : 0 ≤ gMax) (hg_bound : ∀ x ∈ S, 0 ≤ g θ (f x) ∧ g θ (f x) ≤ gMax)
    (hσ : ∀ i : Fin d, 0 < σ i) (μ : EuclideanSpace ℝ (Fin d)) :
    0 ≤ smoothedObj d S f p g θ σ μ ∧ smoothedObj d S f p g θ σ μ ≤ gMax := by
  have hr := isFisherRegularKernel_iff.mp hreg
  have hint := integrableOn_trunc_prodKernel hS hf hreg hg_mono μ hσ
  have hpk_int : IntegrableOn (prodKernel d p μ σ) S volume :=
    (integrable_prodKernel hr.2.2.1 μ hσ).integrableOn
  constructor
  · rw [smoothedObj_def]
    refine setIntegral_nonneg hS.measurableSet fun x hx ↦
      mul_nonneg (hg_bound x hx).1 (prodKernel_nonneg hr.2.1 μ hσ x)
  · calc smoothedObj d S f p g θ σ μ
        = ∫ x in S, g θ (f x) * prodKernel d p μ σ x := smoothedObj_def ..
      _ ≤ ∫ x in S, gMax * prodKernel d p μ σ x :=
          setIntegral_mono_on hint (hpk_int.const_mul gMax) hS.measurableSet fun x hx ↦
            mul_le_mul_of_nonneg_right (hg_bound x hx).2 (prodKernel_nonneg hr.2.1 μ hσ x)
      _ = gMax * ∫ x in S, prodKernel d p μ σ x := integral_const_mul _ _
      _ ≤ gMax * ∫ x : EuclideanSpace ℝ (Fin d), prodKernel d p μ σ x :=
          mul_le_mul_of_nonneg_left
            (setIntegral_le_integral (integrable_prodKernel hr.2.2.1 μ hσ)
              (ae_of_all _ fun x ↦ prodKernel_nonneg hr.2.1 μ hσ x))
            hgMax
      _ = gMax := by rw [integral_prodKernel_eq_one hr.2.2.2.1 μ hσ, mul_one]

end BatchMeasureAndBounds

section SmoothnessAndMonteCarlo

/-- Anisotropic smoothness constant `L_θ(Σ) = g_{*,\theta} * max(K, I) * S₂(Σ)`
(`\label{eq:Ltheta-dimwise}`). -/
theorem lem_lip_grad_aniso {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {xStar : EuclideanSpace ℝ (Fin d)}
    {p : ℝ → ℝ} {I K : ℝ} {g : ℝ → ℝ → ℝ} {θ : ℝ} {σ : Fin d → ℝ}
    (hS : IsCompact S) (hf : ContinuousOn f S) (hmax : IsGlobalMaxOn S f xStar)
    (hreg : IsFisherRegularKernel p I K) (hg_mono : IsMonotoneTransform g)
    (hg_nn : IsNonnegTransform g) (hθ : 0 < θ) (hσ : ∀ i : Fin d, 0 < σ i) :
    TauCeti.HasLipschitzGrad (g θ (f xStar) * max K I * scaleSumSq d σ)
      (smoothedObj d S f p g θ σ) (smoothedGrad d S f p g θ σ) := by
  have hb := g_bounds_of_globalMax hmax hg_mono hg_nn hθ
  exact hasLipschitzGrad_smoothedObj hS hf hreg
    ((isMonotoneTransform_iff.mp hg_mono) θ hθ).monotone hb.1 hb.2 hσ

/-- Isotropic smoothness constant `L_θ = g_{*,\theta} * d * max(K, I) / σ²`
(`\label{lem:lip_grad_GNs}`). -/
theorem lem_lip_grad_GNs {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {xStar : EuclideanSpace ℝ (Fin d)}
    {p : ℝ → ℝ} {I K : ℝ} {g : ℝ → ℝ → ℝ} {θ σ : ℝ}
    (hS : IsCompact S) (hf : ContinuousOn f S) (hmax : IsGlobalMaxOn S f xStar)
    (hreg : IsFisherRegularKernel p I K) (hg_mono : IsMonotoneTransform g)
    (hg_nn : IsNonnegTransform g) (hθ : 0 < θ) (hσ : 0 < σ) :
    TauCeti.HasLipschitzGrad (g θ (f xStar) * (d : ℝ) * max K I / σ ^ 2)
      (isoSmoothedObj d S f p g θ σ) (isoSmoothedGrad d S f p g θ σ) := by
  have haniso := lem_lip_grad_aniso hS hf hmax hreg hg_mono hg_nn hθ (fun _ : Fin d ↦ hσ)
  have hconst : g θ (f xStar) * max K I * scaleSumSq d (fun _ : Fin d ↦ σ) =
      g θ (f xStar) * (d : ℝ) * max K I / σ ^ 2 := by
    rw [scaleSumSq_const, inv_pow, div_eq_mul_inv]; ring
  rw [hconst, show smoothedObj d S f p g θ (fun _ ↦ σ) = isoSmoothedObj d S f p g θ σ from
      (funext fun μ ↦ isoSmoothedObj_def d S f p g θ σ μ).symm,
    show smoothedGrad d S f p g θ (fun _ ↦ σ) = isoSmoothedGrad d S f p g θ σ from
      (funext fun μ ↦ isoSmoothedGrad_def d S f p g θ σ μ).symm] at haniso
  exact haniso

/-- Measurability of `x ↦ scoreVec d p μ σ x` for a Fisher-regular kernel. -/
lemma measurable_scoreVec {d : ℕ} {p : ℝ → ℝ} {I K : ℝ} (hreg : IsFisherRegularKernel p I K)
    (μ : EuclideanSpace ℝ (Fin d)) (σ : Fin d → ℝ) :
    Measurable (scoreVec d p μ σ) := by
  have hr := isFisherRegularKernel_iff.mp hreg
  rw [show scoreVec d p μ σ = fun x ↦ WithLp.toLp 2 fun i : Fin d ↦
      -((σ i)⁻¹ * (deriv p ((x i - μ i) / σ i) / p ((x i - μ i) / σ i))) from by
    funext x; rw [scoreVec_def]; simp_rw [kernelScore_def]]
  refine (PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval fun i ↦ ?_)
  have hcoord : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ (x i - μ i) / σ i) :=
    (((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).sub continuous_const).div_const _).measurable
  exact (continuous_neg.measurable.comp ((continuous_const_mul (σ i)⁻¹).measurable.comp
    (((measurable_deriv p).div hr.1.continuous.measurable).comp hcoord)))

/-- Integrability of `‖scoreVec‖ ^ 2` under `prodKernelMeasure d p μ σ`. -/
lemma integrable_norm_sq_scoreVec_prodKernelMeasure {d : ℕ} {p : ℝ → ℝ} {I K : ℝ}
    (hreg : IsFisherRegularKernel p I K) (μ : EuclideanSpace ℝ (Fin d))
    {σ : Fin d → ℝ} (hσ : ∀ i : Fin d, 0 < σ i) :
    Integrable (fun x ↦ ‖scoreVec d p μ σ x‖ ^ 2) (prodKernelMeasure d p μ σ) := by
  have hr := isFisherRegularKernel_iff.mp hreg
  have hdens : Integrable (fun x ↦ ‖scoreVec d p μ σ x‖ ^ 2 * prodKernel d p μ σ x) volume := by
    have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦
        ‖scoreVec d p μ σ x‖ ^ 2 * prodKernel d p μ σ x) =
        fun x ↦ ∑ i : Fin d, ((σ i)⁻¹ ^ 2 * ((σ i)⁻¹ *
          ((deriv p ((x i - μ i) / σ i)) ^ 2 / p ((x i - μ i) / σ i)))) *
          ∏ k ∈ Finset.univ.erase i, (σ k)⁻¹ * p ((x k - μ k) / σ k) := by
      funext x
      rw [norm_sq_scoreVec, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [prodKernel_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      have hsq : p ((x i - μ i) / σ i) * (kernelScore p ((x i - μ i) / σ i)) ^ 2 =
          (deriv p ((x i - μ i) / σ i)) ^ 2 / p ((x i - μ i) / σ i) := by
        rw [kernelScore_def]
        by_cases hz : p ((x i - μ i) / σ i) = 0
        · simp [hz]
        · field_simp [hz]
      calc (σ i)⁻¹ ^ 2 * (kernelScore p ((x i - μ i) / σ i)) ^ 2 *
            ((σ i)⁻¹ * p ((x i - μ i) / σ i) *
              ∏ k ∈ Finset.univ.erase i, (σ k)⁻¹ * p ((x k - μ k) / σ k))
          = (σ i)⁻¹ ^ 2 * ((σ i)⁻¹ * (p ((x i - μ i) / σ i) *
              (kernelScore p ((x i - μ i) / σ i)) ^ 2)) *
            ∏ k ∈ Finset.univ.erase i, (σ k)⁻¹ * p ((x k - μ k) / σ k) := by ring
        _ = _ := by rw [hsq]
    rw [heq]
    refine integrable_finsetSum _ fun i _ ↦ ?_
    have hψ : Integrable (fun t : ℝ ↦ (σ i)⁻¹ ^ 2 * ((σ i)⁻¹ *
        ((deriv p ((t - μ i) / σ i)) ^ 2 / p ((t - μ i) / σ i)))) volume :=
      ((integrable_affine_scale hr.2.2.2.2.2.1 (μ i) (σ i) (hσ i)).const_mul (σ i)⁻¹).const_mul _
    exact (prod_replace_one hr.2.2.1 hr.2.2.2.1 hψ μ hσ i).1
  rw [prodKernelMeasure_def,
    integrable_withDensity_iff (f := fun x ↦ ENNReal.ofReal (prodKernel d p μ σ x))
      (ENNReal.measurable_ofReal.comp
        (continuous_prodKernel hr.1.continuous μ σ).measurable)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine hdens.congr (ae_of_all _ fun x ↦ ?_)
  simp [ENNReal.toReal_ofReal (prodKernel_nonneg hr.2.1 μ hσ x), mul_comm]

/-- Integrability of `h(x) • scoreVec d p μ σ x` under `prodKernelMeasure`. -/
lemma integrable_truncObj_smul_scoreVec {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {p : ℝ → ℝ} {I K : ℝ} {g : ℝ → ℝ → ℝ} {θ gMax : ℝ}
    {σ : Fin d → ℝ} (hS : IsCompact S) (hf : ContinuousOn f S)
    (hreg : IsFisherRegularKernel p I K) (hg_mono : Monotone (g θ))
    (hgMax : 0 ≤ gMax) (hg_bound : ∀ x ∈ S, 0 ≤ g θ (f x) ∧ g θ (f x) ≤ gMax)
    (hσ : ∀ i : Fin d, 0 < σ i) (μ : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun x ↦ truncObj S f g θ x • scoreVec d p μ σ x) (prodKernelMeasure d p μ σ) := by
  have := isProbabilityMeasure_prodKernelMeasure hreg μ hσ
  have hsq := integrable_norm_sq_scoreVec_prodKernelMeasure hreg μ hσ
  have hmeas : AEStronglyMeasurable (fun x ↦ truncObj S f g θ x • scoreVec d p μ σ x)
      (prodKernelMeasure d p μ σ) :=
    ((measurable_truncObj hS hf hg_mono).smul (measurable_scoreVec hreg μ σ)).aestronglyMeasurable
  refine ((integrable_const (gMax / 2)).add (hsq.const_mul (gMax / 2))).mono' hmeas
    (ae_of_all _ fun x ↦ ?_)
  have h0 : 0 ≤ truncObj S f g θ x := truncObj_nonneg (fun y hy ↦ (hg_bound y hy).1) x
  have hM : truncObj S f g θ x ≤ gMax := truncObj_le hgMax (fun y hy ↦ (hg_bound y hy).2) x
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h0, Pi.add_apply]
  have htri : truncObj S f g θ x * ‖scoreVec d p μ σ x‖ ≤
      gMax * ((1 + ‖scoreVec d p μ σ x‖ ^ 2) / 2) := by
    have h2 : ‖scoreVec d p μ σ x‖ ≤ (1 + ‖scoreVec d p μ σ x‖ ^ 2) / 2 := by
      nlinarith [sq_nonneg (1 - ‖scoreVec d p μ σ x‖)]
    exact mul_le_mul hM h2 (norm_nonneg _) hgMax
  linarith

/-- Expectation of `h(X) S_{μ,Σ}(X)` under `prodKernelMeasure` equals `smoothedGrad`. -/
theorem integral_truncObj_smul_scoreVec_eq {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {p : ℝ → ℝ} {I K : ℝ} {g : ℝ → ℝ → ℝ} {θ : ℝ}
    {σ : Fin d → ℝ} (hS : IsCompact S) (hreg : IsFisherRegularKernel p I K)
    (hσ : ∀ i : Fin d, 0 < σ i) (μ : EuclideanSpace ℝ (Fin d)) :
    ∫ x, truncObj S f g θ x • scoreVec d p μ σ x ∂(prodKernelMeasure d p μ σ) =
      smoothedGrad d S f p g θ σ μ := by
  have hr := isFisherRegularKernel_iff.mp hreg
  rw [integral_prodKernelMeasure_eq hr.1.continuous hr.2.1 μ hσ]
  have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦
      prodKernel d p μ σ x • (truncObj S f g θ x • scoreVec d p μ σ x)) =
      S.indicator fun x ↦ (g θ (f x) * prodKernel d p μ σ x) • scoreVec d p μ σ x := by
    ext x
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx, truncObj_of_mem hx, smul_smul, mul_comm]
    · rw [Set.indicator_of_notMem hx, truncObj_of_notMem hx, zero_smul, smul_zero]
  rw [heq, integral_indicator hS.measurableSet, smoothedGrad_def]

/-- Unbiasedness of the Monte Carlo score estimator `mcScoreEstimator` under `batchMeasure`. -/
theorem integral_mcScoreEstimator {d B : ℕ} (hB : 1 ≤ B) {S : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {p : ℝ → ℝ} {I K : ℝ} {g : ℝ → ℝ → ℝ} {θ gMax : ℝ}
    {σ : Fin d → ℝ} (hS : IsCompact S) (hf : ContinuousOn f S)
    (hreg : IsFisherRegularKernel p I K) (hg_mono : Monotone (g θ))
    (hgMax : 0 ≤ gMax) (hg_bound : ∀ x ∈ S, 0 ≤ g θ (f x) ∧ g θ (f x) ≤ gMax)
    (hσ : ∀ i : Fin d, 0 < σ i) (μ : EuclideanSpace ℝ (Fin d)) :
    ∫ X, mcScoreEstimator d B S f p g θ σ μ X ∂(batchMeasure d B p μ σ) =
      smoothedGrad d S f p g θ σ μ := by
  let Y : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ truncObj S f g θ x • scoreVec d p μ σ x
  have hYint := integrable_truncObj_smul_scoreVec hS hf hreg hg_mono hgMax hg_bound hσ μ
  have := isProbabilityMeasure_prodKernelMeasure hreg μ hσ
  have hcomp_int : ∀ k : Fin B, Integrable (fun X : Fin B → EuclideanSpace ℝ (Fin d) ↦ Y (X k))
      (batchMeasure d B p μ σ) := fun k ↦ by
    rw [batchMeasure_def]
    exact integrable_comp_eval hYint
  rw [show mcScoreEstimator d B S f p g θ σ μ =
      fun X ↦ (B : ℝ)⁻¹ • ∑ k : Fin B, Y (X k) from funext fun X ↦ mcScoreEstimator_def ..,
    integral_smul, integral_finsetSum _ fun k _ ↦ hcomp_int k]
  have hterm : ∀ k : Fin B,
      ∫ X : Fin B → EuclideanSpace ℝ (Fin d), Y (X k) ∂(batchMeasure d B p μ σ) =
        smoothedGrad d S f p g θ σ μ := fun k ↦ by
    rw [batchMeasure_def, integral_comp_eval (μ := fun _ : Fin B ↦ prodKernelMeasure d p μ σ)
      (i := k) hYint.aestronglyMeasurable]
    exact integral_truncObj_smul_scoreVec_eq hS hreg hσ μ
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_smul]

private lemma integrable_sq_coord_eval_prod {d : ℕ} {p : ℝ → ℝ} {I K : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : ℝ → ℝ → ℝ} {θ gMax : ℝ} {σ : Fin d → ℝ}
    (hS : IsCompact S) (hf : ContinuousOn f S) (hreg : IsFisherRegularKernel p I K)
    (hg_mono : Monotone (g θ)) (hgMax : 0 ≤ gMax)
    (hg_bound : ∀ x ∈ S, 0 ≤ g θ (f x) ∧ g θ (f x) ≤ gMax)
    (hσ : ∀ i : Fin d, 0 < σ i) (μ : EuclideanSpace ℝ (Fin d)) :
    let Y : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun x ↦ truncObj S f g θ x • scoreVec d p μ σ x
    Integrable (fun x ↦ ‖Y x‖ ^ 2) (prodKernelMeasure d p μ σ) ∧
      ∀ i : Fin d, Integrable (fun x ↦ Y x i) (prodKernelMeasure d p μ σ) := by
  intro Y
  have hsq := integrable_norm_sq_scoreVec_prodKernelMeasure hreg μ hσ
  have hYint := integrable_truncObj_smul_scoreVec hS hf hreg hg_mono hgMax hg_bound hσ μ
  refine ⟨(hsq.const_mul (gMax ^ 2)).mono'
      (hYint.aestronglyMeasurable.norm.pow 2) (ae_of_all _ fun x ↦ ?_), fun i ↦ ?_⟩
  · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs]
    have h0 : 0 ≤ truncObj S f g θ x := truncObj_nonneg (fun y hy ↦ (hg_bound y hy).1) x
    have hM : truncObj S f g θ x ≤ gMax := truncObj_le hgMax (fun y hy ↦ (hg_bound y hy).2) x
    exact mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith) hM) (sq_nonneg _)
  · exact (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hYint

private lemma integral_inner_pair_batchMeasure {d B : ℕ} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure ν] (Z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hZ : ∀ i : Fin d, Integrable (fun x ↦ Z x i) ν) {k j : Fin B} (hkj : k ≠ j) :
    Integrable (fun X : Fin B → EuclideanSpace ℝ (Fin d) ↦ ⟪Z (X k), Z (X j)⟫)
      (Measure.pi fun _ : Fin B ↦ ν) ∧
    ∫ X : Fin B → EuclideanSpace ℝ (Fin d), ⟪Z (X k), Z (X j)⟫
      ∂(Measure.pi fun _ : Fin B ↦ ν) =
      ‖∫ x : EuclideanSpace ℝ (Fin d), Z x ∂ν‖ ^ 2 := by
  have hZint : Integrable Z ν := by
    rw [show Z = fun x ↦ ∑ i : Fin d, (Z x i) • EuclideanSpace.single i (1 : ℝ) from
      funext fun x ↦ by ext i; simp [WithLp.ofLp_sum, Pi.single_apply]]
    exact integrable_finsetSum _ fun i _ ↦ (hZ i).smul_const _
  have hterm : ∀ i : Fin d,
      Integrable (fun X : Fin B → EuclideanSpace ℝ (Fin d) ↦ Z (X k) i * Z (X j) i)
        (Measure.pi fun _ : Fin B ↦ ν) ∧
      ∫ X : Fin B → EuclideanSpace ℝ (Fin d), Z (X k) i * Z (X j) i
        ∂(Measure.pi fun _ : Fin B ↦ ν) = (∫ x, Z x i ∂ν) ^ 2 := fun i ↦ by
    let φ : Fin B → EuclideanSpace ℝ (Fin d) → ℝ :=
      Function.update (Function.update (fun _ _ ↦ (1 : ℝ)) k (fun x ↦ Z x i)) j (fun x ↦ Z x i)
    have hφ_j : φ j = fun x ↦ Z x i := Function.update_self ..
    have hφ_k : φ k = fun x ↦ Z x i := by
      dsimp only [φ]; rw [Function.update_of_ne hkj, Function.update_self]
    have hφ_other : ∀ l : Fin B, l ≠ k → l ≠ j → φ l = fun _ ↦ (1 : ℝ) := fun l hlk hlj ↦ by
      simp [φ, hlj, hlk]
    have heq : (fun X : Fin B → EuclideanSpace ℝ (Fin d) ↦ Z (X k) i * Z (X j) i) =
        fun X ↦ ∏ l : Fin B, φ l (X l) := by
      ext X
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
        ← Finset.mul_prod_erase (Finset.univ.erase k) _
          (Finset.mem_erase.mpr ⟨hkj.symm, Finset.mem_univ j⟩),
        hφ_k, hφ_j]
      have h1 : ∏ l ∈ (Finset.univ.erase k).erase j, φ l (X l) = 1 :=
        Finset.prod_eq_one fun l hl ↦ by
          rw [hφ_other l (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl))
            (Finset.ne_of_mem_erase hl)]
      dsimp only; rw [h1, mul_one]
    have hφ_int : ∀ l : Fin B, Integrable (φ l) ν := fun l ↦ by
      by_cases hlj : l = j
      · subst hlj; rw [hφ_j]; exact hZ i
      · by_cases hlk : l = k
        · subst hlk; rw [hφ_k]; exact hZ i
        · rw [hφ_other l hlk hlj]; exact integrable_const 1
    rw [heq]
    refine ⟨Integrable.fintype_prod hφ_int, ?_⟩
    rw [integral_fintype_prod_eq_prod,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
      ← Finset.mul_prod_erase (Finset.univ.erase k) _
        (Finset.mem_erase.mpr ⟨hkj.symm, Finset.mem_univ j⟩),
      hφ_k, hφ_j]
    have h1 : ∏ l ∈ (Finset.univ.erase k).erase j, ∫ x, φ l x ∂ν = 1 :=
      Finset.prod_eq_one fun l hl ↦ by
        rw [hφ_other l (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl))
          (Finset.ne_of_mem_erase hl), integral_const, probReal_univ, smul_eq_mul, mul_one]
    dsimp only; rw [h1, mul_one, ← sq]
  have hid : (fun X : Fin B → EuclideanSpace ℝ (Fin d) ↦ ⟪Z (X k), Z (X j)⟫) =
      fun X ↦ ∑ i : Fin d, Z (X k) i * Z (X j) i := funext fun X ↦ by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  rw [hid]
  refine ⟨integrable_finsetSum _ fun i _ ↦ (hterm i).1, ?_⟩
  rw [integral_finsetSum _ fun i _ ↦ (hterm i).1]
  simp_rw [(hterm _).2]
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]
  congr 1
  change ∫ x, (EuclideanSpace.proj (𝕜 := ℝ) i) (Z x) ∂ν =
    (EuclideanSpace.proj (𝕜 := ℝ) i) (∫ x, Z x ∂ν)
  exact (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hZint

/-- Exact variance/second-moment decomposition for `mcScoreEstimator`:
`E[‖est‖²] = B⁻¹ * E[‖Y‖²] + ((B - 1) / B) * ‖∇G‖²`. -/
theorem integral_norm_sq_mcScoreEstimator_eq {d B : ℕ} (hB : 1 ≤ B)
    {S : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {p : ℝ → ℝ} {I K : ℝ} {g : ℝ → ℝ → ℝ} {θ gMax : ℝ} {σ : Fin d → ℝ}
    (hS : IsCompact S) (hf : ContinuousOn f S) (hreg : IsFisherRegularKernel p I K)
    (hg_mono : Monotone (g θ)) (hgMax : 0 ≤ gMax)
    (hg_bound : ∀ x ∈ S, 0 ≤ g θ (f x) ∧ g θ (f x) ≤ gMax)
    (hσ : ∀ i : Fin d, 0 < σ i) (μ : EuclideanSpace ℝ (Fin d)) :
    let Y : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun x ↦ truncObj S f g θ x • scoreVec d p μ σ x
    Integrable (fun X ↦ ‖mcScoreEstimator d B S f p g θ σ μ X‖ ^ 2)
        (batchMeasure d B p μ σ) ∧
      ∫ X, ‖mcScoreEstimator d B S f p g θ σ μ X‖ ^ 2 ∂(batchMeasure d B p μ σ) =
        (B : ℝ)⁻¹ * (∫ x, ‖Y x‖ ^ 2 ∂(prodKernelMeasure d p μ σ)) +
          (((B - 1 : ℕ) : ℝ) / (B : ℝ)) * ‖smoothedGrad d S f p g θ σ μ‖ ^ 2 := by
  intro Y
  have := isProbabilityMeasure_prodKernelMeasure hreg μ hσ
  have hY := integrable_sq_coord_eval_prod hS hf hreg hg_mono hgMax hg_bound hσ μ
  have hYmean : ∫ x, Y x ∂(prodKernelMeasure d p μ σ) = smoothedGrad d S f p g θ σ μ :=
    integral_truncObj_smul_scoreVec_eq hS hreg hσ μ
  have hdiag : ∀ k : Fin B,
      Integrable (fun X : Fin B → EuclideanSpace ℝ (Fin d) ↦ ‖Y (X k)‖ ^ 2)
        (batchMeasure d B p μ σ) ∧
      ∫ X : Fin B → EuclideanSpace ℝ (Fin d), ‖Y (X k)‖ ^ 2 ∂(batchMeasure d B p μ σ) =
        ∫ x, ‖Y x‖ ^ 2 ∂(prodKernelMeasure d p μ σ) := fun k ↦ by
    rw [batchMeasure_def]
    exact ⟨integrable_comp_eval (μ := fun _ : Fin B ↦ prodKernelMeasure d p μ σ) (i := k) hY.1,
      integral_comp_eval (μ := fun _ : Fin B ↦ prodKernelMeasure d p μ σ)
        (i := k) hY.1.aestronglyMeasurable⟩
  have hoff : ∀ k j : Fin B, k ≠ j →
      Integrable (fun X : Fin B → EuclideanSpace ℝ (Fin d) ↦ ⟪Y (X k), Y (X j)⟫)
        (batchMeasure d B p μ σ) ∧
      ∫ X : Fin B → EuclideanSpace ℝ (Fin d), ⟪Y (X k), Y (X j)⟫ ∂(batchMeasure d B p μ σ) =
        ‖smoothedGrad d S f p g θ σ μ‖ ^ 2 := fun k j hkj ↦ by
    rw [batchMeasure_def]
    have hp := integral_inner_pair_batchMeasure Y hY.2 hkj
    exact ⟨hp.1, by rw [hp.2, hYmean]⟩
  have heq : (fun X : Fin B → EuclideanSpace ℝ (Fin d) ↦
      ‖mcScoreEstimator d B S f p g θ σ μ X‖ ^ 2) =
      fun X ↦ (B : ℝ)⁻¹ ^ 2 *
        (∑ k : Fin B, ‖Y (X k)‖ ^ 2 +
          ∑ k : Fin B, ∑ j ∈ Finset.univ.erase k, ⟪Y (X k), Y (X j)⟫) := by
    funext X
    rw [mcScoreEstimator_def, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr
      (Nat.cast_nonneg B)), mul_pow]
    congr 1
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp_rw [inner_sum]
    have hsplit : ∑ k : Fin B, ∑ j : Fin B, ⟪Y (X k), Y (X j)⟫ =
        ∑ k : Fin B, (⟪Y (X k), Y (X k)⟫ +
          ∑ j ∈ Finset.univ.erase k, ⟪Y (X k), Y (X j)⟫) :=
      Finset.sum_congr rfl fun k _ ↦ (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)).symm
    rw [hsplit, Finset.sum_add_distrib]
    simp_rw [real_inner_self_eq_norm_sq]
  have hint : Integrable (fun X ↦ (B : ℝ)⁻¹ ^ 2 * (∑ k : Fin B, ‖Y (X k)‖ ^ 2 +
      ∑ k : Fin B, ∑ j ∈ Finset.univ.erase k, ⟪Y (X k), Y (X j)⟫))
      (batchMeasure d B p μ σ) :=
    ((integrable_finsetSum _ fun k _ ↦ (hdiag k).1).add
      (integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun j hj ↦
        (hoff k j (Finset.ne_of_mem_erase hj).symm).1)).const_mul _
  rw [heq]
  refine ⟨hint, ?_⟩
  rw [integral_const_mul, integral_add (integrable_finsetSum _ fun k _ ↦ (hdiag k).1)
      (integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun j hj ↦
        (hoff k j (Finset.ne_of_mem_erase hj).symm).1),
    integral_finsetSum _ fun k _ ↦ (hdiag k).1,
    integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun j hj ↦
      (hoff k j (Finset.ne_of_mem_erase hj).symm).1]
  have hsum1 : ∑ k : Fin B, ∫ X, ‖Y (X k)‖ ^ 2 ∂(batchMeasure d B p μ σ) =
      (B : ℝ) * ∫ x, ‖Y x‖ ^ 2 ∂(prodKernelMeasure d p μ σ) := by
    simp_rw [(hdiag _).2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsum2 : ∑ k : Fin B, ∫ X, ∑ j ∈ Finset.univ.erase k, ⟪Y (X k), Y (X j)⟫
        ∂(batchMeasure d B p μ σ) =
      (B : ℝ) * ((B - 1 : ℕ) : ℝ) * ‖smoothedGrad d S f p g θ σ μ‖ ^ 2 := by
    have hinner : ∀ k : Fin B, ∫ X, ∑ j ∈ Finset.univ.erase k, ⟪Y (X k), Y (X j)⟫
          ∂(batchMeasure d B p μ σ) =
        ((B - 1 : ℕ) : ℝ) * ‖smoothedGrad d S f p g θ σ μ‖ ^ 2 := fun k ↦ by
      rw [integral_finsetSum _ fun j hj ↦ (hoff k j (Finset.ne_of_mem_erase hj).symm).1,
        Finset.sum_congr rfl fun j hj ↦ (hoff k j (Finset.ne_of_mem_erase hj).symm).2,
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  rw [hsum1, hsum2]
  have hBne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hBne]

/-- Centered variance bound `E[‖mcScoreEstimator - ∇G‖²] ≤ B⁻¹ * gMax² * I * S₂(Σ)`. -/
lemma integral_norm_sq_mcScoreEstimator_sub_le {d B : ℕ} (hB : 1 ≤ B)
    {S : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {p : ℝ → ℝ} {I K : ℝ} {g : ℝ → ℝ → ℝ} {θ gMax : ℝ} {σ : Fin d → ℝ}
    (hS : IsCompact S) (hf : ContinuousOn f S) (hreg : IsFisherRegularKernel p I K)
    (hg_mono : Monotone (g θ)) (hgMax : 0 ≤ gMax)
    (hg_bound : ∀ x ∈ S, 0 ≤ g θ (f x) ∧ g θ (f x) ≤ gMax)
    (hσ : ∀ i : Fin d, 0 < σ i) (μ : EuclideanSpace ℝ (Fin d)) :
    ∫ X, ‖mcScoreEstimator d B S f p g θ σ μ X - smoothedGrad d S f p g θ σ μ‖ ^ 2
        ∂(batchMeasure d B p μ σ) ≤
      (B : ℝ)⁻¹ * (gMax ^ 2 * I * scaleSumSq d σ) := by
  have := isProbabilityMeasure_prodKernelMeasure hreg μ hσ
  have hmc := integral_norm_sq_mcScoreEstimator_eq hB hS hf hreg hg_mono hgMax hg_bound hσ μ
  have hmean := integral_mcScoreEstimator hB hS hf hreg hg_mono hgMax hg_bound hσ μ
  set est := mcScoreEstimator d B S f p g θ σ μ
  set m := smoothedGrad d S f p g θ σ μ
  set ν := batchMeasure d B p μ σ
  have hν_prob : IsProbabilityMeasure ν := by
    rw [show ν = Measure.pi fun _ : Fin B ↦ prodKernelMeasure d p μ σ from batchMeasure_def ..]
    infer_instance
  have hY := integrable_sq_coord_eval_prod hS hf hreg hg_mono hgMax hg_bound hσ μ
  have hterm_int : ∀ k : Fin B, Integrable
      (fun X : Fin B → EuclideanSpace ℝ (Fin d) ↦
        truncObj S f g θ (X k) • scoreVec d p μ σ (X k)) ν := fun k ↦ by
    rw [show ν = Measure.pi fun _ : Fin B ↦ prodKernelMeasure d p μ σ from batchMeasure_def ..]
    exact integrable_comp_eval (μ := fun _ : Fin B ↦ prodKernelMeasure d p μ σ) (i := k)
      (integrable_truncObj_smul_scoreVec hS hf hreg hg_mono hgMax hg_bound hσ μ)
  have hsum_int : Integrable (fun X : Fin B → EuclideanSpace ℝ (Fin d) ↦
      ∑ k : Fin B, truncObj S f g θ (X k) • scoreVec d p μ σ (X k)) ν :=
    integrable_finsetSum Finset.univ fun k _ ↦ hterm_int k
  have hest_int : Integrable est ν := by
    rw [show est = fun X ↦ (B : ℝ)⁻¹ • ∑ k : Fin B,
        truncObj S f g θ (X k) • scoreVec d p μ σ (X k) from
      funext fun X ↦ mcScoreEstimator_def ..]
    exact hsum_int.smul (B : ℝ)⁻¹
  have hcross_int : Integrable (fun X ↦ ⟪est X, m⟫) ν :=
    ((innerSL ℝ m).integrable_comp hest_int).congr (ae_of_all _ fun X ↦ by
      simp [innerSL_apply_apply, real_inner_comm])
  have heq_sub : (fun X ↦ ‖est X - m‖ ^ 2) =
      fun X ↦ (‖est X‖ ^ 2 - 2 * ⟪est X, m⟫) + ‖m‖ ^ 2 :=
    funext fun X ↦ norm_sub_sq_real (est X) m
  have hsub_int : ∫ X, ‖est X - m‖ ^ 2 ∂ν = (∫ X, ‖est X‖ ^ 2 ∂ν) - ‖m‖ ^ 2 := by
    have hadd_eq := integral_add (μ := ν) (f := fun X ↦ ‖est X‖ ^ 2 - 2 * ⟪est X, m⟫)
      (g := fun _ ↦ ‖m‖ ^ 2) (hmc.1.sub (hcross_int.const_mul 2)) (integrable_const _)
    have hsub_eq := integral_sub (μ := ν) (f := fun X ↦ ‖est X‖ ^ 2)
      (g := fun X ↦ 2 * ⟪est X, m⟫) hmc.1 (hcross_int.const_mul 2)
    rw [heq_sub, hadd_eq, hsub_eq, integral_const_mul,
      show ∫ X, ⟪est X, m⟫ ∂ν = ⟪∫ X, est X ∂ν, m⟫ from by
        have hid : (fun X ↦ ⟪est X, m⟫) = fun X ↦ (innerSL ℝ m) (est X) :=
          funext fun X ↦ by rw [innerSL_apply_apply, real_inner_comm]
        rw [hid, (innerSL ℝ m).integral_comp_comm hest_int, innerSL_apply_apply, real_inner_comm],
      hmean, real_inner_self_eq_norm_sq, integral_const, probReal_univ, smul_eq_mul]
    ring
  have hYbound : ∫ x, ‖truncObj S f g θ x • scoreVec d p μ σ x‖ ^ 2
      ∂(prodKernelMeasure d p μ σ) ≤ gMax ^ 2 * I * scaleSumSq d σ := by
    have hpt : ∀ x, ‖truncObj S f g θ x • scoreVec d p μ σ x‖ ^ 2 ≤
        gMax ^ 2 * ‖scoreVec d p μ σ x‖ ^ 2 := fun x ↦ by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      have h0 := truncObj_nonneg (fun y hy ↦ (hg_bound y hy).1) x
      have hM := truncObj_le hgMax (fun y hy ↦ (hg_bound y hy).2) x
      exact mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith) hM) (sq_nonneg _)
    calc ∫ x, ‖truncObj S f g θ x • scoreVec d p μ σ x‖ ^ 2 ∂(prodKernelMeasure d p μ σ)
        ≤ ∫ x, gMax ^ 2 * ‖scoreVec d p μ σ x‖ ^ 2 ∂(prodKernelMeasure d p μ σ) :=
          integral_mono hY.1 ((integrable_norm_sq_scoreVec_prodKernelMeasure hreg μ hσ).const_mul _)
            hpt
      _ = gMax ^ 2 * ∫ x, ‖scoreVec d p μ σ x‖ ^ 2 ∂(prodKernelMeasure d p μ σ) :=
          integral_const_mul _ _
      _ ≤ gMax ^ 2 * (I * scaleSumSq d σ) :=
          mul_le_mul_of_nonneg_left (integral_norm_sq_scoreVec_le hreg μ hσ) (sq_nonneg _)
      _ = gMax ^ 2 * I * scaleSumSq d σ := by ring
  have hBne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcast : (((B - 1 : ℕ) : ℝ) / (B : ℝ) - 1) = -((B : ℝ)⁻¹) := by
    rw [Nat.cast_sub hB, Nat.cast_one]; field_simp [hBne]; ring
  rw [hsub_int, hmc.2]
  calc (B : ℝ)⁻¹ * (∫ x, ‖truncObj S f g θ x • scoreVec d p μ σ x‖ ^ 2
          ∂(prodKernelMeasure d p μ σ)) +
        (((B - 1 : ℕ) : ℝ) / (B : ℝ)) * ‖m‖ ^ 2 - ‖m‖ ^ 2
      = (B : ℝ)⁻¹ * (∫ x, ‖truncObj S f g θ x • scoreVec d p μ σ x‖ ^ 2
          ∂(prodKernelMeasure d p μ σ)) - (B : ℝ)⁻¹ * ‖m‖ ^ 2 := by
          linear_combination ‖m‖ ^ 2 * hcast
    _ ≤ (B : ℝ)⁻¹ * (gMax ^ 2 * I * scaleSumSq d σ) := by
          linarith [mul_le_mul_of_nonneg_left hYbound (inv_nonneg.mpr (Nat.cast_nonneg B)),
            mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg B)) (sq_nonneg ‖m‖)]

/-- Anisotropic second-moment bound `E[‖mcScoreEstimator‖²] ≤ g_{*,\theta}² * I * S₂(Σ)`
(`\label{eq:Ltheta-dimwise}`). -/
theorem lem_mc_second_moment_aniso {d B : ℕ} (hB : 1 ≤ B)
    {S : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} {p : ℝ → ℝ} {I K : ℝ} {g : ℝ → ℝ → ℝ} {θ : ℝ}
    {σ : Fin d → ℝ} (hS : IsCompact S) (hf : ContinuousOn f S)
    (hmax : IsGlobalMaxOn S f xStar) (hreg : IsFisherRegularKernel p I K)
    (hg_mono : IsMonotoneTransform g) (hg_nn : IsNonnegTransform g) (hθ : 0 < θ)
    (hσ : ∀ i : Fin d, 0 < σ i) (μ : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun X ↦ ‖mcScoreEstimator d B S f p g θ σ μ X‖ ^ 2)
        (batchMeasure d B p μ σ) ∧
      ∫ X, ‖mcScoreEstimator d B S f p g θ σ μ X‖ ^ 2 ∂(batchMeasure d B p μ σ) ≤
        (g θ (f xStar)) ^ 2 * I * scaleSumSq d σ := by
  have hb := g_bounds_of_globalMax hmax hg_mono hg_nn hθ
  have hmc := integral_norm_sq_mcScoreEstimator_eq hB hS hf hreg
    ((isMonotoneTransform_iff.mp hg_mono) θ hθ).monotone hb.1 hb.2 hσ μ
  refine ⟨hmc.1, ?_⟩
  have := isProbabilityMeasure_prodKernelMeasure hreg μ hσ
  have hY := integrable_sq_coord_eval_prod hS hf hreg
    ((isMonotoneTransform_iff.mp hg_mono) θ hθ).monotone hb.1 hb.2 hσ μ
  have hm_le : ‖smoothedGrad d S f p g θ σ μ‖ ^ 2 ≤
      ∫ x, ‖truncObj S f g θ x • scoreVec d p μ σ x‖ ^ 2 ∂(prodKernelMeasure d p μ σ) := by
    have hYint := integrable_truncObj_smul_scoreVec hS hf hreg
      ((isMonotoneTransform_iff.mp hg_mono) θ hθ).monotone hb.1 hb.2 hσ μ
    have hn : ‖smoothedGrad d S f p g θ σ μ‖ ≤
        ∫ x, ‖truncObj S f g θ x • scoreVec d p μ σ x‖ ∂(prodKernelMeasure d p μ σ) := by
      rw [← integral_truncObj_smul_scoreVec_eq hS hreg hσ μ]
      exact norm_integral_le_integral_norm _
    have hcs : (∫ x, ‖truncObj S f g θ x • scoreVec d p μ σ x‖ ∂(prodKernelMeasure d p μ σ)) ^ 2 ≤
        ∫ x, ‖truncObj S f g θ x • scoreVec d p μ σ x‖ ^ 2 ∂(prodKernelMeasure d p μ σ) := by
      set t := ∫ x, ‖truncObj S f g θ x • scoreVec d p μ σ x‖ ∂(prodKernelMeasure d p μ σ)
      have hle : ∫ x, 2 * t * ‖truncObj S f g θ x • scoreVec d p μ σ x‖
            ∂(prodKernelMeasure d p μ σ) ≤
          ∫ x, (t ^ 2 + ‖truncObj S f g θ x • scoreVec d p μ σ x‖ ^ 2)
            ∂(prodKernelMeasure d p μ σ) := by
        refine integral_mono (hYint.norm.const_mul (2 * t))
          ((integrable_const _).add hY.1) fun x ↦ ?_
        nlinarith [sq_nonneg (t - ‖truncObj S f g θ x • scoreVec d p μ σ x‖)]
      rw [integral_const_mul, integral_add (integrable_const _) hY.1, integral_const,
        probReal_univ, smul_eq_mul] at hle
      nlinarith
    exact (sq_le_sq' (by linarith [norm_nonneg (smoothedGrad d S f p g θ σ μ)]) hn).trans hcs
  have hYbound : ∫ x, ‖truncObj S f g θ x • scoreVec d p μ σ x‖ ^ 2
      ∂(prodKernelMeasure d p μ σ) ≤ (g θ (f xStar)) ^ 2 * I * scaleSumSq d σ := by
    calc ∫ x, ‖truncObj S f g θ x • scoreVec d p μ σ x‖ ^ 2 ∂(prodKernelMeasure d p μ σ)
        ≤ ∫ x, (g θ (f xStar)) ^ 2 * ‖scoreVec d p μ σ x‖ ^ 2 ∂(prodKernelMeasure d p μ σ) :=
          integral_mono hY.1 ((integrable_norm_sq_scoreVec_prodKernelMeasure hreg μ hσ).const_mul _)
            fun x ↦ by
              rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
              have h0 := truncObj_nonneg (fun y hy ↦ (hb.2 y hy).1) x
              have hM := truncObj_le hb.1 (fun y hy ↦ (hb.2 y hy).2) x
              exact mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith) hM) (sq_nonneg _)
      _ = (g θ (f xStar)) ^ 2 * ∫ x, ‖scoreVec d p μ σ x‖ ^ 2 ∂(prodKernelMeasure d p μ σ) :=
          integral_const_mul _ _
      _ ≤ (g θ (f xStar)) ^ 2 * (I * scaleSumSq d σ) :=
          mul_le_mul_of_nonneg_left (integral_norm_sq_scoreVec_le hreg μ hσ) (sq_nonneg _)
      _ = (g θ (f xStar)) ^ 2 * I * scaleSumSq d σ := by ring
  have hBne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcoeff : (B : ℝ)⁻¹ + (((B - 1 : ℕ) : ℝ) / (B : ℝ)) = 1 := by
    rw [Nat.cast_sub hB, Nat.cast_one]; field_simp [hBne]; ring
  rw [hmc.2]
  calc (B : ℝ)⁻¹ * (∫ x, ‖truncObj S f g θ x • scoreVec d p μ σ x‖ ^ 2
          ∂(prodKernelMeasure d p μ σ)) +
        (((B - 1 : ℕ) : ℝ) / (B : ℝ)) * ‖smoothedGrad d S f p g θ σ μ‖ ^ 2
      ≤ (B : ℝ)⁻¹ * ((g θ (f xStar)) ^ 2 * I * scaleSumSq d σ) +
        (((B - 1 : ℕ) : ℝ) / (B : ℝ)) * ((g θ (f xStar)) ^ 2 * I * scaleSumSq d σ) := by
          refine add_le_add
            (mul_le_mul_of_nonneg_left hYbound (inv_nonneg.mpr (Nat.cast_nonneg B)))
            (mul_le_mul_of_nonneg_left (hm_le.trans hYbound)
              (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
    _ = ((B : ℝ)⁻¹ + (((B - 1 : ℕ) : ℝ) / (B : ℝ))) *
          ((g θ (f xStar)) ^ 2 * I * scaleSumSq d σ) := by ring
    _ = (g θ (f xStar)) ^ 2 * I * scaleSumSq d σ := by rw [hcoeff, one_mul]

/-- Isotropic second-moment bound `E[‖mcScoreEstimator‖²] ≤ d * I * g_{*,\theta}² / σ²`
(`\label{lem:mc_second_moment}`). -/
theorem lem_mc_second_moment {d B : ℕ} (hB : 1 ≤ B) {S : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {xStar : EuclideanSpace ℝ (Fin d)}
    {p : ℝ → ℝ} {I K : ℝ} {g : ℝ → ℝ → ℝ} {θ σ : ℝ} (hS : IsCompact S)
    (hf : ContinuousOn f S) (hmax : IsGlobalMaxOn S f xStar)
    (hreg : IsFisherRegularKernel p I K) (hg_mono : IsMonotoneTransform g)
    (hg_nn : IsNonnegTransform g) (hθ : 0 < θ) (hσ : 0 < σ)
    (μ : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun X ↦ ‖mcScoreEstimator d B S f p g θ (fun _ ↦ σ) μ X‖ ^ 2)
        (batchMeasure d B p μ (fun _ ↦ σ)) ∧
      ∫ X, ‖mcScoreEstimator d B S f p g θ (fun _ ↦ σ) μ X‖ ^ 2
          ∂(batchMeasure d B p μ (fun _ ↦ σ)) ≤
        (d : ℝ) * I * (g θ (f xStar)) ^ 2 / σ ^ 2 := by
  have han := lem_mc_second_moment_aniso hB hS hf hmax hreg hg_mono hg_nn hθ
    (fun _ : Fin d ↦ hσ) μ
  refine ⟨han.1, han.2.trans_eq ?_⟩
  rw [scaleSumSq_const, inv_pow, div_eq_mul_inv]; ring

/-- Joint measurability of `(μ, X) ↦ mcScoreEstimator ... μ X`. -/
lemma measurable_mcScoreEstimator {d B : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {p : ℝ → ℝ} {I K : ℝ} {g : ℝ → ℝ → ℝ} {θ : ℝ}
    {σ : Fin d → ℝ} (hS : IsCompact S) (hf : ContinuousOn f S)
    (hreg : IsFisherRegularKernel p I K) (hg_mono : Monotone (g θ)) :
    Measurable (fun q : EuclideanSpace ℝ (Fin d) × (Fin B → EuclideanSpace ℝ (Fin d)) ↦
      mcScoreEstimator d B S f p g θ σ q.1 q.2) := by
  have hr := isFisherRegularKernel_iff.mp hreg
  have htr : Measurable (truncObj S f g θ) := measurable_truncObj hS hf hg_mono
  have hsc : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      scoreVec d p q.1 σ q.2) := by
    rw [show (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        scoreVec d p q.1 σ q.2) = fun q ↦ WithLp.toLp 2 fun i : Fin d ↦
          -((σ i)⁻¹ * (deriv p ((q.2 i - q.1 i) / σ i) / p ((q.2 i - q.1 i) / σ i))) from by
      funext q; rw [scoreVec_def]; simp_rw [kernelScore_def]]
    refine (PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval fun i ↦ ?_)
    have hcoord : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (q.2 i - q.1 i) / σ i) :=
      ((((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp continuous_snd).sub
        ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp
          continuous_fst)).div_const _).measurable
    exact (continuous_neg.measurable.comp ((continuous_const_mul (σ i)⁻¹).measurable.comp
      (((measurable_deriv p).div hr.1.continuous.measurable).comp hcoord)))
  rw [show (fun q : EuclideanSpace ℝ (Fin d) × (Fin B → EuclideanSpace ℝ (Fin d)) ↦
      mcScoreEstimator d B S f p g θ σ q.1 q.2) =
      fun q ↦ (B : ℝ)⁻¹ • ∑ k : Fin B,
        truncObj S f g θ (q.2 k) • scoreVec d p q.1 σ (q.2 k) from
    funext fun q ↦ mcScoreEstimator_def ..]
  refine (continuous_const_smul (B : ℝ)⁻¹).measurable.comp
    (Finset.measurable_sum Finset.univ fun k _ ↦ ?_)
  exact (htr.comp ((measurable_pi_apply k).comp measurable_snd)).smul
    (hsc.comp (measurable_fst.prodMk ((measurable_pi_apply k).comp measurable_snd)))

end SmoothnessAndMonteCarlo

end Papers.arxiv_2605_27316
