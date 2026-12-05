module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandros Kouridakis, Anay Mehrotra, Alkis
   Kalavasis, Constantine Caramanis, "Linear Regression with Unknown Truncation Beyond Gaussian
   Features", arXiv:2602.12534 (v2), https://arxiv.org/abs/2602.12534. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_12534.SurvivalLowerBound
public import Papers.arxiv_2602_12534.TruncationSetLearning
public import TauCeti.Probability.Quantile

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Approximate Gradient Sampler and Total Variation Bounds

Formalization of Algorithm 4 (`alg:gradientSampler`), comparison measures, total-variation bounds
(`lem:tvDistanceBound`), layer-cake TV inequalities, and $M$-free second-moment bounds from
Section 3.3 and Appendix D of *Linear Regression with Unknown Truncation Beyond Gaussian Features*
(`arXiv:2602.12534v2`), proved under standard Lean axioms (with bias and second-moment bounds
completed in `GradientSamplerBounds`):

1. **Algorithm 4 (`alg:gradientSampler`)**: `unifIooMeasure`, `GradientSamplerSeed`,
   `gradientSamplerSeedMeasure`, `gradientSamplerVec`, `measurable_gradientSamplerVec`, comparison
   measures `gradientSamplerObsMeasure`, `idealPosGradMeasure`, `idealModelGradMeasure`, inverse
   transform pushforward laws, `memLp_two_gradientSamplerVec`, and `integral_gradientSamplerVec_eq`.
2. **Total variation bounds (`lem:tvDistanceBound`)**: `tvDist_compProd_le_of_bound`,
   `tvDist_truncatedModelMeasure_idealPosGradMeasure_le`,
   `tvDist_gradientSamplerObsMeasure_idealModelGradMeasure_le`.
3. **Layer-cake TV and moment bridge lemmas**: `abs_integral_sub_le_of_ae_mem_Icc_zero_tvDist`,
   `abs_integral_id_sub_le_of_ae_mem_Icc_tvDist`, `abs_integral_sq_sub_le_of_ae_mem_Icc_tvDist`,
   `gradPerturbedNLL_eq_integral_idealMeasures`, `integral_norm_sq_obsFeatureMeasure_le`, and
   `integral_norm_obsFeatureMeasure_le`.

## Main declarations

- `Papers.«arxiv-2602.12534».unifIooMeasure`, `Papers.«arxiv-2602.12534».GradientSamplerSeed`
- `Papers.«arxiv-2602.12534».gradientSamplerSeedMeasure`
- `Papers.«arxiv-2602.12534».gradientSamplerVec`
- `Papers.«arxiv-2602.12534».gradientSamplerObsMeasure`
- `Papers.«arxiv-2602.12534».idealPosGradMeasure`, `Papers.«arxiv-2602.12534».idealModelGradMeasure`
- `Papers.«arxiv-2602.12534».tvDist_truncatedModelMeasure_idealPosGradMeasure_le`
- `Papers.«arxiv-2602.12534».tvDist_gradientSamplerObsMeasure_idealModelGradMeasure_le`
- `Papers.«arxiv-2602.12534».gradPerturbedNLL_eq_integral_idealMeasures`

## Source correspondence

- `alg:gradientSampler`: `gradientSamplerSeedMeasure`, `gradientSamplerVec`,
  `hasLaw_samplerPair_gradientSamplerSeedMeasure`, `integral_gradientSamplerVec_eq`
- `lem:tvDistanceBound`: `tvDist_truncatedModelMeasure_idealPosGradMeasure_le`,
  `tvDist_gradientSamplerObsMeasure_idealModelGradMeasure_le`

-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Real Filter TauCeti.Probability
open scoped BigOperators ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2602_12534

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

private lemma integrable_integral_compProd {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α} [SFinite μ]
    {κ : Kernel α β} [IsSFiniteKernel κ] {f : α × β → E} (hf : Integrable f (μ ⊗ₘ κ)) :
    Integrable (fun x ↦ ∫ y, f (x, y) ∂(κ x)) μ := by
  rw [Measure.compProd] at hf; simpa using hf.integral_compProd

private lemma integral_sq_ge_sq_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Integrable f μ)
    (hf2 : Integrable (fun ω ↦ f ω ^ 2) μ) : (∫ ω, f ω ∂μ) ^ 2 ≤ ∫ ω, f ω ^ 2 ∂μ := by
  set m := ∫ ω, f ω ∂μ
  have hnn : 0 ≤ ∫ ω, (f ω - m) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have h1 := integral_sub (hf2.add (integrable_const (m ^ 2))) (hf.const_mul (2 * m))
  have h2 := integral_add hf2 (integrable_const (m ^ 2))
  have h3 : ∫ ω, 2 * m * f ω ∂μ = 2 * m * m := integral_const_mul _ _
  rw [show (fun ω ↦ (f ω - m) ^ 2) = fun ω ↦ (f ω ^ 2 + m ^ 2) - 2 * m * f ω from
    funext fun _ ↦ by ring] at hnn
  dsimp only [Pi.sub_apply, Pi.add_apply] at h1 h2
  linarith only [hnn, h1, h2, h3, show ∫ _ : Ω, m ^ 2 ∂μ = m ^ 2 by simp]

theorem integral_mul_le_sqrt_mul_sqrt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf2 : Integrable (fun ω ↦ f ω ^ 2) μ) (hg2 : Integrable (fun ω ↦ g ω ^ 2) μ)
    (hfg : Integrable (fun ω ↦ f ω * g ω) μ) :
    |∫ ω, f ω * g ω ∂μ| ≤ Real.sqrt (∫ ω, f ω ^ 2 ∂μ) * Real.sqrt (∫ ω, g ω ^ 2 ∂μ) := by
  set A := ∫ ω, f ω ^ 2 ∂μ; set B := ∫ ω, g ω ^ 2 ∂μ; set C := ∫ ω, f ω * g ω ∂μ
  have hA : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hq : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * C + B := fun t ↦ by
    have hnn : 0 ≤ ∫ ω, (t * f ω - g ω) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have h1 := integral_add ((hf2.const_mul (t ^ 2)).sub (hfg.const_mul (2 * t))) hg2
    have h2 := integral_sub (hf2.const_mul (t ^ 2)) (hfg.const_mul (2 * t))
    have h3 : ∫ ω, t ^ 2 * f ω ^ 2 ∂μ = t ^ 2 * A := integral_const_mul _ _
    have h4 : ∫ ω, 2 * t * (f ω * g ω) ∂μ = 2 * t * C := integral_const_mul _ _
    rw [show (fun ω ↦ (t * f ω - g ω) ^ 2) = fun ω ↦
      (t ^ 2 * f ω ^ 2 - 2 * t * (f ω * g ω)) + g ω ^ 2 from funext fun _ ↦ by ring] at hnn
    dsimp only [Pi.add_apply, Pi.sub_apply] at h1 h2; linarith only [hnn, h1, h2, h3, h4]
  have hC2 : C ^ 2 ≤ A * B := by
    rcases eq_or_lt_of_le hA with hA0 | hA_pos
    · by_contra hgt; push Not at hgt
      have hC_ne : C ≠ 0 := fun hC0 ↦ by simp [← hA0, hC0] at hgt
      have h := hq ((B + 1) / (2 * C))
      rw [← hA0, mul_zero, zero_sub, show 2 * ((B + 1) / (2 * C)) * C = B + 1 by
        field_simp [hC_ne]] at h; linarith only [h]
    · have h := hq (C / A)
      rw [show (C / A) ^ 2 * A - 2 * (C / A) * C + B = B - C ^ 2 / A by
        field_simp [hA_pos.ne']; ring] at h
      linarith only [(div_le_iff₀ hA_pos).mp (sub_nonneg.mp h)]
  rw [← Real.sqrt_sq_eq_abs C, ← Real.sqrt_mul hA]; exact Real.sqrt_le_sqrt hC2

theorem measurable_integral_id_truncatedNormalMeasure {d : ℕ} (u : EuclideanSpace ℝ (Fin d))
    {T : Set ℝ} (hT : MeasurableSet T) :
    Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦
      ∫ y : ℝ, y ∂(truncatedNormalMeasure ⟪u, x⟫_ℝ 1 T)) := by
  have heq : (fun x : Euc d ↦ ∫ y : ℝ, y ∂(truncatedNormalMeasure ⟪u, x⟫_ℝ 1 T)) = fun x ↦
      (survivalProb x u T)⁻¹ * ∫ y : ℝ, T.indicator (fun _ ↦ (1 : ℝ)) y *
        (y * gaussianPDFReal ⟪u, x⟫_ℝ 1 y) := by
    ext x; rw [integral_truncatedNormalMeasure_eq_indicator ⟪u, x⟫_ℝ hT (fun z ↦ z),
      survivalProb_def]
    exact congrArg _ (integral_congr_ae (ae_of_all _ fun z ↦ by by_cases hz : z ∈ T <;> simp [hz]))
  have hc : Continuous (fun p : Euc d × ℝ ↦ p.2 * gaussianPDFReal ⟪u, p.1⟫_ℝ 1 p.2) := by
    simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one]; fun_prop
  rw [heq]; exact (measurable_survivalProb u hT).inv.mul
    (((measurable_const.indicator hT).comp measurable_snd).stronglyMeasurable.mul
      hc.stronglyMeasurable).integral_prod_right'.measurable

theorem truncatedNormalKernel_eq_of_pos {d : ℕ} (w x : EuclideanSpace ℝ (Fin d)) {T : Set ℝ}
    (hx : 0 < (gaussianReal ⟪w, x⟫_ℝ 1).real T) :
    truncatedNormalKernel w T x = truncatedNormalMeasure ⟪w, x⟫_ℝ 1 T := by
  rw [← survivalProb_def] at hx
  rw [truncatedNormalKernel_apply, ite_eq_left_iff]; exact fun h ↦ absurd hx h

/-! ### Section 1: Algorithm 4 (`alg:gradientSampler`) and Comparison Measures -/

section AlgorithmAndMeasures

/-- Canonical uniform probability measure on the open unit interval `(0, 1)`. -/
@[expose] def unifIooMeasure : Measure (Set.Ioo (0 : ℝ) 1) :=
  (volume.restrict (Set.Ioo (0 : ℝ) 1)).comap Subtype.val
theorem unifIooMeasure_def :
    unifIooMeasure = (volume.restrict (Set.Ioo (0 : ℝ) 1)).comap Subtype.val := rfl
instance isProbabilityMeasure_unifIooMeasure : IsProbabilityMeasure unifIooMeasure := ⟨by
  rw [unifIooMeasure_def, (MeasurableEmbedding.subtype_coe measurableSet_Ioo).comap_apply,
    Set.image_univ, Subtype.range_coe, Measure.restrict_apply' measurableSet_Ioo, Set.inter_self,
    Real.volume_Ioo, sub_zero, ENNReal.ofReal_one]⟩

/-- Subtype coercion pushes `unifIooMeasure` forward to `volume.restrict (Set.Ioo 0 1)`. -/
theorem measurePreserving_coe_unifIooMeasure :
    MeasurePreserving (Subtype.val : Set.Ioo (0 : ℝ) 1 → ℝ) unifIooMeasure
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  refine ⟨measurable_subtype_coe, ?_⟩; ext s hs
  rw [Measure.map_apply measurable_subtype_coe hs, unifIooMeasure_def,
    (MeasurableEmbedding.subtype_coe measurableSet_Ioo).comap_apply,
    Set.image_preimage_eq_inter_range, Subtype.range_coe,
    Measure.restrict_apply' measurableSet_Ioo, Measure.restrict_apply hs, Set.inter_assoc,
    Set.inter_self]

/-- Inverse transform sampling from `unifIooMeasure` via `Measure.quantile`. -/
theorem measurePreserving_quantile_unifIooMeasure (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun u : Set.Ioo (0 : ℝ) 1 ↦ μ.quantile (u : ℝ)) unifIooMeasure μ :=
  (Measure.measurePreserving_quantile μ).comp measurePreserving_coe_unifIooMeasure

/-- Seed space for Algorithm 4 (`alg:gradientSampler`). -/
abbrev GradientSamplerSeed (d : ℕ) :=
  (EuclideanSpace ℝ (Fin d) × ℝ) × (EuclideanSpace ℝ (Fin d) × Set.Ioo (0 : ℝ) 1)

/-- Seed distribution $\hat{\mathcal{D}}_S \otimes (\mathcal{D}_{\mathrm{obs}} \otimes
\mathrm{Unif}(0, 1))$ for Algorithm 4. -/
@[expose] def gradientSamplerSeedMeasure {d : ℕ} (D : Measure (EuclideanSpace ℝ (Fin d)))
    (wStar : EuclideanSpace ℝ (Fin d)) (SStar : Set ℝ) : Measure (GradientSamplerSeed d) :=
  (truncatedModelMeasure D wStar SStar).prod ((obsFeatureMeasure D wStar SStar).prod unifIooMeasure)
theorem gradientSamplerSeedMeasure_def {d : ℕ} (D : Measure (EuclideanSpace ℝ (Fin d)))
    (wStar : EuclideanSpace ℝ (Fin d)) (SStar : Set ℝ) :
    gradientSamplerSeedMeasure D wStar SStar = (truncatedModelMeasure D wStar SStar).prod
      ((obsFeatureMeasure D wStar SStar).prod unifIooMeasure) := rfl
theorem isProbabilityMeasure_gradientSamplerSeedMeasure {d : ℕ}
    (D : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure D]
    (wStar : EuclideanSpace ℝ (Fin d)) {SStar : Set ℝ} (hSStar : MeasurableSet SStar)
    (hpos : 0 < expectedSurvivalProb D wStar SStar) :
    IsProbabilityMeasure (gradientSamplerSeedMeasure D wStar SStar) := by
  have := isProbabilityMeasure_obsFeatureMeasure D wStar hSStar hpos
  have := isProbabilityMeasure_truncatedModelMeasure D wStar hSStar hpos
  rw [gradientSamplerSeedMeasure_def]; infer_instance

/-- Stochastic gradient $g(w) = \tilde{z} \cdot \tilde{x} - \hat{y} \cdot \hat{x}$ returned by
Algorithm 4 (`alg:gradientSampler`, `main.tex` L2428–2430). -/
@[expose] def gradientSamplerVec {d kS : ℕ} (l r : Fin kS → ℝ) (ζ : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (ξ : GradientSamplerSeed d) : EuclideanSpace ℝ (Fin d) :=
  (dgtTruncatedGaussianMeasure l r ⟪w, ξ.2.1⟫_ℝ ζ).quantile (ξ.2.2 : ℝ) • ξ.2.1 - ξ.1.2 • ξ.1.1
theorem gradientSamplerVec_def {d kS : ℕ} (l r : Fin kS → ℝ) (ζ : ℝ) :
    gradientSamplerVec (d := d) l r ζ = fun w ξ ↦
      (dgtTruncatedGaussianMeasure l r ⟪w, ξ.2.1⟫_ℝ ζ).quantile (ξ.2.2 : ℝ) • ξ.2.1 -
        ξ.1.2 • ξ.1.1 := rfl
@[simp] theorem gradientSamplerVec_apply {d kS : ℕ} (l r : Fin kS → ℝ) (ζ : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (ξ : GradientSamplerSeed d) :
    gradientSamplerVec l r ζ w ξ =
      (dgtTruncatedGaussianMeasure l r ⟪w, ξ.2.1⟫_ℝ ζ).quantile (ξ.2.2 : ℝ) • ξ.2.1 -
        ξ.1.2 • ξ.1.1 := rfl

/-- Joint Borel measurability of `(w, ξ) ↦ gradientSamplerVec l r ζ w ξ`. -/
theorem measurable_gradientSamplerVec {d kS : ℕ} (l r : Fin kS → ℝ) (ζ : ℝ) :
    Measurable (Function.uncurry (gradientSamplerVec (d := d) l r ζ)) := by
  have hbase := Measure.measurable_quantile_cdf_family
    (fun t ↦ dgtTruncatedGaussianMeasure l r t ζ) (measurable_dgtTruncatedGaussianMeasure l r ζ)
    (fun _ ↦ isProbabilityMeasure_dgtTruncatedGaussianMeasure l r _ ζ)
  have hin : Measurable fun p : Euc d × GradientSamplerSeed d ↦ ⟪p.1, p.2.2.1⟫_ℝ :=
    (continuous_fst.inner (continuous_fst.comp (continuous_snd.comp continuous_snd))).measurable
  exact ((hbase.comp (hin.prodMk (measurable_snd.comp (measurable_snd.comp measurable_snd)))).smul
    (measurable_fst.comp (measurable_snd.comp measurable_snd))).sub
    ((measurable_snd.comp (measurable_fst.comp measurable_snd)).smul
      (measurable_fst.comp (measurable_fst.comp measurable_snd)))

/-- Approximate model response distribution $\tilde{\mathcal{D}}_{w, S}$ (`main.tex` L2444). -/
@[expose] def gradientSamplerObsMeasure {d kS : ℕ} (D : Measure (EuclideanSpace ℝ (Fin d)))
    (wStar w : EuclideanSpace ℝ (Fin d)) (SStar : Set ℝ) (l r : Fin kS → ℝ) (ζ : ℝ) :
    Measure (EuclideanSpace ℝ (Fin d) × ℝ) :=
  (obsFeatureMeasure D wStar SStar) ⊗ₘ dgtTruncatedGaussianKernel l r w ζ
theorem gradientSamplerObsMeasure_def {d kS : ℕ} (D : Measure (EuclideanSpace ℝ (Fin d)))
    (wStar w : EuclideanSpace ℝ (Fin d)) (SStar : Set ℝ) (l r : Fin kS → ℝ) (ζ : ℝ) :
    gradientSamplerObsMeasure D wStar w SStar l r ζ =
      (obsFeatureMeasure D wStar SStar) ⊗ₘ dgtTruncatedGaussianKernel l r w ζ := rfl
theorem isProbabilityMeasure_gradientSamplerObsMeasure {d kS : ℕ}
    (D : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure D]
    (wStar w : EuclideanSpace ℝ (Fin d)) {SStar : Set ℝ} (hSStar : MeasurableSet SStar)
    (hpos : 0 < expectedSurvivalProb D wStar SStar) (l r : Fin kS → ℝ) (ζ : ℝ) :
    IsProbabilityMeasure (gradientSamplerObsMeasure D wStar w SStar l r ζ) := by
  have := isProbabilityMeasure_obsFeatureMeasure D wStar hSStar hpos
  exact ⟨by rw [gradientSamplerObsMeasure_def, Measure.compProd_apply_univ, measure_univ]⟩

/-- Ideal positive-sample distribution $\hat{\mathcal{Q}}_S$ (`main.tex` L2436, L4519). -/
@[expose] def idealPosGradMeasure {d : ℕ} (D : Measure (EuclideanSpace ℝ (Fin d)))
    (wStar : EuclideanSpace ℝ (Fin d)) (SStar S : Set ℝ) :
    Measure (EuclideanSpace ℝ (Fin d) × ℝ) :=
  (obsFeatureMeasure D wStar SStar) ⊗ₘ truncatedNormalKernel wStar (SStar ∩ S)
theorem idealPosGradMeasure_def {d : ℕ} (D : Measure (EuclideanSpace ℝ (Fin d)))
    (wStar : EuclideanSpace ℝ (Fin d)) (SStar S : Set ℝ) :
    idealPosGradMeasure D wStar SStar S =
      (obsFeatureMeasure D wStar SStar) ⊗ₘ truncatedNormalKernel wStar (SStar ∩ S) := rfl
theorem isProbabilityMeasure_idealPosGradMeasure {d : ℕ}
    (D : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure D]
    (wStar : EuclideanSpace ℝ (Fin d)) {SStar : Set ℝ} (hSStar : MeasurableSet SStar)
    (hpos : 0 < expectedSurvivalProb D wStar SStar) (S : Set ℝ) :
    IsProbabilityMeasure (idealPosGradMeasure D wStar SStar S) := by
  have := isProbabilityMeasure_obsFeatureMeasure D wStar hSStar hpos
  exact ⟨by rw [idealPosGradMeasure_def, Measure.compProd_apply_univ, measure_univ]⟩

/-- Ideal model distribution $\tilde{\mathcal{Q}}_{w, S}$ (`main.tex` L2438, L4519). -/
@[expose] def idealModelGradMeasure {d : ℕ} (D : Measure (EuclideanSpace ℝ (Fin d)))
    (wStar w : EuclideanSpace ℝ (Fin d)) (SStar S : Set ℝ) :
    Measure (EuclideanSpace ℝ (Fin d) × ℝ) :=
  (obsFeatureMeasure D wStar SStar) ⊗ₘ truncatedNormalKernel w S
theorem idealModelGradMeasure_def {d : ℕ} (D : Measure (EuclideanSpace ℝ (Fin d)))
    (wStar w : EuclideanSpace ℝ (Fin d)) (SStar S : Set ℝ) :
    idealModelGradMeasure D wStar w SStar S =
      (obsFeatureMeasure D wStar SStar) ⊗ₘ truncatedNormalKernel w S := rfl
theorem isProbabilityMeasure_idealModelGradMeasure {d : ℕ}
    (D : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure D]
    (wStar w : EuclideanSpace ℝ (Fin d)) {SStar : Set ℝ} (hSStar : MeasurableSet SStar)
    (hpos : 0 < expectedSurvivalProb D wStar SStar) (S : Set ℝ) :
    IsProbabilityMeasure (idealModelGradMeasure D wStar w SStar S) := by
  have := isProbabilityMeasure_obsFeatureMeasure D wStar hSStar hpos
  exact ⟨by rw [idealModelGradMeasure_def, Measure.compProd_apply_univ, measure_univ]⟩

/-- Under `gradientSamplerSeedMeasure`, `ξ ↦ ξ.1` has law `truncatedModelMeasure D wStar SStar`. -/
theorem hasLaw_fst_gradientSamplerSeedMeasure {d : ℕ}
    (D : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure D]
    (wStar : EuclideanSpace ℝ (Fin d)) {SStar : Set ℝ} (hSStar : MeasurableSet SStar)
    (hpos : 0 < expectedSurvivalProb D wStar SStar) :
    HasLaw Prod.fst (truncatedModelMeasure D wStar SStar)
      (gradientSamplerSeedMeasure D wStar SStar) := by
  have := isProbabilityMeasure_obsFeatureMeasure D wStar hSStar hpos
  exact ⟨measurable_fst.aemeasurable, by
    rw [gradientSamplerSeedMeasure_def, Measure.map_fst_prod, measure_univ, one_smul]⟩

private lemma map_prod_unifIooMeasure_quantile_eq_compProd {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] (κ : Kernel α ℝ) [IsMarkovKernel κ] :
    (P.prod unifIooMeasure).map (fun q : α × Set.Ioo (0 : ℝ) 1 ↦
        (q.1, (κ q.1).quantile (q.2 : ℝ))) = P ⊗ₘ κ := by
  let f : α × Set.Ioo (0 : ℝ) 1 → α × ℝ := fun q ↦ (q.1, (κ q.1).quantile (q.2 : ℝ))
  have hf_m : Measurable f := measurable_fst.prodMk
    (Measure.measurable_quantile_cdf_family κ κ.measurable (fun _ ↦ inferInstance))
  refine Measure.ext_prod fun {s t} hs ht ↦ ?_
  rw [Measure.map_apply hf_m (hs.prod ht), Measure.prod_apply ((hs.prod ht).preimage hf_m),
    Measure.compProd_apply (hs.prod ht)]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ s
  · have hqm : Measurable (fun u : Set.Ioo (0 : ℝ) 1 ↦ (κ x).quantile (u : ℝ)) :=
      (Measure.measurable_quantile (κ x)).comp measurable_subtype_coe
    rw [show Prod.mk x ⁻¹' (f ⁻¹' (s ×ˢ t)) = (fun u : Set.Ioo (0 : ℝ) 1 ↦
        (κ x).quantile (u : ℝ)) ⁻¹' t by ext u; simp [f, hx],
      show Prod.mk x ⁻¹' (s ×ˢ t) = t by ext y; simp [hx],
      ← Measure.map_apply hqm ht, (measurePreserving_quantile_unifIooMeasure (κ x)).map_eq]
  · simp [show Prod.mk x ⁻¹' (f ⁻¹' (s ×ˢ t)) = ∅ by ext u; simp [f, hx],
      show Prod.mk x ⁻¹' (s ×ˢ t) = ∅ by ext y; simp [hx]]

/-- Under `gradientSamplerSeedMeasure`, the sampler pair has exact law
`gradientSamplerObsMeasure D wStar w SStar l r ζ`. -/
theorem hasLaw_samplerPair_gradientSamplerSeedMeasure {d kS : ℕ}
    (D : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure D]
    (wStar w : EuclideanSpace ℝ (Fin d)) {SStar : Set ℝ} (hSStar : MeasurableSet SStar)
    (hpos : 0 < expectedSurvivalProb D wStar SStar) (l r : Fin kS → ℝ) (ζ : ℝ) :
    HasLaw (fun ξ : GradientSamplerSeed d ↦
        (ξ.2.1, (dgtTruncatedGaussianMeasure l r ⟪w, ξ.2.1⟫_ℝ ζ).quantile (ξ.2.2 : ℝ)))
      (gradientSamplerObsMeasure D wStar w SStar l r ζ)
      (gradientSamplerSeedMeasure D wStar SStar) := by
  have := isProbabilityMeasure_obsFeatureMeasure D wStar hSStar hpos
  have := isProbabilityMeasure_truncatedModelMeasure D wStar hSStar hpos
  let f : Euc d × Set.Ioo (0 : ℝ) 1 → Euc d × ℝ :=
    fun q ↦ (q.1, (dgtTruncatedGaussianKernel l r w ζ q.1).quantile (q.2 : ℝ))
  have hf_m : Measurable f := measurable_fst.prodMk (Measure.measurable_quantile_cdf_family _
    (dgtTruncatedGaussianKernel l r w ζ).measurable (fun _ ↦ inferInstance))
  have heq : (fun ξ : GradientSamplerSeed d ↦ (ξ.2.1,
      (dgtTruncatedGaussianMeasure l r ⟪w, ξ.2.1⟫_ℝ ζ).quantile (ξ.2.2 : ℝ))) = f ∘ Prod.snd :=
    funext fun ξ ↦ by simp [f, dgtTruncatedGaussianKernel_apply]
  refine ⟨(hf_m.comp measurable_snd).aemeasurable.congr
    (ae_of_all _ fun ξ ↦ congrArg (fun g ↦ g ξ) heq.symm), ?_⟩
  rw [heq, ← Measure.map_map hf_m measurable_snd, gradientSamplerSeedMeasure_def,
    Measure.map_snd_prod, measure_univ, one_smul]
  exact map_prod_unifIooMeasure_quantile_eq_compProd (obsFeatureMeasure D wStar SStar)
    (dgtTruncatedGaussianKernel l r w ζ)

private lemma integrable_sq_dgtTruncatedGaussianMeasure_le {kS : ℕ} (l r : Fin kS → ℝ) (μ ζ : ℝ) :
    let B := ∑ i : Fin kS, (|l i| + |r i|)
    Integrable (fun z : ℝ ↦ z ^ 2) (dgtTruncatedGaussianMeasure l r μ ζ) ∧
      ∫ z : ℝ, z ^ 2 ∂(dgtTruncatedGaussianMeasure l r μ ζ) ≤ max (B ^ 2) 1 := by
  intro B; let S := ⋃ i : Fin kS, Set.Icc (l i) (r i)
  by_cases hne : S.Nonempty
  · have hae : ∀ᵐ z ∂(dgtTruncatedGaussianMeasure l r μ ζ), z ^ 2 ∈ Set.Icc 0 (B ^ 2) :=
      (ae_iff.mpr (dgtTruncatedGaussianMeasure_compl_eq_zero l r μ ζ hne)).mono fun z hz ↦ by
        rcases Set.mem_iUnion.mp hz with ⟨i, hli, hri⟩
        have hsum := Finset.single_le_sum (f := fun j ↦ |l j| + |r j|)
          (fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ i)
        have habs : |z| ≤ B := abs_le.mpr
          ⟨by linarith [neg_abs_le (l i), abs_nonneg (r i), hsum],
            by linarith [le_abs_self (r i), abs_nonneg (l i), hsum]⟩
        exact ⟨sq_nonneg z, (sq_abs z).symm ▸ pow_le_pow_left₀ (abs_nonneg z) habs 2⟩
    have hint := Integrable.of_mem_Icc 0 (B ^ 2) (continuous_id.pow 2).aemeasurable hae
    exact ⟨hint, ((integral_mono_ae hint (integrable_const _) (hae.mono fun _ h ↦ h.2)).trans_eq
      (by simp)).trans (le_max_left _ _)⟩
  · have heq := dgtTruncatedGaussianMeasure_of_not_nonempty l r μ ζ hne
    have hm2 : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
    have hvar : ∫ z : ℝ, z ^ 2 ∂(gaussianReal 0 1) = 1 := by
      have hv := variance_id_gaussianReal (μ := (0 : ℝ)) (v := 1)
      rw [variance_eq_sub hm2] at hv; simpa using hv
    rw [heq]; exact ⟨hm2.integrable_sq, hvar.le.trans (le_max_right _ _)⟩

/-- For any `(l, r, ζ, w)`, `(x, z) ↦ z • x` belongs to $L^2(\tilde{\mathcal{D}}_{w, S})$. -/
theorem memLp_two_smul_gradientSamplerObsMeasure {d kS : ℕ}
    {D : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure D]
    {wStar : EuclideanSpace ℝ (Fin d)} {SStar : Set ℝ} {α Λ M : ℝ}
    (hSStar : MeasurableSet SStar) (hmass : HasSurvivalMass D wStar SStar α)
    (hmom : HasFeatureMomentBounds D Λ M) (l r : Fin kS → ℝ) (ζ : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    MemLp (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ q.2 • q.1) 2
      (gradientSamplerObsMeasure D wStar w SStar l r ζ) := by
  let Dobs := obsFeatureMeasure D wStar SStar
  have := isProbabilityMeasure_obsFeatureMeasure D wStar hSStar hmass.expectedSurvivalProb_pos
  let C := max ((∑ i : Fin kS, (|l i| + |r i|)) ^ 2) 1
  have hsq : ∀ x : Euc d, (fun y : ℝ ↦ ‖y • x‖ ^ 2) = fun y ↦ y ^ 2 * ‖x‖ ^ 2 := fun x ↦
    funext fun y ↦ by rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hint_prod : Integrable (fun q : Euc d × ℝ ↦ ‖q.2 • q.1‖ ^ 2)
      (Dobs ⊗ₘ dgtTruncatedGaussianKernel l r w ζ) := by
    rw [Measure.integrable_compProd_iff (f := fun q : Euc d × ℝ ↦ ‖q.2 • q.1‖ ^ 2)
      ((continuous_snd.smul continuous_fst).norm.pow 2).aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun x ↦ by
      rw [hsq]; exact (integrable_sq_dgtTruncatedGaussianMeasure_le l r ⟪w, x⟫_ℝ ζ).1.mul_const _,
      ((integrable_obsFeatureMeasure hSStar hmom.integrable_norm_sq).const_mul C).mono'
        (((continuous_snd.smul continuous_fst).norm.pow
          2).norm.stronglyMeasurable.integral_kernel_prod_right
          (f := fun x y ↦ ‖‖(x, y).2 • (x, y).1‖ ^ 2‖)
          (κ := dgtTruncatedGaussianKernel l r w ζ)).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by
          simp only [Real.norm_of_nonneg (sq_nonneg _)]
          rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _),
            dgtTruncatedGaussianKernel_apply, hsq, integral_mul_const]
          exact mul_le_mul_of_nonneg_right
            (integrable_sq_dgtTruncatedGaussianMeasure_le l r ⟪w, x⟫_ℝ ζ).2 (sq_nonneg _))⟩
  rw [gradientSamplerObsMeasure_def]
  exact (memLp_two_iff_integrable_sq_norm
    (continuous_snd.smul continuous_fst).aestronglyMeasurable).mpr
    (hint_prod.congr (ae_of_all _ fun q ↦ by simp))

private lemma memLp_two_integral_sq_le_of_psiOrliczNorm_one {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} (hXm : AEStronglyMeasurable X μ)
    (hmem : MemOrliczPsi 1 X μ) {K : ℝ} (hK : 0 < K) (hle : psiOrliczNorm 1 X μ ≤ K) :
    MemLp X 2 μ ∧ ∫ ω, X ω ^ 2 ∂μ ≤ 8 * K ^ 2 := by
  let KNN : ℝ≥0 := ⟨K, hK.le⟩
  have hKNN : 0 < KNN := NNReal.coe_pos.mp (by exact hK : 0 < (KNN : ℝ))
  have hlint : ∫⁻ ω, ENNReal.ofReal (Real.exp (|X ω| / (KNN : ℝ))) ∂μ ≤ 2 := by
    simpa only [Real.rpow_one] using (eOrliczPsiNorm_le_coe_iff_lintegral_exp_le_two one_pos
      hXm hKNN).mp (by
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_toReal hmem, ← psiOrliczNorm_def]
        exact ENNReal.ofReal_le_ofReal hle)
  have hpt : ∀ ω, ENNReal.ofReal (X ω ^ 2 / (4 * K ^ 2)) ≤
      ENNReal.ofReal (Real.exp (|X ω| / (KNN : ℝ))) := fun ω ↦ ENNReal.ofReal_le_ofReal <| by
    have hsq := pow_le_pow_left₀ (by positivity)
      (by linarith [Real.add_one_le_exp ((|X ω| / K) / 2)] :
        (|X ω| / K) / 2 ≤ Real.exp ((|X ω| / K) / 2)) 2
    rw [← Real.exp_nat_mul, Nat.cast_ofNat, show (2 : ℝ) * ((|X ω| / K) / 2) = |X ω| / (KNN : ℝ)
      from by change (2 : ℝ) * _ = |X ω| / K; ring] at hsq
    rwa [show X ω ^ 2 / (4 * K ^ 2) = ((|X ω| / K) / 2) ^ 2 by rw [div_pow, div_pow, sq_abs]; ring]
  have hlint_sq : ∫⁻ ω, ENNReal.ofReal (X ω ^ 2) ∂μ ≤ ENNReal.ofReal (8 * K ^ 2) := by
    rw [show (fun ω ↦ ENNReal.ofReal (X ω ^ 2)) = fun ω ↦
        ENNReal.ofReal (4 * K ^ 2) * ENNReal.ofReal (X ω ^ 2 / (4 * K ^ 2)) by
      ext ω; rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp [hK.ne'],
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact (mul_le_mul_of_nonneg_left ((lintegral_mono hpt).trans hlint) zero_le).trans_eq
      (by rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring)
  have hint_sq : Integrable (fun ω ↦ X ω ^ 2) μ := ⟨hXm.pow 2, by
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ sq_nonneg _)]
    exact hlint_sq.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨(memLp_two_iff_integrable_sq_norm hXm).mpr (by simpa [Real.norm_eq_abs] using hint_sq),
    ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
    hint_sq.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hlint_sq

private lemma integral_inner_sq_obsFeatureMeasure_le {d : ℕ} {D : Measure (Euc d)}
    [IsProbabilityMeasure D] {wStar : Euc d} {SStar : Set ℝ} {α Λ M : ℝ}
    (hSStar : MeasurableSet SStar) (hmass : HasSurvivalMass D wStar SStar α)
    (hmom : HasFeatureMomentBounds D Λ M) (u : Euc d) :
    Integrable (fun x ↦ ⟪u, x⟫_ℝ ^ 2) (obsFeatureMeasure D wStar SStar) ∧
      ∫ x, ⟪u, x⟫_ℝ ^ 2 ∂(obsFeatureMeasure D wStar SStar) ≤ (Λ ^ 2 / α) * ‖u‖ ^ 2 := by
  have hint : Integrable (fun x ↦ ⟪u, x⟫_ℝ ^ 2) D := by
    simpa [real_inner_comm] using (hmom.2.2.1 u).integrable_sq
  have hb := integral_obsFeatureMeasure_bounds hSStar hmass hint (fun _ ↦ sq_nonneg _)
  have h2 : ∫ x, ⟪u, x⟫_ℝ ^ 2 ∂D ≤ Λ ^ 2 * ‖u‖ ^ 2 := by
    simpa [real_inner_comm] using hmom.integral_inner_sq_le u
  exact ⟨integrable_obsFeatureMeasure hSStar hint,
    ((hb.2.1.trans hb.2.2).trans (mul_le_mul_of_nonneg_left h2
      (one_div_nonneg.mpr hmass.1.le))).trans_eq (by rw [one_div]; ring)⟩

/-- Population cross-moment norm bound:
$\|\nu_{\mathrm{obs}}\|_2 \le \frac{3\Lambda}{2\alpha} + \frac{\Lambda^2}{\alpha} \|w^\star\|_2$. -/
theorem norm_obsCrossMoment_le {d : ℕ} {D : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure D] {wStar : EuclideanSpace ℝ (Fin d)} {SStar : Set ℝ} {α Λ M : ℝ}
    (hSStar : MeasurableSet SStar) (hmass : HasSurvivalMass D wStar SStar α)
    (hmom : HasFeatureMomentBounds D Λ M) :
    ‖obsCrossMoment D wStar SStar‖ ≤ 3 * Λ / (2 * α) + (Λ ^ 2 / α) * ‖wStar‖ := by
  let Dobs := obsFeatureMeasure D wStar SStar
  have := isProbabilityMeasure_obsFeatureMeasure D wStar hSStar hmass.expectedSurvivalProb_pos
  set m := obsCrossMoment D wStar SStar
  by_cases hm0 : m = 0
  · have := hmom.1; have := hmass.1; simp only [hm0, norm_zero]; positivity
  · have hpos : 0 < ‖m‖ := norm_pos_iff.mpr hm0
    let v : Euc d := ‖m‖⁻¹ • m
    have hv : ‖v‖ = 1 := by simp [v, norm_smul, inv_mul_cancel₀ hpos.ne']
    have hv_inner : ‖m‖ = |⟪v, m⟫_ℝ| := by
      rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, inv_mul_eq_div, sq,
        mul_div_cancel_right₀ _ hpos.ne', abs_of_pos hpos]
    have hlin2 : Integrable (fun x : Euc d ↦ ⟪wStar, x⟫_ℝ • x) Dobs :=
      ((integrable_obsFeatureMeasure hSStar hmom.integrable_norm_sq).const_mul ‖wStar‖).mono'
        ((innerSL ℝ wStar).continuous.smul continuous_id).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by
          rw [norm_smul, Real.norm_eq_abs, sq]
          exact (mul_le_mul_of_nonneg_right (abs_real_inner_le_norm wStar x)
            (norm_nonneg x)).trans_eq (by ring))
    have hint_res : Integrable (fun x : Euc d ↦
        ((∫ y, y ∂(truncatedNormalMeasure ⟪wStar, x⟫_ℝ 1 SStar)) - ⟪wStar, x⟫_ℝ) • x) Dobs := by
      have hm1 := measurable_integral_id_truncatedNormalMeasure wStar hSStar
      have hZ := hmass.expectedSurvivalProb_pos
      dsimp only [Dobs]; rw [obsFeatureMeasure_def, integrable_withDensity_iff_integrable_smul'
        ((measurable_survivalProb wStar hSStar).div_const _).ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      refine (hmom.integrable_norm.const_mul (3 / 2 / expectedSurvivalProb D wStar SStar)).mono'
        ((((measurable_survivalProb wStar hSStar).div_const _).ennreal_ofReal).ennreal_toReal
          |>.aestronglyMeasurable.smul ((hm1.sub (continuous_const.inner
            continuous_id).measurable).aestronglyMeasurable.smul
              continuous_id.aestronglyMeasurable)) (ae_of_all _ fun x ↦ ?_)
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg, ENNReal.toReal_ofReal
        (div_nonneg (survivalProb_nonneg x wStar SStar) hZ.le), Real.norm_eq_abs]
      rcases eq_or_lt_of_le (survivalProb_nonneg x wStar SStar) with hp0 | hp_pos
      · rw [← hp0, zero_div, zero_mul]; positivity
      · have h2 := (mul_le_mul_of_nonneg_left (abs_truncatedNormalMeasure_mean_sub_le
          ⟪wStar, x⟫_ℝ hSStar hp_pos) hp_pos.le).trans
          (mul_sqrt_two_log_inv_add_one_le hp_pos.le (survivalProb_le_one x wStar SStar))
        convert div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (norm_nonneg x))
          hZ.le using 1 <;> ring
    have hm_split : m = (∫ x, ((∫ y, y ∂(truncatedNormalMeasure ⟪wStar, x⟫_ℝ 1 SStar)) -
        ⟪wStar, x⟫_ℝ) • x ∂Dobs) + ∫ x, ⟪wStar, x⟫_ℝ • x ∂Dobs := by
      dsimp only [m, Dobs]; rw [← integral_add hint_res hlin2, obsCrossMoment_def]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by
        dsimp only [Pi.add_apply]; rw [sub_smul, sub_add_cancel])
    have hcomm1 := (innerSL ℝ v).integral_comp_comm hint_res
    have hcomm2 := (innerSL ℝ v).integral_comp_comm hlin2
    dsimp only [Function.comp_def, innerSL_apply_apply] at hcomm1 hcomm2
    have hres_bd : |∫ x, ⟪v, ((∫ y, y ∂(truncatedNormalMeasure ⟪wStar, x⟫_ℝ 1 SStar)) -
        ⟪wStar, x⟫_ℝ) • x⟫_ℝ ∂Dobs| ≤ 3 * Λ / (2 * α) := by
      simpa [inner_smul_right] using abs_integral_inner_truncatedResidual_le hSStar hmass hmom hv
    have hcross_bd : |∫ x, ⟪v, ⟪wStar, x⟫_ℝ • x⟫_ℝ ∂Dobs| ≤ (Λ ^ 2 / α) * ‖wStar‖ := by
      have hsq_u : ∀ u : Euc d, Real.sqrt (∫ x, ⟪u, x⟫_ℝ ^ 2 ∂Dobs) ≤ (Λ / Real.sqrt α) * ‖u‖ :=
        fun u ↦ (Real.sqrt_le_sqrt (integral_inner_sq_obsFeatureMeasure_le hSStar hmass hmom
          u).2).trans_eq <| by
            rw [show (Λ ^ 2 / α) * ‖u‖ ^ 2 = ((Λ / Real.sqrt α) * ‖u‖) ^ 2 by
              rw [mul_pow, div_pow, Real.sq_sqrt hmass.1.le],
              Real.sqrt_sq (by have := hmom.1; positivity)]
      have hint_prod : Integrable (fun x : Euc d ↦ ⟪wStar, x⟫_ℝ * ⟪v, x⟫_ℝ) Dobs :=
        ((innerSL ℝ v).integrable_comp hlin2).congr (ae_of_all _ fun x ↦ by
          dsimp only [Function.comp_def]; rw [innerSL_apply_apply, inner_smul_right, mul_comm])
      rw [show (fun x : Euc d ↦ ⟪v, ⟪wStar, x⟫_ℝ • x⟫_ℝ) = fun x ↦ ⟪wStar, x⟫_ℝ * ⟪v, x⟫_ℝ from
        funext fun x ↦ inner_smul_right _ _ _]
      calc |∫ x, ⟪wStar, x⟫_ℝ * ⟪v, x⟫_ℝ ∂Dobs|
          ≤ Real.sqrt (∫ x, ⟪wStar, x⟫_ℝ ^ 2 ∂Dobs) * Real.sqrt (∫ x, ⟪v, x⟫_ℝ ^ 2 ∂Dobs) :=
            integral_mul_le_sqrt_mul_sqrt
              (integral_inner_sq_obsFeatureMeasure_le hSStar hmass hmom wStar).1
              (integral_inner_sq_obsFeatureMeasure_le hSStar hmass hmom v).1 hint_prod
        _ ≤ ((Λ / Real.sqrt α) * ‖wStar‖) * ((Λ / Real.sqrt α) * ‖v‖) :=
            mul_le_mul (hsq_u wStar) (hsq_u v) (Real.sqrt_nonneg _) (by have := hmom.1; positivity)
        _ = (Λ ^ 2 / α) * ‖wStar‖ := by
            rw [hv, mul_one, show ((Λ / Real.sqrt α) * ‖wStar‖) * (Λ / Real.sqrt α) =
              (Λ ^ 2 / (Real.sqrt α) ^ 2) * ‖wStar‖ by ring, Real.sq_sqrt hmass.1.le]
    rw [hv_inner, hm_split, inner_add_right, ← hcomm1, ← hcomm2]
    exact (abs_add_le _ _).trans (add_le_add hres_bd hcross_bd)

/-- $M$-free second-moment bound and $L^2$ integrability for $(x, y) \mapsto y \cdot x$ under
`truncatedModelMeasure D wStar SStar`. -/
theorem memLp_two_and_integral_norm_sq_truncatedModelMeasure_le {d : ℕ}
    {D : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure D]
    {wStar : EuclideanSpace ℝ (Fin d)} {SStar : Set ℝ} {α σ : ℝ}
    (hSStar : MeasurableSet SStar) (hmass : HasSurvivalMass D wStar SStar α)
    (hsg : IsSubGaussianFeature D σ) :
    let μtr := truncatedModelMeasure D wStar SStar
    let μ := ∫ x, x ∂D
    let K := 48 * (1 + ‖wStar‖) * (σ ^ 2 * (1 + Real.log (1 / α)) + ‖μ‖ ^ 2)
    MemLp (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ q.2 • q.1) 2 μtr ∧
      ∫ q : EuclideanSpace ℝ (Fin d) × ℝ, ‖q.2 • q.1‖ ^ 2 ∂μtr ≤
        8 * (d : ℝ) * K ^ 2 + ‖obsCrossMoment D wStar SStar‖ ^ 2 := by
  intro μtr μ K
  have := isProbabilityMeasure_truncatedModelMeasure D wStar hSStar hmass.expectedSurvivalProb_pos
  have hK_pos : 0 < K := by
    have := Real.log_nonneg ((one_le_div hmass.1).mpr hmass.2.1)
    have := zero_lt_one.trans_le hsg.1; positivity
  have hint_q := integrable_truncatedModelMeasure_smul hSStar hmass hsg
  let m : Euc d := ∫ q, q.2 • q.1 ∂μtr
  have hm_eq : m = obsCrossMoment D wStar SStar :=
    (obsCrossMoment_eq_integral_truncatedModelMeasure hSStar hmass hsg).symm
  have hcoord : ∀ i : Fin d,
      MemLp (fun q : Euc d × ℝ ↦ ⟪EuclideanSpace.single i (1 : ℝ), q.2 • q.1 - m⟫_ℝ) 2 μtr ∧
      ∫ q : Euc d × ℝ, ⟪EuclideanSpace.single i (1 : ℝ), q.2 • q.1 - m⟫_ℝ ^ 2 ∂μtr ≤
        8 * K ^ 2 := fun i ↦ by
    obtain ⟨hmem_i, hle_i⟩ := psiOrliczNorm_one_truncated_le hSStar hmass hsg
      (by simp : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1)
    exact memLp_two_integral_sq_le_of_psiOrliczNorm_one
      ((innerSL ℝ _).continuous.comp ((continuous_snd.smul continuous_fst).sub
        continuous_const)).aestronglyMeasurable hmem_i hK_pos hle_i
  have hint_c_sq : Integrable (fun q : Euc d × ℝ ↦ ‖q.2 • q.1 - m‖ ^ 2) μtr := by
    simp_rw [norm_sq_eq_sum_inner_sq]
    exact integrable_finsetSum Finset.univ fun i _ ↦
      (hcoord i).1.integrable_sq.congr (ae_of_all _ fun q ↦ by simp [real_inner_comm])
  have hmem_q : MemLp (fun q : Euc d × ℝ ↦ q.2 • q.1) 2 μtr :=
    (((memLp_two_iff_integrable_sq_norm ((continuous_snd.smul continuous_fst).sub
      continuous_const).aestronglyMeasurable).mpr hint_c_sq).add (memLp_const m)).ae_eq
      (ae_of_all _ fun q ↦ sub_add_cancel (q.2 • q.1) m)
  have hint_inner_m : Integrable (fun q : Euc d × ℝ ↦ 2 * ⟪q.2 • q.1 - m, m⟫_ℝ) μtr :=
    ((innerSL ℝ m).integrable_comp (hint_q.sub (integrable_const m))).const_mul 2 |>.congr
      (ae_of_all _ fun q ↦ by simp [real_inner_comm])
  have hzero_m : ∫ q : Euc d × ℝ, 2 * ⟪q.2 • q.1 - m, m⟫_ℝ ∂μtr = 0 := by
    have hcomm := (innerSL ℝ m).integral_comp_comm (hint_q.sub (integrable_const m))
    dsimp only [Function.comp_def, innerSL_apply_apply, Pi.sub_apply] at hcomm
    rw [integral_const_mul, show (fun q : Euc d × ℝ ↦ ⟪q.2 • q.1 - m, m⟫_ℝ) =
      fun q ↦ ⟪m, q.2 • q.1 - m⟫_ℝ from funext fun _ ↦ real_inner_comm _ _, hcomm,
      integral_sub hint_q (integrable_const m), integral_const, probReal_univ, one_smul]
    dsimp only [m]; rw [sub_self, inner_zero_right, mul_zero]
  have hdecomp : ∫ q : Euc d × ℝ, ‖q.2 • q.1‖ ^ 2 ∂μtr =
      (∫ q : Euc d × ℝ, ‖q.2 • q.1 - m‖ ^ 2 ∂μtr) + ‖m‖ ^ 2 := by
    have h1 := integral_add (hint_c_sq.add hint_inner_m) (integrable_const (‖m‖ ^ 2))
    have h2 := integral_add hint_c_sq hint_inner_m
    dsimp only [Pi.add_apply] at h1 h2
    rw [show (fun q : Euc d × ℝ ↦ ‖q.2 • q.1‖ ^ 2) = fun q ↦
        (‖q.2 • q.1 - m‖ ^ 2 + 2 * ⟪q.2 • q.1 - m, m⟫_ℝ) + ‖m‖ ^ 2 from funext fun q ↦ by
        rw [show ‖q.2 • q.1‖ ^ 2 = ‖(q.2 • q.1 - m) + m‖ ^ 2 by simp, norm_add_sq_real],
      h1, h2, hzero_m, add_zero, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hsum_c : ∫ q : Euc d × ℝ, ‖q.2 • q.1 - m‖ ^ 2 ∂μtr ≤ 8 * (d : ℝ) * K ^ 2 := by
    rw [show (fun q : Euc d × ℝ ↦ ‖q.2 • q.1 - m‖ ^ 2) =
        fun q ↦ ∑ i : Fin d, ⟪EuclideanSpace.single i (1 : ℝ), q.2 • q.1 - m⟫_ℝ ^ 2 from
      funext fun q ↦ (norm_sq_eq_sum_inner_sq _).trans
        (Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm]),
      integral_finsetSum Finset.univ fun i _ ↦ (hcoord i).1.integrable_sq]
    exact (Finset.sum_le_sum fun i _ ↦ (hcoord i).2).trans_eq (by simp; ring)
  refine ⟨hmem_q, ?_⟩; rw [hdecomp, ← hm_eq]; exact add_le_add hsum_c le_rfl

private lemma gradientSamplerVec_parts_memLp {d kS : ℕ}
    {D : Measure (Euc d)} [IsProbabilityMeasure D] {wStar : Euc d} {SStar : Set ℝ}
    {α Λ M σ : ℝ} (hSStar : MeasurableSet SStar) (hmass : HasSurvivalMass D wStar SStar α)
    (hmom : HasFeatureMomentBounds D Λ M) (hsg : IsSubGaussianFeature D σ)
    (l r : Fin kS → ℝ) (ζ : ℝ) (w : Euc d) :
    MemLp (fun ξ : GradientSamplerSeed d ↦
        (dgtTruncatedGaussianMeasure l r ⟪w, ξ.2.1⟫_ℝ ζ).quantile (ξ.2.2 : ℝ) • ξ.2.1) 2
        (gradientSamplerSeedMeasure D wStar SStar) ∧
      MemLp (fun ξ : GradientSamplerSeed d ↦ ξ.1.2 • ξ.1.1) 2
        (gradientSamplerSeedMeasure D wStar SStar) := by
  have hZ := hmass.expectedSurvivalProb_pos
  have hlaw1 := hasLaw_fst_gradientSamplerSeedMeasure D wStar hSStar hZ
  have hlaw2 := hasLaw_samplerPair_gradientSamplerSeedMeasure D wStar w hSStar hZ l r ζ
  have hfm : AEStronglyMeasurable (fun q : Euc d × ℝ ↦ q.2 • q.1)
      (truncatedModelMeasure D wStar SStar) :=
    (continuous_snd.smul continuous_fst).aestronglyMeasurable
  have hfm2 : AEStronglyMeasurable (fun q : Euc d × ℝ ↦ q.2 • q.1)
      (gradientSamplerObsMeasure D wStar w SStar l r ζ) :=
    (continuous_snd.smul continuous_fst).aestronglyMeasurable
  have hm2 := memLp_two_smul_gradientSamplerObsMeasure hSStar hmass hmom l r ζ w
  have hm1 := (memLp_two_and_integral_norm_sq_truncatedModelMeasure_le hSStar hmass hsg).1
  rw [← hlaw2.map_eq] at hm2 hfm2; rw [← hlaw1.map_eq] at hm1 hfm
  exact ⟨(memLp_map_measure_iff (g := fun q : Euc d × ℝ ↦ q.2 • q.1) hfm2 hlaw2.aemeasurable).mp
    hm2, (memLp_map_measure_iff (g := fun q : Euc d × ℝ ↦ q.2 • q.1) hfm hlaw1.aemeasurable).mp hm1⟩

/-- Unconditional $L^2$ integrability of `gradientSamplerVec l r ζ w`. -/
theorem memLp_two_gradientSamplerVec {d kS : ℕ} {D : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure D] {wStar : EuclideanSpace ℝ (Fin d)} {SStar : Set ℝ} {α Λ M σ : ℝ}
    (hSStar : MeasurableSet SStar) (hmass : HasSurvivalMass D wStar SStar α)
    (hmom : HasFeatureMomentBounds D Λ M) (hsg : IsSubGaussianFeature D σ)
    (l r : Fin kS → ℝ) (ζ : ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    MemLp (gradientSamplerVec l r ζ w) 2 (gradientSamplerSeedMeasure D wStar SStar) := by
  obtain ⟨hm2, hm1⟩ := gradientSamplerVec_parts_memLp hSStar hmass hmom hsg l r ζ w
  exact (hm2.sub hm1).ae_eq (ae_of_all _ fun ξ ↦ (gradientSamplerVec_apply l r ζ w ξ).symm)

/-- Exact expectation of `gradientSamplerVec l r ζ w` as the difference of expectations under
$\tilde{\mathcal{D}}_{w, S}$ and $\hat{\mathcal{D}}_S$ (`main.tex` L4648–4650). -/
theorem integral_gradientSamplerVec_eq {d kS : ℕ} {D : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure D] {wStar : EuclideanSpace ℝ (Fin d)} {SStar : Set ℝ} {α Λ M σ : ℝ}
    (hSStar : MeasurableSet SStar) (hmass : HasSurvivalMass D wStar SStar α)
    (hmom : HasFeatureMomentBounds D Λ M) (hsg : IsSubGaussianFeature D σ)
    (l r : Fin kS → ℝ) (ζ : ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    ∫ ξ, gradientSamplerVec l r ζ w ξ ∂(gradientSamplerSeedMeasure D wStar SStar) =
      (∫ q : EuclideanSpace ℝ (Fin d) × ℝ, q.2 • q.1
          ∂(gradientSamplerObsMeasure D wStar w SStar l r ζ)) -
        ∫ q : EuclideanSpace ℝ (Fin d) × ℝ, q.2 • q.1 ∂(truncatedModelMeasure D wStar SStar) := by
  have hZ := hmass.expectedSurvivalProb_pos
  have := isProbabilityMeasure_gradientSamplerSeedMeasure D wStar hSStar hZ
  have hlaw1 := hasLaw_fst_gradientSamplerSeedMeasure D wStar hSStar hZ
  have hlaw2 := hasLaw_samplerPair_gradientSamplerSeedMeasure D wStar w hSStar hZ l r ζ
  obtain ⟨hm2, hm1⟩ := gradientSamplerVec_parts_memLp hSStar hmass hmom hsg l r ζ w
  rw [show gradientSamplerVec l r ζ w = fun ξ ↦
      (dgtTruncatedGaussianMeasure l r ⟪w, ξ.2.1⟫_ℝ ζ).quantile (ξ.2.2 : ℝ) • ξ.2.1 -
        ξ.1.2 • ξ.1.1 from funext fun ξ ↦ gradientSamplerVec_apply l r ζ w ξ,
    integral_sub (hm2.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2))
      (hm1.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2))]
  congr 1
  · rw [← hlaw2.map_eq, integral_map hlaw2.aemeasurable
      (by rw [hlaw2.map_eq]; exact (continuous_snd.smul continuous_fst).aestronglyMeasurable)]
  · rw [← hlaw1.map_eq, integral_map hlaw1.aemeasurable
      (by rw [hlaw1.map_eq]; exact (continuous_snd.smul continuous_fst).aestronglyMeasurable)]

end AlgorithmAndMeasures

/-! ### Section 2: Total Variation Bounds (`lem:tvDistanceBound`) -/

section TVDistanceBounds

/-- Event probabilities under probability measures differ by at most
$\frac{1}{2} \mathrm{tvDist}(\mu, \nu) = d_{\mathrm{TV}}(\mu, \nu)$. -/
theorem abs_measureReal_sub_le_half_tvDist {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {A : Set α} (hA : MeasurableSet A) :
    |μ.real A - ν.real A| ≤ (1 / 2 : ℝ) * tvDist μ ν := by
  have hdir : ∀ μ' ν' : Measure α, [IsProbabilityMeasure μ'] → [IsProbabilityMeasure ν'] →
      μ'.real A - ν'.real A ≤ (1 / 2 : ℝ) * tvDist μ' ν' := fun μ' ν' _ _ ↦ by
    have hc_eq : 2 * ENNReal.ofReal ((1 / 2 : ℝ) * tvDist μ' ν') = etvDist μ' ν' := by
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two,
        show (2 : ℝ) * ((1 / 2 : ℝ) * tvDist μ' ν') = tvDist μ' ν' by ring,
        tvDist, ENNReal.ofReal_toReal (etvDist_ne_top μ' ν')]
    have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,
      ENNReal.ofReal_ne_top⟩) ((etvDist_le_two_mul_iff (by simp)).mp hc_eq.symm.le A hA)
    rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (mul_nonneg (by norm_num) tvDist_nonneg)] at hto
    exact sub_le_iff_le_add'.mpr hto
  exact abs_le.mpr ⟨by linarith only [hdir ν μ, tvDist_comm μ ν], hdir μ ν⟩

/-- Disintegration upper bound on total variation distance between `P ⊗ₘ κ₁` and `P ⊗ₘ κ₂`. -/
theorem tvDist_compProd_le_of_bound {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P : Measure α) [IsProbabilityMeasure P] (κ₁ κ₂ : Kernel α β) [IsMarkovKernel κ₁]
    [IsMarkovKernel κ₂] {g : α → ℝ} (hg_int : Integrable g P) (hg_nn : ∀ x, 0 ≤ g x)
    (hbound : ∀ᵐ x ∂P, (1 / 2 : ℝ) * tvDist (κ₁ x) (κ₂ x) ≤ g x) :
    (1 / 2 : ℝ) * tvDist (P ⊗ₘ κ₁) (P ⊗ₘ κ₂) ≤ ∫ x, g x ∂P := by
  have hetv : etvDist (P ⊗ₘ κ₁) (P ⊗ₘ κ₂) ≤ 2 * ENNReal.ofReal (∫ x, g x ∂P) := by
    rw [etvDist_le_two_mul_iff (by simp)]; intro A hA
    have hae : ∀ᵐ x ∂P, κ₁ x (Prod.mk x ⁻¹' A) ≤
        κ₂ x (Prod.mk x ⁻¹' A) + ENNReal.ofReal (g x) :=
      hbound.mono fun x hx ↦ (etvDist_le_two_mul_iff (by simp)).mp (by
        rw [← ENNReal.ofReal_toReal (etvDist_ne_top (κ₁ x) (κ₂ x)), ← tvDist,
          ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two]
        exact ENNReal.ofReal_le_ofReal (by linarith only [hx])) _
          (hA.preimage measurable_prodMk_left)
    rw [Measure.compProd_apply hA, Measure.compProd_apply hA]
    exact (lintegral_mono_ae hae).trans_eq <| by
      rw [lintegral_add_left' (Kernel.measurable_kernel_prodMk_left hA).aemeasurable,
        ← ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ hg_nn)]
  have hto := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top) hetv
  rw [← tvDist, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
    ENNReal.toReal_ofReal (integral_nonneg hg_nn)] at hto; linarith only [hto]

theorem integral_survivalProb_sdiff_div_le {d : ℕ}
    {D : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure D]
    {wStar : EuclideanSpace ℝ (Fin d)} {SStar S : Set ℝ} {α ε : ℝ}
    (hS : MeasurableSet S) (hSStar : MeasurableSet SStar) (hmass : HasSurvivalMass D wStar SStar α)
    (hε_pos : 0 < ε) (hS_close : responseMarginalMass D wStar wStar SStar (symmDiff SStar S) ≤ ε) :
    ∫ x, survivalProb x wStar (SStar \ S) / survivalProb x wStar SStar
      ∂(obsFeatureMeasure D wStar SStar) ≤ 2 * Real.sqrt (ε / α) := by
  let Dobs := obsFeatureMeasure D wStar SStar
  have := isProbabilityMeasure_obsFeatureMeasure D wStar hSStar hmass.expectedSurvivalProb_pos
  let pSStar : Euc d → ℝ := fun x ↦ survivalProb x wStar SStar
  let g : Euc d → ℝ := fun x ↦ survivalProb x wStar (SStar \ S) / pSStar x
  have hg_m : Measurable g :=
    (measurable_survivalProb wStar (hSStar.diff hS)).div (measurable_survivalProb wStar hSStar)
  have hg_nn : ∀ x, 0 ≤ g x := fun _ ↦
    div_nonneg (survivalProb_nonneg _ _ _) (survivalProb_nonneg _ _ _)
  have hg_le1 : ∀ x, g x ≤ 1 := fun x ↦ by
    rcases eq_or_lt_of_le (survivalProb_nonneg x wStar SStar) with hp0 | hp_pos
    · simp [g, pSStar, ← hp0]
    · exact (div_le_one hp_pos).mpr (survivalProb_mono x wStar Set.sdiff_subset)
  have hg_int : Integrable g Dobs :=
    Integrable.of_mem_Icc 0 1 hg_m.aemeasurable (ae_of_all _ fun x ↦ ⟨hg_nn x, hg_le1 x⟩)
  let η : ℝ := Real.sqrt (α * ε); have hα := hmass.1
  have hη_pos : 0 < η := Real.sqrt_pos.mpr (mul_pos hα hε_pos)
  let A : Set (Euc d) := {x | survivalProb x wStar (symmDiff SStar S) < η}
  have hA_meas : MeasurableSet A :=
    measurableSet_lt (measurable_survivalProb wStar (hSStar.symmDiff hS)) measurable_const
  have hA_bd : ∫ x in A, g x ∂Dobs ≤ η / α := by
    dsimp only [Dobs]
    rw [← integral_indicator hA_meas, integral_obsFeatureMeasure_real D wStar hSStar]
    have hint_l : Integrable (fun x ↦ pSStar x * A.indicator g x) D :=
      (integrable_const (1 : ℝ)).mono'
        ((measurable_survivalProb wStar hSStar).aestronglyMeasurable.mul
          (hg_m.indicator hA_meas).aestronglyMeasurable)
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (survivalProb_nonneg x wStar SStar)
            (Set.indicator_nonneg (fun y _ ↦ hg_nn y) x))]
          exact (mul_le_of_le_one_left (Set.indicator_nonneg (fun y _ ↦ hg_nn y) x)
            (survivalProb_le_one x wStar SStar)).trans
            (by by_cases hx : x ∈ A <;> simp [hx, hg_le1 x]))
    have hnum := (integral_mono hint_l (integrable_const η) fun x ↦ by
      by_cases hx : x ∈ A
      · rw [Set.indicator_of_mem hx]
        rcases eq_or_lt_of_le (survivalProb_nonneg x wStar SStar) with hp0 | hp_pos
        · dsimp only [pSStar, g]; rw [← hp0, zero_mul]; exact hη_pos.le
        · have h2 : pSStar x * g x = survivalProb x wStar (SStar \ S) := by
            dsimp only [pSStar, g]; field_simp [hp_pos.ne']
          exact h2.symm ▸ (survivalProb_mono x wStar (fun _ hz ↦ Set.mem_symmDiff.mpr
            (Or.inl hz) : SStar \ S ⊆ symmDiff SStar S)).trans (le_of_lt hx)
      · rw [Set.indicator_of_notMem hx, mul_zero]; exact hη_pos.le).trans_eq
      (by simp : ∫ _ : Euc d, η ∂D = η)
    exact (div_le_div_of_nonneg_right hnum hmass.expectedSurvivalProb_pos.le).trans
      (div_le_div_of_nonneg_left hη_pos.le hα hmass.2.2)
  have hAc_bd : ∫ x in Aᶜ, g x ∂Dobs ≤ ε / η := by
    rw [← integral_indicator hA_meas.compl]
    refine ((integral_mono (hg_int.indicator hA_meas.compl) ((integrable_survivalProb Dobs wStar
      (hSStar.symmDiff hS)).div_const η) fun x ↦ ?_).trans_eq (by
        rw [integral_div, responseMarginalMass_def])).trans
      (div_le_div_of_nonneg_right hS_close hη_pos.le)
    by_cases hx : x ∈ Aᶜ
    · rw [Set.indicator_of_mem hx]; exact (hg_le1 x).trans ((one_le_div hη_pos).mpr (not_lt.mp hx))
    · rw [Set.indicator_of_notMem hx]; exact div_nonneg (survivalProb_nonneg x wStar _) hη_pos.le
  have hsum_eq : η / α + ε / η = 2 * Real.sqrt (ε / α) := by
    have hsq : η * η = α * ε := Real.mul_self_sqrt (by positivity)
    rw [show Real.sqrt (ε / α) = Real.sqrt (α * ε) / α by
      rw [show ε / α = (α * ε) / α ^ 2 by field_simp [hα.ne'], Real.sqrt_div (by positivity),
        Real.sqrt_sq hα.le]]
    dsimp only [η] at hsq ⊢; field_simp [hα.ne', hη_pos.ne']; linarith only [hsq]
  linarith only [(integral_add_compl hA_meas hg_int).symm, hA_bd, hAc_bd, hsum_eq]

/-- **Lemma D.19 (`lem:tvDistanceBound`, part 1, `main.tex` L4520–4633)**:
$d_{\mathrm{TV}}(\hat{\mathcal{D}}_S, \hat{\mathcal{Q}}_S) \le 2\sqrt{\varepsilon / \alpha}$. -/
theorem tvDist_truncatedModelMeasure_idealPosGradMeasure_le {d : ℕ}
    {D : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure D]
    {wStar : EuclideanSpace ℝ (Fin d)} {SStar S : Set ℝ} {α ε : ℝ}
    (hS : MeasurableSet S) (hSStar : MeasurableSet SStar)
    (hmass : HasSurvivalMass D wStar SStar α) (hε_pos : 0 < ε) (hε_lt : ε < α)
    (hS_close : responseMarginalMass D wStar wStar SStar (symmDiff SStar S) ≤ ε) :
    (1 / 2 : ℝ) * tvDist (truncatedModelMeasure D wStar SStar)
      (idealPosGradMeasure D wStar SStar S) ≤ 2 * Real.sqrt (ε / α) := by
  let Dobs := obsFeatureMeasure D wStar SStar
  have := isProbabilityMeasure_obsFeatureMeasure D wStar hSStar hmass.expectedSurvivalProb_pos
  have hSS := gaussianReal_zero_one_inter_pos_of_symmDiff_le hS hSStar hmass hε_lt hS_close
  let g : Euc d → ℝ := fun x ↦ survivalProb x wStar (SStar \ S) / survivalProb x wStar SStar
  have hg_nn : ∀ x, 0 ≤ g x := fun _ ↦
    div_nonneg (survivalProb_nonneg _ _ _) (survivalProb_nonneg _ _ _)
  have hg_int : Integrable g Dobs := Integrable.of_mem_Icc 0 1
    ((measurable_survivalProb wStar (hSStar.diff hS)).div
      (measurable_survivalProb wStar hSStar)).aemeasurable (ae_of_all _ fun x ↦ ⟨hg_nn x, by
      rcases eq_or_lt_of_le (survivalProb_nonneg x wStar SStar) with hp0 | hp_pos
      · simp [g, ← hp0]
      · exact (div_le_one hp_pos).mpr (survivalProb_mono x wStar Set.sdiff_subset)⟩)
  have hcomp := tvDist_compProd_le_of_bound Dobs (truncatedNormalKernel wStar SStar)
    (truncatedNormalKernel wStar (SStar ∩ S)) hg_int hg_nn (Eventually.of_forall fun x ↦ by
      have hSS_x : 0 < (gaussianReal ⟪wStar, x⟫_ℝ 1).real (SStar ∩ S) := by
        rw [inter_comm]; exact gaussianReal_real_pos_of_zero_one_pos (hS.inter hSStar) hSS _
      have hSStar_x : 0 < (gaussianReal ⟪wStar, x⟫_ℝ 1).real SStar :=
        hSS_x.trans_le (measureReal_mono inter_subset_left (measure_ne_top _ _))
      rw [truncatedNormalKernel_eq_of_pos wStar x hSStar_x,
        truncatedNormalKernel_eq_of_pos wStar x hSS_x, tvDist_comm,
        tvDist_truncatedNormalMeasure_of_subset ⟪wStar, x⟫_ℝ (hSStar.inter hS) inter_subset_left
          hSS_x, show SStar \ (SStar ∩ S) = SStar \ S by ext z; simp]
      dsimp only [g]; rw [survivalProb_def, survivalProb_def]; exact le_of_eq (by ring))
  rw [← truncatedModelMeasure_def, ← idealPosGradMeasure_def] at hcomp
  exact hcomp.trans (integral_survivalProb_sdiff_div_le hS hSStar hmass hε_pos hS_close)

/-- **Lemma D.19 (`lem:tvDistanceBound`, part 2, `main.tex` L4527)**:
$d_{\mathrm{TV}}(\tilde{\mathcal{D}}_{w, S}, \tilde{\mathcal{Q}}_{w, S}) \le \zeta$. -/
theorem tvDist_gradientSamplerObsMeasure_idealModelGradMeasure_le {d kS : ℕ}
    {D : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure D]
    (wStar w : EuclideanSpace ℝ (Fin d)) {SStar : Set ℝ} (hSStar : MeasurableSet SStar)
    (hpos : 0 < expectedSurvivalProb D wStar SStar) (l r : Fin kS → ℝ)
    (hS0 : 0 < (gaussianReal 0 1).real (⋃ i : Fin kS, Set.Icc (l i) (r i)))
    {ζ : ℝ} (hζ : 0 < ζ) :
    let S := ⋃ i : Fin kS, Set.Icc (l i) (r i)
    (1 / 2 : ℝ) * tvDist (gradientSamplerObsMeasure D wStar w SStar l r ζ)
      (idealModelGradMeasure D wStar w SStar S) ≤ ζ := by
  intro S; let Dobs := obsFeatureMeasure D wStar SStar
  have := isProbabilityMeasure_obsFeatureMeasure D wStar hSStar hpos
  have hcomp := tvDist_compProd_le_of_bound Dobs (dgtTruncatedGaussianKernel l r w ζ)
    (truncatedNormalKernel w S) (integrable_const ζ) (fun _ ↦ hζ.le)
    (Eventually.of_forall fun x ↦ by
      have hx := gaussianReal_real_pos_of_zero_one_pos (MeasurableSet.iUnion fun _ ↦
        measurableSet_Icc) hS0 ⟪w, x⟫_ℝ
      rw [dgtTruncatedGaussianKernel_apply, truncatedNormalKernel_eq_of_pos w x hx]
      exact (dgtTruncatedGaussianSampler_spec l r hx hζ).2.1)
  rw [← gradientSamplerObsMeasure_def, ← idealModelGradMeasure_def, integral_const,
    probReal_univ, smul_eq_mul, one_mul] at hcomp; exact hcomp

end TVDistanceBounds

/-! ### Section 3: Layer-Cake TV Inequalities and Moment Bridges -/

section LayerCakeAndMomentHelpers

/-- Layer-cake TV integral difference bound for bounded nonnegative functions taking values in
`[0, R]` almost everywhere under two probability measures. -/
theorem abs_integral_sub_le_of_ae_mem_Icc_zero_tvDist {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {R : ℝ} (hR : 0 ≤ R)
    {f : α → ℝ} (hf : Measurable f) (hμ : ∀ᵐ x ∂μ, f x ∈ Set.Icc 0 R)
    (hν : ∀ᵐ x ∂ν, f x ∈ Set.Icc 0 R) :
    |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ R * ((1 / 2 : ℝ) * tvDist μ ν) := by
  have hlμ := (Integrable.of_mem_Icc 0 R hf.aemeasurable hμ).integral_eq_integral_Ioc_meas_le
    (hμ.mono fun _ h ↦ h.1) (hμ.mono fun _ h ↦ h.2)
  have hlν := (Integrable.of_mem_Icc 0 R hf.aemeasurable hν).integral_eq_integral_Ioc_meas_le
    (hν.mono fun _ h ↦ h.1) (hν.mono fun _ h ↦ h.2)
  have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) R)) :=
    isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  have hm_tail : ∀ (ρ : Measure α), [IsProbabilityMeasure ρ] →
      Integrable (fun t : ℝ ↦ ρ.real {a : α | t ≤ f a})
        (volume.restrict (Set.Ioc (0 : ℝ) R)) := fun ρ _ ↦ Integrable.of_mem_Icc 0 1
    ((Antitone.measurable fun _ _ hst ↦
      measure_mono fun _ ha ↦ hst.trans ha).ennreal_toReal).aemeasurable
    (ae_of_all _ fun _ ↦ ⟨measureReal_nonneg, measureReal_le_one⟩)
  rw [hlμ, hlν, ← integral_sub (hm_tail μ) (hm_tail ν)]
  exact abs_integral_le_integral_abs.trans <| (integral_mono ((hm_tail μ).sub (hm_tail ν)).abs
    (integrable_const _) fun _ ↦ abs_measureReal_sub_le_half_tvDist
      (measurableSet_le measurable_const hf)).trans_eq <| by
    rw [integral_const, smul_eq_mul, Measure.real, Measure.restrict_apply_univ,
      Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hR]

/-- Layer-cake TV difference bound for expectations of `id` under real probability measures
supported a.e. on `[-R, R]`. -/
theorem abs_integral_id_sub_le_of_ae_mem_Icc_tvDist {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {R : ℝ} (hR : 0 ≤ R) (hμ : ∀ᵐ z ∂μ, z ∈ Set.Icc (-R) R)
    (hν : ∀ᵐ z ∂ν, z ∈ Set.Icc (-R) R) :
    |∫ z, z ∂μ - ∫ z, z ∂ν| ≤ 2 * R * ((1 / 2 : ℝ) * tvDist μ ν) := by
  have hadd : ∀ (ρ : Measure ℝ) [IsProbabilityMeasure ρ],
      (∀ᵐ z ∂ρ, z ∈ Set.Icc (-R) R) → (∫ z : ℝ, (z + R) ∂ρ) = (∫ z : ℝ, z ∂ρ) + R :=
    fun ρ _ hρ ↦ by
      simpa using integral_add (Integrable.of_mem_Icc (-R) R measurable_id.aemeasurable hρ)
        (integrable_const R)
  rw [show ∫ z : ℝ, z ∂μ - ∫ z : ℝ, z ∂ν = ∫ z : ℝ, (z + R) ∂μ - ∫ z : ℝ, (z + R) ∂ν by
    rw [hadd μ hμ, hadd ν hν]; ring]
  exact abs_integral_sub_le_of_ae_mem_Icc_zero_tvDist (by linarith only [hR])
    (measurable_id.add measurable_const)
    (hμ.mono fun _ hz ↦ ⟨by linarith only [hz.1], by linarith only [hz.2]⟩)
    (hν.mono fun _ hz ↦ ⟨by linarith only [hz.1], by linarith only [hz.2]⟩)

/-- Layer-cake TV difference bound for second moments under real probability measures supported a.e.
on `[-R, R]`. -/
theorem abs_integral_sq_sub_le_of_ae_mem_Icc_tvDist {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {R : ℝ} (hμ : ∀ᵐ z ∂μ, z ∈ Set.Icc (-R) R)
    (hν : ∀ᵐ z ∂ν, z ∈ Set.Icc (-R) R) :
    |∫ z : ℝ, z ^ 2 ∂μ - ∫ z : ℝ, z ^ 2 ∂ν| ≤ R ^ 2 * ((1 / 2 : ℝ) * tvDist μ ν) :=
  abs_integral_sub_le_of_ae_mem_Icc_zero_tvDist (sq_nonneg R) (measurable_id.pow_const 2)
    (hμ.mono fun z hz ↦ ⟨sq_nonneg z, (sq_abs z).symm ▸ pow_le_pow_left₀ (abs_nonneg z)
      (abs_le.mpr ⟨hz.1, hz.2⟩) 2⟩)
    (hν.mono fun z hz ↦ ⟨sq_nonneg z, (sq_abs z).symm ▸ pow_le_pow_left₀ (abs_nonneg z)
      (abs_le.mpr ⟨hz.1, hz.2⟩) 2⟩)

theorem integral_sq_truncatedNormalMeasure_le_inner {d : ℕ} (u x : EuclideanSpace ℝ (Fin d))
    {T : Set ℝ} (hT : MeasurableSet T) (hTx : 0 < survivalProb x u T) :
    ∫ z : ℝ, z ^ 2 ∂(truncatedNormalMeasure ⟪u, x⟫_ℝ 1 T) ≤
      8 + 16 * Real.log (1 / survivalProb x u T) + 2 * ⟪u, x⟫_ℝ ^ 2 := by
  have := isProbabilityMeasure_truncatedNormalMeasure_of_pos _ hTx
  have hm2 := memLp_id_truncatedNormalMeasure ⟪u, x⟫_ℝ 1 T 2
  have hvar := (variance_id_truncatedNormalMeasure_le ⟪u, x⟫_ℝ hT hTx).2
  have hf1 : Integrable (fun z : ℝ ↦ 2 * (z - ⟪u, x⟫_ℝ) ^ 2)
      (truncatedNormalMeasure ⟪u, x⟫_ℝ 1 T) :=
    (hm2.sub (memLp_const ⟪u, x⟫_ℝ)).integrable_sq.const_mul 2
  have h1 := integral_mono (f := fun z : ℝ ↦ z ^ 2) hm2.integrable_sq
    (hf1.add (integrable_const (2 * ⟪u, x⟫_ℝ ^ 2))) fun z : ℝ ↦ by
      dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (z - 2 * ⟪u, x⟫_ℝ)]
  have hadd := integral_add hf1 (integrable_const (2 * ⟪u, x⟫_ℝ ^ 2))
  dsimp only [Pi.add_apply] at h1 hadd
  rw [hadd, integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul] at h1
  have hlog_nn := Real.log_nonneg ((one_le_div hTx).mpr measureReal_le_one)
  rw [survivalProb_def] at hlog_nn ⊢; linarith only [h1, hvar, hlog_nn]

theorem integral_sq_truncatedNormalMeasure_le {d : ℕ} (u x : EuclideanSpace ℝ (Fin d)) {T : Set ℝ}
    (hT : MeasurableSet T) (hT0 : 0 < (gaussianReal 0 1).real T) :
    ∫ z : ℝ, z ^ 2 ∂(truncatedNormalMeasure ⟪u, x⟫_ℝ 1 T) ≤
      (8 + 32 * Real.log (1 / (gaussianReal 0 1).real T)) + 18 * ‖u‖ ^ 2 * ‖x‖ ^ 2 := by
  have hTx := gaussianReal_real_pos_of_zero_one_pos hT hT0 ⟪u, x⟫_ℝ
  have hbase := integral_sq_truncatedNormalMeasure_le_inner u x hT hTx
  have hge := gaussianReal_real_ge_sq_mul_exp ⟪u, x⟫_ℝ 0 hT; rw [sub_zero] at hge
  have hp : 0 < ((gaussianReal 0 1).real T) ^ 2 * Real.exp (-⟪u, x⟫_ℝ ^ 2) := by positivity
  have hux2 : ⟪u, x⟫_ℝ ^ 2 ≤ ‖u‖ ^ 2 * ‖x‖ ^ 2 :=
    (sq_abs _).symm.trans_le ((pow_le_pow_left₀ (abs_nonneg _)
      (abs_real_inner_le_norm u x) 2).trans_eq (by ring))
  have h1 := Real.log_le_log (one_div_pos.mpr (hp.trans_le hge)) (one_div_le_one_div_of_le hp hge)
  rw [show 1 / (((gaussianReal 0 1).real T) ^ 2 * Real.exp (-⟪u, x⟫_ℝ ^ 2)) =
      (1 / (gaussianReal 0 1).real T) ^ 2 * Real.exp (⟪u, x⟫_ℝ ^ 2) by
      rw [Real.exp_neg]; field_simp [hT0.ne'],
    Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow, Real.log_exp,
    show ((2 : ℕ) : ℝ) = 2 by norm_num, ← survivalProb_def] at h1
  linarith only [hbase, h1, hux2]

theorem integrable_smul_compProd_truncatedNormalKernel {d : ℕ}
    {D : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure D]
    (wStar u : EuclideanSpace ℝ (Fin d)) {SStar T : Set ℝ} {Λ M : ℝ}
    (hSStar : MeasurableSet SStar) (hT : MeasurableSet T) (hT0 : 0 < (gaussianReal 0 1).real T)
    (hmom : HasFeatureMomentBounds D Λ M) :
    Integrable (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ q.2 • q.1)
      ((obsFeatureMeasure D wStar SStar) ⊗ₘ truncatedNormalKernel u T) := by
  have := isFiniteMeasure_obsFeatureMeasure D wStar hSStar
  rw [Measure.integrable_compProd_iff (f := fun q : Euc d × ℝ ↦ q.2 • q.1)
    (continuous_snd.smul continuous_fst).aestronglyMeasurable]
  let A := 8 + 32 * Real.log (1 / (gaussianReal 0 1).real T)
  have hA : 0 ≤ A := by
    have := Real.log_nonneg ((one_le_div hT0).mpr measureReal_le_one); positivity
  refine ⟨Eventually.of_forall fun x ↦ ?_, ?_⟩
  · have hTx := gaussianReal_real_pos_of_zero_one_pos hT hT0 ⟪u, x⟫_ℝ
    have := isProbabilityMeasure_truncatedNormalMeasure_of_pos _ hTx
    rw [truncatedNormalKernel_eq_of_pos u x hTx]
    exact ((memLp_id_truncatedNormalMeasure ⟪u, x⟫_ℝ 1 T 1).integrable le_rfl).smul_const x
  · refine (((integrable_obsFeatureMeasure hSStar hmom.integrable_norm).const_mul (1 + A)).add
      ((integrable_obsFeatureMeasure hSStar hmom.integrable_norm_sq).const_mul
        (Real.sqrt (18 * ‖u‖ ^ 2)))).mono'
      (((continuous_snd.smul continuous_fst).norm.stronglyMeasurable.integral_kernel_prod_right
        (f := fun x y ↦ ‖y • x‖) (κ := truncatedNormalKernel u T)).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    have hTx := gaussianReal_real_pos_of_zero_one_pos hT hT0 ⟪u, x⟫_ℝ
    have := isProbabilityMeasure_truncatedNormalMeasure_of_pos _ hTx
    have hcs := (integral_sq_ge_sq_integral
      ((memLp_id_truncatedNormalMeasure ⟪u, x⟫_ℝ 1 T 1).integrable le_rfl).abs
      ((memLp_id_truncatedNormalMeasure ⟪u, x⟫_ℝ 1 T 2).integrable_sq.congr
        (ae_of_all _ fun y ↦ by simp [sq_abs]))).trans
      ((integral_congr_ae (ae_of_all _ fun y ↦ sq_abs y)).le.trans
        (integral_sq_truncatedNormalMeasure_le u x hT hT0))
    have hsqrt_le : Real.sqrt (A + 18 * ‖u‖ ^ 2 * ‖x‖ ^ 2) ≤
        1 + A + Real.sqrt (18 * ‖u‖ ^ 2) * ‖x‖ := Real.sqrt_le_iff.mpr ⟨by positivity, by
      rw [add_sq, show (Real.sqrt (18 * ‖u‖ ^ 2) * ‖x‖) ^ 2 = 18 * ‖u‖ ^ 2 * ‖x‖ ^ 2 by
        rw [mul_pow, Real.sq_sqrt (by positivity)]]
      nlinarith only [sq_nonneg A, show 0 ≤ (1 + A) * (Real.sqrt (18 * ‖u‖ ^ 2) * ‖x‖) by
        positivity]⟩
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
      truncatedNormalKernel_eq_of_pos u x hTx,
      show (fun y : ℝ ↦ ‖y • x‖) = fun y ↦ |y| * ‖x‖ by ext y; rw [norm_smul, Real.norm_eq_abs],
      integral_mul_const]
    exact (mul_le_mul_of_nonneg_right ((Real.le_sqrt_of_sq_le hcs).trans hsqrt_le)
      (norm_nonneg x)).trans_eq (by dsimp only [Pi.add_apply]; ring)

/-- Exact decomposition of `gradPerturbedNLL` as the difference of expectations under
$\tilde{\mathcal{Q}}_{w, S}$ (`idealModelGradMeasure`) and $\hat{\mathcal{Q}}_S$
(`idealPosGradMeasure`). -/
theorem gradPerturbedNLL_eq_integral_idealMeasures {d : ℕ}
    {D : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure D]
    {wStar : EuclideanSpace ℝ (Fin d)} {SStar S : Set ℝ} {Λ M : ℝ}
    (hS : MeasurableSet S) (hSStar : MeasurableSet SStar)
    (hSS : 0 < (gaussianReal 0 1).real (S ∩ SStar)) (hmom : HasFeatureMomentBounds D Λ M)
    (w : EuclideanSpace ℝ (Fin d)) :
    gradPerturbedNLL D wStar SStar S w =
      (∫ q : EuclideanSpace ℝ (Fin d) × ℝ, q.2 • q.1
          ∂(idealModelGradMeasure D wStar w SStar S)) -
        ∫ q : EuclideanSpace ℝ (Fin d) × ℝ, q.2 • q.1 ∂(idealPosGradMeasure D wStar SStar S) := by
  have := isFiniteMeasure_obsFeatureMeasure D wStar hSStar
  have hS0 := hSS.trans_le (measureReal_mono inter_subset_left (measure_ne_top _ _))
  have hint_Qtilde := integrable_smul_compProd_truncatedNormalKernel wStar w hSStar hS hS0 hmom
  have hint_Qhat := integrable_smul_compProd_truncatedNormalKernel wStar wStar hSStar
    (hSStar.inter hS) (by rwa [inter_comm]) hmom
  rw [idealModelGradMeasure_def, idealPosGradMeasure_def, Measure.integral_compProd hint_Qtilde,
    Measure.integral_compProd hint_Qhat, gradPerturbedNLL_eq_integral_smul,
    ← integral_sub (integrable_integral_compProd hint_Qtilde)
      (integrable_integral_compProd hint_Qhat)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  have h1 := gaussianReal_real_pos_of_zero_one_pos hS hS0 ⟪w, x⟫_ℝ
  have h2 := gaussianReal_real_pos_of_zero_one_pos (hS.inter hSStar) hSS ⟪wStar, x⟫_ℝ
  rw [inter_comm] at h2; dsimp only [Pi.sub_apply]
  rw [truncatedNormalKernel_eq_of_pos w x h1, truncatedNormalKernel_eq_of_pos wStar x h2]; abel

/-- Observed feature second-moment bound:
$\mathbb{E}_{x \sim \mathcal{D}_{\mathrm{obs}}}[\|x\|_2^2] \le \frac{d \Lambda^2}{\alpha}$. -/
theorem integral_norm_sq_obsFeatureMeasure_le {d : ℕ}
    {D : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure D]
    {wStar : EuclideanSpace ℝ (Fin d)} {SStar : Set ℝ} {α Λ M : ℝ}
    (hSStar : MeasurableSet SStar) (hmass : HasSurvivalMass D wStar SStar α)
    (hmom : HasFeatureMomentBounds D Λ M) :
    ∫ x, ‖x‖ ^ 2 ∂(obsFeatureMeasure D wStar SStar) ≤ (d : ℝ) * Λ ^ 2 / α := by
  have hb := integral_obsFeatureMeasure_bounds hSStar hmass hmom.integrable_norm_sq
    (fun _ ↦ sq_nonneg _)
  exact (hb.2.1.trans hb.2.2).trans ((mul_le_mul_of_nonneg_left hmom.integral_norm_sq_le
    (one_div_nonneg.mpr hmass.1.le)).trans_eq (by ring))

/-- Observed feature first-moment bound:
$\mathbb{E}_{x \sim \mathcal{D}_{\mathrm{obs}}}[\|x\|_2] \le
\frac{\Lambda \sqrt{d}}{\sqrt{\alpha}}$. -/
theorem integral_norm_obsFeatureMeasure_le {d : ℕ}
    {D : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure D]
    {wStar : EuclideanSpace ℝ (Fin d)} {SStar : Set ℝ} {α Λ M : ℝ}
    (hSStar : MeasurableSet SStar) (hmass : HasSurvivalMass D wStar SStar α)
    (hmom : HasFeatureMomentBounds D Λ M) :
    ∫ x, ‖x‖ ∂(obsFeatureMeasure D wStar SStar) ≤ Λ * Real.sqrt d / Real.sqrt α := by
  have := isProbabilityMeasure_obsFeatureMeasure D wStar hSStar hmass.expectedSurvivalProb_pos
  have hcs := integral_sq_ge_sq_integral
    (integrable_obsFeatureMeasure (wStar := wStar) hSStar hmom.integrable_norm)
    (integrable_obsFeatureMeasure (wStar := wStar) hSStar hmom.integrable_norm_sq)
  exact (Real.le_sqrt_of_sq_le (hcs.trans (integral_norm_sq_obsFeatureMeasure_le hSStar hmass
    hmom))).trans_eq (by rw [Real.sqrt_div (by positivity), Real.sqrt_mul (Nat.cast_nonneg d),
      Real.sqrt_sq hmom.1, mul_comm (Real.sqrt d)])

end LayerCakeAndMomentHelpers

end Papers.arxiv_2602_12534

end
