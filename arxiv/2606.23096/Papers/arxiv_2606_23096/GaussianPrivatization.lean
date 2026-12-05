module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Raghav Bongole, Amirreza Zamani, Tobias J. Oechtering, and Mikael Skoglund, "Minimax Quantile
Lower Bounds for Interactive Statistical Decision Making with Privacy", arXiv:2606.23096 (v1),
https://arxiv.org/abs/2606.23096. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2606_23096/README.md. -/

public import PaperLib.InformationTheory.KullbackLeibler.Gaussian
public import Papers.arxiv_2606_23096.MIPrivacy
import Mathlib.InformationTheory.KullbackLeibler.ChainRule
import Mathlib.MeasureTheory.Group.Convolution

/-!
# Coordinatewise Gaussian Mutual-Information Privatization

This module formalizes Section V.C, the Section VI.F
noise-floor budget properties, and the Appendix proof of Theorem 5 of Raghav Bongole, Amirreza
Zamani, Tobias J. Oechtering, and Mikael Skoglund, *"Minimax Quantile Lower Bounds for Interactive
Statistical Decision Making with Privacy"* (`arXiv:2606.23096v1`):

1. **Scalar additive Gaussian channel**: `scalarGaussianChannel`, Gaussian output composition
   `scalarGaussianChannel_comp_gaussianReal`, `scalarGaussianChannelMI`, and exact unit-variance
   input mutual information `mutualInfo_gaussianReal_scalarGaussianChannel` (evaluating to `⊤` at
   `v = 0` and `(1 / 2) log(1 + 1 / v)` for `v ≠ 0`).
2. **Coordinatewise Gaussian mechanism and post-processing**: `coordGaussianKernel`, product
   Gaussian composition `coordGaussianKernel_comp_pi_gaussianReal`, tensorized mutual information
   `mutualInfo_pi_coordGaussianKernel`, and post-processing identities for downstream estimators.
3. **Privacy-induced Gaussian noise floor**: `gaussianNoiseFloor ε d := 1 / (exp(2 ε / d) - 1)`,
   positivity, budget antitonicity, vanishing limit as `ε → ∞`, lower bound from the mutual
   information budget `le_gaussianNoiseFloor_of_nsmul_scalarGaussianChannelMI_le`, and exact
   attainment `nsmul_scalarGaussianChannelMI_noiseFloor_eq`.
4. **Coordinatewise Gaussian MI-privatization lower-bound template**: `HasGaussianNoiseFloor`,
`HasGaussianTwoPointHardness`,
   and `gaussian_private_minimax_quantile`.

## Main declarations

- `Papers.arxiv_2606_23096.scalarGaussianChannel`,
  `Papers.arxiv_2606_23096.scalarGaussianChannelMI`,
  `Papers.arxiv_2606_23096.mutualInfo_gaussianReal_scalarGaussianChannel`: scalar additive
  Gaussian channel and unit-variance Gaussian input mutual information.
- `Papers.arxiv_2606_23096.coordGaussianKernel`,
  `Papers.arxiv_2606_23096.mutualInfo_pi_coordGaussianKernel`: `d`-coordinate additive Gaussian
  privatization kernel and tensorized mutual-information identity.
- `Papers.arxiv_2606_23096.gaussianNoiseFloor`,
  `Papers.arxiv_2606_23096.le_gaussianNoiseFloor_of_nsmul_scalarGaussianChannelMI_le`,
  `Papers.arxiv_2606_23096.nsmul_scalarGaussianChannelMI_noiseFloor_eq`: privacy-induced noise
  floor `\sigma_{\min}^2(\varepsilon, d) = 1 / (\exp(2\varepsilon / d) - 1)`, budget lower bound,
  and exact attainment.
- `Papers.arxiv_2606_23096.HasGaussianNoiseFloor`,
  `Papers.arxiv_2606_23096.HasGaussianTwoPointHardness`,
  `Papers.arxiv_2606_23096.gaussian_private_minimax_quantile`: Assumptions 1–2 and coordinatewise
  Gaussian MI-privatization lower-bound meta-theorem.

## Source correspondence

- `\label{sec:mi-private}` (Section V.C) → `Papers.arxiv_2606_23096.scalarGaussianChannel`,
  `Papers.arxiv_2606_23096.scalarGaussianChannelMI`,
  `Papers.arxiv_2606_23096.mutualInfo_gaussianReal_scalarGaussianChannel`,
  `Papers.arxiv_2606_23096.coordGaussianKernel`,
  `Papers.arxiv_2606_23096.coordGaussianKernel_comp_pi_gaussianReal`,
  `Papers.arxiv_2606_23096.mutualInfo_pi_coordGaussianKernel`,
  `Papers.arxiv_2606_23096.gaussianNoiseFloor`,
  `Papers.arxiv_2606_23096.le_gaussianNoiseFloor_of_nsmul_scalarGaussianChannelMI_le`,
  `Papers.arxiv_2606_23096.nsmul_scalarGaussianChannelMI_noiseFloor_eq`
- `\label{sec:comparison}` (Section VI.F) →
  `Papers.arxiv_2606_23096.gaussianNoiseFloor_pos`,
  `Papers.arxiv_2606_23096.antitoneOn_gaussianNoiseFloor`,
  `Papers.arxiv_2606_23096.tendsto_gaussianNoiseFloor_atTop`
- `\label{ass:noise-floor}` (Assumption 1) → `Papers.arxiv_2606_23096.HasGaussianNoiseFloor`
- `\label{ass:two-point-gaussian}` (Assumption 2) →
  `Papers.arxiv_2606_23096.HasGaussianTwoPointHardness`
- `\label{thm:gaussian-private-meta}` (Theorem 5) →
  `Papers.arxiv_2606_23096.gaussian_private_minimax_quantile`

## Formalization Notes

None.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2606_23096

private lemma klDiv_map_measurableEquiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : α ≃ᵐ β) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have h := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rwa [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at h

/-! ### Scalar additive Gaussian channel -/

section ScalarChannel

/-- Scalar additive Gaussian channel `x ↦ gaussianReal x v` modelling `Ỹ = X + Z` with
`Z ~ N(0, v)` independent of `X`. -/
noncomputable def scalarGaussianChannel (v : ℝ≥0) : Kernel ℝ ℝ :=
  ⟨fun x ↦ gaussianReal x v, measurable_gaussianReal.comp (measurable_id.prodMk measurable_const)⟩

@[simp]
theorem scalarGaussianChannel_apply (v : ℝ≥0) (x : ℝ) :
    scalarGaussianChannel v x = gaussianReal x v := by rfl

/-- `scalarGaussianChannel v` is a Markov kernel for every variance `v : ℝ≥0`. -/
instance instIsMarkovKernelScalarGaussianChannel (v : ℝ≥0) :
    IsMarkovKernel (scalarGaussianChannel v) :=
  ⟨fun x ↦ by rw [scalarGaussianChannel_apply]; infer_instance⟩

@[simp]
theorem scalarGaussianChannel_zero : scalarGaussianChannel 0 = Kernel.id := by
  ext x s _
  rw [scalarGaussianChannel_apply, gaussianReal_zero_var, Kernel.id_apply]

/-- Transmitting `gaussianReal m v₁` through `scalarGaussianChannel v₂` yields
`gaussianReal m (v₁ + v₂)`. -/
theorem scalarGaussianChannel_comp_gaussianReal (m : ℝ) (v₁ v₂ : ℝ≥0) :
    scalarGaussianChannel v₂ ∘ₘ gaussianReal m v₁ = gaussianReal m (v₁ + v₂) := by
  have hconv : scalarGaussianChannel v₂ ∘ₘ gaussianReal m v₁ =
      Measure.conv (gaussianReal m v₁) (gaussianReal 0 v₂) := by
    ext s hs
    rw [Measure.bind_apply hs (scalarGaussianChannel v₂).aemeasurable, Measure.conv,
      Measure.map_apply measurable_add hs, Measure.prod_apply (measurable_add hs)]
    refine lintegral_congr fun x ↦ ?_
    have hmap : (gaussianReal 0 v₂).map (x + ·) = gaussianReal x v₂ := by
      simpa using gaussianReal_map_const_add (μ := 0) (v := v₂) x
    rw [scalarGaussianChannel_apply, ← hmap, Measure.map_apply (measurable_const_add x) hs]
    rfl
  rw [hconv, gaussianReal_conv_gaussianReal, add_zero]

/-- Mutual information `(1 / 2) log(1 + 1 / v)` (and `⊤` when `v = 0`) of a unit-variance Gaussian
input transmitted through `scalarGaussianChannel v`. -/
noncomputable def scalarGaussianChannelMI (v : ℝ≥0) : ℝ≥0∞ :=
  if v = 0 then ⊤ else ENNReal.ofReal (2⁻¹ * Real.log (1 + 1 / (v : ℝ)))

theorem scalarGaussianChannelMI_def (v : ℝ≥0) :
    scalarGaussianChannelMI v =
      if v = 0 then ⊤ else ENNReal.ofReal (2⁻¹ * Real.log (1 + 1 / (v : ℝ))) := by rfl

@[simp]
theorem scalarGaussianChannelMI_zero : scalarGaussianChannelMI 0 = ⊤ := by
  simp [scalarGaussianChannelMI_def]

theorem scalarGaussianChannelMI_of_ne_zero {v : ℝ≥0} (hv : v ≠ 0) :
    scalarGaussianChannelMI v = ENNReal.ofReal (2⁻¹ * Real.log (1 + 1 / (v : ℝ))) := by
  simp [scalarGaussianChannelMI_def, hv]

/-- Exact mutual information of `X ~ gaussianReal m 1` across `scalarGaussianChannel v`:
`I(X; X + Z) = scalarGaussianChannelMI v`. -/
theorem mutualInfo_gaussianReal_scalarGaussianChannel (m : ℝ) (v : ℝ≥0) :
    InformationTheory.mutualInfo (gaussianReal m 1 ⊗ₘ scalarGaussianChannel v) =
      scalarGaussianChannelMI v := by
  rcases eq_or_ne v 0 with rfl | hv
  · rw [scalarGaussianChannelMI_zero, mutualInfo_def]
    apply klDiv_of_not_ac
    intro hac
    set D : Set (ℝ × ℝ) := {p | p.1 = p.2}
    have hD : MeasurableSet D := measurableSet_eq_fun measurable_fst measurable_snd
    have hfst : (gaussianReal m 1 ⊗ₘ scalarGaussianChannel 0).fst = gaussianReal m 1 :=
      Measure.fst_compProd (gaussianReal m 1) (scalarGaussianChannel 0)
    have hsnd : (gaussianReal m 1 ⊗ₘ scalarGaussianChannel 0).snd = gaussianReal m 1 := by
      rw [Measure.snd_compProd, scalarGaussianChannel_comp_gaussianReal, add_zero]
    have h0 : ((gaussianReal m 1 ⊗ₘ scalarGaussianChannel 0).fst.prod
        (gaussianReal m 1 ⊗ₘ scalarGaussianChannel 0).snd) D = 0 := by
      rw [hfst, hsnd, Measure.prod_apply hD]
      have hsing : ∀ x : ℝ, gaussianReal m 1 (Prod.mk x ⁻¹' D) = 0 := fun x ↦ by
        have hpre : Prod.mk x ⁻¹' D = {x} := by ext y; simp [D, eq_comm]
        have := nullSingletonClass_gaussianReal (μ := m) (v := (1 : ℝ≥0)) one_ne_zero
        rw [hpre, measure_singleton]
      simp [hsing]
    have h1 : (gaussianReal m 1 ⊗ₘ scalarGaussianChannel 0) D = 1 := by
      rw [Measure.compProd_apply hD]
      have hdirac : ∀ x : ℝ, Kernel.id x (Prod.mk x ⁻¹' D) = 1 := fun x ↦ by
        rw [Kernel.id_apply]
        exact Measure.dirac_apply_of_mem (show x ∈ Prod.mk x ⁻¹' D by simp [D])
      simp [hdirac]
    exact one_ne_zero (h1.symm.trans (hac h0))
  · have hv1 : (1 + v : ℝ≥0) ≠ 0 := by positivity
    have hv_real : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hv
    rw [scalarGaussianChannelMI_of_ne_zero hv, ← channelMutualInfo_def,
      channelMutualInfo_eq_lintegral_klDiv, scalarGaussianChannel_comp_gaussianReal]
    let g : ℝ → ℝ := fun x ↦
      2⁻¹ * (Real.log (((1 + v : ℝ≥0) : ℝ) / v) + ((v : ℝ) + (x - m) ^ 2) / (1 + v : ℝ≥0) - 1)
    have hkl : ∀ x : ℝ, klDiv (scalarGaussianChannel v x) (gaussianReal m (1 + v)) =
        ENNReal.ofReal (g x) := fun x ↦ by
      rw [scalarGaussianChannel_apply, InformationTheory.klDiv_gaussianReal x m hv hv1]
    have hg_nonneg : ∀ x : ℝ, 0 ≤ g x := fun x ↦ by
      dsimp only [g]
      rw [← InformationTheory.toReal_klDiv_gaussianReal x m hv hv1]
      exact ENNReal.toReal_nonneg
    have hsq := InformationTheory.integrable_sub_sq_of_memLp_two
      (memLp_id_gaussianReal (μ := m) (v := 1) 2) m
    have hint : Integrable g (gaussianReal m 1) := by
      refine Integrable.const_mul ?_ 2⁻¹
      refine Integrable.sub ?_ (integrable_const 1)
      refine (integrable_const _).add ?_
      exact ((integrable_const (v : ℝ)).add hsq).div_const _
    simp_rw [hkl]
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hg_nonneg)]
    congr 1
    have hint_sq : ∫ x, (x - m) ^ 2 ∂gaussianReal m 1 = 1 := by
      rw [InformationTheory.integral_sub_sq_eq_variance_add_sq (memLp_id_gaussianReal 2) m,
        variance_id_gaussianReal, integral_id_gaussianReal]
      norm_num
    have hsplit : ∀ x : ℝ, g x =
        2⁻¹ * (Real.log (((1 + v : ℝ≥0) : ℝ) / v) + (v : ℝ) / (1 + v : ℝ≥0) - 1) +
          (2⁻¹ / ((1 + v : ℝ≥0) : ℝ)) * (x - m) ^ 2 := fun x ↦ by ring
    simp_rw [hsplit]
    rw [integral_add (integrable_const _) (hsq.const_mul _), integral_const, probReal_univ,
      smul_eq_mul, one_mul, integral_const_mul, hint_sq, mul_one, NNReal.coe_add, NNReal.coe_one]
    have hdiv : (1 + (v : ℝ)) / v = 1 + 1 / (v : ℝ) := by field_simp [hv_real]; ring
    have hv_add : 0 < 1 + (v : ℝ) := by positivity
    rw [hdiv]
    have hfrac : (v : ℝ) / (1 + (v : ℝ)) - 1 + 2⁻¹ / (1 + (v : ℝ)) * 2 = 0 := by
      field_simp [hv_add.ne']; ring
    linarith

end ScalarChannel

/-! ### Coordinatewise Gaussian privatization mechanism -/

section CoordChannel

/-- Coordinatewise additive Gaussian kernel on `Fin d → ℝ`, adding independent `N(0, v)` noise to
each coordinate: `w ↦ Measure.pi fun i ↦ gaussianReal (w i) v`. -/
noncomputable def coordGaussianKernel (d : ℕ) (v : ℝ≥0) : Kernel (Fin d → ℝ) (Fin d → ℝ) where
  toFun w := Measure.pi fun i : Fin d ↦ gaussianReal (w i) v
  measurable' := by
    refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
      generateFrom_pi.symm isPiSystem_pi ?_
    rintro _ ⟨t, ht₁, rfl⟩
    simp_rw [Measure.pi_pi]
    exact Finset.measurable_prod _ fun i _ ↦
      (Kernel.measurable_coe (scalarGaussianChannel v) (ht₁ i trivial)).comp
        (measurable_pi_apply i)

@[simp]
theorem coordGaussianKernel_apply (d : ℕ) (v : ℝ≥0) (w : Fin d → ℝ) :
    coordGaussianKernel d v w = Measure.pi fun i : Fin d ↦ gaussianReal (w i) v := by rfl

/-- `coordGaussianKernel d v` is a Markov kernel for every dimension `d` and variance `v`. -/
instance instIsMarkovKernelCoordGaussianKernel (d : ℕ) (v : ℝ≥0) :
    IsMarkovKernel (coordGaussianKernel d v) :=
  ⟨fun w ↦ by rw [coordGaussianKernel_apply]; infer_instance⟩

private lemma lintegral_prod_pi :
    ∀ (d : ℕ) (μ : Fin d → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] {f : Fin d → ℝ → ℝ≥0∞},
      (∀ i, Measurable (f i)) →
      ∫⁻ x : Fin d → ℝ, (∏ i : Fin d, f i (x i)) ∂Measure.pi μ =
        ∏ i : Fin d, ∫⁻ t : ℝ, f i t ∂μ i
  | 0, μ, _, _, _ => by simp
  | d + 1, μ, _, f, hf => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0
    have hmp := measurePreserving_piFinSuccAbove μ 0
    have hprod_meas : Measurable (fun y : Fin d → ℝ ↦ ∏ j, f (Fin.succAbove 0 j) (y j)) :=
      Finset.measurable_prod _ fun j _ ↦ (hf _).comp (measurable_pi_apply j)
    let hpair : ℝ × (Fin d → ℝ) → ℝ≥0∞ :=
      fun p ↦ f 0 p.1 * ∏ j, f (Fin.succAbove 0 j) (p.2 j)
    have hpair_meas : Measurable hpair :=
      ((hf 0).comp measurable_fst).mul (hprod_meas.comp measurable_snd)
    have hfun : ∀ x : Fin (d + 1) → ℝ, (∏ i, f i (x i)) = hpair (e x) := fun x ↦ by
      simp [hpair, e, Fin.tail, Fin.prod_univ_succAbove _ 0]
    simp_rw [hfun]
    rw [← lintegral_map hpair_meas e.measurable, hmp.map_eq,
      lintegral_prod_mul (hf 0).aemeasurable hprod_meas.aemeasurable,
      lintegral_prod_pi d (fun j ↦ μ (Fin.succAbove 0 j)) (fun j ↦ hf (Fin.succAbove 0 j)),
      Fin.prod_univ_succAbove _ 0]

/-- Composing `coordGaussianKernel d v₂` with a product Gaussian `Measure.pi (gaussianReal mᵢ v₁)`
produces `Measure.pi (gaussianReal mᵢ (v₁ + v₂))`. -/
theorem coordGaussianKernel_comp_pi_gaussianReal (d : ℕ) (m : Fin d → ℝ) (v₁ v₂ : ℝ≥0) :
    coordGaussianKernel d v₂ ∘ₘ (Measure.pi fun i : Fin d ↦ gaussianReal (m i) v₁) =
      Measure.pi fun i : Fin d ↦ gaussianReal (m i) (v₁ + v₂) := by
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.bind_apply (.univ_pi hs) (coordGaussianKernel d v₂).aemeasurable]
  simp_rw [coordGaussianKernel_apply, Measure.pi_pi]
  have hmeas : ∀ i : Fin d, Measurable (fun x : ℝ ↦ gaussianReal x v₂ (s i)) :=
    fun i ↦ Kernel.measurable_coe (scalarGaussianChannel v₂) (hs i)
  rw [lintegral_prod_pi d _ hmeas]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← scalarGaussianChannel_comp_gaussianReal (m i) v₁ v₂,
    Measure.bind_apply (hs i) (scalarGaussianChannel v₂).aemeasurable]
  rfl

private lemma compProd_coordGaussianKernel_eq_map (d : ℕ) (m : Fin d → ℝ) (v : ℝ≥0) :
    ((Measure.pi fun i : Fin d ↦ gaussianReal (m i) 1) ⊗ₘ coordGaussianKernel d v) =
      (Measure.pi fun i : Fin d ↦ gaussianReal (m i) 1 ⊗ₘ scalarGaussianChannel v).map
        (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin d)) := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin d)
  refine ext_of_generate_finite _ ?_ (isPiSystem_pi.prod isPiSystem_pi) ?_ (by simp)
  · refine (generateFrom_eq_prod generateFrom_pi generateFrom_pi ?_ ?_).symm
    · exact (Measure.FiniteSpanningSetsIn.pi fun _ : Fin d ↦
        (gaussianReal 0 1).toFiniteSpanningSetsIn).isCountablySpanning
    · exact (Measure.FiniteSpanningSetsIn.pi fun _ : Fin d ↦
        (gaussianReal 0 1).toFiniteSpanningSetsIn).isCountablySpanning
  · rintro _ ⟨_, ⟨s, hs, rfl⟩, _, ⟨t, ht, rfl⟩, rfl⟩
    have hs' : ∀ i, MeasurableSet (s i) := fun i ↦ hs i trivial
    have ht' : ∀ i, MeasurableSet (t i) := fun i ↦ ht i trivial
    rw [MeasurableEquiv.map_apply, Measure.compProd_apply_prod (.univ_pi hs') (.univ_pi ht'),
      ← lintegral_indicator (.univ_pi hs')]
    have hpre : e ⁻¹' (univ.pi s ×ˢ univ.pi t) = univ.pi (fun i ↦ s i ×ˢ t i) := by
      ext p; simp [e, MeasurableEquiv.arrowProdEquivProdArrow, Set.mem_pi, forall_and]
    rw [hpre, Measure.pi_pi]
    have hind : (fun w : Fin d → ℝ ↦ (univ.pi s).indicator
          (fun w ↦ coordGaussianKernel d v w (univ.pi t)) w) =
        fun w ↦ ∏ i : Fin d, (s i).indicator (fun x ↦ scalarGaussianChannel v x (t i)) (w i) := by
      ext w
      by_cases hw : w ∈ univ.pi s
      · rw [indicator_of_mem hw, coordGaussianKernel_apply, Measure.pi_pi]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [indicator_of_mem (hw i trivial), scalarGaussianChannel_apply]
      · rw [indicator_of_notMem hw]
        simp only [Set.mem_pi, mem_univ, true_imp_iff, not_forall] at hw
        obtain ⟨i₀, hi₀⟩ := hw
        exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (indicator_of_notMem hi₀ _)).symm
    rw [hind, lintegral_prod_pi d _ (fun i ↦
      (Kernel.measurable_coe (scalarGaussianChannel v) (ht' i)).indicator (hs' i))]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [lintegral_indicator (hs' i), Measure.compProd_apply_prod (hs' i) (ht' i)]

/-- Exact mutual information of `Measure.pi (fun i ↦ gaussianReal (m i) 1)` across
`coordGaussianKernel d v`: `I(W; W + Z) = d • scalarGaussianChannelMI v`. -/
theorem mutualInfo_pi_coordGaussianKernel {d : ℕ} (m : Fin d → ℝ) (v : ℝ≥0) :
    InformationTheory.mutualInfo
        ((Measure.pi fun i : Fin d ↦ gaussianReal (m i) 1) ⊗ₘ coordGaussianKernel d v) =
      d • scalarGaussianChannelMI v := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin d)
  let μJoint := Measure.pi fun i : Fin d ↦ gaussianReal (m i) 1 ⊗ₘ scalarGaussianChannel v
  let μ₁ : Fin d → Measure ℝ := fun i ↦ gaussianReal (m i) 1
  let μ₂ : Fin d → Measure ℝ := fun i ↦ gaussianReal (m i) (1 + v)
  have hjoint : ((Measure.pi μ₁) ⊗ₘ coordGaussianKernel d v) = μJoint.map e :=
    compProd_coordGaussianKernel_eq_map d m v
  have hfst : ((Measure.pi μ₁) ⊗ₘ coordGaussianKernel d v).fst = Measure.pi μ₁ :=
    Measure.fst_compProd _ _
  have hsnd : ((Measure.pi μ₁) ⊗ₘ coordGaussianKernel d v).snd = Measure.pi μ₂ := by
    rw [Measure.snd_compProd, coordGaussianKernel_comp_pi_gaussianReal]
  have hprod : (Measure.pi μ₁).prod (Measure.pi μ₂) =
      (Measure.pi fun i : Fin d ↦ (μ₁ i).prod (μ₂ i)).map e :=
    (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin d) μ₁ μ₂).map_eq.symm
  rw [mutualInfo_def, hfst, hsnd, hjoint, hprod, klDiv_map_measurableEquiv _ _ e,
    klDiv_pi_eq_multiInfo_add_sum, multiInfo_pi, zero_add]
  have hterm : ∀ i : Fin d, klDiv (μJoint.map (Function.eval i)) ((μ₁ i).prod (μ₂ i)) =
      scalarGaussianChannelMI v := fun i ↦ by
    have heval : μJoint.map (Function.eval i) = gaussianReal (m i) 1 ⊗ₘ scalarGaussianChannel v :=
      (measurePreserving_eval (fun j ↦ gaussianReal (m j) 1 ⊗ₘ scalarGaussianChannel v) i).map_eq
    have h₁ : (gaussianReal (m i) 1 ⊗ₘ scalarGaussianChannel v).fst = μ₁ i :=
      Measure.fst_compProd _ _
    have h₂ : (gaussianReal (m i) 1 ⊗ₘ scalarGaussianChannel v).snd = μ₂ i := by
      rw [Measure.snd_compProd, scalarGaussianChannel_comp_gaussianReal]
    rw [heval, ← h₁, ← h₂, ← mutualInfo_def, mutualInfo_gaussianReal_scalarGaussianChannel]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin]

/-- Explicit closed form for `mutualInfo_pi_coordGaussianKernel` when `0 < d`. -/
theorem mutualInfo_pi_coordGaussianKernel_of_pos {d : ℕ} (hd : 0 < d) (m : Fin d → ℝ) (v : ℝ≥0) :
    InformationTheory.mutualInfo
        ((Measure.pi fun i : Fin d ↦ gaussianReal (m i) 1) ⊗ₘ coordGaussianKernel d v) =
      if v = 0 then ⊤ else ENNReal.ofReal (((d : ℝ) / 2) * Real.log (1 + 1 / (v : ℝ))) := by
  rw [mutualInfo_pi_coordGaussianKernel]
  rcases eq_or_ne v 0 with rfl | hv
  · simp [nsmul_eq_mul, ENNReal.mul_top (Nat.cast_ne_zero.mpr hd.ne')]
  · simp only [hv, ↓reduceIte, scalarGaussianChannelMI_of_ne_zero hv, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast]
    rw [← ENNReal.ofReal_mul (Nat.cast_nonneg d)]
    congr 1; ring

/-- Data-processing inequality for `twoStageJointSY`: post-processing `X` by any Markov kernel `Q`
cannot increase mutual information with `S`. -/
theorem mutualInfo_twoStageJointSY_le {𝓜 𝓓 𝓢 𝒳 𝓨 : Type*} [MeasurableSpace 𝓢]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝓨] (P_SX : 𝓜 → 𝓓 → Measure (𝓢 × 𝒳)) (M : 𝓜) (alg : 𝓓)
    (Q : Kernel 𝒳 𝓨) [IsProbabilityMeasure (P_SX M alg)] [IsMarkovKernel Q] :
    InformationTheory.mutualInfo (twoStageJointSY P_SX M alg Q) ≤
      InformationTheory.mutualInfo (P_SX M alg) := by
  set ρ := P_SX M alg
  have hmeas : Measurable (fun p : (𝓢 × 𝒳) × 𝓨 ↦ (p.1.1, p.2)) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hprod : (((ρ.fst.prod ρ.snd) ⊗ₘ Q.prodMkLeft 𝓢).map fun p ↦ (p.1.1, p.2)) =
      ρ.fst.prod (Q ∘ₘ ρ.snd) := by
    refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
    rw [Measure.map_apply hmeas (hs.prod ht)]
    have hpre : (fun p : (𝓢 × 𝒳) × 𝓨 ↦ (p.1.1, p.2)) ⁻¹' (s ×ˢ t) = (s ×ˢ univ) ×ˢ t := by
      ext ⟨⟨_, _⟩, _⟩; simp
    rw [hpre, Measure.compProd_apply_prod (hs.prod .univ) ht,
      ← lintegral_indicator (hs.prod .univ)]
    have hind : (fun p : 𝓢 × 𝒳 ↦
          (s ×ˢ (univ : Set 𝒳)).indicator (fun q ↦ Kernel.prodMkLeft 𝓢 Q q t) p) =
        fun p ↦ s.indicator (fun _ ↦ 1) p.1 * Q p.2 t := by
      ext ⟨a, x⟩; by_cases ha : a ∈ s <;> simp [ha]
    rw [hind, lintegral_prod_mul (measurable_const.indicator hs).aemeasurable
      (Kernel.measurable_coe Q ht).aemeasurable, lintegral_indicator hs]
    simp [Measure.bind_apply ht Q.aemeasurable]
  rw [mutualInfo_def, fst_twoStageJointSY, snd_twoStageJointSY, ← hprod, twoStageJointSY_def]
  exact (klDiv_map_le _ _ hmeas).trans_eq
    ((klDiv_compProd_left _ _ _).trans (mutualInfo_def ρ).symm)

/-- Appending a deterministic measurable summary `f y` to `y` preserves mutual information:
`I(S; (Y, f Y)) = I(S; Y)`. -/
theorem mutualInfo_map_graph_eq {𝓢 𝓨 𝒵 : Type*} [MeasurableSpace 𝓢] [MeasurableSpace 𝓨]
    [MeasurableSpace 𝒵] (ρ : Measure (𝓢 × 𝓨)) [IsProbabilityMeasure ρ] {f : 𝓨 → 𝒵}
    (hf : Measurable f) :
    InformationTheory.mutualInfo (ρ.map (Prod.map id fun y ↦ (y, f y))) =
      InformationTheory.mutualInfo ρ := by
  have hg : Measurable (fun y : 𝓨 ↦ (y, f y)) := measurable_id.prodMk hf
  refine le_antisymm (mutualInfo_map_prodMap_le ρ measurable_id hg) ?_
  have hret : (ρ.map (Prod.map id fun y ↦ (y, f y))).map (Prod.map id Prod.fst) = ρ := by
    rw [Measure.map_map (measurable_id.prodMap measurable_fst) (measurable_id.prodMap hg)]
    exact Measure.map_id
  simpa [hret] using
    mutualInfo_map_prodMap_le (ρ.map (Prod.map id fun y ↦ (y, f y))) measurable_id measurable_fst

/-- Appending a randomized post-processing `Z ~ κ Y` to `Y` preserves mutual information:
`I(S; (Y, Z)) = I(S; Y)`. -/
theorem mutualInfo_compProd_prodMkLeft_eq {𝓢 𝓨 𝒵 : Type*} [MeasurableSpace 𝓢]
    [MeasurableSpace 𝓨] [MeasurableSpace 𝒵] (ρ : Measure (𝓢 × 𝓨)) [IsProbabilityMeasure ρ]
    (κ : Kernel 𝓨 𝒵) [IsMarkovKernel κ] :
    InformationTheory.mutualInfo
        (((ρ ⊗ₘ κ.prodMkLeft 𝓢).map fun p ↦ (p.1.1, (p.1.2, p.2)))) =
      InformationTheory.mutualInfo ρ := by
  let Q : Kernel 𝓨 (𝓨 × 𝒵) := Kernel.id ×ₖ κ
  have heq : (((ρ ⊗ₘ κ.prodMkLeft 𝓢).map fun p ↦ (p.1.1, (p.1.2, p.2)))) =
      twoStageJointSY (fun (_ : Unit) (_ : Unit) ↦ ρ) () () Q := by
    refine ext_of_generate_finite _ generateFrom_prod.symm isPiSystem_prod ?_ (by simp)
    rintro _ ⟨s, hs, w, hw, rfl⟩
    have hmeas₁ : Measurable (fun p : (𝓢 × 𝓨) × 𝒵 ↦ (p.1.1, (p.1.2, p.2))) :=
      (measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    have hmeas₂ : Measurable (fun p : (𝓢 × 𝓨) × (𝓨 × 𝒵) ↦ (p.1.1, p.2)) :=
      (measurable_fst.comp measurable_fst).prodMk measurable_snd
    rw [Measure.map_apply hmeas₁ (hs.prod hw), twoStageJointSY_def,
      Measure.map_apply hmeas₂ (hs.prod hw), Measure.compProd_apply (hmeas₁ (hs.prod hw)),
      Measure.compProd_apply (hmeas₂ (hs.prod hw))]
    refine lintegral_congr fun ⟨a, y⟩ ↦ ?_
    by_cases ha : a ∈ s
    · have hpre₁ : Prod.mk (a, y) ⁻¹' ((fun p : (𝓢 × 𝓨) × 𝒵 ↦ (p.1.1, (p.1.2, p.2))) ⁻¹'
          (s ×ˢ w)) = Prod.mk y ⁻¹' w := by ext z; simp [ha]
      have hpre₂ : Prod.mk (a, y) ⁻¹' ((fun p : (𝓢 × 𝓨) × (𝓨 × 𝒵) ↦ (p.1.1, p.2)) ⁻¹'
          (s ×ˢ w)) = w := by ext q; simp [ha]
      rw [hpre₁, hpre₂, Kernel.prodMkLeft_apply, Kernel.prodMkLeft_apply]
      dsimp only [Q]
      rw [Kernel.prod_apply' _ _ _ hw, Kernel.id_apply,
        lintegral_dirac' _ (measurable_measure_prodMk_left hw)]
    · have hpre₁ : Prod.mk (a, y) ⁻¹' ((fun p : (𝓢 × 𝓨) × 𝒵 ↦ (p.1.1, (p.1.2, p.2))) ⁻¹'
          (s ×ˢ w)) = ∅ := by ext z; simp [ha]
      have hpre₂ : Prod.mk (a, y) ⁻¹' ((fun p : (𝓢 × 𝓨) × (𝓨 × 𝒵) ↦ (p.1.1, p.2)) ⁻¹'
          (s ×ˢ w)) = ∅ := by ext q; simp [ha]
      simp [hpre₁, hpre₂]
  refine le_antisymm ?_ ?_
  · rw [heq]
    exact mutualInfo_twoStageJointSY_le (fun _ _ ↦ ρ) () () Q
  · have hmeas₁ : Measurable (fun p : (𝓢 × 𝓨) × 𝒵 ↦ (p.1.1, (p.1.2, p.2))) :=
      (measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    have hret : (((ρ ⊗ₘ κ.prodMkLeft 𝓢).map fun p ↦ (p.1.1, (p.1.2, p.2)))).map
        (Prod.map id Prod.fst) = ρ := by
      rw [Measure.map_map (measurable_id.prodMap measurable_fst) hmeas₁]
      change (ρ ⊗ₘ κ.prodMkLeft 𝓢).fst = ρ
      exact Measure.fst_compProd _ _
    have := mutualInfo_map_prodMap_le
      (((ρ ⊗ₘ κ.prodMkLeft 𝓢).map fun p ↦ (p.1.1, (p.1.2, p.2)))) measurable_id measurable_fst
    rwa [hret] at this

end CoordChannel

/-! ### Privacy-induced Gaussian noise floor -/

section NoiseFloor

/-- Privacy-induced coordinatewise Gaussian noise floor
`\sigma_{\min}^2(\varepsilon, d) := 1 / (\exp(2 \varepsilon / d) - 1)`. -/
noncomputable def gaussianNoiseFloor (ε : ℝ) (d : ℕ) : ℝ :=
  1 / (Real.exp (2 * ε / (d : ℝ)) - 1)

theorem gaussianNoiseFloor_def (ε : ℝ) (d : ℕ) :
    gaussianNoiseFloor ε d = 1 / (Real.exp (2 * ε / (d : ℝ)) - 1) := by rfl

/-- For `0 < ε` and `0 < d`, `0 < gaussianNoiseFloor ε d`. -/
theorem gaussianNoiseFloor_pos {ε : ℝ} {d : ℕ} (hε : 0 < ε) (hd : 0 < d) :
    0 < gaussianNoiseFloor ε d := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [gaussianNoiseFloor_def]
  exact div_pos one_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity)))

/-- `gaussianNoiseFloor ε d` is decreasing (antitone) in the privacy budget `ε` on `(0, ∞)`. -/
theorem antitoneOn_gaussianNoiseFloor {d : ℕ} (hd : 0 < d) :
    AntitoneOn (fun ε ↦ gaussianNoiseFloor ε d) (Ioi 0) := by
  intro ε₁ hε₁ ε₂ _ h₁₂
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hε₁' : 0 < ε₁ := hε₁
  have hden₁ : 0 < Real.exp (2 * ε₁ / (d : ℝ)) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  have hden_le : Real.exp (2 * ε₁ / (d : ℝ)) - 1 ≤ Real.exp (2 * ε₂ / (d : ℝ)) - 1 :=
    sub_le_sub_right (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) hd'.le)) 1
  simpa only [gaussianNoiseFloor_def] using one_div_le_one_div_of_le hden₁ hden_le

/-- As the privacy budget `ε → ∞`, `gaussianNoiseFloor ε d → 0` for `0 < d`. -/
theorem tendsto_gaussianNoiseFloor_atTop {d : ℕ} (hd : 0 < d) :
    Tendsto (fun ε ↦ gaussianNoiseFloor ε d) atTop (𝓝 0) := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hlin : Tendsto (fun ε : ℝ ↦ 2 * ε / (d : ℝ)) atTop atTop := by
    have heq : (fun ε : ℝ ↦ 2 * ε / (d : ℝ)) = fun ε ↦ (2 / (d : ℝ)) * ε := by ext ε; ring
    rw [heq]
    exact Tendsto.const_mul_atTop (by positivity) tendsto_id
  have hexp : Tendsto (fun ε : ℝ ↦ Real.exp (2 * ε / (d : ℝ)) - 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-1) (Real.tendsto_exp_atTop.comp hlin)
  exact (tendsto_inv_atTop_zero.comp hexp).congr fun _ ↦ (one_div _).symm

/-- If `d • scalarGaussianChannelMI v ≤ ENNReal.ofReal ε` with `0 < d` and `0 < ε`, then `v ≠ 0`
and `gaussianNoiseFloor ε d ≤ v`. -/
theorem le_gaussianNoiseFloor_of_nsmul_scalarGaussianChannelMI_le {d : ℕ} {ε : ℝ} {v : ℝ≥0}
    (hd : 0 < d) (hε : 0 < ε) (hle : d • scalarGaussianChannelMI v ≤ ENNReal.ofReal ε) :
    v ≠ 0 ∧ gaussianNoiseFloor ε d ≤ (v : ℝ) := by
  have hv : v ≠ 0 := by
    rintro rfl
    rw [scalarGaussianChannelMI_zero, nsmul_eq_mul,
      ENNReal.mul_top (Nat.cast_ne_zero.mpr hd.ne'), top_le_iff] at hle
    exact ENNReal.ofReal_ne_top hle
  refine ⟨hv, ?_⟩
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hv' : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have h1v : 0 < 1 / (v : ℝ) := div_pos one_pos hv'
  rw [scalarGaussianChannelMI_of_ne_zero hv, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul hd'.le, ENNReal.ofReal_le_ofReal_iff hε.le] at hle
  have hlog : Real.log (1 + 1 / (v : ℝ)) ≤ 2 * ε / (d : ℝ) := by
    rw [le_div_iff₀ hd']
    linarith
  have hexp : 1 + 1 / (v : ℝ) ≤ Real.exp (2 * ε / (d : ℝ)) := by
    have h := Real.exp_le_exp.mpr hlog
    rwa [Real.exp_log (by linarith)] at h
  have hsub : 1 / (v : ℝ) ≤ Real.exp (2 * ε / (d : ℝ)) - 1 := by linarith
  have hinv := one_div_le_one_div_of_le h1v hsub
  rwa [one_div_one_div, ← gaussianNoiseFloor_def] at hinv

/-- Evaluating `d • scalarGaussianChannelMI` at `Real.toNNReal (gaussianNoiseFloor ε d)` attains
`ENNReal.ofReal ε` with equality whenever `0 < d` and `0 < ε`. -/
theorem nsmul_scalarGaussianChannelMI_noiseFloor_eq {d : ℕ} {ε : ℝ} (hd : 0 < d) (hε : 0 < ε) :
    d • scalarGaussianChannelMI (Real.toNNReal (gaussianNoiseFloor ε d)) = ENNReal.ofReal ε := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hpos : 0 < gaussianNoiseFloor ε d := gaussianNoiseFloor_pos hε hd
  set v₀ : ℝ≥0 := Real.toNNReal (gaussianNoiseFloor ε d)
  have hv₀_ne : v₀ ≠ 0 := (Real.toNNReal_pos.mpr hpos).ne'
  have hv₀_coe : (v₀ : ℝ) = gaussianNoiseFloor ε d := Real.coe_toNNReal _ hpos.le
  have hinside : 1 + 1 / (v₀ : ℝ) = Real.exp (2 * ε / (d : ℝ)) := by
    rw [hv₀_coe, gaussianNoiseFloor_def, one_div_one_div]
    ring
  rw [scalarGaussianChannelMI_of_ne_zero hv₀_ne, hinside, Real.log_exp, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hd'.le]
  congr 1
  field_simp [hd'.ne']

end NoiseFloor

/-! ### Coordinatewise Gaussian MI-privatization lower-bound template -/

section MetaTheorem

variable {𝓜 𝓓 𝓓' 𝓢 𝓨 : Type*} [MeasurableSpace 𝓢] [MeasurableSpace 𝓨]

/-- Restricting `P_SY` along an embedding `ι : 𝓓' → 𝓓` (such as restricting from general mechanisms
to coordinatewise Gaussian procedures) cannot decrease `privateStrictMinimaxQuantile`. -/
theorem privateStrictMinimaxQuantile_comp_le (P_SY : 𝓜 → 𝓓 → Measure (𝓢 × 𝓨))
    (L : 𝓜 → 𝓨 → ℝ≥0∞) (ι : 𝓓' → 𝓓) (δ ε : ℝ) :
    privateStrictMinimaxQuantile P_SY L δ ε ≤
      privateStrictMinimaxQuantile (fun M a ↦ P_SY M (ι a)) L δ ε := by
  rw [privateStrictMinimaxQuantile_def, privateStrictMinimaxQuantile_def,
    strictMinimaxQuantile_def, strictMinimaxQuantile_def]
  refine le_iInf fun alg ↦ le_trans
    (iInf_le _ ⟨ι alg.1, isMIPrivateRule_iff.mpr fun M ↦ isMIPrivateRule_iff.mp alg.2 M⟩) ?_
  simp only [privateOutputLaw_def]; exact le_rfl

/-- Restricting `P_SY` along `ι : 𝓓' → 𝓓` cannot decrease `privateLowerMinimaxQuantile`. -/
theorem privateLowerMinimaxQuantile_comp_le (P_SY : 𝓜 → 𝓓 → Measure (𝓢 × 𝓨))
    (L : 𝓜 → 𝓨 → ℝ≥0∞) (ι : 𝓓' → 𝓓) (δ ε : ℝ) :
    privateLowerMinimaxQuantile P_SY L δ ε ≤
      privateLowerMinimaxQuantile (fun M a ↦ P_SY M (ι a)) L δ ε := by
  rw [privateLowerMinimaxQuantile_def, privateLowerMinimaxQuantile_def,
    lowerMinimaxQuantile_def, lowerMinimaxQuantile_def]
  refine sInf_le_sInf fun r hr ↦ ?_
  simp only [mem_ofPred_eq] at hr ⊢
  refine le_trans (le_iInf fun alg ↦ le_trans
    (iInf_le _ ⟨ι alg.1, isMIPrivateRule_iff.mpr fun M ↦ isMIPrivateRule_iff.mp alg.2 M⟩) ?_) hr
  simp only [privateOutputLaw_def]; exact le_rfl

/-- Privacy-induced variance floor condition: every `ε`-MI-feasible rule `alg` has noise variance
`σSq alg.1` bounded below by `σMinSq`. -/
def HasGaussianNoiseFloor (P_SY : 𝓜 → 𝓓 → Measure (𝓢 × 𝓨)) (σSq : 𝓓 → ℝ≥0)
    (ε σMinSq : ℝ) : Prop :=
  ∀ alg : MIPrivateClass P_SY ε, σMinSq ≤ (σSq alg.1 : ℝ)

theorem hasGaussianNoiseFloor_def (P_SY : 𝓜 → 𝓓 → Measure (𝓢 × 𝓨)) (σSq : 𝓓 → ℝ≥0)
    (ε σMinSq : ℝ) :
    HasGaussianNoiseFloor P_SY σSq ε σMinSq =
      (∀ alg : MIPrivateClass P_SY ε, σMinSq ≤ (σSq alg.1 : ℝ)) := by rfl

/-- Two-point separation and KL-scaling condition under Gaussian privatization: `0 < a`,
`φ : ℝ → ℝ` is nonnegative, nondecreasing on `[0, ∞)`, and left-continuous on `(0, ∞)`, and for
every `u > 0` there exist models `M₁, M₂ : 𝓜` with `L(M₁, y) + L(M₂, y) ≥ 2 φ(u)` and
`KL(P^{M₁, alg} ‖ P^{M₂, alg}) ≤ a u² / (1 + σSq alg)`. -/
def HasGaussianTwoPointHardness (P_SY : 𝓜 → 𝓓 → Measure (𝓢 × 𝓨)) (L : 𝓜 → 𝓨 → ℝ≥0∞)
    (σSq : 𝓓 → ℝ≥0) (ε a : ℝ) (φ : ℝ → ℝ) : Prop :=
  0 < a ∧ (∀ u ≥ 0, 0 ≤ φ u) ∧ MonotoneOn φ (Ici 0) ∧
    (∀ u > 0, ContinuousWithinAt φ (Iio u) u) ∧
    ∀ u > 0, ∃ M₁ M₂ : 𝓜,
      (∀ y : 𝓨, ENNReal.ofReal (2 * φ u) ≤ L M₁ y + L M₂ y) ∧
      ∀ alg : MIPrivateClass P_SY ε,
        klDiv (privateOutputLaw P_SY M₁ alg) (privateOutputLaw P_SY M₂ alg) ≤
          ENNReal.ofReal (a * u ^ 2 / (1 + (σSq alg.1 : ℝ)))

theorem hasGaussianTwoPointHardness_def (P_SY : 𝓜 → 𝓓 → Measure (𝓢 × 𝓨)) (L : 𝓜 → 𝓨 → ℝ≥0∞)
    (σSq : 𝓓 → ℝ≥0) (ε a : ℝ) (φ : ℝ → ℝ) :
    HasGaussianTwoPointHardness P_SY L σSq ε a φ =
      (0 < a ∧ (∀ u ≥ 0, 0 ≤ φ u) ∧ MonotoneOn φ (Ici 0) ∧
        (∀ u > 0, ContinuousWithinAt φ (Iio u) u) ∧
        ∀ u > 0, ∃ M₁ M₂ : 𝓜,
          (∀ y : 𝓨, ENNReal.ofReal (2 * φ u) ≤ L M₁ y + L M₂ y) ∧
          ∀ alg : MIPrivateClass P_SY ε,
            klDiv (privateOutputLaw P_SY M₁ alg) (privateOutputLaw P_SY M₂ alg) ≤
              ENNReal.ofReal (a * u ^ 2 / (1 + (σSq alg.1 : ℝ)))) := by rfl

/-- Coordinatewise Gaussian MI-privatization minimax quantile lower bound: under
`HasGaussianNoiseFloor` and `HasGaussianTwoPointHardness`, for every `δ ∈ (0, 1 / 2)` both
`privateLowerMinimaxQuantile` and `privateStrictMinimaxQuantile` are at least
`ENNReal.ofReal (φ √((1 + σMinSq) / a * lecamLogBound δ))`. -/
theorem gaussian_private_minimax_quantile (P_SY : 𝓜 → 𝓓 → Measure (𝓢 × 𝓨))
    [∀ M alg, IsProbabilityMeasure (P_SY M alg)] {L : 𝓜 → 𝓨 → ℝ≥0∞} (hL : ∀ M, Measurable (L M))
    {σSq : 𝓓 → ℝ≥0} {ε σMinSq a : ℝ} {φ : ℝ → ℝ}
    (hfloor : HasGaussianNoiseFloor P_SY σSq ε σMinSq)
    (hhard : HasGaussianTwoPointHardness P_SY L σSq ε a φ)
    {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) (1 / 2)) :
    ENNReal.ofReal (φ √((1 + σMinSq) / a * lecamLogBound δ)) ≤
        privateLowerMinimaxQuantile P_SY L δ ε ∧
      ENNReal.ofReal (φ √((1 + σMinSq) / a * lecamLogBound δ)) ≤
        privateStrictMinimaxQuantile P_SY L δ ε := by
  rcases hhard with ⟨ha, _, hφ_mono, hφ_lcont, hpair⟩
  have hΛ : 0 < lecamLogBound δ := lecamLogBound_pos hδ
  set uStar : ℝ := √((1 + σMinSq) / a * lecamLogBound δ)
  have hlower : ENNReal.ofReal (φ uStar) ≤ privateLowerMinimaxQuantile P_SY L δ ε := by
    rcases le_or_gt (1 + σMinSq) 0 with hnonpos | hpos
    · have huStar0 : uStar = 0 :=
        Real.sqrt_eq_zero_of_nonpos
          (mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hnonpos ha.le) hΛ.le)
      set u₁ : ℝ := √(lecamLogBound δ / (2 * a))
      have hu₁_pos : 0 < u₁ := Real.sqrt_pos.mpr (by positivity)
      obtain ⟨M₁, M₂, hsep, hkl_bound⟩ := hpair u₁ hu₁_pos
      have hkl_lt : (⨆ alg : MIPrivateClass P_SY ε,
          klDiv (privateOutputLaw P_SY M₁ alg) (privateOutputLaw P_SY M₂ alg)) <
          ENNReal.ofReal (lecamLogBound δ) := by
        refine lt_of_le_of_lt (iSup_le fun alg ↦ ?_)
          ((ENNReal.ofReal_lt_ofReal_iff hΛ).mpr (half_lt_self hΛ))
        refine (hkl_bound alg).trans (ENNReal.ofReal_le_ofReal ?_)
        have h1_le : 1 ≤ 1 + (σSq alg.1 : ℝ) := by linarith [NNReal.coe_nonneg (σSq alg.1)]
        have hsq : u₁ ^ 2 = lecamLogBound δ / (2 * a) := Real.sq_sqrt (by positivity)
        calc
          a * u₁ ^ 2 / (1 + (σSq alg.1 : ℝ)) ≤ a * u₁ ^ 2 / 1 :=
            div_le_div_of_nonneg_left (by positivity) zero_lt_one h1_le
          _ = lecamLogBound δ / 2 := by rw [div_one, hsq]; field_simp [ha.ne']
      have hle := (private_hp_interactive_lecam_kl P_SY hL hδ ε hsep hkl_lt).1
      rw [huStar0]
      exact (ENNReal.ofReal_le_ofReal
        (hφ_mono (le_refl (0 : ℝ)) hu₁_pos.le hu₁_pos.le)).trans hle
    · have hrad_pos : 0 < (1 + σMinSq) / a * lecamLogBound δ := by positivity
      have huStar_pos : 0 < uStar := Real.sqrt_pos.mpr hrad_pos
      have hstep : ∀ η ∈ Ioo (0 : ℝ) 1,
          ENNReal.ofReal (φ ((1 - η) * uStar)) ≤ privateLowerMinimaxQuantile P_SY L δ ε := by
        intro η hη
        set uη : ℝ := (1 - η) * uStar
        have h1η : 0 < 1 - η := sub_pos.mpr hη.2
        have huη_pos : 0 < uη := mul_pos h1η huStar_pos
        obtain ⟨M₁, M₂, hsep, hkl_bound⟩ := hpair uη huη_pos
        have h1η_sq : (1 - η) ^ 2 < 1 := by nlinarith [hη.1, hη.2]
        have hkl_lt : (⨆ alg : MIPrivateClass P_SY ε,
            klDiv (privateOutputLaw P_SY M₁ alg) (privateOutputLaw P_SY M₂ alg)) <
            ENNReal.ofReal (lecamLogBound δ) := by
          refine lt_of_le_of_lt (iSup_le fun alg ↦ ?_)
            ((ENNReal.ofReal_lt_ofReal_iff hΛ).mpr (mul_lt_of_lt_one_left hΛ h1η_sq))
          refine (hkl_bound alg).trans (ENNReal.ofReal_le_ofReal ?_)
          have hden : 1 + σMinSq ≤ 1 + (σSq alg.1 : ℝ) := by linarith [hfloor alg]
          have huStar_sq : uStar ^ 2 = (1 + σMinSq) / a * lecamLogBound δ :=
            Real.sq_sqrt hrad_pos.le
          calc
            a * uη ^ 2 / (1 + (σSq alg.1 : ℝ)) ≤ a * uη ^ 2 / (1 + σMinSq) :=
              div_le_div_of_nonneg_left (by positivity) hpos hden
            _ = (1 - η) ^ 2 * lecamLogBound δ := by
              have : uη ^ 2 = (1 - η) ^ 2 * uStar ^ 2 := by ring
              rw [this, huStar_sq]
              field_simp [ha.ne', hpos.ne']
        exact (private_hp_interactive_lecam_kl P_SY hL hδ ε hsep hkl_lt).1
      have hcont_lin : Continuous (fun η : ℝ ↦ (1 - η) * uStar) := by fun_prop
      have hu_tend : Tendsto (fun η : ℝ ↦ (1 - η) * uStar) (𝓝[>] 0) (𝓝[<] uStar) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · simpa using (hcont_lin.continuousAt (x := (0 : ℝ))).tendsto.mono_left
            (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        · filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
          exact mem_Iio.mpr (by nlinarith)
      have hlim : Tendsto (fun η : ℝ ↦ ENNReal.ofReal (φ ((1 - η) * uStar))) (𝓝[>] 0)
          (𝓝 (ENNReal.ofReal (φ uStar))) :=
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          ((hφ_lcont uStar huStar_pos).tendsto.comp hu_tend)
      refine le_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with η hη using hstep η hη
  exact ⟨hlower, hlower.trans (privateLowerMinimaxQuantile_le_privateStrictMinimaxQuantile _ _ _ _)⟩

end MetaTheorem

end Papers.arxiv_2606_23096
