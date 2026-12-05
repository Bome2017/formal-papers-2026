module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo Li, Mykhailo Potomkin, "Kinetics of an
   Expanding Bacterial Colony: Continuum Modeling and Analysis", arXiv:2608.22640 (v1),
   https://arxiv.org/abs/2608.22640. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_22640.SteadyState3DInterface
public import Papers.arxiv_2608_22640.VerticalDepletion
public import TauCeti.Analysis.Sobolev.W1p.Basic

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import TauCeti.Analysis.BoundedVariation.DensityEstimates
import TauCeti.Analysis.Distribution.TestFunction.Divergence
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace

/-!
# Converse Elliptic Interface Equivalence and Uniqueness

Completes Theorem `\ref{t:3Dminimizer}` (`arXiv:2608.22640v1`, Section 2.2) with:

* Uniqueness of classical elliptic interface solutions (`eq_of_isClassicalInterfaceSolution`),
* Converse `(ii) → (iii)` and full equivalence `(i) ↔ (ii) ↔ (iii)` when smooth `ContDiff ℝ 2`
  subdomain representatives exist (`laplacian_sub_monodRate_eq_zero_of_isSteadyWeakSolution`,
  `mul_laplacian_eq_zero_of_isSteadyWeakSolution`,
  `interfaceFluxJump_ae_eq_zero_of_isSteadyWeakSolution`,
  `interfaceFluxJump_eq_zero_of_continuousWithinAt`, `neumann_variational_of_isSteadyWeakSolution`,
  `isClassicalInterfaceSolution_of_isSteadyWeakSolution`,
  `isClassicalInterfaceSolution_iff_of_contDiff`),
* Direct verbatim lower flux bound `|q| - √ξ(q) ≤ z_*` (`verticalMonodHeight_ge_abs_flux_sub_sqrt`).
* Universal refutation and concrete witness for the reversed flux ordering `q_h < q_0` in
  Proposition `\ref{p:depletion}` (`not_verticalFluxZero_lt_flux0`,
  `exists_verticalFluxZero_gt_flux0`).

## Source correspondence

* `li2026bacterial.tex` (`arXiv:2608.22640v1`):
  `\label{t:3Dminimizer}` (lines 992–1220), `\label{zstarq}` (Section 3.3, line 2445), and
  `\label{p:depletion}` (Section 3.3, lines 2465, 2591).
-/

public section

noncomputable section

open Bornology Filter InnerProductSpace Laplacian MeasureTheory Metric Module Set
open TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal

namespace Papers.arxiv_2608_22640

open TauCeti

/-! ### Converse `(ii) → (iii)` and uniqueness for Theorem `\ref{t:3Dminimizer}` -/

section ConverseInterface

variable {d : ℕ} (hd : 0 < d) {Ω ΩPlus ΩMinus : Opens (EuclideanSpace ℝ (Fin d))}

private theorem locInt_finVar_ind {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {s : Set E}
    (hs : MeasurableSet s) (hper : perimeter volume (⊤ : Opens E) s < (⊤ : ℝ≥0∞)) (U : Opens E) :
    LocallyIntegrableOn (s.indicator (1 : E → ℝ)) U volume ∧ ∀ K, IsCompact K → K ⊆ U →
      ∃ V : Opens E, K ⊆ (V : Set E) ∧ totalVariationOn volume V (s.indicator 1) ≠ (⊤ : ℝ≥0∞) :=
  ⟨((locallyIntegrable_const (1 : ℝ)).indicator hs).locallyIntegrableOn U,
    fun K _ _ ↦ ⟨⊤, subset_univ K, by simpa only [perimeter_def] using hper.ne⟩⟩

private theorem gaussGreen_top_test {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiff ℝ 2 g)
    {s : Set (EuclideanSpace ℝ (Fin d))} (hs : MeasurableSet s)
    (hper : perimeter volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) s < (⊤ : ℝ≥0∞))
    (ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) :
    ∫ x in s, (⟪∇ g x, ∇ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ + Δ g x * ψ x) =
      ∫ y : (⊤ : Opens (EuclideanSpace ℝ (Fin d))),
        ψ y * ⟪∇ g y, outerNormal volume ⊤ s y⟫_ℝ ∂variationMeasure volume ⊤ (s.indicator 1) := by
  let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨hu, hfin⟩ := locInt_finVar_ind hs hper ⊤
  have hgrad1 : ContDiff ℝ 1 (∇ g) := hg.gradient_right (by norm_num)
  have hgg := integral_trace_fderiv_mul_indicator_eq_integral_inner_outerNormal hu hfin
    ((ψ.contDiff.of_le (by simp)).smul hgrad1) ψ.hasCompactSupport.smul_right (subset_univ _)
  have hlhs : (∫ x, LinearMap.trace ℝ E (fderiv ℝ (fun y ↦ ψ y • ∇ g y) x : E →ₗ[ℝ] E) *
        s.indicator 1 x) =
      ∫ x in s, (⟪∇ g x, ∇ (ψ : E → ℝ) x⟫_ℝ + Δ g x * ψ x) := by
    rw [← integral_indicator hs]; refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ s
    · simp only [indicator_of_mem hx, Pi.one_apply, mul_one]
      rw [trace_fderiv_smul (ψ.contDiff.differentiable (by simp) x)
          (hgrad1.differentiable one_ne_zero x),
        laplacian_eq_trace_iteratedGradientChain_one g x, iteratedGradientChain_succ,
        iteratedGradientChain_zero]
      have hf : fderiv ℝ (ψ : E → ℝ) x (∇ g x) = ⟪∇ g x, ∇ (ψ : E → ℝ) x⟫_ℝ := by
        rw [real_inner_comm, inner_gradient_left]
      rw [hf]; ring
    · simp [hx]
  exact hlhs.symm.trans (hgg.trans (integral_congr_ae (Eventually.of_forall fun y ↦ by
    change ⟪ψ ↑y • ∇ g ↑y, _⟫_ℝ = _; rw [real_inner_smul_left])))

private theorem outerNormal_top_inclusion {s : Set (EuclideanSpace ℝ (Fin d))}
    (hs : MeasurableSet s) (hper : perimeter volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) s < ⊤) :
    ∀ᵐ y : Ω ∂variationMeasure volume Ω (s.indicator 1),
      outerNormal volume ⊤ s (inclusion (SetLike.coe_subset_coe.2 (le_top : Ω ≤ ⊤)) y) =
        outerNormal volume Ω s y := by
  let E := EuclideanSpace ℝ (Fin d); let u := s.indicator (1 : E → ℝ)
  have hsub : (Ω : Set E) ⊆ (⊤ : Opens E) := SetLike.coe_subset_coe.2 (le_top : Ω ≤ ⊤)
  let inc := inclusion hsub
  have hemb := (Opens.isOpenEmbedding_of_le (le_top : Ω ≤ ⊤)).measurableEmbedding
  obtain ⟨huT, hfinT⟩ := locInt_finVar_ind hs hper ⊤
  obtain ⟨huO, hfinO⟩ := locInt_finVar_ind hs hper Ω
  have hmap := map_inclusion_variationMeasure huT hfinT (le_top : Ω ≤ ⊤)
  have hσ_li : LocallyIntegrable (fun y : Ω ↦ polarDensity volume ⊤ u (inc y))
      (variationMeasure volume Ω u) := by
    have := Ω.isOpen.locallyCompactSpace
    exact locallyIntegrable_iff.2 fun K hK ↦ Measure.integrableOn_of_bounded hK.measure_lt_top.ne
      (measurable_polarDensity.comp (continuous_inclusion hsub).measurable).aestronglyMeasurable
      (M := 1) (ae_restrict_of_ae (hemb.ae_map_iff.mp <|
        ((ae_norm_polarDensity_eq_one huT hfinT).mono fun _ hz ↦ hz.le).filter_mono
          (hmap ▸ ae_mono Measure.restrict_le_self)))
  have hσ_eq : (fun y : Ω ↦ polarDensity volume ⊤ u (inc y))
      =ᵐ[variationMeasure volume Ω u] polarDensity volume Ω u := by
    refine ae_eq_polarDensity huO hfinO hσ_li fun φ ↦ ?_
    let φT : 𝓓((⊤ : Opens E), E) := TestFunction.monoCLM ℝ φ
    have hφT : ∀ x : E, φT x = φ x := fun x ↦ by simp [φT, TestFunction.monoCLM_apply, le_top]
    simp_rw [fun x ↦ (congrFun (TestFunction.divergenceCLM_monoCLM (le_top : Ω ≤ ⊤) φ) x).symm]
    rw [integral_divergenceCLM_mul_eq_neg_integral_inner_polarDensity huT hfinT φT, neg_inj,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ((↑) : (⊤ : Opens E) → E) ⁻¹' Ω)
        (fun z hz ↦ by rw [hφT, image_eq_zero_of_notMem_tsupport
          fun hts ↦ hz (φ.tsupport_subset hts), inner_zero_left])]
    have h1 : (∫ z in ((↑) : (⊤ : Opens E) → E) ⁻¹' (Ω : Set E),
          ⟪φT z, polarDensity volume ⊤ u z⟫_ℝ ∂variationMeasure volume ⊤ u) =
        ∫ z, ⟪φT z, polarDensity volume ⊤ u z⟫_ℝ ∂(variationMeasure volume Ω u).map inc := by
      dsimp only [inc, u]; rw [hmap]; rfl
    exact h1.trans ((hemb.integral_map _).trans
      (integral_congr_ae (Eventually.of_forall fun y ↦ by dsimp only; rw [hφT])))
  have hnT := hemb.ae_map_iff.mp ((ae_outerNormal_eq (s := s)).filter_mono
    (hmap ▸ ae_mono Measure.restrict_le_self))
  filter_upwards [hnT, ae_outerNormal_eq (μ := volume) (Ω := Ω) (s := s), hσ_eq] with y h1 h2 h3
  rw [h1, h3, h2]

private theorem testSubspace_of_tsupport_subset_inter
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ΓD : Set (EuclideanSpace ℝ (Fin d))} {ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)}
    (hsupp : ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))) ∩ ΓD, ψ x = 0) :
    W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 ψ) ∈ TestSubspace hd hΩ ΓD := by
  let E := EuclideanSpace ℝ (Fin d)
  let uψ := W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 ψ)
  rw [mem_testSubspace_iff]
  let σ := PDE.euclideanSurfaceMeasure (Ω : Set E)
  let ν := σ.restrict ΓD
  have htr_ae : (partialBoundaryTraceL hd hΩ ΓD uψ : E → ℝ) =ᵐ[ν] ψ :=
    (partialBoundaryTraceL_ae_eq hd hΩ ΓD uψ).trans
      ((frontierTraceEuclidL_ae_eq_of_continuousOn hd hΩ ψ.continuous.continuousOn
        (W1p.value_restrictL_ofTestFunctionₗ_ae (U := Ω) (p := 2) le_top ψ)).filter_mono
        (ae_mono (Measure.restrict_le_self (μ := σ) (s := ΓD))))
  have hfr_univ : σ (frontier (Ω : Set E))ᶜ = 0 := by
    rw [PDE.euclideanSurfaceMeasure_apply _ isClosed_frontier.measurableSet.compl,
      compl_inter_self, measure_empty]
  have hzero_ae : (partialBoundaryTraceL hd hΩ ΓD uψ : E → ℝ) =ᵐ[ν] (0 : E → ℝ) := by
    have hae0 : (ψ : E → ℝ) =ᵐ[ν] (0 : E → ℝ) := by
      rw [EventuallyEq, ae_iff]
      have hsupp_meas : MeasurableSet {x : E | (ψ : E → ℝ) x ≠ 0} :=
        (measurableSet_singleton (0 : ℝ)).compl.preimage ψ.continuous.measurable
      change ν {x : E | (ψ : E → ℝ) x ≠ 0} = 0
      dsimp only [ν]
      rw [Measure.restrict_apply hsupp_meas]
      refine measure_mono_null (fun x hx ↦ ?_) hfr_univ
      intro hxfr
      exact absurd (hsupp x ⟨hxfr, hx.2⟩) hx.1
    exact htr_ae.trans hae0
  exact Lp.ext (hzero_ae.trans (Lp.coeFn_zero ℝ 2 ν).symm)

private theorem nonneg_on_open_of_continuousOn_ae_nonneg {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsOpenPosMeasure] {U : Set E} (hU : IsOpen U) {f : E → ℝ}
    (hf_cont : ContinuousOn f U) (hf_ae : ∀ᵐ x ∂μ.restrict U, 0 ≤ f x) :
    ∀ x ∈ U, 0 ≤ f x := by
  intro x hx; by_contra hlt; push Not at hlt
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp
    (((hf_cont.continuousAt (hU.mem_nhds hx)).eventually_lt continuousAt_const hlt).and
      (hU.mem_nhds hx))
  have hzero : ∀ᵐ y ∂μ.restrict (ball x r), 0 ≤ f y :=
    hf_ae.filter_mono (ae_mono (Measure.restrict_mono (fun y hy ↦ (hball y hy).2) le_rfl))
  have hne : NeBot (ae (μ.restrict (ball x r))) :=
    ae_restrict_neBot.mpr (Metric.measure_ball_pos μ x hr).ne'
  obtain ⟨y, hyb, hy0⟩ := ((ae_restrict_mem measurableSet_ball).and hzero).exists
  exact not_lt_of_ge hy0 (hball y hyb).1

private theorem eq_zero_on_open_of_continuousOn_ae_zero {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsOpenPosMeasure] {U : Set E} (hU : IsOpen U) {f : E → ℝ}
    (hf_cont : ContinuousOn f U) (hf_ae : f =ᵐ[μ.restrict U] (0 : E → ℝ)) :
    ∀ x ∈ U, f x = 0 := fun x hx ↦
  le_antisymm (neg_nonneg.mp (nonneg_on_open_of_continuousOn_ae_nonneg hU hf_cont.neg
    (hf_ae.mono fun y hy ↦ by simp [hy]) x hx))
    (nonneg_on_open_of_continuousOn_ae_nonneg hU hf_cont (hf_ae.mono fun y hy ↦ hy.symm.le) x hx)

private theorem hasCompactSupport_mul_testFunction {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : E → ℝ} (ψ : 𝓓((⊤ : Opens E), ℝ)) :
    HasCompactSupport fun x ↦ F x * ψ x :=
  HasCompactSupport.of_support_subset_isCompact ψ.hasCompactSupport fun x hx ↦
    subset_tsupport _ (fun h0 ↦ hx (by simp [h0]))

private theorem integrableOn_of_continuous_mul_testFunction {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsLocallyFiniteMeasure μ] {F : E → ℝ} (hF : Continuous F)
    (ψ : 𝓓((⊤ : Opens E), ℝ)) (S : Set E) :
    IntegrableOn (fun x ↦ F x * ψ x) S μ :=
  ((hF.mul ψ.continuous).integrable_of_hasCompactSupport
    (hasCompactSupport_mul_testFunction ψ)).integrableOn

private theorem variational_interface_identity
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hsubP : ΩPlus ≤ Ω) (hsubM : ΩMinus ≤ Ω)
    (hdisj : Disjoint (ΩPlus : Set (EuclideanSpace ℝ (Fin d))) ΩMinus)
    (hnull : volume ((Ω : Set (EuclideanSpace ℝ (Fin d))) \ (↑ΩPlus ∪ ↑ΩMinus)) = 0)
    (hperP : perimeter volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ↑ΩPlus < ⊤)
    (hperM : perimeter volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ↑ΩMinus < ⊤)
    (d₀ : ℝ) {c : W1p volume Ω 2}
    (hc_nonneg : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ W1p.value c x)
    {gPlus gMinus : EuclideanSpace ℝ (Fin d) → ℝ}
    (hgP : ContDiff ℝ 2 gPlus) (hgM : ContDiff ℝ 2 gMinus)
    (hvalP : W1p.value c =ᵐ[volume.restrict (ΩPlus : Set (EuclideanSpace ℝ (Fin d)))] gPlus)
    (hgradP : W1p.gradient c =ᵐ[volume.restrict (ΩPlus : Set (EuclideanSpace ℝ (Fin d)))] ∇ gPlus)
    (hgradM : W1p.gradient c =ᵐ[volume.restrict (ΩMinus : Set (EuclideanSpace ℝ (Fin d)))] ∇ gMinus)
    (ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) :
    let E := EuclideanSpace ℝ (Fin d)
    let uψ := W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 ψ)
    let inc := inclusion (SetLike.coe_subset_coe.2 (le_top : Ω ≤ ⊤))
    let Sin : Set (⊤ : Opens E) := ((↑) : (⊤ : Opens E) → E) ⁻¹' (Ω : Set E)
    let μP := variationMeasure volume (⊤ : Opens E) ((ΩPlus : Set E).indicator 1)
    let μM := variationMeasure volume (⊤ : Opens E) ((ΩMinus : Set E).indicator 1)
    let νP := variationMeasure volume Ω ((ΩPlus : Set E).indicator 1)
    (∫ x in (Ω : Set E),
      (jumpDiffusion d₀ (ΩPlus : Set E) x * ⟪W1p.gradient c x, W1p.gradient uψ x⟫_ℝ +
        (ΩPlus : Set E).indicator (fun _ ↦ monodRate (W1p.value c x) * W1p.value uψ x) x)) =
      -(∫ x in (ΩPlus : Set E), (Δ gPlus x - monodRateClamp (gPlus x)) * ψ x) -
        (∫ x in (ΩMinus : Set E), (d₀ * Δ gMinus x) * ψ x) +
        (∫ y : Ω, ψ (inc y) *
          interfaceFluxJump d₀ gPlus gMinus (outerNormal volume Ω (ΩPlus : Set E) y) y ∂νP) +
        (∫ y in Sinᶜ, ψ y * ⟪∇ gPlus y, outerNormal volume ⊤ (ΩPlus : Set E) y⟫_ℝ ∂μP) +
        (∫ y in Sinᶜ, ψ y * (d₀ * ⟪∇ gMinus y,
          outerNormal volume ⊤ (ΩMinus : Set E) y⟫_ℝ) ∂μM) := by
  dsimp only
  let E := EuclideanSpace ℝ (Fin d)
  set uψ := W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 ψ)
  have hval_ψ := W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (U := Ω) (p := 2) le_top ψ
  have hgrad_ψ :=
    (W1p.gradient_restrictL_ae (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 ψ)).trans
      ((W1p.gradient_ofTestFunctionₗ_top_ae ψ).filter_mono (ae_mono Measure.restrict_le_self))
  have hres_eq : volume.restrict (Ω : Set E) =
      volume.restrict ((ΩPlus : Set E) ∪ (ΩMinus : Set E)) :=
    Measure.restrict_congr_set (eventuallyEqSet_iff.mpr (ae_iff.mpr (measure_mono_null
      (fun x hx ↦ by
        have := @union_subset E (ΩPlus : Set E) ΩMinus Ω hsubP hsubM x
        simp only [mem_ofPred_eq] at hx; exact ⟨by tauto, by tauto⟩) hnull)))
  have : IsFiniteMeasure (volume.restrict (Ω : Set E)) :=
    isFiniteMeasure_restrict.mpr (isBoundedLipschitzDomain_iff.mp hΩ).1.measure_lt_top.ne
  have hint_Ω := integrable_weakIntegrand d₀ ΩPlus.isOpen.measurableSet hc_nonneg uψ
  let gM0 : E → ℝ := d₀ • gMinus; have hgM0 : ContDiff ℝ 2 gM0 := hgM.const_smul d₀
  have hgP_nonneg_ae : ∀ᵐ x ∂volume.restrict (ΩPlus : Set E), 0 ≤ gPlus x := by
    filter_upwards [hc_nonneg.filter_mono (ae_mono (Measure.restrict_mono hsubP le_rfl)),
      hvalP] with x h1 h2
    rwa [← h2]
  have hsplit : (∫ x in (Ω : Set E),
        (jumpDiffusion d₀ (ΩPlus : Set E) x * ⟪W1p.gradient c x, W1p.gradient uψ x⟫_ℝ +
          (ΩPlus : Set E).indicator (fun _ ↦ monodRate (W1p.value c x) * W1p.value uψ x) x)) =
      (∫ x in (ΩPlus : Set E), (⟪∇ gPlus x, ∇ (ψ : E → ℝ) x⟫_ℝ + Δ gPlus x * ψ x)) +
        (∫ x in (ΩMinus : Set E), (⟪∇ gM0 x, ∇ (ψ : E → ℝ) x⟫_ℝ + Δ gM0 x * ψ x)) -
        (∫ x in (ΩPlus : Set E), (Δ gPlus x - monodRateClamp (gPlus x)) * ψ x) -
        (∫ x in (ΩMinus : Set E), (d₀ * Δ gMinus x) * ψ x) := by
    have h1 : (∫ x in (Ω : Set E),
          (jumpDiffusion d₀ (ΩPlus : Set E) x * ⟪W1p.gradient c x, W1p.gradient uψ x⟫_ℝ +
            (ΩPlus : Set E).indicator (fun _ ↦ monodRate (W1p.value c x) * W1p.value uψ x) x)) =
        (∫ x in (ΩPlus : Set E),
            (⟪∇ gPlus x, ∇ (ψ : E → ℝ) x⟫_ℝ + monodRateClamp (gPlus x) * ψ x)) +
          ∫ x in (ΩMinus : Set E), ⟪∇ gM0 x, ∇ (ψ : E → ℝ) x⟫_ℝ := by
      refine (congrArg (fun μ ↦ ∫ x, (jumpDiffusion d₀ (ΩPlus : Set E) x *
        ⟪W1p.gradient c x, W1p.gradient uψ x⟫_ℝ + (ΩPlus : Set E).indicator
          (fun _ ↦ monodRate (W1p.value c x) * W1p.value uψ x) x) ∂μ) hres_eq).trans ?_
      rw [setIntegral_union hdisj ΩMinus.isOpen.measurableSet
        (hint_Ω.mono_measure ((Measure.restrict_mono subset_union_left le_rfl).trans_eq
          hres_eq.symm))
        (hint_Ω.mono_measure ((Measure.restrict_mono subset_union_right le_rfl).trans_eq
          hres_eq.symm))]
      congr 1
      · refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem ΩPlus.isOpen.measurableSet, hvalP, hgradP, hgP_nonneg_ae,
          ae_restrict_of_ae_restrict_of_subset hsubP hval_ψ,
          ae_restrict_of_ae_restrict_of_subset hsubP hgrad_ψ] with x hx hvc hgc hnn hvψ hgψ
        rw [jumpDiffusion_of_mem d₀ hx, one_mul, indicator_of_mem hx, hgc, hgψ, hvc, hvψ,
          monodRateClamp_of_nonneg hnn]
      · refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem ΩMinus.isOpen.measurableSet, hgradM,
          ae_restrict_of_ae_restrict_of_subset hsubM hgrad_ψ] with x hx hgc hgψ
        have hxnotP := hdisj.notMem_of_mem_right hx
        dsimp only [gM0]
        rw [jumpDiffusion_of_notMem d₀ hxnotP, indicator_of_notMem hxnotP, add_zero, hgc, hgψ,
          gradient_const_smul, starRingEnd_apply, star_trivial, real_inner_smul_left]
    have hgrad_ψ_supp : HasCompactSupport (∇ (ψ : E → ℝ)) :=
      HasCompactSupport.of_support_subset_isCompact ψ.hasCompactSupport fun x hx ↦ by
        by_contra hnt
        have hopen : IsOpen (tsupport (ψ : E → ℝ))ᶜ := (isClosed_tsupport _).isOpen_compl
        have hev : (ψ : E → ℝ) =ᶠ[𝓝 x] 0 :=
          eventuallyEq_of_mem (hopen.mem_nhds hnt)
            fun y hy ↦ image_eq_zero_of_notMem_tsupport hy
        exact hx (by
          rw [show ∇ (ψ : E → ℝ) x = (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (ψ : E → ℝ) x)
            from rfl, hev.fderiv_eq]
          simp)
    have hP_grad : IntegrableOn (fun x : E ↦ ⟪∇ gPlus x, ∇ (ψ : E → ℝ) x⟫_ℝ) ΩPlus volume :=
      (((hgP.continuous_gradient two_ne_zero).inner
        (ψ.contDiff.continuous_gradient (by simp))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hgrad_ψ_supp fun x hx ↦
          subset_tsupport _ fun h0 ↦ hx (by simp [h0]))).integrableOn
    have hP_res : IntegrableOn (fun x : E ↦ (Δ gPlus x - monodRateClamp (gPlus x)) * ψ x)
        ΩPlus volume :=
      integrableOn_of_continuous_mul_testFunction
        ((hgP.laplacian (m := 0) (by norm_num)).continuous.sub
          (continuous_monodRateClamp.comp hgP.continuous)) ψ ΩPlus
    have hM_grad : IntegrableOn (fun x : E ↦ ⟪∇ gM0 x, ∇ (ψ : E → ℝ) x⟫_ℝ) ΩMinus volume :=
      (((hgM0.continuous_gradient two_ne_zero).inner
        (ψ.contDiff.continuous_gradient (by simp))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hgrad_ψ_supp fun x hx ↦
          subset_tsupport _ fun h0 ↦ hx (by simp [h0]))).integrableOn
    have hM_res : IntegrableOn (fun x : E ↦ (d₀ * Δ gMinus x) * ψ x) ΩMinus volume :=
      integrableOn_of_continuous_mul_testFunction
        (continuous_const.mul (hgM.laplacian (m := 0) (by norm_num)).continuous) ψ ΩMinus
    have hP_sum : (∫ x in (ΩPlus : Set E),
          (⟪∇ gPlus x, ∇ (ψ : E → ℝ) x⟫_ℝ + monodRateClamp (gPlus x) * ψ x)) =
        (∫ x in (ΩPlus : Set E), (⟪∇ gPlus x, ∇ (ψ : E → ℝ) x⟫_ℝ + Δ gPlus x * ψ x)) -
          ∫ x in (ΩPlus : Set E), (Δ gPlus x - monodRateClamp (gPlus x)) * ψ x := by
      have ha : IntegrableOn
          (fun x : E ↦ ⟪∇ gPlus x, ∇ (ψ : E → ℝ) x⟫_ℝ + Δ gPlus x * ψ x) ΩPlus volume :=
        hP_grad.add (integrableOn_of_continuous_mul_testFunction
          (hgP.laplacian (m := 0) (by norm_num)).continuous ψ ΩPlus)
      rw [← integral_sub ha hP_res]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_); ring
    have hM_sum : (∫ x in (ΩMinus : Set E), ⟪∇ gM0 x, ∇ (ψ : E → ℝ) x⟫_ℝ) =
        (∫ x in (ΩMinus : Set E), (⟪∇ gM0 x, ∇ (ψ : E → ℝ) x⟫_ℝ + Δ gM0 x * ψ x)) -
          ∫ x in (ΩMinus : Set E), (d₀ * Δ gMinus x) * ψ x := by
      have ha : IntegrableOn
          (fun x : E ↦ ⟪∇ gM0 x, ∇ (ψ : E → ℝ) x⟫_ℝ + Δ gM0 x * ψ x) ΩMinus volume :=
        hM_grad.add (integrableOn_of_continuous_mul_testFunction
          (hgM0.laplacian (m := 0) (by norm_num)).continuous ψ ΩMinus)
      rw [← integral_sub ha hM_res]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      have hlap : Δ gM0 x = d₀ * Δ gMinus x := by
        dsimp only [gM0]; rw [laplacian_smul, smul_eq_mul]; exact hgM.contDiffAt
      dsimp only
      rw [hlap]; ring
    rw [h1, hP_sum, hM_sum]; ring
  let Sin : Set (⊤ : Opens E) := ((↑) : (⊤ : Opens E) → E) ⁻¹' (Ω : Set E)
  have hSin_m : MeasurableSet Sin :=
    Ω.isOpen.measurableSet.preimage continuous_subtype_val.measurable
  let μP := variationMeasure volume (⊤ : Opens E) ((ΩPlus : Set E).indicator 1)
  let μM := variationMeasure volume (⊤ : Opens E) ((ΩMinus : Set E).indicator 1)
  have hint_var {s : Set E} {g : E → ℝ} (hg : ContDiff ℝ 2 g) :
      Integrable (fun y : (⊤ : Opens E) ↦ ψ y * ⟪∇ g y, outerNormal volume ⊤ s y⟫_ℝ)
        (variationMeasure volume ⊤ (s.indicator 1)) :=
    (integrable_inner_polarDensity (μ := volume) (Ω := ⊤) (u := s.indicator 1)
      (ψ.continuous.smul (hg.continuous_gradient two_ne_zero)) ψ.hasCompactSupport.smul_right
      (subset_univ _)).neg.congr (ae_outerNormal_eq.mono fun y hy ↦ by
      simp [hy, real_inner_smul_left, inner_neg_right])
  have hintP : Integrable _ μP := hint_var hgP; have hintM : Integrable _ μM := hint_var hgM0
  have hemb := (Opens.isOpenEmbedding_of_le (le_top : Ω ≤ ⊤)).measurableEmbedding
  obtain ⟨huPT, hfinPT⟩ := locInt_finVar_ind ΩPlus.isOpen.measurableSet hperP ⊤
  obtain ⟨huMT, hfinMT⟩ := locInt_finVar_ind ΩMinus.isOpen.measurableSet hperM ⊤
  have hmapP := map_inclusion_variationMeasure huPT hfinPT (le_top : Ω ≤ ⊤)
  have hmapM := map_inclusion_variationMeasure huMT hfinMT (le_top : Ω ≤ ⊤)
  have hset_ae : (ΩMinus : Set E) =ᵐ[volume.restrict (Ω : Set E)] (ΩPlus : Set E)ᶜ := by
    rw [eventuallyEqSet_iff, ae_restrict_iff' Ω.isOpen.measurableSet, ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) hnull
    simp only [mem_ofPred_eq, not_imp, mem_compl_iff] at hx
    exact ⟨hx.1, fun hu ↦ hx.2 (hu.elim
      (fun hxP ↦ ⟨fun hM ↦ absurd hM (hdisj.notMem_of_mem_left hxP),
        fun hnotP ↦ absurd hxP hnotP⟩)
      (fun hxM ↦ ⟨fun _ ↦ hdisj.notMem_of_mem_right hxM, fun _ ↦ hxM⟩))⟩
  have hind_ae : (ΩMinus : Set E).indicator (1 : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)]
      fun x ↦ 1 - (ΩPlus : Set E).indicator 1 x :=
    (indicator_ae_eq_of_ae_eq_set hset_ae).trans (Eventually.of_forall fun x ↦ by
      by_cases hx : x ∈ (ΩPlus : Set E) <;> simp [hx])
  have hvar_eq := (variationMeasure_congr_ae hind_ae).trans (variationMeasure_const_sub 1)
  let νP := variationMeasure volume Ω ((ΩPlus : Set E).indicator 1)
  let inc := inclusion (SetLike.coe_subset_coe.2 (le_top : Ω ≤ ⊤))
  have hresM : μM.restrict Sin = νP.map inc :=
    hmapM.symm.trans (congrArg (Measure.map inc) hvar_eq)
  have hint_flux :
      (∫ y in Sin, ψ y * ⟪∇ gPlus y, outerNormal volume ⊤ (ΩPlus : Set E) y⟫_ℝ ∂μP) +
        (∫ y in Sin, ψ y * ⟪∇ gM0 y, outerNormal volume ⊤ (ΩMinus : Set E) y⟫_ℝ ∂μM) =
      ∫ y : Ω, ψ (inc y) *
        interfaceFluxJump d₀ gPlus gMinus (outerNormal volume Ω (ΩPlus : Set E) y) y ∂νP := by
    have hiP : (∫ y : Ω, ψ (inc y) * ⟪∇ gPlus (inc y),
          outerNormal volume ⊤ (ΩPlus : Set E) (inc y)⟫_ℝ ∂νP) =
        ∫ y in Sin, ψ y * ⟪∇ gPlus y, outerNormal volume ⊤ (ΩPlus : Set E) y⟫_ℝ ∂μP := by
      have hmapP' : μP.restrict Sin = Measure.map inc νP := hmapP.symm
      rw [hmapP']
      exact (hemb.integral_map (fun y : (⊤ : Opens E) ↦
        ψ y * ⟪∇ gPlus y, outerNormal volume ⊤ (ΩPlus : Set E) y⟫_ℝ)).symm
    have hiM : (∫ y : Ω, ψ (inc y) * ⟪∇ gM0 (inc y),
          outerNormal volume ⊤ (ΩMinus : Set E) (inc y)⟫_ℝ ∂νP) =
        ∫ y in Sin, ψ y * ⟪∇ gM0 y, outerNormal volume ⊤ (ΩMinus : Set E) y⟫_ℝ ∂μM := by
      rw [hresM]
      exact (hemb.integral_map (fun y : (⊤ : Opens E) ↦
        ψ y * ⟪∇ gM0 y, outerNormal volume ⊤ (ΩMinus : Set E) y⟫_ℝ)).symm
    have hintP_ν : Integrable (fun y : Ω ↦ ψ (inc y) *
          ⟪∇ gPlus (inc y), outerNormal volume ⊤ (ΩPlus : Set E) (inc y)⟫_ℝ) νP :=
      (hemb.integrable_map_iff (g := fun y : (⊤ : Opens E) ↦
        ψ y * ⟪∇ gPlus y, outerNormal volume ⊤ (ΩPlus : Set E) y⟫_ℝ)).mp
        (hmapP.symm ▸ hintP.restrict)
    have hintM_ν : Integrable (fun y : Ω ↦ ψ (inc y) *
          ⟪∇ gM0 (inc y), outerNormal volume ⊤ (ΩMinus : Set E) (inc y)⟫_ℝ) νP :=
      (hemb.integrable_map_iff (g := fun y : (⊤ : Opens E) ↦
        ψ y * ⟪∇ gM0 y, outerNormal volume ⊤ (ΩMinus : Set E) y⟫_ℝ)).mp
        (hresM ▸ hintM.restrict)
    rw [← hiP, ← hiM, ← integral_add hintP_ν hintM_ν]
    refine integral_congr_ae ?_
    have hnM_comp := hvar_eq ▸ outerNormal_top_inclusion (Ω := Ω)
      ΩMinus.isOpen.measurableSet hperM
    filter_upwards [ae_mem_reducedBoundary (μ := volume) (Ω := Ω) (s := (ΩPlus : Set E)),
      outerNormal_top_inclusion (Ω := Ω) ΩPlus.isOpen.measurableSet hperP, hnM_comp]
      with y hy_rb hyP hyM
    have hy_rb' : (y : E) ∈ reducedBoundary volume Ω (ΩPlus : Set E) := hy_rb
    dsimp only [inc, gM0]
    rw [hyP, hyM, outerNormal_congr_ae hset_ae, outerNormal_compl hy_rb', gradient_const_smul,
      starRingEnd_apply, star_trivial, real_inner_smul_left, inner_neg_right, interfaceFluxJump_def]
    ring
  have hM_compl :
      (∫ y in Sinᶜ, ψ y * ⟪∇ gM0 y, outerNormal volume ⊤ (ΩMinus : Set E) y⟫_ℝ ∂μM) =
      ∫ y in Sinᶜ, ψ y * (d₀ * ⟪∇ gMinus y, outerNormal volume ⊤ (ΩMinus : Set E) y⟫_ℝ) ∂μM :=
    setIntegral_congr_fun hSin_m.compl fun y _ ↦ by
      dsimp only [gM0]; rw [gradient_const_smul, starRingEnd_apply, star_trivial,
        real_inner_smul_left]
  rw [hsplit, gaussGreen_top_test hgP ΩPlus.isOpen.measurableSet hperP ψ,
    gaussGreen_top_test hgM0 ΩMinus.isOpen.measurableSet hperM ψ,
    ← integral_add_compl hSin_m hintP, ← integral_add_compl hSin_m hintM, hM_compl]
  have hinc_coe : ∀ y : Ω, (inc y : E) = (y : E) := fun _ ↦ rfl
  simp_rw [hinc_coe] at hint_flux ⊢
  linarith [hint_flux]

/-- Uniqueness of classical elliptic interface solutions (Theorem `\ref{t:3Dminimizer}` `(iii)`). -/
theorem eq_of_isClassicalInterfaceSolution
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hsubP : ΩPlus ≤ Ω) (hsubM : ΩMinus ≤ Ω)
    (hdisj : Disjoint (ΩPlus : Set (EuclideanSpace ℝ (Fin d))) ΩMinus)
    (hnull : volume ((Ω : Set (EuclideanSpace ℝ (Fin d))) \ (↑ΩPlus ∪ ↑ΩMinus)) = 0)
    (hperP : perimeter volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ↑ΩPlus < ⊤)
    (hperM : perimeter volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ↑ΩMinus < ⊤)
    {d₀ : ℝ} (hd₀ : 0 < d₀) {ΓD : Set (EuclideanSpace ℝ (Fin d))} (hΓD : MeasurableSet ΓD)
    (hΓD_pos : 0 < PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) ΓD)
    {c₀ c₁ c₂ : W1p volume Ω 2} {gPlus₁ gMinus₁ gPlus₂ gMinus₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hcl₁ : IsClassicalInterfaceSolution hd ΩPlus ΩMinus hΩ d₀ ΓD c₀ c₁ gPlus₁ gMinus₁)
    (hcl₂ : IsClassicalInterfaceSolution hd ΩPlus ΩMinus hΩ d₀ ΓD c₀ c₂ gPlus₂ gMinus₂) :
    c₁ = c₂ :=
  eq_of_isSteadyWeakSolution hd hΩ hconn hd₀ ΩPlus.isOpen.measurableSet hΓD_pos
    (isSteadyWeakSolution_of_isClassicalInterfaceSolution hd hΩ hsubP hsubM hdisj hnull hperP
      hperM hd₀.le hΓD hcl₁)
    (isSteadyWeakSolution_of_isClassicalInterfaceSolution hd hΩ hsubP hsubM hdisj hnull hperP
      hperM hd₀.le hΓD hcl₂)

/-- Converse step 1: a weak solution with a `ContDiff ℝ 2` representative `gPlus` on `ΩPlus`
satisfies `Δ gPlus - monodRate (gPlus) = 0` pointwise everywhere on `ΩPlus`. -/
theorem laplacian_sub_monodRate_eq_zero_of_isSteadyWeakSolution
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hsubP : ΩPlus ≤ Ω) (hsubM : ΩMinus ≤ Ω)
    (hdisj : Disjoint (ΩPlus : Set (EuclideanSpace ℝ (Fin d))) ΩMinus)
    (hnull : volume ((Ω : Set (EuclideanSpace ℝ (Fin d))) \ (↑ΩPlus ∪ ↑ΩMinus)) = 0)
    (hperP : perimeter volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ↑ΩPlus < ⊤)
    (hperM : perimeter volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ↑ΩMinus < ⊤)
    {d₀ : ℝ} {ΓD : Set (EuclideanSpace ℝ (Fin d))} {c₀ c : W1p volume Ω 2}
    (hweak : IsSteadyWeakSolution hd hΩ d₀ ↑ΩPlus ΓD c₀ c)
    {gPlus gMinus : EuclideanSpace ℝ (Fin d) →
      ℝ} (hgP : ContDiff ℝ 2 gPlus) (hgM : ContDiff ℝ 2 gMinus)
    (hvalP : W1p.value c =ᵐ[volume.restrict (ΩPlus : Set (EuclideanSpace ℝ (Fin d)))] gPlus)
    (hgradP : W1p.gradient c =ᵐ[volume.restrict (ΩPlus : Set (EuclideanSpace ℝ (Fin d)))] ∇ gPlus)
    (hgradM : W1p.gradient c =ᵐ[volume.restrict (ΩMinus : Set (EuclideanSpace ℝ (Fin d)))] ∇ gMinus)
      :
    ∀ x ∈ ΩPlus, Δ gPlus x - monodRate (gPlus x) = 0 := by
  let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨hc_adm, htest⟩ := (isSteadyWeakSolution_iff hd hΩ d₀ ↑ΩPlus ΓD c₀ c).mp hweak
  obtain ⟨hc_nonneg, _⟩ := (mem_admissibleConc_iff hd hΩ ΓD c₀ c).mp hc_adm
  have hgP_nonneg_ae : ∀ᵐ x ∂volume.restrict (ΩPlus : Set E), 0 ≤ gPlus x := by
    filter_upwards [hc_nonneg.filter_mono (ae_mono (Measure.restrict_mono hsubP le_rfl)),
      hvalP] with x h1 h2
    rwa [← h2]
  have hgP_nonneg : ∀ x ∈ ΩPlus, 0 ≤ gPlus x :=
    nonneg_on_open_of_continuousOn_ae_nonneg ΩPlus.isOpen hgP.continuous.continuousOn hgP_nonneg_ae
  have hclamp_ae : (fun x : E ↦ Δ gPlus x - monodRateClamp (gPlus x))
      =ᵐ[volume.restrict (ΩPlus : Set E)] (0 : E → ℝ) := by
    rw [EventuallyEq, ae_restrict_iff' ΩPlus.isOpen.measurableSet]
    refine ΩPlus.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (((hgP.laplacian (m := 0) (by norm_num)).continuous.sub
        (continuous_monodRateClamp.comp hgP.continuous)).continuousOn.locallyIntegrableOn
          ΩPlus.isOpen.measurableSet)
      fun φ hφ_cd hφ_cs hφ_supp ↦ ?_
    let ψ : 𝓓((⊤ : Opens E), ℝ) := ⟨φ, hφ_cd, hφ_cs, subset_univ _⟩
    have hψ_sub : tsupport (ψ : E → ℝ) ⊆ (ΩPlus : Set E) := hφ_supp
    have h0 := htest (W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 ψ))
      (testSubspace_of_tsupport_subset_inter hd hΩ fun x hx ↦ image_eq_zero_of_notMem_tsupport
        fun hts ↦ hx.1.2 (Ω.isOpen.interior_eq.symm ▸ hsubP (hψ_sub hts)))
    have hid := variational_interface_identity hΩ hsubP hsubM hdisj hnull hperP hperM d₀
      hc_nonneg hgP hgM hvalP hgradP hgradM ψ
    dsimp only at hid
    have hM0 : (∫ x in (ΩMinus : Set E), (d₀ * Δ gMinus x) * ψ x) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun x hxM ↦ by
        rw [image_eq_zero_of_notMem_tsupport fun hts ↦ hdisj.notMem_of_mem_right hxM (hψ_sub hts),
          mul_zero]
    have hF0 : (∫ y : Ω, ψ (inclusion (SetLike.coe_subset_coe.2 (le_top : Ω ≤ ⊤)) y) *
        interfaceFluxJump d₀ gPlus gMinus (outerNormal volume Ω (ΩPlus : Set E) y) y
        ∂variationMeasure volume Ω ((ΩPlus : Set E).indicator 1)) = 0 :=
      integral_eq_zero_of_ae (ae_mem_reducedBoundary.mono fun y hy ↦ by
        have hnotP : (y : E) ∉ ΩPlus := fun hyP ↦
          (reducedBoundary_subset_frontier hy).2 (ΩPlus.isOpen.interior_eq.symm ▸ hyP)
        dsimp only
        rw [image_eq_zero_of_notMem_tsupport fun hts ↦ hnotP (hψ_sub hts), zero_mul]; rfl)
    have hC1 : (∫ y in (((↑) : (⊤ : Opens E) → E) ⁻¹' (Ω : Set E))ᶜ,
        ψ y * ⟪∇ gPlus y, outerNormal volume ⊤ (ΩPlus : Set E) y⟫_ℝ
        ∂variationMeasure volume ⊤ ((ΩPlus : Set E).indicator 1)) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ by
        rw [image_eq_zero_of_notMem_tsupport fun hts ↦ hy (hsubP (hψ_sub hts)), zero_mul]
    have hC2 : (∫ y in (((↑) : (⊤ : Opens E) → E) ⁻¹' (Ω : Set E))ᶜ,
        ψ y * (d₀ * ⟪∇ gMinus y, outerNormal volume ⊤ (ΩMinus : Set E) y⟫_ℝ)
        ∂variationMeasure volume ⊤ ((ΩMinus : Set E).indicator 1)) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ by
        rw [image_eq_zero_of_notMem_tsupport fun hts ↦ hy (hsubP (hψ_sub hts)), zero_mul]
    have hP0 : (∫ x in (ΩPlus : Set E), (Δ gPlus x - monodRateClamp (gPlus x)) * ψ x) = 0 := by
      linarith [h0, hid, hM0, hF0, hC1, hC2]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [image_eq_zero_of_notMem_tsupport fun hts ↦ hx (hφ_supp hts), zero_smul]]
    rw [setIntegral_congr_fun ΩPlus.isOpen.measurableSet fun x _ ↦ by
        rw [smul_eq_mul, mul_comm]]
    exact hP0
  have hcont : ContinuousOn (fun x : E ↦ Δ gPlus x - monodRate (gPlus x)) (ΩPlus : Set E) :=
    ((hgP.laplacian (m := 0) (by norm_num)).continuous.continuousOn).sub
      (contDiffOn_monodRate.continuousOn.comp hgP.continuous.continuousOn fun x hx ↦
        mem_Ioi.mpr (by linarith [hgP_nonneg x hx]))
  refine eq_zero_on_open_of_continuousOn_ae_zero (μ := volume) ΩPlus.isOpen hcont ?_
  filter_upwards [ae_restrict_mem ΩPlus.isOpen.measurableSet, hclamp_ae] with x hx h0
  change Δ gPlus x - monodRateClamp (gPlus x) = 0 at h0
  simpa [monodRateClamp_of_nonneg (hgP_nonneg x hx)] using h0

/-- Converse step 2: a weak solution with a `ContDiff ℝ 2` representative `gMinus` on `ΩMinus`
satisfies `d₀ * Δ gMinus = 0` pointwise everywhere on `ΩMinus`. -/
theorem mul_laplacian_eq_zero_of_isSteadyWeakSolution
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hsubP : ΩPlus ≤ Ω) (hsubM : ΩMinus ≤ Ω)
    (hdisj : Disjoint (ΩPlus : Set (EuclideanSpace ℝ (Fin d))) ΩMinus)
    (hnull : volume ((Ω : Set (EuclideanSpace ℝ (Fin d))) \ (↑ΩPlus ∪ ↑ΩMinus)) = 0)
    (hperP : perimeter volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ↑ΩPlus < ⊤)
    (hperM : perimeter volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ↑ΩMinus < ⊤)
    {d₀ : ℝ} {ΓD : Set (EuclideanSpace ℝ (Fin d))} {c₀ c : W1p volume Ω 2}
    (hweak : IsSteadyWeakSolution hd hΩ d₀ ↑ΩPlus ΓD c₀ c)
    {gPlus gMinus : EuclideanSpace ℝ (Fin d) →
      ℝ} (hgP : ContDiff ℝ 2 gPlus) (hgM : ContDiff ℝ 2 gMinus)
    (hvalP : W1p.value c =ᵐ[volume.restrict (ΩPlus : Set (EuclideanSpace ℝ (Fin d)))] gPlus)
    (hgradP : W1p.gradient c =ᵐ[volume.restrict (ΩPlus : Set (EuclideanSpace ℝ (Fin d)))] ∇ gPlus)
    (hgradM : W1p.gradient c =ᵐ[volume.restrict (ΩMinus : Set (EuclideanSpace ℝ (Fin d)))] ∇ gMinus)
      :
    ∀ x ∈ ΩMinus, d₀ * Δ gMinus x = 0 := by
  let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨hc_adm, htest⟩ := (isSteadyWeakSolution_iff hd hΩ d₀ ↑ΩPlus ΓD c₀ c).mp hweak
  obtain ⟨hc_nonneg, _⟩ := (mem_admissibleConc_iff hd hΩ ΓD c₀ c).mp hc_adm
  have hae : (fun x : E ↦ d₀ * Δ gMinus x) =ᵐ[volume.restrict (ΩMinus : Set E)] (0 : E → ℝ) := by
    rw [EventuallyEq, ae_restrict_iff' ΩMinus.isOpen.measurableSet]
    refine ΩMinus.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((continuous_const.mul (hgM.laplacian (m := 0) (by norm_num)).continuous).continuousOn
        |>.locallyIntegrableOn ΩMinus.isOpen.measurableSet)
      fun φ hφ_cd hφ_cs hφ_supp ↦ ?_
    let ψ : 𝓓((⊤ : Opens E), ℝ) := ⟨φ, hφ_cd, hφ_cs, subset_univ _⟩
    have hψ_sub : tsupport (ψ : E → ℝ) ⊆ (ΩMinus : Set E) := hφ_supp
    have h0 := htest (W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 ψ))
      (testSubspace_of_tsupport_subset_inter hd hΩ fun x hx ↦ image_eq_zero_of_notMem_tsupport
        fun hts ↦ hx.1.2 (Ω.isOpen.interior_eq.symm ▸ hsubM (hψ_sub hts)))
    have hid := variational_interface_identity hΩ hsubP hsubM hdisj hnull hperP hperM d₀
      hc_nonneg hgP hgM hvalP hgradP hgradM ψ
    dsimp only at hid
    have hP0 : (∫ x in (ΩPlus : Set E), (Δ gPlus x - monodRateClamp (gPlus x)) * ψ x) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun x hxP ↦ by
        rw [image_eq_zero_of_notMem_tsupport fun hts ↦ hdisj.notMem_of_mem_left hxP (hψ_sub hts),
          mul_zero]
    have hF0 : (∫ y : Ω, ψ (inclusion (SetLike.coe_subset_coe.2 (le_top : Ω ≤ ⊤)) y) *
        interfaceFluxJump d₀ gPlus gMinus (outerNormal volume Ω (ΩPlus : Set E) y) y
        ∂variationMeasure volume Ω ((ΩPlus : Set E).indicator 1)) = 0 :=
      integral_eq_zero_of_ae (ae_mem_reducedBoundary.mono fun y hy ↦ by
        by_cases hts : (y : E) ∈ tsupport (ψ : E → ℝ)
        · exact False.elim ((hdisj.symm.closure_right ΩMinus.isOpen).notMem_of_mem_left
            (hψ_sub hts) (frontier_subset_closure (reducedBoundary_subset_frontier hy)))
        · dsimp only; rw [image_eq_zero_of_notMem_tsupport hts, zero_mul]; rfl)
    have hC1 : (∫ y in (((↑) : (⊤ : Opens E) → E) ⁻¹' (Ω : Set E))ᶜ,
        ψ y * ⟪∇ gPlus y, outerNormal volume ⊤ (ΩPlus : Set E) y⟫_ℝ
        ∂variationMeasure volume ⊤ ((ΩPlus : Set E).indicator 1)) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ by
        rw [image_eq_zero_of_notMem_tsupport fun hts ↦ hy (hsubM (hψ_sub hts)), zero_mul]
    have hC2 : (∫ y in (((↑) : (⊤ : Opens E) → E) ⁻¹' (Ω : Set E))ᶜ,
        ψ y * (d₀ * ⟪∇ gMinus y, outerNormal volume ⊤ (ΩMinus : Set E) y⟫_ℝ)
        ∂variationMeasure volume ⊤ ((ΩMinus : Set E).indicator 1)) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ by
        rw [image_eq_zero_of_notMem_tsupport fun hts ↦ hy (hsubM (hψ_sub hts)), zero_mul]
    have hM0 : (∫ x in (ΩMinus : Set E), (d₀ * Δ gMinus x) * ψ x) = 0 := by
      linarith [h0, hid, hP0, hF0, hC1, hC2]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [image_eq_zero_of_notMem_tsupport fun hts ↦ hx (hφ_supp hts), zero_smul]]
    rw [setIntegral_congr_fun ΩMinus.isOpen.measurableSet fun x _ ↦ by
        rw [smul_eq_mul, mul_comm]]
    exact hM0
  exact eq_zero_on_open_of_continuousOn_ae_zero ΩMinus.isOpen
    (continuous_const.mul (hgM.laplacian (m := 0) (by norm_num)).continuous).continuousOn hae

private theorem variational_boundary_identity
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hsubP : ΩPlus ≤ Ω) (hsubM : ΩMinus ≤ Ω)
    (hdisj : Disjoint (ΩPlus : Set (EuclideanSpace ℝ (Fin d))) ΩMinus)
    (hnull : volume ((Ω : Set (EuclideanSpace ℝ (Fin d))) \ (↑ΩPlus ∪ ↑ΩMinus)) = 0)
    (hperP : perimeter volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ↑ΩPlus < ⊤)
    (hperM : perimeter volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ↑ΩMinus < ⊤)
    {d₀ : ℝ} {ΓD : Set (EuclideanSpace ℝ (Fin d))} {c₀ c : W1p volume Ω 2}
    (hweak : IsSteadyWeakSolution hd hΩ d₀ ↑ΩPlus ΓD c₀ c)
    {gPlus gMinus : EuclideanSpace ℝ (Fin d) →
      ℝ} (hgP : ContDiff ℝ 2 gPlus) (hgM : ContDiff ℝ 2 gMinus)
    (hvalP : W1p.value c =ᵐ[volume.restrict (ΩPlus : Set (EuclideanSpace ℝ (Fin d)))] gPlus)
    (hgradP : W1p.gradient c =ᵐ[volume.restrict (ΩPlus : Set (EuclideanSpace ℝ (Fin d)))] ∇ gPlus)
    (hgradM : W1p.gradient c =ᵐ[volume.restrict (ΩMinus : Set (EuclideanSpace ℝ (Fin d)))] ∇ gMinus)
    {ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)}
    (hsupp : ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))) ∩ ΓD, ψ x = 0) :
    let E := EuclideanSpace ℝ (Fin d)
    let inc := inclusion (SetLike.coe_subset_coe.2 (le_top : Ω ≤ ⊤))
    let Sin : Set (⊤ : Opens E) := ((↑) : (⊤ : Opens E) → E) ⁻¹' (Ω : Set E)
    let μP := variationMeasure volume (⊤ : Opens E) ((ΩPlus : Set E).indicator 1)
    let μM := variationMeasure volume (⊤ : Opens E) ((ΩMinus : Set E).indicator 1)
    let νP := variationMeasure volume Ω ((ΩPlus : Set E).indicator 1)
    (∫ y : Ω, ψ (inc y) *
        interfaceFluxJump d₀ gPlus gMinus (outerNormal volume Ω (ΩPlus : Set E) y) y ∂νP) +
      (∫ y in Sinᶜ, ψ y * ⟪∇ gPlus y, outerNormal volume ⊤ (ΩPlus : Set E) y⟫_ℝ ∂μP) +
      (∫ y in Sinᶜ, ψ y * (d₀ * ⟪∇ gMinus y, outerNormal volume ⊤ (ΩMinus : Set E) y⟫_ℝ) ∂μM) =
        0 := by
  let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨hc_adm, htest⟩ := (isSteadyWeakSolution_iff hd hΩ d₀ ↑ΩPlus ΓD c₀ c).mp hweak
  obtain ⟨hc_nonneg, _⟩ := (mem_admissibleConc_iff hd hΩ ΓD c₀ c).mp hc_adm
  have hpdeP := laplacian_sub_monodRate_eq_zero_of_isSteadyWeakSolution hd hΩ hsubP hsubM hdisj
    hnull hperP hperM hweak hgP hgM hvalP hgradP hgradM
  have hpdeM := mul_laplacian_eq_zero_of_isSteadyWeakSolution hd hΩ hsubP hsubM hdisj
    hnull hperP hperM hweak hgP hgM hvalP hgradP hgradM
  have hgP_nn : ∀ x ∈ ΩPlus, 0 ≤ gPlus x := nonneg_on_open_of_continuousOn_ae_nonneg ΩPlus.isOpen
    hgP.continuous.continuousOn (by
      filter_upwards [hc_nonneg.filter_mono (ae_mono (Measure.restrict_mono hsubP le_rfl)),
        hvalP] with x h1 h2
      rwa [← h2])
  have hid := variational_interface_identity hΩ hsubP hsubM hdisj hnull hperP hperM d₀
    hc_nonneg hgP hgM hvalP hgradP hgradM ψ
  dsimp only at hid
  have h0 := htest (W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 ψ))
    (testSubspace_of_tsupport_subset_inter hd hΩ hsupp)
  have hP0 : (∫ x in (ΩPlus : Set E), (Δ gPlus x - monodRateClamp (gPlus x)) * ψ x) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
      rw [monodRateClamp_of_nonneg (hgP_nn x hx), hpdeP x hx, zero_mul]
  have hM0 : (∫ x in (ΩMinus : Set E), (d₀ * Δ gMinus x) * ψ x) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by rw [hpdeM x hx, zero_mul]
  linarith [h0, hid, hP0, hM0]

/-- Converse step 3 (a.e. interface flux jump): for a weak solution with `ContDiff ℝ 2`
subdomain representatives `gPlus, gMinus`, the normal diffusive flux jump vanishes
`variationMeasure`-a.e. on the interface inside `Ω`. -/
theorem interfaceFluxJump_ae_eq_zero_of_isSteadyWeakSolution
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hsubP : ΩPlus ≤ Ω) (hsubM : ΩMinus ≤ Ω)
    (hdisj : Disjoint (ΩPlus : Set (EuclideanSpace ℝ (Fin d))) ΩMinus)
    (hnull : volume ((Ω : Set (EuclideanSpace ℝ (Fin d))) \ (↑ΩPlus ∪ ↑ΩMinus)) = 0)
    (hperP : perimeter volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ↑ΩPlus < ⊤)
    (hperM : perimeter volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ↑ΩMinus < ⊤)
    {d₀ : ℝ} {ΓD : Set (EuclideanSpace ℝ (Fin d))} {c₀ c : W1p volume Ω 2}
    (hweak : IsSteadyWeakSolution hd hΩ d₀ ↑ΩPlus ΓD c₀ c)
    {gPlus gMinus : EuclideanSpace ℝ (Fin d) →
      ℝ} (hgP : ContDiff ℝ 2 gPlus) (hgM : ContDiff ℝ 2 gMinus)
    (hvalP : W1p.value c =ᵐ[volume.restrict (ΩPlus : Set (EuclideanSpace ℝ (Fin d)))] gPlus)
    (hgradP : W1p.gradient c =ᵐ[volume.restrict (ΩPlus : Set (EuclideanSpace ℝ (Fin d)))] ∇ gPlus)
    (hgradM : W1p.gradient c =ᵐ[volume.restrict (ΩMinus : Set (EuclideanSpace ℝ (Fin d)))] ∇ gMinus)
      :
    ∀ᵐ y : Ω ∂variationMeasure volume Ω ((ΩPlus : Set (EuclideanSpace ℝ (Fin d))).indicator 1),
      interfaceFluxJump d₀ gPlus gMinus
        (outerNormal volume Ω (ΩPlus : Set (EuclideanSpace ℝ (Fin d))) y) y = 0 := by
  let E := EuclideanSpace ℝ (Fin d)
  let inc := inclusion (SetLike.coe_subset_coe.2 (le_top : Ω ≤ ⊤))
  let νP := variationMeasure volume Ω ((ΩPlus : Set E).indicator 1)
  let nB : E → E :=
    (reducedBoundary volume Ω (ΩPlus : Set E)).indicator (outerNormal volume Ω (ΩPlus : Set E))
  let F : E → ℝ := fun x ↦ interfaceFluxJump d₀ gPlus gMinus (nB x) x
  have hemb := (Opens.isOpenEmbedding_of_le (le_top : Ω ≤ ⊤)).measurableEmbedding
  have hval_emb : MeasurableEmbedding (Subtype.val : Ω → E) :=
    MeasurableEmbedding.subtype_coe Ω.isOpen.measurableSet
  let μE : Measure E := νP.map (Subtype.val : Ω → E)
  have hνP_fin : νP univ < ⊤ := by
    obtain ⟨huPT, hfinPT⟩ := locInt_finVar_ind ΩPlus.isOpen.measurableSet hperP ⊤
    have hmapP := map_inclusion_variationMeasure huPT hfinPT (le_top : Ω ≤ ⊤)
    have heq : νP univ = variationMeasure volume ⊤ ((ΩPlus : Set E).indicator 1)
        (((↑) : (⊤ : Opens E) → E) ⁻¹' Ω) := by
      have h1 : (Measure.map inc νP) univ =
          (variationMeasure volume ⊤ ((ΩPlus : Set E).indicator 1)).restrict
            (Subtype.val ⁻¹' (Ω : Set E)) univ := by rw [hmapP]
      rw [Measure.map_apply hemb.measurable MeasurableSet.univ, preimage_univ] at h1
      rw [Measure.restrict_apply MeasurableSet.univ, univ_inter] at h1
      exact h1
    rw [heq]
    have htot : variationMeasure volume (⊤ : Opens E) ((ΩPlus : Set E).indicator 1) univ < ⊤ := by
      rw [variationMeasure_univ huPT hfinPT, ← perimeter_def]
      exact hperP
    exact (measure_mono (subset_univ _)).trans_lt htot
  have : IsFiniteMeasure νP := ⟨hνP_fin⟩
  have : IsFiniteMeasure μE := νP.isFiniteMeasure_map (Subtype.val : Ω → E)
  have hF_meas : Measurable F := by
    simp only [F, interfaceFluxJump_def]
    exact (continuous_inner.measurable.comp ((hgP.continuous_gradient two_ne_zero).measurable.prodMk
      (measurable_outerNormal.indicator measurableSet_reducedBoundary))).sub
      (measurable_const.mul (continuous_inner.measurable.comp
        ((hgM.continuous_gradient two_ne_zero).measurable.prodMk
          (measurable_outerNormal.indicator measurableSet_reducedBoundary))))
  obtain ⟨MP, hMP⟩ :=
    (isBoundedLipschitzDomain_iff.mp hΩ).1.isCompact_closure.exists_bound_of_continuousOn
      (hgP.continuous_gradient two_ne_zero).continuousOn
  obtain ⟨MM, hMM⟩ :=
    (isBoundedLipschitzDomain_iff.mp hΩ).1.isCompact_closure.exists_bound_of_continuousOn
      (hgM.continuous_gradient two_ne_zero).continuousOn
  have hF_int : Integrable F μE := by
    rw [← integrableOn_univ]
    refine Measure.integrableOn_of_bounded (measure_ne_top μE univ) hF_meas.aestronglyMeasurable
      (M := MP + |d₀| * MM) ?_
    have hnullE : μE (Ω : Set E)ᶜ = 0 := by
      dsimp only [μE]
      rw [Measure.map_apply continuous_subtype_val.measurable Ω.isOpen.measurableSet.compl,
        preimage_compl, Subtype.coe_preimage_self, compl_univ, measure_empty]
    filter_upwards [ae_restrict_of_ae
      (ae_iff.mpr (show μE {x : E | ¬ x ∈ (Ω : Set E)} = 0 from hnullE))] with x hx
    dsimp only [F]; rw [interfaceFluxJump_def]
    have hn_le : ‖nB x‖ ≤ 1 := by
      dsimp only [nB]
      by_cases hxr : x ∈ reducedBoundary volume Ω (ΩPlus : Set E)
      · rw [Set.indicator_of_mem hxr _, norm_outerNormal hxr]
      · rw [Set.indicator_of_notMem hxr _, norm_zero]; exact zero_le_one
    have h1 := (norm_inner_le_norm (𝕜 := ℝ) (∇ gPlus x) (nB x)).trans
      ((mul_le_mul_of_nonneg_left hn_le (norm_nonneg _)).trans_eq (mul_one _))
    have h2 := (norm_inner_le_norm (𝕜 := ℝ) (∇ gMinus x) (nB x)).trans
      ((mul_le_mul_of_nonneg_left hn_le (norm_nonneg _)).trans_eq (mul_one _))
    calc ‖⟪∇ gPlus x, nB x⟫_ℝ - d₀ * ⟪∇ gMinus x, nB x⟫_ℝ‖
        ≤ ‖⟪∇ gPlus x, nB x⟫_ℝ‖ + ‖d₀ * ⟪∇ gMinus x, nB x⟫_ℝ‖ := norm_sub_le _ _
      _ = ‖⟪∇ gPlus x, nB x⟫_ℝ‖ + |d₀| * ‖⟪∇ gMinus x, nB x⟫_ℝ‖ := by
          rw [norm_mul, Real.norm_eq_abs d₀]
      _ ≤ MP + |d₀| * MM :=
          add_le_add (h1.trans (hMP x (subset_closure hx)))
            (mul_le_mul_of_nonneg_left (h2.trans (hMM x (subset_closure hx))) (abs_nonneg _))
  have hF_ae_Ω : F =ᵐ[μE.restrict (Ω : Set E)] (0 : E → ℝ) := by
    rw [EventuallyEq, ae_restrict_iff' Ω.isOpen.measurableSet]
    refine Ω.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hF_int.integrableOn (s := (Ω : Set E))).locallyIntegrableOn
      fun φ hφ_cd hφ_cs hφ_supp ↦ ?_
    let ψ : 𝓓((⊤ : Opens E), ℝ) := ⟨φ, hφ_cd, hφ_cs, subset_univ _⟩
    have hbd := variational_boundary_identity hd hΩ hsubP hsubM hdisj hnull hperP hperM hweak
      hgP hgM hvalP hgradP hgradM (ψ := ψ) fun x hx ↦
        image_eq_zero_of_notMem_tsupport fun hts ↦ hx.1.2 (Ω.isOpen.interior_eq.symm ▸ hφ_supp hts)
    dsimp only at hbd
    have hC1 : (∫ y in (((↑) : (⊤ : Opens E) → E) ⁻¹' (Ω : Set E))ᶜ,
        ψ y * ⟪∇ gPlus y, outerNormal volume ⊤ (ΩPlus : Set E) y⟫_ℝ
        ∂variationMeasure volume ⊤ ((ΩPlus : Set E).indicator 1)) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ by
        change φ (y : E) * _ = 0
        rw [image_eq_zero_of_notMem_tsupport fun hts ↦ hy (hφ_supp hts), zero_mul]
    have hC2 : (∫ y in (((↑) : (⊤ : Opens E) → E) ⁻¹' (Ω : Set E))ᶜ,
        ψ y * (d₀ * ⟪∇ gMinus y, outerNormal volume ⊤ (ΩMinus : Set E) y⟫_ℝ)
        ∂variationMeasure volume ⊤ ((ΩMinus : Set E).indicator 1)) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ by
        change φ (y : E) * _ = 0
        rw [image_eq_zero_of_notMem_tsupport fun hts ↦ hy (hφ_supp hts), zero_mul]
    have hI0 : (∫ y : Ω, ψ (inc y) *
        interfaceFluxJump d₀ gPlus gMinus (outerNormal volume Ω (ΩPlus : Set E) y) y ∂νP) = 0 := by
      linarith [hbd, hC1, hC2]
    have hint_eq : (∫ x, φ x • F x ∂μE) = ∫ y : Ω, φ (inc y) * F (inc y) ∂νP := by
      simp_rw [smul_eq_mul]
      exact hval_emb.integral_map (fun x ↦ φ x * F x)
    have hF_congr : (∫ y : Ω, φ (inc y) * F (inc y) ∂νP) =
        ∫ y : Ω, ψ (inc y) *
          interfaceFluxJump d₀ gPlus gMinus (outerNormal volume Ω (ΩPlus : Set E) y) y ∂νP :=
      integral_congr_ae (ae_mem_reducedBoundary.mono fun y hy ↦ by
        change φ (y : E) * F (y : E) = _
        simp only [F, nB, Set.indicator_of_mem hy]; rfl)
    rw [hint_eq, hF_congr, hI0]
  have hres : μE.restrict (Ω : Set E) = μE := by
    refine Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr ?_)
    dsimp only [μE]
    rw [show {a : E | a ∉ (Ω : Set E)} = (Ω : Set E)ᶜ from rfl,
      Measure.map_apply continuous_subtype_val.measurable Ω.isOpen.measurableSet.compl,
      preimage_compl, Subtype.coe_preimage_self, compl_univ, measure_empty]
  rw [hres] at hF_ae_Ω
  filter_upwards [hval_emb.ae_map_iff.mp hF_ae_Ω,
    ae_mem_reducedBoundary (μ := volume) (Ω := Ω) (s := (ΩPlus : Set E))] with y hy1 hy2
  simpa [F, nB, Set.indicator_of_mem hy2] using hy1

/-- Converse step 3b (pointwise interface flux jump): at any point `x` of the reduced boundary
`reducedBoundary volume Ω ↑ΩPlus` where the normal flux jump is continuous along
`reducedBoundary volume Ω ↑ΩPlus`, the pointwise flux jump vanishes (`interfaceFluxJump = 0`). -/
theorem interfaceFluxJump_eq_zero_of_continuousWithinAt
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hsubP : ΩPlus ≤ Ω) (hsubM : ΩMinus ≤ Ω)
    (hdisj : Disjoint (ΩPlus : Set (EuclideanSpace ℝ (Fin d))) ΩMinus)
    (hnull : volume ((Ω : Set (EuclideanSpace ℝ (Fin d))) \ (↑ΩPlus ∪ ↑ΩMinus)) = 0)
    (hperP : perimeter volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ↑ΩPlus < ⊤)
    (hperM : perimeter volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ↑ΩMinus < ⊤)
    {d₀ : ℝ} {ΓD : Set (EuclideanSpace ℝ (Fin d))} {c₀ c : W1p volume Ω 2}
    (hweak : IsSteadyWeakSolution hd hΩ d₀ ↑ΩPlus ΓD c₀ c)
    {gPlus gMinus : EuclideanSpace ℝ (Fin d) →
      ℝ} (hgP : ContDiff ℝ 2 gPlus) (hgM : ContDiff ℝ 2 gMinus)
    (hvalP : W1p.value c =ᵐ[volume.restrict (ΩPlus : Set (EuclideanSpace ℝ (Fin d)))] gPlus)
    (hgradP : W1p.gradient c =ᵐ[volume.restrict (ΩPlus : Set (EuclideanSpace ℝ (Fin d)))] ∇ gPlus)
    (hgradM : W1p.gradient c =ᵐ[volume.restrict (ΩMinus : Set (EuclideanSpace ℝ (Fin d)))] ∇ gMinus)
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ reducedBoundary volume Ω (ΩPlus : Set (EuclideanSpace ℝ (Fin d))))
    (hcont : ContinuousWithinAt
      (fun y ↦ interfaceFluxJump d₀ gPlus gMinus
        (outerNormal volume Ω (ΩPlus : Set (EuclideanSpace ℝ (Fin d))) y) y)
      (reducedBoundary volume Ω (ΩPlus : Set (EuclideanSpace ℝ (Fin d)))) x) :
    interfaceFluxJump d₀ gPlus gMinus
      (outerNormal volume Ω (ΩPlus : Set (EuclideanSpace ℝ (Fin d))) x) x = 0 := by
  let E := EuclideanSpace ℝ (Fin d)
  let νP := variationMeasure volume Ω ((ΩPlus : Set E).indicator 1)
  have hae := interfaceFluxJump_ae_eq_zero_of_isSteadyWeakSolution hd hΩ hsubP hsubM hdisj hnull
    hperP hperM hweak hgP hgM hvalP hgradP hgradM
  by_contra hne
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.mp
    (hcont.preimage_mem_nhdsWithin (isOpen_compl_singleton.mem_nhds hne))
  have hpos : νP (((↑) : Ω → E) ⁻¹' ball x r) ≠ 0 := by
    intro h0
    have hcb : closedBall x (r / 2) ⊆ ball x r := closedBall_subset_ball (half_lt_self hr)
    exact variationMeasure_preimage_closedBall_ne_zero hx (half_pos hr)
      (measure_mono_null (preimage_mono hcb) h0)
  have hsub_ae : ∀ᵐ y : Ω ∂νP.restrict (((↑) : Ω → E) ⁻¹' ball x r), False := by
    filter_upwards [ae_restrict_mem (measurableSet_ball.preimage continuous_subtype_val.measurable),
      ae_restrict_of_ae (ae_mem_reducedBoundary (μ := volume) (Ω := Ω) (s := (ΩPlus : Set E))),
      ae_restrict_of_ae hae] with y hyb hyrb hy0
    exact absurd hy0 (hball ⟨hyb, hyrb⟩)
  exact hpos (by simpa [ae_restrict_eq_bot] using hsub_ae)

/-- Converse step 4 (variational Neumann boundary condition): for any test function `ψ`
vanishing on the Dirichlet part `frontier Ω ∩ ΓD`, a weak solution with `ContDiff ℝ 2`
subdomain representatives satisfies the boundary Neumann variational equation on `ΓN`. -/
theorem neumann_variational_of_isSteadyWeakSolution
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hsubP : ΩPlus ≤ Ω) (hsubM : ΩMinus ≤ Ω)
    (hdisj : Disjoint (ΩPlus : Set (EuclideanSpace ℝ (Fin d))) ΩMinus)
    (hnull : volume ((Ω : Set (EuclideanSpace ℝ (Fin d))) \ (↑ΩPlus ∪ ↑ΩMinus)) = 0)
    (hperP : perimeter volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ↑ΩPlus < ⊤)
    (hperM : perimeter volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ↑ΩMinus < ⊤)
    {d₀ : ℝ} {ΓD : Set (EuclideanSpace ℝ (Fin d))} {c₀ c : W1p volume Ω 2}
    (hweak : IsSteadyWeakSolution hd hΩ d₀ ↑ΩPlus ΓD c₀ c)
    {gPlus gMinus : EuclideanSpace ℝ (Fin d) →
      ℝ} (hgP : ContDiff ℝ 2 gPlus) (hgM : ContDiff ℝ 2 gMinus)
    (hvalP : W1p.value c =ᵐ[volume.restrict (ΩPlus : Set (EuclideanSpace ℝ (Fin d)))] gPlus)
    (hgradP : W1p.gradient c =ᵐ[volume.restrict (ΩPlus : Set (EuclideanSpace ℝ (Fin d)))] ∇ gPlus)
    (hgradM : W1p.gradient c =ᵐ[volume.restrict (ΩMinus : Set (EuclideanSpace ℝ (Fin d)))] ∇ gMinus)
    {ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)}
    (hsupp : ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))) ∩ ΓD, ψ x = 0) :
    let E := EuclideanSpace ℝ (Fin d)
    let Sin : Set (⊤ : Opens E) := ((↑) : (⊤ : Opens E) → E) ⁻¹' (Ω : Set E)
    (∫ y in Sinᶜ, ψ y * ⟪∇ gPlus y, outerNormal volume ⊤ (ΩPlus : Set E) y⟫_ℝ
        ∂variationMeasure volume ⊤ ((ΩPlus : Set E).indicator 1)) +
      (∫ y in Sinᶜ, ψ y * (d₀ * ⟪∇ gMinus y, outerNormal volume ⊤ (ΩMinus : Set E) y⟫_ℝ)
        ∂variationMeasure volume ⊤ ((ΩMinus : Set E).indicator 1)) = 0 := by
  let E := EuclideanSpace ℝ (Fin d)
  have hbd := variational_boundary_identity hd hΩ hsubP hsubM hdisj hnull hperP hperM hweak
    hgP hgM hvalP hgradP hgradM hsupp
  dsimp only at hbd
  have hflux_ae := interfaceFluxJump_ae_eq_zero_of_isSteadyWeakSolution hd hΩ hsubP hsubM hdisj
    hnull hperP hperM hweak hgP hgM hvalP hgradP hgradM
  have hF0 : (∫ y : Ω, ψ (inclusion (SetLike.coe_subset_coe.2 (le_top : Ω ≤ ⊤)) y) *
      interfaceFluxJump d₀ gPlus gMinus (outerNormal volume Ω (ΩPlus : Set E) y) y
      ∂variationMeasure volume Ω ((ΩPlus : Set E).indicator 1)) = 0 :=
    integral_eq_zero_of_ae (hflux_ae.mono fun y hy ↦ by dsimp only; rw [hy, mul_zero]; rfl)
  linarith [hbd, hF0]

private theorem boundary_normal_eq_zero_of_test
    {S : Set (EuclideanSpace ℝ (Fin d))}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hUo : IsOpen U)
    (hU_sub : ∀ y ∈ U, y ∉ frontier S ∩ (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiff ℝ 2 g)
    (hint : ∀ ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ), tsupport ψ ⊆ U →
      ∫ y in (((↑) : (⊤ : Opens (EuclideanSpace ℝ (Fin d))) → EuclideanSpace ℝ (Fin d)) ⁻¹'
          (Ω : Set (EuclideanSpace ℝ (Fin d))))ᶜ,
        ψ y * ⟪∇ g y, outerNormal volume ⊤ S y⟫_ℝ ∂variationMeasure volume ⊤ (S.indicator 1) = 0)
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ reducedBoundary volume ⊤ S)
    (hxU : x ∈ U)
    (hcont : ContinuousWithinAt (fun y ↦ ⟪∇ g y, outerNormal volume ⊤ S y⟫_ℝ)
      (reducedBoundary volume ⊤ S) x) :
    ⟪∇ g x, outerNormal volume ⊤ S x⟫_ℝ = 0 := by
  let E := EuclideanSpace ℝ (Fin d)
  let μS := variationMeasure volume (⊤ : Opens E) (S.indicator 1)
  let Sin : Set (⊤ : Opens E) := ((↑) : (⊤ : Opens E) → E) ⁻¹' (Ω : Set E)
  let f : E → ℝ := fun y ↦ ⟪∇ g y, outerNormal volume ⊤ S y⟫_ℝ
  by_contra hne
  obtain ⟨r₁, hr₁, hr₁U⟩ := Metric.isOpen_iff.mp hUo x hxU
  have hpos_fx : 0 < f x * f x := mul_self_pos.mpr hne
  obtain ⟨r₂, hr₂, hr₂_pos⟩ := Metric.mem_nhdsWithin_iff.mp
    ((hcont.const_mul (f x)).preimage_mem_nhdsWithin (Ioi_mem_nhds hpos_fx))
  let r : ℝ := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  let b : ContDiffBump x := ⟨r / 4, r / 2, by positivity, by linarith⟩
  let ψ : 𝓓((⊤ : Opens E), ℝ) := ⟨b, b.contDiff, b.hasCompactSupport, subset_univ _⟩
  have hψ_sub : tsupport (ψ : E → ℝ) ⊆ U := fun y hy ↦ hr₁U (mem_ball_iff_norm.mpr (by
    have := mem_closedBall_iff_norm.mp (b.tsupport_eq ▸ hy)
    dsimp only [b] at this
    linarith [min_le_left r₁ r₂]))
  have hint_prod : Integrable (fun y : (⊤ : Opens E) ↦ ψ y * (f x * f y)) μS :=
    ((integrable_inner_polarDensity (μ := volume) (Ω := ⊤) (u := S.indicator 1)
      (ψ.continuous.smul (hg.continuous_gradient two_ne_zero)) ψ.hasCompactSupport.smul_right
      (subset_univ _)).neg.const_mul (f x)).congr (ae_outerNormal_eq.mono fun y hy ↦ by
      dsimp only [f]
      rw [hy, inner_neg_right, Pi.neg_apply, mul_neg]
      change -(⟪∇ g x, outerNormal volume ⊤ S x⟫_ℝ *
        ⟪(ψ y : ℝ) • ∇ g y, polarDensity volume ⊤ (S.indicator 1) y⟫_ℝ) = _
      rw [real_inner_smul_left]; ring)
  have hSin_m : MeasurableSet Sin :=
    Ω.isOpen.measurableSet.preimage continuous_subtype_val.measurable
  have hzero_on_Sin : ∀ᵐ y : (⊤ : Opens E) ∂μS, y ∈ Sin → ψ y * (f x * f y) = 0 := by
    filter_upwards [ae_mem_reducedBoundary (μ := volume) (Ω := ⊤) (s := S)] with y hyrb hyΩ
    have hyfr : (y : E) ∈ frontier S := reducedBoundary_subset_frontier hyrb
    have hnot_ball : (y : E) ∉ ball x (r / 2) := fun hyb ↦ hU_sub y (hr₁U (mem_ball_iff_norm.mpr
      (by have := mem_ball_iff_norm.mp hyb; linarith [min_le_left r₁ r₂]))) ⟨hyfr, hyΩ⟩
    have hb0 : b y = 0 := b.zero_of_le_dist (not_lt.mp (mem_ball.not.mp hnot_ball))
    change (b y : ℝ) * _ = 0
    rw [hb0, zero_mul]
  have hint_all0 : (∫ y : (⊤ : Opens E), ψ y * (f x * f y) ∂μS) = 0 := by
    rw [← integral_add_compl hSin_m hint_prod]
    have h1 : (∫ y in Sin, ψ y * (f x * f y) ∂μS) = 0 :=
      integral_eq_zero_of_ae ((ae_restrict_iff' hSin_m).mpr hzero_on_Sin)
    have h2 : (∫ y in Sinᶜ, ψ y * (f x * f y) ∂μS) = 0 := by
      have hcongr : (fun y : (⊤ : Opens E) ↦ ψ y * (f x * f y)) =
          fun y : (⊤ : Opens E) ↦ f x * (ψ y * f y) := by ext y; ring
      rw [hcongr, integral_const_mul, hint ψ hψ_sub, mul_zero]
    rw [h1, h2, add_zero]
  have hnonneg : ∀ᵐ y : (⊤ : Opens E) ∂μS, 0 ≤ ψ y * (f x * f y) := by
    filter_upwards [ae_mem_reducedBoundary (μ := volume) (Ω := ⊤) (s := S)] with y hyrb
    by_cases hyb : (y : E) ∈ ball x r₂
    · exact mul_nonneg b.nonneg (hr₂_pos ⟨hyb, hyrb⟩).le
    · have hnot_mem : (y : E) ∉ ball x (r / 2) := fun hb2 ↦ hyb
        (ball_subset_ball (by linarith [min_le_right r₁ r₂]) hb2)
      have hb0 : b y = 0 := b.zero_of_le_dist (not_lt.mp (mem_ball.not.mp hnot_mem))
      change 0 ≤ (b y : ℝ) * _
      rw [hb0, zero_mul]
  let K : Set (⊤ : Opens E) := Subtype.val ⁻¹' closedBall x (r / 4)
  have hpos_int : 0 < ∫ y in K, ψ y * (f x * f y) ∂μS := by
    let ν := μS.restrict K
    have hne_K : μS K ≠ 0 :=
      variationMeasure_preimage_closedBall_ne_zero hx (div_pos hr (by norm_num))
    have hpos_ae : ∀ᵐ y : (⊤ : Opens E) ∂ν, 0 < ψ y * (f x * f y) := by
      filter_upwards [ae_restrict_mem (isClosed_closedBall.measurableSet.preimage
        continuous_subtype_val.measurable),
        ae_restrict_of_ae (ae_mem_reducedBoundary (μ := volume) (Ω := ⊤) (s := S))]
        with y hyK hyrb
      rw [show ψ y = 1 from b.one_of_mem_closedBall hyK, one_mul]
      exact hr₂_pos ⟨mem_ball_iff_norm.mpr (by
        have := mem_closedBall_iff_norm.mp hyK; linarith [min_le_right r₁ r₂]), hyrb⟩
    by_contra hle; push Not at hle
    have h0 : ∫ y in K, ψ y * (f x * f y) ∂μS = 0 :=
      le_antisymm hle (integral_nonneg_of_ae (hpos_ae.mono fun _ h ↦ h.le))
    have hae0 : (fun y : (⊤ : Opens E) ↦ ψ y * (f x * f y)) =ᵐ[ν] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (hpos_ae.mono fun _ h ↦ h.le)
        hint_prod.restrict).mp h0
    have hfalse : ∀ᵐ y : (⊤ : Opens E) ∂ν, False :=
      (hpos_ae.and hae0).mono fun y ⟨hp, hz⟩ ↦ absurd hz hp.ne'
    exact hne_K (by simpa [ν, ae_restrict_eq_bot] using hfalse)
  have hle : (∫ y in K, ψ y * (f x * f y) ∂μS) ≤ ∫ y : (⊤ : Opens E), ψ y * (f x * f y) ∂μS :=
    setIntegral_le_integral hint_prod hnonneg
  linarith

/-- Converse `(ii) → (iii)` (Theorem `\ref{t:3Dminimizer}`): a weak solution with smooth
`ContDiff ℝ 2` subdomain representatives `gPlus, gMinus` whose reduced-boundary normal derivatives
are continuous along the smooth interface and Neumann boundary pieces is a classical elliptic
interface solution. -/
theorem isClassicalInterfaceSolution_of_isSteadyWeakSolution
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hsubP : ΩPlus ≤ Ω) (hsubM : ΩMinus ≤ Ω)
    (hdisj : Disjoint (ΩPlus : Set (EuclideanSpace ℝ (Fin d))) ΩMinus)
    (hnull : volume ((Ω : Set (EuclideanSpace ℝ (Fin d))) \ (↑ΩPlus ∪ ↑ΩMinus)) = 0)
    (hperP : perimeter volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ↑ΩPlus < ⊤)
    (hperM : perimeter volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ↑ΩMinus < ⊤)
    {d₀ : ℝ} {ΓD : Set (EuclideanSpace ℝ (Fin d))} {c₀ c : W1p volume Ω 2}
    (hweak : IsSteadyWeakSolution hd hΩ d₀ ↑ΩPlus ΓD c₀ c)
    {gPlus gMinus : EuclideanSpace ℝ (Fin d) →
      ℝ} (hgP : ContDiff ℝ 2 gPlus) (hgM : ContDiff ℝ 2 gMinus)
    (hvalP : W1p.value c =ᵐ[volume.restrict (ΩPlus : Set (EuclideanSpace ℝ (Fin d)))] gPlus)
    (hgradP : W1p.gradient c =ᵐ[volume.restrict (ΩPlus : Set (EuclideanSpace ℝ (Fin d)))] ∇ gPlus)
    (hvalM : W1p.value c =ᵐ[volume.restrict (ΩMinus : Set (EuclideanSpace ℝ (Fin d)))] gMinus)
    (hgradM : W1p.gradient c =ᵐ[volume.restrict (ΩMinus : Set (EuclideanSpace ℝ (Fin d)))] ∇ gMinus)
    (hcontFlux : ∀ x ∈ reducedBoundary volume Ω (ΩPlus : Set (EuclideanSpace ℝ (Fin d))),
      ContinuousWithinAt
        (fun y ↦ interfaceFluxJump d₀ gPlus gMinus
          (outerNormal volume Ω (ΩPlus : Set (EuclideanSpace ℝ (Fin d))) y) y)
        (reducedBoundary volume Ω (ΩPlus : Set (EuclideanSpace ℝ (Fin d)))) x)
    (hsepP : reducedBoundary volume ⊤ (ΩPlus : Set (EuclideanSpace ℝ (Fin d))) ∩
        (frontier (Ω : Set (EuclideanSpace ℝ (Fin d))) \ ΓD) ⊆
      (closure (frontier (ΩPlus : Set (EuclideanSpace ℝ (Fin d))) ∩ (Ω : Set _)) ∪
        closure (ΩMinus : Set (EuclideanSpace ℝ (Fin d))) ∪ closure ΓD)ᶜ)
    (hsepM : reducedBoundary volume ⊤ (ΩMinus : Set (EuclideanSpace ℝ (Fin d))) ∩
        (frontier (Ω : Set (EuclideanSpace ℝ (Fin d))) \ ΓD) ⊆
      (closure (frontier (ΩMinus : Set (EuclideanSpace ℝ (Fin d))) ∩ (Ω : Set _)) ∪
        closure (ΩPlus : Set (EuclideanSpace ℝ (Fin d))) ∪ closure ΓD)ᶜ)
    (hcontNP : ∀ x ∈ reducedBoundary volume ⊤ (ΩPlus : Set (EuclideanSpace ℝ (Fin d))) ∩
        (frontier (Ω : Set (EuclideanSpace ℝ (Fin d))) \ ΓD),
      ContinuousWithinAt
        (fun y ↦ ⟪∇ gPlus y, outerNormal volume ⊤ (ΩPlus : Set (EuclideanSpace ℝ (Fin d))) y⟫_ℝ)
        (reducedBoundary volume ⊤ (ΩPlus : Set (EuclideanSpace ℝ (Fin d)))) x)
    (hcontNM : ∀ x ∈ reducedBoundary volume ⊤ (ΩMinus : Set (EuclideanSpace ℝ (Fin d))) ∩
        (frontier (Ω : Set (EuclideanSpace ℝ (Fin d))) \ ΓD),
      ContinuousWithinAt
        (fun y ↦ ⟪∇ gMinus y, outerNormal volume ⊤ (ΩMinus : Set (EuclideanSpace ℝ (Fin d))) y⟫_ℝ)
        (reducedBoundary volume ⊤ (ΩMinus : Set (EuclideanSpace ℝ (Fin d)))) x) :
    IsClassicalInterfaceSolution hd ΩPlus ΩMinus hΩ d₀ ΓD c₀ c gPlus gMinus := by
  let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨hc_adm, _⟩ := (isSteadyWeakSolution_iff hd hΩ d₀ ↑ΩPlus ΓD c₀ c).mp hweak
  rw [isClassicalInterfaceSolution_iff]
  refine ⟨hc_adm, hgP, hgM, hvalP, hgradP, hvalM, hgradM,
    laplacian_sub_monodRate_eq_zero_of_isSteadyWeakSolution hd hΩ hsubP hsubM hdisj hnull
      hperP hperM hweak hgP hgM hvalP hgradP hgradM,
    mul_laplacian_eq_zero_of_isSteadyWeakSolution hd hΩ hsubP hsubM hdisj hnull
      hperP hperM hweak hgP hgM hvalP hgradP hgradM,
    fun x hx ↦ interfaceFluxJump_eq_zero_of_continuousWithinAt hd hΩ hsubP hsubM hdisj hnull
      hperP hperM hweak hgP hgM hvalP hgradP hgradM hx (hcontFlux x hx),
    fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · let UP : Set E :=
      (closure (frontier (ΩPlus : Set E) ∩ (Ω : Set E)) ∪ closure (ΩMinus : Set E) ∪ closure ΓD)ᶜ
    have hUPo : IsOpen UP :=
      ((isClosed_closure.union isClosed_closure).union isClosed_closure).isOpen_compl
    refine boundary_normal_eq_zero_of_test (Ω := Ω) hUPo
      (fun y hy hmem ↦ hy (Or.inl (Or.inl (subset_closure hmem)))) hgP
      (fun ψ hψ_sub ↦ ?_) hx.1 (hsepP hx) (hcontNP x hx)
    have hbd := neumann_variational_of_isSteadyWeakSolution hd hΩ hsubP hsubM hdisj hnull hperP
      hperM hweak hgP hgM hvalP hgradP hgradM (ψ := ψ) fun z hz ↦ image_eq_zero_of_notMem_tsupport
        fun hts ↦ hψ_sub hts (Or.inr (subset_closure hz.2))
    dsimp only at hbd
    have hM0 : (∫ y in (((↑) : (⊤ : Opens E) → E) ⁻¹' (Ω : Set E))ᶜ,
        ψ y * (d₀ * ⟪∇ gMinus y, outerNormal volume ⊤ (ΩMinus : Set E) y⟫_ℝ)
        ∂variationMeasure volume ⊤ ((ΩMinus : Set E).indicator 1)) = 0 :=
      integral_eq_zero_of_ae ((ae_restrict_of_ae (ae_mem_reducedBoundary (μ := volume)
        (Ω := ⊤) (s := (ΩMinus : Set E)))).mono fun y hyrb ↦ by
        dsimp only
        rw [image_eq_zero_of_notMem_tsupport fun hts ↦ hψ_sub hts
          (Or.inl (Or.inr (frontier_subset_closure (reducedBoundary_subset_frontier hyrb)))),
          zero_mul]; rfl)
    linarith [hbd, hM0]
  · rcases eq_or_ne d₀ 0 with rfl | hd₀_ne
    · simp
    · let UM : Set E :=
        (closure (frontier (ΩMinus : Set E) ∩ (Ω : Set E)) ∪ closure (ΩPlus : Set E) ∪
          closure ΓD)ᶜ
      have hUMo : IsOpen UM :=
        ((isClosed_closure.union isClosed_closure).union isClosed_closure).isOpen_compl
      have h0 := boundary_normal_eq_zero_of_test (Ω := Ω) hUMo
        (fun y hy hmem ↦ hy (Or.inl (Or.inl (subset_closure hmem)))) hgM
        (fun ψ hψ_sub ↦ ?_) hx.1 (hsepM hx) (hcontNM x hx)
      · rw [h0, mul_zero]
      · have hbd := neumann_variational_of_isSteadyWeakSolution hd hΩ hsubP hsubM hdisj hnull hperP
          hperM hweak hgP hgM hvalP hgradP hgradM (ψ := ψ) fun z hz ↦
            image_eq_zero_of_notMem_tsupport fun hts ↦ hψ_sub hts (Or.inr (subset_closure hz.2))
        dsimp only at hbd
        have hP0 : (∫ y in (((↑) : (⊤ : Opens E) → E) ⁻¹' (Ω : Set E))ᶜ,
            ψ y * ⟪∇ gPlus y, outerNormal volume ⊤ (ΩPlus : Set E) y⟫_ℝ
            ∂variationMeasure volume ⊤ ((ΩPlus : Set E).indicator 1)) = 0 :=
          integral_eq_zero_of_ae ((ae_restrict_of_ae (ae_mem_reducedBoundary (μ := volume)
            (Ω := ⊤) (s := (ΩPlus : Set E)))).mono fun y hyrb ↦ by
            dsimp only
            rw [image_eq_zero_of_notMem_tsupport fun hts ↦ hψ_sub hts
              (Or.inl (Or.inr (frontier_subset_closure (reducedBoundary_subset_frontier hyrb)))),
              zero_mul]; rfl)
        have hM_mul : (∫ y in (((↑) : (⊤ : Opens E) → E) ⁻¹' (Ω : Set E))ᶜ,
            ψ y * (d₀ * ⟪∇ gMinus y, outerNormal volume ⊤ (ΩMinus : Set E) y⟫_ℝ)
            ∂variationMeasure volume ⊤ ((ΩMinus : Set E).indicator 1)) = 0 := by
          linarith [hbd, hP0]
        have hcongr : (fun y : (⊤ : Opens E) ↦
              ψ y * (d₀ * ⟪∇ gMinus y, outerNormal volume ⊤ (ΩMinus : Set E) y⟫_ℝ)) =
            fun y : (⊤ : Opens E) ↦
              d₀ * (ψ y * ⟪∇ gMinus y, outerNormal volume ⊤ (ΩMinus : Set E) y⟫_ℝ) := by
          ext y; ring
        rw [hcongr, integral_const_mul] at hM_mul
        exact (mul_eq_zero.mp hM_mul).resolve_left hd₀_ne

/-- Complete 3-way equivalence `(i) ↔ (ii) ↔ (iii)` for Theorem `\ref{t:3Dminimizer}` when `c`
admits smooth `ContDiff ℝ 2` subdomain representatives `gPlus, gMinus` on `ΩPlus, ΩMinus`. -/
theorem isClassicalInterfaceSolution_iff_of_contDiff
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hsubP : ΩPlus ≤ Ω) (hsubM : ΩMinus ≤ Ω)
    (hdisj : Disjoint (ΩPlus : Set (EuclideanSpace ℝ (Fin d))) ΩMinus)
    (hnull : volume ((Ω : Set (EuclideanSpace ℝ (Fin d))) \ (↑ΩPlus ∪ ↑ΩMinus)) = 0)
    (hperP : perimeter volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ↑ΩPlus < ⊤)
    (hperM : perimeter volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ↑ΩMinus < ⊤)
    {d₀ : ℝ} (hd₀ : 0 ≤ d₀) {ΓD : Set (EuclideanSpace ℝ (Fin d))} (hΓD : MeasurableSet ΓD)
    {c₀ c : W1p volume Ω 2}
    {gPlus gMinus : EuclideanSpace ℝ (Fin d) →
      ℝ} (hgP : ContDiff ℝ 2 gPlus) (hgM : ContDiff ℝ 2 gMinus)
    (hvalP : W1p.value c =ᵐ[volume.restrict (ΩPlus : Set (EuclideanSpace ℝ (Fin d)))] gPlus)
    (hgradP : W1p.gradient c =ᵐ[volume.restrict (ΩPlus : Set (EuclideanSpace ℝ (Fin d)))] ∇ gPlus)
    (hvalM : W1p.value c =ᵐ[volume.restrict (ΩMinus : Set (EuclideanSpace ℝ (Fin d)))] gMinus)
    (hgradM : W1p.gradient c =ᵐ[volume.restrict (ΩMinus : Set (EuclideanSpace ℝ (Fin d)))] ∇ gMinus)
    (hcontFlux : ∀ x ∈ reducedBoundary volume Ω (ΩPlus : Set (EuclideanSpace ℝ (Fin d))),
      ContinuousWithinAt
        (fun y ↦ interfaceFluxJump d₀ gPlus gMinus
          (outerNormal volume Ω (ΩPlus : Set (EuclideanSpace ℝ (Fin d))) y) y)
        (reducedBoundary volume Ω (ΩPlus : Set (EuclideanSpace ℝ (Fin d)))) x)
    (hsepP : reducedBoundary volume ⊤ (ΩPlus : Set (EuclideanSpace ℝ (Fin d))) ∩
        (frontier (Ω : Set (EuclideanSpace ℝ (Fin d))) \ ΓD) ⊆
      (closure (frontier (ΩPlus : Set (EuclideanSpace ℝ (Fin d))) ∩ (Ω : Set _)) ∪
        closure (ΩMinus : Set (EuclideanSpace ℝ (Fin d))) ∪ closure ΓD)ᶜ)
    (hsepM : reducedBoundary volume ⊤ (ΩMinus : Set (EuclideanSpace ℝ (Fin d))) ∩
        (frontier (Ω : Set (EuclideanSpace ℝ (Fin d))) \ ΓD) ⊆
      (closure (frontier (ΩMinus : Set (EuclideanSpace ℝ (Fin d))) ∩ (Ω : Set _)) ∪
        closure (ΩPlus : Set (EuclideanSpace ℝ (Fin d))) ∪ closure ΓD)ᶜ)
    (hcontNP : ∀ x ∈ reducedBoundary volume ⊤ (ΩPlus : Set (EuclideanSpace ℝ (Fin d))) ∩
        (frontier (Ω : Set (EuclideanSpace ℝ (Fin d))) \ ΓD),
      ContinuousWithinAt
        (fun y ↦ ⟪∇ gPlus y, outerNormal volume ⊤ (ΩPlus : Set (EuclideanSpace ℝ (Fin d))) y⟫_ℝ)
        (reducedBoundary volume ⊤ (ΩPlus : Set (EuclideanSpace ℝ (Fin d)))) x)
    (hcontNM : ∀ x ∈ reducedBoundary volume ⊤ (ΩMinus : Set (EuclideanSpace ℝ (Fin d))) ∩
        (frontier (Ω : Set (EuclideanSpace ℝ (Fin d))) \ ΓD),
      ContinuousWithinAt
        (fun y ↦ ⟪∇ gMinus y, outerNormal volume ⊤ (ΩMinus : Set (EuclideanSpace ℝ (Fin d))) y⟫_ℝ)
        (reducedBoundary volume ⊤ (ΩMinus : Set (EuclideanSpace ℝ (Fin d)))) x) :
    (IsSteadyMinimizer hd hΩ d₀ ↑ΩPlus ΓD c₀ c ↔
        IsSteadyWeakSolution hd hΩ d₀ ↑ΩPlus ΓD c₀ c) ∧
      (IsSteadyWeakSolution hd hΩ d₀ ↑ΩPlus ΓD c₀ c ↔
        IsClassicalInterfaceSolution hd ΩPlus ΩMinus hΩ d₀ ΓD c₀ c gPlus gMinus) :=
  ⟨isSteadyMinimizer_iff_isSteadyWeakSolution hd hΩ hd₀ ΩPlus.isOpen.measurableSet c₀ c,
   ⟨fun hw ↦ isClassicalInterfaceSolution_of_isSteadyWeakSolution hd hΩ hsubP hsubM hdisj hnull
      hperP hperM hw hgP hgM hvalP hgradP hvalM hgradM hcontFlux hsepP hsepM hcontNP hcontNM,
    isSteadyWeakSolution_of_isClassicalInterfaceSolution hd hΩ hsubP hsubM hdisj hnull
      hperP hperM hd₀ hΓD⟩⟩

end ConverseInterface

/-! ### Exact verbatim lower flux bound for Section 3.3 -/

/-- Exact verbatim lower bound `|q| - √ξ(q) ≤ z_*` from Section 3.3 of `arXiv:2608.22640v1`
(`|q| - √ξ(q) ≤ z_* ≤ 2(|q| - √ξ(q))`), deduced directly from
`verticalMonodHeight_flux_bounds` since `monodRate (c(0)) < 1`. -/
theorem verticalMonodHeight_ge_abs_flux_sub_sqrt {a d₀ c₀ h : ℝ}
    (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀) (hh : 0 < h)
    (hch : verticalSteadySol a d₀ c₀ h h ≤ 1) (hc0 : 1 ≤ verticalSteadySol a d₀ c₀ h 0) :
    let q := derivWithin (verticalSteadySol a d₀ c₀ h) (Icc 0 h) 0
    let ξ := verticalFluxXi a d₀ c₀ q
    |q| - Real.sqrt ξ ≤ verticalMonodHeight a d₀ c₀ h := by
  intro q ξ
  obtain ⟨hlow, hhigh⟩ := verticalMonodHeight_flux_bounds ha hd₀ hc₀ hh hch hc0
  have hq_nonpos : q ≤ 0 := derivWithin_verticalSteadySol_nonpos ha hd₀ hc₀ hh ⟨le_rfl, hh.le⟩
  have habs_q : |q| = -q := abs_of_nonpos hq_nonpos
  have hc0_eq : c₀ + q / (d₀ / a) = verticalSteadySol a d₀ c₀ h 0 := by
    dsimp only [q]
    rw [derivWithin_verticalSteadySol_colony_zero ha hd₀ hc₀ hh,
      mul_div_cancel_left₀ _ (div_pos hd₀ ha).ne']
    ring
  have hrate_pos : 0 < monodRate (c₀ + q / (d₀ / a)) := by
    rw [hc0_eq]; exact monodRate_pos (by linarith)
  have hrate_lt_one : monodRate (c₀ + q / (d₀ / a)) < 1 := by
    rw [hc0_eq]; exact monodRate_lt_one (by linarith)
  have hnum_nonneg : 0 ≤ -q - Real.sqrt ξ := by
    have hz_nn : 0 ≤ verticalMonodHeight a d₀ c₀ h :=
      (verticalMonodHeight_mem_Icc ha hd₀ hc₀ hh hch hc0).1
    nlinarith [hhigh]
  calc |q| - Real.sqrt ξ
      = (-q - Real.sqrt ξ) / 1 := by rw [habs_q, div_one]
    _ ≤ (-q - Real.sqrt ξ) / monodRate (c₀ + q / (d₀ / a)) :=
        div_le_div_of_nonneg_left hnum_nonneg hrate_pos hrate_lt_one.le
    _ ≤ verticalMonodHeight a d₀ c₀ h := hlow

/-! ### Discrepancy and sharp flux ordering for Proposition `\ref{p:depletion}` -/

/-- Universal refutation of the reversed inequality `q_h < q₀` stated in Proposition
`\ref{p:depletion}` (`li2026bacterial.tex:2465`, `$-\kappa c_0 \le q_h < q_0 < 0$`): under all
standing hypotheses `0 < a, d₀, c₀, h` and `c(h) ≤ 1 ≤ c(0)`, the unique zero
`q_h = verticalFluxZero a d₀ c₀` of `verticalFluxXi a d₀ c₀` satisfies `q₀ < q_h`, where
`q₀ = (d₀ / a) * (1 - c₀)` (`\kappa = d₀ / a`), and the sharp order is
`-(d₀ / a) * c₀ < q₀ < q_h < 0` (matching the proof's `$q_h \in (q_0, 0)$` at line 2591). -/
theorem not_verticalFluxZero_lt_flux0 {a d₀ c₀ h : ℝ}
    (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀) (hh : 0 < h)
    (hch : verticalSteadySol a d₀ c₀ h h ≤ 1) (hc0 : 1 ≤ verticalSteadySol a d₀ c₀ h 0) :
    ¬ (verticalFluxZero a d₀ c₀ < (d₀ / a) * (1 - c₀)) ∧
      -(d₀ / a) * c₀ < (d₀ / a) * (1 - c₀) ∧
      (d₀ / a) * (1 - c₀) < verticalFluxZero a d₀ c₀ ∧
      verticalFluxZero a d₀ c₀ < 0 := by
  obtain ⟨h1, h2, h3, _⟩ := verticalFlux_bounds ha hd₀ hc₀ hh hch hc0
  exact ⟨not_lt.mpr h2.le, h1, h2, h3⟩

/-- Concrete non-vacuous counterexample to the reversed inequality `q_h < q₀` in Proposition
`\ref{p:depletion}` (`li2026bacterial.tex:2465`, `$-\kappa c_0 \le q_h < q_0 < 0$`): exhibits
positive `a d₀ c₀ h` satisfying `c(h) ≤ 1 ≤ c(0)` with `¬ (q_h < q₀)` and `q₀ < q_h`,
confirming the proof's `$q_h \in (q_0, 0)$` (`li2026bacterial.tex:2591`). -/
theorem exists_verticalFluxZero_gt_flux0 :
    ∃ a d₀ c₀ h : ℝ, 0 < a ∧ 0 < d₀ ∧ 0 < c₀ ∧ 0 < h ∧
      verticalSteadySol a d₀ c₀ h h ≤ 1 ∧ 1 ≤ verticalSteadySol a d₀ c₀ h 0 ∧
      ¬ (verticalFluxZero a d₀ c₀ < (d₀ / a) * (1 - c₀)) ∧
      (d₀ / a) * (1 - c₀) < verticalFluxZero a d₀ c₀ := by
  obtain ⟨a, d₀, c₀, h, ha, hd₀, hc₀, hh, hch, hc0, _⟩ :=
    exists_verticalMonodHeight_ne_paper_rhs
  obtain ⟨_, h2, _, _⟩ := verticalFlux_bounds ha hd₀ hc₀ hh hch hc0
  exact ⟨a, d₀, c₀, h, ha, hd₀, hc₀, hh, hch, hc0, not_lt.mpr h2.le, h2⟩

end Papers.arxiv_2608_22640
