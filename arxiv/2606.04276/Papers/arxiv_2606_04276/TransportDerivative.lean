module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongseok Namkoong, "Local Sensitivity Under
   Transport Restrictions", arXiv:2606.04276, https://arxiv.org/abs/2606.04276. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Papers.arxiv_2606_04276.SensitivityCalculus

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Stratified Transport Derivative and Boundary-Flux Counterexample

This module formalizes Proposition 1 (`prop:transport-derivative`) of `arXiv:2606.04276` on
stratified probability spaces under standard Lean axioms:

1. **Stratified transport score and DQM differentiability**: `transportScoreLp` lies in
   `MeasureTheory.zeroMeanL2 P₀`, and `pushforwardLaw P₀ v` is differentiable in quadratic mean at
   `t = 0` (`hasDQMScoreAt_pushforwardLaw`, `hasModelDQMScoreAt_pushforwardLaw`).
2. **Integration by parts and pathwise chain rule**: `integral_mul_transportScore_eq` and
   `hasDerivAt_theta_pushforwardLaw` (plus uniform-fiber
   `hasDerivAt_theta_pushforwardLaw_constFiber`).
3. **Boundary-flux sharpness witness**: `exists_boundary_flux_counterexample` shows that dropping
   the boundary vanishing condition in `IsRegularVelocity` breaks the transport integration-by-parts
   identity on $U = (0, 1)$.
4. **Multi-stratum joint non-vacuity witness**: `twoStratumFiber` and
   `exists_two_stratum_transport_derivative_pos` jointly instantiate `IsStratifiedC1Density`,
   `IsRegularEIF`, `IsRegularVelocity`, `MeasureTheory.HasPathwiseDerivativeAt`, and
   `hasDerivAt_theta_pushforwardLaw` on a two-stratum space (`𝒜 = Bool`) with distinct continuous
   fiber dimensions (`1` and `2`) and strictly positive transport derivative.

## Main declarations

- `Papers.arxiv_2606_04276.IsStratifiedC1Density.stratumMeasure_eq`,
  `Papers.arxiv_2606_04276.IsStratifiedC1Density.integral_eq_sum_stratum`.
- `Papers.arxiv_2606_04276.memLp_transportScore`,
  `Papers.arxiv_2606_04276.transportScoreLp`,
  `Papers.arxiv_2606_04276.transportScoreLp_mem_zeroMeanL2`,
  `Papers.arxiv_2606_04276.hasDQMScoreAt_pushforwardLaw`,
  `Papers.arxiv_2606_04276.integral_mul_transportScore_eq`,
  `Papers.arxiv_2606_04276.hasDerivAt_theta_pushforwardLaw`,
  `Papers.arxiv_2606_04276.hasDerivAt_theta_pushforwardLaw_constFiber`,
  `Papers.arxiv_2606_04276.exists_boundary_flux_counterexample`,
  `Papers.arxiv_2606_04276.twoStratumFiber`,
  `Papers.arxiv_2606_04276.exists_two_stratum_transport_derivative_pos`.

## Source correspondence

Source: `sensitivity.tex`.

- `\label{ass:reg}`, `\label{eq:transport-derivative}`:
  `memLp_transportScore`, `transportScoreLp_mem_zeroMeanL2`, `hasDQMScoreAt_pushforwardLaw`,
  `integral_mul_transportScore_eq`, `hasDerivAt_theta_pushforwardLaw`,
  `hasDerivAt_theta_pushforwardLaw_constFiber`, `exists_boundary_flux_counterexample`,
  `twoStratumFiber`, `exists_two_stratum_transport_derivative_pos`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Gradient InnerProductSpace NNReal Topology

namespace Papers.arxiv_2606_04276

section TransportDerivative

variable {𝒜 : Type*} [Fintype 𝒜] {Z : 𝒜 → Type*}
  [∀ a, NormedAddCommGroup (Z a)] [∀ a, InnerProductSpace ℝ (Z a)]
  [∀ a, FiniteDimensional ℝ (Z a)] [∀ a, MeasurableSpace (Z a)] [∀ a, BorelSpace (Z a)]

private lemma measurableEmbedding_sigmaMk {𝒜 : Type*} {Z : 𝒜 → Type*}
    [∀ a, MeasurableSpace (Z a)] (a : 𝒜) :
    MeasurableEmbedding (Sigma.mk a : Z a → (a : 𝒜) × Z a) where
  injective _ _ h := eq_of_heq (Sigma.mk.inj h).2
  measurable _ hs := (MeasurableSpace.measurableSet_iInf.mp hs) a
  measurableSet_image' {s} hs := by
    classical
    refine MeasurableSpace.measurableSet_iInf.mpr fun b ↦ ?_
    by_cases hba : b = a
    · subst hba
      have hpre : Sigma.mk b ⁻¹' (Sigma.mk b '' s) = s :=
        Set.preimage_image_eq s fun _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2
      change MeasurableSet (Sigma.mk b ⁻¹' (Sigma.mk b '' s))
      rwa [hpre]
    · have hpre : Sigma.mk b ⁻¹' (Sigma.mk a '' s) = ∅ := by
        ext z
        simp only [mem_preimage, mem_image, mem_empty_iff_false, iff_false]
        rintro ⟨x, _, heq⟩
        exact hba (Sigma.mk.inj heq).1.symm
      change MeasurableSet (Sigma.mk b ⁻¹' (Sigma.mk a '' s))
      rw [hpre]
      exact MeasurableSet.empty

private lemma measurable_from_sigma {𝒜 : Type*} {Z : 𝒜 → Type*}
    [∀ a, MeasurableSpace (Z a)] {Y : Type*} [MeasurableSpace Y]
    {f : ((a : 𝒜) × Z a) → Y} (hf : ∀ a, Measurable fun z ↦ f ⟨a, z⟩) :
    Measurable f :=
  fun _ hs ↦ MeasurableSpace.measurableSet_iInf.mpr fun a ↦ hf a hs

private def stratifiedRefMeasure : Measure ((a : 𝒜) × Z a) :=
  ∑ a : 𝒜, (volume : Measure (Z a)).map (Sigma.mk a)

private lemma stratifiedRefMeasure_eq_sum :
    stratifiedRefMeasure (𝒜 := 𝒜) (Z := Z) =
      Measure.sum fun a : 𝒜 ↦ (volume : Measure (Z a)).map (Sigma.mk a) := by
  ext s hs
  have h1 : (∑ a : 𝒜, (volume : Measure (Z a)).map (Sigma.mk a)) =
      Measure.sum (fun a : (Finset.univ : Finset 𝒜) ↦
        (volume : Measure (Z a.1)).map (Sigma.mk a.1)) :=
    (Measure.sum_coe_finset (Finset.univ : Finset 𝒜)
      (fun a ↦ (volume : Measure (Z a)).map (Sigma.mk a))).symm
  rw [stratifiedRefMeasure, h1, Measure.sum_apply _ hs, tsum_fintype,
    Measure.sum_apply _ hs, tsum_fintype]
  exact Finset.sum_coe_sort Finset.univ
    (fun a : 𝒜 ↦ ((volume : Measure (Z a)).map (Sigma.mk a)) s)

private instance instSigmaFiniteStratifiedRefMeasure :
    SigmaFinite (stratifiedRefMeasure (𝒜 := 𝒜) (Z := Z)) := by
  refine ⟨⟨{
    set := fun n ↦ ⋃ a : 𝒜, Sigma.mk a '' spanningSets (volume : Measure (Z a)) n
    set_mem := fun _ ↦ trivial
    finite := fun n ↦ ?_
    spanning := ?_
  }⟩⟩
  · let S : Set ((a : 𝒜) × Z a) :=
      ⋃ a : 𝒜, Sigma.mk a '' spanningSets (volume : Measure (Z a)) n
    have hS : MeasurableSet S :=
      MeasurableSet.iUnion fun a ↦
        (measurableEmbedding_sigmaMk a).measurableSet_image' (measurableSet_spanningSets _ n)
    change stratifiedRefMeasure S < ⊤
    rw [stratifiedRefMeasure_eq_sum, Measure.sum_apply _ hS]
    simp only [tsum_fintype]
    refine ENNReal.sum_lt_top.mpr fun a _ ↦ ?_
    rw [Measure.map_apply (measurableEmbedding_sigmaMk a).measurable hS]
    have hpre : Sigma.mk a ⁻¹' S = spanningSets (volume : Measure (Z a)) n := by
      ext z
      simp only [S, mem_preimage, mem_iUnion, mem_image]
      refine ⟨?_, fun hz ↦ ⟨a, z, hz, rfl⟩⟩
      rintro ⟨b, w, hw, heq⟩
      have hba : b = a := (Sigma.mk.inj heq).1
      subst hba
      have hwz : w = z := eq_of_heq (Sigma.mk.inj heq).2
      rwa [← hwz]
    rw [hpre]
    exact measure_spanningSets_lt_top volume n
  · ext ⟨a, z⟩
    simp only [mem_iUnion, mem_image, mem_univ, iff_true]
    have hz : z ∈ ⋃ n, spanningSets (volume : Measure (Z a)) n := by
      rw [iUnion_spanningSets]
      exact mem_univ z
    obtain ⟨n, hn⟩ := mem_iUnion.mp hz
    exact ⟨n, a, z, hn, rfl⟩

private lemma withDensity_stratifiedRefMeasure_eq (f : ((a : 𝒜) × Z a) → ℝ≥0∞) :
    stratifiedRefMeasure.withDensity f =
      ∑ a : 𝒜, ((volume : Measure (Z a)).withDensity (fun z ↦ f ⟨a, z⟩)).map (Sigma.mk a) := by
  ext S hS
  rw [withDensity_apply _ hS, stratifiedRefMeasure_eq_sum, Measure.restrict_sum _ hS,
    lintegral_sum_measure, tsum_fintype]
  have h1 : (∑ a : 𝒜, ((volume : Measure (Z a)).withDensity (fun z ↦ f ⟨a, z⟩)).map (Sigma.mk a)) =
      Measure.sum (fun a : (Finset.univ : Finset 𝒜) ↦
        ((volume : Measure (Z a.1)).withDensity (fun z ↦ f ⟨a.1, z⟩)).map (Sigma.mk a.1)) :=
    (Measure.sum_coe_finset (Finset.univ : Finset 𝒜)
      (fun a ↦ ((volume : Measure (Z a)).withDensity (fun z ↦ f ⟨a, z⟩)).map (Sigma.mk a))).symm
  rw [h1, Measure.sum_apply _ hS, tsum_fintype,
    Finset.sum_coe_sort Finset.univ
      (fun a : 𝒜 ↦ (((volume : Measure (Z a)).withDensity
        (fun z ↦ f ⟨a, z⟩)).map (Sigma.mk a)) S)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Measure.map_apply (measurableEmbedding_sigmaMk a).measurable hS,
    withDensity_apply _ ((measurableEmbedding_sigmaMk a).measurable hS),
    ← lintegral_indicator hS, (measurableEmbedding_sigmaMk a).lintegral_map,
    ← lintegral_indicator ((measurableEmbedding_sigmaMk a).measurable hS)]
  refine lintegral_congr fun z ↦ ?_
  by_cases hz : ⟨a, z⟩ ∈ S <;> simp [hz]

private lemma integral_stratifiedRefMeasure {g : ((a : 𝒜) × Z a) → ℝ}
    (hg : ∀ a, Integrable (fun z ↦ g ⟨a, z⟩) volume) :
    ∫ o, g o ∂stratifiedRefMeasure = ∑ a : 𝒜, ∫ z, g ⟨a, z⟩ ∂(volume : Measure (Z a)) := by
  rw [stratifiedRefMeasure, integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun a _ ↦ (measurableEmbedding_sigmaMk a).integral_map g
  · intro a _
    exact (measurableEmbedding_sigmaMk a).integrable_map_iff.mpr (hg a)

private lemma IsStratifiedC1Density.nonneg {U : (a : 𝒜) → Set (Z a)}
    {p : (a : 𝒜) → Z a → ℝ} {P₀ : Measure ((a : 𝒜) × Z a)}
    (hP : IsStratifiedC1Density U p P₀) (a : 𝒜) (z : Z a) :
    0 ≤ p a z := by
  by_cases hz : z ∈ U a
  · exact (hP.pos_on a z hz).le
  · rw [hP.eq_zero_of_notMem a z hz]

private lemma IsStratifiedC1Density.measurable_stratum {U : (a : 𝒜) → Set (Z a)}
    {p : (a : 𝒜) → Z a → ℝ} {P₀ : Measure ((a : 𝒜) × Z a)}
    (hP : IsStratifiedC1Density U p P₀) (a : 𝒜) :
    Measurable (p a) := by
  classical
  have hpeq : (U a).piecewise (p a) 0 = p a := by
    ext z
    by_cases hz : z ∈ U a <;> simp [Set.piecewise, hz, hP.eq_zero_of_notMem]
  rw [← hpeq]
  exact (hP.contDiffOn a).continuousOn.measurable_piecewise
    continuous_zero.continuousOn (hP.isOpen a).measurableSet

private lemma IsStratifiedC1Density.restrict_withDensity_eq {U : (a : 𝒜) → Set (Z a)}
    {p : (a : 𝒜) → Z a → ℝ} {P₀ : Measure ((a : 𝒜) × Z a)}
    (hP : IsStratifiedC1Density U p P₀) (a : 𝒜) :
    (volume.restrict (U a)).withDensity (fun z ↦ ENNReal.ofReal (p a z)) =
      volume.withDensity (fun z ↦ ENNReal.ofReal (p a z)) := by
  ext s hs
  rw [withDensity_apply _ hs, withDensity_apply _ hs,
    Measure.restrict_restrict hs, Set.inter_comm s (U a),
    ← setLIntegral_indicator (hP.isOpen a).measurableSet]
  refine setLIntegral_congr_fun hs fun z _ ↦ ?_
  by_cases hz : z ∈ U a <;> simp [hz, hP.eq_zero_of_notMem]

private lemma IsStratifiedC1Density.eq_withDensity_ref {U : (a : 𝒜) → Set (Z a)}
    {p : (a : 𝒜) → Z a → ℝ} {P₀ : Measure ((a : 𝒜) × Z a)}
    (hP : IsStratifiedC1Density U p P₀) :
    P₀ = stratifiedRefMeasure.withDensity (fun o ↦ ENNReal.ofReal (p o.1 o.2)) := by
  rw [withDensity_stratifiedRefMeasure_eq, hP.measure_eq]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [hP.restrict_withDensity_eq a]

/-- Under `IsStratifiedC1Density`, the stratum fiber measure `stratumMeasure P₀ a` equals
`(volume.restrict (U a)).withDensity (fun z ↦ ENNReal.ofReal (p a z))`. -/
theorem IsStratifiedC1Density.stratumMeasure_eq {U : (a : 𝒜) → Set (Z a)}
    {p : (a : 𝒜) → Z a → ℝ} {P₀ : Measure ((a : 𝒜) × Z a)}
    (hP : IsStratifiedC1Density U p P₀) (a : 𝒜) :
    stratumMeasure P₀ a =
      (volume.restrict (U a)).withDensity (fun z ↦ ENNReal.ofReal (p a z)) := by
  ext s hs
  have hS : MeasurableSet (Sigma.mk a '' s) :=
    (measurableEmbedding_sigmaMk a).measurableSet_image' hs
  have h1 : (∑ b : 𝒜, ((volume.restrict (U b)).withDensity
      (fun z ↦ ENNReal.ofReal (p b z))).map (Sigma.mk b)) =
      Measure.sum (fun b : (Finset.univ : Finset 𝒜) ↦
        ((volume.restrict (U b.1)).withDensity
          (fun z ↦ ENNReal.ofReal (p b.1 z))).map (Sigma.mk b.1)) :=
    (Measure.sum_coe_finset (Finset.univ : Finset 𝒜)
      (fun b ↦ ((volume.restrict (U b)).withDensity
        (fun z ↦ ENNReal.ofReal (p b z))).map (Sigma.mk b))).symm
  rw [stratumMeasure_def, Measure.comap_apply _ (measurableEmbedding_sigmaMk a).injective
    (fun _ ht ↦ (measurableEmbedding_sigmaMk a).measurableSet_image' ht) _ hs,
    hP.measure_eq, h1, Measure.sum_apply _ hS, tsum_fintype,
    Finset.sum_coe_sort Finset.univ
      (fun b : 𝒜 ↦ (((volume.restrict (U b)).withDensity
        (fun z ↦ ENNReal.ofReal (p b z))).map (Sigma.mk b)) (Sigma.mk a '' s)),
    Finset.sum_eq_single a]
  · rw [Measure.map_apply (measurableEmbedding_sigmaMk a).measurable hS,
      Set.preimage_image_eq s (measurableEmbedding_sigmaMk a).injective]
  · intro b _ hba
    rw [Measure.map_apply (measurableEmbedding_sigmaMk b).measurable hS]
    have hpre : Sigma.mk b ⁻¹' (Sigma.mk a '' s) = ∅ := by
      ext z
      simp only [mem_preimage, mem_image, mem_empty_iff_false, iff_false]
      rintro ⟨x, _, heq⟩
      exact hba (Sigma.mk.inj heq).1.symm
    simp [hpre]
  · intro ha; exact False.elim (ha (Finset.mem_univ a))

/-- Under `IsStratifiedC1Density`, expectations under $P_0$ decompose as finite sums of stratum
expectations. -/
theorem IsStratifiedC1Density.integral_eq_sum_stratum {U : (a : 𝒜) → Set (Z a)}
    {p : (a : 𝒜) → Z a → ℝ} {P₀ : Measure ((a : 𝒜) × Z a)}
    (hP : IsStratifiedC1Density U p P₀) {g : ((a : 𝒜) × Z a) → ℝ}
    (hg : Integrable g P₀) :
    ∫ o, g o ∂P₀ = ∑ a : 𝒜, ∫ z, g ⟨a, z⟩ ∂(stratumMeasure P₀ a) := by
  have hPeq := hP.measure_eq
  have hg' : Integrable g
      (∑ a : 𝒜, ((volume.restrict (U a)).withDensity
        (fun z ↦ ENNReal.ofReal (p a z))).map (Sigma.mk a)) := hPeq ▸ hg
  conv_lhs => rw [hPeq]
  rw [integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hP.stratumMeasure_eq a, (measurableEmbedding_sigmaMk a).integral_map]
  · intro a ha
    refine hg'.mono_measure (Measure.le_iff.mpr fun s hs ↦ ?_)
    have h1 : (∑ b : 𝒜, ((volume.restrict (U b)).withDensity
        (fun z ↦ ENNReal.ofReal (p b z))).map (Sigma.mk b)) =
        Measure.sum (fun b : (Finset.univ : Finset 𝒜) ↦
          ((volume.restrict (U b.1)).withDensity
            (fun z ↦ ENNReal.ofReal (p b.1 z))).map (Sigma.mk b.1)) :=
      (Measure.sum_coe_finset (Finset.univ : Finset 𝒜)
        (fun b ↦ ((volume.restrict (U b)).withDensity
          (fun z ↦ ENNReal.ofReal (p b z))).map (Sigma.mk b))).symm
    rw [h1, Measure.sum_apply _ hs, tsum_fintype,
      Finset.sum_coe_sort Finset.univ
        (fun b : 𝒜 ↦ (((volume.restrict (U b)).withDensity
          (fun z ↦ ENNReal.ofReal (p b z))).map (Sigma.mk b)) s)]
    exact Finset.single_le_sum (f := fun b : 𝒜 ↦ (((volume.restrict (U b)).withDensity
      (fun z ↦ ENNReal.ofReal (p b z))).map (Sigma.mk b)) s) (fun _ _ ↦ bot_le) ha

/-- Under stratified regularity, `transportScore p v` belongs to $L^2(P_0)$. -/
theorem memLp_transportScore {U : (a : 𝒜) → Set (Z a)}
    {p : (a : 𝒜) → Z a → ℝ} {P₀ : Measure ((a : 𝒜) × Z a)} {v : (a : 𝒜) → Z a → Z a}
    (hP : IsStratifiedC1Density U p P₀) (hv : IsRegularVelocity U v) :
    MemLp (transportScore p v) 2 P₀ := by
  have := hP.isProbabilityMeasure
  have hg_cont (a : 𝒜) : Continuous (fun z ↦ transportScore p v ⟨a, z⟩) :=
    continuous_stratum_score (hP.isOpen a) (hP.pos_on a) (hP.contDiffOn a)
      (hv.contDiff a) (hv.tsupport_subset a)
  have hg_meas : Measurable (transportScore p v) :=
    measurable_from_sigma fun a ↦ (hg_cont a).measurable
  have hbound_a (a : 𝒜) : ∃ C ≥ 0, ∀ z : Z a, ‖transportScore p v ⟨a, z⟩‖ ≤ C := by
    have hcpt := hasCompactSupport_stratum_score (q := p a) (hv.hasCompactSupport a)
    obtain ⟨C₀, hC₀⟩ := (hg_cont a).norm.bddAbove_range_of_hasCompactSupport hcpt.norm
    exact ⟨max C₀ 0, le_max_right _ _, fun z ↦ (hC₀ ⟨z, rfl⟩).trans (le_max_left _ _)⟩
  choose C hC_nonneg hC using hbound_a
  refine MemLp.of_bound hg_meas.aestronglyMeasurable (∑ a : 𝒜, C a)
    (Eventually.of_forall fun ⟨a, z⟩ ↦ (hC a z).trans ?_)
  exact Finset.single_le_sum (fun b _ ↦ hC_nonneg b) (Finset.mem_univ a)

/-- The $L^2(P_0)$ equivalence class of `transportScore p v`. -/
def transportScoreLp {U : (a : 𝒜) → Set (Z a)}
    {p : (a : 𝒜) → Z a → ℝ} {P₀ : Measure ((a : 𝒜) × Z a)} {v : (a : 𝒜) → Z a → Z a}
    (hP : IsStratifiedC1Density U p P₀) (hv : IsRegularVelocity U v) : Lp ℝ 2 P₀ :=
  (memLp_transportScore hP hv).toLp (transportScore p v)

/-- Definitional unfolding of `transportScoreLp`. -/
lemma transportScoreLp_def {U : (a : 𝒜) → Set (Z a)}
    {p : (a : 𝒜) → Z a → ℝ} {P₀ : Measure ((a : 𝒜) × Z a)} {v : (a : 𝒜) → Z a → Z a}
    (hP : IsStratifiedC1Density U p P₀) (hv : IsRegularVelocity U v) :
    transportScoreLp hP hv = (memLp_transportScore hP hv).toLp (transportScore p v) := rfl

/-- Almost-everywhere evaluation of `transportScoreLp`. -/
theorem coeFn_transportScoreLp {U : (a : 𝒜) → Set (Z a)}
    {p : (a : 𝒜) → Z a → ℝ} {P₀ : Measure ((a : 𝒜) × Z a)} {v : (a : 𝒜) → Z a → Z a}
    (hP : IsStratifiedC1Density U p P₀) (hv : IsRegularVelocity U v) :
    (transportScoreLp hP hv : ((a : 𝒜) × Z a) → ℝ) =ᵐ[P₀] transportScore p v :=
  (memLp_transportScore hP hv).coeFn_toLp

/-- Under stratified regularity, the continuity-equation score `transportScore p v` has mean zero
under $P_0$. -/
theorem integral_transportScore_eq_zero {U : (a : 𝒜) → Set (Z a)}
    {p : (a : 𝒜) → Z a → ℝ} {P₀ : Measure ((a : 𝒜) × Z a)} {v : (a : 𝒜) → Z a → Z a}
    (hP : IsStratifiedC1Density U p P₀) (hv : IsRegularVelocity U v) :
    ∫ o, transportScore p v o ∂P₀ = 0 := by
  have := hP.isProbabilityMeasure
  have hint : Integrable (transportScore p v) P₀ :=
    (memLp_transportScore hP hv).integrable one_le_two
  rw [hP.integral_eq_sum_stratum hint]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  rw [hP.stratumMeasure_eq a, hP.restrict_withDensity_eq a]
  change ∫ z, transportScore p v ⟨a, z⟩
      ∂(volume.withDensity (fun z ↦ ENNReal.ofReal (p a z))) = 0
  rw [integral_withDensity_eq_integral_toReal_smul
    (f := fun z ↦ ENNReal.ofReal (p a z))
    (ENNReal.measurable_ofReal.comp (hP.measurable_stratum a))
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hpt : (fun z : Z a ↦ (ENNReal.ofReal (p a z)).toReal • transportScore p v ⟨a, z⟩) =
      fun z ↦ -spatialDiv (fun w ↦ p a w • v a w) z := by
    ext z
    rw [ENNReal.toReal_ofReal (hP.nonneg a z), smul_eq_mul, transportScore_mk]
    by_cases hz : z ∈ U a
    · have hpz : p a z ≠ 0 := (hP.pos_on a z hz).ne'
      field_simp [hpz]
    · have hnot : z ∉ tsupport (fun w ↦ p a w • v a w) :=
        fun hm ↦ hz ((hv.tsupport_subset a) (tsupport_smul_subset_right (p a) (v a) hm))
      simp [hP.eq_zero_of_notMem a z hz, spatialDiv_eq_zero_of_notMem_tsupport hnot]
  rw [hpt, integral_neg,
    integral_spatialDiv_eq_zero_of_hasCompactSupport
      (contDiff_flux_of_regular (hP.isOpen a) (hP.contDiffOn a)
        (hv.contDiff a) (hv.tsupport_subset a))
      ((hv.hasCompactSupport a).smul_left),
    neg_zero]

/-- `transportScoreLp` lies in the zero-mean subspace `MeasureTheory.zeroMeanL2 P₀`. -/
theorem transportScoreLp_mem_zeroMeanL2 {U : (a : 𝒜) → Set (Z a)}
    {p : (a : 𝒜) → Z a → ℝ} {P₀ : Measure ((a : 𝒜) × Z a)} {v : (a : 𝒜) → Z a → Z a}
    (hP : IsStratifiedC1Density U p P₀) (hv : IsRegularVelocity U v) :
    have := hP.isProbabilityMeasure
    transportScoreLp hP hv ∈ MeasureTheory.zeroMeanL2 P₀ := by
  have := hP.isProbabilityMeasure
  rw [MeasureTheory.mem_zeroMeanL2_iff, integral_congr_ae (coeFn_transportScoreLp hP hv)]
  exact integral_transportScore_eq_zero hP hv

/-- Under stratified regularity, `pushforwardLaw P₀ v` is differentiable in quadratic mean at
$t = 0$ with score `transportScoreLp hP hv`. -/
theorem hasDQMScoreAt_pushforwardLaw {U : (a : 𝒜) → Set (Z a)}
    {p : (a : 𝒜) → Z a → ℝ} {P₀ : Measure ((a : 𝒜) × Z a)} {v : (a : 𝒜) → Z a → Z a}
    (hP : IsStratifiedC1Density U p P₀) (hv : IsRegularVelocity U v) :
    have := hP.isProbabilityMeasure
    MeasureTheory.HasDQMScoreAt (pushforwardLaw P₀ v) P₀ (transportScoreLp hP hv) := by
  have := hP.isProbabilityMeasure
  have hT_meas (t : ℝ) : Measurable (transportMap v t) :=
    measurable_from_sigma fun a ↦
      ((measurableEmbedding_sigmaMk a).measurable).comp
        (continuous_id.add ((hv.contDiff a).continuous.const_smul t)).measurable
  have hprob (t : ℝ) : IsProbabilityMeasure (pushforwardLaw P₀ v t) :=
    (Measure.isProbabilityMeasure_map_iff (hT_meas t).aemeasurable).mpr hP.isProbabilityMeasure
  refine ⟨pushforwardLaw_zero P₀ v, Eventually.of_forall hprob, ?_⟩
  have hstratum (a : 𝒜) := stratum_pushforward_dqm (hP.isOpen a) (hP.pos_on a)
    (hP.eq_zero_of_notMem a) (hP.contDiffOn a) (hv.contDiff a)
    (hv.hasCompactSupport a) (hv.tsupport_subset a)
  choose δ hδ_pos hδ_spec using fun a ↦ (hstratum a).1
  let ν := stratifiedRefMeasure (𝒜 := 𝒜) (Z := Z)
  have hP_ac : P₀ ≪ ν := by
    rw [hP.eq_withDensity_ref]
    exact withDensity_absolutelyContinuous _ _
  have hp_meas_ν : Measurable (fun o : (a : 𝒜) × Z a ↦ ENNReal.ofReal (p o.1 o.2)) :=
    ENNReal.measurable_ofReal.comp (measurable_from_sigma fun a ↦ hP.measurable_stratum a)
  have hP_rn : P₀.rnDeriv ν =ᵐ[ν] fun o ↦ ENNReal.ofReal (p o.1 o.2) := by
    conv_lhs => rw [hP.eq_withDensity_ref]
    exact Measure.rnDeriv_withDensity ν hp_meas_ν
  have hg_ae_ν : ∀ᵐ o ∂ν,
      (transportScoreLp hP hv : ((a : 𝒜) × Z a) → ℝ) o * √(p o.1 o.2) =
        transportScore p v o * √(p o.1 o.2) := by
    have hae_P := coeFn_transportScoreLp hP hv
    let S_diff : Set ((a : 𝒜) × Z a) :=
      {o | (transportScoreLp hP hv : ((a : 𝒜) × Z a) → ℝ) o ≠ transportScore p v o}
    have hS_meas : MeasurableSet S_diff :=
      (measurableSet_eq_fun (transportScoreLp hP hv).1.measurable
        (measurable_from_sigma fun a ↦ (continuous_stratum_score (hP.isOpen a) (hP.pos_on a)
          (hP.contDiffOn a) (hv.contDiff a) (hv.tsupport_subset a)).measurable)).compl
    have hS0 : P₀ S_diff = 0 := ae_iff.mp hae_P
    rw [hP.eq_withDensity_ref, withDensity_apply _ hS_meas,
      ← lintegral_indicator hS_meas,
      lintegral_eq_zero_iff (hp_meas_ν.indicator hS_meas)] at hS0
    filter_upwards [hS0] with o ho
    by_cases hoS : o ∈ S_diff
    · have hp0 : ENNReal.ofReal (p o.1 o.2) = 0 := by
        simpa [Set.indicator_of_mem hoS] using ho
      have hp_le : p o.1 o.2 ≤ 0 := ENNReal.ofReal_eq_zero.mp hp0
      rw [Real.sqrt_eq_zero_of_nonpos hp_le, mul_zero, mul_zero]
    · have heq : (transportScoreLp hP hv : ((a : 𝒜) × Z a) → ℝ) o = transportScore p v o := by
        simpa [S_diff] using hoS
      rw [heq]
  let R_a : (a : 𝒜) → ℝ → Z a → ℝ := fun a t z ↦
    √(p a z) - √(p a (z + t • v a z) *
      (ContinuousLinearMap.id ℝ (Z a) + t • fderiv ℝ (v a) z).det) *
      (1 + (t / 2) * transportScore p v ⟨a, z + t • v a z⟩)
  have hlim_sum : Tendsto
      (fun t : ℝ ↦ ∑ a : 𝒜, t⁻¹ ^ 2 * ∫ z, (R_a a t z) ^ 2 ∂volume) (𝓝[≠] 0) (𝓝 0) := by
    have hsum := tendsto_finsetSum Finset.univ fun a _ ↦ (hstratum a).2
    simpa [R_a, transportScore_mk] using hsum
  have hev_t : ∀ᶠ t : ℝ in 𝓝 0, ∀ a : 𝒜, |t| < δ a := by
    rw [eventually_all]
    intro a
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (hδ_pos a)] with t ht
    simpa [Real.dist_eq] using ht
  refine hlim_sum.congr' ?_
  filter_upwards [nhdsWithin_le_nhds hev_t] with t ht
  have : IsProbabilityMeasure (pushforwardLaw P₀ v t) := hprob t
  choose q_t hqt_meas hqt_nonneg hqt_map hqt_int using fun a ↦ hδ_spec a t (ht a)
  have hPt_eq : pushforwardLaw P₀ v t =
      ν.withDensity (fun o ↦ ENNReal.ofReal (q_t o.1 o.2)) := by
    rw [pushforwardLaw_def, hP.measure_eq, Measure.map_finset_sum (hT_meas t).aemeasurable,
      withDensity_stratifiedRefMeasure_eq]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hP.restrict_withDensity_eq a,
      Measure.map_map (hT_meas t) (measurableEmbedding_sigmaMk a).measurable]
    have hcomp : transportMap v t ∘ Sigma.mk a = Sigma.mk a ∘ fun z ↦ z + t • v a z := rfl
    have hqt_rhs : ((volume : Measure (Z a)).withDensity
        (fun z ↦ ENNReal.ofReal (q_t (Sigma.mk a z).1 (Sigma.mk a z).2))).map (Sigma.mk a) =
        ((volume : Measure (Z a)).withDensity
        (fun z ↦ ENNReal.ofReal (q_t a z))).map (Sigma.mk a) := rfl
    rw [hcomp, hqt_rhs, ← hqt_map a]
    exact (Measure.map_map (measurableEmbedding_sigmaMk a).measurable
      (continuous_id.add ((hv.contDiff a).continuous.const_smul t)).measurable).symm
  have hPt_ac : pushforwardLaw P₀ v t ≪ ν := by
    rw [hPt_eq]
    exact withDensity_absolutelyContinuous _ _
  have hqt_meas_ν : Measurable (fun o : (a : 𝒜) × Z a ↦ ENNReal.ofReal (q_t o.1 o.2)) :=
    ENNReal.measurable_ofReal.comp (measurable_from_sigma hqt_meas)
  have hPt_rn : (pushforwardLaw P₀ v t).rnDeriv ν =ᵐ[ν]
      fun o ↦ ENNReal.ofReal (q_t o.1 o.2) := by
    conv_lhs => rw [hPt_eq]
    exact Measure.rnDeriv_withDensity ν hqt_meas_ν
  rw [MeasureTheory.dqmRemainderSq_eq_integral_of_ac hP_ac hPt_ac t (transportScoreLp hP hv)]
  have hcongr : (fun o : (a : 𝒜) × Z a ↦
      (√(((pushforwardLaw P₀ v t).rnDeriv ν o).toReal) - √((P₀.rnDeriv ν o).toReal) -
        (t / 2) * (transportScoreLp hP hv : ((a : 𝒜) × Z a) → ℝ) o *
          √((P₀.rnDeriv ν o).toReal)) ^ 2) =ᵐ[ν]
      fun o ↦ (√(q_t o.1 o.2) - √(p o.1 o.2) -
        (t / 2) * transportScore p v o * √(p o.1 o.2)) ^ 2 := by
    filter_upwards [hP_rn, hPt_rn, hg_ae_ν] with o hPo hQo hgo
    rw [hPo, hQo, ENNReal.toReal_ofReal (hP.nonneg o.1 o.2),
      ENNReal.toReal_ofReal (hqt_nonneg o.1 o.2)]
    have hsub : (t / 2) * (transportScoreLp hP hv : ((a : 𝒜) × Z a) → ℝ) o * √(p o.1 o.2) =
        (t / 2) * transportScore p v o * √(p o.1 o.2) := by
      calc (t / 2) * (transportScoreLp hP hv : ((a : 𝒜) × Z a) → ℝ) o * √(p o.1 o.2)
          = (t / 2) * ((transportScoreLp hP hv : ((a : 𝒜) × Z a) → ℝ) o * √(p o.1 o.2)) := by
            ring
        _ = (t / 2) * (transportScore p v o * √(p o.1 o.2)) := by rw [hgo]
        _ = (t / 2) * transportScore p v o * √(p o.1 o.2) := by ring
    rw [hsub]
  rw [integral_congr_ae hcongr, integral_stratifiedRefMeasure]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hqt_a := hqt_int a
    have heq_a : ∫ z, (R_a a t z) ^ 2 ∂volume =
        ∫ y, (√(q_t a y) - √(p a y) -
          (t / 2) * transportScore p v ⟨a, y⟩ * √(p a y)) ^ 2 ∂volume := by
      simpa [R_a, transportScore_mk] using hqt_a.symm
    rw [heq_a]
  · intro a
    -- Integrability of the squared difference on stratum `a`:
    have hq1 : Integrable (p a) volume := by
      have hp_prob : ∫⁻ z, ENNReal.ofReal (p a z) ∂volume ≠ ⊤ := by
        have hlt : ∫⁻ z, ENNReal.ofReal (p a z) ∂volume < ⊤ :=
          calc ∫⁻ z, ENNReal.ofReal (p a z) ∂volume
              = (volume.withDensity (fun z ↦ ENNReal.ofReal (p a z))) univ := by
                rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
            _ = stratumMeasure P₀ a univ := by
                rw [hP.stratumMeasure_eq a, hP.restrict_withDensity_eq a]
            _ ≤ P₀ univ := by
                rw [stratumMeasure_def,
                  Measure.comap_apply _ (measurableEmbedding_sigmaMk a).injective
                    (fun _ ht ↦ (measurableEmbedding_sigmaMk a).measurableSet_image' ht) _
                    MeasurableSet.univ]
                exact measure_mono (subset_univ _)
            _ < ⊤ := measure_lt_top P₀ univ
        exact hlt.ne
      refine ⟨(hP.measurable_stratum a).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm]
      have heq : (fun z ↦ ‖p a z‖ₑ) = fun z ↦ ENNReal.ofReal (p a z) := by
        ext z; rw [Real.eNorm_eq_ofReal (hP.nonneg a z)]
      rw [heq]
      exact hp_prob.lt_top
    have hq2 : Integrable (q_t a) volume := by
      have hT_a : Measurable (fun z ↦ z + t • v a z) :=
        (continuous_id.add ((hv.contDiff a).continuous.const_smul t)).measurable
      have hqt_fin : ∫⁻ y, ENNReal.ofReal (q_t a y) ∂volume ≠ ⊤ := by
        have hlt : ∫⁻ y, ENNReal.ofReal (q_t a y) ∂volume < ⊤ :=
          calc ∫⁻ y, ENNReal.ofReal (q_t a y) ∂volume
              = (volume.withDensity (fun y ↦ ENNReal.ofReal (q_t a y))) univ := by
                rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
            _ = ((volume.withDensity (fun z ↦ ENNReal.ofReal (p a z))).map
                  (fun z ↦ z + t • v a z)) univ := by rw [← hqt_map a]
            _ = (volume.withDensity (fun z ↦ ENNReal.ofReal (p a z)))
                  ((fun z ↦ z + t • v a z) ⁻¹' univ) := by
                rw [Measure.map_apply hT_a MeasurableSet.univ]
            _ = (volume.withDensity (fun z ↦ ENNReal.ofReal (p a z))) univ := by
                rw [preimage_univ]
            _ = stratumMeasure P₀ a univ := by
                rw [hP.stratumMeasure_eq a, hP.restrict_withDensity_eq a]
            _ ≤ P₀ univ := by
                rw [stratumMeasure_def,
                  Measure.comap_apply _ (measurableEmbedding_sigmaMk a).injective
                    (fun _ ht ↦ (measurableEmbedding_sigmaMk a).measurableSet_image' ht) _
                    MeasurableSet.univ]
                exact measure_mono (subset_univ _)
            _ < ⊤ := measure_lt_top P₀ univ
        exact hlt.ne
      refine ⟨(hqt_meas a).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm]
      have heq : (fun y ↦ ‖q_t a y‖ₑ) = fun y ↦ ENNReal.ofReal (q_t a y) := by
        ext y; rw [Real.eNorm_eq_ofReal (hqt_nonneg a y)]
      rw [heq]
      exact hqt_fin.lt_top
    have hg_cont_a := continuous_stratum_score (hP.isOpen a) (hP.pos_on a) (hP.contDiffOn a)
      (hv.contDiff a) (hv.tsupport_subset a)
    have hg_cpt_a := hasCompactSupport_stratum_score (q := p a) (hv.hasCompactSupport a)
    obtain ⟨Cg, hCg⟩ := hg_cont_a.norm.bddAbove_range_of_hasCompactSupport hg_cpt_a.norm
    let M_g : ℝ := max Cg 0
    have hdom : Integrable
        (fun y ↦ 3 * q_t a y + (3 + 3 * (t / 2) ^ 2 * M_g ^ 2) * p a y) volume :=
      (hq2.const_mul 3).add (hq1.const_mul _)
    refine hdom.mono' ?_ (Eventually.of_forall fun y ↦ ?_)
    · exact (((Real.continuous_sqrt.measurable.comp (hqt_meas a)).sub
        (Real.continuous_sqrt.measurable.comp (hP.measurable_stratum a))).sub
        ((measurable_const.mul hg_cont_a.measurable).mul
          (Real.continuous_sqrt.measurable.comp (hP.measurable_stratum a)))
        |>.pow_const 2).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (sq_nonneg _)]
      set sq_q := √(q_t a y)
      set sq_p := √(p a y)
      set c := (t / 2) * transportScore p v ⟨a, y⟩ * sq_p
      have hsq_q : sq_q ^ 2 = q_t a y := Real.sq_sqrt (hqt_nonneg a y)
      have hsq_p : sq_p ^ 2 = p a y := Real.sq_sqrt (hP.nonneg a y)
      have hgy : |transportScore p v ⟨a, y⟩| ≤ M_g := by
        have h1 : ‖transportScore p v ⟨a, y⟩‖ ≤ Cg := hCg ⟨y, rfl⟩
        rw [Real.norm_eq_abs] at h1
        exact h1.trans (le_max_left _ _)
      have hc2 : c ^ 2 ≤ (t / 2) ^ 2 * M_g ^ 2 * p a y := by
        have hgy2 : (transportScore p v ⟨a, y⟩) ^ 2 ≤ M_g ^ 2 :=
          sq_le_sq.mpr (by rwa [abs_of_nonneg (le_max_right Cg 0)])
        calc c ^ 2 = (t / 2) ^ 2 * (transportScore p v ⟨a, y⟩) ^ 2 * sq_p ^ 2 := by
              dsimp [c]; ring
          _ = (t / 2) ^ 2 * (transportScore p v ⟨a, y⟩) ^ 2 * p a y := by rw [hsq_p]
          _ ≤ (t / 2) ^ 2 * M_g ^ 2 * p a y :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hgy2 (sq_nonneg _)) (hP.nonneg a y)
      nlinarith [sq_nonneg (sq_q + sq_p), sq_nonneg (sq_q + c), sq_nonneg (sq_p - c),
        hsq_q, hsq_p, hc2]

/-- Model-level quadratic-mean differentiability of `pushforwardLaw P₀ v` within the full
probability model `MeasureTheory.probMeasureModel`. -/
theorem hasModelDQMScoreAt_pushforwardLaw {U : (a : 𝒜) → Set (Z a)}
    {p : (a : 𝒜) → Z a → ℝ} {P₀ : Measure ((a : 𝒜) × Z a)} {v : (a : 𝒜) → Z a → Z a}
    (hP : IsStratifiedC1Density U p P₀) (hv : IsRegularVelocity U v) :
    have := hP.isProbabilityMeasure
    MeasureTheory.HasModelDQMScoreAt (MeasureTheory.probMeasureModel ((a : 𝒜) × Z a))
      (pushforwardLaw P₀ v) P₀ (transportScoreLp hP hv) := by
  have := hP.isProbabilityMeasure
  have hdqm := hasDQMScoreAt_pushforwardLaw hP hv
  exact ⟨hdqm.2.1.mono fun _ ht ↦ ht, hdqm⟩

/-- Integration-by-parts pairing identity $\int \psi g_v \, \mathrm{d}P_0 = \sum_a \int_{U_a}
\langle \nabla_z \psi(a, z), v_a(z) \rangle p_a(z) \, \mathrm{d}z$. -/
theorem integral_mul_transportScore_eq {U : (a : 𝒜) → Set (Z a)}
    {p : (a : 𝒜) → Z a → ℝ} {P₀ : Measure ((a : 𝒜) × Z a)}
    {ψ : ((a : 𝒜) × Z a) → ℝ} {v : (a : 𝒜) → Z a → Z a}
    (hP : IsStratifiedC1Density U p P₀) (hψ : IsRegularEIF U P₀ ψ)
    (hv : IsRegularVelocity U v) :
    ∫ o, ψ o * transportScore p v o ∂P₀ =
      ∑ a : 𝒜, ∫ z in U a, inner ℝ (∇ (fun w ↦ ψ ⟨a, w⟩) z) (v a z) * p a z ∂volume := by
  have := hP.isProbabilityMeasure
  have hint_prod : Integrable (fun o ↦ ψ o * transportScore p v o) P₀ := by
    have hinner := L2.integrable_inner (𝕜 := ℝ) hψ.memLp.toLp (transportScoreLp hP hv)
    refine hinner.congr ?_
    filter_upwards [hψ.memLp.coeFn_toLp, coeFn_transportScoreLp hP hv] with o h1 h2
    simp [h1, h2, mul_comm]
  rw [hP.integral_eq_sum_stratum hint_prod]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [hP.stratumMeasure_eq a, hP.restrict_withDensity_eq a]
  change ∫ z, ψ ⟨a, z⟩ * transportScore p v ⟨a, z⟩
      ∂(volume.withDensity (fun z ↦ ENNReal.ofReal (p a z))) = _
  rw [integral_withDensity_eq_integral_toReal_smul
    (f := fun z ↦ ENNReal.ofReal (p a z))
    (ENNReal.measurable_ofReal.comp (hP.measurable_stratum a))
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  let flux_a : Z a → Z a := fun z ↦ p a z • v a z
  have hflux_c1 : ContDiff ℝ 1 flux_a :=
    contDiff_flux_of_regular (hP.isOpen a) (hP.contDiffOn a) (hv.contDiff a) (hv.tsupport_subset a)
  have hflux_sub : tsupport flux_a ⊆ U a :=
    (tsupport_smul_subset_right (p a) (v a)).trans (hv.tsupport_subset a)
  let psi_flux : Z a → Z a := fun z ↦ ψ ⟨a, z⟩ • flux_a z
  have hpsi_flux_c1 : ContDiff ℝ 1 psi_flux :=
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] Z a →L[ℝ] Z a).contDiff_of_tsupport_subset_right
      (hψ.contDiffOn a) hflux_c1.contDiffOn (hP.isOpen a) hflux_sub
  have hpsi_flux_cpt : HasCompactSupport psi_flux :=
    ((hv.hasCompactSupport a).smul_left).smul_left
  have hdiv_zero : ∫ z, spatialDiv psi_flux z ∂(volume : Measure (Z a)) = 0 :=
    integral_spatialDiv_eq_zero_of_hasCompactSupport hpsi_flux_c1 hpsi_flux_cpt
  have hpt_lhs : (fun z : Z a ↦ (ENNReal.ofReal (p a z)).toReal •
      (ψ ⟨a, z⟩ * transportScore p v ⟨a, z⟩)) =
      fun z ↦ -(ψ ⟨a, z⟩ * spatialDiv flux_a z) := by
    ext z
    rw [ENNReal.toReal_ofReal (hP.nonneg a z), smul_eq_mul, transportScore_mk]
    by_cases hz : z ∈ U a
    · have hpz : p a z ≠ 0 := (hP.pos_on a z hz).ne'
      dsimp [flux_a]
      field_simp [hpz]
    · have hnot : z ∉ tsupport flux_a := fun hm ↦ hz (hflux_sub hm)
      simp [hP.eq_zero_of_notMem a z hz, spatialDiv_eq_zero_of_notMem_tsupport hnot]
  have hpt_leibniz : ∀ z : Z a,
      spatialDiv psi_flux z =
        inner ℝ (∇ (fun w ↦ ψ ⟨a, w⟩) z) (v a z) * p a z + ψ ⟨a, z⟩ * spatialDiv flux_a z := by
    intro z
    by_cases hz : z ∈ U a
    · have hψ_diff : DifferentiableAt ℝ (fun w ↦ ψ ⟨a, w⟩) z :=
        ((hψ.contDiffOn a).differentiableOn one_ne_zero z hz).differentiableAt
          ((hP.isOpen a).mem_nhds hz)
      have hflux_diff : DifferentiableAt ℝ flux_a z := hflux_c1.differentiable one_ne_zero z
      rw [show psi_flux = fun w ↦ ψ ⟨a, w⟩ • flux_a w from rfl,
        spatialDiv_smul hψ_diff hflux_diff]
      dsimp [flux_a]
      rw [inner_smul_right]
      ring
    · have hnot_v : z ∉ tsupport (v a) := fun hm ↦ hz ((hv.tsupport_subset a) hm)
      have hnot_f : z ∉ tsupport flux_a := fun hm ↦ hz (hflux_sub hm)
      have hnot_pf : z ∉ tsupport psi_flux :=
        fun hm ↦ hnot_f (tsupport_smul_subset_right (fun w ↦ ψ ⟨a, w⟩) flux_a hm)
      simp [image_eq_zero_of_notMem_tsupport hnot_v, hP.eq_zero_of_notMem a z hz,
        spatialDiv_eq_zero_of_notMem_tsupport hnot_f,
        spatialDiv_eq_zero_of_notMem_tsupport hnot_pf]
  have hgrad_cont :
      Continuous (fun z : Z a ↦ inner ℝ (∇ (fun w ↦ ψ ⟨a, w⟩) z) (v a z) * p a z) := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : z ∈ U a
    · obtain ⟨χ, hχ_s, -, hχ_1, -, hχ_sub⟩ :=
        (isCompact_singleton (x := z)).exists_contDiff_cutoff_eventuallyEq_one
          (hP.isOpen a) (singleton_subset_iff.mpr hz)
      let ψ_loc : Z a → ℝ := fun w ↦ χ w * ψ ⟨a, w⟩
      have hψ_loc_c1 : ContDiff ℝ 1 ψ_loc := by
        simpa only [ψ_loc, smul_eq_mul] using
          (hψ.contDiffOn a).contDiff_smul_of_tsupport_subset (hP.isOpen a)
            (hχ_s.of_le (by simp)).contDiffOn hχ_sub
      have hgrad_eq : ∇ ψ_loc =ᶠ[𝓝 z] ∇ (fun w ↦ ψ ⟨a, w⟩) := by
        have heq : ψ_loc =ᶠ[𝓝 z] fun w ↦ ψ ⟨a, w⟩ := by
          filter_upwards [hχ_1 z (Set.mem_singleton z)] with w hw
          simp [ψ_loc, hw]
        obtain ⟨U₀, hU₀_sub, hU₀_open, hU₀_mem⟩ := eventually_nhds_iff.mp heq
        filter_upwards [hU₀_open.mem_nhds hU₀_mem] with w hw
        have heq_w : ψ_loc =ᶠ[𝓝 w] fun y ↦ ψ ⟨a, y⟩ :=
          eventually_nhds_iff.mpr ⟨U₀, hU₀_sub, hU₀_open, hw⟩
        simp only [gradient, heq_w.fderiv_eq]
      have hcont_inner : ContinuousAt (fun w ↦ inner ℝ (∇ ψ_loc w) (v a w) * p a w) z :=
        (((hψ_loc_c1.continuous_gradient one_ne_zero).continuousAt.inner
          (hv.contDiff a).continuous.continuousAt).mul
          ((hP.contDiffOn a).continuousOn.continuousAt ((hP.isOpen a).mem_nhds hz)))
      exact hcont_inner.congr (by filter_upwards [hgrad_eq] with w hw; rw [hw])
    · have hnot : z ∉ tsupport (v a) := fun hm ↦ hz ((hv.tsupport_subset a) hm)
      have hev : (fun w : Z a ↦ inner ℝ (∇ (fun y ↦ ψ ⟨a, y⟩) w) (v a w) * p a w) =ᶠ[𝓝 z] 0 := by
        filter_upwards [(isClosed_tsupport (v a)).isOpen_compl.mem_nhds hnot] with w hw
        simp [image_eq_zero_of_notMem_tsupport hw]
      exact continuousAt_const.congr hev.symm
  have hgrad_cpt : HasCompactSupport
      (fun z : Z a ↦ inner ℝ (∇ (fun w ↦ ψ ⟨a, w⟩) z) (v a z) * p a z) := by
    refine HasCompactSupport.of_support_subset_isCompact (hv.hasCompactSupport a) fun z hz ↦ ?_
    by_contra hnot
    exact hz (by simp [image_eq_zero_of_notMem_tsupport hnot])
  have hint_grad : Integrable
      (fun z : Z a ↦ inner ℝ (∇ (fun w ↦ ψ ⟨a, w⟩) z) (v a z) * p a z) volume :=
    hgrad_cont.integrable_of_hasCompactSupport hgrad_cpt
  have hint_pf : Integrable (spatialDiv psi_flux) volume :=
    (continuous_spatialDiv_of_contDiff hpsi_flux_c1).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hpsi_flux_cpt fun z hz ↦
        by_contra fun hnot ↦ hz (spatialDiv_eq_zero_of_notMem_tsupport hnot))
  have hint_rem : Integrable (fun z : Z a ↦ -(ψ ⟨a, z⟩ * spatialDiv flux_a z)) volume := by
    refine (hint_grad.sub hint_pf).congr (Eventually.of_forall fun z ↦ ?_)
    dsimp only [Pi.sub_apply]
    linarith [hpt_leibniz z]
  have hsum_int : ∫ z, -(ψ ⟨a, z⟩ * spatialDiv flux_a z) ∂volume =
      ∫ z, inner ℝ (∇ (fun w ↦ ψ ⟨a, w⟩) z) (v a z) * p a z ∂volume := by
    have hsub_eq : (fun z : Z a ↦ -(ψ ⟨a, z⟩ * spatialDiv flux_a z)) =
        fun z ↦ inner ℝ (∇ (fun w ↦ ψ ⟨a, w⟩) z) (v a z) * p a z - spatialDiv psi_flux z := by
      ext z; linarith [hpt_leibniz z]
    rw [hsub_eq, integral_sub hint_grad hint_pf, hdiv_zero, sub_zero]
  rw [hpt_lhs, hsum_int, setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
    simp [hP.eq_zero_of_notMem a z hz]]

/-- Stratum-measure form of the transport integration-by-parts identity. -/
theorem integral_mul_transportScore_eq_sum_stratum {U : (a : 𝒜) → Set (Z a)}
    {p : (a : 𝒜) → Z a → ℝ} {P₀ : Measure ((a : 𝒜) × Z a)}
    {ψ : ((a : 𝒜) × Z a) → ℝ} {v : (a : 𝒜) → Z a → Z a}
    (hP : IsStratifiedC1Density U p P₀) (hψ : IsRegularEIF U P₀ ψ)
    (hv : IsRegularVelocity U v) :
    ∫ o, ψ o * transportScore p v o ∂P₀ =
      ∑ a : 𝒜, ∫ z, inner ℝ (stratumGrad ψ a z) (v a z) ∂(stratumMeasure P₀ a) := by
  rw [integral_mul_transportScore_eq hP hψ hv]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [hP.stratumMeasure_eq a, hP.restrict_withDensity_eq a]
  change ∫ z in U a, inner ℝ (∇ (fun w ↦ ψ ⟨a, w⟩) z) (v a z) * p a z ∂volume =
      ∫ z, inner ℝ (stratumGrad ψ a z) (v a z)
        ∂(volume.withDensity (fun z ↦ ENNReal.ofReal (p a z)))
  rw [integral_withDensity_eq_integral_toReal_smul
    (f := fun z ↦ ENNReal.ofReal (p a z))
    (ENNReal.measurable_ofReal.comp (hP.measurable_stratum a))
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
      simp [hP.eq_zero_of_notMem a z hz]]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (hP.nonneg a z), smul_eq_mul, stratumGrad_apply, mul_comm]

/-- First-order transport derivative of a pathwise differentiable functional $\theta$ relative to a
statistical model $M$ containing the pushforward path near $t = 0$. -/
theorem hasDerivAt_theta_pushforwardLaw_of_mem_model {M : Set (Measure ((a : 𝒜) × Z a))}
    {U : (a : 𝒜) → Set (Z a)} {p : (a : 𝒜) → Z a → ℝ} {P₀ : Measure ((a : 𝒜) × Z a)}
    {ψ : ((a : 𝒜) × Z a) → ℝ} {v : (a : 𝒜) → Z a → Z a}
    {θ : Measure ((a : 𝒜) × Z a) → ℝ}
    (hP : IsStratifiedC1Density U p P₀) (hψ : IsRegularEIF U P₀ ψ)
    (hv : IsRegularVelocity U v)
    (hmem : ∀ᶠ t in 𝓝 0, pushforwardLaw P₀ v t ∈ M)
    (hθ : @MeasureTheory.HasPathwiseDerivativeAt _ _ ℝ _ _ M θ P₀ hP.isProbabilityMeasure
      ((innerSL ℝ (hψ.memLp.toLp ψ)).comp
        (@MeasureTheory.semiparametricTangentSpace _ _ M P₀ hP.isProbabilityMeasure).subtypeL)) :
    HasDerivAt (fun t : ℝ ↦ θ (pushforwardLaw P₀ v t))
      (∑ a : 𝒜, ∫ z, inner ℝ (stratumGrad ψ a z) (v a z) ∂(stratumMeasure P₀ a)) 0 := by
  have := hP.isProbabilityMeasure
  have hdqm :
      MeasureTheory.HasModelDQMScoreAt M (pushforwardLaw P₀ v) P₀ (transportScoreLp hP hv) :=
    ⟨hmem, hasDQMScoreAt_pushforwardLaw hP hv⟩
  have hlim := hθ (pushforwardLaw P₀ v) (transportScoreLp hP hv) hdqm
  have hinner : inner ℝ (hψ.memLp.toLp ψ) (transportScoreLp hP hv) =
      ∑ a : 𝒜, ∫ z, inner ℝ (stratumGrad ψ a z) (v a z) ∂(stratumMeasure P₀ a) := by
    rw [L2.inner_def, ← integral_mul_transportScore_eq_sum_stratum hP hψ hv]
    refine integral_congr_ae ?_
    filter_upwards [hψ.memLp.coeFn_toLp, coeFn_transportScoreLp hP hv] with o h1 h2
    simp [h1, h2, mul_comm]
  rw [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, innerSL_apply_apply, hinner] at hlim
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simpa [pushforwardLaw_zero] using hlim

/-- First-order transport derivative $\left.\frac{d}{dt}\theta(P_t)\right|_{t=0} =
\mathbb{E}_{P_0}[\nabla \psi(O) \cdot v(O)]$ for any functional pathwise differentiable on the
nonparametric probability model `MeasureTheory.probMeasureModel`. -/
theorem hasDerivAt_theta_pushforwardLaw {U : (a : 𝒜) → Set (Z a)}
    {p : (a : 𝒜) → Z a → ℝ} {P₀ : Measure ((a : 𝒜) × Z a)}
    {ψ : ((a : 𝒜) × Z a) → ℝ} {v : (a : 𝒜) → Z a → Z a}
    {θ : Measure ((a : 𝒜) × Z a) → ℝ}
    (hP : IsStratifiedC1Density U p P₀) (hψ : IsRegularEIF U P₀ ψ)
    (hv : IsRegularVelocity U v)
    (hθ : @MeasureTheory.HasPathwiseDerivativeAt _ _ ℝ _ _
      (MeasureTheory.probMeasureModel ((a : 𝒜) × Z a)) θ P₀ hP.isProbabilityMeasure
      ((innerSL ℝ (hψ.memLp.toLp ψ)).comp
        (@MeasureTheory.semiparametricTangentSpace _ _
          (MeasureTheory.probMeasureModel ((a : 𝒜) × Z a)) P₀ hP.isProbabilityMeasure).subtypeL)) :
    HasDerivAt (fun t : ℝ ↦ θ (pushforwardLaw P₀ v t))
      (∑ a : 𝒜, ∫ z, inner ℝ (stratumGrad ψ a z) (v a z) ∂(stratumMeasure P₀ a)) 0 :=
  hasDerivAt_theta_pushforwardLaw_of_mem_model hP hψ hv
    (hasModelDQMScoreAt_pushforwardLaw hP hv).1 hθ

/-- Wrapper of `hasDerivAt_theta_pushforwardLaw` for scalar functionals specified via
`MeasureTheory.IsGradientAt` on `EuclideanSpace ℝ (Fin 1)`. -/
theorem hasDerivAt_theta_pushforwardLaw_of_isGradientAt {U : (a : 𝒜) → Set (Z a)}
    {p : (a : 𝒜) → Z a → ℝ} {P₀ : Measure ((a : 𝒜) × Z a)}
    {ψ : ((a : 𝒜) × Z a) → ℝ} {v : (a : 𝒜) → Z a → Z a}
    {θ : Measure ((a : 𝒜) × Z a) → ℝ}
    (hP : IsStratifiedC1Density U p P₀) (hψ : IsRegularEIF U P₀ ψ)
    (hv : IsRegularVelocity U v)
    (hgrad : @MeasureTheory.IsGradientAt _ _ (Fin 1) _
      (MeasureTheory.probMeasureModel ((a : 𝒜) × Z a))
      (fun Q ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ θ Q)) P₀ hP.isProbabilityMeasure
      (fun _ : Fin 1 ↦ hψ.memLp.toLp ψ)) :
    HasDerivAt (fun t : ℝ ↦ θ (pushforwardLaw P₀ v t))
      (∑ a : 𝒜, ∫ z, inner ℝ (stratumGrad ψ a z) (v a z) ∂(stratumMeasure P₀ a)) 0 := by
  have := hP.isProbabilityMeasure
  let eval0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0
  have hcomp := hgrad.2.clm_comp eval0
  have hfun : (fun Q ↦ eval0 (WithLp.toLp 2 (fun _ : Fin 1 ↦ θ Q))) = θ := rfl
  have hop : eval0.comp (MeasureTheory.gradientOperator P₀
      (MeasureTheory.semiparametricTangentSpace
        (MeasureTheory.probMeasureModel ((a : 𝒜) × Z a)) P₀)
      (fun _ : Fin 1 ↦ hψ.memLp.toLp ψ)) =
      (innerSL ℝ (hψ.memLp.toLp ψ)).comp
        (MeasureTheory.semiparametricTangentSpace
          (MeasureTheory.probMeasureModel ((a : 𝒜) × Z a)) P₀).subtypeL := by
    ext g
    rfl
  rw [hfun, hop] at hcomp
  exact hasDerivAt_theta_pushforwardLaw hP hψ hv hcomp

end TransportDerivative

section ConstFiberTransport

variable {𝒜 F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]

/-- Single-fiber spatial gradient $\nabla_z \psi(a, z) \in F$ when all discrete strata share a
common continuous coordinate space $F$. -/
def spatialGrad (ψ : ((_ : 𝒜) × F) → ℝ) (o : (_ : 𝒜) × F) : F :=
  ∇ (fun w ↦ ψ ⟨o.1, w⟩) o.2

/-- Definitional unfolding of `spatialGrad`. -/
lemma spatialGrad_def (ψ : ((_ : 𝒜) × F) → ℝ) (o : (_ : 𝒜) × F) :
    spatialGrad ψ o = ∇ (fun w ↦ ψ ⟨o.1, w⟩) o.2 := rfl

/-- Pointwise evaluation of `spatialGrad` on `⟨a, z⟩`. -/
@[simp, grind =]
theorem spatialGrad_apply (ψ : ((_ : 𝒜) × F) → ℝ) (a : 𝒜) (z : F) :
    spatialGrad ψ ⟨a, z⟩ = ∇ (fun w ↦ ψ ⟨a, w⟩) z := rfl

/-- Single-integral transport derivative $\left.\frac{d}{dt}\theta(P_t)\right|_{t=0} =
\int \langle \nabla_z \psi(o), v(o) \rangle \, \mathrm{d}P_0(o)$ for uniform continuous fibers. -/
theorem hasDerivAt_theta_pushforwardLaw_constFiber [Fintype 𝒜] [MeasurableSpace F] [BorelSpace F]
    {U : 𝒜 → Set F} {p : 𝒜 → F → ℝ} {P₀ : Measure ((_ : 𝒜) × F)}
    {ψ : ((_ : 𝒜) × F) → ℝ} {v : 𝒜 → F → F}
    {θ : Measure ((_ : 𝒜) × F) → ℝ}
    (hP : IsStratifiedC1Density U p P₀) (hψ : IsRegularEIF U P₀ ψ)
    (hv : IsRegularVelocity U v)
    (hθ : @MeasureTheory.HasPathwiseDerivativeAt _ _ ℝ _ _
      (MeasureTheory.probMeasureModel ((_ : 𝒜) × F)) θ P₀ hP.isProbabilityMeasure
      ((innerSL ℝ (hψ.memLp.toLp ψ)).comp
        (@MeasureTheory.semiparametricTangentSpace _ _
          (MeasureTheory.probMeasureModel ((_ : 𝒜) × F)) P₀ hP.isProbabilityMeasure).subtypeL)) :
    HasDerivAt (fun t : ℝ ↦ θ (pushforwardLaw P₀ v t))
      (∫ o, inner ℝ (spatialGrad ψ o) (v o.1 o.2) ∂P₀) 0 := by
  have := hP.isProbabilityMeasure
  have hgrad_meas : Measurable (spatialGrad ψ) :=
    measurable_from_sigma fun a ↦ TauCeti.measurable_gradient (fun w ↦ ψ ⟨a, w⟩)
  have hv_meas : Measurable (fun o : (_ : 𝒜) × F ↦ v o.1 o.2) :=
    measurable_from_sigma fun a ↦ (hv.contDiff a).continuous.measurable
  have hgrad_lp : MemLp (spatialGrad ψ) 2 P₀ := by
    rw [hP.measure_eq]
    have hsum : ∀ s : Finset 𝒜, MemLp (spatialGrad ψ) 2
        (∑ a ∈ s, ((volume.restrict (U a)).withDensity
          (fun z ↦ ENNReal.ofReal (p a z))).map (Sigma.mk a)) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s has ih =>
        rw [Finset.sum_insert has, memLp_add_measure]
        refine ⟨?_, ih⟩
        rw [(measurableEmbedding_sigmaMk a).memLp_map_measure_iff, ← hP.stratumMeasure_eq a]
        exact hψ.memLp_stratumGrad a
    exact hsum Finset.univ
  have hv_lp : MemLp (fun o : (_ : 𝒜) × F ↦ v o.1 o.2) 2 P₀ := by
    have hb (a : 𝒜) : ∃ C ≥ 0, ∀ z : F, ‖v a z‖ ≤ C := by
      obtain ⟨C₀, hC₀⟩ :=
        (hv.contDiff a).continuous.norm.bddAbove_range_of_hasCompactSupport
          (hv.hasCompactSupport a).norm
      exact ⟨max C₀ 0, le_max_right _ _, fun z ↦ (hC₀ ⟨z, rfl⟩).trans (le_max_left _ _)⟩
    choose C hC0 hC using hb
    refine MemLp.of_bound hv_meas.aestronglyMeasurable (∑ a : 𝒜, C a)
      (Eventually.of_forall fun ⟨a, z⟩ ↦ (hC a z).trans ?_)
    exact Finset.single_le_sum (fun b _ ↦ hC0 b) (Finset.mem_univ a)
  have hint_inner :
      Integrable (fun o : (_ : 𝒜) × F ↦ inner ℝ (spatialGrad ψ o) (v o.1 o.2)) P₀ := by
    refine (L2.integrable_inner hgrad_lp.toLp hv_lp.toLp).congr ?_
    filter_upwards [hgrad_lp.coeFn_toLp, hv_lp.coeFn_toLp] with o h1 h2
    rw [h1, h2]
  have heq : (∑ a : 𝒜, ∫ z, inner ℝ (stratumGrad ψ a z) (v a z) ∂(stratumMeasure P₀ a)) =
      ∫ o, inner ℝ (spatialGrad ψ o) (v o.1 o.2) ∂P₀ :=
    (hP.integral_eq_sum_stratum hint_inner).symm
  rw [← heq]
  exact hasDerivAt_theta_pushforwardLaw hP hψ hv hθ

end ConstFiberTransport

section BoundaryCounterexample

/-- Boundary-flux counterexample showing that the boundary vanishing condition in
`IsRegularVelocity` is essential: on $U = (0, 1) \subseteq \mathbb{R}$ with uniform density
$p = \mathbf{1}_{(0, 1)}$, constant velocity $v \equiv 1$, and zero-mean influence function
$\psi(z) = z - 1/2$, the continuity-equation score vanishes throughout $(0, 1)$ while
$\int_0^1 \psi'(z) v(z) p(z) \, \mathrm{d}z = 1 \neq 0$ due to boundary mass flux at $\{0, 1\}$. -/
theorem exists_boundary_flux_counterexample :
    ∃ (U : Unit → Set ℝ) (p : Unit → ℝ → ℝ) (P₀ : Measure ((_ : Unit) × ℝ))
      (ψ : ((_ : Unit) × ℝ) → ℝ) (v : Unit → ℝ → ℝ),
      IsStratifiedC1Density U p P₀ ∧
      IsRegularEIF U P₀ ψ ∧
      ContDiff ℝ 1 (v ()) ∧
      (∀ z ∈ U (), transportScore p v ⟨(), z⟩ = 0) ∧
      ∫ o, ψ o * transportScore p v o ∂P₀ = 0 ∧
      (∑ a : Unit, ∫ z in U a, inner ℝ (∇ (fun w ↦ ψ ⟨a, w⟩) z) (v a z) * p a z ∂volume) = 1 := by
  let U : Unit → Set ℝ := fun _ ↦ Ioo (0 : ℝ) 1
  let p : Unit → ℝ → ℝ := fun _ ↦ (Ioo (0 : ℝ) 1).indicator (fun _ ↦ 1)
  let μ₀ : Measure ℝ := (volume.restrict (Ioo (0 : ℝ) 1)).withDensity
    (fun z ↦ ENNReal.ofReal (p () z))
  let P₀ : Measure ((_ : Unit) × ℝ) := ∑ a : Unit, μ₀.map (Sigma.mk a)
  let ψ : ((_ : Unit) × ℝ) → ℝ := fun o ↦ o.2 - 1 / 2
  let v : Unit → ℝ → ℝ := fun _ _ ↦ 1
  have hwd_eq : (volume : Measure ℝ).withDensity (fun z ↦ ENNReal.ofReal (p () z)) =
      volume.restrict (Ioo (0 : ℝ) 1) := by
    ext s hs
    rw [withDensity_apply _ hs, Measure.restrict_apply hs]
    have h1 : ∀ z ∈ s, ENNReal.ofReal (p () z) = (Ioo (0 : ℝ) 1).indicator 1 z := fun z _ ↦ by
      by_cases hz : z ∈ Ioo (0 : ℝ) 1
      · simp [p, hz]
      · simp [p, hz]
    rw [setLIntegral_congr_fun hs h1, lintegral_indicator_one measurableSet_Ioo,
      Measure.restrict_apply measurableSet_Ioo, Set.inter_comm]
  have hμ₀_eq : μ₀ = volume.restrict (Ioo (0 : ℝ) 1) := by
    ext s hs
    rw [withDensity_apply _ hs, Measure.restrict_restrict hs, Set.inter_comm s (Ioo (0 : ℝ) 1)]
    have h1 : ∀ z ∈ Ioo (0 : ℝ) 1 ∩ s, ENNReal.ofReal (p () z) = 1 := fun z hz ↦ by
      simp [p, hz.1]
    rw [setLIntegral_congr_fun (measurableSet_Ioo.inter hs) h1, setLIntegral_one,
      Measure.restrict_apply hs, Set.inter_comm]
  have hP₀_prob : IsProbabilityMeasure P₀ := by
    refine ⟨?_⟩
    simp only [P₀, Fintype.univ_punit, Finset.sum_singleton,
      Measure.map_apply (measurableEmbedding_sigmaMk ()).measurable MeasurableSet.univ,
      preimage_univ, hμ₀_eq, Measure.restrict_apply_univ, Real.volume_Ioo]
    norm_num
  have hP : IsStratifiedC1Density U p P₀ := by
    refine ⟨fun _ ↦ isOpen_Ioo, fun _ z hz ↦ ?_, fun _ z hz ↦ ?_, fun _ ↦ ?_, rfl, hP₀_prob⟩
    · have hz' : z ∈ Ioo (0 : ℝ) 1 := hz
      simp [p, hz']
    · have hz' : z ∉ Ioo (0 : ℝ) 1 := hz
      simp [p, hz']
    · refine (contDiffOn_const (c := (1 : ℝ))).congr fun z hz ↦ ?_
      have hz' : z ∈ Ioo (0 : ℝ) 1 := hz
      change (Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) z = 1
      rw [Set.indicator_of_mem hz']
  have hψ_meas : Measurable ψ :=
    measurable_from_sigma fun _ ↦ (continuous_id.sub continuous_const).measurable
  have hψ_lp : MemLp ψ 2 P₀ := by
    refine MemLp.of_bound hψ_meas.aestronglyMeasurable (3 / 2) ?_
    have hae : ∀ᵐ o ∂P₀, o.2 ∈ Ioo (0 : ℝ) 1 := by
      rw [ae_iff, show {o : (_ : Unit) × ℝ | o.2 ∉ Ioo (0 : ℝ) 1} =
          (Sigma.mk () '' Ioo (0 : ℝ) 1)ᶜ by ext ⟨⟨⟩, z⟩; simp]
      simp [P₀, Measure.map_apply (measurableEmbedding_sigmaMk ()).measurable
          ((measurableEmbedding_sigmaMk ()).measurableSet_image' measurableSet_Ioo).compl,
        Set.preimage_compl, Set.preimage_image_eq _ (measurableEmbedding_sigmaMk ()).injective,
        hμ₀_eq]
    filter_upwards [hae] with ⟨⟨⟩, z⟩ hz
    rw [Real.norm_eq_abs]
    have hz' : z ∈ Ioo (0 : ℝ) 1 := hz
    change |z - 1 / 2| ≤ 3 / 2
    exact abs_le.mpr ⟨by linarith [hz'.1], by linarith [hz'.2]⟩
  have hψ_mean : ∫ o, ψ o ∂P₀ = 0 := by
    rw [hP.integral_eq_sum_stratum (hψ_lp.integrable one_le_two),
      Fintype.univ_punit, Finset.sum_singleton, hP.stratumMeasure_eq (),
      hP.restrict_withDensity_eq (), hwd_eq, restrict_Ioo_eq_restrict_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one]
    have hd : ∀ x ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2 - t / 2) (x - 1 / 2) x := fun x _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x := by
        simpa using (hasDerivAt_pow 2 x).div_const 2
      have h2 : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2) x := by
        simpa using (hasDerivAt_id x).div_const 2
      exact h1.sub h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_id.sub continuous_const).intervalIntegrable 0 1)]
    norm_num
  have hgrad_ψ (z : ℝ) : stratumGrad ψ () z = 1 := by
    rw [stratumGrad_apply]
    have hg : HasGradientAt (fun w : ℝ ↦ w - 1 / 2) 1 z := by
      rw [hasGradientAt_iff_hasFDerivAt]
      refine ((hasFDerivAt_id z).sub (hasFDerivAt_const (1 / 2 : ℝ) z)).congr_fderiv ?_
      ext
      simp
    exact hg.gradient
  have hψ_reg : IsRegularEIF U P₀ ψ := by
    refine ⟨hψ_lp, hψ_mean,
      fun _ ↦ (contDiff_id.sub contDiff_const).contDiffOn, fun ⟨⟩ ↦ ?_⟩
    have : IsProbabilityMeasure (stratumMeasure P₀ ()) := by
      rw [hP.stratumMeasure_eq (), hP.restrict_withDensity_eq (), hwd_eq]
      refine ⟨?_⟩
      rw [Measure.restrict_apply_univ, Real.volume_Ioo]
      norm_num
    have hconst : stratumGrad ψ () = fun _ ↦ (1 : ℝ) := funext hgrad_ψ
    rw [hconst]
    exact memLp_const 1
  have hscore_zero : ∀ z ∈ U (), transportScore p v ⟨(), z⟩ = 0 := by
    intro z hz
    rw [transportScore_mk]
    have hev : (fun w : ℝ ↦ p () w • v () w) =ᶠ[𝓝 z] fun _ ↦ (1 : ℝ) := by
      filter_upwards [isOpen_Ioo.mem_nhds hz] with w hw
      simp [p, v, hw]
    rw [spatialDiv_def, hev.fderiv_eq]
    simp
  have hint_zero : ∫ o, ψ o * transportScore p v o ∂P₀ = 0 := by
    have hae : (fun o : (_ : Unit) × ℝ ↦ ψ o * transportScore p v o) =ᵐ[P₀] 0 := by
      have hae_mem : ∀ᵐ o ∂P₀, o.2 ∈ Ioo (0 : ℝ) 1 := by
        rw [ae_iff, show {o : (_ : Unit) × ℝ | o.2 ∉ Ioo (0 : ℝ) 1} =
            (Sigma.mk () '' Ioo (0 : ℝ) 1)ᶜ by ext ⟨⟨⟩, z⟩; simp]
        simp [P₀, Measure.map_apply (measurableEmbedding_sigmaMk ()).measurable
            ((measurableEmbedding_sigmaMk ()).measurableSet_image' measurableSet_Ioo).compl,
          Set.preimage_compl, Set.preimage_image_eq _ (measurableEmbedding_sigmaMk ()).injective,
          hμ₀_eq]
      filter_upwards [hae_mem] with ⟨⟨⟩, z⟩ hz
      simp [hscore_zero z hz]
    rw [integral_congr_ae hae]
    exact integral_zero (α := (_ : Unit) × ℝ) (G := ℝ)
  have hrhs_one : (∑ a : Unit, ∫ z in U a,
      inner ℝ (∇ (fun w ↦ ψ ⟨a, w⟩) z) (v a z) * p a z ∂volume) = 1 := by
    simp only [Fintype.univ_punit, Finset.sum_singleton]
    have hcongr : EqOn (fun z : ℝ ↦ inner ℝ (∇ (fun w ↦ ψ ⟨(), w⟩) z) (v () z) * p () z)
        (fun _ ↦ (1 : ℝ)) (U ()) := fun z hz ↦ by
      have hg : ∇ (fun w ↦ ψ ⟨(), w⟩) z = 1 := hgrad_ψ z
      have hz' : z ∈ Ioo (0 : ℝ) 1 := hz
      simp [hg, v, p, hz']
    rw [setIntegral_congr_fun isOpen_Ioo.measurableSet hcongr, setIntegral_const,
      Real.volume_real_Ioo]
    norm_num
  exact ⟨U, p, P₀, ψ, v, hP, hψ_reg, contDiff_const, hscore_zero, hint_zero, hrhs_one⟩

end BoundaryCounterexample

section TwoStratumNonVacuity

/-- Continuous coordinate fiber `Z a` for a two-stratum observation space over `Bool` with distinct
fiber dimensions across strata (`ℝ` on `false` and `WithLp 2 (ℝ × ℝ)` on `true`). -/
def twoStratumFiber : Bool → Type | false => ℝ | true => WithLp 2 (ℝ × ℝ)

/-- Stratum `false` of `twoStratumFiber` is `ℝ`. -/
lemma twoStratumFiber_false : twoStratumFiber false = ℝ := rfl

/-- Stratum `true` of `twoStratumFiber` is `WithLp 2 (ℝ × ℝ)`. -/
lemma twoStratumFiber_true : twoStratumFiber true = WithLp 2 (ℝ × ℝ) := rfl

/-- Normed additive group structure on each stratum of `twoStratumFiber`. -/
scoped instance instNormedAddCommGroupTwoStratumFiber :
    (a : Bool) → NormedAddCommGroup (twoStratumFiber a)
  | false => inferInstanceAs (NormedAddCommGroup ℝ)
  | true => inferInstanceAs (NormedAddCommGroup (WithLp 2 (ℝ × ℝ)))

/-- Real inner-product space structure on each stratum of `twoStratumFiber`. -/
scoped instance instInnerProductSpaceTwoStratumFiber :
    (a : Bool) → InnerProductSpace ℝ (twoStratumFiber a)
  | false => inferInstanceAs (InnerProductSpace ℝ ℝ)
  | true => inferInstanceAs (InnerProductSpace ℝ (WithLp 2 (ℝ × ℝ)))

/-- Finite-dimensionality of each stratum of `twoStratumFiber`. -/
scoped instance instFiniteDimensionalTwoStratumFiber :
    (a : Bool) → FiniteDimensional ℝ (twoStratumFiber a)
  | false => inferInstanceAs (FiniteDimensional ℝ ℝ)
  | true => inferInstanceAs (FiniteDimensional ℝ (WithLp 2 (ℝ × ℝ)))

/-- Measurable space structure on each stratum of `twoStratumFiber`. -/
scoped instance instMeasurableSpaceTwoStratumFiber :
    (a : Bool) → MeasurableSpace (twoStratumFiber a)
  | false => inferInstanceAs (MeasurableSpace ℝ)
  | true => inferInstanceAs (MeasurableSpace (WithLp 2 (ℝ × ℝ)))

/-- Borel measurable space compatibility on each stratum of `twoStratumFiber`. -/
scoped instance instBorelSpaceTwoStratumFiber :
    (a : Bool) → BorelSpace (twoStratumFiber a)
  | false => inferInstanceAs (BorelSpace ℝ)
  | true => inferInstanceAs (BorelSpace (WithLp 2 (ℝ × ℝ)))

/-- Stratum `false` of `twoStratumFiber` has real dimension `1`. -/
theorem finrank_twoStratumFiber_false : Module.finrank ℝ (twoStratumFiber false) = 1 :=
  Module.finrank_self ℝ

/-- Stratum `true` of `twoStratumFiber` has real dimension `2`. -/
theorem finrank_twoStratumFiber_true : Module.finrank ℝ (twoStratumFiber true) = 2 := by
  change Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) = 2
  rw [(WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).finrank_eq, Module.finrank_prod, Module.finrank_self]

private lemma restrict_withDensity_half_indicator {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {S : Set α} (hS : MeasurableSet S) :
    (μ.restrict S).withDensity
      (fun z ↦ ENNReal.ofReal (S.indicator (fun _ ↦ (1 / 2 : ℝ)) z)) =
      ENNReal.ofReal (1 / 2) • μ.restrict S := by
  ext t ht
  rw [withDensity_apply _ ht, Measure.restrict_restrict ht, Set.inter_comm t S]
  have hcongr : ∀ z ∈ S ∩ t,
      ENNReal.ofReal (S.indicator (fun _ ↦ (1 / 2 : ℝ)) z) = ENNReal.ofReal (1 / 2) :=
    fun _ hz ↦ by simp [hz.1]
  rw [setLIntegral_congr_fun (hS.inter ht) hcongr, lintegral_const, Measure.restrict_apply_univ,
    Set.inter_comm S t, ← Measure.restrict_apply ht, smul_apply, smul_eq_mul]

/-- Joint multi-stratum non-vacuity witness on `Bool` with distinct continuous fiber dimensions
(`1` on `false` and `2` on `true`), simultaneously satisfying `IsStratifiedC1Density`,
`IsRegularEIF`, `IsRegularVelocity` with nonzero velocity on both strata,
`MeasureTheory.HasPathwiseDerivativeAt`, and `HasDerivAt` of `t ↦ θ (pushforwardLaw P₀ v t)` at
`t = 0` with strictly positive derivative. -/
theorem exists_two_stratum_transport_derivative_pos :
    Module.finrank ℝ (twoStratumFiber false) = 1 ∧ Module.finrank ℝ (twoStratumFiber true) = 2 ∧
    ∃ (U : (a : Bool) → Set (twoStratumFiber a)) (p : (a : Bool) → twoStratumFiber a → ℝ)
      (P₀ : Measure ((a : Bool) × twoStratumFiber a)) (ψ : ((a : Bool) × twoStratumFiber a) → ℝ)
      (v : (a : Bool) → twoStratumFiber a → twoStratumFiber a)
      (θ : Measure ((a : Bool) × twoStratumFiber a) → ℝ) (d : ℝ),
      ∃ (hP : IsStratifiedC1Density U p P₀) (hψ : IsRegularEIF U P₀ ψ),
        IsRegularVelocity U v ∧ v false ≠ 0 ∧ v true ≠ 0 ∧
        @MeasureTheory.HasPathwiseDerivativeAt _ _ ℝ _ _
          (MeasureTheory.probMeasureModel ((a : Bool) × twoStratumFiber a)) θ P₀
          hP.isProbabilityMeasure ((innerSL ℝ (hψ.memLp.toLp ψ)).comp
            (@MeasureTheory.semiparametricTangentSpace _ _
              (MeasureTheory.probMeasureModel ((a : Bool) × twoStratumFiber a))
              P₀ hP.isProbabilityMeasure).subtypeL) ∧
        0 < d ∧ HasDerivAt (fun t : ℝ ↦ θ (pushforwardLaw P₀ v t)) d 0 := by
  refine ⟨finrank_twoStratumFiber_false, finrank_twoStratumFiber_true, ?_⟩
  let I01 : Set ℝ := Ioo (0 : ℝ) 1
  let U₂ : Set (WithLp 2 (ℝ × ℝ)) := WithLp.ofLp ⁻¹' (I01 ×ˢ I01)
  let U : (a : Bool) → Set (twoStratumFiber a) := fun a ↦ match a with | false => I01 | true => U₂
  let p : (a : Bool) → twoStratumFiber a → ℝ := fun a ↦ match a with
    | false => I01.indicator (fun _ ↦ (1 / 2 : ℝ)) | true => U₂.indicator (fun _ ↦ (1 / 2 : ℝ))
  let P₀ : Measure ((a : Bool) × twoStratumFiber a) := ∑ a : Bool,
    ((volume.restrict (U a)).withDensity (fun z ↦ ENNReal.ofReal (p a z))).map (Sigma.mk a)
  have hU₂_open : IsOpen U₂ :=
    (isOpen_Ioo.prod isOpen_Ioo).preimage (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).continuous
  have hU₂_meas : MeasurableSet U₂ := hU₂_open.measurableSet
  have hvol_U₂ : (volume : Measure (WithLp 2 (ℝ × ℝ))) U₂ = 1 := by
    rw [show U₂ = (@WithLp.ofLp 2 (ℝ × ℝ)) ⁻¹' (I01 ×ˢ I01) from rfl,
      ← Measure.map_apply (WithLp.measurable_ofLp 2 (ℝ × ℝ))
        (measurableSet_Ioo.prod measurableSet_Ioo),
      (WithLp.volume_preserving_ofLp ℝ ℝ).map_eq, Measure.volume_eq_prod,
      Measure.prod_prod, Real.volume_Ioo]
    norm_num [I01]
  have hP₀_prob : IsProbabilityMeasure P₀ := ⟨by
    change (∑ a : Bool, ((volume.restrict (U a)).withDensity
      (fun z ↦ ENNReal.ofReal (p a z))).map (Sigma.mk a)) univ = 1
    rw [Fintype.sum_bool, add_apply,
      Measure.map_apply (measurableEmbedding_sigmaMk true).measurable MeasurableSet.univ,
      Measure.map_apply (measurableEmbedding_sigmaMk false).measurable MeasurableSet.univ,
      preimage_univ, preimage_univ]
    change ((volume.restrict U₂).withDensity
        (fun z ↦ ENNReal.ofReal (U₂.indicator (fun _ ↦ (1 / 2 : ℝ)) z))) univ +
      ((volume.restrict I01).withDensity
        (fun z ↦ ENNReal.ofReal (I01.indicator (fun _ ↦ (1 / 2 : ℝ)) z))) univ = 1
    rw [restrict_withDensity_half_indicator volume hU₂_meas,
      restrict_withDensity_half_indicator volume measurableSet_Ioo,
      smul_apply, smul_apply, Measure.restrict_apply_univ, Measure.restrict_apply_univ,
      hvol_U₂, Real.volume_Ioo]
    simp only [smul_eq_mul, sub_zero, ENNReal.ofReal_one, mul_one,
      ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num⟩
  have hP : IsStratifiedC1Density U p P₀ := by
    refine ⟨fun a ↦ ?_, ?_, fun a z hz ↦ ?_, fun a ↦ ?_, rfl, hP₀_prob⟩
    · cases a <;> [exact (isOpen_Ioo : IsOpen I01); exact hU₂_open]
    · intro a; cases a <;> intro z hz
      · exact lt_of_lt_of_eq (by norm_num) (Set.indicator_of_mem (s := I01) hz _).symm
      · exact lt_of_lt_of_eq (by norm_num) (Set.indicator_of_mem (s := U₂) hz _).symm
    · cases a <;> exact Set.indicator_of_notMem hz _
    · cases a <;> exact (contDiffOn_const (c := (1 / 2 : ℝ))).congr fun _ hz ↦
        Set.indicator_of_mem hz _
  have hhalf_I01 : (1 / 2 : ℝ) ∈ I01 := by simp [I01]; norm_num
  obtain ⟨b, hb_smooth, hb_range, hb_one, hb_cpt, hb_sub⟩ :=
    (isCompact_singleton (x := (1 / 2 : ℝ))).exists_contDiff_cutoff isOpen_Ioo
      (singleton_subset_iff.mpr hhalf_I01)
  let g : ℝ → ℝ := fun x ↦ b x * x
  have hg_c1 : ContDiff ℝ 1 g := (hb_smooth.mul contDiff_id).of_le (by simp)
  have hg_bdd (x : ℝ) : |g x| ≤ 1 := by
    by_cases hx : x ∈ I01
    · obtain ⟨hb0, hb1⟩ := hb_range (mem_range_self x)
      rw [abs_of_nonneg (mul_nonneg hb0 hx.1.le)]; nlinarith [hx.2]
    · simp [g, image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hb_sub hm)]
  let W₁ : Set ℝ := interior (b ⁻¹' {1}) ∩ I01
  have hW₁_open : IsOpen W₁ := isOpen_interior.inter isOpen_Ioo
  have hW₁_half : (1 / 2 : ℝ) ∈ W₁ := ⟨hb_one (mem_singleton _), hhalf_I01⟩
  obtain ⟨χ₁, hχ₁_smooth, hχ₁_range, hχ₁_one, hχ₁_cpt, hχ₁_sub⟩ :=
    (isCompact_singleton (x := (1 / 2 : ℝ))).exists_contDiff_cutoff hW₁_open
      (singleton_subset_iff.mpr hW₁_half)
  let π₁ : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ := WithLp.fstL 2 ℝ ℝ ℝ
  let W₂ : Set (WithLp 2 (ℝ × ℝ)) := WithLp.ofLp ⁻¹' (W₁ ×ˢ I01)
  have hW₂_open : IsOpen W₂ :=
    (hW₁_open.prod isOpen_Ioo).preimage (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).continuous
  let y₀ : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (1 / 2, 1 / 2)
  let e₁ : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (-1, 0)
  obtain ⟨χ₂, hχ₂_smooth, hχ₂_range, hχ₂_one, hχ₂_cpt, hχ₂_sub⟩ :=
    (isCompact_singleton (x := y₀)).exists_contDiff_cutoff hW₂_open
      (singleton_subset_iff.mpr ⟨hW₁_half, hhalf_I01⟩)
  let ψ : ((a : Bool) × twoStratumFiber a) → ℝ := fun o ↦ match o with
    | ⟨false, x⟩ => g x | ⟨true, y⟩ => -g (π₁ y)
  let v : (a : Bool) → twoStratumFiber a → twoStratumFiber a := fun a ↦ match a with
    | false => χ₁ | true => fun y ↦ χ₂ y • e₁
  have hψ_meas : Measurable ψ := measurable_from_sigma fun a ↦ by
    cases a; · exact hg_c1.continuous.measurable
    · exact (hg_c1.continuous.comp π₁.continuous).neg.measurable
  have hψ_bdd (o : (a : Bool) × twoStratumFiber a) : |ψ o| ≤ 1 := by
    rcases o with ⟨false | true, z⟩ <;> [exact hg_bdd z; simpa [ψ] using hg_bdd (π₁ z)]
  have := hP.isProbabilityMeasure
  have hψ_lp : MemLp ψ 2 P₀ := MemLp.of_bound hψ_meas.aestronglyMeasurable 1
    (Eventually.of_forall fun o ↦ by rw [Real.norm_eq_abs]; exact hψ_bdd o)
  have hμ_false : stratumMeasure P₀ false = ENNReal.ofReal (1 / 2) • volume.restrict I01 :=
    (hP.stratumMeasure_eq false).trans
      (restrict_withDensity_half_indicator volume (measurableSet_Ioo : MeasurableSet I01))
  have hμ_true : stratumMeasure P₀ true = ENNReal.ofReal (1 / 2) • volume.restrict U₂ :=
    (hP.stratumMeasure_eq true).trans (restrict_withDensity_half_indicator volume hU₂_meas)
  have hψ_mean : ∫ o, ψ o ∂P₀ = 0 := by
    rw [hP.integral_eq_sum_stratum (hψ_lp.integrable one_le_two), Fintype.sum_bool,
      hμ_true, hμ_false]
    change ∫ y, (-g (π₁ y)) ∂(ENNReal.ofReal (1 / 2) • volume.restrict U₂) +
      ∫ x, g x ∂(ENNReal.ofReal (1 / 2) • volume.restrict I01) = 0
    rw [integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    let e : WithLp 2 (ℝ × ℝ) ≃ᵐ ℝ × ℝ := (MeasurableEquiv.toLp 2 (ℝ × ℝ)).symm
    have h1 : ∫ y in U₂, (-g (π₁ y)) ∂(volume : Measure (WithLp 2 (ℝ × ℝ))) =
        ∫ y in e ⁻¹' (I01 ×ˢ I01), (-g (e y).1 * (1 : ℝ)) ∂volume :=
      setIntegral_congr_fun hU₂_meas fun y _ ↦ by simp [e, π₁]
    rw [h1, (WithLp.volume_preserving_symm_measurableEquiv_toLp_prod ℝ ℝ).setIntegral_preimage_emb
      e.measurableEmbedding (fun q : ℝ × ℝ ↦ -g q.1 * (1 : ℝ)) (I01 ×ˢ I01),
      Measure.volume_eq_prod, setIntegral_prod_mul (fun x ↦ -g x) (fun _ ↦ (1 : ℝ)) I01 I01,
      setIntegral_const, Real.volume_real_Ioo, integral_neg]
    simp [I01, smul_eq_mul]
  obtain ⟨Mg, -, -, hgrad_g_le⟩ := hg_c1.exists_abs_le_and_norm_gradient_le hb_cpt.mul_right
  have hψ_reg : IsRegularEIF U P₀ ψ := by
    refine ⟨hψ_lp, hψ_mean, fun a ↦ ?_, fun a ↦ ?_⟩
    · cases a <;> [exact hg_c1.contDiffOn; exact (hg_c1.comp π₁.contDiff).neg.contDiffOn]
    · have : IsFiniteMeasure (stratumMeasure P₀ a) := ⟨by
        rw [stratumMeasure_def, Measure.comap_apply _ (measurableEmbedding_sigmaMk a).injective
          (fun _ ht ↦ (measurableEmbedding_sigmaMk a).measurableSet_image' ht) _ MeasurableSet.univ]
        exact (measure_mono (subset_univ _)).trans_lt (measure_lt_top P₀ univ)⟩
      cases a
      · exact MemLp.of_bound
          (TauCeti.measurable_gradient (fun w ↦ ψ ⟨false, w⟩)).aestronglyMeasurable Mg
          (Eventually.of_forall fun x ↦ hgrad_g_le x)
      · refine MemLp.of_bound
          (TauCeti.measurable_gradient (fun w ↦ ψ ⟨true, w⟩)).aestronglyMeasurable (Mg * ‖π₁‖)
          (Eventually.of_forall fun y ↦ ?_)
        rw [stratumGrad_apply, _root_.gradient, LinearIsometryEquiv.norm_map]
        have hfd : fderiv ℝ (fun w : WithLp 2 (ℝ × ℝ) ↦ -g (π₁ w)) y =
            -((fderiv ℝ g (π₁ y)).comp π₁) :=
          (((hg_c1.differentiable one_ne_zero (π₁ y)).hasFDerivAt.comp y π₁.hasFDerivAt).neg).fderiv
        change ‖fderiv ℝ (fun w : WithLp 2 (ℝ × ℝ) ↦ -g (π₁ w)) y‖ ≤ Mg * ‖π₁‖
        rw [hfd, norm_neg]
        have hfg : ‖fderiv ℝ g (π₁ y)‖ = ‖∇ g (π₁ y)‖ := by
          rw [_root_.gradient, LinearIsometryEquiv.norm_map]
        exact ((fderiv ℝ g (π₁ y)).opNorm_comp_le π₁).trans
          (by rw [hfg]; exact mul_le_mul_of_nonneg_right (hgrad_g_le (π₁ y)) (norm_nonneg π₁))
  have hv_reg : IsRegularVelocity U v := ⟨fun a ↦ by
    cases a <;>
      [exact hχ₁_smooth.of_le (by simp); exact (hχ₂_smooth.of_le (by simp)).smul contDiff_const],
    fun a ↦ by cases a <;> [exact hχ₁_cpt; exact hχ₂_cpt.smul_right], fun a ↦ by
      cases a; · exact hχ₁_sub.trans inter_subset_right
      · exact (tsupport_smul_subset_left χ₂ _).trans
          (hχ₂_sub.trans (preimage_mono (prod_mono_left inter_subset_right)))⟩
  have hv_false_ne : v false ≠ 0 := fun h0 ↦ by
    have h1 : χ₁ (1 / 2) = 1 := interior_subset (hχ₁_one (mem_singleton _))
    have h2 : χ₁ (1 / 2) = 0 := congr_fun h0 (1 / 2); linarith
  have hv_true_ne : v true ≠ 0 := fun h0 ↦ by
    have h1 : χ₂ y₀ = 1 := interior_subset (hχ₂_one (mem_singleton _))
    have h2 : (WithLp.ofLp (χ₂ y₀ • e₁)).1 = 0 :=
      congrArg (fun z : WithLp 2 (ℝ × ℝ) ↦ (WithLp.ofLp z).1) (congr_fun h0 y₀)
    rw [h1, one_smul] at h2; simp [e₁] at h2
  have hinner_false_aux (xr : ℝ) : inner ℝ (∇ g xr) (χ₁ xr) = χ₁ xr := by
    by_cases hx : xr ∈ W₁
    · have heq : g =ᶠ[𝓝 xr] fun w : ℝ ↦ w := by
        filter_upwards [isOpen_interior.mem_nhds hx.1] with w hw
        have hbw : b w = 1 := interior_subset hw; simp [g, hbw]
      rw [_root_.gradient, InnerProductSpace.toDual_symm_apply, heq.fderiv_eq, fderiv_fun_id]; rfl
    · rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hχ₁_sub hm), inner_zero_right]
  have hinner_false (x : twoStratumFiber false) :
      inner ℝ (stratumGrad ψ false x) (v false x) = χ₁ x := hinner_false_aux x
  have hinner_true_aux (yr : WithLp 2 (ℝ × ℝ)) :
      inner ℝ (∇ (fun w : WithLp 2 (ℝ × ℝ) ↦ -g (π₁ w)) yr) (χ₂ yr • e₁) = χ₂ yr := by
    by_cases hy : yr ∈ W₂
    · have heq : (fun w : WithLp 2 (ℝ × ℝ) ↦ -g (π₁ w)) =ᶠ[𝓝 yr]
          ((-π₁ : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ) : WithLp 2 (ℝ × ℝ) → ℝ) := by
        filter_upwards [(isOpen_interior.preimage π₁.continuous).mem_nhds hy.1.1] with w hw
        have hbw : b (π₁ w) = 1 := interior_subset hw; simp [g, hbw]
      rw [_root_.gradient, InnerProductSpace.toDual_symm_apply, heq.fderiv_eq, (-π₁).fderiv]
      simp [π₁, e₁]
    · rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hy (hχ₂_sub hm), zero_smul, inner_zero_right]
  have hinner_true (y : twoStratumFiber true) :
      inner ℝ (stratumGrad ψ true y) (v true y) = χ₂ y := hinner_true_aux y
  let d : ℝ := ∑ a : Bool, ∫ z, inner ℝ (stratumGrad ψ a z) (v a z) ∂(stratumMeasure P₀ a)
  have hd_pos : 0 < d := by
    have hd_eq : d = ∫ y, χ₂ y ∂(stratumMeasure P₀ true) +
        ∫ x, χ₁ x ∂(stratumMeasure P₀ false) := by
      simp only [d, Fintype.sum_bool, hinner_true, hinner_false]
    have hint_true_nonneg : 0 ≤ ∫ y, χ₂ y ∂(stratumMeasure P₀ true) :=
      integral_nonneg fun y ↦ (hχ₂_range (mem_range_self y)).1
    have hint_false_pos : 0 < ∫ x, χ₁ x ∂(stratumMeasure P₀ false) := by
      rw [hμ_false]
      change 0 < ∫ x : ℝ, χ₁ x ∂(ENNReal.ofReal (1 / 2) • volume.restrict I01)
      rw [integral_smul_measure, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2), smul_eq_mul]
      refine mul_pos (by norm_num) ?_
      let V₁ : Set ℝ := interior (χ₁ ⁻¹' {1}) ∩ I01
      have hV₁_open : IsOpen V₁ := isOpen_interior.inter isOpen_Ioo
      have hV₁_pos : 0 < volume V₁ :=
        hV₁_open.measure_pos volume ⟨1 / 2, hχ₁_one (mem_singleton _), hhalf_I01⟩
      have hV₁_lt : volume V₁ < ⊤ := (measure_mono inter_subset_right).trans_lt
        (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
      have hle : ∫ x in V₁, χ₁ x ∂volume ≤ ∫ x in I01, χ₁ x ∂volume := setIntegral_mono_set
        (hχ₁_smooth.continuous.integrable_of_hasCompactSupport hχ₁_cpt).integrableOn
        (Eventually.of_forall fun x ↦ (hχ₁_range (mem_range_self x)).1)
        (Eventually.of_forall fun _ hx ↦ hx.2)
      have hV₁_int : ∫ x in V₁, χ₁ x ∂volume = (volume V₁).toReal := by
        rw [setIntegral_congr_fun hV₁_open.measurableSet (fun _ hx ↦ interior_subset hx.1),
          setIntegral_const, Measure.real, smul_eq_mul, mul_one]
      linarith [ENNReal.toReal_pos hV₁_pos.ne' hV₁_lt.ne]
    linarith
  let θ : Measure ((a : Bool) × twoStratumFiber a) → ℝ := fun Q ↦ ∫ o, ψ o ∂Q
  have hψ_zm : hψ_reg.memLp.toLp ψ ∈ MeasureTheory.zeroMeanL2 P₀ :=
    MeasureTheory.mem_zeroMeanL2_iff.mpr
      ((integral_congr_ae hψ_reg.memLp.coeFn_toLp).trans hψ_reg.integral_eq_zero)
  have hproj : (MeasureTheory.zeroMeanL2 P₀).starProjection (hψ_reg.memLp.toLp ψ) =
      hψ_reg.memLp.toLp ψ := Submodule.starProjection_eq_self_iff.mpr hψ_zm
  have hcan := MeasureTheory.isCanonicalGradientAt_meanFunctional1
    (P := P₀) hψ_meas ⟨1, hψ_bdd⟩ hψ_reg.memLp
  let eval0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0
  have hθ_pw := hcan.2.clm_comp eval0
  have hfun : (fun Q ↦ eval0 (MeasureTheory.meanFunctional1 ψ Q)) = θ := rfl
  have hop : eval0.comp (MeasureTheory.gradientOperator P₀
      (MeasureTheory.semiparametricTangentSpace
        (MeasureTheory.probMeasureModel ((a : Bool) × twoStratumFiber a)) P₀)
      (fun _ : Fin 1 ↦ (MeasureTheory.zeroMeanL2 P₀).starProjection (hψ_reg.memLp.toLp ψ))) =
      (innerSL ℝ (hψ_reg.memLp.toLp ψ)).comp
        (MeasureTheory.semiparametricTangentSpace
          (MeasureTheory.probMeasureModel ((a : Bool) × twoStratumFiber a)) P₀).subtypeL := by
    rw [hproj]; ext; rfl
  rw [hfun, hop] at hθ_pw
  exact ⟨U, p, P₀, ψ, v, θ, d, hP, hψ_reg, hv_reg, hv_false_ne, hv_true_ne, hθ_pw, hd_pos,
    hasDerivAt_theta_pushforwardLaw hP hψ_reg hv_reg hθ_pw⟩

end TwoStratumNonVacuity

end Papers.arxiv_2606_04276
