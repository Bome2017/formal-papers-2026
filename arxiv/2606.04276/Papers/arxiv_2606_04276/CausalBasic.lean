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

public import PaperLib.Statistics.Causal.PotentialOutcome
public import PaperLib.Statistics.Semiparametric.InfluenceFunction.AIPW
public import Mathlib.Probability.Moments.Variance

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Causal Mean Response Identification, AIPW EIF, and Hahn Invariance

This module formalizes the foundational causal inference setup for the mean potential outcome
$\theta_0 = \mathbb{E}[Y(1)]$ under selection bias under standard Lean axioms:

1. **Causal identification under unconfoundedness and overlap**: on a latent probability space
   $(\Omega, \mathbb{P})$ with observed response $Y = A Y(1)$, conditional independence
   $Y(1) \perp A \mid X$, and strict overlap $\pi_0(X) \ge \eta > 0$, the conditional outcome
   regression $\mu_1(X)$ identifies $\mathbb{E}[Y(1) \mid X]$ almost surely and integrates to
   $\theta_0 = \mathbb{E}[Y(1)]$.
2. **AIPW efficient influence function, classical efficiency bound, and Hahn variance invariance**:
   for observations $O = (X, A, Y) \in E \times \mathrm{Bool} \times \mathbb{R}$, we package the
   observational moment and overlap conditions in `HasCausalNuisances`, prove that the squared
   $L^2(P_0)$ norm of `causalEIF` equals `semiparametricEfficiencyBound`, and prove Hahn's
   propensity-score variance invariance showing that `causalEIFLp` already lies in
   `knownPropensityScoreSubspace` so its orthogonal projection preserves the asymptotic variance.

## Main declarations

- `Papers.arxiv_2606_04276.observedResponse`, `Papers.arxiv_2606_04276.observationalLaw`,
  `Papers.arxiv_2606_04276.condExp_potentialOutcome_ae_eq_of_observationalLaw`,
  `Papers.arxiv_2606_04276.integral_potentialOutcome_eq_map_fst`: latent-to-observational
  mapping and causal identification of $\theta_0 = \mathbb{E}[Y(1)] = \mathbb{E}[\mu_1(X)]$.
- `Papers.arxiv_2606_04276.HasCausalNuisances`, `Papers.arxiv_2606_04276.targetMean`,
  `Papers.arxiv_2606_04276.causalEIF`, `Papers.arxiv_2606_04276.causalEIFLp`,
  `Papers.arxiv_2606_04276.semiparametricEfficiencyBound`,
  `Papers.arxiv_2606_04276.integral_causalEIF_sq_eq_efficiencyBound`: observational nuisance
  specification, AIPW influence function, and classical efficiency bound $V_{\mathrm{eff}}$.
- `Papers.arxiv_2606_04276.propensityTangentSubspace`,
  `Papers.arxiv_2606_04276.knownPropensityScoreSubspace`,
  `Papers.arxiv_2606_04276.causalEIFLp_mem_knownPropensityScoreSubspace`,
  `Papers.arxiv_2606_04276.norm_starProjection_knownPropensityScoreSubspace_causalEIFLp_sq`:
  Hahn's propensity-score orthogonality and variance invariance.

## Source correspondence

Source: `causal.tex`.

- `\label{sec:causal}` (introductory identification): `observedResponse`, `observationalLaw`,
  `condExp_potentialOutcome_ae_eq_of_observationalLaw`, `integral_potentialOutcome_eq_map_fst`,
  `integral_potentialOutcome_eq_observationalLaw`.
- `\label{eq:eif-aipw}` and efficiency bound $V_{\mathrm{eff}}$: `HasCausalNuisances`,
  `targetMean`, `causalEIF`, `causalEIFLp`, `semiparametricEfficiencyBound`,
  `integral_causalEIF_sq_eq_efficiencyBound`, `propensityTangentSubspace`,
  `knownPropensityScoreSubspace`, `starProjection_knownPropensityScoreSubspace_causalEIFLp`,
  `norm_starProjection_knownPropensityScoreSubspace_causalEIFLp_sq`.

## Formalization Notes

None.
-/

open MeasureTheory Filter InnerProductSpace
open scoped ENNReal InnerProductSpace ProbabilityTheory Topology

namespace Papers.arxiv_2606_04276

@[expose] public section

/-! ### 1. Causal Identification of Mean Potential Outcome -/

section CausalIdentification

variable {Ω E : Type*}

/-- Observed response $Y(\omega) = A(\omega) Y_1(\omega)$ for binary selection $A$ and active
potential outcome $Y_1$ with zero control baseline. -/
def observedResponse (A : Ω → Bool) (Y₁ : Ω → ℝ) (ω : Ω) : ℝ :=
  if A ω then Y₁ ω else 0

/-- Definitional equality for `observedResponse`. -/
theorem observedResponse_def (A : Ω → Bool) (Y₁ : Ω → ℝ) :
    observedResponse A Y₁ = fun ω ↦ if A ω then Y₁ ω else 0 := rfl

/-- Pointwise evaluation of `observedResponse`. -/
@[simp, grind =]
theorem observedResponse_apply (A : Ω → Bool) (Y₁ : Ω → ℝ) (ω : Ω) :
    observedResponse A Y₁ ω = if A ω then Y₁ ω else 0 := rfl

/-- Equivalence between `observedResponse` and `ProbabilityTheory.realizedOutcome` with zero
control arm. -/
theorem observedResponse_eq_realizedOutcome (A : Ω → Bool) (Y₁ : Ω → ℝ) (ω : Ω) :
    observedResponse A Y₁ ω =
      ProbabilityTheory.realizedOutcome A (fun b ω' ↦ if b then Y₁ ω' else 0) ω := by
  cases h : A ω <;> simp [h]

variable [MeasurableSpace Ω] [MeasurableSpace E]

/-- Observational joint law of $(X, A, A Y_1)$ pushed forward from the latent space
$(\Omega, P_{\mathrm{lat}})$. -/
noncomputable def observationalLaw (X : Ω → E) (A : Ω → Bool) (Y₁ : Ω → ℝ)
    (Plat : Measure Ω) : Measure (E × Bool × ℝ) :=
  Plat.map (fun ω ↦ (X ω, A ω, observedResponse A Y₁ ω))

/-- Definitional equality for `observationalLaw`. -/
theorem observationalLaw_def (X : Ω → E) (A : Ω → Bool) (Y₁ : Ω → ℝ) (Plat : Measure Ω) :
    observationalLaw X A Y₁ Plat =
      Plat.map (fun ω ↦ (X ω, A ω, observedResponse A Y₁ ω)) := rfl

private theorem measurable_obsMap {X : Ω → E} {A : Ω → Bool} {Y₁ : Ω → ℝ}
    (hX : Measurable X) (hA : Measurable A) (hY₁ : Measurable Y₁) :
    Measurable (fun ω ↦ (X ω, A ω, observedResponse A Y₁ ω)) := by
  refine hX.prodMk (hA.prodMk ?_)
  change Measurable (fun ω ↦ if A ω = true then Y₁ ω else 0)
  exact Measurable.ite (hA (measurableSet_singleton true)) hY₁ measurable_const

/-- `observationalLaw` is a probability measure whenever $P_{\mathrm{lat}}$ is a probability
measure. -/
theorem isProbabilityMeasure_observationalLaw (X : Ω → E) (A : Ω → Bool) (Y₁ : Ω → ℝ)
    (Plat : Measure Ω) [IsProbabilityMeasure Plat] :
    IsProbabilityMeasure (observationalLaw X A Y₁ Plat) := by
  rw [observationalLaw_def]; infer_instance

/-- The covariate marginal of `observationalLaw` coincides with $P_{\mathrm{lat}} \circ X^{-1}$. -/
theorem observationalLaw_map_fst {X : Ω → E} {A : Ω → Bool} {Y₁ : Ω → ℝ} (Plat : Measure Ω)
    (hX : Measurable X) (hA : Measurable A) (hY₁ : Measurable Y₁) :
    (observationalLaw X A Y₁ Plat).map Prod.fst = Plat.map X := by
  rw [observationalLaw_def, Measure.map_map measurable_fst (measurable_obsMap hX hA hY₁)]
  rfl

/-- The covariate $\sigma$-algebra `covarSigma E` is coarser than the product $\sigma$-algebra. -/
theorem covarSigma_le_prod :
    MeasureTheory.covarSigma E ≤ (inferInstance : MeasurableSpace (E × Bool × ℝ)) :=
  (MeasureTheory.covarSigma_le_covarTrtSigma (𝒲 := E)).trans MeasureTheory.covarTrtSigma_le

/-- The treatment indicator `trtInd` on $E \times \mathrm{Bool} \times \mathbb{R}$ is measurable. -/
theorem measurable_trtInd_obs : Measurable (MeasureTheory.trtInd (𝒲 := E)) := by
  change Measurable (fun z : E × Bool × ℝ ↦ if z.2.1 = true then (1 : ℝ) else 0)
  exact Measurable.ite
    ((measurable_fst.comp measurable_snd) (measurableSet_singleton true))
    measurable_const measurable_const

/-- The bounded treatment indicator `trtInd` is integrable under any finite measure. -/
theorem integrable_trtInd_obs (P₀ : Measure (E × Bool × ℝ)) [IsFiniteMeasure P₀] :
    Integrable (MeasureTheory.trtInd (𝒲 := E)) P₀ :=
  (integrable_const (1 : ℝ)).mono' measurable_trtInd_obs.aestronglyMeasurable
    (Eventually.of_forall fun o ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (MeasureTheory.trtInd_nonneg o)]
      exact MeasureTheory.trtInd_le_one o)

/-- Multiplying an integrable function by the bounded treatment indicator preserves
integrability. -/
theorem bdd_mul_trtInd {P₀ : Measure (E × Bool × ℝ)} {f : E × Bool × ℝ → ℝ}
    (hf : Integrable f P₀) : Integrable (fun o ↦ MeasureTheory.trtInd o * f o) P₀ :=
  hf.bdd_mul measurable_trtInd_obs.aestronglyMeasurable
    (Eventually.of_forall fun o ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (MeasureTheory.trtInd_nonneg o)]
      exact MeasureTheory.trtInd_le_one o)

private theorem condExp_covarSigma_comp_ae_eq {Φ : Ω → E × Bool × ℝ} {X : Ω → E}
    {Plat : Measure Ω} [IsFiniteMeasure Plat] (hΦ : Measurable Φ) (hX : Measurable X)
    (hfst : Prod.fst ∘ Φ = X) {g : E × Bool × ℝ → ℝ} (hg_meas : Measurable g)
    (hg_int : Integrable g (Plat.map Φ)) :
    (fun ω ↦ (Plat.map Φ)[g | MeasureTheory.covarSigma E] (Φ ω)) =ᵐ[Plat]
      Plat[g ∘ Φ | MeasurableSpace.comap X inferInstance] := by
  let P₀ := Plat.map Φ
  let _hfin : IsFiniteMeasure P₀ := Measure.isFiniteMeasure_map Plat Φ
  let h : E × Bool × ℝ → ℝ := P₀[g | MeasureTheory.covarSigma E]
  have hΦ_comap : @Measurable Ω (E × Bool × ℝ)
      (MeasurableSpace.comap X inferInstance) (MeasureTheory.covarSigma E) Φ := by
    rintro _ ⟨B, hB, rfl⟩
    refine ⟨B, hB, ?_⟩
    rw [← Set.preimage_comp, hfst]
  have hh_sm : StronglyMeasurable[MeasurableSpace.comap X inferInstance] (h ∘ Φ) :=
    stronglyMeasurable_condExp.comp_measurable hΦ_comap
  have hh_int : Integrable (h ∘ Φ) Plat :=
    (integrable_map_measure
      (stronglyMeasurable_condExp.mono covarSigma_le_prod).aestronglyMeasurable
      hΦ.aemeasurable).mp integrable_condExp
  have hgΦ_int : Integrable (g ∘ Φ) Plat :=
    (integrable_map_measure hg_meas.aestronglyMeasurable hΦ.aemeasurable).mp hg_int
  refine ae_eq_condExp_of_forall_setIntegral_eq hX.comap_le hgΦ_int
    (fun _ _ _ ↦ hh_int.integrableOn) (fun s hs _ ↦ ?_) hh_sm.aestronglyMeasurable
  rcases hs with ⟨B, hB, rfl⟩
  have ht_cov : MeasurableSet[MeasureTheory.covarSigma E] (Prod.fst ⁻¹' B) := ⟨B, hB, rfl⟩
  have ht_meas : MeasurableSet (Prod.fst ⁻¹' B : Set (E × Bool × ℝ)) :=
    covarSigma_le_prod _ ht_cov
  have hpre : X ⁻¹' B = Φ ⁻¹' (Prod.fst ⁻¹' B) := by rw [← Set.preimage_comp, hfst]
  rw [hpre, ← setIntegral_map ht_meas
      (stronglyMeasurable_condExp.mono covarSigma_le_prod).aestronglyMeasurable hΦ.aemeasurable,
    setIntegral_condExp covarSigma_le_prod hg_int ht_cov,
    setIntegral_map ht_meas hg_meas.aestronglyMeasurable hΦ.aemeasurable]
  rfl

/-- Pushing the latent propensity score forward to `observationalLaw` yields the conditional
expectation of `MeasureTheory.trtInd` given `MeasureTheory.covarSigma E`. -/
theorem observationalLaw_condExp_trtInd {X : Ω → E} {A : Ω → Bool} {Y₁ : Ω → ℝ}
    {Plat : Measure Ω} [IsFiniteMeasure Plat] {π₀ : E → ℝ}
    (hX : Measurable X) (hA : Measurable A) (hY₁ : Measurable Y₁) (hπ₀ : Measurable π₀)
    (hprop : ProbabilityTheory.propensityScore A
      (MeasurableSpace.comap X inferInstance) Plat =ᵐ[Plat] π₀ ∘ X) :
    (observationalLaw X A Y₁ Plat)[MeasureTheory.trtInd | MeasureTheory.covarSigma E] =ᵐ[
      observationalLaw X A Y₁ Plat] fun o ↦ π₀ o.1 := by
  let Φ := fun ω ↦ (X ω, A ω, observedResponse A Y₁ ω)
  have hΦ : Measurable Φ := measurable_obsMap hX hA hY₁
  let P₀ := observationalLaw X A Y₁ Plat
  let _hfin : IsFiniteMeasure P₀ := Measure.isFiniteMeasure_map Plat Φ
  have htrt_int : Integrable (MeasureTheory.trtInd (𝒲 := E)) P₀ := integrable_trtInd_obs P₀
  have hπ_int : Integrable (fun o : E × Bool × ℝ ↦ π₀ o.1) P₀ := by
    have hm := (integrable_map_measure (hπ₀.comp measurable_fst).aestronglyMeasurable
      hΦ.aemeasurable).mpr (integrable_condExp.congr hprop)
    exact hm
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq covarSigma_le_prod htrt_int
    (fun _ _ _ ↦ hπ_int.integrableOn) (fun s hs _ ↦ ?_)
    ((hπ₀.comp (comap_measurable Prod.fst)).stronglyMeasurable).aestronglyMeasurable
  rcases hs with ⟨B, hB, rfl⟩
  have ht_meas : MeasurableSet (Prod.fst ⁻¹' B : Set (E × Bool × ℝ)) := measurable_fst hB
  have hsX : MeasurableSet[MeasurableSpace.comap X inferInstance] (X ⁻¹' B) := ⟨B, hB, rfl⟩
  have hind_eq : (MeasureTheory.trtInd ∘ Φ) =
      {ω | A ω = true}.indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω; cases h : A ω <;> simp [Φ, MeasureTheory.trtInd_def, h]
  change ∫ o in Prod.fst ⁻¹' B, (π₀ ∘ Prod.fst) o ∂(Plat.map Φ) =
    ∫ o in Prod.fst ⁻¹' B, MeasureTheory.trtInd o ∂(Plat.map Φ)
  rw [setIntegral_map ht_meas (hπ₀.comp measurable_fst).aestronglyMeasurable hΦ.aemeasurable,
    setIntegral_map ht_meas measurable_trtInd_obs.aestronglyMeasurable hΦ.aemeasurable]
  change ∫ ω in X ⁻¹' B, (π₀ ∘ X) ω ∂Plat = ∫ ω in X ⁻¹' B, (MeasureTheory.trtInd ∘ Φ) ω ∂Plat
  rw [hind_eq, setIntegral_congr_ae (hX hB) (hprop.symm.mono fun _ hx _ ↦ hx),
    ProbabilityTheory.propensityScore_def]
  have hmeas_true : MeasurableSet {ω | A ω = true} := hA (measurableSet_singleton true)
  exact setIntegral_condExp (μ := Plat)
    (f := {ω | A ω = true}.indicator (fun _ ↦ (1 : ℝ))) hX.comap_le
    ((integrable_const (1 : ℝ)).indicator hmeas_true) hsX

/-- Under conditional unconfoundedness $Y_1 \perp A \mid X$, pushing latent propensity and
outcome regression forward to `observationalLaw` yields the factored conditional expectation of
$A Y$ given $X$. -/
theorem observationalLaw_condExp_trtOutcome [StandardBorelSpace Ω]
    {X : Ω → E} {A : Ω → Bool} {Y₁ : Ω → ℝ} {Plat : Measure Ω} [IsFiniteMeasure Plat]
    {π₀ μ₁ : E → ℝ} (hX : Measurable X) (hA : Measurable A) (hY₁ : Measurable Y₁)
    (hY₁_int : Integrable Y₁ Plat) (hπ₀ : Measurable π₀) (hμ₁ : Measurable μ₁)
    (hUnc : ProbabilityTheory.IsUnconfounded A (fun _ ↦ (0 : ℝ)) Y₁
      (MeasurableSpace.comap X inferInstance) hX.comap_le Plat)
    (hprop : ProbabilityTheory.propensityScore A
      (MeasurableSpace.comap X inferInstance) Plat =ᵐ[Plat] π₀ ∘ X)
    (hreg : Plat[Y₁ | MeasurableSpace.comap X inferInstance] =ᵐ[Plat] μ₁ ∘ X) :
    (observationalLaw X A Y₁ Plat)[fun o ↦ MeasureTheory.trtInd o * o.2.2 |
      MeasureTheory.covarSigma E] =ᵐ[observationalLaw X A Y₁ Plat]
        fun o ↦ π₀ o.1 * μ₁ o.1 := by
  let Φ := fun ω ↦ (X ω, A ω, observedResponse A Y₁ ω)
  have hΦ : Measurable Φ := measurable_obsMap hX hA hY₁
  let P₀ := observationalLaw X A Y₁ Plat
  let _hfin : IsFiniteMeasure P₀ := Measure.isFiniteMeasure_map Plat Φ
  let g : E × Bool × ℝ → ℝ := fun o ↦ MeasureTheory.trtInd o * o.2.2
  have hg_meas : Measurable g :=
    measurable_trtInd_obs.mul (measurable_snd.comp measurable_snd)
  have hgΦ_eq : g ∘ Φ = fun ω ↦ {ω' | A ω' = true}.indicator (fun _ ↦ (1 : ℝ)) ω *
      ProbabilityTheory.realizedOutcome A (fun b ω' ↦ if b then Y₁ ω' else 0) ω := by
    ext ω; cases h : A ω <;> simp [g, Φ, h]
  have hgΦ_int : Integrable (g ∘ Φ) Plat := by
    have hbd : (g ∘ Φ) = {ω | A ω = true}.indicator Y₁ := by
      ext ω; cases h : A ω <;> simp [g, Φ, h]
    rw [hbd]
    exact hY₁_int.indicator (hA (measurableSet_singleton true))
  have hg_int : Integrable g P₀ :=
    (integrable_map_measure hg_meas.aestronglyMeasurable hΦ.aemeasurable).mpr hgΦ_int
  have hfact := ProbabilityTheory.condExp_indicator_true_mul_realizedOutcome_ae_eq
    (Y := fun b ω ↦ if b then Y₁ ω else 0) hX.comap_le hA measurable_const hY₁ hY₁_int hUnc
  have hprod_ae : Plat[g ∘ Φ | MeasurableSpace.comap X inferInstance] =ᵐ[Plat]
      fun ω ↦ π₀ (X ω) * μ₁ (X ω) := by
    rw [hgΦ_eq]
    exact hfact.trans (EventuallyEq.mul hprop hreg)
  have hrhs_meas : Measurable (fun o : E × Bool × ℝ ↦ π₀ o.1 * μ₁ o.1) :=
    (hπ₀.mul hμ₁).comp measurable_fst
  have hrhs_int : Integrable (fun o : E × Bool × ℝ ↦ π₀ o.1 * μ₁ o.1) P₀ := by
    change Integrable (fun o : E × Bool × ℝ ↦ π₀ o.1 * μ₁ o.1) (Plat.map Φ)
    rw [integrable_map_measure hrhs_meas.aestronglyMeasurable hΦ.aemeasurable]
    exact integrable_condExp.congr hprod_ae
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq covarSigma_le_prod hg_int
    (fun _ _ _ ↦ hrhs_int.integrableOn) (fun s hs _ ↦ ?_)
    (((hπ₀.mul hμ₁).comp (comap_measurable Prod.fst)).stronglyMeasurable).aestronglyMeasurable
  rcases hs with ⟨B, hB, rfl⟩
  have ht_meas : MeasurableSet (Prod.fst ⁻¹' B : Set (E × Bool × ℝ)) := measurable_fst hB
  have hsX : MeasurableSet[MeasurableSpace.comap X inferInstance] (X ⁻¹' B) := ⟨B, hB, rfl⟩
  change ∫ o in Prod.fst ⁻¹' B, (π₀ o.1 * μ₁ o.1) ∂(Plat.map Φ) =
    ∫ o in Prod.fst ⁻¹' B, g o ∂(Plat.map Φ)
  rw [setIntegral_map ht_meas hrhs_meas.aestronglyMeasurable hΦ.aemeasurable,
    setIntegral_map ht_meas hg_meas.aestronglyMeasurable hΦ.aemeasurable]
  change ∫ ω in X ⁻¹' B, (π₀ (X ω) * μ₁ (X ω)) ∂Plat = ∫ ω in X ⁻¹' B, (g ∘ Φ) ω ∂Plat
  rw [setIntegral_congr_ae (hX hB) (hprod_ae.symm.mono fun _ hx _ ↦ hx),
    setIntegral_condExp hX.comap_le hgΦ_int hsX]

/-- **Causal conditional regression identification**: under conditional unconfoundedness
$Y_1 \perp A \mid X$ and strict overlap $\pi_0(X) \ge \eta > 0$, any observational regression
$\mu_1$ satisfying $\mathbb{E}_{P_0}[A Y \mid X] = \pi_0(X) \mu_1(X)$ identifies the latent
conditional potential outcome mean $\mathbb{E}[Y_1 \mid X]$ almost surely. -/
theorem condExp_potentialOutcome_ae_eq_of_observationalLaw [StandardBorelSpace Ω]
    {X : Ω → E} {A : Ω → Bool} {Y₁ : Ω → ℝ} {Plat : Measure Ω} [IsProbabilityMeasure Plat]
    {π₀ μ₁ : E → ℝ} {η : ℝ} (hX : Measurable X) (hA : Measurable A) (hY₁ : Measurable Y₁)
    (hY₁_int : Integrable Y₁ Plat)
    (hUnc : ProbabilityTheory.IsUnconfounded A (fun _ ↦ (0 : ℝ)) Y₁
      (MeasurableSpace.comap X inferInstance) hX.comap_le Plat)
    (hη : 0 < η) (hoverlap : ∀ᵐ ω ∂Plat, η ≤ π₀ (X ω))
    (hprop : ProbabilityTheory.propensityScore A
      (MeasurableSpace.comap X inferInstance) Plat =ᵐ[Plat] π₀ ∘ X)
    (hout : (observationalLaw X A Y₁ Plat)[fun o ↦ MeasureTheory.trtInd o * o.2.2 |
      MeasureTheory.covarSigma E] =ᵐ[observationalLaw X A Y₁ Plat] fun o ↦ π₀ o.1 * μ₁ o.1) :
    μ₁ ∘ X =ᵐ[Plat] Plat[Y₁ | MeasurableSpace.comap X inferInstance] := by
  let Φ := fun ω ↦ (X ω, A ω, observedResponse A Y₁ ω)
  have hΦ : Measurable Φ := measurable_obsMap hX hA hY₁
  let g : E × Bool × ℝ → ℝ := fun o ↦ MeasureTheory.trtInd o * o.2.2
  have hg_meas : Measurable g :=
    measurable_trtInd_obs.mul (measurable_snd.comp measurable_snd)
  have hgΦ_int : Integrable (g ∘ Φ) Plat := by
    have hbd : (g ∘ Φ) = {ω | A ω = true}.indicator Y₁ := by
      ext ω; cases h : A ω <;> simp [g, Φ, h]
    rw [hbd]
    exact hY₁_int.indicator (hA (measurableSet_singleton true))
  have hg_int : Integrable g (Plat.map Φ) :=
    (integrable_map_measure hg_meas.aestronglyMeasurable hΦ.aemeasurable).mpr hgΦ_int
  have hpull :
      (fun ω ↦ (observationalLaw X A Y₁ Plat)[g | MeasureTheory.covarSigma E] (Φ ω)) =ᵐ[Plat]
        fun ω ↦ π₀ (X ω) * μ₁ (X ω) :=
    (⟨hΦ, rfl⟩ : MeasurePreserving Φ Plat
      (observationalLaw X A Y₁ Plat)).quasiMeasurePreserving.tendsto_ae.eventually hout
  have hcomp := condExp_covarSigma_comp_ae_eq hΦ hX rfl hg_meas hg_int
  have hgΦ_eq : g ∘ Φ = fun ω ↦ {ω' | A ω' = true}.indicator (fun _ ↦ (1 : ℝ)) ω *
      ProbabilityTheory.realizedOutcome A (fun b ω' ↦ if b then Y₁ ω' else 0) ω := by
    ext ω; cases h : A ω <;> simp [g, Φ, h]
  have hfact := ProbabilityTheory.condExp_indicator_true_mul_realizedOutcome_ae_eq
    (Y := fun b ω ↦ if b then Y₁ ω else 0) hX.comap_le hA measurable_const hY₁ hY₁_int hUnc
  have hprod : (fun ω ↦ π₀ (X ω) * μ₁ (X ω)) =ᵐ[Plat]
      fun ω ↦ π₀ (X ω) * Plat[Y₁ | MeasurableSpace.comap X inferInstance] ω := by
    refine hpull.symm.trans (hcomp.trans ?_)
    rw [hgΦ_eq]
    exact hfact.trans (EventuallyEq.mul hprop EventuallyEq.rfl)
  filter_upwards [hprod, hoverlap] with ω hω hπ_lb
  exact mul_left_cancel₀ (hη.trans_le hπ_lb).ne' hω

/-- **Causal identification of the mean potential outcome (observational law form)**:
$\mathbb{E}_{P_{\mathrm{lat}}}[Y_1] = \int \mu_1(o_1)\,\mathrm{d}P_0(o)$. -/
theorem integral_potentialOutcome_eq_observationalLaw [StandardBorelSpace Ω]
    {X : Ω → E} {A : Ω → Bool} {Y₁ : Ω → ℝ} {Plat : Measure Ω} [IsProbabilityMeasure Plat]
    {π₀ μ₁ : E → ℝ} {η : ℝ} (hX : Measurable X) (hA : Measurable A) (hY₁ : Measurable Y₁)
    (hY₁_int : Integrable Y₁ Plat) (hμ₁ : Measurable μ₁)
    (hUnc : ProbabilityTheory.IsUnconfounded A (fun _ ↦ (0 : ℝ)) Y₁
      (MeasurableSpace.comap X inferInstance) hX.comap_le Plat)
    (hη : 0 < η) (hoverlap : ∀ᵐ ω ∂Plat, η ≤ π₀ (X ω))
    (hprop : ProbabilityTheory.propensityScore A
      (MeasurableSpace.comap X inferInstance) Plat =ᵐ[Plat] π₀ ∘ X)
    (hout : (observationalLaw X A Y₁ Plat)[fun o ↦ MeasureTheory.trtInd o * o.2.2 |
      MeasureTheory.covarSigma E] =ᵐ[observationalLaw X A Y₁ Plat] fun o ↦ π₀ o.1 * μ₁ o.1) :
    ∫ ω, Y₁ ω ∂Plat = ∫ o, μ₁ o.1 ∂(observationalLaw X A Y₁ Plat) := by
  have hid := condExp_potentialOutcome_ae_eq_of_observationalLaw hX hA hY₁ hY₁_int hUnc hη
    hoverlap hprop hout
  rw [← integral_condExp hX.comap_le, integral_congr_ae hid.symm, observationalLaw_def]
  change ∫ a, (μ₁ ∘ Prod.fst) ((fun ω ↦ (X ω, A ω, observedResponse A Y₁ ω)) a) ∂Plat =
    ∫ o, (μ₁ ∘ Prod.fst) o ∂(Plat.map (fun ω ↦ (X ω, A ω, observedResponse A Y₁ ω)))
  rw [integral_map (measurable_obsMap hX hA hY₁).aemeasurable
    (hμ₁.comp measurable_fst).aestronglyMeasurable]

/-- **Causal identification of the mean potential outcome (covariate-marginal form)**:
$\mathbb{E}_{P_{\mathrm{lat}}}[Y_1] = \int \mu_1(x)\,\mathrm{d}P_{0,X}(x)$. -/
theorem integral_potentialOutcome_eq_map_fst [StandardBorelSpace Ω]
    {X : Ω → E} {A : Ω → Bool} {Y₁ : Ω → ℝ} {Plat : Measure Ω} [IsProbabilityMeasure Plat]
    {π₀ μ₁ : E → ℝ} {η : ℝ} (hX : Measurable X) (hA : Measurable A) (hY₁ : Measurable Y₁)
    (hY₁_int : Integrable Y₁ Plat) (hμ₁ : Measurable μ₁)
    (hUnc : ProbabilityTheory.IsUnconfounded A (fun _ ↦ (0 : ℝ)) Y₁
      (MeasurableSpace.comap X inferInstance) hX.comap_le Plat)
    (hη : 0 < η) (hoverlap : ∀ᵐ ω ∂Plat, η ≤ π₀ (X ω))
    (hprop : ProbabilityTheory.propensityScore A
      (MeasurableSpace.comap X inferInstance) Plat =ᵐ[Plat] π₀ ∘ X)
    (hout : (observationalLaw X A Y₁ Plat)[fun o ↦ MeasureTheory.trtInd o * o.2.2 |
      MeasureTheory.covarSigma E] =ᵐ[observationalLaw X A Y₁ Plat] fun o ↦ π₀ o.1 * μ₁ o.1) :
    ∫ ω, Y₁ ω ∂Plat = ∫ x, μ₁ x ∂((observationalLaw X A Y₁ Plat).map Prod.fst) := by
  rw [integral_potentialOutcome_eq_observationalLaw hX hA hY₁ hY₁_int hμ₁ hUnc hη hoverlap hprop
      hout,
    integral_map measurable_fst.aemeasurable hμ₁.aestronglyMeasurable]

end CausalIdentification

/-! ### 2. Observational Nuisances, AIPW EIF, Efficiency Bound, and Hahn Invariance -/

section EfficiencyAndHahn

variable {E : Type*} [MeasurableSpace E]

/-- Observational regularity, strict overlap, and conditional moment specification for the
propensity score $\pi_0$, treated outcome regression $\mu_1$, and conditional treated variance
$\sigma_1^2$ under an observational law $P_0$ on $E \times \mathrm{Bool} \times \mathbb{R}$. -/
structure HasCausalNuisances (P₀ : Measure (E × Bool × ℝ)) (π₀ μ₁ σ₁Sq : E → ℝ)
    (η : ℝ) : Prop where
  /-- Borel measurability of the propensity score $\pi_0$. -/
  measurable_propensity : Measurable π₀
  /-- Borel measurability of the treated outcome regression $\mu_1$. -/
  measurable_regression : Measurable μ₁
  /-- Borel measurability of the treated conditional variance $\sigma_1^2$. -/
  measurable_condVar : Measurable σ₁Sq
  /-- Strict positivity of the overlap threshold $\eta > 0$. -/
  overlap_pos : 0 < η
  /-- Almost-everywhere strict overlap $\pi_0(X) \ge \eta$. -/
  ae_overlap : ∀ᵐ o ∂P₀, η ≤ π₀ o.1
  /-- Square-integrability of the observed outcome $Y$ under $P_0$. -/
  memLp_outcome : MemLp (fun o : E × Bool × ℝ ↦ o.2.2) 2 P₀
  /-- Square-integrability of the regression $\mu_1(X)$ under $P_0$. -/
  memLp_regression : MemLp (fun o : E × Bool × ℝ ↦ μ₁ o.1) 2 P₀
  /-- Integrability of the conditional variance $\sigma_1^2(X)$ under $P_0$. -/
  integrable_condVar : Integrable (fun o : E × Bool × ℝ ↦ σ₁Sq o.1) P₀
  /-- Propensity conditional expectation $\mathbb{E}_{P_0}[A \mid X] = \pi_0(X)$ a.e. -/
  condExp_trtInd : P₀[MeasureTheory.trtInd | MeasureTheory.covarSigma E] =ᵐ[P₀]
    fun o ↦ π₀ o.1
  /-- Treated-outcome conditional expectation $\mathbb{E}_{P_0}[A Y \mid X] = \pi_0(X)\mu_1(X)$
  a.e. -/
  condExp_trtOutcome :
    P₀[fun o ↦ MeasureTheory.trtInd o * o.2.2 | MeasureTheory.covarSigma E] =ᵐ[P₀]
      fun o ↦ π₀ o.1 * μ₁ o.1
  /-- Treated squared-residual conditional expectation
  $\mathbb{E}_{P_0}[A (Y - \mu_1(X))^2 \mid X] = \pi_0(X)\sigma_1^2(X)$ a.e. -/
  condExp_trtSqResid :
    P₀[fun o ↦ MeasureTheory.trtInd o * (o.2.2 - μ₁ o.1) ^ 2 | MeasureTheory.covarSigma E] =ᵐ[P₀]
      fun o ↦ π₀ o.1 * σ₁Sq o.1

/-- Explicit conjunction characterization of `HasCausalNuisances`. -/
theorem hasCausalNuisances_iff {P₀ : Measure (E × Bool × ℝ)} {π₀ μ₁ σ₁Sq : E → ℝ} {η : ℝ} :
    HasCausalNuisances P₀ π₀ μ₁ σ₁Sq η ↔
      Measurable π₀ ∧ Measurable μ₁ ∧ Measurable σ₁Sq ∧ 0 < η ∧ (∀ᵐ o ∂P₀, η ≤ π₀ o.1) ∧
      MemLp (fun o : E × Bool × ℝ ↦ o.2.2) 2 P₀ ∧
      MemLp (fun o : E × Bool × ℝ ↦ μ₁ o.1) 2 P₀ ∧
      Integrable (fun o : E × Bool × ℝ ↦ σ₁Sq o.1) P₀ ∧
      (P₀[MeasureTheory.trtInd | MeasureTheory.covarSigma E] =ᵐ[P₀] fun o ↦ π₀ o.1) ∧
      (P₀[fun o ↦ MeasureTheory.trtInd o * o.2.2 | MeasureTheory.covarSigma E] =ᵐ[P₀]
        fun o ↦ π₀ o.1 * μ₁ o.1) ∧
      (P₀[fun o ↦ MeasureTheory.trtInd o * (o.2.2 - μ₁ o.1) ^ 2 |
        MeasureTheory.covarSigma E] =ᵐ[P₀] fun o ↦ π₀ o.1 * σ₁Sq o.1) := by
  refine ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9, h.10, h.11⟩, ?_⟩
  rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

/-- Integrability of the observed outcome $Y$ under `HasCausalNuisances`. -/
theorem HasCausalNuisances.integrable_outcome {P₀ : Measure (E × Bool × ℝ)} [IsFiniteMeasure P₀]
    {π₀ μ₁ σ₁Sq : E → ℝ} {η : ℝ} (h : HasCausalNuisances P₀ π₀ μ₁ σ₁Sq η) :
    Integrable (fun o : E × Bool × ℝ ↦ o.2.2) P₀ :=
  h.memLp_outcome.integrable one_le_two

/-- Integrability of the regression $\mu_1(X)$ under `HasCausalNuisances`. -/
theorem HasCausalNuisances.integrable_regression {P₀ : Measure (E × Bool × ℝ)}
    [IsFiniteMeasure P₀] {π₀ μ₁ σ₁Sq : E → ℝ} {η : ℝ}
    (h : HasCausalNuisances P₀ π₀ μ₁ σ₁Sq η) :
    Integrable (fun o : E × Bool × ℝ ↦ μ₁ o.1) P₀ :=
  h.memLp_regression.integrable one_le_two

/-- Almost-everywhere strict positivity $0 < \pi_0(X)$ under `HasCausalNuisances`. -/
theorem HasCausalNuisances.ae_propensity_pos {P₀ : Measure (E × Bool × ℝ)}
    {π₀ μ₁ σ₁Sq : E → ℝ} {η : ℝ} (h : HasCausalNuisances P₀ π₀ μ₁ σ₁Sq η) :
    ∀ᵐ o ∂P₀, 0 < π₀ o.1 :=
  h.ae_overlap.mono fun _ ho ↦ h.overlap_pos.trans_le ho

/-- Almost-everywhere nonvanishing $\pi_0(X) \ne 0$ under `HasCausalNuisances`. -/
theorem HasCausalNuisances.ae_propensity_ne_zero {P₀ : Measure (E × Bool × ℝ)}
    {π₀ μ₁ σ₁Sq : E → ℝ} {η : ℝ} (h : HasCausalNuisances P₀ π₀ μ₁ σ₁Sq η) :
    ∀ᵐ o ∂P₀, π₀ o.1 ≠ 0 :=
  h.ae_propensity_pos.mono fun _ ho ↦ ho.ne'

/-- Almost-everywhere upper bound $\pi_0(X) \le 1$ from $A \le 1$. -/
theorem HasCausalNuisances.ae_propensity_le_one {P₀ : Measure (E × Bool × ℝ)}
    {π₀ μ₁ σ₁Sq : E → ℝ} {η : ℝ} (h : HasCausalNuisances P₀ π₀ μ₁ σ₁Sq η) :
    ∀ᵐ o ∂P₀, π₀ o.1 ≤ 1 := by
  have hle : P₀[MeasureTheory.trtInd | MeasureTheory.covarSigma E] ≤ᵐ[P₀]
      fun _ ↦ (1 : ℝ) :=
    condExp_le_nonneg_const zero_le_one (Eventually.of_forall MeasureTheory.trtInd_le_one)
  filter_upwards [h.condExp_trtInd, hle] with o h₁ h₂ using h₁ ▸ h₂

/-- Almost-everywhere nonnegativity $0 \le 1 / \pi_0(X) - 1$ from $0 < \pi_0(X) \le 1$. -/
theorem HasCausalNuisances.ae_one_div_propensity_sub_one_nonneg {P₀ : Measure (E × Bool × ℝ)}
    {π₀ μ₁ σ₁Sq : E → ℝ} {η : ℝ} (h : HasCausalNuisances P₀ π₀ μ₁ σ₁Sq η) :
    ∀ᵐ o ∂P₀, 0 ≤ 1 / π₀ o.1 - 1 := by
  filter_upwards [h.ae_propensity_pos, h.ae_propensity_le_one] with o hpos hle
  exact sub_nonneg.mpr (one_le_one_div hpos hle)

/-- Almost-everywhere nonnegativity $0 \le \sigma_1^2(X)$ of the conditional variance. -/
theorem HasCausalNuisances.ae_condVar_nonneg {P₀ : Measure (E × Bool × ℝ)}
    {π₀ μ₁ σ₁Sq : E → ℝ} {η : ℝ} (h : HasCausalNuisances P₀ π₀ μ₁ σ₁Sq η) :
    ∀ᵐ o ∂P₀, 0 ≤ σ₁Sq o.1 := by
  have hnn : (0 : E × Bool × ℝ → ℝ) ≤ᵐ[P₀]
      P₀[fun o ↦ MeasureTheory.trtInd o * (o.2.2 - μ₁ o.1) ^ 2 | MeasureTheory.covarSigma E] :=
    condExp_nonneg (Eventually.of_forall fun o ↦
      mul_nonneg (MeasureTheory.trtInd_nonneg o) (sq_nonneg _))
  filter_upwards [hnn, h.condExp_trtSqResid, h.ae_propensity_pos] with o h₁ h₂ hpos
  have hmul : 0 ≤ π₀ o.1 * σ₁Sq o.1 := by simpa [h₂] using h₁
  exact nonneg_of_mul_nonneg_right hmul hpos

/-- Zero conditional expectation $\mathbb{E}_{P_0}[A(Y - \mu_1(X)) \mid X] = 0$ a.e. -/
theorem HasCausalNuisances.condExp_trtResid {P₀ : Measure (E × Bool × ℝ)} [IsFiniteMeasure P₀]
    {π₀ μ₁ σ₁Sq : E → ℝ} {η : ℝ} (h : HasCausalNuisances P₀ π₀ μ₁ σ₁Sq η) :
    P₀[fun o ↦ MeasureTheory.trtInd o * (o.2.2 - μ₁ o.1) | MeasureTheory.covarSigma E] =ᵐ[P₀]
      0 := by
  have hY_int : Integrable (fun o : E × Bool × ℝ ↦ MeasureTheory.trtInd o * o.2.2) P₀ :=
    bdd_mul_trtInd h.integrable_outcome
  have htrt_int : Integrable (MeasureTheory.trtInd (𝒲 := E)) P₀ := integrable_trtInd_obs P₀
  have hμA_int : Integrable (fun o : E × Bool × ℝ ↦ μ₁ o.1 * MeasureTheory.trtInd o) P₀ :=
    (bdd_mul_trtInd h.integrable_regression).congr (Eventually.of_forall fun _ ↦ mul_comm _ _)
  have hμ_sm : StronglyMeasurable[MeasureTheory.covarSigma E]
      (fun o : E × Bool × ℝ ↦ μ₁ o.1) :=
    (h.measurable_regression.comp (comap_measurable Prod.fst)).stronglyMeasurable
  have hce_μA : P₀[fun o ↦ μ₁ o.1 * MeasureTheory.trtInd o | MeasureTheory.covarSigma E] =ᵐ[P₀]
      fun o ↦ μ₁ o.1 * π₀ o.1 := by
    filter_upwards [condExp_mul_of_stronglyMeasurable_left hμ_sm hμA_int htrt_int,
      h.condExp_trtInd] with o h₁ h₂
    change P₀[fun o' ↦ μ₁ o'.1 * MeasureTheory.trtInd o' | MeasureTheory.covarSigma E] o =
      μ₁ o.1 * P₀[MeasureTheory.trtInd | MeasureTheory.covarSigma E] o at h₁
    rw [h₁, h₂]
  have hsplit : (fun o : E × Bool × ℝ ↦ MeasureTheory.trtInd o * (o.2.2 - μ₁ o.1)) =
      (fun o ↦ MeasureTheory.trtInd o * o.2.2) - (fun o ↦ μ₁ o.1 * MeasureTheory.trtInd o) := by
    ext o; simp only [Pi.sub_apply]; ring
  rw [hsplit]
  filter_upwards [condExp_sub hY_int hμA_int (MeasureTheory.covarSigma E), h.condExp_trtOutcome,
    hce_μA] with o hsub h₁ h₂
  simp only [Pi.sub_apply, Pi.zero_apply] at hsub ⊢
  rw [hsub, h₁, h₂]
  ring

/-- Integrability of the inverse propensity $1 / \pi_0(X)$ under strict overlap. -/
theorem HasCausalNuisances.integrable_inv_propensity {P₀ : Measure (E × Bool × ℝ)}
    [IsFiniteMeasure P₀] {π₀ μ₁ σ₁Sq : E → ℝ} {η : ℝ}
    (h : HasCausalNuisances P₀ π₀ μ₁ σ₁Sq η) :
    Integrable (fun o : E × Bool × ℝ ↦ 1 / π₀ o.1) P₀ := by
  refine (integrable_const η⁻¹).mono'
    (measurable_const.div (h.measurable_propensity.comp measurable_fst)).aestronglyMeasurable ?_
  filter_upwards [h.ae_overlap] with o ho
  rw [Real.norm_eq_abs, one_div, abs_of_pos (inv_pos.mpr (h.overlap_pos.trans_le ho))]
  exact inv_anti₀ h.overlap_pos ho

/-- Integrability of $\sigma_1^2(X) / \pi_0(X)$ under `HasCausalNuisances`. -/
theorem HasCausalNuisances.integrable_condVar_div_propensity {P₀ : Measure (E × Bool × ℝ)}
    {π₀ μ₁ σ₁Sq : E → ℝ} {η : ℝ} (h : HasCausalNuisances P₀ π₀ μ₁ σ₁Sq η) :
    Integrable (fun o : E × Bool × ℝ ↦ σ₁Sq o.1 / π₀ o.1) P₀ := by
  have hrew : (fun o : E × Bool × ℝ ↦ σ₁Sq o.1 / π₀ o.1) =
      fun o ↦ (π₀ o.1)⁻¹ * σ₁Sq o.1 := by ext o; ring
  rw [hrew]
  refine h.integrable_condVar.bdd_mul (c := η⁻¹)
    (h.measurable_propensity.inv.comp measurable_fst).aestronglyMeasurable ?_
  filter_upwards [h.ae_overlap] with o ho
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (h.overlap_pos.trans_le ho))]
  exact inv_anti₀ h.overlap_pos ho

/-- Observational target mean $\theta_0 = \int \mu_1(o_1)\,\mathrm{d}P_0(o)$. -/
noncomputable def targetMean (P₀ : Measure (E × Bool × ℝ)) (μ₁ : E → ℝ) : ℝ :=
  ∫ o, μ₁ o.1 ∂P₀

/-- Definitional equality for `targetMean`. -/
theorem targetMean_def (P₀ : Measure (E × Bool × ℝ)) (μ₁ : E → ℝ) :
    targetMean P₀ μ₁ = ∫ o, μ₁ o.1 ∂P₀ := rfl

/-- Representation of `targetMean` as an integral against the covariate marginal
$P_{0,X} = P_0 \circ \mathrm{fst}^{-1}$. -/
theorem targetMean_eq_integral_map_fst (P₀ : Measure (E × Bool × ℝ)) {μ₁ : E → ℝ}
    (hμ₁ : Measurable μ₁) :
    targetMean P₀ μ₁ = ∫ x, μ₁ x ∂(P₀.map Prod.fst) :=
  (integral_map measurable_fst.aemeasurable hμ₁.aestronglyMeasurable).symm

/-- Augmented inverse-propensity-weighted efficient influence function for $\theta_0 =
\mathbb{E}_{P_0}[\mu_1(X)]$. -/
noncomputable def causalEIF (P₀ : Measure (E × Bool × ℝ)) (π₀ μ₁ : E → ℝ) :
    E × Bool × ℝ → ℝ :=
  MeasureTheory.aipwScore π₀ μ₁ (targetMean P₀ μ₁)

/-- Definitional equality for `causalEIF`. -/
theorem causalEIF_def (P₀ : Measure (E × Bool × ℝ)) (π₀ μ₁ : E → ℝ) :
    causalEIF P₀ π₀ μ₁ = MeasureTheory.aipwScore π₀ μ₁ (targetMean P₀ μ₁) := rfl

/-- Pointwise evaluation of `causalEIF` in regression-plus-IPW-residual form. -/
@[simp, grind =]
theorem causalEIF_apply (P₀ : Measure (E × Bool × ℝ)) (π₀ μ₁ : E → ℝ) (o : E × Bool × ℝ) :
    causalEIF P₀ π₀ μ₁ o =
      μ₁ o.1 - targetMean P₀ μ₁ + MeasureTheory.trtInd o / π₀ o.1 * (o.2.2 - μ₁ o.1) := by
  rw [causalEIF_def, MeasureTheory.aipwScore_apply]
  ring

/-- The efficient influence function `causalEIF` has mean zero under $P_0$. -/
theorem HasCausalNuisances.integral_causalEIF_eq_zero {P₀ : Measure (E × Bool × ℝ)}
    [IsProbabilityMeasure P₀] {π₀ μ₁ σ₁Sq : E → ℝ} {η : ℝ}
    (h : HasCausalNuisances P₀ π₀ μ₁ σ₁Sq η) :
    ∫ o, causalEIF P₀ π₀ μ₁ o ∂P₀ = 0 := by
  rw [causalEIF_def, targetMean_def]
  exact MeasureTheory.integral_aipwScore_true_eq_zero h.integrable_outcome h.measurable_propensity
    h.measurable_regression h.integrable_regression h.condExp_trtInd h.condExp_trtOutcome
    h.overlap_pos h.ae_overlap

/-- Square-integrability of `causalEIF` under `HasCausalNuisances`. -/
theorem HasCausalNuisances.memLp_causalEIF {P₀ : Measure (E × Bool × ℝ)} [IsFiniteMeasure P₀]
    {π₀ μ₁ σ₁Sq : E → ℝ} {η : ℝ} (h : HasCausalNuisances P₀ π₀ μ₁ σ₁Sq η) :
    MemLp (causalEIF P₀ π₀ μ₁) 2 P₀ := by
  rw [causalEIF_def, targetMean_def]
  exact MeasureTheory.memLp_aipwScore_true h.measurable_propensity h.memLp_outcome
    h.memLp_regression h.overlap_pos h.ae_overlap

/-- $L^2(P_0)$ equivalence class of the efficient influence function `causalEIF`. -/
noncomputable def causalEIFLp {P₀ : Measure (E × Bool × ℝ)} [IsFiniteMeasure P₀]
    {π₀ μ₁ σ₁Sq : E → ℝ} {η : ℝ} (h : HasCausalNuisances P₀ π₀ μ₁ σ₁Sq η) : Lp ℝ 2 P₀ :=
  h.memLp_causalEIF.toLp (causalEIF P₀ π₀ μ₁)

/-- Definitional equality for `causalEIFLp`. -/
theorem causalEIFLp_def {P₀ : Measure (E × Bool × ℝ)} [IsFiniteMeasure P₀]
    {π₀ μ₁ σ₁Sq : E → ℝ} {η : ℝ} (h : HasCausalNuisances P₀ π₀ μ₁ σ₁Sq η) :
    causalEIFLp h = h.memLp_causalEIF.toLp (causalEIF P₀ π₀ μ₁) := rfl

/-- Almost-everywhere evaluation of `causalEIFLp` as `causalEIF`. -/
theorem coeFn_causalEIFLp {P₀ : Measure (E × Bool × ℝ)} [IsFiniteMeasure P₀]
    {π₀ μ₁ σ₁Sq : E → ℝ} {η : ℝ} (h : HasCausalNuisances P₀ π₀ μ₁ σ₁Sq η) :
    (causalEIFLp h : E × Bool × ℝ → ℝ) =ᵐ[P₀] causalEIF P₀ π₀ μ₁ :=
  h.memLp_causalEIF.coeFn_toLp

/-- Classical semiparametric efficiency bound
$V_{\mathrm{eff}} = \mathrm{Var}_{P_0}(\mu_1(X)) + \mathbb{E}_{P_0}[\sigma_1^2(X)/\pi_0(X)]$. -/
noncomputable def semiparametricEfficiencyBound (P₀ : Measure (E × Bool × ℝ))
    (π₀ μ₁ σ₁Sq : E → ℝ) : ℝ :=
  ProbabilityTheory.variance (fun o ↦ μ₁ o.1) P₀ + ∫ o, σ₁Sq o.1 / π₀ o.1 ∂P₀

/-- Definitional equality for `semiparametricEfficiencyBound`. -/
theorem semiparametricEfficiencyBound_def (P₀ : Measure (E × Bool × ℝ))
    (π₀ μ₁ σ₁Sq : E → ℝ) :
    semiparametricEfficiencyBound P₀ π₀ μ₁ σ₁Sq =
      ProbabilityTheory.variance (fun o ↦ μ₁ o.1) P₀ + ∫ o, σ₁Sq o.1 / π₀ o.1 ∂P₀ := rfl

/-- Covariate-marginal expression for `semiparametricEfficiencyBound`. -/
theorem semiparametricEfficiencyBound_eq_map_fst (P₀ : Measure (E × Bool × ℝ))
    {π₀ μ₁ σ₁Sq : E → ℝ} (hπ₀ : Measurable π₀) (hμ₁ : Measurable μ₁) (hσ : Measurable σ₁Sq) :
    semiparametricEfficiencyBound P₀ π₀ μ₁ σ₁Sq =
      ProbabilityTheory.variance μ₁ (P₀.map Prod.fst) +
        ∫ x, σ₁Sq x / π₀ x ∂(P₀.map Prod.fst) := by
  rw [semiparametricEfficiencyBound_def,
    ProbabilityTheory.variance_map hμ₁.aemeasurable measurable_fst.aemeasurable,
    integral_map measurable_fst.aemeasurable
      (by exact (hσ.div hπ₀).aestronglyMeasurable : AEStronglyMeasurable (fun x ↦ σ₁Sq x / π₀ x) _)]
  rfl

/-- Nonnegativity of `semiparametricEfficiencyBound` under `HasCausalNuisances`. -/
theorem HasCausalNuisances.semiparametricEfficiencyBound_nonneg {P₀ : Measure (E × Bool × ℝ)}
    {π₀ μ₁ σ₁Sq : E → ℝ} {η : ℝ} (h : HasCausalNuisances P₀ π₀ μ₁ σ₁Sq η) :
    0 ≤ semiparametricEfficiencyBound P₀ π₀ μ₁ σ₁Sq := by
  rw [semiparametricEfficiencyBound_def]
  refine add_nonneg (ProbabilityTheory.variance_nonneg _ _) (integral_nonneg_of_ae ?_)
  filter_upwards [h.ae_condVar_nonneg, h.ae_propensity_pos] with o hσ hπ
  exact div_nonneg hσ hπ.le

/-- **Semiparametric efficiency variance identity**: the second moment of `causalEIF` equals
`semiparametricEfficiencyBound`. -/
theorem integral_causalEIF_sq_eq_efficiencyBound {P₀ : Measure (E × Bool × ℝ)}
    [IsProbabilityMeasure P₀] {π₀ μ₁ σ₁Sq : E → ℝ} {η : ℝ}
    (h : HasCausalNuisances P₀ π₀ μ₁ σ₁Sq η) :
    ∫ o, (causalEIF P₀ π₀ μ₁ o) ^ 2 ∂P₀ =
      semiparametricEfficiencyBound P₀ π₀ μ₁ σ₁Sq := by
  let g₁ : E × Bool × ℝ → ℝ := fun o ↦ μ₁ o.1 - targetMean P₀ μ₁
  let g₂ : E × Bool × ℝ → ℝ :=
    fun o ↦ MeasureTheory.trtInd o / π₀ o.1 * (o.2.2 - μ₁ o.1)
  have hg₁_lp : MemLp g₁ 2 P₀ := h.memLp_regression.sub (memLp_const _)
  have hg₂_lp : MemLp g₂ 2 P₀ := by
    refine MemLp.of_le_mul (c := η⁻¹) (h.memLp_outcome.sub h.memLp_regression)
      (((measurable_trtInd_obs.div
        (h.measurable_propensity.comp measurable_fst)).aestronglyMeasurable).mul
        (h.memLp_outcome.sub h.memLp_regression).aestronglyMeasurable) ?_
    filter_upwards [h.ae_overlap] with o ho
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [norm_div, Real.norm_eq_abs (MeasureTheory.trtInd o),
      abs_of_nonneg (MeasureTheory.trtInd_nonneg o), Real.norm_eq_abs (π₀ o.1),
      abs_of_pos (h.overlap_pos.trans_le ho), ← one_div]
    exact div_le_div₀ zero_le_one (MeasureTheory.trtInd_le_one o) h.overlap_pos ho
  have hcross_zero : ∫ o, g₁ o * g₂ o ∂P₀ = 0 := by
    let w : E × Bool × ℝ → ℝ := fun o ↦ (μ₁ o.1 - targetMean P₀ μ₁) * (π₀ o.1)⁻¹
    let r : E × Bool × ℝ → ℝ := fun o ↦ MeasureTheory.trtInd o * (o.2.2 - μ₁ o.1)
    have hw_sm : StronglyMeasurable[MeasureTheory.covarSigma E] w :=
      (((h.measurable_regression.sub_const _).mul h.measurable_propensity.inv).comp
        (comap_measurable Prod.fst)).stronglyMeasurable
    have hr_int : Integrable r P₀ :=
      bdd_mul_trtInd (h.integrable_outcome.sub h.integrable_regression)
    have hprod_eq : (fun o ↦ g₁ o * g₂ o) = w * r := by
      ext o; simp only [g₁, g₂, w, r, Pi.mul_apply, div_eq_mul_inv]; ring
    have hwr_int : Integrable (w * r) P₀ := by
      rw [← hprod_eq]; exact hg₁_lp.integrable_mul hg₂_lp
    have hce : P₀[w * r | MeasureTheory.covarSigma E] =ᵐ[P₀] 0 := by
      filter_upwards [condExp_mul_of_stronglyMeasurable_left hw_sm hwr_int hr_int,
        h.condExp_trtResid] with o h₁ h₂
      change P₀[w * r | MeasureTheory.covarSigma E] o =
        w o * P₀[r | MeasureTheory.covarSigma E] o at h₁
      rw [h₁, h₂, Pi.zero_apply, mul_zero]
    rw [hprod_eq, ← integral_condExp covarSigma_le_prod, integral_congr_ae hce,
      Pi.zero_def, integral_zero]
  have hsq_g₂ : ∫ o, (g₂ o) ^ 2 ∂P₀ = ∫ o, σ₁Sq o.1 / π₀ o.1 ∂P₀ := by
    let w₂ : E × Bool × ℝ → ℝ := fun o ↦ (π₀ o.1 ^ 2)⁻¹
    let r₂ : E × Bool × ℝ → ℝ := fun o ↦ MeasureTheory.trtInd o * (o.2.2 - μ₁ o.1) ^ 2
    have hw₂_sm : StronglyMeasurable[MeasureTheory.covarSigma E] w₂ :=
      (((h.measurable_propensity.pow_const 2).inv).comp
        (comap_measurable Prod.fst)).stronglyMeasurable
    have hr₂_int : Integrable r₂ P₀ :=
      bdd_mul_trtInd ((h.memLp_outcome.sub h.memLp_regression).integrable_sq)
    have hg₂_eq : (fun o ↦ (g₂ o) ^ 2) = w₂ * r₂ := by
      ext o
      have htrt_sq : MeasureTheory.trtInd o ^ 2 = MeasureTheory.trtInd o := by
        rw [sq, MeasureTheory.trtInd_mul_self]
      calc (g₂ o) ^ 2
          = MeasureTheory.trtInd o ^ 2 / π₀ o.1 ^ 2 * (o.2.2 - μ₁ o.1) ^ 2 := by
              simp only [g₂]; ring
        _ = (π₀ o.1 ^ 2)⁻¹ * (MeasureTheory.trtInd o * (o.2.2 - μ₁ o.1) ^ 2) := by
              rw [htrt_sq]; ring
    have hw₂r₂_int : Integrable (w₂ * r₂) P₀ := by
      rw [← hg₂_eq]; exact hg₂_lp.integrable_sq
    have hce₂ : P₀[w₂ * r₂ | MeasureTheory.covarSigma E] =ᵐ[P₀]
        fun o ↦ σ₁Sq o.1 / π₀ o.1 := by
      filter_upwards [condExp_mul_of_stronglyMeasurable_left hw₂_sm hw₂r₂_int hr₂_int,
        h.condExp_trtSqResid, h.ae_propensity_ne_zero] with o h₁ h₂ hne
      change P₀[w₂ * r₂ | MeasureTheory.covarSigma E] o =
        w₂ o * P₀[r₂ | MeasureTheory.covarSigma E] o at h₁
      rw [h₁, h₂]
      simp only [w₂]
      field_simp [hne]
    rw [hg₂_eq, ← integral_condExp covarSigma_le_prod, integral_congr_ae hce₂]
  have hexpand : (fun o ↦ (causalEIF P₀ π₀ μ₁ o) ^ 2) =
      fun o ↦ (g₁ o ^ 2 + 2 * (g₁ o * g₂ o)) + g₂ o ^ 2 := by
    ext o; simp only [causalEIF_apply, g₁, g₂]; ring
  have hint₁₂ : Integrable (fun o ↦ g₁ o ^ 2 + 2 * (g₁ o * g₂ o)) P₀ :=
    hg₁_lp.integrable_sq.add ((hg₁_lp.integrable_mul hg₂_lp).const_mul 2)
  have hadd₁ := integral_add hint₁₂ hg₂_lp.integrable_sq
  have hadd₂ := integral_add hg₁_lp.integrable_sq ((hg₁_lp.integrable_mul hg₂_lp).const_mul 2)
  have hcm := integral_const_mul (2 : ℝ) (fun o ↦ g₁ o * g₂ o) (μ := P₀)
  rw [integral_congr_ae (Eventually.of_forall (congrFun hexpand))]
  calc ∫ o, (g₁ o ^ 2 + 2 * (g₁ o * g₂ o)) + g₂ o ^ 2 ∂P₀
      = (∫ o, g₁ o ^ 2 + 2 * (g₁ o * g₂ o) ∂P₀) + ∫ o, g₂ o ^ 2 ∂P₀ := hadd₁
    _ = ((∫ o, g₁ o ^ 2 ∂P₀) + ∫ o, 2 * (g₁ o * g₂ o) ∂P₀) + ∫ o, g₂ o ^ 2 ∂P₀ := by
          congr 1
    _ = (∫ o, g₁ o ^ 2 ∂P₀) + ∫ o, σ₁Sq o.1 / π₀ o.1 ∂P₀ := by
          rw [hcm, hcross_zero, mul_zero, add_zero, hsq_g₂]
    _ = semiparametricEfficiencyBound P₀ π₀ μ₁ σ₁Sq := by
          rw [semiparametricEfficiencyBound_def,
            ProbabilityTheory.variance_eq_integral h.memLp_regression.aemeasurable]
          rfl

/-- Norm-squared form of the efficiency bound: $\|[\psi]\|_{L^2(P_0)}^2 = V_{\mathrm{eff}}$. -/
theorem norm_causalEIFLp_sq_eq_efficiencyBound {P₀ : Measure (E × Bool × ℝ)}
    [IsProbabilityMeasure P₀] {π₀ μ₁ σ₁Sq : E → ℝ} {η : ℝ}
    (h : HasCausalNuisances P₀ π₀ μ₁ σ₁Sq η) :
    ‖causalEIFLp h‖ ^ 2 = semiparametricEfficiencyBound P₀ π₀ μ₁ σ₁Sq := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def,
    ← integral_causalEIF_sq_eq_efficiencyBound h]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_causalEIFLp h] with o ho
  simp [ho, sq]

/-- Propensity-score tangent subspace $T_{\pi} = L^2(\sigma(X,A)) \cap L^2(\sigma(X))^\perp$
collecting conditional treatment scores given $X$. -/
noncomputable def propensityTangentSubspace (P₀ : Measure (E × Bool × ℝ)) :
    Submodule ℝ (Lp ℝ 2 P₀) :=
  MeasureTheory.condOrthogonalDiffL2 (MeasureTheory.covarSigma E)
    (MeasureTheory.covarTrtSigma E) P₀

/-- Definitional equality for `propensityTangentSubspace`. -/
theorem propensityTangentSubspace_def (P₀ : Measure (E × Bool × ℝ)) :
    propensityTangentSubspace P₀ =
      MeasureTheory.condOrthogonalDiffL2 (MeasureTheory.covarSigma E)
        (MeasureTheory.covarTrtSigma E) P₀ := rfl

/-- Membership characterization for `propensityTangentSubspace`. -/
@[simp, grind =]
theorem mem_propensityTangentSubspace_iff {P₀ : Measure (E × Bool × ℝ)} {g : Lp ℝ 2 P₀} :
    g ∈ propensityTangentSubspace P₀ ↔
      g ∈ lpMeas ℝ ℝ (MeasureTheory.covarTrtSigma E) 2 P₀ ∧
        g ∈ (lpMeas ℝ ℝ (MeasureTheory.covarSigma E) 2 P₀)ᗮ := Iff.rfl

/-- Semiparametric score tangent subspace when the propensity score $\pi_0$ is known:
$L^2_0(P_0) \cap T_\pi^\perp$. -/
noncomputable def knownPropensityScoreSubspace (P₀ : Measure (E × Bool × ℝ))
    [IsFiniteMeasure P₀] : Submodule ℝ (Lp ℝ 2 P₀) :=
  MeasureTheory.zeroMeanL2 P₀ ⊓ (propensityTangentSubspace P₀)ᗮ

/-- Definitional equality for `knownPropensityScoreSubspace`. -/
theorem knownPropensityScoreSubspace_def (P₀ : Measure (E × Bool × ℝ)) [IsFiniteMeasure P₀] :
    knownPropensityScoreSubspace P₀ =
      MeasureTheory.zeroMeanL2 P₀ ⊓ (propensityTangentSubspace P₀)ᗮ := rfl

/-- Membership characterization for `knownPropensityScoreSubspace`. -/
@[simp, grind =]
theorem mem_knownPropensityScoreSubspace_iff {P₀ : Measure (E × Bool × ℝ)}
    [IsFiniteMeasure P₀] {g : Lp ℝ 2 P₀} :
    g ∈ knownPropensityScoreSubspace P₀ ↔
      g ∈ MeasureTheory.zeroMeanL2 P₀ ∧ g ∈ (propensityTangentSubspace P₀)ᗮ := Iff.rfl

/-- `knownPropensityScoreSubspace P₀` is a closed linear subspace of $L^2(P_0)$. -/
theorem isClosed_knownPropensityScoreSubspace (P₀ : Measure (E × Bool × ℝ))
    [IsFiniteMeasure P₀] :
    IsClosed (knownPropensityScoreSubspace P₀ : Set (Lp ℝ 2 P₀)) :=
  (MeasureTheory.isClosed_zeroMeanL2 P₀).inter (Submodule.isClosed_orthogonal _)

/-- Completeness of `knownPropensityScoreSubspace P₀`. -/
instance instCompleteSpaceKnownPropensityScoreSubspace (P₀ : Measure (E × Bool × ℝ))
    [IsFiniteMeasure P₀] : CompleteSpace (knownPropensityScoreSubspace P₀) :=
  (isClosed_knownPropensityScoreSubspace P₀).completeSpace_coe

/-- Orthogonal projection availability onto `knownPropensityScoreSubspace P₀`. -/
instance instHasOrthogonalProjectionKnownPropensityScoreSubspace
    (P₀ : Measure (E × Bool × ℝ)) [IsFiniteMeasure P₀] :
    (knownPropensityScoreSubspace P₀).HasOrthogonalProjection := inferInstance

/-- **Hahn propensity orthogonality**: `causalEIFLp` already belongs to
`knownPropensityScoreSubspace P₀`. -/
theorem causalEIFLp_mem_knownPropensityScoreSubspace {P₀ : Measure (E × Bool × ℝ)}
    [IsProbabilityMeasure P₀] {π₀ μ₁ σ₁Sq : E → ℝ} {η : ℝ}
    (h : HasCausalNuisances P₀ π₀ μ₁ σ₁Sq η) :
    causalEIFLp h ∈ knownPropensityScoreSubspace P₀ := by
  rw [mem_knownPropensityScoreSubspace_iff]
  refine ⟨?_, ?_⟩
  · simpa only [causalEIFLp_def, causalEIF_def, targetMean_def] using
      MeasureTheory.aipwScore_true_toLp_mem_zeroMeanL2 h.measurable_propensity
        h.measurable_regression h.condExp_trtInd h.condExp_trtOutcome h.memLp_outcome
        h.memLp_regression h.overlap_pos h.ae_overlap
  · rw [Submodule.mem_orthogonal']
    intro g hg
    have hperp := MeasureTheory.inner_aipwScore_true_toLp_eq_zero h.measurable_propensity
      h.measurable_regression h.condExp_trtInd h.condExp_trtOutcome h.memLp_outcome
      h.memLp_regression h.overlap_pos h.ae_overlap hg
    have hlp_eq : causalEIFLp h =
        (MeasureTheory.memLp_aipwScore_true h.measurable_propensity
          h.memLp_outcome h.memLp_regression h.overlap_pos h.ae_overlap).toLp
            (MeasureTheory.aipwScore π₀ μ₁ (∫ o, μ₁ o.1 ∂P₀)) := by
      rw [Lp.ext_iff]
      filter_upwards [coeFn_causalEIFLp h,
        (MeasureTheory.memLp_aipwScore_true h.measurable_propensity
          h.memLp_outcome h.memLp_regression h.overlap_pos h.ae_overlap).coeFn_toLp] with o h₁ h₂
      rw [h₁, h₂, causalEIF_def, targetMean_def]
    rw [hlp_eq]
    exact hperp

/-- Projecting `causalEIFLp` onto `knownPropensityScoreSubspace P₀` leaves it unchanged. -/
@[simp]
theorem starProjection_knownPropensityScoreSubspace_causalEIFLp
    {P₀ : Measure (E × Bool × ℝ)} [IsProbabilityMeasure P₀] {π₀ μ₁ σ₁Sq : E → ℝ} {η : ℝ}
    (h : HasCausalNuisances P₀ π₀ μ₁ σ₁Sq η) :
    (knownPropensityScoreSubspace P₀).starProjection (causalEIFLp h) = causalEIFLp h :=
  Submodule.starProjection_eq_self_iff.mpr (causalEIFLp_mem_knownPropensityScoreSubspace h)

/-- **Hahn's propensity-score variance invariance**: the semiparametric efficiency bound is
identical whether the propensity score $\pi_0$ is unknown or known
($V_{\mathrm{eff}}^{\mathrm{known}\text{-}\pi} = V_{\mathrm{eff}}$). -/
theorem norm_starProjection_knownPropensityScoreSubspace_causalEIFLp_sq
    {P₀ : Measure (E × Bool × ℝ)} [IsProbabilityMeasure P₀] {π₀ μ₁ σ₁Sq : E → ℝ} {η : ℝ}
    (h : HasCausalNuisances P₀ π₀ μ₁ σ₁Sq η) :
    ‖(knownPropensityScoreSubspace P₀).starProjection (causalEIFLp h)‖ ^ 2 =
      semiparametricEfficiencyBound P₀ π₀ μ₁ σ₁Sq := by
  rw [starProjection_knownPropensityScoreSubspace_causalEIFLp,
    norm_causalEIFLp_sq_eq_efficiencyBound]

end EfficiencyAndHahn


end

end Papers.arxiv_2606_04276
