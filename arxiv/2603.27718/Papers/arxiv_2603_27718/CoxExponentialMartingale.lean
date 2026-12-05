module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heather Battey, Nancy Reid, "Induced
   replication and the assessment of models", arXiv:2603.27718 (v3),
   https://arxiv.org/abs/2603.27718. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Survival.CoxPartialLikelihood
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import TauCeti.Probability.Distributions.Exponential.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Cox Proportional Hazards Cumulative-Hazard Pushforward and Finite-Sample Martingale Identities

This module develops the survival-measure pushforward, order-invariance, exact finite-sample
weighted Bartlett and second-moment identities, and limiting population risk functionals for the
Cox proportional hazards model (Section 7, `secSynthetic`, `examplePH`, `eqPartialLik`,
`inducedRepl20261115.tex`, lines 682–716; note line 711 prints product index `l` with
`\mathscr{R}_j`) of H. S. Battey and N. Reid, *Induced replication and the assessment of models*
(`arXiv:2603.27718v3`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2603.27718».IsBaselineSurvival`, `IsCoxPHLaw`, `coxExpKernel`,
  `coxExpPiKernel`: continuous baseline survival laws on `[0, ∞)` and conditional
  proportional-hazards joint laws.
* `Papers.«arxiv-2603.27718».map_cumHazardFun_of_hasProportionalHazards`,
  `ae_order_iff_cumHazardFun_pi`: exact pushforward of conditional survival laws under
  `cumHazardFun μ₀` to `expMeasure (coxRelativeRisk β_star z)` and almost-sure invariance of
  risk sets, partial log-likelihood, score, and observed information.
* `Papers.«arxiv-2603.27718».coxWeightedScore`, `coxWeightedInfo`,
  `integral_coxWeightedScore_pi_expMeasure`, `integral_coxWeightedScore_sq_pi_expMeasure`:
  exact finite-sample Bartlett first-moment and martingale variance identities on independent
  exponential survival times for arbitrary bounded time weights.
* `Papers.«arxiv-2603.27718».coxAsympRiskZero`, `coxAsympRiskOne`, `coxAsympRiskTwo`,
  `coxAsympMean`, `coxAsympInfo`: limiting population risk-set functionals and asymptotic
  information quadratic form, with positivity and finite-dimensional coercivity bounds.
-/

public section

namespace Papers.arxiv_2603_27718

open MeasureTheory ProbabilityTheory TauCeti.Probability Set Filter
open scoped ENNReal NNReal Topology

/-! ### Baseline survival laws and proportional-hazards joint model -/

/-- A continuous probability distribution `μ₀` supported on `[0, ∞)` serving as baseline survival
law in the Cox proportional hazards model. -/
def IsBaselineSurvival (μ₀ : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ₀ ∧ NullSingletonClass μ₀ ∧ μ₀ (Iio 0) = 0

theorem isBaselineSurvival_def (μ₀ : Measure ℝ) :
    IsBaselineSurvival μ₀ ↔
      IsProbabilityMeasure μ₀ ∧ NullSingletonClass μ₀ ∧ μ₀ (Iio 0) = 0 := by rfl

/-- Markov kernel mapping a covariate vector `z : E` to `expMeasure (coxRelativeRisk β z)`. -/
noncomputable def coxExpKernel {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (β : E) : Kernel E ℝ :=
  Kernel.withDensity (Kernel.const E volume) fun z x ↦
    ENNReal.ofReal (exponentialPDFReal (coxRelativeRisk β z) x)

private lemma measurable_coxRelativeRisk {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E] (β : E) :
    Measurable (fun z : E ↦ coxRelativeRisk β z) := by
  have heq : (fun z : E ↦ coxRelativeRisk β z) = fun z ↦ Real.exp (inner ℝ β z) :=
    funext fun z ↦ coxRelativeRisk_def β z
  rw [heq]
  exact (Real.continuous_exp.comp (continuous_const.inner continuous_id)).measurable

private lemma measurable_uncurry_coxExpPDF {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E] (β : E) :
    Measurable (Function.uncurry fun (z : E) (x : ℝ) ↦
      ENNReal.ofReal (exponentialPDFReal (coxRelativeRisk β z) x)) := by
  have heq : (Function.uncurry fun (z : E) (x : ℝ) ↦
      ENNReal.ofReal (exponentialPDFReal (coxRelativeRisk β z) x)) =
      fun p : E × ℝ ↦ ENNReal.ofReal (if 0 ≤ p.2 then
        coxRelativeRisk β p.1 * Real.exp (-(coxRelativeRisk β p.1 * p.2)) else 0) := by
    ext ⟨z, x⟩
    simp [Function.uncurry, exponentialPDFReal, gammaPDFReal]
  rw [heq]
  refine Measurable.ennreal_ofReal (Measurable.ite (measurableSet_Ici.preimage measurable_snd)
    ?_ measurable_const)
  have hr : Measurable (fun p : E × ℝ ↦ coxRelativeRisk β p.1) :=
    (measurable_coxRelativeRisk β).comp measurable_fst
  exact hr.mul (Real.continuous_exp.measurable.comp (hr.mul measurable_snd).neg)

theorem coxExpKernel_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [OpensMeasurableSpace E] (β : E) (z : E) :
    coxExpKernel β z = expMeasure (coxRelativeRisk β z) := by
  rw [coxExpKernel, Kernel.withDensity_apply _ (measurable_uncurry_coxExpPDF β),
    Kernel.const_apply]
  rfl

instance isMarkovKernel_coxExpKernel {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [OpensMeasurableSpace E] (β : E) :
    IsMarkovKernel (coxExpKernel β) where
  isProbabilityMeasure z := by
    rw [coxExpKernel_apply]
    exact isProbabilityMeasure_expMeasure (coxRelativeRisk_pos β z)

/-- Joint `(T, Z)` observation law on `ℝ × E` satisfying the Cox proportional hazards model with
baseline survival `μ₀`, regression parameter `β_star`, and bounded covariates. -/
def IsCoxPHLaw {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (μ : Measure (ℝ × E)) (μ₀ : Measure ℝ) (β_star : E) : Prop :=
  IsProbabilityMeasure μ ∧
    ∃ (C : ℝ) (κ : Kernel E ℝ),
      IsMarkovKernel κ ∧
      μ = ((μ.map Prod.snd) ⊗ₘ κ).map Prod.swap ∧
      (∀ᵐ z ∂(μ.map Prod.snd), ‖z‖ ≤ C) ∧
      ∀ z : E, HasProportionalHazards (κ z) μ₀ (coxRelativeRisk β_star z)

theorem isCoxPHLaw_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (μ : Measure (ℝ × E)) (μ₀ : Measure ℝ) (β_star : E) :
    IsCoxPHLaw μ μ₀ β_star ↔
      IsProbabilityMeasure μ ∧
        ∃ (C : ℝ) (κ : Kernel E ℝ),
          IsMarkovKernel κ ∧
          μ = ((μ.map Prod.snd) ⊗ₘ κ).map Prod.swap ∧
          (∀ᵐ z ∂(μ.map Prod.snd), ‖z‖ ≤ C) ∧
          ∀ z : E, HasProportionalHazards (κ z) μ₀ (coxRelativeRisk β_star z) := by
  rfl

/-! ### Pushforward of proportional-hazards laws under `cumHazardFun μ₀` -/

private lemma measurable_cumHazardFun_local (μ₀ : Measure ℝ) : Measurable (cumHazardFun μ₀) := by
  have heq : cumHazardFun μ₀ = fun t ↦ -Real.log (survivalFun μ₀ t) :=
    funext fun t ↦ cumHazardFun_def μ₀ t
  rw [heq]
  exact (Real.measurable_log.comp (measurable_survivalFun μ₀)).neg

private lemma exists_survivalFun_eq_exp_neg {μ₀ : Measure ℝ} (h₀ : IsBaselineSurvival μ₀)
    {x : ℝ} (hx : 0 ≤ x) :
    ∃ t : ℝ, survivalFun μ₀ t = Real.exp (-x) := by
  rcases h₀ with ⟨hprob, hnull, hIio⟩
  have hS0 : survivalFun μ₀ 0 = 1 := survivalFun_zero_eq_one_of_measure_Iio_eq_zero hIio
  have hcont : Continuous (survivalFun μ₀) := continuous_survivalFun_of_noAtoms μ₀
  have hexp_le : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)
  have hexp_pos : 0 < Real.exp (-x) := Real.exp_pos (-x)
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp
    ((tendsto_survivalFun_atTop μ₀).eventually (gt_mem_nhds hexp_pos))
  let T' := max T 0
  have hT'_nn : 0 ≤ T' := le_max_right T 0
  have hST' : survivalFun μ₀ T' ≤ Real.exp (-x) := (hT T' (le_max_left T 0)).le
  have hmem : Real.exp (-x) ∈ Icc (survivalFun μ₀ T') (survivalFun μ₀ 0) :=
    ⟨hST', by linarith⟩
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc' hT'_nn hcont.continuousOn hmem
  exact ⟨t, ht⟩

private lemma measure_survivalFun_eq_zero_of_hasProportionalHazards {μ₀ ν : Measure ℝ}
    (h₀ : IsBaselineSurvival μ₀) [IsProbabilityMeasure ν] {θ : ℝ}
    (hph : HasProportionalHazards ν μ₀ θ) :
    ν {t : ℝ | survivalFun μ₀ t = 0} = 0 := by
  let A₀ : Set ℝ := {t : ℝ | survivalFun μ₀ t = 0}
  suffices hreal : ν.real A₀ = 0 by
    rwa [Measure.real, ENNReal.toReal_eq_zero_iff, or_iff_left (measure_ne_top ν A₀)] at hreal
  refine le_antisymm ?_ measureReal_nonneg
  have hlim : Tendsto (fun k : ℕ ↦ Real.exp (-(θ * (k : ℝ)))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp
        (Filter.Tendsto.const_mul_atTop hph.pos tendsto_natCast_atTop_atTop))
  refine le_of_tendsto_of_tendsto tendsto_const_nhds hlim
    (Filter.Eventually.of_forall fun k : ℕ ↦ ?_)
  obtain ⟨u, hu⟩ := exists_survivalFun_eq_exp_neg h₀ (Nat.cast_nonneg k)
  have hsub : A₀ ⊆ Ioi u := fun t (ht : survivalFun μ₀ t = 0) ↦ by
    by_contra hle
    simp only [mem_Ioi, not_lt] at hle
    have hge := antitone_survivalFun μ₀ hle
    rw [ht, hu] at hge
    linarith [Real.exp_pos (-(k : ℝ))]
  calc ν.real A₀ ≤ ν.real (Ioi u) := measureReal_mono hsub
    _ = survivalFun ν u := (survivalFun_eq_measureReal_Ioi ν u).symm
    _ = survivalFun μ₀ u ^ θ := hph.survivalFun_eq u
    _ = Real.exp (-↑k) ^ θ := by rw [hu]
    _ = Real.exp (-(θ * ↑k)) := by rw [← Real.exp_mul]; congr 1; ring

/-- Under `IsBaselineSurvival μ₀` and `HasProportionalHazards ν μ₀ θ`, the cumulative hazard
`cumHazardFun μ₀` pushes `ν` forward to `expMeasure θ`. -/
theorem map_cumHazardFun_of_hasProportionalHazards {μ₀ ν : Measure ℝ}
    (h₀ : IsBaselineSurvival μ₀) [IsProbabilityMeasure ν] {θ : ℝ}
    (hph : HasProportionalHazards ν μ₀ θ) :
    ν.map (cumHazardFun μ₀) = expMeasure θ := by
  have _ : IsProbabilityMeasure (expMeasure θ) := isProbabilityMeasure_expMeasure hph.pos
  have hmeas_lam : Measurable (cumHazardFun μ₀) := measurable_cumHazardFun_local μ₀
  have _ : IsProbabilityMeasure (ν.map (cumHazardFun μ₀)) :=
    (Measure.isProbabilityMeasure_map_iff hmeas_lam.aemeasurable).mpr inferInstance
  rcases h₀ with ⟨hprob₀, hnull₀, hIio₀⟩
  have h₀' : IsBaselineSurvival μ₀ := ⟨hprob₀, hnull₀, hIio₀⟩
  have hcont₀ : Continuous (survivalFun μ₀) := continuous_survivalFun_of_noAtoms μ₀
  have hnullA : ν {t : ℝ | survivalFun μ₀ t = 0} = 0 :=
    measure_survivalFun_eq_zero_of_hasProportionalHazards h₀' hph
  refine Measure.eq_of_cdf _ _ ?_
  ext x
  rw [cdf_eq_real, map_measureReal_apply hmeas_lam measurableSet_Iic, cdf_expMeasure_eq hph.pos x]
  by_cases hx : 0 ≤ x
  · rw [ite_eq_left hx]
    let L : Set ℝ := {t : ℝ | survivalFun μ₀ t = Real.exp (-x)}
    have hL_ne : L.Nonempty := exists_survivalFun_eq_exp_neg h₀' hx
    have hL_closed : IsClosed L := isClosed_eq hcont₀ continuous_const
    obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp
      ((tendsto_survivalFun_atTop μ₀).eventually (gt_mem_nhds (Real.exp_pos (-x))))
    have hL_bdd : BddAbove L := ⟨T, fun t (ht : survivalFun μ₀ t = Real.exp (-x)) ↦ by
      by_contra! hgt
      linarith [hT t hgt.le]⟩
    let t_star := sSup L
    have ht_star : survivalFun μ₀ t_star = Real.exp (-x) := hL_closed.csSup_mem hL_ne hL_bdd
    have hsub1 : Iic t_star ⊆ cumHazardFun μ₀ ⁻¹' Iic x := fun t (ht : t ≤ t_star) ↦ by
      simp only [mem_preimage, mem_Iic, cumHazardFun_def]
      have hge : Real.exp (-x) ≤ survivalFun μ₀ t := ht_star ▸ antitone_survivalFun μ₀ ht
      have hlog := Real.log_le_log (Real.exp_pos (-x)) hge
      rw [Real.log_exp] at hlog
      linarith
    have hsub2 : cumHazardFun μ₀ ⁻¹' Iic x ⊆ Iic t_star ∪ {t : ℝ | survivalFun μ₀ t = 0} := by
      intro t ht
      simp only [mem_preimage, mem_Iic, cumHazardFun_def] at ht
      simp only [mem_union, mem_Iic, mem_ofPred_eq]
      by_cases hle : t ≤ t_star
      · exact Or.inl hle
      · push Not at hle
        right
        by_contra hne0
        have hpos : 0 < survivalFun μ₀ t :=
          lt_of_le_of_ne (survivalFun_nonneg μ₀ t) (Ne.symm hne0)
        have hlt_exp : survivalFun μ₀ t < Real.exp (-x) := by
          have hle_exp : survivalFun μ₀ t ≤ Real.exp (-x) :=
            ht_star ▸ antitone_survivalFun μ₀ hle.le
          refine lt_of_le_of_ne hle_exp fun heq ↦ ?_
          exact not_le_of_gt hle (le_csSup hL_bdd heq)
        have hlog := Real.log_lt_log hpos hlt_exp
        rw [Real.log_exp] at hlog
        linarith
    have hreal_eq : ν.real (cumHazardFun μ₀ ⁻¹' Iic x) = ν.real (Iic t_star) := by
      refine le_antisymm ?_ (measureReal_mono hsub1)
      calc ν.real (cumHazardFun μ₀ ⁻¹' Iic x)
          ≤ ν.real (Iic t_star ∪ {t : ℝ | survivalFun μ₀ t = 0}) := measureReal_mono hsub2
        _ ≤ ν.real (Iic t_star) + ν.real {t : ℝ | survivalFun μ₀ t = 0} :=
            measureReal_union_le _ _
        _ = ν.real (Iic t_star) := by simp [Measure.real, hnullA]
    rw [hreal_eq, ← cdf_eq_real, ← sub_sub_cancel 1 (cdf ν t_star), ← survivalFun_def,
      hph.survivalFun_eq t_star, ht_star, ← Real.exp_mul, neg_mul, mul_comm x θ]
  · rw [ite_eq_right hx]
    have hemp : cumHazardFun μ₀ ⁻¹' Iic x = ∅ :=
      eq_empty_of_forall_notMem fun t (ht : cumHazardFun μ₀ t ≤ x) ↦
        not_le.mpr (lt_of_lt_of_le (not_le.mp hx) (cumHazardFun_nonneg μ₀ t)) ht
    simp [hemp]

/-- Under `IsBaselineSurvival μ₀` and `IsCoxPHLaw μ μ₀ β_star`, mapping `(T, Z) ↦ (Λ₀(T), Z)`
transforms `μ` into `((μ.map Prod.snd) ⊗ₘ coxExpKernel β_star).map Prod.swap`. -/
theorem map_cumHazardFun_prod_of_isCoxPHLaw {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : Measure (ℝ × E)} {μ₀ : Measure ℝ} {β_star : E}
    (h₀ : IsBaselineSurvival μ₀) (hph : IsCoxPHLaw μ μ₀ β_star) :
    μ.map (fun p : ℝ × E ↦ (cumHazardFun μ₀ p.1, p.2)) =
      ((μ.map Prod.snd) ⊗ₘ coxExpKernel β_star).map Prod.swap := by
  rcases hph with ⟨hprob, C, κ, hκ, hcomp, _, hκ_ph⟩
  have _ : IsProbabilityMeasure (μ.map Prod.snd) :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr hprob
  have hmeas_lam : Measurable (cumHazardFun μ₀) := measurable_cumHazardFun_local μ₀
  have hswap_comm : (fun p : ℝ × E ↦ (cumHazardFun μ₀ p.1, p.2)) ∘ Prod.swap =
      Prod.swap ∘ Prod.map id (cumHazardFun μ₀) :=
    funext fun ⟨_, _⟩ ↦ Prod.ext rfl rfl
  have hm1 : Measurable (fun p : ℝ × E ↦ (cumHazardFun μ₀ p.1, p.2)) :=
    (hmeas_lam.comp measurable_fst).prodMk measurable_snd
  have hm2 : Measurable (Prod.map (id : E → E) (cumHazardFun μ₀)) :=
    measurable_id.prodMap hmeas_lam
  conv_lhs => rw [hcomp]
  rw [Measure.map_map hm1 measurable_swap, hswap_comm, ← Measure.map_map measurable_swap hm2]
  congr 1
  refine Measure.ext_prod fun {A B} hA hB ↦ ?_
  rw [Measure.map_apply hm2 (hA.prod hB), Measure.compProd_apply ((hA.prod hB).preimage hm2),
    Measure.compProd_apply (hA.prod hB)]
  refine lintegral_congr fun z ↦ ?_
  by_cases hz : z ∈ A
  · have hpre1 : Prod.mk z ⁻¹' (Prod.map id (cumHazardFun μ₀) ⁻¹' (A ×ˢ B)) =
        cumHazardFun μ₀ ⁻¹' B := by ext t; simp [hz]
    have hpre2 : Prod.mk z ⁻¹' (A ×ˢ B) = B := by ext t; simp [hz]
    rw [hpre1, hpre2, ← Measure.map_apply hmeas_lam hB,
      map_cumHazardFun_of_hasProportionalHazards h₀ (hκ_ph z), coxExpKernel_apply]
  · have hpre1 : Prod.mk z ⁻¹' (Prod.map id (cumHazardFun μ₀) ⁻¹' (A ×ˢ B)) = ∅ := by
      ext t; simp [hz]
    have hpre2 : Prod.mk z ⁻¹' (A ×ˢ B) = ∅ := by ext t; simp [hz]
    simp [hpre1, hpre2]

/-! ### Order-invariance and product-kernel Fubini bridge -/

section OrderInvariance

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem coxRiskSet_congr_order {t₁ t₂ : ι → ℝ} (hord : ∀ i j, t₁ i ≤ t₁ j ↔ t₂ i ≤ t₂ j)
    (i : ι) : coxRiskSet t₁ i = coxRiskSet t₂ i := by
  ext j; simp [mem_coxRiskSet_iff, hord]

theorem coxRiskSum_congr_order {t₁ t₂ : ι → ℝ} (hord : ∀ i j, t₁ i ≤ t₁ j ↔ t₂ i ≤ t₂ j)
    (z : ι → E) (β : E) (i : ι) : coxRiskSum t₁ z β i = coxRiskSum t₂ z β i := by
  simp only [coxRiskSum_def, coxRiskSet_congr_order hord i]

theorem coxRiskWeight_congr_order {t₁ t₂ : ι → ℝ} (hord : ∀ i j, t₁ i ≤ t₁ j ↔ t₂ i ≤ t₂ j)
    (z : ι → E) (β : E) (i j : ι) : coxRiskWeight t₁ z β i j = coxRiskWeight t₂ z β i j := by
  simp only [coxRiskWeight_eq_ite, hord, coxRiskSum_congr_order hord]

theorem coxRiskMean_congr_order {t₁ t₂ : ι → ℝ} (hord : ∀ i j, t₁ i ≤ t₁ j ↔ t₂ i ≤ t₂ j)
    (z : ι → E) (β : E) (i : ι) : coxRiskMean t₁ z β i = coxRiskMean t₂ z β i := by
  simp only [coxRiskMean_def, coxRiskSet_congr_order hord i, coxRiskWeight_congr_order hord]

theorem coxPartialLogLikelihood_congr_order {t₁ t₂ : ι → ℝ}
    (hord : ∀ i j, t₁ i ≤ t₁ j ↔ t₂ i ≤ t₂ j) (δ : ι → Bool) (z : ι → E) (β : E) :
    coxPartialLogLikelihood t₁ δ z β = coxPartialLogLikelihood t₂ δ z β := by
  simp only [coxPartialLogLikelihood_def, coxRiskSum_congr_order hord]

theorem coxScore_congr_order {t₁ t₂ : ι → ℝ} (hord : ∀ i j, t₁ i ≤ t₁ j ↔ t₂ i ≤ t₂ j)
    (δ : ι → Bool) (z : ι → E) (β : E) :
    coxScore t₁ δ z β = coxScore t₂ δ z β := by
  simp only [coxScore_def, coxRiskMean_congr_order hord]

theorem coxInfoQuadForm_congr_order {t₁ t₂ : ι → ℝ} (hord : ∀ i j, t₁ i ≤ t₁ j ↔ t₂ i ≤ t₂ j)
    (δ : ι → Bool) (z : ι → E) (β v : E) :
    coxInfoQuadForm t₁ δ z β v = coxInfoQuadForm t₂ δ z β v := by
  simp only [coxInfoQuadForm_def, coxRiskSet_congr_order hord, coxRiskWeight_congr_order hord,
    coxRiskMean_congr_order hord]

end OrderInvariance

/-- Almost-sure order equivalence `T_i ≤ T_j ↔ Λ₀(T_i) ≤ Λ₀(T_j)` across all `i, j : Fin n`
for i.i.d. observations under `IsBaselineSurvival μ₀` and `IsCoxPHLaw μ μ₀ β_star`. -/
theorem ae_order_iff_cumHazardFun_pi {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure (ℝ × E)} {μ₀ : Measure ℝ}
    {β_star : E} (h₀ : IsBaselineSurvival μ₀) (hph : IsCoxPHLaw μ μ₀ β_star)
    {n : ℕ} {obs : Ω → Fin n → ℝ × E}
    (hobs : HasLaw obs (Measure.pi fun _ ↦ μ) P) :
    ∀ᵐ ω ∂P, ∀ i j : Fin n,
      (obs ω i).1 ≤ (obs ω j).1 ↔
        cumHazardFun μ₀ (obs ω i).1 ≤ cumHazardFun μ₀ (obs ω j).1 := by
  have _ := hph.1
  have _ : IsProbabilityMeasure (μ.map Prod.snd) :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr hph.1
  have hmeas_lam : Measurable (cumHazardFun μ₀) := measurable_cumHazardFun_local μ₀
  let φ : ℝ × E → ℝ × E := fun p ↦ (cumHazardFun μ₀ p.1, p.2)
  have hφ : Measurable φ := (hmeas_lam.comp measurable_fst).prodMk measurable_snd
  have hmap_φ : μ.map φ = ((μ.map Prod.snd) ⊗ₘ coxExpKernel β_star).map Prod.swap :=
    map_cumHazardFun_prod_of_isCoxPHLaw h₀ hph
  have hkern_meas : Measurable (fun z : E ↦ expMeasure (coxRelativeRisk β_star z)) := by
    have heq : (fun z : E ↦ expMeasure (coxRelativeRisk β_star z)) =
        (coxExpKernel β_star : E → Measure ℝ) :=
      funext fun z ↦ (coxExpKernel_apply β_star z).symm
    rw [heq]; exact (coxExpKernel β_star).measurable
  let ν_lam : Measure ℝ := (μ.map Prod.snd).bind (fun z ↦ expMeasure (coxRelativeRisk β_star z))
  have hν_prob : IsProbabilityMeasure ν_lam := by
    refine ⟨?_⟩
    rw [Measure.bind_apply MeasurableSet.univ hkern_meas.aemeasurable]
    have : (fun z ↦ expMeasure (coxRelativeRisk β_star z) univ) = fun _ ↦ 1 := by
      ext z; have _ := isProbabilityMeasure_expMeasure (coxRelativeRisk_pos β_star z)
      exact measure_univ
    simp_rw [this]; simp [measure_univ]
  have hν_null : NullSingletonClass ν_lam := ⟨fun x ↦ by
    rw [Measure.bind_apply (measurableSet_singleton x) hkern_meas.aemeasurable]
    simp⟩
  have hν_pos : ∀ᵐ x ∂ν_lam, 0 < x := by
    rw [ae_iff]
    change ν_lam (Ioi 0)ᶜ = 0
    rw [Measure.bind_apply measurableSet_Ioi.compl hkern_meas.aemeasurable]
    have h0 : ∀ z, expMeasure (coxRelativeRisk β_star z) (Ioi 0)ᶜ = 0 :=
      fun z ↦ ae_iff.mp (ae_pos_expMeasure _)
    simp_rw [h0]; simp
  have hfst_law : ∀ i : Fin n, HasLaw (fun ω ↦ cumHazardFun μ₀ (obs ω i).1) ν_lam P := by
    intro i
    have hi : HasLaw (fun ω ↦ obs ω i) μ P := (measurePreserving_eval _ i).hasLaw.comp hobs
    have hcomp_i : HasLaw (fun ω ↦ (cumHazardFun μ₀ (obs ω i).1, (obs ω i).2))
        (((μ.map Prod.snd) ⊗ₘ coxExpKernel β_star).map Prod.swap) P := by
      rw [← hmap_φ]; exact (hasLaw_map hφ.aemeasurable).comp hi
    have h1 := (hasLaw_map measurable_fst.aemeasurable).comp hcomp_i
    refine ⟨h1.aemeasurable, h1.map_eq.trans ?_⟩
    rw [Measure.map_map measurable_fst measurable_swap]
    have h_eq : (Prod.fst ∘ (Prod.swap : E × ℝ → ℝ × E)) = Prod.snd := rfl
    rw [h_eq]
    refine Measure.ext fun A hA ↦ ?_
    rw [Measure.map_apply measurable_snd hA,
      Measure.compProd_apply (hA.preimage measurable_snd),
      Measure.bind_apply hA hkern_meas.aemeasurable]
    refine lintegral_congr fun z ↦ ?_
    rw [coxExpKernel_apply]; rfl
  have hae_pos : ∀ᵐ ω ∂P, ∀ i : Fin n, 0 < cumHazardFun μ₀ (obs ω i).1 :=
    ae_all_iff.mpr fun i ↦ ((hfst_law i).ae_iff measurableSet_Ioi.mem).mpr hν_pos
  have hae_ne : ∀ᵐ ω ∂P, ∀ i j : Fin n, i ≠ j →
      cumHazardFun μ₀ (obs ω i).1 ≠ cumHazardFun μ₀ (obs ω j).1 := by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j; rw [ae_all_iff]; intro hij
    have hp := iIndepFun_pi (μ := fun _ : Fin n ↦ μ) (fun _ ↦ measurable_id.aemeasurable)
    have hind : IndepFun (fun ω ↦ obs ω i) (fun ω ↦ obs ω j) P := by
      have hind0 : IndepFun (fun x : Fin n → ℝ × E ↦ x i) (fun x : Fin n → ℝ × E ↦ x j)
          (Measure.pi fun _ ↦ μ) := hp.indepFun hij
      rw [indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable
        (measurable_pi_apply j).aemeasurable] at hind0
      have hi_m : AEMeasurable (fun ω ↦ obs ω i) P :=
        (measurable_pi_apply i).comp_aemeasurable hobs.aemeasurable
      have hj_m : AEMeasurable (fun ω ↦ obs ω j) P :=
        (measurable_pi_apply j).comp_aemeasurable hobs.aemeasurable
      rw [indepFun_iff_map_prod_eq_prod_map_map hi_m hj_m]
      have h1 : (fun ω ↦ (obs ω i, obs ω j)) =
          (fun x : Fin n → ℝ × E ↦ (x i, x j)) ∘ obs := rfl
      have h2 : (fun ω ↦ obs ω i) = (fun x : Fin n → ℝ × E ↦ x i) ∘ obs := rfl
      have h3 : (fun ω ↦ obs ω j) = (fun x : Fin n → ℝ × E ↦ x j) ∘ obs := rfl
      have hij_m : Measurable (fun x : Fin n → ℝ × E ↦ (x i, x j)) :=
        (measurable_pi_apply i).prodMk (measurable_pi_apply j)
      rw [h1, h2, h3,
        ← AEMeasurable.map_map_of_aemeasurable hij_m.aemeasurable hobs.aemeasurable,
        ← AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply i).aemeasurable
          hobs.aemeasurable,
        ← AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply j).aemeasurable
          hobs.aemeasurable,
        hobs.map_eq, hind0]
    have hind_lam : IndepFun (fun ω ↦ cumHazardFun μ₀ (obs ω i).1)
        (fun ω ↦ cumHazardFun μ₀ (obs ω j).1) P :=
      hind.comp (hmeas_lam.comp measurable_fst) (hmeas_lam.comp measurable_fst)
    have hpair : HasLaw (fun ω ↦ (cumHazardFun μ₀ (obs ω i).1, cumHazardFun μ₀ (obs ω j).1))
        (ν_lam.prod ν_lam) P := hind_lam.hasLaw_prod (hfst_law i) (hfst_law j)
    have hdiag_meas : MeasurableSet {q : ℝ × ℝ | q.1 = q.2} :=
      measurableSet_eq_fun measurable_fst measurable_snd
    have hdiag_null : (ν_lam.prod ν_lam) {q : ℝ × ℝ | q.1 = q.2} = 0 := by
      rw [Measure.prod_apply hdiag_meas]
      have hslice : ∀ x : ℝ, ν_lam (Prod.mk x ⁻¹' {q : ℝ × ℝ | q.1 = q.2}) = 0 := fun x ↦ by
        have hpre : Prod.mk x ⁻¹' {q : ℝ × ℝ | q.1 = q.2} = {x} := by ext y; simp [eq_comm]
        rw [hpre]; exact measure_singleton x
      simp_rw [hslice]; simp
    have hcompl_ae : ∀ᵐ q ∂(ν_lam.prod ν_lam), q.1 ≠ q.2 := by
      rw [ae_iff]; convert hdiag_null using 2; ext q; simp
    exact (hpair.ae_iff hdiag_meas.compl.mem).mpr hcompl_ae
  filter_upwards [hae_pos, hae_ne] with ω hpos hne i j
  rcases eq_or_ne i j with rfl | hij
  · exact ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  · have hSi : 0 < survivalFun μ₀ (obs ω i).1 := by
      refine lt_of_le_of_ne (survivalFun_nonneg μ₀ _) fun heq ↦ ?_
      have h0i := cumHazardFun_of_survivalFun_eq_zero heq.symm
      linarith [hpos i]
    have hSj : 0 < survivalFun μ₀ (obs ω j).1 := by
      refine lt_of_le_of_ne (survivalFun_nonneg μ₀ _) fun heq ↦ ?_
      have h0j := cumHazardFun_of_survivalFun_eq_zero heq.symm
      linarith [hpos j]
    refine ⟨fun hle ↦ monotoneOn_cumHazardFun μ₀ hSi hSj hle, fun hle ↦ ?_⟩
    have hlt : cumHazardFun μ₀ (obs ω i).1 < cumHazardFun μ₀ (obs ω j).1 :=
      lt_of_le_of_ne hle (hne i j hij)
    rw [cumHazardFun_def, cumHazardFun_def] at hlt
    have hlog : Real.log (survivalFun μ₀ (obs ω j).1) < Real.log (survivalFun μ₀ (obs ω i).1) :=
      by linarith
    have hSlt : survivalFun μ₀ (obs ω j).1 < survivalFun μ₀ (obs ω i).1 :=
      (Real.log_lt_log_iff hSj hSi).mp hlog
    by_contra! hgt
    exact not_le_of_gt hSlt (antitone_survivalFun μ₀ hgt.le)

/-- Product Markov kernel mapping covariates `z : Fin n → E` to the product of independent
exponential laws `Measure.pi (fun i ↦ expMeasure (coxRelativeRisk β (z i)))`. -/
noncomputable def coxExpPiKernel {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (n : ℕ) (β : E) :
    Kernel (Fin n → E) (Fin n → ℝ) :=
  Kernel.withDensity (Kernel.const (Fin n → E) volume) fun z e ↦
    ∏ i : Fin n, exponentialPDF (coxRelativeRisk β (z i)) (e i)

private lemma measurable_uncurry_coxExpPiPDF {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E] (n : ℕ) (β : E) :
    Measurable (Function.uncurry fun (z : Fin n → E) (e : Fin n → ℝ) ↦
      ∏ i : Fin n, exponentialPDF (coxRelativeRisk β (z i)) (e i)) := by
  have heq : (Function.uncurry fun (z : Fin n → E) (e : Fin n → ℝ) ↦
      ∏ i : Fin n, exponentialPDF (coxRelativeRisk β (z i)) (e i)) =
      fun p : (Fin n → E) × (Fin n → ℝ) ↦
        ∏ i : Fin n, Function.uncurry (fun (z : E) (x : ℝ) ↦
          ENNReal.ofReal (exponentialPDFReal (coxRelativeRisk β z) x)) (p.1 i, p.2 i) := by
    ext ⟨z, e⟩; rfl
  rw [heq]
  refine Finset.measurable_prod Finset.univ fun i _ ↦ ?_
  exact (measurable_uncurry_coxExpPDF β).comp
    (((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd))

theorem coxExpPiKernel_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [OpensMeasurableSpace E] (n : ℕ) (β : E) (z : Fin n → E) :
    coxExpPiKernel n β z = Measure.pi fun i : Fin n ↦ expMeasure (coxRelativeRisk β (z i)) := by
  rw [coxExpPiKernel, Kernel.withDensity_apply _ (measurable_uncurry_coxExpPiPDF n β),
    Kernel.const_apply]
  have hmeas_pdf : ∀ i : Fin n, Measurable (exponentialPDF (coxRelativeRisk β (z i))) := fun i ↦ by
    have heq : exponentialPDF (coxRelativeRisk β (z i)) =
        fun x ↦ ENNReal.ofReal (exponentialPDFReal (coxRelativeRisk β (z i)) x) := rfl
    rw [heq]
    exact (measurable_uncurry_coxExpPDF β).comp (measurable_const.prodMk measurable_id)
  have _ : ∀ i : Fin n, SigmaFinite ((volume : Measure ℝ).withDensity
      (exponentialPDF (coxRelativeRisk β (z i)))) := fun i ↦ by
    rw [← expMeasure_eq_withDensity]
    have _ := isProbabilityMeasure_expMeasure (coxRelativeRisk_pos β (z i))
    infer_instance
  rw [MeasureTheory.volume_pi,
    ← TauCeti.pi_withDensity (fun _ : Fin n ↦ (volume : Measure ℝ)) hmeas_pdf]
  simp_rw [expMeasure_eq_withDensity]

instance isMarkovKernel_coxExpPiKernel {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [OpensMeasurableSpace E] (n : ℕ) (β : E) :
    IsMarkovKernel (coxExpPiKernel n β) where
  isProbabilityMeasure z := by
    rw [coxExpPiKernel_apply]
    have _ : ∀ i : Fin n, IsProbabilityMeasure (expMeasure (coxRelativeRisk β (z i))) :=
      fun i ↦ isProbabilityMeasure_expMeasure (coxRelativeRisk_pos β (z i))
    infer_instance

/-- Fubini disintegration of the `n`-fold i.i.d. transformed Cox sample law into covariate product
measure followed by independent conditional exponential failure times. -/
theorem pi_coxExpKernel_eq_map {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [OpensMeasurableSpace E] (n : ℕ) (μ_Z : Measure E)
    [IsProbabilityMeasure μ_Z] (β : E) :
    (Measure.pi fun _ : Fin n ↦ ((μ_Z ⊗ₘ coxExpKernel β).map Prod.swap)) =
      ((Measure.pi fun _ : Fin n ↦ μ_Z) ⊗ₘ coxExpPiKernel n β).map
        (fun p : (Fin n → E) × (Fin n → ℝ) ↦ fun i ↦ (p.2 i, p.1 i)) := by
  let φ : (Fin n → E) × (Fin n → ℝ) → (Fin n → ℝ × E) := fun p i ↦ (p.2 i, p.1 i)
  have hφ : Measurable φ :=
    measurable_pi_iff.mpr fun i ↦
      ((measurable_pi_apply i).comp measurable_snd).prodMk
        ((measurable_pi_apply i).comp measurable_fst)
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply hφ (MeasurableSet.univ_pi hs),
    Measure.compProd_apply ((MeasurableSet.univ_pi hs).preimage hφ)]
  have hslice : ∀ z : Fin n → E,
      coxExpPiKernel n β z (Prod.mk z ⁻¹' (φ ⁻¹' Set.univ.pi s)) =
        ∏ i : Fin n, coxExpKernel β (z i) (Prod.mk (z i) ⁻¹' (Prod.swap ⁻¹' s i)) := by
    intro z
    rw [coxExpPiKernel_apply]
    have _ : ∀ i : Fin n, IsProbabilityMeasure (expMeasure (coxRelativeRisk β (z i))) :=
      fun i ↦ isProbabilityMeasure_expMeasure (coxRelativeRisk_pos β (z i))
    have hpre : Prod.mk z ⁻¹' (φ ⁻¹' Set.univ.pi s) =
        Set.univ.pi (fun i : Fin n ↦ Prod.mk (z i) ⁻¹' (Prod.swap ⁻¹' s i)) := by
      ext e; simp [φ]
    rw [hpre, Measure.pi_pi]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [coxExpKernel_apply]
  simp_rw [hslice]
  have hmeas_g : ∀ i : Fin n,
      Measurable (fun z_i : E ↦ coxExpKernel β z_i (Prod.mk z_i ⁻¹' (Prod.swap ⁻¹' s i))) :=
    fun i ↦ Kernel.measurable_kernel_prodMk_left ((hs i).preimage measurable_swap)
  rw [TauCeti.lintegral_fintype_prod_eq_prod _ hmeas_g]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Measure.map_apply measurable_swap (hs i),
    Measure.compProd_apply ((hs i).preimage measurable_swap)]

/-! ### Exact finite-sample weighted Bartlett and second-moment identities -/

/-- Weighted risk-set mean `(∑_{j ∈ R_i} r_j w_j) / (∑_{j ∈ R_i} r_j)` on survival times
`e : Fin n → ℝ` with hazard rates `r : Fin n → ℝ` and scalar weights `w : Fin n → ℝ`. -/
noncomputable def coxWeightedMean {n : ℕ} (r w : Fin n → ℝ) (e : Fin n → ℝ) (i : Fin n) : ℝ :=
  (∑ j ∈ coxRiskSet e i, r j * w j) / (∑ j ∈ coxRiskSet e i, r j)

theorem coxWeightedMean_def {n : ℕ} (r w : Fin n → ℝ) :
    coxWeightedMean r w = fun e i ↦
      (∑ j ∈ coxRiskSet e i, r j * w j) / (∑ j ∈ coxRiskSet e i, r j) := by rfl

@[simp]
theorem coxWeightedMean_apply {n : ℕ} (r w : Fin n → ℝ) (e : Fin n → ℝ) (i : Fin n) :
    coxWeightedMean r w e i =
      (∑ j ∈ coxRiskSet e i, r j * w j) / (∑ j ∈ coxRiskSet e i, r j) := by rfl

/-- Weighted Cox score sum `∑ i, f(e_i) (w_i - w̄_i(e))` on exponential times `e : Fin n → ℝ`
with positive hazard rates `r : Fin n → ℝ` and scalar projections `w : Fin n → ℝ`. -/
noncomputable def coxWeightedScore {n : ℕ} (r w : Fin n → ℝ) (f : ℝ → ℝ) (e : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, f (e i) * (w i - coxWeightedMean r w e i)

theorem coxWeightedScore_def {n : ℕ} (r w : Fin n → ℝ) (f : ℝ → ℝ) :
    coxWeightedScore r w f = fun e ↦
      ∑ i : Fin n, f (e i) * (w i - coxWeightedMean r w e i) := by rfl

@[simp]
theorem coxWeightedScore_apply {n : ℕ} (r w : Fin n → ℝ) (f : ℝ → ℝ) (e : Fin n → ℝ) :
    coxWeightedScore r w f e =
      ∑ i : Fin n, f (e i) * (w i - coxWeightedMean r w e i) := by rfl

/-- Weighted Cox information sum
`∑ i, f(e_i)^2 (∑_{j ∈ R_i} r_j (w_j - w̄_i(e))^2) / (∑_{j ∈ R_i} r_j)` on exponential times
`e : Fin n → ℝ` with positive hazard rates `r : Fin n → ℝ`. -/
noncomputable def coxWeightedInfo {n : ℕ} (r w : Fin n → ℝ) (f : ℝ → ℝ) (e : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (f (e i)) ^ 2 *
    ((∑ j ∈ coxRiskSet e i, r j * (w j - coxWeightedMean r w e i) ^ 2) /
      (∑ j ∈ coxRiskSet e i, r j))

theorem coxWeightedInfo_def {n : ℕ} (r w : Fin n → ℝ) (f : ℝ → ℝ) :
    coxWeightedInfo r w f = fun e ↦
      ∑ i : Fin n, (f (e i)) ^ 2 *
        ((∑ j ∈ coxRiskSet e i, r j * (w j - coxWeightedMean r w e i) ^ 2) /
          (∑ j ∈ coxRiskSet e i, r j)) := by rfl

@[simp]
theorem coxWeightedInfo_apply {n : ℕ} (r w : Fin n → ℝ) (f : ℝ → ℝ) (e : Fin n → ℝ) :
    coxWeightedInfo r w f e =
      ∑ i : Fin n, (f (e i)) ^ 2 *
        ((∑ j ∈ coxRiskSet e i, r j * (w j - coxWeightedMean r w e i) ^ 2) /
          (∑ j ∈ coxRiskSet e i, r j)) := by rfl

/-- Connection between `coxWeightedMean` and `inner ℝ (coxRiskMean e z β i) v`. -/
theorem coxWeightedMean_coxRelativeRisk_eq {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (z : Fin n → E) (β v : E) (e : Fin n → ℝ) (i : Fin n) :
    coxWeightedMean (fun j ↦ coxRelativeRisk β (z j)) (fun j ↦ inner ℝ (z j) v) e i =
      inner ℝ (coxRiskMean e z β i) v := by
  rw [coxWeightedMean_apply, inner_coxRiskMean_right]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [coxRiskWeight_of_mem hj, coxRiskSum_def]
  simp only [coxRelativeRisk_def]
  ring

/-- With constant weight `f = 1`, `coxWeightedScore` agrees with the projected uncensored Cox
partial-likelihood score `inner ℝ (coxScore e (fun _ ↦ true) z β) v`. -/
theorem coxWeightedScore_one_eq_inner_coxScore {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (z : Fin n → E) (β v : E) (e : Fin n → ℝ) :
    coxWeightedScore (fun j ↦ coxRelativeRisk β (z j)) (fun j ↦ inner ℝ (z j) v) (fun _ ↦ 1) e =
      inner ℝ (coxScore e (fun _ ↦ true) z β) v := by
  rw [coxWeightedScore_apply, inner_coxScore_right]
  simp only [Finset.filter_true, one_mul, coxWeightedMean_coxRelativeRisk_eq]

/-- With constant weight `f = 1`, `coxWeightedInfo` agrees with the uncensored Cox observed
information quadratic form `coxInfoQuadForm e (fun _ ↦ true) z β v`. -/
theorem coxWeightedInfo_one_eq_coxInfoQuadForm {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (z : Fin n → E) (β v : E) (e : Fin n → ℝ) :
    coxWeightedInfo (fun j ↦ coxRelativeRisk β (z j)) (fun j ↦ inner ℝ (z j) v) (fun _ ↦ 1) e =
      coxInfoQuadForm e (fun _ ↦ true) z β v := by
  rw [coxWeightedInfo_apply, coxInfoQuadForm_def]
  simp only [Finset.filter_true, one_pow, one_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [coxRiskWeight_of_mem hj, coxRiskSum_def, coxWeightedMean_coxRelativeRisk_eq,
    inner_sub_right, real_inner_comm v (z j), real_inner_comm v (coxRiskMean e z β i)]
  simp only [coxRelativeRisk_def]
  ring

private lemma coxRiskSum_pos_rates {n : ℕ} {r : Fin n → ℝ} (hr : ∀ i, 0 < r i)
    (e : Fin n → ℝ) (i : Fin n) : 0 < ∑ j ∈ coxRiskSet e i, r j :=
  Finset.sum_pos (fun j _ ↦ hr j) ⟨i, mem_coxRiskSet_iff.mpr le_rfl⟩

private lemma coxWeightedMean_abs_le {n : ℕ} {r w : Fin n → ℝ} (hr : ∀ i, 0 < r i)
    {M_w : ℝ} (hw : ∀ i, |w i| ≤ M_w) (e : Fin n → ℝ) (i : Fin n) :
    |coxWeightedMean r w e i| ≤ M_w := by
  have hsum_pos : 0 < ∑ j ∈ coxRiskSet e i, r j := coxRiskSum_pos_rates hr e i
  rw [coxWeightedMean_apply, abs_div, abs_of_pos hsum_pos, div_le_iff₀ hsum_pos]
  calc |∑ j ∈ coxRiskSet e i, r j * w j|
      ≤ ∑ j ∈ coxRiskSet e i, |r j * w j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ coxRiskSet e i, r j * M_w := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul, abs_of_pos (hr j)]
        exact mul_le_mul_of_nonneg_left (hw j) (hr j).le
    _ = M_w * ∑ j ∈ coxRiskSet e i, r j := by rw [← Finset.sum_mul, mul_comm]

private lemma coxWeightedScore_abs_le {n : ℕ} {r w : Fin n → ℝ} (hr : ∀ i, 0 < r i) (f : ℝ → ℝ)
    {M_w M_f : ℝ} (hMf : 0 ≤ M_f)
    (hw : ∀ i, |w i| ≤ M_w) (hf : ∀ x, |f x| ≤ M_f) (e : Fin n → ℝ) :
    |coxWeightedScore r w f e| ≤ (n : ℝ) * (M_f * (2 * M_w)) := by
  rw [coxWeightedScore_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i : Fin n, |f (e i) * (w i - coxWeightedMean r w e i)|
      ≤ ∑ _i : Fin n, M_f * (2 * M_w) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [abs_mul]
        refine mul_le_mul (hf (e i)) ?_ (abs_nonneg _) hMf
        have hmean := coxWeightedMean_abs_le hr hw e i
        linarith [abs_sub (w i) (coxWeightedMean r w e i), hw i]
    _ = (n : ℝ) * (M_f * (2 * M_w)) := by simp

private lemma coxWeightedInfo_term_nonneg_and_le {n : ℕ} {r w : Fin n → ℝ} (hr : ∀ i, 0 < r i)
    {M_w : ℝ} (hw : ∀ i, |w i| ≤ M_w) (e : Fin n → ℝ) (i : Fin n) :
    0 ≤ (∑ j ∈ coxRiskSet e i, r j * (w j - coxWeightedMean r w e i) ^ 2) /
          (∑ j ∈ coxRiskSet e i, r j) ∧
      (∑ j ∈ coxRiskSet e i, r j * (w j - coxWeightedMean r w e i) ^ 2) /
          (∑ j ∈ coxRiskSet e i, r j) ≤ 4 * M_w ^ 2 := by
  have hsum_pos : 0 < ∑ j ∈ coxRiskSet e i, r j := coxRiskSum_pos_rates hr e i
  have hmean := coxWeightedMean_abs_le hr hw e i
  refine ⟨div_nonneg (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hr j).le (sq_nonneg _)) hsum_pos.le,
    ?_⟩
  rw [div_le_iff₀ hsum_pos]
  calc ∑ j ∈ coxRiskSet e i, r j * (w j - coxWeightedMean r w e i) ^ 2
      ≤ ∑ j ∈ coxRiskSet e i, r j * (4 * M_w ^ 2) := by
        refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (hr j).le
        have hdiff : |w j - coxWeightedMean r w e i| ≤ 2 * M_w := by
          linarith [abs_sub (w j) (coxWeightedMean r w e i), hw j]
        calc (w j - coxWeightedMean r w e i) ^ 2
            = |w j - coxWeightedMean r w e i| ^ 2 := (sq_abs _).symm
          _ ≤ (2 * M_w) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hdiff 2
          _ = 4 * M_w ^ 2 := by ring
    _ = 4 * M_w ^ 2 * ∑ j ∈ coxRiskSet e i, r j := by rw [← Finset.sum_mul, mul_comm]

private lemma coxWeightedInfo_nonneg_and_le {n : ℕ} {r w : Fin n → ℝ} (hr : ∀ i, 0 < r i)
    (f : ℝ → ℝ) {M_w M_f : ℝ} (hw : ∀ i, |w i| ≤ M_w) (hf : ∀ x, |f x| ≤ M_f) (e : Fin n → ℝ) :
    0 ≤ coxWeightedInfo r w f e ∧
      coxWeightedInfo r w f e ≤ (n : ℝ) * (M_f ^ 2 * (4 * M_w ^ 2)) := by
  rw [coxWeightedInfo_apply]
  refine ⟨Finset.sum_nonneg fun i _ ↦
    mul_nonneg (sq_nonneg _) (coxWeightedInfo_term_nonneg_and_le hr hw e i).1, ?_⟩
  calc ∑ i : Fin n, (f (e i)) ^ 2 *
          ((∑ j ∈ coxRiskSet e i, r j * (w j - coxWeightedMean r w e i) ^ 2) /
            (∑ j ∈ coxRiskSet e i, r j))
      ≤ ∑ _i : Fin n, M_f ^ 2 * (4 * M_w ^ 2) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hfsq : (f (e i)) ^ 2 ≤ M_f ^ 2 := by
          calc (f (e i)) ^ 2 = |f (e i)| ^ 2 := (sq_abs _).symm
            _ ≤ M_f ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hf (e i)) 2
        obtain ⟨hnn, hle⟩ := coxWeightedInfo_term_nonneg_and_le hr hw e i
        exact mul_le_mul hfsq hle hnn (sq_nonneg M_f)
    _ = (n : ℝ) * (M_f ^ 2 * (4 * M_w ^ 2)) := by simp

private lemma measurable_coxWeightedMean {n : ℕ} (r w : Fin n → ℝ) (i : Fin n) :
    Measurable (fun e : Fin n → ℝ ↦ coxWeightedMean r w e i) := by
  have heq : (fun e : Fin n → ℝ ↦ coxWeightedMean r w e i) =
      fun e ↦ (∑ j : Fin n, if e i ≤ e j then r j * w j else 0) /
        (∑ j : Fin n, if e i ≤ e j then r j else 0) := by
    ext e; rw [coxWeightedMean_apply, coxRiskSet_def, Finset.sum_filter, Finset.sum_filter]
  rw [heq]
  exact (Finset.measurable_sum Finset.univ fun j _ ↦
      Measurable.ite (measurableSet_le (measurable_pi_apply i) (measurable_pi_apply j))
        measurable_const measurable_const).div
    (Finset.measurable_sum Finset.univ fun j _ ↦
      Measurable.ite (measurableSet_le (measurable_pi_apply i) (measurable_pi_apply j))
        measurable_const measurable_const)

private lemma measurable_coxWeightedScore {n : ℕ} (r w : Fin n → ℝ) (f : ℝ → ℝ)
    (hf : Measurable f) : Measurable (coxWeightedScore r w f) := by
  rw [coxWeightedScore_def]
  exact Finset.measurable_sum Finset.univ fun i _ ↦
    (hf.comp (measurable_pi_apply i)).mul (measurable_const.sub (measurable_coxWeightedMean r w i))

private lemma measurable_coxWeightedInfo {n : ℕ} (r w : Fin n → ℝ) (f : ℝ → ℝ)
    (hf : Measurable f) : Measurable (coxWeightedInfo r w f) := by
  rw [coxWeightedInfo_def]
  refine Finset.measurable_sum Finset.univ fun i _ ↦
    ((hf.comp (measurable_pi_apply i)).pow_const 2).mul ?_
  have heq : (fun e : Fin n → ℝ ↦
      (∑ j ∈ coxRiskSet e i, r j * (w j - coxWeightedMean r w e i) ^ 2) /
        (∑ j ∈ coxRiskSet e i, r j)) =
      fun e ↦ (∑ j : Fin n, if e i ≤ e j then r j * (w j - coxWeightedMean r w e i) ^ 2 else 0) /
        (∑ j : Fin n, if e i ≤ e j then r j else 0) := by
    ext e; rw [coxRiskSet_def, Finset.sum_filter, Finset.sum_filter]
  rw [heq]
  refine (Finset.measurable_sum Finset.univ fun j _ ↦
      Measurable.ite (measurableSet_le (measurable_pi_apply i) (measurable_pi_apply j))
        (measurable_const.mul
          ((measurable_const.sub (measurable_coxWeightedMean r w i)).pow_const 2))
        measurable_const).div
    (Finset.measurable_sum Finset.univ fun j _ ↦
      Measurable.ite (measurableSet_le (measurable_pi_apply i) (measurable_pi_apply j))
        measurable_const measurable_const)

private lemma restrict_Ioi_map_sub_expMeasure_local {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s) :
    ((expMeasure r).restrict (Ioi s)).map (fun x ↦ x - s) =
      ENNReal.ofReal (Real.exp (-(r * s))) • expMeasure r := by
  have _ := isProbabilityMeasure_expMeasure hr
  have htail : expMeasure r (Ioi s) = ENNReal.ofReal (Real.exp (-(r * s))) := by
    rw [measure_Ioi_expMeasure hr s, ite_eq_left_iff.mpr fun hn ↦ absurd hs hn]
  have hne0 : expMeasure r (Ioi s) ≠ 0 := by
    rw [htail]; exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  ext A hA
  have hm : Measurable (fun x : ℝ ↦ x - s) := by fun_prop
  have hcA := congrArg (fun μ : Measure ℝ ↦ μ A) (map_sub_cond_expMeasure hr hs)
  simp only [ProbabilityTheory.cond, Measure.map_apply hm hA, smul_apply, smul_eq_mul] at hcA ⊢
  calc ((expMeasure r).restrict (Ioi s)) ((fun x ↦ x - s) ⁻¹' A)
      = expMeasure r (Ioi s) * ((expMeasure r (Ioi s))⁻¹ *
          ((expMeasure r).restrict (Ioi s)) ((fun x ↦ x - s) ⁻¹' A)) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel hne0 (measure_ne_top _ _), one_mul]
    _ = ENNReal.ofReal (Real.exp (-(r * s))) * expMeasure r A := by rw [hcA, htail]

private lemma coxRiskSet_insertNth_same {n' : ℕ} (k : Fin (n' + 1)) (s : ℝ)
    {u : Fin n' → ℝ} (hu : ∀ j, 0 < u j) :
    coxRiskSet (Fin.insertNth k s (fun j ↦ u j + s)) k = Finset.univ := by
  ext m
  simp only [mem_coxRiskSet_iff, Finset.mem_univ, iff_true, Fin.insertNth_apply_same]
  rcases eq_or_ne m k with rfl | hne
  · rw [Fin.insertNth_apply_same]
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
    rw [Fin.insertNth_apply_succAbove]; linarith [hu j]

private lemma coxRiskSet_insertNth_succAbove {n' : ℕ} (k : Fin (n' + 1)) (s : ℝ)
    {u : Fin n' → ℝ} (hu : ∀ j, 0 < u j) (j : Fin n') :
    coxRiskSet (Fin.insertNth k s (fun j' ↦ u j' + s)) (k.succAbove j) =
      (coxRiskSet u j).map ⟨k.succAbove, Fin.succAbove_right_injective⟩ := by
  ext m
  simp only [mem_coxRiskSet_iff, Finset.mem_map, Function.Embedding.coeFn_mk]
  rcases eq_or_ne m k with rfl | hne
  · rw [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    refine ⟨fun h ↦ absurd h (by linarith [hu j]), ?_⟩
    rintro ⟨j', _, heq⟩
    exact absurd heq (Fin.succAbove_ne m j')
  · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hne
    rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove, add_le_add_iff_right]
    refine ⟨fun h ↦ ⟨j', h, rfl⟩, ?_⟩
    rintro ⟨j'', hj'', heq⟩
    exact (Fin.succAbove_right_injective heq) ▸ hj''

private lemma coxWeightedScore_insertNth {n' : ℕ} (r w : Fin (n' + 1) → ℝ)
    (f : ℝ → ℝ) (k : Fin (n' + 1)) (s : ℝ) {u : Fin n' → ℝ} (hu : ∀ j, 0 < u j) :
    let e := Fin.insertNth k s (fun j ↦ u j + s)
    let R_tot := ∑ m : Fin (n' + 1), r m
    let w_bar := (∑ m : Fin (n' + 1), r m * w m) / R_tot
    coxWeightedScore r w f e =
      f s * (w k - w_bar) +
        coxWeightedScore (fun j ↦ r (k.succAbove j)) (fun j ↦ w (k.succAbove j))
          (fun x ↦ f (s + x)) u := by
  intro e R_tot w_bar
  rw [coxWeightedScore_apply, coxWeightedScore_apply, Fin.sum_univ_succAbove _ k]
  congr 1
  · dsimp only [e, R_tot, w_bar]
    rw [Fin.insertNth_apply_same, coxWeightedMean_apply, coxRiskSet_insertNth_same k s hu]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [e]
    rw [Fin.insertNth_apply_succAbove, add_comm (u j) s, coxWeightedMean_apply,
      coxWeightedMean_apply, coxRiskSet_insertNth_succAbove k s hu j,
      Finset.sum_map, Finset.sum_map]
    rfl

private lemma coxWeightedInfo_insertNth {n' : ℕ} (r w : Fin (n' + 1) → ℝ)
    (f : ℝ → ℝ) (k : Fin (n' + 1)) (s : ℝ) {u : Fin n' → ℝ} (hu : ∀ j, 0 < u j) :
    let e := Fin.insertNth k s (fun j ↦ u j + s)
    let R_tot := ∑ m : Fin (n' + 1), r m
    let w_bar := (∑ m : Fin (n' + 1), r m * w m) / R_tot
    coxWeightedInfo r w f e =
      (f s) ^ 2 * ((∑ m : Fin (n' + 1), r m * (w m - w_bar) ^ 2) / R_tot) +
        coxWeightedInfo (fun j ↦ r (k.succAbove j)) (fun j ↦ w (k.succAbove j))
          (fun x ↦ f (s + x)) u := by
  intro e R_tot w_bar
  rw [coxWeightedInfo_apply, coxWeightedInfo_apply, Fin.sum_univ_succAbove _ k]
  congr 1
  · dsimp only [e, R_tot, w_bar]
    rw [Fin.insertNth_apply_same, coxWeightedMean_apply, coxRiskSet_insertNth_same k s hu]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [e]
    rw [Fin.insertNth_apply_succAbove, add_comm (u j) s, coxWeightedMean_apply,
      coxWeightedMean_apply, coxRiskSet_insertNth_succAbove k s hu j,
      Finset.sum_map, Finset.sum_map, Finset.sum_map]
    rfl

private lemma integral_coxWeightedScore_and_sq_aux :
    ∀ (n : ℕ) (r w : Fin n → ℝ), (∀ i, 0 < r i) →
      ∀ (f : ℝ → ℝ), Measurable f → (∃ M_f : ℝ, 0 ≤ M_f ∧ ∀ x, |f x| ≤ M_f) →
        (∫ e : Fin n → ℝ, coxWeightedScore r w f e ∂(Measure.pi fun i ↦ expMeasure (r i)) = 0) ∧
        (∫ e : Fin n → ℝ, (coxWeightedScore r w f e) ^ 2 ∂(Measure.pi fun i ↦ expMeasure (r i)) =
          ∫ e : Fin n → ℝ, coxWeightedInfo r w f e ∂(Measure.pi fun i ↦ expMeasure (r i)))
  | 0, r, w, _, f, _, _ => by
    have _ : ∀ i : Fin 0, IsProbabilityMeasure (expMeasure (r i)) := fun i ↦ Fin.elim0 i
    simp [coxWeightedScore_apply, coxWeightedInfo_apply]
  | n' + 1, r, w, hr, f, hf, ⟨M_f, hMf_nn, hMf_bdd⟩ => by
    have _ : ∀ i : Fin (n' + 1), IsProbabilityMeasure (expMeasure (r i)) :=
      fun i ↦ isProbabilityMeasure_expMeasure (hr i)
    let P_pi := Measure.pi fun i : Fin (n' + 1) ↦ expMeasure (r i)
    let M_w := ∑ i : Fin (n' + 1), |w i|
    have hw_bdd : ∀ i, |w i| ≤ M_w :=
      fun i ↦ Finset.single_le_sum (fun j _ ↦ abs_nonneg (w j)) (Finset.mem_univ i)
    have hscore_meas : Measurable (coxWeightedScore r w f) := measurable_coxWeightedScore r w f hf
    have hinfo_meas : Measurable (coxWeightedInfo r w f) := measurable_coxWeightedInfo r w f hf
    have hscore_int : Integrable (coxWeightedScore r w f) P_pi :=
      Integrable.of_bound hscore_meas.aestronglyMeasurable
        (((n' + 1 : ℕ) : ℝ) * (M_f * (2 * M_w)))
        (Filter.Eventually.of_forall fun e ↦ by
          simpa [Real.norm_eq_abs] using
            coxWeightedScore_abs_le hr f hMf_nn hw_bdd hMf_bdd e)
    have hscore_sq_int : Integrable (fun e ↦ (coxWeightedScore r w f e) ^ 2) P_pi :=
      Integrable.of_bound (hscore_meas.pow_const 2).aestronglyMeasurable
        ((((n' + 1 : ℕ) : ℝ) * (M_f * (2 * M_w))) ^ 2)
        (Filter.Eventually.of_forall fun e ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _)
            (coxWeightedScore_abs_le hr f hMf_nn hw_bdd hMf_bdd e) 2)
    have hinfo_int : Integrable (coxWeightedInfo r w f) P_pi :=
      Integrable.of_bound hinfo_meas.aestronglyMeasurable
        (((n' + 1 : ℕ) : ℝ) * (M_f ^ 2 * (4 * M_w ^ 2)))
        (Filter.Eventually.of_forall fun e ↦ by
          obtain ⟨hnn, hle⟩ := coxWeightedInfo_nonneg_and_le hr f hw_bdd hMf_bdd e
          rwa [Real.norm_of_nonneg hnn])
    let Ω_min : Fin (n' + 1) → Set (Fin (n' + 1) → ℝ) := fun k ↦
      {e | 0 < e k ∧ ∀ j : Fin (n' + 1), j ≠ k → e k < e j}
    have hΩ_meas : ∀ k, MeasurableSet (Ω_min k) := fun k ↦ by
      have hΩ_eq : Ω_min k = {e | 0 < e k} ∩
          ⋂ j : Fin (n' + 1), ⋂ (_ : j ≠ k), {e | e k < e j} := by
        ext e; simp [Ω_min]
      rw [hΩ_eq]
      exact (measurableSet_lt measurable_const (measurable_pi_apply k)).inter
        (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
          measurableSet_lt (measurable_pi_apply k) (measurable_pi_apply j))
    have hΩ_disj :
        Set.Pairwise (↑(Finset.univ : Finset (Fin (n' + 1)))) (Function.onFun Disjoint Ω_min) := by
      intro k₁ _ k₂ _ hne
      change Disjoint (Ω_min k₁) (Ω_min k₂)
      rw [Set.disjoint_left]
      intro e h1 h2
      exact lt_asymm (h1.2 k₂ hne.symm) (h2.2 k₁ hne)
    have hΩ_ae : ∀ᵐ e ∂P_pi, e ∈ ⋃ k : Fin (n' + 1), Ω_min k := by
      have hae_pos : ∀ᵐ e ∂P_pi, ∀ i : Fin (n' + 1), 0 < e i :=
        ae_all_iff.mpr fun i ↦ by
          have hi : HasLaw (fun e : Fin (n' + 1) → ℝ ↦ e i) (expMeasure (r i)) P_pi :=
            ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval _ i).map_eq⟩
          exact (hi.ae_iff measurableSet_Ioi.mem).mpr (ae_pos_expMeasure (r i))
      have hae_ne : ∀ᵐ e ∂P_pi, ∀ i j : Fin (n' + 1), i ≠ j → e i ≠ e j := by
        rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j; rw [ae_all_iff]; intro hij
        have _ := nullSingletonClass_expMeasure (r i)
        have _ := nullSingletonClass_expMeasure (r j)
        have hind : IndepFun (fun e : Fin (n' + 1) → ℝ ↦ e i) (fun e ↦ e j) P_pi :=
          (iIndepFun_pi (μ := fun m ↦ expMeasure (r m))
            (fun _ ↦ measurable_id.aemeasurable)).indepFun hij
        have hpair : HasLaw (fun e : Fin (n' + 1) → ℝ ↦ (e i, e j))
            ((expMeasure (r i)).prod (expMeasure (r j))) P_pi :=
          hind.hasLaw_prod ⟨(measurable_pi_apply i).aemeasurable,
            (measurePreserving_eval _ i).map_eq⟩
            ⟨(measurable_pi_apply j).aemeasurable, (measurePreserving_eval _ j).map_eq⟩
        have hdiag_meas : MeasurableSet {q : ℝ × ℝ | q.1 = q.2} :=
          measurableSet_eq_fun measurable_fst measurable_snd
        have hdiag_null : ((expMeasure (r i)).prod (expMeasure (r j)))
            {q : ℝ × ℝ | q.1 = q.2} = 0 := by
          rw [Measure.prod_apply hdiag_meas]
          have hslice : ∀ x : ℝ,
              expMeasure (r j) (Prod.mk x ⁻¹' {q : ℝ × ℝ | q.1 = q.2}) = 0 := fun x ↦ by
            have hpre : Prod.mk x ⁻¹' {q : ℝ × ℝ | q.1 = q.2} = {x} := by ext y; simp [eq_comm]
            rw [hpre]; exact measure_singleton x
          simp_rw [hslice]; simp
        have hcompl_ae :
            ∀ᵐ q ∂((expMeasure (r i)).prod (expMeasure (r j))), q.1 ≠ q.2 := by
          rw [ae_iff]; convert hdiag_null using 2; ext q; simp
        exact (hpair.ae_iff hdiag_meas.compl.mem).mpr hcompl_ae
      filter_upwards [hae_pos, hae_ne] with e hpos hne
      obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty e
      refine mem_iUnion.mpr ⟨k, hpos k, fun j hj ↦ ?_⟩
      have hle : e k ≤ e j := by rw [← hk]; exact Finset.inf'_le e (Finset.mem_univ j)
      exact lt_of_le_of_ne hle (hne k j hj.symm)
    have hsplit_int : ∀ g : (Fin (n' + 1) → ℝ) → ℝ, Integrable g P_pi →
        ∫ e, g e ∂P_pi = ∑ k : Fin (n' + 1), ∫ e in Ω_min k, g e ∂P_pi := fun g hg ↦ by
      have hΩ_eq : (⋃ k ∈ (Finset.univ : Finset (Fin (n' + 1))), Ω_min k) =ᵐ[P_pi] Set.univ :=
        ae_eq_univ.mpr (hΩ_ae.mono fun e he ↦ by simpa using he)
      rw [← setIntegral_univ, ← setIntegral_congr_set hΩ_eq,
        integral_biUnion_finset Finset.univ (fun k _ ↦ hΩ_meas k) hΩ_disj
          (fun k _ ↦ hg.integrableOn)]
    let R_tot := ∑ m : Fin (n' + 1), r m
    let w_bar := (∑ m : Fin (n' + 1), r m * w m) / R_tot
    let V_tot := (∑ m : Fin (n' + 1), r m * (w m - w_bar) ^ 2) / R_tot
    have hR_pos : 0 < R_tot := Finset.sum_pos (fun m _ ↦ hr m) Finset.univ_nonempty
    have hpiece : ∀ k : Fin (n' + 1),
        (∫ e in Ω_min k, coxWeightedScore r w f e ∂P_pi =
          (r k * (w k - w_bar)) * ∫ s in Ioi (0 : ℝ), f s * Real.exp (-(R_tot * s))) ∧
        (∫ e in Ω_min k, ((coxWeightedScore r w f e) ^ 2 - coxWeightedInfo r w f e) ∂P_pi =
          (r k * ((w k - w_bar) ^ 2 - V_tot)) *
            ∫ s in Ioi (0 : ℝ), (f s) ^ 2 * Real.exp (-(R_tot * s))) := by
      intro k
      let r' : Fin n' → ℝ := fun j ↦ r (k.succAbove j)
      let w' : Fin n' → ℝ := fun j ↦ w (k.succAbove j)
      let P' := Measure.pi fun j : Fin n' ↦ expMeasure (r' j)
      have hr' : ∀ j : Fin n', 0 < r' j := fun j ↦ hr (k.succAbove j)
      have _ : ∀ j : Fin n', IsProbabilityMeasure (expMeasure (r' j)) :=
        fun j ↦ isProbabilityMeasure_expMeasure (hr' j)
      have hR_split : r k + ∑ j : Fin n', r' j = R_tot := by
        dsimp only [R_tot, r']; exact (Fin.sum_univ_succAbove r k).symm
      let ek := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n' + 1) ↦ ℝ) k
      have hmp := measurePreserving_piFinSuccAbove (fun i : Fin (n' + 1) ↦ expMeasure (r i)) k
      let S_pair : Set (ℝ × (Fin n' → ℝ)) := {p | 0 < p.1 ∧ ∀ j : Fin n', p.1 < p.2 j}
      have hpre_set : Ω_min k = ek ⁻¹' S_pair := by
        ext e
        simp only [Ω_min, S_pair, mem_ofPred_eq, mem_preimage, ek,
          MeasurableEquiv.piFinSuccAbove_apply]
        refine ⟨fun ⟨hk0, hlt⟩ ↦ ⟨hk0, fun j ↦ hlt (k.succAbove j) (Fin.succAbove_ne k j)⟩,
          fun ⟨hk0, hlt⟩ ↦ ⟨hk0, fun m hm ↦ ?_⟩⟩
        obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hm
        exact hlt j
      have hS_meas : MeasurableSet S_pair := by
        have hS_eq : S_pair = {p : ℝ × (Fin n' → ℝ) | 0 < p.1} ∩
            ⋂ j : Fin n', {p : ℝ × (Fin n' → ℝ) | p.1 < p.2 j} := by
          ext p; simp [S_pair]
        rw [hS_eq]
        exact (measurableSet_lt measurable_const measurable_fst).inter
          (MeasurableSet.iInter fun j ↦
            measurableSet_lt measurable_fst ((measurable_pi_apply j).comp measurable_snd))
      have hshift_int : ∀ (s : ℝ), 0 < s → ∀ h : (Fin n' → ℝ) → ℝ,
          Measurable h → (∃ B : ℝ, ∀ y, |h y| ≤ B) →
          ∫ y in Set.univ.pi (fun _ : Fin n' ↦ Ioi s), h y ∂P' =
            Real.exp (-((∑ j : Fin n', r' j) * s)) * ∫ u : Fin n' → ℝ, h (fun j ↦ u j + s) ∂P' := by
        intro s hs h hh ⟨B, hB⟩
        let sub_s : (Fin n' → ℝ) → (Fin n' → ℝ) := fun y j ↦ y j - s
        let add_s : (Fin n' → ℝ) → (Fin n' → ℝ) := fun u j ↦ u j + s
        have hsub_meas : Measurable sub_s :=
          measurable_pi_iff.mpr fun j ↦ (measurable_pi_apply j).sub measurable_const
        have hadd_meas : Measurable add_s :=
          measurable_pi_iff.mpr fun j ↦ (measurable_pi_apply j).add measurable_const
        have hmap_pi : (P'.restrict (Set.univ.pi (fun _ : Fin n' ↦ Ioi s))).map sub_s =
            ENNReal.ofReal (Real.exp (-((∑ j : Fin n', r' j) * s))) • P' := by
          rw [Measure.restrict_pi_pi]
          have hcoord : (fun j : Fin n' ↦
              ((expMeasure (r' j)).restrict (Ioi s)).map (fun x ↦ x - s)) =
              fun j : Fin n' ↦ ENNReal.ofReal (Real.exp (-(r' j * s))) • expMeasure (r' j) :=
            funext fun j ↦ restrict_Ioi_map_sub_expMeasure_local (hr' j) hs.le
          have hsf : ∀ j : Fin n',
              SigmaFinite (((expMeasure (r' j)).restrict (Ioi s)).map (fun x ↦ x - s)) := by
            intro j; rw [congrFun hcoord j]
            have _ : IsFiniteMeasure
                (ENNReal.ofReal (Real.exp (-(r' j * s))) • expMeasure (r' j)) := ⟨by simp⟩
            infer_instance
          have hsf2 : ∀ j : Fin n',
              SigmaFinite (ENNReal.ofReal (Real.exp (-(r' j * s))) • expMeasure (r' j)) := by
            intro j
            have _ : IsFiniteMeasure
                (ENNReal.ofReal (Real.exp (-(r' j * s))) • expMeasure (r' j)) := ⟨by simp⟩
            infer_instance
          rw [Measure.pi_map_pi (f := fun _ : Fin n' ↦ fun x : ℝ ↦ x - s)
            fun _ ↦ (measurable_id.sub measurable_const).aemeasurable]
          simp_rw [hcoord]
          refine Measure.pi_eq fun A hA ↦ ?_
          rw [smul_apply, smul_eq_mul, Measure.pi_pi]
          simp only [smul_apply, smul_eq_mul]
          rw [Finset.prod_mul_distrib]
          congr 1
          rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ Real.exp_nonneg _), ← Real.exp_sum]
          congr 2; rw [Finset.sum_neg_distrib, ← Finset.sum_mul]
        have hcomp_eq : ∀ y, (h ∘ add_s) (sub_s y) = h y := fun y ↦ by
          change h (fun j ↦ (y j - s) + s) = h y
          congr 1; funext j; ring
        calc ∫ y in Set.univ.pi (fun _ : Fin n' ↦ Ioi s), h y ∂P'
            = ∫ y, (h ∘ add_s) (sub_s y)
                ∂(P'.restrict (Set.univ.pi (fun _ : Fin n' ↦ Ioi s))) := by
                simp_rw [hcomp_eq]
          _ = ∫ u, (h ∘ add_s) u
                ∂((P'.restrict (Set.univ.pi (fun _ : Fin n' ↦ Ioi s))).map sub_s) :=
                (integral_map hsub_meas.aemeasurable
                  (hh.comp hadd_meas).aestronglyMeasurable).symm
          _ = ∫ u, (h ∘ add_s) u
                ∂(ENNReal.ofReal (Real.exp (-((∑ j : Fin n', r' j) * s))) • P') :=
                by rw [hmap_pi]
          _ = Real.exp (-((∑ j : Fin n', r' j) * s)) * ∫ u : Fin n' → ℝ, h (fun j ↦ u j + s) ∂P' :=
                by rw [integral_smul_measure, ENNReal.toReal_ofReal (Real.exp_nonneg _),
                  smul_eq_mul]
                   rfl
      have hdisint : ∀ g : (Fin (n' + 1) → ℝ) → ℝ,
          Measurable g → (∃ B : ℝ, ∀ e, |g e| ≤ B) →
          ∫ e in Ω_min k, g e ∂P_pi =
            ∫ s in Ioi (0 : ℝ),
              (r k * Real.exp (-(R_tot * s))) *
                ∫ u : Fin n' → ℝ, g (Fin.insertNth k s (fun j ↦ u j + s)) ∂P' := by
        intro g hg ⟨B, hB⟩
        have hcomp_eq : ∀ e, g e = (g ∘ ek.symm) (ek e) := fun e ↦ by simp
        have hstep1 : ∫ e in Ω_min k, g e ∂P_pi =
            ∫ p in S_pair, g (ek.symm p) ∂((expMeasure (r k)).prod P') := by
          conv_lhs => arg 2; ext e; rw [hcomp_eq e]
          rw [hpre_set]
          exact hmp.setIntegral_preimage_emb ek.measurableEmbedding (g ∘ ek.symm) S_pair
        have hind_int : Integrable (S_pair.indicator (fun p ↦ g (ek.symm p)))
            ((expMeasure (r k)).prod P') := by
          refine Integrable.of_bound
            ((hg.comp ek.symm.measurable).indicator hS_meas).aestronglyMeasurable
            (max B 0) (Filter.Eventually.of_forall fun p ↦ ?_)
          rw [Real.norm_eq_abs]
          by_cases hp : p ∈ S_pair
          · rw [Set.indicator_of_mem hp]; exact (hB _).trans (le_max_left _ _)
          · rw [Set.indicator_of_notMem hp, abs_zero]; exact le_max_right _ _
        rw [hstep1, ← integral_indicator hS_meas, integral_prod _ hind_int,
          integral_expMeasure_eq_integral_Ioi (hr k)]
        refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
        have hslice : (fun y : Fin n' → ℝ ↦ S_pair.indicator (fun p ↦ g (ek.symm p)) (s, y)) =
            (Set.univ.pi (fun _ : Fin n' ↦ Ioi s)).indicator (fun y ↦ g (ek.symm (s, y))) := by
          ext y
          by_cases hy : y ∈ Set.univ.pi (fun _ : Fin n' ↦ Ioi s)
          · have hp : (s, y) ∈ S_pair := ⟨hs, fun j ↦ hy j (mem_univ j)⟩
            rw [Set.indicator_of_mem hp, Set.indicator_of_mem hy]
          · have hp : (s, y) ∉ S_pair := fun ⟨_, hlt⟩ ↦ hy fun j _ ↦ hlt j
            rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hy]
        have hmeas_y : Measurable (fun y : Fin n' → ℝ ↦ g (ek.symm (s, y))) :=
          hg.comp (ek.symm.measurable.comp (measurable_const.prodMk measurable_id))
        rw [hslice, integral_indicator (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi),
          hshift_int s hs _ hmeas_y ⟨B, fun y ↦ hB _⟩, smul_eq_mul]
        have hmul_exp : r k * Real.exp (-(r k * s)) * Real.exp (-((∑ j : Fin n', r' j) * s)) =
            r k * Real.exp (-(R_tot * s)) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; rw [← hR_split]; ring
        rw [← mul_assoc, hmul_exp]
        rfl
      have hu_ae : ∀ᵐ u ∂P', ∀ j : Fin n', 0 < u j :=
        ae_all_iff.mpr fun j ↦ by
          have hj : HasLaw (fun u : Fin n' → ℝ ↦ u j) (expMeasure (r' j)) P' :=
            ⟨(measurable_pi_apply j).aemeasurable, (measurePreserving_eval _ j).map_eq⟩
          exact (hj.ae_iff measurableSet_Ioi.mem).mpr (ae_pos_expMeasure (r' j))
      have hIH : ∀ s : ℝ,
          (∫ u : Fin n' → ℝ, coxWeightedScore r' w' (fun x ↦ f (s + x)) u ∂P' = 0) ∧
          (∫ u : Fin n' → ℝ, (coxWeightedScore r' w' (fun x ↦ f (s + x)) u) ^ 2 ∂P' =
            ∫ u : Fin n' → ℝ, coxWeightedInfo r' w' (fun x ↦ f (s + x)) u ∂P') := fun s ↦
        integral_coxWeightedScore_and_sq_aux n' r' w' hr' (fun x ↦ f (s + x))
          (hf.comp (measurable_const.add measurable_id))
          ⟨M_f, hMf_nn, fun x ↦ hMf_bdd (s + x)⟩
      constructor
      · rw [hdisint _ hscore_meas ⟨((n' + 1 : ℕ) : ℝ) * (M_f * (2 * M_w)),
          fun e ↦ coxWeightedScore_abs_le hr f hMf_nn hw_bdd hMf_bdd e⟩]
        have hinner : ∀ s : ℝ,
            ∫ u : Fin n' → ℝ, coxWeightedScore r w f (Fin.insertNth k s (fun j ↦ u j + s)) ∂P' =
              f s * (w k - w_bar) := fun s ↦ by
          have hae : (fun u : Fin n' → ℝ ↦
              coxWeightedScore r w f (Fin.insertNth k s (fun j ↦ u j + s))) =ᵐ[P']
              fun u ↦ f s * (w k - w_bar) + coxWeightedScore r' w' (fun x ↦ f (s + x)) u := by
            filter_upwards [hu_ae] with u hu
            exact coxWeightedScore_insertNth r w f k s hu
          have hint_sub : Integrable (coxWeightedScore r' w' (fun x ↦ f (s + x))) P' :=
            Integrable.of_bound
              (measurable_coxWeightedScore r' w' _
                (hf.comp (measurable_const.add measurable_id))).aestronglyMeasurable
              ((n' : ℝ) * (M_f * (2 * M_w)))
              (Filter.Eventually.of_forall fun u ↦ by
                rw [Real.norm_eq_abs]
                exact coxWeightedScore_abs_le hr' (fun x ↦ f (s + x)) hMf_nn
                  (fun j ↦ hw_bdd (k.succAbove j)) (fun x ↦ hMf_bdd (s + x)) u)
          rw [integral_congr_ae hae, integral_add (integrable_const _) hint_sub,
            integral_const, probReal_univ, smul_eq_mul, one_mul, (hIH s).1, add_zero]
        simp_rw [hinner]
        have hrew : (fun s : ℝ ↦ r k * Real.exp (-(R_tot * s)) * (f s * (w k - w_bar))) =
            fun s ↦ (r k * (w k - w_bar)) * (f s * Real.exp (-(R_tot * s))) := by
          ext s; ring
        rw [hrew, integral_const_mul]
      · let diff_fn : (Fin (n' + 1) → ℝ) → ℝ :=
          fun e ↦ (coxWeightedScore r w f e) ^ 2 - coxWeightedInfo r w f e
        have hdiff_meas : Measurable diff_fn := (hscore_meas.pow_const 2).sub hinfo_meas
        have hdiff_bdd : ∃ B : ℝ, ∀ e, |diff_fn e| ≤ B :=
          ⟨(((n' + 1 : ℕ) : ℝ) * (M_f * (2 * M_w))) ^ 2 +
              ((n' + 1 : ℕ) : ℝ) * (M_f ^ 2 * (4 * M_w ^ 2)),
            fun e ↦ by
              have h1 := coxWeightedScore_abs_le hr f hMf_nn hw_bdd hMf_bdd e
              obtain ⟨h2nn, h2le⟩ := coxWeightedInfo_nonneg_and_le hr f hw_bdd hMf_bdd e
              have hsq : (coxWeightedScore r w f e) ^ 2 ≤
                  (((n' + 1 : ℕ) : ℝ) * (M_f * (2 * M_w))) ^ 2 := by
                rw [← sq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _) h1 2
              have habs1 : |(coxWeightedScore r w f e) ^ 2| ≤
                  (((n' + 1 : ℕ) : ℝ) * (M_f * (2 * M_w))) ^ 2 := by
                rwa [abs_of_nonneg (sq_nonneg _)]
              have habs2 : |coxWeightedInfo r w f e| ≤
                  ((n' + 1 : ℕ) : ℝ) * (M_f ^ 2 * (4 * M_w ^ 2)) := by
                rwa [abs_of_nonneg h2nn]
              exact (abs_sub _ _).trans (add_le_add habs1 habs2)⟩
        rw [hdisint diff_fn hdiff_meas hdiff_bdd]
        have hinner : ∀ s : ℝ,
            ∫ u : Fin n' → ℝ, diff_fn (Fin.insertNth k s (fun j ↦ u j + s)) ∂P' =
              (f s) ^ 2 * ((w k - w_bar) ^ 2 - V_tot) := fun s ↦ by
          let S' := coxWeightedScore r' w' (fun x ↦ f (s + x))
          let I' := coxWeightedInfo r' w' (fun x ↦ f (s + x))
          have hae : (fun u : Fin n' → ℝ ↦ diff_fn (Fin.insertNth k s (fun j ↦ u j + s))) =ᵐ[P']
              fun u ↦ (f s) ^ 2 * ((w k - w_bar) ^ 2 - V_tot) +
                (2 * (f s * (w k - w_bar))) * S' u + ((S' u) ^ 2 - I' u) := by
            filter_upwards [hu_ae] with u hu
            dsimp only [diff_fn, S', I']
            rw [coxWeightedScore_insertNth r w f k s hu, coxWeightedInfo_insertNth r w f k s hu]
            dsimp only [R_tot, w_bar, V_tot]
            ring
          have hS'_meas : Measurable S' :=
            measurable_coxWeightedScore r' w' _ (hf.comp (measurable_const.add measurable_id))
          have hI'_meas : Measurable I' :=
            measurable_coxWeightedInfo r' w' _ (hf.comp (measurable_const.add measurable_id))
          have hS'_int : Integrable S' P' :=
            Integrable.of_bound hS'_meas.aestronglyMeasurable ((n' : ℝ) * (M_f * (2 * M_w)))
              (Filter.Eventually.of_forall fun u ↦ by
                rw [Real.norm_eq_abs]
                exact coxWeightedScore_abs_le hr' (fun x ↦ f (s + x)) hMf_nn
                  (fun j ↦ hw_bdd (k.succAbove j)) (fun x ↦ hMf_bdd (s + x)) u)
          have hS'sq_int : Integrable (fun u ↦ (S' u) ^ 2) P' :=
            Integrable.of_bound (hS'_meas.pow_const 2).aestronglyMeasurable
              (((n' : ℝ) * (M_f * (2 * M_w))) ^ 2)
              (Filter.Eventually.of_forall fun u ↦ by
                rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _)
                  (coxWeightedScore_abs_le hr' (fun x ↦ f (s + x)) hMf_nn
                    (fun j ↦ hw_bdd (k.succAbove j)) (fun x ↦ hMf_bdd (s + x)) u) 2)
          have hI'_int : Integrable I' P' :=
            Integrable.of_bound hI'_meas.aestronglyMeasurable
              ((n' : ℝ) * (M_f ^ 2 * (4 * M_w ^ 2)))
              (Filter.Eventually.of_forall fun u ↦ by
                obtain ⟨hnn, hle⟩ := coxWeightedInfo_nonneg_and_le hr' (fun x ↦ f (s + x))
                  (fun j ↦ hw_bdd (k.succAbove j)) (fun x ↦ hMf_bdd (s + x)) u
                rwa [Real.norm_of_nonneg hnn])
          let c₀ : ℝ := (f s) ^ 2 * ((w k - w_bar) ^ 2 - V_tot)
          let c₁ : ℝ := 2 * (f s * (w k - w_bar))
          have h12 : Integrable (fun u ↦ c₀ + c₁ * S' u) P' :=
            (integrable_const c₀).add (hS'_int.const_mul c₁)
          have h3 : Integrable (fun u ↦ (S' u) ^ 2 - I' u) P' := hS'sq_int.sub hI'_int
          rw [integral_congr_ae hae, integral_add h12 h3,
            integral_add (integrable_const c₀) (hS'_int.const_mul c₁),
            integral_const, probReal_univ, smul_eq_mul, one_mul,
            integral_const_mul, (hIH s).1, mul_zero, add_zero,
            integral_sub hS'sq_int hI'_int, (hIH s).2, sub_self, add_zero]
        simp_rw [hinner]
        have hrew : (fun s : ℝ ↦
              r k * Real.exp (-(R_tot * s)) * ((f s) ^ 2 * ((w k - w_bar) ^ 2 - V_tot))) =
            fun s ↦ (r k * ((w k - w_bar) ^ 2 - V_tot)) *
              ((f s) ^ 2 * Real.exp (-(R_tot * s))) := by
          ext s; ring
        rw [hrew, integral_const_mul]
    constructor
    · rw [hsplit_int _ hscore_int]
      simp_rw [fun k ↦ (hpiece k).1, ← Finset.sum_mul]
      have hsum0 : ∑ k : Fin (n' + 1), r k * (w k - w_bar) = 0 := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
        dsimp only [w_bar, R_tot]
        rw [mul_div_cancel₀ _ hR_pos.ne', sub_self]
      rw [hsum0, zero_mul]
    · suffices hdiff0 :
          ∫ e, ((coxWeightedScore r w f e) ^ 2 - coxWeightedInfo r w f e) ∂P_pi = 0 by
        linarith [integral_sub hscore_sq_int hinfo_int]
      rw [hsplit_int (fun e ↦ (coxWeightedScore r w f e) ^ 2 - coxWeightedInfo r w f e)
        (hscore_sq_int.sub hinfo_int)]
      simp_rw [fun k ↦ (hpiece k).2, ← Finset.sum_mul]
      have hsum0 : ∑ k : Fin (n' + 1), r k * ((w k - w_bar) ^ 2 - V_tot) = 0 := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
        dsimp only [V_tot, R_tot]
        rw [mul_div_cancel₀ _ hR_pos.ne', sub_self]
      rw [hsum0, zero_mul]

/-- Exact finite-sample Bartlett first-moment identity: under independent exponential failure
times with rates `r_i > 0`, the weighted Cox score has expectation zero for every bounded
measurable time weight `f`. -/
theorem integral_coxWeightedScore_pi_expMeasure {n : ℕ} (r w : Fin n → ℝ) (hr : ∀ i, 0 < r i)
    (f : ℝ → ℝ) (hf : Measurable f) {M_f : ℝ} (hMf : ∀ x, |f x| ≤ M_f) :
    ∫ e : Fin n → ℝ, coxWeightedScore r w f e ∂(Measure.pi fun i ↦ expMeasure (r i)) = 0 :=
  (integral_coxWeightedScore_and_sq_aux n r w hr f hf
    ⟨M_f, (abs_nonneg _).trans (hMf 0), hMf⟩).1

/-- Exact finite-sample martingale second-moment identity: under independent exponential failure
times with rates `r_i > 0`, the second moment of the weighted Cox score equals the expectation of
the weighted Cox observed information for every bounded measurable time weight `f`. -/
theorem integral_coxWeightedScore_sq_pi_expMeasure {n : ℕ} (r w : Fin n → ℝ) (hr : ∀ i, 0 < r i)
    (f : ℝ → ℝ) (hf : Measurable f) {M_f : ℝ} (hMf : ∀ x, |f x| ≤ M_f) :
    ∫ e : Fin n → ℝ, (coxWeightedScore r w f e) ^ 2 ∂(Measure.pi fun i ↦ expMeasure (r i)) =
      ∫ e : Fin n → ℝ, coxWeightedInfo r w f e ∂(Measure.pi fun i ↦ expMeasure (r i)) :=
  (integral_coxWeightedScore_and_sq_aux n r w hr f hf
    ⟨M_f, (abs_nonneg _).trans (hMf 0), hMf⟩).2

/-- Upper bound on the tail weighted Cox information `f = (Ioi τ).indicator 1` under independent
exponential failure times: `𝔼[I_{>τ}] ≤ 4 M_w^2 ∑_i exp(-r_i τ)`. -/
theorem integral_coxWeightedInfo_indicator_Ioi_le {n : ℕ} (r w : Fin n → ℝ) (hr : ∀ i, 0 < r i)
    {M_w : ℝ} (hw : ∀ i, |w i| ≤ M_w) {τ : ℝ} (hτ : 0 ≤ τ) :
    ∫ e : Fin n → ℝ, coxWeightedInfo r w ((Ioi τ).indicator (fun _ ↦ (1 : ℝ))) e
        ∂(Measure.pi fun i ↦ expMeasure (r i)) ≤
      4 * M_w ^ 2 * ∑ i : Fin n, Real.exp (-(r i * τ)) := by
  have _ : ∀ i : Fin n, IsProbabilityMeasure (expMeasure (r i)) :=
    fun i ↦ isProbabilityMeasure_expMeasure (hr i)
  let P_pi := Measure.pi fun i : Fin n ↦ expMeasure (r i)
  let f : ℝ → ℝ := (Ioi τ).indicator (fun _ ↦ (1 : ℝ))
  have hf_meas : Measurable f := measurable_const.indicator measurableSet_Ioi
  have hf_bdd : ∀ x, |f x| ≤ 1 := fun x ↦ by
    dsimp only [f]; by_cases hx : x ∈ Ioi τ <;> simp [hx]
  have hinfo_int : Integrable (coxWeightedInfo r w f) P_pi :=
    Integrable.of_bound (measurable_coxWeightedInfo r w f hf_meas).aestronglyMeasurable
      ((n : ℝ) * ((1 : ℝ) ^ 2 * (4 * M_w ^ 2)))
      (Filter.Eventually.of_forall fun e ↦ by
        obtain ⟨hnn, hle⟩ := coxWeightedInfo_nonneg_and_le hr f hw hf_bdd e
        rwa [Real.norm_of_nonneg hnn])
  have hf_int : ∀ i : Fin n, Integrable (fun e : Fin n → ℝ ↦ f (e i)) P_pi := fun i ↦
    Integrable.of_bound (hf_meas.comp (measurable_pi_apply i)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun e ↦ by simpa [Real.norm_eq_abs] using hf_bdd (e i))
  have hsum_int_and_eq : ∀ s : Finset (Fin n),
      Integrable (fun e : Fin n → ℝ ↦ ∑ i ∈ s, f (e i)) P_pi ∧
      ∫ e : Fin n → ℝ, (∑ i ∈ s, f (e i)) ∂P_pi = ∑ i ∈ s, ∫ e : Fin n → ℝ, f (e i) ∂P_pi := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have hfun : (fun e : Fin n → ℝ ↦ ∑ i ∈ insert a s, f (e i)) =
          fun e ↦ f (e a) + ∑ i ∈ s, f (e i) := funext fun e ↦ Finset.sum_insert ha
      rw [hfun, Finset.sum_insert ha]
      exact ⟨(hf_int a).add ih.1, by rw [integral_add (hf_int a) ih.1, ih.2]⟩
  have hdom_int : Integrable (fun e : Fin n → ℝ ↦ 4 * M_w ^ 2 * ∑ i : Fin n, f (e i)) P_pi :=
    (hsum_int_and_eq Finset.univ).1.const_mul _
  have hle_pt : ∀ e : Fin n → ℝ, coxWeightedInfo r w f e ≤ 4 * M_w ^ 2 * ∑ i : Fin n, f (e i) := by
    intro e
    rw [coxWeightedInfo_apply, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    obtain ⟨_, hle⟩ := coxWeightedInfo_term_nonneg_and_le hr hw e i
    have hf_sq : (f (e i)) ^ 2 = f (e i) := by
      dsimp only [f]; by_cases hx : e i ∈ Ioi τ <;> simp [hx]
    have hf_nn : 0 ≤ f (e i) := by
      dsimp only [f]; by_cases hx : e i ∈ Ioi τ <;> simp [hx]
    rw [hf_sq, mul_comm (4 * M_w ^ 2)]
    exact mul_le_mul_of_nonneg_left hle hf_nn
  calc ∫ e, coxWeightedInfo r w f e ∂P_pi
      ≤ ∫ e, (4 * M_w ^ 2 * ∑ i : Fin n, f (e i)) ∂P_pi :=
        integral_mono hinfo_int hdom_int hle_pt
    _ = 4 * M_w ^ 2 * ∑ i : Fin n, ∫ e, f (e i) ∂P_pi := by
        rw [integral_const_mul, (hsum_int_and_eq Finset.univ).2]
    _ = 4 * M_w ^ 2 * ∑ i : Fin n, Real.exp (-(r i * τ)) := by
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi : HasLaw (fun e : Fin n → ℝ ↦ e i) (expMeasure (r i)) P_pi :=
          ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval _ i).map_eq⟩
        change ∫ e, (f ∘ fun e' : Fin n → ℝ ↦ e' i) e ∂P_pi = _
        rw [hi.integral_comp hf_meas.aestronglyMeasurable, integral_indicator measurableSet_Ioi,
          setIntegral_const, smul_eq_mul, mul_one, measureReal_Ioi_expMeasure (hr i) τ,
          ite_eq_left_iff.mpr fun hn ↦ absurd hτ hn]

/-- Tail `L²` variance bound on the truncated Cox score for `f = (Ioi τ).indicator 1`:
`𝔼[S_{>τ}^2] ≤ 4 M_w^2 ∑_i exp(-r_i τ)`. -/
theorem integral_coxWeightedScore_sq_indicator_Ioi_le {n : ℕ} (r w : Fin n → ℝ) (hr : ∀ i, 0 < r i)
    {M_w : ℝ} (hw : ∀ i, |w i| ≤ M_w) {τ : ℝ} (hτ : 0 ≤ τ) :
    ∫ e : Fin n → ℝ, (coxWeightedScore r w ((Ioi τ).indicator (fun _ ↦ (1 : ℝ))) e) ^ 2
        ∂(Measure.pi fun i ↦ expMeasure (r i)) ≤
      4 * M_w ^ 2 * ∑ i : Fin n, Real.exp (-(r i * τ)) := by
  have h1 : ∀ x : ℝ, |(Ioi τ).indicator (fun _ ↦ (1 : ℝ)) x| ≤ 1 := fun x ↦ by
    by_cases hx : x ∈ Ioi τ <;> simp [hx]
  rw [integral_coxWeightedScore_sq_pi_expMeasure r w hr _
    (measurable_const.indicator measurableSet_Ioi) h1]
  exact integral_coxWeightedInfo_indicator_Ioi_le r w hr hw hτ

end Papers.arxiv_2603_27718
