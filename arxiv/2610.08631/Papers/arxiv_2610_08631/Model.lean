module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Balazs Hoffmann, Miklos Rasonyi,
   "Exponential investors with weakly mean-reverting prices", arXiv:2610.08631 (v1),
   https://arxiv.org/abs/2610.08631v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess
public import Papers.arxiv_2610_08631.ItoAlgebra
public import Papers.arxiv_2610_08631.SmoothedPower
public import Papers.arxiv_2610_08631.WeakMeanRevSDE

import PaperLib.Probability.StochasticCalculus.ItoProcess
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization

/-!
# Market Model, Gains Process, and Exponential Utility Optimization (Section 2)

This module formalizes the financial market model and exponential utility maximization problem
from Section 2 (equations (2.1), (2.3)–(2.6)) of Balázs Hoffmann and Miklós Rásonyi,
*"Exponential investors with weakly mean-reverting prices"* (`arXiv:2610.08631v1`).

## Main Definitions

* `Papers.arxiv_2610_08631.riskyPrice`: the risky asset price $S_t = \mu t + X_t$ (2.1).
* `Papers.arxiv_2610_08631.marketPriceOfRisk`: the drift
  $\theta_t = \mu - \alpha\,\mathrm{sgn}(X_t)|X_t|^\beta$ (2.3).
* `Papers.arxiv_2610_08631.truncateHorizon`,
  `Papers.arxiv_2610_08631.IsSIntegrableOn`,
  `Papers.arxiv_2610_08631.gainsProcess`,
  `Papers.arxiv_2610_08631.IsAdmissibleStrategy`: $S$-integrable strategies, the gains process
  $V_t^H = (H \cdot S)_t = \int_0^{t \wedge T} H_s \theta_s\,ds + \int_0^{t \wedge T} H_s\,dB_s$,
  and the admissible strategy class $\mathcal{A}_T$.
* `Papers.arxiv_2610_08631.optimalValue`,
  `Papers.arxiv_2610_08631.certaintyEquivalent`,
  `Papers.arxiv_2610_08631.certaintyEquivalentOrder`: optimal value $u_T$ (2.4), certainty
  equivalent $c_T$ (2.5), and certainty-equivalent growth order $C(\mathbb{H})$ (2.6).

## Main Results

* `Papers.arxiv_2610_08631.isItoProcess_riskyPrice`: $dS_t = \theta_t\,dt + dB_t$ (2.3).
* `Papers.arxiv_2610_08631.isItoProcess_gainsProcess`: the gains process $V^H$ of any
  $S$-integrable strategy is a continuous Brownian Itô process stopped at $T$.
* `Papers.arxiv_2610_08631.zero_isAdmissibleStrategy`: the zero strategy $H \equiv 0$ is
  admissible on every horizon $T$.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2610_08631

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- Risky asset price process $S_t = \mu t + X_t$ from (2.1). -/
noncomputable def riskyPrice (μ : ℝ) (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  μ * (t : ℝ) + X t ω

/-- Definitional unfolding lemma for `riskyPrice`. -/
theorem riskyPrice_def (μ : ℝ) (X : ℝ≥0 → Ω → ℝ) :
    riskyPrice μ X = fun (t : ℝ≥0) ω ↦ μ * (t : ℝ) + X t ω := rfl

@[simp]
theorem riskyPrice_zero (μ : ℝ) {X : ℝ≥0 → Ω → ℝ} {ω : Ω} (hX0 : X 0 ω = 0) :
    riskyPrice μ X 0 ω = 0 := by
  simp [riskyPrice, hX0]

theorem continuous_riskyPrice (μ : ℝ) {X : ℝ≥0 → Ω → ℝ}
    (hX_cont : ∀ ω, Continuous (fun t : ℝ≥0 ↦ X t ω)) (ω : Ω) :
    Continuous (fun t : ℝ≥0 ↦ riskyPrice μ X t ω) :=
  (continuous_const.mul NNReal.continuous_coe : Continuous (fun t : ℝ≥0 ↦ μ * (t : ℝ))).add
    (hX_cont ω)

theorem stronglyAdapted_riskyPrice (μ : ℝ) {X : ℝ≥0 → Ω → ℝ}
    (hX_adap : StronglyAdapted ℱ X) : StronglyAdapted ℱ (riskyPrice μ X) := fun t ↦
  stronglyMeasurable_const.add (hX_adap t)

/-- Market price of risk (drift of $S$) $\theta_t = \mu - \alpha\,\mathrm{sgn}(X_t)|X_t|^\beta$
from (2.3). -/
noncomputable def marketPriceOfRisk (α β μ : ℝ) (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  μ - α * signedPower β (X t ω)

/-- Definitional unfolding lemma for `marketPriceOfRisk`. -/
theorem marketPriceOfRisk_def (α β μ : ℝ) (X : ℝ≥0 → Ω → ℝ) :
    marketPriceOfRisk α β μ X = fun t ω ↦ μ - α * signedPower β (X t ω) := rfl

theorem continuous_marketPriceOfRisk {α β : ℝ} (hβ0 : 0 < β) (μ : ℝ)
    {X : ℝ≥0 → Ω → ℝ} (hX_cont : ∀ ω, Continuous (fun t ↦ X t ω)) (ω : Ω) :
    Continuous (fun t ↦ marketPriceOfRisk α β μ X t ω) :=
  continuous_const.sub (continuous_const.mul ((continuous_signedPower hβ0).comp (hX_cont ω)))

theorem isStronglyPredictable_marketPriceOfRisk {α β : ℝ} (hβ0 : 0 < β) (μ : ℝ)
    {X : ℝ≥0 → Ω → ℝ} (hX_adap : StronglyAdapted ℱ X)
    (hX_cont : ∀ ω, Continuous (fun t ↦ X t ω)) :
    IsStronglyPredictable ℱ (marketPriceOfRisk α β μ X) :=
  StronglyAdapted.isStronglyPredictable_of_continuous
    (fun t ↦ stronglyMeasurable_const.sub (stronglyMeasurable_const.mul
      ((continuous_signedPower hβ0).comp_stronglyMeasurable (hX_adap t))))
    (continuous_marketPriceOfRisk hβ0 μ hX_cont)

theorem locallyBrownianIntegrable_marketPriceOfRisk {α β : ℝ} (hβ0 : 0 < β)
    (μ : ℝ) {X : ℝ≥0 → Ω → ℝ} (hX_adap : StronglyAdapted ℱ X)
    (hX_cont : ∀ ω, Continuous (fun t ↦ X t ω)) :
    LocallyBrownianIntegrable ℱ P (marketPriceOfRisk α β μ X) := by
  refine ⟨isStronglyPredictable_marketPriceOfRisk hβ0 μ hX_adap hX_cont,
    .of_forall fun ω T ↦ ?_⟩
  rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_marketPriceOfRisk hβ0 μ hX_cont ω).continuousOn
  exact MemLp.of_bound
    (continuous_marketPriceOfRisk hβ0 μ hX_cont ω).aestronglyMeasurable C
    (by
      rw [timeMeasure_def]
      exact (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ hC s ⟨bot_le, hs.2⟩)

/-- The risky price process $S_t = \mu t + X_t$ is a continuous Brownian Itô process with
drift $\theta_t$ and unit diffusion: $dS_t = \theta_t\,dt + dB_t$ (2.3). -/
theorem isItoProcess_riskyPrice (hB : IsFilteredPreBrownianReal ℱ B P)
    (hcB : ∀ ω, Continuous (fun t ↦ B t ω)) {α β : ℝ} (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1)
    (μ : ℝ) :
    IsItoProcess ℱ B P (riskyPrice μ (weakMeanRevFactor α β B))
      (marketPriceOfRisk α β μ (weakMeanRevFactor α β B)) 1 := by
  have hlin : IsItoProcess ℱ B P (fun (t : ℝ≥0) (_ : Ω) ↦ μ * (t : ℝ)) (fun _ _ ↦ μ) 0 := by
    have hd : ∀ t : ℝ, HasDerivAt (fun r : ℝ ↦ μ * r) μ t := fun t ↦ by
      simpa using (hasDerivAt_id t).const_mul μ
    exact isItoProcess_det_time hB (.of_forall hcB) hd continuous_const
  have hsum := hlin.add (isItoProcess_weakMeanRevFactor hB hcB hα hβ0 hβ1)
  have h1 : (fun (t : ℝ≥0) (_ : Ω) ↦ μ * (t : ℝ)) + weakMeanRevFactor α β B =
      riskyPrice μ (weakMeanRevFactor α β B) := by
    ext t ω; rfl
  have h2 : (fun (_ : ℝ≥0) (_ : Ω) ↦ μ) +
      (fun t ω ↦ weakMeanRevDrift α β (weakMeanRevFactor α β B t ω)) =
      marketPriceOfRisk α β μ (weakMeanRevFactor α β B) := by
    ext t ω; simp [marketPriceOfRisk, weakMeanRevDrift_def, sub_eq_add_neg]
  have h3 : (0 : ℝ≥0 → Ω → ℝ) + 1 = 1 := zero_add 1
  rwa [h1, h2, h3] at hsum

/-- Horizon truncation $H_t \mathbf{1}_{\{t \le T\}}$, isolating the behavior of a trading
strategy on $[0, T]$. -/
noncomputable def truncateHorizon (T : ℝ≥0) (H : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  if t ≤ T then H t ω else 0

/-- Definitional unfolding lemma for `truncateHorizon`. -/
theorem truncateHorizon_def (T : ℝ≥0) (H : ℝ≥0 → Ω → ℝ) :
    truncateHorizon T H = fun t ω ↦ if t ≤ T then H t ω else 0 := rfl

/-- Predictability and $S$-integrability on $[0, T]$ for $dS_t = \theta_t\,dt + dB_t$: $H$ is
strongly predictable and satisfies $\int_0^T |H_s \theta_s|\,ds < \infty$ and
$\int_0^T H_s^2\,ds < \infty$ almost surely. -/
def IsSIntegrableOn (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (θ : ℝ≥0 → Ω → ℝ)
    (T : ℝ≥0) (H : ℝ≥0 → Ω → ℝ) : Prop :=
  IsStronglyPredictable ℱ H ∧
    (∀ᵐ ω ∂P, IntegrableOn (fun s ↦ H s ω * θ s ω) (Ioc 0 T) nnvolume) ∧
    (∀ᵐ ω ∂P, MemLp (fun s ↦ H s ω) 2
      ((volume.restrict (Ioc 0 (T : ℝ))).comap ((↑) : ℝ≥0 → ℝ)))

/-- Definitional unfolding lemma for `IsSIntegrableOn`. -/
theorem isSIntegrableOn_def (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (θ : ℝ≥0 → Ω → ℝ)
    (T : ℝ≥0) (H : ℝ≥0 → Ω → ℝ) :
    IsSIntegrableOn ℱ P θ T H ↔
      IsStronglyPredictable ℱ H ∧
        (∀ᵐ ω ∂P, IntegrableOn (fun s ↦ H s ω * θ s ω) (Ioc 0 T) nnvolume) ∧
        (∀ᵐ ω ∂P, MemLp (fun s ↦ H s ω) 2
          ((volume.restrict (Ioc 0 (T : ℝ))).comap ((↑) : ℝ≥0 → ℝ))) := Iff.rfl

private lemma memLp_truncateHorizon_of_memLp {T U : ℝ≥0} {f : ℝ≥0 → ℝ}
    (hf : MemLp f 2 (nnvolume.restrict (Ioc 0 T))) :
    MemLp (fun s ↦ if s ≤ T then f s else 0) 2 (nnvolume.restrict (Ioc 0 U)) := by
  have hind : (fun s : ℝ≥0 ↦ if s ≤ T then f s else 0) =ᵐ[nnvolume.restrict (Ioc 0 U)]
      (Iic T).indicator f := by
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun s _ ↦ ?_
    by_cases hsT : s ≤ T
    · exact (ite_eq_left hsT).trans (indicator_of_mem hsT f).symm
    · exact (ite_eq_right hsT).trans (indicator_of_notMem hsT f).symm
  have hind_mem : MemLp ((Iic T).indicator f) 2 (nnvolume.restrict (Ioc 0 U)) := by
    have hsm0 : AEStronglyMeasurable ((Ioc 0 T).indicator f) (nnvolume.restrict (Ioc 0 U)) := by
      rw [aestronglyMeasurable_indicator_iff measurableSet_Ioc,
        Measure.restrict_restrict measurableSet_Ioc]
      exact hf.aestronglyMeasurable.mono_measure (Measure.restrict_mono_set _ inter_subset_left)
    have hsm_eq : (Ioc 0 T).indicator f =ᵐ[nnvolume.restrict (Ioc 0 U)] (Iic T).indicator f := by
      refine ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ ?_
      by_cases hsT : s ≤ T
      · rw [indicator_of_mem (mem_Ioc.mpr ⟨(mem_Ioc.mp hs).1, hsT⟩), indicator_of_mem hsT]
      · rw [indicator_of_notMem (fun h ↦ hsT (mem_Ioc.mp h).2), indicator_of_notMem hsT]
    have hsm : AEStronglyMeasurable ((Iic T).indicator f) (nnvolume.restrict (Ioc 0 U)) :=
      hsm0.congr hsm_eq
    refine (memLp_two_iff_integrable_sq hsm).mpr ?_
    have hsq_eq : (fun s ↦ ((Iic T).indicator f s) ^ 2) = (Iic T).indicator (fun s ↦ f s ^ 2) := by
      ext s; by_cases hs : s ∈ Iic T <;> simp [hs]
    rw [hsq_eq, integrable_indicator_iff measurableSet_Iic, IntegrableOn,
      Measure.restrict_restrict measurableSet_Iic]
    refine hf.integrable_sq.mono_measure (Measure.restrict_mono ?_ le_rfl)
    intro s hs
    exact ⟨hs.2.1, hs.1⟩
  exact hind_mem.ae_eq hind.symm

theorem IsSIntegrableOn.locallyBrownianIntegrable_truncateHorizon
    {θ : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {H : ℝ≥0 → Ω → ℝ}
    (hH : IsSIntegrableOn ℱ P θ T H) :
    LocallyBrownianIntegrable ℱ P (truncateHorizon T H) := by
  refine ⟨hH.1.measurable.isStronglyPredictable_ite_zero measurableSet_Iic, ?_⟩
  filter_upwards [hH.2.2] with ω hω U
  rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def] at hω ⊢
  exact memLp_truncateHorizon_of_memLp hω

/-- Gains process $V_t^H := (H \cdot S)_t = \int_0^{t \wedge T} H_s \theta_s\,ds +
\int_0^{t \wedge T} H_s\,dB_s$ on $[0, T]$. -/
noncomputable def gainsProcess (hB : IsFilteredPreBrownianReal ℱ B P)
    (θ : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (H : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  (∫ s in Ioc 0 (min t T), H s ω * θ s ω ∂nnvolume) +
    hB.localItoIntegral (truncateHorizon T H) (min t T) ω

/-- Definitional unfolding lemma for `gainsProcess`. -/
theorem gainsProcess_def (hB : IsFilteredPreBrownianReal ℱ B P)
    (θ : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (H : ℝ≥0 → Ω → ℝ) :
    gainsProcess hB θ T H = fun t ω ↦
      (∫ s in Ioc 0 (min t T), H s ω * θ s ω ∂nnvolume) +
        hB.localItoIntegral (truncateHorizon T H) (min t T) ω := rfl

private lemma locallyBrownianIntegrable_truncateHorizon_of_loc {T : ℝ≥0}
    {H : ℝ≥0 → Ω → ℝ} (hH_loc : LocallyBrownianIntegrable ℱ P H) :
    LocallyBrownianIntegrable ℱ P (truncateHorizon T H) := by
  refine ⟨hH_loc.isStronglyPredictable.measurable.isStronglyPredictable_ite_zero measurableSet_Iic,
    ?_⟩
  filter_upwards [hH_loc.ae_memLp] with ω hω U
  have hT := hω T
  rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def] at hT ⊢
  exact memLp_truncateHorizon_of_memLp hT

private lemma truncateHorizon_eq_ite_stopping {T : ℝ≥0} (H : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) :
    truncateHorizon T H s ω = if (s : WithTop ℝ≥0) ≤ T then H s ω else 0 := by
  by_cases hs : s ≤ T
  · have hle : (s : WithTop ℝ≥0) ≤ T := WithTop.coe_le_coe.mpr hs
    rw [truncateHorizon, ite_eq_left hs, ite_eq_left hle]
  · have hnot : ¬ (s : WithTop ℝ≥0) ≤ T := fun h ↦ hs (WithTop.coe_le_coe.mp h)
    rw [truncateHorizon, ite_eq_right hs, ite_eq_right hnot]

/-- When $H$ is globally locally integrable, `gainsProcess hB θ T H` agrees on $[0, T]$ with
$\int_0^t H_s \theta_s\,ds + \int_0^t H_s\,dB_s$ up to `P`-a.e. equality. -/
theorem gainsProcess_eq_ae_of_locallyBrownianIntegrable (hB : IsFilteredPreBrownianReal ℱ B P)
    (hcB : ∀ᵐ ω ∂P, Continuous (fun t ↦ B t ω)) (θ : ℝ≥0 → Ω → ℝ) {T : ℝ≥0}
    {H : ℝ≥0 → Ω → ℝ} (hH_loc : LocallyBrownianIntegrable ℱ P H) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ T →
      gainsProcess hB θ T H t ω =
        (∫ s in Ioc 0 t, H s ω * θ s ω ∂nnvolume) + hB.localItoIntegral H t ω := by
  have htr_loc := locallyBrownianIntegrable_truncateHorizon_of_loc (T := T) hH_loc
  have hind : hB.localItoIntegral (truncateHorizon T H) ≡ᵐ[P]
      stoppedProcess (hB.localItoIntegral H) (fun _ ↦ (T : WithTop ℝ≥0)) :=
    (hB.localItoIntegral_congr_indist hcB htr_loc
      (hH_loc.ite_le (isStoppingTime_const ℱ T)).isStronglyPredictable fun _ ↦
        .of_forall fun ω ↦ .of_forall fun s ↦ truncateHorizon_eq_ite_stopping H s ω).trans
      (hB.localItoIntegral_ite_le_indist hcB hH_loc (isStoppingTime_const ℱ T))
  filter_upwards [hind] with ω hω t ht
  have hmin : min t T = t := min_eq_left ht
  have hstop : stoppedProcess (hB.localItoIntegral H) (fun _ ↦ (T : WithTop ℝ≥0)) t ω =
      hB.localItoIntegral H t ω :=
    stoppedProcess_eq_of_le (τ := fun _ ↦ (T : WithTop ℝ≥0)) (WithTop.coe_le_coe.mpr ht)
  dsimp only [gainsProcess]
  rw [hmin, hω t, hstop]

private lemma isStronglyPredictable_stopped_const {T : ℝ≥0} {Y : ℝ≥0 → Ω → ℝ}
    (hY : IsStronglyPredictable ℱ Y) :
    IsStronglyPredictable ℱ (fun t ω ↦ Y (min t T) ω) := by
  classical
  have hY_le : IsStronglyPredictable ℱ (fun t ω ↦ if t ≤ T then Y t ω else 0) :=
    hY.measurable.isStronglyPredictable_ite_zero measurableSet_Iic
  have hY_T : StronglyMeasurable[ℱ T] (Y T) := hY.stronglyAdapted T
  let Y_gt : ℝ≥0 → Ω → ℝ := fun t ω ↦ if T < t then Y T ω else 0
  have hY_gt : IsStronglyPredictable ℱ Y_gt := by
    refine Measurable.stronglyMeasurable fun S hS ↦ ?_
    have hA : MeasurableSet[ℱ.predictable] (Ioi T ×ˢ (Y T ⁻¹' S)) :=
      measurableSet_predictable_Ioi_prod (hY_T.measurable hS)
    have hgt : MeasurableSet[ℱ.predictable] (Ioi T ×ˢ (univ : Set Ω)) :=
      measurableSet_predictable_Ioi_prod MeasurableSet.univ
    have hpre : Function.uncurry Y_gt ⁻¹' S =
        (Ioi T ×ˢ (Y T ⁻¹' S)) ∪ if (0 : ℝ) ∈ S then (Ioi T ×ˢ (univ : Set Ω))ᶜ else ∅ := by
      ext p
      rcases p with ⟨t, ω⟩
      simp only [mem_preimage, Function.uncurry, Y_gt]
      by_cases hlt : T < t <;> by_cases h0 : (0 : ℝ) ∈ S <;> simp [hlt, h0]
    rw [hpre]
    refine hA.union ?_
    split_ifs
    · exact hgt.compl
    · exact @MeasurableSet.empty _ ℱ.predictable
  have hsum : (fun t ω ↦ Y (min t T) ω) =
      (fun t ω ↦ if t ≤ T then Y t ω else 0) + Y_gt := by
    ext t ω
    simp only [Pi.add_apply, Y_gt]
    by_cases hle : t ≤ T
    · have hnot : ¬ T < t := not_lt_of_ge hle
      rw [min_eq_left hle, ite_eq_left hle, ite_eq_right hnot, add_zero]
    · have hlt : T < t := lt_of_not_ge hle
      rw [min_eq_right hlt.le, ite_eq_right hle, ite_eq_left hlt, zero_add]
  rw [hsum]
  exact hY_le.add hY_gt

/-- For any $S$-integrable strategy $H$, its gains process $V^H$ on $[0, T]$ is a continuous
Brownian Itô process stopped at $T$. -/
theorem isItoProcess_gainsProcess (hB : IsFilteredPreBrownianReal ℱ B P)
    (hcB : ∀ᵐ ω ∂P, Continuous (fun t ↦ B t ω)) {θ : ℝ≥0 → Ω → ℝ}
    (hθ_pred : IsStronglyPredictable ℱ θ) {T : ℝ≥0} {H : ℝ≥0 → Ω → ℝ}
    (hH : IsSIntegrableOn ℱ P θ T H) :
    IsItoProcess ℱ B P (gainsProcess hB θ T H)
      (fun t ω ↦ truncateHorizon T H t ω * θ t ω) (truncateHorizon T H) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have htr_loc := hH.locallyBrownianIntegrable_truncateHorizon
  have hdrift_pred : IsStronglyPredictable ℱ (fun t ω ↦ truncateHorizon T H t ω * θ t ω) :=
    htr_loc.isStronglyPredictable.mul hθ_pred
  have hdrift_int : ∀ᵐ ω ∂P, ∀ U : ℝ≥0,
      IntegrableOn (fun s ↦ truncateHorizon T H s ω * θ s ω) (Ioc 0 U) nnvolume := by
    filter_upwards [hH.2.1] with ω hω U
    have hind : (fun s : ℝ≥0 ↦ truncateHorizon T H s ω * θ s ω) =ᵐ[nnvolume.restrict (Ioc 0 U)]
        (Ioc 0 T).indicator (fun s ↦ H s ω * θ s ω) := by
      refine ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ ?_
      by_cases hsT : s ≤ T
      · have hmem : s ∈ Ioc 0 T := ⟨hs.1, hsT⟩
        exact (by rw [truncateHorizon, ite_eq_left hsT] :
          truncateHorizon T H s ω * θ s ω = H s ω * θ s ω).trans
          (indicator_of_mem hmem (fun r ↦ H r ω * θ r ω)).symm
      · have hnot : s ∉ Ioc 0 T := fun h ↦ hsT h.2
        exact (by rw [truncateHorizon, ite_eq_right hsT, zero_mul] :
          truncateHorizon T H s ω * θ s ω = 0).trans
          (indicator_of_notMem hnot (fun r ↦ H r ω * θ r ω)).symm
    have hind_int : IntegrableOn ((Ioc 0 T).indicator (fun s ↦ H s ω * θ s ω)) (Ioc 0 U)
        nnvolume := by
      rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioc, IntegrableOn,
        Measure.restrict_restrict measurableSet_Ioc]
      exact Integrable.mono_measure hω (Measure.restrict_mono_set _ inter_subset_left)
    exact hind_int.congr hind.symm
  have hV_pred : IsStronglyPredictable ℱ (gainsProcess hB θ T H) := by
    let μtr : ℝ≥0 → Ω → ℝ := fun s ω ↦ truncateHorizon T H s ω * θ s ω
    have h1 : IsStronglyPredictable ℱ (fun t ω ↦ ∫ s in Ioc 0 t, μtr s ω ∂nnvolume) :=
      isStronglyPredictable_integral_Ioc hdrift_pred
    have h2 : IsStronglyPredictable ℱ (hB.localItoIntegral (truncateHorizon T H)) :=
      hB.isStronglyPredictable_localItoIntegral (truncateHorizon T H)
    have hV_eq : gainsProcess hB θ T H =
        fun t ω ↦ (∫ s in Ioc 0 (min t T), μtr s ω ∂nnvolume) +
          hB.localItoIntegral (truncateHorizon T H) (min t T) ω := by
      ext t ω
      simp only [gainsProcess]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      simp [μtr, truncateHorizon, hs.2.trans (min_le_right t T)]
    rw [hV_eq]
    exact isStronglyPredictable_stopped_const (h1.add h2)
  have hV_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ gainsProcess hB θ T H t ω) := by
    filter_upwards [hH.2.1, hB.ae_continuous_localItoIntegral hcB htr_loc] with ω hω hI
    have h1 : Continuous (fun t : ℝ≥0 ↦
        ∫ s in Ioc 0 t, (Ioc 0 T).indicator (fun r ↦ H r ω * θ r ω) s ∂nnvolume) :=
      continuous_integral_Ioc_of_forall_integrable fun U ↦ by
        rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioc, IntegrableOn,
          Measure.restrict_restrict measurableSet_Ioc]
        exact Integrable.mono_measure hω (Measure.restrict_mono_set _ inter_subset_left)
    have h1_eq : (fun t : ℝ≥0 ↦ ∫ s in Ioc 0 (min t T), H s ω * θ s ω ∂nnvolume) =
        fun t : ℝ≥0 ↦
          ∫ s in Ioc 0 t, (Ioc 0 T).indicator (fun r ↦ H r ω * θ r ω) s ∂nnvolume := by
      ext t
      rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
      congr 1; ext s
      by_cases h1s : s ∈ Ioc 0 (min t T) <;> by_cases h2s : s ∈ Ioc 0 t <;>
        by_cases h3s : s ∈ Ioc 0 T <;>
        simp_all [mem_Ioc, le_min_iff]
    have h_eq : (fun t : ℝ≥0 ↦ gainsProcess hB θ T H t ω) =
        (fun t : ℝ≥0 ↦ ∫ s in Ioc 0 (min t T), H s ω * θ s ω ∂nnvolume) +
          (fun t : ℝ≥0 ↦ hB.localItoIntegral (truncateHorizon T H) (min t T) ω) := rfl
    rw [h_eq, h1_eq]
    exact h1.add (hI.comp (continuous_id.min continuous_const))
  refine ⟨hB, hcB, hV_pred, hV_cont, hdrift_pred, hdrift_int, htr_loc, ?_⟩
  have hstop_ito : stoppedProcess (hB.localItoIntegral (truncateHorizon T H))
      (fun _ ↦ (T : WithTop ℝ≥0)) ≡ᵐ[P] hB.localItoIntegral (truncateHorizon T H) := by
    refine (hB.stoppedProcess_localItoIntegral_indist hcB htr_loc
      (isStoppingTime_const ℱ T)).trans ?_
    exact hB.localItoIntegral_congr_indist hcB (htr_loc.ite_le (isStoppingTime_const ℱ T))
      htr_loc.isStronglyPredictable fun _ ↦ .of_forall fun ω ↦ .of_forall fun s ↦ by
        by_cases hs : (s : WithTop ℝ≥0) ≤ T
        · have hs' : s ≤ T := WithTop.coe_le_coe.mp hs
          rw [ite_eq_left hs, truncateHorizon, ite_eq_left hs']
        · have hs' : ¬ (s ≤ T) := fun h ↦ hs (WithTop.coe_le_coe.mpr h)
          rw [ite_eq_right hs, truncateHorizon, ite_eq_right hs']
  filter_upwards [hstop_ito, hB.localItoIntegral_zero_time_ae_eq hcB htr_loc] with ω hω h0 t
  have hzero : gainsProcess hB θ T H 0 ω = 0 := by
    have h0' : hB.localItoIntegral (truncateHorizon T H) 0 ω = 0 := h0
    simp [gainsProcess, h0']
  rw [hzero, zero_add]
  have hdrift_eq : ∫ s in Ioc 0 t, truncateHorizon T H s ω * θ s ω ∂nnvolume =
      ∫ s in Ioc 0 (min t T), H s ω * θ s ω ∂nnvolume := by
    rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
    congr 1; ext s
    by_cases hs1 : s ∈ Ioc 0 t <;> by_cases hs2 : s ∈ Ioc 0 (min t T)
    · have hsT : s ≤ T := hs2.2.trans (min_le_right t T)
      simp [hs1, hs2, truncateHorizon, hsT]
    · have hnot : ¬ (s ≤ T) := fun h ↦ hs2 ⟨hs1.1, le_min hs1.2 h⟩
      simp [hs1, hs2, truncateHorizon, hnot]
    · exact absurd ⟨hs2.1, hs2.2.trans (min_le_left t T)⟩ hs1
    · simp [hs1, hs2]
  have hito_eq : hB.localItoIntegral (truncateHorizon T H) t ω =
      hB.localItoIntegral (truncateHorizon T H) (min t T) ω := by
    have hst := (hω t).symm
    by_cases ht : t ≤ T
    · rw [min_eq_left ht]
    · have hTu : T ≤ t := le_of_not_ge ht
      rw [min_eq_right hTu]
      rw [stoppedProcess_eq_of_ge (τ := fun _ ↦ (T : WithTop ℝ≥0))
        (WithTop.coe_le_coe.mpr hTu)] at hst
      exact hst
  rw [hdrift_eq, hito_eq]
  rfl

/-- Class $\mathcal{A}_T$ of admissible strategies: predictable, $S$-integrable strategies $H$
whose gains process $V_t^H = (H \cdot S)_t$, $t \in [0, T]$ is bounded from below by a constant. -/
def IsAdmissibleStrategy (hB : IsFilteredPreBrownianReal ℱ B P)
    (θ : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (H : ℝ≥0 → Ω → ℝ) : Prop :=
  IsSIntegrableOn ℱ P θ T H ∧
    ∃ K : ℝ, ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ T → -K ≤ gainsProcess hB θ T H t ω

/-- Definitional unfolding lemma for `IsAdmissibleStrategy`. -/
theorem isAdmissibleStrategy_def (hB : IsFilteredPreBrownianReal ℱ B P)
    (θ : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (H : ℝ≥0 → Ω → ℝ) :
    IsAdmissibleStrategy hB θ T H ↔
      IsSIntegrableOn ℱ P θ T H ∧
        ∃ K : ℝ, ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ T → -K ≤ gainsProcess hB θ T H t ω := Iff.rfl

/-- The identically zero trading strategy $H \equiv 0$ is admissible on every horizon $T$. -/
theorem zero_isAdmissibleStrategy (hB : IsFilteredPreBrownianReal ℱ B P)
    (hcB : ∀ᵐ ω ∂P, Continuous (fun t ↦ B t ω)) (θ : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) :
    IsAdmissibleStrategy hB θ T 0 := by
  have hS : IsSIntegrableOn ℱ P θ T 0 :=
    ⟨stronglyMeasurable_const, .of_forall fun _ ↦ by simp,
      .of_forall fun _ ↦ MemLp.zero⟩
  refine ⟨hS, 0, ?_⟩
  have htr : truncateHorizon T (0 : ℝ≥0 → Ω → ℝ) = 0 := by
    ext t ω; simp [truncateHorizon]
  filter_upwards [hB.localItoIntegral_zero_indist hcB] with ω h0 t _
  simp [gainsProcess, htr, h0 (min t T)]

/-- Optimal expected exponential utility value $u_T := \sup_{H \in \mathcal{A}_T}
\mathbb{E}[-\exp\{-V_T^H\}]$ from (2.4). -/
noncomputable def optimalValue (hB : IsFilteredPreBrownianReal ℱ B P)
    (θ : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) : ℝ :=
  sSup {x : ℝ | ∃ H : ℝ≥0 → Ω → ℝ, IsAdmissibleStrategy hB θ T H ∧
    x = ∫ ω, -Real.exp (-gainsProcess hB θ T H T ω) ∂P}

/-- Definitional unfolding lemma for `optimalValue`. -/
theorem optimalValue_def (hB : IsFilteredPreBrownianReal ℱ B P)
    (θ : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) :
    optimalValue hB θ T =
      sSup {x : ℝ | ∃ H : ℝ≥0 → Ω → ℝ, IsAdmissibleStrategy hB θ T H ∧
        x = ∫ ω, -Real.exp (-gainsProcess hB θ T H T ω) ∂P} := rfl

/-- Certainty equivalent $c_T := -\log(-u_T)$ from (2.5). -/
noncomputable def certaintyEquivalent (hB : IsFilteredPreBrownianReal ℱ B P)
    (θ : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) : ℝ :=
  -Real.log (-optimalValue hB θ T)

/-- Definitional unfolding lemma for `certaintyEquivalent`. -/
theorem certaintyEquivalent_def (hB : IsFilteredPreBrownianReal ℱ B P)
    (θ : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) :
    certaintyEquivalent hB θ T = -Real.log (-optimalValue hB θ T) := rfl

/-- Certainty-equivalent growth order $C(\mathbb{H})$ of a strategy family
$\mathbb{H} = \{H^T\}_{T \ge 1}$ from (2.6). -/
noncomputable def certaintyEquivalentOrder (hB : IsFilteredPreBrownianReal ℱ B P)
    (θ : ℝ≥0 → Ω → ℝ) (H : ℝ≥0 → ℝ≥0 → Ω → ℝ) : ℝ :=
  sSup {ϑ : ℝ | 0 < ϑ ∧
    (0 : EReal) < Filter.liminf (fun T : ℝ≥0 ↦
      ((-Real.log (∫ ω, Real.exp (-gainsProcess hB θ T (H T) T ω) ∂P) /
        (T : ℝ) ^ ϑ : ℝ) : EReal)) atTop}

/-- Definitional unfolding lemma for `certaintyEquivalentOrder`. -/
theorem certaintyEquivalentOrder_def (hB : IsFilteredPreBrownianReal ℱ B P)
    (θ : ℝ≥0 → Ω → ℝ) (H : ℝ≥0 → ℝ≥0 → Ω → ℝ) :
    certaintyEquivalentOrder hB θ H =
      sSup {ϑ : ℝ | 0 < ϑ ∧
        (0 : EReal) < Filter.liminf (fun T : ℝ≥0 ↦
          ((-Real.log (∫ ω, Real.exp (-gainsProcess hB θ T (H T) T ω) ∂P) /
            (T : ℝ) ^ ϑ : ℝ) : EReal)) atTop} := rfl

end Papers.arxiv_2610_08631
