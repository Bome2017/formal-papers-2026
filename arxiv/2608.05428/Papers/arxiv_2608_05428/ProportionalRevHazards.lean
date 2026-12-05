module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Roberto Vila and Frederico Almeida,
"Characterizations of independence between order statistics and rank indicators",
arXiv:2608.05428 (v1), https://arxiv.org/abs/2608.05428. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Sec. 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2608_05428.LeftCensoring
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.Probability.Cdf.Density

/-!
# Proportional Reversed Hazards in Multiple Left-Censoring

Proportional reversed hazards characterization for multiple left-censoring of independent
nonnegative absolutely continuous random variables $Y, C_1, \ldots, C_n$. When
$r_{C_j}(t) = \beta_j r_Y(t)$ ($\beta_j > 0$), the observed maximum
$Z = \max\{Y, C_1, \ldots, C_n\}$ and uncensored indicator
$\delta = \mathbf{1}_{\{Y \ge C_j\text{ for all } j\}}$ are independent and
$\mathbb{P}(\delta = 1) = (1 + \sum_{j=1}^n \beta_j)^{-1}$. Conversely, for $n = 1$ under
non-degenerate censoring $0 < \mathbb{P}(Y \ge C) < 1$, independence of $Z$ and $\delta$ implies
proportional reversed hazards with $\beta = (1 - \mathbb{P}(Y \ge C)) / \mathbb{P}(Y \ge C)$;
without non-degeneracy, separated uniform supports yield counterexamples.

## Main declarations

- `Papers.arxiv_2608_05428.revHazardRate`, `Papers.arxiv_2608_05428.HasProportionalRevHazards`:
  reversed hazard rate $r_\mu(t) = f_\mu(t) / F_\mu(t)$ and proportional reversed hazards relation
  $F_\mu(t) = F_{\mu_0}(t)^\beta$ ($\beta > 0$), with backward exponential CDF reconstruction
  `Papers.arxiv_2608_05428.cdf_eq_div_exp_integral_revHazardRate` and differential
  characterization
  `Papers.arxiv_2608_05428.ae_revHazardRate_eq_mul_iff_hasProportionalRevHazards`.
- `Papers.arxiv_2608_05428.indepFun_leftCensored_of_proportional_revHazardRate`,
  `Papers.arxiv_2608_05428.indepFun_leftCensored_of_forall_revHazardRate_eq`,
  `Papers.arxiv_2608_05428.indepFun_leftCensored_of_hasProportionalRevHazards`,
  `Papers.arxiv_2608_05428.measureReal_leftCensoredIndicator_of_hasProportionalRevHazards`:
  independence and uncensored probability $(1 + \sum_j \beta_j)^{-1}$ under proportional reversed
  hazards.
- `Papers.arxiv_2608_05428.indepFun_max_indicator_iff_exists_proportional_revHazardRate`,
  `Papers.arxiv_2608_05428.indepFun_max_indicator_iff_exists_hasProportionalRevHazards`,
  `Papers.arxiv_2608_05428.indepFun_max_indicator_iff_degenerate_or_proportional_revHazardRate`,
  `Papers.arxiv_2608_05428.erratum_prop41_indepFun_without_proportional_revHazardRate_one`,
  `Papers.arxiv_2608_05428.erratum_prop41_indepFun_without_proportional_revHazardRate_zero`:
  bivariate ($n = 1$) proportional reversed hazards characterization under non-degenerate censoring,
  full trichotomy, and separated-support counterexamples.

## Source correspondence

Formalizes Section 4.2 (core proportional-reversed-hazards theorems) of
`main.tex` (`arXiv:2608.05428`):
- `\label{thm:multiple-RPH}`: `revHazardRate`, `HasProportionalRevHazards`,
  `cdf_div_cdf_eq_exp_integral`, `cdf_eq_div_exp_integral_revHazardRate`,
  `ae_revHazardRate_eq_mul_iff_hasProportionalRevHazards`, `setIntegral_Iic_cdf_rpow_eq_div`,
  `integral_cdf_rpow_eq_inv`, `measureReal_leftCensoredIndicator_of_hasProportionalRevHazards`,
  `indepFun_leftCensored_of_hasProportionalRevHazards`,
  `indepFun_leftCensored_of_proportional_revHazardRate`,
  `indepFun_leftCensored_of_forall_revHazardRate_eq`.
- `\label{thm:RPH-characterization}`:
  `indepFun_max_indicator_iff_exists_proportional_revHazardRate`,
  `indepFun_max_indicator_iff_exists_hasProportionalRevHazards`,
  `indepFun_max_indicator_iff_degenerate_or_proportional_revHazardRate`,
  `erratum_prop41_indepFun_without_proportional_revHazardRate_one`,
  `erratum_prop41_indepFun_without_proportional_revHazardRate_zero`.

## Formalization Notes

- **Section 4.2, `\label{thm:RPH-characterization}` (lines 1656--1719)**: The converse argument
  sets $\beta = (1 - \mathbb{P}(\delta = 1)) / \mathbb{P}(\delta = 1) > 0$, which requires
  non-degenerate censoring $0 < \mathbb{P}(Y \ge C) < 1$
  (`indepFun_max_indicator_iff_exists_proportional_revHazardRate`). When independent absolutely
  continuous nonnegative variables $Y$ and $C$ have separated supports (such as $\mathrm{Unif}(2,3)$
  and $\mathrm{Unif}(0,1)$ in either order), $\mathbb{P}(Y \ge C) \in \{0, 1\}$ makes $\delta$
  almost surely constant and hence independent of $Z = \max\{Y, C\}$, whereas proportional reversed
  hazards fails for every $\beta > 0$
  (`erratum_prop41_indepFun_without_proportional_revHazardRate_one`,
  `erratum_prop41_indepFun_without_proportional_revHazardRate_zero`).
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal Topology

namespace Papers.arxiv_2608_05428

/-! ### Reversed hazard rate and proportional reversed hazards -/

section ReversedHazardRate

/-- Reversed hazard rate $r_\mu(t) = f_\mu(t) / F_\mu(t)$ of a Borel measure `μ` on `ℝ`, using
the real Radon--Nikodym derivative `μ.rnDeriv volume` divided by `cdf μ` (totalized to `0` where
`cdf μ t = 0`). -/
@[expose] noncomputable def revHazardRate (μ : Measure ℝ) (t : ℝ) : ℝ :=
  (μ.rnDeriv volume t).toReal / cdf μ t

/-- Definitional expansion of `revHazardRate`. -/
theorem revHazardRate_def (μ : Measure ℝ) (t : ℝ) :
    revHazardRate μ t = (μ.rnDeriv volume t).toReal / cdf μ t := rfl

/-- `revHazardRate` is everywhere nonnegative. -/
theorem revHazardRate_nonneg (μ : Measure ℝ) (t : ℝ) : 0 ≤ revHazardRate μ t :=
  div_nonneg ENNReal.toReal_nonneg (cdf_nonneg μ t)

/-- If `μ = volume.withDensity (ENNReal.ofReal ∘ f)` with `AEMeasurable f` and `0 ≤ᵐ[volume] f`,
then `revHazardRate μ` agrees almost everywhere with `fun t ↦ f t / cdf μ t`. -/
theorem revHazardRate_withDensity_ae_eq {μ : Measure ℝ} {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t)) (hfm : AEMeasurable f)
    (hnn : 0 ≤ᵐ[volume] f) :
    revHazardRate μ =ᵐ[volume] fun t ↦ f t / cdf μ t := by
  have hrn : μ.rnDeriv volume =ᵐ[volume] fun t ↦ ENNReal.ofReal (f t) := by
    rw [hμ]; exact Measure.rnDeriv_withDensity₀ volume hfm.ennreal_ofReal
  filter_upwards [hrn, hnn] with t ht hft
  rw [revHazardRate_def, ht, ENNReal.toReal_ofReal hft]

/-- Proportional reversed hazards relation between Borel measures `μ` and `μ₀` on `ℝ` with
multiplier `β > 0`: $F_\mu(t) = F_{\mu_0}(t)^\beta$ for every $t \in \mathbb{R}$. -/
@[expose] def HasProportionalRevHazards (μ μ₀ : Measure ℝ) (β : ℝ) : Prop :=
  0 < β ∧ ∀ t : ℝ, cdf μ t = cdf μ₀ t ^ β

/-- Definitional expansion of `HasProportionalRevHazards`. -/
theorem hasProportionalRevHazards_def (μ μ₀ : Measure ℝ) (β : ℝ) :
    HasProportionalRevHazards μ μ₀ β = (0 < β ∧ ∀ t : ℝ, cdf μ t = cdf μ₀ t ^ β) := rfl

/-- Characterization of `HasProportionalRevHazards μ μ₀ β`. -/
@[simp, grind =]
theorem hasProportionalRevHazards_iff {μ μ₀ : Measure ℝ} {β : ℝ} :
    HasProportionalRevHazards μ μ₀ β ↔ 0 < β ∧ ∀ t : ℝ, cdf μ t = cdf μ₀ t ^ β :=
  Iff.rfl

/-- The proportionality multiplier in `HasProportionalRevHazards μ μ₀ β` is strictly positive. -/
theorem HasProportionalRevHazards.pos {μ μ₀ : Measure ℝ} {β : ℝ}
    (h : HasProportionalRevHazards μ μ₀ β) : 0 < β := h.1

/-- Pointwise CDF power relation $F_\mu(t) = F_{\mu_0}(t)^\beta$. -/
theorem HasProportionalRevHazards.cdf_eq {μ μ₀ : Measure ℝ} {β : ℝ}
    (h : HasProportionalRevHazards μ μ₀ β) (t : ℝ) :
    cdf μ t = cdf μ₀ t ^ β := h.2 t

/-- Reflexivity of `HasProportionalRevHazards` with unit multiplier `β = 1`. -/
theorem HasProportionalRevHazards.refl (μ : Measure ℝ) : HasProportionalRevHazards μ μ 1 :=
  ⟨one_pos, fun t ↦ (Real.rpow_one (cdf μ t)).symm⟩

/-- Symmetry of `HasProportionalRevHazards` with reciprocal multiplier `β⁻¹`. -/
theorem HasProportionalRevHazards.symm {μ μ₀ : Measure ℝ} {β : ℝ}
    (h : HasProportionalRevHazards μ μ₀ β) : HasProportionalRevHazards μ₀ μ β⁻¹ := by
  refine ⟨inv_pos.mpr h.pos, fun t ↦ ?_⟩
  rw [h.cdf_eq t, ← Real.rpow_mul (cdf_nonneg μ₀ t), mul_inv_cancel₀ h.pos.ne', Real.rpow_one]

/-- Multiplicative transitivity of `HasProportionalRevHazards`. -/
theorem HasProportionalRevHazards.trans {μ₁ μ₀ μ₂ : Measure ℝ} {β₁ β₂ : ℝ}
    (h₁ : HasProportionalRevHazards μ₁ μ₀ β₁) (h₂ : HasProportionalRevHazards μ₂ μ₁ β₂) :
    HasProportionalRevHazards μ₂ μ₀ (β₁ * β₂) := by
  refine ⟨mul_pos h₁.pos h₂.pos, fun t ↦ ?_⟩
  rw [h₂.cdf_eq t, h₁.cdf_eq t, ← Real.rpow_mul (cdf_nonneg μ₀ t)]

private lemma eq_withDensity_rnDeriv_toReal {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hac : μ ≪ volume) :
    μ = volume.withDensity fun t ↦ ENNReal.ofReal (μ.rnDeriv volume t).toReal := by
  conv_lhs => rw [← Measure.withDensity_rnDeriv_eq μ volume hac]
  refine withDensity_congr_ae ?_
  filter_upwards [Measure.rnDeriv_lt_top μ volume] with t ht
  rw [ENNReal.ofReal_toReal ht.ne]

/-- Backward logarithmic-derivative reconstruction of `cdf μ` on `[t, T]` where `0 < cdf μ t`:
`cdf μ t / cdf μ T = Real.exp (-∫ s in t..T, revHazardRate μ s)`. -/
theorem cdf_div_cdf_eq_exp_integral {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hac : μ ≪ volume) {t T : ℝ} (htT : t ≤ T) (ht : 0 < cdf μ t) :
    cdf μ t / cdf μ T = Real.exp (-∫ s in t..T, revHazardRate μ s) := by
  have hwd := eq_withDensity_rnDeriv_toReal hac
  have hfm : AEMeasurable (fun s ↦ (μ.rnDeriv volume s).toReal) :=
    (Measure.measurable_rnDeriv μ volume).ennreal_toReal.aemeasurable
  have hnn : 0 ≤ᵐ[volume] fun s ↦ (μ.rnDeriv volume s).toReal :=
    ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg
  have hac_int := absolutelyContinuousOnInterval_cdf_of_eq_withDensity hwd hfm hnn t T
  have hlog := hac_int.integral_div_eq_log_sub_log
    (fun s hs ↦ (ht.trans_le (monotone_cdf μ ((Set.uIcc_of_le htT).subset hs).1)).ne')
    ((ae_hasDerivAt_cdf_of_eq_withDensity hwd hfm hnn).mono fun _ hs _ ↦ hs)
  have hTpos : 0 < cdf μ T := ht.trans_le (monotone_cdf μ htT)
  change ∫ s in t..T, revHazardRate μ s = Real.log (cdf μ T) - Real.log (cdf μ t) at hlog
  have hexp := congrArg Real.exp (neg_inj.mpr hlog)
  rw [neg_sub, Real.exp_sub, Real.exp_log ht, Real.exp_log hTpos] at hexp
  exact hexp.symm

/-- Forward-value version of `cdf_div_cdf_eq_exp_integral`:
`cdf μ T = cdf μ t * Real.exp (∫ s in t..T, revHazardRate μ s)` whenever `t ≤ T` and `0 < cdf μ t`.
-/
theorem cdf_eq_div_exp_integral_revHazardRate {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hac : μ ≪ volume) {t T : ℝ} (htT : t ≤ T) (ht : 0 < cdf μ t) :
    cdf μ T = cdf μ t * Real.exp (∫ s in t..T, revHazardRate μ s) := by
  have h := cdf_div_cdf_eq_exp_integral hac htT ht
  rw [div_eq_iff (ht.trans_le (monotone_cdf μ htT)).ne'] at h
  calc cdf μ T = (Real.exp (-∫ s in t..T, revHazardRate μ s) * cdf μ T) *
          Real.exp (∫ s in t..T, revHazardRate μ s) := by
        rw [mul_comm (Real.exp (-_)), mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
          mul_one]
    _ = cdf μ t * Real.exp (∫ s in t..T, revHazardRate μ s) := by rw [← h]

private lemma hasProportionalRevHazards_of_ae_on_pos {μC μY : Measure ℝ}
    [IsProbabilityMeasure μC] [IsProbabilityMeasure μY]
    (hacC : μC ≪ volume) (hacY : μY ≪ volume) (h0Y : μY (Set.Iio 0) = 0)
    {β : ℝ} (hβ : 0 < β)
    (hae : ∀ᵐ t ∂volume, 0 < cdf μY t ∧ 0 < cdf μC t →
      revHazardRate μC t = β * revHazardRate μY t) :
    HasProportionalRevHazards μC μY β := by
  have instNC : NullSingletonClass μC := ⟨fun x ↦ hacC (measure_singleton x)⟩
  have instNY : NullSingletonClass μY := ⟨fun x ↦ hacY (measure_singleton x)⟩
  refine ⟨hβ, ?_⟩
  let U : Set ℝ := {t | 0 ≤ t ∧ 0 < cdf μY t ∧ 0 < cdf μC t}
  have hU_ne : U.Nonempty := by
    have hhalf : (1 / 2 : ℝ) < 1 := by norm_num
    obtain ⟨M, hM⟩ := ((eventually_ge_atTop (0 : ℝ)).and
      (((tendsto_cdf_atTop μC).eventually (eventually_gt_nhds hhalf)).and
       ((tendsto_cdf_atTop μY).eventually (eventually_gt_nhds hhalf)))).exists
    exact ⟨M, hM.1, by linarith [hM.2.2], by linarith [hM.2.1]⟩
  have hU_eq : ∀ t ∈ U, cdf μC t = cdf μY t ^ β := fun t htU ↦ by
    have hYt : 0 < cdf μY t := htU.2.1
    have hCt : 0 < cdf μC t := htU.2.2
    have hT_eq : ∀ T ≥ t, cdf μC t / cdf μC T = (cdf μY t / cdf μY T) ^ β := fun T htT ↦ by
      have hint_eq : ∫ s in t..T, revHazardRate μC s = β * ∫ s in t..T, revHazardRate μY s := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr_ae (hae.mono fun s hs hmem ↦ ?_)
        rw [Set.uIoc_of_le htT] at hmem
        exact hs ⟨hYt.trans_le (monotone_cdf μY hmem.1.le),
          hCt.trans_le (monotone_cdf μC hmem.1.le)⟩
      rw [cdf_div_cdf_eq_exp_integral hacC htT hCt, cdf_div_cdf_eq_exp_integral hacY htT hYt,
        hint_eq, ← Real.exp_mul]
      congr 1; ring
    have htend1 : Tendsto (fun T : ℝ ↦ cdf μC t / cdf μC T) atTop (𝓝 (cdf μC t)) := by
      have h : Tendsto (fun T : ℝ ↦ cdf μC t / cdf μC T) atTop (𝓝 (cdf μC t / 1)) :=
        Filter.Tendsto.div tendsto_const_nhds (tendsto_cdf_atTop μC) one_ne_zero
      rwa [div_one] at h
    have htend2 : Tendsto (fun T : ℝ ↦ (cdf μY t / cdf μY T) ^ β) atTop (𝓝 (cdf μY t ^ β)) := by
      have hdiv : Tendsto (fun T : ℝ ↦ cdf μY t / cdf μY T) atTop (𝓝 (cdf μY t)) := by
        have h : Tendsto (fun T : ℝ ↦ cdf μY t / cdf μY T) atTop (𝓝 (cdf μY t / 1)) :=
          Filter.Tendsto.div tendsto_const_nhds (tendsto_cdf_atTop μY) one_ne_zero
        rwa [div_one] at h
      exact (Real.continuousAt_rpow_const (cdf μY t) β (Or.inl hYt.ne')).tendsto.comp hdiv
    exact tendsto_nhds_unique htend1
      (htend2.congr' (eventually_atTop.mpr ⟨t, fun T hT ↦ (hT_eq T hT).symm⟩))
  let a : ℝ := sInf U
  have hU_bdd : BddBelow U := ⟨0, fun _ ht ↦ ht.1⟩
  have ha_nonneg : 0 ≤ a := le_csInf hU_ne fun _ ht ↦ ht.1
  have hcontC : Continuous (cdf μC) := Measure.continuous_cdf_of_noAtoms μC
  have hcontY : Continuous (cdf μY) := Measure.continuous_cdf_of_noAtoms μY
  have ha_eq : cdf μC a = cdf μY a ^ β := by
    choose u hu_mem hu_lt using fun n : ℕ ↦
      exists_lt_of_csInf_lt hU_ne (lt_add_of_pos_right a (by positivity : (0 : ℝ) < 1 / (n + 1)))
    have hu_tend : Tendsto u atTop (𝓝 a) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
        (fun n ↦ csInf_le hU_bdd (hu_mem n)) (fun n ↦ (hu_lt n).le)
      simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hC_lim : Tendsto (fun n ↦ cdf μC (u n)) atTop (𝓝 (cdf μC a)) :=
      hcontC.continuousAt.tendsto.comp hu_tend
    have hY_lim : Tendsto (fun n ↦ cdf μY (u n) ^ β) atTop (𝓝 (cdf μY a ^ β)) :=
      ((continuous_id.rpow_const fun _ ↦ Or.inr hβ.le).comp hcontY).continuousAt.tendsto.comp
        hu_tend
    rw [show (fun n ↦ cdf μC (u n)) = fun n ↦ cdf μY (u n) ^ β from
      funext fun n ↦ hU_eq (u n) (hu_mem n)] at hC_lim
    exact tendsto_nhds_unique hC_lim hY_lim
  have ha_zero : cdf μC a = 0 ∧ cdf μY a = 0 := by
    rcases (cdf_nonneg μY a).eq_or_lt with hY0 | hYpos
    · exact ⟨by rw [ha_eq, ← hY0, Real.zero_rpow hβ.ne'], hY0.symm⟩
    · rcases (cdf_nonneg μC a).eq_or_lt with hC0 | hCpos
      · have h := congrArg (fun x : ℝ ↦ x ^ β⁻¹) (by rw [← ha_eq, ← hC0] : cdf μY a ^ β = 0)
        rw [← Real.rpow_mul (cdf_nonneg μY a), mul_inv_cancel₀ hβ.ne', Real.rpow_one,
          Real.zero_rpow (inv_pos.mpr hβ).ne'] at h
        linarith
      · rcases ha_nonneg.eq_or_lt with ha0 | hapos
        · rw [← ha0, Measure.cdf_eq_zero_of_measure_Iio_eq_zero μY h0Y] at hYpos
          exact absurd hYpos (lt_irrefl 0)
        · obtain ⟨δ, _, hball⟩ := Metric.isOpen_iff.mp
            ((isOpen_Ioi.preimage hcontY).inter (isOpen_Ioi.preimage hcontC)) a ⟨hYpos, hCpos⟩
          let b : ℝ := max 0 (a - δ / 2)
          have hb_lt : b < a := max_lt hapos (by linarith)
          have hb_dist : dist b a < δ := by
            rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hb_lt), neg_sub]
            linarith [le_max_right (0 : ℝ) (a - δ / 2)]
          exact absurd (csInf_le hU_bdd ⟨le_max_left _ _, hball hb_dist⟩) (not_le.mpr hb_lt)
  intro t
  rcases le_or_gt t a with hta | hat
  · have hCt0 : cdf μC t = 0 :=
      le_antisymm ((monotone_cdf μC hta).trans ha_zero.1.le) (cdf_nonneg μC t)
    have hYt0 : cdf μY t = 0 :=
      le_antisymm ((monotone_cdf μY hta).trans ha_zero.2.le) (cdf_nonneg μY t)
    rw [hCt0, hYt0, Real.zero_rpow hβ.ne']
  · obtain ⟨s, hsU, hst⟩ := exists_lt_of_csInf_lt hU_ne hat
    exact hU_eq t ⟨ha_nonneg.trans hat.le, hsU.2.1.trans_le (monotone_cdf μY hst.le),
      hsU.2.2.trans_le (monotone_cdf μC hst.le)⟩

/-- Equivalence between `volume`-a.e. proportional reversed hazards on `[0, ∞)` and global
`HasProportionalRevHazards` for absolutely continuous probability laws carried by `[0, ∞)`. -/
theorem ae_revHazardRate_eq_mul_iff_hasProportionalRevHazards {μC μY : Measure ℝ}
    [IsProbabilityMeasure μC] [IsProbabilityMeasure μY]
    (hacC : μC ≪ volume) (hacY : μY ≪ volume)
    (_h0C : μC (Set.Iio 0) = 0) (h0Y : μY (Set.Iio 0) = 0) {β : ℝ} (hβ : 0 < β) :
    (∀ᵐ t ∂volume, 0 ≤ t → revHazardRate μC t = β * revHazardRate μY t) ↔
      HasProportionalRevHazards μC μY β := by
  constructor
  · intro hae
    refine hasProportionalRevHazards_of_ae_on_pos hacC hacY h0Y hβ ?_
    filter_upwards [hae] with t ht ⟨hYt, _⟩
    refine ht (le_of_not_gt fun htneg ↦ ?_)
    have hYt0 := Measure.cdf_eq_zero_of_lt_of_measure_Iio_eq_zero μY h0Y htneg
    linarith
  · rintro ⟨_, hcdf⟩
    have hnn : ∀ μ : Measure ℝ, 0 ≤ᵐ[volume] fun s ↦ (μ.rnDeriv volume s).toReal :=
      fun _ ↦ ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg
    have hdC := ae_hasDerivAt_cdf_of_eq_withDensity (eq_withDensity_rnDeriv_toReal hacC)
      (Measure.measurable_rnDeriv μC volume).ennreal_toReal.aemeasurable (hnn μC)
    have hdY := ae_hasDerivAt_cdf_of_eq_withDensity (eq_withDensity_rnDeriv_toReal hacY)
      (Measure.measurable_rnDeriv μY volume).ennreal_toReal.aemeasurable (hnn μY)
    filter_upwards [hdC, hdY] with t htC htY _
    rcases (cdf_nonneg μY t).eq_or_lt with hYt0 | hYtpos
    · have hCt0 : cdf μC t = 0 := by rw [hcdf t, ← hYt0, Real.zero_rpow hβ.ne']
      simp [revHazardRate_def, ← hYt0, hCt0]
    · have hrpow : HasDerivAt (fun s ↦ cdf μY s ^ β)
          (β * cdf μY t ^ (β - 1) * (μY.rnDeriv volume t).toReal) t := by
        have h := htY.rpow_const (p := β) (Or.inl hYtpos.ne'); convert h using 1; ring
      have hf_eq := htC.unique (hrpow.congr_of_eventuallyEq (Eventually.of_forall hcdf))
      rw [revHazardRate_def, revHazardRate_def, hf_eq, hcdf t,
        Real.rpow_sub hYtpos, Real.rpow_one]
      have hpow : cdf μY t ^ β ≠ 0 := (Real.rpow_pos_of_pos hYtpos β).ne'
      field_simp [hYtpos.ne', hpow]

private lemma setIntegral_Iic_eq_intervalIntegral_rnDeriv {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hac : μ ≪ volume) (h0 : μ (Set.Iio 0) = 0) {g : ℝ → ℝ} (_hg : Measurable g)
    {z : ℝ} (hz : 0 ≤ z) :
    ∫ y in Set.Iic z, g y ∂μ = ∫ y in (0 : ℝ)..z, g y * (μ.rnDeriv volume y).toReal := by
  have instN : NullSingletonClass μ := ⟨fun x ↦ hac (measure_singleton x)⟩
  have hIic0 : μ (Set.Iic 0) = 0 := (measure_congr Iio_ae_eq_Iic).symm.trans h0
  have hs : Set.Iic z =ᵐ[μ] Set.Ioc 0 z := by
    rw [Filter.eventuallyEqSet_iff, ae_iff]
    refine measure_mono_null (fun y hy ↦ ?_) hIic0
    by_cases hyz : y ≤ z
    · by_cases hy0 : 0 < y
      · exact absurd (iff_of_true hyz ⟨hy0, hyz⟩) hy
      · exact not_lt.mp hy0
    · exact absurd (iff_of_false hyz fun h ↦ hyz h.2) hy
  rw [setIntegral_congr_set hs, intervalIntegral.integral_of_le hz]
  have hfm : AEMeasurable (fun s ↦ (μ.rnDeriv volume s).toReal) :=
    (Measure.measurable_rnDeriv μ volume).ennreal_toReal.aemeasurable
  have hres : μ.restrict (Set.Ioc 0 z) =
      volume.withDensity fun t ↦ ENNReal.ofReal
        ((Set.Ioc (0 : ℝ) z).indicator (fun s ↦ (μ.rnDeriv volume s).toReal) t) := by
    conv_lhs => rw [eq_withDensity_rnDeriv_toReal hac]
    rw [restrict_withDensity measurableSet_Ioc, ← withDensity_indicator measurableSet_Ioc]
    refine withDensity_congr_ae (ae_of_all _ fun t ↦ ?_)
    by_cases ht : t ∈ Set.Ioc 0 z <;> simp [ht]
  rw [hres, integral_withDensity_ofReal (hfm.indicator measurableSet_Ioc)
      (ae_of_all _ fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg) _),
    ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  by_cases ht : t ∈ Set.Ioc 0 z <;> simp [ht, smul_eq_mul, mul_comm]

/-- Fundamental theorem of calculus evaluation of
$\int_{(-\infty, z]} F_\mu(y)^\beta\,\mathrm{d}\mu(y) = F_\mu(z)^{1 + \beta} / (1 + \beta)$
for an absolutely continuous probability measure $\mu$ carried by $[0, \infty)$ and $\beta > 0$.
-/
theorem setIntegral_Iic_cdf_rpow_eq_div {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hac : μ ≪ volume) (h0 : μ (Set.Iio 0) = 0) {β : ℝ} (hβ : 0 < β) {z : ℝ} (hz : 0 ≤ z) :
    ∫ y in Set.Iic z, cdf μ y ^ β ∂μ = cdf μ z ^ (1 + β) / (1 + β) := by
  have instN : NullSingletonClass μ := ⟨fun x ↦ hac (measure_singleton x)⟩
  have hcdf0 : cdf μ 0 = 0 := Measure.cdf_eq_zero_of_measure_Iio_eq_zero μ h0
  have hwd := eq_withDensity_rnDeriv_toReal hac
  have hfm : AEMeasurable (fun s ↦ (μ.rnDeriv volume s).toReal) :=
    (Measure.measurable_rnDeriv μ volume).ennreal_toReal.aemeasurable
  have hnn : 0 ≤ᵐ[volume] fun s ↦ (μ.rnDeriv volume s).toReal :=
    ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg
  rw [setIntegral_Iic_eq_intervalIntegral_rnDeriv hac h0
    ((monotone_cdf μ).measurable.pow_const β) hz]
  let φ : ℝ → ℝ := fun u ↦ u ^ (1 + β) / (1 + β)
  have h1β : (1 : ℝ) ≤ 1 + β := by linarith
  have hφ : ContDiff ℝ 1 φ :=
    (Real.contDiff_rpow_const_of_le (n := 1) (by simpa using h1β)).div_const (1 + β)
  have hac_cdf := absolutelyContinuousOnInterval_cdf_of_eq_withDensity hwd hfm hnn 0 z
  have hftc := hac_cdf.integral_fderiv_apply_eq_sub
    ((ae_hasDerivAt_cdf_of_eq_withDensity hwd hfm hnn).mono fun _ ht _ ↦ ht) hφ
  have hfderiv : ∀ u : ℝ, 0 ≤ u → fderiv ℝ φ u 1 = u ^ β := fun u _ ↦ by
    have hd : HasDerivAt φ (u ^ β) u := by
      have hdiv := (Real.hasDerivAt_rpow_const (x := u) (Or.inr h1β)).div_const (1 + β)
      rw [show (1 + β) - 1 = β from by ring] at hdiv
      convert hdiv using 1
      have hne : 1 + β ≠ 0 := by linarith
      field_simp [hne]
    exact hd.hasFDerivAt.fderiv ▸ by simp
  have hcongr : ∫ t in (0 : ℝ)..z, fderiv ℝ φ (cdf μ t) ((μ.rnDeriv volume t).toReal) =
      ∫ t in (0 : ℝ)..z, cdf μ t ^ β * (μ.rnDeriv volume t).toReal := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t _ ↦ ?_)
    have hlin : fderiv ℝ φ (cdf μ t) ((μ.rnDeriv volume t).toReal) =
        (μ.rnDeriv volume t).toReal * fderiv ℝ φ (cdf μ t) 1 := by
      rw [← smul_eq_mul, ← (fderiv ℝ φ (cdf μ t)).map_smul, smul_eq_mul, mul_one]
    rw [hlin, hfderiv (cdf μ t) (cdf_nonneg μ t), mul_comm]
  rw [hcongr] at hftc
  rw [hftc]
  simp only [φ, hcdf0, Real.zero_rpow (by linarith : 1 + β ≠ 0), zero_div, sub_zero]

/-- Full-line integral of `cdf μ y ^ β` against `μ`: `∫ y, cdf μ y ^ β ∂μ = (1 + β)⁻¹` for any
absolutely continuous probability measure `μ` carried by `[0, ∞)` and `β > 0`. -/
theorem integral_cdf_rpow_eq_inv {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hac : μ ≪ volume) (h0 : μ (Set.Iio 0) = 0) {β : ℝ} (hβ : 0 < β) :
    ∫ y, cdf μ y ^ β ∂μ = (1 + β)⁻¹ := by
  have hint : Integrable (fun y ↦ cdf μ y ^ β) μ := by
    refine (integrable_const (1 : ℝ)).mono'
      ((monotone_cdf μ).measurable.pow_const β).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (cdf_nonneg μ y) β)]
    exact Real.rpow_le_one (cdf_nonneg μ y) (cdf_le_one μ y) hβ.le
  have hunion : (⋃ n : ℕ, Set.Iic (n : ℝ)) = Set.univ := by
    ext y; simp only [Set.mem_iUnion, Set.mem_Iic, Set.mem_univ, iff_true]; exact exists_nat_ge y
  have hlim_set : Tendsto (fun n : ℕ ↦ ∫ y in Set.Iic (n : ℝ), cdf μ y ^ β ∂μ) atTop
      (𝓝 (∫ y, cdf μ y ^ β ∂μ)) := by
    have hint_u : IntegrableOn (fun y ↦ cdf μ y ^ β) (⋃ n : ℕ, Set.Iic (n : ℝ)) μ := by
      rwa [hunion, integrableOn_univ]
    have h := tendsto_setIntegral_of_monotone (fun _ ↦ measurableSet_Iic)
      (fun _ _ hmn ↦ Set.Iic_subset_Iic.mpr (Nat.cast_le.mpr hmn)) hint_u
    rwa [hunion, setIntegral_univ] at h
  have hlim_val : Tendsto (fun n : ℕ ↦ cdf μ (n : ℝ) ^ (1 + β) / (1 + β)) atTop
      (𝓝 ((1 + β)⁻¹)) := by
    have hrpow : Tendsto (fun n : ℕ ↦ cdf μ (n : ℝ) ^ (1 + β)) atTop (𝓝 ((1 : ℝ) ^ (1 + β))) :=
      (Real.continuousAt_rpow_const 1 (1 + β) (Or.inl one_ne_zero)).tendsto.comp
        ((tendsto_cdf_atTop μ).comp tendsto_natCast_atTop_atTop)
    rw [Real.one_rpow] at hrpow
    simpa [one_div] using hrpow.div_const (1 + β)
  rw [show (fun n : ℕ ↦ ∫ y in Set.Iic (n : ℝ), cdf μ y ^ β ∂μ) =
    fun n : ℕ ↦ cdf μ (n : ℝ) ^ (1 + β) / (1 + β) from
    funext fun n ↦ setIntegral_Iic_cdf_rpow_eq_div hac h0 hβ (Nat.cast_nonneg n)] at hlim_set
  exact tendsto_nhds_unique hlim_set hlim_val

private lemma leftCensoredWeight_eq_cdf_rpow_of_hasProportionalRevHazards {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) {Y : Ω → ℝ} {C : Fin n → Ω → ℝ} {β : Fin n → ℝ}
    (hprh : ∀ j : Fin n, HasProportionalRevHazards (P.map (C j)) (P.map Y) (β j)) (y : ℝ) :
    leftCensoredWeight P C y = cdf (P.map Y) y ^ (∑ j : Fin n, β j) := by
  rw [leftCensoredWeight_eq_prod_cdf, show (∏ j : Fin n, cdf (P.map (C j)) y) =
    ∏ j : Fin n, cdf (P.map Y) y ^ β j from Finset.prod_congr rfl fun j _ ↦ (hprh j).cdf_eq y]
  rcases (cdf_nonneg (P.map Y) y).eq_or_lt with hy0 | hypos
  · by_cases hn0 : n = 0
    · subst hn0; simp
    · let j0 : Fin n := ⟨0, Nat.pos_of_ne_zero hn0⟩
      have hsum_pos : 0 < ∑ j : Fin n, β j :=
        Finset.sum_pos (fun j _ ↦ (hprh j).pos) ⟨j0, Finset.mem_univ j0⟩
      rw [← hy0, Real.zero_rpow hsum_pos.ne']
      exact Finset.prod_eq_zero (Finset.mem_univ j0) (Real.zero_rpow (hprh j0).pos.ne')
  · exact (Real.rpow_sum_of_pos hypos β Finset.univ).symm

/-- Closed-form uncensored probability
`P.real {ω | leftCensoredIndicator Y C ω = 1} = (1 + ∑ j, β j)⁻¹` under proportional reversed
hazards `HasProportionalRevHazards (P.map (C j)) (P.map Y) (β j)`. -/
theorem measureReal_leftCensoredIndicator_of_hasProportionalRevHazards {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ} {C : Fin n → Ω → ℝ} {β : Fin n → ℝ}
    (hmeasY : Measurable Y) (hmeasC : ∀ j, Measurable (C j))
    (hindep : iIndepFun (Fin.cons (α := fun _ ↦ Ω → ℝ) Y C) P)
    [HasPDF Y P] (hnnY : ∀ᵐ ω ∂P, 0 ≤ Y ω)
    (hprh : ∀ j : Fin n, HasProportionalRevHazards (P.map (C j)) (P.map Y) (β j)) :
    P.real {ω | leftCensoredIndicator Y C ω = 1} = (1 + ∑ j : Fin n, β j)⁻¹ := by
  have h0Y : (P.map Y) (Set.Iio 0) = 0 := by
    rw [Measure.map_apply hmeasY measurableSet_Iio]
    exact measure_eq_zero_iff_ae_notMem.mpr (hnnY.mono fun _ h hlt ↦ not_lt_of_ge h hlt)
  rw [← integral_leftCensoredWeight_eq_measureReal hmeasY hmeasC hindep]
  simp_rw [leftCensoredWeight_eq_cdf_rpow_of_hasProportionalRevHazards P hprh]
  rw [← integral_map hmeasY.aemeasurable
    ((monotone_cdf (P.map Y)).measurable.pow_const _).aestronglyMeasurable]
  by_cases hn0 : n = 0
  · subst hn0; simp
  · exact integral_cdf_rpow_eq_inv HasPDF.absolutelyContinuous h0Y
      (Finset.sum_pos (fun j _ ↦ (hprh j).pos) ⟨⟨0, Nat.pos_of_ne_zero hn0⟩, Finset.mem_univ _⟩)

/-- **Theorem 3 (Proportional Reversed Hazards)**: if `Y, C_1, \ldots, C_n` are independent
nonnegative random variables with `HasPDF Y P` and
`HasProportionalRevHazards (P.map (C j)) (P.map Y) (β j)` (`β j > 0`), then
`leftCensoredTime Y C` and `leftCensoredIndicator Y C` are independent. -/
theorem indepFun_leftCensored_of_hasProportionalRevHazards {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ} {C : Fin n → Ω → ℝ} {β : Fin n → ℝ}
    (hmeasY : Measurable Y) (hmeasC : ∀ j, Measurable (C j))
    (hindep : iIndepFun (Fin.cons (α := fun _ ↦ Ω → ℝ) Y C) P)
    [HasPDF Y P] (hnnY : ∀ᵐ ω ∂P, 0 ≤ Y ω) (hnnC : ∀ j, ∀ᵐ ω ∂P, 0 ≤ C j ω)
    (hprh : ∀ j : Fin n, HasProportionalRevHazards (P.map (C j)) (P.map Y) (β j)) :
    IndepFun (leftCensoredTime Y C) (leftCensoredIndicator Y C) P := by
  have h0Y : (P.map Y) (Set.Iio 0) = 0 := by
    rw [Measure.map_apply hmeasY measurableSet_Iio]
    exact measure_eq_zero_iff_ae_notMem.mpr (hnnY.mono fun _ h hlt ↦ not_lt_of_ge h hlt)
  have hsum_nn : 0 ≤ ∑ j : Fin n, β j := Finset.sum_nonneg fun j _ ↦ (hprh j).pos.le
  have hδ_val := measureReal_leftCensoredIndicator_of_hasProportionalRevHazards hmeasY hmeasC
    hindep hnnY hprh
  have hpos_int : 0 < ∫ ω, leftCensoredWeight P C (Y ω) ∂P := by
    rw [integral_leftCensoredWeight_eq_measureReal hmeasY hmeasC hindep, hδ_val]
    exact inv_pos.mpr (by linarith)
  rw [← cdf_leftReweightedMeasure_eq_iff_indepFun hmeasY hmeasC hindep hnnY hnnC hpos_int]
  intro z hz
  rw [cdf_leftReweightedMeasure_eq_div hmeasY hpos_int z,
    integral_leftCensoredWeight_eq_measureReal hmeasY hmeasC hindep, hδ_val]
  have hw := leftCensoredWeight_eq_cdf_rpow_of_hasProportionalRevHazards P hprh
  have hnum : ∫ ω, leftCensoredWeight P C (Y ω) * (Set.Iic z).indicator 1 (Y ω) ∂P =
      cdf (P.map Y) z ^ (1 + ∑ j : Fin n, β j) / (1 + ∑ j : Fin n, β j) := by
    have hmeas_f : Measurable fun y : ℝ ↦
        cdf (P.map Y) y ^ (∑ j : Fin n, β j) * (Set.Iic z).indicator 1 y :=
      ((monotone_cdf (P.map Y)).measurable.pow_const _).mul
        (measurable_const.indicator measurableSet_Iic)
    have heq_f : (fun ω ↦ leftCensoredWeight P C (Y ω) * (Set.Iic z).indicator 1 (Y ω)) =
        fun ω ↦ cdf (P.map Y) (Y ω) ^ (∑ j : Fin n, β j) * (Set.Iic z).indicator 1 (Y ω) := by
      ext ω; rw [hw (Y ω)]
    rw [heq_f, ← integral_map hmeasY.aemeasurable hmeas_f.aestronglyMeasurable,
      show ∫ y, cdf (P.map Y) y ^ (∑ j : Fin n, β j) * (Set.Iic z).indicator 1 y ∂(P.map Y) =
        ∫ y in Set.Iic z, cdf (P.map Y) y ^ (∑ j : Fin n, β j) ∂(P.map Y) from by
        rw [← integral_indicator measurableSet_Iic]
        exact integral_congr_ae (ae_of_all _ fun y ↦ by by_cases hy : y ∈ Set.Iic z <;> simp [hy])]
    by_cases hn0 : n = 0
    · subst hn0
      simp only [Finset.univ_eq_empty, Finset.sum_empty, Real.rpow_zero, setIntegral_const,
        smul_eq_mul, mul_one, add_zero, div_one, Real.rpow_one]
      rw [← cdf_eq_real]
    · exact setIntegral_Iic_cdf_rpow_eq_div HasPDF.absolutelyContinuous h0Y
        (Finset.sum_pos (fun j _ ↦ (hprh j).pos) ⟨⟨0, Nat.pos_of_ne_zero hn0⟩, Finset.mem_univ _⟩)
        hz
  rw [hnum, div_inv_eq_mul, div_mul_cancel₀ _ (by linarith : (1 + ∑ j : Fin n, β j) ≠ 0),
    show ∏ j : Fin n, cdf (P.map (C j)) z = cdf (P.map Y) z ^ (∑ j : Fin n, β j) from by
      rw [← hw z, leftCensoredWeight_eq_prod_cdf]]
  rcases (cdf_nonneg (P.map Y) z).eq_or_lt with hz0 | hzpos
  · rw [← hz0, zero_mul, Real.zero_rpow (by linarith)]
  · rw [Real.rpow_add hzpos, Real.rpow_one]

/-- **Theorem 3 (a.e. reversed-hazard version)**: independence of `leftCensoredTime Y C` and
`leftCensoredIndicator Y C` under
`∀ j, ∀ᵐ t ∂volume, 0 ≤ t → revHazardRate (P.map (C j)) t = β j * revHazardRate (P.map Y) t`. -/
theorem indepFun_leftCensored_of_proportional_revHazardRate {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ} {C : Fin n → Ω → ℝ} {β : Fin n → ℝ}
    (hmeasY : Measurable Y) (hmeasC : ∀ j, Measurable (C j))
    (hindep : iIndepFun (Fin.cons (α := fun _ ↦ Ω → ℝ) Y C) P)
    [HasPDF Y P] [∀ j, HasPDF (C j) P]
    (hnnY : ∀ᵐ ω ∂P, 0 ≤ Y ω) (hnnC : ∀ j, ∀ᵐ ω ∂P, 0 ≤ C j ω)
    (hβ : ∀ j, 0 < β j)
    (hrev : ∀ j : Fin n, ∀ᵐ t ∂volume,
      0 ≤ t → revHazardRate (P.map (C j)) t = β j * revHazardRate (P.map Y) t) :
    IndepFun (leftCensoredTime Y C) (leftCensoredIndicator Y C) P := by
  have h0Y : (P.map Y) (Set.Iio 0) = 0 := by
    rw [Measure.map_apply hmeasY measurableSet_Iio]
    exact measure_eq_zero_iff_ae_notMem.mpr (hnnY.mono fun _ h hlt ↦ not_lt_of_ge h hlt)
  refine indepFun_leftCensored_of_hasProportionalRevHazards (β := β) hmeasY hmeasC hindep hnnY
    hnnC fun j ↦ ?_
  have h0C : (P.map (C j)) (Set.Iio 0) = 0 := by
    rw [Measure.map_apply (hmeasC j) measurableSet_Iio]
    exact measure_eq_zero_iff_ae_notMem.mpr ((hnnC j).mono fun _ h hlt ↦ not_lt_of_ge h hlt)
  exact (ae_revHazardRate_eq_mul_iff_hasProportionalRevHazards
    HasPDF.absolutelyContinuous HasPDF.absolutelyContinuous h0C h0Y (hβ j)).mp (hrev j)

/-- Pointwise variant of `indepFun_leftCensored_of_proportional_revHazardRate`. -/
theorem indepFun_leftCensored_of_forall_revHazardRate_eq {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ} {C : Fin n → Ω → ℝ} {β : Fin n → ℝ}
    (hmeasY : Measurable Y) (hmeasC : ∀ j, Measurable (C j))
    (hindep : iIndepFun (Fin.cons (α := fun _ ↦ Ω → ℝ) Y C) P)
    [HasPDF Y P] [∀ j, HasPDF (C j) P]
    (hnnY : ∀ᵐ ω ∂P, 0 ≤ Y ω) (hnnC : ∀ j, ∀ᵐ ω ∂P, 0 ≤ C j ω)
    (hβ : ∀ j, 0 < β j)
    (hrev : ∀ j : Fin n, ∀ t ≥ 0, revHazardRate (P.map (C j)) t = β j * revHazardRate (P.map Y) t) :
    IndepFun (leftCensoredTime Y C) (leftCensoredIndicator Y C) P :=
  indepFun_leftCensored_of_proportional_revHazardRate hmeasY hmeasC hindep hnnY hnnC hβ
    fun j ↦ Eventually.of_forall (hrev j)

end ReversedHazardRate

/-! ### Bivariate proportional reversed hazards characterization and support-separation witnesses -/

section BivariateCharacterization

/-- **Proposition 4.1 (Repaired, a.e. reversed-hazard form)**: for independent absolutely continuous
nonnegative random variables `Y` and `C` satisfying non-degenerate censoring
`0 < P.real {ω | C ω ≤ Y ω}` and `P.real {ω | C ω ≤ Y ω} < 1`, `max (Y ω) (C ω)` is independent
of `Set.indicator {ω | C ω ≤ Y ω} 1` if and only if there exists `β > 0` such that
`revHazardRate (P.map C) t = β * revHazardRate (P.map Y) t` for Lebesgue-almost every `t ≥ 0`. -/
theorem indepFun_max_indicator_iff_exists_proportional_revHazardRate {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Y C : Ω → ℝ}
    (hmeasY : Measurable Y) (hmeasC : Measurable C) [HasPDF Y P] [HasPDF C P]
    (hindep : IndepFun Y C P) (hnnY : ∀ᵐ ω ∂P, 0 ≤ Y ω) (hnnC : ∀ᵐ ω ∂P, 0 ≤ C ω)
    (hpos : 0 < P.real {ω | C ω ≤ Y ω}) (hlt : P.real {ω | C ω ≤ Y ω} < 1) :
    IndepFun (fun ω ↦ max (Y ω) (C ω)) (Set.indicator {ω | C ω ≤ Y ω} (1 : Ω → ℝ)) P ↔
      ∃ β > 0, ∀ᵐ t ∂volume, 0 ≤ t →
        revHazardRate (P.map C) t = β * revHazardRate (P.map Y) t := by
  let C1 : Fin 1 → Ω → ℝ := fun _ ↦ C
  have hind1 := iIndepFun_cons_singleton_iff.mpr hindep
  rw [show (fun ω ↦ max (Y ω) (C ω)) = leftCensoredTime Y C1 from
      funext fun ω ↦ (leftCensoredTime_one Y C1 ω).symm,
    show Set.indicator {ω | C ω ≤ Y ω} (1 : Ω → ℝ) = leftCensoredIndicator Y C1 from
      funext fun ω ↦ (leftCensoredIndicator_one Y C1 ω).symm]
  have hacY : P.map Y ≪ volume := HasPDF.absolutelyContinuous
  have hacC : P.map C ≪ volume := HasPDF.absolutelyContinuous
  have h0Y : (P.map Y) (Set.Iio 0) = 0 := by
    rw [Measure.map_apply hmeasY measurableSet_Iio]
    exact measure_eq_zero_iff_ae_notMem.mpr (hnnY.mono fun _ h hlt' ↦ not_lt_of_ge h hlt')
  have h0C : (P.map C) (Set.Iio 0) = 0 := by
    rw [Measure.map_apply hmeasC measurableSet_Iio]
    exact measure_eq_zero_iff_ae_notMem.mpr (hnnC.mono fun _ h hlt' ↦ not_lt_of_ge h hlt')
  constructor
  · intro hInd
    let p : ℝ := P.real {ω | C ω ≤ Y ω}
    let β : ℝ := (1 - p) / p
    have hβ_pos : 0 < β := div_pos (sub_pos.mpr hlt) hpos
    refine ⟨β, hβ_pos, ?_⟩
    have hpre_δ : {ω | C ω ≤ Y ω} = leftCensoredIndicator Y C1 ⁻¹' {(1 : ℝ)} := by
      ext ω; rw [Set.mem_preimage, Set.mem_singleton_iff, leftCensoredIndicator_eq_one_iff,
        Fin.forall_fin_one]; rfl
    have h_ind_eq : ∀ z : ℝ, P.real {ω | leftCensoredTime Y C1 ω ≤ z ∧ C ω ≤ Y ω} =
        cdf (P.map Y) z * cdf (P.map C) z * p := fun z ↦ by
      have hinter_eq : {ω | leftCensoredTime Y C1 ω ≤ z ∧ C ω ≤ Y ω} =
          leftCensoredTime Y C1 ⁻¹' Set.Iic z ∩ leftCensoredIndicator Y C1 ⁻¹' {(1 : ℝ)} := by
        ext ω; rw [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_preimage,
          Set.mem_singleton_iff, leftCensoredIndicator_eq_one_iff, Fin.forall_fin_one]; rfl
      rw [hinter_eq, measureReal_def,
        hInd.measure_inter_preimage_eq_mul _ _ measurableSet_Iic (measurableSet_singleton 1),
        ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, ← hpre_δ,
        ← map_measureReal_apply (measurable_leftCensoredTime hmeasY fun _ ↦ hmeasC)
          measurableSet_Iic,
        ← cdf_eq_real, cdf_map_leftCensoredTime hmeasY (fun _ ↦ hmeasC) hind1 z, Fin.prod_univ_one]
    have h_lhs_integral : ∀ z ≥ 0, P.real {ω | leftCensoredTime Y C1 ω ≤ z ∧ C ω ≤ Y ω} =
        ∫ t in (0 : ℝ)..z, cdf (P.map C) t * ((P.map Y).rnDeriv volume t).toReal := fun z hz ↦ by
      have hsub_eq : {ω | leftCensoredTime Y C1 ω ≤ z ∧ C ω ≤ Y ω} =
          {ω | Y ω ∈ Set.Iic z ∧ leftCensoredIndicator Y C1 ω = 1} := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_Iic, leftCensoredTime_one, max_le_iff,
          leftCensoredIndicator_eq_one_iff, Fin.forall_fin_one, C1]
        exact ⟨fun ⟨⟨hYz, _⟩, hCY⟩ ↦ ⟨hYz, hCY⟩, fun ⟨hYz, hCY⟩ ↦ ⟨⟨hYz, hCY.trans hYz⟩, hCY⟩⟩
      have hint_eq : ∫ ω, leftCensoredWeight P C1 (Y ω) * (Set.Iic z).indicator 1 (Y ω) ∂P =
          ∫ ω, (Set.Iic z).indicator (1 : ℝ → ℝ) (Y ω) * cdf (P.map C) (Y ω) ∂P :=
        integral_congr_ae (ae_of_all _ fun ω ↦ by
          dsimp only; rw [leftCensoredWeight_one, survivalFun_def, sub_sub_cancel, mul_comm])
      have hmeas_prod : Measurable fun y : ℝ ↦
          (Set.Iic z).indicator (1 : ℝ → ℝ) y * cdf (P.map C) y :=
        (measurable_const.indicator measurableSet_Iic).mul (monotone_cdf (P.map C)).measurable
      rw [hsub_eq, ← integral_leftCensoredWeight_mul_indicator hmeasY (fun _ ↦ hmeasC) hind1
          measurableSet_Iic, hint_eq,
        ← integral_map hmeasY.aemeasurable hmeas_prod.aestronglyMeasurable,
        show ∫ y, (Set.Iic z).indicator (1 : ℝ → ℝ) y * cdf (P.map C) y ∂(P.map Y) =
          ∫ y in Set.Iic z, cdf (P.map C) y ∂(P.map Y) from by
          rw [← integral_indicator measurableSet_Iic]
          exact integral_congr_ae (ae_of_all _ fun y ↦ by
            by_cases hy : y ∈ Set.Iic z <;> simp [hy]),
        setIntegral_Iic_eq_intervalIntegral_rnDeriv hacY h0Y (monotone_cdf (P.map C)).measurable hz]
    have hwdY := eq_withDensity_rnDeriv_toReal hacY
    have hwdC := eq_withDensity_rnDeriv_toReal hacC
    have hfmY : AEMeasurable (fun s ↦ ((P.map Y).rnDeriv volume s).toReal) :=
      (Measure.measurable_rnDeriv (P.map Y) volume).ennreal_toReal.aemeasurable
    have hfmC : AEMeasurable (fun s ↦ ((P.map C).rnDeriv volume s).toReal) :=
      (Measure.measurable_rnDeriv (P.map C) volume).ennreal_toReal.aemeasurable
    have hnn_rn : ∀ μ : Measure ℝ, 0 ≤ᵐ[volume] fun s ↦ (μ.rnDeriv volume s).toReal :=
      fun _ ↦ ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg
    have hI_loc : LocallyIntegrable
        (fun t ↦ cdf (P.map C) t * ((P.map Y).rnDeriv volume t).toReal) volume := by
      have hint : Integrable
          (fun t ↦ cdf (P.map C) t * ((P.map Y).rnDeriv volume t).toReal) volume := by
        refine (integrable_of_eq_withDensity hwdY hfmY (hnn_rn (P.map Y))).mono'
          ((monotone_cdf (P.map C)).measurable.aestronglyMeasurable.mul hfmY.aestronglyMeasurable)
          (ae_of_all _ fun t ↦ ?_)
        rw [norm_mul, Real.norm_of_nonneg (cdf_nonneg _ _),
          Real.norm_of_nonneg ENNReal.toReal_nonneg]
        exact mul_le_of_le_one_left ENNReal.toReal_nonneg (cdf_le_one _ _)
      exact hint.locallyIntegrable
    have instNY : NullSingletonClass (P.map Y) := ⟨fun x ↦ hacY (measure_singleton x)⟩
    have instNC : NullSingletonClass (P.map C) := ⟨fun x ↦ hacC (measure_singleton x)⟩
    have h_ae_pos_rel : ∀ᵐ z ∂volume, (0 < cdf (P.map Y) z ∧ 0 < cdf (P.map C) z) →
        revHazardRate (P.map C) z = β * revHazardRate (P.map Y) z := by
      filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hI_loc,
        ae_hasDerivAt_cdf_of_eq_withDensity hwdY hfmY (hnn_rn (P.map Y)),
        ae_hasDerivAt_cdf_of_eq_withDensity hwdC hfmC (hnn_rn (P.map C))]
        with z hz_lhs hzY hzC ⟨hYzpos, hCzpos⟩
      have hz0 : 0 ≤ z := le_of_not_gt fun hzneg ↦ by
        have hYz0 := Measure.cdf_eq_zero_of_lt_of_measure_Iio_eq_zero (P.map Y) h0Y hzneg
        linarith
      have hderiv_R := (hzY.mul hzC).const_mul p
      have hderiv_L' : HasDerivAt (fun x ↦ p * (cdf (P.map Y) x * cdf (P.map C) x))
          (cdf (P.map C) z * ((P.map Y).rnDeriv volume z).toReal) z := by
        rcases hz0.eq_or_lt with rfl | hzpos
        · have hY0 := Measure.cdf_eq_zero_of_measure_Iio_eq_zero (P.map Y) h0Y
          have hC0 := Measure.cdf_eq_zero_of_measure_Iio_eq_zero (P.map C) h0C
          rw [hC0, zero_mul]
          rwa [show p * (((P.map Y).rnDeriv volume 0).toReal * cdf (P.map C) 0 +
            cdf (P.map Y) 0 * ((P.map C).rnDeriv volume 0).toReal) = 0 from by
            simp [hY0, hC0]] at hderiv_R
        · refine (hz_lhs 0).congr_of_eventuallyEq ?_
          filter_upwards [Ioi_mem_nhds hzpos] with x hx
          rw [← h_lhs_integral x (Set.mem_Ioi.mp hx).le, h_ind_eq x]; ring
      have hdiff := hderiv_L'.unique hderiv_R
      rw [revHazardRate_def, revHazardRate_def]
      have hY_ne : cdf (P.map Y) z ≠ 0 := hYzpos.ne'
      have hC_ne : cdf (P.map C) z ≠ 0 := hCzpos.ne'
      have hp_ne : p ≠ 0 := hpos.ne'
      dsimp only [β]
      field_simp [hY_ne, hC_ne, hp_ne]
      linarith
    exact (ae_revHazardRate_eq_mul_iff_hasProportionalRevHazards hacC hacY h0C h0Y hβ_pos).mpr
      (hasProportionalRevHazards_of_ae_on_pos hacC hacY h0Y hβ_pos h_ae_pos_rel)
  · rintro ⟨β, hβ, hrev⟩
    exact indepFun_leftCensored_of_proportional_revHazardRate hmeasY (fun _ ↦ hmeasC) hind1
      hnnY (fun _ ↦ hnnC) (fun _ ↦ hβ) (fun _ ↦ hrev)

/-- **Proposition 4.1 (`HasProportionalRevHazards` form)**: under non-degenerate censoring
`0 < P.real {ω | C ω ≤ Y ω} < 1`, `max (Y ω) (C ω)` is independent of
`Set.indicator {ω | C ω ≤ Y ω} 1` if and only if
`∃ β > 0, HasProportionalRevHazards (P.map C) (P.map Y) β`. -/
theorem indepFun_max_indicator_iff_exists_hasProportionalRevHazards {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Y C : Ω → ℝ}
    (hmeasY : Measurable Y) (hmeasC : Measurable C) [HasPDF Y P] [HasPDF C P]
    (hindep : IndepFun Y C P) (hnnY : ∀ᵐ ω ∂P, 0 ≤ Y ω) (hnnC : ∀ᵐ ω ∂P, 0 ≤ C ω)
    (hpos : 0 < P.real {ω | C ω ≤ Y ω}) (hlt : P.real {ω | C ω ≤ Y ω} < 1) :
    IndepFun (fun ω ↦ max (Y ω) (C ω)) (Set.indicator {ω | C ω ≤ Y ω} (1 : Ω → ℝ)) P ↔
      ∃ β > 0, HasProportionalRevHazards (P.map C) (P.map Y) β := by
  rw [indepFun_max_indicator_iff_exists_proportional_revHazardRate hmeasY hmeasC hindep hnnY
    hnnC hpos hlt]
  have h0Y : (P.map Y) (Set.Iio 0) = 0 := by
    rw [Measure.map_apply hmeasY measurableSet_Iio]
    exact measure_eq_zero_iff_ae_notMem.mpr (hnnY.mono fun _ h hlt' ↦ not_lt_of_ge h hlt')
  have h0C : (P.map C) (Set.Iio 0) = 0 := by
    rw [Measure.map_apply hmeasC measurableSet_Iio]
    exact measure_eq_zero_iff_ae_notMem.mpr (hnnC.mono fun _ h hlt' ↦ not_lt_of_ge h hlt')
  exact exists_congr fun β ↦ and_congr_right fun hβ ↦
    ae_revHazardRate_eq_mul_iff_hasProportionalRevHazards
      HasPDF.absolutelyContinuous HasPDF.absolutelyContinuous h0C h0Y hβ

/-- Unconditional trichotomy for Proposition 4.1 without non-degenerate censoring hypotheses:
`max (Y ω) (C ω)` is independent of `Set.indicator {ω | C ω ≤ Y ω} 1` if and only if either
`P.real {ω | C ω ≤ Y ω} = 0`, or `P.real {ω | C ω ≤ Y ω} = 1`, or there exists `β > 0` with
`revHazardRate (P.map C) t = β * revHazardRate (P.map Y) t` for Lebesgue-almost every `t ≥ 0`. -/
theorem indepFun_max_indicator_iff_degenerate_or_proportional_revHazardRate {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Y C : Ω → ℝ}
    (hmeasY : Measurable Y) (hmeasC : Measurable C) [HasPDF Y P] [HasPDF C P]
    (hindep : IndepFun Y C P) (hnnY : ∀ᵐ ω ∂P, 0 ≤ Y ω) (hnnC : ∀ᵐ ω ∂P, 0 ≤ C ω) :
    IndepFun (fun ω ↦ max (Y ω) (C ω)) (Set.indicator {ω | C ω ≤ Y ω} (1 : Ω → ℝ)) P ↔
      P.real {ω | C ω ≤ Y ω} = 0 ∨ P.real {ω | C ω ≤ Y ω} = 1 ∨
        ∃ β > 0, ∀ᵐ t ∂volume, 0 ≤ t →
          revHazardRate (P.map C) t = β * revHazardRate (P.map Y) t := by
  have h_ae_ind : ∀ c : ℝ,
      ({ω | C ω ≤ Y ω}.indicator (1 : Ω → ℝ) =ᵐ[P] fun _ ↦ c) →
      IndepFun (fun ω ↦ max (Y ω) (C ω)) (Set.indicator {ω | C ω ≤ Y ω} (1 : Ω → ℝ)) P := fun c hc ↦
    (indepFun_const_right (fun ω ↦ max (Y ω) (C ω)) c).congr Filter.EventuallyEq.rfl hc.symm
  rcases (measureReal_nonneg (μ := P) (s := {ω | C ω ≤ Y ω})).eq_or_lt with hp0 | hppos
  · refine ⟨fun _ ↦ Or.inl hp0.symm, fun _ ↦ h_ae_ind 0 ?_⟩
    exact (measure_eq_zero_iff_ae_notMem.mp ((measureReal_eq_zero_iff).mp hp0.symm)).mono
      fun ω h ↦ by rw [Set.indicator_of_notMem h]
  · rcases (measureReal_le_one (μ := P) (s := {ω | C ω ≤ Y ω})).lt_or_eq with hplt | hp1
    · rw [indepFun_max_indicator_iff_exists_proportional_revHazardRate hmeasY hmeasC hindep hnnY
        hnnC hppos hplt]
      refine ⟨fun h ↦ Or.inr (Or.inr h), ?_⟩
      rintro (h0 | h1 | h)
      · exact absurd h0 hppos.ne'
      · exact absurd h1 hplt.ne
      · exact h
    · refine ⟨fun _ ↦ Or.inr (Or.inl hp1), fun _ ↦ h_ae_ind 1 ?_⟩
      have hcompl0 : P ({ω | C ω ≤ Y ω}ᶜ) = 0 := (measureReal_eq_zero_iff).mp (by
        rw [probReal_compl_eq_one_sub (measurableSet_le hmeasC hmeasY), hp1, sub_self])
      exact (measure_eq_zero_iff_ae_notMem.mp hcompl0).mono fun ω h ↦ by
        rw [Set.indicator_of_mem (Set.notMem_compl_iff.mp h), Pi.one_apply]

private lemma erratum_uniform_witness {a b c d : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hc : 0 ≤ c) (hcd : c < d) (hnot : ¬ ∃ β > 0, HasProportionalRevHazards
      (uniformMeasure c d) (uniformMeasure a b) β)
    (hconst : ∃ r : ℝ, ∀ᵐ ω ∂((uniformMeasure a b).prod (uniformMeasure c d)),
      Set.indicator {ω : ℝ × ℝ | ω.2 ≤ ω.1} (1 : ℝ × ℝ → ℝ) ω = r) :
    IsProbabilityMeasure ((uniformMeasure a b).prod (uniformMeasure c d)) ∧
      HasPDF Prod.fst ((uniformMeasure a b).prod (uniformMeasure c d)) ∧
      HasPDF Prod.snd ((uniformMeasure a b).prod (uniformMeasure c d)) ∧
      IndepFun Prod.fst Prod.snd ((uniformMeasure a b).prod (uniformMeasure c d)) ∧
      (∀ᵐ ω ∂((uniformMeasure a b).prod (uniformMeasure c d)), 0 ≤ ω.1) ∧
      (∀ᵐ ω ∂((uniformMeasure a b).prod (uniformMeasure c d)), 0 ≤ ω.2) ∧
      IndepFun (fun ω : ℝ × ℝ ↦ max ω.1 ω.2)
        (Set.indicator {ω : ℝ × ℝ | ω.2 ≤ ω.1} (1 : ℝ × ℝ → ℝ))
        ((uniformMeasure a b).prod (uniformMeasure c d)) ∧
      (¬ ∃ β > 0, ∀ᵐ t ∂volume, 0 ≤ t →
        revHazardRate (((uniformMeasure a b).prod (uniformMeasure c d)).map Prod.snd) t =
          β * revHazardRate (((uniformMeasure a b).prod (uniformMeasure c d)).map Prod.fst) t) ∧
      ¬ ∃ β > 0, HasProportionalRevHazards
        (((uniformMeasure a b).prod (uniformMeasure c d)).map Prod.snd)
        (((uniformMeasure a b).prod (uniformMeasure c d)).map Prod.fst) β := by
  have instU1 := isProbabilityMeasure_uniformMeasure hab
  have instU2 := isProbabilityMeasure_uniformMeasure hcd
  let P : Measure (ℝ × ℝ) := (uniformMeasure a b).prod (uniformMeasure c d)
  have instP : IsProbabilityMeasure P := inferInstance
  have hlawY : HasLaw Prod.fst (uniformMeasure a b) P :=
    ⟨measurable_fst.aemeasurable, measurePreserving_fst.map_eq⟩
  have hlawC : HasLaw Prod.snd (uniformMeasure c d) P :=
    ⟨measurable_snd.aemeasurable, measurePreserving_snd.map_eq⟩
  have hnnY : ∀ᵐ ω ∂P, 0 ≤ ω.1 := ae_of_ae_map measurable_fst.aemeasurable
    (hlawY.map_eq.symm ▸ ae_mem_Ioc_uniformMeasure.mono fun _ h ↦ ha.trans h.1.le)
  have hnnC : ∀ᵐ ω ∂P, 0 ≤ ω.2 := ae_of_ae_map measurable_snd.aemeasurable
    (hlawC.map_eq.symm ▸ ae_mem_Ioc_uniformMeasure.mono fun _ h ↦ hc.trans h.1.le)
  rcases hconst with ⟨r, hr⟩
  have hr_eq : Set.indicator {ω : ℝ × ℝ | ω.2 ≤ ω.1} (1 : ℝ × ℝ → ℝ) =ᵐ[P] fun _ ↦ r := hr
  have hnot_prh : ¬ ∃ β > 0, HasProportionalRevHazards (P.map Prod.snd) (P.map Prod.fst) β := by
    rw [hlawC.map_eq, hlawY.map_eq]; exact hnot
  have hnot_rev : ¬ ∃ β > 0, ∀ᵐ t ∂volume, 0 ≤ t →
      revHazardRate (P.map Prod.snd) t = β * revHazardRate (P.map Prod.fst) t := by
    rintro ⟨β, hβ, hrev⟩
    have h0Y : (P.map Prod.fst) (Set.Iio 0) = 0 := by
      rw [Measure.map_apply measurable_fst measurableSet_Iio]
      exact measure_eq_zero_iff_ae_notMem.mpr (hnnY.mono fun _ h hlt ↦ not_lt_of_ge h hlt)
    have h0C : (P.map Prod.snd) (Set.Iio 0) = 0 := by
      rw [Measure.map_apply measurable_snd measurableSet_Iio]
      exact measure_eq_zero_iff_ae_notMem.mpr (hnnC.mono fun _ h hlt ↦ not_lt_of_ge h hlt)
    exact hnot_prh ⟨β, hβ, (ae_revHazardRate_eq_mul_iff_hasProportionalRevHazards
      (hasPDF_of_hasLaw_uniformMeasure hlawC).absolutelyContinuous
      (hasPDF_of_hasLaw_uniformMeasure hlawY).absolutelyContinuous h0C h0Y hβ).mp hrev⟩
  exact ⟨instP, hasPDF_of_hasLaw_uniformMeasure hlawY, hasPDF_of_hasLaw_uniformMeasure hlawC,
    indepFun_prod measurable_id measurable_id, hnnY, hnnC,
    (indepFun_const_right (fun ω : ℝ × ℝ ↦ max ω.1 ω.2) r).congr
      Filter.EventuallyEq.rfl hr_eq.symm,
    hnot_rev, hnot_prh⟩

/-- **Erratum 1 counterexample (`P(Y ≥ C) = 1`)**: on `Ω = ℝ × ℝ` with
`P = (uniformMeasure 2 3).prod (uniformMeasure 0 1)`, `Y = Prod.fst`, and `C = Prod.snd`, all
regularity hypotheses of Proposition 4.1 hold, `max Y C` and `δ = 1_{C ≤ Y}` are independent (as
`δ = 1` a.s.), yet proportional reversed hazards fails for every `β > 0`. -/
theorem erratum_prop41_indepFun_without_proportional_revHazardRate_one :
    let P : Measure (ℝ × ℝ) := (uniformMeasure 2 3).prod (uniformMeasure 0 1)
    let Y : ℝ × ℝ → ℝ := Prod.fst
    let C : ℝ × ℝ → ℝ := Prod.snd
    IsProbabilityMeasure P ∧ HasPDF Y P ∧ HasPDF C P ∧ IndepFun Y C P ∧
      (∀ᵐ ω ∂P, 0 ≤ Y ω) ∧ (∀ᵐ ω ∂P, 0 ≤ C ω) ∧
      IndepFun (fun ω ↦ max (Y ω) (C ω)) (Set.indicator {ω | C ω ≤ Y ω} (1 : ℝ × ℝ → ℝ)) P ∧
      (¬ ∃ β > 0, ∀ᵐ t ∂volume, 0 ≤ t →
        revHazardRate (P.map C) t = β * revHazardRate (P.map Y) t) ∧
      ¬ ∃ β > 0, HasProportionalRevHazards (P.map C) (P.map Y) β := by
  have instU23 := isProbabilityMeasure_uniformMeasure (by norm_num : (2 : ℝ) < 3)
  have instU01 := isProbabilityMeasure_uniformMeasure zero_lt_one
  refine erratum_uniform_witness (by norm_num) (by norm_num) le_rfl zero_lt_one ?_ ⟨1, ?_⟩
  · rintro ⟨β, hβ, _, hcdf⟩
    have h := hcdf 1
    rw [cdf_uniformMeasure zero_lt_one 1, ite_eq_right (by norm_num), ite_eq_left le_rfl,
      cdf_uniformMeasure (by norm_num : (2 : ℝ) < 3) 1, ite_eq_left (by norm_num),
      Real.zero_rpow hβ.ne'] at h
    norm_num at h
  · have hY2 : ∀ᵐ ω ∂((uniformMeasure 2 3).prod (uniformMeasure 0 1)), (2 : ℝ) < ω.1 :=
      ae_of_ae_map measurable_fst.aemeasurable
        (by rw [(measurePreserving_fst (μ := uniformMeasure 2 3) (ν := uniformMeasure 0 1)).map_eq]
            exact ae_mem_Ioc_uniformMeasure.mono fun _ h ↦ h.1)
    have hC1 : ∀ᵐ ω ∂((uniformMeasure 2 3).prod (uniformMeasure 0 1)), ω.2 ≤ (1 : ℝ) :=
      ae_of_ae_map measurable_snd.aemeasurable
        (by rw [(measurePreserving_snd (μ := uniformMeasure 2 3) (ν := uniformMeasure 0 1)).map_eq]
            exact ae_mem_Ioc_uniformMeasure.mono fun _ h ↦ h.2)
    filter_upwards [hY2, hC1] with ω hY hC
    rw [Set.indicator_of_mem (by linarith : ω.2 ≤ ω.1), Pi.one_apply]

/-- **Erratum 1 counterexample (`P(Y ≥ C) = 0`)**: on `Ω = ℝ × ℝ` with
`P = (uniformMeasure 0 1).prod (uniformMeasure 2 3)`, `Y = Prod.fst`, and `C = Prod.snd`, all
regularity hypotheses of Proposition 4.1 hold, `max Y C` and `δ = 1_{C ≤ Y}` are independent (as
`δ = 0` a.s.), yet proportional reversed hazards fails for every `β > 0`. -/
theorem erratum_prop41_indepFun_without_proportional_revHazardRate_zero :
    let P : Measure (ℝ × ℝ) := (uniformMeasure 0 1).prod (uniformMeasure 2 3)
    let Y : ℝ × ℝ → ℝ := Prod.fst
    let C : ℝ × ℝ → ℝ := Prod.snd
    IsProbabilityMeasure P ∧ HasPDF Y P ∧ HasPDF C P ∧ IndepFun Y C P ∧
      (∀ᵐ ω ∂P, 0 ≤ Y ω) ∧ (∀ᵐ ω ∂P, 0 ≤ C ω) ∧
      IndepFun (fun ω ↦ max (Y ω) (C ω)) (Set.indicator {ω | C ω ≤ Y ω} (1 : ℝ × ℝ → ℝ)) P ∧
      (¬ ∃ β > 0, ∀ᵐ t ∂volume, 0 ≤ t →
        revHazardRate (P.map C) t = β * revHazardRate (P.map Y) t) ∧
      ¬ ∃ β > 0, HasProportionalRevHazards (P.map C) (P.map Y) β := by
  have instU01 := isProbabilityMeasure_uniformMeasure zero_lt_one
  have instU23 := isProbabilityMeasure_uniformMeasure (by norm_num : (2 : ℝ) < 3)
  refine erratum_uniform_witness le_rfl zero_lt_one (by norm_num) (by norm_num) ?_ ⟨0, ?_⟩
  · rintro ⟨β, hβ, _, hcdf⟩
    have h := hcdf 1
    rw [cdf_uniformMeasure (by norm_num : (2 : ℝ) < 3) 1, ite_eq_left (by norm_num),
      cdf_uniformMeasure zero_lt_one 1, ite_eq_right (by norm_num), ite_eq_left le_rfl,
      Real.one_rpow] at h
    norm_num at h
  · have hY1 : ∀ᵐ ω ∂((uniformMeasure 0 1).prod (uniformMeasure 2 3)), ω.1 ≤ (1 : ℝ) :=
      ae_of_ae_map measurable_fst.aemeasurable
        (by rw [(measurePreserving_fst (μ := uniformMeasure 0 1) (ν := uniformMeasure 2 3)).map_eq]
            exact ae_mem_Ioc_uniformMeasure.mono fun _ h ↦ h.2)
    have hC2 : ∀ᵐ ω ∂((uniformMeasure 0 1).prod (uniformMeasure 2 3)), (2 : ℝ) < ω.2 :=
      ae_of_ae_map measurable_snd.aemeasurable
        (by rw [(measurePreserving_snd (μ := uniformMeasure 0 1) (ν := uniformMeasure 2 3)).map_eq]
            exact ae_mem_Ioc_uniformMeasure.mono fun _ h ↦ h.1)
    filter_upwards [hY1, hC2] with ω hY hC
    rw [Set.indicator_of_notMem (not_le.mpr (by linarith : ω.1 < ω.2))]

end BivariateCharacterization

end Papers.arxiv_2608_05428
