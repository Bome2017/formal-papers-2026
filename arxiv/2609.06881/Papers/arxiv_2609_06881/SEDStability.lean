module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanne van Kempen, Jaron Sanders, Fiona
   Sloothaak, Maarten G. Wolf, "Learning Adaptive SED for heterogeneous load balancing",
   arXiv:2609.06881 (v1), https://arxiv.org/abs/2609.06881v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.PositiveRecurrence
public import Papers.arxiv_2609_06881.SEDProcess

import PaperLib.Probability.MarkovChain.FosterDrift
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Stopped Dynkin Formula, Entrance-Time Moments, and Positive Recurrence of SED

Establishes the bounded and unbounded nonnegative stopped Dynkin formulas for the continuous-time
queue-length process $Q_r^{\mathrm{SED}}(t)$, proves almost-sure finiteness
and explicit first- and second-moment bounds for the entrance time $T_{\mathcal{C}_r}$ into the
finite drift set $\mathcal{C}_r$, and deduces
counting-measure irreducibility, positive recurrence, and uniqueness of the stationary probability
measure for `sedUniformizedKernel` under subcritical load $\lambda < \mu_1 + \mu_2$ for
`arXiv:2609.06881v1`, verified under standard Lean axioms.

## Main declarations

`lem_dynkin_bdd`, `lem_dynkin`, `measurable_intervalIntegral_sedQueueProcess`,
`intervalIntegrable_sedQueueProcess`, `measurable_untopD_sedEntranceTime`,
`ae_sedEntranceTime_compactSetC_ne_top`, `ae_sedEpochEntrance_compactSetC_ne_top`,
`lem_hitting_time_finite_moments`, `sedUniformizedKernel_isIrreducible`, `cor_stab_cond`.

## Source correspondence

* `\label{lem:dynkin}` (`Appendix.tex`): `lem_dynkin_bdd`, `lem_dynkin`.
* `\label{lem:hitting_time_finite_moments}` (`SEDPolicy.tex`, `Appendix.tex`):
  `ae_sedEntranceTime_compactSetC_ne_top`, `ae_sedEpochEntrance_compactSetC_ne_top`,
  `lem_hitting_time_finite_moments`.
* `\label{cor:stab_cond}` (`SEDPolicy.tex`): `sedUniformizedKernel_isIrreducible`,
  `cor_stab_cond`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_06881

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Stopped Dynkin formulas for `sedQueueProcess` -/

private lemma hasLaw_sedEpochChain_countableUniformized {lam μ₁ μ₂ : ℝ} (hlam : 0 < lam)
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (r : ℝ) (q₀ : ℕ × ℕ) :
    HasLaw (fun ω n ↦ sedEpochChain r q₀ n ω)
      (TauCeti.Probability.markovChainLaw (Measure.dirac q₀)
        (ProbabilityTheory.countableUniformizedKernel (sedRateKernel lam μ₁ μ₂ r)
          (totalRate lam μ₁ μ₂) (sedIsBoundedRateGenerator hlam hμ₁ hμ₂ r)))
      (systemMeasure lam μ₁ μ₂) := by
  have hlaw := hasLaw_sedEpochChain hlam hμ₁ hμ₂ r q₀
  have hker := sedUniformizedKernel_of_pos hlam hμ₁ hμ₂ r
  simp_rw [hker] at hlaw
  exact hlaw

/-- Bounded stopped Dynkin formula for `sedQueueProcess r q₀` at any
`sedNaturalFiltration`-stopping time $\tau$ and horizon $t \ge 0$. -/
theorem lem_dynkin_bdd {lam μ₁ μ₂ : ℝ} (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (r : ℝ) (q₀ : ℕ × ℕ) {τ : SystemSample → WithTop ℝ≥0}
    (hτ : IsStoppingTime (sedNaturalFiltration r q₀) τ) (t : ℝ≥0)
    {f : ℕ × ℕ → ℝ} (hf : ∃ B : ℝ, ∀ q, |f q| ≤ B) :
    ∫ ω, f (sedQueueProcess r q₀ (ProbabilityTheory.stopAt t τ ω) ω)
        ∂(systemMeasure lam μ₁ μ₂) =
      f q₀ + ∫ ω, (∫ s in (0 : ℝ)..(ProbabilityTheory.stopAt t τ ω : ℝ),
        sedGenerator lam μ₁ μ₂ r f (sedQueueProcess r q₀ s.toNNReal ω))
          ∂(systemMeasure lam μ₁ μ₂) := by
  have heq := ProbabilityTheory.stopped_dynkin_of_bdd
    (sedIsBoundedRateGenerator hlam hμ₁ hμ₂ r) q₀ measurable_epochDelta
    (measurable_sedEpochChain r q₀) (iIndepFun_epochDelta hlam hμ₁ hμ₂)
    (hasLaw_epochDelta hlam hμ₁ hμ₂)
    (hasLaw_sedEpochChain_countableUniformized hlam hμ₁ hμ₂ r q₀)
    (indepFun_epochDelta_sedEpochChain hlam hμ₁ hμ₂ r q₀)
    (sedNaturalFiltration_eq r q₀ ▸ hτ) t hf
  have h0_ae : (fun ω ↦ f (sedQueueProcess r q₀ 0 ω)) =ᵐ[systemMeasure lam μ₁ μ₂]
      fun _ ↦ f q₀ := by
    filter_upwards [ae_epochDelta_pos hlam hμ₁ hμ₂ 0] with ω h0
    rw [sedQueueProcess_zero_of_pos r q₀ h0]
  simp_rw [rateGenerator_sedRateKernel_eq, ← sedQueueProcess_def] at heq
  rw [heq, integral_congr_ae h0_ae, integral_const, probReal_univ, one_smul]

/-- Unbounded nonnegative stopped Dynkin formula for `sedQueueProcess r q₀`: under local jump-rate
variation integrability up to $t \wedge \tau$, $f(Q_r^{\mathrm{SED}}(t \wedge \tau))$ is integrable
and satisfies $\mathbb{E}_{q_0}[f(Q_r^{\mathrm{SED}}(t \wedge \tau))] = f(q_0) +
\mathbb{E}_{q_0}[\int_0^{t \wedge \tau} (\mathcal{L}_r f)(Q_r^{\mathrm{SED}}(s))\,\mathrm{d}s]$. -/
theorem lem_dynkin {lam μ₁ μ₂ : ℝ} (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (r : ℝ) (q₀ : ℕ × ℕ) {τ : SystemSample → WithTop ℝ≥0}
    (hτ : IsStoppingTime (sedNaturalFiltration r q₀) τ) (t : ℝ≥0)
    {f : ℕ × ℕ → ℝ} (hf0 : ∀ q, 0 ≤ f q)
    (hf_dom : Integrable (fun ω ↦ ∫ s in (0 : ℝ)..(ProbabilityTheory.stopAt t τ ω : ℝ),
      ∑' q', sedRateKernel lam μ₁ μ₂ r (sedQueueProcess r q₀ s.toNNReal ω) q' *
        |f q' - f (sedQueueProcess r q₀ s.toNNReal ω)|) (systemMeasure lam μ₁ μ₂)) :
    Integrable (fun ω ↦ f (sedQueueProcess r q₀ (ProbabilityTheory.stopAt t τ ω) ω))
        (systemMeasure lam μ₁ μ₂) ∧
      ∫ ω, f (sedQueueProcess r q₀ (ProbabilityTheory.stopAt t τ ω) ω)
          ∂(systemMeasure lam μ₁ μ₂) =
        f q₀ + ∫ ω, (∫ s in (0 : ℝ)..(ProbabilityTheory.stopAt t τ ω : ℝ),
          sedGenerator lam μ₁ μ₂ r f (sedQueueProcess r q₀ s.toNNReal ω))
            ∂(systemMeasure lam μ₁ μ₂) := by
  rw [sedQueueProcess_def] at hf_dom ⊢
  obtain ⟨hint, heq⟩ := ProbabilityTheory.stopped_dynkin_dirac_of_nonneg
    (sedIsBoundedRateGenerator hlam hμ₁ hμ₂ r) q₀ measurable_epochDelta
    (measurable_sedEpochChain r q₀) (iIndepFun_epochDelta hlam hμ₁ hμ₂)
    (hasLaw_epochDelta hlam hμ₁ hμ₂)
    (hasLaw_sedEpochChain_countableUniformized hlam hμ₁ hμ₂ r q₀)
    (indepFun_epochDelta_sedEpochChain hlam hμ₁ hμ₂ r q₀)
    (sedNaturalFiltration_eq r q₀ ▸ hτ) t hf0
    (fun q ↦ summable_sedRateKernel_mul lam μ₁ μ₂ r (fun q' ↦ |f q' - f q|) q) hf_dom
  simp_rw [rateGenerator_sedRateKernel_eq] at heq
  exact ⟨hint, heq⟩

/-! ### 2. Finite first and second moments of the entrance time into $\mathcal{C}_r$ -/

/-- Measurability of the stopped path integral
$\omega \mapsto \int_0^{t \wedge \tau(\omega)} G(Q_r^{\mathrm{SED}}(s)(\omega))\,\mathrm{d}s$. -/
theorem measurable_intervalIntegral_sedQueueProcess (r : ℝ) (q₀ : ℕ × ℕ)
    {τ : SystemSample → WithTop ℝ≥0} (hτ : IsStoppingTime (sedNaturalFiltration r q₀) τ)
    (G : ℕ × ℕ → ℝ) (t : ℝ≥0) :
    Measurable (fun ω ↦ ∫ s in (0 : ℝ)..(ProbabilityTheory.stopAt t τ ω : ℝ),
      G (sedQueueProcess r q₀ s.toNNReal ω)) := by
  let X := sedQueueProcess r q₀
  let ℱ := sedNaturalFiltration r q₀
  have hstop_m : Measurable (fun ω ↦ (ProbabilityTheory.stopAt t τ ω : ℝ)) :=
    NNReal.continuous_coe.measurable.comp
      ((ProbabilityTheory.measurable_stopAt hτ t).mono (ℱ.le t) le_rfl)
  have hprog : StronglyMeasurable (fun p : ℝ × SystemSample ↦ G (X (min p.1.toNNReal t) p.2)) := by
    dsimp only [X]
    simp_rw [sedQueueProcess_apply]
    exact ((measurable_of_countable G).stronglyMeasurable.comp_measurable
      ((ProbabilityTheory.isStronglyProgressive_countableUniformizedProcess q₀ measurable_epochDelta
        (measurable_sedEpochChain r q₀) t).mono
          (MeasurableSpace.prod_mono le_rfl
            (sedNaturalFiltration_eq r q₀ ▸ ℱ.le t))).measurable).comp_measurable
      (((measurable_real_toNNReal.comp measurable_fst).min measurable_const).subtype_mk
        (h := fun _ ↦ min_le_right _ _) |>.prodMk measurable_snd)
  rw [show (fun ω ↦ ∫ s in (0 : ℝ)..(ProbabilityTheory.stopAt t τ ω : ℝ), G (X s.toNNReal ω)) =
      fun ω ↦ ∫ s in Ioc (0 : ℝ) (t : ℝ), if s ≤ (ProbabilityTheory.stopAt t τ ω : ℝ)
        then G (X (min s.toNNReal t) ω) else 0 from funext fun ω ↦ by
    have hle_t : (ProbabilityTheory.stopAt t τ ω : ℝ) ≤ (t : ℝ) :=
      NNReal.coe_le_coe.mpr (ProbabilityTheory.stopAt_le t τ ω)
    rw [intervalIntegral.integral_of_le (ProbabilityTheory.stopAt t τ ω).coe_nonneg,
      show Ioc (0 : ℝ) (ProbabilityTheory.stopAt t τ ω : ℝ) =
        Iic (ProbabilityTheory.stopAt t τ ω : ℝ) ∩ Ioc (0 : ℝ) (t : ℝ) by
        ext s; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans hle_t⟩, fun ⟨h2, h1, _⟩ ↦ ⟨h1, h2⟩⟩,
      ← Measure.restrict_restrict measurableSet_Iic, ← integral_indicator measurableSet_Iic]
    exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
      by_cases hs_le : s ≤ (ProbabilityTheory.stopAt t τ ω : ℝ) <;>
        simp [hs_le, min_eq_left (Real.toNNReal_le_iff_le_coe.mpr hs.2)]]
  exact ((StronglyMeasurable.ite (measurableSet_le measurable_fst (hstop_m.comp measurable_snd))
    hprog stronglyMeasurable_const).integral_prod_left'
    (μ := volume.restrict (Ioc (0 : ℝ) (t : ℝ)))).measurable

/-- Pathwise interval integrability of $s \mapsto G(Q_r^{\mathrm{SED}}(s)(\omega))$ on $[0, u]$
for every sample path $\omega$. -/
theorem intervalIntegrable_sedQueueProcess (r : ℝ) (q₀ : ℕ × ℕ) (G : ℕ × ℕ → ℝ)
    (u : ℝ≥0) (ω : SystemSample) :
    IntervalIntegrable (fun s : ℝ ↦ G (sedQueueProcess r q₀ s.toNNReal ω)) volume 0 (u : ℝ) := by
  have hm : Measurable (fun s : ℝ ↦ G (sedQueueProcess r q₀ s.toNNReal ω)) := by
    by_cases hω : Tendsto (fun n ↦ epochTime n ω) atTop atTop
    · simp_rw [sedQueueProcess_of_tendsto r q₀ hω]
      exact (measurable_of_countable fun k : ℕ ↦ G (sedEpochChain r q₀ k ω)).comp
        ((monotone_epochCount ω).comp fun _ _ h ↦ Real.toNNReal_le_toNNReal h).measurable
    · have hnot : ¬ Tendsto (fun n ↦ TauCeti.Probability.arrival epochDelta n ω) atTop atTop :=
        by simpa only [epochTime_def] using hω
      simp_rw [sedQueueProcess_apply,
        ProbabilityTheory.countableUniformizedProcess_of_not_tendsto q₀ (sedEpochChain r q₀) hnot]
      exact measurable_const
  let finSet : Finset (ℕ × ℕ) :=
    insert q₀ ((Finset.Iic (epochCount u ω)).image fun k ↦ sedEpochChain r q₀ k ω)
  have : Fact (volume (Ioc (0 : ℝ) (u : ℝ)) < ∞) := ⟨measure_Ioc_lt_top⟩
  rw [intervalIntegrable_iff, uIoc_of_le u.coe_nonneg]
  refine Integrable.of_bound hm.stronglyMeasurable.aestronglyMeasurable.restrict
    (∑ z ∈ finSet, |G z|) ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun s hs ↦ ?_))
  rw [Real.norm_eq_abs]
  refine Finset.single_le_sum (fun z _ ↦ abs_nonneg (G z)) ?_
  by_cases hω : Tendsto (fun n ↦ epochTime n ω) atTop atTop
  · rw [sedQueueProcess_of_tendsto r q₀ hω]
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨epochCount s.toNNReal ω,
      Finset.mem_Iic.mpr (monotone_epochCount ω (Real.toNNReal_le_iff_le_coe.mpr hs.2)), rfl⟩)
  · have hnot : ¬ Tendsto (fun n ↦ TauCeti.Probability.arrival epochDelta n ω) atTop atTop :=
      by simpa only [epochTime_def] using hω
    rw [sedQueueProcess_apply,
      ProbabilityTheory.countableUniformizedProcess_of_not_tendsto q₀ (sedEpochChain r q₀) hnot]
    exact Finset.mem_insert_self _ _

/-- Real-valued truncated entrance time `(((sedEntranceTime r q₀ A ω).untopD 0 : ℝ≥0) : ℝ)` is
measurable on `SystemSample` for every target set $A \subseteq \mathbb{N}^2$. -/
theorem measurable_untopD_sedEntranceTime (r : ℝ) (q₀ : ℕ × ℕ) (A : Set (ℕ × ℕ)) :
    Measurable (fun ω ↦ (((sedEntranceTime r q₀ A ω).untopD 0 : ℝ≥0) : ℝ)) := by
  let τ := sedEntranceTime r q₀ A
  have hτ := isStoppingTime_sedEntranceTime r q₀ A
  have hstop (n : ℕ) : Measurable (fun ω ↦ (ProbabilityTheory.stopAt (n : ℝ≥0) τ ω : ℝ)) :=
    NNReal.continuous_coe.measurable.comp
      ((ProbabilityTheory.measurable_stopAt hτ (n : ℝ≥0)).mono
        ((sedNaturalFiltration r q₀).le _) le_rfl)
  have hfin : MeasurableSet {ω | τ ω ≠ ⊤} := by
    rw [show {ω | τ ω ≠ ⊤} = ⋃ n : ℕ, {ω | τ ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0)} by
      ext ω; simp only [mem_ofPred_eq, mem_iUnion]
      cases τ ω with
      | top => simp
      | coe s =>
        simp only [ne_eq, WithTop.coe_ne_top, not_false_eq_true, WithTop.coe_le_coe, true_iff]
        exact exists_nat_ge s]
    exact MeasurableSet.iUnion fun n ↦ (sedNaturalFiltration r q₀).le (n : ℝ≥0) _ (hτ (n : ℝ≥0))
  have hlim : Measurable (fun ω ↦ if τ ω ≠ ⊤ then (((τ ω).untopD 0 : ℝ≥0) : ℝ) else 0) :=
    measurable_of_tendsto_metrizable
      (f := fun n ω ↦ if ω ∈ {ω | τ ω ≠ ⊤} then (ProbabilityTheory.stopAt (n : ℝ≥0) τ ω : ℝ)
        else (0 : ℝ))
      (fun n ↦ Measurable.ite hfin (hstop n) measurable_const)
      (tendsto_pi_nhds.mpr fun ω ↦ by
        by_cases hω : τ ω = ⊤
        · simp [hω]
        · simp only [mem_ofPred_eq, ne_eq, hω, not_false_eq_true, ↓reduceIte]
          obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp hω
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [Filter.Ici_mem_atTop ⌈(s : ℝ)⌉₊] with n (hn : ⌈(s : ℝ)⌉₊ ≤ n)
          have hsn : s ≤ (n : ℝ≥0) := by
            exact_mod_cast (Nat.le_ceil (s : ℝ)).trans (Nat.cast_le.mpr hn)
          rw [ProbabilityTheory.stopAt_apply, ← hs, WithTop.untopD_coe,
            ← WithTop.coe_min, WithTop.untopD_coe, min_eq_right hsn])
  rw [show (fun ω ↦ (((τ ω).untopD 0 : ℝ≥0) : ℝ)) =
      fun ω ↦ if τ ω ≠ ⊤ then (((τ ω).untopD 0 : ℝ≥0) : ℝ) else 0 from
    funext fun ω ↦ by by_cases h : τ ω = ⊤ <;> simp [h]]
  exact hlim

private lemma intervalIntegral_mono_Ioo {a : ℝ≥0} {g₁ g₂ : ℝ → ℝ}
    (h₁ : IntervalIntegrable g₁ volume 0 (a : ℝ)) (h₂ : IntervalIntegrable g₂ volume 0 (a : ℝ))
    (hle : ∀ s ∈ Ioo (0 : ℝ) (a : ℝ), g₁ s ≤ g₂ s) :
    ∫ s in (0 : ℝ)..(a : ℝ), g₁ s ≤ ∫ s in (0 : ℝ)..(a : ℝ), g₂ s := by
  rw [intervalIntegral.integral_of_le a.coe_nonneg, intervalIntegral.integral_of_le a.coe_nonneg,
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact setIntegral_mono_on (h₁.1.mono_set Ioo_subset_Ioc_self)
    (h₂.1.mono_set Ioo_subset_Ioc_self) measurableSet_Ioo hle

private lemma lintegral_stopAt_sedEntranceTime_le {lam μ₁ μ₂ r : ℝ} (hlam : 0 < lam)
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hstab : lam < μ₁ + μ₂) (hr : 0 < r) {q : ℕ × ℕ}
    (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (ProbabilityTheory.stopAt (n : ℝ≥0)
        (sedEntranceTime r q (compactSetC lam μ₁ μ₂ r)) ω : ℝ) ∂(systemMeasure lam μ₁ μ₂) ≤
      ENNReal.ofReal (2 * (driftConstA lam μ₁ μ₂ r)⁻¹ * Real.sqrt (lyapunovPhi r q)) := by
  let P := systemMeasure lam μ₁ μ₂
  let C := compactSetC lam μ₁ μ₂ r
  let τ := sedEntranceTime r q C
  have hτ := isStoppingTime_sedEntranceTime r q C
  have ha : 0 < driftConstA lam μ₁ μ₂ r := driftConstA_pos hμ₁ hμ₂ hstab hr
  let f : ℕ × ℕ → ℝ := fun x ↦ Real.sqrt (lyapunovPhi r x)
  let D : ℕ × ℕ → ℝ := fun x ↦ ∑' y, sedRateKernel lam μ₁ μ₂ r x y * |f y - f x|
  have hD_bdd : ∀ x, |D x| ≤ totalRate lam μ₁ μ₂ * Real.sqrt (2 * max r 1) := fun x ↦ by
    rw [abs_of_nonneg (tsum_nonneg fun y ↦
      mul_nonneg (sedRateKernel_nonneg hlam.le hμ₁.le hμ₂.le r x y) (abs_nonneg _))]
    refine ((summable_sedRateKernel_mul lam μ₁ μ₂ r _ x).tsum_le_tsum (fun y ↦ ?_)
      ((summable_sedRateKernel lam μ₁ μ₂ r x).mul_right (Real.sqrt (2 * max r 1)))).trans ?_
    · by_cases h0 : sedRateKernel lam μ₁ μ₂ r x y = 0
      · simp [h0]
      · exact mul_le_mul_of_nonneg_left
          (abs_sqrt_lyapunovPhi_sub_le hr.le (stepDist_le_one_of_sedRateKernel_ne_zero h0))
          (sedRateKernel_nonneg hlam.le hμ₁.le hμ₂.le r x y)
    · rw [tsum_mul_right, tsum_sedRateKernel, totalRate_apply]
      exact mul_le_mul_of_nonneg_right (sedJumpRate_le hμ₁.le hμ₂.le x) (Real.sqrt_nonneg _)
  have hdom : Integrable (fun ω ↦ ∫ s in (0 : ℝ)..(ProbabilityTheory.stopAt (n : ℝ≥0) τ ω : ℝ),
      D (sedQueueProcess r q s.toNNReal ω)) P := by
    refine Integrable.of_bound
      (measurable_intervalIntegral_sedQueueProcess r q hτ D (n : ℝ≥0)).aestronglyMeasurable
      (totalRate lam μ₁ μ₂ * Real.sqrt (2 * max r 1) * (n : ℝ))
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := (ProbabilityTheory.stopAt (n : ℝ≥0) τ ω : ℝ))
      (f := fun s ↦ D (sedQueueProcess r q s.toNNReal ω))
      (C := totalRate lam μ₁ μ₂ * Real.sqrt (2 * max r 1))
      fun s _ ↦ by rw [Real.norm_eq_abs]; exact hD_bdd _
    rw [sub_zero, abs_of_nonneg (ProbabilityTheory.stopAt (n : ℝ≥0) τ ω).coe_nonneg] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left
      (by exact_mod_cast ProbabilityTheory.stopAt_le (n : ℝ≥0) τ ω)
      (mul_nonneg (totalRate_pos hlam hμ₁ hμ₂).le (Real.sqrt_nonneg _)))
  obtain ⟨hf_int, hdyn⟩ := lem_dynkin hlam hμ₁ hμ₂ r q hτ (n : ℝ≥0) (fun _ ↦ Real.sqrt_nonneg _)
    hdom
  have hgen_pt : ∀ ω, ∫ s in (0 : ℝ)..(ProbabilityTheory.stopAt (n : ℝ≥0) τ ω : ℝ),
      sedGenerator lam μ₁ μ₂ r f (sedQueueProcess r q s.toNNReal ω) ≤
      (-driftConstA lam μ₁ μ₂ r / 2) * (ProbabilityTheory.stopAt (n : ℝ≥0) τ ω : ℝ) := fun ω ↦ by
    refine (intervalIntegral_mono_Ioo
      (intervalIntegrable_sedQueueProcess r q (sedGenerator lam μ₁ μ₂ r f) _ ω)
      (intervalIntegrable_const :
        IntervalIntegrable (fun _ ↦ -driftConstA lam μ₁ μ₂ r / 2) volume _ _)
      fun s hs ↦ ?_).trans_eq (by simp; ring)
    have hs_lt : (s.toNNReal : WithTop ℝ≥0) < τ ω := by
      have h1 : s.toNNReal < ProbabilityTheory.stopAt (n : ℝ≥0) τ ω :=
        (Real.toNNReal_lt_toNNReal_iff (hs.1.trans hs.2)).mpr hs.2 |>.trans_eq Real.toNNReal_coe
      rw [ProbabilityTheory.stopAt_apply] at h1
      cases hτw : τ ω with
      | top => exact WithTop.coe_lt_top _
      | coe u =>
        rw [hτw, ← WithTop.coe_min, WithTop.untopD_coe] at h1
        exact WithTop.coe_lt_coe.mpr (h1.trans_le (min_le_right _ _))
    dsimp only [τ] at hs_lt; rw [sedEntranceTime_apply] at hs_lt
    exact sedGenerator_sqrt_lyapunovPhi_le hlam hμ₁ hμ₂ hstab hr
      (notMem_of_lt_hittingAfter hs_lt zero_le)
  have hstop_int : Integrable (fun ω ↦ (ProbabilityTheory.stopAt (n : ℝ≥0) τ ω : ℝ)) P :=
    Integrable.of_bound ((NNReal.continuous_coe.measurable.comp
      ((ProbabilityTheory.measurable_stopAt hτ (n : ℝ≥0)).mono
        ((sedNaturalFiltration r q).le _) le_rfl))).aestronglyMeasurable (n : ℝ)
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)]
        exact_mod_cast ProbabilityTheory.stopAt_le (n : ℝ≥0) τ ω)
  have hgen_int : Integrable (fun ω ↦
      ∫ s in (0 : ℝ)..(ProbabilityTheory.stopAt (n : ℝ≥0) τ ω : ℝ),
        sedGenerator lam μ₁ μ₂ r f (sedQueueProcess r q s.toNNReal ω)) P := by
    refine hdom.mono' (measurable_intervalIntegral_sedQueueProcess r q hτ _ _).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    refine (intervalIntegral.norm_integral_le_integral_norm
      (ProbabilityTheory.stopAt (n : ℝ≥0) τ ω).coe_nonneg).trans
      (intervalIntegral.integral_mono_on (ProbabilityTheory.stopAt (n : ℝ≥0) τ ω).coe_nonneg
        (intervalIntegrable_sedQueueProcess r q _ _ ω).norm
        (intervalIntegrable_sedQueueProcess r q D _ ω) fun s _ ↦ ?_)
    rw [sedGenerator_eq_tsum]
    exact (norm_tsum_le_tsum_norm (summable_sedRateKernel_mul lam μ₁ μ₂ r _ _).norm).trans_eq
      (tsum_congr fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (sedRateKernel_nonneg hlam.le hμ₁.le hμ₂.le r _ y)])
  have h0 : 0 ≤ ∫ ω, f (sedQueueProcess r q (ProbabilityTheory.stopAt (n : ℝ≥0) τ ω) ω) ∂P :=
    integral_nonneg fun _ ↦ Real.sqrt_nonneg _
  have hmono := integral_mono hgen_int (hstop_int.const_mul (-driftConstA lam μ₁ μ₂ r / 2)) hgen_pt
  rw [integral_const_mul] at hmono
  have hle_real : ∫ ω, (ProbabilityTheory.stopAt (n : ℝ≥0) τ ω : ℝ) ∂P ≤
      2 * (driftConstA lam μ₁ μ₂ r)⁻¹ * Real.sqrt (lyapunovPhi r q) := by
    have hmul : (driftConstA lam μ₁ μ₂ r / 2) *
        ∫ ω, (ProbabilityTheory.stopAt (n : ℝ≥0) τ ω : ℝ) ∂P ≤ Real.sqrt (lyapunovPhi r q) := by
      linarith [hdyn]
    exact (le_div_iff₀' (half_pos ha)).mpr hmul |>.trans_eq (by field_simp)
  rw [← ofReal_integral_eq_lintegral_ofReal hstop_int
    (Filter.Eventually.of_forall fun _ ↦ NNReal.coe_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hle_real

/-- Under subcritical arrival rate $\lambda < \mu_1 + \mu_2$ and $r > 0$, the entrance time into
$\mathcal{C}_r$ is finite almost surely from every initial state $q \in \mathbb{N}^2$. -/
theorem ae_sedEntranceTime_compactSetC_ne_top {lam μ₁ μ₂ r : ℝ} (hlam : 0 < lam) (hμ₁ : 0 < μ₁)
    (hμ₂ : 0 < μ₂) (hstab : lam < μ₁ + μ₂) (hr : 0 < r) (q : ℕ × ℕ) :
    ∀ᵐ ω ∂(systemMeasure lam μ₁ μ₂),
      sedEntranceTime r q (compactSetC lam μ₁ μ₂ r) ω ≠ ⊤ := by
  let P := systemMeasure lam μ₁ μ₂
  let C := compactSetC lam μ₁ μ₂ r
  let τ := sedEntranceTime r q C
  by_cases hq : q ∈ C
  · filter_upwards [ae_epochDelta_pos hlam hμ₁ hμ₂ 0] with ω h0
    rw [sedEntranceTime_apply]
    refine ne_of_lt (lt_of_le_of_lt (hittingAfter_le_of_mem (u := sedQueueProcess r q) (s := C)
      (n := (0 : ℝ≥0)) (i := (0 : ℝ≥0)) zero_le ?_) (WithTop.coe_lt_top 0))
    rwa [sedQueueProcess_zero_of_pos r q h0]
  · have hτ := isStoppingTime_sedEntranceTime r q C
    let g (n : ℕ) (ω : SystemSample) : ℝ≥0∞ :=
      ENNReal.ofReal (ProbabilityTheory.stopAt (n : ℝ≥0) τ ω : ℝ)
    have hg_m (n : ℕ) : Measurable (g n) :=
      (NNReal.continuous_coe.measurable.comp
        ((ProbabilityTheory.measurable_stopAt hτ (n : ℝ≥0)).mono
          ((sedNaturalFiltration r q).le _) le_rfl)).ennreal_ofReal
    have hg_mono : Monotone g := fun i j hij ω ↦ ENNReal.ofReal_le_ofReal <| by
      rw [NNReal.coe_le_coe, ProbabilityTheory.stopAt_apply, ProbabilityTheory.stopAt_apply]
      cases τ ω with
      | top =>
        rw [min_top_right, min_top_right, WithTop.untopD_coe, WithTop.untopD_coe]
        exact_mod_cast hij
      | coe s =>
        rw [← WithTop.coe_min, ← WithTop.coe_min, WithTop.untopD_coe, WithTop.untopD_coe]
        exact min_le_min_right s (by exact_mod_cast hij)
    have hsup_lt : ∫⁻ ω, (⨆ n : ℕ, g n ω) ∂P < ⊤ := by
      rw [lintegral_iSup hg_m hg_mono]
      exact (iSup_le (lintegral_stopAt_sedEntranceTime_le hlam hμ₁ hμ₂ hstab hr)).trans_lt
        ENNReal.ofReal_lt_top
    filter_upwards [ae_lt_top (Measurable.iSup hg_m) hsup_lt.ne] with ω hlt htop
    have hgn : ∀ n : ℕ, g n ω = (n : ℝ≥0∞) := fun n ↦ by
      dsimp only [g, τ, C]
      rw [ProbabilityTheory.stopAt_apply, htop, min_top_right, WithTop.untopD_coe,
        NNReal.coe_natCast, ENNReal.ofReal_natCast]
    have htop_sup : (⨆ n : ℕ, g n ω) = ⊤ := by
      simp_rw [hgn]; exact ENNReal.iSup_natCast
    exact hlt.ne htop_sup

/-- Under subcritical arrival rate $\lambda < \mu_1 + \mu_2$ and $r > 0$, the discrete-epoch
entrance time into $\mathcal{C}_r$ is finite almost surely from every initial state $q$. -/
theorem ae_sedEpochEntrance_compactSetC_ne_top {lam μ₁ μ₂ r : ℝ} (hlam : 0 < lam) (hμ₁ : 0 < μ₁)
    (hμ₂ : 0 < μ₂) (hstab : lam < μ₁ + μ₂) (hr : 0 < r) (q : ℕ × ℕ) :
    ∀ᵐ ω ∂(systemMeasure lam μ₁ μ₂),
      sedEpochEntrance r q (compactSetC lam μ₁ μ₂ r) ω ≠ ⊤ := by
  filter_upwards [ae_epochDelta_pos_and_tendsto hlam hμ₁ hμ₂,
    ae_sedEntranceTime_compactSetC_ne_top hlam hμ₁ hμ₂ hstab hr q] with ω ⟨hpos, hω⟩ hfin
  exact (sedEntranceTime_ne_top_iff_sedEpochEntrance_ne_top r q _ hpos hω).mp hfin

private lemma lintegral_ofReal_sub_on_nnreal (x : ℝ) (hx : 0 ≤ x) :
    2 * ∫⁻ s : ℝ≥0, {s : ℝ≥0 | (s : ℝ) < x}.indicator
        (fun s ↦ ENNReal.ofReal (x - (s : ℝ))) s
          ∂(Measure.map Real.toNNReal (volume.restrict (Ioi 0))) =
      ENNReal.ofReal (x ^ 2) := by
  have hm_ind : Measurable (fun s : ℝ≥0 ↦ {s : ℝ≥0 | (s : ℝ) < x}.indicator
      (fun s ↦ ENNReal.ofReal (x - (s : ℝ))) s) :=
    ((measurable_const.sub measurable_coe_nnreal_real).ennreal_ofReal).indicator
      (measurableSet_lt measurable_coe_nnreal_real measurable_const)
  rw [lintegral_map hm_ind measurable_real_toNNReal]
  have hcongr : ∀ u ∈ Ioi (0 : ℝ),
      {s : ℝ≥0 | (s : ℝ) < x}.indicator (fun s ↦ ENNReal.ofReal (x - (s : ℝ))) u.toNNReal =
        (Ioo (0 : ℝ) x).indicator (fun v ↦ ENNReal.ofReal (x - v)) u := fun u (hu : 0 < u) ↦ by
    have hcoe : (u.toNNReal : ℝ) = u := Real.coe_toNNReal u hu.le
    by_cases hux : u < x
    · simp [Set.indicator_of_mem, hcoe, hu, hux]
    · simp [Set.indicator_of_notMem, hcoe, hux]
  rw [setLIntegral_congr_fun measurableSet_Ioi hcongr,
    lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
    show Ioo (0 : ℝ) x ∩ Ioi 0 = Ioo 0 x from inter_eq_left.mpr Ioo_subset_Ioi_self]
  have hint : IntegrableOn (fun v : ℝ ↦ x - v) (Ioo 0 x) volume :=
    (Continuous.integrableOn_Ioc (by fun_prop)).mono_set Ioo_subset_Ioc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint ((ae_restrict_iff' measurableSet_Ioo).mpr
      (Filter.Eventually.of_forall fun v hv ↦ sub_nonneg.mpr hv.2.le)),
    Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hx]
  have hftc : ∫ v in (0 : ℝ)..x, (x - v) = x ^ 2 / 2 := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const
        intervalIntegral.intervalIntegrable_id,
      intervalIntegral.integral_const, integral_id]
    simp; ring
  rw [hftc, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul zero_le_two]
  congr 1; ring

/-- First and second moment bounds for the entrance time $T_{\mathcal{C}_r}$ into $\mathcal{C}_r$
from any initial queue state $q \in \mathbb{N}^2$ under $\lambda < \mu_1 + \mu_2$ and $r > 0$. -/
theorem lem_hitting_time_finite_moments {lam μ₁ μ₂ r : ℝ} (hlam : 0 < lam) (hμ₁ : 0 < μ₁)
    (hμ₂ : 0 < μ₂) (hstab : lam < μ₁ + μ₂) (hr : 0 < r) (q : ℕ × ℕ) :
    let T_C : SystemSample → ℝ :=
      fun ω ↦ (((sedEntranceTime r q (compactSetC lam μ₁ μ₂ r) ω).untopD 0 : ℝ≥0) : ℝ)
    Integrable T_C (systemMeasure lam μ₁ μ₂) ∧
      Integrable (fun ω ↦ T_C ω ^ 2) (systemMeasure lam μ₁ μ₂) ∧
      (∫ ω, T_C ω ∂(systemMeasure lam μ₁ μ₂) ≤
        2 * (driftConstA lam μ₁ μ₂ r)⁻¹ * Real.sqrt (lyapunovPhi r q)) ∧
      (∫ ω, T_C ω ^ 2 ∂(systemMeasure lam μ₁ μ₂) ≤
        4 * (driftConstA lam μ₁ μ₂ r)⁻¹ ^ 2 * lyapunovPhi r q) := by
  let P := systemMeasure lam μ₁ μ₂
  let C := compactSetC lam μ₁ μ₂ r
  have ha : 0 < driftConstA lam μ₁ μ₂ r := driftConstA_pos hμ₁ hμ₂ hstab hr
  have h1st_all : ∀ y : ℕ × ℕ,
      ∫⁻ ω, ENNReal.ofReal (((sedEntranceTime r y C ω).untopD 0 : ℝ≥0) : ℝ) ∂P ≤
        ENNReal.ofReal
          (2 * (driftConstA lam μ₁ μ₂ r)⁻¹ * Real.sqrt (lyapunovPhi r y)) := fun y ↦ by
    by_cases hy : y ∈ C
    · have hae0 :
          ∀ᵐ ω ∂P, ENNReal.ofReal (((sedEntranceTime r y C ω).untopD 0 : ℝ≥0) : ℝ) = 0 := by
        filter_upwards [ae_epochDelta_pos hlam hμ₁ hμ₂ 0] with ω h0
        have hle0 : sedEntranceTime r y C ω ≤ 0 := by
          rw [sedEntranceTime_apply]
          exact hittingAfter_le_of_mem (u := sedQueueProcess r y) (s := C)
            (n := (0 : ℝ≥0)) (i := (0 : ℝ≥0)) zero_le
            (by rwa [sedQueueProcess_zero_of_pos r y h0])
        rw [le_bot_iff.mp hle0]; simp
      rw [lintegral_congr_ae hae0]; simp
    · let τy := sedEntranceTime r y C
      have hτy := isStoppingTime_sedEntranceTime r y C
      let gn (n : ℕ) (ω : SystemSample) : ℝ≥0∞ :=
        ENNReal.ofReal (ProbabilityTheory.stopAt (n : ℝ≥0) τy ω : ℝ)
      have hgn_m (n : ℕ) : Measurable (gn n) :=
        (NNReal.continuous_coe.measurable.comp
          ((ProbabilityTheory.measurable_stopAt hτy (n : ℝ≥0)).mono
            ((sedNaturalFiltration r y).le _) le_rfl)).ennreal_ofReal
      have hgn_mono : Monotone gn := fun i j hij ω ↦ ENNReal.ofReal_le_ofReal <| by
        rw [NNReal.coe_le_coe, ProbabilityTheory.stopAt_apply, ProbabilityTheory.stopAt_apply]
        cases τy ω with
        | top =>
          rw [min_top_right, min_top_right, WithTop.untopD_coe, WithTop.untopD_coe]
          exact_mod_cast hij
        | coe s =>
          rw [← WithTop.coe_min, ← WithTop.coe_min, WithTop.untopD_coe, WithTop.untopD_coe]
          exact min_le_min_right s (by exact_mod_cast hij)
      have hae_sup :
          ∀ᵐ ω ∂P, ENNReal.ofReal (((τy ω).untopD 0 : ℝ≥0) : ℝ) = ⨆ n : ℕ, gn n ω := by
        filter_upwards [ae_sedEntranceTime_compactSetC_ne_top hlam hμ₁ hμ₂ hstab hr y] with ω hfin
        obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp hfin
        dsimp only [τy, C]
        rw [← hs, WithTop.untopD_coe]; refine le_antisymm ?_ (iSup_le fun n ↦ ?_)
        · refine le_iSup_of_le ⌈(s : ℝ)⌉₊ ?_
          have hsn : s ≤ (⌈(s : ℝ)⌉₊ : ℝ≥0) := by exact_mod_cast Nat.le_ceil (s : ℝ)
          dsimp only [gn, τy, C]
          rw [ProbabilityTheory.stopAt_apply, ← hs, ← WithTop.coe_min, WithTop.untopD_coe,
            min_eq_right hsn]
        · dsimp only [gn, τy, C]
          rw [ProbabilityTheory.stopAt_apply, ← hs, ← WithTop.coe_min, WithTop.untopD_coe]
          exact ENNReal.ofReal_le_ofReal (NNReal.coe_le_coe.mpr (min_le_right _ _))
      rw [lintegral_congr_ae hae_sup, lintegral_iSup hgn_m hgn_mono]
      exact iSup_le (lintegral_stopAt_sedEntranceTime_le hlam hμ₁ hμ₂ hstab hr)
  let T_C : SystemSample → ℝ := fun ω ↦ (((sedEntranceTime r q C ω).untopD 0 : ℝ≥0) : ℝ)
  have hTC_m : Measurable T_C := measurable_untopD_sedEntranceTime r q C
  have hTC_int : Integrable T_C P := ⟨hTC_m.aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ ↦ NNReal.coe_nonneg _)]
    exact (h1st_all q).trans_lt ENNReal.ofReal_lt_top⟩
  have hTC_1st : ∫ ω, T_C ω ∂P ≤
      2 * (driftConstA lam μ₁ μ₂ r)⁻¹ * Real.sqrt (lyapunovPhi r q) := by
    have h := h1st_all q
    rw [← ofReal_integral_eq_lintegral_ofReal hTC_int
      (Filter.Eventually.of_forall fun _ ↦ NNReal.coe_nonneg _)] at h
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h
  by_cases hq : q ∈ C
  · have hae0 : T_C =ᵐ[P] fun _ ↦ (0 : ℝ) := by
      filter_upwards [ae_epochDelta_pos hlam hμ₁ hμ₂ 0] with ω h0
      have hle0 : sedEntranceTime r q C ω ≤ 0 := by
        rw [sedEntranceTime_apply]
        exact hittingAfter_le_of_mem (u := sedQueueProcess r q) (s := C)
          (n := (0 : ℝ≥0)) (i := (0 : ℝ≥0)) zero_le
          (by rwa [sedQueueProcess_zero_of_pos r q h0])
      dsimp only [T_C]; rw [le_bot_iff.mp hle0]; simp
    have hae_sq0 : (fun ω ↦ T_C ω ^ 2) =ᵐ[P] fun _ ↦ (0 : ℝ) :=
      hae0.mono fun ω hω ↦ by simp [hω]
    exact ⟨hTC_int, (integrable_const 0).congr hae_sq0.symm, hTC_1st, by
      rw [integral_congr_ae hae_sq0, integral_const, smul_zero]
      exact mul_nonneg (by positivity) (lyapunovPhi_nonneg hr.le q)⟩
  · let τ := sedEntranceTime r q C
    have hτ := isStoppingTime_sedEntranceTime r q C
    have hΛ : 0 < totalRate lam μ₁ μ₂ := totalRate_pos hlam hμ₁ hμ₂
    have hsqrt_int_le : ∀ n : ℕ, ∫⁻ ω, ENNReal.ofReal
          (∫ s in (0 : ℝ)..(ProbabilityTheory.stopAt (n : ℝ≥0) τ ω : ℝ),
            Real.sqrt (lyapunovPhi r (sedQueueProcess r q s.toNNReal ω))) ∂P ≤
        ENNReal.ofReal ((driftConstA lam μ₁ μ₂ r)⁻¹ * lyapunovPhi r q) := fun n ↦ by
      let D₂ : ℕ × ℕ → ℝ := fun x ↦
        ∑' y, sedRateKernel lam μ₁ μ₂ r x y * |lyapunovPhi r y - lyapunovPhi r x|
      have hD₂_le : ∀ x, |D₂ x| ≤
          totalRate lam μ₁ μ₂ * max r 1 * (1 + (x.1 : ℝ) + (x.2 : ℝ)) := fun x ↦ by
        rw [abs_of_nonneg (tsum_nonneg fun y ↦
          mul_nonneg (sedRateKernel_nonneg hlam.le hμ₁.le hμ₂.le r x y) (abs_nonneg _))]
        refine ((summable_sedRateKernel_mul lam μ₁ μ₂ r _ x).tsum_le_tsum (fun y ↦ ?_)
          ((summable_sedRateKernel lam μ₁ μ₂ r x).mul_right
            (max r 1 * (1 + (x.1 : ℝ) + (x.2 : ℝ))))).trans ?_
        · by_cases h0 : sedRateKernel lam μ₁ μ₂ r x y = 0
          · simp [h0]
          · exact mul_le_mul_of_nonneg_left
              (abs_lyapunovPhi_sub_le hr.le (stepDist_le_one_of_sedRateKernel_ne_zero h0))
              (sedRateKernel_nonneg hlam.le hμ₁.le hμ₂.le r x y)
        · rw [tsum_mul_right, tsum_sedRateKernel, totalRate_apply, mul_assoc]
          exact mul_le_mul_of_nonneg_right (sedJumpRate_le hμ₁.le hμ₂.le x) (by positivity)
      have hN_int : Integrable (fun ω ↦ (epochCount (n : ℝ≥0) ω : ℝ)) P := by
        have hlaw := hasLaw_epochCount hlam hμ₁ hμ₂ (n : ℝ≥0)
        have hp := TauCeti.Probability.integrable_natCast_rpow_poissonMeasure
          ((totalRate lam μ₁ μ₂).toNNReal * (n : ℝ≥0)) (p := 1) zero_le_one
        simp_rw [Real.rpow_one] at hp
        rw [← hlaw.map_eq] at hp
        exact (integrable_map_measure
          (measurable_of_countable (fun k : ℕ ↦ (k : ℝ))).aestronglyMeasurable
          hlaw.aemeasurable).mp hp
      let maj (ω : SystemSample) : ℝ := (n : ℝ) * (totalRate lam μ₁ μ₂ * max r 1 *
        (1 + (q.1 : ℝ) + (q.2 : ℝ) + (epochCount (n : ℝ≥0) ω : ℝ)))
      have hmaj_int : Integrable maj P :=
        ((integrable_const (1 + (q.1 : ℝ) + (q.2 : ℝ))).add hN_int).const_mul _ |>.const_mul _
      have hdom₂ : Integrable (fun ω ↦
          ∫ s in (0 : ℝ)..(ProbabilityTheory.stopAt (n : ℝ≥0) τ ω : ℝ),
            D₂ (sedQueueProcess r q s.toNNReal ω)) P := by
        refine hmaj_int.mono'
          (measurable_intervalIntegral_sedQueueProcess r q hτ D₂ (n : ℝ≥0)).aestronglyMeasurable ?_
        filter_upwards [ae_tendsto_epochTime_atTop hlam hμ₁ hμ₂] with ω hω
        have h1 := intervalIntegral.norm_integral_le_of_norm_le_const
          (a := (0 : ℝ)) (b := (ProbabilityTheory.stopAt (n : ℝ≥0) τ ω : ℝ))
          (f := fun s ↦ D₂ (sedQueueProcess r q s.toNNReal ω))
          (C := totalRate lam μ₁ μ₂ * max r 1 *
            (1 + (q.1 : ℝ) + (q.2 : ℝ) + (epochCount (n : ℝ≥0) ω : ℝ)))
          fun s hs ↦ by
            rw [uIoc_of_le (ProbabilityTheory.stopAt (n : ℝ≥0) τ ω).coe_nonneg] at hs
            rw [Real.norm_eq_abs]
            refine (hD₂_le _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
            rw [sedQueueProcess_of_tendsto r q hω]
            have hsn : s.toNNReal ≤ (n : ℝ≥0) :=
              (Real.toNNReal_le_iff_le_coe.mpr hs.2).trans
                (ProbabilityTheory.stopAt_le (n : ℝ≥0) τ ω)
            have hsum_le := (sum_sedEpochChain_le r q (epochCount s.toNNReal ω) ω).trans
              (Nat.add_le_add_left (monotone_epochCount ω hsn) _)
            have hcast : ((sedEpochChain r q (epochCount s.toNNReal ω) ω).1 : ℝ) +
                ((sedEpochChain r q (epochCount s.toNNReal ω) ω).2 : ℝ) ≤
                (q.1 : ℝ) + (q.2 : ℝ) + (epochCount (n : ℝ≥0) ω : ℝ) := by exact_mod_cast hsum_le
            linarith
        rw [sub_zero, abs_of_nonneg (ProbabilityTheory.stopAt (n : ℝ≥0) τ ω).coe_nonneg] at h1
        dsimp only [maj]; rw [mul_comm (n : ℝ)]
        exact h1.trans (mul_le_mul_of_nonneg_left
          (by exact_mod_cast ProbabilityTheory.stopAt_le (n : ℝ≥0) τ ω) (by positivity))
      obtain ⟨_, hdyn₂⟩ := lem_dynkin hlam hμ₁ hμ₂ r q hτ (n : ℝ≥0)
        (lyapunovPhi_nonneg hr.le) hdom₂
      let S_n (ω : SystemSample) : ℝ :=
        ∫ s in (0 : ℝ)..(ProbabilityTheory.stopAt (n : ℝ≥0) τ ω : ℝ),
          Real.sqrt (lyapunovPhi r (sedQueueProcess r q s.toNNReal ω))
      have hSn_nn : ∀ ω, 0 ≤ S_n ω := fun ω ↦
        intervalIntegral.integral_nonneg (ProbabilityTheory.stopAt (n : ℝ≥0) τ ω).coe_nonneg
          fun _ _ ↦ Real.sqrt_nonneg _
      have hSn_int : Integrable S_n P := by
        let majS (ω : SystemSample) : ℝ := (n : ℝ) * (max r 1 *
          (1 + (q.1 : ℝ) + (q.2 : ℝ) + (epochCount (n : ℝ≥0) ω : ℝ)))
        have hmajS_int : Integrable majS P :=
          ((integrable_const (1 + (q.1 : ℝ) + (q.2 : ℝ))).add hN_int).const_mul _ |>.const_mul _
        refine hmajS_int.mono'
          (measurable_intervalIntegral_sedQueueProcess r q hτ
            (fun z ↦ Real.sqrt (lyapunovPhi r z)) (n : ℝ≥0)).aestronglyMeasurable ?_
        filter_upwards [ae_tendsto_epochTime_atTop hlam hμ₁ hμ₂] with ω hω
        rw [Real.norm_eq_abs, abs_of_nonneg (hSn_nn ω)]
        have h1 := intervalIntegral.norm_integral_le_of_norm_le_const
          (a := (0 : ℝ)) (b := (ProbabilityTheory.stopAt (n : ℝ≥0) τ ω : ℝ))
          (f := fun s ↦ Real.sqrt (lyapunovPhi r (sedQueueProcess r q s.toNNReal ω)))
          (C := max r 1 * (1 + (q.1 : ℝ) + (q.2 : ℝ) + (epochCount (n : ℝ≥0) ω : ℝ)))
          fun s hs ↦ by
            rw [uIoc_of_le (ProbabilityTheory.stopAt (n : ℝ≥0) τ ω).coe_nonneg] at hs
            rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
              sedQueueProcess_of_tendsto r q hω]
            let z := sedEpochChain r q (epochCount s.toNNReal ω) ω
            have hsn : s.toNNReal ≤ (n : ℝ≥0) :=
              (Real.toNNReal_le_iff_le_coe.mpr hs.2).trans
                (ProbabilityTheory.stopAt_le (n : ℝ≥0) τ ω)
            have hsum_le : (z.1 : ℝ) + (z.2 : ℝ) ≤
                (q.1 : ℝ) + (q.2 : ℝ) + (epochCount (n : ℝ≥0) ω : ℝ) := by
              exact_mod_cast (sum_sedEpochChain_le r q (epochCount s.toNNReal ω) ω).trans
                (Nat.add_le_add_left (monotone_epochCount ω hsn) _)
            have hz_le : Real.sqrt (lyapunovPhi r z) ≤
                max r 1 * (1 + (z.1 : ℝ) + (z.2 : ℝ)) := by
              rw [← Real.sqrt_sq (by positivity : 0 ≤ max r 1 * (1 + (z.1 : ℝ) + (z.2 : ℝ)))]
              refine Real.sqrt_le_sqrt ?_
              have hphi_eq : lyapunovPhi r z =
                  r * ((z.1 : ℝ) * ((z.1 : ℝ) + 1) / 2) + (z.2 : ℝ) * ((z.2 : ℝ) + 1) / 2 := rfl
              rw [hphi_eq, mul_pow]
              have hr1 : r ≤ (max r 1) ^ 2 := by
                nlinarith [le_max_left r 1, le_max_right r 1]
              have h11 : (1 : ℝ) ≤ (max r 1) ^ 2 := by nlinarith [le_max_right r 1]
              have hquad : (z.1 : ℝ) * ((z.1 : ℝ) + 1) / 2 +
                  (z.2 : ℝ) * ((z.2 : ℝ) + 1) / 2 ≤ (1 + (z.1 : ℝ) + (z.2 : ℝ)) ^ 2 := by
                nlinarith [Nat.cast_nonneg (α := ℝ) z.1, Nat.cast_nonneg (α := ℝ) z.2]
              linarith [mul_le_mul_of_nonneg_right hr1
                  (show 0 ≤ (z.1 : ℝ) * ((z.1 : ℝ) + 1) / 2 by positivity),
                mul_le_mul_of_nonneg_right h11
                  (show 0 ≤ (z.2 : ℝ) * ((z.2 : ℝ) + 1) / 2 by positivity),
                mul_le_mul_of_nonneg_left hquad (sq_nonneg (max r 1))]
            exact hz_le.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
        rw [Real.norm_eq_abs, abs_of_nonneg (hSn_nn ω), sub_zero,
          abs_of_nonneg (ProbabilityTheory.stopAt (n : ℝ≥0) τ ω).coe_nonneg] at h1
        dsimp only [majS]; rw [mul_comm (n : ℝ)]
        exact h1.trans (mul_le_mul_of_nonneg_left
          (by exact_mod_cast ProbabilityTheory.stopAt_le (n : ℝ≥0) τ ω) (by positivity))
      have hgen₂_int : Integrable (fun ω ↦
          ∫ s in (0 : ℝ)..(ProbabilityTheory.stopAt (n : ℝ≥0) τ ω : ℝ),
            sedGenerator lam μ₁ μ₂ r (lyapunovPhi r) (sedQueueProcess r q s.toNNReal ω)) P := by
        refine hdom₂.mono'
          (measurable_intervalIntegral_sedQueueProcess r q hτ _ _).aestronglyMeasurable
          (Filter.Eventually.of_forall fun ω ↦ ?_)
        refine (intervalIntegral.norm_integral_le_integral_norm
          (ProbabilityTheory.stopAt (n : ℝ≥0) τ ω).coe_nonneg).trans
          (intervalIntegral.integral_mono_on (ProbabilityTheory.stopAt (n : ℝ≥0) τ ω).coe_nonneg
            (intervalIntegrable_sedQueueProcess r q _ _ ω).norm
            (intervalIntegrable_sedQueueProcess r q D₂ _ ω) fun s _ ↦ ?_)
        rw [sedGenerator_eq_tsum]
        exact (norm_tsum_le_tsum_norm (summable_sedRateKernel_mul lam μ₁ μ₂ r _ _).norm).trans_eq
          (tsum_congr fun y ↦ by
            rw [Real.norm_eq_abs, abs_mul,
              abs_of_nonneg (sedRateKernel_nonneg hlam.le hμ₁.le hμ₂.le r _ y)])
      have hgen₂_pt : ∀ ω, ∫ s in (0 : ℝ)..(ProbabilityTheory.stopAt (n : ℝ≥0) τ ω : ℝ),
          sedGenerator lam μ₁ μ₂ r (lyapunovPhi r) (sedQueueProcess r q s.toNNReal ω) ≤
          -driftConstA lam μ₁ μ₂ r * S_n ω := fun ω ↦ by
        refine (intervalIntegral_mono_Ioo
          (intervalIntegrable_sedQueueProcess r q _ _ ω)
          ((intervalIntegrable_sedQueueProcess r q
            (fun z ↦ Real.sqrt (lyapunovPhi r z)) _ ω).const_mul (-driftConstA lam μ₁ μ₂ r))
          fun s hs ↦ ?_).trans_eq
            (intervalIntegral.integral_const_mul (-driftConstA lam μ₁ μ₂ r) _)
        have hs_lt : (s.toNNReal : WithTop ℝ≥0) < τ ω := by
          have h1 : s.toNNReal < ProbabilityTheory.stopAt (n : ℝ≥0) τ ω :=
            (Real.toNNReal_lt_toNNReal_iff (hs.1.trans hs.2)).mpr hs.2 |>.trans_eq
              Real.toNNReal_coe
          rw [ProbabilityTheory.stopAt_apply] at h1
          cases hτw : τ ω with
          | top => exact WithTop.coe_lt_top _
          | coe u =>
            rw [hτw, ← WithTop.coe_min, WithTop.untopD_coe] at h1
            exact WithTop.coe_lt_coe.mpr (h1.trans_le (min_le_right _ _))
        dsimp only [τ] at hs_lt; rw [sedEntranceTime_apply] at hs_lt
        have hnotC := notMem_of_lt_hittingAfter hs_lt zero_le
        have hdr := lem_lyap_subgeom_drift hlam hμ₁ hμ₂ hstab hr (sedQueueProcess r q s.toNNReal ω)
        rwa [ite_eq_right_iff.mpr fun hC ↦ absurd hC hnotC, add_zero] at hdr
      have h0 : 0 ≤ ∫ ω, lyapunovPhi r
          (sedQueueProcess r q (ProbabilityTheory.stopAt (n : ℝ≥0) τ ω) ω) ∂P :=
        integral_nonneg fun _ ↦ lyapunovPhi_nonneg hr.le _
      have hmono := integral_mono hgen₂_int (hSn_int.const_mul (-driftConstA lam μ₁ μ₂ r)) hgen₂_pt
      rw [integral_const_mul] at hmono
      have hle_real : ∫ ω, S_n ω ∂P ≤ (driftConstA lam μ₁ μ₂ r)⁻¹ * lyapunovPhi r q := by
        have hmul : driftConstA lam μ₁ μ₂ r * ∫ ω, S_n ω ∂P ≤ lyapunovPhi r q := by
          linarith [hdyn₂]
        exact (le_div_iff₀' ha).mpr hmul |>.trans_eq (div_eq_inv_mul _ _)
      rw [← ofReal_integral_eq_lintegral_ofReal hSn_int (Filter.Eventually.of_forall hSn_nn)]
      exact ENNReal.ofReal_le_ofReal hle_real
    let μN : Measure ℝ≥0 := Measure.map Real.toNNReal (volume.restrict (Ioi (0 : ℝ)))
    have : SigmaFinite μN := ⟨⟨{
      set := fun n ↦ Iio ((n + 1 : ℕ) : ℝ≥0)
      set_mem := fun _ ↦ mem_univ _
      finite := fun n ↦ by
        rw [Measure.map_apply measurable_real_toNNReal measurableSet_Iio,
          Measure.restrict_apply (measurable_real_toNNReal measurableSet_Iio)]
        have hsub : Real.toNNReal ⁻¹' Iio ((n + 1 : ℕ) : ℝ≥0) ∩ Ioi (0 : ℝ) ⊆
            Ioo (0 : ℝ) ((n + 1 : ℕ) : ℝ) :=
          fun u ⟨(hu1 : u.toNNReal < ((n + 1 : ℕ) : ℝ≥0)), (hu2 : 0 < u)⟩ ↦
            ⟨hu2, by
              have h := NNReal.coe_lt_coe.mpr hu1
              rwa [Real.coe_toNNReal u hu2.le, NNReal.coe_natCast] at h⟩
        exact (measure_mono hsub).trans_lt measure_Ioo_lt_top
      spanning := eq_univ_iff_forall.mpr fun x ↦ mem_iUnion.mpr
        ⟨⌊(x : ℝ)⌋₊, by exact_mod_cast Nat.lt_floor_add_one (x : ℝ)⟩ }⟩⟩
    let K : ℝ≥0 → SystemSample → ℝ≥0∞ := fun s ω ↦
      {u : ℝ≥0 | (u : ℝ) < T_C ω}.indicator (fun u ↦ ENNReal.ofReal (T_C ω - (u : ℝ))) s
    have hK_m : Measurable (Function.uncurry K) := by
      have hlt_m : MeasurableSet {p : ℝ≥0 × SystemSample | (p.1 : ℝ) < T_C p.2} :=
        measurableSet_lt (measurable_coe_nnreal_real.comp measurable_fst)
          (hTC_m.comp measurable_snd)
      have hsub_m : Measurable (fun p : ℝ≥0 × SystemSample ↦
          ENNReal.ofReal (T_C p.2 - (p.1 : ℝ))) :=
        ((hTC_m.comp measurable_snd).sub
          (measurable_coe_nnreal_real.comp measurable_fst)).ennreal_ofReal
      rw [show Function.uncurry K =
          {p : ℝ≥0 × SystemSample | (p.1 : ℝ) < T_C p.2}.indicator
            (fun p ↦ ENNReal.ofReal (T_C p.2 - (p.1 : ℝ))) from
        funext fun ⟨s, ω⟩ ↦ by by_cases h : (s : ℝ) < T_C ω <;> simp [K, h]]
      exact hsub_m.indicator hlt_m
    have hl_sq : ∫⁻ ω, ENNReal.ofReal (T_C ω ^ 2) ∂P =
        2 * ∫⁻ s, (∫⁻ ω, K s ω ∂P) ∂μN := by
      have h1 : ∀ ω, ENNReal.ofReal (T_C ω ^ 2) = 2 * ∫⁻ s, K s ω ∂μN :=
        fun ω ↦ (lintegral_ofReal_sub_on_nnreal (T_C ω) (NNReal.coe_nonneg _)).symm
      simp_rw [h1]
      rw [lintegral_const_mul 2 hK_m.lintegral_prod_left,
        lintegral_lintegral_swap hK_m.aemeasurable]
    have hslice : ∀ s : ℝ≥0, ∫⁻ ω, K s ω ∂P ≤
        ∫⁻ ω, {u : ℝ≥0 | (u : ℝ) < T_C ω}.indicator
          (fun _ ↦ ENNReal.ofReal (2 * (driftConstA lam μ₁ μ₂ r)⁻¹ *
            Real.sqrt (lyapunovPhi r (sedQueueProcess r q s ω)))) s ∂P := fun s ↦ by
      let E_s : Set SystemSample := {ω | ∀ m ≤ epochCount s ω, sedEpochChain r q m ω ∉ C}
      have hEs_f : MeasurableSet[continuousFiltration s] E_s :=
        measurableSet_forall_le_epochCount_notMem_continuousFiltration r q C le_rfl
      have hEs_m : MeasurableSet E_s := continuousFiltration.le s _ hEs_f
      let Y_s : SystemSample → ℕ × ℕ := fun ω ↦ sedEpochChain r q (epochCount s ω) ω
      have hYs_f : Measurable[continuousFiltration s] Y_s :=
        measurable_sedEpochChain_epochCount_continuousFiltration r q le_rfl
      have hae_K : K s =ᵐ[P] E_s.indicator (fun ω ↦
          ENNReal.ofReal
            (((sedEntranceTime r (Y_s ω) C (restartSample s ω)).untopD 0 : ℝ≥0) : ℝ)) := by
        filter_upwards [ae_epochDelta_pos_and_tendsto hlam hμ₁ hμ₂,
          ae_sedEntranceTime_compactSetC_ne_top hlam hμ₁ hμ₂ hstab hr q] with ω ⟨hpos, hω⟩ hfin
        obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.mp hfin
        have hlt_iff : (s : ℝ) < T_C ω ↔ ω ∈ E_s := by
          dsimp only [T_C, E_s, C]
          rw [← hu, WithTop.untopD_coe, NNReal.coe_lt_coe, ← WithTop.coe_lt_coe, hu]
          exact lt_sedEntranceTime_iff r q C s hpos hω
        by_cases h : (s : ℝ) < T_C ω
        · have hEs : ω ∈ E_s := hlt_iff.mp h
          have hlt_w : (s : WithTop ℝ≥0) < sedEntranceTime r q C ω := by
            dsimp only [C]
            rw [← hu]; exact WithTop.coe_lt_coe.mpr (by
              dsimp only [T_C, C] at h; rwa [← hu, WithTop.untopD_coe, NNReal.coe_lt_coe] at h)
          have hrest := sedEntranceTime_eq_add_restartSample r q C s hω hlt_w
          rw [sedQueueProcess_of_tendsto r q hω s] at hrest
          have hsub_eq : T_C ω - (s : ℝ) =
              (((sedEntranceTime r (Y_s ω) C (restartSample s ω)).untopD 0 : ℝ≥0) : ℝ) := by
            dsimp only [T_C, Y_s, C] at hrest ⊢
            rw [← hu] at hrest
            rw [← hu, WithTop.untopD_coe]
            cases hR : sedEntranceTime r (sedEpochChain r q (epochCount s ω) ω)
                (compactSetC lam μ₁ μ₂ r) (restartSample s ω) with
            | top => rw [hR, WithTop.add_top] at hrest; exact absurd hrest WithTop.coe_ne_top
            | coe v =>
              rw [hR, ← WithTop.coe_add] at hrest
              have huv : u = s + v := WithTop.coe_inj.mp hrest
              rw [WithTop.untopD_coe, huv, NNReal.coe_add]; ring
          dsimp only [K]
          rw [Set.indicator_of_mem (show s ∈ {u : ℝ≥0 | (u : ℝ) < T_C ω} from h),
            Set.indicator_of_mem hEs, hsub_eq]
        · have hnEs : ω ∉ E_s := mt hlt_iff.mpr h
          dsimp only [K]
          rw [Set.indicator_of_notMem (show s ∉ {u : ℝ≥0 | (u : ℝ) < T_C ω} from h),
            Set.indicator_of_notMem hnEs]
      rw [lintegral_congr_ae hae_K, lintegral_indicator hEs_m]
      let F_s (y : ℕ × ℕ) : Set SystemSample := E_s ∩ Y_s ⁻¹' {y}
      have hFs_f (y : ℕ × ℕ) : MeasurableSet[continuousFiltration s] (F_s y) :=
        hEs_f.inter (hYs_f (measurableSet_singleton y))
      have hFs_m (y : ℕ × ℕ) : MeasurableSet (F_s y) := continuousFiltration.le s _ (hFs_f y)
      have hunion_Es : E_s = ⋃ y : ℕ × ℕ, F_s y := by ext ω; simp [F_s]
      have hdisj_Fs : Pairwise fun y₁ y₂ : ℕ × ℕ ↦ Disjoint (F_s y₁) (F_s y₂) :=
        fun _ _ hne ↦ disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.2.symm.trans h2.2)
      rw [hunion_Es, lintegral_iUnion hFs_m hdisj_Fs]
      have hterm_y : (fun y : ℕ × ℕ ↦ ∫⁻ ω in F_s y,
          ENNReal.ofReal
            (((sedEntranceTime r (Y_s ω) C (restartSample s ω)).untopD 0 : ℝ≥0) : ℝ) ∂P) ≤
          fun y : ℕ × ℕ ↦ ∫⁻ ω in F_s y,
            ENNReal.ofReal (2 * (driftConstA lam μ₁ μ₂ r)⁻¹ *
              Real.sqrt (lyapunovPhi r (Y_s ω))) ∂P := fun y ↦ by
        dsimp only
        have hlhs_c : ∫⁻ ω in F_s y,
            ENNReal.ofReal
              (((sedEntranceTime r (Y_s ω) C (restartSample s ω)).untopD 0 : ℝ≥0) : ℝ) ∂P =
            ∫⁻ ω in F_s y,
              ENNReal.ofReal
                (((sedEntranceTime r y C (restartSample s ω)).untopD 0 : ℝ≥0) : ℝ) ∂P :=
          setLIntegral_congr_fun (hFs_m y) fun ω hω ↦ by rw [mem_singleton_iff.mp hω.2]
        have hrhs_c : ∫⁻ ω in F_s y,
            ENNReal.ofReal (2 * (driftConstA lam μ₁ μ₂ r)⁻¹ *
              Real.sqrt (lyapunovPhi r (Y_s ω))) ∂P =
            ∫⁻ _ in F_s y,
              ENNReal.ofReal (2 * (driftConstA lam μ₁ μ₂ r)⁻¹ *
                Real.sqrt (lyapunovPhi r y)) ∂P :=
          setLIntegral_congr_fun (hFs_m y) fun ω hω ↦ by rw [mem_singleton_iff.mp hω.2]
        have hmap : ∫⁻ ω in F_s y,
            ENNReal.ofReal
              (((sedEntranceTime r y C (restartSample s ω)).untopD 0 : ℝ≥0) : ℝ) ∂P =
            P (F_s y) * ∫⁻ ω',
              ENNReal.ofReal (((sedEntranceTime r y C ω').untopD 0 : ℝ≥0) : ℝ) ∂P := by
          rw [← lintegral_map (measurable_untopD_sedEntranceTime r y C).ennreal_ofReal
              (measurable_restartSample s),
            map_restartSample_restrict_eq hlam hμ₁ hμ₂ s (hFs_f y),
            lintegral_smul_measure, smul_eq_mul]
        rw [hlhs_c, hmap, hrhs_c, setLIntegral_const, mul_comm (ENNReal.ofReal _)]
        exact mul_le_mul_right (h1st_all y) (P (F_s y))
      refine (tsum_le_tsum hterm_y).trans ?_
      rw [← lintegral_iUnion hFs_m hdisj_Fs, ← hunion_Es, ← lintegral_indicator hEs_m]
      refine (lintegral_congr_ae ?_).le
      filter_upwards [ae_epochDelta_pos_and_tendsto hlam hμ₁ hμ₂,
        ae_sedEntranceTime_compactSetC_ne_top hlam hμ₁ hμ₂ hstab hr q] with ω ⟨hpos, hω⟩ hfin
      obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.mp hfin
      have hlt_iff : (s : ℝ) < T_C ω ↔ ω ∈ E_s := by
        dsimp only [T_C, E_s, C]
        rw [← hu, WithTop.untopD_coe, NNReal.coe_lt_coe, ← WithTop.coe_lt_coe, hu]
        exact lt_sedEntranceTime_iff r q C s hpos hω
      by_cases h : (s : ℝ) < T_C ω
      · rw [Set.indicator_of_mem (hlt_iff.mp h),
          Set.indicator_of_mem (show s ∈ {u : ℝ≥0 | (u : ℝ) < T_C ω} from h),
          sedQueueProcess_of_tendsto r q hω s]
      · rw [Set.indicator_of_notMem (mt hlt_iff.mpr h),
          Set.indicator_of_notMem (show s ∉ {u : ℝ≥0 | (u : ℝ) < T_C ω} from h)]
    let K₂ : ℝ≥0 → SystemSample → ℝ≥0∞ := fun s ω ↦
      {u : ℝ≥0 | (u : ℝ) < T_C ω}.indicator
        (fun _ ↦ ENNReal.ofReal (2 * (driftConstA lam μ₁ μ₂ r)⁻¹ *
          Real.sqrt (lyapunovPhi r (sedQueueProcess r q s ω)))) s
    have hK₂_m : Measurable (Function.uncurry K₂) := by
      have hlt_m : MeasurableSet {p : ℝ≥0 × SystemSample | (p.1 : ℝ) < T_C p.2} :=
        measurableSet_lt (measurable_coe_nnreal_real.comp measurable_fst)
          (hTC_m.comp measurable_snd)
      have hprog_all : Measurable (fun p : ℝ≥0 × SystemSample ↦
          sedQueueProcess r q p.1 p.2) := by
        have hcup : ∀ n : ℕ, Measurable (fun p : ℝ≥0 × SystemSample ↦
            sedQueueProcess r q (min p.1 (n : ℝ≥0)) p.2) := fun n ↦ by
          simp_rw [sedQueueProcess_apply]
          exact ((ProbabilityTheory.isStronglyProgressive_countableUniformizedProcess q
            measurable_epochDelta (measurable_sedEpochChain r q) (n : ℝ≥0)).mono
            (MeasurableSpace.prod_mono le_rfl
              (sedNaturalFiltration_eq r q ▸ (sedNaturalFiltration r q).le _))).measurable.comp
            (((measurable_fst.min measurable_const).subtype_mk
              (h := fun _ ↦ min_le_right _ _)).prodMk measurable_snd)
        exact measurable_of_tendsto_metrizable hcup (tendsto_pi_nhds.mpr fun ⟨s, ω⟩ ↦ by
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [Filter.Ici_mem_atTop ⌈(s : ℝ)⌉₊] with n (hn : ⌈(s : ℝ)⌉₊ ≤ n)
          have hsn : s ≤ (n : ℝ≥0) := by
            exact_mod_cast (Nat.le_ceil (s : ℝ)).trans (Nat.cast_le.mpr hn)
          simp [min_eq_left hsn])
      rw [show Function.uncurry K₂ =
          {p : ℝ≥0 × SystemSample | (p.1 : ℝ) < T_C p.2}.indicator
            (fun p ↦ ENNReal.ofReal (2 * (driftConstA lam μ₁ μ₂ r)⁻¹ *
              Real.sqrt (lyapunovPhi r (sedQueueProcess r q p.1 p.2)))) from
        funext fun ⟨s, ω⟩ ↦ by by_cases h : (s : ℝ) < T_C ω <;> simp [K₂, h]]
      exact ((measurable_of_countable fun z ↦
        ENNReal.ofReal (2 * (driftConstA lam μ₁ μ₂ r)⁻¹ *
          Real.sqrt (lyapunovPhi r z))).comp hprog_all).indicator hlt_m
    have hl_bound : ∫⁻ ω, ENNReal.ofReal (T_C ω ^ 2) ∂P ≤
        ENNReal.ofReal (4 * (driftConstA lam μ₁ μ₂ r)⁻¹ ^ 2 * lyapunovPhi r q) := by
      rw [hl_sq]
      refine (mul_le_mul_right (lintegral_mono hslice) 2).trans ?_
      change 2 * ∫⁻ s, (∫⁻ ω, K₂ s ω ∂P) ∂μN ≤ _
      rw [lintegral_lintegral_swap hK₂_m.aemeasurable]
      let Gn (n : ℕ) (ω : SystemSample) : ℝ≥0∞ :=
        ENNReal.ofReal (2 * (driftConstA lam μ₁ μ₂ r)⁻¹) *
          ENNReal.ofReal (∫ v in (0 : ℝ)..(ProbabilityTheory.stopAt (n : ℝ≥0) τ ω : ℝ),
            Real.sqrt (lyapunovPhi r (sedQueueProcess r q v.toNNReal ω)))
      have hGn_m (n : ℕ) : Measurable (Gn n) :=
        ((measurable_intervalIntegral_sedQueueProcess r q hτ
          (fun z ↦ Real.sqrt (lyapunovPhi r z)) (n : ℝ≥0)).ennreal_ofReal).const_mul _
      have hGn_mono : Monotone Gn := fun i j hij ω ↦
        mul_le_mul_right (ENNReal.ofReal_le_ofReal <| by
          have hle_ij : ProbabilityTheory.stopAt (i : ℝ≥0) τ ω ≤
              ProbabilityTheory.stopAt (j : ℝ≥0) τ ω := by
            rw [ProbabilityTheory.stopAt_apply, ProbabilityTheory.stopAt_apply]
            cases τ ω with
            | top =>
              rw [min_top_right, min_top_right, WithTop.untopD_coe, WithTop.untopD_coe]
              exact_mod_cast hij
            | coe s =>
              rw [← WithTop.coe_min, ← WithTop.coe_min, WithTop.untopD_coe, WithTop.untopD_coe]
              exact min_le_min_right s (by exact_mod_cast hij)
          exact intervalIntegral.integral_mono_interval le_rfl
            (ProbabilityTheory.stopAt (i : ℝ≥0) τ ω).coe_nonneg
            (NNReal.coe_le_coe.mpr hle_ij)
            (Filter.Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _)
            (intervalIntegrable_sedQueueProcess r q
              (fun z ↦ Real.sqrt (lyapunovPhi r z)) _ ω)) _
      have hK₂_le_sup : ∀ᵐ ω ∂P, ∫⁻ s, K₂ s ω ∂μN ≤ ⨆ n : ℕ, Gn n ω := by
        filter_upwards [ae_sedEntranceTime_compactSetC_ne_top hlam hμ₁ hμ₂ hstab hr q] with ω hfin
        obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.mp hfin
        have hTC_eq : T_C ω = (u : ℝ) := by dsimp [T_C, C]; rw [← hu, WithTop.untopD_coe]
        refine le_iSup_of_le ⌈(u : ℝ)⌉₊ ?_
        have hun : u ≤ (⌈(u : ℝ)⌉₊ : ℝ≥0) := by exact_mod_cast Nat.le_ceil (u : ℝ)
        have hstop_eq : ProbabilityTheory.stopAt (⌈(u : ℝ)⌉₊ : ℝ≥0) τ ω = u := by
          dsimp only [τ, C]
          rw [ProbabilityTheory.stopAt_apply, ← hu, ← WithTop.coe_min, WithTop.untopD_coe,
            min_eq_right hun]
        have hm_ind : Measurable (fun s : ℝ≥0 ↦ K₂ s ω) :=
          hK₂_m.comp (measurable_id.prodMk measurable_const)
        dsimp only [μN]
        rw [lintegral_map hm_ind measurable_real_toNNReal]
        have hcongr : ∀ v ∈ Ioi (0 : ℝ), K₂ v.toNNReal ω =
            (Ioo (0 : ℝ) (u : ℝ)).indicator (fun w ↦ ENNReal.ofReal
              (2 * (driftConstA lam μ₁ μ₂ r)⁻¹ *
                Real.sqrt (lyapunovPhi r (sedQueueProcess r q w.toNNReal ω)))) v :=
          fun v (hv : 0 < v) ↦ by
            have hcoe : (v.toNNReal : ℝ) = v := Real.coe_toNNReal v hv.le
            by_cases hvu : v < (u : ℝ)
            · dsimp only [K₂]
              rw [Set.indicator_of_mem (show v.toNNReal ∈ {w : ℝ≥0 | (w : ℝ) < T_C ω} by
                  change (v.toNNReal : ℝ) < T_C ω; rwa [hcoe, hTC_eq]),
                Set.indicator_of_mem (show v ∈ Ioo (0 : ℝ) (u : ℝ) from ⟨hv, hvu⟩)]
            · dsimp only [K₂]
              rw [Set.indicator_of_notMem (show v.toNNReal ∉ {w : ℝ≥0 | (w : ℝ) < T_C ω} by
                  change ¬ (v.toNNReal : ℝ) < T_C ω; rwa [hcoe, hTC_eq]),
                Set.indicator_of_notMem (show v ∉ Ioo (0 : ℝ) (u : ℝ) from fun h ↦ hvu h.2)]
        rw [setLIntegral_congr_fun measurableSet_Ioi hcongr,
          lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
          show Ioo (0 : ℝ) (u : ℝ) ∩ Ioi 0 = Ioo 0 (u : ℝ) from
            inter_eq_left.mpr Ioo_subset_Ioi_self]
        have hint_u : IntegrableOn (fun w : ℝ ↦
            Real.sqrt (lyapunovPhi r (sedQueueProcess r q w.toNNReal ω)))
              (Ioo 0 (u : ℝ)) volume :=
          (intervalIntegrable_sedQueueProcess r q
            (fun z ↦ Real.sqrt (lyapunovPhi r z)) u ω).1.mono_set Ioo_subset_Ioc_self
        have hmul_c : ∀ w : ℝ, ENNReal.ofReal (2 * (driftConstA lam μ₁ μ₂ r)⁻¹ *
            Real.sqrt (lyapunovPhi r (sedQueueProcess r q w.toNNReal ω))) =
            ENNReal.ofReal (2 * (driftConstA lam μ₁ μ₂ r)⁻¹) *
              ENNReal.ofReal (Real.sqrt (lyapunovPhi r (sedQueueProcess r q w.toNNReal ω))) :=
          fun _ ↦ ENNReal.ofReal_mul (by positivity)
        simp_rw [hmul_c]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ← ofReal_integral_eq_lintegral_ofReal hint_u
            ((ae_restrict_iff' measurableSet_Ioo).mpr
              (Filter.Eventually.of_forall fun _ _ ↦ Real.sqrt_nonneg _)),
          Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le u.coe_nonneg]
        dsimp only [Gn]; rw [hstop_eq]
      have hsup_bound : ∫⁻ ω, (⨆ n : ℕ, Gn n ω) ∂P ≤
          ENNReal.ofReal (2 * (driftConstA lam μ₁ μ₂ r)⁻¹) *
            ENNReal.ofReal ((driftConstA lam μ₁ μ₂ r)⁻¹ * lyapunovPhi r q) := by
        rw [lintegral_iSup hGn_m hGn_mono]
        refine iSup_le fun n ↦ ?_
        dsimp only [Gn]
        rw [lintegral_const_mul _ (measurable_intervalIntegral_sedQueueProcess r q hτ
          (fun z ↦ Real.sqrt (lyapunovPhi r z)) (n : ℝ≥0)).ennreal_ofReal]
        exact mul_le_mul_right (hsqrt_int_le n) _
      refine (mul_le_mul_right ((lintegral_mono_ae hK₂_le_sup).trans hsup_bound) 2).trans ?_
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul zero_le_two]
      exact ENNReal.ofReal_le_ofReal (by ring_nf; exact le_rfl)
    have hTC_sq_int : Integrable (fun ω ↦ T_C ω ^ 2) P :=
      ⟨(hTC_m.pow_const 2).aestronglyMeasurable, by
        rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
        exact hl_bound.trans_lt ENNReal.ofReal_lt_top⟩
    refine ⟨hTC_int, hTC_sq_int, hTC_1st, ?_⟩
    rw [← ofReal_integral_eq_lintegral_ofReal hTC_sq_int
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)] at hl_bound
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity)
      (lyapunovPhi_nonneg hr.le q))).mp hl_bound

/-! ### 3. Irreducibility, positive recurrence, and stationary distribution -/

private lemma sedRateKernel_eq (lam μ₁ μ₂ r : ℝ) (q q' : ℕ × ℕ) :
    sedRateKernel lam μ₁ μ₂ r q q' =
      if r ≤ ((q.2 : ℝ) + 1) / ((q.1 : ℝ) + 1) ∧ q' = (q.1 + 1, q.2) then lam
      else if ((q.2 : ℝ) + 1) / ((q.1 : ℝ) + 1) < r ∧ q' = (q.1, q.2 + 1) then lam
      else if 0 < q.1 ∧ q' = (q.1 - 1, q.2) then μ₁
      else if 0 < q.2 ∧ q' = (q.1, q.2 - 1) then μ₂ else 0 := rfl

private lemma reaches_serviceOne {lam μ₁ μ₂ r : ℝ} (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (x y : ℕ) : (sedUniformizedKernel lam μ₁ μ₂ r).Reaches (x + 1, y) (x, y) := by
  refine ProbabilityTheory.Kernel.reaches_of_pos ?_
  rw [sedUniformizedKernel_apply_singleton hlam hμ₁ hμ₂ r,
    ite_eq_right_iff.mpr fun h ↦ absurd (Prod.mk.inj h).1 (by omega), ENNReal.ofReal_pos]
  refine div_pos ?_ (totalRate_pos hlam hμ₁ hμ₂)
  rw [sedRateKernel_eq,
    ite_eq_right_iff.mpr fun h ↦ absurd (Prod.mk.inj h.2).1 (by omega),
    ite_eq_right_iff.mpr fun h ↦ absurd (Prod.mk.inj h.2).2 (by omega),
    ite_eq_left_iff.mpr fun h ↦ absurd ⟨Nat.succ_pos x, by simp⟩ h]
  exact hμ₁

private lemma reaches_serviceTwo {lam μ₁ μ₂ r : ℝ} (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (x y : ℕ) : (sedUniformizedKernel lam μ₁ μ₂ r).Reaches (x, y + 1) (x, y) := by
  refine ProbabilityTheory.Kernel.reaches_of_pos ?_
  rw [sedUniformizedKernel_apply_singleton hlam hμ₁ hμ₂ r,
    ite_eq_right_iff.mpr fun h ↦ absurd (Prod.mk.inj h).2 (by omega), ENNReal.ofReal_pos]
  refine div_pos ?_ (totalRate_pos hlam hμ₁ hμ₂)
  rw [sedRateKernel_eq,
    ite_eq_right_iff.mpr fun h ↦ absurd (Prod.mk.inj h.2).1 (by omega),
    ite_eq_right_iff.mpr fun h ↦ absurd (Prod.mk.inj h.2).2 (by omega),
    ite_eq_right_iff.mpr fun h ↦ absurd (Prod.mk.inj h.2).2 (by omega),
    ite_eq_left_iff.mpr fun h ↦ absurd ⟨Nat.succ_pos y, by simp⟩ h]
  exact hμ₂

private lemma reaches_arrival_one {lam μ₁ μ₂ r : ℝ} (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    {x y : ℕ} (hdec : r ≤ ((y : ℝ) + 1) / ((x : ℝ) + 1)) :
    (sedUniformizedKernel lam μ₁ μ₂ r).Reaches (x, y) (x + 1, y) := by
  refine ProbabilityTheory.Kernel.reaches_of_pos ?_
  rw [sedUniformizedKernel_apply_singleton hlam hμ₁ hμ₂ r,
    ite_eq_right_iff.mpr fun h ↦ absurd (Prod.mk.inj h).1 (by omega), ENNReal.ofReal_pos]
  exact div_pos (by simp [sedRateKernel_eq, hdec, hlam]) (totalRate_pos hlam hμ₁ hμ₂)

private lemma reaches_arrival_two {lam μ₁ μ₂ r : ℝ} (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    {x y : ℕ} (hdec : ((y : ℝ) + 1) / ((x : ℝ) + 1) < r) :
    (sedUniformizedKernel lam μ₁ μ₂ r).Reaches (x, y) (x, y + 1) := by
  refine ProbabilityTheory.Kernel.reaches_of_pos ?_
  rw [sedUniformizedKernel_apply_singleton hlam hμ₁ hμ₂ r,
    ite_eq_right_iff.mpr fun h ↦ absurd (Prod.mk.inj h).2 (by omega), ENNReal.ofReal_pos]
  exact div_pos (by simp [sedRateKernel_eq, hdec, not_le.mpr hdec, hlam])
    (totalRate_pos hlam hμ₁ hμ₂)

private lemma reaches_drain_two {lam μ₁ μ₂ r : ℝ} (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (x y : ℕ) : (sedUniformizedKernel lam μ₁ μ₂ r).Reaches (x, y) (x, 0) := by
  induction y with
  | zero => exact ProbabilityTheory.Kernel.Reaches.refl _
  | succ y ih => exact (reaches_serviceTwo hlam hμ₁ hμ₂ x y).trans ih

private lemma reaches_drain_one {lam μ₁ μ₂ r : ℝ} (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    {a x : ℕ} (hax : a ≤ x) (b : ℕ) :
    (sedUniformizedKernel lam μ₁ μ₂ r).Reaches (x, b) (a, b) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hax
  clear hax
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.add_succ]
    exact (reaches_serviceOne hlam hμ₁ hμ₂ (a + d) b).trans ih

/-- Under positive rates $\lambda, \mu_1, \mu_2 > 0$ and $r > 0$, `sedUniformizedKernel` is
irreducible with respect to counting measure on $\mathbb{N}^2$. -/
theorem sedUniformizedKernel_isIrreducible {lam μ₁ μ₂ r : ℝ} (hlam : 0 < lam) (hμ₁ : 0 < μ₁)
    (hμ₂ : 0 < μ₂) (hr : 0 < r) :
    (sedUniformizedKernel lam μ₁ μ₂ r).IsIrreducible Measure.count := by
  rw [ProbabilityTheory.Kernel.isIrreducible_count_iff_forall_reaches]
  intro ⟨x, y⟩ ⟨a, b⟩
  have h_to_zero : (sedUniformizedKernel lam μ₁ μ₂ r).Reaches (x, y) (0, 0) :=
    (reaches_drain_two hlam hμ₁ hμ₂ x y).trans (reaches_drain_one hlam hμ₁ hμ₂ (Nat.zero_le x) 0)
  have h_step_k : ∀ k : ℕ, (sedUniformizedKernel lam μ₁ μ₂ r).Reaches (k, 0) (k + 1, 0) :=
    fun k ↦ by
      let M := ⌊r * ((k : ℝ) + 1)⌋₊
      have hdown : ∀ d : ℕ, d ≤ M →
          (sedUniformizedKernel lam μ₁ μ₂ r).Reaches (k, M - d) (k + 1, 0) := by
        intro d; induction d with
        | zero =>
          intro _
          rw [Nat.sub_zero]
          have hge : r ≤ ((M : ℝ) + 1) / ((k : ℝ) + 1) := by
            rw [le_div_iff₀ (by positivity)]
            exact (Nat.lt_floor_add_one (r * ((k : ℝ) + 1))).le
          exact (reaches_arrival_one hlam hμ₁ hμ₂ hge).trans (reaches_drain_two hlam hμ₁ hμ₂ _ _)
        | succ d ih =>
          intro hd
          by_cases hdec : r ≤ (((M - (d + 1) : ℕ) : ℝ) + 1) / ((k : ℝ) + 1)
          · exact (reaches_arrival_one hlam hμ₁ hμ₂ hdec).trans
              (reaches_drain_two hlam hμ₁ hμ₂ _ _)
          · have hsub : M - (d + 1) + 1 = M - d := by omega
            have harr := reaches_arrival_two hlam hμ₁ hμ₂ (not_le.mp hdec)
            rw [hsub] at harr
            exact harr.trans (ih (Nat.le_of_succ_le hd))
      simpa using hdown M le_rfl
  have h_zero_to_N : ∀ N : ℕ, (sedUniformizedKernel lam μ₁ μ₂ r).Reaches (0, 0) (N, 0) := by
    intro N; induction N with
    | zero => exact ProbabilityTheory.Kernel.Reaches.refl _
    | succ N ih => exact ih.trans (h_step_k N)
  let N := max a (⌊(b : ℝ) / r⌋₊ + 1)
  have hN_b : ∀ j ≤ b, (sedUniformizedKernel lam μ₁ μ₂ r).Reaches (N, 0) (N, j) := by
    intro j; induction j with
    | zero => intro _; exact ProbabilityTheory.Kernel.Reaches.refl _
    | succ j ih =>
      intro hjb
      refine (ih (Nat.le_of_succ_le hjb)).trans (reaches_arrival_two hlam hμ₁ hμ₂ ?_)
      rw [div_lt_iff₀ (by positivity)]
      have hfloor : (b : ℝ) / r < (N : ℝ) :=
        (Nat.lt_floor_add_one ((b : ℝ) / r)).trans_le (by
          exact_mod_cast le_max_right a (⌊(b : ℝ) / r⌋₊ + 1))
      have hb_lt : (b : ℝ) < r * (N : ℝ) := (div_lt_iff₀' hr).mp hfloor
      have hj_le : (j : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hjb
      linarith
  exact h_to_zero.trans ((h_zero_to_N N).trans
    ((hN_b b le_rfl).trans (reaches_drain_one hlam hμ₁ hμ₂ (le_max_left _ _) b)))

/-- Under positive rates $\lambda, \mu_1, \mu_2 > 0$, subcritical load $\lambda < \mu_1 + \mu_2$,
and $r > 0$, `sedUniformizedKernel lam μ₁ μ₂ r` is positive recurrent at every queue state and
admits a unique stationary probability measure. -/
theorem cor_stab_cond {lam μ₁ μ₂ r : ℝ} (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (hstab : lam < μ₁ + μ₂) (hr : 0 < r) :
    (∀ q : ℕ × ℕ, (sedUniformizedKernel lam μ₁ μ₂ r).IsPositiveRecurrent q) ∧
      (∃! π : Measure (ℕ × ℕ), IsProbabilityMeasure π ∧
        (sedUniformizedKernel lam μ₁ μ₂ r).Invariant π) := by
  have : (sedUniformizedKernel lam μ₁ μ₂ r).IsIrreducible Measure.count :=
    sedUniformizedKernel_isIrreducible hlam hμ₁ hμ₂ hr
  let A := compactSetC lam μ₁ μ₂ r
  let V : ℕ × ℕ → ℝ := fun q ↦ Real.sqrt (lyapunovPhi r q)
  let ε : ℝ := driftConstA lam μ₁ μ₂ r / (2 * totalRate lam μ₁ μ₂)
  have hΛ : 0 < totalRate lam μ₁ μ₂ := totalRate_pos hlam hμ₁ hμ₂
  have hε : 0 < ε := div_pos (driftConstA_pos hμ₁ hμ₂ hstab hr) (mul_pos zero_lt_two hΛ)
  have hAne : A.Nonempty := ⟨(0, 0), zero_mem_compactSetC hlam hμ₁ hμ₂ hstab⟩
  have hV0 : ∀ q, 0 ≤ V q := fun _ ↦ Real.sqrt_nonneg _
  have hdrift : ∀ q ∉ A,
      Summable (fun q' ↦ (sedUniformizedKernel lam μ₁ μ₂ r q).real {q'} * V q') ∧
        ε + ∑' q', (sedUniformizedKernel lam μ₁ μ₂ r q).real {q'} * V q' ≤ V q := fun q hq ↦ by
    obtain ⟨hs, heq⟩ := tsum_sedUniformizedKernel_real_mul hlam hμ₁ hμ₂ r V q
    refine ⟨hs, ?_⟩
    rw [heq]
    have hgen := sedGenerator_sqrt_lyapunovPhi_le hlam hμ₁ hμ₂ hstab hr hq
    have hdiv : sedGenerator lam μ₁ μ₂ r V q / totalRate lam μ₁ μ₂ ≤ -ε := by
      dsimp only [ε]
      exact (div_le_div_of_nonneg_right hgen hΛ.le).trans_eq (by field_simp)
    linarith
  have hbound : ∀ a ∈ A,
      Summable (fun q' ↦ (sedUniformizedKernel lam μ₁ μ₂ r a).real {q'} * V q') :=
    fun a _ ↦ (tsum_sedUniformizedKernel_real_mul hlam hμ₁ hμ₂ r V a).1
  exact ⟨ProbabilityTheory.Kernel.isPositiveRecurrent_of_foster_real
      (sedUniformizedKernel lam μ₁ μ₂ r) A (finite_compactSetC hr) hAne ε hε V hV0 hdrift hbound,
    ProbabilityTheory.Kernel.existsUnique_invariant_probabilityMeasure_of_foster_real
      (sedUniformizedKernel lam μ₁ μ₂ r) A (finite_compactSetC hr) hAne ε hε V hV0 hdrift hbound⟩

end Papers.arxiv_2609_06881

end
