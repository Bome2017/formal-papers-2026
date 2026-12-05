module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enoch Hyunwook Kang, "Demystifying the
   Unreasonable Effectiveness of Greedy Alignment Methods", arXiv:2604.17207,
   https://arxiv.org/abs/2604.17207. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_17207.ExamplesAndFoundations

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Cover

/-!
# Selector Stability, Regret Isolation, and Population Loss Gaps (`arXiv:2604.17207`)

This module proves the structural regret and loss-gap lemmas of Section 4 and Appendix D of
Enoch Hyunwook Kang, *Demystifying the Unreasonable Effectiveness of Greedy Alignment Methods*
(`arXiv:2604.17207`):

* `regret_vs_disagreement`: Lemma `lem:np_regret_vs_disagreement` (`main.tex:1826-1906`),
  two-sided comparison between one-step regret `G_p(R_q)` and selector disagreement mass
  `d₀ {a_q ≠ a_p}`.
* `local_stability_selector`: Lemma `lem:np_local_stability_selector` (`main.tex:1908-1984`),
  local `d₀`-a.s. constancy of `a_R` inside radius `Δ_min^P / 2`.
* `automatic_positive_regret_isolation`: Lemma `prop:np_automatic_positive_regret_isolation`
  (`main.tex:709-719, 1988-2089`), positive temperature-zero regret is isolated away from `0`.
* `continuity_regret_and_risk_maps`: Lemma `lem:np_continuity_maps` (`main.tex:2129-2200`),
  continuity of `(R⋆, R) ↦ G_{R⋆}(R)` and `(R⋆, R) ↦ L_{R⋆}(R) - L_{R⋆}(R⋆)` on `F_P^2`.
* `zero_loss_implies_zero_regret`: Lemma `lem:np_zero_loss_implies_zero_regret`
  (`main.tex:721-737, 2255-2415`), zero excess population loss identifies the reward on `S_x`
  `d₀`-a.e. and forces zero temperature-zero regret.
* `automatic_fixed_scale_gap`: Lemma `lem:np_automatic_fixed_scale_gap`
  (`main.tex:739-752, 2418-2475`), compactness and continuity convert any fixed positive regret
  threshold `ε₀ > 0` into a uniform positive population-loss gap `γ_{P, ε₀} > 0`.
-/

public section

namespace Papers.arxiv_2604_17207

open MeasureTheory ProbabilityTheory Finset Set TopologicalSpace
open PaperLib.InformationTheory PaperLib.MeasureTheory
open scoped ENNReal NNReal Topology

section StructuralLemmas

variable {X A P_idx : Type*} [MeasurableSpace X] [MetricSpace A] [SeparableSpace A]
  [MeasurableSpace A] [BorelSpace A]

/-- Measurability of the disagreement set `{x | a₁ x ≠ a₂ x}` for measurable `a₁, a₂ : X → A`
into a separable metric space. -/
theorem measurableSet_disagreement {a₁ a₂ : X → A} (h₁ : Measurable a₁) (h₂ : Measurable a₂) :
    MeasurableSet {x : X | a₁ x ≠ a₂ x} := by
  have hdiag : IsClosed (Set.diagonal A) := isClosed_diagonal
  have hcomp : MeasurableSet (Set.diagonal A)ᶜ := hdiag.isOpen_compl.measurableSet
  exact (h₁.prodMk h₂) hcomp

omit [SeparableSpace A] [BorelSpace A] in
/-- Integrability of `x ↦ R_p(x, a_p(x)) - R_p(x, a_R(x))` for bounded rewards and measurable
selectors. -/
theorem integrable_regret_integrand {d₀ : Measure X} [IsProbabilityMeasure d₀]
    {π₀ : Kernel X A} {Rstar : BoundedReward π₀} {aStar aR : X → A}
    (haStar_meas : Measurable aStar) (haR_meas : Measurable aR)
    (haStar_supp : ∀ x, aStar x ∈ supportAt π₀ x) (haR_supp : ∀ x, aR x ∈ supportAt π₀ x) :
    Integrable (fun x ↦ Rstar (x, aStar x) - Rstar (x, aR x)) d₀ := by
  have hmeas : Measurable (fun x ↦ Rstar (x, aStar x) - Rstar (x, aR x)) :=
    (Rstar.measurable_toFun.comp (measurable_id.prodMk haStar_meas)).sub
      (Rstar.measurable_toFun.comp (measurable_id.prodMk haR_meas))
  refine Integrable.of_bound hmeas.aestronglyMeasurable (2 * suppNorm Rstar) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs]
  have h1 := abs_apply_le_suppNorm Rstar (haStar_supp x)
  have h2 := abs_apply_le_suppNorm Rstar (haR_supp x)
  exact (abs_sub _ _).trans (by linarith)

omit [SeparableSpace A] [BorelSpace A] in
/-- One-step regret is bounded between `0` and `Δ_max^P`. -/
theorem oneStepRegret_bounds {d₀ : Measure X} [IsProbabilityMeasure d₀]
    {π₀ : Kernel X A} {sel : (X × A → ℝ) → X → A}
    {P : Set P_idx} {R : P_idx → BoundedReward π₀}
    (hC1 : CompactContinuousRewardClass d₀ π₀ (R '' P))
    (hsel : IsSupportArgMaxSelector π₀ (R '' P) sel)
    {p : P_idx} (hp : p ∈ P) {R' : BoundedReward π₀}
    (hR'_meas : Measurable (sel R')) (hR'_supp : ∀ x, sel R' x ∈ supportAt π₀ x) :
    0 ≤ oneStepRegret d₀ sel (R p) R' ∧
      oneStepRegret d₀ sel (R p) R' ≤ maxRewardGap sel P R := by
  have hmem_p : R p ∈ R '' P := ⟨p, hp, rfl⟩
  have harg : ∀ x, sel (R p) x ∈ supportAt π₀ x ∧
      ∀ b ∈ supportAt π₀ x, R p (x, b) ≤ R p (x, sel (R p) x) := fun x ↦
    (mem_argMaxSet_iff _ _ _).mp (hsel.mem_argMax (R p) hmem_p x)
  have hint := integrable_regret_integrand (d₀ := d₀) (Rstar := R p)
    (hsel.measurable_mem (R p) hmem_p) hR'_meas (fun x ↦ (harg x).1) hR'_supp
  rw [oneStepRegret_eq_integral]
  constructor
  · refine integral_nonneg fun x ↦ ?_
    exact sub_nonneg.mpr ((harg x).2 (sel R' x) (hR'_supp x))
  · calc ∫ x, (R p (x, sel (R p) x) - R p (x, sel R' x)) ∂d₀
        ≤ ∫ _x, maxRewardGap sel P R ∂d₀ := by
          refine integral_mono hint (integrable_const _) fun x ↦ ?_
          exact sub_le_maxRewardGap hC1 hsel hp x (hR'_supp x)
      _ = maxRewardGap sel P R := by simp [integral_const]

/-- Lemma `lem:np_regret_vs_disagreement` (`main.tex:1826-1906`): under `(C1)`–`(C2)`, expected
one-step temperature-zero regret satisfies
`Δ_min^P * d₀ {a_q ≠ a_p} ≤ G_p(R_q) ≤ Δ_max^P * d₀ {a_q ≠ a_p}`. -/
theorem regret_vs_disagreement {d₀ : Measure X} [IsProbabilityMeasure d₀]
    {π₀ : Kernel X A} {sel : (X × A → ℝ) → X → A}
    {P : Set P_idx} {R : P_idx → BoundedReward π₀} {Δmin : ℝ}
    (hC1 : CompactContinuousRewardClass d₀ π₀ (R '' P))
    (hC2 : HasRewardGap d₀ π₀ sel P R Δmin)
    (hsel : IsSupportArgMaxSelector π₀ (R '' P) sel)
    {p q : P_idx} (hp : p ∈ P) (hq : q ∈ P) :
    Δmin * d₀.real {x | sel (R q) x ≠ sel (R p) x} ≤ oneStepRegret d₀ sel (R p) (R q) ∧
      oneStepRegret d₀ sel (R p) (R q) ≤
        maxRewardGap sel P R * d₀.real {x | sel (R q) x ≠ sel (R p) x} := by
  have hmem_p : R p ∈ R '' P := ⟨p, hp, rfl⟩
  have hmem_q : R q ∈ R '' P := ⟨q, hq, rfl⟩
  have harg_p : ∀ x, sel (R p) x ∈ supportAt π₀ x ∧
      ∀ b ∈ supportAt π₀ x, R p (x, b) ≤ R p (x, sel (R p) x) := fun x ↦
    (mem_argMaxSet_iff _ _ _).mp (hsel.mem_argMax (R p) hmem_p x)
  have harg_q : ∀ x, sel (R q) x ∈ supportAt π₀ x ∧
      ∀ b ∈ supportAt π₀ x, R q (x, b) ≤ R q (x, sel (R q) x) := fun x ↦
    (mem_argMaxSet_iff _ _ _).mp (hsel.mem_argMax (R q) hmem_q x)
  have hE : MeasurableSet {x | sel (R q) x ≠ sel (R p) x} :=
    measurableSet_disagreement (hsel.measurable_mem (R q) hmem_q) (hsel.measurable_mem (R p) hmem_p)
  have hint := integrable_regret_integrand (d₀ := d₀) (Rstar := R p)
    (hsel.measurable_mem (R p) hmem_p) (hsel.measurable_mem (R q) hmem_q)
    (fun x ↦ (harg_p x).1) (fun x ↦ (harg_q x).1)
  have hind_low : Integrable ({x | sel (R q) x ≠ sel (R p) x}.indicator fun _ ↦ Δmin) d₀ :=
    (integrable_const Δmin).indicator hE
  have hind_high :
      Integrable ({x | sel (R q) x ≠ sel (R p) x}.indicator fun _ ↦ maxRewardGap sel P R) d₀ :=
    (integrable_const (maxRewardGap sel P R)).indicator hE
  rw [oneStepRegret_eq_integral]
  constructor
  · have hlow_ae : ({x | sel (R q) x ≠ sel (R p) x}.indicator fun _ ↦ Δmin) ≤ᵐ[d₀]
        fun x ↦ R p (x, sel (R p) x) - R p (x, sel (R q) x) := by
      filter_upwards [hC2.gap_ae p hp] with x hx
      by_cases hne : sel (R q) x ≠ sel (R p) x
      · rw [Set.indicator_of_mem (show x ∈ {x | sel (R q) x ≠ sel (R p) x} from hne)]
        exact hx (sel (R q) x) (harg_q x).1 hne
      · push Not at hne
        rw [Set.indicator_of_notMem
          (show x ∉ {x | sel (R q) x ≠ sel (R p) x} from not_not.mpr hne), hne, sub_self]
    calc Δmin * d₀.real {x | sel (R q) x ≠ sel (R p) x}
        = ∫ x, ({x | sel (R q) x ≠ sel (R p) x}.indicator fun _ ↦ Δmin) x ∂d₀ := by
          rw [integral_indicator_const _ hE, smul_eq_mul, mul_comm]
      _ ≤ ∫ x, (R p (x, sel (R p) x) - R p (x, sel (R q) x)) ∂d₀ :=
          integral_mono_ae hind_low hint hlow_ae
  · have hhigh_ae : (fun x ↦ R p (x, sel (R p) x) - R p (x, sel (R q) x)) ≤ᵐ[d₀]
        ({x | sel (R q) x ≠ sel (R p) x}.indicator fun _ ↦ maxRewardGap sel P R) := by
      refine ae_of_all _ fun x ↦ ?_
      by_cases hne : sel (R q) x ≠ sel (R p) x
      · rw [Set.indicator_of_mem (show x ∈ {x | sel (R q) x ≠ sel (R p) x} from hne)]
        exact sub_le_maxRewardGap hC1 hsel hp x (harg_q x).1
      · push Not at hne
        dsimp only
        rw [Set.indicator_of_notMem
          (show x ∉ {x | sel (R q) x ≠ sel (R p) x} from not_not.mpr hne), hne, sub_self]
    calc ∫ x, (R p (x, sel (R p) x) - R p (x, sel (R q) x)) ∂d₀
        ≤ ∫ x, ({x | sel (R q) x ≠ sel (R p) x}.indicator fun _ ↦ maxRewardGap sel P R) x ∂d₀ :=
          integral_mono_ae hint hind_high hhigh_ae
      _ = maxRewardGap sel P R * d₀.real {x | sel (R q) x ≠ sel (R p) x} := by
          rw [integral_indicator_const _ hE, smul_eq_mul, mul_comm]

omit [SeparableSpace A] [BorelSpace A] in
/-- Lemma `lem:np_local_stability_selector` (`main.tex:1908-1984`): under `(C2)`, if
`‖R_q - R_p‖_{∞, supp(π₀)} < Δ_min^P / 2`, then `a_q(X) = a_p(X)` `d₀`-a.s. -/
theorem local_stability_selector {d₀ : Measure X}
    {π₀ : Kernel X A} {sel : (X × A → ℝ) → X → A}
    {P : Set P_idx} {R : P_idx → BoundedReward π₀} {Δmin : ℝ}
    (hC2 : HasRewardGap d₀ π₀ sel P R Δmin)
    (hsel : IsSupportArgMaxSelector π₀ (R '' P) sel)
    {p q : P_idx} (hp : p ∈ P) (hq : q ∈ P) (hdist : dist (R q) (R p) < Δmin / 2) :
    sel (R q) =ᵐ[d₀] sel (R p) := by
  have hmem_p : R p ∈ R '' P := ⟨p, hp, rfl⟩
  have hmem_q : R q ∈ R '' P := ⟨q, hq, rfl⟩
  filter_upwards [hC2.gap_ae p hp] with x hx
  by_contra hne
  have harg_q := (mem_argMaxSet_iff _ _ _).mp (hsel.mem_argMax (R q) hmem_q x)
  have harg_p := (mem_argMaxSet_iff _ _ _).mp (hsel.mem_argMax (R p) hmem_p x)
  have haq_mem : sel (R q) x ∈ supportAt π₀ x := harg_q.1
  have hap_mem : sel (R p) x ∈ supportAt π₀ x := harg_p.1
  have hq_opt : R q (x, sel (R p) x) ≤ R q (x, sel (R q) x) := harg_q.2 (sel (R p) x) hap_mem
  have hp_gap : Δmin ≤ R p (x, sel (R p) x) - R p (x, sel (R q) x) :=
    hx (sel (R q) x) haq_mem hne
  have hdiff_q : |R q (x, sel (R q) x) - R p (x, sel (R q) x)| ≤ dist (R q) (R p) :=
    abs_sub_le_dist (R q) (R p) haq_mem
  have hdiff_p : |R q (x, sel (R p) x) - R p (x, sel (R p) x)| ≤ dist (R q) (R p) :=
    abs_sub_le_dist (R q) (R p) hap_mem
  linarith [(abs_le.mp hdiff_q).2, (abs_le.mp hdiff_p).1]

/-- Lemma `prop:np_automatic_positive_regret_isolation` (`main.tex:709-719, 1988-2089`):
under `(C1)`–`(C2)`, there exists `ε_iso > 0` such that `G_p(R_q) ∈ {0} ∪ [ε_iso, ∞)` for
every `p, q ∈ P`. -/
theorem automatic_positive_regret_isolation {d₀ : Measure X} [IsProbabilityMeasure d₀]
    {π₀ : Kernel X A} {sel : (X × A → ℝ) → X → A}
    {P : Set P_idx} {R : P_idx → BoundedReward π₀} {Δmin : ℝ}
    (hC1 : CompactContinuousRewardClass d₀ π₀ (R '' P))
    (hC2 : HasRewardGap d₀ π₀ sel P R Δmin)
    (hsel : IsSupportArgMaxSelector π₀ (R '' P) sel) :
    ∃ ε_iso : ℝ, 0 < ε_iso ∧ ∀ p ∈ P, ∀ q ∈ P,
      oneStepRegret d₀ sel (R p) (R q) = 0 ∨ ε_iso ≤ oneStepRegret d₀ sel (R p) (R q) := by
  classical
  let εcov : ℝ≥0 := ⟨Δmin / 5, by linarith [hC2.gap_pos]⟩
  have hεcov : εcov ≠ 0 := by
    intro h0
    have hval : (εcov : ℝ) = 0 := congrArg NNReal.toReal h0
    have hdef : (εcov : ℝ) = Δmin / 5 := rfl
    linarith [hC2.gap_pos]
  obtain ⟨N, hN_sub, hN_fin, hN_cov⟩ :=
    Metric.exists_finite_isCover_of_isCompact hεcov hC1.isCompact
  have hcov_ball : ∀ r ∈ R '' P, ∃ c ∈ N, dist r c ≤ Δmin / 5 := by
    intro r hr
    have hmem := (Metric.isCover_iff_subset_iUnion_closedBall.mp hN_cov) hr
    simp only [Set.mem_iUnion, Metric.mem_closedBall] at hmem
    obtain ⟨c, hc, hdist⟩ := hmem
    exact ⟨c, hc, hdist⟩
  -- Every `p ∈ P` has `sel (R p)` agreeing `d₀`-a.s. with `sel c` for some `c ∈ N`.
  have hrep : ∀ p ∈ P, ∃ c ∈ N, sel (R p) =ᵐ[d₀] sel c := by
    intro p hp
    obtain ⟨c, hc, hdist⟩ := hcov_ball (R p) ⟨p, hp, rfl⟩
    obtain ⟨p', hp', rfl⟩ := hN_sub hc
    refine ⟨R p', hc, ?_⟩
    have hlt : dist (R p) (R p') < Δmin / 2 := by linarith [hC2.gap_pos]
    exact local_stability_selector hC2 hsel hp' hp (by simpa [dist_comm] using hlt)
  -- Finite set of strictly positive disagreement masses between cover representatives.
  let posMasses : Finset ℝ :=
    (hN_fin.toFinset ×ˢ hN_fin.toFinset).image
      (fun pair : BoundedReward π₀ × BoundedReward π₀ ↦
        d₀.real {x | sel pair.1 x ≠ sel pair.2 x}) |>.filter (fun v ↦ 0 < v)
  by_cases hne : posMasses.Nonempty
  · let δP : ℝ := posMasses.min' hne
    have hδP_pos : 0 < δP := (Finset.mem_filter.mp (Finset.min'_mem posMasses hne)).2
    refine ⟨Δmin * δP, mul_pos hC2.gap_pos hδP_pos, fun p hp q hq ↦ ?_⟩
    by_cases hzero : d₀.real {x | sel (R q) x ≠ sel (R p) x} = 0
    · left
      have hbounds := regret_vs_disagreement hC1 hC2 hsel hp hq
      rw [hzero, mul_zero, mul_zero] at hbounds
      linarith [hbounds.1, hbounds.2]
    · right
      obtain ⟨c₁, hc₁, hq_ae⟩ := hrep q hq
      obtain ⟨c₂, hc₂, hp_ae⟩ := hrep p hp
      have hsame : {x | sel (R q) x ≠ sel (R p) x} =ᵐ[d₀] {x | sel c₁ x ≠ sel c₂ x} := by
        filter_upwards [hq_ae, hp_ae] with x hx1 hx2
        simp only [hx1, hx2]
      have hmass_eq : d₀.real {x | sel (R q) x ≠ sel (R p) x} =
          d₀.real {x | sel c₁ x ≠ sel c₂ x} := by
        rw [Measure.real, Measure.real, measure_congr hsame]
      have hmass_pos : 0 < d₀.real {x | sel c₁ x ≠ sel c₂ x} := by
        rw [← hmass_eq]
        exact lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hzero)
      have hmem_pos : d₀.real {x | sel c₁ x ≠ sel c₂ x} ∈ posMasses := by
        refine Finset.mem_filter.mpr ⟨?_, hmass_pos⟩
        refine Finset.mem_image.mpr ⟨(c₁, c₂), ?_, rfl⟩
        exact Finset.mem_product.mpr ⟨hN_fin.mem_toFinset.mpr hc₁, hN_fin.mem_toFinset.mpr hc₂⟩
      have hδ_le : δP ≤ d₀.real {x | sel (R q) x ≠ sel (R p) x} := by
        rw [hmass_eq]
        exact Finset.min'_le posMasses _ hmem_pos
      have hbounds := regret_vs_disagreement hC1 hC2 hsel hp hq
      calc Δmin * δP ≤ Δmin * d₀.real {x | sel (R q) x ≠ sel (R p) x} :=
            mul_le_mul_of_nonneg_left hδ_le hC2.gap_pos.le
        _ ≤ oneStepRegret d₀ sel (R p) (R q) := hbounds.1
  · refine ⟨Δmin, hC2.gap_pos, fun p hp q hq ↦ Or.inl ?_⟩
    obtain ⟨c₁, hc₁, hq_ae⟩ := hrep q hq
    obtain ⟨c₂, hc₂, hp_ae⟩ := hrep p hp
    have hsame : {x | sel (R q) x ≠ sel (R p) x} =ᵐ[d₀] {x | sel c₁ x ≠ sel c₂ x} := by
      filter_upwards [hq_ae, hp_ae] with x hx1 hx2
      simp only [hx1, hx2]
    have hmass_eq : d₀.real {x | sel (R q) x ≠ sel (R p) x} =
        d₀.real {x | sel c₁ x ≠ sel c₂ x} := by
      rw [Measure.real, Measure.real, measure_congr hsame]
    have hzero : d₀.real {x | sel (R q) x ≠ sel (R p) x} = 0 := by
      by_contra hpos_ne
      have hpos : 0 < d₀.real {x | sel c₁ x ≠ sel c₂ x} := by
        rw [← hmass_eq]
        exact lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hpos_ne)
      have hmem : d₀.real {x | sel c₁ x ≠ sel c₂ x} ∈ posMasses := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(c₁, c₂), ?_, rfl⟩, hpos⟩
        exact Finset.mem_product.mpr ⟨hN_fin.mem_toFinset.mpr hc₁, hN_fin.mem_toFinset.mpr hc₂⟩
      exact hne ⟨_, hmem⟩
    have hbounds := regret_vs_disagreement hC1 hC2 hsel hp hq
    rw [hzero, mul_zero, mul_zero] at hbounds
    linarith [hbounds.1, hbounds.2]

omit [SeparableSpace A] [BorelSpace A] in
/-- Measurability of `expectedMnlLoss` on `X × (Fin K → A)` for bounded rewards. -/
theorem measurable_expectedMnlLoss {K : ℕ} {π₀ : Kernel X A}
    (Rstar R : BoundedReward π₀) :
    Measurable (fun p : X × (Fin K → A) ↦ expectedMnlLoss (K := K) Rstar R p.1 p.2) := by
  simp only [expectedMnlLoss_eq_sum]
  refine Finset.measurable_sum Finset.univ fun k _ ↦ ?_
  have hprob : Measurable (fun p : X × (Fin K → A) ↦ mnlProb (mnlVec Rstar p.1 p.2) k) :=
    (continuous_mnlProb k).measurable.comp (measurable_mnlVec Rstar)
  have hloss : Measurable (fun p : X × (Fin K → A) ↦ mnlLoss (mnlVec R p.1 p.2) k) :=
    (continuous_mnlLoss k).measurable.comp (measurable_mnlVec R)
  exact hprob.mul hloss

omit [BorelSpace A] in
/-- Integrability of `expectedMnlLoss` under `slateMeasure K (π₀ x)`. -/
theorem integrable_expectedMnlLoss_slate {K : ℕ} [NeZero K] {π₀ : Kernel X A}
    [IsMarkovKernel π₀] (Rstar R : BoundedReward π₀) (x : X) :
    Integrable (fun a ↦ expectedMnlLoss (K := K) Rstar R x a) (slateMeasure K (π₀ x)) := by
  have hmeas : Measurable (fun a ↦ expectedMnlLoss (K := K) Rstar R x a) :=
    (measurable_expectedMnlLoss (K := K) Rstar R).comp (measurable_const.prodMk measurable_id)
  refine Integrable.of_bound hmeas.aestronglyMeasurable (Real.log K + 2 * suppNorm R) ?_
  filter_upwards [slate_mem_supportAt_ae K π₀ x] with a ha
  have hb := expectedMnlLoss_bounds (K := K) Rstar R le_rfl x ha
  rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
  exact hb.2

omit [BorelSpace A] in
/-- Integrability of `x ↦ ∫ a, expectedMnlLoss Rstar R x a ∂(slateMeasure K (π₀ x))` under `d₀`. -/
theorem integrable_populationLoss_integrand {K : ℕ} [NeZero K] {d₀ : Measure X}
    [IsProbabilityMeasure d₀] {π₀ : Kernel X A} [IsMarkovKernel π₀]
    (Rstar R : BoundedReward π₀) :
    Integrable (fun x ↦ ∫ a, expectedMnlLoss (K := K) Rstar R x a ∂(slateMeasure K (π₀ x))) d₀ := by
  have hmeas : Measurable
      (fun x ↦ ∫ a, expectedMnlLoss (K := K) Rstar R x a ∂(slateMeasure K (π₀ x))) := by
    have hEq : (fun x ↦ ∫ a, expectedMnlLoss (K := K) Rstar R x a ∂(slateMeasure K (π₀ x))) =
        fun x ↦ ∫ a, expectedMnlLoss (K := K) Rstar R x a ∂(slateKernel K π₀ x) := by
      funext x; rw [slateKernel_apply]
    rw [hEq]
    exact (measurable_expectedMnlLoss (K :=
      K) Rstar R).stronglyMeasurable.integral_kernel_prod_right'.measurable
  refine Integrable.of_bound hmeas.aestronglyMeasurable (Real.log K + 2 * suppNorm R) ?_
  filter_upwards with x
  have hnonneg : 0 ≤ ∫ a, expectedMnlLoss (K := K) Rstar R x a ∂(slateMeasure K (π₀ x)) := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [slate_mem_supportAt_ae K π₀ x] with a ha
    exact (expectedMnlLoss_bounds (K := K) Rstar R le_rfl x ha).1
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
  calc ∫ a, expectedMnlLoss (K := K) Rstar R x a ∂(slateMeasure K (π₀ x))
      ≤ ∫ _a, (Real.log K + 2 * suppNorm R) ∂(slateMeasure K (π₀ x)) := by
        refine integral_mono_ae (integrable_expectedMnlLoss_slate Rstar R x)
          (integrable_const _) ?_
        filter_upwards [slate_mem_supportAt_ae K π₀ x] with a ha
        exact (expectedMnlLoss_bounds (K := K) Rstar R le_rfl x ha).2
    _ = Real.log K + 2 * suppNorm R := by
        have : IsProbabilityMeasure (slateMeasure K (π₀ x)) := by
          rw [← slateKernel_apply]; infer_instance
        simp [integral_const]

omit [BorelSpace A] in
/-- Population excess loss equals the expected choice-model KL divergence. -/
theorem populationLoss_sub_eq_integral_klDiv {K : ℕ} [NeZero K] {d₀ : Measure X}
    [IsProbabilityMeasure d₀] {π₀ : Kernel X A} [IsMarkovKernel π₀]
    (Rstar R : BoundedReward π₀) :
    populationLoss K d₀ π₀ Rstar R - populationLoss K d₀ π₀ Rstar Rstar =
      ∫ x, (∫ a, (InformationTheory.klDiv (mnlChoiceMeasure Rstar x a)
        (mnlChoiceMeasure R x a)).toReal ∂(slateMeasure K (π₀ x))) ∂d₀ := by
  rw [populationLoss_eq_integral, populationLoss_eq_integral,
    ← integral_sub (integrable_populationLoss_integrand Rstar R)
      (integrable_populationLoss_integrand Rstar Rstar)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [← integral_sub (integrable_expectedMnlLoss_slate Rstar R x)
    (integrable_expectedMnlLoss_slate Rstar Rstar x)]
  refine integral_congr_ae (ae_of_all _ fun a ↦ ?_)
  simp only [expectedMnlLoss_sub_eq_sum, ← mnlChoiceProb_apply]
  exact excess_is_kl_support Rstar R x a

omit [BorelSpace A] in
/-- Lemma `lem:np_continuity_maps` (`main.tex:2129-2200`): under `(C1)`–`(C2)`, both
`(R⋆, R) ↦ G_{R⋆}(R)` and `(R⋆, R) ↦ L_{R⋆}(R) - L_{R⋆}(R⋆)` are continuous on `F_P^2`. -/
theorem continuity_regret_and_risk_maps {K : ℕ} [NeZero K] {d₀ : Measure X}
    [IsProbabilityMeasure d₀] {π₀ : Kernel X A} [IsMarkovKernel π₀]
    {sel : (X × A → ℝ) → X → A} {P : Set P_idx} {R : P_idx → BoundedReward π₀} {Δmin : ℝ}
    (hC1 : CompactContinuousRewardClass d₀ π₀ (R '' P))
    (hC2 : HasRewardGap d₀ π₀ sel P R Δmin)
    (hsel : IsSupportArgMaxSelector π₀ (R '' P) sel) :
    ContinuousOn
      (fun z : BoundedReward π₀ × BoundedReward π₀ ↦ oneStepRegret d₀ sel z.1 z.2)
      ((R '' P) ×ˢ (R '' P)) ∧
    ContinuousOn
      (fun z : BoundedReward π₀ × BoundedReward π₀ ↦
        populationLoss K d₀ π₀ z.1 z.2 - populationLoss K d₀ π₀ z.1 z.1)
      ((R '' P) ×ˢ (R '' P)) := by
  constructor
  · -- Part 1: `(R⋆, R) ↦ G_{R⋆}(R)` is locally 2-Lipschitz on `F_P^2`.
    rintro ⟨Rstar, R₀⟩ ⟨⟨p, hp, hp_eq⟩, ⟨q, hq, hq_eq⟩⟩
    dsimp only at hp_eq hq_eq
    subst hp_eq
    subst hq_eq
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    refine ⟨min (Δmin / 2) (ε / 3), lt_min (half_pos hC2.gap_pos) (by positivity), ?_⟩
    rintro ⟨Rstar', R'⟩ ⟨⟨p', hp', hp'_eq⟩, ⟨q', hq', hq'_eq⟩⟩ hdist
    dsimp only at hp'_eq hq'_eq
    subst hp'_eq
    subst hq'_eq
    rw [Prod.dist_eq, max_lt_iff] at hdist
    have h1 : dist (R p') (R p) < Δmin / 2 := lt_of_lt_of_le hdist.1 (min_le_left _ _)
    have h2 : dist (R q') (R q) < Δmin / 2 := lt_of_lt_of_le hdist.2 (min_le_left _ _)
    have ha_star := local_stability_selector hC2 hsel hp hp' h1
    have ha_q := local_stability_selector hC2 hsel hq hq' h2
    have hmem_p : R p ∈ R '' P := ⟨p, hp, rfl⟩
    have hmem_q : R q ∈ R '' P := ⟨q, hq, rfl⟩
    have hmem_p' : R p' ∈ R '' P := ⟨p', hp', rfl⟩
    have hmem_q' : R q' ∈ R '' P := ⟨q', hq', rfl⟩
    have hint1 := integrable_regret_integrand (d₀ := d₀) (Rstar := R p')
      (hsel.measurable_mem (R p') hmem_p') (hsel.measurable_mem (R q') hmem_q')
      (fun x ↦ ((mem_argMaxSet_iff _ _ _).mp (hsel.mem_argMax (R p') hmem_p' x)).1)
      (fun x ↦ ((mem_argMaxSet_iff _ _ _).mp (hsel.mem_argMax (R q') hmem_q' x)).1)
    have hint2 := integrable_regret_integrand (d₀ := d₀) (Rstar := R p)
      (hsel.measurable_mem (R p) hmem_p) (hsel.measurable_mem (R q) hmem_q)
      (fun x ↦ ((mem_argMaxSet_iff _ _ _).mp (hsel.mem_argMax (R p) hmem_p x)).1)
      (fun x ↦ ((mem_argMaxSet_iff _ _ _).mp (hsel.mem_argMax (R q) hmem_q x)).1)
    have hdiff_eq : oneStepRegret d₀ sel (R p') (R q') - oneStepRegret d₀ sel (R p) (R q) =
        ∫ x, ((R p' (x, sel (R p) x) - R p (x, sel (R p) x)) -
              (R p' (x, sel (R q) x) - R p (x, sel (R q) x))) ∂d₀ := by
      rw [oneStepRegret_eq_integral, oneStepRegret_eq_integral, ← integral_sub hint1 hint2]
      refine integral_congr_ae ?_
      filter_upwards [ha_star, ha_q] with x hxs hxq
      rw [hxs, hxq]; ring
    rw [Real.dist_eq, hdiff_eq]
    have hle_int : |∫ x, ((R p' (x, sel (R p) x) - R p (x, sel (R p) x)) -
          (R p' (x, sel (R q) x) - R p (x, sel (R q) x))) ∂d₀| ≤
        2 * dist (R p') (R p) := by
      calc |∫ x, ((R p' (x, sel (R p) x) - R p (x, sel (R p) x)) -
              (R p' (x, sel (R q) x) - R p (x, sel (R q) x))) ∂d₀|
          ≤ ∫ x, |(R p' (x, sel (R p) x) - R p (x, sel (R p) x)) -
              (R p' (x, sel (R q) x) - R p (x, sel (R q) x))| ∂d₀ :=
            abs_integral_le_integral_abs
        _ ≤ ∫ _x, (2 * dist (R p') (R p)) ∂d₀ := by
            refine integral_mono_ae ?_ (integrable_const _) (ae_of_all _ fun x ↦ ?_)
            · have hm : Measurable (fun x ↦ (R p' (x, sel (R p) x) - R p (x, sel (R p) x)) -
                  (R p' (x, sel (R q) x) - R p (x, sel (R q) x))) :=
                (((R p').measurable_toFun.comp
                    (measurable_id.prodMk (hsel.measurable_mem _ hmem_p))).sub
                  ((R p).measurable_toFun.comp
                    (measurable_id.prodMk (hsel.measurable_mem _ hmem_p)))).sub
                (((R p').measurable_toFun.comp
                    (measurable_id.prodMk (hsel.measurable_mem _ hmem_q))).sub
                  ((R p).measurable_toFun.comp
                    (measurable_id.prodMk (hsel.measurable_mem _ hmem_q))))
              refine (Integrable.of_bound hm.aestronglyMeasurable (2 * dist (R p') (R p))
                (ae_of_all _ fun y ↦ ?_)).abs
              rw [Real.norm_eq_abs]
              have ha1 := abs_sub_le_dist (R p') (R p)
                ((mem_argMaxSet_iff _ _ _).mp (hsel.mem_argMax (R p) hmem_p y)).1
              have ha2 := abs_sub_le_dist (R p') (R p)
                ((mem_argMaxSet_iff _ _ _).mp (hsel.mem_argMax (R q) hmem_q y)).1
              exact (abs_sub _ _).trans (by linarith)
            · have ha1 := abs_sub_le_dist (R p') (R p)
                ((mem_argMaxSet_iff _ _ _).mp (hsel.mem_argMax (R p) hmem_p x)).1
              have ha2 := abs_sub_le_dist (R p') (R p)
                ((mem_argMaxSet_iff _ _ _).mp (hsel.mem_argMax (R q) hmem_q x)).1
              exact (abs_sub _ _).trans (by linarith)
        _ = 2 * dist (R p') (R p) := by simp [integral_const]
    have h1' : dist (R p') (R p) < ε / 3 := lt_of_lt_of_le hdist.1 (min_le_right _ _)
    linarith
  · -- Part 2: `(R⋆, R) ↦ L_{R⋆}(R) - L_{R⋆}(R⋆)` is globally Lipschitz on `F_P^2`.
    intro ⟨Rstar, R₀⟩ ⟨hRstar_mem, hR₀_mem⟩
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    let B : ℝ := uniformEnvelope (R '' P)
    have hB : 0 ≤ B := hC1.uniformEnvelope_nonneg ⟨Rstar, hRstar_mem⟩
    let L : ℝ := 4 + 4 * (K : ℝ) * (Real.log K + 2 * B)
    have hL : 0 < L := by
      have : 0 ≤ Real.log K := Real.log_nonneg (by exact_mod_cast NeZero.one_le)
      positivity
    refine ⟨ε / (L + 1), div_pos hε (by positivity), ?_⟩
    rintro ⟨Rstar', R'⟩ ⟨_, _⟩ hdist
    rw [Prod.dist_eq, max_lt_iff] at hdist
    have hpt : ∀ x : X, ∀ a : Fin K → A, (∀ k, a k ∈ supportAt π₀ x) →
        |(expectedMnlLoss (K := K) Rstar' R' x a - expectedMnlLoss (K := K) Rstar' Rstar' x a) -
         (expectedMnlLoss (K := K) Rstar R₀ x a - expectedMnlLoss (K := K) Rstar Rstar x a)| ≤
        L * max (dist Rstar' Rstar) (dist R' R₀) := by
      intro x a ha
      have hvec_le (S₁ S₂ : BoundedReward π₀) :
          ‖mnlVec S₁ x a - mnlVec S₂ x a‖ ≤ dist S₁ S₂ := by
        rw [pi_norm_le_iff_of_nonneg dist_nonneg]
        intro k
        simpa [Real.norm_eq_abs, mnlVec_apply] using abs_sub_le_dist S₁ S₂ (ha k)
      have hloss_R : ∀ k, |mnlLoss (mnlVec R' x a) k - mnlLoss (mnlVec R₀ x a) k| ≤
          2 * dist R' R₀ := fun k ↦
        (abs_mnlLoss_sub_le _ _ k).trans (by linarith [hvec_le R' R₀])
      have hloss_S : ∀ k, |mnlLoss (mnlVec Rstar' x a) k - mnlLoss (mnlVec Rstar x a) k| ≤
          2 * dist Rstar' Rstar := fun k ↦
        (abs_mnlLoss_sub_le _ _ k).trans (by linarith [hvec_le Rstar' Rstar])
      have hprob_S : ∀ k, |mnlProb (mnlVec Rstar' x a) k - mnlProb (mnlVec Rstar x a) k| ≤
          2 * dist Rstar' Rstar := fun k ↦
        (abs_mnlProb_sub_le _ _ k).trans (by linarith [hvec_le Rstar' Rstar])
      have hbound_loss (S : BoundedReward π₀) (hS : S ∈ R '' P) (k : Fin K) :
          |mnlLoss (mnlVec S x a) k| ≤ Real.log K + 2 * B := by
        have hnn := mnlLoss_nonneg (mnlVec S x a) k
        rw [abs_of_nonneg hnn]
        refine mnlLoss_le_of_osc_le (fun j l ↦ ?_) k
        have hj := (abs_apply_le_suppNorm S (ha j)).trans (hC1.suppNorm_le_uniformEnvelope hS)
        have hl := (abs_apply_le_suppNorm S (ha l)).trans (hC1.suppNorm_le_uniformEnvelope hS)
        simp only [mnlVec_apply]
        dsimp only [B]
        linarith [(abs_le.mp hj).2, (abs_le.mp hl).1]
      have hterm1 : |expectedMnlLoss (K := K) Rstar' R' x a -
          expectedMnlLoss (K := K) Rstar' R₀ x a| ≤ 2 * dist R' R₀ := by
        rw [expectedMnlLoss_sub_eq_sum]
        calc |∑ k : Fin K, mnlProb (mnlVec Rstar' x a) k *
                (mnlLoss (mnlVec R' x a) k - mnlLoss (mnlVec R₀ x a) k)|
            ≤ ∑ k : Fin K, |mnlProb (mnlVec Rstar' x a) k *
                (mnlLoss (mnlVec R' x a) k - mnlLoss (mnlVec R₀ x a) k)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k : Fin K, mnlProb (mnlVec Rstar' x a) k * (2 * dist R' R₀) := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              rw [abs_mul, abs_of_pos (mnlProb_pos _ k)]
              exact mul_le_mul_of_nonneg_left (hloss_R k) (mnlProb_pos _ k).le
          _ = (∑ k : Fin K, mnlProb (mnlVec Rstar' x a) k) * (2 * dist R' R₀) := by
              rw [← Finset.sum_mul]
          _ = 2 * dist R' R₀ := by rw [sum_mnlProb, one_mul]
      have hterm2 : |expectedMnlLoss (K := K) Rstar' R₀ x a -
          expectedMnlLoss (K := K) Rstar R₀ x a| ≤
          2 * (K : ℝ) * (Real.log K + 2 * B) * dist Rstar' Rstar := by
        rw [expectedMnlLoss_sub_left_eq_sum]
        calc |∑ k : Fin K, (mnlProb (mnlVec Rstar' x a) k - mnlProb (mnlVec Rstar x a) k) *
                mnlLoss (mnlVec R₀ x a) k|
            ≤ ∑ k : Fin K, |(mnlProb (mnlVec Rstar' x a) k - mnlProb (mnlVec Rstar x a) k) *
                mnlLoss (mnlVec R₀ x a) k| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _k : Fin K, (2 * dist Rstar' Rstar) * (Real.log K + 2 * B) := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              rw [abs_mul]
              exact mul_le_mul (hprob_S k) (hbound_loss R₀ hR₀_mem k) (abs_nonneg _)
                (mul_nonneg zero_le_two dist_nonneg)
          _ = 2 * (K : ℝ) * (Real.log K + 2 * B) * dist Rstar' Rstar := by
              simp [Finset.sum_const, nsmul_eq_mul]; ring
      have hterm3 : |expectedMnlLoss (K := K) Rstar' Rstar' x a -
          expectedMnlLoss (K := K) Rstar Rstar x a| ≤
          (2 + 2 * (K : ℝ) * (Real.log K + 2 * B)) * dist Rstar' Rstar := by
        have hsplit : expectedMnlLoss (K := K) Rstar' Rstar' x a -
            expectedMnlLoss (K := K) Rstar Rstar x a =
            (expectedMnlLoss (K := K) Rstar' Rstar' x a -
              expectedMnlLoss (K := K) Rstar' Rstar x a) +
            (expectedMnlLoss (K := K) Rstar' Rstar x a -
              expectedMnlLoss (K := K) Rstar Rstar x a) := by ring
        rw [hsplit]
        have ha1 : |expectedMnlLoss (K := K) Rstar' Rstar' x a -
            expectedMnlLoss (K := K) Rstar' Rstar x a| ≤ 2 * dist Rstar' Rstar := by
          rw [expectedMnlLoss_sub_eq_sum]
          calc |∑ k : Fin K, mnlProb (mnlVec Rstar' x a) k *
                  (mnlLoss (mnlVec Rstar' x a) k - mnlLoss (mnlVec Rstar x a) k)|
              ≤ ∑ k : Fin K, mnlProb (mnlVec Rstar' x a) k * (2 * dist Rstar' Rstar) := by
                refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
                rw [abs_mul, abs_of_pos (mnlProb_pos _ k)]
                exact mul_le_mul_of_nonneg_left (hloss_S k) (mnlProb_pos _ k).le
            _ = 2 * dist Rstar' Rstar := by rw [← Finset.sum_mul, sum_mnlProb, one_mul]
        have ha2 : |expectedMnlLoss (K := K) Rstar' Rstar x a -
            expectedMnlLoss (K := K) Rstar Rstar x a| ≤
            2 * (K : ℝ) * (Real.log K + 2 * B) * dist Rstar' Rstar := by
          rw [expectedMnlLoss_sub_left_eq_sum]
          calc |∑ k : Fin K, (mnlProb (mnlVec Rstar' x a) k - mnlProb (mnlVec Rstar x a) k) *
                  mnlLoss (mnlVec Rstar x a) k|
              ≤ ∑ _k : Fin K, (2 * dist Rstar' Rstar) * (Real.log K + 2 * B) := by
                refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
                rw [abs_mul]
                exact mul_le_mul (hprob_S k) (hbound_loss Rstar hRstar_mem k) (abs_nonneg _)
                  (mul_nonneg zero_le_two dist_nonneg)
            _ = 2 * (K : ℝ) * (Real.log K + 2 * B) * dist Rstar' Rstar := by
                simp [Finset.sum_const, nsmul_eq_mul]; ring
        exact (abs_add_le _ _).trans (by linarith)
      have hmain : (expectedMnlLoss (K := K) Rstar' R' x a -
            expectedMnlLoss (K := K) Rstar' Rstar' x a) -
          (expectedMnlLoss (K := K) Rstar R₀ x a -
            expectedMnlLoss (K := K) Rstar Rstar x a) =
          (expectedMnlLoss (K := K) Rstar' R' x a - expectedMnlLoss (K := K) Rstar' R₀ x a) +
          (expectedMnlLoss (K := K) Rstar' R₀ x a - expectedMnlLoss (K := K) Rstar R₀ x a) -
          (expectedMnlLoss (K := K) Rstar' Rstar' x a -
            expectedMnlLoss (K := K) Rstar Rstar x a) := by ring
      rw [hmain]
      have hM : dist R' R₀ ≤ max (dist Rstar' Rstar) (dist R' R₀) := le_max_right _ _
      have hM' : dist Rstar' Rstar ≤ max (dist Rstar' Rstar) (dist R' R₀) := le_max_left _ _
      have hlog_nn : 0 ≤ Real.log K + 2 * B := by
        have : 0 ≤ Real.log K := Real.log_nonneg (by exact_mod_cast NeZero.one_le)
        linarith
      calc |(expectedMnlLoss (K := K) Rstar' R' x a - expectedMnlLoss (K := K) Rstar' R₀ x a) +
              (expectedMnlLoss (K := K) Rstar' R₀ x a - expectedMnlLoss (K := K) Rstar R₀ x a) -
              (expectedMnlLoss (K := K) Rstar' Rstar' x a -
                expectedMnlLoss (K := K) Rstar Rstar x a)|
          ≤ |expectedMnlLoss (K := K) Rstar' R' x a - expectedMnlLoss (K := K) Rstar' R₀ x a| +
            |expectedMnlLoss (K := K) Rstar' R₀ x a - expectedMnlLoss (K := K) Rstar R₀ x a| +
            |expectedMnlLoss (K := K) Rstar' Rstar' x a -
              expectedMnlLoss (K := K) Rstar Rstar x a| := by
            exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _ ≤ 2 * dist R' R₀ + 2 * (K : ℝ) * (Real.log K + 2 * B) * dist Rstar' Rstar +
            (2 + 2 * (K : ℝ) * (Real.log K + 2 * B)) * dist Rstar' Rstar := by linarith
        _ ≤ L * max (dist Rstar' Rstar) (dist R' R₀) := by
            have hcoeff : 0 ≤ (K : ℝ) * (Real.log K + 2 * B) :=
              mul_nonneg (Nat.cast_nonneg K) hlog_nn
            dsimp only [L]
            nlinarith
    have hi_outer1 : Integrable (fun x ↦
        ∫ a, expectedMnlLoss (K := K) Rstar' R' x a ∂(slateMeasure K (π₀ x)) -
        ∫ a, expectedMnlLoss (K := K) Rstar' Rstar' x a ∂(slateMeasure K (π₀ x))) d₀ :=
      (integrable_populationLoss_integrand Rstar' R').sub
        (integrable_populationLoss_integrand Rstar' Rstar')
    have hi_outer2 : Integrable (fun x ↦
        ∫ a, expectedMnlLoss (K := K) Rstar R₀ x a ∂(slateMeasure K (π₀ x)) -
        ∫ a, expectedMnlLoss (K := K) Rstar Rstar x a ∂(slateMeasure K (π₀ x))) d₀ :=
      (integrable_populationLoss_integrand Rstar R₀).sub
        (integrable_populationLoss_integrand Rstar Rstar)
    have hinner_eq (x : X) :
        (∫ a, expectedMnlLoss (K := K) Rstar' R' x a ∂(slateMeasure K (π₀ x)) -
         ∫ a, expectedMnlLoss (K := K) Rstar' Rstar' x a ∂(slateMeasure K (π₀ x))) -
        (∫ a, expectedMnlLoss (K := K) Rstar R₀ x a ∂(slateMeasure K (π₀ x)) -
         ∫ a, expectedMnlLoss (K := K) Rstar Rstar x a ∂(slateMeasure K (π₀ x))) =
        ∫ a, ((expectedMnlLoss (K := K) Rstar' R' x a -
              expectedMnlLoss (K := K) Rstar' Rstar' x a) -
            (expectedMnlLoss (K := K) Rstar R₀ x a -
              expectedMnlLoss (K := K) Rstar Rstar x a)) ∂(slateMeasure K (π₀ x)) := by
      have hi1 : Integrable (fun a ↦ expectedMnlLoss (K := K) Rstar' R' x a -
          expectedMnlLoss (K := K) Rstar' Rstar' x a) (slateMeasure K (π₀ x)) :=
        (integrable_expectedMnlLoss_slate Rstar' R' x).sub
          (integrable_expectedMnlLoss_slate Rstar' Rstar' x)
      have hi2 : Integrable (fun a ↦ expectedMnlLoss (K := K) Rstar R₀ x a -
          expectedMnlLoss (K := K) Rstar Rstar x a) (slateMeasure K (π₀ x)) :=
        (integrable_expectedMnlLoss_slate Rstar R₀ x).sub
          (integrable_expectedMnlLoss_slate Rstar Rstar x)
      rw [← integral_sub (integrable_expectedMnlLoss_slate Rstar' R' x)
            (integrable_expectedMnlLoss_slate Rstar' Rstar' x),
        ← integral_sub (integrable_expectedMnlLoss_slate Rstar R₀ x)
            (integrable_expectedMnlLoss_slate Rstar Rstar x),
        ← integral_sub hi1 hi2]
    have hdiff_int : (populationLoss K d₀ π₀ Rstar' R' - populationLoss K d₀ π₀ Rstar' Rstar') -
        (populationLoss K d₀ π₀ Rstar R₀ - populationLoss K d₀ π₀ Rstar Rstar) =
        ∫ x, (∫ a, ((expectedMnlLoss (K := K) Rstar' R' x a -
              expectedMnlLoss (K := K) Rstar' Rstar' x a) -
            (expectedMnlLoss (K := K) Rstar R₀ x a -
              expectedMnlLoss (K := K) Rstar Rstar x a)) ∂(slateMeasure K (π₀ x))) ∂d₀ := by
      simp only [populationLoss_eq_integral]
      rw [← integral_sub (integrable_populationLoss_integrand Rstar' R')
            (integrable_populationLoss_integrand Rstar' Rstar'),
        ← integral_sub (integrable_populationLoss_integrand Rstar R₀)
            (integrable_populationLoss_integrand Rstar Rstar),
        ← integral_sub hi_outer1 hi_outer2]
      exact integral_congr_ae (ae_of_all _ fun x ↦ hinner_eq x)
    rw [Real.dist_eq, hdiff_int]
    have hbound_global : |∫ x, (∫ a, ((expectedMnlLoss (K := K) Rstar' R' x a -
          expectedMnlLoss (K := K) Rstar' Rstar' x a) -
        (expectedMnlLoss (K := K) Rstar R₀ x a -
          expectedMnlLoss (K := K) Rstar Rstar x a)) ∂(slateMeasure K (π₀ x))) ∂d₀| ≤
        L * max (dist Rstar' Rstar) (dist R' R₀) := by
      calc _ ≤ ∫ x, |∫ a, ((expectedMnlLoss (K := K) Rstar' R' x a -
              expectedMnlLoss (K := K) Rstar' Rstar' x a) -
            (expectedMnlLoss (K := K) Rstar R₀ x a -
              expectedMnlLoss (K := K) Rstar Rstar x a)) ∂(slateMeasure K (π₀ x))| ∂d₀ :=
            abs_integral_le_integral_abs
        _ ≤ ∫ _x, (L * max (dist Rstar' Rstar) (dist R' R₀)) ∂d₀ := by
            refine integral_mono_ae ?_ (integrable_const _) (ae_of_all _ fun x ↦ ?_)
            · exact ((hi_outer1.sub hi_outer2).congr (ae_of_all _ fun x ↦ hinner_eq x)).abs
            · have : IsProbabilityMeasure (slateMeasure K (π₀ x)) := by
                rw [← slateKernel_apply]; infer_instance
              calc |∫ a, ((expectedMnlLoss (K := K) Rstar' R' x a -
                      expectedMnlLoss (K := K) Rstar' Rstar' x a) -
                    (expectedMnlLoss (K := K) Rstar R₀ x a -
                      expectedMnlLoss (K := K) Rstar Rstar x a)) ∂(slateMeasure K (π₀ x))|
                  ≤ ∫ a, |(expectedMnlLoss (K := K) Rstar' R' x a -
                      expectedMnlLoss (K := K) Rstar' Rstar' x a) -
                    (expectedMnlLoss (K := K) Rstar R₀ x a -
                      expectedMnlLoss (K := K) Rstar Rstar x a)| ∂(slateMeasure K (π₀ x)) :=
                    abs_integral_le_integral_abs
                _ ≤ ∫ _a, (L * max (dist Rstar' Rstar) (dist R' R₀))
                      ∂(slateMeasure K (π₀ x)) := by
                    refine integral_mono_ae
                      ((((integrable_expectedMnlLoss_slate Rstar' R' x).sub
                          (integrable_expectedMnlLoss_slate Rstar' Rstar' x)).sub
                        ((integrable_expectedMnlLoss_slate Rstar R₀ x).sub
                          (integrable_expectedMnlLoss_slate Rstar Rstar x))).abs)
                      (integrable_const _) ?_
                    filter_upwards [slate_mem_supportAt_ae K π₀ x] with a ha
                    exact hpt x a ha
                _ = L * max (dist Rstar' Rstar) (dist R' R₀) := by simp [integral_const]
        _ = L * max (dist Rstar' Rstar) (dist R' R₀) := by simp [integral_const]
    have hmax_lt : max (dist Rstar' Rstar) (dist R' R₀) < ε / (L + 1) :=
      max_lt hdist.1 hdist.2
    calc _ ≤ L * max (dist Rstar' Rstar) (dist R' R₀) := hbound_global
      _ ≤ (L + 1) * max (dist Rstar' Rstar) (dist R' R₀) :=
          mul_le_mul_of_nonneg_right (by linarith) (le_max_of_le_left dist_nonneg)
      _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hmax_lt (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)

omit [BorelSpace A] in
/-- Lemma `lem:np_zero_loss_implies_zero_regret` (`main.tex:721-737, 2255-2415`): under `(C1)`
and `K ≥ 2`, zero excess population loss `L_p(R') = L_p(R_p)` implies `R'(x, a) = R_p(x, a)` for
all `a ∈ S_x` for `d₀`-a.e. `x`, and in particular `G_p(R') = 0`. -/
theorem zero_loss_implies_zero_regret {K : ℕ} (hK : 2 ≤ K) {d₀ : Measure X}
    [IsProbabilityMeasure d₀] {π₀ : Kernel X A} [IsMarkovKernel π₀]
    {sel : (X × A → ℝ) → X → A} {P : Set P_idx} {R : P_idx → BoundedReward π₀}
    (hC1 : CompactContinuousRewardClass d₀ π₀ (R '' P))
    (hsel : IsSupportArgMaxSelector π₀ (R '' P) sel)
    {p : P_idx} (hp : p ∈ P) {R' : BoundedReward π₀} (hR' : R' ∈ R '' P)
    (hloss : populationLoss K d₀ π₀ (R p) R' = populationLoss K d₀ π₀ (R p) (R p)) :
    (∀ᵐ x ∂d₀, ∀ a ∈ supportAt π₀ x, R' (x, a) = R p (x, a)) ∧
      oneStepRegret d₀ sel (R p) R' = 0 := by
  have : NeZero K := ⟨by omega⟩
  have hzero_int : ∫ x, (∫ a, (InformationTheory.klDiv (mnlChoiceMeasure (R p) x a)
      (mnlChoiceMeasure R' x a)).toReal ∂(slateMeasure K (π₀ x))) ∂d₀ = 0 := by
    rw [← populationLoss_sub_eq_integral_klDiv, hloss, sub_self]
  have houter_int : Integrable (fun x ↦ ∫ a, (InformationTheory.klDiv
      (mnlChoiceMeasure (R p) x a) (mnlChoiceMeasure R' x a)).toReal
      ∂(slateMeasure K (π₀ x))) d₀ := by
    have hEq : (fun x ↦ ∫ a, (InformationTheory.klDiv (mnlChoiceMeasure (R p) x a)
        (mnlChoiceMeasure R' x a)).toReal ∂(slateMeasure K (π₀ x))) =
        fun x ↦ ∫ a, expectedMnlLoss (K := K) (R p) R' x a ∂(slateMeasure K (π₀ x)) -
          ∫ a, expectedMnlLoss (K := K) (R p) (R p) x a ∂(slateMeasure K (π₀ x)) := by
      funext x
      rw [← integral_sub (integrable_expectedMnlLoss_slate (R p) R' x)
        (integrable_expectedMnlLoss_slate (R p) (R p) x)]
      refine integral_congr_ae (ae_of_all _ fun a ↦ ?_)
      dsimp only
      simp only [expectedMnlLoss_sub_eq_sum, ← mnlChoiceProb_apply]
      exact (excess_is_kl_support (R p) R' x a).symm
    rw [hEq]
    exact (integrable_populationLoss_integrand (R p) R').sub
      (integrable_populationLoss_integrand (R p) (R p))
  have houter_nonneg : ∀ x : X, 0 ≤ ∫ a, (InformationTheory.klDiv (mnlChoiceMeasure (R p) x a)
      (mnlChoiceMeasure R' x a)).toReal ∂(slateMeasure K (π₀ x)) :=
    fun x ↦ integral_nonneg fun _ ↦ ENNReal.toReal_nonneg
  have hinner_zero : ∀ᵐ x ∂d₀, ∫ a, (InformationTheory.klDiv (mnlChoiceMeasure (R p) x a)
      (mnlChoiceMeasure R' x a)).toReal ∂(slateMeasure K (π₀ x)) = 0 :=
    (integral_eq_zero_iff_of_nonneg houter_nonneg houter_int).mp hzero_int
  have hsupp_ae : ∀ᵐ x ∂d₀, ∀ a ∈ supportAt π₀ x, R' (x, a) = R p (x, a) := by
    filter_upwards [hinner_zero, hC1.continuousOn_support (R p) ⟨p, hp, rfl⟩,
      hC1.continuousOn_support R' hR'] with x hx_zero hcont_p hcont_R'
    have hinner_int : Integrable (fun a ↦ (InformationTheory.klDiv (mnlChoiceMeasure (R p) x a)
        (mnlChoiceMeasure R' x a)).toReal) (slateMeasure K (π₀ x)) := by
      have hEq : (fun a ↦ (InformationTheory.klDiv (mnlChoiceMeasure (R p) x a)
          (mnlChoiceMeasure R' x a)).toReal) =
          fun a ↦ expectedMnlLoss (K := K) (R p) R' x a -
            expectedMnlLoss (K := K) (R p) (R p) x a := by
        funext a
        simp only [expectedMnlLoss_sub_eq_sum, ← mnlChoiceProb_apply]
        exact (excess_is_kl_support (R p) R' x a).symm
      rw [hEq]
      exact (integrable_expectedMnlLoss_slate (R p) R' x).sub
        (integrable_expectedMnlLoss_slate (R p) (R p) x)
    have hkl_ae : ∀ᵐ a ∂(slateMeasure K (π₀ x)),
        (InformationTheory.klDiv (mnlChoiceMeasure (R p) x a)
          (mnlChoiceMeasure R' x a)).toReal = 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ ENNReal.toReal_nonneg) hinner_int).mp hx_zero
    let i0 : Fin K := ⟨0, by omega⟩
    let i1 : Fin K := ⟨1, by omega⟩
    have hdiff_ae : ∀ᵐ a ∂(slateMeasure K (π₀ x)),
        R' (x, a i0) - R p (x, a i0) = R' (x, a i1) - R p (x, a i1) := by
      filter_upwards [hkl_ae] with a ha
      have hiff := (mnlExcessLoss_eq_zero_iff (mnlVec (R p) x a) (mnlVec R' x a)).mp (by
        rw [mnlExcessLoss_eq_toReal_klDiv, ← mnlChoiceMeasure_eq, ← mnlChoiceMeasure_eq]
        exact ha)
      have h01 := hiff i0 i1
      simp only [mnlVec_apply] at h01
      linarith
    -- Project onto the first two coordinates `(a i0, a i1) ∼ (π₀ x).prod (π₀ x)`.
    let proj : (Fin K → A) → A × A := fun a ↦ (a i0, a i1)
    have hproj_mp : MeasurePreserving proj (slateMeasure K (π₀ x)) ((π₀ x).prod (π₀ x)) := by
      refine ⟨(measurable_pi_apply i0).prodMk (measurable_pi_apply i1), ?_⟩
      symm
      refine Measure.prod_eq fun s t hs ht ↦ ?_
      rw [Measure.map_apply ((measurable_pi_apply i0).prodMk (measurable_pi_apply i1)) (hs.prod ht)]
      let f : Fin K → Set A := fun k ↦ if k = i0 then s else if k = i1 then t else Set.univ
      have hpre : proj ⁻¹' (s ×ˢ t) = Set.univ.pi f := by
        ext a
        simp only [proj, Set.mem_preimage, Set.mem_prod, Set.mem_univ_pi, f]
        constructor
        · rintro ⟨h0, h1⟩ k
          split_ifs with hk0 hk1
          · rwa [hk0]
          · rwa [hk1]
          · trivial
        · intro hall
          have hi01 : i0 ≠ i1 := by
            intro heq
            have : (0 : ℕ) = 1 := congrArg Fin.val heq
            omega
          exact ⟨by simpa [f] using hall i0, by simpa [f, hi01.symm] using hall i1⟩
      rw [hpre, slateMeasure_eq_pi, Measure.pi_pi]
      have hi01 : i0 ≠ i1 := by
        intro heq; have : (0 : ℕ) = 1 := congrArg Fin.val heq; omega
      have hprod : ∏ k : Fin K, π₀ x (f k) = π₀ x s * π₀ x t := by
        rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ π₀ x (f k)) (Finset.mem_univ i0),
          ← Finset.mul_prod_erase (Finset.univ.erase i0) (fun k ↦ π₀ x (f k))
            (Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ i1⟩)]
        have hrest : ∏ k ∈ (Finset.univ.erase i0).erase i1, π₀ x (f k) = 1 := by
          refine Finset.prod_eq_one fun k hk ↦ ?_
          simp only [Finset.mem_erase] at hk
          simp [f, hk.1, hk.2.1]
        simp [f, hi01.symm, hrest]
      exact hprod
    have hprod_ae : ∀ᵐ ab ∂((π₀ x).prod (π₀ x)),
        R' (x, ab.1) - R p (x, ab.1) = R' (x, ab.2) - R p (x, ab.2) := by
      have hset : MeasurableSet {ab : A × A | R' (x, ab.1) - R p (x, ab.1) =
          R' (x, ab.2) - R p (x, ab.2)} := by
        have h1 : Measurable (fun ab : A × A ↦ R' (x, ab.1) - R p (x, ab.1)) :=
          ((R'.measurable_toFun.comp (measurable_const.prodMk measurable_fst)).sub
            ((R p).measurable_toFun.comp (measurable_const.prodMk measurable_fst)))
        have h2 : Measurable (fun ab : A × A ↦ R' (x, ab.2) - R p (x, ab.2)) :=
          ((R'.measurable_toFun.comp (measurable_const.prodMk measurable_snd)).sub
            ((R p).measurable_toFun.comp (measurable_const.prodMk measurable_snd)))
        exact measurableSet_eq_fun h1 h2
      rw [← hproj_mp.map_eq, ae_map_iff hproj_mp.measurable.aemeasurable hset]
      exact hdiff_ae
    have hcurried := Measure.ae_ae_of_ae_prod hprod_ae
    obtain ⟨b, hb⟩ := hcurried.exists
    have hconst_ae : (fun a ↦ R' (x, a) - R p (x, a)) =ᵐ[π₀ x]
        fun _ ↦ (R' (x, b) - R p (x, b)) := hb.mono fun _ ha ↦ ha.symm
    have hzero_c : R' (x, b) - R p (x, b) = 0 := by
      have hint_sub : ∫ a, (R' (x, a) - R p (x, a)) ∂(π₀ x) = 0 := by
        rw [integral_sub (R'.integrable_slice x) ((R p).integrable_slice x),
          (isCentered_iff _ _).mp (hC1.centered R' hR') x,
          (isCentered_iff _ _).mp (hC1.centered (R p) ⟨p, hp, rfl⟩) x, sub_self]
      rw [integral_congr_ae hconst_ae] at hint_sub
      simpa [integral_const] using hint_sub
    have hzero_ae : (fun a ↦ R' (x, a) - R p (x, a)) =ᵐ[π₀ x] 0 := by
      filter_upwards [hconst_ae] with a ha
      rw [ha, hzero_c, Pi.zero_apply]
    rw [supportAt_eq_support] at hcont_R' hcont_p
    have hsub_cont : ContinuousOn (fun a ↦ R' (x, a) - R p (x, a)) (π₀ x).support :=
      hcont_R'.sub hcont_p
    have hEqOn := support_upgrade_zero hsub_cont hzero_ae
    intro a ha
    rw [supportAt_eq_support] at ha
    have hsub0 : R' (x, a) - R p (x, a) = 0 := hEqOn ha
    linarith
  refine ⟨hsupp_ae, ?_⟩
  rw [oneStepRegret_eq_integral]
  have hzero_ae : (fun x ↦ R p (x, sel (R p) x) - R p (x, sel R' x)) =ᵐ[d₀] 0 := by
    filter_upwards [hsupp_ae] with x hx
    rw [hsel.support_ext R' (R p) x hx, sub_self, Pi.zero_apply]
  rw [integral_congr_ae hzero_ae]
  simp

omit [BorelSpace A] in
/-- Lemma `lem:np_automatic_fixed_scale_gap` (`main.tex:739-752, 2418-2475`): under `(C1)`–`(C2)`
and `K ≥ 2`, for every `ε₀ > 0` there exists `γ₀ > 0` such that `G_p(R_q) ≥ ε₀` implies
`L_p(R_q) - L_p(R_p) ≥ γ₀` for all `p, q ∈ P`. -/
theorem automatic_fixed_scale_gap {K : ℕ} (hK : 2 ≤ K) {d₀ : Measure X}
    [IsProbabilityMeasure d₀] {π₀ : Kernel X A} [IsMarkovKernel π₀]
    {sel : (X × A → ℝ) → X → A} {P : Set P_idx} {R : P_idx → BoundedReward π₀} {Δmin : ℝ}
    (hC1 : CompactContinuousRewardClass d₀ π₀ (R '' P))
    (hC2 : HasRewardGap d₀ π₀ sel P R Δmin)
    (hsel : IsSupportArgMaxSelector π₀ (R '' P) sel)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ p ∈ P, ∀ q ∈ P,
      ε₀ ≤ oneStepRegret d₀ sel (R p) (R q) →
        γ₀ ≤ populationLoss K d₀ π₀ (R p) (R q) - populationLoss K d₀ π₀ (R p) (R p) := by
  have : NeZero K := ⟨by omega⟩
  let F := R '' P
  let Kset : Set (BoundedReward π₀ × BoundedReward π₀) :=
    {z ∈ F ×ˢ F | ε₀ ≤ oneStepRegret d₀ sel z.1 z.2}
  let Ψ : BoundedReward π₀ × BoundedReward π₀ → ℝ :=
    fun z ↦ populationLoss K d₀ π₀ z.1 z.2 - populationLoss K d₀ π₀ z.1 z.1
  have hcont := continuity_regret_and_risk_maps (K := K) hC1 hC2 hsel
  have hKset_compact : IsCompact Kset := by
    have hF2 : IsCompact (F ×ˢ F) := hC1.isCompact.prod hC1.isCompact
    have hsub_eq : Kset = Subtype.val ''
        {z : ↥(F ×ˢ F) | ε₀ ≤ oneStepRegret d₀ sel z.1.1 z.1.2} := by
      ext z
      simp only [Kset, Set.mem_image, Set.mem_ofPred_eq, Subtype.exists]
      constructor
      · rintro ⟨hzF, hG⟩; exact ⟨z, hzF, hG, rfl⟩
      · rintro ⟨w, hwF, hG, rfl⟩; exact ⟨hwF, hG⟩
    rw [hsub_eq]
    have : CompactSpace ↥(F ×ˢ F) := isCompact_iff_compactSpace.mp hF2
    have hcl : IsClosed {z : ↥(F ×ˢ F) | ε₀ ≤ oneStepRegret d₀ sel z.1.1 z.1.2} :=
      isClosed_Ici.preimage hcont.1.domRestrict
    exact hcl.isCompact.image continuous_subtype_val
  by_cases hne : Kset.Nonempty
  · obtain ⟨z₀, hz₀_mem, hz₀_min⟩ := hKset_compact.exists_isMinOn hne (hcont.2.mono (fun _ h ↦ h.1))
    have hΨ_pos : 0 < Ψ z₀ := by
      have hΨ_nonneg : 0 ≤ Ψ z₀ := by
        dsimp only [Ψ]
        rw [populationLoss_sub_eq_integral_klDiv]
        exact integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ ENNReal.toReal_nonneg
      rcases lt_or_eq_of_le hΨ_nonneg with hpos | hzero
      · exact hpos
      · exfalso
        obtain ⟨⟨p₀, hp₀, hp₀_eq⟩, ⟨q₀, hq₀, hq₀_eq⟩⟩ := hz₀_mem.1
        have hloss_eq : populationLoss K d₀ π₀ (R p₀) (R q₀) =
            populationLoss K d₀ π₀ (R p₀) (R p₀) := by
          have : Ψ z₀ = populationLoss K d₀ π₀ (R p₀) (R q₀) -
              populationLoss K d₀ π₀ (R p₀) (R p₀) := by
            dsimp only [Ψ]; rw [hp₀_eq, hq₀_eq]
          linarith
        have hG0 := (zero_loss_implies_zero_regret hK hC1 hsel hp₀ ⟨q₀, hq₀, rfl⟩ hloss_eq).2
        have hGe : ε₀ ≤ oneStepRegret d₀ sel (R p₀) (R q₀) := by
          have := hz₀_mem.2
          rwa [← hp₀_eq, ← hq₀_eq] at this
        linarith
    refine ⟨min 1 (Ψ z₀), lt_min zero_lt_one hΨ_pos, fun p hp q hq hG ↦ ?_⟩
    have hmem : (R p, R q) ∈ Kset := ⟨⟨⟨p, hp, rfl⟩, ⟨q, hq, rfl⟩⟩, hG⟩
    exact (min_le_right 1 (Ψ z₀)).trans (hz₀_min hmem)
  · refine ⟨1, zero_lt_one, fun p hp q hq hG ↦ ?_⟩
    exfalso
    exact hne ⟨(R p, R q), ⟨⟨p, hp, rfl⟩, ⟨q, hq, rfl⟩⟩, hG⟩

end StructuralLemmas

end Papers.arxiv_2604_17207
