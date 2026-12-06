module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gengze Xu, Anxin Guo, Yifei Hu, Xiangyu Wu,
   Yong Liu, Ziqiao Wang, "Learning Rules, Memorizing Facts: An Information-Theoretic View of
   Hallucination", arXiv:2610.16233 (v1), https://arxiv.org/abs/2610.16233v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Papers.arxiv_2610_16233.Preliminaries
public import Papers.arxiv_2610_16233.RandomFactBase
public import Papers.arxiv_2610_16233.WeightedJS

import PaperLib.InformationTheory.Entropy.Conditional
import Papers.arxiv_2610_16233.CondMutualInfo
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Sparse Random-Fact Hallucination Lower Bound and Calibrated ROC Trade-Offs

This module builds on `RandomFactBase` to formalize the sparse-limit random-fact hallucination
lower bound (Theorem 3.3), the calibrated finite-density ROC bounds (Appendix B, Corollary B.1),
and concrete non-vacuity and intended-domain witnesses for *Learning Rules, Memorizing Facts: An
Information-Theoretic View of Hallucination* (`arXiv:2610.16233v1`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_16233.liminf_falsePositive_ge_exp_of_klDiv_bound`,
  `Papers.arxiv_2610_16233.klDiv_bernoulliProb_le_of_tendsto`,
  `Papers.arxiv_2610_16233.fprRandomFact_liminf`,
  `Papers.arxiv_2610_16233.fprRandomFact_of_tendsto`,
  `Papers.arxiv_2610_16233.fprRandomFact_perfectRecall`:
  sparse-limit recall–hallucination lower bound $\liminf \beta_{\tau_t} \ge
  \exp(-(R + h(\alpha)) / \alpha)$, converging-pair KL bound, and perfect-recall specialization
  $\beta \ge e^{-R}$.
* `Papers.arxiv_2610_16233.IsPerfectlyCalibrated`,
  `Papers.arxiv_2610_16233.acceptedPrecision_ge_threshold`,
  `Papers.arxiv_2610_16233.mutualInfoRV_eq_binEntropy_sub_integral_of_calibrated`,
  `Papers.arxiv_2610_16233.calibratedROC`:
  perfect binary calibration, precision lower bound $\mathbb P(U = 1 \mid T \ge \tau) \ge \tau$,
  calibrated mutual-information identity $I_P(U; T) = h(\rho) - \mathbb E[h(T)]$, and finite-density
  ROC sandwich.
* `Papers.arxiv_2610_16233.exists_calibrated_oracle_witness`,
  `Papers.arxiv_2610_16233.exists_nontrivial_calibrated_roc_witness`,
  `Papers.arxiv_2610_16233.exists_nontrivial_fprRandomFact_witness`:
  oracle, nontrivial imperfectly-informed calibrated, and random-fact sequence witnesses.

## Source correspondence

* `CMI_framework.tex`: sparse
  random-fact hallucination lower bound (Theorem 3.3).
* `Appendix.tex` (Appendix B & Appendix D, Lines 354–441): sparse-limit
  KL/exponential lower-bound proof and
  calibrated ROC bounds (Corollary B.1).

## Formalization Notes

None.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2610_16233

/-! ### 1. Sparse-limit random-fact hallucination lower bound (Theorem 3.3) -/

section SparseRandomFactLowerBound

private lemma klDiv_bernoulliProb_eq_real {α m : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hm : m ∈ Set.Ioo (0 : ℝ) 1) :
    klDiv (bernoulliProb α) (bernoulliProb m) =
      ENNReal.ofReal (-Real.binEntropy α - α * Real.log m - (1 - α) * Real.log (1 - m)) := by
  rw [klDiv_bernoulliProb_of_mem_Ioo hα hm]
  congr 1
  have h1 : α * Real.log (α / m) = α * Real.log α - α * Real.log m := by
    rcases hα.1.eq_or_lt with rfl | hα0
    · simp
    · rw [Real.log_div hα0.ne' hm.1.ne']; ring
  have h2 : (1 - α) * Real.log ((1 - α) / (1 - m)) =
      (1 - α) * Real.log (1 - α) - (1 - α) * Real.log (1 - m) := by
    rcases hα.2.eq_or_lt with rfl | hα1
    · simp
    · rw [Real.log_div (sub_pos.mpr hα1).ne' (sub_pos.mpr hm.2).ne']; ring
  rw [h1, h2, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]
  ring

private lemma real_kl_bernoulli_nonneg {α m : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hm : m ∈ Set.Ioo (0 : ℝ) 1) :
    0 ≤ -Real.binEntropy α - α * Real.log m - (1 - α) * Real.log (1 - m) := by
  have h1 : 0 ≤ -Real.binEntropy α - α * Real.log m - (1 - α) * Real.log (1 - m) ↔
      0 ≤ α * Real.log (α / m) + (1 - α) * Real.log ((1 - α) / (1 - m)) := by
    have ha : α * Real.log (α / m) = α * Real.log α - α * Real.log m := by
      rcases hα.1.eq_or_lt with rfl | hα0
      · simp
      · rw [Real.log_div hα0.ne' hm.1.ne']; ring
    have hb : (1 - α) * Real.log ((1 - α) / (1 - m)) =
        (1 - α) * Real.log (1 - α) - (1 - α) * Real.log (1 - m) := by
      rcases hα.2.eq_or_lt with rfl | hα1
      · simp
      · rw [Real.log_div (sub_pos.mpr hα1).ne' (sub_pos.mpr hm.2).ne']; ring
    rw [ha, hb, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]
    constructor <;> intro h <;> linarith
  rw [h1]
  have hle := ofReal_two_mul_sq_sub_le_binaryKL ⟨α, hα⟩ ⟨m, hm.1.le, hm.2.le⟩
  rw [binaryKL_of_pos_of_lt_one ⟨α, hα⟩ hm.1 hm.2] at hle
  by_contra! hneg
  rw [ENNReal.ofReal_of_nonpos hneg.le, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hle
  have heq : α = m := by nlinarith [sq_nonneg (α - m)]
  subst heq
  simp [hm.1.ne', (sub_pos.mpr hm.2).ne'] at hneg

/-- Pure-limit exponential lower bound on $\liminf_{t\to\infty} \beta_t$: given sequences
$\alpha_t, \beta_t \in [0, 1]$, $\rho_t \in (0, 1)$, $\rho_t \to 0$, $e_t \to 0$, $R \ge 0$,
satisfying $D_{\mathrm{KL}}(\mathrm{Bern}(\alpha_t) \Vert \mathrm{Bern}(\rho_t \alpha_t +
(1-\rho_t)\beta_t)) \le R + e_t$ and $\alpha_t \to \alpha \in (0, 1]$, we have
$\exp(-(R + h(\alpha)) / \alpha) \le \liminf_{t\to\infty} \beta_t$. -/
theorem liminf_falsePositive_ge_exp_of_klDiv_bound
    {αs βs ρs errs : ℕ → ℝ} {α R : ℝ}
    (hα_mem : ∀ᶠ t in atTop, αs t ∈ Set.Icc (0 : ℝ) 1)
    (hβ_mem : ∀ᶠ t in atTop, βs t ∈ Set.Icc (0 : ℝ) 1)
    (hρ_mem : ∀ᶠ t in atTop, ρs t ∈ Set.Ioo (0 : ℝ) 1)
    (hρ_lim : Tendsto ρs atTop (𝓝 0))
    (herr_lim : Tendsto errs atTop (𝓝 0))
    (hα_lim : Tendsto αs atTop (𝓝 α))
    (hα_pos : 0 < α) (hα_le1 : α ≤ 1) (hR : 0 ≤ R)
    (hkl : ∀ᶠ t in atTop,
      klDiv (bernoulliProb (αs t)) (bernoulliProb (ρs t * αs t + (1 - ρs t) * βs t)) ≤
        ENNReal.ofReal (R + errs t)) :
    Real.exp (-(R + Real.binEntropy α) / α) ≤ Filter.liminf βs atTop := by
  set L : ℝ := Real.exp (-(R + Real.binEntropy α) / α)
  have hL_le1 : L ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (add_nonneg hR (Real.binEntropy_nonneg hα_pos.le hα_le1))) hα_pos.le
  have hcob_bdd : Filter.IsCoboundedUnder (· ≥ ·) atTop βs := by
    refine Filter.IsBoundedUnder.isCoboundedUnder_ge ⟨1, ?_⟩
    rw [Filter.eventually_map]
    exact hβ_mem.mono fun _ h ↦ h.2
  refine le_of_forall_lt_imp_le_of_dense fun b hb ↦ Filter.le_liminf_of_le hcob_bdd ?_
  by_cases hb0 : b ≤ 0
  · filter_upwards [hβ_mem] with t ht
    exact hb0.trans ht.1
  · push Not at hb0
    set b' : ℝ := (b + L) / 2
    have hb'_gt_b : b < b' := by dsimp [b']; linarith
    have hb'_lt_L : b' < L := by dsimp [b']; linarith
    have hb'_pos : 0 < b' := by linarith
    have hb'_lt1 : b' < 1 := lt_of_lt_of_le hb'_lt_L hL_le1
    have hlog_strict : R < -Real.binEntropy α - α * Real.log b' := by
      have hlog_lt : Real.log b' < Real.log L := Real.log_lt_log hb'_pos hb'_lt_L
      rw [Real.log_exp] at hlog_lt
      have hmul : α * Real.log b' < -(R + Real.binEntropy α) := by
        calc α * Real.log b' < α * (-(R + Real.binEntropy α) / α) :=
              mul_lt_mul_of_pos_left hlog_lt hα_pos
          _ = -(R + Real.binEntropy α) := mul_div_cancel₀ _ hα_pos.ne'
      linarith
    have hlim_lhs : Tendsto (fun t ↦ -Real.binEntropy (αs t) - αs t * Real.log b') atTop
        (𝓝 (-Real.binEntropy α - α * Real.log b')) :=
      ((Real.binEntropy_continuous.tendsto α).comp hα_lim |>.neg).sub
        (hα_lim.mul tendsto_const_nhds)
    have hlim_rhs : Tendsto (fun t ↦ R + errs t) atTop (𝓝 R) := by
      simpa using tendsto_const_nhds.add herr_lim
    have hev_strict : ∀ᶠ t in atTop,
        R + errs t < -Real.binEntropy (αs t) - αs t * Real.log b' := by
      have hdiff : Tendsto (fun t ↦
          (-Real.binEntropy (αs t) - αs t * Real.log b') - (R + errs t)) atTop
          (𝓝 ((-Real.binEntropy α - α * Real.log b') - R)) := hlim_lhs.sub hlim_rhs
      have hpos : 0 < (-Real.binEntropy α - α * Real.log b') - R := sub_pos.mpr hlog_strict
      filter_upwards [hdiff.eventually (lt_mem_nhds hpos)] with t ht
      linarith
    have hev_m : ∀ᶠ t in atTop, ρs t * αs t + (1 - ρs t) * b ≤ b' := by
      have hlim_m : Tendsto (fun t ↦ ρs t * αs t + (1 - ρs t) * b) atTop (𝓝 b) := by
        simpa using (hρ_lim.mul hα_lim).add
          (((tendsto_const_nhds (x := (1 : ℝ))).sub hρ_lim).mul_const b)
      exact hlim_m.eventually (ge_mem_nhds hb'_gt_b)
    have hev_αpos : ∀ᶠ t in atTop, 0 < αs t := hα_lim.eventually (lt_mem_nhds hα_pos)
    have hev_lhs_pos : ∀ᶠ t in atTop, 0 < -Real.binEntropy (αs t) - αs t * Real.log b' :=
      hlim_lhs.eventually (lt_mem_nhds (hR.trans_lt hlog_strict))
    filter_upwards [hα_mem, hβ_mem, hρ_mem, hkl, hev_strict, hev_m, hev_αpos, hev_lhs_pos] with
      t hαt hβt hρt hklt hst hm_b hαt_pos hpos_strict
    by_contra! hbt_lt
    set m : ℝ := ρs t * αs t + (1 - ρs t) * βs t
    have hm_nn : 0 ≤ m :=
      add_nonneg (mul_nonneg hρt.1.le hαt.1) (mul_nonneg (sub_nonneg.mpr hρt.2.le) hβt.1)
    have hm_le_b' : m ≤ b' := by
      have hmono : (1 - ρs t) * βs t ≤ (1 - ρs t) * b :=
        mul_le_mul_of_nonneg_left hbt_lt.le (sub_nonneg.mpr hρt.2.le)
      dsimp [m]
      linarith
    have hm_lt1 : m < 1 := lt_of_le_of_lt hm_le_b' hb'_lt1
    rcases hm_nn.eq_or_lt with hm0 | hm_pos
    · have htop : klDiv (bernoulliProb (αs t)) (bernoulliProb m) = ∞ := by
        rw [bernoulliProb_eq_bernoulliMeasure ⟨αs t, hαt⟩,
          bernoulliProb_eq_bernoulliMeasure ⟨m, hm_nn, hm_lt1.le⟩, ← binaryKL_def,
          show (⟨m, hm_nn, hm_lt1.le⟩ : unitInterval) = 0 from Subtype.ext hm0.symm,
          binaryKL_zero_right]
        have hne0 : (⟨αs t, hαt⟩ : unitInterval) ≠ 0 := fun h ↦
          hαt_pos.ne' (congrArg (fun x : unitInterval ↦ (x : ℝ)) h)
        rw [ite_eq_right]
        exact fun h ↦ absurd h hne0
      rw [htop] at hklt
      exact ENNReal.top_ne_ofReal (le_antisymm hklt le_top)
    · have hm_ioo : m ∈ Set.Ioo (0 : ℝ) 1 := ⟨hm_pos, hm_lt1⟩
      rw [klDiv_bernoulliProb_eq_real hαt hm_ioo] at hklt
      have hkl_real_le :
          -Real.binEntropy (αs t) - αs t * Real.log m - (1 - αs t) * Real.log (1 - m) ≤
            max 0 (R + errs t) := by
        exact (ENNReal.ofReal_le_ofReal_iff (le_max_left 0 (R + errs t))).mp
          (hklt.trans (ENNReal.ofReal_le_ofReal (le_max_right 0 (R + errs t))))
      have hlog_m : -Real.log b' ≤ -Real.log m :=
        neg_le_neg (Real.log_le_log hm_pos hm_le_b')
      have hterm1 : -(αs t * Real.log b') ≤ -(αs t * Real.log m) := by
        have := mul_le_mul_of_nonneg_left hlog_m hαt.1
        linarith
      have hterm2 : 0 ≤ -(1 - αs t) * Real.log (1 - m) := by
        have h1m_pos : 0 < 1 - m := sub_pos.mpr hm_lt1
        have h1m_le1 : 1 - m ≤ 1 := by linarith
        have hlog_neg : Real.log (1 - m) ≤ 0 := Real.log_nonpos h1m_pos.le h1m_le1
        have hprod := mul_nonneg (sub_nonneg.mpr hαt.2) (neg_nonneg.mpr hlog_neg)
        linarith
      have hge_max : max 0 (R + errs t) < -Real.binEntropy (αs t) - αs t * Real.log b' :=
        max_lt hpos_strict hst
      linarith

/-- Converging-pair KL bound and exponential lower bound from
`liminf_falsePositive_ge_exp_of_klDiv_bound`: if `αs t → α ∈ (0, 1]` and `βs t → β`, then
`klDiv (bernoulliProb α) (bernoulliProb β) ≤ ENNReal.ofReal R` and
`Real.exp (-(R + Real.binEntropy α) / α) ≤ β`. -/
theorem klDiv_bernoulliProb_le_of_tendsto
    {αs βs ρs errs : ℕ → ℝ} {α β R : ℝ}
    (hα_mem : ∀ᶠ t in atTop, αs t ∈ Set.Icc (0 : ℝ) 1)
    (hβ_mem : ∀ᶠ t in atTop, βs t ∈ Set.Icc (0 : ℝ) 1)
    (hρ_mem : ∀ᶠ t in atTop, ρs t ∈ Set.Ioo (0 : ℝ) 1)
    (hρ_lim : Tendsto ρs atTop (𝓝 0))
    (herr_lim : Tendsto errs atTop (𝓝 0))
    (hα_lim : Tendsto αs atTop (𝓝 α))
    (hβ_lim : Tendsto βs atTop (𝓝 β))
    (hα_pos : 0 < α) (hα_le1 : α ≤ 1) (hR : 0 ≤ R)
    (hkl : ∀ᶠ t in atTop,
      klDiv (bernoulliProb (αs t)) (bernoulliProb (ρs t * αs t + (1 - ρs t) * βs t)) ≤
        ENNReal.ofReal (R + errs t)) :
    klDiv (bernoulliProb α) (bernoulliProb β) ≤ ENNReal.ofReal R ∧
      Real.exp (-(R + Real.binEntropy α) / α) ≤ β := by
  have hexp_le : Real.exp (-(R + Real.binEntropy α) / α) ≤ β := by
    have hlim := liminf_falsePositive_ge_exp_of_klDiv_bound hα_mem hβ_mem hρ_mem hρ_lim herr_lim
      hα_lim hα_pos hα_le1 hR hkl
    rwa [hβ_lim.liminf_eq] at hlim
  have hβ_pos : 0 < β := lt_of_lt_of_le (Real.exp_pos _) hexp_le
  have hβ_le1 : β ≤ 1 := le_of_tendsto hβ_lim (hβ_mem.mono fun _ h ↦ h.2)
  refine ⟨?_, hexp_le⟩
  have hm_lim : Tendsto (fun t ↦ ρs t * αs t + (1 - ρs t) * βs t) atTop (𝓝 β) := by
    simpa using (hρ_lim.mul hα_lim).add
      (((tendsto_const_nhds (x := (1 : ℝ))).sub hρ_lim).mul hβ_lim)
  rcases hβ_le1.eq_or_lt with rfl | hβ_lt1
  · by_cases hα1 : α = 1
    · subst hα1; simp
    · exfalso
      have hα_lt1 : α < 1 := lt_of_le_of_ne hα_le1 hα1
      have h1α_pos : 0 < 1 - α := sub_pos.mpr hα_lt1
      have hm_pos_ev : ∀ᶠ t in atTop, 0 < ρs t * αs t + (1 - ρs t) * βs t :=
        hm_lim.eventually (lt_mem_nhds zero_lt_one)
      have hα_lt1_ev : ∀ᶠ t in atTop, αs t < 1 := hα_lim.eventually (gt_mem_nhds hα_lt1)
      have h1m_lim : Tendsto (fun t ↦ 1 - (ρs t * αs t + (1 - ρs t) * βs t)) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hm_lim
      have hlog1m : Tendsto (fun t ↦ -Real.log (1 - (ρs t * αs t + (1 - ρs t) * βs t)))
          atTop atTop :=
        tendsto_neg_atTop_iff.mpr (Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
          ⟨h1m_lim, by
            filter_upwards [hρ_mem, hβ_mem, hα_lt1_ev] with t hρt hβt hαt
            have hlt : ρs t * αs t + (1 - ρs t) * βs t < 1 := by
              nlinarith [hρt.1, hρt.2, hβt.2, hαt]
            exact sub_pos.mpr hlt⟩))
      have hterm3 : Tendsto (fun t ↦ (1 - αs t) *
          (-Real.log (1 - (ρs t * αs t + (1 - ρs t) * βs t)))) atTop atTop :=
        Filter.Tendsto.pos_mul_atTop h1α_pos (tendsto_const_nhds.sub hα_lim) hlog1m
      have hterm12 : Tendsto (fun t ↦ -Real.binEntropy (αs t) -
          αs t * Real.log (ρs t * αs t + (1 - ρs t) * βs t)) atTop (𝓝 (-Real.binEntropy α)) := by
        have ha : Tendsto (fun t ↦ -Real.binEntropy (αs t)) atTop (𝓝 (-Real.binEntropy α)) :=
          (Real.binEntropy_continuous.tendsto α).comp hα_lim |>.neg
        have hb : Tendsto (fun t ↦ αs t * Real.log (ρs t * αs t + (1 - ρs t) * βs t)) atTop
            (𝓝 (α * Real.log 1)) :=
          hα_lim.mul ((Real.continuousAt_log one_ne_zero).tendsto.comp hm_lim)
        simpa [Real.log_one, mul_zero, sub_zero] using ha.sub hb
      have hlhs_top : Tendsto (fun t ↦ -Real.binEntropy (αs t) -
          αs t * Real.log (ρs t * αs t + (1 - ρs t) * βs t) -
          (1 - αs t) * Real.log (1 - (ρs t * αs t + (1 - ρs t) * βs t))) atTop atTop := by
        have hsum := hterm12.add_atTop hterm3
        refine hsum.congr (fun t ↦ by ring)
      have hrhs_lim : Tendsto (fun t ↦ R + errs t) atTop (𝓝 R) := by
        simpa using tendsto_const_nhds.add herr_lim
      have hgt_ev : ∀ᶠ t in atTop, max 0 (R + errs t) < -Real.binEntropy (αs t) -
          αs t * Real.log (ρs t * αs t + (1 - ρs t) * βs t) -
          (1 - αs t) * Real.log (1 - (ρs t * αs t + (1 - ρs t) * βs t)) := by
        filter_upwards [hlhs_top.eventually_gt_atTop (max 0 (R + 1)),
          hrhs_lim.eventually (gt_mem_nhds (by linarith : R < R + 1))] with t h1 h2
        have hm1 : max 0 (R + errs t) ≤ max 0 (R + 1) := max_le_max_left 0 h2.le
        linarith
      obtain ⟨t, hαt, hβt, hρt, hm_p, hα_l1, hklt, hgt⟩ :=
        (hα_mem.and (hβ_mem.and (hρ_mem.and (hm_pos_ev.and (hα_lt1_ev.and
          (hkl.and hgt_ev)))))).exists
      have hm_lt1 : ρs t * αs t + (1 - ρs t) * βs t < 1 := by
        nlinarith [hρt.1, hρt.2, hβt.2, hα_l1]
      have hm_ioo : ρs t * αs t + (1 - ρs t) * βs t ∈ Set.Ioo (0 : ℝ) 1 := ⟨hm_p, hm_lt1⟩
      rw [klDiv_bernoulliProb_eq_real hαt hm_ioo] at hklt
      have hreal_le := (ENNReal.ofReal_le_ofReal_iff (le_max_left 0 (R + errs t))).mp
        (hklt.trans (ENNReal.ofReal_le_ofReal (le_max_right 0 (R + errs t))))
      linarith
  · have hβ_ioo : β ∈ Set.Ioo (0 : ℝ) 1 := ⟨hβ_pos, hβ_lt1⟩
    have hm_ioo : ∀ᶠ t in atTop, ρs t * αs t + (1 - ρs t) * βs t ∈ Set.Ioo (0 : ℝ) 1 :=
      hm_lim.eventually (Ioo_mem_nhds hβ_ioo.1 hβ_ioo.2)
    have hval_lim :
        Tendsto (fun t ↦ -Real.binEntropy (αs t) -
            αs t * Real.log (ρs t * αs t + (1 - ρs t) * βs t) -
            (1 - αs t) * Real.log (1 - (ρs t * αs t + (1 - ρs t) * βs t))) atTop
          (𝓝 (-Real.binEntropy α - α * Real.log β - (1 - α) * Real.log (1 - β))) := by
      have h1 : Tendsto (fun t ↦ -Real.binEntropy (αs t)) atTop (𝓝 (-Real.binEntropy α)) :=
        (Real.binEntropy_continuous.tendsto α).comp hα_lim |>.neg
      have h2 : Tendsto (fun t ↦ αs t * Real.log (ρs t * αs t + (1 - ρs t) * βs t)) atTop
          (𝓝 (α * Real.log β)) :=
        hα_lim.mul ((Real.continuousAt_log hβ_pos.ne').tendsto.comp hm_lim)
      have h3 : Tendsto (fun t ↦ (1 - αs t) * Real.log (1 - (ρs t * αs t + (1 - ρs t) * βs t)))
          atTop (𝓝 ((1 - α) * Real.log (1 - β))) :=
        (tendsto_const_nhds.sub hα_lim).mul
          ((Real.continuousAt_log (sub_pos.mpr hβ_lt1).ne').tendsto.comp
            (tendsto_const_nhds.sub hm_lim))
      exact (h1.sub h2).sub h3
    have hle_R : -Real.binEntropy α - α * Real.log β - (1 - α) * Real.log (1 - β) ≤ R := by
      have hmax_lim : Tendsto (fun t ↦ max 0 (R + errs t)) atTop (𝓝 (max 0 R)) :=
        (continuous_const.max continuous_id).tendsto R |>.comp
          (by simpa using tendsto_const_nhds.add herr_lim)
      rw [max_eq_right hR] at hmax_lim
      refine le_of_tendsto_of_tendsto hval_lim hmax_lim ?_
      filter_upwards [hα_mem, hm_ioo, hkl] with t hαt hm_t hklt
      rw [klDiv_bernoulliProb_eq_real hαt hm_t] at hklt
      exact (ENNReal.ofReal_le_ofReal_iff (le_max_left 0 (R + errs t))).mp
        (hklt.trans (ENNReal.ofReal_le_ofReal (le_max_right 0 (R + errs t))))
    rw [klDiv_bernoulliProb_eq_real ⟨hα_pos.le, hα_le1⟩ hβ_ioo]
    exact ENNReal.ofReal_le_ofReal hle_R

/-- **Sparse Random-Fact Hallucination Lower Bound (`liminf` form)**: along any sequence of
random-fact models $(N_t, n_t, K^{(t)}, T^{(t)}, J^{(t)}, \tau_t)$ with $1 \le n_t < N_t$,
$n_t \to \infty$, $\rho_t = n_t / N_t \to 0$, and bounded normalized score information
$\frac{1}{n_t} I(T^{(t)}; K^{(t)}) \le R$, if $\alpha_{\tau_t} \to \alpha \in (0, 1]$, then
$\exp(-(R + h(\alpha)) / \alpha) \le \liminf_{t \to \infty} \beta_{\tau_t}$. -/
theorem fprRandomFact_liminf
    {Ωs : ℕ → Type*} [∀ t, MeasurableSpace (Ωs t)]
    {Ps : ∀ t, Measure (Ωs t)} [∀ t, IsProbabilityMeasure (Ps t)]
    {N n : ℕ → ℕ} (hn_pos : ∀ᶠ t in atTop, 1 ≤ n t ∧ n t < N t)
    (hn_top : Tendsto n atTop atTop)
    (hρ_lim : Tendsto (fun t ↦ selectorDensity (N t) (n t)) atTop (𝓝 0))
    {K : ∀ t, Ωs t → Selector (N t) (n t)}
    {T_vec : ∀ t, Ωs t → (Fin (N t) → ℝ)}
    {J : ∀ t, Ωs t → Fin (N t)}
    (hK : ∀ t, Measurable (K t)) (hT : ∀ t, Measurable (T_vec t)) (hJ : ∀ t, Measurable (J t))
    (hK_law : ∀ᶠ t in atTop, (Ps t).map (K t) = uniformSelectorMeasure (N t) (n t))
    (hJ_law : ∀ᶠ t in atTop, (Ps t).map (J t) = uniformOn (Set.univ : Set (Fin (N t))))
    (hind : ∀ᶠ t in atTop, J t ⟂ᵢ[Ps t] (fun ω ↦ (K t ω, T_vec t ω)))
    (τ : ℕ → ℝ) {R α : ℝ}
    (hbudget : ∀ᶠ t in atTop, (mutualInfoRV (T_vec t) (K t) (Ps t)).toReal / (n t : ℝ) ≤ R)
    (hα_lim : Tendsto (fun t ↦ factRecall (fun ω ↦ membershipIndicator (J t ω) (K t ω))
      (fun ω ↦ T_vec t ω (J t ω)) (Ps t) (τ t)) atTop (𝓝 α))
    (hα_pos : 0 < α) (hα_le1 : α ≤ 1) :
    Real.exp (-(R + Real.binEntropy α) / α) ≤
      Filter.liminf (fun t ↦ falsePositiveRate (fun ω ↦ membershipIndicator (J t ω) (K t ω))
        (fun ω ↦ T_vec t ω (J t ω)) (Ps t) (τ t)) atTop := by
  have hR_nn : 0 ≤ R := by
    obtain ⟨t, hbt⟩ := hbudget.exists
    exact le_trans (div_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)) hbt
  have herr_lim := tendsto_mul_binEntropy_sub_log_choose_div hn_pos hn_top
  refine liminf_falsePositive_ge_exp_of_klDiv_bound
    (Eventually.of_forall fun t ↦ factRecall_mem_Icc (τ t))
    (Eventually.of_forall fun t ↦ falsePositiveRate_mem_Icc (τ t))
    (hn_pos.mono fun t ⟨ht1, htN⟩ ↦ selectorDensity_mem_Ioo ht1 htN)
    hρ_lim herr_lim hα_lim hα_pos hα_le1 hR_nn ?_
  filter_upwards [hn_pos, hK_law, hJ_law, hind, hbudget] with t ⟨ht1, htN⟩ hKt hJt hindt hbt
  have hbd := (klDiv_bernoulliProb_le_randomFact_budget ht1 htN (hK t) (hT t) (hJ t)
    hKt hJt hindt (τ t)).2
  refine hbd.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [selectorDensity_def]
  linarith

/-- **Sparse Random-Fact Hallucination Lower Bound (converging-pair form)**: under the assumptions
of `fprRandomFact_liminf`, if additionally $\beta_{\tau_t} \to \beta$, then
$D_{\mathrm{KL}}(\mathrm{Bern}(\alpha) \Vert \mathrm{Bern}(\beta)) \le R$ and
$\exp(-(R + h(\alpha)) / \alpha) \le \beta$. -/
theorem fprRandomFact_of_tendsto
    {Ωs : ℕ → Type*} [∀ t, MeasurableSpace (Ωs t)]
    {Ps : ∀ t, Measure (Ωs t)} [∀ t, IsProbabilityMeasure (Ps t)]
    {N n : ℕ → ℕ} (hn_pos : ∀ᶠ t in atTop, 1 ≤ n t ∧ n t < N t)
    (hn_top : Tendsto n atTop atTop)
    (hρ_lim : Tendsto (fun t ↦ selectorDensity (N t) (n t)) atTop (𝓝 0))
    {K : ∀ t, Ωs t → Selector (N t) (n t)}
    {T_vec : ∀ t, Ωs t → (Fin (N t) → ℝ)}
    {J : ∀ t, Ωs t → Fin (N t)}
    (hK : ∀ t, Measurable (K t)) (hT : ∀ t, Measurable (T_vec t)) (hJ : ∀ t, Measurable (J t))
    (hK_law : ∀ᶠ t in atTop, (Ps t).map (K t) = uniformSelectorMeasure (N t) (n t))
    (hJ_law : ∀ᶠ t in atTop, (Ps t).map (J t) = uniformOn (Set.univ : Set (Fin (N t))))
    (hind : ∀ᶠ t in atTop, J t ⟂ᵢ[Ps t] (fun ω ↦ (K t ω, T_vec t ω)))
    (τ : ℕ → ℝ) {R α β : ℝ}
    (hbudget : ∀ᶠ t in atTop, (mutualInfoRV (T_vec t) (K t) (Ps t)).toReal / (n t : ℝ) ≤ R)
    (hα_lim : Tendsto (fun t ↦ factRecall (fun ω ↦ membershipIndicator (J t ω) (K t ω))
      (fun ω ↦ T_vec t ω (J t ω)) (Ps t) (τ t)) atTop (𝓝 α))
    (hβ_lim : Tendsto (fun t ↦ falsePositiveRate (fun ω ↦ membershipIndicator (J t ω) (K t ω))
      (fun ω ↦ T_vec t ω (J t ω)) (Ps t) (τ t)) atTop (𝓝 β))
    (hα_pos : 0 < α) (hα_le1 : α ≤ 1) :
    klDiv (bernoulliProb α) (bernoulliProb β) ≤ ENNReal.ofReal R ∧
      Real.exp (-(R + Real.binEntropy α) / α) ≤ β := by
  have hR_nn : 0 ≤ R := by
    obtain ⟨t, hbt⟩ := hbudget.exists
    exact le_trans (div_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)) hbt
  have herr_lim := tendsto_mul_binEntropy_sub_log_choose_div hn_pos hn_top
  refine klDiv_bernoulliProb_le_of_tendsto
    (Eventually.of_forall fun t ↦ factRecall_mem_Icc (τ t))
    (Eventually.of_forall fun t ↦ falsePositiveRate_mem_Icc (τ t))
    (hn_pos.mono fun t ⟨ht1, htN⟩ ↦ selectorDensity_mem_Ioo ht1 htN)
    hρ_lim herr_lim hα_lim hβ_lim hα_pos hα_le1 hR_nn ?_
  filter_upwards [hn_pos, hK_law, hJ_law, hind, hbudget] with t ⟨ht1, htN⟩ hKt hJt hindt hbt
  have hbd := (klDiv_bernoulliProb_le_randomFact_budget ht1 htN (hK t) (hT t) (hJ t)
    hKt hJt hindt (τ t)).2
  refine hbd.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [selectorDensity_def]
  linarith

/-- **Perfect-recall specialization**: when $\alpha_{\tau_t} \to 1$ in the sparse random-fact
limit under budget $\frac{1}{n_t} I(T^{(t)}; K^{(t)}) \le R$, we have
$\exp(-R) \le \liminf_{t \to \infty} \beta_{\tau_t}$. -/
theorem fprRandomFact_perfectRecall
    {Ωs : ℕ → Type*} [∀ t, MeasurableSpace (Ωs t)]
    {Ps : ∀ t, Measure (Ωs t)} [∀ t, IsProbabilityMeasure (Ps t)]
    {N n : ℕ → ℕ} (hn_pos : ∀ᶠ t in atTop, 1 ≤ n t ∧ n t < N t)
    (hn_top : Tendsto n atTop atTop)
    (hρ_lim : Tendsto (fun t ↦ selectorDensity (N t) (n t)) atTop (𝓝 0))
    {K : ∀ t, Ωs t → Selector (N t) (n t)}
    {T_vec : ∀ t, Ωs t → (Fin (N t) → ℝ)}
    {J : ∀ t, Ωs t → Fin (N t)}
    (hK : ∀ t, Measurable (K t)) (hT : ∀ t, Measurable (T_vec t)) (hJ : ∀ t, Measurable (J t))
    (hK_law : ∀ᶠ t in atTop, (Ps t).map (K t) = uniformSelectorMeasure (N t) (n t))
    (hJ_law : ∀ᶠ t in atTop, (Ps t).map (J t) = uniformOn (Set.univ : Set (Fin (N t))))
    (hind : ∀ᶠ t in atTop, J t ⟂ᵢ[Ps t] (fun ω ↦ (K t ω, T_vec t ω)))
    (τ : ℕ → ℝ) {R : ℝ}
    (hbudget : ∀ᶠ t in atTop, (mutualInfoRV (T_vec t) (K t) (Ps t)).toReal / (n t : ℝ) ≤ R)
    (hα_lim : Tendsto (fun t ↦ factRecall (fun ω ↦ membershipIndicator (J t ω) (K t ω))
      (fun ω ↦ T_vec t ω (J t ω)) (Ps t) (τ t)) atTop (𝓝 1)) :
    Real.exp (-R) ≤
      Filter.liminf (fun t ↦ falsePositiveRate (fun ω ↦ membershipIndicator (J t ω) (K t ω))
        (fun ω ↦ T_vec t ω (J t ω)) (Ps t) (τ t)) atTop := by
  have h := fprRandomFact_liminf hn_pos hn_top hρ_lim hK hT hJ hK_law hJ_law hind τ hbudget
    hα_lim zero_lt_one le_rfl
  simpa [Real.binEntropy_one] using h

end SparseRandomFactLowerBound

/-! ### 2. Perfect calibration and finite-density ROC bounds (Appendix B) -/

section CalibratedROC

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Perfect binary calibration of a $[0, 1]$-valued score $T$ with respect to binary truth $U$:
$T \in [0, 1]$ a.s. and $\mathbb E[\mathbf{1}\{U = \mathrm{true}\} \mid \sigma(T)] = T$ a.s. -/
@[nolint defsWithUnderscore]
def IsPerfectlyCalibrated (U : Ω → Bool) (T : Ω → ℝ) (P : Measure Ω) : Prop :=
  (∀ᵐ ω ∂P, T ω ∈ Set.Icc (0 : ℝ) 1) ∧
    P[fun ω ↦ if U ω then (1 : ℝ) else 0 | MeasurableSpace.comap T inferInstance] =ᵐ[P] T

/-- Definitional unfolding of `IsPerfectlyCalibrated`. -/
theorem isPerfectlyCalibrated_def (U : Ω → Bool) (T : Ω → ℝ) (P : Measure Ω) :
    IsPerfectlyCalibrated U T P ↔
      (∀ᵐ ω ∂P, T ω ∈ Set.Icc (0 : ℝ) 1) ∧
        P[fun ω ↦ if U ω then (1 : ℝ) else 0 | MeasurableSpace.comap T inferInstance] =ᵐ[P] T :=
  Iff.rfl

/-- Integral characterization of `IsPerfectlyCalibrated`: for measurable `U` and `T` on a
probability space, `IsPerfectlyCalibrated U T P` holds iff $T \in [0, 1]$ a.s. and
$\int_{T^{-1}(A)} \mathbf{1}\{U = \mathrm{true}\}\,\mathrm{d}P = \int_{T^{-1}(A)} T\,\mathrm{d}P$
for every Borel set $A \subseteq \mathbb R$. -/
theorem isPerfectlyCalibrated_iff_setIntegral {U : Ω → Bool} {T : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : Measurable U) (hT : Measurable T) :
    IsPerfectlyCalibrated U T P ↔
      (∀ᵐ ω ∂P, T ω ∈ Set.Icc (0 : ℝ) 1) ∧
        ∀ A : Set ℝ, MeasurableSet A →
          ∫ ω in T ⁻¹' A, (if U ω then (1 : ℝ) else 0) ∂P = ∫ ω in T ⁻¹' A, T ω ∂P := by
  let f : Ω → ℝ := fun ω ↦ if U ω then (1 : ℝ) else 0
  have hf_meas : Measurable f :=
    Measurable.ite (hU (measurableSet_singleton true)) measurable_const measurable_const
  have hf_int : Integrable f P :=
    Integrable.of_mem_Icc 0 1 hf_meas.aemeasurable
      (Eventually.of_forall fun ω ↦ by dsimp [f]; split_ifs <;> norm_num)
  have hmT : MeasurableSpace.comap T inferInstance ≤ ‹MeasurableSpace Ω› := hT.comap_le
  have : SigmaFinite (P.trim hmT) := inferInstance
  rw [isPerfectlyCalibrated_def]
  refine and_congr_right fun hT_Icc ↦ ⟨fun hce A hA ↦ ?_, fun hset ↦ ?_⟩
  · have hs_mT : MeasurableSet[MeasurableSpace.comap T inferInstance] (T ⁻¹' A) := ⟨A, hA, rfl⟩
    rw [← setIntegral_condExp hmT hf_int hs_mT]
    exact setIntegral_congr_ae (hT hA) (hce.mono fun _ hx _ ↦ hx)
  · have hT_int : Integrable T P := Integrable.of_mem_Icc 0 1 hT.aemeasurable hT_Icc
    have hT_sm : StronglyMeasurable[MeasurableSpace.comap T inferInstance] T :=
      (measurable_iff_comap_le.mpr le_rfl).stronglyMeasurable
    refine (ae_eq_condExp_of_forall_setIntegral_eq hmT hf_int
      (fun _ _ _ ↦ hT_int.integrableOn) ?_ hT_sm.aestronglyMeasurable).symm
    rintro s ⟨A, hA, rfl⟩ _
    exact (hset A hA).symm

/-- Precision lower bound under perfect calibration: whenever $P(T \ge \tau) > 0$,
$\mathbb P(U = \mathrm{true} \mid T \ge \tau) \ge \tau$. -/
theorem acceptedPrecision_ge_threshold {U : Ω → Bool} {T : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : Measurable U) (hT : Measurable T)
    (hcal : IsPerfectlyCalibrated U T P) {τ : ℝ} (hpos : 0 < P.real (T ⁻¹' Set.Ici τ)) :
    τ ≤ acceptedPrecision U T P τ := by
  obtain ⟨hT_Icc, hset⟩ := (isPerfectlyCalibrated_iff_setIntegral hU hT).mp hcal
  have hT_int : Integrable T P := Integrable.of_mem_Icc 0 1 hT.aemeasurable hT_Icc
  have hcal_Ici := hset (Set.Ici τ) measurableSet_Ici
  have hnum_eq : P.real (T ⁻¹' Set.Ici τ ∩ U ⁻¹' {true}) =
      ∫ ω in T ⁻¹' Set.Ici τ, (if U ω then (1 : ℝ) else 0) ∂P := by
    have hind : (fun ω ↦ if U ω then (1 : ℝ) else 0) =
        (U ⁻¹' {true}).indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω; simp [Set.indicator]
    rw [hind, setIntegral_indicator (hU (measurableSet_singleton true)),
      setIntegral_one_eq_measureReal, Set.inter_comm]
  have hint_mono :
      τ * P.real (T ⁻¹' Set.Ici τ) ≤ ∫ ω in T ⁻¹' Set.Ici τ, T ω ∂P := by
    calc τ * P.real (T ⁻¹' Set.Ici τ)
        = ∫ _ω in T ⁻¹' Set.Ici τ, τ ∂P := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ ω in T ⁻¹' Set.Ici τ, T ω ∂P :=
          setIntegral_mono_on (integrableOn_const (hs := measure_ne_top P _))
            hT_int.integrableOn (hT measurableSet_Ici) fun _ hω ↦ hω
  rw [acceptedPrecision_eq_div hT τ, hnum_eq, hcal_Ici]
  exact (le_div_iff₀ hpos).mpr hint_mono

/-- Mutual information identity under perfect calibration: if $U \sim \mathrm{Bern}(\rho)$ and $T$
is perfectly calibrated, then $I_P(U; T) = h(\rho) - \mathbb E[h(T)]$. -/
theorem mutualInfoRV_eq_binEntropy_sub_integral_of_calibrated {U : Ω → Bool} {T : Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)
    (hU : Measurable U) (hT : Measurable T) (hlawU : P.map U = bernoulliProb ρ)
    (hcal : IsPerfectlyCalibrated U T P) :
    (mutualInfoRV U T P).toReal = Real.binEntropy ρ - ∫ ω, Real.binEntropy (T ω) ∂P := by
  obtain ⟨hT_Icc, hset⟩ := (isPerfectlyCalibrated_iff_setIntegral hU hT).mp hcal
  have : IsProbabilityMeasure (P.map T) :=
    (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).mpr inferInstance
  have hmi_sub := mutualInfoRV_membership_toReal_eq_binEntropy_sub hρ hT.aemeasurable
    hU.aemeasurable hlawU
  rw [mutualInfoRV_comm hU.aemeasurable hT.aemeasurable, hmi_sub]
  congr 1
  let p_fn : ℝ → ℝ := fun t ↦ (condDistrib U T P t).real {true}
  have hp_meas : Measurable p_fn :=
    (Kernel.measurable_coe _ (measurableSet_singleton true)).ennreal_toReal
  have hp_mem (t : ℝ) : p_fn t ∈ Set.Icc (0 : ℝ) 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
  have hp_int : Integrable p_fn (P.map T) :=
    Integrable.of_mem_Icc 0 1 hp_meas.aemeasurable (Eventually.of_forall hp_mem)
  have hT_Icc_map : ∀ᵐ t ∂(P.map T), t ∈ Set.Icc (0 : ℝ) 1 :=
    (ae_map_iff hT.aemeasurable measurableSet_Icc).mpr hT_Icc
  have hid_int : Integrable (fun t : ℝ ↦ t) (P.map T) :=
    Integrable.of_mem_Icc 0 1 aemeasurable_id hT_Icc_map
  have hae_pt : p_fn =ᵐ[P.map T] id := by
    refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (μ := P.map T)
      (fun A hA _ ↦ hp_int.integrableOn) (fun A hA _ ↦ hid_int.integrableOn)
      (fun A hA _ ↦ ?_)
    have h1 : ENNReal.ofReal (∫ t in A, p_fn t ∂(P.map T)) =
        P.map (fun ω ↦ (T ω, U ω)) (A ×ˢ {true}) := by
      have hae_ofReal (t : ℝ) : ENNReal.ofReal (p_fn t) = condDistrib U T P t {true} :=
        ofReal_measureReal
      rw [← integral_indicator hA,
        ofReal_integral_eq_lintegral_ofReal (hp_int.indicator hA)
          (Eventually.of_forall fun t ↦ Set.indicator_nonneg (fun _ _ ↦ (hp_mem _).1) t)]
      have hl1 : ∫⁻ t, ENNReal.ofReal (A.indicator p_fn t) ∂(P.map T) =
          ∫⁻ t in A, condDistrib U T P t {true} ∂(P.map T) := by
        rw [← lintegral_indicator hA]
        refine lintegral_congr fun t ↦ ?_
        by_cases ht : t ∈ A
        · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht, hae_ofReal t]
        · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, ENNReal.ofReal_zero]
      rw [hl1, ← Measure.compProd_apply_prod hA (measurableSet_singleton true),
        compProd_map_condDistrib hT.aemeasurable hU.aemeasurable]
    have h2 : P.map (fun ω ↦ (T ω, U ω)) (A ×ˢ {true}) =
        ENNReal.ofReal (P.real (T ⁻¹' A ∩ U ⁻¹' {true})) := by
      rw [Measure.map_apply (hT.prodMk hU) (hA.prod (measurableSet_singleton true)),
        Set.mk_preimage_prod, ofReal_measureReal]
    have h3 : P.real (T ⁻¹' A ∩ U ⁻¹' {true}) = ∫ t in A, t ∂(P.map T) := by
      have hind : (fun ω ↦ if U ω then (1 : ℝ) else 0) =
          (U ⁻¹' {true}).indicator (fun _ ↦ (1 : ℝ)) := by
        ext ω; simp [Set.indicator]
      have hnum : P.real (T ⁻¹' A ∩ U ⁻¹' {true}) =
          ∫ ω in T ⁻¹' A, (if U ω then (1 : ℝ) else 0) ∂P := by
        rw [hind, setIntegral_indicator (hU (measurableSet_singleton true)),
          setIntegral_one_eq_measureReal, Set.inter_comm]
      rw [hnum, hset A hA, ← integral_indicator (hT hA)]
      have hcomp : (T ⁻¹' A).indicator T = fun ω ↦ A.indicator id (T ω) := by
        ext ω
        by_cases hω : ω ∈ T ⁻¹' A
        · have hTω : T ω ∈ A := hω
          simp [Set.indicator_of_mem hω, Set.indicator_of_mem hTω]
        · have hTω : T ω ∉ A := hω
          simp [Set.indicator_of_notMem hω, Set.indicator_of_notMem hTω]
      rw [hcomp, ← integral_map hT.aemeasurable ((measurable_id.indicator hA).aestronglyMeasurable),
        integral_indicator hA]
      rfl
    have h4 : 0 ≤ ∫ t in A, p_fn t ∂(P.map T) :=
      setIntegral_nonneg hA fun t _ ↦ (hp_mem t).1
    have h5 : 0 ≤ P.real (T ⁻¹' A ∩ U ⁻¹' {true}) := measureReal_nonneg
    have heq_ofReal : ENNReal.ofReal (∫ t in A, p_fn t ∂(P.map T)) =
        ENNReal.ofReal (P.real (T ⁻¹' A ∩ U ⁻¹' {true})) := h1.trans h2
    rw [ENNReal.ofReal_eq_ofReal_iff h4 h5] at heq_ofReal
    exact heq_ofReal.trans h3
  have hbin_eq : ∫ t, Real.binEntropy (p_fn t) ∂(P.map T) = ∫ t, Real.binEntropy t ∂(P.map T) :=
    integral_congr_ae (hae_pt.mono fun t ht ↦ congrArg Real.binEntropy ht)
  rw [hbin_eq, integral_map hT.aemeasurable Real.binEntropy_continuous.aestronglyMeasurable]

/-- **Calibrated Finite-Density ROC Bounds**: for $0 < \rho < 1$, $U \sim \mathrm{Bern}(\rho)$,
perfectly calibrated $T \in [0, 1]$ a.s., and $\tau \in (0, 1]$ with $P(T \ge \tau) > 0$:
1. $\mathbb P(U = \mathrm{true} \mid T \ge \tau) \ge \tau$,
2. $I_P(U; T) = h(\rho) - \mathbb E[h(T)]$,
3. $\max\left(0,\, \alpha_\tau - \sqrt{\frac{h(\rho) - \mathbb E[h(T)]}{2\rho(1-\rho)}}\right)
   \le \beta_\tau \le \frac{\rho(1-\tau)}{(1-\rho)\tau}\,\alpha_\tau$. -/
theorem calibratedROC {U : Ω → Bool} {T : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hU : Measurable U) (hT : Measurable T)
    (hlawU : P.map U = bernoulliProb ρ) (hcal : IsPerfectlyCalibrated U T P)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hpos : 0 < P.real (T ⁻¹' Set.Ici τ)) :
    τ ≤ acceptedPrecision U T P τ ∧
      (mutualInfoRV U T P).toReal = Real.binEntropy ρ - ∫ ω, Real.binEntropy (T ω) ∂P ∧
      max 0 (factRecall U T P τ -
        Real.sqrt ((Real.binEntropy ρ - ∫ ω, Real.binEntropy (T ω) ∂P) /
          (2 * ρ * (1 - ρ)))) ≤ falsePositiveRate U T P τ ∧
      falsePositiveRate U T P τ ≤ (ρ * (1 - τ)) / ((1 - ρ) * τ) * factRecall U T P τ := by
  have _ := hτ1
  have hρ_cc : ρ ∈ Set.Icc (0 : ℝ) 1 := ⟨hρ0.le, hρ1.le⟩
  have hprec := acceptedPrecision_ge_threshold hU hT hcal hpos
  have hmi_eq := mutualInfoRV_eq_binEntropy_sub_integral_of_calibrated hρ_cc hU hT hlawU hcal
  have hPU_true : P.real (U ⁻¹' {true}) = ρ := by
    rw [← map_measureReal_apply hU (measurableSet_singleton true), hlawU,
      bernoulliProb_real_true hρ_cc]
  have hnum_eq : P.real (T ⁻¹' Set.Ici τ ∩ U ⁻¹' {true}) = ρ * factRecall U T P τ := by
    rw [inter_comm, factRecall_eq_div hU, hPU_true]
    change P.real (U ⁻¹' {true} ∩ {ω | τ ≤ T ω}) =
      ρ * (P.real (U ⁻¹' {true} ∩ {ω | τ ≤ T ω}) / ρ)
    rw [mul_div_cancel₀ _ hρ0.ne']
  have hden_eq := measureReal_preimage_Ici_eq_mix hρ_cc hU hT hlawU τ
  have hupper : falsePositiveRate U T P τ ≤ (ρ * (1 - τ)) / ((1 - ρ) * τ) * factRecall U T P τ := by
    have h1 : τ * P.real (T ⁻¹' Set.Ici τ) ≤ P.real (T ⁻¹' Set.Ici τ ∩ U ⁻¹' {true}) := by
      rw [acceptedPrecision_eq_div hT τ] at hprec
      exact (le_div_iff₀ hpos).mp hprec
    rw [hnum_eq, hden_eq] at h1
    have h2 : falsePositiveRate U T P τ * ((1 - ρ) * τ) ≤ ρ * (1 - τ) * factRecall U T P τ := by
      linarith
    have hden_pos : 0 < (1 - ρ) * τ := mul_pos (sub_pos.mpr hρ1) hτ0
    calc falsePositiveRate U T P τ
        ≤ (ρ * (1 - τ) * factRecall U T P τ) / ((1 - ρ) * τ) := (le_div_iff₀ hden_pos).mpr h2
      _ = (ρ * (1 - τ)) / ((1 - ρ) * τ) * factRecall U T P τ := by ring
  have hpos_true : P (U ⁻¹' {true}) ≠ 0 := by
    rw [← Measure.map_apply hU (measurableSet_singleton true), hlawU,
      bernoulliProb_apply_true hρ_cc]
    exact (ENNReal.ofReal_pos.mpr hρ0).ne'
  have hpos_false : P (U ⁻¹' {false}) ≠ 0 := by
    rw [← Measure.map_apply hU (measurableSet_singleton false), hlawU,
      bernoulliProb_apply_false hρ_cc]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hρ1)).ne'
  have hdp :
      binaryWeightedJSDiv ρ (factRecall U T P τ) (falsePositiveRate U T P τ) ≤
        (mutualInfoRV U T P).toReal := by
    have hmi_le : mutualInfoRV U (acceptAtThreshold τ ∘ T) P ≤ mutualInfoRV U T P :=
      mutualInfoRV_comp_right_le (measurable_acceptAtThreshold τ) hU.aemeasurable hT.aemeasurable
    have hfin : mutualInfoRV U T P ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        (mutualInfoRV_fintype_le_log_card (P := P) hU.aemeasurable hT.aemeasurable)
    have hto := ENNReal.toReal_mono hfin hmi_le
    rw [mutualInfoRV_comm hU.aemeasurable ((measurable_acceptAtThreshold τ).comp hT).aemeasurable,
      mutualInfoRV_membership_eq_weightedJSDiv hρ_cc
        ((measurable_acceptAtThreshold τ).comp hT).aemeasurable hU.aemeasurable hlawU,
      condDistrib_acceptAtThreshold_true hU hT hpos_true τ,
      condDistrib_acceptAtThreshold_false hU hT hpos_false τ,
      ← weightedJSDivReal_def, ← binaryWeightedJSDiv_def] at hto
    exact hto
  have hpinsk := two_mul_sq_sub_le_binaryWeightedJSDiv hρ_cc
    (factRecall_mem_Icc (U := U) (T := T) (P := P) τ)
    (falsePositiveRate_mem_Icc (U := U) (T := T) (P := P) τ)
  have h2ρ_pos : 0 < 2 * ρ * (1 - ρ) := by positivity
  have hsq_le :
      (factRecall U T P τ - falsePositiveRate U T P τ) ^ 2 ≤
        (Real.binEntropy ρ - ∫ ω, Real.binEntropy (T ω) ∂P) / (2 * ρ * (1 - ρ)) := by
    rw [le_div_iff₀ h2ρ_pos]
    have h1 : 2 * ρ * (1 - ρ) * (factRecall U T P τ - falsePositiveRate U T P τ) ^ 2 ≤
        binaryWeightedJSDiv ρ (factRecall U T P τ) (falsePositiveRate U T P τ) := hpinsk
    have h2 : binaryWeightedJSDiv ρ (factRecall U T P τ) (falsePositiveRate U T P τ) ≤
        Real.binEntropy ρ - ∫ ω, Real.binEntropy (T ω) ∂P := hmi_eq ▸ hdp
    linarith [h1, h2]
  have habs_le :
      |factRecall U T P τ - falsePositiveRate U T P τ| ≤
        Real.sqrt ((Real.binEntropy ρ - ∫ ω, Real.binEntropy (T ω) ∂P) /
          (2 * ρ * (1 - ρ))) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hsq_le
  have hlower :
      max 0 (factRecall U T P τ -
        Real.sqrt ((Real.binEntropy ρ - ∫ ω, Real.binEntropy (T ω) ∂P) /
          (2 * ρ * (1 - ρ)))) ≤ falsePositiveRate U T P τ := by
    refine max_le (falsePositiveRate_mem_Icc τ).1 ?_
    linarith [(abs_le.mp habs_le).2]
  exact ⟨hprec, hmi_eq, hlower, hupper⟩

end CalibratedROC

/-! ### 3. Non-vacuity and intended-domain witnesses -/

section Witnesses

/-- Calibrated oracle witness $T = \mathbf{1}\{U = \mathrm{true}\}$ achieving perfect recall
$\alpha_\tau = 1$ and zero false positives $\beta_\tau = 0$ for every $\tau \in (0, 1]$. -/
theorem exists_calibrated_oracle_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (U : Ω → Bool) (T : Ω → ℝ),
      Measurable U ∧ Measurable T ∧ P.map U = bernoulliProb (1 / 2) ∧
        IsPerfectlyCalibrated U T P ∧
        ∀ τ ∈ Set.Ioc (0 : ℝ) 1,
          factRecall U T P τ = 1 ∧ falsePositiveRate U T P τ = 0 := by
  let P : Measure Bool := bernoulliProb (1 / 2)
  have hρ : (1 / 2 : ℝ) ∈ Set.Icc 0 1 := by norm_num
  have : IsProbabilityMeasure P := isProbabilityMeasure_bernoulliProb (1 / 2)
  let U : Bool → Bool := id
  let T : Bool → ℝ := fun b ↦ if b then 1 else 0
  have hU : Measurable U := measurable_id
  have hT : Measurable T := measurable_of_countable _
  have hlawU : P.map U = bernoulliProb (1 / 2) := Measure.map_id
  have hcal : IsPerfectlyCalibrated U T P := by
    rw [isPerfectlyCalibrated_iff_setIntegral hU hT]
    refine ⟨Eventually.of_forall fun b ↦ by cases b <;> simp [T], fun A _ ↦ rfl⟩
  refine ⟨Bool, inferInstance, P, inferInstance, U, T, hU, hT, hlawU, hcal, fun τ hτ ↦ ?_⟩
  have hPU_true : P.real (U ⁻¹' {true}) = 1 / 2 := by
    have : U ⁻¹' {true} = {true} := rfl
    rw [this]; exact bernoulliProb_real_true hρ
  have hPU_false : P.real (U ⁻¹' {false}) = 1 / 2 := by
    have : U ⁻¹' {false} = {false} := rfl
    rw [this]; exact (bernoulliProb_real_false hρ).trans (by norm_num)
  have hinter_t : U ⁻¹' {true} ∩ {b : Bool | τ ≤ T b} = {true} := by
    ext b; cases b <;> simp [U, T, hτ.2]
  have hinter_f : U ⁻¹' {false} ∩ {b : Bool | τ ≤ T b} = ∅ := by
    ext b; cases b <;> simp [U, T, hτ.1]
  refine ⟨?_, ?_⟩
  · rw [factRecall_eq_div hU, hinter_t]
    have h1 : P.real {true} = 1 / 2 := bernoulliProb_real_true hρ
    rw [hPU_true, h1]; norm_num
  · rw [falsePositiveRate_eq_div hU, hinter_f]
    simp

/-- Non-degenerate imperfectly-informed calibrated witness inhabiting `calibratedROC`:
on `Bool × Bool`, with $X \sim \mathrm{Bern}(1/2)$ and $U \mid X = \mathrm{true} \sim
\mathrm{Bern}(3/4)$, $U \mid X = \mathrm{false} \sim \mathrm{Bern}(1/4)$, and score
$T(X, U) = 3/4$ if $X$ else $1/4$, we have $U \sim \mathrm{Bern}(1/2)$,
`IsPerfectlyCalibrated U T P`, $0 < I_P(U; T) < h(1/2)$, and $\alpha_{1/2} = 3/4 > \beta_{1/2} =
1/4 > 0$. -/
theorem exists_nontrivial_calibrated_roc_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (U : Ω → Bool) (T : Ω → ℝ),
      Measurable U ∧ Measurable T ∧ P.map U = bernoulliProb (1 / 2) ∧
        IsPerfectlyCalibrated U T P ∧
        0 < (mutualInfoRV U T P).toReal ∧
        (mutualInfoRV U T P).toReal < Real.binEntropy (1 / 2) ∧
        0 < P.real (T ⁻¹' Set.Ici (1 / 2)) ∧
        factRecall U T P (1 / 2) = 3 / 4 ∧
        falsePositiveRate U T P (1 / 2) = 1 / 4 := by
  let P1 : Measure Bool := bernoulliProb (1 / 2)
  have : IsProbabilityMeasure P1 := isProbabilityMeasure_bernoulliProb (1 / 2)
  let κ : Kernel Bool Bool :=
    Kernel.ofFunOfCountable fun x ↦ if x then bernoulliProb (3 / 4) else bernoulliProb (1 / 4)
  have : IsMarkovKernel κ := ⟨fun x ↦ by
    cases x
    · change IsProbabilityMeasure (bernoulliProb (1 / 4))
      exact isProbabilityMeasure_bernoulliProb _
    · change IsProbabilityMeasure (bernoulliProb (3 / 4))
      exact isProbabilityMeasure_bernoulliProb _⟩
  let P : Measure (Bool × Bool) := P1 ⊗ₘ κ
  have : IsProbabilityMeasure P := inferInstance
  let U : Bool × Bool → Bool := Prod.snd
  let T : Bool × Bool → ℝ := fun p ↦ if p.1 then 3 / 4 else 1 / 4
  have hU : Measurable U := measurable_snd
  have hT : Measurable T := measurable_of_countable _
  have hP_sing (x y : Bool) : P {(x, y)} = P1 {x} * κ x {y} := by
    rw [← Set.singleton_prod_singleton,
      Measure.compProd_apply_prod (measurableSet_singleton x) (measurableSet_singleton y),
      lintegral_singleton, mul_comm]
  have hPreal_sing (x y : Bool) : P.real {(x, y)} = P1.real {x} * (κ x).real {y} := by
    rw [Measure.real, hP_sing, ENNReal.toReal_mul]; rfl
  have h_tt : P.real {(true, true)} = 3 / 8 := by
    rw [hPreal_sing, bernoulliProb_real_true (by norm_num)]
    have hκ : κ true = bernoulliProb (3 / 4) := rfl
    rw [hκ, bernoulliProb_real_true (by norm_num)]; norm_num
  have h_tf : P.real {(true, false)} = 1 / 8 := by
    rw [hPreal_sing, bernoulliProb_real_true (by norm_num)]
    have hκ : κ true = bernoulliProb (3 / 4) := rfl
    rw [hκ, bernoulliProb_real_false (by norm_num)]; norm_num
  have h_ft : P.real {(false, true)} = 1 / 8 := by
    rw [hPreal_sing, bernoulliProb_real_false (by norm_num)]
    have hκ : κ false = bernoulliProb (1 / 4) := rfl
    rw [hκ, bernoulliProb_real_true (by norm_num)]; norm_num
  have h_ff : P.real {(false, false)} = 3 / 8 := by
    rw [hPreal_sing, bernoulliProb_real_false (by norm_num)]
    have hκ : κ false = bernoulliProb (1 / 4) := rfl
    rw [hκ, bernoulliProb_real_false (by norm_num)]; norm_num
  have hlawU : P.map U = bernoulliProb (1 / 2) := by
    rw [measure_bool_eq_bernoulliProb (P.map U)]
    congr 1
    rw [map_measureReal_apply hU (measurableSet_singleton true)]
    have hpre : U ⁻¹' {true} = {(true, true)} ∪ {(false, true)} := by
      ext ⟨x, y⟩; cases x <;> cases y <;> simp [U]
    rw [hpre, measureReal_union (by simp) (measurableSet_singleton _), h_tt, h_ft]
    norm_num
  have hcal : IsPerfectlyCalibrated U T P := by
    rw [isPerfectlyCalibrated_iff_setIntegral hU hT]
    refine ⟨Eventually.of_forall fun ⟨x, y⟩ ↦ ?_, fun A hA ↦ ?_⟩
    · cases x <;> dsimp [T] <;> norm_num
    · classical
      have hsum_fn : ∀ f : Bool × Bool → ℝ,
          ∫ p in T ⁻¹' A, f p ∂P =
            ∑ p : Bool × Bool, (if T p ∈ A then f p else 0) * P.real {p} := fun f ↦ by
        rw [← integral_indicator (hT hA), integral_fintype Integrable.of_finite]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        by_cases hp : p ∈ T ⁻¹' A
        · have hp' : T p ∈ A := hp
          simp only [Set.indicator_of_mem hp, hp', ↓reduceIte, smul_eq_mul, mul_comm]
        · have hp' : T p ∉ A := hp
          simp only [Set.indicator_of_notMem hp, hp', ↓reduceIte, smul_zero, zero_mul]
      rw [hsum_fn, hsum_fn]
      simp_rw [Fintype.sum_prod_type, Fintype.sum_bool, U, T, ite_true, Bool.false_eq_true,
        ite_false, h_tt, h_tf, h_ft, h_ff]
      split_ifs <;> norm_num
  have hmi_eq := mutualInfoRV_eq_binEntropy_sub_integral_of_calibrated
    (by norm_num : (1 / 2 : ℝ) ∈ Set.Icc 0 1) hU hT hlawU hcal
  have hint_T : ∫ p : Bool × Bool, Real.binEntropy (T p) ∂P =
      (1 / 2 : ℝ) * Real.binEntropy (3 / 4) + (1 / 2 : ℝ) * Real.binEntropy (1 / 4) := by
    rw [integral_fintype Integrable.of_finite, Fintype.sum_prod_type, Fintype.sum_bool,
      Fintype.sum_bool, Fintype.sum_bool]
    simp only [smul_eq_mul, T, h_tt, h_tf, h_ft, h_ff]
    norm_num
    ring
  have hbin_symm : Real.binEntropy (3 / 4) = Real.binEntropy (1 / 4) := by
    rw [← Real.binEntropy_one_sub (1 / 4 : ℝ)]
    norm_num
  have hpos_mi : 0 < (mutualInfoRV U T P).toReal := by
    have hbin_lt : Real.binEntropy (1 / 4) < Real.binEntropy (1 / 2) := by
      have hsc := Real.strictConcave_binEntropy
      have h14 : (1 / 4 : ℝ) ∈ Set.Icc 0 1 := by norm_num
      have h34 : (3 / 4 : ℝ) ∈ Set.Icc 0 1 := by norm_num
      have hmid := hsc.2 h14 h34 (by norm_num) (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      rw [smul_eq_mul, smul_eq_mul, hbin_symm] at hmid
      have h12 : (1 / 2 : ℝ) • (1 / 4 : ℝ) + (1 / 2 : ℝ) • (3 / 4 : ℝ) = 1 / 2 := by
        rw [smul_eq_mul, smul_eq_mul]; norm_num
      rw [h12] at hmid
      linarith
    rw [hmi_eq, hint_T, hbin_symm]
    linarith
  have hlt_mi : (mutualInfoRV U T P).toReal < Real.binEntropy (1 / 2) := by
    have hbin_pos : 0 < Real.binEntropy (1 / 4) :=
      Real.binEntropy_pos (by norm_num) (by norm_num)
    rw [hmi_eq, hint_T, hbin_symm]
    linarith
  have hPU_true : P.real (U ⁻¹' {true}) = 1 / 2 := by
    rw [← map_measureReal_apply hU (measurableSet_singleton true), hlawU,
      bernoulliProb_real_true (by norm_num)]
  have hPU_false : P.real (U ⁻¹' {false}) = 1 / 2 := by
    rw [← map_measureReal_apply hU (measurableSet_singleton false), hlawU,
      bernoulliProb_real_false (by norm_num)]
    norm_num
  have hpre_Ici : T ⁻¹' Set.Ici (1 / 2) = {(true, true)} ∪ {(true, false)} := by
    ext ⟨x, y⟩; cases x <;> cases y <;> simp [T] <;> norm_num
  have hpos_Ici : 0 < P.real (T ⁻¹' Set.Ici (1 / 2)) := by
    rw [hpre_Ici, measureReal_union (by simp) (measurableSet_singleton _), h_tt, h_tf]
    norm_num
  have hrec : factRecall U T P (1 / 2) = 3 / 4 := by
    have hinter : U ⁻¹' {true} ∩ {p : Bool × Bool | 1 / 2 ≤ T p} = {(true, true)} := by
      ext ⟨x, y⟩; cases x <;> cases y <;> simp [U, T] <;> norm_num
    rw [factRecall_eq_div hU, hPU_true, hinter, h_tt]; norm_num
  have hfpr : falsePositiveRate U T P (1 / 2) = 1 / 4 := by
    have hinter : U ⁻¹' {false} ∩ {p : Bool × Bool | 1 / 2 ≤ T p} = {(true, false)} := by
      ext ⟨x, y⟩; cases x <;> cases y <;> simp [U, T] <;> norm_num
    rw [falsePositiveRate_eq_div hU, hPU_false, hinter, h_tf]; norm_num
  exact ⟨Bool × Bool, inferInstance, P, inferInstance, U, T, hU, hT, hlawU, hcal, hpos_mi, hlt_mi,
    hpos_Ici, hrec, hfpr⟩

/-- Non-degenerate random-fact sequence witness inhabiting all hypotheses of `fprRandomFact_liminf`
and `fprRandomFact_of_tendsto`: with $n_t = t + 2$, $N_t = 2 (t + 2)^2$, constant zero-information
score $T^{(t)}_j = 1$ for even $j$ and $0$ for odd $j$, and threshold $\tau_t = 1 / 2$, we have
$n_t \to \infty$, $\rho_t = 1 / (2(t + 2)) \to 0$, $I(T^{(t)}; K^{(t)}) = 0$, and
$\alpha_{\tau_t} = \beta_{\tau_t} = 1 / 2$, realizing equality in the sparse random-fact lower
bound $\exp(-(0 + h(1/2)) / (1/2)) = 1/4 < 1/2 = \beta$. -/
theorem exists_nontrivial_fprRandomFact_witness :
    ∃ (Ωs : ℕ → Type) (_ : ∀ t, MeasurableSpace (Ωs t))
      (Ps : ∀ t, Measure (Ωs t)) (_ : ∀ t, IsProbabilityMeasure (Ps t))
      (N n : ℕ → ℕ)
      (K : ∀ t, Ωs t → Selector (N t) (n t))
      (T_vec : ∀ t, Ωs t → (Fin (N t) → ℝ))
      (J : ∀ t, Ωs t → Fin (N t)),
      (∀ᶠ t in atTop, 1 ≤ n t ∧ n t < N t) ∧
      Tendsto n atTop atTop ∧
      Tendsto (fun t ↦ selectorDensity (N t) (n t)) atTop (𝓝 0) ∧
      (∀ t, Measurable (K t)) ∧ (∀ t, Measurable (T_vec t)) ∧ (∀ t, Measurable (J t)) ∧
      (∀ᶠ t in atTop, (Ps t).map (K t) = uniformSelectorMeasure (N t) (n t)) ∧
      (∀ᶠ t in atTop, (Ps t).map (J t) = uniformOn (Set.univ : Set (Fin (N t)))) ∧
      (∀ᶠ t in atTop, J t ⟂ᵢ[Ps t] (fun ω ↦ (K t ω, T_vec t ω))) ∧
      (∀ t, (mutualInfoRV (T_vec t) (K t) (Ps t)).toReal / (n t : ℝ) = 0) ∧
      (∀ t, factRecall (fun ω ↦ membershipIndicator (J t ω) (K t ω))
          (fun ω ↦ T_vec t ω (J t ω)) (Ps t) (1 / 2) = 1 / 2 ∧
        falsePositiveRate (fun ω ↦ membershipIndicator (J t ω) (K t ω))
          (fun ω ↦ T_vec t ω (J t ω)) (Ps t) (1 / 2) = 1 / 2) := by
  let N : ℕ → ℕ := fun t ↦ 2 * (t + 2) ^ 2
  let n : ℕ → ℕ := fun t ↦ t + 2
  have hn_pos : ∀ t : ℕ, 1 ≤ n t ∧ n t < N t := fun t ↦ by
    refine ⟨by dsimp [n]; omega, ?_⟩
    dsimp [N, n]
    nlinarith
  have hN_pos : ∀ t : ℕ, 0 < N t := fun t ↦ by
    have := (hn_pos t).2; omega
  have hNon_Sel : ∀ t : ℕ, Nonempty (Selector (N t) (n t)) := fun t ↦
    Selector.nonempty_of_le (hn_pos t).2.le
  have hNon_Fin : ∀ t : ℕ, Nonempty (Fin (N t)) := fun t ↦ ⟨⟨0, hN_pos t⟩⟩
  let Ωs : ℕ → Type := fun t ↦ Selector (N t) (n t) × Fin (N t)
  let Ps : ∀ t, Measure (Ωs t) := fun t ↦
    (uniformSelectorMeasure (N t) (n t)).prod (uniformOn (Set.univ : Set (Fin (N t))))
  have hP_prob : ∀ t, IsProbabilityMeasure (Ps t) := fun t ↦ by
    have : IsProbabilityMeasure (uniformSelectorMeasure (N t) (n t)) :=
      isProbabilityMeasure_uniformSelectorMeasure (hn_pos t).2.le
    have : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin (N t)))) :=
      instIsProbabilityMeasure_uniformOn_univ
    exact Measure.prod.instIsProbabilityMeasure _ _
  let K : ∀ t, Ωs t → Selector (N t) (n t) := fun _ p ↦ p.1
  let J : ∀ t, Ωs t → Fin (N t) := fun _ p ↦ p.2
  let T_vec : ∀ t, Ωs t → (Fin (N t) → ℝ) := fun t _ j ↦ if j.val % 2 = 0 then 1 else 0
  have hK_meas : ∀ t, Measurable (K t) := fun _ ↦ measurable_fst
  have hJ_meas : ∀ t, Measurable (J t) := fun _ ↦ measurable_snd
  have hT_meas : ∀ t, Measurable (T_vec t) := fun _ ↦ measurable_const
  have hK_law : ∀ t, (Ps t).map (K t) = uniformSelectorMeasure (N t) (n t) := fun t ↦ by
    have : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin (N t)))) :=
      instIsProbabilityMeasure_uniformOn_univ
    change Measure.map Prod.fst ((uniformSelectorMeasure (N t) (n t)).prod
      (uniformOn (Set.univ : Set (Fin (N t))))) = _
    simp [Measure.map_fst_prod]
  have hJ_law : ∀ t, (Ps t).map (J t) = uniformOn (Set.univ : Set (Fin (N t))) := fun t ↦ by
    have : IsProbabilityMeasure (uniformSelectorMeasure (N t) (n t)) :=
      isProbabilityMeasure_uniformSelectorMeasure (hn_pos t).2.le
    change Measure.map Prod.snd ((uniformSelectorMeasure (N t) (n t)).prod
      (uniformOn (Set.univ : Set (Fin (N t))))) = _
    simp [Measure.map_snd_prod]
  have hind : ∀ t, J t ⟂ᵢ[Ps t] (fun ω ↦ (K t ω, T_vec t ω)) := fun t ↦ by
    have : IsProbabilityMeasure (uniformSelectorMeasure (N t) (n t)) :=
      isProbabilityMeasure_uniformSelectorMeasure (hn_pos t).2.le
    have : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin (N t)))) :=
      instIsProbabilityMeasure_uniformOn_univ
    have hprod_ind : (fun ω : Ωs t ↦ ω.1) ⟂ᵢ[Ps t] (fun ω : Ωs t ↦ ω.2) :=
      indepFun_prod measurable_id measurable_id
    have hsnd_fst : J t ⟂ᵢ[Ps t] K t := hprod_ind.symm
    exact hsnd_fst.comp measurable_id (measurable_id.prodMk measurable_const)
  have hmi_zero : ∀ t, (mutualInfoRV (T_vec t) (K t) (Ps t)).toReal / (n t : ℝ) = 0 := fun t ↦ by
    have hind_TK : T_vec t ⟂ᵢ[Ps t] K t :=
      indepFun_const_left (fun j : Fin (N t) ↦ if j.val % 2 = 0 then (1 : ℝ) else 0) (K t)
    have h0 : mutualInfoRV (T_vec t) (K t) (Ps t) = 0 :=
      (mutualInfoRV_eq_zero_iff_indepFun (hT_meas t).aemeasurable
        (hK_meas t).aemeasurable).mpr hind_TK
    rw [h0]; simp
  have hn_top : Tendsto n atTop atTop :=
    Filter.tendsto_atTop_mono (fun t ↦ by dsimp [n]; omega) tendsto_id
  have hρ_lim : Tendsto (fun t ↦ selectorDensity (N t) (n t)) atTop (𝓝 0) := by
    have h_eq : (fun t ↦ selectorDensity (N t) (n t)) =
        fun t : ℕ ↦ (1 : ℝ) / (2 * ((t : ℝ) + 2)) := by
      ext t
      rw [selectorDensity_def]
      dsimp [N, n]
      push_cast
      have hpos : (0 : ℝ) < (t : ℝ) + 2 := by positivity
      field_simp [hpos.ne']
    rw [h_eq]
    have hden : Tendsto (fun t : ℕ ↦ 2 * ((t : ℝ) + 2)) atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num)
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact tendsto_const_nhds.div_atTop hden
  have hrec_fpr : ∀ t,
      factRecall (fun ω ↦ membershipIndicator (J t ω) (K t ω))
          (fun ω ↦ T_vec t ω (J t ω)) (Ps t) (1 / 2) = 1 / 2 ∧
        falsePositiveRate (fun ω ↦ membershipIndicator (J t ω) (K t ω))
          (fun ω ↦ T_vec t ω (J t ω)) (Ps t) (1 / 2) = 1 / 2 := fun t ↦ by
    let sEven : Finset (Fin (N t)) := Finset.univ.filter fun j : Fin (N t) ↦ j.val % 2 = 0
    have hsEven_card : sEven.card = (t + 2) ^ 2 := by
      dsimp [sEven]
      have hbij : (Finset.univ.filter fun j : Fin (N t) ↦ j.val % 2 = 0).card =
          (Finset.range ((t + 2) ^ 2)).card := by
        refine Finset.card_bij (fun j _ ↦ j.val / 2) (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ h ↦ ?_)
          (fun m hm ↦ ?_)
        · rw [Finset.mem_filter] at hj
          rw [Finset.mem_range]
          have hlt : j.val < 2 * (t + 2) ^ 2 := j.isLt
          omega
        · rw [Finset.mem_filter] at hj₁ hj₂
          ext; omega
        · rw [Finset.mem_range] at hm
          have hm_lt : 2 * m < N t := by
            dsimp [N]; exact Nat.mul_lt_mul_of_pos_left hm (by decide : 0 < 2)
          refine ⟨⟨2 * m, hm_lt⟩, ?_, by simp⟩
          simp [Nat.mul_mod_right]
      rw [hbij, Finset.card_range]
    have hJK_ind : J t ⟂ᵢ[Ps t] K t := (hind t).comp measurable_id measurable_fst
    have hU_meas : Measurable (fun ω ↦ membershipIndicator (J t ω) (K t ω)) :=
      (measurable_of_countable (fun p : Fin (N t) × Selector (N t) (n t) ↦
        membershipIndicator p.1 p.2)).comp ((hJ_meas t).prodMk (hK_meas t))
    have hlawU :=
      (map_membershipIndicator_comp_and_indepFun (hn_pos t).2.le (hK_meas t) (hJ_meas t)
        (hK_law t) (hJ_law t) hJK_ind).1
    have hT_coord : (fun ω ↦ T_vec t ω (J t ω)) =
        (fun j : Fin (N t) ↦ if j ∈ sEven then (1 : ℝ) else 0) ∘ J t := by
      ext ω
      simp only [Function.comp_def, T_vec, sEven, Finset.mem_filter, Finset.mem_univ, true_and]
    have hU_ind : (fun ω ↦ membershipIndicator (J t ω) (K t ω)) ⟂ᵢ[Ps t] (J t) :=
      (map_membershipIndicator_comp_and_indepFun (hn_pos t).2.le (hK_meas t) (hJ_meas t)
        (hK_law t) (hJ_law t) hJK_ind).2
    have hUT_ind : (fun ω ↦ membershipIndicator (J t ω) (K t ω)) ⟂ᵢ[Ps t]
        (fun ω ↦ T_vec t ω (J t ω)) := by
      rw [hT_coord]
      exact hU_ind.comp measurable_id (measurable_of_countable _)
    have hT_law_Ici : (Ps t).real {ω | (1 / 2 : ℝ) ≤ T_vec t ω (J t ω)} = 1 / 2 := by
      have hpre : {ω : Ωs t | (1 / 2 : ℝ) ≤ T_vec t ω (J t ω)} =
          J t ⁻¹' (sEven : Set (Fin (N t))) := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, Finset.mem_coe, sEven,
          Finset.mem_filter, Finset.mem_univ, true_and, T_vec]
        split_ifs with h <;> norm_num [h]
      rw [hpre, ← map_measureReal_apply (hJ_meas t) (Finset.measurableSet sEven), hJ_law t,
        Measure.real, uniformOn_univ, Measure.count_apply_finset]
      simp only [Fintype.card_fin, one_div, hsEven_card]
      rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
      dsimp [N]
      push_cast
      have hpos : (0 : ℝ) < ((t : ℝ) + 2) ^ 2 := by positivity
      field_simp [hpos.ne']
    have hrec_eq :
        factRecall (fun ω ↦ membershipIndicator (J t ω) (K t ω))
          (fun ω ↦ T_vec t ω (J t ω)) (Ps t) (1 / 2) = 1 / 2 := by
      have hU_true : (Ps t).real ((fun ω ↦ membershipIndicator (J t ω) (K t ω)) ⁻¹' {true}) =
          selectorDensity (N t) (n t) := by
        rw [← map_measureReal_apply hU_meas (measurableSet_singleton true), hlawU,
          bernoulliProb_real_true (selectorDensity_mem_Icc (hn_pos t).2.le)]
      have hposU : (Ps t).real ((fun ω ↦ membershipIndicator (J t ω) (K t ω)) ⁻¹' {true}) ≠ 0 := by
        rw [hU_true, selectorDensity_def]
        exact ne_of_gt (div_pos (Nat.cast_pos.mpr (hn_pos t).1) (Nat.cast_pos.mpr (hN_pos t)))
      have hinter_ind :
          (Ps t).real ((fun ω ↦ membershipIndicator (J t ω) (K t ω)) ⁻¹' {true} ∩
            {ω | (1 / 2 : ℝ) ≤ T_vec t ω (J t ω)}) =
          (Ps t).real ((fun ω ↦ membershipIndicator (J t ω) (K t ω)) ⁻¹' {true}) *
            (Ps t).real {ω | (1 / 2 : ℝ) ≤ T_vec t ω (J t ω)} := by
        have hm1 : MeasurableSet ({true} : Set Bool) := measurableSet_singleton true
        have hm2 : MeasurableSet (Set.Ici (1 / 2 : ℝ)) := measurableSet_Ici
        have h := congrArg ENNReal.toReal
          (hUT_ind.measure_inter_preimage_eq_mul {true} (Set.Ici (1 / 2)) hm1 hm2)
        change ((Ps t) ((fun ω ↦ membershipIndicator (J t ω) (K t ω)) ⁻¹' {true} ∩
            {ω | (1 / 2 : ℝ) ≤ T_vec t ω (J t ω)})).toReal = _ at h
        rw [Measure.real, Measure.real, Measure.real, h, ENNReal.toReal_mul]
        rfl
      rw [factRecall_eq_div hU_meas, hinter_ind, mul_div_cancel_left₀ _ hposU, hT_law_Ici]
    have hfpr_eq :
        falsePositiveRate (fun ω ↦ membershipIndicator (J t ω) (K t ω))
          (fun ω ↦ T_vec t ω (J t ω)) (Ps t) (1 / 2) = 1 / 2 := by
      have hU_false : (Ps t).real ((fun ω ↦ membershipIndicator (J t ω) (K t ω)) ⁻¹' {false}) =
          1 - selectorDensity (N t) (n t) := by
        rw [← map_measureReal_apply hU_meas (measurableSet_singleton false), hlawU,
          bernoulliProb_real_false (selectorDensity_mem_Icc (hn_pos t).2.le)]
      have hposU :
          (Ps t).real ((fun ω ↦ membershipIndicator (J t ω) (K t ω)) ⁻¹' {false}) ≠ 0 := by
        rw [hU_false, selectorDensity_def]
        have hlt1 : (n t : ℝ) / (N t : ℝ) < 1 :=
          (div_lt_one (Nat.cast_pos.mpr (hN_pos t))).mpr (Nat.cast_lt.mpr (hn_pos t).2)
        linarith
      have hinter_ind :
          (Ps t).real ((fun ω ↦ membershipIndicator (J t ω) (K t ω)) ⁻¹' {false} ∩
            {ω | (1 / 2 : ℝ) ≤ T_vec t ω (J t ω)}) =
          (Ps t).real ((fun ω ↦ membershipIndicator (J t ω) (K t ω)) ⁻¹' {false}) *
            (Ps t).real {ω | (1 / 2 : ℝ) ≤ T_vec t ω (J t ω)} := by
        have hm1 : MeasurableSet ({false} : Set Bool) := measurableSet_singleton false
        have hm2 : MeasurableSet (Set.Ici (1 / 2 : ℝ)) := measurableSet_Ici
        have h := congrArg ENNReal.toReal
          (hUT_ind.measure_inter_preimage_eq_mul {false} (Set.Ici (1 / 2)) hm1 hm2)
        change ((Ps t) ((fun ω ↦ membershipIndicator (J t ω) (K t ω)) ⁻¹' {false} ∩
            {ω | (1 / 2 : ℝ) ≤ T_vec t ω (J t ω)})).toReal = _ at h
        rw [Measure.real, Measure.real, Measure.real, h, ENNReal.toReal_mul]
        rfl
      rw [falsePositiveRate_eq_div hU_meas, hinter_ind, mul_div_cancel_left₀ _ hposU, hT_law_Ici]
    exact ⟨hrec_eq, hfpr_eq⟩
  exact ⟨Ωs, inferInstance, Ps, hP_prob, N, n, K, T_vec, J, Eventually.of_forall hn_pos, hn_top,
    hρ_lim, hK_meas, hT_meas, hJ_meas, Eventually.of_forall hK_law, Eventually.of_forall hJ_law,
    Eventually.of_forall hind, hmi_zero, hrec_fpr⟩

end Witnesses

end Papers.arxiv_2610_16233
