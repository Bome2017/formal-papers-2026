module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianyi Ma, Kabir A. Verchand, Chao Gao,
   Richard J. Samworth, "Adaptive confidence intervals with missing data", arXiv:2609.28336v1,
   https://arxiv.org/abs/2609.28336. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_28336.ConfidenceIntervals
public import Papers.arxiv_2609_28336.NonparametricBias
public import Papers.arxiv_2609_28336.NonparametricBounded
public import Papers.arxiv_2609_28336.NonparametricClasses
public import Papers.arxiv_2609_28336.ObsCondCoupling
public import Papers.arxiv_2609_28336.PhatConcentration

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Moments.SubGaussian

/-!
# Sub-Gaussian Nonparametric Confidence Interval and Upper Bounds

This module formalizes the sub-Gaussian nonparametric adaptive confidence interval and its
coverage and finite-sample length guarantees from Section 3.1.2 and Appendix D.2 of Ma, Verchand,
Gao, and Samworth (`arXiv:2609.28336v1`):

- `ciSG`: sub-Gaussian adaptive confidence interval
  $\widehat{\mathrm{CI}}^{(\mathrm{SG})}_{n,\sigma_{\max},\alpha}$ (`eq:CI-SG`, `main.tex:660`).
- `prop_sub_gaussian_CI_coverage`, `ciSG_mem_ciClassNonparam`, `prop_sub_gaussian_CI_length`,
  `prop_sub_gaussian_CI`: Proposition `prop:sub-gaussian-CI` (`main.tex:2040`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2609_28336

section SubGaussianCI

private lemma measurable_rSG : Measurable rSG := by
  have heq : rSG = fun p : ℝ ↦
      min (Real.sqrt (Real.log 4 * Real.log (1 / p)))
        ((11 * (1 - p) / (5 * p)) * Real.sqrt (Real.log (2 / (1 - p)))) := funext rSG_def
  rw [heq]
  have hm1 : Measurable (fun p : ℝ ↦ Real.sqrt (Real.log 4 * Real.log (1 / p))) :=
    (measurable_const.mul (Real.measurable_log.comp (measurable_const.div measurable_id))).sqrt
  have hm2 : Measurable (fun p : ℝ ↦
      (11 * (1 - p) / (5 * p)) * Real.sqrt (Real.log (2 / (1 - p)))) :=
    ((measurable_const.mul (measurable_const.sub measurable_id)).div
      (measurable_const.mul measurable_id)).mul
      ((Real.measurable_log.comp (measurable_const.div
        (measurable_const.sub measurable_id))).sqrt)
  exact hm1.min hm2

/-- Sub-Gaussian nonparametric confidence interval
$\widehat{\mathrm{CI}}^{(\mathrm{SG})}_{n,\sigma_{\max},\alpha}$ (`eq:CI-SG`, `main.tex:660`),
guarded by `(⊥, ⊤)` when `pHat z = 0 ∨ pHatMinus n α z = 0`. -/
def ciSG (n : ℕ) (σ_max α : ℝ) : ConfidenceInterval n where
  lower z :=
    if pHat z = 0 ∨ pHatMinus n α z = 0 then ⊥
    else ((xBar z - σ_max * (rSG (pHatMinus n α z) +
      4 * Real.sqrt (Real.log 4 * Real.log (2 / pHatMinus n α z) *
        Real.log (4 / α) / (n * pHat z))) : ℝ) : EReal)
  upper z :=
    if pHat z = 0 ∨ pHatMinus n α z = 0 then ⊤
    else ((xBar z + σ_max * (rSG (pHatMinus n α z) +
      4 * Real.sqrt (Real.log 4 * Real.log (2 / pHatMinus n α z) *
        Real.log (4 / α) / (n * pHat z))) : ℝ) : EReal)
  measurable_lower := by
    have hm0 : MeasurableSet {z : Fin n → RStar | pHat z = 0 ∨ pHatMinus n α z = 0} :=
      (measurable_pHat (measurableSet_singleton 0)).union
        ((measurable_pHatMinus α) (measurableSet_singleton 0))
    have hΔ : Measurable (fun z : Fin n → RStar ↦
        σ_max * (rSG (pHatMinus n α z) +
          4 * Real.sqrt (Real.log 4 * Real.log (2 / pHatMinus n α z) *
            Real.log (4 / α) / (n * pHat z)))) :=
      measurable_const.mul ((measurable_rSG.comp (measurable_pHatMinus α)).add
        (measurable_const.mul ((((measurable_const.mul
          (Real.measurable_log.comp (measurable_const.div (measurable_pHatMinus α)))).mul
            measurable_const).div (measurable_const.mul measurable_pHat)).sqrt)))
    exact Measurable.ite hm0 measurable_const
      (continuous_coe_real_ereal.measurable.comp (measurable_xBar.sub hΔ))
  measurable_upper := by
    have hm0 : MeasurableSet {z : Fin n → RStar | pHat z = 0 ∨ pHatMinus n α z = 0} :=
      (measurable_pHat (measurableSet_singleton 0)).union
        ((measurable_pHatMinus α) (measurableSet_singleton 0))
    have hΔ : Measurable (fun z : Fin n → RStar ↦
        σ_max * (rSG (pHatMinus n α z) +
          4 * Real.sqrt (Real.log 4 * Real.log (2 / pHatMinus n α z) *
            Real.log (4 / α) / (n * pHat z)))) :=
      measurable_const.mul ((measurable_rSG.comp (measurable_pHatMinus α)).add
        (measurable_const.mul ((((measurable_const.mul
          (Real.measurable_log.comp (measurable_const.div (measurable_pHatMinus α)))).mul
            measurable_const).div (measurable_const.mul measurable_pHat)).sqrt)))
    exact Measurable.ite hm0 measurable_const
      (continuous_coe_real_ereal.measurable.comp (measurable_xBar.add hΔ))

lemma ciSG_lower_def (n : ℕ) (σ_max α : ℝ) (z : Fin n → RStar) :
    (ciSG n σ_max α).lower z =
      if pHat z = 0 ∨ pHatMinus n α z = 0 then ⊥
      else ((xBar z - σ_max * (rSG (pHatMinus n α z) +
        4 * Real.sqrt (Real.log 4 * Real.log (2 / pHatMinus n α z) *
          Real.log (4 / α) / (n * pHat z))) : ℝ) : EReal) := by
  rfl

lemma ciSG_upper_def (n : ℕ) (σ_max α : ℝ) (z : Fin n → RStar) :
    (ciSG n σ_max α).upper z =
      if pHat z = 0 ∨ pHatMinus n α z = 0 then ⊤
      else ((xBar z + σ_max * (rSG (pHatMinus n α z) +
        4 * Real.sqrt (Real.log 4 * Real.log (2 / pHatMinus n α z) *
          Real.log (4 / α) / (n * pHat z))) : ℝ) : EReal) := by
  rfl

lemma ciSG_length_of_pos {n : ℕ} {σ_max α : ℝ} {z : Fin n → RStar}
    (hz : pHat z ≠ 0) (hm : pHatMinus n α z ≠ 0) :
    (ciSG n σ_max α).length z =
      ENNReal.ofReal (2 * σ_max * (rSG (pHatMinus n α z) +
        4 * Real.sqrt (Real.log 4 * Real.log (2 / pHatMinus n α z) *
          Real.log (4 / α) / (n * pHat z)))) := by
  have hnot : ¬ (pHat z = 0 ∨ pHatMinus n α z = 0) := not_or.mpr ⟨hz, hm⟩
  rw [ConfidenceInterval.length_def, ciSG_lower_def, ciSG_upper_def]
  simp only [hnot, ↓reduceIte, intervalLength_coe_coe]
  congr 1; ring

/-- Coverage half of Proposition `prop:sub-gaussian-CI` (`main.tex:2040`). -/
theorem prop_sub_gaussian_CI_coverage {n : ℕ} (hn : 1 ≤ n) {θ σ σ_max α : ℝ} (hσ : 0 < σ)
    (hσ_le : σ ≤ σ_max) (hα0 : 0 < α) (hα1 : α ≤ 1) {ε₁ ε₂ : ℝ} (_hε : (ε₁, ε₂) ∈ epsFull)
    {P : Measure ℝ} (hP : P ∈ pSg θ σ)
    {M : Measure RStar} (hM : M ∈ realisableModel P ε₁ ε₂) :
    ENNReal.ofReal (1 - α) ≤
      (Measure.pi fun _ : Fin n ↦ M) {z | θ ∈ (ciSG n σ_max α).set z} := by
  have : IsProbabilityMeasure P := (mem_pSg_iff.mp hP).1
  have : IsProbabilityMeasure M := realisableModel.isProbabilityMeasure hM
  let μ : Measure (Fin n → RStar) := Measure.pi fun _ : Fin n ↦ M
  let p : ℝ := M.real (RStar.ofReal '' Set.univ)
  rcases eq_or_lt_of_le (measureReal_nonneg (μ := M) (s := RStar.ofReal '' Set.univ)) with
    hp0 | hp_pos
  · have hnull : μ {z : Fin n → RStar | 0 < pHat z} = 0 := pi_prob_pHat_pos_eq_zero M hp0.symm
    have hsub : {z : Fin n → RStar | θ ∈ (ciSG n σ_max α).set z}ᶜ ⊆
        {z : Fin n → RStar | 0 < pHat z} := by
      intro z hz
      by_contra hnot
      change ¬ 0 < pHat z at hnot
      have hz0 : pHat z = 0 := le_antisymm (not_lt.mp hnot) (pHat_nonneg z)
      apply hz
      change θ ∈ (ciSG n σ_max α).set z
      rw [ConfidenceInterval.mem_set_iff, ciSG_lower_def, ciSG_upper_def]
      simp only [Or.inl hz0, ↓reduceIte]
      exact ⟨bot_le, le_top⟩
    have hc0 : μ.real {z : Fin n → RStar | θ ∈ (ciSG n σ_max α).set z}ᶜ = 0 := by
      rw [measureReal_def, measure_mono_null hsub hnull, ENNReal.toReal_zero]
    have h1 : μ.real {z : Fin n → RStar | θ ∈ (ciSG n σ_max α).set z} = 1 := by
      have hc := probReal_compl_eq_one_sub (μ := μ) ((ciSG n σ_max α).measurableSet_mem θ)
      linarith
    rw [← ofReal_measureReal, h1]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · have hM_mnar : M ∈ mnar P := realisableModel_subset_mnar P ε₁ ε₂ hM
    let ν₀ : Measure ℝ := obsCondMeasure M
    have : IsProbabilityMeasure ν₀ := isProbabilityMeasure_obsCondMeasure M hp_pos
    let μY : ℝ := ∫ y, y ∂ν₀
    have hp1 : p ≤ 1 := measureReal_le_one
    have hbias := sub_gaussian_bias hσ hP hM_mnar hp_pos
    dsimp only at hbias
    rcases hbias with ⟨hmean_bias, hnu_pSg⟩
    let τ : ℝ := 4 * σ * Real.sqrt (Real.log (2 / p))
    have hlog2p_pos : 0 < Real.log (2 / p) :=
      Real.log_pos (by rw [lt_div_iff₀ hp_pos]; linarith)
    have hτ_pos : 0 < τ := by positivity
    have hsg := hasSubgaussianMGF_of_mem_pSg hτ_pos hnu_pSg
    let B₁ : Set (Fin n → RStar) :=
      {z : Fin n → RStar |
        Real.sqrt (2 * pHat z * (1 - pHat z) * Real.log (6 / α) / n) +
          3 * Real.log (6 / α) / n < |pHat z - p|}
    let r : ℕ → ℝ := fun k ↦
      4 * σ_max * Real.sqrt (Real.log 4 * Real.log (2 / p) * Real.log (4 / α) / k)
    let B₂ : Set (Fin n → RStar) :=
      {z : Fin n → RStar | 0 < pHat z ∧ r (obsSet z).card < |xBar z - μY|}
    have hB1 : μ.real B₁ ≤ α / 3 := empirical_bernstein_pHat hn hα0 hα1 M
    have hB2 : μ.real B₂ ≤ α / 2 := by
      have hcond : ∀ (κ : Type) [Fintype κ] [Nonempty κ],
          (Measure.pi fun _ : κ ↦ ν₀)
              {y : κ → ℝ | r (Fintype.card κ) <
                |(∑ i : κ, y i) / (Fintype.card κ : ℝ) - μY|} ≤ ENNReal.ofReal (α / 2) := by
        intro κ _ _
        have hσmax_pos : 0 < σ_max := hσ.trans_le hσ_le
        have hr_nn : 0 ≤ r (Fintype.card κ) := by dsimp [r]; positivity
        refine (subgaussian_pi_mean_tail hsg hr_nn).trans (ENNReal.ofReal_le_ofReal ?_)
        have hk_pos : (0 : ℝ) < Fintype.card κ := by positivity
        have hlog4_eq : Real.log 4 = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
        have hL4 : 0 ≤ Real.log (4 / α) := Real.log_nonneg (by rw [le_div_iff₀ hα0]; linarith)
        have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
        have hr_sq : (r (Fintype.card κ)) ^ 2 =
            16 * σ_max ^ 2 * (Real.log 4 * Real.log (2 / p) * Real.log (4 / α) /
              (Fintype.card κ : ℝ)) := by
          dsimp [r]
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
          ring
        have hexp_le : -(Fintype.card κ : ℝ) * (r (Fintype.card κ)) ^ 2 /
            (2 * (Real.log 2 * τ ^ 2)) ≤ -Real.log (4 / α) := by
          have hτ_sq : τ ^ 2 = 16 * σ ^ 2 * Real.log (2 / p) := by
            dsimp [τ]; rw [mul_pow, mul_pow, Real.sq_sqrt hlog2p_pos.le]; ring
          have hratio : -(Fintype.card κ : ℝ) * (r (Fintype.card κ)) ^ 2 /
              (2 * (Real.log 2 * τ ^ 2)) = -(σ_max / σ) ^ 2 * Real.log (4 / α) := by
            rw [hr_sq, hτ_sq, hlog4_eq]
            field_simp [hk_pos.ne', hlog2_pos.ne', hlog2p_pos.ne', hσ.ne']
          rw [hratio]
          have hge1 : (1 : ℝ) ≤ (σ_max / σ) ^ 2 := by
            have h1 : 1 ≤ σ_max / σ := (one_le_div hσ).mpr hσ_le
            nlinarith
          nlinarith
        calc
          2 * Real.exp (-(Fintype.card κ : ℝ) * (r (Fintype.card κ)) ^ 2 /
              (2 * (Real.log 2 * τ ^ 2)))
            ≤ 2 * Real.exp (-Real.log (4 / α)) := by gcongr
          _ = α / 2 := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]; ring
      have hpi := pi_prob_xBar_bad_le (n := n) M hp_pos r (α / 2) hcond
      rw [← ofReal_measureReal] at hpi
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hpi
    have hsub : {z : Fin n → RStar | θ ∈ (ciSG n σ_max α).set z}ᶜ ⊆ B₁ ∪ B₂ := by
      intro z hz
      by_contra hnot
      simp only [Set.mem_union, not_or] at hnot
      rcases hnot with ⟨h1, h2⟩
      apply hz
      change θ ∈ (ciSG n σ_max α).set z
      rw [ConfidenceInterval.mem_set_iff, ciSG_lower_def, ciSG_upper_def]
      by_cases hguard : pHat z = 0 ∨ pHatMinus n α z = 0
      · simp only [hguard, ↓reduceIte]; exact ⟨bot_le, le_top⟩
      · simp only [hguard, ↓reduceIte, EReal.coe_le_coe_iff]
        rcases not_or.mp hguard with ⟨hz0, hm0⟩
        have hzpos : 0 < pHat z := lt_of_le_of_ne (pHat_nonneg z) (Ne.symm hz0)
        have hmpos : 0 < pHatMinus n α z :=
          lt_of_le_of_ne (zero_le_pHatMinus α z) (Ne.symm hm0)
        have hgood1 : |pHat z - p| ≤
            Real.sqrt (2 * pHat z * (1 - pHat z) * Real.log (6 / α) / n) +
              3 * Real.log (6 / α) / n := not_lt.mp h1
        have hp_minus_le : pHatMinus n α z ≤ p := pHatMinus_le_of_good hp_pos.le hgood1
        have hdev : |xBar z - μY| ≤ r (obsSet z).card := by
          by_contra hgt; push Not at hgt; exact h2 ⟨hzpos, hgt⟩
        have hrSG_le : rSG p ≤ rSG (pHatMinus n α z) := rSG_anti hmpos hp_minus_le hp1
        have hlog_le : Real.log (2 / p) ≤ Real.log (2 / pHatMinus n α z) :=
          Real.log_le_log (div_pos two_pos hp_pos)
            (div_le_div_of_nonneg_left two_pos.le hmpos hp_minus_le)
        have hrad_le : r (obsSet z).card ≤
            4 * σ_max * Real.sqrt (Real.log 4 * Real.log (2 / pHatMinus n α z) *
              Real.log (4 / α) / (n * pHat z)) := by
          dsimp [r]
          rw [obsSet_card_eq_n_mul_pHat hn z]
          have hσmax_nn : 0 ≤ σ_max := (hσ.trans_le hσ_le).le
          have hL4_nn : 0 ≤ Real.log (4 / α) :=
            Real.log_nonneg (by rw [le_div_iff₀ hα0]; linarith)
          have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
          have hnp_pos : 0 < (n : ℝ) * pHat z := by positivity
          gcongr
        have hbias_le : |μY - θ| ≤ σ_max * rSG (pHatMinus n α z) :=
          hmean_bias.trans (mul_le_mul hσ_le hrSG_le (rSG_nonneg hp_pos hp1) (hσ.trans_le hσ_le).le)
        have htri : |xBar z - θ| ≤ σ_max * (rSG (pHatMinus n α z) +
            4 * Real.sqrt (Real.log 4 * Real.log (2 / pHatMinus n α z) *
              Real.log (4 / α) / (n * pHat z))) := by
          have h1 : |xBar z - θ| ≤ |xBar z - μY| + |μY - θ| := by
            have := abs_add_le (xBar z - μY) (μY - θ)
            simpa [sub_add_sub_cancel] using this
          linarith [h1, hdev, hrad_le, hbias_le]
        rw [abs_sub_le_iff] at htri
        constructor <;> linarith [htri.1, htri.2]
    exact measure_ge_one_sub_of_bad_le μ ((ciSG n σ_max α).measurableSet_mem θ) hsub hB1 hB2
      (by linarith)

/-- Membership of `ciSG` in `ciClassNonparam n α (pSgAll σ_max) epsFull`. -/
lemma ciSG_mem_ciClassNonparam {n : ℕ} (hn : 1 ≤ n) {σ_max α : ℝ} (hσ : 0 < σ_max)
    (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ciSG n σ_max α ∈ ciClassNonparam n α (pSgAll σ_max) epsFull := by
  rw [mem_ciClassNonparam_iff]
  intro P hP _ ε₁ ε₂ hε M hM
  rw [mem_pSgAll_iff] at hP
  rcases hP with ⟨θ, hPθ⟩
  have hmean : (∫ x, x ∂P) = θ := (mem_pSg_iff.mp hPθ).2.2.1
  rw [hmean]
  exact prop_sub_gaussian_CI_coverage hn hσ le_rfl hα0 hα1 hε hPθ hM

/-- Elementary comparison `(1 - p) * √(log (2 / (1 - p))) ≤ 2 * rSG p` for `p ∈ (0, 1)`. -/
private lemma one_sub_mul_sqrt_log_le_two_rSG {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (1 - p) * Real.sqrt (Real.log (2 / (1 - p))) ≤ 2 * rSG p := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  rw [rSG_def, mul_min_of_nonneg _ _ zero_le_two]
  refine le_min ?_ ?_
  · have hlog4 : (1 : ℝ) ≤ Real.log 4 := by
      have h2 : Real.exp 1 < 4 := Real.exp_one_lt_d9.trans (by norm_num)
      have h := Real.log_lt_log (Real.exp_pos 1) h2
      rw [Real.log_exp] at h
      exact h.le
    have h1p_log : 1 - p ≤ Real.log (1 / p) := by
      have h := Real.log_le_sub_one_of_pos hp0
      rw [one_div, Real.log_inv]; linarith
    have hsq : ((1 - p) * Real.sqrt (Real.log (2 / (1 - p)))) ^ 2 ≤
        (2 * Real.sqrt (Real.log 4 * Real.log (1 / p))) ^ 2 := by
      have hlog_nn : 0 ≤ Real.log (2 / (1 - p)) :=
        Real.log_nonneg (by rw [le_div_iff₀ h1p]; linarith)
      have hlogp_nn : 0 ≤ Real.log (1 / p) := Real.log_nonneg ((one_le_div hp0).mpr hp1.le)
      rw [mul_pow, Real.sq_sqrt hlog_nn, mul_pow,
        Real.sq_sqrt (mul_nonneg (by linarith) hlogp_nn)]
      have hmul2 : (1 - p) * Real.log (2 / (1 - p)) ≤ 2 := mul_log_two_div_le_two h1p
      calc
        (1 - p) ^ 2 * Real.log (2 / (1 - p))
          = (1 - p) * ((1 - p) * Real.log (2 / (1 - p))) := by ring
        _ ≤ (1 - p) * 2 := mul_le_mul_of_nonneg_left hmul2 h1p.le
        _ ≤ Real.log (1 / p) * 2 := by linarith
        _ ≤ 2 ^ 2 * (Real.log 4 * Real.log (1 / p)) := by nlinarith
    have hnn : 0 ≤ (1 - p) * Real.sqrt (Real.log (2 / (1 - p))) :=
      mul_nonneg h1p.le (Real.sqrt_nonneg _)
    calc
      (1 - p) * Real.sqrt (Real.log (2 / (1 - p)))
        = Real.sqrt (((1 - p) * Real.sqrt (Real.log (2 / (1 - p)))) ^ 2) := (Real.sqrt_sq hnn).symm
      _ ≤ Real.sqrt ((2 * Real.sqrt (Real.log 4 * Real.log (1 / p))) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = 2 * Real.sqrt (Real.log 4 * Real.log (1 / p)) := Real.sqrt_sq (by positivity)
  · have hcoef : 1 - p ≤ 2 * (11 * (1 - p) / (5 * p)) := by
      rw [mul_div_assoc', le_div_iff₀ (by positivity)]
      nlinarith
    calc
      (1 - p) * Real.sqrt (Real.log (2 / (1 - p)))
        ≤ (2 * (11 * (1 - p) / (5 * p))) * Real.sqrt (Real.log (2 / (1 - p))) :=
          mul_le_mul_of_nonneg_right hcoef (Real.sqrt_nonneg _)
      _ = 2 * ((11 * (1 - p) / (5 * p)) * Real.sqrt (Real.log (2 / (1 - p)))) := by ring

private lemma sg_len_of_bad_event {n : ℕ} {α σ_max K p : ℝ} (M : Measure RStar)
    [IsProbabilityMeasure M] {B : Set (Fin n → RStar)}
    (hB : (Measure.pi fun _ : Fin n ↦ M).real B ≤ α / 2)
    (hgood : ∀ z : Fin n → RStar, z ∉ B → 0 < pHat z ∧ 0 < pHatMinus n α z ∧
      2 * (rSG (pHatMinus n α z) +
        4 * Real.sqrt (Real.log 4 * Real.log (2 / pHatMinus n α z) *
          Real.log (4 / α) / (n * pHat z))) ≤
        K * (1 / Real.sqrt n + rSG p))
    (hσmax : 0 < σ_max) :
    ENNReal.ofReal (1 - α / 2) ≤
      (Measure.pi fun _ : Fin n ↦ M)
        {z | (ciSG n σ_max α).length z ≤
          ENNReal.ofReal (K * σ_max * (1 / Real.sqrt n + rSG p))} := by
  let G : Set (Fin n → RStar) :=
    {z | (ciSG n σ_max α).length z ≤
      ENNReal.ofReal (K * σ_max * (1 / Real.sqrt n + rSG p))}
  have hmG : MeasurableSet G := (ciSG n σ_max α).measurable_length measurableSet_Iic
  refine measure_ge_one_sub_of_single_bad (Measure.pi fun _ : Fin n ↦ M) hmG (fun z hz ↦ ?_) hB
  by_contra hnot
  rcases hgood z hnot with ⟨hpHat_pos, hpm_pos, hcomb⟩
  apply hz
  change (ciSG n σ_max α).length z ≤ _
  rw [ciSG_length_of_pos hpHat_pos.ne' hpm_pos.ne']
  refine ENNReal.ofReal_le_ofReal ?_
  have hstep := mul_le_mul_of_nonneg_left hcomb hσmax.le
  linarith [hstep]

private lemma sg_len_case1_pt {n : ℕ} (hn : 1 ≤ n) {α K p : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hp_pos : 0 < p) (hp1 : p ≤ 1)
    (hLn_le : Real.log (6 / α) / n ≤ 1 / 100)
    (hK1 : 2 * (5 * Real.sqrt (18 * Real.log (6 / α)) +
      4 * Real.sqrt (2 * Real.log 4 * Real.log 4 * Real.log (4 / α))) ≤ K)
    {z : Fin n → RStar} (hz : 1 - 3 * Real.log (2 / α) / n ≤ pHat z) :
    0 < pHat z ∧ 0 < pHatMinus n α z ∧
      2 * (rSG (pHatMinus n α z) +
        4 * Real.sqrt (Real.log 4 * Real.log (2 / pHatMinus n α z) *
          Real.log (4 / α) / (n * pHat z))) ≤
        K * (1 / Real.sqrt n + rSG p) := by
  have hα6 : α ≤ 6 := by linarith
  have hn_pos : (0 : ℝ) < n := by positivity
  let L4 : ℝ := Real.log (4 / α)
  let L6 : ℝ := Real.log (6 / α)
  have hL4_pos : 0 < L4 := Real.log_pos (by rw [lt_div_iff₀ hα0]; linarith)
  have hL6_pos : 0 < L6 := Real.log_pos (by rw [lt_div_iff₀ hα0]; linarith)
  have hK_nn : 0 ≤ K := le_trans (by positivity) hK1
  have hL2_le : Real.log (2 / α) ≤ L6 := Real.log_le_log (by positivity) (by gcongr; norm_num)
  have h1_pHat : 1 - pHat z ≤ 3 * L6 / n := by
    have : 3 * Real.log (2 / α) / n ≤ 3 * L6 / n :=
      div_le_div_of_nonneg_right (by linarith) hn_pos.le
    linarith
  have hpHat_ge : (1 / 2 : ℝ) ≤ pHat z := by
    have h3 : 3 * L6 / n = 3 * (L6 / n) := by ring
    linarith [h1_pHat, hLn_le, h3]
  have hpHat_pos : 0 < pHat z := by linarith
  have hsq_rad : Real.sqrt (2 * pHat z * (1 - pHat z) * L6 / n) ≤ 3 * L6 / n := by
    have h1 : 2 * pHat z * (1 - pHat z) * L6 / n ≤ (3 * L6 / n) ^ 2 := by
      have hq1 : pHat z ≤ 1 := pHat_le_one z
      have h1m0 : 0 ≤ 1 - pHat z := sub_nonneg.mpr hq1
      calc
        2 * pHat z * (1 - pHat z) * L6 / n
          ≤ 2 * 1 * (3 * L6 / n) * (L6 / n) := by
            rw [mul_div_assoc]
            have h2q : 2 * pHat z * (1 - pHat z) ≤ 2 * 1 * (3 * L6 / n) := by nlinarith
            exact mul_le_mul_of_nonneg_right h2q (by positivity)
        _ = 6 * (L6 / n) ^ 2 := by ring
        _ ≤ (3 * L6 / n) ^ 2 := by
            have hsq : (3 * L6 / n) ^ 2 = 9 * (L6 / n) ^ 2 := by ring
            nlinarith [sq_nonneg (L6 / n), hsq]
    exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))
  have h1_pHatMinus : 1 - pHatMinus n α z ≤ 9 * L6 / n := by
    have hpm : pHat z - Real.sqrt (2 * pHat z * (1 - pHat z) * L6 / n) - 3 * L6 / n ≤
        pHatMinus n α z := pHatMinus_ge_sub α z
    have h93 : 9 * L6 / n = 3 * (3 * L6 / n) := by ring
    linarith [hpm, h1_pHat, hsq_rad, h93]
  have hpHatMinus_ge : (1 / 2 : ℝ) ≤ pHatMinus n α z := by
    have h9 : 9 * L6 / n = 9 * (L6 / n) := by ring
    linarith [h1_pHatMinus, hLn_le, h9]
  have hpHatMinus_pos : 0 < pHatMinus n α z := by linarith
  refine ⟨hpHat_pos, hpHatMinus_pos, ?_⟩
  let u : ℝ := 1 - pHatMinus n α z
  have hu0 : 0 ≤ u := sub_nonneg.mpr (pHatMinus_le_one hα0 hα6 z)
  have hu_le : u ≤ 9 * L6 / n := h1_pHatMinus
  have hu_sqlog : u * Real.sqrt (Real.log (2 / u)) ≤ Real.sqrt (18 * L6) / Real.sqrt n := by
    rcases eq_or_lt_of_le hu0 with hu_eq0 | hu_pos
    · rw [← hu_eq0, zero_mul]; positivity
    · have h2 : u * Real.log (2 / u) ≤ 2 := mul_log_two_div_le_two hu_pos
      have hlog_nn : 0 ≤ Real.log (2 / u) :=
        Real.log_nonneg (by rw [le_div_iff₀ hu_pos]; linarith [zero_le_pHatMinus α z])
      have hsq : (u * Real.sqrt (Real.log (2 / u))) ^ 2 ≤ (18 * L6) / n := by
        rw [mul_pow, Real.sq_sqrt hlog_nn]
        calc
          u ^ 2 * Real.log (2 / u) = u * (u * Real.log (2 / u)) := by ring
          _ ≤ (9 * L6 / n) * 2 :=
              mul_le_mul hu_le h2 (mul_nonneg hu_pos.le hlog_nn) (by positivity)
          _ = (18 * L6) / n := by ring
      calc
        u * Real.sqrt (Real.log (2 / u))
          = Real.sqrt ((u * Real.sqrt (Real.log (2 / u))) ^ 2) :=
            (Real.sqrt_sq (mul_nonneg hu_pos.le (Real.sqrt_nonneg _))).symm
        _ ≤ Real.sqrt ((18 * L6) / n) := Real.sqrt_le_sqrt hsq
        _ = Real.sqrt (18 * L6) / Real.sqrt n := Real.sqrt_div (by positivity) n
  have hrSG_bound : rSG (pHatMinus n α z) ≤ 5 * Real.sqrt (18 * L6) / Real.sqrt n := by
    rw [rSG_def]
    refine (min_le_right _ _).trans ?_
    have hcoef : 11 * u / (5 * pHatMinus n α z) ≤ 5 * u := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [hu0, hpHatMinus_ge]
    calc
      (11 * u / (5 * pHatMinus n α z)) * Real.sqrt (Real.log (2 / u))
        ≤ (5 * u) * Real.sqrt (Real.log (2 / u)) :=
          mul_le_mul_of_nonneg_right hcoef (Real.sqrt_nonneg _)
      _ = 5 * (u * Real.sqrt (Real.log (2 / u))) := by ring
      _ ≤ 5 * (Real.sqrt (18 * L6) / Real.sqrt n) := by gcongr
      _ = 5 * Real.sqrt (18 * L6) / Real.sqrt n := by ring
  have hrad_bound : Real.sqrt (Real.log 4 * Real.log (2 / pHatMinus n α z) * L4 / (n * pHat z)) ≤
      Real.sqrt (2 * Real.log 4 * Real.log 4 * L4) / Real.sqrt n := by
    have hlog_le : Real.log (2 / pHatMinus n α z) ≤ Real.log 4 :=
      Real.log_le_log (div_pos two_pos hpHatMinus_pos)
        (by rw [div_le_iff₀ hpHatMinus_pos]; linarith)
    have hdiv : Real.log 4 * Real.log (2 / pHatMinus n α z) * L4 / (n * pHat z) ≤
        (2 * Real.log 4 * Real.log 4 * L4) / n := by
      have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      have hnum : Real.log 4 * Real.log (2 / pHatMinus n α z) * L4 ≤
          Real.log 4 * Real.log 4 * L4 := by gcongr
      calc
        Real.log 4 * Real.log (2 / pHatMinus n α z) * L4 / (n * pHat z)
          ≤ (Real.log 4 * Real.log 4 * L4) / (n * (1 / 2)) :=
            div_le_div₀ (by positivity) hnum (by positivity)
              (mul_le_mul_of_nonneg_left hpHat_ge hn_pos.le)
        _ = (2 * Real.log 4 * Real.log 4 * L4) / n := by ring
    calc
      Real.sqrt (Real.log 4 * Real.log (2 / pHatMinus n α z) * L4 / (n * pHat z))
        ≤ Real.sqrt ((2 * Real.log 4 * Real.log 4 * L4) / n) := Real.sqrt_le_sqrt hdiv
      _ = Real.sqrt (2 * Real.log 4 * Real.log 4 * L4) / Real.sqrt n :=
          Real.sqrt_div (by positivity) n
  have hrSG_nn : 0 ≤ rSG p := rSG_nonneg hp_pos hp1
  have hsq_nn : 0 ≤ 1 / Real.sqrt n := by positivity
  have h1 : 2 * (rSG (pHatMinus n α z) +
      4 * Real.sqrt (Real.log 4 * Real.log (2 / pHatMinus n α z) * L4 / (n * pHat z))) ≤
      (2 * (5 * Real.sqrt (18 * L6) +
        4 * Real.sqrt (2 * Real.log 4 * Real.log 4 * L4))) * (1 / Real.sqrt n) := by
    have heq1 : 5 * Real.sqrt (18 * L6) / Real.sqrt n =
        5 * Real.sqrt (18 * L6) * (1 / Real.sqrt n) := by ring
    have heq2 : Real.sqrt (2 * Real.log 4 * Real.log 4 * L4) / Real.sqrt n =
        Real.sqrt (2 * Real.log 4 * Real.log 4 * L4) * (1 / Real.sqrt n) := by ring
    linarith [hrSG_bound, hrad_bound, heq1, heq2]
  have h2 : (2 * (5 * Real.sqrt (18 * L6) +
      4 * Real.sqrt (2 * Real.log 4 * Real.log 4 * L4))) * (1 / Real.sqrt n) ≤
      K * (1 / Real.sqrt n) := mul_le_mul_of_nonneg_right hK1 hsq_nn
  have h3 : 0 ≤ K * rSG p := mul_nonneg hK_nn hrSG_nn
  linarith [h1, h2, h3]

private lemma sg_len_case2_rSG_bound {n_real p pm ph L6 : ℝ} (hn_pos : 0 < n_real)
    (hLn_le : L6 / n_real ≤ 1 / 100) (hL6_pos : 0 < L6)
    (hp_pos : 0 < p) (h1p_ge : 1 / n_real ≤ 1 - p)
    (hph1 : ph ≤ 1) (hpm_ge : 1 / 4 ≤ pm) (hpm_le_p : pm ≤ p)
    (hgood : |ph - p| ≤ Real.sqrt (2 * ph * (1 - ph) * L6 / n_real) + 3 * L6 / n_real)
    (hgap : p - pm ≤ 2 * (Real.sqrt (2 * ph * (1 - ph) * L6 / n_real) + 3 * L6 / n_real)) :
    rSG pm ≤ 18 * rSG p +
      9 * (2 * Real.sqrt (4 * L6) + 2 * Real.sqrt (32 * L6 * Real.sqrt L6) +
        6 * L6 * Real.sqrt 2) / Real.sqrt n_real := by
  have h1p_pos : 0 < 1 - p := lt_of_lt_of_le (by positivity) h1p_ge
  have hlog_2n_ge : Real.log (2 / (1 - p)) ≤ Real.log (2 * n_real) := by
    refine Real.log_le_log (div_pos two_pos h1p_pos) ?_
    rw [div_le_iff₀ h1p_pos]
    have hmul := mul_le_mul_of_nonneg_left h1p_ge (show (0 : ℝ) ≤ 2 * n_real by positivity)
    have h2 : (2 * n_real) * (1 / n_real) = 2 := by
      rw [mul_one_div, mul_div_cancel_right₀ 2 hn_pos.ne']
    linarith [hmul, h2]
  have h1pm_pos : 0 < 1 - pm := by linarith [h1p_pos, hpm_le_p]
  have hlog_pm_le : Real.log (2 / (1 - pm)) ≤ Real.log (2 / (1 - p)) :=
    Real.log_le_log (div_pos two_pos h1pm_pos)
      (div_le_div_of_nonneg_left two_pos.le h1p_pos (by linarith [hpm_le_p]))
  have hlog2n_le_2n : Real.log (2 * n_real) ≤ 2 * n_real := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * n_real by positivity)
    linarith [h]
  have hlog2n_le_4sqn : Real.log (2 * n_real) ≤ 4 * Real.sqrt n_real := by
    have h1 : Real.log (2 * n_real) = 2 * Real.log (Real.sqrt (2 * n_real)) := by
      rw [show (2 : ℝ) * Real.log (Real.sqrt (2 * n_real)) =
          Real.log ((Real.sqrt (2 * n_real)) ^ 2) by simp [Real.log_pow],
        Real.sq_sqrt (by positivity)]
    have h2 : Real.log (Real.sqrt (2 * n_real)) ≤ Real.sqrt (2 * n_real) := by
      have h := Real.log_le_sub_one_of_pos
        (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2 * n_real))
      linarith [h]
    have h3 : Real.sqrt (2 * n_real) ≤ 2 * Real.sqrt n_real := by
      rw [Real.sqrt_mul zero_le_two]
      have hsq2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      nlinarith [hsq2, Real.sqrt_nonneg n_real]
    linarith [h1, h2, h3]
  have h1_ph_le : 1 - ph ≤ (1 - p) + 4 * Real.sqrt (L6 / n_real) := by
    have hdiff : p - ph ≤ Real.sqrt (2 * ph * (1 - ph) * L6 / n_real) + 3 * L6 / n_real :=
      (abs_sub_le_iff.mp hgood).2
    have hsq1 : Real.sqrt (2 * ph * (1 - ph) * L6 / n_real) ≤ Real.sqrt (L6 / n_real) := by
      refine Real.sqrt_le_sqrt ?_
      have hq : ph * (1 - ph) ≤ 1 / 4 := by nlinarith [sq_nonneg (ph - 1 / 2)]
      rw [mul_div_assoc]; nlinarith [hq, show (0 : ℝ) ≤ L6 / n_real by positivity]
    have hlin1 : L6 / n_real ≤ Real.sqrt (L6 / n_real) := by
      calc
        L6 / n_real = Real.sqrt (L6 / n_real) * Real.sqrt (L6 / n_real) :=
          (Real.mul_self_sqrt (by positivity)).symm
        _ ≤ 1 * Real.sqrt (L6 / n_real) := by
          have hle1 : Real.sqrt (L6 / n_real) ≤ 1 :=
            Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [hLn_le]⟩
          exact mul_le_mul_of_nonneg_right hle1 (Real.sqrt_nonneg _)
        _ = Real.sqrt (L6 / n_real) := one_mul _
    have h3 : 3 * L6 / n_real = 3 * (L6 / n_real) := by ring
    linarith [hdiff, hsq1, hlin1, h3]
  have hsq_gap : Real.sqrt (2 * ph * (1 - ph) * L6 / n_real) ≤
      Real.sqrt (2 * (1 - p) * L6 / n_real) +
        Real.sqrt (8 * (L6 / n_real) * Real.sqrt (L6 / n_real)) := by
    have h1 : 2 * ph * (1 - ph) * L6 / n_real ≤
        2 * (1 - p) * L6 / n_real + 8 * (L6 / n_real) * Real.sqrt (L6 / n_real) := by
      have h1m0 : 0 ≤ 1 - ph := sub_nonneg.mpr hph1
      calc
        2 * ph * (1 - ph) * L6 / n_real
          ≤ 2 * 1 * (1 - ph) * (L6 / n_real) := by
            rw [mul_div_assoc]
            exact mul_le_mul_of_nonneg_right (by nlinarith [hph1, h1m0]) (by positivity)
        _ ≤ 2 * ((1 - p) + 4 * Real.sqrt (L6 / n_real)) * (L6 / n_real) := by
            have := mul_le_mul_of_nonneg_left h1_ph_le (show (0 : ℝ) ≤ 2 by norm_num)
            exact mul_le_mul_of_nonneg_right (by linarith [this]) (by positivity)
        _ = 2 * (1 - p) * L6 / n_real + 8 * (L6 / n_real) * Real.sqrt (L6 / n_real) := by ring
    exact (Real.sqrt_le_sqrt h1).trans (sqrt_add_le_sqrt_add_sqrt (by positivity) (by positivity))
  have hA : Real.sqrt (2 * (1 - p) * L6 / n_real) * Real.sqrt (Real.log (2 / (1 - p))) ≤
      Real.sqrt (4 * L6) / Real.sqrt n_real := by
    rw [← Real.sqrt_mul (by positivity)]
    have hmul : 2 * (1 - p) * L6 / n_real * Real.log (2 / (1 - p)) ≤ (4 * L6) / n_real := by
      have h2 := mul_log_two_div_le_two h1p_pos
      calc
        2 * (1 - p) * L6 / n_real * Real.log (2 / (1 - p))
          = (2 * L6 / n_real) * ((1 - p) * Real.log (2 / (1 - p))) := by ring
        _ ≤ (2 * L6 / n_real) * 2 := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (4 * L6) / n_real := by ring
    exact (Real.sqrt_le_sqrt hmul).trans_eq (Real.sqrt_div (by positivity) n_real)
  have hB : Real.sqrt (8 * (L6 / n_real) * Real.sqrt (L6 / n_real)) *
      Real.sqrt (Real.log (2 / (1 - p))) ≤
      Real.sqrt (32 * L6 * Real.sqrt L6) / Real.sqrt n_real := by
    rw [← Real.sqrt_mul (by positivity)]
    have hmul : 8 * (L6 / n_real) * Real.sqrt (L6 / n_real) * Real.log (2 / (1 - p)) ≤
        (32 * L6 * Real.sqrt L6) / n_real := by
      have hlog_le : Real.log (2 / (1 - p)) ≤ 4 * Real.sqrt n_real :=
        hlog_2n_ge.trans hlog2n_le_4sqn
      have hsq_div : Real.sqrt (L6 / n_real) = Real.sqrt L6 / Real.sqrt n_real :=
        Real.sqrt_div hL6_pos.le n_real
      have hsn : Real.sqrt n_real ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
      calc
        8 * (L6 / n_real) * Real.sqrt (L6 / n_real) * Real.log (2 / (1 - p))
          ≤ 8 * (L6 / n_real) * (Real.sqrt L6 / Real.sqrt n_real) * (4 * Real.sqrt n_real) := by
            rw [← hsq_div]
            exact mul_le_mul_of_nonneg_left hlog_le (by positivity)
        _ = (32 * L6 * Real.sqrt L6) / n_real * (Real.sqrt n_real / Real.sqrt n_real) := by ring
        _ = (32 * L6 * Real.sqrt L6) / n_real := by rw [div_self hsn, mul_one]
    exact (Real.sqrt_le_sqrt hmul).trans_eq (Real.sqrt_div (by positivity) n_real)
  have hC : (6 * L6 / n_real) * Real.sqrt (Real.log (2 / (1 - p))) ≤
      6 * L6 * Real.sqrt 2 / Real.sqrt n_real := by
    have hsq : Real.sqrt (Real.log (2 / (1 - p))) ≤ Real.sqrt 2 * Real.sqrt n_real :=
      (Real.sqrt_le_sqrt (hlog_2n_ge.trans hlog2n_le_2n)).trans_eq
        (Real.sqrt_mul zero_le_two n_real)
    have hsn : Real.sqrt n_real ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
    have hsqn : Real.sqrt n_real * Real.sqrt n_real = n_real := Real.mul_self_sqrt hn_pos.le
    calc
      (6 * L6 / n_real) * Real.sqrt (Real.log (2 / (1 - p)))
        ≤ (6 * L6 / n_real) * (Real.sqrt 2 * Real.sqrt n_real) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = (6 * L6 * Real.sqrt 2 * Real.sqrt n_real) / (Real.sqrt n_real * Real.sqrt n_real) := by
          rw [hsqn]; ring
      _ = 6 * L6 * Real.sqrt 2 / Real.sqrt n_real := by rw [mul_div_mul_right _ _ hsn]
  have hgap_mul : (p - pm) * Real.sqrt (Real.log (2 / (1 - p))) ≤
      (2 * Real.sqrt (4 * L6) + 2 * Real.sqrt (32 * L6 * Real.sqrt L6) +
        6 * L6 * Real.sqrt 2) / Real.sqrt n_real := by
    have hgap_le : p - pm ≤
        2 * Real.sqrt (2 * (1 - p) * L6 / n_real) +
          2 * Real.sqrt (8 * (L6 / n_real) * Real.sqrt (L6 / n_real)) + 6 * L6 / n_real := by
      have h6 : 2 * (3 * L6 / n_real) = 6 * L6 / n_real := by ring
      linarith [hgap, hsq_gap, h6]
    have hmul := mul_le_mul_of_nonneg_right hgap_le (Real.sqrt_nonneg (Real.log (2 / (1 - p))))
    have hrhs : (2 * Real.sqrt (4 * L6) + 2 * Real.sqrt (32 * L6 * Real.sqrt L6) +
        6 * L6 * Real.sqrt 2) / Real.sqrt n_real =
        2 * (Real.sqrt (4 * L6) / Real.sqrt n_real) +
          2 * (Real.sqrt (32 * L6 * Real.sqrt L6) / Real.sqrt n_real) +
          6 * L6 * Real.sqrt 2 / Real.sqrt n_real := by ring
    linarith [hmul, hA, hB, hC, hrhs]
  rw [rSG_def]
  refine (min_le_right _ _).trans ?_
  have h1m_nn : 0 ≤ 1 - pm := h1pm_pos.le
  have hcoef : 11 * (1 - pm) / (5 * pm) ≤ 9 * (1 - pm) := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [h1m_nn, hpm_ge]
  have h1 : (11 * (1 - pm) / (5 * pm)) * Real.sqrt (Real.log (2 / (1 - pm))) ≤
      9 * (1 - pm) * Real.sqrt (Real.log (2 / (1 - p))) :=
    mul_le_mul hcoef (Real.sqrt_le_sqrt hlog_pm_le) (Real.sqrt_nonneg _)
      (mul_nonneg (by norm_num) h1m_nn)
  have hsplit : 9 * (1 - pm) * Real.sqrt (Real.log (2 / (1 - p))) =
      9 * ((1 - p) * Real.sqrt (Real.log (2 / (1 - p)))) +
        9 * ((p - pm) * Real.sqrt (Real.log (2 / (1 - p)))) := by ring
  have hp_lt1 : p < 1 := by linarith [h1p_pos]
  have hbase := one_sub_mul_sqrt_log_le_two_rSG hp_pos hp_lt1
  have heq9 : 9 * ((2 * Real.sqrt (4 * L6) + 2 * Real.sqrt (32 * L6 * Real.sqrt L6) +
      6 * L6 * Real.sqrt 2) / Real.sqrt n_real) =
      9 * (2 * Real.sqrt (4 * L6) + 2 * Real.sqrt (32 * L6 * Real.sqrt L6) +
        6 * L6 * Real.sqrt 2) / Real.sqrt n_real := by ring
  linarith [h1, hsplit, hbase, hgap_mul, heq9]

private lemma sg_len_case2_pt {n : ℕ} (hn : 1 ≤ n) {α K p : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hp_lo : (1 / 2 : ℝ) ≤ p) (hp_hi : p ≤ 1 - 1 / (n : ℝ)) (hp1 : p ≤ 1)
    (hLn_le : Real.log (6 / α) / n ≤ 1 / 100)
    (hK2 : 2 * (9 * (2 * Real.sqrt (4 * Real.log (6 / α)) +
      2 * Real.sqrt (32 * Real.log (6 / α) * Real.sqrt (Real.log (6 / α))) +
      6 * Real.log (6 / α) * Real.sqrt 2) +
      4 * Real.sqrt (4 * Real.log 4 * Real.log 8 * Real.log (4 / α))) ≤ K)
    (hK40 : (40 : ℝ) ≤ K)
    {z : Fin n → RStar}
    (hgood : |pHat z - p| ≤
      Real.sqrt (2 * pHat z * (1 - pHat z) * Real.log (6 / α) / n) +
        3 * Real.log (6 / α) / n) :
    0 < pHat z ∧ 0 < pHatMinus n α z ∧
      2 * (rSG (pHatMinus n α z) +
        4 * Real.sqrt (Real.log 4 * Real.log (2 / pHatMinus n α z) *
          Real.log (4 / α) / (n * pHat z))) ≤
        K * (1 / Real.sqrt n + rSG p) := by
  have hα6 : α ≤ 6 := by linarith
  have hn_pos : (0 : ℝ) < n := by positivity
  have hp_pos : 0 < p := by linarith
  let L4 : ℝ := Real.log (4 / α)
  let L6 : ℝ := Real.log (6 / α)
  have hL4_pos : 0 < L4 := Real.log_pos (by rw [lt_div_iff₀ hα0]; linarith)
  have hL6_pos : 0 < L6 := Real.log_pos (by rw [lt_div_iff₀ hα0]; linarith)
  have hpm_le_p : pHatMinus n α z ≤ p := pHatMinus_le_of_good hp_pos.le hgood
  have hgap : p - pHatMinus n α z ≤
      2 * (Real.sqrt (2 * pHat z * (1 - pHat z) * L6 / n) + 3 * L6 / n) :=
    sub_pHatMinus_le_of_good hgood
  have hsq_q : Real.sqrt (2 * pHat z * (1 - pHat z) * L6 / n) ≤ 8 / 100 := by
    have h1 : 2 * pHat z * (1 - pHat z) * L6 / n ≤ (8 / 100 : ℝ) ^ 2 := by
      have hq := pHat_mul_one_sub_le_quarter z
      have h2 : 2 * pHat z * (1 - pHat z) * (L6 / n) ≤ (1 / 2) * (1 / 100) :=
        mul_le_mul (by linarith [hq]) hLn_le (by positivity) (by norm_num)
      rw [mul_div_assoc]; linarith [h2]
    exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by norm_num))
  have hpm_ge : (1 / 4 : ℝ) ≤ pHatMinus n α z := by
    have h3 : 3 * L6 / n = 3 * (L6 / n) := by ring
    linarith [hgap, hsq_q, hLn_le, hp_lo, h3]
  have hpm_pos : 0 < pHatMinus n α z := by linarith [hpm_ge]
  have hpHat_ge : (1 / 4 : ℝ) ≤ pHat z := hpm_ge.trans (pHatMinus_le_pHat hα0 hα6 z)
  have hpHat_pos : 0 < pHat z := by linarith [hpHat_ge]
  refine ⟨hpHat_pos, hpm_pos, ?_⟩
  have hrSG_bound := sg_len_case2_rSG_bound hn_pos hLn_le hL6_pos hp_pos (by linarith [hp_hi])
    (pHat_le_one z) hpm_ge hpm_le_p hgood hgap
  have hrad_bound : Real.sqrt (Real.log 4 * Real.log (2 / pHatMinus n α z) * L4 /
      (n * pHat z)) ≤ Real.sqrt (4 * Real.log 4 * Real.log 8 * L4) / Real.sqrt n := by
    have hlog_le : Real.log (2 / pHatMinus n α z) ≤ Real.log 8 :=
      Real.log_le_log (div_pos two_pos hpm_pos) (by rw [div_le_iff₀ hpm_pos]; linarith [hpm_ge])
    have hdiv : Real.log 4 * Real.log (2 / pHatMinus n α z) * L4 / (n * pHat z) ≤
        (4 * Real.log 4 * Real.log 8 * L4) / n := by
      have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      have hnum : Real.log 4 * Real.log (2 / pHatMinus n α z) * L4 ≤
          Real.log 4 * Real.log 8 * L4 := by gcongr
      calc
        Real.log 4 * Real.log (2 / pHatMinus n α z) * L4 / (n * pHat z)
          ≤ (Real.log 4 * Real.log 8 * L4) / (n * (1 / 4)) :=
            div_le_div₀ (by positivity) hnum (by positivity)
              (mul_le_mul_of_nonneg_left hpHat_ge hn_pos.le)
        _ = (4 * Real.log 4 * Real.log 8 * L4) / n := by ring
    exact (Real.sqrt_le_sqrt hdiv).trans_eq (Real.sqrt_div (by positivity) n)
  let c2 : ℝ := 2 * (9 * (2 * Real.sqrt (4 * L6) + 2 * Real.sqrt (32 * L6 * Real.sqrt L6) +
    6 * L6 * Real.sqrt 2) + 4 * Real.sqrt (4 * Real.log 4 * Real.log 8 * L4))
  have hc2_eq : 2 * (9 * (2 * Real.sqrt (4 * L6) + 2 * Real.sqrt (32 * L6 * Real.sqrt L6) +
      6 * L6 * Real.sqrt 2) / Real.sqrt n +
      4 * (Real.sqrt (4 * Real.log 4 * Real.log 8 * L4) / Real.sqrt n)) =
      c2 * (1 / Real.sqrt n) := by
    dsimp only [c2]; ring
  have hrSG_nn : 0 ≤ rSG p := rSG_nonneg hp_pos hp1
  have hsq_nn : 0 ≤ 1 / Real.sqrt n := by positivity
  have h36 : 36 * rSG p ≤ K * rSG p := mul_le_mul_of_nonneg_right (by linarith [hK40]) hrSG_nn
  have hc2_le : c2 * (1 / Real.sqrt n) ≤ K * (1 / Real.sqrt n) :=
    mul_le_mul_of_nonneg_right hK2 hsq_nn
  have hstep1 : 2 * (rSG (pHatMinus n α z) +
      4 * Real.sqrt (Real.log 4 * Real.log (2 / pHatMinus n α z) * L4 / (n * pHat z))) ≤
      36 * rSG p + c2 * (1 / Real.sqrt n) := by
    linarith [hrSG_bound, hrad_bound, hc2_eq]
  have hK_split : K * (1 / Real.sqrt n + rSG p) = K * rSG p + K * (1 / Real.sqrt n) := by ring
  linarith [hstep1, h36, hc2_le, hK_split]

private lemma sg_len_case3_pt {n : ℕ} (hn : 1 ≤ n) {α K p : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hK40 : (40 : ℝ) ≤ K)
    (hp_lb : 27 * Real.log (6 / α) / n ≤ p) (hp_lt : p < 1 / 2) (hp1 : p ≤ 1)
    {z : Fin n → RStar} (hlo : 2 * p / 3 ≤ pHat z) (hhi : pHat z ≤ 4 * p / 3) :
    0 < pHat z ∧ 0 < pHatMinus n α z ∧
      2 * (rSG (pHatMinus n α z) +
        4 * Real.sqrt (Real.log 4 * Real.log (2 / pHatMinus n α z) *
          Real.log (4 / α) / (n * pHat z))) ≤
        K * (1 / Real.sqrt n + rSG p) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  let L4 : ℝ := Real.log (4 / α)
  let L6 : ℝ := Real.log (6 / α)
  have hL4_pos : 0 < L4 := Real.log_pos (by rw [lt_div_iff₀ hα0]; linarith)
  have hL6_pos : 0 < L6 := Real.log_pos (by rw [lt_div_iff₀ hα0]; linarith)
  have hL4_le_L6 : L4 ≤ L6 := Real.log_le_log (by positivity) (by gcongr; norm_num)
  have hp_pos : 0 < p := lt_of_lt_of_le (by positivity) hp_lb
  have hpHat_pos : 0 < pHat z := lt_of_lt_of_le (by positivity) hlo
  have hpm_ge : 2 * p / 9 ≤ pHatMinus n α z :=
    pHatMinus_ge_two_ninths_of_window hn hα0 hα1 hp_lb hlo hhi
  have hpm_pos : 0 < pHatMinus n α z := lt_of_lt_of_le (by positivity) hpm_ge
  refine ⟨hpHat_pos, hpm_pos, ?_⟩
  have hrSG_eq : rSG p = Real.sqrt (Real.log 4 * Real.log (1 / p)) :=
    rSG_eq_left_of_le_nine_tenths hp_pos (by linarith)
  have hinv_gt2 : (2 : ℝ) < 1 / p := by rw [lt_div_iff₀ hp_pos]; linarith
  have hlog_inv_pos : 0 < Real.log (1 / p) := Real.log_pos (by linarith)
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hlog_1 : Real.log (1 / pHatMinus n α z) ≤ 4 * Real.log (1 / p) := by
    have hle : 1 / pHatMinus n α z ≤ (1 / p) ^ (4 : ℕ) := by
      have h1 : 1 / pHatMinus n α z ≤ 9 / (2 * p) := by
        rw [div_le_div_iff₀ hpm_pos (by positivity)]; linarith
      have h2 : (9 / 2 : ℝ) ≤ (1 / p) ^ (3 : ℕ) := by
        have hsq : (4 : ℝ) < (1 / p) ^ (2 : ℕ) := by nlinarith [hinv_gt2]
        have hcu : (8 : ℝ) < (1 / p) ^ (3 : ℕ) := by
          have : (1 / p) ^ (3 : ℕ) = (1 / p) ^ (2 : ℕ) * (1 / p) := by ring
          nlinarith [hsq, hinv_gt2, this]
        linarith
      have h3 : 9 / (2 * p) = (9 / 2) * (1 / p) := by ring
      have h4 : (1 / p) ^ (4 : ℕ) = (1 / p) ^ (3 : ℕ) * (1 / p) := by ring
      have h5 : (9 / 2) * (1 / p) ≤ (1 / p) ^ (3 : ℕ) * (1 / p) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
      linarith [h1, h3, h4, h5]
    have h := Real.log_le_log (one_div_pos.mpr hpm_pos) hle
    rwa [Real.log_pow, Nat.cast_ofNat] at h
  have hlog_2 : Real.log (2 / pHatMinus n α z) ≤ 5 * Real.log (1 / p) := by
    have hle : 2 / pHatMinus n α z ≤ (1 / p) ^ (5 : ℕ) := by
      have h1 : 2 / pHatMinus n α z ≤ 9 / p := by
        rw [div_le_div_iff₀ hpm_pos hp_pos]; linarith
      have h2 : (9 : ℝ) ≤ (1 / p) ^ (4 : ℕ) := by
        have hsq : (4 : ℝ) < (1 / p) ^ (2 : ℕ) := by nlinarith [hinv_gt2]
        have h4 : (1 / p) ^ (4 : ℕ) = ((1 / p) ^ (2 : ℕ)) ^ 2 := by ring
        nlinarith [hsq, h4]
      have h3 : 9 / p = 9 * (1 / p) := by ring
      have h4 : (1 / p) ^ (5 : ℕ) = (1 / p) ^ (4 : ℕ) * (1 / p) := by ring
      have h5 : 9 * (1 / p) ≤ (1 / p) ^ (4 : ℕ) * (1 / p) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
      linarith [h1, h3, h4, h5]
    have h := Real.log_le_log (div_pos two_pos hpm_pos) hle
    rwa [Real.log_pow, Nat.cast_ofNat] at h
  have hrSG_bound : rSG (pHatMinus n α z) ≤ 2 * rSG p := by
    rw [rSG_def]
    refine (min_le_left _ _).trans ?_
    rw [hrSG_eq]
    calc
      Real.sqrt (Real.log 4 * Real.log (1 / pHatMinus n α z))
        ≤ Real.sqrt (Real.log 4 * (4 * Real.log (1 / p))) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hlog_1 hlog4_pos.le)
      _ = Real.sqrt (4 * (Real.log 4 * Real.log (1 / p))) := by congr 1; ring
      _ = Real.sqrt 4 * Real.sqrt (Real.log 4 * Real.log (1 / p)) :=
          Real.sqrt_mul (by norm_num) _
      _ = 2 * Real.sqrt (Real.log 4 * Real.log (1 / p)) := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have hrad_bound : Real.sqrt (Real.log 4 * Real.log (2 / pHatMinus n α z) * L4 /
      (n * pHat z)) ≤ rSG p := by
    have hnpHat : 18 * L4 ≤ (n : ℝ) * pHat z := by
      have hnp : 27 * L6 ≤ (n : ℝ) * p := by rw [div_le_iff₀ hn_pos] at hp_lb; linarith
      have h1 : (n : ℝ) * (2 * p / 3) ≤ (n : ℝ) * pHat z :=
        mul_le_mul_of_nonneg_left hlo hn_pos.le
      have h2 : (n : ℝ) * (2 * p / 3) = (2 / 3) * ((n : ℝ) * p) := by ring
      linarith [hnp, h1, h2, hL4_le_L6]
    have hdiv : Real.log 4 * Real.log (2 / pHatMinus n α z) * L4 / (n * pHat z) ≤
        Real.log 4 * Real.log (1 / p) := by
      rw [div_le_iff₀ (mul_pos hn_pos hpHat_pos)]
      have h1 : Real.log 4 * Real.log (2 / pHatMinus n α z) * L4 ≤
          Real.log 4 * (5 * Real.log (1 / p)) * L4 := by gcongr
      have h2 : Real.log 4 * (5 * Real.log (1 / p)) * L4 =
          (Real.log 4 * Real.log (1 / p)) * (5 * L4) := by ring
      have h3 : 5 * L4 ≤ (n : ℝ) * pHat z := by linarith [hnpHat, hL4_pos]
      calc
        Real.log 4 * Real.log (2 / pHatMinus n α z) * L4
          ≤ (Real.log 4 * Real.log (1 / p)) * (5 * L4) := by linarith [h1, h2]
        _ ≤ (Real.log 4 * Real.log (1 / p)) * ((n : ℝ) * pHat z) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
    rw [hrSG_eq]
    exact Real.sqrt_le_sqrt hdiv
  have hrSG_nn : 0 ≤ rSG p := rSG_nonneg hp_pos hp1
  have hsq_nn : 0 ≤ 1 / Real.sqrt n := by positivity
  have hK_nn : 0 ≤ K := by linarith [hK40]
  have h1 : 12 * rSG p ≤ K * rSG p := mul_le_mul_of_nonneg_right (by linarith [hK40]) hrSG_nn
  have h2 : 0 ≤ K * (1 / Real.sqrt n) := mul_nonneg hK_nn hsq_nn
  linarith [hrSG_bound, hrad_bound, h1, h2]

/-- Length half of Proposition `prop:sub-gaussian-CI` (`main.tex:2045`). -/
theorem prop_sub_gaussian_CI_length :
    ∃ c > 0, ∀ {α : ℝ}, 0 < α → α ≤ 1 →
      ∃ C > 0, ∀ {n : ℕ}, 1 ≤ n →
        6 * Real.exp (-c * n) ≤ α →
        ∀ {ε₁ ε₂ : ℝ}, (ε₁, ε₂) ∈ epsFull →
        ε₁ + ε₂ ≤ 1 - 27 * Real.log (6 / α) / n →
        ∀ {θ σ σ_max : ℝ}, 0 < σ → σ ≤ σ_max →
        ∀ {P : Measure ℝ}, P ∈ pSg θ σ →
        ∀ {M : Measure RStar}, M ∈ realisableModel P ε₁ ε₂ →
          ENNReal.ofReal (1 - α / 2) ≤
            (Measure.pi fun _ : Fin n ↦ M)
              {z | (ciSG n σ_max α).length z ≤
                ENNReal.ofReal (C * σ_max *
                  (1 / Real.sqrt n +
                    min (Real.sqrt (Real.log (1 / (1 - (ε₁ + ε₂)))))
                      (((ε₁ + ε₂) / (1 - (ε₁ + ε₂))) *
                        Real.sqrt (Real.log (1 / (ε₁ + ε₂))))))} := by
  refine ⟨1 / 100, by norm_num, ?_⟩
  intro α hα0 hα1
  let L4 : ℝ := Real.log (4 / α)
  let L6 : ℝ := Real.log (6 / α)
  have hL6_pos : 0 < L6 := Real.log_pos (by rw [lt_div_iff₀ hα0]; linarith)
  let K₁ : ℝ := 2 * (5 * Real.sqrt (18 * L6) +
    4 * Real.sqrt (2 * Real.log 4 * Real.log 4 * L4))
  let K₂ : ℝ := 2 * (9 * (2 * Real.sqrt (4 * L6) + 2 * Real.sqrt (32 * L6 * Real.sqrt L6) +
    6 * L6 * Real.sqrt 2) + 4 * Real.sqrt (4 * Real.log 4 * Real.log 8 * L4))
  let K : ℝ := max (max K₁ K₂) 40
  refine ⟨4 * K, by positivity, ?_⟩
  intro n hn hα_exp ε₁ ε₂ hε hε_le θ σ σ_max hσ hσ_le P hP M hM
  have : IsProbabilityMeasure P := (mem_pSg_iff.mp hP).1
  have : IsProbabilityMeasure M := realisableModel.isProbabilityMeasure hM
  have hσmax_pos : 0 < σ_max := hσ.trans_le hσ_le
  let p : ℝ := M.real (RStar.ofReal '' Set.univ)
  have hn_pos : (0 : ℝ) < n := by positivity
  have hp_ge_eps : 1 - (ε₁ + ε₂) ≤ p := by linarith [p_ge_one_sub_eps hM]
  have hp_lb : 27 * L6 / n ≤ p := by linarith
  have hp1 : p ≤ 1 := measureReal_le_one
  have hLn_le : Real.log (6 / α) / n ≤ 1 / 100 := by
    have h1 : Real.log (6 / α) ≤ (1 / 100 : ℝ) * n := by
      have hdiv : 6 / α ≤ Real.exp ((1 / 100 : ℝ) * n) := by
        rw [div_le_iff₀ hα0]
        have hmul : 6 ≤ α * Real.exp ((1 / 100 : ℝ) * n) := by
          have := mul_le_mul_of_nonneg_right hα_exp (Real.exp_pos ((1 / 100 : ℝ) * n)).le
          rw [mul_assoc, ← Real.exp_add] at this
          simpa [show -(1 / 100 : ℝ) * n + (1 / 100) * n = 0 by ring] using this
        linarith
      have hlog := Real.log_le_log (by positivity) hdiv
      rwa [Real.log_exp] at hlog
    rw [div_le_iff₀ hn_pos]; linarith
  have hε0 : 0 ≤ ε₁ + ε₂ := by rw [mem_epsFull_iff] at hε; linarith [hε.1, hε.2.1]
  have hε1 : ε₁ + ε₂ < 1 := by
    have : (0 : ℝ) < 27 * L6 / n := by positivity
    linarith
  have hrate_mono :
      K * σ_max * (1 / Real.sqrt n + rSG p) ≤
        4 * K * σ_max *
          (1 / Real.sqrt n +
            min (Real.sqrt (Real.log (1 / (1 - (ε₁ + ε₂)))))
              (((ε₁ + ε₂) / (1 - (ε₁ + ε₂))) * Real.sqrt (Real.log (1 / (ε₁ + ε₂))))) := by
    have hr_le : rSG p ≤ rSG (1 - (ε₁ + ε₂)) := rSG_anti (sub_pos.mpr hε1) hp_ge_eps hp1
    have h4 := rSG_le_four_mul_rate hε0 hε1
    have h1 : 1 / Real.sqrt n + rSG p ≤
        4 * (1 / Real.sqrt n +
          min (Real.sqrt (Real.log (1 / (1 - (ε₁ + ε₂)))))
            (((ε₁ + ε₂) / (1 - (ε₁ + ε₂))) * Real.sqrt (Real.log (1 / (ε₁ + ε₂))))) := by
      have hsq_nn : 0 ≤ 1 / Real.sqrt n := by positivity
      linarith [hr_le, h4, hsq_nn]
    calc
      K * σ_max * (1 / Real.sqrt n + rSG p)
        ≤ K * σ_max * (4 * (1 / Real.sqrt n +
            min (Real.sqrt (Real.log (1 / (1 - (ε₁ + ε₂)))))
              (((ε₁ + ε₂) / (1 - (ε₁ + ε₂))) * Real.sqrt (Real.log (1 / (ε₁ + ε₂)))))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 4 * K * σ_max * (1 / Real.sqrt n +
            min (Real.sqrt (Real.log (1 / (1 - (ε₁ + ε₂)))))
              (((ε₁ + ε₂) / (1 - (ε₁ + ε₂))) * Real.sqrt (Real.log (1 / (ε₁ + ε₂))))) := by ring
  have hG : ENNReal.ofReal (1 - α / 2) ≤
      (Measure.pi fun _ : Fin n ↦ M)
        {z | (ciSG n σ_max α).length z ≤
          ENNReal.ofReal (K * σ_max * (1 / Real.sqrt n + rSG p))} := by
    by_cases hcase1 : 1 - 1 / (n : ℝ) < p
    · have hp_pos : 0 < p := by
        have h1n : (1 : ℝ) / n ≤ 1 := by rw [div_le_one hn_pos]; exact_mod_cast hn
        linarith
      refine sg_len_of_bad_event M (pHat_lt_one_sub_bernstein hn hα0 hα1 M hcase1)
        (fun z hnot ↦ sg_len_case1_pt hn hα0 hα1 hp_pos hp1 hLn_le
          ((le_max_left K₁ K₂).trans (le_max_left _ _))
          (by change ¬ pHat z < 1 - 3 * Real.log (2 / α) / n at hnot; push Not at hnot; exact hnot))
        hσmax_pos
    · push Not at hcase1
      by_cases hcase2 : (1 / 2 : ℝ) ≤ p
      · refine sg_len_of_bad_event M
          ((empirical_bernstein_pHat hn hα0 hα1 M).trans (by linarith))
          (fun z hnot ↦ sg_len_case2_pt hn hα0 hα1 hcase2 hcase1 hp1 hLn_le
            ((le_max_right K₁ K₂).trans (le_max_left _ _)) (le_max_right _ _) (not_lt.mp hnot))
          hσmax_pos
      · push Not at hcase2
        have hB4 : (Measure.pi fun _ : Fin n ↦ M).real
            {z | pHat z < 2 * p / 3 ∨ 4 * p / 3 < pHat z} ≤ α / 2 :=
          (pHat_mem_two_thirds_four_thirds hn (by norm_num : (0 : ℝ) < 6) hα0 (by linarith) M
            hp_lb).trans (by linarith)
        refine sg_len_of_bad_event M hB4 (fun z hnot ↦ ?_) hσmax_pos
        simp only [Set.mem_ofPred_eq, not_or, not_lt] at hnot
        exact sg_len_case3_pt hn hα0 hα1 (le_max_right _ _) hp_lb hcase2 hp1 hnot.1 hnot.2
  exact hG.trans (measure_mono fun _ hz ↦ hz.trans (ENNReal.ofReal_le_ofReal hrate_mono))

/-- Proposition `prop:sub-gaussian-CI` (`main.tex:2040`): coverage and finite-sample length of
`ciSG`. -/
theorem prop_sub_gaussian_CI :
    (∀ {n : ℕ}, 1 ≤ n → ∀ {θ σ σ_max α : ℝ}, 0 < σ → σ ≤ σ_max → 0 < α → α ≤ 1 →
      ∀ {ε₁ ε₂ : ℝ}, (ε₁, ε₂) ∈ epsFull →
      ∀ {P : Measure ℝ}, P ∈ pSg θ σ →
      ∀ {M : Measure RStar}, M ∈ realisableModel P ε₁ ε₂ →
        ENNReal.ofReal (1 - α) ≤
          (Measure.pi fun _ : Fin n ↦ M) {z | θ ∈ (ciSG n σ_max α).set z}) ∧
    (∃ c > 0, ∀ {α : ℝ}, 0 < α → α ≤ 1 →
      ∃ C > 0, ∀ {n : ℕ}, 1 ≤ n →
        6 * Real.exp (-c * n) ≤ α →
        ∀ {ε₁ ε₂ : ℝ}, (ε₁, ε₂) ∈ epsFull →
        ε₁ + ε₂ ≤ 1 - 27 * Real.log (6 / α) / n →
        ∀ {θ σ σ_max : ℝ}, 0 < σ → σ ≤ σ_max →
        ∀ {P : Measure ℝ}, P ∈ pSg θ σ →
        ∀ {M : Measure RStar}, M ∈ realisableModel P ε₁ ε₂ →
          ENNReal.ofReal (1 - α / 2) ≤
            (Measure.pi fun _ : Fin n ↦ M)
              {z | (ciSG n σ_max α).length z ≤
                ENNReal.ofReal (C * σ_max *
                  (1 / Real.sqrt n +
                    min (Real.sqrt (Real.log (1 / (1 - (ε₁ + ε₂)))))
                      (((ε₁ + ε₂) / (1 - (ε₁ + ε₂))) *
                        Real.sqrt (Real.log (1 / (ε₁ + ε₂))))))}) :=
  ⟨fun {_} hn {_ _ _ _} hσ hσ_le hα0 hα1 {_ _} hε {_} hP {_} hM ↦
      prop_sub_gaussian_CI_coverage hn hσ hσ_le hα0 hα1 hε hP hM,
    prop_sub_gaussian_CI_length⟩

end SubGaussianCI

end Papers.arxiv_2609_28336
