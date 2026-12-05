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
public import Papers.arxiv_2609_28336.NonparametricSubGaussian
public import Papers.arxiv_2609_28336.ObsCondCoupling
public import Papers.arxiv_2609_28336.PhatConcentration

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.Moments.Pi

/-!
# Finite-Variance Nonparametric Confidence Interval and Upper Bounds

This module formalizes the finite-variance nonparametric adaptive confidence interval and its
finite-sample and asymptotic guarantees from Section 3.1.2 and Appendix D.3 of Ma, Verchand, Gao,
and Samworth (`arXiv:2609.28336v1`), while publicly re-exporting `NonparametricBounded` and
`NonparametricSubGaussian` (covering all three nonparametric tail-condition CIs):

- `ciFV`: finite-variance adaptive confidence interval
  $\widehat{\mathrm{CI}}^{(\mathrm{FV})}_{n,\sigma_{\max},\alpha}$ (`eq:CI-FV`, `main.tex:673`).
- `prop_finite_variance_CI_coverage`, `ciFV_mem_ciClassNonparam`,
  `prop_finite_variance_CI_length`, `prop_finite_variance_CI`: Proposition
  `prop:finite-variance-CI` (`main.tex:2161`).
- `prop_finite_variance_CI_asymp`: sharp `2 * σ_max * √((ε₁ + ε₂) / (1 - (ε₁ + ε₂))) + δ`
  uniform convergence in probability (`main.tex:620, 2214`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2609_28336

section FiniteVarianceCI

private lemma measurable_rFV : Measurable rFV := by
  have heq : rFV = fun p : ℝ ↦ Real.sqrt ((1 - p) / p) := funext rFV_def
  rw [heq]
  exact ((measurable_const.sub measurable_id).div measurable_id).sqrt

/-- Finite-variance nonparametric confidence interval
$\widehat{\mathrm{CI}}^{(\mathrm{FV})}_{n,\sigma_{\max},\alpha}$ (`eq:CI-FV`, `main.tex:673`),
guarded by `(⊥, ⊤)` when `pHat z = 0 ∨ pHatMinus n α z = 0`. -/
def ciFV (n : ℕ) (σ_max α : ℝ) : ConfidenceInterval n where
  lower z :=
    if pHat z = 0 ∨ pHatMinus n α z = 0 then ⊥
    else ((xBar z - (σ_max * rFV (pHatMinus n α z) +
      σ_max * Real.sqrt (2 / (n * pHat z * pHatMinus n α z * α))) : ℝ) : EReal)
  upper z :=
    if pHat z = 0 ∨ pHatMinus n α z = 0 then ⊤
    else ((xBar z + (σ_max * rFV (pHatMinus n α z) +
      σ_max * Real.sqrt (2 / (n * pHat z * pHatMinus n α z * α))) : ℝ) : EReal)
  measurable_lower := by
    have hm0 : MeasurableSet {z : Fin n → RStar | pHat z = 0 ∨ pHatMinus n α z = 0} :=
      (measurable_pHat (measurableSet_singleton 0)).union
        ((measurable_pHatMinus α) (measurableSet_singleton 0))
    have hΔ : Measurable (fun z : Fin n → RStar ↦
        σ_max * rFV (pHatMinus n α z) +
          σ_max * Real.sqrt (2 / (n * pHat z * pHatMinus n α z * α))) :=
      (measurable_const.mul (measurable_rFV.comp (measurable_pHatMinus α))).add
        (measurable_const.mul ((measurable_const.div
          (((measurable_const.mul measurable_pHat).mul (measurable_pHatMinus α)).mul
            measurable_const)).sqrt))
    exact Measurable.ite hm0 measurable_const
      (continuous_coe_real_ereal.measurable.comp (measurable_xBar.sub hΔ))
  measurable_upper := by
    have hm0 : MeasurableSet {z : Fin n → RStar | pHat z = 0 ∨ pHatMinus n α z = 0} :=
      (measurable_pHat (measurableSet_singleton 0)).union
        ((measurable_pHatMinus α) (measurableSet_singleton 0))
    have hΔ : Measurable (fun z : Fin n → RStar ↦
        σ_max * rFV (pHatMinus n α z) +
          σ_max * Real.sqrt (2 / (n * pHat z * pHatMinus n α z * α))) :=
      (measurable_const.mul (measurable_rFV.comp (measurable_pHatMinus α))).add
        (measurable_const.mul ((measurable_const.div
          (((measurable_const.mul measurable_pHat).mul (measurable_pHatMinus α)).mul
            measurable_const)).sqrt))
    exact Measurable.ite hm0 measurable_const
      (continuous_coe_real_ereal.measurable.comp (measurable_xBar.add hΔ))

lemma ciFV_lower_def (n : ℕ) (σ_max α : ℝ) (z : Fin n → RStar) :
    (ciFV n σ_max α).lower z =
      if pHat z = 0 ∨ pHatMinus n α z = 0 then ⊥
      else ((xBar z - (σ_max * rFV (pHatMinus n α z) +
        σ_max * Real.sqrt (2 / (n * pHat z * pHatMinus n α z * α))) : ℝ) : EReal) := by
  rfl

lemma ciFV_upper_def (n : ℕ) (σ_max α : ℝ) (z : Fin n → RStar) :
    (ciFV n σ_max α).upper z =
      if pHat z = 0 ∨ pHatMinus n α z = 0 then ⊤
      else ((xBar z + (σ_max * rFV (pHatMinus n α z) +
        σ_max * Real.sqrt (2 / (n * pHat z * pHatMinus n α z * α))) : ℝ) : EReal) := by
  rfl

lemma ciFV_length_of_pos {n : ℕ} {σ_max α : ℝ} {z : Fin n → RStar}
    (hz : pHat z ≠ 0) (hm : pHatMinus n α z ≠ 0) :
    (ciFV n σ_max α).length z =
      ENNReal.ofReal (2 * σ_max * rFV (pHatMinus n α z) +
        2 * σ_max * Real.sqrt (2 / (n * pHat z * pHatMinus n α z * α))) := by
  have hnot : ¬ (pHat z = 0 ∨ pHatMinus n α z = 0) := not_or.mpr ⟨hz, hm⟩
  rw [ConfidenceInterval.length_def, ciFV_lower_def, ciFV_upper_def]
  simp only [hnot, ↓reduceIte, intervalLength_coe_coe]
  congr 1; ring

/-- Coverage half of Proposition `prop:finite-variance-CI` (`main.tex:2161`). -/
theorem prop_finite_variance_CI_coverage {n : ℕ} (hn : 1 ≤ n) {θ σ σ_max α : ℝ}
    (hσ0 : 0 ≤ σ) (hσ_le : σ ≤ σ_max) (hσmax : 0 < σ_max)
    (hα0 : 0 < α) (hα1 : α ≤ 1) {ε₁ ε₂ : ℝ} (_hε : (ε₁, ε₂) ∈ epsFull)
    {P : Measure ℝ} (hP : P ∈ pFv θ σ)
    {M : Measure RStar} (hM : M ∈ realisableModel P ε₁ ε₂) :
    ENNReal.ofReal (1 - α) ≤
      (Measure.pi fun _ : Fin n ↦ M) {z | θ ∈ (ciFV n σ_max α).set z} := by
  have : IsProbabilityMeasure P := (mem_pFv_iff.mp hP).1
  have : IsProbabilityMeasure M := realisableModel.isProbabilityMeasure hM
  let μ : Measure (Fin n → RStar) := Measure.pi fun _ : Fin n ↦ M
  let p : ℝ := M.real (RStar.ofReal '' Set.univ)
  rcases eq_or_lt_of_le (measureReal_nonneg (μ := M) (s := RStar.ofReal '' Set.univ)) with
    hp0 | hp_pos
  · have hnull : μ {z : Fin n → RStar | 0 < pHat z} = 0 := pi_prob_pHat_pos_eq_zero M hp0.symm
    have hsub : {z : Fin n → RStar | θ ∈ (ciFV n σ_max α).set z}ᶜ ⊆
        {z : Fin n → RStar | 0 < pHat z} := by
      intro z hz
      by_contra hnot
      change ¬ 0 < pHat z at hnot
      have hz0 : pHat z = 0 := le_antisymm (not_lt.mp hnot) (pHat_nonneg z)
      apply hz
      change θ ∈ (ciFV n σ_max α).set z
      rw [ConfidenceInterval.mem_set_iff, ciFV_lower_def, ciFV_upper_def]
      simp only [Or.inl hz0, ↓reduceIte]
      exact ⟨bot_le, le_top⟩
    have hc0 : μ.real {z : Fin n → RStar | θ ∈ (ciFV n σ_max α).set z}ᶜ = 0 := by
      rw [measureReal_def, measure_mono_null hsub hnull, ENNReal.toReal_zero]
    have h1 : μ.real {z : Fin n → RStar | θ ∈ (ciFV n σ_max α).set z} = 1 := by
      have hc := probReal_compl_eq_one_sub (μ := μ) ((ciFV n σ_max α).measurableSet_mem θ)
      linarith
    rw [← ofReal_measureReal, h1]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · have hM_mnar : M ∈ mnar P := realisableModel_subset_mnar P ε₁ ε₂ hM
    let ν₀ : Measure ℝ := obsCondMeasure M
    have : IsProbabilityMeasure ν₀ := isProbabilityMeasure_obsCondMeasure M hp_pos
    let μY : ℝ := ∫ y, y ∂ν₀
    have hbias := finite_variance_bias hσ0 hP hM_mnar hp_pos
    dsimp only at hbias
    rcases hbias with ⟨hmean_bias, hmemLp_nu, -, hvar_le⟩
    let B₁ : Set (Fin n → RStar) :=
      {z : Fin n → RStar |
        Real.sqrt (2 * pHat z * (1 - pHat z) * Real.log (6 / α) / n) +
          3 * Real.log (6 / α) / n < |pHat z - p|}
    let r : ℕ → ℝ := fun k ↦ σ_max * Real.sqrt (2 / (k * p * α))
    let B₂ : Set (Fin n → RStar) :=
      {z : Fin n → RStar | 0 < pHat z ∧ r (obsSet z).card < |xBar z - μY|}
    have hB1 : μ.real B₁ ≤ α / 3 := empirical_bernstein_pHat hn hα0 hα1 M
    have hB2 : μ.real B₂ ≤ α / 2 := by
      have hcond : ∀ (κ : Type) [Fintype κ] [Nonempty κ],
          (Measure.pi fun _ : κ ↦ ν₀)
              {y : κ → ℝ | r (Fintype.card κ) <
                |(∑ i : κ, y i) / (Fintype.card κ : ℝ) - μY|} ≤ ENNReal.ofReal (α / 2) := by
        intro κ _ _
        have hk_pos : (0 : ℝ) < Fintype.card κ := by positivity
        have hr_pos : 0 < r (Fintype.card κ) := by dsimp [r]; positivity
        have hmono : {y : κ → ℝ | r (Fintype.card κ) <
            |(∑ i : κ, y i) / (Fintype.card κ : ℝ) - μY|} ⊆
            {y : κ → ℝ | r (Fintype.card κ) ≤
              |(∑ i : κ, y i) / (Fintype.card κ : ℝ) - μY|} := fun _ hy ↦
          le_of_lt (by simpa using hy)
        have hcheb := TauCeti.meas_ge_le_variance_div_card_mul_sq_pi (ι := κ) (ν := ν₀)
          hmemLp_nu hr_pos
        have hcheb' : (Measure.pi fun _ : κ ↦ ν₀)
            {y : κ → ℝ | r (Fintype.card κ) ≤
              |(∑ i : κ, y i) / (Fintype.card κ : ℝ) - μY|} ≤
            ENNReal.ofReal (Var[id; ν₀] / ((Fintype.card κ : ℝ) * (r (Fintype.card κ)) ^ 2)) := by
          simpa [μY] using hcheb
        refine (measure_mono hmono).trans (hcheb'.trans (ENNReal.ofReal_le_ofReal ?_))
        have hr_sq : (r (Fintype.card κ)) ^ 2 =
            σ_max ^ 2 * (2 / ((Fintype.card κ : ℝ) * p * α)) := by
          dsimp [r]; rw [mul_pow, Real.sq_sqrt (by positivity)]
        have hden_pos : 0 < (Fintype.card κ : ℝ) * (r (Fintype.card κ)) ^ 2 := by positivity
        calc
          Var[id; ν₀] / ((Fintype.card κ : ℝ) * (r (Fintype.card κ)) ^ 2)
            ≤ (σ ^ 2 / p) / ((Fintype.card κ : ℝ) * (r (Fintype.card κ)) ^ 2) :=
              div_le_div_of_nonneg_right hvar_le hden_pos.le
          _ = (σ / σ_max) ^ 2 * (α / 2) := by
              rw [hr_sq]; field_simp [hk_pos.ne', hp_pos.ne', hα0.ne', hσmax.ne']
              rw [mul_div_cancel_right₀ _ hp_pos.ne']
          _ ≤ 1 * (α / 2) := by
              have hle1 : (σ / σ_max) ^ 2 ≤ 1 := by
                have h1 : σ / σ_max ≤ 1 := (div_le_one hσmax).mpr hσ_le
                have h0 : 0 ≤ σ / σ_max := div_nonneg hσ0 hσmax.le
                nlinarith
              exact mul_le_mul_of_nonneg_right hle1 (by positivity)
          _ = α / 2 := one_mul _
      have hpi := pi_prob_xBar_bad_le (n := n) M hp_pos r (α / 2) hcond
      rw [← ofReal_measureReal] at hpi
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hpi
    have hsub : {z : Fin n → RStar | θ ∈ (ciFV n σ_max α).set z}ᶜ ⊆ B₁ ∪ B₂ := by
      intro z hz
      by_contra hnot
      simp only [Set.mem_union, not_or] at hnot
      rcases hnot with ⟨h1, h2⟩
      apply hz
      change θ ∈ (ciFV n σ_max α).set z
      rw [ConfidenceInterval.mem_set_iff, ciFV_lower_def, ciFV_upper_def]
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
        have hrFV_le : rFV p ≤ rFV (pHatMinus n α z) := rFV_anti hmpos hp_minus_le
        have hrad_le : r (obsSet z).card ≤
            σ_max * Real.sqrt (2 / (n * pHat z * pHatMinus n α z * α)) := by
          dsimp [r]
          rw [obsSet_card_eq_n_mul_pHat hn z]
          have hden : (n : ℝ) * pHat z * pHatMinus n α z * α ≤ (n : ℝ) * pHat z * p * α :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hp_minus_le (by positivity)) hα0.le
          have hdiv : 2 / ((n : ℝ) * pHat z * p * α) ≤
              2 / ((n : ℝ) * pHat z * pHatMinus n α z * α) :=
            div_le_div_of_nonneg_left zero_le_two (by positivity) hden
          exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdiv) hσmax.le
        have hbias_le : |μY - θ| ≤ σ_max * rFV (pHatMinus n α z) :=
          hmean_bias.trans (mul_le_mul hσ_le hrFV_le (rFV_nonneg p) hσmax.le)
        have htri : |xBar z - θ| ≤ σ_max * rFV (pHatMinus n α z) +
            σ_max * Real.sqrt (2 / (n * pHat z * pHatMinus n α z * α)) := by
          have h1 : |xBar z - θ| ≤ |xBar z - μY| + |μY - θ| := by
            have := abs_add_le (xBar z - μY) (μY - θ)
            simpa [sub_add_sub_cancel] using this
          linarith
        rw [abs_sub_le_iff] at htri
        constructor <;> linarith [htri.1, htri.2]
    exact measure_ge_one_sub_of_bad_le μ ((ciFV n σ_max α).measurableSet_mem θ) hsub hB1 hB2
      (by linarith)

/-- Membership of `ciFV` in `ciClassNonparam n α (pFvAll σ_max) epsFull`. -/
lemma ciFV_mem_ciClassNonparam {n : ℕ} (hn : 1 ≤ n) {σ_max α : ℝ} (hσ : 0 < σ_max)
    (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ciFV n σ_max α ∈ ciClassNonparam n α (pFvAll σ_max) epsFull := by
  rw [mem_ciClassNonparam_iff]
  intro P hP _ ε₁ ε₂ hε M hM
  rw [mem_pFvAll_iff] at hP
  rcases hP with ⟨θ, hPθ⟩
  have hmean : (∫ x, x ∂P) = θ := (mem_pFv_iff.mp hPθ).2.2.1
  rw [hmean]
  exact prop_finite_variance_CI_coverage hn hσ.le le_rfl hσ hα0 hα1 hε hPθ hM

/-- Pure real-number algebraic bound for `prop_finite_variance_CI_length`. -/
lemma fv_len_algebra {n : ℕ} (hn : 1 ≤ n) {α p ph pm L6 L12 eps_sum : ℝ}
    (hα0 : 0 < α) (hL6_pos : 0 < L6) (hL12_ge1 : 1 ≤ L12)
    (hp_lb12 : 27 * L12 / n ≤ p) (hp_pos : 0 < p) (hp1 : p ≤ 1)
    (hp_ge_eps : 1 - eps_sum ≤ p) (h1e_pos : 0 < 1 - eps_sum)
    (hph1 : ph ≤ 1) (hlo : 2 * p / 3 ≤ ph)
    (hpm_ge : 2 * p / 9 ≤ pm) (hpm1 : pm ≤ 1)
    (hbern : |ph - p| < Real.sqrt (2 * p * (1 - p) * L6 / n) + 2 * L6 / (3 * n))
    (hpm_sub : ph - Real.sqrt (2 * ph * (1 - ph) * L6 / n) - 3 * L6 / n ≤ pm) :
    let A : ℝ := 3 * Real.sqrt (2 * L6)
    let B : ℝ := Real.sqrt (A + 6 * L6)
    let K₁ : ℝ := 2 * (3 + 3 * Real.sqrt A)
    let K₂ : ℝ := 2 * (3 * B + Real.sqrt (27 / (2 * α)))
    2 * rFV pm + 2 * Real.sqrt (2 / (n * ph * pm * α)) ≤
      (K₁ + 2 * K₂) * (1 / Real.sqrt n + Real.sqrt (eps_sum / (1 - eps_sum))) := by
  intro A B K₁ K₂
  have hn_pos : (0 : ℝ) < n := by positivity
  have hgap_bern : p - pm ≤ 3 * Real.sqrt (2 * (1 - p) * L6 / n) + 6 * L6 / n := by
    have habs_le : |ph - p| ≤ Real.sqrt (2 * (1 - p) * L6 / n) + 2 * L6 / (3 * n) := by
      have hsq : Real.sqrt (2 * p * (1 - p) * L6 / n) ≤ Real.sqrt (2 * (1 - p) * L6 / n) := by
        refine Real.sqrt_le_sqrt ?_
        have h1p0 : 0 ≤ 1 - p := sub_nonneg.mpr hp1
        have hmul_p : 2 * p * (1 - p) * L6 ≤ 2 * 1 * (1 - p) * L6 := by
          have h1 : 2 * p ≤ 2 * 1 := by linarith
          have h2 : 2 * p * (1 - p) ≤ 2 * 1 * (1 - p) := mul_le_mul_of_nonneg_right h1 h1p0
          exact mul_le_mul_of_nonneg_right h2 hL6_pos.le
        rw [mul_one] at hmul_p
        exact div_le_div_of_nonneg_right hmul_p hn_pos.le
      linarith [hbern]
    have h1ph : 1 - ph ≤ (1 - p) + |ph - p| := by linarith [neg_le_abs (ph - p)]
    have hsq_ph : Real.sqrt (2 * ph * (1 - ph) * L6 / n) ≤
        Real.sqrt (2 * (1 - p) * L6 / n) + |ph - p| + L6 / (2 * n) := by
      have h1 : 2 * ph * (1 - ph) * L6 / n ≤
          2 * (1 - p) * L6 / n + 2 * |ph - p| * L6 / n := by
        have h1m0 : 0 ≤ 1 - ph := sub_nonneg.mpr hph1
        calc
          2 * ph * (1 - ph) * L6 / n
            ≤ 2 * 1 * (1 - ph) * L6 / n := by
              have hle1 : 2 * ph * (1 - ph) * L6 ≤ 2 * 1 * (1 - ph) * L6 := by
                have ha : 2 * ph ≤ 2 * 1 := by linarith
                have hb : 2 * ph * (1 - ph) ≤ 2 * 1 * (1 - ph) :=
                  mul_le_mul_of_nonneg_right ha h1m0
                exact mul_le_mul_of_nonneg_right hb hL6_pos.le
              exact div_le_div_of_nonneg_right hle1 hn_pos.le
          _ ≤ 2 * ((1 - p) + |ph - p|) * L6 / n := by
              rw [mul_one]
              have hc : 2 * (1 - ph) * L6 ≤ 2 * ((1 - p) + |ph - p|) * L6 := by
                have ha : 2 * (1 - ph) ≤ 2 * ((1 - p) + |ph - p|) := by linarith
                exact mul_le_mul_of_nonneg_right ha hL6_pos.le
              exact div_le_div_of_nonneg_right hc hn_pos.le
          _ = 2 * (1 - p) * L6 / n + 2 * |ph - p| * L6 / n := by ring
      have h2 := (Real.sqrt_le_sqrt h1).trans
        (sqrt_add_le_sqrt_add_sqrt (by positivity) (by positivity))
      have hamgm : Real.sqrt (2 * |ph - p| * L6 / n) ≤ |ph - p| + L6 / (2 * n) := by
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        have : 0 ≤ (|ph - p| - L6 / (2 * n)) ^ 2 := sq_nonneg _
        nlinarith [show 2 * |ph - p| * L6 / n = 4 * |ph - p| * (L6 / (2 * n)) by ring]
      linarith [h2, hamgm]
    have hp_sub : p - ph ≤ |ph - p| := by rw [abs_sub_comm]; exact le_abs_self _
    have h2 : 2 * (2 * L6 / (3 * n)) + L6 / (2 * n) + 3 * L6 / n ≤ 6 * L6 / n := by
      have : 0 ≤ L6 / n := by positivity
      linarith [show 2 * (2 * L6 / (3 * n)) + L6 / (2 * n) + 3 * L6 / n = (29 / 6) * (L6 / n) by
        ring, show 6 * L6 / n = 6 * (L6 / n) by ring]
    linarith [hpm_sub, hp_sub, habs_le, hsq_ph, h2]
  have hrFV_bound : rFV pm ≤ (3 + 3 * Real.sqrt A) * rFV p + 3 * B / (p * Real.sqrt n) := by
    have hdiv1 : (1 - pm) / pm ≤ 9 * ((1 - p) / p + (p - pm) / p) := by
      have h1m0 : 0 ≤ 1 - pm := sub_nonneg.mpr hpm1
      calc
        (1 - pm) / pm
          ≤ (1 - pm) / (2 * p / 9) := div_le_div_of_nonneg_left h1m0 (by positivity) hpm_ge
        _ ≤ 9 * ((1 - pm) / p) := by
            rw [div_div_eq_mul_div, mul_div_assoc', div_le_div_iff₀ (by positivity) hp_pos]
            nlinarith
        _ = 9 * ((1 - p) / p + (p - pm) / p) := by ring
    have hsq1 : rFV pm ≤ 3 * Real.sqrt ((1 - p) / p) + 3 * Real.sqrt ((p - pm) / p) := by
      rw [rFV_def]
      calc
        Real.sqrt ((1 - pm) / pm)
          ≤ Real.sqrt (9 * ((1 - p) / p + (p - pm) / p)) := Real.sqrt_le_sqrt hdiv1
        _ = 3 * Real.sqrt ((1 - p) / p + (p - pm) / p) := by
            rw [Real.sqrt_mul (by norm_num),
              show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        _ ≤ 3 * (Real.sqrt ((1 - p) / p) + Real.sqrt ((p - pm) / p)) := by
            have h01 : 0 ≤ (1 - p) / p := div_nonneg (sub_nonneg.mpr hp1) hp_pos.le
            by_cases hpm_p : p - pm ≤ 0
            · have hdiv_le : (p - pm) / p ≤ 0 := div_nonpos_of_nonpos_of_nonneg hpm_p hp_pos.le
              have h2 : Real.sqrt ((1 - p) / p + (p - pm) / p) ≤ Real.sqrt ((1 - p) / p) :=
                Real.sqrt_le_sqrt (by linarith)
              linarith [Real.sqrt_nonneg ((p - pm) / p)]
            · push Not at hpm_p
              have h02 : 0 ≤ (p - pm) / p := div_nonneg hpm_p.le hp_pos.le
              exact mul_le_mul_of_nonneg_left (sqrt_add_le_sqrt_add_sqrt h01 h02) (by norm_num)
        _ = 3 * Real.sqrt ((1 - p) / p) + 3 * Real.sqrt ((p - pm) / p) := by ring
    have hgap_div : (p - pm) / p ≤ A * ((1 - p) / p) + (A + 6 * L6) / (n * p ^ 2) := by
      have h1 : (p - pm) / p ≤
          3 * Real.sqrt (2 * (1 - p) * L6 / n) / p + 6 * L6 / (n * p) := by
        have := div_le_div_of_nonneg_right hgap_bern hp_pos.le
        rwa [add_div, div_div] at this
      have h2 : 3 * Real.sqrt (2 * (1 - p) * L6 / n) / p =
          A * (Real.sqrt ((1 - p) / p) * (1 / Real.sqrt (n * p))) := by
        dsimp [A]
        have h1p0 : 0 ≤ 1 - p := sub_nonneg.mpr hp1
        have hmul1 : Real.sqrt (2 * (1 - p) * L6 / n) =
            Real.sqrt (2 * L6) * Real.sqrt ((1 - p) / n) := by
          rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
        have hmul2 : Real.sqrt ((1 - p) / p) * (1 / Real.sqrt (n * p)) =
            Real.sqrt ((1 - p) / n) / p := by
          rw [Real.sqrt_div h1p0, Real.sqrt_div h1p0, Real.sqrt_mul hn_pos.le]
          have hsp : Real.sqrt p ≠ 0 := (Real.sqrt_pos.mpr hp_pos).ne'
          have hsn : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
          have hsqp : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt hp_pos.le
          calc
            Real.sqrt (1 - p) / Real.sqrt p * (1 / (Real.sqrt n * Real.sqrt p))
              = Real.sqrt (1 - p) / (Real.sqrt n * (Real.sqrt p * Real.sqrt p)) := by ring
            _ = Real.sqrt (1 - p) / Real.sqrt n / p := by rw [hsqp]; ring
        rw [hmul1, hmul2]; ring
      have h3 : Real.sqrt ((1 - p) / p) * (1 / Real.sqrt (n * p)) ≤
          (1 - p) / p + 1 / (n * p) := by
        have h1p0 : 0 ≤ (1 - p) / p := div_nonneg (sub_nonneg.mpr hp1) hp_pos.le
        have hsq1' : Real.sqrt ((1 - p) / p) ^ 2 = (1 - p) / p := Real.sq_sqrt h1p0
        have hsq2' : (1 / Real.sqrt (n * p)) ^ 2 = 1 / (n * p) := by
          rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
        nlinarith [sq_nonneg (Real.sqrt ((1 - p) / p) - 1 / Real.sqrt (n * p))]
      have hnp_le : 1 / (n * p) ≤ 1 / (n * p ^ 2) := by
        have hp_sq : p ^ 2 ≤ p := by nlinarith [hp_pos, hp1]
        exact one_div_le_one_div_of_le (by positivity)
          (mul_le_mul_of_nonneg_left hp_sq hn_pos.le)
      have h6_le : 6 * L6 / (n * p) ≤ 6 * L6 / (n * p ^ 2) := by
        rw [div_eq_mul_one_div (6 * L6), div_eq_mul_one_div (6 * L6)]
        exact mul_le_mul_of_nonneg_left hnp_le (by positivity)
      have hA_le : A * (1 / (n * p)) ≤ A / (n * p ^ 2) := by
        rw [div_eq_mul_one_div A]
        exact mul_le_mul_of_nonneg_left hnp_le (by positivity)
      have hA_nn : 0 ≤ A := by positivity
      have hmul_A := mul_le_mul_of_nonneg_left h3 hA_nn
      have hadd : A / (n * p ^ 2) + 6 * L6 / (n * p ^ 2) = (A + 6 * L6) / (n * p ^ 2) := by ring
      linarith [h1, h2, hmul_A, hA_le, h6_le, hadd]
    have hsq_gap : Real.sqrt ((p - pm) / p) ≤ Real.sqrt A * rFV p + B / (p * Real.sqrt n) := by
      have h1p0 : 0 ≤ (1 - p) / p := div_nonneg (sub_nonneg.mpr hp1) hp_pos.le
      calc
        Real.sqrt ((p - pm) / p)
          ≤ Real.sqrt (A * ((1 - p) / p) + (A + 6 * L6) / (n * p ^ 2)) :=
            Real.sqrt_le_sqrt hgap_div
        _ ≤ Real.sqrt (A * ((1 - p) / p)) + Real.sqrt ((A + 6 * L6) / (n * p ^ 2)) :=
            sqrt_add_le_sqrt_add_sqrt (by positivity) (by positivity)
        _ = Real.sqrt A * rFV p + B / (p * Real.sqrt n) := by
            rw [Real.sqrt_mul (by positivity), ← rFV_def, Real.sqrt_div (by positivity),
              Real.sqrt_mul hn_pos.le, Real.sqrt_sq hp_pos.le]
            dsimp [B]; ring
    rw [← rFV_def p] at hsq1
    have hmul3 : 3 * Real.sqrt ((p - pm) / p) ≤
        3 * (Real.sqrt A * rFV p + B / (p * Real.sqrt n)) :=
      mul_le_mul_of_nonneg_left hsq_gap (by norm_num)
    have heq : 3 * rFV p + 3 * (Real.sqrt A * rFV p + B / (p * Real.sqrt n)) =
        (3 + 3 * Real.sqrt A) * rFV p + 3 * B / (p * Real.sqrt n) := by ring
    linarith [hsq1, hmul3, heq]
  have hrad_bound : Real.sqrt (2 / (n * ph * pm * α)) ≤
      Real.sqrt (27 / (2 * α)) / (p * Real.sqrt n) := by
    have hph_pos : 0 < ph := lt_of_lt_of_le (by positivity) hlo
    have hpm_pos : 0 < pm := lt_of_lt_of_le (by positivity) hpm_ge
    have hdiv : 2 / (n * ph * pm * α) ≤ (27 / (2 * α)) / (n * p ^ 2) := by
      have hden : n * (2 * p / 3) * (2 * p / 9) * α ≤ n * ph * pm * α := by
        have h1 : n * (2 * p / 3) ≤ n * ph := mul_le_mul_of_nonneg_left hlo hn_pos.le
        have h2 : n * (2 * p / 3) * (2 * p / 9) ≤ n * ph * pm :=
          mul_le_mul h1 hpm_ge (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right h2 hα0.le
      calc
        2 / (n * ph * pm * α)
          ≤ 2 / (n * (2 * p / 3) * (2 * p / 9) * α) :=
            div_le_div_of_nonneg_left zero_le_two (by positivity) hden
        _ = (27 / (2 * α)) / (n * p ^ 2) := by field_simp [hn_pos.ne', hp_pos.ne', hα0.ne']; ring
    calc
      Real.sqrt (2 / (n * ph * pm * α))
        ≤ Real.sqrt ((27 / (2 * α)) / (n * p ^ 2)) := Real.sqrt_le_sqrt hdiv
      _ = Real.sqrt (27 / (2 * α)) / (p * Real.sqrt n) := by
          rw [Real.sqrt_div (by positivity), Real.sqrt_mul hn_pos.le, Real.sqrt_sq hp_pos.le]
          ring
  have hpsqn_bound : 1 / (p * Real.sqrt n) ≤ 2 * (1 / Real.sqrt n + rFV p) := by
    rcases le_or_gt (1 / 2 : ℝ) p with hp_half | hp_half
    · have h1 : 1 / (p * Real.sqrt n) ≤ 2 / Real.sqrt n := by
        rw [div_le_div_iff₀ (by positivity) (Real.sqrt_pos.mpr hn_pos)]
        nlinarith [hp_half, Real.sqrt_nonneg n]
      have h2 : 0 ≤ rFV p := rFV_nonneg p
      linarith [show 2 / Real.sqrt n = 2 * (1 / Real.sqrt n) by ring]
    · have hnp_ge1 : (1 : ℝ) ≤ (n : ℝ) * p := by
        have hnp : 27 * L12 ≤ (n : ℝ) * p := by rw [div_le_iff₀ hn_pos] at hp_lb12; linarith
        linarith
      have hpsqn_ge : Real.sqrt p ≤ p * Real.sqrt n := by
        have hsq : p ≤ (p * Real.sqrt n) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hn_pos.le]; nlinarith
        calc
          Real.sqrt p ≤ Real.sqrt ((p * Real.sqrt n) ^ 2) := Real.sqrt_le_sqrt hsq
          _ = p * Real.sqrt n := Real.sqrt_sq (by positivity)
      have h1 : 1 / (p * Real.sqrt n) ≤ 1 / Real.sqrt p :=
        one_div_le_one_div_of_le (Real.sqrt_pos.mpr hp_pos) hpsqn_ge
      have h2 : 1 / Real.sqrt p ≤ 2 * rFV p := by
        rw [rFV_def]
        have hdiv : 1 / p ≤ 4 * ((1 - p) / p) := by
          rw [mul_div_assoc']; exact div_le_div_of_nonneg_right (by linarith) hp_pos.le
        calc
          1 / Real.sqrt p = Real.sqrt (1 / p) := by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
          _ ≤ Real.sqrt (4 * ((1 - p) / p)) := Real.sqrt_le_sqrt hdiv
          _ = 2 * Real.sqrt ((1 - p) / p) := by
              rw [Real.sqrt_mul (by norm_num),
                show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
      have hsq_nn : 0 ≤ 1 / Real.sqrt n := by positivity
      linarith
  have hrFV_eps : rFV p ≤ Real.sqrt (eps_sum / (1 - eps_sum)) := by
    have h := rFV_anti h1e_pos hp_ge_eps
    rw [rFV_def (1 - eps_sum)] at h
    have heq : 1 - (1 - eps_sum) = eps_sum := by ring
    rwa [heq] at h
  have h1 : 2 * rFV pm + 2 * Real.sqrt (2 / (n * ph * pm * α)) ≤
      K₁ * rFV p + K₂ * (1 / (p * Real.sqrt n)) := by
    have hr1 : 2 * rFV pm ≤ 2 * ((3 + 3 * Real.sqrt A) * rFV p + 3 * B / (p * Real.sqrt n)) :=
      mul_le_mul_of_nonneg_left hrFV_bound zero_le_two
    have hr2 : 2 * Real.sqrt (2 / (n * ph * pm * α)) ≤
        2 * (Real.sqrt (27 / (2 * α)) / (p * Real.sqrt n)) :=
      mul_le_mul_of_nonneg_left hrad_bound zero_le_two
    have hr3 : 2 * ((3 + 3 * Real.sqrt A) * rFV p + 3 * B / (p * Real.sqrt n)) +
        2 * (Real.sqrt (27 / (2 * α)) / (p * Real.sqrt n)) =
        K₁ * rFV p + K₂ * (1 / (p * Real.sqrt n)) := by
      dsimp only [K₁, K₂]; ring
    linarith [hr1, hr2, hr3]
  have hK1_le : K₁ * rFV p ≤ K₁ * (1 / Real.sqrt n + Real.sqrt (eps_sum / (1 - eps_sum))) :=
    mul_le_mul_of_nonneg_left (by linarith [hrFV_eps, show (0 : ℝ) ≤ 1 / Real.sqrt n by positivity])
      (by positivity)
  have hK2_le : K₂ * (1 / (p * Real.sqrt n)) ≤
      2 * K₂ * (1 / Real.sqrt n + Real.sqrt (eps_sum / (1 - eps_sum))) := by
    have hK2_nn : 0 ≤ K₂ := by positivity
    have h2 : K₂ * (1 / (p * Real.sqrt n)) ≤ 2 * K₂ * (1 / Real.sqrt n + rFV p) := by
      have hmul := mul_le_mul_of_nonneg_left hpsqn_bound hK2_nn
      linarith [show K₂ * (2 * (1 / Real.sqrt n + rFV p)) =
        2 * K₂ * (1 / Real.sqrt n + rFV p) by ring]
    have h3 : 2 * K₂ * (1 / Real.sqrt n + rFV p) ≤
        2 * K₂ * (1 / Real.sqrt n + Real.sqrt (eps_sum / (1 - eps_sum))) :=
      mul_le_mul_of_nonneg_left (by linarith [hrFV_eps]) (by positivity)
    exact h2.trans h3
  have hsum_eq : K₁ * (1 / Real.sqrt n + Real.sqrt (eps_sum / (1 - eps_sum))) +
      2 * K₂ * (1 / Real.sqrt n + Real.sqrt (eps_sum / (1 - eps_sum))) =
      (K₁ + 2 * K₂) * (1 / Real.sqrt n + Real.sqrt (eps_sum / (1 - eps_sum))) := by ring
  linarith [h1, hK1_le, hK2_le, hsum_eq]

/-- Length half of Proposition `prop:finite-variance-CI` (`main.tex:2166`, holding with probability
at least `1 - α / 2 ≥ 1 - α`). -/
theorem prop_finite_variance_CI_length {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∃ C > 0, ∀ {n : ℕ}, 1 ≤ n →
      ∀ {ε₁ ε₂ : ℝ}, (ε₁, ε₂) ∈ epsFull →
      ε₁ + ε₂ ≤ 1 - 27 * Real.log (12 / α) / n →
      ∀ {θ σ σ_max : ℝ}, 0 ≤ σ → σ ≤ σ_max → 0 < σ_max →
      ∀ {P : Measure ℝ}, P ∈ pFv θ σ →
      ∀ {M : Measure RStar}, M ∈ realisableModel P ε₁ ε₂ →
        ENNReal.ofReal (1 - α / 2) ≤
          (Measure.pi fun _ : Fin n ↦ M)
            {z | (ciFV n σ_max α).length z ≤
              ENNReal.ofReal (C * σ_max *
                (1 / Real.sqrt n + Real.sqrt ((ε₁ + ε₂) / (1 - (ε₁ + ε₂)))))} := by
  let L6 : ℝ := Real.log (6 / α)
  let L12 : ℝ := Real.log (12 / α)
  have hL6_pos : 0 < L6 := Real.log_pos (by rw [lt_div_iff₀ hα0]; linarith)
  have hL12_pos : 0 < L12 := Real.log_pos (by rw [lt_div_iff₀ hα0]; linarith)
  have hL6_le_L12 : L6 ≤ L12 := Real.log_le_log (by positivity) (by gcongr; norm_num)
  have hL12_ge1 : (1 : ℝ) ≤ L12 := by
    have h12 : Real.exp 1 < 12 / α := by
      have h1 : Real.exp 1 < 12 := Real.exp_one_lt_d9.trans (by norm_num)
      have h2 : (12 : ℝ) ≤ 12 / α := by rw [le_div_iff₀ hα0]; linarith
      linarith
    have h := Real.log_lt_log (Real.exp_pos 1) h12
    rw [Real.log_exp] at h
    exact h.le
  let A : ℝ := 3 * Real.sqrt (2 * L6)
  let B : ℝ := Real.sqrt (A + 6 * L6)
  let K₁ : ℝ := 2 * (3 + 3 * Real.sqrt A)
  let K₂ : ℝ := 2 * (3 * B + Real.sqrt (27 / (2 * α)))
  refine ⟨K₁ + 2 * K₂, by positivity, ?_⟩
  intro n hn ε₁ ε₂ _hε hε_le θ σ σ_max _hσ0 _hσ_le hσmax P hP M hM
  have : IsProbabilityMeasure P := (mem_pFv_iff.mp hP).1
  have : IsProbabilityMeasure M := realisableModel.isProbabilityMeasure hM
  let μ : Measure (Fin n → RStar) := Measure.pi fun _ : Fin n ↦ M
  let p : ℝ := M.real (RStar.ofReal '' Set.univ)
  have hn_pos : (0 : ℝ) < n := by positivity
  have hp_ge_eps : 1 - (ε₁ + ε₂) ≤ p := by linarith [p_ge_one_sub_eps hM]
  have hp_lb12 : 27 * L12 / n ≤ p := by linarith
  have hp_lb6 : 27 * L6 / n ≤ p :=
    (div_le_div_of_nonneg_right (by linarith) hn_pos.le).trans hp_lb12
  have hp_pos : 0 < p := lt_of_lt_of_le (by positivity) hp_lb12
  have hp1 : p ≤ 1 := measureReal_le_one
  have h1e_pos : 0 < 1 - (ε₁ + ε₂) := by
    have : (0 : ℝ) < 27 * L12 / n := by positivity
    linarith
  let B₃ : Set (Fin n → RStar) :=
    {z | Real.sqrt (2 * p * (1 - p) * L6 / n) + 2 * L6 / (3 * n) ≤ |pHat z - p|}
  let B₄ : Set (Fin n → RStar) := {z | pHat z < 2 * p / 3 ∨ 4 * p / 3 < pHat z}
  have hB₃ : μ.real B₃ ≤ α / 3 := by
    refine (bernstein_pHat_abs_ge_coarse hn M hL6_pos.le).trans_eq ?_
    dsimp [L6]; rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]; ring
  have hB₄ : μ.real B₄ ≤ α / 6 := by
    refine (pHat_mem_two_thirds_four_thirds hn (by norm_num : (0 : ℝ) < 12) hα0 (by linarith) M
      hp_lb12).trans_eq ?_
    ring
  let G : Set (Fin n → RStar) :=
    {z | (ciFV n σ_max α).length z ≤
      ENNReal.ofReal ((K₁ + 2 * K₂) * σ_max *
        (1 / Real.sqrt n + Real.sqrt ((ε₁ + ε₂) / (1 - (ε₁ + ε₂)))))}
  have hmG : MeasurableSet G := (ciFV n σ_max α).measurable_length measurableSet_Iic
  have hsub : Gᶜ ⊆ B₃ ∪ B₄ := by
    intro z hz
    by_contra hnot
    simp only [Set.mem_union, not_or] at hnot
    rcases hnot with ⟨h3, h4⟩
    change ¬ Real.sqrt (2 * p * (1 - p) * L6 / n) + 2 * L6 / (3 * n) ≤ |pHat z - p| at h3
    simp only [B₄, Set.mem_ofPred_eq, not_or, not_lt] at h4
    push Not at h3
    rcases h4 with ⟨hlo, hhi⟩
    have hpHat_pos : 0 < pHat z := lt_of_lt_of_le (by positivity) hlo
    have hpm_ge : 2 * p / 9 ≤ pHatMinus n α z :=
      pHatMinus_ge_two_ninths_of_window hn hα0 hα1 hp_lb6 hlo hhi
    have hpm_pos : 0 < pHatMinus n α z := lt_of_lt_of_le (by positivity) hpm_ge
    apply hz
    change (ciFV n σ_max α).length z ≤ _
    rw [ciFV_length_of_pos hpHat_pos.ne' hpm_pos.ne']
    refine ENNReal.ofReal_le_ofReal ?_
    have halg := fv_len_algebra hn hα0 hL6_pos hL12_ge1 hp_lb12 hp_pos hp1 hp_ge_eps h1e_pos
      (pHat_le_one z) hlo hpm_ge (pHatMinus_le_one hα0 (by linarith) z) h3
      (pHatMinus_ge_sub α z)
    dsimp only at halg
    have hstep := mul_le_mul_of_nonneg_left halg hσmax.le
    linarith [hstep]
  exact measure_ge_one_sub_of_bad_le μ hmG hsub hB₃ hB₄ (by linarith)

/-- Proposition `prop:finite-variance-CI` (`main.tex:2161`): coverage and finite-sample length of
`ciFV`. -/
theorem prop_finite_variance_CI {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    (∀ {n : ℕ}, 1 ≤ n → ∀ {θ σ σ_max : ℝ}, 0 ≤ σ → σ ≤ σ_max → 0 < σ_max →
      ∀ {ε₁ ε₂ : ℝ}, (ε₁, ε₂) ∈ epsFull →
      ∀ {P : Measure ℝ}, P ∈ pFv θ σ →
      ∀ {M : Measure RStar}, M ∈ realisableModel P ε₁ ε₂ →
        ENNReal.ofReal (1 - α) ≤
          (Measure.pi fun _ : Fin n ↦ M) {z | θ ∈ (ciFV n σ_max α).set z}) ∧
    (∃ C > 0, ∀ {n : ℕ}, 1 ≤ n →
      ∀ {ε₁ ε₂ : ℝ}, (ε₁, ε₂) ∈ epsFull →
      ε₁ + ε₂ ≤ 1 - 27 * Real.log (12 / α) / n →
      ∀ {θ σ σ_max : ℝ}, 0 ≤ σ → σ ≤ σ_max → 0 < σ_max →
      ∀ {P : Measure ℝ}, P ∈ pFv θ σ →
      ∀ {M : Measure RStar}, M ∈ realisableModel P ε₁ ε₂ →
        ENNReal.ofReal (1 - α / 2) ≤
          (Measure.pi fun _ : Fin n ↦ M)
            {z | (ciFV n σ_max α).length z ≤
              ENNReal.ofReal (C * σ_max *
                (1 / Real.sqrt n + Real.sqrt ((ε₁ + ε₂) / (1 - (ε₁ + ε₂)))))}) :=
  ⟨fun {_} hn {_ _ _} hσ0 hσ_le hσmax {_ _} hε {_} hP {_} hM ↦
      prop_finite_variance_CI_coverage hn hσ0 hσ_le hσmax hα0 hα1 hε hP hM,
    prop_finite_variance_CI_length hα0 hα1⟩

/-- Sharp `2 * σ_max * √(ε₊ / (1 - ε₊)) + δ` uniform convergence in probability for `ciFV`
(`main.tex:620, 2214`). -/
theorem prop_finite_variance_CI_asymp {σ_max α ε₁ ε₂ δ : ℝ} (hσ : 0 < σ_max)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (_hε1 : 0 ≤ ε₁) (_hε2 : 0 ≤ ε₂) (hε12 : ε₁ + ε₂ < 1)
    (hδ : 0 < δ) :
    Tendsto
      (fun n : ℕ ↦
        ⨆ P ∈ pFvAll σ_max, ⨆ M ∈ realisableModel P ε₁ ε₂,
          (Measure.pi fun _ : Fin n ↦ M).real
            {z | ENNReal.ofReal
              (2 * σ_max * Real.sqrt ((ε₁ + ε₂) / (1 - (ε₁ + ε₂))) + δ) <
                (ciFV n σ_max α).length z})
      atTop (𝓝 0) := by
  let q : ℝ := 1 - (ε₁ + ε₂)
  have hq : 0 < q := sub_pos.mpr hε12
  let η : ℝ := (δ * q / (4 * σ_max)) ^ 2 / 2
  have hη_pos : 0 < η := by positivity
  let t : ℝ := min (q / 4) (η / 2)
  have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
  let L6 : ℝ := Real.log (6 / α)
  have hL6 : 0 ≤ L6 := Real.log_nonneg (by rw [le_div_iff₀ hα0]; linarith)
  let K₁ : ℝ := Real.sqrt (L6 / 2) + 3 * L6
  let K₂ : ℝ := 2 * σ_max * Real.sqrt (8 / (q ^ 2 * α))
  let M_const : ℝ := max (K₁ / t) (2 * K₂ / δ)
  have hM_nn : 0 ≤ M_const := le_trans (by positivity) (le_max_left _ _)
  have hN_exists : ∃ N : ℕ, 1 ≤ N ∧
      ∀ n : ℕ, N ≤ n → K₁ / Real.sqrt n ≤ t ∧ K₂ / Real.sqrt n ≤ δ / 2 := by
    obtain ⟨N, hN⟩ := exists_nat_gt (M_const ^ 2)
    refine ⟨max N 1, le_max_right _ _, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < n := by
      have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
      exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hn1
    have hgt : M_const ^ 2 < n := hN.trans_le (by exact_mod_cast (le_max_left N 1).trans hn)
    have hsq : M_const ≤ Real.sqrt n := by
      calc
        M_const = Real.sqrt (M_const ^ 2) := (Real.sqrt_sq hM_nn).symm
        _ ≤ Real.sqrt n := Real.sqrt_le_sqrt hgt.le
    have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
    constructor
    · have h1 : K₁ / t ≤ Real.sqrt n := (le_max_left _ _).trans hsq
      rw [div_le_iff₀ hsn_pos]; rw [div_le_iff₀ ht_pos] at h1; linarith
    · have h2 : 2 * K₂ / δ ≤ Real.sqrt n := (le_max_right _ _).trans hsq
      rw [div_le_iff₀ hsn_pos]; rw [div_le_iff₀ hδ] at h2; linarith
  rcases hN_exists with ⟨N, hN1, hN_bound⟩
  refine squeeze_zero' (Eventually.of_forall fun n ↦ ?_) ?_ (tendsto_two_mul_exp_neg_mul_nat ht_pos)
  · exact Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦
      Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦ measureReal_nonneg
  · filter_upwards [eventually_ge_atTop N] with n hn
    have hn1 : 1 ≤ n := hN1.trans hn
    have hn_pos : (0 : ℝ) < n := by positivity
    rcases hN_bound n hn with ⟨hK1_le, hK2_le⟩
    refine Real.iSup_le (fun P ↦ Real.iSup_le (fun hP ↦
      Real.iSup_le (fun M ↦ Real.iSup_le (fun hM ↦ ?_) (by positivity))
        (by positivity)) (by positivity)) (by positivity)
    rw [mem_pFvAll_iff] at hP
    rcases hP with ⟨θ, hPθ⟩
    have : IsProbabilityMeasure P := (mem_pFv_iff.mp hPθ).1
    have : IsProbabilityMeasure M := realisableModel.isProbabilityMeasure hM
    let p : ℝ := M.real (RStar.ofReal '' Set.univ)
    have hp_ge_q : q ≤ p := by
      have h1 := p_ge_one_sub_eps hM
      dsimp only [q, p]; linarith
    have hp_pos : 0 < p := lt_of_lt_of_le hq hp_ge_q
    have hp1 : p ≤ 1 := measureReal_le_one
    have hsub : {z : Fin n → RStar |
        ENNReal.ofReal (2 * σ_max * Real.sqrt ((ε₁ + ε₂) / q) + δ) < (ciFV n σ_max α).length z} ⊆
        {z | t ≤ |pHat z - p|} := by
      intro z hz
      change ENNReal.ofReal (2 * σ_max * Real.sqrt ((ε₁ + ε₂) / q) + δ) <
        (ciFV n σ_max α).length z at hz
      by_contra hlt
      change ¬ t ≤ |pHat z - p| at hlt; push Not at hlt
      have hdiff : p - pHat z ≤ t := (abs_sub_le_iff.mp hlt.le).2
      have h1_n : (1 : ℝ) / n ≤ 1 / Real.sqrt n := by
        have hsq : Real.sqrt n ≤ n := by
          calc
            Real.sqrt n ≤ Real.sqrt ((n : ℝ) ^ 2) :=
              Real.sqrt_le_sqrt (by nlinarith [show (1 : ℝ) ≤ n by exact_mod_cast hn1])
            _ = n := Real.sqrt_sq hn_pos.le
        exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr hn_pos) hsq
      have hbern_le : Real.sqrt (2 * pHat z * (1 - pHat z) * L6 / n) + 3 * L6 / n ≤ t := by
        have hsq6 : Real.sqrt (2 * pHat z * (1 - pHat z) * L6 / n) ≤
            Real.sqrt (L6 / 2) / Real.sqrt n := by
          have hq4 : 2 * pHat z * (1 - pHat z) * L6 / n ≤ (L6 / 2) / n := by
            have hq_le := pHat_mul_one_sub_le_quarter z
            have hmul : 2 * (pHat z * (1 - pHat z)) * L6 ≤ 2 * (1 / 4) * L6 :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hq_le zero_le_two) hL6
            have h2 : 2 * (pHat z * (1 - pHat z)) * L6 = 2 * pHat z * (1 - pHat z) * L6 := by ring
            have hhalf : 2 * (1 / 4 : ℝ) * L6 = L6 / 2 := by ring
            exact div_le_div_of_nonneg_right (by linarith [hmul, h2, hhalf]) hn_pos.le
          calc
            Real.sqrt (2 * pHat z * (1 - pHat z) * L6 / n)
              ≤ Real.sqrt ((L6 / 2) / n) := Real.sqrt_le_sqrt hq4
            _ = Real.sqrt (L6 / 2) / Real.sqrt n := Real.sqrt_div (by positivity) n
        have h3L6 : 3 * L6 / n ≤ 3 * L6 / Real.sqrt n := by
          rw [div_eq_mul_one_div (3 * L6), div_eq_mul_one_div (3 * L6)]
          exact mul_le_mul_of_nonneg_left h1_n (by positivity)
        have hK1_eq : K₁ / Real.sqrt n =
            Real.sqrt (L6 / 2) / Real.sqrt n + 3 * L6 / Real.sqrt n := by dsimp [K₁]; ring
        linarith
      have hgap : p - pHatMinus n α z ≤ 2 * t := by linarith [pHatMinus_ge_sub α z]
      have ht_q4 : t ≤ q / 4 := min_le_left _ _
      have ht_η2 : t ≤ η / 2 := min_le_right _ _
      have hpm_ge : q / 2 ≤ pHatMinus n α z := by linarith
      have hpm_pos : 0 < pHatMinus n α z := lt_of_lt_of_le (by positivity) hpm_ge
      have hpHat_ge : q / 2 ≤ pHat z := hpm_ge.trans (pHatMinus_le_pHat hα0 (by linarith) z)
      have hpHat_pos : 0 < pHat z := lt_of_lt_of_le (by positivity) hpHat_ge
      rw [ciFV_length_of_pos hpHat_pos.ne' hpm_pos.ne'] at hz
      have hrFV_le : rFV (pHatMinus n α z) ≤
          Real.sqrt ((ε₁ + ε₂) / q) + Real.sqrt (2 * η) / q := by
        have hbase : rFV p ≤ Real.sqrt ((ε₁ + ε₂) / q) := by
          have h := rFV_anti hq hp_ge_q
          rw [rFV_def q] at h
          have heq : 1 - q = ε₁ + ε₂ := by dsimp only [q]; ring
          rwa [heq] at h
        by_cases hpm_le_p : pHatMinus n α z ≤ p
        · have hdiff_div : (1 - pHatMinus n α z) / pHatMinus n α z - (1 - p) / p ≤
              2 * η / q ^ 2 := by
            have heq : (1 - pHatMinus n α z) / pHatMinus n α z - (1 - p) / p =
                (p - pHatMinus n α z) / (p * pHatMinus n α z) := by
              field_simp [hpm_pos.ne', hp_pos.ne']; ring
            rw [heq]
            have hnum : p - pHatMinus n α z ≤ η := by linarith
            have hden : q * (q / 2) ≤ p * pHatMinus n α z :=
              mul_le_mul hp_ge_q hpm_ge (by positivity) hp_pos.le
            calc
              (p - pHatMinus n α z) / (p * pHatMinus n α z)
                ≤ η / (q * (q / 2)) := div_le_div₀ hη_pos.le hnum (by positivity) hden
              _ = 2 * η / q ^ 2 := by field_simp [hq.ne']
          have hle_div : (1 - p) / p ≤ (1 - pHatMinus n α z) / pHatMinus n α z := by
            rw [div_le_div_iff₀ hp_pos hpm_pos]; nlinarith
          have hsub_sq := sqrt_sub_le_sqrt_sub
            (div_nonneg (sub_nonneg.mpr hp1) hp_pos.le) hle_div
          have hsq_η : Real.sqrt ((1 - pHatMinus n α z) / pHatMinus n α z - (1 - p) / p) ≤
              Real.sqrt (2 * η) / q := by
            calc
              Real.sqrt ((1 - pHatMinus n α z) / pHatMinus n α z - (1 - p) / p)
                ≤ Real.sqrt (2 * η / q ^ 2) := Real.sqrt_le_sqrt hdiff_div
              _ = Real.sqrt (2 * η) / q := by
                  rw [Real.sqrt_div (by positivity), Real.sqrt_sq hq.le]
          rw [rFV_def] at hbase ⊢
          linarith
        · push Not at hpm_le_p
          have hanti : rFV (pHatMinus n α z) ≤ rFV p := rFV_anti hp_pos hpm_le_p.le
          have hnn : 0 ≤ Real.sqrt (2 * η) / q := by positivity
          linarith [hanti, hbase, hnn]
      have hη_term : 2 * σ_max * (Real.sqrt (2 * η) / q) = δ / 2 := by
        have h2η : 2 * η = (δ * q / (4 * σ_max)) ^ 2 := by dsimp [η]; ring
        rw [h2η, Real.sqrt_sq (by positivity)]
        field_simp [hq.ne', hσ.ne']
        ring
      have hrad_le : 2 * σ_max * Real.sqrt (2 / (n * pHat z * pHatMinus n α z * α)) ≤
          K₂ / Real.sqrt n := by
        have hdiv : 2 / (n * pHat z * pHatMinus n α z * α) ≤ (8 / (q ^ 2 * α)) / n := by
          have hden : n * (q / 2) * (q / 2) * α ≤ n * pHat z * pHatMinus n α z * α := by
            have h1 : n * (q / 2) ≤ n * pHat z := mul_le_mul_of_nonneg_left hpHat_ge hn_pos.le
            have h2 : n * (q / 2) * (q / 2) ≤ n * pHat z * pHatMinus n α z :=
              mul_le_mul h1 hpm_ge (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_right h2 hα0.le
          calc
            2 / (n * pHat z * pHatMinus n α z * α)
              ≤ 2 / (n * (q / 2) * (q / 2) * α) :=
                div_le_div_of_nonneg_left zero_le_two (by positivity) hden
            _ = (8 / (q ^ 2 * α)) / n := by field_simp [hn_pos.ne', hq.ne', hα0.ne']; ring
        calc
          2 * σ_max * Real.sqrt (2 / (n * pHat z * pHatMinus n α z * α))
            ≤ 2 * σ_max * Real.sqrt ((8 / (q ^ 2 * α)) / n) := by gcongr
          _ = K₂ / Real.sqrt n := by
              rw [Real.sqrt_div (by positivity)]; dsimp [K₂]; ring
      have hlen_le : 2 * σ_max * rFV (pHatMinus n α z) +
          2 * σ_max * Real.sqrt (2 / (n * pHat z * pHatMinus n α z * α)) ≤
          2 * σ_max * Real.sqrt ((ε₁ + ε₂) / q) + δ := by
        have h1 := mul_le_mul_of_nonneg_left hrFV_le (show (0 : ℝ) ≤ 2 * σ_max by positivity)
        linarith
      exact not_lt_of_ge (ENNReal.ofReal_le_ofReal hlen_le) hz
    exact (measureReal_mono hsub).trans (hoeffding_pHat_abs_ge hn1 M ht_pos.le)

end FiniteVarianceCI

end Papers.arxiv_2609_28336
