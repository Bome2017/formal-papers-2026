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

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Moments.Covariance
public import Papers.arxiv_2609_28336.Causal
public import Papers.arxiv_2609_28336.CausalModel
public import Papers.arxiv_2609_28336.ErrataCounterexamples
public import Papers.arxiv_2609_28336.GaussianMinimaxRates
public import Papers.arxiv_2609_28336.NonparametricBounded
public import Papers.arxiv_2609_28336.NonparametricTailLower
public import Papers.arxiv_2609_28336.NonparametricTailUpper

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2609_28336.Auxiliary
import Papers.arxiv_2609_28336.Basic
import Papers.arxiv_2609_28336.ConfidenceIntervals
import Papers.arxiv_2609_28336.ExtremeValues
import Papers.arxiv_2609_28336.NonparametricClasses
import Papers.arxiv_2609_28336.SampleStats

/-!
# Genuine-Carrier Counterexamples for Asymptotic & Causal Unit Errata (`arXiv:2609.28336v1`)

Companion to `ErrataCounterexamples.lean` formalizing Findings 5–8 of
`README.md#formalization-notes`:
5. `erratum_BD_asymp_sharp_no_delta`: `eq:BD-CI-asym-length` without `+ δ` (`main.tex:616, 1918`).
6. `erratum_FV_asymp_missing_factor_two_and_delta`: missing factor `2` & `+ δ` (`620, 2214`).
7. `erratum_tail_adapt_eps_zero`: `prop:tail-adapt` breakdown at `ε₁ = ε₂ = 0` (`2228–2242`).
8. `erratum_symmetric_sign_typo` (`2333`) and `erratum_causal_cov_stddev_units_*` (`779–807`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2609_28336

private lemma log_8_lt_4' : Real.log 8 < 4 := by
  have hpow := pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9] : (2 : ℝ) < Real.exp 1)
    (by norm_num) (by norm_num : 4 ≠ 0)
  rw [← Real.exp_nat_mul] at hpow
  exact (Real.log_lt_log (by norm_num) (by norm_num at hpow; linarith)).trans_eq
    (by rw [Real.log_exp])

/-! ### Findings 5 & 6: Sharp Asymptotic Margin & Missing Factor `2` -/

section AsymptoticCounterexamples

/-- Counterexample to literal `eq:BD-CI-asym-length` (`main.tex:616, 1918`) without `+ δ`:
at `a = 0, b = 1, ε₁ = 1/2, ε₂ = 0`, for every `α ∈ (0, 1]` and `n ≥ 1`, the tail probability
`ℙ_M((ciBD n 0 1 α).length z > (1 - 0) * (1/2 + 0))` is at least `1/2`. -/
theorem erratum_BD_asymp_sharp_no_delta {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    (∀ n : ℕ, 1 ≤ n →
      (1 / 2 : ℝ) ≤
        ⨆ P ∈ pBdAll 0 1, ⨆ M ∈ realisableModel P (1 / 2) 0,
          (Measure.pi fun _ : Fin n ↦ M).real
            {z | ENNReal.ofReal ((1 - 0) * (1 / 2 + 0)) < (ciBD n 0 1 α).length z}) ∧
    ¬ Tendsto
      (fun n : ℕ ↦
        ⨆ P ∈ pBdAll 0 1, ⨆ M ∈ realisableModel P (1 / 2) 0,
          (Measure.pi fun _ : Fin n ↦ M).real
            {z | ENNReal.ofReal ((1 - 0) * (1 / 2 + 0)) < (ciBD n 0 1 α).length z})
      atTop (𝓝 0) := by
  let P : Measure ℝ := twoPointMeasure (1 / 2) 0 1
  have hPprob : IsProbabilityMeasure P := isProb_twoPointMeasure (by norm_num) (by norm_num) 0 1
  have hP_mem : P ∈ pBdAll 0 1 := by
    refine mem_pBdAll_iff.mpr ⟨1 / 2, by norm_num, mem_pBd_iff.mpr ⟨hPprob, ?_, ?_⟩⟩
    · simp [P, twoPointMeasure_def]
    · rw [integral_twoPointMeasure (fun x : ℝ ↦ x) (by norm_num) (by norm_num) 0 1]; norm_num
  have hge : ∀ n : ℕ, 1 ≤ n →
      (1 / 2 : ℝ) ≤ ⨆ P' ∈ pBdAll 0 1, ⨆ M' ∈ realisableModel P' (1 / 2) 0,
        (Measure.pi fun _ : Fin n ↦ M').real
          {z | ENNReal.ofReal ((1 - 0) * (1 / 2 + 0)) < (ciBD n 0 1 α).length z} := fun n hn ↦ by
    have : IsProbabilityMeasure (mHalf P) :=
      realisableModel.isProbabilityMeasure (mHalf_mem_realisableModel P)
    have hsub : {z : Fin n → RStar | pHat z ≤ 1 / 2} ⊆
        {z | ENNReal.ofReal ((1 - 0) * (1 / 2 + 0)) < (ciBD n 0 1 α).length z} := by
      intro z hz; change pHat z ≤ 1 / 2 at hz
      by_cases h0 : pHat z = 0
      · change ENNReal.ofReal ((1 - 0) * (1 / 2 + 0)) < (ciBD n 0 1 α).length z
        rw [ConfidenceInterval.length_def, ciBD_lower_def, ciBD_upper_def]
        simp only [h0, ↓reduceIte, intervalLength_bot_top]; exact ENNReal.ofReal_lt_top
      · have hpos : 0 < pHat z := lt_of_le_of_ne (pHat_nonneg z) (Ne.symm h0)
        have hlog : 0 < Real.log (4 / α) := Real.log_pos (by rw [one_lt_div hα0]; linarith)
        have hpm := (pHatMinus_le_pHat hα0 (by linarith) z).trans hz
        change ENNReal.ofReal ((1 - 0) * (1 / 2 + 0)) < (ciBD n 0 1 α).length z
        rw [ciBD_length_of_pos h0]
        have hsqrt : 0 < Real.sqrt (Real.log (4 / α) / (2 * n * pHat z)) :=
          Real.sqrt_pos.mpr (by positivity)
        exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
    exact ((pi_prob_pHat_le_half_ge_half hn P).trans (measureReal_mono hsub)).trans
      (measureReal_pi_le_iSup₂
        (fun _ hP' ↦ (mem_pBd_iff.mp (mem_pBdAll_iff.mp hP').choose_spec.2).1)
        hP_mem (mHalf_mem_realisableModel P))
  refine ⟨hge, fun hten ↦ ?_⟩
  obtain ⟨N, hN⟩ :=
    ((eventually_ge_atTop 1).and
      (hten.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))).exists
  linarith [hge N hN.1, hN.2]

/-- Counterexample to literal `main.tex:620, 2214`: at `σ_max = 1, ε₁ = 1/2, ε₂ = 0`, for every
`α ∈ (0, 1]` and `n ≥ 1`, `ciFV n 1 α` exceeds `ENNReal.ofReal 2` (and hence
`ENNReal.ofReal (1 + δ)` for every `δ < 1`) with probability `≥ 1/2` under
`P = (1/2) δ_{-1} + (1/2) δ₁ ∈ pFvAll 1`. -/
theorem erratum_FV_asymp_missing_factor_two_and_delta {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    (∀ n : ℕ, 1 ≤ n →
      (1 / 2 : ℝ) ≤
        ⨆ P ∈ pFvAll 1, ⨆ M ∈ realisableModel P (1 / 2) 0,
          (Measure.pi fun _ : Fin n ↦ M).real
            {z | ENNReal.ofReal (2 * 1 * Real.sqrt ((1 / 2 + 0) / (1 - (1 / 2 + 0)))) <
              (ciFV n 1 α).length z}) ∧
    ¬ Tendsto
      (fun n : ℕ ↦
        ⨆ P ∈ pFvAll 1, ⨆ M ∈ realisableModel P (1 / 2) 0,
          (Measure.pi fun _ : Fin n ↦ M).real
            {z | ENNReal.ofReal (2 * 1 * Real.sqrt ((1 / 2 + 0) / (1 - (1 / 2 + 0)))) <
              (ciFV n 1 α).length z})
      atTop (𝓝 0) ∧
    (∀ δ : ℝ, δ < 1 → ¬ Tendsto
      (fun n : ℕ ↦
        ⨆ P ∈ pFvAll 1, ⨆ M ∈ realisableModel P (1 / 2) 0,
          (Measure.pi fun _ : Fin n ↦ M).real
            {z | ENNReal.ofReal (1 * Real.sqrt ((1 / 2 + 0) / (1 - (1 / 2 + 0))) + δ) <
              (ciFV n 1 α).length z})
      atTop (𝓝 0)) := by
  let P : Measure ℝ := twoPointMeasure (1 / 2) (-1) 1
  have hPprob : IsProbabilityMeasure P := isProb_twoPointMeasure (by norm_num) (by norm_num) (-1) 1
  have hP_bd : P ∈ pBd 0 (-1) 1 := mem_pBd_iff.mpr ⟨hPprob, by simp [P, twoPointMeasure_def], by
    rw [integral_twoPointMeasure (fun x : ℝ ↦ x) (by norm_num) (by norm_num) (-1) 1]; norm_num⟩
  have hP_mem : P ∈ pFvAll 1 := mem_pFvAll_iff.mpr ⟨0, mem_pFv_iff.mpr ⟨hPprob, pBd_memLp hP_bd,
    (mem_pBd_iff.mp hP_bd).2.2, by
      rw [integral_twoPointMeasure (fun x : ℝ ↦ (x - 0) ^ 2) (by norm_num) (by norm_num) (-1) 1]
      norm_num⟩⟩
  have hrad_val : 2 * 1 * Real.sqrt ((1 / 2 + 0) / (1 - (1 / 2 + 0))) = (2 : ℝ) := by norm_num
  have hrad1_val : 1 * Real.sqrt ((1 / 2 + 0) / (1 - (1 / 2 + 0))) = (1 : ℝ) := by norm_num
  have hge_of : ∀ {r : ℝ}, r ≤ 2 → ∀ n : ℕ, 1 ≤ n →
      (1 / 2 : ℝ) ≤ ⨆ P' ∈ pFvAll 1, ⨆ M' ∈ realisableModel P' (1 / 2) 0,
        (Measure.pi fun _ : Fin n ↦ M').real {z | ENNReal.ofReal r < (ciFV n 1 α).length z} := by
    intro r hr n hn
    have : IsProbabilityMeasure (mHalf P) :=
      realisableModel.isProbabilityMeasure (mHalf_mem_realisableModel P)
    have hsub : {z : Fin n → RStar | pHat z ≤ 1 / 2} ⊆
        {z | ENNReal.ofReal r < (ciFV n 1 α).length z} := by
      intro z hz; change pHat z ≤ 1 / 2 at hz
      by_cases hguard : pHat z = 0 ∨ pHatMinus n α z = 0
      · change ENNReal.ofReal r < (ciFV n 1 α).length z
        rw [ConfidenceInterval.length_def, ciFV_lower_def, ciFV_upper_def]
        simp only [hguard, ↓reduceIte, intervalLength_bot_top]; exact ENNReal.ofReal_lt_top
      · rcases not_or.mp hguard with ⟨hz0, hm0⟩
        have hz_pos : 0 < pHat z := lt_of_le_of_ne (pHat_nonneg z) (Ne.symm hz0)
        have hm_pos : 0 < pHatMinus n α z := lt_of_le_of_ne (zero_le_pHatMinus α z) (Ne.symm hm0)
        have hm_le : pHatMinus n α z ≤ 1 / 2 := (pHatMinus_le_pHat hα0 (by linarith) z).trans hz
        have hrFV : 1 ≤ rFV (pHatMinus n α z) := by
          rw [rFV_def, ← Real.sqrt_one]
          exact Real.sqrt_le_sqrt ((one_le_div hm_pos).mpr (by linarith))
        have hsqrt_pos : 0 < Real.sqrt (2 / (n * pHat z * pHatMinus n α z * α)) := by positivity
        change ENNReal.ofReal r < (ciFV n 1 α).length z
        rw [ciFV_length_of_pos hz0 hm0]
        exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hr)
          ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith))
    exact ((pi_prob_pHat_le_half_ge_half hn P).trans (measureReal_mono hsub)).trans
      (measureReal_pi_le_iSup₂
        (fun _ hP' ↦ (mem_pFv_iff.mp (mem_pFvAll_iff.mp hP').choose_spec).1)
        hP_mem (mHalf_mem_realisableModel P))
  refine ⟨fun n hn ↦ by simpa only [hrad_val] using hge_of le_rfl n hn, fun hten ↦ ?_,
    fun δ hδ hten ↦ ?_⟩
  · obtain ⟨N, hN⟩ :=
      ((eventually_ge_atTop 1).and
        (hten.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))).exists
    have hNlt := hN.2; rw [hrad_val] at hNlt; linarith [hge_of le_rfl N hN.1]
  · obtain ⟨N, hN⟩ :=
      ((eventually_ge_atTop 1).and
        (hten.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))).exists
    have hge := hge_of (show 1 * Real.sqrt ((1 / 2 + 0) / (1 - (1 / 2 + 0))) + δ ≤ 2 by
      rw [hrad1_val]; linarith) N hN.1
    linarith [hge, hN.2]

end AsymptoticCounterexamples

/-! ### Finding 7: `prop:tail-adapt` Fails at `ε₁ = ε₂ = 0` -/

section TailAdaptEpsZero

private lemma orliczClass_powerYoung_two_subset_pFv (θ : ℝ) :
    orliczClass (powerYoung 2) θ 1 ⊆ pFv θ 1 := by
  intro P hP; rw [mem_orliczClass_iff] at hP; rcases hP with ⟨hprob, _, hmean, hmod⟩
  have hpt :
      (fun x : ℝ ↦ powerYoung 2 ‖(x - θ) / 1‖₊) = fun x ↦ ENNReal.ofReal ((x - θ) ^ 2) := by
    ext x
    rw [div_one, powerYoung_apply, ENNReal.rpow_two, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm,
      Real.norm_eq_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  rw [hpt] at hmod
  have hint_sq : Integrable (fun x : ℝ ↦ (x - θ) ^ 2) P :=
    ⟨(by fun_prop : Measurable fun x : ℝ ↦ (x - θ) ^ 2).aestronglyMeasurable, by
      simpa only [HasFiniteIntegral, Real.eNorm_of_nonneg (sq_nonneg _)] using
        hmod.trans_lt ENNReal.one_lt_top⟩
  have hmemLp_sub : MemLp (fun x : ℝ ↦ x - θ) 2 P := by
    rw [memLp_two_iff_integrable_sq (by fun_prop)]
    have hnorm_sq : (fun x : ℝ ↦ ‖x - θ‖ ^ 2) = fun x ↦ (x - θ) ^ 2 := by ext x; simp
    exact hnorm_sq ▸ hint_sq
  have hmemLp : MemLp id 2 P := by
    rw [show (id : ℝ → ℝ) = (fun x ↦ x - θ) + fun _ ↦ θ from by ext x; simp]
    exact hmemLp_sub.add (memLp_const θ)
  rw [← ofReal_integral_eq_lintegral_ofReal hint_sq (ae_of_all _ fun _ ↦ sq_nonneg _),
    ENNReal.ofReal_le_one] at hmod
  rw [mem_pFv_iff]; exact ⟨hprob, hmemLp, hmean, by simpa using hmod⟩

private lemma orliczClass_expYoung_sq_subset_powerYoung (θ : ℝ) :
    orliczClass (fun t : ℝ≥0 ↦ expYoung (t ^ 2)) θ 1 ⊆ orliczClass (powerYoung 2) θ 1 := by
  intro P hP; rw [mem_orliczClass_iff] at hP ⊢; rcases hP with ⟨hprob, hint, hmean, hmod⟩
  refine ⟨hprob, hint, hmean, le_trans (lintegral_mono fun x ↦ ?_) hmod⟩
  rw [powerYoung_apply, ENNReal.rpow_two, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_pow (NNReal.coe_nonneg _), expYoung_apply, NNReal.coe_pow]
  exact ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp ((‖(x - θ) / 1‖₊ : ℝ) ^ 2)])

/-- Counterexample to `prop:tail-adapt` (`main.tex:2228–2242`) at `ε₁ = ε₂ = 0`:
with `ψ₁ = powerYoung 2`, `ψ₂ = fun t ↦ expYoung (t ^ 2)`, `σ₁ = σ₂ = σ = 1`, `α = 1/4`,
we have `aOrlicz ψ₁ 1 0 0 = 1`, yet `minimaxLengthNonparam n (1/4) (orliczClassAll ψ₂ 1) ... 0 0 ≤
ENNReal.ofReal (1/2) < ENNReal.ofReal (max (aOrlicz ψ₁ 1 0 0) (aOrlicz ψ₂ 1 0 0))` for large `n`. -/
theorem erratum_tail_adapt_eps_zero :
    let ψ₁ : ℝ≥0 → ℝ≥0∞ := powerYoung 2
    let ψ₂ : ℝ≥0 → ℝ≥0∞ := fun t ↦ expYoung (t ^ 2)
    aOrlicz ψ₁ 1 0 0 = 1 ∧
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      minimaxLengthNonparam n (1 / 4) (orliczClassAll ψ₂ 1)
        (ciClassNonparam n (1 / 4) (orliczClassAll ψ₁ 1 ∪ orliczClassAll ψ₂ 1) epsFull) 0 0 ≤
        ENNReal.ofReal (1 / 2) ∧
      minimaxLengthNonparam n (1 / 4) (orliczClassAll ψ₂ 1)
        (ciClassNonparam n (1 / 4) (orliczClassAll ψ₁ 1 ∪ orliczClassAll ψ₂ 1) epsFull) 0 0 <
        ENNReal.ofReal (max (aOrlicz ψ₁ 1 0 0) (aOrlicz ψ₂ 1 0 0)) := by
  intro ψ₁ ψ₂
  have ha1 : aOrlicz ψ₁ 1 0 0 = 1 := by
    rw [aOrlicz_def]
    have hset : {a : ℝ | 0 ≤ a ∧
        ENNReal.ofReal (1 - 0 - 0) * ψ₁ ‖a / 1‖₊ +
          ENNReal.ofReal (0 + 0) * ψ₁ ‖((1 - 0 - 0) / (0 + 0)) * (a / 1)‖₊ ≤ 1} =
        Set.Icc 0 1 := by
      ext a
      simp only [Set.mem_ofPred_eq, Set.mem_Icc, sub_zero, add_zero, ENNReal.ofReal_one, one_mul,
        ENNReal.ofReal_zero, zero_mul, add_zero, div_one, ψ₁, powerYoung_apply, ENNReal.rpow_two,
        ← ENNReal.ofReal_coe_nnreal, coe_nnNorm, Real.norm_eq_abs,
        ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs, ENNReal.ofReal_le_one]
      exact and_congr_right fun ha ↦ by rw [← sq_le_sq₀ ha zero_le_one, one_pow]
    rw [hset, csSup_Icc zero_le_one]
  have hsub_all : orliczClassAll ψ₁ 1 ∪ orliczClassAll ψ₂ 1 ⊆ pFvAll 1 := by
    rintro P (hP | hP) <;> rw [mem_orliczClassAll_iff] at hP <;> rcases hP with ⟨θ, hPθ⟩
    · exact mem_pFvAll_iff.mpr ⟨θ, orliczClass_powerYoung_two_subset_pFv θ hPθ⟩
    · exact mem_pFvAll_iff.mpr ⟨θ,
        orliczClass_powerYoung_two_subset_pFv θ (orliczClass_expYoung_sq_subset_powerYoung θ hPθ)⟩
  have hten := prop_finite_variance_CI_asymp (σ_max := 1) (α := 1 / 4) (ε₁ := 0) (ε₂ := 0)
    (δ := 1 / 2) one_pos (by norm_num) (by norm_num) le_rfl le_rfl (by norm_num) (by norm_num)
  obtain ⟨N, hN⟩ := ((eventually_ge_atTop 1).and
    (hten.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))).exists_forall_of_atTop
  refine ⟨ha1, N, (hN N le_rfl).1, fun n hn ↦ ?_⟩
  rcases hN n hn with ⟨hn1, hsup_le⟩
  have hci : ciFV n 1 (1 / 4) ∈
      ciClassNonparam n (1 / 4) (orliczClassAll ψ₁ 1 ∪ orliczClassAll ψ₂ 1) epsFull :=
    fun P hP hPprob ε₁ ε₂ hε M hM ↦ ciFV_mem_ciClassNonparam hn1 one_pos (by norm_num) (by norm_num)
      P (hsub_all hP) hPprob ε₁ ε₂ hε M hM
  have hle_half : minimaxLengthNonparam n (1 / 4) (orliczClassAll ψ₂ 1)
      (ciClassNonparam n (1 / 4) (orliczClassAll ψ₁ 1 ∪ orliczClassAll ψ₂ 1) epsFull) 0 0 ≤
      ENNReal.ofReal (1 / 2) := by
    rw [minimaxLengthNonparam_def]
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hr_pos : 0 < 1 / 2 + (ε : ℝ) := by positivity
    refine (iInf₂_le (1 / 2 + (ε : ℝ)) ⟨hr_pos, iInf₂_le_of_le (ciFV n 1 (1 / 4)) hci ?_⟩).trans
      (by rw [ENNReal.ofReal_add (by norm_num) (NNReal.coe_nonneg ε), ENNReal.ofReal_coe_nnreal])
    refine iSup₂_le fun P hP ↦ iSup_le fun _ ↦ iSup₂_le fun M hM ↦ ?_
    have : IsProbabilityMeasure M := realisableModel.isProbabilityMeasure hM
    have hM_real : (Measure.pi fun _ : Fin n ↦ M).real
        {z | ENNReal.ofReal (2 * 1 * Real.sqrt ((0 + 0) / (1 - (0 + 0))) + 1 / 2) <
          (ciFV n 1 (1 / 4)).length z} ≤ 1 / 4 :=
      (measureReal_pi_le_iSup₂
        (fun _ hP' ↦ (mem_pFv_iff.mp (mem_pFvAll_iff.mp hP').choose_spec).1)
        (hsub_all (Or.inr hP)) hM).trans hsup_le
    have hsub_ev :
        {z : Fin n → RStar | ENNReal.ofReal (1 / 2 + (ε : ℝ)) ≤ (ciFV n 1 (1 / 4)).length z} ⊆
        {z | ENNReal.ofReal (2 * 1 * Real.sqrt ((0 + 0) / (1 - (0 + 0))) + 1 / 2) <
          (ciFV n 1 (1 / 4)).length z} := fun z hz ↦ by
      have hlt : ENNReal.ofReal (2 * 1 * Real.sqrt ((0 + 0) / (1 - (0 + 0))) + 1 / 2) <
          ENNReal.ofReal (1 / 2 + (ε : ℝ)) := by
        rw [show 2 * 1 * Real.sqrt (((0 : ℝ) + 0) / (1 - (0 + 0))) + 1 / 2 = 1 / 2 by norm_num,
          ENNReal.ofReal_lt_ofReal_iff hr_pos]; linarith [NNReal.coe_pos.mpr hε]
      exact hlt.trans_le hz
    calc (Measure.pi fun _ : Fin n ↦ M)
          {z | ENNReal.ofReal (1 / 2 + (ε : ℝ)) ≤ (ciFV n 1 (1 / 4)).length z}
        ≤ (Measure.pi fun _ : Fin n ↦ M)
            {z | ENNReal.ofReal (2 * 1 * Real.sqrt ((0 + 0) / (1 - (0 + 0))) + 1 / 2) <
              (ciFV n 1 (1 / 4)).length z} := measure_mono hsub_ev
      _ ≤ ENNReal.ofReal (1 / 4) := by
          rw [← ofReal_measureReal]; exact ENNReal.ofReal_le_ofReal hM_real
  have hmax_ge : 1 ≤ max (aOrlicz ψ₁ 1 0 0) (aOrlicz ψ₂ 1 0 0) := by
    nth_rw 1 [← ha1]; exact le_max_left (aOrlicz ψ₁ 1 0 0) (aOrlicz ψ₂ 1 0 0)
  exact ⟨hle_half, hle_half.trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith))⟩

end TailAdaptEpsZero

/-! ### Finding 8a: Sign Typo in Symmetric Lower Quantile (`main.tex:2333`) -/

section SymmetricSignTypo

/-- Counterexample to the literal inequality in `main.tex:2333`:
at `n = 32, α = 1/2, θ = 0, P = normalDist 0 1, ε₁ = ε₂ = 0`,
`ℙ(0 < QnPlus z (1/2 - √(log(4/α)/(2n)))) ≥ 1/2 > α/2 = 1/4`. -/
theorem erratum_symmetric_sign_typo :
    let n : ℕ := 32
    let α : ℝ := 1 / 2
    let M : Measure RStar := (normalDist 0 1).map RStar.ofReal
    M ∈ realisableModel (normalDist 0 1) 0 0 ∧
    (1 / 2 : ℝ) ≤ (Measure.pi fun _ : Fin n ↦ M).real
      {z | (0 : EReal) < QnPlus z (1 / 2 - Real.sqrt (Real.log (4 / α) / (2 * n)))} ∧
    α / 2 < (Measure.pi fun _ : Fin n ↦ M).real
      {z | (0 : EReal) < QnPlus z (1 / 2 - Real.sqrt (Real.log (4 / α) / (2 * n)))} := by
  intro n α M
  have : IsProbabilityMeasure (normalDist 0 1) := by
    rw [normalDist_def]; exact ProbabilityTheory.instIsProbabilityMeasureGaussianReal _ _
  have hM : M ∈ realisableModel (normalDist 0 1) 0 0 := by
    rw [realisableModel_def]
    refine ⟨le_rfl, le_rfl, by norm_num, Measure.dirac RStar.star, dirac_star_mem_mnar _, ?_⟩
    simp [M]
  have : IsProbabilityMeasure M := realisableModel.isProbabilityMeasure hM
  let q : ℝ := 1 / 2 - Real.sqrt (Real.log (4 / α) / (2 * n))
  have hsqrt_lt : Real.sqrt (Real.log (4 / α) / (2 * n)) < 1 / 4 := by
    rw [show Real.log (4 / α) / (2 * (n : ℝ)) = Real.log 8 / 64 by dsimp [α, n]; norm_num]
    exact (Real.sqrt_lt' (by norm_num)).mpr (by linarith [log_8_lt_4'])
  have hq0 : 0 ≤ q := by dsimp [q]; linarith
  have hq_lt : q < 1 / 2 := by
    have : 0 < Real.log (4 / α) / (2 * (n : ℝ)) := by
      dsimp [α, n]; norm_num; exact Real.log_pos (by norm_num)
    dsimp [q]; linarith [Real.sqrt_pos.mpr this]
  let g : RStar → Bool := fun x ↦ if x.isReal = true ∧ 0 < x.toReal then true else false
  have hg : Measurable g := Measurable.ite
    ((RStar.measurable_isReal (MeasurableSet.singleton true)).inter
      (RStar.measurable_toReal measurableSet_Ioi))
    measurable_const measurable_const
  have hg_half : M (g ⁻¹' {true}) = ENNReal.ofReal (1 / 2) := by
    have hpre : g ⁻¹' {true} = RStar.ofReal '' Set.Ioi 0 := by
      ext x; cases x with
      | star => simp [g]
      | ofReal r => by_cases hr : 0 < r <;> simp [g, hr, RStar.ofReal_injective.eq_iff]
    rw [hpre, Measure.map_apply RStar.measurable_ofReal
        (RStar.measurableEmbedding_ofReal.measurableSet_image.mpr measurableSet_Ioi),
      Set.preimage_image_eq _ RStar.ofReal_injective, ← ofReal_measureReal,
      normalDist_real_Ioi 0 one_pos, sub_self, zero_div, gaussianQ_zero]
  have hsurv_eq : {z : Fin n → RStar | 1 / 2 ≤ empSurv z 0} =
      {z | (1 / 2 : ℝ) ≤ ((Finset.univ.filter fun i ↦ g (z i) = true).card : ℝ) / n} := by
    ext z; have hfilt :
        (Finset.univ.filter fun i : Fin n ↦ (z i).isReal = true ∧ 0 < (z i).toReal) =
          Finset.univ.filter fun i : Fin n ↦ g (z i) = true := by
      ext i; by_cases h : (z i).isReal = true ∧ 0 < (z i).toReal <;> simp [g, h]
    simp only [Set.mem_ofPred_eq, empSurv_def, hfilt]
  have hsub : {z : Fin n → RStar | 1 / 2 ≤ empSurv z 0} ⊆ {z | (0 : EReal) < QnPlus z q} := by
    intro z hz; change 1 / 2 ≤ empSurv z 0 at hz; change ((0 : ℝ) : EReal) < QnPlus z q
    rw [coe_lt_QnPlus_iff hq0 0]
    exact Or.inl ⟨hq_lt.trans_le (hz.trans (empSurv_le_pHat z 0)), hq_lt.trans_le hz⟩
  have hhalf :
      (1 / 2 : ℝ) ≤ (Measure.pi fun _ : Fin n ↦ M).real {z | (0 : EReal) < QnPlus z q} :=
    (pi_bool_map_ge_half (by norm_num : 1 ≤ n) hg hg_half).trans
      (hsurv_eq ▸ measureReal_mono hsub)
  exact ⟨hM, hhalf, lt_of_lt_of_le (by dsimp [α]; norm_num) hhalf⟩

end SymmetricSignTypo

/-! ### Finding 8b: Causal Covariance/Variance vs. Standard-Deviation Unit Mismatches -/

section CausalCovStddevUnits

/-- Bivariate finite-covariance distribution class `‖Cov(P)‖_max ≤ σ_max` (`main.tex:779`). -/
def pCovMax (σ_max : ℝ) : Set (Measure (ℝ × ℝ)) :=
  {P | IsProbabilityMeasure P ∧ MemLp (Prod.fst : ℝ × ℝ → ℝ) 2 P ∧
    MemLp (Prod.snd : ℝ × ℝ → ℝ) 2 P ∧
    |cov[(Prod.fst : ℝ × ℝ → ℝ), (Prod.fst : ℝ × ℝ → ℝ); P]| ≤ σ_max ∧
    |cov[(Prod.snd : ℝ × ℝ → ℝ), (Prod.snd : ℝ × ℝ → ℝ); P]| ≤ σ_max ∧
    |cov[(Prod.fst : ℝ × ℝ → ℝ), (Prod.snd : ℝ × ℝ → ℝ); P]| ≤ σ_max}

lemma pCovMax_def (σ_max : ℝ) :
    pCovMax σ_max = {P | IsProbabilityMeasure P ∧ MemLp (Prod.fst : ℝ × ℝ → ℝ) 2 P ∧
      MemLp (Prod.snd : ℝ × ℝ → ℝ) 2 P ∧
      |cov[(Prod.fst : ℝ × ℝ → ℝ), (Prod.fst : ℝ × ℝ → ℝ); P]| ≤ σ_max ∧
      |cov[(Prod.snd : ℝ × ℝ → ℝ), (Prod.snd : ℝ × ℝ → ℝ); P]| ≤ σ_max ∧
      |cov[(Prod.fst : ℝ × ℝ → ℝ), (Prod.snd : ℝ × ℝ → ℝ); P]| ≤ σ_max} := by
  unfold pCovMax; rfl

/-- Bivariate Gaussian class `N₂(μ, Σ)` with `‖Σ‖_max ≤ σ_max` (`main.tex:789`). -/
def pGaussMax (σ_max : ℝ) : Set (Measure (ℝ × ℝ)) :=
  {P | ∃ (μ : EuclideanSpace ℝ (Fin 2)) (S : Matrix (Fin 2) (Fin 2) ℝ),
    S.PosSemidef ∧ (∀ i j : Fin 2, |S i j| ≤ σ_max) ∧
    P = (multivariateGaussian μ S).map (fun v : EuclideanSpace ℝ (Fin 2) ↦ (v 0, v 1))}

lemma pGaussMax_def (σ_max : ℝ) :
    pGaussMax σ_max = {P | ∃ (μ : EuclideanSpace ℝ (Fin 2)) (S : Matrix (Fin 2) (Fin 2) ℝ),
      S.PosSemidef ∧ (∀ i j : Fin 2, |S i j| ≤ σ_max) ∧
      P = (multivariateGaussian μ S).map (fun v : EuclideanSpace ℝ (Fin 2) ↦ (v 0, v 1))} := by
  unfold pGaussMax; rfl

/-- Diagonal bivariate Gaussian class `N₂(μ, diag(v₀, v₁))` (`main.tex:799`). -/
def pGaussDiag (v₀ v₁ : ℝ) : Set (Measure (ℝ × ℝ)) :=
  {P | ∃ μ : EuclideanSpace ℝ (Fin 2),
    P = (multivariateGaussian μ (Matrix.diagonal ![v₀, v₁])).map
      (fun v : EuclideanSpace ℝ (Fin 2) ↦ (v 0, v 1))}

lemma pGaussDiag_def (v₀ v₁ : ℝ) :
    pGaussDiag v₀ v₁ = {P | ∃ μ : EuclideanSpace ℝ (Fin 2),
      P = (multivariateGaussian μ (Matrix.diagonal ![v₀, v₁])).map
        (fun v : EuclideanSpace ℝ (Fin 2) ↦ (v 0, v 1))} := by
  unfold pGaussDiag; rfl

private lemma pCovMax_marginals_mem_pFvAll {σ_max : ℝ} (hσ : 0 ≤ σ_max)
    {P : Measure (ℝ × ℝ)} (hP : P ∈ pCovMax σ_max) :
    P.map Prod.fst ∈ pFvAll (Real.sqrt σ_max) ∧ P.map Prod.snd ∈ pFvAll (Real.sqrt σ_max) := by
  rw [pCovMax_def] at hP; rcases hP with ⟨hprob, hL0, hL1, hc0, hc1, -⟩
  have hmem : ∀ (coord : ℝ × ℝ → ℝ), Measurable coord → MemLp coord 2 P →
      |cov[coord, coord; P]| ≤ σ_max → P.map coord ∈ pFvAll (Real.sqrt σ_max) := by
    intro coord hcm hcLp hcov
    have : IsProbabilityMeasure (P.map coord) :=
      (Measure.isProbabilityMeasure_map_iff hcm.aemeasurable).mpr hprob
    have hidLp : MemLp id 2 (P.map coord) :=
      (memLp_map_measure_iff aestronglyMeasurable_id hcm.aemeasurable).mpr hcLp
    refine mem_pFvAll_iff.mpr
      ⟨∫ x, x ∂(P.map coord), mem_pFv_iff.mpr ⟨inferInstance, hidLp, rfl, ?_⟩⟩
    change ∫ x, (id x - (P.map coord)[id]) ^ 2 ∂(P.map coord) ≤ (Real.sqrt σ_max) ^ 2
    rw [← variance_eq_integral measurable_id.aemeasurable,
      ← covariance_self measurable_id.aemeasurable,
      covariance_map aestronglyMeasurable_id aestronglyMeasurable_id hcm.aemeasurable,
      Real.sq_sqrt hσ]
    exact (le_abs_self _).trans hcov
  exact ⟨hmem Prod.fst measurable_fst hL0 hc0, hmem Prod.snd measurable_snd hL1 hc1⟩

private lemma normalDist_sqrt_eq (m v : ℝ) (hv : 0 ≤ v) :
    normalDist m (Real.sqrt v) = gaussianReal m v.toNNReal := by
  rw [normalDist_def]; congr 1; apply NNReal.coe_injective
  change (Real.sqrt v) ^ 2 = (v.toNNReal : ℝ); rw [Real.sq_sqrt hv, Real.coe_toNNReal _ hv]

private lemma multivariateGaussian_map_marginals {μ : EuclideanSpace ℝ (Fin 2)}
    {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosSemidef) :
    let P := (multivariateGaussian μ S).map (fun v : EuclideanSpace ℝ (Fin 2) ↦ (v 0, v 1))
    IsProbabilityMeasure P ∧
    P.map Prod.fst = normalDist (μ 0) (Real.sqrt (S 0 0)) ∧
    P.map Prod.snd = normalDist (μ 1) (Real.sqrt (S 1 1)) := by
  intro P
  have hm : Measurable (fun v : EuclideanSpace ℝ (Fin 2) ↦ (v 0, v 1)) :=
    ((EuclideanSpace.proj 0).continuous.prodMk (EuclideanSpace.proj 1).continuous).measurable
  have hprob : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have h0 : P.map Prod.fst = normalDist (μ 0) (Real.sqrt (S 0 0)) := by
    rw [Measure.map_map measurable_fst hm]
    change (multivariateGaussian μ S).map (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) = _
    rw [(measurePreserving_eval_multivariateGaussian hS (i := 0)).map_eq,
      normalDist_sqrt_eq _ _ hS.diag_nonneg]
  have h1 : P.map Prod.snd = normalDist (μ 1) (Real.sqrt (S 1 1)) := by
    rw [Measure.map_map measurable_snd hm]
    change (multivariateGaussian μ S).map (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) = _
    rw [(measurePreserving_eval_multivariateGaussian hS (i := 1)).map_eq,
      normalDist_sqrt_eq _ _ hS.diag_nonneg]
  exact ⟨hprob, h0, h1⟩

private lemma gaussianReal_prod_eq_map_multivariateGaussian (a b : ℝ) {v₀ v₁ : ℝ}
    (hv₀ : 0 ≤ v₀) (hv₁ : 0 ≤ v₁) :
    (gaussianReal a v₀.toNNReal).prod (gaussianReal b v₁.toNNReal) =
      (multivariateGaussian (WithLp.toLp 2 ![a, b]) (Matrix.diagonal ![v₀, v₁])).map
        (fun v : EuclideanSpace ℝ (Fin 2) ↦ (v 0, v 1)) := by
  let e : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun p ↦ WithLp.toLp 2 ![p.1, p.2]
  let f : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ := fun v ↦ (v 0, v 1)
  have he_cont : Continuous e := (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
    (continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_fst; exact continuous_snd])
  have hf_cont : Continuous f :=
    (EuclideanSpace.proj 0).continuous.prodMk (EuclideanSpace.proj 1).continuous
  have hS : (Matrix.diagonal ![v₀, v₁]).PosSemidef :=
    Matrix.PosSemidef.diagonal (Fin.forall_fin_two.mpr ⟨hv₀, hv₁⟩)
  let ν₁ := (gaussianReal a v₀.toNNReal).prod (gaussianReal b v₁.toNNReal)
  let ν₂ := multivariateGaussian (WithLp.toLp 2 ![a, b]) (Matrix.diagonal ![v₀, v₁])
  have hmap_eq : ν₁.map e = ν₂ := by
    refine Measure.ext_of_charFun (E := EuclideanSpace ℝ (Fin 2)) (funext fun t ↦ ?_)
    have hcont_cf : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦
        Complex.exp ((inner ℝ x t : ℂ) * Complex.I) :=
      Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp
          (continuous_id.inner continuous_const)).mul continuous_const)
    rw [charFun_multivariateGaussian hS t, charFun_apply,
      integral_map he_cont.measurable.aemeasurable hcont_cf.aestronglyMeasurable]
    have hexp : ∀ p : ℝ × ℝ, Complex.exp ((inner ℝ (e p) t : ℂ) * Complex.I) =
        Complex.exp ((t 0 : ℂ) * (p.1 : ℂ) * Complex.I) *
          Complex.exp ((t 1 : ℂ) * (p.2 : ℂ) * Complex.I) :=
      fun p ↦ by
        rw [← Complex.exp_add]
        have hin : inner ℝ (e p) t = t 0 * p.1 + t 1 * p.2 := by
          have he0 : (e p) 0 = p.1 := rfl
          have he1 : (e p) 1 = p.2 := rfl
          rw [PiLp.inner_apply, Fin.sum_univ_two, he0, he1]
          simp only [RCLike.inner_apply, conj_trivial]
        rw [hin]; congr 1; push_cast; ring
    have hpi :
        (∫ p : ℝ × ℝ,
          Complex.exp ((t 0 : ℂ) * (p.1 : ℂ) * Complex.I) *
            Complex.exp ((t 1 : ℂ) * (p.2 : ℂ) * Complex.I) ∂ν₁) =
        (∫ x : ℝ, Complex.exp ((t 0 : ℂ) * (x : ℂ) * Complex.I) ∂gaussianReal a v₀.toNNReal) *
          (∫ y : ℝ, Complex.exp ((t 1 : ℂ) * (y : ℂ) * Complex.I) ∂gaussianReal b v₁.toNNReal) :=
      integral_prod_mul (fun x : ℝ ↦ Complex.exp ((t 0 : ℂ) * (x : ℂ) * Complex.I))
        (fun y : ℝ ↦ Complex.exp ((t 1 : ℂ) * (y : ℂ) * Complex.I))
    simp_rw [hexp]
    rw [hpi, ← charFun_apply_real, ← charFun_apply_real, charFun_gaussianReal, charFun_gaussianReal,
      ← Complex.exp_add]
    congr 1
    have hdot1 : inner ℝ t (WithLp.toLp 2 ![a, b]) = a * t 0 + b * t 1 := by
      have ha0 : (WithLp.toLp 2 ![a, b]) 0 = a := rfl
      have hb1 : (WithLp.toLp 2 ![a, b]) 1 = b := rfl
      rw [PiLp.inner_apply, Fin.sum_univ_two, ha0, hb1]
      simp only [RCLike.inner_apply, conj_trivial]
    have hdot2 : (t ⬝ᵥ Matrix.mulVec (Matrix.diagonal ![v₀, v₁]) t : ℝ) =
        v₀ * t 0 ^ 2 + v₁ * t 1 ^ 2 := by
      simp [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two]; ring
    rw [hdot1, hdot2, Real.coe_toNNReal v₀ hv₀, Real.coe_toNNReal v₁ hv₁]; push_cast; ring
  have hcomp_fe : f ∘ e = id := by ext ⟨x, y⟩ <;> simp [f, e]
  change ν₁ = ν₂.map f
  rw [← hmap_eq, Measure.map_map hf_cont.measurable he_cont.measurable, hcomp_fe, Measure.map_id]

private lemma pGaussMax_marginals_mem_pFvAll {σ_max : ℝ} (_hσ : 0 ≤ σ_max)
    {P : Measure (ℝ × ℝ)} (hP : P ∈ pGaussMax σ_max) :
    P.map Prod.fst ∈ pFvAll (Real.sqrt σ_max) ∧ P.map Prod.snd ∈ pFvAll (Real.sqrt σ_max) := by
  rw [pGaussMax_def] at hP; rcases hP with ⟨μ, S, hS, hbd, rfl⟩
  obtain ⟨_, h0, h1⟩ := multivariateGaussian_map_marginals hS
  have hle0 := Real.sqrt_le_sqrt ((le_abs_self _).trans (hbd 0 0))
  have hle1 := Real.sqrt_le_sqrt ((le_abs_self _).trans (hbd 1 1))
  exact ⟨mem_pFvAll_iff.mpr
      ⟨μ 0, h0 ▸ pFv_mono_scale (Real.sqrt_nonneg _) hle0 (normalDist_mem_pFv _ _)⟩,
    mem_pFvAll_iff.mpr
      ⟨μ 1, h1 ▸ pFv_mono_scale (Real.sqrt_nonneg _) hle1 (normalDist_mem_pFv _ _)⟩⟩

/-- Nonemptiness with a strictly correlated bivariate Gaussian and marginal-product closure for
`pCovMax` and `pGaussMax`, plus nonemptiness and marginal-product closure for `pGaussDiag`. -/
lemma pCovMax_pGaussMax_pGaussDiag_nonvacuous {σ_max : ℝ} (hσ : 0 < σ_max) :
    (∃ P ∈ pCovMax σ_max, P ∈ pGaussMax σ_max ∧
      cov[(Prod.fst : ℝ × ℝ → ℝ), (Prod.snd : ℝ × ℝ → ℝ); P] ≠ 0) ∧
    (∀ P₀ ∈ (fun P : Measure (ℝ × ℝ) ↦ P.map Prod.fst) '' pCovMax σ_max,
      ∀ Q₁ ∈ (fun P : Measure (ℝ × ℝ) ↦ P.map Prod.snd) '' pCovMax σ_max,
        P₀.prod Q₁ ∈ pCovMax σ_max) ∧
    (∀ P₀ ∈ (fun P : Measure (ℝ × ℝ) ↦ P.map Prod.fst) '' pGaussMax σ_max,
      ∀ Q₁ ∈ (fun P : Measure (ℝ × ℝ) ↦ P.map Prod.snd) '' pGaussMax σ_max,
        P₀.prod Q₁ ∈ pGaussMax σ_max) ∧
    (∃ P ∈ pGaussDiag σ_max σ_max, IsProbabilityMeasure P) ∧
    (∀ P₀ ∈ (fun P : Measure (ℝ × ℝ) ↦ P.map Prod.fst) '' pGaussDiag σ_max σ_max,
      ∀ Q₁ ∈ (fun P : Measure (ℝ × ℝ) ↦ P.map Prod.snd) '' pGaussDiag σ_max σ_max,
        P₀.prod Q₁ ∈ pGaussDiag σ_max σ_max) := by
  let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![σ_max, σ_max / 2], ![σ_max / 2, σ_max]]
  have hS : S.PosSemidef := Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S]) fun x ↦ by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, S, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have hsq : 0 ≤ (x 0 + x 1 / 2) ^ 2 + 3 / 4 * (x 1) ^ 2 := by positivity
    linarith [mul_nonneg hσ.le hsq,
      show x 0 * (σ_max * x 0 + σ_max / 2 * x 1) + x 1 * (σ_max / 2 * x 0 + σ_max * x 1) =
        σ_max * ((x 0 + x 1 / 2) ^ 2 + 3 / 4 * (x 1) ^ 2) by ring]
  have hS_bd : ∀ i j : Fin 2, |S i j| ≤ σ_max := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [S, abs_of_pos hσ, abs_of_pos (half_pos hσ)] <;> linarith
  let f : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ := fun v ↦ (v 0, v 1)
  have hf : Measurable f :=
    ((EuclideanSpace.proj 0).continuous.prodMk (EuclideanSpace.proj 1).continuous).measurable
  let Pcorr : Measure (ℝ × ℝ) := (multivariateGaussian 0 S).map f
  have hPcorr_prob : IsProbabilityMeasure Pcorr :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  have hPcorr_gauss : Pcorr ∈ pGaussMax σ_max := by rw [pGaussMax_def]; exact ⟨0, S, hS, hS_bd, rfl⟩
  have hL :
      ∀ i : Fin 2, MemLp (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) 2 (multivariateGaussian 0 S) :=
    fun i ↦ IsGaussian.memLp_dual _ (EuclideanSpace.proj i) 2 (by simp)
  have hPcorr_Lp0 : MemLp (Prod.fst : ℝ × ℝ → ℝ) 2 Pcorr :=
    (memLp_map_measure_iff measurable_fst.aestronglyMeasurable hf.aemeasurable).mpr (hL 0)
  have hPcorr_Lp1 : MemLp (Prod.snd : ℝ × ℝ → ℝ) 2 Pcorr :=
    (memLp_map_measure_iff measurable_snd.aestronglyMeasurable hf.aemeasurable).mpr (hL 1)
  have hcov_fn : ∀ i j : Fin 2,
      cov[fun p : ℝ × ℝ ↦ if i = 0 then p.1 else p.2,
          fun p : ℝ × ℝ ↦ if j = 0 then p.1 else p.2; Pcorr] = S i j := fun i j ↦ by
    have hmap := covariance_map (X := fun p : ℝ × ℝ ↦ if i = 0 then p.1 else p.2)
      (Y := fun p : ℝ × ℝ ↦ if j = 0 then p.1 else p.2) (μ := multivariateGaussian 0 S)
      (Z := f) (by fun_prop) (by fun_prop) hf.aemeasurable
    fin_cases i <;> fin_cases j <;>
      simpa [Pcorr, f] using hmap.trans (covariance_eval_multivariateGaussian hS _ _)
  have hPcorr_cov : Pcorr ∈ pCovMax σ_max := by
    rw [pCovMax_def]; refine ⟨hPcorr_prob, hPcorr_Lp0, hPcorr_Lp1, ?_, ?_, ?_⟩
    · have h00 := hcov_fn 0 0; simpa using h00.symm ▸ hS_bd 0 0
    · have h11 := hcov_fn 1 1; simpa using h11.symm ▸ hS_bd 1 1
    · have h01 := hcov_fn 0 1; simpa using h01.symm ▸ hS_bd 0 1
  have hcov_ne : cov[(Prod.fst : ℝ × ℝ → ℝ), (Prod.snd : ℝ × ℝ → ℝ); Pcorr] ≠ 0 := by
    have h01 : cov[(Prod.fst : ℝ × ℝ → ℝ), (Prod.snd : ℝ × ℝ → ℝ); Pcorr] = σ_max / 2 := by
      simpa [S] using hcov_fn 0 1
    rw [h01]; positivity
  refine ⟨⟨Pcorr, hPcorr_cov, hPcorr_gauss, hcov_ne⟩, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨P, hP, rfl⟩ _ ⟨Q, hQ, rfl⟩; dsimp only
    rw [pCovMax_def] at hP hQ ⊢
    rcases hP with ⟨hPp, hPL0, _, hc0, _, _⟩; rcases hQ with ⟨hQp, _, hQL1, _, hc1, _⟩
    have : IsProbabilityMeasure (P.map Prod.fst) :=
      (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr hPp
    have : IsProbabilityMeasure (Q.map Prod.snd) :=
      (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr hQp
    have hL0' : MemLp id 2 (P.map Prod.fst) :=
      (memLp_map_measure_iff aestronglyMeasurable_id measurable_fst.aemeasurable).mpr hPL0
    have hL1' : MemLp id 2 (Q.map Prod.snd) :=
      (memLp_map_measure_iff aestronglyMeasurable_id measurable_snd.aemeasurable).mpr hQL1
    refine ⟨inferInstance, hL0'.comp_fst _, hL1'.comp_snd _, ?_, ?_, ?_⟩
    · have hceq : cov[(Prod.fst : ℝ × ℝ → ℝ), (Prod.fst : ℝ × ℝ → ℝ);
          (P.map Prod.fst).prod (Q.map Prod.snd)] = cov[Prod.fst, Prod.fst; P] := by
        calc cov[(id ∘ Prod.fst : ℝ × ℝ → ℝ), (id ∘ Prod.fst : ℝ × ℝ → ℝ);
              (P.map Prod.fst).prod (Q.map Prod.snd)]
            = cov[id, id; ((P.map Prod.fst).prod (Q.map Prod.snd)).map Prod.fst] :=
                (covariance_map aestronglyMeasurable_id aestronglyMeasurable_id
                  measurable_fst.aemeasurable).symm
          _ = cov[id, id; P.map Prod.fst] := by rw [Measure.map_fst_prod, measure_univ, one_smul]
          _ = cov[Prod.fst, Prod.fst; P] :=
                covariance_map aestronglyMeasurable_id aestronglyMeasurable_id
                  measurable_fst.aemeasurable
      rw [hceq]; exact hc0
    · have hceq : cov[(Prod.snd : ℝ × ℝ → ℝ), (Prod.snd : ℝ × ℝ → ℝ);
          (P.map Prod.fst).prod (Q.map Prod.snd)] = cov[Prod.snd, Prod.snd; Q] := by
        calc cov[(id ∘ Prod.snd : ℝ × ℝ → ℝ), (id ∘ Prod.snd : ℝ × ℝ → ℝ);
              (P.map Prod.fst).prod (Q.map Prod.snd)]
            = cov[id, id; ((P.map Prod.fst).prod (Q.map Prod.snd)).map Prod.snd] :=
                (covariance_map aestronglyMeasurable_id aestronglyMeasurable_id
                  measurable_snd.aemeasurable).symm
          _ = cov[id, id; Q.map Prod.snd] := by rw [Measure.map_snd_prod, measure_univ, one_smul]
          _ = cov[Prod.snd, Prod.snd; Q] :=
                covariance_map aestronglyMeasurable_id aestronglyMeasurable_id
                  measurable_snd.aemeasurable
      rw [hceq]; exact hc1
    · have hc := covariance_fst_snd_prod hL0' hL1'
      change cov[(Prod.fst : ℝ × ℝ → ℝ), (Prod.snd : ℝ × ℝ → ℝ);
        (P.map Prod.fst).prod (Q.map Prod.snd)] = 0 at hc
      rw [hc, abs_zero]; exact hσ.le
  · rintro _ ⟨P, hP, rfl⟩ _ ⟨Q, hQ, rfl⟩; dsimp only
    rw [pGaussMax_def] at hP hQ ⊢
    rcases hP with ⟨μ₁, S₁, hS₁, hbd₁, rfl⟩; rcases hQ with ⟨μ₂, S₂, hS₂, hbd₂, rfl⟩
    obtain ⟨_, h0, -⟩ := multivariateGaussian_map_marginals hS₁
    obtain ⟨_, -, h1⟩ := multivariateGaussian_map_marginals hS₂
    rw [h0, h1, normalDist_sqrt_eq _ _ hS₁.diag_nonneg, normalDist_sqrt_eq _ _ hS₂.diag_nonneg,
      gaussianReal_prod_eq_map_multivariateGaussian
        (μ₁ 0) (μ₂ 1) hS₁.diag_nonneg hS₂.diag_nonneg]
    refine ⟨WithLp.toLp 2 ![μ₁ 0, μ₂ 1], Matrix.diagonal ![S₁ 0 0, S₂ 1 1],
      Matrix.PosSemidef.diagonal (Fin.forall_fin_two.mpr ⟨hS₁.diag_nonneg, hS₂.diag_nonneg⟩),
      ?_, rfl⟩
    intro i j; fin_cases i <;> fin_cases j <;> simp [hσ.le, hbd₁ 0 0, hbd₂ 1 1]
  · refine ⟨(multivariateGaussian 0 (Matrix.diagonal ![σ_max, σ_max])).map f, ?_,
      (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance⟩
    rw [pGaussDiag_def]; exact ⟨0, rfl⟩
  · rintro _ ⟨P, hP, rfl⟩ _ ⟨Q, hQ, rfl⟩; dsimp only
    rw [pGaussDiag_def] at hP hQ ⊢; rcases hP with ⟨μ₁, rfl⟩; rcases hQ with ⟨μ₂, rfl⟩
    have hSd : (Matrix.diagonal ![σ_max, σ_max]).PosSemidef :=
      Matrix.PosSemidef.diagonal (Fin.forall_fin_two.mpr ⟨hσ.le, hσ.le⟩)
    obtain ⟨_, h0, -⟩ := multivariateGaussian_map_marginals hSd
    obtain ⟨_, -, h1⟩ := multivariateGaussian_map_marginals hSd
    rw [show (Matrix.diagonal ![σ_max, σ_max] : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = σ_max from by
        simp] at h0
    rw [show (Matrix.diagonal ![σ_max, σ_max] : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = σ_max from by
        simp] at h1
    rw [h0, h1, normalDist_sqrt_eq _ _ hσ.le, normalDist_sqrt_eq _ _ hσ.le,
      gaussianReal_prod_eq_map_multivariateGaussian (μ₁ 0) (μ₂ 1) hσ.le hσ.le]
    exact ⟨WithLp.toLp 2 ![μ₁ 0, μ₂ 1], rfl⟩

private lemma ciDiff_ciFV_mem_ciClassATE {n : ℕ} (hn : 1 ≤ n) {α s : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hs : 0 < s) {PSet : Set (Measure (ℝ × ℝ))}
    (hsub : ∀ P ∈ PSet, P.map Prod.fst ∈ pFvAll s ∧ P.map Prod.snd ∈ pFvAll s) :
    ciDiff (ciFV n s (α / 2)) (ciFV n s (α / 2)) ∈ ciClassATE n α PSet (causalParamSet n) := by
  have hci₀ : ciFV n s (α / 2) ∈
      ciClassNonparam n (α / 2) ((fun P : Measure (ℝ × ℝ) ↦ P.map Prod.fst) '' PSet) epsFull := by
    rintro _ ⟨P, hP, rfl⟩ hPprob ε₁ ε₂ hε M hM
    exact ciFV_mem_ciClassNonparam hn hs (by positivity) (by linarith)
      (P.map Prod.fst) (hsub P hP).1 hPprob ε₁ ε₂ hε M hM
  have hci₁ : ciFV n s (α / 2) ∈
      ciClassNonparam n (α / 2) ((fun P : Measure (ℝ × ℝ) ↦ P.map Prod.snd) '' PSet) epsFull := by
    rintro _ ⟨P, hP, rfl⟩ hPprob ε₁ ε₂ hε M hM
    exact ciFV_mem_ciClassNonparam hn hs (by positivity) (by linarith)
      (P.map Prod.snd) (hsub P hP).2 hPprob ε₁ ε₂ hε M hM
  exact ciDiff_mem_ciClassATE_of_marginals (I := causalParamSet n)
    (fun q η h ↦ by
      have hm := mem_causalParamSet_iff.mp h; exact ⟨by nlinarith, hm.2.2.1, by nlinarith⟩)
    (fun q η h ↦ by
      have hm := mem_causalParamSet_iff.mp h; exact ⟨by nlinarith, hm.2.2.1, by nlinarith⟩)
    hci₀ hci₁

private lemma ate_ciFV_asymp_bound {α σ_max : ℝ} {PSet : Set (Measure (ℝ × ℝ))}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hσ : 0 < σ_max)
    (hsub : ∀ P ∈ PSet, P.map Prod.fst ∈ pFvAll (Real.sqrt σ_max) ∧
      P.map Prod.snd ∈ pFvAll (Real.sqrt σ_max)) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      minimaxLengthATE n α PSet (ciClassATE n α PSet (causalParamSet n)) (1 / 2) 0 ≤
        ENNReal.ofReal (4 * Real.sqrt σ_max + 2) := by
  have hten := prop_finite_variance_CI_asymp (σ_max := Real.sqrt σ_max) (α := α / 2)
    (ε₁ := 1 / 2) (ε₂ := 0) (δ := 1) (Real.sqrt_pos.mpr hσ) (by positivity) (by linarith)
    (by norm_num) le_rfl (by norm_num) one_pos
  obtain ⟨N, hN⟩ := ((eventually_ge_atTop 1).and
    (hten.eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < α / 2)))).exists_forall_of_atTop
  refine ⟨N, (hN N le_rfl).1, fun n hn ↦ ?_⟩
  rcases hN n hn with ⟨hn1, hsup_le⟩
  have hci_ate := ciDiff_ciFV_mem_ciClassATE hn1 hα0 hα1 (Real.sqrt_pos.mpr hσ) hsub
  let R : ℝ := 2 * Real.sqrt σ_max + 1
  have hR_eq :
      R = 2 * Real.sqrt σ_max * Real.sqrt ((1 / 2 + 0) / (1 - (1 / 2 + 0))) + 1 := by
    norm_num [R]
  have hsup_pt : ∀ (P₁ : Measure ℝ), P₁ ∈ pFvAll (Real.sqrt σ_max) →
      ∀ (M₁ : Measure RStar), M₁ ∈ realisableModel P₁ (1 / 2) 0 →
        (Measure.pi fun _ : Fin n ↦ M₁)
          {z | ENNReal.ofReal R < (ciFV n (Real.sqrt σ_max) (α / 2)).length z} ≤
          ENNReal.ofReal (α / 2) := fun P₁ hP₁ M₁ hM₁ ↦ by
    have : IsProbabilityMeasure M₁ := by
      have := (mem_pFv_iff.mp (mem_pFvAll_iff.mp hP₁).choose_spec).1
      exact realisableModel.isProbabilityMeasure hM₁
    have hle := (measureReal_pi_le_iSup₂
      (fun _ hP' ↦ (mem_pFv_iff.mp (mem_pFvAll_iff.mp hP').choose_spec).1) hP₁ hM₁).trans
      (by simpa only [← hR_eq] using hsup_le)
    rw [← ofReal_measureReal]; exact ENNReal.ofReal_le_ofReal hle
  refine (minimaxLengthATE_le_of_marginals (R := R) (q := 1 / 2) (η := 0)
      hα0 (by positivity) hci_ate
    (fun P hP _ M hM ↦ by
      have hMf := causalRealisableModel_map_fst hM
      rw [show (1 - (0 : ℝ)) * (1 / 2) = 1 / 2 by norm_num] at hMf
      exact hsup_pt _ (hsub P hP).1 _ hMf)
    (fun P hP _ M hM ↦ by
      have hMs := causalRealisableModel_map_snd hM
      rw [show (1 - (0 : ℝ)) * (1 - 1 / 2) = 1 / 2 by norm_num] at hMs
      exact hsup_pt _ (hsub P hP).2 _ hMs)).trans
    (ENNReal.ofReal_le_ofReal (by dsimp [R]; linarith))

/-- Refutation of the finite-covariance causal unit mismatch (`main.tex:779–787`): under
`‖Cov(P)‖_max ≤ σ_max`, the true minimax length scales as `O(√σ_max)`, breaking `σ_max`
(`σ_max = 10000`) and `c * σ_max` for every `c > 0`. -/
theorem erratum_causal_cov_stddev_units_fv {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    (∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      minimaxLengthATE n α (pCovMax 10000)
        (ciClassATE n α (pCovMax 10000) (causalParamSet n)) (1 / 2) 0 ≤ ENNReal.ofReal 402) ∧
    Filter.liminf (fun n : ℕ ↦
      minimaxLengthATE n α (pCovMax 10000)
        (ciClassATE n α (pCovMax 10000) (causalParamSet n)) (1 / 2) 0) atTop <
      ENNReal.ofReal (10000 * max (Real.sqrt ((1 / 2 : ℝ) / (1 - 1 / 2)))
        (Real.sqrt ((1 - 1 / 2) / (1 / 2)))) ∧
    ∀ c : ℝ, 0 < c → ∃ σ_max : ℝ, 0 < σ_max ∧
      Filter.liminf (fun n : ℕ ↦
        minimaxLengthATE n α (pCovMax σ_max)
          (ciClassATE n α (pCovMax σ_max) (causalParamSet n)) (1 / 2) 0) atTop <
        ENNReal.ofReal (c * σ_max * max (Real.sqrt ((1 / 2 : ℝ) / (1 - 1 / 2)))
          (Real.sqrt ((1 - 1 / 2) / (1 / 2)))) := by
  have hlim_le : ∀ {σ_max : ℝ}, 0 < σ_max →
      Filter.liminf (fun n : ℕ ↦
        minimaxLengthATE n α (pCovMax σ_max)
          (ciClassATE n α (pCovMax σ_max) (causalParamSet n)) (1 / 2) 0) atTop ≤
        ENNReal.ofReal (4 * Real.sqrt σ_max + 2) := fun {σ_max} hσ ↦ by
    obtain ⟨N, -, hN⟩ :=
      ate_ciFV_asymp_bound hα0 hα1 hσ (fun P hP ↦ pCovMax_marginals_mem_pFvAll hσ.le hP)
    exact Filter.liminf_le_of_frequently_le' ((eventually_ge_atTop N).mono hN).frequently
  obtain ⟨N0, hN0_1, hN0⟩ := ate_ciFV_asymp_bound hα0 hα1 (by norm_num : (0 : ℝ) < 10000)
    (fun P hP ↦ pCovMax_marginals_mem_pFvAll (by norm_num) hP)
  have h402 : (4 * Real.sqrt 10000 + 2 : ℝ) = 402 := by
    rw [show (10000 : ℝ) = 100 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  refine ⟨⟨N0, hN0_1, fun n hn ↦ (hN0 n hn).trans_eq (by rw [h402])⟩, ?_, fun c hc ↦ ?_⟩
  · refine (hlim_le (by norm_num : (0 : ℝ) < 10000)).trans_lt ?_
    rw [h402, show max (Real.sqrt ((1 / 2 : ℝ) / (1 - 1 / 2)))
      (Real.sqrt ((1 - 1 / 2) / (1 / 2))) = 1 by norm_num]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
  · let σ_max : ℝ := max 1 ((7 / c) ^ 2)
    have hσ : 0 < σ_max := lt_of_lt_of_le one_pos (le_max_left _ _)
    refine ⟨σ_max, hσ, (hlim_le hσ).trans_lt ?_⟩
    rw [show max (Real.sqrt ((1 / 2 : ℝ) / (1 - 1 / 2)))
        (Real.sqrt ((1 - 1 / 2) / (1 / 2))) = 1 by norm_num,
      mul_one, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    have h1 : (7 / c : ℝ) ≤ Real.sqrt σ_max :=
      (Real.sqrt_sq (by positivity)).symm.le.trans (Real.sqrt_le_sqrt (le_max_right _ _))
    have h2 : 1 ≤ Real.sqrt σ_max := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (le_max_left _ _)
    have h3 : 7 ≤ c * Real.sqrt σ_max := (div_le_iff₀' hc).mp h1
    nlinarith [mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ Real.sqrt σ_max),
      Real.sq_sqrt hσ.le]

/-- Refutation of the unknown-covariance Gaussian causal unit mismatch (`main.tex:789–798`): under
`‖Σ‖_max ≤ σ_max`, the true minimax length scales as `O(√σ_max)`, breaking `σ_max` and `c * σ_max`.
-/
theorem erratum_causal_cov_stddev_units_gauss {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    (∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      minimaxLengthATE n α (pGaussMax 10000)
        (ciClassATE n α (pGaussMax 10000) (causalParamSet n)) (1 / 2) 0 ≤ ENNReal.ofReal 402) ∧
    ∀ c : ℝ, 0 < c → ∃ σ_max : ℝ, 0 < σ_max ∧
      Filter.liminf (fun n : ℕ ↦
        minimaxLengthATE n α (pGaussMax σ_max)
          (ciClassATE n α (pGaussMax σ_max) (causalParamSet n)) (1 / 2) 0) atTop <
        ENNReal.ofReal (c * σ_max * max (1 / 2 : ℝ)
          (max (1 - 1 / 2) (Real.sqrt (Real.log (1 / (1 - 1 / 2))) - 1))) := by
  obtain ⟨N0, hN0_1, hN0⟩ := ate_ciFV_asymp_bound hα0 hα1 (by norm_num : (0 : ℝ) < 10000)
    (fun P hP ↦ pGaussMax_marginals_mem_pFvAll (by norm_num) hP)
  have h402 : (4 * Real.sqrt 10000 + 2 : ℝ) = 402 := by
    rw [show (10000 : ℝ) = 100 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  refine ⟨⟨N0, hN0_1, fun n hn ↦ (hN0 n hn).trans_eq (by rw [h402])⟩, fun c hc ↦ ?_⟩
  let σ_max : ℝ := max 1 ((14 / c) ^ 2)
  have hσ : 0 < σ_max := lt_of_lt_of_le one_pos (le_max_left _ _)
  obtain ⟨N, -, hN⟩ :=
    ate_ciFV_asymp_bound hα0 hα1 hσ (fun P hP ↦ pGaussMax_marginals_mem_pFvAll hσ.le hP)
  have hlim_le : Filter.liminf (fun n : ℕ ↦
      minimaxLengthATE n α (pGaussMax σ_max)
        (ciClassATE n α (pGaussMax σ_max) (causalParamSet n)) (1 / 2) 0) atTop ≤
      ENNReal.ofReal (4 * Real.sqrt σ_max + 2) :=
    Filter.liminf_le_of_frequently_le' ((eventually_ge_atTop N).mono hN).frequently
  refine ⟨σ_max, hσ, hlim_le.trans_lt ?_⟩
  have hle_max : (1 / 2 : ℝ) ≤ max (1 / 2 : ℝ)
      (max (1 - 1 / 2) (Real.sqrt (Real.log (1 / (1 - 1 / 2))) - 1)) := le_max_left _ _
  have h1 : (14 / c : ℝ) ≤ Real.sqrt σ_max :=
    (Real.sqrt_sq (by positivity)).symm.le.trans (Real.sqrt_le_sqrt (le_max_right _ _))
  have h2 : 1 ≤ Real.sqrt σ_max := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (le_max_left _ _)
  have h3 : 7 ≤ (c * (1 / 2)) * Real.sqrt σ_max := by have := (div_le_iff₀' hc).mp h1; linarith
  have hlt_real : 4 * Real.sqrt σ_max + 2 < c * σ_max * (1 / 2) := by
    nlinarith [mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ Real.sqrt σ_max),
      Real.sq_sqrt hσ.le]
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
    (hlt_real.trans_le (mul_le_mul_of_nonneg_left hle_max (by positivity)))

/-- Refutation of the diagonal Gaussian causal unit mismatch (`main.tex:801–807`): for every
`n ≥ 1000` and `c > 0`, taking variance `Σ₁₁ = Σ₂₂ = v` sufficiently large yields
`minimaxLengthATE < c * (v / √n + v * log 2 / √(max 1 (log (n / 4))))`, because the true
minimax length scales as `O(√v)` rather than `O(v)`. -/
theorem erratum_causal_cov_stddev_units_diag :
    ∀ {n : ℕ}, 1000 ≤ n → ∀ c : ℝ, 0 < c → ∃ v : ℝ, 0 < v ∧
      minimaxLengthATE n (1 / 4) (pGaussDiag v v)
        (ciClassATE n (1 / 4) (pGaussDiag v v) (causalParamSet n)) (1 / 2) 0 <
        ENNReal.ofReal (c *
          max (v / Real.sqrt n +
              v * Real.log (1 / (1 - (1 / 2 : ℝ))) /
                Real.sqrt (max 1 (Real.log (n * (1 / 2 : ℝ) ^ 2))))
            (v / Real.sqrt n +
              v * Real.log (1 / (1 / 2 : ℝ)) /
                Real.sqrt (max 1 (Real.log (n * (1 - 1 / 2 : ℝ) ^ 2))))) := by
  intro n hn c hc
  obtain ⟨C, hC, hlen⟩ := prop_finite_variance_CI_length (α := 1 / 8) (by norm_num) (by norm_num)
  have h96_lt : Real.log (12 / (1 / 8 : ℝ)) < 5 := by
    have hpow := pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9] : (2.7 : ℝ) < Real.exp 1)
      (by norm_num) (by norm_num : 5 ≠ 0)
    rw [← Real.exp_nat_mul] at hpow; rw [show (12 / (1 / 8 : ℝ)) = 96 by norm_num]
    exact (Real.log_lt_log (by norm_num) (by norm_num at hpow; linarith)).trans_eq
      (by rw [Real.log_exp])
  have hn1 : 1 ≤ n := by omega
  have hε_le : (1 / 2 : ℝ) + 0 ≤ 1 - 27 * Real.log (12 / (1 / 8 : ℝ)) / n := by
    have hnR : (1000 : ℝ) ≤ n := by exact_mod_cast hn
    have hdiv : 27 * Real.log (12 / (1 / 8 : ℝ)) / n ≤ 27 * 5 / 1000 :=
      div_le_div₀ (by positivity) (by linarith) (by norm_num) hnR
    linarith
  have hn_pos : (0 : ℝ) < n := by positivity
  let rate_v : ℝ := 1 / Real.sqrt n +
    Real.log (1 / (1 - (1 / 2 : ℝ))) /
      Real.sqrt (max 1 (Real.log (n * (1 / 2 : ℝ) ^ 2)))
  have hrate_pos : 0 < rate_v := by
    have hlog2 : 0 ≤ Real.log (1 / (1 - (1 / 2 : ℝ))) := Real.log_nonneg (by norm_num)
    dsimp [rate_v]; positivity
  let R₀ : ℝ := C * (1 / Real.sqrt n + Real.sqrt ((1 / 2 + 0) / (1 - (1 / 2 + 0))))
  have hR₀_pos : 0 < R₀ := by dsimp [R₀]; positivity
  let v : ℝ := ((2 * R₀ + 1) / (c * rate_v)) ^ 2
  have hv_pos : 0 < v := pow_pos (by positivity) 2
  have hv_sqrt : Real.sqrt v = (2 * R₀ + 1) / (c * rate_v) := Real.sqrt_sq (by positivity)
  have hSd : (Matrix.diagonal ![v, v]).PosSemidef :=
    Matrix.PosSemidef.diagonal (Fin.forall_fin_two.mpr ⟨hv_pos.le, hv_pos.le⟩)
  have hsub : ∀ P ∈ pGaussDiag v v,
      P.map Prod.fst ∈ pFvAll (Real.sqrt v) ∧ P.map Prod.snd ∈ pFvAll (Real.sqrt v) := by
    intro P hP; rw [pGaussDiag_def] at hP; rcases hP with ⟨μ, rfl⟩
    obtain ⟨_, h0, h1⟩ := multivariateGaussian_map_marginals hSd
    exact ⟨mem_pFvAll_iff.mpr ⟨μ 0, h0 ▸ normalDist_mem_pFv _ _⟩,
      mem_pFvAll_iff.mpr ⟨μ 1, h1 ▸ normalDist_mem_pFv _ _⟩⟩
  have hci_ate : ciDiff (ciFV n (Real.sqrt v) (1 / 8)) (ciFV n (Real.sqrt v) (1 / 8)) ∈
      ciClassATE n (1 / 4) (pGaussDiag v v) (causalParamSet n) := by
    simpa only [show (1 / 4 : ℝ) / 2 = 1 / 8 by norm_num] using
      ciDiff_ciFV_mem_ciClassATE hn1 (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)
        (Real.sqrt_pos.mpr hv_pos) hsub
  have hlen_fv : ∀ P₁ ∈ pFvAll (Real.sqrt v), ∀ M₁ ∈ realisableModel P₁ (1 / 2) 0,
      (Measure.pi fun _ : Fin n ↦ M₁)
        {z | ENNReal.ofReal (R₀ * Real.sqrt v) < (ciFV n (Real.sqrt v) (1 / 8)).length z} ≤
        ENNReal.ofReal ((1 / 4 : ℝ) / 2) := fun P₁ hP₁ M₁ hM₁ ↦ by
    rcases mem_pFvAll_iff.mp hP₁ with ⟨θ, hPθ⟩
    have : IsProbabilityMeasure P₁ := (mem_pFv_iff.mp hPθ).1
    have : IsProbabilityMeasure M₁ := realisableModel.isProbabilityMeasure hM₁
    have hcov := hlen hn1 (by rw [mem_epsFull_iff]; norm_num) hε_le (Real.sqrt_nonneg v) le_rfl
      (Real.sqrt_pos.mpr hv_pos) hPθ hM₁
    have hcov' : ENNReal.ofReal (1 - 1 / 16) ≤ (Measure.pi fun _ : Fin n ↦ M₁)
        {z | (ciFV n (Real.sqrt v) (1 / 8)).length z ≤ ENNReal.ofReal (R₀ * Real.sqrt v)} := by
      rw [show (1 - 1 / 16 : ℝ) = 1 - 1 / 8 / 2 by norm_num]
      exact hcov.trans (measure_mono fun z (hz : _ ≤ _) ↦
        hz.trans (ENNReal.ofReal_le_ofReal (by dsimp [R₀]; linarith)))
    have hsub_compl :
        {z : Fin n → RStar |
          ENNReal.ofReal (R₀ * Real.sqrt v) < (ciFV n (Real.sqrt v) (1 / 8)).length z} ⊆
        {z | (ciFV n (Real.sqrt v) (1 / 8)).length z ≤ ENNReal.ofReal (R₀ * Real.sqrt v)}ᶜ :=
      fun _ hz hle ↦ not_lt_of_ge (Set.mem_ofPred_eq.mp hle) (Set.mem_ofPred_eq.mp hz)
    exact (measure_mono hsub_compl).trans
      ((prob_compl_le_of_le ((ciFV n (Real.sqrt v) (1 / 8)).measurable_length measurableSet_Iic)
        (by norm_num) (by norm_num) hcov').trans (ENNReal.ofReal_le_ofReal (by norm_num)))
  have h_ub := minimaxLengthATE_le_of_marginals (R := R₀ * Real.sqrt v) (q := 1 / 2) (η := 0)
    (by norm_num : (0 : ℝ) < 1 / 4) (by positivity) hci_ate
    (fun P hP _ M hM ↦ by
      have hMf := causalRealisableModel_map_fst hM
      rw [show (1 - (0 : ℝ)) * (1 / 2) = 1 / 2 by norm_num] at hMf
      exact hlen_fv _ (hsub P hP).1 _ hMf)
    (fun P hP _ M hM ↦ by
      have hMs := causalRealisableModel_map_snd hM
      rw [show (1 - (0 : ℝ)) * (1 - 1 / 2) = 1 / 2 by norm_num] at hMs
      exact hlen_fv _ (hsub P hP).2 _ hMs)
  refine ⟨v, hv_pos, h_ub.trans_lt ?_⟩
  have hrhs : c * (v / Real.sqrt n +
      v * Real.log (1 / (1 - (1 / 2 : ℝ))) /
        Real.sqrt (max 1 (Real.log (n * (1 / 2 : ℝ) ^ 2)))) =
      c * v * rate_v := by dsimp [rate_v]; ring
  have hlt_real : 2 * (R₀ * Real.sqrt v) <
      c * max (v / Real.sqrt n +
          v * Real.log (1 / (1 - (1 / 2 : ℝ))) /
            Real.sqrt (max 1 (Real.log (n * (1 / 2 : ℝ) ^ 2))))
        (v / Real.sqrt n +
          v * Real.log (1 / (1 / 2 : ℝ)) /
            Real.sqrt (max 1 (Real.log (n * (1 - 1 / 2 : ℝ) ^ 2)))) := by
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left (le_max_left _ _) hc.le)
    rw [hrhs]
    have hmul : c * v * rate_v = (2 * R₀ + 1) * Real.sqrt v := by
      have hv_eq : Real.sqrt v * Real.sqrt v = v := Real.mul_self_sqrt hv_pos.le
      calc c * v * rate_v
          = c * (Real.sqrt v * Real.sqrt v) * rate_v :=
              congrArg (fun x ↦ c * x * rate_v) hv_eq.symm
        _ = Real.sqrt v * (Real.sqrt v * (c * rate_v)) := by ring
        _ = Real.sqrt v * (2 * R₀ + 1) := by
            rw [hv_sqrt, div_mul_cancel₀ _ (mul_pos hc hrate_pos).ne']
        _ = (2 * R₀ + 1) * Real.sqrt v := by ring
    rw [hmul]
    linarith [Real.sqrt_pos.mpr hv_pos]
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hlt_real

end CausalCovStddevUnits

end Papers.arxiv_2609_28336

end
