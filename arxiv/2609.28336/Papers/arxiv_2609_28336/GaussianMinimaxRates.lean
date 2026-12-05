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

public import Papers.arxiv_2609_28336.GaussianGeneralLower
public import Papers.arxiv_2609_28336.GaussianGeneralUpper
public import Papers.arxiv_2609_28336.GaussianWarmup

import Papers.arxiv_2609_28336.Basic
import Papers.arxiv_2609_28336.ConfidenceIntervals

/-!
# Gaussian Minimax Rates Theorem (`thm:gaussian-minimax-rates`)

This module assembles Section 2.1 (`thm:gaussian-minimax-rates`, `main.tex:397–419`) of Ma,
Verchand, Gao, and Samworth (`arXiv:2609.28336v1`), combining the upper bounds from
`GaussianWarmup`, `GaussianGeneralUpperKnown`, and `GaussianGeneralUpper` with the lower bounds
from `GaussianGeneralLower`:

- `minimaxLengthGaussian_le_of_ci`: generic bridge from a uniform high-probability length bound
  for some `ci ∈ C` to `minimaxLengthGaussian n α C σ ε₁ ε₂ ≤ ENNReal.ofReal R`.
- `thm_gaussian_minimax_rates_a`, `thm_gaussian_minimax_rates_b`, `thm_gaussian_minimax_rates_c`,
  `thm_gaussian_minimax_rates_d`, and unified `thm_gaussian_minimax_rates`: parts (a)–(d) of
  Theorem `thm:gaussian-minimax-rates` (noting the open-upper-endpoint domain `0 < σ < σ_max` in
  the lower bound of part (d), documented in `README.md#formalization-notes`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2609_28336

section GaussianMinimaxRates

/-- Generic bridge from an explicit confidence interval `ci ∈ C` achieving length `≤ R` with
probability at least `1 - α` across all `θ` and `M ∈ realisableModel (normalDist θ σ) ε₁ ε₂`
to `minimaxLengthGaussian n α C σ ε₁ ε₂ ≤ ENNReal.ofReal R`. -/
lemma minimaxLengthGaussian_le_of_ci {n : ℕ} {α : ℝ} {C : Set (ConfidenceInterval n)}
    {σ ε₁ ε₂ R : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hR : 0 ≤ R)
    {ci : ConfidenceInterval n} (hci : ci ∈ C)
    (hlen : ∀ θ : ℝ, ∀ M ∈ realisableModel (normalDist θ σ) ε₁ ε₂,
      ENNReal.ofReal (1 - α) ≤
        (Measure.pi fun _ : Fin n ↦ M) {z | ci.length z ≤ ENNReal.ofReal R}) :
    minimaxLengthGaussian n α C σ ε₁ ε₂ ≤ ENNReal.ofReal R := by
  rw [minimaxLengthGaussian_def]
  have hr_mem : ∀ r : ℝ, R < r →
      (⨅ ci' ∈ C, ⨆ θ : ℝ, ⨆ M ∈ realisableModel (normalDist θ σ) ε₁ ε₂,
        (Measure.pi fun _ : Fin n ↦ M) {z | ENNReal.ofReal r ≤ ci'.length z}) ≤
      ENNReal.ofReal α := by
    intro r hr
    refine iInf₂_le_of_le ci hci (iSup_le fun θ ↦ iSup₂_le fun M hM ↦ ?_)
    have : IsProbabilityMeasure M := realisableModel.isProbabilityMeasure hM
    let μ : Measure (Fin n → RStar) := Measure.pi fun _ : Fin n ↦ M
    have hcov := hlen θ M hM
    have hsub : {z : Fin n → RStar | ENNReal.ofReal r ≤ ci.length z} ⊆
        {z : Fin n → RStar | ci.length z ≤ ENNReal.ofReal R}ᶜ := fun z hz hle ↦ by
      have hlt : ENNReal.ofReal R < ENNReal.ofReal r :=
        (ENNReal.ofReal_lt_ofReal_iff (hR.trans_lt hr)).mpr hr
      exact not_lt_of_ge (hle.trans' hz) hlt
    have hmeas : MeasurableSet {z : Fin n → RStar | ci.length z ≤ ENNReal.ofReal R} :=
      ci.measurable_length measurableSet_Iic
    have hcompl : μ {z : Fin n → RStar | ci.length z ≤ ENNReal.ofReal R}ᶜ ≤ ENNReal.ofReal α := by
      have htot : μ {z : Fin n → RStar | ci.length z ≤ ENNReal.ofReal R} +
          μ {z : Fin n → RStar | ci.length z ≤ ENNReal.ofReal R}ᶜ = 1 :=
        (measure_add_measure_compl (μ := μ) hmeas).trans measure_univ
      have hadd : ENNReal.ofReal (1 - α) + ENNReal.ofReal α = 1 := by
        rw [← ENNReal.ofReal_add (sub_nonneg.mpr hα1) hα0, sub_add_cancel, ENNReal.ofReal_one]
      have hle1' : ENNReal.ofReal (1 - α) +
          μ {z : Fin n → RStar | ci.length z ≤ ENNReal.ofReal R}ᶜ ≤
          ENNReal.ofReal (1 - α) + ENNReal.ofReal α :=
        (add_le_add hcov le_rfl).trans_eq (htot.trans hadd.symm)
      exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp hle1'
    exact (measure_mono hsub).trans hcompl
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hrpos : 0 < R + (ε : ℝ) := add_pos_of_nonneg_of_pos hR (NNReal.coe_pos.mpr hε)
  have hmem : (⨅ r ∈ {r : ℝ | 0 < r ∧
        (⨅ ci' ∈ C, ⨆ θ : ℝ, ⨆ M ∈ realisableModel (normalDist θ σ) ε₁ ε₂,
          (Measure.pi fun _ : Fin n ↦ M) {z | ENNReal.ofReal r ≤ ci'.length z}) ≤
        ENNReal.ofReal α}, ENNReal.ofReal r) ≤ ENNReal.ofReal (R + (ε : ℝ)) :=
    iInf₂_le (R + (ε : ℝ)) ⟨hrpos, hr_mem (R + (ε : ℝ)) (by linarith [NNReal.coe_pos.mpr hε])⟩
  refine hmem.trans ?_
  rw [ENNReal.ofReal_add hR (NNReal.coe_nonneg ε), ENNReal.ofReal_coe_nnreal]

private lemma epsSet_subset_logb_eight {n : ℕ} {α ε₁ ε₂ : ℝ} (hα0 : 0 < α)
    (h12 : ε₁ + ε₂ ≤ 1 - 4 * Real.logb 2 (24 / α) / n) :
    ε₁ + ε₂ ≤ 1 - 4 * Real.logb 2 (8 / α) / n := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hlog : Real.logb 2 (8 / α) ≤ Real.logb 2 (24 / α) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) (by gcongr; norm_num)
  exact h12.trans (by gcongr)

private lemma epsSet_le_epsPrime_two_sub {n : ℕ} (hn : 1 ≤ n) {α ε₁ ε₂ : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1) (h12 : ε₁ + ε₂ ≤ 1 - 4 * Real.logb 2 (24 / α) / n) :
    ε₁ + ε₂ ≤ 1 - 2 / (n : ℝ) := by
  have h24 : (4 : ℝ) ≤ 24 / α := by rw [le_div_iff₀ hα0]; linarith
  have hlog : 2 ≤ Real.logb 2 (24 / α) :=
    (Real.le_logb_iff_rpow_le (by norm_num) (by positivity)).mpr (by norm_num; exact h24)
  have hn0 : (0 : ℝ) < n := by positivity
  exact h12.trans (sub_le_sub_left (div_le_div_of_nonneg_right (by linarith) hn0.le) 1)

private lemma eps_lt_one_of_epsSet {n : ℕ} (hn : 1 ≤ n) {α ε₁ ε₂ : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1) (h12 : ε₁ + ε₂ ≤ 1 - 4 * Real.logb 2 (24 / α) / n) :
    ε₁ + ε₂ < 1 := by
  have h2 := epsSet_le_epsPrime_two_sub hn hα0 hα1 h12
  have hn0 : (0 : ℝ) < n := by positivity
  linarith [div_pos zero_lt_two hn0]

/-- Part (a) of Theorem `thm:gaussian-minimax-rates` (`main.tex:401–404`): known `σ, ε₁, ε₂`. -/
theorem thm_gaussian_minimax_rates_a {n : ℕ} (hn : 1 ≤ n) {σ α ε₁ ε₂ : ℝ}
    (hσ : 0 < σ) (hα0 : 0 < α) (hα_lo : cUnivGeneral / (n * (1 - ε₁)) ≤ α) (hα1 : α ≤ 1 / 4)
    (hε : (ε₁, ε₂) ∈ epsSet n α) :
    ENNReal.ofReal ((1 / 80 : ℝ) * σ *
      (1 / Real.sqrt (n * (1 - ε₁)) +
        Real.log ((1 - ε₁) / (1 - ε₁ - ε₂)) /
          Real.sqrt (max 1 (Real.log (n * ε₂ ^ 2 / (1 - ε₁)))))) ≤
      minimaxLengthGaussian n α (ciClassGaussian n α {σ} {(ε₁, ε₂)}) σ ε₁ ε₂ ∧
    minimaxLengthGaussian n α (ciClassGaussian n α {σ} {(ε₁, ε₂)}) σ ε₁ ε₂ ≤
      ENNReal.ofReal (cGeneral α * σ *
        (1 / Real.sqrt (n * (1 - ε₁)) +
          Real.log ((1 - ε₁) / (1 - ε₁ - ε₂)) /
            Real.sqrt (max 1 (Real.log (n * ε₂ ^ 2 / (1 - ε₁)))))) := by
  rw [mem_epsSet_iff] at hε
  rcases hε with ⟨h1, h2, h12⟩
  have hα_le1 : α ≤ 1 := hα1.trans (by norm_num)
  have h12_lt1 : ε₁ + ε₂ < 1 := eps_lt_one_of_epsSet hn hα0 hα_le1 h12
  have h12_8 := epsSet_subset_logb_eight hα0 h12
  have h12_2n := epsSet_le_epsPrime_two_sub hn hα0 hα_le1 h12
  refine ⟨known_eps_ci_lb hn hσ (Set.mem_singleton σ) h1 h2 h12_2n hα0 hα1, ?_⟩
  have hci := ciGeneral3_mem_ciClassGaussian hn hσ hα0 hα_le1 h1 h2 h12_8
    (tGeneral_nonneg n ε₁ ε₂ α)
  have hrate_nn : 0 ≤ generalRate n ε₁ ε₂ := generalRate_nonneg h2 h12_lt1
  have hR_nn : 0 ≤ cGeneral α * σ * generalRate n ε₁ ε₂ :=
    mul_nonneg (mul_nonneg (zero_le_one.trans one_le_cGeneral) hσ.le) hrate_nn
  rw [← generalRate_def]
  refine minimaxLengthGaussian_le_of_ci hα0.le hα_le1 hR_nn hci fun θ M hM ↦ ?_
  have hlen := prop_all_param_known_2_b_explicit hn hσ hα0 hα_lo hα_le1 h1 h2 h12_8 θ hM
  have h1a : ENNReal.ofReal (1 - α) ≤ ENNReal.ofReal (1 - α / 2) :=
    ENNReal.ofReal_le_ofReal (by linarith)
  exact h1a.trans (by simpa only [generalRate_def] using hlen)

/-- Part (b) of Theorem `thm:gaussian-minimax-rates` (`main.tex:405–408`): unknown `σ`, known
`ε₁, ε₂`. -/
theorem thm_gaussian_minimax_rates_b {n : ℕ} (hn : 1 ≤ n) {σ α ε₁ ε₂ : ℝ}
    (hσ : 0 < σ) (hα0 : 0 < α) (hα_lo : cUnivGeneral / (n * (1 - ε₁)) ≤ α) (hα1 : α ≤ 1 / 4)
    (hε : (ε₁, ε₂) ∈ epsSet n α) :
    ENNReal.ofReal ((1 / 80 : ℝ) * σ *
      (1 / Real.sqrt (n * (1 - ε₁)) +
        Real.log ((1 - ε₁) / (1 - ε₁ - ε₂)) /
          Real.sqrt (max 1 (Real.log (n * ε₂ ^ 2 / (1 - ε₁)))))) ≤
      minimaxLengthGaussian n α (ciClassGaussian n α (Set.Ioi 0) {(ε₁, ε₂)}) σ ε₁ ε₂ ∧
    minimaxLengthGaussian n α (ciClassGaussian n α (Set.Ioi 0) {(ε₁, ε₂)}) σ ε₁ ε₂ ≤
      ENNReal.ofReal (cUnknownSigma α * σ *
        (1 / Real.sqrt (n * (1 - ε₁)) +
          Real.log ((1 - ε₁) / (1 - ε₁ - ε₂)) /
            Real.sqrt (max 1 (Real.log (n * ε₂ ^ 2 / (1 - ε₁)))))) := by
  rw [mem_epsSet_iff] at hε
  rcases hε with ⟨h1, h2, h12⟩
  have hα_le1 : α ≤ 1 := hα1.trans (by norm_num)
  have h12_lt1 : ε₁ + ε₂ < 1 := eps_lt_one_of_epsSet hn hα0 hα_le1 h12
  have h12_2n := epsSet_le_epsPrime_two_sub hn hα0 hα_le1 h12
  refine ⟨known_eps_ci_lb hn hσ hσ h1 h2 h12_2n hα0 hα1, ?_⟩
  have hci := ciGeneral4_mem_ciClassGaussian hn hα0 hα_le1 h1 h2 h12
  have hrate_nn : 0 ≤ generalRate n ε₁ ε₂ := generalRate_nonneg h2 h12_lt1
  have hR_nn : 0 ≤ cUnknownSigma α * σ * generalRate n ε₁ ε₂ :=
    mul_nonneg (mul_nonneg (cUnknownSigma_pos α).le hσ.le) hrate_nn
  rw [← generalRate_def]
  refine minimaxLengthGaussian_le_of_ci hα0.le hα_le1 hR_nn hci fun θ M hM ↦ ?_
  simpa only [generalRate_def] using
    prop_unknown_sigma_2_b_explicit hn hσ hα0 hα_lo hα_le1 h1 h2 h12 θ hM

/-- Part (c) of Theorem `thm:gaussian-minimax-rates` (`main.tex:409–412`): known `σ`, unknown
`ε₁, ε₂`. -/
theorem thm_gaussian_minimax_rates_c :
    ∃ C > (0 : ℝ), ∀ {n : ℕ}, 1 ≤ n → ∀ {σ α ε₁ ε₂ : ℝ}, 0 < σ → C / n < α → α < 1 / 9 →
      (ε₁, ε₂) ∈ epsSet n α →
      minimaxLengthGaussian n α (ciClassGaussian n α {σ} (epsSet n α)) σ ε₁ ε₂ ≤
        ENNReal.ofReal (cWarmup α * σ *
          (1 / Real.sqrt n +
            Real.log (1 / (1 - ε₁ - ε₂)) /
              Real.sqrt (max 1 (Real.log (n * (ε₁ + ε₂) ^ 2))))) ∧
      ENNReal.ofReal ((1 / 500 : ℝ) * σ *
        (1 / Real.sqrt n +
          Real.log (1 / (1 - ε₁ - ε₂)) /
            Real.sqrt (max 1 (Real.log ((n : ℝ) * (ε₁ + ε₂) ^ 2))))) ≤
        minimaxLengthGaussian n α (ciClassGaussian n α {σ} (epsPrimeSet n)) σ ε₁ ε₂ := by
  obtain ⟨hcov, C, hC, hlen⟩ := prop_known_sigma_unknown_eps_general
  refine ⟨C, hC, fun {n} hn {σ α ε₁ ε₂} hσ hα_lo hα1 hε ↦ ?_⟩
  have hα0 : 0 < α := lt_of_lt_of_le (div_pos hC (by positivity)) hα_lo.le
  have hα_le1 : α ≤ 1 := hα1.le.trans (by norm_num)
  have hε_prime : (ε₁, ε₂) ∈ epsPrimeSet n := epsSet_subset_epsPrimeSet hn hα0 hα_le1 hε
  rw [mem_epsSet_iff] at hε
  rcases hε with ⟨h1, h2, h12⟩
  have h12_lt1 : ε₁ + ε₂ < 1 := eps_lt_one_of_epsSet hn hα0 hα_le1 h12
  have hci : ciWarmupInter n σ α ∈ ciClassGaussian n α {σ} (epsSet n α) := by
    rw [mem_ciClassGaussian_iff]
    rintro θ σ' rfl ε₁' ε₂' hε' M hM
    rw [mem_epsSet_iff] at hε'
    exact hcov hn hσ hα0 hα_le1 hε'.1 hε'.2.1 (epsSet_subset_logb_eight hα0 hε'.2.2) hM
  have hR_nn : 0 ≤ cWarmup α * σ *
      (1 / Real.sqrt n +
        Real.log (1 / (1 - ε₁ - ε₂)) / Real.sqrt (max 1 (Real.log (n * (ε₁ + ε₂) ^ 2)))) := by
    have hc := (zero_lt_one.trans_le (one_le_cWarmup α)).le
    have hlog := Real.log_nonneg ((one_le_div (by linarith)).mpr (by linarith) :
      1 ≤ 1 / (1 - ε₁ - ε₂))
    positivity
  refine ⟨minimaxLengthGaussian_le_of_ci hα0.le hα_le1 hR_nn hci fun θ M hM ↦ ?_,
    prop_unknown_eps_q_lb hn hσ hε_prime hα0 hα1⟩
  have h12_8 := epsSet_subset_logb_eight hα0 h12
  have h1a : ENNReal.ofReal (1 - α) ≤ ENNReal.ofReal (1 - α / 2) :=
    ENNReal.ofReal_le_ofReal (by linarith)
  exact h1a.trans (hlen hn hσ hα_lo.le hα_le1 h1 h2 h12_8 hM)

/-- Part (d) of Theorem `thm:gaussian-minimax-rates` (`main.tex:413–417`): unknown `σ, ε₁, ε₂`.
The upper bound holds across all `0 < σ ≤ σ_max`; the lower bound holds on `0 < σ < σ_max` with
`cAllUnknown σ σ_max` (and universal constant `1/48` on `0 < σ ≤ (9/11) σ_max`). -/
theorem thm_gaussian_minimax_rates_d :
    ∃ C > (0 : ℝ), ∃ C_d > (0 : ℝ), ∀ {n : ℕ}, 1 ≤ n → ∀ {σ σ_max α ε₁ ε₂ : ℝ},
      0 < σ → σ ≤ σ_max → C / n < α → α < 1 / 9 → (ε₁, ε₂) ∈ epsSet n α →
      minimaxLengthGaussian n α (ciClassGaussian n α (Set.Ioc 0 σ_max) (epsSet n α)) σ ε₁ ε₂ ≤
        ENNReal.ofReal (C_d * max 1 (Real.sqrt (Real.log (4 / α))) * σ_max *
          max (1 / Real.sqrt n + ε₁ + ε₂) (Real.sqrt (Real.log (1 / (1 - ε₁ - ε₂))) - 1)) ∧
      (σ < σ_max →
        ENNReal.ofReal (cAllUnknown σ σ_max * σ * max (1 / Real.sqrt n + ε₁ + ε₂)
          (Real.sqrt (Real.log (1 / (1 - ε₁ - ε₂))) - 1)) ≤
          minimaxLengthGaussian n α
            (ciClassGaussian n α (Set.Ioc 0 σ_max) (epsPrimeSet n)) σ ε₁ ε₂) := by
  obtain ⟨hcov, C, C', hC, hC', hlen⟩ := prop_all_unknown_ub
  refine ⟨C, hC, C', hC', fun {n} hn {σ σ_max α ε₁ ε₂} hσ hσ_max hα_lo hα1 hε ↦ ?_⟩
  have hα0 : 0 < α := lt_of_lt_of_le (div_pos hC (by positivity)) hα_lo.le
  have hα_le1 : α ≤ 1 := hα1.le.trans (by norm_num)
  have hε_prime : (ε₁, ε₂) ∈ epsPrimeSet n := epsSet_subset_epsPrimeSet hn hα0 hα_le1 hε
  rw [mem_epsSet_iff] at hε
  rcases hε with ⟨h1, h2, h12⟩
  have h12_8 := epsSet_subset_logb_eight hα0 h12
  have hσ_max_pos : 0 < σ_max := hσ.trans_le hσ_max
  constructor
  · let K := max 1 (Real.sqrt (Real.log (4 / α)))
    have hK1 : 1 ≤ K := le_max_left _ _
    have hci : ciWarmupInter n σ_max α ∈ ciClassGaussian n α (Set.Ioc 0 σ_max) (epsSet n α) := by
      rw [mem_ciClassGaussian_iff]
      rintro θ σ' hσ' ε₁' ε₂' hε' M hM
      rw [mem_epsSet_iff] at hε'
      exact hcov hn hσ'.1 hσ'.2 hα0 hα_le1 hε'.1 hε'.2.1 (epsSet_subset_logb_eight hα0 hε'.2.2) hM
    let rate := max (1 / Real.sqrt n + ε₁ + ε₂) (Real.sqrt (Real.log (1 / (1 - ε₁ - ε₂))) - 1)
    have hrate_nn : 0 ≤ rate := le_max_of_le_left (by positivity)
    have hCdK_pos : 0 < C' * K := mul_pos hC' (zero_lt_one.trans_le hK1)
    refine minimaxLengthGaussian_le_of_ci hα0.le hα_le1
      (mul_nonneg (mul_nonneg hCdK_pos.le hσ_max_pos.le) hrate_nn) hci fun θ M hM ↦ ?_
    have h1a : ENNReal.ofReal (1 - α) ≤ ENNReal.ofReal (1 - α / 2) :=
      ENNReal.ofReal_le_ofReal (by linarith)
    refine h1a.trans ((hlen hn hσ hσ_max hα_lo.le hα_le1 h1 h2 h12_8 hM).trans (measure_mono ?_))
    intro z hz
    refine hz.trans (ENNReal.ofReal_le_ofReal ?_)
    have hsq_le : Real.sqrt (Real.log (4 / α) / n) + ε₁ + ε₂ ≤ K * (1 / Real.sqrt n + ε₁ + ε₂) := by
      have hlog_eq : Real.sqrt (Real.log (4 / α) / n) =
          Real.sqrt (Real.log (4 / α)) * (1 / Real.sqrt n) := by
        rw [Real.sqrt_div (Real.log_nonneg (by rw [one_le_div hα0]; linarith)), div_eq_mul_one_div]
      have h1_term : Real.sqrt (Real.log (4 / α)) * (1 / Real.sqrt n) ≤ K * (1 / Real.sqrt n) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      have h2_term : ε₁ + ε₂ ≤ K * (ε₁ + ε₂) := le_mul_of_one_le_left (add_nonneg h1 h2) hK1
      linarith
    have hmax_le : max (Real.sqrt (Real.log (4 / α) / n) + ε₁ + ε₂)
        (Real.sqrt (Real.log (1 / (1 - ε₁ - ε₂))) - 1) ≤ K * rate := by
      refine max_le ?_ ?_
      · exact hsq_le.trans (by
          calc K * (1 / Real.sqrt n + ε₁ + ε₂) ≤ K * rate :=
              mul_le_mul_of_nonneg_left (le_max_left _ _) (zero_le_one.trans hK1))
      · exact (le_mul_of_one_le_left hrate_nn hK1).trans' (le_max_right _ _)
    calc C' * σ_max * max (Real.sqrt (Real.log (4 / α) / n) + ε₁ + ε₂)
          (Real.sqrt (Real.log (1 / (1 - ε₁ - ε₂))) - 1)
        ≤ C' * σ_max * (K * rate) := mul_le_mul_of_nonneg_left hmax_le (by positivity)
      _ = C' * K * σ_max * rate := by ring
  · intro hσ_lt
    exact prop_all_unknown_lb hn hσ hσ_lt hε_prime hα0 hα1

/-- Combined Theorem `thm:gaussian-minimax-rates` (`main.tex:397–419`). -/
theorem thm_gaussian_minimax_rates :
    ∃ C > (0 : ℝ), ∃ C_d > (0 : ℝ),
      (∀ {n : ℕ}, 1 ≤ n → ∀ {σ α ε₁ ε₂ : ℝ}, 0 < σ → 0 < α → C / (n * (1 - ε₁)) ≤ α → α ≤ 1 / 4 →
        (ε₁, ε₂) ∈ epsSet n α →
        ENNReal.ofReal ((1 / 80 : ℝ) * σ * generalRate n ε₁ ε₂) ≤
          minimaxLengthGaussian n α (ciClassGaussian n α {σ} {(ε₁, ε₂)}) σ ε₁ ε₂ ∧
        minimaxLengthGaussian n α (ciClassGaussian n α {σ} {(ε₁, ε₂)}) σ ε₁ ε₂ ≤
          ENNReal.ofReal (cGeneral α * σ * generalRate n ε₁ ε₂)) ∧
      (∀ {n : ℕ}, 1 ≤ n → ∀ {σ α ε₁ ε₂ : ℝ}, 0 < σ → 0 < α → C / (n * (1 - ε₁)) ≤ α → α ≤ 1 / 4 →
        (ε₁, ε₂) ∈ epsSet n α →
        ENNReal.ofReal ((1 / 80 : ℝ) * σ * generalRate n ε₁ ε₂) ≤
          minimaxLengthGaussian n α (ciClassGaussian n α (Set.Ioi 0) {(ε₁, ε₂)}) σ ε₁ ε₂ ∧
        minimaxLengthGaussian n α (ciClassGaussian n α (Set.Ioi 0) {(ε₁, ε₂)}) σ ε₁ ε₂ ≤
          ENNReal.ofReal (cUnknownSigma α * σ * generalRate n ε₁ ε₂)) ∧
      (∀ {n : ℕ}, 1 ≤ n → ∀ {σ α ε₁ ε₂ : ℝ}, 0 < σ → C / n < α → α < 1 / 9 →
        (ε₁, ε₂) ∈ epsSet n α →
        minimaxLengthGaussian n α (ciClassGaussian n α {σ} (epsSet n α)) σ ε₁ ε₂ ≤
          ENNReal.ofReal (cWarmup α * σ *
            (1 / Real.sqrt n +
              Real.log (1 / (1 - ε₁ - ε₂)) /
                Real.sqrt (max 1 (Real.log (n * (ε₁ + ε₂) ^ 2))))) ∧
        ENNReal.ofReal ((1 / 500 : ℝ) * σ *
          (1 / Real.sqrt n +
            Real.log (1 / (1 - ε₁ - ε₂)) /
              Real.sqrt (max 1 (Real.log ((n : ℝ) * (ε₁ + ε₂) ^ 2))))) ≤
          minimaxLengthGaussian n α (ciClassGaussian n α {σ} (epsPrimeSet n)) σ ε₁ ε₂) ∧
      (∀ {n : ℕ}, 1 ≤ n → ∀ {σ σ_max α ε₁ ε₂ : ℝ}, 0 < σ → σ ≤ σ_max → C / n < α → α < 1 / 9 →
        (ε₁, ε₂) ∈ epsSet n α →
        minimaxLengthGaussian n α (ciClassGaussian n α (Set.Ioc 0 σ_max) (epsSet n α)) σ ε₁ ε₂ ≤
          ENNReal.ofReal (C_d * max 1 (Real.sqrt (Real.log (4 / α))) * σ_max *
            max (1 / Real.sqrt n + ε₁ + ε₂) (Real.sqrt (Real.log (1 / (1 - ε₁ - ε₂))) - 1)) ∧
        (σ < σ_max →
          ENNReal.ofReal (cAllUnknown σ σ_max * σ * max (1 / Real.sqrt n + ε₁ + ε₂)
            (Real.sqrt (Real.log (1 / (1 - ε₁ - ε₂))) - 1)) ≤
            minimaxLengthGaussian n α
              (ciClassGaussian n α (Set.Ioc 0 σ_max) (epsPrimeSet n)) σ ε₁ ε₂)) := by
  obtain ⟨Cc, hCc, hc⟩ := thm_gaussian_minimax_rates_c
  obtain ⟨Cd, hCd, C_d, hC_d, hd⟩ := thm_gaussian_minimax_rates_d
  let C := max cUnivGeneral (max Cc Cd)
  have hC : 0 < C := lt_of_lt_of_le cUnivGeneral_pos (le_max_left _ _)
  refine ⟨C, hC, C_d, hC_d, ?_, ?_, ?_, ?_⟩
  · intro n hn σ α ε₁ ε₂ hσ hα0 hα_lo hα1 hε
    have h12_lt1 := eps_lt_one_of_epsSet hn hα0 (hα1.trans (by norm_num)) (mem_epsSet_iff.mp hε).2.2
    have hε₁_lt1 : ε₁ < 1 := by linarith [(mem_epsSet_iff.mp hε).2.1]
    have hlo' : cUnivGeneral / (n * (1 - ε₁)) ≤ α :=
      (div_le_div_of_nonneg_right (le_max_left _ _)
        (mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr hε₁_lt1.le))).trans hα_lo
    simpa only [← generalRate_def] using thm_gaussian_minimax_rates_a hn hσ hα0 hlo' hα1 hε
  · intro n hn σ α ε₁ ε₂ hσ hα0 hα_lo hα1 hε
    have h12_lt1 := eps_lt_one_of_epsSet hn hα0 (hα1.trans (by norm_num)) (mem_epsSet_iff.mp hε).2.2
    have hε₁_lt1 : ε₁ < 1 := by linarith [(mem_epsSet_iff.mp hε).2.1]
    have hlo' : cUnivGeneral / (n * (1 - ε₁)) ≤ α :=
      (div_le_div_of_nonneg_right (le_max_left _ _)
        (mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr hε₁_lt1.le))).trans hα_lo
    simpa only [← generalRate_def] using thm_gaussian_minimax_rates_b hn hσ hα0 hlo' hα1 hε
  · intro n hn σ α ε₁ ε₂ hσ hα_lo hα1 hε
    have hlo' : Cc / n < α :=
      lt_of_le_of_lt (div_le_div_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
        (Nat.cast_nonneg n)) hα_lo
    exact hc hn hσ hlo' hα1 hε
  · intro n hn σ σ_max α ε₁ ε₂ hσ hσ_max hα_lo hα1 hε
    have hlo' : Cd / n < α :=
      lt_of_le_of_lt (div_le_div_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
        (Nat.cast_nonneg n)) hα_lo
    exact hd hn hσ hσ_max hlo' hα1 hε

end GaussianMinimaxRates

end Papers.arxiv_2609_28336
