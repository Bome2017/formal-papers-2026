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

public import Papers.arxiv_2609_28336.NonparametricSymmetric
public import Papers.arxiv_2609_28336.NonparametricTailLower
public import Papers.arxiv_2609_28336.NonparametricTailUpper

import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2609_28336.Basic
import Papers.arxiv_2609_28336.ConfidenceIntervals
import Papers.arxiv_2609_28336.NonparametricClasses
import Papers.arxiv_2609_28336.PhatConcentration
import Papers.arxiv_2609_28336.SampleStats

/-!
# Nonparametric Minimax Rates and Symmetric–Finite-Variance Intersection

This module assembles Section 3 (`thm:nonparametric-minimax-rates`, `main.tex:592–609`, and the
symmetric–finite-variance intersection interval of Section 3.2, `main.tex:724–731`) of Ma, Verchand,
Gao, and Samworth (`arXiv:2609.28336v1`):

- `minimaxLengthNonparam_le_of_ci`: generic bridge from a uniform high-probability length bound for
  some `ci ∈ C` to `minimaxLengthNonparam n α PSet C ε₁ ε₂ ≤ ENNReal.ofReal R`.
- `thm_nonparametric_minimax_rates_a`, `thm_nonparametric_minimax_rates_b`,
  `thm_nonparametric_minimax_rates_c`, and unified `thm_nonparametric_minimax_rates`: parts (a)–(c)
  of Theorem `thm:nonparametric-minimax-rates` under the repaired contamination condition
  `ε₁ + ε₂ ≤ 1 - 27 * Real.log (12 / α) / n`.
- `ciFV_half_alpha_length`: length guarantee for `ciFV n σ_max (α / 2)` under
  `ε₁ + ε₂ ≤ 1 - 27 * Real.log (12 / α) / n` (rather than `log (24 / α)`).
- `ciSym_inter_ciFV_coverage`, `ciSym_inter_ciFV_length`, `ciSym_inter_ciFV`: uniform
  `(1 - α)`-coverage and two-regime `(1 - α / 2)`-length bounds for
  `(ciSym n (α / 2)).inter (ciFV n σ_max (α / 2))`.
- `gaussianPDFReal_pSymDensity_and_pFv`: non-vacuity witness showing every nondegenerate Gaussian
  density `N(θ, σ^2)` (`0 < σ ≤ σ_max`) lies in both `pSymDensity θ` and `pFv θ σ_max`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2609_28336

section NonparametricMinimaxRates

/-- Generic bridge from an explicit confidence interval `ci ∈ C` achieving length `≤ R` with
probability at least `1 - α` across all `P ∈ PSet` and `M ∈ realisableModel P ε₁ ε₂` to
`minimaxLengthNonparam n α PSet C ε₁ ε₂ ≤ ENNReal.ofReal R`. -/
lemma minimaxLengthNonparam_le_of_ci {n : ℕ} {α : ℝ} {PSet : Set (Measure ℝ)}
    {C : Set (ConfidenceInterval n)} {ε₁ ε₂ R : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hR : 0 ≤ R)
    {ci : ConfidenceInterval n} (hci : ci ∈ C)
    (hlen : ∀ P ∈ PSet, IsProbabilityMeasure P → ∀ M ∈ realisableModel P ε₁ ε₂,
      ENNReal.ofReal (1 - α) ≤
        (Measure.pi fun _ : Fin n ↦ M) {z | ci.length z ≤ ENNReal.ofReal R}) :
    minimaxLengthNonparam n α PSet C ε₁ ε₂ ≤ ENNReal.ofReal R := by
  rw [minimaxLengthNonparam_def]
  have hr_mem : ∀ r : ℝ, R < r →
      (⨅ ci' ∈ C, ⨆ P ∈ PSet, ⨆ (_ : IsProbabilityMeasure P),
        ⨆ M ∈ realisableModel P ε₁ ε₂,
          (Measure.pi fun _ : Fin n ↦ M) {z | ENNReal.ofReal r ≤ ci'.length z}) ≤
      ENNReal.ofReal α := by
    intro r hr
    refine iInf₂_le_of_le ci hci (iSup₂_le fun P hP ↦ iSup_le fun hPprob ↦
      iSup₂_le fun M hM ↦ ?_)
    have : IsProbabilityMeasure P := hPprob
    have : IsProbabilityMeasure M := realisableModel.isProbabilityMeasure hM
    let μ : Measure (Fin n → RStar) := Measure.pi fun _ : Fin n ↦ M
    have hcov := hlen P hP hPprob M hM
    have hsub : {z : Fin n → RStar | ENNReal.ofReal r ≤ ci.length z} ⊆
        {z : Fin n → RStar | ci.length z ≤ ENNReal.ofReal R}ᶜ := fun z hz hle ↦ by
      have hlt : ENNReal.ofReal R < ENNReal.ofReal r :=
        (ENNReal.ofReal_lt_ofReal_iff (hR.trans_lt hr)).mpr hr
      exact not_lt_of_ge (hle.trans' hz) hlt
    have hmeas : MeasurableSet {z : Fin n → RStar | ci.length z ≤ ENNReal.ofReal R} :=
      ci.measurable_length measurableSet_Iic
    have hcompl :
        μ {z : Fin n → RStar | ci.length z ≤ ENNReal.ofReal R}ᶜ ≤ ENNReal.ofReal α := by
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
        (⨅ ci' ∈ C, ⨆ P ∈ PSet, ⨆ (_ : IsProbabilityMeasure P),
          ⨆ M ∈ realisableModel P ε₁ ε₂,
            (Measure.pi fun _ : Fin n ↦ M) {z | ENNReal.ofReal r ≤ ci'.length z}) ≤
        ENNReal.ofReal α}, ENNReal.ofReal r) ≤ ENNReal.ofReal (R + (ε : ℝ)) :=
    iInf₂_le (R + (ε : ℝ)) ⟨hrpos, hr_mem (R + (ε : ℝ)) (by linarith [NNReal.coe_pos.mpr hε])⟩
  refine hmem.trans ?_
  rw [ENNReal.ofReal_add hR (NNReal.coe_nonneg ε), ENNReal.ofReal_coe_nnreal]

private lemma eps_le_of_log_12_to_4 {n : ℕ} {α ε₁ ε₂ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (h12 : ε₁ + ε₂ ≤ 1 - 27 * Real.log (12 / α) / n) :
    ε₁ + ε₂ ≤ 1 - 8 * Real.log (4 / α) / n := by
  have hlog : Real.log (4 / α) ≤ Real.log (12 / α) :=
    Real.log_le_log (by positivity) (by gcongr; norm_num)
  have hlog4_nn : 0 ≤ Real.log (4 / α) := Real.log_nonneg (by rw [le_div_iff₀ hα0]; linarith)
  have hdiv : 8 * Real.log (4 / α) / n ≤ 27 * Real.log (12 / α) / n :=
    div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg n)
  linarith

private lemma eps_le_of_log_12_to_6 {n : ℕ} {α ε₁ ε₂ : ℝ} (hα0 : 0 < α)
    (h12 : ε₁ + ε₂ ≤ 1 - 27 * Real.log (12 / α) / n) :
    ε₁ + ε₂ ≤ 1 - 27 * Real.log (6 / α) / n := by
  have hlog : Real.log (6 / α) ≤ Real.log (12 / α) :=
    Real.log_le_log (by positivity) (by gcongr; norm_num)
  have hdiv : 27 * Real.log (6 / α) / n ≤ 27 * Real.log (12 / α) / n :=
    div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg n)
  linarith

private lemma eps_sum_lt_one_of_log_12 {n : ℕ} (hn : 1 ≤ n) {α ε₁ ε₂ : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1) (h12 : ε₁ + ε₂ ≤ 1 - 27 * Real.log (12 / α) / n) :
    ε₁ + ε₂ < 1 := by
  have hL : 0 < Real.log (12 / α) := Real.log_pos (by rw [lt_div_iff₀ hα0]; linarith)
  have hn_pos : (0 : ℝ) < n := by positivity
  have hpos : 0 < 27 * Real.log (12 / α) / n := by positivity
  linarith

private lemma half_add_le_max (x y : ℝ) : (x + y) / 2 ≤ max x y := by
  linarith [le_max_left x y, le_max_right x y]

/-- Part (a) of Theorem `thm:nonparametric-minimax-rates` (`main.tex:596–599`, bounded random
variables): minimax length rate over `pBdAll a b` under the repaired contamination condition
`ε₁ + ε₂ ≤ 1 - 27 * Real.log (12 / α) / n`. -/
theorem thm_nonparametric_minimax_rates_a {α : ℝ} (hα0 : 0 < α) (hα14 : α ≤ 1 / 4) :
    ∃ C > (0 : ℝ), ∀ {n : ℕ}, 1 ≤ n → ∀ {a b ε₁ ε₂ : ℝ}, a < b →
      (ε₁, ε₂) ∈ epsFull →
      ε₁ + ε₂ ≤ 1 - 27 * Real.log (12 / α) / n →
      ENNReal.ofReal ((1 / 20 : ℝ) * (b - a) * (1 / Real.sqrt n + (ε₁ + ε₂))) ≤
        minimaxLengthNonparam n α (pBdAll a b)
          (ciClassNonparam n α (pBdAll a b) epsFull) ε₁ ε₂ ∧
      minimaxLengthNonparam n α (pBdAll a b)
        (ciClassNonparam n α (pBdAll a b) epsFull) ε₁ ε₂ ≤
        ENNReal.ofReal (C * (b - a) * (1 / Real.sqrt n + (ε₁ + ε₂))) := by
  have hα1 : α ≤ 1 := hα14.trans (by norm_num)
  obtain ⟨C, hC, hlen⟩ := prop_bounded_CI_length hα0 hα1
  refine ⟨C, hC, fun {n} hn {a b ε₁ ε₂} hab hε hε_le ↦ ?_⟩
  have hε' := mem_epsFull_iff.mp hε
  have hε_nn : 0 ≤ ε₁ + ε₂ := add_nonneg hε'.1 hε'.2.1
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  refine ⟨?_, ?_⟩
  · have hlb := prop_bounded_lb hn hab hε hα0 hα14
    refine (ENNReal.ofReal_le_ofReal ?_).trans hlb
    have hprod_nn : 0 ≤ (b - a) * (ε₁ + ε₂) := mul_nonneg hba_pos.le hε_nn
    have h1 : (1 / 20 : ℝ) * (b - a) * (1 / Real.sqrt n + (ε₁ + ε₂)) ≤
        (((1 / 10 : ℝ) * (b - a) / Real.sqrt n) + (b - a) * (ε₁ + ε₂)) / 2 := by
      have heq : (1 / 20 : ℝ) * (b - a) * (1 / Real.sqrt n + (ε₁ + ε₂)) =
          (((1 / 10 : ℝ) * (b - a) / Real.sqrt n) + (1 / 10 : ℝ) * ((b - a) * (ε₁ + ε₂))) / 2 := by
        ring
      rw [heq]
      linarith
    exact h1.trans (half_add_le_max _ _)
  · have hci := ciBD_mem_ciClassNonparam hn hab.le hα0 hα1
    have h8 := eps_le_of_log_12_to_4 hα0 hα1 hε_le
    have hR_nn : 0 ≤ C * (b - a) * (1 / Real.sqrt n + (ε₁ + ε₂)) := by positivity
    refine minimaxLengthNonparam_le_of_ci hα0.le hα1 hR_nn hci fun P hP _ M hM ↦ ?_
    rw [mem_pBdAll_iff] at hP
    rcases hP with ⟨θ, -, hPθ⟩
    have h1a : ENNReal.ofReal (1 - α) ≤ ENNReal.ofReal (1 - α / 2) :=
      ENNReal.ofReal_le_ofReal (by linarith)
    have hlen' := hlen hn hab.le hε h8 hPθ hM
    rw [add_assoc] at hlen'
    exact h1a.trans hlen'

/-- Part (b) of Theorem `thm:nonparametric-minimax-rates` (`main.tex:600–603`, sub-Gaussian random
variables): minimax length rate over `pSgAll σ_max` under the repaired contamination condition
`ε₁ + ε₂ ≤ 1 - 27 * Real.log (12 / α) / n`. -/
theorem thm_nonparametric_minimax_rates_b :
    ∃ c > (0 : ℝ), ∀ {α : ℝ}, 0 < α → α ≤ 1 / 4 → ∃ C > (0 : ℝ),
      ∀ {n : ℕ}, 1 ≤ n → 6 * Real.exp (-c * n) ≤ α →
      ∀ {σ_max ε₁ ε₂ : ℝ}, 0 < σ_max → (ε₁, ε₂) ∈ epsFull →
      ε₁ + ε₂ ≤ 1 - 27 * Real.log (12 / α) / n →
      ENNReal.ofReal ((1 / 64 : ℝ) * σ_max *
        (1 / Real.sqrt n + min (Real.sqrt (Real.log (1 / (1 - (ε₁ + ε₂)))))
          (((ε₁ + ε₂) / (1 - (ε₁ + ε₂))) * Real.sqrt (Real.log (1 / (ε₁ + ε₂)))))) ≤
        minimaxLengthNonparam n α (pSgAll σ_max)
          (ciClassNonparam n α (pSgAll σ_max) epsFull) ε₁ ε₂ ∧
      minimaxLengthNonparam n α (pSgAll σ_max)
        (ciClassNonparam n α (pSgAll σ_max) epsFull) ε₁ ε₂ ≤
        ENNReal.ofReal (C * σ_max *
          (1 / Real.sqrt n + min (Real.sqrt (Real.log (1 / (1 - (ε₁ + ε₂)))))
            (((ε₁ + ε₂) / (1 - (ε₁ + ε₂))) * Real.sqrt (Real.log (1 / (ε₁ + ε₂)))))) := by
  obtain ⟨c, hc, hfn⟩ := prop_sub_gaussian_CI_length
  refine ⟨c, hc, fun {α} hα0 hα14 ↦ ?_⟩
  have hα1 : α ≤ 1 := hα14.trans (by norm_num)
  obtain ⟨C, hC, hlen⟩ := hfn hα0 hα1
  refine ⟨C, hC, fun {n} hn hα_exp {σ_max ε₁ ε₂} hσ_max hε hε_le ↦ ?_⟩
  have hε' := mem_epsFull_iff.mp hε
  have hε_nn : 0 ≤ ε₁ + ε₂ := add_nonneg hε'.1 hε'.2.1
  have h1e_pos : 0 < 1 - (ε₁ + ε₂) :=
    sub_pos.mpr (eps_sum_lt_one_of_log_12 hn hα0 hα1 hε_le)
  let B : ℝ := min (Real.sqrt (Real.log (1 / (1 - (ε₁ + ε₂)))))
    (((ε₁ + ε₂) / (1 - (ε₁ + ε₂))) * Real.sqrt (Real.log (1 / (ε₁ + ε₂))))
  have hB_nn : 0 ≤ B := le_min (Real.sqrt_nonneg _) (by positivity)
  refine ⟨?_, ?_⟩
  · have hlb := prop_sub_gaussian_lb hn hσ_max hε (eps_sum_lt_one_of_log_12 hn hα0 hα1 hε_le)
      hα0 hα14
    refine (ENNReal.ofReal_le_ofReal ?_).trans hlb
    have h1e_eq : 1 - ε₁ - ε₂ = 1 - (ε₁ + ε₂) := by ring
    have hprod_nn : 0 ≤ σ_max * B := mul_nonneg hσ_max.le hB_nn
    have h1 : (1 / 64 : ℝ) * σ_max * (1 / Real.sqrt n + B) ≤
        (((1 / 32 : ℝ) * σ_max / Real.sqrt n) + σ_max * B) / 2 := by
      have heq : (1 / 64 : ℝ) * σ_max * (1 / Real.sqrt n + B) =
          (((1 / 32 : ℝ) * σ_max / Real.sqrt n) + (1 / 32 : ℝ) * (σ_max * B)) / 2 := by
        ring
      rw [heq]
      linarith
    simpa only [B, h1e_eq] using h1.trans (half_add_le_max _ _)
  · have hci := ciSG_mem_ciClassNonparam hn hσ_max hα0 hα1
    have h6 := eps_le_of_log_12_to_6 hα0 hε_le
    have hR_nn : 0 ≤ C * σ_max * (1 / Real.sqrt n + B) := by positivity
    refine minimaxLengthNonparam_le_of_ci hα0.le hα1 hR_nn hci fun P hP _ M hM ↦ ?_
    rw [mem_pSgAll_iff] at hP
    rcases hP with ⟨θ, hPθ⟩
    have h1a : ENNReal.ofReal (1 - α) ≤ ENNReal.ofReal (1 - α / 2) :=
      ENNReal.ofReal_le_ofReal (by linarith)
    exact h1a.trans (hlen hn hα_exp hε h6 hσ_max le_rfl hPθ hM)

/-- Part (c) of Theorem `thm:nonparametric-minimax-rates` (`main.tex:604–607`, finite-variance
random variables): minimax length rate over `pFvAll σ_max` under the repaired contamination
condition `ε₁ + ε₂ ≤ 1 - 27 * Real.log (12 / α) / n`. -/
theorem thm_nonparametric_minimax_rates_c {α : ℝ} (hα0 : 0 < α) (hα14 : α ≤ 1 / 4) :
    ∃ C > (0 : ℝ), ∀ {n : ℕ}, 1 ≤ n → ∀ {σ_max ε₁ ε₂ : ℝ}, 0 < σ_max →
      (ε₁, ε₂) ∈ epsFull →
      ε₁ + ε₂ ≤ 1 - 27 * Real.log (12 / α) / n →
      ENNReal.ofReal ((1 / 64 : ℝ) * σ_max *
        (1 / Real.sqrt n + Real.sqrt ((ε₁ + ε₂) / (1 - (ε₁ + ε₂))))) ≤
        minimaxLengthNonparam n α (pFvAll σ_max)
          (ciClassNonparam n α (pFvAll σ_max) epsFull) ε₁ ε₂ ∧
      minimaxLengthNonparam n α (pFvAll σ_max)
        (ciClassNonparam n α (pFvAll σ_max) epsFull) ε₁ ε₂ ≤
        ENNReal.ofReal (C * σ_max *
          (1 / Real.sqrt n + Real.sqrt ((ε₁ + ε₂) / (1 - (ε₁ + ε₂))))) := by
  have hα1 : α ≤ 1 := hα14.trans (by norm_num)
  obtain ⟨C, hC, hlen⟩ := prop_finite_variance_CI_length hα0 hα1
  refine ⟨C, hC, fun {n} hn {σ_max ε₁ ε₂} hσ_max hε hε_le ↦ ?_⟩
  refine ⟨?_, ?_⟩
  · have hlb := prop_finite_variance_lb_pFv hn hσ_max hε
      (eps_sum_lt_one_of_log_12 hn hα0 hα1 hε_le) hα0 hα14
    refine (ENNReal.ofReal_le_ofReal ?_).trans hlb
    have h1e_eq : 1 - ε₁ - ε₂ = 1 - (ε₁ + ε₂) := by ring
    let B : ℝ := σ_max * Real.sqrt ((ε₁ + ε₂) / (1 - (ε₁ + ε₂)))
    have hB_nn : 0 ≤ B := by positivity
    have h1 : (1 / 64 : ℝ) * σ_max *
        (1 / Real.sqrt n + Real.sqrt ((ε₁ + ε₂) / (1 - (ε₁ + ε₂)))) ≤
        (((1 / 32 : ℝ) * σ_max / Real.sqrt n) + B) / 2 := by
      have heq : (1 / 64 : ℝ) * σ_max *
          (1 / Real.sqrt n + Real.sqrt ((ε₁ + ε₂) / (1 - (ε₁ + ε₂)))) =
          (((1 / 32 : ℝ) * σ_max / Real.sqrt n) + (1 / 32 : ℝ) * B) / 2 := by
        dsimp [B]; ring
      rw [heq]
      linarith
    simpa only [B, h1e_eq] using h1.trans (half_add_le_max _ _)
  · have hci := ciFV_mem_ciClassNonparam hn hσ_max hα0 hα1
    have hR_nn : 0 ≤ C * σ_max * (1 / Real.sqrt n + Real.sqrt ((ε₁ + ε₂) / (1 - (ε₁ + ε₂)))) := by
      positivity
    refine minimaxLengthNonparam_le_of_ci hα0.le hα1 hR_nn hci fun P hP _ M hM ↦ ?_
    rw [mem_pFvAll_iff] at hP
    rcases hP with ⟨θ, hPθ⟩
    have h1a : ENNReal.ofReal (1 - α) ≤ ENNReal.ofReal (1 - α / 2) :=
      ENNReal.ofReal_le_ofReal (by linarith)
    exact h1a.trans (hlen hn hε hε_le hσ_max.le le_rfl hσ_max hPθ hM)

/-- Unified Theorem `thm:nonparametric-minimax-rates` (`main.tex:592–609`): minimax confidence
interval length rates for bounded, sub-Gaussian, and finite-variance base classes under the
repaired contamination condition `ε₁ + ε₂ ≤ 1 - 27 * Real.log (12 / α) / n`. -/
theorem thm_nonparametric_minimax_rates :
    ∃ c > (0 : ℝ), ∀ {α : ℝ}, 0 < α → α ≤ 1 / 4 → ∃ C > (0 : ℝ),
      (∀ {n : ℕ}, 1 ≤ n → ∀ {a b ε₁ ε₂ : ℝ}, a < b → (ε₁, ε₂) ∈ epsFull →
        ε₁ + ε₂ ≤ 1 - 27 * Real.log (12 / α) / n →
        ENNReal.ofReal ((1 / 20 : ℝ) * (b - a) * (1 / Real.sqrt n + (ε₁ + ε₂))) ≤
          minimaxLengthNonparam n α (pBdAll a b)
            (ciClassNonparam n α (pBdAll a b) epsFull) ε₁ ε₂ ∧
        minimaxLengthNonparam n α (pBdAll a b)
          (ciClassNonparam n α (pBdAll a b) epsFull) ε₁ ε₂ ≤
          ENNReal.ofReal (C * (b - a) * (1 / Real.sqrt n + (ε₁ + ε₂)))) ∧
      (∀ {n : ℕ}, 1 ≤ n → 6 * Real.exp (-c * n) ≤ α →
        ∀ {σ_max ε₁ ε₂ : ℝ}, 0 < σ_max → (ε₁, ε₂) ∈ epsFull →
        ε₁ + ε₂ ≤ 1 - 27 * Real.log (12 / α) / n →
        ENNReal.ofReal ((1 / 64 : ℝ) * σ_max *
          (1 / Real.sqrt n + min (Real.sqrt (Real.log (1 / (1 - (ε₁ + ε₂)))))
            (((ε₁ + ε₂) / (1 - (ε₁ + ε₂))) * Real.sqrt (Real.log (1 / (ε₁ + ε₂)))))) ≤
          minimaxLengthNonparam n α (pSgAll σ_max)
            (ciClassNonparam n α (pSgAll σ_max) epsFull) ε₁ ε₂ ∧
        minimaxLengthNonparam n α (pSgAll σ_max)
          (ciClassNonparam n α (pSgAll σ_max) epsFull) ε₁ ε₂ ≤
          ENNReal.ofReal (C * σ_max *
            (1 / Real.sqrt n + min (Real.sqrt (Real.log (1 / (1 - (ε₁ + ε₂)))))
              (((ε₁ + ε₂) / (1 - (ε₁ + ε₂))) *
                Real.sqrt (Real.log (1 / (ε₁ + ε₂))))))) ∧
      (∀ {n : ℕ}, 1 ≤ n → ∀ {σ_max ε₁ ε₂ : ℝ}, 0 < σ_max → (ε₁, ε₂) ∈ epsFull →
        ε₁ + ε₂ ≤ 1 - 27 * Real.log (12 / α) / n →
        ENNReal.ofReal ((1 / 64 : ℝ) * σ_max *
          (1 / Real.sqrt n + Real.sqrt ((ε₁ + ε₂) / (1 - (ε₁ + ε₂))))) ≤
          minimaxLengthNonparam n α (pFvAll σ_max)
            (ciClassNonparam n α (pFvAll σ_max) epsFull) ε₁ ε₂ ∧
        minimaxLengthNonparam n α (pFvAll σ_max)
          (ciClassNonparam n α (pFvAll σ_max) epsFull) ε₁ ε₂ ≤
          ENNReal.ofReal (C * σ_max *
            (1 / Real.sqrt n + Real.sqrt ((ε₁ + ε₂) / (1 - (ε₁ + ε₂)))))) := by
  obtain ⟨c, hc, hb⟩ := thm_nonparametric_minimax_rates_b
  refine ⟨c, hc, fun {α} hα0 hα14 ↦ ?_⟩
  obtain ⟨Ca, hCa, ha⟩ := thm_nonparametric_minimax_rates_a hα0 hα14
  obtain ⟨Cb, hCb, hb'⟩ := hb hα0 hα14
  obtain ⟨Cc, hCc, hc'⟩ := thm_nonparametric_minimax_rates_c hα0 hα14
  refine ⟨max Ca (max Cb Cc), lt_of_lt_of_le hCa (le_max_left _ _), ?_, ?_, ?_⟩
  · intro n hn a b ε₁ ε₂ hab hε hε_le
    obtain ⟨hlo, hhi⟩ := ha hn hab hε hε_le
    refine ⟨hlo, hhi.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    have hCa_le : Ca ≤ max Ca (max Cb Cc) := le_max_left _ _
    have hnn : 0 ≤ (b - a) * (1 / Real.sqrt n + (ε₁ + ε₂)) := by
      have hε' := mem_epsFull_iff.mp hε
      have : 0 ≤ b - a := (sub_pos.mpr hab).le
      have : 0 ≤ ε₁ + ε₂ := add_nonneg hε'.1 hε'.2.1
      positivity
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right hCa_le hnn
  · intro n hn hα_exp σ_max ε₁ ε₂ hσ_max hε hε_le
    obtain ⟨hlo, hhi⟩ := hb' hn hα_exp hσ_max hε hε_le
    refine ⟨hlo, hhi.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    have hCb_le : Cb ≤ max Ca (max Cb Cc) := (le_max_left _ _).trans (le_max_right _ _)
    have h1e_pos : 0 < 1 - (ε₁ + ε₂) :=
      sub_pos.mpr (eps_sum_lt_one_of_log_12 hn hα0 (hα14.trans (by norm_num)) hε_le)
    have hε_nn : 0 ≤ ε₁ + ε₂ := by
      have hε' := mem_epsFull_iff.mp hε; exact add_nonneg hε'.1 hε'.2.1
    have hB_nn : 0 ≤ min (Real.sqrt (Real.log (1 / (1 - (ε₁ + ε₂)))))
        (((ε₁ + ε₂) / (1 - (ε₁ + ε₂))) * Real.sqrt (Real.log (1 / (ε₁ + ε₂)))) :=
      le_min (Real.sqrt_nonneg _) (by positivity)
    have hnn : 0 ≤ σ_max * (1 / Real.sqrt n + min (Real.sqrt (Real.log (1 / (1 - (ε₁ + ε₂)))))
        (((ε₁ + ε₂) / (1 - (ε₁ + ε₂))) * Real.sqrt (Real.log (1 / (ε₁ + ε₂))))) := by
      positivity
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right hCb_le hnn
  · intro n hn σ_max ε₁ ε₂ hσ_max hε hε_le
    obtain ⟨hlo, hhi⟩ := hc' hn hσ_max hε hε_le
    refine ⟨hlo, hhi.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    have hCc_le : Cc ≤ max Ca (max Cb Cc) := (le_max_right _ _).trans (le_max_right _ _)
    have hnn : 0 ≤ σ_max * (1 / Real.sqrt n + Real.sqrt ((ε₁ + ε₂) / (1 - (ε₁ + ε₂)))) := by
      positivity
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right hCc_le hnn

end NonparametricMinimaxRates

section SymFVIntersection

/-- Length bound for `ciFV n σ_max (α / 2)` under the exact contamination condition
`ε₁ + ε₂ ≤ 1 - 27 * Real.log (12 / α) / n` (rather than `27 * Real.log (24 / α) / n`), matching
the second branch of the symmetric–finite-variance intersection interval (`main.tex:728`). -/
lemma ciFV_half_alpha_length {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∃ C > 0, ∀ {n : ℕ}, 1 ≤ n →
      ∀ {ε₁ ε₂ : ℝ}, (ε₁, ε₂) ∈ epsFull →
      ε₁ + ε₂ ≤ 1 - 27 * Real.log (12 / α) / n →
      ∀ {θ σ σ_max : ℝ}, 0 ≤ σ → σ ≤ σ_max → 0 < σ_max →
      ∀ {P : Measure ℝ}, P ∈ pFv θ σ →
      ∀ {M : Measure RStar}, M ∈ realisableModel P ε₁ ε₂ →
        ENNReal.ofReal (1 - α / 2) ≤
          (Measure.pi fun _ : Fin n ↦ M)
            {z | (ciFV n σ_max (α / 2)).length z ≤
              ENNReal.ofReal (C * σ_max *
                (1 / Real.sqrt n + Real.sqrt ((ε₁ + ε₂) / (1 - (ε₁ + ε₂)))))} := by
  let L6 : ℝ := Real.log (12 / α)
  let L12 : ℝ := Real.log (12 / α)
  have hL6_pos : 0 < L6 := Real.log_pos (by rw [lt_div_iff₀ hα0]; linarith)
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
  let K₂ : ℝ := 2 * (3 * B + Real.sqrt (27 / (2 * (α / 2))))
  refine ⟨K₁ + 2 * K₂, by positivity, ?_⟩
  intro n hn ε₁ ε₂ _hε hε_le θ σ σ_max _hσ0 _hσ_le hσmax P hP M hM
  have : IsProbabilityMeasure P := (mem_pFv_iff.mp hP).1
  have : IsProbabilityMeasure M := realisableModel.isProbabilityMeasure hM
  let μ : Measure (Fin n → RStar) := Measure.pi fun _ : Fin n ↦ M
  let p : ℝ := M.real (RStar.ofReal '' Set.univ)
  have hn_pos : (0 : ℝ) < n := by positivity
  have hp_ge_eps : 1 - (ε₁ + ε₂) ≤ p := by linarith [p_ge_one_sub_eps hM]
  have hp_lb12 : 27 * L12 / n ≤ p := by linarith
  have hp_pos : 0 < p := lt_of_lt_of_le (by positivity) hp_lb12
  have hp1 : p ≤ 1 := measureReal_le_one
  have h1e_pos : 0 < 1 - (ε₁ + ε₂) := by
    have : (0 : ℝ) < 27 * L12 / n := by positivity
    linarith
  have h6_eq : (6 : ℝ) / (α / 2) = 12 / α := by ring
  let B₃ : Set (Fin n → RStar) :=
    {z | Real.sqrt (2 * p * (1 - p) * L6 / n) + 2 * L6 / (3 * n) ≤ |pHat z - p|}
  let B₄ : Set (Fin n → RStar) := {z | pHat z < 2 * p / 3 ∨ 4 * p / 3 < pHat z}
  have hB₃ : μ.real B₃ ≤ α / 6 := by
    refine (bernstein_pHat_abs_ge_coarse hn M hL6_pos.le).trans_eq ?_
    dsimp [L6]; rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]; ring
  have hB₄ : μ.real B₄ ≤ α / 6 := by
    refine (pHat_mem_two_thirds_four_thirds hn (by norm_num : (0 : ℝ) < 12) hα0 (by linarith) M
      hp_lb12).trans_eq ?_
    ring
  let G : Set (Fin n → RStar) :=
    {z | (ciFV n σ_max (α / 2)).length z ≤
      ENNReal.ofReal ((K₁ + 2 * K₂) * σ_max *
        (1 / Real.sqrt n + Real.sqrt ((ε₁ + ε₂) / (1 - (ε₁ + ε₂)))))}
  have hmG : MeasurableSet G := (ciFV n σ_max (α / 2)).measurable_length measurableSet_Iic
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
    have hpm_ge : 2 * p / 9 ≤ pHatMinus n (α / 2) z :=
      pHatMinus_ge_two_ninths_of_window hn (half_pos hα0) (by linarith)
        (by simpa only [h6_eq] using hp_lb12) hlo hhi
    have hpm_pos : 0 < pHatMinus n (α / 2) z := lt_of_lt_of_le (by positivity) hpm_ge
    apply hz
    change (ciFV n σ_max (α / 2)).length z ≤ _
    rw [ciFV_length_of_pos hpHat_pos.ne' hpm_pos.ne']
    refine ENNReal.ofReal_le_ofReal ?_
    have hpm_sub := pHatMinus_ge_sub (α / 2) z
    rw [h6_eq] at hpm_sub
    have halg := fv_len_algebra hn (half_pos hα0) hL6_pos hL12_ge1 hp_lb12 hp_pos hp1 hp_ge_eps
      h1e_pos (pHat_le_one z) hlo hpm_ge (pHatMinus_le_one (half_pos hα0) (by linarith) z) h3
      hpm_sub
    dsimp only at halg
    have hstep := mul_le_mul_of_nonneg_left halg hσmax.le
    linarith [hstep]
  exact measure_ge_one_sub_of_bad_le μ hmG hsub hB₃ hB₄ (by linarith)

private lemma four_logb_two_eight_div_half_le {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    4 * Real.logb 2 (8 / (α / 2)) ≤ 27 * Real.log (12 / α) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h12_nn : 0 ≤ Real.log (12 / α) := Real.log_nonneg (by rw [le_div_iff₀ hα0]; linarith)
  have h16_le : 8 / (α / 2) ≤ (12 / α) ^ (2 : ℕ) := by
    have heq : 8 / (α / 2) = 16 / α := by ring
    rw [heq, div_pow, div_le_div_iff₀ hα0 (sq_pos_of_pos hα0)]
    nlinarith
  have hlog16 : Real.log (8 / (α / 2)) ≤ 2 * Real.log (12 / α) := by
    have h := Real.log_le_log (by positivity) h16_le
    simpa [Real.log_pow] using h
  have hlogb : 4 * Real.logb 2 (8 / (α / 2)) ≤ 8 * Real.log (12 / α) / Real.log 2 := by
    rw [Real.logb]
    have hmul : 4 * Real.log (8 / (α / 2)) ≤ 8 * Real.log (12 / α) := by linarith
    calc
      4 * (Real.log (8 / (α / 2)) / Real.log 2)
        = (4 * Real.log (8 / (α / 2))) / Real.log 2 := by ring
      _ ≤ (8 * Real.log (12 / α)) / Real.log 2 :=
          div_le_div_of_nonneg_right hmul hlog2_pos.le
  refine hlogb.trans ?_
  rw [div_le_iff₀ hlog2_pos]
  have hlog2_gt : (8 / 27 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  nlinarith

/-- Coverage guarantee for the symmetric–finite-variance intersection interval
`(ciSym n (α / 2)).inter (ciFV n σ_max (α / 2))` (`main.tex:724–725`). -/
theorem ciSym_inter_ciFV_coverage {n : ℕ} (hn : 1 ≤ n) {θ σ σ_max α : ℝ}
    (hσ0 : 0 ≤ σ) (hσ_le : σ ≤ σ_max) (hσmax : 0 < σ_max)
    (hα0 : 0 < α) (hα1 : α ≤ 1) {ε₁ ε₂ : ℝ} (hε : (ε₁, ε₂) ∈ epsFull)
    (hε_le : ε₁ + ε₂ ≤ 1 - 27 * Real.log (12 / α) / n)
    {f : ℝ → ℝ} (hf : pSymDensity θ f) (hP_fv : measureFromDensity f ∈ pFv θ σ)
    {M : Measure RStar} (hM : M ∈ realisableModel (measureFromDensity f) ε₁ ε₂) :
    ENNReal.ofReal (1 - α) ≤
      (Measure.pi fun _ : Fin n ↦ M)
        {z | θ ∈ ((ciSym n (α / 2)).inter (ciFV n σ_max (α / 2))).set z} := by
  have : IsProbabilityMeasure (measureFromDensity f) := (mem_pFv_iff.mp hP_fv).1
  have : IsProbabilityMeasure M := realisableModel.isProbabilityMeasure hM
  let μ : Measure (Fin n → RStar) := Measure.pi fun _ : Fin n ↦ M
  let ciS := ciSym n (α / 2)
  let ciF := ciFV n σ_max (α / 2)
  have hsym_eps : ε₁ + ε₂ ≤ 1 - 4 * Real.logb 2 (8 / (α / 2)) / n :=
    hε_le.trans (sub_le_sub_left (div_le_div_of_nonneg_right
      (four_logb_two_eight_div_half_le hα0 hα1) (Nat.cast_nonneg n)) 1)
  have hcovS := thm_symmetric_coverage_density hn (half_pos hα0) (by linarith) hsym_eps hf hM
  have hcovF := prop_finite_variance_CI_coverage hn hσ0 hσ_le hσmax (half_pos hα0) (by linarith)
    hε hP_fv hM
  have hreal_compl : ∀ ci : ConfidenceInterval n,
      ENNReal.ofReal (1 - α / 2) ≤ μ {z | θ ∈ ci.set z} →
      μ.real {z | θ ∈ ci.set z}ᶜ ≤ α / 2 := fun ci hcov ↦ by
    have hc := probReal_compl_eq_one_sub (μ := μ) (ci.measurableSet_mem θ)
    rw [← ofReal_measureReal] at hcov
    have hcov_r : 1 - α / 2 ≤ μ.real {z | θ ∈ ci.set z} :=
      (ENNReal.ofReal_le_ofReal_iff measureReal_nonneg).mp hcov
    linarith
  have hsub : {z : Fin n → RStar | θ ∈ (ciS.inter ciF).set z}ᶜ ⊆
      {z | θ ∈ ciS.set z}ᶜ ∪ {z | θ ∈ ciF.set z}ᶜ := by
    intro z hz
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, ConfidenceInterval.inter_set,
      Set.mem_inter_iff, not_and] at hz
    by_cases hs : θ ∈ ciS.set z
    · exact Or.inr (hz hs)
    · exact Or.inl hs
  exact measure_ge_one_sub_of_bad_le μ ((ciS.inter ciF).measurableSet_mem θ) hsub
    (hreal_compl ciS hcovS) (hreal_compl ciF hcovF) (by linarith)

/-- Two-regime length guarantee for `(ciSym n (α / 2)).inter (ciFV n σ_max (α / 2))`
(`main.tex:725–730`): for `ε₁ + ε₂ ≤ c` and `C₁ ≤ n`, length is `≲_α (1 / √n + ε₁ + ε₂) / f θ`
with probability `≥ 1 - α / 2`; for `c < ε₁ + ε₂ ≤ 1 - 27 * log (12 / α) / n` and `1 ≤ n`,
length is `≲_α σ_max * (1 / √n + √((ε₁ + ε₂) / (1 - (ε₁ + ε₂))))` with probability
`≥ 1 - α / 2`, where `C₂` and the Branch-1 prefactor `4 * √(2 * log (8 / α))` depend only on `α`.
-/
theorem ciSym_inter_ciFV_length {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∃ C₂ > (0 : ℝ), ∀ {θ σ σ_max : ℝ}, 0 ≤ σ → σ ≤ σ_max → 0 < σ_max →
      ∀ {f : ℝ → ℝ}, pSymDensity θ f → measureFromDensity f ∈ pFv θ σ →
      ∃ c ∈ Set.Ioo (0 : ℝ) (1 / 2), ∃ C₁ : ℝ, 0 < C₁ ∧
        (∀ {n : ℕ}, C₁ ≤ (n : ℝ) → ∀ {ε₁ ε₂ : ℝ}, ε₁ + ε₂ ≤ c →
          ∀ {M : Measure RStar}, M ∈ realisableModel (measureFromDensity f) ε₁ ε₂ →
            ENNReal.ofReal (1 - α / 2) ≤
              (Measure.pi fun _ : Fin n ↦ M)
                {z | ((ciSym n (α / 2)).inter (ciFV n σ_max (α / 2))).length z ≤
                  ENNReal.ofReal ((4 * Real.sqrt (2 * Real.log (8 / α)) / f θ) *
                    (1 / Real.sqrt n + (ε₁ + ε₂)))}) ∧
        (∀ {n : ℕ}, 1 ≤ n → ∀ {ε₁ ε₂ : ℝ}, c < ε₁ + ε₂ → (ε₁, ε₂) ∈ epsFull →
          ε₁ + ε₂ ≤ 1 - 27 * Real.log (12 / α) / n →
          ∀ {M : Measure RStar}, M ∈ realisableModel (measureFromDensity f) ε₁ ε₂ →
            ENNReal.ofReal (1 - α / 2) ≤
              (Measure.pi fun _ : Fin n ↦ M)
                {z | ((ciSym n (α / 2)).inter (ciFV n σ_max (α / 2))).length z ≤
                  ENNReal.ofReal (C₂ * σ_max *
                    (1 / Real.sqrt n + Real.sqrt ((ε₁ + ε₂) / (1 - (ε₁ + ε₂)))))}) := by
  obtain ⟨C₂, hC₂, hfv_len⟩ := ciFV_half_alpha_length hα0 hα1
  refine ⟨C₂, hC₂, fun {θ σ σ_max} hσ0 hσ_le hσmax {f} hf hP_fv ↦ ?_⟩
  obtain ⟨c, hc, C₁, hC₁, hsym_len⟩ := thm_symmetric_length_asymp hf (half_pos hα0) (by linarith)
  refine ⟨c, hc, C₁, hC₁, ?_, ?_⟩
  · intro n hnC ε₁ ε₂ hεc M hM
    have h1a : ENNReal.ofReal (1 - α / 2) ≤ ENNReal.ofReal (1 - (α / 2) / 2) :=
      ENNReal.ofReal_le_ofReal (by linarith)
    have h8_eq : (4 : ℝ) / (α / 2) = 8 / α := by ring
    have hlenS := hsym_len n hnC ε₁ ε₂ hεc M hM
    rw [h8_eq] at hlenS
    exact h1a.trans (hlenS.trans (measure_mono fun z hz ↦
      (ConfidenceInterval.inter_length_le_left (ciSym n (α / 2)) (ciFV n σ_max (α / 2)) z).trans
        hz))
  · intro n hn ε₁ ε₂ _ hε hε_le M hM
    have hlenF := hfv_len hn hε hε_le hσ0 hσ_le hσmax hP_fv hM
    exact hlenF.trans (measure_mono fun z hz ↦
      (ConfidenceInterval.inter_length_le_right (ciSym n (α / 2)) (ciFV n σ_max (α / 2)) z).trans
        hz)

/-- Combined coverage and two-regime length guarantee for the symmetric–finite-variance
intersection interval `(ciSym n (α / 2)).inter (ciFV n σ_max (α / 2))` (`main.tex:724–731`). -/
theorem ciSym_inter_ciFV {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    (∀ {n : ℕ}, 1 ≤ n → ∀ {θ σ σ_max : ℝ}, 0 ≤ σ → σ ≤ σ_max → 0 < σ_max →
      ∀ {ε₁ ε₂ : ℝ}, (ε₁, ε₂) ∈ epsFull → ε₁ + ε₂ ≤ 1 - 27 * Real.log (12 / α) / n →
      ∀ {f : ℝ → ℝ}, pSymDensity θ f → measureFromDensity f ∈ pFv θ σ →
      ∀ {M : Measure RStar}, M ∈ realisableModel (measureFromDensity f) ε₁ ε₂ →
        ENNReal.ofReal (1 - α) ≤
          (Measure.pi fun _ : Fin n ↦ M)
            {z | θ ∈ ((ciSym n (α / 2)).inter (ciFV n σ_max (α / 2))).set z}) ∧
    (∃ C₂ > (0 : ℝ), ∀ {θ σ σ_max : ℝ}, 0 ≤ σ → σ ≤ σ_max → 0 < σ_max →
      ∀ {f : ℝ → ℝ}, pSymDensity θ f → measureFromDensity f ∈ pFv θ σ →
      ∃ c ∈ Set.Ioo (0 : ℝ) (1 / 2), ∃ C₁ : ℝ, 0 < C₁ ∧
        (∀ {n : ℕ}, C₁ ≤ (n : ℝ) → ∀ {ε₁ ε₂ : ℝ}, ε₁ + ε₂ ≤ c →
          ∀ {M : Measure RStar}, M ∈ realisableModel (measureFromDensity f) ε₁ ε₂ →
            ENNReal.ofReal (1 - α / 2) ≤
              (Measure.pi fun _ : Fin n ↦ M)
                {z | ((ciSym n (α / 2)).inter (ciFV n σ_max (α / 2))).length z ≤
                  ENNReal.ofReal ((4 * Real.sqrt (2 * Real.log (8 / α)) / f θ) *
                    (1 / Real.sqrt n + (ε₁ + ε₂)))}) ∧
        (∀ {n : ℕ}, 1 ≤ n → ∀ {ε₁ ε₂ : ℝ}, c < ε₁ + ε₂ → (ε₁, ε₂) ∈ epsFull →
          ε₁ + ε₂ ≤ 1 - 27 * Real.log (12 / α) / n →
          ∀ {M : Measure RStar}, M ∈ realisableModel (measureFromDensity f) ε₁ ε₂ →
            ENNReal.ofReal (1 - α / 2) ≤
              (Measure.pi fun _ : Fin n ↦ M)
                {z | ((ciSym n (α / 2)).inter (ciFV n σ_max (α / 2))).length z ≤
                  ENNReal.ofReal (C₂ * σ_max *
                    (1 / Real.sqrt n + Real.sqrt ((ε₁ + ε₂) / (1 - (ε₁ + ε₂)))))})) :=
  ⟨fun {_} hn {_ _ _} hσ0 hσ_le hσmax {_ _} hε hε_le {_} hf hP_fv {_} hM ↦
      ciSym_inter_ciFV_coverage hn hσ0 hσ_le hσmax hα0 hα1 hε hε_le hf hP_fv hM,
    ciSym_inter_ciFV_length hα0 hα1⟩

/-- Non-vacuity witness: for `0 < σ ≤ σ_max`, the Gaussian density `N(θ, σ^2)` satisfies
`pSymDensity θ` and its induced measure `measureFromDensity` belongs to `pFv θ σ_max`. -/
lemma gaussianPDFReal_pSymDensity_and_pFv (θ : ℝ) {σ σ_max : ℝ}
    (hσ : 0 < σ) (hσ_le : σ ≤ σ_max) :
    pSymDensity θ (gaussianPDFReal θ ⟨σ ^ 2, sq_nonneg σ⟩) ∧
      measureFromDensity (gaussianPDFReal θ ⟨σ ^ 2, sq_nonneg σ⟩) ∈ pFv θ σ_max := by
  refine ⟨gaussianPDFReal_pSymDensity θ hσ, ?_⟩
  rw [measureFromDensity_gaussianPDFReal θ hσ]
  exact pFv_mono_scale hσ.le hσ_le (normalDist_mem_pFv θ σ)

end SymFVIntersection

end Papers.arxiv_2609_28336
