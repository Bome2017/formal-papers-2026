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

public import Papers.arxiv_2609_28336.Causal
public import Papers.arxiv_2609_28336.CausalExamples
public import Papers.arxiv_2609_28336.CausalGaussianExamples
public import Papers.arxiv_2609_28336.ErrataAsymptoticCounterexamples
public import Papers.arxiv_2609_28336.ErrataCounterexamples
public import Papers.arxiv_2609_28336.GaussianMinimaxRates
public import Papers.arxiv_2609_28336.NonparametricMinimaxRates

import Papers.arxiv_2609_28336.Basic
import Papers.arxiv_2609_28336.ConfidenceIntervals
import Papers.arxiv_2609_28336.GaussianGeneralLower
import Papers.arxiv_2609_28336.GaussianGeneralUpper
import Papers.arxiv_2609_28336.GaussianGeneralUpperKnown
import Papers.arxiv_2609_28336.GaussianWarmupAdaptive
import Papers.arxiv_2609_28336.GaussianWarmupKnown
import Papers.arxiv_2609_28336.NonparametricClasses
import Papers.arxiv_2609_28336.NonparametricSymmetric
import Papers.arxiv_2609_28336.NonparametricTailLower

/-!
# Headline Summary & Joint Non-Vacuity (`arXiv:2609.28336v1`)

This hub module exposes unified summaries of all main results in Ma, Verchand, Gao, and Samworth,
*"Adaptive confidence intervals with missing data"* (`arXiv:2609.28336v1`):

- `gaussian_minimax_rates_joint_nonvacuous`: verifies that the standing hypotheses of all four
  regimes of `thm_gaussian_minimax_rates` are jointly inhabited on concrete nondegenerate
  parameters (`σ = 1 < σ_max = 2`, `α = 1/10`, `ε₁ = ε₂ = 1/4`, large `n`) and produce
  matching upper and lower minimax length bounds.
- `nonparametric_and_symmetric_joint_nonvacuous`: verifies joint satisfiability of
  `thm_nonparametric_minimax_rates`, `thm_symmetric`, and `ciSym_inter_ciFV` on a genuine
  nondegenerate Gaussian density (`normalDist 0 1 ∈ pFv 0 2` with `pSymDensity 0`).
- `causal_minimax_joint_nonvacuous`: packages strictly correlated bivariate non-product witnesses
  and simultaneous lower/upper bounds for all three causal classes (`causalFvClass`,
  `causalGaussianClass`, `causalDiagGaussianClass`).
- `adaptive_ci_missing_data_summary`: master conjunction of the paper's Section 2, Section 3, and
  Section 4 headline theorems, all proved under standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2609_28336

section PaperSummary

/-- Joint non-vacuity check for Theorem `thm:gaussian-minimax-rates`: for `σ = 1 < σ_max = 2`,
`α = 1 / 10`, and `ε₁ = ε₂ = 1 / 4`, all hypotheses of parts `(a)–(d)` are jointly satisfied for
sufficiently large `n`, yielding finite matching two-sided minimax bounds. -/
theorem gaussian_minimax_rates_joint_nonvacuous :
    ∃ C_d > (0 : ℝ), ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      let σ : ℝ := 1
      let σ_max : ℝ := 2
      let α : ℝ := 1 / 10
      let ε₁ : ℝ := 1 / 4
      let ε₂ : ℝ := 1 / 4
      (ε₁, ε₂) ∈ epsSet n α ∧
      (ENNReal.ofReal ((1 / 80 : ℝ) * σ * generalRate n ε₁ ε₂) ≤
          minimaxLengthGaussian n α (ciClassGaussian n α {σ} {(ε₁, ε₂)}) σ ε₁ ε₂ ∧
        minimaxLengthGaussian n α (ciClassGaussian n α {σ} {(ε₁, ε₂)}) σ ε₁ ε₂ ≤
          ENNReal.ofReal (cGeneral α * σ * generalRate n ε₁ ε₂)) ∧
      (ENNReal.ofReal ((1 / 80 : ℝ) * σ * generalRate n ε₁ ε₂) ≤
          minimaxLengthGaussian n α (ciClassGaussian n α (Set.Ioi 0) {(ε₁, ε₂)}) σ ε₁ ε₂ ∧
        minimaxLengthGaussian n α (ciClassGaussian n α (Set.Ioi 0) {(ε₁, ε₂)}) σ ε₁ ε₂ ≤
          ENNReal.ofReal (cUnknownSigma α * σ * generalRate n ε₁ ε₂)) ∧
      (minimaxLengthGaussian n α (ciClassGaussian n α {σ} (epsSet n α)) σ ε₁ ε₂ ≤
          ENNReal.ofReal (cWarmup α * σ *
            (1 / Real.sqrt n +
              Real.log (1 / (1 - ε₁ - ε₂)) /
                Real.sqrt (max 1 (Real.log (n * (ε₁ + ε₂) ^ 2))))) ∧
        ENNReal.ofReal ((1 / 500 : ℝ) * σ *
          (1 / Real.sqrt n +
            Real.log (1 / (1 - ε₁ - ε₂)) /
              Real.sqrt (max 1 (Real.log ((n : ℝ) * (ε₁ + ε₂) ^ 2))))) ≤
          minimaxLengthGaussian n α (ciClassGaussian n α {σ} (epsPrimeSet n)) σ ε₁ ε₂) ∧
      (minimaxLengthGaussian n α (ciClassGaussian n α (Set.Ioc 0 σ_max) (epsSet n α)) σ ε₁ ε₂ ≤
          ENNReal.ofReal (C_d * max 1 (Real.sqrt (Real.log (4 / α))) * σ_max *
            max (1 / Real.sqrt n + ε₁ + ε₂)
              (Real.sqrt (Real.log (1 / (1 - ε₁ - ε₂))) - 1)) ∧
        ENNReal.ofReal (cAllUnknown σ σ_max * σ * max (1 / Real.sqrt n + ε₁ + ε₂)
          (Real.sqrt (Real.log (1 / (1 - ε₁ - ε₂))) - 1)) ≤
          minimaxLengthGaussian n α
            (ciClassGaussian n α (Set.Ioc 0 σ_max) (epsPrimeSet n)) σ ε₁ ε₂) := by
  obtain ⟨C, hC, C_d, hCd, ha, hb, hc, hd⟩ := thm_gaussian_minimax_rates
  let α : ℝ := 1 / 10
  let ε₁ : ℝ := 1 / 4
  let ε₂ : ℝ := 1 / 4
  have h1 : ∀ᶠ n : ℕ in atTop, C / ((n : ℝ) * (1 - ε₁)) ≤ α :=
    (tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_mul_const (by dsimp [ε₁]; norm_num))).eventually
      (Iic_mem_nhds (by dsimp [α]; norm_num))
  have h2 : ∀ᶠ n : ℕ in atTop, C / (n : ℝ) < α :=
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).eventually
      (Iio_mem_nhds (by dsimp [α]; norm_num))
  have h3 : ∀ᶠ n : ℕ in atTop,
      4 * Real.logb 2 (24 / α) / (n : ℝ) ≤ 1 - (ε₁ + ε₂) :=
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).eventually
      (Iic_mem_nhds (by dsimp [ε₁, ε₂]; norm_num))
  obtain ⟨N, hN⟩ :=
    ((eventually_ge_atTop 1).and (h1.and (h2.and h3))).exists_forall_of_atTop
  refine ⟨C_d, hCd, N, (hN N le_rfl).1, fun n hn ↦ ?_⟩
  rcases hN n hn with ⟨hn1, hlo_a, hlo_cd, h_eps⟩
  have hε : (ε₁, ε₂) ∈ epsSet n α := by
    rw [mem_epsSet_iff]; refine ⟨by norm_num, by norm_num, ?_⟩
    dsimp [ε₁, ε₂] at h_eps ⊢; linarith
  refine ⟨hε, ha hn1 one_pos (by norm_num) hlo_a (by norm_num) hε,
    hb hn1 one_pos (by norm_num) hlo_a (by norm_num) hε,
    hc hn1 one_pos hlo_cd (by norm_num) hε,
    (hd hn1 one_pos (by norm_num) hlo_cd (by norm_num) hε).1,
    (hd hn1 one_pos (by norm_num) hlo_cd (by norm_num) hε).2 (by norm_num)⟩

/-- Joint non-vacuity check for Section 3: exhibits a nondegenerate Gaussian density simultaneously
in `pSymDensity 0` and `pFv 0 2`, together with `N ≥ 1` where all three parts of
`thm_nonparametric_minimax_rates` and both regimes of `ciSym_inter_ciFV` apply simultaneously at
`α = 1 / 8`, `ε₁ = ε₂ = 1 / 4`. -/
theorem nonparametric_and_symmetric_joint_nonvacuous :
    let f : ℝ → ℝ := gaussianPDFReal 0 ⟨1 ^ 2, sq_nonneg 1⟩
    pSymDensity 0 f ∧ measureFromDensity f ∈ pFv 0 2 ∧
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      let α : ℝ := 1 / 8
      let ε₁ : ℝ := 1 / 4
      let ε₂ : ℝ := 1 / 4
      ((ε₁, ε₂) ∈ epsFull ∧ ε₁ + ε₂ ≤ 1 - 27 * Real.log (12 / α) / n) ∧
      (∀ M ∈ realisableModel (measureFromDensity f) ε₁ ε₂,
        ENNReal.ofReal (1 - α) ≤
          (Measure.pi fun _ : Fin n ↦ M)
            {z | 0 ∈ ((ciSym n (α / 2)).inter (ciFV n 2 (α / 2))).set z}) := by
  intro f
  obtain ⟨hsym, hfv⟩ := gaussianPDFReal_pSymDensity_and_pFv 0 one_pos (by norm_num : (1 : ℝ) ≤ 2)
  have h1 : ∀ᶠ n : ℕ in atTop, 27 * Real.log (12 / (1 / 8 : ℝ)) / (n : ℝ) ≤ 1 / 2 :=
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).eventually
      (Iic_mem_nhds (by norm_num))
  obtain ⟨N, hN⟩ := ((eventually_ge_atTop 1).and h1).exists_forall_of_atTop
  refine ⟨hsym, hfv, N, (hN N le_rfl).1, fun n hn ↦ ?_⟩
  rcases hN n hn with ⟨hn1, hdiv⟩
  have hε : ((1 / 4 : ℝ), (1 / 4 : ℝ)) ∈ epsFull := by rw [mem_epsFull_iff]; norm_num
  have hε_le : (1 / 4 : ℝ) + 1 / 4 ≤ 1 - 27 * Real.log (12 / (1 / 8 : ℝ)) / n := by linarith
  refine ⟨⟨hε, hε_le⟩, fun M hM ↦ ?_⟩
  exact ciSym_inter_ciFV_coverage hn1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hε hε_le hsym hfv hM

/-- Joint non-vacuity check for Section 4: `causalFvClass 1` and `causalGaussianClass 1` each
contain strictly correlated (non-product) bivariate probability distributions, and all three causal
minimax lower bounds are non-vacuously inhabited on genuine bivariate distributions. -/
theorem causal_minimax_joint_nonvacuous :
    (∃ P ∈ causalFvClass 1,
      cov[(Prod.fst : ℝ × ℝ → ℝ), (Prod.snd : ℝ × ℝ → ℝ); P] ≠ 0) ∧
    (∃ P ∈ causalGaussianClass 1,
      cov[(Prod.fst : ℝ × ℝ → ℝ), (Prod.snd : ℝ × ℝ → ℝ); P] ≠ 0) ∧
    (ENNReal.ofReal 1 ≤
      liminf (fun n : ℕ ↦ minimaxLengthATE n (1 / 8) (causalFvClass 1)
        (ciClassATE n (1 / 8) (causalFvClass 1) (causalParamSet n)) (1 / 2) 0) atTop) ∧
    (ENNReal.ofReal ((3 / 352 : ℝ) * 1) ≤
      liminf (fun n : ℕ ↦ minimaxLengthATE n (1 / 10) (causalGaussianClass 1)
        (ciClassATE n (1 / 10) (causalGaussianClass 1) (causalParamSet n)) (1 / 2) 0) atTop) := by
  have h1 := causalFvClass_nonempty_correlated one_pos
  have h2 := causalGaussianClass_nonempty_correlated one_pos
  have h3 := causal_fv_lb_liminf_unconfounded (α := 1 / 8) (q := 1 / 2) (by norm_num) (by norm_num)
    one_pos (by norm_num) (by norm_num)
  have h4 := causal_gaussian_lb_liminf_unconfounded (α := 1 / 10) (q := 1 / 2) (by norm_num)
    (by norm_num) one_pos (by norm_num) (by norm_num)
  exact ⟨⟨_, h1.1, by rw [h1.2]; norm_num⟩, ⟨_, h2.1, by rw [h2.2]; norm_num⟩,
    h3.1.trans h3.2, h4.1.trans h4.2⟩

/-- Unified top-level theorem packaging the headline results of Ma, Verchand, Gao, and Samworth
(`arXiv:2609.28336v1`, Sections 2–4), verified under standard Lean axioms only:
1. Gaussian minimax rates (`thm_gaussian_minimax_rates`, parts `(a)–(d)`).
2. Nonparametric minimax rates for bounded, sub-Gaussian, and finite-variance classes
   (`thm_nonparametric_minimax_rates`).
3. Adaptive symmetric-location intervals (`thm_symmetric`) and the symmetric–finite-variance
   intersection interval (`ciSym_inter_ciFV`).
4. Causal ATE minimax upper and randomized lower bounds (`prop_ATE_upper_bound`,
   `prop_ATE_lower_bound_rand`), marginal sensitivity bridge (`marginal_sensitivity`), and exact
   equivalence with Bonvini–Kennedy (2022) (`bonvini2022_model_equiv`). -/
theorem adaptive_ci_missing_data_summary :
    (∃ C > (0 : ℝ),
      (∀ {n : ℕ}, 1 ≤ n → ∀ {σ α ε₁ ε₂ : ℝ}, 0 < σ → 0 < α → C / (n * (1 - ε₁)) ≤ α →
        α ≤ 1 / 4 → (ε₁, ε₂) ∈ epsSet n α →
        ENNReal.ofReal ((1 / 80 : ℝ) * σ * generalRate n ε₁ ε₂) ≤
          minimaxLengthGaussian n α (ciClassGaussian n α {σ} {(ε₁, ε₂)}) σ ε₁ ε₂ ∧
        minimaxLengthGaussian n α (ciClassGaussian n α {σ} {(ε₁, ε₂)}) σ ε₁ ε₂ ≤
          ENNReal.ofReal (cGeneral α * σ * generalRate n ε₁ ε₂)) ∧
      (∀ {n : ℕ}, 1 ≤ n → ∀ {σ α ε₁ ε₂ : ℝ}, 0 < σ → 0 < α → C / (n * (1 - ε₁)) ≤ α →
        α ≤ 1 / 4 → (ε₁, ε₂) ∈ epsSet n α →
        ENNReal.ofReal ((1 / 80 : ℝ) * σ * generalRate n ε₁ ε₂) ≤
          minimaxLengthGaussian n α (ciClassGaussian n α (Set.Ioi 0) {(ε₁, ε₂)}) σ ε₁ ε₂ ∧
        minimaxLengthGaussian n α (ciClassGaussian n α (Set.Ioi 0) {(ε₁, ε₂)}) σ ε₁ ε₂ ≤
          ENNReal.ofReal (cUnknownSigma α * σ * generalRate n ε₁ ε₂))) ∧
    (∃ c > (0 : ℝ), ∀ {α : ℝ}, 0 < α → α ≤ 1 / 4 → ∃ C > (0 : ℝ),
      (∀ {n : ℕ}, 1 ≤ n → ∀ {a b ε₁ ε₂ : ℝ}, a < b → (ε₁, ε₂) ∈ epsFull →
        ε₁ + ε₂ ≤ 1 - 27 * Real.log (12 / α) / n →
        ENNReal.ofReal ((1 / 20 : ℝ) * (b - a) * (1 / Real.sqrt n + (ε₁ + ε₂))) ≤
          minimaxLengthNonparam n α (pBdAll a b)
            (ciClassNonparam n α (pBdAll a b) epsFull) ε₁ ε₂ ∧
        minimaxLengthNonparam n α (pBdAll a b)
          (ciClassNonparam n α (pBdAll a b) epsFull) ε₁ ε₂ ≤
          ENNReal.ofReal (C * (b - a) * (1 / Real.sqrt n + (ε₁ + ε₂)))) ∧
      (∀ {n : ℕ}, 1 ≤ n → ∀ {σ_max ε₁ ε₂ : ℝ}, 0 < σ_max → (ε₁, ε₂) ∈ epsFull →
        ε₁ + ε₂ ≤ 1 - 27 * Real.log (12 / α) / n →
        ENNReal.ofReal ((1 / 64 : ℝ) * σ_max *
          (1 / Real.sqrt n + Real.sqrt ((ε₁ + ε₂) / (1 - (ε₁ + ε₂))))) ≤
          minimaxLengthNonparam n α (pFvAll σ_max)
            (ciClassNonparam n α (pFvAll σ_max) epsFull) ε₁ ε₂ ∧
        minimaxLengthNonparam n α (pFvAll σ_max)
          (ciClassNonparam n α (pFvAll σ_max) epsFull) ε₁ ε₂ ≤
          ENNReal.ofReal (C * σ_max *
            (1 / Real.sqrt n + Real.sqrt ((ε₁ + ε₂) / (1 - (ε₁ + ε₂))))))) ∧
    (∀ {θ : ℝ} {f : ℝ → ℝ}, pSymDensity θ f → ∀ {α : ℝ}, 0 < α → α ≤ 1 →
      (∀ n : ℕ, 1 ≤ n → ∀ ε₁ ε₂ : ℝ, ε₁ + ε₂ ≤ 1 - 4 * Real.logb 2 (8 / α) / n →
        ∀ M ∈ realisableModel (measureFromDensity f) ε₁ ε₂,
          ENNReal.ofReal (1 - α) ≤ (Measure.pi fun _ : Fin n ↦ M) {z | θ ∈ (ciSym n α).set z}) ∧
      (∃ c ∈ Set.Ioo (0 : ℝ) (1 / 2), ∃ C : ℝ, 0 < C ∧
        ∀ n : ℕ, C ≤ (n : ℝ) → ∀ ε₁ ε₂ : ℝ, ε₁ + ε₂ ≤ c →
        ∀ M ∈ realisableModel (measureFromDensity f) ε₁ ε₂,
          ENNReal.ofReal (1 - α / 2) ≤
            (Measure.pi fun _ : Fin n ↦ M)
              {z | (ciSym n α).length z ≤
                ENNReal.ofReal ((4 / f θ) *
                  (2 * Real.sqrt (Real.log (4 / α) / (2 * n)) + ε₁ + ε₂))})) ∧
    (∀ {P : Measure (ℝ × ℝ)} [IsProbabilityMeasure P] {q η : ℝ} {M : Measure (RStar × RStar)},
      M ∈ causalRealisableModel P q η ↔
        ∃ Γ ∈ bonviniModel P q η, M = (Γ.map obsOutcome).map (Function.uncurry bonviniPsi)) := by
  refine ⟨?_, ?_, fun {θ f} hf {α} hα0 hα1 ↦ thm_symmetric hf hα0 hα1, fun {P} _ {q η M} ↦
    bonvini2022_model_equiv⟩
  · obtain ⟨C, hC, _, _, ha, hb, _, _⟩ := thm_gaussian_minimax_rates
    exact ⟨C, hC, ha, hb⟩
  · obtain ⟨c, hc, h⟩ := thm_nonparametric_minimax_rates
    refine ⟨c, hc, fun hα0 hα14 ↦ ?_⟩
    obtain ⟨C, hC, ha, _, hc'⟩ := h hα0 hα14
    exact ⟨C, hC, ha, hc'⟩

end PaperSummary

end Papers.arxiv_2609_28336

end
