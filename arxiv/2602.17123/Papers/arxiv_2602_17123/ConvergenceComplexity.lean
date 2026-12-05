module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Sun Mao, Lei Liu, Kun Yang, F. Richard Yu, Duist Niyato, and Chau Yuen,
   "Resource Allocation for STAR-RIS-enhanced Metaverse Systems with Augmented Reality",
   arXiv:2602.17123 (v1), https://arxiv.org/abs/2602.17123v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2602_17123.Defs
public import Papers.arxiv_2602_17123.PowerControl
public import Papers.arxiv_2602_17123.ResourceAllocation
public import Papers.arxiv_2602_17123.StarRisBeamforming

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Convergence and Computational Complexity of the Resource Allocation Algorithm

Convergence analysis (Section III-E, Theorem 7) and computational complexity analysis
(Section III-F) for the alternating optimization framework (Algorithm 2) solving the SDMA
minimax service-latency problem in STAR-RIS-enhanced Metaverse AR systems (`arXiv:2602.17123v1`).

## Main declarations

- **Algorithm 2 feasibility & monotone descent**: `algorithm2_schedule_feasible`,
  `algorithm2_latency_step`, `algorithm2_latency_antitone`, `latency_hardware_lower_bound`,
  `algorithm2_latency_bddBelow`.
- **Algorithm 2 convergence (Theorem 7 sharpened)**: `algorithm2_latency_tendsto`,
  `algorithm2_epsilon_stationary`.
- **Section III-F computational complexity**: `sdmaPowerIpmComplexity`,
  `algorithm1PerIterComplexity`, `algorithm1Complexity`, `localFreqClosedFormComplexity`,
  `bsAllocIpmComplexity`, `auxUpdateComplexity`, `algorithm2Complexity`,
  `exhaustiveSearchComplexity`, `psoFitnessComplexity`, `psoTotalComplexity`,
  `algorithm2Complexity_eq_sum_steps`, `algorithm2Complexity_pos`,
  `algorithm1Complexity_poly_bound`, `bsAllocIpmComplexity_poly_bound`,
  `algorithm2Complexity_poly_bound`, `exhaustiveSearchComplexity_gt_algorithm2`.

## Source correspondence

Corresponds to Section III-E and Section III-F of Sun Mao et al.,
*Resource Allocation for STAR-RIS-enhanced Metaverse Systems with Augmented Reality*,
`arXiv:2602.17123v1`.

## Formalization Notes

Theorem 7 (`arXiv:2602.17123v1`, Section III-E) states that Algorithm 2 converges to the optimal
solution within finitely many iterations. On non-convex joint schedules, Algorithm 2 achieves
monotone non-increasing objective descent converging to its infimum and `ε`-stationarity in finitely
many iterations for every `ε > 0`; a stationary schedule need not be globally optimal (see
`Errata.lean`).
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2602_17123

/-! ### 1. Algorithm 2 Feasibility and Monotone Latency Descent (Section III-E) -/

section Algorithm2Convergence

variable {K N : ℕ} (net : StarRisNetwork K N)

private lemma surrogate_feas_of_schedule {s : SdmaSchedule K N} {y : Fin K → ℝ}
    (hs : IsSdmaFeasible net s) (hy : ∀ k, y k = auxUpdate net s.p s.cfg k)
    {t : ℝ} (ht : ∀ k, totalLatency net s.fL s.p s.cfg s.fS k ≤ t) :
    IsPowerSubproblemFeasible net s.fL s.fS s.cfg y s.p t := by
  rw [isSdmaFeasible_def] at hs
  rcases hs with ⟨hfL, hp, hR, hE, _, hfS⟩
  have hp_nn : ∀ j, 0 ≤ s.p j := fun j ↦ (hp j).1
  have hrate_eq : ∀ k, sdmaRateSurrogate net s.p s.cfg y k = sdmaRate net s.p s.cfg k := by
    intro k
    have hy_fun : y = auxUpdate net s.p s.cfg := funext hy
    rw [hy_fun]
    exact sdmaRateSurrogate_eq_sdmaRate_of_auxUpdate net hp_nn s.cfg k
  rw [← powerSubproblem_equiv net s.fL s.fS s.cfg y s.p t]
  · refine ⟨hp, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩
    · rw [hrate_eq k]; exact hR k
    · rw [hrate_eq k]
      have htk := ht k
      rw [totalLatency_def, commLatency_def] at htk
      exact htk
    · rw [hrate_eq k]
      have hEk := hE k
      rw [totalEnergy_def, commEnergy_eq_div] at hEk
      exact hEk
  · intro k
    have hEk := hE k
    rw [totalEnergy_def, commEnergy_eq_div] at hEk
    have hc_pos :
        0 < net.pixelBits * s.p k * net.modelSize k ^ 2 / sdmaRate net s.p s.cfg k := by
      have hpg := pos_power_and_gain_of_sdmaRate_pos net hp_nn (hR k)
      exact div_pos
        (mul_pos (mul_pos net.pixelBits_pos hpg.1) (sq_pos_of_pos (net.modelSize_pos k)))
        (hR k)
    linarith

private lemma step1_and_step2_descent {s : SdmaSchedule K N} {y : Fin K → ℝ}
    (hs : IsSdmaFeasible net s) (hy : ∀ k, y k = auxUpdate net s.p s.cfg k)
    {tPrev : ℝ} (ht : ∀ k, totalLatency net s.fL s.p s.cfg s.fS k ≤ tPrev)
    {pNext : Fin K → ℝ} {t1 : ℝ}
    (hpOpt : IsOptimalPowerStep net s.fL s.fS s.cfg y pNext t1)
    {cfgNext : StarRisConfig N} {t2 : ℝ}
    (hcfgImp : IsImprovingBeamformingStep net s.fL pNext s.fS s.cfg cfgNext y t2) :
    t2 ≤ tPrev ∧
      (∀ k, 0 ≤ pNext k ∧ pNext k ≤ net.userMaxPower k) ∧
      IsBeamformingConfigFeasible net s.fL pNext s.fS y cfgNext t2 := by
  have hfeas0 : IsPowerSubproblemFeasible net s.fL s.fS s.cfg y s.p tPrev :=
    surrogate_feas_of_schedule net hs hy ht
  rw [isOptimalPowerStep_def] at hpOpt
  have ht1_le : t1 ≤ tPrev := hpOpt.2 s.p tPrev hfeas0
  have hpNext_feas := hpOpt.1
  rw [isPowerSubproblemFeasible_def] at hpNext_feas
  rcases hpNext_feas with ⟨hpNext_bnd, hR1, hdt1, hT1, hEl1, hE1⟩
  have hcfg0_feas : IsBeamformingConfigFeasible net s.fL pNext s.fS y s.cfg t1 := by
    rw [isBeamformingConfigFeasible_def]
    exact ⟨hR1, hdt1, hT1, hEl1, hE1⟩
  rw [isImprovingBeamformingStep_def] at hcfgImp
  have ht2_le : t2 ≤ t1 := hcfgImp.2 t1 hcfg0_feas
  exact ⟨ht2_le.trans ht1_le, hpNext_bnd, hcfgImp.1⟩

private lemma step3_and_step4_descent {s sNext : SdmaSchedule K N} {y : Fin K → ℝ}
    (hs : IsSdmaFeasible net s) (hy : ∀ k, 0 < y k)
    (hpNext_bnd : ∀ k, 0 ≤ sNext.p k ∧ sNext.p k ≤ net.userMaxPower k)
    {t2 : ℝ}
    (hcfgFeas : IsBeamformingConfigFeasible net s.fL sNext.p s.fS y sNext.cfg t2)
    (hfL_eq : sNext.fL = optimalLocalFreq net sNext.p sNext.cfg y)
    {t4 : ℝ}
    (hbsOpt : IsOptimalBsStep net (localLatency net sNext.fL)
      (fun k ↦ net.pixelBits * net.modelSize k ^ 2 / sdmaRateSurrogate net sNext.p sNext.cfg y k)
      sNext.fS t4) :
    t4 ≤ t2 ∧ IsSdmaFeasible net sNext ∧
      ∀ k, totalLatency net sNext.fL sNext.p sNext.cfg sNext.fS k ≤ t4 := by
  rw [isBeamformingConfigFeasible_def] at hcfgFeas
  rcases hcfgFeas with ⟨hR2, hdt2, hT2, hEl2, hE2⟩
  have hfL_init_feas : IsLocalFreqSubproblemFeasible net sNext.p sNext.cfg y s.fL := by
    rw [isLocalFreqSubproblemFeasible_def]
    refine ⟨fun k ↦ ?_, fun k ↦ hs.1 k⟩
    have hdE : 0 < net.userMaxEnergy k - localEnergy net s.fL k := sub_pos.mpr (hEl2 k)
    have hcomm_le :
        net.pixelBits * sNext.p k * net.modelSize k ^ 2 /
            sdmaRateSurrogate net sNext.p sNext.cfg y k ≤
          net.userMaxEnergy k - localEnergy net s.fL k := by
      have hk := (div_le_iff₀ hdE).mp (hE2 k)
      exact (div_le_iff₀ (hR2 k)).mpr (by linarith)
    rw [localEnergy_def] at hcomm_le
    linarith
  have hE_rem :
      ∀ k, net.pixelBits * sNext.p k * net.modelSize k ^ 2 /
          sdmaRateSurrogate net sNext.p sNext.cfg y k < net.userMaxEnergy k := by
    intro k
    have hl_pos : 0 < net.switchedCap * net.workload k * s.fL k ^ 2 :=
      mul_pos (mul_pos net.switchedCap_pos (net.workload_pos k)) (sq_pos_of_pos (hs.1 k).1)
    have hle := hfL_init_feas.1 k
    linarith
  have hfLNext_feas : IsLocalFreqSubproblemFeasible net sNext.p sNext.cfg y sNext.fL := by
    rw [hfL_eq]
    exact optimalLocalFreq_feasible net sNext.p sNext.cfg y hE_rem
  let tC : Fin K → ℝ :=
    fun k ↦ net.pixelBits * net.modelSize k ^ 2 / sdmaRateSurrogate net sNext.p sNext.cfg y k
  have ht2_surr : ∀ k, localLatency net sNext.fL k + tC k + edgeLatency net s.fS k ≤ t2 := by
    intro k
    have hlat2 :
        localLatency net s.fL k + tC k + edgeLatency net s.fS k ≤ t2 := by
      have hdt' : 0 < t2 - localLatency net s.fL k - edgeLatency net s.fS k := by
        linarith [hdt2 k]
      have hk := (div_le_iff₀ hdt').mp (hT2 k)
      have hdiv :
          tC k ≤ t2 - localLatency net s.fL k - edgeLatency net s.fS k :=
        (div_le_iff₀ (hR2 k)).mpr (by linarith)
      linarith
    have hmin := optimalLocalFreq_minimizes_userLatency net sNext.p sNext.cfg y hfL_init_feas tC
      (edgeLatency net s.fS) k
    have hmin' :
        localLatency net sNext.fL k + tC k + edgeLatency net s.fS k ≤
          localLatency net s.fL k + tC k + edgeLatency net s.fS k := by
      rw [hfL_eq]
      exact hmin
    exact hmin'.trans hlat2
  have hbs_init_feas : IsBsSubproblemFeasible net (localLatency net sNext.fL) tC s.fS t2 :=
    ⟨ht2_surr, hs.2.2.2.2.1, hs.2.2.2.2.2⟩
  rw [isOptimalBsStep_def] at hbsOpt
  have ht4_le : t4 ≤ t2 := hbsOpt.2 s.fS t2 hbs_init_feas
  have hbsNext_feas := hbsOpt.1
  rw [isBsSubproblemFeasible_def] at hbsNext_feas
  rcases hbsNext_feas with ⟨ht4_surr, hfS_sum, hfS_pos⟩
  have hpNext_nn : ∀ j, 0 ≤ sNext.p j := fun j ↦ (hpNext_bnd j).1
  have hrate_le :
      ∀ k, sdmaRateSurrogate net sNext.p sNext.cfg y k ≤ sdmaRate net sNext.p sNext.cfg k :=
    fun k ↦ sdmaRateSurrogate_le_sdmaRate net hpNext_nn sNext.cfg k (hy k)
  have hrate_pos : ∀ k, 0 < sdmaRate net sNext.p sNext.cfg k :=
    fun k ↦ (hR2 k).trans_le (hrate_le k)
  have hcomm_le : ∀ k, commLatency net sNext.p sNext.cfg k ≤ tC k := by
    intro k
    rw [commLatency_def]
    exact div_le_div_of_nonneg_left
      (mul_nonneg net.pixelBits_pos.le (sq_nonneg _)) (hR2 k) (hrate_le k)
  have htot4 : ∀ k, totalLatency net sNext.fL sNext.p sNext.cfg sNext.fS k ≤ t4 := by
    intro k
    rw [totalLatency_def]
    linarith [hcomm_le k, ht4_surr k]
  rw [isLocalFreqSubproblemFeasible_def] at hfLNext_feas
  have hEng4 : ∀ k, totalEnergy net sNext.fL sNext.p sNext.cfg k ≤ net.userMaxEnergy k := by
    intro k
    rw [totalEnergy_def, commEnergy_eq_div, localEnergy_def]
    have hce :
        net.pixelBits * sNext.p k * net.modelSize k ^ 2 / sdmaRate net sNext.p sNext.cfg k ≤
          net.pixelBits * sNext.p k * net.modelSize k ^ 2 /
            sdmaRateSurrogate net sNext.p sNext.cfg y k :=
      div_le_div_of_nonneg_left
        (mul_nonneg (mul_nonneg net.pixelBits_pos.le (hpNext_nn k)) (sq_nonneg _))
        (hR2 k) (hrate_le k)
    linarith [hfLNext_feas.1 k]
  refine ⟨ht4_le, ?_, htot4⟩
  rw [isSdmaFeasible_def]
  exact ⟨hfLNext_feas.2, hpNext_bnd, hrate_pos, hEng4, hfS_sum, hfS_pos⟩

/-- One-step feasibility preservation and minimax service latency descent along `Algorithm2Iterate`:
if `alg.schedule n` satisfies `IsSdmaFeasible net`, then `alg.schedule (n + 1)` also satisfies
`IsSdmaFeasible net` and
`maxServiceLatency net (alg.schedule (n + 1)) ≤ maxServiceLatency net (alg.schedule n)`. -/
theorem algorithm2_latency_step [NeZero K] (alg : Algorithm2Iterate K N net) (n : ℕ)
    (hn : IsSdmaFeasible net (alg.schedule n)) :
    IsSdmaFeasible net (alg.schedule (n + 1)) ∧
      maxServiceLatency net (alg.schedule (n + 1)) ≤ maxServiceLatency net (alg.schedule n) := by
  have hy_pos : ∀ k, 0 < alg.y n k := by
    intro k
    rw [alg.y_eq n k]
    exact auxUpdate_pos net (fun j ↦ (hn.2.1 j).1) (alg.schedule n).cfg k
  obtain ⟨t1, hpOpt⟩ := alg.power_step n
  obtain ⟨t2, hcfgImp⟩ := alg.beam_step n
  obtain ⟨t4, hbsOpt⟩ := alg.bs_step n
  obtain ⟨ht2_le, hpNext_bnd, hcfgFeas⟩ :=
    step1_and_step2_descent net hn (alg.y_eq n) (totalLatency_le_maxServiceLatency net _) hpOpt
      hcfgImp
  obtain ⟨ht4_le, hfeas_next, htot_next⟩ :=
    step3_and_step4_descent net hn hy_pos hpNext_bnd hcfgFeas (alg.freq_step n) hbsOpt
  refine ⟨hfeas_next, ?_⟩
  have hmax_le : maxServiceLatency net (alg.schedule (n + 1)) ≤ t4 :=
    (maxServiceLatency_le_iff net (alg.schedule (n + 1))).mpr htot_next
  exact hmax_le.trans (ht4_le.trans ht2_le)

/-- Every iterate `alg.schedule n` of an `Algorithm2Iterate` trajectory remains feasible for
`IsSdmaFeasible net` for all `n : ℕ`. -/
theorem algorithm2_schedule_feasible [NeZero K] (alg : Algorithm2Iterate K N net) (n : ℕ) :
    IsSdmaFeasible net (alg.schedule n) := by
  induction n with
  | zero => exact alg.init_feasible
  | succ n ih => exact (algorithm2_latency_step net alg n ih).1

/-- Monotone non-increasing descent of the worst-case service latency
`n ↦ maxServiceLatency net (alg.schedule n)` along any `Algorithm2Iterate` trajectory. -/
theorem algorithm2_latency_antitone [NeZero K] (alg : Algorithm2Iterate K N net) :
    Antitone (fun n ↦ maxServiceLatency net (alg.schedule n)) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  exact (algorithm2_latency_step net alg n (algorithm2_schedule_feasible net alg n)).2

/-- Hardware lower bound on service latency: for any feasible SDMA schedule `s`, every user's
local CPU latency alone satisfies `w_k / f_{k,max} ≤ maxServiceLatency net s`. -/
theorem latency_hardware_lower_bound [NeZero K] {s : SdmaSchedule K N}
    (hs : IsSdmaFeasible net s) (k : Fin K) :
    net.workload k / net.userMaxFreq k ≤ maxServiceLatency net s := by
  have hfl_pos : 0 < s.fL k := (hs.1 k).1
  have hfl_le : s.fL k ≤ net.userMaxFreq k := (hs.1 k).2
  have hcomm_pos : 0 < commLatency net s.p s.cfg k := by
    rw [commLatency_def]
    exact div_pos (mul_pos net.pixelBits_pos (sq_pos_of_pos (net.modelSize_pos k))) (hs.2.2.1 k)
  have hedge_pos : 0 < edgeLatency net s.fS k := by
    rw [edgeLatency_def]
    exact div_pos
      (mul_pos (mul_pos net.pixelBits_pos (sq_pos_of_pos (net.modelSize_pos k)))
        (net.cyclesPerBit_pos k))
      (hs.2.2.2.2.2 k)
  have hloc_le : net.workload k / net.userMaxFreq k ≤ localLatency net s.fL k := by
    rw [localLatency_def]
    exact div_le_div_of_nonneg_left (net.workload_pos k).le hfl_pos hfl_le
  have htot_le := totalLatency_le_maxServiceLatency net s k
  rw [totalLatency_def] at htot_le
  linarith

/-- Boundedness below of the worst-case service latency sequence along an `Algorithm2Iterate`
trajectory by `w_0 / f_{0,max}`. -/
theorem algorithm2_latency_bddBelow [NeZero K] (alg : Algorithm2Iterate K N net) :
    BddBelow (Set.range (fun n ↦ maxServiceLatency net (alg.schedule n))) := by
  refine ⟨net.workload 0 / net.userMaxFreq 0, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact latency_hardware_lower_bound net (algorithm2_schedule_feasible net alg n) 0

/-- Infimal convergence of the worst-case service latency sequence along an `Algorithm2Iterate`
trajectory: for any nonempty user population `[NeZero K]`, the sequence is monotonically
non-increasing and bounded below, hence converges to its infimum as `n → ∞`. -/
theorem algorithm2_latency_tendsto [NeZero K] (alg : Algorithm2Iterate K N net) :
    Filter.Tendsto (fun n ↦ maxServiceLatency net (alg.schedule n)) Filter.atTop
      (nhds (⨅ n, maxServiceLatency net (alg.schedule n))) :=
  tendsto_atTop_ciInf (algorithm2_latency_antitone net alg)
    (algorithm2_latency_bddBelow net alg)

/-- Finite-iteration `ε`-stationarity along an `Algorithm2Iterate` trajectory: for every tolerance
`ε > 0`, there exists `N₀ : ℕ` beyond which every per-iteration latency improvement satisfies
`T_{max}^{(n)} - T_{max}^{(n+1)} < ε`. -/
theorem algorithm2_epsilon_stationary [NeZero K] (alg : Algorithm2Iterate K N net)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      maxServiceLatency net (alg.schedule n) -
        maxServiceLatency net (alg.schedule (n + 1)) < ε := by
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (algorithm2_latency_tendsto net alg) (ε / 2)
    (half_pos hε)
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have hn1 : maxServiceLatency net (alg.schedule n) -
      (⨅ m, maxServiceLatency net (alg.schedule m)) < ε / 2 := by
    have hdist := hN₀ n hn
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr
      (ciInf_le (algorithm2_latency_bddBelow net alg) n))] at hdist
    exact hdist
  have hinf_le : (⨅ m, maxServiceLatency net (alg.schedule m)) ≤
      maxServiceLatency net (alg.schedule (n + 1)) :=
    ciInf_le (algorithm2_latency_bddBelow net alg) (n + 1)
  linarith

end Algorithm2Convergence

/-! ### 2. Computational Complexity Analysis (Section III-F) -/

section ComputationalComplexity

/-- Interior-point operation count `2(5K + 1)(K + 1)^2 √K ln(1 / ε₁)` for the convex SDMA
transmit power control subproblem with `K + 1` variables and `4K` constraints. -/
noncomputable def sdmaPowerIpmComplexity (K : ℕ) (ε₁ : ℝ) : ℝ :=
  2 * (5 * K + 1) * (K + 1) ^ 2 * Real.sqrt K * Real.log (1 / ε₁)

lemma sdmaPowerIpmComplexity_def (K : ℕ) (ε₁ : ℝ) :
    sdmaPowerIpmComplexity K ε₁ =
      2 * (5 * K + 1) * (K + 1) ^ 2 * Real.sqrt K * Real.log (1 / ε₁) :=
  rfl

/-- Per-iteration interior-point operation count
`(2(N + 1)^2 + 5N + 2K + 5)(2(N + 1)^2 + 1)^2 √(5N + 2K + 4) ln(1 / ε₂)` for the convex
semidefinite beamforming subproblem with `2(N + 1)^2 + 1` variables and `5N + 2K + 4`
constraints. -/
noncomputable def algorithm1PerIterComplexity (K N : ℕ) (ε₂ : ℝ) : ℝ :=
  (2 * (N + 1) ^ 2 + 5 * N + 2 * K + 5) * (2 * (N + 1) ^ 2 + 1) ^ 2 *
    Real.sqrt (5 * N + 2 * K + 4) * Real.log (1 / ε₂)

lemma algorithm1PerIterComplexity_def (K N : ℕ) (ε₂ : ℝ) :
    algorithm1PerIterComplexity K N ε₂ =
      (2 * (N + 1) ^ 2 + 5 * N + 2 * K + 5) * (2 * (N + 1) ^ 2 + 1) ^ 2 *
        Real.sqrt (5 * N + 2 * K + 4) * Real.log (1 / ε₂) :=
  rfl

/-- Total inner beamforming complexity `N₁ · algorithm1PerIterComplexity K N ε₂` over `N₁`
successive convex approximation iterations. -/
noncomputable def algorithm1Complexity (N₁ K N : ℕ) (ε₂ : ℝ) : ℝ :=
  N₁ * algorithm1PerIterComplexity K N ε₂

lemma algorithm1Complexity_def (N₁ K N : ℕ) (ε₂ : ℝ) :
    algorithm1Complexity N₁ K N ε₂ = N₁ * algorithm1PerIterComplexity K N ε₂ := rfl

/-- Operation count `O(K)` of evaluating closed-form local CPU frequencies. -/
def localFreqClosedFormComplexity (K : ℕ) : ℝ := K

lemma localFreqClosedFormComplexity_def (K : ℕ) :
    localFreqClosedFormComplexity K = K := rfl

/-- Interior-point operation count `(3K + 2)(K + 1)^2 √(2K + 1) ln(1 / ε₃)` for the convex
base-station computation allocation subproblem with `K + 1` variables and `2K + 1`
constraints. -/
noncomputable def bsAllocIpmComplexity (K : ℕ) (ε₃ : ℝ) : ℝ :=
  (3 * K + 2) * (K + 1) ^ 2 * Real.sqrt (2 * K + 1) * Real.log (1 / ε₃)

lemma bsAllocIpmComplexity_def (K : ℕ) (ε₃ : ℝ) :
    bsAllocIpmComplexity K ε₃ =
      (3 * K + 2) * (K + 1) ^ 2 * Real.sqrt (2 * K + 1) * Real.log (1 / ε₃) :=
  rfl

/-- Operation count `O(K)` of updating the Fenchel conjugate auxiliary variables `y_k`. -/
def auxUpdateComplexity (K : ℕ) : ℝ := K

lemma auxUpdateComplexity_def (K : ℕ) : auxUpdateComplexity K = K := rfl

/-- Total alternating optimization operation count over `N₂` outer iterations and `N₁` inner
beamforming iterations. -/
noncomputable def algorithm2Complexity (N₂ N₁ K N : ℕ) (ε₁ ε₂ ε₃ : ℝ) : ℝ :=
  N₂ * (sdmaPowerIpmComplexity K ε₁ + algorithm1Complexity N₁ K N ε₂ + 2 * K +
    bsAllocIpmComplexity K ε₃)

lemma algorithm2Complexity_def (N₂ N₁ K N : ℕ) (ε₁ ε₂ ε₃ : ℝ) :
    algorithm2Complexity N₂ N₁ K N ε₁ ε₂ ε₃ =
      N₂ * (sdmaPowerIpmComplexity K ε₁ + algorithm1Complexity N₁ K N ε₂ + 2 * K +
        bsAllocIpmComplexity K ε₃) :=
  rfl

/-- Exact step-by-step additive decomposition of `algorithm2Complexity` across its power control,
beamforming, local frequency, base-station computation, and auxiliary update steps. -/
theorem algorithm2Complexity_eq_sum_steps (N₂ N₁ K N : ℕ) (ε₁ ε₂ ε₃ : ℝ) :
    algorithm2Complexity N₂ N₁ K N ε₁ ε₂ ε₃ =
      N₂ * (sdmaPowerIpmComplexity K ε₁ + N₁ * algorithm1PerIterComplexity K N ε₂ +
        localFreqClosedFormComplexity K + bsAllocIpmComplexity K ε₃ + auxUpdateComplexity K) := by
  rw [algorithm2Complexity_def, algorithm1Complexity_def, localFreqClosedFormComplexity_def,
    auxUpdateComplexity_def]
  ring

/-- Exhaustive search operation count `G_v^{3K + 2M}` over candidate grid size `G_v`. -/
def exhaustiveSearchComplexity (Gv K M : ℕ) : ℝ := (Gv : ℝ) ^ (3 * K + 2 * M)

lemma exhaustiveSearchComplexity_def (Gv K M : ℕ) :
    exhaustiveSearchComplexity Gv K M = (Gv : ℝ) ^ (3 * K + 2 * M) := rfl

/-- Particle swarm optimization per-particle fitness evaluation complexity `O_v^{7/2}`. -/
noncomputable def psoFitnessComplexity (Ov : ℝ) : ℝ := Ov ^ ((7 : ℝ) / 2)

lemma psoFitnessComplexity_def (Ov : ℝ) :
    psoFitnessComplexity Ov = Ov ^ ((7 : ℝ) / 2) := rfl

/-- Total particle swarm optimization complexity `I_t I_s O_v^{7/2}` over `I_t` iterations and
swarm size `I_s`. -/
noncomputable def psoTotalComplexity (It Is : ℕ) (Ov : ℝ) : ℝ :=
  (It : ℝ) * (Is : ℝ) * psoFitnessComplexity Ov

lemma psoTotalComplexity_def (It Is : ℕ) (Ov : ℝ) :
    psoTotalComplexity It Is Ov = (It : ℝ) * (Is : ℝ) * psoFitnessComplexity Ov := rfl

private lemma log_one_div_pos {ε : ℝ} (hpos : 0 < ε) (hlt : ε < 1) : 0 < Real.log (1 / ε) :=
  Real.log_pos ((one_lt_div hpos).mpr hlt)

/-- Strict positivity of `algorithm2Complexity` for nonempty user sets, positive iteration counts
`N₁, N₂ > 0`, and interior-point tolerances `0 < ε₁, ε₂, ε₃ < 1`. -/
theorem algorithm2Complexity_pos {N₂ N₁ K N : ℕ} [NeZero K]
    (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) {ε₁ ε₂ ε₃ : ℝ}
    (hε₁ : 0 < ε₁ ∧ ε₁ < 1) (hε₂ : 0 < ε₂ ∧ ε₂ < 1) (hε₃ : 0 < ε₃ ∧ ε₃ < 1) :
    0 < algorithm2Complexity N₂ N₁ K N ε₁ ε₂ ε₃ := by
  rw [algorithm2Complexity_def, sdmaPowerIpmComplexity_def, algorithm1Complexity_def,
    algorithm1PerIterComplexity_def, bsAllocIpmComplexity_def]
  have hK : (0 : ℝ) < K := Nat.cast_pos.mpr (NeZero.pos K)
  have hN₁' : (0 : ℝ) < N₁ := Nat.cast_pos.mpr hN₁
  have hN₂' : (0 : ℝ) < N₂ := Nat.cast_pos.mpr hN₂
  have hl₁ := log_one_div_pos hε₁.1 hε₁.2
  have hl₂ := log_one_div_pos hε₂.1 hε₂.2
  have hl₃ := log_one_div_pos hε₃.1 hε₃.2
  have h1 :
      0 < 2 * (5 * (K : ℝ) + 1) * ((K : ℝ) + 1) ^ 2 * Real.sqrt K * Real.log (1 / ε₁) :=
    mul_pos (mul_pos (mul_pos (by linarith) (sq_pos_of_pos (by linarith)))
      (Real.sqrt_pos.mpr hK)) hl₁
  have h2 :
      0 < (N₁ : ℝ) * ((2 * ((N : ℝ) + 1) ^ 2 + 5 * N + 2 * K + 5) *
        (2 * ((N : ℝ) + 1) ^ 2 + 1) ^ 2 * Real.sqrt (5 * N + 2 * K + 4) *
        Real.log (1 / ε₂)) := by
    have ha : (0 : ℝ) < 2 * ((N : ℝ) + 1) ^ 2 + 5 * N + 2 * K + 5 := by positivity
    have hb : (0 : ℝ) < (2 * ((N : ℝ) + 1) ^ 2 + 1) ^ 2 := sq_pos_of_pos (by positivity)
    have hc : (0 : ℝ) < Real.sqrt (5 * (N : ℝ) + 2 * K + 4) :=
      Real.sqrt_pos.mpr (by positivity)
    exact mul_pos hN₁' (mul_pos (mul_pos (mul_pos ha hb) hc) hl₂)
  have h3 :
      0 < (3 * (K : ℝ) + 2) * ((K : ℝ) + 1) ^ 2 * Real.sqrt (2 * K + 1) * Real.log (1 / ε₃) :=
    mul_pos (mul_pos (mul_pos (by linarith) (sq_pos_of_pos (by linarith)))
      (Real.sqrt_pos.mpr (by positivity))) hl₃
  exact mul_pos hN₂' (by linarith)

private lemma sdmaPowerIpmComplexity_poly_bound (K N : ℕ) {ε₁ : ℝ} (hε₁ : 0 < ε₁ ∧ ε₁ < 1) :
    sdmaPowerIpmComplexity K ε₁ ≤ 12 * Real.log (1 / ε₁) * ((K : ℝ) + N + 1) ^ 7 := by
  let S : ℝ := (K : ℝ) + N + 1
  have hS1 : 1 ≤ S := by
    change 1 ≤ (K : ℝ) + N + 1
    linarith [Nat.cast_nonneg (α := ℝ) K, Nat.cast_nonneg (α := ℝ) N]
  have hl₁ : 0 < Real.log (1 / ε₁) := log_one_div_pos hε₁.1 hε₁.2
  rw [sdmaPowerIpmComplexity_def]
  have hsqrtK : Real.sqrt K ≤ S := by
    have h1 : Real.sqrt K ≤ (K : ℝ) + 1 := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      nlinarith [Nat.cast_nonneg (α := ℝ) K]
    exact h1.trans (by
      change (K : ℝ) + 1 ≤ (K : ℝ) + N + 1
      linarith [Nat.cast_nonneg (α := ℝ) N])
  have ha : 5 * (K : ℝ) + 1 ≤ 6 * S := by
    change 5 * (K : ℝ) + 1 ≤ 6 * ((K : ℝ) + N + 1)
    linarith [Nat.cast_nonneg (α := ℝ) N]
  have hb : ((K : ℝ) + 1) ^ 2 ≤ S ^ 2 := by
    have hle : (K : ℝ) + 1 ≤ S := by
      change (K : ℝ) + 1 ≤ (K : ℝ) + N + 1
      linarith [Nat.cast_nonneg (α := ℝ) N]
    exact pow_le_pow_left₀ (by positivity) hle 2
  have h12 : (5 * (K : ℝ) + 1) * ((K : ℝ) + 1) ^ 2 ≤ (6 * S) * S ^ 2 :=
    mul_le_mul ha hb (sq_nonneg _) (by positivity)
  have hpow : (5 * (K : ℝ) + 1) * ((K : ℝ) + 1) ^ 2 * Real.sqrt K ≤ 6 * S ^ 4 := by
    calc
      ((5 * (K : ℝ) + 1) * ((K : ℝ) + 1) ^ 2) * Real.sqrt K
        ≤ ((6 * S) * S ^ 2) * S :=
          mul_le_mul h12 hsqrtK (Real.sqrt_nonneg _) (by positivity)
      _ = 6 * S ^ 4 := by ring
  have hS47 : S ^ 4 ≤ S ^ 7 := pow_le_pow_right₀ hS1 (by norm_num)
  have h4 : (5 * (K : ℝ) + 1) * ((K : ℝ) + 1) ^ 2 * Real.sqrt K ≤ 6 * S ^ 7 := by linarith
  calc
    2 * (5 * (K : ℝ) + 1) * ((K : ℝ) + 1) ^ 2 * Real.sqrt K * Real.log (1 / ε₁)
      = 2 * ((5 * (K : ℝ) + 1) * ((K : ℝ) + 1) ^ 2 * Real.sqrt K) * Real.log (1 / ε₁) := by ring
    _ ≤ 2 * (6 * S ^ 7) * Real.log (1 / ε₁) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 zero_le_two) hl₁.le
    _ = 12 * Real.log (1 / ε₁) * S ^ 7 := by ring

/-- Degree-7 polynomial upper bound on `algorithm1Complexity` in `(K + N + 1)^7` for any inner
iteration count `N₁` and tolerance `0 < ε₂ < 1`. -/
lemma algorithm1Complexity_poly_bound (N₁ K N : ℕ) {ε₂ : ℝ} (hε₂ : 0 < ε₂ ∧ ε₂ < 1) :
    algorithm1Complexity N₁ K N ε₂ ≤
      189 * (N₁ : ℝ) * Real.log (1 / ε₂) * ((K : ℝ) + N + 1) ^ 7 := by
  let S : ℝ := (K : ℝ) + N + 1
  have hN1_le : (N : ℝ) + 1 ≤ S := by
    change (N : ℝ) + 1 ≤ (K : ℝ) + N + 1
    linarith [Nat.cast_nonneg (α := ℝ) K]
  have hl₂ : 0 < Real.log (1 / ε₂) := log_one_div_pos hε₂.1 hε₂.2
  rw [algorithm1Complexity_def, algorithm1PerIterComplexity_def]
  have hN2 : ((N : ℝ) + 1) ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ (by positivity) hN1_le 2
  have ha : 2 * ((N : ℝ) + 1) ^ 2 + 5 * (N : ℝ) + 2 * K + 5 ≤ 7 * S ^ 2 := by
    have hS1 : 1 ≤ S := by
      change 1 ≤ (K : ℝ) + N + 1
      linarith [Nat.cast_nonneg (α := ℝ) K, Nat.cast_nonneg (α := ℝ) N]
    have hS2 : S ≤ S ^ 2 := by nlinarith
    have hlin : 5 * (N : ℝ) + 2 * K + 3 ≤ 5 * S := by
      change 5 * (N : ℝ) + 2 * K + 3 ≤ 5 * ((K : ℝ) + N + 1)
      linarith [Nat.cast_nonneg (α := ℝ) K, Nat.cast_nonneg (α := ℝ) N]
    nlinarith
  have hb : (2 * ((N : ℝ) + 1) ^ 2 + 1) ^ 2 ≤ 9 * S ^ 4 := by
    have hS1 : 1 ≤ S := by
      change 1 ≤ (K : ℝ) + N + 1
      linarith [Nat.cast_nonneg (α := ℝ) K, Nat.cast_nonneg (α := ℝ) N]
    have hle : 2 * ((N : ℝ) + 1) ^ 2 + 1 ≤ 3 * S ^ 2 := by nlinarith
    calc
      (2 * ((N : ℝ) + 1) ^ 2 + 1) ^ 2 ≤ (3 * S ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) hle 2
      _ = 9 * S ^ 4 := by ring
  have hc : Real.sqrt (5 * (N : ℝ) + 2 * K + 4) ≤ 3 * S := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hlin : 5 * (N : ℝ) + 2 * K + 4 ≤ 5 * S := by
      change 5 * (N : ℝ) + 2 * K + 4 ≤ 5 * ((K : ℝ) + N + 1)
      linarith [Nat.cast_nonneg (α := ℝ) K]
    nlinarith
  have hab12 :
      (2 * ((N : ℝ) + 1) ^ 2 + 5 * (N : ℝ) + 2 * K + 5) *
          (2 * ((N : ℝ) + 1) ^ 2 + 1) ^ 2 ≤
        (7 * S ^ 2) * (9 * S ^ 4) :=
    mul_le_mul ha hb (sq_nonneg _) (by positivity)
  have hcore :
      (2 * ((N : ℝ) + 1) ^ 2 + 5 * (N : ℝ) + 2 * K + 5) *
          (2 * ((N : ℝ) + 1) ^ 2 + 1) ^ 2 * Real.sqrt (5 * (N : ℝ) + 2 * K + 4) ≤
        189 * S ^ 7 := by
    calc
      ((2 * ((N : ℝ) + 1) ^ 2 + 5 * (N : ℝ) + 2 * K + 5) *
          (2 * ((N : ℝ) + 1) ^ 2 + 1) ^ 2) * Real.sqrt (5 * (N : ℝ) + 2 * K + 4)
        ≤ ((7 * S ^ 2) * (9 * S ^ 4)) * (3 * S) :=
          mul_le_mul hab12 hc (Real.sqrt_nonneg _) (by positivity)
      _ = 189 * S ^ 7 := by ring
  have hN1_nn : (0 : ℝ) ≤ N₁ := Nat.cast_nonneg N₁
  calc
    (N₁ : ℝ) * ((2 * ((N : ℝ) + 1) ^ 2 + 5 * (N : ℝ) + 2 * K + 5) *
        (2 * ((N : ℝ) + 1) ^ 2 + 1) ^ 2 * Real.sqrt (5 * (N : ℝ) + 2 * K + 4) *
        Real.log (1 / ε₂))
      ≤ (N₁ : ℝ) * ((189 * S ^ 7) * Real.log (1 / ε₂)) := by gcongr
    _ = 189 * (N₁ : ℝ) * Real.log (1 / ε₂) * S ^ 7 := by ring

/-- Degree-7 polynomial upper bound on `bsAllocIpmComplexity` in `(K + N + 1)^7` for any
tolerance `0 < ε₃ < 1`. -/
lemma bsAllocIpmComplexity_poly_bound (K N : ℕ) {ε₃ : ℝ} (hε₃ : 0 < ε₃ ∧ ε₃ < 1) :
    bsAllocIpmComplexity K ε₃ ≤ 9 * Real.log (1 / ε₃) * ((K : ℝ) + N + 1) ^ 7 := by
  let S : ℝ := (K : ℝ) + N + 1
  have hS1 : 1 ≤ S := by
    change 1 ≤ (K : ℝ) + N + 1
    linarith [Nat.cast_nonneg (α := ℝ) K, Nat.cast_nonneg (α := ℝ) N]
  have hl₃ : 0 < Real.log (1 / ε₃) := log_one_div_pos hε₃.1 hε₃.2
  rw [bsAllocIpmComplexity_def]
  have ha : 3 * (K : ℝ) + 2 ≤ 3 * S := by
    change 3 * (K : ℝ) + 2 ≤ 3 * ((K : ℝ) + N + 1)
    linarith [Nat.cast_nonneg (α := ℝ) N]
  have hb : ((K : ℝ) + 1) ^ 2 ≤ S ^ 2 := by
    have hle : (K : ℝ) + 1 ≤ S := by
      change (K : ℝ) + 1 ≤ (K : ℝ) + N + 1
      linarith [Nat.cast_nonneg (α := ℝ) N]
    exact pow_le_pow_left₀ (by positivity) hle 2
  have hc : Real.sqrt (2 * (K : ℝ) + 1) ≤ 3 * S := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hlin : 2 * (K : ℝ) + 1 ≤ 2 * S := by
      change 2 * (K : ℝ) + 1 ≤ 2 * ((K : ℝ) + N + 1)
      linarith [Nat.cast_nonneg (α := ℝ) N]
    nlinarith
  have hab12 : (3 * (K : ℝ) + 2) * ((K : ℝ) + 1) ^ 2 ≤ (3 * S) * S ^ 2 :=
    mul_le_mul ha hb (sq_nonneg _) (by positivity)
  have hpow :
      (3 * (K : ℝ) + 2) * ((K : ℝ) + 1) ^ 2 * Real.sqrt (2 * (K : ℝ) + 1) ≤ 9 * S ^ 4 := by
    calc
      ((3 * (K : ℝ) + 2) * ((K : ℝ) + 1) ^ 2) * Real.sqrt (2 * (K : ℝ) + 1)
        ≤ ((3 * S) * S ^ 2) * (3 * S) :=
          mul_le_mul hab12 hc (Real.sqrt_nonneg _) (by positivity)
      _ = 9 * S ^ 4 := by ring
  have hS47 : S ^ 4 ≤ S ^ 7 := pow_le_pow_right₀ hS1 (by norm_num)
  have h4 :
      (3 * (K : ℝ) + 2) * ((K : ℝ) + 1) ^ 2 * Real.sqrt (2 * (K : ℝ) + 1) ≤ 9 * S ^ 7 := by
    linarith
  calc
    (3 * (K : ℝ) + 2) * ((K : ℝ) + 1) ^ 2 * Real.sqrt (2 * (K : ℝ) + 1) * Real.log (1 / ε₃)
      ≤ (9 * S ^ 7) * Real.log (1 / ε₃) := mul_le_mul_of_nonneg_right h4 hl₃.le
    _ = 9 * Real.log (1 / ε₃) * S ^ 7 := by ring

/-- Degree-7 polynomial upper bound on `algorithm2Complexity` in `(K + N + 1)^7` for any
iteration counts `(N₂, N₁)` and tolerances `0 < ε₁, ε₂, ε₃ < 1`. -/
theorem algorithm2Complexity_poly_bound (N₂ N₁ K N : ℕ) {ε₁ ε₂ ε₃ : ℝ}
    (hε₁ : 0 < ε₁ ∧ ε₁ < 1) (hε₂ : 0 < ε₂ ∧ ε₂ < 1) (hε₃ : 0 < ε₃ ∧ ε₃ < 1) :
    algorithm2Complexity N₂ N₁ K N ε₁ ε₂ ε₃ ≤
      (N₂ : ℝ) * (12 * Real.log (1 / ε₁) + 189 * (N₁ : ℝ) * Real.log (1 / ε₂) + 2 +
        9 * Real.log (1 / ε₃)) * ((K : ℝ) + N + 1) ^ 7 := by
  let S : ℝ := (K : ℝ) + N + 1
  have hS1 : 1 ≤ S := by
    change 1 ≤ (K : ℝ) + N + 1
    linarith [Nat.cast_nonneg (α := ℝ) K, Nat.cast_nonneg (α := ℝ) N]
  have hK_le : (K : ℝ) ≤ S := by
    change (K : ℝ) ≤ (K : ℝ) + N + 1
    linarith [Nat.cast_nonneg (α := ℝ) N]
  have hp1 := sdmaPowerIpmComplexity_poly_bound K N hε₁
  have hp2 := algorithm1Complexity_poly_bound N₁ K N hε₂
  have hp3 := bsAllocIpmComplexity_poly_bound K N hε₃
  have h2K : (2 : ℝ) * K ≤ 2 * S ^ 7 := by
    have hS17 : S ≤ S ^ 7 := by
      calc
        S = S ^ 1 := (pow_one S).symm
        _ ≤ S ^ 7 := pow_le_pow_right₀ hS1 (by norm_num)
    nlinarith
  rw [algorithm2Complexity_def]
  have hN2_nn : (0 : ℝ) ≤ N₂ := Nat.cast_nonneg N₂
  have hsum :
      sdmaPowerIpmComplexity K ε₁ + algorithm1Complexity N₁ K N ε₂ + 2 * (K : ℝ) +
          bsAllocIpmComplexity K ε₃ ≤
        (12 * Real.log (1 / ε₁) + 189 * (N₁ : ℝ) * Real.log (1 / ε₂) + 2 +
          9 * Real.log (1 / ε₃)) * S ^ 7 := by
    linarith
  calc
    (N₂ : ℝ) * (sdmaPowerIpmComplexity K ε₁ + algorithm1Complexity N₁ K N ε₂ + 2 * (K : ℝ) +
        bsAllocIpmComplexity K ε₃)
      ≤ (N₂ : ℝ) * ((12 * Real.log (1 / ε₁) + 189 * (N₁ : ℝ) * Real.log (1 / ε₂) + 2 +
          9 * Real.log (1 / ε₃)) * S ^ 7) := by gcongr
    _ = (N₂ : ℝ) * (12 * Real.log (1 / ε₁) + 189 * (N₁ : ℝ) * Real.log (1 / ε₂) + 2 +
          9 * Real.log (1 / ε₃)) * S ^ 7 := by ring

private lemma nat_pow_seven_le : ∀ n : ℕ, n ^ 7 ≤ 2 ^ (n + 28)
  | 0 => by norm_num
  | k + 1 => by
    rcases le_or_gt k 9 with hk | hk
    · calc
        (k + 1) ^ 7 ≤ 10 ^ 7 := Nat.pow_le_pow_left (by omega) 7
        _ ≤ 2 ^ 28 := by norm_num
        _ ≤ 2 ^ ((k + 1) + 28) := Nat.pow_le_pow_right (by norm_num) (by omega)
    · have ih := nat_pow_seven_le k
      have hk10 : 10 * (k + 1) ≤ 11 * k := by omega
      have hpow : 10 ^ 7 * (k + 1) ^ 7 ≤ 10 ^ 7 * (2 * k ^ 7) := by
        calc
          10 ^ 7 * (k + 1) ^ 7 = (10 * (k + 1)) ^ 7 := by ring
          _ ≤ (11 * k) ^ 7 := Nat.pow_le_pow_left hk10 7
          _ = 11 ^ 7 * k ^ 7 := by ring
          _ ≤ (2 * 10 ^ 7) * k ^ 7 := Nat.mul_le_mul_right _ (by norm_num)
          _ = 10 ^ 7 * (2 * k ^ 7) := by ring
      have hsucc : (k + 1) ^ 7 ≤ 2 * k ^ 7 :=
        Nat.le_of_mul_le_mul_left hpow (by positivity)
      calc
        (k + 1) ^ 7 ≤ 2 * k ^ 7 := hsucc
        _ ≤ 2 * 2 ^ (k + 28) := Nat.mul_le_mul_left _ ih
        _ = 2 ^ ((k + 1) + 28) := by ring

/-- Exponential complexity separation against exhaustive search: for any grid size `G_v ≥ 2`,
`algorithm2Complexity` is strictly smaller than `exhaustiveSearchComplexity Gv K M` once `K` is
sufficiently large relative to `(N₂, N₁, N, ε₁, ε₂, ε₃)`. -/
theorem exhaustiveSearchComplexity_gt_algorithm2 {Gv : ℕ} (hGv : 2 ≤ Gv)
    (N₂ N₁ N M : ℕ) {ε₁ ε₂ ε₃ : ℝ}
    (hε₁ : 0 < ε₁ ∧ ε₁ < 1) (hε₂ : 0 < ε₂ ∧ ε₂ < 1) (hε₃ : 0 < ε₃ ∧ ε₃ < 1) :
    ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K →
      algorithm2Complexity N₂ N₁ K N ε₁ ε₂ ε₃ < exhaustiveSearchComplexity Gv K M := by
  let C : ℝ :=
    max 1 ((N₂ : ℝ) * (12 * Real.log (1 / ε₁) + 189 * (N₁ : ℝ) * Real.log (1 / ε₂) + 2 +
      9 * Real.log (1 / ε₃)))
  obtain ⟨m, hm⟩ := exists_nat_gt C
  refine ⟨m + N + 29, fun K hK ↦ ?_⟩
  have hpoly := algorithm2Complexity_poly_bound N₂ N₁ K N hε₁ hε₂ hε₃
  have hC_ge :
      (N₂ : ℝ) * (12 * Real.log (1 / ε₁) + 189 * (N₁ : ℝ) * Real.log (1 / ε₂) + 2 +
        9 * Real.log (1 / ε₃)) ≤ C := le_max_right _ _
  have hC_pos : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  have hS7_pos : 0 < ((K : ℝ) + N + 1) ^ 7 := by positivity
  have hS_nat : ((K : ℝ) + N + 1) ^ 7 ≤ (2 : ℝ) ^ (K + N + 29) := by
    have hpow := nat_pow_seven_le (K + N + 1)
    have hpowR : (((K + N + 1 : ℕ) : ℝ)) ^ 7 ≤ (2 : ℝ) ^ (K + N + 29) := by
      exact_mod_cast hpow
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_one] at hpowR
    exact hpowR
  have hC_lt : C < (2 : ℝ) ^ m := by
    have hm_lt : (m : ℝ) < (2 : ℝ) ^ m := by exact_mod_cast Nat.lt_two_pow_self
    exact hm.trans hm_lt
  have hexp_le : K + N + 29 + m ≤ 3 * K + 2 * M := by omega
  have h2_le_Gv : (2 : ℝ) ≤ (Gv : ℝ) := by exact_mod_cast hGv
  rw [exhaustiveSearchComplexity_def]
  calc
    algorithm2Complexity N₂ N₁ K N ε₁ ε₂ ε₃
      ≤ (N₂ : ℝ) * (12 * Real.log (1 / ε₁) + 189 * (N₁ : ℝ) * Real.log (1 / ε₂) + 2 +
          9 * Real.log (1 / ε₃)) * ((K : ℝ) + N + 1) ^ 7 := hpoly
    _ ≤ C * ((K : ℝ) + N + 1) ^ 7 := mul_le_mul_of_nonneg_right hC_ge hS7_pos.le
    _ ≤ C * (2 : ℝ) ^ (K + N + 29) := mul_le_mul_of_nonneg_left hS_nat hC_pos.le
    _ < (2 : ℝ) ^ m * (2 : ℝ) ^ (K + N + 29) :=
      mul_lt_mul_of_pos_right hC_lt (by positivity)
    _ = (2 : ℝ) ^ (K + N + 29 + m) := by ring
    _ ≤ (2 : ℝ) ^ (3 * K + 2 * M) := pow_le_pow_right₀ one_le_two hexp_le
    _ ≤ (Gv : ℝ) ^ (3 * K + 2 * M) := pow_le_pow_left₀ (by positivity) h2_le_Gv _

end ComputationalComplexity

end Papers.arxiv_2602_17123

