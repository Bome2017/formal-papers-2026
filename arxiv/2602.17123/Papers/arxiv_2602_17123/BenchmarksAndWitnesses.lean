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

public import Papers.arxiv_2602_17123.ConvergenceComplexity
public import Papers.arxiv_2602_17123.Defs
public import Papers.arxiv_2602_17123.FdmaExtension
public import Papers.arxiv_2602_17123.PowerControl
public import Papers.arxiv_2602_17123.ResourceAllocation
public import Papers.arxiv_2602_17123.StarRisBeamforming

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Benchmark Dominance, Simulation Setup, and Schedule Witnesses

Benchmark scheme comparisons (Reflecting RIS, Transmitting RIS, and Equal-Splitting STAR-RIS),
strict STAR-RIS performance superiority over conventional reflecting-only and transmitting-only
RIS, formalization of the `K = 10, N = 16` Rician simulation network, and explicit non-vacuity
witnesses for `IsSdmaFeasible` and `IsFdmaFeasible`.

## Main declarations

- **Benchmark infimal latency comparisons**: `sdmaInfLatency_le_reflectingRis`,
  `sdmaInfLatency_le_transmittingRis`, `sdmaInfLatency_le_equalSplittingRis`.
- **Strict STAR-RIS superiority and benchmark non-vacuity**:
  `exists_starRis_strictly_outperforms_reflecting_and_transmitting`,
  `starRisAdvantageNetwork_isReflectingRisFeasible_exists`,
  `starRisAdvantageNetwork_isTransmittingRisFeasible_exists`.
- **Simulation network**: `sectionVNetwork`, `sectionVNetwork_card_reflect`,
  `sectionVNetwork_card_transmit`, `sectionVNetwork_isSdmaFeasible_exists`,
  `sectionVNetwork_isEqualSplittingRisFeasible_exists`.
- **Canonical network and schedule witnesses**: `canonicalNetwork`,
  `exists_isSdmaFeasible_witness`, `exists_isFdmaFeasible_witness`.

## Source correspondence

Corresponds to Section V (benchmark schemes and simulation setup) of Sun Mao et al.,
*Resource Allocation for STAR-RIS-enhanced Metaverse Systems with Augmented Reality*,
`arXiv:2602.17123v1`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped ComplexOrder BigOperators Matrix

namespace Papers.arxiv_2602_17123

/-! ### 1. Section V Benchmark Latency Inequalities -/

section BenchmarkComparisons

variable {K N : ℕ} (net : StarRisNetwork K N)

private lemma sdmaLatency_bddBelow [NeZero K] :
    BddBelow (Set.range (fun s : {s : SdmaSchedule K N // IsSdmaFeasible net s} ↦
      maxServiceLatency net s.1)) := by
  refine ⟨net.workload 0 / net.userMaxFreq 0, ?_⟩
  rintro _ ⟨⟨s, hs⟩, rfl⟩
  exact latency_hardware_lower_bound net hs 0

/-- Infimal worst-case SDMA service latency over general passive STAR-RIS configurations is no
greater than over conventional reflecting-only RIS (`γ_{r,n} = 1, γ_{t,n} = 0`) whenever a
reflecting-only schedule is feasible. -/
theorem sdmaInfLatency_le_reflectingRis [NeZero K]
    (hne : ∃ s, IsReflectingRisFeasible net s) :
    (⨅ s : {s : SdmaSchedule K N // IsSdmaFeasible net s}, maxServiceLatency net s.1) ≤
      (⨅ s : {s : SdmaSchedule K N // IsReflectingRisFeasible net s},
        maxServiceLatency net s.1) := by
  let inst : Nonempty {s : SdmaSchedule K N // IsReflectingRisFeasible net s} :=
    ⟨⟨hne.choose, hne.choose_spec⟩⟩
  refine @le_ciInf _ _ _ inst _ _ fun ⟨s, hs⟩ ↦ ?_
  rw [isReflectingRisFeasible_def] at hs
  exact ciInf_le (sdmaLatency_bddBelow net) ⟨s, hs.1⟩

/-- Infimal worst-case SDMA service latency over general passive STAR-RIS configurations is no
greater than over transmitting-only RIS (`γ_{r,n} = 0, γ_{t,n} = 1`) whenever a transmitting-only
schedule is feasible. -/
theorem sdmaInfLatency_le_transmittingRis [NeZero K]
    (hne : ∃ s, IsTransmittingRisFeasible net s) :
    (⨅ s : {s : SdmaSchedule K N // IsSdmaFeasible net s}, maxServiceLatency net s.1) ≤
      (⨅ s : {s : SdmaSchedule K N // IsTransmittingRisFeasible net s},
        maxServiceLatency net s.1) := by
  let inst : Nonempty {s : SdmaSchedule K N // IsTransmittingRisFeasible net s} :=
    ⟨⟨hne.choose, hne.choose_spec⟩⟩
  refine @le_ciInf _ _ _ inst _ _ fun ⟨s, hs⟩ ↦ ?_
  rw [isTransmittingRisFeasible_def] at hs
  exact ciInf_le (sdmaLatency_bddBelow net) ⟨s, hs.1⟩

/-- Infimal worst-case SDMA service latency over general passive STAR-RIS configurations is no
greater than over equal energy-splitting STAR-RIS (`γ_{r,n} = γ_{t,n} = 1/2`) whenever an
equal-splitting schedule is feasible. -/
theorem sdmaInfLatency_le_equalSplittingRis [NeZero K]
    (hne : ∃ s, IsEqualSplittingRisFeasible net s) :
    (⨅ s : {s : SdmaSchedule K N // IsSdmaFeasible net s}, maxServiceLatency net s.1) ≤
      (⨅ s : {s : SdmaSchedule K N // IsEqualSplittingRisFeasible net s},
        maxServiceLatency net s.1) := by
  let inst : Nonempty {s : SdmaSchedule K N // IsEqualSplittingRisFeasible net s} :=
    ⟨⟨hne.choose, hne.choose_spec⟩⟩
  refine @le_ciInf _ _ _ inst _ _ fun ⟨s, hs⟩ ↦ ?_
  rw [isEqualSplittingRisFeasible_def] at hs
  exact ciInf_le (sdmaLatency_bddBelow net) ⟨s, hs.1⟩

end BenchmarkComparisons

/-! ### 2. Strict Superiority of STAR-RIS Over Reflecting-Only and Transmitting-Only RIS -/

/-- Asymmetric two-user network illustrating why simultaneous transmission and reflection strictly
outperforms both reflecting-only RIS (`γ_t = 0`) and transmitting-only RIS (`γ_r = 0`): user `0`
lies in the reflection half-space and user `1` lies in the transmission half-space, both with weak
direct links (`h_{d,k} = 1/10`) and strong STAR-RIS cascade links (`h_r = 10, h_{I,k} = 1`). -/
noncomputable def starRisAdvantageNetwork : StarRisNetwork 2 1 where
  bandwidth := 1
  noisePsd := 1
  switchedCap := 1
  pixelBits := 1
  bsMaxFreq := 2
  space := ![.reflect, .transmit]
  directChannel := ![1 / 10, 1 / 10]
  bsRisChannel := ![10]
  risUserChannel := ![1, 1]
  workload := ![1, 1]
  modelSize := ![1, 1]
  cyclesPerBit := ![1, 1]
  userMaxFreq := ![1, 1]
  userMaxPower := ![1, 1]
  userMaxEnergy := ![200, 200]
  bandwidth_pos := zero_lt_one
  noisePsd_pos := zero_lt_one
  switchedCap_pos := zero_lt_one
  pixelBits_pos := zero_lt_one
  bsMaxFreq_pos := by norm_num
  workload_pos := fun k ↦ by fin_cases k <;> exact zero_lt_one
  modelSize_pos := fun k ↦ by fin_cases k <;> exact zero_lt_one
  cyclesPerBit_pos := fun k ↦ by fin_cases k <;> exact zero_lt_one
  userMaxFreq_pos := fun k ↦ by fin_cases k <;> exact zero_lt_one
  userMaxPower_pos := fun k ↦ by fin_cases k <;> exact zero_lt_one
  userMaxEnergy_pos := fun k ↦ by fin_cases k <;> norm_num

private lemma advantageNetwork_gain_of_amp_zero {cfg : StarRisConfig 1} {k : Fin 2}
    (hamp : cfg.amp (starRisAdvantageNetwork.space k) 0 = 0) :
    effectiveGain starRisAdvantageNetwork cfg k = 1 / 100 := by
  rw [effectiveGain_def, effectiveChannel_eq_sum, Fin.sum_univ_one, StarRisConfig.coeffVec_apply,
    hamp]
  simp only [Real.sqrt_zero, Complex.ofReal_zero, zero_mul, mul_zero, add_zero]
  fin_cases k <;> norm_num [starRisAdvantageNetwork]

private lemma advantageNetwork_gain_equalSplitting (k : Fin 2) :
    25 ≤ effectiveGain starRisAdvantageNetwork (StarRisConfig.equalSplitting 1) k ∧
      effectiveGain starRisAdvantageNetwork (StarRisConfig.equalSplitting 1) k =
        (1 / 10 + 10 * Real.sqrt (1 / 2)) ^ 2 := by
  rw [effectiveGain_def, effectiveChannel_eq_sum, Fin.sum_univ_one]
  have haR : (StarRisConfig.equalSplitting 1).ampReflect 0 = 1 / 2 := rfl
  have haT : (StarRisConfig.equalSplitting 1).ampTransmit 0 = 1 / 2 := rfl
  have hpR : (StarRisConfig.equalSplitting 1).phaseReflect 0 = 0 := rfl
  have hpT : (StarRisConfig.equalSplitting 1).phaseTransmit 0 = 0 := rfl
  have hsq : (1 : ℝ) / 2 ≤ Real.sqrt (1 / 2) := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have hval : (5 : ℝ) ≤ 1 / 10 + 10 * Real.sqrt (1 / 2) := by linarith
  have hnorm :
      ‖(1 / 10 : ℂ) + (Real.sqrt (1 / 2) : ℂ) * 10‖ =
        1 / 10 + 10 * Real.sqrt (1 / 2) := by
    have hre :
        ((1 / 10 : ℂ) + (Real.sqrt (1 / 2) : ℂ) * 10) =
          ((1 / 10 + 10 * Real.sqrt (1 / 2) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hre, Complex.norm_of_nonneg (by linarith)]
  rcases k with ⟨_ | n, hk⟩
  · have hk0 : (⟨0, hk⟩ : Fin 2) = 0 := rfl
    rw [hk0]
    have hsp : starRisAdvantageNetwork.space 0 = .reflect := rfl
    have hd : starRisAdvantageNetwork.directChannel 0 = 1 / 10 := rfl
    have hr : starRisAdvantageNetwork.bsRisChannel 0 = 10 := rfl
    have hi : starRisAdvantageNetwork.risUserChannel 0 0 = 1 := rfl
    rw [hsp, StarRisConfig.coeffVec_apply, StarRisConfig.amp_reflect, StarRisConfig.phase_reflect,
      haR, hpR, hd, hr, hi]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, star_ofNat]
    have hcomm :
        (1 / 10 : ℂ) + (10 : ℂ) * (Real.sqrt (1 / 2) : ℂ) =
          (1 / 10 : ℂ) + (Real.sqrt (1 / 2) : ℂ) * 10 := by
      ring
    rw [hcomm, hnorm]
    exact ⟨by nlinarith, rfl⟩
  · obtain rfl : n = 0 := by omega
    have hk1 : (⟨1, hk⟩ : Fin 2) = 1 := rfl
    rw [hk1]
    have hsp : starRisAdvantageNetwork.space 1 = .transmit := rfl
    have hd : starRisAdvantageNetwork.directChannel 1 = 1 / 10 := rfl
    have hr : starRisAdvantageNetwork.bsRisChannel 0 = 10 := rfl
    have hi : starRisAdvantageNetwork.risUserChannel 1 0 = 1 := rfl
    rw [hsp, StarRisConfig.coeffVec_apply, StarRisConfig.amp_transmit, StarRisConfig.phase_transmit,
      haT, hpT, hd, hr, hi]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, star_ofNat]
    have hcomm :
        (1 / 10 : ℂ) + (10 : ℂ) * (Real.sqrt (1 / 2) : ℂ) =
          (1 / 10 : ℂ) + (Real.sqrt (1 / 2) : ℂ) * 10 := by
      ring
    rw [hcomm, hnorm]
    exact ⟨by nlinarith, rfl⟩

private lemma advantageNetwork_latency_lower_bound_of_user_gain
    {s : SdmaSchedule 2 1} (hs : IsSdmaFeasible starRisAdvantageNetwork s)
    {k : Fin 2} (hk : effectiveGain starRisAdvantageNetwork s.cfg k = 1 / 100) :
    4 < maxServiceLatency starRisAdvantageNetwork s := by
  have hp_le : s.p k ≤ 1 := by
    have h := (hs.2.1 k).2
    fin_cases k <;> simpa [starRisAdvantageNetwork] using h
  have hp_nn : 0 ≤ s.p k := (hs.2.1 k).1
  have hint_ge : 1 ≤ sdmaInterference starRisAdvantageNetwork s.p s.cfg k := by
    rw [sdmaInterference_def]
    have hsum : 0 ≤ ∑ j ∈ Finset.univ.erase k,
        s.p j * effectiveGain starRisAdvantageNetwork s.cfg j :=
      Finset.sum_nonneg fun j _ ↦
        mul_nonneg (hs.2.1 j).1 (effectiveGain_nonneg starRisAdvantageNetwork s.cfg j)
    have hbn : starRisAdvantageNetwork.bandwidth * starRisAdvantageNetwork.noisePsd = 1 := by
      norm_num [starRisAdvantageNetwork]
    linarith
  have h2pow : ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
    norm_num
  have hbase : (101 / 100 : ℝ) < (2 : ℝ) ^ ((1 : ℝ) / 4) := by
    refine lt_of_pow_lt_pow_left₀ 4 (by positivity) ?_
    rw [h2pow]
    norm_num
  have hrate_lt : sdmaRate starRisAdvantageNetwork s.p s.cfg k < 1 / 4 := by
    rw [sdmaRate_def]
    have hB : starRisAdvantageNetwork.bandwidth = 1 := rfl
    rw [hB, one_mul, hk]
    have hsinr_le : s.p k * (1 / 100) / sdmaInterference starRisAdvantageNetwork s.p s.cfg k ≤
        1 / 100 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    have hlog_lt :
        Real.logb 2 (1 + s.p k * (1 / 100) / sdmaInterference starRisAdvantageNetwork s.p s.cfg k) <
          Real.logb 2 ((2 : ℝ) ^ ((1 : ℝ) / 4)) :=
      Real.logb_lt_logb one_lt_two
        (add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (by positivity) (by linarith)))
        (by linarith)
    rwa [Real.logb_rpow zero_lt_two (by norm_num)] at hlog_lt
  have hcomm_gt : 4 < commLatency starRisAdvantageNetwork s.p s.cfg k := by
    rw [commLatency_def]
    have hnum :
        starRisAdvantageNetwork.pixelBits * starRisAdvantageNetwork.modelSize k ^ 2 = 1 := by
      fin_cases k <;> norm_num [starRisAdvantageNetwork]
    rw [hnum, lt_div_iff₀ (hs.2.2.1 k)]
    linarith
  have hloc_nn : 0 ≤ localLatency starRisAdvantageNetwork s.fL k := by
    rw [localLatency_def]
    exact div_nonneg (starRisAdvantageNetwork.workload_pos k).le (hs.1 k).1.le
  have hedge_nn : 0 ≤ edgeLatency starRisAdvantageNetwork s.fS k := by
    rw [edgeLatency_def]
    exact div_nonneg
      (mul_nonneg (mul_nonneg starRisAdvantageNetwork.pixelBits_pos.le (sq_nonneg _))
        (starRisAdvantageNetwork.cyclesPerBit_pos k).le)
      (hs.2.2.2.2.2 k).le
  have htot := totalLatency_le_maxServiceLatency starRisAdvantageNetwork s k
  rw [totalLatency_def] at htot
  linarith

/-- **Strict superiority of STAR-RIS over Reflecting-Only and Transmitting-Only RIS**: there exists
a passive STAR-RIS network with both reflection and transmission AR users and an explicitly
constructed feasible schedule `sStar` whose worst-case service latency is strictly lower than that
of **every** feasible reflecting-only schedule (`γ_t = 0`) and **every** feasible transmitting-only
schedule (`γ_r = 0`). -/
theorem exists_starRis_strictly_outperforms_reflecting_and_transmitting :
    ∃ sStar : SdmaSchedule 2 1,
      IsSdmaFeasible starRisAdvantageNetwork sStar ∧
      (∀ sRefl : SdmaSchedule 2 1,
        IsReflectingRisFeasible starRisAdvantageNetwork sRefl →
        maxServiceLatency starRisAdvantageNetwork sStar <
          maxServiceLatency starRisAdvantageNetwork sRefl) ∧
      (∀ sTrans : SdmaSchedule 2 1,
        IsTransmittingRisFeasible starRisAdvantageNetwork sTrans →
        maxServiceLatency starRisAdvantageNetwork sStar <
          maxServiceLatency starRisAdvantageNetwork sTrans) := by
  let sStar : SdmaSchedule 2 1 := {
    fL := ![1, 1]
    p := ![1, 1]
    cfg := StarRisConfig.equalSplitting 1
    fS := ![1, 1]
  }
  set G : ℝ := (1 / 10 + 10 * Real.sqrt (1 / 2)) ^ 2
  have hG25 : 25 ≤ G := by
    have h25 := (advantageNetwork_gain_equalSplitting 0).1
    rw [(advantageNetwork_gain_equalSplitting 0).2] at h25
    exact h25
  have hgain_eq : ∀ k : Fin 2, effectiveGain starRisAdvantageNetwork sStar.cfg k = G :=
    fun k ↦ (advantageNetwork_gain_equalSplitting k).2
  have hint_eq : ∀ k : Fin 2,
      sdmaInterference starRisAdvantageNetwork sStar.p sStar.cfg k = 1 + G := by
    intro k
    rw [sdmaInterference_def]
    have hbn : starRisAdvantageNetwork.bandwidth * starRisAdvantageNetwork.noisePsd = 1 := by
      norm_num [starRisAdvantageNetwork]
    rcases k with ⟨_ | n, hk⟩
    · have hk0 : (⟨0, hk⟩ : Fin 2) = 0 := rfl
      have herase : Finset.univ.erase (0 : Fin 2) = {1} := by decide
      rw [hk0, herase, Finset.sum_singleton]
      simp [sStar, hgain_eq 1, hbn]
      ring
    · obtain rfl : n = 0 := by omega
      have hk1 : (⟨1, hk⟩ : Fin 2) = 1 := rfl
      have herase : Finset.univ.erase (1 : Fin 2) = {0} := by decide
      rw [hk1, herase, Finset.sum_singleton]
      simp [sStar, hgain_eq 0, hbn]
      ring
  have h2pow : ((2 : ℝ) ^ ((1 : ℝ) / 2)) ^ (2 : ℕ) = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
    norm_num
  have hbase : (2 : ℝ) ^ ((1 : ℝ) / 2) < 3 / 2 := by
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [h2pow]
    norm_num
  have hrate_gt : ∀ k : Fin 2, 1 / 2 < sdmaRate starRisAdvantageNetwork sStar.p sStar.cfg k := by
    intro k
    rw [sdmaRate_def]
    have hB : starRisAdvantageNetwork.bandwidth = 1 := rfl
    have hpk : sStar.p k = 1 := by fin_cases k <;> rfl
    rw [hB, one_mul, hpk, one_mul, hgain_eq k, hint_eq k]
    have hsinr_gt : 1 / 2 < G / (1 + G) := (lt_div_iff₀ (by linarith)).mpr (by linarith)
    have hlog_gt :
        Real.logb 2 ((2 : ℝ) ^ ((1 : ℝ) / 2)) < Real.logb 2 (1 + G / (1 + G)) :=
      Real.logb_lt_logb one_lt_two (by positivity) (by linarith)
    rwa [Real.logb_rpow zero_lt_two (by norm_num)] at hlog_gt
  have hcomm_lt : ∀ k : Fin 2, commLatency starRisAdvantageNetwork sStar.p sStar.cfg k < 2 := by
    intro k
    rw [commLatency_def]
    have hnum :
        starRisAdvantageNetwork.pixelBits * starRisAdvantageNetwork.modelSize k ^ 2 = 1 := by
      fin_cases k <;> norm_num [starRisAdvantageNetwork]
    rw [hnum, div_lt_iff₀ (by linarith [hrate_gt k])]
    linarith [hrate_gt k]
  have hfeas : IsSdmaFeasible starRisAdvantageNetwork sStar := by
    rw [isSdmaFeasible_def]
    refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun k ↦ by linarith [hrate_gt k], fun k ↦ ?_, ?_, fun k ↦ ?_⟩
    · fin_cases k <;> norm_num [sStar, starRisAdvantageNetwork]
    · fin_cases k <;> norm_num [sStar, starRisAdvantageNetwork]
    · rw [totalEnergy_def, commEnergy_eq_div, localEnergy_def]
      have hcommE :
          starRisAdvantageNetwork.pixelBits * sStar.p k *
              starRisAdvantageNetwork.modelSize k ^ 2 /
                sdmaRate starRisAdvantageNetwork sStar.p sStar.cfg k =
            commLatency starRisAdvantageNetwork sStar.p sStar.cfg k := by
        rw [commLatency_def]
        have hpk : sStar.p k = 1 := by fin_cases k <;> rfl
        rw [hpk, mul_one]
      rw [hcommE]
      have hlocE :
          starRisAdvantageNetwork.switchedCap * starRisAdvantageNetwork.workload k *
              sStar.fL k ^ 2 = 1 := by
        fin_cases k <;> norm_num [sStar, starRisAdvantageNetwork]
      have hEmax : starRisAdvantageNetwork.userMaxEnergy k = 200 := by
        fin_cases k <;> norm_num [starRisAdvantageNetwork]
      linarith [hcomm_lt k]
    · norm_num [sStar, starRisAdvantageNetwork, Fin.sum_univ_two]
    · fin_cases k <;> norm_num [sStar]
  have hlat_lt : maxServiceLatency starRisAdvantageNetwork sStar < 4 := by
    rw [maxServiceLatency_def, Finset.sup'_lt_iff]
    intro k _
    rw [totalLatency_def]
    have hloc : localLatency starRisAdvantageNetwork sStar.fL k = 1 := by
      rw [localLatency_def]
      fin_cases k <;> norm_num [sStar, starRisAdvantageNetwork]
    have hedge : edgeLatency starRisAdvantageNetwork sStar.fS k = 1 := by
      rw [edgeLatency_def]
      fin_cases k <;> norm_num [sStar, starRisAdvantageNetwork]
    linarith [hcomm_lt k]
  refine ⟨sStar, hfeas, fun sRefl hsRefl ↦ ?_, fun sTrans hsTrans ↦ ?_⟩
  · rw [isReflectingRisFeasible_def] at hsRefl
    have hsp : starRisAdvantageNetwork.space 1 = .transmit := rfl
    have hamp : sRefl.cfg.amp (starRisAdvantageNetwork.space 1) 0 = 0 := by
      rw [hsp, StarRisConfig.amp_transmit]
      exact (hsRefl.2 0).2
    have hgain1 := advantageNetwork_gain_of_amp_zero hamp
    exact hlat_lt.trans (advantageNetwork_latency_lower_bound_of_user_gain hsRefl.1 hgain1)
  · rw [isTransmittingRisFeasible_def] at hsTrans
    have hsp : starRisAdvantageNetwork.space 0 = .reflect := rfl
    have hamp : sTrans.cfg.amp (starRisAdvantageNetwork.space 0) 0 = 0 := by
      rw [hsp, StarRisConfig.amp_reflect]
      exact (hsTrans.2 0).1
    have hgain0 := advantageNetwork_gain_of_amp_zero hamp
    exact hlat_lt.trans (advantageNetwork_latency_lower_bound_of_user_gain hsTrans.1 hgain0)

private lemma logb_two_one_add_ge {x : ℝ} (hx : 0 < x) :
    x / ((7 / 10 : ℝ) * (1 + x)) ≤ Real.logb 2 (1 + x) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_lt : Real.log 2 < 7 / 10 := by linarith [Real.log_two_lt_d9]
  have hlog_ge : x / (1 + x) ≤ Real.log (1 + x) := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith : (0 : ℝ) < 1 + x))
    rw [Real.log_inv] at h
    have hident : 1 - (1 + x)⁻¹ = x / (1 + x) := by
      have hne : (1 + x : ℝ) ≠ 0 := by linarith
      field_simp
      ring
    linarith
  rw [Real.logb]
  calc
    x / ((7 / 10 : ℝ) * (1 + x))
      = (x / (1 + x)) / (7 / 10 : ℝ) := by rw [div_div, mul_comm]
    _ ≤ (x / (1 + x)) / Real.log 2 :=
        div_le_div_of_nonneg_left (by positivity) hlog2_pos hlog2_lt.le
    _ ≤ Real.log (1 + x) / Real.log 2 :=
        div_le_div_of_nonneg_right hlog_ge hlog2_pos.le

private lemma advantageNetwork_gain_reflectingOnly_zero :
    effectiveGain starRisAdvantageNetwork (StarRisConfig.reflectingOnly 1) 0 = 10201 / 100 := by
  rw [effectiveGain_def, effectiveChannel_eq_sum, Fin.sum_univ_one]
  have hsp : starRisAdvantageNetwork.space 0 = .reflect := rfl
  have hd : starRisAdvantageNetwork.directChannel 0 = 1 / 10 := rfl
  have hr : starRisAdvantageNetwork.bsRisChannel 0 = 10 := rfl
  have hi : starRisAdvantageNetwork.risUserChannel 0 0 = 1 := rfl
  have ha : (StarRisConfig.reflectingOnly 1).ampReflect 0 = 1 := rfl
  have hp : (StarRisConfig.reflectingOnly 1).phaseReflect 0 = 0 := rfl
  rw [hsp, StarRisConfig.coeffVec_apply, StarRisConfig.amp_reflect, StarRisConfig.phase_reflect,
    ha, hp, hd, hr, hi]
  simp only [Real.sqrt_one, Complex.ofReal_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    mul_one, star_ofNat]
  have hsum : (1 / 10 : ℂ) + (10 : ℂ) = ((101 / 10 : ℝ) : ℂ) := by push_cast; ring
  rw [hsum, Complex.norm_of_nonneg (by norm_num)]
  norm_num

private lemma advantageNetwork_gain_transmittingOnly_one :
    effectiveGain starRisAdvantageNetwork (StarRisConfig.transmittingOnly 1) 1 = 10201 / 100 := by
  rw [effectiveGain_def, effectiveChannel_eq_sum, Fin.sum_univ_one]
  have hsp : starRisAdvantageNetwork.space 1 = .transmit := rfl
  have hd : starRisAdvantageNetwork.directChannel 1 = 1 / 10 := rfl
  have hr : starRisAdvantageNetwork.bsRisChannel 0 = 10 := rfl
  have hi : starRisAdvantageNetwork.risUserChannel 1 0 = 1 := rfl
  have ha : (StarRisConfig.transmittingOnly 1).ampTransmit 0 = 1 := rfl
  have hp : (StarRisConfig.transmittingOnly 1).phaseTransmit 0 = 0 := rfl
  rw [hsp, StarRisConfig.coeffVec_apply, StarRisConfig.amp_transmit, StarRisConfig.phase_transmit,
    ha, hp, hd, hr, hi]
  simp only [Real.sqrt_one, Complex.ofReal_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    mul_one, star_ofNat]
  have hsum : (1 / 10 : ℂ) + (10 : ℂ) = ((101 / 10 : ℝ) : ℂ) := by push_cast; ring
  rw [hsum, Complex.norm_of_nonneg (by norm_num)]
  norm_num

/-- Explicit non-vacuity witness for `IsReflectingRisFeasible` on `starRisAdvantageNetwork`,
confirming that the reflecting-only comparison in
`exists_starRis_strictly_outperforms_reflecting_and_transmitting` and
`sdmaInfLatency_le_reflectingRis` ranges over a non-empty feasible set. -/
theorem starRisAdvantageNetwork_isReflectingRisFeasible_exists :
    ∃ s : SdmaSchedule 2 1, IsReflectingRisFeasible starRisAdvantageNetwork s := by
  let sRefl : SdmaSchedule 2 1 := {
    fL := ![1, 1]
    p := ![1 / 1000, 1]
    cfg := StarRisConfig.reflectingOnly 1
    fS := ![1, 1]
  }
  have hg0 : effectiveGain starRisAdvantageNetwork sRefl.cfg 0 = 10201 / 100 :=
    advantageNetwork_gain_reflectingOnly_zero
  have hg1 : effectiveGain starRisAdvantageNetwork sRefl.cfg 1 = 1 / 100 :=
    advantageNetwork_gain_of_amp_zero (by rfl)
  have hI0 : sdmaInterference starRisAdvantageNetwork sRefl.p sRefl.cfg 0 = 101 / 100 := by
    rw [sdmaInterference_def]
    have herase : Finset.univ.erase (0 : Fin 2) = {1} := by decide
    rw [herase, Finset.sum_singleton]
    have hp1 : sRefl.p 1 = 1 := rfl
    rw [hp1, hg1]
    norm_num [starRisAdvantageNetwork]
  have hI1 : sdmaInterference starRisAdvantageNetwork sRefl.p sRefl.cfg 1 = 110201 / 100000 := by
    rw [sdmaInterference_def]
    have herase : Finset.univ.erase (1 : Fin 2) = {0} := by decide
    rw [herase, Finset.sum_singleton]
    have hp0 : sRefl.p 0 = 1 / 1000 := rfl
    rw [hp0, hg0]
    norm_num [starRisAdvantageNetwork]
  have hr0 : (1 : ℝ) / 10 ≤ sdmaRate starRisAdvantageNetwork sRefl.p sRefl.cfg 0 := by
    rw [sdmaRate_def, hI0, hg0]
    have hB : starRisAdvantageNetwork.bandwidth = 1 := rfl
    have hp0 : sRefl.p 0 = 1 / 1000 := rfl
    rw [hB, one_mul, hp0, show (1 / 1000 : ℝ) * (10201 / 100) / (101 / 100) = 101 / 1000 by
      norm_num]
    have hlb := logb_two_one_add_ge (show (0 : ℝ) < 101 / 1000 by norm_num)
    linarith
  have hr1 : (1 : ℝ) / 150 ≤ sdmaRate starRisAdvantageNetwork sRefl.p sRefl.cfg 1 := by
    rw [sdmaRate_def, hI1, hg1]
    have hB : starRisAdvantageNetwork.bandwidth = 1 := rfl
    have hp1 : sRefl.p 1 = 1 := rfl
    rw [hB, one_mul, hp1, show (1 : ℝ) * (1 / 100) / (110201 / 100000) = 1000 / 110201 by
      norm_num]
    have hlb := logb_two_one_add_ge (show (0 : ℝ) < 1000 / 110201 by norm_num)
    linarith
  refine ⟨sRefl, ?_, StarRisConfig.reflectingOnly_isReflectingOnly 1⟩
  rw [isSdmaFeasible_def]
  refine ⟨fun k ↦ by fin_cases k <;> norm_num [sRefl, starRisAdvantageNetwork],
    fun k ↦ by fin_cases k <;> norm_num [sRefl, starRisAdvantageNetwork],
    fun k ↦ by
      obtain rfl | rfl : k = 0 ∨ k = 1 := by fin_cases k <;> simp
      · linarith
      · linarith,
    fun k ↦ ?_,
    by norm_num [sRefl, starRisAdvantageNetwork, Fin.sum_univ_two],
    fun k ↦ by fin_cases k <;> norm_num [sRefl]⟩
  rw [totalEnergy_def, commEnergy_eq_div, localEnergy_def]
  obtain rfl | rfl : k = 0 ∨ k = 1 := by fin_cases k <;> simp
  · have hloc : starRisAdvantageNetwork.switchedCap * sRefl.fL 0 ^ 2 *
        starRisAdvantageNetwork.workload 0 = 1 := by norm_num [sRefl, starRisAdvantageNetwork]
    have hnum : starRisAdvantageNetwork.pixelBits * sRefl.p 0 *
        starRisAdvantageNetwork.modelSize 0 ^ 2 = 1 / 1000 := by
      norm_num [sRefl, starRisAdvantageNetwork]
    have hEmax : starRisAdvantageNetwork.userMaxEnergy 0 = 200 := rfl
    have hdiv : (1 / 1000 : ℝ) / sdmaRate starRisAdvantageNetwork sRefl.p sRefl.cfg 0 ≤
      1 / 100 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    rw [hloc, hnum, hEmax]
    linarith
  · have hloc : starRisAdvantageNetwork.switchedCap * sRefl.fL 1 ^ 2 *
        starRisAdvantageNetwork.workload 1 = 1 := by norm_num [sRefl, starRisAdvantageNetwork]
    have hnum : starRisAdvantageNetwork.pixelBits * sRefl.p 1 *
        starRisAdvantageNetwork.modelSize 1 ^ 2 = 1 := by
      norm_num [sRefl, starRisAdvantageNetwork]
    have hEmax : starRisAdvantageNetwork.userMaxEnergy 1 = 200 := rfl
    have hdiv : (1 : ℝ) / sdmaRate starRisAdvantageNetwork sRefl.p sRefl.cfg 1 ≤ 150 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    rw [hloc, hnum, hEmax]
    linarith

/-- Explicit non-vacuity witness for `IsTransmittingRisFeasible` on `starRisAdvantageNetwork`,
confirming that the transmitting-only comparison in
`exists_starRis_strictly_outperforms_reflecting_and_transmitting` and
`sdmaInfLatency_le_transmittingRis` ranges over a non-empty feasible set. -/
theorem starRisAdvantageNetwork_isTransmittingRisFeasible_exists :
    ∃ s : SdmaSchedule 2 1, IsTransmittingRisFeasible starRisAdvantageNetwork s := by
  let sTrans : SdmaSchedule 2 1 := {
    fL := ![1, 1]
    p := ![1, 1 / 1000]
    cfg := StarRisConfig.transmittingOnly 1
    fS := ![1, 1]
  }
  have hg0 : effectiveGain starRisAdvantageNetwork sTrans.cfg 0 = 1 / 100 :=
    advantageNetwork_gain_of_amp_zero (by rfl)
  have hg1 : effectiveGain starRisAdvantageNetwork sTrans.cfg 1 = 10201 / 100 :=
    advantageNetwork_gain_transmittingOnly_one
  have hI0 : sdmaInterference starRisAdvantageNetwork sTrans.p sTrans.cfg 0 = 110201 / 100000 := by
    rw [sdmaInterference_def]
    have herase : Finset.univ.erase (0 : Fin 2) = {1} := by decide
    rw [herase, Finset.sum_singleton]
    have hp1 : sTrans.p 1 = 1 / 1000 := rfl
    rw [hp1, hg1]
    norm_num [starRisAdvantageNetwork]
  have hI1 : sdmaInterference starRisAdvantageNetwork sTrans.p sTrans.cfg 1 = 101 / 100 := by
    rw [sdmaInterference_def]
    have herase : Finset.univ.erase (1 : Fin 2) = {0} := by decide
    rw [herase, Finset.sum_singleton]
    have hp0 : sTrans.p 0 = 1 := rfl
    rw [hp0, hg0]
    norm_num [starRisAdvantageNetwork]
  have hr0 : (1 : ℝ) / 150 ≤ sdmaRate starRisAdvantageNetwork sTrans.p sTrans.cfg 0 := by
    rw [sdmaRate_def, hI0, hg0]
    have hB : starRisAdvantageNetwork.bandwidth = 1 := rfl
    have hp0 : sTrans.p 0 = 1 := rfl
    rw [hB, one_mul, hp0, show (1 : ℝ) * (1 / 100) / (110201 / 100000) = 1000 / 110201 by
      norm_num]
    have hlb := logb_two_one_add_ge (show (0 : ℝ) < 1000 / 110201 by norm_num)
    linarith
  have hr1 : (1 : ℝ) / 10 ≤ sdmaRate starRisAdvantageNetwork sTrans.p sTrans.cfg 1 := by
    rw [sdmaRate_def, hI1, hg1]
    have hB : starRisAdvantageNetwork.bandwidth = 1 := rfl
    have hp1 : sTrans.p 1 = 1 / 1000 := rfl
    rw [hB, one_mul, hp1, show (1 / 1000 : ℝ) * (10201 / 100) / (101 / 100) = 101 / 1000 by
      norm_num]
    have hlb := logb_two_one_add_ge (show (0 : ℝ) < 101 / 1000 by norm_num)
    linarith
  refine ⟨sTrans, ?_, StarRisConfig.transmittingOnly_isTransmittingOnly 1⟩
  rw [isSdmaFeasible_def]
  refine ⟨fun k ↦ by fin_cases k <;> norm_num [sTrans, starRisAdvantageNetwork],
    fun k ↦ by fin_cases k <;> norm_num [sTrans, starRisAdvantageNetwork],
    fun k ↦ by
      obtain rfl | rfl : k = 0 ∨ k = 1 := by fin_cases k <;> simp
      · linarith
      · linarith,
    fun k ↦ ?_,
    by norm_num [sTrans, starRisAdvantageNetwork, Fin.sum_univ_two],
    fun k ↦ by fin_cases k <;> norm_num [sTrans]⟩
  rw [totalEnergy_def, commEnergy_eq_div, localEnergy_def]
  obtain rfl | rfl : k = 0 ∨ k = 1 := by fin_cases k <;> simp
  · have hloc : starRisAdvantageNetwork.switchedCap * sTrans.fL 0 ^ 2 *
        starRisAdvantageNetwork.workload 0 = 1 := by norm_num [sTrans, starRisAdvantageNetwork]
    have hnum : starRisAdvantageNetwork.pixelBits * sTrans.p 0 *
        starRisAdvantageNetwork.modelSize 0 ^ 2 = 1 := by
      norm_num [sTrans, starRisAdvantageNetwork]
    have hEmax : starRisAdvantageNetwork.userMaxEnergy 0 = 200 := rfl
    have hdiv : (1 : ℝ) / sdmaRate starRisAdvantageNetwork sTrans.p sTrans.cfg 0 ≤ 150 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    rw [hloc, hnum, hEmax]
    linarith
  · have hloc : starRisAdvantageNetwork.switchedCap * sTrans.fL 1 ^ 2 *
        starRisAdvantageNetwork.workload 1 = 1 := by norm_num [sTrans, starRisAdvantageNetwork]
    have hnum : starRisAdvantageNetwork.pixelBits * sTrans.p 1 *
        starRisAdvantageNetwork.modelSize 1 ^ 2 = 1 / 1000 := by
      norm_num [sTrans, starRisAdvantageNetwork]
    have hEmax : starRisAdvantageNetwork.userMaxEnergy 1 = 200 := rfl
    have hdiv : (1 / 1000 : ℝ) / sdmaRate starRisAdvantageNetwork sTrans.p sTrans.cfg 1 ≤
      1 / 100 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    rw [hloc, hnum, hEmax]
    linarith

/-! ### 3. Section V Simulation Setup (`K = 10, N = 16`) -/

/-- Deterministic LoS realization (`nlos = 0`) of the Section V `K = 10`, `N = 16` Rician fading
channel parameters, with `K_r = 5` reflection users in `[8, 10] × [0, 2]` and `K_t = 5`
transmission users in `[10, 12] × [0, 2]`, BS at `[0, 10]`, STAR-RIS at `[10, 0]`, `ρ = -30 dB`,
`ι_r = ι_I = 2`, `ι_d = 3`, `ς = 3`, `B = 50 MHz`, `δ² = 10^{-13} W/Hz`, `p_{k,max} = 1 W`,
`d_k = 150` pixels, `c_k = 1000`, `w_k = 5 × 10^7` cycles, `β = 25`, `κ = 10^{-27}`,
`f_{k,max} = 1 GHz`, `F = 20 GHz`, and `E_{k,max} = 2 J`. -/
noncomputable def sectionVNetwork : StarRisNetwork 10 16 where
  bandwidth := 50 * 10 ^ 6
  noisePsd := 10 ^ (-13 : ℝ)
  switchedCap := 10 ^ (-27 : ℝ)
  pixelBits := 25
  bsMaxFreq := 20 * 10 ^ 9
  space := fun k ↦ if (k : ℕ) < 5 then .reflect else .transmit
  directChannel := fun _ ↦ ricianChannel (10 ^ (-3 : ℝ)) (Real.sqrt 162) 3 3 0
  bsRisChannel := ricianChannelVec 16 (10 ^ (-3 : ℝ)) (10 * Real.sqrt 2) 2 3 (fun _ ↦ 0)
  risUserChannel := fun _ ↦ ricianChannelVec 16 (10 ^ (-3 : ℝ)) (Real.sqrt 2) 2 3 (fun _ ↦ 0)
  workload := fun _ ↦ 5 * 10 ^ 7
  modelSize := fun _ ↦ 150
  cyclesPerBit := fun _ ↦ 1000
  userMaxFreq := fun _ ↦ 10 ^ 9
  userMaxPower := fun _ ↦ 1
  userMaxEnergy := fun _ ↦ 2
  bandwidth_pos := by norm_num
  noisePsd_pos := by positivity
  switchedCap_pos := by positivity
  pixelBits_pos := by norm_num
  bsMaxFreq_pos := by norm_num
  workload_pos := fun _ ↦ by norm_num
  modelSize_pos := fun _ ↦ by norm_num
  cyclesPerBit_pos := fun _ ↦ by norm_num
  userMaxFreq_pos := fun _ ↦ by norm_num
  userMaxPower_pos := fun _ ↦ by norm_num
  userMaxEnergy_pos := fun _ ↦ by norm_num

/-- `sectionVNetwork` has `K_r = 5` AR users in the reflection half-space. -/
theorem sectionVNetwork_card_reflect :
    (Finset.univ.filter (fun k ↦ sectionVNetwork.space k = .reflect)).card = 5 := by
  decide

/-- `sectionVNetwork` has `K_t = 5` AR users in the transmission half-space. -/
theorem sectionVNetwork_card_transmit :
    (Finset.univ.filter (fun k ↦ sectionVNetwork.space k = .transmit)).card = 5 := by
  decide

private lemma ricianChannel_zero_eq (ρ d ι ς : ℝ) :
    ricianChannel ρ d ι ς 0 =
      ((Real.sqrt (ρ * d ^ (-ι)) * Real.sqrt (ς / (ς + 1)) : ℝ) : ℂ) := by
  rw [ricianChannel_def]
  simp only [mul_zero, add_zero, Complex.ofReal_mul]

private noncomputable def sectionVDualSchedule : SdmaSchedule 10 16 where
  fL := fun _ ↦ 10 ^ 9
  p := fun _ ↦ 10 ^ (-8 : ℝ)
  cfg := StarRisConfig.equalSplitting 16
  fS := fun _ ↦ 2 * 10 ^ 9

private noncomputable def sectionVG0 : ℝ :=
  (Real.sqrt (10 ^ (-3 : ℝ) * (Real.sqrt 162) ^ (-3 : ℝ)) * Real.sqrt (3 / 4) +
    16 * Real.sqrt (1 / 2) *
      (Real.sqrt (10 ^ (-3 : ℝ) * (10 * Real.sqrt 2) ^ (-2 : ℝ)) * Real.sqrt (3 / 4)) *
      (Real.sqrt (10 ^ (-3 : ℝ) * (Real.sqrt 2) ^ (-2 : ℝ)) * Real.sqrt (3 / 4))) ^ 2

private lemma sectionVNetwork_gain_eq (k : Fin 10) :
    effectiveGain sectionVNetwork sectionVDualSchedule.cfg k = sectionVG0 := by
  set cD : ℝ := Real.sqrt (10 ^ (-3 : ℝ) * (Real.sqrt 162) ^ (-3 : ℝ)) * Real.sqrt (3 / 4)
  set cR : ℝ := Real.sqrt (10 ^ (-3 : ℝ) * (10 * Real.sqrt 2) ^ (-2 : ℝ)) * Real.sqrt (3 / 4)
  set cI : ℝ := Real.sqrt (10 ^ (-3 : ℝ) * (Real.sqrt 2) ^ (-2 : ℝ)) * Real.sqrt (3 / 4)
  rw [effectiveGain_def, effectiveChannel_eq_sum]
  have hdirect : sectionVNetwork.directChannel k = (cD : ℂ) := by
    dsimp only [sectionVNetwork, cD]
    rw [ricianChannel_zero_eq]
    norm_num
  have hbs : ∀ n : Fin 16, sectionVNetwork.bsRisChannel n = (cR : ℂ) := by
    intro n
    have hbs_eq :
        sectionVNetwork.bsRisChannel n =
          ricianChannelVec 16 (10 ^ (-3 : ℝ)) (10 * Real.sqrt 2) 2 3 0 n := rfl
    rw [hbs_eq, ricianChannelVec_def]
    simp only [Pi.zero_apply]
    dsimp only [cR]
    rw [ricianChannel_zero_eq]
    norm_num
  have hiu : ∀ n : Fin 16, sectionVNetwork.risUserChannel k n = (cI : ℂ) := by
    intro n
    have hiu_eq :
        sectionVNetwork.risUserChannel k n =
          ricianChannelVec 16 (10 ^ (-3 : ℝ)) (Real.sqrt 2) 2 3 0 n := rfl
    rw [hiu_eq, ricianChannelVec_def]
    simp only [Pi.zero_apply]
    dsimp only [cI]
    rw [ricianChannel_zero_eq]
    norm_num
  have hcoeff : ∀ n : Fin 16,
      sectionVDualSchedule.cfg.coeffVec (sectionVNetwork.space k) n = (Real.sqrt (1 / 2) : ℂ) := by
    intro n
    rw [StarRisConfig.coeffVec_apply]
    have haR : sectionVDualSchedule.cfg.ampReflect n = 1 / 2 := rfl
    have haT : sectionVDualSchedule.cfg.ampTransmit n = 1 / 2 := rfl
    have hpR : sectionVDualSchedule.cfg.phaseReflect n = 0 := rfl
    have hpT : sectionVDualSchedule.cfg.phaseTransmit n = 0 := rfl
    cases sectionVNetwork.space k
    · rw [StarRisConfig.amp_reflect, StarRisConfig.phase_reflect, haR, hpR,
        Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    · rw [StarRisConfig.amp_transmit, StarRisConfig.phase_transmit, haT, hpT,
        Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  rw [hdirect]
  simp_rw [hcoeff, hbs, hiu, Complex.star_def, Complex.conj_ofReal, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul]
  have hreal :
      (cD : ℂ) + ((16 : ℕ) : ℂ) * ((cR : ℂ) * (Real.sqrt (1 / 2) : ℂ) * (cI : ℂ)) =
        ((cD + 16 * Real.sqrt (1 / 2) * cR * cI : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hreal, Complex.norm_of_nonneg (by positivity)]
  rfl

private lemma sqrt_rpow_neg_two_mul_three_quarters_le {a b : ℝ} (ha : 0 < a) (hb0 : 0 ≤ b)
    (hb : 10 ^ (-3 : ℝ) * (1 / a ^ 2) ≤ b ^ 2) :
    Real.sqrt (10 ^ (-3 : ℝ) * a ^ (-2 : ℝ)) * Real.sqrt (3 / 4) ≤ b := by
  have h1 : a ^ (-2 : ℝ) = 1 / a ^ 2 := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg ha.le, Real.rpow_natCast,
      one_div]
  rw [h1]
  have hs1 : Real.sqrt (10 ^ (-3 : ℝ) * (1 / a ^ 2)) ≤ b := Real.sqrt_le_iff.mpr ⟨hb0, hb⟩
  have hs2 : Real.sqrt (3 / 4) ≤ 1 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  nlinarith [Real.sqrt_nonneg (10 ^ (-3 : ℝ) * (1 / a ^ 2)), Real.sqrt_nonneg (3 / 4)]

private lemma sectionVNetwork_gain_bounds :
    3 * 10 ^ (-7 : ℝ) ≤ sectionVG0 ∧ sectionVG0 ≤ 1 / 100 := by
  set cD : ℝ := Real.sqrt (10 ^ (-3 : ℝ) * (Real.sqrt 162) ^ (-3 : ℝ)) * Real.sqrt (3 / 4)
  set cR : ℝ := Real.sqrt (10 ^ (-3 : ℝ) * (10 * Real.sqrt 2) ^ (-2 : ℝ)) * Real.sqrt (3 / 4)
  set cI : ℝ := Real.sqrt (10 ^ (-3 : ℝ) * (Real.sqrt 2) ^ (-2 : ℝ)) * Real.sqrt (3 / 4)
  change 3 * 10 ^ (-7 : ℝ) ≤ (cD + 16 * Real.sqrt (1 / 2) * cR * cI) ^ 2 ∧
    (cD + 16 * Real.sqrt (1 / 2) * cR * cI) ^ 2 ≤ 1 / 100
  have hcD_pos : 0 < cD :=
    mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr (by norm_num))
  have hcR_pos : 0 < cR :=
    mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr (by norm_num))
  have hcI_pos : 0 < cI :=
    mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr (by norm_num))
  have hcD_sq : 3 * 10 ^ (-7 : ℝ) ≤ cD ^ 2 := by
    have h1 : (Real.sqrt 162) ^ (-3 : ℝ) ≥ (13 : ℝ) ^ (-3 : ℝ) := by
      have hle : Real.sqrt 162 ≤ 13 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      exact Real.rpow_le_rpow_of_nonpos (Real.sqrt_pos.mpr (by norm_num)) hle (by norm_num)
    have hmul :
        cD ^ 2 = (10 ^ (-3 : ℝ) * (Real.sqrt 162) ^ (-3 : ℝ)) * (3 / 4) := by
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by norm_num)]
    have hpow13 : (3 : ℝ) * 10 ^ (-7 : ℝ) ≤ 10 ^ (-3 : ℝ) * (13 : ℝ) ^ (-3 : ℝ) * (3 / 4) := by
      norm_num
    have hle_cD : (10 : ℝ) ^ (-3 : ℝ) * (13 : ℝ) ^ (-3 : ℝ) * (3 / 4) ≤ cD ^ 2 := by
      rw [hmul]
      gcongr
    exact hpow13.trans hle_cD
  have hlb : 3 * 10 ^ (-7 : ℝ) ≤ (cD + 16 * Real.sqrt (1 / 2) * cR * cI) ^ 2 := by
    have hnonneg : 0 ≤ 16 * Real.sqrt (1 / 2) * cR * cI :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hcR_pos.le)
        hcI_pos.le
    have h2 : cD ^ 2 ≤ (cD + 16 * Real.sqrt (1 / 2) * cR * cI) ^ 2 :=
      sq_le_sq' (by linarith) (le_add_of_nonneg_right hnonneg)
    exact hcD_sq.trans h2
  have hcR_ub : cR ≤ 1 / 10 :=
    sqrt_rpow_neg_two_mul_three_quarters_le (by positivity) (by norm_num) (by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num)
  have hcI_ub : cI ≤ 1 / 20 :=
    sqrt_rpow_neg_two_mul_three_quarters_le (Real.sqrt_pos.mpr (by norm_num)) (by norm_num) (by
      rw [Real.sq_sqrt (by norm_num)]
      norm_num)
  have hcD_ub : cD ≤ 1 / 100 := by
    dsimp only [cD]
    have hle : (10 : ℝ) ≤ Real.sqrt 162 := Real.le_sqrt_of_sq_le (by norm_num)
    have hrpow : (Real.sqrt 162) ^ (-3 : ℝ) ≤ (10 : ℝ) ^ (-3 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) hle (by norm_num)
    have hs1 : Real.sqrt (10 ^ (-3 : ℝ) * (Real.sqrt 162) ^ (-3 : ℝ)) ≤ 1 / 100 := by
      rw [Real.sqrt_le_iff]
      refine ⟨by norm_num, ?_⟩
      calc
        (10 : ℝ) ^ (-3 : ℝ) * (Real.sqrt 162) ^ (-3 : ℝ)
          ≤ (10 : ℝ) ^ (-3 : ℝ) * (10 : ℝ) ^ (-3 : ℝ) :=
            mul_le_mul_of_nonneg_left hrpow (by positivity)
        _ ≤ (1 / 100) ^ 2 := by norm_num
    have hs2 : Real.sqrt (3 / 4) ≤ 1 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    nlinarith [Real.sqrt_nonneg (10 ^ (-3 : ℝ) * (Real.sqrt 162) ^ (-3 : ℝ)),
      Real.sqrt_nonneg (3 / 4)]
  have hub : (cD + 16 * Real.sqrt (1 / 2) * cR * cI) ^ 2 ≤ 1 / 100 := by
    have hsqrt2 : Real.sqrt (1 / 2) ≤ 1 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hterm : 16 * Real.sqrt (1 / 2) * cR * cI ≤ 16 * 1 * (1 / 10) * (1 / 20) := by
      have h1 : 16 * Real.sqrt (1 / 2) ≤ 16 * 1 := by linarith
      have h2 : 16 * Real.sqrt (1 / 2) * cR ≤ 16 * 1 * (1 / 10) :=
        mul_le_mul h1 hcR_ub hcR_pos.le (by norm_num)
      exact mul_le_mul h2 hcI_ub hcI_pos.le (by norm_num)
    have hbase : cD + 16 * Real.sqrt (1 / 2) * cR * cI ≤ 1 / 10 := by linarith
    calc
      (cD + 16 * Real.sqrt (1 / 2) * cR * cI) ^ 2
        ≤ (1 / 10) ^ 2 := pow_le_pow_left₀ (by positivity) hbase 2
      _ = 1 / 100 := by norm_num
  exact ⟨hlb, hub⟩

private lemma sectionVNetwork_rate_bounds (k : Fin 10) :
    5 * 10 ^ (-6 : ℝ) ≤
        sdmaInterference sectionVNetwork sectionVDualSchedule.p sectionVDualSchedule.cfg k ∧
      sdmaInterference sectionVNetwork sectionVDualSchedule.p sectionVDualSchedule.cfg k ≤
        6 * 10 ^ (-6 : ℝ) ∧
      (50 * 10 ^ 6 / 2) *
          (10 ^ (-8 : ℝ) * sectionVG0 /
            sdmaInterference sectionVNetwork sectionVDualSchedule.p sectionVDualSchedule.cfg k) ≤
        sdmaRate sectionVNetwork sectionVDualSchedule.p sectionVDualSchedule.cfg k := by
  have hg0_ub : sectionVG0 ≤ 1 / 100 := sectionVNetwork_gain_bounds.2
  have hg0_pos : 0 < sectionVG0 := lt_of_lt_of_le (by positivity) sectionVNetwork_gain_bounds.1
  have hint_bnds :
      5 * 10 ^ (-6 : ℝ) ≤
          sdmaInterference sectionVNetwork sectionVDualSchedule.p sectionVDualSchedule.cfg k ∧
        sdmaInterference sectionVNetwork sectionVDualSchedule.p sectionVDualSchedule.cfg k ≤
          6 * 10 ^ (-6 : ℝ) := by
    rw [sdmaInterference_def]
    have hbn : sectionVNetwork.bandwidth * sectionVNetwork.noisePsd = 5 * 10 ^ (-6 : ℝ) := by
      norm_num [sectionVNetwork]
    have hsum_eq :
        (∑ j ∈ Finset.univ.erase k,
            sectionVDualSchedule.p j * effectiveGain sectionVNetwork sectionVDualSchedule.cfg j) =
          9 * (10 ^ (-8 : ℝ) * sectionVG0) := by
      have hcongr :
          ∀ j ∈ Finset.univ.erase k,
            sectionVDualSchedule.p j * effectiveGain sectionVNetwork sectionVDualSchedule.cfg j =
              10 ^ (-8 : ℝ) * sectionVG0 := by
        intro j _
        rw [sectionVNetwork_gain_eq j]
        rfl
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin, nsmul_eq_mul]
      norm_num
    rw [hbn, hsum_eq]
    have hnonneg : 0 ≤ 9 * (10 ^ (-8 : ℝ) * sectionVG0) := by positivity
    have hle : 9 * (10 ^ (-8 : ℝ) * sectionVG0) ≤ 10 ^ (-6 : ℝ) := by
      calc
        9 * (10 ^ (-8 : ℝ) * sectionVG0) ≤ 9 * (10 ^ (-8 : ℝ) * (1 / 100)) := by linarith
        _ ≤ 10 ^ (-6 : ℝ) := by norm_num
    exact ⟨by linarith, by linarith⟩
  refine ⟨hint_bnds.1, hint_bnds.2, ?_⟩
  rw [sdmaRate_def, Real.logb, sectionVNetwork_gain_eq k]
  have hB : sectionVNetwork.bandwidth = 50 * 10 ^ 6 := rfl
  have hpk : sectionVDualSchedule.p k = 10 ^ (-8 : ℝ) := rfl
  rw [hB, hpk]
  set I : ℝ := sdmaInterference sectionVNetwork sectionVDualSchedule.p sectionVDualSchedule.cfg k
  have hI5 : 5 * 10 ^ (-6 : ℝ) ≤ I := hint_bnds.1
  have hIpos : 0 < I := lt_of_lt_of_le (by norm_num) hI5
  set x : ℝ := 10 ^ (-8 : ℝ) * sectionVG0 / I
  have hx_nn : 0 ≤ x := by positivity
  have hx_le : x ≤ 1 / 2 := by
    rw [div_le_iff₀ hIpos]
    have hnum_ub : (10 : ℝ) ^ (-8 : ℝ) * sectionVG0 ≤ 10 ^ (-8 : ℝ) * (1 / 100) := by linarith
    have hmid_ub : (10 : ℝ) ^ (-8 : ℝ) * (1 / 100) ≤ (1 / 2) * (5 * 10 ^ (-6 : ℝ)) := by norm_num
    have hden_lb : (1 / 2) * (5 * 10 ^ (-6 : ℝ)) ≤ (1 / 2) * I :=
      mul_le_mul_of_nonneg_left hI5 (by norm_num)
    exact hnum_ub.trans (hmid_ub.trans hden_lb)
  have hlog_lb : x / 2 ≤ Real.log (1 + x) := by
    have h1 := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + x by linarith)
    have h2 : x / 2 ≤ 1 - (1 + x)⁻¹ := by
      have hpos1 : 0 < 1 + x := by linarith
      rw [inv_eq_one_div, one_sub_div hpos1.ne', div_le_div_iff₀ zero_lt_two hpos1]
      nlinarith
    exact h2.trans h1
  have hlog2_ub : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos zero_lt_two
    linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hdiv_log : x / 2 ≤ Real.log (1 + x) / Real.log 2 := by
    rw [le_div_iff₀ hlog2_pos]
    calc
      (x / 2) * Real.log 2 ≤ (x / 2) * 1 := mul_le_mul_of_nonneg_left hlog2_ub (by positivity)
      _ = x / 2 := mul_one _
      _ ≤ Real.log (1 + x) := hlog_lb
  calc
    (50 * 10 ^ 6 / 2) * x = (50 * 10 ^ 6) * (x / 2) := by ring
    _ ≤ (50 * 10 ^ 6) * (Real.log (1 + x) / Real.log 2) :=
      mul_le_mul_of_nonneg_left hdiv_log (by positivity)

private lemma sectionVDualSchedule_isSdmaFeasible :
    IsSdmaFeasible sectionVNetwork sectionVDualSchedule := by
  have hg0_lb : 3 * 10 ^ (-7 : ℝ) ≤ sectionVG0 := sectionVNetwork_gain_bounds.1
  have hg0_pos : 0 < sectionVG0 := lt_of_lt_of_le (by positivity) hg0_lb
  have hrate_pos : ∀ k : Fin 10,
      0 < sdmaRate sectionVNetwork sectionVDualSchedule.p sectionVDualSchedule.cfg k := by
    intro k
    have hIpos : 0 <
        sdmaInterference sectionVNetwork sectionVDualSchedule.p sectionVDualSchedule.cfg k :=
      lt_of_lt_of_le (by positivity) (sectionVNetwork_rate_bounds k).1
    have hlow : 0 < (50 * 10 ^ 6 / 2) *
        (10 ^ (-8 : ℝ) * sectionVG0 /
          sdmaInterference sectionVNetwork sectionVDualSchedule.p sectionVDualSchedule.cfg k) := by
      positivity
    exact hlow.trans_le (sectionVNetwork_rate_bounds k).2.2
  rw [isSdmaFeasible_def]
  refine ⟨fun _ ↦ ⟨by norm_num [sectionVDualSchedule], le_rfl⟩,
    fun _ ↦ ⟨by dsimp only [sectionVDualSchedule]; positivity,
      by change (10 : ℝ) ^ (-8 : ℝ) ≤ 1; norm_num⟩,
    hrate_pos, fun k ↦ ?_,
    by norm_num [sectionVDualSchedule, sectionVNetwork, Fin.sum_univ_succ],
    fun _ ↦ by norm_num [sectionVDualSchedule]⟩
  rw [totalEnergy_def, commEnergy_eq_div, localEnergy_def]
  have hlocE :
      sectionVNetwork.switchedCap * sectionVNetwork.workload k * sectionVDualSchedule.fL k ^ 2 =
        1 / 20 := by
    norm_num [sectionVNetwork, sectionVDualSchedule]
  have hcommE_ub :
      sectionVNetwork.pixelBits * sectionVDualSchedule.p k * sectionVNetwork.modelSize k ^ 2 /
          sdmaRate sectionVNetwork sectionVDualSchedule.p sectionVDualSchedule.cfg k ≤ 1 := by
    have hnum :
        sectionVNetwork.pixelBits * sectionVDualSchedule.p k * sectionVNetwork.modelSize k ^ 2 =
          562500 * 10 ^ (-8 : ℝ) := by
      norm_num [sectionVNetwork, sectionVDualSchedule]
    rw [hnum, div_le_one (hrate_pos k)]
    have hI6 := (sectionVNetwork_rate_bounds k).2.1
    have hIpos : 0 <
        sdmaInterference sectionVNetwork sectionVDualSchedule.p sectionVDualSchedule.cfg k :=
      lt_of_lt_of_le (by positivity) (sectionVNetwork_rate_bounds k).1
    have hmid :
        562500 * 10 ^ (-8 : ℝ) ≤
          (50 * 10 ^ 6 / 2) *
            (10 ^ (-8 : ℝ) * sectionVG0 /
              sdmaInterference sectionVNetwork sectionVDualSchedule.p
                sectionVDualSchedule.cfg k) := by
      rw [← mul_div_assoc, le_div_iff₀ hIpos]
      have h1 :
          562500 * 10 ^ (-8 : ℝ) *
              sdmaInterference sectionVNetwork sectionVDualSchedule.p sectionVDualSchedule.cfg k ≤
            562500 * 10 ^ (-8 : ℝ) * (6 * 10 ^ (-6 : ℝ)) :=
        mul_le_mul_of_nonneg_left hI6 (by positivity)
      have h50 : (50 : ℝ) * (10 : ℝ) ^ 6 / 2 = 25000000 := by norm_num
      have h2 :
          (562500 : ℝ) * (10 : ℝ) ^ (-8 : ℝ) * (6 * (10 : ℝ) ^ (-6 : ℝ)) ≤
            (50 * (10 : ℝ) ^ 6 / 2) * ((10 : ℝ) ^ (-8 : ℝ) * (3 * (10 : ℝ) ^ (-7 : ℝ))) := by
        rw [h50]
        norm_num
      have h3 :
          (50 * 10 ^ 6 / 2) * (10 ^ (-8 : ℝ) * (3 * 10 ^ (-7 : ℝ))) ≤
            (50 * 10 ^ 6 / 2) * (10 ^ (-8 : ℝ) * sectionVG0) := by
        gcongr
      exact h1.trans (h2.trans h3)
    exact hmid.trans (sectionVNetwork_rate_bounds k).2.2
  have hEmax : sectionVNetwork.userMaxEnergy k = 2 := rfl
  linarith

/-- Explicit feasible SDMA schedule on the full `K = 10, N = 16` Rician fading simulation network
`sectionVNetwork`. -/
theorem sectionVNetwork_isSdmaFeasible_exists :
    ∃ s : SdmaSchedule 10 16, IsSdmaFeasible sectionVNetwork s :=
  ⟨sectionVDualSchedule, sectionVDualSchedule_isSdmaFeasible⟩

/-- Explicit non-vacuity witness for `IsEqualSplittingRisFeasible` on the full `K = 10, N = 16`
simulation network `sectionVNetwork` using `StarRisConfig.equalSplitting 16`. -/
theorem sectionVNetwork_isEqualSplittingRisFeasible_exists :
    ∃ s : SdmaSchedule 10 16, IsEqualSplittingRisFeasible sectionVNetwork s :=
  ⟨sectionVDualSchedule, sectionVDualSchedule_isSdmaFeasible,
    StarRisConfig.equalSplitting_isEqualSplitting 16⟩

/-! ### 4. Canonical Network and Joint Schedule Non-Vacuity Witnesses -/

/-- Canonical non-degenerate `K = 2, N = 1` STAR-RIS network with reflection user `0`, transmission
user `1`, active direct and cascaded RIS links, and positive computation/energy budgets. -/
def canonicalNetwork : StarRisNetwork 2 1 where
  bandwidth := 1
  noisePsd := 3
  switchedCap := 1
  pixelBits := 1
  bsMaxFreq := 2
  space := ![.reflect, .transmit]
  directChannel := ![-1, 1]
  bsRisChannel := ![2]
  risUserChannel := ![1, 1]
  workload := ![1, 1]
  modelSize := ![1, 1]
  cyclesPerBit := ![1, 1]
  userMaxFreq := ![1, 1]
  userMaxPower := ![1, 1]
  userMaxEnergy := ![5, 5]
  bandwidth_pos := zero_lt_one
  noisePsd_pos := by norm_num
  switchedCap_pos := zero_lt_one
  pixelBits_pos := zero_lt_one
  bsMaxFreq_pos := by norm_num
  workload_pos := fun k ↦ by fin_cases k <;> exact zero_lt_one
  modelSize_pos := fun k ↦ by fin_cases k <;> exact zero_lt_one
  cyclesPerBit_pos := fun k ↦ by fin_cases k <;> exact zero_lt_one
  userMaxFreq_pos := fun k ↦ by fin_cases k <;> exact zero_lt_one
  userMaxPower_pos := fun k ↦ by fin_cases k <;> exact zero_lt_one
  userMaxEnergy_pos := fun k ↦ by fin_cases k <;> norm_num

@[simp] lemma canonicalNetwork_bandwidth : canonicalNetwork.bandwidth = 1 := rfl
@[simp] lemma canonicalNetwork_noisePsd : canonicalNetwork.noisePsd = 3 := rfl
@[simp] lemma canonicalNetwork_switchedCap : canonicalNetwork.switchedCap = 1 := rfl
@[simp] lemma canonicalNetwork_pixelBits : canonicalNetwork.pixelBits = 1 := rfl
@[simp] lemma canonicalNetwork_bsMaxFreq : canonicalNetwork.bsMaxFreq = 2 := rfl
@[simp] lemma canonicalNetwork_space_zero : canonicalNetwork.space 0 = .reflect := rfl
@[simp] lemma canonicalNetwork_space_one : canonicalNetwork.space 1 = .transmit := rfl

@[simp] lemma canonicalNetwork_directChannel_zero :
    canonicalNetwork.directChannel 0 = -1 := rfl

@[simp] lemma canonicalNetwork_directChannel_one :
    canonicalNetwork.directChannel 1 = 1 := rfl

@[simp] lemma canonicalNetwork_bsRisChannel_zero :
    canonicalNetwork.bsRisChannel 0 = 2 := rfl

@[simp] lemma canonicalNetwork_risUserChannel_zero :
    canonicalNetwork.risUserChannel 0 0 = 1 := rfl

@[simp] lemma canonicalNetwork_risUserChannel_one :
    canonicalNetwork.risUserChannel 1 0 = 1 := rfl

@[simp] lemma canonicalNetwork_workload (k : Fin 2) : canonicalNetwork.workload k = 1 := by
  fin_cases k <;> rfl

@[simp] lemma canonicalNetwork_modelSize (k : Fin 2) : canonicalNetwork.modelSize k = 1 := by
  fin_cases k <;> rfl

@[simp] lemma canonicalNetwork_cyclesPerBit (k : Fin 2) :
    canonicalNetwork.cyclesPerBit k = 1 := by
  fin_cases k <;> rfl

@[simp] lemma canonicalNetwork_userMaxFreq (k : Fin 2) :
    canonicalNetwork.userMaxFreq k = 1 := by
  fin_cases k <;> rfl

@[simp] lemma canonicalNetwork_userMaxPower (k : Fin 2) :
    canonicalNetwork.userMaxPower k = 1 := by
  fin_cases k <;> rfl

@[simp] lemma canonicalNetwork_userMaxEnergy (k : Fin 2) :
    canonicalNetwork.userMaxEnergy k = 5 := by
  fin_cases k <;> rfl

lemma canonical_localLatency (k : Fin 2) :
    localLatency canonicalNetwork ![1, 1] k = 1 := by
  rw [localLatency_def]
  fin_cases k <;> simp

lemma canonical_edgeLatency (k : Fin 2) :
    edgeLatency canonicalNetwork ![1, 1] k = 1 := by
  rw [edgeLatency_def]
  fin_cases k <;> simp

lemma canonical_localEnergy (k : Fin 2) :
    localEnergy canonicalNetwork ![1, 1] k = 1 := by
  rw [localEnergy_def]
  fin_cases k <;> simp

lemma canonical_pixelSq (k : Fin 2) :
    canonicalNetwork.pixelBits * canonicalNetwork.modelSize k ^ 2 = 1 := by
  simp

lemma canonical_pixelPowerSq (k : Fin 2) :
    canonicalNetwork.pixelBits * (![1, 1] : Fin 2 → ℝ) k *
      canonicalNetwork.modelSize k ^ 2 = 1 := by
  fin_cases k <;> simp

lemma canonical_switchedWorkload (k : Fin 2) :
    canonicalNetwork.switchedCap * canonicalNetwork.workload k = 1 := by
  simp

lemma canonicalNetwork_gain_reflectingOnly (k : Fin 2) :
    effectiveGain canonicalNetwork (StarRisConfig.reflectingOnly 1) k = 1 := by
  rw [effectiveGain_def, effectiveChannel_eq_sum, Fin.sum_univ_one]
  have haR : (StarRisConfig.reflectingOnly 1).ampReflect 0 = 1 := rfl
  have haT : (StarRisConfig.reflectingOnly 1).ampTransmit 0 = 0 := rfl
  have hpR : (StarRisConfig.reflectingOnly 1).phaseReflect 0 = 0 := rfl
  have hpT : (StarRisConfig.reflectingOnly 1).phaseTransmit 0 = 0 := rfl
  rcases k with ⟨_ | n, hk⟩
  · have hk0 : (⟨0, hk⟩ : Fin 2) = 0 := rfl
    rw [hk0]
    have hsp : canonicalNetwork.space 0 = .reflect := rfl
    have hd : canonicalNetwork.directChannel 0 = -1 := rfl
    have hr : canonicalNetwork.bsRisChannel 0 = 2 := rfl
    have hi : canonicalNetwork.risUserChannel 0 0 = 1 := rfl
    rw [hsp, StarRisConfig.coeffVec_apply, StarRisConfig.amp_reflect, StarRisConfig.phase_reflect,
      haR, hpR, hd, hr, hi]
    simp only [Real.sqrt_one, Complex.ofReal_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      mul_one, star_ofNat]
    norm_num
  · obtain rfl : n = 0 := by omega
    have hk1 : (⟨1, hk⟩ : Fin 2) = 1 := rfl
    rw [hk1]
    have hsp : canonicalNetwork.space 1 = .transmit := rfl
    have hd : canonicalNetwork.directChannel 1 = 1 := rfl
    have hr : canonicalNetwork.bsRisChannel 0 = 2 := rfl
    have hi : canonicalNetwork.risUserChannel 1 0 = 1 := rfl
    rw [hsp, StarRisConfig.coeffVec_apply, StarRisConfig.amp_transmit, StarRisConfig.phase_transmit,
      haT, hpT, hd, hr, hi]
    simp

/-- Joint non-vacuity witness for `IsSdmaFeasible canonicalNetwork`. -/
theorem exists_isSdmaFeasible_witness :
    ∃ s : SdmaSchedule 2 1, IsSdmaFeasible canonicalNetwork s := by
  let s0 : SdmaSchedule 2 1 := {
    fL := ![1, 1]
    p := ![1, 1]
    cfg := StarRisConfig.reflectingOnly 1
    fS := ![1, 1]
  }
  have hint : ∀ k : Fin 2, sdmaInterference canonicalNetwork s0.p s0.cfg k = 4 := by
    intro k
    rw [sdmaInterference_def]
    rcases k with ⟨_ | n, hk⟩
    · have hk0 : (⟨0, hk⟩ : Fin 2) = 0 := rfl
      have herase : Finset.univ.erase (0 : Fin 2) = {1} := by decide
      rw [hk0, herase, Finset.sum_singleton]
      simp only [s0, Matrix.cons_val_one]
      rw [canonicalNetwork_gain_reflectingOnly 1]
      norm_num [canonicalNetwork]
    · obtain rfl : n = 0 := by omega
      have hk1 : (⟨1, hk⟩ : Fin 2) = 1 := rfl
      have herase : Finset.univ.erase (1 : Fin 2) = {0} := by decide
      rw [hk1, herase, Finset.sum_singleton]
      simp only [s0, Matrix.cons_val_zero]
      rw [canonicalNetwork_gain_reflectingOnly 0]
      norm_num [canonicalNetwork]
  have hrate : ∀ k : Fin 2, sdmaRate canonicalNetwork s0.p s0.cfg k = Real.logb 2 (5 / 4) := by
    intro k
    rw [sdmaRate_def, hint k, canonicalNetwork_gain_reflectingOnly k]
    fin_cases k <;> norm_num [s0, canonicalNetwork]
  have hr_pos : 0 < Real.logb 2 (5 / 4) := Real.logb_pos one_lt_two (by norm_num)
  have h4pow : ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
    norm_num
  have hr_gt : (1 : ℝ) / 4 < Real.logb 2 (5 / 4) := by
    have hlt : (2 : ℝ) ^ ((1 : ℝ) / 4) < 5 / 4 := by
      refine lt_of_pow_lt_pow_left₀ 4 (by positivity) ?_
      rw [h4pow]
      norm_num
    have hlog := Real.logb_lt_logb one_lt_two (by positivity) hlt
    rwa [Real.logb_rpow zero_lt_two (by norm_num)] at hlog
  refine ⟨s0, ?_⟩
  rw [isSdmaFeasible_def]
  refine ⟨fun k ↦ by fin_cases k <;> norm_num [s0, canonicalNetwork],
    fun k ↦ by fin_cases k <;> norm_num [s0, canonicalNetwork],
    fun k ↦ by rw [hrate k]; exact hr_pos,
    fun k ↦ ?_,
    by norm_num [s0, canonicalNetwork],
    fun k ↦ by fin_cases k <;> norm_num [s0]⟩
  rw [totalEnergy_def, commEnergy_eq_div, localEnergy_def, hrate k]
  have hcomm_lt :
      canonicalNetwork.pixelBits * s0.p k * canonicalNetwork.modelSize k ^ 2 /
          Real.logb 2 (5 / 4) < 4 := by
    have hnum : canonicalNetwork.pixelBits * s0.p k * canonicalNetwork.modelSize k ^ 2 = 1 := by
      fin_cases k <;> norm_num [s0, canonicalNetwork]
    rw [hnum, div_lt_iff₀ hr_pos]
    linarith
  have hloc : canonicalNetwork.switchedCap * s0.fL k ^ 2 * canonicalNetwork.workload k = 1 := by
    fin_cases k <;> norm_num [s0, canonicalNetwork]
  have hEmax : canonicalNetwork.userMaxEnergy k = 5 := canonicalNetwork_userMaxEnergy k
  linarith

/-- Joint non-vacuity witness for `IsFdmaFeasible canonicalNetwork`. -/
theorem exists_isFdmaFeasible_witness :
    ∃ s : FdmaSchedule 2 1, IsFdmaFeasible canonicalNetwork s := by
  let fdma0 : FdmaSchedule 2 1 := {
    b := ![1 / 2, 1 / 2]
    fL := ![1, 1]
    p := ![1, 1]
    cfg := StarRisConfig.reflectingOnly 1
    fS := ![1, 1]
  }
  refine ⟨fdma0, ?_⟩
  rw [isFdmaFeasible_def]
  have hb : ∀ k : Fin 2, fdma0.b k = 1 / 2 := fun k ↦ by fin_cases k <;> rfl
  have hp : ∀ k : Fin 2, fdma0.p k = 1 := fun k ↦ by fin_cases k <;> rfl
  have hr : ∀ k : Fin 2,
      fdmaRate canonicalNetwork (fdma0.b k) (fdma0.p k) fdma0.cfg k =
        (1 / 2) * Real.logb 2 (5 / 3) := by
    intro k
    rw [hb k, hp k, fdmaRate_of_pos canonicalNetwork (by norm_num),
      canonicalNetwork_gain_reflectingOnly k]
    norm_num [canonicalNetwork]
  have hr_gt : (1 : ℝ) / 3 < (1 / 2) * Real.logb 2 (5 / 3) := by
    have hpow : ((2 : ℝ) ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) = 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
      norm_num
    have hlt : (2 : ℝ) ^ ((2 : ℝ) / 3) < 5 / 3 := by
      refine lt_of_pow_lt_pow_left₀ 3 (by positivity) ?_
      rw [hpow]
      norm_num
    have hlog := Real.logb_lt_logb one_lt_two (by positivity) hlt
    rw [Real.logb_rpow zero_lt_two (by norm_num)] at hlog
    linarith
  refine ⟨fun k ↦ by fin_cases k <;> norm_num [fdma0],
    by norm_num [fdma0, Fin.sum_univ_two],
    fun k ↦ by fin_cases k <;> norm_num [fdma0, canonicalNetwork],
    fun k ↦ by fin_cases k <;> norm_num [fdma0, canonicalNetwork],
    fun k ↦ by rw [hr k]; linarith,
    fun k ↦ ?_,
    by norm_num [fdma0, Fin.sum_univ_two, canonicalNetwork],
    fun k ↦ by fin_cases k <;> norm_num [fdma0]⟩
  rw [localEnergy_def, hr k]
  have hloc : canonicalNetwork.switchedCap * fdma0.fL k ^ 2 * canonicalNetwork.workload k = 1 := by
    fin_cases k <;> norm_num [fdma0, canonicalNetwork]
  have hnum : canonicalNetwork.pixelBits * fdma0.p k * canonicalNetwork.modelSize k ^ 2 = 1 := by
    fin_cases k <;> norm_num [fdma0, canonicalNetwork]
  have hEmax : canonicalNetwork.userMaxEnergy k = 5 := canonicalNetwork_userMaxEnergy k
  rw [hloc, hnum, hEmax]
  have hdiv : 1 / ((1 / 2 : ℝ) * Real.logb 2 (5 / 3)) ≤ 4 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  linarith

end Papers.arxiv_2602_17123
