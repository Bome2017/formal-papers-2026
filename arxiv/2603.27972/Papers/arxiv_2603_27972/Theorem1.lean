module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mallory E. Gaspard, Naomi Ehrich Leonard,
   "A Framework for Exploring Social Interactions in Multiagent Decision-Making for Two-Queue
   Systems", arXiv:2603.27972, https://arxiv.org/abs/2603.27972. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_27972.FiniteHitting

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Theorem 1: Finite Expected Nash Hitting Time and Intended-Domain Witness

This module completes the proof of **Theorem 1** from Section 4 of
Gaspard and Leonard (`arXiv:2603.27972`) and constructs a non-degenerate $N = 2$ intended-domain
system satisfying all hypotheses simultaneously.

## Main declarations

- `Papers.arxiv_2603_27972.prob_nashPostWaitTime_gt_le`: geometric tail decay
  $\mathbb{P}(\tau_{\mathcal{N}} - \tau_W > m) \le (1 - p_{\mathcal{N}})^m$.
- `Papers.arxiv_2603_27972.lintegral_nashPostWaitTime_le`: expected additional epochs bound
  $\mathbb{E}[\tau_{\mathcal{N}} - \tau_W] \le 1 / p_{\mathcal{N}}$.
- `Papers.arxiv_2603_27972.finite_expected_nash_hitting_time`: **Theorem 1**, proving
  $\mathbb{E}[\tau_{\mathcal{N}}] \le N / \zeta + 1 / p_{\mathcal{N}} < \infty$ together with
  almost-sure finiteness $\tau_{\mathcal{N}} < \infty$.
- `Papers.arxiv_2603_27972.theorem1_n2_intended_domain_witness`: concrete $N = 2$ nontrivial
  system (positive self-reinforcement, nonzero cross-agent social network, and environmental input)
  jointly inhabiting every hypothesis of Theorem 1 and concluding finite expected Nash hitting time.

## Source correspondence

- `\label{thm:finite_hit_time}` (Section 4): `prob_nashPostWaitTime_gt_le`,
  `lintegral_nashPostWaitTime_le`, `finite_expected_nash_hitting_time`,
  `theorem1_n2_intended_domain_witness`.

## Formalization Notes

Theorem 1 invokes Lemmas 1 and 2 whenever $n_W^k = 0$ and $\mathcal{X}_k \notin \mathcal{N}$, and
implicitly uses the standing assumptions of Sections 2 and 4 ($\lambda_i \ge 1$ for $[-1, 1]^N$
invariance, $\omega_i, K, \alpha_i, \gamma_i \ge 0$, $N \ge 1$, $|z^0_i| \le 1$, and $|u_{0_i}|$
when $u_{0_i} < 0$; zero-service $\mu_A = \mu_B = 0$ ensuring $n_W^{k+1} \le n_W^k$). No separate
erratum affects Theorem 1 once these standing conditions are explicit.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Papers.arxiv_2603_27972

/-! ### Part 3: Geometric Post-Wait Tail Decay and Theorem 1 -/

section Theorem1

variable {N : ℕ}

private lemma tsum_indicator_eq_toENNReal (τ : (ℕ → ABQMState N) → ℕ∞)
    (ω : ℕ → ABQMState N) :
    (τ ω : ℝ≥0∞) =
      ∑' m : ℕ, {ω' | (m : ℕ∞) < τ ω'}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω := by
  cases h : τ ω with
  | top =>
    have hterm : ∀ m : ℕ,
        {ω' | (m : ℕ∞) < τ ω'}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω = 1 := fun m ↦
      Set.indicator_of_mem (by change (m : ℕ∞) < τ ω; simp [h]) _
    simp_rw [hterm]
    rw [ENat.toENNReal_top]
    exact (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm
  | coe k =>
    have hterm : ∀ m : ℕ,
        {ω' | (m : ℕ∞) < τ ω'}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω =
          if m < k then (1 : ℝ≥0∞) else 0 := fun m ↦ by
      by_cases hm : m < k
      · have hmem : ω ∈ {ω' | (m : ℕ∞) < τ ω'} := by
          change (m : ℕ∞) < τ ω
          simpa [h] using hm
        simp [Set.indicator_of_mem hmem, hm]
      · have hnot : ω ∉ {ω' | (m : ℕ∞) < τ ω'} := by
          change ¬ (m : ℕ∞) < τ ω
          simpa [h] using hm
        simp [Set.indicator_of_notMem hnot, hm]
    simp_rw [hterm]
    rw [ENat.toENNReal_coe, tsum_eq_sum (s := Finset.range k) fun m hm ↦ by
      simp [Finset.mem_range.not.mp hm]]
    have hsum : (∑ m ∈ Finset.range k, if m < k then (1 : ℝ≥0∞) else 0) =
        ∑ _m ∈ Finset.range k, (1 : ℝ≥0∞) :=
      Finset.sum_congr rfl fun m hm ↦ by simp [Finset.mem_range.mp hm]
    rw [hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

private lemma measurable_enat_toENNReal_of_measurableSet_gt
    (τ : (ℕ → ABQMState N) → ℕ∞) (hmeas : ∀ m : ℕ, MeasurableSet {ω | (m : ℕ∞) < τ ω}) :
    Measurable (fun ω ↦ (τ ω : ℝ≥0∞)) := by
  have hsup : (fun ω ↦ (τ ω : ℝ≥0∞)) =
      fun ω ↦ ⨆ n : ℕ,
        {ω' | (n : ℕ∞) < τ ω'}.indicator (fun _ ↦ ((n + 1 : ℕ) : ℝ≥0∞)) ω := by
    ext ω
    cases h : τ ω with
    | top =>
      rw [ENat.toENNReal_top]
      refine le_antisymm ?_ le_top
      rw [top_le_iff, eq_top_iff]
      refine le_of_forall_lt_imp_le_of_dense fun a ha ↦ ?_
      obtain ⟨m, hm⟩ := ENNReal.exists_nat_gt ha.ne
      have hmem : ω ∈ {ω' | (m : ℕ∞) < τ ω'} := by
        change (m : ℕ∞) < τ ω
        simp [h]
      have hterm : {ω' | (m : ℕ∞) < τ ω'}.indicator (fun _ ↦ ((m + 1 : ℕ) : ℝ≥0∞)) ω =
          ((m + 1 : ℕ) : ℝ≥0∞) := Set.indicator_of_mem hmem _
      have hm1 : (m : ℝ≥0∞) ≤ ((m + 1 : ℕ) : ℝ≥0∞) := by exact_mod_cast Nat.le_succ m
      exact hm.le.trans (hm1.trans (hterm ▸ le_iSup
        (fun n : ℕ ↦
          {ω' | (n : ℕ∞) < τ ω'}.indicator (fun _ ↦ ((n + 1 : ℕ) : ℝ≥0∞)) ω) m))
    | coe k =>
      rw [ENat.toENNReal_coe]
      refine le_antisymm ?_ ?_
      · cases k with
        | zero => simp
        | succ k =>
          have hmem : ω ∈ {ω' | (k : ℕ∞) < τ ω'} := by
            change (k : ℕ∞) < τ ω
            rw [h]
            exact_mod_cast Nat.lt_succ_self k
          have hterm : {ω' | (k : ℕ∞) < τ ω'}.indicator (fun _ ↦ ((k + 1 : ℕ) : ℝ≥0∞)) ω =
              ((k + 1 : ℕ) : ℝ≥0∞) := Set.indicator_of_mem hmem _
          exact hterm ▸ le_iSup
            (fun n : ℕ ↦
              {ω' | (n : ℕ∞) < τ ω'}.indicator (fun _ ↦ ((n + 1 : ℕ) : ℝ≥0∞)) ω) k
      · refine iSup_le fun n ↦ ?_
        by_cases hn : n < k
        · have hmem : ω ∈ {ω' | (n : ℕ∞) < τ ω'} := by
            change (n : ℕ∞) < τ ω
            rw [h]
            exact_mod_cast hn
          rw [Set.indicator_of_mem hmem]
          exact_mod_cast Nat.succ_le_of_lt hn
        · have hnot : ω ∉ {ω' | (n : ℕ∞) < τ ω'} := by
            change ¬ (n : ℕ∞) < τ ω
            rw [h]
            exact_mod_cast hn
          rw [Set.indicator_of_notMem hnot]
          exact zero_le
  rw [hsup]
  exact Measurable.iSup fun m ↦ measurable_const.indicator (hmeas m)

private lemma lintegral_enat_eq_tsum_tail (μ : Measure (ℕ → ABQMState N))
    (τ : (ℕ → ABQMState N) → ℕ∞)
    (hmeas : ∀ m : ℕ, MeasurableSet {ω | (m : ℕ∞) < τ ω}) :
    ∫⁻ ω, (τ ω : ℝ≥0∞) ∂μ = ∑' m : ℕ, μ {ω | (m : ℕ∞) < τ ω} := by
  have heq : (fun ω ↦ (τ ω : ℝ≥0∞)) =
      fun ω ↦ ∑' m : ℕ, {ω' | (m : ℕ∞) < τ ω'}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω :=
    funext (tsum_indicator_eq_toENNReal τ)
  rw [heq, lintegral_tsum]
  · refine tsum_congr fun m ↦ ?_
    rw [lintegral_indicator (hmeas m), setLIntegral_const, one_mul]
  · intro m
    exact (measurable_const.indicator (hmeas m)).aemeasurable

private lemma dt_pos_of_threshold (p : NODParams N) (hN_pos : 0 < N) {mBar Δt_D : ℝ}
    (hm : 0 < mBar) (hlam : ∀ i, 1 ≤ p.damping i)
    (hdt : ∀ i, (1 / p.damping i) *
      Real.log ((p.damping i + Real.tanh mBar) / Real.tanh mBar) < Δt_D) :
    0 < Δt_D := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN_pos
  let i₀ : Fin N := Classical.arbitrary (Fin N)
  have hlam₀ : 0 < p.damping i₀ := by linarith [hlam i₀]
  have hν : 0 < Real.tanh mBar := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr hm) (Real.cosh_pos _)
  have hlog : 0 < Real.log ((p.damping i₀ + Real.tanh mBar) / Real.tanh mBar) :=
    Real.log_pos (by rw [one_lt_div hν]; linarith)
  exact lt_trans (mul_pos (one_div_pos.mpr hlam₀) hlog) (hdt i₀)

private lemma thm1_params_bounds (p : NODParams N) (hN_pos : 0 < N) {mBar Δt_D ψ : ℝ}
    (hm : 0 < mBar) (hlam : ∀ i, 1 ≤ p.damping i)
    (hdt : ∀ i, (1 / p.damping i) *
      Real.log ((p.damping i + Real.tanh mBar) / Real.tanh mBar) < Δt_D)
    (hψ_lt : ψ < 1) :
    let β := uniformOpinionLowerBound p hN_pos mBar Δt_D
    let pN := nashHitMinProb N hN_pos β ψ
    0 < Δt_D ∧ 0 < β ∧ β < 1 ∧ 0 < pN ∧ pN ≤ 1 := by
  have hdt_pos : 0 < Δt_D := dt_pos_of_threshold p hN_pos hm hlam hdt
  have hβ_pos : 0 < uniformOpinionLowerBound p hN_pos mBar Δt_D :=
    uniformOpinionLowerBound_pos p hN_pos (fun i ↦ by linarith [hlam i]) hm hdt
  have hβ_lt : uniformOpinionLowerBound p hN_pos mBar Δt_D < 1 :=
    uniformOpinionLowerBound_lt_one p hN_pos hlam hdt_pos
  have hpN_pos : 0 < nashHitMinProb N hN_pos (uniformOpinionLowerBound p hN_pos mBar Δt_D) ψ :=
    nashHitMinProb_pos hN_pos hβ_pos hψ_lt
  have hpN_le : nashHitMinProb N hN_pos (uniformOpinionLowerBound p hN_pos mBar Δt_D) ψ ≤ 1 :=
    nashHitMinProb_le_one hN_pos hβ_lt.le
  exact ⟨hdt_pos, hβ_pos, hβ_lt, hpN_pos, hpN_le⟩

/-- Geometric tail decay for the post-waiting-pool hitting time $\Upsilon := \tau_{\mathcal{N}} -
\tau_W$ (**Theorem 1**, Equation (10)):
$\mathbb{P}(\tau_{\mathcal{N}} - \tau_W > m) \le (1 - p_{\mathcal{N}})^m$ for all $m \in
\mathbb{N}$. -/
theorem prob_nashPostWaitTime_gt_le (p : NODParams N) (hN_pos : 0 < N)
    (Δt_D : ℝ) (s₀ : ABQMState N) (hs₀ : s₀ ∈ abqmOpinionBox N)
    {ζ : ℝ} (hζ : 0 < ζ)
    (hlam : ∀ i, 1 ≤ p.damping i)
    (hω : ∀ i, 0 ≤ p.selfWeight i) (hK : 0 ≤ p.attnGain)
    (hα : ∀ i, 0 ≤ p.socialWeight i) (hγ : ∀ i, 0 ≤ p.envWeight i)
    (hjoin : ∀ k : ℕ, ∀ᵐ ω ∂(abqmChainLaw p Δt_D s₀), 0 < countW (ω k).2 →
      ∃ i : Fin N, (ω k).2 i = .W ∧ ζ ≤ |abqmNextOpinion p Δt_D (ω k) i|)
    {mBar ψ : ℝ} (hm : 0 < mBar)
    (hsuff : ∀ i, p.selfWeight i * (|p.basalAttn i| + p.attnGain) +
      p.socialWeight i * matrixLinftyNorm p.adj + mBar ≤ p.envWeight i * 2)
    (hdt : ∀ i, (1 / p.damping i) *
      Real.log ((p.damping i + Real.tanh mBar) / Real.tanh mBar) < Δt_D)
    (hψ_nn : 0 ≤ ψ) (hψ_lt : ψ < 1)
    (hupper : ∀ k : ℕ, ∀ᵐ ω ∂(abqmChainLaw p Δt_D s₀),
      countW (ω k).2 = 0 → ¬ inNashBand (ω k).2 →
        ∀ i, (if 0 < queueImbalance (ω k).2 then (ω k).2 i = .A else (ω k).2 i = .B) →
          |abqmNextOpinion p Δt_D (ω k) i| ≤ ψ)
    (m : ℕ) :
    abqmChainLaw p Δt_D s₀
        {ω | (m : ℕ∞) < nashHitTime N ω - waitPoolClearTime N ω} ≤
      ENNReal.ofReal
        ((1 - nashHitMinProb N hN_pos (uniformOpinionLowerBound p hN_pos mBar Δt_D) ψ) ^ m) := by
  let P := abqmChainLaw p Δt_D s₀
  let β := uniformOpinionLowerBound p hN_pos mBar Δt_D
  let pN := nashHitMinProb N hN_pos β ψ
  obtain ⟨hdt_pos, hβ_pos, hβ_lt, hpN_pos, hpN_le_one⟩ :=
    thm1_params_bounds p hN_pos hm hlam hdt hψ_lt
  have h1p_nonneg : 0 ≤ 1 - pN := sub_nonneg.mpr hpN_le_one
  have hslice_step : ∀ j r : ℕ,
      P {ω | waitPoolClearTime N ω = (j : ℕ) ∧ ((j + (r + 1) : ℕ) : ℕ∞) < nashHitTime N ω} ≤
        ENNReal.ofReal (1 - pN) *
          P {ω | waitPoolClearTime N ω = (j : ℕ) ∧ ((j + r : ℕ) : ℕ∞) < nashHitTime N ω} := by
    intro j r
    let B : Set (ℕ → ABQMState N) :=
      {ω | waitPoolClearTime N ω = (j : ℕ) ∧ ((j + r : ℕ) : ℕ∞) < nashHitTime N ω}
    let C : Set (ABQMState N) := (nashBandStateSet N)ᶜ
    have hB_m : MeasurableSet[Filtration.piLE (j + r)] B :=
      measurableSet_waitPoolClear_eq_and_nashHit_gt j r
    have hB_pi : MeasurableSet B := (Filtration.le _ (j + r)) _ hB_m
    have hC : MeasurableSet C := (measurableSet_nashBandStateSet N).compl
    have hsub_next :
        {ω | waitPoolClearTime N ω = (j : ℕ) ∧
            ((j + (r + 1) : ℕ) : ℕ∞) < nashHitTime N ω} ⊆
          B ∩ (fun ω : ℕ → ABQMState N ↦ ω (j + r + 1)) ⁻¹' C := by
      intro ω ⟨hW, hgt⟩
      refine ⟨⟨hW, lt_of_le_of_lt (by exact_mod_cast Nat.le_succ (j + r)) hgt⟩, ?_⟩
      change ω (j + r + 1) ∉ nashBandStateSet N
      rw [nashHitTime_of_coe hW] at hgt
      have hjr1 : j ≤ j + r + 1 := by omega
      have hnot : ω (j + r + 1) ∉ nashBandStateSet N := notMem_of_lt_hittingAfter hgt hjr1
      simpa [C] using hnot
    have hP_le :
        P {ω | waitPoolClearTime N ω = (j : ℕ) ∧
            ((j + (r + 1) : ℕ) : ℕ∞) < nashHitTime N ω} ≤
          ∫⁻ ω in B, abqmKernel p Δt_D (ω (j + r)) C ∂P := by
      calc
        P {ω | waitPoolClearTime N ω = (j : ℕ) ∧
            ((j + (r + 1) : ℕ) : ℕ∞) < nashHitTime N ω}
          ≤ P (B ∩ (fun ω : ℕ → ABQMState N ↦ ω (j + r + 1)) ⁻¹' C) := measure_mono hsub_next
        _ = ∫⁻ ω in B, abqmKernel p Δt_D (ω (j + r)) C ∂P := by
            change TauCeti.Probability.markovChainLaw (Measure.dirac s₀) (abqmKernel p Δt_D)
                (B ∩ (fun ω : ℕ → ABQMState N ↦ ω (j + r + 1)) ⁻¹' C) =
              ∫⁻ ω in B, abqmKernel p Δt_D (ω (j + r)) C
                ∂(TauCeti.Probability.markovChainLaw (Measure.dirac s₀) (abqmKernel p Δt_D))
            exact Measure.markovChainLaw_inter_preimage_eval_succ
              (Measure.dirac s₀) (abqmKernel p Δt_D) (j + r) hB_m hC
    have hae_ker : ∀ᵐ ω ∂P, ω ∈ B →
        abqmKernel p Δt_D (ω (j + r)) C ≤ ENNReal.ofReal (1 - pN) := by
      have hbox := markovChainLaw_ae_mem_opinionBox p Δt_D hlam hdt_pos.le hs₀
      have hmono := markovChainLaw_ae_countW_nonincreasing p Δt_D s₀
      have hup := hupper (j + r)
      filter_upwards [hbox, hmono, hup] with ω hω_box hω_mono hω_up hω_B
      obtain ⟨hW0, hnotN⟩ :=
        mem_waitPoolEmpty_and_not_inNashBand_of_nashHitTime_gt hω_B.1 hω_mono hω_B.2
      have hhit := abqmKernel_inNashBand_ge p hN_pos Δt_D (ω (j + r)) (hω_box (j + r))
        hW0 hnotN hlam hω hK hα hγ hm hsuff hdt hψ_nn hψ_lt (hω_up hW0 hnotN)
      have hcompl_eq : abqmKernel p Δt_D (ω (j + r)) C =
          1 - abqmKernel p Δt_D (ω (j + r)) (nashBandStateSet N) := by
        change abqmKernel p Δt_D (ω (j + r)) (nashBandStateSet N)ᶜ = _
        rw [measure_compl (measurableSet_nashBandStateSet N) (measure_ne_top _ _), measure_univ]
      rw [hcompl_eq]
      calc
        1 - abqmKernel p Δt_D (ω (j + r)) (nashBandStateSet N)
          ≤ 1 - ENNReal.ofReal pN := tsub_le_tsub_left hhit 1
        _ = ENNReal.ofReal 1 - ENNReal.ofReal pN := by rw [ENNReal.ofReal_one]
        _ = ENNReal.ofReal (1 - pN) := (ENNReal.ofReal_sub 1 hpN_pos.le).symm
    calc
      P {ω | waitPoolClearTime N ω = (j : ℕ) ∧ ((j + (r + 1) : ℕ) : ℕ∞) < nashHitTime N ω}
        ≤ ∫⁻ ω in B, abqmKernel p Δt_D (ω (j + r)) C ∂P := hP_le
      _ ≤ ∫⁻ _ in B, ENNReal.ofReal (1 - pN) ∂P := setLIntegral_mono_ae' hB_pi hae_ker
      _ = ENNReal.ofReal (1 - pN) * P B := setLIntegral_const B _
  have hgeom_slice : ∀ r j : ℕ,
      P {ω | waitPoolClearTime N ω = (j : ℕ) ∧ ((j + r : ℕ) : ℕ∞) < nashHitTime N ω} ≤
        ENNReal.ofReal ((1 - pN) ^ r) * P {ω | waitPoolClearTime N ω = (j : ℕ)} := by
    intro r
    induction r with
    | zero =>
      intro j
      simp only [Nat.add_zero, pow_zero, ENNReal.ofReal_one, one_mul]
      exact measure_mono fun ω hω ↦ hω.1
    | succ r ih =>
      intro j
      calc
        P {ω | waitPoolClearTime N ω = (j : ℕ) ∧ ((j + (r + 1) : ℕ) : ℕ∞) < nashHitTime N ω}
          ≤ ENNReal.ofReal (1 - pN) *
              P {ω | waitPoolClearTime N ω = (j : ℕ) ∧ ((j + r : ℕ) : ℕ∞) < nashHitTime N ω} :=
            hslice_step j r
        _ ≤ ENNReal.ofReal (1 - pN) *
              (ENNReal.ofReal ((1 - pN) ^ r) * P {ω | waitPoolClearTime N ω = (j : ℕ)}) :=
            mul_le_mul_of_nonneg_left (ih j) zero_le
        _ = ENNReal.ofReal ((1 - pN) ^ (r + 1)) * P {ω | waitPoolClearTime N ω = (j : ℕ)} := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul h1p_nonneg, pow_succ']
  have hpart :
      {ω : ℕ → ABQMState N | ((m : ℕ∞) < nashHitTime N ω - waitPoolClearTime N ω)} ⊆
        {ω | waitPoolClearTime N ω = ⊤} ∪
          ⋃ j : ℕ, {ω | waitPoolClearTime N ω = (j : ℕ) ∧
            ((j + m : ℕ) : ℕ∞) < nashHitTime N ω} := by
    intro ω hω
    cases hW : waitPoolClearTime N ω with
    | top => left; exact hW
    | coe j =>
      right
      refine Set.mem_iUnion.mpr ⟨j, hW, ?_⟩
      change (m : ℕ∞) < nashHitTime N ω - waitPoolClearTime N ω at hω
      rw [hW, lt_tsub_iff_left] at hω
      simpa [Nat.cast_add] using hω
  have htop_null : P {ω | waitPoolClearTime N ω = ⊤} = 0 := by
    have hlt_top := (lintegral_waitPoolClearTime_le p Δt_D s₀ hζ hlam hdt_pos.le hs₀ hjoin).1
    rw [ae_iff] at hlt_top
    simpa [not_lt_top_iff] using hlt_top
  have hdisj_j : Pairwise fun j₁ j₂ : ℕ ↦
      Disjoint {ω : ℕ → ABQMState N | waitPoolClearTime N ω = (j₁ : ℕ)}
        {ω : ℕ → ABQMState N | waitPoolClearTime N ω = (j₂ : ℕ)} := by
    intro j₁ j₂ hne
    refine Set.disjoint_left.mpr fun ω h1 h2 ↦ ?_
    change waitPoolClearTime N ω = (j₁ : ℕ) at h1
    change waitPoolClearTime N ω = (j₂ : ℕ) at h2
    rw [h1] at h2
    exact hne (ENat.natCast_inj.mp h2)
  have hmeas_j : ∀ j : ℕ, MeasurableSet {ω : ℕ → ABQMState N | waitPoolClearTime N ω = (j : ℕ)} :=
    fun j ↦ (Filtration.le _ j) _ ((isStoppingTime_waitPoolClearTime N).measurableSet_eq j)
  have hsum_j : ∑' j : ℕ, P {ω | waitPoolClearTime N ω = (j : ℕ)} ≤ 1 := by
    rw [← measure_iUnion hdisj_j hmeas_j]
    exact (measure_mono (Set.subset_univ _)).trans (by simp)
  calc
    P {ω | (m : ℕ∞) < nashHitTime N ω - waitPoolClearTime N ω}
      ≤ P ({ω | waitPoolClearTime N ω = ⊤} ∪
            ⋃ j : ℕ, {ω | waitPoolClearTime N ω = (j : ℕ) ∧
              ((j + m : ℕ) : ℕ∞) < nashHitTime N ω}) := measure_mono hpart
    _ ≤ P {ω | waitPoolClearTime N ω = ⊤} +
          P (⋃ j : ℕ, {ω | waitPoolClearTime N ω = (j : ℕ) ∧
            ((j + m : ℕ) : ℕ∞) < nashHitTime N ω}) := measure_union_le _ _
    _ ≤ 0 + ∑' j : ℕ, P {ω | waitPoolClearTime N ω = (j : ℕ) ∧
            ((j + m : ℕ) : ℕ∞) < nashHitTime N ω} := by
          rw [htop_null]
          exact add_le_add (le_refl 0) (measure_iUnion_le _)
    _ = ∑' j : ℕ, P {ω | waitPoolClearTime N ω = (j : ℕ) ∧
            ((j + m : ℕ) : ℕ∞) < nashHitTime N ω} := zero_add _
    _ ≤ ∑' j : ℕ, ENNReal.ofReal ((1 - pN) ^ m) * P {ω | waitPoolClearTime N ω = (j : ℕ)} :=
          tsum_le_tsum fun j ↦ hgeom_slice m j
    _ = ENNReal.ofReal ((1 - pN) ^ m) * ∑' j : ℕ, P {ω | waitPoolClearTime N ω = (j : ℕ)} :=
          ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal ((1 - pN) ^ m) * 1 := mul_le_mul_of_nonneg_left hsum_j zero_le
    _ = ENNReal.ofReal ((1 - pN) ^ m) := mul_one _

/-- Post-waiting-pool expected hitting time bound
$\mathbb{E}[\tau_{\mathcal{N}} - \tau_W] \le 1 / p_{\mathcal{N}}$ (**Theorem 1**, Equation
(11)). -/
theorem lintegral_nashPostWaitTime_le (p : NODParams N) (hN_pos : 0 < N)
    (Δt_D : ℝ) (s₀ : ABQMState N) (hs₀ : s₀ ∈ abqmOpinionBox N)
    {ζ : ℝ} (hζ : 0 < ζ)
    (hlam : ∀ i, 1 ≤ p.damping i)
    (hω : ∀ i, 0 ≤ p.selfWeight i) (hK : 0 ≤ p.attnGain)
    (hα : ∀ i, 0 ≤ p.socialWeight i) (hγ : ∀ i, 0 ≤ p.envWeight i)
    (hjoin : ∀ k : ℕ, ∀ᵐ ω ∂(abqmChainLaw p Δt_D s₀), 0 < countW (ω k).2 →
      ∃ i : Fin N, (ω k).2 i = .W ∧ ζ ≤ |abqmNextOpinion p Δt_D (ω k) i|)
    {mBar ψ : ℝ} (hm : 0 < mBar)
    (hsuff : ∀ i, p.selfWeight i * (|p.basalAttn i| + p.attnGain) +
      p.socialWeight i * matrixLinftyNorm p.adj + mBar ≤ p.envWeight i * 2)
    (hdt : ∀ i, (1 / p.damping i) *
      Real.log ((p.damping i + Real.tanh mBar) / Real.tanh mBar) < Δt_D)
    (hψ_nn : 0 ≤ ψ) (hψ_lt : ψ < 1)
    (hupper : ∀ k : ℕ, ∀ᵐ ω ∂(abqmChainLaw p Δt_D s₀),
      countW (ω k).2 = 0 → ¬ inNashBand (ω k).2 →
        ∀ i, (if 0 < queueImbalance (ω k).2 then (ω k).2 i = .A else (ω k).2 i = .B) →
          |abqmNextOpinion p Δt_D (ω k) i| ≤ ψ) :
    ∫⁻ ω, ((nashHitTime N ω - waitPoolClearTime N ω : ℕ∞) : ℝ≥0∞)
        ∂(abqmChainLaw p Δt_D s₀) ≤
      ENNReal.ofReal
        (1 / nashHitMinProb N hN_pos (uniformOpinionLowerBound p hN_pos mBar Δt_D) ψ) := by
  let P := abqmChainLaw p Δt_D s₀
  let β := uniformOpinionLowerBound p hN_pos mBar Δt_D
  let pN := nashHitMinProb N hN_pos β ψ
  obtain ⟨_, _, _, hpN_pos, hpN_le_one⟩ := thm1_params_bounds p hN_pos hm hlam hdt hψ_lt
  have h1p_nonneg : 0 ≤ 1 - pN := sub_nonneg.mpr hpN_le_one
  rw [lintegral_enat_eq_tsum_tail P (fun ω ↦ nashHitTime N ω - waitPoolClearTime N ω)
    measurableSet_postWaitTime_gt]
  have htail : ∀ m : ℕ, P {ω | (m : ℕ∞) < nashHitTime N ω - waitPoolClearTime N ω} ≤
      ENNReal.ofReal (1 - pN) ^ m := fun m ↦ by
    have h1 := prob_nashPostWaitTime_gt_le p hN_pos Δt_D s₀ hs₀ hζ hlam hω hK hα hγ hjoin
      hm hsuff hdt hψ_nn hψ_lt hupper m
    rwa [← ENNReal.ofReal_pow h1p_nonneg m]
  calc
    ∑' m : ℕ, P {ω | (m : ℕ∞) < nashHitTime N ω - waitPoolClearTime N ω}
      ≤ ∑' m : ℕ, ENNReal.ofReal (1 - pN) ^ m := tsum_le_tsum htail
    _ = (1 - ENNReal.ofReal (1 - pN))⁻¹ := ENNReal.tsum_geometric _
    _ = (ENNReal.ofReal pN)⁻¹ := by
          congr 1
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 h1p_nonneg]
          ring_nf
    _ = ENNReal.ofReal (1 / pN) := by
          rw [one_div, ENNReal.ofReal_inv_of_pos hpN_pos]

/-- **Theorem 1**: starting from $\mathcal{X}_0 \in [-1, 1]^N
\times \{W, A, B\}^N$ with $\lambda_i \ge 1$, $\omega_i, K, \alpha_i, \gamma_i \ge 0$, wait-pool
joining drift $\zeta > 0$, Lemma 1's sufficient input separation with $\overline{m} > 0$, Lemma 2's
decision interval threshold $\Delta t_D$, and switching-probability upper bound $\psi \in [0, 1)$
on the more expensive queue when $n_W^k = 0$ and $\mathcal{X}_k \notin \mathcal{N}$, the Nash
hitting time $\tau_{\mathcal{N}}$ is almost surely finite and satisfies
$$\mathbb{E}[\tau_{\mathcal{N}}] \le \frac{N}{\zeta} + \frac{1}{p_{\mathcal{N}}} < \infty.$$ -/
theorem finite_expected_nash_hitting_time (p : NODParams N) (hN_pos : 0 < N)
    (Δt_D : ℝ) (s₀ : ABQMState N) (hs₀ : s₀ ∈ abqmOpinionBox N)
    {ζ : ℝ} (hζ : 0 < ζ)
    (hlam : ∀ i, 1 ≤ p.damping i)
    (hω : ∀ i, 0 ≤ p.selfWeight i) (hK : 0 ≤ p.attnGain)
    (hα : ∀ i, 0 ≤ p.socialWeight i) (hγ : ∀ i, 0 ≤ p.envWeight i)
    (hjoin : ∀ k : ℕ, ∀ᵐ ω ∂(abqmChainLaw p Δt_D s₀), 0 < countW (ω k).2 →
      ∃ i : Fin N, (ω k).2 i = .W ∧ ζ ≤ |abqmNextOpinion p Δt_D (ω k) i|)
    {mBar ψ : ℝ} (hm : 0 < mBar)
    (hsuff : ∀ i, p.selfWeight i * (|p.basalAttn i| + p.attnGain) +
      p.socialWeight i * matrixLinftyNorm p.adj + mBar ≤ p.envWeight i * 2)
    (hdt : ∀ i, (1 / p.damping i) *
      Real.log ((p.damping i + Real.tanh mBar) / Real.tanh mBar) < Δt_D)
    (hψ_nn : 0 ≤ ψ) (hψ_lt : ψ < 1)
    (hupper : ∀ k : ℕ, ∀ᵐ ω ∂(abqmChainLaw p Δt_D s₀),
      countW (ω k).2 = 0 → ¬ inNashBand (ω k).2 →
        ∀ i, (if 0 < queueImbalance (ω k).2 then (ω k).2 i = .A else (ω k).2 i = .B) →
          |abqmNextOpinion p Δt_D (ω k) i| ≤ ψ) :
    (∀ᵐ ω ∂(abqmChainLaw p Δt_D s₀), nashHitTime N ω < ⊤) ∧
      (∫⁻ ω, (nashHitTime N ω : ℝ≥0∞) ∂(abqmChainLaw p Δt_D s₀) ≠ ⊤) ∧
      (∫⁻ ω, (nashHitTime N ω : ℝ≥0∞) ∂(abqmChainLaw p Δt_D s₀)).toReal ≤
        (N : ℝ) / ζ +
          1 / nashHitMinProb N hN_pos (uniformOpinionLowerBound p hN_pos mBar Δt_D) ψ := by
  let P := abqmChainLaw p Δt_D s₀
  let pN := nashHitMinProb N hN_pos (uniformOpinionLowerBound p hN_pos mBar Δt_D) ψ
  obtain ⟨hdt_pos, _, _, hpN_pos, _⟩ := thm1_params_bounds p hN_pos hm hlam hdt hψ_lt
  have hW_bd := lintegral_waitPoolClearTime_ennreal_le p Δt_D s₀ hζ hlam hdt_pos.le hs₀ hjoin
  have hY_bd := lintegral_nashPostWaitTime_le p hN_pos Δt_D s₀ hs₀ hζ hlam hω hK hα hγ hjoin
    hm hsuff hdt hψ_nn hψ_lt hupper
  have hW_meas : Measurable (fun ω ↦ (waitPoolClearTime N ω : ℝ≥0∞)) :=
    measurable_toENNReal_stoppingTime (isStoppingTime_waitPoolClearTime N)
  have hN_meas : Measurable (fun ω ↦ (nashHitTime N ω : ℝ≥0∞)) :=
    measurable_enat_toENNReal_of_measurableSet_gt (nashHitTime N) measurableSet_nashHitTime_gt
  have hadd_eq : ∀ ω, (nashHitTime N ω : ℝ≥0∞) =
      (waitPoolClearTime N ω : ℝ≥0∞) +
        ((nashHitTime N ω - waitPoolClearTime N ω : ℕ∞) : ℝ≥0∞) := fun ω ↦ by
    have hle := waitPoolClearTime_le_nashHitTime ω
    rw [← ENat.toENNReal_add, add_tsub_cancel_of_le hle]
  have hlin_sum : ∫⁻ ω, (nashHitTime N ω : ℝ≥0∞) ∂P =
      (∫⁻ ω, (waitPoolClearTime N ω : ℝ≥0∞) ∂P) +
        ∫⁻ ω, ((nashHitTime N ω - waitPoolClearTime N ω : ℕ∞) : ℝ≥0∞) ∂P := by
    simp_rw [hadd_eq]
    exact lintegral_add_left hW_meas _
  have hN_enn : ∫⁻ ω, (nashHitTime N ω : ℝ≥0∞) ∂P ≤ ENNReal.ofReal ((N : ℝ) / ζ + 1 / pN) := by
    rw [hlin_sum, ENNReal.ofReal_add (div_nonneg (Nat.cast_nonneg N) hζ.le)
      (div_nonneg zero_le_one hpN_pos.le)]
    exact add_le_add hW_bd hY_bd
  have hN_ne_top : ∫⁻ ω, (nashHitTime N ω : ℝ≥0∞) ∂P ≠ ⊤ :=
    (hN_enn.trans_lt ENNReal.ofReal_lt_top).ne
  have hae_lt : ∀ᵐ ω ∂P, nashHitTime N ω < ⊤ := by
    filter_upwards [ae_lt_top hN_meas hN_ne_top] with ω hω
    exact ENat.toENNReal_lt_top.mp hω
  refine ⟨hae_lt, hN_ne_top, ?_⟩
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hN_enn
  have hsum_nn : 0 ≤ (N : ℝ) / ζ + 1 / pN :=
    add_nonneg (div_nonneg (Nat.cast_nonneg N) hζ.le) (div_nonneg zero_le_one hpN_pos.le)
  rwa [ENNReal.toReal_ofReal hsum_nn] at hreal

end Theorem1

/-! ### Part 4: Nontrivial $N = 2$ Intended-Domain Witness for Theorem 1 -/

section Witness

private lemma exp_two_ge_five : (5 : ℝ) ≤ Real.exp 2 := by
  have h := Real.sum_le_exp_of_nonneg (x := (2 : ℝ)) (by norm_num) 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial] at h
  norm_num at h
  exact h

private lemma exp_two_ge_seven : (7 : ℝ) ≤ Real.exp 2 := by
  have h := Real.sum_le_exp_of_nonneg (x := (2 : ℝ)) (by norm_num) 5
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial] at h
  norm_num at h
  exact h

private lemma tanh_one_ge_two_thirds : (2 / 3 : ℝ) ≤ Real.tanh 1 := by
  have hexp2 : (5 : ℝ) ≤ Real.exp 2 := exp_two_ge_five
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
  have hsq : Real.exp 1 * Real.exp 1 = Real.exp 2 := by rw [← Real.exp_add]; norm_num
  have h1_pos : 0 < Real.exp 1 := Real.exp_pos 1
  rw [le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hexp2 h1_pos.le, inv_mul_cancel₀ h1_pos.ne']

private lemma tanh_two_ge_96_div_100 : (96 / 100 : ℝ) ≤ Real.tanh 2 := by
  have hexp2 : (7 : ℝ) ≤ Real.exp 2 := exp_two_ge_seven
  have hexp4 : (49 : ℝ) ≤ Real.exp 4 := by
    have h4 : Real.exp 4 = Real.exp 2 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
    nlinarith
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
  have hsq : Real.exp 2 * Real.exp 2 = Real.exp 4 := by rw [← Real.exp_add]; norm_num
  have h2_pos : 0 < Real.exp 2 := Real.exp_pos 2
  rw [le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hexp4 h2_pos.le, inv_mul_cancel₀ h2_pos.ne']

private lemma hasDerivAt_tanh_witness (x : ℝ) :
    HasDerivAt Real.tanh (1 / (Real.cosh x) ^ 2) x := by
  have hfun : Real.tanh = fun t ↦ Real.sinh t / Real.cosh t :=
    funext Real.tanh_eq_sinh_div_cosh
  rw [hfun]
  have hdiv := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
  have hnum : Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x = 1 := by
    have hsq := Real.cosh_sq_sub_sinh_sq x
    linarith
  convert hdiv using 1
  rw [hnum, sq]

private lemma strictMono_tanh_witness : StrictMono Real.tanh := by
  refine strictMono_of_deriv_pos fun x ↦ ?_
  rw [(hasDerivAt_tanh_witness x).deriv]
  exact div_pos zero_lt_one (sq_pos_of_pos (Real.cosh_pos x))

private noncomputable def witnessAdj : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun a b ↦ if a ≠ b then (1 : ℝ) else 0

private noncomputable def witnessParams : NODParams 2 :=
  { damping := fun _ ↦ 4 / 3
    selfWeight := fun _ ↦ 1
    basalAttn := fun _ ↦ 10
    attnGain := 0
    socialWeight := fun _ ↦ 1
    envWeight := fun _ ↦ 12
    adj := witnessAdj }

private lemma witness_ww_lower (z₀ : Fin 2 → ℝ) (hz_lb : ∀ i, 1 / 3 ≤ z₀ i)
    (hz_ub : ∀ i, z₀ i ≤ 1) (t : ℝ) (ht : 0 ≤ t) (i : Fin 2) :
    1 / 3 ≤ nodFlow witnessParams 0 z₀ t i := by
  let A := witnessAdj
  let p := witnessParams
  have hlam : ∀ j, 1 ≤ p.damping j := fun _ ↦ by norm_num [p, witnessParams]
  have hz₀ : ∀ j, |z₀ j| ≤ 1 := fun j ↦ abs_le.mpr ⟨by linarith [hz_lb j], hz_ub j⟩
  have hcont : ∀ j, Continuous fun s ↦ nodFlow p 0 z₀ s j := fun j ↦
    (continuous_apply j).comp
      ((continuous_nodFlow p 0).comp (continuous_const.prodMk continuous_id))
  by_contra hlt
  rw [not_le] at hlt
  let S : Set ℝ := {s | s ∈ Set.Icc 0 t ∧ ∀ j, 1 / 3 ≤ nodFlow p 0 z₀ s j}
  have h0S : 0 ∈ S := ⟨⟨le_rfl, ht⟩, fun j ↦ by simpa [nodFlow_zero] using hz_lb j⟩
  have hSbdd : BddAbove S := ⟨t, fun _ hs ↦ hs.1.2⟩
  have hS_closed : IsClosed S := by
    have heq : S = Set.Icc 0 t ∩ ⋂ j : Fin 2, {s | 1 / 3 ≤ nodFlow p 0 z₀ s j} := by
      ext s; simp [S]
    rw [heq]
    exact isClosed_Icc.inter (isClosed_iInter fun j ↦ isClosed_le continuous_const (hcont j))
  let s₀ : ℝ := sSup S
  have hs₀_mem : s₀ ∈ S := hS_closed.csSup_mem ⟨0, h0S⟩ hSbdd
  have hs₀_lt_t : s₀ < t := by
    refine lt_of_le_of_ne hs₀_mem.1.2 fun heq ↦ ?_
    have hge := hs₀_mem.2 i
    rw [heq] at hge
    linarith
  have hnhds : ∀ j, ∀ᶠ s in nhds s₀,
      3 / 10 ≤ nodFlow p 0 z₀ s j ∧
        (1 / 3 < nodFlow p 0 z₀ s₀ j → 1 / 3 ≤ nodFlow p 0 z₀ s j) ∧
        (nodFlow p 0 z₀ s₀ j = 1 / 3 → nodFlow p 0 z₀ s j ≤ 1 / 2) := by
    intro j
    have h1 : ∀ᶠ s in nhds s₀, 3 / 10 < nodFlow p 0 z₀ s j :=
      (hcont j).continuousAt.eventually (Ioi_mem_nhds (by linarith [hs₀_mem.2 j]))
    rcases eq_or_lt_of_le (hs₀_mem.2 j) with heq | hgt
    · have h2 : ∀ᶠ s in nhds s₀, nodFlow p 0 z₀ s j < 1 / 2 :=
        (hcont j).continuousAt.eventually (Iio_mem_nhds (by linarith))
      filter_upwards [h1, h2] with s hs1 hs2
      exact ⟨hs1.le, fun hlt' ↦ absurd hlt' (by linarith), fun _ ↦ hs2.le⟩
    · have h2 : ∀ᶠ s in nhds s₀, 1 / 3 < nodFlow p 0 z₀ s j :=
        (hcont j).continuousAt.eventually (Ioi_mem_nhds hgt)
      filter_upwards [h1, h2] with s hs1 hs2
      exact ⟨hs1.le, fun _ ↦ hs2.le, fun heq' ↦ absurd heq' hgt.ne'⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp ((hnhds 0).and (hnhds 1))
  let δ := min (r / 2) (t - s₀)
  have hδ_pos : 0 < δ := lt_min (half_pos hr) (sub_pos.mpr hs₀_lt_t)
  have hδ_le : s₀ + δ ≤ t := by linarith [min_le_right (r / 2) (t - s₀)]
  have hnot_s : ∃ j, nodFlow p 0 z₀ (s₀ + δ) j < 1 / 3 := by
    by_contra hall
    push Not at hall
    have hmem : s₀ + δ ∈ S := ⟨⟨by linarith [hs₀_mem.1.1], hδ_le⟩, hall⟩
    linarith [le_csSup hSbdd hmem]
  obtain ⟨j₀, hj₀⟩ := hnot_s
  have hball_Icc : ∀ s ∈ Set.Icc s₀ (s₀ + δ), ∀ j : Fin 2,
      3 / 10 ≤ nodFlow p 0 z₀ s j ∧
        (1 / 3 < nodFlow p 0 z₀ s₀ j → 1 / 3 ≤ nodFlow p 0 z₀ s j) ∧
        (nodFlow p 0 z₀ s₀ j = 1 / 3 → nodFlow p 0 z₀ s j ≤ 1 / 2) := by
    intro s hs j
    have hdist : dist s s₀ < r := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
      have : s - s₀ ≤ r / 2 := (sub_le_iff_le_add'.mpr hs.2).trans (min_le_left _ _)
      linarith
    fin_cases j
    · exact (hball hdist).1
    · exact (hball hdist).2
  have hj₀_eq : nodFlow p 0 z₀ s₀ j₀ = 1 / 3 := by
    rcases eq_or_lt_of_le (hs₀_mem.2 j₀) with heq | hgt
    · exact heq.symm
    · exfalso
      have hge := (hball_Icc (s₀ + δ) ⟨by linarith, le_rfl⟩ j₀).2.1 hgt
      linarith
  let g : ℝ → ℝ := fun s ↦ nodFlow p 0 z₀ s j₀
  have hmvt := exists_hasDerivAt_eq_slope g
    (fun s ↦ nodCompleteVectorField p 0 (nodFlow p 0 z₀ s) j₀)
    (by linarith : s₀ < s₀ + δ) (hcont j₀).continuousOn
    (fun s hs ↦ hasDerivAt_nodFlow_coord p 0 hlam hz₀ (hs₀_mem.1.1.trans hs.1.le) j₀)
  obtain ⟨c, hc, hslope⟩ := hmvt
  have hslope_neg : (g (s₀ + δ) - g s₀) / (s₀ + δ - s₀) < 0 :=
    div_neg_of_neg_of_pos (by linarith [hj₀, hj₀_eq]) (by linarith)
  have hc_mem : c ∈ Set.Icc s₀ (s₀ + δ) := Set.Ioo_subset_Icc_self hc
  have hc_nonneg : 0 ≤ c := hs₀_mem.1.1.trans hc.1.le
  have hc_lb : 3 / 10 ≤ nodFlow p 0 z₀ c j₀ := (hball_Icc c hc_mem j₀).1
  have hc_ub : nodFlow p 0 z₀ c j₀ ≤ 1 / 2 := (hball_Icc c hc_mem j₀).2.2 hj₀_eq
  have hcinp : (2 : ℝ) ≤ nodInput p 0 (nodFlow p 0 z₀ c) (nodFlow p 0 z₀ c) j₀ := by
    have hcub : ∀ k, |nodFlow p 0 z₀ c k| ≤ 1 := fun k ↦ abs_nodFlow_le_one p 0 hlam hz₀ hc_nonneg k
    have hsoc : -1 ≤ ∑ k ∈ Finset.univ.erase j₀, A j₀ k * nodFlow p 0 z₀ c k := by
      fin_cases j₀
      · have h1 := (abs_le.mp (hcub 1)).1
        simp [A, witnessAdj]
        linarith
      · have h0 := (abs_le.mp (hcub 0)).1
        simp [A, witnessAdj]
        linarith
    rw [nodInput_def]
    have hp_self : p.selfWeight j₀ = 1 := rfl
    have hp_basal : p.basalAttn j₀ = 10 := rfl
    have hp_gain : p.attnGain = 0 := rfl
    have hp_soc : p.socialWeight j₀ = 1 := rfl
    have hp_env : p.envWeight j₀ = 12 := rfl
    have hp_adj : p.adj = A := rfl
    rw [hp_self, hp_basal, hp_gain, hp_soc, hp_env, hp_adj]
    nlinarith
  have htanh_ge : (96 / 100 : ℝ) ≤
      Real.tanh (nodInput p 0 (nodFlow p 0 z₀ c) (nodFlow p 0 z₀ c) j₀) :=
    tanh_two_ge_96_div_100.trans (strictMono_tanh_witness.monotone hcinp)
  have hderiv_pos : 0 < nodCompleteVectorField p 0 (nodFlow p 0 z₀ c) j₀ := by
    rw [nodCompleteVectorField_apply]
    have hlam_eq : p.damping j₀ = 4 / 3 := rfl
    rw [hlam_eq]
    linarith
  linarith

private lemma witness_abs_le_four_fifths (z₀ : Fin 2 → ℝ) (hz₀ : ∀ i, |z₀ i| ≤ 1)
    (b : ℝ) (i : Fin 2) :
    |nodFlow witnessParams b z₀ 3 i| ≤ 4 / 5 := by
  let p := witnessParams
  have hlam : ∀ j, 1 ≤ p.damping j := fun _ ↦ by norm_num [p, witnessParams]
  have hlam_pos : (0 : ℝ) < p.damping i := by norm_num [p, witnessParams]
  have hexp2 : (5 : ℝ) ≤ Real.exp 2 := exp_two_ge_five
  have hexp4 : (25 : ℝ) ≤ Real.exp 4 := by
    have h4 : Real.exp 4 = Real.exp 2 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
    nlinarith
  have hinv4 : Real.exp (-(4 / 3 : ℝ) * 3) ≤ 1 / 25 := by
    have heq : (-(4 / 3 : ℝ) * 3) = -4 := by norm_num
    rw [heq, Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hexp4
  have hexp4_pos : 0 < Real.exp (-(4 / 3 : ℝ) * 3) := Real.exp_pos _
  have hpos : nodFlow p b z₀ 3 i ≤ 4 / 5 := by
    have hint := integratingFactor_lower_bound (lam := p.damping i) (ν := -1) (t₀ := 0) (t₁ := 3)
      hlam_pos (by norm_num)
      (y := fun t ↦ -nodFlow p b z₀ t i)
      (y' := fun t ↦ -nodCompleteVectorField p b (nodFlow p b z₀ t) i)
      (fun t ht ↦ (hasDerivAt_nodFlow_coord p b hlam hz₀ ht.1 i).neg)
      (fun t _ ↦ by
        rw [nodCompleteVectorField_apply]
        have hlt : Real.tanh (nodInput p b (nodFlow p b z₀ t) (nodFlow p b z₀ t) i) ≤ 1 :=
          (Real.tanh_lt_one _).le
        linarith)
    have hlam_eq : p.damping i = 4 / 3 := rfl
    rw [hlam_eq] at hint
    have hprod : Real.exp (-(4 / 3 : ℝ) * 3) * z₀ i ≤ Real.exp (-(4 / 3 : ℝ) * 3) * 1 :=
      mul_le_mul_of_nonneg_left (abs_le.mp (hz₀ i)).2 hexp4_pos.le
    rw [nodFlow_zero, sub_zero] at hint
    linarith
  have hneg : -(4 / 5 : ℝ) ≤ nodFlow p b z₀ 3 i := by
    have hint := integratingFactor_lower_bound (lam := p.damping i) (ν := -1) (t₀ := 0) (t₁ := 3)
      hlam_pos (by norm_num)
      (y := fun t ↦ nodFlow p b z₀ t i)
      (y' := fun t ↦ nodCompleteVectorField p b (nodFlow p b z₀ t) i)
      (fun t ht ↦ hasDerivAt_nodFlow_coord p b hlam hz₀ ht.1 i)
      (fun t _ ↦ by
        rw [nodCompleteVectorField_apply]
        have hlt : -1 ≤ Real.tanh (nodInput p b (nodFlow p b z₀ t) (nodFlow p b z₀ t) i) :=
          (Real.neg_one_lt_tanh _).le
        linarith)
    have hlam_eq : p.damping i = 4 / 3 := rfl
    rw [hlam_eq] at hint
    have hprod : Real.exp (-(4 / 3 : ℝ) * 3) * (-1) ≤ Real.exp (-(4 / 3 : ℝ) * 3) * z₀ i :=
      mul_le_mul_of_nonneg_left (abs_le.mp (hz₀ i)).1 hexp4_pos.le
    rw [nodFlow_zero, sub_zero] at hint
    linarith
  exact abs_le.mpr ⟨hneg, hpos⟩

private lemma ae_eval_zero_eq_self (p : NODParams 2) (Δt_D : ℝ) (s₀ : ABQMState 2) :
    ∀ᵐ ω ∂(abqmChainLaw p Δt_D s₀), ω 0 = s₀ := by
  have hmap : abqmChainLaw p Δt_D s₀ ((fun ω : ℕ → ABQMState 2 ↦ ω 0) ⁻¹' {s₀}) = 1 := by
    change TauCeti.Probability.markovChainLaw (Measure.dirac s₀) (abqmKernel p Δt_D)
      ((fun ω : ℕ → ABQMState 2 ↦ ω 0) ⁻¹' {s₀}) = 1
    rw [← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton s₀),
      Measure.markovChainLaw_map_eval, pow_zero]
    change (Kernel.id ∘ₘ Measure.dirac s₀) {s₀} = 1
    simp
  rw [ae_iff]
  have hpre : {ω : ℕ → ABQMState 2 | ¬ ω 0 = s₀} =
      ((fun ω : ℕ → ABQMState 2 ↦ ω 0) ⁻¹' {s₀})ᶜ := rfl
  rw [hpre, measure_compl ((measurableSet_singleton s₀).preimage (measurable_pi_apply 0))
    (measure_ne_top _ _), hmap, measure_univ, tsub_self]

private lemma ae_eval_succ_fst_eq (p : NODParams 2) (Δt_D : ℝ) (s₀ : ABQMState 2) (k : ℕ) :
    ∀ᵐ ω ∂(abqmChainLaw p Δt_D s₀), (ω (k + 1)).1 = abqmNextOpinion p Δt_D (ω k) := by
  let P := abqmChainLaw p Δt_D s₀
  have hjoint := TauCeti.Probability.markovChainLaw_map_prefix_succ_eq_compProd
    (Measure.dirac s₀) (abqmKernel p Δt_D) k
  let prefixFn : (ℕ → ABQMState 2) → Fin (k + 1) → ABQMState 2 := fun x i ↦ x i.1
  let pairFn : (ℕ → ABQMState 2) → (Fin (k + 1) → ABQMState 2) × ABQMState 2 :=
    fun x ↦ (prefixFn x, x (k + 1))
  have hpair_meas : Measurable pairFn := by fun_prop
  let E : Set ((Fin (k + 1) → ABQMState 2) × ABQMState 2) :=
    {q | q.2.1 = abqmNextOpinion p Δt_D (q.1 (Fin.last k))}
  have hm_next : Measurable (abqmNextOpinion p Δt_D) := measurable_abqmNextOpinion p Δt_D
  have hE_meas : MeasurableSet E := by
    have hf1 : Measurable fun q : (Fin (k + 1) → ABQMState 2) × ABQMState 2 ↦ q.2.1 :=
      measurable_fst.comp measurable_snd
    have hf2 : Measurable fun q : (Fin (k + 1) → ABQMState 2) × ABQMState 2 ↦
        abqmNextOpinion p Δt_D (q.1 (Fin.last k)) :=
      hm_next.comp ((measurable_pi_apply (Fin.last k)).comp measurable_fst)
    exact measurableSet_eq_fun hf1 hf2
  have hE_comp :
      ((P.map prefixFn) ⊗ₘ
        (abqmKernel p Δt_D).comap (fun w : Fin (k + 1) → ABQMState 2 ↦ w (Fin.last k))
          (measurable_pi_apply _)) E = 1 := by
    rw [Measure.compProd_apply hE_meas]
    have hsect : ∀ w : Fin (k + 1) → ABQMState 2,
        ((abqmKernel p Δt_D).comap (fun u : Fin (k + 1) → ABQMState 2 ↦ u (Fin.last k))
          (measurable_pi_apply _) w) (Prod.mk w ⁻¹' E) = 1 := by
      intro w
      rw [Kernel.comap_apply]
      let s := w (Fin.last k)
      have hmeas_set : MeasurableSet {y : ABQMState 2 | y.1 = abqmNextOpinion p Δt_D s} :=
        measurable_fst (measurableSet_singleton _)
      have hset_eq : Prod.mk w ⁻¹' E =
          {y : ABQMState 2 | y.1 = abqmNextOpinion p Δt_D s} := rfl
      rw [hset_eq, abqmKernel_apply p Δt_D s hmeas_set]
      have hif : ∀ ℓ' : Fin 2 → QueueLoc,
          (let _ : DecidablePred (· ∈ {y : ABQMState 2 | y.1 = abqmNextOpinion p Δt_D s}) :=
            Classical.decPred _
          if (abqmNextOpinion p Δt_D s, ℓ') ∈ {y : ABQMState 2 | y.1 = abqmNextOpinion p Δt_D s}
          then ENNReal.ofReal (abqmTransitionProb p Δt_D s ℓ') else 0) =
            ENNReal.ofReal (abqmTransitionProb p Δt_D s ℓ') := fun ℓ' ↦ by
        simp
      simp_rw [hif]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun ℓ' _ ↦ abqmTransitionProb_nonneg p Δt_D s ℓ'),
        sum_abqmTransitionProb, ENNReal.ofReal_one]
    simp_rw [hsect]
    rw [lintegral_one, Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ,
      measure_univ]
  have hmap1 : P (pairFn ⁻¹' E) = 1 := by
    rw [← Measure.map_apply hpair_meas hE_meas]
    have hjoint' : P.map pairFn =
        (P.map prefixFn) ⊗ₘ
          (abqmKernel p Δt_D).comap (fun w : Fin (k + 1) → ABQMState 2 ↦ w (Fin.last k))
            (measurable_pi_apply _) := by
      simpa [P, pairFn, prefixFn, abqmChainLaw_def] using hjoint
    rw [hjoint', hE_comp]
  have hpre : pairFn ⁻¹' E =
      {ω : ℕ → ABQMState 2 | (ω (k + 1)).1 = abqmNextOpinion p Δt_D (ω k)} := by
    ext ω
    simp [E, pairFn, prefixFn, Fin.last]
  rw [hpre] at hmap1
  rw [ae_iff]
  have hcompl : {ω : ℕ → ABQMState 2 | ¬ (ω (k + 1)).1 = abqmNextOpinion p Δt_D (ω k)} =
      {ω : ℕ → ABQMState 2 | (ω (k + 1)).1 = abqmNextOpinion p Δt_D (ω k)}ᶜ := rfl
  have hm_pre : MeasurableSet
      {ω : ℕ → ABQMState 2 | (ω (k + 1)).1 = abqmNextOpinion p Δt_D (ω k)} := by
    rw [← hpre]
    exact hpair_meas hE_meas
  rw [hcompl, measure_compl hm_pre (measure_ne_top _ _), hmap1, measure_univ, tsub_self]

private lemma ae_eval_succ_allW_imp (p : NODParams 2) (Δt_D : ℝ) (s₀ : ABQMState 2) (k : ℕ) :
    ∀ᵐ ω ∂(abqmChainLaw p Δt_D s₀),
      (ω (k + 1)).2 = (fun _ ↦ .W) → (ω k).2 = (fun _ ↦ .W) := by
  let P := abqmChainLaw p Δt_D s₀
  let hW_all : Fin 2 → QueueLoc := fun _ ↦ .W
  have hbad : ∀ ℓ₀ : Fin 2 → QueueLoc, ℓ₀ ≠ hW_all →
      P ({ω : ℕ → ABQMState 2 | (ω k).2 = ℓ₀} ∩
        (fun ω : ℕ → ABQMState 2 ↦ ω (k + 1)) ⁻¹' {s' : ABQMState 2 | s'.2 = hW_all}) = 0 := by
    intro ℓ₀ hne
    have hB : MeasurableSet[Filtration.piLE k] {ω : ℕ → ABQMState 2 | (ω k).2 = ℓ₀} := by
      have hm := (adapted_coord_piLE 2) k
      exact (measurable_snd.comp hm) (MeasurableSet.of_discrete (s := {ℓ₀}))
    have hB_pi : MeasurableSet {ω : ℕ → ABQMState 2 | (ω k).2 = ℓ₀} :=
      (Filtration.le _ k) _ hB
    have hC : MeasurableSet {s' : ABQMState 2 | s'.2 = hW_all} :=
      measurable_snd (MeasurableSet.of_discrete (s := {hW_all}))
    change TauCeti.Probability.markovChainLaw (Measure.dirac s₀) (abqmKernel p Δt_D)
      ({ω : ℕ → ABQMState 2 | (ω k).2 = ℓ₀} ∩
        (fun ω : ℕ → ABQMState 2 ↦ ω (k + 1)) ⁻¹' {s' : ABQMState 2 | s'.2 = hW_all}) = 0
    rw [Measure.markovChainLaw_inter_preimage_eval_succ (Measure.dirac s₀) (abqmKernel p Δt_D)
      k hB hC]
    have hzero : Set.EqOn
        (fun ω : ℕ → ABQMState 2 ↦
          abqmKernel p Δt_D (ω k) {s' : ABQMState 2 | s'.2 = hW_all})
        0 {ω : ℕ → ABQMState 2 | (ω k).2 = ℓ₀} := by
      intro ω hω
      have hne_ω : (ω k).2 ≠ hW_all := fun heq ↦ hne (hω ▸ heq)
      obtain ⟨i₀, hi₀⟩ : ∃ i₀, (ω k).2 i₀ ≠ .W := by
        by_contra hall
        push Not at hall
        exact hne_ω (funext hall)
      have hwt0 : abqmAgentWeight ((ω k).2 i₀) (hW_all i₀)
          (abqmNextOpinion p Δt_D (ω k) i₀) = 0 := by
        cases hc : (ω k).2 i₀
        · exact absurd hc hi₀
        · simp [hW_all]
        · simp [hW_all]
      have hprob0 : abqmTransitionProb p Δt_D (ω k) hW_all = 0 := by
        rw [abqmTransitionProb_def]
        exact Finset.prod_eq_zero (Finset.mem_univ i₀) hwt0
      change abqmKernel p Δt_D (ω k) {s' : ABQMState 2 | s'.2 = hW_all} = 0
      rw [abqmKernel_apply_snd_eq, hprob0, ENNReal.ofReal_zero]
    rw [setLIntegral_congr_fun hB_pi hzero]
    simp
  have hsub : {ω : ℕ → ABQMState 2 | ¬ ((ω (k + 1)).2 = hW_all → (ω k).2 = hW_all)} ⊆
      ⋃ (ℓ₀ : Fin 2 → QueueLoc) (_ : ℓ₀ ≠ hW_all),
        ({ω : ℕ → ABQMState 2 | (ω k).2 = ℓ₀} ∩
          (fun ω : ℕ → ABQMState 2 ↦ ω (k + 1)) ⁻¹' {s' : ABQMState 2 | s'.2 = hW_all}) := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, not_imp] at hω
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage]
    exact ⟨(ω k).2, hω.2, rfl, hω.1⟩
  rw [ae_iff]
  exact measure_mono_null hsub (measure_iUnion_null fun ℓ₀ ↦
    measure_iUnion_null fun hne ↦ hbad ℓ₀ hne)

/-- Concrete $N = 2$ non-degenerate intended-domain witness for **Theorem 1**: two agents with
positive damping ($\lambda_i = 4/3 \ge 1$),
self-reinforcement ($\omega_i = 1$), basal attention ($u_{0_i} = 10$), social coupling
($\alpha_i = 1$ along the bidirectional adjacency graph $\mathbf{1}\mathbf{1}^T - I$),
environmental weight ($\gamma_i = 12$), decision step $\Delta t_D = 3$, starting state
$\boldsymbol{z}_0 = (1, 1)$ in the waiting pool $\boldsymbol{\ell}_0 = (W, W)$ satisfy every
hypothesis of `finite_expected_nash_hitting_time` jointly ($\zeta = 1/3$, $\overline{m} = 1$,
$\psi = 4/5$) and hit the Nash configuration band $\mathcal{N}$ almost surely in finite expected
time. -/
theorem theorem1_n2_intended_domain_witness :
    ∃ (p : NODParams 2) (Δt_D : ℝ) (s₀ : ABQMState 2) (ζ mBar ψ : ℝ),
      (∃ i j, p.adj i j ≠ 0) ∧ (∀ i, 0 < p.selfWeight i) ∧ (∀ i, 0 < p.socialWeight i) ∧
      (∀ i, 0 < p.envWeight i) ∧ ¬ inNashBand s₀.2 ∧
      s₀ ∈ abqmOpinionBox 2 ∧ 0 < ζ ∧ (∀ i, 1 ≤ p.damping i) ∧
      (∀ i, 0 ≤ p.selfWeight i) ∧ 0 ≤ p.attnGain ∧ (∀ i, 0 ≤ p.socialWeight i) ∧
      (∀ i, 0 ≤ p.envWeight i) ∧ 0 < mBar ∧
      (∀ i, p.selfWeight i * (|p.basalAttn i| + p.attnGain) +
        p.socialWeight i * matrixLinftyNorm p.adj + mBar ≤ p.envWeight i * 2) ∧
      (∀ i, (1 / p.damping i) *
        Real.log ((p.damping i + Real.tanh mBar) / Real.tanh mBar) < Δt_D) ∧
      0 ≤ ψ ∧ ψ < 1 ∧
      (∀ᵐ ω ∂(abqmChainLaw p Δt_D s₀), nashHitTime 2 ω < ⊤) ∧
      (∫⁻ ω, (nashHitTime 2 ω : ℝ≥0∞) ∂(abqmChainLaw p Δt_D s₀) ≠ ⊤) ∧
      (∫⁻ ω, (nashHitTime 2 ω : ℝ≥0∞) ∂(abqmChainLaw p Δt_D s₀)).toReal ≤
        (2 : ℝ) / ζ +
          1 / nashHitMinProb 2 (by decide) (uniformOpinionLowerBound p (by decide) mBar Δt_D)
            ψ := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := witnessAdj
  let p : NODParams 2 := witnessParams
  let Δt_D : ℝ := 3
  let s₀ : ABQMState 2 := (fun _ ↦ 1, fun _ ↦ .W)
  let ζ : ℝ := 1 / 3
  let mBar : ℝ := 1
  let ψ : ℝ := 4 / 5
  have hlam : ∀ i, 1 ≤ p.damping i := fun _ ↦ by norm_num [p, witnessParams]
  have hω : ∀ i, 0 ≤ p.selfWeight i := fun _ ↦ by norm_num [p, witnessParams]
  have hK : 0 ≤ p.attnGain := by norm_num [p, witnessParams]
  have hα : ∀ i, 0 ≤ p.socialWeight i := fun _ ↦ by norm_num [p, witnessParams]
  have hγ : ∀ i, 0 ≤ p.envWeight i := fun _ ↦ by norm_num [p, witnessParams]
  have hs₀ : s₀ ∈ abqmOpinionBox 2 := fun _ ↦ by norm_num [s₀]
  have hA_norm : matrixLinftyNorm p.adj = 1 := by
    rw [matrixLinftyNorm_eq_sup]
    have hrow : ∀ i : Fin 2, ∑ j : Fin 2, ‖p.adj i j‖₊ = 1 := fun i ↦ by
      fin_cases i <;> simp [p, witnessParams, witnessAdj, Fin.sum_univ_two]
    have hsup : ((Finset.univ : Finset (Fin 2)).sup fun i ↦ ∑ j : Fin 2, ‖p.adj i j‖₊) = 1 := by
      refine le_antisymm (Finset.sup_le fun i _ ↦ by rw [hrow i]) ?_
      simpa [hrow 0] using
        Finset.le_sup (f := fun i ↦ ∑ j : Fin 2, ‖p.adj i j‖₊) (Finset.mem_univ 0)
    rw [hsup, NNReal.coe_one]
  have hsuff : ∀ i, p.selfWeight i * (|p.basalAttn i| + p.attnGain) +
      p.socialWeight i * matrixLinftyNorm p.adj + mBar ≤ p.envWeight i * 2 := fun _ ↦ by
    rw [hA_norm]
    norm_num [p, witnessParams, mBar]
  have hdt : ∀ i, (1 / p.damping i) *
      Real.log ((p.damping i + Real.tanh mBar) / Real.tanh mBar) < Δt_D := fun _ ↦ by
    have htanh1 : (2 / 3 : ℝ) ≤ Real.tanh 1 := tanh_one_ge_two_thirds
    have hrat : ((4 / 3 : ℝ) + Real.tanh 1) / Real.tanh 1 ≤ 3 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    have hlog : Real.log (((4 / 3 : ℝ) + Real.tanh 1) / Real.tanh 1) ≤ Real.log 3 :=
      Real.log_le_log (by positivity) hrat
    have hexp2 : (5 : ℝ) ≤ Real.exp 2 := exp_two_ge_five
    have hexp4 : (3 : ℝ) < Real.exp 4 := by
      have h4 : Real.exp 4 = Real.exp 2 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
      nlinarith
    have hlog3 : Real.log 3 < 4 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp4
    dsimp only [p, witnessParams, mBar, Δt_D]
    linarith
  have hupper : ∀ k : ℕ, ∀ᵐ ω ∂(abqmChainLaw p Δt_D s₀),
      countW (ω k).2 = 0 → ¬ inNashBand (ω k).2 →
        ∀ i, (if 0 < queueImbalance (ω k).2 then (ω k).2 i = .A else (ω k).2 i = .B) →
          |abqmNextOpinion p Δt_D (ω k) i| ≤ ψ := fun k ↦ by
    filter_upwards [markovChainLaw_ae_mem_opinionBox p Δt_D hlam (by norm_num [Δt_D]) hs₀] with
      ω hω_box _ _ i _
    rw [abqmNextOpinion_def]
    exact witness_abs_le_four_fifths (ω k).1 (hω_box k) (queueImbalance (ω k).2 : ℝ) i
  have hww_inv : ∀ k : ℕ, ∀ᵐ ω ∂(abqmChainLaw p Δt_D s₀),
      (ω k).2 = (fun _ ↦ .W) → ∀ i, 1 / 3 ≤ (ω k).1 i ∧ (ω k).1 i ≤ 1 := by
    intro k
    induction k with
    | zero =>
      filter_upwards [ae_eval_zero_eq_self p Δt_D s₀] with ω h0 _ i
      rw [h0]
      norm_num [s₀]
    | succ k ih =>
      filter_upwards [ih, ae_eval_succ_fst_eq p Δt_D s₀ k,
        ae_eval_succ_allW_imp p Δt_D s₀ k] with ω ihk hfst hallW hWsucc i
      have hWk := hallW hWsucc
      have hk_bd := ihk hWk
      rw [hfst, abqmNextOpinion_def]
      have himb0 : (queueImbalance (ω k).2 : ℝ) = 0 := by
        rw [hWk]
        have hA0 : countA (fun _ : Fin 2 ↦ QueueLoc.W) = 0 := by simp [countA_def]
        have hB0 : countB (fun _ : Fin 2 ↦ QueueLoc.W) = 0 := by simp [countB_def]
        rw [queueImbalance_def, hA0, hB0]
        simp
      rw [himb0]
      have h13 : 1 / 3 ≤ nodFlow p 0 (ω k).1 Δt_D i :=
        witness_ww_lower (ω k).1 (fun j ↦ (hk_bd j).1) (fun j ↦ (hk_bd j).2) Δt_D
          (by norm_num [Δt_D]) i
      have hub : nodFlow p 0 (ω k).1 Δt_D i ≤ 1 := by
        have hz_k : ∀ j, |(ω k).1 j| ≤ 1 := fun j ↦
          abs_le.mpr ⟨by linarith [(hk_bd j).1], (hk_bd j).2⟩
        exact (abs_le.mp (abs_nodFlow_le_one p 0 hlam hz_k (by norm_num [Δt_D]) i)).2
      exact ⟨h13, hub⟩
  have hjoin : ∀ k : ℕ, ∀ᵐ ω ∂(abqmChainLaw p Δt_D s₀), 0 < countW (ω k).2 →
      ∃ i : Fin 2, (ω k).2 i = .W ∧ ζ ≤ |abqmNextOpinion p Δt_D (ω k) i| := by
    intro k
    filter_upwards [markovChainLaw_ae_mem_opinionBox p Δt_D hlam (by norm_num [Δt_D]) hs₀,
      hww_inv k] with ω hω_box hω_ww hWpos
    have hW_le2 : countW (ω k).2 ≤ 2 := countW_le (ω k).2
    have hcases : countW (ω k).2 = 1 ∨ countW (ω k).2 = 2 := by omega
    rcases hcases with hW1 | hW2
    · have hposW : (Finset.univ.filter fun i ↦ (ω k).2 i = .W).Nonempty :=
        Finset.card_pos.mp (by rwa [← countW_def])
      obtain ⟨i₀, hi₀⟩ := hposW
      have hi₀W : (ω k).2 i₀ = .W := (Finset.mem_filter.mp hi₀).2
      refine ⟨i₀, hi₀W, ?_⟩
      have himb_abs : |(queueImbalance (ω k).2 : ℝ)| = 1 := by
        have hsum := countW_add_countA_add_countB (ω k).2
        have hAB : countA (ω k).2 + countB (ω k).2 = 1 := by omega
        rw [queueImbalance_def]
        rcases (show countA (ω k).2 = 1 ∧ countB (ω k).2 = 0 ∨
            countA (ω k).2 = 0 ∧ countB (ω k).2 = 1 by omega) with ⟨hA, hB⟩ | ⟨hA, hB⟩
        · rw [hA, hB]; norm_num
        · rw [hA, hB]; norm_num
      let b : ℝ := (queueImbalance (ω k).2 : ℝ)
      let σ : ℝ := cheaperQueueDirection (ω k).2
      have hb_ne : b ≠ 0 := by
        intro h0
        have hb0 : (queueImbalance (ω k).2 : ℝ) = 0 := h0
        rw [hb0, abs_zero] at himb_abs
        norm_num at himb_abs
      have hσ_abs : |σ| = 1 := by
        dsimp only [σ]
        rw [cheaperQueueDirection_def, abs_neg]
        rcases Real.sign_apply_eq_of_ne_zero (queueImbalance (ω k).2 : ℝ) hb_ne with h | h <;>
          simp [h]
      have hσ_tanh : ∀ x : ℝ, σ * Real.tanh x = Real.tanh (σ * x) := fun x ↦ by
        rcases (abs_eq zero_le_one).mp hσ_abs with h1 | hm1
        · simp [h1]
        · simp [hm1, Real.tanh_neg]
      have hσb : σ * (-12 * b) = 12 * |b| := by
        have hsign : Real.sign b * b = |b| := by
          rcases lt_trichotomy b 0 with hlt | heq | hgt
          · rw [Real.sign_of_neg hlt, abs_of_neg hlt]; ring
          · exact absurd heq hb_ne
          · rw [Real.sign_of_pos hgt, abs_of_pos hgt]; ring
        calc
          σ * (-12 * b) = 12 * (Real.sign b * b) := by
            simp only [σ, cheaperQueueDirection_def]; ring
          _ = 12 * |b| := by rw [hsign]
      have hderiv : ∀ t ∈ Set.Icc 0 Δt_D,
          HasDerivAt (fun s ↦ σ * nodFlow p b (ω k).1 s i₀)
            (σ * nodCompleteVectorField p b (nodFlow p b (ω k).1 t) i₀) t := fun t ht ↦
        (hasDerivAt_nodFlow_coord p b hlam (hω_box k) ht.1 i₀).const_mul σ
      have hineq : ∀ t ∈ Set.Icc 0 Δt_D,
          Real.tanh 1 ≤ σ * nodCompleteVectorField p b (nodFlow p b (ω k).1 t) i₀ +
            p.damping i₀ * (σ * nodFlow p b (ω k).1 t i₀) := by
        intro t ht
        have hzt : ∀ j, |nodFlow p b (ω k).1 t j| ≤ 1 :=
          fun j ↦ abs_nodFlow_le_one p b hlam (hω_box k) ht.1 j
        have heq_rhs : σ * nodCompleteVectorField p b (nodFlow p b (ω k).1 t) i₀ +
            p.damping i₀ * (σ * nodFlow p b (ω k).1 t i₀) =
            Real.tanh (σ * nodInput p b (nodFlow p b (ω k).1 t) (nodFlow p b (ω k).1 t) i₀) := by
          rw [nodCompleteVectorField_apply, mul_add, ← hσ_tanh]
          ring
        rw [heq_rhs]
        refine strictMono_tanh_witness.monotone ?_
        have hself : |nodFlow p b (ω k).1 t i₀| ≤ 1 := hzt i₀
        have hsoc : |∑ j ∈ Finset.univ.erase i₀, A i₀ j * nodFlow p b (ω k).1 t j| ≤ 1 :=
          (abs_sum_erase_mul_le_matrixLinftyNorm p.adj hzt i₀).trans hA_norm.le
        have hsplit : σ * nodInput p b (nodFlow p b (ω k).1 t) (nodFlow p b (ω k).1 t) i₀ =
            σ * (-12 * b) + σ * (10 * nodFlow p b (ω k).1 t i₀ +
              ∑ j ∈ Finset.univ.erase i₀, A i₀ j * nodFlow p b (ω k).1 t j) := by
          rw [nodInput_def]
          have hp_self : p.selfWeight i₀ = 1 := rfl
          have hp_basal : p.basalAttn i₀ = 10 := rfl
          have hp_gain : p.attnGain = 0 := rfl
          have hp_soc : p.socialWeight i₀ = 1 := rfl
          have hp_env : p.envWeight i₀ = 12 := rfl
          have hp_adj : p.adj = A := rfl
          rw [hp_self, hp_basal, hp_gain, hp_soc, hp_env, hp_adj]
          ring
        rw [hsplit, hσb, himb_abs, mul_one]
        have hpert_abs : |σ * (10 * nodFlow p b (ω k).1 t i₀ +
            ∑ j ∈ Finset.univ.erase i₀, A i₀ j * nodFlow p b (ω k).1 t j)| ≤ 11 := by
          rw [abs_mul, hσ_abs, one_mul]
          calc
            |10 * nodFlow p b (ω k).1 t i₀ +
                ∑ j ∈ Finset.univ.erase i₀, A i₀ j * nodFlow p b (ω k).1 t j|
              ≤ |10 * nodFlow p b (ω k).1 t i₀| +
                  |∑ j ∈ Finset.univ.erase i₀, A i₀ j * nodFlow p b (ω k).1 t j| :=
                abs_add_le _ _
            _ = 10 * |nodFlow p b (ω k).1 t i₀| +
                  |∑ j ∈ Finset.univ.erase i₀, A i₀ j * nodFlow p b (ω k).1 t j| := by
                rw [abs_mul, abs_of_nonneg (by norm_num)]
            _ ≤ 10 * 1 + 1 := add_le_add (by linarith) hsoc
            _ = 11 := by norm_num
        linarith [(abs_le.mp hpert_abs).1]
      have hlam_pos : 0 < p.damping i₀ := by norm_num [p, witnessParams]
      have hint := integratingFactor_lower_bound hlam_pos (by norm_num [Δt_D] : (0 : ℝ) ≤ Δt_D)
        hderiv hineq
      have hneg1 : -1 ≤ σ * (ω k).1 i₀ := by
        have h0 : |σ * (ω k).1 i₀| ≤ 1 := by
          rw [abs_mul, hσ_abs, one_mul]
          exact hω_box k i₀
        exact (abs_le.mp h0).1
      have hexp4_pos : 0 < Real.exp (-(4 / 3 : ℝ) * 3) := Real.exp_pos _
      have hexp4 : (25 : ℝ) ≤ Real.exp 4 := by
        have h4 : Real.exp 4 = Real.exp 2 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
        nlinarith [exp_two_ge_five]
      have hinv4 : Real.exp (-(4 / 3 : ℝ) * 3) ≤ 1 / 25 := by
        have heq : (-(4 / 3 : ℝ) * 3) = -4 := by norm_num
        rw [heq, Real.exp_neg, ← one_div]
        exact one_div_le_one_div_of_le (by norm_num) hexp4
      have htanh1 : (2 / 3 : ℝ) ≤ Real.tanh 1 := tanh_one_ge_two_thirds
      have hlb_val : ζ ≤
          Real.exp (-p.damping i₀ * (Δt_D - 0)) * (σ * (ω k).1 i₀) +
            (Real.tanh 1 / p.damping i₀) * (1 - Real.exp (-p.damping i₀ * (Δt_D - 0))) := by
        have hlam_eq : p.damping i₀ = 4 / 3 := rfl
        have hdt_eq : Δt_D = 3 := rfl
        rw [hlam_eq, hdt_eq, sub_zero]
        nlinarith [mul_le_mul_of_nonneg_left hneg1 hexp4_pos.le]
      have hσ_next : ζ ≤ σ * abqmNextOpinion p Δt_D (ω k) i₀ := by
        rw [abqmNextOpinion_def]
        have hint' := hint
        rw [nodFlow_zero] at hint'
        exact hlb_val.trans hint'
      have habs_eq : |σ * abqmNextOpinion p Δt_D (ω k) i₀| = |abqmNextOpinion p Δt_D (ω k) i₀| := by
        rw [abs_mul, hσ_abs, one_mul]
      exact hσ_next.trans (habs_eq ▸ le_abs_self _)
    · have hW_all : (ω k).2 = fun _ ↦ .W := by
        ext i
        by_contra hne
        have hsub : (Finset.univ.filter fun j ↦ (ω k).2 j = .W) ⊆ Finset.univ.erase i := by
          intro j hj
          rw [Finset.mem_erase]
          rw [Finset.mem_filter] at hj
          exact ⟨fun hij ↦ hne (hij ▸ hj.2), Finset.mem_univ _⟩
        have hcard : countW (ω k).2 ≤ (Finset.univ.erase i : Finset (Fin 2)).card := by
          rw [countW_def]
          exact Finset.card_le_card hsub
        simp only [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
          Fintype.card_fin] at hcard
        omega
      have hk_bd := hω_ww hW_all
      refine ⟨0, congrFun hW_all 0, ?_⟩
      rw [abqmNextOpinion_def, hW_all]
      have himb0 : (queueImbalance (fun _ : Fin 2 ↦ QueueLoc.W) : ℝ) = 0 := by
        have hA0 : countA (fun _ : Fin 2 ↦ QueueLoc.W) = 0 := by simp [countA_def]
        have hB0 : countB (fun _ : Fin 2 ↦ QueueLoc.W) = 0 := by simp [countB_def]
        rw [queueImbalance_def, hA0, hB0]
        simp
      rw [himb0]
      have h13 : ζ ≤ nodFlow p 0 (ω k).1 Δt_D 0 :=
        witness_ww_lower (ω k).1 (fun j ↦ (hk_bd j).1) (fun j ↦ (hk_bd j).2) Δt_D
          (by norm_num [Δt_D]) 0
      exact h13.trans (le_abs_self _)
  have hthm := finite_expected_nash_hitting_time p (by decide) Δt_D s₀ hs₀
    (by norm_num [ζ] : 0 < ζ) hlam hω hK hα hγ hjoin (by norm_num [mBar] : 0 < mBar) hsuff hdt
    (by norm_num [ψ] : 0 ≤ ψ) (by norm_num [ψ] : ψ < 1) hupper
  refine ⟨p, Δt_D, s₀, ζ, mBar, ψ, ⟨0, 1, by simp [p, witnessParams, witnessAdj]⟩,
    fun _ ↦ by norm_num [p, witnessParams], fun _ ↦ by norm_num [p, witnessParams],
    fun _ ↦ by norm_num [p, witnessParams], ?_, hs₀, by norm_num [ζ], hlam, hω, hK, hα,
    hγ, by norm_num [mBar], hsuff, hdt, by norm_num [ψ], by norm_num [ψ], hthm.1, hthm.2.1,
    hthm.2.2⟩
  intro hband
  have hW0 : countW s₀.2 = 0 := hband.1
  have hW2 : countW s₀.2 = 2 := by simp [s₀, countW_def]
  omega

end Witness

end Papers.arxiv_2603_27972
