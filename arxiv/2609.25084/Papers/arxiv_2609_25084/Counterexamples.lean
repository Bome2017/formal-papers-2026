module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yitzchak Shmalo, "Finite-state
   counterexamples to Ross's second queueing conjecture", arXiv:2609.25084 (v1),
   https://arxiv.org/abs/2609.25084. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_25084.ExponentialMixtures
public import Papers.arxiv_2609_25084.VarianceCriterion

/-!
# Finite-State Counterexamples to Ross's Second Queueing Conjecture

Formalizes the three main counterexample theorems of Shmalo (`arXiv:2609.25084v1`) and their
arrival-Palm waiting-time reversals:

- `counterexample_64_states` (`\label{thm:64}`, `\eqref{eq:64main}`, Section 8): the 64-state
  cyclic Markov arrival rate `g₆₄(X_t)` with `η = 1 / 2048` and `B ~ Unif[99/100, 101/100]` has
  strictly positive off-diagonal transition rates, finite exponential workload moments,
  `w_ε(3π) - w_ε(2π) > ε² / 600`, and arrival-Palm waiting-time gap
  `d_ε(3π) - d_ε(2π) > ε / 1200` for all `0 < ε ≤ 10⁻⁴`.
- `counterexample_positive_autocovariance` (`\label{thm:positive}`, `\eqref{eq:poscovintro}`,
  `\eqref{eq:positivegap}`, Section 8): the 128-state product-plus-refresh Markov arrival rate
  `F_+(t)` has strictly positive autocovariance `Cov(F_+(0), F_+(t)) > 0` at every lag `t ∈ ℝ`,
  strictly positive off-diagonal transition rates, finite exponential workload moments,
  `w⁺_ε(3π) - w⁺_ε(2π) > ε² / 500`, and arrival-Palm waiting-time gap
  `d⁺_ε(3π) - d⁺_ε(2π) > ε / 1500` for all `0 < ε ≤ 10⁻⁵`.
- `counterexample_many_peaks` (`\label{thm:many}`, `\eqref{eq:manygaps}`, Section 5 & Section 8):
  for every `N ≥ 1` (`L = N + 1`), the `1024 L³`-state cyclic Markov arrival rate with
  `η = 1 / (1024 L³)` and `B ~ Unif[1 - 1/(100 L), 1 + 1/(100 L)]` exhibits `N` strict peaks at
  `(2j + 1)π` over both `2jπ` and `(2j + 2)π` (`1 ≤ j ≤ N`) with normalized workload gaps
  `> ε² / (100 L²)` and arrival-Palm waiting-time gaps `> ε / (200 L²)` for all
  `0 < ε ≤ 1 / (10000 L²)`.

## Source correspondence

- `main.tex` (`arXiv:2609.25084v1`):
  - Section 1 & Section 3 (`\label{thm:64}`, `\eqref{eq:64main}`, `\eqref{eq:Aunit}`):
    `counterexample_64_states`.
  - Section 1 & Section 4 (`\label{thm:positive}`, `\eqref{eq:poscovintro}`,
    `\eqref{eq:positivegap}`): `counterexample_positive_autocovariance`.
  - Section 5 (`\label{thm:many}`, `\eqref{eq:manygaps}`): `counterexample_many_peaks`.
  - Section 8 (`\label{sec:palm}`, `main.tex` lines 718–726): Palm waiting-time gap inequalities
    included in all three theorems.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Matrix ENNReal NNReal ProbabilityTheory Topology Interval

namespace Papers.arxiv_2609_25084

section CounterexampleHelpers

private lemma integrable_exp_retainedWorkload {Ω_F : Type*} [MeasurableSpace Ω_F]
    (P_F : Measure Ω_F) [IsProbabilityMeasure P_F]
    (ν_B : Measure ℝ) [IsProbabilityMeasure ν_B]
    {B_max : ℝ} (hB_pos : 0 < B_max)
    (hB_supp : ∀ᵐ b ∂ν_B, b ∈ Set.Icc (0 : ℝ) B_max)
    {ε M : ℝ} (hε : 0 ≤ ε) (hM : 0 < M)
    (hstab : ε * M * (∫ b, b ∂ν_B) < 1)
    {F : ℝ → Ω_F → ℝ} (hF_meas : Measurable (Function.uncurry F))
    (hF_le : ∀ t ω, F t ω ≤ M)
    (c : ℝ) :
    ∃ s' : ℝ, 0 < s' ∧
      Integrable (fun ω ↦ Real.exp (s' * retainedWorkload F M c 0 ω))
        (coxMeasure P_F ν_B (ε * M)) := by
  obtain ⟨s', hs', hdom⟩ :=
    integrable_exp_fullWorkload P_F ν_B hB_pos hB_supp (mul_nonneg hε hM.le) hstab
  refine ⟨s', hs', ?_⟩
  let P := coxMeasure P_F ν_B (ε * M)
  have hm_V : AEMeasurable (retainedWorkload F M c 0 : CoxSampleSpace Ω_F → ℝ) P := by
    have heq : (retainedWorkload F M c 0 : CoxSampleSpace Ω_F → ℝ) =
        (fun A ↦ reichWorkloadAt A 0) ∘ retainedMarkedConfig F M c := by
      ext ω; rw [retainedWorkload_def]; rfl
    rw [heq]
    exact (measurable_reichWorkloadAt 0).comp_aemeasurable
      (aemeasurable_retainedMarkedConfig P_F ν_B (ε * M) hF_meas hM hF_le c)
  have hm_exp : AEMeasurable (fun ω ↦ Real.exp (s' * retainedWorkload F M c 0 ω)) P :=
    Real.measurable_exp.comp_aemeasurable (hm_V.const_mul s')
  have hae_fin := ae_reichWorkloadENN_fullMarkedConfig_shift_lt_top
    P_F ν_B hB_pos hB_supp (mul_nonneg hε hM.le) hstab 0
  refine hdom.mono' hm_exp.aestronglyMeasurable ?_
  filter_upwards [hae_fin] with ω hfin
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (retainedWorkload_le_fullWorkload hM hF_le c 0 ω hfin) hs'.le)

private lemma intervalIntegral_one_sub : (∫ u in (0 : ℝ)..1, (1 - u)) = 1 / 2 := by
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    (Continuous.intervalIntegrable (by fun_prop) 0 1),
    intervalIntegral.integral_const, integral_id]
  norm_num

private lemma secondOrderCoeff_cyclic_unit {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    {η : ℝ} (hη : 0 ≤ η) {c : ℝ} (hc : 0 < c) :
    secondOrderCoeff
        (ctmcPathMeasure (cyclicGenerator m η) (uniformZMod m))
        (Measure.dirac 1)
        (fun t ω ↦ cyclicObservable m (ctmcProcess t ω)) c =
      2 + (1 / 2) * oscillatoryKernel (cyclicDamping m η) c := by
  rw [secondOrderCoeff_dirac_one]
  have hcongr : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      (1 - u) * ∫ ω₁, cyclicObservable m (ctmcProcess 0 ω₁) *
          cyclicObservable m (ctmcProcess (-c * u) ω₁)
          ∂(ctmcPathMeasure (cyclicGenerator m η) (uniformZMod m)) =
        4 * (1 - u) +
          (1 / 2) * ((1 - u) * Real.exp (-(cyclicDamping m η) * c * u) * Real.cos (c * u)) := by
    intro u hu
    rw [Set.uIcc_of_le zero_le_one] at hu
    rw [integral_mul_cyclicObservable hm hη (-c * u)]
    have habs : |-c * u| = c * u := by
      rw [abs_mul, abs_neg, abs_of_pos hc, abs_of_nonneg hu.1]
    have hcos : Real.cos (-c * u) = Real.cos (c * u) := by
      have harg : -c * u = -(c * u) := by ring
      rw [harg, Real.cos_neg]
    have hexp_arg : -(cyclicDamping m η) * (c * u) = -(cyclicDamping m η) * c * u := by ring
    rw [habs, hcos, hexp_arg]
    ring
  rw [intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral_one_sub, oscillatoryKernel_apply]
  ring

private lemma secondOrderCoeff_positiveCov_unit {c : ℝ} (hc : 0 < c) :
    secondOrderCoeff
        (ctmcPathMeasure positiveCovGenerator uniformProd128)
        (Measure.dirac 1)
        (fun t ω ↦ positiveCovObservable (ctmcProcess t ω)) c =
      9 / 2 +
        (∫ u in (0 : ℝ)..1, (1 - u) * Real.exp (-(11 / 100000 : ℝ) * c * u)) +
        (1 / 2) * oscillatoryKernel (cyclicDamping 64 (1 / 2048) + 1 / 100000) c := by
  have hQ := isMarkovGenerator_positiveCovGenerator
  have hπ_prob := isProbDist_uniformProd128
  have hπ := vecMul_positiveCovGenerator_uniform
  have _ := isProbabilityMeasure_ctmcPathMeasure hQ hπ_prob hπ
  have hstat := isStationaryProcess_ctmcProcess hQ hπ_prob hπ positiveCovObservable
  have hmem (s : ℝ) :
      MemLp (fun ω ↦ positiveCovObservable (ctmcProcess s ω)) 2
        (ctmcPathMeasure positiveCovGenerator uniformProd128) := by
    refine MemLp.of_bound ((hstat.measurable_eval s).aestronglyMeasurable) 5
      (Eventually.of_forall fun ω ↦ ?_)
    have hb := positiveCovObservable_mem_Ioo (ctmcProcess s ω)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hb.1, hb.2]
  have hmul (s : ℝ) :
      (∫ ω, positiveCovObservable (ctmcProcess 0 ω) * positiveCovObservable (ctmcProcess s ω)
        ∂(ctmcPathMeasure positiveCovGenerator uniformProd128)) =
      9 + Real.exp (-(11 / 100000 : ℝ) * |s|) +
        (1 / 2) * Real.exp (-(cyclicDamping 64 (1 / 2048) + 1 / 100000) * |s|) * Real.cos s := by
    have hcov := covariance_positiveCovObservable s
    rw [ProbabilityTheory.covariance_eq_sub (hmem 0) (hmem s),
      integral_positiveCovObservable 0, integral_positiveCovObservable s] at hcov
    dsimp only [Pi.mul_apply] at hcov
    have hrate : (1 / 10000 + 1 / 100000 : ℝ) = 11 / 100000 := by norm_num
    rw [hrate] at hcov
    linarith
  rw [secondOrderCoeff_dirac_one]
  have hcongr : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      (1 - u) * ∫ ω₁, positiveCovObservable (ctmcProcess 0 ω₁) *
          positiveCovObservable (ctmcProcess (-c * u) ω₁)
          ∂(ctmcPathMeasure positiveCovGenerator uniformProd128) =
        (9 * (1 - u) + (1 - u) * Real.exp (-(11 / 100000 : ℝ) * c * u)) +
          (1 / 2) * ((1 - u) *
            Real.exp (-(cyclicDamping 64 (1 / 2048) + 1 / 100000) * c * u) *
            Real.cos (c * u)) := by
    intro u hu
    rw [Set.uIcc_of_le zero_le_one] at hu
    rw [hmul (-c * u)]
    have habs : |-c * u| = c * u := by
      rw [abs_mul, abs_neg, abs_of_pos hc, abs_of_nonneg hu.1]
    have hcos : Real.cos (-c * u) = Real.cos (c * u) := by
      have harg : -c * u = -(c * u) := by ring
      rw [harg, Real.cos_neg]
    have hexp1 : -(11 / 100000 : ℝ) * (c * u) = -(11 / 100000 : ℝ) * c * u := by ring
    have hexp2 : -(cyclicDamping 64 (1 / 2048) + 1 / 100000) * (c * u) =
        -(cyclicDamping 64 (1 / 2048) + 1 / 100000) * c * u := by ring
    rw [habs, hcos, hexp1, hexp2]
    ring
  rw [intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1),
    intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral_one_sub, oscillatoryKernel_apply]
  ring

private lemma counterexample_endpoint_bound {S : Type} [Fintype S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (Q : Matrix S S ℝ) (π : S → ℝ) (f : S → ℝ)
    (hQ : Q.IsMarkovGenerator) (hπ_prob : IsProbDist π) (hπ_stat : π ᵥ* Q = 0)
    {M a C₀ L_C gap_low : ℝ} (hM : 0 < M) (ha_pos : 0 < a)
    (hmean : ∀ t : ℝ, (∫ ω, f (ctmcProcess t ω) ∂(ctmcPathMeasure Q π)) = a)
    (hf_nonneg : ∀ x : S, 0 ≤ f x) (hf_le : ∀ x : S, f x ≤ M)
    (hC_rng : ∀ t : ℝ,
      (∫ ω₁, f (ctmcProcess 0 ω₁) * f (ctmcProcess t ω₁) ∂(ctmcPathMeasure Q π)) ∈
        Set.Icc C₀ (C₀ + L_C))
    {ν_B : Measure ℝ} [IsProbabilityMeasure ν_B]
    {B_max : ℝ} (hB_pos : 0 < B_max)
    (hB_supp : ∀ᵐ b ∂ν_B, b ∈ Set.Icc (0 : ℝ) B_max)
    (hb₁ : (∫ b, b ∂ν_B) = 1)
    (hb₂_int : Integrable (fun b : ℝ ↦ b ^ 2) ν_B)
    {ε : ℝ} (hε_pos : 0 < ε) (hstab : ε * M * (∫ b, b ∂ν_B) < 1)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hmargin : gap_low <
      (secondOrderCoeff (ctmcPathMeasure Q π) (Measure.dirac 1)
          (fun t ω ↦ f (ctmcProcess t ω)) c₂ -
        secondOrderCoeff (ctmcPathMeasure Q π) (Measure.dirac 1)
          (fun t ω ↦ f (ctmcProcess t ω)) c₁) -
      L_C * (Var[id; ν_B] / 2) -
      (ε * M ^ 3 * 1 ^ 2 * (∫ b, b ^ 2 ∂ν_B)) / (2 * (1 - ε * M * 1))) :
    let P_F := ctmcPathMeasure Q π
    let F : ℝ → (ℚ → S) → ℝ := fun t ω ↦ f (ctmcProcess t ω)
    (∃ s' : ℝ, 0 < s' ∧
      Integrable (fun ω ↦ Real.exp (s' * retainedWorkload F M c₁ 0 ω))
        (coxMeasure P_F ν_B (ε * M))) ∧
    (∃ s' : ℝ, 0 < s' ∧
      Integrable (fun ω ↦ Real.exp (s' * retainedWorkload F M c₂ 0 ω))
        (coxMeasure P_F ν_B (ε * M))) ∧
    ε ^ 2 * gap_low <
      meanWorkload P_F ν_B F M ε c₂ - meanWorkload P_F ν_B F M ε c₁ ∧
    (ε * gap_low) / a <
      palmWaitingMean P_F ν_B F M ε c₂ - palmWaitingMean P_F ν_B F M ε c₁ := by
  classical
  intro P_F F
  have _ : IsProbabilityMeasure P_F := isProbabilityMeasure_ctmcPathMeasure hQ hπ_prob hπ_stat
  have hB_nn : ∀ᵐ b ∂ν_B, 0 ≤ b := hB_supp.mono fun _ hb ↦ hb.1
  have hF_stat : IsStationaryProcess P_F F := isStationaryProcess_ctmcProcess hQ hπ_prob hπ_stat f
  have hF_nn : ∀ t ω, 0 ≤ F t ω := fun t ω ↦ hf_nonneg (ctmcProcess t ω)
  have hF_le : ∀ t ω, F t ω ≤ M := fun t ω ↦ hf_le (ctmcProcess t ω)
  have hpert := (perturbing_unit_service hB_nn hb₂_int hb₁).2.2 P_F hF_stat.measurable
    hF_nn hF_le hC_rng hc₁ hc₂
  have hΔ_ge :
      (secondOrderCoeff P_F (Measure.dirac 1) F c₂ -
        secondOrderCoeff P_F (Measure.dirac 1) F c₁) - L_C * (Var[id; ν_B] / 2) ≤
      secondOrderCoeff P_F ν_B F c₂ - secondOrderCoeff P_F ν_B F c₁ := by
    rw [abs_le] at hpert
    linarith [hpert.1]
  have hexp1 := integrable_exp_retainedWorkload P_F ν_B hB_pos hB_supp hε_pos.le hM
    hstab hF_stat.measurable hF_le c₁
  have hexp2 := integrable_exp_retainedWorkload P_F ν_B hB_pos hB_supp hε_pos.le hM
    hstab hF_stat.measurable hF_le c₂
  have hst := (signTest P_F ν_B hB_nn hb₂_int (by linarith) hε_pos.le hM hstab
    hF_stat hF_nn hF_le c₁ c₂).1
  rw [hb₁] at hst
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε_pos
  have hw_gap :
      ε ^ 2 * gap_low < meanWorkload P_F ν_B F M ε c₂ - meanWorkload P_F ν_B F M ε c₁ := by
    have hbr : gap_low <
        (secondOrderCoeff P_F ν_B F c₂ - secondOrderCoeff P_F ν_B F c₁) -
          (ε * M ^ 3 * 1 ^ 2 * (∫ b, b ^ 2 ∂ν_B)) / (2 * (1 - ε * M * 1)) := by
      linarith
    exact (mul_lt_mul_of_pos_left hbr hε2).trans_le hst
  have hpalm := (palm_waiting_balance P_F ν_B hB_nn hb₂_int (by linarith) hε_pos hM
    hstab hF_stat hF_nn hF_le (by rw [hmean 0]; exact ha_pos) c₁ c₁ c₂).2
  rw [hmean 0, hb₁] at hpalm
  have hpalm_gap :
      (ε * gap_low) / a <
        palmWaitingMean P_F ν_B F M ε c₂ - palmWaitingMean P_F ν_B F M ε c₁ := by
    rw [hpalm, div_lt_div_iff₀ ha_pos (by positivity)]
    have hmul_eq : ε * gap_low * (ε * a * 1) = (ε ^ 2 * gap_low) * a := by ring
    rw [hmul_eq]
    exact mul_lt_mul_of_pos_right hw_gap ha_pos
  exact ⟨hexp1, hexp2, hw_gap, hpalm_gap⟩

private lemma counterexample_64_aux (m : ℕ) [NeZero m] (hm : m = 64) :
    let Q := cyclicGenerator m (1 / 2048)
    let π := uniformZMod m
    let f := cyclicObservable m
    let P_F := ctmcPathMeasure Q π
    let F : ℝ → (ℚ → ZMod m) → ℝ := fun t ω ↦ f (ctmcProcess t ω)
    let ν_B : Measure ℝ := ProbabilityTheory.cond volume (Set.Icc (99 / 100 : ℝ) (101 / 100))
    Q.IsMarkovGenerator ∧
    (∀ i j : ZMod m, i ≠ j → 0 < Q i j) ∧
    Q.offDiagPart.IsIrreducible ∧
    IsProbDist π ∧
    π ᵥ* Q = 0 ∧
    Function.Injective f ∧
    (∀ j : ZMod m, f j ∈ Set.Ioo 1 3) ∧
    (∀ t : ℝ, (∫ ω, F t ω ∂P_F) = 2) ∧
    IsProbabilityMeasure ν_B ∧
    ∀ [IsProbabilityMeasure ν_B] {ε : ℝ}, 0 < ε → ε ≤ 1 / 10000 →
      ε * 3 * (∫ b, b ∂ν_B) < 1 ∧
      (∃ s' : ℝ, 0 < s' ∧
        Integrable (fun ω ↦ Real.exp (s' * retainedWorkload F 3 (2 * Real.pi) 0 ω))
          (coxMeasure P_F ν_B (ε * 3))) ∧
      (∃ s' : ℝ, 0 < s' ∧
        Integrable (fun ω ↦ Real.exp (s' * retainedWorkload F 3 (3 * Real.pi) 0 ω))
          (coxMeasure P_F ν_B (ε * 3))) ∧
      ε ^ 2 / 600 < meanWorkload P_F ν_B F 3 ε (3 * Real.pi) -
        meanWorkload P_F ν_B F 3 ε (2 * Real.pi) ∧
      ε / 1200 < palmWaitingMean P_F ν_B F 3 ε (3 * Real.pi) -
        palmWaitingMean P_F ν_B F 3 ε (2 * Real.pi) := by
  intro Q π f P_F F ν_B
  have hm3 : 3 ≤ m := by omega
  have hQ : Q.IsMarkovGenerator := isMarkovGenerator_cyclicGenerator hm3 (by norm_num)
  have hQ_pos : ∀ i j : ZMod m, i ≠ j → 0 < Q i j :=
    fun _ _ hij ↦ pos_offDiag_cyclicGenerator hm3 (by norm_num) hij
  have hIrr : Q.offDiagPart.IsIrreducible :=
    isIrreducible_offDiagPart_cyclicGenerator hm3 (by norm_num)
  have hπ_prob : IsProbDist π := isProbDist_uniformZMod (m := m) (by omega)
  have hπ_stat : π ᵥ* Q = 0 := vecMul_cyclicGenerator_uniform hm3 (1 / 2048)
  have hf_inj : Function.Injective f := injective_cyclicObservable hm3
  have hf_rng : ∀ j : ZMod m, f j ∈ Set.Ioo 1 3 := cyclicObservable_mem_Ioo hm3
  have hmean : ∀ t : ℝ, (∫ ω, F t ω ∂P_F) = 2 :=
    fun t ↦ integral_cyclicObservable hm3 (by norm_num) t
  have hν_prob : IsProbabilityMeasure ν_B := isProbabilityMeasure_cond_Icc_uniformService
  have hB_supp : ∀ᵐ b ∂ν_B, b ∈ Set.Icc (0 : ℝ) (101 / 100) := by
    have hae : ∀ᵐ b ∂ProbabilityTheory.cond volume (Set.Icc (99 / 100 : ℝ) (101 / 100)),
        b ∈ Set.Icc (99 / 100 : ℝ) (101 / 100) :=
      ae_cond_mem measurableSet_Icc
    filter_upwards [hae] with b hb
    exact ⟨by linarith [hb.1], hb.2⟩
  have hb₁ : (∫ b, b ∂ν_B) = 1 := integral_id_cond_Icc_uniformService
  have hb₂ : (∫ b, b ^ 2 ∂ν_B) = 30001 / 30000 := integral_sq_cond_Icc_uniformService
  have hb₂_int : Integrable (fun b : ℝ ↦ b ^ 2) ν_B := by
    refine Integrable.of_bound (measurable_id.pow_const 2).aestronglyMeasurable
      ((101 / 100 : ℝ) ^ 2) ?_
    filter_upwards [hB_supp] with b hb
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ hb.1 hb.2 2
  have hvar : Var[id; ν_B] = 1 / 30000 := variance_id_cond_Icc_uniformService
  have hC_rng : ∀ t : ℝ, (∫ ω₁, F 0 ω₁ * F t ω₁ ∂P_F) ∈ Set.Icc (7 / 2 : ℝ) (7 / 2 + 1) := by
    intro t
    rw [integral_mul_cyclicObservable hm3 (by norm_num) t, Set.mem_Icc]
    have hexp_pos : 0 < Real.exp (-(cyclicDamping m (1 / 2048)) * |t|) := Real.exp_pos _
    have hexp_le : Real.exp (-(cyclicDamping m (1 / 2048)) * |t|) ≤ 1 := by
      refine Real.exp_le_one_iff.mpr ?_
      have hd_pos : 0 < cyclicDamping m (1 / 2048) := by
        subst hm
        exact lt_trans (by norm_num) three_div_64_lt_cyclicDamping_64
      nlinarith [abs_nonneg t]
    refine ⟨?_, ?_⟩
    · nlinarith [Real.neg_one_le_cos t]
    · nlinarith [Real.cos_le_one t]
  have hunit2 := secondOrderCoeff_cyclic_unit hm3 (η := 1 / 2048) (by norm_num)
    (c := 2 * Real.pi) (by positivity)
  have hunit3 := secondOrderCoeff_cyclic_unit hm3 (η := 1 / 2048) (by norm_num)
    (c := 3 * Real.pi) (by positivity)
  refine ⟨hQ, hQ_pos, hIrr, hπ_prob, hπ_stat, hf_inj, hf_rng, hmean, hν_prob, ?_⟩
  intro _ ε hε_pos hε_le
  have hstab : ε * 3 * (∫ b, b ∂ν_B) < 1 := by rw [hb₁]; linarith
  have hmargin : (1 / 600 : ℝ) <
      (secondOrderCoeff P_F (Measure.dirac 1) F (3 * Real.pi) -
        secondOrderCoeff P_F (Measure.dirac 1) F (2 * Real.pi)) -
      1 * (Var[id; ν_B] / 2) -
      (ε * 3 ^ 3 * 1 ^ 2 * (∫ b, b ^ 2 ∂ν_B)) / (2 * (1 - ε * 3 * 1)) := by
    rw [hunit2, hunit3, hvar, hb₂]
    have hm64_cert := margin_64_gt hε_le
    rw [endpointGap_apply] at hm64_cert
    have heq1 : (ε * 3 ^ 3 * 1 ^ 2 * (30001 / 30000)) / (2 * (1 - ε * 3 * 1)) =
        27 * ε * (30001 / 30000) / (2 * (1 - 3 * ε)) := by ring
    subst hm
    linarith
  obtain ⟨hexp2, hexp3, hw_gap, hpalm_gap⟩ := counterexample_endpoint_bound Q π f
    hQ hπ_prob hπ_stat (M := 3) (a := 2) (C₀ := 7 / 2) (L_C := 1) (gap_low := 1 / 600)
    (by norm_num) (by norm_num) hmean (fun j ↦ by linarith [(hf_rng j).1])
    (fun j ↦ (hf_rng j).2.le) hC_rng (B_max := 101 / 100) (by norm_num) hB_supp hb₁ hb₂_int
    hε_pos hstab (c₁ := 2 * Real.pi) (c₂ := 3 * Real.pi) (by positivity) (by positivity) hmargin
  have hw_eq : ε ^ 2 * (1 / 600) = ε ^ 2 / 600 := by ring
  have hp_eq : (ε * (1 / 600)) / 2 = ε / 1200 := by ring
  rw [hw_eq] at hw_gap
  rw [hp_eq] at hpalm_gap
  exact ⟨hstab, hexp2, hexp3, hw_gap, hpalm_gap⟩

private lemma counterexample_positive_aux {S : Type} [Fintype S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (Q : Matrix S S ℝ) (π : S → ℝ) (f : S → ℝ)
    (hQ : Q.IsMarkovGenerator) (hπ_prob : IsProbDist π) (hπ_stat : π ᵥ* Q = 0)
    (hf_rng : ∀ p : S, f p ∈ Set.Ioo 1 5)
    (hmean : ∀ t : ℝ, (∫ ω, f (ctmcProcess t ω) ∂(ctmcPathMeasure Q π)) = 3)
    (hC_rng : ∀ t : ℝ,
      (∫ ω₁, f (ctmcProcess 0 ω₁) * f (ctmcProcess t ω₁) ∂(ctmcPathMeasure Q π)) ∈
        Set.Icc (9 : ℝ) (9 + 3 / 2))
    (hunit2 :
      secondOrderCoeff (ctmcPathMeasure Q π) (Measure.dirac 1)
          (fun t ω ↦ f (ctmcProcess t ω)) (2 * Real.pi) =
        9 / 2 +
          (∫ u in (0 : ℝ)..1, (1 - u) * Real.exp (-(11 / 100000 : ℝ) * (2 * Real.pi) * u)) +
          (1 / 2) * oscillatoryKernel (cyclicDamping 64 (1 / 2048) + 1 / 100000) (2 * Real.pi))
    (hunit3 :
      secondOrderCoeff (ctmcPathMeasure Q π) (Measure.dirac 1)
          (fun t ω ↦ f (ctmcProcess t ω)) (3 * Real.pi) =
        9 / 2 +
          (∫ u in (0 : ℝ)..1, (1 - u) * Real.exp (-(11 / 100000 : ℝ) * (3 * Real.pi) * u)) +
          (1 / 2) * oscillatoryKernel (cyclicDamping 64 (1 / 2048) + 1 / 100000) (3 * Real.pi)) :
    let P_F := ctmcPathMeasure Q π
    let F : ℝ → (ℚ → S) → ℝ := fun t ω ↦ f (ctmcProcess t ω)
    let ν_B : Measure ℝ := ProbabilityTheory.cond volume (Set.Icc (99 / 100 : ℝ) (101 / 100))
    IsProbabilityMeasure ν_B ∧
    ∀ [IsProbabilityMeasure ν_B] {ε : ℝ}, 0 < ε → ε ≤ 1 / 100000 →
      ε * 5 * (∫ b, b ∂ν_B) < 1 ∧
      (∃ s' : ℝ, 0 < s' ∧
        Integrable (fun ω ↦ Real.exp (s' * retainedWorkload F 5 (2 * Real.pi) 0 ω))
          (coxMeasure P_F ν_B (ε * 5))) ∧
      (∃ s' : ℝ, 0 < s' ∧
        Integrable (fun ω ↦ Real.exp (s' * retainedWorkload F 5 (3 * Real.pi) 0 ω))
          (coxMeasure P_F ν_B (ε * 5))) ∧
      ε ^ 2 / 500 < meanWorkload P_F ν_B F 5 ε (3 * Real.pi) -
        meanWorkload P_F ν_B F 5 ε (2 * Real.pi) ∧
      ε / 1500 < palmWaitingMean P_F ν_B F 5 ε (3 * Real.pi) -
        palmWaitingMean P_F ν_B F 5 ε (2 * Real.pi) := by
  intro P_F F ν_B
  have hν_prob : IsProbabilityMeasure ν_B := isProbabilityMeasure_cond_Icc_uniformService
  have hB_supp : ∀ᵐ b ∂ν_B, b ∈ Set.Icc (0 : ℝ) (101 / 100) := by
    have hae : ∀ᵐ b ∂ProbabilityTheory.cond volume (Set.Icc (99 / 100 : ℝ) (101 / 100)),
        b ∈ Set.Icc (99 / 100 : ℝ) (101 / 100) :=
      ae_cond_mem measurableSet_Icc
    filter_upwards [hae] with b hb
    exact ⟨by linarith [hb.1], hb.2⟩
  have hb₁ : (∫ b, b ∂ν_B) = 1 := integral_id_cond_Icc_uniformService
  have hb₂ : (∫ b, b ^ 2 ∂ν_B) = 30001 / 30000 := integral_sq_cond_Icc_uniformService
  have hb₂_int : Integrable (fun b : ℝ ↦ b ^ 2) ν_B := by
    refine Integrable.of_bound (measurable_id.pow_const 2).aestronglyMeasurable
      ((101 / 100 : ℝ) ^ 2) ?_
    filter_upwards [hB_supp] with b hb
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ hb.1 hb.2 2
  have hvar : Var[id; ν_B] = 1 / 30000 := variance_id_cond_Icc_uniformService
  refine ⟨hν_prob, ?_⟩
  intro _ ε hε_pos hε_le
  have hstab : ε * 5 * (∫ b, b ∂ν_B) < 1 := by rw [hb₁]; linarith
  have hmargin : (1 / 500 : ℝ) <
      (secondOrderCoeff P_F (Measure.dirac 1) F (3 * Real.pi) -
        secondOrderCoeff P_F (Measure.dirac 1) F (2 * Real.pi)) -
      (3 / 2) * (Var[id; ν_B] / 2) -
      (ε * 5 ^ 3 * 1 ^ 2 * (∫ b, b ^ 2 ∂ν_B)) / (2 * (1 - ε * 5 * 1)) := by
    rw [hunit2, hunit3, hvar, hb₂]
    have hm128_cert := margin_128_gt hε_le
    rw [endpointGap_apply] at hm128_cert
    have heq1 : (ε * 5 ^ 3 * 1 ^ 2 * (30001 / 30000)) / (2 * (1 - ε * 5 * 1)) =
        125 * ε * (30001 / 30000) / (2 * (1 - 5 * ε)) := by ring
    linarith
  obtain ⟨hexp2, hexp3, hw_gap, hpalm_gap⟩ := counterexample_endpoint_bound Q π f
    hQ hπ_prob hπ_stat (M := 5) (a := 3) (C₀ := 9) (L_C := 3 / 2) (gap_low := 1 / 500)
    (by norm_num) (by norm_num) hmean (fun p ↦ by linarith [(hf_rng p).1])
    (fun p ↦ (hf_rng p).2.le) hC_rng (B_max := 101 / 100) (by norm_num) hB_supp hb₁ hb₂_int
    hε_pos hstab (c₁ := 2 * Real.pi) (c₂ := 3 * Real.pi) (by positivity) (by positivity) hmargin
  have hw_eq : ε ^ 2 * (1 / 500) = ε ^ 2 / 500 := by ring
  have hp_eq : (ε * (1 / 500)) / 3 = ε / 1500 := by ring
  rw [hw_eq] at hw_gap
  rw [hp_eq] at hpalm_gap
  exact ⟨hstab, hexp2, hexp3, hw_gap, hpalm_gap⟩

end CounterexampleHelpers

section MainCounterexamples

/-- **Theorem 1.1** (`\label{thm:64}`, `\eqref{eq:64main}`, and Section 8 Palm comparison):
With `m = 64`, `η = 1 / 2048`, and independent service times `B ~ Unif[99/100, 101/100]`, the
stationary Markov arrival-rate process `F(t) = g₆₄(X_t)` takes 64 distinct values in `(1, 3)`
with mean `2`, has strictly positive off-diagonal transition rates, finite exponential workload
moments, and satisfies
`w_ε(3π) - w_ε(2π) > ε² / 600 > 0` and `d_ε(3π) - d_ε(2π) > ε / 1200 > 0`
for every `0 < ε ≤ 10⁻⁴`. -/
theorem counterexample_64_states :
    let Q := cyclicGenerator 64 (1 / 2048)
    let π := uniformZMod 64
    let f := cyclicObservable 64
    let P_F := ctmcPathMeasure Q π
    let F : ℝ → (ℚ → ZMod 64) → ℝ := fun t ω ↦ f (ctmcProcess t ω)
    let ν_B : Measure ℝ := ProbabilityTheory.cond volume (Set.Icc (99 / 100 : ℝ) (101 / 100))
    Q.IsMarkovGenerator ∧
    (∀ i j : ZMod 64, i ≠ j → 0 < Q i j) ∧
    Q.offDiagPart.IsIrreducible ∧
    IsProbDist π ∧
    π ᵥ* Q = 0 ∧
    Function.Injective f ∧
    (∀ j : ZMod 64, f j ∈ Set.Ioo 1 3) ∧
    (∀ t : ℝ, (∫ ω, F t ω ∂P_F) = 2) ∧
    IsProbabilityMeasure ν_B ∧
    ∀ [IsProbabilityMeasure ν_B] {ε : ℝ}, 0 < ε → ε ≤ 1 / 10000 →
      ε * 3 * (∫ b, b ∂ν_B) < 1 ∧
      (∃ s' : ℝ, 0 < s' ∧
        Integrable (fun ω ↦ Real.exp (s' * retainedWorkload F 3 (2 * Real.pi) 0 ω))
          (coxMeasure P_F ν_B (ε * 3))) ∧
      (∃ s' : ℝ, 0 < s' ∧
        Integrable (fun ω ↦ Real.exp (s' * retainedWorkload F 3 (3 * Real.pi) 0 ω))
          (coxMeasure P_F ν_B (ε * 3))) ∧
      ε ^ 2 / 600 < meanWorkload P_F ν_B F 3 ε (3 * Real.pi) -
        meanWorkload P_F ν_B F 3 ε (2 * Real.pi) ∧
      ε / 1200 < palmWaitingMean P_F ν_B F 3 ε (3 * Real.pi) -
        palmWaitingMean P_F ν_B F 3 ε (2 * Real.pi) :=
  counterexample_64_aux 64 rfl

/-- **Theorem 1.2** (`\label{thm:positive}`, `\eqref{eq:poscovintro}`, `\eqref{eq:positivegap}`,
and Section 8 Palm comparison):
The stationary 128-state Markov intensity `F_+(t) = positiveCovObservable (Y_t)` on
`ZMod 64 × ZMod 2` takes 128 distinct values in `(1, 5)` with mean `3`, has strictly positive
off-diagonal transition rates, strictly positive autocovariance `Cov(F_+(0), F_+(t)) > 0` at
every lag `t ∈ ℝ`, finite exponential workload moments, and satisfies
`w⁺_ε(3π) - w⁺_ε(2π) > ε² / 500 > 0` and `d⁺_ε(3π) - d⁺_ε(2π) > ε / 1500 > 0`
for every `0 < ε ≤ 10⁻⁵` with `B ~ Unif[99/100, 101/100]`. -/
theorem counterexample_positive_autocovariance :
    let Q := positiveCovGenerator
    let π := uniformProd128
    let f := positiveCovObservable
    let P_F := ctmcPathMeasure Q π
    let F : ℝ → (ℚ → ZMod 64 × ZMod 2) → ℝ := fun t ω ↦ f (ctmcProcess t ω)
    let ν_B : Measure ℝ := ProbabilityTheory.cond volume (Set.Icc (99 / 100 : ℝ) (101 / 100))
    Q.IsMarkovGenerator ∧
    (∀ p q : ZMod 64 × ZMod 2, p ≠ q → 0 < Q p q) ∧
    Q.offDiagPart.IsIrreducible ∧
    IsProbDist π ∧
    π ᵥ* Q = 0 ∧
    Function.Injective f ∧
    (∀ p : ZMod 64 × ZMod 2, f p ∈ Set.Ioo 1 5) ∧
    (∀ t : ℝ, (∫ ω, F t ω ∂P_F) = 3) ∧
    (∀ t : ℝ, 0 < cov[fun ω ↦ F 0 ω, fun ω ↦ F t ω; P_F]) ∧
    IsProbabilityMeasure ν_B ∧
    ∀ [IsProbabilityMeasure ν_B] {ε : ℝ}, 0 < ε → ε ≤ 1 / 100000 →
      ε * 5 * (∫ b, b ∂ν_B) < 1 ∧
      (∃ s' : ℝ, 0 < s' ∧
        Integrable (fun ω ↦ Real.exp (s' * retainedWorkload F 5 (2 * Real.pi) 0 ω))
          (coxMeasure P_F ν_B (ε * 5))) ∧
      (∃ s' : ℝ, 0 < s' ∧
        Integrable (fun ω ↦ Real.exp (s' * retainedWorkload F 5 (3 * Real.pi) 0 ω))
          (coxMeasure P_F ν_B (ε * 5))) ∧
      ε ^ 2 / 500 < meanWorkload P_F ν_B F 5 ε (3 * Real.pi) -
        meanWorkload P_F ν_B F 5 ε (2 * Real.pi) ∧
      ε / 1500 < palmWaitingMean P_F ν_B F 5 ε (3 * Real.pi) -
        palmWaitingMean P_F ν_B F 5 ε (2 * Real.pi) := by
  intro Q π f P_F F ν_B
  have hQ : Q.IsMarkovGenerator := isMarkovGenerator_positiveCovGenerator
  have hQ_pos : ∀ p q : ZMod 64 × ZMod 2, p ≠ q → 0 < Q p q :=
    fun _ _ hpq ↦ pos_offDiag_positiveCovGenerator hpq
  have hIrr : Q.offDiagPart.IsIrreducible := isIrreducible_offDiagPart_positiveCovGenerator
  have hπ_prob : IsProbDist π := isProbDist_uniformProd128
  have hπ_stat : π ᵥ* Q = 0 := vecMul_positiveCovGenerator_uniform
  have : IsProbabilityMeasure P_F := isProbabilityMeasure_ctmcPathMeasure hQ hπ_prob hπ_stat
  have hf_inj : Function.Injective f := injective_positiveCovObservable
  have hf_rng : ∀ p : ZMod 64 × ZMod 2, f p ∈ Set.Ioo 1 5 := positiveCovObservable_mem_Ioo
  have hmean : ∀ t : ℝ, (∫ ω, F t ω ∂P_F) = 3 := integral_positiveCovObservable
  have hcov_pos : ∀ t : ℝ, 0 < cov[fun ω ↦ F 0 ω, fun ω ↦ F t ω; P_F] :=
    positiveCovObservable_cov_pos
  have hF_stat : IsStationaryProcess P_F F := isStationaryProcess_ctmcProcess hQ hπ_prob hπ_stat f
  have hmem (s : ℝ) : MemLp (fun ω ↦ F s ω) 2 P_F :=
    MemLp.of_bound ((hF_stat.measurable_eval s).aestronglyMeasurable) 5
      (Eventually.of_forall fun ω ↦ by
        have hb := hf_rng (ctmcProcess s ω)
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith [hb.1, hb.2])
  have hC_rng : ∀ t : ℝ, (∫ ω₁, F 0 ω₁ * F t ω₁ ∂P_F) ∈ Set.Icc (9 : ℝ) (9 + 3 / 2) := by
    intro t
    have hcov := positiveCovObservable_cov_bounds t
    rw [ProbabilityTheory.covariance_eq_sub (hmem 0) (hmem t), hmean 0, hmean t,
      Set.mem_Icc] at hcov
    dsimp only [Pi.mul_apply] at hcov
    have hp : (0 : ℝ) < (1 / 2 : ℝ) * Real.exp (-(1 / 10000 + 1 / 100000 : ℝ) * |t|) := by
      positivity
    rw [Set.mem_Icc]
    refine ⟨by linarith [hcov.1], by linarith [hcov.2]⟩
  have hunit2 := secondOrderCoeff_positiveCov_unit (c := 2 * Real.pi) (by positivity)
  have hunit3 := secondOrderCoeff_positiveCov_unit (c := 3 * Real.pi) (by positivity)
  exact ⟨hQ, hQ_pos, hIrr, hπ_prob, hπ_stat, hf_inj, hf_rng, hmean, hcov_pos,
    counterexample_positive_aux positiveCovGenerator uniformProd128 positiveCovObservable
      hQ hπ_prob hπ_stat hf_rng hmean hC_rng hunit2 hunit3⟩

/-- **Theorem 5.1** (`\label{thm:many}`, `\eqref{eq:manygaps}`, and Section 8 Palm comparison):
For every integer `N ≥ 1`, put `L = N + 1`, `m = 1024 L³`, `η = 1 / m`, `h = 1 / (100 L)`, and
`B ~ Unif[1 - h, 1 + h]`. Then the stationary cyclic Markov arrival-rate process
`F(t) = g_m(X_t)` has strictly positive off-diagonal transition rates, finite exponential
workload moments at every speed `c > 0`, and for every `0 < ε ≤ 1 / (10000 L²)` and every
`j ∈ {1, ..., N}`,
`w_ε((2j + 1)π) - w_ε(2jπ) > ε² / (100 L²)`,
`w_ε((2j + 1)π) - w_ε((2j + 2)π) > ε² / (100 L²)`,
`d_ε((2j + 1)π) - d_ε(2jπ) > ε / (200 L²)`, and
`d_ε((2j + 1)π) - d_ε((2j + 2)π) > ε / (200 L²)`. -/
theorem counterexample_many_peaks {N : ℕ} (hN : 1 ≤ N) :
    let L : ℕ := N + 1
    let m : ℕ := 1024 * L ^ 3
    let η : ℝ := 1 / (m : ℝ)
    let h : ℝ := 1 / (100 * (L : ℝ))
    let Q := cyclicGenerator m η
    let π := uniformZMod m
    let f := cyclicObservable m
    let P_F := ctmcPathMeasure Q π
    let F : ℝ → (ℚ → ZMod m) → ℝ := fun t ω ↦ f (ctmcProcess t ω)
    let ν_B : Measure ℝ := ProbabilityTheory.cond volume (Set.Icc (1 - h) (1 + h))
    Q.IsMarkovGenerator ∧
    (∀ i j : ZMod m, i ≠ j → 0 < Q i j) ∧
    Q.offDiagPart.IsIrreducible ∧
    IsProbDist π ∧
    π ᵥ* Q = 0 ∧
    Function.Injective f ∧
    (∀ j : ZMod m, f j ∈ Set.Ioo 1 3) ∧
    (∀ t : ℝ, (∫ ω, F t ω ∂P_F) = 2) ∧
    IsProbabilityMeasure ν_B ∧
    ∀ [IsProbabilityMeasure ν_B] {ε : ℝ}, 0 < ε → ε ≤ 1 / (10000 * (L : ℝ) ^ 2) →
      ε * 3 * (∫ b, b ∂ν_B) < 1 ∧
      (∀ {c : ℝ}, 0 < c →
        ∃ s' : ℝ, 0 < s' ∧
          Integrable (fun ω ↦ Real.exp (s' * retainedWorkload F 3 c 0 ω))
            (coxMeasure P_F ν_B (ε * 3))) ∧
      ∀ {j : ℕ}, 1 ≤ j → j ≤ N →
        ε ^ 2 / (100 * (L : ℝ) ^ 2) <
          meanWorkload P_F ν_B F 3 ε ((2 * (j : ℝ) + 1) * Real.pi) -
            meanWorkload P_F ν_B F 3 ε ((2 * (j : ℝ)) * Real.pi) ∧
        ε ^ 2 / (100 * (L : ℝ) ^ 2) <
          meanWorkload P_F ν_B F 3 ε ((2 * (j : ℝ) + 1) * Real.pi) -
            meanWorkload P_F ν_B F 3 ε ((2 * (j : ℝ) + 2) * Real.pi) ∧
        ε / (200 * (L : ℝ) ^ 2) <
          palmWaitingMean P_F ν_B F 3 ε ((2 * (j : ℝ) + 1) * Real.pi) -
            palmWaitingMean P_F ν_B F 3 ε ((2 * (j : ℝ)) * Real.pi) ∧
        ε / (200 * (L : ℝ) ^ 2) <
          palmWaitingMean P_F ν_B F 3 ε ((2 * (j : ℝ) + 1) * Real.pi) -
            palmWaitingMean P_F ν_B F 3 ε ((2 * (j : ℝ) + 2) * Real.pi) := by
  intro L m η h Q π f P_F F ν_B
  have hL_ge : 2 ≤ L := by dsimp [L]; omega
  have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
  have hm_ge : 3 ≤ m := by
    have h1 : 1 ≤ L ^ 3 := Nat.one_le_pow 3 L (by omega)
    dsimp [m]; omega
  have : NeZero m := ⟨by omega⟩
  have hη_pos : 0 < η := by dsimp [η, m]; positivity
  have hh_pos : 0 < h := by dsimp [h]; positivity
  have hh_le1 : h ≤ 1 := by
    dsimp [h]
    rw [div_le_one (by positivity)]
    have hL2 : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge
    nlinarith
  have hQ : Q.IsMarkovGenerator := isMarkovGenerator_cyclicGenerator hm_ge hη_pos.le
  have hQ_pos : ∀ i j : ZMod m, i ≠ j → 0 < Q i j :=
    fun _ _ hij ↦ pos_offDiag_cyclicGenerator hm_ge hη_pos hij
  have hIrr : Q.offDiagPart.IsIrreducible :=
    isIrreducible_offDiagPart_cyclicGenerator hm_ge hη_pos
  have hπ_prob : IsProbDist π := isProbDist_uniformZMod (m := m) (by omega)
  have hπ_stat : π ᵥ* Q = 0 := vecMul_cyclicGenerator_uniform hm_ge η
  have : IsProbabilityMeasure P_F := isProbabilityMeasure_ctmcPathMeasure hQ hπ_prob hπ_stat
  have hf_inj : Function.Injective f := injective_cyclicObservable hm_ge
  have hf_rng : ∀ j : ZMod m, f j ∈ Set.Ioo 1 3 := cyclicObservable_mem_Ioo hm_ge
  have hmean : ∀ t : ℝ, (∫ ω, F t ω ∂P_F) = 2 :=
    fun t ↦ integral_cyclicObservable hm_ge hη_pos.le t
  have hν_prob : IsProbabilityMeasure ν_B := isProbabilityMeasure_cond_Icc hh_pos
  have hB_supp : ∀ᵐ b ∂ν_B, b ∈ Set.Icc (0 : ℝ) (1 + h) := by
    filter_upwards [ae_mem_cond_Icc h] with b hb
    exact ⟨by linarith [hb.1, hh_le1], hb.2⟩
  have hb₁ : (∫ b, b ∂ν_B) = 1 := integral_id_cond_Icc hh_pos
  have hb₂_eq : (∫ b, b ^ 2 ∂ν_B) = 1 + 1 / (30000 * (L : ℝ) ^ 2) := by
    rw [integral_sq_cond_Icc hh_pos]
    dsimp [h]
    have hL_ne : (L : ℝ) ≠ 0 := hL_pos.ne'
    field_simp [hL_ne]
    ring
  have hb₂_int : Integrable (fun b : ℝ ↦ b ^ 2) ν_B := by
    refine Integrable.of_bound (measurable_id.pow_const 2).aestronglyMeasurable ((1 + h) ^ 2) ?_
    filter_upwards [hB_supp] with b hb
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ hb.1 hb.2 2
  have hvar_eq : Var[id; ν_B] = 1 / (30000 * (L : ℝ) ^ 2) := by
    rw [variance_id_cond_Icc hh_pos]
    dsimp [h]
    have hL_ne : (L : ℝ) ≠ 0 := hL_pos.ne'
    field_simp [hL_ne]
    ring
  have hF_stat : IsStationaryProcess P_F F := isStationaryProcess_ctmcProcess hQ hπ_prob hπ_stat f
  have hF_le : ∀ t ω, F t ω ≤ 3 := fun t ω ↦ (hf_rng (ctmcProcess t ω)).2.le
  have hC_rng : ∀ t : ℝ, (∫ ω₁, F 0 ω₁ * F t ω₁ ∂P_F) ∈ Set.Icc (7 / 2 : ℝ) (7 / 2 + 1) := by
    intro t
    rw [integral_mul_cyclicObservable hm_ge hη_pos.le t, Set.mem_Icc]
    have hexp_pos : 0 < Real.exp (-(cyclicDamping m η) * |t|) := Real.exp_pos _
    have hexp_le : Real.exp (-(cyclicDamping m η) * |t|) ≤ 1 := by
      refine Real.exp_le_one_iff.mpr ?_
      have hd_pos : 0 < cyclicDamping m η := by
        rw [cyclicDamping_apply]
        have hx0 : 0 ≤ Real.pi / (m : ℝ) := by positivity
        have hx1 : Real.pi / (m : ℝ) ≤ Real.pi / 2 := by
          refine div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) ?_
          exact_mod_cast (by omega : 2 ≤ m)
        have htan := Real.tan_nonneg_of_nonneg_of_le_pi_div_two hx0 hx1
        linarith
      nlinarith [abs_nonneg t]
    refine ⟨?_, ?_⟩
    · nlinarith [Real.neg_one_le_cos t]
    · nlinarith [Real.cos_le_one t]
  refine ⟨hQ, hQ_pos, hIrr, hπ_prob, hπ_stat, hf_inj, hf_rng, hmean, hν_prob, ?_⟩
  intro _ ε hε_pos hε_le
  have hL_ge2 : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge
  have hL2_ge : (1 : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith
  have hε_top : ε ≤ 1 / 10000 := by
    calc ε ≤ 1 / (10000 * (L : ℝ) ^ 2) := hε_le
      _ ≤ 1 / (10000 * 1) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
      _ = 1 / 10000 := by norm_num
  have hstab : ε * 3 * (∫ b, b ∂ν_B) < 1 := by rw [hb₁]; linarith
  refine ⟨hstab, fun {c} _ ↦
    integrable_exp_retainedWorkload P_F ν_B (by positivity) hB_supp hε_pos.le (by norm_num)
      hstab hF_stat.measurable hF_le c, ?_⟩
  intro j hj1 hjN
  let c_odd : ℝ := (2 * (j : ℝ) + 1) * Real.pi
  let c_prev : ℝ := (2 * (j : ℝ)) * Real.pi
  let c_next : ℝ := (2 * (j : ℝ) + 2) * Real.pi
  have hc_odd_pos : 0 < c_odd := by dsimp [c_odd]; positivity
  have hc_prev_pos : 0 < c_prev := by
    have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj1
    dsimp [c_prev]; positivity
  have hc_next_pos : 0 < c_next := by dsimp [c_next]; positivity
  have hunit_odd := secondOrderCoeff_cyclic_unit hm_ge hη_pos.le hc_odd_pos
  have hunit_prev := secondOrderCoeff_cyclic_unit hm_ge hη_pos.le hc_prev_pos
  have hunit_next := secondOrderCoeff_cyclic_unit hm_ge hη_pos.le hc_next_pos
  have hmargin_prev : 1 / (100 * (L : ℝ) ^ 2) <
      (secondOrderCoeff P_F (Measure.dirac 1) F c_odd -
        secondOrderCoeff P_F (Measure.dirac 1) F c_prev) -
      1 * (Var[id; ν_B] / 2) -
      (ε * 3 ^ 3 * 1 ^ 2 * (∫ b, b ^ 2 ∂ν_B)) / (2 * (1 - ε * 3 * 1)) := by
    rw [hunit_odd, hunit_prev, hvar_eq, hb₂_eq]
    have hm_prev := manyPeaks_prev_margin_gt hj1 hjN (hε := by simpa [L] using hε_le)
    have hrem_eq :
        (ε * 3 ^ 3 * 1 ^ 2 * (1 + 1 / (30000 * (L : ℝ) ^ 2))) / (2 * (1 - ε * 3 * 1)) =
          27 * ε * (1 + 1 / (30000 * (L : ℝ) ^ 2)) / (2 * (1 - 3 * ε)) := by ring
    dsimp [m, η, L, c_odd, c_prev] at hm_prev hrem_eq ⊢
    push_cast at hm_prev hrem_eq ⊢
    have hring :
        (2 + 1 / 2 * oscillatoryKernel (cyclicDamping (1024 * (N + 1) ^ 3)
              (1 / (1024 * ((N : ℝ) + 1) ^ 3))) ((2 * (j : ℝ) + 1) * Real.pi)) -
          (2 + 1 / 2 * oscillatoryKernel (cyclicDamping (1024 * (N + 1) ^ 3)
              (1 / (1024 * ((N : ℝ) + 1) ^ 3))) ((2 * (j : ℝ)) * Real.pi)) -
          1 * (1 / (30000 * ((N : ℝ) + 1) ^ 2) / 2) =
        (1 / 2) * (oscillatoryKernel (cyclicDamping (1024 * (N + 1) ^ 3)
              (1 / (1024 * ((N : ℝ) + 1) ^ 3))) ((2 * (j : ℝ) + 1) * Real.pi) -
            oscillatoryKernel (cyclicDamping (1024 * (N + 1) ^ 3)
              (1 / (1024 * ((N : ℝ) + 1) ^ 3))) ((2 * (j : ℝ)) * Real.pi)) -
          1 / (60000 * ((N : ℝ) + 1) ^ 2) := by
      field_simp
      ring
    linarith [hm_prev, hrem_eq, hring]
  have hmargin_next : 1 / (100 * (L : ℝ) ^ 2) <
      (secondOrderCoeff P_F (Measure.dirac 1) F c_odd -
        secondOrderCoeff P_F (Measure.dirac 1) F c_next) -
      1 * (Var[id; ν_B] / 2) -
      (ε * 3 ^ 3 * 1 ^ 2 * (∫ b, b ^ 2 ∂ν_B)) / (2 * (1 - ε * 3 * 1)) := by
    rw [hunit_odd, hunit_next, hvar_eq, hb₂_eq]
    have hm_next := manyPeaks_next_margin_gt hjN (hε := by simpa [L] using hε_le)
    have hrem_eq :
        (ε * 3 ^ 3 * 1 ^ 2 * (1 + 1 / (30000 * (L : ℝ) ^ 2))) / (2 * (1 - ε * 3 * 1)) =
          27 * ε * (1 + 1 / (30000 * (L : ℝ) ^ 2)) / (2 * (1 - 3 * ε)) := by ring
    dsimp [m, η, L, c_odd, c_next] at hm_next hrem_eq ⊢
    push_cast at hm_next hrem_eq ⊢
    have hring :
        (2 + 1 / 2 * oscillatoryKernel (cyclicDamping (1024 * (N + 1) ^ 3)
              (1 / (1024 * ((N : ℝ) + 1) ^ 3))) ((2 * (j : ℝ) + 1) * Real.pi)) -
          (2 + 1 / 2 * oscillatoryKernel (cyclicDamping (1024 * (N + 1) ^ 3)
              (1 / (1024 * ((N : ℝ) + 1) ^ 3))) ((2 * (j : ℝ) + 2) * Real.pi)) -
          1 * (1 / (30000 * ((N : ℝ) + 1) ^ 2) / 2) =
        (1 / 2) * (oscillatoryKernel (cyclicDamping (1024 * (N + 1) ^ 3)
              (1 / (1024 * ((N : ℝ) + 1) ^ 3))) ((2 * (j : ℝ) + 1) * Real.pi) -
            oscillatoryKernel (cyclicDamping (1024 * (N + 1) ^ 3)
              (1 / (1024 * ((N : ℝ) + 1) ^ 3))) ((2 * (j : ℝ) + 2) * Real.pi)) -
          1 / (60000 * ((N : ℝ) + 1) ^ 2) := by
      field_simp
      ring
    linarith [hm_next, hrem_eq, hring]
  obtain ⟨_, _, hw_prev, hp_prev⟩ := counterexample_endpoint_bound Q π f
    hQ hπ_prob hπ_stat (M := 3) (a := 2) (C₀ := 7 / 2) (L_C := 1)
    (gap_low := 1 / (100 * (L : ℝ) ^ 2)) (by norm_num) (by norm_num) hmean
    (fun j ↦ by linarith [(hf_rng j).1]) (fun j ↦ (hf_rng j).2.le) hC_rng
    (B_max := 1 + h) (by positivity) hB_supp hb₁ hb₂_int
    hε_pos hstab hc_prev_pos hc_odd_pos hmargin_prev
  obtain ⟨_, _, hw_next, hp_next⟩ := counterexample_endpoint_bound Q π f
    hQ hπ_prob hπ_stat (M := 3) (a := 2) (C₀ := 7 / 2) (L_C := 1)
    (gap_low := 1 / (100 * (L : ℝ) ^ 2)) (by norm_num) (by norm_num) hmean
    (fun j ↦ by linarith [(hf_rng j).1]) (fun j ↦ (hf_rng j).2.le) hC_rng
    (B_max := 1 + h) (by positivity) hB_supp hb₁ hb₂_int
    hε_pos hstab hc_next_pos hc_odd_pos hmargin_next
  have hw_eq : ε ^ 2 * (1 / (100 * (L : ℝ) ^ 2)) = ε ^ 2 / (100 * (L : ℝ) ^ 2) := by ring
  have hp_eq : (ε * (1 / (100 * (L : ℝ) ^ 2))) / 2 = ε / (200 * (L : ℝ) ^ 2) := by ring
  rw [hw_eq] at hw_prev hw_next
  rw [hp_eq] at hp_prev hp_next
  exact ⟨hw_prev, hw_next, hp_prev, hp_next⟩

end MainCounterexamples

end Papers.arxiv_2609_25084
