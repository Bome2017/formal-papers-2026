module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yilun Chen, Jiaqi Lu, "Bandit Allocational
   Instability", arXiv:2602.07472 (v1), https://arxiv.org/abs/2602.07472v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_07472.Implications

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Bandit Allocational Instability: Sampling Stability and Statistical Inference

This module formalizes the sampling stability condition, minimax sampling instability for
regret-optimal bandit algorithms and policies, and positive/negative stability and platform-loss
benchmarks for deterministic round-robin and adaptive `UCB-f` from Section 5 and Appendix E of:

* Yilun Chen, Jiaqi Lu, *"Bandit Allocational Instability"*, arXiv:2602.07472v1.

All declarations are proved under standard Lean axioms.

## Main declarations

* Sampling stability: `IsSamplingStable`, `IsSamplingStablePolicy`,
  `tendsto_armPullStdDev_div_atTop_of_samplingStable`, `not_isSamplingStable_of_minimax_regret`,
  `not_isSamplingStablePolicy_of_minimax_regret`.
* Benchmarks: `roundRobinAlgorithm`, `roundRobinPolicy`, `roundRobinPullCount`,
  `policyWorstCasePlatformLoss_roundRobinPolicy_le`,
  `policyWorstCasePlatformLoss_roundRobinPolicy_isBigO`, `isSamplingStable_roundRobinAlgorithm`,
  `isSamplingStablePolicy_roundRobinPolicy`, `isSamplingStable_ucbFAlgorithm_powLogExploration`,
  `isSamplingStablePolicy_ucbFPolicy_powLogExploration`,
  `ucbFPolicy_powLogExploration_regular_active_and_samplingStable`.

## Source correspondence

* `Arxiv_main.tex`, Section 5 and
  Appendix E: `\label{def:sampling-stability}`, and the round-robin benchmark for `\rho > 2` in
  `\label{cor:platform-value-lower-bound}`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2602_07472

open MeasureTheory ProbabilityTheory Set Filter Asymptotics
open scoped ENNReal NNReal Topology

/-- Local measurable-space instance on `History K t` for kernel and integral synthesis. -/
local instance instMeasurableSpaceHistoryStabLocal (K t : ℕ) : MeasurableSpace (History K t) :=
  instMeasurableSpaceHistory K t

/-! ### 2. Sampling Stability and Minimax Sampling Instability -/

/-- **Sampling stability**: a `K`-armed bandit algorithm
exhibits sampling stability over `SubgaussianClass M σ K` if for every instance `ν` and arm `i`,
there exist deterministic scalars `n T → ∞` such that `N_{i, T} / n T → 1` in probability. -/
def IsSamplingStable {K : ℕ} (π : BanditAlgorithm K) (M σ : ℝ) : Prop :=
  ∀ ν ∈ SubgaussianClass M σ K, ∀ i : Fin K,
    ∃ n : ℕ → ℝ, Tendsto n atTop atTop ∧
      ∀ ε > (0 : ℝ), Tendsto (fun T : ℕ ↦
        (interactionMeasure π ν T).real
          {h : History K T | ε ≤ |(pullCount i T h : ℝ) / n T - 1|}) atTop (𝓝 0)

theorem isSamplingStable_def {K : ℕ} (π : BanditAlgorithm K) (M σ : ℝ) :
    IsSamplingStable π M σ ↔
      ∀ ν ∈ SubgaussianClass M σ K, ∀ i : Fin K,
        ∃ n : ℕ → ℝ, Tendsto n atTop atTop ∧
          ∀ ε > (0 : ℝ), Tendsto (fun T : ℕ ↦
            (interactionMeasure π ν T).real
              {h : History K T | ε ≤ |(pullCount i T h : ℝ) / n T - 1|}) atTop (𝓝 0) :=
  Iff.rfl

private lemma tendsto_measureReal_iff_tendsto_measure {α : ℕ → Type*}
    [∀ T, MeasurableSpace (α T)] (P : ∀ T, Measure (α T)) [∀ T, IsProbabilityMeasure (P T)]
    (E : ∀ T, Set (α T)) :
    Tendsto (fun T : ℕ ↦ (P T).real (E T)) atTop (𝓝 0) ↔
      Tendsto (fun T : ℕ ↦ P T (E T)) atTop (𝓝 0) :=
  ⟨fun h ↦ ((ENNReal.ofReal_zero ▸ ENNReal.tendsto_ofReal h).congr fun T ↦
      MeasureTheory.ofReal_measureReal (measure_ne_top (P T) (E T))),
    fun h ↦ (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h |>.congr fun _ ↦ rfl⟩

/-- Equivalence between `.real`-valued and `ℝ≥0∞`-valued tail convergence in
`IsSamplingStable`. -/
theorem isSamplingStable_iff_ennreal {K : ℕ} (π : BanditAlgorithm K) (M σ : ℝ) :
    IsSamplingStable π M σ ↔
      ∀ ν ∈ SubgaussianClass M σ K, ∀ i : Fin K,
        ∃ n : ℕ → ℝ, Tendsto n atTop atTop ∧
          ∀ ε > (0 : ℝ), Tendsto (fun T : ℕ ↦
            interactionMeasure π ν T
              {h : History K T | ε ≤ |(pullCount i T h : ℝ) / n T - 1|}) atTop (𝓝 0) := by
  rw [isSamplingStable_def]
  refine forall_congr' fun ν ↦ forall_congr' fun _ ↦ forall_congr' fun i ↦
    exists_congr fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦
      tendsto_measureReal_iff_tendsto_measure (fun T ↦ interactionMeasure π ν T) _

/-- **Sampling stability** for a `BanditPolicy` over `BoundedArmSubgaussianClass M σ Kbar`. -/
def IsSamplingStablePolicy (pol : BanditPolicy) (M σ Kbar : ℝ) : Prop :=
  ∀ (K : ℕ) [NeZero K] (ν : BanditInstance K),
    ⟨K, ν⟩ ∈ BoundedArmSubgaussianClass M σ Kbar → ∀ i : Fin K,
      ∃ n : ℕ → ℝ, Tendsto n atTop atTop ∧
        ∀ ε > (0 : ℝ), Tendsto (fun T : ℕ ↦
          (interactionMeasure (pol.alg K) ν T).real
            {h : History K T | ε ≤ |(pullCount i T h : ℝ) / n T - 1|}) atTop (𝓝 0)

theorem isSamplingStablePolicy_def (pol : BanditPolicy) (M σ Kbar : ℝ) :
    IsSamplingStablePolicy pol M σ Kbar ↔
      ∀ (K : ℕ) [NeZero K] (ν : BanditInstance K),
        ⟨K, ν⟩ ∈ BoundedArmSubgaussianClass M σ Kbar → ∀ i : Fin K,
          ∃ n : ℕ → ℝ, Tendsto n atTop atTop ∧
            ∀ ε > (0 : ℝ), Tendsto (fun T : ℕ ↦
              (interactionMeasure (pol.alg K) ν T).real
                {h : History K T | ε ≤ |(pullCount i T h : ℝ) / n T - 1|}) atTop (𝓝 0) :=
  Iff.rfl

theorem isSamplingStablePolicy_iff_mem (pol : BanditPolicy) (M σ Kbar : ℝ) :
    IsSamplingStablePolicy pol M σ Kbar ↔
      ∀ p, ∀ hp : p ∈ BoundedArmSubgaussianClass M σ Kbar, ∀ i : Fin p.1,
        let _ : NeZero p.1 := ⟨by have h2 : 2 ≤ p.1 := hp.2.2.two_le_arms; omega⟩
        ∃ n : ℕ → ℝ, Tendsto n atTop atTop ∧
          ∀ ε > (0 : ℝ), Tendsto (fun T : ℕ ↦
            (interactionMeasure (pol.alg p.1) p.2 T).real
              {h : History p.1 T | ε ≤ |(pullCount i T h : ℝ) / n T - 1|}) atTop (𝓝 0) :=
  ⟨fun h ⟨K, ν⟩ hp i ↦
      let _ : NeZero K := ⟨by have h2 : 2 ≤ K := hp.2.2.two_le_arms; omega⟩; h K ν hp i,
    fun h K _ ν hp i ↦ h ⟨K, ν⟩ hp i⟩

theorem isSamplingStablePolicy_iff_forall_arms (pol : BanditPolicy) (M σ Kbar : ℝ) :
    IsSamplingStablePolicy pol M σ Kbar ↔
      ∀ (K : ℕ) [NeZero K], 2 ≤ K → (K : ℝ) ≤ Kbar → IsSamplingStable (pol.alg K) M σ :=
  ⟨fun h K _ _ hKle ν hν i ↦ h K ν ⟨(Nat.cast_pos.mpr (NeZero.pos K)).trans_le hKle, hKle, hν⟩ i,
    fun h K _ ν hp i ↦ h K hp.2.2.two_le_arms hp.2.1 ν hp.2.2 i⟩

theorem isSamplingStablePolicy_iff_ennreal (pol : BanditPolicy) (M σ Kbar : ℝ) :
    IsSamplingStablePolicy pol M σ Kbar ↔
      ∀ (K : ℕ) [NeZero K] (ν : BanditInstance K),
        ⟨K, ν⟩ ∈ BoundedArmSubgaussianClass M σ Kbar → ∀ i : Fin K,
          ∃ n : ℕ → ℝ, Tendsto n atTop atTop ∧
            ∀ ε > (0 : ℝ), Tendsto (fun T : ℕ ↦
              interactionMeasure (pol.alg K) ν T
                {h : History K T | ε ≤ |(pullCount i T h : ℝ) / n T - 1|}) atTop (𝓝 0) := by
  rw [isSamplingStablePolicy_iff_forall_arms]; simp_rw [isSamplingStable_iff_ennreal]
  exact ⟨fun h K _ ν hp i ↦ h K hp.2.2.two_le_arms hp.2.1 ν hp.2.2 i,
    fun h K _ _ hKle ν hν i ↦ h K ν ⟨(Nat.cast_pos.mpr (NeZero.pos K)).trans_le hKle, hKle, hν⟩ i⟩

theorem IsSamplingStablePolicy.at_arms {pol : BanditPolicy} {M σ Kbar : ℝ}
    (hpol : IsSamplingStablePolicy pol M σ Kbar) {K : ℕ} [NeZero K] (hK : 2 ≤ K)
    (hKle : (K : ℝ) ≤ Kbar) : IsSamplingStable (pol.alg K) M σ :=
  (isSamplingStablePolicy_iff_forall_arms pol M σ Kbar).mp hpol K hK hKle

private lemma subgaussian_sSup_le {K : ℕ} {M σ B : ℝ} (hK : 2 ≤ K) (hM : 0 < M) (hσ : 0 < σ)
    (F : BanditInstance K → ℝ) (hF : ∀ ν ∈ SubgaussianClass M σ K, F ν ≤ B) :
    sSup (F '' SubgaussianClass M σ K) ≤ B := by
  refine csSup_le ((subgaussianClass_nonempty hK hM hσ).image _) ?_
  rintro _ ⟨ν, hν, rfl⟩; exact hF ν hν

private lemma variance_le_integral_sub_sq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : MemLp X 2 P) (c : ℝ) :
    Var[X; P] ≤ ∫ ω, (X ω - c) ^ 2 ∂P := by
  set μ := ∫ ω, X ω ∂P; have hXi : Integrable X P := hX.integrable (by norm_num)
  have h1 : Integrable (fun ω ↦ (X ω - μ) ^ 2) P := (hX.sub (memLp_const μ)).integrable_sq
  have h2 : Integrable (fun ω ↦ 2 * (μ - c) * X ω) P := hXi.const_mul _
  have h3 : Integrable (fun _ : Ω ↦ c ^ 2 - μ ^ 2) P := integrable_const _
  have h23 : Integrable (fun ω ↦ 2 * (μ - c) * X ω + (c ^ 2 - μ ^ 2)) P := h2.add h3
  have hident : (fun ω ↦ (X ω - c) ^ 2) =
      fun ω ↦ (X ω - μ) ^ 2 + (2 * (μ - c) * X ω + (c ^ 2 - μ ^ 2)) := by ext ω; ring
  have heq : ∫ ω, (X ω - c) ^ 2 ∂P = Var[X; P] + (μ - c) ^ 2 := by
    rw [variance_eq_integral hX.aemeasurable, hident, integral_add h1 h23,
      integral_add h2 h3, integral_const_mul, integral_const, probReal_univ, one_smul]
    dsimp [μ]; ring
  linarith [sq_nonneg (μ - c)]

/-- **Variance decay under convergence in probability**: if `n T → ∞` and `N_{i, T} / n T →_p
1`, then
`\mathrm{sd}(N_{i, T}) / T → 0`. -/
theorem tendsto_armPullStdDev_div_atTop_of_samplingStable {K : ℕ} (π : BanditAlgorithm K)
    (ν : BanditInstance K) (i : Fin K) {n : ℕ → ℝ} (hn_top : Tendsto n atTop atTop)
    (hprob : ∀ ε > (0 : ℝ), Tendsto (fun T : ℕ ↦
      (interactionMeasure π ν T).real
        {h : History K T | ε ≤ |(pullCount i T h : ℝ) / n T - 1|}) atTop (𝓝 0)) :
    Tendsto (fun T : ℕ ↦ armPullStdDev π ν T i / (T : ℝ)) atTop (𝓝 0) := by
  have hev_n_pos : ∀ᶠ T : ℕ in atTop, 1 ≤ n T := hn_top.eventually_ge_atTop 1
  have hev_n_le : ∀ᶠ T : ℕ in atTop, n T ≤ 2 * (T : ℝ) := by
    filter_upwards [hev_n_pos, (hprob (1 / 2) (by norm_num)).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with T hn1 hlt
    obtain ⟨h, hh⟩ : ∃ h : History K T, ¬(1 / 2 : ℝ) ≤ |(pullCount i T h : ℝ) / n T - 1| := by
      by_contra! hall
      rw [show {h : History K T | (1 / 2 : ℝ) ≤ |(pullCount i T h : ℝ) / n T - 1|} = Set.univ
        from Set.eq_univ_iff_forall.mpr hall, probReal_univ] at hlt
      linarith
    have hlow : 1 / 2 < (pullCount i T h : ℝ) / n T := by linarith [(abs_lt.mp (not_le.mp hh)).1]
    linarith [(lt_div_iff₀ (zero_lt_one.trans_le hn1)).mp hlow,
      (Nat.cast_le.mpr (pullCount_le i T h) : (pullCount i T h : ℝ) ≤ T)]
  rw [Metric.tendsto_atTop]; intro η hη
  set δ := min (1 / 2 : ℝ) ((η / 2) ^ 2 / 13)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_eta : 4 * δ ^ 2 + 9 * δ ≤ (η / 2) ^ 2 := by
    have hδ2 : δ ≤ 1 / 2 := min_le_left _ _
    have : δ ^ 2 ≤ δ := by nlinarith
    linarith [min_le_right (1 / 2 : ℝ) ((η / 2) ^ 2 / 13)]
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (((hev_n_pos.and hev_n_le).and ((hprob δ hδ_pos).eventually (gt_mem_nhds hδ_pos))).and
      (eventually_ge_atTop 1))
  refine ⟨N, fun T hT ↦ ?_⟩; obtain ⟨⟨⟨hn1, hn2T⟩, hPδ⟩, hT1⟩ := hN T hT
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT1
  have hn_pos : 0 < n T := zero_lt_one.trans_le hn1
  set P := interactionMeasure π ν T; set X : History K T → ℝ := fun h ↦ (pullCount i T h : ℝ)
  set E : Set (History K T) := {h | δ ≤ |X h / n T - 1|}
  have hE : MeasurableSet E := measurableSet_le measurable_const
    (continuous_abs.measurable.comp
      (((measurable_coe_pullCount i T).div_const _).sub measurable_const))
  have hX : MemLp X 2 P := memLp_pullCount i T P 2
  have hpt : ∀ h, (X h - n T) ^ 2 ≤
      4 * δ ^ 2 * (T : ℝ) ^ 2 + E.indicator (fun _ ↦ 9 * (T : ℝ) ^ 2) h := fun h ↦ by
    have hX0 : 0 ≤ X h := Nat.cast_nonneg _
    have hXT : X h ≤ (T : ℝ) := Nat.cast_le.mpr (pullCount_le i T h)
    by_cases hh : h ∈ E
    · rw [Set.indicator_of_mem hh]
      nlinarith [mul_nonneg (by linarith : 0 ≤ 2 * (T : ℝ) + (X h - n T))
        (by linarith : 0 ≤ 2 * (T : ℝ) - (X h - n T)),
        show 0 ≤ 4 * δ ^ 2 * (T : ℝ) ^ 2 by positivity, sq_nonneg (T : ℝ)]
    · rw [Set.indicator_of_notMem hh, add_zero]
      have habs : |X h - n T| ≤ 2 * δ * (T : ℝ) := by
        rw [show X h - n T = n T * (X h / n T - 1) by field_simp [hn_pos.ne'], abs_mul,
          abs_of_pos hn_pos]
        exact (mul_le_mul hn2T (not_le.mp hh).le (abs_nonneg _)
          (by positivity)).trans_eq (by ring)
      exact (sq_abs _).symm.trans_le ((pow_le_pow_left₀ (abs_nonneg _) habs 2).trans_eq (by ring))
  have hint1 : Integrable (fun h ↦ (X h - n T) ^ 2) P :=
    (hX.sub (memLp_const (n T))).integrable_sq
  have hint2 : Integrable (fun _ : History K T ↦ 4 * δ ^ 2 * (T : ℝ) ^ 2) P :=
    integrable_const _
  have hint3 : Integrable (E.indicator fun _ ↦ 9 * (T : ℝ) ^ 2) P :=
    (integrable_const _).indicator hE
  have hint23 : Integrable (fun h ↦ 4 * δ ^ 2 * (T : ℝ) ^ 2 +
      E.indicator (fun _ ↦ 9 * (T : ℝ) ^ 2) h) P := hint2.add hint3
  have hint_le : ∫ h, (X h - n T) ^ 2 ∂P ≤ (4 * δ ^ 2 + 9 * δ) * (T : ℝ) ^ 2 :=
    calc ∫ h, (X h - n T) ^ 2 ∂P
        ≤ ∫ h, (4 * δ ^ 2 * (T : ℝ) ^ 2 + E.indicator (fun _ ↦ 9 * (T : ℝ) ^ 2) h) ∂P :=
          integral_mono hint1 hint23 hpt
      _ = 4 * δ ^ 2 * (T : ℝ) ^ 2 + 9 * (T : ℝ) ^ 2 * P.real E := by
          rw [integral_add hint2 hint3, integral_const, probReal_univ, one_smul,
            integral_indicator_const _ hE, smul_eq_mul, mul_comm (P.real E)]
      _ ≤ (4 * δ ^ 2 + 9 * δ) * (T : ℝ) ^ 2 := by
          nlinarith [show (0 : ℝ) ≤ 9 * (T : ℝ) ^ 2 by positivity]
  have hsd_le : armPullStdDev π ν T i ≤ (η / 2) * (T : ℝ) := by
    rw [armPullStdDev_def]
    refine (Real.sqrt_le_sqrt ((variance_le_integral_sub_sq P hX (n T)).trans (hint_le.trans
      ((mul_le_mul_of_nonneg_right hδ_eta (sq_nonneg _)).trans_eq (by ring))))).trans_eq
      (Real.sqrt_sq (by positivity))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (armPullStdDev_nonneg π ν T i) hT_pos.le)]
  exact ((div_le_iff₀ hT_pos).mpr hsd_le).trans_lt (by linarith)

/-- **Minimax sampling instability for two-armed algorithms**: no regular two-armed bandit
algorithm achieving
minimax-optimal regret `\mathcal{R}_T \le c_0 \sqrt{T}` exhibits sampling stability over
`SubgaussianClass M σ 2`. -/
theorem not_isSamplingStable_of_minimax_regret {π : BanditAlgorithm 2} {M σ c₀ : ℝ}
    (hM : 0 < M) (hσ : 0 < σ) (hc₀ : 0 < c₀) (hπ : IsRegularAlgorithm π)
    (hreg : ∀ᶠ T : ℕ in atTop, worstCaseRegret π M σ T ≤ c₀ * √(T : ℝ)) :
    ¬ IsSamplingStable π M σ := by
  intro hstab
  obtain ⟨c₂, hc₂, hvar⟩ :=
    exists_allocVariability_twoArmGaussianScaled_ge_of_minimax_regret_on_Icc hM hσ hc₀ zero_lt_one
  set ν := twoArmGaussianScaled σ 0
  obtain ⟨n, hn_top, hprob⟩ :=
    hstab ν (isSubgaussianInstance_twoArmGaussianScaled hM hσ le_rfl hM.le) 1
  have hev_lb : ∀ᶠ T : ℕ in atTop, c₂ ≤ armPullStdDev π ν T 1 / (T : ℝ) := by
    filter_upwards [hvar π hπ hreg, eventually_ge_atTop 1] with T hT hT1
    have hge := hT 0 ⟨le_rfl, by positivity⟩
    rw [allocVariability_two_eq_armPullStdDev_one] at hge
    exact (le_div_iff₀ (Nat.cast_pos.mpr hT1)).mpr hge
  obtain ⟨T, hge, hlt⟩ := (hev_lb.and ((tendsto_armPullStdDev_div_atTop_of_samplingStable π ν 1
    hn_top hprob).eventually (gt_mem_nhds hc₂))).exists
  linarith

/-- **Minimax sampling instability over `\mathfrak{P}_{\mathrm{sg}}(M, \sigma, \bar{K})`**: no
regular policy achieving minimax-optimal
worst-case regret `\mathcal{R}_T \le c_0 \sqrt{T}` exhibits sampling stability. -/
theorem not_isSamplingStablePolicy_of_minimax_regret {pol : BanditPolicy} {M σ Kbar c₀ : ℝ}
    (hM : 0 < M) (hσ : 0 < σ) (hKbar : 2 ≤ Kbar) (hc₀ : 0 < c₀) (hpol : IsRegularPolicy pol)
    (hreg : ∀ᶠ T : ℕ in atTop, policyWorstCaseRegret pol M σ Kbar T ≤ c₀ * √(T : ℝ)) :
    ¬ IsSamplingStablePolicy pol M σ Kbar := by
  intro hstab; have hK2 : ((2 : ℕ) : ℝ) ≤ Kbar := by exact_mod_cast hKbar
  exact not_isSamplingStable_of_minimax_regret hM hσ hc₀ (hpol 2 le_rfl)
    (hreg.mono fun T hT ↦
      (worstCaseRegret_le_policyWorstCaseRegret pol hM hσ le_rfl hK2 T).trans hT)
    (hstab.at_arms le_rfl hK2)

/-! ### 3. Benchmarks & Non-Vacuity: Round-Robin and UCB-f Sampling Stability -/

/-- Deterministic round-robin algorithm on `K` arms (`K ≥ 1`), selecting arm `t mod K` at round
`t`. -/
noncomputable def roundRobinAlgorithm (K : ℕ) [NeZero K] : BanditAlgorithm K where
  rule _ t := Kernel.const (History K t) (Measure.dirac ⟨t % K, Nat.mod_lt t (NeZero.pos K)⟩)
  isMarkovKernel _ _ := inferInstance

@[simp, grind =]
theorem roundRobinAlgorithm_rule (K : ℕ) [NeZero K] (T t : ℕ) :
    (roundRobinAlgorithm K).rule T t =
      Kernel.const (History K t) (Measure.dirac ⟨t % K, Nat.mod_lt t (NeZero.pos K)⟩) := by rfl

/-- Deterministic round-robin multi-arm policy family. -/
noncomputable def roundRobinPolicy : BanditPolicy where alg K _ := roundRobinAlgorithm K

@[simp, grind =]
theorem roundRobinPolicy_alg (K : ℕ) [NeZero K] :
    roundRobinPolicy.alg K = roundRobinAlgorithm K := by rfl

/-- Deterministic pull count `((Finset.range T).filter (· % K = i.val)).card` of arm `i` under
round-robin over horizon `T`. -/
def roundRobinPullCount (K : ℕ) (i : Fin K) (T : ℕ) : ℕ :=
  ((Finset.range T).filter (· % K = i.val)).card

theorem roundRobinPullCount_def (K : ℕ) (i : Fin K) (T : ℕ) :
    roundRobinPullCount K i T = ((Finset.range T).filter (· % K = i.val)).card := by rfl

@[simp]
theorem roundRobinPullCount_zero (K : ℕ) (i : Fin K) : roundRobinPullCount K i 0 = 0 := by
  simp [roundRobinPullCount]

theorem roundRobinPullCount_succ (K : ℕ) [NeZero K] (i : Fin K) (t : ℕ) :
    roundRobinPullCount K i (t + 1) = roundRobinPullCount K i t +
      if (⟨t % K, Nat.mod_lt t (NeZero.pos K)⟩ : Fin K) = i then 1 else 0 := by
  simp only [roundRobinPullCount, Finset.range_add_one, Finset.filter_insert]
  by_cases h1 : t % K = i.val
  · simp [h1]
  · simp [h1, Fin.ext_iff]

theorem roundRobinPullCount_bounds {K : ℕ} [NeZero K] (i : Fin K) (T : ℕ) :
    T / K ≤ roundRobinPullCount K i T ∧ roundRobinPullCount K i T ≤ T / K + 1 := by
  let f : ℕ → ℕ := fun m ↦ K * m + i.val
  have hf_inj : Function.Injective f := fun m₁ m₂ hm ↦
    Nat.eq_of_mul_eq_mul_left (NeZero.pos K) (Nat.add_right_cancel hm)
  have hlo : (Finset.range (T / K)).image f ⊆ (Finset.range T).filter (· % K = i.val) := by
    intro t ht; rcases Finset.mem_image.mp ht with ⟨m, hm, rfl⟩; rw [Finset.mem_range] at hm
    have h1 : K * (m + 1) ≤ K * (T / K) := Nat.mul_le_mul_left K hm
    have h2 : K * (T / K) ≤ T := Nat.mul_div_le T K
    have h3 : f m < K * (m + 1) := by dsimp [f]; nlinarith [i.isLt]
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      by dsimp [f]; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]⟩
  have hhi : (Finset.range T).filter (· % K = i.val) ⊆ (Finset.range (T / K + 1)).image f := by
    intro t ht; obtain ⟨htT, htmod⟩ := Finset.mem_filter.mp ht; rw [Finset.mem_range] at htT
    refine Finset.mem_image.mpr ⟨t / K, Finset.mem_range.mpr ?_,
      by dsimp [f]; rw [← htmod, Nat.div_add_mod]⟩
    exact Nat.lt_succ_of_le (Nat.div_le_div_right htT.le)
  exact ⟨((Finset.card_range _).symm.trans (Finset.card_image_of_injective _ hf_inj).symm
      ).trans_le (Finset.card_le_card hlo), (Finset.card_le_card hhi).trans
      ((Finset.card_image_of_injective _ hf_inj).trans (Finset.card_range _)).le⟩

private def IsRoundRobinTrajectory (K : ℕ) [NeZero K] : (t : ℕ) → History K t → Prop
  | 0, _ => True
  | t + 1, ((h, a), _) =>
    IsRoundRobinTrajectory K t h ∧ a = ⟨t % K, Nat.mod_lt t (NeZero.pos K)⟩

private lemma measurableSet_isRoundRobinTrajectory (K : ℕ) [NeZero K] :
    (t : ℕ) → MeasurableSet {h : History K t | IsRoundRobinTrajectory K t h}
  | 0 => MeasurableSet.univ
  | t + 1 => by
    let a_t : Fin K := ⟨t % K, Nat.mod_lt t (NeZero.pos K)⟩
    have heq : {p : History K (t + 1) | IsRoundRobinTrajectory K (t + 1) p} =
        ((fun p : (History K t × Fin K) × ℝ ↦ p.1.1) ⁻¹'
          {h : History K t | IsRoundRobinTrajectory K t h}) ∩
        ((fun p : (History K t × Fin K) × ℝ ↦ p.1.2) ⁻¹' {a_t}) := by ext ⟨⟨h, a⟩, r⟩; rfl
    exact heq ▸ ((measurableSet_isRoundRobinTrajectory K t).preimage
      (measurable_fst.comp measurable_fst)).inter
      ((measurableSet_singleton a_t).preimage (measurable_snd.comp measurable_fst))

private lemma measure_compl_isRoundRobinTrajectory_eq_zero (K : ℕ) [NeZero K]
    (ν : BanditInstance K) (T : ℕ) :
    (t : ℕ) → interactionMeasureAux (roundRobinAlgorithm K) ν T t
      {h : History K t | ¬ IsRoundRobinTrajectory K t h} = 0
  | 0 => by simp [IsRoundRobinTrajectory]
  | t + 1 => by
    set μt := interactionMeasureAux (roundRobinAlgorithm K) ν T t
    let a_t : Fin K := ⟨t % K, Nat.mod_lt t (NeZero.pos K)⟩
    let S_bad : Set (History K (t + 1)) := {p | ¬ IsRoundRobinTrajectory K (t + 1) p}
    let B : Set (History K t × Fin K) := {ha | ¬(IsRoundRobinTrajectory K t ha.1 ∧ ha.2 = a_t)}
    have hS : MeasurableSet S_bad := (measurableSet_isRoundRobinTrajectory K (t + 1)).compl
    have hB : MeasurableSet B := by
      have h1 : {ha : History K t × Fin K | IsRoundRobinTrajectory K t ha.1 ∧ ha.2 = a_t} =
          (Prod.fst ⁻¹' {h : History K t | IsRoundRobinTrajectory K t h}) ∩
            (Prod.snd ⁻¹' {a_t}) := by ext ⟨h, a⟩; rfl
      exact (h1 ▸ ((measurableSet_isRoundRobinTrajectory K t).preimage measurable_fst).inter
        ((measurableSet_singleton a_t).preimage measurable_snd)).compl
    have hstep1 : interactionMeasureAux (roundRobinAlgorithm K) ν T (t + 1) S_bad =
        (μt ⊗ₘ (roundRobinAlgorithm K).rule T t) B := by
      rw [interactionMeasureAux_succ, Measure.compProd_apply hS]
      have hfib : ∀ ha : History K t × Fin K, rewardKernel ν t ha (Prod.mk ha ⁻¹' S_bad) =
          B.indicator 1 ha := fun ⟨h, a⟩ ↦ by
        by_cases hha : IsRoundRobinTrajectory K t h ∧ a = a_t
        · have hpre : Prod.mk (h, a) ⁻¹' S_bad = ∅ := by
            ext r; exact iff_false_intro fun hr ↦ hr hha
          rw [hpre, measure_empty, Set.indicator_of_notMem (not_not.mpr hha)]
        · have hpre : Prod.mk (h, a) ⁻¹' S_bad = Set.univ := by ext r; exact iff_true_intro hha
          rw [hpre, rewardKernel_apply, measure_univ, Set.indicator_of_mem hha, Pi.one_apply]
      simp_rw [hfib]; exact lintegral_indicator_one hB
    rw [hstep1, Measure.compProd_apply hB]
    let C : Set (History K t) := {h' : History K t | ¬ IsRoundRobinTrajectory K t h'}
    have hfib2 : ∀ h : History K t,
        (roundRobinAlgorithm K).rule T t h (Prod.mk h ⁻¹' B) ≤ C.indicator 1 h := fun h ↦ by
      by_cases hh : IsRoundRobinTrajectory K t h
      · have hpre : Prod.mk h ⁻¹' B = {a_t}ᶜ := by ext a; simp [B, hh]
        rw [hpre, roundRobinAlgorithm_rule, Kernel.const_apply,
          Measure.dirac_apply' _ (measurableSet_singleton a_t).compl,
          Set.indicator_of_notMem (by simp [a_t])]; exact zero_le
      · rw [Set.indicator_of_mem hh, Pi.one_apply]; exact prob_le_one
    exact le_antisymm ((lintegral_mono hfib2).trans (le_of_eq
      ((lintegral_indicator_one (measurableSet_isRoundRobinTrajectory K t).compl).trans
        (measure_compl_isRoundRobinTrajectory_eq_zero K ν T t)))) zero_le

private lemma pullCount_eq_roundRobinPullCount_of_isRoundRobinTrajectory (K : ℕ) [NeZero K]
    (i : Fin K) :
    ∀ (t : ℕ) (h : History K t),
      IsRoundRobinTrajectory K t h → pullCount i t h = roundRobinPullCount K i t
  | 0, _, _ => by simp [pullCount_zero, roundRobinPullCount_zero]
  | t + 1, ((h, _), _), ⟨hh, ha⟩ => by
    rw [pullCount_succ, roundRobinPullCount_succ, ha,
      pullCount_eq_roundRobinPullCount_of_isRoundRobinTrajectory K i t h hh]

/-- Under `roundRobinAlgorithm K`, the pull count `N_{i, T}` almost surely equals the
deterministic count `roundRobinPullCount K i T`. -/
theorem ae_pullCount_eq_roundRobinPullCount (K : ℕ) [NeZero K] (ν : BanditInstance K)
    (T : ℕ) (i : Fin K) :
    ∀ᵐ h ∂(interactionMeasure (roundRobinAlgorithm K) ν T),
      pullCount i T h = roundRobinPullCount K i T := by
  rw [ae_iff, interactionMeasure_def]
  refine measure_mono_null (fun h (hh : pullCount i T h ≠ roundRobinPullCount K i T) ↦ ?_)
    (measure_compl_isRoundRobinTrajectory_eq_zero K ν T T)
  exact fun htraj ↦ hh (pullCount_eq_roundRobinPullCount_of_isRoundRobinTrajectory K i T h htraj)

theorem expectedPulls_roundRobinAlgorithm (K : ℕ) [NeZero K] (ν : BanditInstance K)
    (T : ℕ) (i : Fin K) :
    expectedPulls (roundRobinAlgorithm K) ν T i = (roundRobinPullCount K i T : ℝ) := by
  have hae : ∀ᵐ h ∂(interactionMeasure (roundRobinAlgorithm K) ν T),
      (pullCount i T h : ℝ) = (roundRobinPullCount K i T : ℝ) :=
    (ae_pullCount_eq_roundRobinPullCount K ν T i).mono fun _ h ↦ by rw [h]
  rw [expectedPulls_def, integral_congr_ae hae, integral_const, probReal_univ, one_smul]

theorem armPullStdDev_roundRobinAlgorithm (K : ℕ) [NeZero K] (ν : BanditInstance K)
    (T : ℕ) (i : Fin K) : armPullStdDev (roundRobinAlgorithm K) ν T i = 0 := by
  set P := interactionMeasure (roundRobinAlgorithm K) ν T
  have hae : ∀ᵐ h ∂P, ((pullCount i T h : ℝ) - (roundRobinPullCount K i T : ℝ)) ^ 2 = 0 :=
    (ae_pullCount_eq_roundRobinPullCount K ν T i).mono fun _ h ↦ by rw [h, sub_self, sq_eq_zero_iff]
  have hvar0 : Var[fun h : History K T ↦ (pullCount i T h : ℝ); P] = 0 :=
    le_antisymm ((variance_le_integral_sub_sq P (memLp_pullCount i T P 2) _).trans
      ((integral_congr_ae hae).trans (integral_zero _ _)).le) (variance_nonneg _ _)
  rw [armPullStdDev_def, hvar0, Real.sqrt_zero]

theorem allocVariability_roundRobinAlgorithm (K : ℕ) [NeZero K] (ν : BanditInstance K)
    (T : ℕ) : allocVariability (roundRobinAlgorithm K) ν T = 0 := by
  have _ : Nonempty (Fin K) := Fin.pos_iff_nonempty.mp (NeZero.pos K)
  simp [allocVariability_def, armPullStdDev_roundRobinAlgorithm]

theorem worstCaseVariability_roundRobinAlgorithm (K : ℕ) [NeZero K] {M σ : ℝ} (hK : 2 ≤ K)
    (hM : 0 < M) (hσ : 0 < σ) (T : ℕ) :
    worstCaseVariability (roundRobinAlgorithm K) M σ T = 0 := by
  rw [worstCaseVariability_def]
  exact le_antisymm (subgaussian_sSup_le hK hM hσ _ fun ν _ ↦
    (allocVariability_roundRobinAlgorithm K ν T).le) (worstCaseVariability_nonneg _ hK hM hσ T)

theorem policyWorstCaseVariability_roundRobinPolicy {M σ Kbar : ℝ} (hM : 0 < M) (hσ : 0 < σ)
    (hKbar : 2 ≤ Kbar) (T : ℕ) :
    policyWorstCaseVariability roundRobinPolicy M σ Kbar T = 0 :=
  le_antisymm (policyWorstCaseVariability_le_of_forall_arms roundRobinPolicy hM hσ hKbar T
    fun K _ hK ↦ by
      rw [roundRobinPolicy_alg]
      exact (worstCaseVariability_roundRobinAlgorithm K (Finset.mem_Icc.mp hK).1 hM hσ T).le)
    (policyWorstCaseVariability_nonneg _ hM hσ hKbar T)

/-- For `\rho > 0`, `roundRobinPolicy` achieves linear `O(T)` platform loss
(`policyWorstCasePlatformLoss \le 2 M T`), matching the `\rho > 2` benchmark in
`\label{cor:platform-value-lower-bound}`. -/
theorem policyWorstCasePlatformLoss_roundRobinPolicy_le {M σ Kbar ρ : ℝ} (hM : 0 < M) (hσ : 0 < σ)
    (hKbar : 2 ≤ Kbar) (hρ : 0 < ρ) (T : ℕ) :
    policyWorstCasePlatformLoss roundRobinPolicy M σ Kbar ρ T ≤ 2 * M * (T : ℝ) :=
  (policyWorstCasePlatformLoss_le_add roundRobinPolicy hM hσ hKbar hρ.le T).trans (by
    rw [policyWorstCaseVariability_roundRobinPolicy hM hσ hKbar T, Real.zero_rpow hρ.ne', add_zero]
    refine policyWorstCaseRegret_le_of_forall_arms roundRobinPolicy hM hσ hKbar T fun K _ hK ↦ ?_
    rw [worstCaseRegret_def]
    exact subgaussian_sSup_le (Finset.mem_Icc.mp hK).1 hM hσ _ fun ν hν ↦ hν.pseudoRegret_le _ T)

theorem policyWorstCasePlatformLoss_roundRobinPolicy_isBigO {M σ Kbar ρ : ℝ} (hM : 0 < M)
    (hσ : 0 < σ) (hKbar : 2 ≤ Kbar) (hρ : 0 < ρ) :
    (fun T : ℕ ↦ policyWorstCasePlatformLoss roundRobinPolicy M σ Kbar ρ T) =O[atTop]
      fun T : ℕ ↦ (T : ℝ) := by
  refine IsBigO.of_bound (2 * M) (Filter.Eventually.of_forall fun T ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (policyWorstCasePlatformLoss_nonneg roundRobinPolicy hM hσ hKbar hρ.le T),
    abs_of_nonneg (Nat.cast_nonneg T)]
  exact policyWorstCasePlatformLoss_roundRobinPolicy_le hM hσ hKbar hρ T

theorem isSamplingStable_roundRobinAlgorithm (K : ℕ) [NeZero K] (M σ : ℝ) :
    IsSamplingStable (roundRobinAlgorithm K) M σ := by
  intro ν _ i; have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (NeZero.pos K)
  refine ⟨fun T : ℕ ↦ (T : ℝ) / (K : ℝ),
    tendsto_natCast_atTop_atTop.atTop_div_const hK_pos, fun ε hε ↦ ?_⟩
  have hev : ∀ᶠ T : ℕ in atTop,
      (interactionMeasure (roundRobinAlgorithm K) ν T).real
        {h : History K T | ε ≤ |(pullCount i T h : ℝ) / ((T : ℝ) / (K : ℝ)) - 1|} = 0 := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop ((K : ℝ) / ε),
      eventually_ge_atTop K] with T hTK_eps hTK
    have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (NeZero.pos K) hTK)
    have hn_pos : 0 < (T : ℝ) / (K : ℝ) := div_pos hT_pos hK_pos
    have hbounds := roundRobinPullCount_bounds i T
    have hnum : |(roundRobinPullCount K i T : ℝ) - (T : ℝ) / (K : ℝ)| ≤ 1 := by
      have h1 : ((T / K : ℕ) : ℝ) ≤ (roundRobinPullCount K i T : ℝ) := Nat.cast_le.mpr hbounds.1
      have h2 : (roundRobinPullCount K i T : ℝ) ≤ ((T / K : ℕ) : ℝ) + 1 := by
        exact_mod_cast hbounds.2
      have hdiv_hi : ((T / K : ℕ) : ℝ) ≤ (T : ℝ) / (K : ℝ) :=
        (le_div_iff₀ hK_pos).mpr (by exact_mod_cast Nat.div_mul_le_self T K)
      have hdiv_lo : (T : ℝ) / (K : ℝ) - 1 < ((T / K : ℕ) : ℝ) := by
        rw [sub_lt_iff_lt_add, div_lt_iff₀ hK_pos]
        have : T < (T / K + 1) * K := by
          have := Nat.div_add_mod T K; have := Nat.mod_lt T (NeZero.pos K); linarith
        exact_mod_cast this
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hdiff_lt : |(roundRobinPullCount K i T : ℝ) / ((T : ℝ) / (K : ℝ)) - 1| < ε := by
      rw [show (roundRobinPullCount K i T : ℝ) / ((T : ℝ) / (K : ℝ)) - 1 =
          ((roundRobinPullCount K i T : ℝ) - (T : ℝ) / (K : ℝ)) / ((T : ℝ) / (K : ℝ)) by
        field_simp [hn_pos.ne'], abs_div, abs_of_pos hn_pos]
      exact ((div_le_div_of_nonneg_right hnum hn_pos.le).trans_eq
        (one_div_div (T : ℝ) (K : ℝ))).trans_lt
        ((div_lt_iff₀ hT_pos).mpr (by rwa [div_lt_iff₀ hε, mul_comm] at hTK_eps))
    have hnull : (interactionMeasure (roundRobinAlgorithm K) ν T)
        {h : History K T | ε ≤ |(pullCount i T h : ℝ) / ((T : ℝ) / (K : ℝ)) - 1|} = 0 := by
      refine measure_mono_null (fun h hh ↦ ?_)
        (ae_iff.mp (ae_pullCount_eq_roundRobinPullCount K ν T i))
      intro heq; change ε ≤ |(pullCount i T h : ℝ) / ((T : ℝ) / (K : ℝ)) - 1| at hh
      rw [heq] at hh; exact absurd hh (not_le_of_gt hdiff_lt)
    simp [Measure.real, hnull]
  exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)

theorem isSamplingStablePolicy_roundRobinPolicy (M σ Kbar : ℝ) :
    IsSamplingStablePolicy roundRobinPolicy M σ Kbar :=
  (isSamplingStablePolicy_iff_forall_arms roundRobinPolicy M σ Kbar).mpr fun K _ _ _ ↦
    isSamplingStable_roundRobinAlgorithm K M σ

/-! ### 3B. Adaptive Sampling Stability of `UCB-f` for `γ ∈ (0, 1 / 2]` -/

private lemma tendsto_log_div_rpow {r : ℝ} (hr : 0 < r) :
    Tendsto (fun T : ℕ ↦ Real.log (T : ℝ) / (T : ℝ) ^ r) atTop (𝓝 0) := by
  set s := r / 2; have hs : 0 < s := half_pos hr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x := 1 / s)).div_atTop
      ((tendsto_rpow_atTop hs).comp tendsto_natCast_atTop_atTop))
    ((eventually_ge_atTop 1).mono fun T hT ↦ div_nonneg
      (Real.log_nonneg (Nat.one_le_cast.mpr hT)) (Real.rpow_nonneg (Nat.cast_nonneg T) _)) ?_
  filter_upwards [eventually_ge_atTop 1] with T hT
  have ht : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hts : 0 < (T : ℝ) ^ s := Real.rpow_pos_of_pos ht s
  have hlog : Real.log (T : ℝ) ≤ (1 / s) * (T : ℝ) ^ s := by
    have h1 := Real.log_rpow ht s; have h2 := Real.log_le_sub_one_of_pos hts
    rw [div_mul_eq_mul_div, le_div_iff₀ hs]; linarith
  rw [show (T : ℝ) ^ r = ((T : ℝ) ^ s) ^ 2 by
    rw [← Real.rpow_natCast ((T : ℝ) ^ s) 2, ← Real.rpow_mul ht.le]; congr 1; dsimp [s]; ring]
  exact (div_le_div_of_nonneg_right hlog (sq_nonneg _)).trans_eq (by dsimp; field_simp [hts.ne'])

private lemma tendsto_fluidPulls_powLog_atTop {M σ γ : ℝ} {K : ℕ} (hM : 0 < M) (hσ : 0 < σ)
    (hK : 2 ≤ K) (hγ : γ ∈ Set.Icc (0 : ℝ) (1 / 2)) (ν : BanditInstance K)
    (hν : ν ∈ SubgaussianClass M σ K) (i : Fin K) :
    Tendsto (fun T : ℕ ↦ fluidPulls ν (powLogExploration γ) T i) atTop atTop := by
  have hf := hasSubgaussianFluidGrowth_powLogExploration hM hK hγ
  rw [hasSubgaussianFluidGrowth_def] at hf
  rcases hf with ⟨_, _, _, _, _, _, _, _, _, htend, _, _⟩
  refine tendsto_atTop_mono (fun T ↦ ?_) (htend hσ i)
  refine csInf_le ⟨0, ?_⟩ ⟨ν, hν, rfl⟩
  rintro _ ⟨ν', _, rfl⟩; exact fluidPulls_nonneg ν' _ T i

private lemma tendsto_log_div_powLog {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun T : ℕ ↦ Real.log (T : ℝ) / powLogExploration γ T) atTop (𝓝 0) := by
  refine ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
    ((tendsto_rpow_atTop hγ).comp tendsto_natCast_atTop_atTop)).congr' ?_
  filter_upwards [eventually_ge_atTop 2] with T hT
  have hlog : 0 < Real.log (T : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < T))
  rw [powLogExploration_apply, mul_comm ((T : ℝ) ^ γ), ← div_div, div_self hlog.ne']; rfl

private lemma tendsto_ucbF_right_tail {M σ γ : ℝ} {K : ℕ} [NeZero K] (hM : 0 < M) (hσ : 0 < σ)
    (hK : 2 ≤ K) (hγ : γ ∈ Set.Ioc (0 : ℝ) (1 / 2)) (ν : BanditInstance K)
    (hν : ν ∈ SubgaussianClass M σ K) (i : Fin K) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun T : ℕ ↦ (interactionMeasure (ucbFAlgorithm K (powLogExploration γ)) ν T).real
      {h : History K T | fluidPulls ν (powLogExploration γ) T i +
        c * fluidPulls ν (powLogExploration γ) T i < (pullCount i T h : ℝ)}) atTop (𝓝 0) := by
  set f := powLogExploration γ
  obtain ⟨T_min, _, htail⟩ := exists_ucbF_pullCount_tail_bounds_of_fluidGrowth hσ hK
    (hasSubgaussianFluidGrowth_powLogExploration hM hK ⟨hγ.1.le, hγ.2⟩)
  have hn_top := tendsto_fluidPulls_powLog_atTop hM hσ hK ⟨hγ.1.le, hγ.2⟩ ν hν i
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x := (K - 1 : ℝ))).div_atTop (((tendsto_pow_atTop
      (by norm_num : 4 ≠ 0)).comp (hn_top.const_mul_atTop hc)).const_mul_atTop
      (by norm_num : (0 : ℝ) < 4)))
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop T_min, hn_top.eventually_ge_atTop 1,
    (tendsto_log_div_powLog hγ.1).eventually (gt_mem_nhds hc)] with T hT _ hrat
  exact (htail ν hν T hT i).1 (c * fluidPulls ν f T i) (mul_le_mul hrat.le (min_le_left _ _)
    (le_min (fluidPulls_nonneg ν f T i) (secondBestFluidPulls_nonneg ν f T)) hc.le)

private lemma markov_abs_div_sub_one_le {K T : ℕ} (P : Measure (History K T))
    [IsProbabilityMeasure P] (i : Fin K) {ε n : ℝ} (hε : 0 < ε) (hn : 0 < n) :
    P.real {h : History K T | ε ≤ |(pullCount i T h : ℝ) / n - 1|} ≤
      (∫ h, ((pullCount i T h : ℝ) - n) ^ 2 ∂P) / (ε * n) ^ 2 := by
  set E : Set (History K T) := {h | ε ≤ |(pullCount i T h : ℝ) / n - 1|}
  have hE : MeasurableSet E := measurableSet_le measurable_const
    (continuous_abs.measurable.comp
      (((measurable_coe_pullCount i T).div_const n).sub measurable_const))
  have hpt : ∀ h, E.indicator (fun _ ↦ (ε * n) ^ 2) h ≤ ((pullCount i T h : ℝ) - n) ^ 2 :=
    fun h ↦ by
    by_cases hh : h ∈ E
    · rw [Set.indicator_of_mem hh]; have h1 : ε ≤ |(pullCount i T h : ℝ) / n - 1| := hh
      rw [show (pullCount i T h : ℝ) / n - 1 = ((pullCount i T h : ℝ) - n) / n by
        field_simp [hn.ne'], abs_div, abs_of_pos hn, le_div_iff₀ hn] at h1
      exact (pow_le_pow_left₀ (by positivity) h1 2).trans_eq (sq_abs _)
    · rw [Set.indicator_of_notMem hh]; exact sq_nonneg _
  have hint := integral_mono ((integrable_const _).indicator hE)
    ((memLp_pullCount i T P 2).sub (memLp_const n)).integrable_sq hpt
  rw [integral_indicator_const _ hE, smul_eq_mul, mul_comm] at hint
  exact (le_div_iff₀' (sq_pos_of_pos (mul_pos hε hn))).mpr hint

private lemma tendsto_ucbF_samplingStable_half_or_gap_zero {M σ γ : ℝ} {K : ℕ} [NeZero K]
    (hM : 0 < M) (hσ : 0 < σ) (hK : 2 ≤ K) (hγ : γ ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (ν : BanditInstance K) (hν : ν ∈ SubgaussianClass M σ K) (i : Fin K)
    (hcase : γ = 1 / 2 ∨ armGap ν i = 0) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun T : ℕ ↦ (interactionMeasure (ucbFAlgorithm K (powLogExploration γ)) ν T).real
      {h : History K T | ε ≤ |(pullCount i T h : ℝ) /
        fluidPulls ν (powLogExploration γ) T i - 1|}) atTop (𝓝 0) := by
  set f := powLogExploration γ; set B := max (1 : ℝ) ((√(K : ℝ) + 2 * M) ^ 2)
  have hmom := exists_ucbF_second_moment_le_of_fluidGrowth hσ hK
    (hasSubgaussianFluidGrowth_powLogExploration hM hK ⟨hγ.1.le, hγ.2⟩)
  have hn_top := tendsto_fluidPulls_powLog_atTop hM hσ hK ⟨hγ.1.le, hγ.2⟩ ν hν i
  have hrat_ub : ∀ᶠ T : ℕ in atTop, secondBestFluidPulls ν f T / fluidPulls ν f T i ≤ B := by
    filter_upwards [eventually_ge_atTop (max 2 ⌈Real.exp 1⌉₊),
      hn_top.eventually_ge_atTop 1] with T hT hn1
    rcases hcase with rfl | hgap0
    · have hTp : 0 < T := by have := (le_max_left 2 ⌈Real.exp 1⌉₊).trans hT; omega
      have hlogT : 1 ≤ Real.log (T : ℝ) := by
        rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1)
          ((Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 2 ⌈Real.exp 1⌉₊).trans hT))
      have hfT_eq : powLogExploration (1 / 2) T = √(T : ℝ) * Real.log (T : ℝ) := by
        rw [powLogExploration_apply, Real.sqrt_eq_rpow]
      have hfT : 0 < powLogExploration (1 / 2) T := by
        rw [hfT_eq]; exact mul_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hTp)) (by linarith)
      have hlb : √(T : ℝ) / (√(K : ℝ) + 2 * M) ≤ √(fluidPulls ν f T i) := by
        refine le_trans ?_ (div_le_sqrt_fluidPulls_of_subgaussian hν f hTp hfT i)
        rw [div_le_div_iff₀ (by positivity) (by positivity),
          show f T / √(T : ℝ) = Real.log (T : ℝ) from by
            rw [show f = powLogExploration (1 / 2) from rfl, hfT_eq,
              mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hTp)).ne'],
          show f T = √(T : ℝ) * Real.log (T : ℝ) from hfT_eq]
        have h2M : 2 * M ≤ 2 * M * Real.log (T : ℝ) :=
          le_mul_of_one_le_right (by positivity) hlogT
        nlinarith [Real.sqrt_nonneg (T : ℝ), h2M]
      have hsq := pow_le_pow_left₀ (by positivity) hlb 2
      rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg T),
        Real.sq_sqrt (fluidPulls_nonneg ν f T i)] at hsq
      refine ((div_le_iff₀ (by linarith)).mpr
        ((secondBestFluidPulls_le ν f T hfT).trans ?_)).trans (le_max_right _ _)
      rw [div_le_iff₀ (by positivity)] at hsq; linarith
    · rw [secondBestFluidPulls_eq ν f T hK]
      exact ((div_le_one (by linarith)).mpr
        (fluidPulls_le_of_armGap_le ν f T (hgap0.symm ▸ armGap_nonneg ν _))).trans
        (le_max_left _ _)
  have hub : ∀ᶠ T : ℕ in atTop,
      (interactionMeasure (ucbFAlgorithm K f) ν T).real
        {h : History K T | ε ≤ |(pullCount i T h : ℝ) / fluidPulls ν f T i - 1|} ≤
        (2 * (K - 1 : ℝ) ^ 2 * B ^ 2 / ε ^ 2) * (Real.log (T : ℝ) / f T) ^ 2 := by
    filter_upwards [hmom, hn_top.eventually_ge_atTop 1, hrat_ub, eventually_ge_atTop 2]
      with T hmomT hn1 hrat hT2
    set P := interactionMeasure (ucbFAlgorithm K f) ν T; set n := fluidPulls ν f T i
    have hn_pos : 0 < n := by linarith
    have hfT_pos : 0 < f T := by
      rw [show f = powLogExploration γ from rfl, powLogExploration_apply]
      exact mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) γ)
        (Real.log_pos (by exact_mod_cast (by omega : 1 < T)))
    have hK1 : 0 ≤ (K - 1 : ℝ) := sub_nonneg.mpr (Nat.one_le_cast.mpr (by omega))
    have hrat_nn : 0 ≤ Real.log (T : ℝ) / f T :=
      div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr (by omega))) hfT_pos.le
    have h1 : (K - 1 : ℝ) * Real.log (T : ℝ) / f T * secondBestFluidPulls ν f T ≤
        (K - 1 : ℝ) * (Real.log (T : ℝ) / f T) * (B * n) := by
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hn_pos).mp hrat)
        (mul_nonneg hK1 hrat_nn)
    have h1nn : 0 ≤ (K - 1 : ℝ) * Real.log (T : ℝ) / f T * secondBestFluidPulls ν f T := by
      rw [mul_div_assoc]
      exact mul_nonneg (mul_nonneg hK1 hrat_nn) (secondBestFluidPulls_nonneg _ _ _)
    have hmom_bound : ∫ h, ((pullCount i T h : ℝ) - n) ^ 2 ∂P ≤
        2 * (K - 1 : ℝ) ^ 2 * (Real.log (T : ℝ) / f T) ^ 2 * (B * n) ^ 2 :=
      (hmomT ν hν i).1.trans
        ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1nn h1 2) zero_le_two).trans_eq (by ring))
    refine (markov_abs_div_sub_one_le P i hε hn_pos).trans
      ((div_le_div_of_nonneg_right hmom_bound (sq_nonneg _)).trans_eq ?_)
    rw [div_pow, mul_pow, mul_pow]; field_simp [hε.ne', hn_pos.ne', hfT_pos.ne']
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by dsimp [f]; simpa using ((tendsto_log_div_powLog hγ.1).pow 2).const_mul _)
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) hub

private def pullsSince {K : ℕ} (k : Fin K) (t_lo : ℕ) : (t : ℕ) → History K t → ℕ
  | 0, _ => 0
  | t + 1, ((h, a), _) => pullsSince k t_lo t h + if t_lo ≤ t ∧ a = k then 1 else 0

private lemma pullsSince_le_pullCount {K : ℕ} (k : Fin K) (t_lo : ℕ) :
    (t : ℕ) → (h : History K t) → pullsSince k t_lo t h ≤ pullCount k t h
  | 0, _ => le_rfl
  | t + 1, ((h, a), _) => by
    simp only [pullsSince, pullCount_succ]; have := pullsSince_le_pullCount k t_lo t h
    split_ifs <;> omega

private lemma sum_pullsSince {K : ℕ} (t_lo : ℕ) :
    (t : ℕ) → (h : History K t) → ∑ k : Fin K, pullsSince k t_lo t h = t - t_lo
  | 0, _ => by simp [pullsSince]
  | t + 1, ((h, a), _) => by
    simp only [pullsSince, Finset.sum_add_distrib, sum_pullsSince t_lo t h]
    have h1 : ∑ k : Fin K, (if t_lo ≤ t ∧ a = k then 1 else 0) = if t_lo ≤ t then 1 else 0 := by
      split_ifs with hle <;> simp [hle]
    rw [h1]; split_ifs <;> omega

private lemma exists_ucbStoppedDiff_of_pullsSince {K : ℕ} (ν : BanditInstance K) (f : ℕ → ℝ)
    (k i : Fin K) {t_lo : ℕ} (ht_lo : K ≤ t_lo) :
    ∀ (t : ℕ) (h : History K t), IsUCBTrajectory f t h → 1 ≤ pullsSince k t_lo t h →
      ∃ s ∈ Finset.Ico t_lo t, ∃ m_k ∈ Finset.Icc (pullsSince k t_lo t h - 1) t,
        ∃ m_i ∈ Finset.Icc 1 (pullCount i t h), m_k ≤ pullCount k t h ∧ 1 ≤ m_k ∧
          f (s + 1) * (1 / √(m_i : ℝ) - 1 / √(m_k : ℝ)) + (armMean ν i - armMean ν k) ≤
            ucbStoppedDiff ν k i m_k m_i t h
  | 0, _, _, hpos => by simp [pullsSince] at hpos
  | t + 1, ((h, a), r), htraj, hpos => by
    obtain ⟨hh, ha⟩ := (isUCBTrajectory_succ f t h a r).mp htraj
    by_cases hlast : t_lo ≤ t ∧ a = k
    · have hKt : K ≤ t := ht_lo.trans hlast.1
      set m_k := pullCount k t h; set m_i := pullCount i t h
      have hmk_pos : 1 ≤ m_k := one_le_pullCount_of_isUCBTrajectory f hKt hh k
      have hmi_pos : 1 ≤ m_i := one_le_pullCount_of_isUCBTrajectory f hKt hh i
      refine ⟨t, Finset.mem_Ico.mpr ⟨hlast.1, Nat.lt_succ_self t⟩, m_k,
        Finset.mem_Icc.mpr ⟨by simpa [pullsSince, hlast] using pullsSince_le_pullCount k t_lo t h,
          (pullCount_le k t h).trans (Nat.le_succ t)⟩,
        m_i, Finset.mem_Icc.mpr ⟨hmi_pos, by simp [pullCount_succ, m_i]⟩,
        by simp [pullCount_succ, m_k], hmk_pos, ?_⟩
      have hucb := (mem_ucbActiveSet_of_ge f hKt h k).mp (hlast.2 ▸ ha) i
      rw [ucbIndex_def, ucbIndex_def] at hucb
      rw [ucbStoppedDiff_def, stoppedRewardSum_succ_of_le _ k m_k t h a r le_rfl,
        stoppedRewardSum_succ_of_le _ i m_i t h a r le_rfl,
        stoppedRewardSum_div_eq_empiricalMean_sub _ k hmk_pos t h rfl,
        stoppedRewardSum_div_eq_empiricalMean_sub _ i hmi_pos t h rfl]
      linarith [show f (t + 1) * (1 / √(m_i : ℝ) - 1 / √(m_k : ℝ)) =
        f (t + 1) / √(m_i : ℝ) - f (t + 1) / √(m_k : ℝ) by ring]
    · have hps_eq : pullsSince k t_lo (t + 1) ((h, a), r) = pullsSince k t_lo t h := by
        simp [pullsSince, hlast]
      rw [hps_eq] at hpos ⊢
      obtain ⟨s, hs, m_k, hmk, m_i, hmi, hmk_le, hmk1, hdiff⟩ :=
        exists_ucbStoppedDiff_of_pullsSince ν f k i ht_lo t h hh hpos
      refine ⟨s, Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hs).1,
          (Finset.mem_Ico.mp hs).2.trans (Nat.lt_succ_self t)⟩,
        m_k, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hmk).1, (Finset.mem_Icc.mp hmk).2.trans
          (Nat.le_succ t)⟩, m_i, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hmi).1,
          (Finset.mem_Icc.mp hmi).2.trans (by simp [pullCount_succ])⟩,
        hmk_le.trans (by simp [pullCount_succ]), hmk1, ?_⟩
      rw [ucbStoppedDiff_def] at hdiff ⊢
      rwa [stoppedRewardSum_succ_of_le _ k m_k t h a r hmk_le,
        stoppedRewardSum_succ_of_le _ i m_i t h a r (Finset.mem_Icc.mp hmi).2]

private lemma measureReal_biUnion_finset_le {α ι : Type*} [MeasurableSpace α] (P : Measure α)
    (s : Finset ι) (E : ι → Set α) : P.real (⋃ i ∈ s, E i) ≤ ∑ i ∈ s, P.real (E i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (measureReal_union_le _ _).trans (add_le_add_right ih _)

private lemma fluidPulls_le_div_armGap_sq {K : ℕ} (ν : BanditInstance K) (f : ℕ → ℝ) (T : ℕ)
    {k : Fin K} (hk : 0 < armGap ν k) (hfT : 0 ≤ f T) :
    fluidPulls ν f T k ≤ (f T / armGap ν k) ^ 2 := by
  have hu := fluidScale_nonneg ν f T
  have hsqrt : √(fluidPulls ν f T k) ≤ f T / armGap ν k := by
    rw [sqrt_fluidPulls ν f T k hfT, div_le_div_iff₀ (by positivity) hk]; nlinarith
  exact (Real.sq_sqrt (fluidPulls_nonneg ν f T k)).symm.trans_le
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2)

private lemma ucbF_powLog_subopt_fluidSum_tendsto {γ : ℝ} {K : ℕ}
    (hγ : γ ∈ Set.Ioo (0 : ℝ) (1 / 2)) (ν : BanditInstance K) :
    Tendsto (fun T : ℕ ↦ ∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ armGap ν k ≠ 0),
      2 * fluidPulls ν (powLogExploration γ) T k / (T : ℝ)) atTop (𝓝 0) := by
  let S_sub : Finset (Fin K) := Finset.univ.filter (fun k ↦ armGap ν k ≠ 0)
  have hterm0 : ∀ k ∈ S_sub, Tendsto (fun T : ℕ ↦
      2 * (powLogExploration γ T / armGap ν k) ^ 2 / (T : ℝ)) atTop (𝓝 0) := fun k _ ↦ by
    have h0 : Tendsto (fun T : ℕ ↦ (2 / (armGap ν k) ^ 2) *
        (Real.log (T : ℝ) / (T : ℝ) ^ ((1 - 2 * γ) / 2)) ^ 2) atTop (𝓝 0) := by
      simpa using ((tendsto_log_div_rpow (by linarith [hγ.2] :
        0 < (1 - 2 * γ) / 2)).pow 2).const_mul (2 / (armGap ν k) ^ 2)
    refine h0.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with T hT1
    have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT1
    have hpow : ((T : ℝ) ^ γ) ^ 2 / (T : ℝ) = 1 / ((T : ℝ) ^ ((1 - 2 * γ) / 2)) ^ 2 := by
      rw [← Real.rpow_natCast ((T : ℝ) ^ γ) 2, ← Real.rpow_mul hT_pos.le,
        ← Real.rpow_natCast ((T : ℝ) ^ ((1 - 2 * γ) / 2)) 2, ← Real.rpow_mul hT_pos.le,
        one_div, ← Real.rpow_neg hT_pos.le, ← Real.rpow_sub_one hT_pos.ne']; congr 1; ring
    rw [div_pow, powLogExploration_apply, div_pow, mul_pow,
      show (Real.log (T : ℝ)) ^ 2 / ((T : ℝ) ^ ((1 - 2 * γ) / 2)) ^ 2 =
        (Real.log (T : ℝ)) ^ 2 * (1 / ((T : ℝ) ^ ((1 - 2 * γ) / 2)) ^ 2) by ring, ← hpow]
    ring
  have hsum : Tendsto (fun T : ℕ ↦ ∑ k ∈ S_sub,
      2 * (powLogExploration γ T / armGap ν k) ^ 2 / (T : ℝ)) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum S_sub fun k hk ↦ hterm0 k hk
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Filter.Eventually.of_forall fun T ↦ Finset.sum_nonneg fun k _ ↦
      div_nonneg (mul_nonneg (by norm_num) (fluidPulls_nonneg ν _ T k)) (Nat.cast_nonneg T)) ?_
  filter_upwards [eventually_ge_atTop 2] with T hT2
  have hfT_nn : 0 ≤ powLogExploration γ T := by
    rw [powLogExploration_apply]; exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg T) _)
      (Real.log_nonneg (Nat.one_le_cast.mpr (by omega)))
  exact Finset.sum_le_sum fun k hk ↦ div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (fluidPulls_le_div_armGap_sq ν _ T
      (lt_of_le_of_ne (armGap_nonneg ν k) (Finset.mem_filter.mp hk).2.symm) hfT_nn)
      (by norm_num)) (Nat.cast_nonneg T)

private lemma ucbF_powLog_left_traj_implies_ucbDiff {K : ℕ} [NeZero K]
    {γ ε' q δ c₂ r_thr M_opt : ℝ} {T : ℕ} (ν : BanditInstance K) (i : Fin K)
    (hγ : 0 ≤ γ) (hε' : 0 < ε') (hε'_le : ε' ≤ 1 / 2) (hq_pos : 0 < q) (hq_lt1 : q < 1)
    (hδ_eq : δ = 1 - q) (hc₂_pos : 0 < c₂) (hΔi : 0 < armGap ν i) (hK : 2 ≤ K)
    (hKq : (K : ℝ) ≤ q * (T : ℝ)) (hKd : 16 * (K : ℝ) ≤ δ * (T : ℝ))
    (hMopt : M_opt = (δ / (8 * (K : ℝ))) * (T : ℝ))
    (hrthr : r_thr ≤ 1 + Real.log q / Real.log (T : ℝ))
    (hqr_eq : q ^ γ * r_thr = √(1 - ε') + c₂ / 2)
    (hmk_f : powLogExploration γ T / √M_opt ≤ (c₂ / 4) * armGap ν i)
    (hsub_sum : ∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ armGap ν k ≠ 0),
      2 * fluidPulls ν (powLogExploration γ) T k ≤ (δ / 2) * (T : ℝ))
    {h : History K T}
    (hh : (pullCount i T h : ℝ) ≤ (1 - ε') * fluidPulls ν (powLogExploration γ) T i)
    (htraj : IsUCBTrajectory (powLogExploration γ) T h)
    (hbad_sub : ∀ k ∈ Finset.univ.filter (fun k : Fin K ↦ armGap ν k ≠ 0),
      (pullCount k T h : ℝ) ≤ 2 * fluidPulls ν (powLogExploration γ) T k) :
    ∃ k ∈ Finset.univ.filter (fun k : Fin K ↦ armGap ν k = 0),
      ∃ m_k ∈ Finset.Icc ⌈M_opt⌉₊ T, ∃ m_i ∈ Finset.Icc 1 T,
        (c₂ / 4) * powLogExploration γ T / √(m_i : ℝ) ≤ ucbStoppedDiff ν k i m_k m_i T h := by
  let S_opt : Finset (Fin K) := Finset.univ.filter (fun k ↦ armGap ν k = 0)
  let S_sub : Finset (Fin K) := Finset.univ.filter (fun k ↦ armGap ν k ≠ 0)
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have h2K : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have h1q : 1 ≤ q * (T : ℝ) := by linarith
  have h2T : 2 ≤ T := by
    exact_mod_cast (by nlinarith [show (0 : ℝ) ≤ T from Nat.cast_nonneg T] : (2 : ℝ) < T).le
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hlogT : 0 < Real.log (T : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < T))
  have hfT_pos : 0 < powLogExploration γ T := by
    rw [powLogExploration_apply]; exact mul_pos (Real.rpow_pos_of_pos hT_pos γ) hlogT
  set t_lo := ⌈q * (T : ℝ)⌉₊
  have htlo_K : K ≤ t_lo := Nat.cast_le.mp (hKq.trans (Nat.le_ceil _))
  have htlo_lt : (t_lo : ℝ) < q * (T : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hδ_pos : 0 < δ := (sub_pos.mpr hq_lt1).trans_eq hδ_eq.symm
  have hδ_T : q * (T : ℝ) = (1 - δ) * (T : ℝ) := by rw [hδ_eq]; ring
  have htlo_leT : t_lo ≤ T := (Nat.cast_lt.mp (by linarith : (t_lo : ℝ) < T)).le
  have hMopt_ge2 : 2 ≤ M_opt := by
    rw [hMopt, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
  have hsub_pulls : ∑ k ∈ S_sub, (pullsSince k t_lo T h : ℝ) ≤ (δ / 2) * T :=
    (Finset.sum_le_sum fun k _ ↦ Nat.cast_le.mpr (pullsSince_le_pullCount k t_lo T h)).trans
      ((Finset.sum_le_sum fun k hk ↦ hbad_sub k hk).trans hsub_sum)
  have htot_pulls : ∑ k : Fin K, (pullsSince k t_lo T h : ℝ) = (T : ℝ) - t_lo := by
    have h1 : (∑ k : Fin K, (pullsSince k t_lo T h : ℝ)) = ((T - t_lo : ℕ) : ℝ) := by
      exact_mod_cast sum_pullsSince (K := K) t_lo T h
    rwa [Nat.cast_sub htlo_leT] at h1
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun k ↦ armGap ν k = 0)
    (fun k ↦ (pullsSince k t_lo T h : ℝ))
  have hopt_sum : (δ / 4) * T ≤ ∑ k ∈ S_opt, (pullsSince k t_lo T h : ℝ) := by
    have : (1 - δ) * (T : ℝ) = T - δ * T := by ring
    linarith
  have hex_k : ∃ k ∈ S_opt, 2 * M_opt ≤ (pullsSince k t_lo T h : ℝ) := by
    by_contra! hlt; obtain ⟨k₀, hk₀⟩ := exists_armGap_eq_zero ν
    have hsum_lt := Finset.sum_lt_sum_of_nonempty
      ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ k₀, hk₀⟩⟩ hlt
    have hcard : (S_opt.card : ℝ) ≤ K := by
      exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_fin K)
    have h2M : (K : ℝ) * (2 * M_opt) = (δ / 4) * T := by
      rw [hMopt]; field_simp [hK_pos.ne']; ring
    rw [Finset.sum_const, nsmul_eq_mul] at hsum_lt; nlinarith
  obtain ⟨k, hk_opt, hk_pulls⟩ := hex_k
  have hps_pos : 1 ≤ pullsSince k t_lo T h :=
    by exact_mod_cast (by linarith : (1 : ℝ) ≤ (pullsSince k t_lo T h : ℝ))
  obtain ⟨s, hs, m_k, hmk, m_i, hmi, _, _, hdiff⟩ :=
    exists_ucbStoppedDiff_of_pullsSince ν (powLogExploration γ) k i htlo_K T h htraj hps_pos
  have hmk_ge : M_opt ≤ m_k := by
    have h1 : ((pullsSince k t_lo T h - 1 : ℕ) : ℝ) ≤ m_k :=
      Nat.cast_le.mpr (Finset.mem_Icc.mp hmk).1
    rw [Nat.cast_sub hps_pos, Nat.cast_one] at h1; linarith
  refine ⟨k, hk_opt, m_k, Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr hmk_ge,
    (Finset.mem_Icc.mp hmk).2⟩, m_i, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hmi).1,
    (Finset.mem_Icc.mp hmi).2.trans (pullCount_le i T h)⟩, ?_⟩
  have hmi_pos : (0 : ℝ) < m_i := Nat.cast_pos.mpr (Finset.mem_Icc.mp hmi).1
  have hs1_leT : ((s + 1 : ℕ) : ℝ) ≤ T := by exact_mod_cast (Finset.mem_Ico.mp hs).2
  have hqT_le_s1 : q * (T : ℝ) ≤ ((s + 1 : ℕ) : ℝ) := by
    have : (t_lo : ℝ) ≤ s := by exact_mod_cast (Finset.mem_Ico.mp hs).1
    have : q * (T : ℝ) ≤ t_lo := Nat.le_ceil _
    push_cast; linarith
  have hfs_le : powLogExploration γ (s + 1) ≤ powLogExploration γ T := by
    rw [powLogExploration_apply, powLogExploration_apply]
    exact mul_le_mul (Real.rpow_le_rpow (by linarith) hs1_leT hγ)
      (Real.log_le_log (by linarith) hs1_leT) (Real.log_nonneg (h1q.trans hqT_le_s1))
      (Real.rpow_nonneg hT_pos.le _)
  have hfs_ge : (√(1 - ε') + c₂ / 2) * powLogExploration γ T ≤ powLogExploration γ (s + 1) := by
    have heq_qt : (q * (T : ℝ)) ^ γ * Real.log (q * T) =
        q ^ γ * (1 + Real.log q / Real.log T) * powLogExploration γ T := by
      rw [Real.mul_rpow hq_pos.le hT_pos.le, Real.log_mul hq_pos.ne' hT_pos.ne',
        powLogExploration_apply]; field_simp [hlogT.ne']; ring
    have hthr := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hrthr (Real.rpow_nonneg hq_pos.le γ)) hfT_pos.le
    rw [hqr_eq, ← heq_qt] at hthr; rw [powLogExploration_apply γ (s + 1)]
    exact hthr.trans (mul_le_mul (Real.rpow_le_rpow (by positivity) hqT_le_s1 hγ)
      (Real.log_le_log (by positivity) hqT_le_s1) (Real.log_nonneg h1q) (by positivity))
  have hsqrt_mi : √(m_i : ℝ) ≤ √(1 - ε') * (powLogExploration γ T / armGap ν i) :=
    (Real.sqrt_le_sqrt ((Nat.cast_le.mpr (Finset.mem_Icc.mp hmi).2).trans hh)).trans
      ((Real.sqrt_mul (by linarith) _).le.trans (mul_le_mul_of_nonneg_left
        ((Real.sqrt_le_sqrt (fluidPulls_le_div_armGap_sq ν _ T hΔi hfT_pos.le)).trans_eq
          (Real.sqrt_sq (div_nonneg hfT_pos.le hΔi.le))) (Real.sqrt_nonneg _)))
  have hΔ_le : armGap ν i ≤ √(1 - ε') * (powLogExploration γ T / √(m_i : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left hsqrt_mi hΔi.le
    rw [mul_left_comm, mul_div_cancel₀ _ hΔi.ne'] at h1
    rwa [← mul_div_assoc, le_div_iff₀ (Real.sqrt_pos.mpr hmi_pos)]
  have hfs_mk : powLogExploration γ (s + 1) / √(m_k : ℝ) ≤
      (c₂ / 4) * (powLogExploration γ T / √(m_i : ℝ)) :=
    ((div_le_div_of_nonneg_right hfs_le (Real.sqrt_nonneg _)).trans
      (div_le_div_of_nonneg_left hfT_pos.le (Real.sqrt_pos.mpr (by linarith))
        (Real.sqrt_le_sqrt hmk_ge))).trans (hmk_f.trans (mul_le_mul_of_nonneg_left
      (hΔ_le.trans (mul_le_of_le_one_left (div_nonneg hfT_pos.le (Real.sqrt_nonneg _))
        (Real.sqrt_le_one.mpr (by linarith)))) (by positivity)))
  have hdiv_mi : (√(1 - ε') + c₂ / 2) * (powLogExploration γ T / √(m_i : ℝ)) ≤
      powLogExploration γ (s + 1) / √(m_i : ℝ) := by
    rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hfs_ge (Real.sqrt_nonneg _)
  have hmean : armMean ν i - armMean ν k = -armGap ν i := by
    have hk0 : armGap ν k = 0 := (Finset.mem_filter.mp hk_opt).2
    rw [armGap_def] at hk0 ⊢; linarith
  refine le_trans ?_ hdiff; rw [hmean, mul_div_assoc]
  have h1 : (√(1 - ε') + c₂ / 2) * (powLogExploration γ T / √(m_i : ℝ)) =
      √(1 - ε') * (powLogExploration γ T / √(m_i : ℝ)) +
        2 * ((c₂ / 4) * (powLogExploration γ T / √(m_i : ℝ))) := by ring
  have h2 : powLogExploration γ (s + 1) * (1 / √(m_i : ℝ) - 1 / √(m_k : ℝ)) =
      powLogExploration γ (s + 1) / √(m_i : ℝ) - powLogExploration γ (s + 1) / √(m_k : ℝ) := by
    ring
  linarith

private lemma ucbF_powLog_left_stoppedDiff_term_le {M σ γ c₂ δ C_exp M_opt : ℝ} {K T : ℕ}
    [NeZero K] {ν : BanditInstance K} (hν : ν ∈ SubgaussianClass M σ K) (hσ : 0 < σ)
    (hK : 2 ≤ K) (hγ0 : 0 ≤ γ) (hc₂ : 0 < c₂) (hδ : 0 < δ)
    (hC_eq : C_exp = (c₂ / 4) ^ 2 / (2 * σ ^ 2 * (1 + 8 * (K : ℝ) / δ)))
    (hMopt_eq : M_opt = (δ / (8 * (K : ℝ))) * (T : ℝ)) (hMopt_pos : 0 < M_opt)
    (hT2 : 2 ≤ T) (hlog_C : 4 ≤ C_exp * Real.log (T : ℝ))
    {k i : Fin K} (hkne : k ≠ i) {m_k m_i : ℕ} (hmk : m_k ∈ Finset.Icc ⌈M_opt⌉₊ T)
    (hmi : m_i ∈ Finset.Icc 1 T) :
    (interactionMeasure (ucbFAlgorithm K (powLogExploration γ)) ν T).real
      {h : History K T | (c₂ / 4) * powLogExploration γ T / √(m_i : ℝ) ≤
        ucbStoppedDiff ν k i m_k m_i T h} ≤ 1 / (T : ℝ) ^ 4 := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hlogT : 0 < Real.log (T : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < T))
  have hmk_ge : M_opt ≤ m_k :=
    (Nat.le_ceil M_opt).trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hmk).1)
  have hmk_pos : 0 < m_k := Nat.cast_pos.mp (lt_of_lt_of_le hMopt_pos hmk_ge)
  have hmi_pos_nat : 0 < m_i := (Finset.mem_Icc.mp hmi).1
  have hmi_pos : (0 : ℝ) < m_i := Nat.cast_pos.mpr hmi_pos_nat
  have hmi_leT : (m_i : ℝ) ≤ T := Nat.cast_le.mpr (Finset.mem_Icc.mp hmi).2
  set x := (c₂ / 4) * powLogExploration γ T / √(m_i : ℝ)
  have hpow_nn : 0 ≤ powLogExploration γ T := by
    rw [powLogExploration_apply]; exact mul_nonneg (Real.rpow_nonneg hT_pos.le _) hlogT.le
  refine (measureReal_ucbStoppedDiff_ge_le (ucbFAlgorithm K _) hν hkne hmk_pos hmi_pos_nat T
    (by positivity : 0 ≤ x)).trans ?_
  have hvar_ub : 1 / (m_k : ℝ) + 1 / m_i ≤ (1 + 8 * (K : ℝ) / δ) / m_i := by
    have h2 : 1 / (m_k : ℝ) ≤ (8 * (K : ℝ) / δ) / m_i := by
      rw [div_le_div_iff₀ (Nat.cast_pos.mpr hmk_pos) hmi_pos, one_mul]
      calc (m_i : ℝ) = (8 * (K : ℝ) / δ) * (δ / (8 * (K : ℝ)) * m_i) := by
            field_simp [hδ.ne', hK_pos.ne']
        _ ≤ (8 * (K : ℝ) / δ) * m_k := mul_le_mul_of_nonneg_left
            ((mul_le_mul_of_nonneg_left hmi_leT (by positivity)).trans (hMopt_eq ▸ hmk_ge))
            (by positivity)
    linarith [show (1 + 8 * (K : ℝ) / δ) / m_i = 1 / m_i + (8 * (K : ℝ) / δ) / m_i by ring]
  have hf_ge : Real.log (T : ℝ) ≤ powLogExploration γ T := by
    rw [powLogExploration_apply]
    exact le_mul_of_one_le_left hlogT.le (Real.one_le_rpow (Nat.one_le_cast.mpr (by omega)) hγ0)
  have h1 : C_exp * (powLogExploration γ T) ^ 2 =
      x ^ 2 / (2 * σ ^ 2 * ((1 + 8 * (K : ℝ) / δ) / m_i)) := by
    have hne : 1 + 8 * (K : ℝ) / δ ≠ 0 := by positivity
    dsimp [x]; rw [hC_eq, div_pow, div_pow, mul_pow, Real.sq_sqrt hmi_pos.le]
    field_simp [hσ.ne', hmi_pos.ne', hδ.ne', hne]
  have h2 : x ^ 2 / (2 * σ ^ 2 * ((1 + 8 * (K : ℝ) / δ) / m_i)) ≤
      x ^ 2 / (2 * σ ^ 2 * (1 / (m_k : ℝ) + 1 / m_i)) :=
    div_le_div_of_nonneg_left (sq_nonneg x) (by positivity)
      (mul_le_mul_of_nonneg_left hvar_ub (by positivity))
  have h3 : ((4 : ℕ) : ℝ) * Real.log (T : ℝ) ≤ C_exp * (powLogExploration γ T) ^ 2 :=
    ((show ((4 : ℕ) : ℝ) * Real.log (T : ℝ) = 4 * Real.log T by norm_num).le.trans
      (mul_le_mul_of_nonneg_right hlog_C hlogT.le)).trans
      (((by ring : C_exp * Real.log T * Real.log T = C_exp * (Real.log T) ^ 2).le).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlogT.le hf_ge 2)
          (by rw [hC_eq]; positivity)))
  refine (Real.exp_le_exp.mpr ?_).trans_eq
    (by rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hT_pos, one_div])
  rw [neg_div]; exact neg_le_neg (h3.trans (h1.le.trans h2))

private lemma tendsto_ucbF_left_tail_subopt {M σ γ : ℝ} {K : ℕ} [NeZero K] (hM : 0 < M)
    (hσ : 0 < σ) (hK : 2 ≤ K) (hγ : γ ∈ Set.Ioo (0 : ℝ) (1 / 2)) (ν : BanditInstance K)
    (hν : ν ∈ SubgaussianClass M σ K) (i : Fin K) (hΔi : 0 < armGap ν i)
    {ε' : ℝ} (hε' : 0 < ε') (hε'_le : ε' ≤ 1 / 2) :
    Tendsto (fun T : ℕ ↦ (interactionMeasure (ucbFAlgorithm K (powLogExploration γ)) ν T).real
      {h : History K T | (pullCount i T h : ℝ) ≤ (1 - ε') *
        fluidPulls ν (powLogExploration γ) T i}) atTop (𝓝 0) := by
  set f := powLogExploration γ; have hγ0 : 0 < γ := hγ.1
  set q := (1 - ε' / 2) ^ (1 / (2 * γ)); set δ := 1 - q
  have h1e : 0 < 1 - ε' / 2 := by linarith
  have hq_pos : 0 < q := Real.rpow_pos_of_pos h1e _
  have hq_lt1 : q < 1 :=
    Real.rpow_lt_one h1e.le (by linarith) (div_pos zero_lt_one (mul_pos two_pos hγ0))
  have hδ_pos : 0 < δ := sub_pos.mpr hq_lt1
  have hq_pow : q ^ γ = √(1 - ε' / 2) := by
    dsimp [q]; rw [← Real.rpow_mul h1e.le, Real.sqrt_eq_rpow]; congr 1; field_simp [hγ0.ne']
  set c₂ := √(1 - ε' / 2) - √(1 - ε')
  have hc₂ : 0 < c₂ := sub_pos.mpr (Real.sqrt_lt_sqrt (by linarith) (by linarith))
  set r_thr := (√(1 - ε') + c₂ / 2) / √(1 - ε' / 2)
  have hr_thr_lt1 : r_thr < 1 := by
    rw [div_lt_one (Real.sqrt_pos.mpr h1e)]; dsimp [c₂]; linarith
  have hqr_eq : q ^ γ * r_thr = √(1 - ε') + c₂ / 2 := by
    rw [hq_pow]; exact mul_div_cancel₀ _ (Real.sqrt_pos.mpr h1e).ne'
  set C_exp := (c₂ / 4) ^ 2 / (2 * σ ^ 2 * (1 + 8 * (K : ℝ) / δ))
  let S_opt : Finset (Fin K) := Finset.univ.filter (fun k ↦ armGap ν k = 0)
  let S_sub : Finset (Fin K) := Finset.univ.filter (fun k ↦ armGap ν k ≠ 0)
  have hev_sub : ∀ᶠ T : ℕ in atTop, ∑ k ∈ S_sub, 2 * fluidPulls ν f T k ≤ (δ / 2) * T := by
    filter_upwards [(ucbF_powLog_subopt_fluidSum_tendsto hγ ν).eventually
      (gt_mem_nhds (half_pos hδ_pos)), eventually_ge_atTop 1] with T hlt hT1
    rw [← Finset.sum_div, div_lt_iff₀ (Nat.cast_pos.mpr hT1)] at hlt; exact hlt.le
  have hev_rthr : ∀ᶠ T : ℕ in atTop, r_thr ≤ 1 + Real.log q / Real.log (T : ℝ) :=
    ((by simpa using tendsto_const_nhds.add ((tendsto_const_nhds (x := Real.log q)).div_atTop
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)) :
      Tendsto (fun T : ℕ ↦ 1 + Real.log q / Real.log (T : ℝ)) atTop (𝓝 1)).eventually
      (lt_mem_nhds hr_thr_lt1)).mono fun _ h ↦ h.le
  have hev_mk : ∀ᶠ T : ℕ in atTop,
      f T / √((δ / (8 * (K : ℝ))) * T) ≤ (c₂ / 4) * armGap ν i := by
    have hlim : Tendsto (fun T : ℕ ↦ (1 / √(δ / (8 * (K : ℝ)))) *
        (Real.log (T : ℝ) / (T : ℝ) ^ (1 / 2 - γ))) atTop (𝓝 0) := by
      simpa using (tendsto_log_div_rpow (by linarith [hγ.2] : 0 < 1 / 2 - γ)).const_mul _
    filter_upwards [hlim.eventually (gt_mem_nhds
      (mul_pos (div_pos hc₂ (by norm_num : (0 : ℝ) < 4)) hΔi)),
      eventually_ge_atTop 1] with T hlt hT1
    have hTp : (0 : ℝ) < T := Nat.cast_pos.mpr hT1
    have hrpow : (T : ℝ) ^ γ / (T : ℝ) ^ (1 / 2 : ℝ) = ((T : ℝ) ^ (1 / 2 - γ))⁻¹ := by
      rw [← Real.rpow_sub hTp, ← Real.rpow_neg hTp.le]; congr 1; ring
    have heq : f T / √(δ / (8 * (K : ℝ)) * T) =
        (1 / √(δ / (8 * (K : ℝ)))) * (Real.log T / (T : ℝ) ^ (1 / 2 - γ)) := by
      rw [show f T = (T : ℝ) ^ γ * Real.log T from powLogExploration_apply γ T,
        Real.sqrt_mul (by positivity : 0 ≤ δ / (8 * (K : ℝ))), Real.sqrt_eq_rpow (T : ℝ),
        show (T : ℝ) ^ γ * Real.log T / (√(δ / (8 * (K : ℝ))) * (T : ℝ) ^ (1 / 2 : ℝ)) =
          (1 / √(δ / (8 * (K : ℝ)))) * Real.log T * ((T : ℝ) ^ γ / (T : ℝ) ^ (1 / 2 : ℝ)) by
          ring, hrpow]; ring
    exact heq.le.trans hlt.le
  have hev_log_C : ∀ᶠ T : ℕ in atTop, 4 ≤ C_exp * Real.log (T : ℝ) :=
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
      (4 / C_exp)).mono fun _ hT ↦ (div_le_iff₀' (by positivity : 0 < C_exp)).mp hT
  have hev_geom : ∀ᶠ T : ℕ in atTop,
      2 ≤ T ∧ (K : ℝ) ≤ q * T ∧ 16 * (K : ℝ) ≤ δ * T := by
    filter_upwards [eventually_ge_atTop 2,
      tendsto_natCast_atTop_atTop.eventually_ge_atTop ((K : ℝ) / q),
      tendsto_natCast_atTop_atTop.eventually_ge_atTop (16 * (K : ℝ) / δ)] with T h2 hKq hKd
    exact ⟨h2, (div_le_iff₀' hq_pos).mp hKq, (div_le_iff₀' hδ_pos).mp hKd⟩
  let tailErr : ℕ → ℝ := fun T ↦ (∑ k ∈ S_sub, (interactionMeasure (ucbFAlgorithm K f) ν T).real
    {h : History K T | fluidPulls ν f T k + 1 * fluidPulls ν f T k < (pullCount k T h : ℝ)}) +
    (K : ℝ) / (T : ℝ) ^ 2
  have htail0 : Tendsto tailErr atTop (𝓝 0) := by
    have hsum0 : Tendsto (fun T : ℕ ↦ ∑ k ∈ S_sub,
        (interactionMeasure (ucbFAlgorithm K f) ν T).real
          {h : History K T | fluidPulls ν f T k + 1 * fluidPulls ν f T k <
            (pullCount k T h : ℝ)}) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum S_sub fun k _ ↦
        tendsto_ucbF_right_tail hM hσ hK ⟨hγ0, hγ.2.le⟩ ν hν k zero_lt_one
    simpa [tailErr] using hsum0.add ((tendsto_const_nhds (x := (K : ℝ))).div_atTop
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htail0
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) ?_
  filter_upwards [hev_geom, hev_sub, hev_rthr, hev_mk, hev_log_C]
    with T ⟨hT2, hKq, hKd⟩ hsub_sum hrthr hmk_f hlog_C
  set P := interactionMeasure (ucbFAlgorithm K f) ν T
  have hTp : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  set M_opt := (δ / (8 * (K : ℝ))) * T; have hMopt_pos : 0 < M_opt := by positivity
  have hsub : {h : History K T | (pullCount i T h : ℝ) ≤ (1 - ε') * fluidPulls ν f T i} ⊆
      {h : History K T | ¬ IsUCBTrajectory f T h} ∪
      (⋃ k ∈ S_sub, {h : History K T | fluidPulls ν f T k + 1 * fluidPulls ν f T k <
        (pullCount k T h : ℝ)}) ∪
      (⋃ k ∈ S_opt, ⋃ m_k ∈ Finset.Icc ⌈M_opt⌉₊ T, ⋃ m_i ∈ Finset.Icc 1 T,
        {h : History K T | (c₂ / 4) * f T / √(m_i : ℝ) ≤ ucbStoppedDiff ν k i m_k m_i T h}) := by
    intro h hh; by_cases htraj : IsUCBTrajectory f T h
    · by_cases hbad : ∃ k ∈ S_sub,
          fluidPulls ν f T k + 1 * fluidPulls ν f T k < (pullCount k T h : ℝ)
      · obtain ⟨k, hk, hgt⟩ := hbad; exact Or.inl (Or.inr (Set.mem_biUnion hk hgt))
      · right; push Not at hbad
        obtain ⟨k, hk, m_k, hmk, m_i, hmi, hdiff⟩ :=
          ucbF_powLog_left_traj_implies_ucbDiff ν i hγ0.le hε' hε'_le hq_pos hq_lt1 rfl hc₂
            hΔi hK hKq hKd rfl hrthr hqr_eq hmk_f hsub_sum hh htraj
            (fun k hk ↦ by linarith [hbad k hk])
        exact Set.mem_biUnion hk (Set.mem_biUnion hmk (Set.mem_biUnion hmi hdiff))
    · exact Or.inl (Or.inl htraj)
  have hnull : P.real {h : History K T | ¬ IsUCBTrajectory f T h} = 0 := by
    simp [Measure.real, P, interactionMeasure_def, measure_compl_isUCBTrajectory_eq_zero]
  have htriple : P.real (⋃ k ∈ S_opt, ⋃ m_k ∈ Finset.Icc ⌈M_opt⌉₊ T, ⋃ m_i ∈ Finset.Icc 1 T,
      {h | (c₂ / 4) * f T / √(m_i : ℝ) ≤ ucbStoppedDiff ν k i m_k m_i T h}) ≤
      (K : ℝ) / (T : ℝ) ^ 2 := by
    have hc1 : (S_opt.card : ℝ) ≤ K := by
      exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_fin K)
    have hc2 : ((Finset.Icc ⌈M_opt⌉₊ T).card : ℝ) ≤ T := by
      have hcard : (Finset.Icc ⌈M_opt⌉₊ T).card ≤ (Finset.Icc 1 T).card :=
        Finset.card_le_card
          (Finset.Icc_subset_Icc_left (Nat.succ_le_of_lt (Nat.ceil_pos.mpr hMopt_pos)))
      exact_mod_cast hcard.trans_eq (by simp)
    have hc3 : ((Finset.Icc 1 T).card : ℝ) = T := by simp
    calc P.real (⋃ k ∈ S_opt, ⋃ m_k ∈ Finset.Icc ⌈M_opt⌉₊ T, ⋃ m_i ∈ Finset.Icc 1 T,
          {h | (c₂ / 4) * f T / √(m_i : ℝ) ≤ ucbStoppedDiff ν k i m_k m_i T h})
        ≤ ∑ _ ∈ S_opt, ∑ _ ∈ Finset.Icc ⌈M_opt⌉₊ T, ∑ _ ∈ Finset.Icc 1 T,
            (1 / (T : ℝ) ^ 4) :=
          (measureReal_biUnion_finset_le P S_opt _).trans (Finset.sum_le_sum fun k hk ↦
            (measureReal_biUnion_finset_le P _ _).trans (Finset.sum_le_sum fun m_k hmk ↦
              (measureReal_biUnion_finset_le P _ _).trans (Finset.sum_le_sum fun m_i hmi ↦
                ucbF_powLog_left_stoppedDiff_term_le hν hσ hK hγ0.le hc₂ hδ_pos rfl rfl
                  hMopt_pos hT2 hlog_C (fun heq ↦ by
                    have := (Finset.mem_filter.mp hk).2; rw [heq] at this; linarith)
                  hmk hmi)))
      _ = (S_opt.card : ℝ) * ((Finset.Icc ⌈M_opt⌉₊ T).card : ℝ) * T * (1 / (T : ℝ) ^ 4) := by
          simp only [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, hc3]
      _ ≤ (K : ℝ) * T * T * (1 / (T : ℝ) ^ 4) := by gcongr
      _ = (K : ℝ) / (T : ℝ) ^ 2 := by field_simp [hTp.ne']
  refine (measureReal_mono hsub (measure_ne_top P _)).trans ((measureReal_union_le _ _).trans ?_)
  exact add_le_add ((measureReal_union_le _ _).trans
    (by rw [hnull, zero_add]; exact measureReal_biUnion_finset_le P S_sub _)) htriple

/-- **Sampling stability of adaptive `UCB-f`** (`powLogExploration γ`) for every
`\gamma \in (0, 1 / 2]` over `SubgaussianClass M σ K`. -/
theorem isSamplingStable_ucbFAlgorithm_powLogExploration {M σ γ : ℝ} {K : ℕ} [NeZero K]
    (hM : 0 < M) (hσ : 0 < σ) (hK : 2 ≤ K) (hγ : γ ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    IsSamplingStable (ucbFAlgorithm K (powLogExploration γ)) M σ := by
  intro ν hν i; set f := powLogExploration γ
  refine ⟨fun T : ℕ ↦ fluidPulls ν f T i,
    tendsto_fluidPulls_powLog_atTop hM hσ hK ⟨hγ.1.le, hγ.2⟩ ν hν i, fun ε hε ↦ ?_⟩
  rcases eq_or_lt_of_le hγ.2 with hhalf | hγ_lt
  · exact tendsto_ucbF_samplingStable_half_or_gap_zero hM hσ hK hγ ν hν i (Or.inl hhalf) hε
  · rcases eq_or_lt_of_le (armGap_nonneg ν i) with hgap0 | hgap_pos
    · exact tendsto_ucbF_samplingStable_half_or_gap_zero hM hσ hK hγ ν hν i (Or.inr hgap0.symm) hε
    · set ε' := min ε (1 / 2 : ℝ)
      let A₁ : (T : ℕ) → Set (History K T) := fun T ↦
        {h | fluidPulls ν f T i + (ε / 2) * fluidPulls ν f T i < (pullCount i T h : ℝ)}
      let A₂ : (T : ℕ) → Set (History K T) := fun T ↦
        {h | (pullCount i T h : ℝ) ≤ (1 - ε') * fluidPulls ν f T i}
      have hsum : Tendsto (fun T : ℕ ↦ (interactionMeasure (ucbFAlgorithm K f) ν T).real (A₁ T) +
          (interactionMeasure (ucbFAlgorithm K f) ν T).real (A₂ T)) atTop (𝓝 0) := by
        dsimp [f, ε', A₁, A₂]
        simpa using (tendsto_ucbF_right_tail hM hσ hK hγ ν hν i (half_pos hε)).add
          (tendsto_ucbF_left_tail_subopt hM hσ hK ⟨hγ.1, hγ_lt⟩ ν hν i hgap_pos
            (lt_min hε (by norm_num)) (min_le_right _ _))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) ?_
      filter_upwards [(tendsto_fluidPulls_powLog_atTop hM hσ hK ⟨hγ.1.le, hγ.2⟩ ν
        hν i).eventually_ge_atTop 1] with T hn1
      have hn_pos : 0 < fluidPulls ν f T i := by linarith
      refine (measureReal_mono (fun h hh ↦ ?_)
        (measure_ne_top (interactionMeasure (ucbFAlgorithm K f) ν T) _)).trans
        (measureReal_union_le _ _)
      change ε ≤ |(pullCount i T h : ℝ) / fluidPulls ν f T i - 1| at hh
      rcases le_abs.mp hh with hpos | hneg
      · left; change fluidPulls ν f T i + (ε / 2) * fluidPulls ν f T i < (pullCount i T h : ℝ)
        have h1 := (le_div_iff₀ hn_pos).mp (le_sub_iff_add_le.mp hpos)
        exact ((show fluidPulls ν f T i + (ε / 2) * fluidPulls ν f T i =
          (1 + ε / 2) * fluidPulls ν f T i by ring).le.trans_lt
          (mul_lt_mul_of_pos_right (by linarith) hn_pos)).trans_le h1
      · right; exact (div_le_iff₀ hn_pos).mp (by linarith [min_le_left ε (1 / 2 : ℝ)])

/-- **Sampling stability of `ucbFPolicy (powLogExploration γ)`** over
`BoundedArmSubgaussianClass M σ Kbar` for all `\gamma \in (0, 1 / 2]`. -/
theorem isSamplingStablePolicy_ucbFPolicy_powLogExploration {M σ Kbar γ : ℝ}
    (hM : 0 < M) (hσ : 0 < σ) (hγ : γ ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    IsSamplingStablePolicy (ucbFPolicy (powLogExploration γ)) M σ Kbar :=
  (isSamplingStablePolicy_iff_forall_arms (ucbFPolicy (powLogExploration γ)) M σ Kbar).mpr
    fun K _ hK _ ↦ by
      rw [ucbFPolicy_alg]; exact isSamplingStable_ucbFAlgorithm_powLogExploration hM hσ hK hγ

/-- **Simultaneous regularity, active learning, and sampling stability of adaptive `UCB-f`**: for
`\gamma \in (0, 1 / 2]`, `ucbFPolicy (powLogExploration γ)` is regular and sampling stable, and
additionally active-learning whenever `\gamma < 1 / 2`. -/
theorem ucbFPolicy_powLogExploration_regular_active_and_samplingStable {M σ Kbar γ : ℝ}
    (hM : 0 < M) (hσ : 0 < σ) (hKbar : 2 ≤ Kbar) (hγ : γ ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    let pol := ucbFPolicy (powLogExploration γ)
    IsRegularPolicy pol ∧
      (γ < 1 / 2 → IsActiveLearningPolicy pol M σ Kbar) ∧
      IsSamplingStablePolicy pol M σ Kbar :=
  ⟨isRegularPolicy_ucbFPolicy _,
    fun hlt ↦ isActiveLearningPolicy_ucbFPolicy_powLogExploration hM hσ hKbar ⟨hγ.1.le, hlt⟩,
    isSamplingStablePolicy_ucbFPolicy_powLogExploration hM hσ hγ⟩

end Papers.arxiv_2602_07472
