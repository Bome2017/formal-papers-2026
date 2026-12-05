module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Devran Kara, "Reinforcement Learning
   with Function Approximation for Non-Markov Processes", arXiv:2601.00151 (v1),
   https://arxiv.org/abs/2601.00151. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_00151.POMDPBeliefValueBridge

import TauCeti.Probability.Density

/-!
# Observation Channel Perturbation and Repaired Theorem 4 Part 2 (Section 4.5)

Formalizes the sharp `(N + 1)`-window channel-perturbation inequalities
`abs_belValue_sub_channel_le` and `abs_belValue_sub_binAvg_le` for `binAvgPOMDP`, and the repaired
Theorem 4 Part 2 bound `thm4_part2_repaired` for Section 4.5 of `arXiv:2601.00151v1`, under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2601_00151.abs_belValue_sub_channel_le`,
  `Papers.arxiv_2601_00151.binAvgPOMDP`,
  `Papers.arxiv_2601_00151.abs_belValue_sub_binAvg_le`: sharp `(N + 1)`-window and
  infinite-horizon discounted belief-MDP value perturbation bounds between `P` and its
  bin-averaged observation channel `binAvgPOMDP`.
- `Papers.arxiv_2601_00151.thm4_part2_repaired`: repaired Theorem 4 Part 2 near-optimality
  bound incorporating reference-measure mass, initial `(N + 1)`-step observation window
  perturbation, and stationary discretization suboptimality gap.

## Source correspondence

- `linear_pomdp_arxiv.tex` (`arXiv:2601.00151v1`), Section 4.5.

## Formalization notes

Theorem 4 Part 2 in `arXiv:2601.00151v1` omits the reference-measure mass $\lambda(\mathds{Y})$,
the $t = 0$ initial-window perturbation terms, and the $N \ge 1$ stationary discretization
suboptimality gap; see `POMDPDiscretizationCounterexample` and
`Papers/arxiv_2601_00151/README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2601_00151

open MeasureTheory ProbabilityTheory Filter Topology TauCeti.Probability
open scoped ENNReal NNReal

/-! ### Section 4.5 (4c): Channel Perturbation and Repaired Theorem 4 Part 2 -/

section ChannelPerturbationAndRepair

/-- Sharp `(N + 1)`-window channel-perturbation bounds for both stationary policy values
`belPolicyValue` and optimal belief-MDP values `belOptValue` between two POMDPs `P` and `P_tilde`
sharing transition dynamics, cost, and discount factor with `tvDist (P.O x) (P_tilde.O x) ≤ ε_O`.
-/
theorem abs_belValue_sub_channel_le {X Y U : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [Nonempty X] [MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace U] [Countable U]
    [Nonempty U] [MeasurableSingletonClass U]
    (P P_tilde : POMDP X Y U) (hT : P_tilde.T = P.T) (hc : P_tilde.c = P.c)
    (hβ : P_tilde.β = P.β) {ε_O M_c : ℝ} (hε : 0 ≤ ε_O)
    (hO : ∀ x, tvDist (P.O x) (P_tilde.O x) ≤ ε_O) (hc_bdd : ∀ x u, |P.c x u| ≤ M_c)
    (N : ℕ) (μ₀ : ProbabilityMeasure X) (γInit : InitPolicy Y U N)
    (γN : Kernel (FinMemHistory Y U N) U) [IsMarkovKernel γN] :
    |∫ z, belPolicyValue P N (γN.comap Prod.snd measurable_snd) z ∂(initBelLaw P N μ₀ γInit) -
        ∫ z, belPolicyValue P_tilde N (γN.comap Prod.snd measurable_snd) z
          ∂(initBelLaw P_tilde N μ₀ γInit)| ≤
        M_c * ε_O * ((N : ℝ) / (1 - P.β) + 1 / (1 - P.β) ^ 2) ∧
      |∫ z, belOptValue P N z ∂(initBelLaw P N μ₀ γInit) -
        ∫ z, belOptValue P_tilde N z ∂(initBelLaw P_tilde N μ₀ γInit)| ≤
        M_c * ε_O * ((N : ℝ) / (1 - P.β) + 1 / (1 - P.β) ^ 2) := by
  have halg : ((N : ℝ) + 1) / (1 - P.β) + P.β / (1 - P.β) ^ 2 =
      (N : ℝ) / (1 - P.β) + 1 / (1 - P.β) ^ 2 := by
    have h1β : 1 - P.β ≠ 0 := (sub_pos.mpr P.hβ_lt_one).ne'
    field_simp [h1β]
    ring
  have hc_bdd_Pt : ∀ x u, |P_tilde.c x u| ≤ M_c := fun x u ↦ by rw [hc]; exact hc_bdd x u
  refine ⟨?_, ?_⟩
  · let γ := admissibleOfInitAndFinMem N γInit γN
    rw [← pomdpTailValue_finMem_eq_integral_belPolicyValue P hc_bdd N μ₀ γInit γN,
      ← pomdpTailValue_finMem_eq_integral_belPolicyValue P_tilde hc_bdd_Pt N μ₀ γInit γN]
    exact (abs_pomdpTailValue_sub_le P P_tilde hT hc hβ hε hO hc_bdd N
      (μ₀ : Measure X) γ).trans_eq (by rw [halg])
  · refine abs_sub_le_iff.mpr ⟨le_of_forall_pos_le_add fun ε hε_pos ↦ ?_,
        le_of_forall_pos_le_add fun ε hε_pos ↦ ?_⟩
    · obtain ⟨γ_stat, _, hδ_bd⟩ :=
        exists_stationary_delta_opt_belPolicy P_tilde hc_bdd_Pt N hε_pos
      let γ := admissibleOfInitAndStat P_tilde N μ₀ γInit γ_stat
      have hle_P := integral_belOptValue_le_pomdpTailValue P hc_bdd N μ₀ γInit γ
        (admissibleOfInitAndStat_step_lt P_tilde N μ₀ γInit γ_stat)
      have hPt_tail := pomdpTailValue_eq_integral_belPolicyValue P_tilde hc_bdd_Pt N μ₀ γInit
        γ_stat
      have hPt_le : pomdpTailValue P_tilde N (μ₀ : Measure X) γ ≤
          (∫ z, belOptValue P_tilde N z ∂(initBelLaw P_tilde N μ₀ γInit)) + ε := by
        rw [hPt_tail]
        have hi1 := integrable_belPolicyValue P_tilde hc_bdd_Pt N
          (initBelLaw P_tilde N μ₀ γInit) γ_stat
        have hi_opt := integrable_belOptValue P_tilde hc_bdd_Pt N (initBelLaw P_tilde N μ₀ γInit)
        have hi2 : Integrable (fun z ↦ belOptValue P_tilde N z + ε)
            (initBelLaw P_tilde N μ₀ γInit) :=
          hi_opt.add (integrable_const ε)
        refine (integral_mono hi1 hi2 hδ_bd).trans_eq ?_
        rw [integral_add hi_opt (integrable_const ε), integral_const,
          probReal_univ, smul_eq_mul, one_mul]
      have hdiff := (abs_le.mp ((abs_pomdpTailValue_sub_le P P_tilde hT hc hβ hε hO hc_bdd N
        (μ₀ : Measure X) γ).trans_eq (by rw [halg]))).2
      linarith
    · obtain ⟨γ_stat, _, hδ_bd⟩ := exists_stationary_delta_opt_belPolicy P hc_bdd N hε_pos
      let γ := admissibleOfInitAndStat P N μ₀ γInit γ_stat
      have hle_Pt := integral_belOptValue_le_pomdpTailValue P_tilde hc_bdd_Pt N μ₀ γInit γ
        (admissibleOfInitAndStat_step_lt P N μ₀ γInit γ_stat)
      have hP_tail := pomdpTailValue_eq_integral_belPolicyValue P hc_bdd N μ₀ γInit γ_stat
      have hP_le : pomdpTailValue P N (μ₀ : Measure X) γ ≤
          (∫ z, belOptValue P N z ∂(initBelLaw P N μ₀ γInit)) + ε := by
        rw [hP_tail]
        have hi1 := integrable_belPolicyValue P hc_bdd N (initBelLaw P N μ₀ γInit) γ_stat
        have hi_opt := integrable_belOptValue P hc_bdd N (initBelLaw P N μ₀ γInit)
        have hi2 : Integrable (fun z ↦ belOptValue P N z + ε) (initBelLaw P N μ₀ γInit) :=
          hi_opt.add (integrable_const ε)
        refine (integral_mono hi1 hi2 hδ_bd).trans_eq ?_
        rw [integral_add hi_opt (integrable_const ε), integral_const,
          probReal_univ, smul_eq_mul, one_mul]
      have hdiff := (abs_le.mp ((abs_pomdpTailValue_sub_le P P_tilde hT hc hβ hε hO hc_bdd N
        (μ₀ : Measure X) γ).trans_eq (by rw [halg]))).1
      linarith

/-- POMDP obtained from `P` by replacing the observation channel `P.O` with its bin-averaged
kernel `binAvgObsKernel B hcov ν_Y g`. -/
@[expose] noncomputable def binAvgPOMDP {X Y U : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] {M : ℕ} {B : Fin M → Set Y} (hB : IsMeasurablePartition B)
    (ν_Y : Measure Y) [IsFiniteMeasure ν_Y] (P : POMDP X Y U) {g : X → Y → ℝ}
    (hg_meas : Measurable (Function.uncurry g)) (hg_nn : ∀ x y, 0 ≤ g x y)
    (hO_eq : ∀ x, P.O x = ν_Y.withDensity (fun y ↦ ENNReal.ofReal (g x y))) : POMDP X Y U :=
  have hg_int : ∀ x, Integrable (g x) ν_Y := fun x ↦
    TauCeti.Probability.integrable_of_eq_withDensity (hO_eq x)
      (hg_meas.comp measurable_prodMk_left).aemeasurable (ae_of_all _ (hg_nn x))
  have hg_int1 : ∀ x, ∫ y, g x y ∂ν_Y = 1 := fun x ↦ by
    have hreal : (P.O x).real Set.univ = 1 := probReal_univ
    rw [Measure.real, hO_eq x, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hg_int x) (ae_of_all _ (hg_nn x)),
      ENNReal.toReal_ofReal (integral_nonneg fun y ↦ hg_nn x y)] at hreal
    exact hreal
  { T := P.T
    isMarkovKernel_T := P.isMarkovKernel_T
    O := binAvgObsKernel B (isMeasurablePartition_iff.mp hB).2.2 ν_Y g
    isMarkovKernel_O := isMarkovKernel_binAvgObsKernel hB ν_Y hg_meas hg_nn hg_int1 hg_int
    c := P.c
    measurable_c := P.measurable_c
    β := P.β
    hβ_nonneg := P.hβ_nonneg
    hβ_lt_one := P.hβ_lt_one }

@[simp]
theorem binAvgPOMDP_T {X Y U : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] {M : ℕ} {B : Fin M → Set Y} (hB : IsMeasurablePartition B)
    (ν_Y : Measure Y) [IsFiniteMeasure ν_Y] (P : POMDP X Y U) {g : X → Y → ℝ}
    (hg_meas : Measurable (Function.uncurry g)) (hg_nn : ∀ x y, 0 ≤ g x y)
    (hO_eq : ∀ x, P.O x = ν_Y.withDensity (fun y ↦ ENNReal.ofReal (g x y))) :
    (binAvgPOMDP hB ν_Y P hg_meas hg_nn hO_eq).T = P.T := rfl

@[simp]
theorem binAvgPOMDP_O {X Y U : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] {M : ℕ} {B : Fin M → Set Y} (hB : IsMeasurablePartition B)
    (ν_Y : Measure Y) [IsFiniteMeasure ν_Y] (P : POMDP X Y U) {g : X → Y → ℝ}
    (hg_meas : Measurable (Function.uncurry g)) (hg_nn : ∀ x y, 0 ≤ g x y)
    (hO_eq : ∀ x, P.O x = ν_Y.withDensity (fun y ↦ ENNReal.ofReal (g x y))) :
    (binAvgPOMDP hB ν_Y P hg_meas hg_nn hO_eq).O =
      binAvgObsKernel B (isMeasurablePartition_iff.mp hB).2.2 ν_Y g := rfl

@[simp]
theorem binAvgPOMDP_c {X Y U : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] {M : ℕ} {B : Fin M → Set Y} (hB : IsMeasurablePartition B)
    (ν_Y : Measure Y) [IsFiniteMeasure ν_Y] (P : POMDP X Y U) {g : X → Y → ℝ}
    (hg_meas : Measurable (Function.uncurry g)) (hg_nn : ∀ x y, 0 ≤ g x y)
    (hO_eq : ∀ x, P.O x = ν_Y.withDensity (fun y ↦ ENNReal.ofReal (g x y))) :
    (binAvgPOMDP hB ν_Y P hg_meas hg_nn hO_eq).c = P.c := rfl

@[simp]
theorem binAvgPOMDP_β {X Y U : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] {M : ℕ} {B : Fin M → Set Y} (hB : IsMeasurablePartition B)
    (ν_Y : Measure Y) [IsFiniteMeasure ν_Y] (P : POMDP X Y U) {g : X → Y → ℝ}
    (hg_meas : Measurable (Function.uncurry g)) (hg_nn : ∀ x y, 0 ≤ g x y)
    (hO_eq : ∀ x, P.O x = ν_Y.withDensity (fun y ↦ ENNReal.ofReal (g x y))) :
    (binAvgPOMDP hB ν_Y P hg_meas hg_nn hO_eq).β = P.β := rfl

/-- Sharp `(N + 1)`-window channel-perturbation bound between `P` and its bin-averaged channel
`binAvgPOMDP` when the observation density `g` is `α_Y`-Lipschitz and bins have diameter `≤ L_Y`. -/
theorem abs_belValue_sub_binAvg_le {X Y U : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [Nonempty X] [PseudoMetricSpace Y] [MeasurableSpace Y] [StandardBorelSpace Y]
    [MeasurableSpace U] [Countable U] [Nonempty U] [MeasurableSingletonClass U]
    {M : ℕ} {B : Fin M → Set Y} (hB : IsMeasurablePartition B)
    (ν_Y : Measure Y) [IsFiniteMeasure ν_Y] (P : POMDP X Y U) {g : X → Y → ℝ}
    (hg_meas : Measurable (Function.uncurry g)) (hg_nn : ∀ x y, 0 ≤ g x y)
    (hO_eq : ∀ x, P.O x = ν_Y.withDensity (fun y ↦ ENNReal.ofReal (g x y)))
    {α_Y L_Y M_c : ℝ} (hα_nn : 0 ≤ α_Y)
    (hg_lip : ∀ x y y', |g x y - g x y'| ≤ α_Y * dist y y')
    (hdiam : ∀ i, ∀ y ∈ B i, ∀ y' ∈ B i, dist y y' ≤ L_Y)
    (hc_bdd : ∀ x u, |P.c x u| ≤ M_c) (N : ℕ) (μ₀ : ProbabilityMeasure X)
    (γInit : InitPolicy Y U N) (γN : Kernel (FinMemHistory Y U N) U) [IsMarkovKernel γN] :
    let P_tilde := binAvgPOMDP hB ν_Y P hg_meas hg_nn hO_eq
    |∫ z, belPolicyValue P N (γN.comap Prod.snd measurable_snd) z ∂(initBelLaw P N μ₀ γInit) -
        ∫ z, belPolicyValue P_tilde N (γN.comap Prod.snd measurable_snd) z
          ∂(initBelLaw P_tilde N μ₀ γInit)| ≤
        M_c * (α_Y * L_Y * ν_Y.real Set.univ) * ((N : ℝ) / (1 - P.β) + 1 / (1 - P.β) ^ 2) ∧
      |∫ z, belOptValue P N z ∂(initBelLaw P N μ₀ γInit) -
        ∫ z, belOptValue P_tilde N z ∂(initBelLaw P_tilde N μ₀ γInit)| ≤
        M_c * (α_Y * L_Y * ν_Y.real Set.univ) * ((N : ℝ) / (1 - P.β) + 1 / (1 - P.β) ^ 2) := by
  intro P_tilde
  have hε : 0 ≤ α_Y * L_Y * ν_Y.real Set.univ :=
    (tvDist_nonneg (μ := P.O (Classical.arbitrary X))
      (ν := binAvgObsKernel B (isMeasurablePartition_iff.mp hB).2.2 ν_Y g
        (Classical.arbitrary X))).trans
      (tvDist_obsKernel_binAvgObsKernel_le hB ν_Y P hg_meas hg_nn hO_eq hα_nn hg_lip hdiam _)
  exact abs_belValue_sub_channel_le P P_tilde rfl rfl rfl hε
    (tvDist_obsKernel_binAvgObsKernel_le hB ν_Y P hg_meas hg_nn hO_eq hα_nn hg_lip hdiam)
    hc_bdd N μ₀ γInit γN

/-- **Repaired Theorem 4, Part 2 (`linear_pomdp_arxiv.tex`, Section 4.5)**: expected belief-MDP
near-optimality bound for an arbitrary stationary finite-memory policy `γN` incorporating the
reference-measure mass `ν_Y.real Set.univ`, the full `(N + 1)`-window channel perturbation
`2 * M_c * (α_Y * L_Y * ν_Y.real Set.univ) * (N / (1 - β) + 1 / (1 - β)^2)`, and the stationary
discretization suboptimality gap on the bin-averaged channel `P_tilde`. -/
theorem thm4_part2_repaired {X Y U : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [Nonempty X] [PseudoMetricSpace Y] [MeasurableSpace Y] [StandardBorelSpace Y]
    [MeasurableSpace U] [Countable U] [Nonempty U] [MeasurableSingletonClass U]
    {M : ℕ} {B : Fin M → Set Y} (hB : IsMeasurablePartition B)
    (ν_Y : Measure Y) [IsFiniteMeasure ν_Y] (P : POMDP X Y U) {g : X → Y → ℝ}
    (hg_meas : Measurable (Function.uncurry g)) (hg_nn : ∀ x y, 0 ≤ g x y)
    (hO_eq : ∀ x, P.O x = ν_Y.withDensity (fun y ↦ ENNReal.ofReal (g x y)))
    {α_Y L_Y M_c : ℝ} (hα_nn : 0 ≤ α_Y)
    (hg_lip : ∀ x y y', |g x y - g x y'| ≤ α_Y * dist y y')
    (hdiam : ∀ i, ∀ y ∈ B i, ∀ y' ∈ B i, dist y y' ≤ L_Y)
    (hc_bdd : ∀ x u, |P.c x u| ≤ M_c) (N : ℕ) (μ₀ π : ProbabilityMeasure X)
    (γInit : InitPolicy Y U N) (γN : Kernel (FinMemHistory Y U N) U) [IsMarkovKernel γN] :
    let P_tilde := binAvgPOMDP hB ν_Y P hg_meas hg_nn hO_eq
    ∫ z, |belPolicyValue P N (γN.comap Prod.snd measurable_snd) z - belOptValue P N z|
        ∂(initBelLaw P N μ₀ γInit) ≤
      (2 * M_c / (1 - P.β)) * ∑' t : ℕ, P.β ^ t * filterStabilityCoeff P_tilde N μ₀ π t +
        2 * M_c * (α_Y * L_Y * ν_Y.real Set.univ) *
          ((N : ℝ) / (1 - P.β) + 1 / (1 - P.β) ^ 2) +
        ∫ h, (approxPolicyValue P_tilde N π γN h - approxOptValue P_tilde N π h)
          ∂(initObsLaw P_tilde N μ₀ γInit) := by
  intro P_tilde
  have hc_Pt : ∀ x u, |P_tilde.c x u| ≤ M_c := hc_bdd
  let γ_b : Kernel (BelState X Y U N) U := γN.comap Prod.snd measurable_snd
  have hi_pol := integrable_belPolicyValue P hc_bdd N (initBelLaw P N μ₀ γInit) γ_b
  have hi_opt := integrable_belOptValue P hc_bdd N (initBelLaw P N μ₀ γInit)
  have hnonneg_z : ∀ z, belOptValue P N z ≤ belPolicyValue P N γ_b z := fun z ↦ by
    rw [belOptValue_def, belPolicyValue_def,
      ← mdpHistValue_stationaryHistPolicy_eq (measurable_finMemBelCost P N hc_bdd)
        (abs_finMemBelCost_le P N hc_bdd)]
    exact ciInf_le ⟨-(M_c / (1 - P.β)), Set.forall_mem_range.mpr fun γ' ↦
      (abs_le.mp (abs_mdpHistValue_bel_le P hc_bdd N γ' z)).1⟩ (stationaryHistPolicy γ_b)
  have hLHS_eq : ∫ z, |belPolicyValue P N γ_b z - belOptValue P N z|
      ∂(initBelLaw P N μ₀ γInit) =
      ∫ z, belPolicyValue P N γ_b z ∂(initBelLaw P N μ₀ γInit) -
        ∫ z, belOptValue P N z ∂(initBelLaw P N μ₀ γInit) := by
    rw [← integral_sub hi_pol hi_opt]
    exact integral_congr_ae (.of_forall fun z ↦ abs_of_nonneg (sub_nonneg.mpr (hnonneg_z z)))
  obtain ⟨hchan1, hchan2⟩ := abs_belValue_sub_binAvg_le hB ν_Y P hg_meas hg_nn hO_eq hα_nn
    hg_lip hdiam hc_bdd N μ₀ γInit γN
  have hcb_pol := cont_bound_policy P_tilde N μ₀ π hc_Pt γInit γN
  have hcb_opt := cont_bound_opt P_tilde N μ₀ π hc_Pt γInit
  have hm_ap_pol : Measurable (approxPolicyValue P_tilde N π γN) := by
    rw [show approxPolicyValue P_tilde N π γN =
        mdpPolicyValue (approxFinMemCost P_tilde N π) (approxFinMemKernel P_tilde N π) γN P_tilde.β
        from funext (approxPolicyValue_def P_tilde N π γN)]
    exact measurable_mdpPolicyValue (measurable_approxFinMemCost P_tilde N π hc_Pt)
      (abs_approxFinMemCost_le P_tilde N π hc_Pt) P_tilde.hβ_nonneg P_tilde.hβ_lt_one
  have hm_ap_opt : Measurable (approxOptValue P_tilde N π) := by
    rw [show approxOptValue P_tilde N π =
        mdpOptValue (approxFinMemCost P_tilde N π) (approxFinMemKernel P_tilde N π) P_tilde.β from
        funext (approxOptValue_def P_tilde N π)]
    exact measurable_mdpOptValue (approxFinMemCost P_tilde N π) (approxFinMemKernel P_tilde N π)
      (measurable_approxFinMemCost P_tilde N π hc_Pt) (abs_approxFinMemCost_le P_tilde N π hc_Pt)
      P_tilde.hβ_nonneg P_tilde.hβ_lt_one
  have hi_pt_pol := integrable_belPolicyValue P_tilde hc_Pt N (initBelLaw P_tilde N μ₀ γInit) γ_b
  have hi_pt_opt := integrable_belOptValue P_tilde hc_Pt N (initBelLaw P_tilde N μ₀ γInit)
  have hi_ap_pol : Integrable (fun z : BelState X Y U N ↦ approxPolicyValue P_tilde N π γN z.2)
      (initBelLaw P_tilde N μ₀ γInit) :=
    Integrable.of_bound (hm_ap_pol.comp measurable_snd).aestronglyMeasurable (M_c / (1 - P.β))
      (ae_of_all _ fun z ↦ by
        rw [Real.norm_eq_abs, approxPolicyValue_def]
        exact abs_mdpPolicyValue_le (abs_approxFinMemCost_le P_tilde N π hc_Pt)
          P_tilde.hβ_nonneg P_tilde.hβ_lt_one z.2)
  have hi_ap_opt : Integrable (fun z : BelState X Y U N ↦ approxOptValue P_tilde N π z.2)
      (initBelLaw P_tilde N μ₀ γInit) :=
    Integrable.of_bound (hm_ap_opt.comp measurable_snd).aestronglyMeasurable (M_c / (1 - P.β))
      (ae_of_all _ fun z ↦ by
        rw [Real.norm_eq_abs, approxOptValue_def]
        exact abs_mdpOptValue_le (abs_approxFinMemCost_le P_tilde N π hc_Pt)
          P_tilde.hβ_nonneg P_tilde.hβ_lt_one z.2)
  have hpol_bd : (∫ z, belPolicyValue P_tilde N γ_b z ∂(initBelLaw P_tilde N μ₀ γInit)) -
      (∫ z, approxPolicyValue P_tilde N π γN z.2 ∂(initBelLaw P_tilde N μ₀ γInit)) ≤
      (M_c / (1 - P.β)) * ∑' t : ℕ, P.β ^ t * filterStabilityCoeff P_tilde N μ₀ π t := by
    rw [← integral_sub hi_pt_pol hi_ap_pol]
    refine (integral_mono (hi_pt_pol.sub hi_ap_pol) (hi_ap_pol.sub hi_pt_pol).abs fun z ↦ ?_).trans
      hcb_pol
    dsimp only [Pi.sub_apply]; rw [abs_sub_comm]; exact le_abs_self _
  have hopt_bd : (∫ z, approxOptValue P_tilde N π z.2 ∂(initBelLaw P_tilde N μ₀ γInit)) -
      (∫ z, belOptValue P_tilde N z ∂(initBelLaw P_tilde N μ₀ γInit)) ≤
      (M_c / (1 - P.β)) * ∑' t : ℕ, P.β ^ t * filterStabilityCoeff P_tilde N μ₀ π t := by
    rw [← integral_sub hi_ap_opt hi_pt_opt]
    refine (integral_mono (hi_ap_opt.sub hi_pt_opt) (hi_ap_opt.sub hi_pt_opt).abs fun z ↦
      le_abs_self _).trans hcb_opt
  have hm_diff_z : Measurable fun z : BelState X Y U N ↦
      approxPolicyValue P_tilde N π γN z.2 - approxOptValue P_tilde N π z.2 :=
    (hm_ap_pol.comp measurable_snd).sub (hm_ap_opt.comp measurable_snd)
  have hmap_obs : ∫ z, (approxPolicyValue P_tilde N π γN z.2 - approxOptValue P_tilde N π z.2)
      ∂(initBelLaw P_tilde N μ₀ γInit) =
      ∫ h, (approxPolicyValue P_tilde N π γN h - approxOptValue P_tilde N π h)
        ∂(initObsLaw P_tilde N μ₀ γInit) := by
    rw [initBelLaw_def, integral_map measurable_prodMk_left.aemeasurable
      hm_diff_z.aestronglyMeasurable]
  rw [hLHS_eq, ← hmap_obs, integral_sub hi_ap_pol hi_ap_opt]
  have h2M : (2 * M_c / (1 - P.β)) * ∑' t : ℕ, P.β ^ t * filterStabilityCoeff P_tilde N μ₀ π t =
      2 * ((M_c / (1 - P.β)) * ∑' t : ℕ, P.β ^ t * filterStabilityCoeff P_tilde N μ₀ π t) := by
    ring
  have h1' : ∫ z, belPolicyValue P N γ_b z ∂(initBelLaw P N μ₀ γInit) -
      ∫ z, belPolicyValue P_tilde N γ_b z ∂(initBelLaw P_tilde N μ₀ γInit) ≤
      M_c * (α_Y * L_Y * ν_Y.real Set.univ) * ((N : ℝ) / (1 - P.β) + 1 / (1 - P.β) ^ 2) :=
    (abs_le.mp hchan1).2
  have h2' : -(M_c * (α_Y * L_Y * ν_Y.real Set.univ) *
      ((N : ℝ) / (1 - P.β) + 1 / (1 - P.β) ^ 2)) ≤
      ∫ z, belOptValue P N z ∂(initBelLaw P N μ₀ γInit) -
        ∫ z, belOptValue P_tilde N z ∂(initBelLaw P_tilde N μ₀ γInit) :=
    (abs_le.mp hchan2).1
  linarith

end ChannelPerturbationAndRepair

end Papers.arxiv_2601_00151
