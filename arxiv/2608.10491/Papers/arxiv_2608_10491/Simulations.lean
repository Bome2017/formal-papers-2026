module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Somya Singh, Sharayu Moharir, Neeraja
   Sahasrabudhe, "Opinion Dynamics with Memory Loss and Communication Delays", arXiv:2608.10491,
   https://arxiv.org/abs/2608.10491. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_10491.Defs
public import Papers.arxiv_2608_10491.CompanionSpectral
public import Papers.arxiv_2608_10491.StochasticProcess
public import Papers.arxiv_2608_10491.FixedPoint
public import Papers.arxiv_2608_10491.MarkovChain
public import Papers.arxiv_2608_10491.BotDynamics
public import Papers.arxiv_2608_10491.BotExamples
public import Mathlib.Analysis.Real.Sqrt

/-!
# Simulation Equilibria, Intended-Domain Instantiations, and Source-Errata Counterexamples

Exact theoretical equilibrium guarantees for the simulation parameters, joint intended-domain
instantiations of all main theorems on non-degenerate networks and delayed memory schedules, and
genuine-carrier counterexamples documenting every source erratum for `arXiv:2608.10491`, proved
entirely under standard Lean axioms.

## Main declarations

* Simulation equilibria:
  `simHomo_isHomogeneousFeasible`, `simHomo_isPreActivationFeasible`, `simHomo_isStrictInterior`,
  `simHomo_fixedPtScalar`, `simHomo_tendsto_belief_and_ergodicSum`, `uniformBotNetwork`,
  `isStochasticBotNetwork_uniformBotNetwork`, `simUniformBot_downward_fixedPt`,
  `simUniformBot_upward_fixedPt`, `simHubSpoke_fixedPt_and_order`, `simHubSpoke_tendsto_belief`.
* Intended-domain non-vacuity instantiations:
  `delayedPairwiseSchedule`, `isFinitelyRecent_delayedPairwiseSchedule`,
  `delayOffsets_delayedPairwiseSchedule_distinct`, `nonvacuity_twoNode_nonHomo`,
  `nonvacuity_threeNode_nonHomo`, `nonvacuity_oneBot_reachability`,
  `nonvacuity_twoBot_opposing_cancellation`.
* Source-errata counterexamples (see `README.md#formalization-notes`):
  `erratum_memoryDepth_eq_activationTime`, `erratum_literalCompanion_mismatch`,
  `erratum_twoNode_nonHomo_swapped_superscripts`, `erratum_pos_drift_not_irreducible`,
  `erratum_joint_event_lt_marginal`, `erratum_completeVaryingBot_intermediate`,
  `erratum_oneBot_without_reachability`, `erratum_twoBots_det_sign`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Matrix BigOperators Topology

namespace Papers.arxiv_2608_10491

/-! ### 1. Simulation parameter verification and theoretical equilibrium guarantees -/

section SimulationGuarantees

/-- Homogeneous feasibility for `M = 5`, `c₁ = 1 / 20`, `c₂ = 1 / 10`. -/
theorem simHomo_isHomogeneousFeasible : IsHomogeneousFeasible 5 (1 / 20 : ℝ) (1 / 10 : ℝ) := by
  rw [isHomogeneousFeasible_iff_cases]; left; norm_num

/-- Pre-activation feasibility for `T = 10`, `M = 5`, `c₁ = 1 / 20`, `c₂ = 1 / 10`. -/
theorem simHomo_isPreActivationFeasible :
    IsPreActivationFeasible 10 5 (1 / 20 : ℝ) (1 / 10 : ℝ) := by
  rw [isPreActivationFeasible_def]
  refine ⟨simHomo_isHomogeneousFeasible, fun K hK ↦ ?_⟩
  have hK9 : (K : ℝ) ≤ 9 := by exact_mod_cast Nat.le_of_lt_succ hK
  have _ : (0 : ℝ) ≤ K := Nat.cast_nonneg K; constructor <;> linarith

/-- Strict interior feasibility on ten nodes for `M = 5`, `c₁ = 1 / 20`, `c₂ = 1 / 10`. -/
theorem simHomo_isStrictInterior :
    IsStrictInterior 5 (fun _ : Fin 10 ↦ (1 / 20 : ℝ)) (fun _ ↦ (1 / 10 : ℝ)) := by
  rw [isStrictInterior_def]
  refine ⟨fun _ K hK ↦ ?_, fun _ ↦ by norm_num⟩
  have hK5 : (K : ℝ) ≤ 5 := by exact_mod_cast hK
  have _ : (0 : ℝ) ≤ K := Nat.cast_nonneg K; constructor <;> linarith

/-- Exact homogeneous equilibrium scalar `p^{(*)} = 1 / 10` for `M = 5`, `c₁ = 1 / 20`,
`c₂ = 1 / 10`. -/
theorem simHomo_fixedPtScalar : homoFixedPtScalar 5 (1 / 20 : ℝ) (1 / 10 : ℝ) = 1 / 10 := by
  rw [homoFixedPtScalar_def]; norm_num

/-- For any ten-node row-stochastic network and finitely recent schedule with `T = 10`, `M = 5`,
both the agent beliefs and the expected ergodic sums converge to `1 / 10`. -/
theorem simHomo_tendsto_belief_and_ergodicSum
    {S : MemorySchedule 10} (hS : IsFinitelyRecent S) (hT : S.activationTime = 10)
    (hM : S.memorySize = 5) {S_mat : Matrix (Fin 10) (Fin 10) ℝ}
    (hsto : S_mat ∈ Matrix.rowStochastic ℝ (Fin 10)) {X₀ : ℝ} (hX₀ : 0 ≤ X₀ ∧ X₀ ≤ 1)
    (i : Fin 10) :
    let hpre : ∀ _ : Fin 10, ∀ K < S.activationTime,
        0 ≤ (1 / 20 : ℝ) + (1 / 10 : ℝ) * K ∧ (1 / 20 : ℝ) + (1 / 10 : ℝ) * K ≤ 1 :=
      fun _ K hK ↦ ((isPreActivationFeasible_def 10 5 _ _).mp
        simHomo_isPreActivationFeasible).2 K (hT ▸ hK)
    let hnh : IsNonHomoFeasible S.memorySize
        (fun _ : Fin 10 ↦ (1 / 20 : ℝ)) (fun _ ↦ (1 / 10 : ℝ)) :=
      fun _ ↦ by rw [hM]; exact simHomo_isHomogeneousFeasible
    Tendsto (fun t ↦ opinionBelief hS hsto hX₀ hpre hnh t i) atTop (𝓝 (1 / 10 : ℝ)) ∧
      Tendsto (fun t ↦ ∫ ω, ergodicSum t ω i ∂(opinionMeasure hS hsto hX₀ hpre hnh))
        atTop (𝓝 (1 / 10 : ℝ)) := by
  intro hpre hnh
  have hfp : nonHomoFixedPt S_mat S.memorySize
      (fun _ : Fin 10 ↦ (1 / 20 : ℝ)) (fun _ ↦ (1 / 10 : ℝ)) i = 1 / 10 := by
    rw [nonHomoFixedPt_const_eq_homoFixedPtVec S.memorySize hsto (1 / 20 : ℝ)
      (by rw [hM]; norm_num), homoFixedPtVec_apply, hM, simHomo_fixedPtScalar]
  have hb := tendsto_opinionBelief hS hsto hX₀ hpre hnh i
  have he := tendsto_integral_ergodicSum hS hsto hX₀ hpre hnh i
  rw [hfp] at hb he; exact ⟨hb, he⟩

/-- Single-bot network with uniform bot weight `β`, regular submatrix `(1 - β) S_mat`, and bot
strength `η`. -/
def uniformBotNetwork {N : ℕ} (S_mat : Matrix (Fin N) (Fin N) ℝ) (β η : ℝ) : BotNetwork N 1 where
  regMatrix := (1 - β) • S_mat
  botMatrix := Matrix.of fun _ _ ↦ β
  strength := fun _ ↦ η

theorem uniformBotNetwork_def {N : ℕ} (S_mat : Matrix (Fin N) (Fin N) ℝ) (β η : ℝ) :
    uniformBotNetwork S_mat β η =
      { regMatrix := (1 - β) • S_mat, botMatrix := Matrix.of fun _ _ ↦ β, strength := fun _ ↦ η } :=
  by rfl
@[simp, grind =] theorem uniformBotNetwork_regMatrix_apply {N : ℕ}
    (S_mat : Matrix (Fin N) (Fin N) ℝ) (β η : ℝ) (i j : Fin N) :
    (uniformBotNetwork S_mat β η).regMatrix i j = (1 - β) * S_mat i j := by rfl
@[simp, grind =] theorem uniformBotNetwork_botMatrix_apply {N : ℕ}
    (S_mat : Matrix (Fin N) (Fin N) ℝ) (β η : ℝ) (i : Fin N) (k : Fin 1) :
    (uniformBotNetwork S_mat β η).botMatrix i k = β := by rfl
@[simp, grind =] theorem uniformBotNetwork_strength_apply {N : ℕ}
    (S_mat : Matrix (Fin N) (Fin N) ℝ) (β η : ℝ) (k : Fin 1) :
    (uniformBotNetwork S_mat β η).strength k = η := by rfl

/-- Stochasticity of `uniformBotNetwork S_mat β η` for row-stochastic `S_mat`, `β ∈ [0, 1]`, and
`η ∈ (0, 1]`. -/
theorem isStochasticBotNetwork_uniformBotNetwork {N : ℕ} {S_mat : Matrix (Fin N) (Fin N) ℝ}
    (hsto : S_mat ∈ Matrix.rowStochastic ℝ (Fin N)) {β η : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hη : 0 < η ∧ η ≤ 1) :
    IsStochasticBotNetwork (uniformBotNetwork S_mat β η) := by
  rw [isStochasticBotNetwork_def]
  refine ⟨fun i j ↦ mul_nonneg (sub_nonneg.mpr hβ1)
      ((Matrix.mem_rowStochastic_iff_sum.mp hsto).1 i j),
    fun _ _ ↦ hβ0, fun i ↦ ?_, fun _ ↦ hη⟩
  simp only [uniformBotNetwork_regMatrix_apply, uniformBotNetwork_botMatrix_apply,
    Fin.sum_univ_one, ← Finset.mul_sum, (Matrix.mem_rowStochastic_iff_sum.mp hsto).2 i, mul_one]
  ring

/-- Downward uniform-bot consensus shift (`β = 1 / 5`, `η_B = 1 / 20 < 1 / 10`): equilibrium
equals `1 / 12 < 1 / 10` on any ten-node row-stochastic network and beliefs converge to `1 / 12`. -/
theorem simUniformBot_downward_fixedPt {S : MemorySchedule 10} (hS : IsFinitelyRecent S)
    (hT : S.activationTime = 10) (hM : S.memorySize = 5) {S_mat : Matrix (Fin 10) (Fin 10) ℝ}
    (hsto : S_mat ∈ Matrix.rowStochastic ℝ (Fin 10)) {X₀ : ℝ} (hX₀ : 0 ≤ X₀ ∧ X₀ ≤ 1) :
    let G := uniformBotNetwork S_mat (1 / 5 : ℝ) (1 / 20 : ℝ)
    let hG : IsStochasticBotNetwork G :=
      isStochasticBotNetwork_uniformBotNetwork hsto (by norm_num) (by norm_num) (by norm_num)
    let hpre : IsPreActivationFeasible S.activationTime S.memorySize (1 / 20 : ℝ) (1 / 10 : ℝ) := by
      rw [hT, hM]; exact simHomo_isPreActivationFeasible
    G.fixedPt 5 (1 / 20 : ℝ) (1 / 10 : ℝ) = (fun _ ↦ (1 / 12 : ℝ)) ∧
      (1 / 12 : ℝ) < homoFixedPtScalar 5 (1 / 20 : ℝ) (1 / 10 : ℝ) ∧
      Tendsto (fun t ↦ botOpinionBelief hS hG hX₀ hpre t) atTop (𝓝 (fun _ ↦ (1 / 12 : ℝ))) := by
  intro G hG hpre
  have hfp : G.fixedPt 5 (1 / 20 : ℝ) (1 / 10 : ℝ) = fun _ ↦ (1 / 12 : ℝ) := by
    rw [uniformBot_fixedPt_eq hG (α := 1 / 5) (fun _ ↦ rfl) 5 (1 / 20 : ℝ) (by norm_num)]
    ext _; simp only [G, uniformBotNetwork_strength_apply]; norm_num
  have hlim := tendsto_botOpinionBelief hS hG hX₀ hpre
  rw [hM, hfp] at hlim; exact ⟨hfp, by rw [simHomo_fixedPtScalar]; norm_num, hlim⟩

/-- Upward uniform-bot consensus shift (`β = 1 / 5`, `η_B = 4 / 5 > 1 / 10`): equilibrium
equals `1 / 3 > 1 / 10` on any ten-node row-stochastic network and beliefs converge to `1 / 3`. -/
theorem simUniformBot_upward_fixedPt {S : MemorySchedule 10} (hS : IsFinitelyRecent S)
    (hT : S.activationTime = 10) (hM : S.memorySize = 5) {S_mat : Matrix (Fin 10) (Fin 10) ℝ}
    (hsto : S_mat ∈ Matrix.rowStochastic ℝ (Fin 10)) {X₀ : ℝ} (hX₀ : 0 ≤ X₀ ∧ X₀ ≤ 1) :
    let G := uniformBotNetwork S_mat (1 / 5 : ℝ) (4 / 5 : ℝ)
    let hG : IsStochasticBotNetwork G :=
      isStochasticBotNetwork_uniformBotNetwork hsto (by norm_num) (by norm_num) (by norm_num)
    let hpre : IsPreActivationFeasible S.activationTime S.memorySize (1 / 20 : ℝ) (1 / 10 : ℝ) := by
      rw [hT, hM]; exact simHomo_isPreActivationFeasible
    G.fixedPt 5 (1 / 20 : ℝ) (1 / 10 : ℝ) = (fun _ ↦ (1 / 3 : ℝ)) ∧
      homoFixedPtScalar 5 (1 / 20 : ℝ) (1 / 10 : ℝ) < (1 / 3 : ℝ) ∧
      Tendsto (fun t ↦ botOpinionBelief hS hG hX₀ hpre t) atTop (𝓝 (fun _ ↦ (1 / 3 : ℝ))) := by
  intro G hG hpre
  have hfp : G.fixedPt 5 (1 / 20 : ℝ) (1 / 10 : ℝ) = fun _ ↦ (1 / 3 : ℝ) := by
    rw [uniformBot_fixedPt_eq hG (α := 1 / 5) (fun _ ↦ rfl) 5 (1 / 20 : ℝ) (by norm_num)]
    ext _; simp only [G, uniformBotNetwork_strength_apply]; norm_num
  have hlim := tendsto_botOpinionBelief hS hG hX₀ hpre
  rw [hM, hfp] at hlim; exact ⟨hfp, by rw [simHomo_fixedPtScalar]; norm_num, hlim⟩

/-- Ten-node hub-and-spoke equilibrium with bot attached only to the hub (`s₁₁ = 4 / 5`,
`s₁B = 1 / 5`, `η_B = 1 / 20`, `c₁ = 1 / 20`, `c₂ = 1 / 10`, `M = 5`): hub equilibrium `1 / 12`,
spoke equilibrium `11 / 120`, and strict ordering `1 / 12 < 11 / 120 < 1 / 10`. -/
theorem simHubSpoke_fixedPt_and_order :
    let G := hubSpokeToHubNetwork (N := 10) (4 / 5 : ℝ) (1 / 5 : ℝ) (1 / 20 : ℝ)
    IsStochasticBotNetwork G ∧ G.fixedPt 5 (1 / 20 : ℝ) (1 / 10 : ℝ) 0 = 1 / 12 ∧
      (∀ i : Fin 10, i ≠ 0 → G.fixedPt 5 (1 / 20 : ℝ) (1 / 10 : ℝ) i = 11 / 120) ∧
      (1 / 12 : ℝ) < 11 / 120 ∧ (11 / 120 : ℝ) < homoFixedPtScalar 5 (1 / 20 : ℝ) (1 / 10 : ℝ) := by
  intro G
  exact ⟨isStochasticBotNetwork_hubSpokeToHub (by norm_num) (by norm_num) (by norm_num)
      (by norm_num),
    by rw [hubSpokeToHub_fixedPt_hub _ _ _ _ _ _ (by norm_num)]; norm_num,
    fun i hi ↦ by rw [hubSpokeToHub_fixedPt_spoke _ _ _ _ _ _ (by norm_num) hi]; norm_num,
    by norm_num, by rw [simHomo_fixedPtScalar]; norm_num⟩

/-- Asymptotic convergence of hub and spoke beliefs in the ten-node hub-and-spoke network to
`1 / 12` and `11 / 120` respectively. -/
theorem simHubSpoke_tendsto_belief {S : MemorySchedule 10} (hS : IsFinitelyRecent S)
    (hT : S.activationTime = 10) (hM : S.memorySize = 5) {X₀ : ℝ} (hX₀ : 0 ≤ X₀ ∧ X₀ ≤ 1) :
    let G := hubSpokeToHubNetwork (N := 10) (4 / 5 : ℝ) (1 / 5 : ℝ) (1 / 20 : ℝ)
    let hG : IsStochasticBotNetwork G := simHubSpoke_fixedPt_and_order.1
    let hpre : IsPreActivationFeasible S.activationTime S.memorySize (1 / 20 : ℝ) (1 / 10 : ℝ) := by
      rw [hT, hM]; exact simHomo_isPreActivationFeasible
    Tendsto (fun t ↦ botOpinionBelief hS hG hX₀ hpre t 0) atTop (𝓝 (1 / 12 : ℝ)) ∧
      ∀ i : Fin 10, i ≠ 0 →
        Tendsto (fun t ↦ botOpinionBelief hS hG hX₀ hpre t i) atTop (𝓝 (11 / 120 : ℝ)) := by
  intro G hG hpre
  refine ⟨?_, fun i hi ↦ ?_⟩
  · have h := tendsto_botOpinionBelief_apply hS hG hX₀ hpre 0
    rwa [hM, simHubSpoke_fixedPt_and_order.2.1] at h
  · have h := tendsto_botOpinionBelief_apply hS hG hX₀ hpre i
    rwa [hM, simHubSpoke_fixedPt_and_order.2.2.1 i hi] at h

end SimulationGuarantees

/-! ### 2. Intended-domain non-vacuity instantiations -/

section NonVacuity

/-- Non-uniform pairwise delayed memory schedule (`T = 3`, `M = 2`): self-links retain offsets
`{1, 2}`, forward links (`j < i`) retain `{1, 3}`, and backward links (`i < j`) retain `{2, 3}`. -/
def delayedPairwiseSchedule (N : ℕ) : MemorySchedule N where
  activationTime := 3
  memorySize := 2
  sets := fun j i t ↦
    if t = 0 then ∅ else if t ≤ 3 then Finset.Ico 1 t
    else if j = i then {t - 2, t - 1}
    else if j < i then {t - 3, t - 1} else {t - 3, t - 2}

theorem delayedPairwiseSchedule_def (N : ℕ) :
    delayedPairwiseSchedule N =
      { activationTime := 3, memorySize := 2
        sets := fun j i t ↦
          if t = 0 then ∅ else if t ≤ 3 then Finset.Ico 1 t
          else if j = i then {t - 2, t - 1}
          else if j < i then {t - 3, t - 1} else {t - 3, t - 2} } := by rfl
@[simp, grind =] theorem delayedPairwiseSchedule_activationTime (N : ℕ) :
    (delayedPairwiseSchedule N).activationTime = 3 := by rfl
@[simp, grind =] theorem delayedPairwiseSchedule_memorySize (N : ℕ) :
    (delayedPairwiseSchedule N).memorySize = 2 := by rfl
@[simp, grind =] theorem delayedPairwiseSchedule_sets (N : ℕ) (j i : Fin N) (t : ℕ) :
    (delayedPairwiseSchedule N).sets j i t =
      if t = 0 then ∅ else if t ≤ 3 then Finset.Ico 1 t
      else if j = i then {t - 2, t - 1}
      else if j < i then {t - 3, t - 1} else {t - 3, t - 2} := by rfl

/-- `delayedPairwiseSchedule N` is finitely recent and time-homogeneous for every `N`. -/
theorem isFinitelyRecent_delayedPairwiseSchedule (N : ℕ) :
    IsFinitelyRecent (delayedPairwiseSchedule N) := by
  rw [isFinitelyRecent_def]
  refine ⟨by norm_num, by norm_num, ?_, fun _ _ ↦ by simp, ?_, ?_, ?_⟩
  · intro j i t n hn
    simp only [delayedPairwiseSchedule_sets] at hn
    split_ifs at hn with h0 h3 hji hlt
    · exact absurd hn (Finset.notMem_empty n)
    · exact Finset.mem_Ico.mp hn
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hn; omega
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hn; omega
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hn; omega
  · intro j i t ht1 ht3
    simp only [delayedPairwiseSchedule_activationTime] at ht3; simp [show t ≠ 0 by omega, ht3]
  · intro j i t ht
    simp only [delayedPairwiseSchedule_activationTime, delayedPairwiseSchedule_memorySize] at ht ⊢
    simp only [delayedPairwiseSchedule_sets, show t ≠ 0 by omega, ↓reduceIte, show ¬ t ≤ 3 by omega]
    split_ifs <;> rw [Finset.card_pair (by omega)]
  · intro j i t ht
    simp only [delayedPairwiseSchedule_activationTime] at ht
    simp only [delayedPairwiseSchedule_sets, show t ≠ 0 by omega, show ¬ t ≤ 3 by omega,
      show t + 1 ≠ 0 by omega, show ¬ t + 1 ≤ 3 by omega, ↓reduceIte]
    split_ifs <;>
      · ext x; simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (rfl | rfl)
          · exact ⟨_, Or.inl rfl, by omega⟩
          · exact ⟨_, Or.inr rfl, by omega⟩
        · rintro ⟨y, rfl | rfl, rfl⟩ <;> omega

/-- The delayed pairwise schedule on two nodes exhibits three pairwise distinct delay-offset sets
across agent pairs `(0, 0)`, `(0, 1)`, and `(1, 0)`. -/
theorem delayOffsets_delayedPairwiseSchedule_distinct :
    delayOffsets (delayedPairwiseSchedule 2) 0 0 = {1, 2} ∧
      delayOffsets (delayedPairwiseSchedule 2) 0 1 = {1, 3} ∧
      delayOffsets (delayedPairwiseSchedule 2) 1 0 = {2, 3} ∧
      delayOffsets (delayedPairwiseSchedule 2) 0 0 ≠
        delayOffsets (delayedPairwiseSchedule 2) 0 1 ∧
      delayOffsets (delayedPairwiseSchedule 2) 0 1 ≠
        delayOffsets (delayedPairwiseSchedule 2) 1 0 ∧
      delayOffsets (delayedPairwiseSchedule 2) 0 0 ≠
        delayOffsets (delayedPairwiseSchedule 2) 1 0 := by
  have h00 : delayOffsets (delayedPairwiseSchedule 2) 0 0 = {1, 2} := by
    rw [delayOffsets_def]; decide
  have h01 : delayOffsets (delayedPairwiseSchedule 2) 0 1 = {1, 3} := by
    rw [delayOffsets_def]; decide
  have h10 : delayOffsets (delayedPairwiseSchedule 2) 1 0 = {2, 3} := by
    rw [delayOffsets_def]; decide
  exact ⟨h00, h01, h10, by rw [h00, h01]; decide, by rw [h01, h10]; decide,
    by rw [h00, h10]; decide⟩

/-- Joint non-vacuity instantiation on a non-degenerate two-node non-homogeneous network with
distinct pairwise delays (`T = 3`, `M = 2`), verifying feasibility, belief convergence, strict
memory-size monotonicity, unique stationary distribution, mixing, and marginal recovery. -/
theorem nonvacuity_twoNode_nonHomo :
    let S := delayedPairwiseSchedule 2
    let hS := isFinitelyRecent_delayedPairwiseSchedule 2
    let S_mat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then (1 / 3 : ℝ) else 2 / 3)
      else (if j = 0 then (1 / 4 : ℝ) else 3 / 4)
    let c₁ : Fin 2 → ℝ := fun i ↦ if i = 0 then (1 / 5 : ℝ) else 3 / 10
    let c₂ : Fin 2 → ℝ := fun i ↦ if i = 0 then (1 / 10 : ℝ) else 1 / 5
    let hsto : S_mat ∈ Matrix.rowStochastic ℝ (Fin 2) := by
      rw [Matrix.mem_rowStochastic_iff_sum]
      exact ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [S_mat] <;> norm_num,
        fun i ↦ by fin_cases i <;> simp [S_mat] <;> norm_num⟩
    let hX₀ : (0 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1 := by norm_num
    let hsi : IsStrictInterior S.memorySize c₁ c₂ := by
      rw [delayedPairwiseSchedule_memorySize, isStrictInterior_def]
      refine ⟨fun i K hK ↦ ?_, fun i ↦ by fin_cases i <;> simp [c₂] <;> norm_num⟩
      have hK2 : (K : ℝ) ≤ 2 := by exact_mod_cast hK
      have _ : (0 : ℝ) ≤ K := Nat.cast_nonneg K
      fin_cases i <;> simp [c₁, c₂] <;> constructor <;> linarith
    let hnh := hsi.isNonHomoFeasible
    let hpre : ∀ i : Fin 2, ∀ K < S.activationTime,
        0 ≤ c₁ i + c₂ i * K ∧ c₁ i + c₂ i * K ≤ 1 := fun i K hK ↦ by
      rw [delayedPairwiseSchedule_activationTime] at hK
      have hle : K ≤ S.memorySize := by rw [delayedPairwiseSchedule_memorySize]; omega
      exact ⟨(hsi.1 i K hle).1.le, (hsi.1 i K hle).2.le⟩
    c₁ 0 ≠ c₁ 1 ∧ c₂ 0 ≠ c₂ 1 ∧
      (∀ i : Fin 2, IsPreActivationFeasible 3 2 (c₁ i) (c₂ i)) ∧
      Tendsto (fun t ↦ opinionBelief hS hsto hX₀ hpre hnh t) atTop
        (𝓝 (nonHomoFixedPt S_mat 2 c₁ c₂)) ∧
      (∀ i : Fin 2, nonHomoFixedPt S_mat 2 c₁ c₂ i < nonHomoFixedPt S_mat 3 c₁ c₂ i) ∧
      ∃! π : WindowState 2 (memoryDepth S + 1) → ℝ,
        (∀ w, 0 < π w) ∧ (∑ w, π w = 1) ∧
          π ᵥ* concatTransitionMatrix S S_mat c₁ c₂ = π ∧
          Tendsto (fun t ↦ windowDist hS hsto hX₀ hpre hnh t) atTop (𝓝 π) ∧
          ∀ l i, (∑ w, if w l i = true then π w else 0) = nonHomoFixedPt S_mat 2 c₁ c₂ i := by
  intro S hS S_mat c₁ c₂ hsto hX₀ hsi hnh hpre
  refine ⟨by simp [c₁]; norm_num, by simp [c₂],
    fun i ↦ (isPreActivationFeasible_def 3 2 _ _).mpr ⟨hnh i, hpre i⟩,
    tendsto_opinionBelief_nonHomo hS hsto hX₀ hpre hnh,
    fun i ↦ nonHomoFixedPt_strictMono_memorySize hsto
      (fun j ↦ by fin_cases j <;> simp [c₁]) (fun j ↦ by fin_cases j <;> simp [c₂])
      (by norm_num : (2 : ℕ) < 3) (fun j ↦ by fin_cases j <;> simp [c₂] <;> norm_num) i, ?_⟩
  obtain ⟨π, ⟨hpos, hsum, hstat⟩, huniq⟩ :=
    existsUnique_stationary_concatTransitionMatrix hS hsto hsi
  refine ⟨π, ⟨hpos, hsum, hstat,
    tendsto_windowDist_stationary hS hsto hX₀ hpre hsi hpos hsum hstat,
    fun l i ↦ stationary_marginal_eq_nonHomoFixedPt hS hsto hnh hsum hstat l i⟩,
    fun π' hπ' ↦ huniq π' ⟨hπ'.1, hπ'.2.1, hπ'.2.2.1⟩⟩

/-- Joint non-vacuity instantiation on a non-degenerate three-node non-homogeneous network with
distinct pairwise delays (`T = 3`, `M = 2`) and pairwise distinct strict-interior parameters. -/
theorem nonvacuity_threeNode_nonHomo :
    let S := delayedPairwiseSchedule 3
    let hS := isFinitelyRecent_delayedPairwiseSchedule 3
    let S_mat : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then (1 / 2 : ℝ) else if j = 1 then 1 / 3 else 1 / 6)
      else if i = 1 then (if j = 0 then (1 / 4 : ℝ) else if j = 1 then 1 / 2 else 1 / 4)
      else (if j = 0 then (1 / 5 : ℝ) else if j = 1 then 2 / 5 else 2 / 5)
    let c₁ : Fin 3 → ℝ := fun i ↦ if i = 0 then (1 / 5 : ℝ) else if i = 1 then 1 / 4 else 3 / 10
    let c₂ : Fin 3 → ℝ := fun i ↦ if i = 0 then (1 / 10 : ℝ) else if i = 1 then 3 / 20 else 1 / 5
    let hsto : S_mat ∈ Matrix.rowStochastic ℝ (Fin 3) := by
      rw [Matrix.mem_rowStochastic_iff_sum]
      exact ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [S_mat] <;> norm_num,
        fun i ↦ by fin_cases i <;> simp [S_mat, Fin.sum_univ_three] <;> norm_num⟩
    let hX₀ : (0 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1 := by norm_num
    let hsi : IsStrictInterior S.memorySize c₁ c₂ := by
      rw [delayedPairwiseSchedule_memorySize, isStrictInterior_def]
      refine ⟨fun i K hK ↦ ?_, fun i ↦ by fin_cases i <;> simp [c₂] <;> norm_num⟩
      have hK2 : (K : ℝ) ≤ 2 := by exact_mod_cast hK
      have _ : (0 : ℝ) ≤ K := Nat.cast_nonneg K
      fin_cases i <;> simp [c₁, c₂] <;> constructor <;> linarith
    let hnh := hsi.isNonHomoFeasible
    let hpre : ∀ i : Fin 3, ∀ K < S.activationTime,
        0 ≤ c₁ i + c₂ i * K ∧ c₁ i + c₂ i * K ≤ 1 := fun i K hK ↦ by
      rw [delayedPairwiseSchedule_activationTime] at hK
      have hle : K ≤ S.memorySize := by rw [delayedPairwiseSchedule_memorySize]; omega
      exact ⟨(hsi.1 i K hle).1.le, (hsi.1 i K hle).2.le⟩
    Tendsto (fun t ↦ opinionBelief hS hsto hX₀ hpre hnh t) atTop
        (𝓝 (nonHomoFixedPt S_mat 2 c₁ c₂)) ∧
      (∀ i : Fin 3, nonHomoFixedPt S_mat 2 c₁ c₂ i < nonHomoFixedPt S_mat 3 c₁ c₂ i) ∧
      ∃! π : WindowState 3 (memoryDepth S + 1) → ℝ,
        (∀ w, 0 < π w) ∧ (∑ w, π w = 1) ∧
          π ᵥ* concatTransitionMatrix S S_mat c₁ c₂ = π := by
  intro S hS S_mat c₁ c₂ hsto hX₀ hsi hnh hpre
  exact ⟨tendsto_opinionBelief_nonHomo hS hsto hX₀ hpre hnh,
    fun i ↦ nonHomoFixedPt_strictMono_memorySize hsto
      (fun j ↦ by fin_cases j <;> simp [c₁]) (fun j ↦ by fin_cases j <;> simp [c₂])
      (by norm_num : (2 : ℕ) < 3) (fun j ↦ by fin_cases j <;> simp [c₂] <;> norm_num) i,
    existsUnique_stationary_concatTransitionMatrix hS hsto hsi⟩

/-- Non-vacuity instantiation of `oneBot_fixedPt_gt_iff` on a two-node network with multi-hop bot
reachability (`EveryNodeReachesBot` with zero direct bot weight on node `1`). -/
theorem nonvacuity_oneBot_reachability :
    let G : BotNetwork 2 1 :=
      { regMatrix := Matrix.of fun i j ↦
          if i = 0 then (if j = 0 then (1 / 2 : ℝ) else 1 / 4) else (1 / 2 : ℝ)
        botMatrix := Matrix.of fun i _ ↦ if i = 0 then (1 / 4 : ℝ) else 0
        strength := fun _ ↦ (3 / 4 : ℝ) }
    IsStochasticBotNetwork G ∧ EveryBotInfluences G ∧ EveryNodeReachesBot G ∧
      IsHomogeneousFeasible 2 (1 / 5 : ℝ) (1 / 5 : ℝ) ∧
      ∀ i : Fin 2, homoFixedPtScalar 2 (1 / 5 : ℝ) (1 / 5 : ℝ) <
        G.fixedPt 2 (1 / 5 : ℝ) (1 / 5 : ℝ) i := by
  intro G
  have hG : IsStochasticBotNetwork G := by
    rw [isStochasticBotNetwork_def]
    refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [G],
      fun i _ ↦ by fin_cases i <;> simp [G],
      fun i ↦ by fin_cases i <;> simp [G]; norm_num, fun _ ↦ by simp [G]; norm_num⟩
  have hinf : EveryBotInfluences G := (everyBotInfluences_def _).mpr fun _ ↦ ⟨0, by simp [G]⟩
  have hreach : EveryNodeReachesBot G := (everyNodeReachesBot_def _).mpr fun i ↦ by
    fin_cases i; exacts [⟨0, 0, 0, by simp, by simp [G]⟩, ⟨0, 0, 1, by simp [G], by simp [G]⟩]
  have hfeas : IsHomogeneousFeasible 2 (1 / 5 : ℝ) (1 / 5 : ℝ) := by
    rw [isHomogeneousFeasible_iff_cases]; left; norm_num
  have hgt : homoFixedPtScalar 2 (1 / 5 : ℝ) (1 / 5 : ℝ) < G.strength 0 := by
    rw [homoFixedPtScalar_def]; simp [G]; norm_num
  exact ⟨hG, hinf, hreach, hfeas,
    (oneBot_fixedPt_gt_iff hG (by norm_num) hfeas (by norm_num) hreach).mpr hgt⟩

/-- Non-vacuity instantiation of `multiBot_fixedPt_eq_iff` and
`exists_opposing_bots_of_cancellation` on a genuinely opposing two-node, two-bot network with
strictly positive rank-1 bot-influence matrix. -/
theorem nonvacuity_twoBot_opposing_cancellation :
    let G : BotNetwork 2 2 :=
      { regMatrix := Matrix.of fun i j ↦
          if i = 0 then (1 / 4 : ℝ) else if j = 0 then (1 / 4 : ℝ) else 1 / 2
        botMatrix := Matrix.of fun i k ↦
          if i = 0 then (if k = 0 then (1 / 6 : ℝ) else 1 / 3)
          else (if k = 0 then (1 / 12 : ℝ) else 1 / 6)
        strength := ![5 / 6, 1 / 3] }
    IsStochasticBotNetwork G ∧ EveryBotInfluences G ∧
      IsHomogeneousFeasible 1 (1 / 4 : ℝ) (1 / 2 : ℝ) ∧
      G.fixedPt 1 (1 / 4 : ℝ) (1 / 2 : ℝ) = homoFixedPtVec 2 1 (1 / 4 : ℝ) (1 / 2 : ℝ) ∧
      ∃ k₁ k₂ : Fin 2, G.strength k₁ < homoFixedPtScalar 1 (1 / 4 : ℝ) (1 / 2 : ℝ) ∧
        homoFixedPtScalar 1 (1 / 4 : ℝ) (1 / 2 : ℝ) < G.strength k₂ := by
  intro G
  have hG : IsStochasticBotNetwork G := by
    rw [isStochasticBotNetwork_def]
    refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [G],
      fun i k ↦ by fin_cases i <;> fin_cases k <;> simp [G],
      fun i ↦ by fin_cases i <;> simp [G] <;> norm_num,
      fun k ↦ by fin_cases k <;> simp [G] <;> norm_num⟩
  have hinf : EveryBotInfluences G :=
    (everyBotInfluences_def _).mpr fun k ↦ by fin_cases k <;> exact ⟨0, by simp [G]⟩
  have hfeas : IsHomogeneousFeasible 1 (1 / 4 : ℝ) (1 / 2 : ℝ) := by
    rw [isHomogeneousFeasible_iff_cases]; left; norm_num
  have hcancel : G.botMatrix *ᵥ G.centeredStrength 1 (1 / 4 : ℝ) (1 / 2 : ℝ) = 0 := by
    ext i; fin_cases i <;>
      simp [G, Matrix.mulVec, dotProduct, Fin.sum_univ_two, BotNetwork.centeredStrength_apply,
        homoFixedPtScalar_def] <;> norm_num
  have hne : ∃ k : Fin 2, G.strength k ≠ homoFixedPtScalar 1 (1 / 4 : ℝ) (1 / 2 : ℝ) :=
    ⟨0, by simp [G, homoFixedPtScalar_def]; norm_num⟩
  exact ⟨hG, hinf, hfeas, (multiBot_fixedPt_eq_iff hG 1 (1 / 4 : ℝ) (by norm_num)).mpr hcancel,
    exists_opposing_bots_of_cancellation hG hinf 1 hcancel hne⟩

end NonVacuity

/-! ### 3. Compiling genuine-carrier counterexamples for source discrepancies -/

section ErrataCounterexamples

private lemma uniformHalf2_mem_rowStochastic :
    (Matrix.of fun (_ _ : Fin 2) ↦ (1 / 2 : ℝ)) ∈ Matrix.rowStochastic ℝ (Fin 2) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  exact ⟨fun _ _ ↦ by simp, fun _ ↦ by simp⟩

/-- Counterexample showing `memoryDepth S < S.activationTime` fails when `M = T`: for
`S = standardMemorySchedule 2 2 2`, `IsFinitelyRecent S` and `memoryDepth S = S.activationTime`. -/
theorem erratum_memoryDepth_eq_activationTime :
    let S := standardMemorySchedule 2 2 2
    IsFinitelyRecent S ∧ memoryDepth S = S.activationTime ∧
      ¬ memoryDepth S < S.activationTime := by
  intro S
  have hdepth : memoryDepth S = S.activationTime := by
    rw [memoryDepth_standardMemorySchedule (N := 2) (by norm_num) le_rfl,
      standardMemorySchedule_activationTime]
  exact ⟨isFinitelyRecent_standardMemorySchedule (by norm_num) le_rfl, hdepth, by omega⟩

/-- Counterexample showing the lag-1 mismatch of the literal `L`-block companion recursion: for
`N = 1`, `S = standardMemorySchedule 1 1 1`, `S_mat = 1`, `X₀ = 1 / 2`, `c₁ = 1 / 4`, `c₂ = 1 / 2`,
actual beliefs satisfy `P(1) = 1 / 2`, `P(2) = 1 / 4`, `P(3) = 1 / 2`, while the literal companion
step from `P(2)` predicts `3 / 8 ≠ 1 / 2`. -/
theorem erratum_literalCompanion_mismatch :
    let S := standardMemorySchedule 1 1 1
    let hS : IsFinitelyRecent S := isFinitelyRecent_standardMemorySchedule (by norm_num) le_rfl
    let hsto : (1 : Matrix (Fin 1) (Fin 1) ℝ) ∈ Matrix.rowStochastic ℝ (Fin 1) := by
      rw [Matrix.mem_rowStochastic_iff_sum]
      exact ⟨fun i j ↦ by fin_cases i; fin_cases j; simp,
        fun i ↦ by fin_cases i; simp [Matrix.one_apply]⟩
    let hX₀ : (0 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1 := by norm_num
    let hpre : ∀ _ : Fin 1, ∀ K < S.activationTime,
        0 ≤ (1 / 4 : ℝ) + (1 / 2 : ℝ) * K ∧ (1 / 4 : ℝ) + (1 / 2 : ℝ) * K ≤ 1 := fun _ K hK ↦ by
      have hK0 : K = 0 := by rw [standardMemorySchedule_activationTime] at hK; omega
      subst hK0; norm_num
    let hnh : IsNonHomoFeasible S.memorySize (fun _ : Fin 1 ↦ (1 / 4 : ℝ)) (fun _ ↦ (1 / 2 : ℝ)) :=
      fun _ ↦ by
        rw [standardMemorySchedule_memorySize, isHomogeneousFeasible_iff_cases]; left; norm_num
    opinionBelief hS hsto hX₀ hpre hnh 1 0 = 1 / 2 ∧
      opinionBelief hS hsto hX₀ hpre hnh 2 0 = 1 / 4 ∧
      opinionBelief hS hsto hX₀ hpre hnh 3 0 = 1 / 2 ∧
      (literalCompanion S (homoCoeffMatrix (1 / 2 : ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)) 1 *ᵥ
          (fun _ : Fin 1 × Fin 1 ↦ opinionBelief hS hsto hX₀ hpre hnh 2 0) +
          headBlockVec (d := 1) (fun _ : Fin 1 ↦ (1 / 4 : ℝ))) (0, 0) = 3 / 8 ∧
      (literalCompanion S (homoCoeffMatrix (1 / 2 : ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)) 1 *ᵥ
          (fun _ : Fin 1 × Fin 1 ↦ opinionBelief hS hsto hX₀ hpre hnh 2 0) +
          headBlockVec (d := 1) (fun _ : Fin 1 ↦ (1 / 4 : ℝ))) (0, 0) ≠
        opinionBelief hS hsto hX₀ hpre hnh 3 0 := by
  intro S hS hsto hX₀ hpre hnh
  have h1 : opinionBelief hS hsto hX₀ hpre hnh 1 0 = 1 / 2 :=
    opinionBelief_one hS hsto hX₀ hpre hnh 0
  have h2 : opinionBelief hS hsto hX₀ hpre hnh 2 0 = 1 / 4 := by
    rw [opinionBelief_eq_forcedBelief, forcedBelief_succ hS _ _ _ hX₀ hpre hnh 0 0,
      effectiveDrift_rowStochastic_zero hsto]
    rw [Fin.sum_univ_one, show S.sets 0 0 1 = ∅ by simp [S], Finset.sum_empty]; norm_num
  have h3 : opinionBelief hS hsto hX₀ hpre hnh 3 0 = 1 / 2 := by
    rw [opinionBelief_eq_forcedBelief, forcedBelief_succ hS _ _ _ hX₀ hpre hnh 1 0,
      effectiveDrift_rowStochastic_zero hsto]
    have hset : S.sets 0 0 2 = {1} := by simp only [S, standardMemorySchedule_sets]; decide
    have h1' : forcedBelief hS (S_mat := (1 : Matrix (Fin 1) (Fin 1) ℝ)) (b := 0)
        (Matrix.mem_rowStochastic_iff_sum.mp hsto).1 (fun _ ↦ le_rfl)
        (fun j ↦ by rw [Pi.zero_apply, add_zero, (Matrix.mem_rowStochastic_iff_sum.mp hsto).2 j])
        hX₀ hpre hnh 1 0 = 1 / 2 := by
      rw [← opinionBelief_eq_forcedBelief hS hsto hX₀ hpre hnh, h1]
    rw [Fin.sum_univ_one, hset, Finset.sum_singleton, h1']; simp; norm_num
  have hmem1 : 1 ∈ delayOffsets S 0 0 := (mem_delayOffsets _ _ _ _).mpr
    ⟨1, by simp [S, standardMemorySchedule_activationTime],
      by simp [S, standardMemorySchedule_activationTime]⟩
  have hlit :
      (literalCompanion S (homoCoeffMatrix (1 / 2 : ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)) 1 *ᵥ
          (fun _ : Fin 1 × Fin 1 ↦ opinionBelief hS hsto hX₀ hpre hnh 2 0) +
          headBlockVec (d := 1) (fun _ : Fin 1 ↦ (1 / 4 : ℝ))) (0, 0) = 3 / 8 := by
    rw [Pi.add_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_one,
      Fin.sum_univ_one, literalCompanion_def, blockCompanion_apply, literalBlockCoeffs_apply,
      homoCoeffMatrix_apply, indicatorMatrix_apply, headBlockVec_apply, h2]
    simp [hmem1]; norm_num
  exact ⟨h1, h2, h3, hlit, by rw [hlit, h3]; norm_num⟩

/-- Counterexample showing the swapped-superscript two-node non-homogeneous formula disagrees with
`nonHomoFixedPt` on a connected row-stochastic network with strict interior parameters. -/
theorem erratum_twoNode_nonHomo_swapped_superscripts :
    let S_mat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (1 / 2 : ℝ)
    let c₁ : Fin 2 → ℝ := fun _ ↦ (1 / 4 : ℝ)
    let c₂ : Fin 2 → ℝ := ![1 / 4, 1 / 2]
    S_mat ∈ Matrix.rowStochastic ℝ (Fin 2) ∧ IsStrictInterior 1 c₁ c₂ ∧
      nonHomoFixedPt S_mat 1 c₁ c₂ 0 = 7 / 20 ∧
      ((1 - c₂ 1 * S_mat 1 1) * c₁ 0 + c₂ 1 * c₁ 1 * S_mat 0 1) /
          ((1 - c₂ 0 * S_mat 0 0) * (1 - c₂ 1 * S_mat 1 1) -
            c₂ 0 * c₂ 1 * S_mat 0 1 * S_mat 1 0) ≠
        nonHomoFixedPt S_mat 1 c₁ c₂ 0 := by
  intro S_mat c₁ c₂
  have hsto : S_mat ∈ Matrix.rowStochastic ℝ (Fin 2) := uniformHalf2_mem_rowStochastic
  have hsi : IsStrictInterior 1 c₁ c₂ := by
    rw [isStrictInterior_def]
    refine ⟨fun i K hK ↦ ?_, fun i ↦ by fin_cases i <;> simp [c₂] <;> norm_num⟩
    have hK1 : (K : ℝ) ≤ 1 := by exact_mod_cast hK
    have _ : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    fin_cases i <;> simp [c₁, c₂] <;> constructor <;> linarith
  have hfp0 : nonHomoFixedPt S_mat 1 c₁ c₂ 0 = 7 / 20 := by
    rw [nonHomoFixedPt_fin_two_one_memory_zero hsto c₁
      (fun i ↦ by fin_cases i <;> simp [c₂] <;> norm_num)]
    simp [S_mat, c₁, c₂]; norm_num
  exact ⟨hsto, hsi, hfp0, by rw [hfp0]; simp [S_mat, c₁, c₂]; norm_num⟩

/-- Counterexample showing strictly positive drift `c₁ > 0` alone does not guarantee irreducibility
of `concatTransitionMatrix`: when `c₁ = c₂ = 1 / 2` and `M = 1`, the all-true state is absorbing. -/
theorem erratum_pos_drift_not_irreducible :
    let S := standardMemorySchedule 2 1 1
    let S_mat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (1 / 2 : ℝ)
    let c₁ : Fin 2 → ℝ := fun _ ↦ (1 / 2 : ℝ)
    let c₂ : Fin 2 → ℝ := fun _ ↦ (1 / 2 : ℝ)
    let w_allTrue : WindowState 2 (memoryDepth S + 1) := fun _ _ ↦ true
    IsFinitelyRecent S ∧ S_mat ∈ Matrix.rowStochastic ℝ (Fin 2) ∧ (∀ i, 0 < c₁ i) ∧
      IsNonHomoFeasible S.memorySize c₁ c₂ ∧
      concatTransitionMatrix S S_mat c₁ c₂ w_allTrue w_allTrue = 1 ∧
      (∀ w', w' ≠ w_allTrue → concatTransitionMatrix S S_mat c₁ c₂ w_allTrue w' = 0) ∧
      ¬ (concatTransitionMatrix S S_mat c₁ c₂).IsIrreducible := by
  intro S S_mat c₁ c₂ w_allTrue
  have hS : IsFinitelyRecent S := isFinitelyRecent_standardMemorySchedule (by norm_num) le_rfl
  have hsto : S_mat ∈ Matrix.rowStochastic ℝ (Fin 2) := uniformHalf2_mem_rowStochastic
  have hnh : IsNonHomoFeasible S.memorySize c₁ c₂ := fun _ ↦ by
    rw [standardMemorySchedule_memorySize, isHomogeneousFeasible_iff_cases]; left; norm_num
  have hstep : ∀ i : Fin 2, windowStepProb S S_mat c₁ c₂ w_allTrue i = 1 := fun i ↦ by
    rw [windowStepProb_def]
    have hsum : ∀ j : Fin 2,
        ∑ m : Fin (memoryDepth S),
          indicatorMatrix S (m.1 + 1) i j * (if w_allTrue m.succ j then (1 : ℝ) else 0) = 1 :=
      fun j ↦ by simpa [w_allTrue, S, standardMemorySchedule_memorySize] using
        hS.sum_indicatorMatrix_fin i j
    simp only [hsum, S_mat, Matrix.of_apply, c₁, c₂, Fin.sum_univ_two]; norm_num
  have hself : concatTransitionMatrix S S_mat c₁ c₂ w_allTrue w_allTrue = 1 := by
    rw [concatTransitionMatrix_apply_of_isShiftCompatible S S_mat c₁ c₂
      ((isShiftCompatible_iff _ _).mpr fun _ ↦ rfl)]
    exact Finset.prod_eq_one fun i _ ↦ by simp [hstep i, w_allTrue]
  have hoff : ∀ w', w' ≠ w_allTrue → concatTransitionMatrix S S_mat c₁ c₂ w_allTrue w' = 0 := by
    intro w' hne
    by_cases hc : IsShiftCompatible w_allTrue w'
    · rw [concatTransitionMatrix_apply_of_isShiftCompatible S S_mat c₁ c₂ hc]
      have h0 : ∃ i : Fin 2, w' 0 i = false := by
        by_contra hall; push Not at hall; apply hne; ext l i
        refine Fin.cases (Bool.eq_true_of_not_eq_false (hall i))
          (fun m ↦ congrFun ((isShiftCompatible_iff _ _).mp hc m) i) l
      obtain ⟨i₀, hi₀⟩ := h0
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hstep i₀, hi₀])
    · exact concatTransitionMatrix_apply_of_not_isShiftCompatible S S_mat c₁ c₂ hc
  have hnotirr : ¬ (concatTransitionMatrix S S_mat c₁ c₂).IsIrreducible := fun hirr ↦ by
    let w_allFalse : WindowState 2 (memoryDepth S + 1) := fun _ _ ↦ false
    have hne : w_allFalse ≠ w_allTrue := fun h ↦ by
      have := congrFun (congrFun h 0) 0; simp [w_allFalse, w_allTrue] at this
    have hpow : ∀ m : ℕ, (concatTransitionMatrix S S_mat c₁ c₂ ^ m) w_allTrue w_allFalse = 0 := by
      intro m; induction m with
      | zero => simp [hne.symm]
      | succ m ih =>
        rw [pow_succ', Matrix.mul_apply]
        exact Finset.sum_eq_zero fun z _ ↦ if hz : z = w_allTrue then by subst hz; rw [ih, mul_zero]
          else by rw [hoff z hz, zero_mul]
    obtain ⟨m, _, hm⟩ := (Matrix.hasAccess_def _ _ _).mp (hirr.hasAccess w_allTrue w_allFalse)
    linarith [hpow m]
  exact ⟨hS, hsto, fun _ ↦ by norm_num, hnh, hself, hoff, hnotirr⟩

/-- Counterexample showing the joint all-slots event sum over `w` with `∀ l, w l 0 = true` is
strictly smaller than the single-slot stationary marginal equal to `nonHomoFixedPt`. -/
theorem erratum_joint_event_lt_marginal :
    let S := standardMemorySchedule 1 1 1
    let S_mat : Matrix (Fin 1) (Fin 1) ℝ := 1
    let c₁ : Fin 1 → ℝ := fun _ ↦ (1 / 4 : ℝ)
    let c₂ : Fin 1 → ℝ := fun _ ↦ (1 / 2 : ℝ)
    IsFinitelyRecent S ∧ S_mat ∈ Matrix.rowStochastic ℝ (Fin 1) ∧
      IsStrictInterior S.memorySize c₁ c₂ ∧ nonHomoFixedPt S_mat S.memorySize c₁ c₂ 0 = 1 / 2 ∧
      ∀ π : WindowState 1 (memoryDepth S + 1) → ℝ,
        (∀ w, 0 < π w) → (∑ w, π w = 1) → π ᵥ* concatTransitionMatrix S S_mat c₁ c₂ = π →
        (∑ w : WindowState 1 (memoryDepth S + 1), if ∀ l, w l 0 = true then π w else 0) <
          nonHomoFixedPt S_mat S.memorySize c₁ c₂ 0 := by
  intro S S_mat c₁ c₂
  have hS : IsFinitelyRecent S := isFinitelyRecent_standardMemorySchedule (by norm_num) le_rfl
  have hsto : S_mat ∈ Matrix.rowStochastic ℝ (Fin 1) := by
    rw [Matrix.mem_rowStochastic_iff_sum]
    exact ⟨fun i j ↦ by fin_cases i; fin_cases j; simp [S_mat],
      fun i ↦ by fin_cases i; simp [S_mat]⟩
  have hsi : IsStrictInterior S.memorySize c₁ c₂ := by
    rw [isStrictInterior_def]
    refine ⟨fun _ K hK ↦ ?_, fun _ ↦ by simp [S, c₂, standardMemorySchedule_memorySize]; norm_num⟩
    have hK1 : (K : ℝ) ≤ 1 := by rw [standardMemorySchedule_memorySize] at hK; exact_mod_cast hK
    have _ : (0 : ℝ) ≤ K := Nat.cast_nonneg K; simp only [c₁, c₂]; constructor <;> linarith
  have hfp : nonHomoFixedPt S_mat S.memorySize c₁ c₂ 0 = 1 / 2 := by
    rw [nonHomoFixedPt_const_eq_homoFixedPtVec S.memorySize hsto (1 / 4 : ℝ)
      (by simp [S, standardMemorySchedule_memorySize]; norm_num),
      homoFixedPtVec_apply, homoFixedPtScalar_def, standardMemorySchedule_memorySize]; norm_num
  refine ⟨hS, hsto, hsi, hfp, fun π hpos hsum hstat ↦ ?_⟩
  rw [← stationary_marginal_eq_nonHomoFixedPt hS hsto hsi.isNonHomoFeasible hsum hstat 0 0]
  have hdepth : 0 < memoryDepth S := hS.memoryDepth_pos
  let w₀ : WindowState 1 (memoryDepth S + 1) := fun l _ ↦ decide (l.1 = 0)
  refine Finset.sum_lt_sum (fun w _ ↦ ?_) ⟨w₀, Finset.mem_univ w₀, ?_⟩
  · split_ifs with hall h0
    exacts [le_rfl, absurd (hall 0) h0, (hpos w).le, le_rfl]
  · have hnot : ¬ ∀ l : Fin (memoryDepth S + 1), w₀ l 0 = true := fun hall ↦ by
      have h1 := hall ⟨1, by omega⟩; simp [w₀] at h1
    have h0 : w₀ 0 0 = true := by simp [w₀]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, ite_eq_left_iff.mpr fun h ↦ absurd h0 h]
    exact hpos w₀

/-- Counterexamples to the three intermediate discrepancies in the complete-network varying-bot
derivation: (a) omitting bot forcing in the fixed-point equation, (b) replacing `-c₂ M u 1ᵀ` by
`+u (√(c₂ M) 1)ᵀ` in the Sherman–Morrison rank-1 decomposition, and (c) threshold inequality
reversal at a zero-bot-weight node when `c₂ < 0`. -/
theorem erratum_completeVaryingBot_intermediate :
    let α : Fin 2 → ℝ := ![1 / 4, 1 / 2]
    let G := completeVaryingBotNetwork α (1 / 2 : ℝ)
    let B : Matrix (Fin 2) (Fin 2) ℝ :=
      (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
        (1 / 4 : ℝ) • Matrix.vecMulVec (fun i ↦ 1 - α i) (fun _ ↦ 1)
    let αNeg : Fin 2 → ℝ := ![0, 1 / 2]
    let GNeg := completeVaryingBotNetwork αNeg (1 / 5 : ℝ)
    IsStochasticBotNetwork G ∧ EveryBotInfluences G ∧
      IsHomogeneousFeasible 1 (1 / 4 : ℝ) (1 / 4 : ℝ) ∧
      ((2 * (1 / 4 : ℝ)) • (B⁻¹ *ᵥ (fun i ↦ 1 - α i)) ≠ G.fixedPt 1 (1 / 4 : ℝ) (1 / 4 : ℝ)) ∧
      ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
          Matrix.vecMulVec (fun i ↦ 1 - α i) (fun _ ↦ Real.sqrt (1 / 4 : ℝ)) ≠ B) ∧
      IsStochasticBotNetwork GNeg ∧ EveryBotInfluences GNeg ∧
      IsHomogeneousFeasible 1 (1 / 2 : ℝ) (-1 / 4 : ℝ) ∧
      GNeg.strength 0 < homoFixedPtScalar 1 (1 / 2 : ℝ) (-1 / 4 : ℝ) ∧
      homoFixedPtScalar 1 (1 / 2 : ℝ) (-1 / 4 : ℝ) < GNeg.fixedPt 1 (1 / 2 : ℝ) (-1 / 4 : ℝ) 0 := by
  intro α G B αNeg GNeg
  have hα : ∀ i : Fin 2, 0 ≤ α i ∧ α i ≤ 1 := fun i ↦ by fin_cases i <;> simp [α] <;> norm_num
  have hBinv : B⁻¹ = (2 : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
      ((1 / 4 * (1 : ℕ)) / ((2 : ℝ) * ((2 : ℝ) + (1 / 4) * (1 : ℕ) *
        ((∑ k : Fin 2, α k) - (2 : ℝ))))) • Matrix.vecMulVec (fun i ↦ 1 - α i) (fun _ ↦ 1) := by
    simpa [B] using inv_smul_one_sub_completeVaryingBot (by norm_num : 0 < 2) hα 1
      (c₂ := 1 / 4) (by norm_num)
  have hpartA :
      (2 * (1 / 4 : ℝ)) • (B⁻¹ *ᵥ (fun i ↦ 1 - α i)) ≠ G.fixedPt 1 (1 / 4 : ℝ) (1 / 4 : ℝ) := by
    intro heq; have h0 := congrFun heq 0
    have hlhs : ((2 * (1 / 4 : ℝ)) • (B⁻¹ *ᵥ (fun i ↦ 1 - α i))) 0 = 2 / 9 := by
      rw [Pi.smul_apply, smul_eq_mul, hBinv, Matrix.add_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
        smul_eq_mul, smul_eq_mul, Matrix.mulVec, dotProduct]
      simp [Fin.sum_univ_two, Matrix.vecMulVec_apply, α]; norm_num
    have hrhs : G.fixedPt 1 (1 / 4 : ℝ) (1 / 4 : ℝ) 0 = 7 / 18 := by
      rw [completeVaryingBot_fixedPt_apply (by norm_num : 0 < 2) hα (1 / 2 : ℝ) 1 (1 / 4 : ℝ)
        (by norm_num) 0, Finset.sum_erase_eq_sub (Finset.mem_univ (0 : Fin 2))]
      simp [Fin.sum_univ_two, α]; norm_num
    linarith
  have hpartB :
      (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        Matrix.vecMulVec (fun i ↦ 1 - α i) (fun _ ↦ Real.sqrt (1 / 4 : ℝ)) ≠ B := by
    intro heq; have h01 := congrFun (congrFun heq 0) 1
    have hsqrt : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [Matrix.add_apply, Matrix.vecMulVec_apply, hsqrt] at h01
    simp [B, Matrix.vecMulVec_apply, α] at h01; norm_num at h01
  have hαNeg : ∀ i : Fin 2, 0 ≤ αNeg i ∧ αNeg i ≤ 1 := fun i ↦ by
    fin_cases i <;> simp [αNeg]; norm_num
  have hrevNeg :
      homoFixedPtScalar 1 (1 / 2 : ℝ) (-1 / 4 : ℝ) < GNeg.fixedPt 1 (1 / 2 : ℝ) (-1 / 4 : ℝ) 0 := by
    rw [homoFixedPtScalar_def,
      completeVaryingBot_fixedPt_apply (by norm_num : 0 < 2) hαNeg (1 / 5 : ℝ) 1 (1 / 2 : ℝ)
        (by norm_num) 0, Finset.sum_erase_eq_sub (Finset.mem_univ (0 : Fin 2))]
    simp [Fin.sum_univ_two, αNeg]; norm_num
  exact ⟨isStochasticBotNetwork_completeVaryingBot (by norm_num) hα (by norm_num),
    (everyBotInfluences_def _).mpr fun _ ↦ ⟨0, by simp [G, α]⟩,
    by rw [isHomogeneousFeasible_iff_cases]; left; norm_num, hpartA, hpartB,
    isStochasticBotNetwork_completeVaryingBot (by norm_num) hαNeg (by norm_num),
    (everyBotInfluences_def _).mpr fun _ ↦ ⟨1, by simp [GNeg, αNeg]⟩,
    by rw [isHomogeneousFeasible_iff_cases]; right; norm_num,
    by rw [homoFixedPtScalar_def]; simp [GNeg]; norm_num, hrevNeg⟩

/-- Counterexample showing strict entrywise shift fails without `EveryNodeReachesBot`: when node
`0` is isolated from the bot (`regMatrix` row `0` is `[1, 0]` and `botMatrix 0 0 = 0`), all other
hypotheses hold with `p^{(*)} < η_B`, yet node `0` remains fixed at `p^{(*)}`. -/
theorem erratum_oneBot_without_reachability :
    let G : BotNetwork 2 1 :=
      { regMatrix := Matrix.of fun i j ↦
          if i = 0 then (if j = 0 then (1 : ℝ) else 0) else (if j = 0 then (1 / 2 : ℝ) else 0)
        botMatrix := Matrix.of fun i _ ↦ if i = 0 then (0 : ℝ) else 1 / 2
        strength := fun _ ↦ (3 / 4 : ℝ) }
    IsStochasticBotNetwork G ∧ EveryBotInfluences G ∧
      IsHomogeneousFeasible 1 (1 / 4 : ℝ) (1 / 2 : ℝ) ∧ (0 : ℝ) < 1 / 2 ∧
      homoFixedPtScalar 1 (1 / 4 : ℝ) (1 / 2 : ℝ) < G.strength 0 ∧
      G.fixedPt 1 (1 / 4 : ℝ) (1 / 2 : ℝ) 0 = homoFixedPtScalar 1 (1 / 4 : ℝ) (1 / 2 : ℝ) ∧
      ¬ (∀ i : Fin 2,
          homoFixedPtScalar 1 (1 / 4 : ℝ) (1 / 2 : ℝ) < G.fixedPt 1 (1 / 4 : ℝ) (1 / 2 : ℝ) i) ∧
      ¬ EveryNodeReachesBot G := by
  intro G
  have hG : IsStochasticBotNetwork G := by
    rw [isStochasticBotNetwork_def]
    refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [G],
      fun i _ ↦ by fin_cases i <;> simp [G],
      fun i ↦ by fin_cases i <;> simp [G]; norm_num, fun _ ↦ by simp [G]; norm_num⟩
  have hfp0 :
      G.fixedPt 1 (1 / 4 : ℝ) (1 / 2 : ℝ) 0 = homoFixedPtScalar 1 (1 / 4 : ℝ) (1 / 2 : ℝ) := by
    rw [twoNodes_oneBot_fixedPt_zero hG 1 (1 / 4 : ℝ) (by norm_num), twoNodeBotDet_def,
      homoFixedPtScalar_def]; simp [G]
  have h00 : G.regMatrix 0 0 = 1 := by simp [G]
  have h01 : G.regMatrix 0 1 = 0 := by simp [G]
  have hpow01 : ∀ m : ℕ, (G.regMatrix ^ m) 0 1 = 0 := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', Matrix.mul_apply, Fin.sum_univ_two, h00, h01, one_mul, zero_mul, add_zero, ih]
  have hnotreach : ¬ EveryNodeReachesBot G := fun hreach ↦ by
    obtain ⟨j, k, m, hm, hbot⟩ := (everyNodeReachesBot_def G).mp hreach 0
    fin_cases j
    · simp [G] at hbot
    · change 0 < (G.regMatrix ^ m) 0 1 at hm; linarith [hpow01 m]
  exact ⟨hG, (everyBotInfluences_def G).mpr fun _ ↦ ⟨1, by simp [G]⟩,
    by rw [isHomogeneousFeasible_iff_cases]; left; norm_num, by norm_num,
    by rw [homoFixedPtScalar_def]; simp [G]; norm_num,
    hfp0, fun hall ↦ (lt_irrefl _) (hfp0 ▸ hall 0), hnotreach⟩

/-- Counterexample showing the determinant formula for `twoBotsCoeffMatrix` requires a minus sign
on `G.regMatrix 0 1 * G.regMatrix 1 0` rather than a plus sign. -/
theorem erratum_twoBots_det_sign :
    let G : BotNetwork 2 2 :=
      { regMatrix := Matrix.of fun _ _ ↦ (1 / 4 : ℝ)
        botMatrix := Matrix.of fun i k ↦ if i = k then (1 / 2 : ℝ) else 0
        strength := ![1 / 4, 3 / 4] }
    IsStochasticBotNetwork G ∧ EveryBotInfluences G ∧
      (twoBotsCoeffMatrix G 1 (1 / 2 : ℝ)).det ≠
        (G.botMatrix 0 0 * G.botMatrix 1 1 - G.botMatrix 0 1 * G.botMatrix 1 0) *
          (1 - (1 / 2 : ℝ) * 1 * (G.regMatrix 0 0 + G.regMatrix 1 1) +
            ((1 / 2 : ℝ) * 1) ^ 2 *
              (G.regMatrix 0 0 * G.regMatrix 1 1 + G.regMatrix 0 1 * G.regMatrix 1 0)) := by
  intro G
  have hG : IsStochasticBotNetwork G := by
    rw [isStochasticBotNetwork_def]
    refine ⟨fun _ _ ↦ by simp [G], fun i k ↦ by fin_cases i <;> fin_cases k <;> simp [G],
      fun i ↦ by fin_cases i <;> simp [G] <;> norm_num,
      fun k ↦ by fin_cases k <;> simp [G] <;> norm_num⟩
  have hinf : EveryBotInfluences G := (everyBotInfluences_def G).mpr fun k ↦ by
    fin_cases k; exacts [⟨0, by simp [G]⟩, ⟨1, by simp [G]⟩]
  exact ⟨hG, hinf, by rw [det_twoBotsCoeffMatrix]; simp [G]⟩

end ErrataCounterexamples
end Papers.arxiv_2608_10491
