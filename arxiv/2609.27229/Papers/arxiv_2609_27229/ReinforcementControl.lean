module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruoyu Hu, Feng Bao, Zezhong Zhang, Yanzhao
   Cao, Guannan Zhang, "Data-Assimilation-Assisted Reinforcement Learning for Power Grid Control
   under Load Uncertainty", arXiv:2609.27229 (v1), https://arxiv.org/abs/2609.27229. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical models,
   equations, and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2609_27229.DCPowerFlow
public import Papers.arxiv_2609_27229.EnsembleScoreFilter
public import Papers.arxiv_2609_27229.LoadAssimilation
public import Papers.arxiv_2609_27229.StorageProtection

/-!
# Data-Assimilation-Assisted Reinforcement Learning Control (`arXiv:2609.27229v1`)

Formalization of the sequential discrete reinforcement-learning grid control environment,
renewable generation persistence, discrete 20-MW generator dispatch and greedy quantization,
187-D structured PPO observations with load-channel modularity, warning/overload severity metrics,
the PPO step reward and rollout return, exact two-sided Wilcoxon signed-rank tail probabilities,
and the 36-substation, 59-line, 37-load, 22-generator, 1-storage closed-loop witness from
`arXiv:2609.27229v1`.

## Main declarations
- **Actions & quantization**: `exp2DispatchableBus`, `injective_exp2DispatchableBus`,
  `exp2StorageBus`, `exp2InitialEnergy`, `renewableFractionStep`, `renewablePowerFromFrac`,
  `abs_renewableFractionStep_zero_sub_mean`, `ppoGeneratorLevel`, `range_ppoGeneratorLevel`,
  `PpoAction`, `ppoActionEquiv`, `card_ppoAction`, `ppoTotalDispatch`, `greedyStepCount`,
  `greedyDiscreteGenLevels`, `abs_greedyDiscreteDispatch_sub_le_ten`,
  `greedyDiscreteGenLevels_minimizes_mismatch`, `greedyDiscreteDispatch_absorbed_by_exp2Storage`,
  `isPowerBalanced_busInjection_passiveStorage_iff`, `applyPpoReconnection`,
  `applyPpoReconnection_selected_online_iff_of_offline`.
- **187-D PPO observation**: `ppoObservation_block_dim_sum`, `PpoObservation`,
  `ppoObservationEquiv`, `PpoObservation.withReplacedLoadBlock`,
  `ppoObservationEquiv_visibleLoad_of_lt_37`,
  `ppoObservationEquiv_visibleLoad_mode_invariant_of_ge_37`, `timeOfDaySin`, `timeOfDayCos`.
- **Overload severity & PPO reward**: `offlineLineCount`, `offlineLineFraction`,
  `warningLineCount`, `overloadLineCount`, `overloadedLineFraction`, `overloadSeverity`,
  `overloadLineCount_le_warningLineCount`, `overloadSeverity_eq_zero_iff`, `PpoStepMetrics`,
  `paperStoragePowerScale`, `paperEvalHorizon`, `ppoMismatchTerminationTol`, `ppoStepReward`,
  `ppoRolloutReturn`, `ppoStepReward_le_one`, `ppoRolloutReturn_le_paperEvalHorizon`,
  `ppoStepReward_eq_one_iff`, `ppoStepReward_le_neg_forty_nine_of_terminated`,
  `ppoStepReward_strict_anti_mismatch`.
- **Wilcoxon tail probabilities & 36-bus witness**: `wilcoxonPosRankSum`, `wilcoxonNegRankSum`,
  `wilcoxonTotalRankSum`, `wilcoxonMinRankStat`, `wilcoxonTwoSidedPValue`,
  `wilcoxonTwoSidedPValue_ten_zero`, `abs_wilcoxonTwoSidedPValue_ten_zero_sub`,
  `wilcoxonTwoSidedPValue_ten_three`, `abs_wilcoxonTwoSidedPValue_ten_three_sub`,
  `wilcoxonMinRankStat_nine_of_ten_rank_three`, `evalGreedyControlStep`,
  `exists_intended_domain_36bus_rl_ensf_witness`.

## Source correspondence
- `main.tex` (`arXiv:2609.27229v1`), `\label{sec:ppo_results}`:
  `\label{eq:ppo_generator_levels}` (`ppoGeneratorLevel`), `\label{eq:ppo_action}` (`PpoAction`,
  `card_ppoAction`, `greedyDiscreteGenLevels`), `\label{eq:ppo_observation}` (`PpoObservation`,
  `ppoObservationEquiv`), `\label{eq:overload_severity}` (`overloadSeverity`),
  `\label{eq:ppo_reward}` (`ppoStepReward`, `ppoStepReward_eq_one_iff`), and
  `\label{eq:ppo_load_stress}` (`wilcoxonTwoSidedPValue_ten_zero`,
  `wilcoxonTwoSidedPValue_ten_three`, `exists_intended_domain_36bus_rl_ensf_witness`).
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2609_27229

namespace PowerGrid

/-! ### 1. Generator Substations, Renewable Process, Discrete Actions, and Greedy Dispatch -/

section GeneratorAndActionSpace

/-- Zero-indexed substation locations of the 10 dispatchable generators (1-indexed substations
$1, 7, 9, 13, 16, 23, 27, 29, 32, 35$). -/
def exp2DispatchableBus : Fin 10 → Fin 36 := ![0, 6, 8, 12, 15, 22, 26, 28, 31, 34]
lemma exp2DispatchableBus_def :
    exp2DispatchableBus = ![0, 6, 8, 12, 15, 22, 26, 28, 31, 34] := rfl
/-- The 10 dispatchable generator substation indices are strictly increasing. -/
theorem strictMono_exp2DispatchableBus : StrictMono exp2DispatchableBus := by decide
/-- Distinct dispatchable generators occupy distinct substations. -/
theorem injective_exp2DispatchableBus : Function.Injective exp2DispatchableBus :=
  strictMono_exp2DispatchableBus.injective

/-- Zero-indexed substation location (`15`) of the energy storage device (1-indexed $16$). -/
def exp2StorageBus : Fin 36 := 15
lemma exp2StorageBus_def : exp2StorageBus = 15 := rfl
@[simp, grind =] lemma exp2StorageBus_val : exp2StorageBus.val = 15 := rfl
/-- Dispatchable generator `4` (substation $16$) is co-located with `exp2StorageBus`. -/
@[simp, grind =]
theorem exp2DispatchableBus_four_eq_storageBus : exp2DispatchableBus 4 = exp2StorageBus := rfl

/-- Initial stored energy $E_0 = 500\;\mathrm{MWh}$ in Experiment 2. -/
noncomputable def exp2InitialEnergy : ℝ := 500
lemma exp2InitialEnergy_def : exp2InitialEnergy = 500 := rfl
/-- Maximum active power output $60\;\mathrm{MW}$ of each renewable-like generator. -/
noncomputable def renMaxOutput : ℝ := 60
lemma renMaxOutput_def : renMaxOutput = 60 := rfl
/-- Temporal persistence coefficient $0.97$ of the renewable-like operating fraction. -/
noncomputable def renPersistence : ℝ := 0.97
lemma renPersistence_def : renPersistence = 0.97 := rfl
/-- Mean operating fraction $0.5$ of each renewable-like generator. -/
noncomputable def renMeanFraction : ℝ := 0.5
lemma renMeanFraction_def : renMeanFraction = 0.5 := rfl
/-- Standard deviation $0.020$ of the common renewable-like perturbation. -/
noncomputable def renCommonShockStd : ℝ := 0.020
lemma renCommonShockStd_def : renCommonShockStd = 0.020 := rfl
/-- Standard deviation $0.025$ of the generator-specific renewable-like perturbation. -/
noncomputable def renIndivShockStd : ℝ := 0.025
lemma renIndivShockStd_def : renIndivShockStd = 0.025 := rfl
/-- Initial perturbation standard deviation $0.080$ of the renewable-like operating fraction. -/
noncomputable def renInitShockStd : ℝ := 0.080
lemma renInitShockStd_def : renInitShockStd = 0.080 := rfl

/-- Single-step clipped autoregressive update of a renewable-like generator's operating fraction. -/
noncomputable def renewableFractionStep (prevFrac commonShock indivShock : ℝ) : ℝ :=
  max 0 (min 1 (renMeanFraction + renPersistence * (prevFrac - renMeanFraction) +
    commonShock + indivShock))
lemma renewableFractionStep_def (prevFrac commonShock indivShock : ℝ) :
    renewableFractionStep prevFrac commonShock indivShock =
      max 0 (min 1 (renMeanFraction + renPersistence * (prevFrac - renMeanFraction) +
        commonShock + indivShock)) := rfl
/-- Realized active power output (in MW) of a renewable-like generator from `frac`. -/
noncomputable def renewablePowerFromFrac (frac : ℝ) : ℝ := renMaxOutput * max 0 (min 1 frac)
lemma renewablePowerFromFrac_def (frac : ℝ) :
    renewablePowerFromFrac frac = renMaxOutput * max 0 (min 1 frac) := rfl
/-- `renewableFractionStep` always lies in $[0, 1]$. -/
theorem renewableFractionStep_mem_Icc (prevFrac commonShock indivShock : ℝ) :
    renewableFractionStep prevFrac commonShock indivShock ∈ Set.Icc 0 1 :=
  ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩
/-- `renewablePowerFromFrac` always lies in $[0, 60]\;\mathrm{MW}$. -/
theorem renewablePowerFromFrac_mem_Icc (frac : ℝ) :
    renewablePowerFromFrac frac ∈ Set.Icc 0 60 := by
  rw [renewablePowerFromFrac_def, renMaxOutput_def]
  have h0 : 0 ≤ max 0 (min 1 frac) := le_max_left 0 _
  have h1 : max 0 (min 1 frac) ≤ 1 := max_le zero_le_one (min_le_left 1 _)
  exact ⟨by linarith, by linarith⟩
/-- Without shocks, `renMeanFraction = 0.5` is a fixed point of `renewableFractionStep`. -/
@[simp, grind =] theorem renewableFractionStep_fixed_point :
    renewableFractionStep renMeanFraction 0 0 = renMeanFraction := by
  rw [renewableFractionStep_def, renMeanFraction_def]; norm_num
/-- At `renMeanFraction = 0.5`, a renewable-like generator produces $30\;\mathrm{MW}$. -/
@[simp, grind =] theorem renewablePowerFromFrac_mean :
    renewablePowerFromFrac renMeanFraction = 30 := by
  rw [renewablePowerFromFrac_def, renMaxOutput_def, renMeanFraction_def]; norm_num

/-- Deterministic contraction of `renewableFractionStep` toward `renMeanFraction = 0.5` with exact
factor `renPersistence = 0.97` for every operating fraction `prevFrac ∈ [0, 1]`. -/
theorem abs_renewableFractionStep_zero_sub_mean {prevFrac : ℝ} (hFrac : prevFrac ∈ Set.Icc 0 1) :
    |renewableFractionStep prevFrac 0 0 - renMeanFraction| =
      renPersistence * |prevFrac - renMeanFraction| := by
  rcases hFrac with ⟨h0, h1⟩
  rw [renewableFractionStep_def, renMeanFraction_def, renPersistence_def]
  have hle1 : (0.5 : ℝ) + 0.97 * (prevFrac - 0.5) + 0 + 0 ≤ 1 := by norm_num; linarith
  have hge0 : (0 : ℝ) ≤ 0.5 + 0.97 * (prevFrac - 0.5) + 0 + 0 := by norm_num; linarith
  rw [min_eq_right hle1, max_eq_right hge0]
  have hSub : (0.5 : ℝ) + 0.97 * (prevFrac - 0.5) + 0 + 0 - 0.5 = 0.97 * (prevFrac - 0.5) := by
    ring
  rw [hSub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.97)]

/-- Discrete active power output $\mathcal{P}_g = \{0, 20, 40, 60, 80\}\;\mathrm{MW}$ for `k`. -/
noncomputable def ppoGeneratorLevel (k : Fin 5) : ℝ := 20 * (k.1 : ℝ)
lemma ppoGeneratorLevel_def (k : Fin 5) : ppoGeneratorLevel k = 20 * (k.1 : ℝ) := rfl
@[simp, grind =] lemma ppoGeneratorLevel_zero : ppoGeneratorLevel 0 = 0 := by
  simp [ppoGeneratorLevel]
@[simp, grind =] lemma ppoGeneratorLevel_one : ppoGeneratorLevel 1 = 20 := by
  norm_num [ppoGeneratorLevel]
@[simp, grind =] lemma ppoGeneratorLevel_two : ppoGeneratorLevel 2 = 40 := by
  norm_num [ppoGeneratorLevel]
@[simp, grind =] lemma ppoGeneratorLevel_three : ppoGeneratorLevel 3 = 60 := by
  norm_num [ppoGeneratorLevel]
@[simp, grind =] lemma ppoGeneratorLevel_four : ppoGeneratorLevel 4 = 80 := by
  norm_num [ppoGeneratorLevel]
/-- Strict monotonicity of the five discrete dispatchable generator active power levels. -/
theorem strictMono_ppoGeneratorLevel : StrictMono ppoGeneratorLevel := fun i j hij ↦ by
  rw [ppoGeneratorLevel_def, ppoGeneratorLevel_def]
  have hlt : (i.1 : ℝ) < (j.1 : ℝ) := Nat.cast_lt.mpr hij; linarith
/-- Every discrete generator active power level lies in $[0, 80]\;\mathrm{MW}$. -/
theorem ppoGeneratorLevel_mem_Icc (k : Fin 5) : ppoGeneratorLevel k ∈ Set.Icc 0 80 := by
  rw [ppoGeneratorLevel_def]
  have hk0 : (0 : ℝ) ≤ (k.1 : ℝ) := Nat.cast_nonneg k.1
  have hk4 : (k.1 : ℝ) ≤ 4 := by exact_mod_cast Nat.le_of_lt_succ k.2
  exact ⟨by linarith, by linarith⟩
/-- The image of `ppoGeneratorLevel` is $\{0, 20, 40, 60, 80\}$. -/
theorem range_ppoGeneratorLevel : Set.range ppoGeneratorLevel = {0, 20, 40, 60, 80} := by
  ext x; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨k, hk⟩ ↦ by subst hk; fin_cases k <;> simp, fun h ↦ ?_⟩
  rcases h with rfl | rfl | rfl | rfl | rfl
  exacts [⟨0, ppoGeneratorLevel_zero⟩, ⟨1, ppoGeneratorLevel_one⟩, ⟨2, ppoGeneratorLevel_two⟩,
    ⟨3, ppoGeneratorLevel_three⟩, ⟨4, ppoGeneratorLevel_four⟩]

/-- Discrete PPO control action $A_n = (a_{1,n}^g, \ldots, a_{10,n}^g, a_n^{\mathrm{rec}})$. -/
@[ext]
structure PpoAction where
  /-- Discrete active power level indices $a_{k,n}^g \in \{0, 1, 2, 3, 4\}$ of the 10 generators. -/
  genLevels : Fin 10 → Fin 5
  /-- Discrete reconnection action $a_n^{\mathrm{rec}} \in \{0, 1, \ldots, 59\}$. -/
  reconnection : Fin 60
  deriving DecidableEq

/-- Canonical equivalence between `PpoAction` and `(Fin 10 → Fin 5) × Fin 60`. -/
def ppoActionEquiv : PpoAction ≃ ((Fin 10 → Fin 5) × Fin 60) where
  toFun a := (a.genLevels, a.reconnection)
  invFun p := ⟨p.1, p.2⟩
  left_inv a := by cases a; rfl
  right_inv p := by cases p; rfl
@[simp, grind =] lemma ppoActionEquiv_apply (a : PpoAction) :
    ppoActionEquiv a = (a.genLevels, a.reconnection) := rfl
@[simp, grind =] lemma ppoActionEquiv_symm_apply (p : (Fin 10 → Fin 5) × Fin 60) :
    ppoActionEquiv.symm p = ⟨p.1, p.2⟩ := rfl
/-- Finite enumeration of `PpoAction` induced by `ppoActionEquiv`. -/
instance instFintypePpoAction : Fintype PpoAction :=
  Fintype.ofEquiv ((Fin 10 → Fin 5) × Fin 60) ppoActionEquiv.symm
/-- Exact cardinality $|A| = 5^{10} \times 60 = 585{,}937{,}500$ of `PpoAction`. -/
theorem card_ppoAction : Fintype.card PpoAction = 585937500 := by
  rw [Fintype.card_congr ppoActionEquiv, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin]; norm_num

/-- Total controllable active power dispatch $\sum_{k=1}^{10} P_g(a_{k,n}^g)$ (in MW). -/
noncomputable def ppoTotalDispatch (act : PpoAction) : ℝ :=
  ∑ i : Fin 10, ppoGeneratorLevel (act.genLevels i)
lemma ppoTotalDispatch_def (act : PpoAction) :
    ppoTotalDispatch act = ∑ i : Fin 10, ppoGeneratorLevel (act.genLevels i) := rfl
/-- Total controllable active power dispatch for any `PpoAction` lies in $[0, 800]\;\mathrm{MW}$. -/
theorem ppoTotalDispatch_mem_Icc (act : PpoAction) : ppoTotalDispatch act ∈ Set.Icc 0 800 := by
  rw [ppoTotalDispatch_def]
  refine ⟨Finset.sum_nonneg fun i _ ↦ (ppoGeneratorLevel_mem_Icc (act.genLevels i)).1, ?_⟩
  exact (Finset.sum_le_sum fun i _ ↦ (ppoGeneratorLevel_mem_Icc (act.genLevels i)).2).trans_eq
    (by norm_num)

/-- Clamped integer 20-MW step count $m \in \{0, \ldots, 40\}$ nearest to `target / 20`. -/
noncomputable def greedyStepCount (target : ℝ) : ℕ := min 40 ⌊(target + 10) / 20⌋₊
lemma greedyStepCount_def (t : ℝ) : greedyStepCount t = min 40 ⌊(t + 10) / 20⌋₊ := rfl
/-- `greedyStepCount target` never exceeds `40`. -/
theorem greedyStepCount_le_forty (target : ℝ) : greedyStepCount target ≤ 40 := min_le_left 40 _
/-- Greedy discrete generator level allocation across the 10 dispatchable generators. -/
noncomputable def greedyDiscreteGenLevels (target : ℝ) (i : Fin 10) : Fin 5 :=
  ⟨min 4 (greedyStepCount target - 4 * i.1), by omega⟩
lemma greedyDiscreteGenLevels_def (target : ℝ) (i : Fin 10) :
    greedyDiscreteGenLevels target i = ⟨min 4 (greedyStepCount target - 4 * i.1), by omega⟩ := rfl

private lemma sum_min_four_sub_four_mul :
    ∀ (n m : ℕ), m ≤ 4 * n → (∑ i : Fin n, min 4 (m - 4 * i.1)) = m
  | 0, m, hm => by simp; omega
  | n + 1, m, hm => by
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
    by_cases hle : m ≤ 4 * n
    · rw [sum_min_four_sub_four_mul n m hle]; omega
    · have hfull : ∀ i : Fin n, min 4 (m - 4 * i.1) = 4 := fun i ↦ by have hi := i.2; omega
      simp only [hfull, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; omega

/-- Summing `ppoGeneratorLevel` across `greedyDiscreteGenLevels target` yields
`20 * greedyStepCount target` MW. -/
theorem sum_ppoGeneratorLevel_greedyDiscreteGenLevels (target : ℝ) :
    (∑ i : Fin 10, ppoGeneratorLevel (greedyDiscreteGenLevels target i)) =
      20 * (greedyStepCount target : ℝ) := by
  simp_rw [ppoGeneratorLevel_def, greedyDiscreteGenLevels_def, ← Finset.mul_sum]; congr 1
  exact_mod_cast sum_min_four_sub_four_mul 10 (greedyStepCount target)
    (greedyStepCount_le_forty target)

/-- Exact 20-MW quantization bound: for every `target ∈ [0, 800]` MW, greedy discrete dispatch
matches `target` within at most $10\;\mathrm{MW}$. -/
theorem abs_greedyDiscreteDispatch_sub_le_ten {target : ℝ} (ht : target ∈ Set.Icc 0 800) :
    |(∑ i : Fin 10, ppoGeneratorLevel (greedyDiscreteGenLevels target i)) - target| ≤ 10 := by
  rcases ht with ⟨ht0, ht800⟩
  rw [sum_ppoGeneratorLevel_greedyDiscreteGenLevels, greedyStepCount_def]
  have harg_nn : 0 ≤ (target + 10) / 20 := by linarith
  have hlt41 : ⌊(target + 10) / 20⌋₊ < 41 := (Nat.floor_lt harg_nn).mpr (by linarith)
  rw [min_eq_right (Nat.le_of_lt_succ hlt41)]
  have hfl_le := Nat.floor_le harg_nn
  have hlt_fl := Nat.lt_floor_add_one ((target + 10) / 20)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Global mismatch optimality of `greedyDiscreteGenLevels` over all `act : PpoAction`. -/
theorem greedyDiscreteGenLevels_minimizes_mismatch (target : ℝ) (act : PpoAction) :
    |ppoTotalDispatch ⟨greedyDiscreteGenLevels target, 0⟩ - target| ≤
      |ppoTotalDispatch act - target| := by
  rw [ppoTotalDispatch_def, ppoTotalDispatch_def, sum_ppoGeneratorLevel_greedyDiscreteGenLevels]
  let k : ℕ := ∑ i : Fin 10, (act.genLevels i).1
  have hk_sum : (∑ i : Fin 10, ppoGeneratorLevel (act.genLevels i)) = 20 * (k : ℝ) := by
    simp_rw [ppoGeneratorLevel_def, ← Finset.mul_sum]; norm_cast
  rw [hk_sum]
  have hk_le : k ≤ 40 := (Finset.sum_le_sum fun i _ ↦
    Nat.le_of_lt_succ (act.genLevels i).2).trans (by norm_num)
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hk40_r : (k : ℝ) ≤ 40 := by exact_mod_cast hk_le
  by_cases hlow : target < -10
  · have hfl0 : ⌊(target + 10) / 20⌋₊ = 0 := Nat.floor_of_nonpos (by linarith)
    rw [greedyStepCount_def, hfl0, min_eq_right (Nat.zero_le 40), Nat.cast_zero, mul_zero,
      zero_sub, abs_neg, abs_of_neg (by linarith), abs_of_pos (by linarith)]; linarith
  · push Not at hlow
    by_cases hhigh : 800 < target
    · have hfl40 : 40 ≤ ⌊(target + 10) / 20⌋₊ := Nat.le_floor (by norm_num; linarith)
      rw [greedyStepCount_def, min_eq_left hfl40]; norm_num
      rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith
    · push Not at hhigh
      have harg_nn : 0 ≤ (target + 10) / 20 := by linarith
      let m := ⌊(target + 10) / 20⌋₊
      have hm_le40 : m ≤ 40 := Nat.le_of_lt_succ ((Nat.floor_lt harg_nn).mpr (by linarith))
      have hfl_le : (m : ℝ) ≤ (target + 10) / 20 := Nat.floor_le harg_nn
      have hlt_fl : (target + 10) / 20 < (m : ℝ) + 1 := Nat.lt_floor_add_one _
      have hm_err : |20 * (m : ℝ) - target| ≤ 10 := abs_le.mpr ⟨by linarith, by linarith⟩
      rw [greedyStepCount_def, min_eq_right hm_le40]
      rcases lt_trichotomy k m with hkm | hkm | hmk
      · have hkm1 : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hkm
        have habs : target - 20 * (k : ℝ) ≤ |20 * (k : ℝ) - target| := by
          rw [abs_sub_comm]; exact le_abs_self _
        linarith
      · rw [hkm]
      · have hmk1 : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hmk
        have habs : 20 * (k : ℝ) - target ≤ |20 * (k : ℝ) - target| := le_abs_self _
        linarith

/-- On `exp2StorageSpec` at `exp2InitialEnergy = 500` MWh, any `|surplus| ≤ 10` MW is completely
absorbed by passive storage with zero post-storage residual mismatch. -/
theorem residualPowerMismatch_exp2_initial_eq_zero_of_abs_le_ten {surplus : ℝ}
    (hSur : |surplus| ≤ 10) :
    residualPowerMismatch exp2StorageSpec exp2InitialEnergy surplus = 0 := by
  obtain ⟨hLow, hHigh⟩ := abs_le.mp hSur
  have hE0 : 0 ≤ exp2InitialEnergy := by rw [exp2InitialEnergy_def]; norm_num
  have hEcap : exp2InitialEnergy ≤ exp2StorageSpec.cap := by
    rw [exp2InitialEnergy_def, exp2StorageSpec_cap]; norm_num
  rw [residualPowerMismatch_eq_zero_iff isPhysicalStorageSpec_exp2StorageSpec hE0 hEcap]
  have hDis : maxFeasibleDischarge exp2StorageSpec exp2InitialEnergy = 1000 := by
    rw [maxFeasibleDischarge_def, exp2StorageSpec_maxDischarge, exp2StorageSpec_etaDischarge,
      exp2StorageSpec_dt, exp2InitialEnergy_def]; norm_num
  have hCh : maxFeasibleCharge exp2StorageSpec exp2InitialEnergy = 1000 := by
    rw [maxFeasibleCharge_def, exp2StorageSpec_maxCharge, exp2StorageSpec_cap,
      exp2StorageSpec_dt, exp2StorageSpec_etaCharge, exp2InitialEnergy_def]; norm_num
  rw [hDis, hCh]; exact ⟨by linarith, by linarith⟩

/-- On `exp2StorageSpec` at `exp2InitialEnergy = 500` MWh, any `|surplus| ≤ 10` MW keeps next-step
stored energy strictly inside `(0, exp2StorageSpec.cap)`. -/
theorem passiveNextEnergy_exp2_initial_mem_Ioo_of_abs_le_ten {surplus : ℝ} (hSur : |surplus| ≤ 10) :
    passiveNextEnergy exp2StorageSpec exp2InitialEnergy surplus ∈
      Set.Ioo 0 exp2StorageSpec.cap := by
  obtain ⟨hLow, hHigh⟩ := abs_le.mp hSur
  let ch := passiveChargePower exp2StorageSpec exp2InitialEnergy surplus
  let dis := passiveDischargePower exp2StorageSpec exp2InitialEnergy surplus
  have hCh_le : ch ≤ 10 := by
    dsimp only [ch]; rw [passiveChargePower_def]
    exact (min_le_left _ _).trans (max_le hHigh (by norm_num))
  have hCh_nn : 0 ≤ ch := by
    dsimp only [ch]; rw [passiveChargePower_def, maxFeasibleCharge_def, exp2StorageSpec_maxCharge,
      exp2StorageSpec_cap, exp2StorageSpec_dt, exp2StorageSpec_etaCharge, exp2InitialEnergy_def]
    exact le_min (le_max_right _ _) (by norm_num)
  have hDis_le : dis ≤ 10 := by
    dsimp only [dis]; rw [passiveDischargePower_def]
    exact (min_le_left _ _).trans (max_le (by linarith) (by norm_num))
  have hDis_nn : 0 ≤ dis := by
    dsimp only [dis]; rw [passiveDischargePower_def, maxFeasibleDischarge_def,
      exp2StorageSpec_maxDischarge, exp2StorageSpec_etaDischarge, exp2StorageSpec_dt,
      exp2InitialEnergy_def]
    exact le_min (le_max_right _ _) (by norm_num)
  change storageNextEnergy exp2StorageSpec exp2InitialEnergy ch dis ∈ Set.Ioo 0 exp2StorageSpec.cap
  rw [storageNextEnergy_def, exp2InitialEnergy_def, exp2StorageSpec_dt, exp2StorageSpec_etaCharge,
    exp2StorageSpec_etaDischarge, exp2StorageSpec_cap]
  constructor <;> (norm_num; linarith)

/-- Under `exp2StorageSpec` at `exp2InitialEnergy = 500` MWh, for any `netLoad ∈ [0, 800]` MW,
greedy 20-MW quantization leaves a residual within `[-10, 10]` MW absorbed with zero residual
mismatch and strictly interior next-step stored energy. -/
theorem greedyDiscreteDispatch_absorbed_by_exp2Storage {netLoad : ℝ}
    (hNet : netLoad ∈ Set.Icc 0 800) :
    let surplus := (∑ i : Fin 10, ppoGeneratorLevel (greedyDiscreteGenLevels netLoad i)) - netLoad
    |surplus| ≤ 10 ∧ residualPowerMismatch exp2StorageSpec exp2InitialEnergy surplus = 0 ∧
      passiveNextEnergy exp2StorageSpec exp2InitialEnergy surplus ∈
        Set.Ioo 0 exp2StorageSpec.cap := by
  have hq := abs_greedyDiscreteDispatch_sub_le_ten hNet
  exact ⟨hq, residualPowerMismatch_exp2_initial_eq_zero_of_abs_le_ten hq,
    passiveNextEnergy_exp2_initial_mem_Ioo_of_abs_le_ten hq⟩

/-- Aggregate nodal injection under single-bus passive storage equals `residualPowerMismatch`. -/
theorem sum_busInjection_passiveStorage_eq_residualPowerMismatch
    {V G R D : Type*} [Fintype V] [DecidableEq V] [Fintype G] [Fintype R] [Fintype D]
    (genBus : G → V) (renBus : R → V) (loadBus : D → V) (storageBus : V) (sp : StorageSpec)
    (E : ℝ) (pGen : G → ℝ) (pRen : R → ℝ) (pLoad : D → ℝ) :
    (∑ i : V, busInjection genBus renBus loadBus pGen pRen (fun v ↦ if v = storageBus then
        passiveStoragePower sp E ((∑ g : G, pGen g) + (∑ r : R, pRen r) - (∑ d : D, pLoad d))
      else 0) pLoad i) =
      residualPowerMismatch sp E ((∑ g : G, pGen g) + (∑ r : R, pRen r) - (∑ d : D, pLoad d)) := by
  rw [sum_busInjection, Finset.sum_ite_eq' Finset.univ storageBus,
    ite_eq_left (Finset.mem_univ storageBus), residualPowerMismatch_def]; ring

/-- System-wide active power balance under passive storage holds iff `residualPowerMismatch = 0`. -/
theorem isPowerBalanced_busInjection_passiveStorage_iff
    {V G R D : Type*} [Fintype V] [DecidableEq V] [Fintype G] [Fintype R] [Fintype D]
    (genBus : G → V) (renBus : R → V) (loadBus : D → V) (storageBus : V) (sp : StorageSpec)
    (E : ℝ) (pGen : G → ℝ) (pRen : R → ℝ) (pLoad : D → ℝ) :
    IsPowerBalanced (busInjection genBus renBus loadBus pGen pRen (fun v ↦ if v = storageBus then
        passiveStoragePower sp E ((∑ g : G, pGen g) + (∑ r : R, pRen r) - (∑ d : D, pLoad d))
      else 0) pLoad) ↔
      residualPowerMismatch sp E
        ((∑ g : G, pGen g) + (∑ r : R, pRen r) - (∑ d : D, pLoad d)) = 0 := by
  rw [isPowerBalanced_iff, sum_busInjection_passiveStorage_eq_residualPowerMismatch]

/-- Applies `act.reconnection : Fin 60` across all 59 transmission line relays. -/
def applyPpoReconnection (act : PpoAction) (relays : Fin 59 → LineRelayState)
    (ℓ : Fin 59) : LineRelayState :=
  applyLineReconnection (relays ℓ) (selectsLineReconnection act.reconnection ℓ)
lemma applyPpoReconnection_def (act : PpoAction) (relays : Fin 59 → LineRelayState) (ℓ : Fin 59) :
    applyPpoReconnection act relays ℓ =
      applyLineReconnection (relays ℓ) (selectsLineReconnection act.reconnection ℓ) := rfl

/-- When `act.reconnection.val = 0`, no transmission line is selected for reconnection. -/
theorem selectsLineReconnection_of_reconnection_val_eq_zero {act : PpoAction}
    (hZero : act.reconnection.val = 0) (ℓ : Fin 59) :
    selectsLineReconnection act.reconnection ℓ = false := by
  have hEq : act.reconnection = 0 := Fin.ext hZero; rw [hEq, selectsLineReconnection_zero]

/-- When `act.reconnection.val = 0`, `applyPpoReconnection` leaves all relay states unchanged. -/
theorem applyPpoReconnection_of_reconnection_zero {act : PpoAction}
    (hZero : act.reconnection.val = 0) (relays : Fin 59 → LineRelayState) :
    applyPpoReconnection act relays = relays := by
  funext ℓ; rw [applyPpoReconnection_def, selectsLineReconnection_of_reconnection_val_eq_zero hZero,
    applyLineReconnection_false]

/-- When `act.reconnection.val = j.val + 1`, `selectsLineReconnection` selects uniquely line `j`. -/
theorem selectsLineReconnection_eq_true_iff_of_succ {act : PpoAction} {j : Fin 59}
    (hSel : act.reconnection.val = j.val + 1) (ℓ : Fin 59) :
    selectsLineReconnection act.reconnection ℓ = true ↔ ℓ = j := by
  have hEq : act.reconnection = j.succ := Fin.ext hSel
  rw [hEq, selectsLineReconnection_succ, beq_iff_eq, eq_comm]

/-- When `act.reconnection.val = j.val + 1`, every line `ℓ ≠ j` has unchanged relay state. -/
theorem applyPpoReconnection_of_ne_selected {act : PpoAction} {j ℓ : Fin 59}
    (hSel : act.reconnection.val = j.val + 1) (hne : ℓ ≠ j) (relays : Fin 59 → LineRelayState) :
    applyPpoReconnection act relays ℓ = relays ℓ := by
  have hFalse := Bool.eq_false_iff.mpr fun hT ↦
    hne ((selectsLineReconnection_eq_true_iff_of_succ hSel ℓ).mp hT)
  rw [applyPpoReconnection_def, hFalse, applyLineReconnection_false]

/-- When `act.reconnection.val = j.val + 1`, an offline line `j` reconnects online iff
`isReconnectionAdmissible (relays j) = true`. -/
theorem applyPpoReconnection_selected_online_iff_of_offline {act : PpoAction} {j : Fin 59}
    (hSel : act.reconnection.val = j.val + 1) {relays : Fin 59 → LineRelayState}
    (hOff : (relays j).online = false) :
    (applyPpoReconnection act relays j).online = true ↔
      isReconnectionAdmissible (relays j) = true := by
  rw [applyPpoReconnection_def, (selectsLineReconnection_eq_true_iff_of_succ hSel j).mpr rfl,
    applyLineReconnection_def, Bool.true_and]
  cases hAdm : isReconnectionAdmissible (relays j) <;> simp [hOff]
end GeneratorAndActionSpace

/-! ### 2. 187-Dimensional Structured PPO Observation Vector and Load-Channel Modularity -/

section ObservationSpace

/-- Block-dimension sum `paperLoadDeviceCount + 12 + 2 + 8 + 59 + 59 + 10 = 187`. -/
theorem ppoObservation_block_dim_sum :
    paperLoadDeviceCount + 12 + 2 + 8 + 59 + 59 + 10 = 187 := rfl

/-- Structured 187-dimensional PPO observation vector
$O_n = [O_n^{\mathrm{load}}, O_n^{\mathrm{ren}}, O_n^{\mathrm{storage}},
O_n^{\mathrm{summary}}, O_n^{\mathrm{line}}, O_n^{\mathrm{status}}, O_n^{\mathrm{gen}}]$. -/
@[ext]
structure PpoObservation where
  /-- Load block $O_n^{\mathrm{load}} \in \mathbb{R}^{37}$: normalized total and bus loads. -/
  load : Fin 37 → ℝ
  /-- Renewable block $O_n^{\mathrm{ren}} \in \mathbb{R}^{12}$: realized renewable generation. -/
  ren : Fin 12 → ℝ
  /-- Storage block $O_n^{\mathrm{storage}} \in \mathbb{R}^2$: SOC and normalized storage power. -/
  storage : Fin 2 → ℝ
  /-- Summary block $O_n^{\mathrm{summary}} \in \mathbb{R}^8$: top loadings, fractions, time. -/
  summary : Fin 8 → ℝ
  /-- Line loading block $O_n^{\mathrm{line}} \in \mathbb{R}^{59}$: 59 line loading ratios. -/
  line : Fin 59 → ℝ
  /-- Line control status block $O_n^{\mathrm{status}} \in \mathbb{R}^{59}$: 59 line states. -/
  status : Fin 59 → ℝ
  /-- Generator block $O_n^{\mathrm{gen}} \in \mathbb{R}^{10}$: 10 normalized dispatch levels. -/
  gen : Fin 10 → ℝ

/-- Coordinate equivalence `PpoObservation ≃ (Fin 187 → ℝ)` flattening the seven blocks. -/
def ppoObservationEquiv : PpoObservation ≃ (Fin 187 → ℝ) where
  toFun obs idx :=
    if h1 : idx.1 < 37 then obs.load ⟨idx.1, h1⟩
    else if h2 : idx.1 < 49 then obs.ren ⟨idx.1 - 37, by omega⟩
    else if h3 : idx.1 < 51 then obs.storage ⟨idx.1 - 49, by omega⟩
    else if h4 : idx.1 < 59 then obs.summary ⟨idx.1 - 51, by omega⟩
    else if h5 : idx.1 < 118 then obs.line ⟨idx.1 - 59, by omega⟩
    else if h6 : idx.1 < 177 then obs.status ⟨idx.1 - 118, by omega⟩
    else obs.gen ⟨idx.1 - 177, by omega⟩
  invFun v :=
    { load := fun i ↦ v ⟨i.1, by omega⟩, ren := fun i ↦ v ⟨37 + i.1, by omega⟩
      storage := fun i ↦ v ⟨49 + i.1, by omega⟩, summary := fun i ↦ v ⟨51 + i.1, by omega⟩
      line := fun i ↦ v ⟨59 + i.1, by omega⟩, status := fun i ↦ v ⟨118 + i.1, by omega⟩
      gen := fun i ↦ v ⟨177 + i.1, by omega⟩ }
  left_inv obs := by
    ext i
    · dsimp; split_ifs <;> first | rfl | omega
    · dsimp; split_ifs <;> first | omega | exact congrArg obs.ren (Fin.ext (by dsimp; omega))
    · dsimp; split_ifs <;> first | omega | exact congrArg obs.storage (Fin.ext (by dsimp; omega))
    · dsimp; split_ifs <;> first | omega | exact congrArg obs.summary (Fin.ext (by dsimp; omega))
    · dsimp; split_ifs <;> first | omega | exact congrArg obs.line (Fin.ext (by dsimp; omega))
    · dsimp; split_ifs <;> first | omega | exact congrArg obs.status (Fin.ext (by dsimp; omega))
    · dsimp; split_ifs <;> first | omega | exact congrArg obs.gen (Fin.ext (by dsimp; omega))
  right_inv v := by
    funext idx; dsimp
    by_cases h0 : idx.1 < 37
    · simp [h0]
    · simp only [h0, ↓reduceDIte]; split_ifs <;> exact congrArg v (Fin.ext (by dsimp; omega))

@[simp, grind =] lemma ppoObservationEquiv_symm_load (v : Fin 187 → ℝ) (i : Fin 37) :
    (ppoObservationEquiv.symm v).load i = v ⟨i.1, by omega⟩ := rfl
@[simp, grind =] lemma ppoObservationEquiv_symm_ren (v : Fin 187 → ℝ) (i : Fin 12) :
    (ppoObservationEquiv.symm v).ren i = v ⟨37 + i.1, by omega⟩ := rfl
@[simp, grind =] lemma ppoObservationEquiv_symm_storage (v : Fin 187 → ℝ) (i : Fin 2) :
    (ppoObservationEquiv.symm v).storage i = v ⟨49 + i.1, by omega⟩ := rfl
@[simp, grind =] lemma ppoObservationEquiv_symm_summary (v : Fin 187 → ℝ) (i : Fin 8) :
    (ppoObservationEquiv.symm v).summary i = v ⟨51 + i.1, by omega⟩ := rfl
@[simp, grind =] lemma ppoObservationEquiv_symm_line (v : Fin 187 → ℝ) (i : Fin 59) :
    (ppoObservationEquiv.symm v).line i = v ⟨59 + i.1, by omega⟩ := rfl
@[simp, grind =] lemma ppoObservationEquiv_symm_status (v : Fin 187 → ℝ) (i : Fin 59) :
    (ppoObservationEquiv.symm v).status i = v ⟨118 + i.1, by omega⟩ := rfl
@[simp, grind =] lemma ppoObservationEquiv_symm_gen (v : Fin 187 → ℝ) (i : Fin 10) :
    (ppoObservationEquiv.symm v).gen i = v ⟨177 + i.1, by omega⟩ := rfl

/-- Evaluating `ppoObservationEquiv` at `idx.1 < 37` reads the `load` block. -/
theorem ppoObservationEquiv_of_lt_37 (obs : PpoObservation) {idx : Fin 187} (h : idx.1 < 37) :
    ppoObservationEquiv obs idx = obs.load ⟨idx.1, h⟩ := by simp [ppoObservationEquiv, h]

@[simp, grind =] lemma ppoObservationEquiv_mk_load (obs : PpoObservation) (i : Fin 37)
    (h : i.1 < 187) : ppoObservationEquiv obs ⟨i.1, h⟩ = obs.load i :=
  ppoObservationEquiv_of_lt_37 obs i.2
@[simp, grind =] lemma ppoObservationEquiv_mk_ren (obs : PpoObservation) (i : Fin 12)
    (h : 37 + i.1 < 187) : ppoObservationEquiv obs ⟨37 + i.1, h⟩ = obs.ren i := by
  dsimp [ppoObservationEquiv]
  split_ifs <;> first | omega | exact congrArg obs.ren (Fin.ext (by dsimp; omega))
@[simp, grind =] lemma ppoObservationEquiv_mk_storage (obs : PpoObservation) (i : Fin 2)
    (h : 49 + i.1 < 187) : ppoObservationEquiv obs ⟨49 + i.1, h⟩ = obs.storage i := by
  dsimp [ppoObservationEquiv]
  split_ifs <;> first | omega | exact congrArg obs.storage (Fin.ext (by dsimp; omega))
@[simp, grind =] lemma ppoObservationEquiv_mk_summary (obs : PpoObservation) (i : Fin 8)
    (h : 51 + i.1 < 187) : ppoObservationEquiv obs ⟨51 + i.1, h⟩ = obs.summary i := by
  dsimp [ppoObservationEquiv]
  split_ifs <;> first | omega | exact congrArg obs.summary (Fin.ext (by dsimp; omega))
@[simp, grind =] lemma ppoObservationEquiv_mk_line (obs : PpoObservation) (i : Fin 59)
    (h : 59 + i.1 < 187) : ppoObservationEquiv obs ⟨59 + i.1, h⟩ = obs.line i := by
  dsimp [ppoObservationEquiv]
  split_ifs <;> first | omega | exact congrArg obs.line (Fin.ext (by dsimp; omega))
@[simp, grind =] lemma ppoObservationEquiv_mk_status (obs : PpoObservation) (i : Fin 59)
    (h : 118 + i.1 < 187) : ppoObservationEquiv obs ⟨118 + i.1, h⟩ = obs.status i := by
  dsimp [ppoObservationEquiv]
  split_ifs <;> first | omega | exact congrArg obs.status (Fin.ext (by dsimp; omega))
@[simp, grind =] lemma ppoObservationEquiv_mk_gen (obs : PpoObservation) (i : Fin 10)
    (h : 177 + i.1 < 187) : ppoObservationEquiv obs ⟨177 + i.1, h⟩ = obs.gen i := by
  dsimp [ppoObservationEquiv]
  split_ifs <;> first | omega | exact congrArg obs.gen (Fin.ext (by dsimp; omega))

/-- Replaces only the 37-dimensional load block $O_n^{\mathrm{load}}$ of a `PpoObservation`. -/
def PpoObservation.withReplacedLoadBlock (obs : PpoObservation)
    (newLoad : Fin 37 → ℝ) : PpoObservation := { obs with load := newLoad }
lemma PpoObservation.withReplacedLoadBlock_def (obs : PpoObservation) (newLoad : Fin 37 → ℝ) :
    obs.withReplacedLoadBlock newLoad = { obs with load := newLoad } := rfl
@[simp, grind =] lemma PpoObservation.withReplacedLoadBlock_load (obs : PpoObservation)
    (newLoad : Fin 37 → ℝ) : (obs.withReplacedLoadBlock newLoad).load = newLoad := rfl
@[simp, grind =] lemma PpoObservation.withReplacedLoadBlock_ren (obs : PpoObservation)
    (newLoad : Fin 37 → ℝ) : (obs.withReplacedLoadBlock newLoad).ren = obs.ren := rfl
@[simp, grind =] lemma PpoObservation.withReplacedLoadBlock_storage (obs : PpoObservation)
    (newLoad : Fin 37 → ℝ) : (obs.withReplacedLoadBlock newLoad).storage = obs.storage := rfl
@[simp, grind =] lemma PpoObservation.withReplacedLoadBlock_summary (obs : PpoObservation)
    (newLoad : Fin 37 → ℝ) : (obs.withReplacedLoadBlock newLoad).summary = obs.summary := rfl
@[simp, grind =] lemma PpoObservation.withReplacedLoadBlock_line (obs : PpoObservation)
    (newLoad : Fin 37 → ℝ) : (obs.withReplacedLoadBlock newLoad).line = obs.line := rfl
@[simp, grind =] lemma PpoObservation.withReplacedLoadBlock_status (obs : PpoObservation)
    (newLoad : Fin 37 → ℝ) : (obs.withReplacedLoadBlock newLoad).status = obs.status := rfl
@[simp, grind =] lemma PpoObservation.withReplacedLoadBlock_gen (obs : PpoObservation)
    (newLoad : Fin 37 → ℝ) : (obs.withReplacedLoadBlock newLoad).gen = obs.gen := rfl
/-- On coordinates `idx.1 < 37`, `withReplacedLoadBlock` evaluates to `newLoad`. -/
theorem ppoObservationEquiv_withReplacedLoadBlock_of_lt_37 (obs : PpoObservation)
    (newLoad : Fin 37 → ℝ) {idx : Fin 187} (h : idx.1 < 37) :
    ppoObservationEquiv (obs.withReplacedLoadBlock newLoad) idx = newLoad ⟨idx.1, h⟩ := by
  rw [ppoObservationEquiv_of_lt_37 _ h, PpoObservation.withReplacedLoadBlock_load]
/-- On all 150 physical coordinates `37 ≤ idx.1`, `withReplacedLoadBlock` agrees with `obs`. -/
theorem ppoObservationEquiv_withReplacedLoadBlock_of_ge_37 (obs : PpoObservation)
    (newLoad : Fin 37 → ℝ) {idx : Fin 187} (h : 37 ≤ idx.1) :
    ppoObservationEquiv (obs.withReplacedLoadBlock newLoad) idx = ppoObservationEquiv obs idx := by
  simp [ppoObservationEquiv, Nat.not_lt.mpr h]
/-- Load-channel selection on the first 37 coordinates across `LoadInfoMode`. -/
theorem ppoObservationEquiv_visibleLoad_of_lt_37 (obs : PpoObservation) (mode : LoadInfoMode)
    (lFwd lEnsf lTruth : Fin 37 → ℝ) {idx : Fin 187} (h : idx.1 < 37) :
    ppoObservationEquiv (obs.withReplacedLoadBlock (visibleLoad mode lFwd lEnsf lTruth)) idx =
      visibleLoad mode lFwd lEnsf lTruth ⟨idx.1, h⟩ :=
  ppoObservationEquiv_withReplacedLoadBlock_of_lt_37 obs _ h
/-- Information-channel modularity: switching `LoadInfoMode` leaves all 150 non-load physical
observation coordinates (`37 ≤ idx.1`) invariant. -/
theorem ppoObservationEquiv_visibleLoad_mode_invariant_of_ge_37 (obs : PpoObservation)
    (m₁ m₂ : LoadInfoMode) (lF lE lT : Fin 37 → ℝ) {idx : Fin 187} (h : 37 ≤ idx.1) :
    ppoObservationEquiv (obs.withReplacedLoadBlock (visibleLoad m₁ lF lE lT)) idx =
      ppoObservationEquiv (obs.withReplacedLoadBlock (visibleLoad m₂ lF lE lT)) idx := by
  rw [ppoObservationEquiv_withReplacedLoadBlock_of_ge_37 obs _ h,
    ppoObservationEquiv_withReplacedLoadBlock_of_ge_37 obs _ h]

/-- Sine component $\sin(2\pi t / P_{\mathrm{day}})$ of the time-of-day summary encoding. -/
noncomputable def timeOfDaySin (dayPeriod t : ℝ) : ℝ := Real.sin (2 * Real.pi * t / dayPeriod)
lemma timeOfDaySin_def (dayPeriod t : ℝ) :
    timeOfDaySin dayPeriod t = Real.sin (2 * Real.pi * t / dayPeriod) := rfl
/-- Cosine component $\cos(2\pi t / P_{\mathrm{day}})$ of the time-of-day summary encoding. -/
noncomputable def timeOfDayCos (dayPeriod t : ℝ) : ℝ := Real.cos (2 * Real.pi * t / dayPeriod)
lemma timeOfDayCos_def (dayPeriod t : ℝ) :
    timeOfDayCos dayPeriod t = Real.cos (2 * Real.pi * t / dayPeriod) := rfl
/-- Unit-circle identity $\sin^2 + \cos^2 = 1$ for the time-of-day summary encoding. -/
@[simp, grind =] theorem timeOfDaySin_sq_add_timeOfDayCos_sq (dayPeriod t : ℝ) :
    timeOfDaySin dayPeriod t ^ 2 + timeOfDayCos dayPeriod t ^ 2 = 1 := Real.sin_sq_add_cos_sq _
/-- Exact `dayPeriod`-periodicity of `timeOfDaySin` when `dayPeriod ≠ 0`. -/
theorem timeOfDaySin_add_period {dayPeriod : ℝ} (hP : dayPeriod ≠ 0) (t : ℝ) :
    timeOfDaySin dayPeriod (t + dayPeriod) = timeOfDaySin dayPeriod t := by
  rw [timeOfDaySin_def, timeOfDaySin_def]
  have harg : 2 * Real.pi * (t + dayPeriod) / dayPeriod =
      2 * Real.pi * t / dayPeriod + 2 * Real.pi := by field_simp [hP]
  rw [harg, Real.sin_add_two_pi]
/-- Exact `dayPeriod`-periodicity of `timeOfDayCos` when `dayPeriod ≠ 0`. -/
theorem timeOfDayCos_add_period {dayPeriod : ℝ} (hP : dayPeriod ≠ 0) (t : ℝ) :
    timeOfDayCos dayPeriod (t + dayPeriod) = timeOfDayCos dayPeriod t := by
  rw [timeOfDayCos_def, timeOfDayCos_def]
  have harg : 2 * Real.pi * (t + dayPeriod) / dayPeriod =
      2 * Real.pi * t / dayPeriod + 2 * Real.pi := by field_simp [hP]
  rw [harg, Real.cos_add_two_pi]
end ObservationSpace

/-! ### 3. Warning/Overload Counts, Overload Severity, and PPO Reward Function -/

section LineStressMetrics
variable {L : Type*} [Fintype L]
/-- Number of offline transmission lines (`online ℓ = false`). -/
def offlineLineCount (online : L → Bool) : ℕ :=
  (Finset.univ.filter fun ℓ : L ↦ online ℓ = false).card
lemma offlineLineCount_def (online : L → Bool) :
    offlineLineCount online = (Finset.univ.filter fun ℓ : L ↦ online ℓ = false).card := rfl
/-- Fraction of offline transmission lines in `[0, 1]`. -/
noncomputable def offlineLineFraction (online : L → Bool) : ℝ :=
  (offlineLineCount online : ℝ) / (Fintype.card L : ℝ)
lemma offlineLineFraction_def (online : L → Bool) :
    offlineLineFraction online = (offlineLineCount online : ℝ) / (Fintype.card L : ℝ) := rfl
/-- `offlineLineFraction` always lies in $[0, 1]$. -/
theorem offlineLineFraction_mem_Icc (online : L → Bool) :
    offlineLineFraction online ∈ Set.Icc 0 1 := by
  rw [offlineLineFraction_def]; by_cases h0 : Fintype.card L = 0
  · simp [h0]
  · have hpos : (0 : ℝ) < (Fintype.card L : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    have hle : (offlineLineCount online : ℝ) ≤ (Fintype.card L : ℝ) := by
      exact_mod_cast (Finset.card_le_univ _)
    exact ⟨div_nonneg (Nat.cast_nonneg _) hpos.le, (div_le_one hpos).mpr hle⟩

/-- Number $N_n^{\mathrm{warn}}$ of online lines with loading ratio $\rho_\ell > 0.8$. -/
noncomputable def warningLineCount (online : L → Bool) (ρ : L → ℝ) : ℕ := by
  classical exact (Finset.univ.filter fun ℓ : L ↦ online ℓ = true ∧ 0.8 < ρ ℓ).card
/-- Filter-cardinality formula for `warningLineCount` under any decidability instance. -/
theorem warningLineCount_eq_card_filter (online : L → Bool) (ρ : L → ℝ)
    [DecidablePred fun ℓ : L ↦ online ℓ = true ∧ 0.8 < ρ ℓ] :
    warningLineCount online ρ =
      (Finset.univ.filter fun ℓ : L ↦ online ℓ = true ∧ 0.8 < ρ ℓ).card := by
  unfold warningLineCount; apply congrArg Finset.card; ext ℓ; simp
/-- `warningLineCount` vanishes iff every online line has loading ratio $\rho_\ell \le 0.8$. -/
@[simp, grind =] theorem warningLineCount_eq_zero_iff (online : L → Bool) (ρ : L → ℝ) :
    warningLineCount online ρ = 0 ↔ ∀ ℓ : L, online ℓ = true → ρ ℓ ≤ 0.8 := by
  classical rw [warningLineCount_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp only [Finset.mem_univ, forall_true_left, not_and, not_lt]

/-- Number $N_n^{\mathrm{over}}$ of online lines with loading ratio $\rho_\ell > 1$. -/
noncomputable def overloadLineCount (online : L → Bool) (ρ : L → ℝ) : ℕ := by
  classical exact (Finset.univ.filter fun ℓ : L ↦ online ℓ = true ∧ 1 < ρ ℓ).card
/-- Filter-cardinality formula for `overloadLineCount` under any decidability instance. -/
theorem overloadLineCount_eq_card_filter (online : L → Bool) (ρ : L → ℝ)
    [DecidablePred fun ℓ : L ↦ online ℓ = true ∧ 1 < ρ ℓ] :
    overloadLineCount online ρ =
      (Finset.univ.filter fun ℓ : L ↦ online ℓ = true ∧ 1 < ρ ℓ).card := by
  unfold overloadLineCount; apply congrArg Finset.card; ext ℓ; simp
/-- `overloadLineCount` vanishes iff every online line has loading ratio $\rho_\ell \le 1$. -/
@[simp, grind =] theorem overloadLineCount_eq_zero_iff (online : L → Bool) (ρ : L → ℝ) :
    overloadLineCount online ρ = 0 ↔ ∀ ℓ : L, online ℓ = true → ρ ℓ ≤ 1 := by
  classical rw [overloadLineCount_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp only [Finset.mem_univ, forall_true_left, not_and, not_lt]
/-- Every overloaded online line ($\rho_\ell > 1$) is also in the warning regime
($\rho_\ell > 0.8$), so $N_n^{\mathrm{over}} \le N_n^{\mathrm{warn}}$. -/
theorem overloadLineCount_le_warningLineCount (online : L → Bool) (ρ : L → ℝ) :
    overloadLineCount online ρ ≤ warningLineCount online ρ := by
  classical rw [overloadLineCount_eq_card_filter, warningLineCount_eq_card_filter]
  refine Finset.card_le_card fun ℓ hℓ ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hℓ ⊢
  exact ⟨hℓ.1, by linarith [hℓ.2]⟩

/-- Fraction of online overloaded transmission lines in `[0, 1]`. -/
noncomputable def overloadedLineFraction (online : L → Bool) (ρ : L → ℝ) : ℝ :=
  (overloadLineCount online ρ : ℝ) / (Fintype.card L : ℝ)
lemma overloadedLineFraction_def (online : L → Bool) (ρ : L → ℝ) :
    overloadedLineFraction online ρ = (overloadLineCount online ρ : ℝ) / (Fintype.card L : ℝ) := rfl
/-- `overloadedLineFraction` always lies in $[0, 1]$. -/
theorem overloadedLineFraction_mem_Icc (online : L → Bool) (ρ : L → ℝ) :
    overloadedLineFraction online ρ ∈ Set.Icc 0 1 := by
  classical rw [overloadedLineFraction_def, overloadLineCount_eq_card_filter]
  by_cases h0 : Fintype.card L = 0
  · simp [h0]
  · have hpos : (0 : ℝ) < (Fintype.card L : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    have hle : ((Finset.univ.filter fun ℓ : L ↦ online ℓ = true ∧ 1 < ρ ℓ).card : ℝ) ≤
        (Fintype.card L : ℝ) := by exact_mod_cast (Finset.card_le_univ _)
    exact ⟨div_nonneg (Nat.cast_nonneg _) hpos.le, (div_le_one hpos).mpr hle⟩
/-- Sum of `overloadedLineFraction` and `offlineLineFraction` never exceeds $1$. -/
theorem overloadedLineFraction_add_offlineLineFraction_le_one (online : L → Bool) (ρ : L → ℝ) :
    overloadedLineFraction online ρ + offlineLineFraction online ≤ 1 := by
  classical
  rw [overloadedLineFraction_def, offlineLineFraction_def,
    overloadLineCount_eq_card_filter, offlineLineCount_def, ← add_div]
  by_cases h0 : Fintype.card L = 0
  · simp [h0]
  · have hpos : (0 : ℝ) < (Fintype.card L : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    rw [div_le_one hpos]
    have hdisj : Disjoint (Finset.univ.filter fun ℓ : L ↦ online ℓ = true ∧ 1 < ρ ℓ)
        (Finset.univ.filter fun ℓ : L ↦ online ℓ = false) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ Bool.false_ne_true (h2 ▸ h1.1)
    have hcard := (Finset.card_union_of_disjoint hdisj).symm.trans_le (Finset.card_le_univ _)
    exact_mod_cast hcard

/-- Aggregate online overload severity
$V_n = \sum_{\ell \in \mathcal{E}_n^{\mathrm{on}}} (\rho_{\ell,n} - 1)_+$. -/
noncomputable def overloadSeverity (online : L → Bool) (ρ : L → ℝ) : ℝ :=
  ∑ ℓ : L, if online ℓ then max (ρ ℓ - 1) 0 else 0
lemma overloadSeverity_def (online : L → Bool) (ρ : L → ℝ) :
    overloadSeverity online ρ = ∑ ℓ : L, if online ℓ then max (ρ ℓ - 1) 0 else 0 := rfl
/-- Nonnegativity $0 \le V_n$ of `overloadSeverity`. -/
theorem overloadSeverity_nonneg (online : L → Bool) (ρ : L → ℝ) :
    0 ≤ overloadSeverity online ρ := by
  rw [overloadSeverity_def]; refine Finset.sum_nonneg fun ℓ _ ↦ ?_
  by_cases hon : online ℓ = true <;> simp [hon]
/-- `overloadSeverity` vanishes iff every online line satisfies $\rho_\ell \le 1$. -/
@[simp, grind =] theorem overloadSeverity_eq_zero_iff (online : L → Bool) (ρ : L → ℝ) :
    overloadSeverity online ρ = 0 ↔ ∀ ℓ : L, online ℓ = true → ρ ℓ ≤ 1 := by
  rw [overloadSeverity_def, Finset.sum_eq_zero_iff_of_nonneg]
  · refine ⟨fun h ℓ hon ↦ ?_, fun h ℓ _ ↦ ?_⟩
    · have hℓ := h ℓ (Finset.mem_univ ℓ)
      simp only [hon, ↓reduceIte, max_eq_right_iff, sub_nonpos] at hℓ; exact hℓ
    · by_cases hon : online ℓ = true <;> simp [hon, sub_nonpos.mpr (h ℓ _)]
  · intro ℓ _; by_cases hon : online ℓ = true <;> simp [hon]
/-- Equivalence between zero online overloaded lines and zero `overloadSeverity`. -/
theorem overloadLineCount_eq_zero_iff_overloadSeverity_eq_zero (online : L → Bool) (ρ : L → ℝ) :
    overloadLineCount online ρ = 0 ↔ overloadSeverity online ρ = 0 := by
  rw [overloadLineCount_eq_zero_iff, overloadSeverity_eq_zero_iff]
/-- Zero transmission warnings imply both zero overloaded lines and zero `overloadSeverity`. -/
theorem overloadLineCount_and_severity_eq_zero_of_warningLineCount_eq_zero
    {online : L → Bool} {ρ : L → ℝ} (hWarn : warningLineCount online ρ = 0) :
    overloadLineCount online ρ = 0 ∧ overloadSeverity online ρ = 0 := by
  have hOver0 :=
    Nat.eq_zero_of_le_zero ((overloadLineCount_le_warningLineCount online ρ).trans hWarn.le)
  exact ⟨hOver0, (overloadLineCount_eq_zero_iff_overloadSeverity_eq_zero online ρ).mp hOver0⟩
end LineStressMetrics

section PpoReward
/-- Per-step physical and operational telemetry entering the PPO reward function $r_n$. -/
@[ext]
structure PpoStepMetrics where
  /-- Pre-storage generation-load active power mismatch $P_n^{\mathrm{mis}}$ (in MW). -/
  preStorageMismatch : ℝ
  /-- Post-storage residual active power mismatch $\delta_n$ (in MW). -/
  residualMismatch : ℝ
  /-- Net active power $P_n^s$ injected or absorbed by storage (in MW). -/
  storagePower : ℝ
  /-- Normalized storage state of charge $q_n = E_n / \overline{E}$. -/
  soc : ℝ
  /-- Number $N_n^{\mathrm{warn}}$ of online lines with loading ratio $\rho_{\ell,n} > 0.8$. -/
  warnCount : ℕ
  /-- Number $N_n^{\mathrm{over}}$ of online lines with loading ratio $\rho_{\ell,n} > 1$. -/
  overCount : ℕ
  /-- Aggregate online overload severity $V_n$. -/
  severity : ℝ
  /-- Number $N_n^{\mathrm{trip}}$ of newly tripped transmission lines at step $n$. -/
  tripCount : ℕ
  /-- Indicator $I_n^{\mathrm{rec}}$ of a successful line reconnection at step $n$. -/
  reconnected : Bool
  /-- Indicator $I_n^{\mathrm{term}}$ of rollout episode termination at step $n$. -/
  terminated : Bool

/-- Storage power normalization scale $P_{\max}^s = 1000\;\mathrm{MW}$ in the PPO reward. -/
noncomputable def paperStoragePowerScale : ℝ := 1000
lemma paperStoragePowerScale_def : paperStoragePowerScale = 1000 := rfl
/-- Maximum evaluation rollout horizon $T = 3000$ steps. -/
def paperEvalHorizon : ℕ := 3000
lemma paperEvalHorizon_def : paperEvalHorizon = 3000 := rfl
/-- Post-storage residual mismatch termination threshold $1\;\mathrm{MW}$. -/
noncomputable def ppoMismatchTerminationTol : ℝ := 1
lemma ppoMismatchTerminationTol_def : ppoMismatchTerminationTol = 1 := rfl

/-- Composite per-step PPO reward $r_n$ penalizing mismatch, storage use, SOC excursions outside
$[0.4, 0.6]$, line warnings/overloads/severity/trips, reconnections, and terminal failure. -/
noncomputable def ppoStepReward (pNom pMaxS : ℝ) (m : PpoStepMetrics) : ℝ :=
  1 - |m.preStorageMismatch| / pNom - 0.10 * (|m.residualMismatch| / pNom)
    - 0.05 * (|m.storagePower| / pMaxS) - 10 * (max (0.4 - m.soc) 0 ^ 2 + max (m.soc - 0.6) 0 ^ 2)
    - 0.01 * (m.warnCount : ℝ) - 0.05 * (m.overCount : ℝ) - 0.25 * m.severity
    - 0.50 * (m.tripCount : ℝ) - 0.01 * (if m.reconnected then 1 else 0)
    - 50 * (if m.terminated then 1 else 0)
lemma ppoStepReward_def (pNom pMaxS : ℝ) (m : PpoStepMetrics) :
    ppoStepReward pNom pMaxS m =
      1 - |m.preStorageMismatch| / pNom - 0.10 * (|m.residualMismatch| / pNom)
        - 0.05 * (|m.storagePower| / pMaxS)
        - 10 * (max (0.4 - m.soc) 0 ^ 2 + max (m.soc - 0.6) 0 ^ 2)
        - 0.01 * (m.warnCount : ℝ) - 0.05 * (m.overCount : ℝ) - 0.25 * m.severity
        - 0.50 * (m.tripCount : ℝ) - 0.01 * (if m.reconnected then 1 else 0)
        - 50 * (if m.terminated then 1 else 0) := rfl

/-- Cumulative undiscounted rollout return $\sum_{n=0}^{T-1} r_n$ over `T` steps. -/
noncomputable def ppoRolloutReturn {T : ℕ} (pNom pMaxS : ℝ) (seq : Fin T → PpoStepMetrics) : ℝ :=
  ∑ n : Fin T, ppoStepReward pNom pMaxS (seq n)
lemma ppoRolloutReturn_def {T : ℕ} (pNom pMaxS : ℝ) (seq : Fin T → PpoStepMetrics) :
    ppoRolloutReturn pNom pMaxS seq = ∑ n : Fin T, ppoStepReward pNom pMaxS (seq n) := rfl

private lemma ppoStepReward_nonneg_terms {pNom pMaxS : ℝ} {m : PpoStepMetrics}
    (hpNom : 0 < pNom) (hpMaxS : 0 < pMaxS) :
    0 ≤ |m.preStorageMismatch| / pNom ∧ 0 ≤ |m.residualMismatch| / pNom ∧
      0 ≤ |m.storagePower| / pMaxS ∧ 0 ≤ max (0.4 - m.soc) 0 ^ 2 ∧ 0 ≤ max (m.soc - 0.6) 0 ^ 2 ∧
      0 ≤ (m.warnCount : ℝ) ∧ 0 ≤ (m.overCount : ℝ) ∧ 0 ≤ (m.tripCount : ℝ) ∧
      0 ≤ (if m.reconnected then (1 : ℝ) else 0) ∧ 0 ≤ (if m.terminated then (1 : ℝ) else 0) :=
  ⟨div_nonneg (abs_nonneg _) hpNom.le, div_nonneg (abs_nonneg _) hpNom.le,
    div_nonneg (abs_nonneg _) hpMaxS.le, sq_nonneg _, sq_nonneg _, Nat.cast_nonneg _,
    Nat.cast_nonneg _, Nat.cast_nonneg _, by cases m.reconnected <;> norm_num,
    by cases m.terminated <;> norm_num⟩

/-- For `0 < pNom`, `0 < pMaxS`, and `0 ≤ m.severity`, `ppoStepReward pNom pMaxS m ≤ 1`. -/
theorem ppoStepReward_le_one {pNom pMaxS : ℝ} {m : PpoStepMetrics}
    (hpNom : 0 < pNom) (hpMaxS : 0 < pMaxS) (hSev : 0 ≤ m.severity) :
    ppoStepReward pNom pMaxS m ≤ 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
    ppoStepReward_nonneg_terms hpNom hpMaxS (m := m)
  rw [ppoStepReward_def]; linarith

/-- Cumulative rollout return over `T` steps is bounded above by `(T : ℝ)`. -/
theorem ppoRolloutReturn_le_card {T : ℕ} {pNom pMaxS : ℝ} {seq : Fin T → PpoStepMetrics}
    (hpNom : 0 < pNom) (hpMaxS : 0 < pMaxS) (hSev : ∀ n : Fin T, 0 ≤ (seq n).severity) :
    ppoRolloutReturn pNom pMaxS seq ≤ (T : ℝ) := by
  rw [ppoRolloutReturn_def]
  exact (Finset.sum_le_sum fun n _ ↦ ppoStepReward_le_one hpNom hpMaxS (hSev n)).trans_eq (by simp)

/-- Over `paperEvalHorizon = 3000`, cumulative PPO return is bounded above by $3000$. -/
theorem ppoRolloutReturn_le_paperEvalHorizon {pNom pMaxS : ℝ}
    {seq : Fin paperEvalHorizon → PpoStepMetrics} (hpNom : 0 < pNom) (hpMaxS : 0 < pMaxS)
    (hSev : ∀ n : Fin paperEvalHorizon, 0 ≤ (seq n).severity) :
    ppoRolloutReturn pNom pMaxS seq ≤ 3000 := by
  simpa [paperEvalHorizon_def] using ppoRolloutReturn_le_card hpNom hpMaxS hSev

/-- Unit reward ceiling $r_n = 1$ holds iff all mismatches, storage power, stress counts/severity,
and indicators vanish and state of charge lies inside $[0.4, 0.6]$. -/
theorem ppoStepReward_eq_one_iff {pNom pMaxS : ℝ} {m : PpoStepMetrics}
    (hpNom : 0 < pNom) (hpMaxS : 0 < pMaxS) (hSev : 0 ≤ m.severity) :
    ppoStepReward pNom pMaxS m = 1 ↔
      m.preStorageMismatch = 0 ∧ m.residualMismatch = 0 ∧ m.storagePower = 0 ∧
        m.soc ∈ Set.Icc 0.4 0.6 ∧ m.warnCount = 0 ∧ m.overCount = 0 ∧ m.severity = 0 ∧
        m.tripCount = 0 ∧ m.reconnected = false ∧ m.terminated = false := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
    ppoStepReward_nonneg_terms hpNom hpMaxS (m := m)
  rw [ppoStepReward_def]; constructor
  · intro hEq
    have z1 : |m.preStorageMismatch| / pNom = 0 := by linarith
    have z2 : |m.residualMismatch| / pNom = 0 := by linarith
    have z3 : |m.storagePower| / pMaxS = 0 := by linarith
    have z4 : max (0.4 - m.soc) 0 ^ 2 = 0 := by linarith
    have z5 : max (m.soc - 0.6) 0 ^ 2 = 0 := by linarith
    have z6 : (m.warnCount : ℝ) = 0 := by linarith
    have z7 : (m.overCount : ℝ) = 0 := by linarith
    have zSev : m.severity = 0 := by linarith
    have z8 : (m.tripCount : ℝ) = 0 := by linarith
    have z9 : (if m.reconnected then (1 : ℝ) else 0) = 0 := by linarith
    have z10 : (if m.terminated then (1 : ℝ) else 0) = 0 := by linarith
    have hSoc : m.soc ∈ Set.Icc 0.4 0.6 := ⟨by
      have hm0 := sq_eq_zero_iff.mp z4; linarith [le_max_left (0.4 - m.soc) 0], by
      have hm0 := sq_eq_zero_iff.mp z5; linarith [le_max_left (m.soc - 0.6) 0]⟩
    exact ⟨abs_eq_zero.mp ((div_eq_zero_iff.mp z1).resolve_right hpNom.ne'),
      abs_eq_zero.mp ((div_eq_zero_iff.mp z2).resolve_right hpNom.ne'),
      abs_eq_zero.mp ((div_eq_zero_iff.mp z3).resolve_right hpMaxS.ne'), hSoc,
      Nat.cast_eq_zero.mp z6, Nat.cast_eq_zero.mp z7, zSev, Nat.cast_eq_zero.mp z8,
      by cases h : m.reconnected <;> simp [h] at z9 ⊢,
      by cases h : m.terminated <;> simp [h] at z10 ⊢⟩
  · rintro ⟨hPre, hRes, hStor, ⟨hSocLow, hSocHigh⟩, hWarn, hOver, hSev0, hTrip, hRec, hTerm⟩
    simp [hPre, hRes, hStor, max_eq_right (by linarith : 0.4 - m.soc ≤ 0),
      max_eq_right (by linarith : m.soc - 0.6 ≤ 0), hWarn, hOver, hSev0, hTrip, hRec, hTerm]

/-- Any terminal failure step (`m.terminated = true`) incurs a step reward of at most $-49$. -/
theorem ppoStepReward_le_neg_forty_nine_of_terminated {pNom pMaxS : ℝ} {m : PpoStepMetrics}
    (hpNom : 0 < pNom) (hpMaxS : 0 < pMaxS) (hSev : 0 ≤ m.severity) (hTerm : m.terminated = true) :
    ppoStepReward pNom pMaxS m ≤ -49 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, _⟩ :=
    ppoStepReward_nonneg_terms hpNom hpMaxS (m := m)
  rw [ppoStepReward_def, hTerm, ite_eq_left rfl]; linarith

/-- Strict reward improvement when `|m₁.preStorageMismatch| < |m₂.preStorageMismatch|`, residual
and storage magnitudes are no larger, and all other operational fields agree. -/
theorem ppoStepReward_strict_anti_mismatch {pNom pMaxS : ℝ} {m₁ m₂ : PpoStepMetrics}
    (hpNom : 0 < pNom) (hpMaxS : 0 < pMaxS)
    (hPre : |m₁.preStorageMismatch| < |m₂.preStorageMismatch|)
    (hRes : |m₁.residualMismatch| ≤ |m₂.residualMismatch|)
    (hStor : |m₁.storagePower| ≤ |m₂.storagePower|) (hSoc : m₁.soc = m₂.soc)
    (hWarn : m₁.warnCount = m₂.warnCount) (hOver : m₁.overCount = m₂.overCount)
    (hSev : m₁.severity = m₂.severity) (hTrip : m₁.tripCount = m₂.tripCount)
    (hRec : m₁.reconnected = m₂.reconnected) (hTerm : m₁.terminated = m₂.terminated) :
    ppoStepReward pNom pMaxS m₂ < ppoStepReward pNom pMaxS m₁ := by
  have hPreDiv := div_lt_div_of_pos_right hPre hpNom
  have hResDiv := div_le_div_of_nonneg_right hRes hpNom.le
  have hStorDiv := div_le_div_of_nonneg_right hStor hpMaxS.le
  rw [ppoStepReward_def, ppoStepReward_def, hSoc, hWarn, hOver, hSev, hTrip, hRec, hTerm]; linarith
end PpoReward

/-! ### 4. Exact Two-Sided Wilcoxon Signed-Rank Tail Probabilities on Paired Scenarios -/

section WilcoxonSignedRank

/-- Positive signed-rank sum $W^+(s)$ over $n$ ranked paired scenarios. -/
def wilcoxonPosRankSum {n : ℕ} (s : Fin n → Bool) : ℕ :=
  ∑ i : Fin n, if s i then i.1 + 1 else 0
lemma wilcoxonPosRankSum_def {n : ℕ} (s : Fin n → Bool) :
    wilcoxonPosRankSum s = ∑ i : Fin n, if s i then i.1 + 1 else 0 := rfl
/-- Negative signed-rank sum $W^-(s)$ over $n$ ranked paired scenarios. -/
def wilcoxonNegRankSum {n : ℕ} (s : Fin n → Bool) : ℕ := ∑ i : Fin n, if s i then 0 else i.1 + 1
lemma wilcoxonNegRankSum_def {n : ℕ} (s : Fin n → Bool) :
    wilcoxonNegRankSum s = ∑ i : Fin n, if s i then 0 else i.1 + 1 := rfl
/-- Total rank sum $1 + 2 + \cdots + n = n(n + 1) / 2$. -/
def wilcoxonTotalRankSum (n : ℕ) : ℕ := n * (n + 1) / 2
lemma wilcoxonTotalRankSum_def (n : ℕ) : wilcoxonTotalRankSum n = n * (n + 1) / 2 := rfl

private lemma two_mul_sum_fin_rank : ∀ n : ℕ, 2 * (∑ i : Fin n, (i.1 + 1)) = n * (n + 1)
  | 0 => by simp
  | n + 1 => by
    rw [Fin.sum_univ_castSucc, Nat.mul_add]
    simp only [Fin.val_castSucc, Fin.val_last]; rw [two_mul_sum_fin_rank n]; ring

/-- Conservation of signed ranks: $W^+(s) + W^-(s) = n(n + 1) / 2$. -/
theorem wilcoxonPosRankSum_add_wilcoxonNegRankSum {n : ℕ} (s : Fin n → Bool) :
    wilcoxonPosRankSum s + wilcoxonNegRankSum s = wilcoxonTotalRankSum n := by
  rw [wilcoxonPosRankSum_def, wilcoxonNegRankSum_def, ← Finset.sum_add_distrib]
  have hpoint : (∑ i : Fin n, ((if s i then i.1 + 1 else 0) + (if s i then 0 else i.1 + 1))) =
      ∑ i : Fin n, (i.1 + 1) := Finset.sum_congr rfl fun i _ ↦ by cases s i <;> simp
  rw [hpoint, wilcoxonTotalRankSum_def]; have h2 := two_mul_sum_fin_rank n; omega
/-- Negating every scenario sign maps `wilcoxonNegRankSum` to `wilcoxonPosRankSum`. -/
@[simp] theorem wilcoxonNegRankSum_not {n : ℕ} (s : Fin n → Bool) :
    wilcoxonNegRankSum (fun i ↦ !(s i)) = wilcoxonPosRankSum s := by
  rw [wilcoxonNegRankSum_def, wilcoxonPosRankSum_def]
  exact Finset.sum_congr rfl fun i _ ↦ by cases s i <;> simp
/-- Negating every scenario sign maps `wilcoxonPosRankSum` to `wilcoxonNegRankSum`. -/
@[simp] theorem wilcoxonPosRankSum_not {n : ℕ} (s : Fin n → Bool) :
    wilcoxonPosRankSum (fun i ↦ !(s i)) = wilcoxonNegRankSum s := by
  rw [wilcoxonPosRankSum_def, wilcoxonNegRankSum_def]
  exact Finset.sum_congr rfl fun i _ ↦ by cases s i <;> simp
/-- Two-sided Wilcoxon signed-rank test statistic $W(s) = \min(W^+(s), W^-(s))$. -/
def wilcoxonMinRankStat {n : ℕ} (s : Fin n → Bool) : ℕ :=
  min (wilcoxonPosRankSum s) (wilcoxonNegRankSum s)
lemma wilcoxonMinRankStat_def {n : ℕ} (s : Fin n → Bool) :
    wilcoxonMinRankStat s = min (wilcoxonPosRankSum s) (wilcoxonNegRankSum s) := rfl
/-- Sign-flip invariance of `wilcoxonMinRankStat`. -/
@[simp] theorem wilcoxonMinRankStat_not {n : ℕ} (s : Fin n → Bool) :
    wilcoxonMinRankStat (fun i ↦ !(s i)) = wilcoxonMinRankStat s := by
  rw [wilcoxonMinRankStat_def, wilcoxonMinRankStat_def, wilcoxonPosRankSum_not,
    wilcoxonNegRankSum_not, min_comm]

/-- Exact two-sided Wilcoxon signed-rank tail probability
$P(W \le k) = |\{s \in \{\pm 1\}^n : \min(W^+(s), W^-(s)) \le k\}| / 2^n$. -/
noncomputable def wilcoxonTwoSidedPValue (n k : ℕ) : ℝ :=
  ((Finset.univ.filter fun s : Fin n → Bool ↦ wilcoxonMinRankStat s ≤ k).card : ℝ) / (2 ^ n : ℝ)
lemma wilcoxonTwoSidedPValue_def (n k : ℕ) :
    wilcoxonTwoSidedPValue n k =
      ((Finset.univ.filter fun s : Fin n → Bool ↦ wilcoxonMinRankStat s ≤ k).card : ℝ) /
        (2 ^ n : ℝ) := rfl
/-- `wilcoxonTwoSidedPValue n k` always lies in $[0, 1]$. -/
theorem wilcoxonTwoSidedPValue_mem_Icc (n k : ℕ) :
    wilcoxonTwoSidedPValue n k ∈ Set.Icc 0 1 := by
  rw [wilcoxonTwoSidedPValue_def]
  have hpow : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  have hcard : Fintype.card (Fin n → Bool) = 2 ^ n := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hle : ((Finset.univ.filter fun s : Fin n → Bool ↦ wilcoxonMinRankStat s ≤ k).card : ℝ) ≤
      (2 ^ n : ℝ) := by exact_mod_cast (Finset.card_le_univ _).trans_eq hcard
  exact ⟨div_nonneg (Nat.cast_nonneg _) hpow.le, (div_le_one hpow).mpr hle⟩

/-- `wilcoxonPosRankSum s = 0` holds iff every sign is `false`. -/
@[simp, grind =] theorem wilcoxonPosRankSum_eq_zero_iff {n : ℕ} (s : Fin n → Bool) :
    wilcoxonPosRankSum s = 0 ↔ ∀ i : Fin n, s i = false := by
  rw [wilcoxonPosRankSum_def, Finset.sum_eq_zero_iff]
  refine ⟨fun h i ↦ ?_, fun h i _ ↦ by simp [h i]⟩
  have hi := h i (Finset.mem_univ i); cases hsi : s i <;> simp [hsi] at hi ⊢
/-- `wilcoxonNegRankSum s = 0` holds iff every sign is `true`. -/
@[simp, grind =] theorem wilcoxonNegRankSum_eq_zero_iff {n : ℕ} (s : Fin n → Bool) :
    wilcoxonNegRankSum s = 0 ↔ ∀ i : Fin n, s i = true := by
  rw [wilcoxonNegRankSum_def, Finset.sum_eq_zero_iff]
  refine ⟨fun h i ↦ ?_, fun h i _ ↦ by simp [h i]⟩
  have hi := h i (Finset.mem_univ i); cases hsi : s i <;> simp [hsi] at hi ⊢
/-- The extreme tail `{s | wilcoxonMinRankStat s ≤ 0}` consists of `false` and `true`. -/
theorem filter_wilcoxonMinRankStat_le_zero (n : ℕ) :
    (Finset.univ.filter fun s : Fin n → Bool ↦ wilcoxonMinRankStat s ≤ 0) =
      {fun _ ↦ false, fun _ ↦ true} := by
  ext s
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, wilcoxonMinRankStat_def, min_le_iff,
    Finset.mem_insert, Finset.mem_singleton]
  simp only [nonpos_iff_eq_zero, wilcoxonPosRankSum_eq_zero_iff, wilcoxonNegRankSum_eq_zero_iff,
    funext_iff]
/-- For every `n ≥ 1`, exactly `2` sign assignments achieve `wilcoxonMinRankStat s ≤ 0`. -/
theorem card_wilcoxonMinRankStat_le_zero {n : ℕ} (hn : 1 ≤ n) :
    (Finset.univ.filter fun s : Fin n → Bool ↦ wilcoxonMinRankStat s ≤ 0).card = 2 := by
  rw [filter_wilcoxonMinRankStat_le_zero]
  exact Finset.card_pair fun hEq ↦ Bool.false_ne_true (congrFun hEq ⟨0, hn⟩)
/-- Exact formula $2 / 2^n$ for the all-concordant two-sided Wilcoxon p-value when `1 ≤ n`. -/
theorem wilcoxonTwoSidedPValue_zero {n : ℕ} (hn : 1 ≤ n) :
    wilcoxonTwoSidedPValue n 0 = 2 / (2 ^ n : ℝ) := by
  rw [wilcoxonTwoSidedPValue_def, card_wilcoxonMinRankStat_le_zero hn]; norm_cast
/-- Exact two-sided Wilcoxon p-value $2 / 1024 = 1 / 512$ for all-10 concordant scenarios. -/
theorem wilcoxonTwoSidedPValue_ten_zero : wilcoxonTwoSidedPValue 10 0 = 2 / 1024 := by
  rw [wilcoxonTwoSidedPValue_zero (by decide : 1 ≤ 10)]; norm_num
/-- Agreement $|p - 0.0020| < 5 \times 10^{-5}$ with the reported $n = 10, W = 0$ p-value. -/
theorem abs_wilcoxonTwoSidedPValue_ten_zero_sub :
    |wilcoxonTwoSidedPValue 10 0 - 0.0020| < 5e-5 := by
  rw [wilcoxonTwoSidedPValue_ten_zero]; norm_num

private def extFalse3 (n : ℕ) (t : Fin 3 → Bool) (i : Fin n) : Bool :=
  if h : i.1 < 3 then t ⟨i.1, h⟩ else false
private def trunc3 {n : ℕ} (hn : 3 ≤ n) (s : Fin n → Bool) (j : Fin 3) : Bool :=
  s ⟨j.1, Nat.lt_of_lt_of_le j.2 hn⟩
private lemma trunc3_extFalse3 {n : ℕ} (hn : 3 ≤ n) (t : Fin 3 → Bool) :
    trunc3 hn (extFalse3 n t) = t := by ext j; simp [trunc3, extFalse3, j.2]

private lemma wilcoxonPosRankSum_extFalse3 {n : ℕ} (hn : 3 ≤ n) (t : Fin 3 → Bool) :
    wilcoxonPosRankSum (extFalse3 n t) = wilcoxonPosRankSum t := by
  induction n, hn using Nat.le_induction with
  | base =>
    have heq : extFalse3 3 t = t := by ext i; simp [extFalse3, i.2]
    rw [heq]
  | succ m hm ih =>
    rw [wilcoxonPosRankSum_def, Fin.sum_univ_castSucc]
    have hcast : ∀ i : Fin m, extFalse3 (m + 1) t i.castSucc = extFalse3 m t i := fun _ ↦ by
      simp [extFalse3]
    have hlast : extFalse3 (m + 1) t (Fin.last m) = false := by simp [extFalse3, Nat.not_lt.mpr hm]
    simp only [hcast, Fin.val_castSucc, hlast, Bool.false_eq_true, ↓reduceIte, add_zero]; exact ih

private lemma eq_false_of_wilcoxonPosRankSum_le_three {n : ℕ} {s : Fin n → Bool}
    (h : wilcoxonPosRankSum s ≤ 3) {i : Fin n} (hi : 3 ≤ i.1) : s i = false := by
  by_contra htrue; have hs := Bool.eq_true_of_not_eq_false htrue
  have hle : (if s i then i.1 + 1 else 0) ≤ wilcoxonPosRankSum s := by
    rw [wilcoxonPosRankSum_def]
    exact Finset.single_le_sum (f := fun j : Fin n ↦ if s j then j.1 + 1 else 0)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  rw [hs, ite_eq_left rfl] at hle; omega

private lemma extFalse3_trunc3_of_le_three {n : ℕ} (hn : 3 ≤ n) {s : Fin n → Bool}
    (h : wilcoxonPosRankSum s ≤ 3) : extFalse3 n (trunc3 hn s) = s := by
  ext i; dsimp only [extFalse3, trunc3]; split_ifs with hlt
  · rfl
  · exact (eq_false_of_wilcoxonPosRankSum_le_three h (Nat.le_of_not_lt hlt)).symm

private lemma card_fin3_wilcoxonPosRankSum_le_three :
    (Finset.univ.filter fun t : Fin 3 → Bool ↦ wilcoxonPosRankSum t ≤ 3).card = 5 := by decide

/-- For every `n ≥ 3`, exactly `5` sign vectors satisfy `wilcoxonPosRankSum s ≤ 3`. -/
theorem card_wilcoxonPosRankSum_le_three {n : ℕ} (hn : 3 ≤ n) :
    (Finset.univ.filter fun s : Fin n → Bool ↦ wilcoxonPosRankSum s ≤ 3).card = 5 := by
  rw [← card_fin3_wilcoxonPosRankSum_le_three]; symm
  refine Finset.card_bij (fun t _ ↦ extFalse3 n t) ?_ ?_ ?_
  · intro t ht; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    rwa [wilcoxonPosRankSum_extFalse3 hn t]
  · intro t₁ _ t₂ _ heq
    have htr := congrArg (trunc3 hn) heq; rwa [trunc3_extFalse3 hn, trunc3_extFalse3 hn] at htr
  · intro s hs; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    refine ⟨trunc3 hn s, ?_, extFalse3_trunc3_of_le_three hn hs⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← wilcoxonPosRankSum_extFalse3 hn, extFalse3_trunc3_of_le_three hn hs]; exact hs

/-- For every `n ≥ 3`, `5` sign vectors satisfy `wilcoxonNegRankSum s ≤ 3`. -/
theorem card_wilcoxonNegRankSum_le_three {n : ℕ} (hn : 3 ≤ n) :
    (Finset.univ.filter fun s : Fin n → Bool ↦ wilcoxonNegRankSum s ≤ 3).card = 5 := by
  rw [← card_wilcoxonPosRankSum_le_three hn]
  refine Finset.card_bij (fun s _ ↦ fun i ↦ !(s i)) ?_ ?_ ?_
  · intro s hs; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    rwa [wilcoxonPosRankSum_not]
  · intro s₁ _ s₂ _ heq; ext i; simpa using congrFun heq i
  · intro s hs; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    refine ⟨fun i ↦ !(s i), ?_, by ext i; simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, wilcoxonNegRankSum_not]; exact hs

/-- For every `n ≥ 4`, `wilcoxonMinRankStat s ≤ 3` has exact cardinality $5 + 5 = 10$. -/
theorem card_wilcoxonMinRankStat_le_three {n : ℕ} (hn : 4 ≤ n) :
    (Finset.univ.filter fun s : Fin n → Bool ↦ wilcoxonMinRankStat s ≤ 3).card = 10 := by
  have hn3 : 3 ≤ n := by omega
  let P := Finset.univ.filter fun s : Fin n → Bool ↦ wilcoxonPosRankSum s ≤ 3
  let N := Finset.univ.filter fun s : Fin n → Bool ↦ wilcoxonNegRankSum s ≤ 3
  have hunion : (Finset.univ.filter fun s : Fin n → Bool ↦ wilcoxonMinRankStat s ≤ 3) = P ∪ N := by
    ext s; simp [P, N, wilcoxonMinRankStat_def, min_le_iff]
  have hmul : 20 ≤ n * (n + 1) := by nlinarith
  have htot : 10 ≤ wilcoxonTotalRankSum n := by rw [wilcoxonTotalRankSum_def]; omega
  have hdisj : Disjoint P N := Finset.disjoint_left.mpr fun s hsP hsN ↦ by
    simp only [P, N, Finset.mem_filter, Finset.mem_univ, true_and] at hsP hsN
    have hsum := wilcoxonPosRankSum_add_wilcoxonNegRankSum s; omega
  rw [hunion, Finset.card_union_of_disjoint hdisj, card_wilcoxonPosRankSum_le_three hn3,
    card_wilcoxonNegRankSum_le_three hn3]

/-- Exact formula $10 / 2^n$ for the two-sided Wilcoxon p-value at $W = 3$ when `4 ≤ n`. -/
theorem wilcoxonTwoSidedPValue_three {n : ℕ} (hn : 4 ≤ n) :
    wilcoxonTwoSidedPValue n 3 = 10 / (2 ^ n : ℝ) := by
  rw [wilcoxonTwoSidedPValue_def, card_wilcoxonMinRankStat_le_three hn]; norm_cast

/-- Exact two-sided Wilcoxon p-value $10 / 1024 = 5 / 512$ for $n = 10$ scenarios at $W = 3$. -/
theorem wilcoxonTwoSidedPValue_ten_three : wilcoxonTwoSidedPValue 10 3 = 10 / 1024 := by
  rw [wilcoxonTwoSidedPValue_three (by decide : 4 ≤ 10)]; norm_num

/-- Agreement $|p - 0.0098| < 5 \times 10^{-5}$ with the reported $n = 10, W = 3$ p-value. -/
theorem abs_wilcoxonTwoSidedPValue_ten_three_sub :
    |wilcoxonTwoSidedPValue 10 3 - 0.0098| < 5e-5 := by
  rw [wilcoxonTwoSidedPValue_ten_three]; norm_num

/-- A 9-of-10 concordant sign vector with sole discordance at rank $3$ (`i = 2`) has $W^- = 3$,
$W^+ = 52$, and $W = 3$. -/
theorem wilcoxonMinRankStat_nine_of_ten_rank_three :
    let s : Fin 10 → Bool := fun i ↦ i != ⟨2, by decide⟩
    wilcoxonNegRankSum s = 3 ∧ wilcoxonPosRankSum s = 52 ∧ wilcoxonMinRankStat s = 3 := by
  intro s
  have hneg : wilcoxonNegRankSum s = 3 := by
    rw [wilcoxonNegRankSum_def, Finset.sum_eq_single (⟨2, by decide⟩ : Fin 10)]
    · simp [s]
    · intro i _ hi; rw [ite_eq_left (bne_iff_ne.mpr hi)]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have htot : wilcoxonPosRankSum s + wilcoxonNegRankSum s = 55 := by
    rw [wilcoxonPosRankSum_add_wilcoxonNegRankSum, wilcoxonTotalRankSum_def]
  have hpos : wilcoxonPosRankSum s = 52 := by omega
  exact ⟨hneg, hpos, by rw [wilcoxonMinRankStat_def, hpos, hneg]; decide⟩
end WilcoxonSignedRank

/-! ### 5. Full Intended-Domain 36-Substation, 59-Line, 37-Load, 22-Generator, 1-Storage Witness -/

section JointIntendedDomainWitness
/-- Single-step closed-loop telemetry produced on `customizedGrid36Bus59Line` and `exp2StorageSpec`
when the controller greedily dispatches the 10 discrete generators against `lVis`. -/
noncomputable def evalGreedyControlStep (renBus : Fin 12 → Fin 36)
    (loadBus : Fin paperLoadDeviceCount → Fin 36) (E : ℝ) (pRen : Fin 12 → ℝ)
    (lVis lTrue : Fin paperLoadDeviceCount → ℝ) : PpoStepMetrics :=
  let target := (∑ d : Fin paperLoadDeviceCount, lVis d) - (∑ r : Fin 12, pRen r)
  let pGen : Fin 10 → ℝ := fun g ↦ ppoGeneratorLevel (greedyDiscreteGenLevels target g)
  let surplus := (∑ g : Fin 10, pGen g) + (∑ r : Fin 12, pRen r) -
    (∑ d : Fin paperLoadDeviceCount, lTrue d)
  let pStor := passiveStoragePower exp2StorageSpec E surplus
  let resMis := residualPowerMismatch exp2StorageSpec E surplus
  let pBus := busInjection exp2DispatchableBus renBus loadBus pGen pRen
    (fun v ↦ if v = exp2StorageBus then pStor else 0) lTrue
  let flow := customizedGrid36Bus59Line.dcSolvedLineFlow (fun _ ↦ true) 0 pBus
  let rho := customizedGrid36Bus59Line.lineLoadingRatio flow
  { preStorageMismatch := surplus, residualMismatch := resMis, storagePower := pStor
    soc := stateOfCharge exp2StorageSpec E, warnCount := warningLineCount (fun _ ↦ true) rho
    overCount := overloadLineCount (fun _ ↦ true) rho
    severity := overloadSeverity (fun _ ↦ true) rho, tripCount := 0, reconnected := false
    terminated := decide (ppoMismatchTerminationTol < |resMis|) }

private def witnessRenIdx (r : Fin 12) : Fin 10 := ⟨4 + r.1 / 2, by omega⟩
private def witnessLoadIdx (d : Fin paperLoadDeviceCount) : Fin 10 :=
  if h1 : d.1 < 16 then ⟨d.1 / 4, by omega⟩
  else if d.1 < 22 then 4
  else ⟨5 + (d.1 - 22) / 3, by have hd : d.1 < 37 := d.2; omega⟩
private def witnessRenBus (r : Fin 12) : Fin 36 := exp2DispatchableBus (witnessRenIdx r)
private def witnessLoadBus (d : Fin paperLoadDeviceCount) : Fin 36 :=
  exp2DispatchableBus (witnessLoadIdx d)
private lemma card_witnessRenIdx (k : Fin 10) :
    (Finset.univ.filter fun r : Fin 12 ↦ witnessRenIdx r = k).card =
      if k.1 < 4 then 0 else 2 := by fin_cases k <;> decide
private lemma card_witnessLoadIdx (k : Fin 10) :
    (Finset.univ.filter fun d : Fin paperLoadDeviceCount ↦ witnessLoadIdx d = k).card =
      if k.1 < 4 then 4 else if k.1 = 4 then 6 else 3 := by fin_cases k <;> decide

private lemma witness_busInjection_eq_zero {target : ℝ} {m : ℕ}
    (hm : greedyStepCount target = m) (hcases : m = 17 ∨ m = 18 ∨ m = 19)
    {lTrue : Fin paperLoadDeviceCount → ℝ} (hlTrue : ∀ d, lTrue d = 20)
    (hStor : passiveStoragePower exp2StorageSpec exp2InitialEnergy (20 * (m : ℝ) - 380) =
      380 - 20 * (m : ℝ)) :
    let pGen : Fin 10 → ℝ := fun g ↦ ppoGeneratorLevel (greedyDiscreteGenLevels target g)
    let pRen : Fin 12 → ℝ := fun _ ↦ 30
    let surplus := (∑ g : Fin 10, pGen g) + (∑ r : Fin 12, pRen r) -
      (∑ d : Fin paperLoadDeviceCount, lTrue d)
    busInjection exp2DispatchableBus witnessRenBus witnessLoadBus pGen pRen
      (fun v ↦ if v = exp2StorageBus then
        passiveStoragePower exp2StorageSpec exp2InitialEnergy surplus else 0) lTrue = 0 := by
  intro pGen pRen surplus
  have hsum_true : ∑ d : Fin paperLoadDeviceCount, lTrue d = 740 := by
    have hcard : Fintype.card (Fin paperLoadDeviceCount) = 37 := rfl
    simp_rw [hlTrue]; rw [Finset.sum_const, Finset.card_univ, hcard]; norm_num
  have hsur_eq : surplus = 20 * (m : ℝ) - 380 := by
    dsimp only [surplus, pGen, pRen]
    rw [sum_ppoGeneratorLevel_greedyDiscreteGenLevels, hm, hsum_true]; norm_num; ring
  ext v; rw [Pi.zero_apply, busInjection_def]
  by_cases hv : ∃ k : Fin 10, exp2DispatchableBus k = v
  · obtain ⟨k, rfl⟩ := hv
    have hg_sum : (∑ g : Fin 10,
        if exp2DispatchableBus g = exp2DispatchableBus k then pGen g else 0) = pGen k := by
      simp_rw [injective_exp2DispatchableBus.eq_iff]; simp
    have hr_sum : (∑ r : Fin 12,
        if witnessRenBus r = exp2DispatchableBus k then pRen r else 0) =
        30 * ((if k.1 < 4 then 0 else 2 : ℕ) : ℝ) := by
      dsimp only [witnessRenBus, pRen]
      simp_rw [injective_exp2DispatchableBus.eq_iff, ← Finset.sum_filter, Finset.sum_const,
        nsmul_eq_mul, card_witnessRenIdx k]; ring
    have hd_sum : (∑ d : Fin paperLoadDeviceCount,
        if witnessLoadBus d = exp2DispatchableBus k then lTrue d else 0) =
        20 * ((if k.1 < 4 then 4 else if k.1 = 4 then 6 else 3 : ℕ) : ℝ) := by
      dsimp only [witnessLoadBus]
      simp_rw [hlTrue, injective_exp2DispatchableBus.eq_iff, ← Finset.sum_filter,
        Finset.sum_const, nsmul_eq_mul, card_witnessLoadIdx k]; ring
    have hs_val : (if exp2DispatchableBus k = exp2StorageBus then
          passiveStoragePower exp2StorageSpec exp2InitialEnergy surplus else 0) =
        if k = 4 then 380 - 20 * (m : ℝ) else 0 := by
      simp only [← exp2DispatchableBus_four_eq_storageBus, injective_exp2DispatchableBus.eq_iff,
        hsur_eq, hStor]
    have hpGen_k : pGen k = 20 * ((min 4 (m - 4 * k.1) : ℕ) : ℝ) := by
      dsimp only [pGen, ppoGeneratorLevel, greedyDiscreteGenLevels]; rw [hm]
    rw [hg_sum, hr_sum, hd_sum, hs_val, hpGen_k]
    rcases hcases with rfl | rfl | rfl <;> (fin_cases k <;> norm_num)
  · push Not at hv
    have hg0 : (∑ g : Fin 10, if exp2DispatchableBus g = v then pGen g else 0) = 0 :=
      Finset.sum_eq_zero fun g _ ↦ ite_eq_right (hv g)
    have hr0 : (∑ r : Fin 12, if witnessRenBus r = v then pRen r else 0) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ ite_eq_right (hv (witnessRenIdx r))
    have hd0 : (∑ d : Fin paperLoadDeviceCount, if witnessLoadBus d = v then lTrue d else 0) = 0 :=
      Finset.sum_eq_zero fun d _ ↦ ite_eq_right (hv (witnessLoadIdx d))
    have hs0 : (if v = exp2StorageBus then
        passiveStoragePower exp2StorageSpec exp2InitialEnergy surplus else 0) = 0 := by
      rw [← exp2DispatchableBus_four_eq_storageBus]; exact ite_eq_right fun heq ↦ hv 4 heq.symm
    rw [hg0, hr0, hd0, hs0]; ring

/-- Full intended-domain closed-loop witness on `customizedGrid36Bus59Line` (36 substations,
59 lines, 10 dispatchable generators at `exp2DispatchableBus`, 12 renewable generators in
$(0, 60)\;\mathrm{MW}$, 37 loads, `exp2StorageSpec` at `exp2StorageBus` with
$E_0 = 500\;\mathrm{MWh}$, and 50-member EnSF posterior ensemble): jointly establishes
active-network connectivity, unique grounded DC power flow solvability, zero post-storage residual
mismatch (`< 1` MW) and strictly interior next-step stored energy across all three `LoadInfoMode`s,
exact EnSF damped score decomposition, strict EnSF load RMSE reduction over Forward plus
`paperStressGamma` stress amplification, strict step-reward ordering `Forward < EnSF < Truth ≤ 1`,
and 187-D observation invariance across all 150 non-load physical coordinates. -/
theorem exists_intended_domain_36bus_rl_ensf_witness :
    ∃ (renBus : Fin 12 → Fin 36) (loadBus : Fin paperLoadDeviceCount → Fin 36)
      (pRen : Fin 12 → ℝ) (nom lFwd : Fin paperLoadDeviceCount → ℝ) (s : Fin 1 → ℝ)
      (postEns : Fin paperEnsfEnsembleSize → Fin paperLoadDeviceCount → ℝ)
      (zBatch : Fin paperMiniBatchSize → EuclideanSpace ℝ (Fin paperLoadDeviceCount))
      (baseObs : PpoObservation),
      (customizedGrid36Bus59Line.activeSimpleGraph (fun _ ↦ true)).Connected ∧
      (∀ i, 0 < nom i) ∧ (∀ r, pRen r ∈ Set.Ioo 0 60) ∧
      IsNominalMultiplierBound s ∧
      IsNominalMultiplierBound (stressedLoadMultiplier paperStressGamma s) ∧
      (∃ m₀ m₁ : Fin paperEnsfEnsembleSize, postEns m₀ ≠ postEns m₁) ∧
      let lTrue := scaledTrueLoad s (fun _ ↦ lFwd) 0
      let lStress := scaledTrueLoad (stressedLoadMultiplier paperStressGamma s) (fun _ ↦ lFwd) 0
      let lEnsf := ensfLoadEstimate nom postEns
      let pNom := ∑ d : Fin paperLoadDeviceCount, nom d
      let yObs := arctanObs (normalizeLoad nom lTrue)
      (∀ mode : LoadInfoMode,
        let lVis := visibleLoad mode lFwd lEnsf lTrue
        let target := (∑ d : Fin paperLoadDeviceCount, lVis d) - (∑ r : Fin 12, pRen r)
        let pGen : Fin 10 → ℝ := fun g ↦ ppoGeneratorLevel (greedyDiscreteGenLevels target g)
        let surplus := (∑ g : Fin 10, pGen g) + (∑ r : Fin 12, pRen r) -
          (∑ d : Fin paperLoadDeviceCount, lTrue d)
        let pBus := busInjection exp2DispatchableBus renBus loadBus pGen pRen
          (fun v ↦ if v = exp2StorageBus then
            passiveStoragePower exp2StorageSpec exp2InitialEnergy surplus else 0) lTrue
        IsPowerBalanced pBus ∧
          (∃! θ : Fin 36 → ℝ, θ 0 = 0 ∧
            customizedGrid36Bus59Line.susceptanceMatrix (fun _ ↦ true) *ᵥ θ = pBus) ∧
          residualPowerMismatch exp2StorageSpec exp2InitialEnergy surplus = 0 ∧
          |residualPowerMismatch exp2StorageSpec exp2InitialEnergy surplus| <
            ppoMismatchTerminationTol ∧
          passiveNextEnergy exp2StorageSpec exp2InitialEnergy surplus ∈
            Set.Ioo 0 exp2StorageSpec.cap) ∧
      (∀ z : EuclideanSpace ℝ (Fin paperLoadDeviceCount),
        ProbabilityTheory.ensfPosteriorScore
            (fun z' τ ↦ ProbabilityTheory.ensfMcScore paperLoadDeviceCount τ zBatch z')
            ProbabilityTheory.ensfDamping
            (fun z' ↦ Real.exp (arctanLogLikelihood paperSigmaObs yObs z'.ofLp)) z 0.5 =
          ProbabilityTheory.ensfMcScore paperLoadDeviceCount 0.5 zBatch z +
            ProbabilityTheory.ensfDamping 0.5 •
              WithLp.toLp 2 (arctanLikelihoodScore paperSigmaObs yObs z.ofLp)) ∧
      0 < instantaneousLoadRmse lEnsf lTrue ∧
      instantaneousLoadRmse lEnsf lTrue < instantaneousLoadRmse lFwd lTrue ∧
      instantaneousLoadRmse lFwd lStress =
        paperStressGamma * instantaneousLoadRmse lFwd lTrue ∧
      instantaneousLoadRmse lFwd lTrue < instantaneousLoadRmse lFwd lStress ∧
      ppoStepReward pNom paperStoragePowerScale
          (evalGreedyControlStep renBus loadBus exp2InitialEnergy pRen lFwd lTrue) <
        ppoStepReward pNom paperStoragePowerScale
          (evalGreedyControlStep renBus loadBus exp2InitialEnergy pRen lEnsf lTrue) ∧
      ppoStepReward pNom paperStoragePowerScale
          (evalGreedyControlStep renBus loadBus exp2InitialEnergy pRen lEnsf lTrue) <
        ppoStepReward pNom paperStoragePowerScale
          (evalGreedyControlStep renBus loadBus exp2InitialEnergy pRen lTrue lTrue) ∧
      ppoStepReward pNom paperStoragePowerScale
          (evalGreedyControlStep renBus loadBus exp2InitialEnergy pRen lTrue lTrue) ≤ 1 ∧
      (∀ (mode₁ mode₂ : LoadInfoMode) (idx : Fin 187), 37 ≤ idx.1 →
        ppoObservationEquiv
            (baseObs.withReplacedLoadBlock (visibleLoad mode₁ lFwd lEnsf lTrue)) idx =
          ppoObservationEquiv
            (baseObs.withReplacedLoadBlock (visibleLoad mode₂ lFwd lEnsf lTrue)) idx) := by
  let pRen : Fin 12 → ℝ := fun _ ↦ 30
  let nom : Fin paperLoadDeviceCount → ℝ := fun _ ↦ 20
  let lFwd : Fin paperLoadDeviceCount → ℝ := fun _ ↦ 19
  let s : Fin 1 → ℝ := fun _ ↦ 20 / 19
  let lMid : Fin paperLoadDeviceCount → ℝ := fun _ ↦ 39 / 2
  let rawPert : Fin paperEnsfEnsembleSize → Fin paperLoadDeviceCount → ℝ :=
    fun m _ ↦ paperSigmaProc * (m.1 : ℝ)
  let anom : Fin paperEnsfEnsembleSize → Fin paperLoadDeviceCount → ℝ :=
    fun m i ↦ rawPert m i - ProbabilityTheory.ensembleMean rawPert i
  let postEns : Fin paperEnsfEnsembleSize → Fin paperLoadDeviceCount → ℝ :=
    ensfInitialPrior (normalizeLoad nom lMid) anom
  let zBatch : Fin paperMiniBatchSize → EuclideanSpace ℝ (Fin paperLoadDeviceCount) :=
    fun _ ↦ WithLp.toLp 2 (postEns ⟨0, by decide⟩)
  let baseObs : PpoObservation :=
    { load := lFwd, ren := pRen
      storage := ![stateOfCharge exp2StorageSpec exp2InitialEnergy, 0]
      summary := ![0, 0, 0, 0, 0, 0, timeOfDaySin 24 6, timeOfDayCos 24 6], line := fun _ ↦ 0
      status := fun _ ↦ if (healthyRelayState : LineRelayState).online then 1 else 0
      gen := fun g ↦ ppoGeneratorLevel (greedyDiscreteGenLevels 380 g) / 80 }
  have hγ_gt_one : 1 < paperStressGamma := fin37_loadAssimilation_stress_witness.2.2.2.2.2.1
  have hσ_pos : 0 < paperSigmaProc := fin37_loadAssimilation_stress_witness.2.2.2.2.1
  have hnom_pos : ∀ i, 0 < nom i := fun _ ↦ by dsimp only [nom]; norm_num
  have hpRen_mem : ∀ r, pRen r ∈ Set.Ioo 0 60 := fun _ ↦ by
    dsimp only [pRen]; constructor <;> norm_num
  have hs_bound : IsNominalMultiplierBound s := fun n ↦ by
    fin_cases n; simp only [s, Set.mem_Ioo]; norm_num
  have hγ_eq : paperStressGamma = 1.40 := rfl
  have hstress_bound : IsNominalMultiplierBound (stressedLoadMultiplier paperStressGamma s) :=
    fun n ↦ by
      fin_cases n; simp only [stressedLoadMultiplier_apply, s, hγ_eq, Set.mem_Ioo]; norm_num
  have hpost_distinct : ∃ m₀ m₁ : Fin paperEnsfEnsembleSize, postEns m₀ ≠ postEns m₁ := by
    refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩, fun heq ↦ ?_⟩
    have h0 := congrFun heq ⟨0, by decide⟩
    simp only [postEns, ensfInitialPrior_apply, anom, rawPert] at h0
    norm_num at h0; exact hσ_pos.ne' (by linarith)
  have hanom_mean : ProbabilityTheory.ensembleMean anom = 0 := by
    ext i; rw [ProbabilityTheory.ensembleMean_apply, Pi.zero_apply]
    have hsum := ProbabilityTheory.sum_ensembleAnomalyMatrix_eq_zero
      (by decide : 0 < paperEnsfEnsembleSize) rawPert i
    simpa [anom] using mul_eq_zero_of_right (paperEnsfEnsembleSize : ℝ)⁻¹ hsum
  have hensf_eq : ensfLoadEstimate nom postEns = lMid := by
    have hmean : ProbabilityTheory.ensembleMean postEns = normalizeLoad nom lMid := by
      dsimp only [postEns]
      rw [ensembleMean_ensfInitialPrior (by decide : 0 < paperEnsfEnsembleSize), hanom_mean,
        add_zero]
    rw [ensfLoadEstimate_def, hmean, reconstructLoad_normalizeLoad fun i ↦ (hnom_pos i).ne']
  have hlTrue_eq : ∀ d : Fin paperLoadDeviceCount, scaledTrueLoad s (fun _ ↦ lFwd) 0 d = 20 :=
    fun d ↦ by simp only [scaledTrueLoad_apply, s, lFwd]; norm_num
  let lTrue := scaledTrueLoad s (fun _ ↦ lFwd) 0
  have hcard37 : Fintype.card (Fin paperLoadDeviceCount) = 37 := rfl
  have hsum_ren : ∑ r : Fin 12, pRen r = 360 := by dsimp only [pRen]; norm_num
  have hsum_true : ∑ d : Fin paperLoadDeviceCount, lTrue d = 740 := by
    dsimp only [lTrue]; simp_rw [hlTrue_eq]; rw [Finset.sum_const, Finset.card_univ, hcard37]
    norm_num
  have hsum_fwd : ∑ d : Fin paperLoadDeviceCount, lFwd d = 703 := by
    dsimp only [lFwd]; rw [Finset.sum_const, Finset.card_univ, hcard37]; norm_num
  have hsum_mid : ∑ d : Fin paperLoadDeviceCount, lMid d = 1443 / 2 := by
    dsimp only [lMid]; rw [Finset.sum_const, Finset.card_univ, hcard37]; norm_num
  have hsum_nom : ∑ d : Fin paperLoadDeviceCount, nom d = 740 := by
    dsimp only [nom]; rw [Finset.sum_const, Finset.card_univ, hcard37]; norm_num
  have hStep : ∀ (t : ℝ) (k : ℕ), k ≤ 40 → (k : ℝ) ≤ (t + 10) / 20 →
      (t + 10) / 20 < (k : ℝ) + 1 → greedyStepCount t = k := fun t k hk h1 h2 ↦ by
    have hfl : ⌊(t + 10) / 20⌋₊ = k := (Nat.floor_eq_iff (by linarith)).mpr ⟨h1, h2⟩
    rw [greedyStepCount_def, hfl, min_eq_right hk]
  have hStep343 := hStep 343 17 (by decide) (by norm_num) (by norm_num)
  have hStep361 := hStep (723 / 2) 18 (by decide) (by norm_num) (by norm_num)
  have hStep380 := hStep 380 19 (by decide) (by norm_num) (by norm_num)
  have hStor_calc : ∀ sur : ℝ, (sur = -40 ∨ sur = -20 ∨ sur = 0) →
      passiveStoragePower exp2StorageSpec exp2InitialEnergy sur = -sur := by
    intro sur hsur
    rw [passiveStoragePower_def, storageNetPower_def, passiveChargePower_def,
      passiveDischargePower_def, maxFeasibleCharge_def, maxFeasibleDischarge_def,
      exp2StorageSpec_maxCharge, exp2StorageSpec_maxDischarge, exp2StorageSpec_cap,
      exp2StorageSpec_dt, exp2StorageSpec_etaCharge, exp2StorageSpec_etaDischarge,
      exp2InitialEnergy_def]
    rcases hsur with rfl | rfl | rfl <;> norm_num
  have hNext_mem : ∀ sur : ℝ, (sur = -40 ∨ sur = -20 ∨ sur = 0) →
      passiveNextEnergy exp2StorageSpec exp2InitialEnergy sur ∈
        Set.Ioo 0 exp2StorageSpec.cap := by
    intro sur hsur
    rw [passiveNextEnergy_def, storageNextEnergy_def, passiveChargePower_def,
      passiveDischargePower_def, maxFeasibleCharge_def, maxFeasibleDischarge_def,
      exp2StorageSpec_maxCharge, exp2StorageSpec_maxDischarge, exp2StorageSpec_cap,
      exp2StorageSpec_dt, exp2StorageSpec_etaCharge, exp2StorageSpec_etaDischarge,
      exp2InitialEnergy_def]
    rcases hsur with rfl | rfl | rfl <;> norm_num
  have hpBus_fwd := witness_busInjection_eq_zero hStep343 (Or.inl rfl) hlTrue_eq
    (by norm_num; simpa using hStor_calc (-40) (Or.inl rfl))
  have hpBus_mid := witness_busInjection_eq_zero hStep361 (Or.inr (Or.inl rfl)) hlTrue_eq
    (by norm_num; simpa using hStor_calc (-20) (Or.inr (Or.inl rfl)))
  have hpBus_tr := witness_busInjection_eq_zero hStep380 (Or.inr (Or.inr rfl)) hlTrue_eq
    (by norm_num; simpa using hStor_calc 0 (Or.inr (Or.inr rfl)))
  dsimp only at hpBus_fwd hpBus_mid hpBus_tr
  have ht_fwd : (∑ d, lFwd d) - (∑ r, pRen r) = 343 := by rw [hsum_fwd, hsum_ren]; norm_num
  have ht_mid : (∑ d, lMid d) - (∑ r, pRen r) = 723 / 2 := by rw [hsum_mid, hsum_ren]; norm_num
  have ht_tr : (∑ d, lTrue d) - (∑ r, pRen r) = 380 := by rw [hsum_true, hsum_ren]; norm_num
  have hsur_fwd : (∑ g, ppoGeneratorLevel (greedyDiscreteGenLevels 343 g)) + (∑ r, pRen r) -
      (∑ d, lTrue d) = -40 := by
    rw [sum_ppoGeneratorLevel_greedyDiscreteGenLevels, hStep343, hsum_ren, hsum_true]; norm_num
  have hsur_mid : (∑ g, ppoGeneratorLevel (greedyDiscreteGenLevels (723 / 2) g)) + (∑ r, pRen r) -
      (∑ d, lTrue d) = -20 := by
    rw [sum_ppoGeneratorLevel_greedyDiscreteGenLevels, hStep361, hsum_ren, hsum_true]; norm_num
  have hsur_tr : (∑ g, ppoGeneratorLevel (greedyDiscreteGenLevels 380 g)) + (∑ r, pRen r) -
      (∑ d, lTrue d) = 0 := by
    rw [sum_ppoGeneratorLevel_greedyDiscreteGenLevels, hStep380, hsum_ren, hsum_true]; norm_num
  have hres_fwd : residualPowerMismatch exp2StorageSpec exp2InitialEnergy (-40) = 0 := by
    rw [residualPowerMismatch_def, hStor_calc (-40) (Or.inl rfl)]; norm_num
  have hres_mid : residualPowerMismatch exp2StorageSpec exp2InitialEnergy (-20) = 0 := by
    rw [residualPowerMismatch_def, hStor_calc (-20) (Or.inr (Or.inl rfl))]; norm_num
  have hres_tr : residualPowerMismatch exp2StorageSpec exp2InitialEnergy 0 = 0 := by
    rw [residualPowerMismatch_def, hStor_calc 0 (Or.inr (Or.inr rfl))]; norm_num
  have hbal0 : IsPowerBalanced (0 : Fin 36 → ℝ) := by rw [isPowerBalanced_iff]; simp
  have hpNom_pos : 0 < ∑ d, nom d := by rw [hsum_nom]; norm_num
  have hpMaxS_pos : 0 < paperStoragePowerScale := by rw [paperStoragePowerScale_def]; norm_num
  let rho0 := customizedGrid36Bus59Line.lineLoadingRatio
    (customizedGrid36Bus59Line.dcSolvedLineFlow (fun _ ↦ true) 0 0)
  let mkM (sur : ℝ) : PpoStepMetrics :=
    { preStorageMismatch := sur, residualMismatch := 0, storagePower := -sur
      soc := stateOfCharge exp2StorageSpec exp2InitialEnergy
      warnCount := warningLineCount (fun _ ↦ true) rho0
      overCount := overloadLineCount (fun _ ↦ true) rho0
      severity := overloadSeverity (fun _ ↦ true) rho0
      tripCount := 0, reconnected := false, terminated := false }
  have hEvalEq : ∀ {lv : Fin paperLoadDeviceCount → ℝ} {t sur : ℝ},
      (∑ d, lv d) - (∑ r, pRen r) = t →
      (∑ g, ppoGeneratorLevel (greedyDiscreteGenLevels t g)) + (∑ r, pRen r) -
        (∑ d, lTrue d) = sur →
      residualPowerMismatch exp2StorageSpec exp2InitialEnergy sur = 0 →
      passiveStoragePower exp2StorageSpec exp2InitialEnergy sur = -sur →
      busInjection exp2DispatchableBus witnessRenBus witnessLoadBus
        (fun g ↦ ppoGeneratorLevel (greedyDiscreteGenLevels t g)) pRen
        (fun v ↦ if v = exp2StorageBus then
          passiveStoragePower exp2StorageSpec exp2InitialEnergy sur else 0) lTrue = 0 →
      evalGreedyControlStep witnessRenBus witnessLoadBus exp2InitialEnergy pRen lv lTrue =
        mkM sur := by
    intro lv t sur ht hs hr hp hb
    dsimp only [evalGreedyControlStep, mkM, rho0]
    rw [ht, hs, hb, hr, hp, ppoMismatchTerminationTol_def]; simp
  have hEvalFwd := hEvalEq ht_fwd hsur_fwd hres_fwd (hStor_calc (-40) (Or.inl rfl))
    (by rwa [hsur_fwd] at hpBus_fwd)
  have hEvalMid := hEvalEq ht_mid hsur_mid hres_mid (hStor_calc (-20) (Or.inr (Or.inl rfl)))
    (by rwa [hsur_mid] at hpBus_mid)
  have hEvalTr := hEvalEq ht_tr hsur_tr hres_tr (hStor_calc 0 (Or.inr (Or.inr rfl)))
    (by rwa [hsur_tr] at hpBus_tr)
  refine ⟨witnessRenBus, witnessLoadBus, pRen, nom, lFwd, s, postEns, zBatch, baseObs,
    connected_customizedGrid36Bus59Line, hnom_pos, hpRen_mem, hs_bound, hstress_bound,
    hpost_distinct, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro mode; cases mode with
    | forward =>
      dsimp only; rw [visibleLoad_forward, ht_fwd, hpBus_fwd, hsur_fwd]
      exact ⟨hbal0, existsUnique_dcPhaseAngle_customizedGrid36Bus59Line 0 hbal0, hres_fwd,
        by rw [hres_fwd, ppoMismatchTerminationTol_def]; norm_num, hNext_mem (-40) (Or.inl rfl)⟩
    | ensf =>
      dsimp only; rw [visibleLoad_ensf, hensf_eq, ht_mid, hpBus_mid, hsur_mid]
      exact ⟨hbal0, existsUnique_dcPhaseAngle_customizedGrid36Bus59Line 0 hbal0, hres_mid,
        by rw [hres_mid, ppoMismatchTerminationTol_def]; norm_num,
        hNext_mem (-20) (Or.inr (Or.inl rfl))⟩
    | truth =>
      dsimp only; rw [visibleLoad_truth, ht_tr, hpBus_tr, hsur_tr]
      exact ⟨hbal0, existsUnique_dcPhaseAngle_customizedGrid36Bus59Line 0 hbal0, hres_tr,
        by rw [hres_tr, ppoMismatchTerminationTol_def]; norm_num,
        hNext_mem 0 (Or.inr (Or.inr rfl))⟩
  · intro z; rw [ProbabilityTheory.ensfPosteriorScore_apply]
    have hlog : (fun z' : EuclideanSpace ℝ (Fin paperLoadDeviceCount) ↦
        Real.log (Real.exp (arctanLogLikelihood paperSigmaObs
          (arctanObs (normalizeLoad nom lTrue)) z'.ofLp))) =
        fun z' ↦ arctanLogLikelihood paperSigmaObs
          (arctanObs (normalizeLoad nom lTrue)) z'.ofLp := funext fun z' ↦ Real.log_exp _
    rw [hlog, gradient_arctanLogLikelihood]
  · rw [hensf_eq, instantaneousLoadRmse_eq_sqrt]; simp_rw [hlTrue_eq]; dsimp only [lMid]
    rw [Finset.sum_const, Finset.card_univ, hcard37]; exact Real.sqrt_pos.mpr (by norm_num)
  · rw [hensf_eq, instantaneousLoadRmse_eq_sqrt, instantaneousLoadRmse_eq_sqrt]
    simp_rw [hlTrue_eq]; dsimp only [lMid, lFwd]
    rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, hcard37]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · exact instantaneousLoadRmse_stressed_eq (by linarith : 0 ≤ paperStressGamma) s (fun _ ↦ lFwd) 0
  · have hst := instantaneousLoadRmse_stressed_eq (by linarith : 0 ≤ paperStressGamma)
      s (fun _ ↦ lFwd) 0
    have hpos_fwd : 0 < instantaneousLoadRmse lFwd lTrue := by
      rw [instantaneousLoadRmse_eq_sqrt]; dsimp only [lTrue]; simp_rw [hlTrue_eq]; dsimp only [lFwd]
      rw [Finset.sum_const, Finset.card_univ, hcard37]; exact Real.sqrt_pos.mpr (by norm_num)
    rw [hst]; nlinarith
  · rw [hensf_eq, hEvalFwd, hEvalMid]
    exact ppoStepReward_strict_anti_mismatch hpNom_pos hpMaxS_pos (by dsimp [mkM]; norm_num)
      le_rfl (by dsimp [mkM]; norm_num) rfl rfl rfl rfl rfl rfl rfl
  · rw [hensf_eq, hEvalMid, hEvalTr]
    exact ppoStepReward_strict_anti_mismatch hpNom_pos hpMaxS_pos (by dsimp [mkM]; norm_num)
      le_rfl (by dsimp [mkM]; norm_num) rfl rfl rfl rfl rfl rfl rfl
  · apply ppoStepReward_le_one hpNom_pos hpMaxS_pos
    dsimp only [evalGreedyControlStep]; exact overloadSeverity_nonneg _ _
  · intro mode₁ mode₂ idx hidx
    exact ppoObservationEquiv_visibleLoad_mode_invariant_of_ge_37 baseObs mode₁ mode₂ _ _ _ hidx
end JointIntendedDomainWitness

end PowerGrid

end Papers.arxiv_2609_27229

end
