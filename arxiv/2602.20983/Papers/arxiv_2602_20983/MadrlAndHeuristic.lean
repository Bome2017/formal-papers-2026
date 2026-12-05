module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thien Duc Hua, Mohammadali Mohammadi, Hien
   Quoc Ngo, Michail Matthaiou, "Cell-Free Massive MIMO-Assisted SWIPT Using Stacked Intelligent
   Metasurfaces", arXiv:2602.20983 (v1), https://arxiv.org/abs/2602.20983. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2602_20983.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2602_20983.ChannelEstimation

/-!
# CTDE Multi-Agent DRL Strategy and Heuristic SIM Phase-Shift Design

Formalization of the Centralized Training with Decentralized Execution (CTDE) Multi-Agent Deep
Reinforcement Learning (MADRL) framework and the layer-by-layer Heuristic Phase-Shift (HPS)
search for SIM-assisted Cell-Free Massive MIMO SWIPT, under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2602.20983».localState`, `localObsDim`, `globalObsDim`, `localActionDim`,
  `localActionDim_simLayers`, `globalActionDim`, `madrlTotalNeurons`, `sadrlTotalNeurons`,
  `ctdeActorForwardOps`, `ctdeActorInferenceOps`, `ctceActorInferenceOps`: Markovian dimensions
  and complexity bounds.
* `Papers.«arxiv-2602.20983».discretizeMode`, `normalizePhaseShift`, `paperPowerNorm`,
  `softmaxPowerNorm`, `counterexample_eq34_power_norm_violates_budget`,
  `normalizedAction_satisfies_power_and_bounds`, `isSwiptOriginFeasible_of_normalizedAction_qos`,
  `isSwiptOriginFeasibleSim_of_normalizedAction_qos`: action normalization, budget-violation
  counterexample, and softmax/SIM-coupled feasibility guarantees.
* `Papers.«arxiv-2602.20983».frobenius_norm_sq_eq_simTraceGain`,
  `frobenius_norm_eq_sqrt_simTraceGain`, `simBeamformingMetric`, `heImprovement`, `minMaxScale`,
  `normalizedJointReward`, `runningMinUpdate`, `runningMaxUpdatePaper`, `runningMaxUpdate`,
  `counterexample_runningMax_min_typo`, `minMaxScale_runningSeq_mem_Icc`: Frobenius beamforming
  bridge, bounded joint reward properties, and dynamic min-max tracking invariants.
* `Papers.«arxiv-2602.20983».simTraceGain_eq_zero_iff`,
  `simTraceGain_one_layer_indep_of_phase`,
  `exists_two_layer_phase_strictly_increases_simTraceGain`, `bestCandidateIdx`, `apSimObjective`,
  `apSimObjective_eq_simTraceGain_simCascadeMatrix`, `hpsLayerUpdate`, `hpsPrefixSweep`,
  `hpsApSearch`, `hpsSearch`, `hpsLayerUpdate_ge_all_candidates`,
  `hpsSearch_monotone_of_current_in_candidates`, `hpsComplexityOps`, `hpsComplexityOps_pos`:
  SIM trace properties, multi-layer focusing example, HPS coordinate-ascent monotonicity, and
  per-sweep arithmetic complexity count.

## Source correspondence

* `arXiv:2602.20983v1`, Section IV (`\label{sec:CTDE}`, `\label{sec:markovian}`,
  `\label{eq:MLstate}`, `\label{tab:complexity_comparison}`, `\label{sec:normalization}`,
  `\label{eq:LocalAction}`, `\label{eq:MLreward}`, `\label{eq:maxmin_scaling}`).
  `localActionDim` takes total SIM layer count `L` (so an `(L + 1)`-layer cascade
  `simCascadeMatrixAll` uses `localActionDim K (L + 1) S`), and `normalizePhaseShift_mem_Icc`
  maps `[0, 1]` onto `[0, 2π]` matching Eq. (30f) (`\label{ct:SIM:phaseshift}`).
* `arXiv:2602.20983v1`, Section V-A (`\label{subsec:heu}`, `\label{eq:heu:obj}`,
  Algorithm 1 `\label{alg:layerbylayerSIM}`), including the $\mathcal{O}(M C S L^2)$ sweep
  complexity (`hpsComplexityOps` with `numLayers = L + 1`). Algorithm 1 line 1 samples initial
  phases in `[0, 2π)` (a subset of `[0, 2π]`), and `hpsSearch_monotone_of_current_in_candidates`
  adds the explicit retention guard `hMem` (whereas literal Algorithm 1 draws fresh candidates).
-/

public section

namespace Papers.arxiv_2602_20983

open scoped Matrix ComplexConjugate

/-! ### 1. Markovian Observation/Action Dimensions and DRL Complexity Analysis -/

/-- Local Markovian state pair `(prevSumHE, localBeta)` observed by an access-point agent. -/
def localState {K : ℕ} (prevSumHE : ℝ) (localBeta : Fin K → ℝ) : ℝ × (Fin K → ℝ) :=
  (prevSumHE, localBeta)
theorem localState_def {K : ℕ} :
    localState (K := K) = fun prevSumHE localBeta ↦ (prevSumHE, localBeta) := by rfl
@[simp] theorem localState_apply {K : ℕ} (prevSumHE : ℝ) (localBeta : Fin K → ℝ) :
    localState prevSumHE localBeta = (prevSumHE, localBeta) := by rfl

/-- Local observation dimension $d_{\mathrm{lo}} = 1 + K$ of each decentralized actor. -/
def localObsDim (K : ℕ) : ℕ := 1 + K
theorem localObsDim_def : localObsDim = fun K ↦ 1 + K := by rfl
@[simp] theorem localObsDim_apply (K : ℕ) : localObsDim K = 1 + K := by rfl

/-- Global observation dimension $d_{\mathrm{go}} = 1 + M K$ across $M$ APs and $K$ receivers. -/
def globalObsDim (M K : ℕ) : ℕ := 1 + M * K
theorem globalObsDim_def : globalObsDim = fun M K ↦ 1 + M * K := by rfl
@[simp] theorem globalObsDim_apply (M K : ℕ) : globalObsDim M K = 1 + M * K := by rfl

/-- Local action dimension $d_{\mathrm{la}} = 1 + K + L S$ for one access point, where `L` is
the total number of SIM metasurface layers (`Fin L`, i.e., `L = L' + 1` when matched to an
`(L' + 1)`-layer SIM cascade `simCascadeMatrixAll` and `hpsSearch`). -/
def localActionDim (K L S : ℕ) : ℕ := 1 + K + L * S
theorem localActionDim_def : localActionDim = fun K L S ↦ 1 + K + L * S := by rfl
@[simp] theorem localActionDim_apply (K L S : ℕ) : localActionDim K L S = 1 + K + L * S := by rfl

/-- Local action dimension $1 + K + (L + 1) S$ specialized to an `(L + 1)`-layer SIM
(`Fin (L + 1) → Fin S → ℝ`) as in `simCascadeMatrixAll` and `hpsSearch`. -/
theorem localActionDim_simLayers (K L S : ℕ) :
    localActionDim K (L + 1) S = 1 + K + (L + 1) * S := by rfl

/-- Global joint action dimension $d_{\mathrm{ga}} = M d_{\mathrm{la}}$ across all $M$ APs. -/
def globalActionDim (M K L S : ℕ) : ℕ := M * localActionDim K L S
theorem globalActionDim_def :
    globalActionDim = fun M K L S ↦ M * localActionDim K L S := by rfl
@[simp] theorem globalActionDim_apply (M K L S : ℕ) :
    globalActionDim M K L S = M * localActionDim K L S := by rfl

/-- Total neuron count $M P_{A,\mathrm{MA}} + P_{C,\mathrm{MA}}$ of a multi-agent architecture. -/
def madrlTotalNeurons (M pActorMA pCriticMA : ℕ) : ℕ := M * pActorMA + pCriticMA
theorem madrlTotalNeurons_def :
    madrlTotalNeurons = fun M pActorMA pCriticMA ↦ M * pActorMA + pCriticMA := by rfl
@[simp] theorem madrlTotalNeurons_apply (M pActorMA pCriticMA : ℕ) :
    madrlTotalNeurons M pActorMA pCriticMA = M * pActorMA + pCriticMA := by rfl

/-- Total neuron count $P_{A,\mathrm{SA}} + P_{C,\mathrm{SA}}$ of a single-agent architecture. -/
def sadrlTotalNeurons (pActorSA pCriticSA : ℕ) : ℕ := pActorSA + pCriticSA
theorem sadrlTotalNeurons_def :
    sadrlTotalNeurons = fun pActorSA pCriticSA ↦ pActorSA + pCriticSA := by rfl
@[simp] theorem sadrlTotalNeurons_apply (pActorSA pCriticSA : ℕ) :
    sadrlTotalNeurons pActorSA pCriticSA = pActorSA + pCriticSA := by rfl

/-- Aggregate actor forward-pass operation scale $M L_A d_{\mathrm{lo}} d_{\mathrm{la}}$ across
all $M$ decentralized actors during training. -/
def ctdeActorForwardOps (M layersActorMA K L S : ℕ) : ℕ :=
  M * layersActorMA * localObsDim K * localActionDim K L S
theorem ctdeActorForwardOps_def :
    ctdeActorForwardOps =
      fun M layersActorMA K L S ↦ M * layersActorMA * localObsDim K * localActionDim K L S := by
  rfl
@[simp] theorem ctdeActorForwardOps_apply (M layersActorMA K L S : ℕ) :
    ctdeActorForwardOps M layersActorMA K L S =
      M * layersActorMA * localObsDim K * localActionDim K L S := by rfl

/-- Per-agent post-training decentralized execution operation scale $L_A d_{\mathrm{lo}}
d_{\mathrm{la}}$. -/
def ctdeActorInferenceOps (layersActorMA K L S : ℕ) : ℕ :=
  layersActorMA * localObsDim K * localActionDim K L S
theorem ctdeActorInferenceOps_def :
    ctdeActorInferenceOps =
      fun layersActorMA K L S ↦ layersActorMA * localObsDim K * localActionDim K L S := by rfl
@[simp] theorem ctdeActorInferenceOps_apply (layersActorMA K L S : ℕ) :
    ctdeActorInferenceOps layersActorMA K L S =
      layersActorMA * localObsDim K * localActionDim K L S := by rfl

/-- Centralized single-agent actor forward-pass and execution operation scale $L_A d_{\mathrm{go}}
d_{\mathrm{ga}}$. -/
def ctceActorInferenceOps (layersActorSA M K L S : ℕ) : ℕ :=
  layersActorSA * globalObsDim M K * globalActionDim M K L S
theorem ctceActorInferenceOps_def :
    ctceActorInferenceOps =
      fun layersActorSA M K L S ↦ layersActorSA * globalObsDim M K * globalActionDim M K L S := by
  rfl
@[simp] theorem ctceActorInferenceOps_apply (layersActorSA M K L S : ℕ) :
    ctceActorInferenceOps layersActorSA M K L S =
      layersActorSA * globalObsDim M K * globalActionDim M K L S := by rfl

/-- Expanded product form $M (1 + K + L S)$ of the global joint action dimension. -/
theorem globalActionDim_eq_mul (M K L S : ℕ) :
    globalActionDim M K L S = M * (1 + K + L * S) := by simp

/-- Channel-observation dimension of the global state scales by $M$ over the local state. -/
theorem globalObsDim_sub_one (M K : ℕ) :
    globalObsDim M K - 1 = M * (localObsDim K - 1) := by simp

/-- Strict dimensional reduction $d_{\mathrm{lo}} < d_{\mathrm{go}}$ for $M \ge 2, K \ge 1$. -/
theorem localObsDim_lt_globalObsDim {M K : ℕ} (hM : 2 ≤ M) (hK : 1 ≤ K) :
    localObsDim K < globalObsDim M K := by
  simp only [localObsDim_apply, globalObsDim_apply]; nlinarith

/-- Strict dimensional reduction $d_{\mathrm{la}} < d_{\mathrm{ga}}$ whenever $M \ge 2$. -/
theorem localActionDim_lt_globalActionDim {M K L S : ℕ} (hM : 2 ≤ M) :
    localActionDim K L S < globalActionDim M K L S := by
  simp only [localActionDim_apply, globalActionDim_apply]
  have hpos : 0 < 1 + K + L * S := by positivity
  nlinarith

/-- Even summed across all $M$ agents, decentralized actor forward-pass operations are strictly
fewer than centralized single-agent actor inference operations for equal depth $L_A \ge 1$,
$M \ge 2$, and $K \ge 1$. -/
theorem mul_ctdeActorInferenceOps_lt_ctceActorInferenceOps {L_A M K L S : ℕ}
    (hLA : 1 ≤ L_A) (hM : 2 ≤ M) (hK : 1 ≤ K) :
    M * ctdeActorInferenceOps L_A K L S < ctceActorInferenceOps L_A M K L S := by
  simp only [ctdeActorInferenceOps_apply, ctceActorInferenceOps_apply, localObsDim_apply,
    globalObsDim_apply, globalActionDim_apply, localActionDim_apply]
  have hAct : 0 < 1 + K + L * S := by positivity
  have hMK : M * K < M * (M * K) := by
    simpa [Nat.one_mul] using
      Nat.mul_lt_mul_of_pos_right (by omega : 1 < M) (Nat.mul_pos (by omega) hK)
  have hObs : M * (1 + K) < (1 + M * K) * M := by
    calc
      M * (1 + K) = M + M * K := by ring
      _ < M + M * (M * K) := Nat.add_lt_add_left hMK M
      _ = (1 + M * K) * M := by ring
  calc
    M * (L_A * (1 + K) * (1 + K + L * S))
      = L_A * (M * (1 + K)) * (1 + K + L * S) := by ring
    _ < L_A * ((1 + M * K) * M) * (1 + K + L * S) :=
      Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hObs hLA) hAct
    _ = L_A * (1 + M * K) * (M * (1 + K + L * S)) := by ring

/-- Centralized actor execution cost grows at least quadratically as $M^2 K L_A d_{\mathrm{la}}$,
whereas per-agent decentralized execution cost `ctdeActorInferenceOps` is independent of $M$. -/
theorem quadratic_lower_bound_ctceActorInferenceOps {L_A M K L S : ℕ}
    (hLA : 1 ≤ L_A) (hM : 1 ≤ M) :
    M ^ 2 * K * L_A * localActionDim K L S < ctceActorInferenceOps L_A M K L S := by
  simp only [ctceActorInferenceOps_apply, globalObsDim_apply, globalActionDim_apply,
    localActionDim_apply]
  have hAct : 0 < 1 + K + L * S := by positivity
  have hQuad : M ^ 2 * K < (1 + M * K) * M := by
    calc
      M ^ 2 * K = 0 + M ^ 2 * K := by ring
      _ < M + M ^ 2 * K := Nat.add_lt_add_right hM (M ^ 2 * K)
      _ = (1 + M * K) * M := by ring
  calc
    M ^ 2 * K * L_A * (1 + K + L * S)
      = L_A * (M ^ 2 * K) * (1 + K + L * S) := by ring
    _ < L_A * ((1 + M * K) * M) * (1 + K + L * S) :=
      Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hQuad hLA) hAct
    _ = L_A * (1 + M * K) * (M * (1 + K + L * S)) := by ring

/-! ### 2. Constraint-Satisfied Action Normalization and Power-Budget Repair -/

/-- Binary step discretization mapping raw mode activation `aRaw` to `1` for `aRaw ≥ 1/2` and `0`
otherwise. -/
noncomputable def discretizeMode (aRaw : ℝ) : ℝ := if (1 / 2 : ℝ) ≤ aRaw then 1 else 0
theorem discretizeMode_def :
    discretizeMode = fun aRaw ↦ if (1 / 2 : ℝ) ≤ aRaw then 1 else 0 := by rfl
@[simp] theorem discretizeMode_apply (aRaw : ℝ) :
    discretizeMode aRaw = if (1 / 2 : ℝ) ≤ aRaw then 1 else 0 := by rfl

/-- Step discretization always outputs a binary indicator in `{0, 1}`. -/
theorem discretizeMode_mem_zero_one (aRaw : ℝ) :
    discretizeMode aRaw = 0 ∨ discretizeMode aRaw = 1 := by
  rw [discretizeMode_apply]; split_ifs <;> simp

/-- Step discretization always lies in `[0, 1]`. -/
theorem discretizeMode_mem_Icc (aRaw : ℝ) : discretizeMode aRaw ∈ Set.Icc (0 : ℝ) 1 := by
  rcases discretizeMode_mem_zero_one aRaw with h | h <;> rw [h] <;> simp

/-- Linear scaling `2π δ` mapping normalized raw phase action `δ ∈ [0, 1]` into `[0, 2π]`. -/
noncomputable def normalizePhaseShift (delta : ℝ) : ℝ := 2 * Real.pi * delta
theorem normalizePhaseShift_def : normalizePhaseShift = fun delta ↦ 2 * Real.pi * delta := by rfl
@[simp] theorem normalizePhaseShift_apply (delta : ℝ) :
    normalizePhaseShift delta = 2 * Real.pi * delta := by rfl

/-- Phase normalization maps `[0, 1]` onto `[0, 2π]`, matching the closed phase-shift constraint
interval `[0, 2π]` (whereas stochastic initialization in Algorithm 1 samples initial phases in the
half-open interval `[0, 2π)`). -/
theorem normalizePhaseShift_mem_Icc {delta : ℝ} (h : delta ∈ Set.Icc (0 : ℝ) 1) :
    normalizePhaseShift delta ∈ Set.Icc 0 (2 * Real.pi) := by
  rw [normalizePhaseShift_apply]
  exact ⟨mul_nonneg (by positivity) h.1, by nlinarith [Real.pi_pos, h.2]⟩

/-- Literal exponential-of-sum power expression
$\exp(\varrho_k) (\exp(\sum_{k'} \varrho_{k'}))^{-1}$ with the sum inside the exponential. -/
noncomputable def paperPowerNorm {K : ℕ} (varrho : Fin K → ℝ) (k : Fin K) : ℝ :=
  Real.exp (varrho k) * (Real.exp (∑ k' : Fin K, varrho k'))⁻¹
theorem paperPowerNorm_def {K : ℕ} (varrho : Fin K → ℝ) :
    paperPowerNorm varrho =
      fun k ↦ Real.exp (varrho k) * (Real.exp (∑ k' : Fin K, varrho k'))⁻¹ := by rfl
@[simp] theorem paperPowerNorm_apply {K : ℕ} (varrho : Fin K → ℝ) (k : Fin K) :
    paperPowerNorm varrho k =
      Real.exp (varrho k) * (Real.exp (∑ k' : Fin K, varrho k'))⁻¹ := by rfl

/-- Counterexample showing that `paperPowerNorm` violates the per-AP normalized power budget for
$K_{\mathtt{I}} = 3$ and $K_{\mathtt{E}} = 4$: at `0 ∈ [0, 1]^K`, the power sums equal `3` and
`4`, so every binary mode `a ∈ {0, 1}` yields total allocated power strictly exceeding `1`. -/
theorem counterexample_eq34_power_norm_violates_budget :
    ∃ (varrhoI : Fin 3 → ℝ) (varrhoE : Fin 4 → ℝ),
      (∀ ki, varrhoI ki ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ ke, varrhoE ke ∈ Set.Icc (0 : ℝ) 1) ∧
      (∑ ki : Fin 3, paperPowerNorm varrhoI ki = 3) ∧
      (∑ ke : Fin 4, paperPowerNorm varrhoE ke = 4) ∧
      ∀ a : ℝ, (a = 0 ∨ a = 1) →
        1 < a * (∑ ki : Fin 3, paperPowerNorm varrhoI ki) +
          (1 - a) * (∑ ke : Fin 4, paperPowerNorm varrhoE ke) := by
  refine ⟨0, 0, fun _ ↦ ⟨le_rfl, zero_le_one⟩, fun _ ↦ ⟨le_rfl, zero_le_one⟩,
    by simp, by simp, ?_⟩
  intro a ha; rcases ha with rfl | rfl <;> simp

/-- Softmax power-allocation normalization $\exp(\varrho_k) / \sum_{k'} \exp(\varrho_{k'})$. -/
noncomputable def softmaxPowerNorm {K : ℕ} (varrho : Fin K → ℝ) (k : Fin K) : ℝ :=
  Real.exp (varrho k) / ∑ k' : Fin K, Real.exp (varrho k')
theorem softmaxPowerNorm_def {K : ℕ} (varrho : Fin K → ℝ) :
    softmaxPowerNorm varrho =
      fun k ↦ Real.exp (varrho k) / ∑ k' : Fin K, Real.exp (varrho k') := by rfl
@[simp] theorem softmaxPowerNorm_apply {K : ℕ} (varrho : Fin K → ℝ) (k : Fin K) :
    softmaxPowerNorm varrho k = Real.exp (varrho k) / ∑ k' : Fin K, Real.exp (varrho k') := by rfl

/-- Softmax power-allocation coefficients are strictly positive on any nonempty receiver set. -/
theorem softmaxPowerNorm_pos {K : ℕ} [Nonempty (Fin K)] (varrho : Fin K → ℝ) (k : Fin K) :
    0 < softmaxPowerNorm varrho k := by
  rw [softmaxPowerNorm_apply]
  exact div_pos (Real.exp_pos _) (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty)

/-- Softmax power-allocation coefficients are nonnegative for all `K`. -/
theorem softmaxPowerNorm_nonneg {K : ℕ} (varrho : Fin K → ℝ) (k : Fin K) :
    0 ≤ softmaxPowerNorm varrho k := by
  rw [softmaxPowerNorm_apply]
  exact div_nonneg (Real.exp_nonneg _) (Finset.sum_nonneg fun _ _ ↦ Real.exp_nonneg _)

/-- Softmax power-allocation coefficients sum to `1` on any nonempty receiver set. -/
theorem sum_softmaxPowerNorm_eq_one {K : ℕ} [Nonempty (Fin K)] (varrho : Fin K → ℝ) :
    ∑ k : Fin K, softmaxPowerNorm varrho k = 1 := by
  simp only [softmaxPowerNorm_apply, ← Finset.sum_div]
  exact div_self (ne_of_gt (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty))

/-- Normalized joint action built from `discretizeMode`, `softmaxPowerNorm`, and
`normalizePhaseShift` satisfies all action-domain constraints for `delta m l s ∈ [0, 1]`, where
`L` is the total number of SIM metasurface layers (`Fin L`, i.e., `L = L' + 1` for an
`(L' + 1)`-layer cascade `simCascadeMatrixAll`). -/
theorem normalizedAction_satisfies_power_and_bounds {M K_I K_E L S : ℕ}
    [Nonempty (Fin K_I)] [Nonempty (Fin K_E)]
    (aRaw : Fin M → ℝ) (varrhoI : Fin M → Fin K_I → ℝ) (varrhoE : Fin M → Fin K_E → ℝ)
    (delta : Fin M → Fin L → Fin S → ℝ)
    (hDelta : ∀ m l s, delta m l s ∈ Set.Icc (0 : ℝ) 1) :
    (∀ m : Fin M,
        discretizeMode (aRaw m) * (∑ ki : Fin K_I, softmaxPowerNorm (varrhoI m) ki) +
          (1 - discretizeMode (aRaw m)) *
            (∑ ke : Fin K_E, softmaxPowerNorm (varrhoE m) ke) ≤ 1) ∧
      (∀ m : Fin M, ∀ ki : Fin K_I, 0 ≤ softmaxPowerNorm (varrhoI m) ki) ∧
      (∀ m : Fin M, ∀ ke : Fin K_E, 0 ≤ softmaxPowerNorm (varrhoE m) ke) ∧
      (∀ m : Fin M, discretizeMode (aRaw m) = 0 ∨ discretizeMode (aRaw m) = 1) ∧
      (∀ m : Fin M, ∀ l : Fin L, ∀ s : Fin S,
        0 ≤ normalizePhaseShift (delta m l s) ∧
          normalizePhaseShift (delta m l s) ≤ 2 * Real.pi) := by
  refine ⟨?_, fun m ki ↦ softmaxPowerNorm_nonneg _ _, fun m ke ↦ softmaxPowerNorm_nonneg _ _,
    fun m ↦ discretizeMode_mem_zero_one _, fun m l s ↦ normalizePhaseShift_mem_Icc (hDelta m l s)⟩
  intro m; rw [sum_softmaxPowerNorm_eq_one, sum_softmaxPowerNorm_eq_one]; linarith

/-- Whenever a normalized MADRL action meets the harvested-energy and spectral-efficiency QoS
thresholds, it satisfies `IsSwiptOriginFeasible` across all `L` total SIM metasurface layers
(`Fin L`, i.e., `L = L' + 1` when coupled to `simCascadeMatrixAll`). -/
theorem isSwiptOriginFeasible_of_normalizedAction_qos {M K_I K_E L S : ℕ}
    [Nonempty (Fin K_I)] [Nonempty (Fin K_E)]
    (tau tauC sigmaSq rhoD phi xi chi : ℝ) (N : ℕ)
    (PsetI : Fin K_I → Finset (Fin K_I)) (PsetE : Fin K_E → Finset (Fin K_E))
    (alphaZF barE : Fin M → Fin K_I → ℝ) (dBar : Fin M → Fin K_E → ℝ)
    (eBar fBar : Fin M → Fin K_E → Fin K_E → ℝ) (hBar : Fin M → Fin K_E → ℝ)
    (gammaMin : Fin K_E → ℝ) (seMin : Fin K_I → ℝ)
    (aRaw : Fin M → ℝ) (varrhoI : Fin M → Fin K_I → ℝ) (varrhoE : Fin M → Fin K_E → ℝ)
    (delta : Fin M → Fin L → Fin S → ℝ)
    (hDelta : ∀ m l s, delta m l s ∈ Set.Icc (0 : ℝ) 1)
    (hHE : ∀ ke : Fin K_E,
      gammaMin ke ≤
        nlehHarvestedEnergy phi xi chi
          (averageRfEnergy tau tauC sigmaSq rhoD N PsetE dBar eBar fBar hBar
            (fun m ↦ discretizeMode (aRaw m))
            (fun m ↦ softmaxPowerNorm (varrhoI m))
            (fun m ↦ softmaxPowerNorm (varrhoE m)) ke))
    (hSE : ∀ ki : Fin K_I,
      seMin ki ≤
        spectralEfficiency tau tauC
          (closedFormSINR rhoD PsetI alphaZF barE
            (fun m ↦ discretizeMode (aRaw m))
            (fun m ↦ softmaxPowerNorm (varrhoI m))
            (fun m ↦ softmaxPowerNorm (varrhoE m)) ki)) :
    IsSwiptOriginFeasible tau tauC sigmaSq rhoD phi xi chi N PsetI PsetE
      alphaZF barE dBar eBar fBar hBar gammaMin seMin
      (fun m ↦ discretizeMode (aRaw m))
      (fun m ↦ softmaxPowerNorm (varrhoI m))
      (fun m ↦ softmaxPowerNorm (varrhoE m))
      (fun m l s ↦ normalizePhaseShift (delta m l s)) := by
  rw [isSwiptOriginFeasible_iff]
  exact ⟨hHE, hSE, normalizedAction_satisfies_power_and_bounds aRaw varrhoI varrhoE delta hDelta⟩

/-- Phase-coupled feasibility guarantee: whenever a normalized MADRL action on an
`(L + 1)`-layer SIM satisfies the harvested-energy and spectral-efficiency QoS thresholds
evaluated on the SIM-derived coefficients for
`F m := simCascadeMatrixAll (H₁ m) (H m) (fun l s ↦ normalizePhaseShift (delta m l s))`, it
satisfies `IsSwiptOriginFeasibleSim` across all `L + 1` SIM layers. -/
theorem isSwiptOriginFeasibleSim_of_normalizedAction_qos {M K_I K_E L S N : ℕ}
    [Nonempty (Fin K_I)] [Nonempty (Fin K_E)]
    (H₁ : Fin M → Matrix (Fin S) (Fin N) ℂ)
    (H : Fin M → Fin L → Matrix (Fin S) (Fin S) ℂ)
    (tau tauC sigmaSq rhoD rhoU phi xi chi kappa : ℝ)
    (PsetI : Fin K_I → Finset (Fin K_I)) (PsetE : Fin K_E → Finset (Fin K_E))
    (barBetaI : Fin M → Fin K_I → ℝ) (barBetaE : Fin M → Fin K_E → ℝ)
    (zBarI : Fin M → Fin K_I → Fin S → ℂ) (zBarE : Fin M → Fin K_E → Fin S → ℂ)
    (gammaMin : Fin K_E → ℝ) (seMin : Fin K_I → ℝ)
    (aRaw : Fin M → ℝ) (varrhoI : Fin M → Fin K_I → ℝ) (varrhoE : Fin M → Fin K_E → ℝ)
    (delta : Fin M → Fin (L + 1) → Fin S → ℝ)
    (hDelta :
      ∀ m : Fin M, ∀ l : Fin (L + 1), ∀ s : Fin S, delta m l s ∈ Set.Icc (0 : ℝ) 1)
    (hHE :
      let F : Fin M → Matrix (Fin S) (Fin N) ℂ := fun m ↦
        simCascadeMatrixAll (H₁ m) (H m) (fun l s ↦ normalizePhaseShift (delta m l s))
      let ZbarE : Fin M → Matrix (Fin S) (Fin K_E) ℂ := fun m ↦
        Matrix.of fun s ke ↦ zBarE m ke s
      let alphaPMRT : Fin M → Fin K_E → ℝ := fun m ke ↦
        alphaPMRTApprox kappa (barBetaE m) (ZbarE m) (F m) ke
      let gammaE : Fin M → Fin K_E → ℝ := fun m ke ↦
        mmseGamma tau rhoU sigmaSq (barBetaE m ke) (∑ ke' ∈ PsetE ke, barBetaE m ke') (F m)
      let gBarE : Fin M → Fin K_E → Fin N → ℂ := fun m ke ↦
        losChannelMean (barBetaE m ke) kappa (F m) (zBarE m ke)
      let SigmaE : Fin M → Fin K_E → Matrix (Fin N) (Fin N) ℂ := fun m ke ↦
        mmseEstCovMatrix tau rhoU sigmaSq (barBetaE m ke)
          (∑ ke' ∈ PsetE ke, barBetaE m ke') (F m)
      let dBar : Fin M → Fin K_E → ℝ := fun m ke ↦
        heSelfCoeff (alphaPMRT m ke) kappa (barBetaE m ke) (F m) (zBarE m ke) (gammaE m ke)
          (fourthMomentSelf (gBarE m ke) (SigmaE m ke))
      let eBar : Fin M → Fin K_E → Fin K_E → ℝ := fun m ke ke' ↦
        hePilotCrossCoeff (alphaPMRT m ke') kappa (barBetaE m ke) (barBetaE m ke') (F m)
          (zBarE m ke') (gammaE m ke) (gammaE m ke')
          (fourthMomentPilotCross (barBetaE m ke) (barBetaE m ke')
            (gBarE m ke) (gBarE m ke') (SigmaE m ke))
      let fBar : Fin M → Fin K_E → Fin K_E → ℝ := fun m ke ke' ↦
        heOrthCrossCoeff (alphaPMRT m ke') kappa (barBetaE m ke) (barBetaE m ke') (F m)
          (zBarE m ke) (zBarE m ke') (gammaE m ke')
      let hBar : Fin M → Fin K_E → ℝ := fun m ke ↦
        heIrCrossCoeff kappa (barBetaE m ke) (F m) (zBarE m ke)
      ∀ ke : Fin K_E,
        gammaMin ke ≤
          nlehHarvestedEnergy phi xi chi
            (averageRfEnergy tau tauC sigmaSq rhoD N PsetE dBar eBar fBar hBar
              (fun m ↦ discretizeMode (aRaw m))
              (fun m ↦ softmaxPowerNorm (varrhoI m))
              (fun m ↦ softmaxPowerNorm (varrhoE m)) ke))
    (hSE :
      let F : Fin M → Matrix (Fin S) (Fin N) ℂ := fun m ↦
        simCascadeMatrixAll (H₁ m) (H m) (fun l s ↦ normalizePhaseShift (delta m l s))
      let ZbarI : Fin M → Matrix (Fin S) (Fin K_I) ℂ := fun m ↦
        Matrix.of fun s ki ↦ zBarI m ki s
      let alphaZF : Fin M → Fin K_I → ℝ := fun m ki ↦
        alphaZFApprox kappa (barBetaI m) (ZbarI m) (F m) ki
      let barE : Fin M → Fin K_I → ℝ := fun m ki ↦
        closedFormErrorVar tau rhoU sigmaSq (barBetaI m ki)
          (∑ ki' ∈ PsetI ki, barBetaI m ki') (F m)
      ∀ ki : Fin K_I,
        seMin ki ≤
          spectralEfficiency tau tauC
            (closedFormSINR rhoD PsetI alphaZF barE
              (fun m ↦ discretizeMode (aRaw m))
              (fun m ↦ softmaxPowerNorm (varrhoI m))
              (fun m ↦ softmaxPowerNorm (varrhoE m)) ki)) :
    IsSwiptOriginFeasibleSim H₁ H tau tauC sigmaSq rhoD rhoU phi xi chi kappa PsetI PsetE
      barBetaI barBetaE zBarI zBarE gammaMin seMin
      (fun m ↦ discretizeMode (aRaw m))
      (fun m ↦ softmaxPowerNorm (varrhoI m))
      (fun m ↦ softmaxPowerNorm (varrhoE m))
      (fun m l s ↦ normalizePhaseShift (delta m l s)) := by
  rw [isSwiptOriginFeasibleSim_iff]
  exact isSwiptOriginFeasible_of_normalizedAction_qos
    (L := L + 1) tau tauC sigmaSq rhoD phi xi chi N PsetI PsetE _ _ _ _ _ _
    gammaMin seMin aRaw varrhoI varrhoE delta hDelta hHE hSE

/-! ### 3. Frobenius Beamforming Metric and Normalized Joint Reward -/

/-- Squared Frobenius norm $\sum_{s, n} \|F_{s,n}\|^2$ of a SIM cascade matrix equals
`simTraceGain F`. -/
theorem frobenius_norm_sq_eq_simTraceGain {S N : ℕ} (F : Matrix (Fin S) (Fin N) ℂ) :
    (∑ s : Fin S, ∑ n : Fin N, ‖F s n‖ ^ 2) = simTraceGain F := by
  have hEntry (z : ℂ) : ‖z‖ ^ 2 = (z * star z).re := by
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [simTraceGain_apply]; simp_rw [hEntry, ← Complex.re_sum]; rfl

/-- Matrix Frobenius norm $\|F\|_{\mathrm{F}}$ equals $\sqrt{\mathrm{simTraceGain}(F)}$. -/
theorem frobenius_norm_eq_sqrt_simTraceGain {S N : ℕ} (F : Matrix (Fin S) (Fin N) ℂ) :
    @norm (Matrix (Fin S) (Fin N) ℂ) Matrix.frobeniusSeminormedAddCommGroup.toNorm F =
      Real.sqrt (simTraceGain F) := by
  let _ : SeminormedAddCommGroup (Matrix (Fin S) (Fin N) ℂ) :=
    Matrix.frobeniusSeminormedAddCommGroup
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, ← frobenius_norm_sq_eq_simTraceGain]; simp

/-- Aggregate SIM beamforming metric $\mathsf{Q} = \sum_m \|\mathbf{F}_m\|_{\mathrm{F}}$ across
all $M$ access points. -/
noncomputable def simBeamformingMetric {M S N : ℕ}
    (F : Fin M → Matrix (Fin S) (Fin N) ℂ) : ℝ := ∑ m : Fin M, Real.sqrt (simTraceGain (F m))
theorem simBeamformingMetric_def {M S N : ℕ} :
    simBeamformingMetric (M := M) (S := S) (N := N) =
      fun F ↦ ∑ m : Fin M, Real.sqrt (simTraceGain (F m)) := by rfl
@[simp] theorem simBeamformingMetric_apply {M S N : ℕ} (F : Fin M → Matrix (Fin S) (Fin N) ℂ) :
    simBeamformingMetric F = ∑ m : Fin M, Real.sqrt (simTraceGain (F m)) := by rfl

/-- Step-to-step sum harvested-energy increment $\Delta_{\mathrm{HE}}[t]$. -/
def heImprovement (curSumHE prevSumHE : ℝ) : ℝ := curSumHE - prevSumHE
theorem heImprovement_def :
    heImprovement = fun curSumHE prevSumHE ↦ curSumHE - prevSumHE := by rfl
@[simp] theorem heImprovement_apply (curSumHE prevSumHE : ℝ) :
    heImprovement curSumHE prevSumHE = curSumHE - prevSumHE := by rfl

/-- Dynamic min-max feature scaling $(x - x_{\min}) / (x_{\max} - x_{\min})$. -/
noncomputable def minMaxScale (x xMin xMax : ℝ) : ℝ := (x - xMin) / (xMax - xMin)
theorem minMaxScale_def : minMaxScale = fun x xMin xMax ↦ (x - xMin) / (xMax - xMin) := by rfl
@[simp] theorem minMaxScale_apply (x xMin xMax : ℝ) :
    minMaxScale x xMin xMax = (x - xMin) / (xMax - xMin) := by rfl

/-- Normalized joint MADRL reward $\lambda_r \tilde{\Delta}_{\mathrm{HE}} + (1 - \lambda_r)
\tilde{\mathsf{Q}} - \lambda_{\mathrm{SE}}$. -/
def normalizedJointReward (lamR lamSE tildeDeltaHE tildeQ : ℝ) : ℝ :=
  lamR * tildeDeltaHE + (1 - lamR) * tildeQ - lamSE
theorem normalizedJointReward_def (lamR lamSE : ℝ) :
    normalizedJointReward lamR lamSE =
      fun tildeDeltaHE tildeQ ↦ lamR * tildeDeltaHE + (1 - lamR) * tildeQ - lamSE := by rfl
@[simp] theorem normalizedJointReward_apply (lamR lamSE tildeDeltaHE tildeQ : ℝ) :
    normalizedJointReward lamR lamSE tildeDeltaHE tildeQ =
      lamR * tildeDeltaHE + (1 - lamR) * tildeQ - lamSE := by rfl

/-- Min-max scaling maps `[xMin, xMax]` into `[0, 1]` whenever `xMin < xMax`. -/
theorem minMaxScale_mem_Icc {x xMin xMax : ℝ} (hSpan : xMin < xMax)
    (hx : x ∈ Set.Icc xMin xMax) :
    minMaxScale x xMin xMax ∈ Set.Icc (0 : ℝ) 1 := by
  rw [minMaxScale_apply]
  have hSub : 0 < xMax - xMin := sub_pos.mpr hSpan
  exact ⟨div_nonneg (sub_nonneg.mpr hx.1) hSub.le,
    (div_le_one hSub).mpr (sub_le_sub_right hx.2 xMin)⟩

/-- Whenever $\lambda_r \in [0, 1]$ and both scaled reward features lie in $[0, 1]$, the joint
reward is bounded inside $[-\lambda_{\mathrm{SE}}, 1 - \lambda_{\mathrm{SE}}]$. -/
theorem normalizedJointReward_mem_Icc {lamR lamSE tildeDeltaHE tildeQ : ℝ}
    (hLam : lamR ∈ Set.Icc (0 : ℝ) 1) (hHE : tildeDeltaHE ∈ Set.Icc (0 : ℝ) 1)
    (hQ : tildeQ ∈ Set.Icc (0 : ℝ) 1) :
    normalizedJointReward lamR lamSE tildeDeltaHE tildeQ ∈ Set.Icc (-lamSE) (1 - lamSE) := by
  rw [normalizedJointReward_apply]
  exact ⟨by nlinarith [hLam.1, hLam.2, hHE.1, hQ.1], by nlinarith [hLam.1, hLam.2, hHE.2, hQ.2]⟩

/-- Running minimum update `min prevMin curVal`. -/
def runningMinUpdate (prevMin curVal : ℝ) : ℝ := min prevMin curVal
theorem runningMinUpdate_def :
    runningMinUpdate = fun prevMin curVal ↦ min prevMin curVal := by rfl
@[simp] theorem runningMinUpdate_apply (prevMin curVal : ℝ) :
    runningMinUpdate prevMin curVal = min prevMin curVal := by rfl

/-- Literal displayed running-maximum update using `min` in place of `max`. -/
def runningMaxUpdatePaper (prevMax curVal : ℝ) : ℝ := min prevMax curVal
theorem runningMaxUpdatePaper_def :
    runningMaxUpdatePaper = fun prevMax curVal ↦ min prevMax curVal := by rfl
@[simp] theorem runningMaxUpdatePaper_apply (prevMax curVal : ℝ) :
    runningMaxUpdatePaper prevMax curVal = min prevMax curVal := by rfl

/-- Repaired running maximum update `max prevMax curVal`. -/
def runningMaxUpdate (prevMax curVal : ℝ) : ℝ := max prevMax curVal
theorem runningMaxUpdate_def :
    runningMaxUpdate = fun prevMax curVal ↦ max prevMax curVal := by rfl
@[simp] theorem runningMaxUpdate_apply (prevMax curVal : ℝ) :
    runningMaxUpdate prevMax curVal = max prevMax curVal := by rfl

/-- Counterexample showing that updating the upper threshold via `runningMaxUpdatePaper` (`min`
instead of `max`) pushes `minMaxScale` strictly above `1`. -/
theorem counterexample_runningMax_min_typo :
    ∃ prevMin prevMax curVal : ℝ,
      prevMin < prevMax ∧
      runningMinUpdate prevMin curVal < runningMaxUpdatePaper prevMax curVal ∧
      1 < minMaxScale curVal (runningMinUpdate prevMin curVal)
        (runningMaxUpdatePaper prevMax curVal) := by
  refine ⟨0, 1, 2, by norm_num, ?_, ?_⟩ <;> simp

/-- Recursive running minimum sequence starting from `x₀` along stream `x`. -/
def runningMinSeq (x₀ : ℝ) (x : ℕ → ℝ) : ℕ → ℝ
  | 0 => x₀
  | t + 1 => runningMinUpdate (runningMinSeq x₀ x t) (x t)
theorem runningMinSeq_def (x₀ : ℝ) (x : ℕ → ℝ) (t : ℕ) :
    runningMinSeq x₀ x t =
      match t with | 0 => x₀ | t + 1 => runningMinUpdate (runningMinSeq x₀ x t) (x t) := by
  cases t <;> rfl
@[simp] theorem runningMinSeq_zero (x₀ : ℝ) (x : ℕ → ℝ) : runningMinSeq x₀ x 0 = x₀ := by rfl
@[simp] theorem runningMinSeq_succ (x₀ : ℝ) (x : ℕ → ℝ) (t : ℕ) :
    runningMinSeq x₀ x (t + 1) = runningMinUpdate (runningMinSeq x₀ x t) (x t) := by rfl

/-- Recursive running maximum sequence starting from `x₀` along stream `x`. -/
def runningMaxSeq (x₀ : ℝ) (x : ℕ → ℝ) : ℕ → ℝ
  | 0 => x₀
  | t + 1 => runningMaxUpdate (runningMaxSeq x₀ x t) (x t)
theorem runningMaxSeq_def (x₀ : ℝ) (x : ℕ → ℝ) (t : ℕ) :
    runningMaxSeq x₀ x t =
      match t with | 0 => x₀ | t + 1 => runningMaxUpdate (runningMaxSeq x₀ x t) (x t) := by
  cases t <;> rfl
@[simp] theorem runningMaxSeq_zero (x₀ : ℝ) (x : ℕ → ℝ) : runningMaxSeq x₀ x 0 = x₀ := by rfl
@[simp] theorem runningMaxSeq_succ (x₀ : ℝ) (x : ℕ → ℝ) (t : ℕ) :
    runningMaxSeq x₀ x (t + 1) = runningMaxUpdate (runningMaxSeq x₀ x t) (x t) := by rfl

/-- Repaired running min/max tracking brackets `x t` at every step `t + 1` and ensures
`minMaxScale` stays inside `[0, 1]` whenever the tracked span is positive. -/
theorem minMaxScale_runningSeq_mem_Icc (min₀ max₀ : ℝ) (x : ℕ → ℝ) (t : ℕ)
    (hSpan : runningMinSeq min₀ x (t + 1) < runningMaxSeq max₀ x (t + 1)) :
    x t ∈ Set.Icc (runningMinSeq min₀ x (t + 1)) (runningMaxSeq max₀ x (t + 1)) ∧
      minMaxScale (x t) (runningMinSeq min₀ x (t + 1))
        (runningMaxSeq max₀ x (t + 1)) ∈ Set.Icc (0 : ℝ) 1 := by
  have hx : x t ∈ Set.Icc (runningMinSeq min₀ x (t + 1)) (runningMaxSeq max₀ x (t + 1)) := by simp
  exact ⟨hx, minMaxScale_mem_Icc hSpan hx⟩

/-! ### 4. Heuristic Phase-Shift Design (HPS) and SIM Cascade Trace Properties -/

/-- Definite characterization `simTraceGain F = 0 ↔ F = 0`. -/
theorem simTraceGain_eq_zero_iff {S N : ℕ} (F : Matrix (Fin S) (Fin N) ℂ) :
    simTraceGain F = 0 ↔ F = 0 := by
  rw [← frobenius_norm_sq_eq_simTraceGain]
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp⟩
  have hRow : ∀ s ∈ Finset.univ, ∑ n : Fin N, ‖F s n‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp h
  ext s n
  have hEntry : ‖F s n‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
      (hRow s (Finset.mem_univ s)) n (Finset.mem_univ n)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hEntry)

/-- Left-multiplication by a diagonal metasurface phase matrix preserves `simTraceGain`. -/
theorem simTraceGain_simPhaseMatrix_mul {S N : ℕ} (θ : Fin S → ℝ) (A : Matrix (Fin S) (Fin N) ℂ) :
    simTraceGain (simPhaseMatrix θ * A) = simTraceGain A := by
  rw [simTraceGain_apply, simTraceGain_apply]
  have htr : (simPhaseMatrix θ * A * (simPhaseMatrix θ * A)ᴴ).trace = (A * Aᴴ).trace := by
    rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc,
      Matrix.trace_mul_comm _ (simPhaseMatrix θ)ᴴ, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, simPhaseMatrix_conjTranspose_mul_self, Matrix.one_mul]
  rw [htr]

/-- For a single-layer SIM (`L = 0` upper inter-layer stages, i.e., `L + 1 = 1` total layer),
`simTraceGain` is independent of `θ₁` because the phase matrix cancels in
$\mathrm{tr}(F F^\dagger)$. -/
theorem simTraceGain_one_layer_indep_of_phase {S N : ℕ} (θ₁ : Fin S → ℝ)
    (H₁ : Matrix (Fin S) (Fin N) ℂ) (θ : Fin 0 → Fin S → ℝ)
    (H : Fin 0 → Matrix (Fin S) (Fin S) ℂ) :
    simTraceGain (simCascadeMatrix θ₁ H₁ θ H) = simTraceGain H₁ := by
  rw [simCascadeMatrix_def, simLayerProduct_zero, Matrix.one_mul, simTraceGain_simPhaseMatrix_mul]

/-- Concrete 2-layer (`L = 1` upper inter-layer stage, i.e., `L + 1 = 2` total layers, `S = 2`,
`N = 2`) passive SIM example where tuning the first-layer phase vector `θ₁` within `[0, 2π]`
strictly increases `simTraceGain` from `0` to `16 / 81`, establishing non-trivial multi-layer
wave-domain trace-focusing degrees of freedom. -/
theorem exists_two_layer_phase_strictly_increases_simTraceGain :
    ∃ (H₁ : Matrix (Fin 2) (Fin 2) ℂ) (H : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ)
      (θ : Fin 1 → Fin 2 → ℝ) (θ₁Bad θ₁Good : Fin 2 → ℝ),
      (∀ s, θ₁Bad s ∈ Set.Icc 0 (2 * Real.pi)) ∧
      (∀ s, θ₁Good s ∈ Set.Icc 0 (2 * Real.pi)) ∧
      simTraceGain H₁ < 1 ∧
      simTraceGain (H 0) < 1 ∧
      simTraceGain (simCascadeMatrix θ₁Bad H₁ θ H) <
        simTraceGain (simCascadeMatrix θ₁Good H₁ θ H) := by
  let thirdMat : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun _ _ ↦ (1 / 3 : ℂ)
  let θUpper : Fin 1 → Fin 2 → ℝ := 0
  let HUpper : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ thirdMat
  let θ₁Bad : Fin 2 → ℝ := fun s ↦ if s = 0 then 0 else Real.pi
  refine ⟨thirdMat, HUpper, θUpper, θ₁Bad, 0, ?_, fun _ ↦ ⟨le_rfl, by positivity⟩, ?_, ?_, ?_⟩
  · intro s; fin_cases s <;> simp [θ₁Bad, Real.pi_nonneg]; linarith [Real.pi_pos]
  · rw [← frobenius_norm_sq_eq_simTraceGain]; simp [thirdMat]; norm_num
  · rw [← frobenius_norm_sq_eq_simTraceGain]; simp [HUpper, thirdMat]; norm_num
  · have hExpPi : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
      rw [mul_comm, Complex.exp_mul_I]; simp
    have hBadZero : simCascadeMatrix θ₁Bad thirdMat θUpper HUpper = 0 := by
      ext s n
      rw [simCascadeMatrix_apply, simLayerProduct_succ, simLayerProduct_zero, Matrix.mul_one]
      simp [thirdMat, θUpper, HUpper, θ₁Bad, simPhaseMatrix_def, Matrix.mul_apply,
        Fin.sum_univ_two, hExpPi]
    rw [hBadZero, (simTraceGain_eq_zero_iff 0).mpr rfl, simCascadeMatrix_def,
      simLayerProduct_succ, simLayerProduct_zero, Matrix.mul_one, Matrix.mul_assoc,
      simTraceGain_simPhaseMatrix_mul, ← frobenius_norm_sq_eq_simTraceGain]
    simp [thirdMat, HUpper, simPhaseMatrix_def, Matrix.mul_apply]

/-- Deterministic sequential argmax index selector over `C + 1` candidate objective values. -/
noncomputable def bestCandidateIdx : (C : ℕ) → (Fin (C + 1) → ℝ) → Fin (C + 1)
  | 0, _ => 0
  | C + 1, obj =>
    let prev := (bestCandidateIdx C (obj ∘ Fin.castSucc)).castSucc
    if obj prev < obj (Fin.last (C + 1)) then Fin.last (C + 1) else prev
theorem bestCandidateIdx_def (C : ℕ) (obj : Fin (C + 1) → ℝ) :
    bestCandidateIdx C obj =
      match C, obj with
      | 0, _ => 0
      | C + 1, obj =>
        let prev := (bestCandidateIdx C (obj ∘ Fin.castSucc)).castSucc
        if obj prev < obj (Fin.last (C + 1)) then Fin.last (C + 1) else prev := by
  cases C <;> rfl
@[simp] theorem bestCandidateIdx_zero (obj : Fin 1 → ℝ) : bestCandidateIdx 0 obj = 0 := by rfl
@[simp] theorem bestCandidateIdx_succ (C : ℕ) (obj : Fin (C + 2) → ℝ) :
    bestCandidateIdx (C + 1) obj =
      let prev := (bestCandidateIdx C (obj ∘ Fin.castSucc)).castSucc
      if obj prev < obj (Fin.last (C + 1)) then Fin.last (C + 1) else prev := by rfl

/-- `bestCandidateIdx` maximizes `obj` over all `Fin (C + 1)` candidates. -/
theorem le_obj_bestCandidateIdx {C : ℕ} (obj : Fin (C + 1) → ℝ) (it : Fin (C + 1)) :
    obj it ≤ obj (bestCandidateIdx C obj) := by
  induction C with
  | zero => rw [Fin.eq_zero it, bestCandidateIdx_zero]
  | succ C ih =>
    rw [bestCandidateIdx_succ]; dsimp only
    set prev := (bestCandidateIdx C (obj ∘ Fin.castSucc)).castSucc
    refine Fin.lastCases ?_ (fun j ↦ ?_) it
    · by_cases h : obj prev < obj (Fin.last (C + 1)) <;> simp [h, le_of_not_gt]
    · have hj : obj j.castSucc ≤ obj prev := ih (obj ∘ Fin.castSucc) j
      by_cases h : obj prev < obj (Fin.last (C + 1))
      · simp [h, hj.trans h.le]
      · simp [h, hj]

/-- Per-AP heuristic SIM trace objective $\mathrm{tr}(\mathbf{F}_m \mathbf{F}_m^\dagger)$ for an
$(L + 1)$-layer phase configuration `Θm : Fin (L + 1) → Fin S → ℝ`, evaluated directly on
`simCascadeMatrixAll H₁ H Θm`. -/
noncomputable def apSimObjective {S N L : ℕ} (H₁ : Matrix (Fin S) (Fin N) ℂ)
    (H : Fin L → Matrix (Fin S) (Fin S) ℂ) (Θm : Fin (L + 1) → Fin S → ℝ) : ℝ :=
  simTraceGain (simCascadeMatrixAll H₁ H Θm)
theorem apSimObjective_def {S N L : ℕ} (H₁ : Matrix (Fin S) (Fin N) ℂ)
    (H : Fin L → Matrix (Fin S) (Fin S) ℂ) :
    apSimObjective H₁ H = fun Θm ↦ simTraceGain (simCascadeMatrixAll H₁ H Θm) := by rfl
@[simp] theorem apSimObjective_apply {S N L : ℕ} (H₁ : Matrix (Fin S) (Fin N) ℂ)
    (H : Fin L → Matrix (Fin S) (Fin S) ℂ) (Θm : Fin (L + 1) → Fin S → ℝ) :
    apSimObjective H₁ H Θm = simTraceGain (simCascadeMatrixAll H₁ H Θm) := by rfl

/-- `apSimObjective` agrees with the split `simCascadeMatrix` evaluation on input-layer phases
`Θm 0` and upper-layer phases `Θm ∘ Fin.succ`. -/
theorem apSimObjective_eq_simTraceGain_simCascadeMatrix {S N L : ℕ}
    (H₁ : Matrix (Fin S) (Fin N) ℂ) (H : Fin L → Matrix (Fin S) (Fin S) ℂ)
    (Θm : Fin (L + 1) → Fin S → ℝ) :
    apSimObjective H₁ H Θm = simTraceGain (simCascadeMatrix (Θm 0) H₁ (Θm ∘ Fin.succ) H) := by
  rw [apSimObjective_apply, simCascadeMatrixAll_def]; rfl

/-- Single-layer HPS greedy update replacing layer `l` of `Θm` by the `apSimObjective`-maximizing
candidate among `cand : Fin (C + 1) → Fin S → ℝ`. -/
noncomputable def hpsLayerUpdate {S N L C : ℕ} (H₁ : Matrix (Fin S) (Fin N) ℂ)
    (H : Fin L → Matrix (Fin S) (Fin S) ℂ) (Θm : Fin (L + 1) → Fin S → ℝ)
    (l : Fin (L + 1)) (cand : Fin (C + 1) → Fin S → ℝ) : Fin (L + 1) → Fin S → ℝ :=
  Function.update Θm l
    (cand (bestCandidateIdx C fun it ↦ apSimObjective H₁ H (Function.update Θm l (cand it))))
theorem hpsLayerUpdate_def {S N L C : ℕ} (H₁ : Matrix (Fin S) (Fin N) ℂ)
    (H : Fin L → Matrix (Fin S) (Fin S) ℂ) (Θm : Fin (L + 1) → Fin S → ℝ)
    (l : Fin (L + 1)) (cand : Fin (C + 1) → Fin S → ℝ) :
    hpsLayerUpdate H₁ H Θm l cand =
      Function.update Θm l
        (cand (bestCandidateIdx C fun it ↦
          apSimObjective H₁ H (Function.update Θm l (cand it)))) := by rfl
@[simp] theorem hpsLayerUpdate_apply {S N L C : ℕ} (H₁ : Matrix (Fin S) (Fin N) ℂ)
    (H : Fin L → Matrix (Fin S) (Fin S) ℂ) (Θm : Fin (L + 1) → Fin S → ℝ)
    (l : Fin (L + 1)) (cand : Fin (C + 1) → Fin S → ℝ) (l' : Fin (L + 1)) :
    hpsLayerUpdate H₁ H Θm l cand l' =
      Function.update Θm l
        (cand (bestCandidateIdx C fun it ↦
          apSimObjective H₁ H (Function.update Θm l (cand it)))) l' := by rfl

/-- `hpsLayerUpdate` achieves an `apSimObjective` value at least as large as every candidate
`it : Fin (C + 1)` at layer `l`. -/
theorem hpsLayerUpdate_ge_all_candidates {S N L C : ℕ} (H₁ : Matrix (Fin S) (Fin N) ℂ)
    (H : Fin L → Matrix (Fin S) (Fin S) ℂ) (Θm : Fin (L + 1) → Fin S → ℝ)
    (l : Fin (L + 1)) (cand : Fin (C + 1) → Fin S → ℝ) (it : Fin (C + 1)) :
    apSimObjective H₁ H (Function.update Θm l (cand it)) ≤
      apSimObjective H₁ H (hpsLayerUpdate H₁ H Θm l cand) := by
  rw [hpsLayerUpdate_def]
  exact le_obj_bestCandidateIdx
    (fun it' ↦ apSimObjective H₁ H (Function.update Θm l (cand it'))) it

/-- Sequential layer-by-layer HPS update across the first `k ≤ L + 1` metasurface layers. -/
noncomputable def hpsPrefixSweep {S N L C : ℕ} (H₁ : Matrix (Fin S) (Fin N) ℂ)
    (H : Fin L → Matrix (Fin S) (Fin S) ℂ) (cand : Fin (L + 1) → Fin (C + 1) → Fin S → ℝ) :
    (k : ℕ) → k ≤ L + 1 → (Fin (L + 1) → Fin S → ℝ) → (Fin (L + 1) → Fin S → ℝ)
  | 0, _, Θm => Θm
  | k + 1, hk, Θm =>
    let cur := hpsPrefixSweep H₁ H cand k (Nat.le_of_succ_le hk) Θm
    hpsLayerUpdate H₁ H cur ⟨k, hk⟩ (cand ⟨k, hk⟩)
theorem hpsPrefixSweep_def {S N L C : ℕ} (H₁ : Matrix (Fin S) (Fin N) ℂ)
    (H : Fin L → Matrix (Fin S) (Fin S) ℂ) (cand : Fin (L + 1) → Fin (C + 1) → Fin S → ℝ)
    (k : ℕ) (hk : k ≤ L + 1) (Θm : Fin (L + 1) → Fin S → ℝ) :
    hpsPrefixSweep H₁ H cand k hk Θm =
      match k, hk with
      | 0, _ => Θm
      | k + 1, hk =>
        let cur := hpsPrefixSweep H₁ H cand k (Nat.le_of_succ_le hk) Θm
        hpsLayerUpdate H₁ H cur ⟨k, hk⟩ (cand ⟨k, hk⟩) := by cases k <;> rfl
@[simp] theorem hpsPrefixSweep_zero {S N L C : ℕ} (H₁ : Matrix (Fin S) (Fin N) ℂ)
    (H : Fin L → Matrix (Fin S) (Fin S) ℂ) (cand : Fin (L + 1) → Fin (C + 1) → Fin S → ℝ)
    (hk : 0 ≤ L + 1) (Θm : Fin (L + 1) → Fin S → ℝ) :
    hpsPrefixSweep H₁ H cand 0 hk Θm = Θm := by rfl
@[simp] theorem hpsPrefixSweep_succ {S N L C : ℕ} (H₁ : Matrix (Fin S) (Fin N) ℂ)
    (H : Fin L → Matrix (Fin S) (Fin S) ℂ) (cand : Fin (L + 1) → Fin (C + 1) → Fin S → ℝ)
    (k : ℕ) (hk : k + 1 ≤ L + 1) (Θm : Fin (L + 1) → Fin S → ℝ) :
    hpsPrefixSweep H₁ H cand (k + 1) hk Θm =
      hpsLayerUpdate H₁ H (hpsPrefixSweep H₁ H cand k (Nat.le_of_succ_le hk) Θm)
        ⟨k, hk⟩ (cand ⟨k, hk⟩) := by rfl

private lemma hpsPrefixSweep_unchanged_above {S N L C : ℕ} (H₁ : Matrix (Fin S) (Fin N) ℂ)
    (H : Fin L → Matrix (Fin S) (Fin S) ℂ) (cand : Fin (L + 1) → Fin (C + 1) → Fin S → ℝ)
    (k : ℕ) (hk : k ≤ L + 1) (Θm : Fin (L + 1) → Fin S → ℝ)
    (l : Fin (L + 1)) (hl : k ≤ l.1) :
    hpsPrefixSweep H₁ H cand k hk Θm l = Θm l := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [hpsPrefixSweep_succ, hpsLayerUpdate_apply]
    have hne : l ≠ ⟨k, hk⟩ := fun hEq ↦ by have : l.1 = k := congrArg Fin.val hEq; omega
    rw [Function.update_of_ne hne]
    exact ih (Nat.le_of_succ_le hk) (Nat.le_of_succ_le hl)

private lemma hpsPrefixSweep_monotone {S N L C : ℕ} (H₁ : Matrix (Fin S) (Fin N) ℂ)
    (H : Fin L → Matrix (Fin S) (Fin S) ℂ) (cand : Fin (L + 1) → Fin (C + 1) → Fin S → ℝ)
    (k : ℕ) (hk : k ≤ L + 1) (Θm : Fin (L + 1) → Fin S → ℝ)
    (hMem : ∀ l : Fin (L + 1), ∃ it : Fin (C + 1), cand l it = Θm l) :
    apSimObjective H₁ H Θm ≤ apSimObjective H₁ H (hpsPrefixSweep H₁ H cand k hk Θm) := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [hpsPrefixSweep_succ]
    set cur := hpsPrefixSweep H₁ H cand k (Nat.le_of_succ_le hk) Θm
    rcases hMem ⟨k, hk⟩ with ⟨it₀, hit₀⟩
    have hCurAtK : cur ⟨k, hk⟩ = Θm ⟨k, hk⟩ :=
      hpsPrefixSweep_unchanged_above H₁ H cand k (Nat.le_of_succ_le hk) Θm ⟨k, hk⟩ le_rfl
    have hSelf : Function.update cur ⟨k, hk⟩ (cand ⟨k, hk⟩ it₀) = cur := by
      rw [hit₀, ← hCurAtK, Function.update_eq_self]
    have hStep := hpsLayerUpdate_ge_all_candidates H₁ H cur ⟨k, hk⟩ (cand ⟨k, hk⟩) it₀
    rw [hSelf] at hStep
    exact (ih (Nat.le_of_succ_le hk)).trans hStep

/-- Full layer-by-layer HPS sweep across all `L + 1` SIM layers of a single access point. -/
noncomputable def hpsApSearch {S N L C : ℕ} (H₁ : Matrix (Fin S) (Fin N) ℂ)
    (H : Fin L → Matrix (Fin S) (Fin S) ℂ) (Θm : Fin (L + 1) → Fin S → ℝ)
    (cand : Fin (L + 1) → Fin (C + 1) → Fin S → ℝ) : Fin (L + 1) → Fin S → ℝ :=
  hpsPrefixSweep H₁ H cand (L + 1) le_rfl Θm
theorem hpsApSearch_def {S N L C : ℕ} (H₁ : Matrix (Fin S) (Fin N) ℂ)
    (H : Fin L → Matrix (Fin S) (Fin S) ℂ) (Θm : Fin (L + 1) → Fin S → ℝ)
    (cand : Fin (L + 1) → Fin (C + 1) → Fin S → ℝ) :
    hpsApSearch H₁ H Θm cand = hpsPrefixSweep H₁ H cand (L + 1) le_rfl Θm := by rfl
@[simp] theorem hpsApSearch_apply {S N L C : ℕ} (H₁ : Matrix (Fin S) (Fin N) ℂ)
    (H : Fin L → Matrix (Fin S) (Fin S) ℂ) (Θm : Fin (L + 1) → Fin S → ℝ)
    (cand : Fin (L + 1) → Fin (C + 1) → Fin S → ℝ) (l : Fin (L + 1)) :
    hpsApSearch H₁ H Θm cand l = hpsPrefixSweep H₁ H cand (L + 1) le_rfl Θm l := by rfl

/-- Multi-AP layer-by-layer heuristic phase-shift search across all $M$ access points. -/
noncomputable def hpsSearch {M S N L C : ℕ} (H₁ : Fin M → Matrix (Fin S) (Fin N) ℂ)
    (H : Fin M → Fin L → Matrix (Fin S) (Fin S) ℂ)
    (Θ₀ : Fin M → Fin (L + 1) → Fin S → ℝ)
    (cand : Fin M → Fin (L + 1) → Fin (C + 1) → Fin S → ℝ) :
    Fin M → Fin (L + 1) → Fin S → ℝ := fun m ↦ hpsApSearch (H₁ m) (H m) (Θ₀ m) (cand m)
theorem hpsSearch_def {M S N L C : ℕ} (H₁ : Fin M → Matrix (Fin S) (Fin N) ℂ)
    (H : Fin M → Fin L → Matrix (Fin S) (Fin S) ℂ)
    (Θ₀ : Fin M → Fin (L + 1) → Fin S → ℝ)
    (cand : Fin M → Fin (L + 1) → Fin (C + 1) → Fin S → ℝ) :
    hpsSearch H₁ H Θ₀ cand = fun m ↦ hpsApSearch (H₁ m) (H m) (Θ₀ m) (cand m) := by rfl
@[simp] theorem hpsSearch_apply {M S N L C : ℕ} (H₁ : Fin M → Matrix (Fin S) (Fin N) ℂ)
    (H : Fin M → Fin L → Matrix (Fin S) (Fin S) ℂ)
    (Θ₀ : Fin M → Fin (L + 1) → Fin S → ℝ)
    (cand : Fin M → Fin (L + 1) → Fin (C + 1) → Fin S → ℝ) (m : Fin M) :
    hpsSearch H₁ H Θ₀ cand m = hpsApSearch (H₁ m) (H m) (Θ₀ m) (cand m) := by rfl

/-- When each layer's initial phase vector is explicitly retained in its candidate pool (`hMem`),
`hpsSearch` monotonically non-decreases `apSimObjective` at every access point and across the
network sum; literal Algorithm 1 draws fresh random candidates per layer without necessarily
retaining the current phase vector. -/
theorem hpsSearch_monotone_of_current_in_candidates {M S N L C : ℕ}
    (H₁ : Fin M → Matrix (Fin S) (Fin N) ℂ)
    (H : Fin M → Fin L → Matrix (Fin S) (Fin S) ℂ)
    (Θ₀ : Fin M → Fin (L + 1) → Fin S → ℝ)
    (cand : Fin M → Fin (L + 1) → Fin (C + 1) → Fin S → ℝ)
    (hMem : ∀ m : Fin M, ∀ l : Fin (L + 1), ∃ it : Fin (C + 1), cand m l it = Θ₀ m l) :
    (∀ m : Fin M,
        apSimObjective (H₁ m) (H m) (Θ₀ m) ≤
          apSimObjective (H₁ m) (H m) (hpsSearch H₁ H Θ₀ cand m)) ∧
      (∑ m : Fin M, apSimObjective (H₁ m) (H m) (Θ₀ m) ≤
        ∑ m : Fin M, apSimObjective (H₁ m) (H m) (hpsSearch H₁ H Θ₀ cand m)) := by
  have hEach : ∀ m : Fin M,
      apSimObjective (H₁ m) (H m) (Θ₀ m) ≤
        apSimObjective (H₁ m) (H m) (hpsSearch H₁ H Θ₀ cand m) := fun m ↦ by
    rw [hpsSearch_apply, hpsApSearch_def]
    exact hpsPrefixSweep_monotone (H₁ m) (H m) (cand m) (L + 1) le_rfl (Θ₀ m) (hMem m)
  exact ⟨hEach, Finset.sum_le_sum fun m _ ↦ hEach m⟩

/-- Per-sweep arithmetic complexity scale $M C S L_{\mathrm{tot}}^2$ of the layer-by-layer
heuristic phase-shift search (`hpsSearch`) across $M$ access points, $C$ candidate evaluations per
layer, $S$ metasurface elements per layer, and `numLayers` total SIM layers (for an
`(L + 1)`-layer cascade `simCascadeMatrixAll`, `numLayers = L + 1`). -/
def hpsComplexityOps (M C S numLayers : ℕ) : ℕ := M * C * S * numLayers ^ 2
theorem hpsComplexityOps_def :
    hpsComplexityOps = fun M C S numLayers ↦ M * C * S * numLayers ^ 2 := by rfl
@[simp] theorem hpsComplexityOps_apply (M C S numLayers : ℕ) :
    hpsComplexityOps M C S numLayers = M * C * S * numLayers ^ 2 := by rfl

/-- Strict positivity of `hpsComplexityOps` whenever `M`, `C`, `S`, and `numLayers` are all
positive. -/
theorem hpsComplexityOps_pos {M C S numLayers : ℕ}
    (hM : 0 < M) (hC : 0 < C) (hS : 0 < S) (hL : 0 < numLayers) :
    0 < hpsComplexityOps M C S numLayers := by
  rw [hpsComplexityOps_apply]; positivity

end Papers.arxiv_2602_20983
