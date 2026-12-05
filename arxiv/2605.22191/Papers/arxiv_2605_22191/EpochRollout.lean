module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuche Wang, Adarsh Barik, Vincent Y. F.
   Tan, "Bandit Convex Optimization with Gradient Prediction Adaptivity", arXiv:2605.22191 (v1),
   https://arxiv.org/abs/2605.22191v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_22191.TwoPointVR
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Log

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Adaptive Phase-Epoch Doubling Rollout and Pathwise Residual Bounds

Shared time-phase doubling schedule, causal sensitivity-doubling rollout, filtration
measurability, contiguous epoch decomposition, and pathwise epoch/phase residual bounds for
`TP-VR-Opt+` (`alg:tp-vr-adaptive`) and `TP-VR-Opt++` (`alg:tp-vr-opt-pp`) in
`arXiv:2605.22191v1`.

## Main declarations

- `Papers.arxiv_2605_22191.phaseLen`, `Papers.arxiv_2605_22191.phaseStart`,
  `Papers.arxiv_2605_22191.numPhases`, `Papers.arxiv_2605_22191.phaseRounds`: doubling time
  phases `H_k = 2^k` and partition of `Finset.range T`.
- `Papers.arxiv_2605_22191.PhaseRunState`, `Papers.arxiv_2605_22191.phaseBudget`,
  `Papers.arxiv_2605_22191.phaseRun`, `Papers.arxiv_2605_22191.phaseEpochRounds`,
  `Papers.arxiv_2605_22191.phaseEpochTrigger`, `Papers.arxiv_2605_22191.phaseEpochGoodRounds`,
  `Papers.arxiv_2605_22191.phaseLastEpoch`, `Papers.arxiv_2605_22191.phaseObsResidual`:
  causal sensitivity-doubling rollout, filtration measurability, and contiguous interval partition.
- `Papers.arxiv_2605_22191.norm_tpvrGradEst_sub_pred_le_two_mul`,
  `Papers.arxiv_2605_22191.norm_tpvrGradEst_sub_pred_sq_le`,
  `Papers.arxiv_2605_22191.phaseEpochTrigger_card_le`,
  `Papers.arxiv_2605_22191.phaseEpochGoodRounds_sum_le`,
  `Papers.arxiv_2605_22191.phaseEpochRounds_sum_le`: one-step and epoch residual bounds.
- `Papers.arxiv_2605_22191.sum_sqrt_phaseBudget_le`,
  `Papers.arxiv_2605_22191.sum_inv_sqrt_phaseBudget_le`,
  `Papers.arxiv_2605_22191.phaseBudget_lastEpoch_le`,
  `Papers.arxiv_2605_22191.phaseLastEpoch_lt_bound`,
  `Papers.arxiv_2605_22191.phaseLastEpoch_add_one_le_log`: geometric sensitivity sums, final
  budget domination, and deterministic epoch-count cap.

## Source correspondence

Corresponds to `arXiv:2605.22191v1`, Section `sec:tp-vr-adaptive` (`twopoint_vr.tex`) and
Appendix `app_two_point.tex`:
- Doubling phase partition: `app_two_point.tex` lines 577–588.
- Lemma `lem:oneshot-residual-anytime`: `norm_tpvrGradEst_sub_pred_le_two_mul`,
  `norm_tpvrGradEst_sub_pred_sq_le`, `phaseEpochTrigger_card_le`,
  `phaseEpochGoodRounds_sum_le`, `phaseEpochRounds_sum_le`.
- Lemma `lem:sum-epochs-in-phase`: `sum_sqrt_phaseBudget_le`, `sum_inv_sqrt_phaseBudget_le`.
- Lemma `lem:finalS-phase`: `phaseBudget_lastEpoch_le`.

## Formalization Notes

See `README.md#formalization-notes` for the `S_{\min} = \max\{1, L^2\}` vs. `S_{k,e} = 2^{e-1}`
normalization note (`lem:sum-epochs-in-phase` / `lem:phase-regret`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2605_22191

/-! ### Time-Phase Doubling Schedule (`H_k = 2^k`) -/

section TimePhases

/-- Time budget `H_k = 2^k` of 0-based phase `k`. -/
def phaseLen (k : ℕ) : ℕ := 2 ^ k

lemma phaseLen_def : phaseLen = fun k ↦ 2 ^ k := by rfl

@[simp] lemma phaseLen_apply (k : ℕ) : phaseLen k = 2 ^ k := by rfl

lemma phaseLen_zero : phaseLen 0 = 1 := by rfl

lemma phaseLen_succ (k : ℕ) : phaseLen (k + 1) = 2 * phaseLen k := by simp [pow_succ']

lemma phaseLen_pos (k : ℕ) : 0 < phaseLen k := Nat.pow_pos (by decide)

/-- Starting round index `2^k - 1` (0-based) of phase `k`. -/
def phaseStart (k : ℕ) : ℕ := 2 ^ k - 1

lemma phaseStart_def : phaseStart = fun k ↦ 2 ^ k - 1 := by rfl

@[simp] lemma phaseStart_apply (k : ℕ) : phaseStart k = 2 ^ k - 1 := by rfl

lemma phaseStart_zero : phaseStart 0 = 0 := by rfl

lemma phaseStart_succ (k : ℕ) : phaseStart (k + 1) = phaseStart k + phaseLen k := by
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  simp [pow_succ']; omega

lemma phaseStart_mono : Monotone phaseStart :=
  fun _ _ hab ↦ Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) hab) 1

lemma phaseStart_strictMono : StrictMono phaseStart := fun a b hab ↦
  lt_of_lt_of_le (by rw [phaseStart_succ]; exact Nat.lt_add_of_pos_right (phaseLen_pos a))
    (phaseStart_mono hab)

/-- Number of time phases `K(T) = ⌈log₂(T + 1)⌉` covering rounds `0, ..., T - 1`. -/
def numPhases (T : ℕ) : ℕ := Nat.clog 2 (T + 1)

lemma numPhases_def : numPhases = fun T ↦ Nat.clog 2 (T + 1) := by rfl

@[simp] lemma numPhases_apply (T : ℕ) : numPhases T = Nat.clog 2 (T + 1) := by rfl

lemma numPhases_zero : numPhases 0 = 0 := by simp

lemma numPhases_pos_of_pos {T : ℕ} (hT : 1 ≤ T) : 1 ≤ numPhases T := by
  rw [numPhases_apply, Nat.one_le_iff_ne_zero]; intro h0
  have h := Nat.le_pow_clog (by decide : 1 < 2) (T + 1)
  rw [h0, pow_zero] at h; omega

lemma le_phaseStart_numPhases (T : ℕ) : T ≤ phaseStart (numPhases T) := by
  have h := Nat.le_pow_clog (by decide : 1 < 2) (T + 1)
  rw [phaseStart_apply, numPhases_apply]; omega

lemma two_pow_lt_of_lt_numPhases {T k : ℕ} (hk : k < numPhases T) : 2 ^ k ≤ T := by
  have hlt : 2 ^ k < T + 1 := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).1 hk
  omega

lemma phaseStart_lt_of_lt_numPhases {T k : ℕ} (hk : k < numPhases T) : phaseStart k < T := by
  have hpow := two_pow_lt_of_lt_numPhases hk
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  rw [phaseStart_apply]; omega

lemma two_pow_numPhases_sub_one_le {T : ℕ} (hT : 1 ≤ T) : 2 ^ (numPhases T - 1) ≤ T :=
  two_pow_lt_of_lt_numPhases (Nat.sub_lt (numPhases_pos_of_pos hT) zero_lt_one)

lemma numPhases_le_log {T : ℕ} (hT : 1 ≤ T) :
    (numPhases T : ℝ) ≤ Real.log T / Real.log 2 + 1 := by
  have hpos := numPhases_pos_of_pos hT
  have hpow : (2 : ℝ) ^ (numPhases T - 1) ≤ (T : ℝ) :=
    by exact_mod_cast two_pow_numPhases_sub_one_le hT
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hlog
  have hdiv := (le_div_iff₀ hlog2).2 hlog
  rw [Nat.cast_sub hpos, Nat.cast_one] at hdiv; linarith

/-- Active round indices `I_k` in 0-based phase `k` within horizon `T`. -/
def phaseRounds (T k : ℕ) : Finset ℕ :=
  Finset.Ico (phaseStart k) (min T (phaseStart (k + 1)))

lemma phaseRounds_def :
    phaseRounds = fun T k ↦ Finset.Ico (phaseStart k) (min T (phaseStart (k + 1))) := by rfl

lemma phaseRounds_eq (T k : ℕ) :
    phaseRounds T k = Finset.Ico (phaseStart k) (min T (phaseStart (k + 1))) := by rfl

@[simp] lemma phaseRounds_apply (T k : ℕ) :
    phaseRounds T k = Finset.Ico (2 ^ k - 1) (min T (2 ^ (k + 1) - 1)) := by rfl

lemma mem_phaseRounds {T k t : ℕ} :
    t ∈ phaseRounds T k ↔ phaseStart k ≤ t ∧ t < T ∧ t < phaseStart (k + 1) := by
  simp [lt_min_iff]

lemma phaseRounds_subset_range (T k : ℕ) : phaseRounds T k ⊆ Finset.range T :=
  fun _ ht ↦ Finset.mem_range.2 (mem_phaseRounds.1 ht).2.1

lemma phaseRounds_card_le (T k : ℕ) : (phaseRounds T k).card ≤ phaseLen k := by
  rw [phaseRounds_eq, Nat.card_Ico, phaseStart_succ]
  exact (Nat.sub_le_sub_right (min_le_right _ _) _).trans (by omega)

lemma phaseRounds_nonempty {T k : ℕ} (hk : k < numPhases T) : (phaseRounds T k).Nonempty := by
  rw [phaseRounds_eq, Finset.nonempty_Ico, lt_min_iff]
  exact ⟨phaseStart_lt_of_lt_numPhases hk, phaseStart_strictMono (Nat.lt_succ_self k)⟩

lemma phaseRounds_pairwiseDisjoint (T : ℕ) :
    (Set.univ : Set ℕ).PairwiseDisjoint (phaseRounds T) := by
  intro i _ j _ hij
  refine Finset.disjoint_left.2 fun t hti htj ↦ ?_
  rw [mem_phaseRounds] at hti htj
  rcases hij.lt_or_gt with h | h
  · have hle : phaseStart (i + 1) ≤ phaseStart j := phaseStart_mono h; omega
  · have hle : phaseStart (j + 1) ≤ phaseStart i := phaseStart_mono h; omega

lemma biUnion_phaseRounds (T : ℕ) :
    (Finset.range (numPhases T)).biUnion (phaseRounds T) = Finset.range T := by
  ext t
  simp only [Finset.mem_biUnion, Finset.mem_range, mem_phaseRounds]
  constructor
  · rintro ⟨_, _, _, htT, _⟩; exact htT
  · intro htT
    have hmem : ∃ k, t < phaseStart k :=
      ⟨numPhases T, lt_of_lt_of_le htT (le_phaseStart_numPhases T)⟩
    let m := Nat.find hmem
    have hm : t < phaseStart m := Nat.find_spec hmem
    have hm_pos : 1 ≤ m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      rw [hm0, phaseStart_zero] at hm; omega
    refine ⟨m - 1, ?_, ?_, htT, ?_⟩
    · have hm_le : m ≤ numPhases T :=
        Nat.find_min' hmem (lt_of_lt_of_le htT (le_phaseStart_numPhases T))
      omega
    · by_contra hlt
      exact Nat.find_min hmem (Nat.sub_lt hm_pos zero_lt_one) (Nat.lt_of_not_le hlt)
    · rwa [Nat.sub_add_cancel hm_pos]

lemma sum_range_eq_sum_phases {M : Type*} [AddCommMonoid M] (g : ℕ → M) (T : ℕ) :
    ∑ t ∈ Finset.range T, g t = ∑ k ∈ Finset.range (numPhases T), ∑ t ∈ phaseRounds T k, g t := by
  rw [← biUnion_phaseRounds T, Finset.sum_biUnion]
  exact (phaseRounds_pairwiseDisjoint T).subset (Set.subset_univ _)

end TimePhases

/-! ### Generic Causal Sensitivity-Doubling Phase Rollout -/

section PhaseRollout

/-- State carried across rounds inside a sensitivity-doubling phase rollout. -/
@[ext]
structure PhaseRunState (α : Type*) where
  /-- Algorithm state at the start of the current round. -/
  state : α
  /-- Zero-based sensitivity epoch index `e` (budget `Smin * 2 ^ e`). -/
  epoch : ℕ
  /-- Accumulated observable squared residual within the current epoch. -/
  residual : ℝ

/-- Product-induced measurable space on `PhaseRunState α`. -/
scoped instance instMeasurableSpacePhaseRunState {α : Type*} [MeasurableSpace α] :
    MeasurableSpace (PhaseRunState α) :=
  MeasurableSpace.comap (fun s : PhaseRunState α ↦ (s.state, s.epoch, s.residual)) inferInstance

/-- Sensitivity budget `S_{k,e} = Smin * 2 ^ e` for 0-based epoch `e`. -/
def phaseBudget (Smin : ℝ) (e : ℕ) : ℝ := Smin * (2 : ℝ) ^ e

lemma phaseBudget_def : phaseBudget = fun Smin e ↦ Smin * (2 : ℝ) ^ e := by rfl

@[simp] lemma phaseBudget_apply (Smin : ℝ) (e : ℕ) :
    phaseBudget Smin e = Smin * (2 : ℝ) ^ e := by rfl

lemma phaseBudget_zero (Smin : ℝ) : phaseBudget Smin 0 = Smin := by simp

lemma phaseBudget_succ (Smin : ℝ) (e : ℕ) :
    phaseBudget Smin (e + 1) = 2 * phaseBudget Smin e := by simp [pow_succ']; ring

lemma phaseBudget_pos {Smin : ℝ} (hS : 0 < Smin) (e : ℕ) : 0 < phaseBudget Smin e := by
  rw [phaseBudget_apply]; positivity

lemma phaseBudget_nonneg {Smin : ℝ} (hS : 0 ≤ Smin) (e : ℕ) : 0 ≤ phaseBudget Smin e := by
  rw [phaseBudget_apply]; positivity

lemma phaseBudget_mono {Smin : ℝ} (hS : 0 ≤ Smin) : Monotone (phaseBudget Smin) := fun _ _ he ↦ by
  rw [phaseBudget_apply, phaseBudget_apply]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two he) hS

lemma sum_phaseBudget_range (Smin : ℝ) (E : ℕ) :
    ∑ e ∈ Finset.range E, phaseBudget Smin e = phaseBudget Smin E - Smin := by
  induction E with
  | zero => simp
  | succ E ih => rw [Finset.sum_range_succ, ih, phaseBudget_succ]; ring

/-- Causal rollout of a phase starting at round `a` with initial state `s₀`, base sensitivity
budget `Smin`, dimension parameter `d`, and per-round transition `step t e st ω = (nextSt, r)`. -/
def phaseRun {α Ω : Type*} (step : ℕ → ℕ → α → Ω → (α × ℝ))
    (Smin : ℝ) (d a : ℕ) (s₀ : α) : ℕ → Ω → PhaseRunState α
  | 0, _ => ⟨s₀, 0, 0⟩
  | t + 1, ω =>
      if t < a then ⟨s₀, 0, 0⟩
      else
        let cur := phaseRun step Smin d a s₀ t ω
        let res := step t cur.epoch cur.state ω
        let R' := cur.residual + res.2
        if R' > 8 * (d : ℝ) * phaseBudget Smin cur.epoch then
          ⟨res.1, cur.epoch + 1, 0⟩
        else
          ⟨res.1, cur.epoch, R'⟩

/-- Algorithm state at round `t` along `phaseRun`. -/
def phaseRunState {α Ω : Type*} (step : ℕ → ℕ → α → Ω → (α × ℝ))
    (Smin : ℝ) (d a : ℕ) (s₀ : α) (t : ℕ) (ω : Ω) : α :=
  (phaseRun step Smin d a s₀ t ω).state

/-- Active sensitivity epoch index at round `t` along `phaseRun`. -/
def phaseRunEpoch {α Ω : Type*} (step : ℕ → ℕ → α → Ω → (α × ℝ))
    (Smin : ℝ) (d a : ℕ) (s₀ : α) (t : ℕ) (ω : Ω) : ℕ :=
  (phaseRun step Smin d a s₀ t ω).epoch

/-- Accumulated within-epoch residual at the start of round `t` along `phaseRun`. -/
def phaseRunRes {α Ω : Type*} (step : ℕ → ℕ → α → Ω → (α × ℝ))
    (Smin : ℝ) (d a : ℕ) (s₀ : α) (t : ℕ) (ω : Ω) : ℝ :=
  (phaseRun step Smin d a s₀ t ω).residual

/-- Step residual produced at round `t` along `phaseRun`. -/
def phaseStepRes {α Ω : Type*} (step : ℕ → ℕ → α → Ω → (α × ℝ))
    (Smin : ℝ) (d a : ℕ) (s₀ : α) (t : ℕ) (ω : Ω) : ℝ :=
  (step t (phaseRunEpoch step Smin d a s₀ t ω) (phaseRunState step Smin d a s₀ t ω) ω).2

lemma phaseRunState_def {α Ω : Type*} :
    @phaseRunState α Ω = fun step Smin d a s₀ t ω ↦ (phaseRun step Smin d a s₀ t ω).state := by rfl

lemma phaseRunEpoch_def {α Ω : Type*} :
    @phaseRunEpoch α Ω = fun step Smin d a s₀ t ω ↦ (phaseRun step Smin d a s₀ t ω).epoch := by rfl

lemma phaseRunRes_def {α Ω : Type*} :
    @phaseRunRes α Ω = fun step Smin d a s₀ t ω ↦ (phaseRun step Smin d a s₀ t ω).residual := by
  rfl

lemma phaseStepRes_def {α Ω : Type*} :
    @phaseStepRes α Ω = fun step Smin d a s₀ t ω ↦
      (step t (phaseRunEpoch step Smin d a s₀ t ω)
        (phaseRunState step Smin d a s₀ t ω) ω).2 := by rfl

/-- Rounds `J_{e}` in phase `Ico a b` whose active sensitivity epoch equals `e`. -/
def phaseEpochRounds {α Ω : Type*} (step : ℕ → ℕ → α → Ω → (α × ℝ))
    (Smin : ℝ) (d a : ℕ) (s₀ : α) (b e : ℕ) (ω : Ω) : Finset ℕ :=
  (Finset.Ico a b).filter (fun t ↦ phaseRunEpoch step Smin d a s₀ t ω = e)

/-- Trigger set `O_{e} ⊆ J_{e}` of rounds where the residual threshold is exceeded (`|O_e| ≤ 1`). -/
def phaseEpochTrigger {α Ω : Type*} (step : ℕ → ℕ → α → Ω → (α × ℝ))
    (Smin : ℝ) (d a : ℕ) (s₀ : α) (b e : ℕ) (ω : Ω) : Finset ℕ :=
  (phaseEpochRounds step Smin d a s₀ b e ω).filter
    (fun t ↦ phaseRunEpoch step Smin d a s₀ (t + 1) ω = e + 1)

/-- Non-trigger prefix `J_e^\circ = J_e \ O_e` of epoch `e`. -/
def phaseEpochGoodRounds {α Ω : Type*} (step : ℕ → ℕ → α → Ω → (α × ℝ))
    (Smin : ℝ) (d a : ℕ) (s₀ : α) (b e : ℕ) (ω : Ω) : Finset ℕ :=
  phaseEpochRounds step Smin d a s₀ b e ω \ phaseEpochTrigger step Smin d a s₀ b e ω

/-- Final epoch index `E` active at the last round `b - 1` of `Ico a b`. -/
def phaseLastEpoch {α Ω : Type*} (step : ℕ → ℕ → α → Ω → (α × ℝ))
    (Smin : ℝ) (d a : ℕ) (s₀ : α) (b : ℕ) (ω : Ω) : ℕ :=
  phaseRunEpoch step Smin d a s₀ (b - 1) ω

/-- Total accumulated observable residual `R^{obs} = ∑_{t ∈ Ico a b} r_t` over the phase. -/
def phaseObsResidual {α Ω : Type*} (step : ℕ → ℕ → α → Ω → (α × ℝ))
    (Smin : ℝ) (d a : ℕ) (s₀ : α) (b : ℕ) (ω : Ω) : ℝ :=
  ∑ t ∈ Finset.Ico a b, phaseStepRes step Smin d a s₀ t ω

lemma phaseEpochRounds_def {α Ω : Type*} :
    @phaseEpochRounds α Ω = fun step Smin d a s₀ b e ω ↦
      (Finset.Ico a b).filter (fun t ↦ phaseRunEpoch step Smin d a s₀ t ω = e) := by rfl

lemma phaseEpochTrigger_def {α Ω : Type*} :
    @phaseEpochTrigger α Ω = fun step Smin d a s₀ b e ω ↦
      (phaseEpochRounds step Smin d a s₀ b e ω).filter
        (fun t ↦ phaseRunEpoch step Smin d a s₀ (t + 1) ω = e + 1) := by rfl

lemma phaseEpochGoodRounds_def {α Ω : Type*} :
    @phaseEpochGoodRounds α Ω = fun step Smin d a s₀ b e ω ↦
      phaseEpochRounds step Smin d a s₀ b e ω \ phaseEpochTrigger step Smin d a s₀ b e ω := by rfl

lemma phaseLastEpoch_def {α Ω : Type*} :
    @phaseLastEpoch α Ω = fun step Smin d a s₀ b ω ↦
      phaseRunEpoch step Smin d a s₀ (b - 1) ω := by rfl

lemma phaseObsResidual_def {α Ω : Type*} :
    @phaseObsResidual α Ω = fun step Smin d a s₀ b ω ↦
      ∑ t ∈ Finset.Ico a b, phaseStepRes step Smin d a s₀ t ω := by rfl

section RolloutCore

variable {α Ω : Type*} (step : ℕ → ℕ → α → Ω → (α × ℝ)) (Smin : ℝ) (d a : ℕ) (s₀ : α)

lemma phaseRun_zero (ω : Ω) : phaseRun step Smin d a s₀ 0 ω = ⟨s₀, 0, 0⟩ := by rfl

lemma phaseRun_of_le {t : ℕ} (ht : t ≤ a) (ω : Ω) :
    phaseRun step Smin d a s₀ t ω = ⟨s₀, 0, 0⟩ := by
  cases t with
  | zero => rfl
  | succ t => simp [phaseRun, Nat.lt_of_succ_le ht]

lemma phaseRun_succ_of_le {t : ℕ} (ha : a ≤ t) (ω : Ω) :
    phaseRun step Smin d a s₀ (t + 1) ω =
      let cur := phaseRun step Smin d a s₀ t ω
      let res := step t cur.epoch cur.state ω
      let R' := cur.residual + res.2
      if R' > 8 * (d : ℝ) * phaseBudget Smin cur.epoch then
        ⟨res.1, cur.epoch + 1, 0⟩
      else
        ⟨res.1, cur.epoch, R'⟩ := by
  simp [phaseRun, Nat.not_lt.2 ha]

@[simp] lemma phaseRunState_of_le {t : ℕ} (ht : t ≤ a) (ω : Ω) :
    phaseRunState step Smin d a s₀ t ω = s₀ := by
  simp [phaseRunState, phaseRun_of_le step Smin d a s₀ ht ω]

@[simp] lemma phaseRunEpoch_of_le {t : ℕ} (ht : t ≤ a) (ω : Ω) :
    phaseRunEpoch step Smin d a s₀ t ω = 0 := by
  simp [phaseRunEpoch, phaseRun_of_le step Smin d a s₀ ht ω]

@[simp] lemma phaseRunRes_of_le {t : ℕ} (ht : t ≤ a) (ω : Ω) :
    phaseRunRes step Smin d a s₀ t ω = 0 := by
  simp [phaseRunRes, phaseRun_of_le step Smin d a s₀ ht ω]

lemma phaseRunState_succ_of_le {t : ℕ} (ha : a ≤ t) (ω : Ω) :
    phaseRunState step Smin d a s₀ (t + 1) ω =
      (step t (phaseRunEpoch step Smin d a s₀ t ω) (phaseRunState step Smin d a s₀ t ω) ω).1 := by
  rw [phaseRunState, phaseRun_succ_of_le step Smin d a s₀ ha ω]
  dsimp only; split_ifs <;> rfl

lemma phaseRunEpoch_succ_of_le {t : ℕ} (ha : a ≤ t) (ω : Ω) :
    phaseRunEpoch step Smin d a s₀ (t + 1) ω =
      if phaseRunRes step Smin d a s₀ t ω + phaseStepRes step Smin d a s₀ t ω >
          8 * (d : ℝ) * phaseBudget Smin (phaseRunEpoch step Smin d a s₀ t ω) then
        phaseRunEpoch step Smin d a s₀ t ω + 1
      else
        phaseRunEpoch step Smin d a s₀ t ω := by
  rw [phaseRunEpoch, phaseRun_succ_of_le step Smin d a s₀ ha ω]
  dsimp only [phaseRunRes, phaseStepRes, phaseRunEpoch, phaseRunState]
  split_ifs with h <;> simp only [h, ↓reduceIte]

lemma phaseRunRes_succ_of_le {t : ℕ} (ha : a ≤ t) (ω : Ω) :
    phaseRunRes step Smin d a s₀ (t + 1) ω =
      if phaseRunRes step Smin d a s₀ t ω + phaseStepRes step Smin d a s₀ t ω >
          8 * (d : ℝ) * phaseBudget Smin (phaseRunEpoch step Smin d a s₀ t ω) then
        0
      else
        phaseRunRes step Smin d a s₀ t ω + phaseStepRes step Smin d a s₀ t ω := by
  rw [phaseRunRes, phaseRun_succ_of_le step Smin d a s₀ ha ω]
  dsimp only [phaseRunRes, phaseStepRes, phaseRunEpoch, phaseRunState]
  split_ifs with h <;> simp only [h, ↓reduceIte]

lemma phaseStepRes_eq (t : ℕ) (ω : Ω) :
    phaseStepRes step Smin d a s₀ t ω =
      (step t (phaseRunEpoch step Smin d a s₀ t ω)
        (phaseRunState step Smin d a s₀ t ω) ω).2 := by rfl

/-! ### Epoch Monotonicity, Residual Identity, and Partition -/

lemma phaseRunEpoch_le_succ (t : ℕ) (ω : Ω) :
    phaseRunEpoch step Smin d a s₀ t ω ≤ phaseRunEpoch step Smin d a s₀ (t + 1) ω := by
  rcases lt_or_ge t a with hlt | ha
  · rw [phaseRunEpoch_of_le _ _ _ _ _ hlt.le, phaseRunEpoch_of_le _ _ _ _ _ hlt]
  · rw [phaseRunEpoch_succ_of_le _ _ _ _ _ ha]; split_ifs <;> omega

lemma phaseRunEpoch_succ_le (t : ℕ) (ω : Ω) :
    phaseRunEpoch step Smin d a s₀ (t + 1) ω ≤ phaseRunEpoch step Smin d a s₀ t ω + 1 := by
  rcases lt_or_ge t a with hlt | ha
  · rw [phaseRunEpoch_of_le _ _ _ _ _ hlt.le, phaseRunEpoch_of_le _ _ _ _ _ hlt]; omega
  · rw [phaseRunEpoch_succ_of_le _ _ _ _ _ ha]; split_ifs <;> omega

/-- Monotonicity of the active epoch index along `phaseRun`. -/
lemma phaseRunEpoch_mono (ω : Ω) : Monotone (fun t ↦ phaseRunEpoch step Smin d a s₀ t ω) :=
  monotone_nat_of_le_succ fun t ↦ phaseRunEpoch_le_succ step Smin d a s₀ t ω

lemma phaseRunEpoch_le_of_le {t s : ℕ} (hts : t ≤ s) (ω : Ω) :
    phaseRunEpoch step Smin d a s₀ t ω ≤ phaseRunEpoch step Smin d a s₀ s ω :=
  phaseRunEpoch_mono step Smin d a s₀ ω hts

/-- Upper bound `phaseRunEpoch ... t ω ≤ t - a` on the epoch index at round `t`. -/
lemma phaseRunEpoch_le_sub (t : ℕ) (ω : Ω) :
    phaseRunEpoch step Smin d a s₀ t ω ≤ t - a := by
  induction t with
  | zero => simp
  | succ t ih =>
      rcases lt_or_ge t a with hlt | ha
      · rw [phaseRunEpoch_of_le _ _ _ _ _ hlt]; omega
      · have h1 := phaseRunEpoch_succ_le step Smin d a s₀ t ω; omega

/-- Exact identity expressing `phaseRunRes` at round `t` as the sum of step residuals over all
prior rounds in `Finset.Ico a t` sharing the current epoch index. -/
lemma phaseRunRes_eq_sum (t : ℕ) (ω : Ω) :
    phaseRunRes step Smin d a s₀ t ω =
      ∑ s ∈ (Finset.Ico a t).filter (fun s ↦
          phaseRunEpoch step Smin d a s₀ s ω = phaseRunEpoch step Smin d a s₀ t ω),
        phaseStepRes step Smin d a s₀ s ω := by
  induction t with
  | zero => simp
  | succ t ih =>
      rcases lt_or_ge t a with hlt | ha
      · rw [phaseRunRes_of_le _ _ _ _ _ hlt, Finset.Ico_eq_empty (by omega)]; simp
      · rw [phaseRunRes_succ_of_le _ _ _ _ _ ha, phaseRunEpoch_succ_of_le _ _ _ _ _ ha]
        split_ifs with hgt
        · symm
          refine Finset.sum_eq_zero fun s hs ↦ ?_
          rw [Finset.mem_filter, Finset.mem_Ico] at hs
          have hle := phaseRunEpoch_le_of_le step Smin d a s₀ (Nat.lt_succ_iff.1 hs.1.2) ω
          omega
        · rw [Nat.Ico_succ_right_eq_insert_Ico ha, Finset.filter_insert, ite_eq_left rfl,
            Finset.sum_insert (by simp), ih]
          ring

lemma phaseRunRes_nonneg_of_le {t : ℕ} {ω : Ω}
    (hres : ∀ s ∈ Finset.Ico a t, 0 ≤ phaseStepRes step Smin d a s₀ s ω) :
    0 ≤ phaseRunRes step Smin d a s₀ t ω := by
  rw [phaseRunRes_eq_sum]
  exact Finset.sum_nonneg fun s hs ↦ hres s (Finset.mem_of_mem_filter s hs)

@[simp] lemma mem_phaseEpochRounds (b e : ℕ) (ω : Ω) (t : ℕ) :
    t ∈ phaseEpochRounds step Smin d a s₀ b e ω ↔
      a ≤ t ∧ t < b ∧ phaseRunEpoch step Smin d a s₀ t ω = e := by
  simp [phaseEpochRounds, Finset.mem_filter, and_assoc]

@[simp] lemma mem_phaseEpochTrigger (b e : ℕ) (ω : Ω) (t : ℕ) :
    t ∈ phaseEpochTrigger step Smin d a s₀ b e ω ↔
      t ∈ phaseEpochRounds step Smin d a s₀ b e ω ∧
        phaseRunEpoch step Smin d a s₀ (t + 1) ω = e + 1 := by
  simp [phaseEpochTrigger, Finset.mem_filter]

@[simp] lemma mem_phaseEpochGoodRounds (b e : ℕ) (ω : Ω) (t : ℕ) :
    t ∈ phaseEpochGoodRounds step Smin d a s₀ b e ω ↔
      t ∈ phaseEpochRounds step Smin d a s₀ b e ω ∧
        phaseRunEpoch step Smin d a s₀ (t + 1) ω ≠ e + 1 := by
  simp only [phaseEpochGoodRounds, Finset.mem_sdiff, mem_phaseEpochTrigger, not_and]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2 h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ ↦ h2⟩⟩

lemma phaseEpochTrigger_subset (b e : ℕ) (ω : Ω) :
    phaseEpochTrigger step Smin d a s₀ b e ω ⊆ phaseEpochRounds step Smin d a s₀ b e ω :=
  Finset.filter_subset _ _

lemma phaseEpochGoodRounds_subset (b e : ℕ) (ω : Ω) :
    phaseEpochGoodRounds step Smin d a s₀ b e ω ⊆ phaseEpochRounds step Smin d a s₀ b e ω :=
  Finset.sdiff_subset

lemma phaseEpochRounds_subset_Ico (b e : ℕ) (ω : Ω) :
    phaseEpochRounds step Smin d a s₀ b e ω ⊆ Finset.Ico a b :=
  Finset.filter_subset _ _

lemma disjoint_phaseEpochGoodRounds_trigger (b e : ℕ) (ω : Ω) :
    Disjoint (phaseEpochGoodRounds step Smin d a s₀ b e ω)
      (phaseEpochTrigger step Smin d a s₀ b e ω) :=
  Finset.sdiff_disjoint

lemma phaseEpochGoodRounds_union_trigger (b e : ℕ) (ω : Ω) :
    phaseEpochGoodRounds step Smin d a s₀ b e ω ∪ phaseEpochTrigger step Smin d a s₀ b e ω =
      phaseEpochRounds step Smin d a s₀ b e ω :=
  Finset.sdiff_union_of_subset (phaseEpochTrigger_subset step Smin d a s₀ b e ω)

lemma phaseLastEpoch_eq (b : ℕ) (ω : Ω) :
    phaseLastEpoch step Smin d a s₀ b ω = phaseRunEpoch step Smin d a s₀ (b - 1) ω := by rfl

lemma phaseObsResidual_eq (b : ℕ) (ω : Ω) :
    phaseObsResidual step Smin d a s₀ b ω =
      ∑ t ∈ Finset.Ico a b, phaseStepRes step Smin d a s₀ t ω := by rfl

/-- Pre-decision `m`-measurability of `{ω | t ∈ phaseEpochRounds ... b e ω}` when
`phaseRunEpoch ... t` is `m`-measurable. -/
lemma measurableSet_mem_phaseEpochRounds_of_epoch {m : MeasurableSpace Ω} (b e t : ℕ)
    (hep : Measurable[m] (phaseRunEpoch step Smin d a s₀ t)) :
    MeasurableSet[m] {ω | t ∈ phaseEpochRounds step Smin d a s₀ b e ω} := by
  by_cases htb : a ≤ t ∧ t < b
  · have heq : {ω | t ∈ phaseEpochRounds step Smin d a s₀ b e ω} =
        phaseRunEpoch step Smin d a s₀ t ⁻¹' {e} := by
      ext ω; simp [htb.1, htb.2]
    rw [heq]; exact hep (MeasurableSet.singleton e)
  · have heq : {ω | t ∈ phaseEpochRounds step Smin d a s₀ b e ω} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, mem_phaseEpochRounds, Set.mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2, _⟩; exact htb ⟨h1, h2⟩
    rw [heq]; exact MeasurableSet.empty

/-- Pairwise disjointness of the epoch round sets `phaseEpochRounds ... b e ω` across `e`. -/
lemma phaseEpochRounds_pairwiseDisjoint (b : ℕ) (ω : Ω) :
    (Set.univ : Set ℕ).PairwiseDisjoint (fun e ↦ phaseEpochRounds step Smin d a s₀ b e ω) := by
  intro e₁ _ e₂ _ he
  refine Finset.disjoint_left.2 fun t ht₁ ht₂ ↦ ?_
  rw [mem_phaseEpochRounds] at ht₁ ht₂
  exact he (ht₁.2.2.symm.trans ht₂.2.2)

/-- No round in `Finset.Ico a b` visits an epoch strictly greater than `phaseLastEpoch`. -/
lemma phaseEpochRounds_eq_empty_of_gt {b e : ℕ} (ω : Ω)
    (he : phaseLastEpoch step Smin d a s₀ b ω < e) :
    phaseEpochRounds step Smin d a s₀ b e ω = ∅ := by
  refine Finset.eq_empty_iff_forall_notMem.2 fun t ht ↦ ?_
  rw [mem_phaseEpochRounds] at ht
  have hep := phaseRunEpoch_le_of_le step Smin d a s₀ (by omega : t ≤ b - 1) ω
  rw [ht.2.2, ← phaseLastEpoch_eq] at hep; omega

/-- Partition of `Finset.Ico a b` into active epochs `0, ..., phaseLastEpoch`. -/
lemma biUnion_phaseEpochRounds (b : ℕ) (ω : Ω) :
    (Finset.range (phaseLastEpoch step Smin d a s₀ b ω + 1)).biUnion
        (fun e ↦ phaseEpochRounds step Smin d a s₀ b e ω) = Finset.Ico a b := by
  ext t
  simp only [Finset.mem_biUnion, Finset.mem_range, mem_phaseEpochRounds, Finset.mem_Ico]
  constructor
  · rintro ⟨_, _, hat, htb, _⟩; exact ⟨hat, htb⟩
  · rintro ⟨hat, htb⟩
    have hep := phaseRunEpoch_le_of_le step Smin d a s₀ (by omega : t ≤ b - 1) ω
    exact ⟨phaseRunEpoch step Smin d a s₀ t ω, Nat.lt_succ_of_le hep, hat, htb, rfl⟩

/-- Partition of `Finset.Ico a b` over a deterministic epoch range `Finset.range M` whenever
`a < b → phaseLastEpoch ... b ω < M`. -/
lemma biUnion_phaseEpochRounds_of_lt {b M : ℕ} (ω : Ω)
    (hM : a < b → phaseLastEpoch step Smin d a s₀ b ω < M) :
    (Finset.range M).biUnion (fun e ↦ phaseEpochRounds step Smin d a s₀ b e ω) =
      Finset.Ico a b := by
  rcases lt_or_ge a b with hab | hba
  · ext t
    simp only [Finset.mem_biUnion, Finset.mem_range, mem_phaseEpochRounds, Finset.mem_Ico]
    constructor
    · rintro ⟨_, _, hat, htb, _⟩; exact ⟨hat, htb⟩
    · rintro ⟨hat, htb⟩
      have hep := (phaseRunEpoch_le_of_le step Smin d a s₀ (by omega : t ≤ b - 1) ω).trans_lt
        (hM hab)
      exact ⟨phaseRunEpoch step Smin d a s₀ t ω, hep, hat, htb, rfl⟩
  · rw [Finset.Ico_eq_empty (by omega)]
    refine Finset.eq_empty_iff_forall_notMem.2 fun t ht ↦ ?_
    rcases Finset.mem_biUnion.1 ht with ⟨e, _, hte⟩
    rw [mem_phaseEpochRounds] at hte; omega

lemma sum_Ico_eq_sum_phaseEpochRounds {M : Type*} [AddCommMonoid M]
    (b : ℕ) (ω : Ω) (g : ℕ → M) :
    ∑ t ∈ Finset.Ico a b, g t =
      ∑ e ∈ Finset.range (phaseLastEpoch step Smin d a s₀ b ω + 1),
        ∑ t ∈ phaseEpochRounds step Smin d a s₀ b e ω, g t := by
  rw [← biUnion_phaseEpochRounds step Smin d a s₀ b ω, Finset.sum_biUnion]
  exact (phaseEpochRounds_pairwiseDisjoint step Smin d a s₀ b ω).subset (Set.subset_univ _)

lemma sum_card_phaseEpochRounds_eq (b : ℕ) (ω : Ω) :
    ∑ e ∈ Finset.range (phaseLastEpoch step Smin d a s₀ b ω + 1),
      (phaseEpochRounds step Smin d a s₀ b e ω).card = b - a := by
  have h := sum_Ico_eq_sum_phaseEpochRounds step Smin d a s₀ b ω (fun _ ↦ (1 : ℕ))
  simpa using h.symm

/-- Non-reset property on `phaseEpochGoodRounds`: for every round `t ∈ J_e^\circ`, the epoch index
remains `e` at round `t + 1`. -/
lemma phaseRunEpoch_succ_eq_of_mem_goodRounds {b e t : ℕ} {ω : Ω}
    (ht : t ∈ phaseEpochGoodRounds step Smin d a s₀ b e ω) :
    phaseRunEpoch step Smin d a s₀ (t + 1) ω = e := by
  rw [mem_phaseEpochGoodRounds, mem_phaseEpochRounds] at ht
  obtain ⟨⟨_, _, hep⟩, hne⟩ := ht
  have hle := phaseRunEpoch_le_succ step Smin d a s₀ t ω
  have hge := phaseRunEpoch_succ_le step Smin d a s₀ t ω
  omega

/-- Single-step state transition along `phaseEpochRounds`. -/
lemma phaseRunState_succ_of_mem_epochRounds {b e t : ℕ} {ω : Ω}
    (ht : t ∈ phaseEpochRounds step Smin d a s₀ b e ω) :
    phaseRunState step Smin d a s₀ (t + 1) ω =
      (step t e (phaseRunState step Smin d a s₀ t ω) ω).1 := by
  rw [mem_phaseEpochRounds] at ht
  rw [phaseRunState_succ_of_le step Smin d a s₀ ht.1 ω, ht.2.2]

/-- Residual update without reset on `phaseEpochGoodRounds`, together with the threshold bound
`phaseRunRes ... t ω + phaseStepRes ... t ω ≤ 8 * d * phaseBudget Smin e`. -/
lemma phaseRunRes_succ_of_mem_goodRounds {b e t : ℕ} {ω : Ω}
    (ht : t ∈ phaseEpochGoodRounds step Smin d a s₀ b e ω) :
    phaseRunRes step Smin d a s₀ (t + 1) ω =
        phaseRunRes step Smin d a s₀ t ω + phaseStepRes step Smin d a s₀ t ω ∧
      phaseRunRes step Smin d a s₀ t ω + phaseStepRes step Smin d a s₀ t ω ≤
        8 * (d : ℝ) * phaseBudget Smin e := by
  have he1 := phaseRunEpoch_succ_eq_of_mem_goodRounds step Smin d a s₀ ht
  rw [mem_phaseEpochGoodRounds, mem_phaseEpochRounds] at ht
  obtain ⟨⟨hat, _, hep⟩, _⟩ := ht
  rw [phaseRunEpoch_succ_of_le step Smin d a s₀ hat ω, hep] at he1
  have hnot : ¬ (phaseRunRes step Smin d a s₀ t ω + phaseStepRes step Smin d a s₀ t ω >
      8 * (d : ℝ) * phaseBudget Smin e) := by
    intro hgt; split_ifs at he1; omega
  rw [phaseRunRes_succ_of_le step Smin d a s₀ hat ω, hep]
  split_ifs; exact ⟨rfl, le_of_not_gt hnot⟩

private lemma exists_Ico_of_ordConnected {a₀ b₀ : ℕ} (hab : a₀ ≤ b₀) (S : Finset ℕ)
    (hsub : S ⊆ Finset.Ico a₀ b₀)
    (hconv : ∀ x ∈ S, ∀ z ∈ S, ∀ y, x ≤ y → y ≤ z → y ∈ S) :
    ∃ lo hi : ℕ, a₀ ≤ lo ∧ lo ≤ hi ∧ hi ≤ b₀ ∧ S = Finset.Ico lo hi := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨a₀, a₀, le_rfl, le_rfl, hab, by simp⟩
  · let lo := S.min' hne
    let hi := S.max' hne + 1
    have hlo_mem : lo ∈ S := S.min'_mem hne
    have hmax_mem : S.max' hne ∈ S := S.max'_mem hne
    have hlo_Ico := Finset.mem_Ico.1 (hsub hlo_mem)
    have hmax_Ico := Finset.mem_Ico.1 (hsub hmax_mem)
    have hlo_le_max : lo ≤ S.max' hne := S.min'_le _ hmax_mem
    refine ⟨lo, hi, hlo_Ico.1, by omega, by omega, ?_⟩
    ext t; rw [Finset.mem_Ico]
    exact ⟨fun ht ↦ ⟨S.min'_le t ht, Nat.lt_succ_of_le (S.le_max' t ht)⟩,
      fun ⟨h1, h2⟩ ↦ hconv lo hlo_mem (S.max' hne) hmax_mem t h1 (Nat.lt_succ_iff.1 h2)⟩

/-- Interval contiguity of `phaseEpochRounds`: for `a ≤ b`, `J_e` equals `Finset.Ico lo hi` for
some `a ≤ lo ≤ hi ≤ b`. -/
lemma exists_Ico_eq_phaseEpochRounds {b : ℕ} (hab : a ≤ b) (e : ℕ) (ω : Ω) :
    ∃ lo hi : ℕ, a ≤ lo ∧ lo ≤ hi ∧ hi ≤ b ∧
      phaseEpochRounds step Smin d a s₀ b e ω = Finset.Ico lo hi := by
  refine exists_Ico_of_ordConnected hab _ (phaseEpochRounds_subset_Ico step Smin d a s₀ b e ω)
    fun x hx z hz y hxy hyz ↦ ?_
  rw [mem_phaseEpochRounds] at hx hz ⊢
  have h1 := phaseRunEpoch_le_of_le step Smin d a s₀ hxy ω
  have h2 := phaseRunEpoch_le_of_le step Smin d a s₀ hyz ω
  exact ⟨by omega, by omega, by omega⟩

/-- Interval contiguity of `phaseEpochGoodRounds`: for `a ≤ b`, `J_e^\circ` equals
`Finset.Ico lo hi` for some `a ≤ lo ≤ hi ≤ b`. -/
lemma exists_Ico_eq_phaseEpochGoodRounds {b : ℕ} (hab : a ≤ b) (e : ℕ) (ω : Ω) :
    ∃ lo hi : ℕ, a ≤ lo ∧ lo ≤ hi ∧ hi ≤ b ∧
      phaseEpochGoodRounds step Smin d a s₀ b e ω = Finset.Ico lo hi := by
  refine exists_Ico_of_ordConnected hab _
    ((phaseEpochGoodRounds_subset step Smin d a s₀ b e ω).trans
      (phaseEpochRounds_subset_Ico step Smin d a s₀ b e ω))
    fun x hx z hz y hxy hyz ↦ ?_
  rcases eq_or_lt_of_le hyz with rfl | hyz_lt
  · exact hz
  · rw [mem_phaseEpochGoodRounds] at hx hz ⊢
    rw [mem_phaseEpochRounds] at hx hz ⊢
    have h1 := phaseRunEpoch_le_of_le step Smin d a s₀ hxy ω
    have h2 := phaseRunEpoch_le_of_le step Smin d a s₀ hyz ω
    have h4 := phaseRunEpoch_le_of_le step Smin d a s₀ (by omega : y + 1 ≤ z) ω
    exact ⟨⟨by omega, by omega, by omega⟩, by omega⟩

/-- **Lemma `lem:oneshot-residual-anytime` (part 2)**: the trigger set `O_e` of epoch `e` has
cardinality at most `1`. -/
lemma phaseEpochTrigger_card_le (b e : ℕ) (ω : Ω) :
    (phaseEpochTrigger step Smin d a s₀ b e ω).card ≤ 1 := by
  refine Finset.card_le_one.2 fun t₁ ht₁ t₂ ht₂ ↦ ?_
  rw [mem_phaseEpochTrigger, mem_phaseEpochRounds] at ht₁ ht₂
  rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
  · have hle := phaseRunEpoch_le_of_le step Smin d a s₀ (by omega : t₁ + 1 ≤ t₂) ω; omega
  · rfl
  · have hle := phaseRunEpoch_le_of_le step Smin d a s₀ (by omega : t₂ + 1 ≤ t₁) ω; omega

private lemma exists_mem_trigger_of_lt_lastEpoch {b e : ℕ} (ω : Ω)
    (he : e < phaseLastEpoch step Smin d a s₀ b ω) :
    ∃ τ, τ ∈ phaseEpochTrigger step Smin d a s₀ b e ω := by
  have hab : a < b := by
    by_contra hba
    have hle : b - 1 ≤ a := by omega
    have h0 : phaseLastEpoch step Smin d a s₀ b ω = 0 :=
      phaseRunEpoch_of_le step Smin d a s₀ hle ω
    omega
  have hex : ∃ s, a ≤ s ∧ e < phaseRunEpoch step Smin d a s₀ s ω := ⟨b - 1, by omega, he⟩
  let m := Nat.find hex
  have ham : a ≤ m := (Nat.find_spec hex).1
  have hm_gt : e < phaseRunEpoch step Smin d a s₀ m ω := (Nat.find_spec hex).2
  have hm_le : m ≤ b - 1 := Nat.find_min' hex ⟨by omega, he⟩
  have hma : a < m := by
    rcases ham.eq_or_lt with heq | hlt
    · have h0 : phaseRunEpoch step Smin d a s₀ m ω = 0 := by
        rw [← heq, phaseRunEpoch_of_le step Smin d a s₀ le_rfl ω]
      omega
    · exact hlt
  have hprev_not : ¬ (a ≤ m - 1 ∧ e < phaseRunEpoch step Smin d a s₀ (m - 1) ω) :=
    Nat.find_min hex (by omega : m - 1 < m)
  have hprev_le : phaseRunEpoch step Smin d a s₀ (m - 1) ω ≤ e := by
    by_contra hgt; exact hprev_not ⟨by omega, Nat.lt_of_not_le hgt⟩
  have hsucc_le := phaseRunEpoch_succ_le step Smin d a s₀ (m - 1) ω
  have hm1_add : m - 1 + 1 = m := Nat.sub_add_cancel (by omega : 1 ≤ m)
  rw [hm1_add] at hsucc_le
  refine ⟨m - 1, ?_⟩
  rw [mem_phaseEpochTrigger, mem_phaseEpochRounds, hm1_add]
  exact ⟨⟨by omega, by omega, by omega⟩, by omega⟩

private lemma epochRounds_sum_gt_of_lt_lastEpoch {b e : ℕ} (ω : Ω)
    (he : e < phaseLastEpoch step Smin d a s₀ b ω) :
    8 * (d : ℝ) * phaseBudget Smin e <
      ∑ t ∈ phaseEpochRounds step Smin d a s₀ b e ω, phaseStepRes step Smin d a s₀ t ω := by
  obtain ⟨τ, hτ⟩ := exists_mem_trigger_of_lt_lastEpoch step Smin d a s₀ ω he
  rw [mem_phaseEpochTrigger, mem_phaseEpochRounds] at hτ
  obtain ⟨⟨haτ, hτb, hepτ⟩, hepτ1⟩ := hτ
  have hgt : 8 * (d : ℝ) * phaseBudget Smin e <
      phaseRunRes step Smin d a s₀ τ ω + phaseStepRes step Smin d a s₀ τ ω := by
    rw [phaseRunEpoch_succ_of_le step Smin d a s₀ haτ ω, hepτ] at hepτ1
    by_contra hle; split_ifs at hepτ1 with hgt'
    · exact hle hgt'
    · omega
  have hset : phaseEpochRounds step Smin d a s₀ b e ω =
      insert τ ((Finset.Ico a τ).filter (fun s ↦ phaseRunEpoch step Smin d a s₀ s ω = e)) := by
    ext s
    simp only [mem_phaseEpochRounds, Finset.mem_insert, Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨has, hsb, heps⟩
      rcases lt_trichotomy s τ with hlt | rfl | hgt_s
      · exact Or.inr ⟨⟨has, hlt⟩, heps⟩
      · exact Or.inl rfl
      · have hle := phaseRunEpoch_le_of_le step Smin d a s₀ (by omega : τ + 1 ≤ s) ω; omega
    · rintro (rfl | ⟨⟨has, hsτ⟩, heps⟩)
      · exact ⟨haτ, hτb, hepτ⟩
      · exact ⟨has, hsτ.trans hτb, heps⟩
  rw [hset, Finset.sum_insert (by simp), phaseRunRes_eq_sum, hepτ] at *
  linarith

end RolloutCore

/-! ### Filtration Measurability of `phaseRun` and Epoch Events -/

section Measurability

private lemma measurable_select_nat {Ω β : Type*} [MeasurableSpace β] {m : MeasurableSpace Ω}
    (N : ℕ) {ep : Ω → ℕ} (hep : Measurable[m] ep) (hbdd : ∀ ω, ep ω ≤ N)
    {g : ℕ → Ω → β} (hg : ∀ e ≤ N, Measurable[m] (g e)) :
    Measurable[m] (fun ω ↦ g (ep ω) ω) := by
  induction N generalizing ep with
  | zero =>
      have heq : (fun ω ↦ g (ep ω) ω) = g 0 := by ext1 ω; rw [Nat.le_zero.1 (hbdd ω)]
      rw [heq]; exact hg 0 le_rfl
  | succ N ih =>
      let ep' : Ω → ℕ := fun ω ↦ min (ep ω) N
      have hep' : Measurable[m] ep' := (measurable_of_countable (fun n : ℕ ↦ min n N)).comp hep
      have himp : Measurable[m] (fun ω ↦ g (ep' ω) ω) :=
        ih hep' (fun _ ↦ min_le_right _ _) (fun e he ↦ hg e (Nat.le_succ_of_le he))
      have hset : MeasurableSet[m] {ω | ep ω = N + 1} := hep (MeasurableSet.singleton (N + 1))
      have hpw : (fun ω ↦ g (ep ω) ω) =
          Set.piecewise {ω | ep ω = N + 1} (g (N + 1)) (fun ω ↦ g (ep' ω) ω) := by
        ext1 ω
        by_cases h : ep ω = N + 1
        · simp [Set.piecewise, h]
        · have hle : ep ω ≤ N := by have := hbdd ω; omega
          simp [Set.piecewise, h, ep', Nat.min_eq_left hle]
      rw [hpw]
      let _ : MeasurableSpace Ω := m
      exact Measurable.piecewise hset (hg (N + 1) le_rfl) himp

variable {α Ω : Type*} [MeasurableSpace α] {mΩ : MeasurableSpace Ω} (F : Filtration ℕ mΩ)
  (step : ℕ → ℕ → α → Ω → (α × ℝ)) (Smin : ℝ) (d a : ℕ) (s₀ : α)
  (hstep₁ : ∀ t ≥ a, ∀ e ≤ t - a, ∀ st : Ω → α, Measurable[F t] st →
    Measurable[F (t + 1)] (fun ω ↦ (step t e (st ω) ω).1))
  (hstep₂ : ∀ t ≥ a, ∀ e ≤ t - a, ∀ st : Ω → α, Measurable[F t] st →
    Measurable[F (t + 1)] (fun ω ↦ (step t e (st ω) ω).2))

include hstep₁ hstep₂

private lemma measurable_phaseRun_triple :
    ∀ t : ℕ, Measurable[F t] (phaseRunState step Smin d a s₀ t) ∧
      Measurable[F t] (phaseRunEpoch step Smin d a s₀ t) ∧
      Measurable[F t] (phaseRunRes step Smin d a s₀ t)
  | 0 => ⟨measurable_const, measurable_const, measurable_const⟩
  | t + 1 => by
      rcases lt_or_ge t a with hlt | ha
      · have hst : phaseRunState step Smin d a s₀ (t + 1) = fun _ ↦ s₀ := by
          ext1 ω; exact phaseRunState_of_le step Smin d a s₀ hlt ω
        have hep : phaseRunEpoch step Smin d a s₀ (t + 1) = fun _ ↦ 0 := by
          ext1 ω; exact phaseRunEpoch_of_le step Smin d a s₀ hlt ω
        have hrs : phaseRunRes step Smin d a s₀ (t + 1) = fun _ ↦ 0 := by
          ext1 ω; exact phaseRunRes_of_le step Smin d a s₀ hlt ω
        rw [hst, hep, hrs]; exact ⟨measurable_const, measurable_const, measurable_const⟩
      · obtain ⟨hst_t, hep_t, hrs_t⟩ :=
          measurable_phaseRun_triple t
        have hep_t1 : Measurable[F (t + 1)] (phaseRunEpoch step Smin d a s₀ t) :=
          hep_t.mono (F.mono (Nat.le_succ t)) le_rfl
        have hrs_t1 : Measurable[F (t + 1)] (phaseRunRes step Smin d a s₀ t) :=
          hrs_t.mono (F.mono (Nat.le_succ t)) le_rfl
        have hres1 : Measurable[F (t + 1)] (phaseRunState step Smin d a s₀ (t + 1)) := by
          have heq : phaseRunState step Smin d a s₀ (t + 1) = fun ω ↦
              (step t (phaseRunEpoch step Smin d a s₀ t ω)
                (phaseRunState step Smin d a s₀ t ω) ω).1 := by
            ext1 ω; exact phaseRunState_succ_of_le step Smin d a s₀ ha ω
          rw [heq]
          exact measurable_select_nat (t - a) hep_t1
            (phaseRunEpoch_le_sub step Smin d a s₀ t) (fun e he ↦ hstep₁ t ha e he _ hst_t)
        have hres2 : Measurable[F (t + 1)] (phaseStepRes step Smin d a s₀ t) :=
          measurable_select_nat (t - a) hep_t1
            (phaseRunEpoch_le_sub step Smin d a s₀ t) (fun e he ↦ hstep₂ t ha e he _ hst_t)
        let _ : MeasurableSpace Ω := F (t + 1)
        have hsum : Measurable (fun ω ↦
            phaseRunRes step Smin d a s₀ t ω + phaseStepRes step Smin d a s₀ t ω) :=
          hrs_t1.add hres2
        have hthresh : Measurable (fun ω ↦
            8 * (d : ℝ) * phaseBudget Smin (phaseRunEpoch step Smin d a s₀ t ω)) :=
          (measurable_of_countable (fun e : ℕ ↦ 8 * (d : ℝ) * phaseBudget Smin e)).comp hep_t1
        have hcond : MeasurableSet {ω |
            8 * (d : ℝ) * phaseBudget Smin (phaseRunEpoch step Smin d a s₀ t ω) <
              phaseRunRes step Smin d a s₀ t ω + phaseStepRes step Smin d a s₀ t ω} :=
          measurableSet_lt hthresh hsum
        have hep_next : Measurable (phaseRunEpoch step Smin d a s₀ (t + 1)) := by
          have heq : phaseRunEpoch step Smin d a s₀ (t + 1) = Set.piecewise {ω |
              8 * (d : ℝ) * phaseBudget Smin (phaseRunEpoch step Smin d a s₀ t ω) <
                phaseRunRes step Smin d a s₀ t ω + phaseStepRes step Smin d a s₀ t ω}
              (fun ω ↦ phaseRunEpoch step Smin d a s₀ t ω + 1)
              (phaseRunEpoch step Smin d a s₀ t) := by
            ext1 ω; rw [phaseRunEpoch_succ_of_le step Smin d a s₀ ha ω]
            by_cases h :
                8 * (d : ℝ) * phaseBudget Smin (phaseRunEpoch step Smin d a s₀ t ω) <
                  phaseRunRes step Smin d a s₀ t ω + phaseStepRes step Smin d a s₀ t ω <;>
              simp [Set.piecewise, gt_iff_lt]
          rw [heq]
          exact Measurable.piecewise hcond ((measurable_of_countable (· + 1)).comp hep_t1) hep_t1
        have hrs_next : Measurable (phaseRunRes step Smin d a s₀ (t + 1)) := by
          have heq : phaseRunRes step Smin d a s₀ (t + 1) = Set.piecewise {ω |
              8 * (d : ℝ) * phaseBudget Smin (phaseRunEpoch step Smin d a s₀ t ω) <
                phaseRunRes step Smin d a s₀ t ω + phaseStepRes step Smin d a s₀ t ω}
              (fun _ ↦ 0)
              (fun ω ↦ phaseRunRes step Smin d a s₀ t ω + phaseStepRes step Smin d a s₀ t ω) := by
            ext1 ω; rw [phaseRunRes_succ_of_le step Smin d a s₀ ha ω]
            by_cases h :
                8 * (d : ℝ) * phaseBudget Smin (phaseRunEpoch step Smin d a s₀ t ω) <
                  phaseRunRes step Smin d a s₀ t ω + phaseStepRes step Smin d a s₀ t ω <;>
              simp [Set.piecewise, gt_iff_lt]
          rw [heq]; exact Measurable.piecewise hcond measurable_const hsum
        exact ⟨hres1, hep_next, hrs_next⟩

/-- `F t`-measurability of the algorithm state `phaseRunState` at round `t`. -/
lemma measurable_phaseRunState (t : ℕ) : Measurable[F t] (phaseRunState step Smin d a s₀ t) :=
  (measurable_phaseRun_triple F step Smin d a s₀ hstep₁ hstep₂ t).1

/-- `F t`-measurability of the active epoch index `phaseRunEpoch` at round `t`. -/
lemma measurable_phaseRunEpoch (t : ℕ) : Measurable[F t] (phaseRunEpoch step Smin d a s₀ t) :=
  (measurable_phaseRun_triple F step Smin d a s₀ hstep₁ hstep₂ t).2.1

/-- `F t`-measurability of the within-epoch accumulated residual `phaseRunRes` at round `t`. -/
lemma measurable_phaseRunRes (t : ℕ) : Measurable[F t] (phaseRunRes step Smin d a s₀ t) :=
  (measurable_phaseRun_triple F step Smin d a s₀ hstep₁ hstep₂ t).2.2

/-- `F t`-measurability of the full rollout state `phaseRun` at round `t`. -/
lemma measurable_phaseRun (t : ℕ) : Measurable[F t] (phaseRun step Smin d a s₀ t) := by
  obtain ⟨h1, h2, h3⟩ := measurable_phaseRun_triple F step Smin d a s₀ hstep₁ hstep₂ t
  let _ : MeasurableSpace Ω := F t
  have htriple : Measurable (fun ω ↦ (phaseRunState step Smin d a s₀ t ω,
      phaseRunEpoch step Smin d a s₀ t ω, phaseRunRes step Smin d a s₀ t ω)) :=
    h1.prodMk (h2.prodMk h3)
  rw [measurable_iff_comap_le, instMeasurableSpacePhaseRunState, MeasurableSpace.comap_comp]
  exact htriple.comap_le

/-- `F (t + 1)`-measurability of the step residual `phaseStepRes` at round `t ≥ a`. -/
lemma measurable_phaseStepRes_of_le {t : ℕ} (ha : a ≤ t) :
    Measurable[F (t + 1)] (phaseStepRes step Smin d a s₀ t) := by
  have hst := measurable_phaseRunState F step Smin d a s₀ hstep₁ hstep₂ t
  have hep := (measurable_phaseRunEpoch F step Smin d a s₀ hstep₁ hstep₂ t).mono
    (F.mono (Nat.le_succ t)) le_rfl
  exact measurable_select_nat (t - a) hep (phaseRunEpoch_le_sub step Smin d a s₀ t)
    (fun e he ↦ hstep₂ t ha e he _ hst)

/-- Pre-decision `F t`-measurability of `{ω | t ∈ phaseEpochRounds ... b e ω}` along an adapted
`phaseRun`. -/
lemma measurableSet_mem_phaseEpochRounds (b e t : ℕ) :
    MeasurableSet[F t] {ω | t ∈ phaseEpochRounds step Smin d a s₀ b e ω} :=
  measurableSet_mem_phaseEpochRounds_of_epoch step Smin d a s₀ b e t
    (measurable_phaseRunEpoch F step Smin d a s₀ hstep₁ hstep₂ t)

/-- `F (t + 1)`-measurability of `{ω | t ∈ phaseEpochTrigger ... b e ω}`. -/
lemma measurableSet_mem_phaseEpochTrigger (b e t : ℕ) :
    MeasurableSet[F (t + 1)] {ω | t ∈ phaseEpochTrigger step Smin d a s₀ b e ω} := by
  have h1 := F.mono (Nat.le_succ t) _
    (measurableSet_mem_phaseEpochRounds F step Smin d a s₀ hstep₁ hstep₂ b e t)
  have h2 : MeasurableSet[F (t + 1)]
      {ω | phaseRunEpoch step Smin d a s₀ (t + 1) ω = e + 1} :=
    (measurable_phaseRunEpoch F step Smin d a s₀ hstep₁ hstep₂ (t + 1))
      (MeasurableSet.singleton (e + 1))
  let _ : MeasurableSpace Ω := F (t + 1)
  have heq : {ω | t ∈ phaseEpochTrigger step Smin d a s₀ b e ω} =
      {ω | t ∈ phaseEpochRounds step Smin d a s₀ b e ω} ∩
        {ω | phaseRunEpoch step Smin d a s₀ (t + 1) ω = e + 1} := by
    ext ω; simp
  rw [heq]; exact h1.inter h2

/-- `F (t + 1)`-measurability of `{ω | t ∈ phaseEpochGoodRounds ... b e ω}`. -/
lemma measurableSet_mem_phaseEpochGoodRounds (b e t : ℕ) :
    MeasurableSet[F (t + 1)] {ω | t ∈ phaseEpochGoodRounds step Smin d a s₀ b e ω} := by
  have h1 := F.mono (Nat.le_succ t) _
    (measurableSet_mem_phaseEpochRounds F step Smin d a s₀ hstep₁ hstep₂ b e t)
  have h2 := measurableSet_mem_phaseEpochTrigger F step Smin d a s₀ hstep₁ hstep₂ b e t
  let _ : MeasurableSpace Ω := F (t + 1)
  have heq : {ω | t ∈ phaseEpochGoodRounds step Smin d a s₀ b e ω} =
      {ω | t ∈ phaseEpochRounds step Smin d a s₀ b e ω} \
        {ω | t ∈ phaseEpochTrigger step Smin d a s₀ b e ω} := by
    ext ω; simp [phaseEpochGoodRounds]
  rw [heq]; exact h1.diff h2

/-- `F b`-measurability of `phaseObsResidual` over `Finset.Ico a b`. -/
lemma measurable_phaseObsResidual (b : ℕ) :
    Measurable[F b] (phaseObsResidual step Smin d a s₀ b) := by
  let _ : MeasurableSpace Ω := F b
  rw [phaseObsResidual_def]
  refine Finset.measurable_sum (Finset.Ico a b) fun t ht ↦ ?_
  rw [Finset.mem_Ico] at ht
  exact (measurable_phaseStepRes_of_le F step Smin d a s₀ hstep₁ hstep₂ ht.1).mono
    (F.mono ht.2) le_rfl

end Measurability

/-- `F (t + 1)`-measurability of `phaseStepRes` at all rounds `t` when `step` is adapted at all
rounds. -/
lemma measurable_phaseStepRes {α Ω : Type*} [MeasurableSpace α]
    {mΩ : MeasurableSpace Ω} (F : Filtration ℕ mΩ)
    (step : ℕ → ℕ → α → Ω → (α × ℝ)) (Smin : ℝ) (d a : ℕ) (s₀ : α)
    (hstep₁ : ∀ t ≥ a, ∀ e ≤ t - a, ∀ st : Ω → α, Measurable[F t] st →
      Measurable[F (t + 1)] (fun ω ↦ (step t e (st ω) ω).1))
    (hstep₂ : ∀ t, ∀ e ≤ t - a, ∀ st : Ω → α, Measurable[F t] st →
      Measurable[F (t + 1)] (fun ω ↦ (step t e (st ω) ω).2)) (t : ℕ) :
    Measurable[F (t + 1)] (phaseStepRes step Smin d a s₀ t) := by
  have hst := measurable_phaseRunState F step Smin d a s₀ hstep₁ (fun s _ ↦ hstep₂ s) t
  have hep := (measurable_phaseRunEpoch F step Smin d a s₀ hstep₁ (fun s _ ↦ hstep₂ s) t).mono
    (F.mono (Nat.le_succ t)) le_rfl
  exact measurable_select_nat (t - a) hep (phaseRunEpoch_le_sub step Smin d a s₀ t)
    (fun e he ↦ hstep₂ t e he _ hst)

/-! ### Lemma `lem:oneshot-residual-anytime` (`app_two_point.tex:590–615`) -/

/-- **Lemma `lem:oneshot-residual-anytime` (part 1, norm form)**: for `L`-Lipschitz `f` on `dom.X`,
`y ∈ dom.shrunkSet (δ / dom.r)` with `0 < δ ≤ dom.r`, `‖m‖ ≤ L`, and `‖v‖ ≤ 1`, the one-step
estimator residual satisfies `‖tpvrGradEst d f.fn y m v δ - m‖ ≤ 2 * d * L`. -/
lemma norm_tpvrGradEst_sub_pred_le_two_mul {d : ℕ} (dom : BcoDomain d) {L β : ℝ}
    (f : SmoothConvexLoss dom.X L β) (hL : 0 ≤ L) {δ : ℝ} (hδ0 : 0 < δ) (hδr : δ ≤ dom.r)
    {y m v : EuclideanSpace ℝ (Fin d)} (hy : y ∈ dom.shrunkSet (δ / dom.r))
    (hm : ‖m‖ ≤ L) (hv : ‖v‖ ≤ 1) :
    ‖tpvrGradEst d f.fn y m v δ - m‖ ≤ 2 * (d : ℝ) * L := by
  have hx_pos : y + δ • v ∈ dom.X := dom.add_perturbation_mem_X hδ0.le hδr hy hv
  have hx_neg : y - δ • v ∈ dom.X := by
    rw [sub_eq_add_neg, ← smul_neg]
    exact dom.add_perturbation_mem_X hδ0.le hδr hy (by simpa using hv)
  have hdiff_pts : ‖(y + δ • v) - (y - δ • v)‖ ≤ 2 * δ := by
    rw [show (y + δ • v) - (y - δ • v) = (2 * δ) • v by module, norm_smul,
      Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) hv
  have hf_diff : |f.fn (y + δ • v) - f.fn (y - δ • v)| ≤ 2 * L * δ := by
    calc |f.fn (y + δ • v) - f.fn (y - δ • v)|
        ≤ L * ‖(y + δ • v) - (y - δ • v)‖ := f.abs_sub_le_of_mem hL hx_pos hx_neg
      _ ≤ L * (2 * δ) := mul_le_mul_of_nonneg_left hdiff_pts hL
      _ = 2 * L * δ := by ring
  have hinner : |2 * δ * ⟪m, v⟫_ℝ| ≤ 2 * L * δ := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have hmv : |⟪m, v⟫_ℝ| ≤ L :=
      (abs_real_inner_le_norm m v).trans
        ((mul_le_mul hm hv (norm_nonneg _) hL).trans_eq (mul_one L))
    nlinarith
  have hΔ : |centeredDiff f.fn y m v δ| ≤ 4 * L * δ := by
    have hceq : centeredDiff f.fn y m v δ =
        (f.fn (y + δ • v) - f.fn (y - δ • v)) - 2 * δ * ⟪m, v⟫_ℝ := by rfl
    rw [hceq]
    exact (abs_sub _ _).trans ((add_le_add hf_diff hinner).trans_eq (by ring))
  have hsub : tpvrGradEst d f.fn y m v δ - m =
      ((d : ℝ) / (2 * δ) * centeredDiff f.fn y m v δ) • v := by
    change (m + ((d : ℝ) / (2 * δ) * centeredDiff f.fn y m v δ) • v) - m = _; abel
  rw [hsub, norm_smul, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (div_nonneg (Nat.cast_nonneg d) (by positivity))]
  have hcoef : ((d : ℝ) / (2 * δ)) * |centeredDiff f.fn y m v δ| ≤ 2 * (d : ℝ) * L := by
    calc ((d : ℝ) / (2 * δ)) * |centeredDiff f.fn y m v δ|
        ≤ ((d : ℝ) / (2 * δ)) * (4 * L * δ) :=
          mul_le_mul_of_nonneg_left hΔ (div_nonneg (Nat.cast_nonneg d) (by positivity))
      _ = 2 * (d : ℝ) * L := by field_simp [hδ0.ne']; ring
  exact (mul_le_of_le_one_right (by positivity) hv).trans hcoef

/-- **Lemma `lem:oneshot-residual-anytime` (part 1, squared-norm form)**:
`‖tpvrGradEst d f.fn y m v δ - m‖ ^ 2 ≤ 4 * d ^ 2 * L ^ 2`. -/
lemma norm_tpvrGradEst_sub_pred_sq_le {d : ℕ} (dom : BcoDomain d) {L β : ℝ}
    (f : SmoothConvexLoss dom.X L β) (hL : 0 ≤ L) {δ : ℝ} (hδ0 : 0 < δ) (hδr : δ ≤ dom.r)
    {y m v : EuclideanSpace ℝ (Fin d)} (hy : y ∈ dom.shrunkSet (δ / dom.r))
    (hm : ‖m‖ ≤ L) (hv : ‖v‖ ≤ 1) :
    ‖tpvrGradEst d f.fn y m v δ - m‖ ^ 2 ≤ 4 * (d : ℝ) ^ 2 * L ^ 2 :=
  (pow_le_pow_left₀ (norm_nonneg _)
    (norm_tpvrGradEst_sub_pred_le_two_mul dom f hL hδ0 hδr hy hm hv) 2).trans_eq (by ring)

/-- **Lemma `lem:oneshot-residual-anytime` (part 3)**: the accumulated residual on the good prefix
`J_e^\circ` is at most `8 * d * phaseBudget Smin e`. -/
lemma phaseEpochGoodRounds_sum_le {α Ω : Type*} (step : ℕ → ℕ → α → Ω → (α × ℝ))
    {Smin : ℝ} (hS : 0 ≤ Smin) (d a : ℕ) (s₀ : α) (b e : ℕ) {ω : Ω}
    (hres : ∀ t ∈ Finset.Ico a b, 0 ≤ phaseStepRes step Smin d a s₀ t ω) :
    ∑ t ∈ phaseEpochGoodRounds step Smin d a s₀ b e ω, phaseStepRes step Smin d a s₀ t ω ≤
      8 * (d : ℝ) * phaseBudget Smin e := by
  rcases lt_or_ge b a with hba | hab
  · have hemp : phaseEpochGoodRounds step Smin d a s₀ b e ω = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.2 fun t ht ↦ ?_
      have ht' := Finset.mem_Ico.1
        ((phaseEpochRounds_subset_Ico step Smin d a s₀ b e ω)
          ((phaseEpochGoodRounds_subset step Smin d a s₀ b e ω) ht))
      omega
    rw [hemp, Finset.sum_empty]
    exact mul_nonneg (by positivity) (phaseBudget_nonneg hS e)
  · obtain ⟨lo, hi, _, hlohi, hhib, hIco⟩ :=
      exists_Ico_eq_phaseEpochGoodRounds step Smin d a s₀ hab e ω
    rw [hIco]
    rcases hlohi.eq_or_lt with rfl | hlt
    · simp only [Finset.Ico_self, Finset.sum_empty]
      exact mul_nonneg (by positivity) (phaseBudget_nonneg hS e)
    · have htele : ∀ s, lo ≤ s → s ≤ hi →
          ∑ t ∈ Finset.Ico lo s, phaseStepRes step Smin d a s₀ t ω =
            phaseRunRes step Smin d a s₀ s ω - phaseRunRes step Smin d a s₀ lo ω := by
        intro s hlos hshi
        induction s, hlos using Nat.le_induction with
        | base => simp
        | succ s hlos ih =>
            have hs_mem : s ∈ phaseEpochGoodRounds step Smin d a s₀ b e ω := by
              rw [hIco, Finset.mem_Ico]; exact ⟨hlos, hshi⟩
            have hstep := (phaseRunRes_succ_of_mem_goodRounds step Smin d a s₀ hs_mem).1
            rw [Finset.sum_Ico_succ_top hlos, ih (Nat.le_of_succ_le hshi), hstep]; ring
      rw [htele hi hlohi le_rfl]
      have hlo_nn : 0 ≤ phaseRunRes step Smin d a s₀ lo ω :=
        phaseRunRes_nonneg_of_le step Smin d a s₀ fun t ht ↦
          hres t (Finset.Ico_subset_Ico_right (hlohi.trans hhib) ht)
      have hlast_mem : hi - 1 ∈ phaseEpochGoodRounds step Smin d a s₀ b e ω := by
        rw [hIco, Finset.mem_Ico]; omega
      obtain ⟨heq, hbd⟩ := phaseRunRes_succ_of_mem_goodRounds step Smin d a s₀ hlast_mem
      rw [Nat.sub_add_cancel (by omega : 1 ≤ hi)] at heq; linarith

/-- **Lemma `lem:oneshot-residual-anytime` (part 4, general per-round bound `B`)**: if each step
residual on `Finset.Ico a b` lies in `[0, B]`, the full epoch residual over `J_e` is at most
`8 * d * phaseBudget Smin e + B`. -/
lemma phaseEpochRounds_sum_le {α Ω : Type*} (step : ℕ → ℕ → α → Ω → (α × ℝ))
    {Smin B : ℝ} (hS : 0 ≤ Smin) (hB0 : 0 ≤ B) (d a : ℕ) (s₀ : α) (b e : ℕ) {ω : Ω}
    (hres0 : ∀ t ∈ Finset.Ico a b, 0 ≤ phaseStepRes step Smin d a s₀ t ω)
    (hresB : ∀ t ∈ Finset.Ico a b, phaseStepRes step Smin d a s₀ t ω ≤ B) :
    ∑ t ∈ phaseEpochRounds step Smin d a s₀ b e ω, phaseStepRes step Smin d a s₀ t ω ≤
      8 * (d : ℝ) * phaseBudget Smin e + B := by
  rw [← phaseEpochGoodRounds_union_trigger step Smin d a s₀ b e ω,
    Finset.sum_union (disjoint_phaseEpochGoodRounds_trigger step Smin d a s₀ b e ω)]
  have hgood := phaseEpochGoodRounds_sum_le step hS d a s₀ b e hres0
  have htrig : ∑ t ∈ phaseEpochTrigger step Smin d a s₀ b e ω,
      phaseStepRes step Smin d a s₀ t ω ≤ B := by
    calc ∑ t ∈ phaseEpochTrigger step Smin d a s₀ b e ω, phaseStepRes step Smin d a s₀ t ω
        ≤ ∑ _ ∈ phaseEpochTrigger step Smin d a s₀ b e ω, B :=
          Finset.sum_le_sum fun t ht ↦ hresB t
            (phaseEpochRounds_subset_Ico step Smin d a s₀ b e ω
              (phaseEpochTrigger_subset step Smin d a s₀ b e ω ht))
      _ = ((phaseEpochTrigger step Smin d a s₀ b e ω).card : ℝ) * B := by simp
      _ ≤ 1 * B := mul_le_mul_of_nonneg_right
          (by exact_mod_cast phaseEpochTrigger_card_le step Smin d a s₀ b e ω) hB0
      _ = B := one_mul B
  linarith

/-! ### Lemmas `lem:sum-epochs-in-phase`, `lem:finalS-phase`, and Epoch-Count Cap -/

private lemma sum_sqrt_two_pow_le (E : ℕ) :
    ∑ e ∈ Finset.range (E + 1), Real.sqrt ((2 : ℝ) ^ e) ≤
      (2 + Real.sqrt 2) * Real.sqrt ((2 : ℝ) ^ E) := by
  induction E with
  | zero =>
      simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, Real.sqrt_one, mul_one]
      linarith [Real.sqrt_nonneg 2]
  | succ E ih =>
      rw [Finset.sum_range_succ]
      have hpow : Real.sqrt ((2 : ℝ) ^ (E + 1)) = Real.sqrt 2 * Real.sqrt ((2 : ℝ) ^ E) := by
        rw [pow_succ', Real.sqrt_mul zero_le_two]
      have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
      calc ∑ e ∈ Finset.range (E + 1), Real.sqrt ((2 : ℝ) ^ e) + Real.sqrt ((2 : ℝ) ^ (E + 1))
          ≤ (2 + Real.sqrt 2) * Real.sqrt ((2 : ℝ) ^ E) +
              Real.sqrt 2 * Real.sqrt ((2 : ℝ) ^ E) := by linarith [ih, hpow]
        _ = (2 + Real.sqrt 2) * (Real.sqrt 2 * Real.sqrt ((2 : ℝ) ^ E)) := by
            nlinarith [Real.sqrt_nonneg ((2 : ℝ) ^ E), hsq2]
        _ = (2 + Real.sqrt 2) * Real.sqrt ((2 : ℝ) ^ (E + 1)) := by rw [hpow]

/-- **Lemma `lem:sum-epochs-in-phase` (square-root sum)**: for `0 ≤ Smin`,
`∑_{e=0}^E √(phaseBudget Smin e) ≤ 4 √(phaseBudget Smin E)`. -/
lemma sum_sqrt_phaseBudget_le {Smin : ℝ} (hS : 0 ≤ Smin) (E : ℕ) :
    ∑ e ∈ Finset.range (E + 1), Real.sqrt (phaseBudget Smin e) ≤
      4 * Real.sqrt (phaseBudget Smin E) := by
  have hrew : ∀ e, Real.sqrt (phaseBudget Smin e) = Real.sqrt Smin * Real.sqrt ((2 : ℝ) ^ e) :=
    fun e ↦ Real.sqrt_mul hS ((2 : ℝ) ^ e)
  simp_rw [hrew, ← Finset.mul_sum]
  have hsqrt2_le : Real.sqrt 2 ≤ 2 := by
    rw [← Real.sqrt_sq zero_le_two]; exact Real.sqrt_le_sqrt (by norm_num)
  have h1 := mul_le_mul_of_nonneg_left (sum_sqrt_two_pow_le E) (Real.sqrt_nonneg Smin)
  have h3 : (2 + Real.sqrt 2) * Real.sqrt ((2 : ℝ) ^ E) ≤ 4 * Real.sqrt ((2 : ℝ) ^ E) :=
    mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
  exact h1.trans (by nlinarith [Real.sqrt_nonneg Smin])

private lemma sum_inv_sqrt_two_pow_eq (E : ℕ) :
    ∑ e ∈ Finset.range (E + 1), (1 / Real.sqrt 2) ^ e =
      (2 + Real.sqrt 2) - (1 + Real.sqrt 2) * (1 / Real.sqrt 2) ^ E := by
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
  have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 zero_lt_two).ne'
  induction E with
  | zero => simp; ring
  | succ E ih =>
      rw [Finset.sum_range_succ, ih, pow_succ']
      have halg : (1 + Real.sqrt 2) - 1 / Real.sqrt 2 =
          (1 + Real.sqrt 2) * (1 / Real.sqrt 2) := by
        field_simp [hs2_ne]; nlinarith [hsq2]
      calc (2 + Real.sqrt 2) - (1 + Real.sqrt 2) * (1 / Real.sqrt 2) ^ E +
              (1 / Real.sqrt 2) * (1 / Real.sqrt 2) ^ E
          = (2 + Real.sqrt 2) - ((1 + Real.sqrt 2) - 1 / Real.sqrt 2) * (1 / Real.sqrt 2) ^ E := by
            ring
        _ = (2 + Real.sqrt 2) -
              (1 + Real.sqrt 2) * ((1 / Real.sqrt 2) * (1 / Real.sqrt 2) ^ E) := by
            rw [halg]; ring

/-- **Lemma `lem:sum-epochs-in-phase` (inverse square-root sum)**: for `0 < Smin`,
`∑_{e=0}^E 1 / √(phaseBudget Smin e) ≤ 4 / √Smin`. -/
lemma sum_inv_sqrt_phaseBudget_le {Smin : ℝ} (hS : 0 < Smin) (E : ℕ) :
    ∑ e ∈ Finset.range (E + 1), 1 / Real.sqrt (phaseBudget Smin e) ≤
      4 / Real.sqrt Smin := by
  have hpow_sqrt : ∀ e : ℕ, Real.sqrt ((2 : ℝ) ^ e) = (Real.sqrt 2) ^ e := fun e ↦ by
    induction e with
    | zero => simp
    | succ e ih => rw [pow_succ', Real.sqrt_mul zero_le_two, ih, pow_succ']
  have hrew : ∀ e, 1 / Real.sqrt (phaseBudget Smin e) =
      (1 / Real.sqrt Smin) * (1 / Real.sqrt 2) ^ e := fun e ↦ by
    rw [phaseBudget_apply, Real.sqrt_mul hS.le, hpow_sqrt e, one_div_pow, ← one_div_mul_one_div]
  simp_rw [hrew, ← Finset.mul_sum]
  have hsqrt2_le : Real.sqrt 2 ≤ 2 := by
    rw [← Real.sqrt_sq zero_le_two]; exact Real.sqrt_le_sqrt (by norm_num)
  have hsum_le : ∑ e ∈ Finset.range (E + 1), (1 / Real.sqrt 2) ^ e ≤ 4 := by
    rw [sum_inv_sqrt_two_pow_eq E]
    have hnn : 0 ≤ (1 + Real.sqrt 2) * (1 / Real.sqrt 2) ^ E := by positivity
    linarith
  calc (1 / Real.sqrt Smin) * ∑ e ∈ Finset.range (E + 1), (1 / Real.sqrt 2) ^ e
      ≤ (1 / Real.sqrt Smin) * 4 := mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = 4 / Real.sqrt Smin := by ring

/-- **Lemma `lem:finalS-phase`**: the final sensitivity budget `phaseBudget Smin E` in a phase
`Finset.Ico a b` is bounded by `Smin + phaseObsResidual / (8 * d)`. -/
lemma phaseBudget_lastEpoch_le {α Ω : Type*} (step : ℕ → ℕ → α → Ω → (α × ℝ))
    (Smin : ℝ) {d : ℕ} (hd : 1 ≤ d) (a : ℕ) (s₀ : α) (b : ℕ) {ω : Ω}
    (hres : ∀ t ∈ Finset.Ico a b, 0 ≤ phaseStepRes step Smin d a s₀ t ω) :
    phaseBudget Smin (phaseLastEpoch step Smin d a s₀ b ω) ≤
      Smin + phaseObsResidual step Smin d a s₀ b ω / (8 * (d : ℝ)) := by
  let E := phaseLastEpoch step Smin d a s₀ b ω
  have hd_pos : (0 : ℝ) < 8 * (d : ℝ) := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    positivity
  have hsum_lt : ∑ e ∈ Finset.range E, 8 * (d : ℝ) * phaseBudget Smin e ≤
      ∑ e ∈ Finset.range E,
        ∑ t ∈ phaseEpochRounds step Smin d a s₀ b e ω, phaseStepRes step Smin d a s₀ t ω :=
    Finset.sum_le_sum fun e he ↦
      (epochRounds_sum_gt_of_lt_lastEpoch step Smin d a s₀ ω (Finset.mem_range.1 he)).le
  have hsub : (Finset.range E).biUnion (fun e ↦ phaseEpochRounds step Smin d a s₀ b e ω) ⊆
      Finset.Ico a b :=
    Finset.biUnion_subset.2 fun e _ ↦ phaseEpochRounds_subset_Ico step Smin d a s₀ b e ω
  have hsum_obs : ∑ e ∈ Finset.range E,
      ∑ t ∈ phaseEpochRounds step Smin d a s₀ b e ω, phaseStepRes step Smin d a s₀ t ω ≤
      phaseObsResidual step Smin d a s₀ b ω := by
    rw [← Finset.sum_biUnion
      ((phaseEpochRounds_pairwiseDisjoint step Smin d a s₀ b ω).subset (Set.subset_univ _)),
      phaseObsResidual_eq]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun t ht _ ↦ hres t ht
  have htele : ∑ e ∈ Finset.range E, 8 * (d : ℝ) * phaseBudget Smin e =
      8 * (d : ℝ) * (phaseBudget Smin E - Smin) := by
    rw [← Finset.mul_sum, sum_phaseBudget_range]
  have hcomb : 8 * (d : ℝ) * (phaseBudget Smin E - Smin) ≤
      phaseObsResidual step Smin d a s₀ b ω := by linarith
  rw [← le_div_iff₀' hd_pos] at hcomb; linarith

/-- Deterministic epoch-count cap: when `b - a ≤ H`, `1 ≤ d`, `1 ≤ H`, `0 < Smin`, `L ^ 2 ≤ Smin`,
and `0 ≤ r_t ≤ 4 * d ^ 2 * L ^ 2` on `Finset.Ico a b`, the final epoch index satisfies
`phaseLastEpoch ... b ω < Nat.clog 2 (d * H + 2)`. -/
lemma phaseLastEpoch_lt_bound {α Ω : Type*} (step : ℕ → ℕ → α → Ω → (α × ℝ))
    {Smin L : ℝ} (hS0 : 0 < Smin) (hSL : L ^ 2 ≤ Smin) {d H : ℕ} (hd : 1 ≤ d) (hH : 1 ≤ H)
    (a : ℕ) (s₀ : α) {b : ℕ} (hbH : b - a ≤ H) {ω : Ω}
    (hres0 : ∀ t ∈ Finset.Ico a b, 0 ≤ phaseStepRes step Smin d a s₀ t ω)
    (hresB : ∀ t ∈ Finset.Ico a b, phaseStepRes step Smin d a s₀ t ω ≤ 4 * (d : ℝ) ^ 2 * L ^ 2) :
    phaseLastEpoch step Smin d a s₀ b ω < Nat.clog 2 (d * H + 2) := by
  let E := phaseLastEpoch step Smin d a s₀ b ω
  rw [Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)]
  have hbud := phaseBudget_lastEpoch_le step Smin hd a s₀ b hres0
  have hobs_le : phaseObsResidual step Smin d a s₀ b ω ≤ 4 * (d : ℝ) ^ 2 * Smin * H := by
    rw [phaseObsResidual_eq]
    calc ∑ t ∈ Finset.Ico a b, phaseStepRes step Smin d a s₀ t ω
        ≤ ∑ _ ∈ Finset.Ico a b, (4 * (d : ℝ) ^ 2 * L ^ 2) := Finset.sum_le_sum hresB
      _ = ((b - a : ℕ) : ℝ) * (4 * (d : ℝ) ^ 2 * L ^ 2) := by simp
      _ ≤ (H : ℝ) * (4 * (d : ℝ) ^ 2 * Smin) :=
          mul_le_mul (by exact_mod_cast hbH) (mul_le_mul_of_nonneg_left hSL (by positivity))
            (by positivity) (by positivity)
      _ = 4 * (d : ℝ) ^ 2 * Smin * H := by ring
  have hd_ne : (d : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    positivity
  have hdiv : phaseObsResidual step Smin d a s₀ b ω / (8 * (d : ℝ)) ≤
      Smin * ((d : ℝ) * H / 2) := by
    calc phaseObsResidual step Smin d a s₀ b ω / (8 * (d : ℝ))
        ≤ (4 * (d : ℝ) ^ 2 * Smin * H) / (8 * (d : ℝ)) :=
          div_le_div_of_nonneg_right hobs_le (by positivity)
      _ = Smin * ((d : ℝ) * H / 2) := by field_simp [hd_ne]; ring
  have hpow_real : (2 : ℝ) ^ E ≤ 1 + (d : ℝ) * H / 2 := by
    have hmul : Smin * (2 : ℝ) ^ E ≤ Smin * (1 + (d : ℝ) * H / 2) := by
      rw [← phaseBudget_apply]; linarith
    exact le_of_mul_le_mul_left hmul hS0
  have hdH_pos : (1 : ℝ) ≤ (d : ℝ) * H := by
    have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hH' : (1 : ℝ) ≤ H := by exact_mod_cast hH
    nlinarith
  have hlt_real : ((2 ^ E : ℕ) : ℝ) < ((d * H + 2 : ℕ) : ℝ) := by push_cast; linarith
  exact_mod_cast hlt_real

/-- Real-logarithm upper bound on `Nat.clog 2 (d * H + 2)` for `1 ≤ d` and `1 ≤ H`. -/
lemma clog_mul_add_two_le_log {d H : ℕ} (hd : 1 ≤ d) (hH : 1 ≤ H) :
    (Nat.clog 2 (d * H + 2) : ℝ) ≤ Real.log (2 * (d : ℝ) * H) / Real.log 2 + 2 := by
  let m := Nat.clog 2 (d * H + 2)
  have hm_pos : 1 ≤ m := by
    rw [Nat.one_le_iff_ne_zero]; intro h0
    have h := Nat.le_pow_clog (by decide : 1 < 2) (d * H + 2)
    rw [show Nat.clog 2 (d * H + 2) = 0 from h0, pow_zero] at h; omega
  have hpow_lt : 2 ^ (m - 1) < d * H + 2 :=
    (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).1 (Nat.sub_lt hm_pos zero_lt_one)
  have hdH : 1 ≤ d * H := Nat.mul_le_mul hd hH
  have hpow_le : 2 ^ (m - 1) ≤ 2 * d * H := by
    have h1 : 2 ^ (m - 1) ≤ d * H + 1 := Nat.lt_succ_iff.1 hpow_lt
    have h2 : d * H + 1 ≤ 2 * (d * H) := by omega
    nlinarith
  have hpow_real : (2 : ℝ) ^ (m - 1) ≤ 2 * (d : ℝ) * H := by exact_mod_cast hpow_le
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hpos : 0 < 2 * (d : ℝ) * H := by
    have : (1 : ℝ) ≤ d * H := by exact_mod_cast hdH
    linarith
  have hlog := Real.log_le_log (by positivity) hpow_real
  rw [Real.log_pow] at hlog
  have hdiv := (le_div_iff₀ hlog2).2 hlog
  rw [Nat.cast_sub hm_pos, Nat.cast_one] at hdiv; linarith

/-- Real-logarithm upper bound `((phaseLastEpoch ... b ω + 1 : ℕ) : ℝ) ≤ log₂(2 d H) + 2` on the
number of active epochs in a phase. -/
lemma phaseLastEpoch_add_one_le_log {α Ω : Type*} (step : ℕ → ℕ → α → Ω → (α × ℝ))
    {Smin L : ℝ} (hS0 : 0 < Smin) (hSL : L ^ 2 ≤ Smin) {d H : ℕ} (hd : 1 ≤ d) (hH : 1 ≤ H)
    (a : ℕ) (s₀ : α) {b : ℕ} (hbH : b - a ≤ H) {ω : Ω}
    (hres0 : ∀ t ∈ Finset.Ico a b, 0 ≤ phaseStepRes step Smin d a s₀ t ω)
    (hresB : ∀ t ∈ Finset.Ico a b, phaseStepRes step Smin d a s₀ t ω ≤ 4 * (d : ℝ) ^ 2 * L ^ 2) :
    ((phaseLastEpoch step Smin d a s₀ b ω + 1 : ℕ) : ℝ) ≤
      Real.log (2 * (d : ℝ) * H) / Real.log 2 + 2 := by
  have hlt := phaseLastEpoch_lt_bound step hS0 hSL hd hH a s₀ hbH hres0 hresB
  have hle : ((phaseLastEpoch step Smin d a s₀ b ω + 1 : ℕ) : ℝ) ≤
      (Nat.clog 2 (d * H + 2) : ℝ) := by exact_mod_cast hlt
  exact hle.trans (clog_mul_add_two_le_log hd hH)

end PhaseRollout

end Papers.arxiv_2605_22191

end
