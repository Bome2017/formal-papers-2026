module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yishay Polatov, Oron Sabag, "Regret-Optimal
   Control for Finite-State Systems", arXiv:2604.23760, https://arxiv.org/abs/2604.23760.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Prod

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Problem Setup, Policy Hierarchies, and Pathwise Regret Decompositions

This module formalizes the mathematical setup, infinite-horizon and finite-horizon policy classes,
worst-case pathwise dynamic regret objectives, delayed-benchmark-tracking policy classes, and
pathwise return-difference decompositions for disturbance-driven finite-state control systems under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2604_23760.DistDrivenSystem`: disturbance-driven system (`step`, `reward`) with
  open-loop trajectories `rawStateTraj`, stage rewards `rawStageReward`, uniform bound
  `rewardBound`, and discounted returns `rawDiscountedReturn`.
* `Papers.arxiv_2604_23760.Policy`, `Papers.arxiv_2604_23760.IsLookaheadPolicy`,
  `Papers.arxiv_2604_23760.lookaheadPolicies`, `Papers.arxiv_2604_23760.causalPolicies`,
  `Papers.arxiv_2604_23760.LookaheadRule`, `Papers.arxiv_2604_23760.lookaheadRuleEquiv`:
  infinite-horizon policies, nested $k$-lookahead classes $\Pi_{\mathrm{C}} = \Pi_0 \subseteq
  \Pi_1 \subseteq \cdots$, and finite-window decision-rule equivalence.
* `Papers.arxiv_2604_23760.DistDrivenSystem.pathRegret`,
  `Papers.arxiv_2604_23760.DistDrivenSystem.worstLookaheadRegret`,
  `Papers.arxiv_2604_23760.DistDrivenSystem.optimalRegret`: infinite-horizon pathwise regret,
  non-negativity, and open-loop hindsight equivalence.
* `Papers.arxiv_2604_23760.FinitePolicy`, `Papers.arxiv_2604_23760.finiteLookaheadPolicies`,
  `Papers.arxiv_2604_23760.finiteCausalPolicies`,
  `Papers.arxiv_2604_23760.DistDrivenSystem.finiteOptimalRegret`: finite-horizon counterparts
  and infinite-to-finite horizon restriction bridge.
* `Papers.arxiv_2604_23760.TrackingPolicy`, `Papers.arxiv_2604_23760.FiniteTrackingPolicy`,
  `Papers.arxiv_2604_23760.DistDrivenSystem.optimalTrackingRegret`,
  `Papers.arxiv_2604_23760.DistDrivenSystem.finiteOptimalTrackingRegret`: delayed-benchmark
  tracking policy classes, causal embeddings, hindsight equivalences, and regret comparison bounds.
* `Papers.arxiv_2604_23760.TrackingState`, `Papers.arxiv_2604_23760.headDisturbance`,
  `Papers.arxiv_2604_23760.shiftBuffer`,
  `Papers.arxiv_2604_23760.DistDrivenSystem.trackingStep`,
  `Papers.arxiv_2604_23760.DistDrivenSystem.alignedRegret`,
  `Papers.arxiv_2604_23760.DistDrivenSystem.rawDiscountedReturn_sub_eq_prefix_add_aligned`,
  `Papers.arxiv_2604_23760.DistDrivenSystem.rawFiniteReturn_sub_eq_aligned_add_tail_sub_prefix`:
  tracking DP state space $\mathcal{X} = \mathcal{S} \times \mathcal{S} \times \mathcal{W}^k$,
  transition $F$, aligned stage regret $\rho$, and pathwise return-difference decompositions.

## Source correspondence

* Section II-B ((2)–(7)): `DistDrivenSystem`,
  `rawStateTraj`, `rawStageReward`, `rewardBound`, `rawDiscountedReturn`, `Policy`, `stateTraj`,
  `stageReward`, `discountedReturn`, `rawFiniteReturn`, `finiteReturn`.
* Section II-C ((8)–(11)): `IsLookaheadPolicy`,
  `lookaheadPolicies`, `causalPolicies`, `LookaheadRule`, `lookaheadRuleEquiv`, `pathRegret`,
  `worstLookaheadRegret`, `worstLookaheadRegret_nonneg`, `optimalRegret`, `finitePathRegret`,
  `finiteWorstLookaheadRegret`, `finiteOptimalRegret`.
* Section III ((12)–(14)) and Section V ((25), (28)): `TrackingState`,
  `headDisturbance`, `shiftBuffer`, `trackingStep`, `alignedRegret`, `trackingTraj`,
  `trackingTraj_eq`, `rawDiscountedReturn_sub_eq_prefix_add_aligned`, `finiteTrackingStateAt`,
  `rawFiniteReturn_sub_eq_aligned_add_tail_sub_prefix`.
-/

public section

namespace Papers.arxiv_2604_23760

/-! ### 1. Disturbance-driven dynamical systems and open-loop returns -/

/-- A time-invariant disturbance-driven dynamical system on state space `S`, action space `A`, and
exogenous disturbance space `W`. -/
@[ext] structure DistDrivenSystem (S A W : Type*) where
  /-- Deterministic state-transition map sending `(s, a, w)` to the next state. -/
  step : S → A → W → S
  /-- Time-invariant immediate reward map sending `(s, a, w)` to a real stage reward. -/
  reward : S → A → W → ℝ

namespace DistDrivenSystem
section RawInfinite
variable {S A W : Type*}

/-- Infinite-horizon state trajectory from `s₀` under open-loop actions `aSeq` and `w`. -/
def rawStateTraj (sys : DistDrivenSystem S A W) (s₀ : S) (aSeq : ℕ → A) (w : ℕ → W) : ℕ → S
  | 0 => s₀
  | t + 1 => sys.step (sys.rawStateTraj s₀ aSeq w t) (aSeq t) (w t)
@[simp] lemma rawStateTraj_zero (sys : DistDrivenSystem S A W) (s₀ : S) (aSeq : ℕ → A)
    (w : ℕ → W) : sys.rawStateTraj s₀ aSeq w 0 = s₀ := by rfl
@[simp] lemma rawStateTraj_succ (sys : DistDrivenSystem S A W) (s₀ : S) (aSeq : ℕ → A)
    (w : ℕ → W) (t : ℕ) : sys.rawStateTraj s₀ aSeq w (t + 1) =
      sys.step (sys.rawStateTraj s₀ aSeq w t) (aSeq t) (w t) := by rfl

/-- The state at stage `t` depends only on action and disturbance prefixes strictly before `t`. -/
lemma rawStateTraj_congr (sys : DistDrivenSystem S A W) {s₀ : S} {aSeq aSeq' : ℕ → A}
    {w w' : ℕ → W} {t : ℕ} (h : ∀ i < t, aSeq i = aSeq' i ∧ w i = w' i) :
    sys.rawStateTraj s₀ aSeq w t = sys.rawStateTraj s₀ aSeq' w' t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    obtain ⟨ha, hw⟩ := h t (Nat.lt_succ_self t)
    simp [ih fun i hi ↦ h i (Nat.lt_succ_of_lt hi), ha, hw]

/-- Stage reward realized at time `t` along the open-loop trajectory driven by `aSeq` and `w`. -/
def rawStageReward (sys : DistDrivenSystem S A W) (s₀ : S) (aSeq : ℕ → A) (w : ℕ → W) (t : ℕ) :
    ℝ := sys.reward (sys.rawStateTraj s₀ aSeq w t) (aSeq t) (w t)
lemma rawStageReward_def (sys : DistDrivenSystem S A W) (s₀ : S) (aSeq : ℕ → A) (w : ℕ → W)
    (t : ℕ) : sys.rawStageReward s₀ aSeq w t =
      sys.reward (sys.rawStateTraj s₀ aSeq w t) (aSeq t) (w t) := by rfl
@[simp] lemma rawStageReward_zero (sys : DistDrivenSystem S A W) (s₀ : S) (aSeq : ℕ → A)
    (w : ℕ → W) : sys.rawStageReward s₀ aSeq w 0 = sys.reward s₀ (aSeq 0) (w 0) := by rfl
lemma rawStageReward_congr (sys : DistDrivenSystem S A W) {s₀ : S} {aSeq aSeq' : ℕ → A}
    {w w' : ℕ → W} {t : ℕ} (h : ∀ i ≤ t, aSeq i = aSeq' i ∧ w i = w' i) :
    sys.rawStageReward s₀ aSeq w t = sys.rawStageReward s₀ aSeq' w' t := by
  obtain ⟨ha, hw⟩ := h t (le_refl t)
  simp [rawStageReward, sys.rawStateTraj_congr fun i hi ↦ h i (Nat.le_of_lt hi), ha, hw]

/-- Infinite-horizon $\gamma$-discounted return from `s₀` under open-loop `aSeq` and `w`. -/
noncomputable def rawDiscountedReturn (sys : DistDrivenSystem S A W) (γ : ℝ) (s₀ : S)
    (aSeq : ℕ → A) (w : ℕ → W) : ℝ := ∑' t, γ ^ t * sys.rawStageReward s₀ aSeq w t
lemma rawDiscountedReturn_def (sys : DistDrivenSystem S A W) (γ : ℝ) (s₀ : S) (aSeq : ℕ → A)
    (w : ℕ → W) :
    sys.rawDiscountedReturn γ s₀ aSeq w = ∑' t, γ ^ t * sys.rawStageReward s₀ aSeq w t := by rfl

/-- Uniform upper bound $R_{\max} \ge 0$ on absolute stage rewards across finite alphabets. -/
noncomputable def rewardBound [Fintype S] [Fintype A] [Fintype W]
    (sys : DistDrivenSystem S A W) : ℝ :=
  ↑((Finset.univ : Finset (S × A × W)).sup fun p ↦ ‖sys.reward p.1 p.2.1 p.2.2‖₊)
lemma rewardBound_def [Fintype S] [Fintype A] [Fintype W] (sys : DistDrivenSystem S A W) :
    sys.rewardBound =
      ↑((Finset.univ : Finset (S × A × W)).sup fun p ↦ ‖sys.reward p.1 p.2.1 p.2.2‖₊) := by rfl
lemma rewardBound_nonneg [Fintype S] [Fintype A] [Fintype W] (sys : DistDrivenSystem S A W) :
    0 ≤ sys.rewardBound := NNReal.coe_nonneg _
lemma abs_reward_le_rewardBound [Fintype S] [Fintype A] [Fintype W]
    (sys : DistDrivenSystem S A W) (s : S) (a : A) (w : W) :
    |sys.reward s a w| ≤ sys.rewardBound := by
  rw [← Real.norm_eq_abs, ← coe_nnNorm, rewardBound, NNReal.coe_le_coe]
  exact Finset.le_sup (f := fun p : S × A × W ↦ ‖sys.reward p.1 p.2.1 p.2.2‖₊)
    (Finset.mem_univ (s, a, w))
lemma abs_rawStageReward_le_rewardBound [Fintype S] [Fintype A] [Fintype W]
    (sys : DistDrivenSystem S A W) (s₀ : S) (aSeq : ℕ → A) (w : ℕ → W) (t : ℕ) :
    |sys.rawStageReward s₀ aSeq w t| ≤ sys.rewardBound := sys.abs_reward_le_rewardBound _ _ _

/-- For $|\gamma| < 1$ on finite spaces, the discounted stage-reward series is summable. -/
theorem summable_discounted_rawStageReward [Finite S] [Finite A] [Finite W]
    (sys : DistDrivenSystem S A W) {γ : ℝ} (hγ : |γ| < 1) (s₀ : S) (aSeq : ℕ → A) (w : ℕ → W) :
    Summable (fun t : ℕ ↦ γ ^ t * sys.rawStageReward s₀ aSeq w t) := by
  cases nonempty_fintype S; cases nonempty_fintype A; cases nonempty_fintype W
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (abs_nonneg γ) hγ).mul_left sys.rewardBound) fun t ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right (sys.abs_rawStageReward_le_rewardBound s₀ aSeq w t)
    (pow_nonneg (abs_nonneg γ) t)

/-- For $|\gamma| < 1$ on finite alphabets, `|rawDiscountedReturn| ≤ rewardBound / (1 - |γ|)`. -/
theorem abs_rawDiscountedReturn_le [Fintype S] [Fintype A] [Fintype W]
    (sys : DistDrivenSystem S A W) {γ : ℝ} (hγ : |γ| < 1) (s₀ : S) (aSeq : ℕ → A) (w : ℕ → W) :
    |sys.rawDiscountedReturn γ s₀ aSeq w| ≤ sys.rewardBound / (1 - |γ|) := by
  have hbound := (summable_geometric_of_lt_one (abs_nonneg γ) hγ).mul_left sys.rewardBound
  have hle : ∀ t : ℕ, ‖γ ^ t * sys.rawStageReward s₀ aSeq w t‖ ≤ sys.rewardBound * |γ| ^ t := by
    intro t; rw [Real.norm_eq_abs, abs_mul, abs_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right (sys.abs_rawStageReward_le_rewardBound s₀ aSeq w t)
      (pow_nonneg (abs_nonneg γ) t)
  have hnorm := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle hbound
  calc
    |sys.rawDiscountedReturn γ s₀ aSeq w|
        ≤ ∑' t, ‖γ ^ t * sys.rawStageReward s₀ aSeq w t‖ := by
          rw [← Real.norm_eq_abs]; exact norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' t, sys.rewardBound * |γ| ^ t := hnorm.tsum_le_tsum hle hbound
    _ = sys.rewardBound / (1 - |γ|) := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (abs_nonneg γ) hγ, div_eq_mul_inv]
end RawInfinite
end DistDrivenSystem

/-! ### 2. Infinite-horizon policies, lookahead hierarchy, and dynamic regret -/

/-- An infinite-horizon deterministic policy selecting an action at stage `t` from `(s₀, w)`. -/
@[ext] structure Policy (S A W : Type*) where
  /-- Stage action rule mapping `(t, s₀, w)` to an action in `A`. -/
  act : ℕ → S → (ℕ → W) → A

/-- Open-loop constant policy executing `aSeq` regardless of initial state or disturbances. -/
def Policy.const {S A W : Type*} (aSeq : ℕ → A) : Policy S A W := ⟨fun t _ _ ↦ aSeq t⟩
@[simp] lemma Policy.const_act {S A W : Type*} (aSeq : ℕ → A) (t : ℕ) (s₀ : S) (w : ℕ → W) :
    (Policy.const (S := S) (W := W) aSeq).act t s₀ w = aSeq t := by rfl

namespace DistDrivenSystem
section PolicyInfinite
variable {S A W : Type*}

/-- Closed-loop state trajectory induced by policy `π` from `s₀` under disturbances `w`. -/
def stateTraj (sys : DistDrivenSystem S A W) (π : Policy S A W) (s₀ : S) (w : ℕ → W) : ℕ → S :=
  sys.rawStateTraj s₀ (fun t ↦ π.act t s₀ w) w
lemma stateTraj_def (sys : DistDrivenSystem S A W) (π : Policy S A W) (s₀ : S) (w : ℕ → W) :
    sys.stateTraj π s₀ w = sys.rawStateTraj s₀ (fun t ↦ π.act t s₀ w) w := by rfl
@[simp] lemma stateTraj_zero (sys : DistDrivenSystem S A W) (π : Policy S A W) (s₀ : S)
    (w : ℕ → W) : sys.stateTraj π s₀ w 0 = s₀ := by rfl
@[simp] lemma stateTraj_succ (sys : DistDrivenSystem S A W) (π : Policy S A W) (s₀ : S)
    (w : ℕ → W) (t : ℕ) :
    sys.stateTraj π s₀ w (t + 1) = sys.step (sys.stateTraj π s₀ w t) (π.act t s₀ w) (w t) := by
  rfl
@[simp] lemma stateTraj_const (sys : DistDrivenSystem S A W) (aSeq : ℕ → A) (s₀ : S) (w : ℕ → W) :
    sys.stateTraj (Policy.const aSeq) s₀ w = sys.rawStateTraj s₀ aSeq w := by rfl

/-- Stage reward realized at time `t` under policy `π` from `s₀` on disturbance sequence `w`. -/
def stageReward (sys : DistDrivenSystem S A W) (π : Policy S A W) (s₀ : S) (w : ℕ → W) (t : ℕ) :
    ℝ := sys.reward (sys.stateTraj π s₀ w t) (π.act t s₀ w) (w t)
lemma stageReward_def (sys : DistDrivenSystem S A W) (π : Policy S A W) (s₀ : S) (w : ℕ → W)
    (t : ℕ) :
    sys.stageReward π s₀ w t = sys.reward (sys.stateTraj π s₀ w t) (π.act t s₀ w) (w t) := by rfl
lemma stageReward_eq_rawStageReward (sys : DistDrivenSystem S A W) (π : Policy S A W) (s₀ : S)
    (w : ℕ → W) (t : ℕ) :
    sys.stageReward π s₀ w t = sys.rawStageReward s₀ (fun n ↦ π.act n s₀ w) w t := by rfl
@[simp] lemma stageReward_zero (sys : DistDrivenSystem S A W) (π : Policy S A W) (s₀ : S)
    (w : ℕ → W) : sys.stageReward π s₀ w 0 = sys.reward s₀ (π.act 0 s₀ w) (w 0) := by rfl
@[simp] lemma stageReward_const (sys : DistDrivenSystem S A W) (aSeq : ℕ → A) (s₀ : S)
    (w : ℕ → W) (t : ℕ) :
    sys.stageReward (Policy.const aSeq) s₀ w t = sys.rawStageReward s₀ aSeq w t := by rfl

/-- Infinite-horizon $\gamma$-discounted return $V(s_0, \pi; \mathbf{w})$ of policy `π`. -/
noncomputable def discountedReturn (sys : DistDrivenSystem S A W) (γ : ℝ) (s₀ : S)
    (π : Policy S A W) (w : ℕ → W) : ℝ := ∑' t, γ ^ t * sys.stageReward π s₀ w t
lemma discountedReturn_def (sys : DistDrivenSystem S A W) (γ : ℝ) (s₀ : S) (π : Policy S A W)
    (w : ℕ → W) : sys.discountedReturn γ s₀ π w = ∑' t, γ ^ t * sys.stageReward π s₀ w t := by rfl
lemma discountedReturn_eq_rawDiscountedReturn (sys : DistDrivenSystem S A W) (γ : ℝ) (s₀ : S)
    (π : Policy S A W) (w : ℕ → W) :
    sys.discountedReturn γ s₀ π w =
      sys.rawDiscountedReturn γ s₀ (fun t ↦ π.act t s₀ w) w := by rfl
@[simp] lemma discountedReturn_const (sys : DistDrivenSystem S A W) (γ : ℝ) (s₀ : S) (aSeq : ℕ → A)
    (w : ℕ → W) :
    sys.discountedReturn γ s₀ (Policy.const aSeq) w = sys.rawDiscountedReturn γ s₀ aSeq w := by rfl

/-- For $|\gamma| < 1$ on finite spaces, the discounted stage-reward series of `π` is summable. -/
theorem summable_discounted_stageReward [Finite S] [Finite A] [Finite W]
    (sys : DistDrivenSystem S A W) {γ : ℝ} (hγ : |γ| < 1) (s₀ : S) (π : Policy S A W)
    (w : ℕ → W) : Summable (fun t : ℕ ↦ γ ^ t * sys.stageReward π s₀ w t) :=
  sys.summable_discounted_rawStageReward hγ s₀ (fun t ↦ π.act t s₀ w) w

/-- For $|\gamma| < 1$ on finite alphabets, `|discountedReturn| ≤ rewardBound / (1 - |γ|)`. -/
theorem abs_discountedReturn_le [Fintype S] [Fintype A] [Fintype W]
    (sys : DistDrivenSystem S A W) {γ : ℝ} (hγ : |γ| < 1) (s₀ : S) (π : Policy S A W)
    (w : ℕ → W) : |sys.discountedReturn γ s₀ π w| ≤ sys.rewardBound / (1 - |γ|) :=
  sys.abs_rawDiscountedReturn_le hγ s₀ (fun t ↦ π.act t s₀ w) w
end PolicyInfinite
end DistDrivenSystem

/-- Predicate stating that `π` is a $k$-lookahead policy: `π.act t s₀ w` depends only on
$w_0, \dots, w_{t+k-1}$. -/
def IsLookaheadPolicy {S A W : Type*} (k : ℕ) (π : Policy S A W) : Prop :=
  ∀ t s₀ w w', (∀ i < t + k, w i = w' i) → π.act t s₀ w = π.act t s₀ w'
lemma isLookaheadPolicy_def {S A W : Type*} (k : ℕ) (π : Policy S A W) :
    IsLookaheadPolicy k π ↔
      ∀ t s₀ w w', (∀ i < t + k, w i = w' i) → π.act t s₀ w = π.act t s₀ w' := by rfl

/-- The class $\Pi_k$ of infinite-horizon $k$-lookahead policies. -/
def lookaheadPolicies {S A W : Type*} (k : ℕ) : Set (Policy S A W) := {π | IsLookaheadPolicy k π}
@[simp] lemma mem_lookaheadPolicies {S A W : Type*} {k : ℕ} {π : Policy S A W} :
    π ∈ lookaheadPolicies k ↔ IsLookaheadPolicy k π := by rfl

/-- The class $\Pi_{\mathrm{C}} := \Pi_0$ of infinite-horizon causal policies. -/
def causalPolicies {S A W : Type*} : Set (Policy S A W) := lookaheadPolicies 0
lemma causalPolicies_eq_lookaheadPolicies_zero {S A W : Type*} :
    causalPolicies (S := S) (A := A) (W := W) = lookaheadPolicies 0 := by rfl
@[simp] lemma mem_causalPolicies {S A W : Type*} {π : Policy S A W} :
    π ∈ causalPolicies ↔ IsLookaheadPolicy 0 π := by rfl

/-- Explicit finite-tuple representation of a $k$-lookahead decision rule sequence. -/
abbrev LookaheadRule (k : ℕ) (S A W : Type*) : Type _ := (t : ℕ) → S → (Fin (t + k) → W) → A

/-- Canonical lift of a finite-tuple $k$-lookahead decision rule `μ` to `Policy S A W`. -/
def Policy.ofLookaheadRule {S A W : Type*} {k : ℕ} (μ : LookaheadRule k S A W) : Policy S A W :=
  ⟨fun t s₀ w ↦ μ t s₀ (fun i ↦ w i.val)⟩
@[simp] lemma Policy.ofLookaheadRule_act {S A W : Type*} {k : ℕ} (μ : LookaheadRule k S A W)
    (t : ℕ) (s₀ : S) (w : ℕ → W) :
    (Policy.ofLookaheadRule μ).act t s₀ w = μ t s₀ (fun i ↦ w i.val) := by rfl
lemma ofLookaheadRule_mem_lookaheadPolicies {S A W : Type*} {k : ℕ} (μ : LookaheadRule k S A W) :
    Policy.ofLookaheadRule μ ∈ lookaheadPolicies k := by
  intro t s₀ w w' hw; simp only [Policy.ofLookaheadRule_act]; congr 1; funext i
  exact hw i.val i.isLt
private noncomputable def extendFinPrefix {W : Type*} [Nonempty W] {n : ℕ} (u : Fin n → W) :
    ℕ → W := fun i ↦ if hi : i < n then u ⟨i, hi⟩ else Classical.arbitrary W
@[simp] private lemma extendFinPrefix_lt {W : Type*} [Nonempty W] {n : ℕ} (u : Fin n → W) {i : ℕ}
    (hi : i < n) : extendFinPrefix u i = u ⟨i, hi⟩ := by simp [extendFinPrefix, hi]

/-- Equivalence between `LookaheadRule k S A W` and `↥(lookaheadPolicies k)` when `W` is
nonempty. -/
noncomputable def lookaheadRuleEquiv {S A W : Type*} [Nonempty W] (k : ℕ) :
    LookaheadRule k S A W ≃ ↥(lookaheadPolicies (S := S) (A := A) (W := W) k) where
  toFun μ := ⟨Policy.ofLookaheadRule μ, ofLookaheadRule_mem_lookaheadPolicies μ⟩
  invFun π t s₀ u := π.1.act t s₀ (extendFinPrefix u)
  left_inv μ := by
    funext t s₀ u; simp only [Policy.ofLookaheadRule_act]; congr 1; funext i
    exact extendFinPrefix_lt u i.isLt
  right_inv := by
    rintro ⟨π, hπ⟩; ext t s₀ w
    exact hπ t s₀ (extendFinPrefix fun i : Fin (t + k) ↦ w i.val) w fun i hi ↦
      extendFinPrefix_lt (fun j : Fin (t + k) ↦ w j.val) hi
@[simp] lemma lookaheadRuleEquiv_coe {S A W : Type*} [Nonempty W] (k : ℕ)
    (μ : LookaheadRule k S A W) :
    (lookaheadRuleEquiv k μ : Policy S A W) = Policy.ofLookaheadRule μ := by rfl

/-- Lookahead policy classes form a nested hierarchy $\Pi_{k_1} \subseteq \Pi_{k_2}$. -/
theorem lookaheadPolicies_mono {S A W : Type*} :
    Monotone (lookaheadPolicies (S := S) (A := A) (W := W)) := by
  intro k₁ k₂ hk π hπ t s₀ w w' hw
  exact hπ t s₀ w w' fun i hi ↦ hw i (Nat.lt_of_lt_of_le hi (Nat.add_le_add_left hk t))

/-- Every causal policy belongs to every $k$-lookahead policy class. -/
theorem causalPolicies_subset_lookaheadPolicies {S A W : Type*} (k : ℕ) :
    causalPolicies (S := S) (A := A) (W := W) ⊆ lookaheadPolicies k :=
  lookaheadPolicies_mono (Nat.zero_le k)
lemma const_mem_causalPolicies {S A W : Type*} (aSeq : ℕ → A) :
    Policy.const (S := S) (W := W) aSeq ∈ causalPolicies := by intro _ _ _ _ _; rfl
lemma const_mem_lookaheadPolicies {S A W : Type*} (k : ℕ) (aSeq : ℕ → A) :
    Policy.const (S := S) (W := W) aSeq ∈ lookaheadPolicies k :=
  causalPolicies_subset_lookaheadPolicies k (const_mem_causalPolicies aSeq)
lemma causalPolicies_nonempty {S A W : Type*} [Nonempty A] :
    (causalPolicies (S := S) (A := A) (W := W)).Nonempty :=
  ⟨Policy.const (fun _ ↦ Classical.arbitrary A), const_mem_causalPolicies _⟩
lemma lookaheadPolicies_nonempty {S A W : Type*} [Nonempty A] (k : ℕ) :
    (lookaheadPolicies (S := S) (A := A) (W := W) k).Nonempty :=
  ⟨Policy.const (fun _ ↦ Classical.arbitrary A), const_mem_lookaheadPolicies k _⟩

namespace DistDrivenSystem
section RegretInfinite
variable {S A W : Type*}
lemma stateTraj_congr_of_causal (sys : DistDrivenSystem S A W) {π : Policy S A W}
    (hπ : π ∈ causalPolicies) {s₀ : S} {w w' : ℕ → W} {t : ℕ} (hw : ∀ i < t, w i = w' i) :
    sys.stateTraj π s₀ w t = sys.stateTraj π s₀ w' t :=
  sys.rawStateTraj_congr fun i hi ↦
    ⟨hπ i s₀ w w' fun j hj ↦ hw j (Nat.lt_trans (by simpa using hj) hi), hw i hi⟩

/-- Worst-case pathwise regret $\mathrm{Regret}(s_0, \pi_{\mathrm{C}}, \pi_{\mathrm{L}})$. -/
noncomputable def pathRegret (sys : DistDrivenSystem S A W) (γ : ℝ) (s₀ : S)
    (πC πL : Policy S A W) : ℝ :=
  sSup (Set.range fun w : ℕ → W ↦
    sys.discountedReturn γ s₀ πL w - sys.discountedReturn γ s₀ πC w)
lemma pathRegret_def (sys : DistDrivenSystem S A W) (γ : ℝ) (s₀ : S) (πC πL : Policy S A W) :
    sys.pathRegret γ s₀ πC πL = sSup (Set.range fun w : ℕ → W ↦
      sys.discountedReturn γ s₀ πL w - sys.discountedReturn γ s₀ πC w) := by rfl

/-- Worst-case pathwise regret of `πC` against the entire benchmark class $\Pi_k$. -/
noncomputable def worstLookaheadRegret (sys : DistDrivenSystem S A W) (γ : ℝ) (k : ℕ) (s₀ : S)
    (πC : Policy S A W) : ℝ := sSup ((fun πL ↦ sys.pathRegret γ s₀ πC πL) '' lookaheadPolicies k)
lemma worstLookaheadRegret_def (sys : DistDrivenSystem S A W) (γ : ℝ) (k : ℕ) (s₀ : S)
    (πC : Policy S A W) : sys.worstLookaheadRegret γ k s₀ πC =
      sSup ((fun πL ↦ sys.pathRegret γ s₀ πC πL) '' lookaheadPolicies k) := by rfl

/-- Optimal infinite-horizon dynamic regret $\mathrm{Reg}_k^\star(s_0)$. -/
noncomputable def optimalRegret (sys : DistDrivenSystem S A W) (γ : ℝ) (k : ℕ) (s₀ : S) : ℝ :=
  sInf ((fun πC ↦ sys.worstLookaheadRegret γ k s₀ πC) '' causalPolicies)
lemma optimalRegret_def (sys : DistDrivenSystem S A W) (γ : ℝ) (k : ℕ) (s₀ : S) :
    sys.optimalRegret γ k s₀ =
      sInf ((fun πC ↦ sys.worstLookaheadRegret γ k s₀ πC) '' causalPolicies) := by rfl
private lemma sub_discounted_le [Fintype S] [Fintype A] [Fintype W] (sys : DistDrivenSystem S A W)
    {γ : ℝ} (hγ : |γ| < 1) (s₀ : S) (aL aC : ℕ → A) (w : ℕ → W) :
    sys.rawDiscountedReturn γ s₀ aL w - sys.rawDiscountedReturn γ s₀ aC w ≤
      2 * (sys.rewardBound / (1 - |γ|)) := by
  have hL := sys.abs_rawDiscountedReturn_le hγ s₀ aL w
  have hC := sys.abs_rawDiscountedReturn_le hγ s₀ aC w
  rw [abs_le] at hL hC; linarith
lemma bddAbove_range_discountedReturn_sub [Finite S] [Finite A] [Finite W]
    (sys : DistDrivenSystem S A W) {γ : ℝ} (hγ : |γ| < 1) (s₀ : S) (πC πL : Policy S A W) :
    BddAbove (Set.range fun w : ℕ → W ↦
      sys.discountedReturn γ s₀ πL w - sys.discountedReturn γ s₀ πC w) := by
  cases nonempty_fintype S; cases nonempty_fintype A; cases nonempty_fintype W
  refine ⟨2 * (sys.rewardBound / (1 - |γ|)), ?_⟩; rintro _ ⟨w, rfl⟩
  exact sys.sub_discounted_le hγ s₀ _ _ w
lemma discountedReturn_sub_le_pathRegret [Finite S] [Finite A] [Finite W]
    (sys : DistDrivenSystem S A W) {γ : ℝ} (hγ : |γ| < 1) (s₀ : S) (πC πL : Policy S A W)
    (w : ℕ → W) : sys.discountedReturn γ s₀ πL w - sys.discountedReturn γ s₀ πC w ≤
      sys.pathRegret γ s₀ πC πL :=
  le_csSup (sys.bddAbove_range_discountedReturn_sub hγ s₀ πC πL) ⟨w, rfl⟩

/-- The pathwise regret of any policy against itself is zero when `W` is nonempty. -/
@[simp] theorem pathRegret_self [Nonempty W] (sys : DistDrivenSystem S A W) (γ : ℝ) (s₀ : S)
    (π : Policy S A W) : sys.pathRegret γ s₀ π π = 0 := by simp [pathRegret, sub_self]
lemma bddAbove_image_pathRegret_lookaheadPolicies [Finite S] [Finite A] [Finite W] [Nonempty W]
    (sys : DistDrivenSystem S A W) {γ : ℝ} (hγ : |γ| < 1) (k : ℕ) (s₀ : S)
    (πC : Policy S A W) :
    BddAbove ((fun πL ↦ sys.pathRegret γ s₀ πC πL) '' lookaheadPolicies k) := by
  cases nonempty_fintype S; cases nonempty_fintype A; cases nonempty_fintype W
  refine ⟨2 * (sys.rewardBound / (1 - |γ|)), ?_⟩; rintro _ ⟨πL, _, rfl⟩
  refine csSup_le (Set.range_nonempty _) ?_; rintro _ ⟨w, rfl⟩
  exact sys.sub_discounted_le hγ s₀ _ _ w
lemma pathRegret_le_worstLookaheadRegret [Finite S] [Finite A] [Finite W] [Nonempty W]
    (sys : DistDrivenSystem S A W) {γ : ℝ} (hγ : |γ| < 1) {k : ℕ} (s₀ : S) (πC : Policy S A W)
    {πL : Policy S A W} (hπL : πL ∈ lookaheadPolicies k) :
    sys.pathRegret γ s₀ πC πL ≤ sys.worstLookaheadRegret γ k s₀ πC :=
  le_csSup (sys.bddAbove_image_pathRegret_lookaheadPolicies hγ k s₀ πC) ⟨πL, hπL, rfl⟩

/-- Worst-case $k$-lookahead regret is non-negative for every causal policy $\pi_{\mathrm{C}} \in
\Pi_{\mathrm{C}}$. -/
theorem worstLookaheadRegret_nonneg [Finite S] [Finite A] [Finite W] [Nonempty W]
    (sys : DistDrivenSystem S A W) {γ : ℝ} (hγ : |γ| < 1) (k : ℕ) (s₀ : S) {πC : Policy S A W}
    (hπC : πC ∈ causalPolicies) : 0 ≤ sys.worstLookaheadRegret γ k s₀ πC := by
  calc
    (0 : ℝ) = sys.pathRegret γ s₀ πC πC := (sys.pathRegret_self γ s₀ πC).symm
    _ ≤ sys.worstLookaheadRegret γ k s₀ πC :=
      sys.pathRegret_le_worstLookaheadRegret hγ s₀ πC
        (causalPolicies_subset_lookaheadPolicies k hπC)
lemma bddBelow_image_worstLookaheadRegret_causalPolicies [Finite S] [Finite A] [Finite W]
    [Nonempty W] (sys : DistDrivenSystem S A W) {γ : ℝ} (hγ : |γ| < 1) (k : ℕ) (s₀ : S) :
    BddBelow ((fun πC ↦ sys.worstLookaheadRegret γ k s₀ πC) '' causalPolicies) := by
  refine ⟨0, ?_⟩; rintro _ ⟨πC, hπC, rfl⟩; exact sys.worstLookaheadRegret_nonneg hγ k s₀ hπC
lemma optimalRegret_le_worstLookaheadRegret [Finite S] [Finite A] [Finite W] [Nonempty W]
    (sys : DistDrivenSystem S A W) {γ : ℝ} (hγ : |γ| < 1) (k : ℕ) (s₀ : S) {πC : Policy S A W}
    (hπC : πC ∈ causalPolicies) :
    sys.optimalRegret γ k s₀ ≤ sys.worstLookaheadRegret γ k s₀ πC :=
  csInf_le (sys.bddBelow_image_worstLookaheadRegret_causalPolicies hγ k s₀) ⟨πC, hπC, rfl⟩

/-- Optimal infinite-horizon dynamic regret $\mathrm{Reg}_k^\star(s_0)$ is non-negative. -/
theorem optimalRegret_nonneg [Finite S] [Finite A] [Finite W] [Nonempty A] [Nonempty W]
    (sys : DistDrivenSystem S A W) {γ : ℝ} (hγ : |γ| < 1) (k : ℕ) (s₀ : S) :
    0 ≤ sys.optimalRegret γ k s₀ := by
  refine le_csInf (causalPolicies_nonempty.image _) ?_
  rintro _ ⟨πC, hπC, rfl⟩; exact sys.worstLookaheadRegret_nonneg hγ k s₀ hπC
lemma bddAbove_range_hindsight [Finite S] [Finite A] [Finite W] (sys : DistDrivenSystem S A W)
    {γ : ℝ} (hγ : |γ| < 1) (s₀ : S) (πC : Policy S A W) :
    BddAbove (Set.range fun p : (ℕ → W) × (ℕ → A) ↦
      sys.rawDiscountedReturn γ s₀ p.2 p.1 - sys.discountedReturn γ s₀ πC p.1) := by
  cases nonempty_fintype S; cases nonempty_fintype A; cases nonempty_fintype W
  refine ⟨2 * (sys.rewardBound / (1 - |γ|)), ?_⟩; rintro _ ⟨⟨w, aSeq⟩, rfl⟩
  exact sys.sub_discounted_le hγ s₀ aSeq _ w

/-- Hindsight characterization of worst-case $k$-lookahead regret over
$(\mathbf{w}, \mathbf{a})$. -/
theorem worstLookaheadRegret_eq_hindsight [Finite S] [Finite A] [Finite W] [Nonempty A]
    [Nonempty W] (sys : DistDrivenSystem S A W) {γ : ℝ} (hγ : |γ| < 1) (k : ℕ) (s₀ : S)
    (πC : Policy S A W) :
    sys.worstLookaheadRegret γ k s₀ πC = sSup (Set.range fun p : (ℕ → W) × (ℕ → A) ↦
      sys.rawDiscountedReturn γ s₀ p.2 p.1 - sys.discountedReturn γ s₀ πC p.1) := by
  apply le_antisymm
  · refine csSup_le ((lookaheadPolicies_nonempty k).image _) ?_
    rintro _ ⟨πL, _, rfl⟩; refine csSup_le (Set.range_nonempty _) ?_; rintro _ ⟨w, rfl⟩
    exact le_csSup (sys.bddAbove_range_hindsight hγ s₀ πC) ⟨(w, fun t ↦ πL.act t s₀ w), rfl⟩
  · refine csSup_le (Set.range_nonempty _) ?_; rintro _ ⟨⟨w, aSeq⟩, rfl⟩
    exact (sys.discountedReturn_sub_le_pathRegret hγ s₀ πC (Policy.const aSeq) w).trans
      (sys.pathRegret_le_worstLookaheadRegret hγ s₀ πC (const_mem_lookaheadPolicies k aSeq))
end RegretInfinite
end DistDrivenSystem

/-! ### 3. Finite-horizon policies, returns, dynamic regret, and infinite-to-finite bridge -/
private def rawFiniteStateTrajAux {S A W : Type*} (sys : DistDrivenSystem S A W) {T : ℕ} (s₀ : S)
    (aSeq : Fin T → A) (w : Fin T → W) : (n : ℕ) → n ≤ T → S
  | 0, _ => s₀
  | n + 1, hn =>
    have hlt : n < T := Nat.lt_of_succ_le hn
    sys.step (rawFiniteStateTrajAux sys s₀ aSeq w n (Nat.le_of_lt hlt))
      (aSeq ⟨n, hlt⟩) (w ⟨n, hlt⟩)

namespace DistDrivenSystem
section RawFinite
variable {S A W : Type*}

/-- Finite-horizon state trajectory $(s_0, \dots, s_T)$ generated from `s₀` under `aSeq` and `w`. -/
def rawFiniteStateTraj (sys : DistDrivenSystem S A W) {T : ℕ} (s₀ : S) (aSeq : Fin T → A)
    (w : Fin T → W) (t : Fin (T + 1)) : S :=
  rawFiniteStateTrajAux sys s₀ aSeq w t.val (Nat.le_of_lt_succ t.isLt)
@[simp] lemma rawFiniteStateTraj_zero (sys : DistDrivenSystem S A W) {T : ℕ} (s₀ : S)
    (aSeq : Fin T → A) (w : Fin T → W) :
    sys.rawFiniteStateTraj s₀ aSeq w 0 = s₀ := by simp [rawFiniteStateTraj, rawFiniteStateTrajAux]
@[simp] lemma rawFiniteStateTraj_succ (sys : DistDrivenSystem S A W) {T : ℕ} (s₀ : S)
    (aSeq : Fin T → A) (w : Fin T → W) (t : Fin T) :
    sys.rawFiniteStateTraj s₀ aSeq w t.succ =
      sys.step (sys.rawFiniteStateTraj s₀ aSeq w t.castSucc) (aSeq t) (w t) := by rfl
lemma rawFiniteStateTraj_congr (sys : DistDrivenSystem S A W) {T : ℕ} {s₀ : S}
    {aSeq aSeq' : Fin T → A} {w w' : Fin T → W} (t : Fin (T + 1))
    (h : ∀ i : Fin T, i.val < t.val → aSeq i = aSeq' i ∧ w i = w' i) :
    sys.rawFiniteStateTraj s₀ aSeq w t = sys.rawFiniteStateTraj s₀ aSeq' w' t := by
  induction t using Fin.induction with
  | zero => simp
  | succ t ih =>
    obtain ⟨ha, hw⟩ := h t (Nat.lt_succ_self t.val)
    simp [ih fun i hi ↦ h i (Nat.lt_succ_of_lt hi), ha, hw]
lemma rawFiniteStateTraj_eq_rawStateTraj (sys : DistDrivenSystem S A W) {T : ℕ} (s₀ : S)
    (aSeq : ℕ → A) (w : ℕ → W) (t : Fin (T + 1)) :
    sys.rawFiniteStateTraj s₀ (fun i : Fin T ↦ aSeq i.val) (fun i : Fin T ↦ w i.val) t =
      sys.rawStateTraj s₀ aSeq w t.val := by
  induction t using Fin.induction with
  | zero => simp
  | succ t ih => simp [ih]

/-- Undiscounted finite-horizon cumulative return $\sum_{t=0}^{T-1} r(s_t, a_t, w_t)$. -/
noncomputable def rawFiniteReturn (sys : DistDrivenSystem S A W) {T : ℕ} (s₀ : S)
    (aSeq : Fin T → A) (w : Fin T → W) : ℝ :=
  ∑ t : Fin T, sys.reward (sys.rawFiniteStateTraj s₀ aSeq w t.castSucc) (aSeq t) (w t)
lemma rawFiniteReturn_def (sys : DistDrivenSystem S A W) {T : ℕ} (s₀ : S) (aSeq : Fin T → A)
    (w : Fin T → W) : sys.rawFiniteReturn s₀ aSeq w =
      ∑ t : Fin T, sys.reward (sys.rawFiniteStateTraj s₀ aSeq w t.castSucc) (aSeq t) (w t) := by
  rfl
lemma abs_rawFiniteReturn_le [Fintype S] [Fintype A] [Fintype W] (sys : DistDrivenSystem S A W)
    {T : ℕ} (s₀ : S) (aSeq : Fin T → A) (w : Fin T → W) :
    |sys.rawFiniteReturn s₀ aSeq w| ≤ T * sys.rewardBound := by
  calc
    |sys.rawFiniteReturn s₀ aSeq w|
        ≤ ∑ t : Fin T,
            |sys.reward (sys.rawFiniteStateTraj s₀ aSeq w t.castSucc) (aSeq t) (w t)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin T, sys.rewardBound :=
      Finset.sum_le_sum fun _ _ ↦ sys.abs_reward_le_rewardBound _ _ _
    _ = T * sys.rewardBound := by simp
end RawFinite
end DistDrivenSystem

/-- A deterministic finite-horizon policy over horizon `T`. -/
@[ext] structure FinitePolicy (T : ℕ) (S A W : Type*) where
  /-- Stage action rule mapping `(t, s₀, w)` to an action in `A`. -/
  act : Fin T → S → (Fin T → W) → A

/-- Open-loop constant finite-horizon policy executing `aSeq : Fin T → A`. -/
def FinitePolicy.const {T : ℕ} {S A W : Type*} (aSeq : Fin T → A) : FinitePolicy T S A W :=
  ⟨fun t _ _ ↦ aSeq t⟩
@[simp] lemma FinitePolicy.const_act {T : ℕ} {S A W : Type*} (aSeq : Fin T → A) (t : Fin T)
    (s₀ : S) (w : Fin T → W) :
    (FinitePolicy.const (S := S) (W := W) aSeq).act t s₀ w = aSeq t := by rfl

namespace DistDrivenSystem
section PolicyFinite
variable {S A W : Type*}

/-- Closed-loop finite-horizon state trajectory induced by policy `π` from `s₀` on `w`. -/
def finiteStateTraj (sys : DistDrivenSystem S A W) {T : ℕ} (π : FinitePolicy T S A W) (s₀ : S)
    (w : Fin T → W) : Fin (T + 1) → S := sys.rawFiniteStateTraj s₀ (fun t ↦ π.act t s₀ w) w
lemma finiteStateTraj_def (sys : DistDrivenSystem S A W) {T : ℕ} (π : FinitePolicy T S A W)
    (s₀ : S) (w : Fin T → W) :
    sys.finiteStateTraj π s₀ w = sys.rawFiniteStateTraj s₀ (fun t ↦ π.act t s₀ w) w := by rfl
@[simp] lemma finiteStateTraj_zero (sys : DistDrivenSystem S A W) {T : ℕ} (π : FinitePolicy T S A W)
    (s₀ : S) (w : Fin T → W) : sys.finiteStateTraj π s₀ w 0 = s₀ :=
  sys.rawFiniteStateTraj_zero _ _ _
@[simp] lemma finiteStateTraj_succ (sys : DistDrivenSystem S A W) {T : ℕ} (π : FinitePolicy T S A W)
    (s₀ : S) (w : Fin T → W) (t : Fin T) :
    sys.finiteStateTraj π s₀ w t.succ =
      sys.step (sys.finiteStateTraj π s₀ w t.castSucc) (π.act t s₀ w) (w t) := by rfl
@[simp] lemma finiteStateTraj_const (sys : DistDrivenSystem S A W) {T : ℕ} (aSeq : Fin T → A)
    (s₀ : S) (w : Fin T → W) :
    sys.finiteStateTraj (FinitePolicy.const aSeq) s₀ w = sys.rawFiniteStateTraj s₀ aSeq w := by rfl

/-- Finite-horizon cumulative return $V_T(s_0, \pi; w_0^{T-1})$ of policy `π` from `s₀` on `w`. -/
noncomputable def finiteReturn (sys : DistDrivenSystem S A W) {T : ℕ} (s₀ : S)
    (π : FinitePolicy T S A W) (w : Fin T → W) : ℝ :=
  sys.rawFiniteReturn s₀ (fun t ↦ π.act t s₀ w) w
lemma finiteReturn_def (sys : DistDrivenSystem S A W) {T : ℕ} (s₀ : S) (π : FinitePolicy T S A W)
    (w : Fin T → W) :
    sys.finiteReturn s₀ π w = sys.rawFiniteReturn s₀ (fun t ↦ π.act t s₀ w) w := by rfl
@[simp] lemma finiteReturn_const (sys : DistDrivenSystem S A W) {T : ℕ} (s₀ : S) (aSeq : Fin T → A)
    (w : Fin T → W) :
    sys.finiteReturn s₀ (FinitePolicy.const aSeq) w = sys.rawFiniteReturn s₀ aSeq w := by rfl
lemma abs_finiteReturn_le [Fintype S] [Fintype A] [Fintype W] (sys : DistDrivenSystem S A W)
    {T : ℕ} (s₀ : S) (π : FinitePolicy T S A W) (w : Fin T → W) :
    |sys.finiteReturn s₀ π w| ≤ T * sys.rewardBound :=
  sys.abs_rawFiniteReturn_le s₀ (fun t ↦ π.act t s₀ w) w
end PolicyFinite
end DistDrivenSystem

/-- Information-pattern predicate for a finite-horizon $k$-lookahead policy over horizon `T`. -/
def IsFiniteLookaheadPolicy {S A W : Type*} (T k : ℕ) (π : FinitePolicy T S A W) : Prop :=
  ∀ (t : Fin T) s₀ w w', (∀ i : Fin T, i.val < t.val + k → w i = w' i) →
    π.act t s₀ w = π.act t s₀ w'
lemma isFiniteLookaheadPolicy_def {S A W : Type*} (T k : ℕ) (π : FinitePolicy T S A W) :
    IsFiniteLookaheadPolicy T k π ↔
      ∀ (t : Fin T) s₀ w w', (∀ i : Fin T, i.val < t.val + k → w i = w' i) →
        π.act t s₀ w = π.act t s₀ w' := by rfl

/-- Set of $k$-lookahead policies over finite horizon `T`. -/
def finiteLookaheadPolicies {S A W : Type*} (T k : ℕ) : Set (FinitePolicy T S A W) :=
  {π | IsFiniteLookaheadPolicy T k π}
@[simp] lemma mem_finiteLookaheadPolicies {S A W : Type*} {T k : ℕ} {π : FinitePolicy T S A W} :
    π ∈ finiteLookaheadPolicies T k ↔ IsFiniteLookaheadPolicy T k π := by rfl

/-- Set of causal policies ($k = 0$) over finite horizon `T`. -/
def finiteCausalPolicies {S A W : Type*} (T : ℕ) : Set (FinitePolicy T S A W) :=
  finiteLookaheadPolicies T 0
lemma finiteCausalPolicies_eq_finiteLookaheadPolicies_zero {S A W : Type*} (T : ℕ) :
    finiteCausalPolicies (S := S) (A := A) (W := W) T = finiteLookaheadPolicies T 0 := by rfl
@[simp] lemma mem_finiteCausalPolicies {S A W : Type*} {T : ℕ} {π : FinitePolicy T S A W} :
    π ∈ finiteCausalPolicies T ↔ IsFiniteLookaheadPolicy T 0 π := by rfl

/-- Monotonicity of finite-horizon lookahead policy classes in the lookahead window `k`. -/
theorem finiteLookaheadPolicies_mono {S A W : Type*} (T : ℕ) :
    Monotone (finiteLookaheadPolicies (S := S) (A := A) (W := W) T) := by
  intro k₁ k₂ hk π hπ t s₀ w w' hw
  exact hπ t s₀ w w' fun i hi ↦ hw i (Nat.lt_of_lt_of_le hi (Nat.add_le_add_left hk t.val))
theorem finiteCausalPolicies_subset_finiteLookaheadPolicies {S A W : Type*} (T k : ℕ) :
    finiteCausalPolicies (S := S) (A := A) (W := W) T ⊆ finiteLookaheadPolicies T k :=
  finiteLookaheadPolicies_mono T (Nat.zero_le k)
lemma const_mem_finiteCausalPolicies {S A W : Type*} {T : ℕ} (aSeq : Fin T → A) :
    FinitePolicy.const (S := S) (W := W) aSeq ∈ finiteCausalPolicies T := by intro _ _ _ _ _; rfl
lemma const_mem_finiteLookaheadPolicies {S A W : Type*} {T : ℕ} (k : ℕ) (aSeq : Fin T → A) :
    FinitePolicy.const (S := S) (W := W) aSeq ∈ finiteLookaheadPolicies T k :=
  finiteCausalPolicies_subset_finiteLookaheadPolicies T k (const_mem_finiteCausalPolicies aSeq)
lemma finiteCausalPolicies_nonempty {S A W : Type*} [Nonempty A] (T : ℕ) :
    (finiteCausalPolicies (S := S) (A := A) (W := W) T).Nonempty :=
  ⟨FinitePolicy.const (fun _ ↦ Classical.arbitrary A), const_mem_finiteCausalPolicies _⟩
lemma finiteLookaheadPolicies_nonempty {S A W : Type*} [Nonempty A] (T k : ℕ) :
    (finiteLookaheadPolicies (S := S) (A := A) (W := W) T k).Nonempty :=
  ⟨FinitePolicy.const (fun _ ↦ Classical.arbitrary A), const_mem_finiteLookaheadPolicies k _⟩

namespace DistDrivenSystem
section RegretFinite
variable {S A W : Type*}

/-- Worst-case pathwise regret $\mathrm{Regret}_T(s_0, \pi_{\mathrm{C}}, \pi_{\mathrm{L}})$. -/
noncomputable def finitePathRegret (sys : DistDrivenSystem S A W) {T : ℕ} (s₀ : S)
    (πC πL : FinitePolicy T S A W) : ℝ :=
  sSup (Set.range fun w : Fin T → W ↦ sys.finiteReturn s₀ πL w - sys.finiteReturn s₀ πC w)
lemma finitePathRegret_def (sys : DistDrivenSystem S A W) {T : ℕ} (s₀ : S)
    (πC πL : FinitePolicy T S A W) : sys.finitePathRegret s₀ πC πL =
      sSup (Set.range fun w : Fin T → W ↦
        sys.finiteReturn s₀ πL w - sys.finiteReturn s₀ πC w) := by rfl

/-- Worst-case finite-horizon regret of `πC` against `finiteLookaheadPolicies T k`. -/
noncomputable def finiteWorstLookaheadRegret (sys : DistDrivenSystem S A W) {T : ℕ} (k : ℕ)
    (s₀ : S) (πC : FinitePolicy T S A W) : ℝ :=
  sSup ((fun πL ↦ sys.finitePathRegret s₀ πC πL) '' finiteLookaheadPolicies T k)
lemma finiteWorstLookaheadRegret_def (sys : DistDrivenSystem S A W) {T : ℕ} (k : ℕ) (s₀ : S)
    (πC : FinitePolicy T S A W) : sys.finiteWorstLookaheadRegret k s₀ πC =
      sSup ((fun πL ↦ sys.finitePathRegret s₀ πC πL) '' finiteLookaheadPolicies T k) := by rfl

/-- Optimal finite-horizon dynamic regret $\mathrm{Reg}_{T,k}^\star(s_0)$. -/
noncomputable def finiteOptimalRegret (sys : DistDrivenSystem S A W) (T k : ℕ) (s₀ : S) : ℝ :=
  sInf ((fun πC ↦ sys.finiteWorstLookaheadRegret k s₀ πC) '' finiteCausalPolicies T)
lemma finiteOptimalRegret_def (sys : DistDrivenSystem S A W) (T k : ℕ) (s₀ : S) :
    sys.finiteOptimalRegret T k s₀ =
      sInf ((fun πC ↦ sys.finiteWorstLookaheadRegret k s₀ πC) '' finiteCausalPolicies T) := by rfl
private lemma sub_finiteReturn_le [Fintype S] [Fintype A] [Fintype W] (sys : DistDrivenSystem S A W)
    {T : ℕ} (s₀ : S) (aL aC : Fin T → A) (w : Fin T → W) :
    sys.rawFiniteReturn s₀ aL w - sys.rawFiniteReturn s₀ aC w ≤ 2 * (T * sys.rewardBound) := by
  have hL := sys.abs_rawFiniteReturn_le s₀ aL w; have hC := sys.abs_rawFiniteReturn_le s₀ aC w
  rw [abs_le] at hL hC; linarith
lemma bddAbove_range_finiteReturn_sub [Finite S] [Finite A] [Finite W]
    (sys : DistDrivenSystem S A W) {T : ℕ} (s₀ : S) (πC πL : FinitePolicy T S A W) :
    BddAbove (Set.range fun w : Fin T → W ↦
      sys.finiteReturn s₀ πL w - sys.finiteReturn s₀ πC w) := by
  cases nonempty_fintype S; cases nonempty_fintype A; cases nonempty_fintype W
  refine ⟨2 * (T * sys.rewardBound), ?_⟩; rintro _ ⟨w, rfl⟩
  exact sys.sub_finiteReturn_le s₀ _ _ w
lemma finiteReturn_sub_le_finitePathRegret [Finite S] [Finite A] [Finite W]
    (sys : DistDrivenSystem S A W) {T : ℕ} (s₀ : S) (πC πL : FinitePolicy T S A W)
    (w : Fin T → W) :
    sys.finiteReturn s₀ πL w - sys.finiteReturn s₀ πC w ≤ sys.finitePathRegret s₀ πC πL :=
  le_csSup (sys.bddAbove_range_finiteReturn_sub s₀ πC πL) ⟨w, rfl⟩
@[simp] theorem finitePathRegret_self [Nonempty W] (sys : DistDrivenSystem S A W) {T : ℕ} (s₀ : S)
    (π : FinitePolicy T S A W) : sys.finitePathRegret s₀ π π = 0 := by simp [finitePathRegret]
lemma bddAbove_image_finitePathRegret_lookahead [Finite S] [Finite A] [Finite W] [Nonempty W]
    (sys : DistDrivenSystem S A W) {T : ℕ} (k : ℕ) (s₀ : S) (πC : FinitePolicy T S A W) :
    BddAbove ((fun πL ↦ sys.finitePathRegret s₀ πC πL) '' finiteLookaheadPolicies T k) := by
  cases nonempty_fintype S; cases nonempty_fintype A; cases nonempty_fintype W
  refine ⟨2 * (T * sys.rewardBound), ?_⟩; rintro _ ⟨πL, _, rfl⟩
  refine csSup_le (Set.range_nonempty _) ?_; rintro _ ⟨w, rfl⟩
  exact sys.sub_finiteReturn_le s₀ _ _ w
lemma finitePathRegret_le_finiteWorstLookaheadRegret [Finite S] [Finite A] [Finite W] [Nonempty W]
    (sys : DistDrivenSystem S A W) {T k : ℕ} (s₀ : S) (πC : FinitePolicy T S A W)
    {πL : FinitePolicy T S A W} (hπL : πL ∈ finiteLookaheadPolicies T k) :
    sys.finitePathRegret s₀ πC πL ≤ sys.finiteWorstLookaheadRegret k s₀ πC :=
  le_csSup (sys.bddAbove_image_finitePathRegret_lookahead k s₀ πC) ⟨πL, hπL, rfl⟩

/-- Finite-horizon worst-case $k$-lookahead regret is non-negative for every causal policy. -/
theorem finiteWorstLookaheadRegret_nonneg [Finite S] [Finite A] [Finite W] [Nonempty W]
    (sys : DistDrivenSystem S A W) {T : ℕ} (k : ℕ) (s₀ : S) {πC : FinitePolicy T S A W}
    (hπC : πC ∈ finiteCausalPolicies T) : 0 ≤ sys.finiteWorstLookaheadRegret k s₀ πC := by
  calc
    (0 : ℝ) = sys.finitePathRegret s₀ πC πC := (sys.finitePathRegret_self s₀ πC).symm
    _ ≤ sys.finiteWorstLookaheadRegret k s₀ πC :=
      sys.finitePathRegret_le_finiteWorstLookaheadRegret s₀ πC
        (finiteCausalPolicies_subset_finiteLookaheadPolicies T k hπC)
lemma bddBelow_image_finiteWorstLookaheadRegret_causal [Finite S] [Finite A] [Finite W]
    [Nonempty W] (sys : DistDrivenSystem S A W) (T k : ℕ) (s₀ : S) :
    BddBelow ((fun πC ↦ sys.finiteWorstLookaheadRegret k s₀ πC) '' finiteCausalPolicies T) := by
  refine ⟨0, ?_⟩; rintro _ ⟨πC, hπC, rfl⟩; exact sys.finiteWorstLookaheadRegret_nonneg k s₀ hπC

/-- Optimal finite-horizon dynamic regret $\mathrm{Reg}_{T,k}^\star(s_0)$ is non-negative. -/
theorem finiteOptimalRegret_nonneg [Finite S] [Finite A] [Finite W] [Nonempty A] [Nonempty W]
    (sys : DistDrivenSystem S A W) (T k : ℕ) (s₀ : S) : 0 ≤ sys.finiteOptimalRegret T k s₀ := by
  refine le_csInf ((finiteCausalPolicies_nonempty T).image _) ?_
  rintro _ ⟨πC, hπC, rfl⟩; exact sys.finiteWorstLookaheadRegret_nonneg k s₀ hπC
lemma bddAbove_range_finiteHindsight [Finite S] [Finite A] [Finite W]
    (sys : DistDrivenSystem S A W) {T : ℕ} (s₀ : S) (πC : FinitePolicy T S A W) :
    BddAbove (Set.range fun p : (Fin T → W) × (Fin T → A) ↦
      sys.rawFiniteReturn s₀ p.2 p.1 - sys.finiteReturn s₀ πC p.1) := by
  cases nonempty_fintype S; cases nonempty_fintype A; cases nonempty_fintype W
  refine ⟨2 * (T * sys.rewardBound), ?_⟩; rintro _ ⟨⟨w, aSeq⟩, rfl⟩
  exact sys.sub_finiteReturn_le s₀ aSeq _ w

/-- Hindsight characterization of finite-horizon worst-case $k$-lookahead regret. -/
theorem finiteWorstLookaheadRegret_eq_hindsight [Finite S] [Finite A] [Finite W] [Nonempty A]
    [Nonempty W] (sys : DistDrivenSystem S A W) {T : ℕ} (k : ℕ) (s₀ : S)
    (πC : FinitePolicy T S A W) : sys.finiteWorstLookaheadRegret k s₀ πC =
      sSup (Set.range fun p : (Fin T → W) × (Fin T → A) ↦
        sys.rawFiniteReturn s₀ p.2 p.1 - sys.finiteReturn s₀ πC p.1) := by
  apply le_antisymm
  · refine csSup_le ((finiteLookaheadPolicies_nonempty T k).image _) ?_
    rintro _ ⟨πL, _, rfl⟩; refine csSup_le (Set.range_nonempty _) ?_; rintro _ ⟨w, rfl⟩
    exact le_csSup (sys.bddAbove_range_finiteHindsight s₀ πC) ⟨(w, fun t ↦ πL.act t s₀ w), rfl⟩
  · refine csSup_le (Set.range_nonempty _) ?_; rintro _ ⟨⟨w, aSeq⟩, rfl⟩
    exact (sys.finiteReturn_sub_le_finitePathRegret s₀ πC (FinitePolicy.const aSeq) w).trans
      (sys.finitePathRegret_le_finiteWorstLookaheadRegret s₀ πC
        (const_mem_finiteLookaheadPolicies k aSeq))
end RegretFinite
end DistDrivenSystem

/-- Restriction of an infinite-horizon policy `π` to horizon `T`. -/
noncomputable def Policy.toFinite {S A W : Type*} [Nonempty W] (T : ℕ) (π : Policy S A W) :
    FinitePolicy T S A W := ⟨fun t s₀ w ↦ π.act t.val s₀ (extendFinPrefix w)⟩

/-- Extension of a finite-horizon policy `π` to an infinite-horizon policy. -/
noncomputable def FinitePolicy.toInfinite {T : ℕ} {S A W : Type*} [Nonempty A]
    (π : FinitePolicy T S A W) : Policy S A W :=
  ⟨fun t s₀ w ↦
    if ht : t < T then π.act ⟨t, ht⟩ s₀ (fun i ↦ w i.val) else Classical.arbitrary A⟩
@[simp] lemma FinitePolicy.toInfinite_toFinite {T : ℕ} {S A W : Type*} [Nonempty A] [Nonempty W]
    (π : FinitePolicy T S A W) : (π.toInfinite).toFinite T = π := by
  ext t s₀ w; simp only [Policy.toFinite, FinitePolicy.toInfinite, t.isLt, ↓reduceDIte]
  congr 1; funext i; exact extendFinPrefix_lt w i.isLt
lemma toFinite_mem_finiteLookaheadPolicies {S A W : Type*} [Nonempty W] (T : ℕ) {k : ℕ}
    {π : Policy S A W} (hπ : π ∈ lookaheadPolicies k) :
    π.toFinite T ∈ finiteLookaheadPolicies T k := by
  intro t s₀ w w' hw; refine hπ t.val s₀ (extendFinPrefix w) (extendFinPrefix w') fun j hj ↦ ?_
  by_cases hjT : j < T
  · simp [extendFinPrefix, hjT, hw ⟨j, hjT⟩ hj]
  · simp [extendFinPrefix, hjT]
lemma toInfinite_mem_lookaheadPolicies {T : ℕ} {S A W : Type*} [Nonempty A] {k : ℕ}
    {π : FinitePolicy T S A W} (hπ : π ∈ finiteLookaheadPolicies T k) :
    π.toInfinite ∈ lookaheadPolicies k := by
  intro t s₀ w w' hw; by_cases ht : t < T
  · simp only [FinitePolicy.toInfinite, ht, ↓reduceDIte]
    exact hπ ⟨t, ht⟩ s₀ _ _ fun i hi ↦ hw i.val hi
  · simp [FinitePolicy.toInfinite, ht]

/-- Surjectivity of horizon-`T` restriction from `lookaheadPolicies k` onto
`finiteLookaheadPolicies T k`. -/
theorem image_toFinite_lookaheadPolicies {S A W : Type*} [Nonempty A] [Nonempty W] (T k : ℕ) :
    Policy.toFinite T '' lookaheadPolicies (S := S) (A := A) (W := W) k =
      finiteLookaheadPolicies T k := by
  ext π; constructor
  · rintro ⟨πInf, hπInf, rfl⟩; exact toFinite_mem_finiteLookaheadPolicies T hπInf
  · intro hπ; exact ⟨π.toInfinite, toInfinite_mem_lookaheadPolicies hπ, π.toInfinite_toFinite⟩
theorem image_toFinite_causalPolicies {S A W : Type*} [Nonempty A] [Nonempty W] (T : ℕ) :
    Policy.toFinite T '' causalPolicies (S := S) (A := A) (W := W) = finiteCausalPolicies T :=
  image_toFinite_lookaheadPolicies T 0

/-- Restricting infinite-horizon `causalPolicies` and `lookaheadPolicies k` to horizon `T` yields
the exact same optimal finite-horizon regret `finiteOptimalRegret T k s₀`. -/
theorem DistDrivenSystem.finiteOptimalRegret_eq_inf_sup_infinitePolicies {S A W : Type*}
    [Nonempty A] [Nonempty W] (sys : DistDrivenSystem S A W) (T k : ℕ) (s₀ : S) :
    sInf ((fun πC : Policy S A W ↦
      sSup ((fun πL : Policy S A W ↦
        sys.finitePathRegret s₀ (πC.toFinite T) (πL.toFinite T)) '' lookaheadPolicies k)) ''
          causalPolicies) = sys.finiteOptimalRegret T k s₀ := by
  have hinner : ∀ πC : Policy S A W,
      sSup ((fun πL : Policy S A W ↦
        sys.finitePathRegret s₀ (πC.toFinite T) (πL.toFinite T)) '' lookaheadPolicies k) =
        sys.finiteWorstLookaheadRegret k s₀ (πC.toFinite T) := by
    intro πC; rw [DistDrivenSystem.finiteWorstLookaheadRegret,
      ← image_toFinite_lookaheadPolicies T k, Set.image_image]
  simp_rw [hinner]
  rw [DistDrivenSystem.finiteOptimalRegret, ← image_toFinite_causalPolicies T, Set.image_image]

/-! ### 4. Delayed-benchmark-tracking causal policy classes -/

/-- Infinite-horizon causal policy augmented with $k$-step delayed benchmark-action tracking. -/
@[ext] structure TrackingPolicy (k : ℕ) (S A W : Type*) where
  /-- Prefix action rule for stages $t < k$, observing `s₀` and $w_0^{t-1}$. -/
  actPrefix : (t : Fin k) → S → (Fin t.val → W) → A
  /-- Delayed-tracking action rule for stages $t = k + n$, observing `s₀`, $w_0^{k+n-1}$, and
  past benchmark actions $a_{\mathrm{L},0}^{n-1}$. -/
  actTrack : (n : ℕ) → S → (Fin (k + n) → W) → (Fin n → A) → A

/-- Action sequence generated by `πC` from `s₀` under disturbances `w` and benchmark `aL`. -/
def TrackingPolicy.actionSeq {k : ℕ} {S A W : Type*} (πC : TrackingPolicy k S A W) (s₀ : S)
    (w : ℕ → W) (aL : ℕ → A) (t : ℕ) : A :=
  if ht : t < k then πC.actPrefix ⟨t, ht⟩ s₀ (fun i ↦ w i.val)
  else πC.actTrack (t - k) s₀ (fun i ↦ w i.val) (fun j ↦ aL j.val)
@[simp] lemma TrackingPolicy.actionSeq_lt {k : ℕ} {S A W : Type*} (πC : TrackingPolicy k S A W)
    (s₀ : S) (w : ℕ → W) (aL : ℕ → A) {t : ℕ} (ht : t < k) :
    πC.actionSeq s₀ w aL t = πC.actPrefix ⟨t, ht⟩ s₀ (fun i ↦ w i.val) := by
  simp [TrackingPolicy.actionSeq, ht]
@[simp] lemma TrackingPolicy.actionSeq_add {k : ℕ} {S A W : Type*} (πC : TrackingPolicy k S A W)
    (s₀ : S) (w : ℕ → W) (aL : ℕ → A) (n : ℕ) :
    πC.actionSeq s₀ w aL (k + n) = πC.actTrack n s₀ (fun i ↦ w i.val) (fun j ↦ aL j.val) := by
  have hlt : ¬ k + n < k := Nat.not_lt.mpr (Nat.le_add_right k n)
  have hsub : k + n - k = n := Nat.add_sub_cancel_left k n
  simp only [TrackingPolicy.actionSeq, hlt, ↓reduceDIte]
  generalize k + n - k = m at hsub; subst hsub; rfl

/-- Canonical embedding of an ordinary infinite-horizon policy into `TrackingPolicy k S A W`. -/
noncomputable def TrackingPolicy.ofCausal (k : ℕ) {S A W : Type*} [Nonempty W]
    (πC : Policy S A W) : TrackingPolicy k S A W where
  actPrefix t s₀ u := πC.act t.val s₀ (extendFinPrefix u)
  actTrack n s₀ u _ := πC.act (k + n) s₀ (extendFinPrefix u)

/-- When `πC ∈ causalPolicies`, `TrackingPolicy.ofCausal k πC` matches `πC` at every stage. -/
theorem TrackingPolicy.ofCausal_actionSeq_eq {k : ℕ} {S A W : Type*} [Nonempty W]
    {πC : Policy S A W} (hπC : πC ∈ causalPolicies) (s₀ : S) (w : ℕ → W) (aL : ℕ → A) (t : ℕ) :
    (TrackingPolicy.ofCausal k πC).actionSeq s₀ w aL t = πC.act t s₀ w := by
  by_cases ht : t < k
  · simp only [TrackingPolicy.actionSeq_lt _ _ _ _ ht, TrackingPolicy.ofCausal]
    exact hπC t s₀ (extendFinPrefix fun i : Fin t ↦ w i.val) w fun i hi ↦
      extendFinPrefix_lt (fun j : Fin t ↦ w j.val) (by simpa using hi)
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt ht)
    simp only [TrackingPolicy.actionSeq_add, TrackingPolicy.ofCausal]
    exact hπC (k + n) s₀ (extendFinPrefix fun i : Fin (k + n) ↦ w i.val) w fun i hi ↦
      extendFinPrefix_lt (fun j : Fin (k + n) ↦ w j.val) (by simpa using hi)
private def fixedTrackingBenchmarkSeq {k : ℕ} {S A W : Type*} (πC : TrackingPolicy k S A W)
    (s₀ : S) (w : ℕ → W) : ℕ → A
  | t =>
    if ht : t < k then πC.actPrefix ⟨t, ht⟩ s₀ (fun i ↦ w i.val)
    else πC.actTrack (t - k) s₀ (fun i ↦ w i.val) fun j : Fin (t - k) ↦
      have : j.val < t := Nat.lt_of_lt_of_le j.isLt (Nat.sub_le t k)
      fixedTrackingBenchmarkSeq πC s₀ w j.val
termination_by t => t
private lemma fixedTrackingBenchmarkSeq_eq {k : ℕ} {S A W : Type*} (πC : TrackingPolicy k S A W)
    (s₀ : S) (w : ℕ → W) :
    πC.actionSeq s₀ w (fixedTrackingBenchmarkSeq πC s₀ w) = fixedTrackingBenchmarkSeq πC s₀ w := by
  funext t; conv_rhs => unfold fixedTrackingBenchmarkSeq
  by_cases ht : t < k <;> simp [TrackingPolicy.actionSeq, ht]

namespace DistDrivenSystem
section TrackingInfinite
variable {S A W : Type*}

/-- Worst-case pathwise regret of a delayed-benchmark-tracking policy `πC` against `πL`. -/
noncomputable def trackingPathRegret (sys : DistDrivenSystem S A W) {k : ℕ} (γ : ℝ) (s₀ : S)
    (πC : TrackingPolicy k S A W) (πL : Policy S A W) : ℝ :=
  sSup (Set.range fun w : ℕ → W ↦
    sys.discountedReturn γ s₀ πL w -
      sys.rawDiscountedReturn γ s₀ (πC.actionSeq s₀ w (fun t ↦ πL.act t s₀ w)) w)
lemma trackingPathRegret_def (sys : DistDrivenSystem S A W) {k : ℕ} (γ : ℝ) (s₀ : S)
    (πC : TrackingPolicy k S A W) (πL : Policy S A W) : sys.trackingPathRegret γ s₀ πC πL =
      sSup (Set.range fun w : ℕ → W ↦
        sys.discountedReturn γ s₀ πL w -
          sys.rawDiscountedReturn γ s₀ (πC.actionSeq s₀ w (fun t ↦ πL.act t s₀ w)) w) := by rfl

/-- Worst-case regret of `πC` against `lookaheadPolicies k`. -/
noncomputable def trackingWorstLookaheadRegret (sys : DistDrivenSystem S A W) {k : ℕ} (γ : ℝ)
    (s₀ : S) (πC : TrackingPolicy k S A W) : ℝ :=
  sSup ((fun πL ↦ sys.trackingPathRegret γ s₀ πC πL) '' lookaheadPolicies k)
lemma trackingWorstLookaheadRegret_def (sys : DistDrivenSystem S A W) {k : ℕ} (γ : ℝ) (s₀ : S)
    (πC : TrackingPolicy k S A W) : sys.trackingWorstLookaheadRegret γ s₀ πC =
      sSup ((fun πL ↦ sys.trackingPathRegret γ s₀ πC πL) '' lookaheadPolicies k) := by rfl

/-- Optimal infinite-horizon regret over delayed-benchmark-tracking causal policies. -/
noncomputable def optimalTrackingRegret (sys : DistDrivenSystem S A W) (γ : ℝ) (k : ℕ) (s₀ : S) :
    ℝ := sInf (Set.range fun πC : TrackingPolicy k S A W ↦ sys.trackingWorstLookaheadRegret γ s₀ πC)
lemma optimalTrackingRegret_def (sys : DistDrivenSystem S A W) (γ : ℝ) (k : ℕ) (s₀ : S) :
    sys.optimalTrackingRegret γ k s₀ =
      sInf (Set.range fun πC : TrackingPolicy k S A W ↦
        sys.trackingWorstLookaheadRegret γ s₀ πC) := by rfl
lemma bddAbove_range_trackingReturn_sub [Finite S] [Finite A] [Finite W]
    (sys : DistDrivenSystem S A W) {k : ℕ} {γ : ℝ} (hγ : |γ| < 1) (s₀ : S)
    (πC : TrackingPolicy k S A W) (πL : Policy S A W) :
    BddAbove (Set.range fun w : ℕ → W ↦
      sys.discountedReturn γ s₀ πL w -
        sys.rawDiscountedReturn γ s₀ (πC.actionSeq s₀ w (fun t ↦ πL.act t s₀ w)) w) := by
  cases nonempty_fintype S; cases nonempty_fintype A; cases nonempty_fintype W
  refine ⟨2 * (sys.rewardBound / (1 - |γ|)), ?_⟩; rintro _ ⟨w, rfl⟩
  exact sys.sub_discounted_le hγ s₀ _ _ w
lemma bddAbove_image_trackingPathRegret_lookahead [Finite S] [Finite A] [Finite W] [Nonempty W]
    (sys : DistDrivenSystem S A W) {k : ℕ} {γ : ℝ} (hγ : |γ| < 1) (s₀ : S)
    (πC : TrackingPolicy k S A W) :
    BddAbove ((fun πL ↦ sys.trackingPathRegret γ s₀ πC πL) '' lookaheadPolicies k) := by
  cases nonempty_fintype S; cases nonempty_fintype A; cases nonempty_fintype W
  refine ⟨2 * (sys.rewardBound / (1 - |γ|)), ?_⟩; rintro _ ⟨πL, _, rfl⟩
  refine csSup_le (Set.range_nonempty _) ?_; rintro _ ⟨w, rfl⟩
  exact sys.sub_discounted_le hγ s₀ _ _ w
lemma bddAbove_range_trackingHindsight [Finite S] [Finite A] [Finite W]
    (sys : DistDrivenSystem S A W) {k : ℕ} {γ : ℝ} (hγ : |γ| < 1) (s₀ : S)
    (πC : TrackingPolicy k S A W) :
    BddAbove (Set.range fun p : (ℕ → W) × (ℕ → A) ↦
      sys.rawDiscountedReturn γ s₀ p.2 p.1 -
        sys.rawDiscountedReturn γ s₀ (πC.actionSeq s₀ p.1 p.2) p.1) := by
  cases nonempty_fintype S; cases nonempty_fintype A; cases nonempty_fintype W
  refine ⟨2 * (sys.rewardBound / (1 - |γ|)), ?_⟩; rintro _ ⟨⟨w, aL⟩, rfl⟩
  exact sys.sub_discounted_le hγ s₀ aL _ w

/-- Hindsight characterization of `trackingWorstLookaheadRegret` over
$(\mathbf{w}, \mathbf{a}_{\mathrm{L}})$. -/
theorem trackingWorstLookaheadRegret_eq_hindsight [Finite S] [Finite A] [Finite W] [Nonempty A]
    [Nonempty W] (sys : DistDrivenSystem S A W) {k : ℕ} {γ : ℝ} (hγ : |γ| < 1) (s₀ : S)
    (πC : TrackingPolicy k S A W) : sys.trackingWorstLookaheadRegret γ s₀ πC =
      sSup (Set.range fun p : (ℕ → W) × (ℕ → A) ↦
        sys.rawDiscountedReturn γ s₀ p.2 p.1 -
          sys.rawDiscountedReturn γ s₀ (πC.actionSeq s₀ p.1 p.2) p.1) := by
  apply le_antisymm
  · refine csSup_le ((lookaheadPolicies_nonempty k).image _) ?_
    rintro _ ⟨πL, _, rfl⟩; refine csSup_le (Set.range_nonempty _) ?_; rintro _ ⟨w, rfl⟩
    exact le_csSup (sys.bddAbove_range_trackingHindsight hγ s₀ πC)
      ⟨(w, fun t ↦ πL.act t s₀ w), rfl⟩
  · refine csSup_le (Set.range_nonempty _) ?_; rintro _ ⟨⟨w, aL⟩, rfl⟩
    exact (le_csSup (sys.bddAbove_range_trackingReturn_sub hγ s₀ πC (Policy.const aL))
      ⟨w, rfl⟩).trans (le_csSup (sys.bddAbove_image_trackingPathRegret_lookahead hγ s₀ πC)
      ⟨Policy.const aL, const_mem_lookaheadPolicies k aL, rfl⟩)

/-- Every `TrackingPolicy` has non-negative worst-case lookahead regret. -/
theorem trackingWorstLookaheadRegret_nonneg [Finite S] [Finite A] [Finite W] [Nonempty A]
    [Nonempty W] (sys : DistDrivenSystem S A W) {k : ℕ} {γ : ℝ} (hγ : |γ| < 1) (s₀ : S)
    (πC : TrackingPolicy k S A W) : 0 ≤ sys.trackingWorstLookaheadRegret γ s₀ πC := by
  rw [sys.trackingWorstLookaheadRegret_eq_hindsight hγ s₀ πC]
  let w₀ : ℕ → W := fun _ ↦ Classical.arbitrary W
  let aL : ℕ → A := fixedTrackingBenchmarkSeq πC s₀ w₀
  calc
    (0 : ℝ) = sys.rawDiscountedReturn γ s₀ aL w₀ -
        sys.rawDiscountedReturn γ s₀ (πC.actionSeq s₀ w₀ aL) w₀ := by
      rw [fixedTrackingBenchmarkSeq_eq πC s₀ w₀, sub_self]
    _ ≤ sSup (Set.range fun p : (ℕ → W) × (ℕ → A) ↦
        sys.rawDiscountedReturn γ s₀ p.2 p.1 -
          sys.rawDiscountedReturn γ s₀ (πC.actionSeq s₀ p.1 p.2) p.1) :=
      le_csSup (sys.bddAbove_range_trackingHindsight hγ s₀ πC) ⟨(w₀, aL), rfl⟩
lemma bddBelow_range_trackingWorstLookaheadRegret [Finite S] [Finite A] [Finite W] [Nonempty A]
    [Nonempty W] (sys : DistDrivenSystem S A W) {γ : ℝ} (hγ : |γ| < 1) (k : ℕ) (s₀ : S) :
    BddBelow (Set.range fun πC : TrackingPolicy k S A W ↦
      sys.trackingWorstLookaheadRegret γ s₀ πC) := by
  refine ⟨0, ?_⟩; rintro _ ⟨πC, rfl⟩; exact sys.trackingWorstLookaheadRegret_nonneg hγ s₀ πC

/-- Optimal infinite-horizon tracking regret is non-negative. -/
theorem optimalTrackingRegret_nonneg [Finite S] [Finite A] [Finite W] [Nonempty A] [Nonempty W]
    (sys : DistDrivenSystem S A W) {γ : ℝ} (hγ : |γ| < 1) (k : ℕ) (s₀ : S) :
    0 ≤ sys.optimalTrackingRegret γ k s₀ := by
  have hne : Nonempty (TrackingPolicy k S A W) :=
    ⟨⟨fun _ _ _ ↦ Classical.arbitrary A, fun _ _ _ _ ↦ Classical.arbitrary A⟩⟩
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨πC, rfl⟩; exact sys.trackingWorstLookaheadRegret_nonneg hγ s₀ πC
lemma trackingWorstLookaheadRegret_ofCausal [Nonempty W] (sys : DistDrivenSystem S A W) (k : ℕ)
    (γ : ℝ) (s₀ : S) {πC : Policy S A W} (hπC : πC ∈ causalPolicies) :
    sys.trackingWorstLookaheadRegret γ s₀ (TrackingPolicy.ofCausal k πC) =
      sys.worstLookaheadRegret γ k s₀ πC := by
  have hact : ∀ (w : ℕ → W) (aL : ℕ → A),
      (TrackingPolicy.ofCausal k πC).actionSeq s₀ w aL = fun t ↦ πC.act t s₀ w := by
    intro w aL; funext t; exact TrackingPolicy.ofCausal_actionSeq_eq hπC s₀ w aL t
  simp [trackingWorstLookaheadRegret, worstLookaheadRegret, trackingPathRegret, pathRegret,
    discountedReturn_eq_rawDiscountedReturn, hact]

/-- Optimal tracking regret never exceeds optimal ordinary causal regret. -/
theorem optimalTrackingRegret_le_optimalRegret [Finite S] [Finite A] [Finite W] [Nonempty A]
    [Nonempty W] (sys : DistDrivenSystem S A W) {γ : ℝ} (hγ : |γ| < 1) (k : ℕ) (s₀ : S) :
    sys.optimalTrackingRegret γ k s₀ ≤ sys.optimalRegret γ k s₀ := by
  refine le_csInf (causalPolicies_nonempty.image _) ?_
  rintro _ ⟨πC, hπC, rfl⟩; dsimp only; rw [← sys.trackingWorstLookaheadRegret_ofCausal k γ s₀ hπC]
  exact csInf_le (sys.bddBelow_range_trackingWorstLookaheadRegret hγ k s₀)
    ⟨TrackingPolicy.ofCausal k πC, rfl⟩
end TrackingInfinite
end DistDrivenSystem

/-- Finite-horizon causal policy over horizon `T` with $k$-step delayed benchmark tracking. -/
@[ext] structure FiniteTrackingPolicy (T k : ℕ) (S A W : Type*) where
  /-- Prefix action rule for stages $t < k$, observing `s₀` and $w_0^{t-1}$. -/
  actPrefix : (t : Fin T) → t.val < k → S → (Fin t.val → W) → A
  /-- Delayed-tracking action rule for stages $k \le t < T$, observing `s₀`, $w_0^{t-1}$, and
  past benchmark actions $a_{\mathrm{L},0}^{t-k-1}$. -/
  actTrack : (t : Fin T) → k ≤ t.val → S → (Fin t.val → W) → (Fin (t.val - k) → A) → A

/-- Action sequence generated by a `FiniteTrackingPolicy` from `s₀` on `w` and `aL`. -/
def FiniteTrackingPolicy.actionSeq {T k : ℕ} {S A W : Type*} (πC : FiniteTrackingPolicy T k S A W)
    (s₀ : S) (w : Fin T → W) (aL : Fin T → A) (t : Fin T) : A :=
  if ht : t.val < k then
    πC.actPrefix t ht s₀ (fun i ↦ w ⟨i.val, Nat.lt_trans i.isLt t.isLt⟩)
  else
    πC.actTrack t (Nat.le_of_not_lt ht) s₀ (fun i ↦ w ⟨i.val, Nat.lt_trans i.isLt t.isLt⟩)
      (fun j ↦ aL ⟨j.val,
        Nat.lt_of_lt_of_le j.isLt (Nat.le_trans (Nat.sub_le t.val k) (Nat.le_of_lt t.isLt))⟩)
@[simp] lemma FiniteTrackingPolicy.actionSeq_lt {T k : ℕ} {S A W : Type*}
    (πC : FiniteTrackingPolicy T k S A W) (s₀ : S) (w : Fin T → W) (aL : Fin T → A) {t : Fin T}
    (ht : t.val < k) : πC.actionSeq s₀ w aL t =
      πC.actPrefix t ht s₀ (fun i ↦ w ⟨i.val, Nat.lt_trans i.isLt t.isLt⟩) := by
  simp [FiniteTrackingPolicy.actionSeq, ht]
@[simp] lemma FiniteTrackingPolicy.actionSeq_ge {T k : ℕ} {S A W : Type*}
    (πC : FiniteTrackingPolicy T k S A W) (s₀ : S) (w : Fin T → W) (aL : Fin T → A) {t : Fin T}
    (ht : k ≤ t.val) : πC.actionSeq s₀ w aL t =
      πC.actTrack t ht s₀ (fun i ↦ w ⟨i.val, Nat.lt_trans i.isLt t.isLt⟩)
        (fun j ↦ aL ⟨j.val,
          Nat.lt_of_lt_of_le j.isLt
            (Nat.le_trans (Nat.sub_le t.val k) (Nat.le_of_lt t.isLt))⟩) := by
  have hnot : ¬ t.val < k := Nat.not_lt.mpr ht; simp [FiniteTrackingPolicy.actionSeq, hnot]

/-- Canonical embedding of an ordinary `FinitePolicy` into `FiniteTrackingPolicy T k S A W`. -/
noncomputable def FiniteTrackingPolicy.ofCausal {T : ℕ} (k : ℕ) {S A W : Type*} [Nonempty W]
    (πC : FinitePolicy T S A W) : FiniteTrackingPolicy T k S A W where
  actPrefix t _ s₀ u :=
    πC.act t s₀ (fun i ↦ if hi : i.val < t.val then u ⟨i.val, hi⟩ else Classical.arbitrary W)
  actTrack t _ s₀ u _ :=
    πC.act t s₀ (fun i ↦ if hi : i.val < t.val then u ⟨i.val, hi⟩ else Classical.arbitrary W)

/-- When `πC ∈ finiteCausalPolicies T`, `FiniteTrackingPolicy.ofCausal k πC` matches `πC`. -/
theorem FiniteTrackingPolicy.ofCausal_actionSeq_eq {T k : ℕ} {S A W : Type*} [Nonempty W]
    {πC : FinitePolicy T S A W} (hπC : πC ∈ finiteCausalPolicies T) (s₀ : S) (w : Fin T → W)
    (aL : Fin T → A) (t : Fin T) :
    (FiniteTrackingPolicy.ofCausal k πC).actionSeq s₀ w aL t = πC.act t s₀ w := by
  by_cases ht : t.val < k
  · simp only [FiniteTrackingPolicy.actionSeq_lt _ _ _ _ ht, FiniteTrackingPolicy.ofCausal]
    exact hπC t s₀ _ w fun i hi ↦ by
      have hit : i.val < t.val := by simpa using hi
      simp only [hit, ↓reduceDIte, Fin.eta]
  · have hge : k ≤ t.val := Nat.le_of_not_lt ht
    simp only [FiniteTrackingPolicy.actionSeq_ge _ _ _ _ hge, FiniteTrackingPolicy.ofCausal]
    exact hπC t s₀ _ w fun i hi ↦ by
      have hit : i.val < t.val := by simpa using hi
      simp only [hit, ↓reduceDIte, Fin.eta]
private def fixedFiniteBenchmarkAux {T k : ℕ} {S A W : Type*}
    (πC : FiniteTrackingPolicy T k S A W) (s₀ : S) (w : Fin T → W) : (n : ℕ) → n < T → A
  | n, hn =>
    if ht : n < k then
      πC.actPrefix ⟨n, hn⟩ ht s₀ (fun i ↦ w ⟨i.val, Nat.lt_trans i.isLt hn⟩)
    else
      πC.actTrack ⟨n, hn⟩ (Nat.le_of_not_lt ht) s₀ (fun i ↦ w ⟨i.val, Nat.lt_trans i.isLt hn⟩)
        fun j : Fin (n - k) ↦
          have hj : j.val < n := Nat.lt_of_lt_of_le j.isLt (Nat.sub_le n k)
          fixedFiniteBenchmarkAux πC s₀ w j.val (Nat.lt_trans hj hn)
termination_by n _ => n
private def fixedFiniteBenchmarkSeq {T k : ℕ} {S A W : Type*}
    (πC : FiniteTrackingPolicy T k S A W) (s₀ : S) (w : Fin T → W) (t : Fin T) : A :=
  fixedFiniteBenchmarkAux πC s₀ w t.val t.isLt
private lemma fixedFiniteBenchmarkSeq_eq {T k : ℕ} {S A W : Type*}
    (πC : FiniteTrackingPolicy T k S A W) (s₀ : S) (w : Fin T → W) :
    πC.actionSeq s₀ w (fixedFiniteBenchmarkSeq πC s₀ w) = fixedFiniteBenchmarkSeq πC s₀ w := by
  funext ⟨n, hn⟩; simp only [fixedFiniteBenchmarkSeq]
  conv_rhs => unfold fixedFiniteBenchmarkAux
  by_cases ht : n < k <;> simp [FiniteTrackingPolicy.actionSeq, fixedFiniteBenchmarkSeq, ht]

namespace DistDrivenSystem
section TrackingFinite
variable {S A W : Type*}

/-- Finite-horizon worst-case pathwise regret of `FiniteTrackingPolicy` `πC` against `πL`. -/
noncomputable def finiteTrackingPathRegret (sys : DistDrivenSystem S A W) {T k : ℕ} (s₀ : S)
    (πC : FiniteTrackingPolicy T k S A W) (πL : FinitePolicy T S A W) : ℝ :=
  sSup (Set.range fun w : Fin T → W ↦
    sys.finiteReturn s₀ πL w -
      sys.rawFiniteReturn s₀ (πC.actionSeq s₀ w (fun t ↦ πL.act t s₀ w)) w)
lemma finiteTrackingPathRegret_def (sys : DistDrivenSystem S A W) {T k : ℕ} (s₀ : S)
    (πC : FiniteTrackingPolicy T k S A W) (πL : FinitePolicy T S A W) :
    sys.finiteTrackingPathRegret s₀ πC πL =
      sSup (Set.range fun w : Fin T → W ↦
        sys.finiteReturn s₀ πL w -
          sys.rawFiniteReturn s₀ (πC.actionSeq s₀ w (fun t ↦ πL.act t s₀ w)) w) := by rfl

/-- Worst-case regret of `FiniteTrackingPolicy` `πC` against `finiteLookaheadPolicies T k`. -/
noncomputable def finiteTrackingWorstLookaheadRegret (sys : DistDrivenSystem S A W) {T k : ℕ}
    (s₀ : S) (πC : FiniteTrackingPolicy T k S A W) : ℝ :=
  sSup ((fun πL ↦ sys.finiteTrackingPathRegret s₀ πC πL) '' finiteLookaheadPolicies T k)
lemma finiteTrackingWorstLookaheadRegret_def (sys : DistDrivenSystem S A W) {T k : ℕ} (s₀ : S)
    (πC : FiniteTrackingPolicy T k S A W) : sys.finiteTrackingWorstLookaheadRegret s₀ πC =
      sSup ((fun πL ↦ sys.finiteTrackingPathRegret s₀ πC πL) '' finiteLookaheadPolicies T k) := by
  rfl

/-- Optimal finite-horizon regret over `FiniteTrackingPolicy T k S A W`. -/
noncomputable def finiteOptimalTrackingRegret (sys : DistDrivenSystem S A W) (T k : ℕ) (s₀ : S) :
    ℝ := sInf (Set.range fun πC : FiniteTrackingPolicy T k S A W ↦
      sys.finiteTrackingWorstLookaheadRegret s₀ πC)
lemma finiteOptimalTrackingRegret_def (sys : DistDrivenSystem S A W) (T k : ℕ) (s₀ : S) :
    sys.finiteOptimalTrackingRegret T k s₀ =
      sInf (Set.range fun πC : FiniteTrackingPolicy T k S A W ↦
        sys.finiteTrackingWorstLookaheadRegret s₀ πC) := by rfl
lemma bddAbove_range_finiteTrackingReturn_sub [Finite S] [Finite A] [Finite W]
    (sys : DistDrivenSystem S A W) {T k : ℕ} (s₀ : S) (πC : FiniteTrackingPolicy T k S A W)
    (πL : FinitePolicy T S A W) :
    BddAbove (Set.range fun w : Fin T → W ↦
      sys.finiteReturn s₀ πL w -
        sys.rawFiniteReturn s₀ (πC.actionSeq s₀ w (fun t ↦ πL.act t s₀ w)) w) := by
  cases nonempty_fintype S; cases nonempty_fintype A; cases nonempty_fintype W
  refine ⟨2 * (T * sys.rewardBound), ?_⟩; rintro _ ⟨w, rfl⟩
  exact sys.sub_finiteReturn_le s₀ _ _ w
lemma bddAbove_image_finiteTrackingPathRegret_lookahead [Finite S] [Finite A] [Finite W]
    [Nonempty W] (sys : DistDrivenSystem S A W) {T k : ℕ} (s₀ : S)
    (πC : FiniteTrackingPolicy T k S A W) :
    BddAbove
      ((fun πL ↦ sys.finiteTrackingPathRegret s₀ πC πL) '' finiteLookaheadPolicies T k) := by
  cases nonempty_fintype S; cases nonempty_fintype A; cases nonempty_fintype W
  refine ⟨2 * (T * sys.rewardBound), ?_⟩; rintro _ ⟨πL, _, rfl⟩
  refine csSup_le (Set.range_nonempty _) ?_; rintro _ ⟨w, rfl⟩
  exact sys.sub_finiteReturn_le s₀ _ _ w
lemma bddAbove_range_finiteTrackingHindsight [Finite S] [Finite A] [Finite W]
    (sys : DistDrivenSystem S A W) {T k : ℕ} (s₀ : S) (πC : FiniteTrackingPolicy T k S A W) :
    BddAbove (Set.range fun p : (Fin T → W) × (Fin T → A) ↦
      sys.rawFiniteReturn s₀ p.2 p.1 -
        sys.rawFiniteReturn s₀ (πC.actionSeq s₀ p.1 p.2) p.1) := by
  cases nonempty_fintype S; cases nonempty_fintype A; cases nonempty_fintype W
  refine ⟨2 * (T * sys.rewardBound), ?_⟩; rintro _ ⟨⟨w, aL⟩, rfl⟩
  exact sys.sub_finiteReturn_le s₀ aL _ w

/-- Hindsight characterization of `finiteTrackingWorstLookaheadRegret` over
$(w_0^{T-1}, a_{\mathrm{L},0}^{T-1})$. -/
theorem finiteTrackingWorstLookaheadRegret_eq_hindsight [Finite S] [Finite A] [Finite W]
    [Nonempty A] [Nonempty W] (sys : DistDrivenSystem S A W) {T k : ℕ} (s₀ : S)
    (πC : FiniteTrackingPolicy T k S A W) : sys.finiteTrackingWorstLookaheadRegret s₀ πC =
      sSup (Set.range fun p : (Fin T → W) × (Fin T → A) ↦
        sys.rawFiniteReturn s₀ p.2 p.1 -
          sys.rawFiniteReturn s₀ (πC.actionSeq s₀ p.1 p.2) p.1) := by
  apply le_antisymm
  · refine csSup_le ((finiteLookaheadPolicies_nonempty T k).image _) ?_
    rintro _ ⟨πL, _, rfl⟩; refine csSup_le (Set.range_nonempty _) ?_; rintro _ ⟨w, rfl⟩
    exact le_csSup (sys.bddAbove_range_finiteTrackingHindsight s₀ πC)
      ⟨(w, fun t ↦ πL.act t s₀ w), rfl⟩
  · refine csSup_le (Set.range_nonempty _) ?_; rintro _ ⟨⟨w, aL⟩, rfl⟩
    exact (le_csSup (sys.bddAbove_range_finiteTrackingReturn_sub s₀ πC (FinitePolicy.const aL))
      ⟨w, rfl⟩).trans (le_csSup (sys.bddAbove_image_finiteTrackingPathRegret_lookahead s₀ πC)
      ⟨FinitePolicy.const aL, const_mem_finiteLookaheadPolicies k aL, rfl⟩)

/-- Every `FiniteTrackingPolicy` has non-negative worst-case lookahead regret. -/
theorem finiteTrackingWorstLookaheadRegret_nonneg [Finite S] [Finite A] [Finite W] [Nonempty A]
    [Nonempty W] (sys : DistDrivenSystem S A W) {T k : ℕ} (s₀ : S)
    (πC : FiniteTrackingPolicy T k S A W) :
    0 ≤ sys.finiteTrackingWorstLookaheadRegret s₀ πC := by
  rw [sys.finiteTrackingWorstLookaheadRegret_eq_hindsight s₀ πC]
  let w₀ : Fin T → W := fun _ ↦ Classical.arbitrary W
  let aL : Fin T → A := fixedFiniteBenchmarkSeq πC s₀ w₀
  calc
    (0 : ℝ) = sys.rawFiniteReturn s₀ aL w₀ -
        sys.rawFiniteReturn s₀ (πC.actionSeq s₀ w₀ aL) w₀ := by
      rw [fixedFiniteBenchmarkSeq_eq πC s₀ w₀, sub_self]
    _ ≤ sSup (Set.range fun p : (Fin T → W) × (Fin T → A) ↦
        sys.rawFiniteReturn s₀ p.2 p.1 -
          sys.rawFiniteReturn s₀ (πC.actionSeq s₀ p.1 p.2) p.1) :=
      le_csSup (sys.bddAbove_range_finiteTrackingHindsight s₀ πC) ⟨(w₀, aL), rfl⟩
lemma bddBelow_range_finiteTrackingWorstLookaheadRegret [Finite S] [Finite A] [Finite W]
    [Nonempty A] [Nonempty W] (sys : DistDrivenSystem S A W) (T k : ℕ) (s₀ : S) :
    BddBelow (Set.range fun πC : FiniteTrackingPolicy T k S A W ↦
      sys.finiteTrackingWorstLookaheadRegret s₀ πC) := by
  refine ⟨0, ?_⟩; rintro _ ⟨πC, rfl⟩; exact sys.finiteTrackingWorstLookaheadRegret_nonneg s₀ πC

/-- Optimal finite-horizon tracking regret is non-negative. -/
theorem finiteOptimalTrackingRegret_nonneg [Finite S] [Finite A] [Finite W] [Nonempty A]
    [Nonempty W] (sys : DistDrivenSystem S A W) (T k : ℕ) (s₀ : S) :
    0 ≤ sys.finiteOptimalTrackingRegret T k s₀ := by
  have hne : Nonempty (FiniteTrackingPolicy T k S A W) :=
    ⟨⟨fun _ _ _ _ ↦ Classical.arbitrary A, fun _ _ _ _ _ ↦ Classical.arbitrary A⟩⟩
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨πC, rfl⟩; exact sys.finiteTrackingWorstLookaheadRegret_nonneg s₀ πC
lemma finiteTrackingWorstLookaheadRegret_ofCausal [Nonempty W] (sys : DistDrivenSystem S A W)
    {T : ℕ} (k : ℕ) (s₀ : S) {πC : FinitePolicy T S A W} (hπC : πC ∈ finiteCausalPolicies T) :
    sys.finiteTrackingWorstLookaheadRegret s₀ (FiniteTrackingPolicy.ofCausal k πC) =
      sys.finiteWorstLookaheadRegret k s₀ πC := by
  have hact : ∀ (w : Fin T → W) (aL : Fin T → A),
      (FiniteTrackingPolicy.ofCausal k πC).actionSeq s₀ w aL = fun t ↦ πC.act t s₀ w := by
    intro w aL; funext t; exact FiniteTrackingPolicy.ofCausal_actionSeq_eq hπC s₀ w aL t
  simp [finiteTrackingWorstLookaheadRegret, finiteWorstLookaheadRegret, finiteTrackingPathRegret,
    finitePathRegret, finiteReturn_def, hact]

/-- Optimal finite-horizon tracking regret never exceeds optimal ordinary causal regret. -/
theorem finiteOptimalTrackingRegret_le_finiteOptimalRegret [Finite S] [Finite A] [Finite W]
    [Nonempty A] [Nonempty W] (sys : DistDrivenSystem S A W) (T k : ℕ) (s₀ : S) :
    sys.finiteOptimalTrackingRegret T k s₀ ≤ sys.finiteOptimalRegret T k s₀ := by
  refine le_csInf ((finiteCausalPolicies_nonempty T).image _) ?_
  rintro _ ⟨πC, hπC, rfl⟩; dsimp only
  rw [← sys.finiteTrackingWorstLookaheadRegret_ofCausal k s₀ hπC]
  exact csInf_le (sys.bddBelow_range_finiteTrackingWorstLookaheadRegret T k s₀)
    ⟨FiniteTrackingPolicy.ofCausal k πC, rfl⟩
end TrackingFinite
end DistDrivenSystem

/-! ### 5. Tracking DP state space, aligned regret, and pathwise decompositions -/

/-- Augmented tracking DP state space $\mathcal{X} = \mathcal{S} \times \mathcal{S} \times
\mathcal{W}^k$. -/
abbrev TrackingState (S W : Type*) (k : ℕ) : Type _ := S × S × (Fin k → W)

/-- Oldest disturbance driving the delayed benchmark transition: `buf 0` if $k > 0$, else `w`. -/
def headDisturbance {W : Type*} {k : ℕ} (buf : Fin k → W) (w : W) : W :=
  Fin.snoc (α := fun _ ↦ W) buf w 0
lemma headDisturbance_def {W : Type*} {k : ℕ} (buf : Fin k → W) (w : W) :
    headDisturbance buf w = Fin.snoc (α := fun _ ↦ W) buf w 0 := by rfl
@[simp] lemma headDisturbance_zero {W : Type*} (buf : Fin 0 → W) (w : W) :
    headDisturbance buf w = w := by
  change Fin.snoc (α := fun _ ↦ W) buf w (Fin.last 0) = w
  exact Fin.snoc_last (α := fun _ ↦ W) w buf
@[simp] lemma headDisturbance_pos {W : Type*} {k : ℕ} (hk : 0 < k) (buf : Fin k → W) (w : W) :
    headDisturbance buf w = buf ⟨0, hk⟩ := by
  have h0 : (0 : Fin (k + 1)) = (⟨0, hk⟩ : Fin k).castSucc := by ext; simp
  rw [headDisturbance, h0, Fin.snoc_castSucc]

/-- Sliding disturbance buffer update $w_1^{k-1} \# w$. -/
def shiftBuffer {W : Type*} {k : ℕ} (buf : Fin k → W) (w : W) : Fin k → W :=
  Fin.tail (α := fun _ ↦ W) (Fin.snoc (α := fun _ ↦ W) buf w)
lemma shiftBuffer_def {W : Type*} {k : ℕ} (buf : Fin k → W) (w : W) :
    shiftBuffer buf w = Fin.tail (α := fun _ ↦ W) (Fin.snoc (α := fun _ ↦ W) buf w) := by rfl
@[simp] lemma shiftBuffer_apply {W : Type*} {k : ℕ} (buf : Fin k → W) (w : W) (i : Fin k) :
    shiftBuffer buf w i = if hi : i.val + 1 < k then buf ⟨i.val + 1, hi⟩ else w := by
  simp only [shiftBuffer, Fin.tail]; split_ifs with hi
  · have hsucc : i.succ = (⟨i.val + 1, hi⟩ : Fin k).castSucc := by ext; simp
    rw [hsucc, Fin.snoc_castSucc]
  · have hlast : i.succ = Fin.last k := by ext; simp; omega
    rw [hlast, Fin.snoc_last]

namespace DistDrivenSystem
section Decompositions
variable {S A W : Type*}

/-- Tracking dynamic-programming transition map $F(x, a^{\mathrm{C}}, a^{\mathrm{L}}, w)$. -/
def trackingStep (sys : DistDrivenSystem S A W) {k : ℕ} (x : TrackingState S W k) (aC aL : A)
    (w : W) : TrackingState S W k :=
  (sys.step x.1 aC w, sys.step x.2.1 aL (headDisturbance x.2.2 w), shiftBuffer x.2.2 w)
lemma trackingStep_def (sys : DistDrivenSystem S A W) {k : ℕ} (x : TrackingState S W k)
    (aC aL : A) (w : W) : sys.trackingStep x aC aL w =
      (sys.step x.1 aC w, sys.step x.2.1 aL (headDisturbance x.2.2 w), shiftBuffer x.2.2 w) := by
  rfl
@[simp] lemma trackingStep_fst (sys : DistDrivenSystem S A W) {k : ℕ} (x : TrackingState S W k)
    (aC aL : A) (w : W) : (sys.trackingStep x aC aL w).1 = sys.step x.1 aC w := by rfl
@[simp] lemma trackingStep_snd_fst (sys : DistDrivenSystem S A W) {k : ℕ} (x : TrackingState S W k)
    (aC aL : A) (w : W) :
    (sys.trackingStep x aC aL w).2.1 = sys.step x.2.1 aL (headDisturbance x.2.2 w) := by rfl
@[simp] lemma trackingStep_snd_snd (sys : DistDrivenSystem S A W) {k : ℕ} (x : TrackingState S W k)
    (aC aL : A) (w : W) : (sys.trackingStep x aC aL w).2.2 = shiftBuffer x.2.2 w := by rfl

/-- Information-aligned immediate regret $\rho(x, a^{\mathrm{C}}, a^{\mathrm{L}}, w)$. -/
noncomputable def alignedRegret (sys : DistDrivenSystem S A W) {k : ℕ} (γ : ℝ)
    (x : TrackingState S W k) (aC aL : A) (w : W) : ℝ :=
  sys.reward x.2.1 aL (headDisturbance x.2.2 w) - γ ^ k * sys.reward x.1 aC w
lemma alignedRegret_def (sys : DistDrivenSystem S A W) {k : ℕ} (γ : ℝ) (x : TrackingState S W k)
    (aC aL : A) (w : W) : sys.alignedRegret γ x aC aL w =
      sys.reward x.2.1 aL (headDisturbance x.2.2 w) - γ ^ k * sys.reward x.1 aC w := by rfl
lemma abs_alignedRegret_le [Fintype S] [Fintype A] [Fintype W] (sys : DistDrivenSystem S A W)
    {k : ℕ} (γ : ℝ) (x : TrackingState S W k) (aC aL : A) (w : W) :
    |sys.alignedRegret γ x aC aL w| ≤ (1 + |γ| ^ k) * sys.rewardBound := by
  rw [alignedRegret_def]
  have h1 := sys.abs_reward_le_rewardBound x.2.1 aL (headDisturbance x.2.2 w)
  have h2 := mul_le_mul_of_nonneg_left (sys.abs_reward_le_rewardBound x.1 aC w)
    (pow_nonneg (abs_nonneg γ) k)
  have hsub := abs_sub (sys.reward x.2.1 aL (headDisturbance x.2.2 w)) (γ ^ k * sys.reward x.1 aC w)
  rw [abs_mul, abs_pow] at hsub
  have hring : (1 + |γ| ^ k) * sys.rewardBound = sys.rewardBound + |γ| ^ k * sys.rewardBound := by
    ring
  linarith

/-- Trajectory on `TrackingState S W k` starting at stage $k$ from $(s_k^{\mathrm{C}}, s_0,
w_0^{k-1})$ and evolving via `trackingStep`. -/
def trackingTraj (sys : DistDrivenSystem S A W) (k : ℕ) (s₀ : S) (aC aL : ℕ → A) (w : ℕ → W) :
    ℕ → TrackingState S W k
  | 0 => (sys.rawStateTraj s₀ aC w k, s₀, fun i ↦ w i.val)
  | n + 1 => sys.trackingStep (sys.trackingTraj k s₀ aC aL w n) (aC (k + n)) (aL n) (w (k + n))
@[simp] lemma trackingTraj_zero (sys : DistDrivenSystem S A W) (k : ℕ) (s₀ : S) (aC aL : ℕ → A)
    (w : ℕ → W) :
    sys.trackingTraj k s₀ aC aL w 0 = (sys.rawStateTraj s₀ aC w k, s₀, fun i ↦ w i.val) := by rfl
@[simp] lemma trackingTraj_succ (sys : DistDrivenSystem S A W) (k : ℕ) (s₀ : S) (aC aL : ℕ → A)
    (w : ℕ → W) (n : ℕ) : sys.trackingTraj k s₀ aC aL w (n + 1) =
      sys.trackingStep (sys.trackingTraj k s₀ aC aL w n) (aC (k + n)) (aL n) (w (k + n)) := by rfl
private lemma headDisturbance_window (k n : ℕ) (w : ℕ → W) :
    headDisturbance (fun i : Fin k ↦ w (n + i.val)) (w (k + n)) = w n := by
  rcases Nat.eq_zero_or_pos k with rfl | hk <;> simp [*]
private lemma shiftBuffer_window (k n : ℕ) (w : ℕ → W) :
    shiftBuffer (fun i : Fin k ↦ w (n + i.val)) (w (k + n)) =
      fun i : Fin k ↦ w (n + 1 + i.val) := by
  funext i; simp only [shiftBuffer_apply]; split_ifs with hi <;> exact congrArg w (by omega)

/-- Closed-form formula for `trackingTraj`: at step `n`, it holds
$(s_{k+n}^{\mathrm{C}}, s_n^{\mathrm{L}}, w_n^{n+k-1})$. -/
theorem trackingTraj_eq (sys : DistDrivenSystem S A W) (k : ℕ) (s₀ : S) (aC aL : ℕ → A)
    (w : ℕ → W) (n : ℕ) : sys.trackingTraj k s₀ aC aL w n =
      (sys.rawStateTraj s₀ aC w (k + n), sys.rawStateTraj s₀ aL w n,
        fun i : Fin k ↦ w (n + i.val)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [trackingTraj_succ, ih, trackingStep_def, headDisturbance_window, shiftBuffer_window]
    have hk : k + n + 1 = k + (n + 1) := Nat.add_assoc k n 1; simp [← hk]
lemma alignedRegret_trackingTraj (sys : DistDrivenSystem S A W) (k : ℕ) (γ : ℝ) (s₀ : S)
    (aC aL : ℕ → A) (w : ℕ → W) (n : ℕ) :
    sys.alignedRegret γ (sys.trackingTraj k s₀ aC aL w n) (aC (k + n)) (aL n) (w (k + n)) =
      sys.rawStageReward s₀ aL w n - γ ^ k * sys.rawStageReward s₀ aC w (k + n) := by
  rw [trackingTraj_eq, alignedRegret_def, headDisturbance_window]; rfl

/-- Summability of the discounted aligned-regret series along `trackingTraj` when $|\gamma| < 1$. -/
theorem summable_discounted_alignedRegret [Finite S] [Finite A] [Finite W]
    (sys : DistDrivenSystem S A W) (k : ℕ) {γ : ℝ} (hγ : |γ| < 1) (s₀ : S) (aC aL : ℕ → A)
    (w : ℕ → W) : Summable (fun n : ℕ ↦
      γ ^ n * sys.alignedRegret γ (sys.trackingTraj k s₀ aC aL w n)
        (aC (k + n)) (aL n) (w (k + n))) := by
  have hfL := sys.summable_discounted_rawStageReward hγ s₀ aL w
  have hfC := (summable_nat_add_iff k).mpr (sys.summable_discounted_rawStageReward hγ s₀ aC w)
  refine (hfL.sub hfC).congr fun n ↦ ?_
  rw [alignedRegret_trackingTraj, Nat.add_comm n k, pow_add]; ring

/-- Infinite-horizon pathwise return-difference decomposition into the $k$-step causal prefix loss
and the discounted series of aligned stage regrets. -/
theorem rawDiscountedReturn_sub_eq_prefix_add_aligned [Finite S] [Finite A] [Finite W]
    (sys : DistDrivenSystem S A W) (k : ℕ) {γ : ℝ} (hγ : |γ| < 1) (s₀ : S) (aC aL : ℕ → A)
    (w : ℕ → W) : sys.rawDiscountedReturn γ s₀ aL w - sys.rawDiscountedReturn γ s₀ aC w =
      -(∑ t ∈ Finset.range k, γ ^ t * sys.rawStageReward s₀ aC w t) +
        ∑' n, γ ^ n * sys.alignedRegret γ (sys.trackingTraj k s₀ aC aL w n)
          (aC (k + n)) (aL n) (w (k + n)) := by
  have hfL := sys.summable_discounted_rawStageReward hγ s₀ aL w
  have hfC := sys.summable_discounted_rawStageReward hγ s₀ aC w
  have hfC_shift := (summable_nat_add_iff k).mpr hfC
  have hsplit := hfC.sum_add_tsum_nat_add k
  have hterm :
      (fun n : ℕ ↦ γ ^ n * sys.alignedRegret γ (sys.trackingTraj k s₀ aC aL w n)
        (aC (k + n)) (aL n) (w (k + n))) =
      fun n : ℕ ↦ γ ^ n * sys.rawStageReward s₀ aL w n -
        γ ^ (n + k) * sys.rawStageReward s₀ aC w (n + k) := by
    funext n; rw [alignedRegret_trackingTraj, Nat.add_comm n k, pow_add]; ring
  rw [hterm, hfL.tsum_sub hfC_shift, rawDiscountedReturn_def, rawDiscountedReturn_def, ← hsplit]
  ring

/-- Tracking DP state $(s_t^{\mathrm{C}}, s_{t-k}^{\mathrm{L}}, w_{t-k}^{t-1})$ at stage $t$
($k \le t \le T$) along finite-horizon trajectories. -/
def finiteTrackingStateAt (sys : DistDrivenSystem S A W) {T : ℕ} (k : ℕ) (s₀ : S)
    (aC aL : Fin T → A) (w : Fin T → W) (t : ℕ) (htk : k ≤ t) (htT : t ≤ T) :
    TrackingState S W k :=
  (sys.rawFiniteStateTraj s₀ aC w ⟨t, Nat.lt_succ_of_le htT⟩,
   sys.rawFiniteStateTraj s₀ aL w ⟨t - k, Nat.lt_succ_of_le (Nat.le_trans (Nat.sub_le t k) htT)⟩,
   fun i : Fin k ↦ w ⟨t - k + i.val, by omega⟩)
@[simp] lemma finiteTrackingStateAt_init (sys : DistDrivenSystem S A W) {T : ℕ} (k : ℕ)
    (hkT : k ≤ T) (s₀ : S) (aC aL : Fin T → A) (w : Fin T → W) :
    sys.finiteTrackingStateAt k s₀ aC aL w k (le_refl k) hkT =
      (sys.rawFiniteStateTraj s₀ aC w ⟨k, Nat.lt_succ_of_le hkT⟩, s₀,
       fun i : Fin k ↦ w ⟨i.val, Nat.lt_of_lt_of_le i.isLt hkT⟩) := by
  ext <;> simp [finiteTrackingStateAt]

/-- One-step transition of `finiteTrackingStateAt` via `trackingStep` for $k \le t < T$. -/
theorem finiteTrackingStateAt_succ (sys : DistDrivenSystem S A W) {T : ℕ} (k : ℕ) (s₀ : S)
    (aC aL : Fin T → A) (w : Fin T → W) {t : ℕ} (htk : k ≤ t) (ht : t < T) :
    sys.finiteTrackingStateAt k s₀ aC aL w (t + 1) (Nat.le_succ_of_le htk)
        (Nat.succ_le_of_lt ht) =
      sys.trackingStep (sys.finiteTrackingStateAt k s₀ aC aL w t htk (Nat.le_of_lt ht))
        (aC ⟨t, ht⟩) (aL ⟨t - k, by omega⟩) (w ⟨t, ht⟩) := by
  have hhead : headDisturbance (fun i : Fin k ↦ w ⟨t - k + i.val, by omega⟩) (w ⟨t, ht⟩) =
      w ⟨t - k, by omega⟩ := by rcases Nat.eq_zero_or_pos k with rfl | hk <;> simp [*]
  have hshift : shiftBuffer (fun i : Fin k ↦ w ⟨t - k + i.val, by omega⟩) (w ⟨t, ht⟩) =
      fun i : Fin k ↦ w ⟨t + 1 - k + i.val, by omega⟩ := by
    funext i; simp only [shiftBuffer_apply]
    split_ifs with hi <;> exact congrArg w (by ext; simp; omega)
  have hcSucc : (⟨t + 1, Nat.lt_succ_of_le (Nat.succ_le_of_lt ht)⟩ : Fin (T + 1)) =
      (⟨t, ht⟩ : Fin T).succ := rfl
  have hlSucc :
      (⟨t + 1 - k,
        Nat.lt_succ_of_le (Nat.le_trans (Nat.sub_le (t + 1) k) (Nat.succ_le_of_lt ht))⟩ :
          Fin (T + 1)) = (⟨t - k, by omega⟩ : Fin T).succ := by ext; simp; omega
  simp only [finiteTrackingStateAt, trackingStep_def, hhead, hshift, hcSucc, hlSucc,
    rawFiniteStateTraj_succ]
  rfl
lemma alignedRegret_finiteTrackingStateAt (sys : DistDrivenSystem S A W) {T : ℕ} (k : ℕ) (s₀ : S)
    (aC aL : Fin T → A) (w : Fin T → W) {t : ℕ} (htk : k ≤ t) (ht : t < T) :
    sys.alignedRegret 1 (sys.finiteTrackingStateAt k s₀ aC aL w t htk (Nat.le_of_lt ht))
        (aC ⟨t, ht⟩) (aL ⟨t - k, by omega⟩) (w ⟨t, ht⟩) =
      sys.reward (sys.rawFiniteStateTraj s₀ aL w (⟨t - k, by omega⟩ : Fin T).castSucc)
          (aL ⟨t - k, by omega⟩) (w ⟨t - k, by omega⟩) -
        sys.reward (sys.rawFiniteStateTraj s₀ aC w (⟨t, ht⟩ : Fin T).castSucc)
          (aC ⟨t, ht⟩) (w ⟨t, ht⟩) := by
  have hhead : headDisturbance (fun i : Fin k ↦ w ⟨t - k + i.val, by omega⟩) (w ⟨t, ht⟩) =
      w ⟨t - k, by omega⟩ := by rcases Nat.eq_zero_or_pos k with rfl | hk <;> simp [*]
  simp [finiteTrackingStateAt, alignedRegret_def, hhead]
private lemma sum_fin_split {T : ℕ} (m : ℕ) (hm : m ≤ T) (f : Fin T → ℝ) :
    ∑ t : Fin T, f t =
      (∑ i : Fin m, f ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩) +
        ∑ j : Fin (T - m), f ⟨m + j.val, by omega⟩ := by
  let e : Fin m ⊕ Fin (T - m) ≃ Fin T :=
    (finSumFinEquiv (m := m) (n := T - m)).trans (finCongr (Nat.add_sub_of_le hm))
  rw [← Equiv.sum_comp e f, Fintype.sum_sum_type]; rfl

/-- Finite-horizon pathwise return-difference decomposition (`k ≤ T`) into aligned stage regrets
over $k \le t < T$, benchmark tail sum over $T - k \le i < T$, and causal prefix sum over
$0 \le j < k$. -/
theorem rawFiniteReturn_sub_eq_aligned_add_tail_sub_prefix (sys : DistDrivenSystem S A W)
    {T k : ℕ} (hkT : k ≤ T) (s₀ : S) (aC aL : Fin T → A) (w : Fin T → W) :
    sys.rawFiniteReturn s₀ aL w - sys.rawFiniteReturn s₀ aC w =
      (∑ n : Fin (T - k),
        sys.alignedRegret 1
          (sys.finiteTrackingStateAt k s₀ aC aL w (k + n.val) (Nat.le_add_right k n.val)
            (by omega))
          (aC ⟨k + n.val, by omega⟩) (aL ⟨n.val, by omega⟩) (w ⟨k + n.val, by omega⟩)) +
        (∑ m : Fin k,
          sys.reward (sys.rawFiniteStateTraj s₀ aL w (⟨T - k + m.val, by omega⟩ : Fin T).castSucc)
            (aL ⟨T - k + m.val, by omega⟩) (w ⟨T - k + m.val, by omega⟩)) -
        (∑ j : Fin k,
          sys.reward (sys.rawFiniteStateTraj s₀ aC w
              (⟨j.val, Nat.lt_of_lt_of_le j.isLt hkT⟩ : Fin T).castSucc)
            (aC ⟨j.val, Nat.lt_of_lt_of_le j.isLt hkT⟩)
            (w ⟨j.val, Nat.lt_of_lt_of_le j.isLt hkT⟩)) := by
  let rL : Fin T → ℝ := fun t ↦ sys.reward (sys.rawFiniteStateTraj s₀ aL w t.castSucc) (aL t) (w t)
  let rC : Fin T → ℝ := fun t ↦ sys.reward (sys.rawFiniteStateTraj s₀ aC w t.castSucc) (aC t) (w t)
  have hL : sys.rawFiniteReturn s₀ aL w =
      (∑ n : Fin (T - k), rL ⟨n.val, by omega⟩) + ∑ m : Fin k, rL ⟨T - k + m.val, by omega⟩ := by
    rw [rawFiniteReturn_def, sum_fin_split (T - k) (Nat.sub_le T k) rL]; congr 1
    refine Finset.sum_equiv (finCongr (Nat.sub_sub_self hkT)) (fun _ ↦ by simp) fun i _ ↦ ?_
    exact congrArg rL (Fin.ext (by simp))
  have hC := sum_fin_split k hkT rC
  have halign :
      (∑ n : Fin (T - k),
        sys.alignedRegret 1
          (sys.finiteTrackingStateAt k s₀ aC aL w (k + n.val) (Nat.le_add_right k n.val)
            (by omega))
          (aC ⟨k + n.val, by omega⟩) (aL ⟨n.val, by omega⟩) (w ⟨k + n.val, by omega⟩)) =
        (∑ n : Fin (T - k), rL ⟨n.val, by omega⟩) -
          ∑ n : Fin (T - k), rC ⟨k + n.val, by omega⟩ := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun n _ ↦ ?_
    have h := sys.alignedRegret_finiteTrackingStateAt k s₀ aC aL w
      (Nat.le_add_right k n.val) (show k + n.val < T by omega)
    have hfin : (⟨k + n.val - k, by omega⟩ : Fin T) = ⟨n.val, by omega⟩ :=
      Fin.ext (Nat.add_sub_cancel_left k n.val)
    simpa [rL, rC, hfin] using h
  rw [hL, rawFiniteReturn_def, hC, halign]; ring
lemma rawFiniteStateTraj_shift (sys : DistDrivenSystem S A W) {T m k : ℕ} (hmk : m + k ≤ T)
    (s₀ : S) (aSeq : Fin T → A) (w : Fin T → W) (j : Fin (k + 1)) :
    sys.rawFiniteStateTraj s₀ aSeq w ⟨m + j.val, by omega⟩ =
      sys.rawFiniteStateTraj (sys.rawFiniteStateTraj s₀ aSeq w ⟨m, by omega⟩)
        (fun i : Fin k ↦ aSeq ⟨m + i.val, by omega⟩)
        (fun i : Fin k ↦ w ⟨m + i.val, by omega⟩) j := by
  induction j using Fin.induction with
  | zero => simp only [Fin.val_zero, Nat.add_zero, rawFiniteStateTraj_zero]
  | succ j ih =>
    have hsucc : (⟨m + (j.succ).val, by omega⟩ : Fin (T + 1)) =
        (⟨m + j.val, by omega⟩ : Fin T).succ := by ext; simp [Nat.add_assoc]
    rw [hsucc, rawFiniteStateTraj_succ, rawFiniteStateTraj_succ, ← ih]; rfl

/-- The benchmark tail sum over $T - k \le i < T$ equals the $k$-step `rawFiniteReturn` from
terminal benchmark tracking state $s_{T-k}^{\mathrm{L}}$ on terminal buffer $w_{T-k}^{T-1}$. -/
theorem tail_sum_eq_rawFiniteReturn (sys : DistDrivenSystem S A W) {T k : ℕ} (hkT : k ≤ T)
    (s₀ : S) (aC aL : Fin T → A) (w : Fin T → W) :
    (∑ m : Fin k,
        sys.reward (sys.rawFiniteStateTraj s₀ aL w (⟨T - k + m.val, by omega⟩ : Fin T).castSucc)
          (aL ⟨T - k + m.val, by omega⟩) (w ⟨T - k + m.val, by omega⟩)) =
      sys.rawFiniteReturn
        (sys.finiteTrackingStateAt k s₀ aC aL w T hkT (le_refl T)).2.1
        (fun m : Fin k ↦ aL ⟨T - k + m.val, by omega⟩)
        (sys.finiteTrackingStateAt k s₀ aC aL w T hkT (le_refl T)).2.2 := by
  rw [rawFiniteReturn_def]; refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hshift := sys.rawFiniteStateTraj_shift (m := T - k) (k := k) (by omega) s₀ aL w m.castSucc
  simp only [finiteTrackingStateAt]
  exact congrArg (fun s ↦ sys.reward s (aL ⟨T - k + m.val, by omega⟩)
    (w ⟨T - k + m.val, by omega⟩)) hshift
end Decompositions
end DistDrivenSystem

export DistDrivenSystem (rawStateTraj rawStateTraj_zero rawStateTraj_succ rawStateTraj_congr
  rawStageReward rawStageReward_def rawStageReward_zero rawStageReward_congr rewardBound
  rewardBound_def rewardBound_nonneg abs_reward_le_rewardBound abs_rawStageReward_le_rewardBound
  rawDiscountedReturn rawDiscountedReturn_def summable_discounted_rawStageReward
  abs_rawDiscountedReturn_le stateTraj stateTraj_def stateTraj_zero stateTraj_succ stateTraj_const
  stageReward stageReward_def stageReward_eq_rawStageReward stageReward_zero stageReward_const
  discountedReturn discountedReturn_def discountedReturn_eq_rawDiscountedReturn
  discountedReturn_const summable_discounted_stageReward abs_discountedReturn_le
  stateTraj_congr_of_causal pathRegret pathRegret_def worstLookaheadRegret
  worstLookaheadRegret_def optimalRegret optimalRegret_def bddAbove_range_discountedReturn_sub
  discountedReturn_sub_le_pathRegret pathRegret_self bddAbove_image_pathRegret_lookaheadPolicies
  pathRegret_le_worstLookaheadRegret worstLookaheadRegret_nonneg
  bddBelow_image_worstLookaheadRegret_causalPolicies optimalRegret_le_worstLookaheadRegret
  optimalRegret_nonneg bddAbove_range_hindsight worstLookaheadRegret_eq_hindsight
  rawFiniteStateTraj rawFiniteStateTraj_zero rawFiniteStateTraj_succ rawFiniteStateTraj_congr
  rawFiniteStateTraj_eq_rawStateTraj rawFiniteReturn rawFiniteReturn_def abs_rawFiniteReturn_le
  finiteStateTraj finiteStateTraj_def finiteStateTraj_zero finiteStateTraj_succ
  finiteStateTraj_const finiteReturn finiteReturn_def finiteReturn_const abs_finiteReturn_le
  finitePathRegret finitePathRegret_def finiteWorstLookaheadRegret finiteWorstLookaheadRegret_def
  finiteOptimalRegret finiteOptimalRegret_def bddAbove_range_finiteReturn_sub
  finiteReturn_sub_le_finitePathRegret finitePathRegret_self
  bddAbove_image_finitePathRegret_lookahead finitePathRegret_le_finiteWorstLookaheadRegret
  finiteWorstLookaheadRegret_nonneg bddBelow_image_finiteWorstLookaheadRegret_causal
  finiteOptimalRegret_nonneg bddAbove_range_finiteHindsight
  finiteWorstLookaheadRegret_eq_hindsight finiteOptimalRegret_eq_inf_sup_infinitePolicies
  trackingPathRegret trackingPathRegret_def trackingWorstLookaheadRegret
  trackingWorstLookaheadRegret_def optimalTrackingRegret optimalTrackingRegret_def
  bddAbove_range_trackingReturn_sub bddAbove_image_trackingPathRegret_lookahead
  bddAbove_range_trackingHindsight trackingWorstLookaheadRegret_eq_hindsight
  trackingWorstLookaheadRegret_nonneg bddBelow_range_trackingWorstLookaheadRegret
  optimalTrackingRegret_nonneg trackingWorstLookaheadRegret_ofCausal
  optimalTrackingRegret_le_optimalRegret finiteTrackingPathRegret finiteTrackingPathRegret_def
  finiteTrackingWorstLookaheadRegret finiteTrackingWorstLookaheadRegret_def
  finiteOptimalTrackingRegret finiteOptimalTrackingRegret_def
  bddAbove_range_finiteTrackingReturn_sub bddAbove_image_finiteTrackingPathRegret_lookahead
  bddAbove_range_finiteTrackingHindsight finiteTrackingWorstLookaheadRegret_eq_hindsight
  finiteTrackingWorstLookaheadRegret_nonneg bddBelow_range_finiteTrackingWorstLookaheadRegret
  finiteOptimalTrackingRegret_nonneg finiteTrackingWorstLookaheadRegret_ofCausal
  finiteOptimalTrackingRegret_le_finiteOptimalRegret trackingStep trackingStep_def
  trackingStep_fst trackingStep_snd_fst trackingStep_snd_snd alignedRegret alignedRegret_def
  abs_alignedRegret_le trackingTraj trackingTraj_zero trackingTraj_succ trackingTraj_eq
  alignedRegret_trackingTraj summable_discounted_alignedRegret
  rawDiscountedReturn_sub_eq_prefix_add_aligned finiteTrackingStateAt finiteTrackingStateAt_init
  finiteTrackingStateAt_succ alignedRegret_finiteTrackingStateAt
  rawFiniteReturn_sub_eq_aligned_add_tail_sub_prefix rawFiniteStateTraj_shift
  tail_sum_eq_rawFiniteReturn)
end Papers.arxiv_2604_23760
