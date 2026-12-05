module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Zanni, Mohamad Assaad, Touraj
   Soleymani, "Age of Information Optimization for Status Updates in Integrated Sensing and
   Communication Systems", arXiv:2605.24714 (v1), https://arxiv.org/abs/2605.24714v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2605_24714.Model

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Infinite-Horizon Discounted MDP Rollouts and Bellman Expectation Recursion

This module defines the canonical i.i.d. `Uniform[0, 1]` channel probability space
`unitIntervalProb`, causal and stationary deterministic policies (`CausalPolicy`,
`StationaryPolicy`), finite-prefix and infinite-horizon state/action rollouts, expected stage
costs, infinite-horizon discounted costs `expectedDiscountedCost` and `stationaryExpectedCost`,
linear growth bounds, and one-step Bellman expectation recursions.

## Main declarations

* `Papers.arxiv_2605_24714.slotProb`, `Papers.arxiv_2605_24714.unitIntervalProb`:
  uniform probability measure on `[0, 1]` and its countable product `slotProb^⊗ℕ`.
* `Papers.arxiv_2605_24714.CausalPolicy`, `Papers.arxiv_2605_24714.StationaryPolicy`:
  history-dependent causal policies and stationary deterministic policies.
* `Papers.arxiv_2605_24714.rolloutPrefix`, `Papers.arxiv_2605_24714.rolloutStatePrefix`,
  `Papers.arxiv_2605_24714.rolloutActionPrefix`, `Papers.arxiv_2605_24714.rolloutState`,
  `Papers.arxiv_2605_24714.rolloutAction`: finite-prefix and pathwise MDP trajectories.
* `Papers.arxiv_2605_24714.expectedStepCost`,
  `Papers.arxiv_2605_24714.expectedDiscountedCost`,
  `Papers.arxiv_2605_24714.stationaryExpectedCost`: expected slot cost, infinite-horizon
  discounted cost, linear upper bound, and one-step Bellman expectation identities.

## Source correspondence

* `Journal.tex` (`arXiv:2605.24714v1`):
  * Section 2.3: `CausalPolicy`, `StationaryPolicy`,
    `expectedDiscountedCost`, `stationaryExpectedCost`, `expectedDiscountedCost_eq_bellman`,
    `stationaryExpectedCost_eq_bellman`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace Papers.arxiv_2605_24714

/-! ### Canonical Slot and Infinite-Horizon Channel Probability Space -/

/-- Uniform probability measure on `[0, 1]` representing a single slot's channel realization. -/
noncomputable def slotProb : Measure ℝ :=
  volume.restrict (Set.Icc (0 : ℝ) 1)

/-- Equational unfolding of `slotProb`. -/
theorem slotProb_def : slotProb = volume.restrict (Set.Icc (0 : ℝ) 1) := rfl

/-- `slotProb` is a probability measure. -/
noncomputable instance instIsProbabilityMeasureSlotProb : IsProbabilityMeasure slotProb :=
  ⟨by simp [slotProb]⟩

/-- Canonical infinite-product probability space `(ℕ → ℝ, slotProb^⊗ℕ)` of i.i.d. `Uniform[0, 1]`
channel random variables across all discrete time slots `k ∈ ℕ`. -/
noncomputable def unitIntervalProb : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ slotProb)

/-- Equational unfolding of `unitIntervalProb`. -/
theorem unitIntervalProb_def :
    unitIntervalProb = Measure.infinitePi (fun _ : ℕ ↦ slotProb) := rfl

/-- `unitIntervalProb` is a probability measure. -/
noncomputable instance instIsProbabilityMeasureUnitIntervalProb :
    IsProbabilityMeasure unitIntervalProb := by
  rw [unitIntervalProb_def]
  infer_instance

/-- One-slot Bernoulli expectation identity: integrating `w ↦ f (decide (w ≤ q))` against
`slotProb` for `q ∈ [0, 1]` equals `q * f true + (1 - q) * f false`. -/
theorem integral_slotProb_bernoulli {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (f : Bool → ℝ) :
    (∫ w : ℝ, f (decide (w ≤ q)) ∂slotProb) = q * f true + (1 - q) * f false := by
  have hsplit : (fun w : ℝ ↦ f (decide (w ≤ q))) =
      fun w : ℝ ↦ Set.indicator {x : ℝ | x ≤ q} (fun _ ↦ f true) w +
        Set.indicator {x : ℝ | q < x} (fun _ ↦ f false) w := by
    ext w
    by_cases hw : w ≤ q
    · have hnot : ¬ (q < w) := not_lt.mpr hw
      simp [hw, hnot]
    · have hlt : q < w := lt_of_not_ge hw
      simp [hw, hlt]
  have hs1 : MeasurableSet {x : ℝ | x ≤ q} := measurableSet_le measurable_id measurable_const
  have hs2 : MeasurableSet {x : ℝ | q < x} := measurableSet_lt measurable_const measurable_id
  have hint1 : Integrable (Set.indicator {x : ℝ | x ≤ q} (fun _ ↦ f true)) slotProb :=
    (integrable_const (f true)).indicator hs1
  have hint2 : Integrable (Set.indicator {x : ℝ | q < x} (fun _ ↦ f false)) slotProb :=
    (integrable_const (f false)).indicator hs2
  rw [hsplit, integral_add hint1 hint2, integral_indicator hs1, integral_indicator hs2,
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul]
  have hm1 : slotProb.real {x : ℝ | x ≤ q} = q := by
    rw [slotProb, Measure.real_def, Measure.restrict_apply hs1]
    have hinter : {x : ℝ | x ≤ q} ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 q := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc]
      constructor
      · rintro ⟨hxq, hx0, _⟩; exact ⟨hx0, hxq⟩
      · rintro ⟨hx0, hxq⟩; exact ⟨hxq, hx0, hxq.trans hq1⟩
    rw [hinter, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hq0]
  have hm2 : slotProb.real {x : ℝ | q < x} = 1 - q := by
    rw [slotProb, Measure.real_def, Measure.restrict_apply hs2]
    have hinter : {x : ℝ | q < x} ∩ Set.Icc (0 : ℝ) 1 = Set.Ioc q 1 := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_Ioc]
      constructor
      · rintro ⟨hxq, _, hx1⟩; exact ⟨hxq, hx1⟩
      · rintro ⟨hxq, hx1⟩; exact ⟨hxq, hq0.trans hxq.le, hx1⟩
    rw [hinter, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hq1)]
  rw [hm1, hm2]

/-- One-step transition expectation identity for any function `h : ReachableState → ℝ`:
integrating `w ↦ h (stepState s u (decide (w ≤ p.actionProb u)))` against `slotProb` gives
`p.actionProb u * h (succState s u) + (1 - p.actionProb u) * h (failState s)`. -/
theorem integral_slotProb_stepState {p : ISACParams} (hp : IsOrderedISAC p) (s : ReachableState)
    (u : ISACAction) (h : ReachableState → ℝ) :
    (∫ w : ℝ, h (stepState s u (decide (w ≤ p.actionProb u))) ∂slotProb) =
      p.actionProb u * h (succState s u) + (1 - p.actionProb u) * h (failState s) := by
  simpa using integral_slotProb_bernoulli (hp.actionProb_nonneg u) (hp.actionProb_le_one u)
    (fun b ↦ h (stepState s u b))

/-! ### Causal and Stationary Policies and Trajectory Rollouts -/

/-- History-dependent causal policy mapping the state prefix `(S₀, …, S_k)` to an ISAC action. -/
abbrev CausalPolicy : Type := ∀ k : ℕ, (Fin (k + 1) → ReachableState) → ISACAction

/-- Stationary deterministic policy mapping each reachable state `s ∈ 𝒮` to an ISAC action. -/
abbrev StationaryPolicy : Type := ReachableState → ISACAction

namespace StationaryPolicy

/-- Embed a stationary deterministic policy into `CausalPolicy`. -/
def toCausal (π : StationaryPolicy) : CausalPolicy :=
  fun k hist ↦ π (hist (Fin.last k))

@[simp, grind =]
theorem toCausal_apply (π : StationaryPolicy) (k : ℕ) (hist : Fin (k + 1) → ReachableState) :
    π.toCausal k hist = π (hist (Fin.last k)) := rfl

end StationaryPolicy

/-- One-step shift of a causal policy after observing initial state `s₀` and first outcome. -/
def CausalPolicy.shift (π : CausalPolicy) (s₀ : ReachableState) : CausalPolicy :=
  fun k hist ↦ π (k + 1) (Fin.cons s₀ hist)

@[simp, grind =]
theorem CausalPolicy.shift_apply (π : CausalPolicy) (s₀ : ReachableState) (k : ℕ)
    (hist : Fin (k + 1) → ReachableState) :
    π.shift s₀ k hist = π (k + 1) (Fin.cons s₀ hist) := rfl

@[simp, grind =]
theorem StationaryPolicy.toCausal_shift (π : StationaryPolicy) (s₀ : ReachableState) :
    π.toCausal.shift s₀ = π.toCausal := by
  funext k hist
  rfl

/-- Finite-prefix state rollout `(S₀, …, S_k)` driven by disturbance prefix `v : Fin k → ℝ`. -/
noncomputable def rolloutPrefix (p : ISACParams) (π : CausalPolicy) (s₀ : ReachableState) :
    ∀ k : ℕ, (Fin k → ℝ) → (Fin (k + 1) → ReachableState)
  | 0, _ => fun _ ↦ s₀
  | k + 1, v =>
    let vInit : Fin k → ℝ := fun i ↦ v i.castSucc
    let prev := rolloutPrefix p π s₀ k vInit
    let sk := prev (Fin.last k)
    let uk := π k prev
    let succk := decide (v (Fin.last k) ≤ p.actionProb uk)
    Fin.snoc prev (stepState sk uk succk)

@[simp, grind =]
theorem rolloutPrefix_zero (p : ISACParams) (π : CausalPolicy) (s₀ : ReachableState)
    (v : Fin 0 → ℝ) (i : Fin 1) :
    rolloutPrefix p π s₀ 0 v i = s₀ := rfl

/-- Final state `S_k` of the `k`-step finite-prefix rollout. -/
noncomputable def rolloutStatePrefix (p : ISACParams) (π : CausalPolicy) (s₀ : ReachableState)
    (k : ℕ) (v : Fin k → ℝ) : ReachableState :=
  rolloutPrefix p π s₀ k v (Fin.last k)

/-- Action `u_k` selected at step `k` along the finite-prefix rollout. -/
noncomputable def rolloutActionPrefix (p : ISACParams) (π : CausalPolicy) (s₀ : ReachableState)
    (k : ℕ) (v : Fin k → ℝ) : ISACAction :=
  π k (rolloutPrefix p π s₀ k v)

@[simp, grind =]
theorem rolloutStatePrefix_zero (p : ISACParams) (π : CausalPolicy) (s₀ : ReachableState)
    (v : Fin 0 → ℝ) :
    rolloutStatePrefix p π s₀ 0 v = s₀ := rfl

@[simp, grind =]
theorem rolloutActionPrefix_zero (p : ISACParams) (π : CausalPolicy) (s₀ : ReachableState)
    (v : Fin 0 → ℝ) :
    rolloutActionPrefix p π s₀ 0 v = π 0 (fun _ ↦ s₀) := rfl

theorem rolloutStatePrefix_succ (p : ISACParams) (π : CausalPolicy) (s₀ : ReachableState)
    (k : ℕ) (v : Fin (k + 1) → ℝ) :
    rolloutStatePrefix p π s₀ (k + 1) v =
      stepState
        (rolloutStatePrefix p π s₀ k (fun i ↦ v i.castSucc))
        (rolloutActionPrefix p π s₀ k (fun i ↦ v i.castSucc))
        (decide (v (Fin.last k) ≤
          p.actionProb (rolloutActionPrefix p π s₀ k (fun i ↦ v i.castSucc)))) := by
  rw [rolloutStatePrefix, rolloutPrefix, Fin.snoc_last]
  rfl

private lemma rolloutPrefix_zero_idx (p : ISACParams) (π : CausalPolicy) (s₀ : ReachableState) :
    ∀ (k : ℕ) (v : Fin k → ℝ), rolloutPrefix p π s₀ k v 0 = s₀
  | 0, _ => rfl
  | k + 1, v => by
    dsimp only [rolloutPrefix]
    have h0 : (0 : Fin (k + 2)) = Fin.castSucc (0 : Fin (k + 1)) := rfl
    rw [h0, Fin.snoc_castSucc]
    exact rolloutPrefix_zero_idx p π s₀ k (fun i ↦ v i.castSucc)

private lemma rolloutPrefix_succ_apply (p : ISACParams) (π : CausalPolicy) (s₀ : ReachableState)
    (k : ℕ) (v : Fin (k + 1) → ℝ) :
    rolloutPrefix p π s₀ (k + 1) v =
      Fin.snoc (rolloutPrefix p π s₀ k (fun i ↦ v i.castSucc))
        (stepState (rolloutPrefix p π s₀ k (fun i ↦ v i.castSucc) (Fin.last k))
          (π k (rolloutPrefix p π s₀ k (fun i ↦ v i.castSucc)))
          (decide (v (Fin.last k) ≤
            p.actionProb (π k (rolloutPrefix p π s₀ k (fun i ↦ v i.castSucc)))))) := rfl

/-- Finite-prefix shift identity for `rolloutPrefix` under `Fin.cons w₀ v`. -/
theorem rolloutPrefix_cons (p : ISACParams) (π : CausalPolicy) (s₀ : ReachableState)
    (w₀ : ℝ) : ∀ (k : ℕ) (v : Fin k → ℝ),
    rolloutPrefix p π s₀ (k + 1) (Fin.cons w₀ v) =
      Fin.cons s₀ (rolloutPrefix p (π.shift s₀)
        (stepState s₀ (π 0 (fun _ ↦ s₀)) (decide (w₀ ≤ p.actionProb (π 0 (fun _ ↦ s₀))))) k v)
  | 0, v => by
    funext i
    fin_cases i
    · rfl
    · dsimp [rolloutPrefix]
      exact Fin.snoc_last _ _
  | k + 1, v => by
    have hinit :
        (fun i : Fin (k + 1) ↦ Fin.cons (α := fun _ ↦ ℝ) w₀ v i.castSucc) =
          Fin.cons (α := fun _ ↦ ℝ) w₀ fun i ↦ v i.castSucc := by
      funext i
      cases i using Fin.cases <;> rfl
    set s₁ := stepState s₀ (π 0 (fun _ ↦ s₀)) (decide (w₀ ≤ p.actionProb (π 0 (fun _ ↦ s₀))))
    have hprev :
        rolloutPrefix p π s₀ (k + 1)
          (fun i : Fin (k + 1) ↦ Fin.cons (α := fun _ ↦ ℝ) w₀ v i.castSucc) =
          Fin.cons (α := fun _ ↦ ReachableState) s₀
            (rolloutPrefix p (π.shift s₀) s₁ k fun i ↦ v i.castSucc) := by
      rw [hinit]
      exact rolloutPrefix_cons p π s₀ w₀ k (fun i ↦ v i.castSucc)
    funext i
    cases i using Fin.cases with
    | zero =>
      rw [rolloutPrefix_zero_idx]
      rfl
    | succ j =>
      rw [Fin.cons_succ (α := fun _ ↦ ReachableState)]
      cases j using Fin.lastCases with
      | cast m =>
        rw [← Fin.castSucc_succ]
        conv_lhs =>
          rw [rolloutPrefix_succ_apply, Fin.snoc_castSucc, hprev,
            Fin.cons_succ (α := fun _ ↦ ReachableState)]
        conv_rhs => rw [rolloutPrefix_succ_apply, Fin.snoc_castSucc]
      | last =>
        rw [Fin.succ_last]
        have hwv : Fin.cons (α := fun _ ↦ ℝ) w₀ v (Fin.last (k + 1)) = v (Fin.last k) := by
          rw [← Fin.succ_last]
          exact Fin.cons_succ (α := fun _ ↦ ℝ) w₀ v (Fin.last k)
        conv_lhs =>
          rw [rolloutPrefix_succ_apply, Fin.snoc_last]
          simp only [hprev, ← Fin.succ_last,
            Fin.cons_succ (α := fun _ ↦ ReachableState), hwv]
        conv_rhs => rw [rolloutPrefix_succ_apply, Fin.snoc_last]
        rfl

/-- Finite-prefix shift identity for `rolloutStatePrefix`. -/
theorem rolloutStatePrefix_cons (p : ISACParams) (π : CausalPolicy) (s₀ : ReachableState)
    (w₀ : ℝ) (k : ℕ) (v : Fin k → ℝ) :
    rolloutStatePrefix p π s₀ (k + 1) (Fin.cons w₀ v) =
      rolloutStatePrefix p (π.shift s₀)
        (stepState s₀ (π 0 (fun _ ↦ s₀)) (decide (w₀ ≤ p.actionProb (π 0 (fun _ ↦ s₀))))) k v := by
  simp only [rolloutStatePrefix, rolloutPrefix_cons]
  rfl

/-- Finite-prefix shift identity for `rolloutActionPrefix`. -/
theorem rolloutActionPrefix_cons (p : ISACParams) (π : CausalPolicy) (s₀ : ReachableState)
    (w₀ : ℝ) (k : ℕ) (v : Fin k → ℝ) :
    rolloutActionPrefix p π s₀ (k + 1) (Fin.cons w₀ v) =
      rolloutActionPrefix p (π.shift s₀)
        (stepState s₀ (π 0 (fun _ ↦ s₀)) (decide (w₀ ≤ p.actionProb (π 0 (fun _ ↦ s₀))))) k v := by
  simp only [rolloutActionPrefix, rolloutPrefix_cons]
  rfl

/-- Linear growth bound `(rolloutStatePrefix p π s₀ k v).αm ≤ s₀.αm + k`. -/
theorem αm_rolloutStatePrefix_le (p : ISACParams) (π : CausalPolicy) (s₀ : ReachableState) :
    ∀ (k : ℕ) (v : Fin k → ℝ), (rolloutStatePrefix p π s₀ k v).αm ≤ s₀.αm + k
  | 0, _ => by simp
  | k + 1, v => by
    rw [rolloutStatePrefix_succ]
    set sk := rolloutStatePrefix p π s₀ k (fun i ↦ v i.castSucc)
    set uk := rolloutActionPrefix p π s₀ k (fun i ↦ v i.castSucc)
    have ih := αm_rolloutStatePrefix_le p π s₀ k (fun i ↦ v i.castSucc)
    have hstep : (stepState sk uk (decide (v (Fin.last k) ≤ p.actionProb uk))).αm ≤ sk.αm + 1 := by
      cases decide (v (Fin.last k) ≤ p.actionProb uk)
      · simp
      · cases uk
        · simp
        · simp [sk.αb_le_αm]
        · simp [sk.αb_le_αm]
    change sk.αm ≤ s₀.αm + k at ih
    omega

private lemma measurable_decide_le {α : Type*} [MeasurableSpace α] {f g : α → ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a ↦ decide (f a ≤ g a)) := by
  have heq : (fun a ↦ decide (f a ≤ g a)) = fun a ↦ if f a ≤ g a then true else false := by
    ext a
    by_cases h : f a ≤ g a <;> simp [h]
  rw [heq]
  exact Measurable.ite (measurableSet_le hf hg) measurable_const measurable_const

private lemma measurable_of_countable_dom {α β : Type*} [MeasurableSpace α]
    [Countable α] [MeasurableSingletonClass α] [MeasurableSpace β] (f : α → β) :
    Measurable f := by
  intro s _
  rw [← Set.biUnion_of_singleton (f ⁻¹' s)]
  exact MeasurableSet.biUnion (Set.to_countable _) fun a _ ↦ measurableSet_singleton a

/-- Measurability of `rolloutPrefix p π s₀ k`. -/
theorem measurable_rolloutPrefix (p : ISACParams) (π : CausalPolicy) (s₀ : ReachableState) :
    ∀ k : ℕ, Measurable (rolloutPrefix p π s₀ k)
  | 0 => measurable_const
  | k + 1 => by
    have hvInit : Measurable (fun v : Fin (k + 1) → ℝ ↦ fun i : Fin k ↦ v i.castSucc) :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.castSucc
    have hprev : Measurable (fun v : Fin (k + 1) → ℝ ↦
        rolloutPrefix p π s₀ k (fun i ↦ v i.castSucc)) :=
      (measurable_rolloutPrefix p π s₀ k).comp hvInit
    have hsk : Measurable (fun v : Fin (k + 1) → ℝ ↦
        rolloutPrefix p π s₀ k (fun i ↦ v i.castSucc) (Fin.last k)) :=
      (measurable_pi_apply (Fin.last k)).comp hprev
    have huk : Measurable (fun v : Fin (k + 1) → ℝ ↦
        π k (rolloutPrefix p π s₀ k (fun i ↦ v i.castSucc))) :=
      (measurable_of_countable_dom (π k)).comp hprev
    have hsucc : Measurable (fun v : Fin (k + 1) → ℝ ↦
        decide (v (Fin.last k) ≤
          p.actionProb (π k (rolloutPrefix p π s₀ k (fun i ↦ v i.castSucc))))) :=
      measurable_decide_le (measurable_pi_apply (Fin.last k))
        ((measurable_of_countable_dom p.actionProb).comp huk)
    have hstep : Measurable (fun v : Fin (k + 1) → ℝ ↦
        stepState (rolloutPrefix p π s₀ k (fun i ↦ v i.castSucc) (Fin.last k))
          (π k (rolloutPrefix p π s₀ k (fun i ↦ v i.castSucc)))
          (decide (v (Fin.last k) ≤
            p.actionProb (π k (rolloutPrefix p π s₀ k (fun i ↦ v i.castSucc)))))) := by
      have hpair : Measurable (fun v : Fin (k + 1) → ℝ ↦
          ((rolloutPrefix p π s₀ k (fun i ↦ v i.castSucc) (Fin.last k),
            π k (rolloutPrefix p π s₀ k (fun i ↦ v i.castSucc))),
            decide (v (Fin.last k) ≤
              p.actionProb (π k (rolloutPrefix p π s₀ k (fun i ↦ v i.castSucc)))))) :=
        (hsk.prodMk huk).prodMk hsucc
      exact (measurable_of_countable_dom
        (fun x : (ReachableState × ISACAction) × Bool ↦ stepState x.1.1 x.1.2 x.2)).comp hpair
    rw [measurable_pi_iff]
    intro i
    cases i using Fin.lastCases with
    | cast j =>
      have hcast : (fun v : Fin (k + 1) → ℝ ↦ rolloutPrefix p π s₀ (k + 1) v j.castSucc) =
          (fun f : Fin (k + 1) → ReachableState ↦ f j) ∘
            (fun v : Fin (k + 1) → ℝ ↦ rolloutPrefix p π s₀ k (fun i ↦ v i.castSucc)) := by
        funext v
        simp [rolloutPrefix]
      rw [hcast]
      exact (measurable_pi_apply j).comp hprev
    | last =>
      simpa [rolloutPrefix] using hstep

/-- Measurability of `rolloutStatePrefix p π s₀ k`. -/
theorem measurable_rolloutStatePrefix (p : ISACParams) (π : CausalPolicy) (s₀ : ReachableState)
    (k : ℕ) : Measurable (rolloutStatePrefix p π s₀ k) :=
  (measurable_pi_apply (Fin.last k)).comp (measurable_rolloutPrefix p π s₀ k)

/-- Measurability of `rolloutActionPrefix p π s₀ k`. -/
theorem measurable_rolloutActionPrefix (p : ISACParams) (π : CausalPolicy) (s₀ : ReachableState)
    (k : ℕ) : Measurable (rolloutActionPrefix p π s₀ k) :=
  (measurable_of_countable_dom (π k)).comp (measurable_rolloutPrefix p π s₀ k)

/-- Pathwise state `S_k(ω)` on the infinite product space `ℕ → ℝ`. -/
noncomputable def rolloutState (p : ISACParams) (π : CausalPolicy) (s₀ : ReachableState) (k : ℕ)
    (ω : ℕ → ℝ) : ReachableState :=
  rolloutStatePrefix p π s₀ k (fun i ↦ ω i.1)

/-- Pathwise action `u_k(ω)` on the infinite product space `ℕ → ℝ`. -/
noncomputable def rolloutAction (p : ISACParams) (π : CausalPolicy) (s₀ : ReachableState) (k : ℕ)
    (ω : ℕ → ℝ) : ISACAction :=
  rolloutActionPrefix p π s₀ k (fun i ↦ ω i.1)

/-- Measurability of `rolloutState p π s₀ k`. -/
theorem measurable_rolloutState (p : ISACParams) (π : CausalPolicy) (s₀ : ReachableState)
    (k : ℕ) : Measurable (rolloutState p π s₀ k) :=
  (measurable_rolloutStatePrefix p π s₀ k).comp
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1)

/-- Measurability of `rolloutAction p π s₀ k`. -/
theorem measurable_rolloutAction (p : ISACParams) (π : CausalPolicy) (s₀ : ReachableState)
    (k : ℕ) : Measurable (rolloutAction p π s₀ k) :=
  (measurable_rolloutActionPrefix p π s₀ k).comp
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1)

/-! ### Expected Discounted Cost and Bellman Expectation Recursions -/

/-- Expected stage cost `𝔼[g(S_k, u_k)]` at slot `k`. -/
noncomputable def expectedStepCost (p : ISACParams) (π : CausalPolicy) (s₀ : ReachableState)
    (k : ℕ) : ℝ :=
  ∫ ω : ℕ → ℝ, stageCost p (rolloutState p π s₀ k ω) (rolloutAction p π s₀ k ω)
    ∂unitIntervalProb

/-- Equational unfolding of `expectedStepCost`. -/
theorem expectedStepCost_def (p : ISACParams) (π : CausalPolicy) (s₀ : ReachableState) (k : ℕ) :
    expectedStepCost p π s₀ k =
      ∫ ω : ℕ → ℝ, stageCost p (rolloutState p π s₀ k ω) (rolloutAction p π s₀ k ω)
        ∂unitIntervalProb := rfl

private lemma measurePreserving_unitIntervalProb_prefix (m : ℕ) :
    MeasurePreserving (fun ω : ℕ → ℝ ↦ fun i : Fin m ↦ ω i.1)
      unitIntervalProb (Measure.pi (fun _ : Fin m ↦ slotProb)) :=
  ⟨measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1, by
    rw [unitIntervalProb, Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective,
      Measure.infinitePi_eq_pi]⟩

/-- Finite-product integral representation of `expectedStepCost` on `Fin k → ℝ`. -/
theorem expectedStepCost_eq_integral_pi (p : ISACParams) (π : CausalPolicy)
    (s₀ : ReachableState) (k : ℕ) :
    expectedStepCost p π s₀ k =
      ∫ v : Fin k → ℝ, stageCost p (rolloutStatePrefix p π s₀ k v)
        (rolloutActionPrefix p π s₀ k v) ∂(Measure.pi (fun _ : Fin k ↦ slotProb)) := by
  have mp := measurePreserving_unitIntervalProb_prefix k
  have hm : Measurable (fun v : Fin k → ℝ ↦
      stageCost p (rolloutStatePrefix p π s₀ k v) (rolloutActionPrefix p π s₀ k v)) :=
    (measurable_of_countable_dom
      (fun x : ReachableState × ISACAction ↦ stageCost p x.1 x.2)).comp
      ((measurable_rolloutStatePrefix p π s₀ k).prodMk (measurable_rolloutActionPrefix p π s₀ k))
  rw [expectedStepCost_def, ← mp.map_eq]
  exact (integral_map mp.measurable.aemeasurable hm.aestronglyMeasurable).symm

/-- Integrability of the step-`k` realized cost on `Fin k → ℝ`. -/
theorem integrable_stepCostPrefix {p : ISACParams} (hp : IsOrderedISAC p) (π : CausalPolicy)
    (s₀ : ReachableState) (k : ℕ) :
    Integrable (fun v : Fin k → ℝ ↦
      stageCost p (rolloutStatePrefix p π s₀ k v) (rolloutActionPrefix p π s₀ k v))
      (Measure.pi (fun _ : Fin k ↦ slotProb)) := by
  have hm : Measurable (fun v : Fin k → ℝ ↦
      stageCost p (rolloutStatePrefix p π s₀ k v) (rolloutActionPrefix p π s₀ k v)) :=
    (measurable_of_countable_dom
      (fun x : ReachableState × ISACAction ↦ stageCost p x.1 x.2)).comp
      ((measurable_rolloutStatePrefix p π s₀ k).prodMk (measurable_rolloutActionPrefix p π s₀ k))
  refine Integrable.of_bound hm.aestronglyMeasurable ((s₀.αm : ℝ) + k + p.c₂)
    (Filter.Eventually.of_forall fun v ↦ ?_)
  have hnn : 0 ≤ stageCost p (rolloutStatePrefix p π s₀ k v) (rolloutActionPrefix p π s₀ k v) :=
    stageCost_nonneg hp _ _
  have hle : stageCost p (rolloutStatePrefix p π s₀ k v) (rolloutActionPrefix p π s₀ k v) ≤
      (s₀.αm : ℝ) + k + p.c₂ := by
    have h1 := stageCost_le hp (rolloutStatePrefix p π s₀ k v) (rolloutActionPrefix p π s₀ k v)
    have h2 : ((rolloutStatePrefix p π s₀ k v).αm : ℝ) ≤ (s₀.αm : ℝ) + k := by
      exact_mod_cast αm_rolloutStatePrefix_le p π s₀ k v
    linarith
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  exact hle

/-- Integrability of the step-`k` realized cost on `unitIntervalProb`. -/
theorem integrable_stepCost {p : ISACParams} (hp : IsOrderedISAC p) (π : CausalPolicy)
    (s₀ : ReachableState) (k : ℕ) :
    Integrable (fun ω : ℕ → ℝ ↦ stageCost p (rolloutState p π s₀ k ω) (rolloutAction p π s₀ k ω))
      unitIntervalProb :=
  (measurePreserving_unitIntervalProb_prefix k).integrable_comp_of_integrable
    (integrable_stepCostPrefix hp π s₀ k)

/-- Slot-0 expected cost equals the stage cost at `s₀`. -/
@[simp, grind =]
theorem expectedStepCost_zero (p : ISACParams) (π : CausalPolicy) (s₀ : ReachableState) :
    expectedStepCost p π s₀ 0 = stageCost p s₀ (π 0 (fun _ ↦ s₀)) := by
  rw [expectedStepCost_eq_integral_pi]
  simp [rolloutStatePrefix_zero, rolloutActionPrefix_zero]

/-- One-step Markov disintegration of `expectedStepCost` at `k + 1`. -/
theorem expectedStepCost_succ {p : ISACParams} (hp : IsOrderedISAC p) (π : CausalPolicy)
    (s₀ : ReachableState) (k : ℕ) :
    expectedStepCost p π s₀ (k + 1) =
      ∫ w₀ : ℝ, expectedStepCost p (π.shift s₀)
        (stepState s₀ (π 0 (fun _ ↦ s₀)) (decide (w₀ ≤ p.actionProb (π 0 (fun _ ↦ s₀))))) k
        ∂slotProb := by
  rw [expectedStepCost_eq_integral_pi]
  have hint := integrable_stepCostPrefix hp π s₀ (k + 1)
  rw [TauCeti.integral_pi_succ (fun _ : Fin (k + 1) ↦ slotProb),
    integral_prod _ (TauCeti.integrable_pi_succ (fun _ : Fin (k + 1) ↦ slotProb) hint)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w₀ ↦ ?_)
  simp_rw [MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons, rolloutStatePrefix_cons,
    rolloutActionPrefix_cons]
  exact (expectedStepCost_eq_integral_pi p (π.shift s₀) _ k).symm

/-- Bounds `0 ≤ expectedStepCost p π s₀ k ≤ s₀.αm + k + p.c₂`. -/
theorem expectedStepCost_bounds {p : ISACParams} (hp : IsOrderedISAC p) (π : CausalPolicy)
    (s₀ : ReachableState) (k : ℕ) :
    0 ≤ expectedStepCost p π s₀ k ∧ expectedStepCost p π s₀ k ≤ (s₀.αm : ℝ) + k + p.c₂ := by
  rw [expectedStepCost_eq_integral_pi]
  refine ⟨integral_nonneg fun v ↦ stageCost_nonneg hp _ _, ?_⟩
  have hconst : (s₀.αm : ℝ) + k + p.c₂ =
      ∫ _ : Fin k → ℝ, ((s₀.αm : ℝ) + k + p.c₂) ∂(Measure.pi (fun _ : Fin k ↦ slotProb)) := by
    simp
  rw [hconst]
  refine integral_mono (integrable_stepCostPrefix hp π s₀ k) (integrable_const _) fun v ↦ ?_
  have h1 := stageCost_le hp (rolloutStatePrefix p π s₀ k v) (rolloutActionPrefix p π s₀ k v)
  have h2 : ((rolloutStatePrefix p π s₀ k v).αm : ℝ) ≤ (s₀.αm : ℝ) + k := by
    exact_mod_cast αm_rolloutStatePrefix_le p π s₀ k v
  linarith

/-- Summability of the geometric-linear envelope `k ↦ γ^k * (A + k + C)` for `0 ≤ γ < 1`. -/
theorem summable_geometric_add_nat {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (A C : ℝ) :
    Summable (fun k : ℕ ↦ γ ^ k * (A + (k : ℝ) + C)) := by
  have h1 : Summable (fun k : ℕ ↦ (A + C) * γ ^ k) :=
    (summable_geometric_of_lt_one hγ0 hγ1).mul_left (A + C)
  have hnorm : ‖γ‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hγ0]
    exact hγ1
  have h2 : Summable (fun k : ℕ ↦ (k : ℝ) * γ ^ k) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hnorm
  refine (h1.add h2).congr fun k ↦ ?_
  ring

/-- Summability of `k ↦ p.γ ^ k * expectedStepCost p π s₀ k`. -/
theorem summable_discount_expectedStepCost {p : ISACParams} (hp : IsOrderedISAC p)
    (π : CausalPolicy) (s₀ : ReachableState) :
    Summable (fun k : ℕ ↦ p.γ ^ k * expectedStepCost p π s₀ k) := by
  refine Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (pow_nonneg hp.γ_pos.le k) (expectedStepCost_bounds hp π s₀ k).1)
    (fun k ↦ mul_le_mul_of_nonneg_left (expectedStepCost_bounds hp π s₀ k).2
      (pow_nonneg hp.γ_pos.le k))
    (summable_geometric_add_nat hp.γ_pos.le hp.γ_lt_one s₀.αm p.c₂)

/-- Infinite-horizon expected discounted cost `J_π(s₀) = ∑' k, γ^k * 𝔼[g(S_k, u_k)]`. -/
noncomputable def expectedDiscountedCost (p : ISACParams) (π : CausalPolicy)
    (s₀ : ReachableState) : ℝ :=
  ∑' k : ℕ, p.γ ^ k * expectedStepCost p π s₀ k

/-- Equational unfolding of `expectedDiscountedCost`. -/
theorem expectedDiscountedCost_def (p : ISACParams) (π : CausalPolicy) (s₀ : ReachableState) :
    expectedDiscountedCost p π s₀ = ∑' k : ℕ, p.γ ^ k * expectedStepCost p π s₀ k := rfl

/-- Infinite-horizon expected discounted cost for a stationary policy. -/
noncomputable def stationaryExpectedCost (p : ISACParams) (π : StationaryPolicy)
    (s₀ : ReachableState) : ℝ :=
  expectedDiscountedCost p π.toCausal s₀

/-- Equational unfolding of `stationaryExpectedCost`. -/
theorem stationaryExpectedCost_def (p : ISACParams) (π : StationaryPolicy) (s₀ : ReachableState) :
    stationaryExpectedCost p π s₀ = expectedDiscountedCost p π.toCausal s₀ := rfl

/-- Nonnegativity of `expectedDiscountedCost`. -/
theorem expectedDiscountedCost_nonneg {p : ISACParams} (hp : IsOrderedISAC p)
    (π : CausalPolicy) (s₀ : ReachableState) :
    0 ≤ expectedDiscountedCost p π s₀ :=
  tsum_nonneg fun k ↦ mul_nonneg (pow_nonneg hp.γ_pos.le k) (expectedStepCost_bounds hp π s₀ k).1

/-- Linear growth bound `expectedDiscountedCost p π s₀ ≤ (s₀.αm + c₂)/(1 - γ) + γ/(1 - γ)²`. -/
theorem expectedDiscountedCost_le {p : ISACParams} (hp : IsOrderedISAC p)
    (π : CausalPolicy) (s₀ : ReachableState) :
    expectedDiscountedCost p π s₀ ≤
      ((s₀.αm : ℝ) + p.c₂) / (1 - p.γ) + p.γ / (1 - p.γ) ^ 2 := by
  have h1 : Summable (fun k : ℕ ↦ ((s₀.αm : ℝ) + p.c₂) * p.γ ^ k) :=
    (summable_geometric_of_lt_one hp.γ_pos.le hp.γ_lt_one).mul_left _
  have hnorm : ‖p.γ‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hp.γ_pos.le]
    exact hp.γ_lt_one
  have h2 : Summable (fun k : ℕ ↦ (k : ℝ) * p.γ ^ k) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hnorm
  have hle : ∀ k : ℕ, p.γ ^ k * expectedStepCost p π s₀ k ≤
      ((s₀.αm : ℝ) + p.c₂) * p.γ ^ k + (k : ℝ) * p.γ ^ k := fun k ↦ by
    calc
      p.γ ^ k * expectedStepCost p π s₀ k ≤ p.γ ^ k * ((s₀.αm : ℝ) + k + p.c₂) :=
        mul_le_mul_of_nonneg_left (expectedStepCost_bounds hp π s₀ k).2 (pow_nonneg hp.γ_pos.le k)
      _ = ((s₀.αm : ℝ) + p.c₂) * p.γ ^ k + (k : ℝ) * p.γ ^ k := by ring
  calc
    expectedDiscountedCost p π s₀
        ≤ ∑' k : ℕ, (((s₀.αm : ℝ) + p.c₂) * p.γ ^ k + (k : ℝ) * p.γ ^ k) :=
      (summable_discount_expectedStepCost hp π s₀).tsum_le_tsum hle (h1.add h2)
    _ = (∑' k : ℕ, ((s₀.αm : ℝ) + p.c₂) * p.γ ^ k) + ∑' k : ℕ, (k : ℝ) * p.γ ^ k :=
      h1.tsum_add h2
    _ = ((s₀.αm : ℝ) + p.c₂) / (1 - p.γ) + p.γ / (1 - p.γ) ^ 2 := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one hp.γ_pos.le hp.γ_lt_one,
        tsum_coe_mul_geometric_of_norm_lt_one hnorm]
      ring

private lemma αm_stepState_le (s₀ : ReachableState) (u₀ : ISACAction) (b : Bool) :
    (stepState s₀ u₀ b).αm ≤ s₀.αm + 1 := by
  cases b
  · simp
  · cases u₀
    · simp
    · exact Nat.add_le_add_right s₀.αb_le_αm 1
    · exact Nat.add_le_add_right s₀.αb_le_αm 1

/-- Integrability of `w₀ ↦ expectedDiscountedCost p (π.shift s₀) (stepState s₀ u₀ ...)`
with respect to `slotProb`. -/
theorem integrable_expectedDiscountedCost_shift {p : ISACParams} (hp : IsOrderedISAC p)
    (π : CausalPolicy) (s₀ : ReachableState) (u₀ : ISACAction) :
    Integrable (fun w₀ : ℝ ↦
      expectedDiscountedCost p (π.shift s₀) (stepState s₀ u₀ (decide (w₀ ≤ p.actionProb u₀))))
      slotProb := by
  have hm : Measurable (fun w₀ : ℝ ↦
      expectedDiscountedCost p (π.shift s₀) (stepState s₀ u₀ (decide (w₀ ≤ p.actionProb u₀)))) :=
    (measurable_of_countable_dom (fun b : Bool ↦
      expectedDiscountedCost p (π.shift s₀) (stepState s₀ u₀ b))).comp
      (measurable_decide_le measurable_id measurable_const)
  refine Integrable.of_bound hm.aestronglyMeasurable
    (((s₀.αm + 1 : ℕ) + p.c₂) / (1 - p.γ) + p.γ / (1 - p.γ) ^ 2)
    (Filter.Eventually.of_forall fun w₀ ↦ ?_)
  set s₁ := stepState s₀ u₀ (decide (w₀ ≤ p.actionProb u₀))
  have hnn : 0 ≤ expectedDiscountedCost p (π.shift s₀) s₁ :=
    expectedDiscountedCost_nonneg hp _ _
  have hs₁_le : (s₁.αm : ℝ) ≤ ((s₀.αm + 1 : ℕ) : ℝ) :=
    Nat.cast_le.mpr (αm_stepState_le s₀ u₀ _)
  have hle : expectedDiscountedCost p (π.shift s₀) s₁ ≤
      ((s₀.αm + 1 : ℕ) + p.c₂) / (1 - p.γ) + p.γ / (1 - p.γ) ^ 2 := by
    calc
      expectedDiscountedCost p (π.shift s₀) s₁
          ≤ ((s₁.αm : ℝ) + p.c₂) / (1 - p.γ) + p.γ / (1 - p.γ) ^ 2 :=
        expectedDiscountedCost_le hp _ _
      _ ≤ ((s₀.αm + 1 : ℕ) + p.c₂) / (1 - p.γ) + p.γ / (1 - p.γ) ^ 2 := by
        gcongr
        exact hp.one_sub_γ_pos.le
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  exact hle

/-- One-step Bellman expectation recursion for any causal policy `π`:
`J_π(s₀) = g(s₀, u₀) + γ * ∫ w₀, J_{π.shift s₀}(s₁(w₀)) ∂slotProb`. -/
theorem expectedDiscountedCost_eq_bellman {p : ISACParams} (hp : IsOrderedISAC p)
    (π : CausalPolicy) (s₀ : ReachableState) :
    expectedDiscountedCost p π s₀ =
      stageCost p s₀ (π 0 (fun _ ↦ s₀)) +
        p.γ * ∫ w₀ : ℝ, expectedDiscountedCost p (π.shift s₀)
          (stepState s₀ (π 0 (fun _ ↦ s₀)) (decide (w₀ ≤ p.actionProb (π 0 (fun _ ↦ s₀)))))
          ∂slotProb := by
  set u₀ := π 0 (fun _ ↦ s₀)
  set s₁ : ℝ → ReachableState := fun w₀ ↦ stepState s₀ u₀ (decide (w₀ ≤ p.actionProb u₀))
  have hsum := summable_discount_expectedStepCost hp π s₀
  rw [expectedDiscountedCost_def, hsum.tsum_eq_zero_add, pow_zero, one_mul, expectedStepCost_zero]
  congr 1
  have hterm : (fun k : ℕ ↦ p.γ ^ (k + 1) * expectedStepCost p π s₀ (k + 1)) =
      fun k : ℕ ↦ p.γ * (p.γ ^ k * ∫ w₀ : ℝ, expectedStepCost p (π.shift s₀) (s₁ w₀) k
        ∂slotProb) := by
    ext k
    rw [expectedStepCost_succ hp π s₀ k, pow_succ', mul_assoc]
  rw [hterm, tsum_mul_left]
  congr 1
  have hf_int : ∀ k : ℕ, Integrable
      (fun w₀ : ℝ ↦ p.γ ^ k * expectedStepCost p (π.shift s₀) (s₁ w₀) k) slotProb := by
    intro k
    have hm : Measurable
        (fun w₀ : ℝ ↦ p.γ ^ k * expectedStepCost p (π.shift s₀) (s₁ w₀) k) :=
      (measurable_of_countable_dom (fun b : Bool ↦
        p.γ ^ k * expectedStepCost p (π.shift s₀) (stepState s₀ u₀ b) k)).comp
        (measurable_decide_le measurable_id measurable_const)
    refine Integrable.of_bound hm.aestronglyMeasurable
      (p.γ ^ k * (((s₀.αm + 1 : ℕ) : ℝ) + k + p.c₂))
      (Filter.Eventually.of_forall fun w₀ ↦ ?_)
    have hb := expectedStepCost_bounds hp (π.shift s₀) (s₁ w₀) k
    have hnn : 0 ≤ p.γ ^ k * expectedStepCost p (π.shift s₀) (s₁ w₀) k :=
      mul_nonneg (pow_nonneg hp.γ_pos.le k) hb.1
    have hs₁_le : ((s₁ w₀).αm : ℝ) ≤ ((s₀.αm + 1 : ℕ) : ℝ) :=
      Nat.cast_le.mpr (αm_stepState_le s₀ u₀ _)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_left (by linarith [hb.2]) (pow_nonneg hp.γ_pos.le k)
  have hf_sum : Summable (fun k : ℕ ↦
      ∫ w₀ : ℝ, ‖p.γ ^ k * expectedStepCost p (π.shift s₀) (s₁ w₀) k‖ ∂slotProb) := by
    refine Summable.of_nonneg_of_le
      (fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun k ↦ ?_)
      (summable_geometric_add_nat hp.γ_pos.le hp.γ_lt_one ((s₀.αm + 1 : ℕ) : ℝ) p.c₂)
    have hconst : p.γ ^ k * (((s₀.αm + 1 : ℕ) : ℝ) + k + p.c₂) =
        ∫ _ : ℝ, p.γ ^ k * (((s₀.αm + 1 : ℕ) : ℝ) + k + p.c₂) ∂slotProb := by simp
    rw [hconst]
    refine integral_mono (hf_int k).norm (integrable_const _) fun w₀ ↦ ?_
    have hb := expectedStepCost_bounds hp (π.shift s₀) (s₁ w₀) k
    have hnn : 0 ≤ p.γ ^ k * expectedStepCost p (π.shift s₀) (s₁ w₀) k :=
      mul_nonneg (pow_nonneg hp.γ_pos.le k) hb.1
    have hs₁_le : ((s₁ w₀).αm : ℝ) ≤ ((s₀.αm + 1 : ℕ) : ℝ) :=
      Nat.cast_le.mpr (αm_stepState_le s₀ u₀ _)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_left (by linarith [hb.2]) (pow_nonneg hp.γ_pos.le k)
  simp_rw [← integral_const_mul]
  rw [integral_tsum_of_summable_integral_norm hf_int hf_sum]
  rfl

/-- One-step Bellman expectation equation for a stationary deterministic policy `π`:
`J_π(s) = g(s, π s) + γ * (lam_{π s} * J_π(s'_{π s}) + (1 - lam_{π s}) * J_π(s^{+1}))`. -/
theorem stationaryExpectedCost_eq_bellman {p : ISACParams} (hp : IsOrderedISAC p)
    (π : StationaryPolicy) (s : ReachableState) :
    stationaryExpectedCost p π s =
      stageCost p s (π s) +
        p.γ * (p.actionProb (π s) * stationaryExpectedCost p π (succState s (π s)) +
          (1 - p.actionProb (π s)) * stationaryExpectedCost p π (failState s)) := by
  rw [stationaryExpectedCost_def, expectedDiscountedCost_eq_bellman hp π.toCausal s]
  dsimp only [StationaryPolicy.toCausal, CausalPolicy.shift, stationaryExpectedCost]
  exact congrArg (fun x ↦ stageCost p s (π s) + p.γ * x)
    (integral_slotProb_stepState hp s (π s) (stationaryExpectedCost p π))

end Papers.arxiv_2605_24714
