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

public import PaperLib.Probability.Control.WeightedSupSpace
public import Papers.arxiv_2605_24714.BellmanOperators

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Multi-Source ISAC RMAB, Whittle Indexability, and Approximate Whittle Bounds

This module formalizes Section 4 of Marco Zanni, Mohamad Assaad, and Touraj Soleymani,
"Age of Information Optimization for Status Updates in Integrated Sensing and Communication
Systems" (`arXiv:2605.24714v1`), together with the multi-source Section 5.2 parameter witnesses.

## Main declarations

* `RelaxedAction`, `relaxedStepState`, `relaxedActionProb`, `relaxedStageCost`: single-arm
  action set `{sense, comm, joint, idle}` with idle subsidy `W`.
* `MultiSourceSystem`, `SatisfiesActivationConstraint`, `multiSourceDiscountedCost`,
  `lagrangianRelaxedCost`: `N`-arm ISAC RMAB (`\eqref{eq:multi-source-problem}`) and its
  Lagrangian relaxation (`\eqref{eq:relaxed-problem}`).
* `relaxedBellmanQ`, `relaxedBellmanFun`, `relaxedBellmanWeightedOp`, `relaxedOptVal`: relaxed
  Bellman contraction, fixed point `V(s, W)`, antitonicity, Lipschitz sensitivity
  (`\eqref{eq:V-difference-bound}`), and uniform inter-state increment bound.
* `activeIdleDiff`, `passiveSet`, `IsWhittleIndexable`, `whittleIndexable_of_gamma_le`:
  active-idle differences (`\eqref{eq:deltas-relaxed}`), passive sets, and Theorem 2.
* `whittleIndex`, `whittleIndex_eq_bellman`, `whittleBisectionBounds`, `whittleOnlinePolicy`,
  `boundaryInterpEstimate`, `approxWhittleIndex`: Whittle index (`\eqref{eq:whittle-index}`),
  Bellman equation (`\eqref{eq:whittle-bellman}`), and Algorithms 1–3.
* `approxWhittle_error_bound`, `discrete_linear_interp_error_le`,
  `approxWhittle_curvature_bound`: Theorem 3 and Remark
  (`\eqref{eq:H-bound}`).

## Source correspondence

* `Journal.tex` (`arXiv:2605.24714v1`):
  * Section 4.1: `RelaxedAction`, `MultiSourceSystem`,
    `SatisfiesActivationConstraint`, `multiSourceDiscountedCost`.
  * Section 4.2:
    `lagrangianRelaxedCost`, `lagrangianRelaxedCost_le_multiSourceDiscountedCost`,
    `relaxedBellmanQ`, `relaxedBellmanFun`, `relaxedOptVal`, `abs_relaxedOptVal_sub_le`,
    `activeIdleDiff`, `activeIdleDiff_eq`, `passiveSet`, `IsWhittleIndexable`,
    `whittleIndex`, `whittleIndex_eq_bellman`.
  * Theorem 2: `whittleIndexable_of_gamma_le`.
  * Section 4.3, Algorithms 1–2:
    `whittleBisectionBounds`, `whittleBisectionEst`, `whittleBisection_error_le`,
    `whittleOnlinePolicy`, `whittleOnlinePolicy_satisfiesActivationConstraint`.
  * Section 4.4, Algorithm 3,
    Theorem 3, Remark (`\eqref{eq:H-bound}`):
    `boundaryInterpEstimate`, `approxWhittleIndex`, `approxWhittle_error_bound`,
    `discrete_linear_interp_error_le`, `rowCurvatureBound`, `approxWhittle_curvature_bound`.
  * Section 5.2 witnesses: `whittleIndexable_sec52Class1Params`,
    `whittleIndexable_sec52Class2Params`, `sec52TwoArmSystem`,
    `sec52TwoArmSystem_indexable_and_feasible`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology

namespace Papers.arxiv_2605_24714

/-! ### Relaxed Action Space and Single-Arm Subsidy Dynamics -/

/-- Extended single-arm action set for the Lagrangian relaxation: the three active ISAC modes
(`sense`, `comm`, `joint`) together with the passive `idle` action (`u = 3`). -/
inductive RelaxedAction : Type
  | sense | comm | joint | idle
  deriving DecidableEq, Repr

/-- Embed an active `ISACAction` into `RelaxedAction`. -/
def ISACAction.toRelaxed : ISACAction → RelaxedAction
  | .sense => .sense | .comm => .comm | .joint => .joint

namespace RelaxedAction

/-- Finite enumeration of the four relaxed actions. -/
instance instFintype : Fintype RelaxedAction where
  elems := {.sense, .comm, .joint, .idle}
  complete := by rintro (_ | _ | _ | _) <;> simp

/-- Nonemptiness of `RelaxedAction`. -/
instance instNonempty : Nonempty RelaxedAction := ⟨.idle⟩

/-- Discrete measurable space on `RelaxedAction`. -/
instance instMeasurableSpace : MeasurableSpace RelaxedAction := ⊤

/-- Singleton measurability on `RelaxedAction`. -/
instance instMeasurableSingletonClass : MeasurableSingletonClass RelaxedAction := ⟨fun _ ↦ trivial⟩

/-- Extract the underlying active `ISACAction`, returning `none` for `.idle`. -/
def toISACAction? : RelaxedAction → Option ISACAction
  | .sense => some .sense | .comm => some .comm | .joint => some .joint | .idle => none

@[simp, grind =] theorem toISACAction?_sense : toISACAction? .sense = some .sense := rfl
@[simp, grind =] theorem toISACAction?_comm : toISACAction? .comm = some .comm := rfl
@[simp, grind =] theorem toISACAction?_joint : toISACAction? .joint = some .joint := rfl
@[simp, grind =] theorem toISACAction?_idle : toISACAction? .idle = none := rfl
@[simp, grind =] theorem toISACAction?_toRelaxed (u : ISACAction) :
    u.toRelaxed.toISACAction? = some u := by cases u <;> rfl

end RelaxedAction

@[simp, grind =] theorem ISACAction.toRelaxed_sense : ISACAction.sense.toRelaxed = .sense := rfl
@[simp, grind =] theorem ISACAction.toRelaxed_comm : ISACAction.comm.toRelaxed = .comm := rfl
@[simp, grind =] theorem ISACAction.toRelaxed_joint : ISACAction.joint.toRelaxed = .joint := rfl
@[simp] theorem ISACAction.toRelaxed_ne_idle (u : ISACAction) : u.toRelaxed ≠ .idle := by
  cases u <;> simp

/-- One-step state transition under a `RelaxedAction`: `.idle` gives `failState s`, while active
modes follow `stepState`. -/
def relaxedStepState (s : ReachableState) (u : RelaxedAction) (succ : Bool) : ReachableState :=
  match u.toISACAction? with | some u' => stepState s u' succ | none => failState s

/-- Equational unfolding of `relaxedStepState`. -/
theorem relaxedStepState_def (s : ReachableState) (u : RelaxedAction) (succ : Bool) :
    relaxedStepState s u succ =
      match u.toISACAction? with | some u' => stepState s u' succ | none => failState s := rfl

@[simp, grind =] theorem relaxedStepState_toRelaxed (s : ReachableState) (u : ISACAction)
    (succ : Bool) : relaxedStepState s u.toRelaxed succ = stepState s u succ := by cases u <;> rfl
@[simp, grind =] theorem relaxedStepState_sense (s : ReachableState) (succ : Bool) :
    relaxedStepState s .sense succ = stepState s .sense succ := rfl
@[simp, grind =] theorem relaxedStepState_comm (s : ReachableState) (succ : Bool) :
    relaxedStepState s .comm succ = stepState s .comm succ := rfl
@[simp, grind =] theorem relaxedStepState_joint (s : ReachableState) (succ : Bool) :
    relaxedStepState s .joint succ = stepState s .joint succ := rfl
@[simp, grind =] theorem relaxedStepState_idle (s : ReachableState) (succ : Bool) :
    relaxedStepState s .idle succ = failState s := rfl

/-- Success probability under a `RelaxedAction`: `0` for `.idle`, and `p.actionProb u'` for
active modes. -/
def relaxedActionProb (p : ISACParams) (u : RelaxedAction) : ℝ :=
  match u.toISACAction? with | some u' => p.actionProb u' | none => 0

/-- Equational unfolding of `relaxedActionProb`. -/
theorem relaxedActionProb_def (p : ISACParams) (u : RelaxedAction) :
    relaxedActionProb p u =
      match u.toISACAction? with | some u' => p.actionProb u' | none => 0 := rfl

@[simp, grind =] theorem relaxedActionProb_toRelaxed (p : ISACParams) (u : ISACAction) :
    relaxedActionProb p u.toRelaxed = p.actionProb u := by cases u <;> rfl
@[simp, grind =] theorem relaxedActionProb_sense (p : ISACParams) :
    relaxedActionProb p .sense = p.lam₀ := rfl
@[simp, grind =] theorem relaxedActionProb_comm (p : ISACParams) :
    relaxedActionProb p .comm = p.lam₁ := rfl
@[simp, grind =] theorem relaxedActionProb_joint (p : ISACParams) :
    relaxedActionProb p .joint = p.lam₂ := rfl
@[simp, grind =] theorem relaxedActionProb_idle (p : ISACParams) :
    relaxedActionProb p .idle = 0 := rfl

/-- Nonnegativity of `relaxedActionProb p u` under `IsOrderedISAC p`. -/
theorem IsOrderedISAC.relaxedActionProb_nonneg {p : ISACParams} (hp : IsOrderedISAC p)
    (u : RelaxedAction) : 0 ≤ relaxedActionProb p u := by
  cases u; exacts [hp.lam₀_pos.le, hp.lam₁_pos.le, hp.lam₂_pos.le, le_rfl]

/-- Upper bound `relaxedActionProb p u ≤ 1` under `IsOrderedISAC p`. -/
theorem IsOrderedISAC.relaxedActionProb_le_one {p : ISACParams} (hp : IsOrderedISAC p)
    (u : RelaxedAction) : relaxedActionProb p u ≤ 1 := by
  cases u; exacts [hp.lam₀_lt_one.le, hp.lam₁_lt_one.le, hp.lam₂_lt_one.le, zero_le_one]

/-- Nonnegativity of `1 - relaxedActionProb p u` under `IsOrderedISAC p`. -/
theorem IsOrderedISAC.one_sub_relaxedActionProb_nonneg {p : ISACParams} (hp : IsOrderedISAC p)
    (u : RelaxedAction) : 0 ≤ 1 - relaxedActionProb p u :=
  sub_nonneg.mpr (hp.relaxedActionProb_le_one u)

/-- Relaxed one-step stage cost with idle subsidy `W`:
`s.αm + p.actionCost u'` for active actions, and `s.αm - W` for `.idle`. -/
def relaxedStageCost (p : ISACParams) (W : ℝ) (s : ReachableState) (u : RelaxedAction) : ℝ :=
  match u.toISACAction? with | some u' => (s.αm : ℝ) + p.actionCost u' | none => (s.αm : ℝ) - W

/-- Equational unfolding of `relaxedStageCost`. -/
theorem relaxedStageCost_def (p : ISACParams) (W : ℝ) (s : ReachableState) (u : RelaxedAction) :
    relaxedStageCost p W s u =
      match u.toISACAction? with
      | some u' => (s.αm : ℝ) + p.actionCost u' | none => (s.αm : ℝ) - W := rfl

@[simp, grind =] theorem relaxedStageCost_toRelaxed (p : ISACParams) (W : ℝ) (s : ReachableState)
    (u : ISACAction) : relaxedStageCost p W s u.toRelaxed = stageCost p s u := by cases u <;> rfl
@[simp, grind =] theorem relaxedStageCost_sense (p : ISACParams) (W : ℝ) (s : ReachableState) :
    relaxedStageCost p W s .sense = (s.αm : ℝ) + p.c₀ := rfl
@[simp, grind =] theorem relaxedStageCost_comm (p : ISACParams) (W : ℝ) (s : ReachableState) :
    relaxedStageCost p W s .comm = (s.αm : ℝ) + p.c₁ := rfl
@[simp, grind =] theorem relaxedStageCost_joint (p : ISACParams) (W : ℝ) (s : ReachableState) :
    relaxedStageCost p W s .joint = (s.αm : ℝ) + p.c₂ := rfl
@[simp, grind =] theorem relaxedStageCost_idle (p : ISACParams) (W : ℝ) (s : ReachableState) :
    relaxedStageCost p W s .idle = (s.αm : ℝ) - W := rfl

/-! ### Multi-Source RMAB Formulation and Lagrangian Relaxation -/

/-- Parameter family for an `N`-subsystem multi-source ISAC RMAB. -/
abbrev MultiSourceSystem (N : ℕ) : Type := Fin N → ISACParams

/-- Activation-constraint predicate `∑_{i=1}^N d_{π^i}(k) ≤ M` for a multi-source Markov
policy `π : ℕ → (Fin N → ReachableState) → Fin N → RelaxedAction`
(`\eqref{eq:multi-source-problem}`). -/
def SatisfiesActivationConstraint {N : ℕ} (M : ℕ)
    (π : ℕ → (Fin N → ReachableState) → Fin N → RelaxedAction) : Prop :=
  ∀ k s, (Finset.univ.filter fun i : Fin N ↦ π k s i ≠ .idle).card ≤ M

/-- Equational unfolding of `SatisfiesActivationConstraint`. -/
theorem satisfiesActivationConstraint_def {N : ℕ} (M : ℕ)
    (π : ℕ → (Fin N → ReachableState) → Fin N → RelaxedAction) :
    SatisfiesActivationConstraint M π ↔
      ∀ k s, (Finset.univ.filter fun i : Fin N ↦ π k s i ≠ .idle).card ≤ M := Iff.rfl

/-- Canonical infinite-product probability measure of i.i.d. `Uniform[0, 1]^N` channel draws
across all discrete time slots `k ∈ ℕ`. -/
noncomputable def multiSlotProb (N : ℕ) : Measure (ℕ → Fin N → ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ Measure.pi (fun _ : Fin N ↦ slotProb))

/-- `multiSlotProb N` is a probability measure. -/
noncomputable instance instIsProbabilityMeasureMultiSlotProb (N : ℕ) :
    IsProbabilityMeasure (multiSlotProb N) := by
  rw [multiSlotProb]; infer_instance

/-- Finite-prefix state rollout of the `N`-arm system under policy `π` and noise prefix `v`. -/
noncomputable def multiSourceStatePrefix {N : ℕ} (sys : MultiSourceSystem N)
    (π : ℕ → (Fin N → ReachableState) → Fin N → RelaxedAction)
    (s₀ : Fin N → ReachableState) : ∀ k : ℕ, (Fin k → Fin N → ℝ) → (Fin N → ReachableState)
  | 0, _ => s₀
  | k + 1, v => fun i ↦
    let sk := multiSourceStatePrefix sys π s₀ k (fun j ↦ v j.castSucc)
    let uk := π k sk i
    relaxedStepState (sk i) uk (decide (v (Fin.last k) i ≤ relaxedActionProb (sys i) uk))

@[simp, grind =]
theorem multiSourceStatePrefix_zero {N : ℕ} (sys : MultiSourceSystem N)
    (π : ℕ → (Fin N → ReachableState) → Fin N → RelaxedAction)
    (s₀ : Fin N → ReachableState) (v : Fin 0 → Fin N → ℝ) :
    multiSourceStatePrefix sys π s₀ 0 v = s₀ := rfl

/-- Pathwise state `S_k(ω) : Fin N → ReachableState` under `multiSlotProb N`. -/
noncomputable def multiSourceState {N : ℕ} (sys : MultiSourceSystem N)
    (π : ℕ → (Fin N → ReachableState) → Fin N → RelaxedAction)
    (s₀ : Fin N → ReachableState) (k : ℕ) (ω : ℕ → Fin N → ℝ) : Fin N → ReachableState :=
  multiSourceStatePrefix sys π s₀ k (fun j ↦ ω j.1)

/-- Pathwise action `u_k(ω) : Fin N → RelaxedAction` under `multiSlotProb N`. -/
noncomputable def multiSourceAction {N : ℕ} (sys : MultiSourceSystem N)
    (π : ℕ → (Fin N → ReachableState) → Fin N → RelaxedAction)
    (s₀ : Fin N → ReachableState) (k : ℕ) (ω : ℕ → Fin N → ℝ) : Fin N → RelaxedAction :=
  π k (multiSourceState sys π s₀ k ω)

/-- Multi-source relaxed stage cost `∑_{i=1}^N (g(S^i, u^i) - W 1{u^i = 3})`. -/
def multiSourceStageCost {N : ℕ} (sys : MultiSourceSystem N) (W : ℝ)
    (s : Fin N → ReachableState) (u : Fin N → RelaxedAction) : ℝ :=
  ∑ i : Fin N, relaxedStageCost (sys i) W (s i) (u i)

/-- Expected relaxed multi-source stage cost at slot `k`. -/
noncomputable def multiSourceStepCost {N : ℕ} (sys : MultiSourceSystem N) (W : ℝ)
    (π : ℕ → (Fin N → ReachableState) → Fin N → RelaxedAction)
    (s₀ : Fin N → ReachableState) (k : ℕ) : ℝ :=
  ∫ ω : ℕ → Fin N → ℝ, multiSourceStageCost sys W (multiSourceState sys π s₀ k ω)
    (multiSourceAction sys π s₀ k ω) ∂multiSlotProb N

/-- Infinite-horizon Lagrangian-relaxed discounted objective `\eqref{eq:relaxed-problem}`:
`∑' k, γ^k * 𝔼[∑_i (g(S^i_k, u^i_k) - W 1{u^i_k = 3})]`. -/
noncomputable def lagrangianRelaxedCost {N : ℕ} (sys : MultiSourceSystem N)
    (γ W : ℝ) (π : ℕ → (Fin N → ReachableState) → Fin N → RelaxedAction)
    (s₀ : Fin N → ReachableState) : ℝ :=
  ∑' k : ℕ, γ ^ k * multiSourceStepCost sys W π s₀ k

/-- Infinite-horizon discounted cost `\eqref{eq:multi-source-problem}` of the constrained RMAB
(the `W = 0` specialization of `lagrangianRelaxedCost`). -/
noncomputable def multiSourceDiscountedCost {N : ℕ} (sys : MultiSourceSystem N)
    (γ : ℝ) (π : ℕ → (Fin N → ReachableState) → Fin N → RelaxedAction)
    (s₀ : Fin N → ReachableState) : ℝ :=
  lagrangianRelaxedCost sys γ 0 π s₀

private lemma relaxedStepState_αm_le (s : ReachableState) (u : RelaxedAction) (b : Bool) :
    (relaxedStepState s u b).αm ≤ s.αm + 1 := by cases b <;> cases u <;> simp [s.αb_le_αm]

/-- Linear growth bound `(S_k^i).αm ≤ (s₀^i).αm + k` along any prefix rollout. -/
theorem αm_multiSourceStatePrefix_le {N : ℕ} (sys : MultiSourceSystem N)
    (π : ℕ → (Fin N → ReachableState) → Fin N → RelaxedAction)
    (s₀ : Fin N → ReachableState) : ∀ (k : ℕ) (v : Fin k → Fin N → ℝ) (i : Fin N),
      (multiSourceStatePrefix sys π s₀ k v i).αm ≤ (s₀ i).αm + k
  | 0, _, _ => by simp
  | k + 1, v, i => by
    dsimp only [multiSourceStatePrefix]
    set sk := multiSourceStatePrefix sys π s₀ k (fun j ↦ v j.castSucc)
    have ih := αm_multiSourceStatePrefix_le sys π s₀ k (fun j ↦ v j.castSucc) i
    have hstep := relaxedStepState_αm_le (sk i) (π k sk i)
      (decide (v (Fin.last k) i ≤ relaxedActionProb (sys i) (π k sk i)))
    change (sk i).αm ≤ (s₀ i).αm + k at ih; omega

private lemma measurable_of_countable_dom' {α β : Type*} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] [MeasurableSpace β] (f : α → β) : Measurable f := by
  intro s _; rw [← Set.biUnion_of_singleton (f ⁻¹' s)]
  exact MeasurableSet.biUnion (Set.to_countable _) fun a _ ↦ measurableSet_singleton a

private lemma measurable_decide_le' {α : Type*} [MeasurableSpace α] {f g : α → ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun a ↦ decide (f a ≤ g a)) := by
  rw [show (fun a ↦ decide (f a ≤ g a)) = fun a ↦ if f a ≤ g a then true else false by
    ext a; by_cases h : f a ≤ g a <;> simp [h]]
  exact Measurable.ite (measurableSet_le hf hg) measurable_const measurable_const

private lemma measurable_multiSourceStatePrefix {N : ℕ} (sys : MultiSourceSystem N)
    (π : ℕ → (Fin N → ReachableState) → Fin N → RelaxedAction)
    (s₀ : Fin N → ReachableState) : ∀ k : ℕ, Measurable (multiSourceStatePrefix sys π s₀ k)
  | 0 => measurable_const
  | k + 1 => by
    have hproj : Measurable (fun (v : Fin (k + 1) → Fin N → ℝ) (j : Fin k) ↦ v j.castSucc) :=
      measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.castSucc
    have hprev := (measurable_multiSourceStatePrefix sys π s₀ k).comp hproj
    rw [measurable_pi_iff]; intro i
    have hsk := (measurable_pi_apply i).comp hprev
    have huk := (measurable_of_countable_dom'
      (fun s : Fin N → ReachableState ↦ π k s i)).comp hprev
    have hlast : Measurable (fun v : Fin (k + 1) → Fin N → ℝ ↦ v (Fin.last k) i) :=
      (measurable_pi_apply i).comp (measurable_pi_apply (Fin.last k))
    have hsucc := measurable_decide_le' hlast
      ((measurable_of_countable_dom' (relaxedActionProb (sys i))).comp huk)
    exact (measurable_of_countable_dom' fun x : (ReachableState × RelaxedAction) × Bool ↦
      relaxedStepState x.1.1 x.1.2 x.2).comp ((hsk.prodMk huk).prodMk hsucc)

private lemma abs_multiSourceStageCost_le {N : ℕ} (sys : MultiSourceSystem N)
    (hsys : ∀ i, IsOrderedISAC (sys i)) (W : ℝ)
    (π : ℕ → (Fin N → ReachableState) → Fin N → RelaxedAction)
    (s₀ : Fin N → ReachableState) (k : ℕ) (ω : ℕ → Fin N → ℝ) :
    |multiSourceStageCost sys W (multiSourceState sys π s₀ k ω)
        (multiSourceAction sys π s₀ k ω)| ≤
      (∑ i : Fin N, ((s₀ i).αm : ℝ)) + (N : ℝ) * (k : ℝ) +
        (∑ i : Fin N, (sys i).c₂) + (N : ℝ) * |W| := by
  rw [multiSourceStageCost]
  have hterm : ∀ i : Fin N,
      |relaxedStageCost (sys i) W (multiSourceState sys π s₀ k ω i)
          (multiSourceAction sys π s₀ k ω i)| ≤
        ((s₀ i).αm : ℝ) + (k : ℝ) + (sys i).c₂ + |W| := fun i ↦ by
    have hα : ((multiSourceState sys π s₀ k ω i).αm : ℝ) ≤ (s₀ i).αm + k := by
      exact_mod_cast αm_multiSourceStatePrefix_le sys π s₀ k (fun j ↦ ω j.1) i
    cases hact : multiSourceAction sys π s₀ k ω i with
    | idle =>
      rw [relaxedStageCost_idle]; refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (Nat.cast_nonneg _)]; linarith [(hsys i).c₂_nonneg]
    | sense =>
      rw [relaxedStageCost_sense, abs_of_nonneg (add_nonneg (Nat.cast_nonneg _) (hsys i).c₀_nonneg)]
      linarith [(hsys i).c₀_le_c₂, abs_nonneg W]
    | comm =>
      rw [relaxedStageCost_comm, abs_of_nonneg (add_nonneg (Nat.cast_nonneg _) (hsys i).c₁_nonneg)]
      linarith [(hsys i).c₁_le_c₂, abs_nonneg W]
    | joint =>
      rw [relaxedStageCost_joint, abs_of_nonneg (add_nonneg (Nat.cast_nonneg _) (hsys i).c₂_nonneg)]
      linarith [abs_nonneg W]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq ?_)
  simp [Finset.sum_add_distrib, Finset.card_univ, Fintype.card_fin]

private lemma integrable_multiSourceStageCost {N : ℕ} (sys : MultiSourceSystem N)
    (hsys : ∀ i, IsOrderedISAC (sys i)) (W : ℝ)
    (π : ℕ → (Fin N → ReachableState) → Fin N → RelaxedAction)
    (s₀ : Fin N → ReachableState) (k : ℕ) :
    Integrable (fun ω : ℕ → Fin N → ℝ ↦
      multiSourceStageCost sys W (multiSourceState sys π s₀ k ω)
        (multiSourceAction sys π s₀ k ω)) (multiSlotProb N) := by
  have hproj : Measurable (fun (ω : ℕ → Fin N → ℝ) (j : Fin k) ↦ ω j.1) :=
    measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.1
  have hm : Measurable (fun ω : ℕ → Fin N → ℝ ↦
      multiSourceStageCost sys W (multiSourceState sys π s₀ k ω)
        (multiSourceAction sys π s₀ k ω)) :=
    ((measurable_of_countable_dom' (fun s : Fin N → ReachableState ↦
      multiSourceStageCost sys W s (π k s))).comp
      (measurable_multiSourceStatePrefix sys π s₀ k)).comp hproj
  refine Integrable.of_bound hm.aestronglyMeasurable
    ((∑ i : Fin N, ((s₀ i).αm : ℝ)) + (N : ℝ) * (k : ℝ) +
      (∑ i : Fin N, (sys i).c₂) + (N : ℝ) * |W|)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]; exact abs_multiSourceStageCost_le sys hsys W π s₀ k ω

/-- Summability of the discounted multi-source step costs for `0 ≤ γ < 1`. -/
theorem summable_multiSourceStepCost {N : ℕ} (sys : MultiSourceSystem N)
    (hsys : ∀ i, IsOrderedISAC (sys i)) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (W : ℝ)
    (π : ℕ → (Fin N → ReachableState) → Fin N → RelaxedAction)
    (s₀ : Fin N → ReachableState) :
    Summable (fun k : ℕ ↦ γ ^ k * multiSourceStepCost sys W π s₀ k) := by
  let A : ℝ := ∑ i : Fin N, ((s₀ i).αm : ℝ)
  let C : ℝ := (∑ i : Fin N, (sys i).c₂) + (N : ℝ) * |W|
  have hmaj : Summable (fun k : ℕ ↦ γ ^ k * (A + (N : ℝ) * (k : ℝ) + C)) := by
    have h1 := (summable_geometric_of_lt_one hγ0 hγ1).mul_left (A + C)
    have hnorm : ‖γ‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hγ0]
    have h2' : Summable (fun k : ℕ ↦ (k : ℝ) * γ ^ k) := by
      simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hnorm
    exact (h1.add (h2'.mul_left (N : ℝ))).congr fun k ↦ by ring
  refine Summable.of_norm_bounded hmaj fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ0 k)]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hγ0 k)
  rw [multiSourceStepCost, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [show A + (N : ℝ) * (k : ℝ) + C =
      ∫ _ : ℕ → Fin N → ℝ, (A + (N : ℝ) * (k : ℝ) + C) ∂multiSlotProb N by simp]
  refine integral_mono (integrable_multiSourceStageCost sys hsys W π s₀ k).norm
    (integrable_const _) fun ω ↦ ?_
  rw [Real.norm_eq_abs]
  exact (abs_multiSourceStageCost_le sys hsys W π s₀ k ω).trans_eq (by dsimp [A, C]; ring)

/-- Lagrangian relaxation lower bound for feasible policies (`0 ≤ W`):
`lagrangianRelaxedCost sys γ W π s₀ + W * (N - M) / (1 - γ) ≤
  multiSourceDiscountedCost sys γ π s₀`. -/
theorem lagrangianRelaxedCost_le_multiSourceDiscountedCost {N M : ℕ}
    (sys : MultiSourceSystem N) (hsys : ∀ i, IsOrderedISAC (sys i))
    {γ W : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hW : 0 ≤ W)
    {π : ℕ → (Fin N → ReachableState) → Fin N → RelaxedAction}
    (hπ : SatisfiesActivationConstraint M π) (s₀ : Fin N → ReachableState) :
    lagrangianRelaxedCost sys γ W π s₀ + W * ((N : ℝ) - (M : ℝ)) / (1 - γ) ≤
      multiSourceDiscountedCost sys γ π s₀ := by
  have hstep : ∀ k : ℕ, multiSourceStepCost sys W π s₀ k + W * ((N : ℝ) - (M : ℝ)) ≤
      multiSourceStepCost sys 0 π s₀ k := fun k ↦ by
    rw [multiSourceStepCost, multiSourceStepCost, show W * ((N : ℝ) - (M : ℝ)) =
        ∫ _ : ℕ → Fin N → ℝ, W * ((N : ℝ) - (M : ℝ)) ∂multiSlotProb N by simp,
      ← integral_add (integrable_multiSourceStageCost sys hsys W π s₀ k) (integrable_const _)]
    refine integral_mono ((integrable_multiSourceStageCost sys hsys W π s₀ k).add
      (integrable_const _)) (integrable_multiSourceStageCost sys hsys 0 π s₀ k) fun ω ↦ ?_
    set s := multiSourceState sys π s₀ k ω
    set u := multiSourceAction sys π s₀ k ω
    have hidle_card : N - M ≤ (Finset.univ.filter fun i : Fin N ↦ u i = .idle).card := by
      have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N)))
        (p := fun i ↦ u i = .idle)
      simp only [Finset.card_univ, Fintype.card_fin] at hpart
      have hact' : (Finset.univ.filter fun i : Fin N ↦ ¬ u i = .idle).card ≤ M := hπ k s
      omega
    have hidle_real : (N : ℝ) - (M : ℝ) ≤
        ((Finset.univ.filter fun i : Fin N ↦ u i = .idle).card : ℝ) := by
      refine le_trans ?_ (Nat.cast_le.mpr hidle_card)
      by_cases hMN : M ≤ N
      · rw [Nat.cast_sub hMN]
      · simp [Nat.sub_eq_zero_of_le (Nat.lt_of_not_le hMN).le]; linarith
    have hsum_diff : multiSourceStageCost sys 0 s u - multiSourceStageCost sys W s u =
        W * ((Finset.univ.filter fun i : Fin N ↦ u i = .idle).card : ℝ) := by
      simp only [multiSourceStageCost, ← Finset.sum_sub_distrib]
      have hpt : ∀ i : Fin N,
          relaxedStageCost (sys i) 0 (s i) (u i) - relaxedStageCost (sys i) W (s i) (u i) =
            if u i = .idle then W else 0 := fun i ↦ by cases u i <;> simp
      simp_rw [hpt, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      ring
    nlinarith
  have hsumW := summable_multiSourceStepCost sys hsys hγ0 hγ1 W π s₀
  have hsum0 := summable_multiSourceStepCost sys hsys hγ0 hγ1 0 π s₀
  have hsumC : Summable (fun k : ℕ ↦ γ ^ k * (W * ((N : ℝ) - (M : ℝ)))) :=
    (summable_geometric_of_lt_one hγ0 hγ1).mul_right _
  have hle_sum := (hsumW.add hsumC).tsum_le_tsum (fun k ↦ by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left (hstep k) (pow_nonneg hγ0 k)) hsum0
  rw [hsumW.tsum_add hsumC, tsum_mul_right, tsum_geometric_of_lt_one hγ0 hγ1] at hle_sum
  simpa only [lagrangianRelaxedCost, multiSourceDiscountedCost, div_eq_mul_inv, mul_comm,
    mul_assoc, mul_left_comm] using hle_sum

/-! ### Relaxed Single-Arm Bellman Operator and Sensitivity Bounds -/

private lemma convex_comb_abs_le {q a b B : ℝ} (hq0 : 0 ≤ q) (hq1 : 0 ≤ 1 - q)
    (ha : |a| ≤ B) (hb : |b| ≤ B) : |q * a + (1 - q) * b| ≤ B := by
  calc |q * a + (1 - q) * b| ≤ |q * a| + |(1 - q) * b| := abs_add_le _ _
    _ = q * |a| + (1 - q) * |b| := by rw [abs_mul, abs_mul, abs_of_nonneg hq0, abs_of_nonneg hq1]
    _ ≤ q * B + (1 - q) * B :=
        add_le_add (mul_le_mul_of_nonneg_left ha hq0) (mul_le_mul_of_nonneg_left hb hq1)
    _ = B := by ring

private lemma convex_comb_le {q a b B : ℝ} (hq0 : 0 ≤ q) (hq1 : 0 ≤ 1 - q)
    (ha : a ≤ B) (hb : b ≤ B) : q * a + (1 - q) * b ≤ B := by
  calc q * a + (1 - q) * b ≤ q * B + (1 - q) * B :=
        add_le_add (mul_le_mul_of_nonneg_left ha hq0) (mul_le_mul_of_nonneg_left hb hq1)
    _ = B := by ring

private lemma relaxed_aoiWeight_step_le {ρ : ℝ} (hρ : 1 ≤ ρ) (s : ReachableState)
    (u : RelaxedAction) (b : Bool) :
    aoiWeight ρ (relaxedStepState s u b) ≤ ρ * aoiWeight ρ s := by
  rw [aoiWeight_apply, aoiWeight_apply]
  exact (pow_le_pow_right₀ hρ (relaxedStepState_αm_le s u b)).trans_eq (pow_succ' ρ s.αm)

private lemma relaxed_add_const_le_mul_aoiWeight {ρ : ℝ} (hρ : 1 < ρ) (C : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s : ReachableState, (s.αm : ℝ) + C ≤ K * aoiWeight ρ s := by
  have hδ : 0 < ρ - 1 := sub_pos.mpr hρ
  refine ⟨(ρ - 1)⁻¹ + max C 0, add_nonneg (inv_nonneg.mpr hδ.le) (le_max_right C 0), fun s ↦ ?_⟩
  have hpow1 : (1 : ℝ) ≤ ρ ^ s.αm := one_le_pow₀ hρ.le
  have hbern : 1 + (s.αm : ℝ) * (ρ - 1) ≤ ρ ^ s.αm := by
    simpa [add_sub_cancel] using one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ ρ - 1) s.αm
  have hm_le : (s.αm : ℝ) ≤ (ρ - 1)⁻¹ * ρ ^ s.αm := by
    rw [← div_eq_inv_mul, le_div_iff₀ hδ]; linarith
  have hC_le : C ≤ max C 0 * ρ ^ s.αm :=
    (le_max_left C 0).trans (le_mul_of_one_le_right (le_max_right C 0) hpow1)
  rw [aoiWeight_apply]; linarith

private lemma abs_inf'_sub_inf'_le' {α : Type*} [Fintype α]
    (hne : (Finset.univ : Finset α).Nonempty) (f g : α → ℝ) {B : ℝ}
    (hB : ∀ a, |f a - g a| ≤ B) : |Finset.univ.inf' hne f - Finset.univ.inf' hne g| ≤ B := by
  have hup : ∀ f₁ g₁ : α → ℝ, (∀ a, f₁ a - g₁ a ≤ B) →
      Finset.univ.inf' hne f₁ - Finset.univ.inf' hne g₁ ≤ B := fun f₁ g₁ hfg ↦ by
    suffices Finset.univ.inf' hne f₁ - B ≤ Finset.univ.inf' hne g₁ by linarith
    rw [Finset.le_inf'_iff]; exact fun a ha ↦ by linarith [Finset.inf'_le f₁ ha, hfg a]
  rw [abs_sub_le_iff]
  exact ⟨hup f g fun a ↦ (abs_sub_le_iff.mp (hB a)).1,
    hup g f fun a ↦ (abs_sub_le_iff.mp (hB a)).2⟩

private lemma abs_sup'_sub_sup'_le' {α : Type*} [Fintype α]
    (hne : (Finset.univ : Finset α).Nonempty) (f g : α → ℝ) {B : ℝ}
    (hB : ∀ a, |f a - g a| ≤ B) : |Finset.univ.sup' hne f - Finset.univ.sup' hne g| ≤ B := by
  have hup : ∀ f₁ g₁ : α → ℝ, (∀ a, f₁ a - g₁ a ≤ B) →
      Finset.univ.sup' hne f₁ - Finset.univ.sup' hne g₁ ≤ B := fun f₁ g₁ hfg ↦ by
    suffices Finset.univ.sup' hne f₁ ≤ Finset.univ.sup' hne g₁ + B by linarith
    rw [Finset.sup'_le_iff]; exact fun a ha ↦ by linarith [Finset.le_sup' g₁ ha, hfg a]
  rw [abs_sub_le_iff]
  exact ⟨hup f g fun a ↦ (abs_sub_le_iff.mp (hB a)).1,
    hup g f fun a ↦ (abs_sub_le_iff.mp (hB a)).2⟩

/-- Relaxed single-arm action-value expression `Q_u(s, W)` for `u ∈ {0, 1, 2, 3}`. -/
def relaxedBellmanQ (p : ISACParams) (W : ℝ) (V : ReachableState → ℝ)
    (s : ReachableState) (u : RelaxedAction) : ℝ :=
  relaxedStageCost p W s u +
    p.γ * (relaxedActionProb p u * V (relaxedStepState s u true) +
      (1 - relaxedActionProb p u) * V (relaxedStepState s u false))

/-- Equational unfolding of `relaxedBellmanQ`. -/
theorem relaxedBellmanQ_def (p : ISACParams) (W : ℝ) (V : ReachableState → ℝ)
    (s : ReachableState) (u : RelaxedAction) :
    relaxedBellmanQ p W V s u = relaxedStageCost p W s u +
      p.γ * (relaxedActionProb p u * V (relaxedStepState s u true) +
        (1 - relaxedActionProb p u) * V (relaxedStepState s u false)) := rfl

@[simp, grind =]
theorem relaxedBellmanQ_toRelaxed (p : ISACParams) (W : ℝ) (V : ReachableState → ℝ)
    (s : ReachableState) (u : ISACAction) :
    relaxedBellmanQ p W V s u.toRelaxed = bellmanQ p V s u := by
  simp [relaxedBellmanQ_def, bellmanQ_apply]

@[simp, grind =]
theorem relaxedBellmanQ_idle (p : ISACParams) (W : ℝ) (V : ReachableState → ℝ)
    (s : ReachableState) :
    relaxedBellmanQ p W V s .idle = (s.αm : ℝ) - W + p.γ * V (failState s) := by
  simp [relaxedBellmanQ_def]

/-- Relaxed single-arm Bellman optimality operator `(T_W V)(s) = min_{u} Q_u(s, W)`. -/
noncomputable def relaxedBellmanFun (p : ISACParams) (W : ℝ) (V : ReachableState → ℝ)
    (s : ReachableState) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (relaxedBellmanQ p W V s)

/-- Equational unfolding of `relaxedBellmanFun`. -/
theorem relaxedBellmanFun_def (p : ISACParams) (W : ℝ) (V : ReachableState → ℝ)
    (s : ReachableState) :
    relaxedBellmanFun p W V s = Finset.univ.inf' Finset.univ_nonempty (relaxedBellmanQ p W V s) :=
  rfl

theorem relaxedBellmanFun_le (p : ISACParams) (W : ℝ) (V : ReachableState → ℝ)
    (s : ReachableState) (u : RelaxedAction) :
    relaxedBellmanFun p W V s ≤ relaxedBellmanQ p W V s u :=
  Finset.inf'_le (relaxedBellmanQ p W V s) (Finset.mem_univ u)

theorem le_relaxedBellmanFun_iff (p : ISACParams) (W : ℝ) (V : ReachableState → ℝ)
    (s : ReachableState) {r : ℝ} :
    r ≤ relaxedBellmanFun p W V s ↔ ∀ u : RelaxedAction, r ≤ relaxedBellmanQ p W V s u := by
  rw [relaxedBellmanFun_def, Finset.le_inf'_iff]; simp

theorem exists_eq_relaxedBellmanFun (p : ISACParams) (W : ℝ) (V : ReachableState → ℝ)
    (s : ReachableState) :
    ∃ u : RelaxedAction, relaxedBellmanFun p W V s = relaxedBellmanQ p W V s u :=
  let ⟨u, _, hu⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (relaxedBellmanQ p W V s)
  ⟨u, hu⟩

/-- Monotonicity of `relaxedBellmanFun p W` in `V`. -/
theorem relaxedBellmanFun_mono {p : ISACParams} (hp : IsOrderedISAC p) (W : ℝ)
    {V₁ V₂ : ReachableState → ℝ} (hV : ∀ s, V₁ s ≤ V₂ s) (s : ReachableState) :
    relaxedBellmanFun p W V₁ s ≤ relaxedBellmanFun p W V₂ s := by
  rw [le_relaxedBellmanFun_iff]; intro u
  refine (relaxedBellmanFun_le p W V₁ s u).trans ?_
  simp only [relaxedBellmanQ_def]
  have h1 := mul_le_mul_of_nonneg_left (hV (relaxedStepState s u true))
    (hp.relaxedActionProb_nonneg u)
  have h2 := mul_le_mul_of_nonneg_left (hV (relaxedStepState s u false))
    (hp.one_sub_relaxedActionProb_nonneg u)
  linarith [mul_le_mul_of_nonneg_left (add_le_add h1 h2) hp.γ_pos.le]

/-- Weighted growth preservation of `relaxedBellmanFun p W` in `ℬ_w` for `1 < ρ` and `W : ℝ`. -/
theorem relaxedBellmanFun_weighted_bdd {p : ISACParams} (hp : IsOrderedISAC p) (W : ℝ)
    {ρ : ℝ} (hρ : 1 < ρ) (V : WeightedSupFun ReachableState (aoiWeight ρ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ReachableState, |relaxedBellmanFun p W V s| ≤ C * aoiWeight ρ s := by
  obtain ⟨CV, hCV0, hCV⟩ := V.bdd
  obtain ⟨Kg, hKg0, hKg⟩ := relaxed_add_const_le_mul_aoiWeight hρ (max p.c₂ |W|)
  refine ⟨Kg + p.γ * ρ * CV,
    add_nonneg hKg0 (mul_nonneg (mul_nonneg hp.γ_pos.le (zero_lt_one.trans hρ).le) hCV0),
    fun s ↦ ?_⟩
  obtain ⟨u, hu⟩ := exists_eq_relaxedBellmanFun p W V s
  rw [hu]
  have hstep : ∀ b : Bool, |V (relaxedStepState s u b)| ≤ CV * (ρ * aoiWeight ρ s) := fun b ↦
    (hCV _).trans (mul_le_mul_of_nonneg_left (relaxed_aoiWeight_step_le hρ.le s u b) hCV0)
  have hg : |relaxedStageCost p W s u| ≤ Kg * aoiWeight ρ s := by
    refine le_trans ?_ (hKg s)
    cases u with
    | idle =>
      rw [relaxedStageCost_idle]; refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact add_le_add le_rfl (le_max_right _ _)
    | sense =>
      rw [relaxedStageCost_sense, abs_of_nonneg (add_nonneg (Nat.cast_nonneg _) hp.c₀_nonneg)]
      exact add_le_add le_rfl (hp.c₀_le_c₂.trans (le_max_left _ _))
    | comm =>
      rw [relaxedStageCost_comm, abs_of_nonneg (add_nonneg (Nat.cast_nonneg _) hp.c₁_nonneg)]
      exact add_le_add le_rfl (hp.c₁_le_c₂.trans (le_max_left _ _))
    | joint =>
      rw [relaxedStageCost_joint, abs_of_nonneg (add_nonneg (Nat.cast_nonneg _) hp.c₂_nonneg)]
      exact add_le_add le_rfl (le_max_left _ _)
  have hcomb := convex_comb_abs_le (hp.relaxedActionProb_nonneg u)
    (hp.one_sub_relaxedActionProb_nonneg u) (hstep true) (hstep false)
  calc |relaxedBellmanQ p W V s u|
      ≤ |relaxedStageCost p W s u| +
          |p.γ * (relaxedActionProb p u * V (relaxedStepState s u true) +
            (1 - relaxedActionProb p u) * V (relaxedStepState s u false))| := abs_add_le _ _
    _ ≤ Kg * aoiWeight ρ s + p.γ * (CV * (ρ * aoiWeight ρ s)) := by
        rw [abs_mul, abs_of_pos hp.γ_pos]
        exact add_le_add hg (mul_le_mul_of_nonneg_left hcomb hp.γ_pos.le)
    _ = (Kg + p.γ * ρ * CV) * aoiWeight ρ s := by ring

/-- Relaxed Bellman operator `T_W` on `WeightedSupFun ReachableState (aoiWeight ρ)` for `1 < ρ`.
-/
noncomputable def relaxedBellmanWeightedOp (p : ISACParams) (hp : IsOrderedISAC p) (W : ℝ)
    (ρ : ℝ) (hρ : 1 < ρ) (V : WeightedSupFun ReachableState (aoiWeight ρ)) :
    WeightedSupFun ReachableState (aoiWeight ρ) :=
  let h := relaxedBellmanFun_weighted_bdd hp W hρ V
  WeightedSupFun.ofFun (relaxedBellmanFun p W V) h.choose_spec.1 h.choose_spec.2

@[simp, grind =]
theorem relaxedBellmanWeightedOp_apply (p : ISACParams) (hp : IsOrderedISAC p) (W : ℝ)
    (ρ : ℝ) (hρ : 1 < ρ) (V : WeightedSupFun ReachableState (aoiWeight ρ))
    (s : ReachableState) :
    relaxedBellmanWeightedOp p hp W ρ hρ V s = relaxedBellmanFun p W V s := by
  rw [relaxedBellmanWeightedOp, WeightedSupFun.ofFun_apply]

/-- Contraction estimate `‖T_W V - T_W V'‖_w ≤ (γ * ρ) * ‖V - V'‖_w` on `ℬ_w` for `W : ℝ`. -/
theorem norm_relaxedBellmanWeightedOp_sub_le {p : ISACParams} (hp : IsOrderedISAC p) (W : ℝ)
    {ρ : ℝ} (hρ : 1 < ρ) (V₁ V₂ : WeightedSupFun ReachableState (aoiWeight ρ)) :
    let _ : IsPosWeight (aoiWeight ρ) := isPosWeight_aoiWeight (zero_lt_one.trans hρ)
    ‖relaxedBellmanWeightedOp p hp W ρ hρ V₁ - relaxedBellmanWeightedOp p hp W ρ hρ V₂‖ ≤
      (p.γ * ρ) * ‖V₁ - V₂‖ := by
  let _ : IsPosWeight (aoiWeight ρ) := isPosWeight_aoiWeight (zero_lt_one.trans hρ)
  refine (WeightedSupFun.norm_le_iff (mul_nonneg (mul_nonneg hp.γ_pos.le
    (zero_lt_one.trans hρ).le) (norm_nonneg (V₁ - V₂)))).mpr fun s ↦ ?_
  rw [WeightedSupFun.coe_sub, relaxedBellmanWeightedOp_apply, relaxedBellmanWeightedOp_apply,
    relaxedBellmanFun_def, relaxedBellmanFun_def]
  refine abs_inf'_sub_inf'_le' (Finset.univ_nonempty (α := RelaxedAction)) _ _ fun u ↦ ?_
  have hstep : ∀ b : Bool, |V₁ (relaxedStepState s u b) - V₂ (relaxedStepState s u b)| ≤
      ‖V₁ - V₂‖ * (ρ * aoiWeight ρ s) := fun b ↦ by
    have h1 := WeightedSupFun.abs_apply_le_norm_mul (V₁ - V₂) (relaxedStepState s u b)
    rw [WeightedSupFun.coe_sub] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (relaxed_aoiWeight_step_le hρ.le s u b)
      (norm_nonneg (V₁ - V₂)))
  have hcomb := convex_comb_abs_le (hp.relaxedActionProb_nonneg u)
    (hp.one_sub_relaxedActionProb_nonneg u) (hstep true) (hstep false)
  rw [show relaxedBellmanQ p W V₁ s u - relaxedBellmanQ p W V₂ s u =
      p.γ * (relaxedActionProb p u * (V₁ (relaxedStepState s u true) -
          V₂ (relaxedStepState s u true)) +
        (1 - relaxedActionProb p u) * (V₁ (relaxedStepState s u false) -
          V₂ (relaxedStepState s u false))) by simp only [relaxedBellmanQ_def]; ring,
    abs_mul, abs_of_pos hp.γ_pos]
  exact (mul_le_mul_of_nonneg_left hcomb hp.γ_pos.le).trans_eq (by ring)

/-- Fixed point of `relaxedBellmanWeightedOp` in `WeightedSupFun ReachableState (aoiWeight ρ)`. -/
noncomputable def relaxedOptValWeighted (p : ISACParams) (hp : IsOrderedISAC p) (W : ℝ)
    (ρ : ℝ) (hρ : 1 < ρ) (hγρ : p.γ * ρ < 1) :
    WeightedSupFun ReachableState (aoiWeight ρ) :=
  let _ : IsPosWeight (aoiWeight ρ) := isPosWeight_aoiWeight (zero_lt_one.trans hρ)
  closedContractingFixedPoint Set.univ_nonempty isClosed_univ (Set.mapsTo_univ _ _)
    (mul_nonneg hp.γ_pos.le (zero_lt_one.trans hρ).le) hγρ
    (dist_le_of_norm_sub_le fun V₁ _ V₂ _ ↦ norm_relaxedBellmanWeightedOp_sub_le hp W hρ V₁ V₂)

/-- Relaxed single-arm optimal value function `V(s, W)` for idle subsidy `W : ℝ`. -/
noncomputable def relaxedOptVal (p : ISACParams) (W : ℝ) (s : ReachableState) : ℝ := by
  classical
  exact if hp : IsOrderedISAC p then
    relaxedOptValWeighted p hp W (canonicalRho p) (one_lt_canonicalRho hp)
      (γ_mul_canonicalRho_lt_one hp) s
  else 0

/-- Bellman fixed-point equation `T_W V(·, W) = V(·, W)` for `relaxedOptVal p W`. -/
theorem relaxedBellmanFun_relaxedOptVal {p : ISACParams} (hp : IsOrderedISAC p) (W : ℝ)
    (s : ReachableState) :
    relaxedBellmanFun p W (relaxedOptVal p W) s = relaxedOptVal p W s := by
  let ρ := canonicalRho p; have hρ := one_lt_canonicalRho hp
  have hγρ := γ_mul_canonicalRho_lt_one hp
  let _ : IsPosWeight (aoiWeight ρ) := isPosWeight_aoiWeight (zero_lt_one.trans hρ)
  have hfix : relaxedBellmanWeightedOp p hp W ρ hρ (relaxedOptValWeighted p hp W ρ hρ hγρ) =
      relaxedOptValWeighted p hp W ρ hρ hγρ :=
    closedContractingFixedPoint_isFixedPt Set.univ_nonempty isClosed_univ
      (Set.mapsTo_univ _ _) (mul_nonneg hp.γ_pos.le (zero_lt_one.trans hρ).le) hγρ
      (dist_le_of_norm_sub_le fun V₁ _ V₂ _ ↦ norm_relaxedBellmanWeightedOp_sub_le hp W hρ V₁ V₂)
  have hcoe : relaxedOptVal p W = relaxedOptValWeighted p hp W ρ hρ hγρ := by
    ext x; simp only [relaxedOptVal, ρ]; split_ifs; rfl
  have hx := congrArg (fun f : WeightedSupFun ReachableState (aoiWeight ρ) ↦ f s) hfix
  rwa [relaxedBellmanWeightedOp_apply, ← hcoe] at hx

/-- Pointwise convergence of relaxed value iteration `(T_W^[n] 0)(s) → V(s, W)`. -/
theorem tendsto_relaxedBellmanIterate_zero {p : ISACParams} (hp : IsOrderedISAC p) (W : ℝ)
    (s : ReachableState) :
    Tendsto (fun n : ℕ ↦
      ((relaxedBellmanWeightedOp p hp W (canonicalRho p) (one_lt_canonicalRho hp))^[n] 0) s)
      atTop (𝓝 (relaxedOptVal p W s)) := by
  let ρ := canonicalRho p; have hρ := one_lt_canonicalRho hp
  have hγρ := γ_mul_canonicalRho_lt_one hp
  let _ : IsPosWeight (aoiWeight ρ) := isPosWeight_aoiWeight (zero_lt_one.trans hρ)
  rw [show relaxedOptVal p W s = relaxedOptValWeighted p hp W ρ hρ hγρ s by
    simp only [relaxedOptVal, ρ]; split_ifs; rfl]
  exact WeightedSupFun.tendsto_apply_of_tendsto
    (tendsto_iterate_closedContractingFixedPoint Set.univ_nonempty isClosed_univ
      (Set.mapsTo_univ _ _) (mul_nonneg hp.γ_pos.le (zero_lt_one.trans hρ).le) hγρ
      (dist_le_of_norm_sub_le fun V₁ _ V₂ _ ↦ norm_relaxedBellmanWeightedOp_sub_le hp W hρ V₁ V₂)
      (Set.mem_univ _)) s

/-- Antitonicity of `relaxedOptVal p W s` in the subsidy `W`: `W ≤ W' → V(s, W') ≤ V(s, W)`. -/
theorem relaxedOptVal_antitone_in_W {p : ISACParams} {W W' : ℝ} (hW : W ≤ W')
    (s : ReachableState) : relaxedOptVal p W' s ≤ relaxedOptVal p W s := by
  by_cases hp : IsOrderedISAC p
  · let op := fun w : ℝ ↦ relaxedBellmanWeightedOp p hp w (canonicalRho p) (one_lt_canonicalRho hp)
    have hiter : ∀ n : ℕ, ∀ x : ReachableState, ((op W')^[n] 0) x ≤ ((op W)^[n] 0) x := by
      intro n; induction n with
      | zero => intro x; simp
      | succ n ih =>
        intro x
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          relaxedBellmanWeightedOp_apply, relaxedBellmanWeightedOp_apply, le_relaxedBellmanFun_iff]
        intro u
        refine (relaxedBellmanFun_le p W' _ x u).trans ?_
        have hQ : relaxedBellmanQ p W' ((op W')^[n] 0) x u ≤
            relaxedBellmanQ p W ((op W')^[n] 0) x u := by
          cases u <;> simp [relaxedBellmanQ_def]; linarith
        refine hQ.trans ?_; simp only [relaxedBellmanQ_def]
        have h1 := mul_le_mul_of_nonneg_left (ih (relaxedStepState x u true))
          (hp.relaxedActionProb_nonneg u)
        have h2 := mul_le_mul_of_nonneg_left (ih (relaxedStepState x u false))
          (hp.one_sub_relaxedActionProb_nonneg u)
        linarith [mul_le_mul_of_nonneg_left (add_le_add h1 h2) hp.γ_pos.le]
    exact le_of_tendsto_of_tendsto (tendsto_relaxedBellmanIterate_zero hp W' s)
      (tendsto_relaxedBellmanIterate_zero hp W s) (Eventually.of_forall fun n ↦ hiter n s)
  · simp [relaxedOptVal, hp]

/-- Uniform Lipschitz sensitivity of `V(s, W)` in `W` (`\eqref{eq:V-difference-bound}`):
`|V(s, W) - V(s, W')| ≤ |W - W'| / (1 - γ)`. -/
theorem abs_relaxedOptVal_sub_le {p : ISACParams} (hp : IsOrderedISAC p) (W W' : ℝ)
    (s : ReachableState) :
    |relaxedOptVal p W s - relaxedOptVal p W' s| ≤ |W - W'| / (1 - p.γ) := by
  let op := fun w : ℝ ↦ relaxedBellmanWeightedOp p hp w (canonicalRho p) (one_lt_canonicalRho hp)
  have h1γ := hp.one_sub_γ_pos
  have hiter : ∀ n : ℕ, ∀ x : ReachableState,
      |((op W)^[n] 0) x - ((op W')^[n] 0) x| ≤ |W - W'| / (1 - p.γ) := by
    intro n; induction n with
    | zero => intro x; simp [div_nonneg (abs_nonneg (W - W')) h1γ.le]
    | succ n ih =>
      intro x
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        relaxedBellmanWeightedOp_apply, relaxedBellmanWeightedOp_apply,
        relaxedBellmanFun_def, relaxedBellmanFun_def]
      refine abs_inf'_sub_inf'_le' (Finset.univ_nonempty (α := RelaxedAction)) _ _ fun u ↦ ?_
      have hg : |relaxedStageCost p W x u - relaxedStageCost p W' x u| ≤ |W - W'| := by
        cases u with
        | idle =>
          simp only [relaxedStageCost_idle]
          rw [show ((x.αm : ℝ) - W) - ((x.αm : ℝ) - W') = -(W - W') by ring, abs_neg]
        | sense | comm | joint => simp [abs_nonneg]
      have hcomb := convex_comb_abs_le (hp.relaxedActionProb_nonneg u)
        (hp.one_sub_relaxedActionProb_nonneg u)
        (ih (relaxedStepState x u true)) (ih (relaxedStepState x u false))
      rw [show relaxedBellmanQ p W ((op W)^[n] 0) x u -
            relaxedBellmanQ p W' ((op W')^[n] 0) x u =
          (relaxedStageCost p W x u - relaxedStageCost p W' x u) +
            p.γ * (relaxedActionProb p u * (((op W)^[n] 0) (relaxedStepState x u true) -
                ((op W')^[n] 0) (relaxedStepState x u true)) +
              (1 - relaxedActionProb p u) * (((op W)^[n] 0) (relaxedStepState x u false) -
                ((op W')^[n] 0) (relaxedStepState x u false))) by
          simp only [relaxedBellmanQ_def]; ring,
        show |W - W'| / (1 - p.γ) = |W - W'| + p.γ * (|W - W'| / (1 - p.γ)) by
          field_simp [h1γ.ne']; ring]
      refine (abs_add_le _ _).trans (add_le_add hg ?_)
      rw [abs_mul, abs_of_pos hp.γ_pos]
      exact mul_le_mul_of_nonneg_left hcomb hp.γ_pos.le
  exact le_of_tendsto ((tendsto_relaxedBellmanIterate_zero hp W s).sub
    (tendsto_relaxedBellmanIterate_zero hp W' s)).abs (Eventually.of_forall fun n ↦ hiter n s)

/-- Uniform-in-`W` inter-state difference bound:
`V(x, W) - V(y, W) ≤ x.αm / (1 - γ) + γ / (1 - γ)^2`. -/
theorem relaxedOptVal_sub_le_linear {p : ISACParams} (hp : IsOrderedISAC p) (W : ℝ)
    (x y : ReachableState) :
    relaxedOptVal p W x - relaxedOptVal p W y ≤
      (x.αm : ℝ) / (1 - p.γ) + p.γ / (1 - p.γ) ^ 2 := by
  let op := relaxedBellmanWeightedOp p hp W (canonicalRho p) (one_lt_canonicalRho hp)
  have h1γ := hp.one_sub_γ_pos
  have hiter : ∀ n : ℕ, ∀ x y : ReachableState,
      (op^[n] 0) x - (op^[n] 0) y ≤ (x.αm : ℝ) / (1 - p.γ) + p.γ / (1 - p.γ) ^ 2 := by
    intro n; induction n with
    | zero =>
      intro x y
      simpa using add_nonneg (div_nonneg (Nat.cast_nonneg _) h1γ.le)
        (div_nonneg hp.γ_pos.le (sq_nonneg _))
    | succ n ih =>
      intro x y
      rw [Function.iterate_succ_apply', relaxedBellmanWeightedOp_apply,
        relaxedBellmanWeightedOp_apply, relaxedBellmanFun_def, relaxedBellmanFun_def]
      obtain ⟨u, _, hu⟩ := Finset.exists_mem_eq_inf'
        (Finset.univ_nonempty (α := RelaxedAction)) (relaxedBellmanQ p W (op^[n] 0) y)
      rw [hu]
      refine (sub_le_sub_right (Finset.inf'_le (relaxedBellmanQ p W (op^[n] 0) x)
        (Finset.mem_univ u)) _).trans ?_
      have hg : relaxedStageCost p W x u - relaxedStageCost p W y u ≤ (x.αm : ℝ) := by
        cases u <;> simp [relaxedStageCost]
      have hstep : ∀ b : Bool, (op^[n] 0) (relaxedStepState x u b) -
          (op^[n] 0) (relaxedStepState y u b) ≤
          ((x.αm : ℝ) + 1) / (1 - p.γ) + p.γ / (1 - p.γ) ^ 2 := fun b ↦
        (ih _ _).trans (add_le_add (div_le_div_of_nonneg_right
          (by exact_mod_cast relaxedStepState_αm_le x u b) h1γ.le) le_rfl)
      have hcomb := convex_comb_le (hp.relaxedActionProb_nonneg u)
        (hp.one_sub_relaxedActionProb_nonneg u) (hstep true) (hstep false)
      rw [show relaxedBellmanQ p W (op^[n] 0) x u - relaxedBellmanQ p W (op^[n] 0) y u =
          (relaxedStageCost p W x u - relaxedStageCost p W y u) +
            p.γ * (relaxedActionProb p u * ((op^[n] 0) (relaxedStepState x u true) -
                (op^[n] 0) (relaxedStepState y u true)) +
              (1 - relaxedActionProb p u) * ((op^[n] 0) (relaxedStepState x u false) -
                (op^[n] 0) (relaxedStepState y u false))) by
          simp only [relaxedBellmanQ_def]; ring]
      exact (add_le_add hg (mul_le_mul_of_nonneg_left hcomb hp.γ_pos.le)).trans_eq
        (by field_simp [h1γ.ne']; ring)
  exact le_of_tendsto ((tendsto_relaxedBellmanIterate_zero hp W x).sub
    (tendsto_relaxedBellmanIterate_zero hp W y)) (Eventually.of_forall fun n ↦ hiter n x y)

/-! ### Active-Idle Differences, Passive Set, and Indexability (Theorem 2) -/

/-- Active-idle difference `Δ_{u3}(s, W) = Q_u(s, W) - Q_3(s, W)` for `u ∈ {0, 1, 2}`. -/
noncomputable def activeIdleDiff (p : ISACParams) (s : ReachableState) (W : ℝ)
    (u : ISACAction) : ℝ :=
  relaxedBellmanQ p W (relaxedOptVal p W) s u.toRelaxed -
    relaxedBellmanQ p W (relaxedOptVal p W) s .idle

/-- Equational unfolding of `activeIdleDiff`. -/
theorem activeIdleDiff_def (p : ISACParams) (s : ReachableState) (W : ℝ) (u : ISACAction) :
    activeIdleDiff p s W u = relaxedBellmanQ p W (relaxedOptVal p W) s u.toRelaxed -
      relaxedBellmanQ p W (relaxedOptVal p W) s .idle := rfl

/-- Closed-form active-idle difference identity `\eqref{eq:deltas-relaxed}`:
`Δ_{u3}(s, W) = c_u + W - γ * lam_u * (V(s^{+1}, W) - V(s'_u, W))`. -/
theorem activeIdleDiff_eq {p : ISACParams} (_hp : IsOrderedISAC p) (s : ReachableState)
    (W : ℝ) (u : ISACAction) :
    activeIdleDiff p s W u = p.actionCost u + W -
      p.γ * p.actionProb u *
        (relaxedOptVal p W (failState s) - relaxedOptVal p W (succState s u)) := by
  simp only [activeIdleDiff, relaxedBellmanQ_toRelaxed, bellmanQ_apply, stageCost_apply,
    relaxedBellmanQ_idle]; ring

/-- Passive set `P(W) = {s ∈ 𝒮 | ∀ u ∈ {0, 1, 2}, Δ_{u3}(s, W) ≥ 0}` where staying idle is
optimal in the relaxed single-arm problem. -/
def passiveSet (p : ISACParams) (W : ℝ) : Set ReachableState :=
  {s | ∀ u : ISACAction, 0 ≤ activeIdleDiff p s W u}

@[simp, grind =]
theorem mem_passiveSet_iff (p : ISACParams) (W : ℝ) (s : ReachableState) :
    s ∈ passiveSet p W ↔ ∀ u : ISACAction, 0 ≤ activeIdleDiff p s W u := Iff.rfl

/-- Whittle indexability predicate: increasing the idle subsidy `W` enlarges `passiveSet p W`. -/
def IsWhittleIndexable (p : ISACParams) : Prop :=
  ∀ ⦃W W' : ℝ⦄, W ≤ W' → passiveSet p W ⊆ passiveSet p W'

/-- Equational unfolding of `IsWhittleIndexable`. -/
theorem isWhittleIndexable_def (p : ISACParams) :
    IsWhittleIndexable p ↔ ∀ ⦃W W' : ℝ⦄, W ≤ W' → passiveSet p W ⊆ passiveSet p W' := Iff.rfl

/-- Lower sensitivity bound on active-idle differences for `W ≤ W'`:
`Δ_{u3}(s, W') - Δ_{u3}(s, W) ≥ (W' - W) * (1 - γ * lam_u / (1 - γ))`. -/
theorem activeIdleDiff_sub_ge {p : ISACParams} (hp : IsOrderedISAC p) (s : ReachableState)
    {W W' : ℝ} (hW : W ≤ W') (u : ISACAction) :
    activeIdleDiff p s W' u - activeIdleDiff p s W u ≥
      (W' - W) * (1 - p.γ * p.actionProb u / (1 - p.γ)) := by
  have hfail : 0 ≤ relaxedOptVal p W (failState s) - relaxedOptVal p W' (failState s) :=
    sub_nonneg.mpr (relaxedOptVal_antitone_in_W hW (failState s))
  have hsucc : relaxedOptVal p W (succState s u) - relaxedOptVal p W' (succState s u) ≤
      (W' - W) / (1 - p.γ) := by
    have h := abs_relaxedOptVal_sub_le hp W W' (succState s u)
    rw [abs_sub_comm W W', abs_of_nonneg (sub_nonneg.mpr hW)] at h
    exact (le_abs_self _).trans h
  have hmul := mul_le_mul_of_nonneg_left (show -((W' - W) / (1 - p.γ)) ≤
      (relaxedOptVal p W (failState s) - relaxedOptVal p W' (failState s)) -
        (relaxedOptVal p W (succState s u) - relaxedOptVal p W' (succState s u)) by linarith)
    (mul_nonneg hp.γ_pos.le (hp.actionProb_nonneg u))
  have hdiff : activeIdleDiff p s W' u - activeIdleDiff p s W u = (W' - W) + p.γ * p.actionProb u *
      ((relaxedOptVal p W (failState s) - relaxedOptVal p W' (failState s)) -
        (relaxedOptVal p W (succState s u) - relaxedOptVal p W' (succState s u))) := by
    rw [activeIdleDiff_eq hp s W' u, activeIdleDiff_eq hp s W u]; ring
  rw [ge_iff_le, hdiff]
  linarith [show (W' - W) * (1 - p.γ * p.actionProb u / (1 - p.γ)) =
      (W' - W) + p.γ * p.actionProb u * (-((W' - W) / (1 - p.γ))) by ring]

/-- Theorem 2: If `γ ≤ 1 / (1 + lam₁)`, then the relaxed single-arm
ISAC problem is Whittle-indexable (`IsWhittleIndexable p`). -/
theorem whittleIndexable_of_gamma_le {p : ISACParams} (hp : IsOrderedISAC p)
    (hγ : p.γ ≤ 1 / (1 + p.lam₁)) : IsWhittleIndexable p := by
  intro W W' hW s hs u
  have h1lam : 0 < 1 + p.lam₁ := by linarith [hp.lam₁_pos]
  have hmul : p.γ * (1 + p.lam₁) ≤ 1 := (le_div_iff₀ h1lam).mp (by simpa [one_div] using hγ)
  have hprob : p.γ * p.actionProb u ≤ 1 - p.γ := by
    linarith [mul_le_mul_of_nonneg_left (hp.actionProb_le_lam₁ u) hp.γ_pos.le]
  have hcoeff : 0 ≤ 1 - p.γ * p.actionProb u / (1 - p.γ) :=
    sub_nonneg.mpr ((div_le_one hp.one_sub_γ_pos).mpr hprob)
  linarith [activeIdleDiff_sub_ge hp s hW u, hs u, mul_nonneg (sub_nonneg.mpr hW) hcoeff]

/-! ### Whittle Index, Whittle Bellman Equation, and Algorithms 1–2 -/

/-- Whittle index `\eqref{eq:whittle-index}`: `W(s) = inf {W : ℝ | s ∈ passiveSet p W}`. -/
noncomputable def whittleIndex (p : ISACParams) (s : ReachableState) : ℝ :=
  sInf {W : ℝ | s ∈ passiveSet p W}

/-- Equational unfolding of `whittleIndex`. -/
theorem whittleIndex_def (p : ISACParams) (s : ReachableState) :
    whittleIndex p s = sInf {W : ℝ | s ∈ passiveSet p W} := rfl

/-- Continuity of `W ↦ relaxedOptVal p W x` for every `x : ReachableState`. -/
theorem continuous_relaxedOptVal {p : ISACParams} (hp : IsOrderedISAC p) (x : ReachableState) :
    Continuous fun W : ℝ ↦ relaxedOptVal p W x := by
  refine Metric.continuous_iff.mpr fun W ε hε ↦
    ⟨ε * (1 - p.γ), mul_pos hε hp.one_sub_γ_pos, fun W' hW' ↦ ?_⟩
  rw [Real.dist_eq] at hW' ⊢
  exact (abs_relaxedOptVal_sub_le hp W' W x).trans_lt ((div_lt_iff₀ hp.one_sub_γ_pos).mpr hW')

/-- Continuity of `W ↦ activeIdleDiff p s W u`. -/
theorem continuous_activeIdleDiff {p : ISACParams} (hp : IsOrderedISAC p) (s : ReachableState)
    (u : ISACAction) : Continuous fun W : ℝ ↦ activeIdleDiff p s W u := by
  rw [show (fun W : ℝ ↦ activeIdleDiff p s W u) = fun W : ℝ ↦
      p.actionCost u + W - p.γ * p.actionProb u *
        (relaxedOptVal p W (failState s) - relaxedOptVal p W (succState s u)) by
    ext W; exact activeIdleDiff_eq hp s W u]
  exact (continuous_const.add continuous_id).sub
    (continuous_const.mul ((continuous_relaxedOptVal hp _).sub (continuous_relaxedOptVal hp _)))

/-- Nonemptiness of `{W : ℝ | s ∈ passiveSet p W}` for every `IsOrderedISAC p`. -/
theorem passiveSet_subsidies_nonempty {p : ISACParams} (hp : IsOrderedISAC p)
    (s : ReachableState) : {W : ℝ | s ∈ passiveSet p W}.Nonempty := by
  let B : ℝ := ((s.αm : ℝ) + 1) / (1 - p.γ) + p.γ / (1 - p.γ) ^ 2
  refine ⟨p.γ * p.lam₁ * B, fun u ↦ ?_⟩
  rw [activeIdleDiff_eq hp s (p.γ * p.lam₁ * B) u]
  have hdiff : relaxedOptVal p (p.γ * p.lam₁ * B) (failState s) -
      relaxedOptVal p (p.γ * p.lam₁ * B) (succState s u) ≤ B := by
    simpa [B, αm_failState, Nat.cast_add, Nat.cast_one] using
      relaxedOptVal_sub_le_linear hp (p.γ * p.lam₁ * B) (failState s) (succState s u)
  have hBnn : 0 ≤ B := add_nonneg (div_nonneg (by positivity) hp.one_sub_γ_pos.le)
    (div_nonneg hp.γ_pos.le (sq_nonneg _))
  have hmul : p.γ * p.actionProb u * (relaxedOptVal p (p.γ * p.lam₁ * B) (failState s) -
        relaxedOptVal p (p.γ * p.lam₁ * B) (succState s u)) ≤ p.γ * p.lam₁ * B :=
    (mul_le_mul_of_nonneg_left hdiff (mul_nonneg hp.γ_pos.le (hp.actionProb_nonneg u))).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hp.actionProb_le_lam₁ u) hp.γ_pos.le) hBnn)
  linarith [hp.actionCost_nonneg u]

/-- Boundedness below of `{W : ℝ | s ∈ passiveSet p W}` for every `IsOrderedISAC p`. -/
theorem passiveSet_subsidies_bddBelow {p : ISACParams} (hp : IsOrderedISAC p)
    (s : ReachableState) : BddBelow {W : ℝ | s ∈ passiveSet p W} := by
  let B : ℝ := ((s.αm : ℝ) + 1) / (1 - p.γ) + p.γ / (1 - p.γ) ^ 2
  refine ⟨-p.c₀ - p.γ * p.lam₀ * B, fun W hW ↦ ?_⟩
  have hs := hW .sense
  rw [activeIdleDiff_eq hp s W .sense] at hs
  have hdiff : relaxedOptVal p W (succState s .sense) - relaxedOptVal p W (failState s) ≤ B := by
    simpa [B, αm_succState_sense, Nat.cast_add, Nat.cast_one] using
      relaxedOptVal_sub_le_linear hp W (succState s .sense) (failState s)
  have hmul := mul_le_mul_of_nonneg_left (show -B ≤ relaxedOptVal p W (failState s) -
      relaxedOptVal p W (succState s .sense) by linarith) (mul_nonneg hp.γ_pos.le hp.lam₀_pos.le)
  simp only [ISACParams.actionCost_sense, ISACParams.actionProb_sense] at hs
  linarith

/-- Non-vacuity of the lower bracket for Algorithm 1: there always exists `W` with
`s ∉ passiveSet p W`. -/
theorem exists_not_mem_passiveSet {p : ISACParams} (hp : IsOrderedISAC p)
    (s : ReachableState) : ∃ W : ℝ, s ∉ passiveSet p W := by
  obtain ⟨W₀, hW₀⟩ := passiveSet_subsidies_bddBelow hp s
  exact ⟨W₀ - 1, fun hmem ↦ by linarith [hW₀ hmem]⟩

/-- Closedness of `{W : ℝ | s ∈ passiveSet p W}` for every `IsOrderedISAC p`. -/
theorem passiveSet_subsidies_isClosed {p : ISACParams} (hp : IsOrderedISAC p)
    (s : ReachableState) : IsClosed {W : ℝ | s ∈ passiveSet p W} := by
  rw [show {W : ℝ | s ∈ passiveSet p W} = ⋂ u : ISACAction, {W : ℝ | 0 ≤ activeIdleDiff p s W u}
    by ext W; simp [passiveSet]]
  exact isClosed_iInter fun u ↦ isClosed_Ici.preimage (continuous_activeIdleDiff hp s u)

/-- The Whittle index `whittleIndex p s` belongs to `{W | s ∈ passiveSet p W}`. -/
theorem whittleIndex_mem_passiveSet {p : ISACParams} (hp : IsOrderedISAC p)
    (s : ReachableState) : s ∈ passiveSet p (whittleIndex p s) :=
  (passiveSet_subsidies_isClosed hp s).csInf_mem (passiveSet_subsidies_nonempty hp s)
    (passiveSet_subsidies_bddBelow hp s)

/-- At `W = whittleIndex p s`, `min_{u ∈ {0, 1, 2}} Δ_{u3}(s, W(s)) = 0`. -/
theorem inf'_activeIdleDiff_whittleIndex_eq_zero {p : ISACParams} (hp : IsOrderedISAC p)
    (s : ReachableState) :
    Finset.univ.inf' Finset.univ_nonempty
      (fun u : ISACAction ↦ activeIdleDiff p s (whittleIndex p s) u) = 0 := by
  apply le_antisymm
  · by_contra hgt; push Not at hgt
    let w₀ := whittleIndex p s
    set m := Finset.univ.inf' Finset.univ_nonempty (fun u : ISACAction ↦ activeIdleDiff p s w₀ u)
    have hcont : Continuous fun W : ℝ ↦
        Finset.univ.inf' Finset.univ_nonempty (fun u : ISACAction ↦ activeIdleDiff p s W u) := by
      rw [show (fun W : ℝ ↦ Finset.univ.inf' Finset.univ_nonempty
          (fun u : ISACAction ↦ activeIdleDiff p s W u)) = fun W : ℝ ↦
          min (activeIdleDiff p s W .sense)
            (min (activeIdleDiff p s W .comm) (activeIdleDiff p s W .joint)) by
        ext W; refine le_antisymm (le_min (Finset.inf'_le _ (Finset.mem_univ _))
          (le_min (Finset.inf'_le _ (Finset.mem_univ _)) (Finset.inf'_le _ (Finset.mem_univ _))))
          ((Finset.le_inf'_iff _ _).mpr ?_)
        rintro (_ | _ | _) _ <;> simp]
      exact (continuous_activeIdleDiff hp s .sense).min
        ((continuous_activeIdleDiff hp s .comm).min (continuous_activeIdleDiff hp s .joint))
    obtain ⟨δ, hδpos, hδ⟩ := Metric.continuous_iff.mp hcont w₀ m hgt
    have hmem : w₀ - δ / 2 ∈ {W : ℝ | s ∈ passiveSet p W} := by
      have hdist : dist (w₀ - δ / 2) w₀ < δ := by
        rw [Real.dist_eq, show (w₀ - δ / 2) - w₀ = -(δ / 2) by ring, abs_neg,
          abs_of_pos (half_pos hδpos)]; linarith
      have hlt := hδ (w₀ - δ / 2) hdist; rw [Real.dist_eq, abs_lt] at hlt
      exact fun u ↦ (by linarith [hlt.1] : 0 ≤ Finset.univ.inf' Finset.univ_nonempty
        (fun u : ISACAction ↦ activeIdleDiff p s (w₀ - δ / 2) u)).trans
        (Finset.inf'_le _ (Finset.mem_univ u))
    have hle := csInf_le (passiveSet_subsidies_bddBelow hp s) hmem
    change w₀ ≤ w₀ - δ / 2 at hle; linarith
  · rw [Finset.le_inf'_iff]; exact fun u _ ↦ whittleIndex_mem_passiveSet hp s u

/-- Whittle Bellman characterization `\eqref{eq:whittle-bellman}`:
`W(s) = max_{u ∈ {0, 1, 2}} [γ * lam_u * V(s^{+1}, W(s)) - γ * lam_u * V(s'_u, W(s)) - c_u]`.
-/
theorem whittleIndex_eq_bellman {p : ISACParams} (hp : IsOrderedISAC p) (s : ReachableState) :
    whittleIndex p s = Finset.univ.sup' Finset.univ_nonempty (fun u : ISACAction ↦
      p.γ * p.actionProb u * relaxedOptVal p (whittleIndex p s) (failState s) -
        p.γ * p.actionProb u * relaxedOptVal p (whittleIndex p s) (succState s u) -
        p.actionCost u) := by
  let f : ISACAction → ℝ := fun u ↦
    p.γ * p.actionProb u * relaxedOptVal p (whittleIndex p s) (failState s) -
      p.γ * p.actionProb u * relaxedOptVal p (whittleIndex p s) (succState s u) - p.actionCost u
  have hdiff : ∀ u : ISACAction, activeIdleDiff p s (whittleIndex p s) u = whittleIndex p s - f u :=
    fun u ↦ by rw [activeIdleDiff_eq hp s (whittleIndex p s) u]; dsimp [f]; ring
  apply le_antisymm
  · obtain ⟨u₀, _, hu₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun u : ISACAction ↦ activeIdleDiff p s (whittleIndex p s) u)
    have hzero : activeIdleDiff p s (whittleIndex p s) u₀ = 0 := by
      rw [← hu₀, inf'_activeIdleDiff_whittleIndex_eq_zero hp s]
    rw [hdiff u₀] at hzero
    exact (sub_eq_zero.mp hzero).le.trans (Finset.le_sup' f (Finset.mem_univ u₀))
  · rw [Finset.sup'_le_iff]; intro u _
    have hge := whittleIndex_mem_passiveSet hp s u
    rw [hdiff u] at hge; linarith

/-- Algorithm 1 bisection brackets `(lo^(k), hi^(k))` starting from `[Wmin, Wmax]`. -/
noncomputable def whittleBisectionBounds (p : ISACParams) (s : ReachableState)
    (Wmin Wmax : ℝ) : ℕ → ℝ × ℝ
  | 0 => (Wmin, Wmax)
  | k + 1 => by
    classical
    let b := whittleBisectionBounds p s Wmin Wmax k
    exact if s ∈ passiveSet p ((b.1 + b.2) / 2) then (b.1, (b.1 + b.2) / 2)
      else ((b.1 + b.2) / 2, b.2)

/-- Algorithm 1 bisection estimate `(lo^(k) + hi^(k)) / 2`. -/
noncomputable def whittleBisectionEst (p : ISACParams) (s : ReachableState)
    (Wmin Wmax : ℝ) (k : ℕ) : ℝ :=
  let b := whittleBisectionBounds p s Wmin Wmax k; (b.1 + b.2) / 2

/-- Convergence bound for Algorithm 1: under indexability, starting from any valid bracket
`s ∉ P(Wmin)` and `s ∈ P(Wmax)`, the `k`-step bisection estimate satisfies
`|W^(k) - W(s)| ≤ (Wmax - Wmin) / 2 ^ (k + 1)`. -/
theorem whittleBisection_error_le {p : ISACParams} (hp : IsOrderedISAC p)
    (hidx : IsWhittleIndexable p) {s : ReachableState} {Wmin Wmax : ℝ}
    (hmin : s ∉ passiveSet p Wmin) (hmax : s ∈ passiveSet p Wmax) (k : ℕ) :
    |whittleBisectionEst p s Wmin Wmax k - whittleIndex p s| ≤ (Wmax - Wmin) / 2 ^ (k + 1) := by
  have hinv : ∀ k : ℕ, let b := whittleBisectionBounds p s Wmin Wmax k
      s ∉ passiveSet p b.1 ∧ s ∈ passiveSet p b.2 ∧ b.2 - b.1 = (Wmax - Wmin) / 2 ^ k := by
    intro k; induction k with
    | zero => simp [whittleBisectionBounds, hmin, hmax]
    | succ k ih =>
      rcases ih with ⟨hlo, hhi, hlen⟩; dsimp only [whittleBisectionBounds]
      split_ifs with hmid
      · exact ⟨hlo, hmid, by rw [pow_succ, ← div_div, ← hlen]; ring⟩
      · exact ⟨hmid, hhi, by rw [pow_succ, ← div_div, ← hlen]; ring⟩
  have hlt : ∀ W : ℝ, s ∉ passiveSet p W → W < whittleIndex p s := fun W hW ↦ by
    by_contra hle; push Not at hle; exact hW (hidx hle (whittleIndex_mem_passiveSet hp s))
  rcases hinv k with ⟨hlo, hhi, hlen⟩
  have h1 := hlt _ hlo
  have h2 : whittleIndex p s ≤ (whittleBisectionBounds p s Wmin Wmax k).2 :=
    csInf_le (passiveSet_subsidies_bddBelow hp s) hhi
  have hhalf : ((whittleBisectionBounds p s Wmin Wmax k).2 -
      (whittleBisectionBounds p s Wmin Wmax k).1) / 2 = (Wmax - Wmin) / 2 ^ (k + 1) := by
    rw [hlen, pow_succ]; ring
  rw [whittleBisectionEst, abs_sub_le_iff]; constructor <;> linarith

/-- Decreasing-priority rank of subsystem `i` among `scores : Fin N → ℝ` (ties broken by index). -/
noncomputable def priorityRank {N : ℕ} (scores : Fin N → ℝ) (i : Fin N) : ℕ :=
  (Finset.univ.filter fun j : Fin N ↦ scores i < scores j ∨ (scores i = scores j ∧ j < i)).card

private lemma priorityRank_lt_of_better {N : ℕ} (scores : Fin N → ℝ) {i j : Fin N}
    (h : scores i < scores j ∨ (scores i = scores j ∧ j < i)) :
    priorityRank scores j < priorityRank scores i := by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, fun hEq ↦ ?_⟩)
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    rcases h with h1 | ⟨heq, hj⟩ <;> rcases hk with h2 | ⟨heq2, hk⟩
    · exact Or.inl (h1.trans h2)
    · exact Or.inl (heq2 ▸ h1)
    · exact Or.inl (heq ▸ h2)
    · exact Or.inr ⟨heq.trans heq2, hk.trans hj⟩
  · have hj_mem : j ∈ Finset.univ.filter (fun k : Fin N ↦
        scores i < scores k ∨ (scores i = scores k ∧ k < i)) := by simp [h]
    rw [← hEq] at hj_mem; simp at hj_mem

theorem priorityRank_injective {N : ℕ} (scores : Fin N → ℝ) :
    Function.Injective (priorityRank scores) := by
  intro i j hij; by_contra hne
  rcases lt_trichotomy (scores i) (scores j) with hlt | heq | hgt
  · exact (priorityRank_lt_of_better scores (Or.inl hlt)).ne' hij
  · rcases lt_or_gt_of_ne hne with hilj | hjli
    · exact (priorityRank_lt_of_better scores (Or.inr ⟨heq.symm, hilj⟩)).ne hij
    · exact (priorityRank_lt_of_better scores (Or.inr ⟨heq, hjli⟩)).ne' hij
  · exact (priorityRank_lt_of_better scores (Or.inl hgt)).ne hij

/-- The set of up to `M` subsystems with the highest `scores`. -/
noncomputable def topKSet {N : ℕ} (scores : Fin N → ℝ) (M : ℕ) : Finset (Fin N) :=
  Finset.univ.filter fun i : Fin N ↦ priorityRank scores i < M

theorem card_topKSet_le {N : ℕ} (scores : Fin N → ℝ) (M : ℕ) : (topKSet scores M).card ≤ M := by
  rw [topKSet]
  exact (Finset.card_le_card_of_injOn (priorityRank scores)
    (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
    (fun i _ j _ h ↦ priorityRank_injective scores h)).trans_eq (Finset.card_range M)

theorem score_le_of_mem_topKSet {N : ℕ} (scores : Fin N → ℝ) (M : ℕ) {i j : Fin N}
    (hi : i ∈ topKSet scores M) (hj : j ∉ topKSet scores M) : scores j ≤ scores i := by
  simp only [topKSet, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi hj
  by_contra hlt; push Not at hlt
  have hrank := priorityRank_lt_of_better scores (Or.inl hlt); omega

/-- Local optimal active action `argmin_{u ∈ {0, 1, 2}} Q_u(s, W)` for an activated arm. -/
noncomputable def bestActiveAction (p : ISACParams) (s : ReachableState) (W : ℝ) : ISACAction :=
  let q0 := relaxedBellmanQ p W (relaxedOptVal p W) s .sense
  let q1 := relaxedBellmanQ p W (relaxedOptVal p W) s .comm
  let q2 := relaxedBellmanQ p W (relaxedOptVal p W) s .joint
  if q0 ≤ q1 ∧ q0 ≤ q2 then .sense else if q1 < q0 ∧ q1 ≤ q2 then .comm else .joint

theorem bestActiveAction_le (p : ISACParams) (s : ReachableState) (W : ℝ) (u : ISACAction) :
    relaxedBellmanQ p W (relaxedOptVal p W) s (bestActiveAction p s W).toRelaxed ≤
      relaxedBellmanQ p W (relaxedOptVal p W) s u.toRelaxed := by
  dsimp only [bestActiveAction]; split_ifs with h0 h1
  · cases u; exacts [le_rfl, h0.1, h0.2]
  · cases u; exacts [h1.1.le, le_rfl, h1.2]
  · have h20 : relaxedBellmanQ p W (relaxedOptVal p W) s .joint ≤
        relaxedBellmanQ p W (relaxedOptVal p W) s .sense := by
      by_contra hgt; push Not at hgt
      by_cases h01 : relaxedBellmanQ p W (relaxedOptVal p W) s .sense ≤
          relaxedBellmanQ p W (relaxedOptVal p W) s .comm
      · exact h0 ⟨h01, hgt.le⟩
      · exact h1 ⟨not_le.mp h01, (not_le.mp h01).le.trans hgt.le⟩
    have h21 : relaxedBellmanQ p W (relaxedOptVal p W) s .joint ≤
        relaxedBellmanQ p W (relaxedOptVal p W) s .comm := by
      by_contra hgt; push Not at hgt
      by_cases h10 : relaxedBellmanQ p W (relaxedOptVal p W) s .comm <
          relaxedBellmanQ p W (relaxedOptVal p W) s .sense
      · exact h1 ⟨h10, hgt.le⟩
      · exact h0 ⟨not_lt.mp h10, (not_lt.mp h10).trans hgt.le⟩
    cases u; exacts [h20, h21, le_rfl]

/-- General index-based online scheduling policy (Algorithm 2 template). -/
noncomputable def indexPolicy {N : ℕ} (sys : MultiSourceSystem N) (M : ℕ)
    (idx : Fin N → ReachableState → ℝ) : ℕ → (Fin N → ReachableState) → Fin N → RelaxedAction :=
  fun _ s i ↦ if i ∈ topKSet (fun j ↦ idx j (s j)) M then
    (bestActiveAction (sys i) (s i) (idx i (s i))).toRelaxed else .idle

/-- Algorithm 2: Online Whittle index policy selecting the top `M` subsystems by
`whittleIndex (sys i) (s i)` and applying the local optimal active action to each. -/
noncomputable def whittleOnlinePolicy {N : ℕ} (sys : MultiSourceSystem N) (M : ℕ) :
    ℕ → (Fin N → ReachableState) → Fin N → RelaxedAction :=
  indexPolicy sys M (fun i s ↦ whittleIndex (sys i) s)

theorem indexPolicy_satisfiesActivationConstraint {N : ℕ} (sys : MultiSourceSystem N)
    (M : ℕ) (idx : Fin N → ReachableState → ℝ) :
    SatisfiesActivationConstraint M (indexPolicy sys M idx) := by
  intro k s
  refine (Finset.card_le_card ?_).trans (card_topKSet_le (fun j ↦ idx j (s j)) M)
  intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  dsimp only [indexPolicy] at hi; by_contra hnot; simp [hnot] at hi

/-- Algorithm 2 (`whittleOnlinePolicy`) satisfies the per-slot activation constraint `≤ M`. -/
theorem whittleOnlinePolicy_satisfiesActivationConstraint {N : ℕ} (sys : MultiSourceSystem N)
    (M : ℕ) : SatisfiesActivationConstraint M (whittleOnlinePolicy sys M) :=
  indexPolicy_satisfiesActivationConstraint sys M _

/-! ### Algorithm 3, Theorem 3, Curvature Bound, and Section 5.2 Witnesses -/

/-- Linear interpolation estimate `\widehat{W}(a, b)` along row `b` between diagonal anchor
`(b, b)` and right boundary anchor `(A, b)` (Algorithm 3). -/
noncomputable def boundaryInterpEstimate (wDiag wBdry : ℝ) (a b A : ℕ) : ℝ :=
  wDiag + ((a : ℝ) - (b : ℝ)) / ((A : ℝ) - (b : ℝ)) * (wBdry - wDiag)

/-- Equational unfolding of `boundaryInterpEstimate`. -/
theorem boundaryInterpEstimate_def (wDiag wBdry : ℝ) (a b A : ℕ) :
    boundaryInterpEstimate wDiag wBdry a b A =
      wDiag + ((a : ℝ) - (b : ℝ)) / ((A : ℝ) - (b : ℝ)) * (wBdry - wDiag) := rfl

@[simp, grind =]
theorem boundaryInterpEstimate_left (wDiag wBdry : ℝ) (b A : ℕ) :
    boundaryInterpEstimate wDiag wBdry b b A = wDiag := by simp [boundaryInterpEstimate]

@[simp, grind =]
theorem boundaryInterpEstimate_right (wDiag wBdry : ℝ) {b A : ℕ} (hbA : b < A) :
    boundaryInterpEstimate wDiag wBdry A b A = wBdry := by
  have hne : (A : ℝ) - (b : ℝ) ≠ 0 := sub_ne_zero.mpr (Nat.cast_lt.mpr hbA).ne'
  rw [boundaryInterpEstimate, div_self hne]; ring

/-- Algorithm 3 one-step Whittle Bellman update `\widetilde{W}(s)` evaluated at interpolated
subsidy `wHat`. -/
noncomputable def approxWhittleIndex (p : ISACParams) (s : ReachableState) (wHat : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun u : ISACAction ↦
    p.γ * p.actionProb u * relaxedOptVal p wHat (failState s) -
      p.γ * p.actionProb u * relaxedOptVal p wHat (succState s u) - p.actionCost u)

/-- Equational unfolding of `approxWhittleIndex`. -/
theorem approxWhittleIndex_def (p : ISACParams) (s : ReachableState) (wHat : ℝ) :
    approxWhittleIndex p s wHat = Finset.univ.sup' Finset.univ_nonempty (fun u : ISACAction ↦
      p.γ * p.actionProb u * relaxedOptVal p wHat (failState s) -
        p.γ * p.actionProb u * relaxedOptVal p wHat (succState s u) - p.actionCost u) := rfl

/-- Theorem 3: Approximation error bound for Algorithm 3:
`|approxWhittleIndex p s wHat - whittleIndex p s| ≤
  (2 * γ * lam₁ / (1 - γ)) * |wHat - whittleIndex p s|`. -/
theorem approxWhittle_error_bound {p : ISACParams} (hp : IsOrderedISAC p) (s : ReachableState)
    (wHat : ℝ) :
    |approxWhittleIndex p s wHat - whittleIndex p s| ≤
      (2 * p.γ * p.lam₁ / (1 - p.γ)) * |wHat - whittleIndex p s| := by
  have hbell := whittleIndex_eq_bellman hp s
  conv_lhs => rw [approxWhittleIndex_def, hbell]
  refine abs_sup'_sub_sup'_le' Finset.univ_nonempty _ _ fun u ↦ ?_
  have hfail := abs_relaxedOptVal_sub_le hp wHat (whittleIndex p s) (failState s)
  have hsucc := abs_relaxedOptVal_sub_le hp (whittleIndex p s) wHat (succState s u)
  rw [abs_sub_comm (whittleIndex p s) wHat] at hsucc
  have h1γ := hp.one_sub_γ_pos
  have hsum : |(relaxedOptVal p wHat (failState s) -
        relaxedOptVal p (whittleIndex p s) (failState s)) +
      (relaxedOptVal p (whittleIndex p s) (succState s u) -
        relaxedOptVal p wHat (succState s u))| ≤ 2 * (|wHat - whittleIndex p s| / (1 - p.γ)) := by
    linarith [abs_add_le
      (relaxedOptVal p wHat (failState s) - relaxedOptVal p (whittleIndex p s) (failState s))
      (relaxedOptVal p (whittleIndex p s) (succState s u) - relaxedOptVal p wHat (succState s u))]
  rw [show (p.γ * p.actionProb u * relaxedOptVal p wHat (failState s) -
        p.γ * p.actionProb u * relaxedOptVal p wHat (succState s u) - p.actionCost u) -
      (p.γ * p.actionProb u * relaxedOptVal p (whittleIndex p s) (failState s) -
        p.γ * p.actionProb u * relaxedOptVal p (whittleIndex p s) (succState s u) -
        p.actionCost u) = p.γ * p.actionProb u *
      ((relaxedOptVal p wHat (failState s) - relaxedOptVal p (whittleIndex p s) (failState s)) +
        (relaxedOptVal p (whittleIndex p s) (succState s u) -
          relaxedOptVal p wHat (succState s u))) by ring,
    abs_mul, abs_of_nonneg (mul_nonneg hp.γ_pos.le (hp.actionProb_nonneg u))]
  calc p.γ * p.actionProb u * |_|
      ≤ p.γ * p.actionProb u * (2 * (|wHat - whittleIndex p s| / (1 - p.γ))) :=
        mul_le_mul_of_nonneg_left hsum (mul_nonneg hp.γ_pos.le (hp.actionProb_nonneg u))
    _ ≤ p.γ * p.lam₁ * (2 * (|wHat - whittleIndex p s| / (1 - p.γ))) := by
        gcongr
        · exact hp.γ_pos.le
        · exact hp.actionProb_le_lam₁ u
    _ = (2 * p.γ * p.lam₁ / (1 - p.γ)) * |wHat - whittleIndex p s| := by ring

private lemma discrete_concave_nonneg (φ : ℕ → ℝ) (n : ℕ) (h0 : 0 ≤ φ 0) (hn : 0 ≤ φ n)
    (hconc : ∀ k : ℕ, k + 2 ≤ n → φ (k + 2) - 2 * φ (k + 1) + φ k ≤ 0) :
    ∀ m : ℕ, m ≤ n → 0 ≤ φ m := by
  obtain ⟨m₀, hm₀_mem, hm₀_min⟩ :=
    (Finset.range (n + 1)).exists_min_image φ ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩
  have hrec : ∀ m ≤ n, (∀ j ≤ n, φ m ≤ φ j) → 0 ≤ φ m := fun m ↦ by
    induction m with
    | zero => intro _ _; exact h0
    | succ k ih =>
      intro hk1 hmin
      rcases eq_or_lt_of_le hk1 with hEq | hlt
      · rwa [hEq]
      · have hEqk : φ k = φ (k + 1) := by
          linarith [hmin k (by omega), hmin (k + 2) hlt, hconc k hlt]
        rw [← hEqk]
        exact ih (by omega) fun j hj ↦ hEqk.symm ▸ hmin j hj
  have hmin₀ : ∀ j ≤ n, φ m₀ ≤ φ j := fun j hj ↦
    hm₀_min j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  exact fun m hm ↦ (hrec m₀ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm₀_mem)) hmin₀).trans
    (hmin₀ m hm)

/-- Discrete second-difference error bound for linear interpolation on `[b, A]`:
if `|f (k + 2) - 2 * f (k + 1) + f k| ≤ H` for all `b ≤ k`, `k + 2 ≤ A`, then
`|f b + ((a - b) / (A - b)) * (f A - f b) - f a| ≤ (H / 2) * ((a - b) * (A - a))`. -/
theorem discrete_linear_interp_error_le (f : ℕ → ℝ) {a b A : ℕ}
    (hba : b ≤ a) (haA : a ≤ A) (hbA : b < A) {H : ℝ}
    (hH : ∀ k : ℕ, b ≤ k → k + 2 ≤ A → |f (k + 2) - 2 * f (k + 1) + f k| ≤ H) :
    |f b + ((a - b : ℝ) / (A - b : ℝ)) * (f A - f b) - f a| ≤
      (H / 2) * ((a - b : ℝ) * (A - a : ℝ)) := by
  let g : ℕ → ℝ := fun i ↦ f (b + i); let n := A - b; let m := a - b
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hbA)
  have hg0 : g 0 = f b := by simp [g]
  have hgn : g n = f A := by simp [g, n, Nat.add_sub_of_le hbA.le]
  have hgm : g m = f a := by simp [g, m, Nat.add_sub_of_le hba]
  let E : ℕ → ℝ := fun k ↦ (n : ℝ) * (g 0 - g k) + (k : ℝ) * (g n - g 0)
  let Q : ℕ → ℝ := fun k ↦ (H / 2) * (n : ℝ) * (k : ℝ) * ((n : ℝ) - (k : ℝ))
  have hconc_E : ∀ k, E (k + 2) - 2 * E (k + 1) + E k =
      -(n : ℝ) * (g (k + 2) - 2 * g (k + 1) + g k) := fun k ↦ by dsimp [E]; push_cast; ring
  have hconc_Q : ∀ k, Q (k + 2) - 2 * Q (k + 1) + Q k = -(n : ℝ) * H := fun k ↦ by
    dsimp [Q]; push_cast; ring
  have hgH : ∀ k, k + 2 ≤ n → |g (k + 2) - 2 * g (k + 1) + g k| ≤ H := fun k hk ↦ by
    simpa [g, Nat.add_assoc] using hH (b + k) (Nat.le_add_right b k) (by omega)
  have hplus := discrete_concave_nonneg (fun k ↦ Q k + E k) n (by simp [Q, E])
    (by dsimp [Q, E]; ring_nf; exact le_rfl) (fun k hk ↦ by
      have hbd := (abs_le.mp (hgH k hk)).1
      have hstep : (Q (k + 2) + E (k + 2)) - 2 * (Q (k + 1) + E (k + 1)) + (Q k + E k) =
          -(n : ℝ) * (H + (g (k + 2) - 2 * g (k + 1) + g k)) := by
        linarith [hconc_Q k, hconc_E k]
      rw [hstep]; exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)) m
    (Nat.sub_le_sub_right haA b)
  have hminus := discrete_concave_nonneg (fun k ↦ Q k - E k) n (by simp [Q, E])
    (by dsimp [Q, E]; ring_nf; exact le_rfl) (fun k hk ↦ by
      have hbd := (abs_le.mp (hgH k hk)).2
      have hstep : (Q (k + 2) - E (k + 2)) - 2 * (Q (k + 1) - E (k + 1)) + (Q k - E k) =
          -(n : ℝ) * (H - (g (k + 2) - 2 * g (k + 1) + g k)) := by
        linarith [hconc_Q k, hconc_E k]
      rw [hstep]; exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)) m
    (Nat.sub_le_sub_right haA b)
  have hEm : |E m| ≤ Q m := abs_le.mpr ⟨by linarith, by linarith⟩
  have hm_cast : (m : ℝ) = (a : ℝ) - (b : ℝ) := by simp [m, Nat.cast_sub hba]
  have hn_cast : (n : ℝ) = (A : ℝ) - (b : ℝ) := by simp [n, Nat.cast_sub hbA.le]
  rw [show f b + ((a : ℝ) - (b : ℝ)) / ((A : ℝ) - (b : ℝ)) * (f A - f b) - f a = E m / (n : ℝ) by
      rw [← hg0, ← hgn, ← hgm, ← hm_cast, ← hn_cast]; dsimp [E]; field_simp [hn_pos.ne']; ring,
    show (H / 2) * (((a : ℝ) - (b : ℝ)) * ((A : ℝ) - (a : ℝ))) = Q m / (n : ℝ) by
      have hAa : (n : ℝ) - (m : ℝ) = (A : ℝ) - (a : ℝ) := by linarith [hm_cast, hn_cast]
      rw [← hm_cast, ← hAa]; dsimp [Q]; field_simp [hn_pos.ne'],
    abs_div, abs_of_pos hn_pos]
  exact div_le_div_of_nonneg_right hEm hn_pos.le

/-- Maximum second difference `H^{i,b}` of `whittleIndex p` along row `b` up to `A`. -/
noncomputable def rowCurvatureBound (p : ISACParams) (b A : ℕ) (hb1 : 1 ≤ b) : ℝ :=
  if _ : b + 2 ≤ A then
    (Finset.Icc b (A - 2)).sup' ⟨b, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩ fun k ↦
      |whittleIndex p (ReachableState.mkState (max (k + 2) b) b hb1 (le_max_right _ _)) -
        2 * whittleIndex p (ReachableState.mkState (max (k + 1) b) b hb1 (le_max_right _ _)) +
        whittleIndex p (ReachableState.mkState (max k b) b hb1 (le_max_right _ _))|
  else 0

/-- Remark (`\eqref{eq:H-bound}`): Curvature-based error bound combining linear row interpolation
(`boundaryInterpEstimate`) and one-step Bellman update (`approxWhittleIndex`):
`|approxWhittleIndex p (a, b) wHat - whittleIndex p (a, b)| ≤
  (γ * lam₁ / (1 - γ)) * H^{i,b} * (a - b) * (A - a)`. -/
theorem approxWhittle_curvature_bound {p : ISACParams} (hp : IsOrderedISAC p)
    {a b A : ℕ} (hb1 : 1 ≤ b) (hba : b ≤ a) (haA : a ≤ A) (hbA : b < A) :
    let s := ReachableState.mkState a b hb1 hba
    let wHat := boundaryInterpEstimate
      (whittleIndex p (ReachableState.mkState b b hb1 le_rfl))
      (whittleIndex p (ReachableState.mkState A b hb1 (hba.trans haA))) a b A
    |approxWhittleIndex p s wHat - whittleIndex p s| ≤
      (p.γ * p.lam₁ / (1 - p.γ)) * rowCurvatureBound p b A hb1 *
        ((a - b : ℝ) * (A - a : ℝ)) := by
  dsimp only
  let f : ℕ → ℝ := fun k ↦
    whittleIndex p (ReachableState.mkState (max k b) b hb1 (le_max_right _ _))
  have hst : ∀ (k : ℕ) (hk : b ≤ k),
      ReachableState.mkState (max k b) b hb1 (le_max_right _ _) =
        ReachableState.mkState k b hb1 hk := fun k hk ↦
    ReachableState.ext (Nat.max_eq_left hk) rfl
  have hH : ∀ k : ℕ, b ≤ k → k + 2 ≤ A →
      |f (k + 2) - 2 * f (k + 1) + f k| ≤ rowCurvatureBound p b A hb1 := fun k hk hk2 ↦ by
    dsimp only [rowCurvatureBound]
    split_ifs with h2A
    · have hmem : k ∈ Finset.Icc b (A - 2) := Finset.mem_Icc.mpr ⟨hk, by omega⟩
      exact Finset.le_sup' (fun k ↦ |f (k + 2) - 2 * f (k + 1) + f k|) hmem
    · omega
  have hinterp := discrete_linear_interp_error_le f hba haA hbA hH
  simp only [f, hst b le_rfl, hst a hba, hst A (hba.trans haA)] at hinterp
  have herr := approxWhittle_error_bound hp (ReachableState.mkState a b hb1 hba)
    (boundaryInterpEstimate (whittleIndex p (ReachableState.mkState b b hb1 le_rfl))
      (whittleIndex p (ReachableState.mkState A b hb1 (hba.trans haA))) a b A)
  have hcoeff : 0 ≤ 2 * p.γ * p.lam₁ / (1 - p.γ) :=
    div_nonneg (mul_nonneg (mul_nonneg two_pos.le hp.γ_pos.le) hp.lam₁_pos.le) hp.one_sub_γ_pos.le
  calc |approxWhittleIndex p _ _ - whittleIndex p _|
      ≤ (2 * p.γ * p.lam₁ / (1 - p.γ)) *
          ((rowCurvatureBound p b A hb1 / 2) * ((a - b : ℝ) * (A - a : ℝ))) :=
        herr.trans (mul_le_mul_of_nonneg_left (by simpa only [boundaryInterpEstimate] using hinterp)
          hcoeff)
    _ = (p.γ * p.lam₁ / (1 - p.γ)) * rowCurvatureBound p b A hb1 *
          ((a - b : ℝ) * (A - a : ℝ)) := by ring

/-! ### Section 5.2 Multi-Source Intended-Domain Witnesses -/

/-- Section 5.2 Class 1 (`γ = 1/2`, `lam₁ = 49/50`) satisfies `γ ≤ 1 / (1 + lam₁)` and hence is
Whittle-indexable. -/
theorem whittleIndexable_sec52Class1Params : IsWhittleIndexable sec52Class1Params :=
  whittleIndexable_of_gamma_le isOrderedISAC_sec52Classes.1
    (show (1 / 2 : ℝ) ≤ 1 / (1 + 49 / 50) by norm_num)

/-- Section 5.2 Class 2 (`γ = 1/2`, `lam₁ = 4/5`) satisfies `γ ≤ 1 / (1 + lam₁)` and hence is
Whittle-indexable. -/
theorem whittleIndexable_sec52Class2Params : IsWhittleIndexable sec52Class2Params :=
  whittleIndexable_of_gamma_le isOrderedISAC_sec52Classes.2
    (show (1 / 2 : ℝ) ≤ 1 / (1 + 4 / 5) by norm_num)

/-- Heterogeneous 2-arm multi-source system combining Section 5.2 Class 1 and Class 2. -/
noncomputable def sec52TwoArmSystem : MultiSourceSystem 2
  | ⟨0, _⟩ => sec52Class1Params
  | ⟨1, _⟩ => sec52Class2Params

/-- Both arms of `sec52TwoArmSystem` are ordered and Whittle-indexable, and `whittleOnlinePolicy`
with budget `M = 1` satisfies the per-slot activation constraint. -/
theorem sec52TwoArmSystem_indexable_and_feasible :
    (∀ i, IsOrderedISAC (sec52TwoArmSystem i)) ∧
      (∀ i, IsWhittleIndexable (sec52TwoArmSystem i)) ∧
      SatisfiesActivationConstraint 1 (whittleOnlinePolicy sec52TwoArmSystem 1) := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, whittleOnlinePolicy_satisfiesActivationConstraint _ 1⟩
  · fin_cases i
    · exact isOrderedISAC_sec52Classes.1
    · exact isOrderedISAC_sec52Classes.2
  · fin_cases i
    · exact whittleIndexable_sec52Class1Params
    · exact whittleIndexable_sec52Class2Params

end Papers.arxiv_2605_24714
