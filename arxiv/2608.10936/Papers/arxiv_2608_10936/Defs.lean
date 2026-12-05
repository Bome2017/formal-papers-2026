module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Avrachenkov, Alexey Piunovskiy,
   Yi Zhang, "Threshold Structure of Optimal Policies in Restart POMDPs", arXiv:2608.10936 (v1),
   https://arxiv.org/abs/2608.10936. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ENat.Basic
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import TauCeti.MeasureTheory.MeasurableSpace.Option

import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Probability.Kernel.Deterministic

/-!
# Restart POMDP and Belief MDP Core Definitions

This module defines the Restart POMDP model, its reduction to the completely observable Belief MDP
on state space $\mathbf{X} \times \mathbb{N}_0$, randomized and deterministic stationary policies,
strategic trajectory measures via the Ionescu–Tulcea theorem, $\gamma$-discounted and long-run
average cost criteria, threshold-structured policies, and the standing model assumptions.

## Main declarations

* `Papers.arxiv_2608_10936.RestartAction`: binary action space $\{n, r\}$ (`noIntervention` and
  `restart`).
* `Papers.arxiv_2608_10936.RestartObs`: observation space $\mathbf{X} \cup \{*\}$ represented as
  `Option X`.
* `Papers.arxiv_2608_10936.pomdpTransitionKernel`,
  `Papers.arxiv_2608_10936.pomdpObsKernel`, `Papers.arxiv_2608_10936.pomdpInitObsKernel`,
  `Papers.arxiv_2608_10936.pomdpStepCost`: Restart POMDP kernels and separable one-step cost.
* `Papers.arxiv_2608_10936.BeliefState`, `Papers.arxiv_2608_10936.iterKernelCost`,
  `Papers.arxiv_2608_10936.beliefKernel`, `Papers.arxiv_2608_10936.beliefStepCost`: Belief MDP
  state space $\mathbf{X} \times \mathbb{N}_0$, iterated kernel cost $(P^k F)(x)$, transition
  kernel $Q$, and stage cost $c((x, k), a) = (P^k F)(x) + G(a)$.
* `Papers.arxiv_2608_10936.Policy`, `Papers.arxiv_2608_10936.DetStationaryPolicy`,
  `Papers.arxiv_2608_10936.strategicMeasure`, `Papers.arxiv_2608_10936.discountedPolicyCost`,
  `Papers.arxiv_2608_10936.optimalDiscountedValue`,
  `Papers.arxiv_2608_10936.averagePolicyCost`,
  `Papers.arxiv_2608_10936.optimalAverageCost`: policies, strategic trajectory measure, and
  discounted and average optimization objectives.
* `Papers.arxiv_2608_10936.thresholdPolicy`,
  `Papers.arxiv_2608_10936.HasThresholdStructure`: threshold policy representation in elapsed
  time $k \in \mathbb{N}_0$.
* `Papers.arxiv_2608_10936.OneStepCostDeterioration`,
  `Papers.arxiv_2608_10936.IsStochasticallyMonotone`,
  `Papers.arxiv_2608_10936.HasNoDownwardMove`,
  `Papers.arxiv_2608_10936.HasGeometricErgodicCost`,
  `Papers.arxiv_2608_10936.TransientGainDominates`: structural assumptions on $(P, \nu, F, G)$.

## Source correspondence

* `main.tex` (Section 2, Section 3, Definitions 1–2,
  Assumptions 1–3):
  * Section 2 (lines 124–162): `RestartAction`, `RestartObs`, `pomdpTransitionKernel`,
    `pomdpObsKernel`, `pomdpInitObsKernel`, `pomdpStepCost`.
  * Section 3 (lines 173–225) & : `BeliefState`, `iterKernelCost`,
    `beliefMeasure`, `beliefUpdate`, `beliefKernel`, `beliefStepCost`, `Policy`,
    `DetStationaryPolicy`, `strategicMeasure`, `discountedPolicyCost`, `optimalDiscountedValue`,
    `averagePolicyCost`, `optimalAverageCost`.
  * , : `thresholdPolicy`,
    `HasThresholdStructure`.
  * , : `OneStepCostDeterioration`.
  * Subsection 4.2 (lines 423–425) & : `IsStochasticallyMonotone`,
    `HasNoDownwardMove`.
  * , : `HasGeometricErgodicCost`.
  * , : `TransientGainDominates`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2608_10936

/-- Binary action space $\{n, r\}$ of the Restart POMDP and Belief MDP. -/
inductive RestartAction : Type
  | noIntervention
  | restart
  deriving DecidableEq, Repr

/-- Reduced Belief MDP state space $\mathbf{S} := \mathbf{X} \times \mathbb{N}_0$. -/
abbrev BeliefState (X : Type*) := X × ℕ

/-- Observation space $\mathbf{O} := \mathbf{X} \cup \{*\}$ with `none` representing $*$. -/
abbrev RestartObs (X : Type*) := Option X

instance : Fintype RestartAction where
  elems := {.noIntervention, .restart}
  complete a := by cases a <;> simp

instance : Inhabited RestartAction := ⟨.noIntervention⟩

instance : MeasurableSpace RestartAction := ⊤

instance : MeasurableSingletonClass RestartAction := ⟨fun _ ↦ trivial⟩

@[simp]
lemma fintype_card_restartAction : Fintype.card RestartAction = 2 := rfl

section RestartPOMDP

variable {X : Type*} [MeasurableSpace X]

/-- POMDP state transition kernel $\hat{P}(dx' \mid x, a)$ equal to $P(dx' \mid x)$ for $a = n$
and $\nu(dx')$ for $a = r$. -/
noncomputable def pomdpTransitionKernel (P : Kernel X X) (ν : Measure X) :
    Kernel (X × RestartAction) X where
  toFun xa := if xa.2 = .noIntervention then P xa.1 else ν
  measurable' := by
    have h₁ : Measurable (fun xa : X × RestartAction ↦ P xa.1) := P.measurable.comp measurable_fst
    have h₂ : Measurable (fun _ : X × RestartAction ↦ ν) := measurable_const
    have hs : MeasurableSet {xa : X × RestartAction | xa.2 = .noIntervention} :=
      (measurableSet_singleton _).preimage measurable_snd
    exact Measurable.ite hs h₁ h₂

/-- Definitional formula for `pomdpTransitionKernel`. -/
lemma pomdpTransitionKernel_def (P : Kernel X X) (ν : Measure X) :
    pomdpTransitionKernel P ν =
      { toFun := fun xa ↦ if xa.2 = .noIntervention then P xa.1 else ν
        measurable' := (pomdpTransitionKernel P ν).measurable } := rfl

@[simp]
lemma pomdpTransitionKernel_noIntervention (P : Kernel X X) (ν : Measure X) (x : X) :
    pomdpTransitionKernel P ν (x, .noIntervention) = P x := rfl

@[simp]
lemma pomdpTransitionKernel_restart (P : Kernel X X) (ν : Measure X) (x : X) :
    pomdpTransitionKernel P ν (x, .restart) = ν := rfl

instance isMarkovKernel_pomdpTransitionKernel (P : Kernel X X) [IsMarkovKernel P]
    (ν : Measure X) [IsProbabilityMeasure ν] :
    IsMarkovKernel (pomdpTransitionKernel P ν) where
  isProbabilityMeasure := fun ⟨x, a⟩ ↦ by
    cases a
    · rw [pomdpTransitionKernel_noIntervention]
      infer_instance
    · rw [pomdpTransitionKernel_restart]
      infer_instance

/-- POMDP observation kernel $\hat{O}(do \mid a, x)$ equal to $\delta_*$ for $a = n$ and $\delta_x$
for $a = r$. -/
noncomputable def pomdpObsKernel :
    Kernel (RestartAction × X) (RestartObs X) where
  toFun ax := if ax.1 = .noIntervention then Measure.dirac none else Measure.dirac (some ax.2)
  measurable' := by
    have h₁ : Measurable (fun _ : RestartAction × X ↦
        (Measure.dirac none : Measure (RestartObs X))) :=
      measurable_const
    have h₂ : Measurable (fun ax : RestartAction × X ↦ Measure.dirac (some ax.2)) :=
      Measure.measurable_dirac.comp (Option.measurable_some.comp measurable_snd)
    have hs : MeasurableSet {ax : RestartAction × X | ax.1 = .noIntervention} :=
      (measurableSet_singleton _).preimage measurable_fst
    exact Measurable.ite hs h₁ h₂

@[simp]
lemma pomdpObsKernel_noIntervention (x : X) :
    pomdpObsKernel (.noIntervention, x) = Measure.dirac (none : RestartObs X) := rfl

@[simp]
lemma pomdpObsKernel_restart (x : X) :
    pomdpObsKernel (.restart, x) = Measure.dirac (some x) := rfl

instance isMarkovKernel_pomdpObsKernel : IsMarkovKernel (pomdpObsKernel (X := X)) where
  isProbabilityMeasure := fun ⟨a, x⟩ ↦ by
    cases a
    · rw [pomdpObsKernel_noIntervention]
      infer_instance
    · rw [pomdpObsKernel_restart]
      infer_instance

/-- Initial observation kernel $\hat{O}_0(do \mid x) = \delta_x(do)$ at $t = 0$. -/
noncomputable def pomdpInitObsKernel :
    Kernel X (RestartObs X) :=
  Kernel.deterministic some Option.measurable_some

@[simp]
lemma pomdpInitObsKernel_apply (x : X) :
    pomdpInitObsKernel x = Measure.dirac (some x) :=
  Kernel.deterministic_apply Option.measurable_some x

/-- Separable one-step POMDP cost $l(x, a) = F(x) + G(a)$. -/
def pomdpStepCost (F : X → ℝ≥0∞) (G : RestartAction → ℝ≥0) (xa : X × RestartAction) : ℝ≥0∞ :=
  F xa.1 + G xa.2

omit [MeasurableSpace X] in
lemma pomdpStepCost_def (F : X → ℝ≥0∞) (G : RestartAction → ℝ≥0) :
    pomdpStepCost F G = fun xa ↦ F xa.1 + G xa.2 := rfl

omit [MeasurableSpace X] in
@[simp]
lemma pomdpStepCost_apply (F : X → ℝ≥0∞) (G : RestartAction → ℝ≥0) (x : X) (a : RestartAction) :
    pomdpStepCost F G (x, a) = F x + G a := rfl

end RestartPOMDP

section BeliefMDP

variable {X : Type*} [MeasurableSpace X]

/-- Expected $k$-step state cost $(P^k F)(x) := \int_{\mathbf{X}} F(y)\,P^k(dy \mid x)$. -/
noncomputable def iterKernelCost (P : Kernel X X) (k : ℕ) (F : X → ℝ≥0∞) (x : X) : ℝ≥0∞ :=
  ∫⁻ y, F y ∂((P ^ k) x)

/-- Definitional formula for `iterKernelCost`. -/
lemma iterKernelCost_def (P : Kernel X X) (k : ℕ) (F : X → ℝ≥0∞) :
    iterKernelCost P k F = fun x ↦ ∫⁻ y, F y ∂((P ^ k) x) := rfl

@[simp]
lemma iterKernelCost_zero (P : Kernel X X) {F : X → ℝ≥0∞} (hF : Measurable F) (x : X) :
    iterKernelCost P 0 F x = F x := by
  rw [iterKernelCost, pow_zero]
  exact lintegral_dirac' x hF

lemma measurable_iterKernelCost (P : Kernel X X) (k : ℕ) {F : X → ℝ≥0∞} (hF : Measurable F) :
    Measurable (iterKernelCost P k F) :=
  hF.lintegral_kernel

lemma iterKernelCost_succ_left (P : Kernel X X) (k : ℕ) {F : X → ℝ≥0∞} (hF : Measurable F)
    (x : X) :
    iterKernelCost P (k + 1) F x = ∫⁻ z, iterKernelCost P k F z ∂(P x) := by
  rw [iterKernelCost, pow_succ]
  exact Kernel.lintegral_comp (P ^ k) P x hF

lemma iterKernelCost_succ_right (P : Kernel X X) (k : ℕ) {F : X → ℝ≥0∞} (hF : Measurable F)
    (x : X) :
    iterKernelCost P (k + 1) F x = ∫⁻ z, iterKernelCost P 1 F z ∂((P ^ k) x) := by
  have h1 : ∀ z, iterKernelCost P 1 F z = ∫⁻ y, F y ∂(P z) := fun z ↦ by
    rw [iterKernelCost, pow_one]
  simp_rw [h1]
  rw [iterKernelCost, pow_succ']
  exact Kernel.lintegral_comp P (P ^ k) x hF

/-- Posterior belief distribution $\delta_x P^k = P^k(\cdot \mid x)$ corresponding to sufficient
statistic $(x, k) \in \mathbf{X} \times \mathbb{N}_0$. -/
noncomputable def beliefMeasure (P : Kernel X X) (s : BeliefState X) : Measure X :=
  (P ^ s.2) s.1

/-- One-step Bayesian belief update given action $a \in \{n, r\}$. -/
noncomputable def beliefUpdate (P : Kernel X X) (ν : Measure X) (μ : Measure X)
    (a : RestartAction) : Measure X :=
  match a with
  | .noIntervention => μ.bind P
  | .restart => ν

lemma beliefUpdate_beliefMeasure_noIntervention (P : Kernel X X) (ν : Measure X) (x : X) (k : ℕ) :
    beliefUpdate P ν (beliefMeasure P (x, k)) .noIntervention = beliefMeasure P (x, k + 1) := by
  simp only [beliefUpdate, beliefMeasure, pow_succ']
  rfl

lemma beliefUpdate_beliefMeasure_restart (P : Kernel X X) (ν : Measure X) (x : X) (k : ℕ) :
    beliefUpdate P ν (beliefMeasure P (x, k)) .restart = ν := rfl

lemma lintegral_beliefMeasure_eq_iterKernelCost (P : Kernel X X) (F : X → ℝ≥0∞) (x : X) (k : ℕ) :
    ∫⁻ y, F y ∂(beliefMeasure P (x, k)) = iterKernelCost P k F x := rfl

/-- Transition kernel $Q(dx' \times dk' \mid (x, k), a)$ of the reduced Belief MDP. -/
noncomputable def beliefKernel (ν : Measure X) :
    Kernel (BeliefState X × RestartAction) (BeliefState X) where
  toFun sa := if sa.2 = .noIntervention
    then Measure.dirac (sa.1.1, sa.1.2 + 1)
    else ν.prod (Measure.dirac 0)
  measurable' := by
    have h₁ : Measurable (fun sa : BeliefState X × RestartAction ↦
        Measure.dirac (sa.1.1, sa.1.2 + 1)) :=
      Measure.measurable_dirac.comp
        ((measurable_fst.comp measurable_fst).prodMk
          ((measurable_snd.comp measurable_fst).add_const 1))
    have h₂ : Measurable (fun _ : BeliefState X × RestartAction ↦ ν.prod (Measure.dirac 0)) :=
      measurable_const
    have hs : MeasurableSet {sa : BeliefState X × RestartAction | sa.2 = .noIntervention} :=
      (measurableSet_singleton _).preimage measurable_snd
    exact Measurable.ite hs h₁ h₂

/-- Definitional formula for `beliefKernel`. -/
lemma beliefKernel_def (ν : Measure X) :
    beliefKernel ν =
      { toFun := fun sa ↦ if sa.2 = .noIntervention
          then Measure.dirac (sa.1.1, sa.1.2 + 1)
          else ν.prod (Measure.dirac 0)
        measurable' := (beliefKernel ν).measurable } := rfl

@[simp]
lemma beliefKernel_noIntervention (ν : Measure X) (x : X) (k : ℕ) :
    beliefKernel ν ((x, k), .noIntervention) = Measure.dirac (x, k + 1) := rfl

@[simp]
lemma beliefKernel_restart (ν : Measure X) (x : X) (k : ℕ) :
    beliefKernel ν ((x, k), .restart) = ν.prod (Measure.dirac 0) := rfl

instance isMarkovKernel_beliefKernel (ν : Measure X) [IsProbabilityMeasure ν] :
    IsMarkovKernel (beliefKernel ν) where
  isProbabilityMeasure := fun ⟨⟨x, k⟩, a⟩ ↦ by
    cases a
    · rw [beliefKernel_noIntervention]
      infer_instance
    · rw [beliefKernel_restart]
      infer_instance

lemma lintegral_beliefKernel_noIntervention (ν : Measure X) {v : BeliefState X → ℝ≥0∞}
    (hv : Measurable v) (x : X) (k : ℕ) :
    ∫⁻ s', v s' ∂(beliefKernel ν ((x, k), .noIntervention)) = v (x, k + 1) := by
  rw [beliefKernel_noIntervention]
  exact lintegral_dirac' (x, k + 1) hv

lemma lintegral_beliefKernel_restart (ν : Measure X) {v : BeliefState X → ℝ≥0∞}
    (hv : Measurable v) (x : X) (k : ℕ) :
    ∫⁻ s', v s' ∂(beliefKernel ν ((x, k), .restart)) = ∫⁻ z, v (z, 0) ∂ν := by
  rw [beliefKernel_restart, MeasureTheory.lintegral_prod _ hv.aemeasurable]
  refine lintegral_congr fun z ↦ ?_
  exact lintegral_dirac' 0 (hv.comp (measurable_const.prodMk measurable_id))

/-- One-step cost $c((x, k), a) = (P^k F)(x) + G(a)$ of the reduced Belief MDP. -/
noncomputable def beliefStepCost (P : Kernel X X) (F : X → ℝ≥0∞) (G : RestartAction → ℝ≥0)
    (s : BeliefState X) (a : RestartAction) : ℝ≥0∞ :=
  iterKernelCost P s.2 F s.1 + G a

/-- Definitional formula for `beliefStepCost`. -/
lemma beliefStepCost_def (P : Kernel X X) (F : X → ℝ≥0∞) (G : RestartAction → ℝ≥0) :
    beliefStepCost P F G = fun s a ↦ iterKernelCost P s.2 F s.1 + G a := rfl

@[simp]
lemma beliefStepCost_apply (P : Kernel X X) (F : X → ℝ≥0∞) (G : RestartAction → ℝ≥0)
    (x : X) (k : ℕ) (a : RestartAction) :
    beliefStepCost P F G (x, k) a = iterKernelCost P k F x + G a := rfl

lemma measurable_beliefStepCost (P : Kernel X X) {F : X → ℝ≥0∞} (hF : Measurable F)
    (G : RestartAction → ℝ≥0) :
    Measurable (Function.uncurry (beliefStepCost P F G)) := by
  have h0 : Measurable (fun p : ℕ × X ↦ iterKernelCost P p.1 F p.2) :=
    measurable_from_prod_countable_right fun k ↦ measurable_iterKernelCost P k hF
  have h1 : Measurable (fun sa : BeliefState X × RestartAction ↦
      iterKernelCost P sa.1.2 F sa.1.1) :=
    h0.comp ((measurable_snd.comp measurable_fst).prodMk (measurable_fst.comp measurable_fst))
  have h2 : Measurable (fun sa : BeliefState X × RestartAction ↦ (G sa.2 : ℝ≥0∞)) :=
    (measurable_of_countable fun a : RestartAction ↦ (G a : ℝ≥0∞)).comp measurable_snd
  exact h1.add h2

end BeliefMDP

/-- Observed history space $\mathbf{H}_t := (\mathbf{S} \times \mathbf{A})^t \times \mathbf{S}$
at decision epoch $t \in \mathbb{N}_0$. -/
abbrev History (S A : Type*) (t : ℕ) := (Fin t → S × A) × S

/-- Randomized history-dependent MDP policy $\pi = \{\pi_t\}_{t=0}^\infty$ given by a sequence of
Markov kernels $\pi_t$ on $\mathbf{A}$ given $\mathbf{H}_t$. -/
structure Policy (S A : Type*) [MeasurableSpace S] [MeasurableSpace A] where
  /-- Decision kernel $\pi_t(da \mid h_t)$ at step $t$. -/
  kernel : (t : ℕ) → Kernel (History S A t) A
  /-- Each decision kernel $\pi_t$ is a Markov kernel. -/
  isMarkov : ∀ t, IsMarkovKernel (kernel t)

attribute [instance] Policy.isMarkov

/-- Deterministic stationary MDP policy represented by a measurable mapping $\varphi : \mathbf{S}
\to \mathbf{A}$. -/
structure DetStationaryPolicy (S A : Type*) [MeasurableSpace S] [MeasurableSpace A] where
  /-- Action selection mapping $\varphi : \mathbf{S} \to \mathbf{A}$. -/
  act : S → A
  /-- Measurability of $\varphi$. -/
  measurable_act : Measurable act

section PoliciesAndCriteria

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]

/-- Embed a deterministic stationary policy $\varphi$ as a randomized policy via Dirac kernels
$\pi_t(da \mid s_0, a_0, \dots, s_t) = \delta_{\varphi(s_t)}(da)$. -/
noncomputable def DetStationaryPolicy.toPolicy (φ : DetStationaryPolicy S A) : Policy S A where
  kernel _ := Kernel.deterministic (fun h ↦ φ.act h.2) (φ.measurable_act.comp measurable_snd)
  isMarkov _ := inferInstance

/-- Shift a history-dependent policy $\pi$ by fixing the initial state-action pair $(s_0, a_0)$. -/
noncomputable def Policy.shift (π : Policy S A) (s₀ : S) (a₀ : A) : Policy S A where
  kernel t :=
    (π.kernel (t + 1)).comap
      (fun h : History S A t ↦ (Fin.cons (s₀, a₀) h.1, h.2))
      ((measurable_pi_iff.mpr fun i ↦
        Fin.cases measurable_const (fun j ↦ (measurable_pi_apply j).comp measurable_fst) i).prodMk
        measurable_snd)
  isMarkov _ := inferInstance

/-- Definitional formula for `Policy.shift`. -/
lemma Policy.shift_def (π : Policy S A) (s₀ : S) (a₀ : A) (t : ℕ) :
    (π.shift s₀ a₀).kernel t =
      (π.kernel (t + 1)).comap
        (fun h : History S A t ↦ (Fin.cons (s₀, a₀) h.1, h.2))
        ((measurable_pi_iff.mpr fun i ↦
          Fin.cases measurable_const (fun j ↦ (measurable_pi_apply j).comp measurable_fst) i).prodMk
          measurable_snd) := rfl

/-- Initial history $((), s_0) \in \mathbf{H}_0$. -/
def initHistory (s₀ : S) : History S A 0 := (Fin.elim0, s₀)

lemma measurable_initHistory : Measurable (initHistory (S := S) (A := A)) :=
  (measurable_pi_iff.mpr fun i ↦ i.elim0).prodMk measurable_id

/-- Extract history $h_{n+1} = ((y_0, \dots, y_n), s_{n+1}) \in \mathbf{H}_{n+1}$ from a prefix
trajectory $y : \Pi_{i \le n} (\mathbf{S} \times \mathbf{A})$ and next state
$s_{n+1} \in \mathbf{S}$. -/
def prefixToHistory {n : ℕ} (p : (Π _ : Finset.Iic n, S × A) × S) : History S A (n + 1) :=
  (fun i : Fin (n + 1) ↦ p.1 ⟨i.1, Finset.mem_Iic.mpr (Nat.le_of_lt_succ i.2)⟩, p.2)

lemma measurable_prefixToHistory {n : ℕ} :
    Measurable (prefixToHistory (S := S) (A := A) (n := n)) := by
  refine Measurable.prodMk ?_ measurable_snd
  refine measurable_pi_iff.mpr fun i ↦ ?_
  exact (measurable_pi_apply _).comp measurable_fst

/-- One-step trajectory kernel at epoch $n$ for Ionescu–Tulcea construction: given
$(y_0, \dots, y_n)$, sample $s_{n+1} \sim Q(y_n)$ and
$a_{n+1} \sim \pi_{n+1}(y_0, \dots, y_n, s_{n+1})$. -/
noncomputable def stepTrajKernel (Q : Kernel (S × A) S)
    (π : Policy S A) (n : ℕ) :
    Kernel (Π _ : Finset.Iic n, S × A) (S × A) :=
  let qStep : Kernel (Π _ : Finset.Iic n, S × A) S :=
    Q.comap (fun y ↦ y ⟨n, Finset.mem_Iic.mpr le_rfl⟩) (measurable_pi_apply _)
  let aStep : Kernel ((Π _ : Finset.Iic n, S × A) × S) A :=
    (π.kernel (n + 1)).comap prefixToHistory measurable_prefixToHistory
  qStep ⊗ₖ aStep

/-- Definitional formula for `stepTrajKernel`. -/
lemma stepTrajKernel_def (Q : Kernel (S × A) S)
    (π : Policy S A) (n : ℕ) :
    stepTrajKernel Q π n =
      (Q.comap (fun y ↦ y ⟨n, Finset.mem_Iic.mpr le_rfl⟩) (measurable_pi_apply _)) ⊗ₖ
        ((π.kernel (n + 1)).comap prefixToHistory measurable_prefixToHistory) := rfl

instance isMarkovKernel_stepTrajKernel (Q : Kernel (S × A) S) [IsMarkovKernel Q]
    (π : Policy S A) (n : ℕ) :
    IsMarkovKernel (stepTrajKernel Q π n) := by
  rw [stepTrajKernel_def]
  infer_instance

/-- Initial state-action law $\delta_{s_0} \otimes \pi_0(s_0)$ at $t = 0$. -/
noncomputable def initStateActionMeasure (π : Policy S A) (s₀ : S) : Measure (S × A) :=
  (Measure.dirac s₀).prod (π.kernel 0 (initHistory s₀))

/-- Definitional formula for `initStateActionMeasure`. -/
lemma initStateActionMeasure_def (π : Policy S A) (s₀ : S) :
    initStateActionMeasure π s₀ = (Measure.dirac s₀).prod (π.kernel 0 (initHistory s₀)) := rfl

instance isProbabilityMeasure_initStateActionMeasure (π : Policy S A) (s₀ : S) :
    IsProbabilityMeasure (initStateActionMeasure π s₀) := by
  rw [initStateActionMeasure_def]
  infer_instance

/-- Strategic probability measure $\mathbb{P}_{s_0}^\pi$ on the canonical sample space
$(\mathbf{S} \times \mathbf{A})^{\mathbb{N}_0}$ constructed via Ionescu–Tulcea. -/
noncomputable def strategicMeasure (Q : Kernel (S × A) S) [IsMarkovKernel Q]
    (π : Policy S A) (s₀ : S) : Measure (ℕ → S × A) :=
  Kernel.trajMeasure (initStateActionMeasure π s₀) (stepTrajKernel Q π)

/-- Definitional formula for `strategicMeasure`. -/
lemma strategicMeasure_def (Q : Kernel (S × A) S) [IsMarkovKernel Q]
    (π : Policy S A) (s₀ : S) :
    strategicMeasure Q π s₀ =
      Kernel.trajMeasure (initStateActionMeasure π s₀) (stepTrajKernel Q π) := rfl

instance isProbabilityMeasure_strategicMeasure (Q : Kernel (S × A) S) [IsMarkovKernel Q]
    (π : Policy S A) (s₀ : S) :
    IsProbabilityMeasure (strategicMeasure Q π s₀) := by
  rw [strategicMeasure_def]
  infer_instance

/-- Total expected $\gamma$-discounted cost
$V_\gamma^\pi(s_0) := \mathbb{E}_{s_0}^\pi\big[\sum_{t=0}^\infty \gamma^t c(S_t, A_t)\big]$. -/
noncomputable def discountedPolicyCost (Q : Kernel (S × A) S) [IsMarkovKernel Q]
    (c : S → A → ℝ≥0∞) (γ : ℝ≥0) (π : Policy S A) (s₀ : S) : ℝ≥0∞ :=
  ∫⁻ ω, ∑' t : ℕ, (γ : ℝ≥0∞) ^ t * c (ω t).1 (ω t).2 ∂(strategicMeasure Q π s₀)

/-- Definitional formula for `discountedPolicyCost`. -/
lemma discountedPolicyCost_def (Q : Kernel (S × A) S) [IsMarkovKernel Q]
    (c : S → A → ℝ≥0∞) (γ : ℝ≥0) (π : Policy S A) (s₀ : S) :
    discountedPolicyCost Q c γ π s₀ =
      ∫⁻ ω, ∑' t : ℕ, (γ : ℝ≥0∞) ^ t * c (ω t).1 (ω t).2 ∂(strategicMeasure Q π s₀) := rfl

/-- Optimal $\gamma$-discounted value function $V_\gamma(s_0) := \inf_\pi V_\gamma^\pi(s_0)$. -/
noncomputable def optimalDiscountedValue (Q : Kernel (S × A) S) [IsMarkovKernel Q]
    (c : S → A → ℝ≥0∞) (γ : ℝ≥0) (s₀ : S) : ℝ≥0∞ :=
  ⨅ π : Policy S A, discountedPolicyCost Q c γ π s₀

/-- Definitional formula for `optimalDiscountedValue`. -/
lemma optimalDiscountedValue_def (Q : Kernel (S × A) S) [IsMarkovKernel Q]
    (c : S → A → ℝ≥0∞) (γ : ℝ≥0) (s₀ : S) :
    optimalDiscountedValue Q c γ s₀ = ⨅ π : Policy S A, discountedPolicyCost Q c γ π s₀ := rfl

/-- A policy $\pi^\star$ is $\gamma$-discounted optimal if $V_\gamma^{\pi^\star}(s) = V_\gamma(s)$
for all $s \in \mathbf{S}$. -/
def IsDiscountedOptimal (Q : Kernel (S × A) S) [IsMarkovKernel Q]
    (c : S → A → ℝ≥0∞) (γ : ℝ≥0) (π : Policy S A) : Prop :=
  ∀ s : S, discountedPolicyCost Q c γ π s = optimalDiscountedValue Q c γ s

/-- Expected $N$-step cumulative cost $\mathbb{E}_{s_0}^\pi[\sum_{t=0}^{N-1} c(S_t, A_t)]$. -/
noncomputable def finiteHorizonPolicyCost (Q : Kernel (S × A) S) [IsMarkovKernel Q]
    (c : S → A → ℝ≥0∞) (π : Policy S A) (s₀ : S) (N : ℕ) : ℝ≥0∞ :=
  ∫⁻ ω, ∑ t ∈ Finset.range N, c (ω t).1 (ω t).2 ∂(strategicMeasure Q π s₀)

/-- Definitional formula for `finiteHorizonPolicyCost`. -/
lemma finiteHorizonPolicyCost_def (Q : Kernel (S × A) S) [IsMarkovKernel Q]
    (c : S → A → ℝ≥0∞) (π : Policy S A) (s₀ : S) (N : ℕ) :
    finiteHorizonPolicyCost Q c π s₀ N =
      ∫⁻ ω, ∑ t ∈ Finset.range N, c (ω t).1 (ω t).2 ∂(strategicMeasure Q π s₀) := rfl

/-- Long-run average cost $J^\pi(s_0) := \limsup_{N \to \infty} \frac{1}{N}
\mathbb{E}_{s_0}^\pi[\sum_{t=0}^{N-1} c(S_t, A_t)]$. -/
noncomputable def averagePolicyCost (Q : Kernel (S × A) S) [IsMarkovKernel Q]
    (c : S → A → ℝ≥0∞) (π : Policy S A) (s₀ : S) : ℝ≥0∞ :=
  Filter.limsup (fun N : ℕ ↦ finiteHorizonPolicyCost Q c π s₀ N / (N : ℝ≥0∞)) Filter.atTop

/-- Definitional formula for `averagePolicyCost`. -/
lemma averagePolicyCost_def (Q : Kernel (S × A) S) [IsMarkovKernel Q]
    (c : S → A → ℝ≥0∞) (π : Policy S A) (s₀ : S) :
    averagePolicyCost Q c π s₀ =
      Filter.limsup (fun N : ℕ ↦ finiteHorizonPolicyCost Q c π s₀ N / (N : ℝ≥0∞)) Filter.atTop :=
  rfl

/-- Optimal long-run average cost $J(s_0) := \inf_\pi J^\pi(s_0)$. -/
noncomputable def optimalAverageCost (Q : Kernel (S × A) S) [IsMarkovKernel Q]
    (c : S → A → ℝ≥0∞) (s₀ : S) : ℝ≥0∞ :=
  ⨅ π : Policy S A, averagePolicyCost Q c π s₀

/-- Definitional formula for `optimalAverageCost`. -/
lemma optimalAverageCost_def (Q : Kernel (S × A) S) [IsMarkovKernel Q]
    (c : S → A → ℝ≥0∞) (s₀ : S) :
    optimalAverageCost Q c s₀ = ⨅ π : Policy S A, averagePolicyCost Q c π s₀ := rfl

/-- A policy $\pi^\star$ is average optimal if $J^{\pi^\star}(s) = J(s)$ for all $s \in \mathbf{S}$.
-/
def IsAverageOptimal (Q : Kernel (S × A) S) [IsMarkovKernel Q]
    (c : S → A → ℝ≥0∞) (π : Policy S A) : Prop :=
  ∀ s : S, averagePolicyCost Q c π s = optimalAverageCost Q c s

end PoliciesAndCriteria

section ThresholdAndAssumptions

variable {X : Type*}

/-- Threshold-structured action rule associated with threshold function
$k^\star : \mathbf{X} \to \mathbb{N}_0 \cup \{\infty\}$, selecting $r$ for $k \ge k^\star(x)$ and
$n$ for $k < k^\star(x)$. -/
def thresholdPolicy (kstar : X → ℕ∞) (s : BeliefState X) : RestartAction :=
  if kstar s.1 ≤ (s.2 : ℕ∞) then .restart else .noIntervention

/-- Definitional formula for `thresholdPolicy`. -/
lemma thresholdPolicy_def (kstar : X → ℕ∞) :
    thresholdPolicy kstar = fun s ↦
      if kstar s.1 ≤ (s.2 : ℕ∞) then .restart else .noIntervention := rfl

@[simp]
lemma thresholdPolicy_apply (kstar : X → ℕ∞) (x : X) (k : ℕ) :
    thresholdPolicy kstar (x, k) =
      if kstar x ≤ (k : ℕ∞) then .restart else .noIntervention := rfl

lemma thresholdPolicy_of_ge {kstar : X → ℕ∞} {x : X} {k : ℕ} (hk : kstar x ≤ (k : ℕ∞)) :
    thresholdPolicy kstar (x, k) = .restart :=
  ite_eq_left_iff.mpr fun h ↦ absurd hk h

lemma thresholdPolicy_of_lt {kstar : X → ℕ∞} {x : X} {k : ℕ} (hk : (k : ℕ∞) < kstar x) :
    thresholdPolicy kstar (x, k) = .noIntervention :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hk)

/-- Definition 1 (`Kostia2026Def01`): a deterministic stationary policy $\varphi$ has a threshold
structure if for each $x \in \mathbf{X}$ there exists
$k^\star(x) \in \mathbb{N}_0 \cup \{\infty\}$ such that $\varphi(x, k) = r$ for
$k \ge k^\star(x)$ and $\varphi(x, k) = n$ for $k < k^\star(x)$. -/
def HasThresholdStructure (φ : BeliefState X → RestartAction) : Prop :=
  ∃ kstar : X → ℕ∞, ∀ (x : X) (k : ℕ), φ (x, k) = thresholdPolicy kstar (x, k)

lemma hasThresholdStructure_thresholdPolicy {X : Type*} (kstar : X → ℕ∞) :
    HasThresholdStructure (thresholdPolicy kstar) :=
  ⟨kstar, fun _ _ ↦ rfl⟩

/-- Always-$n$ stationary policy $\varphi^n(x, k) \equiv n$. -/
def alwaysNoInterventionPolicy [MeasurableSpace X] :
    DetStationaryPolicy (BeliefState X) RestartAction where
  act _ := .noIntervention
  measurable_act := measurable_const

/-- Periodic $m$-step restart stationary policy $\varphi^{(m)}(x, k)$ selecting $n$ for $k < m$
and $r$ for $k \ge m$. -/
def periodicRestartPolicy [MeasurableSpace X] (m : ℕ) :
    DetStationaryPolicy (BeliefState X) RestartAction where
  act s := if m ≤ s.2 then .restart else .noIntervention
  measurable_act := by
    have hs : MeasurableSet {s : BeliefState X | m ≤ s.2} :=
      (measurableSet_Ici).preimage measurable_snd
    exact Measurable.ite hs measurable_const measurable_const

/-- Assumption 1 (`ass:PFgeF`, one-step cost deterioration): $(PF)(x) \ge F(x)$ for all
$x \in \mathbf{X}$. -/
def OneStepCostDeterioration [MeasurableSpace X] (P : Kernel X X) (F : X → ℝ≥0∞) : Prop :=
  ∀ x : X, F x ≤ iterKernelCost P 1 F x

/-- Stochastic monotonicity of a Markov kernel $P$ on a partially ordered measurable space
$(\mathbf{X}, \le_{\mathbf{X}})$: for every bounded measurable nondecreasing $g : \mathbf{X} \to
\mathbb{R}$, $x \mapsto \int_{\mathbf{X}} g(y)\,P(dy \mid x)$ is nondecreasing. -/
def IsStochasticallyMonotone [MeasurableSpace X] [PartialOrder X] (P : Kernel X X) : Prop :=
  ∀ g : X → ℝ, Measurable g → BddBelow (Set.range g) → BddAbove (Set.range g) → Monotone g →
    Monotone (fun x : X ↦ ∫ y, g y ∂(P x))

/-- No-downward-move (irreversible deterioration) condition (`eq:ND`): $P(\uparrow x \mid x) = 1$
for all $x \in \mathbf{X}$. -/
def HasNoDownwardMove [MeasurableSpace X] [PartialOrder X] (P : Kernel X X) : Prop :=
  ∀ x : X, P x (Set.Ici x) = 1

/-- Assumption 2 (`ass:UniGeo`, geometric ergodicity of state cost): there exist $L \in \mathbb{R}$,
$C \in [0, \infty)$, and $\rho \in (0, 1)$ such that $\sup_{x \in \mathbf{X}} |(P^t F)(x) - L| \le C
\rho^t$ for all $t \in \mathbb{N}_0$. -/
def HasGeometricErgodicCost [MeasurableSpace X] (P : Kernel X X) (F : X → ℝ≥0∞)
    (L C ρ : ℝ) : Prop :=
  (∀ x : X, F x ≠ ⊤) ∧ 0 ≤ C ∧ 0 < ρ ∧ ρ < 1 ∧
    ∀ (t : ℕ) (x : X), |(iterKernelCost P t F x).toReal - L| ≤ C * ρ ^ t

/-- Assumption 3 (`ass:TG`, transient gain dominates): there exist $m \in \mathbb{N}_0$ and
$\eta > 0$ such that $\sum_{j=0}^m (L - \nu P^j F) \ge \Delta G + \eta$ where $\Delta G := G(r) -
G(n) > 0$. -/
def TransientGainDominates [MeasurableSpace X] (P : Kernel X X) (ν : Measure X)
    (F : X → ℝ≥0∞) (G : RestartAction → ℝ≥0) (L : ℝ) (m : ℕ) (η : ℝ) : Prop :=
  0 < η ∧ (G .noIntervention : ℝ) < (G .restart : ℝ) ∧
    ((G .restart : ℝ) - (G .noIntervention : ℝ)) + η ≤
      ∑ j ∈ Finset.range (m + 1), (L - (∫⁻ z, iterKernelCost P j F z ∂ν).toReal)

end ThresholdAndAssumptions

section NonVacuity

/-- Two-state Markov kernel on `Bool` (`false` = good, `true` = degraded) that stays in `true`
once entered and transitions from `false` to `true` with probability $1/2$. -/
private noncomputable def boolDeterioratingKernel : Kernel Bool Bool where
  toFun b := if b then Measure.dirac true
    else (2⁻¹ : ℝ≥0∞) • Measure.dirac false + (2⁻¹ : ℝ≥0∞) • Measure.dirac true
  measurable' := measurable_of_countable _

private lemma boolDeterioratingKernel_true :
    boolDeterioratingKernel true = Measure.dirac true := rfl

private lemma boolDeterioratingKernel_false :
    boolDeterioratingKernel false =
      (2⁻¹ : ℝ≥0∞) • Measure.dirac false + (2⁻¹ : ℝ≥0∞) • Measure.dirac true := rfl

private instance : IsMarkovKernel boolDeterioratingKernel where
  isProbabilityMeasure b := by
    cases b
    · constructor
      rw [boolDeterioratingKernel_false]
      simp [ENNReal.inv_two_add_inv_two]
    · rw [boolDeterioratingKernel_true]
      infer_instance

private def boolCostF (b : Bool) : ℝ≥0∞ := if b then 2 else 0

private def boolActionCostG : RestartAction → ℝ≥0
  | .noIntervention => 0
  | .restart => 1

/-- Joint intended-domain non-vacuity check: on the two-state deteriorating chain (`Bool`,
$F(\mathrm{false}) = 0$, $F(\mathrm{true}) = 2$, $\nu = \delta_{\mathrm{false}}$, $G(n) = 0$,
$G(r) = 1$), Assumptions 1, 2, and 3 together with stochastic monotonicity and no-downward-move
hold simultaneously. -/
theorem exists_joint_standing_assumptions_bool :
    ∃ (P : Kernel Bool Bool) (_ : IsMarkovKernel P) (ν : Measure Bool) (_ : IsProbabilityMeasure ν)
      (F : Bool → ℝ≥0∞) (G : RestartAction → ℝ≥0) (L C ρ : ℝ) (m : ℕ) (η : ℝ),
      Measurable F ∧ OneStepCostDeterioration P F ∧ IsStochasticallyMonotone P ∧
        HasNoDownwardMove P ∧ HasGeometricErgodicCost P F L C ρ ∧
        TransientGainDominates P ν F G L m η := by
  refine ⟨boolDeterioratingKernel, inferInstance, Measure.dirac false, inferInstance,
    boolCostF, boolActionCostG, 2, 2, 1 / 2, 0, 1, measurable_of_countable _, ?_, ?_, ?_, ?_, ?_⟩
  · intro b
    cases b
    · rw [iterKernelCost, pow_one, boolDeterioratingKernel_false]
      simp [boolCostF]
    · rw [iterKernelCost, pow_one, boolDeterioratingKernel_true,
        lintegral_dirac' _ (measurable_of_countable _)]
  · intro g _ _ _ hg b₁ b₂ hle
    cases b₁ <;> cases b₂
    · exact le_rfl
    · dsimp only
      have : IsFiniteMeasure ((2⁻¹ : ℝ≥0∞) • Measure.dirac false) := ⟨by simp⟩
      have : IsFiniteMeasure ((2⁻¹ : ℝ≥0∞) • Measure.dirac true) := ⟨by simp⟩
      rw [boolDeterioratingKernel_false, boolDeterioratingKernel_true,
        integral_add_measure Integrable.of_finite Integrable.of_finite,
        integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
      simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
      have h01 : g false ≤ g true := hg (by decide)
      linarith
    · nomatch hle
    · exact le_rfl
  · intro b
    cases b
    · rw [boolDeterioratingKernel_false]
      simp [Set.Ici, ENNReal.inv_two_add_inv_two]
    · rw [boolDeterioratingKernel_true]
      simp [Set.Ici]
  · refine ⟨fun b ↦ by cases b <;> simp [boolCostF], by norm_num, by norm_num, by norm_num, ?_⟩
    intro t b
    have hpow : ∀ n : ℕ, iterKernelCost boolDeterioratingKernel n boolCostF true = 2 ∧
        iterKernelCost boolDeterioratingKernel n boolCostF false =
          ENNReal.ofReal (2 - 2 * (1 / 2 : ℝ) ^ n) := by
      intro n
      induction n with
      | zero =>
        simp [iterKernelCost_zero _ (measurable_of_countable _), boolCostF]
      | succ n ih =>
        rw [iterKernelCost_succ_left _ _ (measurable_of_countable _),
          iterKernelCost_succ_left _ _ (measurable_of_countable _)]
        refine ⟨?_, ?_⟩
        · rw [boolDeterioratingKernel_true, lintegral_dirac' _
            (measurable_iterKernelCost _ _ (measurable_of_countable _)), ih.1]
        · rw [boolDeterioratingKernel_false]
          simp only [lintegral_add_measure, lintegral_smul_measure,
            lintegral_dirac' _ (measurable_iterKernelCost _ _ (measurable_of_countable _)),
            ih.1, ih.2, smul_eq_mul]
          have hnn : 0 ≤ 2 - 2 * (1 / 2 : ℝ) ^ n := by
            have : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
            linarith
          have hnn' : 0 ≤ 2 - 2 * (1 / 2 : ℝ) ^ (n + 1) := by
            have : (1 / 2 : ℝ) ^ (n + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
            linarith
          have hinv : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) := by
            rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
            simp
          rw [hinv, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
            ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          ring
    cases b
    · rw [(hpow t).2, ENNReal.toReal_ofReal]
      · have hp : 0 ≤ (1 / 2 : ℝ) ^ t := by positivity
        rw [show 2 - 2 * (1 / 2 : ℝ) ^ t - 2 = -(2 * (1 / 2 : ℝ) ^ t) by ring, abs_neg,
          abs_of_nonneg (by positivity)]
      · have : (1 / 2 : ℝ) ^ t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        linarith
    · rw [(hpow t).1]
      simp only [ENNReal.toReal_ofNat, sub_self, abs_zero]
      positivity
  · refine ⟨by norm_num, by simp [boolActionCostG], ?_⟩
    rw [Finset.range_one, Finset.sum_singleton,
      lintegral_dirac' _ (measurable_iterKernelCost _ _ (measurable_of_countable _)),
      iterKernelCost_zero _ (measurable_of_countable _)]
    simp only [boolActionCostG, boolCostF, sub_zero, NNReal.coe_zero, NNReal.coe_one]
    norm_num

end NonVacuity

end Papers.arxiv_2608_10936
