module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mallory E. Gaspard, Naomi Ehrich Leonard,
   "A Framework for Exploring Social Interactions in Multiagent Decision-Making for Two-Queue
   Systems", arXiv:2603.27972, https://arxiv.org/abs/2603.27972. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Probability.Kernel.Defs
public import Papers.arxiv_2603_27972.OpinionDynamics
public import TauCeti.Probability.Process.MarkovChain

import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Probability.MarkovChain.Filtered.Basic
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Agent-Based Opinion-Driven Two-Queue Markov Chain

This module formalizes the discrete-time Agent-Based Queueing Model (ABQM) Markov chain from
Section 2 of Gaspard and Leonard (`arXiv:2603.27972`) in the zero-service setting
($\mu_A = \mu_B = 0$) with complete information ($\hat{z}_j = z_j$ and $b_k = \Delta Q_k$).

## Main declarations

- `Papers.arxiv_2603_27972.ABQMState`: joint opinion-and-queue state space
  $\mathcal{S}_0 := \mathbb{R}^N \times \{W, A, B\}^N$ containing $\mathcal{S} = [-1, 1]^N
  \times \{W, A, B\}^N$.
- `Papers.arxiv_2603_27972.abqmOpinionBox`: invariant domain $[-1, 1]^N \times \{W, A, B\}^N$.
- `Papers.arxiv_2603_27972.abqmNextOpinion`: updated opinion vector
  $\boldsymbol{z}^{k+1}$ integrated over $[t_k, t_{k+1})$ via `nodFlow`.
- `Papers.arxiv_2603_27972.abqmAgentWeight`, `Papers.arxiv_2603_27972.abqmTransitionProb`,
  `Papers.arxiv_2603_27972.abqmKernel`: single-step Markov transition kernel on `ABQMState N`,
  proved to satisfy `ProbabilityTheory.IsMarkovKernel`.
- `Papers.arxiv_2603_27972.abqmKernel_apply_snd_eq`: exact discrete transition mass to a target
  queue profile $\boldsymbol{\ell}'$ with updated opinion $\boldsymbol{z}'$.
- `Papers.arxiv_2603_27972.abqmChainLaw`,
  `Papers.arxiv_2603_27972.markovChainLaw_ae_mem_opinionBox`,
  `Papers.arxiv_2603_27972.abqmKernel_countW_nonincreasing`: path-space Markov chain law,
  almost-sure invariance of $[-1, 1]^N$ when $\lambda_i \ge 1$, and waiting-pool monotonicity.

## Source correspondence

- `\label{sec:nod_queues}`: `ABQMState`, `abqmOpinionBox`, `abqmNextOpinion`, `abqmAgentWeight`,
  `abqmTransitionProb`, `abqmKernel`, `abqmChainLaw`, `markovChainLaw_ae_mem_opinionBox`,
  `abqmKernel_countW_nonincreasing`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Papers.arxiv_2603_27972

/-! ### State Space, Next-Step Opinion, and Single-Agent Transition Weights -/

section KernelDefs

/-- Unclamped carrier `(Fin N → ℝ) × (Fin N → QueueLoc)` for the ABQM Markov chain, containing the
forward-invariant opinion-and-queue state space $[-1, 1]^N \times \{W, A, B\}^N$. -/
abbrev ABQMState (N : ℕ) : Type := (Fin N → ℝ) × (Fin N → QueueLoc)

variable {N : ℕ}

/-- The paper's bounded state space $\mathcal{S} = [-1, 1]^N \times \{W, A, B\}^N$ inside
`ABQMState N`. -/
def abqmOpinionBox (N : ℕ) : Set (ABQMState N) :=
  {s | ∀ i, |s.1 i| ≤ 1}

theorem abqmOpinionBox_def (N : ℕ) :
    abqmOpinionBox N = {s : ABQMState N | ∀ i, |s.1 i| ≤ 1} := rfl

theorem measurableSet_abqmOpinionBox (N : ℕ) : MeasurableSet (abqmOpinionBox N) := by
  have heq : abqmOpinionBox N = ⋂ i : Fin N, {s : ABQMState N | |s.1 i| ≤ 1} := by
    ext s
    simp [abqmOpinionBox_def]
  rw [heq]
  exact MeasurableSet.iInter fun i ↦
    measurableSet_le
      ((continuous_abs.measurable).comp ((measurable_pi_apply i).comp measurable_fst))
      measurable_const

/-- Opinion vector $\boldsymbol{z}^{k+1}$ obtained by integrating the complete-information NOD
ODE `\label{eqn:nod_queue_ode}` with constant input $b_k = \Delta Q_k$ over $[0, \Delta t_D]$. -/
noncomputable def abqmNextOpinion (p : NODParams N) (Δt_D : ℝ) (s : ABQMState N) :
    Fin N → ℝ :=
  nodFlow p (queueImbalance s.2 : ℝ) s.1 Δt_D

theorem abqmNextOpinion_def (p : NODParams N) (Δt_D : ℝ) (s : ABQMState N) :
    abqmNextOpinion p Δt_D s = nodFlow p (queueImbalance s.2 : ℝ) s.1 Δt_D := rfl

lemma measurable_abqmNextOpinion (p : NODParams N) (Δt_D : ℝ) :
    Measurable (abqmNextOpinion p Δt_D) := by
  intro t ht
  have heq : abqmNextOpinion p Δt_D ⁻¹' t =
      ⋃ ℓ : Fin N → QueueLoc,
        ((fun z : Fin N → ℝ ↦ nodFlow p (queueImbalance ℓ : ℝ) z Δt_D) ⁻¹' t) ×ˢ {ℓ} := by
    ext ⟨z, ℓ⟩
    simp [abqmNextOpinion_def, Set.mem_iUnion]
  rw [heq]
  refine MeasurableSet.iUnion fun ℓ ↦ MeasurableSet.prod ?_ (measurableSet_singleton ℓ)
  exact ((continuous_nodFlow p (queueImbalance ℓ : ℝ)).comp
    (continuous_id.prodMk continuous_const)).measurable ht

/-- Real-valued single-agent movement probability $\min(1, |z'|)$ on $[-1, 1]$ extended cleanly
across $\mathbb{R}$. -/
noncomputable def clampProb (x : ℝ) : ℝ := min 1 |x|

theorem clampProb_def (x : ℝ) : clampProb x = min 1 |x| := rfl

lemma clampProb_nonneg (x : ℝ) : 0 ≤ clampProb x :=
  le_min zero_le_one (abs_nonneg x)

lemma clampProb_le_one (x : ℝ) : clampProb x ≤ 1 :=
  min_le_left 1 |x|

lemma clampProb_eq_abs {x : ℝ} (hx : |x| ≤ 1) : clampProb x = |x| :=
  min_eq_right hx

/-- Real-valued single-agent transition weight from physical location `oldLoc` to `newLoc`
under updated opinion coordinate `z'`. Matches Equations (2)–(3) of `arXiv:2603.27972` whenever
`|z'| ≤ 1`:
- from $W$: joins queue $A$ (resp. $B$) with probability $|z'|$ when $z' > 0$ (resp. $z' < 0$),
  else remains in $W$;
- from $A$: switches to $B$ with probability $|z'|$ when $z' < 0$, else remains in $A$;
- from $B$: switches to $A$ with probability $|z'|$ when $z' > 0$, else remains in $B$. -/
noncomputable def abqmAgentWeight (oldLoc newLoc : QueueLoc) (z' : ℝ) : ℝ :=
  let pr := clampProb z'
  match oldLoc, newLoc with
  | .W, .W => if z' = 0 then 1 else 1 - pr
  | .W, .A => if 0 < z' then pr else 0
  | .W, .B => if z' < 0 then pr else 0
  | .A, .W => 0
  | .A, .A => if z' < 0 then 1 - pr else 1
  | .A, .B => if z' < 0 then pr else 0
  | .B, .W => 0
  | .B, .A => if 0 < z' then pr else 0
  | .B, .B => if 0 < z' then 1 - pr else 1

theorem abqmAgentWeight_nonneg (oldLoc newLoc : QueueLoc) (z' : ℝ) :
    0 ≤ abqmAgentWeight oldLoc newLoc z' := by
  dsimp only [abqmAgentWeight]
  have h0 : 0 ≤ clampProb z' := clampProb_nonneg z'
  have h1 : clampProb z' ≤ 1 := clampProb_le_one z'
  cases oldLoc <;> cases newLoc <;> split_ifs <;> linarith

theorem abqmAgentWeight_le_one (oldLoc newLoc : QueueLoc) (z' : ℝ) :
    abqmAgentWeight oldLoc newLoc z' ≤ 1 := by
  dsimp only [abqmAgentWeight]
  have h0 : 0 ≤ clampProb z' := clampProb_nonneg z'
  have h1 : clampProb z' ≤ 1 := clampProb_le_one z'
  cases oldLoc <;> cases newLoc <;> split_ifs <;> linarith

@[simp, grind =]
theorem abqmAgentWeight_A_W (z' : ℝ) : abqmAgentWeight .A .W z' = 0 := rfl

@[simp, grind =]
theorem abqmAgentWeight_B_W (z' : ℝ) : abqmAgentWeight .B .W z' = 0 := rfl

@[simp, grind =]
theorem abqmAgentWeight_W_A (z' : ℝ) :
    abqmAgentWeight .W .A z' = if 0 < z' then clampProb z' else 0 := rfl

@[simp, grind =]
theorem abqmAgentWeight_W_B (z' : ℝ) :
    abqmAgentWeight .W .B z' = if z' < 0 then clampProb z' else 0 := rfl

@[simp, grind =]
theorem abqmAgentWeight_W_W (z' : ℝ) :
    abqmAgentWeight .W .W z' = if z' = 0 then 1 else 1 - clampProb z' := rfl

@[simp, grind =]
theorem abqmAgentWeight_A_B (z' : ℝ) :
    abqmAgentWeight .A .B z' = if z' < 0 then clampProb z' else 0 := rfl

@[simp, grind =]
theorem abqmAgentWeight_A_A (z' : ℝ) :
    abqmAgentWeight .A .A z' = if z' < 0 then 1 - clampProb z' else 1 := rfl

@[simp, grind =]
theorem abqmAgentWeight_B_A (z' : ℝ) :
    abqmAgentWeight .B .A z' = if 0 < z' then clampProb z' else 0 := rfl

@[simp, grind =]
theorem abqmAgentWeight_B_B (z' : ℝ) :
    abqmAgentWeight .B .B z' = if 0 < z' then 1 - clampProb z' else 1 := rfl

@[simp]
theorem sum_abqmAgentWeight (oldLoc : QueueLoc) (z' : ℝ) :
    (∑ newLoc : QueueLoc, abqmAgentWeight oldLoc newLoc z') = 1 := by
  have huniv : (Finset.univ : Finset QueueLoc) = {.W, .A, .B} := by decide
  have hWA : (QueueLoc.W : QueueLoc) ∉ ({QueueLoc.A, QueueLoc.B} : Finset QueueLoc) := by decide
  have hAB : (QueueLoc.A : QueueLoc) ∉ ({QueueLoc.B} : Finset QueueLoc) := by decide
  rw [huniv, Finset.sum_insert hWA, Finset.sum_insert hAB, Finset.sum_singleton]
  rcases lt_trichotomy z' 0 with hlt | heq | hgt
  · cases oldLoc <;> simp [hlt, hlt.ne, not_lt.mpr hlt.le]
  · cases oldLoc <;> simp [heq]
  · cases oldLoc <;> simp [hgt, hgt.ne', not_lt.mpr hgt.le]

private lemma measurable_abqmAgentWeight (oldLoc newLoc : QueueLoc) :
    Measurable (abqmAgentWeight oldLoc newLoc) := by
  have hpr : Measurable clampProb := measurable_const.min continuous_abs.measurable
  cases oldLoc <;> cases newLoc
  · exact Measurable.ite (measurableSet_singleton 0) measurable_const (measurable_const.sub hpr)
  · exact Measurable.ite measurableSet_Ioi hpr measurable_const
  · exact Measurable.ite measurableSet_Iio hpr measurable_const
  · exact measurable_const
  · exact Measurable.ite measurableSet_Iio (measurable_const.sub hpr) measurable_const
  · exact Measurable.ite measurableSet_Iio hpr measurable_const
  · exact measurable_const
  · exact Measurable.ite measurableSet_Ioi hpr measurable_const
  · exact Measurable.ite measurableSet_Ioi (measurable_const.sub hpr) measurable_const

/-- Joint discrete queue transition probability $\prod_{i=1}^N w_i(\ell_i \to \ell'_i; z'_i)$
for conditionally independent uniform draws $U_i^k \sim \mathrm{Unif}(0, 1)$. -/
noncomputable def abqmTransitionProb (p : NODParams N) (Δt_D : ℝ) (s : ABQMState N)
    (ℓ' : Fin N → QueueLoc) : ℝ :=
  ∏ i : Fin N, abqmAgentWeight (s.2 i) (ℓ' i) (abqmNextOpinion p Δt_D s i)

theorem abqmTransitionProb_def (p : NODParams N) (Δt_D : ℝ) (s : ABQMState N)
    (ℓ' : Fin N → QueueLoc) :
    abqmTransitionProb p Δt_D s ℓ' =
      ∏ i : Fin N, abqmAgentWeight (s.2 i) (ℓ' i) (abqmNextOpinion p Δt_D s i) := rfl

theorem abqmTransitionProb_nonneg (p : NODParams N) (Δt_D : ℝ) (s : ABQMState N)
    (ℓ' : Fin N → QueueLoc) :
    0 ≤ abqmTransitionProb p Δt_D s ℓ' :=
  Finset.prod_nonneg fun _ _ ↦ abqmAgentWeight_nonneg _ _ _

theorem abqmTransitionProb_le_one (p : NODParams N) (Δt_D : ℝ) (s : ABQMState N)
    (ℓ' : Fin N → QueueLoc) :
    abqmTransitionProb p Δt_D s ℓ' ≤ 1 := by
  rw [abqmTransitionProb_def]
  exact Finset.prod_le_one₀ (fun _ _ ↦ abqmAgentWeight_nonneg _ _ _)
    fun _ _ ↦ abqmAgentWeight_le_one _ _ _

@[simp]
theorem sum_abqmTransitionProb (p : NODParams N) (Δt_D : ℝ) (s : ABQMState N) :
    (∑ ℓ' : Fin N → QueueLoc, abqmTransitionProb p Δt_D s ℓ') = 1 := by
  simp_rw [abqmTransitionProb_def]
  rw [← Fintype.prod_sum fun i q ↦ abqmAgentWeight (s.2 i) q (abqmNextOpinion p Δt_D s i)]
  simp

private lemma measurable_abqmTransitionProb (p : NODParams N) (Δt_D : ℝ)
    (ℓ' : Fin N → QueueLoc) :
    Measurable (fun s : ABQMState N ↦ abqmTransitionProb p Δt_D s ℓ') := by
  simp_rw [abqmTransitionProb_def]
  have hfactor : ∀ i : Fin N,
      Measurable (fun s : ABQMState N ↦
        abqmAgentWeight (s.2 i) (ℓ' i) (abqmNextOpinion p Δt_D s i)) := by
    intro i
    have hpi : Measurable fun s : ABQMState N ↦ abqmNextOpinion p Δt_D s i :=
      (measurable_pi_apply i).comp (measurable_abqmNextOpinion p Δt_D)
    have hW : Measurable fun s : ABQMState N ↦
        abqmAgentWeight .W (ℓ' i) (abqmNextOpinion p Δt_D s i) :=
      (measurable_abqmAgentWeight .W (ℓ' i)).comp hpi
    have hA : Measurable fun s : ABQMState N ↦
        abqmAgentWeight .A (ℓ' i) (abqmNextOpinion p Δt_D s i) :=
      (measurable_abqmAgentWeight .A (ℓ' i)).comp hpi
    have hB : Measurable fun s : ABQMState N ↦
        abqmAgentWeight .B (ℓ' i) (abqmNextOpinion p Δt_D s i) :=
      (measurable_abqmAgentWeight .B (ℓ' i)).comp hpi
    intro t ht
    have hpre : (fun s : ABQMState N ↦
        abqmAgentWeight (s.2 i) (ℓ' i) (abqmNextOpinion p Δt_D s i)) ⁻¹' t =
        (({s : ABQMState N | s.2 i = .W} ∩
            (fun s ↦ abqmAgentWeight .W (ℓ' i) (abqmNextOpinion p Δt_D s i)) ⁻¹' t) ∪
          ({s : ABQMState N | s.2 i = .A} ∩
            (fun s ↦ abqmAgentWeight .A (ℓ' i) (abqmNextOpinion p Δt_D s i)) ⁻¹' t)) ∪
          ({s : ABQMState N | s.2 i = .B} ∩
            (fun s ↦ abqmAgentWeight .B (ℓ' i) (abqmNextOpinion p Δt_D s i)) ⁻¹' t) := by
      ext s
      cases hs : s.2 i <;> simp [hs]
    rw [hpre]
    have hm_coord : Measurable (fun s : ABQMState N ↦ s.2 i) :=
      (measurable_pi_apply i).comp measurable_snd
    refine (((hm_coord (measurableSet_singleton .W)).inter (hW ht)).union
      ((hm_coord (measurableSet_singleton .A)).inter (hA ht))).union
      ((hm_coord (measurableSet_singleton .B)).inter (hB ht))
  have hprod : ∀ t : Finset (Fin N),
      Measurable (fun s : ABQMState N ↦
        ∏ i ∈ t, abqmAgentWeight (s.2 i) (ℓ' i) (abqmNextOpinion p Δt_D s i)) := by
    intro t
    classical
    induction t using Finset.induction_on with
    | empty => simp [measurable_const]
    | @insert i t hi ih =>
      simp_rw [Finset.prod_insert hi]
      exact (hfactor i).mul ih
  exact hprod Finset.univ

end KernelDefs

/-! ### ABQM Markov Transition Kernel and Path-Space Measure -/

section MarkovKernel

variable {N : ℕ}

/-- Underlying measure map for `abqmKernel`. -/
noncomputable def abqmKernelFun (p : NODParams N) (Δt_D : ℝ) (s : ABQMState N) :
    Measure (ABQMState N) :=
  ∑ ℓ' : Fin N → QueueLoc,
    ENNReal.ofReal (abqmTransitionProb p Δt_D s ℓ') •
      Measure.dirac (abqmNextOpinion p Δt_D s, ℓ')

lemma measurable_abqmKernelFun (p : NODParams N) (Δt_D : ℝ) :
    Measurable (abqmKernelFun p Δt_D) := by
  refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
  have heval : (fun s : ABQMState N ↦ abqmKernelFun p Δt_D s A) =
      fun s : ABQMState N ↦ ∑ ℓ' : Fin N → QueueLoc,
        ENNReal.ofReal (abqmTransitionProb p Δt_D s ℓ') *
          A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (abqmNextOpinion p Δt_D s, ℓ') := by
    ext s
    simp [abqmKernelFun, hA, smul_eq_mul]
    rfl
  rw [heval]
  refine Finset.measurable_sum Finset.univ fun ℓ' _ ↦ Measurable.mul ?_ ?_
  · exact ENNReal.measurable_ofReal.comp (measurable_abqmTransitionProb p Δt_D ℓ')
  · exact (measurable_const.indicator hA).comp
      ((measurable_abqmNextOpinion p Δt_D).prodMk measurable_const)

/-- One-step homogeneous Markov transition kernel of the ABQM Markov chain, updating
$\boldsymbol{z}_{k+1} = \text{nodFlow}(\boldsymbol{z}_k,
\Delta Q_k, \Delta t_D)$ deterministically and drawing $\boldsymbol{\ell}_{k+1}$ from the
product of single-agent decision probabilities. -/
noncomputable def abqmKernel (p : NODParams N) (Δt_D : ℝ) : Kernel (ABQMState N) (ABQMState N) :=
  ⟨abqmKernelFun p Δt_D, measurable_abqmKernelFun p Δt_D⟩

theorem abqmKernel_apply (p : NODParams N) (Δt_D : ℝ) (s : ABQMState N) {A : Set (ABQMState N)}
    (hA : MeasurableSet A) :
    abqmKernel p Δt_D s A = ∑ ℓ' : Fin N → QueueLoc,
      let _ : DecidablePred (· ∈ A) := Classical.decPred _
      if (abqmNextOpinion p Δt_D s, ℓ') ∈ A then
        ENNReal.ofReal (abqmTransitionProb p Δt_D s ℓ') else 0 := by
  classical
  change abqmKernelFun p Δt_D s A = _
  simp [abqmKernelFun, hA, smul_eq_mul, Set.indicator_apply]

instance instIsMarkovKernelAbqmKernel (p : NODParams N) (Δt_D : ℝ) :
    IsMarkovKernel (abqmKernel p Δt_D) where
  isProbabilityMeasure s := by
    refine ⟨?_⟩
    rw [abqmKernel_apply p Δt_D s MeasurableSet.univ]
    simp only [Set.mem_univ, ↓reduceIte]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun ℓ' _ ↦ abqmTransitionProb_nonneg p Δt_D s ℓ'),
      sum_abqmTransitionProb, ENNReal.ofReal_one]

/-- Transition probability to update queue configuration to a target set $L \subseteq \{W, A, B\}^N$
of queue configurations in one step from `s`. -/
theorem abqmKernel_apply_snd_mem (p : NODParams N) (Δt_D : ℝ) (s : ABQMState N)
    (L : Set (Fin N → QueueLoc)) :
    abqmKernel p Δt_D s {s' | s'.2 ∈ L} =
      ∑ ℓ' : Fin N → QueueLoc,
        let _ : DecidablePred (· ∈ L) := Classical.decPred _
        if ℓ' ∈ L then ENNReal.ofReal (abqmTransitionProb p Δt_D s ℓ') else 0 := by
  classical
  have hL : MeasurableSet (L : Set (Fin N → QueueLoc)) := MeasurableSet.of_discrete
  have hmeas : MeasurableSet {s' : ABQMState N | s'.2 ∈ L} := measurable_snd hL
  rw [abqmKernel_apply p Δt_D s hmeas]
  refine Finset.sum_congr rfl fun ℓ' _ ↦ ?_
  change (if (abqmNextOpinion p Δt_D s, ℓ').2 ∈ L then
      ENNReal.ofReal (abqmTransitionProb p Δt_D s ℓ') else 0) =
    if ℓ' ∈ L then ENNReal.ofReal (abqmTransitionProb p Δt_D s ℓ') else 0
  rfl

/-- Exact one-step probability mass of jumping to queue profile $\boldsymbol{\ell}'$. -/
theorem abqmKernel_apply_snd_eq (p : NODParams N) (Δt_D : ℝ) (s : ABQMState N)
    (ℓ' : Fin N → QueueLoc) :
    abqmKernel p Δt_D s {s' | s'.2 = ℓ'} = ENNReal.ofReal (abqmTransitionProb p Δt_D s ℓ') := by
  have heq : {s' : ABQMState N | s'.2 = ℓ'} = {s' : ABQMState N | s'.2 ∈ ({ℓ'} : Set _)} := by
    ext s'; simp
  rw [heq, abqmKernel_apply_snd_mem p Δt_D s {ℓ'}]
  simp

/-- Real-valued one-step transition probability to a measurable finite set $L$ of queue profiles. -/
theorem abqmKernel_real_apply_snd_mem (p : NODParams N) (Δt_D : ℝ) (s : ABQMState N)
    (L : Finset (Fin N → QueueLoc)) :
    (abqmKernel p Δt_D s).real {s' | s'.2 ∈ L} =
      ∑ ℓ' ∈ L, abqmTransitionProb p Δt_D s ℓ' := by
  have heq : {s' : ABQMState N | s'.2 ∈ L} =
      {s' : ABQMState N | s'.2 ∈ (L : Set (Fin N → QueueLoc))} := rfl
  rw [Measure.real, heq, abqmKernel_apply_snd_mem p Δt_D s (L : Set (Fin N → QueueLoc)),
    ENNReal.toReal_sum (fun _ _ ↦ by split_ifs <;> simp)]
  have hsum : (∑ ℓ' : Fin N → QueueLoc,
      (let _ : DecidablePred (· ∈ (L : Set (Fin N → QueueLoc))) := Classical.decPred _
       if ℓ' ∈ (L : Set (Fin N → QueueLoc)) then
        ENNReal.ofReal (abqmTransitionProb p Δt_D s ℓ') else 0).toReal) =
      ∑ ℓ' : Fin N → QueueLoc, if ℓ' ∈ L then abqmTransitionProb p Δt_D s ℓ' else 0 := by
    refine Finset.sum_congr rfl fun ℓ' _ ↦ ?_
    by_cases h : ℓ' ∈ L <;>
      simp [h, ENNReal.toReal_ofReal (abqmTransitionProb_nonneg p Δt_D s ℓ')]
  rw [hsum, ← Finset.sum_filter (p := fun ℓ' ↦ ℓ' ∈ L)]
  congr 1
  ext ℓ'
  simp

/-- Path-space probability measure of the ABQM Markov chain started at state $s_0 \in
\mathrm{ABQMState}\,N$. -/
noncomputable def abqmChainLaw (p : NODParams N) (Δt_D : ℝ) (s₀ : ABQMState N) :
    Measure (ℕ → ABQMState N) :=
  TauCeti.Probability.markovChainLaw (Measure.dirac s₀) (abqmKernel p Δt_D)

theorem abqmChainLaw_def (p : NODParams N) (Δt_D : ℝ) (s₀ : ABQMState N) :
    abqmChainLaw p Δt_D s₀ =
      TauCeti.Probability.markovChainLaw (Measure.dirac s₀) (abqmKernel p Δt_D) := rfl

instance instIsProbabilityMeasureAbqmChainLaw (p : NODParams N) (Δt_D : ℝ) (s₀ : ABQMState N) :
    IsProbabilityMeasure (abqmChainLaw p Δt_D s₀) := by
  rw [abqmChainLaw_def]
  infer_instance

/-- One-step forward invariance of `abqmOpinionBox N`: if $s \in [-1, 1]^N \times \{W, A, B\}^N$,
$\lambda_i \ge 1$, and $\Delta t_D \ge 0$, then the ABQM kernel jumps into `abqmOpinionBox N`
with probability $1$. -/
theorem abqmKernel_opinionBox_eq_one (p : NODParams N) (Δt_D : ℝ)
    (hlam : ∀ i, 1 ≤ p.damping i) (hΔt : 0 ≤ Δt_D)
    {s : ABQMState N} (hs : s ∈ abqmOpinionBox N) :
    abqmKernel p Δt_D s (abqmOpinionBox N) = 1 := by
  rw [abqmKernel_apply p Δt_D s (measurableSet_abqmOpinionBox N)]
  have hbox : ∀ ℓ' : Fin N → QueueLoc, (abqmNextOpinion p Δt_D s, ℓ') ∈ abqmOpinionBox N :=
    fun ℓ' i ↦ abs_nodFlow_le_one p (queueImbalance s.2 : ℝ) hlam hs hΔt i
  simp only [hbox, ↓reduceIte]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun ℓ' _ ↦ abqmTransitionProb_nonneg p Δt_D s ℓ'),
    sum_abqmTransitionProb, ENNReal.ofReal_one]

/-- Along almost every sample path of the ABQM Markov chain started in $[-1, 1]^N$ with
$\lambda_i \ge 1$ and $\Delta t_D \ge 0$, every iterate $\boldsymbol{z}_k$ remains in $[-1, 1]^N$.
-/
theorem markovChainLaw_ae_mem_opinionBox (p : NODParams N) (Δt_D : ℝ)
    (hlam : ∀ i, 1 ≤ p.damping i) (hΔt : 0 ≤ Δt_D)
    {s₀ : ABQMState N} (hs₀ : s₀ ∈ abqmOpinionBox N) :
    ∀ᵐ ω ∂(abqmChainLaw p Δt_D s₀), ∀ k : ℕ, ω k ∈ abqmOpinionBox N := by
  rw [ae_all_iff]
  intro k
  have hSk : ((abqmKernel p Δt_D ^ k : Kernel (ABQMState N) (ABQMState N)) ∘ₘ Measure.dirac s₀)
      (abqmOpinionBox N) = 1 := by
    induction k with
    | zero =>
      rw [pow_zero, Kernel.one_def, Measure.id_comp,
        Measure.dirac_apply' s₀ (measurableSet_abqmOpinionBox N), Set.indicator_of_mem hs₀]
      rfl
    | succ k ih =>
      rw [add_comm, Kernel.pow_add, pow_one, ← Measure.comp_assoc,
        Measure.bind_apply (measurableSet_abqmOpinionBox N) (abqmKernel p Δt_D).aemeasurable]
      have hprob : IsProbabilityMeasure
          ((abqmKernel p Δt_D ^ k : Kernel (ABQMState N) (ABQMState N)) ∘ₘ Measure.dirac s₀) :=
        inferInstance
      have hnull :
          ((abqmKernel p Δt_D ^ k : Kernel (ABQMState N) (ABQMState N)) ∘ₘ Measure.dirac s₀)
            (abqmOpinionBox N)ᶜ = 0 := by
        rw [measure_compl (measurableSet_abqmOpinionBox N) (measure_ne_top _ _), ih,
          measure_univ, tsub_self]
      have hae : ∀ᵐ s ∂((abqmKernel p Δt_D ^ k : Kernel (ABQMState N) (ABQMState N)) ∘ₘ
          Measure.dirac s₀),
          abqmKernel p Δt_D s (abqmOpinionBox N) = 1 := by
        rw [ae_iff]
        have hsub : {a : ABQMState N | ¬ abqmKernel p Δt_D a (abqmOpinionBox N) = 1} ⊆
            (abqmOpinionBox N)ᶜ :=
          fun a ha hmem ↦ ha (abqmKernel_opinionBox_eq_one p Δt_D hlam hΔt hmem)
        exact measure_mono_null hsub hnull
      calc ∫⁻ s, abqmKernel p Δt_D s (abqmOpinionBox N)
              ∂((abqmKernel p Δt_D ^ k : Kernel (ABQMState N) (ABQMState N)) ∘ₘ Measure.dirac s₀)
          = ∫⁻ _, (1 : ℝ≥0∞)
              ∂((abqmKernel p Δt_D ^ k : Kernel (ABQMState N) (ABQMState N)) ∘ₘ Measure.dirac s₀) :=
            lintegral_congr_ae hae
        _ = 1 := by simp
  have hmap : abqmChainLaw p Δt_D s₀ ((fun ω : ℕ → ABQMState N ↦ ω k) ⁻¹' abqmOpinionBox N) =
      1 := by
    change TauCeti.Probability.markovChainLaw (Measure.dirac s₀) (abqmKernel p Δt_D)
      ((fun ω : ℕ → ABQMState N ↦ ω k) ⁻¹' abqmOpinionBox N) = 1
    rw [← Measure.map_apply (measurable_pi_apply k) (measurableSet_abqmOpinionBox N),
      Measure.markovChainLaw_map_eval]
    exact hSk
  rw [ae_iff]
  have hpre_eq : {ω : ℕ → ABQMState N | ¬ ω k ∈ abqmOpinionBox N} =
      ((fun ω : ℕ → ABQMState N ↦ ω k) ⁻¹' abqmOpinionBox N)ᶜ := rfl
  rw [hpre_eq, measure_compl
      ((measurableSet_abqmOpinionBox N).preimage (measurable_pi_apply k)) (measure_ne_top _ _),
    hmap, measure_univ, tsub_self]

/-- In any single step of `abqmKernel`, no agent can enter the waiting pool $W$: every target state
$\boldsymbol{\ell}'$ where some agent previously outside $W$ moves to $W$ has transition weight $0$.
Hence $n_W^{k+1} \le n_W^k$ holds almost surely. -/
theorem abqmKernel_countW_nonincreasing (p : NODParams N) (Δt_D : ℝ) (s : ABQMState N) :
    abqmKernel p Δt_D s {s' | countW s'.2 ≤ countW s.2} = 1 := by
  have hm_gt : MeasurableSet {s' : ABQMState N | countW s.2 < countW s'.2} :=
    measurable_snd (MeasurableSet.of_discrete (s := {ℓ : Fin N → QueueLoc | countW s.2 < countW ℓ}))
  have hprob : abqmKernel p Δt_D s Set.univ = 1 := measure_univ
  have hzero : abqmKernel p Δt_D s {s' | countW s.2 < countW s'.2} = 0 := by
    rw [abqmKernel_apply p Δt_D s hm_gt]
    refine Finset.sum_eq_zero fun ℓ' _ ↦ ?_
    split_ifs with hgt
    · have hnot_sub : ¬ (Finset.univ.filter fun i ↦ ℓ' i = .W) ⊆
          Finset.univ.filter fun i ↦ s.2 i = .W := fun hsub ↦ by
        have hle := Finset.card_le_card hsub
        simp only [countW_def, Set.mem_ofPred_eq] at hgt hle
        exact (not_le.mpr hgt) hle
      rw [Finset.not_subset] at hnot_sub
      obtain ⟨i₀, hi₀_ℓ', hi₀_s⟩ := hnot_sub
      have hℓ'i₀ : ℓ' i₀ = .W := (Finset.mem_filter.mp hi₀_ℓ').2
      have hsi₀ : s.2 i₀ ≠ .W := fun hW ↦ hi₀_s (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hW⟩)
      have hzero_wt : abqmAgentWeight (s.2 i₀) (ℓ' i₀) (abqmNextOpinion p Δt_D s i₀) = 0 := by
        cases hcase : s.2 i₀
        · exact absurd hcase hsi₀
        · simp [hℓ'i₀]
        · simp [hℓ'i₀]
      have hprob0 : abqmTransitionProb p Δt_D s ℓ' = 0 := by
        rw [abqmTransitionProb_def]
        exact Finset.prod_eq_zero (Finset.mem_univ i₀) hzero_wt
      rw [hprob0, ENNReal.ofReal_zero]
    · rfl
  have hcompl : {s' : ABQMState N | countW s'.2 ≤ countW s.2} =
      ({s' : ABQMState N | countW s.2 < countW s'.2}ᶜ) := by
    ext s'; simp [not_lt]
  rw [hcompl, measure_compl hm_gt (measure_ne_top _ _), hzero, hprob, tsub_zero]

/-- One-step expectation identity for any real observable $f$ on queue locations under
`abqmKernel`: integrating $f(s'.2)$ against `abqmKernel p Δt_D s` gives the finite weighted sum
$\sum_{\boldsymbol{\ell}'} P(s \to \boldsymbol{\ell}') f(\boldsymbol{\ell}')$. -/
theorem integral_abqmKernel_snd (p : NODParams N) (Δt_D : ℝ) (s : ABQMState N)
    (f : (Fin N → QueueLoc) → ℝ) :
    ∫ s', f s'.2 ∂(abqmKernel p Δt_D s) =
      ∑ ℓ' : Fin N → QueueLoc, abqmTransitionProb p Δt_D s ℓ' * f ℓ' := by
  have heval : abqmKernel p Δt_D s = abqmKernelFun p Δt_D s := rfl
  have hf_meas : StronglyMeasurable (fun s' : ABQMState N ↦ f s'.2) :=
    ((measurable_of_countable f).comp measurable_snd).stronglyMeasurable
  rw [heval, abqmKernelFun, integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun ℓ' _ ↦ ?_
    rw [integral_smul_measure, ENNReal.toReal_ofReal (abqmTransitionProb_nonneg p Δt_D s ℓ'),
      integral_dirac' _ _ hf_meas, smul_eq_mul]
  · intro ℓ' _
    refine Integrable.smul_measure ?_ (by simp)
    exact integrable_dirac (by exact eNorm_lt_top)

/-- Coordinatewise waiting-pool indicator sum identity: the expected change in $n_W$ in one step
from state $s$ equals $-\sum_{i \in W(s)} \min(1, |z'_i|)$. -/
theorem integral_abqmKernel_countW_sub (p : NODParams N) (Δt_D : ℝ) (s : ABQMState N) :
    ∫ s', ((countW s'.2 : ℝ) - (countW s.2 : ℝ)) ∂(abqmKernel p Δt_D s) =
      -∑ i ∈ Finset.univ.filter (fun j ↦ s.2 j = .W),
        clampProb (abqmNextOpinion p Δt_D s i) := by
  have hsub : ∫ s', ((countW s'.2 : ℝ) - (countW s.2 : ℝ)) ∂(abqmKernel p Δt_D s) =
      (∫ s', (countW s'.2 : ℝ) ∂(abqmKernel p Δt_D s)) - (countW s.2 : ℝ) := by
    have h1 : Integrable (fun s' : ABQMState N ↦ (countW s'.2 : ℝ)) (abqmKernel p Δt_D s) := by
      refine Integrable.of_bound
        ((measurable_of_countable (fun ℓ : Fin N → QueueLoc ↦ (countW ℓ : ℝ))).comp
          measurable_snd).aestronglyMeasurable (N : ℝ) (ae_of_all _ fun s' ↦ ?_)
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast countW_le s'.2
    rw [integral_sub h1 (integrable_const _), integral_const, smul_eq_mul,
      show (abqmKernel p Δt_D s).real Set.univ = 1 by
        simp [Measure.real, measure_univ], one_mul]
  rw [hsub, integral_abqmKernel_snd p Δt_D s (fun ℓ' ↦ (countW ℓ' : ℝ))]
  have hcount : ∀ ℓ' : Fin N → QueueLoc,
      (countW ℓ' : ℝ) = ∑ i : Fin N, if ℓ' i = .W then (1 : ℝ) else 0 := fun ℓ' ↦ by
    rw [countW_def, Finset.sum_boole]
  have hrew : (∑ ℓ' : Fin N → QueueLoc, abqmTransitionProb p Δt_D s ℓ' * (countW ℓ' : ℝ)) =
      ∑ i : Fin N, ∑ ℓ' : Fin N → QueueLoc,
        abqmTransitionProb p Δt_D s ℓ' * (if ℓ' i = .W then (1 : ℝ) else 0) := by
    calc
      (∑ ℓ' : Fin N → QueueLoc, abqmTransitionProb p Δt_D s ℓ' * (countW ℓ' : ℝ))
        = ∑ ℓ' : Fin N → QueueLoc,
            abqmTransitionProb p Δt_D s ℓ' * ∑ i : Fin N, if ℓ' i = .W then (1 : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun ℓ' _ ↦ ?_
          rw [hcount ℓ']
      _ = ∑ ℓ' : Fin N → QueueLoc, ∑ i : Fin N,
            abqmTransitionProb p Δt_D s ℓ' * if ℓ' i = .W then (1 : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun ℓ' _ ↦ Finset.mul_sum _ _ _
      _ = ∑ i : Fin N, ∑ ℓ' : Fin N → QueueLoc,
            abqmTransitionProb p Δt_D s ℓ' * if ℓ' i = .W then (1 : ℝ) else 0 := Finset.sum_comm
  rw [hrew]
  have hagent : ∀ i : Fin N,
      (∑ ℓ' : Fin N → QueueLoc,
        abqmTransitionProb p Δt_D s ℓ' * if ℓ' i = .W then (1 : ℝ) else 0) =
        abqmAgentWeight (s.2 i) .W (abqmNextOpinion p Δt_D s i) := by
    intro i
    let f : Fin N → QueueLoc → ℝ :=
      fun j q ↦ abqmAgentWeight (s.2 j) q (abqmNextOpinion p Δt_D s j)
    let w : Fin N → QueueLoc → ℝ :=
      fun j q ↦ if j = i then (if q = .W then f j q else 0) else f j q
    have hprod_eq : ∀ ℓ' : Fin N → QueueLoc,
        abqmTransitionProb p Δt_D s ℓ' * (if ℓ' i = .W then (1 : ℝ) else 0) =
          ∏ j : Fin N, w j (ℓ' j) := by
      intro ℓ'
      rw [abqmTransitionProb_def]
      change (∏ j : Fin N, f j (ℓ' j)) * (if ℓ' i = .W then (1 : ℝ) else 0) =
        ∏ j : Fin N, w j (ℓ' j)
      rw [← Finset.prod_erase_mul Finset.univ (fun j ↦ f j (ℓ' j)) (Finset.mem_univ i),
        ← Finset.prod_erase_mul Finset.univ (fun j ↦ w j (ℓ' j)) (Finset.mem_univ i)]
      have herase : ∏ j ∈ Finset.univ.erase i, w j (ℓ' j) =
          ∏ j ∈ Finset.univ.erase i, f j (ℓ' j) :=
        Finset.prod_congr rfl fun j hj ↦ by
          have hji : j ≠ i := (Finset.mem_erase.mp hj).1
          simp [w, hji]
      rw [herase]
      by_cases hi : ℓ' i = .W
      · simp [w, hi]
      · simp [w, hi]
    have hsum_eq : (∑ ℓ' : Fin N → QueueLoc,
        abqmTransitionProb p Δt_D s ℓ' * if ℓ' i = .W then (1 : ℝ) else 0) =
        ∑ ℓ' : Fin N → QueueLoc, ∏ j : Fin N, w j (ℓ' j) :=
      Finset.sum_congr rfl fun ℓ' _ ↦ hprod_eq ℓ'
    rw [hsum_eq, ← Fintype.prod_sum w]
    rw [← Finset.prod_erase_mul Finset.univ (fun j ↦ ∑ q : QueueLoc, w j q) (Finset.mem_univ i)]
    have hother : ∏ j ∈ Finset.univ.erase i, (∑ q : QueueLoc, w j q) = 1 := by
      refine Finset.prod_eq_one fun j hj ↦ ?_
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      simp [w, hji, f]
    rw [hother, one_mul]
    have huniv : (Finset.univ : Finset QueueLoc) = {.W, .A, .B} := by decide
    have hWA : (QueueLoc.W : QueueLoc) ∉ ({QueueLoc.A, QueueLoc.B} : Finset QueueLoc) := by decide
    have hAB : (QueueLoc.A : QueueLoc) ∉ ({QueueLoc.B} : Finset QueueLoc) := by decide
    simp only [w, ↓reduceIte]
    rw [huniv, Finset.sum_insert hWA, Finset.sum_insert hAB, Finset.sum_singleton]
    simp [f]
  simp_rw [hagent]
  have hsplit : ∑ i : Fin N, abqmAgentWeight (s.2 i) .W (abqmNextOpinion p Δt_D s i) =
      ∑ i ∈ Finset.univ.filter (fun j ↦ s.2 j = .W),
        (1 - clampProb (abqmNextOpinion p Δt_D s i)) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ s.2 j = .W)]
    have hzero : ∑ i ∈ Finset.univ.filter (fun j ↦ ¬ s.2 j = .W),
        abqmAgentWeight (s.2 i) .W (abqmNextOpinion p Δt_D s i) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hnot : s.2 i ≠ .W := (Finset.mem_filter.mp hi).2
      cases hs : s.2 i
      · exact absurd hs hnot
      · rfl
      · rfl
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hW : s.2 i = .W := (Finset.mem_filter.mp hi).2
    rw [hW, abqmAgentWeight_W_W]
    split_ifs with hz
    · simp [hz, clampProb_def]
    · rfl
  rw [hsplit, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcard : ((Finset.univ.filter (fun j ↦ s.2 j = .W)).card : ℝ) = (countW s.2 : ℝ) := by
    rw [countW_def]
  rw [hcard]
  ring

end MarkovKernel

end Papers.arxiv_2603_27972
