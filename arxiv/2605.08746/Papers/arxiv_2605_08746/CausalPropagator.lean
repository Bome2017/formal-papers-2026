module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Hazelden, Laura Driscoll, Eli
   Shlizerman, Eric Shea-Brown, "The Global Empirical NTK: Self-Referential Bias and
   Dimensionality of Gradient Descent Learning", arXiv:2605.08746 (v2),
   https://arxiv.org/abs/2605.08746. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_08746.Recurrent

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.Gradient

/-!
# Recurrent Causal Propagator and Expanded Backpropagation-Through-Time $\mathrm{NTK}_S$

This module formalizes the causal Green's operator, unconditional state-Jacobian invertibility,
and expanded Backpropagation-Through-Time (BPTT) $\mathrm{NTK}_S$ state-perturbation formula for
discrete recurrent global-state models in `arXiv:2605.08746v2` under standard Lean axioms:

1. **Causal State-Transition and Perturbed Trajectory Flow**: We define `stepStateJacobian`
   ($J_j(t)$), `stateTransition` ($\Phi_j(t, s)$), and `flowFrom`, proving
   $\Phi_j(t, s) = D_{h_j(s)} h_j(t)$ along any recurrent trajectory
   $\mathcal{F}_{\mathrm{rec}}(h, x, \theta) = 0$.
2. **Causal Green's Operator and Invertibility of $D_h \mathcal{F}_{\mathrm{rec}}$**: We define
   `causalPropagator` ($(\mathcal{P}_{\mathrm{causal}} q)_j(t) = \sum_{s \le t} \Phi_j(t, s)
   q_j(s)$), compute its backward adjoint $(\mathcal{P}_{\mathrm{causal}}^* e)_j(t_1) =
   \sum_{t_2 \ge t_1} \Phi_j(t_2, t_1)^* e_j(t_2)$, prove $D_h \mathcal{F}_{\mathrm{rec}} =
   I - D_h f \circ T_\downarrow$ is unconditionally invertible for every $C^1$ step map, and
   identify `propagator (recurrentConstraint fStep)` with `causalPropagator`.
3. **Recurrent Parameter Kernel, Expanded BPTT $\mathrm{NTK}_S$, and Non-Degenerate Witness**:
   We prove $\mathcal{K}_{\mathrm{rec}} = (D_\theta f)(D_\theta f)^*$, derive the nested BPTT sum
   for $\delta h = -\mathrm{NTK}_S(\mathrm{err}(h))$, and verify joint hypothesis satisfiability
   and causal perturbation accumulation across $t = 0, 1$ on a concrete linear recurrence.

## Main declarations

- `Papers.arxiv_2605_08746.uncurriedStep`, `Papers.arxiv_2605_08746.stepStateJacobian`,
  `Papers.arxiv_2605_08746.stepParamJacobian`, `Papers.arxiv_2605_08746.stateTransition`,
  `Papers.arxiv_2605_08746.flowFrom`,
  `Papers.arxiv_2605_08746.fderiv_flowFrom_eq_stateTransition`.
- `Papers.arxiv_2605_08746.causalPropagator`,
  `Papers.arxiv_2605_08746.adjoint_causalPropagator_apply`,
  `Papers.arxiv_2605_08746.stateJacobian_recurrentConstraint`,
  `Papers.arxiv_2605_08746.isInvertible_stateJacobian_recurrentConstraint`,
  `Papers.arxiv_2605_08746.propagator_recurrentConstraint_eq_causalPropagator`,
  `Papers.arxiv_2605_08746.adjoint_propagator_recurrentConstraint_apply`.
- `Papers.arxiv_2605_08746.paramKernel_recurrentConstraint`,
  `Papers.arxiv_2605_08746.neg_globalNTK_recurrentConstraint_apply`,
  `Papers.arxiv_2605_08746.firstOrderStateStep_recurrentConstraint_apply`,
  `Papers.arxiv_2605_08746.linearRecurrence_bptt_perturbation_fin_two`.

## Source correspondence

Corresponds to `main_cam_ready.tex` (`arXiv:2605.08746v2`),
Section 3.2.1 (Corollary 1):
`stateJacobian_recurrentConstraint`, `paramKernel_recurrentConstraint`, `stateTransition`,
`fderiv_flowFrom_eq_stateTransition`, `causalPropagator`,
`isInvertible_stateJacobian_recurrentConstraint`,
`propagator_recurrentConstraint_eq_causalPropagator`, `propagator_recurrentConstraint_apply`,
`adjoint_propagator_recurrentConstraint_apply`, `neg_globalNTK_recurrentConstraint_apply`,
`firstOrderStateStep_recurrentConstraint_apply`, `linearRecurrence_bptt_perturbation_fin_two`.
-/

@[expose] public section

namespace Papers.arxiv_2605_08746

open InnerProductSpace WithLp
open scoped BigOperators ContDiff RealInnerProductSpace

/-! ### 1. Causal State-Transition, Green's Propagator, and Expanded BPTT Sum -/

section CausalPropagatorAndBPTT

variable {n_x n_t n_h n_in : ℕ} {P : Type*}

/-- Uncurried triple map $(z, u, \theta) \mapsto f_{\mathrm{step}}(z, u, \theta)$ used to express
joint $C^1$ regularity of a one-step recurrent transition. -/
def uncurriedStep
    (fStep : EuclideanSpace ℝ (Fin n_h) → EuclideanSpace ℝ (Fin n_in) → P →
      EuclideanSpace ℝ (Fin n_h))
    (p : EuclideanSpace ℝ (Fin n_h) × EuclideanSpace ℝ (Fin n_in) × P) :
    EuclideanSpace ℝ (Fin n_h) :=
  fStep p.1 p.2.1 p.2.2

theorem uncurriedStep_def
    (fStep : EuclideanSpace ℝ (Fin n_h) → EuclideanSpace ℝ (Fin n_in) → P →
      EuclideanSpace ℝ (Fin n_h))
    (p : EuclideanSpace ℝ (Fin n_h) × EuclideanSpace ℝ (Fin n_in) × P) :
    uncurriedStep fStep p = fStep p.1 p.2.1 p.2.2 := rfl

@[simp, grind =]
theorem uncurriedStep_apply
    (fStep : EuclideanSpace ℝ (Fin n_h) → EuclideanSpace ℝ (Fin n_in) → P →
      EuclideanSpace ℝ (Fin n_h))
    (z : EuclideanSpace ℝ (Fin n_h)) (u : EuclideanSpace ℝ (Fin n_in)) (θ : P) :
    uncurriedStep fStep (z, u, θ) = fStep z u θ := rfl

/-- One-step state Jacobian
$J_j(t) := D_1 f_{\mathrm{step}}((T_\downarrow h)_j(t), x_j(t), \theta)$ at task $j$ and step
$t$. -/
noncomputable def stepStateJacobian
    (fStep : EuclideanSpace ℝ (Fin n_h) → EuclideanSpace ℝ (Fin n_in) → P →
      EuclideanSpace ℝ (Fin n_h))
    (h : RecurrentSpace n_x n_t n_h) (x : RecurrentSpace n_x n_t n_in) (θ : P)
    (j : Fin n_x) (t : Fin n_t) : EuclideanSpace ℝ (Fin n_h) →L[ℝ] EuclideanSpace ℝ (Fin n_h) :=
  fderiv ℝ (fun z ↦ fStep z (x j t) θ) (timeShiftDown n_x n_t n_h h j t)

theorem stepStateJacobian_def
    (fStep : EuclideanSpace ℝ (Fin n_h) → EuclideanSpace ℝ (Fin n_in) → P →
      EuclideanSpace ℝ (Fin n_h))
    (h : RecurrentSpace n_x n_t n_h) (x : RecurrentSpace n_x n_t n_in) (θ : P)
    (j : Fin n_x) (t : Fin n_t) :
    stepStateJacobian fStep h x θ j t =
      fderiv ℝ (fun z ↦ fStep z (x j t) θ) (timeShiftDown n_x n_t n_h h j t) := rfl

/-- Causal state-transition operator $\Phi_j(t, s)$ on task $j$ from step $s$ to step $t$:
equal to $0$ for $t < s$, the identity for $t = s$, and
$J_j(t) \circ \Phi_j(t - 1, s)$ for $s < t$. -/
noncomputable def stateTransition
    (fStep : EuclideanSpace ℝ (Fin n_h) → EuclideanSpace ℝ (Fin n_in) → P →
      EuclideanSpace ℝ (Fin n_h))
    (h : RecurrentSpace n_x n_t n_h) (x : RecurrentSpace n_x n_t n_in) (θ : P)
    (j : Fin n_x) (t s : Fin n_t) : EuclideanSpace ℝ (Fin n_h) →L[ℝ] EuclideanSpace ℝ (Fin n_h) :=
  Nat.rec
    (motive := fun k ↦ k < n_t → EuclideanSpace ℝ (Fin n_h) →L[ℝ] EuclideanSpace ℝ (Fin n_h))
    (fun _ ↦ if s.val = 0 then ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n_h)) else 0)
    (fun k rec hk ↦
      if k + 1 < s.val then 0
      else if k + 1 = s.val then ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n_h))
      else (stepStateJacobian fStep h x θ j ⟨k + 1, hk⟩).comp (rec (Nat.lt_of_succ_lt hk)))
    t.val t.isLt

@[simp, grind =]
theorem stateTransition_of_lt
    (fStep : EuclideanSpace ℝ (Fin n_h) → EuclideanSpace ℝ (Fin n_in) → P →
      EuclideanSpace ℝ (Fin n_h))
    (h : RecurrentSpace n_x n_t n_h) (x : RecurrentSpace n_x n_t n_in) (θ : P)
    (j : Fin n_x) {t s : Fin n_t} (hts : t < s) :
    stateTransition fStep h x θ j t s = 0 := by
  rcases t with ⟨tVal, ht⟩
  cases tVal with
  | zero => simp [stateTransition, Nat.ne_of_gt hts]
  | succ k =>
    have hlt : k + 1 < s.val := hts
    simp [stateTransition, hlt]

@[simp, grind =]
theorem stateTransition_self
    (fStep : EuclideanSpace ℝ (Fin n_h) → EuclideanSpace ℝ (Fin n_in) → P →
      EuclideanSpace ℝ (Fin n_h))
    (h : RecurrentSpace n_x n_t n_h) (x : RecurrentSpace n_x n_t n_in) (θ : P)
    (j : Fin n_x) (t : Fin n_t) :
    stateTransition fStep h x θ j t t =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n_h)) := by
  rcases t with ⟨tVal, ht⟩
  cases tVal <;> simp [stateTransition]

/-- Forward recurrence of `stateTransition` for $s < t$:
$\Phi_j(t, s) = J_j(t) \circ \Phi_j(t - 1, s)$. -/
theorem stateTransition_of_gt
    (fStep : EuclideanSpace ℝ (Fin n_h) → EuclideanSpace ℝ (Fin n_in) → P →
      EuclideanSpace ℝ (Fin n_h))
    (h : RecurrentSpace n_x n_t n_h) (x : RecurrentSpace n_x n_t n_in) (θ : P)
    (j : Fin n_x) {t s : Fin n_t} (hst : s < t) :
    stateTransition fStep h x θ j t s =
      (stepStateJacobian fStep h x θ j t).comp
        (stateTransition fStep h x θ j ⟨t.val - 1, by omega⟩ s) := by
  rcases t with ⟨tVal, ht⟩
  cases tVal with
  | zero => exact False.elim (Nat.not_lt_zero s.val hst)
  | succ k =>
    have hst' : s.val < k + 1 := hst
    have hnotlt : ¬ k + 1 < s.val := by omega
    have hne : k + 1 ≠ s.val := by omega
    simp only [stateTransition, hnotlt, hne, ↓reduceIte]
    rfl

/-- Perturbed single-task trajectory obtained by clamping state $h_j(s) := z$ at step $s$ and
evolving forward for $t > s$ according to $f_{\mathrm{step}}(\cdot, x_j(t), \theta)$. -/
def flowFrom
    (fStep : EuclideanSpace ℝ (Fin n_h) → EuclideanSpace ℝ (Fin n_in) → P →
      EuclideanSpace ℝ (Fin n_h))
    (h : RecurrentSpace n_x n_t n_h) (x : RecurrentSpace n_x n_t n_in) (θ : P)
    (j : Fin n_x) (s : Fin n_t) (z : EuclideanSpace ℝ (Fin n_h)) (t : Fin n_t) :
    EuclideanSpace ℝ (Fin n_h) :=
  Nat.rec
    (motive := fun k ↦ k < n_t → EuclideanSpace ℝ (Fin n_h))
    (fun hk ↦ if s.val = 0 then z else h j ⟨0, hk⟩)
    (fun k rec hk ↦
      if k + 1 < s.val then h j ⟨k + 1, hk⟩
      else if k + 1 = s.val then z
      else fStep (rec (Nat.lt_of_succ_lt hk)) (x j ⟨k + 1, hk⟩) θ)
    t.val t.isLt

@[simp, grind =]
theorem flowFrom_of_lt
    (fStep : EuclideanSpace ℝ (Fin n_h) → EuclideanSpace ℝ (Fin n_in) → P →
      EuclideanSpace ℝ (Fin n_h))
    (h : RecurrentSpace n_x n_t n_h) (x : RecurrentSpace n_x n_t n_in) (θ : P)
    (j : Fin n_x) {s t : Fin n_t} (hts : t < s) (z : EuclideanSpace ℝ (Fin n_h)) :
    flowFrom fStep h x θ j s z t = h j t := by
  rcases t with ⟨tVal, ht⟩
  cases tVal with
  | zero => simp [flowFrom, Nat.ne_of_gt hts]
  | succ k =>
    have hlt : k + 1 < s.val := hts
    simp [flowFrom, hlt]

@[simp, grind =]
theorem flowFrom_self
    (fStep : EuclideanSpace ℝ (Fin n_h) → EuclideanSpace ℝ (Fin n_in) → P →
      EuclideanSpace ℝ (Fin n_h))
    (h : RecurrentSpace n_x n_t n_h) (x : RecurrentSpace n_x n_t n_in) (θ : P)
    (j : Fin n_x) (s : Fin n_t) (z : EuclideanSpace ℝ (Fin n_h)) :
    flowFrom fStep h x θ j s z s = z := by
  rcases s with ⟨sVal, hs⟩
  cases sVal <;> simp [flowFrom]

theorem flowFrom_of_gt
    (fStep : EuclideanSpace ℝ (Fin n_h) → EuclideanSpace ℝ (Fin n_in) → P →
      EuclideanSpace ℝ (Fin n_h))
    (h : RecurrentSpace n_x n_t n_h) (x : RecurrentSpace n_x n_t n_in) (θ : P)
    (j : Fin n_x) {s t : Fin n_t} (hst : s < t) (z : EuclideanSpace ℝ (Fin n_h)) :
    flowFrom fStep h x θ j s z t =
      fStep (flowFrom fStep h x θ j s z ⟨t.val - 1, by omega⟩) (x j t) θ := by
  rcases t with ⟨tVal, ht⟩
  cases tVal with
  | zero => exact False.elim (Nat.not_lt_zero s.val hst)
  | succ k =>
    have hst' : s.val < k + 1 := hst
    have hnotlt : ¬ k + 1 < s.val := by omega
    have hne : k + 1 ≠ s.val := by omega
    simp only [flowFrom, hnotlt, hne, ↓reduceIte]
    rfl

/-- Along a recurrent trajectory $\mathcal{F}_{\mathrm{rec}}(h, x, \theta) = 0$, clamping
$h_j(s)$ to its own value $h_j(s)$ reproduces $h_j(t)$ for all $t$. -/
theorem flowFrom_apply_self_of_recurrentConstraint_eq_zero
    {fStep : EuclideanSpace ℝ (Fin n_h) → EuclideanSpace ℝ (Fin n_in) → P →
      EuclideanSpace ℝ (Fin n_h)}
    {h : RecurrentSpace n_x n_t n_h} {x : RecurrentSpace n_x n_t n_in} {θ : P}
    (hSol : recurrentConstraint fStep h x θ = 0) (j : Fin n_x) (s t : Fin n_t) :
    flowFrom fStep h x θ j s (h j s) t = h j t := by
  rcases (recurrentConstraint_eq_zero_iff fStep h x θ).mp hSol with ⟨_, hSucc⟩
  rcases t with ⟨tVal, ht⟩
  induction tVal with
  | zero =>
    rcases eq_or_lt_of_le (Nat.zero_le s.val) with hs0 | hspos
    · rw [show (⟨0, ht⟩ : Fin n_t) = s from Fin.ext hs0, flowFrom_self]
    · exact flowFrom_of_lt fStep h x θ j hspos (h j s)
  | succ k ih =>
    rcases lt_trichotomy (k + 1) s.val with hlt | heq | hgt
    · exact flowFrom_of_lt fStep h x θ j hlt (h j s)
    · rw [show (⟨k + 1, ht⟩ : Fin n_t) = s from Fin.ext heq, flowFrom_self]
    · have hst : s < ⟨k + 1, ht⟩ := hgt
      rw [flowFrom_of_gt fStep h x θ j hst (h j s)]
      have hpred : (⟨(⟨k + 1, ht⟩ : Fin n_t).val - 1, by omega⟩ : Fin n_t) =
          ⟨k, Nat.lt_of_succ_lt ht⟩ := rfl
      rw [hpred, ih (Nat.lt_of_succ_lt ht), ← hSucc j k ht]

/-- Explicit causal Green's operator $\mathcal{P}_{\mathrm{causal}}$ on
`RecurrentSpace n_x n_t n_h`, accumulating step perturbations via
$(\mathcal{P}_{\mathrm{causal}} q)_j(t) = \sum_{s \le t} \Phi_j(t, s) q_j(s)$. -/
noncomputable def causalPropagator
    (fStep : EuclideanSpace ℝ (Fin n_h) → EuclideanSpace ℝ (Fin n_in) → P →
      EuclideanSpace ℝ (Fin n_h))
    (h : RecurrentSpace n_x n_t n_h) (x : RecurrentSpace n_x n_t n_in) (θ : P) :
    RecurrentSpace n_x n_t n_h →L[ℝ] RecurrentSpace n_x n_t n_h :=
  RecurrentSpace.piCLM fun j t ↦
    ∑ s : Fin n_t with s ≤ t,
      (stateTransition fStep h x θ j t s).comp (RecurrentSpace.evalCLM n_x n_t n_h j s)

@[simp, grind =]
theorem causalPropagator_apply
    (fStep : EuclideanSpace ℝ (Fin n_h) → EuclideanSpace ℝ (Fin n_in) → P →
      EuclideanSpace ℝ (Fin n_h))
    (h q : RecurrentSpace n_x n_t n_h) (x : RecurrentSpace n_x n_t n_in) (θ : P)
    (j : Fin n_x) (t : Fin n_t) :
    causalPropagator fStep h x θ q j t =
      ∑ s : Fin n_t with s ≤ t, stateTransition fStep h x θ j t s (q j s) := by
  rw [causalPropagator, RecurrentSpace.piCLM_apply, sum_apply]
  rfl

/-- Because $\Phi_j(t, s) = 0$ for $s > t$, the causal Green's sum over $s \le t$ equals the full
sum over all $s \in \mathrm{Fin}\,n_t$. -/
theorem causalPropagator_apply_eq_sum_univ
    (fStep : EuclideanSpace ℝ (Fin n_h) → EuclideanSpace ℝ (Fin n_in) → P →
      EuclideanSpace ℝ (Fin n_h))
    (h q : RecurrentSpace n_x n_t n_h) (x : RecurrentSpace n_x n_t n_in) (θ : P)
    (j : Fin n_x) (t : Fin n_t) :
    causalPropagator fStep h x θ q j t =
      ∑ s : Fin n_t, stateTransition fStep h x θ j t s (q j s) := by
  rw [causalPropagator_apply]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun s _ hs ↦ ?_
  have hlt : t < s := not_le.mp fun hle ↦ hs (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hle⟩)
  rw [stateTransition_of_lt _ _ _ _ _ hlt, zero_apply]

/-- Backward adjoint formula for `causalPropagator`:
$(\mathcal{P}_{\mathrm{causal}}^* e)_j(t_1) = \sum_{t_2 \ge t_1} \Phi_j(t_2, t_1)^* e_j(t_2)$. -/
theorem adjoint_causalPropagator_apply
    (fStep : EuclideanSpace ℝ (Fin n_h) → EuclideanSpace ℝ (Fin n_in) → P →
      EuclideanSpace ℝ (Fin n_h))
    (h e : RecurrentSpace n_x n_t n_h) (x : RecurrentSpace n_x n_t n_in) (θ : P)
    (j : Fin n_x) (t₁ : Fin n_t) :
    ContinuousLinearMap.adjoint (causalPropagator fStep h x θ) e j t₁ =
      ∑ t₂ : Fin n_t with t₁ ≤ t₂,
        ContinuousLinearMap.adjoint (stateTransition fStep h x θ j t₂ t₁) (e j t₂) := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [← RecurrentSpace.evalCLM_apply, ← RecurrentSpace.adjoint_singleCLM,
    ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left,
    RecurrentSpace.inner_eq_sum]
  have hBatch : ∀ j₂ : Fin n_x,
      (∑ t₂ : Fin n_t, ⟪e j₂ t₂, causalPropagator fStep h x θ
          (RecurrentSpace.singleCLM n_x n_t n_h j t₁ v) j₂ t₂⟫) =
        if j₂ = j then ∑ t₂ : Fin n_t, ⟪e j t₂, stateTransition fStep h x θ j t₂ t₁ v⟫
        else 0 := by
    intro j₂
    by_cases hj : j₂ = j
    · subst hj
      simp only [↓reduceIte]
      refine Finset.sum_congr rfl fun t₂ _ ↦ ?_
      rw [causalPropagator_apply_eq_sum_univ, Finset.sum_eq_single t₁]
      · simp
      · intro s _ hs; simp [hs]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ t₁))
    · simp only [hj, ↓reduceIte]
      refine Finset.sum_eq_zero fun t₂ _ ↦ ?_
      rw [causalPropagator_apply_eq_sum_univ]
      have hzero : (∑ s : Fin n_t, stateTransition fStep h x θ j₂ t₂ s
          (RecurrentSpace.singleCLM n_x n_t n_h j t₁ v j₂ s)) = 0 :=
        Finset.sum_eq_zero fun s _ ↦ by simp [hj]
      rw [hzero, inner_zero_right]
  simp only [hBatch, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [sum_inner]
  simp_rw [ContinuousLinearMap.adjoint_inner_left]
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun t₂ _ ht₂ ↦ ?_
  have hlt : t₂ < t₁ := not_le.mp fun hle ↦ ht₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ t₂, hle⟩)
  rw [stateTransition_of_lt _ _ _ _ _ hlt, zero_apply, inner_zero_right]

section NormedParameters

variable [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- If `uncurriedStep fStep` is $C^1$, then the uncurried lifted step dynamics
$(\theta, z) \mapsto f(z, x, \theta)$ is $C^1$. -/
theorem contDiff_uncurriedConstraint_liftStepDynamics
    {fStep : EuclideanSpace ℝ (Fin n_h) → EuclideanSpace ℝ (Fin n_in) → P →
      EuclideanSpace ℝ (Fin n_h)}
    (hf : ContDiff ℝ 1 (uncurriedStep fStep)) (x : RecurrentSpace n_x n_t n_in) :
    ContDiff ℝ 1 (uncurriedConstraint (liftStepDynamics fStep) x) := by
  refine contDiff_piLp' 2 fun j ↦ contDiff_piLp' 2 fun t ↦ ?_
  exact hf.comp (((RecurrentSpace.evalCLM n_x n_t n_h j t).contDiff.comp contDiff_snd).prodMk
    (contDiff_const.prodMk contDiff_fst))

/-- If `uncurriedStep fStep` is $C^1$, then the uncurried global recurrent constraint
$(\theta, h) \mapsto \mathcal{F}_{\mathrm{rec}}(h, x, \theta)$ is $C^1$. -/
theorem contDiff_uncurriedConstraint_recurrentConstraint
    {fStep : EuclideanSpace ℝ (Fin n_h) → EuclideanSpace ℝ (Fin n_in) → P →
      EuclideanSpace ℝ (Fin n_h)}
    (hf : ContDiff ℝ 1 (uncurriedStep fStep)) (x : RecurrentSpace n_x n_t n_in) :
    ContDiff ℝ 1 (uncurriedConstraint (recurrentConstraint fStep) x) := by
  have hSub : ContDiff ℝ 1
      (fun p : P × RecurrentSpace n_x n_t n_h ↦ (p.1, timeShiftDown n_x n_t n_h p.2)) :=
    contDiff_fst.prodMk ((timeShiftDown n_x n_t n_h).contDiff.comp contDiff_snd)
  exact contDiff_snd.sub ((contDiff_uncurriedConstraint_liftStepDynamics hf x).comp hSub)

/-- One-step parameter Jacobian
$D_\theta f_{\mathrm{step}}((T_\downarrow h)_j(t), x_j(t), \theta)$ at task $j$ and step $t$. -/
noncomputable def stepParamJacobian
    (fStep : EuclideanSpace ℝ (Fin n_h) → EuclideanSpace ℝ (Fin n_in) → P →
      EuclideanSpace ℝ (Fin n_h))
    (h : RecurrentSpace n_x n_t n_h) (x : RecurrentSpace n_x n_t n_in) (θ : P)
    (j : Fin n_x) (t : Fin n_t) : P →L[ℝ] EuclideanSpace ℝ (Fin n_h) :=
  fderiv ℝ (fun θ' ↦ fStep (timeShiftDown n_x n_t n_h h j t) (x j t) θ') θ

theorem stepParamJacobian_def
    (fStep : EuclideanSpace ℝ (Fin n_h) → EuclideanSpace ℝ (Fin n_in) → P →
      EuclideanSpace ℝ (Fin n_h))
    (h : RecurrentSpace n_x n_t n_h) (x : RecurrentSpace n_x n_t n_in) (θ : P)
    (j : Fin n_x) (t : Fin n_t) :
    stepParamJacobian fStep h x θ j t =
      fderiv ℝ (fun θ' ↦ fStep (timeShiftDown n_x n_t n_h h j t) (x j t) θ') θ := rfl

private theorem differentiableAt_step_state
    {fStep : EuclideanSpace ℝ (Fin n_h) → EuclideanSpace ℝ (Fin n_in) → P →
      EuclideanSpace ℝ (Fin n_h)}
    (hf : ContDiff ℝ 1 (uncurriedStep fStep))
    (z : EuclideanSpace ℝ (Fin n_h)) (u : EuclideanSpace ℝ (Fin n_in)) (θ : P) :
    DifferentiableAt ℝ (fun z' ↦ fStep z' u θ) z :=
  (hf.comp (contDiff_id.prodMk (contDiff_const (c := (u, θ))))).differentiable one_ne_zero z

private theorem differentiableAt_step_param
    {fStep : EuclideanSpace ℝ (Fin n_h) → EuclideanSpace ℝ (Fin n_in) → P →
      EuclideanSpace ℝ (Fin n_h)}
    (hf : ContDiff ℝ 1 (uncurriedStep fStep))
    (z : EuclideanSpace ℝ (Fin n_h)) (u : EuclideanSpace ℝ (Fin n_in)) (θ : P) :
    DifferentiableAt ℝ (fun θ' ↦ fStep z u θ') θ :=
  (hf.comp ((contDiff_const (c := z)).prodMk
    ((contDiff_const (c := u)).prodMk contDiff_id))).differentiable one_ne_zero θ

/-- **State-Transition Derivative Identity ($\Phi_j(t, s) = D_{h_j(s)} h_j(t)$)**:
Along a recurrent trajectory $\mathcal{F}_{\mathrm{rec}}(h, x, \theta) = 0$, the Fréchet
derivative of the unrolled state $h_j(t)$ with respect to a state perturbation at step $s$
equals `stateTransition fStep h x θ j t s`. -/
theorem fderiv_flowFrom_eq_stateTransition
    {fStep : EuclideanSpace ℝ (Fin n_h) → EuclideanSpace ℝ (Fin n_in) → P →
      EuclideanSpace ℝ (Fin n_h)}
    {h : RecurrentSpace n_x n_t n_h} {x : RecurrentSpace n_x n_t n_in} {θ : P}
    (hf : ContDiff ℝ 1 (uncurriedStep fStep)) (hSol : recurrentConstraint fStep h x θ = 0)
    (j : Fin n_x) (t s : Fin n_t) :
    fderiv ℝ (fun z ↦ flowFrom fStep h x θ j s z t) (h j s) =
      stateTransition fStep h x θ j t s := by
  suffices hFD : HasFDerivAt (fun z ↦ flowFrom fStep h x θ j s z t)
      (stateTransition fStep h x θ j t s) (h j s) from hFD.fderiv
  rcases t with ⟨tVal, ht⟩
  induction tVal with
  | zero =>
    rcases eq_or_lt_of_le (Nat.zero_le s.val) with hs0 | hspos
    · rw [show (⟨0, ht⟩ : Fin n_t) = s from Fin.ext hs0, stateTransition_self]
      exact (hasFDerivAt_id (h j s)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun z ↦ flowFrom_self fStep h x θ j s z)
    · have hlt : (⟨0, ht⟩ : Fin n_t) < s := hspos
      rw [stateTransition_of_lt _ _ _ _ _ hlt]
      exact (hasFDerivAt_const (h j ⟨0, ht⟩) (h j s)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun z ↦ flowFrom_of_lt fStep h x θ j hlt z)
  | succ k ih =>
    rcases lt_trichotomy (k + 1) s.val with hlt | heq | hgt
    · have hlt' : (⟨k + 1, ht⟩ : Fin n_t) < s := hlt
      rw [stateTransition_of_lt _ _ _ _ _ hlt']
      exact (hasFDerivAt_const (h j ⟨k + 1, ht⟩) (h j s)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun z ↦ flowFrom_of_lt fStep h x θ j hlt' z)
    · rw [show (⟨k + 1, ht⟩ : Fin n_t) = s from Fin.ext heq, stateTransition_self]
      exact (hasFDerivAt_id (h j s)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun z ↦ flowFrom_self fStep h x θ j s z)
    · have hgt' : s < (⟨k + 1, ht⟩ : Fin n_t) := hgt
      rw [stateTransition_of_gt _ _ _ _ _ hgt']
      have hPrevVal : flowFrom fStep h x θ j s (h j s) ⟨k, Nat.lt_of_succ_lt ht⟩ =
          timeShiftDown n_x n_t n_h h j ⟨k + 1, ht⟩ := by
        rw [flowFrom_apply_self_of_recurrentConstraint_eq_zero hSol, timeShiftDown_apply_succ]
      have hStepFD : HasFDerivAt (fun u ↦ fStep u (x j ⟨k + 1, ht⟩) θ)
          (stepStateJacobian fStep h x θ j ⟨k + 1, ht⟩)
          (flowFrom fStep h x θ j s (h j s) ⟨k, Nat.lt_of_succ_lt ht⟩) := by
        rw [hPrevVal, stepStateJacobian_def]
        exact (differentiableAt_step_state hf
          (timeShiftDown n_x n_t n_h h j ⟨k + 1, ht⟩) (x j ⟨k + 1, ht⟩) θ).hasFDerivAt
      refine (hStepFD.comp (h j s) (ih (Nat.lt_of_succ_lt ht))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun z ↦ ?_)
      exact flowFrom_of_gt fStep h x θ j hgt' z

/-- Block-diagonal action of `stateJacobian (liftStepDynamics fStep)` at `timeShiftDown h`. -/
theorem stateJacobian_liftStepDynamics_apply
    {fStep : EuclideanSpace ℝ (Fin n_h) → EuclideanSpace ℝ (Fin n_in) → P →
      EuclideanSpace ℝ (Fin n_h)}
    (hf : ContDiff ℝ 1 (uncurriedStep fStep))
    (h v : RecurrentSpace n_x n_t n_h) (x : RecurrentSpace n_x n_t n_in) (θ : P)
    (j : Fin n_x) (t : Fin n_t) :
    stateJacobian (liftStepDynamics fStep) (timeShiftDown n_x n_t n_h h) x θ v j t =
      stepStateJacobian fStep h x θ j t (v j t) := by
  have hFDeriv : HasFDerivAt (fun z ↦ liftStepDynamics fStep z x θ)
      (RecurrentSpace.piCLM fun j' t' ↦
        (stepStateJacobian fStep h x θ j' t').comp (RecurrentSpace.evalCLM n_x n_t n_h j' t'))
      (timeShiftDown n_x n_t n_h h) :=
    hasFDerivAt_recurrentSpace fun j' t' ↦
      ((differentiableAt_step_state hf
        (timeShiftDown n_x n_t n_h h j' t') (x j' t') θ).hasFDerivAt.comp
        (timeShiftDown n_x n_t n_h h)
        (RecurrentSpace.evalCLM n_x n_t n_h j' t').hasFDerivAt).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
  rw [stateJacobian_def, hFDeriv.fderiv]
  rfl

/-- **Recurrent State Jacobian Formula**:
$D_h \mathcal{F}_{\mathrm{rec}}(h, x, \theta) = I - D_h f(T_\downarrow h, x, \theta) \circ
T_\downarrow$. -/
theorem stateJacobian_recurrentConstraint
    {fStep : EuclideanSpace ℝ (Fin n_h) → EuclideanSpace ℝ (Fin n_in) → P →
      EuclideanSpace ℝ (Fin n_h)}
    (hf : ContDiff ℝ 1 (uncurriedStep fStep))
    (h : RecurrentSpace n_x n_t n_h) (x : RecurrentSpace n_x n_t n_in) (θ : P) :
    stateJacobian (recurrentConstraint fStep) h x θ =
      ContinuousLinearMap.id ℝ (RecurrentSpace n_x n_t n_h) -
        (stateJacobian (liftStepDynamics fStep) (timeShiftDown n_x n_t n_h h) x θ).comp
          (timeShiftDown n_x n_t n_h) := by
  have hLiftDiff : DifferentiableAt ℝ (fun z ↦ liftStepDynamics fStep z x θ)
      (timeShiftDown n_x n_t n_h h) :=
    (hasFDerivAt_recurrentSpace (L := fun j' t' ↦
      (stepStateJacobian fStep h x θ j' t').comp (RecurrentSpace.evalCLM n_x n_t n_h j' t'))
      fun j' t' ↦ ((differentiableAt_step_state hf
        (timeShiftDown n_x n_t n_h h j' t') (x j' t') θ).hasFDerivAt.comp
        (timeShiftDown n_x n_t n_h h)
        (RecurrentSpace.evalCLM n_x n_t n_h j' t').hasFDerivAt).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)).differentiableAt
  rw [stateJacobian_def]
  exact ((hasFDerivAt_id h).sub
    (hLiftDiff.hasFDerivAt.comp h (timeShiftDown n_x n_t n_h).hasFDerivAt)).fderiv

/-- Slice evaluation of `paramJacobian (liftStepDynamics fStep)` at `timeShiftDown h`. -/
theorem paramJacobian_liftStepDynamics_apply
    {fStep : EuclideanSpace ℝ (Fin n_h) → EuclideanSpace ℝ (Fin n_in) → P →
      EuclideanSpace ℝ (Fin n_h)}
    (hf : ContDiff ℝ 1 (uncurriedStep fStep))
    (h : RecurrentSpace n_x n_t n_h) (x : RecurrentSpace n_x n_t n_in) (θ v : P)
    (j : Fin n_x) (t : Fin n_t) :
    paramJacobian (liftStepDynamics fStep) (timeShiftDown n_x n_t n_h h) x θ v j t =
      stepParamJacobian fStep h x θ j t v := by
  have hFDeriv : HasFDerivAt
      (fun θ' ↦ liftStepDynamics fStep (timeShiftDown n_x n_t n_h h) x θ')
      (RecurrentSpace.piCLM fun j' t' ↦ stepParamJacobian fStep h x θ j' t') θ :=
    hasFDerivAt_recurrentSpace fun j' t' ↦
      (differentiableAt_step_param hf (timeShiftDown n_x n_t n_h h j' t') (x j' t') θ).hasFDerivAt
  rw [paramJacobian_def, hFDeriv.fderiv]
  rfl

/-- Parameter Jacobian of the recurrent constraint:
$D_\theta \mathcal{F}_{\mathrm{rec}}(h, x, \theta) = -D_\theta f(T_\downarrow h, x, \theta)$. -/
theorem paramJacobian_recurrentConstraint
    {fStep : EuclideanSpace ℝ (Fin n_h) → EuclideanSpace ℝ (Fin n_in) → P →
      EuclideanSpace ℝ (Fin n_h)}
    (hf : ContDiff ℝ 1 (uncurriedStep fStep))
    (h : RecurrentSpace n_x n_t n_h) (x : RecurrentSpace n_x n_t n_in) (θ : P) :
    paramJacobian (recurrentConstraint fStep) h x θ =
      -paramJacobian (liftStepDynamics fStep) (timeShiftDown n_x n_t n_h h) x θ := by
  have hLift : HasFDerivAt
      (fun θ' ↦ liftStepDynamics fStep (timeShiftDown n_x n_t n_h h) x θ')
      (RecurrentSpace.piCLM fun j' t' ↦ stepParamJacobian fStep h x θ j' t') θ :=
    hasFDerivAt_recurrentSpace fun j' t' ↦
      (differentiableAt_step_param hf (timeShiftDown n_x n_t n_h h j' t') (x j' t') θ).hasFDerivAt
  rw [paramJacobian_def, paramJacobian_def, hLift.fderiv]
  exact ((hasFDerivAt_const h θ).sub hLift).fderiv.trans (zero_sub _)

/-- Right-inverse identity
$(D_h \mathcal{F}_{\mathrm{rec}}) \circ \mathcal{P}_{\mathrm{causal}} = \mathrm{id}$. -/
theorem stateJacobian_recurrentConstraint_comp_causalPropagator
    {fStep : EuclideanSpace ℝ (Fin n_h) → EuclideanSpace ℝ (Fin n_in) → P →
      EuclideanSpace ℝ (Fin n_h)}
    (hf : ContDiff ℝ 1 (uncurriedStep fStep))
    (h : RecurrentSpace n_x n_t n_h) (x : RecurrentSpace n_x n_t n_in) (θ : P) :
    (stateJacobian (recurrentConstraint fStep) h x θ).comp (causalPropagator fStep h x θ) =
      ContinuousLinearMap.id ℝ (RecurrentSpace n_x n_t n_h) := by
  refine ContinuousLinearMap.ext fun q ↦ RecurrentSpace.ext fun j t ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    stateJacobian_recurrentConstraint hf, sub_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.comp_apply, PiLp.sub_apply, PiLp.sub_apply,
    stateJacobian_liftStepDynamics_apply hf, causalPropagator_apply_eq_sum_univ,
    timeShiftDown_apply]
  split_ifs with ht
  · rw [causalPropagator_apply_eq_sum_univ, map_sum, ← Finset.sum_sub_distrib,
      Finset.sum_eq_single t]
    · have hlt : (⟨t.val - 1, by omega⟩ : Fin n_t) < t := by simp [Fin.lt_def, ht]
      rw [stateTransition_self, ContinuousLinearMap.id_apply,
        stateTransition_of_lt _ _ _ _ _ hlt, zero_apply, map_zero, sub_zero]
    · intro s _ hst
      rcases lt_or_gt_of_ne hst with hslt | hsgt
      · rw [stateTransition_of_gt _ _ _ _ _ hslt, ContinuousLinearMap.comp_apply, sub_self]
      · have hlt' : (⟨t.val - 1, by omega⟩ : Fin n_t) < s := by
          have : t.val < s.val := hsgt
          simp [Fin.lt_def]; omega
        rw [stateTransition_of_lt _ _ _ _ _ hsgt, stateTransition_of_lt _ _ _ _ _ hlt',
          zero_apply, map_zero, sub_self]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ t))
  · rw [map_zero, sub_zero, Finset.sum_eq_single t]
    · rw [stateTransition_self, ContinuousLinearMap.id_apply]
    · intro s _ hst
      have hsgt : t < s := by
        have ht0 : t.val = 0 := by omega
        have hsne : s.val ≠ 0 := fun hs0 ↦ hst (Fin.ext (hs0.trans ht0.symm))
        simp [Fin.lt_def, ht0, Nat.pos_of_ne_zero hsne]
      rw [stateTransition_of_lt _ _ _ _ _ hsgt, zero_apply]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ t))

private theorem injective_stateJacobian_recurrentConstraint
    {fStep : EuclideanSpace ℝ (Fin n_h) → EuclideanSpace ℝ (Fin n_in) → P →
      EuclideanSpace ℝ (Fin n_h)}
    (hf : ContDiff ℝ 1 (uncurriedStep fStep))
    (h : RecurrentSpace n_x n_t n_h) (x : RecurrentSpace n_x n_t n_in) (θ : P) :
    Function.Injective (stateJacobian (recurrentConstraint fStep) h x θ) := by
  intro u₁ u₂ heq
  suffices h0 : u₁ - u₂ = 0 from sub_eq_zero.mp h0
  have hker : stateJacobian (recurrentConstraint fStep) h x θ (u₁ - u₂) = 0 := by
    rw [map_sub, heq, sub_self]
  refine RecurrentSpace.ext fun j ⟨tVal, ht⟩ ↦ ?_
  induction tVal with
  | zero =>
    have hjt := congr_arg (fun w : RecurrentSpace n_x n_t n_h ↦ w j ⟨0, ht⟩) hker
    rw [stateJacobian_recurrentConstraint hf, sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply, PiLp.sub_apply, PiLp.sub_apply,
      stateJacobian_liftStepDynamics_apply hf, timeShiftDown_apply_mk_zero ht, map_zero, sub_zero]
      at hjt
    exact hjt
  | succ k ih =>
    have hjt := congr_arg (fun w : RecurrentSpace n_x n_t n_h ↦ w j ⟨k + 1, ht⟩) hker
    rw [stateJacobian_recurrentConstraint hf, sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply, PiLp.sub_apply, PiLp.sub_apply,
      stateJacobian_liftStepDynamics_apply hf, timeShiftDown_apply_succ,
      ih (Nat.lt_of_succ_lt ht), PiLp.zero_apply, PiLp.zero_apply, map_zero, sub_zero] at hjt
    exact hjt

/-- Left-inverse identity
$\mathcal{P}_{\mathrm{causal}} \circ (D_h \mathcal{F}_{\mathrm{rec}}) = \mathrm{id}$. -/
theorem causalPropagator_comp_stateJacobian_recurrentConstraint
    {fStep : EuclideanSpace ℝ (Fin n_h) → EuclideanSpace ℝ (Fin n_in) → P →
      EuclideanSpace ℝ (Fin n_h)}
    (hf : ContDiff ℝ 1 (uncurriedStep fStep))
    (h : RecurrentSpace n_x n_t n_h) (x : RecurrentSpace n_x n_t n_in) (θ : P) :
    (causalPropagator fStep h x θ).comp (stateJacobian (recurrentConstraint fStep) h x θ) =
      ContinuousLinearMap.id ℝ (RecurrentSpace n_x n_t n_h) := by
  refine ContinuousLinearMap.ext fun v ↦
    injective_stateJacobian_recurrentConstraint hf h x θ ?_
  have hRight := DFunLike.congr_fun
    (stateJacobian_recurrentConstraint_comp_causalPropagator hf h x θ)
    (stateJacobian (recurrentConstraint fStep) h x θ v)
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using hRight

/-- **Unconditional Invertibility of the Recurrent State Jacobian**:
For any $C^1$ step transition $f_{\mathrm{step}}$,
$D_h \mathcal{F}_{\mathrm{rec}}(h, x, \theta)$ is unconditionally invertible as a continuous
linear equivalence. -/
theorem isInvertible_stateJacobian_recurrentConstraint
    {fStep : EuclideanSpace ℝ (Fin n_h) → EuclideanSpace ℝ (Fin n_in) → P →
      EuclideanSpace ℝ (Fin n_h)}
    (hf : ContDiff ℝ 1 (uncurriedStep fStep))
    (h : RecurrentSpace n_x n_t n_h) (x : RecurrentSpace n_x n_t n_in) (θ : P) :
    (stateJacobian (recurrentConstraint fStep) h x θ).IsInvertible :=
  ContinuousLinearMap.IsInvertible.of_inverse
    (stateJacobian_recurrentConstraint_comp_causalPropagator hf h x θ)
    (causalPropagator_comp_stateJacobian_recurrentConstraint hf h x θ)

/-- **Causal Propagator Identity**: The propagator
$\mathcal{P} = (D_h \mathcal{F}_{\mathrm{rec}})^{-1}$ coincides with the explicit causal Green's
operator `causalPropagator`. -/
theorem propagator_recurrentConstraint_eq_causalPropagator
    {fStep : EuclideanSpace ℝ (Fin n_h) → EuclideanSpace ℝ (Fin n_in) → P →
      EuclideanSpace ℝ (Fin n_h)}
    (hf : ContDiff ℝ 1 (uncurriedStep fStep))
    (h : RecurrentSpace n_x n_t n_h) (x : RecurrentSpace n_x n_t n_in) (θ : P) :
    propagator (recurrentConstraint fStep) h x θ = causalPropagator fStep h x θ := by
  rw [propagator_def]
  exact ContinuousLinearMap.inverse_eq
    (stateJacobian_recurrentConstraint_comp_causalPropagator hf h x θ)
    (causalPropagator_comp_stateJacobian_recurrentConstraint hf h x θ)

/-- Explicit causal Green's sum for `propagator (recurrentConstraint fStep)`:
$(\mathcal{P} q)_j(t) = \sum_{s \le t} \Phi_j(t, s) q_j(s)$. -/
theorem propagator_recurrentConstraint_apply
    {fStep : EuclideanSpace ℝ (Fin n_h) → EuclideanSpace ℝ (Fin n_in) → P →
      EuclideanSpace ℝ (Fin n_h)}
    (hf : ContDiff ℝ 1 (uncurriedStep fStep))
    (h q : RecurrentSpace n_x n_t n_h) (x : RecurrentSpace n_x n_t n_in) (θ : P)
    (j : Fin n_x) (t : Fin n_t) :
    propagator (recurrentConstraint fStep) h x θ q j t =
      ∑ s : Fin n_t with s ≤ t, stateTransition fStep h x θ j t s (q j s) := by
  rw [propagator_recurrentConstraint_eq_causalPropagator hf, causalPropagator_apply]

/-- **Backward Adjoint Propagation Formula**:
$(\mathcal{P}^* e)_j(t_1) = \sum_{t_2 \ge t_1} \Phi_j(t_2, t_1)^* e_j(t_2)$. -/
theorem adjoint_propagator_recurrentConstraint_apply
    {fStep : EuclideanSpace ℝ (Fin n_h) → EuclideanSpace ℝ (Fin n_in) → P →
      EuclideanSpace ℝ (Fin n_h)}
    (hf : ContDiff ℝ 1 (uncurriedStep fStep))
    (h e : RecurrentSpace n_x n_t n_h) (x : RecurrentSpace n_x n_t n_in) (θ : P)
    (j : Fin n_x) (t₁ : Fin n_t) :
    ContinuousLinearMap.adjoint (propagator (recurrentConstraint fStep) h x θ) e j t₁ =
      ∑ t₂ : Fin n_t with t₁ ≤ t₂,
        ContinuousLinearMap.adjoint (stateTransition fStep h x θ j t₂ t₁) (e j t₂) := by
  rw [propagator_recurrentConstraint_eq_causalPropagator hf, adjoint_causalPropagator_apply]

end NormedParameters

section HilbertParameters

variable [NormedAddCommGroup P] [InnerProductSpace ℝ P] [CompleteSpace P]

/-- Adjoint of `paramJacobian (liftStepDynamics fStep)` as a sum of step-wise parameter Jacobian
adjoints across all tasks and time steps. -/
theorem adjoint_paramJacobian_liftStepDynamics_apply
    {fStep : EuclideanSpace ℝ (Fin n_h) → EuclideanSpace ℝ (Fin n_in) → P →
      EuclideanSpace ℝ (Fin n_h)}
    (hf : ContDiff ℝ 1 (uncurriedStep fStep))
    (h u : RecurrentSpace n_x n_t n_h) (x : RecurrentSpace n_x n_t n_in) (θ : P) :
    ContinuousLinearMap.adjoint
        (paramJacobian (liftStepDynamics fStep) (timeShiftDown n_x n_t n_h h) x θ) u =
      ∑ j₁ : Fin n_x, ∑ t₁ : Fin n_t,
        ContinuousLinearMap.adjoint (stepParamJacobian fStep h x θ j₁ t₁) (u j₁ t₁) := by
  refine ext_inner_right ℝ fun δθ ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, RecurrentSpace.inner_eq_sum, sum_inner]
  refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
  rw [sum_inner]
  refine Finset.sum_congr rfl fun t₁ _ ↦ ?_
  rw [paramJacobian_liftStepDynamics_apply hf, ContinuousLinearMap.adjoint_inner_left]

/-- **Recurrent Parameter Kernel Formula**:
$\mathcal{K}_{\mathrm{rec}} = (D_\theta f)(D_\theta f)^*$. -/
theorem paramKernel_recurrentConstraint
    {fStep : EuclideanSpace ℝ (Fin n_h) → EuclideanSpace ℝ (Fin n_in) → P →
      EuclideanSpace ℝ (Fin n_h)}
    (hf : ContDiff ℝ 1 (uncurriedStep fStep))
    (h : RecurrentSpace n_x n_t n_h) (x : RecurrentSpace n_x n_t n_in) (θ : P) :
    paramKernel (recurrentConstraint fStep) h x θ =
      paramKernel (liftStepDynamics fStep) (timeShiftDown n_x n_t n_h h) x θ := by
  rw [paramKernel_def, paramKernel_def, paramJacobian_recurrentConstraint hf, map_neg,
    ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_neg, neg_neg]

/-- Slice evaluation of `paramKernel (recurrentConstraint fStep)` in terms of one-step parameter
Jacobians. -/
theorem paramKernel_recurrentConstraint_apply
    {fStep : EuclideanSpace ℝ (Fin n_h) → EuclideanSpace ℝ (Fin n_in) → P →
      EuclideanSpace ℝ (Fin n_h)}
    (hf : ContDiff ℝ 1 (uncurriedStep fStep))
    (h u : RecurrentSpace n_x n_t n_h) (x : RecurrentSpace n_x n_t n_in) (θ : P)
    (j : Fin n_x) (t₀ : Fin n_t) :
    paramKernel (recurrentConstraint fStep) h x θ u j t₀ =
      ∑ j₁ : Fin n_x, ∑ t₁ : Fin n_t,
        stepParamJacobian fStep h x θ j t₀
          (ContinuousLinearMap.adjoint (stepParamJacobian fStep h x θ j₁ t₁) (u j₁ t₁)) := by
  rw [paramKernel_recurrentConstraint hf, paramKernel_apply,
    paramJacobian_liftStepDynamics_apply hf, adjoint_paramJacobian_liftStepDynamics_apply hf,
    map_sum]
  refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
  rw [map_sum]

/-- **Expanded BPTT Operator Formula for $-\mathrm{NTK}_S(\mathrm{err}(h))$**:
Unfolding $\mathrm{NTK}_S = \mathcal{P} \mathcal{K} \mathcal{P}^*$ on `recurrentConstraint fStep`
yields the nested forward-propagator, parameter-kernel, and backward-propagator sum. -/
theorem neg_globalNTK_recurrentConstraint_apply
    {fStep : EuclideanSpace ℝ (Fin n_h) → EuclideanSpace ℝ (Fin n_in) → P →
      EuclideanSpace ℝ (Fin n_h)}
    (hf : ContDiff ℝ 1 (uncurriedStep fStep))
    (L : RecurrentSpace n_x n_t n_h → ℝ)
    (h : RecurrentSpace n_x n_t n_h) (x : RecurrentSpace n_x n_t n_in) (θ : P)
    (j : Fin n_x) (t : Fin n_t) :
    (-globalNTK (recurrentConstraint fStep) h x θ (globalError L h)) j t =
      -∑ t₀ : Fin n_t, stateTransition fStep h x θ j t t₀
        (∑ j₁ : Fin n_x, ∑ t₁ : Fin n_t,
          stepParamJacobian fStep h x θ j t₀
            (ContinuousLinearMap.adjoint (stepParamJacobian fStep h x θ j₁ t₁)
              (∑ t₂ : Fin n_t with t₁ ≤ t₂,
                ContinuousLinearMap.adjoint (stateTransition fStep h x θ j₁ t₂ t₁)
                  (globalError L h j₁ t₂)))) := by
  rw [PiLp.neg_apply, PiLp.neg_apply, globalNTK_apply,
    propagator_recurrentConstraint_eq_causalPropagator hf, causalPropagator_apply_eq_sum_univ]
  congr 1
  refine Finset.sum_congr rfl fun t₀ _ ↦ ?_
  rw [paramKernel_recurrentConstraint_apply hf]
  congr 1
  refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun t₁ _ ↦ ?_
  rw [adjoint_causalPropagator_apply]

/-- **Expanded BPTT State-Correction Identity**:
At any recurrent solution $\mathcal{F}_{\mathrm{rec}}(h, x, \theta) = 0$ with differentiable loss
$L$, the first-order steepest-descent state update
$\delta h = D_\theta \hat{h}(\theta)(\delta \theta)$ expands into the exact BPTT sum over forward
propagators, one-step parameter kernels, and backward adjoint sensitivities. -/
theorem firstOrderStateStep_recurrentConstraint_apply
    {fStep : EuclideanSpace ℝ (Fin n_h) → EuclideanSpace ℝ (Fin n_in) → P →
      EuclideanSpace ℝ (Fin n_h)}
    {L : RecurrentSpace n_x n_t n_h → ℝ}
    {h : RecurrentSpace n_x n_t n_h} {x : RecurrentSpace n_x n_t n_in} {θ : P}
    (hf : ContDiff ℝ 1 (uncurriedStep fStep))
    (hF0 : recurrentConstraint fStep h x θ = 0)
    (cdf : ContDiffAt ℝ 1 (uncurriedConstraint (recurrentConstraint fStep) x) (θ, h))
    (hInv : (stateJacobian (recurrentConstraint fStep) h x θ).IsInvertible)
    (hL : DifferentiableAt ℝ L h)
    (j : Fin n_x) (t : Fin n_t) :
    firstOrderStateStep L (implicitStateMap cdf hInv) θ j t =
      -∑ t₀ : Fin n_t, stateTransition fStep h x θ j t t₀
        (∑ j₁ : Fin n_x, ∑ t₁ : Fin n_t,
          stepParamJacobian fStep h x θ j t₀
            (ContinuousLinearMap.adjoint (stepParamJacobian fStep h x θ j₁ t₁)
              (∑ t₂ : Fin n_t with t₁ ≤ t₂,
                ContinuousLinearMap.adjoint (stateTransition fStep h x θ j₁ t₂ t₁)
                  (globalError L h j₁ t₂)))) := by
  rw [firstOrderStateStep_eq_neg_globalNTK hF0 cdf hInv hL,
    neg_globalNTK_recurrentConstraint_apply hf]

end HilbertParameters

end CausalPropagatorAndBPTT

/-! ### 2. Concrete Non-Degenerate Causal Perturbation Witness -/

section LinearRecurrenceWitness

/-- Concrete non-degenerate witness on `n_x = 1`, `n_t = 2`, `n_h = 2`, `n_in = 2` for the linear
recurrence $f_{\mathrm{step}}(z, u, \theta) = z + u + \theta$ and half-squared-norm loss
$L(h) = \frac{1}{2}\|h\|^2$ at nonzero parameter $\theta_0 = e_0$, nonzero input $x_0(t) = e_1$,
and unrolled state $h_0 = \mathrm{unrollRecurrent}\,f_{\mathrm{step}}\,x\,\theta_0$:
all hypotheses of `firstOrderStateStep_recurrentConstraint_apply` hold simultaneously at nonzero
state and error, and the expanded BPTT perturbation evaluates to
$\delta h_0(0) = -5(e_0 + e_1) \ne 0$ and $\delta h_0(1) = -10(e_0 + e_1) \ne 0$. -/
theorem linearRecurrence_bptt_perturbation_fin_two :
    let E := EuclideanSpace ℝ (Fin 2)
    let fStep : E → E → E → E := fun z u θ ↦ z + u + θ
    let e₀ : E := EuclideanSpace.single 0 (1 : ℝ)
    let e₁ : E := EuclideanSpace.single 1 (1 : ℝ)
    let x : RecurrentSpace 1 2 2 := RecurrentSpace.ofFn fun _ _ ↦ e₁
    let h₀ : RecurrentSpace 1 2 2 := unrollRecurrent fStep x e₀
    let L : RecurrentSpace 1 2 2 → ℝ := fun h ↦ (1 / 2 : ℝ) * ‖h‖ ^ 2
    ∃ (cdf : ContDiffAt ℝ 1 (uncurriedConstraint (recurrentConstraint fStep) x) (e₀, h₀))
      (hInv : (stateJacobian (recurrentConstraint fStep) h₀ x e₀).IsInvertible),
      ContDiff ℝ 1 (uncurriedStep fStep) ∧
      recurrentConstraint fStep h₀ x e₀ = 0 ∧
      DifferentiableAt ℝ L h₀ ∧
      h₀ ≠ 0 ∧
      globalError L h₀ ≠ 0 ∧
      firstOrderStateStep L (implicitStateMap cdf hInv) e₀ 0 0 = -(5 : ℝ) • (e₀ + e₁) ∧
      firstOrderStateStep L (implicitStateMap cdf hInv) e₀ 0 1 = -(10 : ℝ) • (e₀ + e₁) ∧
      firstOrderStateStep L (implicitStateMap cdf hInv) e₀ 0 0 ≠ 0 ∧
      firstOrderStateStep L (implicitStateMap cdf hInv) e₀ 0 1 ≠ 0 ∧
      firstOrderStateStep L (implicitStateMap cdf hInv) e₀ 0 1 ≠
        firstOrderStateStep L (implicitStateMap cdf hInv) e₀ 0 0 := by
  let E := EuclideanSpace ℝ (Fin 2)
  let fStep : E → E → E → E := fun z u θ ↦ z + u + θ
  let e₀ : E := EuclideanSpace.single 0 (1 : ℝ)
  let e₁ : E := EuclideanSpace.single 1 (1 : ℝ)
  let x : RecurrentSpace 1 2 2 := RecurrentSpace.ofFn fun _ _ ↦ e₁
  let h₀ : RecurrentSpace 1 2 2 := unrollRecurrent fStep x e₀
  let L : RecurrentSpace 1 2 2 → ℝ := fun h ↦ (1 / 2 : ℝ) * ‖h‖ ^ 2
  have hf : ContDiff ℝ 1 (uncurriedStep fStep) :=
    (contDiff_fst.add (contDiff_fst.comp contDiff_snd)).add (contDiff_snd.comp contDiff_snd)
  have hF0 : recurrentConstraint fStep h₀ x e₀ = 0 := recurrentConstraint_unrollRecurrent fStep x e₀
  have cdf : ContDiffAt ℝ 1 (uncurriedConstraint (recurrentConstraint fStep) x) (e₀, h₀) :=
    (contDiff_uncurriedConstraint_recurrentConstraint hf x).contDiffAt
  have hInv : (stateJacobian (recurrentConstraint fStep) h₀ x e₀).IsInvertible :=
    isInvertible_stateJacobian_recurrentConstraint hf h₀ x e₀
  have hL : DifferentiableAt ℝ L h₀ := by
    simpa [L] using
      (TauCeti.hasGradientAt_mul_norm_sq_add (E := RecurrentSpace 1 2 2) 1 0 h₀).differentiableAt
  have hErr : globalError L h₀ = h₀ := by
    simpa [L] using globalError_half_norm_sub_sq (0 : RecurrentSpace 1 2 2) h₀
  have hh0 : h₀ 0 0 = e₀ + e₁ := by simp [h₀, fStep, x, add_comm]
  have hh1 : h₀ 0 1 = (2 : ℝ) • (e₀ + e₁) := by
    change unrollRecurrent fStep x e₀ 0 ⟨0 + 1, by omega⟩ = _
    rw [unrollRecurrent_apply_succ]
    change (h₀ 0 0) + (x 0 1) + e₀ = _
    rw [hh0, show x 0 1 = e₁ from rfl, two_smul]
    abel
  have hSJ : ∀ (j : Fin 1) (t : Fin 2),
      stepStateJacobian fStep h₀ x e₀ j t = ContinuousLinearMap.id ℝ E := fun j t ↦ by
    rw [stepStateJacobian_def]
    exact (((hasFDerivAt_id _).add_const (x j t)).add_const e₀).fderiv
  have hPJ : ∀ (j : Fin 1) (t : Fin 2),
      stepParamJacobian fStep h₀ x e₀ j t = ContinuousLinearMap.id ℝ E := fun _ _ ↦ by
    rw [stepParamJacobian_def]
    exact ((hasFDerivAt_id e₀).const_add _).fderiv
  have hST10 : stateTransition fStep h₀ x e₀ 0 1 0 = ContinuousLinearMap.id ℝ E := by
    rw [stateTransition_of_gt fStep h₀ x e₀ 0 (show (0 : Fin 2) < 1 by omega), hSJ]
    change (ContinuousLinearMap.id ℝ E).comp (stateTransition fStep h₀ x e₀ 0 0 0) = _
    rw [stateTransition_self, ContinuousLinearMap.id_comp]
  have hST01 : stateTransition fStep h₀ x e₀ 0 0 1 = 0 :=
    stateTransition_of_lt fStep h₀ x e₀ 0 (show (0 : Fin 2) < 1 by omega)
  have hK : ∀ t₀ : Fin 2,
      (∑ j₁ : Fin 1, ∑ t₁ : Fin 2,
        stepParamJacobian fStep h₀ x e₀ 0 t₀
          (ContinuousLinearMap.adjoint (stepParamJacobian fStep h₀ x e₀ j₁ t₁)
            (∑ t₂ : Fin 2 with t₁ ≤ t₂,
              ContinuousLinearMap.adjoint (stateTransition fStep h₀ x e₀ j₁ t₂ t₁)
                (globalError L h₀ j₁ t₂)))) = (5 : ℝ) • (e₀ + e₁) := fun t₀ ↦ by
    simp_rw [hPJ]
    rw [Fin.sum_univ_one, Fin.sum_univ_two, Finset.sum_filter, Finset.sum_filter,
      Fin.sum_univ_two, Fin.sum_univ_two, hErr]
    simp only [show (0 : Fin 2) ≤ 0 by omega, show (0 : Fin 2) ≤ 1 by omega,
      show ¬ ((1 : Fin 2) ≤ 0) by omega, show (1 : Fin 2) ≤ 1 by omega, ↓reduceIte,
      stateTransition_self, hST10, hh0, hh1, zero_add]
    rw [ContinuousLinearMap.adjoint_id]
    change ((e₀ + e₁) + (2 : ℝ) • (e₀ + e₁)) + (2 : ℝ) • (e₀ + e₁) = (5 : ℝ) • (e₀ + e₁)
    nth_rw 1 [← one_smul ℝ (e₀ + e₁)]
    rw [← add_smul, ← add_smul]
    norm_num
  have hStep0 : firstOrderStateStep L (implicitStateMap cdf hInv) e₀ 0 0 =
      -(5 : ℝ) • (e₀ + e₁) := by
    rw [firstOrderStateStep_recurrentConstraint_apply hf hF0 cdf hInv hL, Fin.sum_univ_two,
      hK, hK, stateTransition_self, hST01, ContinuousLinearMap.id_apply, zero_apply, add_zero,
      neg_smul]
  have hStep1 : firstOrderStateStep L (implicitStateMap cdf hInv) e₀ 0 1 =
      -(10 : ℝ) • (e₀ + e₁) := by
    rw [firstOrderStateStep_recurrentConstraint_apply hf hF0 cdf hInv hL, Fin.sum_univ_two,
      hK, hK, hST10, stateTransition_self, ContinuousLinearMap.id_apply, ← add_smul, ← neg_smul]
    norm_num
  have hv0 : (e₀ + e₁).ofLp 0 = 1 := by
    change @Pi.single (Fin 2) (fun _ ↦ ℝ) _ _ 0 1 0 +
      @Pi.single (Fin 2) (fun _ ↦ ℝ) _ _ 1 1 0 = 1
    simp
  have hh0_ne : h₀ ≠ 0 := fun hzero ↦ by
    have hc := congr_arg (fun w : RecurrentSpace 1 2 2 ↦ (w 0 0).ofLp 0) hzero
    rw [hh0, hv0] at hc
    norm_num at hc
  have hStep0_ne : firstOrderStateStep L (implicitStateMap cdf hInv) e₀ 0 0 ≠ 0 := fun hzero ↦ by
    have hc := congr_arg (fun v : E ↦ v.ofLp 0) (hStep0.symm.trans hzero)
    rw [PiLp.smul_apply, hv0, PiLp.zero_apply, smul_eq_mul] at hc
    norm_num at hc
  have hStep1_ne : firstOrderStateStep L (implicitStateMap cdf hInv) e₀ 0 1 ≠ 0 := fun hzero ↦ by
    have hc := congr_arg (fun v : E ↦ v.ofLp 0) (hStep1.symm.trans hzero)
    rw [PiLp.smul_apply, hv0, PiLp.zero_apply, smul_eq_mul] at hc
    norm_num at hc
  have hStep_diff : firstOrderStateStep L (implicitStateMap cdf hInv) e₀ 0 1 ≠
      firstOrderStateStep L (implicitStateMap cdf hInv) e₀ 0 0 := fun heq ↦ by
    have hc := congr_arg (fun v : E ↦ v.ofLp 0) (hStep1.symm.trans (heq.trans hStep0))
    rw [PiLp.smul_apply, PiLp.smul_apply, hv0, smul_eq_mul, smul_eq_mul] at hc
    norm_num at hc
  exact ⟨cdf, hInv, hf, hF0, hL, hh0_ne, hErr ▸ hh0_ne, hStep0, hStep1, hStep0_ne, hStep1_ne,
    hStep_diff⟩

end LinearRecurrenceWitness

end Papers.arxiv_2605_08746
