module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ujjwal Pratap and Christian A. Hans, "Capacity-Aware Redistribution Control for Mitigation of
Cascading Failures in Networks", arXiv:2611.24628 (v1), https://arxiv.org/abs/2611.24628.
Original paper copyright (c) 2026 Ujjwal Pratap and Christian A. Hans, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2611_24628.ControlDesign

/-!
# Numerical Evaluation Heuristics and Cascade Stopping

This module formalizes the baseline heuristic redistribution rules of Section 5 (equal
redistribution and residual-capacity proportional redistribution), the uniform-capacity cascade
stopping guarantee via Proposition 3, and a four-node shared-receiver control witness.

## Main declarations

- `CascadingFailure.equalRedist`, `CascadingFailure.equalRedistShed`,
  `CascadingFailure.isFailedLoadBalanced_equalRedist`: equal-split heuristic redistribution rule
  among active receivers and its failed-load balance proof.
- `CascadingFailure.residualCapRedist`, `CascadingFailure.residualCapRedistShed`,
  `CascadingFailure.isFailedLoadBalanced_residualCapRedist`: residual-capacity proportional
  redistribution rule (with equal-split fallback when total neighbor residual capacity is zero)
  and its failed-load balance proof.
- `CascadingFailure.uniform_cap_cascade_stops`: uniform-capacity cascade stopping guarantee
  showing that once a step produces no newly failed nodes, all subsequent steps remain
  failure-free with invariant active set and transfer matrix.
- `CascadingFailure.witnessAdj`, `CascadingFailure.witnessAdjMat`, `CascadingFailure.witnessCap`,
  `CascadingFailure.witnessLoad`, `CascadingFailure.witnessStageOneQ`,
  `CascadingFailure.witnessStageTwoQ`, `CascadingFailure.witnessStageTwoS`,
  `CascadingFailure.sharedReceiver_control_witness`: four-node shared-receiver control witness
  demonstrating simultaneous Stage 1/2 optimality, equal-redistribution overflow, and permanent
  post-control cascade stopping.

## Source correspondence

Formalizes the mathematical definitions and stopping guarantee of Section 5
(`sections/numerical_results.tex`, `arXiv:2611.24628v1`):
- Baseline heuristics: `equalRedist`, `equalRedistShed`, `isFailedLoadBalanced_equalRedist`,
  `residualCapRedist`, `residualCapRedistShed`, `isFailedLoadBalanced_residualCapRedist`.
- Uniform-capacity stopping guarantee via Proposition 3: `uniform_cap_cascade_stops`.
- Shared-receiver control witness: `sharedReceiver_control_witness`.

Note: empirical Monte Carlo simulations on `10 × 10` grid and Barabási–Albert scale-free
networks, as well as the numerical plots (`\label{fig:simulation-results}`), are outside the scope
of this formalization.

## Formalization notes

None.
-/

@[expose] public section

namespace CascadingFailure

open Finset Matrix

/-! ### Section 5: Heuristic baselines, cascade stopping, and shared-receiver witness -/

section SectionFive

variable {V : Type*} [DecidableEq V]

/-- Equal redistribution rule: each failed node `i ∈ F` splits `x i` equally across all active
receivers `j ∈ activeReceivers adj S i`, guarded against division by zero. -/
noncomputable def equalRedist (adj : V → V → Prop) [DecidableRel adj] (S F : Finset V)
    (x : V → ℝ) (i j : V) : ℝ :=
  if i ∈ F ∧ j ∈ activeReceivers adj S i then
    x i / ((activeReceivers adj S i).card : ℝ)
  else 0

theorem equalRedist_def (adj : V → V → Prop) [DecidableRel adj] (S F : Finset V)
    (x : V → ℝ) (i j : V) :
    equalRedist adj S F x i j =
      if i ∈ F ∧ j ∈ activeReceivers adj S i then
        x i / ((activeReceivers adj S i).card : ℝ)
      else 0 :=
  rfl

/-- Unserved load under equal redistribution: `x i` if `i ∈ F` has no active receivers, else `0`.
-/
def equalRedistShed (adj : V → V → Prop) [DecidableRel adj] (S F : Finset V)
    (x : V → ℝ) (i : V) : ℝ :=
  if i ∈ F ∧ activeReceivers adj S i = ∅ then x i else 0

theorem equalRedistShed_def (adj : V → V → Prop) [DecidableRel adj] (S F : Finset V)
    (x : V → ℝ) (i : V) :
    equalRedistShed adj S F x i =
      if i ∈ F ∧ activeReceivers adj S i = ∅ then x i else 0 :=
  rfl

/-- Equal redistribution satisfies failed-load balance when `∀ i ∈ F, 0 ≤ x i`. -/
theorem isFailedLoadBalanced_equalRedist (adj : V → V → Prop) [DecidableRel adj]
    (S F : Finset V) {x : V → ℝ} (hx : ∀ i ∈ F, 0 ≤ x i) :
    IsFailedLoadBalanced adj S F x (equalRedist adj S F x) (equalRedistShed adj S F x) := by
  rw [isFailedLoadBalanced_def]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun i hi ↦ ?_⟩
  · rw [equalRedist_def]
    split_ifs with h
    · exact div_nonneg (hx i h.1) (Nat.cast_nonneg _)
    · exact le_refl 0
  · rw [equalRedistShed_def]
    split_ifs with h
    · exact hx i h.1
    · exact le_refl 0
  · by_cases hN : activeReceivers adj S i = ∅
    · simp only [hN, Finset.sum_empty, zero_add, equalRedistShed_def, hi, and_self, ↓reduceIte]
    · have hcard : ((activeReceivers adj S i).card : ℝ) ≠ 0 := by
        exact_mod_cast (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hN))
      have hsum :
          ∑ j ∈ activeReceivers adj S i, equalRedist adj S F x i j = x i := by
        calc
          ∑ j ∈ activeReceivers adj S i, equalRedist adj S F x i j
              = ∑ _j ∈ activeReceivers adj S i,
                  x i / ((activeReceivers adj S i).card : ℝ) := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            simp only [equalRedist_def, hi, hj, and_self, ↓reduceIte]
          _ = ((activeReceivers adj S i).card : ℝ) *
                (x i / ((activeReceivers adj S i).card : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
          _ = x i := mul_div_cancel₀ (x i) hcard
      rw [hsum, equalRedistShed_def]
      simp only [hi, hN, and_false, ↓reduceIte, add_zero]

/-- Residual-capacity proportional redistribution rule: distributes `x i` in proportion to
`residualCap c xhat j` over `activeReceivers adj S i`, falling back to `equalRedist` when the
total neighbor residual capacity is zero. -/
noncomputable def residualCapRedist (adj : V → V → Prop) [DecidableRel adj] (S F : Finset V)
    (xhat x c : V → ℝ) (i j : V) : ℝ :=
  let R := ∑ k ∈ activeReceivers adj S i, residualCap c xhat k
  if R = 0 then equalRedist adj S F x i j
  else if i ∈ F ∧ j ∈ activeReceivers adj S i then x i * residualCap c xhat j / R
  else 0

theorem residualCapRedist_def (adj : V → V → Prop) [DecidableRel adj] (S F : Finset V)
    (xhat x c : V → ℝ) (i j : V) :
    residualCapRedist adj S F xhat x c i j =
      let R := ∑ k ∈ activeReceivers adj S i, residualCap c xhat k
      if R = 0 then equalRedist adj S F x i j
      else if i ∈ F ∧ j ∈ activeReceivers adj S i then x i * residualCap c xhat j / R
      else 0 :=
  rfl

/-- Unserved load under residual-capacity proportional redistribution. -/
def residualCapRedistShed (adj : V → V → Prop) [DecidableRel adj] (S F : Finset V)
    (x : V → ℝ) (i : V) : ℝ :=
  equalRedistShed adj S F x i

theorem residualCapRedistShed_def (adj : V → V → Prop) [DecidableRel adj] (S F : Finset V)
    (x : V → ℝ) (i : V) :
    residualCapRedistShed adj S F x i = equalRedistShed adj S F x i :=
  rfl

/-- Residual-capacity proportional redistribution satisfies failed-load balance when
`∀ i ∈ F, 0 ≤ x i`. -/
theorem isFailedLoadBalanced_residualCapRedist (adj : V → V → Prop) [DecidableRel adj]
    (S F : Finset V) (xhat : V → ℝ) {x c : V → ℝ} (hx : ∀ i ∈ F, 0 ≤ x i) :
    IsFailedLoadBalanced adj S F x (residualCapRedist adj S F xhat x c)
      (residualCapRedistShed adj S F x) := by
  have heq := isFailedLoadBalanced_equalRedist adj S F hx
  rw [isFailedLoadBalanced_def]
  refine ⟨fun i j ↦ ?_, heq.s_nonneg, fun i hi ↦ ?_⟩
  · rw [residualCapRedist_def]
    dsimp only
    split_ifs with hR hmem
    · exact heq.q_nonneg i j
    · exact div_nonneg (mul_nonneg (hx i hmem.1) (residualCap_nonneg c xhat j))
        (Finset.sum_nonneg fun k _ ↦ residualCap_nonneg c xhat k)
    · exact le_refl 0
  · let R := ∑ k ∈ activeReceivers adj S i, residualCap c xhat k
    by_cases hR : R = 0
    · have hsum :
          ∑ j ∈ activeReceivers adj S i, residualCapRedist adj S F xhat x c i j =
            ∑ j ∈ activeReceivers adj S i, equalRedist adj S F x i j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [residualCapRedist_def]
        have hsum0 : ∑ k ∈ activeReceivers adj S i, residualCap c xhat k = 0 := hR
        simp only [hsum0, ↓reduceIte]
      rw [hsum, residualCapRedistShed_def]
      exact heq.balance hi
    · have hN : activeReceivers adj S i ≠ ∅ := by
        intro hemp
        apply hR
        simp [R, hemp]
      have hsum :
          ∑ j ∈ activeReceivers adj S i, residualCapRedist adj S F xhat x c i j = x i := by
        calc
          ∑ j ∈ activeReceivers adj S i, residualCapRedist adj S F xhat x c i j
              = ∑ j ∈ activeReceivers adj S i, x i * residualCap c xhat j / R := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            rw [residualCapRedist_def]
            have hsum_ne : ∑ k ∈ activeReceivers adj S i, residualCap c xhat k ≠ 0 := hR
            simp only [hsum_ne, ↓reduceIte, hi, hj, and_self]
            rfl
          _ = (x i / R) * ∑ j ∈ activeReceivers adj S i, residualCap c xhat j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            ring
          _ = x i := by
            change (x i / R) * R = x i
            exact div_mul_cancel₀ (x i) hR
      rw [hsum, residualCapRedistShed_def, equalRedistShed_def]
      simp only [hi, hN, and_false, ↓reduceIte, add_zero]

/-- **Uniform-capacity cascade stopping guarantee**: on a network with symmetric row-stochastic
initial transfer matrix `P 0` and uniform positive capacities `c = fun _ ↦ c₀`, once a step
`k₀` produces no newly failed nodes (`newlyFailed (A_set k₀) (x k₀) c = ∅`) with nonnegative
active loads, all subsequent steps `k ≥ k₀` remain failure-free
(`newlyFailed (A_set k) (x k) c = ∅`), preserve `A_set k = A_set k₀` and `P k = P k₀`,
and keep `0 ≤ x k i ≤ c₀` on `A_set k₀`. -/
theorem uniform_cap_cascade_stops [Fintype V] (adj : V → V → Prop) [DecidableRel adj]
    {c₀ : ℝ} (hc₀ : 0 < c₀) (P : ℕ → Matrix V V ℝ) (A_set : ℕ → Finset V)
    (x : ℕ → V → ℝ) (q : ℕ → V → V → ℝ)
    (hP0 : P 0 ∈ Matrix.rowStochastic ℝ V) (hP0sym : (P 0)ᵀ = P 0)
    (hA0 : A_set 0 = Finset.univ)
    (hA_succ : ∀ k, A_set (k + 1) = surviving (A_set k) (x k) (fun _ ↦ c₀))
    (hP_succ : ∀ k,
      P (k + 1) = topologyUpdate (P k) (surviving (A_set k) (x k) (fun _ ↦ c₀))
        (newlyFailed (A_set k) (x k) (fun _ ↦ c₀)))
    (hx_succ : ∀ k,
      x (k + 1) =
        stateUpdate (intermediateLoad (P k) (surviving (A_set k) (x k) (fun _ ↦ c₀))
          (newlyFailed (A_set k) (x k) (fun _ ↦ c₀)) (x k))
          adj (surviving (A_set k) (x k) (fun _ ↦ c₀))
          (newlyFailed (A_set k) (x k) (fun _ ↦ c₀)) (q k))
    {k₀ : ℕ} (hstop : newlyFailed (A_set k₀) (x k₀) (fun _ ↦ c₀) = ∅)
    (hxk₀ : ∀ i ∈ A_set k₀, 0 ≤ x k₀ i) :
    ∀ h, newlyFailed (A_set (k₀ + h)) (x (k₀ + h)) (fun _ ↦ c₀) = ∅ ∧
      A_set (k₀ + h) = A_set k₀ ∧
      P (k₀ + h) = P k₀ ∧
      ∀ i ∈ A_set k₀, 0 ≤ x (k₀ + h) i ∧ x (k₀ + h) i ≤ c₀ := by
  let c : V → ℝ := fun _ ↦ c₀
  have htraj_ds := trajectory_doublyStochastic c P A_set x hP0 hP0sym hA0 hA_succ hP_succ
  have htraj_inv := cascade_trajectory_invariant adj c P A_set x q hA0 hA_succ hP_succ hx_succ
  have hbase :
      newlyFailed (A_set k₀) (x k₀) c = ∅ ∧
      A_set k₀ = A_set k₀ ∧
      P k₀ = P k₀ ∧
      ∀ i ∈ A_set k₀, 0 ≤ x k₀ i ∧ x k₀ i ≤ c₀ := by
    refine ⟨hstop, rfl, rfl, fun i hi ↦ ⟨hxk₀ i hi, ?_⟩⟩
    exact (newlyFailed_eq_empty_iff.mp hstop) i hi
  intro h
  induction h with
  | zero => exact hbase
  | succ h ih =>
    rcases ih with ⟨hF_ih, hA_ih, hP_ih, hx_ih⟩
    have hS_eq : surviving (A_set (k₀ + h)) (x (k₀ + h)) c = A_set k₀ := by
      rw [surviving_eq_self_of_newlyFailed_eq_empty hF_ih, hA_ih]
    have hA_next : A_set (k₀ + (h + 1)) = A_set k₀ := by
      rw [← Nat.add_assoc, hA_succ, hS_eq]
    have hP_next : P (k₀ + (h + 1)) = P k₀ := by
      rw [← Nat.add_assoc, hP_succ, hF_ih, hS_eq, ← hA_ih,
        topologyUpdate_eq_self_of_empty (htraj_inv (k₀ + h)).1, hP_ih]
    have hx_next_eq : x (k₀ + (h + 1)) = nominalStep (P k₀) (x (k₀ + h)) := by
      rw [← Nat.add_assoc, hx_succ, hF_ih,
        surviving_eq_self_of_newlyFailed_eq_empty hF_ih,
        stateUpdate_eq_nominalStep_of_empty adj (x (k₀ + h)) (q (k₀ + h))
          (htraj_inv (k₀ + h)).1 (htraj_inv (k₀ + h)).2,
        hP_ih]
    have hx_bounds :
        ∀ i ∈ A_set k₀, 0 ≤ x (k₀ + (h + 1)) i ∧ x (k₀ + (h + 1)) i ≤ c₀ := by
      have hPk₀ : P k₀ ∈ _root_.doublyStochastic ℝ V := (htraj_ds k₀).1
      have hP_nonneg : ∀ u v, 0 ≤ P k₀ u v :=
        fun u v ↦ _root_.nonneg_of_mem_doublyStochastic hPk₀
      have h_mul_c : (P k₀)ᵀ *ᵥ c = c := uniform_cap_doublyStochastic_mulVec_eq hPk₀ c₀
      have hx_all : ∀ j, 0 ≤ x (k₀ + h) j ∧ x (k₀ + h) j ≤ c j := by
        intro j
        by_cases hj : j ∈ A_set k₀
        · exact hx_ih j hj
        · have hj' : j ∉ A_set (k₀ + h) := by rwa [hA_ih]
          have h0 := (htraj_inv (k₀ + h)).2 j hj'
          rw [h0]
          exact ⟨le_refl 0, hc₀.le⟩
      intro i hi
      rw [hx_next_eq, nominalStep_apply]
      refine ⟨Finset.sum_nonneg fun j _ ↦ mul_nonneg (hP_nonneg j i) (hx_all j).1, ?_⟩
      calc
        ∑ j, P k₀ j i * x (k₀ + h) j ≤ ∑ j, P k₀ j i * c j :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hx_all j).2 (hP_nonneg j i)
        _ = ((P k₀)ᵀ *ᵥ c) i := by simp [Matrix.mulVec, dotProduct]
        _ = c i := congrFun h_mul_c i
    have hF_next : newlyFailed (A_set (k₀ + (h + 1))) (x (k₀ + (h + 1))) c = ∅ := by
      rw [newlyFailed_eq_empty_iff, hA_next]
      intro i hi
      exact (hx_bounds i hi).2
    exact ⟨hF_next, hA_next, hP_next, hx_bounds⟩

/-- Adjacency relation for the four-node shared-receiver control witness: nodes `0` and `1`
share neighbor `2`, node `1` also connects to `3`, and surviving nodes `2` and `3` are
connected. -/
def witnessAdj (u v : Fin 4) : Prop :=
  (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨
    (u = 1 ∧ (v = 2 ∨ v = 3)) ∨ ((u = 2 ∨ u = 3) ∧ v = 1) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)

instance instDecidableRelWitnessAdj : DecidableRel witnessAdj :=
  fun u v ↦ inferInstanceAs (Decidable ((u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨
    (u = 1 ∧ (v = 2 ∨ v = 3)) ∨ ((u = 2 ∨ u = 3) ∧ v = 1) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)))

/-- Symmetric `0/1` adjacency matrix of `witnessAdj`. -/
def witnessAdjMat : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun u v ↦ if witnessAdj u v then 1 else 0

/-- Capacities `[0.5, 0.5, 1, 1]` for the four-node shared-receiver control witness (`c > 0`). -/
def witnessCap : Fin 4 → ℝ := ![0.5, 0.5, 1, 1]

/-- Initial loads `[0.8, 0.8, 0.1, 0.1]` causing nodes `0` and `1` to fail simultaneously. -/
def witnessLoad : Fin 4 → ℝ := ![0.8, 0.8, 0.1, 0.1]

/-- Stage 1 lossless optimizer flow on `witnessAdj`. -/
def witnessStageOneQ : Fin 4 → Fin 4 → ℝ
  | 0, 2 => 0.8
  | 1, 3 => 0.8
  | _, _ => 0

/-- Stage 2 optimal flow on `witnessAdj` with tolerance `δ = 0.1` achieving `η⋆ = 0.85`. -/
def witnessStageTwoQ : Fin 4 → Fin 4 → ℝ
  | 0, 2 => 0.75
  | 1, 3 => 0.75
  | _, _ => 0

/-- Stage 2 optimal unserved loads `[0.05, 0.05, 0, 0]` on `witnessAdj`. -/
def witnessStageTwoS : Fin 4 → ℝ := ![0.05, 0.05, 0, 0]

private lemma witness_activeReceivers_zero :
    activeReceivers witnessAdj {2, 3} 0 = {2} := by
  ext j
  fin_cases j <;> simp [witnessAdj]

private lemma witness_activeReceivers_one :
    activeReceivers witnessAdj {2, 3} 1 = {2, 3} := by
  ext j
  fin_cases j <;> simp [witnessAdj]

private lemma witness_receiverSources_two :
    receiverSources witnessAdj {0, 1} 2 = {0, 1} := by
  ext i
  fin_cases i <;> simp [witnessAdj]

private lemma witness_receiverSources_three :
    receiverSources witnessAdj {0, 1} 3 = {1} := by
  ext i
  fin_cases i <;> simp [witnessAdj]

/-- **Joint intended-domain non-vacuity witness**: on a connected `Fin 4` network with `c > 0`,
two nodes (`0` and `1`) fail simultaneously while sharing surviving neighbor `2`, Stage 1 is
feasible with optimal value `σ⋆ = 0`, Stage 2 attains `η⋆ = 0.85 ≤ 1` for `δ = 0.1` (while
equal redistribution overflows node `2`), and post-redistribution nominal updates remain
failure-free forever. -/
theorem sharedReceiver_control_witness :
    let A0 : Finset (Fin 4) := Finset.univ
    let S := surviving A0 witnessLoad witnessCap
    let F := newlyFailed A0 witnessLoad witnessCap
    let P0 := initialTransfer witnessAdjMat (1 / 6)
    let xhat := intermediateLoad P0 S F witnessLoad
    let B := survivingBlock (topologyUpdate P0 S F) S
    let cS : ↥S → ℝ := fun i ↦ witnessCap i.1
    F = {0, 1} ∧
      S = {2, 3} ∧
      (2 : Fin 4) ∈ activeReceivers witnessAdj S 0 ∩ activeReceivers witnessAdj S 1 ∧
      (∀ i, 0 < witnessCap i) ∧
      P0 ∈ _root_.doublyStochastic ℝ (Fin 4) ∧
      B ∈ _root_.doublyStochastic ℝ ↥S ∧
      Bᵀ *ᵥ cS = cS ∧
      IsStageOneOptimal witnessAdj S F xhat witnessLoad witnessCap witnessStageOneQ 0 ∧
      maxCutDeficiency witnessAdj S F witnessLoad (residualCap witnessCap xhat) = 0 ∧
      IsStageTwoOptimal witnessAdj S F xhat witnessLoad witnessCap 0 0.1
        witnessStageTwoQ witnessStageTwoS 0.85 ∧
      witnessCap 2 < stateUpdate xhat witnessAdj S F (equalRedist witnessAdj S F witnessLoad) 2 ∧
      (∀ y : ℕ → Fin 4 → ℝ,
        y 0 = stateUpdate xhat witnessAdj S F witnessStageTwoQ →
        (∀ h, y (h + 1) = nominalStep (topologyUpdate P0 S F) (y h)) →
        ∀ h, newlyFailed S (y h) witnessCap = ∅) := by
  intro A0 S F P0 xhat B cS
  have hF : F = {0, 1} := by
    ext i
    fin_cases i <;> simp only [F, A0, mem_newlyFailed, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, witnessLoad, witnessCap] <;> norm_num
  have hS : S = {2, 3} := by
    ext i
    fin_cases i <;> simp only [S, A0, mem_surviving, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, witnessLoad, witnessCap] <;> norm_num
  have hc_pos : ∀ i, 0 < witnessCap i := by
    intro i
    fin_cases i <;> dsimp [witnessCap] <;> norm_num
  have hA_nonneg : ∀ i j, 0 ≤ witnessAdjMat i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [witnessAdjMat, witnessAdj]
  have hA_sym : witnessAdjMatᵀ = witnessAdjMat := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [witnessAdjMat, witnessAdj]
  have hbound : ∀ i, (1 / 6 : ℝ) * ∑ j, witnessAdjMat i j ≤ 1 := by
    intro i
    fin_cases i <;> simp only [witnessAdjMat, Matrix.of_apply, Fin.sum_univ_four,
      witnessAdj] <;> norm_num
  have hP0_ds : P0 ∈ _root_.doublyStochastic ℝ (Fin 4) :=
    initialTransfer_mem_doublyStochastic hA_nonneg hA_sym (by norm_num) hbound
  have hP0_rs : P0 ∈ Matrix.rowStochastic ℝ (Fin 4) :=
    (_root_.mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic.mp hP0_ds).1
  have hP0_sym : P0ᵀ = P0 := initialTransfer_transpose hA_sym (1 / 6)
  have hdisj : Disjoint S F := by
    rw [hS, hF]
    decide
  have hzero : ∀ i ∈ S, ∀ j ∉ S ∪ F, P0 i j = 0 := by
    intro i _ j hj
    have hj_univ : j ∈ ({2, 3} : Finset (Fin 4)) ∪ {0, 1} := by
      fin_cases j <;> decide
    rw [hS, hF] at hj
    exact absurd hj_univ hj
  have hB_ds : B ∈ _root_.doublyStochastic ℝ ↥S :=
    survivingBlock_topologyUpdate_mem_doublyStochastic hP0_rs hP0_sym hdisj hzero
  have hcS_unif : cS = fun _ ↦ (1 : ℝ) := by
    ext ⟨i, hi⟩
    rw [hS] at hi
    fin_cases i <;> simp [cS, witnessCap] at hi ⊢
  have hBc : Bᵀ *ᵥ cS = cS := by
    rw [hcS_unif]
    exact uniform_cap_doublyStochastic_mulVec_eq hB_ds 1
  have hxhat2 : xhat 2 = 0.1 := by
    dsimp only [xhat]
    rw [intermediateLoad_apply, Fin.sum_univ_four, hS, hF,
      topologyUpdate_apply_not_mem_offDiag P0 _ _ (by decide) (by decide),
      topologyUpdate_apply_not_mem_offDiag P0 _ _ (by decide) (by decide),
      topologyUpdate_apply_surviving_diag P0 _ _ (by decide),
      topologyUpdate_apply_surviving_offDiag P0 _ _ (by decide) (by decide) (by decide),
      Finset.sum_pair (show (0 : Fin 4) ≠ 1 by decide)]
    dsimp only [P0]
    rw [initialTransfer_apply_same, initialTransfer_apply_of_ne _ _ (by decide),
      initialTransfer_apply_of_ne _ _ (by decide),
      initialTransfer_apply_of_ne _ _ (by decide)]
    simp only [Fin.sum_univ_four, witnessAdjMat, Matrix.of_apply, witnessAdj, witnessLoad]
    norm_num
  have hxhat3 : xhat 3 = 0.1 := by
    dsimp only [xhat]
    rw [intermediateLoad_apply, Fin.sum_univ_four, hS, hF,
      topologyUpdate_apply_not_mem_offDiag P0 _ _ (by decide) (by decide),
      topologyUpdate_apply_not_mem_offDiag P0 _ _ (by decide) (by decide),
      topologyUpdate_apply_surviving_offDiag P0 _ _ (by decide) (by decide) (by decide),
      topologyUpdate_apply_surviving_diag P0 _ _ (by decide),
      Finset.sum_pair (show (0 : Fin 4) ≠ 1 by decide)]
    dsimp only [P0]
    rw [initialTransfer_apply_of_ne _ _ (by decide), initialTransfer_apply_same,
      initialTransfer_apply_of_ne _ _ (by decide),
      initialTransfer_apply_of_ne _ _ (by decide)]
    simp only [Fin.sum_univ_four, witnessAdjMat, Matrix.of_apply, witnessAdj, witnessLoad]
    norm_num
  have hx_nonneg : ∀ i ∈ F, 0 ≤ witnessLoad i := by
    intro i _
    fin_cases i <;> dsimp [witnessLoad] <;> norm_num
  have hxhat_le : ∀ j ∈ S, xhat j ≤ witnessCap j := by
    intro j hj
    rw [hS] at hj
    fin_cases j <;> dsimp
    · simp at hj
    · simp at hj
    · rw [hxhat2]
      dsimp [witnessCap]
      norm_num
    · rw [hxhat3]
      dsimp [witnessCap]
      norm_num
  have h1_feas :
      StageOneFeasible witnessAdj S F xhat witnessLoad witnessCap witnessStageOneQ 0 := by
    rw [stageOneFeasible_iff, hS, hF]
    refine ⟨fun i j ↦ ?_, fun _ ↦ le_refl 0, fun i hi ↦ ?_, fun j hj ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp only [witnessStageOneQ] <;> norm_num
    · fin_cases i <;> dsimp
      · rw [witness_activeReceivers_zero]
        simp [witnessStageOneQ, witnessLoad]
      · rw [witness_activeReceivers_one]
        simp [witnessStageOneQ, witnessLoad]
      · simp at hi
      · simp at hi
    · fin_cases j <;> dsimp
      · simp at hj
      · simp at hj
      · rw [stateUpdate_apply_mem _ _ _ _ _ (by decide), witness_receiverSources_two, hxhat2,
          Finset.sum_pair (show (0 : Fin 4) ≠ 1 by decide)]
        dsimp [witnessStageOneQ, witnessCap]
        norm_num
      · rw [stateUpdate_apply_mem _ _ _ _ _ (by decide), witness_receiverSources_three, hxhat3,
          Finset.sum_singleton]
        dsimp [witnessStageOneQ, witnessCap]
        norm_num
  have h1_opt :
      IsStageOneOptimal witnessAdj S F xhat witnessLoad witnessCap witnessStageOneQ 0 := by
    refine ⟨h1_feas, fun q' s' h' ↦ ?_⟩
    simp only [Pi.zero_apply, Finset.sum_const_zero]
    exact Finset.sum_nonneg fun i _ ↦ h'.s_nonneg i
  have hσ0 : maxCutDeficiency witnessAdj S F witnessLoad (residualCap witnessCap xhat) = 0 := by
    rw [← h1_opt.sum_shed_eq hdisj hx_nonneg hxhat_le]
    simp
  have h2_feas :
      StageTwoFeasible witnessAdj S F xhat witnessLoad witnessCap 0 0.1
        witnessStageTwoQ witnessStageTwoS 0.85 := by
    rw [stageTwoFeasible_iff, hS, hF]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun i hi ↦ ?_, fun j hj ↦ ?_, ?_, by norm_num⟩
    · fin_cases i <;> fin_cases j <;> simp only [witnessStageTwoQ] <;> norm_num
    · fin_cases i <;> dsimp [witnessStageTwoS] <;> norm_num
    · fin_cases i <;> dsimp
      · rw [witness_activeReceivers_zero, Finset.sum_singleton]
        dsimp [witnessStageTwoQ, witnessStageTwoS, witnessLoad]
        norm_num
      · rw [witness_activeReceivers_one, Finset.sum_pair (show (2 : Fin 4) ≠ 3 by decide)]
        dsimp [witnessStageTwoQ, witnessStageTwoS, witnessLoad]
        norm_num
      · simp at hi
      · simp at hi
    · fin_cases j <;> dsimp
      · simp at hj
      · simp at hj
      · rw [stateUpdate_apply_mem _ _ _ _ _ (by decide), witness_receiverSources_two, hxhat2,
          Finset.sum_pair (show (0 : Fin 4) ≠ 1 by decide)]
        dsimp [witnessStageTwoQ, witnessCap]
        norm_num
      · rw [stateUpdate_apply_mem _ _ _ _ _ (by decide), witness_receiverSources_three, hxhat3,
          Finset.sum_singleton]
        dsimp [witnessStageTwoQ, witnessCap]
        norm_num
    · rw [Finset.sum_pair (show (0 : Fin 4) ≠ 1 by decide)]
      dsimp [witnessStageTwoS]
      norm_num
  have h2_opt :
      IsStageTwoOptimal witnessAdj S F xhat witnessLoad witnessCap 0 0.1
        witnessStageTwoQ witnessStageTwoS 0.85 := by
    refine ⟨h2_feas, fun q' s' η' h' ↦ ?_⟩
    have hbal0 := h'.balance (show (0 : Fin 4) ∈ F by rw [hF]; decide)
    have hbal1 := h'.balance (show (1 : Fin 4) ∈ F by rw [hF]; decide)
    rw [hS, witness_activeReceivers_zero, Finset.sum_singleton] at hbal0
    rw [hS, witness_activeReceivers_one,
      Finset.sum_pair (show (2 : Fin 4) ≠ 3 by decide)] at hbal1
    have hutil2 := h'.le_util (show (2 : Fin 4) ∈ S by rw [hS]; decide)
    have hutil3 := h'.le_util (show (3 : Fin 4) ∈ S by rw [hS]; decide)
    rw [stateUpdate_apply_mem _ _ _ _ _ (by rw [hS]; decide), hF,
      witness_receiverSources_two, Finset.sum_pair (show (0 : Fin 4) ≠ 1 by decide),
      hxhat2] at hutil2
    rw [stateUpdate_apply_mem _ _ _ _ _ (by rw [hS]; decide), hF,
      witness_receiverSources_three, Finset.sum_singleton, hxhat3] at hutil3
    have hs_sum := h'.sum_shed_le
    rw [hF, Finset.sum_pair (show (0 : Fin 4) ≠ 1 by decide), zero_add] at hs_sum
    have hl0 : witnessLoad 0 = 0.8 := by simp [witnessLoad]
    have hl1 : witnessLoad 1 = 0.8 := by simp [witnessLoad]
    have hc2 : witnessCap 2 = 1 := by simp [witnessCap]
    have hc3 : witnessCap 3 = 1 := by simp [witnessCap]
    rw [hl0] at hbal0
    rw [hl1] at hbal1
    rw [hc2] at hutil2
    rw [hc3] at hutil3
    linarith
  have heq0 : equalRedist witnessAdj S F witnessLoad 0 2 = 0.8 := by
    rw [equalRedist_def, hS, hF, witness_activeReceivers_zero]
    simp [witnessLoad]
  have heq1 : equalRedist witnessAdj S F witnessLoad 1 2 = 0.4 := by
    rw [equalRedist_def, hS, hF, witness_activeReceivers_one]
    simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, and_self,
      ↓reduceIte, witnessLoad]
    have hcard : (({2, 3} : Finset (Fin 4)).card : ℝ) = 2 := by norm_num
    rw [hcard]
    norm_num
  have heq_ovf :
      witnessCap 2 <
        stateUpdate xhat witnessAdj S F (equalRedist witnessAdj S F witnessLoad) 2 := by
    rw [stateUpdate_apply_mem _ _ _ _ _ (by rw [hS]; decide), hF,
      witness_receiverSources_two, Finset.sum_pair (show (0 : Fin 4) ≠ 1 by decide),
      hxhat2, ← hF, heq0, heq1]
    dsimp [witnessCap]
    norm_num
  have hshared :
      (2 : Fin 4) ∈ activeReceivers witnessAdj S 0 ∩ activeReceivers witnessAdj S 1 := by
    rw [hS, witness_activeReceivers_zero, witness_activeReceivers_one]
    decide
  have hstop_fn :
      ∀ y : ℕ → Fin 4 → ℝ,
        y 0 = stateUpdate xhat witnessAdj S F witnessStageTwoQ →
        (∀ h, y (h + 1) = nominalStep (topologyUpdate P0 S F) (y h)) →
        ∀ h, newlyFailed S (y h) witnessCap = ∅ := by
    intro y hy0 hystep h
    have hxS_nonneg : ∀ i ∈ S, 0 ≤ witnessLoad i := by
      intro i hi
      rw [hS] at hi
      fin_cases i <;> simp [witnessLoad] at hi ⊢ <;> norm_num
    have hcS_pos : ∀ i ∈ S, 0 < witnessCap i := fun i _ ↦ hc_pos i
    exact no_additional_failures_after_stageTwo hP0_rs hdisj hzero hxS_nonneg hcS_pos hBc
      h2_feas (by norm_num) y hy0 hystep h
  exact ⟨hF, hS, hshared, hc_pos, hP0_ds, hB_ds, hBc, h1_opt, hσ0, h2_opt, heq_ovf, hstop_fn⟩

end SectionFive

end CascadingFailure
