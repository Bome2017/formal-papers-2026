module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Prasad Vilas Chanekar, Bala Kameshwar Poolla, and Jorge Cortés, "Gramian-Informed Framework for
Edge Flow Network Analysis Against Nodal Attacks", arXiv:2609.06897,
https://arxiv.org/abs/2609.06897. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2609_06897.DirectedLineDiscrete

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Discrete-Time Directed Line Networks: Impulse-Train Sensitivity and Step Benchmark

This module formalizes the discrete-time directed line network impulse-train (finite-duration
step) first-order sensitivity analysis (Theorem 8) and the Section V-A 7-node discrete step
vulnerability benchmark (Table III) from Sections IV-A and V-A of Prasad Vilas Chanekar, Bala
Kameshwar Poolla, and Jorge Cortés, "Gramian-Informed Framework for Edge Flow Network Analysis
Against Nodal Attacks" (`arXiv:2609.06897`), under standard Lean axioms and directly on the
canonical `discImpulseTrainState`, `discImpulseTrainFlow`, `discreteLineMatrix`, `linePathProd`,
`discGramian`, `discInfGramian`, and `sevenNodeLineWeights` definitions.

## Main declarations

- Impulse-train sensitivity vector, derivatives, and finite support:
  `Papers.arxiv_2609_06897.discLineStepSensitivity`,
  `Papers.arxiv_2609_06897.discLineStepSensitivity_def`,
  `Papers.arxiv_2609_06897.discLineStepSensitivity_zero`,
  `Papers.arxiv_2609_06897.discLineStepSensitivity_succ`,
  `Papers.arxiv_2609_06897.discImpulseTrainState_discreteLine_eq`,
  `Papers.arxiv_2609_06897.hasDerivAt_discImpulseTrainState_discreteLine`,
  `Papers.arxiv_2609_06897.deriv_discImpulseTrainState_discreteLine`,
  `Papers.arxiv_2609_06897.hasDerivAt_normEdgeFlow_discImpulseTrainState_discreteLine`,
  `Papers.arxiv_2609_06897.deriv_normEdgeFlow_discImpulseTrainState_discreteLine`,
  `Papers.arxiv_2609_06897.hasDerivAt_discImpulseTrainFlow_discreteLine`,
  `Papers.arxiv_2609_06897.deriv_discImpulseTrainFlow_discreteLine`,
  `Papers.arxiv_2609_06897.discLineStepSensitivity_succ_apply`,
  `Papers.arxiv_2609_06897.discLineStepSensitivity_eq_zero_of_gt`,
  `Papers.arxiv_2609_06897.summable_deriv_discImpulseTrainState_discreteLine_sq`,
  `Papers.arxiv_2609_06897.summable_deriv_discImpulseTrainFlow_discreteLine_sq`.
- Theorem 8:
  `Papers.arxiv_2609_06897.discLineStep_node_tsum_of_lt`,
  `Papers.arxiv_2609_06897.discLineStep_node_tsum_of_le`,
  `Papers.arxiv_2609_06897.discLineStep_node_tsum_of_le_exact`,
  `Papers.arxiv_2609_06897.discLineStepT1`,
  `Papers.arxiv_2609_06897.discLineStepT2`,
  `Papers.arxiv_2609_06897.discLineStepT3`,
  `Papers.arxiv_2609_06897.discLineStepT4`,
  `Papers.arxiv_2609_06897.discLineStepT1_eq`,
  `Papers.arxiv_2609_06897.discLineStepT2_eq`,
  `Papers.arxiv_2609_06897.discLineStepT3_add_T4_eq`,
  `Papers.arxiv_2609_06897.discLineStep_flow_tsum_of_succ_lt`,
  `Papers.arxiv_2609_06897.discLineStep_flow_tsum_of_succ_eq`,
  `Papers.arxiv_2609_06897.discLineStep_flow_tsum_of_le_simplified`,
  `Papers.arxiv_2609_06897.discLineStep_flow_tsum_of_le`,
  `Papers.arxiv_2609_06897.discLineStep_scaledFlow_tsum_of_le`.
- Section V-A 7-node discrete-time step benchmark:
  `Papers.arxiv_2609_06897.sevenNodeLine_step_node_0_2`,
  `Papers.arxiv_2609_06897.sevenNodeLine_step_vm_0_edge01`,
  `Papers.arxiv_2609_06897.sevenNodeLine_step_vm_0_edge12`,
  `Papers.arxiv_2609_06897.sevenNodeLine_step_vm_1_edge01`,
  `Papers.arxiv_2609_06897.sevenNodeLine_step_vm_2_edge01`.

## Source correspondence

Compiled source `main.tex` (`arXiv:2609.06897`):
- `\label{thm-line-network-step-discrete}` (i): `discLineStep_node_tsum_of_lt`,
  `discLineStep_node_tsum_of_le`, `discLineStep_node_tsum_of_le_exact`.
- `\label{thm-line-network-step-discrete}` (ii): `discLineStepT1`, `discLineStepT2`,
  `discLineStepT3`, `discLineStepT4`, `discLineStepT1_eq`, `discLineStepT2_eq`,
  `discLineStepT3_add_T4_eq`, `discLineStep_flow_tsum_of_succ_lt`,
  `discLineStep_flow_tsum_of_succ_eq`, `discLineStep_flow_tsum_of_le_simplified`,
  `discLineStep_flow_tsum_of_le`, `discLineStep_scaledFlow_tsum_of_le`.
- `\label{table:VM-discrete-step}`: `sevenNodeLine_step_node_0_2`,
  `sevenNodeLine_step_vm_0_edge01`, `sevenNodeLine_step_vm_0_edge12`,
  `sevenNodeLine_step_vm_1_edge01`, `sevenNodeLine_step_vm_2_edge01`.

## Formalization Notes

In `\label{thm-line-network-step-discrete}` (ii) of `main.tex`, the
three branches for edge $i \to i + 1$ are written as $i < k - 1$, $i = k - 1$, and $i > k$,
omitting the boundary index $i = k$ (the outgoing edge $k \to k + 1$ from the attacked node).
Both the paper's proof and Table III (`\label{table:VM-discrete-step}`, entry $\mathrm{VM}_{12}$
for $k = 1$) evaluate $i = k$ using the third formula $\mathcal{T}_1 + \mathcal{T}_2 -
2\mathcal{T}_3 - 2\mathcal{T}_4$, which holds uniformly for all $k \le i$ and all $N \in
\mathbb{N}$. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2609_06897

open scoped Matrix

/-! ### Impulse-train sensitivity vector, derivatives, and finite support -/

section DiscreteLineStepSensitivity

/-- Explicit first-order sensitivity vector $\partial x(t) / \partial u$ of the discrete-time
directed line network under an impulse train at node $k$ active on $s = 0, 1, \dots, N$. -/
def discLineStepSensitivity (n : ℕ) (w : ℕ → ℝ) (k : Fin n) (N t : ℕ) : Fin n → ℝ :=
  ∑ s ∈ Finset.range (min t (N + 1)),
    (discreteLineMatrix n w ^ (t - 1 - s)) *ᵥ Pi.single k (1 : ℝ)

/-- Definitional unfolding of `discLineStepSensitivity`. -/
theorem discLineStepSensitivity_def (n : ℕ) (w : ℕ → ℝ) (k : Fin n) (N t : ℕ) :
    discLineStepSensitivity n w k N t =
      ∑ s ∈ Finset.range (min t (N + 1)),
        (discreteLineMatrix n w ^ (t - 1 - s)) *ᵥ Pi.single k (1 : ℝ) := by rfl

/-- At $t = 0$, the state is independent of `u`, so `discLineStepSensitivity` vanishes. -/
@[simp, grind =]
theorem discLineStepSensitivity_zero (n : ℕ) (w : ℕ → ℝ) (k : Fin n) (N : ℕ) :
    discLineStepSensitivity n w k N 0 = 0 := by
  simp [discLineStepSensitivity]

/-- One-step recurrence for `discLineStepSensitivity`. -/
theorem discLineStepSensitivity_succ (n : ℕ) (w : ℕ → ℝ) (k : Fin n) (N t : ℕ) :
    discLineStepSensitivity n w k N (t + 1) =
      discreteLineMatrix n w *ᵥ discLineStepSensitivity n w k N t +
        (if t ≤ N then Pi.single k (1 : ℝ) else 0) := by
  rw [discLineStepSensitivity_def, discLineStepSensitivity_def, Matrix.mulVec_sum]
  have hterm : ∀ s ∈ Finset.range (min t (N + 1)),
      discreteLineMatrix n w *ᵥ ((discreteLineMatrix n w ^ (t - 1 - s)) *ᵥ Pi.single k (1 : ℝ)) =
        (discreteLineMatrix n w ^ (t - s)) *ᵥ Pi.single k (1 : ℝ) := by
    intro s hs
    rw [Finset.mem_range, lt_min_iff] at hs
    rw [Matrix.mulVec_mulVec, ← pow_succ']
    congr 2
    omega
  rw [Finset.sum_congr rfl hterm]
  by_cases h : t ≤ N
  · have hmin1 : min (t + 1) (N + 1) = t + 1 := Nat.min_eq_left (by omega)
    have hmin2 : min t (N + 1) = t := Nat.min_eq_left (by omega)
    rw [ite_eq_left h, hmin1, hmin2, Finset.sum_range_succ,
      Nat.add_sub_cancel, Nat.sub_self, pow_zero, Matrix.one_mulVec]
  · have hmin1 : min (t + 1) (N + 1) = N + 1 := Nat.min_eq_right (by omega)
    have hmin2 : min t (N + 1) = N + 1 := Nat.min_eq_right (by omega)
    rw [ite_eq_right h, hmin1, hmin2, add_zero]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [Nat.add_sub_cancel]

/-- Affine decomposition of `discImpulseTrainState` in the input magnitude `u` on a directed line
network: $x(t) = A^t x_0 + u \cdot (\partial x(t)/\partial u)$. -/
theorem discImpulseTrainState_discreteLine_eq (n : ℕ) (w : ℕ → ℝ) (k : Fin n) (x₀ : Fin n → ℝ)
    (N : ℕ) (u : ℝ) (t : ℕ) :
    discImpulseTrainState (discreteLineMatrix n w) k x₀ N u t =
      (discreteLineMatrix n w ^ t) *ᵥ x₀ + u • discLineStepSensitivity n w k N t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [discImpulseTrainState_succ, ih, discLineStepSensitivity_succ, Matrix.mulVec_add,
      Matrix.mulVec_mulVec, ← pow_succ', Matrix.mulVec_smul, smul_add, add_assoc]
    split_ifs <;> simp

/-- Exact derivative `HasDerivAt` of `discImpulseTrainState` with respect to `u` on a directed
line network. -/
theorem hasDerivAt_discImpulseTrainState_discreteLine (n : ℕ) (w : ℕ → ℝ) (k : Fin n)
    (x₀ : Fin n → ℝ) (N : ℕ) (u : ℝ) (t : ℕ) (i : Fin n) :
    HasDerivAt (fun v ↦ discImpulseTrainState (discreteLineMatrix n w) k x₀ N v t i)
      (discLineStepSensitivity n w k N t i) u := by
  have hfun : (fun v ↦ discImpulseTrainState (discreteLineMatrix n w) k x₀ N v t i) =
      fun v ↦ ((discreteLineMatrix n w ^ t) *ᵥ x₀) i +
        v * discLineStepSensitivity n w k N t i := by
    ext v
    simp [discImpulseTrainState_discreteLine_eq]
  rw [hfun]
  have hd := (hasDerivAt_id u).mul_const (discLineStepSensitivity n w k N t i)
  rw [one_mul] at hd
  exact hd.const_add (((discreteLineMatrix n w ^ t) *ᵥ x₀) i)

/-- The derivative of `discImpulseTrainState` with respect to the input magnitude `u` equals
`discLineStepSensitivity`. -/
theorem deriv_discImpulseTrainState_discreteLine (n : ℕ) (w : ℕ → ℝ) (k : Fin n)
    (x₀ : Fin n → ℝ) (N : ℕ) (u : ℝ) (t : ℕ) (i : Fin n) :
    deriv (fun v ↦ discImpulseTrainState (discreteLineMatrix n w) k x₀ N v t i) u =
      discLineStepSensitivity n w k N t i :=
  (hasDerivAt_discImpulseTrainState_discreteLine n w k x₀ N u t i).deriv

/-- Exact `HasDerivAt` for the normalized edge flow $\widetilde{F}_{ij}(t) = x_i(t) - x_j(t)$
under `discImpulseTrainState` with respect to `u`. -/
theorem hasDerivAt_normEdgeFlow_discImpulseTrainState_discreteLine (n : ℕ) (w : ℕ → ℝ)
    (k : Fin n) (x₀ : Fin n → ℝ) (N : ℕ) (u : ℝ) (t : ℕ) (i j : Fin n) :
    HasDerivAt
      (fun v ↦ normEdgeFlow i j (discImpulseTrainState (discreteLineMatrix n w) k x₀ N v t))
      (discLineStepSensitivity n w k N t i - discLineStepSensitivity n w k N t j) u := by
  simpa only [normEdgeFlow_def] using
    (hasDerivAt_discImpulseTrainState_discreteLine n w k x₀ N u t i).fun_sub
      (hasDerivAt_discImpulseTrainState_discreteLine n w k x₀ N u t j)

/-- The derivative of the normalized edge flow `normEdgeFlow i j` along `discImpulseTrainState`
with respect to `u` equals the difference of node sensitivities. -/
theorem deriv_normEdgeFlow_discImpulseTrainState_discreteLine (n : ℕ) (w : ℕ → ℝ) (k : Fin n)
    (x₀ : Fin n → ℝ) (N : ℕ) (u : ℝ) (t : ℕ) (i j : Fin n) :
    deriv (fun v ↦ normEdgeFlow i j (discImpulseTrainState (discreteLineMatrix n w) k x₀ N v t))
        u =
      discLineStepSensitivity n w k N t i - discLineStepSensitivity n w k N t j :=
  (hasDerivAt_normEdgeFlow_discImpulseTrainState_discreteLine n w k x₀ N u t i j).deriv

/-- Exact `HasDerivAt` for the scaled edge flow `discImpulseTrainFlow` with respect to `u`. -/
theorem hasDerivAt_discImpulseTrainFlow_discreteLine (n : ℕ) (w : ℕ → ℝ) (α : ℝ)
    (i j k : Fin n) (x₀ : Fin n → ℝ) (N : ℕ) (u : ℝ) (t : ℕ) :
    HasDerivAt (fun v ↦ discImpulseTrainFlow (discreteLineMatrix n w) α i j k x₀ N v t)
      (α * (discLineStepSensitivity n w k N t i - discLineStepSensitivity n w k N t j)) u := by
  have hfun : (fun v ↦ discImpulseTrainFlow (discreteLineMatrix n w) α i j k x₀ N v t) =
      fun v ↦ α *
        normEdgeFlow i j (discImpulseTrainState (discreteLineMatrix n w) k x₀ N v t) := by
    ext v
    rw [discImpulseTrainFlow_def, edgeFlow_def, normEdgeFlow_def]
  rw [hfun]
  exact
    (hasDerivAt_normEdgeFlow_discImpulseTrainState_discreteLine n w k x₀ N u t i j).const_mul α

/-- The derivative of `discImpulseTrainFlow` with respect to `u` equals $\alpha$ times the
difference of node sensitivities. -/
theorem deriv_discImpulseTrainFlow_discreteLine (n : ℕ) (w : ℕ → ℝ) (α : ℝ) (i j k : Fin n)
    (x₀ : Fin n → ℝ) (N : ℕ) (u : ℝ) (t : ℕ) :
    deriv (fun v ↦ discImpulseTrainFlow (discreteLineMatrix n w) α i j k x₀ N v t) u =
      α * (discLineStepSensitivity n w k N t i - discLineStepSensitivity n w k N t j) :=
  (hasDerivAt_discImpulseTrainFlow_discreteLine n w α i j k x₀ N u t).deriv

/-- Closed-form coordinate evaluation of `discLineStepSensitivity` at time $t + 1$: the
sensitivity at node $i$ equals $\rho_{ki}$ during $i - k \le t \le i - k + N$ (for $k \le i$)
and vanishes outside it. -/
theorem discLineStepSensitivity_succ_apply (n : ℕ) (w : ℕ → ℝ) (k : Fin n) (N t : ℕ) (i : Fin n) :
    discLineStepSensitivity n w k N (t + 1) i =
      if k.val ≤ i.val ∧ i.val ≤ k.val + t ∧ k.val + t ≤ i.val + N then
        linePathProd w k.val i.val
      else 0 := by
  rw [discLineStepSensitivity_def, Finset.sum_apply]
  simp only [Nat.add_sub_cancel, discreteLineMatrix_pow_mulVec_single_apply]
  by_cases h : k.val ≤ i.val ∧ i.val ≤ k.val + t ∧ k.val + t ≤ i.val + N
  · rcases h with ⟨hki, hit, hN⟩
    have htrue : k.val ≤ i.val ∧ i.val ≤ k.val + t ∧ k.val + t ≤ i.val + N := ⟨hki, hit, hN⟩
    rw [ite_eq_left htrue, Finset.sum_eq_single (k.val + t - i.val)]
    · have hs0 : i.val = k.val + (t - (k.val + t - i.val)) := by omega
      rw [ite_eq_left hs0]
    · intro s hs hne
      rw [Finset.mem_range, lt_min_iff] at hs
      have hne' : i.val ≠ k.val + (t - s) := by omega
      rw [ite_eq_right hne']
    · intro hmem
      exact (hmem (Finset.mem_range.mpr (lt_min (by omega) (by omega)))).elim
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    rw [Finset.mem_range, lt_min_iff] at hs
    have hne' : i.val ≠ k.val + (t - s) := by omega
    rw [ite_eq_right hne']

/-- Finite support of the impulse-train sensitivity: for $t > N + n$, every impulse has exited the
$n$-node directed line, so `discLineStepSensitivity n w k N t = 0`. -/
theorem discLineStepSensitivity_eq_zero_of_gt (n : ℕ) (w : ℕ → ℝ) (k : Fin n) (N : ℕ) {t : ℕ}
    (ht : N + n < t) :
    discLineStepSensitivity n w k N t = 0 := by
  rw [discLineStepSensitivity_def]
  refine Finset.sum_eq_zero fun s hs ↦ ?_
  rw [Finset.mem_range, lt_min_iff] at hs
  rw [discreteLineMatrix_pow_eq_zero_of_ge n w (by omega), Matrix.zero_mulVec]

/-- Summability of the squared node sensitivity series over $t = 1, 2, \dots$. -/
theorem summable_deriv_discImpulseTrainState_discreteLine_sq (n : ℕ) (w : ℕ → ℝ) (k : Fin n)
    (x₀ : Fin n → ℝ) (N : ℕ) (u : ℝ) (i : Fin n) :
    Summable fun t : ℕ ↦
      (deriv (fun v ↦ discImpulseTrainState (discreteLineMatrix n w) k x₀ N v (t + 1) i) u) ^
        2 := by
  simp_rw [deriv_discImpulseTrainState_discreteLine]
  refine summable_of_ne_finset_zero (s := Finset.range (N + n)) fun t ht ↦ ?_
  rw [Finset.mem_range, not_lt] at ht
  have hz := discLineStepSensitivity_eq_zero_of_gt n w k N (t := t + 1) (by omega)
  simp [hz]

/-- Summability of the squared scaled edge-flow sensitivity series over $t = 1, 2, \dots$. -/
theorem summable_deriv_discImpulseTrainFlow_discreteLine_sq (n : ℕ) (w : ℕ → ℝ) (α : ℝ)
    (i j k : Fin n) (x₀ : Fin n → ℝ) (N : ℕ) (u : ℝ) :
    Summable fun t : ℕ ↦
      (deriv (fun v ↦ discImpulseTrainFlow (discreteLineMatrix n w) α i j k x₀ N v (t + 1)) u) ^
        2 := by
  simp_rw [deriv_discImpulseTrainFlow_discreteLine]
  refine summable_of_ne_finset_zero (s := Finset.range (N + n)) fun t ht ↦ ?_
  rw [Finset.mem_range, not_lt] at ht
  have hz := discLineStepSensitivity_eq_zero_of_gt n w k N (t := t + 1) (by omega)
  simp [hz]

end DiscreteLineStepSensitivity

/-! ### Theorem 8 Part (i): Node sensitivity series and Gramian-sum identities -/

section DiscreteLineStepNode

/-- Theorem 8(i), upstream case ($i < k$): the infinite-horizon squared node sensitivity sum
vanishes identically. -/
theorem discLineStep_node_tsum_of_lt (n : ℕ) (w : ℕ → ℝ) (k : Fin n) (x₀ : Fin n → ℝ) (N : ℕ)
    (u : ℝ) {i : Fin n} (hik : i.val < k.val) :
    (∑' t : ℕ,
        (deriv (fun v ↦ discImpulseTrainState (discreteLineMatrix n w) k x₀ N v (t + 1) i) u) ^
          2) = 0 := by
  simp_rw [deriv_discImpulseTrainState_discreteLine, discLineStepSensitivity_succ_apply]
  have hz : ∀ t : ℕ, (if k.val ≤ i.val ∧ i.val ≤ k.val + t ∧ k.val + t ≤ i.val + N then
      linePathProd w k.val i.val else 0) ^ 2 = 0 := fun t ↦ by
    have hf : ¬ (k.val ≤ i.val ∧ i.val ≤ k.val + t ∧ k.val + t ≤ i.val + N) := by omega
    rw [ite_eq_right hf, zero_pow (by norm_num)]
  simp_rw [hz, tsum_zero]

/-- Theorem 8(i), downstream case ($k \le i$) in simplified closed form:
$\sum_{t=1}^{\infty} (\partial x_i(t) / \partial u)^2 = (N + 1) \rho_{ki}^2$. -/
theorem discLineStep_node_tsum_of_le (n : ℕ) (w : ℕ → ℝ) (k : Fin n) (x₀ : Fin n → ℝ) (N : ℕ)
    (u : ℝ) {i : Fin n} (hki : k.val ≤ i.val) :
    (∑' t : ℕ,
        (deriv (fun v ↦ discImpulseTrainState (discreteLineMatrix n w) k x₀ N v (t + 1) i) u) ^
          2) =
      ((N : ℝ) + 1) * (linePathProd w k.val i.val) ^ 2 := by
  simp_rw [deriv_discImpulseTrainState_discreteLine, discLineStepSensitivity_succ_apply]
  let S : Finset ℕ := Finset.Icc (i.val - k.val) (i.val - k.val + N)
  rw [tsum_eq_sum (s := S)]
  · have hcongr : ∀ t ∈ S,
        (if k.val ≤ i.val ∧ i.val ≤ k.val + t ∧ k.val + t ≤ i.val + N then
          linePathProd w k.val i.val else 0) ^ 2 = (linePathProd w k.val i.val) ^ 2 := by
      intro t ht
      rw [Finset.mem_Icc] at ht
      have htrue : k.val ≤ i.val ∧ i.val ≤ k.val + t ∧ k.val + t ≤ i.val + N :=
        ⟨hki, by omega, by omega⟩
      rw [ite_eq_left htrue]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
    have hcard : S.card = N + 1 := by simp [S]; omega
    rw [hcard]
    push_cast
    ring
  · intro t ht
    rw [Finset.mem_Icc] at ht
    have hf : ¬ (k.val ≤ i.val ∧ i.val ≤ k.val + t ∧ k.val + t ≤ i.val + N) := by omega
    rw [ite_eq_right hf, zero_pow (by norm_num)]

/-- Theorem 8(i), downstream case ($k \le i$) in the explicit max-expression form
$(i + 1 + \max(N + k - i, 0) - \max(k, i - N)) \rho_{ki}^2$. -/
theorem discLineStep_node_tsum_of_le_exact (n : ℕ) (w : ℕ → ℝ) (k : Fin n) (x₀ : Fin n → ℝ)
    (N : ℕ) (u : ℝ) {i : Fin n} (hki : k.val ≤ i.val) :
    (∑' t : ℕ,
        (deriv (fun v ↦ discImpulseTrainState (discreteLineMatrix n w) k x₀ N v (t + 1) i) u) ^
          2) =
      (((i.val : ℤ) + 1 + max ((N : ℤ) + k.val - i.val) 0 -
        max (k.val : ℤ) ((i.val : ℤ) - N) : ℤ) : ℝ) * (linePathProd w k.val i.val) ^ 2 := by
  rw [discLineStep_node_tsum_of_le n w k x₀ N u hki]
  have hint : (i.val : ℤ) + 1 + max ((N : ℤ) + k.val - i.val) 0 -
      max (k.val : ℤ) ((i.val : ℤ) - N) = (N : ℤ) + 1 := by
    omega
  rw [hint]
  push_cast
  rfl

end DiscreteLineStepNode

/-! ### Theorem 8 Part (ii): Edge-flow sensitivity and $\mathcal{T}_1,\dots,\mathcal{T}_4$ -/

section DiscreteLineStepFlow

/-- First term $\mathcal{T}_1$ in Theorem 8(ii) for edge $i \to i + 1$ with input at node $k$. -/
def discLineStepT1 (w : ℕ → ℝ) {n : ℕ} (k i : Fin n) (N : ℕ) : ℝ :=
  (((i.val : ℤ) + 1 + max ((N : ℤ) + k.val - i.val) 0 -
    max (k.val : ℤ) ((i.val : ℤ) - N) : ℤ) : ℝ) * (linePathProd w k.val i.val) ^ 2

/-- Definitional unfolding of `discLineStepT1`. -/
theorem discLineStepT1_def (w : ℕ → ℝ) {n : ℕ} (k i : Fin n) (N : ℕ) :
    discLineStepT1 w k i N =
      (((i.val : ℤ) + 1 + max ((N : ℤ) + k.val - i.val) 0 -
        max (k.val : ℤ) ((i.val : ℤ) - N) : ℤ) : ℝ) * (linePathProd w k.val i.val) ^ 2 := by rfl

/-- Simplified evaluation of `discLineStepT1`: $\mathcal{T}_1 = (N + 1) \rho_{ki}^2$. -/
theorem discLineStepT1_eq (w : ℕ → ℝ) {n : ℕ} (k i : Fin n) (N : ℕ) :
    discLineStepT1 w k i N = ((N : ℝ) + 1) * (linePathProd w k.val i.val) ^ 2 := by
  rw [discLineStepT1_def]
  have hint : (i.val : ℤ) + 1 + max ((N : ℤ) + k.val - i.val) 0 -
      max (k.val : ℤ) ((i.val : ℤ) - N) = (N : ℤ) + 1 := by
    omega
  rw [hint]
  push_cast
  rfl

/-- Second term $\mathcal{T}_2$ in Theorem 8(ii) for edge $i \to i + 1$ with input at node $k$. -/
def discLineStepT2 (w : ℕ → ℝ) {n : ℕ} (k i : Fin n) (N : ℕ) : ℝ :=
  (((i.val : ℤ) + 2 + max ((N : ℤ) + k.val - i.val - 1) 0 -
    max (k.val : ℤ) ((i.val : ℤ) + 1 - N) : ℤ) : ℝ) * (linePathProd w k.val (i.val + 1)) ^ 2

/-- Definitional unfolding of `discLineStepT2`. -/
theorem discLineStepT2_def (w : ℕ → ℝ) {n : ℕ} (k i : Fin n) (N : ℕ) :
    discLineStepT2 w k i N =
      (((i.val : ℤ) + 2 + max ((N : ℤ) + k.val - i.val - 1) 0 -
        max (k.val : ℤ) ((i.val : ℤ) + 1 - N) : ℤ) : ℝ) *
        (linePathProd w k.val (i.val + 1)) ^ 2 := by rfl

/-- Simplified evaluation of `discLineStepT2`: $\mathcal{T}_2 = (N + 1) \rho_{k, i+1}^2$. -/
theorem discLineStepT2_eq (w : ℕ → ℝ) {n : ℕ} (k i : Fin n) (N : ℕ) :
    discLineStepT2 w k i N = ((N : ℝ) + 1) * (linePathProd w k.val (i.val + 1)) ^ 2 := by
  rw [discLineStepT2_def]
  have hint : (i.val : ℤ) + 2 + max ((N : ℤ) + k.val - i.val - 1) 0 -
      max (k.val : ℤ) ((i.val : ℤ) + 1 - N) = (N : ℤ) + 1 := by
    omega
  rw [hint]
  push_cast
  rfl

/-- Third term $\mathcal{T}_3$ in Theorem 8(ii) for edge $i \to i + 1$ with input at node $k$. -/
def discLineStepT3 (w : ℕ → ℝ) {n : ℕ} (k i : Fin n) (N : ℕ) : ℝ :=
  if (N : ℤ) < (i.val : ℤ) - k.val + 2 then 0
  else (((N : ℤ) + k.val - i.val - 1 : ℤ) : ℝ) *
    (linePathProd w k.val i.val) ^ 2 * linePathProd w i.val (i.val + 1)

/-- Definitional unfolding of `discLineStepT3`. -/
theorem discLineStepT3_def (w : ℕ → ℝ) {n : ℕ} (k i : Fin n) (N : ℕ) :
    discLineStepT3 w k i N =
      if (N : ℤ) < (i.val : ℤ) - k.val + 2 then 0
      else (((N : ℤ) + k.val - i.val - 1 : ℤ) : ℝ) *
        (linePathProd w k.val i.val) ^ 2 * linePathProd w i.val (i.val + 1) := by rfl

/-- Fourth term $\mathcal{T}_4$ in Theorem 8(ii) for edge $i \to i + 1$ with input at node $k$. -/
def discLineStepT4 (w : ℕ → ℝ) {n : ℕ} (k i : Fin n) (N : ℕ) : ℝ :=
  (((i.val : ℤ) + 1 - max ((i.val : ℤ) - N + 1) (k.val : ℤ) : ℤ) : ℝ) *
    (linePathProd w k.val i.val) ^ 2 * linePathProd w i.val (i.val + 1)

/-- Definitional unfolding of `discLineStepT4`. -/
theorem discLineStepT4_def (w : ℕ → ℝ) {n : ℕ} (k i : Fin n) (N : ℕ) :
    discLineStepT4 w k i N =
      (((i.val : ℤ) + 1 - max ((i.val : ℤ) - N + 1) (k.val : ℤ) : ℤ) : ℝ) *
        (linePathProd w k.val i.val) ^ 2 * linePathProd w i.val (i.val + 1) := by rfl

/-- Combined cross-term identity $\mathcal{T}_3 + \mathcal{T}_4 = N \rho_{ki}^2 w_i$. -/
theorem discLineStepT3_add_T4_eq (w : ℕ → ℝ) {n : ℕ} (k i : Fin n) (N : ℕ) :
    discLineStepT3 w k i N + discLineStepT4 w k i N =
      (N : ℝ) * (linePathProd w k.val i.val) ^ 2 * w i.val := by
  rw [discLineStepT3_def, discLineStepT4_def, linePathProd_succ_self]
  by_cases h : (N : ℤ) < (i.val : ℤ) - k.val + 2
  · rw [ite_eq_left h, zero_add]
    have hint : (i.val : ℤ) + 1 - max ((i.val : ℤ) - N + 1) (k.val : ℤ) = (N : ℤ) := by
      omega
    rw [hint]
    push_cast
    rfl
  · rw [ite_eq_right h]
    have hint : ((N : ℤ) + k.val - i.val - 1) +
        ((i.val : ℤ) + 1 - max ((i.val : ℤ) - N + 1) (k.val : ℤ)) = (N : ℤ) := by
      omega
    have hcast : (((N : ℤ) + k.val - i.val - 1 : ℤ) : ℝ) +
        (((i.val : ℤ) + 1 - max ((i.val : ℤ) - N + 1) (k.val : ℤ) : ℤ) : ℝ) = (N : ℝ) := by
      exact_mod_cast hint
    calc
      (((N : ℤ) + k.val - i.val - 1 : ℤ) : ℝ) * (linePathProd w k.val i.val) ^ 2 * w i.val +
          (((i.val : ℤ) + 1 - max ((i.val : ℤ) - N + 1) (k.val : ℤ) : ℤ) : ℝ) *
            (linePathProd w k.val i.val) ^ 2 * w i.val
        = ((((N : ℤ) + k.val - i.val - 1 : ℤ) : ℝ) +
            (((i.val : ℤ) + 1 - max ((i.val : ℤ) - N + 1) (k.val : ℤ) : ℤ) : ℝ)) *
            (linePathProd w k.val i.val) ^ 2 * w i.val := by ring
      _ = (N : ℝ) * (linePathProd w k.val i.val) ^ 2 * w i.val := by rw [hcast]

/-- Theorem 8(ii), upstream branch ($i + 1 < k$): the infinite-horizon squared normalized
edge-flow sensitivity sum vanishes. -/
theorem discLineStep_flow_tsum_of_succ_lt (n : ℕ) (w : ℕ → ℝ) (k : Fin n) (x₀ : Fin n → ℝ)
    (N : ℕ) (u : ℝ) {i j : Fin n} (hj : j.val = i.val + 1) (hjk : i.val + 1 < k.val) :
    (∑' t : ℕ,
        (deriv (fun v ↦ normEdgeFlow i j
          (discImpulseTrainState (discreteLineMatrix n w) k x₀ N v (t + 1))) u) ^ 2) = 0 := by
  simp_rw [deriv_normEdgeFlow_discImpulseTrainState_discreteLine,
    discLineStepSensitivity_succ_apply]
  have hz : ∀ t : ℕ,
      ((if k.val ≤ i.val ∧ i.val ≤ k.val + t ∧ k.val + t ≤ i.val + N then
          linePathProd w k.val i.val else 0) -
        (if k.val ≤ j.val ∧ j.val ≤ k.val + t ∧ k.val + t ≤ j.val + N then
          linePathProd w k.val j.val else 0)) ^ 2 = 0 := fun t ↦ by
    have hf1 : ¬ (k.val ≤ i.val ∧ i.val ≤ k.val + t ∧ k.val + t ≤ i.val + N) := by omega
    have hf2 : ¬ (k.val ≤ j.val ∧ j.val ≤ k.val + t ∧ k.val + t ≤ j.val + N) := by omega
    rw [ite_eq_right hf1, ite_eq_right hf2, sub_self, zero_pow (by norm_num)]
  simp_rw [hz, tsum_zero]

/-- Theorem 8(ii), incoming-edge branch ($j = i + 1 = k$):
$\sum_{t=1}^{\infty} (\partial \widetilde{F}_{ij}(t) / \partial u)^2 = N + 1$. -/
theorem discLineStep_flow_tsum_of_succ_eq (n : ℕ) (w : ℕ → ℝ) (k : Fin n) (x₀ : Fin n → ℝ)
    (N : ℕ) (u : ℝ) {i j : Fin n} (hj : j.val = i.val + 1) (hjk : i.val + 1 = k.val) :
    (∑' t : ℕ,
        (deriv (fun v ↦ normEdgeFlow i j
          (discImpulseTrainState (discreteLineMatrix n w) k x₀ N v (t + 1))) u) ^ 2) =
      (N : ℝ) + 1 := by
  have hjk' : j = k := Fin.ext (hj.trans hjk)
  subst hjk'
  have hcongr : ∀ t : ℕ,
      (deriv (fun v ↦ normEdgeFlow i j
        (discImpulseTrainState (discreteLineMatrix n w) j x₀ N v (t + 1))) u) ^ 2 =
      (deriv (fun v ↦ discImpulseTrainState (discreteLineMatrix n w) j x₀ N v (t + 1) j) u) ^
        2 := by
    intro t
    have hf : ¬ (j.val ≤ i.val ∧ i.val ≤ j.val + t ∧ j.val + t ≤ i.val + N) := by omega
    rw [deriv_normEdgeFlow_discImpulseTrainState_discreteLine,
      deriv_discImpulseTrainState_discreteLine, discLineStepSensitivity_succ_apply,
      ite_eq_right hf, zero_sub, neg_sq]
  simp_rw [hcongr]
  rw [discLineStep_node_tsum_of_le n w j x₀ N u le_rfl, linePathProd_self, one_pow, mul_one]

/-- Theorem 8(ii), downstream branch ($k \le i$, including $i = k$) in simplified closed form:
$\sum_{t=1}^{\infty} (\partial \widetilde{F}_{ij}(t) / \partial u)^2 =
(N + 1) \rho_{ki}^2 + (N + 1) \rho_{k, i+1}^2 - 2 N \rho_{ki}^2 w_i$. -/
theorem discLineStep_flow_tsum_of_le_simplified (n : ℕ) (w : ℕ → ℝ) (k : Fin n) (x₀ : Fin n → ℝ)
    (N : ℕ) (u : ℝ) {i j : Fin n} (hj : j.val = i.val + 1) (hki : k.val ≤ i.val) :
    (∑' t : ℕ,
        (deriv (fun v ↦ normEdgeFlow i j
          (discImpulseTrainState (discreteLineMatrix n w) k x₀ N v (t + 1))) u) ^ 2) =
      ((N : ℝ) + 1) * (linePathProd w k.val i.val) ^ 2 +
        ((N : ℝ) + 1) * (linePathProd w k.val (i.val + 1)) ^ 2 -
        2 * (N : ℝ) * (linePathProd w k.val i.val) ^ 2 * w i.val := by
  have hsq : ∀ t : ℕ,
      (deriv (fun v ↦ normEdgeFlow i j
        (discImpulseTrainState (discreteLineMatrix n w) k x₀ N v (t + 1))) u) ^ 2 =
      (deriv (fun v ↦ discImpulseTrainState (discreteLineMatrix n w) k x₀ N v (t + 1) i) u) ^ 2 +
        (deriv (fun v ↦ discImpulseTrainState (discreteLineMatrix n w) k x₀ N v (t + 1) j) u) ^
          2 -
        2 * (discLineStepSensitivity n w k N (t + 1) i *
          discLineStepSensitivity n w k N (t + 1) j) := by
    intro t
    rw [deriv_normEdgeFlow_discImpulseTrainState_discreteLine,
      deriv_discImpulseTrainState_discreteLine, deriv_discImpulseTrainState_discreteLine]
    ring
  have hsum_i := summable_deriv_discImpulseTrainState_discreteLine_sq n w k x₀ N u i
  have hsum_j := summable_deriv_discImpulseTrainState_discreteLine_sq n w k x₀ N u j
  have hsum_cross : Summable fun t : ℕ ↦
      discLineStepSensitivity n w k N (t + 1) i * discLineStepSensitivity n w k N (t + 1) j := by
    refine summable_of_ne_finset_zero (s := Finset.range (N + n)) fun t ht ↦ ?_
    rw [Finset.mem_range, not_lt] at ht
    have hz := discLineStepSensitivity_eq_zero_of_gt n w k N (t := t + 1) (by omega)
    simp [hz]
  simp_rw [hsq]
  rw [Summable.tsum_sub (hsum_i.add hsum_j) (hsum_cross.mul_left 2),
    Summable.tsum_add hsum_i hsum_j, tsum_mul_left,
    discLineStep_node_tsum_of_le n w k x₀ N u hki,
    discLineStep_node_tsum_of_le n w k x₀ N u (by omega), hj]
  have hcross : (∑' t : ℕ,
      discLineStepSensitivity n w k N (t + 1) i * discLineStepSensitivity n w k N (t + 1) j) =
      (N : ℝ) * (linePathProd w k.val i.val) ^ 2 * w i.val := by
    simp_rw [discLineStepSensitivity_succ_apply]
    let S : Finset ℕ := Finset.Icc (i.val - k.val + 1) (i.val - k.val + N)
    rw [tsum_eq_sum (s := S)]
    · have hcongr : ∀ t ∈ S,
          (if k.val ≤ i.val ∧ i.val ≤ k.val + t ∧ k.val + t ≤ i.val + N then
              linePathProd w k.val i.val else 0) *
            (if k.val ≤ j.val ∧ j.val ≤ k.val + t ∧ k.val + t ≤ j.val + N then
              linePathProd w k.val j.val else 0) =
            (linePathProd w k.val i.val) ^ 2 * w i.val := by
        intro t ht
        rw [Finset.mem_Icc] at ht
        have ht1 : k.val ≤ i.val ∧ i.val ≤ k.val + t ∧ k.val + t ≤ i.val + N :=
          ⟨hki, by omega, by omega⟩
        have ht2 : k.val ≤ j.val ∧ j.val ≤ k.val + t ∧ k.val + t ≤ j.val + N :=
          ⟨by omega, by omega, by omega⟩
        rw [ite_eq_left ht1, ite_eq_left ht2, hj, linePathProd_succ w hki]
        ring
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
      have hcard : S.card = N := by simp [S]
      rw [hcard]
      ring
    · intro t ht
      rw [Finset.mem_Icc] at ht
      by_cases h1 : k.val ≤ i.val ∧ i.val ≤ k.val + t ∧ k.val + t ≤ i.val + N
      · have h2 : ¬ (k.val ≤ j.val ∧ j.val ≤ k.val + t ∧ k.val + t ≤ j.val + N) := by omega
        rw [ite_eq_left h1, ite_eq_right h2, mul_zero]
      · rw [ite_eq_right h1, zero_mul]
  rw [hcross]
  ring

/-- Theorem 8(ii), downstream branch ($k \le i$, including $i = k$) in terms of
$\mathcal{T}_1, \mathcal{T}_2, \mathcal{T}_3, \mathcal{T}_4$. -/
theorem discLineStep_flow_tsum_of_le (n : ℕ) (w : ℕ → ℝ) (k : Fin n) (x₀ : Fin n → ℝ) (N : ℕ)
    (u : ℝ) {i j : Fin n} (hj : j.val = i.val + 1) (hki : k.val ≤ i.val) :
    (∑' t : ℕ,
        (deriv (fun v ↦ normEdgeFlow i j
          (discImpulseTrainState (discreteLineMatrix n w) k x₀ N v (t + 1))) u) ^ 2) =
      discLineStepT1 w k i N + discLineStepT2 w k i N -
        2 * discLineStepT3 w k i N - 2 * discLineStepT4 w k i N := by
  rw [discLineStep_flow_tsum_of_le_simplified n w k x₀ N u hj hki,
    discLineStepT1_eq, discLineStepT2_eq]
  have h34 := discLineStepT3_add_T4_eq w k i N
  linarith

/-- Scaled edge-flow sensitivity series $\sum_{t=1}^\infty (\partial F_{ij}(t)/\partial u)^2$ for
`discImpulseTrainFlow` with flow coefficient $\alpha$ along edge $i \to j$ ($j = i + 1$). -/
theorem discLineStep_scaledFlow_tsum_of_le (n : ℕ) (w : ℕ → ℝ) (α : ℝ) (k : Fin n)
    (x₀ : Fin n → ℝ) (N : ℕ) (u : ℝ) {i j : Fin n} (hj : j.val = i.val + 1)
    (hki : k.val ≤ i.val) :
    (∑' t : ℕ,
        (deriv (fun v ↦ discImpulseTrainFlow (discreteLineMatrix n w) α i j k x₀ N v (t + 1)) u) ^
          2) =
      α ^ 2 * (discLineStepT1 w k i N + discLineStepT2 w k i N -
        2 * discLineStepT3 w k i N - 2 * discLineStepT4 w k i N) := by
  have hcongr : ∀ t : ℕ,
      (deriv (fun v ↦ discImpulseTrainFlow (discreteLineMatrix n w) α i j k x₀ N v (t + 1)) u) ^
        2 =
      α ^ 2 *
        (deriv (fun v ↦ normEdgeFlow i j
          (discImpulseTrainState (discreteLineMatrix n w) k x₀ N v (t + 1))) u) ^ 2 := by
    intro t
    rw [deriv_discImpulseTrainFlow_discreteLine,
      deriv_normEdgeFlow_discImpulseTrainState_discreteLine]
    ring
  simp_rw [hcongr]
  rw [tsum_mul_left, discLineStep_flow_tsum_of_le n w k x₀ N u hj hki]

end DiscreteLineStepFlow

/-! ### Section V-A 7-node discrete-time step benchmark -/

section SevenNodeStepVerification

/-- Exact evaluation of the step-input node sensitivity sum at node $3$ (`i = 2`) for input at
node $1$ (`k = 0`) and $N = 5$ on the 7-node benchmark network:
$6 \cdot (0.7 \cdot 0.8)^2 = 1.8816$. -/
theorem sevenNodeLine_step_node_0_2 (x₀ : Fin 7 → ℝ) (u : ℝ) :
    (∑' t : ℕ,
        (deriv (fun v ↦ discImpulseTrainState (discreteLineMatrix 7 sevenNodeLineWeights) 0 x₀ 5 v
          (t + 1) 2) u) ^ 2) =
      18816 / 10000 := by
  rw [discLineStep_node_tsum_of_le 7 sevenNodeLineWeights 0 x₀ 5 u (by decide)]
  change ((5 : ℝ) + 1) * (linePathProd sevenNodeLineWeights 0 2) ^ 2 = 18816 / 10000
  rw [linePathProd_succ _ (by omega), linePathProd_succ_self]
  simp only [sevenNodeLineWeights_def]
  norm_num

/-- Exact symbolic Table III discrete step VM entry $\mathrm{VM}_{12}$ for input at node $1$
(`k = 0`, $i = k$ case) and $N = 5$: $0.7^2 \cdot 1.94 = 0.9506 \approx 0.95$. -/
theorem sevenNodeLine_step_vm_0_edge01 (x₀ : Fin 7 → ℝ) (u : ℝ) :
    (sevenNodeLineWeights 0) ^ 2 *
      (∑' t : ℕ,
        (deriv (fun v ↦ normEdgeFlow 0 1
          (discImpulseTrainState (discreteLineMatrix 7 sevenNodeLineWeights) 0 x₀ 5 v (t + 1)))
          u) ^ 2) =
      9506 / 10000 := by
  rw [discLineStep_flow_tsum_of_le_simplified 7 sevenNodeLineWeights 0 x₀ 5 u rfl le_rfl]
  change (sevenNodeLineWeights 0) ^ 2 *
    (((5 : ℝ) + 1) * (linePathProd sevenNodeLineWeights 0 0) ^ 2 +
      ((5 : ℝ) + 1) * (linePathProd sevenNodeLineWeights 0 1) ^ 2 -
      2 * (5 : ℝ) * (linePathProd sevenNodeLineWeights 0 0) ^ 2 * sevenNodeLineWeights 0) =
    9506 / 10000
  rw [linePathProd_self, linePathProd_succ_self]
  simp only [sevenNodeLineWeights_def]
  norm_num

/-- Exact symbolic Table III discrete step VM entry $\mathrm{VM}_{23}$ for input at node $1$
(`k = 0`, $k < i$ case) and $N = 5$: $0.8^2 \cdot 0.9016 = 0.577024 \approx 0.58$. -/
theorem sevenNodeLine_step_vm_0_edge12 (x₀ : Fin 7 → ℝ) (u : ℝ) :
    (sevenNodeLineWeights 1) ^ 2 *
      (∑' t : ℕ,
        (deriv (fun v ↦ normEdgeFlow 1 2
          (discImpulseTrainState (discreteLineMatrix 7 sevenNodeLineWeights) 0 x₀ 5 v (t + 1)))
          u) ^ 2) =
      577024 / 1000000 := by
  rw [discLineStep_flow_tsum_of_le_simplified 7 sevenNodeLineWeights 0 x₀ 5 u rfl (by decide)]
  change (sevenNodeLineWeights 1) ^ 2 *
    (((5 : ℝ) + 1) * (linePathProd sevenNodeLineWeights 0 1) ^ 2 +
      ((5 : ℝ) + 1) * (linePathProd sevenNodeLineWeights 0 2) ^ 2 -
      2 * (5 : ℝ) * (linePathProd sevenNodeLineWeights 0 1) ^ 2 * sevenNodeLineWeights 1) =
    577024 / 1000000
  have hp2 : linePathProd sevenNodeLineWeights 0 2 =
      sevenNodeLineWeights 0 * sevenNodeLineWeights 1 := by
    rw [linePathProd_succ _ (by omega), linePathProd_succ_self]
  rw [hp2, linePathProd_succ_self]
  simp only [sevenNodeLineWeights_def]
  norm_num

/-- Exact symbolic Table III discrete step VM entry $\mathrm{VM}_{12}$ for input at node $2$
(`k = 1`, $i + 1 = k$ case) and $N = 5$: $0.7^2 \cdot 6 = 2.94$. -/
theorem sevenNodeLine_step_vm_1_edge01 (x₀ : Fin 7 → ℝ) (u : ℝ) :
    (sevenNodeLineWeights 0) ^ 2 *
      (∑' t : ℕ,
        (deriv (fun v ↦ normEdgeFlow 0 1
          (discImpulseTrainState (discreteLineMatrix 7 sevenNodeLineWeights) 1 x₀ 5 v (t + 1)))
          u) ^ 2) =
      294 / 100 := by
  rw [discLineStep_flow_tsum_of_succ_eq 7 sevenNodeLineWeights 1 x₀ 5 u rfl rfl]
  simp only [sevenNodeLineWeights_def]
  norm_num

/-- Exact symbolic Table III discrete step VM entry $\mathrm{VM}_{12}$ for input at node $3$
(`k = 2`, $i + 1 < k$ case) and $N = 5$: the upstream edge flow effect is `0`. -/
theorem sevenNodeLine_step_vm_2_edge01 (x₀ : Fin 7 → ℝ) (u : ℝ) :
    (sevenNodeLineWeights 0) ^ 2 *
      (∑' t : ℕ,
        (deriv (fun v ↦ normEdgeFlow 0 1
          (discImpulseTrainState (discreteLineMatrix 7 sevenNodeLineWeights) 2 x₀ 5 v (t + 1)))
          u) ^ 2) =
      0 := by
  rw [discLineStep_flow_tsum_of_succ_lt 7 sevenNodeLineWeights 2 x₀ 5 u rfl (by decide), mul_zero]

end SevenNodeStepVerification

end Papers.arxiv_2609_06897
