module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunan Wang, Jizhou Yan, Chuxiong Hu, Zeyang
   Li, "Reachability-Augmented Dual Dynamic Programming for Optimal Path Parameterization",
   arXiv:2605.19089v2 (2026-10-30), https://arxiv.org/abs/2605.19089v2. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Convex.Segment
public import Papers.arxiv_2605_19089.ConvexityAndReachability
public import Papers.arxiv_2605_19089.GoppDcAndSlater

import Mathlib.Analysis.Convex.Combination
import Mathlib.Topology.Algebra.ContinuousAffineMap
import Mathlib.Topology.Order.Compact

/-!
# Bidirectional Reachable Sets for COPP2 & Optimality Preservation

Formalizes Section 5.1 (`subsec:ardp_copp2`) of `arXiv:2605.19089v2` (2026-10-30) under standard
Lean axioms, developing bidirectional reachable sets for general optimal path parameterization
programs and the COPP2 second-order interval recursion:

1. **General bidirectional reachable sets**: `OppProgram.IsPrefixFeasibleTo`,
   `OppProgram.forwardReachableSet`, and `OppProgram.bidirectionalReachableSet`, recursive forward
   propagation (`bidirectionalReachableSet_zero`, `bidirectionalReachableSet_succ`), exact
   projection equivalence (`mem_bidirectionalReachableSet_iff_exists_feasible`,
   `bidirectionalReachableSet_eq_image_feasibleSetJoint`), nonemptiness, convexity, and compactness.
2. **COPP2 interval recursion (Section 5.1.1, `document.tex:705-712`)**: closed-interval
   characterization of 1D backward and bidirectional reachable sets
   (`copp2_mem_backwardReachableSet_iff_Icc`, `copp2_mem_bidirectionalReachableSet_iff_Icc`), the
   convex 2D forward-step region (`copp2ForwardStepSet`, `convex_copp2ForwardStepSet`),
   second-order interval propagation (`copp2_bidirectionalReachableSet_succ_iff`), and exact
   `sInf`/`sSup` endpoint formulas (`copp2_bidirectionalBounds_succ_eq_sInf_sSup`), matching the
   `v2` `\mathcal{O}(N T_{\mathrm{2D}})` time / `\mathcal{O}(N)` storage and Seidel
   `\mathcal{O}(N N_{\mathrm{cons}})` linear-constraint complexity analysis.
3. **Optimality preservation under reachable-set restriction (Section 5.1.1 & 5.1.3)**: invariance
   of trajectory feasibility (`isFeasibleTrajectory_iff_mem_bidirectionalReachableSet`), joint
   feasible sets (`feasibleSetJoint_inter_bidirectionalReachableSet`), global optimality
   (`isGlobalOptimalTrajectory_iff_restrict_bidirectionalReachableSet`), `optimalValue` /
   `V_k^\star` optimality (`optimalValue_restrict_bidirectionalReachableSet`), and
   `withExtraStateCon` augmentation (`withExtraStateCon_bidirectional_invariance`).

## Main declarations

- `Papers.arxiv_2605_19089.OppProgram.IsPrefixFeasibleTo`,
  `Papers.arxiv_2605_19089.OppProgram.forwardReachableSet`,
  `Papers.arxiv_2605_19089.OppProgram.bidirectionalReachableSet`,
  `Papers.arxiv_2605_19089.OppProgram.bidirectionalReachableSet_zero`,
  `Papers.arxiv_2605_19089.OppProgram.bidirectionalReachableSet_succ`,
  `Papers.arxiv_2605_19089.OppProgram.mem_bidirectionalReachableSet_iff_exists_feasible`,
  `Papers.arxiv_2605_19089.OppProgram.bidirectionalReachableSet_eq_image_feasibleSetJoint`
- `Papers.arxiv_2605_19089.copp2ForwardStepSet`,
  `Papers.arxiv_2605_19089.convex_copp2ForwardStepSet`,
  `Papers.arxiv_2605_19089.copp2_bidirectionalReachableSet_succ_iff`,
  `Papers.arxiv_2605_19089.copp2_bidirectionalBounds_succ_eq_sInf_sSup`
- `Papers.arxiv_2605_19089.isFeasibleTrajectory_iff_mem_bidirectionalReachableSet`,
  `Papers.arxiv_2605_19089.feasibleSetJoint_inter_bidirectionalReachableSet`,
  `Papers.arxiv_2605_19089.isGlobalOptimalTrajectory_iff_restrict_bidirectionalReachableSet`,
  `Papers.arxiv_2605_19089.optimalValue_restrict_bidirectionalReachableSet`,
  `Papers.arxiv_2605_19089.withExtraStateCon_bidirectional_invariance`

## Source correspondence

`document.tex` (`arXiv:2605.19089v2`, 2026-10-30):
- Section 5.1 (`\label{subsec:ardp_copp2}`, lines 700–735): Subsection 5.1.1
  (`\label{sub2sec:ardp_opp2_reachable_set}`, lines 704–712, unnumbered 2D COPP2 min/max
  subproblem and Seidel `\mathcal{O}(N N_{\mathrm{cons}})` complexity discussion), Subsection 5.1.2
  (`\label{sub2sec:ardp_opp2_subgradient}`, lines 728–730), and Subsection 5.1.3 (lines 732–735,
  global optimality for `V_k^\star`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set Finset
open scoped Topology InnerProductSpace Affine BigOperators

namespace Papers.arxiv_2605_19089

/-! ### 1. Section 5.1: COPP2 Bidirectional Reachable Sets & Optimality Invariance -/

namespace OppProgram

section BidirectionalReachableSet
variable {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*} (P : OppProgram d N ιf ιh)

/-- Prefix feasibility from `initSet` up to stage `k ≤ N` (`0 ≤ j < k`). -/
def IsPrefixFeasibleTo (k : ℕ) (x : Fin (N + 1) → EuclideanSpace ℝ (Fin d))
    (u : Fin N → ℝ) : Prop :=
  x 0 ∈ P.initSet ∧
    (∀ j : Fin N, (j : ℕ) < k → x j.succ = P.dynMat j (x j.castSucc) + u j • P.dynVec j) ∧
    (∀ j : Fin N, (j : ℕ) < k → ∀ i : ιf j, P.stateCon j (x j.castSucc) i ≤ 0) ∧
    (∀ j : Fin N, (j : ℕ) < k → ∀ m : ιh j, P.mixCon j (x j.castSucc) (u j) m ≤ 0)

theorem isPrefixFeasibleTo_def (k : ℕ) (x : Fin (N + 1) → EuclideanSpace ℝ (Fin d))
    (u : Fin N → ℝ) :
    P.IsPrefixFeasibleTo k x u =
      (x 0 ∈ P.initSet ∧
        (∀ j : Fin N, (j : ℕ) < k → x j.succ = P.dynMat j (x j.castSucc) + u j • P.dynVec j) ∧
        (∀ j : Fin N, (j : ℕ) < k → ∀ i : ιf j, P.stateCon j (x j.castSucc) i ≤ 0) ∧
        (∀ j : Fin N, (j : ℕ) < k → ∀ m : ιh j, P.mixCon j (x j.castSucc) (u j) m ≤ 0)) := by
  rfl

@[simp, grind =] theorem isPrefixFeasibleTo_iff (k : ℕ)
    (x : Fin (N + 1) → EuclideanSpace ℝ (Fin d)) (u : Fin N → ℝ) :
    P.IsPrefixFeasibleTo k x u ↔
      x 0 ∈ P.initSet ∧
        (∀ j : Fin N, (j : ℕ) < k → x j.succ = P.dynMat j (x j.castSucc) + u j • P.dynVec j) ∧
        (∀ j : Fin N, (j : ℕ) < k → ∀ i : ιf j, P.stateCon j (x j.castSucc) i ≤ 0) ∧
        (∀ j : Fin N, (j : ℕ) < k → ∀ m : ιh j, P.mixCon j (x j.castSucc) (u j) m ≤ 0) := by
  rw [isPrefixFeasibleTo_def]

/-- Forward reachable set at stage `k : Fin (N + 1)` from `P.initSet`, consisting of states
attained by trajectories satisfying prefix dynamics, state, and mixed constraints on `0 ≤ j < k`. -/
def forwardReachableSet (k : Fin (N + 1)) : Set (EuclideanSpace ℝ (Fin d)) :=
  { z | ∃ x u, x k = z ∧ P.IsPrefixFeasibleTo (k : ℕ) x u }

theorem forwardReachableSet_def (k : Fin (N + 1)) :
    P.forwardReachableSet k = { z | ∃ x u, x k = z ∧ P.IsPrefixFeasibleTo (k : ℕ) x u } := by
  rfl

@[simp, grind =] theorem mem_forwardReachableSet_iff {k : Fin (N + 1)}
    {z : EuclideanSpace ℝ (Fin d)} :
    z ∈ P.forwardReachableSet k ↔ ∃ x u, x k = z ∧ P.IsPrefixFeasibleTo (k : ℕ) x u := by
  rw [forwardReachableSet_def]; rfl

@[simp] theorem forwardReachableSet_zero : P.forwardReachableSet 0 = P.initSet := by
  ext z
  simp only [mem_forwardReachableSet_iff, isPrefixFeasibleTo_iff, Fin.val_zero, not_lt_zero,
    IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨fun ⟨x, _, hxz, hx0⟩ ↦ hxz ▸ hx0, fun hz ↦ ⟨fun _ ↦ z, fun _ ↦ 0, rfl, hz⟩⟩

/-- Bidirectional reachable set `\mathcal{B}_k` at stage `k : Fin (N + 1)` (Section 5.1.1),
defined as the intersection of `P.forwardReachableSet k` and `P.backwardReachableSet k`. -/
def bidirectionalReachableSet (k : Fin (N + 1)) : Set (EuclideanSpace ℝ (Fin d)) :=
  P.forwardReachableSet k ∩ P.backwardReachableSet k

theorem bidirectionalReachableSet_def (k : Fin (N + 1)) :
    P.bidirectionalReachableSet k = P.forwardReachableSet k ∩ P.backwardReachableSet k := by
  rfl

@[simp, grind =] theorem mem_bidirectionalReachableSet_iff {k : Fin (N + 1)}
    {z : EuclideanSpace ℝ (Fin d)} :
    z ∈ P.bidirectionalReachableSet k ↔
      z ∈ P.forwardReachableSet k ∧ z ∈ P.backwardReachableSet k := by
  rw [bidirectionalReachableSet_def]; rfl

theorem bidirectionalReachableSet_subset_backwardReachableSet (k : Fin (N + 1)) :
    P.bidirectionalReachableSet k ⊆ P.backwardReachableSet k :=
  Set.inter_subset_right

theorem bidirectionalReachableSet_subset_forwardReachableSet (k : Fin (N + 1)) :
    P.bidirectionalReachableSet k ⊆ P.forwardReachableSet k :=
  Set.inter_subset_left

/-- Base case `\mathcal{B}_0 = \mathcal{B}_0' \cap \mathcal{X}_0` (`document.tex:712`). -/
@[simp] theorem bidirectionalReachableSet_zero :
    P.bidirectionalReachableSet 0 = P.backwardReachableSet 0 ∩ P.initSet := by
  rw [bidirectionalReachableSet_def, forwardReachableSet_zero, Set.inter_comm]

theorem IsFeasibleTrajectory.mem_forwardReachableSet
    {x : Fin (N + 1) → EuclideanSpace ℝ (Fin d)} {u : Fin N → ℝ}
    (h : P.IsFeasibleTrajectory x u) (k : Fin (N + 1)) :
    x k ∈ P.forwardReachableSet k := by
  rcases (P.isFeasibleTrajectory_iff x u).1 h with ⟨hd, hs, hm, hi, _⟩
  exact P.mem_forwardReachableSet_iff.2 ⟨x, u, rfl,
    (P.isPrefixFeasibleTo_iff _ _ _).2
      ⟨hi, fun j _ ↦ hd j, fun j _ ↦ hs j, fun j _ ↦ hm j⟩⟩

theorem IsFeasibleTrajectory.mem_bidirectionalReachableSet
    {x : Fin (N + 1) → EuclideanSpace ℝ (Fin d)} {u : Fin N → ℝ}
    (h : P.IsFeasibleTrajectory x u) (k : Fin (N + 1)) :
    x k ∈ P.bidirectionalReachableSet k :=
  ⟨h.mem_forwardReachableSet P k, h.mem_backwardReachableSet P k⟩

/-- Forward recursion of `forwardReachableSet` from `k.castSucc` to `k.succ`. -/
theorem mem_forwardReachableSet_succ_iff (k : Fin N) (z : EuclideanSpace ℝ (Fin d)) :
    z ∈ P.forwardReachableSet k.succ ↔
      ∃ xPrev ∈ P.forwardReachableSet k.castSucc,
        (∀ i : ιf k, P.stateCon k xPrev i ≤ 0) ∧
        ∃ u : ℝ, (∀ j : ιh k, P.mixCon k xPrev u j ≤ 0) ∧
          z = P.dynMat k xPrev + u • P.dynVec k := by
  classical
  constructor
  · rintro ⟨x, u, rfl, hx0, hd, hs, hm⟩
    have hlt_k : (k : ℕ) < (k.succ : ℕ) := Nat.lt_succ_self (k : ℕ)
    refine ⟨x k.castSucc, ?_, hs k hlt_k, u k, hm k hlt_k, hd k hlt_k⟩
    refine P.mem_forwardReachableSet_iff.2 ⟨x, u, rfl, (P.isPrefixFeasibleTo_iff _ _ _).2
      ⟨hx0, fun j hj ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_⟩⟩
    · rw [Fin.val_castSucc] at hj; exact hd j (by rw [Fin.val_succ]; omega)
    · rw [Fin.val_castSucc] at hj; exact hs j (by rw [Fin.val_succ]; omega)
    · rw [Fin.val_castSucc] at hj; exact hm j (by rw [Fin.val_succ]; omega)
  · rintro ⟨xPrev, ⟨x', u', hx'k, hx'0, hd', hs', hm'⟩, hstate, u₀, hmix, hdyn⟩
    let x : Fin (N + 1) → EuclideanSpace ℝ (Fin d) := fun t ↦ if t = k.succ then z else x' t
    let u : Fin N → ℝ := fun j ↦ if j = k then u₀ else u' j
    have h0_ne : (0 : Fin (N + 1)) ≠ k.succ := (Fin.succ_ne_zero k).symm
    have hcs_ne : k.castSucc ≠ k.succ := Fin.ne_of_lt (by simp [Fin.lt_def])
    refine ⟨x, u, by simp [x], by simpa [x, h0_ne] using hx'0,
      fun j hj ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 (by rwa [Fin.val_succ] at hj) with hjk | hjk
      · have hj_ne : j ≠ k := fun h ↦ absurd (congrArg Fin.val h) hjk.ne
        have hjcs_ne : j.castSucc ≠ k.succ := fun h ↦ by
          have := congrArg Fin.val h; simp at this; omega
        have hjs_ne : j.succ ≠ k.succ := fun h ↦ by
          have := congrArg Fin.val h; simp at this; omega
        simp only [x, u, hj_ne, hjcs_ne, hjs_ne, ↓reduceIte]
        exact hd' j (by rwa [Fin.val_castSucc])
      · rcases Fin.ext hjk with rfl
        simp [x, u, hcs_ne, hx'k, hdyn]
    · rcases Nat.lt_succ_iff_lt_or_eq.1 (by rwa [Fin.val_succ] at hj) with hjk | hjk
      · have hjcs_ne : j.castSucc ≠ k.succ := fun h ↦ by
          have := congrArg Fin.val h; simp at this; omega
        simp only [x, hjcs_ne, ↓reduceIte]
        exact hs' j (by rwa [Fin.val_castSucc])
      · rcases Fin.ext hjk with rfl
        simpa [x, hcs_ne, hx'k] using hstate
    · rcases Nat.lt_succ_iff_lt_or_eq.1 (by rwa [Fin.val_succ] at hj) with hjk | hjk
      · have hj_ne : j ≠ k := fun h ↦ absurd (congrArg Fin.val h) hjk.ne
        have hjcs_ne : j.castSucc ≠ k.succ := fun h ↦ by
          have := congrArg Fin.val h; simp at this; omega
        simp only [x, u, hj_ne, hjcs_ne, ↓reduceIte]
        exact hm' j (by rwa [Fin.val_castSucc])
      · rcases Fin.ext hjk with rfl
        simpa [x, u, hcs_ne, hx'k] using hmix

/-- Recursive forward propagation of `bidirectionalReachableSet` (`document.tex:705-712`):
`z ∈ \mathcal{B}_{k+1}` iff `z ∈ \mathcal{B}'_{k+1}` and `z` is a one-step image of some
`xPrev ∈ \mathcal{B}_k` under a mixed-constraint-admissible control `u`. -/
theorem bidirectionalReachableSet_succ (k : Fin N) (z : EuclideanSpace ℝ (Fin d)) :
    z ∈ P.bidirectionalReachableSet k.succ ↔
      z ∈ P.backwardReachableSet k.succ ∧
        ∃ xPrev ∈ P.bidirectionalReachableSet k.castSucc, ∃ u : ℝ,
          (∀ j : ιh k, P.mixCon k xPrev u j ≤ 0) ∧
          z = P.dynMat k xPrev + u • P.dynVec k := by
  rw [mem_bidirectionalReachableSet_iff, mem_forwardReachableSet_succ_iff]
  constructor
  · rintro ⟨⟨xPrev, hxF, hstate, u, hmix, hdyn⟩, hzB⟩
    have hxB : xPrev ∈ P.backwardReachableSet k.castSucc :=
      (P.mem_backwardReachableSet_castSucc_iff k xPrev).2
        ⟨hstate, u, P.mem_admissibleControlSet_iff.2 ⟨hmix, hdyn ▸ hzB⟩⟩
    exact ⟨hzB, xPrev, ⟨hxF, hxB⟩, u, hmix, hdyn⟩
  · rintro ⟨hzB, xPrev, ⟨hxF, hxB⟩, u, hmix, hdyn⟩
    have hstate := ((P.mem_backwardReachableSet_castSucc_iff k xPrev).1 hxB).1
    exact ⟨⟨xPrev, hxF, hstate, u, hmix, hdyn⟩, hzB⟩

/-- Exact projection identity: `z ∈ P.bidirectionalReachableSet k` if and only if `z = x k` along
some globally feasible trajectory `(x, u)` of `P`. -/
theorem mem_bidirectionalReachableSet_iff_exists_feasible (k : Fin (N + 1))
    (z : EuclideanSpace ℝ (Fin d)) :
    z ∈ P.bidirectionalReachableSet k ↔
      ∃ x u, x k = z ∧ P.IsFeasibleTrajectory x u := by
  rw [P.mem_bidirectionalReachableSet_iff, P.mem_forwardReachableSet_iff,
    P.mem_backwardReachableSet_iff]
  constructor
  · rintro ⟨⟨x₁, u₁, hx₁k, hpre₁⟩, ⟨x₂, u₂, hx₂k, htail₂⟩⟩
    rcases (P.isPrefixFeasibleTo_iff _ _ _).1 hpre₁ with ⟨hx₁0, hd₁, hs₁, hm₁⟩
    rcases (P.isTailFeasibleFrom_iff _ _ _).1 htail₂ with ⟨hd₂, hs₂, hm₂, hterm₂⟩
    let x : Fin (N + 1) → EuclideanSpace ℝ (Fin d) :=
      fun t ↦ if (t : ℕ) < (k : ℕ) then x₁ t else x₂ t
    let u : Fin N → ℝ := fun j ↦ if (j : ℕ) < (k : ℕ) then u₁ j else u₂ j
    have hx_lt : ∀ t : Fin (N + 1), (t : ℕ) < (k : ℕ) → x t = x₁ t :=
      fun _ ht ↦ ite_eq_left ht
    have hx_ge : ∀ t : Fin (N + 1), ¬ ((t : ℕ) < (k : ℕ)) → x t = x₂ t :=
      fun _ ht ↦ ite_eq_right ht
    have hu_lt : ∀ j : Fin N, (j : ℕ) < (k : ℕ) → u j = u₁ j :=
      fun _ hj ↦ ite_eq_left hj
    have hu_ge : ∀ j : Fin N, ¬ ((j : ℕ) < (k : ℕ)) → u j = u₂ j :=
      fun _ hj ↦ ite_eq_right hj
    have hxk : x k = z := by rw [hx_ge k (lt_irrefl _), hx₂k]
    have hx0 : x 0 ∈ P.initSet := by
      by_cases hk0 : (0 : ℕ) < (k : ℕ)
      · rw [hx_lt 0 hk0]; exact hx₁0
      · have hk_eq : k = 0 := Fin.ext (by
          change (k : ℕ) = 0; change ¬ (0 : ℕ) < (k : ℕ) at hk0; omega)
        subst hk_eq
        rw [hx_ge 0 (lt_irrefl _), hx₂k, ← hx₁k]
        exact hx₁0
    have hxN : x (Fin.last N) ∈ P.termSet := by
      have hnot : ¬ ((Fin.last N : ℕ) < (k : ℕ)) := by
        rw [Fin.val_last]; exact not_lt.2 (Nat.le_of_lt_succ k.isLt)
      rw [hx_ge (Fin.last N) hnot]; exact hterm₂
    refine ⟨x, u, hxk, P.isFeasibleTrajectory_iff _ _ |>.2 ⟨fun j ↦ ?_, fun j ↦ ?_,
      fun j ↦ ?_, hx0, hxN⟩⟩
    · by_cases hjk : (j : ℕ) < (k : ℕ)
      · have hjcs : (j.castSucc : ℕ) < (k : ℕ) := by rw [Fin.val_castSucc]; exact hjk
        have hsucc_eq : x j.succ = x₁ j.succ := by
          by_cases hjs : (j.succ : ℕ) < (k : ℕ)
          · exact hx_lt j.succ hjs
          · have hjsk : j.succ = k := Fin.ext (by rw [Fin.val_succ] at hjs ⊢; omega)
            rw [hjsk, hxk, ← hx₁k]
        rw [hsucc_eq, hx_lt j.castSucc hjcs, hu_lt j hjk]
        exact hd₁ j hjk
      · have hle : (k : ℕ) ≤ (j : ℕ) := not_lt.1 hjk
        have hjcs : ¬ ((j.castSucc : ℕ) < (k : ℕ)) := by rw [Fin.val_castSucc]; exact hjk
        have hjs : ¬ ((j.succ : ℕ) < (k : ℕ)) := by rw [Fin.val_succ]; omega
        rw [hx_ge j.succ hjs, hx_ge j.castSucc hjcs, hu_ge j hjk]
        exact hd₂ j hle
    · by_cases hjk : (j : ℕ) < (k : ℕ)
      · have hjcs : (j.castSucc : ℕ) < (k : ℕ) := by rw [Fin.val_castSucc]; exact hjk
        rw [hx_lt j.castSucc hjcs]
        exact hs₁ j hjk
      · have hle : (k : ℕ) ≤ (j : ℕ) := not_lt.1 hjk
        have hjcs : ¬ ((j.castSucc : ℕ) < (k : ℕ)) := by rw [Fin.val_castSucc]; exact hjk
        rw [hx_ge j.castSucc hjcs]
        exact hs₂ j hle
    · by_cases hjk : (j : ℕ) < (k : ℕ)
      · have hjcs : (j.castSucc : ℕ) < (k : ℕ) := by rw [Fin.val_castSucc]; exact hjk
        rw [hx_lt j.castSucc hjcs, hu_lt j hjk]
        exact hm₁ j hjk
      · have hle : (k : ℕ) ≤ (j : ℕ) := not_lt.1 hjk
        have hjcs : ¬ ((j.castSucc : ℕ) < (k : ℕ)) := by rw [Fin.val_castSucc]; exact hjk
        rw [hx_ge j.castSucc hjcs, hu_ge j hjk]
        exact hm₂ j hle
  · rintro ⟨x, u, rfl, hfeas⟩
    have hmem := hfeas.mem_bidirectionalReachableSet P k
    rwa [P.mem_bidirectionalReachableSet_iff, P.mem_forwardReachableSet_iff,
      P.mem_backwardReachableSet_iff] at hmem

/-- `P.bidirectionalReachableSet k` is the linear projection of `P.feasibleSetJoint` at stage
`k`. -/
theorem bidirectionalReachableSet_eq_image_feasibleSetJoint (k : Fin (N + 1)) :
    P.bidirectionalReachableSet k = (jointTrajStateCLM d N k) '' P.feasibleSetJoint := by
  ext z
  rw [P.mem_bidirectionalReachableSet_iff_exists_feasible, Set.mem_image]
  simp only [jointTrajStateCLM_apply]
  constructor
  · rintro ⟨x, u, rfl, hfeas⟩
    refine ⟨jointTrajMk x u, ?_, jointTrajState_jointTrajMk x u k⟩
    rw [P.mem_feasibleSetJoint_iff, funext (jointTrajState_jointTrajMk x u),
      funext (jointTrajControl_jointTrajMk x u)]
    exact hfeas
  · rintro ⟨w, hw, rfl⟩
    exact ⟨jointTrajState w, jointTrajControl w, rfl, P.mem_feasibleSetJoint_iff.1 hw⟩

end BidirectionalReachableSet

end OppProgram

section Copp2AndOptimalityPreservation

/-- In COPP, every stage bidirectional reachable set `\mathcal{B}_k` is nonempty. -/
theorem bidirectionalReachableSet_nonempty {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    {P : OppProgram d N ιf ιh} (hcopp : IsCOPP P) (k : Fin (N + 1)) :
    (P.bidirectionalReachableSet k).Nonempty := by
  rcases hcopp.feasible with ⟨x, u, hfeas⟩
  exact ⟨x k, hfeas.mem_bidirectionalReachableSet P k⟩

/-- In COPP, every stage bidirectional reachable set `\mathcal{B}_k` is convex. -/
theorem convex_bidirectionalReachableSet {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    {P : OppProgram d N ιf ιh} (hcopp : IsCOPP P) (k : Fin (N + 1)) :
    Convex ℝ (P.bidirectionalReachableSet k) := by
  rw [P.bidirectionalReachableSet_eq_image_feasibleSetJoint k]
  exact (convex_feasibleSetJoint hcopp).linear_image (jointTrajStateCLM d N k).toLinearMap

/-- Under `HasSmoothCompactAssumptions P`, every stage bidirectional reachable set `\mathcal{B}_k`
is compact. -/
theorem isCompact_bidirectionalReachableSet {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    {P : OppProgram d N ιf ιh} (hsm : HasSmoothCompactAssumptions P) (k : Fin (N + 1)) :
    IsCompact (P.bidirectionalReachableSet k) := by
  rw [P.bidirectionalReachableSet_eq_image_feasibleSetJoint k]
  exact (isCompact_feasibleSetJoint hsm).image (jointTrajStateCLM d N k).continuous

private def opp2CoordCLM : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
  ({ toFun := fun v ↦ v.ofLp 0, map_add' := fun _ _ ↦ rfl,
     map_smul' := fun _ _ ↦ rfl } : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] ℝ).toContinuousLinearMap

private lemma opp2_toLp_ofLp (v : EuclideanSpace ℝ (Fin 1)) :
    WithLp.toLp 2 ![v.ofLp 0] = v := by
  ext i; fin_cases i; rfl

/-- Lower endpoint `\underline{x}_k'` of the 1D backward reachable set `\mathcal{B}_k'` in COPP2. -/
def copp2BackwardLow {N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    (P : OppProgram 1 N ιf ιh) (k : Fin (N + 1)) : ℝ :=
  sInf ((fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) '' P.backwardReachableSet k)

theorem copp2BackwardLow_def {N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    (P : OppProgram 1 N ιf ιh) (k : Fin (N + 1)) :
    copp2BackwardLow P k =
      sInf ((fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) '' P.backwardReachableSet k) := by
  rfl

/-- Upper endpoint `\overline{x}_k'` of the 1D backward reachable set `\mathcal{B}_k'` in COPP2. -/
def copp2BackwardUpp {N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    (P : OppProgram 1 N ιf ιh) (k : Fin (N + 1)) : ℝ :=
  sSup ((fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) '' P.backwardReachableSet k)

theorem copp2BackwardUpp_def {N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    (P : OppProgram 1 N ιf ιh) (k : Fin (N + 1)) :
    copp2BackwardUpp P k =
      sSup ((fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) '' P.backwardReachableSet k) := by
  rfl

/-- Lower endpoint `\underline{x}_k` of the 1D bidirectional reachable set `\mathcal{B}_k` in
COPP2. -/
def copp2BidirectionalLow {N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    (P : OppProgram 1 N ιf ιh) (k : Fin (N + 1)) : ℝ :=
  sInf ((fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) '' P.bidirectionalReachableSet k)

theorem copp2BidirectionalLow_def {N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    (P : OppProgram 1 N ιf ιh) (k : Fin (N + 1)) :
    copp2BidirectionalLow P k =
      sInf ((fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) '' P.bidirectionalReachableSet k) := by
  rfl

/-- Upper endpoint `\overline{x}_k` of the 1D bidirectional reachable set `\mathcal{B}_k` in
COPP2. -/
def copp2BidirectionalUpp {N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    (P : OppProgram 1 N ιf ιh) (k : Fin (N + 1)) : ℝ :=
  sSup ((fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) '' P.bidirectionalReachableSet k)

theorem copp2BidirectionalUpp_def {N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    (P : OppProgram 1 N ιf ιh) (k : Fin (N + 1)) :
    copp2BidirectionalUpp P k =
      sSup ((fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) '' P.bidirectionalReachableSet k) := by
  rfl

private lemma fin1_set_eq_Icc_of_convex_compact {S : Set (EuclideanSpace ℝ (Fin 1))}
    (hne : S.Nonempty) (hconv : Convex ℝ S) (hcomp : IsCompact S) :
    let I := (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) '' S
    sInf I ≤ sSup I ∧ I = Set.Icc (sInf I) (sSup I) ∧
      ∀ z : EuclideanSpace ℝ (Fin 1), z ∈ S ↔ z.ofLp 0 ∈ Set.Icc (sInf I) (sSup I) := by
  intro I
  have hI_eq : I = opp2CoordCLM '' S := rfl
  have hIne : I.Nonempty := hne.image _
  have hIconv : Convex ℝ I := hI_eq ▸ hconv.linear_image opp2CoordCLM.toLinearMap
  have hIcomp : IsCompact I := hI_eq ▸ hcomp.image opp2CoordCLM.continuous
  have hle : sInf I ≤ sSup I := csInf_le hIcomp.bddBelow (hIcomp.sSup_mem hIne)
  have hIcc : I = Set.Icc (sInf I) (sSup I) := Subset.antisymm
    (fun r hr ↦ ⟨csInf_le hIcomp.bddBelow hr, le_csSup hIcomp.bddAbove hr⟩)
    (hIconv.ordConnected.out (hIcomp.sInf_mem hIne) (hIcomp.sSup_mem hIne))
  refine ⟨hle, hIcc, fun z ↦ ?_⟩
  rw [← hIcc]
  exact ⟨fun hz ↦ ⟨z, hz, rfl⟩, fun ⟨w, hw, hwz⟩ ↦ by
    dsimp only at hwz
    have heq : w = z := by rw [← opp2_toLp_ofLp w, ← opp2_toLp_ofLp z, hwz]
    exact heq ▸ hw⟩

/-- In COPP2 (`d = 1`), the backward reachable set `\mathcal{B}_k'` is the nonempty closed interval
`[\underline{x}_k', \overline{x}_k']`. -/
theorem copp2_mem_backwardReachableSet_iff_Icc {N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    {P : OppProgram 1 N ιf ιh} (hcopp : IsCOPP P) (k : Fin (N + 1)) :
    copp2BackwardLow P k ≤ copp2BackwardUpp P k ∧
      ((fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) '' P.backwardReachableSet k =
        Set.Icc (copp2BackwardLow P k) (copp2BackwardUpp P k)) ∧
      (∀ z : EuclideanSpace ℝ (Fin 1), z ∈ P.backwardReachableSet k ↔
        z.ofLp 0 ∈ Set.Icc (copp2BackwardLow P k) (copp2BackwardUpp P k)) :=
  fin1_set_eq_Icc_of_convex_compact (backwardReachableSet_nonempty hcopp k)
    (convex_backwardReachableSet hcopp k)
    (isCompact_backwardReachableSet hcopp.toHasSmoothCompactAssumptions k)

/-- In COPP2 (`d = 1`), the bidirectional reachable set `\mathcal{B}_k` is the nonempty closed
interval `[\underline{x}_k, \overline{x}_k]`. -/
theorem copp2_mem_bidirectionalReachableSet_iff_Icc {N : ℕ} {ιf : Fin N → Type*}
    {ιh : Fin N → Type*} {P : OppProgram 1 N ιf ιh} (hcopp : IsCOPP P) (k : Fin (N + 1)) :
    copp2BidirectionalLow P k ≤ copp2BidirectionalUpp P k ∧
      ((fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) '' P.bidirectionalReachableSet k =
        Set.Icc (copp2BidirectionalLow P k) (copp2BidirectionalUpp P k)) ∧
      (∀ z : EuclideanSpace ℝ (Fin 1), z ∈ P.bidirectionalReachableSet k ↔
        z.ofLp 0 ∈ Set.Icc (copp2BidirectionalLow P k) (copp2BidirectionalUpp P k)) :=
  fin1_set_eq_Icc_of_convex_compact (bidirectionalReachableSet_nonempty hcopp k)
    (convex_bidirectionalReachableSet hcopp k)
    (isCompact_bidirectionalReachableSet hcopp.toHasSmoothCompactAssumptions k)

/-- Two-dimensional forward-propagation constraint set in `(x_{k+1}, u_k) ∈ ℝ × ℝ` for the
COPP2 subproblem (`sub2sec:ardp_opp2_reachable_set`, `document.tex:706-711`). -/
def copp2ForwardStepSet {N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    (P : OppProgram 1 N ιf ιh) (k : Fin N) (Δk : ℝ) : Set (ℝ × ℝ) :=
  { p : ℝ × ℝ |
    (∀ j : ιh k, P.mixCon k (WithLp.toLp 2 ![p.1 - p.2 * Δk]) p.2 j ≤ 0) ∧
      p.1 - p.2 * Δk ∈ Set.Icc (copp2BidirectionalLow P k.castSucc)
        (copp2BidirectionalUpp P k.castSucc) ∧
      p.1 ∈ Set.Icc (copp2BackwardLow P k.succ) (copp2BackwardUpp P k.succ) }

theorem copp2ForwardStepSet_def {N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    (P : OppProgram 1 N ιf ιh) (k : Fin N) (Δk : ℝ) :
    copp2ForwardStepSet P k Δk =
      { p : ℝ × ℝ |
        (∀ j : ιh k, P.mixCon k (WithLp.toLp 2 ![p.1 - p.2 * Δk]) p.2 j ≤ 0) ∧
          p.1 - p.2 * Δk ∈ Set.Icc (copp2BidirectionalLow P k.castSucc)
            (copp2BidirectionalUpp P k.castSucc) ∧
          p.1 ∈ Set.Icc (copp2BackwardLow P k.succ) (copp2BackwardUpp P k.succ) } := by
  rfl

@[simp, grind =] theorem mem_copp2ForwardStepSet_iff {N : ℕ} {ιf : Fin N → Type*}
    {ιh : Fin N → Type*} (P : OppProgram 1 N ιf ιh) (k : Fin N) (Δk : ℝ) {p : ℝ × ℝ} :
    p ∈ copp2ForwardStepSet P k Δk ↔
      (∀ j : ιh k, P.mixCon k (WithLp.toLp 2 ![p.1 - p.2 * Δk]) p.2 j ≤ 0) ∧
        p.1 - p.2 * Δk ∈ Set.Icc (copp2BidirectionalLow P k.castSucc)
          (copp2BidirectionalUpp P k.castSucc) ∧
        p.1 ∈ Set.Icc (copp2BackwardLow P k.succ) (copp2BackwardUpp P k.succ) := by
  rw [copp2ForwardStepSet_def]; rfl

/-- In COPP2, the 2D feasible region `copp2ForwardStepSet P k Δk` (`document.tex:706-711`) is
convex; for linear constraints, Seidel's randomized algorithm solves each 2D LP in expected
`\mathcal{O}(N_{\mathrm{cons}})` time (`document.tex:712`). -/
theorem convex_copp2ForwardStepSet {N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    {P : OppProgram 1 N ιf ιh} (hcopp : IsCOPP P) (k : Fin N) (Δk : ℝ) :
    Convex ℝ (copp2ForwardStepSet P k Δk) := by
  let L : (ℝ × ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 1) × ℝ) :=
    { toFun := fun p ↦ (WithLp.toLp 2 ![p.1 - p.2 * Δk], p.2)
      map_add' := fun p q ↦ by
        ext i
        · fin_cases i; simp; ring
        · rfl
      map_smul' := fun c p ↦ by
        ext i
        · fin_cases i; simp; ring
        · rfl }
  let Lprev : (ℝ × ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun p ↦ p.1 - p.2 * Δk
      map_add' := fun _ _ ↦ by simp; ring
      map_smul' := fun _ _ ↦ by simp; ring }
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  rw [mem_copp2ForwardStepSet_iff] at hp₁ hp₂ ⊢
  refine ⟨fun j ↦ ?_, ?_, ?_⟩
  · have hcv := ((hcopp.mixCon_convex k j).comp_linearMap L).2
      (mem_univ p₁) (mem_univ p₂) ha hb hab
    dsimp only [Function.comp_def, L, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul] at hcv
    linarith [mul_nonpos_of_nonneg_of_nonpos ha (hp₁.1 j),
      mul_nonpos_of_nonneg_of_nonpos hb (hp₂.1 j)]
  · exact ((convex_Icc _ _).linear_preimage Lprev) hp₁.2.1 hp₂.2.1 ha hb hab
  · exact ((convex_Icc _ _).linear_preimage (LinearMap.fst ℝ ℝ ℝ)) hp₁.2.2 hp₂.2.2 ha hb hab

/-- **COPP2 forward interval recursion (`document.tex:706-712`)**: for second-order
chain-of-integrator dynamics `x_{k+1} = x_k + u_k \Delta_k`, `z ∈ \mathcal{B}_{k+1}` iff
`z_0 ∈ [\underline{x}_{k+1}', \overline{x}_{k+1}']` and there exists `u : ℝ` with
`h_k(z_0 - u \Delta_k, u) ≤ 0` and `z_0 - u \Delta_k ∈ [\underline{x}_k, \overline{x}_k]`. -/
theorem copp2_bidirectionalReachableSet_succ_iff {N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    {P : OppProgram 1 N ιf ιh} {Δ : Fin N → ℝ} (hcopp : IsCOPP P)
    (hdynMat : ∀ k, P.dynMat k = chainIntegratorCLM 1 (Δ k))
    (hdynVec : ∀ k, P.dynVec k = chainIntegratorVec 1 (Δ k))
    (k : Fin N) (z : EuclideanSpace ℝ (Fin 1)) :
    z ∈ P.bidirectionalReachableSet k.succ ↔
      z.ofLp 0 ∈ Set.Icc (copp2BackwardLow P k.succ) (copp2BackwardUpp P k.succ) ∧
        ∃ u : ℝ,
          (∀ j : ιh k, P.mixCon k (WithLp.toLp 2 ![z.ofLp 0 - u * Δ k]) u j ≤ 0) ∧
          z.ofLp 0 - u * Δ k ∈
            Set.Icc (copp2BidirectionalLow P k.castSucc) (copp2BidirectionalUpp P k.castSucc) := by
  rw [P.bidirectionalReachableSet_succ k z,
    (copp2_mem_backwardReachableSet_iff_Icc hcopp k.succ).2.2 z]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨xPrev, hxPrev, u, hmix, hdyn⟩
    have hupd : z.ofLp 0 = xPrev.ofLp 0 + u * Δ k := by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) hdyn
      simpa [hdynMat k, hdynVec k, chainIntegrator_opp2_update] using h0
    have hx_eq : xPrev = WithLp.toLp 2 ![z.ofLp 0 - u * Δ k] := by
      ext i; fin_cases i; simp [hupd]
    refine ⟨u, hx_eq ▸ hmix, ?_⟩
    have hmem := ((copp2_mem_bidirectionalReachableSet_iff_Icc hcopp k.castSucc).2.2 xPrev).1 hxPrev
    simpa [show z.ofLp 0 - u * Δ k = xPrev.ofLp 0 by linarith] using hmem
  · rintro ⟨u, hmix, hprev_mem⟩
    let xPrev : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![z.ofLp 0 - u * Δ k]
    have hxPrev : xPrev ∈ P.bidirectionalReachableSet k.castSucc :=
      ((copp2_mem_bidirectionalReachableSet_iff_Icc hcopp k.castSucc).2.2 xPrev).2
        (by simpa [xPrev] using hprev_mem)
    refine ⟨xPrev, hxPrev, u, hmix, ?_⟩
    ext i; fin_cases i
    simp [hdynMat k, hdynVec k, xPrev]

/-- **COPP2 2D convex min/max characterization of `[\underline{x}_{k+1}, \overline{x}_{k+1}]`
(`document.tex:706-712`)**: under `IsCOPP P`, the projection of `copp2ForwardStepSet P k (Δ k)`
onto its first coordinate equals `[\underline{x}_{k+1}, \overline{x}_{k+1}]`, with endpoints
attained as `sInf`/`sSup` over `copp2ForwardStepSet P k (Δ k)` (taking `\mathcal{O}(N
T_{\mathrm{2D}})` time and `\mathcal{O}(N)` storage, or expected `\mathcal{O}(N N_{\mathrm{cons}})`
time via Seidel's randomized algorithm for linear constraints). -/
theorem copp2_bidirectionalBounds_succ_eq_sInf_sSup {N : ℕ} {ιf : Fin N → Type*}
    {ιh : Fin N → Type*} {P : OppProgram 1 N ιf ιh} {Δ : Fin N → ℝ} (hcopp : IsCOPP P)
    (hdynMat : ∀ k, P.dynMat k = chainIntegratorCLM 1 (Δ k))
    (hdynVec : ∀ k, P.dynVec k = chainIntegratorVec 1 (Δ k)) (k : Fin N) :
    Prod.fst '' copp2ForwardStepSet P k (Δ k) =
        Set.Icc (copp2BidirectionalLow P k.succ) (copp2BidirectionalUpp P k.succ) ∧
      copp2BidirectionalLow P k.succ = sInf (Prod.fst '' copp2ForwardStepSet P k (Δ k)) ∧
      copp2BidirectionalUpp P k.succ = sSup (Prod.fst '' copp2ForwardStepSet P k (Δ k)) ∧
      (∃ pMin ∈ copp2ForwardStepSet P k (Δ k), pMin.1 = copp2BidirectionalLow P k.succ) ∧
      (∃ pMax ∈ copp2ForwardStepSet P k (Δ k), pMax.1 = copp2BidirectionalUpp P k.succ) := by
  rcases copp2_mem_bidirectionalReachableSet_iff_Icc hcopp k.succ with ⟨hle, hIcc_eq, hmem_iff⟩
  have hproj : Prod.fst '' copp2ForwardStepSet P k (Δ k) =
      (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) '' P.bidirectionalReachableSet k.succ := by
    rw [hIcc_eq]
    ext r
    simp only [Set.mem_image, Prod.exists, exists_and_right, exists_eq_right,
      mem_copp2ForwardStepSet_iff]
    have hz := copp2_bidirectionalReachableSet_succ_iff hcopp hdynMat hdynVec k (WithLp.toLp 2 ![r])
    have hr := (hmem_iff (WithLp.toLp 2 ![r])).symm
    simp only [Matrix.cons_val_zero] at hz hr
    rw [hr, hz]
    exact ⟨fun ⟨u, hm, hp, hb⟩ ↦ ⟨hb, u, hm, hp⟩, fun ⟨hb, u, hm, hp⟩ ↦ ⟨u, hm, hp, hb⟩⟩
  have hproj_Icc : Prod.fst '' copp2ForwardStepSet P k (Δ k) =
      Set.Icc (copp2BidirectionalLow P k.succ) (copp2BidirectionalUpp P k.succ) :=
    hproj.trans hIcc_eq
  have hlow_mem : copp2BidirectionalLow P k.succ ∈ Prod.fst '' copp2ForwardStepSet P k (Δ k) := by
    rw [hproj_Icc]; exact ⟨le_rfl, hle⟩
  have hupp_mem : copp2BidirectionalUpp P k.succ ∈ Prod.fst '' copp2ForwardStepSet P k (Δ k) := by
    rw [hproj_Icc]; exact ⟨hle, le_rfl⟩
  refine ⟨hproj_Icc, ?_, ?_, ?_, ?_⟩
  · rw [copp2BidirectionalLow_def, hproj]
  · rw [copp2BidirectionalUpp_def, hproj]
  · rcases hlow_mem with ⟨pMin, hpMin, hpEq⟩; exact ⟨pMin, hpMin, hpEq⟩
  · rcases hupp_mem with ⟨pMax, hpMax, hpEq⟩; exact ⟨pMax, hpMax, hpEq⟩

/-- **Exact preservation of trajectory feasibility (`document.tex:705, 734`)**: `(x, u)` is
feasible for `P` if and only if `(x, u)` is feasible and every stage state `x k` lies in
`P.bidirectionalReachableSet k`. -/
theorem isFeasibleTrajectory_iff_mem_bidirectionalReachableSet {d N : ℕ} {ιf : Fin N → Type*}
    {ιh : Fin N → Type*} (P : OppProgram d N ιf ιh)
    (x : Fin (N + 1) → EuclideanSpace ℝ (Fin d)) (u : Fin N → ℝ) :
    P.IsFeasibleTrajectory x u ↔
      P.IsFeasibleTrajectory x u ∧ ∀ k : Fin (N + 1), x k ∈ P.bidirectionalReachableSet k :=
  ⟨fun h ↦ ⟨h, h.mem_bidirectionalReachableSet P⟩, fun ⟨h, _⟩ ↦ h⟩

/-- Restricting `P.feasibleSetJoint` to trajectories taking values in `P.bidirectionalReachableSet`
leaves the joint feasible set unchanged. -/
theorem feasibleSetJoint_inter_bidirectionalReachableSet {d N : ℕ} {ιf : Fin N → Type*}
    {ιh : Fin N → Type*} (P : OppProgram d N ιf ιh) :
    { z ∈ P.feasibleSetJoint |
      ∀ k : Fin (N + 1), jointTrajState z k ∈ P.bidirectionalReachableSet k } =
      P.feasibleSetJoint := by
  ext z
  simp only [P.mem_feasibleSetJoint_iff]
  exact (isFeasibleTrajectory_iff_mem_bidirectionalReachableSet P _ _).symm

/-- Restricting global optimality comparisons to trajectories in `P.bidirectionalReachableSet` is
equivalent to `P.IsGlobalOptimalTrajectory`. -/
theorem isGlobalOptimalTrajectory_iff_restrict_bidirectionalReachableSet {d N : ℕ}
    {ιf : Fin N → Type*} {ιh : Fin N → Type*} (P : OppProgram d N ιf ιh)
    (x : Fin (N + 1) → EuclideanSpace ℝ (Fin d)) (u : Fin N → ℝ) :
    (P.IsFeasibleTrajectory x u ∧ (∀ k, x k ∈ P.bidirectionalReachableSet k) ∧
      ∀ x' u', P.IsFeasibleTrajectory x' u' → (∀ k, x' k ∈ P.bidirectionalReachableSet k) →
        P.totalCost x u ≤ P.totalCost x' u') ↔
      P.IsGlobalOptimalTrajectory x u := by
  rw [P.isGlobalOptimalTrajectory_iff]
  refine ⟨fun ⟨hf, _, hle⟩ ↦ ⟨hf, fun x' u' hf' ↦
    hle x' u' hf' (hf'.mem_bidirectionalReachableSet P)⟩,
    fun ⟨hf, hle⟩ ↦ ⟨hf, hf.mem_bidirectionalReachableSet P, fun x' u' hf' _ ↦ hle x' u' hf'⟩⟩

/-- **Exact preservation of `optimalValue` (`document.tex:705, 734`)**: restricting feasible
trajectories to `P.bidirectionalReachableSet` leaves `P.optimalValue` (and `V_0^\star` optimality)
identically unchanged. -/
theorem optimalValue_restrict_bidirectionalReachableSet {d N : ℕ} {ιf : Fin N → Type*}
    {ιh : Fin N → Type*} (P : OppProgram d N ιf ιh) :
    sInf { c : ℝ | ∃ x u, P.IsFeasibleTrajectory x u ∧
      (∀ k : Fin (N + 1), x k ∈ P.bidirectionalReachableSet k) ∧ c = P.totalCost x u } =
      P.optimalValue := by
  rw [P.optimalValue_def]
  congr 1; ext c
  simp only [Set.mem_ofPred_eq, ← and_assoc,
    ← isFeasibleTrajectory_iff_mem_bidirectionalReachableSet P]

/-- Augmenting `P` via `withExtraStateCon` with stage constraints satisfied on
`P.bidirectionalReachableSet k.castSucc` leaves `feasibleSetJoint`, `IsGlobalOptimalTrajectory`,
and `optimalValue` unchanged. -/
theorem withExtraStateCon_bidirectional_invariance {d N : ℕ} {ιf ιr : Fin N → Type*}
    {ιh : Fin N → Type*} (P : OppProgram d N ιf ιh)
    (rCon : (k : Fin N) → EuclideanSpace ℝ (Fin d) → ιr k → ℝ)
    (hr : ∀ (k : Fin N) (z : EuclideanSpace ℝ (Fin d)),
      z ∈ P.bidirectionalReachableSet k.castSucc → ∀ i : ιr k, rCon k z i ≤ 0) :
    (P.withExtraStateCon rCon).feasibleSetJoint = P.feasibleSetJoint ∧
      (∀ x u, (P.withExtraStateCon rCon).IsGlobalOptimalTrajectory x u ↔
        P.IsGlobalOptimalTrajectory x u) ∧
      (P.withExtraStateCon rCon).optimalValue = P.optimalValue := by
  have hfeas_eq : ∀ x u, (P.withExtraStateCon rCon).IsFeasibleTrajectory x u ↔
      P.IsFeasibleTrajectory x u := fun x u ↦ by
    rw [P.isFeasibleTrajectory_withExtraStateCon_iff]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun k i ↦
      hr k (x k.castSucc) (h.mem_bidirectionalReachableSet P k.castSucc) i⟩⟩
  refine ⟨by ext z; simp only [OppProgram.mem_feasibleSetJoint_iff, hfeas_eq],
    fun x u ↦ by
      simp only [OppProgram.isGlobalOptimalTrajectory_iff, OppProgram.withExtraStateCon_totalCost,
        hfeas_eq],
    by simp only [OppProgram.optimalValue_def, OppProgram.withExtraStateCon_totalCost, hfeas_eq]⟩

end Copp2AndOptimalityPreservation

end Papers.arxiv_2605_19089

end
