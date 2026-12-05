module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kübra Tanınmış, Elisabeth Gaar, Jon
   Lee, Ivana Ljubić, Markus Sinnl, "On solving integer bilevel optimization problems with a
   non-convex quadratic follower objective function using disjunctive cuts", arXiv:2610.01197,
   https://arxiv.org/abs/2610.01197v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_01197.CGLPSeparation
public import Papers.arxiv_2610_01197.RedundantDisjuncts

import PaperLib.Analysis.LocallyConvex.ConeSeparation
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Data.Set.Card

/-!
# Branch-and-Cut Global Convergence, Redundancy-Aware Separation, and BNQKP Benchmark

This module formalizes the improving-direction disjunctive-cut branch-and-cut (B&C) algorithm, its
finite global convergence theorem (both for full-disjunction CGLP separation and for
redundancy-aware CGLP separation with empty-active pruning and single-objective-disjunct shortcuts),
and a concrete non-convex quadratic knapsack benchmark instance from Sections 2.5, 3.1, 4.3, and
5.1 of Tanınmış, Gaar, Lee, Ljubić, and Sinnl (`arXiv:2610.01197`), under standard Lean axioms.

## Main declarations

- `branchLeaderLeCut`, `branchLeaderGeCut`, `branchFollowerLeCut`, `branchFollowerGeCut`:
  standard integer variable branching cuts `x_j ≤ k`, `x_j ≥ k + 1`, `y_j ≤ k`, and `y_j ≥ k + 1`.
- `NodeRelaxation.carrier_inter_intProd_subset_branchLeader`,
  `NodeRelaxation.carrier_inter_intProd_subset_branchFollower`, `boxWidth`,
  `exists_fract_coord_of_notMem_intProd`,
  `NodeRelaxation.branchLeader_excludes_and_reduces_boxWidth`,
  `NodeRelaxation.branchFollower_excludes_and_reduces_boxWidth`: integer partition across child
  relaxations, exclusion of fractional points, and strict reduction of `boxWidth` on both children.
- `BCSubproblem`, `BCSubproblem.width`, `BCSubproblem.root`, `BCSubproblem.addCut`: B&C node
  subproblems bundling node LP relaxations with certified integer variable boxes.
- `ILPQILP.incumbentBound`, `ILPQILP.bilevelBranchAndCut`, `ILPQILP.thm_convergence`:
  well-founded improving-direction disjunctive-cut B&C algorithm and its finite global convergence
  and completeness theorem under `IsBoundedSLR`.
- `ILPQILP.bilevelBranchAndCutRedundant`, `ILPQILP.thm_convergence_with_redundancy`,
  `closedFormActiveDisjuncts`, `NodeRelaxation.isRedundantDisjunct_of_notMem_closedForm`,
  `ILPQILP.thm_convergence_closedForm_redundancy`: redundancy-aware B&C algorithm handling
  `active = ∅` via `dummyPruneCut`, `active = {.obj}` via `objDisjunctCut`, and general
  `active.Nonempty` via `thm_separation_on`, together with global convergence and closed-form
  instantiation.
- `bnqkpBenchmark`, `bnqkpBenchmark_isBoundedSLR`, `bnqkpBenchmark_joint_nonvacuity`: concrete
  intended-domain non-convex quadratic knapsack instance (`BNQKP`) jointly witnessing indefinite
  `R`, bounded `ccrSLR`, linking capacity constraint, bilevel-infeasible root LP extreme-point
  minimizer, violated normalized CGLP separation cut, and exact recovery of the unique global
  bilevel optimum by `bilevelBranchAndCut`.

## Source correspondence

- `\label{sec:BC}` (`arxiv.tex` lines 556–576): `branchLeaderLeCut`, `branchLeaderGeCut`,
  `branchFollowerLeCut`, `branchFollowerGeCut`,
  `NodeRelaxation.carrier_inter_intProd_subset_branchLeader`,
  `NodeRelaxation.carrier_inter_intProd_subset_branchFollower`, `boxWidth`, `BCSubproblem`,
  `BCSubproblem.root`, `ILPQILP.bilevelBranchAndCut`.
- `\label{thm:convergence}` (`arxiv.tex` lines 563–574, Theorem 7): `ILPQILP.thm_convergence`.
- `\label{section:redundantDisjunctions}` and `\label{sec:implCGLP}` (`arxiv.tex` lines 666–668,
  797–804, and 836–841): `ILPQILP.bilevelBranchAndCutRedundant`,
  `ILPQILP.thm_convergence_with_redundancy`, `closedFormActiveDisjuncts`,
  `NodeRelaxation.isRedundantDisjunct_of_notMem_closedForm`,
  `ILPQILP.thm_convergence_closedForm_redundancy`.
- `\label{sec:instances}` (`arxiv.tex` lines 907–916, `BNQKP`): `bnqkpBenchmark`,
  `bnqkpBenchmark_isBoundedSLR`, `bnqkpBenchmark_joint_nonvacuity`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_01197

open scoped Matrix
open Set

/-! ### Integer branching cuts, lattice partition, and box-width reduction -/

section BranchingCuts

variable {n₁ n₂ m₁ m₂ mCut : ℕ}

/-- Downward leader-variable branching cut `x_j - k ≤ 0` (`x_j ≤ k`). -/
def branchLeaderLeCut (j : Fin n₁) (k : ℤ) : CGLPCut n₁ n₂ :=
  ⟨Pi.single j 1, 0, -(k : ℝ)⟩

lemma branchLeaderLeCut_def (j : Fin n₁) (k : ℤ) :
    (branchLeaderLeCut j k : CGLPCut n₁ n₂) = ⟨Pi.single j 1, 0, -(k : ℝ)⟩ := by rfl

@[simp] lemma branchLeaderLeCut_α (j : Fin n₁) (k : ℤ) :
    (branchLeaderLeCut j k : CGLPCut n₁ n₂).α = Pi.single j 1 := by rfl
@[simp] lemma branchLeaderLeCut_β (j : Fin n₁) (k : ℤ) :
    (branchLeaderLeCut j k : CGLPCut n₁ n₂).β = 0 := by rfl
@[simp] lemma branchLeaderLeCut_γ (j : Fin n₁) (k : ℤ) :
    (branchLeaderLeCut j k : CGLPCut n₁ n₂).γ = -(k : ℝ) := by rfl

lemma branchLeaderLeCut_eval (j : Fin n₁) (k : ℤ) (z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)) :
    (branchLeaderLeCut j k : CGLPCut n₁ n₂).eval z = z.1 j - (k : ℝ) := by
  simp [sub_eq_add_neg]

lemma branchLeaderLeCut_eval_le_zero_iff (j : Fin n₁) (k : ℤ)
    (z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)) :
    (branchLeaderLeCut j k : CGLPCut n₁ n₂).eval z ≤ 0 ↔ z.1 j ≤ (k : ℝ) := by
  rw [branchLeaderLeCut_eval, sub_nonpos]

/-- Upward leader-variable branching cut `-x_j + (k + 1) ≤ 0` (`k + 1 ≤ x_j`). -/
def branchLeaderGeCut (j : Fin n₁) (k : ℤ) : CGLPCut n₁ n₂ :=
  ⟨Pi.single j (-1), 0, ((k + 1 : ℤ) : ℝ)⟩

lemma branchLeaderGeCut_def (j : Fin n₁) (k : ℤ) :
    (branchLeaderGeCut j k : CGLPCut n₁ n₂) = ⟨Pi.single j (-1), 0, ((k + 1 : ℤ) : ℝ)⟩ := by rfl

@[simp] lemma branchLeaderGeCut_α (j : Fin n₁) (k : ℤ) :
    (branchLeaderGeCut j k : CGLPCut n₁ n₂).α = Pi.single j (-1) := by rfl
@[simp] lemma branchLeaderGeCut_β (j : Fin n₁) (k : ℤ) :
    (branchLeaderGeCut j k : CGLPCut n₁ n₂).β = 0 := by rfl
@[simp] lemma branchLeaderGeCut_γ (j : Fin n₁) (k : ℤ) :
    (branchLeaderGeCut j k : CGLPCut n₁ n₂).γ = ((k + 1 : ℤ) : ℝ) := by rfl

lemma branchLeaderGeCut_eval (j : Fin n₁) (k : ℤ) (z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)) :
    (branchLeaderGeCut j k : CGLPCut n₁ n₂).eval z = -z.1 j + ((k + 1 : ℤ) : ℝ) := by
  simp

lemma branchLeaderGeCut_eval_le_zero_iff (j : Fin n₁) (k : ℤ)
    (z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)) :
    (branchLeaderGeCut j k : CGLPCut n₁ n₂).eval z ≤ 0 ↔ ((k + 1 : ℤ) : ℝ) ≤ z.1 j := by
  rw [branchLeaderGeCut_eval]; constructor <;> intro h <;> linarith

/-- Downward follower-variable branching cut `y_j - k ≤ 0` (`y_j ≤ k`). -/
def branchFollowerLeCut (j : Fin n₂) (k : ℤ) : CGLPCut n₁ n₂ :=
  ⟨0, Pi.single j 1, -(k : ℝ)⟩

lemma branchFollowerLeCut_def (j : Fin n₂) (k : ℤ) :
    (branchFollowerLeCut j k : CGLPCut n₁ n₂) = ⟨0, Pi.single j 1, -(k : ℝ)⟩ := by rfl

@[simp] lemma branchFollowerLeCut_α (j : Fin n₂) (k : ℤ) :
    (branchFollowerLeCut j k : CGLPCut n₁ n₂).α = 0 := by rfl
@[simp] lemma branchFollowerLeCut_β (j : Fin n₂) (k : ℤ) :
    (branchFollowerLeCut j k : CGLPCut n₁ n₂).β = Pi.single j 1 := by rfl
@[simp] lemma branchFollowerLeCut_γ (j : Fin n₂) (k : ℤ) :
    (branchFollowerLeCut j k : CGLPCut n₁ n₂).γ = -(k : ℝ) := by rfl

lemma branchFollowerLeCut_eval (j : Fin n₂) (k : ℤ) (z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)) :
    (branchFollowerLeCut j k : CGLPCut n₁ n₂).eval z = z.2 j - (k : ℝ) := by
  simp [sub_eq_add_neg]

lemma branchFollowerLeCut_eval_le_zero_iff (j : Fin n₂) (k : ℤ)
    (z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)) :
    (branchFollowerLeCut j k : CGLPCut n₁ n₂).eval z ≤ 0 ↔ z.2 j ≤ (k : ℝ) := by
  rw [branchFollowerLeCut_eval, sub_nonpos]

/-- Upward follower-variable branching cut `-y_j + (k + 1) ≤ 0` (`k + 1 ≤ y_j`). -/
def branchFollowerGeCut (j : Fin n₂) (k : ℤ) : CGLPCut n₁ n₂ :=
  ⟨0, Pi.single j (-1), ((k + 1 : ℤ) : ℝ)⟩

lemma branchFollowerGeCut_def (j : Fin n₂) (k : ℤ) :
    (branchFollowerGeCut j k : CGLPCut n₁ n₂) = ⟨0, Pi.single j (-1), ((k + 1 : ℤ) : ℝ)⟩ := by rfl

@[simp] lemma branchFollowerGeCut_α (j : Fin n₂) (k : ℤ) :
    (branchFollowerGeCut j k : CGLPCut n₁ n₂).α = 0 := by rfl
@[simp] lemma branchFollowerGeCut_β (j : Fin n₂) (k : ℤ) :
    (branchFollowerGeCut j k : CGLPCut n₁ n₂).β = Pi.single j (-1) := by rfl
@[simp] lemma branchFollowerGeCut_γ (j : Fin n₂) (k : ℤ) :
    (branchFollowerGeCut j k : CGLPCut n₁ n₂).γ = ((k + 1 : ℤ) : ℝ) := by rfl

lemma branchFollowerGeCut_eval (j : Fin n₂) (k : ℤ) (z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)) :
    (branchFollowerGeCut j k : CGLPCut n₁ n₂).eval z = -z.2 j + ((k + 1 : ℤ) : ℝ) := by
  simp

lemma branchFollowerGeCut_eval_le_zero_iff (j : Fin n₂) (k : ℤ)
    (z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)) :
    (branchFollowerGeCut j k : CGLPCut n₁ n₂).eval z ≤ 0 ↔ ((k + 1 : ℤ) : ℝ) ≤ z.2 j := by
  rw [branchFollowerGeCut_eval]; constructor <;> intro h <;> linarith

/-- Branching on leader coordinate `j` at threshold `k` preserves all integer solutions of `Rnode`:
every `z ∈ Rnode.carrier ∩ ℤ^n` belongs to at least one of the two child relaxations. -/
theorem NodeRelaxation.carrier_inter_intProd_subset_branchLeader
    (Rnode : NodeRelaxation n₁ n₂ m₁ m₂ mCut) (j : Fin n₁) (k : ℤ) :
    Rnode.carrier ∩ intProd n₁ n₂ ⊆
      (Rnode.addCut (branchLeaderLeCut j k)).carrier ∪
        (Rnode.addCut (branchLeaderGeCut j k)).carrier := by
  rintro z ⟨hzC, hzI⟩
  obtain ⟨m, hm⟩ := mem_intPoints_iff.mp (mem_intProd_iff.mp hzI).1 j
  rcases le_or_gt m k with hle | hgt
  · exact Or.inl (Rnode.mem_addCut_carrier_iff.mpr
      ⟨hzC, (branchLeaderLeCut_eval_le_zero_iff j k z).mpr (hm ▸ Int.cast_le.mpr hle)⟩)
  · exact Or.inr (Rnode.mem_addCut_carrier_iff.mpr
      ⟨hzC, (branchLeaderGeCut_eval_le_zero_iff j k z).mpr (hm ▸ Int.cast_le.mpr (by omega))⟩)

/-- Branching on follower coordinate `j` at threshold `k` preserves all integer solutions of
`Rnode`: every `z ∈ Rnode.carrier ∩ ℤ^n` belongs to at least one of the two child relaxations. -/
theorem NodeRelaxation.carrier_inter_intProd_subset_branchFollower
    (Rnode : NodeRelaxation n₁ n₂ m₁ m₂ mCut) (j : Fin n₂) (k : ℤ) :
    Rnode.carrier ∩ intProd n₁ n₂ ⊆
      (Rnode.addCut (branchFollowerLeCut j k)).carrier ∪
        (Rnode.addCut (branchFollowerGeCut j k)).carrier := by
  rintro z ⟨hzC, hzI⟩
  obtain ⟨m, hm⟩ := mem_intPoints_iff.mp (mem_intProd_iff.mp hzI).2 j
  rcases le_or_gt m k with hle | hgt
  · exact Or.inl (Rnode.mem_addCut_carrier_iff.mpr
      ⟨hzC, (branchFollowerLeCut_eval_le_zero_iff j k z).mpr (hm ▸ Int.cast_le.mpr hle)⟩)
  · exact Or.inr (Rnode.mem_addCut_carrier_iff.mpr
      ⟨hzC, (branchFollowerGeCut_eval_le_zero_iff j k z).mpr (hm ▸ Int.cast_le.mpr (by omega))⟩)

/-- Total integer box width `∑ⱼ (xHi_j - xLo_j)₊ + ∑ⱼ (yHi_j - yLo_j)₊` measuring the remaining
branching depth of a node variable box. -/
def boxWidth (xLo xHi : Fin n₁ → ℤ) (yLo yHi : Fin n₂ → ℤ) : ℕ :=
  (∑ j, (xHi j - xLo j).toNat) + ∑ j, (yHi j - yLo j).toNat

lemma boxWidth_def (xLo xHi : Fin n₁ → ℤ) (yLo yHi : Fin n₂ → ℤ) :
    boxWidth xLo xHi yLo yHi =
      (∑ j, (xHi j - xLo j).toNat) + ∑ j, (yHi j - yLo j).toNat := by rfl

/-- Every fractional point `zStar ∉ intProd n₁ n₂` has at least one leader or follower coordinate
strictly differing from its integer floor. -/
theorem exists_fract_coord_of_notMem_intProd {zStar : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)}
    (hfrac : zStar ∉ intProd n₁ n₂) :
    (∃ j : Fin n₁, (⌊zStar.1 j⌋ : ℝ) ≠ zStar.1 j) ∨
      (∃ j : Fin n₂, (⌊zStar.2 j⌋ : ℝ) ≠ zStar.2 j) := by
  rw [mem_intProd_iff, mem_intPoints_iff_floor_eq, mem_intPoints_iff_floor_eq] at hfrac
  by_contra hnone; push Not at hnone; exact hfrac hnone

private lemma sum_toNat_update_hi_lt {n : ℕ} {lo hi : Fin n → ℤ} (j : Fin n) {k : ℤ}
    (hlo : lo j ≤ k) (hk : k < hi j) :
    (∑ j', (Function.update hi j k j' - lo j').toNat) < ∑ j', (hi j' - lo j').toNat := by
  classical
  refine Finset.sum_lt_sum (fun j' _ ↦ ?_) ⟨j, Finset.mem_univ j, by simp; omega⟩
  by_cases h : j' = j
  · subst h; simp; omega
  · simp [Function.update_of_ne h]

private lemma sum_toNat_update_lo_lt {n : ℕ} {lo hi : Fin n → ℤ} (j : Fin n) {k : ℤ}
    (hlo : lo j ≤ k) (hk : k + 1 ≤ hi j) :
    (∑ j', (hi j' - Function.update lo j (k + 1) j').toNat) < ∑ j', (hi j' - lo j').toNat := by
  classical
  refine Finset.sum_lt_sum (fun j' _ ↦ ?_) ⟨j, Finset.mem_univ j, by simp; omega⟩
  by_cases h : j' = j
  · subst h; simp; omega
  · simp [Function.update_of_ne h]

private lemma update_le_and_bounds {n : ℕ} {lo hi : Fin n → ℤ} (hle : ∀ j', lo j' ≤ hi j')
    (j : Fin n) {k : ℤ} (hlo : lo j ≤ k) (hk : k < hi j) :
    (∀ j', lo j' ≤ Function.update hi j k j') ∧
      (∀ j', Function.update lo j (k + 1) j' ≤ hi j') := by
  refine ⟨fun j' ↦ ?_, fun j' ↦ ?_⟩ <;> by_cases h : j' = j
  · subst h; simpa using hlo
  · simpa [Function.update_of_ne h] using hle j'
  · subst h; simp only [Function.update_self]; omega
  · simpa [Function.update_of_ne h] using hle j'

/-- Branching at `k = ⌊zStar.1 j⌋` on a fractional leader coordinate `j` of `zStar ∈ Rnode.carrier`
excludes `zStar` from both child relaxations, preserves certified non-degenerate integer box
bounds, and strictly decreases `boxWidth` on both children. -/
theorem NodeRelaxation.branchLeader_excludes_and_reduces_boxWidth
    (Rnode : NodeRelaxation n₁ n₂ m₁ m₂ mCut) {xLo xHi : Fin n₁ → ℤ} {yLo yHi : Fin n₂ → ℤ}
    (hbox : Rnode.HasBoxBounds xLo xHi yLo yHi) (hxLe : ∀ j', xLo j' ≤ xHi j')
    {zStar : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)} (hzStar : zStar ∈ Rnode.carrier)
    {j : Fin n₁} (hfrac : (⌊zStar.1 j⌋ : ℝ) ≠ zStar.1 j) :
    let k := ⌊zStar.1 j⌋
    (zStar ∉ (Rnode.addCut (branchLeaderLeCut j k)).carrier ∧
      zStar ∉ (Rnode.addCut (branchLeaderGeCut j k)).carrier) ∧
    ((∀ j', xLo j' ≤ Function.update xHi j k j') ∧
      (Rnode.addCut (branchLeaderLeCut j k)).HasBoxBounds xLo (Function.update xHi j k) yLo yHi ∧
      boxWidth xLo (Function.update xHi j k) yLo yHi < boxWidth xLo xHi yLo yHi) ∧
    ((∀ j', Function.update xLo j (k + 1) j' ≤ xHi j') ∧
      (Rnode.addCut (branchLeaderGeCut j k)).HasBoxBounds
        (Function.update xLo j (k + 1)) xHi yLo yHi ∧
      boxWidth (Function.update xLo j (k + 1)) xHi yLo yHi < boxWidth xLo xHi yLo yHi) := by
  dsimp only
  have hlt_fl : zStar.1 j < (⌊zStar.1 j⌋ : ℝ) + 1 := Int.lt_floor_add_one (zStar.1 j)
  set k : ℤ := ⌊zStar.1 j⌋
  have hk_lt : (k : ℝ) < zStar.1 j := lt_of_le_of_ne (Int.floor_le (zStar.1 j)) hfrac
  have hlt_k1 : zStar.1 j < ((k + 1 : ℤ) : ℝ) := by push_cast; exact hlt_fl
  obtain ⟨hxStar, _⟩ := Rnode.hasBoxBounds_iff.mp hbox zStar hzStar
  have hxLo_k : xLo j ≤ k := Int.le_floor.mpr (hxStar j).1
  have hk_xHi : k < xHi j := Int.cast_lt.mp (hk_lt.trans_le (hxStar j).2)
  obtain ⟨hUpdHi, hUpdLo⟩ := update_le_and_bounds hxLe j hxLo_k hk_xHi
  have hbwLe : boxWidth xLo (Function.update xHi j k) yLo yHi < boxWidth xLo xHi yLo yHi := by
    rw [boxWidth_def, boxWidth_def]
    exact Nat.add_lt_add_right (sum_toNat_update_hi_lt j hxLo_k hk_xHi) _
  have hbwGe : boxWidth (Function.update xLo j (k + 1)) xHi yLo yHi < boxWidth xLo xHi yLo yHi := by
    rw [boxWidth_def, boxWidth_def]
    exact Nat.add_lt_add_right (sum_toNat_update_lo_lt j hxLo_k (by omega)) _
  refine ⟨⟨fun h ↦ not_lt_of_ge ((branchLeaderLeCut_eval_le_zero_iff j k zStar).mp
      (Rnode.mem_addCut_carrier_iff.mp h).2) hk_lt,
    fun h ↦ not_lt_of_ge ((branchLeaderGeCut_eval_le_zero_iff j k zStar).mp
      (Rnode.mem_addCut_carrier_iff.mp h).2) hlt_k1⟩,
    ⟨hUpdHi, ((Rnode.addCut (branchLeaderLeCut j k)).hasBoxBounds_iff.mpr fun z hz ↦ ?_), hbwLe⟩,
    ⟨hUpdLo, ((Rnode.addCut (branchLeaderGeCut j k)).hasBoxBounds_iff.mpr fun z hz ↦ ?_), hbwGe⟩⟩
  · obtain ⟨hzC, hcut⟩ := Rnode.mem_addCut_carrier_iff.mp hz
    obtain ⟨hx, hy⟩ := Rnode.hasBoxBounds_iff.mp hbox z hzC
    refine ⟨fun j' ↦ ⟨(hx j').1, ?_⟩, hy⟩
    by_cases h : j' = j
    · subst j'; simpa using (branchLeaderLeCut_eval_le_zero_iff j k z).mp hcut
    · simpa [Function.update_of_ne h] using (hx j').2
  · obtain ⟨hzC, hcut⟩ := Rnode.mem_addCut_carrier_iff.mp hz
    obtain ⟨hx, hy⟩ := Rnode.hasBoxBounds_iff.mp hbox z hzC
    refine ⟨fun j' ↦ ⟨?_, (hx j').2⟩, hy⟩
    by_cases h : j' = j
    · subst j'; simpa using (branchLeaderGeCut_eval_le_zero_iff j k z).mp hcut
    · simpa [Function.update_of_ne h] using (hx j').1

/-- Branching at `k = ⌊zStar.2 j⌋` on a fractional follower coordinate `j` of
`zStar ∈ Rnode.carrier` excludes `zStar` from both child relaxations, preserves certified
non-degenerate integer box bounds, and strictly decreases `boxWidth` on both children. -/
theorem NodeRelaxation.branchFollower_excludes_and_reduces_boxWidth
    (Rnode : NodeRelaxation n₁ n₂ m₁ m₂ mCut) {xLo xHi : Fin n₁ → ℤ} {yLo yHi : Fin n₂ → ℤ}
    (hbox : Rnode.HasBoxBounds xLo xHi yLo yHi) (hyLe : ∀ j', yLo j' ≤ yHi j')
    {zStar : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)} (hzStar : zStar ∈ Rnode.carrier)
    {j : Fin n₂} (hfrac : (⌊zStar.2 j⌋ : ℝ) ≠ zStar.2 j) :
    let k := ⌊zStar.2 j⌋
    (zStar ∉ (Rnode.addCut (branchFollowerLeCut j k)).carrier ∧
      zStar ∉ (Rnode.addCut (branchFollowerGeCut j k)).carrier) ∧
    ((∀ j', yLo j' ≤ Function.update yHi j k j') ∧
      (Rnode.addCut (branchFollowerLeCut j k)).HasBoxBounds xLo xHi yLo (Function.update yHi j k) ∧
      boxWidth xLo xHi yLo (Function.update yHi j k) < boxWidth xLo xHi yLo yHi) ∧
    ((∀ j', Function.update yLo j (k + 1) j' ≤ yHi j') ∧
      (Rnode.addCut (branchFollowerGeCut j k)).HasBoxBounds
        xLo xHi (Function.update yLo j (k + 1)) yHi ∧
      boxWidth xLo xHi (Function.update yLo j (k + 1)) yHi < boxWidth xLo xHi yLo yHi) := by
  dsimp only
  have hlt_fl : zStar.2 j < (⌊zStar.2 j⌋ : ℝ) + 1 := Int.lt_floor_add_one (zStar.2 j)
  set k : ℤ := ⌊zStar.2 j⌋
  have hk_lt : (k : ℝ) < zStar.2 j := lt_of_le_of_ne (Int.floor_le (zStar.2 j)) hfrac
  have hlt_k1 : zStar.2 j < ((k + 1 : ℤ) : ℝ) := by push_cast; exact hlt_fl
  obtain ⟨_, hyStar⟩ := Rnode.hasBoxBounds_iff.mp hbox zStar hzStar
  have hyLo_k : yLo j ≤ k := Int.le_floor.mpr (hyStar j).1
  have hk_yHi : k < yHi j := Int.cast_lt.mp (hk_lt.trans_le (hyStar j).2)
  obtain ⟨hUpdHi, hUpdLo⟩ := update_le_and_bounds hyLe j hyLo_k hk_yHi
  have hbwLe : boxWidth xLo xHi yLo (Function.update yHi j k) < boxWidth xLo xHi yLo yHi := by
    rw [boxWidth_def, boxWidth_def]
    exact Nat.add_lt_add_left (sum_toNat_update_hi_lt j hyLo_k hk_yHi) _
  have hbwGe : boxWidth xLo xHi (Function.update yLo j (k + 1)) yHi < boxWidth xLo xHi yLo yHi := by
    rw [boxWidth_def, boxWidth_def]
    exact Nat.add_lt_add_left (sum_toNat_update_lo_lt j hyLo_k (by omega)) _
  refine ⟨⟨fun h ↦ not_lt_of_ge ((branchFollowerLeCut_eval_le_zero_iff j k zStar).mp
      (Rnode.mem_addCut_carrier_iff.mp h).2) hk_lt,
    fun h ↦ not_lt_of_ge ((branchFollowerGeCut_eval_le_zero_iff j k zStar).mp
      (Rnode.mem_addCut_carrier_iff.mp h).2) hlt_k1⟩,
    ⟨hUpdHi, ((Rnode.addCut (branchFollowerLeCut j k)).hasBoxBounds_iff.mpr fun z hz ↦ ?_), hbwLe⟩,
    ⟨hUpdLo, ((Rnode.addCut (branchFollowerGeCut j k)).hasBoxBounds_iff.mpr fun z hz ↦ ?_), hbwGe⟩⟩
  · obtain ⟨hzC, hcut⟩ := Rnode.mem_addCut_carrier_iff.mp hz
    obtain ⟨hx, hy⟩ := Rnode.hasBoxBounds_iff.mp hbox z hzC
    refine ⟨hx, fun j' ↦ ⟨(hy j').1, ?_⟩⟩
    by_cases h : j' = j
    · subst j'; simpa using (branchFollowerLeCut_eval_le_zero_iff j k z).mp hcut
    · simpa [Function.update_of_ne h] using (hy j').2
  · obtain ⟨hzC, hcut⟩ := Rnode.mem_addCut_carrier_iff.mp hz
    obtain ⟨hx, hy⟩ := Rnode.hasBoxBounds_iff.mp hbox z hzC
    refine ⟨hx, fun j' ↦ ⟨?_, (hy j').2⟩⟩
    by_cases h : j' = j
    · subst j'; simpa using (branchFollowerGeCut_eval_le_zero_iff j k z).mp hcut
    · simpa [Function.update_of_ne h] using (hy j').1

end BranchingCuts

/-! ### Branch-and-cut node subproblems, recursion, and finite global convergence -/

/-- Branch-and-cut tree subproblem for `P` bundling an LP node relaxation `node` with certified
non-degenerate local integer variable bounds `[xLo, xHi] × [yLo, yHi]`. -/
structure BCSubproblem {n₁ n₂ m₁ m₂ : ℕ} (P : ILPQILP n₁ n₂ m₁ m₂) where
  /-- Number of accumulated disjunctive cuts and branching inequalities at this node. -/
  mCut : ℕ
  /-- Node LP relaxation polyhedron augmenting `ccrSLR`. -/
  node : NodeRelaxation n₁ n₂ m₁ m₂ mCut
  /-- Identification of `node.prob` with `P`. -/
  hprob : node.prob = P
  /-- Local integer lower bounds on leader variables. -/
  xLo : Fin n₁ → ℤ
  /-- Local integer upper bounds on leader variables. -/
  xHi : Fin n₁ → ℤ
  /-- Local integer lower bounds on follower variables. -/
  yLo : Fin n₂ → ℤ
  /-- Local integer upper bounds on follower variables. -/
  yHi : Fin n₂ → ℤ
  /-- Non-degeneracy of the local leader variable box `xLo ≤ xHi`. -/
  hxLe : ∀ j, xLo j ≤ xHi j
  /-- Non-degeneracy of the local follower variable box `yLo ≤ yHi`. -/
  hyLe : ∀ j, yLo j ≤ yHi j
  /-- Containment of `node.carrier` in the integer box `[xLo, xHi] × [yLo, yHi]`. -/
  hbox : node.HasBoxBounds xLo xHi yLo yHi

section BranchAndCutAlgorithm

variable {n₁ n₂ m₁ m₂ : ℕ}

/-- Remaining integer box width `boxWidth N.xLo N.xHi N.yLo N.yHi` of a subproblem `N`. -/
def BCSubproblem.width {P : ILPQILP n₁ n₂ m₁ m₂} (N : BCSubproblem P) : ℕ :=
  boxWidth N.xLo N.xHi N.yLo N.yHi

lemma BCSubproblem.width_def {P : ILPQILP n₁ n₂ m₁ m₂} (N : BCSubproblem P) :
    N.width = boxWidth N.xLo N.xHi N.yLo N.yHi := by rfl

/-- Root B&C subproblem initialized at `P.rootNodeRelaxation` (`ccrSLR`) under `IsBoundedSLR`. -/
noncomputable def BCSubproblem.root (P : ILPQILP n₁ n₂ m₁ m₂)
    (hbdd : P.IsBoundedSLR) : BCSubproblem P :=
  let hEx := P.exists_intBox_slrRel hbdd
  let xLo := Classical.choose hEx
  let hEx₂ := Classical.choose_spec hEx
  let xHi := Classical.choose hEx₂
  have hxSpec := Classical.choose_spec hEx₂
  { mCut := 0
    node := P.rootNodeRelaxation
    hprob := P.rootNodeRelaxation_prob
    xLo := xLo
    xHi := xHi
    yLo := P.ℓ
    yHi := fun j ↦ max (P.ℓ j) (P.u j)
    hxLe := hxSpec.1
    hyLe := fun j ↦ le_max_left (P.ℓ j) (P.u j)
    hbox := P.rootNodeRelaxation.hasBoxBounds_iff.mpr fun z hz ↦ by
      have hzSLR : z ∈ P.slrRel := by simpa using hz
      have hy := (P.followerConstrReal_iff.mp (P.mem_slrRel_iff.mp hzSLR).2).2
      exact ⟨hxSpec.2 z hzSLR, fun j ↦ ⟨(hy j).1,
        (hy j).2.trans (Int.cast_le.mpr (le_max_right (P.ℓ j) (P.u j)))⟩⟩ }

@[simp]
lemma BCSubproblem.root_mCut (P : ILPQILP n₁ n₂ m₁ m₂) (hbdd : P.IsBoundedSLR) :
    (BCSubproblem.root P hbdd).mCut = 0 := by rfl

@[simp]
lemma BCSubproblem.root_carrier (P : ILPQILP n₁ n₂ m₁ m₂) (hbdd : P.IsBoundedSLR) :
    (BCSubproblem.root P hbdd).node.carrier = P.slrRel := by
  simp [BCSubproblem.root]

/-- Append a disjunctive cut `cut` to a B&C subproblem while keeping the same local variable box. -/
def BCSubproblem.addCut {P : ILPQILP n₁ n₂ m₁ m₂} (N : BCSubproblem P)
    (cut : CGLPCut n₁ n₂) : BCSubproblem P where
  mCut := N.mCut + 1
  node := N.node.addCut cut
  hprob := (N.node.addCut_prob cut).trans N.hprob
  xLo := N.xLo
  xHi := N.xHi
  yLo := N.yLo
  yHi := N.yHi
  hxLe := N.hxLe
  hyLe := N.hyLe
  hbox := (N.node.addCut cut).hasBoxBounds_iff.mpr fun z hz ↦
    N.node.hasBoxBounds_iff.mp N.hbox z (N.node.mem_addCut_carrier_iff.mp hz).1

@[simp]
lemma BCSubproblem.addCut_width {P : ILPQILP n₁ n₂ m₁ m₂} (N : BCSubproblem P)
    (cut : CGLPCut n₁ n₂) : (N.addCut cut).width = N.width := by rfl

@[simp]
lemma BCSubproblem.addCut_carrier {P : ILPQILP n₁ n₂ m₁ m₂} (N : BCSubproblem P)
    (cut : CGLPCut n₁ n₂) :
    (N.addCut cut).node.carrier = N.node.carrier ∩ {z | cut.eval z ≤ 0} :=
  N.node.addCut_carrier cut

private noncomputable def BCSubproblem.branchLeaderLeft {P : ILPQILP n₁ n₂ m₁ m₂}
    (N : BCSubproblem P) (j : Fin n₁) (zStar : (Fin n₁ → ℝ) × (Fin n₂ → ℝ))
    (hzStar : zStar ∈ N.node.carrier) (hfrac : (⌊zStar.1 j⌋ : ℝ) ≠ zStar.1 j) : BCSubproblem P :=
  let hbr := (N.node.branchLeader_excludes_and_reduces_boxWidth N.hbox N.hxLe hzStar hfrac).2.1
  ⟨N.mCut + 1, N.node.addCut (branchLeaderLeCut j ⌊zStar.1 j⌋),
    (N.node.addCut_prob _).trans N.hprob, N.xLo, Function.update N.xHi j ⌊zStar.1 j⌋,
    N.yLo, N.yHi, hbr.1, N.hyLe, hbr.2.1⟩

private noncomputable def BCSubproblem.branchLeaderRight {P : ILPQILP n₁ n₂ m₁ m₂}
    (N : BCSubproblem P) (j : Fin n₁) (zStar : (Fin n₁ → ℝ) × (Fin n₂ → ℝ))
    (hzStar : zStar ∈ N.node.carrier) (hfrac : (⌊zStar.1 j⌋ : ℝ) ≠ zStar.1 j) : BCSubproblem P :=
  let hbr := (N.node.branchLeader_excludes_and_reduces_boxWidth N.hbox N.hxLe hzStar hfrac).2.2
  ⟨N.mCut + 1, N.node.addCut (branchLeaderGeCut j ⌊zStar.1 j⌋),
    (N.node.addCut_prob _).trans N.hprob, Function.update N.xLo j (⌊zStar.1 j⌋ + 1), N.xHi,
    N.yLo, N.yHi, hbr.1, N.hyLe, hbr.2.1⟩

private noncomputable def BCSubproblem.branchFollowerLeft {P : ILPQILP n₁ n₂ m₁ m₂}
    (N : BCSubproblem P) (j : Fin n₂) (zStar : (Fin n₁ → ℝ) × (Fin n₂ → ℝ))
    (hzStar : zStar ∈ N.node.carrier) (hfrac : (⌊zStar.2 j⌋ : ℝ) ≠ zStar.2 j) : BCSubproblem P :=
  let hbr := (N.node.branchFollower_excludes_and_reduces_boxWidth N.hbox N.hyLe hzStar hfrac).2.1
  ⟨N.mCut + 1, N.node.addCut (branchFollowerLeCut j ⌊zStar.2 j⌋),
    (N.node.addCut_prob _).trans N.hprob, N.xLo, N.xHi,
    N.yLo, Function.update N.yHi j ⌊zStar.2 j⌋, N.hxLe, hbr.1, hbr.2.1⟩

private noncomputable def BCSubproblem.branchFollowerRight {P : ILPQILP n₁ n₂ m₁ m₂}
    (N : BCSubproblem P) (j : Fin n₂) (zStar : (Fin n₁ → ℝ) × (Fin n₂ → ℝ))
    (hzStar : zStar ∈ N.node.carrier) (hfrac : (⌊zStar.2 j⌋ : ℝ) ≠ zStar.2 j) : BCSubproblem P :=
  let hbr := (N.node.branchFollower_excludes_and_reduces_boxWidth N.hbox N.hyLe hzStar hfrac).2.2
  ⟨N.mCut + 1, N.node.addCut (branchFollowerGeCut j ⌊zStar.2 j⌋),
    (N.node.addCut_prob _).trans N.hprob, N.xLo, N.xHi,
    Function.update N.yLo j (⌊zStar.2 j⌋ + 1), N.yHi, N.hxLe, hbr.1, hbr.2.1⟩

private lemma BCSubproblem.addCut_ncard_lt {P : ILPQILP n₁ n₂ m₁ m₂} (hbdd : P.IsBoundedSLR)
    (N : BCSubproblem P) {cut : CGLPCut n₁ n₂} {zStar : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)}
    (hzC : zStar ∈ N.node.carrier) (hzI : zStar ∈ intProd n₁ n₂) (hpos : 0 < cut.eval zStar) :
    ((N.addCut cut).node.carrier ∩ intProd n₁ n₂).ncard <
      (N.node.carrier ∩ intProd n₁ n₂).ncard := by
  have hfin := N.node.finite_carrier_inter_intProd_of_isBoundedSLR (N.hprob.symm ▸ hbdd)
  refine Set.ncard_lt_ncard ⟨fun z ⟨hz', hzI'⟩ ↦ ⟨(N.node.mem_addCut_carrier_iff.mp hz').1, hzI'⟩,
    fun hsub ↦ not_lt_of_ge (N.node.mem_addCut_carrier_iff.mp (hsub ⟨hzC, hzI⟩).1).2 hpos⟩ hfin

/-- Incumbent objective upper bound `UB ∈ WithTop ℝ`: `⊤` when no incumbent has been recorded and
`P.leaderObj z` when `inc = some z`. -/
def ILPQILP.incumbentBound (P : ILPQILP n₁ n₂ m₁ m₂) :
    Option ((Fin n₁ → ℝ) × (Fin n₂ → ℝ)) → WithTop ℝ
  | none => ⊤
  | some z => (P.leaderObj z : WithTop ℝ)

@[simp]
lemma ILPQILP.incumbentBound_none (P : ILPQILP n₁ n₂ m₁ m₂) :
    P.incumbentBound none = ⊤ := by rfl

@[simp]
lemma ILPQILP.incumbentBound_some (P : ILPQILP n₁ n₂ m₁ m₂)
    (z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)) :
    P.incumbentBound (some z) = (P.leaderObj z : WithTop ℝ) := by rfl

private noncomputable def leaderObjCLM (P : ILPQILP n₁ n₂ m₁ m₂) :
    ((Fin n₁ → ℝ) × (Fin n₂ → ℝ)) →L[ℝ] ℝ :=
  (∑ j, P.c j • (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.fst ℝ _ _)) +
    (∑ j, P.d j • (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℝ _ _))

private lemma exists_extreme_min_node (P : ILPQILP n₁ n₂ m₁ m₂) (hbdd : P.IsBoundedSLR)
    (N : BCSubproblem P) (hne : N.node.carrier.Nonempty) :
    ∃ zStar ∈ Set.extremePoints ℝ N.node.carrier,
      ∀ z ∈ N.node.carrier, P.leaderObj zStar ≤ P.leaderObj z := by
  have hcomp := N.node.isCompact_carrier_of_isBoundedSLR (N.hprob.symm ▸ hbdd)
  obtain ⟨zStar, hext, hmin⟩ := hcomp.exists_mem_extremePoints_isMinOn hne (leaderObjCLM P)
  have heval : ∀ z, leaderObjCLM P z = P.leaderObj z := fun z ↦ by
    rw [P.leaderObj_apply]; simp [leaderObjCLM, dotProduct]
  exact ⟨zStar, hext, fun z hz ↦ by simpa only [heval] using hmin z hz⟩

private noncomputable def chooseExtremeMin (P : ILPQILP n₁ n₂ m₁ m₂) (hbdd : P.IsBoundedSLR)
    (N : BCSubproblem P) (hne : N.node.carrier.Nonempty) : (Fin n₁ → ℝ) × (Fin n₂ → ℝ) :=
  Classical.choose (exists_extreme_min_node P hbdd N hne)

private lemma chooseExtremeMin_spec (P : ILPQILP n₁ n₂ m₁ m₂) (hbdd : P.IsBoundedSLR)
    (N : BCSubproblem P) (hne : N.node.carrier.Nonempty) :
    chooseExtremeMin P hbdd N hne ∈ Set.extremePoints ℝ N.node.carrier ∧
      ∀ z ∈ N.node.carrier, P.leaderObj (chooseExtremeMin P hbdd N hne) ≤ P.leaderObj z :=
  Classical.choose_spec (exists_extreme_min_node P hbdd N hne)

private noncomputable def chooseFractCoord {zStar : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)}
    (hfrac : zStar ∉ intProd n₁ n₂) :
    {j : Fin n₁ // (⌊zStar.1 j⌋ : ℝ) ≠ zStar.1 j} ⊕
      {j : Fin n₂ // (⌊zStar.2 j⌋ : ℝ) ≠ zStar.2 j} :=
  @dite _ (∃ j : Fin n₁, (⌊zStar.1 j⌋ : ℝ) ≠ zStar.1 j) (Classical.dec _)
    (fun h₁ ↦ Sum.inl ⟨Classical.choose h₁, Classical.choose_spec h₁⟩)
    (fun h₁ ↦
      let h₂ := (exists_fract_coord_of_notMem_intProd hfrac).resolve_left h₁
      Sum.inr ⟨Classical.choose h₂, Classical.choose_spec h₂⟩)

private lemma isBilevelInfeasible_of_node_int {P : ILPQILP n₁ n₂ m₁ m₂}
    (N : BCSubproblem P) {zStar : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)}
    (hzC : zStar ∈ N.node.carrier) (hzI : zStar ∈ intProd n₁ n₂)
    (hzNotF : zStar ∉ P.feasibleSet) : P.IsBilevelInfeasible zStar :=
  P.isBilevelInfeasible_iff.mpr
    ⟨P.mem_slr_iff.mpr ⟨N.hprob ▸ N.node.carrier_subset_slrRel hzC, hzI⟩, hzNotF⟩

private noncomputable def bcLoop (P : ILPQILP n₁ n₂ m₁ m₂) (hbdd : P.IsBoundedSLR)
    (sepCut : ∀ (N : BCSubproblem P), WithTop ℝ → ∀ (zStar : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)),
      P.IsBilevelInfeasible zStar → zStar ∈ Set.extremePoints ℝ N.node.carrier → CGLPCut n₁ n₂)
    (hsepPos : ∀ N UB zStar hbi hext, 0 < (sepCut N UB zStar hbi hext).eval zStar)
    (N : BCSubproblem P) (inc : Option ((Fin n₁ → ℝ) × (Fin n₂ → ℝ))) :
    Option ((Fin n₁ → ℝ) × (Fin n₂ → ℝ)) × ℕ :=
  @dite _ N.node.carrier.Nonempty (Classical.dec _)
    (fun hne ↦
      let zStar := chooseExtremeMin P hbdd N hne
      let hext := (chooseExtremeMin_spec P hbdd N hne).1
      @dite _ (P.incumbentBound inc ≤ (P.leaderObj zStar : WithTop ℝ)) (Classical.dec _)
        (fun _ ↦ (inc, 1))
        (fun _ ↦
          @dite _ (zStar ∈ intProd n₁ n₂) (Classical.dec _)
            (fun hzI ↦
              @dite _ (zStar ∈ P.feasibleSet) (Classical.dec _)
                (fun _ ↦ (some zStar, 1))
                (fun hzNotF ↦
                  let hbi := isBilevelInfeasible_of_node_int N hext.1 hzI hzNotF
                  let cut := sepCut N (P.incumbentBound inc) zStar hbi hext
                  let res := bcLoop P hbdd sepCut hsepPos (N.addCut cut) inc
                  (res.1, res.2 + 1)))
            (fun hzFrac ↦
              match chooseFractCoord hzFrac with
              | Sum.inl ⟨j, hj⟩ =>
                let r₁ := bcLoop P hbdd sepCut hsepPos (N.branchLeaderLeft j zStar hext.1 hj) inc
                let r₂ := bcLoop P hbdd sepCut hsepPos (N.branchLeaderRight j zStar hext.1 hj) r₁.1
                (r₂.1, r₁.2 + r₂.2 + 1)
              | Sum.inr ⟨j, hj⟩ =>
                let r₁ := bcLoop P hbdd sepCut hsepPos (N.branchFollowerLeft j zStar hext.1 hj) inc
                let r₂ :=
                  bcLoop P hbdd sepCut hsepPos (N.branchFollowerRight j zStar hext.1 hj) r₁.1
                (r₂.1, r₁.2 + r₂.2 + 1))))
    (fun _ ↦ (inc, 1))
termination_by (N.width, (N.node.carrier ∩ intProd n₁ n₂).ncard)
decreasing_by
  · rw [BCSubproblem.addCut_width]
    exact Prod.Lex.right _ (N.addCut_ncard_lt hbdd hext.1 hzI (hsepPos N _ zStar _ hext))
  · exact Prod.Lex.left _ _
      (N.node.branchLeader_excludes_and_reduces_boxWidth N.hbox N.hxLe hext.1 hj).2.1.2.2
  · exact Prod.Lex.left _ _
      (N.node.branchLeader_excludes_and_reduces_boxWidth N.hbox N.hxLe hext.1 hj).2.2.2.2
  · exact Prod.Lex.left _ _
      (N.node.branchFollower_excludes_and_reduces_boxWidth N.hbox N.hyLe hext.1 hj).2.1.2.2
  · exact Prod.Lex.left _ _
      (N.node.branchFollower_excludes_and_reduces_boxWidth N.hbox N.hyLe hext.1 hj).2.2.2.2

private lemma bcLoop_spec (P : ILPQILP n₁ n₂ m₁ m₂) (hbdd : P.IsBoundedSLR)
    (sepCut : ∀ (N : BCSubproblem P), WithTop ℝ → ∀ (zStar : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)),
      P.IsBilevelInfeasible zStar → zStar ∈ Set.extremePoints ℝ N.node.carrier → CGLPCut n₁ n₂)
    (hsepPos : ∀ N UB zStar hbi hext, 0 < (sepCut N UB zStar hbi hext).eval zStar)
    (hsepValid : ∀ N UB zStar hbi hext, ∀ z ∈ P.feasibleSet ∩ N.node.carrier,
      (P.leaderObj z : WithTop ℝ) < UB → (sepCut N UB zStar hbi hext).eval z ≤ 0)
    (N : BCSubproblem P) (inc : Option ((Fin n₁ → ℝ) × (Fin n₂ → ℝ)))
    (hinc : ∀ z, inc = some z → z ∈ P.feasibleSet) :
    let res := bcLoop P hbdd sepCut hsepPos N inc
    1 ≤ res.2 ∧ (∀ z, res.1 = some z → z ∈ P.feasibleSet) ∧
      P.incumbentBound res.1 ≤ P.incumbentBound inc ∧
      ∀ z ∈ P.feasibleSet ∩ N.node.carrier,
        P.incumbentBound res.1 ≤ (P.leaderObj z : WithTop ℝ) := by
  let rel : BCSubproblem P → BCSubproblem P → Prop :=
    InvImage (Prod.Lex (· < ·) (· < ·))
      (fun M : BCSubproblem P ↦ (M.width, (M.node.carrier ∩ intProd n₁ n₂).ncard))
  have hwf : WellFounded rel := InvImage.wf _ (WellFounded.prod_lex wellFounded_lt wellFounded_lt)
  induction N using hwf.induction generalizing inc with
  | h N ih =>
    dsimp only; rw [bcLoop]
    by_cases hne : N.node.carrier.Nonempty
    · simp only [hne, ↓reduceDIte]
      let zStar := chooseExtremeMin P hbdd N hne
      have hextMin := chooseExtremeMin_spec P hbdd N hne
      by_cases hbound :
          P.incumbentBound inc ≤ (P.leaderObj (chooseExtremeMin P hbdd N hne) : WithTop ℝ)
      · simp only [hbound, ↓reduceDIte]
        exact ⟨le_rfl, hinc, le_rfl, fun z ⟨_, hzC⟩ ↦
          hbound.trans (WithTop.coe_le_coe.mpr (hextMin.2 z hzC))⟩
      · simp only [hbound, ↓reduceDIte]
        by_cases hzI : chooseExtremeMin P hbdd N hne ∈ intProd n₁ n₂
        · simp only [hzI, ↓reduceDIte]
          by_cases hzFeas : chooseExtremeMin P hbdd N hne ∈ P.feasibleSet
          · simp only [hzFeas, ↓reduceDIte]
            refine ⟨le_rfl, fun z hz ↦ ?_, le_of_lt (not_le.mp hbound),
              fun z ⟨_, hzC⟩ ↦ WithTop.coe_le_coe.mpr (hextMin.2 z hzC)⟩
            exact Option.some.inj hz ▸ hzFeas
          · simp only [hzFeas, ↓reduceDIte]
            let hbi := isBilevelInfeasible_of_node_int N hextMin.1.1 hzI hzFeas
            let cut := sepCut N (P.incumbentBound inc) zStar hbi hextMin.1
            have hrel : rel (N.addCut cut) N :=
              Prod.Lex.right _ (N.addCut_ncard_lt hbdd hextMin.1.1 hzI
                (hsepPos N _ zStar hbi hextMin.1))
            obtain ⟨_, hfeas', hmono, hcov⟩ := ih (N.addCut cut) hrel inc hinc
            refine ⟨Nat.le_add_left 1 _, hfeas', hmono, fun z ⟨hzF, hzC⟩ ↦ ?_⟩
            rcases lt_or_ge (P.leaderObj z : WithTop ℝ) (P.incumbentBound inc) with hlt | hge
            · exact hcov z ⟨hzF, N.node.mem_addCut_carrier_iff.mpr
                ⟨hzC, hsepValid N _ zStar hbi hextMin.1 z ⟨hzF, hzC⟩ hlt⟩⟩
            · exact hmono.trans hge
        · simp only [hzI, ↓reduceDIte]
          cases hfc : chooseFractCoord hzI with
          | inl jh =>
            rcases jh with ⟨j, hj⟩
            dsimp only
            have hbr := N.node.branchLeader_excludes_and_reduces_boxWidth N.hbox N.hxLe
              hextMin.1.1 hj
            obtain ⟨_, hfeas₁, hmono₁, hcov₁⟩ :=
              ih (N.branchLeaderLeft j zStar hextMin.1.1 hj) (Prod.Lex.left _ _ hbr.2.1.2.2)
                inc hinc
            obtain ⟨_, hfeas₂, hmono₂, hcov₂⟩ :=
              ih (N.branchLeaderRight j zStar hextMin.1.1 hj) (Prod.Lex.left _ _ hbr.2.2.2.2)
                _ hfeas₁
            refine ⟨Nat.le_add_left 1 _, hfeas₂, hmono₂.trans hmono₁, fun z ⟨hzF, hzC⟩ ↦ ?_⟩
            rcases N.node.carrier_inter_intProd_subset_branchLeader j ⌊zStar.1 j⌋
                ⟨hzC, P.feasibleSet_subset_intProd hzF⟩ with hzL | hzR
            · exact hmono₂.trans (hcov₁ z ⟨hzF, hzL⟩)
            · exact hcov₂ z ⟨hzF, hzR⟩
          | inr jh =>
            rcases jh with ⟨j, hj⟩
            dsimp only
            have hbr := N.node.branchFollower_excludes_and_reduces_boxWidth N.hbox N.hyLe
              hextMin.1.1 hj
            obtain ⟨_, hfeas₁, hmono₁, hcov₁⟩ :=
              ih (N.branchFollowerLeft j zStar hextMin.1.1 hj) (Prod.Lex.left _ _ hbr.2.1.2.2)
                inc hinc
            obtain ⟨_, hfeas₂, hmono₂, hcov₂⟩ :=
              ih (N.branchFollowerRight j zStar hextMin.1.1 hj) (Prod.Lex.left _ _ hbr.2.2.2.2)
                _ hfeas₁
            refine ⟨Nat.le_add_left 1 _, hfeas₂, hmono₂.trans hmono₁, fun z ⟨hzF, hzC⟩ ↦ ?_⟩
            rcases N.node.carrier_inter_intProd_subset_branchFollower j ⌊zStar.2 j⌋
                ⟨hzC, P.feasibleSet_subset_intProd hzF⟩ with hzL | hzR
            · exact hmono₂.trans (hcov₁ z ⟨hzF, hzL⟩)
            · exact hcov₂ z ⟨hzF, hzR⟩
    · simp only [hne, ↓reduceDIte]
      exact ⟨le_rfl, hinc, le_rfl, fun z ⟨_, hzC⟩ ↦ False.elim (hne ⟨z, hzC⟩)⟩

private lemma bcLoop_root_convergence (P : ILPQILP n₁ n₂ m₁ m₂) (hbdd : P.IsBoundedSLR)
    (sepCut : ∀ (N : BCSubproblem P), WithTop ℝ → ∀ (zStar : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)),
      P.IsBilevelInfeasible zStar → zStar ∈ Set.extremePoints ℝ N.node.carrier → CGLPCut n₁ n₂)
    (hsepPos : ∀ N UB zStar hbi hext, 0 < (sepCut N UB zStar hbi hext).eval zStar)
    (hsepValid : ∀ N UB zStar hbi hext, ∀ z ∈ P.feasibleSet ∩ N.node.carrier,
      (P.leaderObj z : WithTop ℝ) < UB → (sepCut N UB zStar hbi hext).eval z ≤ 0) :
    let res := bcLoop P hbdd sepCut hsepPos (BCSubproblem.root P hbdd) none
    1 ≤ res.2 ∧ (∀ z, res.1 = some z → ¬ P.IsBilevelInfeasible z) ∧
      (∀ z, res.1 = some z → P.IsBilevelOptimal z) ∧
      (res.1 = none ↔ P.feasibleSet = ∅) ∧
      (P.feasibleSet.Nonempty → ∃ zOpt, res.1 = some zOpt ∧ P.IsBilevelOptimal zOpt) := by
  obtain ⟨hsteps, hfeas, _, hcov⟩ :=
    bcLoop_spec P hbdd sepCut hsepPos hsepValid (BCSubproblem.root P hbdd) none (by simp)
  rw [BCSubproblem.root_carrier] at hcov
  have hsub : ∀ z ∈ P.feasibleSet, z ∈ P.slrRel :=
    fun z hz ↦ (P.mem_slr_iff.mp (P.feasibleSet_subset_slr hz)).1
  have hopt : ∀ z, (bcLoop P hbdd sepCut hsepPos (BCSubproblem.root P hbdd) none).1 = some z →
      P.IsBilevelOptimal z := fun z hz ↦
    P.isBilevelOptimal_iff.mpr ⟨hfeas z hz, fun z' hz' ↦ by
      have hle := hcov z' ⟨hz', hsub z' hz'⟩
      rw [hz, P.incumbentBound_some] at hle
      exact WithTop.coe_le_coe.mp hle⟩
  have hnone : (bcLoop P hbdd sepCut hsepPos (BCSubproblem.root P hbdd) none).1 = none ↔
      P.feasibleSet = ∅ := by
    refine ⟨fun hnone_eq ↦ eq_empty_iff_forall_notMem.mpr fun z hz ↦ ?_, fun hemp ↦ ?_⟩
    · have hle := hcov z ⟨hz, hsub z hz⟩
      rw [hnone_eq, P.incumbentBound_none] at hle
      exact WithTop.coe_ne_top (top_le_iff.mp hle)
    · cases hres : (bcLoop P hbdd sepCut hsepPos (BCSubproblem.root P hbdd) none).1 with
      | none => rfl
      | some z => exact False.elim (notMem_empty z (hemp ▸ hfeas z hres))
  refine ⟨hsteps, fun z hz hbi ↦ (P.isBilevelInfeasible_iff.mp hbi).2 (hfeas z hz), hopt, hnone,
    fun ⟨z, hz⟩ ↦ ?_⟩
  cases hres : (bcLoop P hbdd sepCut hsepPos (BCSubproblem.root P hbdd) none).1 with
  | none => exact False.elim (notMem_empty z (hnone.mp hres ▸ hz))
  | some zOpt => exact ⟨zOpt, rfl, hopt zOpt hres⟩

private noncomputable def fullCGLPSepCut (P : ILPQILP n₁ n₂ m₁ m₂)
    (N : BCSubproblem P) (_UB : WithTop ℝ) (zStar : (Fin n₁ → ℝ) × (Fin n₂ → ℝ))
    (hbi : P.IsBilevelInfeasible zStar) (hext : zStar ∈ Set.extremePoints ℝ N.node.carrier) :
    CGLPCut n₁ n₂ :=
  Classical.choose (Classical.choose_spec
    (N.node.exists_violated_cglp_cut_of_bilevelInfeasible (N.hprob.symm ▸ hbi) hext))

private lemma fullCGLPSepCut_spec (P : ILPQILP n₁ n₂ m₁ m₂)
    (N : BCSubproblem P) (UB : WithTop ℝ) (zStar : (Fin n₁ → ℝ) × (Fin n₂ → ℝ))
    (hbi : P.IsBilevelInfeasible zStar) (hext : zStar ∈ Set.extremePoints ℝ N.node.carrier) :
    0 < (fullCGLPSepCut P N UB zStar hbi hext).eval zStar ∧
      ∀ z ∈ P.feasibleSet ∩ N.node.carrier,
        (fullCGLPSepCut P N UB zStar hbi hext).eval z ≤ 0 := by
  obtain ⟨_, _, _, _, hval, hpos, _⟩ := Classical.choose_spec (Classical.choose_spec
    (N.node.exists_violated_cglp_cut_of_bilevelInfeasible (N.hprob.symm ▸ hbi) hext))
  exact ⟨hpos, fun z hz ↦ hval z (by simpa [N.hprob] using hz)⟩

/-- Improving-direction disjunctive-cut branch-and-cut algorithm solving `P` under `IsBoundedSLR`,
returning the final incumbent `Option ((Fin n₁ → ℝ) × (Fin n₂ → ℝ))` and total node iterations. -/
noncomputable def ILPQILP.bilevelBranchAndCut (P : ILPQILP n₁ n₂ m₁ m₂)
    (hbdd : P.IsBoundedSLR) : Option ((Fin n₁ → ℝ) × (Fin n₂ → ℝ)) × ℕ :=
  bcLoop P hbdd (fullCGLPSepCut P)
    (fun N UB zStar hbi hext ↦ (fullCGLPSepCut_spec P N UB zStar hbi hext).1)
    (BCSubproblem.root P hbdd) none

/-- Under `IsBoundedSLR`, the improving-direction disjunctive-cut branch-and-cut algorithm
terminates in a positive finite number of iterations, never returns a bilevel-infeasible point,
returns a globally optimal bilevel solution whenever `P.feasibleSet` is nonempty, and returns
`none` if and only if `P.feasibleSet = ∅`. -/
theorem ILPQILP.thm_convergence (P : ILPQILP n₁ n₂ m₁ m₂) (hbdd : P.IsBoundedSLR) :
    1 ≤ (P.bilevelBranchAndCut hbdd).2 ∧
      (∀ z, (P.bilevelBranchAndCut hbdd).1 = some z → ¬ P.IsBilevelInfeasible z) ∧
      (∀ z, (P.bilevelBranchAndCut hbdd).1 = some z → P.IsBilevelOptimal z) ∧
      ((P.bilevelBranchAndCut hbdd).1 = none ↔ P.feasibleSet = ∅) ∧
      (P.feasibleSet.Nonempty →
        ∃ zOpt, (P.bilevelBranchAndCut hbdd).1 = some zOpt ∧ P.IsBilevelOptimal zOpt) :=
  bcLoop_root_convergence P hbdd (fullCGLPSepCut P)
    (fun N UB zStar hbi hext ↦ (fullCGLPSepCut_spec P N UB zStar hbi hext).1)
    (fun N UB zStar hbi hext z hz _ ↦ (fullCGLPSepCut_spec P N UB zStar hbi hext).2 z hz)

/-! ### Redundancy-aware branch-and-cut and CGLP-free special cases -/

private noncomputable def redundantSepCut (P : ILPQILP n₁ n₂ m₁ m₂)
    (activeSel : ∀ {mCut : ℕ}, NodeRelaxation n₁ n₂ m₁ m₂ mCut → WithTop ℝ → (Fin n₂ → ℤ) →
      Finset (DisjunctIdx m₂ n₂))
    (N : BCSubproblem P) (UB : WithTop ℝ) (zStar : (Fin n₁ → ℝ) × (Fin n₂ → ℝ))
    (hbi : P.IsBilevelInfeasible zStar) (hext : zStar ∈ Set.extremePoints ℝ N.node.carrier) :
    CGLPCut n₁ n₂ :=
  let hExDir := P.thm_existence hbi
  let Δŷ := Classical.choose hExDir
  let hDirSpec := Classical.choose_spec hExDir
  let active := activeSel N.node UB Δŷ
  @dite _ (active = ∅) (Classical.dec _)
    (fun _ ↦ dummyPruneCut)
    (fun hneEmpty ↦
      @dite _ (active = {.obj}) (Classical.dec _)
        (fun _ ↦ P.objDisjunctCut Δŷ)
        (fun _ ↦
          have hact : active.Nonempty := Finset.nonempty_iff_ne_empty.mpr hneEmpty
          have hzSLR : zStar ∈ N.node.prob.slrRel := N.node.carrier_subset_slrRel hext.1
          have hnotD : ∀ k ∈ active, zStar ∉ N.node.prob.disjunct Δŷ k := fun k _ ↦
            N.node.prob.not_mem_disjunct_of_mem_interior_tPlus_of_mem_slrRel
              (N.hprob.symm ▸ hDirSpec.1) (N.hprob.symm ▸ hDirSpec.2) hzSLR k
          Classical.choose (N.node.thm_separation_on hact hext hnotD).2.2))

private lemma redundantSepCut_spec (P : ILPQILP n₁ n₂ m₁ m₂)
    (activeSel : ∀ {mCut : ℕ}, NodeRelaxation n₁ n₂ m₁ m₂ mCut → WithTop ℝ → (Fin n₂ → ℤ) →
      Finset (DisjunctIdx m₂ n₂))
    (hSel : ∀ {mCut : ℕ} (Rnode : NodeRelaxation n₁ n₂ m₁ m₂ mCut) (UB : WithTop ℝ)
      (Δŷ : Fin n₂ → ℤ), Rnode.prob = P →
        ∀ k, k ∉ activeSel Rnode UB Δŷ → Rnode.IsRedundantDisjunct UB Δŷ k)
    (N : BCSubproblem P) (UB : WithTop ℝ) (zStar : (Fin n₁ → ℝ) × (Fin n₂ → ℝ))
    (hbi : P.IsBilevelInfeasible zStar) (hext : zStar ∈ Set.extremePoints ℝ N.node.carrier) :
    0 < (redundantSepCut P activeSel N UB zStar hbi hext).eval zStar ∧
      ∀ z ∈ P.feasibleSet ∩ N.node.carrier,
        (P.leaderObj z : WithTop ℝ) < UB →
          (redundantSepCut P activeSel N UB zStar hbi hext).eval z ≤ 0 := by
  dsimp only [redundantSepCut]
  let hExDir := P.thm_existence hbi
  let Δŷ := Classical.choose hExDir
  have hDirSpec := Classical.choose_spec hExDir
  let active := activeSel N.node UB Δŷ
  have hred : ∀ k, k ∉ active → N.node.IsRedundantDisjunct UB Δŷ k := hSel N.node UB Δŷ N.hprob
  have hdirN : N.node.prob.R *ᵥ Δŷ ≠ 0 ∨ N.node.prob.g ⬝ᵥ Δŷ < 0 := N.hprob.symm ▸ hDirSpec.1
  by_cases hemp : activeSel N.node UB (Classical.choose (P.thm_existence hbi)) = ∅
  · simp only [hemp, ↓reduceDIte]
    refine ⟨by rw [dummyPruneCut_eval]; norm_num, fun z hz hlt ↦ ?_⟩
    have hall : ∀ k, N.node.IsRedundantDisjunct UB Δŷ k := fun k ↦
      hred k (by change k ∉ activeSel N.node UB _; rw [hemp]; exact Finset.notMem_empty k)
    have hge := (N.node.prune_of_all_redundant hdirN hall).2 z (by simpa [N.hprob] using hz)
    exact False.elim (not_le_of_gt hlt (by simpa [N.hprob] using hge))
  · simp only [hemp, ↓reduceDIte]
    by_cases hobj : activeSel N.node UB (Classical.choose (P.thm_existence hbi)) = {.obj}
    · simp only [hobj, ↓reduceDIte]
      have hzSLR : zStar ∈ P.slrRel := N.hprob ▸ N.node.carrier_subset_slrRel hext.1
      refine ⟨P.objDisjunctCut_eval_pos_of_mem_interior_tPlus hDirSpec.1 ⟨hDirSpec.2, hzSLR⟩,
        fun z hz hlt ↦ ?_⟩
      have hredObj : ∀ k, k ≠ .obj → N.node.IsRedundantDisjunct UB Δŷ k := fun k hk ↦
        hred k (by change k ∉ activeSel N.node UB _; rw [hobj, Finset.mem_singleton]; exact hk)
      have hval := N.node.objDisjunctCut_valid_on_improving_feasible hdirN hredObj z
        (by simpa [N.hprob] using hz) (by simpa [N.hprob] using hlt)
      simpa [N.hprob] using hval
    · simp only [hobj, ↓reduceDIte]
      have hact : active.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
      have hzSLR : zStar ∈ N.node.prob.slrRel := N.node.carrier_subset_slrRel hext.1
      have hnotD : ∀ k ∈ active, zStar ∉ N.node.prob.disjunct Δŷ k := fun k _ ↦
        N.node.prob.not_mem_disjunct_of_mem_interior_tPlus_of_mem_slrRel
          hdirN (N.hprob.symm ▸ hDirSpec.2) hzSLR k
      obtain ⟨mult, hnorm, _, hpos, _⟩ :=
        Classical.choose_spec (N.node.thm_separation_on hact hext hnotD).2.2
      have hdual := ((N.node.isCGLPNormFeasibleOn_iff active Δŷ _ mult).mp hnorm).1
      exact ⟨hpos, fun z hz hlt ↦ hdual.valid_on_improving_feasible hdirN hred z
        (by simpa [N.hprob] using hz) (by simpa [N.hprob] using hlt)⟩

/-- Redundancy-aware branch-and-cut algorithm parameterized by an active-disjunct selector
`activeSel`, inserting `dummyPruneCut` when `active = ∅`, inserting `objDisjunctCut` directly when
`active = {.obj}`, and solving the reduced `L₁`-normalized CGLP on `active` otherwise. -/
noncomputable def ILPQILP.bilevelBranchAndCutRedundant (P : ILPQILP n₁ n₂ m₁ m₂)
    (hbdd : P.IsBoundedSLR)
    (activeSel : ∀ {mCut : ℕ}, NodeRelaxation n₁ n₂ m₁ m₂ mCut → WithTop ℝ → (Fin n₂ → ℤ) →
      Finset (DisjunctIdx m₂ n₂))
    (hSel : ∀ {mCut : ℕ} (Rnode : NodeRelaxation n₁ n₂ m₁ m₂ mCut) (UB : WithTop ℝ)
      (Δŷ : Fin n₂ → ℤ), Rnode.prob = P →
        ∀ k, k ∉ activeSel Rnode UB Δŷ → Rnode.IsRedundantDisjunct UB Δŷ k) :
    Option ((Fin n₁ → ℝ) × (Fin n₂ → ℝ)) × ℕ :=
  bcLoop P hbdd (redundantSepCut P activeSel)
    (fun N UB zStar hbi hext ↦ (redundantSepCut_spec P activeSel hSel N UB zStar hbi hext).1)
    (BCSubproblem.root P hbdd) none

/-- Under `IsBoundedSLR`, for every sound disjunct-redundancy selector `activeSel` whose omitted
disjuncts satisfy `IsRedundantDisjunct`, the redundancy-aware branch-and-cut algorithm terminates
in finitely many steps and solves `P` to global optimality. -/
theorem ILPQILP.thm_convergence_with_redundancy (P : ILPQILP n₁ n₂ m₁ m₂) (hbdd : P.IsBoundedSLR)
    (activeSel : ∀ {mCut : ℕ}, NodeRelaxation n₁ n₂ m₁ m₂ mCut → WithTop ℝ → (Fin n₂ → ℤ) →
      Finset (DisjunctIdx m₂ n₂))
    (hSel : ∀ {mCut : ℕ} (Rnode : NodeRelaxation n₁ n₂ m₁ m₂ mCut) (UB : WithTop ℝ)
      (Δŷ : Fin n₂ → ℤ), Rnode.prob = P →
        ∀ k, k ∉ activeSel Rnode UB Δŷ → Rnode.IsRedundantDisjunct UB Δŷ k) :
    1 ≤ (P.bilevelBranchAndCutRedundant hbdd activeSel hSel).2 ∧
      (∀ z, (P.bilevelBranchAndCutRedundant hbdd activeSel hSel).1 = some z →
        ¬ P.IsBilevelInfeasible z) ∧
      (∀ z, (P.bilevelBranchAndCutRedundant hbdd activeSel hSel).1 = some z →
        P.IsBilevelOptimal z) ∧
      ((P.bilevelBranchAndCutRedundant hbdd activeSel hSel).1 = none ↔ P.feasibleSet = ∅) ∧
      (P.feasibleSet.Nonempty →
        ∃ zOpt, (P.bilevelBranchAndCutRedundant hbdd activeSel hSel).1 = some zOpt ∧
          P.IsBilevelOptimal zOpt) :=
  bcLoop_root_convergence P hbdd (redundantSepCut P activeSel)
    (fun N UB zStar hbi hext ↦ (redundantSepCut_spec P activeSel hSel N UB zStar hbi hext).1)
    (fun N UB zStar hbi hext ↦ (redundantSepCut_spec P activeSel hSel N UB zStar hbi hext).2)

/-- Closed-form active disjunct filter dropping lower-level disjuncts with `0 ≤ (B *ᵥ Δŷ) i`,
lower-bound disjuncts with `0 ≤ Δŷ_j`, and upper-bound disjuncts with `Δŷ_j ≤ 0`. -/
def closedFormActiveDisjuncts {mCut : ℕ} (Rnode : NodeRelaxation n₁ n₂ m₁ m₂ mCut)
    (_UB : WithTop ℝ) (Δŷ : Fin n₂ → ℤ) : Finset (DisjunctIdx m₂ n₂) :=
  Finset.univ.filter fun k ↦
    (match k with
    | .obj => true
    | .follower i => decide ((Rnode.prob.B *ᵥ Δŷ) i < 0)
    | .lo j => decide (Δŷ j < 0)
    | .hi j => decide (0 < Δŷ j)) = true

/-- Every disjunct excluded by `closedFormActiveDisjuncts` is redundant at `Rnode` for every
incumbent bound `UB`. -/
theorem NodeRelaxation.isRedundantDisjunct_of_notMem_closedForm {mCut : ℕ}
    (Rnode : NodeRelaxation n₁ n₂ m₁ m₂ mCut) (UB : WithTop ℝ) (Δŷ : Fin n₂ → ℤ)
    {k : DisjunctIdx m₂ n₂} (hk : k ∉ closedFormActiveDisjuncts Rnode UB Δŷ) :
    Rnode.IsRedundantDisjunct UB Δŷ k := by
  rw [closedFormActiveDisjuncts, Finset.mem_filter] at hk
  cases k with
  | obj => exact False.elim (hk ⟨Finset.mem_univ _, rfl⟩)
  | follower i =>
    have hge : 0 ≤ (Rnode.prob.B *ᵥ Δŷ) i :=
      not_lt.mp fun hlt ↦ hk ⟨Finset.mem_univ _, decide_eq_true hlt⟩
    exact (Rnode.lemma_Fischetti17redundant UB hge).2
  | lo j =>
    have hge : 0 ≤ Δŷ j := not_lt.mp fun hlt ↦ hk ⟨Finset.mem_univ _, decide_eq_true hlt⟩
    refine Rnode.lemma_generalRedundancy
      (Or.inl (eq_empty_iff_forall_notMem.mpr fun z ⟨hD, hzC⟩ ↦ ?_))
    have hlo := Rnode.prob.disjunct_lo_iff.mp hD
    have hy := (Rnode.prob.followerConstrReal_iff.mp
      (Rnode.prob.mem_slrRel_iff.mp (Rnode.carrier_subset_slrRel hzC)).2).2 j
    have hnn : (0 : ℝ) ≤ (Δŷ j : ℝ) := by exact_mod_cast hge
    linarith [hy.1]
  | hi j =>
    have hle : Δŷ j ≤ 0 := not_lt.mp fun hlt ↦ hk ⟨Finset.mem_univ _, decide_eq_true hlt⟩
    refine Rnode.lemma_generalRedundancy
      (Or.inl (eq_empty_iff_forall_notMem.mpr fun z ⟨hD, hzC⟩ ↦ ?_))
    have hhi := Rnode.prob.disjunct_hi_iff.mp hD
    have hy := (Rnode.prob.followerConstrReal_iff.mp
      (Rnode.prob.mem_slrRel_iff.mp (Rnode.carrier_subset_slrRel hzC)).2).2 j
    have hnp : (Δŷ j : ℝ) ≤ 0 := by exact_mod_cast hle
    linarith [hy.2]

/-- Global convergence of the redundancy-aware branch-and-cut algorithm instantiated with the
closed-form selector `closedFormActiveDisjuncts`. -/
theorem ILPQILP.thm_convergence_closedForm_redundancy (P : ILPQILP n₁ n₂ m₁ m₂)
    (hbdd : P.IsBoundedSLR) :
    let res := P.bilevelBranchAndCutRedundant hbdd closedFormActiveDisjuncts
      (fun Rnode UB Δŷ _ _ hk ↦ Rnode.isRedundantDisjunct_of_notMem_closedForm UB Δŷ hk)
    1 ≤ res.2 ∧
      (∀ z, res.1 = some z → ¬ P.IsBilevelInfeasible z) ∧
      (∀ z, res.1 = some z → P.IsBilevelOptimal z) ∧
      (res.1 = none ↔ P.feasibleSet = ∅) ∧
      (P.feasibleSet.Nonempty → ∃ zOpt, res.1 = some zOpt ∧ P.IsBilevelOptimal zOpt) :=
  P.thm_convergence_with_redundancy hbdd closedFormActiveDisjuncts
    (fun Rnode UB Δŷ _ _ hk ↦ Rnode.isRedundantDisjunct_of_notMem_closedForm UB Δŷ hk)

end BranchAndCutAlgorithm

/-! ### Non-convex quadratic knapsack intended-domain benchmark (`BNQKP`) -/

/-- Concrete bilevel non-convex quadratic 0--1 knapsack instance (`n₁ = 1`, `n₂ = 2`, `m₁ = 2`,
`m₂ = 1`) with integer knapsack capacity `1 ≤ x₀ ≤ 2`, binary follower items `0 ≤ y₀, y₁ ≤ 1`,
linking knapsack constraint `x₀ - y₀ - y₁ ≥ 0`, symmetric indefinite follower matrix
`R = [[-2, -1], [-1, 2]]` with `g = [1, -3]`, and leader objective `-x₀ - 2 y₀ + 2 y₁`. -/
def bnqkpBenchmark : ILPQILP 1 2 2 1 where
  c := fun _ ↦ -1
  d := ![(-2 : ℝ), 2]
  M := Matrix.of fun i _ ↦ if i = 0 then (1 : ℝ) else -1
  N := 0
  h := ![1, -2]
  A := Matrix.of fun _ _ ↦ (1 : ℤ)
  B := Matrix.of fun _ _ ↦ (-1 : ℤ)
  f := fun _ ↦ 0
  ℓ := fun _ ↦ 0
  u := fun _ ↦ 1
  R := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then -2 else -1) else (if j = 0 then -1 else 2)
  g := ![1, -3]
  R_symm := by ext i j; fin_cases i <;> fin_cases j <;> rfl

section BNQKPBenchmark

private lemma bnqkp_mem_slrRel_iff {z : (Fin 1 → ℝ) × (Fin 2 → ℝ)} :
    z ∈ bnqkpBenchmark.slrRel ↔
      1 ≤ z.1 0 ∧ z.1 0 ≤ 2 ∧ 0 ≤ z.2 0 ∧ z.2 0 ≤ 1 ∧
        0 ≤ z.2 1 ∧ z.2 1 ≤ 1 ∧ z.2 0 + z.2 1 ≤ z.1 0 := by
  rw [bnqkpBenchmark.mem_slrRel_iff, bnqkpBenchmark.leaderConstr_iff,
    bnqkpBenchmark.followerConstrReal_iff]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  constructor
  · rintro ⟨hL, hF, hB⟩
    have hL0 := hL 0; have hL1 := hL 1; have hF0 := hF 0; have hB0 := hB 0; have hB1 := hB 1
    simp only [bnqkpBenchmark, Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.map_apply,
      Matrix.zero_apply, Fin.sum_univ_one, Fin.sum_univ_two, Fin.isValue, ↓reduceIte, h10,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, add_zero,
      one_mul, neg_one_mul, Int.cast_zero, Int.cast_one, Int.cast_neg] at hL0 hL1 hF0 hB0 hB1
    exact ⟨hL0, by linarith, hB0.1, hB0.2, hB1.1, hB1.2, by linarith⟩
  · rintro ⟨hx1, hx2, hy00, hy01, hy10, hy11, hcap⟩
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i <;> simp [bnqkpBenchmark, Matrix.mulVec, dotProduct] <;> linarith
    · fin_cases i
      simp [bnqkpBenchmark, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      linarith
    · fin_cases j <;> simp [bnqkpBenchmark, hy00, hy01, hy10, hy11]

private lemma bnqkp_leaderObj_eq (z : (Fin 1 → ℝ) × (Fin 2 → ℝ)) :
    bnqkpBenchmark.leaderObj z = -z.1 0 - 2 * z.2 0 + 2 * z.2 1 := by
  rw [bnqkpBenchmark.leaderObj_apply]
  simp only [bnqkpBenchmark, dotProduct, Fin.sum_univ_one, Fin.sum_univ_two, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

private lemma bnqkp_qInt_eq (y : Fin 2 → ℤ) :
    bnqkpBenchmark.qInt y =
      -2 * y 0 * y 0 - 2 * y 0 * y 1 + 2 * y 1 * y 1 + y 0 - 3 * y 1 := by
  rw [bnqkpBenchmark.qInt_def]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [bnqkpBenchmark, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_two,
    Fin.isValue, ↓reduceIte, h10, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  ring

private lemma bnqkp_mem_followerFeasible_iff {x : Fin 1 → ℤ} {y : Fin 2 → ℤ} :
    y ∈ bnqkpBenchmark.followerFeasible x ↔
      y 0 + y 1 ≤ x 0 ∧ (y 0 = 0 ∨ y 0 = 1) ∧ (y 1 = 0 ∨ y 1 = 1) := by
  rw [bnqkpBenchmark.mem_followerFeasible_iff]
  constructor
  · rintro ⟨hA, hB⟩
    have hA0 := hA 0; have hB0 := hB 0; have hB1 := hB 1
    simp only [bnqkpBenchmark, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_one,
      Fin.sum_univ_two, Fin.isValue, one_mul, neg_one_mul] at hA0 hB0 hB1
    exact ⟨by omega, by omega, by omega⟩
  · rintro ⟨hcap, hy0, hy1⟩
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i
      simp only [bnqkpBenchmark, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_one,
        Fin.sum_univ_two, Fin.isValue, one_mul, neg_one_mul]
      omega
    · fin_cases j <;> simp only [bnqkpBenchmark, Fin.zero_eta, Fin.mk_one, Fin.isValue] <;> omega

/-- The LP relaxation `ccrSLR` of `bnqkpBenchmark` is bounded. -/
theorem bnqkpBenchmark_isBoundedSLR : bnqkpBenchmark.IsBoundedSLR := by
  rw [bnqkpBenchmark.isBoundedSLR_iff, Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨2, fun z hz ↦ ?_⟩
  obtain ⟨hx1, hx2, hy00, hy01, hy10, hy11, _⟩ := bnqkp_mem_slrRel_iff.mp hz
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
  refine ⟨(pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_,
    (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun j ↦ ?_⟩
  · rw [Subsingleton.elim i 0, Real.norm_eq_abs, abs_le]; exact ⟨by linarith, hx2⟩
  · fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Real.norm_eq_abs, abs_le]
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith⟩

private lemma bnqkp_feasibleSet_opt :
    let zOpt : (Fin 1 → ℝ) × (Fin 2 → ℝ) := (fun _ ↦ 1, ![1, 0])
    zOpt ∈ bnqkpBenchmark.feasibleSet ∧
      bnqkpBenchmark.leaderObj zOpt = -3 ∧
      ∀ z ∈ bnqkpBenchmark.feasibleSet,
        bnqkpBenchmark.leaderObj zOpt ≤ bnqkpBenchmark.leaderObj z ∧
          (bnqkpBenchmark.leaderObj z ≤ bnqkpBenchmark.leaderObj zOpt → z = zOpt) := by
  dsimp only
  set zOpt : (Fin 1 → ℝ) × (Fin 2 → ℝ) := (fun _ ↦ 1, ![1, 0])
  have hzOptVal : bnqkpBenchmark.leaderObj zOpt = -3 := by
    rw [bnqkp_leaderObj_eq]; norm_num [zOpt]
  have hzOptEq : zOpt = (Pi.intCastAddMonoidHom (Fin 1) (fun _ ↦ 1),
      Pi.intCastAddMonoidHom (Fin 2) ![1, 0]) := by
    refine Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)
    · rw [Subsingleton.elim i 0]; simp [zOpt]
    · fin_cases j <;> simp [zOpt]
  have hzOptFeas : zOpt ∈ bnqkpBenchmark.feasibleSet := by
    rw [bnqkpBenchmark.mem_feasibleSet_iff]
    refine ⟨fun _ ↦ 1, ![1, 0], hzOptEq, ?_, ?_⟩
    · have hzSLR : zOpt ∈ bnqkpBenchmark.slrRel := by
        rw [bnqkp_mem_slrRel_iff]; norm_num [zOpt]
      exact hzOptEq ▸ (bnqkpBenchmark.mem_slrRel_iff.mp hzSLR).1
    · rw [bnqkpBenchmark.mem_followerOpt_iff]
      refine ⟨bnqkp_mem_followerFeasible_iff.mpr ⟨by norm_num, Or.inr rfl, Or.inl rfl⟩,
        fun y' hy' ↦ ?_⟩
      obtain ⟨hcap, hy0, hy1⟩ := bnqkp_mem_followerFeasible_iff.mp hy'
      rw [bnqkp_qInt_eq, bnqkp_qInt_eq]
      rcases hy0 with h0 | h0 <;> rcases hy1 with h1 | h1 <;>
        simp only [h0, h1, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] at hcap ⊢ <;>
        omega
  refine ⟨hzOptFeas, hzOptVal, fun z hz ↦ ?_⟩
  rw [hzOptVal]
  obtain ⟨x, y, rfl, hL, hyOpt⟩ := bnqkpBenchmark.mem_feasibleSet_iff.mp hz
  obtain ⟨hyFeas, hyMin⟩ := bnqkpBenchmark.mem_followerOpt_iff.mp hyOpt
  obtain ⟨hcap, hy0, hy1⟩ := bnqkp_mem_followerFeasible_iff.mp hyFeas
  have hslr : (Pi.intCastAddMonoidHom (Fin 1) x, Pi.intCastAddMonoidHom (Fin 2) y) ∈
      bnqkpBenchmark.slrRel :=
    bnqkpBenchmark.mem_slrRel_iff.mpr
      ⟨hL, (bnqkpBenchmark.followerConstrReal_intCast_iff x y).mpr hyFeas⟩
  obtain ⟨hx1, hx2, _, _, _, _, _⟩ := bnqkp_mem_slrRel_iff.mp hslr
  simp only [Pi.intCastAddMonoidHom_apply] at hx1 hx2
  have hx_int : x 0 = 1 ∨ x 0 = 2 := by
    have h1 : 1 ≤ x 0 := by exact_mod_cast hx1
    have h2 : x 0 ≤ 2 := by exact_mod_cast hx2
    omega
  rw [bnqkp_leaderObj_eq]
  simp only [Pi.intCastAddMonoidHom_apply]
  rcases hx_int with hx | hx
  · rcases hy0 with h0 | h0 <;> rcases hy1 with h1 | h1
    · exact ⟨by norm_num [hx, h0, h1], fun hle ↦ by norm_num [hx, h0, h1] at hle⟩
    · exact ⟨by norm_num [hx, h0, h1], fun hle ↦ by norm_num [hx, h0, h1] at hle⟩
    · refine ⟨by norm_num [hx, h0, h1], fun _ ↦ Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)⟩
      · rw [Subsingleton.elim i 0]; simp [zOpt, hx]
      · fin_cases j <;> simp [zOpt, h0, h1]
    · omega
  · have h11_feas : (![1, 1] : Fin 2 → ℤ) ∈ bnqkpBenchmark.followerFeasible x :=
      bnqkp_mem_followerFeasible_iff.mpr ⟨by simp [hx], Or.inr rfl, Or.inr rfl⟩
    have hq_le := hyMin ![1, 1] h11_feas
    rw [bnqkp_qInt_eq, bnqkp_qInt_eq] at hq_le
    rcases hy0 with h0 | h0 <;> rcases hy1 with h1 | h1 <;>
      simp only [h0, h1, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] at hq_le
    · omega
    · omega
    · omega
    · exact ⟨by norm_num [hx, h0, h1], fun hle ↦ by norm_num [hx, h0, h1] at hle⟩

/-- Joint intended-domain non-vacuity theorem on `bnqkpBenchmark` establishing simultaneously:
1. Indefinite (neither convex nor concave) follower quadratic form `vᵀ R v`;
2. Bounded single-level relaxation `IsBoundedSLR` and linking capacity row `IsLinkingConstraint 0`;
3. `zStar = (2, (1, 0))` is both bilevel-infeasible and an extreme point of the root LP relaxation
   minimizing `leaderObj` over `ccrSLR` with value `-4`;
4. `Δŷ = (0, 1)` satisfies `R Δŷ ≠ 0`, `zStar ∈ int(T⁺(Δŷ))`, and yields a violated `L₁`-normalized
   CGLP cut cutting off `zStar` while preserving all bilevel-feasible points;
5. `zOpt = (1, (1, 0))` is globally bilevel-optimal with value `-3`, and `bilevelBranchAndCut`
   returns `some zOpt`. -/
theorem bnqkpBenchmark_joint_nonvacuity :
    let zStar : (Fin 1 → ℝ) × (Fin 2 → ℝ) := (fun _ ↦ 2, ![1, 0])
    let Δŷ : Fin 2 → ℤ := ![0, 1]
    let zOpt : (Fin 1 → ℝ) × (Fin 2 → ℝ) := (fun _ ↦ 1, ![1, 0])
    ((∃ v : Fin 2 → ℝ, v ⬝ᵥ (bnqkpBenchmark.R.map Int.cast *ᵥ v) < 0) ∧
      (∃ v : Fin 2 → ℝ, 0 < v ⬝ᵥ (bnqkpBenchmark.R.map Int.cast *ᵥ v))) ∧
    (bnqkpBenchmark.IsBoundedSLR ∧ bnqkpBenchmark.IsLinkingConstraint 0) ∧
    (bnqkpBenchmark.IsBilevelInfeasible zStar ∧
      zStar ∈ Set.extremePoints ℝ bnqkpBenchmark.rootNodeRelaxation.carrier ∧
      bnqkpBenchmark.leaderObj zStar = -4 ∧
      ∀ z ∈ bnqkpBenchmark.slrRel,
        bnqkpBenchmark.leaderObj zStar ≤ bnqkpBenchmark.leaderObj z) ∧
    (bnqkpBenchmark.R *ᵥ Δŷ ≠ 0 ∧
      zStar ∈ interior (bnqkpBenchmark.tPlus Δŷ) ∧
      ∃ (cut : CGLPCut 1 2) (mult : CGLPDualMult 2 1 2 0),
        bnqkpBenchmark.rootNodeRelaxation.IsCGLPNormFeasible Δŷ cut mult ∧
        (∀ z ∈ bnqkpBenchmark.feasibleSet ∩ bnqkpBenchmark.rootNodeRelaxation.carrier,
          cut.eval z ≤ 0) ∧
        0 < cut.eval zStar) ∧
    (bnqkpBenchmark.IsBilevelOptimal zOpt ∧
      bnqkpBenchmark.leaderObj zOpt = -3 ∧
      ∀ hbdd : bnqkpBenchmark.IsBoundedSLR,
        (bnqkpBenchmark.bilevelBranchAndCut hbdd).1 = some zOpt) := by
  dsimp only
  set zStar : (Fin 1 → ℝ) × (Fin 2 → ℝ) := (fun _ ↦ 2, ![1, 0])
  set Δŷ : Fin 2 → ℤ := ![0, 1]
  set zOpt : (Fin 1 → ℝ) × (Fin 2 → ℝ) := (fun _ ↦ 1, ![1, 0])
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hzStarEq : zStar = (Pi.intCastAddMonoidHom (Fin 1) (fun _ ↦ 2),
      Pi.intCastAddMonoidHom (Fin 2) ![1, 0]) := by
    refine Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)
    · rw [Subsingleton.elim i 0]; simp [zStar]
    · fin_cases j <;> simp [zStar]
  have hzStarSLR : zStar ∈ bnqkpBenchmark.slrRel := by
    rw [bnqkp_mem_slrRel_iff]; norm_num [zStar]
  have hzStarVal : bnqkpBenchmark.leaderObj zStar = -4 := by
    rw [bnqkp_leaderObj_eq]; norm_num [zStar]
  have hzStarMin : ∀ z ∈ bnqkpBenchmark.slrRel,
      bnqkpBenchmark.leaderObj zStar ≤ bnqkpBenchmark.leaderObj z := by
    intro z hz
    obtain ⟨_, hx2, _, hy01, hy10, _, _⟩ := bnqkp_mem_slrRel_iff.mp hz
    rw [hzStarVal, bnqkp_leaderObj_eq]; linarith
  have hzStarExt : zStar ∈ Set.extremePoints ℝ bnqkpBenchmark.rootNodeRelaxation.carrier := by
    rw [bnqkpBenchmark.rootNodeRelaxation_carrier, mem_extremePoints_iff_left]
    refine ⟨hzStarSLR, fun z₁ hz₁ z₂ hz₂ ⟨a, b, ha, hb, hab, hcomb⟩ ↦ ?_⟩
    obtain ⟨_, hx2₁, _, hy01₁, hy10₁, _, _⟩ := bnqkp_mem_slrRel_iff.mp hz₁
    obtain ⟨_, hx2₂, _, hy01₂, hy10₂, _, _⟩ := bnqkp_mem_slrRel_iff.mp hz₂
    have hcx := congr_fun (congrArg Prod.fst hcomb) 0
    have hcy0 := congr_fun (congrArg Prod.snd hcomb) 0
    have hcy1 := congr_fun (congrArg Prod.snd hcomb) 1
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, zStar, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.isValue] at hcx hcy0 hcy1
    have hx_eq : z₁.1 0 = 2 := by
      by_contra hne
      linarith [mul_lt_mul_of_pos_left (lt_of_le_of_ne hx2₁ hne) ha,
        mul_le_mul_of_nonneg_left hx2₂ hb.le, show a * 2 + b * 2 = 2 by linarith]
    have hy0_eq : z₁.2 0 = 1 := by
      by_contra hne
      linarith [mul_lt_mul_of_pos_left (lt_of_le_of_ne hy01₁ hne) ha,
        mul_le_mul_of_nonneg_left hy01₂ hb.le, show a * 1 + b * 1 = 1 by linarith]
    have hy1_eq : z₁.2 1 = 0 := by
      by_contra hne
      linarith [mul_pos ha (lt_of_le_of_ne hy10₁ (Ne.symm hne)), mul_nonneg hb.le hy10₂]
    refine Prod.ext (funext fun i ↦ by rw [Subsingleton.elim i 0]; exact hx_eq) (funext fun j ↦ ?_)
    fin_cases j
    · exact hy0_eq
    · exact hy1_eq
  have hRdir : bnqkpBenchmark.R *ᵥ Δŷ ≠ 0 := fun h0 ↦ by
    have h00 := congr_fun h0 0
    simp [bnqkpBenchmark, Δŷ, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h10] at h00
  have hzStarInt : zStar ∈ interior (bnqkpBenchmark.tPlus Δŷ) := by
    have hzInt : zStar ∈ intProd 1 2 := by
      refine mem_intProd_iff.mpr ⟨⟨fun _ ↦ 2, funext fun i ↦ ?_⟩, ⟨![1, 0], funext fun j ↦ ?_⟩⟩
      · rw [Subsingleton.elim i 0]; simp [zStar]
      · fin_cases j <;> simp [zStar]
    have hzT : zStar ∈ bnqkpBenchmark.tSet Δŷ := by
      rw [bnqkpBenchmark.mem_tSet_iff]
      refine ⟨fun i ↦ ?_, fun j ↦ ?_, ?_⟩
      · fin_cases i
        simp [bnqkpBenchmark, zStar, Δŷ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        norm_num
      · fin_cases j <;> simp [bnqkpBenchmark, zStar, Δŷ]
      · have hcast1 : zStar.2 = Pi.intCastAddMonoidHom (Fin 2) ![1, 0] := by
          ext j; fin_cases j <;> simp [zStar]
        have hcast2 : zStar.2 + Pi.intCastAddMonoidHom (Fin 2) Δŷ =
            Pi.intCastAddMonoidHom (Fin 2) ![1, 1] := by
          ext j; fin_cases j <;> simp [zStar, Δŷ]
        rw [hcast2, hcast1, bnqkpBenchmark.q_intCast, bnqkpBenchmark.q_intCast, bnqkp_qInt_eq,
          bnqkp_qInt_eq]
        norm_num
    exact (bnqkpBenchmark.tSet_inter_int_subset_interior_tPlus (Or.inl hRdir) ⟨hzT, hzInt⟩).1
  refine ⟨⟨⟨![1, 0], by simp [bnqkpBenchmark, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h10]⟩,
      ⟨![0, 1], by simp [bnqkpBenchmark, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h10]⟩⟩,
    ⟨bnqkpBenchmark_isBoundedSLR, bnqkpBenchmark.isLinkingConstraint_iff.mpr fun hA0 ↦ by
      have h00 := congr_fun hA0 0; simp [bnqkpBenchmark] at h00⟩,
    ⟨?_, hzStarExt, hzStarVal, hzStarMin⟩, ⟨hRdir, hzStarInt, ?_⟩, ?_⟩
  · rw [bnqkpBenchmark.isBilevelInfeasible_iff_exists]
    refine ⟨fun _ ↦ 2, ![1, 0], hzStarEq,
      hzStarEq ▸ (bnqkpBenchmark.mem_slrRel_iff.mp hzStarSLR).1,
      bnqkp_mem_followerFeasible_iff.mpr ⟨by norm_num, Or.inr rfl, Or.inl rfl⟩,
      ![1, 1], bnqkp_mem_followerFeasible_iff.mpr ⟨by norm_num, Or.inr rfl, Or.inr rfl⟩, ?_⟩
    rw [bnqkp_qInt_eq, bnqkp_qInt_eq]; norm_num
  · have hdirRoot : bnqkpBenchmark.rootNodeRelaxation.prob.R *ᵥ Δŷ ≠ 0 ∨
        bnqkpBenchmark.rootNodeRelaxation.prob.g ⬝ᵥ Δŷ < 0 := by
      rw [bnqkpBenchmark.rootNodeRelaxation_prob]; exact Or.inl hRdir
    have hintRoot : zStar ∈ interior (bnqkpBenchmark.rootNodeRelaxation.prob.tPlus Δŷ) := by
      rw [bnqkpBenchmark.rootNodeRelaxation_prob]; exact hzStarInt
    obtain ⟨_, _, cut, mult, hnorm, _, hpos, _⟩ :=
      bnqkpBenchmark.rootNodeRelaxation.thm_separation hzStarExt hdirRoot hintRoot
    have hdual : bnqkpBenchmark.rootNodeRelaxation.IsCGLPDualFeasible Δŷ cut mult :=
      (bnqkpBenchmark.rootNodeRelaxation.isCGLPDualFeasible_iff_univ Δŷ cut mult).mpr
        ((bnqkpBenchmark.rootNodeRelaxation.isCGLPNormFeasibleOn_iff _ Δŷ cut mult).mp
          ((bnqkpBenchmark.rootNodeRelaxation.isCGLPNormFeasible_iff_univ Δŷ cut mult).mp hnorm)).1
    refine ⟨cut, mult, hnorm, fun z hz ↦ ?_, hpos⟩
    exact hdual.valid_on_feasibleSet_inter hdirRoot z
      (by simpa [bnqkpBenchmark.rootNodeRelaxation_prob] using hz)
  · obtain ⟨hzOptFeas, hzOptVal, hzOptUniq⟩ := bnqkp_feasibleSet_opt
    have hzOptOpt : bnqkpBenchmark.IsBilevelOptimal zOpt :=
      bnqkpBenchmark.isBilevelOptimal_iff.mpr ⟨hzOptFeas, fun z hz ↦ (hzOptUniq z hz).1⟩
    refine ⟨hzOptOpt, hzOptVal, fun hbdd ↦ ?_⟩
    obtain ⟨w, hwEq, hwOpt⟩ :=
      (bnqkpBenchmark.thm_convergence hbdd).2.2.2.2 ⟨zOpt, hzOptFeas⟩
    obtain ⟨hwFeas, hwMin⟩ := bnqkpBenchmark.isBilevelOptimal_iff.mp hwOpt
    exact hwEq.trans (congrArg some ((hzOptUniq w hwFeas).2 (hwMin zOpt hzOptFeas)))

end BNQKPBenchmark

end Papers.arxiv_2610_01197
