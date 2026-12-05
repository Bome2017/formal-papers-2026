module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Augustine Okolie, Johannes Müller, Eno
   Akarawakc, Isaac Ajiboye, "Multi-type branching inference on contact trees with application
   to COVID-19", arXiv:2606.19405 (v1), https://arxiv.org/abs/2606.19405v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.PhylogeneticTree.Shape
public import Papers.arxiv_2606_19405.RandomObsDensityODE

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Contact-Tree Likelihood and Nonplanar Topology Invariance

This module formalizes Section 3 (`sec:likelihood`, `sec:construction`, `sec:two-edge-types`,
`sec:building-blocks`, `sec:theorem-likelihood`, `rem:topology`) of `arXiv:2606.19405v1` under
standard Lean axioms:
1. `ContactTree`: rooted time-stamped binary trees with tip observation types, time-ordering
   predicates `IsTimeOrdered` and `IsStrictTimeOrdered`, embedding into `BinaryTreeShape`, and
   swap-equivalence `SameNonplanarTopology`.
2. Exact recursive tree pruning likelihood (`subtreeObsDensity`, `avgNewbornSubtreeObsDensity`,
   `treeLikelihood`, `condTreeLikelihood`, `bayesCondTreeLikelihood`) governed at each internal
   branch by the ODE solution `randomBranchSol` with initial value given by
   `eq:branching-contribution`, together with non-negativity, strict positivity, and deterministic
   Bayes equivalence.
3. Full invariance of `subtreeObsDensity`, `avgNewbornSubtreeObsDensity`, `treeLikelihood`,
   `condTreeLikelihood`, and `bayesCondTreeLikelihood` under `SameNonplanarTopology`
   (`rem:topology`), plus single-tip normalization
   `integral_condTreeLikelihood_single_tip_zero_deg` at degree `k = 0`.
4. Exponential upper bound `randomObsDensity_le_sigma_exp` for `randomObsDensity`.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_19405

open MeasureTheory Set

/-! ### 1. Rooted Binary Contact Trees, Time Ordering, and Nonplanar Topology -/

/-- A rooted binary sampled contact tree (`sec:construction`), with observed tips carrying
sampling time `time ≤ 0` and observed contact count `obsType`, and internal branching nodes
carrying branching time `time ≤ 0` and left/right daughter subtrees. -/
inductive ContactTree : Type where
  | tip (time : ℝ) (obsType : ℕ) : ContactTree
  | branch (time : ℝ) (left right : ContactTree) : ContactTree

namespace ContactTree

/-- Root event time of a contact tree (the tip time for a single tip, or the earliest branching
time for a composite tree). -/
def rootTime : ContactTree → ℝ
  | .tip v _ => v
  | .branch τ _ _ => τ

/-- Defining characterization of `ContactTree.rootTime`. -/
theorem rootTime_def (T : ContactTree) :
    T.rootTime = match T with | .tip v _ => v | .branch τ _ _ => τ := by
  cases T <;> unfold rootTime <;> rfl

/-- Root time of a single tip `.tip v j` is `v`. -/
@[simp]
theorem rootTime_tip (v : ℝ) (j : ℕ) : (ContactTree.tip v j).rootTime = v := by
  unfold rootTime; rfl

/-- Root time of a branch `.branch τ l r` is `τ`. -/
@[simp]
theorem rootTime_branch (τ : ℝ) (l r : ContactTree) :
    (ContactTree.branch τ l r).rootTime = τ := by
  unfold rootTime; rfl

/-- Number of sampled tips `n ≥ 1` of a contact tree. -/
def numTips : ContactTree → ℕ
  | .tip _ _ => 1
  | .branch _ l r => l.numTips + r.numTips

/-- A single tip has `1` tip. -/
@[simp]
theorem numTips_tip (v : ℝ) (j : ℕ) : (ContactTree.tip v j).numTips = 1 := by
  rw [numTips.eq_1]

/-- Number of tips of `.branch τ l r` is `l.numTips + r.numTips`. -/
@[simp]
theorem numTips_branch (τ : ℝ) (l r : ContactTree) :
    (ContactTree.branch τ l r).numTips = l.numTips + r.numTips := by
  rw [numTips.eq_2]

/-- Defining characterization of `ContactTree.numTips`. -/
theorem numTips_def (T : ContactTree) :
    T.numTips = match T with | .tip _ _ => 1 | .branch _ l r => l.numTips + r.numTips := by
  cases T <;> simp only [numTips_tip, numTips_branch]

/-- Every contact tree has at least one sampled tip. -/
theorem numTips_pos (T : ContactTree) : 0 < T.numTips := by
  induction T with
  | tip _ _ => simp
  | branch _ _ _ ihl _ => simp only [numTips_branch]; omega

/-- Number of internal branching nodes of a contact tree. -/
def numBranches : ContactTree → ℕ
  | .tip _ _ => 0
  | .branch _ l r => l.numBranches + r.numBranches + 1

/-- A single tip has `0` internal branches. -/
@[simp]
theorem numBranches_tip (v : ℝ) (j : ℕ) : (ContactTree.tip v j).numBranches = 0 := by
  rw [numBranches.eq_1]

/-- Number of internal branches of `.branch τ l r` is `l.numBranches + r.numBranches + 1`. -/
@[simp]
theorem numBranches_branch (τ : ℝ) (l r : ContactTree) :
    (ContactTree.branch τ l r).numBranches = l.numBranches + r.numBranches + 1 := by
  rw [numBranches.eq_2]

/-- Defining characterization of `ContactTree.numBranches`. -/
theorem numBranches_def (T : ContactTree) :
    T.numBranches = match T with
      | .tip _ _ => 0
      | .branch _ l r => l.numBranches + r.numBranches + 1 := by
  cases T <;> simp only [numBranches_tip, numBranches_branch]

/-- A rooted binary contact tree with `m` internal branches has `m + 1` sampled tips. -/
theorem numTips_eq_numBranches_add_one (T : ContactTree) : T.numTips = T.numBranches + 1 := by
  induction T with
  | tip _ _ => simp
  | branch _ _ _ ihl ihr => simp only [numTips_branch, numBranches_branch, ihl, ihr]; omega

/-- Weak time-ordering predicate from an ancestor time `t₀` down to the present `0`: every event
time lies in `[t₀, 0]` and increases (non-strictly) from parent to child. -/
def IsTimeOrdered (t₀ : ℝ) : ContactTree → Prop
  | .tip v _ => t₀ ≤ v ∧ v ≤ 0
  | .branch τ l r => t₀ ≤ τ ∧ τ ≤ 0 ∧ l.IsTimeOrdered τ ∧ r.IsTimeOrdered τ

/-- Characterization of `IsTimeOrdered` on a single tip. -/
@[simp]
theorem isTimeOrdered_tip_iff (t₀ v : ℝ) (j : ℕ) :
    (ContactTree.tip v j).IsTimeOrdered t₀ ↔ t₀ ≤ v ∧ v ≤ 0 := by
  rw [IsTimeOrdered.eq_1]

/-- Characterization of `IsTimeOrdered` on a branching node. -/
@[simp]
theorem isTimeOrdered_branch_iff (t₀ τ : ℝ) (l r : ContactTree) :
    (ContactTree.branch τ l r).IsTimeOrdered t₀ ↔
      t₀ ≤ τ ∧ τ ≤ 0 ∧ l.IsTimeOrdered τ ∧ r.IsTimeOrdered τ := by
  rw [IsTimeOrdered.eq_2]

/-- Defining characterization of `ContactTree.IsTimeOrdered`. -/
theorem isTimeOrdered_def (t₀ : ℝ) (T : ContactTree) :
    T.IsTimeOrdered t₀ ↔ match T with
      | .tip v _ => t₀ ≤ v ∧ v ≤ 0
      | .branch τ l r => t₀ ≤ τ ∧ τ ≤ 0 ∧ l.IsTimeOrdered τ ∧ r.IsTimeOrdered τ := by
  cases T <;> simp only [isTimeOrdered_tip_iff, isTimeOrdered_branch_iff]

/-- A tree time-ordered from `t₀` has `t₀ ≤ T.rootTime`. -/
theorem IsTimeOrdered.rootTime_ge {t₀ : ℝ} {T : ContactTree} (h : T.IsTimeOrdered t₀) :
    t₀ ≤ T.rootTime := by
  cases T with
  | tip v j => exact ((isTimeOrdered_tip_iff t₀ v j).mp h).1
  | branch τ l r => exact ((isTimeOrdered_branch_iff t₀ τ l r).mp h).1

/-- A tree time-ordered from `t₀` has `T.rootTime ≤ 0`. -/
theorem IsTimeOrdered.rootTime_nonpos {t₀ : ℝ} {T : ContactTree} (h : T.IsTimeOrdered t₀) :
    T.rootTime ≤ 0 := by
  cases T with
  | tip v j => exact ((isTimeOrdered_tip_iff t₀ v j).mp h).2
  | branch τ l r => exact ((isTimeOrdered_branch_iff t₀ τ l r).mp h).2.1

/-- Weak time-ordering is preserved under moving the ancestor time earlier (`t₀' ≤ t₀`). -/
theorem IsTimeOrdered.mono {t₀ t₀' : ℝ} {T : ContactTree} (h : T.IsTimeOrdered t₀)
    (hle : t₀' ≤ t₀) : T.IsTimeOrdered t₀' := by
  cases T with
  | tip v j =>
    rcases (isTimeOrdered_tip_iff t₀ v j).mp h with ⟨h1, h2⟩
    exact (isTimeOrdered_tip_iff t₀' v j).mpr ⟨hle.trans h1, h2⟩
  | branch τ l r =>
    rcases (isTimeOrdered_branch_iff t₀ τ l r).mp h with ⟨h1, h2, h3, h4⟩
    exact (isTimeOrdered_branch_iff t₀' τ l r).mpr ⟨hle.trans h1, h2, h3, h4⟩

/-- Strict time-ordering predicate from an ancestor time `t₀`: every edge has positive elapsed
length (`parentTime < childTime`), and every event time is `≤ 0`. -/
def IsStrictTimeOrdered (t₀ : ℝ) : ContactTree → Prop
  | .tip v _ => t₀ < v ∧ v ≤ 0
  | .branch τ l r => t₀ < τ ∧ τ ≤ 0 ∧ l.IsStrictTimeOrdered τ ∧ r.IsStrictTimeOrdered τ

/-- Characterization of `IsStrictTimeOrdered` on a single tip. -/
@[simp]
theorem isStrictTimeOrdered_tip_iff (t₀ v : ℝ) (j : ℕ) :
    (ContactTree.tip v j).IsStrictTimeOrdered t₀ ↔ t₀ < v ∧ v ≤ 0 := by
  rw [IsStrictTimeOrdered.eq_1]

/-- Characterization of `IsStrictTimeOrdered` on a branching node. -/
@[simp]
theorem isStrictTimeOrdered_branch_iff (t₀ τ : ℝ) (l r : ContactTree) :
    (ContactTree.branch τ l r).IsStrictTimeOrdered t₀ ↔
      t₀ < τ ∧ τ ≤ 0 ∧ l.IsStrictTimeOrdered τ ∧ r.IsStrictTimeOrdered τ := by
  rw [IsStrictTimeOrdered.eq_2]

/-- Defining characterization of `ContactTree.IsStrictTimeOrdered`. -/
theorem isStrictTimeOrdered_def (t₀ : ℝ) (T : ContactTree) :
    T.IsStrictTimeOrdered t₀ ↔ match T with
      | .tip v _ => t₀ < v ∧ v ≤ 0
      | .branch τ l r =>
          t₀ < τ ∧ τ ≤ 0 ∧ l.IsStrictTimeOrdered τ ∧ r.IsStrictTimeOrdered τ := by
  cases T <;> simp only [isStrictTimeOrdered_tip_iff, isStrictTimeOrdered_branch_iff]

/-- Strict time-ordering implies weak time-ordering. -/
theorem IsStrictTimeOrdered.toIsTimeOrdered {t₀ : ℝ} {T : ContactTree}
    (h : T.IsStrictTimeOrdered t₀) : T.IsTimeOrdered t₀ := by
  induction T generalizing t₀ with
  | tip v j =>
    rcases (isStrictTimeOrdered_tip_iff t₀ v j).mp h with ⟨h1, h2⟩
    exact (isTimeOrdered_tip_iff t₀ v j).mpr ⟨h1.le, h2⟩
  | branch τ l r ihl ihr =>
    rcases (isStrictTimeOrdered_branch_iff t₀ τ l r).mp h with ⟨h1, h2, h3, h4⟩
    exact (isTimeOrdered_branch_iff t₀ τ l r).mpr ⟨h1.le, h2, ihl h3, ihr h4⟩

/-- A tree strictly time-ordered from `t₀` has `t₀ < T.rootTime`. -/
theorem IsStrictTimeOrdered.rootTime_gt {t₀ : ℝ} {T : ContactTree}
    (h : T.IsStrictTimeOrdered t₀) : t₀ < T.rootTime := by
  cases T with
  | tip v j => exact ((isStrictTimeOrdered_tip_iff t₀ v j).mp h).1
  | branch τ l r => exact ((isStrictTimeOrdered_branch_iff t₀ τ l r).mp h).1

/-- Predicate stating that every observed tip contact count `j` in `T` satisfies `j ≤ k`. -/
def AllTipsLe (k : ℕ) : ContactTree → Prop
  | .tip _ j => j ≤ k
  | .branch _ l r => l.AllTipsLe k ∧ r.AllTipsLe k

/-- Characterization of `AllTipsLe` on a single tip. -/
@[simp]
theorem allTipsLe_tip_iff (k : ℕ) (v : ℝ) (j : ℕ) :
    (ContactTree.tip v j).AllTipsLe k ↔ j ≤ k := by
  rw [AllTipsLe.eq_1]

/-- Characterization of `AllTipsLe` on a branching node. -/
@[simp]
theorem allTipsLe_branch_iff (k : ℕ) (τ : ℝ) (l r : ContactTree) :
    (ContactTree.branch τ l r).AllTipsLe k ↔ l.AllTipsLe k ∧ r.AllTipsLe k := by
  rw [AllTipsLe.eq_2]

/-- Defining characterization of `ContactTree.AllTipsLe`. -/
theorem allTipsLe_def (k : ℕ) (T : ContactTree) :
    T.AllTipsLe k ↔ match T with
      | .tip _ j => j ≤ k
      | .branch _ l r => l.AllTipsLe k ∧ r.AllTipsLe k := by
  cases T <;> simp only [allTipsLe_tip_iff, allTipsLe_branch_iff]

/-- Forget branching times and embed a `ContactTree` into the polymorphic `BinaryTreeShape`
from `PaperLib.Combinatorics.PhylogeneticTree.Shape` with `(time, obsType)` leaf labels. -/
def toBinaryTreeShape : ContactTree → BinaryTreeShape (ℝ × ℕ)
  | .tip v j => .leaf (v, j)
  | .branch _ l r => .branch l.toBinaryTreeShape r.toBinaryTreeShape

/-- `toBinaryTreeShape` maps a tip to a single leaf `(v, j)`. -/
@[simp]
theorem toBinaryTreeShape_tip (v : ℝ) (j : ℕ) :
    (ContactTree.tip v j).toBinaryTreeShape = .leaf (v, j) := by
  rw [toBinaryTreeShape.eq_1]

/-- `toBinaryTreeShape` maps a branch to a binary branch of the embedded subtrees. -/
@[simp]
theorem toBinaryTreeShape_branch (τ : ℝ) (l r : ContactTree) :
    (ContactTree.branch τ l r).toBinaryTreeShape =
      .branch l.toBinaryTreeShape r.toBinaryTreeShape := by
  rw [toBinaryTreeShape.eq_2]

/-- Defining characterization of `ContactTree.toBinaryTreeShape`. -/
theorem toBinaryTreeShape_def (T : ContactTree) :
    T.toBinaryTreeShape = match T with
      | .tip v j => .leaf (v, j)
      | .branch _ l r => .branch l.toBinaryTreeShape r.toBinaryTreeShape := by
  cases T <;> simp only [toBinaryTreeShape_tip, toBinaryTreeShape_branch]

/-- `toBinaryTreeShape` preserves the number of internal branch nodes. -/
theorem toBinaryTreeShape_numBranches (T : ContactTree) :
    T.toBinaryTreeShape.numBranches = T.numBranches := by
  induction T with
  | tip _ _ => simp
  | branch _ _ _ ihl ihr => simp [ihl, ihr]

/-- Length of the leaf-label list of `T.toBinaryTreeShape` equals `T.numTips`. -/
theorem toBinaryTreeShape_length_leafLabels (T : ContactTree) :
    T.toBinaryTreeShape.leafLabels.length = T.numTips := by
  rw [BinaryTreeShape.length_leafLabels_eq_numBranches_add_one,
    toBinaryTreeShape_numBranches, numTips_eq_numBranches_add_one]

/-- Nonplanar topological equivalence on `ContactTree` (`rem:topology`), identifying trees
with the same tip `(time, obsType)` pairs and internal branching times up to arbitrary left/right
child swaps at internal nodes. -/
inductive SameNonplanarTopology : ContactTree → ContactTree → Prop where
  | tip (v : ℝ) (j : ℕ) : SameNonplanarTopology (.tip v j) (.tip v j)
  | branch (τ : ℝ) {l₁ l₂ r₁ r₂ : ContactTree} :
      SameNonplanarTopology l₁ l₂ → SameNonplanarTopology r₁ r₂ →
      SameNonplanarTopology (.branch τ l₁ r₁) (.branch τ l₂ r₂)
  | branch_swap (τ : ℝ) {l₁ l₂ r₁ r₂ : ContactTree} :
      SameNonplanarTopology l₁ r₂ → SameNonplanarTopology r₁ l₂ →
      SameNonplanarTopology (.branch τ l₁ r₁) (.branch τ l₂ r₂)

namespace SameNonplanarTopology

/-- Nonplanar topological equivalence on `ContactTree` is reflexive. -/
theorem refl (T : ContactTree) : SameNonplanarTopology T T := by
  induction T with
  | tip v j => exact .tip v j
  | branch τ _ _ ihl ihr => exact .branch τ ihl ihr

/-- Nonplanar topological equivalence on `ContactTree` is symmetric. -/
theorem symm {T₁ T₂ : ContactTree} (h : SameNonplanarTopology T₁ T₂) :
    SameNonplanarTopology T₂ T₁ := by
  induction h with
  | tip v j => exact .tip v j
  | branch τ _ _ ihl ihr => exact .branch τ ihl ihr
  | branch_swap τ _ _ ih1 ih2 => exact .branch_swap τ ih2 ih1

/-- Nonplanar topological equivalence on `ContactTree` is transitive. -/
theorem trans {T₁ T₂ T₃ : ContactTree} (h₁ : SameNonplanarTopology T₁ T₂)
    (h₂ : SameNonplanarTopology T₂ T₃) : SameNonplanarTopology T₁ T₃ := by
  induction h₁ generalizing T₃ with
  | tip v j => cases h₂; exact .tip v j
  | branch τ _ _ ihl ihr =>
    cases h₂ with
    | branch _ hl' hr' => exact .branch τ (ihl hl') (ihr hr')
    | branch_swap _ hl' hr' => exact .branch_swap τ (ihl hl') (ihr hr')
  | branch_swap τ _ _ ih1 ih2 =>
    cases h₂ with
    | branch _ hl' hr' => exact .branch_swap τ (ih1 hr') (ih2 hl')
    | branch_swap _ hl' hr' => exact .branch τ (ih1 hr') (ih2 hl')

/-- Swapping the two child subtrees at an internal branching node preserves nonplanar topology. -/
theorem branch_swap_self (τ : ℝ) (l r : ContactTree) :
    SameNonplanarTopology (.branch τ l r) (.branch τ r l) :=
  .branch_swap τ (refl l) (refl r)

/-- Nonplanar-equivalent contact trees have the same tip count. -/
theorem numTips_eq {T₁ T₂ : ContactTree} (h : SameNonplanarTopology T₁ T₂) :
    T₁.numTips = T₂.numTips := by
  induction h with
  | tip _ _ => rfl
  | branch _ _ _ ihl ihr => simp [ihl, ihr]
  | branch_swap _ _ _ ih1 ih2 => simp [ih1, ih2, add_comm]

/-- Nonplanar-equivalent contact trees have the same internal branch count. -/
theorem numBranches_eq {T₁ T₂ : ContactTree} (h : SameNonplanarTopology T₁ T₂) :
    T₁.numBranches = T₂.numBranches := by
  induction h with
  | tip _ _ => rfl
  | branch _ _ _ ihl ihr => simp [ihl, ihr]
  | branch_swap _ _ _ ih1 ih2 => simp [ih1, ih2]; omega

/-- Nonplanar-equivalent contact trees have the same root event time. -/
theorem rootTime_eq {T₁ T₂ : ContactTree} (h : SameNonplanarTopology T₁ T₂) :
    T₁.rootTime = T₂.rootTime := by
  cases h <;> simp

/-- Time ordering is invariant under `SameNonplanarTopology`. -/
theorem isTimeOrdered_iff {t₀ : ℝ} {T₁ T₂ : ContactTree} (h : SameNonplanarTopology T₁ T₂) :
    T₁.IsTimeOrdered t₀ ↔ T₂.IsTimeOrdered t₀ := by
  induction h generalizing t₀ with
  | tip _ _ => exact Iff.rfl
  | branch _ _ _ ihl ihr => simp only [isTimeOrdered_branch_iff, ihl, ihr]
  | branch_swap _ _ _ ih1 ih2 =>
    simp only [isTimeOrdered_branch_iff, ih1, ih2]
    exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h4, h3⟩,
      fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h4, h3⟩⟩

/-- Embedding `SameNonplanarTopology` via `toBinaryTreeShape` yields
`BinaryTreeShape.SameNonplanarTree`. -/
theorem toBinaryTreeShape {T₁ T₂ : ContactTree} (h : SameNonplanarTopology T₁ T₂) :
    BinaryTreeShape.SameNonplanarTree T₁.toBinaryTreeShape T₂.toBinaryTreeShape := by
  induction h with
  | tip v j => exact .leaf (v, j)
  | branch _ _ _ ihl ihr => exact .branch ihl ihr
  | branch_swap _ _ _ ih1 ih2 => exact .branch_swap ih1 ih2

end SameNonplanarTopology

end ContactTree

/-! ### 2. Exact Recursive Pruning Likelihood (`sec:two-edge-types`) -/

/-- Exact backward subtree observation density `D^{(i,k)}_T(t)` along an ancestral edge entering
the root of `T` in state `(i, k)` at backward time `t ≥ -T.rootTime ≥ 0`. At a tip `.tip v j`,
this is the single-tip ODE solution `randomObsDensity W θ j (-v) i k t`; at an internal branch
`.branch τ l r` (`s = -τ`), it is the edge ODE solution `randomBranchSol W θ c s i k t` with
initial value at `s` given by the symmetric branching-role sum (`eq:branching-contribution`). -/
def subtreeObsDensity (W : DegreeDist) (θ : BranchingParams) :
    ContactTree → ℕ → ℕ → ℝ → ℝ
  | .tip v j => fun i k t => randomObsDensity W θ j (-v) i k t
  | .branch τ l r => fun i k t =>
    let s := -τ
    let c : ℕ → ℕ → ℝ := fun i' k' =>
      θ.infRate k' i' *
        (subtreeObsDensity W θ l (i' + 1) k' s *
            (∑ ℓ ∈ Finset.range (W.maxDeg + 1),
              W.w ℓ * subtreeObsDensity W θ r 0 ℓ s) +
          subtreeObsDensity W θ r (i' + 1) k' s *
            (∑ ℓ ∈ Finset.range (W.maxDeg + 1),
              W.w ℓ * subtreeObsDensity W θ l 0 ℓ s))
    randomBranchSol W θ c s i k t

/-- Degree-averaged newborn subtree observation density `\widehat{D}^0_T(t)` obtained by
integrating out the newborn degree `ℓ` under `W.w`. -/
def avgNewbornSubtreeObsDensity (W : DegreeDist) (θ : BranchingParams) (T : ContactTree)
    (t : ℝ) : ℝ :=
  ∑ ℓ ∈ Finset.range (W.maxDeg + 1), W.w ℓ * subtreeObsDensity W θ T 0 ℓ t

/-- Simplification of `subtreeObsDensity` at a single tip. -/
@[simp]
theorem subtreeObsDensity_tip (W : DegreeDist) (θ : BranchingParams) (v : ℝ) (j i k : ℕ)
    (t : ℝ) :
    subtreeObsDensity W θ (.tip v j) i k t = randomObsDensity W θ j (-v) i k t := by
  rw [subtreeObsDensity.eq_1]

/-- Defining equality for `avgNewbornSubtreeObsDensity`. -/
theorem avgNewbornSubtreeObsDensity_def (W : DegreeDist) (θ : BranchingParams)
    (T : ContactTree) (t : ℝ) :
    avgNewbornSubtreeObsDensity W θ T t =
      ∑ ℓ ∈ Finset.range (W.maxDeg + 1), W.w ℓ * subtreeObsDensity W θ T 0 ℓ t := by
  unfold avgNewbornSubtreeObsDensity; rfl

/-- Recursive unfolding of `subtreeObsDensity` at an internal branching node. -/
theorem subtreeObsDensity_branch (W : DegreeDist) (θ : BranchingParams)
    (τ : ℝ) (l r : ContactTree) (i k : ℕ) (t : ℝ) :
    subtreeObsDensity W θ (.branch τ l r) i k t =
      randomBranchSol W θ
        (fun i' k' => θ.infRate k' i' *
          (subtreeObsDensity W θ l (i' + 1) k' (-τ) *
              avgNewbornSubtreeObsDensity W θ r (-τ) +
            subtreeObsDensity W θ r (i' + 1) k' (-τ) *
              avgNewbornSubtreeObsDensity W θ l (-τ)))
        (-τ) i k t := by
  rw [subtreeObsDensity.eq_2]
  simp only [avgNewbornSubtreeObsDensity_def]

/-- At a single tip `.tip v j`, `avgNewbornSubtreeObsDensity` agrees with
`avgNewbornObsDensity W (randomObsDensity W θ j (-v))`. -/
theorem avgNewbornSubtreeObsDensity_tip (W : DegreeDist) (θ : BranchingParams)
    (v : ℝ) (j : ℕ) (t : ℝ) :
    avgNewbornSubtreeObsDensity W θ (.tip v j) t =
      avgNewbornObsDensity W (randomObsDensity W θ j (-v)) t := by
  rw [avgNewbornSubtreeObsDensity_def, avgNewbornObsDensity_def]
  simp only [subtreeObsDensity_tip]

/-- At the branching time `τ ≤ 0` (`s = -τ`), `subtreeObsDensity` at `.branch τ l r` equals the
symmetric branching-node factor of `eq:branching-contribution`. -/
theorem subtreeObsDensity_branch_at_tau (W : DegreeDist) (θ : BranchingParams)
    {τ : ℝ} (hτ : τ ≤ 0) (l r : ContactTree) {i k : ℕ} (hk : k ≤ W.maxDeg) (hi : i ≤ k) :
    subtreeObsDensity W θ (.branch τ l r) i k (-τ) =
      θ.infRate k i *
        (subtreeObsDensity W θ l (i + 1) k (-τ) *
            avgNewbornSubtreeObsDensity W θ r (-τ) +
          subtreeObsDensity W θ r (i + 1) k (-τ) *
            avgNewbornSubtreeObsDensity W θ l (-τ)) := by
  rw [subtreeObsDensity_branch,
    randomBranchSol_at_tau W θ _ (neg_nonneg.mpr hτ) hk hi]

/-- Non-negativity of `subtreeObsDensity W θ T i k t` for weakly time-ordered trees `T`,
`i ≤ k ≤ W.maxDeg`, and `-T.rootTime ≤ t`. -/
theorem subtreeObsDensity_nonneg (W : DegreeDist) (θ : BranchingParams)
    {t₀ : ℝ} {T : ContactTree} (hord : T.IsTimeOrdered t₀) {k i : ℕ}
    (hk : k ≤ W.maxDeg) (hi : i ≤ k) {t : ℝ} (ht : -T.rootTime ≤ t) :
    0 ≤ subtreeObsDensity W θ T i k t := by
  induction T generalizing t₀ i k t with
  | tip v j =>
    rw [subtreeObsDensity_tip]
    exact randomObsDensity_nonneg W θ j
      (neg_nonneg.mpr ((ContactTree.isTimeOrdered_tip_iff t₀ v j).mp hord).2) hk hi ht
  | branch τ l r ihl ihr =>
    rw [subtreeObsDensity_branch]
    rcases (ContactTree.isTimeOrdered_branch_iff t₀ τ l r).mp hord with ⟨_, hτ0, hl, hr⟩
    have hl_le : -l.rootTime ≤ -τ := neg_le_neg hl.rootTime_ge
    have hr_le : -r.rootTime ≤ -τ := neg_le_neg hr.rootTime_ge
    refine randomBranchSol_nonneg W θ (fun k' hk' i' hi' => ?_) (neg_nonneg.mpr hτ0) hk hi ht
    rcases lt_or_eq_of_le hi' with hlt | rfl
    · have hl_nn := ihl hl hk' (Nat.succ_le_of_lt hlt) hl_le
      have hr_nn := ihr hr hk' (Nat.succ_le_of_lt hlt) hr_le
      have havg_r : 0 ≤ avgNewbornSubtreeObsDensity W θ r (-τ) := by
        rw [avgNewbornSubtreeObsDensity_def]
        exact Finset.sum_nonneg fun ℓ hℓ => mul_nonneg (W.w_nonneg ℓ)
          (ihr hr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)) (Nat.zero_le ℓ) hr_le)
      have havg_l : 0 ≤ avgNewbornSubtreeObsDensity W θ l (-τ) := by
        rw [avgNewbornSubtreeObsDensity_def]
        exact Finset.sum_nonneg fun ℓ hℓ => mul_nonneg (W.w_nonneg ℓ)
          (ihl hl (Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)) (Nat.zero_le ℓ) hl_le)
      exact mul_nonneg (θ.infRate_nonneg k' i')
        (add_nonneg (mul_nonneg hl_nn havg_r) (mul_nonneg hr_nn havg_l))
    · simp only [BranchingParams.infRate_self, zero_mul, le_refl]

/-- Non-negativity of `avgNewbornSubtreeObsDensity W θ T t` for weakly time-ordered trees `T`
and `-T.rootTime ≤ t`. -/
theorem avgNewbornSubtreeObsDensity_nonneg (W : DegreeDist) (θ : BranchingParams)
    {t₀ : ℝ} {T : ContactTree} (hord : T.IsTimeOrdered t₀) {t : ℝ} (ht : -T.rootTime ≤ t) :
    0 ≤ avgNewbornSubtreeObsDensity W θ T t := by
  rw [avgNewbornSubtreeObsDensity_def]
  exact Finset.sum_nonneg fun ℓ hℓ => mul_nonneg (W.w_nonneg ℓ)
    (subtreeObsDensity_nonneg W θ hord (Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ))
      (Nat.zero_le ℓ) ht)

/-- Non-negativity of the branching-node initial condition in `subtreeObsDensity`. -/
theorem branchInit_nonneg (W : DegreeDist) (θ : BranchingParams)
    {τ : ℝ} (l r : ContactTree) (hl : l.IsTimeOrdered τ) (hr : r.IsTimeOrdered τ) :
    ∀ k' ≤ W.maxDeg, ∀ i' ≤ k', 0 ≤ θ.infRate k' i' *
      (subtreeObsDensity W θ l (i' + 1) k' (-τ) *
          avgNewbornSubtreeObsDensity W θ r (-τ) +
        subtreeObsDensity W θ r (i' + 1) k' (-τ) *
          avgNewbornSubtreeObsDensity W θ l (-τ)) := by
  intro k' hk' i' hi'
  rcases lt_or_eq_of_le hi' with hlt | rfl
  · exact mul_nonneg (θ.infRate_nonneg k' i') (add_nonneg
      (mul_nonneg
        (subtreeObsDensity_nonneg W θ hl hk' (Nat.succ_le_of_lt hlt) (neg_le_neg hl.rootTime_ge))
        (avgNewbornSubtreeObsDensity_nonneg W θ hr (neg_le_neg hr.rootTime_ge)))
      (mul_nonneg
        (subtreeObsDensity_nonneg W θ hr hk' (Nat.succ_le_of_lt hlt) (neg_le_neg hr.rootTime_ge))
        (avgNewbornSubtreeObsDensity_nonneg W θ hl (neg_le_neg hl.rootTime_ge))))
  · simp only [BranchingParams.infRate_self, zero_mul, le_refl]

/-- Strict positivity of `subtreeObsDensity W θ T i k t` when `0 < θ.β`, `0 < θ.σ`, `T` is
strictly time-ordered, `k ≤ W.maxDeg` has `0 < W.w k`, all tips satisfy `j ≤ k`,
`i + T.numBranches < k`, and `-T.rootTime < t`. -/
theorem subtreeObsDensity_pos (W : DegreeDist) (θ : BranchingParams)
    (hβ : 0 < θ.β) (hσ : 0 < θ.σ) {t₀ : ℝ} {T : ContactTree}
    (hord : T.IsStrictTimeOrdered t₀) {i k : ℕ} (hk : k ≤ W.maxDeg) (hw : 0 < W.w k)
    (htips : T.AllTipsLe k) (hdeg : i + T.numBranches < k) {t : ℝ} (ht : -T.rootTime < t) :
    0 < subtreeObsDensity W θ T i k t := by
  induction T generalizing t₀ i t with
  | tip v j =>
    rw [subtreeObsDensity_tip]
    simp only [ContactTree.numBranches_tip, add_zero] at hdeg
    simp only [ContactTree.allTipsLe_tip_iff] at htips
    simp only [ContactTree.isStrictTimeOrdered_tip_iff, ContactTree.rootTime_tip] at hord ht
    exact randomObsDensity_pos W θ hβ hσ (neg_nonneg.mpr hord.2) ht hdeg hk htips
      ⟨k, hk, htips, hw⟩
  | branch τ l r ihl ihr =>
    rw [subtreeObsDensity_branch]
    rcases (ContactTree.isStrictTimeOrdered_branch_iff t₀ τ l r).mp hord with ⟨_, hτ0, hl, hr⟩
    rcases (ContactTree.allTipsLe_branch_iff k τ l r).mp htips with ⟨hl_tips, hr_tips⟩
    simp only [ContactTree.numBranches_branch] at hdeg
    simp only [ContactTree.rootTime_branch] at ht
    have hτ : 0 ≤ -τ := neg_nonneg.mpr hτ0
    have hl_lt : -l.rootTime < -τ := neg_lt_neg hl.rootTime_gt
    have hr_lt : -r.rootTime < -τ := neg_lt_neg hr.rootTime_gt
    have hc_nn := branchInit_nonneg W θ l r hl.toIsTimeOrdered hr.toIsTimeOrdered
    have hinf_pos : 0 < θ.infRate k i := by
      rw [BranchingParams.infRate_def]
      exact mul_pos (Nat.cast_pos.mpr (by omega)) hβ
    have hl_pos : 0 < subtreeObsDensity W θ l (i + 1) k (-τ) :=
      ihl hl hl_tips (by omega) hl_lt
    have hr0_pos : 0 < subtreeObsDensity W θ r 0 k (-τ) :=
      ihr hr hr_tips (by omega) hr_lt
    have havg_r_pos : 0 < avgNewbornSubtreeObsDensity W θ r (-τ) := by
      rw [avgNewbornSubtreeObsDensity_def]
      refine lt_of_lt_of_le (mul_pos hw hr0_pos)
        (Finset.single_le_sum (fun ℓ hℓ => mul_nonneg (W.w_nonneg ℓ)
          (subtreeObsDensity_nonneg W θ hr.toIsTimeOrdered
            (Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)) (Nat.zero_le ℓ) hr_lt.le))
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))
    have hr_nn : 0 ≤ subtreeObsDensity W θ r (i + 1) k (-τ) *
        avgNewbornSubtreeObsDensity W θ l (-τ) :=
      mul_nonneg
        (subtreeObsDensity_nonneg W θ hr.toIsTimeOrdered hk (by omega) hr_lt.le)
        (avgNewbornSubtreeObsDensity_nonneg W θ hl.toIsTimeOrdered hl_lt.le)
    have hc_pos : 0 < θ.infRate k i *
        (subtreeObsDensity W θ l (i + 1) k (-τ) *
            avgNewbornSubtreeObsDensity W θ r (-τ) +
          subtreeObsDensity W θ r (i + 1) k (-τ) *
            avgNewbornSubtreeObsDensity W θ l (-τ)) :=
      mul_pos hinf_pos (add_pos_of_pos_of_nonneg (mul_pos hl_pos havg_r_pos) hr_nn)
    exact lt_of_lt_of_le (mul_pos hc_pos (Real.exp_pos _))
      (randomBranchSol_exp_neg_mul_le W θ hc_nn hτ hk (by omega) ht.le)

/-- Unconditioned contact-tree likelihood `L(T | θ, i₀, k, t₀)` given root type `(i₀, k)` at root
time `t₀` (`sec:construction`). -/
def treeLikelihood (W : DegreeDist) (θ : BranchingParams) (i₀ k : ℕ) (t₀ : ℝ)
    (T : ContactTree) : ℝ :=
  subtreeObsDensity W θ T i₀ k (-t₀)

/-- Defining equality for `treeLikelihood`. -/
theorem treeLikelihood_def (W : DegreeDist) (θ : BranchingParams) (i₀ k : ℕ) (t₀ : ℝ)
    (T : ContactTree) :
    treeLikelihood W θ i₀ k t₀ T = subtreeObsDensity W θ T i₀ k (-t₀) := by
  unfold treeLikelihood; rfl

/-- Case (2) of Section `sec:building-blocks`: for a single sampled tip `(t₁, j₁)`, the tree
likelihood equals `D^{(i₀, k)}_{j₁}(t₁ - t₀)` (`randomObsDensity W θ j₁ (-t₁) i₀ k (-t₀)`). -/
theorem treeLikelihood_single_tip (W : DegreeDist) (θ : BranchingParams) (i₀ k : ℕ)
    (t₀ t₁ : ℝ) (j₁ : ℕ) :
    treeLikelihood W θ i₀ k t₀ (.tip t₁ j₁) =
      randomObsDensity W θ j₁ (-t₁) i₀ k (-t₀) := by
  rw [treeLikelihood_def, subtreeObsDensity_tip]

/-- Non-negativity of `treeLikelihood W θ i₀ k t₀ T` when `T` is weakly time-ordered from `t₀`
and `i₀ ≤ k ≤ W.maxDeg`. -/
theorem treeLikelihood_nonneg (W : DegreeDist) (θ : BranchingParams) {i₀ k : ℕ}
    {t₀ : ℝ} {T : ContactTree} (hord : T.IsTimeOrdered t₀) (hk : k ≤ W.maxDeg)
    (hi₀ : i₀ ≤ k) : 0 ≤ treeLikelihood W θ i₀ k t₀ T :=
  subtreeObsDensity_nonneg W θ hord hk hi₀ (neg_le_neg hord.rootTime_ge)

/-- Strict positivity of `treeLikelihood W θ i₀ k t₀ T` under strict time-ordering from `t₀`,
`0 < θ.β`, `0 < θ.σ`, `0 < W.w k`, `T.AllTipsLe k`, and `i₀ + T.numBranches < k`. -/
theorem treeLikelihood_pos (W : DegreeDist) (θ : BranchingParams)
    (hβ : 0 < θ.β) (hσ : 0 < θ.σ) {i₀ k : ℕ} {t₀ : ℝ} {T : ContactTree}
    (hord : T.IsStrictTimeOrdered t₀) (hk : k ≤ W.maxDeg) (hw : 0 < W.w k)
    (htips : T.AllTipsLe k) (hdeg : i₀ + T.numBranches < k) :
    0 < treeLikelihood W θ i₀ k t₀ T :=
  subtreeObsDensity_pos W θ hβ hσ hord hk hw htips hdeg (neg_lt_neg hord.rootTime_gt)

/-- Likelihood conditioned on non-trivial sampling (`n > 0`) as formulated in `thm:likelihood`,
summing the survival-normalized root terms `w_k * πCond k i₀ / (1 - E_{(i₀, k)}(-t₀))` against
`treeLikelihood W θ i₀ k t₀ T`. -/
def condTreeLikelihood (W : DegreeDist) (θ : BranchingParams) (t₀ : ℝ)
    (πCond : ℕ → ℕ → ℝ) (T : ContactTree) : ℝ :=
  ∑ k ∈ Finset.range (W.maxDeg + 1),
    W.w k * ∑ i₀ ∈ Finset.range (k + 1),
      (πCond k i₀ / (1 - randomUnobs W θ i₀ k (-t₀))) * treeLikelihood W θ i₀ k t₀ T

/-- Exact Bayes ratio likelihood conditioned on `n > 0`: the joint marginal tree likelihood
divided by the marginal survival probability `P(n > 0)`. -/
def bayesCondTreeLikelihood (W : DegreeDist) (θ : BranchingParams) (t₀ : ℝ)
    (πCond : ℕ → ℕ → ℝ) (T : ContactTree) : ℝ :=
  (∑ k ∈ Finset.range (W.maxDeg + 1),
      W.w k * ∑ i₀ ∈ Finset.range (k + 1), πCond k i₀ * treeLikelihood W θ i₀ k t₀ T) /
    (∑ k ∈ Finset.range (W.maxDeg + 1),
      W.w k * ∑ i₀ ∈ Finset.range (k + 1), πCond k i₀ * (1 - randomUnobs W θ i₀ k (-t₀)))

/-- Defining equality for `condTreeLikelihood`. -/
theorem condTreeLikelihood_def (W : DegreeDist) (θ : BranchingParams) (t₀ : ℝ)
    (πCond : ℕ → ℕ → ℝ) (T : ContactTree) :
    condTreeLikelihood W θ t₀ πCond T =
      ∑ k ∈ Finset.range (W.maxDeg + 1),
        W.w k * ∑ i₀ ∈ Finset.range (k + 1),
          (πCond k i₀ / (1 - randomUnobs W θ i₀ k (-t₀))) *
            treeLikelihood W θ i₀ k t₀ T := by
  unfold condTreeLikelihood; rfl

/-- Defining equality for `bayesCondTreeLikelihood`. -/
theorem bayesCondTreeLikelihood_def (W : DegreeDist) (θ : BranchingParams) (t₀ : ℝ)
    (πCond : ℕ → ℕ → ℝ) (T : ContactTree) :
    bayesCondTreeLikelihood W θ t₀ πCond T =
      (∑ k ∈ Finset.range (W.maxDeg + 1),
          W.w k * ∑ i₀ ∈ Finset.range (k + 1), πCond k i₀ * treeLikelihood W θ i₀ k t₀ T) /
        (∑ k ∈ Finset.range (W.maxDeg + 1),
          W.w k * ∑ i₀ ∈ Finset.range (k + 1),
            πCond k i₀ * (1 - randomUnobs W θ i₀ k (-t₀))) := by
  unfold bayesCondTreeLikelihood; rfl

private theorem sum_deterministic_singleton {k₀ i₀ : ℕ} (hi₀ : i₀ ≤ k₀)
    {πCond : ℕ → ℕ → ℝ} (hπ : ∀ i ≤ k₀, πCond k₀ i = if i = i₀ then 1 else 0)
    (f : ℕ → ℕ → ℝ) :
    (∑ k ∈ Finset.range ((DegreeDist.deterministic k₀).maxDeg + 1),
      (DegreeDist.deterministic k₀).w k * ∑ i ∈ Finset.range (k + 1), πCond k i * f k i) =
      f k₀ i₀ := by
  rw [DegreeDist.deterministic_maxDeg]
  have hk₀_mem : k₀ ∈ Finset.range (k₀ + 1) := Finset.mem_range.mpr (Nat.lt_succ_self k₀)
  have hi₀_mem : i₀ ∈ Finset.range (k₀ + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hi₀)
  rw [Finset.sum_eq_single k₀ (fun k _ hk => by simp [hk]) (fun h => absurd hk₀_mem h),
    DegreeDist.deterministic_w_self, one_mul,
    Finset.sum_eq_single i₀
      (fun i hi_mem hi => by
        rw [hπ i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi_mem))]
        split_ifs
        · contradiction
        · simp)
      (fun h => absurd hi₀_mem h),
    hπ i₀ hi₀]
  simp only [↓reduceIte, one_mul]

/-- For a deterministic degree `k₀` and a singleton root state `i₀ ≤ k₀`
(`πCond k₀ i = 1[i = i₀]`), `condTreeLikelihood` agrees identically with
`bayesCondTreeLikelihood`. -/
theorem condTreeLikelihood_eq_bayesCondTreeLikelihood_of_singleton
    (θ : BranchingParams) (t₀ : ℝ) {k₀ i₀ : ℕ} (hi₀ : i₀ ≤ k₀)
    {πCond : ℕ → ℕ → ℝ} (hπ : ∀ i ≤ k₀, πCond k₀ i = if i = i₀ then 1 else 0)
    (T : ContactTree) :
    condTreeLikelihood (DegreeDist.deterministic k₀) θ t₀ πCond T =
      bayesCondTreeLikelihood (DegreeDist.deterministic k₀) θ t₀ πCond T := by
  rw [condTreeLikelihood_def, bayesCondTreeLikelihood_def]
  have h1 := sum_deterministic_singleton hi₀ hπ
    (fun k i => (1 / (1 - randomUnobs (DegreeDist.deterministic k₀) θ i k (-t₀))) *
      treeLikelihood (DegreeDist.deterministic k₀) θ i k t₀ T)
  have h1' :
      (∑ k ∈ Finset.range ((DegreeDist.deterministic k₀).maxDeg + 1),
          (DegreeDist.deterministic k₀).w k * ∑ i ∈ Finset.range (k + 1),
            (πCond k i / (1 - randomUnobs (DegreeDist.deterministic k₀) θ i k (-t₀))) *
              treeLikelihood (DegreeDist.deterministic k₀) θ i k t₀ T) =
        (1 / (1 - randomUnobs (DegreeDist.deterministic k₀) θ i₀ k₀ (-t₀))) *
          treeLikelihood (DegreeDist.deterministic k₀) θ i₀ k₀ t₀ T := by
    refine (Finset.sum_congr rfl fun k _ => congrArg _ (Finset.sum_congr rfl fun i _ => ?_)).trans
      h1
    ring
  have h2 := sum_deterministic_singleton hi₀ hπ
    (fun k i => treeLikelihood (DegreeDist.deterministic k₀) θ i k t₀ T)
  have h3 := sum_deterministic_singleton hi₀ hπ
    (fun k i => 1 - randomUnobs (DegreeDist.deterministic k₀) θ i k (-t₀))
  rw [h1', h2, h3, one_div, mul_comm, ← div_eq_mul_inv]

/-- Non-negativity of `condTreeLikelihood W θ t₀ πCond T` when `πCond` is non-negative,
`0 < θ.σ`, `t₀ < 0`, and `T.IsTimeOrdered t₀`. -/
theorem condTreeLikelihood_nonneg (W : DegreeDist) (θ : BranchingParams) (hσ : 0 < θ.σ)
    {t₀ : ℝ} (ht₀ : t₀ < 0) {πCond : ℕ → ℕ → ℝ}
    (hπ : ∀ k ≤ W.maxDeg, ∀ i ≤ k, 0 ≤ πCond k i)
    {T : ContactTree} (hord : T.IsTimeOrdered t₀) :
    0 ≤ condTreeLikelihood W θ t₀ πCond T := by
  rw [condTreeLikelihood_def]
  refine Finset.sum_nonneg fun k hk =>
    mul_nonneg (W.w_nonneg k) (Finset.sum_nonneg fun i₀ hi₀ => ?_)
  have hk_le : k ≤ W.maxDeg := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hi₀_le : i₀ ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi₀)
  have hlt : randomUnobs W θ i₀ k (-t₀) < 1 :=
    randomUnobs_lt_one W θ hk_le hi₀_le hσ (neg_pos.mpr ht₀)
  exact mul_nonneg (div_nonneg (hπ k hk_le i₀ hi₀_le) (sub_nonneg.mpr hlt.le))
    (treeLikelihood_nonneg W θ hord hk_le hi₀_le)

/-- Non-negativity of `bayesCondTreeLikelihood W θ t₀ πCond T` when `πCond` is non-negative and
`T.IsTimeOrdered t₀`. -/
theorem bayesCondTreeLikelihood_nonneg (W : DegreeDist) (θ : BranchingParams) {t₀ : ℝ}
    {πCond : ℕ → ℕ → ℝ} (hπ : ∀ k ≤ W.maxDeg, ∀ i ≤ k, 0 ≤ πCond k i)
    {T : ContactTree} (hord : T.IsTimeOrdered t₀) :
    0 ≤ bayesCondTreeLikelihood W θ t₀ πCond T := by
  have ht₀_nn : 0 ≤ -t₀ := neg_nonneg.mpr (hord.rootTime_ge.trans hord.rootTime_nonpos)
  rw [bayesCondTreeLikelihood_def]
  refine div_nonneg
    (Finset.sum_nonneg fun k hk => mul_nonneg (W.w_nonneg k) (Finset.sum_nonneg fun i₀ hi₀ =>
      let hk_le : k ≤ W.maxDeg := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      let hi₀_le : i₀ ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi₀)
      mul_nonneg (hπ k hk_le i₀ hi₀_le) (treeLikelihood_nonneg W θ hord hk_le hi₀_le)))
    (Finset.sum_nonneg fun k hk => mul_nonneg (W.w_nonneg k) (Finset.sum_nonneg fun i₀ hi₀ =>
      let hk_le : k ≤ W.maxDeg := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      let hi₀_le : i₀ ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi₀)
      mul_nonneg (hπ k hk_le i₀ hi₀_le)
        (sub_nonneg.mpr (randomUnobs_le_one W θ hk_le hi₀_le ht₀_nn))))

/-! ### 3. Nonplanar Topology Invariance (`rem:topology`) and Single-Tip Normalization -/

/-- `subtreeObsDensity` is invariant under arbitrary left/right swaps of daughter subtrees at
internal branching nodes (`SameNonplanarTopology`). -/
theorem subtreeObsDensity_sameNonplanarTopology (W : DegreeDist) (θ : BranchingParams)
    {t₀ : ℝ} {T₁ T₂ : ContactTree} (h : T₁.SameNonplanarTopology T₂)
    (hord : T₁.IsTimeOrdered t₀) {k i : ℕ} (hk : k ≤ W.maxDeg) (hi : i ≤ k)
    {t : ℝ} (ht : -T₁.rootTime ≤ t) :
    subtreeObsDensity W θ T₁ i k t = subtreeObsDensity W θ T₂ i k t := by
  induction h generalizing t₀ k i t with
  | tip _ _ => rfl
  | @branch τ l₁ l₂ r₁ r₂ hl hr ihl ihr =>
    rw [subtreeObsDensity_branch, subtreeObsDensity_branch]
    rcases (ContactTree.isTimeOrdered_branch_iff t₀ τ l₁ r₁).mp hord with ⟨_, hτ0, hl_ord, hr_ord⟩
    have hl_le : -l₁.rootTime ≤ -τ := neg_le_neg hl_ord.rootTime_ge
    have hr_le : -r₁.rootTime ≤ -τ := neg_le_neg hr_ord.rootTime_ge
    refine randomBranchSol_congr_init W θ (fun k' hk' i' hi' => ?_) (neg_nonneg.mpr hτ0) hk hi ht
    rcases lt_or_eq_of_le hi' with hlt | rfl
    · have hl_eq := ihl hl_ord hk' (Nat.succ_le_of_lt hlt) hl_le
      have hr_eq := ihr hr_ord hk' (Nat.succ_le_of_lt hlt) hr_le
      have havg_r : avgNewbornSubtreeObsDensity W θ r₁ (-τ) =
          avgNewbornSubtreeObsDensity W θ r₂ (-τ) := by
        simp only [avgNewbornSubtreeObsDensity_def]
        exact Finset.sum_congr rfl fun ℓ hℓ => by
          rw [ihr hr_ord (Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)) (Nat.zero_le ℓ) hr_le]
      have havg_l : avgNewbornSubtreeObsDensity W θ l₁ (-τ) =
          avgNewbornSubtreeObsDensity W θ l₂ (-τ) := by
        simp only [avgNewbornSubtreeObsDensity_def]
        exact Finset.sum_congr rfl fun ℓ hℓ => by
          rw [ihl hl_ord (Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)) (Nat.zero_le ℓ) hl_le]
      rw [hl_eq, hr_eq, havg_r, havg_l]
    · simp only [BranchingParams.infRate_self, zero_mul]
  | @branch_swap τ l₁ l₂ r₁ r₂ h1 h2 ih1 ih2 =>
    rw [subtreeObsDensity_branch, subtreeObsDensity_branch]
    rcases (ContactTree.isTimeOrdered_branch_iff t₀ τ l₁ r₁).mp hord with ⟨_, hτ0, hl_ord, hr_ord⟩
    have hl_le : -l₁.rootTime ≤ -τ := neg_le_neg hl_ord.rootTime_ge
    have hr_le : -r₁.rootTime ≤ -τ := neg_le_neg hr_ord.rootTime_ge
    refine randomBranchSol_congr_init W θ (fun k' hk' i' hi' => ?_) (neg_nonneg.mpr hτ0) hk hi ht
    rcases lt_or_eq_of_le hi' with hlt | rfl
    · have h1_eq := ih1 hl_ord hk' (Nat.succ_le_of_lt hlt) hl_le
      have h2_eq := ih2 hr_ord hk' (Nat.succ_le_of_lt hlt) hr_le
      have havg_1 : avgNewbornSubtreeObsDensity W θ l₁ (-τ) =
          avgNewbornSubtreeObsDensity W θ r₂ (-τ) := by
        simp only [avgNewbornSubtreeObsDensity_def]
        exact Finset.sum_congr rfl fun ℓ hℓ => by
          rw [ih1 hl_ord (Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)) (Nat.zero_le ℓ) hl_le]
      have havg_2 : avgNewbornSubtreeObsDensity W θ r₁ (-τ) =
          avgNewbornSubtreeObsDensity W θ l₂ (-τ) := by
        simp only [avgNewbornSubtreeObsDensity_def]
        exact Finset.sum_congr rfl fun ℓ hℓ => by
          rw [ih2 hr_ord (Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)) (Nat.zero_le ℓ) hr_le]
      rw [h1_eq, h2_eq, havg_1, havg_2, add_comm]
    · simp only [BranchingParams.infRate_self, zero_mul]

/-- `avgNewbornSubtreeObsDensity` is invariant under `SameNonplanarTopology`. -/
theorem avgNewbornSubtreeObsDensity_sameNonplanarTopology (W : DegreeDist) (θ : BranchingParams)
    {t₀ : ℝ} {T₁ T₂ : ContactTree} (h : T₁.SameNonplanarTopology T₂)
    (hord : T₁.IsTimeOrdered t₀) {t : ℝ} (ht : -T₁.rootTime ≤ t) :
    avgNewbornSubtreeObsDensity W θ T₁ t = avgNewbornSubtreeObsDensity W θ T₂ t := by
  rw [avgNewbornSubtreeObsDensity_def, avgNewbornSubtreeObsDensity_def]
  exact Finset.sum_congr rfl fun ℓ hℓ => by
    rw [subtreeObsDensity_sameNonplanarTopology W θ h hord
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)) (Nat.zero_le ℓ) ht]

/-- `treeLikelihood` depends on the sampled tree only up to `SameNonplanarTopology`
(`rem:topology`). -/
theorem treeLikelihood_sameNonplanarTopology (W : DegreeDist) (θ : BranchingParams)
    {t₀ : ℝ} {T₁ T₂ : ContactTree} (h : T₁.SameNonplanarTopology T₂)
    (hord : T₁.IsTimeOrdered t₀) {i₀ k : ℕ} (hk : k ≤ W.maxDeg) (hi₀ : i₀ ≤ k) :
    treeLikelihood W θ i₀ k t₀ T₁ = treeLikelihood W θ i₀ k t₀ T₂ :=
  subtreeObsDensity_sameNonplanarTopology W θ h hord hk hi₀ (neg_le_neg hord.rootTime_ge)

/-- `condTreeLikelihood` is invariant under `SameNonplanarTopology` (`rem:topology`). -/
theorem condTreeLikelihood_sameNonplanarTopology (W : DegreeDist) (θ : BranchingParams)
    {t₀ : ℝ} {T₁ T₂ : ContactTree} (h : T₁.SameNonplanarTopology T₂)
    (hord : T₁.IsTimeOrdered t₀) (πCond : ℕ → ℕ → ℝ) :
    condTreeLikelihood W θ t₀ πCond T₁ = condTreeLikelihood W θ t₀ πCond T₂ := by
  rw [condTreeLikelihood_def, condTreeLikelihood_def]
  refine Finset.sum_congr rfl fun k hk => ?_
  congr 1; refine Finset.sum_congr rfl fun i₀ hi₀ => ?_
  rw [treeLikelihood_sameNonplanarTopology W θ h hord
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi₀))]

/-- `bayesCondTreeLikelihood` is invariant under `SameNonplanarTopology` (`rem:topology`). -/
theorem bayesCondTreeLikelihood_sameNonplanarTopology (W : DegreeDist) (θ : BranchingParams)
    {t₀ : ℝ} {T₁ T₂ : ContactTree} (h : T₁.SameNonplanarTopology T₂)
    (hord : T₁.IsTimeOrdered t₀) (πCond : ℕ → ℕ → ℝ) :
    bayesCondTreeLikelihood W θ t₀ πCond T₁ = bayesCondTreeLikelihood W θ t₀ πCond T₂ := by
  rw [bayesCondTreeLikelihood_def, bayesCondTreeLikelihood_def]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  congr 1; refine Finset.sum_congr rfl fun i₀ hi₀ => ?_
  rw [treeLikelihood_sameNonplanarTopology W θ h hord
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi₀))]

/-- Normalization of `condTreeLikelihood` at degree `k = 0` (`W = DegreeDist.deterministic 0`)
over all single-tip sampling times `t₁ ∈ [t₀, 0]`: conditioned on `n > 0` and type `j = 0`,
the conditional density integrates to `1`. -/
theorem integral_condTreeLikelihood_single_tip_zero_deg (θ : BranchingParams) (hσ : 0 < θ.σ)
    {t₀ : ℝ} (ht₀ : t₀ < 0) (πCond : ℕ → ℕ → ℝ) (hπ : πCond 0 0 = 1) :
    ∫ t₁ in t₀..0,
      condTreeLikelihood (DegreeDist.deterministic 0) θ t₀ πCond (.tip t₁ 0) = 1 := by
  have hk0 : (0 : ℕ) ≤ (DegreeDist.deterministic 0).maxDeg := by
    rw [DegreeDist.deterministic_maxDeg]
  have hE_eq : 1 - randomUnobs (DegreeDist.deterministic 0) θ 0 0 (-t₀) =
      (θ.σ / θ.γ) * (1 - Real.exp (θ.γ * t₀)) := by
    rw [randomUnobs_sat (DegreeDist.deterministic 0) θ hk0 (neg_nonneg.mpr ht₀.le),
      fixedUnobsSat_def]
    have hγne : θ.γ ≠ 0 := θ.γ_ne_zero
    have h1 : (1 : ℝ) = θ.μ / θ.γ + θ.σ / θ.γ := by
      rw [← add_div, ← BranchingParams.γ_def, div_self hγne]
    rw [show -θ.γ * -t₀ = θ.γ * t₀ by ring]
    linarith [h1]
  let Dden : ℝ := 1 - Real.exp (θ.γ * t₀)
  have hDden_pos : 0 < Dden :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg θ.γ_pos ht₀))
  have hDden_ne : Dden ≠ 0 := hDden_pos.ne'
  let g' : ℝ → ℝ := fun t₁ => (θ.γ * Real.exp (θ.γ * (t₀ - t₁))) / Dden
  have hcongr : ∀ t₁ ∈ uIcc t₀ 0,
      condTreeLikelihood (DegreeDist.deterministic 0) θ t₀ πCond (.tip t₁ 0) = g' t₁ := by
    intro t₁ ht₁
    rw [uIcc_of_le ht₀.le] at ht₁
    rw [condTreeLikelihood_def, DegreeDist.deterministic_maxDeg]
    simp only [zero_add, Finset.sum_range_one, DegreeDist.deterministic_w_self, one_mul, hπ,
      treeLikelihood_single_tip]
    rw [randomObsDensity_sat (DegreeDist.deterministic 0) θ 0 (neg_nonneg.mpr ht₁.2) hk0
        (neg_le_neg ht₁.1), fixedObsDensitySat_def, BranchingParams.exitRate_self,
      typeIndicator_self, mul_one, hE_eq]
    have hσne : θ.σ ≠ 0 := hσ.ne'
    have hγne : θ.γ ≠ 0 := θ.γ_ne_zero
    rw [show -θ.γ * (-t₀ - -t₁) = θ.γ * (t₀ - t₁) by ring]
    dsimp only [g', Dden]
    field_simp [hσne, hγne, hDden_ne]
  rw [intervalIntegral.integral_congr hcongr]
  let F : ℝ → ℝ := fun t₁ => -(Real.exp (θ.γ * (t₀ - t₁)) / Dden)
  have hF_deriv : ∀ t₁ : ℝ, HasDerivAt F (g' t₁) t₁ := fun t₁ => by
    have hlin : HasDerivAt (fun u : ℝ => θ.γ * (t₀ - u)) (θ.γ * (0 - 1)) t₁ :=
      ((hasDerivAt_const t₁ t₀).sub (hasDerivAt_id t₁)).const_mul θ.γ
    refine ((hlin.exp).div_const Dden).neg.congr_deriv ?_
    dsimp only [g']; ring
  have hF_cont : ContinuousOn F (Icc t₀ 0) :=
    (continuous_iff_continuousAt.mpr fun t₁ => (hF_deriv t₁).continuousAt).continuousOn
  have hg'_cont : Continuous g' :=
    ((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub continuous_id)))).div_const Dden)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := F) ht₀.le hF_cont
    (fun t₁ _ => hF_deriv t₁) (hg'_cont.intervalIntegrable t₀ 0)
  rw [hftc]
  dsimp only [F]
  simp only [sub_zero, sub_self, mul_zero, Real.exp_zero]
  have hnum : -(Real.exp (θ.γ * t₀) / Dden) - -(1 / Dden) = Dden / Dden := by
    dsimp only [Dden]; ring
  rw [hnum, div_self hDden_ne]

/-! ### 4. Exponential Upper Bound for `randomObsDensity` -/

private abbrev SupportedPair (W : DegreeDist) : Type :=
  {p : ℕ × ℕ // p.2 ≤ W.maxDeg ∧ p.1 ≤ p.2}

private instance instNonemptySupportedPair (W : DegreeDist) : Nonempty (SupportedPair W) :=
  ⟨⟨(0, 0), Nat.zero_le _, le_rfl⟩⟩

private instance instFintypeSupportedPair (W : DegreeDist) : Fintype (SupportedPair W) :=
  Fintype.ofInjective
    (fun p : SupportedPair W =>
      (⟨p.1.1, Nat.lt_succ_of_le (p.2.2.trans p.2.1)⟩, ⟨p.1.2, Nat.lt_succ_of_le p.2.1⟩) :
      SupportedPair W → Fin (W.maxDeg + 1) × Fin (W.maxDeg + 1))
    fun p q h => by
      rcases p with ⟨⟨_, _⟩, _⟩; rcases q with ⟨⟨_, _⟩, _⟩
      simp only [Prod.mk.injEq, Fin.mk.injEq] at h
      exact Subtype.ext (Prod.ext h.1 h.2)

private theorem hasDerivAt_exp_mul''' (c t : ℝ) :
    HasDerivAt (fun u => Real.exp (c * u)) (c * Real.exp (c * t)) t := by
  have h : HasDerivAt (fun u => Real.exp (c * u)) (Real.exp (c * t) * c) t := by
    simpa using ((hasDerivAt_id t).const_mul c).exp
  convert h using 1; ring

private theorem infRate_le_maxDeg_mul'' (θ : BranchingParams) {k i n : ℕ} (hk : k ≤ n) :
    θ.infRate k i ≤ (n : ℝ) * θ.β := by
  rw [BranchingParams.infRate_def]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((Nat.sub_le k i).trans hk)) θ.β_nonneg

/-- Exponential upper bound `randomObsDensity W θ j τ i k t ≤ θ.σ * exp ((2 * maxDeg * β + 1) *
(t - τ))` for `0 ≤ τ ≤ t` and `i ≤ k ≤ W.maxDeg`, proved via `forall_le_zero_of_fin_ode_max`. -/
theorem randomObsDensity_le_sigma_exp (W : DegreeDist) (θ : BranchingParams) (j : ℕ)
    {τ : ℝ} (hτ : 0 ≤ τ) {k i : ℕ} (hk : k ≤ W.maxDeg) (hi : i ≤ k)
    {t : ℝ} (ht : τ ≤ t) :
    randomObsDensity W θ j τ i k t ≤
      θ.σ * Real.exp ((2 * (W.maxDeg : ℝ) * θ.β + 1) * (t - τ)) := by
  let T := t - τ
  have hT : 0 ≤ T := sub_nonneg.mpr ht
  let L : ℝ := 2 * (W.maxDeg : ℝ) * θ.β + 1
  let D := randomObsDensity W θ j τ
  let E := randomUnobs W θ
  let f : SupportedPair W → ℝ → ℝ := fun p s => Real.exp (-L * s) * D p.1.1 p.1.2 (τ + s) - θ.σ
  let f' : SupportedPair W → ℝ → ℝ := fun p s =>
    (-L * Real.exp (-L * s)) * D p.1.1 p.1.2 (τ + s) + Real.exp (-L * s) *
      (-θ.exitRate p.1.2 p.1.1 * D p.1.1 p.1.2 (τ + s) +
        θ.infRate p.1.2 p.1.1 * avgNewbornUnobs W E (τ + s) * D (p.1.1 + 1) p.1.2 (τ + s) +
        θ.infRate p.1.2 p.1.1 * E (p.1.1 + 1) p.1.2 (τ + s) * avgNewbornObsDensity W D (τ + s))
  have hmap : MapsTo (fun u : ℝ => τ + u) (Icc 0 T) (Ici τ) := fun _ hu =>
    le_add_of_nonneg_right hu.1
  have hle := forall_le_zero_of_fin_ode_max (f := f) (f' := f') hT
    (fun p => (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
      ((randomObsDensity_continuousOn W θ j hτ p.2.1 (Nat.le_succ_of_le p.2.2)).comp
        (continuousOn_const.add continuousOn_id) hmap)).sub continuousOn_const)
    (fun p s hs => by
      have hd : HasDerivAt (fun u : ℝ => D p.1.1 p.1.2 (τ + u)) _ s :=
        (randomObsDensity_hasDerivAt W θ j hτ p.2.1 p.2.2 (by linarith [hs.1])).comp s
          (by simpa using (hasDerivAt_id s).const_add τ)
      exact (((hasDerivAt_exp_mul''' (-L) s).mul hd).sub_const θ.σ).congr_deriv
        (by dsimp only [f', D, E]; ring))
    (fun p => by
      dsimp only [f, D]
      rw [mul_zero, Real.exp_zero, one_mul, add_zero,
        randomObsDensity_at_tau W θ j hτ p.2.1 p.2.2]
      have h1 : θ.σ * typeIndicator p.1.1 j ≤ θ.σ := by
        simpa using mul_le_mul_of_nonneg_left (typeIndicator_le_one p.1.1 j) θ.σ_nonneg
      linarith)
    (fun p s hs hpos hmax => by
      set i' := p.1.1; set k' := p.1.2; set M := Real.exp (-L * s) * D i' k' (τ + s)
      have hτs : 0 ≤ τ + s := by linarith [hτ, hs.1]
      have hM_pos : 0 < M := by change 0 < M - θ.σ at hpos; linarith [θ.σ_nonneg]
      have hmax_M : ∀ q : SupportedPair W, Real.exp (-L * s) * D q.1.1 q.1.2 (τ + s) ≤ M :=
        fun q => by have hq := hmax q; change _ - θ.σ ≤ M - θ.σ at hq; linarith
      have hnonlin : Real.exp (-L * s) *
          (θ.infRate k' i' * avgNewbornUnobs W E (τ + s) * D (i' + 1) k' (τ + s) +
            θ.infRate k' i' * E (i' + 1) k' (τ + s) * avgNewbornObsDensity W D (τ + s)) ≤
          2 * (W.maxDeg : ℝ) * θ.β * M := by
        rcases Nat.eq_or_lt_of_le (p.2.2 : i' ≤ k') with hmk | hmlt
        · rw [show i' = k' from hmk, BranchingParams.infRate_self]
          simp only [zero_mul, add_zero, mul_zero]
          exact mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) θ.β_nonneg)
            hM_pos.le
        · have havgE_le := randomUnobs_avgNewborn_le_one W θ hτs
          have hE1_le := randomUnobs_le_one W θ p.2.1 (Nat.succ_le_of_lt hmlt) hτs
          have hD1_nn : 0 ≤ D (i' + 1) k' (τ + s) :=
            randomObsDensity_nonneg W θ j hτ p.2.1 (Nat.succ_le_of_lt hmlt) (by linarith [hs.1])
          have havgD_nn : 0 ≤ avgNewbornObsDensity W D (τ + s) :=
            avgNewbornObsDensity_nonneg W fun ℓ hℓ =>
              randomObsDensity_nonneg W θ j hτ hℓ (Nat.zero_le ℓ) (by linarith [hs.1])
          have h1 : avgNewbornUnobs W E (τ + s) *
              (Real.exp (-L * s) * D (i' + 1) k' (τ + s)) ≤ M := by
            calc _ ≤ 1 * (Real.exp (-L * s) * D (i' + 1) k' (τ + s)) :=
                  mul_le_mul_of_nonneg_right havgE_le (mul_nonneg (Real.exp_nonneg _) hD1_nn)
              _ ≤ M := by simpa using hmax_M ⟨(i' + 1, k'), p.2.1, Nat.succ_le_of_lt hmlt⟩
          have havgD_le : Real.exp (-L * s) * avgNewbornObsDensity W D (τ + s) ≤ M := by
            rw [avgNewbornObsDensity_def, Finset.mul_sum]
            calc _ ≤ ∑ ℓ ∈ Finset.range (W.maxDeg + 1), W.w ℓ * M :=
                  Finset.sum_le_sum fun ℓ hℓ => by
                    have hℓ' : ℓ ≤ W.maxDeg := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)
                    rw [show Real.exp (-L * s) * (W.w ℓ * D 0 ℓ (τ + s)) =
                        W.w ℓ * (Real.exp (-L * s) * D 0 ℓ (τ + s)) by ring]
                    exact mul_le_mul_of_nonneg_left (hmax_M ⟨(0, ℓ), hℓ', Nat.zero_le ℓ⟩)
                      (W.w_nonneg ℓ)
              _ = M := by rw [← Finset.sum_mul, W.w_sum_one, one_mul]
          have h2 : E (i' + 1) k' (τ + s) *
              (Real.exp (-L * s) * avgNewbornObsDensity W D (τ + s)) ≤ M := by
            calc _ ≤ 1 * (Real.exp (-L * s) * avgNewbornObsDensity W D (τ + s)) :=
                  mul_le_mul_of_nonneg_right hE1_le (mul_nonneg (Real.exp_nonneg _) havgD_nn)
              _ ≤ M := by simpa using havgD_le
          rw [show Real.exp (-L * s) *
              (θ.infRate k' i' * avgNewbornUnobs W E (τ + s) * D (i' + 1) k' (τ + s) +
                θ.infRate k' i' * E (i' + 1) k' (τ + s) * avgNewbornObsDensity W D (τ + s)) =
              θ.infRate k' i' * (avgNewbornUnobs W E (τ + s) *
                  (Real.exp (-L * s) * D (i' + 1) k' (τ + s)) +
                E (i' + 1) k' (τ + s) * (Real.exp (-L * s) * avgNewbornObsDensity W D (τ + s))) by
            ring]
          have hdeg : θ.infRate k' i' ≤ (W.maxDeg : ℝ) * θ.β :=
            infRate_le_maxDeg_mul'' θ p.2.1
          calc _ ≤ θ.infRate k' i' * (2 * M) :=
                mul_le_mul_of_nonneg_left (by linarith) (θ.infRate_nonneg k' i')
            _ ≤ ((W.maxDeg : ℝ) * θ.β) * (2 * M) := mul_le_mul_of_nonneg_right hdeg (by linarith)
            _ = 2 * (W.maxDeg : ℝ) * θ.β * M := by ring
      have hexit : 0 < θ.exitRate k' i' := θ.exitRate_pos k' i'
      rw [show f' p s = -(θ.exitRate k' i' + L) * M + Real.exp (-L * s) *
          (θ.infRate k' i' * avgNewbornUnobs W E (τ + s) * D (i' + 1) k' (τ + s) +
            θ.infRate k' i' * E (i' + 1) k' (τ + s) * avgNewbornObsDensity W D (τ + s)) by
        dsimp only [f', M, i', k']; ring]
      dsimp only [L]; nlinarith)
    ⟨(i, k), hk, hi⟩ T (right_mem_Icc.mpr hT)
  dsimp only [f] at hle
  rw [show τ + T = t by dsimp only [T]; ring] at hle
  have h1 : Real.exp (-L * T) * D i k t ≤ θ.σ := by linarith
  calc D i k t = Real.exp (L * T) * (Real.exp (-L * T) * D i k t) := by
        rw [← mul_assoc, ← Real.exp_add]; simp
    _ ≤ Real.exp (L * T) * θ.σ := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = θ.σ * Real.exp (L * T) := by ring

end Papers.arxiv_2606_19405
