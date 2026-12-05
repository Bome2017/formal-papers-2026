module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dildar Ali, Abishek Salaria, Ansh Jasrotia,
   Suman Banerjee, "Tag-specific Regret Minimization Problem in Outdoor Advertising",
   arXiv:2603.06405, https://arxiv.org/abs/2603.06405. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Submodular.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.Sigma
public import TauCeti.Order.Lattice.Submodular
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mathematical Model for Tag-Specific Regret Minimization in Outdoor Advertising

This module formalizes Section 3 (Definitions 1–7 and Lemma 1) and Example 1 (Section 1) of
Dildar Ali, Abishek Salaria, Ansh Jasrotia, and Suman Banerjee,
*Tag-specific Regret Minimization Problem in Outdoor Advertising* (`arXiv:2603.06405`).

## Main definitions

* `Papers.arxiv_2603_06405.TrajectoryRecord`, `BillboardRecord`, `SlotDatabase`:
  Section 3.1 database structures.
* `Papers.arxiv_2603_06405.slotInfluence`: Definition 1 (`Def:Inf_slot`, `Eq:inf`),
  `I(S) = ∑ u ∈ U, (1 - ∏ b ∈ S, (1 - Pr(u, b)))`.
* `Papers.arxiv_2603_06405.tagInfluenceProb`: Definition 2 (`Def:Tagprobability`,
  `Eq:Tagspecificprobability`), `Pr(u | T') = 1 - ∏ x ∈ T', (1 - Pr(u | x))`.
* `Papers.arxiv_2603_06405.tagSlotInfluence`: Definition 3 (`Def:TSIBS`, `Eq:TSIBS`),
  `I(S | T') = ∑ u ∈ U, (1 - ∏ b ∈ S, (1 - Pr(u, b | T')))`.
* `Papers.arxiv_2603_06405.advertiserRegret`: Definition 4 (`Def:Regret-model`).
* `Papers.arxiv_2603_06405.TRMOAModel`, `IsDisjointAllocation`, `IsFeasibleAllocation`
  (Definition 5, `Def:FA`), `totalRegret` (Definition 6, `Def:TR`), and `optRegret`
  (Definition 7, `Def:Problem`).

## Main results

* `Papers.arxiv_2603_06405.slotInfluence_nonneg`, `slotInfluence_monotone`,
  `slotInfluence_submodular`, `slotInfluence_tauCetiSubmodular`: Lemma 1 (`lem:inf`).
* `Papers.arxiv_2603_06405.tagSlotInfluence_nonneg`, `tagSlotInfluence_monotone`,
  `tagSlotInfluence_submodular`, `tagSlotInfluence_eq_sum_of_disjoint_users`:
  analogous properties for tag-specific influence and disjoint-user additivity.
* `Papers.arxiv_2603_06405.advertiserRegret_nonneg`, `advertiserRegret_eq_zero_iff`,
  `advertiserRegret_antitone_delta`, `advertiserRegret_not_monotone_antitone_submodular`,
  `advertiserRegret_not_supermodular`: regret non-negativity, zero characterization,
  `δ`-monotonicity, and non-monotonicity/non-submodularity (Abstract).
* `Papers.arxiv_2603_06405.TRMOAModel.exists_optimal_allocation`: existence of an optimal
  pairwise-disjoint allocation attaining `optRegret` (Definition 7).
* `Papers.arxiv_2603_06405.example1_strategy2_lt_strategy1_iff`: exact verification of Example 1
  (`Exalmpe:1`), showing `R(Strategy II) < R(Strategy I) ↔ δ < 110 / 117` (in particular at the
  default `δ = 1 / 2`).
-/

public section

namespace Papers.arxiv_2603_06405

open Finset

/-! ## Section 3.1: Trajectory, Billboard, and Tag Database -/

/-- A trajectory record `(users, loc, [tStart, tEnd])` in the trajectory database `𝒟`
(Section 3.1). -/
@[ext]
structure TrajectoryRecord (υ Loc τ₀ : Type*) where
  /-- Individuals present in this trajectory record. -/
  users : Finset υ
  /-- Location of the observation. -/
  loc : Loc
  /-- Start time of the observation interval. -/
  tStart : τ₀
  /-- End time of the observation interval. -/
  tEnd : τ₀

/-- A billboard record `(billboardId, loc, slotDuration, cost)` in the billboard database `ℬ`
(Section 3.1). -/
@[ext]
structure BillboardRecord (ι Loc : Type*) where
  /-- Unique identifier of the billboard. -/
  billboardId : ι
  /-- Location of the billboard. -/
  loc : Loc
  /-- Duration of each display slot on the billboard. -/
  slotDuration : ℝ
  /-- Rental cost per display slot. -/
  cost : ℝ

/-- Set of all individuals appearing in at least one tuple of a trajectory database `𝒟`
(Section 3.1: `𝒰 = ⋃_{t ∈ 𝒟} t_u`). -/
def trajectoryUsers {υ Loc τ₀ : Type*} [DecidableEq υ]
    (D : Finset (TrajectoryRecord υ Loc τ₀)) : Finset υ :=
  D.biUnion TrajectoryRecord.users

/-- Set of all locations appearing in at least one tuple of a trajectory database `𝒟`
(Section 3.1). -/
def trajectoryLocations {υ Loc τ₀ : Type*} [DecidableEq Loc]
    (D : Finset (TrajectoryRecord υ Loc τ₀)) : Finset Loc :=
  D.image TrajectoryRecord.loc

/-- A slot database formed from `k` billboards partitioned into `numTimeSlots` uniform slots of
duration `Δ` (Section 3.1: `|ℬ𝒮| = k · (T / Δ)`). -/
@[ext]
structure SlotDatabase (ι : Type*) where
  /-- Active billboards. -/
  billboards : Finset ι
  /-- Number of uniform time intervals `T / Δ`. -/
  numTimeSlots : ℕ

/-- The Cartesian set of billboard slots `(b, j)` for `b ∈ billboards` and `j < numTimeSlots`. -/
def SlotDatabase.slots {ι : Type*} (db : SlotDatabase ι) : Finset (ι × Fin db.numTimeSlots) :=
  db.billboards ×ˢ Finset.univ

/-- The total number of billboard slots equals `#billboards * numTimeSlots`
(Section 3.1: `h = k · (T / Δ)`). -/
theorem SlotDatabase.card_slots {ι : Type*} (db : SlotDatabase ι) :
    db.slots.card = db.billboards.card * db.numTimeSlots := by
  simp [SlotDatabase.slots]

/-! ## Core Complement-Product Submodularity Lemma -/

section ProductComplement

variable {α : Type*}

/-- Single-user influence probability `1 - ∏ x ∈ S, (1 - p x)` for element probabilities `p`. -/
def unionProb (p : α → ℝ) (S : Finset α) : ℝ :=
  1 - ∏ x ∈ S, (1 - p x)

@[simp]
theorem unionProb_empty (p : α → ℝ) : unionProb p ∅ = 0 := by
  simp [unionProb]

@[simp]
theorem unionProb_singleton (p : α → ℝ) (x : α) : unionProb p {x} = p x := by
  simp [unionProb]

private theorem prod_one_sub_nonneg {p : α → ℝ} (hp1 : ∀ x, p x ≤ 1) (S : Finset α) :
    0 ≤ ∏ x ∈ S, (1 - p x) :=
  Finset.prod_nonneg fun x _ => sub_nonneg.mpr (hp1 x)

private theorem prod_one_sub_le_one {p : α → ℝ} (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∀ x, p x ≤ 1)
    (S : Finset α) : ∏ x ∈ S, (1 - p x) ≤ 1 :=
  Finset.prod_le_one₀ (fun x _ => sub_nonneg.mpr (hp1 x))
    (fun x _ => sub_le_self 1 (hp0 x))

/-- `unionProb p S` is non-negative when all `p x ∈ [0, 1]`. -/
theorem unionProb_nonneg {p : α → ℝ} (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∀ x, p x ≤ 1)
    (S : Finset α) : 0 ≤ unionProb p S :=
  sub_nonneg.mpr (prod_one_sub_le_one hp0 hp1 S)

/-- `unionProb p S` is at most `1` when all `p x ≤ 1`. -/
theorem unionProb_le_one {p : α → ℝ} (hp1 : ∀ x, p x ≤ 1) (S : Finset α) :
    unionProb p S ≤ 1 :=
  sub_le_self 1 (prod_one_sub_nonneg hp1 S)

/-- `unionProb p` is monotone when all `p x ∈ [0, 1]`. -/
theorem unionProb_monotone {p : α → ℝ} (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∀ x, p x ≤ 1) :
    Monotone (unionProb p) := by
  intro A B hAB
  classical
  have hprod : ∏ x ∈ B, (1 - p x) ≤ ∏ x ∈ A, (1 - p x) := by
    rw [← Finset.union_sdiff_of_subset hAB,
      Finset.prod_union Finset.disjoint_sdiff]
    exact mul_le_of_le_one_right (prod_one_sub_nonneg hp1 A)
      (prod_one_sub_le_one hp0 hp1 (B \ A))
  unfold unionProb
  linarith

/-- Exact algebraic identity behind submodularity of `unionProb`:
`(unionProb p A + unionProb p B) - (unionProb p (A ∪ B) + unionProb p (A ∩ B))` factors as a
product of three non-negative terms. -/
theorem unionProb_submodular_identity [DecidableEq α] (p : α → ℝ) (A B : Finset α) :
    (unionProb p A + unionProb p B) - (unionProb p (A ∪ B) + unionProb p (A ∩ B)) =
      (∏ x ∈ A ∩ B, (1 - p x)) *
        (1 - ∏ x ∈ A \ B, (1 - p x)) *
        (1 - ∏ x ∈ B \ A, (1 - p x)) := by
  have hA : A = (A \ B) ∪ (A ∩ B) := (Finset.sdiff_union_inter A B).symm
  have hB : B = (B \ A) ∪ (A ∩ B) := by
    rw [Finset.inter_comm]
    exact (Finset.sdiff_union_inter B A).symm
  have hU : A ∪ B = ((A \ B) ∪ (A ∩ B)) ∪ (B \ A) := by
    rw [← hA, Finset.union_sdiff_self_eq_union]
  have hd1 : Disjoint (A \ B) (A ∩ B) := Finset.disjoint_sdiff_inter A B
  have hd2 : Disjoint (B \ A) (A ∩ B) := by
    rw [Finset.inter_comm]
    exact Finset.disjoint_sdiff_inter B A
  have hd3 : Disjoint ((A \ B) ∪ (A ∩ B)) (B \ A) := by
    rw [← hA]
    exact Finset.disjoint_sdiff
  have hpA : ∏ x ∈ A, (1 - p x) = (∏ x ∈ A \ B, (1 - p x)) * (∏ x ∈ A ∩ B, (1 - p x)) := by
    conv_lhs => rw [hA]
    exact Finset.prod_union hd1
  have hpB : ∏ x ∈ B, (1 - p x) = (∏ x ∈ B \ A, (1 - p x)) * (∏ x ∈ A ∩ B, (1 - p x)) := by
    conv_lhs => rw [hB]
    exact Finset.prod_union hd2
  have hpU : ∏ x ∈ A ∪ B, (1 - p x) =
      (∏ x ∈ A \ B, (1 - p x)) * (∏ x ∈ A ∩ B, (1 - p x)) * (∏ x ∈ B \ A, (1 - p x)) := by
    conv_lhs => rw [hU]
    rw [Finset.prod_union hd3, Finset.prod_union hd1]
  unfold unionProb
  rw [hpA, hpB, hpU]
  ring

/-- `unionProb p` is submodular (`Cslib.Algorithms.Lean.Submodular.IsSubmodular`) when all
`p x ∈ [0, 1]`. -/
theorem unionProb_submodular [DecidableEq α] {p : α → ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∀ x, p x ≤ 1) :
    Cslib.Algorithms.Lean.Submodular.IsSubmodular (unionProb p) := by
  intro A B
  have h1 : 0 ≤ ∏ x ∈ A ∩ B, (1 - p x) := prod_one_sub_nonneg hp1 (A ∩ B)
  have h2 : 0 ≤ 1 - ∏ x ∈ A \ B, (1 - p x) :=
    sub_nonneg.mpr (prod_one_sub_le_one hp0 hp1 (A \ B))
  have h3 : 0 ≤ 1 - ∏ x ∈ B \ A, (1 - p x) :=
    sub_nonneg.mpr (prod_one_sub_le_one hp0 hp1 (B \ A))
  have hdiff : 0 ≤ (unionProb p A + unionProb p B) -
      (unionProb p (A ∪ B) + unionProb p (A ∩ B)) := by
    rw [unionProb_submodular_identity]
    positivity
  linarith

/-- If `p` is supported on at most one element `x₀` (i.e., `p x = 0` for all `x ≠ x₀`), then
`unionProb p S = if x₀ ∈ S then p x₀ else 0`. -/
theorem unionProb_eq_ite_of_support_singleton {p : α → ℝ} {x₀ : α}
    (hsupp : ∀ x, x ≠ x₀ → p x = 0) (S : Finset α) [Decidable (x₀ ∈ S)] :
    unionProb p S = if x₀ ∈ S then p x₀ else 0 := by
  classical
  unfold unionProb
  by_cases hx₀ : x₀ ∈ S
  · rw [ite_eq_left hx₀, ← Finset.mul_prod_erase S (fun x => 1 - p x) hx₀]
    have hrest : ∏ x ∈ S.erase x₀, (1 - p x) = 1 :=
      Finset.prod_eq_one fun x hx => by
        rw [hsupp x (Finset.ne_of_mem_erase hx), sub_zero]
    rw [hrest, mul_one, sub_sub_cancel]
  · rw [ite_eq_right hx₀]
    have hall : ∏ x ∈ S, (1 - p x) = 1 :=
      Finset.prod_eq_one fun x hx => by
        rw [hsupp x (fun h => hx₀ (h ▸ hx)), sub_zero]
    rw [hall, sub_self]

end ProductComplement

/-! ## Section 3.2: Billboard Slot Influence and Tag-Specific Influence (Definitions 1–3) -/

section Influence

variable {υ β τ : Type*}

/-- **Definition 1 (Billboard Slot Influence, `Def:Inf_slot`, `Eq:inf`)**:
`I(S) = ∑ u ∈ U, (1 - ∏ b ∈ S, (1 - Pr(u, b)))`. -/
def slotInfluence (U : Finset υ) (pr : υ → β → ℝ) (S : Finset β) : ℝ :=
  ∑ u ∈ U, unionProb (pr u) S

/-- `slotInfluence` expands to the paper's Equation 1 (`Eq:inf`). -/
theorem slotInfluence_eq (U : Finset υ) (pr : υ → β → ℝ) (S : Finset β) :
    slotInfluence U pr S = ∑ u ∈ U, (1 - ∏ b ∈ S, (1 - pr u b)) := by
  rfl

@[simp]
theorem slotInfluence_empty (U : Finset υ) (pr : υ → β → ℝ) :
    slotInfluence U pr ∅ = 0 := by
  simp [slotInfluence]

/-- **Lemma 1 (`lem:inf`), part 1 (Non-negativity)**:
`I(S) ≥ 0` whenever all influence probabilities lie in `[0, 1]`. -/
theorem slotInfluence_nonneg (U : Finset υ) {pr : υ → β → ℝ}
    (hp0 : ∀ u ∈ U, ∀ b, 0 ≤ pr u b) (hp1 : ∀ u ∈ U, ∀ b, pr u b ≤ 1)
    (S : Finset β) : 0 ≤ slotInfluence U pr S :=
  Finset.sum_nonneg fun u hu => unionProb_nonneg (hp0 u hu) (hp1 u hu) S

/-- **Lemma 1 (`lem:inf`), part 2 (Monotonicity)**:
`I(·)` is monotone whenever all influence probabilities lie in `[0, 1]`. -/
theorem slotInfluence_monotone (U : Finset υ) {pr : υ → β → ℝ}
    (hp0 : ∀ u ∈ U, ∀ b, 0 ≤ pr u b) (hp1 : ∀ u ∈ U, ∀ b, pr u b ≤ 1) :
    Monotone (slotInfluence U pr) := by
  intro A B hAB
  exact Finset.sum_le_sum fun u hu => unionProb_monotone (hp0 u hu) (hp1 u hu) hAB

/-- **Lemma 1 (`lem:inf`), part 3 (Submodularity, Cslib interface)**:
`I(·)` is submodular whenever all influence probabilities lie in `[0, 1]`. -/
theorem slotInfluence_submodular [DecidableEq β] (U : Finset υ) {pr : υ → β → ℝ}
    (hp0 : ∀ u ∈ U, ∀ b, 0 ≤ pr u b) (hp1 : ∀ u ∈ U, ∀ b, pr u b ≤ 1) :
    Cslib.Algorithms.Lean.Submodular.IsSubmodular (slotInfluence U pr) :=
  Cslib.Algorithms.Lean.Submodular.isSubmodular_sum U fun u hu =>
    unionProb_submodular (hp0 u hu) (hp1 u hu)

/-- **Lemma 1 (`lem:inf`), part 3 (Submodularity, TauCeti lattice interface)**:
`I(·)` satisfies `TauCeti.IsSubmodular` whenever all influence probabilities lie in `[0, 1]`. -/
theorem slotInfluence_tauCetiSubmodular [DecidableEq β] (U : Finset υ) {pr : υ → β → ℝ}
    (hp0 : ∀ u ∈ U, ∀ b, 0 ≤ pr u b) (hp1 : ∀ u ∈ U, ∀ b, pr u b ≤ 1) :
    TauCeti.IsSubmodular (slotInfluence U pr) :=
  (TauCeti.isSubmodular_def _).mpr fun A B => slotInfluence_submodular U hp0 hp1 A B

/-- **Lemma 1 (`lem:inf`), bundled**: `I(·)` is non-negative, monotone, and submodular, with
`I(∅) = 0`. -/
theorem lemma1_slotInfluence_properties [DecidableEq β] (U : Finset υ) {pr : υ → β → ℝ}
    (hp0 : ∀ u ∈ U, ∀ b, 0 ≤ pr u b) (hp1 : ∀ u ∈ U, ∀ b, pr u b ≤ 1) :
    slotInfluence U pr ∅ = 0 ∧
      (∀ S, 0 ≤ slotInfluence U pr S) ∧
      Monotone (slotInfluence U pr) ∧
      Cslib.Algorithms.Lean.Submodular.IsSubmodular (slotInfluence U pr) :=
  ⟨slotInfluence_empty U pr, slotInfluence_nonneg U hp0 hp1,
    slotInfluence_monotone U hp0 hp1, slotInfluence_submodular U hp0 hp1⟩

/-- **Definition 2 (Tag-Specific Influence, `Def:Tagprobability`, `Eq:Tagspecificprobability`)**:
`Pr(u | T') = 1 - ∏ x ∈ T', (1 - Pr(u | x))`. -/
def tagInfluenceProb (prTag : υ → τ → ℝ) (u : υ) (T' : Finset τ) : ℝ :=
  unionProb (prTag u) T'

/-- `tagInfluenceProb` expands to Equation 2 (`Eq:Tagspecificprobability`). -/
theorem tagInfluenceProb_eq (prTag : υ → τ → ℝ) (u : υ) (T' : Finset τ) :
    tagInfluenceProb prTag u T' = 1 - ∏ x ∈ T', (1 - prTag u x) := by
  rfl

@[simp]
theorem tagInfluenceProb_empty (prTag : υ → τ → ℝ) (u : υ) :
    tagInfluenceProb prTag u ∅ = 0 :=
  unionProb_empty (prTag u)

/-- Non-negativity of `Pr(u | T')`. -/
theorem tagInfluenceProb_nonneg {prTag : υ → τ → ℝ} {u : υ}
    (hp0 : ∀ x, 0 ≤ prTag u x) (hp1 : ∀ x, prTag u x ≤ 1) (T' : Finset τ) :
    0 ≤ tagInfluenceProb prTag u T' :=
  unionProb_nonneg hp0 hp1 T'

/-- Upper bound `Pr(u | T') ≤ 1`. -/
theorem tagInfluenceProb_le_one {prTag : υ → τ → ℝ} {u : υ}
    (hp1 : ∀ x, prTag u x ≤ 1) (T' : Finset τ) :
    tagInfluenceProb prTag u T' ≤ 1 :=
  unionProb_le_one hp1 T'

/-- Monotonicity of `T' ↦ Pr(u | T')`. -/
theorem tagInfluenceProb_monotone {prTag : υ → τ → ℝ} {u : υ}
    (hp0 : ∀ x, 0 ≤ prTag u x) (hp1 : ∀ x, prTag u x ≤ 1) :
    Monotone (tagInfluenceProb prTag u) :=
  unionProb_monotone hp0 hp1

/-- Submodularity of `T' ↦ Pr(u | T')`. -/
theorem tagInfluenceProb_submodular [DecidableEq τ] {prTag : υ → τ → ℝ} {u : υ}
    (hp0 : ∀ x, 0 ≤ prTag u x) (hp1 : ∀ x, prTag u x ≤ 1) :
    Cslib.Algorithms.Lean.Submodular.IsSubmodular (tagInfluenceProb prTag u) :=
  unionProb_submodular hp0 hp1

/-- Aggregate tag influence `I(T') = ∑ u ∈ U, Pr(u | T')` over trajectory users (used in Section
4.1, Algorithm 1 `AITS`). -/
def totalTagInfluence (U : Finset υ) (prTag : υ → τ → ℝ) (T' : Finset τ) : ℝ :=
  ∑ u ∈ U, tagInfluenceProb prTag u T'

@[simp]
theorem totalTagInfluence_empty (U : Finset υ) (prTag : υ → τ → ℝ) :
    totalTagInfluence U prTag ∅ = 0 := by
  simp [totalTagInfluence]

/-- Non-negativity of aggregate tag influence `I(T')`. -/
theorem totalTagInfluence_nonneg (U : Finset υ) {prTag : υ → τ → ℝ}
    (hp0 : ∀ u ∈ U, ∀ x, 0 ≤ prTag u x) (hp1 : ∀ u ∈ U, ∀ x, prTag u x ≤ 1)
    (T' : Finset τ) : 0 ≤ totalTagInfluence U prTag T' :=
  Finset.sum_nonneg fun u hu => tagInfluenceProb_nonneg (hp0 u hu) (hp1 u hu) T'

/-- Monotonicity of aggregate tag influence `I(T')`. -/
theorem totalTagInfluence_monotone (U : Finset υ) {prTag : υ → τ → ℝ}
    (hp0 : ∀ u ∈ U, ∀ x, 0 ≤ prTag u x) (hp1 : ∀ u ∈ U, ∀ x, prTag u x ≤ 1) :
    Monotone (totalTagInfluence U prTag) :=
  fun _ _ hAB => Finset.sum_le_sum fun u hu =>
    tagInfluenceProb_monotone (hp0 u hu) (hp1 u hu) hAB

/-- Submodularity of aggregate tag influence `I(T')`. -/
theorem totalTagInfluence_submodular [DecidableEq τ] (U : Finset υ) {prTag : υ → τ → ℝ}
    (hp0 : ∀ u ∈ U, ∀ x, 0 ≤ prTag u x) (hp1 : ∀ u ∈ U, ∀ x, prTag u x ≤ 1) :
    Cslib.Algorithms.Lean.Submodular.IsSubmodular (totalTagInfluence U prTag) :=
  Cslib.Algorithms.Lean.Submodular.isSubmodular_sum U fun u hu =>
    tagInfluenceProb_submodular (hp0 u hu) (hp1 u hu)

/-- **Definition 3 (Tag-Specific Influence of Billboard Slots, `Def:TSIBS`, `Eq:TSIBS`)**:
`I(S | T') = ∑ u ∈ U, (1 - ∏ b ∈ S, (1 - Pr(u, b | T')))`. -/
def tagSlotInfluence (U : Finset υ) (pr : υ → β → Finset τ → ℝ)
    (S : Finset β) (T' : Finset τ) : ℝ :=
  slotInfluence U (fun u b => pr u b T') S

/-- `tagSlotInfluence` expands to Equation 3 (`Eq:TSIBS`). -/
theorem tagSlotInfluence_eq (U : Finset υ) (pr : υ → β → Finset τ → ℝ)
    (S : Finset β) (T' : Finset τ) :
    tagSlotInfluence U pr S T' = ∑ u ∈ U, (1 - ∏ b ∈ S, (1 - pr u b T')) := by
  rfl

@[simp]
theorem tagSlotInfluence_empty (U : Finset υ) (pr : υ → β → Finset τ → ℝ) (T' : Finset τ) :
    tagSlotInfluence U pr ∅ T' = 0 :=
  slotInfluence_empty U (fun u b => pr u b T')

/-- Single-slot tag-specific influence simplifies to the sum of user-slot probabilities. -/
theorem tagSlotInfluence_singleton (U : Finset υ) (pr : υ → β → Finset τ → ℝ)
    (b : β) (T' : Finset τ) :
    tagSlotInfluence U pr {b} T' = ∑ u ∈ U, pr u b T' := by
  simp [tagSlotInfluence, slotInfluence]

/-- Non-negativity of `I(S | T')`. -/
theorem tagSlotInfluence_nonneg (U : Finset υ) {pr : υ → β → Finset τ → ℝ} (T' : Finset τ)
    (hp0 : ∀ u ∈ U, ∀ b, 0 ≤ pr u b T') (hp1 : ∀ u ∈ U, ∀ b, pr u b T' ≤ 1)
    (S : Finset β) : 0 ≤ tagSlotInfluence U pr S T' :=
  slotInfluence_nonneg U hp0 hp1 S

/-- Monotonicity of `S ↦ I(S | T')` for fixed `T'`. -/
theorem tagSlotInfluence_monotone (U : Finset υ) {pr : υ → β → Finset τ → ℝ} (T' : Finset τ)
    (hp0 : ∀ u ∈ U, ∀ b, 0 ≤ pr u b T') (hp1 : ∀ u ∈ U, ∀ b, pr u b T' ≤ 1) :
    Monotone (fun S => tagSlotInfluence U pr S T') :=
  slotInfluence_monotone U hp0 hp1

/-- Submodularity of `S ↦ I(S | T')` for fixed `T'`. -/
theorem tagSlotInfluence_submodular [DecidableEq β] (U : Finset υ)
    {pr : υ → β → Finset τ → ℝ} (T' : Finset τ)
    (hp0 : ∀ u ∈ U, ∀ b, 0 ≤ pr u b T') (hp1 : ∀ u ∈ U, ∀ b, pr u b T' ≤ 1) :
    Cslib.Algorithms.Lean.Submodular.IsSubmodular (fun S => tagSlotInfluence U pr S T') :=
  slotInfluence_submodular U hp0 hp1

/-- Natural independent coupling `Pr(u, b | T') = Pr(u, b) * Pr(u | T')`. -/
def productTagSlotProb (prSlot : υ → β → ℝ) (prTag : υ → τ → ℝ)
    (u : υ) (b : β) (T' : Finset τ) : ℝ :=
  prSlot u b * tagInfluenceProb prTag u T'

/-- Non-negativity of `productTagSlotProb`. -/
theorem productTagSlotProb_nonneg {prSlot : υ → β → ℝ} {prTag : υ → τ → ℝ}
    {u : υ} {b : β} {T' : Finset τ}
    (hs0 : 0 ≤ prSlot u b) (ht0 : ∀ x, 0 ≤ prTag u x) (ht1 : ∀ x, prTag u x ≤ 1) :
    0 ≤ productTagSlotProb prSlot prTag u b T' :=
  mul_nonneg hs0 (tagInfluenceProb_nonneg ht0 ht1 T')

/-- Upper bound `productTagSlotProb ≤ 1`. -/
theorem productTagSlotProb_le_one {prSlot : υ → β → ℝ} {prTag : υ → τ → ℝ}
    {u : υ} {b : β} {T' : Finset τ}
    (hs0 : 0 ≤ prSlot u b) (hs1 : prSlot u b ≤ 1) (ht1 : ∀ x, prTag u x ≤ 1) :
    productTagSlotProb prSlot prTag u b T' ≤ 1 := by
  unfold productTagSlotProb
  have hle : tagInfluenceProb prTag u T' ≤ 1 := tagInfluenceProb_le_one ht1 T'
  have hprod : prSlot u b * tagInfluenceProb prTag u T' ≤ prSlot u b * 1 :=
    mul_le_mul_of_nonneg_left hle hs0
  linarith

/-- **Disjoint-user additivity (used in Theorem 1 Step 3)**:
If every user `u ∈ U` can only be influenced by a unique slot `owner u`, then
`I(S | T') = ∑ b ∈ S, I({b} | T')`. -/
theorem tagSlotInfluence_eq_sum_of_disjoint_users
    (U : Finset υ) (pr : υ → β → Finset τ → ℝ) (T' : Finset τ)
    (owner : υ → β)
    (hdisj : ∀ u ∈ U, ∀ b, b ≠ owner u → pr u b T' = 0)
    (S : Finset β) :
    tagSlotInfluence U pr S T' = ∑ b ∈ S, tagSlotInfluence U pr {b} T' := by
  classical
  have hterm : ∀ u ∈ U, unionProb (fun b => pr u b T') S =
      ∑ b ∈ S, unionProb (fun b' => pr u b' T') {b} := by
    intro u hu
    rw [unionProb_eq_ite_of_support_singleton (x₀ := owner u) (hdisj u hu)]
    simp only [unionProb_singleton]
    by_cases hmem : owner u ∈ S
    · rw [ite_eq_left hmem, Finset.sum_eq_single (owner u)]
      · intro b _ hne
        exact hdisj u hu b hne
      · intro hnot
        exact absurd hmem hnot
    · rw [ite_eq_right hmem]
      symm
      exact Finset.sum_eq_zero fun b hb => hdisj u hu b (fun h => hmem (h ▸ hb))
  calc
    tagSlotInfluence U pr S T'
        = ∑ u ∈ U, ∑ b ∈ S, unionProb (fun b' => pr u b' T') {b} :=
          Finset.sum_congr rfl hterm
    _ = ∑ b ∈ S, ∑ u ∈ U, unionProb (fun b' => pr u b' T') {b} := Finset.sum_comm
    _ = ∑ b ∈ S, tagSlotInfluence U pr {b} T' := rfl

/-- Specialization of disjoint-user additivity to the one-user-per-slot representation
`U = BS`, `Pr(u, b | T') = if u = b then w b else 0`: then `I(S | T') = ∑ b ∈ S, w b`. -/
theorem tagSlotInfluence_one_user_per_slot [DecidableEq β]
    (BS : Finset β) (w : β → ℝ) (T' : Finset τ) {S : Finset β} (hS : S ⊆ BS) :
    tagSlotInfluence BS (fun u b _ => if u = b then w b else 0) S T' = ∑ b ∈ S, w b := by
  have hadd := tagSlotInfluence_eq_sum_of_disjoint_users BS
    (fun u b _ => if u = b then w b else 0) T' id
    (fun u _ b hne => ite_eq_right (Ne.symm hne)) S
  rw [hadd]
  refine Finset.sum_congr rfl fun b hb => ?_
  simp only [tagSlotInfluence, slotInfluence, unionProb_singleton]
  rw [Finset.sum_eq_single b]
  · simp
  · intro u _ hne
    exact ite_eq_right hne
  · intro hnot
    exact absurd (hS hb) hnot

end Influence

/-! ## Section 3.3: Regret Model, Feasible Allocations, and TRMOA (Definitions 4–7) -/

/-- **Definition 4 (The Regret Model, `Def:Regret-model`)**:
For an advertiser with payment `u`, demand `σ`, unsatisfied penalty ratio `δ`, and achieved
influence `inf`:
- if `σ > inf` (unsatisfied), regret is `u * (1 - δ * (inf / σ))`;
- otherwise (`σ ≤ inf`, satisfied / excessive), regret is `u * ((inf - σ) / σ)`. -/
noncomputable def advertiserRegret (u σ δ inf : ℝ) : ℝ :=
  if σ > inf then u * (1 - δ * (inf / σ)) else u * ((inf - σ) / σ)

/-- Unsatisfied regret component of `advertiserRegret`. -/
noncomputable def unsatisfiedRegret (u σ δ inf : ℝ) : ℝ :=
  if σ > inf then u * (1 - δ * (inf / σ)) else 0

/-- Excessive regret component of `advertiserRegret`. -/
noncomputable def excessiveRegret (u σ inf : ℝ) : ℝ :=
  if σ > inf then 0 else u * ((inf - σ) / σ)

/-- Advertiser regret splits into unsatisfied regret plus excessive regret. -/
theorem advertiserRegret_eq_unsatisfied_add_excessive (u σ δ inf : ℝ) :
    advertiserRegret u σ δ inf =
      unsatisfiedRegret u σ δ inf + excessiveRegret u σ inf := by
  unfold advertiserRegret unsatisfiedRegret excessiveRegret
  split_ifs <;> ring

/-- Unsatisfied-demand branch of `advertiserRegret`. -/
theorem advertiserRegret_of_lt {u σ δ inf : ℝ} (h : inf < σ) :
    advertiserRegret u σ δ inf = u * (1 - δ * (inf / σ)) :=
  ite_eq_left h

/-- Satisfied / excessive-influence branch of `advertiserRegret`. -/
theorem advertiserRegret_of_le {u σ δ inf : ℝ} (h : σ ≤ inf) :
    advertiserRegret u σ δ inf = u * ((inf - σ) / σ) :=
  ite_eq_right (not_lt.mpr h)

/-- Regret is non-negative when `u ≥ 0`, `σ > 0`, `δ ≤ 1`, and `inf ≥ 0`. -/
theorem advertiserRegret_nonneg {u σ δ inf : ℝ}
    (hu : 0 ≤ u) (hσ : 0 < σ) (hδ1 : δ ≤ 1) (hinf : 0 ≤ inf) :
    0 ≤ advertiserRegret u σ δ inf := by
  unfold advertiserRegret
  split_ifs with h
  · have hfrac : inf / σ ≤ 1 := (div_le_one hσ).mpr (le_of_lt h)
    have hfrac0 : 0 ≤ inf / σ := div_nonneg hinf hσ.le
    have hmul : δ * (inf / σ) ≤ 1 := by
      calc δ * (inf / σ) ≤ 1 * (inf / σ) := mul_le_mul_of_nonneg_right hδ1 hfrac0
        _ = inf / σ := one_mul _
        _ ≤ 1 := hfrac
    exact mul_nonneg hu (sub_nonneg.mpr hmul)
  · push Not at h
    exact mul_nonneg hu (div_nonneg (sub_nonneg.mpr h) hσ.le)

/-- Under positive payment `u > 0`, positive demand `σ > 0`, penalty ratio `δ ≤ 1`, and
non-negative influence `inf ≥ 0`, advertiser regret is zero if and only if achieved influence
exactly equals demand `inf = σ`. -/
theorem advertiserRegret_eq_zero_iff {u σ δ inf : ℝ}
    (hu : 0 < u) (hσ : 0 < σ) (hδ1 : δ ≤ 1) (hinf : 0 ≤ inf) :
    advertiserRegret u σ δ inf = 0 ↔ inf = σ := by
  constructor
  · intro hzero
    unfold advertiserRegret at hzero
    split_ifs at hzero with h
    · have hfrac_lt : inf / σ < 1 := (div_lt_one hσ).mpr h
      have hfrac0 : 0 ≤ inf / σ := div_nonneg hinf hσ.le
      have hmul : δ * (inf / σ) < 1 := by
        calc δ * (inf / σ) ≤ 1 * (inf / σ) := mul_le_mul_of_nonneg_right hδ1 hfrac0
          _ = inf / σ := one_mul _
          _ < 1 := hfrac_lt
      have hpos : 0 < u * (1 - δ * (inf / σ)) := mul_pos hu (sub_pos.mpr hmul)
      linarith
    · rcases mul_eq_zero.mp hzero with hu0 | hdiv0
      · linarith
      · rcases div_eq_zero_iff.mp hdiv0 with hsub0 | hσ0
        · linarith
        · linarith
  · rintro rfl
    simp [advertiserRegret]

/-- Scaling both demand `σ` and achieved influence `inf` by any positive factor `c > 0` leaves
advertiser regret invariant. -/
theorem advertiserRegret_scale {u σ δ inf c : ℝ} (hc : 0 < c) :
    advertiserRegret u (c * σ) δ (c * inf) = advertiserRegret u σ δ inf := by
  unfold advertiserRegret
  have hlt : (c * σ > c * inf) ↔ (σ > inf) := mul_lt_mul_iff_right₀ hc
  by_cases h : σ > inf
  · rw [ite_eq_left (hlt.mpr h), ite_eq_left h, mul_div_mul_left inf σ hc.ne']
  · rw [ite_eq_right (mt hlt.mp h), ite_eq_right h]
    congr 1
    rw [← mul_sub, mul_div_mul_left (inf - σ) σ hc.ne']

/-- Regret is antitone in the penalty ratio `δ` when `u ≥ 0`, `σ > 0`, and `inf ≥ 0`
(Section 5.3.4: increasing `δ` decreases regret). -/
theorem advertiserRegret_antitone_delta {u σ inf : ℝ}
    (hu : 0 ≤ u) (hσ : 0 < σ) (hinf : 0 ≤ inf) :
    Antitone (fun δ => advertiserRegret u σ δ inf) := by
  intro δ₁ δ₂ hδ
  unfold advertiserRegret
  split_ifs with h
  · have hfrac0 : 0 ≤ inf / σ := div_nonneg hinf hσ.le
    have hmul : δ₁ * (inf / σ) ≤ δ₂ * (inf / σ) := mul_le_mul_of_nonneg_right hδ hfrac0
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left hmul 1) hu
  · exact le_rfl

/-- **Non-monotonicity and non-submodularity of the regret model (Abstract)**:
For every `δ ∈ ℝ`, `u > 0`, and `σ > 0`, there is a genuine two-slot, two-user billboard
influence model (under Definition 1) whose single-advertiser regret function `S ↦ R(S)` is
neither monotone increasing, nor antitone (monotone decreasing), nor submodular. -/
theorem advertiserRegret_not_monotone_antitone_submodular {u σ δ : ℝ}
    (hu : 0 < u) (hσ : 0 < σ) :
    ∃ (U : Finset (Fin 2)) (pr : Fin 2 → Fin 2 → ℝ),
      (∀ x ∈ U, ∀ b, 0 ≤ pr x b ∧ pr x b ≤ 1) ∧
      ¬ Monotone (fun S => advertiserRegret u (σ / (σ + 1)) δ (slotInfluence U pr S)) ∧
      ¬ Antitone (fun S => advertiserRegret u (σ / (σ + 1)) δ (slotInfluence U pr S)) ∧
      ¬ Cslib.Algorithms.Lean.Submodular.IsSubmodular
          (fun S => advertiserRegret u (σ / (σ + 1)) δ (slotInfluence U pr S)) := by
  let q : ℝ := σ / (σ + 1)
  have hq0 : 0 < q := by positivity
  have hq1 : q ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  let pr : Fin 2 → Fin 2 → ℝ := fun x b => if x = b then q else 0
  have hinf0 : slotInfluence (Finset.univ : Finset (Fin 2)) pr ∅ = 0 :=
    slotInfluence_empty _ _
  have hinf_one : ∀ i : Fin 2, slotInfluence (Finset.univ : Finset (Fin 2)) pr {i} = q := by
    intro i
    simp [slotInfluence, unionProb, pr]
  have hinf2 : slotInfluence (Finset.univ : Finset (Fin 2)) pr ({0, 1} : Finset (Fin 2)) =
      2 * q := by
    have hpair : ({0, 1} : Finset (Fin 2)) = Finset.univ := by decide
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    simp only [slotInfluence, unionProb, hpair, Fin.sum_univ_two, Fin.prod_univ_two, pr,
      ↓reduceIte, h01, h01.symm]
    ring
  refine ⟨Finset.univ, pr, ?_, ?_, ?_, ?_⟩
  · intro x _ b
    dsimp only [pr]
    split_ifs
    · exact ⟨hq0.le, hq1⟩
    · exact ⟨le_rfl, zero_le_one⟩
  · -- Not monotone: `∅ ⊆ {0}` yet `R({0}) = 0 < u = R(∅)`
    intro hmono
    have hle := hmono (Finset.empty_subset ({0} : Finset (Fin 2)))
    dsimp only at hle
    rw [hinf0, hinf_one 0, advertiserRegret_of_lt hq0, advertiserRegret_of_le le_rfl] at hle
    simp only [zero_div, mul_zero, sub_zero, mul_one, sub_self] at hle
    linarith
  · -- Not antitone: `{0} ⊆ {0, 1}` yet `R({0}) = 0 < u = R({0, 1})`
    intro hanti
    have hle := hanti (by decide : ({0} : Finset (Fin 2)) ⊆ {0, 1})
    dsimp only at hle
    rw [hinf_one 0, hinf2, advertiserRegret_of_le le_rfl,
      advertiserRegret_of_le (by linarith : q ≤ 2 * q)] at hle
    have hratio : (2 * q - q) / q = 1 := by
      have hne : q ≠ 0 := hq0.ne'
      field_simp [hne]
      ring
    rw [hratio, sub_self, zero_div, mul_zero, mul_one] at hle
    linarith
  · -- Not submodular: `R({0, 1}) + R(∅) = 2u > 0 = R({0}) + R({1})`
    intro hsubm
    have hle := hsubm ({0} : Finset (Fin 2)) ({1} : Finset (Fin 2))
    have hunion : ({0} : Finset (Fin 2)) ∪ {1} = {0, 1} := rfl
    have hinter : ({0} : Finset (Fin 2)) ∩ {1} = ∅ := by decide
    dsimp only at hle
    rw [hunion, hinter, hinf0, hinf_one 0, hinf_one 1, hinf2,
      advertiserRegret_of_lt hq0, advertiserRegret_of_le le_rfl,
      advertiserRegret_of_le (by linarith : q ≤ 2 * q)] at hle
    have hratio : (2 * q - q) / q = 1 := by
      have hne : q ≠ 0 := hq0.ne'
      field_simp [hne]
      ring
    rw [hratio] at hle
    simp only [zero_div, mul_zero, sub_zero, mul_one, sub_self, add_zero] at hle
    linarith

/-- The regret model is also not supermodular (e.g., at `δ = 0`, two half-demand slots). -/
theorem advertiserRegret_not_supermodular {u : ℝ} (hu : 0 < u) :
    ∃ (U : Finset (Fin 2)) (pr : Fin 2 → Fin 2 → ℝ),
      (∀ x ∈ U, ∀ b, 0 ≤ pr x b ∧ pr x b ≤ 1) ∧
      ¬ ∀ A B : Finset (Fin 2),
          advertiserRegret u 1 0 (slotInfluence U pr A) +
              advertiserRegret u 1 0 (slotInfluence U pr B) ≤
            advertiserRegret u 1 0 (slotInfluence U pr (A ∪ B)) +
              advertiserRegret u 1 0 (slotInfluence U pr (A ∩ B)) := by
  let pr : Fin 2 → Fin 2 → ℝ := fun x b => if x = b then (1 / 2 : ℝ) else 0
  have hinf0 : slotInfluence (Finset.univ : Finset (Fin 2)) pr ∅ = 0 :=
    slotInfluence_empty _ _
  have hinf_one : ∀ i : Fin 2, slotInfluence (Finset.univ : Finset (Fin 2)) pr {i} = 1 / 2 := by
    intro i
    simp [slotInfluence, unionProb, pr]
  have hinf2 : slotInfluence (Finset.univ : Finset (Fin 2)) pr ({0, 1} : Finset (Fin 2)) = 1 := by
    have hpair : ({0, 1} : Finset (Fin 2)) = Finset.univ := by decide
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    simp only [slotInfluence, unionProb, hpair, Fin.sum_univ_two, Fin.prod_univ_two, pr,
      ↓reduceIte, h01, h01.symm]
    norm_num
  refine ⟨Finset.univ, pr, ?_, ?_⟩
  · intro x _ b
    dsimp only [pr]
    split_ifs <;> norm_num
  · intro hsup
    have hle := hsup ({0} : Finset (Fin 2)) ({1} : Finset (Fin 2))
    have hunion : ({0} : Finset (Fin 2)) ∪ {1} = {0, 1} := rfl
    have hinter : ({0} : Finset (Fin 2)) ∩ {1} = ∅ := by decide
    rw [hunion, hinter, hinf0, hinf_one 0, hinf_one 1, hinf2,
      advertiserRegret_of_lt (by norm_num : (0 : ℝ) < 1),
      advertiserRegret_of_lt (by norm_num : (1 / 2 : ℝ) < 1),
      advertiserRegret_of_le (le_refl (1 : ℝ))] at hle
    norm_num at hle
    linarith

/-- Full mathematical model of a TRMOA problem instance (Section 3.2–3.3). -/
@[ext]
structure TRMOAModel (υ β τ α : Type*) where
  /-- Set of users `𝒰` covered by the trajectory database `𝒟`. -/
  users : Finset υ
  /-- Set of available billboard slots `ℬ𝒮`. -/
  slots : Finset β
  /-- Set of advertisers `𝒜`. -/
  advertisers : Finset α
  /-- Tag-specific influence probability `Pr(u, b | T')`. -/
  prob : υ → β → Finset τ → ℝ
  /-- Tag set `𝒯_a` specified by advertiser `a`. -/
  advTags : α → Finset τ
  /-- Influence demand `σ_a` of advertiser `a`. -/
  demand : α → ℝ
  /-- Payment `u_a` of advertiser `a`. -/
  payment : α → ℝ
  /-- Unsatisfied-demand penalty ratio `δ`. -/
  delta : ℝ

namespace TRMOAModel

variable {υ β τ α : Type*}

/-- Standing well-posedness conditions on a TRMOA model: probabilities lie in `[0, 1]`,
advertiser demands and payments are positive, and `δ ∈ [0, 1]`. -/
def IsWellPosed (M : TRMOAModel υ β τ α) : Prop :=
  (∀ u ∈ M.users, ∀ b ∈ M.slots, ∀ a ∈ M.advertisers,
      0 ≤ M.prob u b (M.advTags a) ∧ M.prob u b (M.advTags a) ≤ 1) ∧
    (∀ a ∈ M.advertisers, 0 < M.demand a) ∧
    (∀ a ∈ M.advertisers, 0 < M.payment a) ∧
    0 ≤ M.delta ∧ M.delta ≤ 1

/-- Characterization of `TRMOAModel.IsWellPosed` in terms of its five field conditions. -/
theorem isWellPosed_iff (M : TRMOAModel υ β τ α) :
    M.IsWellPosed ↔
      (∀ u ∈ M.users, ∀ b ∈ M.slots, ∀ a ∈ M.advertisers,
          0 ≤ M.prob u b (M.advTags a) ∧ M.prob u b (M.advTags a) ≤ 1) ∧
        (∀ a ∈ M.advertisers, 0 < M.demand a) ∧
        (∀ a ∈ M.advertisers, 0 < M.payment a) ∧
        0 ≤ M.delta ∧ M.delta ≤ 1 := by
  rfl

/-- Tag-specific influence achieved by slot subset `S` for advertiser `a`. -/
def advInfluence (M : TRMOAModel υ β τ α) (a : α) (S : Finset β) : ℝ :=
  tagSlotInfluence M.users M.prob S (M.advTags a)

/-- Expansion of `M.advInfluence a S` as `tagSlotInfluence M.users M.prob S (M.advTags a)`. -/
theorem advInfluence_eq (M : TRMOAModel υ β τ α) (a : α) (S : Finset β) :
    M.advInfluence a S = tagSlotInfluence M.users M.prob S (M.advTags a) := by
  rfl

/-- Regret incurred on advertiser `a` given slot allocation `S` (Definition 4). -/
noncomputable def advRegret (M : TRMOAModel υ β τ α) (a : α) (S : Finset β) : ℝ :=
  advertiserRegret (M.payment a) (M.demand a) M.delta (M.advInfluence a S)

/-- Expansion of `M.advRegret a S` via `advertiserRegret`. -/
theorem advRegret_eq (M : TRMOAModel υ β τ α) (a : α) (S : Finset β) :
    M.advRegret a S = advertiserRegret (M.payment a) (M.demand a) M.delta (M.advInfluence a S) := by
  rfl

/-- A pairwise-disjoint slot allocation `W : α → Finset β` drawn from `M.slots`
(Disjointness Constraint, Section 3.3). -/
def IsDisjointAllocation (M : TRMOAModel υ β τ α) (W : α → Finset β) : Prop :=
  (∀ a ∈ M.advertisers, W a ⊆ M.slots) ∧
    Set.Pairwise (M.advertisers : Set α) (fun a₁ a₂ => Disjoint (W a₁) (W a₂))

/-- Characterization of `TRMOAModel.IsDisjointAllocation`. -/
theorem isDisjointAllocation_iff (M : TRMOAModel υ β τ α) (W : α → Finset β) :
    M.IsDisjointAllocation W ↔
      (∀ a ∈ M.advertisers, W a ⊆ M.slots) ∧
        Set.Pairwise (M.advertisers : Set α) (fun a₁ a₂ => Disjoint (W a₁) (W a₂)) := by
  rfl

/-- **Definition 5 (Feasible Allocation of Slots, `Def:FA`)**:
an allocation satisfying both the tag-specific influence demand constraint for every advertiser and
the pairwise-disjointness constraint. -/
def IsFeasibleAllocation (M : TRMOAModel υ β τ α) (W : α → Finset β) : Prop :=
  M.IsDisjointAllocation W ∧
    ∀ a ∈ M.advertisers, M.demand a ≤ M.advInfluence a (W a)

/-- **Definition 6 (Total Regret, `Def:TR`, `Eq:Total_Regret`)**:
`R(Z) = ∑ a ∈ 𝒜, R_a(W_a)`. -/
noncomputable def totalRegret (M : TRMOAModel υ β τ α) (W : α → Finset β) : ℝ :=
  ∑ a ∈ M.advertisers, M.advRegret a (W a)

/-- Expansion of `M.totalRegret W` as the sum of advertiser regrets over `M.advertisers`. -/
theorem totalRegret_eq (M : TRMOAModel υ β τ α) (W : α → Finset β) :
    M.totalRegret W = ∑ a ∈ M.advertisers, M.advRegret a (W a) := by
  rfl

/-- Total unsatisfied regret across all advertisers. -/
noncomputable def totalUnsatisfiedRegret (M : TRMOAModel υ β τ α) (W : α → Finset β) : ℝ :=
  ∑ a ∈ M.advertisers,
    unsatisfiedRegret (M.payment a) (M.demand a) M.delta (M.advInfluence a (W a))

/-- Total excessive regret across all advertisers. -/
noncomputable def totalExcessiveRegret (M : TRMOAModel υ β τ α) (W : α → Finset β) : ℝ :=
  ∑ a ∈ M.advertisers,
    excessiveRegret (M.payment a) (M.demand a) (M.advInfluence a (W a))

/-- Total regret decomposes into total unsatisfied regret plus total excessive regret. -/
theorem totalRegret_eq_unsatisfied_add_excessive (M : TRMOAModel υ β τ α)
    (W : α → Finset β) :
    M.totalRegret W = M.totalUnsatisfiedRegret W + M.totalExcessiveRegret W := by
  simp only [totalRegret, totalUnsatisfiedRegret, totalExcessiveRegret, advRegret,
    advertiserRegret_eq_unsatisfied_add_excessive, Finset.sum_add_distrib]

/-- The empty allocation is always a pairwise-disjoint allocation. -/
theorem isDisjointAllocation_empty (M : TRMOAModel υ β τ α) :
    M.IsDisjointAllocation (fun _ => ∅) :=
  ⟨fun _ _ => Finset.empty_subset _, fun _ _ _ _ _ => Finset.disjoint_empty_left _⟩

/-- Achieved influence is non-negative on any subset of slots in a well-posed model. -/
theorem advInfluence_nonneg (M : TRMOAModel υ β τ α) (hM : M.IsWellPosed)
    {a : α} (ha : a ∈ M.advertisers) {S : Finset β} (hS : S ⊆ M.slots) :
    0 ≤ M.advInfluence a S := by
  refine Finset.sum_nonneg fun u hu => sub_nonneg.mpr ?_
  exact Finset.prod_le_one₀
    (fun b hb => sub_nonneg.mpr (hM.1 u hu b (hS hb) a ha).2)
    (fun b hb => sub_le_self 1 (hM.1 u hu b (hS hb) a ha).1)

/-- Single-advertiser regret is non-negative on any subset of slots in a well-posed model. -/
theorem advRegret_nonneg (M : TRMOAModel υ β τ α) (hM : M.IsWellPosed)
    {a : α} (ha : a ∈ M.advertisers) {S : Finset β} (hS : S ⊆ M.slots) :
    0 ≤ M.advRegret a S :=
  advertiserRegret_nonneg (hM.2.2.1 a ha).le (hM.2.1 a ha) hM.2.2.2.2
    (M.advInfluence_nonneg hM ha hS)

/-- Total regret is non-negative on every pairwise-disjoint allocation in a well-posed model. -/
theorem totalRegret_nonneg (M : TRMOAModel υ β τ α) (hM : M.IsWellPosed)
    {W : α → Finset β} (hW : M.IsDisjointAllocation W) :
    0 ≤ M.totalRegret W :=
  Finset.sum_nonneg fun a ha => M.advRegret_nonneg hM ha (hW.1 a ha)

/-- Under well-posedness, total regret of a pairwise-disjoint allocation is `0` if and only if every
advertiser's achieved tag-specific influence equals its demand. -/
theorem totalRegret_eq_zero_iff (M : TRMOAModel υ β τ α) (hM : M.IsWellPosed)
    {W : α → Finset β} (hW : M.IsDisjointAllocation W) :
    M.totalRegret W = 0 ↔ ∀ a ∈ M.advertisers, M.advInfluence a (W a) = M.demand a := by
  rw [totalRegret, Finset.sum_eq_zero_iff_of_nonneg
    (fun a ha => M.advRegret_nonneg hM ha (hW.1 a ha))]
  refine forall₂_congr fun a ha => ?_
  exact advertiserRegret_eq_zero_iff (hM.2.2.1 a ha) (hM.2.1 a ha) hM.2.2.2.2
    (M.advInfluence_nonneg hM ha (hW.1 a ha))

/-- Every zero-regret pairwise-disjoint allocation on a well-posed model is feasible in the sense
of Definition 5 (`Def:FA`). -/
theorem isFeasibleAllocation_of_totalRegret_eq_zero (M : TRMOAModel υ β τ α) (hM : M.IsWellPosed)
    {W : α → Finset β} (hW : M.IsDisjointAllocation W) (hzero : M.totalRegret W = 0) :
    M.IsFeasibleAllocation W :=
  ⟨hW, fun a ha => ((M.totalRegret_eq_zero_iff hM hW).mp hzero a ha).ge⟩

/-- For any fixed pairwise-disjoint allocation on a well-posed model, total regret is antitone in
the penalty ratio `δ` (Section 5.3.4). -/
theorem totalRegret_antitone_delta (M : TRMOAModel υ β τ α) (hM : M.IsWellPosed)
    {W : α → Finset β} (hW : M.IsDisjointAllocation W) :
    Antitone (fun δ => ({ M with delta := δ } : TRMOAModel υ β τ α).totalRegret W) := by
  intro δ₁ δ₂ hδ
  refine Finset.sum_le_sum fun a ha => ?_
  exact advertiserRegret_antitone_delta (hM.2.2.1 a ha).le (hM.2.1 a ha)
    (M.advInfluence_nonneg hM ha (hW.1 a ha)) hδ

/-- **Definition 7 (`Def:Problem`)**: optimal (minimum) total regret over all pairwise-disjoint
allocations. -/
noncomputable def optRegret (M : TRMOAModel υ β τ α) : ℝ :=
  sInf {r : ℝ | ∃ W, M.IsDisjointAllocation W ∧ M.totalRegret W = r}

/-- The set of regret values attained by pairwise-disjoint allocations is finite and nonempty, so
an optimal allocation `Z^OPT` achieving `optRegret` always exists (Definition 7). -/
theorem exists_optimal_allocation (M : TRMOAModel υ β τ α) :
    ∃ W, M.IsDisjointAllocation W ∧
      M.totalRegret W = M.optRegret ∧
      ∀ W', M.IsDisjointAllocation W' → M.totalRegret W ≤ M.totalRegret W' := by
  classical
  let dom : Finset (M.advertisers → M.slots.powerset) :=
    Finset.univ.filter fun f =>
      ∀ a₁ a₂ : M.advertisers, a₁ ≠ a₂ → Disjoint (f a₁ : Finset β) (f a₂ : Finset β)
  have hdom_ne : dom.Nonempty := by
    refine ⟨fun _ => ⟨∅, Finset.empty_mem_powerset _⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    intro _ _ _
    exact Finset.disjoint_empty_left _
  let lift : (M.advertisers → M.slots.powerset) → (α → Finset β) :=
    fun f a => if h : a ∈ M.advertisers then (f ⟨a, h⟩ : Finset β) else ∅
  have hlift_disj : ∀ f ∈ dom, M.IsDisjointAllocation (lift f) := by
    intro f hf
    have hf' := (Finset.mem_filter.mp hf).2
    refine ⟨fun a ha => ?_, fun a₁ ha₁ a₂ ha₂ hne => ?_⟩
    · dsimp only [lift]
      rw [dite_eq_left ha]
      exact Finset.mem_powerset.mp (f ⟨a, ha⟩).2
    · dsimp only [lift]
      rw [dite_eq_left (Finset.mem_coe.mp ha₁), dite_eq_left (Finset.mem_coe.mp ha₂)]
      exact hf' ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩ (fun h => hne (congrArg Subtype.val h))
  obtain ⟨f₀, hf₀, hmin⟩ := dom.exists_min_image (fun f => M.totalRegret (lift f)) hdom_ne
  have hle_all : ∀ W', M.IsDisjointAllocation W' → M.totalRegret (lift f₀) ≤ M.totalRegret W' := by
    intro W' hW'
    let g : M.advertisers → M.slots.powerset :=
      fun a => ⟨W' a.1, Finset.mem_powerset.mpr (hW'.1 a.1 a.2)⟩
    have hg : g ∈ dom := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a₁ a₂ hne => ?_⟩
      exact hW'.2 a₁.2 a₂.2 (fun h => hne (Subtype.ext h))
    have heq : M.totalRegret (lift g) = M.totalRegret W' := by
      refine Finset.sum_congr rfl fun a ha => ?_
      simp [lift, g, ha]
    rw [← heq]
    exact hmin g hg
  have hopt_eq : M.totalRegret (lift f₀) = M.optRegret := by
    symm
    refine le_antisymm ?_ ?_
    · exact csInf_le ⟨M.totalRegret (lift f₀), by
        rintro _ ⟨W', hW', rfl⟩
        exact hle_all W' hW'⟩ ⟨lift f₀, hlift_disj f₀ hf₀, rfl⟩
    · exact le_csInf ⟨M.totalRegret (lift f₀), lift f₀, hlift_disj f₀ hf₀, rfl⟩ (by
        rintro _ ⟨W', hW', rfl⟩
        exact hle_all W' hW')
  exact ⟨lift f₀, hlift_disj f₀ hf₀, hopt_eq, hle_all⟩

/-- Optimal regret is a lower bound on the total regret of every pairwise-disjoint allocation. -/
theorem optRegret_le (M : TRMOAModel υ β τ α) {W : α → Finset β}
    (hW : M.IsDisjointAllocation W) : M.optRegret ≤ M.totalRegret W := by
  obtain ⟨W₀, _, hopt, hmin⟩ := M.exists_optimal_allocation
  rw [← hopt]
  exact hmin W hW

/-- Optimal regret is non-negative on every well-posed model. -/
theorem optRegret_nonneg (M : TRMOAModel υ β τ α) (hM : M.IsWellPosed) :
    0 ≤ M.optRegret := by
  obtain ⟨W₀, hW₀, hopt, _⟩ := M.exists_optimal_allocation
  rw [← hopt]
  exact M.totalRegret_nonneg hM hW₀

/-- Optimal regret vanishes if and only if some pairwise-disjoint allocation has zero total
regret. -/
theorem optRegret_eq_zero_iff (M : TRMOAModel υ β τ α) (hM : M.IsWellPosed) :
    M.optRegret = 0 ↔ ∃ W, M.IsDisjointAllocation W ∧ M.totalRegret W = 0 := by
  constructor
  · intro h0
    obtain ⟨W₀, hW₀, hopt, _⟩ := M.exists_optimal_allocation
    exact ⟨W₀, hW₀, hopt.trans h0⟩
  · rintro ⟨W, hW, h0⟩
    exact le_antisymm ((M.optRegret_le hW).trans h0.le) (M.optRegret_nonneg hM)

end TRMOAModel

/-! ## Section 1: Example 1 (`Exalmpe:1`, Tables 1–4) -/

/-- Individual slot influences `I(s_1..s_5) = (4, 5, 3, 6, 2)` in Example 1 (Table 1). -/
def example1SlotWeight : Fin 5 → ℕ
  | 0 => 4
  | 1 => 5
  | 2 => 3
  | 3 => 6
  | 4 => 2

/-- Advertiser demands `I_1 = 6, I_2 = 7, I_3 = 8` in Example 1 (Table 2). -/
def example1Demand : Fin 3 → ℝ
  | 0 => 6
  | 1 => 7
  | 2 => 8

/-- Advertiser payments `L_1 = 9, L_2 = 12, L_3 = 18` in Example 1 (Table 2). -/
def example1Payment : Fin 3 → ℝ
  | 0 => 9
  | 1 => 12
  | 2 => 18

/-- Concrete 20-user TRMOA model realizing Example 1 (`Exalmpe:1`) with disjoint user groups of
sizes `(4, 5, 3, 6, 2)` and penalty ratio `δ`. -/
def example1Model (δ : ℝ) :
    TRMOAModel (Σ b : Fin 5, Fin (example1SlotWeight b)) (Fin 5) Unit (Fin 3) where
  users := Finset.univ
  slots := Finset.univ
  advertisers := Finset.univ
  prob u b _ := if u.1 = b then 1 else 0
  advTags _ := {()}
  demand := example1Demand
  payment := example1Payment
  delta := δ

/-- `example1Model δ` has `5` billboard slots. -/
theorem example1Model_slots_card (δ : ℝ) : (example1Model δ).slots.card = 5 := by
  simp [example1Model]

/-- `example1Model δ` is well-posed whenever `δ ∈ [0, 1]`. -/
theorem example1Model_isWellPosed {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (example1Model δ).IsWellPosed := by
  refine ⟨fun u _ b _ a _ => ?_, fun a _ => ?_, fun a _ => ?_, hδ0, hδ1⟩
  · simp only [example1Model]
    split_ifs <;> norm_num
  · fin_cases a <;> norm_num [example1Model, example1Demand]
  · fin_cases a <;> norm_num [example1Model, example1Payment]

/-- In `example1Model`, the influence of any slot subset `S` equals `∑ b ∈ S, example1SlotWeight b`,
matching the additive simplification stated after Example 1 (`main.tex:188`). -/
theorem example1Model_advInfluence (δ : ℝ) (a : Fin 3) (S : Finset (Fin 5)) :
    (example1Model δ).advInfluence a S = ∑ b ∈ S, (example1SlotWeight b : ℝ) := by
  have hadd := tagSlotInfluence_eq_sum_of_disjoint_users
    (example1Model δ).users (example1Model δ).prob ((example1Model δ).advTags a)
    Sigma.fst (fun u _ b hne => ite_eq_right (Ne.symm hne)) S
  change tagSlotInfluence _ _ _ _ = _
  rw [hadd]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [tagSlotInfluence, slotInfluence, example1Model, unionProb_singleton]
  rw [Fintype.sum_sigma]
  rw [Finset.sum_eq_single b]
  · simp
  · intro b' _ hne
    exact Finset.sum_eq_zero fun _ _ => ite_eq_right hne
  · intro hnot
    exact absurd (Finset.mem_univ b) hnot

/-- Strategy I in Example 1 (Table 3): `a_1 ↦ {s_2, s_5}`, `a_2 ↦ {s_4}`, `a_3 ↦ {s_1, s_3}`. -/
def example1Strategy1 : Fin 3 → Finset (Fin 5)
  | 0 => {1, 4}
  | 1 => {3}
  | 2 => {0, 2}

/-- Strategy II in Example 1 (Table 4): `a_1 ↦ {s_1, s_5}`, `a_2 ↦ {s_2, s_3}`, `a_3 ↦ {s_4}`. -/
def example1Strategy2 : Fin 3 → Finset (Fin 5)
  | 0 => {0, 4}
  | 1 => {1, 2}
  | 2 => {3}

/-- Strategy I is a pairwise-disjoint allocation. -/
theorem example1Strategy1_disjoint (δ : ℝ) :
    (example1Model δ).IsDisjointAllocation example1Strategy1 := by
  refine ⟨fun _ _ => Finset.subset_univ _, fun a₁ _ a₂ _ hne => ?_⟩
  fin_cases a₁ <;> fin_cases a₂ <;> simp_all [example1Strategy1]

/-- Strategy II is a pairwise-disjoint allocation. -/
theorem example1Strategy2_disjoint (δ : ℝ) :
    (example1Model δ).IsDisjointAllocation example1Strategy2 := by
  refine ⟨fun _ _ => Finset.subset_univ _, fun a₁ _ a₂ _ hne => ?_⟩
  fin_cases a₁ <;> fin_cases a₂ <;> simp_all [example1Strategy2]

/-- Verification of Table 3 (Strategy I) supply-minus-demand deviations `X = (1, -1, -1)`. -/
theorem example1Strategy1_deviations (δ : ℝ) :
    (example1Model δ).advInfluence 0 (example1Strategy1 0) - example1Demand 0 = 1 ∧
      (example1Model δ).advInfluence 1 (example1Strategy1 1) - example1Demand 1 = -1 ∧
      (example1Model δ).advInfluence 2 (example1Strategy1 2) - example1Demand 2 = -1 := by
  rw [example1Model_advInfluence, example1Model_advInfluence, example1Model_advInfluence]
  simp only [example1Strategy1, example1Demand,
    Finset.sum_pair (by decide : (1 : Fin 5) ≠ 4), Finset.sum_singleton,
    Finset.sum_pair (by decide : (0 : Fin 5) ≠ 2), example1SlotWeight]
  norm_num

/-- Verification of Table 4 (Strategy II) supply-minus-demand deviations `X = (0, 1, -2)`. -/
theorem example1Strategy2_deviations (δ : ℝ) :
    (example1Model δ).advInfluence 0 (example1Strategy2 0) - example1Demand 0 = 0 ∧
      (example1Model δ).advInfluence 1 (example1Strategy2 1) - example1Demand 1 = 1 ∧
      (example1Model δ).advInfluence 2 (example1Strategy2 2) - example1Demand 2 = -2 := by
  rw [example1Model_advInfluence, example1Model_advInfluence, example1Model_advInfluence]
  simp only [example1Strategy2, example1Demand,
    Finset.sum_pair (by decide : (0 : Fin 5) ≠ 4), Finset.sum_singleton,
    Finset.sum_pair (by decide : (1 : Fin 5) ≠ 2), example1SlotWeight]
  norm_num

/-- Exact total regret of Strategy I as a function of `δ`: `63 / 2 - (729 / 28) * δ`. -/
theorem example1Strategy1_totalRegret (δ : ℝ) :
    (example1Model δ).totalRegret example1Strategy1 = 63 / 2 - (729 / 28) * δ := by
  have hdev := example1Strategy1_deviations δ
  have h0 : (example1Model δ).advInfluence 0 (example1Strategy1 0) = 7 := by
    have := hdev.1; simp [example1Demand] at this; linarith
  have h1 : (example1Model δ).advInfluence 1 (example1Strategy1 1) = 6 := by
    have := hdev.2.1; simp [example1Demand] at this; linarith
  have h2 : (example1Model δ).advInfluence 2 (example1Strategy1 2) = 7 := by
    have := hdev.2.2; simp [example1Demand] at this; linarith
  simp only [TRMOAModel.totalRegret, example1Model, Fin.sum_univ_three, TRMOAModel.advRegret]
  change advertiserRegret (example1Payment 0) (example1Demand 0) δ
      ((example1Model δ).advInfluence 0 (example1Strategy1 0)) +
    advertiserRegret (example1Payment 1) (example1Demand 1) δ
      ((example1Model δ).advInfluence 1 (example1Strategy1 1)) +
    advertiserRegret (example1Payment 2) (example1Demand 2) δ
      ((example1Model δ).advInfluence 2 (example1Strategy1 2)) = _
  rw [h0, h1, h2]
  simp only [example1Payment, example1Demand]
  rw [advertiserRegret_of_le (by norm_num : (6 : ℝ) ≤ 7),
    advertiserRegret_of_lt (by norm_num : (6 : ℝ) < 7),
    advertiserRegret_of_lt (by norm_num : (7 : ℝ) < 8)]
  ring

/-- Exact total regret of Strategy II as a function of `δ`: `138 / 7 - (27 / 2) * δ`. -/
theorem example1Strategy2_totalRegret (δ : ℝ) :
    (example1Model δ).totalRegret example1Strategy2 = 138 / 7 - (27 / 2) * δ := by
  have hdev := example1Strategy2_deviations δ
  have h0 : (example1Model δ).advInfluence 0 (example1Strategy2 0) = 6 := by
    have := hdev.1; simp [example1Demand] at this; linarith
  have h1 : (example1Model δ).advInfluence 1 (example1Strategy2 1) = 8 := by
    have := hdev.2.1; simp [example1Demand] at this; linarith
  have h2 : (example1Model δ).advInfluence 2 (example1Strategy2 2) = 6 := by
    have := hdev.2.2; simp [example1Demand] at this; linarith
  simp only [TRMOAModel.totalRegret, example1Model, Fin.sum_univ_three, TRMOAModel.advRegret]
  change advertiserRegret (example1Payment 0) (example1Demand 0) δ
      ((example1Model δ).advInfluence 0 (example1Strategy2 0)) +
    advertiserRegret (example1Payment 1) (example1Demand 1) δ
      ((example1Model δ).advInfluence 1 (example1Strategy2 1)) +
    advertiserRegret (example1Payment 2) (example1Demand 2) δ
      ((example1Model δ).advInfluence 2 (example1Strategy2 2)) = _
  rw [h0, h1, h2]
  simp only [example1Payment, example1Demand]
  rw [advertiserRegret_of_le (by norm_num : (6 : ℝ) ≤ 6),
    advertiserRegret_of_le (by norm_num : (7 : ℝ) ≤ 8),
    advertiserRegret_of_lt (by norm_num : (6 : ℝ) < 8)]
  ring

/-- Exact comparison in Example 1: Strategy II achieves strictly lower total regret than
Strategy I if and only if `δ < 110 / 117` (which holds in particular at the paper's default
`δ = 1 / 2`, while at `δ = 1` Strategy I has lower total regret). -/
theorem example1_strategy2_lt_strategy1_iff (δ : ℝ) :
    (example1Model δ).totalRegret example1Strategy2 <
      (example1Model δ).totalRegret example1Strategy1 ↔ δ < 110 / 117 := by
  rw [example1Strategy1_totalRegret, example1Strategy2_totalRegret]
  constructor <;> intro h <;> linarith

/-- At the paper's default penalty ratio `δ = 1 / 2` (Table `Table:Key-Parameter`), Strategy II
strictly outperforms Strategy I in total regret. -/
theorem example1_strategy2_lt_strategy1_default :
    (example1Model (1 / 2)).totalRegret example1Strategy2 <
      (example1Model (1 / 2)).totalRegret example1Strategy1 :=
  (example1_strategy2_lt_strategy1_iff (1 / 2)).mpr (by norm_num)

/-- Counterexample showing that at `δ = 1` (the upper endpoint of `δ ∈ [0, 1]`), Strategy I
strictly outperforms Strategy II in Example 1 (`153 / 28 < 87 / 14`). -/
theorem example1_strategy1_lt_strategy2_at_one :
    (example1Model 1).totalRegret example1Strategy1 <
      (example1Model 1).totalRegret example1Strategy2 := by
  rw [example1Strategy1_totalRegret, example1Strategy2_totalRegret]
  norm_num

end Papers.arxiv_2603_06405
