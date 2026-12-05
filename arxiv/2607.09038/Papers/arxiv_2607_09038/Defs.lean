module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jabari Hastings, Marena Richter, "Optimal
   Metric Distortion for Learning-Augmented Matching on the Line", arXiv:2607.09038,
   https://arxiv.org/abs/2607.09038. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.StableMatching.Basic
public import CslibFrontier.GameTheory.RandomAssignment.Basic
public import Mathlib.Basic.ENNReal.Basic

import Mathlib.Basic.ENNReal.Real
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Metric Distortion for Learning-Augmented Matching on the Line: Preliminaries

Core definitions and preliminary lemmas from Section 2 (`sec:prelims`) and Appendix B
(`app:prelims`) of Hastings and Richter, *Optimal Metric Distortion for Learning-Augmented
Matching on the Line* (`arXiv:2607.09038`).

## Main definitions

* `LineMetric`: real-line coordinates for `n` agents and `n` items with no collocation.
* `LineMetric.Consistent`: ordinal consistency of a line metric with a preference profile.
* `Prefers`, `WeaklyPrefers`, `topChoice`, `topItem`, `botItem`: ordinal preference queries.
* `topChoiceSet`, `extremeItems`, `leftExtreme`, `rightExtreme`, `inlierSet`, `outlierSet`:
  top-choice items `B_+`, extreme anchors `B_ext = {b_ℓ, b_r}`, sortable inliers `B_in`, and
  outliers `B_out`.
* `topKCost`, `optTopKCost`, `distortion`, `instanceDistortion`, `consistency`, `robustness`:
  top-`k` cost, distortion, consistency, and robustness in `ℝ≥0∞`.
* `swapMatching`, `assortativeMatching`: agent-pair swaps and the left-to-right assortative
  matching `M^*`.

## Main results

* `uncrossing_topKCost_le`: uncrossing a crossed pair weakly decreases top-`k` cost
  (`lem:uncrossing`).
* `assortativeMatching_optimal`: the assortative matching minimizes top-`k` cost for every
  `k ∈ {1, ..., n}` (`lem:assortative`).
-/

public section

namespace Papers.arxiv_2607_09038

open scoped ENNReal
open Cslib.GameTheory.RandomAssignment (Profile)
open Cslib.Algorithms.Lean.StableMatching (Matching)

/-! ### Line metrics and ordinal preferences -/

/-- A line metric on `n` agents and `n` items: real coordinates with pairwise distinct locations
(no collocation of agents or items). -/
@[ext] structure LineMetric (n : ℕ) where
  /-- Coordinate of each agent on `ℝ`. -/
  agentPos : Fin n → ℝ
  /-- Coordinate of each item on `ℝ`. -/
  itemPos : Fin n → ℝ
  /-- All `2 * n` points in `A ∪ B` occupy distinct positions on the line. -/
  injective : Function.Injective (Sum.elim agentPos itemPos)

namespace LineMetric

variable {n : ℕ} (d : LineMetric n)

/-- Distance `d(a, b) = |a - b|` between agent `a` and item `b` on the line. -/
@[expose] def dist (a b : Fin n) : ℝ := |d.agentPos a - d.itemPos b|

theorem dist_eq_abs_sub (a b : Fin n) : d.dist a b = |d.agentPos a - d.itemPos b| := by rfl

theorem dist_of_le {a b : Fin n} (h : d.agentPos a ≤ d.itemPos b) :
    d.dist a b = d.itemPos b - d.agentPos a := by
  rw [dist, abs_of_nonpos (sub_nonpos.mpr h), neg_sub]

theorem dist_of_ge {a b : Fin n} (h : d.itemPos b ≤ d.agentPos a) :
    d.dist a b = d.agentPos a - d.itemPos b := by
  rw [dist, abs_of_nonneg (sub_nonneg.mpr h)]

/-- Agent positions are pairwise distinct. -/
theorem agentPos_injective : Function.Injective d.agentPos := by
  intro a₁ a₂ h
  have := d.injective (a₁ := Sum.inl a₁) (a₂ := Sum.inl a₂) h
  exact Sum.inl.inj this

/-- Item positions are pairwise distinct. -/
theorem itemPos_injective : Function.Injective d.itemPos := by
  intro b₁ b₂ h
  have := d.injective (a₁ := Sum.inr b₁) (a₂ := Sum.inr b₂) h
  exact Sum.inr.inj this

/-- No agent shares a location with any item. -/
theorem agentPos_ne_itemPos (a b : Fin n) : d.agentPos a ≠ d.itemPos b := by
  intro h
  have := d.injective (a₁ := Sum.inl a) (a₂ := Sum.inr b) h
  cases this

/-- Distance between an agent and an item is strictly positive (no collocation). -/
theorem dist_pos (a b : Fin n) : 0 < d.dist a b :=
  abs_pos.mpr (sub_ne_zero.mpr (d.agentPos_ne_itemPos a b))

/-- Distance between an agent and an item is nonnegative. -/
theorem dist_nonneg (a b : Fin n) : 0 ≤ d.dist a b :=
  abs_nonneg _

/-- Triangle inequality on the line: `d(a₁, b₂) ≤ d(a₁, b₁) + d(a₂, b₁) + d(a₂, b₂)`. -/
theorem dist_le_three_step (a₁ a₂ b₁ b₂ : Fin n) :
    d.dist a₁ b₂ ≤ d.dist a₁ b₁ + d.dist a₂ b₁ + d.dist a₂ b₂ := by
  simp only [dist]
  have h1 : d.agentPos a₁ - d.itemPos b₂ =
      (d.agentPos a₁ - d.itemPos b₁) + (d.itemPos b₁ - d.agentPos a₂) +
        (d.agentPos a₂ - d.itemPos b₂) := by ring
  rw [h1]
  calc
    |(d.agentPos a₁ - d.itemPos b₁) + (d.itemPos b₁ - d.agentPos a₂) +
        (d.agentPos a₂ - d.itemPos b₂)|
      ≤ |(d.agentPos a₁ - d.itemPos b₁) + (d.itemPos b₁ - d.agentPos a₂)| +
          |d.agentPos a₂ - d.itemPos b₂| := abs_add_le _ _
    _ ≤ |d.agentPos a₁ - d.itemPos b₁| + |d.itemPos b₁ - d.agentPos a₂| +
          |d.agentPos a₂ - d.itemPos b₂| := by
        linarith [abs_add_le (d.agentPos a₁ - d.itemPos b₁) (d.itemPos b₁ - d.agentPos a₂)]
    _ = |d.agentPos a₁ - d.itemPos b₁| + |d.agentPos a₂ - d.itemPos b₁| +
          |d.agentPos a₂ - d.itemPos b₂| := by rw [abs_sub_comm (d.itemPos b₁) (d.agentPos a₂)]

/-- Convexity of distance on `ℝ`: if `b` lies in `[b₁, b₂]`, then
`d(a, b) ≤ max(d(a, b₁), d(a, b₂))`. -/
theorem dist_le_max_of_between (a b₁ b b₂ : Fin n)
    (h₁ : d.itemPos b₁ ≤ d.itemPos b) (h₂ : d.itemPos b ≤ d.itemPos b₂) :
    d.dist a b ≤ max (d.dist a b₁) (d.dist a b₂) := by
  simp only [dist, le_max_iff, abs_le]
  rcases le_total (d.agentPos a) (d.itemPos b) with h | h
  · right
    constructor <;> linarith [le_abs_self (d.agentPos a - d.itemPos b₂),
      neg_le_abs (d.agentPos a - d.itemPos b₂)]
  · left
    constructor <;> linarith [le_abs_self (d.agentPos a - d.itemPos b₁),
      neg_le_abs (d.agentPos a - d.itemPos b₁)]

/-- Reflection of a line metric across the origin (`x ↦ -x`). -/
def reflect : LineMetric n where
  agentPos a := -d.agentPos a
  itemPos b := -d.itemPos b
  injective := by
    intro u v h
    apply d.injective
    cases u <;> cases v <;> simpa using h

@[simp] theorem reflect_agentPos (a : Fin n) : d.reflect.agentPos a = -d.agentPos a := by rfl

@[simp] theorem reflect_itemPos (b : Fin n) : d.reflect.itemPos b = -d.itemPos b := by rfl

@[simp] theorem reflect_reflect : d.reflect.reflect = d := by
  ext a <;> simp

@[simp] theorem reflect_dist (a b : Fin n) : d.reflect.dist a b = d.dist a b := by
  simp only [dist, reflect_agentPos, reflect_itemPos]
  have h : -d.agentPos a - -d.itemPos b = -(d.agentPos a - d.itemPos b) := by ring
  rw [h, abs_neg]

end LineMetric

/-! ### Ordinal preference queries and consistency -/

section Preferences

variable {n : ℕ}

/-- Agent `a` strictly prefers item `b₁` to item `b₂` (`b₁ ≻_a b₂`). -/
@[expose] def Prefers (σ : Profile n) (a b₁ b₂ : Fin n) : Prop :=
  (σ a).symm b₁ < (σ a).symm b₂

/-- Agent `a` weakly prefers item `b₁` to item `b₂` (`b₁ ⪰_a b₂`). -/
@[expose] def WeaklyPrefers (σ : Profile n) (a b₁ b₂ : Fin n) : Prop :=
  (σ a).symm b₁ ≤ (σ a).symm b₂

instance instDecidablePrefers (σ : Profile n) (a b₁ b₂ : Fin n) :
    Decidable (Prefers σ a b₁ b₂) :=
  inferInstanceAs (Decidable ((σ a).symm b₁ < (σ a).symm b₂))

instance instDecidableWeaklyPrefers (σ : Profile n) (a b₁ b₂ : Fin n) :
    Decidable (WeaklyPrefers σ a b₁ b₂) :=
  inferInstanceAs (Decidable ((σ a).symm b₁ ≤ (σ a).symm b₂))

theorem prefers_irrefl (σ : Profile n) (a b : Fin n) : ¬ Prefers σ a b b :=
  lt_irrefl _

theorem prefers_apply_iff (σ : Profile n) (a i j : Fin n) :
    Prefers σ a (σ a i) (σ a j) ↔ i < j := by
  simp [Prefers]

theorem prefers_asymm {σ : Profile n} {a b₁ b₂ : Fin n} (h : Prefers σ a b₁ b₂) :
    ¬ Prefers σ a b₂ b₁ :=
  lt_asymm h

theorem prefers_trans {σ : Profile n} {a b₁ b₂ b₃ : Fin n}
    (h₁ : Prefers σ a b₁ b₂) (h₂ : Prefers σ a b₂ b₃) : Prefers σ a b₁ b₃ :=
  lt_trans h₁ h₂

theorem prefers_total (σ : Profile n) (a : Fin n) {b₁ b₂ : Fin n} (hne : b₁ ≠ b₂) :
    Prefers σ a b₁ b₂ ∨ Prefers σ a b₂ b₁ := by
  have hne' : (σ a).symm b₁ ≠ (σ a).symm b₂ := fun h ↦ hne ((σ a).symm.injective h)
  exact lt_or_gt_of_ne hne'

theorem weaklyPrefers_refl (σ : Profile n) (a b : Fin n) : WeaklyPrefers σ a b b :=
  le_rfl

theorem weaklyPrefers_of_prefers {σ : Profile n} {a b₁ b₂ : Fin n} (h : Prefers σ a b₁ b₂) :
    WeaklyPrefers σ a b₁ b₂ :=
  le_of_lt h

theorem prefers_of_weaklyPrefers_of_ne {σ : Profile n} {a b₁ b₂ : Fin n}
    (h : WeaklyPrefers σ a b₁ b₂) (hne : b₁ ≠ b₂) : Prefers σ a b₁ b₂ :=
  lt_of_le_of_ne h fun heq ↦ hne ((σ a).symm.injective heq)

theorem weaklyPrefers_iff_eq_or_prefers (σ : Profile n) (a b₁ b₂ : Fin n) :
    WeaklyPrefers σ a b₁ b₂ ↔ b₁ = b₂ ∨ Prefers σ a b₁ b₂ := by
  constructor
  · intro h
    by_cases hne : b₁ = b₂
    · exact Or.inl hne
    · exact Or.inr (prefers_of_weaklyPrefers_of_ne h hne)
  · rintro (rfl | h)
    · exact le_rfl
    · exact le_of_lt h

theorem not_weaklyPrefers_iff (σ : Profile n) (a b₁ b₂ : Fin n) :
    ¬ WeaklyPrefers σ a b₁ b₂ ↔ Prefers σ a b₂ b₁ :=
  not_le

theorem not_prefers_iff (σ : Profile n) (a b₁ b₂ : Fin n) :
    ¬ Prefers σ a b₁ b₂ ↔ WeaklyPrefers σ a b₂ b₁ :=
  not_lt

/-- Agent `a`'s most preferred item overall (`top_a(B)`). -/
def topChoice (σ : Profile n) (a : Fin n) : Fin n :=
  σ a ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt⟩

theorem topChoice_rank (σ : Profile n) (a : Fin n) :
    (σ a).symm (topChoice σ a) = ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt⟩ := by
  simp [topChoice]

theorem topChoice_weaklyPrefers (σ : Profile n) (a b : Fin n) :
    WeaklyPrefers σ a (topChoice σ a) b := by
  simp [WeaklyPrefers, topChoice_rank, Fin.le_def]

theorem topChoice_prefers (σ : Profile n) (a : Fin n) {b : Fin n} (hb : b ≠ topChoice σ a) :
    Prefers σ a (topChoice σ a) b :=
  prefers_of_weaklyPrefers_of_ne (topChoice_weaklyPrefers σ a b) hb.symm

theorem eq_topChoice_of_weaklyPrefers {σ : Profile n} {a b : Fin n}
    (h : ∀ c, WeaklyPrefers σ a b c) : b = topChoice σ a :=
  (σ a).symm.injective (le_antisymm (h (topChoice σ a)) (topChoice_weaklyPrefers σ a b))

/-- Agent `a`'s most preferred item within a nonempty subset `S` (`top_a(S)`). -/
def topItem (σ : Profile n) (a : Fin n) (S : Finset (Fin n)) (hS : S.Nonempty) : Fin n :=
  σ a ((S.image (σ a).symm).min' (hS.image _))

/-- Agent `a`'s least preferred item within a nonempty subset `S` (`bottom_a(S)`). -/
def botItem (σ : Profile n) (a : Fin n) (S : Finset (Fin n)) (hS : S.Nonempty) : Fin n :=
  σ a ((S.image (σ a).symm).max' (hS.image _))

theorem topItem_mem (σ : Profile n) (a : Fin n) {S : Finset (Fin n)} (hS : S.Nonempty) :
    topItem σ a S hS ∈ S := by
  have hmem := Finset.min'_mem (S.image (σ a).symm) (hS.image _)
  rcases Finset.mem_image.mp hmem with ⟨b, hb, hbe⟩
  simpa [topItem, ← hbe] using hb

theorem topItem_weaklyPrefers (σ : Profile n) (a : Fin n) {S : Finset (Fin n)} (hS : S.Nonempty)
    {b : Fin n} (hb : b ∈ S) : WeaklyPrefers σ a (topItem σ a S hS) b := by
  simp only [WeaklyPrefers, topItem, Equiv.symm_apply_apply]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hb)

theorem botItem_mem (σ : Profile n) (a : Fin n) {S : Finset (Fin n)} (hS : S.Nonempty) :
    botItem σ a S hS ∈ S := by
  have hmem := Finset.max'_mem (S.image (σ a).symm) (hS.image _)
  rcases Finset.mem_image.mp hmem with ⟨b, hb, hbe⟩
  simpa [botItem, ← hbe] using hb

theorem weaklyPrefers_botItem (σ : Profile n) (a : Fin n) {S : Finset (Fin n)} (hS : S.Nonempty)
    {b : Fin n} (hb : b ∈ S) : WeaklyPrefers σ a b (botItem σ a S hS) := by
  simp only [WeaklyPrefers, botItem, Equiv.symm_apply_apply]
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ hb)

theorem prefers_botItem (σ : Profile n) (a : Fin n) {S : Finset (Fin n)} (hS : S.Nonempty)
    {b : Fin n} (hb : b ∈ S) (hne : b ≠ botItem σ a S hS) :
    Prefers σ a b (botItem σ a S hS) :=
  prefers_of_weaklyPrefers_of_ne (weaklyPrefers_botItem σ a hS hb) hne

theorem eq_botItem_of_weaklyPrefers {σ : Profile n} {a b : Fin n} {S : Finset (Fin n)}
    (hS : S.Nonempty) (hb : b ∈ S) (h : ∀ c ∈ S, WeaklyPrefers σ a c b) :
    b = botItem σ a S hS :=
  (σ a).symm.injective
    (le_antisymm (weaklyPrefers_botItem σ a hS hb) (h _ (botItem_mem σ a hS)))

/-- Consistency of a line metric `d` with preference profile `σ` (`d ∈ ρ(σ)`):
whenever `b ≻_a c`, `d(a, b) ≤ d(a, c)`. -/
@[expose] def LineMetric.Consistent (d : LineMetric n) (σ : Profile n) : Prop :=
  ∀ a b c : Fin n, Prefers σ a b c → d.dist a b ≤ d.dist a c

/-- An instance `σ` has a nonempty set of consistent line metrics (`ρ(σ) ≠ ∅`). -/
@[expose] def HasConsistentMetric (σ : Profile n) : Prop :=
  ∃ d : LineMetric n, d.Consistent σ

theorem LineMetric.Consistent.dist_le_of_weaklyPrefers {d : LineMetric n} {σ : Profile n}
    (hd : d.Consistent σ) {a b c : Fin n} (h : WeaklyPrefers σ a b c) :
    d.dist a b ≤ d.dist a c := by
  rcases (weaklyPrefers_iff_eq_or_prefers σ a b c).mp h with rfl | hlt
  · exact le_rfl
  · exact hd a b c hlt

theorem LineMetric.Consistent.prefers_of_dist_lt {d : LineMetric n} {σ : Profile n}
    (hd : d.Consistent σ) {a b c : Fin n} (h : d.dist a b < d.dist a c) :
    Prefers σ a b c := by
  by_contra hnot
  have hle := hd.dist_le_of_weaklyPrefers ((not_prefers_iff σ a b c).mp hnot)
  linarith

theorem LineMetric.Consistent.topChoice_dist_le {d : LineMetric n} {σ : Profile n}
    (hd : d.Consistent σ) (a b : Fin n) : d.dist a (topChoice σ a) ≤ d.dist a b :=
  hd.dist_le_of_weaklyPrefers (topChoice_weaklyPrefers σ a b)

theorem LineMetric.consistent_reflect_iff {d : LineMetric n} {σ : Profile n} :
    d.reflect.Consistent σ ↔ d.Consistent σ := by
  simp [LineMetric.Consistent]

/-- The set `B_+` of items ranked first by at least one agent. -/
def topChoiceSet (σ : Profile n) : Finset (Fin n) :=
  Finset.univ.image (topChoice σ)

theorem mem_topChoiceSet_iff {σ : Profile n} {b : Fin n} :
    b ∈ topChoiceSet σ ↔ ∃ a : Fin n, topChoice σ a = b := by
  simp [topChoiceSet]

theorem topChoice_mem_topChoiceSet (σ : Profile n) (a : Fin n) :
    topChoice σ a ∈ topChoiceSet σ :=
  Finset.mem_image_of_mem _ (Finset.mem_univ a)

theorem topChoiceSet_nonempty (σ : Profile n) (hn : 0 < n) : (topChoiceSet σ).Nonempty :=
  ⟨topChoice σ ⟨0, hn⟩, topChoice_mem_topChoiceSet σ ⟨0, hn⟩⟩

/-- The set `B_ext` of items ranked last within `B_+` by at least one agent. -/
def extremeItems (σ : Profile n) : Finset (Fin n) :=
  Finset.univ.image fun a ↦
    botItem σ a (topChoiceSet σ) ⟨topChoice σ a, topChoice_mem_topChoiceSet σ a⟩

theorem mem_extremeItems_iff {σ : Profile n} {e : Fin n} :
    e ∈ extremeItems σ ↔
      ∃ a : Fin n,
        botItem σ a (topChoiceSet σ) ⟨topChoice σ a, topChoice_mem_topChoiceSet σ a⟩ = e := by
  simp [extremeItems]

theorem extremeItems_subset_topChoiceSet (σ : Profile n) :
    extremeItems σ ⊆ topChoiceSet σ := by
  intro e he
  rcases mem_extremeItems_iff.mp he with ⟨a, rfl⟩
  exact botItem_mem σ a _

/-- The leftmost top-choice item `b_ℓ ∈ B_+` under line metric `d`. -/
noncomputable def leftExtreme (d : LineMetric n) (σ : Profile n) (hn : 0 < n) : Fin n :=
  Classical.choose (Finset.exists_min_image (topChoiceSet σ) d.itemPos (topChoiceSet_nonempty σ hn))

/-- The rightmost top-choice item `b_r ∈ B_+` under line metric `d`. -/
noncomputable def rightExtreme (d : LineMetric n) (σ : Profile n) (hn : 0 < n) : Fin n :=
  Classical.choose (Finset.exists_max_image (topChoiceSet σ) d.itemPos (topChoiceSet_nonempty σ hn))

theorem leftExtreme_mem (d : LineMetric n) (σ : Profile n) (hn : 0 < n) :
    leftExtreme d σ hn ∈ topChoiceSet σ :=
  (Classical.choose_spec
    (Finset.exists_min_image (topChoiceSet σ) d.itemPos (topChoiceSet_nonempty σ hn))).1

theorem leftExtreme_le (d : LineMetric n) (σ : Profile n) (hn : 0 < n) {b : Fin n}
    (hb : b ∈ topChoiceSet σ) : d.itemPos (leftExtreme d σ hn) ≤ d.itemPos b :=
  (Classical.choose_spec
    (Finset.exists_min_image (topChoiceSet σ) d.itemPos (topChoiceSet_nonempty σ hn))).2 b hb

theorem rightExtreme_mem (d : LineMetric n) (σ : Profile n) (hn : 0 < n) :
    rightExtreme d σ hn ∈ topChoiceSet σ :=
  (Classical.choose_spec
    (Finset.exists_max_image (topChoiceSet σ) d.itemPos (topChoiceSet_nonempty σ hn))).1

theorem le_rightExtreme (d : LineMetric n) (σ : Profile n) (hn : 0 < n) {b : Fin n}
    (hb : b ∈ topChoiceSet σ) : d.itemPos b ≤ d.itemPos (rightExtreme d σ hn) :=
  (Classical.choose_spec
    (Finset.exists_max_image (topChoiceSet σ) d.itemPos (topChoiceSet_nonempty σ hn))).2 b hb

theorem leftExtreme_le_rightExtreme (d : LineMetric n) (σ : Profile n) (hn : 0 < n) :
    d.itemPos (leftExtreme d σ hn) ≤ d.itemPos (rightExtreme d σ hn) :=
  leftExtreme_le d σ hn (rightExtreme_mem d σ hn)

theorem leftExtreme_reflect (d : LineMetric n) (σ : Profile n) (hn : 0 < n) :
    leftExtreme d.reflect σ hn = rightExtreme d σ hn := by
  apply d.itemPos_injective
  have h1 : -d.itemPos (leftExtreme d.reflect σ hn) ≤ -d.itemPos (rightExtreme d σ hn) :=
    leftExtreme_le d.reflect σ hn (rightExtreme_mem d σ hn)
  have h2 : d.itemPos (leftExtreme d.reflect σ hn) ≤ d.itemPos (rightExtreme d σ hn) :=
    le_rightExtreme d σ hn (leftExtreme_mem d.reflect σ hn)
  linarith

theorem rightExtreme_reflect (d : LineMetric n) (σ : Profile n) (hn : 0 < n) :
    rightExtreme d.reflect σ hn = leftExtreme d σ hn := by
  have := leftExtreme_reflect d.reflect σ hn
  simpa using this.symm

/-- The set `B_in` of sortable inlier items: items weakly preferred to some extreme item in `B_ext`
by at least one agent. When `d` is consistent with `σ`, `B_ext = {b_ℓ, b_r}`, so this agrees
identically with `{b ∈ B : ∃ a ∈ A, b ⪰_a b_ℓ ∨ b ⪰_a b_r}`. -/
def inlierSet (σ : Profile n) : Finset (Fin n) :=
  Finset.univ.filter fun b ↦ ∃ a : Fin n, ∃ e ∈ extremeItems σ, WeaklyPrefers σ a b e

/-- The set `B_out = B \ B_in` of outlier items. -/
def outlierSet (σ : Profile n) : Finset (Fin n) :=
  Finset.univ \ inlierSet σ

theorem mem_inlierSet_iff {σ : Profile n} {b : Fin n} :
    b ∈ inlierSet σ ↔ ∃ a : Fin n, ∃ e ∈ extremeItems σ, WeaklyPrefers σ a b e := by
  simp [inlierSet]

theorem mem_outlierSet_iff {σ : Profile n} {b : Fin n} :
    b ∈ outlierSet σ ↔ b ∉ inlierSet σ := by
  simp [outlierSet]

theorem extremeItems_subset_inlierSet (σ : Profile n) (hn : 0 < n) :
    extremeItems σ ⊆ inlierSet σ := by
  intro e he
  exact mem_inlierSet_iff.mpr ⟨⟨0, hn⟩, e, he, weaklyPrefers_refl σ _ e⟩

theorem topChoiceSet_subset_inlierSet (σ : Profile n) :
    topChoiceSet σ ⊆ inlierSet σ := by
  intro b hb
  rcases mem_topChoiceSet_iff.mp hb with ⟨a, rfl⟩
  let e := botItem σ a (topChoiceSet σ) ⟨topChoice σ a, topChoice_mem_topChoiceSet σ a⟩
  have he : e ∈ extremeItems σ := mem_extremeItems_iff.mpr ⟨a, rfl⟩
  exact mem_inlierSet_iff.mpr ⟨a, e, he, topChoice_weaklyPrefers σ a e⟩

end Preferences

/-! ### Top-`k` cost, distortion, consistency, and robustness -/

section CostAndDistortion

variable {n : ℕ}

/-- The top-`k` cost `cost_k(M, d)` of matching `M` under line metric `d`: the maximum sum of
assigned edge distances over all `k`-element subsets of agents. -/
noncomputable def topKCost (M : Matching n) (d : LineMetric n) (k : ℕ) : ℝ :=
  if hk : k ≤ n then
    ((Finset.univ.powersetCard k).image fun S : Finset (Fin n) ↦
      ∑ a ∈ S, d.dist a (M a)).max'
        ((Finset.powersetCard_nonempty.mpr (by simpa using hk)).image _)
  else 0

theorem sum_le_topKCost (M : Matching n) (d : LineMetric n) {k : ℕ} {S : Finset (Fin n)}
    (hS : S.card = k) : ∑ a ∈ S, d.dist a (M a) ≤ topKCost M d k := by
  have hk : k ≤ n := by
    rw [← hS]
    exact (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)
  simp only [topKCost, hk, ↓reduceDIte]
  exact Finset.le_max'
    ((Finset.univ.powersetCard k).image fun S : Finset (Fin n) ↦ ∑ a ∈ S, d.dist a (M a))
    (∑ a ∈ S, d.dist a (M a))
    (Finset.mem_image.mpr
      ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hS⟩, rfl⟩)

theorem exists_card_eq_sum_eq_topKCost (M : Matching n) (d : LineMetric n) {k : ℕ} (hk : k ≤ n) :
    ∃ S : Finset (Fin n), S.card = k ∧ ∑ a ∈ S, d.dist a (M a) = topKCost M d k := by
  simp only [topKCost, hk, ↓reduceDIte]
  have hmem := Finset.max'_mem
    ((Finset.univ.powersetCard k).image fun S : Finset (Fin n) ↦ ∑ a ∈ S, d.dist a (M a))
    ((Finset.powersetCard_nonempty.mpr (by simpa using hk)).image _)
  rcases Finset.mem_image.mp hmem with ⟨S, hS, hEq⟩
  exact ⟨S, (Finset.mem_powersetCard.mp hS).2, hEq⟩

theorem topKCost_le_iff (M : Matching n) (d : LineMetric n) {k : ℕ} (hk : k ≤ n) {c : ℝ} :
    topKCost M d k ≤ c ↔ ∀ S : Finset (Fin n), S.card = k → ∑ a ∈ S, d.dist a (M a) ≤ c := by
  constructor
  · intro h S hS
    exact (sum_le_topKCost M d hS).trans h
  · intro h
    obtain ⟨S, hS, hEq⟩ := exists_card_eq_sum_eq_topKCost M d hk
    rw [← hEq]
    exact h S hS

theorem topKCost_nonneg (M : Matching n) (d : LineMetric n) (k : ℕ) : 0 ≤ topKCost M d k := by
  by_cases hk : k ≤ n
  · obtain ⟨S, -, hEq⟩ := exists_card_eq_sum_eq_topKCost M d hk
    rw [← hEq]
    exact Finset.sum_nonneg fun a _ ↦ d.dist_nonneg a (M a)
  · simp [topKCost, hk]

theorem topKCost_pos (M : Matching n) (d : LineMetric n) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    0 < topKCost M d k := by
  obtain ⟨S, hS, hEq⟩ := exists_card_eq_sum_eq_topKCost M d hkn
  rw [← hEq]
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  exact Finset.sum_pos (fun a _ ↦ d.dist_pos a (M a)) hne

@[simp] theorem topKCost_reflect (M : Matching n) (d : LineMetric n) (k : ℕ) :
    topKCost M d.reflect k = topKCost M d k := by
  simp [topKCost]

/-- The minimum top-`k` cost over all perfect matchings for line metric `d`. -/
noncomputable def optTopKCost (d : LineMetric n) (k : ℕ) : ℝ :=
  (Finset.univ.image fun M : Matching n ↦ topKCost M d k).min'
    (Finset.univ_nonempty.image _)

theorem optTopKCost_le (M : Matching n) (d : LineMetric n) (k : ℕ) :
    optTopKCost d k ≤ topKCost M d k :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ M))

theorem exists_optTopKCost (d : LineMetric n) (k : ℕ) :
    ∃ M : Matching n, topKCost M d k = optTopKCost d k := by
  have hmem := Finset.min'_mem
    (Finset.univ.image fun M : Matching n ↦ topKCost M d k)
    (Finset.univ_nonempty.image _)
  rcases Finset.mem_image.mp hmem with ⟨M, -, hEq⟩
  exact ⟨M, hEq⟩

theorem optTopKCost_pos (d : LineMetric n) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    0 < optTopKCost d k := by
  obtain ⟨M, hM⟩ := exists_optTopKCost d k
  rw [← hM]
  exact topKCost_pos M d hk1 hkn

@[simp] theorem optTopKCost_reflect (d : LineMetric n) (k : ℕ) :
    optTopKCost d.reflect k = optTopKCost d k := by
  simp [optTopKCost]

/-- A perfect matching `M` is optimal for top-`k` cost under line metric `d`. -/
@[expose] def IsOptimalFor (d : LineMetric n) (k : ℕ) (M : Matching n) : Prop :=
  topKCost M d k = optTopKCost d k

theorem IsOptimalFor.of_le_all {d : LineMetric n} {k : ℕ} {M : Matching n}
    (h : ∀ M' : Matching n, topKCost M d k ≤ topKCost M' d k) : IsOptimalFor d k M := by
  apply le_antisymm
  · obtain ⟨M', hM'⟩ := exists_optTopKCost d k
    rw [← hM']
    exact h M'
  · exact optTopKCost_le M d k

/-- Top-`k` distortion `distortion_k(M, d)` of matching `M` on line metric `d`, valued in `ℝ≥0∞`. -/
noncomputable def distortion (M : Matching n) (d : LineMetric n) (k : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (topKCost M d k / optTopKCost d k)

@[simp] theorem distortion_reflect (M : Matching n) (d : LineMetric n) (k : ℕ) :
    distortion M d.reflect k = distortion M d k := by
  simp [distortion]

theorem one_le_distortion (M : Matching n) (d : LineMetric n) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) : 1 ≤ distortion M d k := by
  rw [distortion, ← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  have hpos := optTopKCost_pos d hk1 hkn
  exact (one_le_div hpos).mpr (optTopKCost_le M d k)

theorem distortion_eq_one_of_isOptimal {M : Matching n} {d : LineMetric n} {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (h : IsOptimalFor d k M) : distortion M d k = 1 := by
  have hpos := optTopKCost_pos d hk1 hkn
  rw [distortion, h, div_self (ne_of_gt hpos), ENNReal.ofReal_one]

theorem distortion_le_of_mul {M : Matching n} {d : LineMetric n} {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) {α : ℝ}
    (h : topKCost M d k ≤ α * optTopKCost d k) : distortion M d k ≤ ENNReal.ofReal α := by
  apply ENNReal.ofReal_le_ofReal
  exact (div_le_iff₀ (optTopKCost_pos d hk1 hkn)).mpr h

theorem le_distortion_of_mul {M : Matching n} {d : LineMetric n} {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) {α : ℝ}
    (h : α * optTopKCost d k ≤ topKCost M d k) : ENNReal.ofReal α ≤ distortion M d k := by
  apply ENNReal.ofReal_le_ofReal
  exact (le_div_iff₀ (optTopKCost_pos d hk1 hkn)).mpr h

theorem distortion_le_distortion {M₁ M₂ : Matching n} {d : LineMetric n} {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (h : topKCost M₁ d k ≤ topKCost M₂ d k) :
    distortion M₁ d k ≤ distortion M₂ d k := by
  apply ENNReal.ofReal_le_ofReal
  exact div_le_div_of_nonneg_right h (le_of_lt (optTopKCost_pos d hk1 hkn))

/-- Worst-case top-`k` distortion `distortion_k(M, σ)` over all line metrics consistent with `σ`. -/
noncomputable def instanceDistortion (M : Matching n) (σ : Profile n) (k : ℕ) : ℝ≥0∞ :=
  ⨆ (d : LineMetric n) (_ : d.Consistent σ), distortion M d k

theorem distortion_le_instanceDistortion {M : Matching n} {σ : Profile n} {d : LineMetric n}
    (hd : d.Consistent σ) (k : ℕ) : distortion M d k ≤ instanceDistortion M σ k :=
  le_iSup₂_of_le d hd le_rfl

theorem instanceDistortion_le_iff {M : Matching n} {σ : Profile n} {k : ℕ} {c : ℝ≥0∞} :
    instanceDistortion M σ k ≤ c ↔ ∀ d : LineMetric n, d.Consistent σ → distortion M d k ≤ c := by
  simp [instanceDistortion]

/-- Top-`k` consistency of a learning-augmented mechanism `F` taking a predicted matching. -/
noncomputable def consistency (F : Profile n → Matching n → Matching n) (k : ℕ) : ℝ≥0∞ :=
  ⨆ (σ : Profile n) (Mhat : Matching n) (d : LineMetric n)
    (_ : d.Consistent σ ∧ IsOptimalFor d k Mhat), distortion (F σ Mhat) d k

theorem distortion_le_consistency {F : Profile n → Matching n → Matching n} {σ : Profile n}
    {Mhat : Matching n} {d : LineMetric n} {k : ℕ}
    (hd : d.Consistent σ) (hopt : IsOptimalFor d k Mhat) :
    distortion (F σ Mhat) d k ≤ consistency F k :=
  le_iSup_of_le σ (le_iSup_of_le Mhat (le_iSup_of_le d (le_iSup_of_le ⟨hd, hopt⟩ le_rfl)))

theorem consistency_le_iff {F : Profile n → Matching n → Matching n} {k : ℕ} {c : ℝ≥0∞} :
    consistency F k ≤ c ↔
      ∀ (σ : Profile n) (Mhat : Matching n) (d : LineMetric n),
        d.Consistent σ → IsOptimalFor d k Mhat → distortion (F σ Mhat) d k ≤ c := by
  simp [consistency]

/-- Top-`k` robustness of a learning-augmented mechanism `F` taking a predicted matching. -/
noncomputable def robustness (F : Profile n → Matching n → Matching n) (k : ℕ) : ℝ≥0∞ :=
  ⨆ (σ : Profile n) (Mhat : Matching n) (d : LineMetric n)
    (_ : d.Consistent σ), distortion (F σ Mhat) d k

theorem distortion_le_robustness {F : Profile n → Matching n → Matching n} {σ : Profile n}
    {Mhat : Matching n} {d : LineMetric n} (hd : d.Consistent σ) (k : ℕ) :
    distortion (F σ Mhat) d k ≤ robustness F k :=
  le_iSup_of_le σ (le_iSup_of_le Mhat (le_iSup_of_le d (le_iSup_of_le hd le_rfl)))

theorem robustness_le_iff {F : Profile n → Matching n → Matching n} {k : ℕ} {c : ℝ≥0∞} :
    robustness F k ≤ c ↔
      ∀ (σ : Profile n) (Mhat : Matching n) (d : LineMetric n),
        d.Consistent σ → distortion (F σ Mhat) d k ≤ c := by
  simp [robustness]

end CostAndDistortion

/-! ### Swaps, uncrossing, and assortative optimality -/

section UncrossingAndAssortative

variable {n : ℕ}

/-- The `(a₁, a₂)`-swap of matching `M`, exchanging the items assigned to `a₁` and `a₂`. -/
@[expose] def swapMatching (M : Matching n) (a₁ a₂ : Fin n) : Matching n :=
  (Equiv.swap a₁ a₂).trans M

@[simp] theorem swapMatching_apply_left (M : Matching n) (a₁ a₂ : Fin n) :
    swapMatching M a₁ a₂ a₁ = M a₂ := by
  simp [swapMatching]

@[simp] theorem swapMatching_apply_right (M : Matching n) (a₁ a₂ : Fin n) :
    swapMatching M a₁ a₂ a₂ = M a₁ := by
  simp [swapMatching]

theorem swapMatching_apply_of_ne (M : Matching n) {a₁ a₂ a : Fin n}
    (h₁ : a ≠ a₁) (h₂ : a ≠ a₂) : swapMatching M a₁ a₂ a = M a := by
  simp [swapMatching, Equiv.swap_apply_of_ne_of_ne h₁ h₂]

theorem swapMatching_symm (M : Matching n) (a₁ a₂ : Fin n) :
    swapMatching M a₂ a₁ = swapMatching M a₁ a₂ := by
  ext a
  simp [swapMatching, Equiv.swap_comm]

@[simp] theorem swapMatching_swapMatching (M : Matching n) (a₁ a₂ : Fin n) :
    swapMatching (swapMatching M a₁ a₂) a₁ a₂ = M := by
  ext a
  simp [swapMatching]

/-- Two-agent uncrossing inequality for top-1 cost (`eq:crossing-max`). -/
theorem uncrossing_max_le {x₁ x₂ y₁ y₂ : ℝ} (hx : x₁ < x₂) (hy : y₁ < y₂) :
    max |x₁ - y₁| |x₂ - y₂| ≤ max |x₁ - y₂| |x₂ - y₁| := by
  have h1 : |x₁ - y₁| ≤ max |x₁ - y₂| |x₂ - y₁| := by
    rw [abs_le]
    constructor
    · linarith [neg_le_abs (x₁ - y₂), le_max_left |x₁ - y₂| |x₂ - y₁|]
    · linarith [le_abs_self (x₂ - y₁), le_max_right |x₁ - y₂| |x₂ - y₁|]
  have h2 : |x₂ - y₂| ≤ max |x₁ - y₂| |x₂ - y₁| := by
    rw [abs_le]
    constructor
    · linarith [neg_le_abs (x₁ - y₂), le_max_left |x₁ - y₂| |x₂ - y₁|]
    · linarith [le_abs_self (x₂ - y₁), le_max_right |x₁ - y₂| |x₂ - y₁|]
  exact max_le h1 h2

/-- Two-agent uncrossing inequality for top-2 cost (`eq:crossing-sum`). -/
theorem uncrossing_sum_le {x₁ x₂ y₁ y₂ : ℝ} (hx : x₁ < x₂) (hy : y₁ < y₂) :
    |x₁ - y₁| + |x₂ - y₂| ≤ |x₁ - y₂| + |x₂ - y₁| := by
  have h1 := le_abs_self (x₁ - y₂)
  have h2 := neg_le_abs (x₁ - y₂)
  have h3 := le_abs_self (x₂ - y₁)
  have h4 := neg_le_abs (x₂ - y₁)
  rcases le_total x₁ y₁ with hxy1 | hxy1 <;> rcases le_total x₂ y₂ with hxy2 | hxy2
  · rw [abs_of_nonpos (sub_nonpos.mpr hxy1), abs_of_nonpos (sub_nonpos.mpr hxy2)]; linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr hxy1), abs_of_nonneg (sub_nonneg.mpr hxy2)]; linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr hxy1), abs_of_nonpos (sub_nonpos.mpr hxy2)]; linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr hxy1), abs_of_nonneg (sub_nonneg.mpr hxy2)]; linarith

/-- **Lemma (`lem:uncrossing`, Uncrossing weakly decreases cost)**:
Let `M'` be the `(a₁, a₂)`-swap of matching `M` with `a₁ < a₂` and `M(a₂) < M(a₁)` on the line.
Then `cost_k(M', d) ≤ cost_k(M, d)` for every `k ≤ n`. -/
theorem uncrossing_topKCost_le (M : Matching n) (d : LineMetric n) {a₁ a₂ : Fin n}
    (ha : d.agentPos a₁ < d.agentPos a₂) (hb : d.itemPos (M a₂) < d.itemPos (M a₁))
    {k : ℕ} (hk : k ≤ n) :
    topKCost (swapMatching M a₁ a₂) d k ≤ topKCost M d k := by
  have hne : a₁ ≠ a₂ := fun h ↦ by subst h; exact lt_irrefl _ ha
  have hmax : max (d.dist a₁ (M a₂)) (d.dist a₂ (M a₁)) ≤
      max (d.dist a₁ (M a₁)) (d.dist a₂ (M a₂)) :=
    uncrossing_max_le ha hb
  have hsum : d.dist a₁ (M a₂) + d.dist a₂ (M a₁) ≤
      d.dist a₁ (M a₁) + d.dist a₂ (M a₂) :=
    uncrossing_sum_le ha hb
  rw [topKCost_le_iff _ _ hk]
  intro S hS
  by_cases h1 : a₁ ∈ S <;> by_cases h2 : a₂ ∈ S
  · -- Both `a₁` and `a₂` are in `S`: keep `T = S` and apply `hsum`.
    let S' := (S.erase a₁).erase a₂
    have ha₂_in : a₂ ∈ S.erase a₁ := Finset.mem_erase.mpr ⟨hne.symm, h2⟩
    have hsumM' : ∑ a ∈ S, d.dist a (swapMatching M a₁ a₂ a) =
        d.dist a₁ (M a₂) + d.dist a₂ (M a₁) + ∑ a ∈ S', d.dist a (M a) := by
      rw [← Finset.add_sum_erase _ _ h1, ← Finset.add_sum_erase _ _ ha₂_in]
      simp only [swapMatching_apply_left, swapMatching_apply_right]
      have hrest : ∑ a ∈ S', d.dist a (swapMatching M a₁ a₂ a) = ∑ a ∈ S', d.dist a (M a) := by
        refine Finset.sum_congr rfl fun a ha' ↦ ?_
        have ha2 : a ≠ a₂ := (Finset.mem_erase.mp ha').1
        have ha1 : a ≠ a₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp ha').2).1
        rw [swapMatching_apply_of_ne M ha1 ha2]
      rw [hrest]; ring
    have hsumM : ∑ a ∈ S, d.dist a (M a) =
        d.dist a₁ (M a₁) + d.dist a₂ (M a₂) + ∑ a ∈ S', d.dist a (M a) := by
      rw [← Finset.add_sum_erase _ _ h1, ← Finset.add_sum_erase _ _ ha₂_in]; ring
    exact (by linarith : ∑ a ∈ S, d.dist a (swapMatching M a₁ a₂ a) ≤
      ∑ a ∈ S, d.dist a (M a)).trans (sum_le_topKCost M d hS)
  · -- Only `a₁ ∈ S`: compare with `T = S` and `T = insert a₂ (S.erase a₁)`.
    let S' := S.erase a₁
    have ha₂_notin : a₂ ∉ S' := fun h ↦ h2 (Finset.mem_of_mem_erase h)
    have hrest : ∑ a ∈ S', d.dist a (swapMatching M a₁ a₂ a) = ∑ a ∈ S', d.dist a (M a) := by
      refine Finset.sum_congr rfl fun a ha' ↦ ?_
      have ha1 : a ≠ a₁ := (Finset.mem_erase.mp ha').1
      have ha2 : a ≠ a₂ := fun heq ↦ h2 (heq ▸ Finset.mem_of_mem_erase ha')
      rw [swapMatching_apply_of_ne M ha1 ha2]
    have hsumM' : ∑ a ∈ S, d.dist a (swapMatching M a₁ a₂ a) =
        d.dist a₁ (M a₂) + ∑ a ∈ S', d.dist a (M a) := by
      rw [← Finset.add_sum_erase _ _ h1, swapMatching_apply_left, hrest]
    have hbound : d.dist a₁ (M a₂) ≤ max (d.dist a₁ (M a₁)) (d.dist a₂ (M a₂)) :=
      (le_max_left _ _).trans hmax
    rcases le_max_iff.mp hbound with hle1 | hle2
    · have hsumM : ∑ a ∈ S, d.dist a (M a) = d.dist a₁ (M a₁) + ∑ a ∈ S', d.dist a (M a) :=
        (Finset.add_sum_erase _ _ h1).symm
      exact (by linarith : ∑ a ∈ S, d.dist a (swapMatching M a₁ a₂ a) ≤
        ∑ a ∈ S, d.dist a (M a)).trans (sum_le_topKCost M d hS)
    · let T := insert a₂ S'
      have hTcard : T.card = k := by
        rw [Finset.card_insert_of_notMem ha₂_notin, Finset.card_erase_of_mem h1, hS]
        have hpos : 0 < k := hS ▸ Finset.card_pos.mpr ⟨a₁, h1⟩
        omega
      have hsumT : ∑ a ∈ T, d.dist a (M a) = d.dist a₂ (M a₂) + ∑ a ∈ S', d.dist a (M a) :=
        Finset.sum_insert ha₂_notin
      exact (by linarith : ∑ a ∈ S, d.dist a (swapMatching M a₁ a₂ a) ≤
        ∑ a ∈ T, d.dist a (M a)).trans (sum_le_topKCost M d hTcard)
  · -- Only `a₂ ∈ S`: compare with `T = S` and `T = insert a₁ (S.erase a₂)`.
    let S' := S.erase a₂
    have ha₁_notin : a₁ ∉ S' := fun h ↦ h1 (Finset.mem_of_mem_erase h)
    have hrest : ∑ a ∈ S', d.dist a (swapMatching M a₁ a₂ a) = ∑ a ∈ S', d.dist a (M a) := by
      refine Finset.sum_congr rfl fun a ha' ↦ ?_
      have ha2 : a ≠ a₂ := (Finset.mem_erase.mp ha').1
      have ha1 : a ≠ a₁ := fun heq ↦ h1 (heq ▸ Finset.mem_of_mem_erase ha')
      rw [swapMatching_apply_of_ne M ha1 ha2]
    have hsumM' : ∑ a ∈ S, d.dist a (swapMatching M a₁ a₂ a) =
        d.dist a₂ (M a₁) + ∑ a ∈ S', d.dist a (M a) := by
      rw [← Finset.add_sum_erase _ _ h2, swapMatching_apply_right, hrest]
    have hbound : d.dist a₂ (M a₁) ≤ max (d.dist a₁ (M a₁)) (d.dist a₂ (M a₂)) :=
      (le_max_right _ _).trans hmax
    rcases le_max_iff.mp hbound with hle1 | hle2
    · let T := insert a₁ S'
      have hTcard : T.card = k := by
        rw [Finset.card_insert_of_notMem ha₁_notin, Finset.card_erase_of_mem h2, hS]
        have hpos : 0 < k := hS ▸ Finset.card_pos.mpr ⟨a₂, h2⟩
        omega
      have hsumT : ∑ a ∈ T, d.dist a (M a) = d.dist a₁ (M a₁) + ∑ a ∈ S', d.dist a (M a) :=
        Finset.sum_insert ha₁_notin
      exact (by linarith : ∑ a ∈ S, d.dist a (swapMatching M a₁ a₂ a) ≤
        ∑ a ∈ T, d.dist a (M a)).trans (sum_le_topKCost M d hTcard)
    · have hsumM : ∑ a ∈ S, d.dist a (M a) = d.dist a₂ (M a₂) + ∑ a ∈ S', d.dist a (M a) :=
        (Finset.add_sum_erase _ _ h2).symm
      exact (by linarith : ∑ a ∈ S, d.dist a (swapMatching M a₁ a₂ a) ≤
        ∑ a ∈ S, d.dist a (M a)).trans (sum_le_topKCost M d hS)
  · -- Neither `a₁` nor `a₂` is in `S`: sum is unchanged.
    have heq : ∑ a ∈ S, d.dist a (swapMatching M a₁ a₂ a) = ∑ a ∈ S, d.dist a (M a) := by
      refine Finset.sum_congr rfl fun a ha' ↦ ?_
      rw [swapMatching_apply_of_ne M (fun h ↦ h1 (by rwa [← h])) (fun h ↦ h2 (by rwa [← h]))]
    rw [heq]
    exact sum_le_topKCost M d hS

/-- The left-to-right assortative matching `M^*` for line metric `d`, pairing the `r`-th leftmost
agent with the `r`-th leftmost item. -/
noncomputable def assortativeMatching (d : LineMetric n) : Matching n :=
  (Tuple.sort d.agentPos).symm.trans (Tuple.sort d.itemPos)

/-- Positional rank `π_A(a)` of agent `a` from left to right on the line. -/
noncomputable def agentRank (d : LineMetric n) : Equiv.Perm (Fin n) :=
  (Tuple.sort d.agentPos).symm

/-- Positional rank `π_B(b)` of item `b` from left to right on the line. -/
noncomputable def itemRank (d : LineMetric n) : Equiv.Perm (Fin n) :=
  (Tuple.sort d.itemPos).symm

theorem agentRank_lt_iff (d : LineMetric n) {a₁ a₂ : Fin n} :
    agentRank d a₁ < agentRank d a₂ ↔ d.agentPos a₁ < d.agentPos a₂ := by
  have hstrict : StrictMono (d.agentPos ∘ Tuple.sort d.agentPos) :=
    (Tuple.monotone_sort d.agentPos).strictMono_of_injective
      (d.agentPos_injective.comp (Tuple.sort d.agentPos).injective)
  have hiff := hstrict.lt_iff_lt (a := agentRank d a₁) (b := agentRank d a₂)
  simpa [agentRank] using hiff.symm

theorem itemRank_lt_iff (d : LineMetric n) {b₁ b₂ : Fin n} :
    itemRank d b₁ < itemRank d b₂ ↔ d.itemPos b₁ < d.itemPos b₂ := by
  have hstrict : StrictMono (d.itemPos ∘ Tuple.sort d.itemPos) :=
    (Tuple.monotone_sort d.itemPos).strictMono_of_injective
      (d.itemPos_injective.comp (Tuple.sort d.itemPos).injective)
  have hiff := hstrict.lt_iff_lt (a := itemRank d b₁) (b := itemRank d b₂)
  simpa [itemRank] using hiff.symm

theorem itemRank_assortativeMatching (d : LineMetric n) (a : Fin n) :
    itemRank d (assortativeMatching d a) = agentRank d a := by
  simp [assortativeMatching, agentRank, itemRank]

theorem assortativeMatching_mono_iff (d : LineMetric n) {a₁ a₂ : Fin n} :
    d.itemPos (assortativeMatching d a₁) < d.itemPos (assortativeMatching d a₂) ↔
      d.agentPos a₁ < d.agentPos a₂ := by
  rw [← itemRank_lt_iff, itemRank_assortativeMatching, itemRank_assortativeMatching,
    agentRank_lt_iff]

theorem eq_assortativeMatching_of_strictMono (d : LineMetric n) {M : Matching n}
    (h : ∀ a₁ a₂ : Fin n, d.agentPos a₁ < d.agentPos a₂ → d.itemPos (M a₁) < d.itemPos (M a₂)) :
    M = assortativeMatching d := by
  -- Express `itemRank d ∘ M ∘ (agentRank d).symm` as a strictly monotone bijection on `Fin n`.
  let f : Fin n ≃ Fin n := (agentRank d).symm.trans (M.trans (itemRank d))
  have hf : StrictMono f := by
    intro i j hij
    change itemRank d (M ((agentRank d).symm i)) < itemRank d (M ((agentRank d).symm j))
    rw [itemRank_lt_iff]
    apply h
    rw [← agentRank_lt_iff]
    simpa using hij
  have hfid : ∀ i : Fin n, f i = i := fun i ↦ by
    have hmono : ∀ k : Fin n, k.val ≤ (f k).val := fun k ↦ hf.id_le k
    have hsum : ∑ k : Fin n, k.val = ∑ k : Fin n, (f k).val :=
      (Equiv.sum_comp f (fun k : Fin n ↦ k.val)).symm
    have heq : ∀ k ∈ (Finset.univ : Finset (Fin n)), k.val = (f k).val :=
      (Finset.sum_eq_sum_iff_of_le fun k _ ↦ hmono k).mp hsum
    exact Fin.ext (heq i (Finset.mem_univ i)).symm
  apply Equiv.ext
  intro a
  apply (itemRank d).injective
  have := hfid (agentRank d a)
  simpa [f, itemRank_assortativeMatching] using this

@[simp] theorem assortativeMatching_reflect (d : LineMetric n) :
    assortativeMatching d.reflect = assortativeMatching d := by
  symm
  apply eq_assortativeMatching_of_strictMono d.reflect
  intro a₁ a₂ h
  simp only [LineMetric.reflect_agentPos, LineMetric.reflect_itemPos, neg_lt_neg_iff] at h ⊢
  exact (assortativeMatching_mono_iff d).mpr h

/-- Number of crossed pairs in matching `M` under line metric `d`. -/
private noncomputable def crossingCount (d : LineMetric n) (M : Matching n) : ℕ :=
  (Finset.univ.filter fun p : Fin n × Fin n ↦
    d.agentPos p.1 < d.agentPos p.2 ∧ d.itemPos (M p.2) < d.itemPos (M p.1)).card

private theorem crossingCount_swap_lt (d : LineMetric n) (M : Matching n) {a₁ a₂ : Fin n}
    (ha : d.agentPos a₁ < d.agentPos a₂) (hb : d.itemPos (M a₂) < d.itemPos (M a₁)) :
    crossingCount d (swapMatching M a₁ a₂) < crossingCount d M := by
  classical
  let M' := swapMatching M a₁ a₂
  let C (N : Matching n) : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun p ↦
      d.agentPos p.1 < d.agentPos p.2 ∧ d.itemPos (N p.2) < d.itemPos (N p.1)
  change (C M').card < (C M).card
  have hne : a₁ ≠ a₂ := fun h ↦ by subst h; exact lt_irrefl _ ha
  let f (N : Matching n) (p : Fin n × Fin n) : ℕ :=
    if d.agentPos p.1 < d.agentPos p.2 ∧ d.itemPos (N p.2) < d.itemPos (N p.1) then 1 else 0
  have hcard (N : Matching n) : (C N).card = ∑ p : Fin n × Fin n, f N p := by
    simp only [C, f, Finset.card_filter]
  rw [hcard M', hcard M]
  let S₀ : Finset (Fin n × Fin n) := {(a₁, a₂), (a₂, a₁), (a₁, a₁), (a₂, a₂)}
  let S₁ (c : Fin n) : Finset (Fin n × Fin n) := {(c, a₁), (c, a₂), (a₁, c), (a₂, c)}
  let rest : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun p ↦ p.1 ≠ a₁ ∧ p.1 ≠ a₂ ∧ p.2 ≠ a₁ ∧ p.2 ≠ a₂
  let other : Finset (Fin n) := Finset.univ.filter fun c ↦ c ≠ a₁ ∧ c ≠ a₂
  have hdecomp (N : Matching n) :
      ∑ p : Fin n × Fin n, f N p =
        (∑ p ∈ S₀, f N p) + (∑ c ∈ other, ∑ p ∈ S₁ c, f N p) + ∑ p ∈ rest, f N p := by
    have hdisj_S1 : Set.PairwiseDisjoint (other : Set (Fin n)) S₁ := by
      intro c₁ hc₁ c₂ hc₂ hne_c
      simp only [Finset.mem_coe, other, Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
      change Disjoint (S₁ c₁) (S₁ c₂)
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      simp only [S₁, Finset.mem_insert, Finset.mem_singleton] at hp₁ hp₂
      rcases hp₁ with rfl | rfl | rfl | rfl <;> rcases hp₂ with h | h | h | h <;>
        simp only [Prod.mk.injEq] at h
      all_goals first | exact hne_c h.1 | exact hne_c h.2 | exact hc₁.1 h.1 | exact hc₁.2 h.1 |
        exact hc₁.1 h.2 | exact hc₁.2 h.2
    have hunion : (Finset.univ : Finset (Fin n × Fin n)) =
        S₀ ∪ (other.biUnion S₁) ∪ rest := by
      ext ⟨u, v⟩
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_biUnion, S₀, S₁, rest, other,
        Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, true_and, true_iff,
        Prod.mk.injEq]
      by_cases hu1 : u = a₁
      · by_cases hv1 : v = a₁
        · left; left; right; right; left; exact ⟨hu1, hv1⟩
        · by_cases hv2 : v = a₂
          · left; left; left; exact ⟨hu1, hv2⟩
          · left; right; exact ⟨v, ⟨hv1, hv2⟩, Or.inr (Or.inr (Or.inl ⟨hu1, rfl⟩))⟩
      · by_cases hu2 : u = a₂
        · by_cases hv1 : v = a₁
          · left; left; right; left; exact ⟨hu2, hv1⟩
          · by_cases hv2 : v = a₂
            · left; left; right; right; right; exact ⟨hu2, hv2⟩
            · left; right; exact ⟨v, ⟨hv1, hv2⟩, Or.inr (Or.inr (Or.inr ⟨hu2, rfl⟩))⟩
        · by_cases hv1 : v = a₁
          · left; right; exact ⟨u, ⟨hu1, hu2⟩, Or.inl ⟨rfl, hv1⟩⟩
          · by_cases hv2 : v = a₂
            · left; right; exact ⟨u, ⟨hu1, hu2⟩, Or.inr (Or.inl ⟨rfl, hv2⟩)⟩
            · right; exact ⟨hu1, hu2, hv1, hv2⟩
    have hd01 : Disjoint S₀ (other.biUnion S₁) := by
      rw [Finset.disjoint_left]
      intro p hp0 hp1
      rcases Finset.mem_biUnion.mp hp1 with ⟨c, hc, hpc⟩
      simp only [other, Finset.mem_filter, Finset.mem_univ, true_and] at hc
      simp only [S₀, S₁, Finset.mem_insert, Finset.mem_singleton] at hp0 hpc
      rcases hp0 with rfl | rfl | rfl | rfl <;> rcases hpc with h | h | h | h <;>
        simp only [Prod.mk.injEq] at h
      all_goals first | exact hc.1 h.1.symm | exact hc.2 h.1.symm |
        exact hc.1 h.2.symm | exact hc.2 h.2.symm
    have hd02 : Disjoint (S₀ ∪ other.biUnion S₁) rest := by
      rw [Finset.disjoint_left]
      intro p hp hpr
      simp only [rest, Finset.mem_filter, Finset.mem_univ, true_and] at hpr
      rcases Finset.mem_union.mp hp with hp0 | hp1
      · simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hp0
        rcases hp0 with rfl | rfl | rfl | rfl <;> first | exact hpr.1 rfl | exact hpr.2.1 rfl
      · rcases Finset.mem_biUnion.mp hp1 with ⟨c, -, hpc⟩
        simp only [S₁, Finset.mem_insert, Finset.mem_singleton] at hpc
        rcases hpc with rfl | rfl | rfl | rfl <;>
          first | exact hpr.1 rfl | exact hpr.2.1 rfl | exact hpr.2.2.1 rfl | exact hpr.2.2.2 rfl
    conv_lhs => rw [hunion]
    rw [Finset.sum_union hd02, Finset.sum_union hd01, Finset.sum_biUnion hdisj_S1]
  rw [hdecomp M', hdecomp M]
  have hS0 : ∑ p ∈ S₀, f M' p < ∑ p ∈ S₀, f M p := by
    have hM'_S0 : ∑ p ∈ S₀, f M' p = 0 := by
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · simp [f, M', not_lt.mpr (le_of_lt hb)]
      · simp [f, not_lt.mpr (le_of_lt ha)]
      · simp [f]
      · simp [f]
    have hM_S0 : 1 ≤ ∑ p ∈ S₀, f M p := by
      have hmem : (a₁, a₂) ∈ S₀ := by simp [S₀]
      have hle := Finset.single_le_sum (f := f M) (fun _ _ ↦ Nat.zero_le _) hmem
      simpa [f, ha, hb] using hle
    omega
  have hrest_eq : ∑ p ∈ rest, f M' p = ∑ p ∈ rest, f M p := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    simp only [rest, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp [f, M', swapMatching_apply_of_ne M hp.1 hp.2.1,
      swapMatching_apply_of_ne M hp.2.2.1 hp.2.2.2]
  have hS1_le : ∑ c ∈ other, ∑ p ∈ S₁ c, f M' p ≤ ∑ c ∈ other, ∑ p ∈ S₁ c, f M p := by
    refine Finset.sum_le_sum fun c hc ↦ ?_
    simp only [other, Finset.mem_filter, Finset.mem_univ, true_and] at hc
    have hMc : M' c = M c := swapMatching_apply_of_ne M hc.1 hc.2
    have hp1 : (c, a₁) ≠ (c, a₂) := by simp [hne]
    have hp2 : (c, a₁) ≠ (a₁, c) := by simp [hc.1]
    have hp3 : (c, a₁) ≠ (a₂, c) := by simp [hc.2]
    have hp4 : (c, a₂) ≠ (a₁, c) := by simp [hc.1]
    have hp5 : (c, a₂) ≠ (a₂, c) := by simp [hc.2]
    have hp6 : (a₁, c) ≠ (a₂, c) := by simp [hne]
    have hexpand (N : Matching n) :
        ∑ p ∈ S₁ c, f N p = f N (c, a₁) + f N (c, a₂) + f N (a₁, c) + f N (a₂, c) := by
      simp only [S₁, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
        Finset.sum_singleton, hp1, hp2, hp3, hp4, hp5, hp6, or_self, not_false_eq_true]
      ring
    rw [hexpand M', hexpand M]
    simp only [f, M', hMc, swapMatching_apply_left, swapMatching_apply_right]
    -- Compare the 3 relative positions of `c` vs `a₁ < a₂` and `M c` vs `M a₂ < M a₁`.
    have hc1 : d.agentPos c ≠ d.agentPos a₁ := fun h ↦ hc.1 (d.agentPos_injective h)
    have hc2 : d.agentPos c ≠ d.agentPos a₂ := fun h ↦ hc.2 (d.agentPos_injective h)
    rcases lt_or_gt_of_ne hc1 with hca1 | ha1c
    · -- `c < a₁ < a₂`
      have hca2 : d.agentPos c < d.agentPos a₂ := lt_trans hca1 ha
      simp only [hca1, hca2, not_lt.mpr (le_of_lt hca1), not_lt.mpr (le_of_lt hca2),
        true_and, false_and, ↓reduceIte]
      omega
    · rcases lt_or_gt_of_ne hc2 with hca2 | ha2c
      · -- `a₁ < c < a₂`
        simp only [ha1c, hca2, not_lt.mpr (le_of_lt ha1c), not_lt.mpr (le_of_lt hca2),
          true_and, false_and, ↓reduceIte]
        by_cases hcm2 : d.itemPos (M a₂) < d.itemPos (M c) <;>
          by_cases hcm1 : d.itemPos (M c) < d.itemPos (M a₁)
        · have h1 : ¬ (d.itemPos (M a₁) < d.itemPos (M c)) := not_lt.mpr (le_of_lt hcm1)
          have h2 : ¬ (d.itemPos (M c) < d.itemPos (M a₂)) := not_lt.mpr (le_of_lt hcm2)
          simp [hcm2, hcm1, h1, h2]
        · have h2 : ¬ (d.itemPos (M c) < d.itemPos (M a₂)) := not_lt.mpr (le_of_lt hcm2)
          simp only [hcm2, hcm1, h2, ↓reduceIte]
          split_ifs <;> omega
        · have h1 : ¬ (d.itemPos (M a₁) < d.itemPos (M c)) := not_lt.mpr (le_of_lt hcm1)
          simp only [hcm2, hcm1, h1, ↓reduceIte]
          split_ifs <;> omega
        · have : d.itemPos (M a₁) ≤ d.itemPos (M a₂) := le_trans (not_lt.mp hcm1) (not_lt.mp hcm2)
          linarith
      · -- `a₁ < a₂ < c`
        have ha1c' : d.agentPos a₁ < d.agentPos c := lt_trans ha ha2c
        simp only [ha1c', ha2c, not_lt.mpr (le_of_lt ha1c'), not_lt.mpr (le_of_lt ha2c),
          true_and, false_and, ↓reduceIte]
        omega
  omega

/-- **Lemma (`lem:assortative`, Filos-Ratsikas et al., 2025)**:
The left-to-right assortative matching `M^*` minimizes top-`k` cost for every `k ≤ n`. -/
theorem assortativeMatching_optimal (d : LineMetric n) {k : ℕ} (hk : k ≤ n) (M : Matching n) :
    topKCost (assortativeMatching d) d k ≤ topKCost M d k := by
  -- Strong induction on `crossingCount d M`.
  suffices ∀ m (M : Matching n), crossingCount d M = m →
      topKCost (assortativeMatching d) d k ≤ topKCost M d k from this _ M rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro M hm
    by_cases hcross : ∃ a₁ a₂ : Fin n,
        d.agentPos a₁ < d.agentPos a₂ ∧ d.itemPos (M a₂) < d.itemPos (M a₁)
    · rcases hcross with ⟨a₁, a₂, ha, hb⟩
      have hlt : crossingCount d (swapMatching M a₁ a₂) < m :=
        hm ▸ crossingCount_swap_lt d M ha hb
      exact (ih _ hlt (swapMatching M a₁ a₂) rfl).trans
        (uncrossing_topKCost_le M d ha hb hk)
    · have hmono : ∀ a₁ a₂ : Fin n,
          d.agentPos a₁ < d.agentPos a₂ → d.itemPos (M a₁) < d.itemPos (M a₂) := by
        intro a₁ a₂ ha
        have hne : M a₁ ≠ M a₂ := fun h ↦ by
          have := M.injective h; subst this; exact lt_irrefl _ ha
        have hne_pos : d.itemPos (M a₁) ≠ d.itemPos (M a₂) := fun h ↦
          hne (d.itemPos_injective h)
        rcases lt_or_gt_of_ne hne_pos with hlt | hgt
        · exact hlt
        · exact absurd ⟨a₁, a₂, ha, hgt⟩ hcross
      rw [eq_assortativeMatching_of_strictMono d hmono]

/-- The assortative matching `M^*` is optimal for top-`k` cost for every `k ≤ n`. -/
theorem isOptimalFor_assortativeMatching (d : LineMetric n) {k : ℕ} (hk : k ≤ n) :
    IsOptimalFor d k (assortativeMatching d) :=
  IsOptimalFor.of_le_all (assortativeMatching_optimal d hk)

theorem optTopKCost_eq_assortativeMatching (d : LineMetric n) {k : ℕ} (hk : k ≤ n) :
    optTopKCost d k = topKCost (assortativeMatching d) d k :=
  (isOptimalFor_assortativeMatching d hk).symm

end UncrossingAndAssortative

end Papers.arxiv_2607_09038
