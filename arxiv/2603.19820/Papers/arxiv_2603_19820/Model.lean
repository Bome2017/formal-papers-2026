module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elvio G. Amparore, "Range-Based Set
   Reconciliation via Range-Summarizable Order-Statistics Stores", arXiv:2603.19820,
   https://arxiv.org/abs/2603.19820. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.BigOperators.Group.List.Defs
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Order.WithBot
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.List.Sort
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Ordered Reconciliation Model, Composable Aggregates, Order Statistics, and RSOS

Formalization of Section 3 (`sec:model`), Section 6.1 (Negentropy record model), and Appendix A
(`sec:example:rangeaggr`) of Elvio G. Amparore,
*"Range-Based Set Reconciliation via Range-Summarizable Order-Statistics Stores"*
(`arXiv:2603.19820`).

## Main definitions

- `Bound`: ordered universe extended with external sentinel bounds `⊥` (`-∞`) and `⊤` (`+∞`).
- `rangeSlice`: half-open range restriction `X ∩ [l, u)` of a replica state `X : Finset α`.
- `localSymmDiff`: range-local symmetric difference `Δ_{l,u}(X, Y)`.
- `summary`: ordered monoidal summary `Σ(S)` over an element-summary monoid `(M, +, 0)`.
- `RangeAggregate`, `rangeAggregate`: composable range aggregate `A(S) = (|S|, Σ(S))`.
- `SoundSkip`: soundness predicate for a range comparison map `fp : RangeAggregate M → F`.
- `setRank`, `setSelect`, `setSelect?`: rank and select order statistics on finite sets.
- `BalancedPartition`: balanced `b`-partition of `[l, u)` in `X`.
- `RSOS`, `TimedRSOS`: abstract (pure and `TimeM`-costed) Range-Summarizable Order-Statistics Store.
- `exampleReplica`, `examplePhi`, `negentropyPhi`: Appendix A and Section 6.1 instantiations.

## Main results

- `rangeAggregate_union_of_lt`, `rangeAggregate_rangeSlice_split`: composability of `A(·)`.
- `balancedPartitionOfQuantiles`, `canonicalBalancedPartition`: rank-quantile construction of
  balanced `b`-partitions.
- `example_rangeAggregate_eq`: verification that `A(X ∩ [10, 13)) = (3, 0xb0)` in Appendix A.
-/

public section

universe u v w z

namespace Papers.arxiv_2603_19820

open Cslib.Algorithms.Lean

/-- Charge `c` ticks before executing a universe-polymorphic `TimeM ℕ` computation. -/
@[expose] def tickAdd {β : Type u} (c : ℕ) (m : TimeM ℕ β) : TimeM ℕ β :=
  ⟨m.ret, c + m.time⟩

@[simp] theorem ret_tickAdd {β : Type u} (c : ℕ) (m : TimeM ℕ β) :
    (tickAdd c m).ret = m.ret := by rfl

@[simp] theorem time_tickAdd {β : Type u} (c : ℕ) (m : TimeM ℕ β) :
    (tickAdd c m).time = c + m.time := by rfl

/-! ### Ordered universe, admissible bounds, and replica states (Definitions 3.1–3.3) -/

/-- Admissible range bounds over a totally ordered universe `α`, extending `α` with
external sentinel endpoints `⊥` (`-∞`) and `⊤` (`+∞`). -/
abbrev Bound (α : Type u) : Type u := WithTop (WithBot α)

namespace Bound

variable {α : Type u}

/-- Embed an element of the ordered universe `α` as an admissible range bound. -/
@[expose] def ofKey (x : α) : Bound α := ((x : WithBot α) : WithTop (WithBot α))

/-- Negative infinity sentinel bound `-∞`. -/
@[expose] def negInf : Bound α := ⊥

/-- Positive infinity sentinel bound `+∞`. -/
@[expose] def posInf : Bound α := ⊤

/-- Embedding keys into `Bound α` is injective. -/
theorem ofKey_injective : Function.Injective (ofKey (α := α)) := by
  intro a b h
  have h1 : (a : WithBot α) = (b : WithBot α) := WithTop.coe_injective h
  exact WithBot.coe_injective h1

/-- Two embedded keys are equal iff the underlying keys are equal. -/
@[simp] theorem ofKey_inj {a b : α} : ofKey a = ofKey b ↔ a = b :=
  ofKey_injective.eq_iff

/-- An embedded key is never `⊥`. -/
@[simp] theorem ofKey_ne_bot (x : α) : ofKey x ≠ ⊥ := by
  intro h
  exact WithBot.coe_ne_bot (WithTop.coe_injective h)

/-- An embedded key is never `⊤`. -/
@[simp] theorem ofKey_ne_top (x : α) : ofKey x ≠ ⊤ :=
  WithTop.coe_ne_top

section Order

variable [LinearOrder α]

/-- Every embedded key is strictly above `⊥`. -/
@[simp] theorem bot_lt_ofKey (x : α) : (⊥ : Bound α) < ofKey x :=
  bot_lt_iff_ne_bot.mpr (ofKey_ne_bot x)

/-- Every embedded key is strictly below `⊤`. -/
@[simp] theorem ofKey_lt_top (x : α) : ofKey x < (⊤ : Bound α) :=
  lt_top_iff_ne_top.mpr (ofKey_ne_top x)

/-- Order comparison on embedded keys reduces to the order on `α`. -/
@[simp] theorem ofKey_le_ofKey {a b : α} : ofKey a ≤ ofKey b ↔ a ≤ b := by
  simp [ofKey]

/-- Strict order comparison on embedded keys reduces to the strict order on `α`. -/
@[simp] theorem ofKey_lt_ofKey {a b : α} : ofKey a < ofKey b ↔ a < b := by
  simp [ofKey]

/-- `Bound.ofKey` is strictly monotone. -/
theorem strictMono_ofKey : StrictMono (ofKey (α := α)) :=
  fun _ _ h ↦ ofKey_lt_ofKey.mpr h

/-- `⊥` is strictly below `⊤` in `Bound α`. -/
theorem bot_lt_top_bound : (⊥ : Bound α) < (⊤ : Bound α) :=
  WithTop.coe_lt_top (⊥ : WithBot α)

end Order

end Bound

section ReplicaAndDiff

variable {α : Type u} [LinearOrder α]

/-- Strictly increasing pairwise property of `Finset.sort (· ≤ ·)`. -/
theorem pairwise_lt_sort (S : Finset α) : (S.sort (· ≤ ·)).Pairwise (· < ·) := by
  have hle : (S.sort (· ≤ ·)).Pairwise (· ≤ ·) := S.pairwise_sort (· ≤ ·)
  have hne : (S.sort (· ≤ ·)).Pairwise (· ≠ ·) := S.sort_nodup (· ≤ ·)
  exact (hle.and hne).imp fun ⟨h1, h2⟩ ↦ lt_of_le_of_ne h1 h2

/-- Half-open range restriction `X ∩ [l, u) := {x ∈ X | l ≤ x < u}` of a replica state `X`
(Definition 3.2). -/
def rangeSlice (X : Finset α) (l u : Bound α) : Finset α :=
  X.filter fun x ↦ l ≤ Bound.ofKey x ∧ Bound.ofKey x < u

/-- Membership characterization for `rangeSlice`. -/
@[simp] theorem mem_rangeSlice {X : Finset α} {l u : Bound α} {x : α} :
    x ∈ rangeSlice X l u ↔ x ∈ X ∧ l ≤ Bound.ofKey x ∧ Bound.ofKey x < u := by
  simp [rangeSlice]

/-- `rangeSlice` of the empty replica state is empty. -/
@[simp] theorem rangeSlice_empty (l u : Bound α) : rangeSlice (∅ : Finset α) l u = ∅ := by
  simp [rangeSlice]

/-- `rangeSlice` is a subset of the replica state. -/
theorem rangeSlice_subset (X : Finset α) (l u : Bound α) : rangeSlice X l u ⊆ X :=
  Finset.filter_subset _ X

/-- When `u ≤ l`, the half-open slice `X ∩ [l, u)` is empty. -/
theorem rangeSlice_eq_empty_of_le {X : Finset α} {l u : Bound α} (h : u ≤ l) :
    rangeSlice X l u = ∅ := by
  ext x
  simp only [mem_rangeSlice, Finset.notMem_empty, iff_false, not_and]
  intro _ hle hlt
  exact not_lt_of_ge (h.trans hle) hlt

/-- The full sentinel interval `[⊥, ⊤)` selects the entire replica state `X`. -/
@[simp] theorem rangeSlice_bot_top (X : Finset α) : rangeSlice X ⊥ ⊤ = X := by
  ext x
  simp

/-- Monotonicity of `rangeSlice` under enlarging the interval. -/
theorem rangeSlice_subset_of_le {X : Finset α} {l₁ l₂ u₁ u₂ : Bound α}
    (hl : l₁ ≤ l₂) (hu : u₂ ≤ u₁) : rangeSlice X l₂ u₂ ⊆ rangeSlice X l₁ u₁ := by
  intro x hx
  rw [mem_rangeSlice] at hx ⊢
  exact ⟨hx.1, hl.trans hx.2.1, lt_of_lt_of_le hx.2.2 hu⟩

/-- Two adjacent half-open slices `[l, c)` and `[c, u)` are disjoint. -/
theorem disjoint_rangeSlice_split (X : Finset α) (l c u : Bound α) :
    Disjoint (rangeSlice X l c) (rangeSlice X c u) := by
  rw [Finset.disjoint_left]
  intro x h1 h2
  rw [mem_rangeSlice] at h1 h2
  exact not_lt_of_ge h2.2.1 h1.2.2

/-- Every element in `X ∩ [l, c)` is strictly below every element in `X ∩ [c, u)`. -/
theorem lt_of_mem_rangeSlice_split {X : Finset α} {l c u : Bound α}
    {x y : α} (hx : x ∈ rangeSlice X l c) (hy : y ∈ rangeSlice X c u) : x < y := by
  rw [mem_rangeSlice] at hx hy
  exact Bound.ofKey_lt_ofKey.mp (lt_of_lt_of_le hx.2.2 hy.2.1)

/-- Splitting a half-open slice at an intermediate bound `l ≤ c ≤ u`. -/
theorem rangeSlice_union_split (X : Finset α) {l c u : Bound α} (hlc : l ≤ c) (hcu : c ≤ u) :
    rangeSlice X l c ∪ rangeSlice X c u = rangeSlice X l u := by
  ext x
  simp only [Finset.mem_union, mem_rangeSlice]
  constructor
  · rintro (⟨hx, hl, hc⟩ | ⟨hx, hc, hu⟩)
    · exact ⟨hx, hl, lt_of_lt_of_le hc hcu⟩
    · exact ⟨hx, hlc.trans hc, hu⟩
  · rintro ⟨hx, hl, hu⟩
    rcases lt_or_ge (Bound.ofKey x) c with hlt | hge
    · exact Or.inl ⟨hx, hl, hlt⟩
    · exact Or.inr ⟨hx, hge, hu⟩

/-- Cardinality splits additively at any intermediate bound `l ≤ c ≤ u`. -/
theorem card_rangeSlice_split (X : Finset α) {l c u : Bound α} (hlc : l ≤ c) (hcu : c ≤ u) :
    (rangeSlice X l u).card = (rangeSlice X l c).card + (rangeSlice X c u).card := by
  rw [← rangeSlice_union_split X hlc hcu, Finset.card_union_of_disjoint
    (disjoint_rangeSlice_split X l c u)]

/-- Range-local symmetric difference `Δ_{l,u}(X, Y) := Δ(X ∩ [l, u), Y ∩ [l, u))`
(Definition 3.3). -/
def localSymmDiff (X Y : Finset α) (l u : Bound α) : Finset α :=
  symmDiff (rangeSlice X l u) (rangeSlice Y l u)

/-- Characterization of `localSymmDiff` as the symmetric difference of the two range slices. -/
theorem localSymmDiff_eq_symmDiff (X Y : Finset α) (l u : Bound α) :
    localSymmDiff X Y l u = symmDiff (rangeSlice X l u) (rangeSlice Y l u) := by
  rfl

/-- The range-local symmetric difference equals the slice of the global symmetric difference. -/
theorem localSymmDiff_eq_rangeSlice_symmDiff (X Y : Finset α) (l u : Bound α) :
    localSymmDiff X Y l u = rangeSlice (symmDiff X Y) l u := by
  ext x
  simp only [localSymmDiff, Finset.mem_symmDiff, mem_rangeSlice]
  tauto

/-- On `[⊥, ⊤)`, the local symmetric difference is the global symmetric difference `Δ(X, Y)`. -/
@[simp] theorem localSymmDiff_bot_top (X Y : Finset α) :
    localSymmDiff X Y ⊥ ⊤ = symmDiff X Y := by
  rw [localSymmDiff_eq_rangeSlice_symmDiff, rangeSlice_bot_top]

/-- Equal slices have empty local symmetric difference. -/
theorem localSymmDiff_eq_empty_of_eq {X Y : Finset α} {l u : Bound α}
    (h : rangeSlice X l u = rangeSlice Y l u) : localSymmDiff X Y l u = ∅ := by
  simp [localSymmDiff, h]

/-- Local symmetric difference splits across an intermediate bound `l ≤ c ≤ u`. -/
theorem localSymmDiff_union_split (X Y : Finset α) {l c u : Bound α}
    (hlc : l ≤ c) (hcu : c ≤ u) :
    localSymmDiff X Y l c ∪ localSymmDiff X Y c u = localSymmDiff X Y l u := by
  simp only [localSymmDiff_eq_rangeSlice_symmDiff]
  exact rangeSlice_union_split (symmDiff X Y) hlc hcu

end ReplicaAndDiff

/-! ### Composable range aggregates and comparison maps (Definitions 3.4–3.6) -/

section SummaryList

variable {α : Type u} {M : Type v} [AddMonoid M]

/-- Ordered monoidal summary of a list of keys under `φ : α → M`. -/
def summaryList (φ : α → M) (xs : List α) : M :=
  (xs.map φ).sum

/-- Summary of the empty list is `0`. -/
@[simp] theorem summaryList_nil (φ : α → M) : summaryList φ [] = 0 := by
  simp [summaryList]

/-- Summary of a cons list prepends `φ x`. -/
@[simp] theorem summaryList_cons (φ : α → M) (x : α) (xs : List α) :
    summaryList φ (x :: xs) = φ x + summaryList φ xs := by
  simp [summaryList]

/-- Summary of a concatenated list is the monoid product of the summaries. -/
@[simp] theorem summaryList_append (φ : α → M) (xs ys : List α) :
    summaryList φ (xs ++ ys) = summaryList φ xs + summaryList φ ys := by
  simp [summaryList]

end SummaryList

/-- A composable range aggregate `(count, summary) ∈ ℕ × M` (Definition 3.5). -/
@[ext]
structure RangeAggregate (M : Type v) where
  /-- Cardinality component `|S|`. -/
  count : ℕ
  /-- Monoidal summary component `Σ(S)`. -/
  summary : M
  deriving DecidableEq, Repr

namespace RangeAggregate

section BasicOps

variable {M : Type v}

/-- The zero aggregate `(0, 0_M)`. -/
instance [Zero M] : Zero (RangeAggregate M) where
  zero := ⟨0, 0⟩

/-- Coordinatewise combination `(c₁, m₁) ⊗ (c₂, m₂) := (c₁ + c₂, m₁ ⊕ m₂)`. -/
instance [Add M] : Add (RangeAggregate M) where
  add a b := ⟨a.count + b.count, a.summary + b.summary⟩

@[simp] theorem zero_count [Zero M] : (0 : RangeAggregate M).count = 0 := by rfl
@[simp] theorem zero_summary [Zero M] : (0 : RangeAggregate M).summary = 0 := by rfl

@[simp] theorem add_count [Add M] (a b : RangeAggregate M) :
    (a + b).count = a.count + b.count := by rfl

@[simp] theorem add_summary [Add M] (a b : RangeAggregate M) :
    (a + b).summary = a.summary + b.summary := by rfl

/-- The aggregate monoid `𝒜 = (ℕ × M, ⊗, (0, 0_M))` (Definition 3.5). -/
instance [AddMonoid M] : AddMonoid (RangeAggregate M) where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec

/-- Singleton aggregate `(1, φ x)` for a single element `x`. -/
def ofElem {α : Type u} (φ : α → M) (x : α) : RangeAggregate M := ⟨1, φ x⟩

@[simp] theorem ofElem_count {α : Type u} (φ : α → M) (x : α) : (ofElem φ x).count = 1 := by
  simp [ofElem]

@[simp] theorem ofElem_summary {α : Type u} (φ : α → M) (x : α) :
    (ofElem φ x).summary = φ x := by
  simp [ofElem]

end BasicOps

end RangeAggregate

section RangeAggregateList

variable {α : Type u} {M : Type v} [AddMonoid M]

/-- Aggregate `A(xs) = (xs.length, Σ(xs))` of a list of keys. -/
def rangeAggregateList (φ : α → M) (xs : List α) : RangeAggregate M :=
  ⟨xs.length, summaryList φ xs⟩

@[simp] theorem rangeAggregateList_count (φ : α → M) (xs : List α) :
    (rangeAggregateList φ xs).count = xs.length := by
  simp [rangeAggregateList]

@[simp] theorem rangeAggregateList_summary (φ : α → M) (xs : List α) :
    (rangeAggregateList φ xs).summary = summaryList φ xs := by
  simp [rangeAggregateList]

@[simp] theorem rangeAggregateList_nil (φ : α → M) :
    rangeAggregateList φ ([] : List α) = 0 := by
  ext <;> simp [rangeAggregateList]

@[simp] theorem rangeAggregateList_cons (φ : α → M) (x : α) (xs : List α) :
    rangeAggregateList φ (x :: xs) = RangeAggregate.ofElem φ x + rangeAggregateList φ xs := by
  ext <;> simp [rangeAggregateList, Nat.add_comm]

@[simp] theorem rangeAggregateList_append (φ : α → M) (xs ys : List α) :
    rangeAggregateList φ (xs ++ ys) = rangeAggregateList φ xs + rangeAggregateList φ ys := by
  ext <;> simp [rangeAggregateList]

end RangeAggregateList

section SummaryAndAggregate

variable {α : Type u} {M : Type v} [LinearOrder α] [AddMonoid M]

/-- Ordered monoidal summary `Σ(S) := φ(x₁) ⊕ ⋯ ⊕ φ(x_k)` of a finite ordered subset
`S = {x₁ < ⋯ < x_k}` (Definition 3.4). Does not require commutativity of `M`. -/
def summary (φ : α → M) (S : Finset α) : M :=
  summaryList φ (S.sort (· ≤ ·))

/-- The summary of the empty set is `0`. -/
@[simp] theorem summary_empty (φ : α → M) : summary φ (∅ : Finset α) = 0 := by
  simp [summary]

/-- The summary of a singleton `{x}` is `φ x`. -/
@[simp] theorem summary_singleton (φ : α → M) (x : α) : summary φ ({x} : Finset α) = φ x := by
  simp [summary]

/-- Sorting the union of two ordered-separated finite sets concatenates their sorted lists. -/
theorem sort_union_of_lt {S₁ S₂ : Finset α} (hlt : ∀ x ∈ S₁, ∀ y ∈ S₂, x < y) :
    (S₁ ∪ S₂).sort (· ≤ ·) = S₁.sort (· ≤ ·) ++ S₂.sort (· ≤ ·) := by
  have hp1 : (S₁.sort (· ≤ ·)).Pairwise (· < ·) := pairwise_lt_sort S₁
  have hp2 : (S₂.sort (· ≤ ·)).Pairwise (· < ·) := pairwise_lt_sort S₂
  have hp : (S₁.sort (· ≤ ·) ++ S₂.sort (· ≤ ·)).Pairwise (· < ·) := by
    rw [List.pairwise_append]
    refine ⟨hp1, hp2, fun x hx y hy ↦ ?_⟩
    rw [Finset.mem_sort] at hx hy
    exact hlt x hx y hy
  have hnodup : (S₁.sort (· ≤ ·) ++ S₂.sort (· ≤ ·)).Nodup :=
    hp.imp fun h ↦ h.ne
  have hperm : List.Perm ((S₁ ∪ S₂).sort (· ≤ ·)) (S₁.sort (· ≤ ·) ++ S₂.sort (· ≤ ·)) := by
    rw [List.perm_ext_iff_of_nodup ((S₁ ∪ S₂).sort_nodup (· ≤ ·)) hnodup]
    intro x
    simp [Finset.mem_sort, Finset.mem_union]
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ absurd (h1.trans h2) (lt_irrefl _))
    (pairwise_lt_sort (S₁ ∪ S₂)) hp

/-- Composability of `Σ`: if every element of `S₁` is strictly smaller than every element of `S₂`,
then `Σ(S₁ ∪ S₂) = Σ(S₁) + Σ(S₂)`. -/
theorem summary_union_of_lt (φ : α → M) {S₁ S₂ : Finset α}
    (hlt : ∀ x ∈ S₁, ∀ y ∈ S₂, x < y) :
    summary φ (S₁ ∪ S₂) = summary φ S₁ + summary φ S₂ := by
  simp [summary, sort_union_of_lt hlt]

/-- On a commutative additive monoid, the ordered summary `Σ(S)` equals `∑ x ∈ S, φ x`. -/
theorem summary_eq_sum {M' : Type v} [AddCommMonoid M'] (φ : α → M') (S : Finset α) :
    summary φ S = ∑ x ∈ S, φ x := by
  have haux : ∀ l : List α, l.Nodup → (l.map φ).sum = ∑ x ∈ l.toFinset, φ x := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a tl ih =>
      intro hnd
      rw [List.nodup_cons] at hnd
      have ha : a ∉ tl.toFinset := by simpa using hnd.1
      rw [List.map_cons, List.sum_cons, List.toFinset_cons, Finset.sum_insert ha, ih hnd.2]
  have hto : (S.sort (· ≤ ·)).toFinset = S := by
    ext x
    simp
  rw [summary, summaryList, haux _ (S.sort_nodup (· ≤ ·)), hto]

/-- Range aggregate `A(S) := (|S|, Σ(S))` of a finite subset `S` (Definition 3.5). -/
def rangeAggregate (φ : α → M) (S : Finset α) : RangeAggregate M :=
  ⟨S.card, summary φ S⟩

@[simp] theorem rangeAggregate_count (φ : α → M) (S : Finset α) :
    (rangeAggregate φ S).count = S.card := by
  simp [rangeAggregate]

@[simp] theorem rangeAggregate_summary (φ : α → M) (S : Finset α) :
    (rangeAggregate φ S).summary = summary φ S := by
  simp [rangeAggregate]

@[simp] theorem rangeAggregate_empty (φ : α → M) :
    rangeAggregate φ (∅ : Finset α) = 0 := by
  ext <;> simp [rangeAggregate]

@[simp] theorem rangeAggregate_singleton (φ : α → M) (x : α) :
    rangeAggregate φ ({x} : Finset α) = RangeAggregate.ofElem φ x := by
  ext <;> simp [rangeAggregate]

/-- `rangeAggregate φ S` agrees with `rangeAggregateList φ (S.sort (· ≤ ·))`. -/
theorem rangeAggregate_eq_list (φ : α → M) (S : Finset α) :
    rangeAggregate φ S = rangeAggregateList φ (S.sort (· ≤ ·)) := by
  ext
  · simp [rangeAggregate, rangeAggregateList]
  · simp [rangeAggregate, rangeAggregateList, summary]

/-- Composability of `A`: if every element of `S₁` is strictly below every element of `S₂`,
then `A(S₁ ∪ S₂) = A(S₁) + A(S₂)`. -/
theorem rangeAggregate_union_of_lt (φ : α → M) {S₁ S₂ : Finset α}
    (hlt : ∀ x ∈ S₁, ∀ y ∈ S₂, x < y) :
    rangeAggregate φ (S₁ ∪ S₂) = rangeAggregate φ S₁ + rangeAggregate φ S₂ := by
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    exact lt_irrefl x (hlt x h1 x h2)
  ext
  · simp [rangeAggregate, Finset.card_union_of_disjoint hdisj]
  · simp [rangeAggregate, summary_union_of_lt φ hlt]

/-- Splitting a range aggregate across an intermediate bound `l ≤ c ≤ u`. -/
theorem rangeAggregate_rangeSlice_split (φ : α → M) (X : Finset α) {l c u : Bound α}
    (hlc : l ≤ c) (hcu : c ≤ u) :
    rangeAggregate φ (rangeSlice X l u) =
      rangeAggregate φ (rangeSlice X l c) + rangeAggregate φ (rangeSlice X c u) := by
  rw [← rangeSlice_union_split X hlc hcu]
  exact rangeAggregate_union_of_lt φ (fun _ hx _ hy ↦ lt_of_mem_rangeSlice_split hx hy)

/-- Soundness of a range comparison map `fp : RangeAggregate M → F` on a queried range `[l, u)`
(Definition 3.6 & Proposition 4.1 hypothesis): agreement of comparison values implies equality of
local slices. -/
def SoundSkip {F : Type w} (φ : α → M) (fp : RangeAggregate M → F)
    (X Y : Finset α) (l u : Bound α) : Prop :=
  fp (rangeAggregate φ (rangeSlice X l u)) = fp (rangeAggregate φ (rangeSlice Y l u)) →
    rangeSlice X l u = rangeSlice Y l u

/-- Construct a `SoundSkip` proof from the collision-freedom implication on `[l, u)`. -/
theorem SoundSkip.of_imp {F : Type w} {φ : α → M} {fp : RangeAggregate M → F}
    {X Y : Finset α} {l u : Bound α}
    (h : fp (rangeAggregate φ (rangeSlice X l u)) = fp (rangeAggregate φ (rangeSlice Y l u)) →
      rangeSlice X l u = rangeSlice Y l u) :
    SoundSkip φ fp X Y l u :=
  h

/-- Apply a `SoundSkip` hypothesis to conclude equality of the two local slices. -/
theorem SoundSkip.eq_of_fp_eq {F : Type w} {φ : α → M} {fp : RangeAggregate M → F}
    {X Y : Finset α} {l u : Bound α} (h : SoundSkip φ fp X Y l u)
    (hfp : fp (rangeAggregate φ (rangeSlice X l u)) = fp (rangeAggregate φ (rangeSlice Y l u))) :
    rangeSlice X l u = rangeSlice Y l u :=
  h hfp

end SummaryAndAggregate

/-! ### Order statistics and balanced b-partitions (Definitions 3.7–3.8) -/

section OrderStatistics

variable {α : Type u} [LinearOrder α]

/-- Rank of a bound value `z` in replica state `X`: `Rank_X(z) := |{x ∈ X | x < z}|`
(Definition 3.7). -/
def setRank (X : Finset α) (z : Bound α) : ℕ :=
  (X.filter fun x ↦ Bound.ofKey x < z).card

/-- Definitional characterization of `setRank` as filtered cardinality. -/
theorem setRank_eq_card_filter (X : Finset α) (z : Bound α) :
    setRank X z = (X.filter fun x ↦ Bound.ofKey x < z).card := by
  rfl

/-- Optional 0-indexed selection `Select_X(r)` returning `some x_r` for `r < |X|` and `none`
otherwise (Definition 3.7). -/
def setSelect? (X : Finset α) (r : ℕ) : Option α :=
  (X.sort (· ≤ ·))[r]?

/-- Definitional characterization of `setSelect?` via `Finset.sort`. -/
theorem setSelect?_eq_getElem? (X : Finset α) (r : ℕ) :
    setSelect? X r = (X.sort (· ≤ ·))[r]? := by
  rfl

/-- Total 0-indexed selection `Select_X(r) = x_r` for `r < |X|` (Definition 3.7). -/
def setSelect (X : Finset α) (r : ℕ) (hr : r < X.card) : α :=
  (X.sort (· ≤ ·))[r]'(by simpa using hr)

/-- `setSelect?` agrees with `some (setSelect ...)` when `r < X.card`. -/
theorem setSelect?_eq_some {X : Finset α} {r : ℕ} (hr : r < X.card) :
    setSelect? X r = some (setSelect X r hr) := by
  have hlen : r < (X.sort (· ≤ ·)).length := by simpa using hr
  simp [setSelect?, setSelect, List.getElem?_eq_getElem hlen]

/-- `setSelect?` returns `none` when `X.card ≤ r`. -/
theorem setSelect?_eq_none {X : Finset α} {r : ℕ} (hr : X.card ≤ r) :
    setSelect? X r = none := by
  have hlen : (X.sort (· ≤ ·)).length ≤ r := by simpa using hr
  exact List.getElem?_eq_none hlen

/-- `setSelect X r hr` belongs to `X`. -/
theorem setSelect_mem {X : Finset α} {r : ℕ} (hr : r < X.card) :
    setSelect X r hr ∈ X := by
  have hmem : setSelect X r hr ∈ X.sort (· ≤ ·) := List.getElem_mem _
  exact (Finset.mem_sort (· ≤ ·)).mp hmem

/-- `setSelect` is strictly monotone in the rank index. -/
theorem setSelect_strictMono {X : Finset α} {i j : ℕ} (hij : i < j) (hj : j < X.card) :
    setSelect X i (hij.trans hj) < setSelect X j hj := by
  have hp : (X.sort (· ≤ ·)).Pairwise (· < ·) := pairwise_lt_sort X
  exact List.pairwise_iff_getElem.mp hp i j (by simpa using hij.trans hj) (by simpa using hj) hij

/-- `setSelect` is monotone in the rank index. -/
theorem setSelect_mono {X : Finset α} {i j : ℕ} (hij : i ≤ j) (hj : j < X.card) :
    setSelect X i (lt_of_le_of_lt hij hj) ≤ setSelect X j hj := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact (setSelect_strictMono hlt hj).le

/-- Rank of `-∞` is always `0`. -/
@[simp] theorem setRank_bot (X : Finset α) : setRank X ⊥ = 0 := by
  simp [setRank]

/-- Rank of `+∞` is `|X|`. -/
@[simp] theorem setRank_top (X : Finset α) : setRank X ⊤ = X.card := by
  simp [setRank]

/-- Rank never exceeds `|X|`. -/
theorem setRank_le_card (X : Finset α) (z : Bound α) : setRank X z ≤ X.card :=
  Finset.card_filter_le _ _

/-- `setRank X` is monotone in the bound `z`. -/
theorem setRank_mono (X : Finset α) {z₁ z₂ : Bound α} (h : z₁ ≤ z₂) :
    setRank X z₁ ≤ setRank X z₂ := by
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_filter] at hx ⊢
  exact ⟨hx.1, lt_of_lt_of_le hx.2 h⟩

/-- For `l ≤ u`, `Rank_X(u) = Rank_X(l) + |X ∩ [l, u)|`. -/
theorem setRank_add_card_rangeSlice (X : Finset α) {l u : Bound α} (h : l ≤ u) :
    setRank X l + (rangeSlice X l u).card = setRank X u := by
  have hdisj : Disjoint (X.filter fun x ↦ Bound.ofKey x < l) (rangeSlice X l u) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [Finset.mem_filter, mem_rangeSlice] at h1 h2
    exact not_lt_of_ge h2.2.1 h1.2
  have hunion :
      (X.filter fun x ↦ Bound.ofKey x < l) ∪ rangeSlice X l u =
        X.filter fun x ↦ Bound.ofKey x < u := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, mem_rangeSlice]
    constructor
    · rintro (⟨hx, hl⟩ | ⟨hx, _, hu⟩)
      · exact ⟨hx, lt_of_lt_of_le hl h⟩
      · exact ⟨hx, hu⟩
    · rintro ⟨hx, hu⟩
      rcases lt_or_ge (Bound.ofKey x) l with hlt | hge
      · exact Or.inl ⟨hx, hlt⟩
      · exact Or.inr ⟨hx, hge, hu⟩
  rw [setRank, ← Finset.card_union_of_disjoint hdisj, hunion, setRank]

/-- For `l ≤ u`, `|X ∩ [l, u)| = Rank_X(u) - Rank_X(l)`. -/
theorem card_rangeSlice_eq_sub_setRank (X : Finset α) {l u : Bound α} (h : l ≤ u) :
    (rangeSlice X l u).card = setRank X u - setRank X l := by
  have := setRank_add_card_rangeSlice X h
  omega

/-- Auxiliary: the length of `(l.filter (· < x))` on a strictly sorted list equals the index `r`
of `x = l[r]`. -/
private theorem length_filter_lt_getElem {l : List α} (hp : l.Pairwise (· < ·))
    {r : ℕ} (hr : r < l.length) :
    (l.filter fun y ↦ decide (y < l[r])).length = r := by
  induction l generalizing r with
  | nil => cases hr
  | cons a t ih =>
    rw [List.pairwise_cons] at hp
    cases r with
    | zero =>
      simp only [List.getElem_cons_zero, List.filter_cons, lt_irrefl, decide_false,
        Bool.false_eq_true, ↓reduceIte]
      have hnil : t.filter (fun y ↦ decide (y < a)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro y hy
        simp only [decide_eq_true_eq]
        exact not_lt_of_ge (hp.1 y hy).le
      simp [hnil]
    | succ r' =>
      have hr' : r' < t.length := Nat.lt_of_succ_lt_succ hr
      have hlt : a < t[r'] := hp.1 _ (List.getElem_mem hr')
      simp only [List.getElem_cons_succ, List.filter_cons, hlt, decide_true, ↓reduceIte,
        List.length_cons]
      exact congrArg Nat.succ (ih hp.2 hr')

/-- `Rank_X(Select_X(r)) = r` for all `r < |X|`. -/
theorem setRank_setSelect (X : Finset α) {r : ℕ} (hr : r < X.card) :
    setRank X (Bound.ofKey (setSelect X r hr)) = r := by
  have hfilter :
      (X.filter fun x ↦ Bound.ofKey x < Bound.ofKey (setSelect X r hr)).card =
        ((X.sort (· ≤ ·)).filter fun x ↦ decide (x < setSelect X r hr)).length := by
    have hnodup : ((X.sort (· ≤ ·)).filter fun x ↦ decide (x < setSelect X r hr)).Nodup :=
      (X.sort_nodup (· ≤ ·)).filter _
    rw [← List.toFinset_card_of_nodup hnodup]
    congr 1
    ext x
    simp
  rw [setRank, hfilter]
  have hlen : r < (X.sort (· ≤ ·)).length := by simpa using hr
  exact length_filter_lt_getElem (pairwise_lt_sort X) hlen

/-- If `z` is a bound and `r < |X|`, then `z ≤ Select_X(r)` iff `Rank_X(z) ≤ r`. -/
theorem le_setSelect_iff_setRank_le {X : Finset α} {z : Bound α} {r : ℕ} (hr : r < X.card) :
    z ≤ Bound.ofKey (setSelect X r hr) ↔ setRank X z ≤ r := by
  constructor
  · intro hle
    calc setRank X z ≤ setRank X (Bound.ofKey (setSelect X r hr)) := setRank_mono X hle
      _ = r := setRank_setSelect X hr
  · intro hrank
    by_contra hlt
    push Not at hlt
    have hsub :
        insert (setSelect X r hr)
          (X.filter fun x ↦ Bound.ofKey x < Bound.ofKey (setSelect X r hr)) ⊆
          X.filter fun x ↦ Bound.ofKey x < z := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_filter] at hx ⊢
      rcases hx with rfl | ⟨hx, hlt'⟩
      · exact ⟨setSelect_mem hr, hlt⟩
      · exact ⟨hx, hlt'.trans hlt⟩
    have hnotmem :
        setSelect X r hr ∉ X.filter fun x ↦ Bound.ofKey x < Bound.ofKey (setSelect X r hr) := by
      simp
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnotmem] at hcard
    have hrank' : (X.filter fun x ↦ Bound.ofKey x < Bound.ofKey (setSelect X r hr)).card = r :=
      setRank_setSelect X hr
    rw [hrank'] at hcard
    have : r + 1 ≤ setRank X z := hcard
    omega

/-- If `z` is a bound and `r < |X|`, then `Select_X(r) < z` iff `r < Rank_X(z)`. -/
theorem setSelect_lt_iff_lt_setRank {X : Finset α} {z : Bound α} {r : ℕ} (hr : r < X.card) :
    Bound.ofKey (setSelect X r hr) < z ↔ r < setRank X z := by
  rw [← not_le, ← not_le]
  exact not_congr (le_setSelect_iff_setRank_le hr)

/-- Any element at rank `Rank_X(l) + q` with `q < |X ∩ [l, u)|` lies inside `X ∩ [l, u)`. -/
theorem setSelect_add_setRank_mem_rangeSlice {X : Finset α} {l u : Bound α} (hlu : l ≤ u)
    {q : ℕ} (hq : q < (rangeSlice X l u).card) :
    ∃ hr : setRank X l + q < X.card,
      setSelect X (setRank X l + q) hr ∈ rangeSlice X l u := by
  have hsum := setRank_add_card_rangeSlice X hlu
  have hlt : setRank X l + q < setRank X u := by omega
  have hr : setRank X l + q < X.card := lt_of_lt_of_le hlt (setRank_le_card X u)
  refine ⟨hr, ?_⟩
  rw [mem_rangeSlice]
  refine ⟨setSelect_mem hr, ?_, ?_⟩
  · exact (le_setSelect_iff_setRank_le hr).mpr (Nat.le_add_right _ _)
  · exact (setSelect_lt_iff_lt_setRank hr).mpr hlt

/-- A balanced `b`-partition of `[l, u)` in `X` (Definition 3.8): a monotone sequence of
boundaries `l = c_0 ≤ c_1 ≤ ⋯ ≤ c_b = u` whose `b` induced subranges each contain either
`⌊m/b⌋` or `⌈m/b⌉` elements of `X ∩ [l, u)`, where `m = |X ∩ [l, u)|`. -/
structure BalancedPartition (X : Finset α) (l u : Bound α) (b : ℕ) where
  /-- Boundary cut points `c_0, c_1, ..., c_b`. -/
  cut : Fin (b + 1) → Bound α
  /-- Left endpoint matches `l`. -/
  cut_zero : cut 0 = l
  /-- Right endpoint matches `u`. -/
  cut_last : cut (Fin.last b) = u
  /-- Boundary values are monotone nondecreasing. -/
  mono : Monotone cut
  /-- Each induced subrange `[c_j, c_{j+1})` contains `⌊m/b⌋` or `⌈m/b⌉` items of `X ∩ [l, u)`. -/
  balanced : ∀ j : Fin b,
    let m := (rangeSlice X l u).card
    let k := (rangeSlice X (cut j.castSucc) (cut j.succ)).card
    k = m / b ∨ k = (m + b - 1) / b

/-- Arithmetic helper: consecutive floor quantiles `⌊(j+1)m/b⌋ - ⌊jm/b⌋` equal either
`⌊m/b⌋` or `⌈m/b⌉ = (m + b - 1) / b` for `b ≥ 1`. -/
theorem quantile_diff_eq_floor_or_ceil {m b j : ℕ} (hb : 1 ≤ b) :
    (j + 1) * m / b - j * m / b = m / b ∨
      (j + 1) * m / b - j * m / b = (m + b - 1) / b := by
  have hbpos : 0 < b := hb
  set q := m / b with hq_def
  set r := m % b with hr_def
  have hm : m = b * q + r := (Nat.div_add_mod m b).symm
  have hr : r < b := Nat.mod_lt m hbpos
  have h1 : (j + 1) * m / b = (j + 1) * q + (j + 1) * r / b := by
    have heq : (j + 1) * m = ((j + 1) * r) + ((j + 1) * q) * b := by
      rw [hm]; ring
    rw [heq, Nat.add_mul_div_right _ _ hbpos, Nat.add_comm]
  have h2 : j * m / b = j * q + j * r / b := by
    have heq : j * m = (j * r) + (j * q) * b := by
      rw [hm]; ring
    rw [heq, Nat.add_mul_div_right _ _ hbpos, Nat.add_comm]
  have hmulq : (j + 1) * q = j * q + q := by ring
  rcases Nat.eq_zero_or_pos r with hr0 | hrpos
  · left
    rw [h1, h2, hr0, hmulq]
    simp only [mul_zero, Nat.zero_div, add_zero]
    exact Nat.add_sub_cancel_left (j * q) q
  · have hceil : (m + b - 1) / b = q + 1 := by
      have heq : m + b - 1 = (r - 1) + (q + 1) * b := by
        have hstep : b * q + r + b = r + (q + 1) * b := by ring
        rw [hm]
        omega
      rw [heq, Nat.add_mul_div_right _ _ hbpos, Nat.div_eq_of_lt (by omega), Nat.zero_add]
    have hstep1 : j * r / b ≤ (j + 1) * r / b :=
      Nat.div_le_div_right (Nat.mul_le_mul_right r (Nat.le_succ j))
    have hstep2 : (j + 1) * r / b ≤ j * r / b + 1 := by
      have hle : (j + 1) * r ≤ j * r + b := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      have hdiv := Nat.div_le_div_right (c := b) hle
      rwa [Nat.add_div_right _ hbpos] at hdiv
    rcases (by omega : (j + 1) * r / b = j * r / b ∨ (j + 1) * r / b = j * r / b + 1) with
      heq | heq
    · left
      rw [h1, h2, heq, hmulq]
      exact Nat.sub_eq_of_eq_add (by ring)
    · right
      rw [h1, h2, hceil, heq, hmulq]
      exact Nat.sub_eq_of_eq_add (by ring)

/-- Equivalence stated in Definition 3.8 (`main.tex:545-548`): choosing cuts `c_0 = l`, `c_b = u`,
and `c_j` so that `|X ∩ [l, c_j)| = ⌊j m / b⌋` yields a balanced `b`-partition. -/
def balancedPartitionOfQuantiles (X : Finset α) {l u : Bound α} {b : ℕ} (hb : 1 ≤ b)
    (c : Fin (b + 1) → Bound α)
    (hc0 : c 0 = l) (hcb : c (Fin.last b) = u) (hmono : Monotone c)
    (hquant : ∀ j : Fin (b + 1),
      (rangeSlice X l (c j)).card = j.val * (rangeSlice X l u).card / b) :
    BalancedPartition X l u b where
  cut := c
  cut_zero := hc0
  cut_last := hcb
  mono := hmono
  balanced := by
    intro j
    have hlc : l ≤ c j.castSucc := hc0 ▸ hmono (Fin.zero_le _)
    have hcc : c j.castSucc ≤ c j.succ := hmono (Fin.castSucc_le_succ j)
    have hsplit := card_rangeSlice_split X hlc hcc
    have hq1 := hquant j.castSucc
    have hq2 := hquant j.succ
    have hk :
        (rangeSlice X (c j.castSucc) (c j.succ)).card =
          (j.val + 1) * (rangeSlice X l u).card / b - j.val * (rangeSlice X l u).card / b := by
      simp only [Fin.val_castSucc, Fin.val_succ] at hq1 hq2
      omega
    rw [hk]
    exact quantile_diff_eq_floor_or_ceil hb

/-- Auxiliary quantile inequality: for `j < b`, `1 ≤ b`, and `m ≠ 0`, `⌊j m / b⌋ < m`. -/
theorem quantile_lt_card {j m b : ℕ} (hb : 1 ≤ b) (hj : j < b) (hm : m ≠ 0) :
    j * m / b < m := by
  have hmul : j * m < m * b := by
    rw [Nat.mul_comm m b]
    exact Nat.mul_lt_mul_of_pos_right hj (Nat.pos_of_ne_zero hm)
  exact (Nat.div_lt_iff_lt_mul hb).mpr hmul

/-- Explicit rank/select construction of a balanced `b`-partition for any `l ≤ u` and `b ≥ 1`:
when `m = |X ∩ [l, u)| > 0`, interior cuts are `Select_X(Rank_X(l) + ⌊j m / b⌋)`;
when `m = 0`, interior cuts coincide with `l`. -/
def canonicalBalancedPartition (X : Finset α) {l u : Bound α} (hlu : l ≤ u)
    {b : ℕ} (hb : 1 ≤ b) : BalancedPartition X l u b :=
  let m := (rangeSlice X l u).card
  let r₀ := setRank X l
  let cutFn : Fin (b + 1) → Bound α := fun j ↦
    if hj0 : j.val = 0 then l
    else if hjb : j.val = b then u
    else if hm : m = 0 then l
    else
      have hq : j.val * m / b < m := quantile_lt_card hb (by omega) hm
      Bound.ofKey (setSelect X (r₀ + j.val * m / b)
        (setSelect_add_setRank_mem_rangeSlice hlu hq).1)
  have hcut_zero : cutFn 0 = l := by simp [cutFn]
  have hcut_last : cutFn (Fin.last b) = u := by
    have hb0 : b ≠ 0 := by omega
    simp [cutFn, hb0]
  have hcut_mem_range : ∀ (j : Fin (b + 1)), l ≤ cutFn j ∧ cutFn j ≤ u := by
    intro j
    dsimp only [cutFn]
    split_ifs with hj0 hjb hm
    · exact ⟨le_rfl, hlu⟩
    · exact ⟨hlu, le_rfl⟩
    · exact ⟨le_rfl, hlu⟩
    · have hq : j.val * m / b < m := quantile_lt_card hb (by omega) hm
      have hmem := (setSelect_add_setRank_mem_rangeSlice hlu hq).2
      rw [mem_rangeSlice] at hmem
      exact ⟨hmem.2.1, hmem.2.2.le⟩
  have hmono : Monotone cutFn := by
    intro i j hij
    by_cases hi0 : i.val = 0
    · have hi : cutFn i = l := by simp only [cutFn, hi0, ↓reduceDIte]
      rw [hi]
      exact (hcut_mem_range j).1
    · by_cases hjb : j.val = b
      · have hb0 : b ≠ 0 := by omega
        have hj : cutFn j = u := by simp only [cutFn, hjb, hb0, ↓reduceDIte]
        rw [hj]
        exact (hcut_mem_range i).2
      · have hib : i.val ≠ b := by
          have : i.val ≤ j.val := hij
          omega
        have hj0 : j.val ≠ 0 := by
          have : i.val ≤ j.val := hij
          omega
        by_cases hm : m = 0
        · have hi : cutFn i = l := by simp only [cutFn, hi0, hib, hm, ↓reduceDIte]
          have hj : cutFn j = l := by simp only [cutFn, hj0, hjb, hm, ↓reduceDIte]
          rw [hi, hj]
        · simp only [cutFn, hi0, hib, hj0, hjb, hm, ↓reduceDIte]
          apply Bound.ofKey_le_ofKey.mpr
          apply setSelect_mono
          exact Nat.add_le_add_left
            (Nat.div_le_div_right (Nat.mul_le_mul_right m hij)) r₀
  have hquant : ∀ j : Fin (b + 1), (rangeSlice X l (cutFn j)).card = j.val * m / b := by
    intro j
    dsimp only [cutFn]
    split_ifs with hj0 hjb hm
    · rw [hj0, rangeSlice_eq_empty_of_le le_rfl]
      simp
    · rw [hjb, Nat.mul_div_right m hb]
    · rw [rangeSlice_eq_empty_of_le le_rfl, hm]
      simp
    · have hq : j.val * m / b < m := quantile_lt_card hb (by omega) hm
      have hmem := (setSelect_add_setRank_mem_rangeSlice hlu hq).2
      have hle : l ≤ Bound.ofKey (setSelect X (r₀ + j.val * m / b)
          (setSelect_add_setRank_mem_rangeSlice hlu hq).1) :=
        (mem_rangeSlice.mp hmem).2.1
      rw [card_rangeSlice_eq_sub_setRank X hle, setRank_setSelect]
      exact Nat.add_sub_cancel_left r₀ (j.val * m / b)
  balancedPartitionOfQuantiles X hb cutFn hcut_zero hcut_last hmono hquant

/-- Interior cuts of `canonicalBalancedPartition` when `|X ∩ [l, u)| ≠ 0`. -/
theorem canonicalBalancedPartition_cut_interior (X : Finset α) {l u : Bound α} (hlu : l ≤ u)
    {b : ℕ} (hb : 1 ≤ b) (hm : (rangeSlice X l u).card ≠ 0)
    {j : Fin (b + 1)} (hj0 : j.val ≠ 0) (hjb : j.val ≠ b) :
    (canonicalBalancedPartition X hlu hb).cut j =
      Bound.ofKey (setSelect X (setRank X l + j.val * (rangeSlice X l u).card / b)
        (setSelect_add_setRank_mem_rangeSlice hlu (quantile_lt_card hb (by omega) hm)).1) := by
  dsimp only [canonicalBalancedPartition, balancedPartitionOfQuantiles]
  simp only [hj0, hjb, hm, ↓reduceDIte]

end OrderStatistics

/-! ### Abstract Range-Summarizable Order-Statistics Store (Definition 3.9) -/

/-- A Range-Summarizable Order-Statistics Store (RSOS) over `(α, M, φ)` (Definition 3.9):
a dynamic ordered-set data structure supporting `size`, `Aggregate`, `Rank`, `Select`,
`Enumerate`, `Insert`, and `Delete` with exact semantic specifications under a state invariant. -/
structure RSOS (α : Type u) (M : Type v) [LinearOrder α] [AddMonoid M] (φ : α → M) where
  /-- Representation type of the dynamic store. -/
  State : Type w
  /-- Finite subset represented by a store state. -/
  toFinset : State → Finset α
  /-- Structural invariant preserved by all dynamic updates. -/
  Inv : State → Prop
  /-- Empty store state representing `∅`. -/
  empty : State
  /-- The empty store satisfies the invariant. -/
  inv_empty : Inv empty
  /-- The empty store represents `∅`. -/
  toFinset_empty : toFinset empty = ∅
  /-- Cardinality query `size()`. -/
  size : State → ℕ
  /-- Range aggregate query `Aggregate(l, u)`. -/
  aggregate : State → Bound α → Bound α → RangeAggregate M
  /-- Rank query `Rank(z)`. -/
  rank : State → Bound α → ℕ
  /-- Order-statistic selection `Select(r)`. -/
  select : State → ℕ → Option α
  /-- Ordered enumeration `Enumerate(l, u)`. -/
  enumerate : State → Bound α → Bound α → List α
  /-- Dynamic insertion `Insert(x)`. -/
  insert : State → α → State
  /-- Dynamic deletion `Delete(x)`. -/
  delete : State → α → State
  /-- `size` returns `|X|`. -/
  size_spec : ∀ s, Inv s → size s = (toFinset s).card
  /-- `aggregate l u` returns `A(X ∩ [l, u))`. -/
  aggregate_spec : ∀ s, Inv s → ∀ l u,
    aggregate s l u = rangeAggregate φ (rangeSlice (toFinset s) l u)
  /-- `rank z` returns `Rank_X(z)`. -/
  rank_spec : ∀ s, Inv s → ∀ z, rank s z = setRank (toFinset s) z
  /-- `select r` returns `Select_X(r)`. -/
  select_spec : ∀ s, Inv s → ∀ r, select s r = setSelect? (toFinset s) r
  /-- `enumerate l u` returns the sorted contents of `X ∩ [l, u)`. -/
  enumerate_spec : ∀ s, Inv s → ∀ l u,
    enumerate s l u = (rangeSlice (toFinset s) l u).sort (· ≤ ·)
  /-- `insert` preserves the invariant. -/
  inv_insert : ∀ s, Inv s → ∀ x, Inv (insert s x)
  /-- `insert x` adds `x` to the represented set. -/
  toFinset_insert : ∀ s, Inv s → ∀ x, toFinset (insert s x) = Insert.insert x (toFinset s)
  /-- `delete` preserves the invariant. -/
  inv_delete : ∀ s, Inv s → ∀ x, Inv (delete s x)
  /-- `delete x` removes `x` from the represented set. -/
  toFinset_delete : ∀ s, Inv s → ∀ x, toFinset (delete s x) = (toFinset s).erase x

/-- A cost-instrumented RSOS whose operations execute in the `Cslib` time-complexity monad
`TimeM ℕ`, tracking exact operation counts alongside semantic correctness. -/
structure TimedRSOS (α : Type u) (M : Type v) [LinearOrder α] [AddMonoid M] (φ : α → M) where
  /-- Representation type of the dynamic store. -/
  State : Type w
  /-- Finite subset represented by a store state. -/
  toFinset : State → Finset α
  /-- Structural invariant preserved by all dynamic updates. -/
  Inv : State → Prop
  /-- Empty store state representing `∅`. -/
  empty : State
  /-- The empty store satisfies the invariant. -/
  inv_empty : Inv empty
  /-- The empty store represents `∅`. -/
  toFinset_empty : toFinset empty = ∅
  /-- Timed cardinality query `size()`. -/
  sizeM : State → TimeM ℕ ℕ
  /-- Timed range aggregate query `Aggregate(l, u)`. -/
  aggregateM : State → Bound α → Bound α → TimeM ℕ (RangeAggregate M)
  /-- Timed rank query `Rank(z)`. -/
  rankM : State → Bound α → TimeM ℕ ℕ
  /-- Timed order-statistic selection `Select(r)`. -/
  selectM : State → ℕ → TimeM ℕ (Option α)
  /-- Timed ordered enumeration `Enumerate(l, u)`. -/
  enumerateM : State → Bound α → Bound α → TimeM ℕ (List α)
  /-- Timed dynamic insertion `Insert(x)`. -/
  insertM : State → α → TimeM ℕ State
  /-- Timed dynamic deletion `Delete(x)`. -/
  deleteM : State → α → TimeM ℕ State
  /-- `sizeM` returns `|X|`. -/
  size_spec : ∀ s, Inv s → (sizeM s).ret = (toFinset s).card
  /-- `aggregateM l u` returns `A(X ∩ [l, u))`. -/
  aggregate_spec : ∀ s, Inv s → ∀ l u,
    (aggregateM s l u).ret = rangeAggregate φ (rangeSlice (toFinset s) l u)
  /-- `rankM z` returns `Rank_X(z)`. -/
  rank_spec : ∀ s, Inv s → ∀ z, (rankM s z).ret = setRank (toFinset s) z
  /-- `selectM r` returns `Select_X(r)`. -/
  select_spec : ∀ s, Inv s → ∀ r, (selectM s r).ret = setSelect? (toFinset s) r
  /-- `enumerateM l u` returns the sorted contents of `X ∩ [l, u)`. -/
  enumerate_spec : ∀ s, Inv s → ∀ l u,
    (enumerateM s l u).ret = (rangeSlice (toFinset s) l u).sort (· ≤ ·)
  /-- `insertM` preserves the invariant. -/
  inv_insert : ∀ s, Inv s → ∀ x, Inv (insertM s x).ret
  /-- `insertM x` adds `x` to the represented set. -/
  toFinset_insert : ∀ s, Inv s → ∀ x, toFinset (insertM s x).ret = Insert.insert x (toFinset s)
  /-- `deleteM` preserves the invariant. -/
  inv_delete : ∀ s, Inv s → ∀ x, Inv (deleteM s x).ret
  /-- `deleteM x` removes `x` from the represented set. -/
  toFinset_delete : ∀ s, Inv s → ∀ x, toFinset (deleteM s x).ret = (toFinset s).erase x

/-- Erase timing annotations from a `TimedRSOS` to obtain its underlying pure `RSOS`. -/
abbrev TimedRSOS.toRSOS {α : Type u} {M : Type v} [LinearOrder α] [AddMonoid M]
    {φ : α → M} (O : TimedRSOS α M φ) : RSOS α M φ where
  State := O.State
  toFinset := O.toFinset
  Inv := O.Inv
  empty := O.empty
  inv_empty := O.inv_empty
  toFinset_empty := O.toFinset_empty
  size s := (O.sizeM s).ret
  aggregate s l u := (O.aggregateM s l u).ret
  rank s z := (O.rankM s z).ret
  select s r := (O.selectM s r).ret
  enumerate s l u := (O.enumerateM s l u).ret
  insert s x := (O.insertM s x).ret
  delete s x := (O.deleteM s x).ret
  size_spec := O.size_spec
  aggregate_spec := O.aggregate_spec
  rank_spec := O.rank_spec
  select_spec := O.select_spec
  enumerate_spec := O.enumerate_spec
  inv_insert := O.inv_insert
  toFinset_insert := O.toFinset_insert
  inv_delete := O.inv_delete
  toFinset_delete := O.toFinset_delete

/-! ### Concrete instantiations: Appendix A example and Section 6.1 Negentropy model -/

/-- Ordered universe `ℕ ×ₗ Fin 256` from Appendix A (`sec:example:rangeaggr`), ordered
lexicographically by `(timestamp, 8-bit identifier)`. -/
abbrev ExampleKey : Type := ℕ ×ₗ Fin 256

/-- Element-summary map `φ(t, id) := id` into `(ZMod 256, +, 0)` (Appendix A). -/
def examplePhi (k : ExampleKey) : ZMod 256 := (k.2.val : ZMod 256)

/-- Concrete replica state `X = {(10, a1), (10, f3), (11, 1c), (13, 7b)}` from Appendix A. -/
def exampleReplica : Finset ExampleKey :=
  {toLex (10, ⟨0xa1, by omega⟩), toLex (10, ⟨0xf3, by omega⟩),
   toLex (11, ⟨0x1c, by omega⟩), toLex (13, ⟨0x7b, by omega⟩)}

/-- Timestamp lower bound `10` embedded as `(10, 0)` in `Bound ExampleKey`. -/
def exampleLower : Bound ExampleKey := Bound.ofKey (toLex (10, ⟨0, by omega⟩))

/-- Timestamp upper bound `13` embedded as `(13, 0)` in `Bound ExampleKey`. -/
def exampleUpper : Bound ExampleKey := Bound.ofKey (toLex (13, ⟨0, by omega⟩))

/-- Exact slice `X ∩ [10, 13) = {(10, a1), (10, f3), (11, 1c)}` from Appendix A. -/
theorem example_rangeSlice_eq :
    rangeSlice exampleReplica exampleLower exampleUpper =
      {toLex (10, ⟨0xa1, by omega⟩), toLex (10, ⟨0xf3, by omega⟩),
       toLex (11, ⟨0x1c, by omega⟩)} := by
  decide

/-- Verification of Appendix A (`main.tex:1513-1528`):
`A(X ∩ [10, 13)) = (3, 0xb0)` in `ℕ × ZMod 256`. -/
theorem example_rangeAggregate_eq :
    rangeAggregate examplePhi (rangeSlice exampleReplica exampleLower exampleUpper) =
      ⟨3, (0xb0 : ZMod 256)⟩ := by
  rw [example_rangeSlice_eq]
  set S : Finset ExampleKey :=
    {toLex (10, ⟨0xa1, by omega⟩), toLex (10, ⟨0xf3, by omega⟩),
     toLex (11, ⟨0x1c, by omega⟩)}
  set L : List ExampleKey :=
    [toLex (10, ⟨0xa1, by omega⟩), toLex (10, ⟨0xf3, by omega⟩),
     toLex (11, ⟨0x1c, by omega⟩)]
  have hsort : S.sort (· ≤ ·) = L := by
    have hp : L.Pairwise (· < ·) := by decide
    have hnodup : L.Nodup := hp.imp fun h ↦ h.ne
    have hperm : List.Perm (S.sort (· ≤ ·)) L := by
      rw [List.perm_ext_iff_of_nodup (S.sort_nodup (· ≤ ·)) hnodup]
      intro x
      simp [S, L]
    exact hperm.eq_of_pairwise
      (fun _ _ _ _ h1 h2 ↦ absurd (h1.trans h2) (lt_irrefl _))
      (pairwise_lt_sort S) hp
  ext
  · decide
  · simp only [rangeAggregate_summary, summary, hsort, L, summaryList, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero, examplePhi]
    decide

/-- Negentropy ordered record universe `ℕ ×ₗ Fin (2^256)` ordered lexicographically by
`(timestamp, 256-bit identifier)` (Section 6.1, `main.tex:894-913`). -/
abbrev NegentropyKey : Type := ℕ ×ₗ Fin (2 ^ 256)

/-- Negentropy element-summary map projecting a record to its 256-bit identifier in
`(ZMod (2^256), +, 0)` (Section 6.1, `main.tex:906-913`). -/
def negentropyPhi (k : NegentropyKey) : ZMod (2 ^ 256) := (k.2.val : ZMod (2 ^ 256))

end Papers.arxiv_2603_19820
