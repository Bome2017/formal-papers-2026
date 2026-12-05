module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kimon Boehmer, "Submodular Max-Min
   Allocation under Identical Valuations", arXiv:2604.12417v1, https://arxiv.org/abs/2604.12417v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_12417.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Truncated Max-Sum Greedy Traces and Core Lemmas (Section 3)

This module formalizes Algorithm 1 (`algo:trunc` / `alg:greedy-maxsum`) and Lemmas 3.2–3.4 of
Kimon Boehmer, *Submodular Max-Min Allocation under Identical Valuations* (`arXiv:2604.12417`,
`main.tex:272-391`):

- `GreedyTrace`: valid executions of Algorithm 1 with arbitrary tie-breaking and optional global
  cardinality budget `k`, plus constructive existence (`exists_greedyTrace`).
- Lemma 3.2 (`lem:help-max-sum-greedy`) and the global-cardinality bijection bound (`eq:card-1`).
- Lemma 3.3 (`lem:help2-max-sum-greedy`): `f (A_p) ≤ 2 * τ`.
- Lemma 3.4 (`lem:1-3-approx`): `f_min(A*) < f (A_q) + (1 / m) * ∑ p, f (A_p)`.
- Per-player allocation order and monotone marginal-gain lemmas used in Section 3.1.
-/

public section

namespace Papers.arxiv_2604_12417

open Cslib.Algorithms.Lean.Submodular

/-! ### Step-by-Step Bundles and Allocated Sets -/

section StepHelpers

variable {P J : Type*} [DecidableEq J]

/-- Partial bundle of player `p` immediately before Phase-2 step `t` (having received `init p`
in Phase 1 and all items assigned to `p` in `steps.take t`). -/
def bundleAt [DecidableEq P] (init : P ↪ J) (steps : List (J × P)) (t : ℕ) (p : P) : Finset J :=
  insert (init p) (((steps.take t).filter fun s ↦ s.2 = p).map Prod.fst).toFinset

/-- Set of all items allocated immediately before Phase-2 step `t`. -/
def allocatedAt [Fintype P] (init : P ↪ J) (steps : List (J × P)) (t : ℕ) : Finset J :=
  Finset.univ.image init ∪ ((steps.take t).map Prod.fst).toFinset

@[simp] theorem bundleAt_zero [DecidableEq P] (init : P ↪ J) (steps : List (J × P)) (p : P) :
    bundleAt init steps 0 p = {init p} := by
  simp [bundleAt]

@[simp] theorem allocatedAt_zero [Fintype P] (init : P ↪ J) (steps : List (J × P)) :
    allocatedAt init steps 0 = Finset.univ.image init := by
  simp [allocatedAt]

theorem bundleAt_mono [DecidableEq P] (init : P ↪ J) (steps : List (J × P)) {t₁ t₂ : ℕ}
    (h : t₁ ≤ t₂) (p : P) :
    bundleAt init steps t₁ p ⊆ bundleAt init steps t₂ p := by
  intro j hj
  simp only [bundleAt, Finset.mem_insert, List.mem_toFinset, List.mem_map, List.mem_filter,
    decide_eq_true_eq] at hj ⊢
  rcases hj with rfl | ⟨s, ⟨hs_mem, hs_p⟩, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨s, ⟨(List.take_prefix_take_left h).subset hs_mem, hs_p⟩, rfl⟩

theorem allocatedAt_mono [Fintype P] (init : P ↪ J) (steps : List (J × P)) {t₁ t₂ : ℕ}
    (h : t₁ ≤ t₂) :
    allocatedAt init steps t₁ ⊆ allocatedAt init steps t₂ := by
  intro j hj
  simp only [allocatedAt, Finset.mem_union, List.mem_toFinset, List.mem_map] at hj ⊢
  rcases hj with hj | ⟨s, hs_mem, rfl⟩
  · exact Or.inl hj
  · exact Or.inr ⟨s, (List.take_prefix_take_left h).subset hs_mem, rfl⟩

theorem bundleAt_succ [DecidableEq P] (init : P ↪ J) (steps : List (J × P)) (t : ℕ)
    (ht : t < steps.length) (p : P) :
    bundleAt init steps (t + 1) p =
      if steps[t].2 = p then insert steps[t].1 (bundleAt init steps t p)
      else bundleAt init steps t p := by
  have htake : steps.take (t + 1) = steps.take t ++ [steps[t]] :=
    List.take_succ_eq_append_getElem ht
  by_cases hp : steps[t].2 = p
  · rw [ite_eq_left hp]
    ext x
    simp only [bundleAt, htake, Finset.mem_insert, List.mem_toFinset, List.mem_map, List.mem_filter,
      List.mem_append, List.mem_singleton, decide_eq_true_eq]
    constructor
    · rintro (rfl | ⟨s, ⟨hs | rfl, hsp⟩, rfl⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨s, ⟨hs, hsp⟩, rfl⟩)
      · exact Or.inl rfl
    · rintro (rfl | rfl | ⟨s, ⟨hs, hsp⟩, rfl⟩)
      · exact Or.inr ⟨steps[t], ⟨Or.inr rfl, hp⟩, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨s, ⟨Or.inl hs, hsp⟩, rfl⟩
  · rw [ite_eq_right hp]
    ext x
    simp only [bundleAt, htake, Finset.mem_insert, List.mem_toFinset, List.mem_map, List.mem_filter,
      List.mem_append, List.mem_singleton, decide_eq_true_eq]
    constructor
    · rintro (rfl | ⟨s, ⟨hs | rfl, hsp⟩, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨s, ⟨hs, hsp⟩, rfl⟩
      · exact absurd hsp hp
    · rintro (rfl | ⟨s, ⟨hs, hsp⟩, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨s, ⟨Or.inl hs, hsp⟩, rfl⟩

theorem allocatedAt_succ [Fintype P] (init : P ↪ J) (steps : List (J × P)) (t : ℕ)
    (ht : t < steps.length) :
    allocatedAt init steps (t + 1) = insert steps[t].1 (allocatedAt init steps t) := by
  have htake : steps.take (t + 1) = steps.take t ++ [steps[t]] :=
    List.take_succ_eq_append_getElem ht
  simp only [allocatedAt, htake, List.map_append, List.map_cons, List.map_nil,
    List.toFinset_append, List.toFinset_cons, List.toFinset_nil]
  ext x
  simp [or_comm]

theorem mem_allocatedAt_iff [Fintype P] [DecidableEq P] (init : P ↪ J) (steps : List (J × P))
    (t : ℕ) (j : J) :
    j ∈ allocatedAt init steps t ↔ ∃ p : P, j ∈ bundleAt init steps t p := by
  constructor
  · intro hj
    simp only [allocatedAt, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      List.mem_toFinset, List.mem_map] at hj
    rcases hj with ⟨p, rfl⟩ | ⟨s, hs, rfl⟩
    · exact ⟨p, by simp [bundleAt]⟩
    · refine ⟨s.2, ?_⟩
      simp only [bundleAt, Finset.mem_insert, List.mem_toFinset, List.mem_map, List.mem_filter,
        decide_eq_true_eq]
      exact Or.inr ⟨s, ⟨hs, rfl⟩, rfl⟩
  · rintro ⟨p, hp⟩
    simp only [bundleAt, Finset.mem_insert, List.mem_toFinset, List.mem_map, List.mem_filter,
      decide_eq_true_eq] at hp
    simp only [allocatedAt, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      List.mem_toFinset, List.mem_map]
    rcases hp with rfl | ⟨s, ⟨hs, _⟩, rfl⟩
    · exact Or.inl ⟨p, rfl⟩
    · exact Or.inr ⟨s, hs, rfl⟩

end StepHelpers

/-! ### Algorithm 1 (`GreedyTrace`) -/

/-- A valid execution trace of Algorithm 1 (*Truncated Max-Sum Greedy*, `main.tex:284-298`) with
threshold `τ` and global cardinality budget `k` (unconstrained runs use `k = Fintype.card J`). -/
structure GreedyTrace (P J : Type*) [Fintype P] [DecidableEq P] [DecidableEq J]
    (f : Finset J → ℝ) (τ : ℝ) (k : ℕ) where
  /-- Phase 1: allocates `|P|` distinct items with largest singleton value, one per player. -/
  init : P ↪ J
  /-- Every unallocated item after Phase 1 has singleton value at most every Phase-1 item. -/
  init_top : ∀ (p : P) (j : J), j ∉ Finset.univ.image init → f {j} ≤ f {init p}
  /-- Phase 2: ordered sequence of `(item, player)` pairs allocated in the `while` loop. -/
  steps : List (J × P)
  /-- Each Phase-2 item has not been allocated earlier. -/
  step_fresh : ∀ t : Fin steps.length, steps[t.1].1 ∉ allocatedAt init steps t.1
  /-- Each Phase-2 recipient has current bundle value strictly below `τ`. -/
  step_elig : ∀ t : Fin steps.length, f (bundleAt init steps t.1 steps[t.1].2) < τ
  /-- Each Phase-2 step maximizes marginal gain over all unallocated items and eligible players. -/
  step_max : ∀ (t : Fin steps.length) (j : J) (p : P),
    j ∉ allocatedAt init steps t.1 →
    f (bundleAt init steps t.1 p) < τ →
    marginalGain f (bundleAt init steps t.1 p) j ≤
      marginalGain f (bundleAt init steps t.1 steps[t.1].2) steps[t.1].1
  /-- Total number of allocated items respects the cardinality budget `k`. -/
  card_le : Fintype.card P + steps.length ≤ k
  /-- Loop termination: budget exhausted, all items allocated, or all players reached `τ`. -/
  terminated :
    Fintype.card P + steps.length = k ∨
    (∀ j : J, j ∈ allocatedAt init steps steps.length) ∨
    (∀ p : P, τ ≤ f (bundleAt init steps steps.length p))

namespace GreedyTrace

variable {P J : Type*} [Fintype P] [DecidableEq P] [DecidableEq J]
  {f : Finset J → ℝ} {τ : ℝ} {k : ℕ}

/-- Pairwise disjointness of `bundleAt` holds at every step `t ≤ steps.length`. -/
theorem bundleAt_pairwiseDisjoint (T : GreedyTrace P J f τ k) :
    ∀ t ≤ T.steps.length, Pairwise fun p₁ p₂ ↦
      Disjoint (bundleAt T.init T.steps t p₁) (bundleAt T.init T.steps t p₂) := by
  intro t
  induction t with
  | zero =>
    intro _ p₁ p₂ hne
    simp only [bundleAt_zero]
    exact Finset.disjoint_singleton.mpr (T.init.injective.ne hne)
  | succ t ih =>
    intro ht
    have hlt : t < T.steps.length := Nat.lt_of_succ_le ht
    have hprev := ih (Nat.le_of_lt hlt)
    have hfresh : ∀ r : P, T.steps[t].1 ∉ bundleAt T.init T.steps t r := fun r hr ↦
      T.step_fresh ⟨t, hlt⟩ ((mem_allocatedAt_iff T.init T.steps t _).mpr ⟨r, hr⟩)
    intro p₁ p₂ hne
    rw [bundleAt_succ T.init T.steps t hlt p₁, bundleAt_succ T.init T.steps t hlt p₂]
    by_cases h1 : T.steps[t].2 = p₁ <;> by_cases h2 : T.steps[t].2 = p₂
    · exact absurd (h1.symm.trans h2) hne
    · rw [ite_eq_left h1, ite_eq_right h2]
      exact Finset.disjoint_insert_left.mpr ⟨hfresh p₂, hprev hne⟩
    · rw [ite_eq_right h1, ite_eq_left h2]
      exact Finset.disjoint_insert_right.mpr ⟨hfresh p₁, hprev hne⟩
    · rw [ite_eq_right h1, ite_eq_right h2]
      exact hprev hne

/-- The final partial allocation produced by a greedy trace `T`. -/
def toAllocation (T : GreedyTrace P J f τ k) : PartialAllocation P J where
  bundle p := bundleAt T.init T.steps T.steps.length p
  pairwiseDisjoint := T.bundleAt_pairwiseDisjoint T.steps.length le_rfl

@[simp] theorem toAllocation_bundle (T : GreedyTrace P J f τ k) (p : P) :
    T.toAllocation.bundle p = bundleAt T.init T.steps T.steps.length p := by
  simp [toAllocation]

/-- The initial item `T.init p` always belongs to `T.toAllocation.bundle p`. -/
theorem init_mem_bundle (T : GreedyTrace P J f τ k) (p : P) :
    T.init p ∈ T.toAllocation.bundle p := by
  simp [toAllocation, bundleAt]

/-- The allocated items of `T.toAllocation` equal `allocatedAt T.init T.steps T.steps.length`. -/
theorem toAllocation_allocated (T : GreedyTrace P J f τ k) :
    T.toAllocation.allocated = allocatedAt T.init T.steps T.steps.length := by
  ext j
  simp [PartialAllocation.mem_allocated, mem_allocatedAt_iff, toAllocation]

/-- Cardinality of `allocatedAt` at step `t ≤ steps.length` is exactly `|P| + t`. -/
theorem card_allocatedAt (T : GreedyTrace P J f τ k) :
    ∀ t ≤ T.steps.length, (allocatedAt T.init T.steps t).card = Fintype.card P + t := by
  intro t
  induction t with
  | zero =>
    intro _
    simp [allocatedAt_zero, Finset.card_image_of_injective _ T.init.injective]
  | succ t ih =>
    intro ht
    have hlt : t < T.steps.length := Nat.lt_of_succ_le ht
    rw [allocatedAt_succ T.init T.steps t hlt,
      Finset.card_insert_of_notMem (T.step_fresh ⟨t, hlt⟩), ih (Nat.le_of_lt hlt)]
    omega

/-- Total allocated item count of `T.toAllocation`. -/
theorem card_allocated (T : GreedyTrace P J f τ k) :
    T.toAllocation.allocated.card = Fintype.card P + T.steps.length := by
  rw [T.toAllocation_allocated]
  exact T.card_allocatedAt T.steps.length le_rfl

/-- `T.toAllocation` respects the global cardinality budget `k`. -/
theorem card_allocated_le (T : GreedyTrace P J f τ k) :
    T.toAllocation.allocated.card ≤ k := by
  rw [T.card_allocated]
  exact T.card_le

/-- If some player finishes below `τ`, then either the budget `k` is attained or all items
are allocated. -/
theorem card_eq_or_complete_of_lt (T : GreedyTrace P J f τ k) {q : P}
    (hq : f (T.toAllocation.bundle q) < τ) :
    T.toAllocation.allocated.card = k ∨ T.toAllocation.IsComplete := by
  rcases T.terminated with hcard | hall | hge
  · exact Or.inl (T.card_allocated.trans hcard)
  · refine Or.inr (PartialAllocation.isComplete_iff.mpr fun j ↦ ?_)
    exact (mem_allocatedAt_iff T.init T.steps T.steps.length j).mp (hall j)
  · exact absurd (hge q) (not_le.mpr (by simpa using hq))

/-- In an unconstrained run (`k = Fintype.card J`), if some player finishes below `τ`, then
`T.toAllocation` is complete. -/
theorem isComplete_of_lt [Fintype J] (T : GreedyTrace P J f τ (Fintype.card J)) {q : P}
    (hq : f (T.toAllocation.bundle q) < τ) :
    T.toAllocation.IsComplete := by
  rcases T.card_eq_or_complete_of_lt hq with hcard | hcomp
  · rw [PartialAllocation.isComplete_iff_allocated_eq_univ]
    exact Finset.eq_univ_of_card _ hcard
  · exact hcomp

/-- When `k ≤ Fintype.card J` and some player finishes below `τ`, `T.toAllocation` allocates
exactly `k` items. -/
theorem card_allocated_eq_of_lt [Fintype J] (T : GreedyTrace P J f τ k) (hkJ : k ≤ Fintype.card J)
    {q : P} (hq : f (T.toAllocation.bundle q) < τ) :
    T.toAllocation.allocated.card = k := by
  rcases T.card_eq_or_complete_of_lt hq with hcard | hcomp
  · exact hcard
  · have huniv : T.toAllocation.allocated = Finset.univ :=
      PartialAllocation.isComplete_iff_allocated_eq_univ.mp hcomp
    have hge : Fintype.card J ≤ T.toAllocation.allocated.card := by
      rw [huniv, Finset.card_univ]
    exact le_antisymm T.card_allocated_le (hkJ.trans hge)

/-- Distinct Phase-2 steps allocate distinct items. -/
theorem steps_fst_nodup (T : GreedyTrace P J f τ k) : (T.steps.map Prod.fst).Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro i j heq
  have hi : i.1 < T.steps.length := by simpa using i.2
  have hj : j.1 < T.steps.length := by simpa using j.2
  have heq' : T.steps[i.1].1 = T.steps[j.1].1 := by simpa using heq
  apply Fin.ext
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmem : T.steps[i.1].1 ∈ allocatedAt T.init T.steps j.1 := by
      simp only [allocatedAt, Finset.mem_union, List.mem_toFinset, List.mem_map]
      refine Or.inr ⟨T.steps[i.1], ?_, rfl⟩
      exact List.mem_iff_getElem.mpr ⟨i.1, by simp [List.length_take]; omega, by simp⟩
    rw [heq'] at hmem
    exact T.step_fresh ⟨j.1, hj⟩ hmem
  · have hmem : T.steps[j.1].1 ∈ allocatedAt T.init T.steps i.1 := by
      simp only [allocatedAt, Finset.mem_union, List.mem_toFinset, List.mem_map]
      refine Or.inr ⟨T.steps[j.1], ?_, rfl⟩
      exact List.mem_iff_getElem.mpr ⟨j.1, by simp [List.length_take]; omega, by simp⟩
    rw [← heq'] at hmem
    exact T.step_fresh ⟨i.1, hi⟩ hmem

/-- Every item `j ∈ T.toAllocation.bundle p` is either `T.init p` or allocated at a unique
Phase-2 step `t : Fin T.steps.length` with `T.steps[t.1] = (j, p)`. -/
theorem mem_bundle_iff (T : GreedyTrace P J f τ k) {p : P} {j : J} :
    j ∈ T.toAllocation.bundle p ↔
      j = T.init p ∨ ∃ t : Fin T.steps.length, T.steps[t.1] = (j, p) := by
  simp only [toAllocation_bundle, bundleAt, List.take_length, Finset.mem_insert,
    List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro (rfl | ⟨s, ⟨hs, hsp⟩, rfl⟩)
    · exact Or.inl rfl
    · obtain ⟨t, ht, hst⟩ := List.mem_iff_getElem.mp hs
      refine Or.inr ⟨⟨t, ht⟩, ?_⟩
      cases s
      simp only at hsp hst ⊢
      subst hsp
      exact hst
  · rintro (rfl | ⟨t, ht⟩)
    · exact Or.inl rfl
    · refine Or.inr ⟨T.steps[t.1], ⟨List.getElem_mem t.2, ?_⟩, ?_⟩ <;> simp [ht]

/-- The Phase-2 step index of a Phase-2 item is unique. -/
theorem step_index_unique (T : GreedyTrace P J f τ k) {t₁ t₂ : Fin T.steps.length}
    (h : T.steps[t₁.1].1 = T.steps[t₂.1].1) : t₁ = t₂ := by
  have hnodup := T.steps_fst_nodup
  have h1 : t₁.1 < (T.steps.map Prod.fst).length := by simp [t₁.2]
  have h2 : t₂.1 < (T.steps.map Prod.fst).length := by simp [t₂.2]
  have heq : (T.steps.map Prod.fst)[t₁.1]'h1 = (T.steps.map Prod.fst)[t₂.1]'h2 := by simpa using h
  exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup (hi := h1) (hj := h2)).mp heq)

/-- No Phase-2 step allocates an item from Phase 1. -/
theorem step_ne_init (T : GreedyTrace P J f τ k) (t : Fin T.steps.length) (p : P) :
    T.steps[t.1].1 ≠ T.init p := by
  intro heq
  apply T.step_fresh t
  rw [heq]
  exact allocatedAt_mono T.init T.steps (Nat.zero_le t.1) (by simp)

/-- The bundle of player `p` immediately before item `j ∈ T.toAllocation.bundle p` is allocated:
`∅` for `j = T.init p`, and `bundleAt T.init T.steps t p` for the unique step `t` with
`T.steps[t] = (j, p)`. -/
noncomputable def beforeBundle (T : GreedyTrace P J f τ k) (p : P) (j : J) : Finset J := by
  classical
  exact if h : ∃ t : Fin T.steps.length, T.steps[t.1] = (j, p) then
    bundleAt T.init T.steps h.choose.1 p
  else ∅

theorem beforeBundle_init (T : GreedyTrace P J f τ k) (p : P) :
    T.beforeBundle p (T.init p) = ∅ := by
  classical
  unfold beforeBundle
  have hnot : ¬ ∃ t : Fin T.steps.length, T.steps[t.1] = (T.init p, p) := by
    rintro ⟨t, ht⟩
    exact T.step_ne_init t p (congrArg Prod.fst ht)
  exact dite_eq_right_iff.mpr fun h ↦ absurd h hnot

theorem beforeBundle_step (T : GreedyTrace P J f τ k) (t : Fin T.steps.length) :
    T.beforeBundle T.steps[t.1].2 T.steps[t.1].1 = bundleAt T.init T.steps t.1 T.steps[t.1].2 := by
  classical
  unfold beforeBundle
  have hex : ∃ s : Fin T.steps.length, T.steps[s.1] = (T.steps[t.1].1, T.steps[t.1].2) :=
    ⟨t, by cases T.steps[t.1]; rfl⟩
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  have huniq : hex.choose = t := T.step_index_unique (congrArg Prod.fst hex.choose_spec)
  rw [huniq]

/-- Telescoping sum of marginal gains of all items allocated to player `p` up to step `t`
equals `f (bundleAt T.init T.steps t p)` when `f ∅ = 0`. -/
theorem sum_marginalGain_bundleAt (T : GreedyTrace P J f τ k) (h0 : f ∅ = 0) (p : P) :
    ∀ t ≤ T.steps.length,
      ∑ j ∈ bundleAt T.init T.steps t p, marginalGain f (T.beforeBundle p j) j =
        f (bundleAt T.init T.steps t p) := by
  intro t
  induction t with
  | zero =>
    intro _
    simp [bundleAt_zero, T.beforeBundle_init, marginalGain_empty_of_map_empty h0]
  | succ t ih =>
    intro ht
    have hlt : t < T.steps.length := Nat.lt_of_succ_le ht
    rw [bundleAt_succ T.init T.steps t hlt p]
    by_cases hp : T.steps[t].2 = p
    · rw [ite_eq_left hp]
      have hnotmem : T.steps[t].1 ∉ bundleAt T.init T.steps t p := fun hmem ↦
        T.step_fresh ⟨t, hlt⟩ ((mem_allocatedAt_iff T.init T.steps t _).mpr ⟨p, hmem⟩)
      rw [Finset.sum_insert hnotmem, ih (Nat.le_of_lt hlt)]
      have hbef : T.beforeBundle p T.steps[t].1 = bundleAt T.init T.steps t p := by
        have h := T.beforeBundle_step ⟨t, hlt⟩
        simpa [hp] using h
      rw [hbef, marginalGain]
      ring
    · rw [ite_eq_right hp]
      exact ih (Nat.le_of_lt hlt)

/-- Telescoping identity over the final bundle of player `p`:
`∑ j ∈ A_p, Δ_f(j | A_p^{(j)}) = f (A_p)`. -/
theorem sum_marginalGain_beforeBundle (T : GreedyTrace P J f τ k) (h0 : f ∅ = 0) (p : P) :
    ∑ j ∈ T.toAllocation.bundle p, marginalGain f (T.beforeBundle p j) j =
      f (T.toAllocation.bundle p) :=
  T.sum_marginalGain_bundleAt h0 p T.steps.length le_rfl

/-- The marginal gain of every item `j ∈ A_p` wrt `A_q` (when `f (A_q) < τ`) is at most its
greedy marginal gain `Δ_f(j | A_p^{(j)})`. -/
theorem marginalGain_le_beforeBundle (T : GreedyTrace P J f τ k) (hf : IsSubmodular f)
    (hmono : Monotone f) {q p : P} (hq : f (T.toAllocation.bundle q) < τ)
    {j : J} (hj : j ∈ T.toAllocation.bundle p) :
    marginalGain f (T.toAllocation.bundle q) j ≤ marginalGain f (T.beforeBundle p j) j := by
  rcases T.mem_bundle_iff.mp hj with rfl | ⟨t, ht⟩
  · rw [T.beforeBundle_init]
    exact hf.marginalGain_le_of_monotone hmono _ (Finset.empty_subset _)
  · have hj_eq : T.steps[t.1].1 = j := congrArg Prod.fst ht
    have hp_eq : T.steps[t.1].2 = p := congrArg Prod.snd ht
    have hbef : T.beforeBundle p j = bundleAt T.init T.steps t.1 p := by
      have h := T.beforeBundle_step t
      rwa [hj_eq, hp_eq] at h
    rw [hbef]
    have hsub_q : bundleAt T.init T.steps t.1 q ⊆ T.toAllocation.bundle q :=
      bundleAt_mono T.init T.steps (Nat.le_of_lt t.2) q
    have hq_elig : f (bundleAt T.init T.steps t.1 q) < τ :=
      lt_of_le_of_lt (hmono hsub_q) hq
    have h1 : marginalGain f (T.toAllocation.bundle q) j ≤
        marginalGain f (bundleAt T.init T.steps t.1 q) j :=
      hf.marginalGain_le_of_monotone hmono j hsub_q
    have h2 : marginalGain f (bundleAt T.init T.steps t.1 q) j ≤
        marginalGain f (bundleAt T.init T.steps t.1 p) j := by
      have hmax := T.step_max t j q (hj_eq ▸ T.step_fresh t) hq_elig
      rwa [hj_eq, hp_eq] at hmax
    exact h1.trans h2

/-- Core inequality (`eq:delta-smaller-p`, `main.tex:330-334`):
if `f (A_q) < τ`, then for every player `p`, `∑ j ∈ A_p, Δ_f(j | A_q) ≤ f (A_p)`. -/
theorem sum_marginalGain_bundle_le (T : GreedyTrace P J f τ k) (hf : IsSubmodular f)
    (hmono : Monotone f) (h0 : f ∅ = 0) {q : P} (hq : f (T.toAllocation.bundle q) < τ) (p : P) :
    ∑ j ∈ T.toAllocation.bundle p, marginalGain f (T.toAllocation.bundle q) j ≤
      f (T.toAllocation.bundle p) := by
  calc ∑ j ∈ T.toAllocation.bundle p, marginalGain f (T.toAllocation.bundle q) j
      ≤ ∑ j ∈ T.toAllocation.bundle p, marginalGain f (T.beforeBundle p j) j :=
        Finset.sum_le_sum fun j hj ↦ T.marginalGain_le_beforeBundle hf hmono hq hj
    _ = f (T.toAllocation.bundle p) := T.sum_marginalGain_beforeBundle h0 p

/-! ### Lemmas 3.2, 3.3, 3.4 and Global-Cardinality Remark -/

/-- Lemma 3.2 (`lem:help-max-sum-greedy`, `main.tex:321-341`):
for an unconstrained greedy run (`k = Fintype.card J`) with `f (A_q) < τ`,
`∑ j ∈ A*.allocated, Δ_f(j | A_q) ≤ ∑ p ∈ univ.erase q, f (A_p)`. -/
theorem lem_help_max_sum_greedy [Fintype J] (T : GreedyTrace P J f τ (Fintype.card J))
    (hf : IsSubmodular f) (hmono : Monotone f) (h0 : f ∅ = 0) {q : P}
    (hq : f (T.toAllocation.bundle q) < τ) (Astar : PartialAllocation P J) :
    ∑ j ∈ Astar.allocated, marginalGain f (T.toAllocation.bundle q) j ≤
      ∑ p ∈ Finset.univ.erase q, f (T.toAllocation.bundle p) := by
  have hcomp : T.toAllocation.IsComplete := T.isComplete_of_lt hq
  have hsub : Astar.allocated ⊆ T.toAllocation.allocated := by
    rw [PartialAllocation.isComplete_iff_allocated_eq_univ.mp hcomp]
    exact Finset.subset_univ _
  have hnonneg : ∀ j : J, 0 ≤ marginalGain f (T.toAllocation.bundle q) j := fun j ↦
    marginalGain_nonneg_of_monotone hmono _ j
  have hq_zero : ∑ j ∈ T.toAllocation.bundle q, marginalGain f (T.toAllocation.bundle q) j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ marginalGain_of_mem hj
  calc ∑ j ∈ Astar.allocated, marginalGain f (T.toAllocation.bundle q) j
      ≤ ∑ j ∈ T.toAllocation.allocated, marginalGain f (T.toAllocation.bundle q) j :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ hnonneg j
    _ = ∑ p : P, ∑ j ∈ T.toAllocation.bundle p, marginalGain f (T.toAllocation.bundle q) j :=
        T.toAllocation.sum_allocated _
    _ = ∑ p ∈ Finset.univ.erase q,
          ∑ j ∈ T.toAllocation.bundle p, marginalGain f (T.toAllocation.bundle q) j := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q), hq_zero, zero_add]
    _ ≤ ∑ p ∈ Finset.univ.erase q, f (T.toAllocation.bundle p) :=
        Finset.sum_le_sum fun p _ ↦ T.sum_marginalGain_bundle_le hf hmono h0 hq p

/-- Remark 3.5 (`eq:card-1`, `main.tex:369-391`), sharp form: under a global cardinality budget `k`,
the bijection `b : A*.allocated → A.allocated` fixing `A*.allocated ∩ A.allocated` yields
`∑ j ∈ A*.allocated, Δ_f(j | A_q) ≤ ∑ p : P, f (A_p)`. -/
theorem lem_help_max_sum_greedy_card [Fintype J] (T : GreedyTrace P J f τ k)
    (hf : IsSubmodular f) (hmono : Monotone f) (h0 : f ∅ = 0) (hkJ : k ≤ Fintype.card J)
    {q : P} (hq : f (T.toAllocation.bundle q) < τ) {Astar : PartialAllocation P J}
    (hAstar_card : Astar.allocated.card = k) :
    ∑ j ∈ Astar.allocated, marginalGain f (T.toAllocation.bundle q) j ≤
      ∑ p : P, f (T.toAllocation.bundle p) := by
  have hTcard : T.toAllocation.allocated.card = k := T.card_allocated_eq_of_lt hkJ hq
  let S := Astar.allocated
  let U := T.toAllocation.allocated
  have hScard : S.card = k := hAstar_card
  have hUcard : U.card = k := hTcard
  have hdiff_card : (S \ U).card = (U \ S).card := by
    have h1 : (S \ U).card + (S ∩ U).card = S.card := Finset.card_sdiff_add_card_inter S U
    have h2 : (U \ S).card + (U ∩ S).card = U.card := Finset.card_sdiff_add_card_inter U S
    rw [Finset.inter_comm U S] at h2
    omega
  have hcoe_card : Fintype.card {x // x ∈ S \ U} = Fintype.card {x // x ∈ U \ S} := by
    rw [Fintype.card_coe, Fintype.card_coe]
    exact hdiff_card
  obtain ⟨eDiff⟩ := Fintype.card_eq.mp hcoe_card
  let b : J → J := fun j ↦ if h : j ∈ S \ U then (eDiff ⟨j, h⟩).1 else j
  have hb_of_mem : ∀ {j : J} (h : j ∈ S \ U), b j = (eDiff ⟨j, h⟩).1 := fun h ↦
    dite_eq_left_of_eq_true (eq_true h)
  have hb_of_notMem : ∀ {j : J} (h : j ∉ S \ U), b j = j := fun h ↦
    dite_eq_right_of_eq_false (eq_false h)
  have hb_maps : ∀ j ∈ S, b j ∈ U := by
    intro j hjS
    by_cases hjU : j ∈ U
    · have hnot : j ∉ S \ U := fun h ↦ (Finset.mem_sdiff.mp h).2 hjU
      rw [hb_of_notMem hnot]
      exact hjU
    · have hmem : j ∈ S \ U := Finset.mem_sdiff.mpr ⟨hjS, hjU⟩
      rw [hb_of_mem hmem]
      exact (Finset.mem_sdiff.mp (eDiff ⟨j, hmem⟩).2).1
  have hb_inj : Set.InjOn b S := by
    intro j₁ hj₁ j₂ hj₂ heq
    by_cases h1 : j₁ ∈ S \ U <;> by_cases h2 : j₂ ∈ S \ U
    · rw [hb_of_mem h1, hb_of_mem h2] at heq
      have hsub : (⟨j₁, h1⟩ : {x // x ∈ S \ U}) = ⟨j₂, h2⟩ :=
        eDiff.injective (Subtype.ext heq)
      exact congrArg Subtype.val hsub
    · rw [hb_of_mem h1, hb_of_notMem h2] at heq
      have hnotS : (eDiff ⟨j₁, h1⟩).1 ∉ S := (Finset.mem_sdiff.mp (eDiff ⟨j₁, h1⟩).2).2
      exact absurd (heq ▸ hj₂) hnotS
    · rw [hb_of_notMem h1, hb_of_mem h2] at heq
      have hnotS : (eDiff ⟨j₂, h2⟩).1 ∉ S := (Finset.mem_sdiff.mp (eDiff ⟨j₂, h2⟩).2).2
      exact absurd (heq.symm ▸ hj₁) hnotS
    · rw [hb_of_notMem h1, hb_of_notMem h2] at heq
      exact heq
  have hb_surj : Finset.image b S = U := by
    refine Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr hb_maps) ?_
    rw [Finset.card_image_of_injOn hb_inj]
    omega
  let gGain : J → ℝ := fun x ↦
    ∑ p : P, if x ∈ T.toAllocation.bundle p then marginalGain f (T.beforeBundle p x) x else 0
  have hgGain_eq : ∀ (p : P) (x : J), x ∈ T.toAllocation.bundle p →
      gGain x = marginalGain f (T.beforeBundle p x) x := by
    intro p x hxp
    unfold gGain
    rw [Finset.sum_eq_single p]
    · rw [ite_eq_left hxp]
    · intro r _ hrp
      have hnot : x ∉ T.toAllocation.bundle r := fun hxr ↦
        hrp (T.toAllocation.eq_of_mem_bundle hxr hxp)
      rw [ite_eq_right hnot]
    · intro hnot
      exact absurd (Finset.mem_univ p) hnot
  have hpoint : ∀ j ∈ S, marginalGain f (T.toAllocation.bundle q) j ≤ gGain (b j) := by
    intro j hjS
    have hbjU : b j ∈ U := hb_maps j hjS
    obtain ⟨p, hp⟩ := PartialAllocation.mem_allocated.mp hbjU
    rw [hgGain_eq p (b j) hp]
    by_cases hjU : j ∈ U
    · have hnot : j ∉ S \ U := fun h ↦ (Finset.mem_sdiff.mp h).2 hjU
      have hbj_eq : b j = j := hb_of_notMem hnot
      rw [hbj_eq]
      exact T.marginalGain_le_beforeBundle hf hmono hq (hbj_eq ▸ hp)
    · have hj_not_alloc : j ∉ allocatedAt T.init T.steps T.steps.length := by
        rwa [← T.toAllocation_allocated]
      rcases T.mem_bundle_iff.mp hp with hinit | ⟨t, ht⟩
      · rw [hinit, T.beforeBundle_init, marginalGain_empty_of_map_empty h0]
        have hj_not_init : j ∉ Finset.univ.image T.init := fun hmem ↦
          hj_not_alloc (allocatedAt_mono T.init T.steps (Nat.zero_le _) (by simpa using hmem))
        exact (hf.marginalGain_le_of_monotone hmono j (Finset.empty_subset _)).trans
          (by rw [marginalGain_empty_of_map_empty h0]; exact T.init_top p j hj_not_init)
      · have hj_eq : T.steps[t.1].1 = b j := congrArg Prod.fst ht
        have hp_eq : T.steps[t.1].2 = p := congrArg Prod.snd ht
        have hbef : T.beforeBundle p (b j) = bundleAt T.init T.steps t.1 p := by
          have h := T.beforeBundle_step t
          rwa [hj_eq, hp_eq] at h
        rw [hbef]
        have hj_not_at : j ∉ allocatedAt T.init T.steps t.1 := fun hmem ↦
          hj_not_alloc (allocatedAt_mono T.init T.steps (Nat.le_of_lt t.2) hmem)
        have hsub_q : bundleAt T.init T.steps t.1 q ⊆ T.toAllocation.bundle q :=
          bundleAt_mono T.init T.steps (Nat.le_of_lt t.2) q
        have hq_elig : f (bundleAt T.init T.steps t.1 q) < τ :=
          lt_of_le_of_lt (hmono hsub_q) hq
        have h1 : marginalGain f (T.toAllocation.bundle q) j ≤
            marginalGain f (bundleAt T.init T.steps t.1 q) j :=
          hf.marginalGain_le_of_monotone hmono j hsub_q
        have h2 : marginalGain f (bundleAt T.init T.steps t.1 q) j ≤
            marginalGain f (bundleAt T.init T.steps t.1 p) (b j) := by
          have hmax := T.step_max t j q hj_not_at hq_elig
          rwa [hj_eq, hp_eq] at hmax
        exact h1.trans h2
  calc ∑ j ∈ S, marginalGain f (T.toAllocation.bundle q) j
      ≤ ∑ j ∈ S, gGain (b j) := Finset.sum_le_sum hpoint
    _ = ∑ x ∈ Finset.image b S, gGain x := (Finset.sum_image hb_inj).symm
    _ = ∑ x ∈ U, gGain x := by rw [hb_surj]
    _ = ∑ p : P, ∑ x ∈ T.toAllocation.bundle p, gGain x := T.toAllocation.sum_allocated gGain
    _ = ∑ p : P, ∑ x ∈ T.toAllocation.bundle p, marginalGain f (T.beforeBundle p x) x := by
        refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun x hx ↦ hgGain_eq p x hx
    _ = ∑ p : P, f (T.toAllocation.bundle p) := by
        refine Finset.sum_congr rfl fun p _ ↦ T.sum_marginalGain_beforeBundle h0 p

/-- Lemma 3.3 (`lem:help2-max-sum-greedy`, `main.tex:343-350`), strict form:
if every item has `f {j} < τ` and `0 < τ`, then every player ends with `f (A_p) < 2 * τ`. -/
theorem val_bundle_lt_two_mul (T : GreedyTrace P J f τ k) (hf : IsSubmodular f)
    (hmono : Monotone f) (h0 : f ∅ = 0) (hsmall : ∀ j : J, f {j} < τ) (hτ : 0 < τ) (p : P) :
    f (T.toAllocation.bundle p) < 2 * τ := by
  suffices h : ∀ t ≤ T.steps.length, f (bundleAt T.init T.steps t p) < 2 * τ from
    h T.steps.length le_rfl
  intro t
  induction t with
  | zero =>
    intro _
    rw [bundleAt_zero]
    linarith [hsmall (T.init p)]
  | succ t ih =>
    intro ht
    have hlt : t < T.steps.length := Nat.lt_of_succ_le ht
    rw [bundleAt_succ T.init T.steps t hlt p]
    by_cases hp : T.steps[t].2 = p
    · rw [ite_eq_left hp]
      have helig : f (bundleAt T.init T.steps t p) < τ := hp ▸ T.step_elig ⟨t, hlt⟩
      have hmarg :
          marginalGain f (bundleAt T.init T.steps t p) T.steps[t].1 ≤ f {T.steps[t].1} := by
        calc marginalGain f (bundleAt T.init T.steps t p) T.steps[t].1
            ≤ marginalGain f ∅ T.steps[t].1 :=
              hf.marginalGain_le_of_monotone hmono _ (Finset.empty_subset _)
          _ = f {T.steps[t].1} := marginalGain_empty_of_map_empty h0 _
      have hsm : f {T.steps[t].1} < τ := hsmall T.steps[t].1
      have hEq : f (insert T.steps[t].1 (bundleAt T.init T.steps t p)) =
          f (bundleAt T.init T.steps t p) +
            marginalGain f (bundleAt T.init T.steps t p) T.steps[t].1 := by
        unfold marginalGain
        ring
      linarith
    · rw [ite_eq_right hp]
      exact ih (Nat.le_of_lt hlt)

/-- Lemma 3.3 (`lem:help2-max-sum-greedy`, `main.tex:343-350`):
for all players `p`, `f (A_p) ≤ 2 * τ` whenever `∀ j, f {j} < τ` and `0 ≤ τ`. -/
theorem lem_help2_max_sum_greedy (T : GreedyTrace P J f τ k) (hf : IsSubmodular f)
    (hmono : Monotone f) (h0 : f ∅ = 0) (hsmall : ∀ j : J, f {j} < τ) (hτ : 0 ≤ τ) (p : P) :
    f (T.toAllocation.bundle p) ≤ 2 * τ := by
  rcases hτ.eq_or_lt with hzero | hpos
  · exfalso
    have h1 : 0 ≤ f {T.init p} := h0 ▸ hmono (Finset.empty_subset _)
    have h2 : f {T.init p} < 0 := hzero ▸ hsmall (T.init p)
    linarith
  · exact (T.val_bundle_lt_two_mul hf hmono h0 hsmall hpos p).le

/-- If `0 < A*.fMin f`, then every initial item `T.init p` has strictly positive singleton value,
hence `0 < f (T.toAllocation.bundle p)`. -/
theorem val_bundle_pos_of_opt_pos [Nonempty P] (T : GreedyTrace P J f τ k) (hf : IsSubmodular f)
    (hmono : Monotone f) (h0 : f ∅ = 0) {Astar : PartialAllocation P J}
    (hopt : 0 < Astar.fMin f) (p : P) :
    0 < f (T.toAllocation.bundle p) := by
  have hex : ∀ r : P, ∃ j ∈ Astar.bundle r, 0 < f {j} := by
    intro r
    have hr : 0 < f (Astar.bundle r) := lt_of_lt_of_le hopt (Astar.fMin_le f r)
    by_contra hno
    push Not at hno
    have hsum : f (Astar.bundle r) ≤ 0 :=
      (val_le_sum_singleton hf h0 _).trans (Finset.sum_nonpos fun j hj ↦ hno j hj)
    linarith
  choose pick hpick_mem hpick_pos using hex
  have hpick_inj : Function.Injective pick := fun r₁ r₂ heq ↦
    Astar.eq_of_mem_bundle (hpick_mem r₁) (heq ▸ hpick_mem r₂)
  have hinit_pos : 0 < f {T.init p} := by
    by_cases hsub : Finset.univ.image pick ⊆ Finset.univ.image T.init
    · have hcard : (Finset.univ.image pick).card = (Finset.univ.image T.init).card := by
        rw [Finset.card_image_of_injective _ hpick_inj,
          Finset.card_image_of_injective _ T.init.injective]
      have heq : Finset.univ.image pick = Finset.univ.image T.init :=
        Finset.eq_of_subset_of_card_le hsub hcard.ge
      have hmem : T.init p ∈ Finset.univ.image pick := by
        rw [heq]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ p)
      obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hmem
      exact hr ▸ hpick_pos r
    · obtain ⟨j, hj_pick, hj_not⟩ := Finset.not_subset.mp hsub
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hj_pick
      exact lt_of_lt_of_le (hpick_pos r) (T.init_top p (pick r) hj_not)
  exact lt_of_lt_of_le hinit_pos (hmono (Finset.singleton_subset_iff.mpr (T.init_mem_bundle p)))

/-- Lemma 3.4 (`lem:1-3-approx`, `main.tex:352-365`):
for an unconstrained greedy trace with `f (A_q) < τ` and `0 < A*.fMin f`,
`A*.fMin f < f (A_q) + (1 / |P|) * ∑ p, f (A_p)`. -/
theorem lem_1_3_approx [Nonempty P] [Fintype J] (T : GreedyTrace P J f τ (Fintype.card J))
    (hf : IsSubmodular f) (hmono : Monotone f) (h0 : f ∅ = 0) {q : P}
    (hq : f (T.toAllocation.bundle q) < τ) {Astar : PartialAllocation P J}
    (hopt : 0 < Astar.fMin f) :
    Astar.fMin f <
      f (T.toAllocation.bundle q) +
        (∑ p : P, f (T.toAllocation.bundle p)) / (Fintype.card P : ℝ) := by
  have hm_pos : (0 : ℝ) < Fintype.card P := Nat.cast_pos.mpr Fintype.card_pos
  have h1 : (Fintype.card P : ℝ) * Astar.fMin f ≤
      (Fintype.card P : ℝ) * f (T.toAllocation.bundle q) +
        ∑ j ∈ Astar.allocated, marginalGain f (T.toAllocation.bundle q) j := by
    rw [Astar.sum_allocated]
    have hterm : ∀ p : P, Astar.fMin f ≤ f (T.toAllocation.bundle q) +
        ∑ j ∈ Astar.bundle p, marginalGain f (T.toAllocation.bundle q) j := fun p ↦ by
      have hmin : Astar.fMin f ≤ f (Astar.bundle p) := Astar.fMin_le f p
      have hsub := val_sub_le_sum_marginalGain hf hmono (Astar.bundle p) (T.toAllocation.bundle q)
      linarith
    calc (Fintype.card P : ℝ) * Astar.fMin f = ∑ _p : P, Astar.fMin f := by simp
      _ ≤ ∑ p : P, (f (T.toAllocation.bundle q) +
            ∑ j ∈ Astar.bundle p, marginalGain f (T.toAllocation.bundle q) j) :=
          Finset.sum_le_sum fun p _ ↦ hterm p
      _ = (Fintype.card P : ℝ) * f (T.toAllocation.bundle q) +
            ∑ p : P, ∑ j ∈ Astar.bundle p, marginalGain f (T.toAllocation.bundle q) j := by
          rw [Finset.sum_add_distrib]
          simp
  have h2 := T.lem_help_max_sum_greedy hf hmono h0 hq Astar
  have hq_pos : 0 < f (T.toAllocation.bundle q) := T.val_bundle_pos_of_opt_pos hf hmono h0 hopt q
  have hsum_strict : ∑ p ∈ Finset.univ.erase q, f (T.toAllocation.bundle p) <
      ∑ p : P, f (T.toAllocation.bundle p) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q)]
    linarith
  have hcomb : (Fintype.card P : ℝ) * Astar.fMin f <
      (Fintype.card P : ℝ) * f (T.toAllocation.bundle q) +
        ∑ p : P, f (T.toAllocation.bundle p) := by
    linarith
  rw [← mul_lt_mul_iff_right₀ hm_pos]
  calc (Fintype.card P : ℝ) * Astar.fMin f
      < (Fintype.card P : ℝ) * f (T.toAllocation.bundle q) +
          ∑ p : P, f (T.toAllocation.bundle p) := hcomb
    _ = (Fintype.card P : ℝ) * (f (T.toAllocation.bundle q) +
          (∑ p : P, f (T.toAllocation.bundle p)) / (Fintype.card P : ℝ)) := by
        field_simp

/-- Cardinality-constrained analogue of Lemma 3.4: for a `k`-budget greedy trace with
`f (A_q) < τ` and `A*.allocated.card = k ≤ |J|`,
`A*.fMin f ≤ f (A_q) + (1 / |P|) * ∑ p, f (A_p)`. -/
theorem lem_1_3_approx_card [Nonempty P] [Fintype J] (T : GreedyTrace P J f τ k)
    (hf : IsSubmodular f) (hmono : Monotone f) (h0 : f ∅ = 0) (hkJ : k ≤ Fintype.card J)
    {q : P} (hq : f (T.toAllocation.bundle q) < τ) {Astar : PartialAllocation P J}
    (hAstar_card : Astar.allocated.card = k) :
    Astar.fMin f ≤
      f (T.toAllocation.bundle q) +
        (∑ p : P, f (T.toAllocation.bundle p)) / (Fintype.card P : ℝ) := by
  have hm_pos : (0 : ℝ) < Fintype.card P := Nat.cast_pos.mpr Fintype.card_pos
  have h1 : (Fintype.card P : ℝ) * Astar.fMin f ≤
      (Fintype.card P : ℝ) * f (T.toAllocation.bundle q) +
        ∑ j ∈ Astar.allocated, marginalGain f (T.toAllocation.bundle q) j := by
    rw [Astar.sum_allocated]
    have hterm : ∀ p : P, Astar.fMin f ≤ f (T.toAllocation.bundle q) +
        ∑ j ∈ Astar.bundle p, marginalGain f (T.toAllocation.bundle q) j := fun p ↦ by
      have hmin : Astar.fMin f ≤ f (Astar.bundle p) := Astar.fMin_le f p
      have hsub := val_sub_le_sum_marginalGain hf hmono (Astar.bundle p) (T.toAllocation.bundle q)
      linarith
    calc (Fintype.card P : ℝ) * Astar.fMin f = ∑ _p : P, Astar.fMin f := by simp
      _ ≤ ∑ p : P, (f (T.toAllocation.bundle q) +
            ∑ j ∈ Astar.bundle p, marginalGain f (T.toAllocation.bundle q) j) :=
          Finset.sum_le_sum fun p _ ↦ hterm p
      _ = (Fintype.card P : ℝ) * f (T.toAllocation.bundle q) +
            ∑ p : P, ∑ j ∈ Astar.bundle p, marginalGain f (T.toAllocation.bundle q) j := by
          rw [Finset.sum_add_distrib]
          simp
  have h2 := T.lem_help_max_sum_greedy_card hf hmono h0 hkJ hq hAstar_card
  have hcomb : (Fintype.card P : ℝ) * Astar.fMin f ≤
      (Fintype.card P : ℝ) * f (T.toAllocation.bundle q) +
        ∑ p : P, f (T.toAllocation.bundle p) := by
    linarith
  rw [← mul_le_mul_iff_right₀ hm_pos]
  calc (Fintype.card P : ℝ) * Astar.fMin f
      ≤ (Fintype.card P : ℝ) * f (T.toAllocation.bundle q) +
          ∑ p : P, f (T.toAllocation.bundle p) := hcomb
    _ = (Fintype.card P : ℝ) * (f (T.toAllocation.bundle q) +
          (∑ p : P, f (T.toAllocation.bundle p)) / (Fintype.card P : ℝ)) := by
        field_simp

/-! ### Per-Player Allocation Order and Monotone Margins (for Section 3.1) -/

/-- The Phase-2 step indices assigned to player `p`, in chronological order. -/
def playerStepIndices (T : GreedyTrace P J f τ k) (p : P) : List (Fin T.steps.length) :=
  (List.finRange T.steps.length).filter fun t ↦ T.steps[t.1].2 = p

/-- Every element of `T.playerStepIndices p` has `T.steps[t.1].2 = p`. -/
theorem mem_playerStepIndices_iff (T : GreedyTrace P J f τ k) {p : P} {t : Fin T.steps.length} :
    t ∈ T.playerStepIndices p ↔ T.steps[t.1].2 = p := by
  simp [playerStepIndices]

/-- `playerStepIndices T p` is strictly sorted (in chronological order). -/
theorem playerStepIndices_pairwise_lt (T : GreedyTrace P J f τ k) (p : P) :
    (T.playerStepIndices p).Pairwise (· < ·) := by
  unfold playerStepIndices
  exact (List.pairwise_lt_finRange T.steps.length).filter _

/-- For any two Phase-2 steps `t₁ < t₂` assigned to player `p`, the greedy marginal gain of
step `t₂` is at most that of step `t₁`. -/
theorem step_margin_antitone (T : GreedyTrace P J f τ k) (hf : IsSubmodular f)
    (hmono : Monotone f) {t₁ t₂ : Fin T.steps.length} (hlt : t₁ < t₂)
    (hp : T.steps[t₁.1].2 = T.steps[t₂.1].2) :
    marginalGain f (bundleAt T.init T.steps t₂.1 T.steps[t₂.1].2) T.steps[t₂.1].1 ≤
      marginalGain f (bundleAt T.init T.steps t₁.1 T.steps[t₁.1].2) T.steps[t₁.1].1 := by
  have hsub : bundleAt T.init T.steps t₁.1 T.steps[t₂.1].2 ⊆
      bundleAt T.init T.steps t₂.1 T.steps[t₂.1].2 :=
    bundleAt_mono T.init T.steps (Nat.le_of_lt hlt) _
  have hfresh1 : T.steps[t₂.1].1 ∉ allocatedAt T.init T.steps t₁.1 := fun hmem ↦
    T.step_fresh t₂ (allocatedAt_mono T.init T.steps (Nat.le_of_lt hlt) hmem)
  have h1 : marginalGain f (bundleAt T.init T.steps t₂.1 T.steps[t₂.1].2) T.steps[t₂.1].1 ≤
      marginalGain f (bundleAt T.init T.steps t₁.1 T.steps[t₂.1].2) T.steps[t₂.1].1 :=
    hf.marginalGain_le_of_monotone hmono _ hsub
  have h2 := T.step_max t₁ T.steps[t₂.1].1 T.steps[t₂.1].2 hfresh1 (hp ▸ T.step_elig t₁)
  exact h1.trans h2

/-- Every Phase-1 item `T.init p` has singleton value at least the marginal gain of any Phase-2
item `T.steps[t]` (`main.tex:407`). -/
theorem init_val_ge_step_margin (T : GreedyTrace P J f τ k) (hf : IsSubmodular f)
    (hmono : Monotone f) (h0 : f ∅ = 0) (p : P) (t : Fin T.steps.length) :
    marginalGain f (bundleAt T.init T.steps t.1 T.steps[t.1].2) T.steps[t.1].1 ≤ f {T.init p} := by
  have hnot_init : T.steps[t.1].1 ∉ Finset.univ.image T.init := fun hmem ↦
    T.step_fresh t (allocatedAt_mono T.init T.steps (Nat.zero_le t.1) (by simpa using hmem))
  calc marginalGain f (bundleAt T.init T.steps t.1 T.steps[t.1].2) T.steps[t.1].1
      ≤ marginalGain f ∅ T.steps[t.1].1 :=
        hf.marginalGain_le_of_monotone hmono _ (Finset.empty_subset _)
    _ = f {T.steps[t.1].1} := marginalGain_empty_of_map_empty h0 _
    _ ≤ f {T.init p} := T.init_top p _ hnot_init

/-- If `T.playerStepIndices p` is nonempty with last step `tLast`, then
`bundleAt T.init T.steps tLast.1 p = (T.toAllocation.bundle p).erase T.steps[tLast.1].1`. -/
theorem bundleAt_last_step_eq_erase (T : GreedyTrace P J f τ k) {p : P}
    {tLast : Fin T.steps.length} (htLast : T.steps[tLast.1].2 = p)
    (hmax : ∀ t : Fin T.steps.length, T.steps[t.1].2 = p → t ≤ tLast) :
    bundleAt T.init T.steps tLast.1 p = (T.toAllocation.bundle p).erase T.steps[tLast.1].1 := by
  ext j
  simp only [Finset.mem_erase, T.mem_bundle_iff]
  constructor
  · intro hj
    refine ⟨?_, ?_⟩
    · intro heq
      subst heq
      exact T.step_fresh tLast ((mem_allocatedAt_iff T.init T.steps tLast.1 _).mpr ⟨p, hj⟩)
    · exact T.mem_bundle_iff.mp (bundleAt_mono T.init T.steps (Nat.le_of_lt tLast.2) p hj)
  · rintro ⟨hne, rfl | ⟨t, ht⟩⟩
    · simp [bundleAt]
    · have htp : T.steps[t.1].2 = p := congrArg Prod.snd ht
      have hle : t ≤ tLast := hmax t htp
      have hlt : t < tLast := lt_of_le_of_ne hle fun heq ↦ by
        subst heq
        exact hne (congrArg Prod.fst ht).symm
      have hmem_succ : j ∈ bundleAt T.init T.steps (t.1 + 1) p := by
        rw [bundleAt_succ T.init T.steps t.1 t.2 p]
        simp [htp, congrArg Prod.fst ht]
      exact bundleAt_mono T.init T.steps (Nat.succ_le_of_lt hlt) p hmem_succ

/-- If `p` receives at least two items, then `p` has a last Phase-2 step `tLast`. -/
theorem exists_last_step_of_card_ge_two (T : GreedyTrace P J f τ k) {p : P}
    (hcard : 2 ≤ (T.toAllocation.bundle p).card) :
    ∃ tLast : Fin T.steps.length,
      T.steps[tLast.1].2 = p ∧
      (∀ t : Fin T.steps.length, T.steps[t.1].2 = p → t ≤ tLast) := by
  have hne : (Finset.univ.filter fun t : Fin T.steps.length ↦ T.steps[t.1].2 = p).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hsub : T.toAllocation.bundle p ⊆ {T.init p} := by
      intro j hj
      rcases T.mem_bundle_iff.mp hj with rfl | ⟨t, ht⟩
      · exact Finset.mem_singleton_self _
      · have hmem : t ∈ Finset.univ.filter fun s : Fin T.steps.length ↦ T.steps[s.1].2 = p :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ t, congrArg Prod.snd ht⟩
        rw [hempty] at hmem
        exact absurd hmem (Finset.notMem_empty _)
    have hle : (T.toAllocation.bundle p).card ≤ ({T.init p} : Finset J).card :=
      Finset.card_le_card hsub
    rw [Finset.card_singleton] at hle
    omega
  let tLast := (Finset.univ.filter fun t : Fin T.steps.length ↦ T.steps[t.1].2 = p).max' hne
  refine ⟨tLast, (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2, fun t ht ↦ ?_⟩
  exact Finset.le_max' _ t (Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩)

end GreedyTrace

/-! ### Constructive Existence of Greedy Traces (Algorithm 1) -/

section GreedyExistence

private theorem exists_top_init {P J : Type*} [Fintype P] [Fintype J] [DecidableEq J]
    (f : Finset J → ℝ) (hcard : Fintype.card P ≤ Fintype.card J) :
    ∃ init : P ↪ J, ∀ (p : P) (j : J), j ∉ Finset.univ.image init → f {j} ≤ f {init p} := by
  suffices h : ∀ m : ℕ, m ≤ Fintype.card J →
      ∃ S : Finset J, S.card = m ∧ ∀ a ∈ S, ∀ b : J, b ∉ S → f {b} ≤ f {a} by
    obtain ⟨S, hScard, hStop⟩ := h (Fintype.card P) hcard
    have hcard_eq : Fintype.card P = Fintype.card {j : J // j ∈ S} := by
      rw [Fintype.card_coe]
      exact hScard.symm
    obtain ⟨e⟩ := Fintype.card_eq.mp hcard_eq
    let init : P ↪ J := ⟨fun p ↦ (e p).1, fun p₁ p₂ h ↦ e.injective (Subtype.ext h)⟩
    have himg : Finset.univ.image init = S := by
      ext j
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨p, rfl⟩
        exact (e p).2
      · intro hj
        refine ⟨e.symm ⟨j, hj⟩, ?_⟩
        change (e (e.symm ⟨j, hj⟩)).1 = j
        simp
    refine ⟨init, fun p j hj ↦ ?_⟩
    rw [himg] at hj
    exact hStop (init p) (e p).2 j hj
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨∅, rfl, fun a ha ↦ absurd ha (Finset.notMem_empty a)⟩
  | succ m ih =>
    intro hm
    obtain ⟨S, hScard, hStop⟩ := ih (Nat.le_of_succ_le hm)
    have hne : (Finset.univ \ S).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      have hsub : (Finset.univ : Finset J) ⊆ S := Finset.sdiff_eq_empty_iff_subset.mp hempty
      have hle := Finset.card_le_card hsub
      rw [Finset.card_univ, hScard] at hle
      omega
    obtain ⟨jstar, hjstar_mem, hjstar_max⟩ :=
      Finset.exists_max_image (Finset.univ \ S) (fun j ↦ f {j}) hne
    have hjstar_notS : jstar ∉ S := (Finset.mem_sdiff.mp hjstar_mem).2
    refine ⟨insert jstar S, by rw [Finset.card_insert_of_notMem hjstar_notS, hScard], ?_⟩
    intro a ha b hb
    have hb_notS : b ∉ S := fun h ↦ hb (Finset.mem_insert_of_mem h)
    rcases Finset.mem_insert.mp ha with rfl | haS
    · exact hjstar_max b (Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hb_notS⟩)
    · exact hStop a haS b hb_notS

private theorem extend_greedy_steps {P J : Type*} [Fintype P] [DecidableEq P]
    [Finite J] [DecidableEq J] (f : Finset J → ℝ) (τ : ℝ) (k : ℕ)
    (init : P ↪ J) (steps : List (J × P))
    (hfresh : ∀ t : Fin steps.length, steps[t.1].1 ∉ allocatedAt init steps t.1)
    (helig : ∀ t : Fin steps.length, f (bundleAt init steps t.1 steps[t.1].2) < τ)
    (hmax : ∀ (t : Fin steps.length) (j : J) (p : P),
      j ∉ allocatedAt init steps t.1 → f (bundleAt init steps t.1 p) < τ →
      marginalGain f (bundleAt init steps t.1 p) j ≤
        marginalGain f (bundleAt init steps t.1 steps[t.1].2) steps[t.1].1)
    (hcard : Fintype.card P + steps.length ≤ k) :
    ∃ steps' : List (J × P),
      (∀ t : Fin steps'.length, steps'[t.1].1 ∉ allocatedAt init steps' t.1) ∧
      (∀ t : Fin steps'.length, f (bundleAt init steps' t.1 steps'[t.1].2) < τ) ∧
      (∀ (t : Fin steps'.length) (j : J) (p : P),
        j ∉ allocatedAt init steps' t.1 → f (bundleAt init steps' t.1 p) < τ →
        marginalGain f (bundleAt init steps' t.1 p) j ≤
          marginalGain f (bundleAt init steps' t.1 steps'[t.1].2) steps'[t.1].1) ∧
      Fintype.card P + steps'.length ≤ k ∧
      (Fintype.card P + steps'.length = k ∨
        (∀ j : J, j ∈ allocatedAt init steps' steps'.length) ∨
        (∀ p : P, τ ≤ f (bundleAt init steps' steps'.length p))) := by
  have _ : Fintype J := Fintype.ofFinite J
  suffices h : ∀ r : ℕ, ∀ steps : List (J × P),
      k - (Fintype.card P + steps.length) = r →
      (∀ t : Fin steps.length, steps[t.1].1 ∉ allocatedAt init steps t.1) →
      (∀ t : Fin steps.length, f (bundleAt init steps t.1 steps[t.1].2) < τ) →
      (∀ (t : Fin steps.length) (j : J) (p : P),
        j ∉ allocatedAt init steps t.1 → f (bundleAt init steps t.1 p) < τ →
        marginalGain f (bundleAt init steps t.1 p) j ≤
          marginalGain f (bundleAt init steps t.1 steps[t.1].2) steps[t.1].1) →
      Fintype.card P + steps.length ≤ k →
      ∃ steps' : List (J × P),
        (∀ t : Fin steps'.length, steps'[t.1].1 ∉ allocatedAt init steps' t.1) ∧
        (∀ t : Fin steps'.length, f (bundleAt init steps' t.1 steps'[t.1].2) < τ) ∧
        (∀ (t : Fin steps'.length) (j : J) (p : P),
          j ∉ allocatedAt init steps' t.1 → f (bundleAt init steps' t.1 p) < τ →
          marginalGain f (bundleAt init steps' t.1 p) j ≤
            marginalGain f (bundleAt init steps' t.1 steps'[t.1].2) steps'[t.1].1) ∧
        Fintype.card P + steps'.length ≤ k ∧
        (Fintype.card P + steps'.length = k ∨
          (∀ j : J, j ∈ allocatedAt init steps' steps'.length) ∨
          (∀ p : P, τ ≤ f (bundleAt init steps' steps'.length p))) from
    h (k - (Fintype.card P + steps.length)) steps rfl hfresh helig hmax hcard
  intro r
  induction r with
  | zero =>
    intro steps hr hfresh helig hmax hcard
    exact ⟨steps, hfresh, helig, hmax, hcard, Or.inl (by omega)⟩
  | succ r ih =>
    intro steps hr hfresh helig hmax hcard
    by_cases hall : ∀ j : J, j ∈ allocatedAt init steps steps.length
    · exact ⟨steps, hfresh, helig, hmax, hcard, Or.inr (Or.inl hall)⟩
    · by_cases hdone : ∀ p : P, τ ≤ f (bundleAt init steps steps.length p)
      · exact ⟨steps, hfresh, helig, hmax, hcard, Or.inr (Or.inr hdone)⟩
      · push Not at hall hdone
        obtain ⟨j₀, hj₀⟩ := hall
        obtain ⟨p₀, hp₀⟩ := hdone
        let remJ : Finset J := Finset.univ.filter fun j ↦ j ∉ allocatedAt init steps steps.length
        let eligP : Finset P :=
          Finset.univ.filter fun p ↦ f (bundleAt init steps steps.length p) < τ
        have hne : (remJ ×ˢ eligP).Nonempty :=
          ⟨(j₀, p₀), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₀⟩⟩⟩
        obtain ⟨⟨jstar, pstar⟩, hjp_mem, hjp_max⟩ :=
          Finset.exists_max_image (remJ ×ˢ eligP)
            (fun s : J × P ↦ marginalGain f (bundleAt init steps steps.length s.2) s.1) hne
        have hjstar_fresh : jstar ∉ allocatedAt init steps steps.length :=
          (Finset.mem_filter.mp (Finset.mem_product.mp hjp_mem).1).2
        have hpstar_elig : f (bundleAt init steps steps.length pstar) < τ :=
          (Finset.mem_filter.mp (Finset.mem_product.mp hjp_mem).2).2
        let steps1 : List (J × P) := steps ++ [(jstar, pstar)]
        have hlen1 : steps1.length = steps.length + 1 := by simp [steps1]
        have htake_eq : ∀ t ≤ steps.length, steps1.take t = steps.take t := fun t ht ↦ by
          simp [steps1, List.take_append_of_le_length ht]
        have hbundle_eq : ∀ t ≤ steps.length, ∀ p,
            bundleAt init steps1 t p = bundleAt init steps t p := fun t ht p ↦ by
          simp [bundleAt, htake_eq t ht]
        have halloc_eq : ∀ t ≤ steps.length,
            allocatedAt init steps1 t = allocatedAt init steps t := fun t ht ↦ by
          simp [allocatedAt, htake_eq t ht]
        refine ih steps1 (by omega) ?_ ?_ ?_ (by omega)
        · intro t
          by_cases ht : t.1 < steps.length
          · rw [halloc_eq t.1 (Nat.le_of_lt ht)]
            have hget : steps1[t.1] = steps[t.1] := List.getElem_append_left ht
            rw [hget]
            exact hfresh ⟨t.1, ht⟩
          · have hteq : t.1 = steps.length := by omega
            have hget : steps1[t.1] = (jstar, pstar) := by simp [steps1, hteq]
            rw [hget, hteq, halloc_eq steps.length le_rfl]
            exact hjstar_fresh
        · intro t
          by_cases ht : t.1 < steps.length
          · have hget : steps1[t.1] = steps[t.1] := List.getElem_append_left ht
            rw [hget, hbundle_eq t.1 (Nat.le_of_lt ht)]
            exact helig ⟨t.1, ht⟩
          · have hteq : t.1 = steps.length := by omega
            have hget : steps1[t.1] = (jstar, pstar) := by simp [steps1, hteq]
            rw [hget, hteq, hbundle_eq steps.length le_rfl]
            exact hpstar_elig
        · intro t j p hj hp
          by_cases ht : t.1 < steps.length
          · have hget : steps1[t.1] = steps[t.1] := List.getElem_append_left ht
            rw [hget, hbundle_eq t.1 (Nat.le_of_lt ht), hbundle_eq t.1 (Nat.le_of_lt ht)]
            rw [halloc_eq t.1 (Nat.le_of_lt ht)] at hj
            rw [hbundle_eq t.1 (Nat.le_of_lt ht)] at hp
            exact hmax ⟨t.1, ht⟩ j p hj hp
          · have hteq : t.1 = steps.length := by omega
            have hget : steps1[t.1] = (jstar, pstar) := by simp [steps1, hteq]
            rw [hget, hteq, hbundle_eq steps.length le_rfl, hbundle_eq steps.length le_rfl]
            rw [hteq, halloc_eq steps.length le_rfl] at hj
            rw [hteq, hbundle_eq steps.length le_rfl] at hp
            exact hjp_max (j, p)
              (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩)

/-- Algorithm 1 (`algo:trunc`, `main.tex:284-298`) always admits a valid execution trace whenever
`|P| ≤ k` and `|P| ≤ |J|`. -/
theorem exists_greedyTrace {P J : Type*} [Fintype P] [DecidableEq P] [Fintype J] [DecidableEq J]
    (f : Finset J → ℝ) (τ : ℝ) (k : ℕ)
    (hPk : Fintype.card P ≤ k) (hPJ : Fintype.card P ≤ Fintype.card J) :
    Nonempty (GreedyTrace P J f τ k) := by
  obtain ⟨init, htop⟩ := exists_top_init (P := P) f hPJ
  obtain ⟨steps, hfresh, helig, hmax, hcard, hterm⟩ :=
    extend_greedy_steps f τ k init []
      (fun t ↦ absurd t.2 (by simp))
      (fun t ↦ absurd t.2 (by simp))
      (fun t ↦ absurd t.2 (by simp))
      (by simpa using hPk)
  exact ⟨⟨init, htop, steps, hfresh, helig, hmax, hcard, hterm⟩⟩

end GreedyExistence

end Papers.arxiv_2604_12417
