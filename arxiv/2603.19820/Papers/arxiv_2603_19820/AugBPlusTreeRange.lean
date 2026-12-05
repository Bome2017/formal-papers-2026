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

public import Papers.arxiv_2603_19820.AugBPlusTree
import Mathlib.Tactic.Ring

/-!
# Aggregate-Augmented B+-Trees: Two-Boundary `Aggregate` and `Enumerate` Queries

Formalization of the `Aggregate(l, u)` and `Enumerate(l, u)` algorithms and complexity bounds
in Section 5 (`sec:bptree`, Theorem 5.2 `thm:bptree-rsos`) of Elvio G. Amparore,
*"Range-Based Set Reconciliation via Range-Summarizable Order-Statistics Stores"*
(`arXiv:2603.19820`).

## Main definitions

- `AugBPlusTree.aggregateM`: two-boundary range walk computing `A(X ∩ [l, u))` by reading cached
  aggregates of fully-covered subtrees in `O(1)` time and descending only along the two query
  boundaries.
- `AugBPlusTree.collectAllM`, `AugBPlusTree.enumerateM`: two-boundary range enumeration emitting
  fully-covered subtrees in linear `O(k)` time via a right-to-left cons accumulator.

## Main results

- `AugBPlusTree.ret_aggregateM`, `AugBPlusTree.time_aggregateM_le`: `Aggregate(l, u)` returns
  `rangeAggregate φ (rangeSlice X l u)` in at most `12 * t * h = 6 * B * h` operations (`O(B h)`).
- `AugBPlusTree.ret_enumerateM`, `AugBPlusTree.time_enumerateM_le`: `Enumerate(l, u)` returns
  `(rangeSlice X l u).sort (· ≤ ·)` in at most `12 * t * h + 6 * k = 6 * B * h + 6 * k`
  operations (`O(B h + k)`, hence `O(h + k)` under bounded page size).
-/

public section

universe u

namespace Papers.arxiv_2603_19820

open Cslib.Algorithms.Lean
open Cslib.DataStructure (BPlusTree)

namespace AugBPlusTree

variable {α : Type} {M : Type u}

/-! ### Timed two-boundary `Aggregate(l, u)` (`O(B h)` time, Theorem 5.2) -/

section AggregateQuery

variable [LinearOrder α] [AddMonoid M]

/-- Scan a leaf accumulating `RangeAggregate.ofElem φ x` for keys in `[l, u)`. -/
@[expose] def aggregateLeafM (φ : α → M) (l u : Bound α) : List α → TimeM ℕ (RangeAggregate M)
  | [] => tickAdd 1 (pure 0)
  | x :: xs =>
    tickAdd 2 <|
      Bind.bind (aggregateLeafM φ l u xs) fun rest ↦
        if l ≤ Bound.ofKey x ∧ Bound.ofKey x < u then
          pure (RangeAggregate.ofElem φ x + rest)
        else
          pure rest

private theorem ret_aggregateLeafM (φ : α → M) (l u : Bound α) (xs : List α) :
    (aggregateLeafM φ l u xs).ret = rangeAggregateList φ (rangeFilter l u xs) := by
  induction xs with
  | nil => simp [aggregateLeafM]
  | cons x tl ih =>
    by_cases h : l ≤ Bound.ofKey x ∧ Bound.ofKey x < u <;>
      simp [aggregateLeafM, h, ih]

private theorem time_aggregateLeafM_le (φ : α → M) (l u : Bound α) (xs : List α) :
    (aggregateLeafM φ l u xs).time ≤ 2 * xs.length + 1 := by
  induction xs with
  | nil => simp [aggregateLeafM]
  | cons x tl ih =>
    by_cases h : l ≤ Bound.ofKey x ∧ Bound.ofKey x < u <;>
      simp only [aggregateLeafM, time_tickAdd, TimeM.time_bind, TimeM.time_pure, h, and_self,
        ↓reduceIte,
        add_zero, List.length_cons] <;>
      omega

mutual
/-- Two-boundary recursive range aggregate on a subtree enclosed in `[lo, hi)`. -/
def aggregateRangeM (φ : α → M) (l u lo hi : Bound α) :
    AugBPlusTree α M → TimeM ℕ (RangeAggregate M)
  | .leaf entries => aggregateLeafM φ l u entries
  | .node firstAgg first rest =>
    tickAdd 1 (aggregateChildrenM φ l u lo firstAgg first rest hi)
termination_by tr => sizeOf tr

/-- Scan children left-to-right: skip disjoint subtrees, read cached `agg` for fully-covered
subtrees in `O(1)`, and descend only into boundary children. -/
def aggregateChildrenM (φ : α → M) (l u curLo : Bound α)
    (curAgg : RangeAggregate M) (cur : AugBPlusTree α M) :
    List (AugBranch α M (AugBPlusTree α M)) → Bound α → TimeM ℕ (RangeAggregate M)
  | [], hi =>
    tickAdd 2 <|
      if hi ≤ l ∨ u ≤ curLo then pure 0
      else if l ≤ curLo ∧ hi ≤ u then pure curAgg
      else aggregateRangeM φ l u curLo hi cur
  | b :: rest, hi =>
    let curHi := Bound.ofKey b.sep
    let step : TimeM ℕ (RangeAggregate M) :=
      tickAdd 2 <|
        if curHi ≤ l ∨ u ≤ curLo then pure 0
        else if l ≤ curLo ∧ curHi ≤ u then pure curAgg
        else aggregateRangeM φ l u curLo curHi cur
    Bind.bind step fun part ↦
      Bind.bind (aggregateChildrenM φ l u curHi b.agg b.child rest hi) fun tail ↦
        tickAdd 1 (pure (part + tail))
termination_by rs _ => sizeOf cur + sizeOf rs
decreasing_by
  all_goals simp_wf
  have := sizeOf_child_lt_branch b
  omega
end

/-- Timed `Aggregate(l, u)` on an aggregate-augmented B+-tree (`main.tex:773-777`). -/
def aggregateM (φ : α → M) (l u : Bound α) (tr : AugBPlusTree α M) :
    TimeM ℕ (RangeAggregate M) :=
  if u ≤ l then tickAdd 1 (pure 0) else aggregateRangeM φ l u ⊥ ⊤ tr

/-- Correctness of `aggregateRangeM` under enclosing bounds, `SearchInvariant`, and `CacheValid`. -/
private theorem ret_aggregateRangeM_of {t : ℕ} (φ : α → M) (l u : Bound α) :
    ∀ (tr : AugBPlusTree α M) (lo hi : Bound α),
      BPlusTree.SearchInvariant t tr.toBPlusTree → CacheValid φ tr →
      (∀ x ∈ tr.toList, lo ≤ Bound.ofKey x ∧ Bound.ofKey x < hi) →
      (aggregateRangeM φ l u lo hi tr).ret = rangeAggregateList φ (rangeFilter l u tr.toList)
  | .leaf entries, _, _, _, _, _ => by
    rw [aggregateRangeM, toList_leaf, ret_aggregateLeafM]
  | .node firstAgg first rest, lo, hi, hsi, hc, henc => by
    cases hc with
    | node hfa hcf hba hcr =>
      suffices hloop :
          ∀ (curLo : Bound α) (curAgg : RangeAggregate M) (cur : AugBPlusTree α M)
            (rs : List (AugBranch α M (AugBPlusTree α M))),
            BPlusTree.SearchInvariant t (.node cur.toBPlusTree (toBPlusTreeRest rs)) →
            curAgg = rangeAggregateList φ cur.toList →
            (∀ b ∈ rs, b.agg = rangeAggregateList φ b.child.toList) →
            (∀ x ∈ cur.toList ++ rs.flatMap fun b ↦ b.child.toList,
              curLo ≤ Bound.ofKey x ∧ Bound.ofKey x < hi) →
            (∀ lo' hi', (∀ x ∈ cur.toList, lo' ≤ Bound.ofKey x ∧ Bound.ofKey x < hi') →
              (aggregateRangeM φ l u lo' hi' cur).ret =
                rangeAggregateList φ (rangeFilter l u cur.toList)) →
            (∀ b ∈ rs, ∀ lo' hi',
              (∀ x ∈ b.child.toList, lo' ≤ Bound.ofKey x ∧ Bound.ofKey x < hi') →
              (aggregateRangeM φ l u lo' hi' b.child).ret =
                rangeAggregateList φ (rangeFilter l u b.child.toList)) →
            (aggregateChildrenM φ l u curLo curAgg cur rs hi).ret =
              rangeAggregateList φ
                (rangeFilter l u (cur.toList ++ rs.flatMap fun b ↦ b.child.toList)) by
        rw [aggregateRangeM, ret_tickAdd, toList_node]
        have hih_f : ∀ lo' hi',
            (∀ x ∈ first.toList, lo' ≤ Bound.ofKey x ∧ Bound.ofKey x < hi') →
            (aggregateRangeM φ l u lo' hi' first).ret =
              rangeAggregateList φ (rangeFilter l u first.toList) :=
          fun lo' hi' h' ↦
            ret_aggregateRangeM_of φ l u first lo' hi' (hsi.child List.mem_cons_self) hcf h'
        have hih_r : ∀ b ∈ rest, ∀ lo' hi',
            (∀ x ∈ b.child.toList, lo' ≤ Bound.ofKey x ∧ Bound.ofKey x < hi') →
            (aggregateRangeM φ l u lo' hi' b.child).ret =
              rangeAggregateList φ (rangeFilter l u b.child.toList) := by
          intro b hb lo' hi' h'
          have _ := sizeOf_child_lt_of_mem hb
          have hmem : b.child.toBPlusTree ∈ (node firstAgg first rest).toBPlusTree.children := by
            simp only [toBPlusTree_node, BPlusTree.children, toBPlusTreeRest_eq_map,
              List.mem_cons, List.mem_map]
            exact Or.inr ⟨(b.sep, b.child.toBPlusTree), ⟨b, hb, rfl⟩, rfl⟩
          exact ret_aggregateRangeM_of φ l u b.child lo' hi' (hsi.child hmem) (hcr b hb) h'
        exact hloop lo firstAgg first rest hsi hfa hba (by simpa using henc) hih_f hih_r
      intro curLo curAgg cur rs
      induction rs generalizing curLo curAgg cur with
      | nil =>
        intro _ hca _ henc' hcur _
        have hcur_enc : ∀ x ∈ cur.toList, curLo ≤ Bound.ofKey x ∧ Bound.ofKey x < hi := by
          simpa using henc'
        rw [aggregateChildrenM, ret_tickAdd]
        simp only [List.flatMap_nil, List.append_nil]
        by_cases h1 : hi ≤ l ∨ u ≤ curLo
        · simp [h1, rangeFilter_eq_nil_of_disjoint hcur_enc h1]
        · by_cases h2 : l ≤ curLo ∧ hi ≤ u
          · simp [h1, h2, hca, rangeFilter_eq_self_of_subset hcur_enc h2]
          · simp [h1, h2, hcur curLo hi hcur_enc]
      | cons b tl iht =>
        intro hsi' hca hba' henc' hcur hr
        have hbnds := sep_branch_bounds hsi'.two_le hsi'.separated hsi'.occupied henc'
        rcases hbnds with ⟨_, _, hcur_enc, htail_enc⟩
        have hpart :
            (tickAdd 2 (if Bound.ofKey b.sep ≤ l ∨ u ≤ curLo then pure 0
              else if l ≤ curLo ∧ Bound.ofKey b.sep ≤ u then pure curAgg
              else aggregateRangeM φ l u curLo (Bound.ofKey b.sep) cur)).ret =
            rangeAggregateList φ (rangeFilter l u cur.toList) := by
          simp only [ret_tickAdd]
          by_cases h1 : Bound.ofKey b.sep ≤ l ∨ u ≤ curLo
          · simp [h1, rangeFilter_eq_nil_of_disjoint hcur_enc h1]
          · by_cases h2 : l ≤ curLo ∧ Bound.ofKey b.sep ≤ u
            · simp [h1, h2, hca, rangeFilter_eq_self_of_subset hcur_enc h2]
            · simp [h1, h2, hcur curLo (Bound.ofKey b.sep) hcur_enc]
        have htail := iht (Bound.ofKey b.sep) b.agg b.child hsi'.tail
          (hba' b (List.mem_cons_self ..))
          (fun d hd ↦ hba' d (List.mem_cons_of_mem _ hd))
          htail_enc
          (hr b (List.mem_cons_self ..))
          (fun d hd ↦ hr d (List.mem_cons_of_mem _ hd))
        rw [aggregateChildrenM]
        simp only [TimeM.ret_bind, ret_tickAdd, List.flatMap_cons, ← List.append_assoc,
          rangeFilter_append, rangeAggregateList_append]
        simp only [ret_tickAdd] at hpart
        rw [hpart, htail]
        simp [rangeFilter_append, rangeAggregateList_append, add_assoc]
termination_by tr => sizeOf tr

/-- Correctness of `AugBPlusTree.aggregateM`: returns `rangeAggregate φ (rangeSlice X l u)`. -/
theorem ret_aggregateM {t : ℕ} (φ : α → M) {tr : AugBPlusTree α M}
    (h : tr.IsWF t φ) (l u : Bound α) :
    (aggregateM φ l u tr).ret = rangeAggregate φ (rangeSlice tr.toFinset l u) := by
  unfold aggregateM
  by_cases hlu : u ≤ l
  · simp [hlu, rangeSlice_eq_empty_of_le hlu]
  · simp only [hlu, ↓reduceIte]
    rw [ret_aggregateRangeM_of φ l u tr ⊥ ⊤ h.bptree.searchInvariant h.cache
      (fun x _ ↦ ⟨bot_le, Bound.ofKey_lt_top x⟩)]
    rw [rangeAggregate_eq_list, rangeFilter_toList_eq_sort_rangeSlice h.bptree.sorted l u]

/-- Two-boundary time bound for `aggregateRangeM` using `bdryCount`. -/
private theorem time_aggregateRangeM_le {t : ℕ} (ht : 2 ≤ t) (φ : α → M) (l u : Bound α) :
    ∀ (tr : AugBPlusTree α M) (lo hi : Bound α),
      tr.width ≤ 2 * t - 1 →
      (∀ c ∈ tr.toBPlusTree.children, BPlusTree.Occupied t c) →
      BPlusTree.Balanced tr.toBPlusTree →
      BPlusTree.Separated tr.toBPlusTree →
      (∀ x ∈ tr.toList, lo ≤ Bound.ofKey x ∧ Bound.ofKey x < hi) →
      (aggregateRangeM φ l u lo hi tr).time ≤
        6 * t * (bdryCount l u lo hi * (tr.height - 1) + 1)
  | .leaf entries, lo, hi, hw, _, _, _, _ => by
    rw [aggregateRangeM, height_leaf, Nat.sub_self, mul_zero, zero_add, Nat.mul_one]
    simp only [width_leaf] at hw
    have h1 := time_aggregateLeafM_le φ l u entries
    omega
  | .node firstAgg first rest, lo, hi, hw, ho, hb, hsep, henc => by
    have hfirst_ih : ∀ a b,
        (∀ x ∈ first.toList, a ≤ Bound.ofKey x ∧ Bound.ofKey x < b) →
        (aggregateRangeM φ l u a b first).time ≤
          6 * t * (bdryCount l u a b * (first.height - 1) + 1) := by
      intro a b h_enc
      have hof := ho first.toBPlusTree List.mem_cons_self
      exact time_aggregateRangeM_le ht φ l u first a b hof.width_le
        (fun d hd ↦ hof.of_mem_children hd) hb.first hsep.first h_enc
    have hrest_ih : ∀ b ∈ rest, ∀ a c,
        (∀ x ∈ b.child.toList, a ≤ Bound.ofKey x ∧ Bound.ofKey x < c) →
        (aggregateRangeM φ l u a c b.child).time ≤
          6 * t * (bdryCount l u a c * (first.height - 1) + 1) := by
      intro b hb_mem a c h_enc
      have _ := sizeOf_child_lt_of_mem hb_mem
      have hmem : (b.sep, b.child.toBPlusTree) ∈ toBPlusTreeRest rest := by
        rw [toBPlusTreeRest_eq_map]; exact List.mem_map.mpr ⟨b, hb_mem, rfl⟩
      have hob := ho b.child.toBPlusTree (List.mem_cons_of_mem _ (List.mem_map_of_mem hmem))
      have hh : b.child.height = first.height := hb.height_of_mem_rest hmem
      rw [← hh]
      exact time_aggregateRangeM_le ht φ l u b.child a c hob.width_le
        (fun d hd ↦ hob.of_mem_children hd) (hb.of_mem_rest hmem) (hsep.of_mem_rest hmem) h_enc
    have hfpos : 1 ≤ first.height := first.height_pos
    have hstep_bound : ∀ (c : AugBPlusTree α M) (a b : Bound α) (cAgg : RangeAggregate M),
        (∀ x ∈ c.toList, a ≤ Bound.ofKey x ∧ Bound.ofKey x < b) →
        (∀ a' b', (∀ x ∈ c.toList, a' ≤ Bound.ofKey x ∧ Bound.ofKey x < b') →
          (aggregateRangeM φ l u a' b' c).time ≤
            6 * t * (bdryCount l u a' b' * (first.height - 1) + 1)) →
        (tickAdd 2 (if b ≤ l ∨ u ≤ a then pure (0 : RangeAggregate M)
          else if l ≤ a ∧ b ≤ u then pure cAgg
          else aggregateRangeM φ l u a b c)).time ≤
          2 + 6 * t * (bdryCount l u a b * first.height) := by
      intro c a b cAgg hc_enc hc_ih
      simp only [time_tickAdd]
      by_cases h1 : b ≤ l ∨ u ≤ a
      · simp [h1]
      · by_cases h2 : l ≤ a ∧ b ≤ u
        · simp [h1, h2]
        · simp only [h1, h2, ↓reduceIte]
          have hbd := one_le_bdryCount_of_partial h1 h2
          have hrec := hc_ih a b hc_enc
          have hmul : bdryCount l u a b * (first.height - 1) + 1 ≤
              bdryCount l u a b * first.height := by
            have hstep : bdryCount l u a b * (first.height - 1) + bdryCount l u a b =
                bdryCount l u a b * first.height := by
              obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : first.height ≠ 0)
              rw [hm, Nat.succ_sub_one, Nat.mul_succ]
            omega
          have hscale := Nat.mul_le_mul_left (6 * t) hmul
          omega
    have hloop :
        ∀ (curLo : Bound α) (curAgg : RangeAggregate M) (cur : AugBPlusTree α M)
          (rs : List (AugBranch α M (AugBPlusTree α M))),
          BPlusTree.Separated (.node cur.toBPlusTree (toBPlusTreeRest rs)) →
          (∀ c ∈ (BPlusTree.node cur.toBPlusTree (toBPlusTreeRest rs)).children,
            BPlusTree.Occupied t c) →
          (∀ x ∈ cur.toList ++ rs.flatMap fun b ↦ b.child.toList,
            curLo ≤ Bound.ofKey x ∧ Bound.ofKey x < hi) →
          (∀ a b, (∀ x ∈ cur.toList, a ≤ Bound.ofKey x ∧ Bound.ofKey x < b) →
            (aggregateRangeM φ l u a b cur).time ≤
              6 * t * (bdryCount l u a b * (first.height - 1) + 1)) →
          (∀ b ∈ rs, ∀ a c, (∀ x ∈ b.child.toList, a ≤ Bound.ofKey x ∧ Bound.ofKey x < c) →
            (aggregateRangeM φ l u a c b.child).time ≤
              6 * t * (bdryCount l u a c * (first.height - 1) + 1)) →
          (aggregateChildrenM φ l u curLo curAgg cur rs hi).time ≤
            3 * rs.length + 2 + 6 * t * (bdryCount l u curLo hi * first.height) := by
      intro curLo curAgg cur rs
      induction rs generalizing curLo curAgg cur with
      | nil =>
        intro _ _ henc' hcur _
        have hcur_enc : ∀ x ∈ cur.toList, curLo ≤ Bound.ofKey x ∧ Bound.ofKey x < hi := by
          simpa using henc'
        have h := hstep_bound cur curLo hi curAgg hcur_enc hcur
        rw [aggregateChildrenM]
        simpa using h
      | cons b tl iht =>
        intro hsep' hocc' henc' hcur hr
        have hbnds := sep_branch_bounds ht hsep' hocc' henc'
        rcases hbnds with ⟨hlo_lt, hsep_lt, hcur_enc, htail_enc⟩
        have hpart := hstep_bound cur curLo (Bound.ofKey b.sep) curAgg hcur_enc hcur
        have hocc_tail : ∀ c ∈ (BPlusTree.node b.child.toBPlusTree (toBPlusTreeRest tl)).children,
            BPlusTree.Occupied t c := by
          intro c hc
          apply hocc'
          simp only [BPlusTree.children, toBPlusTreeRest_cons, List.map_cons, List.mem_cons] at hc ⊢
          exact Or.inr hc
        have htail := iht (Bound.ofKey b.sep) b.agg b.child hsep'.tail hocc_tail htail_enc
          (hr b (List.mem_cons_self ..)) (fun d hd ↦ hr d (List.mem_cons_of_mem _ hd))
        have hbd_split := bdryCount_split_le l u hlo_lt hsep_lt
        have hscale :
            6 * t * (bdryCount l u curLo (Bound.ofKey b.sep) * first.height) +
              6 * t * (bdryCount l u (Bound.ofKey b.sep) hi * first.height) ≤
              6 * t * (bdryCount l u curLo hi * first.height) := by
          rw [← Nat.mul_add, ← Nat.add_mul]
          exact Nat.mul_le_mul_left (6 * t) (Nat.mul_le_mul_right first.height hbd_split)
        rw [aggregateChildrenM]
        simp only [TimeM.time_bind, TimeM.time_pure, time_tickAdd, add_zero, List.length_cons]
        simp only [time_tickAdd] at hpart
        omega
    have hnode := hloop lo firstAgg first rest hsep ho (by simpa using henc) hfirst_ih hrest_ih
    have hht : (node firstAgg first rest).height = first.height + 1 := hb.height_node
    simp only [width_node] at hw
    rw [aggregateRangeM, time_tickAdd, hht, Nat.add_sub_cancel, Nat.mul_add, Nat.mul_one]
    omega
termination_by tr => sizeOf tr

/-- Time bound for `AugBPlusTree.aggregateM`: at most `(12 * t) * tr.height = (6 * B) * h`
operations (Theorem 5.2, `O(B h)` time). -/
theorem time_aggregateM_le {t : ℕ} (φ : α → M) {tr : AugBPlusTree α M}
    (h : tr.IsWF t φ) (l u : Bound α) :
    (aggregateM φ l u tr).time ≤ 12 * t * tr.height := by
  have ht : 2 ≤ t := h.bptree.two_le
  have hpos : 1 ≤ tr.height := tr.height_pos
  unfold aggregateM
  by_cases hlu : u ≤ l
  · simp only [hlu, ↓reduceIte, time_tickAdd, TimeM.time_pure, add_zero]
    have : 1 ≤ 12 * t := by omega
    have := Nat.mul_le_mul_left (12 * t) hpos
    omega
  · simp only [hlu, ↓reduceIte]
    have h1 := time_aggregateRangeM_le ht φ l u tr ⊥ ⊤ h.bptree.width_le
      h.bptree.occupied_of_mem_children h.bptree.balanced h.bptree.separated
      (fun x _ ↦ ⟨bot_le, Bound.ofKey_lt_top x⟩)
    have hbd := bdryCount_le_two l u (⊥ : Bound α) (⊤ : Bound α)
    have h2 : bdryCount l u (⊥ : Bound α) (⊤ : Bound α) * (tr.height - 1) + 1 ≤
        2 * tr.height := by
      have : bdryCount l u (⊥ : Bound α) (⊤ : Bound α) * (tr.height - 1) ≤
          2 * (tr.height - 1) := Nat.mul_le_mul_right _ hbd
      omega
    have h3 : 6 * t * (bdryCount l u (⊥ : Bound α) (⊤ : Bound α) * (tr.height - 1) + 1) ≤
        6 * t * (2 * tr.height) := Nat.mul_le_mul_left (6 * t) h2
    have h4 : 6 * t * (2 * tr.height) = 12 * t * tr.height := by ring
    omega

end AggregateQuery

/-! ### Timed two-boundary `Enumerate(l, u)` (`O(B h + k)` time, Theorem 5.2) -/

section EnumerateQuery

/-- Emit all entries of a leaf prepended to `acc`, charging `1` tick per entry. -/
@[expose] def collectLeafM : List α → List α → TimeM ℕ (List α)
  | [], acc => tickAdd 1 (pure acc)
  | x :: xs, acc =>
    tickAdd 1 <| Bind.bind (collectLeafM xs acc) fun tail ↦ pure (x :: tail)

private theorem ret_collectLeafM (xs acc : List α) :
    (collectLeafM xs acc).ret = xs ++ acc := by
  induction xs with
  | nil => simp [collectLeafM]
  | cons x tl ih => simp [collectLeafM, ih]

private theorem time_collectLeafM (xs acc : List α) :
    (collectLeafM xs acc).time = xs.length + 1 := by
  induction xs with
  | nil => simp [collectLeafM]
  | cons x tl ih =>
    simp only [collectLeafM, time_tickAdd, TimeM.time_bind, TimeM.time_pure, add_zero,
      List.length_cons, ih]
    omega

mutual
/-- Emit all keys of a subtree prepended to `acc` in sorted order, using `O(size)` ticks. -/
def collectAllM : AugBPlusTree α M → List α → TimeM ℕ (List α)
  | .leaf entries, acc => collectLeafM entries acc
  | .node _ first rest, acc =>
    tickAdd 1 <| Bind.bind (collectRestM rest acc) fun tail ↦ collectAllM first tail
termination_by tr _ => sizeOf tr

/-- Emit all keys of a list of child branches prepended to `acc`. -/
def collectRestM : List (AugBranch α M (AugBPlusTree α M)) → List α → TimeM ℕ (List α)
  | [], acc => pure acc
  | b :: rest, acc =>
    tickAdd 1 <| Bind.bind (collectRestM rest acc) fun tail ↦ collectAllM b.child tail
termination_by rs _ => sizeOf rs
decreasing_by
  all_goals simp_wf
  have := sizeOf_child_lt_branch b
  omega
end

private theorem ret_collectAllM :
    ∀ (tr : AugBPlusTree α M) (acc : List α), (collectAllM tr acc).ret = tr.toList ++ acc
  | .leaf entries, acc => by rw [collectAllM, toList_leaf, ret_collectLeafM]
  | .node firstAgg first rest, acc => by
    suffices hrest : ∀ (rs : List (AugBranch α M (AugBPlusTree α M))) (a : List α),
        (∀ b ∈ rs, ∀ a', (collectAllM b.child a').ret = b.child.toList ++ a') →
        (collectRestM rs a).ret = (rs.flatMap fun b ↦ b.child.toList) ++ a by
      rw [collectAllM, ret_tickAdd, toList_node]
      simp only [TimeM.ret_bind]
      rw [ret_collectAllM first,
        hrest rest acc (fun b hb a' ↦
          have _ := sizeOf_child_lt_of_mem hb
          ret_collectAllM b.child a'),
        List.append_assoc]
    intro rs
    induction rs with
    | nil => intro a _; simp [collectRestM]
    | cons b tl iht =>
      intro a hih
      rw [collectRestM, ret_tickAdd]
      simp only [TimeM.ret_bind, List.flatMap_cons]
      rw [hih b (List.mem_cons_self ..), iht a (fun d hd ↦ hih d (List.mem_cons_of_mem _ hd)),
        List.append_assoc]
termination_by tr => sizeOf tr

/-- Linear-in-output time bound for `collectAllM` on an occupied subtree (`2 ≤ t`):
`(collectAllM tr acc).time + 3 ≤ 6 * tr.size`. -/
private theorem time_collectAllM_le {t : ℕ} (ht : 2 ≤ t) :
    ∀ (tr : AugBPlusTree α M) (acc : List α),
      BPlusTree.Occupied t tr.toBPlusTree →
      (collectAllM tr acc).time + 3 ≤ 6 * tr.size
  | .leaf entries, acc, ho => by
    have hle : t - 1 ≤ entries.length := by simpa [BPlusTree.width] using ho.le_width
    rw [collectAllM, time_collectLeafM, size_leaf]
    omega
  | .node firstAgg first rest, acc, ho => by
    have hfirst := time_collectAllM_le ht first
    have hrest_loop : ∀ (rs : List (AugBranch α M (AugBPlusTree α M))) (a : List α),
        (∀ b ∈ rs, BPlusTree.Occupied t b.child.toBPlusTree) →
        (∀ b ∈ rs, ∀ a', (collectAllM b.child a').time + 3 ≤ 6 * b.child.size) →
        (collectRestM rs a).time + 2 * rs.length ≤ 6 * (rs.map fun b ↦ b.child.size).sum := by
      intro rs
      induction rs with
      | nil => intro a _ _; simp [collectRestM]
      | cons b tl iht =>
        intro a hoc hih
        have hb := hih b (List.mem_cons_self ..) (collectRestM tl a).ret
        have htl := iht a (fun d hd ↦ hoc d (List.mem_cons_of_mem _ hd))
          (fun d hd ↦ hih d (List.mem_cons_of_mem _ hd))
        rw [collectRestM, time_tickAdd]
        simp only [TimeM.time_bind, List.length_cons, List.map_cons, List.sum_cons, Nat.mul_add]
        omega
    have hocc_r : ∀ b ∈ rest, BPlusTree.Occupied t b.child.toBPlusTree := by
      intro b hb
      have hmem : (b.sep, b.child.toBPlusTree) ∈ toBPlusTreeRest rest := by
        rw [toBPlusTreeRest_eq_map]; exact List.mem_map.mpr ⟨b, hb, rfl⟩
      exact ho.of_mem_rest hmem
    have hrest_ih : ∀ b ∈ rest, ∀ a', (collectAllM b.child a').time + 3 ≤ 6 * b.child.size :=
      fun b hb a' ↦
        have _ := sizeOf_child_lt_of_mem hb
        time_collectAllM_le ht b.child a' (hocc_r b hb)
    have hr_bound := hrest_loop rest acc hocc_r hrest_ih
    have hf_bound := hfirst (collectRestM rest acc).ret ho.first
    have hlen_pos : 1 ≤ rest.length := by
      have hle : t - 1 ≤ rest.length := by simpa [BPlusTree.width] using ho.le_width
      omega
    have hsz : (node firstAgg first rest).size =
        first.size + (rest.map fun b ↦ b.child.size).sum := by
      have h1 : (node firstAgg first rest).size =
          first.toList.length + (rest.flatMap fun b ↦ b.child.toList).length := by
        rw [← length_toList, toList_node, List.length_append]
      have h2 : (rest.flatMap fun b ↦ b.child.toList).length =
          (rest.map fun b ↦ b.child.size).sum := by
        rw [List.length_flatMap]
        congr 1
        exact List.map_congr_left fun b _ ↦ length_toList b.child
      rw [h1, length_toList, h2]
    rw [collectAllM, time_tickAdd]
    simp only [TimeM.time_bind, hsz, Nat.mul_add]
    omega
termination_by tr => sizeOf tr

variable [LinearOrder α]

/-- Filter and prepend leaf entries lying in `[l, u)` to `acc`, charging `2` ticks per entry. -/
@[expose] def enumerateLeafM (l u : Bound α) : List α → List α → TimeM ℕ (List α)
  | [], acc => tickAdd 1 (pure acc)
  | x :: xs, acc =>
    tickAdd 2 <|
      Bind.bind (enumerateLeafM l u xs acc) fun tail ↦
        if l ≤ Bound.ofKey x ∧ Bound.ofKey x < u then pure (x :: tail) else pure tail

private theorem ret_enumerateLeafM (l u : Bound α) (xs acc : List α) :
    (enumerateLeafM l u xs acc).ret = rangeFilter l u xs ++ acc := by
  induction xs with
  | nil => simp [enumerateLeafM]
  | cons x tl ih =>
    by_cases h : l ≤ Bound.ofKey x ∧ Bound.ofKey x < u <;>
      simp [enumerateLeafM, h, ih]

private theorem time_enumerateLeafM_le (l u : Bound α) (xs acc : List α) :
    (enumerateLeafM l u xs acc).time ≤ 2 * xs.length + 1 := by
  induction xs with
  | nil => simp [enumerateLeafM]
  | cons x tl ih =>
    by_cases h : l ≤ Bound.ofKey x ∧ Bound.ofKey x < u <;>
      simp only [enumerateLeafM, time_tickAdd, TimeM.time_bind, TimeM.time_pure, h, and_self,
        ↓reduceIte,
        add_zero, List.length_cons] <;>
      omega

mutual
/-- Two-boundary recursive enumeration of `tr ∩ [l, u)` prepended to `acc`. -/
def enumerateRangeM (l u lo hi : Bound α) : AugBPlusTree α M → List α → TimeM ℕ (List α)
  | .leaf entries, acc => enumerateLeafM l u entries acc
  | .node _ first rest, acc =>
    tickAdd 1 (enumerateChildrenM l u lo first rest hi acc)
termination_by tr _ => sizeOf tr

/-- Scan children prepending all keys in `[l, u)` into `acc`: skip disjoint children, emit
fully-covered children via linear-time `collectAllM`, and descend only into boundary children. -/
def enumerateChildrenM (l u curLo : Bound α) (cur : AugBPlusTree α M) :
    List (AugBranch α M (AugBPlusTree α M)) → Bound α → List α → TimeM ℕ (List α)
  | [], hi, acc =>
    tickAdd 2 <|
      if hi ≤ l ∨ u ≤ curLo then pure acc
      else if l ≤ curLo ∧ hi ≤ u then collectAllM cur acc
      else enumerateRangeM l u curLo hi cur acc
  | b :: rest, hi, acc =>
    let curHi := Bound.ofKey b.sep
    Bind.bind (enumerateChildrenM l u curHi b.child rest hi acc) fun tail ↦
      tickAdd 2 <|
        if curHi ≤ l ∨ u ≤ curLo then pure tail
        else if l ≤ curLo ∧ curHi ≤ u then collectAllM cur tail
        else enumerateRangeM l u curLo curHi cur tail
termination_by rs _ _ => sizeOf cur + sizeOf rs
decreasing_by
  all_goals simp_wf
  have := sizeOf_child_lt_branch b
  omega
end

/-- Timed `Enumerate(l, u)` on an aggregate-augmented B+-tree (`main.tex:779-782`). -/
def enumerateM (l u : Bound α) (tr : AugBPlusTree α M) : TimeM ℕ (List α) :=
  if u ≤ l then tickAdd 1 (pure []) else enumerateRangeM l u ⊥ ⊤ tr []

/-- Correctness of `enumerateRangeM`. -/
private theorem ret_enumerateRangeM_of {t : ℕ} (l u : Bound α) :
    ∀ (tr : AugBPlusTree α M) (lo hi : Bound α) (acc : List α),
      BPlusTree.SearchInvariant t tr.toBPlusTree →
      (∀ x ∈ tr.toList, lo ≤ Bound.ofKey x ∧ Bound.ofKey x < hi) →
      (enumerateRangeM l u lo hi tr acc).ret = rangeFilter l u tr.toList ++ acc
  | .leaf entries, _, _, acc, _, _ => by
    rw [enumerateRangeM, toList_leaf, ret_enumerateLeafM]
  | .node firstAgg first rest, lo, hi, acc, hsi, henc => by
    suffices hloop :
        ∀ (curLo : Bound α) (cur : AugBPlusTree α M)
          (rs : List (AugBranch α M (AugBPlusTree α M))) (a : List α),
          BPlusTree.SearchInvariant t (.node cur.toBPlusTree (toBPlusTreeRest rs)) →
          (∀ x ∈ cur.toList ++ rs.flatMap fun b ↦ b.child.toList,
            curLo ≤ Bound.ofKey x ∧ Bound.ofKey x < hi) →
          (∀ lo' hi' a', (∀ x ∈ cur.toList, lo' ≤ Bound.ofKey x ∧ Bound.ofKey x < hi') →
            (enumerateRangeM l u lo' hi' cur a').ret = rangeFilter l u cur.toList ++ a') →
          (∀ b ∈ rs, ∀ lo' hi' a',
            (∀ x ∈ b.child.toList, lo' ≤ Bound.ofKey x ∧ Bound.ofKey x < hi') →
            (enumerateRangeM l u lo' hi' b.child a').ret =
              rangeFilter l u b.child.toList ++ a') →
          (enumerateChildrenM l u curLo cur rs hi a).ret =
            rangeFilter l u (cur.toList ++ rs.flatMap fun b ↦ b.child.toList) ++ a by
      rw [enumerateRangeM, ret_tickAdd, toList_node]
      have hih_f : ∀ lo' hi' a',
          (∀ x ∈ first.toList, lo' ≤ Bound.ofKey x ∧ Bound.ofKey x < hi') →
          (enumerateRangeM l u lo' hi' first a').ret = rangeFilter l u first.toList ++ a' :=
        fun lo' hi' a' h' ↦
          ret_enumerateRangeM_of l u first lo' hi' a' (hsi.child List.mem_cons_self) h'
      have hih_r : ∀ b ∈ rest, ∀ lo' hi' a',
          (∀ x ∈ b.child.toList, lo' ≤ Bound.ofKey x ∧ Bound.ofKey x < hi') →
          (enumerateRangeM l u lo' hi' b.child a').ret = rangeFilter l u b.child.toList ++ a' := by
        intro b hb lo' hi' a' h'
        have _ := sizeOf_child_lt_of_mem hb
        have hmem : b.child.toBPlusTree ∈ (node firstAgg first rest).toBPlusTree.children := by
          simp only [toBPlusTree_node, BPlusTree.children, toBPlusTreeRest_eq_map,
            List.mem_cons, List.mem_map]
          exact Or.inr ⟨(b.sep, b.child.toBPlusTree), ⟨b, hb, rfl⟩, rfl⟩
        exact ret_enumerateRangeM_of l u b.child lo' hi' a' (hsi.child hmem) h'
      exact hloop lo first rest acc hsi (by simpa using henc) hih_f hih_r
    intro curLo cur rs
    induction rs generalizing curLo cur with
    | nil =>
      intro a _ henc' hcur _
      have hcur_enc : ∀ x ∈ cur.toList, curLo ≤ Bound.ofKey x ∧ Bound.ofKey x < hi := by
        simpa using henc'
      rw [enumerateChildrenM, ret_tickAdd]
      simp only [List.flatMap_nil, List.append_nil]
      by_cases h1 : hi ≤ l ∨ u ≤ curLo
      · simp [h1, rangeFilter_eq_nil_of_disjoint hcur_enc h1]
      · by_cases h2 : l ≤ curLo ∧ hi ≤ u
        · simp [h1, h2, ret_collectAllM, rangeFilter_eq_self_of_subset hcur_enc h2]
        · simp [h1, h2, hcur curLo hi a hcur_enc]
    | cons b tl iht =>
      intro a hsi' henc' hcur hr
      have hbnds := sep_branch_bounds hsi'.two_le hsi'.separated hsi'.occupied henc'
      rcases hbnds with ⟨_, _, hcur_enc, htail_enc⟩
      have htail := iht (Bound.ofKey b.sep) b.child a hsi'.tail htail_enc
        (hr b (List.mem_cons_self ..)) (fun d hd ↦ hr d (List.mem_cons_of_mem _ hd))
      rw [enumerateChildrenM]
      simp only [TimeM.ret_bind, ret_tickAdd, List.flatMap_cons, ← List.append_assoc,
        rangeFilter_append]
      rw [htail]
      by_cases h1 : Bound.ofKey b.sep ≤ l ∨ u ≤ curLo
      · simp [h1, rangeFilter_eq_nil_of_disjoint hcur_enc h1]
      · by_cases h2 : l ≤ curLo ∧ Bound.ofKey b.sep ≤ u
        · simp [h1, h2, ret_collectAllM, rangeFilter_eq_self_of_subset hcur_enc h2,
            List.append_assoc]
        · simp [h1, h2, hcur curLo (Bound.ofKey b.sep) _ hcur_enc, List.append_assoc]
termination_by tr => sizeOf tr

/-- Correctness of `AugBPlusTree.enumerateM`: returns `(rangeSlice tr.toFinset l u).sort`
under `(· ≤ ·)`. -/
theorem ret_enumerateM [AddMonoid M] {t : ℕ} {φ : α → M} {tr : AugBPlusTree α M}
    (h : tr.IsWF t φ) (l u : Bound α) :
    (enumerateM l u tr).ret = (rangeSlice tr.toFinset l u).sort (· ≤ ·) := by
  unfold enumerateM
  by_cases hlu : u ≤ l
  · simp [hlu, rangeSlice_eq_empty_of_le hlu]
  · simp only [hlu, ↓reduceIte]
    rw [ret_enumerateRangeM_of l u tr ⊥ ⊤ [] h.bptree.searchInvariant
      (fun x _ ↦ ⟨bot_le, Bound.ofKey_lt_top x⟩), List.append_nil,
      rangeFilter_toList_eq_sort_rangeSlice h.bptree.sorted l u]

/-- Two-boundary + linear-output time bound for `enumerateRangeM`. -/
private theorem time_enumerateRangeM_le {t : ℕ} (ht : 2 ≤ t) (l u : Bound α) :
    ∀ (tr : AugBPlusTree α M) (lo hi : Bound α) (acc : List α),
      tr.width ≤ 2 * t - 1 →
      (∀ c ∈ tr.toBPlusTree.children, BPlusTree.Occupied t c) →
      BPlusTree.Balanced tr.toBPlusTree →
      BPlusTree.Separated tr.toBPlusTree →
      (∀ x ∈ tr.toList, lo ≤ Bound.ofKey x ∧ Bound.ofKey x < hi) →
      (enumerateRangeM l u lo hi tr acc).time ≤
        6 * t * (bdryCount l u lo hi * (tr.height - 1) + 1) +
          6 * (rangeFilter l u tr.toList).length
  | .leaf entries, lo, hi, acc, hw, _, _, _, _ => by
    rw [enumerateRangeM, height_leaf, Nat.sub_self, mul_zero, zero_add, Nat.mul_one]
    simp only [width_leaf] at hw
    have h1 := time_enumerateLeafM_le l u entries acc
    omega
  | .node firstAgg first rest, lo, hi, acc, hw, ho, hb, hsep, henc => by
    have hfirst_ih : ∀ a b tail,
        (∀ x ∈ first.toList, a ≤ Bound.ofKey x ∧ Bound.ofKey x < b) →
        (enumerateRangeM l u a b first tail).time ≤
          6 * t * (bdryCount l u a b * (first.height - 1) + 1) +
            6 * (rangeFilter l u first.toList).length := by
      intro a b tail h_enc
      have hof := ho first.toBPlusTree List.mem_cons_self
      exact time_enumerateRangeM_le ht l u first a b tail hof.width_le
        (fun d hd ↦ hof.of_mem_children hd) hb.first hsep.first h_enc
    have hrest_ih : ∀ b ∈ rest, ∀ a c tail,
        (∀ x ∈ b.child.toList, a ≤ Bound.ofKey x ∧ Bound.ofKey x < c) →
        (enumerateRangeM l u a c b.child tail).time ≤
          6 * t * (bdryCount l u a c * (first.height - 1) + 1) +
            6 * (rangeFilter l u b.child.toList).length := by
      intro b hb_mem a c tail h_enc
      have _ := sizeOf_child_lt_of_mem hb_mem
      have hmem : (b.sep, b.child.toBPlusTree) ∈ toBPlusTreeRest rest := by
        rw [toBPlusTreeRest_eq_map]; exact List.mem_map.mpr ⟨b, hb_mem, rfl⟩
      have hob := ho b.child.toBPlusTree (List.mem_cons_of_mem _ (List.mem_map_of_mem hmem))
      have hh : b.child.height = first.height := hb.height_of_mem_rest hmem
      rw [← hh]
      exact time_enumerateRangeM_le ht l u b.child a c tail hob.width_le
        (fun d hd ↦ hob.of_mem_children hd) (hb.of_mem_rest hmem) (hsep.of_mem_rest hmem) h_enc
    have hfpos : 1 ≤ first.height := first.height_pos
    have hstep_bound : ∀ (c : AugBPlusTree α M) (a b : Bound α) (tail : List α),
        BPlusTree.Occupied t c.toBPlusTree →
        (∀ x ∈ c.toList, a ≤ Bound.ofKey x ∧ Bound.ofKey x < b) →
        (∀ a' b' tl', (∀ x ∈ c.toList, a' ≤ Bound.ofKey x ∧ Bound.ofKey x < b') →
          (enumerateRangeM l u a' b' c tl').time ≤
            6 * t * (bdryCount l u a' b' * (first.height - 1) + 1) +
              6 * (rangeFilter l u c.toList).length) →
        (tickAdd 2 (if b ≤ l ∨ u ≤ a then pure tail
          else if l ≤ a ∧ b ≤ u then collectAllM c tail
          else enumerateRangeM l u a b c tail)).time ≤
          2 + 6 * t * (bdryCount l u a b * first.height) +
            6 * (rangeFilter l u c.toList).length := by
      intro c a b tail hoc hc_enc hc_ih
      simp only [time_tickAdd]
      by_cases h1 : b ≤ l ∨ u ≤ a
      · simp only [h1, ↓reduceIte, TimeM.time_pure]
        omega
      · by_cases h2 : l ≤ a ∧ b ≤ u
        · simp only [h1, h2, and_self, ↓reduceIte]
          have hcol := time_collectAllM_le ht c tail hoc
          have hfilt := rangeFilter_eq_self_of_subset hc_enc h2
          rw [hfilt, length_toList]
          omega
        · simp only [h1, h2, ↓reduceIte]
          have hbd := one_le_bdryCount_of_partial h1 h2
          have hrec := hc_ih a b tail hc_enc
          have hmul : bdryCount l u a b * (first.height - 1) + 1 ≤
              bdryCount l u a b * first.height := by
            have hstep : bdryCount l u a b * (first.height - 1) + bdryCount l u a b =
                bdryCount l u a b * first.height := by
              obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : first.height ≠ 0)
              rw [hm, Nat.succ_sub_one, Nat.mul_succ]
            omega
          have hscale := Nat.mul_le_mul_left (6 * t) hmul
          omega
    have hloop :
        ∀ (curLo : Bound α) (cur : AugBPlusTree α M)
          (rs : List (AugBranch α M (AugBPlusTree α M))) (a : List α),
          BPlusTree.Separated (.node cur.toBPlusTree (toBPlusTreeRest rs)) →
          (∀ c ∈ (BPlusTree.node cur.toBPlusTree (toBPlusTreeRest rs)).children,
            BPlusTree.Occupied t c) →
          (∀ x ∈ cur.toList ++ rs.flatMap fun b ↦ b.child.toList,
            curLo ≤ Bound.ofKey x ∧ Bound.ofKey x < hi) →
          (∀ a' b' tl', (∀ x ∈ cur.toList, a' ≤ Bound.ofKey x ∧ Bound.ofKey x < b') →
            (enumerateRangeM l u a' b' cur tl').time ≤
              6 * t * (bdryCount l u a' b' * (first.height - 1) + 1) +
                6 * (rangeFilter l u cur.toList).length) →
          (∀ b ∈ rs, ∀ a' c' tl',
            (∀ x ∈ b.child.toList, a' ≤ Bound.ofKey x ∧ Bound.ofKey x < c') →
            (enumerateRangeM l u a' c' b.child tl').time ≤
              6 * t * (bdryCount l u a' c' * (first.height - 1) + 1) +
                6 * (rangeFilter l u b.child.toList).length) →
          (enumerateChildrenM l u curLo cur rs hi a).time ≤
            2 * rs.length + 2 + 6 * t * (bdryCount l u curLo hi * first.height) +
              6 * (rangeFilter l u (cur.toList ++ rs.flatMap fun b ↦ b.child.toList)).length := by
      intro curLo cur rs
      induction rs generalizing curLo cur with
      | nil =>
        intro a _ hocc' henc' hcur _
        have hcur_enc : ∀ x ∈ cur.toList, curLo ≤ Bound.ofKey x ∧ Bound.ofKey x < hi := by
          simpa using henc'
        have h := hstep_bound cur curLo hi a (hocc' _ List.mem_cons_self) hcur_enc hcur
        rw [enumerateChildrenM]
        simpa using h
      | cons b tl iht =>
        intro a hsep' hocc' henc' hcur hr
        have hbnds := sep_branch_bounds ht hsep' hocc' henc'
        rcases hbnds with ⟨hlo_lt, hsep_lt, hcur_enc, htail_enc⟩
        have hocc_tail : ∀ c ∈ (BPlusTree.node b.child.toBPlusTree (toBPlusTreeRest tl)).children,
            BPlusTree.Occupied t c := by
          intro c hc
          apply hocc'
          simp only [BPlusTree.children, toBPlusTreeRest_cons, List.map_cons, List.mem_cons] at hc ⊢
          exact Or.inr hc
        have htail := iht (Bound.ofKey b.sep) b.child a hsep'.tail hocc_tail htail_enc
          (hr b (List.mem_cons_self ..)) (fun d hd ↦ hr d (List.mem_cons_of_mem _ hd))
        have hpart := hstep_bound cur curLo (Bound.ofKey b.sep)
          (enumerateChildrenM l u (Bound.ofKey b.sep) b.child tl hi a).ret
          (hocc' _ List.mem_cons_self) hcur_enc hcur
        have hbd_split := bdryCount_split_le l u hlo_lt hsep_lt
        have hscale :
            6 * t * (bdryCount l u curLo (Bound.ofKey b.sep) * first.height) +
              6 * t * (bdryCount l u (Bound.ofKey b.sep) hi * first.height) ≤
              6 * t * (bdryCount l u curLo hi * first.height) := by
          rw [← Nat.mul_add, ← Nat.add_mul]
          exact Nat.mul_le_mul_left (6 * t) (Nat.mul_le_mul_right first.height hbd_split)
        rw [enumerateChildrenM]
        simp only [TimeM.time_bind, List.length_cons, List.flatMap_cons,
          ← List.append_assoc, rangeFilter_append, List.length_append, Nat.mul_add]
        simp only [rangeFilter_append, List.length_append, Nat.mul_add] at htail
        omega
    have hnode := hloop lo first rest acc hsep ho (by simpa using henc) hfirst_ih hrest_ih
    have hht : (node firstAgg first rest).height = first.height + 1 := hb.height_node
    simp only [width_node] at hw
    rw [enumerateRangeM, time_tickAdd, toList_node, hht, Nat.add_sub_cancel, Nat.mul_add,
      Nat.mul_one]
    omega
termination_by tr => sizeOf tr

/-- Time bound for `AugBPlusTree.enumerateM`: at most `(12 * t) * h + 6 * k = (6 * B) * h + 6 * k`
operations, where `k = |X ∩ [l, u)|` (Theorem 5.2, `O(h + k)` time under bounded page size). -/
theorem time_enumerateM_le [AddMonoid M] {t : ℕ} {φ : α → M} {tr : AugBPlusTree α M}
    (h : tr.IsWF t φ) (l u : Bound α) :
    (enumerateM l u tr).time ≤ 12 * t * tr.height + 6 * (rangeSlice tr.toFinset l u).card := by
  have ht : 2 ≤ t := h.bptree.two_le
  have hpos : 1 ≤ tr.height := tr.height_pos
  unfold enumerateM
  by_cases hlu : u ≤ l
  · simp only [hlu, ↓reduceIte, time_tickAdd, TimeM.time_pure, add_zero]
    have : 1 ≤ 12 * t := by omega
    have := Nat.mul_le_mul_left (12 * t) hpos
    omega
  · simp only [hlu, ↓reduceIte]
    have h1 := time_enumerateRangeM_le ht l u tr ⊥ ⊤ [] h.bptree.width_le
      h.bptree.occupied_of_mem_children h.bptree.balanced h.bptree.separated
      (fun x _ ↦ ⟨bot_le, Bound.ofKey_lt_top x⟩)
    have hbd := bdryCount_le_two l u (⊥ : Bound α) (⊤ : Bound α)
    have h2 : bdryCount l u (⊥ : Bound α) (⊤ : Bound α) * (tr.height - 1) + 1 ≤
        2 * tr.height := by
      have : bdryCount l u (⊥ : Bound α) (⊤ : Bound α) * (tr.height - 1) ≤
          2 * (tr.height - 1) := Nat.mul_le_mul_right _ hbd
      omega
    have h3 : 6 * t * (bdryCount l u (⊥ : Bound α) (⊤ : Bound α) * (tr.height - 1) + 1) ≤
        6 * t * (2 * tr.height) := Nat.mul_le_mul_left (6 * t) h2
    have h4 : 6 * t * (2 * tr.height) = 12 * t * tr.height := by ring
    have hlen : (rangeFilter l u tr.toList).length = (rangeSlice tr.toFinset l u).card := by
      rw [rangeFilter_toList_eq_sort_rangeSlice h.bptree.sorted l u, Finset.length_sort]
    omega

end EnumerateQuery

end AugBPlusTree

end Papers.arxiv_2603_19820
