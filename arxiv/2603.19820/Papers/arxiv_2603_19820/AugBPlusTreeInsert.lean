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

public import CslibFrontier.DataStructure.BPlusTree.Insert
public import Papers.arxiv_2603_19820.AugBPlusTreeRange

/-!
# Aggregate-Augmented B+-Trees: Dynamic Insertion and Shared Update Splitters

Formalization of dynamic `Insert(x)` and shared aggregate-aware leaf/node splitters on
aggregate-augmented B+-trees for Theorem 5.2 (`thm:bptree-rsos`) of Elvio G. Amparore,
*"Range-Based Set Reconciliation via Range-Summarizable Order-Statistics Stores"*
(`arXiv:2603.19820`).

Insertion mirrors `Cslib.DataStructure.BPlusTree.insert` branch-for-branch while recomputing
cached `RangeAggregate M` values bottom-up along the modified root-to-leaf path in `O(B h)` time
(`B = 2 * t`), summing only cached child aggregates at internal nodes without descending into
untouched siblings.

## Main definitions

- `AugBPlusTree.aggListM`, `AugBPlusTree.aggBranchesM`: timed leaf and branch aggregate sums.
- `AugBPlusTree.insertKeyLeafM`, `AugBPlusTree.deleteKeyLeafM`: timed leaf key insertion/deletion
  matching `Cslib.SortedAssoc.{insertM, eraseM}`.
- `AugBPlusTree.AugInsertResult`, `AugBPlusTree.ofLeafM`, `AugBPlusTree.ofNodeM`: aggregate-aware
  leaf/node overflow splitters.
- `AugBPlusTree.insertOrSplitM`, `AugBPlusTree.insertRestM`, `AugBPlusTree.insertStoreM`: timed
  bottom-up insertion on aggregate-augmented B+-trees and stores.

## Main results

- `AugBPlusTree.toBPlusTree_insertStoreM`: homomorphism to `Cslib.DataStructure.BPlusTree.insert`.
- `AugBPlusTree.storeInv_insertStoreM`, `AugBPlusTree.toFinset_insertStoreM`: invariant
  preservation and exact set-insertion semantics.
- `AugBPlusTree.time_insertStoreM_le`: `≤ 10 * t * h` (`O(B h)`) insertion time bound.

## References

- E. G. Amparore, *Range-Based Set Reconciliation via Range-Summarizable Order-Statistics Stores*,
  arXiv:2603.19820 (2026), Section 5 (Theorem 5.2).
-/

public section

universe u v

namespace Papers.arxiv_2603_19820

open Cslib.Algorithms.Lean
open Cslib.DataStructure (BPlusTree)

namespace AugBPlusTree

variable {α : Type} {M : Type u}

/-! ### Timed leaf and branch aggregate helpers -/

section LeafBranchHelpers

/-- Compute `rangeAggregateList φ xs` in `xs.length + 1` ticks. -/
@[expose] def aggListM [AddMonoid M] (φ : α → M) : List α → TimeM ℕ (RangeAggregate M)
  | [] => tickAdd 1 (pure 0)
  | x :: xs =>
    tickAdd 1 <| Bind.bind (aggListM φ xs) fun a ↦
      pure (RangeAggregate.ofElem φ x + a)

/-- Correctness of `aggListM`. -/
theorem ret_aggListM [AddMonoid M] (φ : α → M) (xs : List α) :
    (aggListM φ xs).ret = rangeAggregateList φ xs := by
  induction xs with
  | nil => simp [aggListM]
  | cons x tl ih => simp [aggListM, ih]

/-- Exact time of `aggListM`. -/
theorem time_aggListM [AddMonoid M] (φ : α → M) (xs : List α) :
    (aggListM φ xs).time = xs.length + 1 := by
  induction xs with
  | nil => simp [aggListM]
  | cons x tl ih =>
    simp only [aggListM, time_tickAdd, TimeM.time_bind, TimeM.time_pure, add_zero,
      List.length_cons, ih]
    omega

/-- Sum the cached `agg` fields across a list of internal branches in `rs.length + 1` ticks
without descending into any child subtree. -/
@[expose] def aggBranchesM [AddMonoid M] :
    List (AugBranch α M (AugBPlusTree α M)) → TimeM ℕ (RangeAggregate M)
  | [] => tickAdd 1 (pure 0)
  | b :: rest =>
    tickAdd 1 <| Bind.bind (aggBranchesM rest) fun a ↦ pure (b.agg + a)

/-- Correctness of `aggBranchesM`. -/
theorem ret_aggBranchesM [AddMonoid M] (rs : List (AugBranch α M (AugBPlusTree α M))) :
    (aggBranchesM rs).ret = (rs.map fun b ↦ b.agg).sum := by
  induction rs with
  | nil => simp [aggBranchesM]
  | cons b tl ih => simp [aggBranchesM, ih]

/-- Exact time of `aggBranchesM`. -/
theorem time_aggBranchesM [AddMonoid M] (rs : List (AugBranch α M (AugBPlusTree α M))) :
    (aggBranchesM rs).time = rs.length + 1 := by
  induction rs with
  | nil => simp [aggBranchesM]
  | cons b tl ih =>
    simp only [aggBranchesM, time_tickAdd, TimeM.time_bind, TimeM.time_pure, add_zero,
      List.length_cons, ih]
    omega

/-- Summing cached branch aggregates equals the range aggregate of the concatenated child keys. -/
theorem sum_branch_agg_eq_rangeAggregateList [AddMonoid M] {φ : α → M}
    {rs : List (AugBranch α M (AugBPlusTree α M))}
    (hba : ∀ b ∈ rs, b.agg = rangeAggregateList φ b.child.toList) :
    (rs.map fun b ↦ b.agg).sum = rangeAggregateList φ (rs.flatMap fun b ↦ b.child.toList) := by
  induction rs with
  | nil => simp
  | cons b tl ih =>
    rw [List.map_cons, List.sum_cons, List.flatMap_cons, rangeAggregateList_append,
      hba b (List.mem_cons_self ..), ih (fun d hd ↦ hba d (List.mem_cons_of_mem _ hd))]

/-- Convert a list of keys into an association list with `Unit` values, matching
`AugBPlusTree.toBPlusTree (.leaf entries)`. -/
@[expose] def toUnitAssoc (xs : List α) : List (α × Unit) :=
  xs.map fun k ↦ (k, ())

/-- `toUnitAssoc` distributes over list append. -/
@[simp] theorem toUnitAssoc_append (xs ys : List α) :
    toUnitAssoc (xs ++ ys) = toUnitAssoc xs ++ toUnitAssoc ys :=
  List.map_append

/-- Timed ordered insertion of key `x` into a leaf's key list, matching
`Cslib.SortedAssoc.insertM`. -/
@[expose] def insertKeyLeafM [LinearOrder α] (x : α) : List α → TimeM ℕ (List α)
  | [] => tickAdd 1 (pure [x])
  | y :: ys =>
    tickAdd 2 <|
      if x ≤ y then
        if y ≤ x then pure (x :: ys)
        else pure (x :: y :: ys)
      else
        Bind.bind (insertKeyLeafM x ys) fun tl ↦ pure (y :: tl)

/-- Homomorphism: `insertKeyLeafM` induces `Cslib.SortedAssoc.insert` on unit association lists. -/
theorem toUnitAssoc_insertKeyLeafM [LinearOrder α] (x : α) (xs : List α) :
    toUnitAssoc (insertKeyLeafM x xs).ret = Cslib.SortedAssoc.insert x () (toUnitAssoc xs) := by
  rw [← Cslib.SortedAssoc.idRun_insertM]
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    by_cases h1 : x ≤ y
    · by_cases h2 : y ≤ x <;>
        simp only [insertKeyLeafM, toUnitAssoc, ret_tickAdd, TimeM.ret_pure,
          Cslib.SortedAssoc.insertM, Cslib.SortedAssoc.leI, Id.run_bind, Id.run_pure,
          decide_eq_true_eq, h1, h2, ↓reduceIte, List.map_cons]
    · simp only [insertKeyLeafM, toUnitAssoc, ret_tickAdd, TimeM.ret_bind, TimeM.ret_pure,
        Cslib.SortedAssoc.insertM, Cslib.SortedAssoc.leI, Id.run_bind, Id.run_pure,
        decide_eq_true_eq, h1, ↓reduceIte, List.map_cons]
      exact congrArg ((y, ()) :: ·) ih

/-- Length growth bound for `insertKeyLeafM`. -/
theorem length_insertKeyLeafM_le [LinearOrder α] (x : α) (xs : List α) :
    (insertKeyLeafM x xs).ret.length ≤ xs.length + 1 := by
  induction xs with
  | nil => simp [insertKeyLeafM]
  | cons y ys ih =>
    by_cases h1 : x ≤ y
    · by_cases h2 : y ≤ x <;>
        simp only [insertKeyLeafM, ret_tickAdd, TimeM.ret_pure, h1, h2, ↓reduceIte,
          List.length_cons] <;>
        omega
    · simp only [insertKeyLeafM, ret_tickAdd, TimeM.ret_bind, TimeM.ret_pure, h1, ↓reduceIte,
        List.length_cons]
      omega

/-- Time bound for `insertKeyLeafM`. -/
theorem time_insertKeyLeafM_le [LinearOrder α] (x : α) (xs : List α) :
    (insertKeyLeafM x xs).time ≤ 2 * xs.length + 1 := by
  induction xs with
  | nil => simp [insertKeyLeafM]
  | cons y ys ih =>
    by_cases h1 : x ≤ y
    · by_cases h2 : y ≤ x <;>
        simp only [insertKeyLeafM, time_tickAdd, TimeM.time_pure, h1, h2, ↓reduceIte,
          List.length_cons] <;>
        omega
    · simp only [insertKeyLeafM, time_tickAdd, TimeM.time_bind, TimeM.time_pure, add_zero, h1,
        ↓reduceIte,
        List.length_cons]
      omega

/-- Timed ordered deletion of key `x` from a leaf's key list, matching
`Cslib.SortedAssoc.eraseM`. -/
@[expose] def deleteKeyLeafM [LinearOrder α] (x : α) : List α → TimeM ℕ (List α)
  | [] => tickAdd 1 (pure [])
  | y :: ys =>
    tickAdd 2 <|
      if x ≤ y then
        if y ≤ x then pure ys
        else pure (y :: ys)
      else
        Bind.bind (deleteKeyLeafM x ys) fun tl ↦ pure (y :: tl)

/-- Homomorphism: `deleteKeyLeafM` induces `Cslib.SortedAssoc.eraseM` on unit association lists. -/
theorem toUnitAssoc_deleteKeyLeafM [LinearOrder α] (x : α) (xs : List α) :
    toUnitAssoc (deleteKeyLeafM x xs).ret =
      Id.run (Cslib.SortedAssoc.eraseM Cslib.SortedAssoc.leI x (toUnitAssoc xs)) := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    by_cases h1 : x ≤ y
    · by_cases h2 : y ≤ x <;>
        simp only [deleteKeyLeafM, toUnitAssoc, ret_tickAdd, TimeM.ret_pure,
          Cslib.SortedAssoc.eraseM, Cslib.SortedAssoc.leI, Id.run_bind, Id.run_pure,
          decide_eq_true_eq, h1, h2, ↓reduceIte, List.map_cons]
    · simp only [deleteKeyLeafM, toUnitAssoc, ret_tickAdd, TimeM.ret_bind, TimeM.ret_pure,
        Cslib.SortedAssoc.eraseM, Cslib.SortedAssoc.leI, Id.run_bind, Id.run_pure,
        decide_eq_true_eq, h1, ↓reduceIte, List.map_cons]
      exact congrArg ((y, ()) :: ·) ih

/-- Length non-increase bound for `deleteKeyLeafM`. -/
theorem length_deleteKeyLeafM_le [LinearOrder α] (x : α) (xs : List α) :
    (deleteKeyLeafM x xs).ret.length ≤ xs.length := by
  induction xs with
  | nil => simp [deleteKeyLeafM]
  | cons y ys ih =>
    by_cases h1 : x ≤ y
    · by_cases h2 : y ≤ x <;>
        simp only [deleteKeyLeafM, ret_tickAdd, TimeM.ret_pure, h1, h2, ↓reduceIte,
          List.length_cons] <;>
        omega
    · simp only [deleteKeyLeafM, ret_tickAdd, TimeM.ret_bind, TimeM.ret_pure, h1, ↓reduceIte,
        List.length_cons]
      omega

/-- Time bound for `deleteKeyLeafM`. -/
theorem time_deleteKeyLeafM_le [LinearOrder α] (x : α) (xs : List α) :
    (deleteKeyLeafM x xs).time ≤ 2 * xs.length + 1 := by
  induction xs with
  | nil => simp [deleteKeyLeafM]
  | cons y ys ih =>
    by_cases h1 : x ≤ y
    · by_cases h2 : y ≤ x <;>
        simp only [deleteKeyLeafM, time_tickAdd, TimeM.time_pure, h1, h2, ↓reduceIte,
          List.length_cons] <;>
        omega
    · simp only [deleteKeyLeafM, time_tickAdd, TimeM.time_bind, TimeM.time_pure, add_zero, h1,
        ↓reduceIte,
        List.length_cons]
      omega

end LeafBranchHelpers

/-! ### Aggregate-aware insertion result and overflow splitters -/

section InsertResult

/-- Result of inserting into or repairing a subtree: either a single subtree with its cached
aggregate, or an overflow split into two subtrees with their cached aggregates and separating key.
Mirrors `Cslib.DataStructure.BPlusTree.InsertResult`. -/
inductive AugInsertResult (α : Type) (M : Type u) : Type u where
  /-- Single subtree carrying its cached total aggregate. -/
  | tree (agg : RangeAggregate M) (tr : AugBPlusTree α M)
  /-- Overflow split into left and right subtrees separated by `sep`. -/
  | split (leftAgg : RangeAggregate M) (left : AugBPlusTree α M)
      (sep : α) (rightAgg : RangeAggregate M) (right : AugBPlusTree α M)

namespace AugInsertResult

/-- Forget cached aggregates to obtain a `BPlusTree.InsertResult`. -/
@[expose] def toBPlusResult : AugInsertResult α M → BPlusTree.InsertResult α Unit
  | .tree _ tr => .tree tr.toBPlusTree
  | .split _ l s _ r => .split l.toBPlusTree s r.toBPlusTree

/-- Cache validity invariant on an `AugInsertResult`. -/
@[expose] def Valid [AddMonoid M] (φ : α → M) : AugInsertResult α M → Prop
  | .tree a tr => a = rangeAggregateList φ tr.toList ∧ CacheValid φ tr
  | .split la l _ ra r =>
    la = rangeAggregateList φ l.toList ∧ CacheValid φ l ∧
      ra = rangeAggregateList φ r.toList ∧ CacheValid φ r

/-- Place a subtree result before `rest`, yielding the updated `(firstAgg, first, rest)`. -/
@[expose] def withRest : AugInsertResult α M → List (AugBranch α M (AugBPlusTree α M)) →
    RangeAggregate M × AugBPlusTree α M × List (AugBranch α M (AugBPlusTree α M))
  | .tree a c, rest => (a, c, rest)
  | .split la l s ra r, rest => (la, l, ⟨s, ra, r⟩ :: rest)

/-- Promote a root result to a top-level `AugBPlusStore`, growing a new root on overflow. -/
def toStore [AddMonoid M] : AugInsertResult α M → AugBPlusStore α M
  | .tree a tr => ⟨a, tr⟩
  | .split la l s ra r => ⟨la + ra, .node la l [⟨s, ra, r⟩]⟩

/-- `toBPlusResult` on a single-subtree result. -/
@[simp] theorem toBPlusResult_tree (a : RangeAggregate M) (tr : AugBPlusTree α M) :
    (tree a tr).toBPlusResult = .tree tr.toBPlusTree := rfl

/-- `toBPlusResult` on a split result. -/
@[simp] theorem toBPlusResult_split (la : RangeAggregate M) (l : AugBPlusTree α M) (s : α)
    (ra : RangeAggregate M) (r : AugBPlusTree α M) :
    (split la l s ra r).toBPlusResult = .split l.toBPlusTree s r.toBPlusTree := rfl

/-- Constructor for `Valid` on a split result. -/
theorem valid_split [AddMonoid M] {φ : α → M} {la : RangeAggregate M} {l : AugBPlusTree α M}
    {s : α} {ra : RangeAggregate M} {r : AugBPlusTree α M}
    (hla : la = rangeAggregateList φ l.toList) (hcl : CacheValid φ l)
    (hra : ra = rangeAggregateList φ r.toList) (hcr : CacheValid φ r) :
    (split la l s ra r).Valid φ :=
  ⟨hla, hcl, hra, hcr⟩

/-- `withRest` on a single-subtree result. -/
@[simp] theorem withRest_tree (a : RangeAggregate M) (c : AugBPlusTree α M)
    (rest : List (AugBranch α M (AugBPlusTree α M))) :
    (tree a c).withRest rest = (a, c, rest) := rfl

/-- `withRest` on a split result. -/
@[simp] theorem withRest_split (la : RangeAggregate M) (l : AugBPlusTree α M) (s : α)
    (ra : RangeAggregate M) (r : AugBPlusTree α M)
    (rest : List (AugBranch α M (AugBPlusTree α M))) :
    (split la l s ra r).withRest rest = (la, l, ⟨s, ra, r⟩ :: rest) := rfl

/-- Homomorphism: `withRest` commutes with `toBPlusTree` and `toBPlusTreeRest`. -/
theorem toBPlusTree_withRest (res : AugInsertResult α M)
    (rest : List (AugBranch α M (AugBPlusTree α M))) :
    (res.withRest rest).2.1.toBPlusTree = (res.toBPlusResult.withRest (toBPlusTreeRest rest)).1 ∧
      toBPlusTreeRest (res.withRest rest).2.2 =
        (res.toBPlusResult.withRest (toBPlusTreeRest rest)).2 := by
  cases res <;> simp [withRest, toBPlusResult, BPlusTree.InsertResult.withRest]

/-- `withRest` adds at most one branch to `rest`. -/
theorem length_withRest_le (res : AugInsertResult α M)
    (rest : List (AugBranch α M (AugBPlusTree α M))) :
    (res.withRest rest).2.2.length ≤ rest.length + 1 := by
  cases res <;> simp [withRest]

/-- Homomorphism: `toStore` agrees with `BPlusTree.InsertResult.toTree`. -/
theorem toBPlusTree_toStore [AddMonoid M] (res : AugInsertResult α M) :
    res.toStore.tree.toBPlusTree = res.toBPlusResult.toTree := by
  cases res <;> simp [toStore, toBPlusResult, BPlusTree.InsertResult.toTree]

/-- `toStore` preserves cache validity and exact `rootAgg`. -/
theorem valid_toStore [AddMonoid M] {φ : α → M} {res : AugInsertResult α M}
    (hv : res.Valid φ) :
    CacheValid φ res.toStore.tree ∧
      res.toStore.rootAgg = rangeAggregateList φ res.toStore.tree.toList := by
  cases res with
  | tree a tr =>
    exact ⟨hv.2, hv.1⟩
  | split la l s ra r =>
    rcases hv with ⟨hla, hcl, hra, hcr⟩
    refine ⟨.node hla hcl (by simpa using hra) (by simpa using hcr), ?_⟩
    simp [toStore, toList_node, rangeAggregateList_append, hla, hra]

end AugInsertResult

/-- Timed leaf constructor with overflow splitting, mirroring `BPlusTree.InsertResult.ofLeaf`. -/
def ofLeafM [AddMonoid M] (t : ℕ) (φ : α → M) (entries : List α) :
    TimeM ℕ (AugInsertResult α M) :=
  tickAdd 1 <|
    if entries.length ≤ 2 * t - 1 then
      Bind.bind (aggListM φ entries) fun a ↦ pure (.tree a (.leaf entries))
    else
      match entries.drop t with
      | [] => Bind.bind (aggListM φ entries) fun a ↦ pure (.tree a (.leaf entries))
      | p :: right =>
        Bind.bind (aggListM φ (entries.take t)) fun la ↦
          Bind.bind (aggListM φ (p :: right)) fun ra ↦
            pure (.split la (.leaf (entries.take t)) p ra (.leaf (p :: right)))

/-- Homomorphism: `ofLeafM` agrees with `BPlusTree.InsertResult.ofLeaf`. -/
theorem toBPlusResult_ofLeafM [AddMonoid M] (t : ℕ) (φ : α → M) (entries : List α) :
    (ofLeafM t φ entries).ret.toBPlusResult =
      BPlusTree.InsertResult.ofLeaf t (toUnitAssoc entries) := by
  unfold ofLeafM BPlusTree.InsertResult.ofLeaf
  simp only [ret_tickAdd, toUnitAssoc, List.length_map, ← List.map_drop, ← List.map_take]
  split_ifs
  · simp [AugInsertResult.toBPlusResult]
  · cases entries.drop t with
    | nil => simp [AugInsertResult.toBPlusResult]
    | cons p right =>
      simp [AugInsertResult.toBPlusResult]

/-- `ofLeafM` always produces a cache-valid `AugInsertResult`. -/
theorem valid_ofLeafM [AddMonoid M] (t : ℕ) (φ : α → M) (entries : List α) :
    (ofLeafM t φ entries).ret.Valid φ := by
  unfold ofLeafM
  simp only [ret_tickAdd]
  split_ifs
  · simp [AugInsertResult.Valid, ret_aggListM, CacheValid.leaf]
  · cases entries.drop t with
    | nil => simp [AugInsertResult.Valid, ret_aggListM, CacheValid.leaf]
    | cons p right =>
      simp [AugInsertResult.Valid, ret_aggListM, CacheValid.leaf]

/-- Time bound for `ofLeafM`: at most `entries.length + 4` ticks. -/
theorem time_ofLeafM_le [AddMonoid M] (t : ℕ) (φ : α → M) (entries : List α) :
    (ofLeafM t φ entries).time ≤ entries.length + 4 := by
  unfold ofLeafM
  simp only [time_tickAdd]
  split_ifs
  · simp only [TimeM.time_bind, TimeM.time_pure, add_zero, time_aggListM]
    omega
  · cases hdrop : entries.drop t with
    | nil =>
      simp only [TimeM.time_bind, TimeM.time_pure, add_zero, time_aggListM]
      omega
    | cons p right =>
      have hlen : (entries.take t).length + (p :: right).length = entries.length := by
        rw [← hdrop, ← List.length_append, List.take_append_drop]
      simp only [TimeM.time_bind, TimeM.time_pure, add_zero, time_aggListM]
      omega

/-- Timed internal-node constructor with overflow splitting, summing only cached child aggregates
in `O(rest.length)` time and mirroring `BPlusTree.InsertResult.ofNode`. -/
def ofNodeM [AddMonoid M] (t : ℕ) (firstAgg : RangeAggregate M) (first : AugBPlusTree α M)
    (rest : List (AugBranch α M (AugBPlusTree α M))) :
    TimeM ℕ (AugInsertResult α M) :=
  tickAdd 1 <|
    if rest.length ≤ 2 * t - 1 then
      Bind.bind (aggBranchesM rest) fun ra ↦
        pure (.tree (firstAgg + ra) (.node firstAgg first rest))
    else
      match rest.drop t with
      | [] =>
        Bind.bind (aggBranchesM rest) fun ra ↦
          pure (.tree (firstAgg + ra) (.node firstAgg first rest))
      | b :: right =>
        Bind.bind (aggBranchesM (rest.take t)) fun lra ↦
          Bind.bind (aggBranchesM right) fun rra ↦
            pure (.split (firstAgg + lra) (.node firstAgg first (rest.take t))
              b.sep (b.agg + rra) (.node b.agg b.child right))

private theorem toBPlusTreeRest_take (n : ℕ) (rs : List (AugBranch α M (AugBPlusTree α M))) :
    toBPlusTreeRest (rs.take n) = (toBPlusTreeRest rs).take n := by
  simp [toBPlusTreeRest_eq_map, List.map_take]

private theorem toBPlusTreeRest_drop (n : ℕ) (rs : List (AugBranch α M (AugBPlusTree α M))) :
    toBPlusTreeRest (rs.drop n) = (toBPlusTreeRest rs).drop n := by
  simp [toBPlusTreeRest_eq_map, List.map_drop]

/-- Homomorphism: `ofNodeM` agrees with `BPlusTree.InsertResult.ofNode`. -/
theorem toBPlusResult_ofNodeM [AddMonoid M] (t : ℕ) (firstAgg : RangeAggregate M)
    (first : AugBPlusTree α M) (rest : List (AugBranch α M (AugBPlusTree α M))) :
    (ofNodeM t firstAgg first rest).ret.toBPlusResult =
      BPlusTree.InsertResult.ofNode t first.toBPlusTree (toBPlusTreeRest rest) := by
  unfold ofNodeM BPlusTree.InsertResult.ofNode
  simp only [ret_tickAdd, length_toBPlusTreeRest, ← toBPlusTreeRest_drop, ← toBPlusTreeRest_take]
  split_ifs
  · simp [AugInsertResult.toBPlusResult]
  · cases rest.drop t with
    | nil => simp [AugInsertResult.toBPlusResult]
    | cons b right =>
      simp [AugInsertResult.toBPlusResult]

/-- `ofNodeM` preserves cache validity. -/
theorem valid_ofNodeM [AddMonoid M] (t : ℕ) {φ : α → M}
    {firstAgg : RangeAggregate M} {first : AugBPlusTree α M}
    {rest : List (AugBranch α M (AugBPlusTree α M))}
    (hfa : firstAgg = rangeAggregateList φ first.toList)
    (hcf : CacheValid φ first)
    (hba : ∀ b ∈ rest, b.agg = rangeAggregateList φ b.child.toList)
    (hcr : ∀ b ∈ rest, CacheValid φ b.child) :
    (ofNodeM t firstAgg first rest).ret.Valid φ := by
  unfold ofNodeM
  simp only [ret_tickAdd]
  split_ifs
  · simp only [TimeM.ret_bind, TimeM.ret_pure, AugInsertResult.Valid, ret_aggBranchesM, toList_node,
      rangeAggregateList_append]
    exact ⟨by rw [hfa, sum_branch_agg_eq_rangeAggregateList hba], .node hfa hcf hba hcr⟩
  · cases hdrop : rest.drop t with
    | nil =>
      simp only [TimeM.ret_bind, TimeM.ret_pure, AugInsertResult.Valid, ret_aggBranchesM,
        toList_node,
        rangeAggregateList_append]
      exact ⟨by rw [hfa, sum_branch_agg_eq_rangeAggregateList hba], .node hfa hcf hba hcr⟩
    | cons b right =>
      have htake_mem : ∀ d ∈ rest.take t, d ∈ rest := fun d hd ↦ List.mem_of_mem_take hd
      have hb_mem : b ∈ rest := List.mem_of_mem_drop (hdrop ▸ List.mem_cons_self ..)
      have hright_mem : ∀ d ∈ right, d ∈ rest := fun d hd ↦
        List.mem_of_mem_drop (hdrop ▸ List.mem_cons_of_mem _ hd)
      have hba_take : ∀ d ∈ rest.take t, d.agg = rangeAggregateList φ d.child.toList :=
        fun d hd ↦ hba d (htake_mem d hd)
      have hba_right : ∀ d ∈ right, d.agg = rangeAggregateList φ d.child.toList :=
        fun d hd ↦ hba d (hright_mem d hd)
      simp only [TimeM.ret_bind, TimeM.ret_pure, AugInsertResult.Valid, ret_aggBranchesM,
        toList_node,
        rangeAggregateList_append]
      exact ⟨by rw [hfa, sum_branch_agg_eq_rangeAggregateList hba_take],
        .node hfa hcf hba_take (fun d hd ↦ hcr d (htake_mem d hd)),
        by rw [hba b hb_mem, sum_branch_agg_eq_rangeAggregateList hba_right],
        .node (hba b hb_mem) (hcr b hb_mem) hba_right (fun d hd ↦ hcr d (hright_mem d hd))⟩

/-- Time bound for `ofNodeM`: at most `rest.length + 4` ticks. -/
theorem time_ofNodeM_le [AddMonoid M] (t : ℕ) (firstAgg : RangeAggregate M)
    (first : AugBPlusTree α M) (rest : List (AugBranch α M (AugBPlusTree α M))) :
    (ofNodeM t firstAgg first rest).time ≤ rest.length + 4 := by
  unfold ofNodeM
  simp only [time_tickAdd]
  split_ifs
  · simp only [TimeM.time_bind, TimeM.time_pure, add_zero, time_aggBranchesM]
    omega
  · cases hdrop : rest.drop t with
    | nil =>
      simp only [TimeM.time_bind, TimeM.time_pure, add_zero, time_aggBranchesM]
      omega
    | cons b right =>
      have hlen : (rest.take t).length + (b :: right).length = rest.length := by
        rw [← hdrop, ← List.length_append, List.take_append_drop]
      simp only [TimeM.time_bind, TimeM.time_pure, add_zero, time_aggBranchesM,
        List.length_cons] at hlen ⊢
      omega

end InsertResult

/-! ### Timed bottom-up insertion (`O(B h)` time, Theorem 5.2) -/

/-- Universe-polymorphic sequential composition for `TimeM ℕ` across distinct value universes. -/
@[expose] def bindM {β : Type u} {γ : Type v} (m : TimeM ℕ β) (f : β → TimeM ℕ γ) : TimeM ℕ γ :=
  ⟨(f m.ret).ret, m.time + (f m.ret).time⟩

/-- Return value of `AugBPlusTree.bindM`. -/
@[simp] theorem ret_bindM {β : Type u} {γ : Type v} (m : TimeM ℕ β) (f : β → TimeM ℕ γ) :
    (bindM m f).ret = (f m.ret).ret := rfl

/-- Time cost of `AugBPlusTree.bindM`. -/
@[simp] theorem time_bindM {β : Type u} {γ : Type v} (m : TimeM ℕ β) (f : β → TimeM ℕ γ) :
    (bindM m f).time = m.time + (f m.ret).time := rfl

section Insertion

variable [LinearOrder α] [AddMonoid M]

mutual
/-- Timed bottom-up insertion into an aggregate-augmented subtree, returning an `AugInsertResult`
carrying updated cached aggregates. Mirrors `BPlusTree.insertOrSplitM`. -/
def insertOrSplitM (t : ℕ) (φ : α → M) (k : α) :
    AugBPlusTree α M → TimeM ℕ (AugInsertResult α M)
  | .leaf entries =>
    tickAdd 1 <| bindM (insertKeyLeafM k entries) fun es' ↦ ofLeafM t φ es'
  | .node firstAgg first rest =>
    tickAdd 1 <|
      Bind.bind (insertRestM t φ k rest) fun o ↦
        match o with
        | some rest' => ofNodeM t firstAgg first rest'
        | none =>
          Bind.bind (insertOrSplitM t φ k first) fun res ↦
            let p := res.withRest rest
            ofNodeM t p.1 p.2.1 p.2.2
termination_by tr => sizeOf tr

/-- Timed insertion among the branches of an internal node, scanning separators left-to-right and
descending into at most one child. Mirrors `BPlusTree.insertRestM`. -/
def insertRestM (t : ℕ) (φ : α → M) (k : α) :
    List (AugBranch α M (AugBPlusTree α M)) →
    TimeM ℕ (Option (List (AugBranch α M (AugBPlusTree α M))))
  | [] => tickAdd 1 (pure none)
  | b :: rest =>
    tickAdd 2 <|
      if b.sep ≤ k then
        Bind.bind (insertRestM t φ k rest) fun o ↦
          match o with
          | some rest' => pure (some (b :: rest'))
          | none =>
            Bind.bind (insertOrSplitM t φ k b.child) fun res ↦
              let p := res.withRest rest
              pure (some (⟨b.sep, p.1, p.2.1⟩ :: p.2.2))
      else
        pure none
termination_by rs => sizeOf rs
decreasing_by
  all_goals
    simp_wf
    have := sizeOf_child_lt_branch b
    omega
end

/-- Homomorphism: `insertOrSplitM` agrees with `BPlusTree.insertOrSplit` under `toBPlusTree`. -/
theorem toBPlusResult_insertOrSplitM (t : ℕ) (φ : α → M) (k : α) :
    ∀ tr : AugBPlusTree α M,
      (insertOrSplitM t φ k tr).ret.toBPlusResult =
        BPlusTree.insertOrSplit t k () tr.toBPlusTree
  | .leaf entries => by
    rw [insertOrSplitM, toBPlusTree_leaf, BPlusTree.insertOrSplit_leaf]
    simp only [ret_tickAdd, ret_bindM]
    rw [toBPlusResult_ofLeafM, toUnitAssoc_insertKeyLeafM]
    rfl
  | .node firstAgg first rest => by
    have hrest : ∀ rs : List (AugBranch α M (AugBPlusTree α M)),
        (∀ b ∈ rs, (insertOrSplitM t φ k b.child).ret.toBPlusResult =
          BPlusTree.insertOrSplit t k () b.child.toBPlusTree) →
        (insertRestM t φ k rs).ret.map toBPlusTreeRest =
          BPlusTree.insertRest t k () (toBPlusTreeRest rs) := by
      intro rs
      induction rs with
      | nil => intro _; simp [insertRestM]
      | cons b tl iht =>
        intro hih
        rw [insertRestM, ret_tickAdd, toBPlusTreeRest_cons, BPlusTree.insertRest_cons]
        by_cases hle : b.sep ≤ k
        · simp only [hle, ↓reduceIte, TimeM.ret_bind]
          have htl := iht (fun d hd ↦ hih d (List.mem_cons_of_mem _ hd))
          cases hrec : (insertRestM t φ k tl).ret with
          | some rest' =>
            rw [hrec] at htl
            simp only [Option.map_some] at htl
            rw [← htl]
            simp
          | none =>
            rw [hrec] at htl
            simp only [Option.map_none] at htl
            rw [← htl]
            have hbc := hih b (List.mem_cons_self ..)
            have hwr := AugInsertResult.toBPlusTree_withRest (insertOrSplitM t φ k b.child).ret tl
            simp only [TimeM.ret_bind, TimeM.ret_pure, Option.map_some, toBPlusTreeRest_cons,
              hwr.1, hwr.2, hbc]
        · simp [hle]
    have hih_r : ∀ b ∈ rest, (insertOrSplitM t φ k b.child).ret.toBPlusResult =
        BPlusTree.insertOrSplit t k () b.child.toBPlusTree := fun b hb ↦
      have _ := sizeOf_child_lt_of_mem hb
      toBPlusResult_insertOrSplitM t φ k b.child
    have hrm := hrest rest hih_r
    rw [insertOrSplitM, toBPlusTree_node, BPlusTree.insertOrSplit_node]
    simp only [ret_tickAdd, TimeM.ret_bind]
    cases hrec : (insertRestM t φ k rest).ret with
    | some rest' =>
      rw [hrec] at hrm
      simp only [Option.map_some] at hrm
      rw [← hrm, toBPlusResult_ofNodeM]
    | none =>
      rw [hrec] at hrm
      simp only [Option.map_none] at hrm
      rw [← hrm]
      have hih_f := toBPlusResult_insertOrSplitM t φ k first
      have hwr := AugInsertResult.toBPlusTree_withRest (insertOrSplitM t φ k first).ret rest
      simp only [TimeM.ret_bind]
      rw [toBPlusResult_ofNodeM, hwr.1, hwr.2, hih_f]
termination_by tr => sizeOf tr

/-- Cache validity preservation for `insertOrSplitM`. -/
theorem valid_insertOrSplitM (t : ℕ) (φ : α → M) (k : α) :
    ∀ tr : AugBPlusTree α M, CacheValid φ tr → (insertOrSplitM t φ k tr).ret.Valid φ
  | .leaf entries, _ => by
    rw [insertOrSplitM]
    simp only [ret_tickAdd, ret_bindM]
    exact valid_ofLeafM t φ _
  | .node firstAgg first rest, hc => by
    cases hc with
    | node hfa hcf hba hcr =>
      have hrest : ∀ rs : List (AugBranch α M (AugBPlusTree α M)),
          (∀ b ∈ rs, b.agg = rangeAggregateList φ b.child.toList) →
          (∀ b ∈ rs, CacheValid φ b.child) →
          (∀ b ∈ rs, (insertOrSplitM t φ k b.child).ret.Valid φ) →
          ∀ rest', (insertRestM t φ k rs).ret = some rest' →
            (∀ b ∈ rest', b.agg = rangeAggregateList φ b.child.toList) ∧
              (∀ b ∈ rest', CacheValid φ b.child) := by
        intro rs
        induction rs with
        | nil => intro _ _ _ _ h; simp [insertRestM] at h
        | cons b tl iht =>
          intro hba' hcr' hih rest' hret
          rw [insertRestM, ret_tickAdd] at hret
          by_cases hle : b.sep ≤ k
          · simp only [hle, ↓reduceIte, TimeM.ret_bind] at hret
            cases hrec : (insertRestM t φ k tl).ret with
            | some tl' =>
              rw [hrec] at hret
              simp only [TimeM.ret_pure, Option.some.injEq] at hret
              subst hret
              have ⟨h1, h2⟩ := iht (fun d hd ↦ hba' d (List.mem_cons_of_mem _ hd))
                (fun d hd ↦ hcr' d (List.mem_cons_of_mem _ hd))
                (fun d hd ↦ hih d (List.mem_cons_of_mem _ hd)) tl' hrec
              exact ⟨List.forall_mem_cons.mpr ⟨hba' b (List.mem_cons_self ..), h1⟩,
                List.forall_mem_cons.mpr ⟨hcr' b (List.mem_cons_self ..), h2⟩⟩
            | none =>
              rw [hrec] at hret
              simp only [TimeM.ret_bind, TimeM.ret_pure, Option.some.injEq] at hret
              subst hret
              have hvb := hih b (List.mem_cons_self ..)
              have hba_tl := fun d hd ↦ hba' d (List.mem_cons_of_mem _ hd)
              have hcr_tl := fun d hd ↦ hcr' d (List.mem_cons_of_mem _ hd)
              cases hres : (insertOrSplitM t φ k b.child).ret with
              | tree a c =>
                rw [hres] at hvb
                simp only [AugInsertResult.withRest]
                exact ⟨List.forall_mem_cons.mpr ⟨hvb.1, hba_tl⟩,
                  List.forall_mem_cons.mpr ⟨hvb.2, hcr_tl⟩⟩
              | split la l s ra r =>
                rw [hres] at hvb
                simp only [AugInsertResult.withRest]
                exact ⟨List.forall_mem_cons.mpr
                    ⟨hvb.1, List.forall_mem_cons.mpr ⟨hvb.2.2.1, hba_tl⟩⟩,
                  List.forall_mem_cons.mpr
                    ⟨hvb.2.1, List.forall_mem_cons.mpr ⟨hvb.2.2.2, hcr_tl⟩⟩⟩
          · simp [hle] at hret
      have hih_r : ∀ b ∈ rest, (insertOrSplitM t φ k b.child).ret.Valid φ := fun b hb ↦
        have _ := sizeOf_child_lt_of_mem hb
        valid_insertOrSplitM t φ k b.child (hcr b hb)
      rw [insertOrSplitM]
      simp only [ret_tickAdd, TimeM.ret_bind]
      cases hrec : (insertRestM t φ k rest).ret with
      | some rest' =>
        have ⟨h1, h2⟩ := hrest rest hba hcr hih_r rest' hrec
        exact valid_ofNodeM t hfa hcf h1 h2
      | none =>
        have hvf := valid_insertOrSplitM t φ k first hcf
        simp only [TimeM.ret_bind]
        cases hres : (insertOrSplitM t φ k first).ret with
        | tree a c =>
          rw [hres] at hvf
          exact valid_ofNodeM t hvf.1 hvf.2 hba hcr
        | split la l s ra r =>
          rw [hres] at hvf
          exact valid_ofNodeM t hvf.1 hvf.2.1
            (List.forall_mem_cons.mpr ⟨hvf.2.2.1, hba⟩)
            (List.forall_mem_cons.mpr ⟨hvf.2.2.2, hcr⟩)
termination_by tr => sizeOf tr

/-- Time bound for `insertOrSplitM`: at most `(10 * t) * tr.height` (`= 5 * B * h`) ticks. -/
theorem time_insertOrSplitM_le {t : ℕ} (ht : 2 ≤ t) (φ : α → M) (k : α) :
    ∀ tr : AugBPlusTree α M,
      tr.width ≤ 2 * t - 1 →
      (∀ c ∈ tr.toBPlusTree.children, BPlusTree.Occupied t c) →
      BPlusTree.Balanced tr.toBPlusTree →
      (insertOrSplitM t φ k tr).time ≤ 10 * t * tr.height
  | .leaf entries, hw, _, _ => by
    rw [insertOrSplitM, height_leaf, Nat.mul_one, time_tickAdd]
    simp only [time_bindM, width_leaf] at hw ⊢
    have h1 := time_insertKeyLeafM_le k entries
    have h2 := time_ofLeafM_le t φ (insertKeyLeafM k entries).ret
    have h3 := length_insertKeyLeafM_le k entries
    omega
  | .node firstAgg first rest, hw, ho, hb => by
    have hfirst_time : (insertOrSplitM t φ k first).time ≤ 10 * t * first.height := by
      have hof := ho first.toBPlusTree List.mem_cons_self
      exact time_insertOrSplitM_le ht φ k first hof.width_le
        (fun d hd ↦ hof.of_mem_children hd) hb.first
    have hrest_time : ∀ b ∈ rest, (insertOrSplitM t φ k b.child).time ≤ 10 * t * first.height := by
      intro b hb_mem
      have _ := sizeOf_child_lt_of_mem hb_mem
      have hmem : (b.sep, b.child.toBPlusTree) ∈ toBPlusTreeRest rest := by
        rw [toBPlusTreeRest_eq_map]; exact List.mem_map.mpr ⟨b, hb_mem, rfl⟩
      have hob := ho b.child.toBPlusTree (List.mem_cons_of_mem _ (List.mem_map_of_mem hmem))
      have hh : b.child.height = first.height := hb.height_of_mem_rest hmem
      rw [← hh]
      exact time_insertOrSplitM_le ht φ k b.child hob.width_le
        (fun d hd ↦ hob.of_mem_children hd) (hb.of_mem_rest hmem)
    have hloop : ∀ rs : List (AugBranch α M (AugBPlusTree α M)),
        (∀ b ∈ rs, (insertOrSplitM t φ k b.child).time ≤ 10 * t * first.height) →
        (match (insertRestM t φ k rs).ret with
          | some rest' =>
            (insertRestM t φ k rs).time ≤ 2 * rs.length + 1 + 10 * t * first.height ∧
              rest'.length ≤ rs.length + 1
          | none => (insertRestM t φ k rs).time ≤ 2 * rs.length + 1) := by
      intro rs
      induction rs with
      | nil => intro _; simp [insertRestM]
      | cons b tl iht =>
        intro hih
        rw [insertRestM]
        by_cases hle : b.sep ≤ k
        · simp only [hle, ↓reduceIte, ret_tickAdd, time_tickAdd, TimeM.ret_bind, TimeM.time_bind,
            List.length_cons]
          have htl := iht (fun d hd ↦ hih d (List.mem_cons_of_mem _ hd))
          cases hrec : (insertRestM t φ k tl).ret with
          | some tl' =>
            rw [hrec] at htl
            simp only [TimeM.ret_pure, TimeM.time_pure, add_zero, List.length_cons]
            omega
          | none =>
            rw [hrec] at htl
            have hbc := hih b (List.mem_cons_self ..)
            have hwr := AugInsertResult.length_withRest_le (insertOrSplitM t φ k b.child).ret tl
            simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.ret_pure, TimeM.time_pure, add_zero,
              List.length_cons]
            omega
        · simp only [hle, ↓reduceIte, ret_tickAdd, time_tickAdd, TimeM.ret_pure, TimeM.time_pure,
            add_zero, List.length_cons]
          omega
    have hrm := hloop rest hrest_time
    have hht : (node firstAgg first rest).height = first.height + 1 := hb.height_node
    simp only [width_node] at hw
    rw [insertOrSplitM, time_tickAdd, hht, Nat.mul_add, Nat.mul_one]
    simp only [TimeM.time_bind]
    cases hrec : (insertRestM t φ k rest).ret with
    | some rest' =>
      rw [hrec] at hrm
      dsimp only
      have hof := time_ofNodeM_le t firstAgg first rest'
      omega
    | none =>
      rw [hrec] at hrm
      simp only [TimeM.time_bind]
      have hwr := AugInsertResult.length_withRest_le (insertOrSplitM t φ k first).ret rest
      have hof := time_ofNodeM_le t ((insertOrSplitM t φ k first).ret.withRest rest).1
        ((insertOrSplitM t φ k first).ret.withRest rest).2.1
        ((insertOrSplitM t φ k first).ret.withRest rest).2.2
      omega
termination_by tr => sizeOf tr

/-- Timed `Insert(x)` on an `AugBPlusStore`, maintaining `rootAgg` and all cached subtree
aggregates in `≤ 10 * t * h` (`O(B h)`) ticks. -/
def insertStoreM (t : ℕ) (φ : α → M) (s : AugBPlusStore α M) (x : α) :
    TimeM ℕ (AugBPlusStore α M) :=
  Bind.bind (insertOrSplitM t φ x s.tree) fun res ↦ pure res.toStore

/-- Homomorphism: `insertStoreM` induces `BPlusTree.insert` on the underlying tree. -/
theorem toBPlusTree_insertStoreM (t : ℕ) (φ : α → M) (s : AugBPlusStore α M) (x : α) :
    (insertStoreM t φ s x).ret.tree.toBPlusTree = BPlusTree.insert t x () s.tree.toBPlusTree := by
  unfold insertStoreM
  simp only [TimeM.ret_bind, TimeM.ret_pure]
  rw [AugInsertResult.toBPlusTree_toStore, toBPlusResult_insertOrSplitM, BPlusTree.insert_eq_toTree]

/-- `insertStoreM` preserves `StoreInv`. -/
theorem storeInv_insertStoreM {t : ℕ} {φ : α → M} {s : AugBPlusStore α M}
    (hs : StoreInv t φ s) (x : α) : StoreInv t φ (insertStoreM t φ s x).ret := by
  have hwf_bp : (insertStoreM t φ s x).ret.tree.toBPlusTree.IsWF t := by
    rw [toBPlusTree_insertStoreM]
    exact hs.wf.bptree.insert x ()
  have hval := valid_insertOrSplitM t φ x s.tree hs.wf.cache
  have hts := AugInsertResult.valid_toStore hval
  exact ⟨⟨hwf_bp, hts.1⟩, hts.2⟩

/-- `toFinset` after `insertStoreM` equals `Insert.insert x s.tree.toFinset`. -/
theorem toFinset_insertStoreM {t : ℕ} {φ : α → M} {s : AugBPlusStore α M}
    (hs : StoreInv t φ s) (x : α) :
    (insertStoreM t φ s x).ret.tree.toFinset = Insert.insert x s.tree.toFinset := by
  ext y
  simp only [mem_toFinset, mem_toList_iff_mem_bptree, Finset.mem_insert]
  rw [toBPlusTree_insertStoreM, BPlusTree.toList_insert hs.wf.bptree x ()]
  constructor
  · intro hmem
    rw [Cslib.SortedAssoc.mem_insert_iff hs.wf.bptree.sorted] at hmem
    rcases hmem with h | ⟨h, _⟩
    · exact Or.inl (Prod.mk.inj h).1
    · exact Or.inr h
  · rintro (rfl | hmem)
    · exact Cslib.SortedAssoc.mem_insert_self
    · by_cases hyx : y = x
      · subst hyx; exact Cslib.SortedAssoc.mem_insert_self
      · exact Cslib.SortedAssoc.mem_insert_of_mem hmem hyx

/-- Time bound for `insertStoreM`: at most `(10 * t) * h = (5 * B) * h` ticks. -/
theorem time_insertStoreM_le {t : ℕ} {φ : α → M} {s : AugBPlusStore α M}
    (hs : StoreInv t φ s) (x : α) :
    (insertStoreM t φ s x).time ≤ 10 * t * s.tree.height := by
  unfold insertStoreM
  simp only [TimeM.time_bind, TimeM.time_pure, add_zero]
  exact time_insertOrSplitM_le hs.wf.bptree.two_le φ x s.tree
    hs.wf.bptree.width_le hs.wf.bptree.occupied_of_mem_children hs.wf.bptree.balanced

end Insertion

end AugBPlusTree

end Papers.arxiv_2603_19820
