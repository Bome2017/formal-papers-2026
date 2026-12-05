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

public import CslibFrontier.DataStructure.BPlusTree.Erase.Basic
public import CslibFrontier.Foundations.Analysis.Asymptotics.CostBound
public import Papers.arxiv_2603_19820.AugBPlusTreeInsert

/-!
# Aggregate-Augmented B+-Trees: Dynamic Deletion and Theorem 5.2

Formalization of dynamic `Delete(x)` maintenance of cached subtree aggregates on
aggregate-augmented B+-trees, the resulting `TimedRSOS` / `RSOS` instantiation, and Theorem 5.2
(`thm:bptree-rsos`) of Elvio G. Amparore, *"Range-Based Set Reconciliation via Range-Summarizable
Order-Statistics Stores"* (`arXiv:2603.19820`).

Deletion mirrors `Cslib.DataStructure.BPlusTree.erase` branch-for-branch while maintaining cached
`RangeAggregate M` values bottom-up along the modified root-to-leaf path in `O(B h)` time
(`B = 2 * t` maximum child references per internal page), without descending into untouched sibling
subtrees. Well-formedness and set-model equations are inherited directly from `CslibFrontier`
through `AugBPlusTree.toBPlusTree`.

## Main definitions

- `AugBPlusTree.underflows`, `AugBPlusTree.mergeSplitM`, `AugBPlusTree.rebalanceRightM`,
  `AugBPlusTree.rebalanceLastM`, `AugBPlusTree.eraseSubtreeM`, `AugBPlusTree.eraseRestM`,
  `AugBPlusTree.collapseStore`, `AugBPlusTree.deleteStoreM`: timed bottom-up deletion with
  underflow repair and cached aggregate maintenance.
- `augBPlusTreeTimedRSOS`, `augBPlusTreeRSOS`: Theorem 5.2 RSOS realization over an
  aggregate-augmented B+-tree of minimum degree `t ≥ 2` (page capacity `B = 2 * t`).
- `WFStore`: well-formed store states bundled with `StoreInv t φ`.

## Main results

- `AugBPlusTree.toBPlusTree_deleteStoreM`: homomorphism to `Cslib.DataStructure.BPlusTree.erase`.
- `AugBPlusTree.storeInv_deleteStoreM`, `AugBPlusTree.toFinset_deleteStoreM`,
  `AugBPlusTree.time_deleteStoreM_le`: deletion preserves `StoreInv`, removes `x`, and runs in
  `≤ 14 * t * h` (`O(B h)`) ticks.
- `theorem_5_2_exact`, `theorem_5_2_rank_isBigO`, `theorem_5_2_select_isBigO`,
  `theorem_5_2_aggregate_isBigO`, `theorem_5_2_enumerate_isBigO`,
  `theorem_5_2_insert_isBigO`, `theorem_5_2_delete_isBigO`: Theorem 5.2 (`thm:bptree-rsos`),
  both exact non-asymptotic bounds and `Cslib.CostIsBigO` asymptotic bounds for fixed page size.

## References

- E. G. Amparore, *Range-Based Set Reconciliation via Range-Summarizable Order-Statistics Stores*,
  arXiv:2603.19820 (2026), Section 5 (Theorem 5.2).
-/

public section

universe u

namespace Papers.arxiv_2603_19820

open Cslib (CostIsBigO)
open Cslib.Algorithms.Lean
open Cslib.DataStructure (BPlusTree)

namespace AugBPlusTree

variable {α : Type} {M : Type u}

/-! ### Timed bottom-up deletion (`O(B h)` time, Theorem 5.2) -/

section Deletion

/-- Underflow test mirroring `BPlusTree.underflows`. -/
@[expose] def underflows (t : ℕ) (tr : AugBPlusTree α M) : Bool :=
  decide (tr.width < t - 1)

private theorem underflows_eq_bptree (t : ℕ) (tr : AugBPlusTree α M) :
    underflows t tr = BPlusTree.underflows t tr.toBPlusTree := rfl

/-- Collapse an empty root node into its single remaining child, preserving `rootAgg`.
Mirrors `BPlusTree.collapse`. -/
def collapseStore (a : RangeAggregate M) : AugBPlusTree α M → AugBPlusStore α M
  | .node firstAgg first [] => ⟨firstAgg, first⟩
  | tr => ⟨a, tr⟩

private theorem toBPlusTree_collapseStore (a : RangeAggregate M) (tr : AugBPlusTree α M) :
    (collapseStore a tr).tree.toBPlusTree = BPlusTree.collapse tr.toBPlusTree := by
  cases tr with
  | leaf entries => rfl
  | node firstAgg first rest =>
    cases rest <;> rfl

/-- Merge two adjacent siblings and split again on overflow, maintaining cached aggregates in
`O(l.width + r.width)` ticks without descending into children. Mirrors `BPlusTree.mergeSplit`. -/
def mergeSplitM [AddMonoid M] (t : ℕ) (φ : α → M)
    (la : RangeAggregate M) (l : AugBPlusTree α M) (s : α)
    (ra : RangeAggregate M) (r : AugBPlusTree α M) :
    TimeM ℕ (AugInsertResult α M) :=
  match l, r with
  | .leaf le, .leaf re => tickAdd 1 (ofLeafM t φ (le ++ re))
  | .node lfa lf lr, .node rfa rf rr =>
    tickAdd 1 (ofNodeM t lfa lf (lr ++ ⟨s, rfa, rf⟩ :: rr))
  | l', r' => tickAdd 1 (pure (.split la l' s ra r'))

private theorem toBPlusResult_mergeSplitM [AddMonoid M] (t : ℕ) (φ : α → M)
    (la : RangeAggregate M) (l : AugBPlusTree α M) (s : α)
    (ra : RangeAggregate M) (r : AugBPlusTree α M) :
    (mergeSplitM t φ la l s ra r).ret.toBPlusResult =
      BPlusTree.mergeSplit t l.toBPlusTree s r.toBPlusTree := by
  cases l with
  | leaf le =>
    cases r with
    | leaf re =>
      simp only [mergeSplitM, BPlusTree.mergeSplit, toBPlusTree_leaf, ret_tickAdd]
      rw [toBPlusResult_ofLeafM, toUnitAssoc_append]
      rfl
    | node rfa rf rr =>
      simp [mergeSplitM, BPlusTree.mergeSplit, AugInsertResult.toBPlusResult_split]
  | node lfa lf lr =>
    cases r with
    | leaf re =>
      simp [mergeSplitM, BPlusTree.mergeSplit, AugInsertResult.toBPlusResult_split]
    | node rfa rf rr =>
      simp only [mergeSplitM, BPlusTree.mergeSplit, toBPlusTree_node, ret_tickAdd]
      rw [toBPlusResult_ofNodeM]
      simp [toBPlusTreeRest_eq_map]

private theorem valid_mergeSplitM [AddMonoid M] (t : ℕ) {φ : α → M}
    {la : RangeAggregate M} {l : AugBPlusTree α M} (s : α)
    {ra : RangeAggregate M} {r : AugBPlusTree α M}
    (hla : la = rangeAggregateList φ l.toList) (hcl : CacheValid φ l)
    (hra : ra = rangeAggregateList φ r.toList) (hcr : CacheValid φ r) :
    (mergeSplitM t φ la l s ra r).ret.Valid φ := by
  cases l with
  | leaf le =>
    cases r with
    | leaf re =>
      simp only [mergeSplitM, ret_tickAdd]
      exact valid_ofLeafM t φ (le ++ re)
    | node rfa rf rr =>
      simp only [mergeSplitM, ret_tickAdd, TimeM.ret_pure]
      exact AugInsertResult.valid_split hla hcl hra hcr
  | node lfa lf lr =>
    cases r with
    | leaf re =>
      simp only [mergeSplitM, ret_tickAdd, TimeM.ret_pure]
      exact AugInsertResult.valid_split hla hcl hra hcr
    | node rfa rf rr =>
      cases hcl with
      | node hlfa hlcf hlba hlcr =>
        cases hcr with
        | node hrfa hrcf hrba hrcr =>
          simp only [mergeSplitM, ret_tickAdd]
          refine valid_ofNodeM t hlfa hlcf ?_ ?_
          · intro b hb
            rcases List.mem_append.mp hb with hb' | hb'
            · exact hlba b hb'
            · rcases List.mem_cons.mp hb' with rfl | hb''
              · exact hrfa
              · exact hrba b hb''
          · intro b hb
            rcases List.mem_append.mp hb with hb' | hb'
            · exact hlcr b hb'
            · rcases List.mem_cons.mp hb' with rfl | hb''
              · exact hrcf
              · exact hrcr b hb''

private theorem time_mergeSplitM_le [AddMonoid M] (t : ℕ) (φ : α → M)
    (la : RangeAggregate M) (l : AugBPlusTree α M) (s : α)
    (ra : RangeAggregate M) (r : AugBPlusTree α M) :
    (mergeSplitM t φ la l s ra r).time ≤ l.width + r.width + 6 := by
  cases l with
  | leaf le =>
    cases r with
    | leaf re =>
      simp only [mergeSplitM, time_tickAdd, width_leaf]
      have := time_ofLeafM_le t φ (le ++ re)
      simp only [List.length_append] at this
      omega
    | node rfa rf rr =>
      simp only [mergeSplitM, time_tickAdd, TimeM.time_pure]
      omega
  | node lfa lf lr =>
    cases r with
    | leaf re =>
      simp only [mergeSplitM, time_tickAdd, TimeM.time_pure]
      omega
    | node rfa rf rr =>
      simp only [mergeSplitM, time_tickAdd, width_node]
      have := time_ofNodeM_le t lfa lf (lr ++ ⟨s, rfa, rf⟩ :: rr)
      simp only [List.length_append, List.length_cons] at this
      omega

/-- Repair a child against its right sibling when it underflows.
Mirrors `BPlusTree.rebalanceRightM`. -/
def rebalanceRightM [AddMonoid M] (t : ℕ) (φ : α → M)
    (ca : RangeAggregate M) (c : AugBPlusTree α M)
    (s : α) (ra : RangeAggregate M) (r : AugBPlusTree α M)
    (rest : List (AugBranch α M (AugBPlusTree α M))) :
    TimeM ℕ (RangeAggregate M × AugBPlusTree α M × List (AugBranch α M (AugBPlusTree α M))) :=
  if underflows t c then
    tickAdd 1 <| Bind.bind (mergeSplitM t φ ca c s ra r) fun res ↦
      pure (res.withRest rest)
  else
    tickAdd 1 (pure (ca, c, ⟨s, ra, r⟩ :: rest))

/-- Repair the last child against its left sibling when it underflows.
Mirrors `BPlusTree.rebalanceLastM`. -/
def rebalanceLastM [AddMonoid M] (t : ℕ) (φ : α → M)
    (pa : RangeAggregate M) (prev : AugBPlusTree α M)
    (s : α) (ca : RangeAggregate M) (c : AugBPlusTree α M) :
    TimeM ℕ (RangeAggregate M × AugBPlusTree α M × List (AugBranch α M (AugBPlusTree α M))) :=
  if underflows t c then
    tickAdd 1 <| Bind.bind (mergeSplitM t φ pa prev s ca c) fun res ↦
      pure (res.withRest [])
  else
    tickAdd 1 (pure (pa, prev, [⟨s, ca, c⟩]))

private theorem toBPlusTree_rebalanceRightM [AddMonoid M] (t : ℕ) (φ : α → M)
    (ca : RangeAggregate M) (c : AugBPlusTree α M)
    (s : α) (ra : RangeAggregate M) (r : AugBPlusTree α M)
    (rest : List (AugBranch α M (AugBPlusTree α M))) :
    (rebalanceRightM t φ ca c s ra r rest).ret.2.1.toBPlusTree =
      (Id.run (BPlusTree.rebalanceRightM t (pure ()) c.toBPlusTree s r.toBPlusTree
        (toBPlusTreeRest rest))).1 ∧
    toBPlusTreeRest (rebalanceRightM t φ ca c s ra r rest).ret.2.2 =
      (Id.run (BPlusTree.rebalanceRightM t (pure ()) c.toBPlusTree s r.toBPlusTree
        (toBPlusTreeRest rest))).2 := by
  unfold rebalanceRightM BPlusTree.rebalanceRightM
  rw [underflows_eq_bptree]
  cases BPlusTree.underflows t c.toBPlusTree with
  | false => simp
  | true =>
    simp only [↓reduceIte, ret_tickAdd, TimeM.ret_bind, TimeM.ret_pure, Id.run_bind, Id.run_pure]
    have hwr := AugInsertResult.toBPlusTree_withRest (mergeSplitM t φ ca c s ra r).ret rest
    rw [toBPlusResult_mergeSplitM] at hwr
    exact hwr

private theorem toBPlusTree_rebalanceLastM [AddMonoid M] (t : ℕ) (φ : α → M)
    (pa : RangeAggregate M) (prev : AugBPlusTree α M)
    (s : α) (ca : RangeAggregate M) (c : AugBPlusTree α M) :
    (rebalanceLastM t φ pa prev s ca c).ret.2.1.toBPlusTree =
      (Id.run (BPlusTree.rebalanceLastM t (pure ()) prev.toBPlusTree s c.toBPlusTree)).1 ∧
    toBPlusTreeRest (rebalanceLastM t φ pa prev s ca c).ret.2.2 =
      (Id.run (BPlusTree.rebalanceLastM t (pure ()) prev.toBPlusTree s c.toBPlusTree)).2 := by
  unfold rebalanceLastM BPlusTree.rebalanceLastM
  rw [underflows_eq_bptree]
  cases BPlusTree.underflows t c.toBPlusTree with
  | false => simp
  | true =>
    simp only [↓reduceIte, ret_tickAdd, TimeM.ret_bind, TimeM.ret_pure, Id.run_bind, Id.run_pure]
    have hwr := AugInsertResult.toBPlusTree_withRest (mergeSplitM t φ pa prev s ca c).ret []
    rw [toBPlusResult_mergeSplitM] at hwr
    simpa [toBPlusTreeRest_nil] using hwr

private theorem valid_rebalanceRightM [AddMonoid M] (t : ℕ) {φ : α → M}
    {ca : RangeAggregate M} {c : AugBPlusTree α M} (s : α)
    {ra : RangeAggregate M} {r : AugBPlusTree α M}
    {rest : List (AugBranch α M (AugBPlusTree α M))}
    (hca : ca = rangeAggregateList φ c.toList) (hcc : CacheValid φ c)
    (hra : ra = rangeAggregateList φ r.toList) (hcr : CacheValid φ r)
    (hba : ∀ b ∈ rest, b.agg = rangeAggregateList φ b.child.toList)
    (hcb : ∀ b ∈ rest, CacheValid φ b.child) :
    let p := (rebalanceRightM t φ ca c s ra r rest).ret
    p.1 = rangeAggregateList φ p.2.1.toList ∧ CacheValid φ p.2.1 ∧
      (∀ b ∈ p.2.2, b.agg = rangeAggregateList φ b.child.toList) ∧
      (∀ b ∈ p.2.2, CacheValid φ b.child) := by
  unfold rebalanceRightM
  split_ifs
  · simp only [ret_tickAdd, TimeM.ret_bind, TimeM.ret_pure]
    have hv := valid_mergeSplitM t s hca hcc hra hcr
    cases hres : (mergeSplitM t φ ca c s ra r).ret with
    | tree a tr =>
      rw [hres] at hv
      simp only [AugInsertResult.withRest_tree]
      exact ⟨hv.1, hv.2, hba, hcb⟩
    | split la l sep ra' r' =>
      rw [hres] at hv
      simp only [AugInsertResult.withRest_split]
      exact ⟨hv.1, hv.2.1, List.forall_mem_cons.mpr ⟨hv.2.2.1, hba⟩,
        List.forall_mem_cons.mpr ⟨hv.2.2.2, hcb⟩⟩
  · simp only [ret_tickAdd, TimeM.ret_pure]
    exact ⟨hca, hcc, List.forall_mem_cons.mpr ⟨hra, hba⟩, List.forall_mem_cons.mpr ⟨hcr, hcb⟩⟩

private theorem valid_rebalanceLastM [AddMonoid M] (t : ℕ) {φ : α → M}
    {pa : RangeAggregate M} {prev : AugBPlusTree α M} (s : α)
    {ca : RangeAggregate M} {c : AugBPlusTree α M}
    (hpa : pa = rangeAggregateList φ prev.toList) (hcp : CacheValid φ prev)
    (hca : ca = rangeAggregateList φ c.toList) (hcc : CacheValid φ c) :
    let p := (rebalanceLastM t φ pa prev s ca c).ret
    p.1 = rangeAggregateList φ p.2.1.toList ∧ CacheValid φ p.2.1 ∧
      (∀ b ∈ p.2.2, b.agg = rangeAggregateList φ b.child.toList) ∧
      (∀ b ∈ p.2.2, CacheValid φ b.child) := by
  unfold rebalanceLastM
  split_ifs
  · simp only [ret_tickAdd, TimeM.ret_bind, TimeM.ret_pure]
    have hv := valid_mergeSplitM t s hpa hcp hca hcc
    cases hres : (mergeSplitM t φ pa prev s ca c).ret with
    | tree a tr =>
      rw [hres] at hv
      simp only [AugInsertResult.withRest_tree]
      exact ⟨hv.1, hv.2, by simp, by simp⟩
    | split la l sep ra' r' =>
      rw [hres] at hv
      simp only [AugInsertResult.withRest_split]
      exact ⟨hv.1, hv.2.1, by simp [hv.2.2.1], by simp [hv.2.2.2]⟩
  · simp only [ret_tickAdd, TimeM.ret_pure]
    exact ⟨hpa, hcp, by simp [hca], by simp [hcc]⟩

private theorem length_rebalanceRightM_le [AddMonoid M] (t : ℕ) (φ : α → M)
    (ca : RangeAggregate M) (c : AugBPlusTree α M) (s : α)
    (ra : RangeAggregate M) (r : AugBPlusTree α M)
    (rest : List (AugBranch α M (AugBPlusTree α M))) :
    (rebalanceRightM t φ ca c s ra r rest).ret.2.2.length ≤ rest.length + 1 := by
  unfold rebalanceRightM
  split_ifs
  · simp only [ret_tickAdd, TimeM.ret_bind, TimeM.ret_pure]
    exact AugInsertResult.length_withRest_le _ rest
  · simp

private theorem length_rebalanceLastM_le [AddMonoid M] (t : ℕ) (φ : α → M)
    (pa : RangeAggregate M) (prev : AugBPlusTree α M) (s : α)
    (ca : RangeAggregate M) (c : AugBPlusTree α M) :
    (rebalanceLastM t φ pa prev s ca c).ret.2.2.length ≤ 1 := by
  unfold rebalanceLastM
  split_ifs
  · simp only [ret_tickAdd, TimeM.ret_bind, TimeM.ret_pure]
    exact AugInsertResult.length_withRest_le _ []
  · simp

private theorem time_rebalanceRightM_le [AddMonoid M] (t : ℕ) (φ : α → M)
    (ca : RangeAggregate M) (c : AugBPlusTree α M) (s : α)
    (ra : RangeAggregate M) (r : AugBPlusTree α M)
    (rest : List (AugBranch α M (AugBPlusTree α M))) :
    (rebalanceRightM t φ ca c s ra r rest).time ≤ c.width + r.width + 7 := by
  unfold rebalanceRightM
  split_ifs
  · simp only [time_tickAdd, TimeM.time_bind, TimeM.time_pure, add_zero]
    have := time_mergeSplitM_le t φ ca c s ra r
    omega
  · simp only [time_tickAdd, TimeM.time_pure]
    omega

private theorem time_rebalanceLastM_le [AddMonoid M] (t : ℕ) (φ : α → M)
    (pa : RangeAggregate M) (prev : AugBPlusTree α M) (s : α)
    (ca : RangeAggregate M) (c : AugBPlusTree α M) :
    (rebalanceLastM t φ pa prev s ca c).time ≤ prev.width + c.width + 7 := by
  unfold rebalanceLastM
  split_ifs
  · simp only [time_tickAdd, TimeM.time_bind, TimeM.time_pure, add_zero]
    have := time_mergeSplitM_le t φ pa prev s ca c
    omega
  · simp only [time_tickAdd, TimeM.time_pure]
    omega

variable [LinearOrder α] [AddMonoid M]

mutual
/-- Timed bottom-up deletion from an aggregate-augmented subtree, returning its updated cached
aggregate and subtree. Mirrors `BPlusTree.eraseSubtreeM`. -/
def eraseSubtreeM (t : ℕ) (φ : α → M) (k : α) :
    AugBPlusTree α M → TimeM ℕ (RangeAggregate M × AugBPlusTree α M)
  | .leaf entries =>
    tickAdd 1 <| bindM (deleteKeyLeafM k entries) fun es' ↦
      Bind.bind (aggListM φ es') fun a ↦ pure (a, .leaf es')
  | .node firstAgg first rest =>
    tickAdd 1 <|
      Bind.bind
        (eraseRestM t φ k firstAgg first (fun _ ↦ eraseSubtreeM t φ k first) rest) fun p ↦
        Bind.bind (aggBranchesM p.2.2) fun ra ↦
          pure (p.1 + ra, .node p.1 p.2.1 p.2.2)
termination_by tr => sizeOf tr

/-- Timed deletion among the branches of an internal node, scanning separators left-to-right,
descending into at most one child, and repairing at most one underflowing child against an
adjacent sibling. Mirrors `BPlusTree.eraseRestM`. -/
def eraseRestM (t : ℕ) (φ : α → M) (k : α)
    (prevAgg : RangeAggregate M) (prev : AugBPlusTree α M)
    (prevErased : Unit → TimeM ℕ (RangeAggregate M × AugBPlusTree α M)) :
    List (AugBranch α M (AugBPlusTree α M)) →
    TimeM ℕ (RangeAggregate M × AugBPlusTree α M × List (AugBranch α M (AugBPlusTree α M)))
  | [] =>
    tickAdd 1 <| Bind.bind (prevErased ()) fun p ↦ pure (p.1, p.2, [])
  | b :: rest =>
    tickAdd 2 <|
      if b.sep ≤ k then
        match rest with
        | [] =>
          Bind.bind (eraseSubtreeM t φ k b.child) fun c' ↦
            rebalanceLastM t φ prevAgg prev b.sep c'.1 c'.2
        | b' :: rest' =>
          Bind.bind
            (eraseRestM t φ k b.agg b.child (fun _ ↦ eraseSubtreeM t φ k b.child) (b' :: rest'))
            fun p ↦ pure (prevAgg, prev, ⟨b.sep, p.1, p.2.1⟩ :: p.2.2)
      else
        Bind.bind (prevErased ()) fun p ↦
          rebalanceRightM t φ p.1 p.2 b.sep b.agg b.child rest
termination_by rs => sizeOf rs
decreasing_by
  all_goals simp_wf
  all_goals first | omega | (have := sizeOf_child_lt_branch b; omega)
end

/-- Homomorphism: `eraseSubtreeM` agrees with `BPlusTree.eraseSubtreeM` under `toBPlusTree`. -/
private theorem toBPlusTree_eraseSubtreeM (t : ℕ) (φ : α → M) (k : α) :
    ∀ tr : AugBPlusTree α M,
      (eraseSubtreeM t φ k tr).ret.2.toBPlusTree =
        Id.run (BPlusTree.eraseSubtreeM t Cslib.SortedAssoc.leI (pure ()) k tr.toBPlusTree)
  | .leaf entries => by
    rw [eraseSubtreeM, toBPlusTree_leaf, BPlusTree.eraseSubtreeM_leaf]
    simp only [ret_tickAdd, ret_bindM, TimeM.ret_bind, TimeM.ret_pure, Id.run_bind, Id.run_pure,
      toBPlusTree_leaf]
    exact congrArg BPlusTree.leaf (toUnitAssoc_deleteKeyLeafM k entries)
  | .node firstAgg first rest => by
    have hrest : ∀ (rs : List (AugBranch α M (AugBPlusTree α M)))
        (prevAgg : RangeAggregate M) (prev : AugBPlusTree α M)
        (prevErased : Unit → TimeM ℕ (RangeAggregate M × AugBPlusTree α M))
        (prevErased' : Unit → Id (BPlusTree α Unit)),
        (prevErased ()).ret.2.toBPlusTree = Id.run (prevErased' ()) →
        (∀ b ∈ rs, (eraseSubtreeM t φ k b.child).ret.2.toBPlusTree =
          Id.run (BPlusTree.eraseSubtreeM t Cslib.SortedAssoc.leI (pure ()) k
            b.child.toBPlusTree)) →
        (eraseRestM t φ k prevAgg prev prevErased rs).ret.2.1.toBPlusTree =
          (Id.run (BPlusTree.eraseRestM t Cslib.SortedAssoc.leI (pure ()) k
            prev.toBPlusTree prevErased' (toBPlusTreeRest rs))).1 ∧
        toBPlusTreeRest (eraseRestM t φ k prevAgg prev prevErased rs).ret.2.2 =
          (Id.run (BPlusTree.eraseRestM t Cslib.SortedAssoc.leI (pure ()) k
            prev.toBPlusTree prevErased' (toBPlusTreeRest rs))).2 := by
      intro rs
      induction rs with
      | nil =>
        intro prevAgg prev prevErased prevErased' hpe _
        rw [eraseRestM.eq_def, toBPlusTreeRest_nil, BPlusTree.eraseRestM_nil]
        simp only [ret_tickAdd, TimeM.ret_bind, TimeM.ret_pure, Id.run_bind, Id.run_pure, hpe,
          toBPlusTreeRest_nil, and_self]
      | cons b tl iht =>
        intro prevAgg prev prevErased prevErased' hpe hih
        rw [eraseRestM.eq_def, toBPlusTreeRest_cons, BPlusTree.eraseRestM_cons]
        dsimp only
        by_cases hle : b.sep ≤ k
        · simp only [hle, ↓reduceIte, ret_tickAdd, Cslib.SortedAssoc.leI, Id.run_bind, Id.run_pure,
            decide_eq_true_eq]
          cases tl with
          | nil =>
            simp only [TimeM.ret_bind, toBPlusTreeRest_nil]
            have hrb := toBPlusTree_rebalanceLastM t φ prevAgg prev b.sep
              (eraseSubtreeM t φ k b.child).ret.1 (eraseSubtreeM t φ k b.child).ret.2
            have hbc := hih b (List.mem_cons_self ..)
            rw [hbc] at hrb
            exact hrb
          | cons b' rest' =>
            simp only [TimeM.ret_bind, TimeM.ret_pure, toBPlusTreeRest_cons]
            have hstep := iht b.agg b.child (fun _ ↦ eraseSubtreeM t φ k b.child)
              (fun _ ↦ BPlusTree.eraseSubtreeM t Cslib.SortedAssoc.leI (pure ()) k
                b.child.toBPlusTree)
              (hih b (List.mem_cons_self ..))
              (fun d hd ↦ hih d (List.mem_cons_of_mem _ hd))
            simp only [toBPlusTreeRest_cons] at hstep
            exact ⟨rfl, by rw [hstep.1, hstep.2]; rfl⟩
        · simp only [hle, ↓reduceIte, ret_tickAdd, TimeM.ret_bind, Cslib.SortedAssoc.leI,
            Id.run_bind,
            Id.run_pure, decide_eq_true_eq]
          have hrb := toBPlusTree_rebalanceRightM t φ (prevErased ()).ret.1 (prevErased ()).ret.2
            b.sep b.agg b.child tl
          rw [hpe] at hrb
          exact hrb
    have hih_r : ∀ b ∈ rest, (eraseSubtreeM t φ k b.child).ret.2.toBPlusTree =
        Id.run (BPlusTree.eraseSubtreeM t Cslib.SortedAssoc.leI (pure ()) k
          b.child.toBPlusTree) := fun b hb ↦
      have _ := sizeOf_child_lt_of_mem hb
      toBPlusTree_eraseSubtreeM t φ k b.child
    have hstep := hrest rest firstAgg first (fun _ ↦ eraseSubtreeM t φ k first)
      (fun _ ↦ BPlusTree.eraseSubtreeM t Cslib.SortedAssoc.leI (pure ()) k first.toBPlusTree)
      (toBPlusTree_eraseSubtreeM t φ k first) hih_r
    rw [eraseSubtreeM, toBPlusTree_node, BPlusTree.eraseSubtreeM_node]
    simp only [ret_tickAdd, TimeM.ret_bind, TimeM.ret_pure, Id.run_bind, Id.run_pure,
      toBPlusTree_node]
    exact congrArg₂ BPlusTree.node hstep.1 hstep.2
termination_by tr => sizeOf tr

/-- Cache validity preservation for `eraseSubtreeM`. -/
private theorem valid_eraseSubtreeM (t : ℕ) (φ : α → M) (k : α) :
    ∀ tr : AugBPlusTree α M, CacheValid φ tr →
      (eraseSubtreeM t φ k tr).ret.1 = rangeAggregateList φ (eraseSubtreeM t φ k tr).ret.2.toList ∧
        CacheValid φ (eraseSubtreeM t φ k tr).ret.2
  | .leaf entries, _ => by
    rw [eraseSubtreeM]
    simp only [ret_tickAdd, ret_bindM, TimeM.ret_bind, TimeM.ret_pure, toList_leaf, ret_aggListM]
    exact ⟨trivial, .leaf _⟩
  | .node firstAgg first rest, hc => by
    cases hc with
    | node hfa hcf hba hcr =>
      have hrest : ∀ (rs : List (AugBranch α M (AugBPlusTree α M)))
          (prevAgg : RangeAggregate M) (prev : AugBPlusTree α M)
          (prevErased : Unit → TimeM ℕ (RangeAggregate M × AugBPlusTree α M)),
          prevAgg = rangeAggregateList φ prev.toList →
          CacheValid φ prev →
          (prevErased ()).ret.1 = rangeAggregateList φ (prevErased ()).ret.2.toList →
          CacheValid φ (prevErased ()).ret.2 →
          (∀ b ∈ rs, b.agg = rangeAggregateList φ b.child.toList) →
          (∀ b ∈ rs, CacheValid φ b.child) →
          (∀ b ∈ rs, (eraseSubtreeM t φ k b.child).ret.1 =
              rangeAggregateList φ (eraseSubtreeM t φ k b.child).ret.2.toList ∧
            CacheValid φ (eraseSubtreeM t φ k b.child).ret.2) →
          let p := (eraseRestM t φ k prevAgg prev prevErased rs).ret
          p.1 = rangeAggregateList φ p.2.1.toList ∧ CacheValid φ p.2.1 ∧
            (∀ b ∈ p.2.2, b.agg = rangeAggregateList φ b.child.toList) ∧
            (∀ b ∈ p.2.2, CacheValid φ b.child) := by
        intro rs
        induction rs with
        | nil =>
          intro _ _ _ _ _ hpea hpec _ _ _
          rw [eraseRestM.eq_def]
          simp only [ret_tickAdd, TimeM.ret_bind, TimeM.ret_pure]
          exact ⟨hpea, hpec, by simp, by simp⟩
        | cons b tl iht =>
          intro prevAgg prev prevErased hpa hcp hpea hpec hba' hcr' hih
          rw [eraseRestM.eq_def]
          dsimp only
          by_cases hle : b.sep ≤ k
          · simp only [hle, ↓reduceIte, ret_tickAdd]
            cases tl with
            | nil =>
              simp only [TimeM.ret_bind]
              have hbc := hih b (List.mem_cons_self ..)
              exact valid_rebalanceLastM t b.sep hpa hcp hbc.1 hbc.2
            | cons b' rest' =>
              simp only [TimeM.ret_bind, TimeM.ret_pure]
              have hbc := hih b (List.mem_cons_self ..)
              have hstep := iht b.agg b.child (fun _ ↦ eraseSubtreeM t φ k b.child)
                (hba' b (List.mem_cons_self ..)) (hcr' b (List.mem_cons_self ..))
                hbc.1 hbc.2
                (fun d hd ↦ hba' d (List.mem_cons_of_mem _ hd))
                (fun d hd ↦ hcr' d (List.mem_cons_of_mem _ hd))
                (fun d hd ↦ hih d (List.mem_cons_of_mem _ hd))
              exact ⟨hpa, hcp,
                List.forall_mem_cons.mpr ⟨hstep.1, hstep.2.2.1⟩,
                List.forall_mem_cons.mpr ⟨hstep.2.1, hstep.2.2.2⟩⟩
          · simp only [hle, ↓reduceIte, ret_tickAdd, TimeM.ret_bind]
            exact valid_rebalanceRightM t b.sep hpea hpec
              (hba' b (List.mem_cons_self ..)) (hcr' b (List.mem_cons_self ..))
              (fun d hd ↦ hba' d (List.mem_cons_of_mem _ hd))
              (fun d hd ↦ hcr' d (List.mem_cons_of_mem _ hd))
      have hvf := valid_eraseSubtreeM t φ k first hcf
      have hih_r : ∀ b ∈ rest,
          (eraseSubtreeM t φ k b.child).ret.1 =
            rangeAggregateList φ (eraseSubtreeM t φ k b.child).ret.2.toList ∧
          CacheValid φ (eraseSubtreeM t φ k b.child).ret.2 := fun b hb ↦
        have _ := sizeOf_child_lt_of_mem hb
        valid_eraseSubtreeM t φ k b.child (hcr b hb)
      have hstep := hrest rest firstAgg first (fun _ ↦ eraseSubtreeM t φ k first)
        hfa hcf hvf.1 hvf.2 hba hcr hih_r
      rw [eraseSubtreeM]
      simp only [ret_tickAdd, TimeM.ret_bind, TimeM.ret_pure, ret_aggBranchesM, toList_node,
        rangeAggregateList_append]
      exact ⟨by rw [hstep.1, sum_branch_agg_eq_rangeAggregateList hstep.2.2.1],
        .node hstep.1 hstep.2.1 hstep.2.2.1 hstep.2.2.2⟩
termination_by tr => sizeOf tr

/-- Width non-increase for `eraseRestM`: branch count never grows. -/
private theorem length_eraseRestM_le (t : ℕ) (φ : α → M) (k : α)
    (rs : List (AugBranch α M (AugBPlusTree α M)))
    (prevAgg : RangeAggregate M) (prev : AugBPlusTree α M)
    (prevErased : Unit → TimeM ℕ (RangeAggregate M × AugBPlusTree α M)) :
    (eraseRestM t φ k prevAgg prev prevErased rs).ret.2.2.length ≤ rs.length := by
  induction rs generalizing prevAgg prev prevErased with
  | nil =>
    rw [eraseRestM.eq_def]
    simp
  | cons b tl iht =>
    rw [eraseRestM.eq_def]
    dsimp only
    by_cases hle : b.sep ≤ k
    · simp only [hle, ↓reduceIte, ret_tickAdd, List.length_cons]
      cases tl with
      | nil =>
        simp only [TimeM.ret_bind, List.length_nil]
        exact length_rebalanceLastM_le t φ prevAgg prev b.sep _ _
      | cons b' rest' =>
        simp only [TimeM.ret_bind, TimeM.ret_pure, List.length_cons]
        have := iht b.agg b.child (fun _ ↦ eraseSubtreeM t φ k b.child)
        simp only [List.length_cons] at this
        omega
    · simp only [hle, ↓reduceIte, ret_tickAdd, TimeM.ret_bind, List.length_cons]
      exact length_rebalanceRightM_le t φ _ _ b.sep b.agg b.child tl

/-- Width non-increase for `eraseSubtreeM`: root width never grows. -/
private theorem width_eraseSubtreeM_le (t : ℕ) (φ : α → M) (k : α) (tr : AugBPlusTree α M) :
    (eraseSubtreeM t φ k tr).ret.2.width ≤ tr.width := by
  cases tr with
  | leaf entries =>
    rw [eraseSubtreeM]
    simp only [ret_tickAdd, ret_bindM, TimeM.ret_bind, TimeM.ret_pure, width_leaf]
    exact length_deleteKeyLeafM_le k entries
  | node firstAgg first rest =>
    rw [eraseSubtreeM]
    simp only [ret_tickAdd, TimeM.ret_bind, TimeM.ret_pure, width_node]
    exact length_eraseRestM_le t φ k rest firstAgg first (fun _ ↦ eraseSubtreeM t φ k first)

/-- Time bound for `eraseSubtreeM`: at most `(14 * t) * tr.height` (`= 7 * B * h`) ticks. -/
private theorem time_eraseSubtreeM_le {t : ℕ} (ht : 2 ≤ t) (φ : α → M) (k : α) :
    ∀ tr : AugBPlusTree α M,
      tr.width ≤ 2 * t - 1 →
      (∀ c ∈ tr.toBPlusTree.children, BPlusTree.Occupied t c) →
      BPlusTree.Balanced tr.toBPlusTree →
      (eraseSubtreeM t φ k tr).time ≤ 14 * t * tr.height
  | .leaf entries, hw, _, _ => by
    rw [eraseSubtreeM, height_leaf, Nat.mul_one, time_tickAdd]
    simp only [time_bindM, TimeM.time_bind, TimeM.time_pure, add_zero, time_aggListM,
      width_leaf] at hw ⊢
    have h1 := time_deleteKeyLeafM_le k entries
    have h2 := length_deleteKeyLeafM_le k entries
    omega
  | .node firstAgg first rest, hw, ho, hb => by
    have hfirst_w : first.width ≤ 2 * t - 1 :=
      (ho first.toBPlusTree List.mem_cons_self).width_le
    have hfirst_time : (eraseSubtreeM t φ k first).time ≤ 14 * t * first.height := by
      have hof := ho first.toBPlusTree List.mem_cons_self
      exact time_eraseSubtreeM_le ht φ k first hof.width_le
        (fun d hd ↦ hof.of_mem_children hd) hb.first
    have hrest_w : ∀ b ∈ rest, b.child.width ≤ 2 * t - 1 := by
      intro b hb_mem
      have hmem : (b.sep, b.child.toBPlusTree) ∈ toBPlusTreeRest rest := by
        rw [toBPlusTreeRest_eq_map]; exact List.mem_map.mpr ⟨b, hb_mem, rfl⟩
      exact (ho b.child.toBPlusTree (List.mem_cons_of_mem _ (List.mem_map_of_mem hmem))).width_le
    have hrest_time : ∀ b ∈ rest, (eraseSubtreeM t φ k b.child).time ≤ 14 * t * first.height := by
      intro b hb_mem
      have _ := sizeOf_child_lt_of_mem hb_mem
      have hmem : (b.sep, b.child.toBPlusTree) ∈ toBPlusTreeRest rest := by
        rw [toBPlusTreeRest_eq_map]; exact List.mem_map.mpr ⟨b, hb_mem, rfl⟩
      have hob := ho b.child.toBPlusTree (List.mem_cons_of_mem _ (List.mem_map_of_mem hmem))
      have hh : b.child.height = first.height := hb.height_of_mem_rest hmem
      rw [← hh]
      exact time_eraseSubtreeM_le ht φ k b.child hob.width_le
        (fun d hd ↦ hob.of_mem_children hd) (hb.of_mem_rest hmem)
    have hloop : ∀ (rs : List (AugBranch α M (AugBPlusTree α M)))
        (prevAgg : RangeAggregate M) (prev : AugBPlusTree α M)
        (prevErased : Unit → TimeM ℕ (RangeAggregate M × AugBPlusTree α M)),
        prev.width ≤ 2 * t - 1 →
        (prevErased ()).ret.2.width ≤ 2 * t - 1 →
        (prevErased ()).time ≤ 14 * t * first.height →
        (∀ b ∈ rs, b.child.width ≤ 2 * t - 1) →
        (∀ b ∈ rs, (eraseSubtreeM t φ k b.child).time ≤ 14 * t * first.height) →
        (eraseRestM t φ k prevAgg prev prevErased rs).time ≤
          2 * rs.length + 4 * t + 7 + 14 * t * first.height := by
      intro rs
      induction rs with
      | nil =>
        intro prevAgg prev prevErased _ _ hpet _ _
        rw [eraseRestM.eq_def]
        simp only [time_tickAdd, TimeM.time_bind, TimeM.time_pure, add_zero, List.length_nil]
        omega
      | cons b tl iht =>
        intro prevAgg prev prevErased hpw hpew hpet hrw hrt
        rw [eraseRestM.eq_def]
        dsimp only
        rw [time_tickAdd]
        by_cases hle : b.sep ≤ k
        · simp only [hle, ↓reduceIte, List.length_cons]
          cases tl with
          | nil =>
            simp only [TimeM.time_bind, List.length_nil]
            have hbc_t := hrt b (List.mem_cons_self ..)
            have hbc_w : (eraseSubtreeM t φ k b.child).ret.2.width ≤ 2 * t - 1 :=
              (width_eraseSubtreeM_le t φ k b.child).trans (hrw b (List.mem_cons_self ..))
            have hrb := time_rebalanceLastM_le t φ prevAgg prev b.sep
              (eraseSubtreeM t φ k b.child).ret.1 (eraseSubtreeM t φ k b.child).ret.2
            omega
          | cons b' rest' =>
            simp only [TimeM.time_bind, TimeM.time_pure, add_zero, List.length_cons]
            have hbc_w : (eraseSubtreeM t φ k b.child).ret.2.width ≤ 2 * t - 1 :=
              (width_eraseSubtreeM_le t φ k b.child).trans (hrw b (List.mem_cons_self ..))
            have hstep := iht b.agg b.child (fun _ ↦ eraseSubtreeM t φ k b.child)
              (hrw b (List.mem_cons_self ..)) hbc_w (hrt b (List.mem_cons_self ..))
              (fun d hd ↦ hrw d (List.mem_cons_of_mem _ hd))
              (fun d hd ↦ hrt d (List.mem_cons_of_mem _ hd))
            simp only [List.length_cons] at hstep
            omega
        · simp only [hle, ↓reduceIte, TimeM.time_bind, List.length_cons]
          have hbw := hrw b (List.mem_cons_self ..)
          have hrb := time_rebalanceRightM_le t φ (prevErased ()).ret.1 (prevErased ()).ret.2
            b.sep b.agg b.child tl
          omega
    have hrm := hloop rest firstAgg first (fun _ ↦ eraseSubtreeM t φ k first) hfirst_w
      ((width_eraseSubtreeM_le t φ k first).trans hfirst_w) hfirst_time hrest_w hrest_time
    have hlen_p :=
      length_eraseRestM_le t φ k rest firstAgg first (fun _ ↦ eraseSubtreeM t φ k first)
    have hht : (node firstAgg first rest).height = first.height + 1 := hb.height_node
    simp only [width_node] at hw
    rw [eraseSubtreeM, time_tickAdd, hht, Nat.mul_add, Nat.mul_one]
    simp only [TimeM.time_bind, TimeM.time_pure, add_zero, time_aggBranchesM]
    omega
termination_by tr => sizeOf tr

/-- Timed `Delete(x)` on an `AugBPlusStore`, maintaining `rootAgg` and all cached subtree
aggregates in `≤ 14 * t * h` (`O(B h)`) ticks. -/
def deleteStoreM (t : ℕ) (φ : α → M) (s : AugBPlusStore α M) (x : α) :
    TimeM ℕ (AugBPlusStore α M) :=
  Bind.bind (eraseSubtreeM t φ x s.tree) fun p ↦
    pure (collapseStore p.1 p.2)

/-- Homomorphism: `deleteStoreM` induces `BPlusTree.erase` on the underlying tree. -/
theorem toBPlusTree_deleteStoreM (t : ℕ) (φ : α → M) (s : AugBPlusStore α M) (x : α) :
    (deleteStoreM t φ s x).ret.tree.toBPlusTree = BPlusTree.erase t x s.tree.toBPlusTree := by
  unfold deleteStoreM
  simp only [TimeM.ret_bind, TimeM.ret_pure]
  rw [toBPlusTree_collapseStore, toBPlusTree_eraseSubtreeM, BPlusTree.erase_def,
    BPlusTree.eraseM_def]
  rfl

/-- `deleteStoreM` preserves `StoreInv`. -/
theorem storeInv_deleteStoreM {t : ℕ} {φ : α → M} {s : AugBPlusStore α M}
    (hs : StoreInv t φ s) (x : α) : StoreInv t φ (deleteStoreM t φ s x).ret := by
  have hwf_bp : (deleteStoreM t φ s x).ret.tree.toBPlusTree.IsWF t := by
    rw [toBPlusTree_deleteStoreM]
    exact hs.wf.bptree.erase x
  have hval := valid_eraseSubtreeM t φ x s.tree hs.wf.cache
  have hcol : CacheValid φ (deleteStoreM t φ s x).ret.tree ∧
      (deleteStoreM t φ s x).ret.rootAgg =
        rangeAggregateList φ (deleteStoreM t φ s x).ret.tree.toList := by
    unfold deleteStoreM
    simp only [TimeM.ret_bind, TimeM.ret_pure]
    rcases hval with ⟨ha, hcv⟩
    generalize (eraseSubtreeM t φ x s.tree).ret = p at ha hcv ⊢
    rcases p with ⟨a, tr⟩
    cases tr with
    | leaf entries => exact ⟨hcv, ha⟩
    | node fa f rs =>
      cases rs with
      | nil =>
        cases hcv with
        | node hfa hcf _ _ => exact ⟨hcf, hfa⟩
      | cons b tl => exact ⟨hcv, ha⟩
  exact ⟨⟨hwf_bp, hcol.1⟩, hcol.2⟩

/-- `toFinset` after `deleteStoreM` equals `s.tree.toFinset.erase x`. -/
theorem toFinset_deleteStoreM {t : ℕ} {φ : α → M} {s : AugBPlusStore α M}
    (hs : StoreInv t φ s) (x : α) :
    (deleteStoreM t φ s x).ret.tree.toFinset = s.tree.toFinset.erase x := by
  ext y
  simp only [mem_toFinset, mem_toList_iff_mem_bptree, Finset.mem_erase]
  rw [toBPlusTree_deleteStoreM, BPlusTree.toList_erase hs.wf.bptree x,
    Cslib.SortedAssoc.mem_erase_iff]
  exact ⟨fun ⟨hmem, hne⟩ ↦ ⟨hne, hmem⟩, fun ⟨hne, hmem⟩ ↦ ⟨hmem, hne⟩⟩

/-- Time bound for `deleteStoreM`: at most `(14 * t) * h = (7 * B) * h` ticks. -/
theorem time_deleteStoreM_le {t : ℕ} {φ : α → M} {s : AugBPlusStore α M}
    (hs : StoreInv t φ s) (x : α) :
    (deleteStoreM t φ s x).time ≤ 14 * t * s.tree.height := by
  unfold deleteStoreM
  simp only [TimeM.time_bind, TimeM.time_pure, add_zero]
  exact time_eraseSubtreeM_le hs.wf.bptree.two_le φ x s.tree
    hs.wf.bptree.width_le hs.wf.bptree.occupied_of_mem_children hs.wf.bptree.balanced

end Deletion

end AugBPlusTree

/-! ### Theorem 5.2 (`thm:bptree-rsos`): Aggregate-augmented B+-tree RSOS realization -/

section Theorem52

variable {α : Type} {M : Type u} [LinearOrder α] [AddMonoid M]

/-- Theorem 5.2 (`thm:bptree-rsos`): timed RSOS realization via an aggregate-augmented B+-tree of
minimum degree `t ≥ 2` (maximum internal page fanout `B = 2 * t`). -/
abbrev augBPlusTreeTimedRSOS (t : ℕ) (ht : 2 ≤ t) (φ : α → M) : TimedRSOS α M φ where
  State := AugBPlusStore α M
  toFinset s := s.tree.toFinset
  Inv s := AugBPlusTree.StoreInv t φ s
  empty := AugBPlusTree.emptyStore
  inv_empty := AugBPlusTree.storeInv_empty ht φ
  toFinset_empty := AugBPlusTree.toFinset_emptyStore
  sizeM := AugBPlusTree.sizeM
  aggregateM s l u := AugBPlusTree.aggregateM φ l u s.tree
  rankM s z := AugBPlusTree.rankM z s.tree
  selectM s r := AugBPlusTree.selectM r s.tree
  enumerateM s l u := AugBPlusTree.enumerateM l u s.tree
  insertM s x := AugBPlusTree.insertStoreM t φ s x
  deleteM s x := AugBPlusTree.deleteStoreM t φ s x
  size_spec _ hs := AugBPlusTree.ret_sizeM hs
  aggregate_spec _ hs l u := AugBPlusTree.ret_aggregateM φ hs.wf l u
  rank_spec _ hs z := AugBPlusTree.ret_rankM hs.wf z
  select_spec _ hs r := AugBPlusTree.ret_selectM hs.wf r
  enumerate_spec _ hs l u := AugBPlusTree.ret_enumerateM hs.wf l u
  inv_insert _ hs x := AugBPlusTree.storeInv_insertStoreM hs x
  toFinset_insert _ hs x := AugBPlusTree.toFinset_insertStoreM hs x
  inv_delete _ hs x := AugBPlusTree.storeInv_deleteStoreM hs x
  toFinset_delete _ hs x := AugBPlusTree.toFinset_deleteStoreM hs x

/-- Untimed RSOS realization obtained by erasing timing annotations from
`augBPlusTreeTimedRSOS`. -/
abbrev augBPlusTreeRSOS (t : ℕ) (ht : 2 ≤ t) (φ : α → M) : RSOS α M φ :=
  (augBPlusTreeTimedRSOS t ht φ).toRSOS

/-- Theorem 5.2 (`thm:bptree-rsos`), exact non-asymptotic bounds on every well-formed store state
`s` of minimum degree `t ≥ 2` (page capacity `B = 2 * t`) and height `h = s.tree.height`:
- `size`: `1` tick (`O(1)`);
- `Rank`, `Select`: `≤ 4 * t * h` (`O(h)` for fixed `B`);
- `Aggregate`: `≤ 12 * t * h` (`O(B h)` / `O(h)` for fixed `B`);
- `Enumerate`: `≤ 12 * t * h + 6 * |X ∩ [l, u)|` (`O(h + k)` for fixed `B`);
- `Insert`: `≤ 10 * t * h` (`O(B h)` / `O(h)` for fixed `B`);
- `Delete`: `≤ 14 * t * h` (`O(B h)` / `O(h)` for fixed `B`);
- two-sided logarithmic height bounds (`h = Θ(log_B n)` when `|X| ≥ 1`). -/
theorem theorem_5_2_exact {t : ℕ} (ht : 2 ≤ t) (φ : α → M)
    {s : AugBPlusStore α M} (hs : AugBPlusTree.StoreInv t φ s) :
    let O := augBPlusTreeTimedRSOS t ht φ
    let h := s.tree.height
    (O.sizeM s).time = 1 ∧
      (∀ z, (O.rankM s z).time ≤ 4 * t * h) ∧
      (∀ r, (O.selectM s r).time ≤ 4 * t * h) ∧
      (∀ l u, (O.aggregateM s l u).time ≤ 12 * t * h) ∧
      (∀ l u, (O.enumerateM s l u).time ≤
        12 * t * h + 6 * (rangeSlice s.tree.toFinset l u).card) ∧
      (∀ x, (O.insertM s x).time ≤ 10 * t * h) ∧
      (∀ x, (O.deleteM s x).time ≤ 14 * t * h) ∧
      (1 ≤ s.tree.toFinset.card →
        Nat.log (2 * t) s.tree.toFinset.card + 1 ≤ h ∧
          h ≤ 2 * Nat.log (2 * t) s.tree.toFinset.card + 2) := by
  refine ⟨AugBPlusTree.time_sizeM s, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z
    exact AugBPlusTree.time_rankM_le ht z s.tree hs.wf.bptree.width_le
      hs.wf.bptree.occupied_of_mem_children hs.wf.bptree.balanced
  · intro r
    exact AugBPlusTree.time_selectM_le ht s.tree r hs.wf.bptree.width_le
      hs.wf.bptree.occupied_of_mem_children hs.wf.bptree.balanced
  · intro l u
    exact AugBPlusTree.time_aggregateM_le φ hs.wf l u
  · intro l u
    exact AugBPlusTree.time_enumerateM_le hs.wf l u
  · intro x
    exact AugBPlusTree.time_insertStoreM_le hs x
  · intro x
    exact AugBPlusTree.time_deleteStoreM_le hs x
  · intro hne
    have hcard : s.tree.size = s.tree.toFinset.card :=
      (AugBPlusTree.card_toFinset_eq_size hs.wf.bptree.sorted).symm
    have hpos : 1 ≤ s.tree.size := by omega
    rw [← hcard]
    exact ⟨hs.wf.log_le_height hpos, hs.wf.height_le_two_mul_log⟩

/-- Valid store state bundled with its invariant, used as the domain of `Cslib.CostIsBigO`
asymptotic bounds in Theorem 5.2 for fixed page size `B = 2 * t`. -/
abbrev WFStore (t : ℕ) (φ : α → M) : Type u :=
  { s : AugBPlusStore α M // AugBPlusTree.StoreInv t φ s }

/-- Theorem 5.2 (`thm:bptree-rsos`), `Rank` asymptotic bound: `O(h)` for fixed `B = 2 * t`. -/
theorem theorem_5_2_rank_isBigO {t : ℕ} (ht : 2 ≤ t) (φ : α → M) :
    CostIsBigO Filter.atTop (fun h : ℕ ↦ (h : ℝ))
      (fun p : WFStore t φ × Bound α ↦ p.1.1.tree.height)
      (fun p ↦ ((augBPlusTreeTimedRSOS t ht φ).rankM p.1.1 p.2).time) :=
  CostIsBigO.of_le_add_mul 0 (4 * t) fun p ↦ by
    simpa using (theorem_5_2_exact ht φ p.1.2).2.1 p.2

/-- Theorem 5.2 (`thm:bptree-rsos`), `Select` asymptotic bound: `O(h)` for fixed `B = 2 * t`. -/
theorem theorem_5_2_select_isBigO {t : ℕ} (ht : 2 ≤ t) (φ : α → M) :
    CostIsBigO Filter.atTop (fun h : ℕ ↦ (h : ℝ))
      (fun p : WFStore t φ × ℕ ↦ p.1.1.tree.height)
      (fun p ↦ ((augBPlusTreeTimedRSOS t ht φ).selectM p.1.1 p.2).time) :=
  CostIsBigO.of_le_add_mul 0 (4 * t) fun p ↦ by
    simpa using (theorem_5_2_exact ht φ p.1.2).2.2.1 p.2

/-- Theorem 5.2 (`thm:bptree-rsos`), `Aggregate` asymptotic bound: `O(h)` for fixed `B = 2 * t`. -/
theorem theorem_5_2_aggregate_isBigO {t : ℕ} (ht : 2 ≤ t) (φ : α → M) :
    CostIsBigO Filter.atTop (fun h : ℕ ↦ (h : ℝ))
      (fun p : WFStore t φ × Bound α × Bound α ↦ p.1.1.tree.height)
      (fun p ↦ ((augBPlusTreeTimedRSOS t ht φ).aggregateM p.1.1 p.2.1 p.2.2).time) :=
  CostIsBigO.of_le_add_mul 0 (12 * t) fun p ↦ by
    simpa using (theorem_5_2_exact ht φ p.1.2).2.2.2.1 p.2.1 p.2.2

/-- Theorem 5.2 (`thm:bptree-rsos`), `Enumerate` asymptotic bound: `O(h + k)` for fixed
`B = 2 * t`, where `k = |X ∩ [l, u)|`. -/
theorem theorem_5_2_enumerate_isBigO {t : ℕ} (ht : 2 ≤ t) (φ : α → M) :
    CostIsBigO Filter.atTop (fun s : ℕ ↦ (s : ℝ))
      (fun p : WFStore t φ × Bound α × Bound α ↦
        p.1.1.tree.height + (rangeSlice p.1.1.tree.toFinset p.2.1 p.2.2).card)
      (fun p ↦ ((augBPlusTreeTimedRSOS t ht φ).enumerateM p.1.1 p.2.1 p.2.2).time) :=
  CostIsBigO.of_le_add_mul 0 (12 * t) fun p ↦ by
    have h := (theorem_5_2_exact ht φ p.1.2).2.2.2.2.1 p.2.1 p.2.2
    have hmul : 6 * (rangeSlice p.1.1.tree.toFinset p.2.1 p.2.2).card ≤
        12 * t * (rangeSlice p.1.1.tree.toFinset p.2.1 p.2.2).card :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.zero_add, Nat.mul_add]
    omega

/-- Theorem 5.2 (`thm:bptree-rsos`), `Insert` asymptotic bound: `O(h)` for fixed `B = 2 * t`. -/
theorem theorem_5_2_insert_isBigO {t : ℕ} (ht : 2 ≤ t) (φ : α → M) :
    CostIsBigO Filter.atTop (fun h : ℕ ↦ (h : ℝ))
      (fun p : WFStore t φ × α ↦ p.1.1.tree.height)
      (fun p ↦ ((augBPlusTreeTimedRSOS t ht φ).insertM p.1.1 p.2).time) :=
  CostIsBigO.of_le_add_mul 0 (10 * t) fun p ↦ by
    simpa using (theorem_5_2_exact ht φ p.1.2).2.2.2.2.2.1 p.2

/-- Theorem 5.2 (`thm:bptree-rsos`), `Delete` asymptotic bound: `O(h)` for fixed `B = 2 * t`. -/
theorem theorem_5_2_delete_isBigO {t : ℕ} (ht : 2 ≤ t) (φ : α → M) :
    CostIsBigO Filter.atTop (fun h : ℕ ↦ (h : ℝ))
      (fun p : WFStore t φ × α ↦ p.1.1.tree.height)
      (fun p ↦ ((augBPlusTreeTimedRSOS t ht φ).deleteM p.1.1 p.2).time) :=
  CostIsBigO.of_le_add_mul 0 (14 * t) fun p ↦ by
    simpa using (theorem_5_2_exact ht φ p.1.2).2.2.2.2.2.2.1 p.2

end Theorem52

end Papers.arxiv_2603_19820
