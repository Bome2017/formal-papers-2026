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

public import CslibFrontier.DataStructure.BPlusTree.Basic
public import CslibFrontier.DataStructure.BPlusTree.Height
public import CslibFrontier.DataStructure.BPlusTree.Lookup
public import Papers.arxiv_2603_19820.Model
import Mathlib.Tactic.Ring

/-!
# Aggregate-Augmented B+-Trees: Carrier, Height Bounds, and Order-Statistic Queries

Formalization of Definition 5.1 (aggregate-augmented B+-tree) and the height, `Rank`, and `Select`
components of Theorem 5.2 (`thm:bptree-rsos`) of Elvio G. Amparore,
*"Range-Based Set Reconciliation via Range-Summarizable Order-Statistics Stores"*
(`arXiv:2603.19820`), built directly over `Cslib.DataStructure.BPlusTree` from `CslibFrontier`.

Every internal child reference caches `RangeAggregate M = (|S|, Σ(S))` for its descendant subset
`S`. The forgetful projection `AugBPlusTree.toBPlusTree` maps each augmented tree to its underlying
`Cslib.DataStructure.BPlusTree α Unit`, inheriting `IsWF`, `Occupied`, `Balanced`, `Separated`,
and `IsWF.height_le_log`.

## Main definitions

- `AugBranch`, `AugBPlusTree`, `AugBPlusStore`: aggregate-augmented B+-tree and top-level store.
- `AugBPlusTree.toBPlusTree`, `AugBPlusTree.toList`, `AugBPlusTree.toFinset`,
  `AugBPlusTree.CacheValid`, `AugBPlusTree.IsWF`, `AugBPlusTree.StoreInv`.
- `AugBPlusTree.sizeM`, `AugBPlusTree.rankM`, `AugBPlusTree.selectM`: cost-tracked (`TimeM ℕ`)
  cardinality and order-statistic queries using cached subtree counts.
- `AugBPlusTree.bdryCount`, `AugBPlusTree.rangeFilter`: shared helpers for two-boundary range
  queries (`AugBPlusTreeRange`).

## Main results

- `AugBPlusTree.IsWF.height_le_log`, `AugBPlusTree.IsWF.height_le_two_mul_log`,
  `AugBPlusTree.IsWF.log_le_height`: two-sided logarithmic height bounds `h = Θ(log_B n)` for
  `B = 2 * t`.
- `AugBPlusTree.ret_rankM`, `AugBPlusTree.time_rankM_le`: `Rank(z)` correctness and `O(B h)` time.
- `AugBPlusTree.ret_selectM`, `AugBPlusTree.time_selectM_le`: `Select(r)` correctness and
  `O(B h)` time.
-/

public section

universe u

namespace Papers.arxiv_2603_19820

open Cslib.Algorithms.Lean
open Cslib.DataStructure (BPlusTree)

/-! ### Aggregate-augmented B+-tree carrier (Definition 5.1) -/

/-- One `(separator, cached aggregate, child)` branch of an internal node in an
aggregate-augmented B+-tree. -/
@[ext]
structure AugBranch (α : Type) (M : Type u) (T : Type u) where
  /-- Separator key bounding `child` from below (`sep ≤ k`) and preceding children from above. -/
  sep : α
  /-- Cached range aggregate `A(S) = (|S|, Σ(S))` of the child subtree. -/
  agg : RangeAggregate M
  /-- Child subtree reference. -/
  child : T
  deriving DecidableEq, Repr

/-- An aggregate-augmented B+-tree (Definition 5.1): leaves hold sorted keys of `α`, and every
child reference of an internal node caches the range aggregate `A(S) = (|S|, Σ(S))` of its
descendant keys. -/
inductive AugBPlusTree (α : Type) (M : Type u) : Type u where
  /-- Leaf node storing ordered keys from `α`. -/
  | leaf (entries : List α) : AugBPlusTree α M
  /-- Internal node storing `(firstAgg, first)` followed by `(sep, agg, child)` branches. -/
  | node (firstAgg : RangeAggregate M) (first : AugBPlusTree α M)
      (rest : List (AugBranch α M (AugBPlusTree α M))) : AugBPlusTree α M

/-- Top-level store bundling an aggregate-augmented B+-tree with its cached root aggregate total
(mirroring the `MDB_db` root metadata in Figure 1, `main.tex:998-999`). -/
@[ext]
structure AugBPlusStore (α : Type) (M : Type u) where
  /-- Cached aggregate `A(X)` of the entire stored set `X`. -/
  rootAgg : RangeAggregate M
  /-- Underlying aggregate-augmented B+-tree. -/
  tree : AugBPlusTree α M

namespace AugBPlusTree

/-- Helper for well-founded recursion: a branch's child has strictly smaller `sizeOf` than the
branch itself. -/
theorem sizeOf_child_lt_branch {α : Type} {M : Type u}
    (b : AugBranch α M (AugBPlusTree α M)) : sizeOf b.child < sizeOf b := by
  cases b
  simp only [AugBranch.mk.sizeOf_spec]
  omega

/-- Helper for well-founded recursion: any child in `rest` has strictly smaller `sizeOf` than
`rest`. -/
theorem sizeOf_child_lt_of_mem {α : Type} {M : Type u}
    {b : AugBranch α M (AugBPlusTree α M)} {rest : List (AugBranch α M (AugBPlusTree α M))}
    (hb : b ∈ rest) : sizeOf b.child < sizeOf rest :=
  (sizeOf_child_lt_branch b).trans (List.sizeOf_lt_of_mem hb)

variable {α : Type} {M : Type u}

mutual
/-- Forgetful projection to `Cslib.DataStructure.BPlusTree α Unit`. -/
@[expose] def toBPlusTree : AugBPlusTree α M → BPlusTree α Unit
  | .leaf entries => .leaf (entries.map fun x ↦ (x, ()))
  | .node _ first rest => .node first.toBPlusTree (toBPlusTreeRest rest)

/-- Forgetful projection of a branch list to `BPlusTree.Branch α Unit`. -/
@[expose] def toBPlusTreeRest :
    List (AugBranch α M (AugBPlusTree α M)) → List (BPlusTree.Branch α Unit)
  | [] => []
  | b :: rest => (b.sep, b.child.toBPlusTree) :: toBPlusTreeRest rest
end

@[simp] theorem toBPlusTree_leaf (entries : List α) :
    (leaf entries : AugBPlusTree α M).toBPlusTree = .leaf (entries.map fun x ↦ (x, ())) := rfl

@[simp] theorem toBPlusTree_node (firstAgg : RangeAggregate M) (first : AugBPlusTree α M)
    (rest : List (AugBranch α M (AugBPlusTree α M))) :
    (node firstAgg first rest).toBPlusTree = .node first.toBPlusTree (toBPlusTreeRest rest) := rfl

@[simp] theorem toBPlusTreeRest_nil :
    toBPlusTreeRest ([] : List (AugBranch α M (AugBPlusTree α M))) = [] := rfl

@[simp] theorem toBPlusTreeRest_cons (b : AugBranch α M (AugBPlusTree α M))
    (rest : List (AugBranch α M (AugBPlusTree α M))) :
    toBPlusTreeRest (b :: rest) = (b.sep, b.child.toBPlusTree) :: toBPlusTreeRest rest := rfl

/-- `toBPlusTreeRest` equals mapping `fun b ↦ (b.sep, b.child.toBPlusTree)`. -/
theorem toBPlusTreeRest_eq_map (rest : List (AugBranch α M (AugBPlusTree α M))) :
    toBPlusTreeRest rest = rest.map fun b ↦ (b.sep, b.child.toBPlusTree) := by
  induction rest with
  | nil => rfl
  | cons b tl ih => simp [ih]

/-- Length of `toBPlusTreeRest` equals `rest.length`. -/
@[simp] theorem length_toBPlusTreeRest (rest : List (AugBranch α M (AugBPlusTree α M))) :
    (toBPlusTreeRest rest).length = rest.length := by
  rw [toBPlusTreeRest_eq_map, List.length_map]

/-- Keys stored in the leaves from left to right. -/
@[expose] def toList (tr : AugBPlusTree α M) : List α :=
  tr.toBPlusTree.keys

/-- Tree height (counting nodes along a root-to-leaf path; a leaf has height `1`). -/
@[expose] def height (tr : AugBPlusTree α M) : ℕ :=
  tr.toBPlusTree.height

/-- Number of entries stored in the tree. -/
@[expose] def size (tr : AugBPlusTree α M) : ℕ :=
  tr.toBPlusTree.size

/-- Node width (entries in a leaf, separators in an internal node). -/
@[expose] def width (tr : AugBPlusTree α M) : ℕ :=
  tr.toBPlusTree.width

/-- Finite set of stored keys. -/
def toFinset [DecidableEq α] (tr : AugBPlusTree α M) : Finset α :=
  tr.toList.toFinset

/-- Membership in `toFinset` is membership in `toList`. -/
@[simp] theorem mem_toFinset [DecidableEq α] {tr : AugBPlusTree α M} {x : α} :
    x ∈ tr.toFinset ↔ x ∈ tr.toList := by
  simp [toFinset]

/-- Membership in `tr.toList` is equivalent to membership of `(x, ())` in
`tr.toBPlusTree.toList`. -/
theorem mem_toList_iff_mem_bptree {tr : AugBPlusTree α M} {x : α} :
    x ∈ tr.toList ↔ (x, ()) ∈ tr.toBPlusTree.toList := by
  simp only [toList, BPlusTree.keys, List.mem_map]
  exact ⟨fun ⟨⟨_, ⟨⟩⟩, hm, hk⟩ ↦ hk ▸ hm, fun hm ↦ ⟨(x, ()), hm, rfl⟩⟩

@[simp] theorem toList_leaf (entries : List α) :
    (leaf entries : AugBPlusTree α M).toList = entries := by
  simp [toList, BPlusTree.keys, BPlusTree.toList, Function.comp_def]

/-- Flattening `toBPlusTreeRest` keys equals flat-mapping `b.child.toList`. -/
theorem keys_flatMap_toBPlusTreeRest (rest : List (AugBranch α M (AugBPlusTree α M))) :
    ((toBPlusTreeRest rest).flatMap fun e ↦ e.child.toList).map Prod.fst =
      rest.flatMap fun b ↦ b.child.toList := by
  induction rest with
  | nil => rfl
  | cons b tl ih =>
    simp only [toBPlusTreeRest_cons, List.flatMap_cons, List.map_append, BPlusTree.Branch.child_mk,
      ih]
    rfl

@[simp] theorem toList_node (firstAgg : RangeAggregate M) (first : AugBPlusTree α M)
    (rest : List (AugBranch α M (AugBPlusTree α M))) :
    (node firstAgg first rest).toList =
      first.toList ++ rest.flatMap fun b ↦ b.child.toList := by
  simp only [toList, BPlusTree.keys, toBPlusTree_node, BPlusTree.toList_node, List.map_append,
    keys_flatMap_toBPlusTreeRest]

@[simp] theorem length_toList (tr : AugBPlusTree α M) : tr.toList.length = tr.size := by
  rw [toList, size, BPlusTree.keys, BPlusTree.size, List.length_map]

@[simp] theorem height_leaf (entries : List α) : (leaf entries : AugBPlusTree α M).height = 1 := by
  simp [height]

/-- Every tree has height at least `1`. -/
theorem height_pos (tr : AugBPlusTree α M) : 1 ≤ tr.height :=
  BPlusTree.height_pos

@[simp] theorem width_leaf (entries : List α) :
    (leaf entries : AugBPlusTree α M).width = entries.length := by
  simp [width, BPlusTree.width]

@[simp] theorem width_node (firstAgg : RangeAggregate M) (first : AugBPlusTree α M)
    (rest : List (AugBranch α M (AugBPlusTree α M))) :
    (node firstAgg first rest).width = rest.length := by
  simp [width, BPlusTree.width]

@[simp] theorem size_leaf (entries : List α) :
    (leaf entries : AugBPlusTree α M).size = entries.length := by
  rw [← length_toList, toList_leaf]

/-- The cached-aggregate invariant (Definition 5.1): every child reference in every internal node
stores the exact range aggregate `A(S) = (|S|, Σ(S))` of its descendant keys. -/
inductive CacheValid [AddMonoid M] (φ : α → M) : AugBPlusTree α M → Prop where
  /-- A leaf has no internal child references. -/
  | leaf (entries : List α) : CacheValid φ (.leaf entries)
  /-- Every child reference stores the exact aggregate of its subtree, and subtrees are valid. -/
  | node {firstAgg : RangeAggregate M} {first : AugBPlusTree α M}
      {rest : List (AugBranch α M (AugBPlusTree α M))} :
      firstAgg = rangeAggregateList φ first.toList →
      CacheValid φ first →
      (∀ b ∈ rest, b.agg = rangeAggregateList φ b.child.toList) →
      (∀ b ∈ rest, CacheValid φ b.child) →
      CacheValid φ (.node firstAgg first rest)

/-- Well-formedness of an aggregate-augmented B+-tree of minimum degree `t` (maximum `B = 2 * t`
children per internal page): the underlying B+-tree is well-formed (`BPlusTree.IsWF t`) and every
cached child aggregate is exact (`CacheValid φ`). -/
structure IsWF [LinearOrder α] [AddMonoid M] (t : ℕ) (φ : α → M)
    (tr : AugBPlusTree α M) : Prop where
  /-- Underlying `Cslib.DataStructure.BPlusTree` well-formedness. -/
  bptree : tr.toBPlusTree.IsWF t
  /-- Cached child aggregates match subtree contents. -/
  cache : CacheValid φ tr

/-- Structural invariant for the top-level `AugBPlusStore`. -/
structure StoreInv [LinearOrder α] [AddMonoid M] (t : ℕ) (φ : α → M)
    (s : AugBPlusStore α M) : Prop where
  /-- The underlying tree is well-formed and cache-valid. -/
  wf : s.tree.IsWF t φ
  /-- The stored root aggregate matches the entire tree. -/
  rootAgg_eq : s.rootAgg = rangeAggregateList φ s.tree.toList

/-- The empty aggregate-augmented B+-tree (an empty leaf). -/
@[expose] def empty : AugBPlusTree α M := .leaf []

/-- The empty `AugBPlusStore`. -/
@[expose] def emptyStore [Zero M] : AugBPlusStore α M := ⟨0, .leaf []⟩

/-- The empty store represents the empty finite set `∅`. -/
@[simp] theorem toFinset_emptyStore [DecidableEq α] [Zero M] :
    (emptyStore : AugBPlusStore α M).tree.toFinset = ∅ := by
  simp [emptyStore, toFinset]

/-- The empty store satisfies `StoreInv t φ` for any `t ≥ 2`. -/
theorem storeInv_empty [LinearOrder α] [AddMonoid M] {t : ℕ} (ht : 2 ≤ t) (φ : α → M) :
    StoreInv t φ (emptyStore : AugBPlusStore α M) := by
  refine ⟨⟨?_, .leaf []⟩, by simp [emptyStore]⟩
  exact ⟨ht, by simp [emptyStore, BPlusTree.width], fun h ↦ absurd rfl (h []),
    by simp [emptyStore, BPlusTree.children], .leaf, .leaf, by simp [emptyStore]⟩

/-- Timed `size()` on an `AugBPlusStore`, returning the cached root count in `O(1)` time. -/
def sizeM (s : AugBPlusStore α M) : TimeM ℕ ℕ :=
  tickAdd 1 (pure s.rootAgg.count)

/-- `sizeM` takes exactly `1` tick. -/
@[simp] theorem time_sizeM (s : AugBPlusStore α M) : (sizeM s).time = 1 := by
  simp [sizeM]

section SortedBridge

variable [LinearOrder α]

/-- On any tree whose underlying `BPlusTree` has sorted entries, `toList` is strictly increasing. -/
theorem pairwise_lt_toList_of_sorted {tr : AugBPlusTree α M}
    (hs : tr.toBPlusTree.toList.IsSortedAssoc) :
    tr.toList.Pairwise (· < ·) :=
  List.isSortedAssoc_iff_pairwise.mp hs

/-- On any tree with sorted entries, `tr.toFinset.sort (· ≤ ·) = tr.toList`. -/
theorem sort_toFinset_eq_toList {tr : AugBPlusTree α M}
    (hs : tr.toBPlusTree.toList.IsSortedAssoc) :
    tr.toFinset.sort (· ≤ ·) = tr.toList := by
  have hp : tr.toList.Pairwise (· < ·) := pairwise_lt_toList_of_sorted hs
  have hnodup : tr.toList.Nodup := hp.imp fun h ↦ h.ne
  have hperm : List.Perm (tr.toFinset.sort (· ≤ ·)) tr.toList := by
    rw [List.perm_ext_iff_of_nodup (tr.toFinset.sort_nodup (· ≤ ·)) hnodup]
    intro x
    simp [toFinset]
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ absurd (h1.trans h2) (lt_irrefl _))
    (pairwise_lt_sort tr.toFinset) hp

/-- On any tree with sorted entries, `tr.toFinset.card = tr.size`. -/
theorem card_toFinset_eq_size {tr : AugBPlusTree α M}
    (hs : tr.toBPlusTree.toList.IsSortedAssoc) :
    tr.toFinset.card = tr.size := by
  have hp : tr.toList.Pairwise (· < ·) := pairwise_lt_toList_of_sorted hs
  have hnodup : tr.toList.Nodup := hp.imp fun h ↦ h.ne
  rw [toFinset, List.toFinset_card_of_nodup hnodup, length_toList]

/-- Correctness of `sizeM`: returns `s.tree.toFinset.card`. -/
theorem ret_sizeM [AddMonoid M] {t : ℕ} {φ : α → M} {s : AugBPlusStore α M}
    (h : StoreInv t φ s) :
    (sizeM s).ret = s.tree.toFinset.card := by
  simp [sizeM, h.rootAgg_eq, card_toFinset_eq_size h.wf.bptree.sorted]

/-- Filtering `tr.toList` by `[l, u)` equals the sorted list of `rangeSlice tr.toFinset l u`. -/
theorem filter_toList_eq_sort_rangeSlice {tr : AugBPlusTree α M}
    (hs : tr.toBPlusTree.toList.IsSortedAssoc) (l u : Bound α) :
    (tr.toList.filter fun x ↦ decide (l ≤ Bound.ofKey x ∧ Bound.ofKey x < u)) =
      (rangeSlice tr.toFinset l u).sort (· ≤ ·) := by
  have hp : (tr.toList.filter fun x ↦ decide (l ≤ Bound.ofKey x ∧ Bound.ofKey x < u)).Pairwise
      (· < ·) := (pairwise_lt_toList_of_sorted hs).filter _
  have hnodup : (tr.toList.filter fun x ↦ decide (l ≤ Bound.ofKey x ∧ Bound.ofKey x < u)).Nodup :=
    hp.imp fun h ↦ h.ne
  have hperm : List.Perm
      (tr.toList.filter fun x ↦ decide (l ≤ Bound.ofKey x ∧ Bound.ofKey x < u))
      ((rangeSlice tr.toFinset l u).sort (· ≤ ·)) := by
    rw [List.perm_ext_iff_of_nodup hnodup ((rangeSlice tr.toFinset l u).sort_nodup (· ≤ ·))]
    intro x
    simp [toFinset]
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ absurd (h1.trans h2) (lt_irrefl _))
    hp (pairwise_lt_sort _)

end SortedBridge

/-! ### Two-sided logarithmic height bounds `h = Θ(log_B n)` (Theorem 5.2) -/

section HeightBounds

/-- Upper bound on the size of a balanced `BPlusTree` of height `h` whose nodes have width at most
`2 * t - 1`: `size ≤ (2 * t - 1) * (2 * t) ^ (h - 1)`. -/
private theorem bptree_size_le_pow {β : Type*} {t : ℕ} (ht : 2 ≤ t) {tr : BPlusTree α β}
    (hw : tr.width ≤ 2 * t - 1) (ho : ∀ c ∈ tr.children, BPlusTree.Occupied t c)
    (hb : BPlusTree.Balanced tr) :
    tr.size ≤ (2 * t - 1) * (2 * t) ^ (tr.height - 1) := by
  induction tr with
  | leaf entries =>
    simpa [BPlusTree.width, BPlusTree.size_leaf, BPlusTree.height_leaf] using hw
  | node first rest ihf ihr =>
    have hf_le : first.size ≤ (2 * t - 1) * (2 * t) ^ (first.height - 1) := by
      have hof := ho first List.mem_cons_self
      exact ihf hof.width_le (fun c hc ↦ hof.of_mem_children hc) hb.first
    have hr_le : ∀ e ∈ rest, e.child.size ≤ (2 * t - 1) * (2 * t) ^ (first.height - 1) := by
      intro e he
      have hoe := ho e.child (List.mem_cons_of_mem _ (List.mem_map_of_mem he))
      have hh := hb.height_of_mem_rest he
      rw [← hh]
      exact ihr e he hoe.width_le (fun c hc ↦ hoe.of_mem_children hc) (hb.of_mem_rest he)
    have hsum_le :
        ∀ (ls : List (BPlusTree.Branch α β)) (K : ℕ),
          (∀ e ∈ ls, e.child.size ≤ K) →
          (ls.map fun e ↦ e.child.size).sum ≤ ls.length * K := by
      intro ls K hls
      induction ls with
      | nil => simp
      | cons e tl iht =>
        have he := hls e (List.mem_cons_self ..)
        have htl := iht fun d hd ↦ hls d (List.mem_cons_of_mem _ hd)
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
        omega
    have hrest_sum := hsum_le rest ((2 * t - 1) * (2 * t) ^ (first.height - 1)) hr_le
    have hht : (BPlusTree.node first rest).height = first.height + 1 := hb.height_node
    have hsz : (BPlusTree.node first rest).size =
        first.size + (rest.map fun e ↦ e.child.size).sum := BPlusTree.size_node
    have hrest_len : rest.length + 1 ≤ 2 * t := by
      simp only [BPlusTree.width_node] at hw
      omega
    have h1 : (BPlusTree.node first rest).size ≤
        (rest.length + 1) * ((2 * t - 1) * (2 * t) ^ (first.height - 1)) := by
      rw [hsz, Nat.add_mul, Nat.one_mul, Nat.add_comm]
      exact Nat.add_le_add hrest_sum hf_le
    have h2 : (rest.length + 1) * ((2 * t - 1) * (2 * t) ^ (first.height - 1)) ≤
        (2 * t) * ((2 * t - 1) * (2 * t) ^ (first.height - 1)) :=
      Nat.mul_le_mul_right _ hrest_len
    have hfpos : 1 ≤ first.height := BPlusTree.height_pos
    have hpow : (2 * t) * ((2 * t - 1) * (2 * t) ^ (first.height - 1)) =
        (2 * t - 1) * (2 * t) ^ first.height := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : first.height ≠ 0)
      rw [hm, Nat.succ_sub_one, Nat.pow_succ]
      ring
    rw [hht, Nat.add_sub_cancel]
    exact h1.trans (h2.trans hpow.le)

/-- Upper height bound inherited from `Cslib.DataStructure.BPlusTree.IsWF.height_le_log`:
`h ≤ Nat.log t n + 1`. -/
theorem IsWF.height_le_log [LinearOrder α] [AddMonoid M] {t : ℕ} {φ : α → M}
    {tr : AugBPlusTree α M} (h : tr.IsWF t φ) :
    tr.height ≤ Nat.log t tr.size + 1 :=
  h.bptree.height_le_log

/-- Upper height bound in base `B = 2 * t`: `h ≤ 2 * Nat.log (2 * t) n + 2`. -/
theorem IsWF.height_le_two_mul_log [LinearOrder α] [AddMonoid M] {t : ℕ} {φ : α → M}
    {tr : AugBPlusTree α M} (h : tr.IsWF t φ) :
    tr.height ≤ 2 * Nat.log (2 * t) tr.size + 2 := by
  have ht : 2 ≤ t := h.bptree.two_le
  rcases Nat.lt_or_ge tr.height 2 with h1 | h2
  · omega
  · have hpow : t ^ (tr.height - 1) ≤ tr.size := h.bptree.pow_le_size h2
    have hsq : 2 * t ≤ t * t := Nat.mul_le_mul_right t ht
    have hpow2 : (2 * t) ^ ((tr.height - 1) / 2) ≤ t ^ (tr.height - 1) := by
      calc (2 * t) ^ ((tr.height - 1) / 2)
          ≤ (t * t) ^ ((tr.height - 1) / 2) := Nat.pow_le_pow_left hsq _
        _ = (t ^ 2) ^ ((tr.height - 1) / 2) := by rw [Nat.pow_two]
        _ = t ^ (2 * ((tr.height - 1) / 2)) := (Nat.pow_mul t 2 _).symm
        _ ≤ t ^ (tr.height - 1) := Nat.pow_le_pow_right (by omega) (Nat.mul_div_le _ 2)
    have hlog : (tr.height - 1) / 2 ≤ Nat.log (2 * t) tr.size :=
      Nat.le_log_of_pow_le (by omega) (hpow2.trans hpow)
    omega

/-- Lower height bound in base `B = 2 * t`: for any nonempty well-formed tree (`1 ≤ n`),
`Nat.log (2 * t) n + 1 ≤ h`. Together with `height_le_two_mul_log`, this establishes
`h = Θ(log_B n)` for `B = 2 * t`. -/
theorem IsWF.log_le_height [LinearOrder α] [AddMonoid M] {t : ℕ} {φ : α → M}
    {tr : AugBPlusTree α M} (h : tr.IsWF t φ) (hne : 1 ≤ tr.size) :
    Nat.log (2 * t) tr.size + 1 ≤ tr.height := by
  have ht : 2 ≤ t := h.bptree.two_le
  have hsz : tr.size ≤ (2 * t - 1) * (2 * t) ^ (tr.height - 1) :=
    bptree_size_le_pow ht h.bptree.width_le h.bptree.occupied_of_mem_children h.bptree.balanced
  have hlt : tr.size < (2 * t) ^ tr.height := by
    have hpos : 1 ≤ tr.height := tr.height_pos
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : tr.height ≠ 0)
    rw [hm, Nat.succ_sub_one] at hsz
    rw [hm, Nat.pow_succ]
    have hpowpos : 0 < (2 * t) ^ m := Nat.pow_pos (by omega)
    have h1 : (2 * t - 1) * (2 * t) ^ m < (2 * t) * (2 * t) ^ m :=
      Nat.mul_lt_mul_of_pos_right (by omega) hpowpos
    rw [Nat.mul_comm (2 * t)] at h1
    exact lt_of_le_of_lt hsz h1
  have hlog : Nat.log (2 * t) tr.size < tr.height :=
    Nat.log_lt_of_lt_pow (by omega) hlt
  omega

end HeightBounds

/-! ### Timed `Rank` query (`O(B h)` time, Theorem 5.2) -/

section RankQuery

variable [LinearOrder α]

/-- Scan a leaf entry list counting keys strictly below `z`, charging `1` tick per entry. -/
@[expose] def rankLeafM (z : Bound α) : List α → TimeM ℕ ℕ
  | [] => tickAdd 1 (pure 0)
  | x :: xs =>
    tickAdd 1 <|
      if Bound.ofKey x < z then
        Bind.bind (rankLeafM z xs) fun k ↦ pure (k + 1)
      else
        pure 0

private theorem ret_rankLeafM (z : Bound α) {xs : List α} (hp : xs.Pairwise (· < ·)) :
    (rankLeafM z xs).ret = (xs.filter fun x ↦ decide (Bound.ofKey x < z)).length := by
  induction xs with
  | nil => simp [rankLeafM]
  | cons x tl ih =>
    rw [List.pairwise_cons] at hp
    by_cases h : Bound.ofKey x < z
    · simp [rankLeafM, h, ih hp.2]
    · have hnil : tl.filter (fun y ↦ decide (Bound.ofKey y < z)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro y hy
        simp only [decide_eq_true_eq]
        have hxy : Bound.ofKey x < Bound.ofKey y := Bound.ofKey_lt_ofKey.mpr (hp.1 y hy)
        exact not_lt_of_ge ((le_of_not_gt h).trans hxy.le)
      simp [rankLeafM, h, hnil]

private theorem time_rankLeafM_le (z : Bound α) (xs : List α) :
    (rankLeafM z xs).time ≤ xs.length + 1 := by
  induction xs with
  | nil => simp [rankLeafM]
  | cons x tl ih =>
    by_cases h : Bound.ofKey x < z
    · simp only [rankLeafM, time_tickAdd, h, ↓reduceIte, TimeM.time_bind, TimeM.time_pure, add_zero,
        List.length_cons]
      omega
    · simp only [rankLeafM, time_tickAdd, h, ↓reduceIte, TimeM.time_pure, List.length_cons]
      omega

mutual
/-- Timed `Rank(z)` descending one root-to-leaf path and accumulating cached left-sibling counts
(`main.tex:757-761`). -/
def rankM (z : Bound α) : AugBPlusTree α M → TimeM ℕ ℕ
  | .leaf entries => rankLeafM z entries
  | .node firstAgg first rest =>
    tickAdd 1 (rankNodeM z 0 firstAgg first rest)
termination_by tr => sizeOf tr

/-- Scan internal node branches accumulating left-sibling cached counts while `sep < z`. -/
def rankNodeM (z : Bound α) (acc : ℕ) (curAgg : RangeAggregate M) (cur : AugBPlusTree α M) :
    List (AugBranch α M (AugBPlusTree α M)) → TimeM ℕ ℕ
  | [] => Bind.bind (rankM z cur) fun k ↦ pure (acc + k)
  | b :: rest =>
    tickAdd 2 <|
      if Bound.ofKey b.sep < z then
        rankNodeM z (acc + curAgg.count) b.agg b.child rest
      else
        Bind.bind (rankM z cur) fun k ↦ pure (acc + k)
termination_by rs => sizeOf cur + sizeOf rs
decreasing_by
  all_goals simp_wf
  have := sizeOf_child_lt_branch b
  omega
end

/-- Helper: count keys strictly below `z` in a list. -/
private def countLt (z : Bound α) (xs : List α) : ℕ :=
  (xs.filter fun x ↦ decide (Bound.ofKey x < z)).length

private theorem countLt_append (z : Bound α) (xs ys : List α) :
    countLt z (xs ++ ys) = countLt z xs + countLt z ys := by
  simp [countLt, List.filter_append]

private theorem countLt_eq_length {z : Bound α} {xs : List α}
    (h : ∀ x ∈ xs, Bound.ofKey x < z) : countLt z xs = xs.length := by
  have hf : xs.filter (fun x ↦ decide (Bound.ofKey x < z)) = xs :=
    List.filter_eq_self.mpr fun x hx ↦ decide_eq_true (h x hx)
  simp [countLt, hf]

private theorem countLt_eq_zero {z : Bound α} {xs : List α}
    (h : ∀ x ∈ xs, z ≤ Bound.ofKey x) : countLt z xs = 0 := by
  have hf : xs.filter (fun x ↦ decide (Bound.ofKey x < z)) = [] :=
    List.filter_eq_nil_iff.mpr fun x hx ↦ by
      simp only [decide_eq_true_eq]
      exact not_lt_of_ge (h x hx)
  simp [countLt, hf]

/-- Correctness of `rankM` under `SearchInvariant` and `CacheValid`. -/
private theorem ret_rankM_of [AddMonoid M] {t : ℕ} {φ : α → M} (z : Bound α) :
    ∀ tr : AugBPlusTree α M,
      BPlusTree.SearchInvariant t tr.toBPlusTree → CacheValid φ tr →
      (rankM z tr).ret = countLt z tr.toList
  | .leaf entries, hsi, _ => by
    rw [rankM, toList_leaf]
    have hp : entries.Pairwise (· < ·) := by
      have hs := pairwise_lt_toList_of_sorted (tr := leaf entries) hsi.sorted
      simpa using hs
    exact ret_rankLeafM z hp
  | .node firstAgg first rest, hsi, hc => by
    cases hc with
    | node hfa hcf hba hcr =>
      suffices hloop :
          ∀ (acc : ℕ) (curAgg : RangeAggregate M) (cur : AugBPlusTree α M)
            (rs : List (AugBranch α M (AugBPlusTree α M))),
            BPlusTree.SearchInvariant t (.node cur.toBPlusTree (toBPlusTreeRest rs)) →
            curAgg = rangeAggregateList φ cur.toList →
            CacheValid φ cur →
            (∀ b ∈ rs, b.agg = rangeAggregateList φ b.child.toList) →
            (∀ b ∈ rs, CacheValid φ b.child) →
            (∀ b ∈ rs, (rankM z b.child).ret = countLt z b.child.toList) →
            (rankM z cur).ret = countLt z cur.toList →
            (rankNodeM z acc curAgg cur rs).ret =
              acc + countLt z (cur.toList ++ rs.flatMap fun b ↦ b.child.toList) by
        rw [rankM, ret_tickAdd, toList_node]
        have hih_f := ret_rankM_of z first (hsi.child List.mem_cons_self) hcf
        have hih_r : ∀ b ∈ rest, (rankM z b.child).ret = countLt z b.child.toList := by
          intro b hb
          have _ := sizeOf_child_lt_of_mem hb
          have hmem : b.child.toBPlusTree ∈ (node firstAgg first rest).toBPlusTree.children := by
            simp only [toBPlusTree_node, BPlusTree.children, toBPlusTreeRest_eq_map,
              List.mem_cons, List.mem_map]
            exact Or.inr ⟨(b.sep, b.child.toBPlusTree), ⟨b, hb, rfl⟩, rfl⟩
          exact ret_rankM_of z b.child (hsi.child hmem) (hcr b hb)
        simpa using hloop 0 firstAgg first rest hsi hfa hcf hba hcr hih_r hih_f
      intro acc curAgg cur rs
      induction rs generalizing acc curAgg cur with
      | nil =>
        intro _ _ _ _ _ _ hcur
        simp [rankNodeM, hcur]
      | cons b tl iht =>
        intro hsi' hca' _ hba' hcr' hih_r' hcur
        rw [rankNodeM, ret_tickAdd]
        simp only [List.flatMap_cons, ← List.append_assoc, countLt_append]
        by_cases hlt : Bound.ofKey b.sep < z
        · simp only [hlt, ↓reduceIte]
          have hcur_all : countLt z cur.toList = cur.toList.length := by
            apply countLt_eq_length
            intro x hx
            have hx' : (x, ()) ∈ cur.toBPlusTree.toList := by
              rw [toList, BPlusTree.keys, List.mem_map] at hx
              obtain ⟨⟨k, ⟨⟩⟩, hp, rfl⟩ := hx
              exact hp
            have hxb : x < b.sep :=
              hsi'.separated.lt_of_mem_first (e := (b.sep, b.child.toBPlusTree))
                List.mem_cons_self hx'
            exact (Bound.ofKey_lt_ofKey.mpr hxb).trans hlt
          have hcnt : curAgg.count = cur.toList.length := by
            rw [hca', rangeAggregateList_count]
          have hstep := iht (acc + curAgg.count) b.agg b.child hsi'.tail
            (hba' b (List.mem_cons_self ..)) (hcr' b (List.mem_cons_self ..))
            (fun d hd ↦ hba' d (List.mem_cons_of_mem _ hd))
            (fun d hd ↦ hcr' d (List.mem_cons_of_mem _ hd))
            (fun d hd ↦ hih_r' d (List.mem_cons_of_mem _ hd))
            (hih_r' b (List.mem_cons_self ..))
          rw [hstep, countLt_append, hcur_all, hcnt]
          omega
        · simp only [hlt, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure, hcur]
          have hge : z ≤ Bound.ofKey b.sep := le_of_not_gt hlt
          have hzero : countLt z (b.child.toList ++ tl.flatMap fun d ↦ d.child.toList) = 0 := by
            apply countLt_eq_zero
            intro x hx
            have hx_tail : (x, ()) ∈
                (BPlusTree.node b.child.toBPlusTree (toBPlusTreeRest tl)).toList := by
              have hkeys : x ∈ (BPlusTree.node b.child.toBPlusTree (toBPlusTreeRest tl)).keys := by
                simpa [BPlusTree.keys, BPlusTree.toList_node, keys_flatMap_toBPlusTreeRest,
                  toList] using hx
              rw [BPlusTree.keys, List.mem_map] at hkeys
              obtain ⟨⟨k, ⟨⟩⟩, hp, rfl⟩ := hkeys
              exact hp
            have hocc : BPlusTree.Occupied t b.child.toBPlusTree :=
              hsi'.occupied b.child.toBPlusTree (by simp [BPlusTree.children])
            have hbx : b.sep ≤ x :=
              hsi'.separated.le_of_mem_tail hsi'.sorted (hocc.size_pos hsi'.two_le) hx_tail
            exact hge.trans (Bound.ofKey_le_ofKey.mpr hbx)
          rw [countLt_append] at hzero
          omega
termination_by tr => sizeOf tr

/-- Correctness of `AugBPlusTree.rankM`: returns `setRank tr.toFinset z`. -/
theorem ret_rankM [AddMonoid M] {t : ℕ} {φ : α → M} {tr : AugBPlusTree α M}
    (h : tr.IsWF t φ) (z : Bound α) :
    (rankM z tr).ret = setRank tr.toFinset z := by
  rw [ret_rankM_of z tr h.bptree.searchInvariant h.cache]
  have hnodup : (tr.toList.filter fun x ↦ decide (Bound.ofKey x < z)).Nodup :=
    ((pairwise_lt_toList_of_sorted h.bptree.sorted).filter _).imp fun hlt ↦ hlt.ne
  rw [countLt, ← List.toFinset_card_of_nodup hnodup, setRank_eq_card_filter]
  congr 1
  ext x
  simp [toFinset]

/-- Time bound for `rankM`: at most `(4 * t) * tr.height = (2 * B) * tr.height` operations. -/
theorem time_rankM_le {t : ℕ} (ht : 2 ≤ t) (z : Bound α) :
    ∀ tr : AugBPlusTree α M,
      tr.width ≤ 2 * t - 1 →
      (∀ c ∈ tr.toBPlusTree.children, BPlusTree.Occupied t c) →
      BPlusTree.Balanced tr.toBPlusTree →
      (rankM z tr).time ≤ (4 * t) * tr.height
  | .leaf entries, hw, _, _ => by
    rw [rankM, height_leaf, Nat.mul_one]
    simp only [width_leaf] at hw
    have h1 := time_rankLeafM_le z entries
    omega
  | .node firstAgg first rest, hw, ho, hb => by
    have hfirst_time : (rankM z first).time ≤ (4 * t) * first.height := by
      have hof := ho first.toBPlusTree List.mem_cons_self
      exact time_rankM_le ht z first hof.width_le (fun d hd ↦ hof.of_mem_children hd) hb.first
    have hrest_time : ∀ b ∈ rest, (rankM z b.child).time ≤ (4 * t) * first.height := by
      intro b hb_mem
      have _ := sizeOf_child_lt_of_mem hb_mem
      have hmem : (b.sep, b.child.toBPlusTree) ∈ toBPlusTreeRest rest := by
        rw [toBPlusTreeRest_eq_map]; exact List.mem_map.mpr ⟨b, hb_mem, rfl⟩
      have hob := ho b.child.toBPlusTree (List.mem_cons_of_mem _ (List.mem_map_of_mem hmem))
      have hh : b.child.height = first.height := hb.height_of_mem_rest hmem
      rw [← hh]
      exact time_rankM_le ht z b.child hob.width_le
        (fun d hd ↦ hob.of_mem_children hd) (hb.of_mem_rest hmem)
    have hloop :
        ∀ (acc : ℕ) (curAgg : RangeAggregate M) (cur : AugBPlusTree α M)
          (rs : List (AugBranch α M (AugBPlusTree α M))),
          (rankM z cur).time ≤ (4 * t) * first.height →
          (∀ b ∈ rs, (rankM z b.child).time ≤ (4 * t) * first.height) →
          (rankNodeM z acc curAgg cur rs).time ≤ 2 * rs.length + (4 * t) * first.height := by
      intro acc curAgg cur rs
      induction rs generalizing acc curAgg cur with
      | nil =>
        intro hc _
        rw [rankNodeM]
        simp only [TimeM.time_bind, TimeM.time_pure, add_zero, List.length_nil]
        omega
      | cons b tl iht =>
        intro hc hr
        rw [rankNodeM, time_tickAdd]
        by_cases hlt : Bound.ofKey b.sep < z
        · simp only [hlt, ↓reduceIte, List.length_cons]
          have hstep := iht (acc + curAgg.count) b.agg b.child
            (hr b (List.mem_cons_self ..)) (fun d hd ↦ hr d (List.mem_cons_of_mem _ hd))
          omega
        · simp only [hlt, ↓reduceIte, TimeM.time_bind, TimeM.time_pure, add_zero, List.length_cons]
          omega
    have hnode := hloop 0 firstAgg first rest hfirst_time hrest_time
    have hht : (node firstAgg first rest).height = first.height + 1 := hb.height_node
    simp only [width_node] at hw
    rw [rankM, time_tickAdd, hht, Nat.mul_add, Nat.mul_one]
    omega
termination_by tr => sizeOf tr

end RankQuery

/-! ### Timed `Select` query (`O(B h)` time, Theorem 5.2) -/

section SelectQuery

/-- Linear scan in a leaf for the `r`-th key, charging `1` tick per step. -/
@[expose] def selectLeafM : ℕ → List α → TimeM ℕ (Option α)
  | _, [] => tickAdd 1 (pure none)
  | 0, x :: _ => tickAdd 1 (pure (some x))
  | r + 1, _ :: xs => tickAdd 1 (selectLeafM r xs)

private theorem ret_selectLeafM (r : ℕ) (xs : List α) :
    (selectLeafM r xs).ret = xs[r]? := by
  induction xs generalizing r with
  | nil => simp [selectLeafM]
  | cons x tl ih =>
    cases r with
    | zero => simp [selectLeafM]
    | succ r' => simpa [selectLeafM] using ih r'

private theorem time_selectLeafM_le (r : ℕ) (xs : List α) :
    (selectLeafM r xs).time ≤ xs.length + 1 := by
  induction xs generalizing r with
  | nil => simp [selectLeafM]
  | cons x tl ih =>
    cases r with
    | zero => simp [selectLeafM]
    | succ r' =>
      have := ih r'
      simp only [selectLeafM, time_tickAdd, List.length_cons]
      omega

mutual
/-- Timed `Select(r)` descending one root-to-leaf path guided by cached child subtree counts
(`main.tex:763-771`). -/
def selectM (r : ℕ) : AugBPlusTree α M → TimeM ℕ (Option α)
  | .leaf entries => selectLeafM r entries
  | .node firstAgg first rest =>
    tickAdd 1 (selectNodeM r firstAgg first rest)
termination_by tr => sizeOf tr

/-- Scan internal node children subtracting cached counts until locating the child containing
residual rank `r`. -/
def selectNodeM (r : ℕ) (curAgg : RangeAggregate M) (cur : AugBPlusTree α M) :
    List (AugBranch α M (AugBPlusTree α M)) → TimeM ℕ (Option α)
  | [] =>
    tickAdd 1 <| if r < curAgg.count then selectM r cur else pure none
  | b :: rest =>
    tickAdd 2 <|
      if r < curAgg.count then
        selectM r cur
      else
        selectNodeM (r - curAgg.count) b.agg b.child rest
termination_by rs => sizeOf cur + sizeOf rs
decreasing_by
  all_goals simp_wf
  have := sizeOf_child_lt_branch b
  omega
end

/-- Correctness of `selectM` under `CacheValid`: returns `tr.toList[r]?`. -/
private theorem ret_selectM_toList [AddMonoid M] {φ : α → M} :
    ∀ (tr : AugBPlusTree α M) (r : ℕ),
      CacheValid φ tr → (selectM r tr).ret = tr.toList[r]?
  | .leaf entries, r, _ => by
    rw [selectM, toList_leaf, ret_selectLeafM]
  | .node firstAgg first rest, r, hc => by
    cases hc with
    | node hfa hcf hba hcr =>
      suffices hloop :
          ∀ (r : ℕ) (curAgg : RangeAggregate M) (cur : AugBPlusTree α M)
            (rs : List (AugBranch α M (AugBPlusTree α M))),
            curAgg = rangeAggregateList φ cur.toList →
            (∀ b ∈ rs, b.agg = rangeAggregateList φ b.child.toList) →
            (∀ r', (selectM r' cur).ret = cur.toList[r']?) →
            (∀ b ∈ rs, ∀ r', (selectM r' b.child).ret = b.child.toList[r']?) →
            (selectNodeM r curAgg cur rs).ret =
              (cur.toList ++ rs.flatMap fun b ↦ b.child.toList)[r]? by
        rw [selectM, ret_tickAdd, toList_node]
        exact hloop r firstAgg first rest hfa hba
          (fun r' ↦ ret_selectM_toList first r' hcf)
          (fun b hb r' ↦
            have _ := sizeOf_child_lt_of_mem hb
            ret_selectM_toList b.child r' (hcr b hb))
      intro r curAgg cur rs
      induction rs generalizing r curAgg cur with
      | nil =>
        intro hca _ hcur _
        have hcnt : curAgg.count = cur.toList.length := by rw [hca, rangeAggregateList_count]
        rw [selectNodeM, ret_tickAdd, hcnt]
        simp only [List.flatMap_nil, List.append_nil]
        by_cases hlt : r < cur.toList.length
        · simp only [hlt, ↓reduceIte, hcur]
        · simp only [hlt, ↓reduceIte, TimeM.ret_pure, List.getElem?_eq_none (le_of_not_gt hlt)]
      | cons b tl iht =>
        intro hca hba' hcur hr
        have hcnt : curAgg.count = cur.toList.length := by rw [hca, rangeAggregateList_count]
        rw [selectNodeM, ret_tickAdd, hcnt]
        simp only [List.flatMap_cons]
        by_cases hlt : r < cur.toList.length
        · simp only [hlt, ↓reduceIte, hcur]
          rw [List.getElem?_append_left hlt]
        · simp only [hlt, ↓reduceIte]
          have hge : cur.toList.length ≤ r := le_of_not_gt hlt
          rw [List.getElem?_append_right hge]
          exact iht (r - cur.toList.length) b.agg b.child
            (hba' b (List.mem_cons_self ..))
            (fun d hd ↦ hba' d (List.mem_cons_of_mem _ hd))
            (hr b (List.mem_cons_self ..))
            (fun d hd ↦ hr d (List.mem_cons_of_mem _ hd))
termination_by tr => sizeOf tr

/-- Correctness of `AugBPlusTree.selectM`: returns `setSelect? tr.toFinset r`. -/
theorem ret_selectM [LinearOrder α] [AddMonoid M] {t : ℕ} {φ : α → M} {tr : AugBPlusTree α M}
    (h : tr.IsWF t φ) (r : ℕ) :
    (selectM r tr).ret = setSelect? tr.toFinset r := by
  rw [ret_selectM_toList tr r h.cache, setSelect?_eq_getElem?,
    sort_toFinset_eq_toList h.bptree.sorted]

/-- Time bound for `selectM`: at most `(4 * t) * tr.height = (2 * B) * tr.height` operations. -/
theorem time_selectM_le {t : ℕ} (ht : 2 ≤ t) :
    ∀ (tr : AugBPlusTree α M) (r : ℕ),
      tr.width ≤ 2 * t - 1 →
      (∀ c ∈ tr.toBPlusTree.children, BPlusTree.Occupied t c) →
      BPlusTree.Balanced tr.toBPlusTree →
      (selectM r tr).time ≤ (4 * t) * tr.height
  | .leaf entries, r, hw, _, _ => by
    rw [selectM, height_leaf, Nat.mul_one]
    simp only [width_leaf] at hw
    have h1 := time_selectLeafM_le r entries
    omega
  | .node firstAgg first rest, r, hw, ho, hb => by
    have hfirst_time : ∀ r', (selectM r' first).time ≤ (4 * t) * first.height := fun r' ↦ by
      have hof := ho first.toBPlusTree List.mem_cons_self
      exact time_selectM_le ht first r' hof.width_le (fun d hd ↦ hof.of_mem_children hd) hb.first
    have hrest_time : ∀ b ∈ rest, ∀ r', (selectM r' b.child).time ≤ (4 * t) * first.height := by
      intro b hb_mem r'
      have _ := sizeOf_child_lt_of_mem hb_mem
      have hmem : (b.sep, b.child.toBPlusTree) ∈ toBPlusTreeRest rest := by
        rw [toBPlusTreeRest_eq_map]; exact List.mem_map.mpr ⟨b, hb_mem, rfl⟩
      have hob := ho b.child.toBPlusTree (List.mem_cons_of_mem _ (List.mem_map_of_mem hmem))
      have hh : b.child.height = first.height := hb.height_of_mem_rest hmem
      rw [← hh]
      exact time_selectM_le ht b.child r' hob.width_le
        (fun d hd ↦ hob.of_mem_children hd) (hb.of_mem_rest hmem)
    have hloop :
        ∀ (r' : ℕ) (curAgg : RangeAggregate M) (cur : AugBPlusTree α M)
          (rs : List (AugBranch α M (AugBPlusTree α M))),
          (∀ k, (selectM k cur).time ≤ (4 * t) * first.height) →
          (∀ b ∈ rs, ∀ k, (selectM k b.child).time ≤ (4 * t) * first.height) →
          (selectNodeM r' curAgg cur rs).time ≤ 2 * rs.length + 1 + (4 * t) * first.height := by
      intro r' curAgg cur rs
      induction rs generalizing r' curAgg cur with
      | nil =>
        intro hc _
        rw [selectNodeM, time_tickAdd]
        by_cases hlt : r' < curAgg.count
        · have := hc r'
          simp only [hlt, ↓reduceIte, List.length_nil]
          omega
        · simp only [hlt, ↓reduceIte, TimeM.time_pure, List.length_nil]
          omega
      | cons b tl iht =>
        intro hc hr
        rw [selectNodeM, time_tickAdd]
        by_cases hlt : r' < curAgg.count
        · have := hc r'
          simp only [hlt, ↓reduceIte, List.length_cons]
          omega
        · have hstep := iht (r' - curAgg.count) b.agg b.child
            (hr b (List.mem_cons_self ..)) (fun d hd ↦ hr d (List.mem_cons_of_mem _ hd))
          simp only [hlt, ↓reduceIte, List.length_cons]
          omega
    have hnode := hloop r firstAgg first rest hfirst_time hrest_time
    have hht : (node firstAgg first rest).height = first.height + 1 := hb.height_node
    simp only [width_node] at hw
    rw [selectM, time_tickAdd, hht, Nat.mul_add, Nat.mul_one]
    omega
termination_by tr => sizeOf tr

end SelectQuery

/-! ### Two-boundary potential and shared helpers for `Aggregate` and `Enumerate` -/

section TwoBoundaryHelpers

variable [LinearOrder α]

/-- Number of query endpoints `{l, u}` lying strictly inside the open interval `(lo, hi)`.
Takes values in `{0, 1, 2}` and is subadditive over partitions `lo < s < hi`. -/
def bdryCount (l u lo hi : Bound α) : ℕ :=
  (if lo < l ∧ l < hi then 1 else 0) + (if lo < u ∧ u < hi then 1 else 0)

/-- `bdryCount` is at most `2`. -/
theorem bdryCount_le_two (l u lo hi : Bound α) : bdryCount l u lo hi ≤ 2 := by
  unfold bdryCount
  split_ifs <;> omega

/-- Subadditivity of `bdryCount` when splitting `[lo, hi)` at an interior cut `lo < s < hi`. -/
theorem bdryCount_split_le (l u : Bound α) {lo s hi : Bound α} (h1 : lo < s) (h2 : s < hi) :
    bdryCount l u lo s + bdryCount l u s hi ≤ bdryCount l u lo hi := by
  unfold bdryCount
  have hpoint : ∀ x : Bound α,
      (if lo < x ∧ x < s then 1 else 0) + (if s < x ∧ x < hi then 1 else 0) ≤
        if lo < x ∧ x < hi then 1 else 0 := by
    intro x
    by_cases ha : lo < x ∧ x < s
    · have hb : ¬ (s < x ∧ x < hi) := fun h ↦ not_lt_of_gt ha.2 h.1
      have hc : lo < x ∧ x < hi := ⟨ha.1, ha.2.trans h2⟩
      rw [ite_eq_left ha, ite_eq_right hb, ite_eq_left hc]
    · by_cases hb : s < x ∧ x < hi
      · have hc : lo < x ∧ x < hi := ⟨h1.trans hb.1, hb.2⟩
        rw [ite_eq_right ha, ite_eq_left hb, ite_eq_left hc]
      · rw [ite_eq_right ha, ite_eq_right hb]
        exact Nat.zero_le _
  have hl := hpoint l
  have hu := hpoint u
  omega

/-- A child interval `[a, b)` that is neither disjoint from `[l, u)` nor contained in `[l, u)`
has `1 ≤ bdryCount l u a b`. -/
theorem one_le_bdryCount_of_partial {l u a b : Bound α}
    (hnd : ¬ (b ≤ l ∨ u ≤ a)) (hnc : ¬ (l ≤ a ∧ b ≤ u)) :
    1 ≤ bdryCount l u a b := by
  push Not at hnd hnc
  rcases hnd with ⟨hlb, hau⟩
  unfold bdryCount
  by_cases hal : a < l
  · have : a < l ∧ l < b := ⟨hal, hlb⟩
    simp [this]
  · have hla : l ≤ a := le_of_not_gt hal
    have hub : u < b := hnc hla
    have : a < u ∧ u < b := ⟨hau, hub⟩
    simp [this]

/-- Filter keys lying in `[l, u)`. -/
def rangeFilter (l u : Bound α) (xs : List α) : List α :=
  xs.filter fun x ↦ decide (l ≤ Bound.ofKey x ∧ Bound.ofKey x < u)

@[simp] theorem rangeFilter_nil (l u : Bound α) : rangeFilter l u ([] : List α) = [] := by
  simp [rangeFilter]

@[simp] theorem rangeFilter_cons (l u : Bound α) (x : α) (xs : List α) :
    rangeFilter l u (x :: xs) =
      if l ≤ Bound.ofKey x ∧ Bound.ofKey x < u then x :: rangeFilter l u xs
      else rangeFilter l u xs := by
  by_cases h : l ≤ Bound.ofKey x ∧ Bound.ofKey x < u <;> simp [rangeFilter, h]

@[simp] theorem rangeFilter_append (l u : Bound α) (xs ys : List α) :
    rangeFilter l u (xs ++ ys) = rangeFilter l u xs ++ rangeFilter l u ys := by
  simp [rangeFilter, List.filter_append]

/-- `rangeFilter l u tr.toList` equals `(rangeSlice tr.toFinset l u).sort (· ≤ ·)` on sorted
trees. -/
theorem rangeFilter_toList_eq_sort_rangeSlice {tr : AugBPlusTree α M}
    (hs : tr.toBPlusTree.toList.IsSortedAssoc) (l u : Bound α) :
    rangeFilter l u tr.toList = (rangeSlice tr.toFinset l u).sort (· ≤ ·) :=
  filter_toList_eq_sort_rangeSlice hs l u

/-- If every key of `xs` lies in `[lo, hi)` and `hi ≤ l ∨ u ≤ lo`, then
`rangeFilter l u xs = []`. -/
theorem rangeFilter_eq_nil_of_disjoint {l u lo hi : Bound α} {xs : List α}
    (henc : ∀ x ∈ xs, lo ≤ Bound.ofKey x ∧ Bound.ofKey x < hi)
    (hdisj : hi ≤ l ∨ u ≤ lo) :
    rangeFilter l u xs = [] := by
  rw [rangeFilter, List.filter_eq_nil_iff]
  intro x hx
  simp only [decide_eq_true_eq, not_and]
  have ⟨hlo, hhi⟩ := henc x hx
  rcases hdisj with h1 | h2
  · intro hl
    exact absurd (lt_of_lt_of_le hhi (h1.trans hl)) (lt_irrefl _)
  · intro _
    exact not_lt_of_ge (h2.trans hlo)

/-- If every key of `xs` lies in `[lo, hi)` and `l ≤ lo ∧ hi ≤ u`, then
`rangeFilter l u xs = xs`. -/
theorem rangeFilter_eq_self_of_subset {l u lo hi : Bound α} {xs : List α}
    (henc : ∀ x ∈ xs, lo ≤ Bound.ofKey x ∧ Bound.ofKey x < hi)
    (hsub : l ≤ lo ∧ hi ≤ u) :
    rangeFilter l u xs = xs := by
  rw [rangeFilter, List.filter_eq_self]
  intro x hx
  have ⟨hlo, hhi⟩ := henc x hx
  exact decide_eq_true ⟨hsub.1.trans hlo, lt_of_lt_of_le hhi hsub.2⟩

/-- Under `Separated` and `Occupied` (`2 ≤ t`), splitting an internal node at its first separator
produces strictly ordered enclosing bounds `lo < sep < hi` for the prefix and suffix. -/
theorem sep_branch_bounds {t : ℕ} (ht : 2 ≤ t)
    {cur : AugBPlusTree α M} {b : AugBranch α M (AugBPlusTree α M)}
    {tl : List (AugBranch α M (AugBPlusTree α M))} {lo hi : Bound α}
    (hsep : BPlusTree.Separated (.node cur.toBPlusTree (toBPlusTreeRest (b :: tl))))
    (hocc : ∀ c ∈ (BPlusTree.node cur.toBPlusTree (toBPlusTreeRest (b :: tl))).children,
      BPlusTree.Occupied t c)
    (henc : ∀ x ∈ cur.toList ++ (b :: tl).flatMap fun d ↦ d.child.toList,
      lo ≤ Bound.ofKey x ∧ Bound.ofKey x < hi) :
    lo < Bound.ofKey b.sep ∧ Bound.ofKey b.sep < hi ∧
      (∀ x ∈ cur.toList, lo ≤ Bound.ofKey x ∧ Bound.ofKey x < Bound.ofKey b.sep) ∧
      (∀ x ∈ b.child.toList ++ tl.flatMap fun d ↦ d.child.toList,
        Bound.ofKey b.sep ≤ Bound.ofKey x ∧ Bound.ofKey x < hi) := by
  have hcur_enc : ∀ x ∈ cur.toList, lo ≤ Bound.ofKey x ∧ Bound.ofKey x < Bound.ofKey b.sep := by
    intro x hx
    have h1 := (henc x (List.mem_append_left _ hx)).1
    have hx' : (x, ()) ∈ cur.toBPlusTree.toList := by
      rw [toList, BPlusTree.keys, List.mem_map] at hx
      obtain ⟨⟨k, ⟨⟩⟩, hp, rfl⟩ := hx
      exact hp
    have h2 : x < b.sep :=
      hsep.lt_of_mem_first (e := (b.sep, b.child.toBPlusTree)) List.mem_cons_self hx'
    exact ⟨h1, Bound.ofKey_lt_ofKey.mpr h2⟩
  have hcur_ne : cur.toList ≠ [] := by
    have hpos : 0 < cur.toBPlusTree.size := (hocc _ List.mem_cons_self).size_pos ht
    exact List.ne_nil_of_length_pos (by simpa [length_toList, size] using hpos)
  obtain ⟨x₀, hx₀⟩ := List.exists_mem_of_ne_nil cur.toList hcur_ne
  have hlo_lt : lo < Bound.ofKey b.sep :=
    lt_of_le_of_lt (hcur_enc x₀ hx₀).1 (hcur_enc x₀ hx₀).2
  have hb_ne : b.child.toList ≠ [] := by
    have hmem : b.child.toBPlusTree ∈
        (BPlusTree.node cur.toBPlusTree (toBPlusTreeRest (b :: tl))).children := by
      simp [BPlusTree.children]
    have hpos : 0 < b.child.toBPlusTree.size := (hocc _ hmem).size_pos ht
    exact List.ne_nil_of_length_pos (by simpa [length_toList, size] using hpos)
  obtain ⟨y₀, hy₀⟩ := List.exists_mem_of_ne_nil b.child.toList hb_ne
  have htail_enc : ∀ x ∈ b.child.toList ++ tl.flatMap fun d ↦ d.child.toList,
      Bound.ofKey b.sep ≤ Bound.ofKey x ∧ Bound.ofKey x < hi := by
    intro x hx
    have h2 := (henc x (List.mem_append_right _ (by simpa using hx))).2
    cases hsep with
    | node _ _ hge hpw _ =>
      have h1 : b.sep ≤ x := by
        rcases List.mem_append.mp hx with hxb | hxtl
        · have hx' : (x, ()) ∈ b.child.toBPlusTree.toList := by
            rw [toList, BPlusTree.keys, List.mem_map] at hxb
            obtain ⟨⟨k, ⟨⟩⟩, hp, rfl⟩ := hxb
            exact hp
          exact hge (b.sep, b.child.toBPlusTree) List.mem_cons_self (x, ()) hx'
        · rw [List.mem_flatMap] at hxtl
          obtain ⟨d, hd, hxd⟩ := hxtl
          have hd_mem : (d.sep, d.child.toBPlusTree) ∈ toBPlusTreeRest tl := by
            rw [toBPlusTreeRest_eq_map]; exact List.mem_map.mpr ⟨d, hd, rfl⟩
          have hy₀' : (y₀, ()) ∈ b.child.toBPlusTree.toList := by
            rw [toList, BPlusTree.keys, List.mem_map] at hy₀
            obtain ⟨⟨k, ⟨⟩⟩, hp, rfl⟩ := hy₀
            exact hp
          have hxd' : (x, ()) ∈ d.child.toBPlusTree.toList := by
            rw [toList, BPlusTree.keys, List.mem_map] at hxd
            obtain ⟨⟨k, ⟨⟩⟩, hp, rfl⟩ := hxd
            exact hp
          have hb_le_y : b.sep ≤ y₀ :=
            hge (b.sep, b.child.toBPlusTree) List.mem_cons_self (y₀, ()) hy₀'
          have hy_lt_d : y₀ < d.sep :=
            (List.pairwise_cons.mp hpw).1 (d.sep, d.child.toBPlusTree) hd_mem (y₀, ()) hy₀'
          have hd_le_x : d.sep ≤ x :=
            hge (d.sep, d.child.toBPlusTree) (List.mem_cons_of_mem _ hd_mem) (x, ()) hxd'
          exact (hb_le_y.trans hy_lt_d.le).trans hd_le_x
      exact ⟨Bound.ofKey_le_ofKey.mpr h1, h2⟩
  have hsep_lt_hi : Bound.ofKey b.sep < hi :=
    lt_of_le_of_lt (htail_enc y₀ (List.mem_append_left _ hy₀)).1
      (htail_enc y₀ (List.mem_append_left _ hy₀)).2
  exact ⟨hlo_lt, hsep_lt_hi, hcur_enc, htail_enc⟩

end TwoBoundaryHelpers

end AugBPlusTree

end Papers.arxiv_2603_19820
