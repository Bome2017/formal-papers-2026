module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leon Kellerhals, Mitja Krebs, André
   Nichterlein, Stefan Schmid, "Designing Approximate Binary Trees for Trees", arXiv:2604.20786,
   https://arxiv.org/abs/2604.20786. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.DataStructure.SearchTree.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2604_20786.BinaryTreeGraph

import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 2: Why Binary Search Trees Cannot Achieve a Constant Approximation (`ssec:bst`)

This module formalizes Section 2 (`ssec:bst`, `main.tex:521-584`) of Kellerhals, Krebs,
Nichterlein, and Schmid (*Designing Approximate Binary Trees for Trees*, `arXiv:2604.20786`).
Using `Cslib.DataStructure.SearchTree.Ordered` from `CslibFrontier`, we construct the
alternating-key path `G` on `n = 2m` vertices (`1, m+1, 2, m+2, ..., 2m-1, m, 2m`) whose
optimal binary-tree cost is `n - 1`, and prove that **every** BST on `{0, ..., 2m - 1}`
incurs cost at least `(n / 4) * (log₂ n - 5) = Ω(n log n)`, giving an `Ω(log n)` gap.

## Main definitions

* `Papers.arxiv_2604_20786.altKey`: alternating bijection `Fin (2 * m) ≃ Fin (2 * m)`.
* `Papers.arxiv_2604_20786.alternatingPath`: path graph on `Fin (2 * m)` in alternating order.
* `Papers.arxiv_2604_20786.altPartner`: involution pairing each key with its `±m` neighbor.

## Main results

* `Papers.arxiv_2604_20786.isTree_alternatingPath`,
  `Papers.arxiv_2604_20786.isBinaryTree_alternatingPath`,
  `Papers.arxiv_2604_20786.tbtCost_alternatingPath_self`: the alternating path is a binary
  tree of self-cost `2m - 1`.
* `Papers.arxiv_2604_20786.exists_balanced_subtree`: every binary tree with `> m` nodes has
  a subtree of size in `[m / 2, m]` (`main.tex:578`).
* `Papers.arxiv_2604_20786.bst_alternatingPath_lower_bound`: every `Ordered` BST on
  `Fin (2 * m)` has cost at least `(2m / 4) * (log₂ (2m) - 5)` (`main.tex:528, 578-583`).
-/

public section

namespace Papers.arxiv_2604_20786

open SimpleGraph Cslib.DataStructure.SearchTree

section AlternatingPath

/-- Alternating key permutation on `Fin (2 * m)` sending path position `2k ↦ k` and
`2k + 1 ↦ m + k` (`main.tex:525`, 0-indexed). -/
def altKey (m : ℕ) : Fin (2 * m) ≃ Fin (2 * m) where
  toFun i :=
    if h : i.1 % 2 = 0 then ⟨i.1 / 2, by omega⟩
    else ⟨m + i.1 / 2, by omega⟩
  invFun x :=
    if h : x.1 < m then ⟨2 * x.1, by omega⟩
    else ⟨2 * (x.1 - m) + 1, by omega⟩
  left_inv i := by
    ext
    dsimp only
    by_cases h : i.1 % 2 = 0
    · simp only [h, ↓reduceDIte]
      have hlt : i.1 / 2 < m := by omega
      simp only [hlt, ↓reduceDIte]
      omega
    · simp only [h, ↓reduceDIte]
      have hge : ¬m + i.1 / 2 < m := by omega
      simp only [hge, ↓reduceDIte]
      omega
  right_inv x := by
    ext
    dsimp only
    by_cases h : x.1 < m
    · simp only [h, ↓reduceDIte]
      have hev : (2 * x.1) % 2 = 0 := by omega
      simp only [hev, ↓reduceDIte]
      omega
    · simp only [h, ↓reduceDIte]
      have hodd : ¬(2 * (x.1 - m) + 1) % 2 = 0 := by omega
      simp only [hodd, ↓reduceDIte]
      omega

/-- Path graph on `Fin (2 * m)` whose vertices are ordered by `altKey m` (`main.tex:525`). -/
def alternatingPath (m : ℕ) : SimpleGraph (Fin (2 * m)) :=
  (pathGraph (2 * m)).comap (altKey m).symm

/-- Graph isomorphism between `alternatingPath m` and `pathGraph (2 * m)`. -/
def alternatingPathIsoPath (m : ℕ) : alternatingPath m ≃g pathGraph (2 * m) where
  toEquiv := (altKey m).symm
  map_rel_iff' := Iff.rfl

/-- Partner involution pairing each `x : Fin (2 * m)` with the vertex whose key differs by `m`. -/
def altPartner (m : ℕ) (x : Fin (2 * m)) : Fin (2 * m) :=
  if h : x.1 < m then ⟨x.1 + m, by omega⟩ else ⟨x.1 - m, by omega⟩

theorem altPartner_involutive (m : ℕ) (x : Fin (2 * m)) :
    altPartner m (altPartner m x) = x := by
  ext
  by_cases h : x.1 < m
  · simp only [altPartner, h, ↓reduceDIte]
    have hge : ¬x.1 + m < m := by omega
    simp only [hge, ↓reduceDIte]
    omega
  · simp only [altPartner, h, ↓reduceDIte]
    have hlt : x.1 - m < m := by omega
    simp only [hlt, ↓reduceDIte]
    omega

theorem alternatingPath_adj_altPartner {m : ℕ} (x : Fin (2 * m)) :
    (alternatingPath m).Adj x (altPartner m x) := by
  have hlt_case : ∀ y : Fin (2 * m), y.1 < m →
      (alternatingPath m).Adj y (altPartner m y) := by
    intro y hy
    change (pathGraph (2 * m)).Adj ((altKey m).symm y) ((altKey m).symm (altPartner m y))
    rw [SimpleGraph.pathGraph_adj]
    simp only [altKey, altPartner, Equiv.coe_fn_symm_mk, hy, ↓reduceDIte]
    have hge : ¬y.1 + m < m := by omega
    simp only [hge, ↓reduceDIte]
    omega
  by_cases h : x.1 < m
  · exact hlt_case x h
  · have hlt : (altPartner m x).1 < m := by
      simp only [altPartner, h, ↓reduceDIte]
      omega
    have hadj := hlt_case (altPartner m x) hlt
    rw [altPartner_involutive] at hadj
    exact hadj.symm

/-- `alternatingPath m` is a tree whenever `1 ≤ m`. -/
theorem isTree_alternatingPath {m : ℕ} (hm : 1 ≤ m) : (alternatingPath m).IsTree :=
  (alternatingPathIsoPath m).isTree_iff.mpr (isTree_pathGraph.mpr (by omega))

/-- Every vertex of `pathGraph n` has degree at most `2`. -/
private lemma pathGraph_neighborSet_encard_le_two (n : ℕ) (v : Fin n) :
    ((pathGraph n).neighborSet v).encard ≤ 2 := by
  have hsub : (pathGraph n).neighborSet v ⊆
      ({w : Fin n | w.1 = v.1 + 1} ∪ {w : Fin n | w.1 + 1 = v.1}) := by
    intro w hw
    rw [SimpleGraph.mem_neighborSet, SimpleGraph.pathGraph_adj] at hw
    rcases hw with h | h
    · exact Or.inl h.symm
    · exact Or.inr h
  have h1 : {w : Fin n | w.1 = v.1 + 1}.encard ≤ 1 := by
    by_cases hlt : v.1 + 1 < n
    · have heq : {w : Fin n | w.1 = v.1 + 1} = {⟨v.1 + 1, hlt⟩} := by
        ext w
        simp [Fin.ext_iff]
      rw [heq]
      simp
    · have heq : {w : Fin n | w.1 = v.1 + 1} = ∅ := by
        ext w
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        omega
      rw [heq]
      simp
  have h2 : {w : Fin n | w.1 + 1 = v.1}.encard ≤ 1 := by
    by_cases hpos : 0 < v.1
    · have heq : {w : Fin n | w.1 + 1 = v.1} = {⟨v.1 - 1, by omega⟩} := by
        ext w
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Fin.ext_iff]
        omega
      rw [heq]
      simp
    · have heq : {w : Fin n | w.1 + 1 = v.1} = ∅ := by
        ext w
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        omega
      rw [heq]
      simp
  calc ((pathGraph n).neighborSet v).encard
    _ ≤ ({w : Fin n | w.1 = v.1 + 1} ∪ {w : Fin n | w.1 + 1 = v.1}).encard :=
      Set.encard_le_encard hsub
    _ ≤ {w : Fin n | w.1 = v.1 + 1}.encard + {w : Fin n | w.1 + 1 = v.1}.encard :=
      Set.encard_union_le _ _
    _ ≤ 1 + 1 := add_le_add h1 h2
    _ = 2 := rfl

/-- `alternatingPath m` is itself a binary tree (maximum degree `≤ 2 ≤ 3`). -/
theorem isBinaryTree_alternatingPath {m : ℕ} (hm : 1 ≤ m) :
    IsBinaryTree (alternatingPath m) := by
  have hpath : IsBinaryTree (pathGraph (2 * m)) := by
    rw [isBinaryTree_iff]
    refine ⟨isTree_pathGraph.mpr (by omega), fun v ↦ ?_⟩
    exact (pathGraph_neighborSet_encard_le_two (2 * m) v).trans (by norm_num)
  exact hpath.of_iso (alternatingPathIsoPath m).symm

/-- Embedding `alternatingPath m` into itself incurs exact cost `2 * m - 1` (`main.tex:527`). -/
theorem tbtCost_alternatingPath_self {m : ℕ} (hm : 1 ≤ m) :
    tbtCost (alternatingPath m) (alternatingPath m) = 2 * m - 1 := by
  classical
  have hT := isTree_alternatingPath hm
  have hcard : (alternatingPath m).edgeFinset.card = 2 * m - 1 := by
    have := hT.card_edgeFinset
    simp only [Fintype.card_fin] at this
    omega
  rw [tbtCost_eq_edgeCost, edgeCost_eq_sum_edgeFinset]
  rw [← hcard, Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  induction e using Sym2.ind with
  | _ u v =>
    simp only [Sym2.lift_mk, Function.Embedding.refl_apply]
    exact SimpleGraph.dist_eq_one_iff_adj.mpr ((alternatingPath m).mem_edgeFinset.mp he)

end AlternatingPath

section BSTBridge

variable {α : Type*} [LinearOrder α]

/-- Membership in `btNodes t` agrees with `Cslib.DataStructure.SearchTree.elements t`. -/
theorem mem_btNodes_iff_mem_elements (t : BinaryTree α) (x : α) :
    x ∈ btNodes t ↔ x ∈ elements t := by
  induction t with
  | nil => simp [elements]
  | node a l r ihl ihr =>
    rw [mem_btNodes_node, mem_elements_node, ihl, ihr]

/-- Every `Cslib.DataStructure.SearchTree.Ordered` binary search tree has distinct node labels. -/
theorem btNodup_of_ordered {t : BinaryTree α} (ht : Ordered t) : btNodup t := by
  induction t with
  | nil => exact btNodup_nil
  | node a l r ihl ihr =>
    rw [btNodup_node_iff]
    refine ⟨?_, ?_, ?_, ihl ht.1, ihr ht.2.1⟩
    · intro h
      exact ht.notMem_elements_union (Finset.mem_union_left _
        ((mem_btNodes_iff_mem_elements l a).mp h))
    · intro h
      exact ht.notMem_elements_union (Finset.mem_union_right _
        ((mem_btNodes_iff_mem_elements r a).mp h))
    · intro x hxl hxr
      exact Finset.disjoint_left.mp ht.disjoint_elements
        ((mem_btNodes_iff_mem_elements l x).mp hxl)
        ((mem_btNodes_iff_mem_elements r x).mp hxr)

/-- A finite set of keys is order-convex if it contains every key between any two of its
elements. -/
def OrderConvex (S : Finset α) : Prop :=
  ∀ ⦃a b c : α⦄, a ∈ S → c ∈ S → a ≤ b → b ≤ c → b ∈ S

/-- Every subtree of an `Ordered` BST whose total key set is order-convex also has an
order-convex key set (`main.tex:579`). -/
theorem orderConvex_elements_of_isSubtree {s t : BinaryTree α} (ht : Ordered t)
    (hconv : OrderConvex (elements t)) (hsub : IsSubtree s t) :
    OrderConvex (elements s) := by
  induction t with
  | nil =>
    rw [isSubtree_nil_iff.mp hsub]
    exact hconv
  | node root l r ihl ihr =>
    rcases isSubtree_node_iff.mp hsub with rfl | hsubl | hsubr
    · exact hconv
    · apply ihl ht.1 _ hsubl
      intro a b c ha hc hab hbc
      have hb_in : b ∈ elements (.node root l r) :=
        hconv (mem_elements_node.mpr (Or.inr (Or.inl ha)))
          (mem_elements_node.mpr (Or.inr (Or.inl hc))) hab hbc
      have hblt : b < root := lt_of_le_of_lt hbc (ht.2.2.1 c hc)
      rcases mem_elements_node.mp hb_in with rfl | hbl | hbr
      · exact False.elim (lt_irrefl b hblt)
      · exact hbl
      · exact False.elim (lt_asymm hblt (ht.2.2.2 b hbr))
    · apply ihr ht.2.1 _ hsubr
      intro a b c ha hc hab hbc
      have hb_in : b ∈ elements (.node root l r) :=
        hconv (mem_elements_node.mpr (Or.inr (Or.inr ha)))
          (mem_elements_node.mpr (Or.inr (Or.inr hc))) hab hbc
      have hrb : root < b := lt_of_lt_of_le (ht.2.2.2 a ha) hab
      rcases mem_elements_node.mp hb_in with rfl | hbl | hbr
      · exact False.elim (lt_irrefl b hrb)
      · exact False.elim (lt_asymm hrb (ht.2.2.1 b hbl))
      · exact hbr

/-- Centroid subtree lemma (`main.tex:578`): every binary tree with strictly more than `m ≥ 1`
nodes contains a nonempty subtree of size between `m / 2` and `m`
(i.e. `m ≤ 2 * s.numNodes ∧ s.numNodes ≤ m`). -/
theorem exists_balanced_subtree {β : Type*} {m : ℕ} (hm : 1 ≤ m) :
    ∀ (t : BinaryTree β), m < t.numNodes →
      ∃ (r_s : β) (sl sr : BinaryTree β),
        IsSubtree (.node r_s sl sr) t ∧
        m ≤ 2 * (BinaryTree.node r_s sl sr).numNodes ∧
        (BinaryTree.node r_s sl sr).numNodes ≤ m
  | .nil, h => by simp at h
  | .node a l r, h => by
    simp only [BinaryTree.numNodes] at h
    by_cases hlr : r.numNodes ≤ l.numNodes
    · have hl_ge : m ≤ 2 * l.numNodes := by omega
      by_cases hl_le : l.numNodes ≤ m
      · cases l with
        | nil => simp at hl_ge; omega
        | node la ll lr =>
          exact ⟨la, ll, lr, IsSubtree.of_left (IsSubtree.refl _), hl_ge, hl_le⟩
      · obtain ⟨r_s, sl, sr, hsub, h1, h2⟩ := exists_balanced_subtree hm l (by omega)
        exact ⟨r_s, sl, sr, IsSubtree.of_left hsub, h1, h2⟩
    · have hr_ge : m ≤ 2 * r.numNodes := by omega
      by_cases hr_le : r.numNodes ≤ m
      · cases r with
        | nil => simp at hr_ge; omega
        | node ra rl rr =>
          exact ⟨ra, rl, rr, IsSubtree.of_right (IsSubtree.refl _), hr_ge, hr_le⟩
      · obtain ⟨r_s, sl, sr, hsub, h1, h2⟩ := exists_balanced_subtree hm r (by omega)
        exact ⟨r_s, sl, sr, IsSubtree.of_right hsub, h1, h2⟩
termination_by t _ => t.numNodes

end BSTBridge

section DepthLowerBound

variable {α : Type*} [DecidableEq α]

/-- At depth `d`, a label-distinct `BinaryTree` has at most `2 ^ d` nodes. -/
theorem card_filter_btDepth_le_two_pow :
    ∀ (t : BinaryTree α), btNodup t → ∀ d : ℕ,
      ((btNodes t).toFinset.filter fun x ↦ btDepth t x = d).card ≤ 2 ^ d
  | .nil, _, d => by simp
  | .node a l r, ht, 0 => by
    have hsub : ((btNodes (.node a l r)).toFinset.filter
        fun x ↦ btDepth (.node a l r) x = 0) ⊆ {a} := by
      intro x hx
      rw [Finset.mem_filter, List.mem_toFinset] at hx
      rw [Finset.mem_singleton]
      rcases mem_btNodes_node.mp hx.1 with rfl | hxl | hxr
      · rfl
      · rw [btDepth_node_left ht hxl] at hx; omega
      · rw [btDepth_node_right ht hxr] at hx; omega
    calc ((btNodes (.node a l r)).toFinset.filter fun x ↦ btDepth (.node a l r) x = 0).card
      _ ≤ ({a} : Finset α).card := Finset.card_le_card hsub
      _ = 2 ^ 0 := by simp
  | .node a l r, ht, d + 1 => by
    have ihl := card_filter_btDepth_le_two_pow l ht.left d
    have ihr := card_filter_btDepth_le_two_pow r ht.right d
    have hsub : ((btNodes (.node a l r)).toFinset.filter
          fun x ↦ btDepth (.node a l r) x = d + 1) ⊆
        ((btNodes l).toFinset.filter fun x ↦ btDepth l x = d) ∪
          ((btNodes r).toFinset.filter fun x ↦ btDepth r x = d) := by
      intro x hx
      rw [Finset.mem_filter, List.mem_toFinset] at hx
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter,
        List.mem_toFinset, List.mem_toFinset]
      rcases mem_btNodes_node.mp hx.1 with rfl | hxl | hxr
      · rw [btDepth_root] at hx; omega
      · rw [btDepth_node_left ht hxl] at hx
        exact Or.inl ⟨hxl, by omega⟩
      · rw [btDepth_node_right ht hxr] at hx
        exact Or.inr ⟨hxr, by omega⟩
    calc ((btNodes (.node a l r)).toFinset.filter fun x ↦ btDepth (.node a l r) x = d + 1).card
      _ ≤ (((btNodes l).toFinset.filter fun x ↦ btDepth l x = d) ∪
            ((btNodes r).toFinset.filter fun x ↦ btDepth r x = d)).card :=
        Finset.card_le_card hsub
      _ ≤ ((btNodes l).toFinset.filter fun x ↦ btDepth l x = d).card +
            ((btNodes r).toFinset.filter fun x ↦ btDepth r x = d).card :=
        Finset.card_union_le _ _
      _ ≤ 2 ^ d + 2 ^ d := add_le_add ihl ihr
      _ = 2 ^ (d + 1) := by rw [Nat.pow_succ]; omega

private lemma sum_weighted_two_pow (h : ℕ) :
    (∑ d ∈ Finset.range h, (h - d) * 2 ^ d) + h + 2 = 2 ^ (h + 1) := by
  induction h with
  | zero => simp
  | succ h ih =>
    have hpow : (∑ d ∈ Finset.range (h + 1), 2 ^ d) + 1 = 2 ^ (h + 1) := by
      clear ih
      induction h with
      | zero => simp
      | succ k ihk =>
        rw [Finset.sum_range_succ, Nat.pow_succ]
        omega
    rw [Finset.sum_range_succ]
    have hsplit : ∑ d ∈ Finset.range h, (h + 1 - d) * 2 ^ d =
        (∑ d ∈ Finset.range h, (h - d) * 2 ^ d) + ∑ d ∈ Finset.range h, 2 ^ d := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      rw [Finset.mem_range] at hd
      have h1 : h + 1 - d = (h - d) + 1 := by omega
      rw [h1, add_mul, one_mul]
    rw [hsplit]
    have htail : (h + 1 - h) * 2 ^ h = 2 ^ h := by simp
    rw [htail]
    have hsum_succ : (∑ d ∈ Finset.range h, 2 ^ d) + 2 ^ h = ∑ d ∈ Finset.range (h + 1), 2 ^ d :=
      (Finset.sum_range_succ (fun d ↦ 2 ^ d) h).symm
    have hpow2 : 2 ^ (h + 1 + 1) = 2 ^ (h + 1) + 2 ^ (h + 1) := by
      rw [Nat.pow_succ]
      omega
    omega

/-- Average-depth lower bound for any label-distinct binary tree on `k ≥ 1` nodes
(`main.tex:582`): `∑_{x ∈ t} btDepth t x ≥ k * (log₂ k - 3)`. -/
theorem sum_btDepth_lower_bound {t : BinaryTree α} (ht : btNodup t) (hk : 1 ≤ t.numNodes) :
    (t.numNodes : ℝ) * (Real.logb 2 (t.numNodes : ℝ) - 3) ≤
      ∑ x ∈ (btNodes t).toFinset, (btDepth t x : ℝ) := by
  let S := (btNodes t).toFinset
  have hS_card : S.card = t.numNodes := by
    rw [List.toFinset_card_of_nodup ht.nodup, btNodes_length]
  set h := Nat.log 2 t.numNodes
  -- Step 1: `h * k ≤ ∑ x ∈ S, btDepth t x + ∑_{d < h} (h - d) * 2 ^ d`.
  have hstep1 : h * t.numNodes ≤
      (∑ x ∈ S, btDepth t x) + ∑ d ∈ Finset.range h, (h - d) * 2 ^ d := by
    have hpoint : ∀ x ∈ S, h ≤ btDepth t x + if btDepth t x < h then h - btDepth t x else 0 := by
      intro x _
      split_ifs <;> omega
    have hsum1 : h * S.card ≤ (∑ x ∈ S, btDepth t x) +
        ∑ x ∈ S.filter (fun x ↦ btDepth t x < h), (h - btDepth t x) := by
      calc h * S.card
        _ = ∑ _x ∈ S, h := by simp [mul_comm]
        _ ≤ ∑ x ∈ S, (btDepth t x + if btDepth t x < h then h - btDepth t x else 0) :=
          Finset.sum_le_sum hpoint
        _ = (∑ x ∈ S, btDepth t x) +
              ∑ x ∈ S, (if btDepth t x < h then h - btDepth t x else 0) := Finset.sum_add_distrib
        _ = (∑ x ∈ S, btDepth t x) +
              ∑ x ∈ S.filter (fun x ↦ btDepth t x < h), (h - btDepth t x) := by
          rw [Finset.sum_filter]
    have hmaps : ∀ x ∈ S.filter (fun x ↦ btDepth t x < h), btDepth t x ∈ Finset.range h := by
      intro x hx
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
    have hsum2 : ∑ x ∈ S.filter (fun x ↦ btDepth t x < h), (h - btDepth t x) ≤
        ∑ d ∈ Finset.range h, (h - d) * 2 ^ d := by
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_le_sum fun d hd ↦ ?_
      have hcongr : ∑ x ∈ (S.filter (fun x ↦ btDepth t x < h)).filter (fun x ↦ btDepth t x = d),
            (h - btDepth t x) =
          ((S.filter (fun x ↦ btDepth t x < h)).filter (fun x ↦ btDepth t x = d)).card *
            (h - d) := by
        rw [Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2],
          Finset.sum_const, smul_eq_mul]
      rw [hcongr, mul_comm]
      have hsub : (S.filter (fun x ↦ btDepth t x < h)).filter (fun x ↦ btDepth t x = d) ⊆
          S.filter (fun x ↦ btDepth t x = d) := by
        intro x hx
        rw [Finset.mem_filter] at hx ⊢
        exact ⟨(Finset.mem_filter.mp hx.1).1, hx.2⟩
      exact Nat.mul_le_mul_left (h - d)
        ((Finset.card_le_card hsub).trans (card_filter_btDepth_le_two_pow t ht d))
    rw [← hS_card]
    omega
  -- Step 2: Combine with `sum_weighted_two_pow` and `2 ^ (h + 1) ≤ 2 * k`.
  have hpow_le : 2 ^ (h + 1) ≤ 2 * t.numNodes := by
    have h1 : 2 ^ h ≤ t.numNodes := Nat.pow_log_le_self 2 (by omega)
    rw [Nat.pow_succ]
    omega
  have hwt := sum_weighted_two_pow h
  have hnat_bound : h * t.numNodes ≤ (∑ x ∈ S, btDepth t x) + 2 * t.numNodes := by omega
  have hreal_bound : (h : ℝ) * (t.numNodes : ℝ) - 2 * (t.numNodes : ℝ) ≤
      ∑ x ∈ S, (btDepth t x : ℝ) := by
    have hcast : ((h * t.numNodes : ℕ) : ℝ) ≤ (((∑ x ∈ S, btDepth t x) + 2 * t.numNodes : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat_bound
    push_cast at hcast
    linarith
  have hlog_lt : Real.logb 2 (t.numNodes : ℝ) < (h : ℝ) + 1 := by
    have hlt : t.numNodes < 2 ^ (h + 1) := Nat.lt_pow_succ_log_self (by norm_num) t.numNodes
    have hpos : (0 : ℝ) < (t.numNodes : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) hpos]
    have hcast : ((2 ^ (h + 1) : ℕ) : ℝ) = (2 : ℝ) ^ ((h : ℝ) + 1) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, Nat.cast_add, Nat.cast_one]
    rw [← hcast]
    exact_mod_cast hlt
  have hmul : (t.numNodes : ℝ) * (Real.logb 2 (t.numNodes : ℝ) - 3) ≤
      (h : ℝ) * (t.numNodes : ℝ) - 2 * (t.numNodes : ℝ) := by
    have hk_nonneg : (0 : ℝ) ≤ (t.numNodes : ℝ) := Nat.cast_nonneg _
    nlinarith
  exact hmul.trans hreal_bound

end DepthLowerBound

section MainBSTTheorem

/-- No key `x` in an order-convex subset `S ⊆ Fin (2 * m)` of size `≤ m` can have its
`±m`-partner inside `S` (`main.tex:580`). -/
theorem altPartner_notMem_of_orderConvex_card_le {m : ℕ} {S : Finset (Fin (2 * m))}
    (hconv : OrderConvex S) (hcard : S.card ≤ m) {x : Fin (2 * m)} (hx : x ∈ S) :
    altPartner m x ∉ S := by
  intro hp
  let a : ℕ := if x.1 < m then x.1 else x.1 - m
  have ha_lt : a < m := by
    dsimp only [a]
    split_ifs <;> omega
  have ha_mem : (⟨a, by omega⟩ : Fin (2 * m)) ∈ S := by
    dsimp only [a]
    split_ifs with hlt
    · exact hx
    · simpa [altPartner, hlt] using hp
  have ham_mem : (⟨a + m, by omega⟩ : Fin (2 * m)) ∈ S := by
    dsimp only [a]
    split_ifs with hlt
    · simpa [altPartner, hlt] using hp
    · convert hx using 1
      ext
      dsimp only
      omega
  let f : Fin (m + 1) ↪ Fin (2 * m) :=
    ⟨fun j ↦ ⟨a + j.1, by omega⟩, fun j₁ j₂ h ↦ by
      ext
      have := congrArg Fin.val h
      dsimp only at this
      omega⟩
  have hsub : Finset.univ.map f ⊆ S := by
    intro y hy
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hy
    exact hconv ha_mem ham_mem (by change a ≤ a + j.1; omega)
      (by change a + j.1 ≤ a + m; omega)
  have hge : m + 1 ≤ S.card := by
    calc m + 1 = (Finset.univ.map f).card := by simp
      _ ≤ S.card := Finset.card_le_card hsub
  omega

/-- **Section 2 BST Lower Bound** (`ssec:bst`, `main.tex:523-583`):
For every `m ≥ 1` (`n = 2m`) and every `Cslib.DataStructure.SearchTree.Ordered` binary search
tree `t` on `Fin (2 * m)` containing all `2m` keys, its embedding cost for `alternatingPath m`
is at least `(n / 4) * (log₂ n - 5) = Ω(n log n)`, whereas `tbtCost (alternatingPath m)
(alternatingPath m) = n - 1`. -/
theorem bst_alternatingPath_lower_bound {m : ℕ} (hm : 1 ≤ m)
    (t : BinaryTree (Fin (2 * m))) (hord : Ordered t) (helem : elements t = Finset.univ) :
    ((2 * m : ℕ) : ℝ) / 4 * (Real.logb 2 ((2 * m : ℕ) : ℝ) - 5) ≤
      (tbtCost (alternatingPath m) (btGraph t) : ℝ) := by
  classical
  have hnodup : btNodup t := btNodup_of_ordered hord
  have hcov : ∀ x : Fin (2 * m), x ∈ btNodes t := fun x ↦
    (mem_btNodes_iff_mem_elements t x).mpr (by rw [helem]; exact Finset.mem_univ x)
  have ht_nodes : t.numNodes = 2 * m := by
    have hcard := card_elements hord
    rw [helem, Finset.card_univ, Fintype.card_fin] at hcard
    exact hcard.symm
  cases t with
  | nil => simp at ht_nodes; omega
  | node r_t lt rt =>
    -- Step 1: Extract a balanced subtree `s` with `m ≤ 2 * s.numNodes` and `s.numNodes ≤ m`.
    obtain ⟨r_s, sl, sr, hsub, hge, hle⟩ :=
      exists_balanced_subtree hm (.node r_t lt rt) (by omega)
    set s := BinaryTree.node r_s sl sr
    have hs_nodup : btNodup s := IsSubtree.nodup hsub hnodup
    have hs_conv : OrderConvex (elements s) :=
      orderConvex_elements_of_isSubtree hord
        (fun _ _ _ _ _ _ _ ↦ by rw [helem]; exact Finset.mem_univ _) hsub
    have hs_card : (elements s).card = s.numNodes := by
      have htoFinset : (btNodes s).toFinset = elements s := by
        ext x
        rw [List.mem_toFinset, mem_btNodes_iff_mem_elements]
      rw [← htoFinset, List.toFinset_card_of_nodup hs_nodup.nodup, btNodes_length]
    have hpartner_out : ∀ x ∈ elements s, altPartner m x ∉ elements s :=
      fun x hx ↦ altPartner_notMem_of_orderConvex_card_le hs_conv (by omega) hx
    -- Step 2: Every `x ∈ elements s` contributes a distinct cut edge `s(x, altPartner m x)`
    -- of `alternatingPath m` with distance `≥ btDepth s x` in `btGraph (.node r_t lt rt)`.
    let edgeOf : Fin (2 * m) → Sym2 (Fin (2 * m)) := fun x ↦ s(x, altPartner m x)
    have hedge_mem : ∀ x ∈ elements s, edgeOf x ∈ (alternatingPath m).edgeFinset := by
      intro x _
      exact (alternatingPath m).mem_edgeFinset.mpr (alternatingPath_adj_altPartner x)
    have hedge_inj : Set.InjOn edgeOf (elements s) := by
      intro x hx y hy heq
      rcases Sym2.eq_iff.mp heq with ⟨hxy, _⟩ | ⟨hxy, _⟩
      · exact hxy
      · exact False.elim (hpartner_out y hy (hxy ▸ hx))
    have hcost_ge : ∑ x ∈ elements s, btDepth s x ≤
        tbtCost (alternatingPath m) (btGraph (.node r_t lt rt)) := by
      rw [tbtCost_eq_edgeCost, edgeCost_eq_sum_edgeFinset]
      have hsub_edges : (elements s).image edgeOf ⊆ (alternatingPath m).edgeFinset := by
        intro e he
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp he
        exact hedge_mem x hx
      calc ∑ x ∈ elements s, btDepth s x
        _ ≤ ∑ x ∈ elements s, (btGraph (.node r_t lt rt)).dist x (altPartner m x) := by
          refine Finset.sum_le_sum fun x hx ↦ ?_
          have hx' : x ∈ btNodes s := (mem_btNodes_iff_mem_elements s x).mpr hx
          have hy' : altPartner m x ∉ btNodes s := fun h ↦
            hpartner_out x hx ((mem_btNodes_iff_mem_elements s _).mp h)
          exact btGraph_dist_ge_btDepth_of_outside_subtree hnodup hcov hsub hx' hy'
        _ = ∑ e ∈ (elements s).image edgeOf,
              Sym2.lift ⟨fun u v ↦ (btGraph (.node r_t lt rt)).dist u v,
                fun _ _ ↦ SimpleGraph.dist_comm⟩ e := by
          rw [Finset.sum_image hedge_inj]
          refine Finset.sum_congr rfl fun x _ ↦ rfl
        _ ≤ ∑ e ∈ (alternatingPath m).edgeFinset,
              Sym2.lift ⟨fun u v ↦ (btGraph (.node r_t lt rt)).dist u v,
                fun _ _ ↦ SimpleGraph.dist_comm⟩ e :=
          Finset.sum_le_sum_of_subset hsub_edges
    -- Step 3: Apply the binary-tree average-depth lower bound to `s`.
    have hs_pos : 1 ≤ s.numNodes := by omega
    have hdepth_lb := sum_btDepth_lower_bound hs_nodup hs_pos
    have htoFinset : (btNodes s).toFinset = elements s := by
      ext x
      rw [List.mem_toFinset, mem_btNodes_iff_mem_elements]
    rw [htoFinset] at hdepth_lb
    have hcost_real : (s.numNodes : ℝ) * (Real.logb 2 (s.numNodes : ℝ) - 3) ≤
        (tbtCost (alternatingPath m) (btGraph (.node r_t lt rt)) : ℝ) := by
      have hcast : ((∑ x ∈ elements s, btDepth s x : ℕ) : ℝ) ≤
          (tbtCost (alternatingPath m) (btGraph (.node r_t lt rt)) : ℝ) :=
        Nat.cast_le.mpr hcost_ge
      rw [Nat.cast_sum] at hcast
      exact hdepth_lb.trans hcast
    -- Step 4: Compare with `(2m / 4) * (log₂(2m) - 5)`.
    by_cases hneg : Real.logb 2 ((2 * m : ℕ) : ℝ) - 5 ≤ 0
    · have hnonpos : ((2 * m : ℕ) : ℝ) / 4 * (Real.logb 2 ((2 * m : ℕ) : ℝ) - 5) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg
      exact hnonpos.trans (Nat.cast_nonneg _)
    · push Not at hneg
      have h2m_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by positivity
      have hm4_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) / 4 := by positivity
      have hs_ge_real : ((2 * m : ℕ) : ℝ) / 4 ≤ (s.numNodes : ℝ) := by
        have hgeR : (m : ℝ) ≤ 2 * (s.numNodes : ℝ) := by exact_mod_cast hge
        push_cast
        linarith
      have hlog_shift : Real.logb 2 (((2 * m : ℕ) : ℝ) / 4) =
          Real.logb 2 ((2 * m : ℕ) : ℝ) - 2 := by
        rw [Real.logb_div h2m_pos.ne' (by norm_num : (4 : ℝ) ≠ 0)]
        have hlog4 : Real.logb 2 (4 : ℝ) = 2 := by
          have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
          rw [this, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
          norm_num
        rw [hlog4]
      have hlog_ge : Real.logb 2 ((2 * m : ℕ) : ℝ) - 2 ≤ Real.logb 2 (s.numNodes : ℝ) := by
        rw [← hlog_shift]
        exact Real.logb_le_logb_of_le (by norm_num) hm4_pos hs_ge_real
      have hmul_le : ((2 * m : ℕ) : ℝ) / 4 * (Real.logb 2 ((2 * m : ℕ) : ℝ) - 5) ≤
          (s.numNodes : ℝ) * (Real.logb 2 (s.numNodes : ℝ) - 3) := by
        nlinarith
      exact hmul_le.trans hcost_real

end MainBSTTheorem

end Papers.arxiv_2604_20786
