module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erwin Glazenburg, Frank Staals, "On
   strictly output sensitive color frequency reporting", arXiv:2603.11898,
   https://arxiv.org/abs/2603.11898, DOI: https://doi.org/10.46298/dmtcs.17715. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_11898.WallTree

import Mathlib.Tactic.Linarith

/-!
# Fractional Cascading on Binary Catalog Trees

Implements Chazelle–Guibas (1986) fractional cascading on arbitrary binary trees of strictly
increasing catalogs (`CatalogTree α β`). Promoting every odd-indexed entry (`promoteOddAux`)
from each child into its parent via two linear merges (`mergeTwo`) yields:

* linear total space `totalAugSize + rootAugSize ≤ 2 * totalOrigSize`,
* linear build time `O(totalOrigSize + numNodes)`,
* `O(log |rootAug|)` initial predecessor search at the root via `BalancedBST`, and
* `1`-step exact predecessor propagation (`stepLeft`, `stepRight`) across every parent-child edge.

Used in Section 3 (`lem:2d_dominance`) and Section 5 (2D staircase point location).

## Main definitions

* `CatalogTree`, `CatalogTree.totalOrigSize`, `CatalogTree.numNodes`, `CatalogTree.AllSorted`.
* `CascEntry`, `CascadedNode`, `CascadedTree`, `CascadedTree.buildTimed`.
* `CascadedTree.locateRoot`, `CascadedNode.origPredAt`, `CascadedNode.stepLeft`,
  `CascadedNode.stepRight`.

## Main results

* `CascadedTree.buildTimed_spec`: linear space and build time plus root predecessor correctness.
* `CascadedNode.origPredAt_eq`: `O(1)` extraction of the exact predecessor in the original catalog.
* `CascadedNode.stepLeft_spec`, `CascadedNode.stepRight_spec`: exact `1`-step child propagation.
-/

public section

namespace Papers.arxiv_2603_11898

/-- A binary tree where every node stores a sorted catalog `List (α × β)`. -/
public inductive CatalogTree (α β : Type*) where
  /-- Leaf holding a single catalog. -/
  | leaf (catalog : List (α × β))
  /-- Internal node holding a catalog and two subtrees. -/
  | node (catalog : List (α × β)) (left right : CatalogTree α β)

/-- Sum of original catalog lengths across all nodes of a `CatalogTree`. -/
@[expose] public def CatalogTree.totalOrigSize {α β : Type*} : CatalogTree α β → ℕ
  | .leaf c => c.length
  | .node c l r => c.length + l.totalOrigSize + r.totalOrigSize

/-- Original catalog size of a leaf `CatalogTree`. -/
@[simp] public theorem CatalogTree.totalOrigSize_leaf {α β : Type*} (c : List (α × β)) :
    (CatalogTree.leaf c).totalOrigSize = c.length := rfl

/-- Original catalog size of an internal `CatalogTree` node. -/
@[simp] public theorem CatalogTree.totalOrigSize_node {α β : Type*} (c : List (α × β))
    (l r : CatalogTree α β) :
    (CatalogTree.node c l r).totalOrigSize = c.length + l.totalOrigSize + r.totalOrigSize := rfl

/-- Number of nodes in a `CatalogTree`. -/
@[expose] public def CatalogTree.numNodes {α β : Type*} : CatalogTree α β → ℕ
  | .leaf _ => 1
  | .node _ l r => 1 + l.numNodes + r.numNodes

/-- Node count of a leaf `CatalogTree` is `1`. -/
@[simp] public theorem CatalogTree.numNodes_leaf {α β : Type*} (c : List (α × β)) :
    (CatalogTree.leaf c).numNodes = 1 := rfl

/-- Node count of an internal `CatalogTree` node. -/
@[simp] public theorem CatalogTree.numNodes_node {α β : Type*} (c : List (α × β))
    (l r : CatalogTree α β) :
    (CatalogTree.node c l r).numNodes = 1 + l.numNodes + r.numNodes := rfl

/-- Predicate asserting that every catalog in `T` is strictly increasing in its keys. -/
public def CatalogTree.AllSorted {α β : Type*} [LinearOrder α] : CatalogTree α β → Prop
  | .leaf c => c.Pairwise fun a b ↦ a.1 < b.1
  | .node c l r => c.Pairwise (fun a b ↦ a.1 < b.1) ∧ l.AllSorted ∧ r.AllSorted

/-- One entry of an augmented fractional-cascading catalog. -/
public structure CascEntry (α β : Type*) where
  /-- Key in the augmented catalog. -/
  key : α
  /-- Predecessor `(k, v)` with `k ≤ key` in this node's original catalog. -/
  origPred : Option (α × β)
  /-- Index in the left child's augmented catalog of the rightmost promoted entry `≤ key`. -/
  leftBridge : Option ℕ
  /-- Index in the right child's augmented catalog of the rightmost promoted entry `≤ key`. -/
  rightBridge : Option ℕ

/-- A binary tree of augmented fractional-cascading catalog arrays. -/
public inductive CascadedNode (α β : Type*) where
  /-- Leaf with an augmented catalog array. -/
  | leaf (entries : Array (CascEntry α β))
  /-- Internal node with an augmented catalog array and left/right cascaded subtrees. -/
  | node (entries : Array (CascEntry α β)) (left right : CascadedNode α β)

/-- Augmented catalog array stored at the root of a `CascadedNode`. -/
@[expose] public def CascadedNode.entries {α β : Type*} :
    CascadedNode α β → Array (CascEntry α β)
  | .leaf es => es
  | .node es _ _ => es

/-- Total number of augmented catalog entries across all nodes of a `CascadedNode`. -/
@[expose] public def CascadedNode.totalAugSize {α β : Type*} : CascadedNode α β → ℕ
  | .leaf es => es.size
  | .node es l r => es.size + l.totalAugSize + r.totalAugSize

/-- Full fractional-cascading structure pairing a `CascadedNode` with a root `BalancedBST`. -/
public structure CascadedTree (α β : Type*) where
  /-- Root of the cascaded binary tree. -/
  root : CascadedNode α β
  /-- Balanced BST mapping keys of `root.entries` to their 0-based array indices. -/
  rootBST : BalancedBST α ℕ

/-- Structural size of a `CascadedTree`. -/
@[expose] public def CascadedTree.size {α β : Type*} (ct : CascadedTree α β) : ℕ :=
  ct.root.totalAugSize + ct.rootBST.size + 1

/-- Extract every odd-indexed entry (`1, 3, 5, ...`) of a list of `CascEntry`s together with its
0-based index. -/
public def promoteOddAux {α β : Type*} (idx : ℕ) : List (CascEntry α β) → List (α × ℕ)
  | [] => []
  | [_] => []
  | _ :: e :: rest => (e.key, idx + 1) :: promoteOddAux (idx + 2) rest

/-- Exact length of `promoteOddAux`: `xs.length / 2`. -/
public theorem promoteOddAux_length {α β : Type*} :
    ∀ (xs : List (CascEntry α β)) (idx : ℕ),
      (promoteOddAux idx xs).length = xs.length / 2 := by
  intro xs
  induction hn : xs.length using Nat.strong_induction_on generalizing xs with
  | _ n ih =>
    intro idx
    match xs with
    | [] => simp [promoteOddAux, ← hn]
    | [_] => simp [promoteOddAux, ← hn]
    | _ :: e :: rest =>
      simp only [List.length_cons] at hn
      have hlt : rest.length < n := by omega
      have := ih rest.length hlt rest rfl (idx + 2)
      simp only [promoteOddAux, List.length_cons, this]
      omega

/-- Exact membership characterization of `promoteOddAux`. -/
public theorem mem_promoteOddAux_iff {α β : Type*} :
    ∀ (xs : List (CascEntry α β)) (idx : ℕ) (k : α) (j : ℕ),
      (k, j) ∈ promoteOddAux idx xs ↔
        idx ≤ j ∧ (j - idx) % 2 = 1 ∧ ∃ e, xs[j - idx]? = some e ∧ e.key = k := by
  intro xs
  induction hn : xs.length using Nat.strong_induction_on generalizing xs with
  | _ n ih =>
    intro idx k j
    match xs with
    | [] =>
      simp [promoteOddAux]
    | [e₀] =>
      simp only [promoteOddAux, List.not_mem_nil, false_iff, not_and, not_exists]
      intro hle hodd e hget
      have hlt : j - idx < 1 := (List.getElem?_eq_some_iff.mp hget).1
      omega
    | e₀ :: e₁ :: rest =>
      simp only [List.length_cons] at hn
      have hlt : rest.length < n := by omega
      have hrec := ih rest.length hlt rest rfl (idx + 2) k j
      simp only [promoteOddAux, List.mem_cons, Prod.mk.injEq]
      constructor
      · rintro (⟨rfl, rfl⟩ | htl)
        · refine ⟨by omega, by omega, e₁, ?_, rfl⟩
          have : idx + 1 - idx = 1 := by omega
          rw [this]; rfl
        · obtain ⟨hle, hodd, e, hget, hkey⟩ := hrec.mp htl
          refine ⟨by omega, by omega, e, ?_, hkey⟩
          have hsub : j - idx = (j - (idx + 2)) + 2 := by omega
          rw [hsub]
          exact hget
      · rintro ⟨hle, hodd, e, hget, hkey⟩
        by_cases hj1 : j = idx + 1
        · left
          subst hj1
          have hsub : idx + 1 - idx = 1 := by omega
          rw [hsub] at hget
          simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hget
          subst hget
          exact ⟨hkey.symm, rfl⟩
        · right
          have hj2 : idx + 2 ≤ j := by omega
          apply hrec.mpr
          refine ⟨hj2, by omega, e, ?_, hkey⟩
          have hsub : j - idx = (j - (idx + 2)) + 2 := by omega
          rw [hsub] at hget
          exact hget

/-- `promoteOddAux` preserves strict monotonicity of keys. -/
public theorem promoteOddAux_pairwise {α β : Type*} [LinearOrder α] :
    ∀ (xs : List (CascEntry α β)) (idx : ℕ),
      xs.Pairwise (fun a b ↦ a.key < b.key) →
      (promoteOddAux idx xs).Pairwise (fun a b ↦ a.1 < b.1) := by
  intro xs
  induction hn : xs.length using Nat.strong_induction_on generalizing xs with
  | _ n ih =>
    intro idx hpw
    match xs with
    | [] => simp [promoteOddAux]
    | [_] => simp [promoteOddAux]
    | e₀ :: e₁ :: rest =>
      simp only [List.length_cons] at hn
      have hlt : rest.length < n := by omega
      have hpw1 := (List.pairwise_cons.mp hpw).2
      rw [List.pairwise_cons] at hpw1
      simp only [promoteOddAux, List.pairwise_cons]
      refine ⟨?_, ih rest.length hlt rest rfl (idx + 2) hpw1.2⟩
      intro p hp
      rcases p with ⟨k, j⟩
      obtain ⟨_, _, e, hget, hkey⟩ := (mem_promoteOddAux_iff rest (idx + 2) k j).mp hp
      rw [← hkey]
      exact hpw1.1 e (List.mem_of_getElem? hget)

/-- Step-counted linear merge of two strictly increasing keyed lists, annotating every output key
with the rightmost value seen so far from each input list. -/
public def mergeTwo {α γ₁ γ₂ : Type*} [LinearOrder α] :
    Option γ₁ → Option γ₂ → List (α × γ₁) → List (α × γ₂) →
      Timed (List (α × Option γ₁ × Option γ₂))
  | _, _, [], [] => ⟨[], 1⟩
  | c1, _, [], (k2, v2) :: r2 =>
    let r := mergeTwo c1 (some v2) [] r2
    ⟨(k2, c1, some v2) :: r.val, r.steps + 1⟩
  | _, c2, (k1, v1) :: r1, [] =>
    let r := mergeTwo (some v1) c2 r1 []
    ⟨(k1, some v1, c2) :: r.val, r.steps + 1⟩
  | c1, c2, (k1, v1) :: r1, (k2, v2) :: r2 =>
    if k1 < k2 then
      let r := mergeTwo (some v1) c2 r1 ((k2, v2) :: r2)
      ⟨(k1, some v1, c2) :: r.val, r.steps + 1⟩
    else if k2 < k1 then
      let r := mergeTwo c1 (some v2) ((k1, v1) :: r1) r2
      ⟨(k2, c1, some v2) :: r.val, r.steps + 1⟩
    else
      let r := mergeTwo (some v1) (some v2) r1 r2
      ⟨(k1, some v1, some v2) :: r.val, r.steps + 1⟩

/-- Helper: `Option.or` for appending a head to a filtered list. -/
private theorem getLast?_cons_map_or {α γ : Type*} (hd : α × γ) (tl : List (α × γ))
    (c : Option γ) :
    (((hd :: tl).getLast?.map Prod.snd).or c) =
      ((tl.getLast?.map Prod.snd).or (some hd.2)) := by
  cases tl with
  | nil => rfl
  | cons b l =>
    have hne : b :: l ≠ [] := List.cons_ne_nil _ _
    rw [List.getLast?_cons_of_ne_nil hne]
    cases hlast : (b :: l).getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.mp hlast) hne
    | some p => rfl

/-- Full specification of `mergeTwo`: linear length and step bounds, strict monotonicity, exact
union of keys, and exact predecessor annotations from both input lists. -/
public theorem mergeTwo_spec {α γ₁ γ₂ : Type*} [LinearOrder α] :
    ∀ (xs : List (α × γ₁)) (ys : List (α × γ₂)) (c1 : Option γ₁) (c2 : Option γ₂),
      xs.Pairwise (fun a b ↦ a.1 < b.1) →
      ys.Pairwise (fun a b ↦ a.1 < b.1) →
      let r := mergeTwo c1 c2 xs ys
      r.val.length ≤ xs.length + ys.length ∧
        r.steps ≤ xs.length + ys.length + 1 ∧
        r.val.Pairwise (fun a b ↦ a.1 < b.1) ∧
        (∀ k : α, ((∃ v, (k, v) ∈ xs) ∨ (∃ v, (k, v) ∈ ys)) ↔
          ∃ u1 u2, (k, u1, u2) ∈ r.val) ∧
        (∀ k u1 u2, (k, u1, u2) ∈ r.val →
          u1 = ((xs.filter fun p ↦ decide (p.1 ≤ k)).getLast?.map Prod.snd).or c1 ∧
          u2 = ((ys.filter fun p ↦ decide (p.1 ≤ k)).getLast?.map Prod.snd).or c2) := by
  intro xs ys
  induction hn : xs.length + ys.length using Nat.strong_induction_on generalizing xs ys with
  | _ n ih =>
    intro c1 c2 hpx hpy
    match xs, ys with
    | [], [] =>
      simp [mergeTwo]
    | [], (k2, v2) :: r2 =>
      simp only [List.length_nil, List.length_cons, zero_add] at hn
      rw [List.pairwise_cons] at hpy
      obtain ⟨hlen, hst, hpw, hkeys, hpred⟩ :=
        ih r2.length (by omega) [] r2 (by simp) c1 (some v2) List.Pairwise.nil hpy.2
      refine ⟨by simp [mergeTwo]; omega, by simp [mergeTwo]; omega, ?_, ?_, ?_⟩
      · simp only [mergeTwo, List.pairwise_cons]
        refine ⟨?_, hpw⟩
        intro t ht
        rcases t with ⟨k, u1, u2⟩
        have hmem := (hkeys k).mpr ⟨u1, u2, ht⟩
        rcases hmem with ⟨_, hnil⟩ | ⟨v, hv⟩
        · simp at hnil
        · exact hpy.1 (k, v) hv
      · intro k
        simp only [mergeTwo, List.not_mem_nil, exists_false, false_or, List.mem_cons,
          Prod.mk.injEq]
        constructor
        · rintro ⟨v, ⟨rfl, rfl⟩ | htl⟩
          · exact ⟨c1, some v, Or.inl ⟨rfl, rfl, rfl⟩⟩
          · obtain ⟨u1, u2, hm⟩ := (hkeys k).mp (Or.inr ⟨v, htl⟩)
            exact ⟨u1, u2, Or.inr hm⟩
        · rintro ⟨u1, u2, ⟨rfl, rfl, rfl⟩ | htl⟩
          · exact ⟨v2, Or.inl ⟨rfl, rfl⟩⟩
          · rcases (hkeys k).mpr ⟨u1, u2, htl⟩ with ⟨_, hnil⟩ | ⟨v, hv⟩
            · simp at hnil
            · exact ⟨v, Or.inr hv⟩
      · intro k u1 u2 hm
        simp only [mergeTwo, List.mem_cons, Prod.mk.injEq] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | htl
        · have hnil : (r2.filter fun p ↦ decide (p.1 ≤ k)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro p hp; simp [not_le.mpr (hpy.1 p hp)]
          simp [hnil]
        · obtain ⟨h1, h2⟩ := hpred k u1 u2 htl
          have hk2_lt : k2 < k := by
            rcases (hkeys k).mpr ⟨u1, u2, htl⟩ with ⟨_, hnil⟩ | ⟨v, hv⟩
            · simp at hnil
            · exact hpy.1 (k, v) hv
          have hdec : decide (k2 ≤ k) = true := decide_eq_true (le_of_lt hk2_lt)
          refine ⟨h1, ?_⟩
          rw [h2, List.filter_cons, hdec]
          exact (getLast?_cons_map_or (k2, v2) _ c2).symm
    | (k1, v1) :: r1, [] =>
      simp only [List.length_nil, List.length_cons, add_zero] at hn
      rw [List.pairwise_cons] at hpx
      obtain ⟨hlen, hst, hpw, hkeys, hpred⟩ :=
        ih r1.length (by omega) r1 [] (by simp) (some v1) c2 hpx.2 List.Pairwise.nil
      refine ⟨by simp [mergeTwo]; omega, by simp [mergeTwo]; omega, ?_, ?_, ?_⟩
      · simp only [mergeTwo, List.pairwise_cons]
        refine ⟨?_, hpw⟩
        intro t ht
        rcases t with ⟨k, u1, u2⟩
        rcases (hkeys k).mpr ⟨u1, u2, ht⟩ with ⟨v, hv⟩ | ⟨_, hnil⟩
        · exact hpx.1 (k, v) hv
        · simp at hnil
      · intro k
        simp only [mergeTwo, List.not_mem_nil, exists_false, or_false, List.mem_cons,
          Prod.mk.injEq]
        constructor
        · rintro ⟨v, ⟨rfl, rfl⟩ | htl⟩
          · exact ⟨some v, c2, Or.inl ⟨rfl, rfl, rfl⟩⟩
          · obtain ⟨u1, u2, hm⟩ := (hkeys k).mp (Or.inl ⟨v, htl⟩)
            exact ⟨u1, u2, Or.inr hm⟩
        · rintro ⟨u1, u2, ⟨rfl, rfl, rfl⟩ | htl⟩
          · exact ⟨v1, Or.inl ⟨rfl, rfl⟩⟩
          · rcases (hkeys k).mpr ⟨u1, u2, htl⟩ with ⟨v, hv⟩ | ⟨_, hnil⟩
            · exact ⟨v, Or.inr hv⟩
            · simp at hnil
      · intro k u1 u2 hm
        simp only [mergeTwo, List.mem_cons, Prod.mk.injEq] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | htl
        · have hnil : (r1.filter fun p ↦ decide (p.1 ≤ k)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro p hp; simp [not_le.mpr (hpx.1 p hp)]
          simp [hnil]
        · obtain ⟨h1, h2⟩ := hpred k u1 u2 htl
          have hk1_lt : k1 < k := by
            rcases (hkeys k).mpr ⟨u1, u2, htl⟩ with ⟨v, hv⟩ | ⟨_, hnil⟩
            · exact hpx.1 (k, v) hv
            · simp at hnil
          have hdec : decide (k1 ≤ k) = true := decide_eq_true (le_of_lt hk1_lt)
          refine ⟨?_, h2⟩
          rw [h1, List.filter_cons, hdec]
          exact (getLast?_cons_map_or (k1, v1) _ c1).symm
    | (k1, v1) :: r1, (k2, v2) :: r2 =>
      simp only [List.length_cons] at hn
      rw [List.pairwise_cons] at hpx hpy
      by_cases h12 : k1 < k2
      · obtain ⟨hlen, hst, hpw, hkeys, hpred⟩ :=
          ih (r1.length + ((k2, v2) :: r2).length) (by simp; omega)
            r1 ((k2, v2) :: r2) rfl (some v1) c2 hpx.2 (List.pairwise_cons.mpr hpy)
        have hlt_all : ∀ k, ((∃ v, (k, v) ∈ r1) ∨ (∃ v, (k, v) ∈ (k2, v2) :: r2)) → k1 < k := by
          rintro k (⟨v, hv⟩ | ⟨v, hv⟩)
          · exact hpx.1 (k, v) hv
          · rcases List.mem_cons.mp hv with heq | htl
            · injection heq with hk _; exact hk ▸ h12
            · exact lt_trans h12 (hpy.1 (k, v) htl)
        simp only [mergeTwo, h12, ↓reduceIte]
        refine ⟨by simp at hlen ⊢; omega, by simp at hst ⊢; omega, ?_, ?_, ?_⟩
        · rw [List.pairwise_cons]
          refine ⟨fun t ht ↦ ?_, hpw⟩
          rcases t with ⟨k, u1, u2⟩
          exact hlt_all k ((hkeys k).mpr ⟨u1, u2, ht⟩)
        · intro k
          constructor
          · rintro (⟨v, hv⟩ | ⟨v, hv⟩)
            · rcases List.mem_cons.mp hv with heq | htl
              · injection heq with hk hv'; subst hk hv'
                exact ⟨some v, c2, by simp⟩
              · obtain ⟨u1, u2, hm⟩ := (hkeys k).mp (Or.inl ⟨v, htl⟩)
                exact ⟨u1, u2, List.mem_cons_of_mem _ hm⟩
            · obtain ⟨u1, u2, hm⟩ := (hkeys k).mp (Or.inr ⟨v, hv⟩)
              exact ⟨u1, u2, List.mem_cons_of_mem _ hm⟩
          · rintro ⟨u1, u2, hm⟩
            rcases List.mem_cons.mp hm with heq | htl
            · injection heq with hk _
              exact Or.inl ⟨v1, hk ▸ List.mem_cons_self⟩
            · rcases (hkeys k).mpr ⟨u1, u2, htl⟩ with ⟨v, hv⟩ | ⟨v, hv⟩
              · exact Or.inl ⟨v, List.mem_cons_of_mem _ hv⟩
              · exact Or.inr ⟨v, hv⟩
        · intro k u1 u2 hm
          simp only [List.mem_cons, Prod.mk.injEq] at hm
          rcases hm with ⟨rfl, rfl, rfl⟩ | htl
          · have hnil1 : (r1.filter fun p ↦ decide (p.1 ≤ k)) = [] := by
              rw [List.filter_eq_nil_iff]
              intro p hp; simp [not_le.mpr (hpx.1 p hp)]
            have hnil2 : (((k2, v2) :: r2).filter fun p ↦ decide (p.1 ≤ k)) = [] := by
              rw [List.filter_eq_nil_iff]
              intro p hp
              rcases List.mem_cons.mp hp with rfl | htl2
              · simp [not_le.mpr h12]
              · simp [not_le.mpr (lt_trans h12 (hpy.1 p htl2))]
            simp [hnil1, hnil2]
          · obtain ⟨h1, h2⟩ := hpred k u1 u2 htl
            have hk1_lt : k1 < k := hlt_all k ((hkeys k).mpr ⟨u1, u2, htl⟩)
            have hdec : decide (k1 ≤ k) = true := decide_eq_true (le_of_lt hk1_lt)
            refine ⟨?_, h2⟩
            rw [h1, List.filter_cons, hdec]
            exact (getLast?_cons_map_or (k1, v1) _ c1).symm
      · by_cases h21 : k2 < k1
        · obtain ⟨hlen, hst, hpw, hkeys, hpred⟩ :=
            ih (((k1, v1) :: r1).length + r2.length) (by simp; omega)
              ((k1, v1) :: r1) r2 rfl c1 (some v2) (List.pairwise_cons.mpr hpx) hpy.2
          have hlt_all : ∀ k, ((∃ v, (k, v) ∈ (k1, v1) :: r1) ∨ (∃ v, (k, v) ∈ r2)) → k2 < k := by
            rintro k (⟨v, hv⟩ | ⟨v, hv⟩)
            · rcases List.mem_cons.mp hv with heq | htl
              · injection heq with hk _; exact hk ▸ h21
              · exact lt_trans h21 (hpx.1 (k, v) htl)
            · exact hpy.1 (k, v) hv
          simp only [mergeTwo, h12, h21, ↓reduceIte]
          refine ⟨by simp at hlen ⊢; omega, by simp at hst ⊢; omega, ?_, ?_, ?_⟩
          · rw [List.pairwise_cons]
            refine ⟨fun t ht ↦ ?_, hpw⟩
            rcases t with ⟨k, u1, u2⟩
            exact hlt_all k ((hkeys k).mpr ⟨u1, u2, ht⟩)
          · intro k
            constructor
            · rintro (⟨v, hv⟩ | ⟨v, hv⟩)
              · obtain ⟨u1, u2, hm⟩ := (hkeys k).mp (Or.inl ⟨v, hv⟩)
                exact ⟨u1, u2, List.mem_cons_of_mem _ hm⟩
              · rcases List.mem_cons.mp hv with heq | htl
                · injection heq with hk hv'; subst hk hv'
                  exact ⟨c1, some v, by simp⟩
                · obtain ⟨u1, u2, hm⟩ := (hkeys k).mp (Or.inr ⟨v, htl⟩)
                  exact ⟨u1, u2, List.mem_cons_of_mem _ hm⟩
            · rintro ⟨u1, u2, hm⟩
              rcases List.mem_cons.mp hm with heq | htl
              · injection heq with hk _
                exact Or.inr ⟨v2, hk ▸ List.mem_cons_self⟩
              · rcases (hkeys k).mpr ⟨u1, u2, htl⟩ with ⟨v, hv⟩ | ⟨v, hv⟩
                · exact Or.inl ⟨v, hv⟩
                · exact Or.inr ⟨v, List.mem_cons_of_mem _ hv⟩
          · intro k u1 u2 hm
            simp only [List.mem_cons, Prod.mk.injEq] at hm
            rcases hm with ⟨rfl, rfl, rfl⟩ | htl
            · have hnil1 : (((k1, v1) :: r1).filter fun p ↦ decide (p.1 ≤ k)) = [] := by
                rw [List.filter_eq_nil_iff]
                intro p hp
                rcases List.mem_cons.mp hp with rfl | htl1
                · simp [not_le.mpr h21]
                · simp [not_le.mpr (lt_trans h21 (hpx.1 p htl1))]
              have hnil2 : (r2.filter fun p ↦ decide (p.1 ≤ k)) = [] := by
                rw [List.filter_eq_nil_iff]
                intro p hp; simp [not_le.mpr (hpy.1 p hp)]
              simp [hnil1, hnil2]
            · obtain ⟨h1, h2⟩ := hpred k u1 u2 htl
              have hk2_lt : k2 < k := hlt_all k ((hkeys k).mpr ⟨u1, u2, htl⟩)
              have hdec : decide (k2 ≤ k) = true := decide_eq_true (le_of_lt hk2_lt)
              refine ⟨h1, ?_⟩
              rw [h2, List.filter_cons, hdec]
              exact (getLast?_cons_map_or (k2, v2) _ c2).symm
        · have heq : k1 = k2 := le_antisymm (le_of_not_gt h21) (le_of_not_gt h12)
          subst heq
          obtain ⟨hlen, hst, hpw, hkeys, hpred⟩ :=
            ih (r1.length + r2.length) (by omega) r1 r2 rfl (some v1) (some v2) hpx.2 hpy.2
          have hlt_all : ∀ k, ((∃ v, (k, v) ∈ r1) ∨ (∃ v, (k, v) ∈ r2)) → k1 < k := by
            rintro k (⟨v, hv⟩ | ⟨v, hv⟩)
            · exact hpx.1 (k, v) hv
            · exact hpy.1 (k, v) hv
          simp only [mergeTwo, h12, ↓reduceIte]
          refine ⟨by simp at hlen ⊢; omega, by simp at hst ⊢; omega, ?_, ?_, ?_⟩
          · rw [List.pairwise_cons]
            refine ⟨fun t ht ↦ ?_, hpw⟩
            rcases t with ⟨k, u1, u2⟩
            exact hlt_all k ((hkeys k).mpr ⟨u1, u2, ht⟩)
          · intro k
            simp only [List.mem_cons, Prod.mk.injEq]
            constructor
            · rintro (⟨v, ⟨rfl, rfl⟩ | htl⟩ | ⟨v, ⟨rfl, rfl⟩ | htl⟩)
              · exact ⟨some v, some v2, Or.inl ⟨rfl, rfl, rfl⟩⟩
              · obtain ⟨u1, u2, hm⟩ := (hkeys k).mp (Or.inl ⟨v, htl⟩)
                exact ⟨u1, u2, Or.inr hm⟩
              · exact ⟨some v1, some v, Or.inl ⟨rfl, rfl, rfl⟩⟩
              · obtain ⟨u1, u2, hm⟩ := (hkeys k).mp (Or.inr ⟨v, htl⟩)
                exact ⟨u1, u2, Or.inr hm⟩
            · rintro ⟨u1, u2, ⟨rfl, rfl, rfl⟩ | htl⟩
              · exact Or.inl ⟨v1, Or.inl ⟨rfl, rfl⟩⟩
              · rcases (hkeys k).mpr ⟨u1, u2, htl⟩ with ⟨v, hv⟩ | ⟨v, hv⟩
                · exact Or.inl ⟨v, Or.inr hv⟩
                · exact Or.inr ⟨v, Or.inr hv⟩
          · intro k u1 u2 hm
            simp only [List.mem_cons, Prod.mk.injEq] at hm
            rcases hm with ⟨rfl, rfl, rfl⟩ | htl
            · have hnil1 : (r1.filter fun p ↦ decide (p.1 ≤ k)) = [] := by
                rw [List.filter_eq_nil_iff]
                intro p hp; simp [not_le.mpr (hpx.1 p hp)]
              have hnil2 : (r2.filter fun p ↦ decide (p.1 ≤ k)) = [] := by
                rw [List.filter_eq_nil_iff]
                intro p hp; simp [not_le.mpr (hpy.1 p hp)]
              simp [hnil1, hnil2]
            · obtain ⟨h1, h2⟩ := hpred k u1 u2 htl
              have hk1_lt : k1 < k := hlt_all k ((hkeys k).mpr ⟨u1, u2, htl⟩)
              have hdec : decide (k1 ≤ k) = true := decide_eq_true (le_of_lt hk1_lt)
              refine ⟨?_, ?_⟩
              · rw [h1, List.filter_cons, hdec]
                exact (getLast?_cons_map_or (k1, v1) _ c1).symm
              · rw [h2, List.filter_cons, hdec]
                exact (getLast?_cons_map_or (k1, v2) _ c2).symm

/-- Bottom-up linear-time construction of a `CascadedNode` from a `CatalogTree`. -/
public def CascadedNode.buildTimed {α β : Type*} [LinearOrder α] :
    CatalogTree α β → Timed (CascadedNode α β)
  | .leaf orig =>
    let es : Array (CascEntry α β) :=
      (orig.map fun p ↦ ⟨p.1, some p, none, none⟩).toArray
    ⟨.leaf es, orig.length + 1⟩
  | .node orig l r =>
    let rL := CascadedNode.buildTimed l
    let rR := CascadedNode.buildTimed r
    let pL := promoteOddAux 0 rL.val.entries.toList
    let pR := promoteOddAux 0 rR.val.entries.toList
    let rCh := mergeTwo none none pL pR
    let rAll := mergeTwo none none
      (orig.map fun p ↦ (p.1, p))
      (rCh.val.map fun t ↦ (t.1, (t.2.1, t.2.2)))
    let es : Array (CascEntry α β) :=
      (rAll.val.map fun t ↦
        ⟨t.1, t.2.1, t.2.2.bind Prod.fst, t.2.2.bind Prod.snd⟩).toArray
    ⟨.node es rL.val rR.val,
      rL.steps + rR.steps + rCh.steps + rAll.steps +
        rL.val.entries.size + rR.val.entries.size + orig.length + 1⟩

/-- Build a complete `CascadedTree` (augmented binary tree + root `BalancedBST`) in linear time. -/
public def CascadedTree.buildTimed {α β : Type*} [LinearOrder α]
    (T : CatalogTree α β) : Timed (CascadedTree α β) :=
  let rNode := CascadedNode.buildTimed T
  let indexed := indexList 0 (rNode.val.entries.toList.map CascEntry.key)
  let rBST := BalancedBST.ofSortedList indexed
  ⟨⟨rNode.val, rBST.val⟩, rNode.steps + rBST.steps + rNode.val.entries.size + 1⟩

/-- Exact predecessor index of `q` in an array of `CascEntry`s: `none` if no entry has `key ≤ q`,
or `some i` for the largest index `i < es.size` with `es[i].key ≤ q`. -/
public def IsExactPredPos {α β : Type*} [LinearOrder α]
    (es : Array (CascEntry α β)) (q : α) (pos : Option ℕ) : Prop :=
  match pos with
  | none => ∀ e ∈ es.toList, q < e.key
  | some i =>
    ∃ e, es[i]? = some e ∧ e.key ≤ q ∧
      ∀ e', es[i + 1]? = some e' → q < e'.key

/-- Structural validity of a `CascadedNode` with respect to its source `CatalogTree`. -/
public def CascadedNode.Valid {α β : Type*} [LinearOrder α] :
    CatalogTree α β → CascadedNode α β → Prop
  | .leaf orig, .leaf es =>
    es.toList.Pairwise (fun a b ↦ a.key < b.key) ∧
    (∀ k, (∃ v, (k, v) ∈ orig) → ∃ e ∈ es.toList, e.key = k) ∧
    (∀ e ∈ es.toList, e.origPred = (orig.filter fun p ↦ decide (p.1 ≤ e.key)).getLast?)
  | .node orig l r, .node es ndL ndR =>
    es.toList.Pairwise (fun a b ↦ a.key < b.key) ∧
    (∀ k, (∃ v, (k, v) ∈ orig) → ∃ e ∈ es.toList, e.key = k) ∧
    (∀ k, (∃ idx, (k, idx) ∈ promoteOddAux 0 ndL.entries.toList) → ∃ e ∈ es.toList, e.key = k) ∧
    (∀ k, (∃ idx, (k, idx) ∈ promoteOddAux 0 ndR.entries.toList) → ∃ e ∈ es.toList, e.key = k) ∧
    (∀ e ∈ es.toList,
      e.origPred = (orig.filter fun p ↦ decide (p.1 ≤ e.key)).getLast? ∧
      e.leftBridge = ((promoteOddAux 0 ndL.entries.toList).filter
        fun p ↦ decide (p.1 ≤ e.key)).getLast?.map Prod.snd ∧
      e.rightBridge = ((promoteOddAux 0 ndR.entries.toList).filter
        fun p ↦ decide (p.1 ≤ e.key)).getLast?.map Prod.snd) ∧
    CascadedNode.Valid l ndL ∧
    CascadedNode.Valid r ndR
  | _, _ => False

/-- Extract the original catalog predecessor at the current node in `O(1)` time from an exact
position `pos`. -/
@[expose] public def CascadedNode.origPredAt {α β : Type*}
    (nd : CascadedNode α β) (pos : Option ℕ) : Option (α × β) :=
  pos.bind fun i ↦ (nd.entries[i]?).bind CascEntry.origPred

/-- Advance a bridge index by at most 1 entry in a child's augmented array (`1` step). -/
@[expose] public def stepChild {α β : Type*} [LinearOrder α]
    (childEntries : Array (CascEntry α β)) (bridge : Option ℕ) (q : α) : Option ℕ :=
  let nextIdx := match bridge with | none => 0 | some k => k + 1
  match childEntries[nextIdx]? with
  | some e => if e.key ≤ q then some nextIdx else bridge
  | none => bridge

/-- Propagate an exact position from a parent node to its left child in `1` step. -/
@[expose] public def CascadedNode.stepLeft {α β : Type*} [LinearOrder α]
    (parentEntries childEntries : Array (CascEntry α β)) (pos : Option ℕ) (q : α) :
    Timed (Option ℕ) :=
  let bridge := pos.bind fun i ↦ (parentEntries[i]?).bind CascEntry.leftBridge
  ⟨stepChild childEntries bridge q, 1⟩

/-- `CascadedNode.stepLeft` takes exactly `1` step. -/
@[simp] public theorem CascadedNode.stepLeft_steps {α β : Type*} [LinearOrder α]
    (parentEntries childEntries : Array (CascEntry α β)) (pos : Option ℕ) (q : α) :
    (CascadedNode.stepLeft parentEntries childEntries pos q).steps = 1 := rfl

/-- Propagate an exact position from a parent node to its right child in `1` step. -/
@[expose] public def CascadedNode.stepRight {α β : Type*} [LinearOrder α]
    (parentEntries childEntries : Array (CascEntry α β)) (pos : Option ℕ) (q : α) :
    Timed (Option ℕ) :=
  let bridge := pos.bind fun i ↦ (parentEntries[i]?).bind CascEntry.rightBridge
  ⟨stepChild childEntries bridge q, 1⟩

/-- `CascadedNode.stepRight` takes exactly `1` step. -/
@[simp] public theorem CascadedNode.stepRight_steps {α β : Type*} [LinearOrder α]
    (parentEntries childEntries : Array (CascEntry α β)) (pos : Option ℕ) (q : α) :
    (CascadedNode.stepRight parentEntries childEntries pos q).steps = 1 := rfl

/-- Locate the exact predecessor position of `q` at the root of a `CascadedTree` in `O(log |root|)`
steps. -/
public def CascadedTree.locateRoot {α β : Type*} [LinearOrder α]
    (ct : CascadedTree α β) (q : α) : Timed (Option ℕ) :=
  let rPred := ct.rootBST.predSearch q
  ⟨rPred.val.map Prod.snd, rPred.steps⟩

/-- Helper: in a strictly increasing list, `filter (· ≤ k₂)` equals `filter (· ≤ k₁)` when no
element lies strictly between `k₁` and `k₂`. -/
private theorem filter_le_eq_of_gap {α γ : Type*} [LinearOrder α]
    (xs : List (α × γ)) {k₁ k₂ : α} (hle : k₁ ≤ k₂)
    (hgap : ∀ p ∈ xs, k₁ < p.1 → k₂ < p.1) :
    (xs.filter fun p ↦ decide (p.1 ≤ k₂)) = (xs.filter fun p ↦ decide (p.1 ≤ k₁)) := by
  apply List.filter_congr
  intro p hp
  by_cases h1 : p.1 ≤ k₁
  · simp [h1, le_trans h1 hle]
  · have hgt : k₂ < p.1 := hgap p hp (lt_of_not_ge h1)
    simp [h1, not_le.mpr hgt]

/-- Helper: key-based `getLast?` on a strictly increasing array equals `some e` iff `IsExactPredPos`
holds at `e`'s index. -/
private theorem pairwise_array_lt {α β : Type*} [LinearOrder α]
    {es : Array (CascEntry α β)} (hpw : es.toList.Pairwise fun a b ↦ a.key < b.key)
    {i j : ℕ} {ei ej : CascEntry α β} (hi : es[i]? = some ei) (hj : es[j]? = some ej)
    (hij : i < j) : ei.key < ej.key := by
  have hi' : es.toList[i]? = some ei := by simpa using hi
  have hj' : es.toList[j]? = some ej := by simpa using hj
  have hi_lt : i < es.toList.length := (List.getElem?_eq_some_iff.mp hi').1
  have hj_lt : j < es.toList.length := (List.getElem?_eq_some_iff.mp hj').1
  have hei : es.toList[i] = ei := by simpa [List.getElem?_eq_getElem hi_lt] using hi'
  have hej : es.toList[j] = ej := by simpa [List.getElem?_eq_getElem hj_lt] using hj'
  rw [← hei, ← hej]
  exact List.pairwise_iff_getElem.mp hpw i j hi_lt hj_lt hij

/-- `O(1)` original-catalog predecessor extraction correctness: if `pos` is an exact predecessor
position of `q` in `nd.entries`, then `nd.origPredAt pos` equals the exact rightmost entry `≤ q`
in `orig`! -/
public theorem CascadedNode.origPredAt_eq {α β : Type*} [LinearOrder α]
    {orig : List (α × β)} {es : Array (CascEntry α β)}
    (hpw : es.toList.Pairwise fun a b ↦ a.key < b.key)
    (hcov : ∀ k, (∃ v, (k, v) ∈ orig) → ∃ e ∈ es.toList, e.key = k)
    (horig : ∀ e ∈ es.toList,
      e.origPred = (orig.filter fun p ↦ decide (p.1 ≤ e.key)).getLast?)
    {q : α} {pos : Option ℕ} (hpos : IsExactPredPos es q pos) :
    (pos.bind fun i ↦ (es[i]?).bind CascEntry.origPred) =
      (orig.filter fun p ↦ decide (p.1 ≤ q)).getLast? := by
  cases pos with
  | none =>
    simp only [Option.bind_none]
    have hnil : (orig.filter fun p ↦ decide (p.1 ≤ q)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro p hp
      obtain ⟨e, he, hkey⟩ := hcov p.1 ⟨p.2, hp⟩
      rw [← hkey]
      simp [not_le.mpr (hpos e he)]
    rw [hnil]; rfl
  | some i =>
    obtain ⟨e, he_get, he_le, he_next⟩ := hpos
    simp only [Option.bind_some, he_get,
      horig e (Array.mem_toList_iff.mpr (Array.mem_of_getElem? he_get))]
    congr 1
    symm
    apply filter_le_eq_of_gap orig he_le
    intro p hp hgt
    obtain ⟨e', he'_mem, hkey'⟩ := hcov p.1 ⟨p.2, hp⟩
    obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp he'_mem
    have hj_get : es[j]? = some e' := by
      have hj_sz : j < es.size := by simpa using hj_lt
      rw [Array.getElem?_eq_getElem hj_sz]
      exact congrArg some (by simpa using hj_eq)
    have hij : i < j := by
      by_contra hle
      have hji : j ≤ i := le_of_not_gt hle
      rcases lt_or_eq_of_le hji with hlt | rfl
      · have := pairwise_array_lt hpw hj_get he_get hlt
        exact not_lt_of_gt hgt (hkey' ▸ this)
      · rw [hj_get] at he_get
        injection he_get with heq
        subst heq
        exact lt_irrefl _ (hkey' ▸ hgt)
    have h1_lt : i + 1 < es.size := by
      have : j < es.size := (Array.getElem?_eq_some_iff.mp hj_get).1
      omega
    have hnext_get : es[i + 1]? = some es[i + 1] := Array.getElem?_eq_getElem h1_lt
    have hq_lt : q < es[i + 1].key := he_next es[i + 1] hnext_get
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt hij) with h1j | h1j
    · rw [← hkey']
      exact lt_trans hq_lt (pairwise_array_lt hpw hnext_get hj_get h1j)
    · subst h1j
      rw [hnext_get] at hj_get
      injection hj_get with heq
      rw [← hkey', ← heq]
      exact hq_lt

/-- Core `1`-step fractional-cascading propagation theorem: given an exact predecessor position
`pos` of `q` in a parent array `es`, propagating via `bridge` (which indexes `promoteOddAux 0 ch`)
yields an exact predecessor position of `q` in the child array `ch`! -/
private theorem stepChild_spec {α β : Type*} [LinearOrder α]
    {es ch : Array (CascEntry α β)}
    (hpw_es : es.toList.Pairwise fun a b ↦ a.key < b.key)
    (hpw_ch : ch.toList.Pairwise fun a b ↦ a.key < b.key)
    (hcov : ∀ k, (∃ idx, (k, idx) ∈ promoteOddAux 0 ch.toList) → ∃ e ∈ es.toList, e.key = k)
    (getBridge : CascEntry α β → Option ℕ)
    (hbr : ∀ e ∈ es.toList,
      getBridge e = ((promoteOddAux 0 ch.toList).filter
        fun p ↦ decide (p.1 ≤ e.key)).getLast?.map Prod.snd)
    {q : α} {pos : Option ℕ} (hpos : IsExactPredPos es q pos) :
    IsExactPredPos ch q (stepChild ch (pos.bind fun i ↦ (es[i]?).bind getBridge) q) := by
  set promo := promoteOddAux 0 ch.toList
  set bridge := pos.bind fun i ↦ (es[i]?).bind getBridge
  -- First show `bridge` equals `(promo.filter (·.1 ≤ q)).getLast?.map Prod.snd`!
  have hbridge_eq : bridge = (promo.filter fun p ↦ decide (p.1 ≤ q)).getLast?.map Prod.snd := by
    cases pos with
    | none =>
      simp only [bridge, Option.bind_none]
      have hnil : (promo.filter fun p ↦ decide (p.1 ≤ q)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro p hp
        obtain ⟨e, he, hkey⟩ := hcov p.1 ⟨p.2, hp⟩
        rw [← hkey]
        simp [not_le.mpr (hpos e he)]
      rw [hnil]; rfl
    | some i =>
      obtain ⟨e, he_get, he_le, he_next⟩ := hpos
      simp only [bridge, Option.bind_some, he_get,
        hbr e (Array.mem_toList_iff.mpr (Array.mem_of_getElem? he_get))]
      congr 2
      symm
      apply filter_le_eq_of_gap promo he_le
      intro p hp hgt
      obtain ⟨e', he'_mem, hkey'⟩ := hcov p.1 ⟨p.2, hp⟩
      obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp he'_mem
      have hj_get : es[j]? = some e' := by
        have hj_sz : j < es.size := by simpa using hj_lt
        rw [Array.getElem?_eq_getElem hj_sz]
        exact congrArg some (by simpa using hj_eq)
      have hij : i < j := by
        by_contra hle
        rcases lt_or_eq_of_le (le_of_not_gt hle) with hlt | rfl
        · exact not_lt_of_gt hgt (hkey' ▸ pairwise_array_lt hpw_es hj_get he_get hlt)
        · rw [hj_get] at he_get; injection he_get with heq; subst heq
          exact lt_irrefl _ (hkey' ▸ hgt)
      have h1_lt : i + 1 < es.size := by
        have : j < es.size := (Array.getElem?_eq_some_iff.mp hj_get).1; omega
      have hnext_get : es[i + 1]? = some es[i + 1] := Array.getElem?_eq_getElem h1_lt
      have hq_lt : q < es[i + 1].key := he_next es[i + 1] hnext_get
      rcases lt_or_eq_of_le (Nat.succ_le_of_lt hij) with h1j | h1j
      · rw [← hkey']
        exact lt_trans hq_lt (pairwise_array_lt hpw_es hnext_get hj_get h1j)
      · subst h1j; rw [hnext_get] at hj_get; injection hj_get with heq
        rw [← hkey', ← heq]; exact hq_lt
  -- Now split on `bridge`!
  cases hbr_val : bridge with
  | none =>
    -- No odd-indexed element of `ch` has `key ≤ q`, so if `ch[1]? = some e1` then `q < e1.key`!
    have hch1_gt : ∀ e1, ch[1]? = some e1 → q < e1.key := by
      intro e1 he1
      have hmem1 : (e1.key, 1) ∈ promo := by
        rw [mem_promoteOddAux_iff]
        exact ⟨Nat.zero_le _, rfl, e1, by simpa using he1, rfl⟩
      by_contra hle
      have hne : (promo.filter fun p ↦ decide (p.1 ≤ q)) ≠ [] := by
        intro hnil
        have hm : (e1.key, 1) ∈ promo.filter fun p ↦ decide (p.1 ≤ q) :=
          List.mem_filter.mpr ⟨hmem1, decide_eq_true (le_of_not_gt hle)⟩
        rw [hnil] at hm; simp at hm
      rw [hbr_val] at hbridge_eq
      cases hlast : (promo.filter fun p ↦ decide (p.1 ≤ q)).getLast? with
      | none => exact hne (List.getLast?_eq_none_iff.mp hlast)
      | some p => simp [hlast] at hbridge_eq
    unfold stepChild
    dsimp only
    cases h0 : ch[0]? with
    | none =>
      dsimp only
      intro e he
      obtain ⟨j, hj, _⟩ := List.mem_iff_getElem.mp he
      have : ch.size = 0 := by
        have := Array.getElem?_eq_none_iff.mp h0; omega
      simp at hj; omega
    | some e0 =>
      dsimp only
      split_ifs with hle0
      · exact ⟨e0, h0, hle0, hch1_gt⟩
      · intro e he
        obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp he
        have hj_sz : j < ch.size := by simpa using hj_lt
        have hj_get : ch[j]? = some e := by
          rw [Array.getElem?_eq_getElem hj_sz]; exact congrArg some (by simpa using hj_eq)
        rcases Nat.eq_zero_or_pos j with rfl | hj_pos
        · rw [h0] at hj_get; injection hj_get with heq; subst heq
          exact lt_of_not_ge hle0
        · exact lt_trans (lt_of_not_ge hle0) (pairwise_array_lt hpw_ch h0 hj_get hj_pos)
  | some k =>
    -- `(ek.key, k)` is the LAST promoted entry with `key ≤ q`, so `k` is odd, `ch[k].key ≤ q`,
    -- and if `ch[k + 2]? = some e2`, then `q < e2.key`!
    rw [hbr_val] at hbridge_eq
    cases hlast : (promo.filter fun p ↦ decide (p.1 ≤ q)).getLast? with
    | none => simp [hlast] at hbridge_eq
    | some pk =>
      rw [hlast, Option.map_some] at hbridge_eq
      injection hbridge_eq with hpk2
      have hpk_mem := List.mem_filter.mp (List.mem_of_getLast? hlast)
      have hpk_promo : (pk.1, k) ∈ promo := by simpa [hpk2] using hpk_mem.1
      obtain ⟨_, hk_odd, ek, hek_get', hek_key⟩ :=
        (mem_promoteOddAux_iff ch.toList 0 pk.1 k).mp hpk_promo
      simp only [Nat.sub_zero] at hek_get'
      have hek_get : ch[k]? = some ek := by rw [← Array.getElem?_toList]; exact hek_get'
      have hek_le : ek.key ≤ q := by
        rw [hek_key]; exact of_decide_eq_true hpk_mem.2
      have hch2_gt : ∀ e2, ch[k + 2]? = some e2 → q < e2.key := by
        intro e2 he2
        have hmem2 : (e2.key, k + 2) ∈ promo := by
          rw [mem_promoteOddAux_iff]
          exact ⟨Nat.zero_le _, by omega, e2, by simpa using he2, rfl⟩
        by_contra hle2
        have hm2 : (e2.key, k + 2) ∈ promo.filter fun p ↦ decide (p.1 ≤ q) :=
          List.mem_filter.mpr ⟨hmem2, decide_eq_true (le_of_not_gt hle2)⟩
        have hpw_f : (promo.filter fun p ↦ decide (p.1 ≤ q)).Pairwise (fun a b ↦ a.1 < b.1) :=
          (promoteOddAux_pairwise ch.toList 0 hpw_ch).filter _
        -- `pk` is the last element of a strictly increasing list, so every member has `.1 ≤ pk.1`!
        have hle_last : ∀ x ∈ promo.filter (fun p ↦ decide (p.1 ≤ q)), x.1 ≤ pk.1 := by
          have haux : ∀ (l : List (α × ℕ)), l.Pairwise (fun a b ↦ a.1 < b.1) →
              l.getLast? = some pk → ∀ x ∈ l, x.1 ≤ pk.1 := by
            intro l
            induction l with
            | nil => intro _ hl; simp at hl
            | cons a t iht =>
              intro hpwl hl x hx
              cases t with
              | nil =>
                simp only [List.getLast?_singleton, Option.some.injEq] at hl
                subst hl
                simp only [List.mem_singleton] at hx; subst hx; exact le_rfl
              | cons b t' =>
                rw [List.getLast?_cons_cons] at hl
                rw [List.pairwise_cons] at hpwl
                rcases List.mem_cons.mp hx with rfl | hxt
                · exact le_of_lt (hpwl.1 pk (List.mem_of_getLast? hl))
                · exact iht hpwl.2 hl x hxt
          exact haux _ hpw_f hlast
        have h2_le_k : e2.key ≤ ek.key := by rw [hek_key]; exact hle_last _ hm2
        have hk_lt_2 : ek.key < e2.key := pairwise_array_lt hpw_ch hek_get he2 (by omega)
        exact not_lt_of_ge h2_le_k hk_lt_2
      unfold stepChild
      dsimp only
      cases h1 : ch[k + 1]? with
      | none =>
        dsimp only
        exact ⟨ek, hek_get, hek_le, fun e' he' ↦ by rw [h1] at he'; cases he'⟩
      | some e1 =>
        dsimp only
        split_ifs with hle1
        · exact ⟨e1, h1, hle1, hch2_gt⟩
        · refine ⟨ek, hek_get, hek_le, fun e' he' ↦ ?_⟩
          rw [h1] at he'; injection he' with heq; subst heq
          exact lt_of_not_ge hle1

/-- Every valid `CascadedNode` has strictly increasing entry keys at its root. -/
private theorem CascadedNode.Valid.pairwise {α β : Type*} [LinearOrder α]
    {T : CatalogTree α β} {nd : CascadedNode α β} (hv : CascadedNode.Valid T nd) :
    nd.entries.toList.Pairwise fun a b ↦ a.key < b.key := by
  cases T <;> cases nd
  · exact hv.1
  · exact False.elim hv
  · exact False.elim hv
  · exact hv.1

/-- `1`-step exact propagation to the left child of a valid internal `CascadedNode`. -/
public theorem CascadedNode.stepLeft_spec {α β : Type*} [LinearOrder α]
    {orig : List (α × β)} {l r : CatalogTree α β}
    {es : Array (CascEntry α β)} {ndL ndR : CascadedNode α β}
    (hv : CascadedNode.Valid (.node orig l r) (.node es ndL ndR))
    {q : α} {pos : Option ℕ} (hpos : IsExactPredPos es q pos) :
    let res := CascadedNode.stepLeft es ndL.entries pos q
    IsExactPredPos ndL.entries q res.val ∧ res.steps = 1 := by
  obtain ⟨hpw, _, hcovL, _, hbr, hvL, _⟩ := hv
  exact ⟨stepChild_spec hpw hvL.pairwise hcovL CascEntry.leftBridge
    (fun e he ↦ (hbr e he).2.1) hpos, rfl⟩

/-- `1`-step exact propagation to the right child of a valid internal `CascadedNode`. -/
public theorem CascadedNode.stepRight_spec {α β : Type*} [LinearOrder α]
    {orig : List (α × β)} {l r : CatalogTree α β}
    {es : Array (CascEntry α β)} {ndL ndR : CascadedNode α β}
    (hv : CascadedNode.Valid (.node orig l r) (.node es ndL ndR))
    {q : α} {pos : Option ℕ} (hpos : IsExactPredPos es q pos) :
    let res := CascadedNode.stepRight es ndR.entries pos q
    IsExactPredPos ndR.entries q res.val ∧ res.steps = 1 := by
  obtain ⟨hpw, _, _, hcovR, hbr, _, hvR⟩ := hv
  exact ⟨stepChild_spec hpw hvR.pairwise hcovR CascEntry.rightBridge
    (fun e he ↦ (hbr e he).2.2) hpos, rfl⟩

/-- Key size, time, and validity induction for `CascadedNode.buildTimed`:
proves the exact fractional-cascading invariant `totalAugSize + rootAugSize ≤ 2 * totalOrigSize`
and linear build time! -/
public theorem CascadedNode.buildTimed_spec {α β : Type*} [LinearOrder α] :
    ∀ (T : CatalogTree α β), T.AllSorted →
      let r := CascadedNode.buildTimed T
      r.val.totalAugSize + r.val.entries.size ≤ 2 * T.totalOrigSize ∧
        r.steps + 2 * r.val.entries.size ≤
          2 * r.val.totalAugSize + 3 * T.totalOrigSize + 3 * T.numNodes ∧
        CascadedNode.Valid T r.val := by
  intro T
  induction T with
  | leaf orig =>
    intro hsort
    simp only [CascadedNode.buildTimed, CascadedNode.totalAugSize, CascadedNode.entries,
      CatalogTree.totalOrigSize, CatalogTree.numNodes, List.size_toArray, List.length_map]
    refine ⟨by omega, by omega, ?_⟩
    simp only [CascadedNode.Valid]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.pairwise_map]; exact hsort
    · intro k ⟨v, hv⟩
      exact ⟨⟨k, some (k, v), none, none⟩, List.mem_map.mpr ⟨(k, v), hv, rfl⟩, rfl⟩
    · intro e he
      rcases List.mem_map.mp he with ⟨p, hp, rfl⟩
      dsimp only
      have haux : ∀ (l : List (α × β)), l.Pairwise (fun a b ↦ a.1 < b.1) →
          p ∈ l → (l.filter fun x ↦ decide (x.1 ≤ p.1)).getLast? = some p := by
        intro l
        induction l with
        | nil => intro _ hm; simp at hm
        | cons a t iht =>
          intro hpwl hm
          rw [List.pairwise_cons] at hpwl
          rcases List.mem_cons.mp hm with heq | htl
          · subst heq
            have hnil : (t.filter fun x ↦ decide (x.1 ≤ p.1)) = [] := by
              rw [List.filter_eq_nil_iff]
              intro x hx; simp [not_le.mpr (hpwl.1 x hx)]
            simp [hnil]
          · have hlt : a.1 < p.1 := hpwl.1 p htl
            have hne : (t.filter fun x ↦ decide (x.1 ≤ p.1)) ≠ [] := by
              intro hnil
              have hf : p ∈ t.filter fun x ↦ decide (x.1 ≤ p.1) :=
                List.mem_filter.mpr ⟨htl, decide_eq_true le_rfl⟩
              rw [hnil] at hf; simp at hf
            simp [le_of_lt hlt, List.getLast?_cons_of_ne_nil hne, iht hpwl.2 htl]
      exact (haux orig hsort hp).symm
  | node orig l r ihl ihr =>
    rintro ⟨hsort, hsortL, hsortR⟩
    obtain ⟨hszL, hstL, hvL⟩ := ihl hsortL
    obtain ⟨hszR, hstR, hvR⟩ := ihr hsortR
    have hpwL : (CascadedNode.buildTimed l).val.entries.toList.Pairwise fun a b ↦ a.key < b.key :=
      hvL.pairwise
    have hpwR : (CascadedNode.buildTimed r).val.entries.toList.Pairwise fun a b ↦ a.key < b.key :=
      hvR.pairwise
    set ndL := (CascadedNode.buildTimed l).val
    set ndR := (CascadedNode.buildTimed r).val
    set pL := promoteOddAux 0 ndL.entries.toList
    set pR := promoteOddAux 0 ndR.entries.toList
    have hpL_len : pL.length = ndL.entries.size / 2 := by
      simpa [pL] using promoteOddAux_length ndL.entries.toList 0
    have hpR_len : pR.length = ndR.entries.size / 2 := by
      simpa [pR] using promoteOddAux_length ndR.entries.toList 0
    have hpL_pw : pL.Pairwise fun a b ↦ a.1 < b.1 := promoteOddAux_pairwise _ 0 hpwL
    have hpR_pw : pR.Pairwise fun a b ↦ a.1 < b.1 := promoteOddAux_pairwise _ 0 hpwR
    obtain ⟨hch_len, hch_st, hch_pw, hch_keys, hch_pred⟩ :=
      mergeTwo_spec pL pR none none hpL_pw hpR_pw
    set rCh := mergeTwo none none pL pR
    have horig_pw : (orig.map fun p ↦ (p.1, p)).Pairwise fun a b ↦ a.1 < b.1 := by
      rw [List.pairwise_map]; exact hsort
    have hch_map_pw : (rCh.val.map fun t ↦ (t.1, (t.2.1, t.2.2))).Pairwise fun a b ↦ a.1 < b.1 := by
      rw [List.pairwise_map]; exact hch_pw
    obtain ⟨hall_len, hall_st, hall_pw, hall_keys, hall_pred⟩ :=
      mergeTwo_spec (orig.map fun p ↦ (p.1, p)) (rCh.val.map fun t ↦ (t.1, (t.2.1, t.2.2)))
        none none horig_pw hch_map_pw
    set rAll := mergeTwo none none (orig.map fun p ↦ (p.1, p))
      (rCh.val.map fun t ↦ (t.1, (t.2.1, t.2.2)))
    have hroot_len :
        rAll.val.length ≤ orig.length + ndL.entries.size / 2 + ndR.entries.size / 2 := by
      simp only [List.length_map] at hall_len; omega
    have h2root : 2 * rAll.val.length ≤ 2 * orig.length + ndL.entries.size + ndR.entries.size := by
      omega
    -- Size and step bounds
    have hall_st' : rAll.steps ≤ orig.length + rCh.val.length + 1 := by
      simpa using hall_st
    set es : Array (CascEntry α β) :=
      (rAll.val.map fun t ↦ ⟨t.1, t.2.1, t.2.2.bind Prod.fst, t.2.2.bind Prod.snd⟩).toArray
    have hes_sz : es.size = rAll.val.length := by simp [es]
    change (es.size + ndL.totalAugSize + ndR.totalAugSize) + es.size ≤
        2 * (orig.length + l.totalOrigSize + r.totalOrigSize) ∧
      ((CascadedNode.buildTimed l).steps + (CascadedNode.buildTimed r).steps + rCh.steps +
        rAll.steps + ndL.entries.size + ndR.entries.size + orig.length + 1) + 2 * es.size ≤
        2 * (es.size + ndL.totalAugSize + ndR.totalAugSize) +
          3 * (orig.length + l.totalOrigSize + r.totalOrigSize) +
          3 * (1 + l.numNodes + r.numNodes) ∧
      CascadedNode.Valid (.node orig l r) (.node es ndL ndR)
    refine ⟨by omega, by omega, ?_⟩
    simp only [CascadedNode.Valid]
    refine ⟨?_, ?_, ?_, ?_, ?_, hvL, hvR⟩
    · change (rAll.val.map fun t ↦
          (⟨t.1, t.2.1, t.2.2.bind Prod.fst, t.2.2.bind Prod.snd⟩ : CascEntry α β)).Pairwise
        (fun a b ↦ a.key < b.key)
      rw [List.pairwise_map]; exact hall_pw
    · intro k ⟨v, hv⟩
      have hm := (hall_keys k).mp (Or.inl ⟨(k, v), List.mem_map.mpr ⟨(k, v), hv, rfl⟩⟩)
      rcases hm with ⟨u1, u2, hmem⟩
      exact ⟨⟨k, u1, u2.bind Prod.fst, u2.bind Prod.snd⟩,
        List.mem_map.mpr ⟨(k, u1, u2), hmem, rfl⟩, rfl⟩
    · intro k ⟨idx, hidx⟩
      obtain ⟨u1, u2, hch_m⟩ := (hch_keys k).mp (Or.inl ⟨idx, hidx⟩)
      obtain ⟨v1, v2, hall_m⟩ := (hall_keys k).mp
        (Or.inr ⟨(u1, u2), List.mem_map.mpr ⟨(k, u1, u2), hch_m, rfl⟩⟩)
      exact ⟨⟨k, v1, v2.bind Prod.fst, v2.bind Prod.snd⟩,
        List.mem_map.mpr ⟨(k, v1, v2), hall_m, rfl⟩, rfl⟩
    · intro k ⟨idx, hidx⟩
      obtain ⟨u1, u2, hch_m⟩ := (hch_keys k).mp (Or.inr ⟨idx, hidx⟩)
      obtain ⟨v1, v2, hall_m⟩ := (hall_keys k).mp
        (Or.inr ⟨(u1, u2), List.mem_map.mpr ⟨(k, u1, u2), hch_m, rfl⟩⟩)
      exact ⟨⟨k, v1, v2.bind Prod.fst, v2.bind Prod.snd⟩,
        List.mem_map.mpr ⟨(k, v1, v2), hall_m, rfl⟩, rfl⟩
    · intro e he
      rcases List.mem_map.mp he with ⟨⟨k, u1, u2⟩, hmem, rfl⟩
      obtain ⟨hu1, hu2⟩ := hall_pred k u1 u2 hmem
      simp only [Option.or_none] at hu1 hu2
      have hu1_eq : u1 = (orig.filter fun p ↦ decide (p.1 ≤ k)).getLast? := by
        rw [hu1]
        have hfilt : ((orig.map fun p ↦ (p.1, p)).filter fun x ↦ decide (x.1 ≤ k)) =
            (orig.filter fun p ↦ decide (p.1 ≤ k)).map fun p ↦ (p.1, p) := by
          rw [List.filter_map]; rfl
        rw [hfilt]
        cases hlast : (orig.filter fun p ↦ decide (p.1 ≤ k)).getLast? with
        | none =>
          have hnil := List.getLast?_eq_none_iff.mp hlast
          simp [hnil]
        | some p =>
          have hmap : (((orig.filter fun p ↦ decide (p.1 ≤ k)).map
              fun q ↦ (q.1, q)).getLast?) = some (p.1, p) := by
            rw [List.getLast?_map, hlast]; rfl
          rw [hmap]; rfl
      have hu2_eq : u2 = ((rCh.val.filter fun t ↦ decide (t.1 ≤ k)).getLast?.map
          fun t ↦ (t.2.1, t.2.2)) := by
        rw [hu2]
        have hfilt : ((rCh.val.map fun t ↦ (t.1, (t.2.1, t.2.2))).filter
            fun x ↦ decide (x.1 ≤ k)) =
            (rCh.val.filter fun t ↦ decide (t.1 ≤ k)).map fun t ↦ (t.1, (t.2.1, t.2.2)) := by
          rw [List.filter_map]; rfl
        rw [hfilt, List.getLast?_map, Option.map_map]
        rfl
      have hch_last_eq :
          u2.bind Prod.fst = (pL.filter fun p ↦ decide (p.1 ≤ k)).getLast?.map Prod.snd ∧
          u2.bind Prod.snd = (pR.filter fun p ↦ decide (p.1 ≤ k)).getLast?.map Prod.snd := by
        rw [hu2_eq]
        cases hlast : (rCh.val.filter fun t ↦ decide (t.1 ≤ k)).getLast? with
        | none =>
          have hnil := List.getLast?_eq_none_iff.mp hlast
          have hL_nil : (pL.filter fun p ↦ decide (p.1 ≤ k)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro p hp
            obtain ⟨b1, b2, hm_ch⟩ := (hch_keys p.1).mp (Or.inl ⟨p.2, hp⟩)
            simp only [decide_eq_true_eq]
            intro hle
            have hf : (p.1, b1, b2) ∈ rCh.val.filter fun t ↦ decide (t.1 ≤ k) :=
              List.mem_filter.mpr ⟨hm_ch, decide_eq_true hle⟩
            rw [hnil] at hf; simp at hf
          have hR_nil : (pR.filter fun p ↦ decide (p.1 ≤ k)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro p hp
            obtain ⟨b1, b2, hm_ch⟩ := (hch_keys p.1).mp (Or.inr ⟨p.2, hp⟩)
            simp only [decide_eq_true_eq]
            intro hle
            have hf : (p.1, b1, b2) ∈ rCh.val.filter fun t ↦ decide (t.1 ≤ k) :=
              List.mem_filter.mpr ⟨hm_ch, decide_eq_true hle⟩
            rw [hnil] at hf; simp at hf
          simp [hL_nil, hR_nil]
        | some t =>
          rcases t with ⟨k', bL, bR⟩
          have ht_mem := List.mem_filter.mp (List.mem_of_getLast? hlast)
          have hk'_le : k' ≤ k := of_decide_eq_true ht_mem.2
          obtain ⟨hbL, hbR⟩ := hch_pred k' bL bR ht_mem.1
          simp only [Option.or_none] at hbL hbR
          have hno_ch : ∀ x ∈ rCh.val, k' < x.1 → k < x.1 := by
            intro x hx hx_gt
            by_contra hxk
            have hxf : x ∈ rCh.val.filter fun z ↦ decide (z.1 ≤ k) :=
              List.mem_filter.mpr ⟨hx, decide_eq_true (le_of_not_gt hxk)⟩
            have hpw_f := hch_pw.filter (fun z ↦ decide (z.1 ≤ k))
            have hle_last : ∀ y ∈ rCh.val.filter (fun z ↦ decide (z.1 ≤ k)), y.1 ≤ k' := by
              have haux : ∀ (l : List (α × Option ℕ × Option ℕ)),
                  l.Pairwise (fun a b ↦ a.1 < b.1) →
                  l.getLast? = some (k', bL, bR) → ∀ y ∈ l, y.1 ≤ k' := by
                intro l
                induction l with
                | nil => intro _ hl; simp at hl
                | cons a tl ihtl =>
                  intro hpwl hl y hy
                  cases tl with
                  | nil =>
                    simp only [List.getLast?_singleton, Option.some.injEq] at hl
                    subst hl; simp only [List.mem_singleton] at hy; subst hy; exact le_rfl
                  | cons b tl' =>
                    rw [List.getLast?_cons_cons] at hl
                    rw [List.pairwise_cons] at hpwl
                    rcases List.mem_cons.mp hy with rfl | hyt
                    · exact le_of_lt (hpwl.1 (k', bL, bR) (List.mem_of_getLast? hl))
                    · exact ihtl hpwl.2 hl y hyt
              exact haux _ hpw_f hlast
            exact not_lt_of_ge (hle_last x hxf) hx_gt
          have hgapL : ∀ p ∈ pL, k' < p.1 → k < p.1 := by
            intro p hp hgt
            obtain ⟨c1, c2, hmc⟩ := (hch_keys p.1).mp (Or.inl ⟨p.2, hp⟩)
            exact hno_ch (p.1, c1, c2) hmc hgt
          have hgapR : ∀ p ∈ pR, k' < p.1 → k < p.1 := by
            intro p hp hgt
            obtain ⟨c1, c2, hmc⟩ := (hch_keys p.1).mp (Or.inr ⟨p.2, hp⟩)
            exact hno_ch (p.1, c1, c2) hmc hgt
          simp only [Option.map_some, Option.bind_some]
          rw [hbL, hbR, filter_le_eq_of_gap pL hk'_le hgapL, filter_le_eq_of_gap pR hk'_le hgapR]
          exact ⟨rfl, rfl⟩
      exact ⟨hu1_eq, hch_last_eq.1, hch_last_eq.2⟩

/-- Full specification of `CascadedTree.buildTimed`:
- `O(totalOrigSize)` total space (`ct.size ≤ 4 * T.totalOrigSize + 1`),
- `O(totalOrigSize + numNodes)` build time,
- `Valid T ct.root`,
- `locateRoot q` returns an exact predecessor position in `ct.root.entries` in
  `≤ Nat.clog 2 (T.totalOrigSize + 1) + 1` steps! -/
public theorem CascadedTree.buildTimed_spec {α β : Type*} [LinearOrder α]
    (T : CatalogTree α β) (hsort : T.AllSorted) :
    let r := CascadedTree.buildTimed T
    let ct := r.val
    ct.size ≤ 4 * T.totalOrigSize + 1 ∧
      ct.root.entries.size ≤ T.totalOrigSize ∧
      r.steps ≤ 16 * T.totalOrigSize + 3 * T.numNodes + 2 ∧
      CascadedNode.Valid T ct.root ∧
      ∀ q : α,
        let loc := ct.locateRoot q
        IsExactPredPos ct.root.entries q loc.val ∧
        loc.steps ≤ Nat.clog 2 (T.totalOrigSize + 1) + 1 := by
  dsimp only [CascadedTree.buildTimed]
  obtain ⟨hsz, hst, hv⟩ := CascadedNode.buildTimed_spec T hsort
  set nd := (CascadedNode.buildTimed T).val
  have hpw_root : nd.entries.toList.Pairwise fun a b ↦ a.key < b.key := hv.pairwise
  have hroot_le_tot : nd.entries.size ≤ nd.totalAugSize := by
    cases nd <;> simp [CascadedNode.entries, CascadedNode.totalAugSize]
    omega
  have hroot_le : nd.entries.size ≤ T.totalOrigSize := by omega
  have htot_le : nd.totalAugSize ≤ 2 * T.totalOrigSize := by omega
  set keys := nd.entries.toList.map CascEntry.key
  have hkeys_pw : keys.Pairwise (· < ·) := by
    rw [List.pairwise_map]; exact hpw_root
  set indexed := indexList 0 keys
  obtain ⟨hidx_len, hidx_pw, _, _⟩ := indexList_spec keys 0 hkeys_pw
  obtain ⟨hbst_list, hbst_sz, hbst_ht, hbst_st⟩ := BalancedBST.ofSortedList_spec indexed
  have hkeys_len : keys.length = nd.entries.size := by simp [keys]
  have hlen_idx : indexed.length = nd.entries.size := by rw [hidx_len, hkeys_len]
  refine ⟨by simp [CascadedTree.size]; omega, hroot_le, by omega, hv, ?_⟩
  intro q
  set bst := (BalancedBST.ofSortedList indexed).val
  have hpred_eq := BalancedBST.predSearch_eq_getLast q bst (by rw [hbst_list]; exact hidx_pw)
  rw [hbst_list] at hpred_eq
  have hpred_st := BalancedBST.predSearch_steps_le q bst
  have hht_le : bst.height ≤ Nat.clog 2 (T.totalOrigSize + 1) :=
    le_trans hbst_ht (Nat.clog_mono_right 2 (by omega))
  refine ⟨?_, by simp only [CascadedTree.locateRoot]; omega⟩
  -- Prove `IsExactPredPos nd.entries q ((bst.predSearch q).val.map Prod.snd)`!
  simp only [CascadedTree.locateRoot, hpred_eq]
  cases hlast : (indexed.filter fun p ↦ decide (p.1 ≤ q)).getLast? with
  | none =>
    have hnil := List.getLast?_eq_none_iff.mp hlast
    intro e he
    obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp he
    have hm_idx : (e.key, j) ∈ indexed := by
      rw [mem_indexList_iff]
      refine ⟨Nat.zero_le _, ?_⟩
      simp only [Nat.sub_zero, keys, List.getElem?_map, List.getElem?_eq_getElem hj_lt,
        Option.map_some, hj_eq]
    by_contra hle
    have hf : (e.key, j) ∈ indexed.filter fun p ↦ decide (p.1 ≤ q) :=
      List.mem_filter.mpr ⟨hm_idx, decide_eq_true (le_of_not_gt hle)⟩
    rw [hnil] at hf; simp at hf
  | some p =>
    rcases p with ⟨k, i⟩
    simp only [Option.map_some, IsExactPredPos]
    have hp_f := List.mem_filter.mp (List.mem_of_getLast? hlast)
    obtain ⟨_, hget_k⟩ := (mem_indexList_iff keys 0 k i).mp hp_f.1
    simp only [Nat.sub_zero, keys, List.getElem?_map] at hget_k
    cases he_get : nd.entries.toList[i]? with
    | none => simp [he_get] at hget_k
    | some e =>
      rw [he_get, Option.map_some] at hget_k
      injection hget_k with hek
      have he_arr : nd.entries[i]? = some e := by simpa using he_get
      have he_le : e.key ≤ q := hek ▸ of_decide_eq_true hp_f.2
      refine ⟨e, he_arr, he_le, fun e' he'_get ↦ ?_⟩
      have hm_next : (e'.key, i + 1) ∈ indexed := by
        rw [mem_indexList_iff]
        refine ⟨Nat.zero_le _, ?_⟩
        simp only [Nat.sub_zero, keys, List.getElem?_map]
        have : nd.entries.toList[i + 1]? = some e' := by simpa using he'_get
        rw [this]; rfl
      by_contra hle'
      have hf' : (e'.key, i + 1) ∈ indexed.filter fun p ↦ decide (p.1 ≤ q) :=
        List.mem_filter.mpr ⟨hm_next, decide_eq_true (le_of_not_gt hle')⟩
      have hpw_f := (indexList_spec keys 0 hkeys_pw).2.1.filter (fun z ↦ decide (z.1 ≤ q))
      have hle_last : ∀ y ∈ indexed.filter (fun z ↦ decide (z.1 ≤ q)), y.1 ≤ k := by
        have haux : ∀ (l : List (α × ℕ)), l.Pairwise (fun a b ↦ a.1 ≤ b.1) →
            l.getLast? = some (k, i) → ∀ y ∈ l, y.1 ≤ k := by
          intro l
          induction l with
          | nil => intro _ hl; simp at hl
          | cons a tl ihtl =>
            intro hpwl hl y hy
            cases tl with
            | nil =>
              simp only [List.getLast?_singleton, Option.some.injEq] at hl
              subst hl; simp only [List.mem_singleton] at hy; subst hy; exact le_rfl
            | cons b tl' =>
              rw [List.getLast?_cons_cons] at hl
              rw [List.pairwise_cons] at hpwl
              rcases List.mem_cons.mp hy with rfl | hyt
              · exact hpwl.1 (k, i) (List.mem_of_getLast? hl)
              · exact ihtl hpwl.2 hl y hyt
        exact haux _ hpw_f hlast
      have h1 : e'.key ≤ e.key := hek ▸ hle_last _ hf'
      have h2 : e.key < e'.key := pairwise_array_lt hpw_root he_arr he'_get (Nat.lt_succ_self i)
      exact not_lt_of_ge h1 h2

/-- Constructor for `CatalogTree.AllSorted` on a leaf. -/
public theorem CatalogTree.AllSorted.leaf {α β : Type*} [LinearOrder α]
    {c : List (α × β)} (h : c.Pairwise fun a b ↦ a.1 < b.1) :
    (CatalogTree.leaf c).AllSorted := h

/-- Constructor for `CatalogTree.AllSorted` on an internal node. -/
public theorem CatalogTree.AllSorted.node {α β : Type*} [LinearOrder α]
    {c : List (α × β)} {l r : CatalogTree α β}
    (hc : c.Pairwise fun a b ↦ a.1 < b.1) (hl : l.AllSorted) (hr : r.AllSorted) :
    (CatalogTree.node c l r).AllSorted := ⟨hc, hl, hr⟩

/-- Destructor for `CascadedNode.Valid` at a leaf, yielding exact `origPredAt` evaluation. -/
public theorem CascadedNode.Valid.elim_leaf {α β : Type*} [LinearOrder α]
    {orig : List (α × β)} {cn : CascadedNode α β} (hv : CascadedNode.Valid (.leaf orig) cn) :
    ∃ es, cn = .leaf es ∧
      ∀ q pos, IsExactPredPos es q pos →
        cn.origPredAt pos = (orig.filter fun p ↦ decide (p.1 ≤ q)).getLast? := by
  cases cn with
  | node _ _ _ => exact False.elim hv
  | leaf es =>
    obtain ⟨hpw, hcov, horig⟩ := hv
    exact ⟨es, rfl, fun q pos hpos ↦ CascadedNode.origPredAt_eq hpw hcov horig hpos⟩

/-- Destructor for `CascadedNode.Valid` at an internal node, yielding child validity, exact
`origPredAt` evaluation, and 1-step `stepLeft`/`stepRight` exactness. -/
public theorem CascadedNode.Valid.elim_node {α β : Type*} [LinearOrder α]
    {orig : List (α × β)} {l r : CatalogTree α β} {cn : CascadedNode α β}
    (hv : CascadedNode.Valid (.node orig l r) cn) :
    ∃ es cnL cnR, cn = .node es cnL cnR ∧
      CascadedNode.Valid l cnL ∧
      CascadedNode.Valid r cnR ∧
      (∀ q pos, IsExactPredPos es q pos →
        cn.origPredAt pos = (orig.filter fun p ↦ decide (p.1 ≤ q)).getLast?) ∧
      (∀ q pos, IsExactPredPos es q pos →
        IsExactPredPos cnL.entries q (CascadedNode.stepLeft es cnL.entries pos q).val) ∧
      (∀ q pos, IsExactPredPos es q pos →
        IsExactPredPos cnR.entries q (CascadedNode.stepRight es cnR.entries pos q).val) := by
  cases cn with
  | leaf _ => exact False.elim hv
  | node es cnL cnR =>
    have ⟨hpw, hcov, _, _, hbr, hvL, hvR⟩ := hv
    refine ⟨es, cnL, cnR, rfl, hvL, hvR, ?_, ?_, ?_⟩
    · intro q pos hpos
      exact CascadedNode.origPredAt_eq hpw hcov (fun e he ↦ (hbr e he).1) hpos
    · intro q pos hpos
      exact (CascadedNode.stepLeft_spec hv hpos).1
    · intro q pos hpos
      exact (CascadedNode.stepRight_spec hv hpos).1

end Papers.arxiv_2603_11898
