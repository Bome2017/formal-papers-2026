module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Bilò, Shiri Chechik, Keerti
   Choudhary, Sarel Cohen, Martin Schirneck, "Simpler and Improved Replacement Path Coverings",
   arXiv:2604.27966, https://arxiv.org/abs/2604.27966. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_27966.LowerBoundGraph

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5.1 Binary Inner-Tree Construction (`arXiv:2604.27966`, Section 5.1)

This module formalizes the binary inner-tree + sink digraph `G = T ∪ {v}` of Section 5.1
(`subsec:lower_construction`, `main.tex:1243-1432`) and proves that any `(L + 1, f)`-replacement
path covering for `G` has covering value at least `∑_{i=0}^{f-1} (L - 1).choose i`.

## Main definitions

* `Papers.arxiv_2604_27966.InnerTreeNode`: nodes of `T ∪ {v}` encoded by root-to-node `List Bool`
  paths (`false` = horizontal spine step, `true` = vertical descent to next inner tree).
* `Papers.arxiv_2604_27966.innerTreeDigraph`: positively weighted digraph `G = T ∪ {v}`.

## Main results

* `Papers.arxiv_2604_27966.innerTree_rpc_lower_bound`: Section 5.1 lower bound
  `∑ i ∈ Finset.range f, (L - 1).choose i ≤ C.coveringValue`.
-/

public section

namespace Papers.arxiv_2604_27966

/-! ### Construction 3: Section 5.1 Binary Inner-Tree Hierarchy (`subsec:lower_construction`) -/

/-- A node of the `f`-round binary inner-tree + sink graph `T ∪ {v}` of Section 5.1
(`subsec:lower_construction`, `main.tex:1243-1409`):
- `some xs` encodes the unique root-to-node path `xs : List Bool` of length `≤ L` with at most `f`
  vertical descents (`true` entries), where `false` is a horizontal spine edge `(y_i, y_{i-1})`
  and `true` is a vertical edge `(y_i, z_i)` entering the next inner tree (or a leaf);
- `none` is the shared sink vertex `v`. -/
abbrev InnerTreeNode (L f : ℕ) : Type :=
  Option { xs : List Bool // xs.length ≤ L ∧ xs.count true ≤ f }

/-- The binary inner-tree + sink digraph `G = T ∪ {v}` of Section 5.1
(`subsec:lower_construction`, `main.tex:1243-1409`) with strictly positive integer weights
preserving the exact lexicographic shortest-path order of the paper's zero-weight spine edges. -/
def innerTreeDigraph (L f : ℕ) : WeightedDigraph (InnerTreeNode L f) where
  graph := ⟨fun x y ↦ match x, y with
    | some ⟨xs, _⟩, some ⟨ys, _⟩ =>
      xs.count true < f ∧ xs.length < L ∧
      ((ys = xs ++ [false] ∧ xs.length + 1 < L) ∨ ys = xs ++ [true])
    | some ⟨xs, _⟩, none => xs.count true = f ∨ xs.length = L
    | none, _ => False⟩
  weight := fun x y ↦ match x, y with
    | some ⟨xs, _⟩, some ⟨ys, _⟩ =>
      if ys = xs ++ [false] then 1
      else 1 + ((L - xs.length) * (L + 3) ^ (f - xs.count true) : ℕ)
    | _, _ => 1
  weight_pos := by
    intro x y hxy
    cases x with
    | none => cases hxy
    | some u =>
      cases y with
      | none => norm_num
      | some v => dsimp only; split_ifs <;> positivity

private def treeWalkSet {L f : ℕ} {F : Set (InnerTreeNode L f × InnerTreeNode L f)} :
    ∀ {x : InnerTreeNode L f}, Walk ((innerTreeDigraph L f).deleteEdges F).graph x none →
      Finset (Fin L)
  | _, .nil => ∅
  | none, .cons h _ => False.elim h.1
  | some _, .cons (v := none) _ _ => ∅
  | some ⟨xs, _⟩, .cons (v := some ⟨ys, _⟩) h q' =>
    let dFin : Fin L := ⟨xs.length, h.1.2.1⟩
    if ys = xs ++ [false] then treeWalkSet q' else insert dFin (treeWalkSet q')

private theorem treeWalkSet_ge {L f : ℕ} {F : Set (InnerTreeNode L f × InnerTreeNode L f)} :
    ∀ {x : InnerTreeNode L f} (q : Walk ((innerTreeDigraph L f).deleteEdges F).graph x none)
      {xs : List Bool} {hx : _}, x = some ⟨xs, hx⟩ →
      ∀ y ∈ treeWalkSet q, xs.length ≤ y.val
  | _, .nil, _, _, h => by cases h
  | none, .cons h _, _, _, _ => False.elim h.1
  | some _, .cons (v := none) _ _, _, _, _ => by simp [treeWalkSet]
  | some ⟨xs, hx⟩, .cons (v := some ⟨ys, hy⟩) h q', _, _, heq => by
    cases Option.some.inj heq
    intro y hyT
    simp only [treeWalkSet] at hyT
    have hlen : ys.length = xs.length + 1 := by
      rcases h.1.2.2 with ⟨rfl, _⟩ | rfl <;> simp
    split_ifs at hyT
    · have := treeWalkSet_ge q' rfl y hyT; omega
    · rcases Finset.mem_insert.mp hyT with rfl | hy'
      · exact le_rfl
      · have := treeWalkSet_ge q' rfl y hy'; omega

private theorem treeWalkSet_card {L f : ℕ} {F : Set (InnerTreeNode L f × InnerTreeNode L f)} :
    ∀ {x : InnerTreeNode L f} (q : Walk ((innerTreeDigraph L f).deleteEdges F).graph x none)
      {xs : List Bool} {hx : _}, x = some ⟨xs, hx⟩ →
      xs.count true + (treeWalkSet q).card ≤ f
  | _, .nil, _, _, h => by cases h
  | none, .cons h _, _, _, _ => False.elim h.1
  | some ⟨xs, hx⟩, .cons (v := none) _ _, _, _, heq => by
    cases Option.some.inj heq; simp [treeWalkSet, hx.2]
  | some ⟨xs, hx⟩, .cons (v := some ⟨ys, hy⟩) h q', _, _, heq => by
    cases Option.some.inj heq
    have ih := treeWalkSet_card q' rfl
    simp only [treeWalkSet]
    split_ifs with hfalse
    · subst hfalse
      have hc : ([false] : List Bool).count true = 0 := rfl
      rw [List.count_append, hc, add_zero] at ih
      exact ih
    · have htrue : ys = xs ++ [true] := h.1.2.2.resolve_left (fun hc ↦ hfalse hc.1)
      subst htrue
      have hnot : (⟨xs.length, h.1.2.1⟩ : Fin L) ∉ treeWalkSet q' := fun hm ↦ by
        have := treeWalkSet_ge q' rfl _ hm; simp at this
      rw [Finset.card_insert_of_notMem hnot]
      have hc : ([true] : List Bool).count true = 1 := rfl
      rw [List.count_append, hc] at ih
      omega

private theorem treeWalkSet_weight_ge {L f : ℕ} {F : Set (InnerTreeNode L f × InnerTreeNode L f)} :
    ∀ {x : InnerTreeNode L f} (q : Walk ((innerTreeDigraph L f).deleteEdges F).graph x none)
      {xs : List Bool} {hx : _}, x = some ⟨xs, hx⟩ →
      (1 : ℝ) + ∑ y ∈ treeWalkSet q,
          (((L - y.val) * (L + 3) ^
            (f - (xs.count true + gridLayer (treeWalkSet q) y.val)) : ℕ) : ℝ)
        ≤ q.weight ((innerTreeDigraph L f).deleteEdges F)
  | _, .nil, _, _, h => by cases h
  | none, .cons h _, _, _, _ => False.elim h.1
  | some ⟨xs, hx⟩, .cons (v := none) h q', _, _, heq => by
    cases Option.some.inj heq
    cases q' with
    | nil =>
      have ht : treeWalkSet (Walk.cons h Walk.nil) = ∅ := by simp [treeWalkSet]
      rw [ht, Finset.sum_empty, add_zero, Walk.weight_cons, Walk.weight_nil,
        WeightedDigraph.deleteEdges_weight]
      simp [innerTreeDigraph]
    | cons h₂ _ => exact False.elim h₂.1
  | some ⟨xs, hx⟩, .cons (v := some ⟨ys, hy⟩) h q', _, _, heq => by
    cases Option.some.inj heq
    have ih := treeWalkSet_weight_ge q' rfl
    rw [Walk.weight_cons, WeightedDigraph.deleteEdges_weight]
    simp only [treeWalkSet]
    by_cases hfalse : ys = xs ++ [false]
    · rw [ite_eq_left hfalse]
      have hw : (innerTreeDigraph L f).weight (some ⟨xs, hx⟩) (some ⟨ys, hy⟩) = 1 := by
        simp only [innerTreeDigraph, ite_eq_left hfalse]
      rw [hw]
      subst hfalse
      have hc : ([false] : List Bool).count true = 0 := rfl
      rw [List.count_append, hc, add_zero] at ih
      linarith
    · rw [ite_eq_right hfalse]
      have hw : (innerTreeDigraph L f).weight (some ⟨xs, hx⟩) (some ⟨ys, hy⟩) =
          1 + (((L - xs.length) * (L + 3) ^ (f - xs.count true) : ℕ) : ℝ) := by
        simp only [innerTreeDigraph, ite_eq_right hfalse]
      rw [hw]
      have htrue : ys = xs ++ [true] := h.1.2.2.resolve_left (fun hc ↦ hfalse hc.1)
      subst htrue
      let dFin : Fin L := ⟨xs.length, h.1.2.1⟩
      have hd_not : dFin ∉ treeWalkSet q' := fun hm ↦ by
        have := treeWalkSet_ge q' rfl dFin hm
        simp only [dFin, List.length_append, List.length_singleton] at this; omega
      have hgl_d : gridLayer (insert dFin (treeWalkSet q')) dFin.val = 0 := by
        refine gridLayer_eq_zero _ _ fun z hz ↦ ?_
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact le_rfl
        · have := treeWalkSet_ge q' rfl z hz'
          simp only [List.length_append, List.length_singleton] at this
          dsimp only [dFin]; omega
      have hgl_gt : ∀ y ∈ treeWalkSet q',
          gridLayer (insert dFin (treeWalkSet q')) y.val =
            gridLayer (treeWalkSet q') y.val + 1 := by
        intro y hy
        have hyd : dFin.val < y.val := by
          have := treeWalkSet_ge q' rfl y hy
          simp only [List.length_append, List.length_singleton] at this
          dsimp only [dFin]; omega
        exact gridLayer_insert_of_lt (treeWalkSet q') hd_not hyd
      rw [Finset.sum_insert hd_not, hgl_d, add_zero]
      have hsum_eq : ∑ y ∈ treeWalkSet q',
          (((L - y.val) * (L + 3) ^
            (f - ((xs ++ [true]).count true + gridLayer (treeWalkSet q') y.val)) : ℕ) : ℝ) =
          ∑ y ∈ treeWalkSet q',
          (((L - y.val) * (L + 3) ^
            (f - (xs.count true + gridLayer (insert dFin (treeWalkSet q')) y.val)) : ℕ) : ℝ) := by
        refine Finset.sum_congr rfl (fun y hy ↦ ?_)
        have hc : ([true] : List Bool).count true = 1 := rfl
        rw [hgl_gt y hy, List.count_append, hc]
        congr 4; omega
      rw [hsum_eq] at ih
      simp only [dFin]; linarith

private theorem treeWalkSet_edges_eq {L f : ℕ}
    {F : Set (InnerTreeNode L f × InnerTreeNode L f)} :
    ∀ {x : InnerTreeNode L f}
      (q₁ q₂ : Walk ((innerTreeDigraph L f).deleteEdges F).graph x none),
      treeWalkSet q₁ = treeWalkSet q₂ → q₁.edges = q₂.edges
  | _, .nil, .nil, _ => rfl
  | none, .cons h _, _, _ => False.elim h.1
  | none, .nil, .cons h _, _ => False.elim h.1
  | some _, .cons (v := none) _ q₁', .cons (v := none) _ q₂', _ => by
    cases q₁' with
    | nil =>
      cases q₂' with
      | nil => rfl
      | cons h₃ _ => exact False.elim h₃.1
    | cons h₃ _ => exact False.elim h₃.1
  | some _, .cons (v := none) h₁ _, .cons (v := some _) h₂ _, _ => by
    rcases h₁.1 with h1 | h1 <;> have := h₂.1.1 <;> have := h₂.1.2.1 <;> omega
  | some _, .cons (v := some _) h₁ _, .cons (v := none) h₂ _, _ => by
    rcases h₂.1 with h2 | h2 <;> have := h₁.1.1 <;> have := h₁.1.2.1 <;> omega
  | some ⟨xs, hx⟩, .cons (v := some ⟨y₁, hy₁⟩) h₁ q₁',
      .cons (v := some ⟨y₂, hy₂⟩) h₂ q₂', hset => by
    let dFin : Fin L := ⟨xs.length, h₁.1.2.1⟩
    have hlen1 : y₁.length = xs.length + 1 := by
      rcases h₁.1.2.2 with ⟨rfl, _⟩ | rfl <;> simp
    have hlen2 : y₂.length = xs.length + 1 := by
      rcases h₂.1.2.2 with ⟨rfl, _⟩ | rfl <;> simp
    have hnot1 : dFin ∉ treeWalkSet q₁' := fun hm ↦ by
      have := treeWalkSet_ge q₁' rfl dFin hm; simp only [dFin] at this; omega
    have hnot2 : dFin ∉ treeWalkSet q₂' := fun hm ↦ by
      have := treeWalkSet_ge q₂' rfl dFin hm; simp only [dFin] at this; omega
    simp only [treeWalkSet] at hset
    have hiff : y₁ = xs ++ [false] ↔ y₂ = xs ++ [false] := by
      have hmem : dFin ∈ (if y₁ = xs ++ [false] then treeWalkSet q₁'
            else insert dFin (treeWalkSet q₁')) ↔
          dFin ∈ (if y₂ = xs ++ [false] then treeWalkSet q₂'
            else insert dFin (treeWalkSet q₂')) := by
        rw [hset]
      by_cases c1 : y₁ = xs ++ [false] <;> by_cases c2 : y₂ = xs ++ [false]
      · exact iff_of_true c1 c2
      · rw [ite_eq_left c1, ite_eq_right c2] at hmem
        exact absurd (hmem.mpr (Finset.mem_insert_self _ _)) hnot1
      · rw [ite_eq_right c1, ite_eq_left c2] at hmem
        exact absurd (hmem.mp (Finset.mem_insert_self _ _)) hnot2
      · exact iff_of_false c1 c2
    have hy_eq : y₁ = y₂ := by
      by_cases c1 : y₁ = xs ++ [false]
      · rw [c1, (hiff.mp c1).symm]
      · have c2 : y₂ ≠ xs ++ [false] := fun hh ↦ c1 (hiff.mpr hh)
        rw [h₁.1.2.2.resolve_left (fun hc ↦ c1 hc.1), h₂.1.2.2.resolve_left (fun hc ↦ c2 hc.1)]
    subst hy_eq
    have hset' : treeWalkSet q₁' = treeWalkSet q₂' := by
      by_cases c1 : y₁ = xs ++ [false]
      · rw [ite_eq_left c1, ite_eq_left c1] at hset; exact hset
      · rw [ite_eq_right c1, ite_eq_right c1] at hset
        ext y
        by_cases hy : y = dFin
        · subst hy; exact iff_of_false hnot1 hnot2
        · have := Finset.ext_iff.mp hset y
          simpa [dFin, Finset.mem_insert, hy] using this
    simp only [Walk.edges_cons, treeWalkSet_edges_eq q₁' q₂' hset']

/-! ### Auxiliary Encoding of Fault Sets and Tree Prefixes -/

private def embedS {L : ℕ} (hL : 1 ≤ L) (S : Finset (Fin (L - 1))) : Finset (Fin L) :=
  insert ⟨L - 1, by omega⟩ (S.image (fun x ↦ ⟨x.val, by omega⟩))

private def prefixOf {L : ℕ} (S : Finset (Fin (L - 1))) (d : ℕ) : List Bool :=
  (List.range d).map (fun i ↦
    if hi : i < L - 1 then decide (⟨i, hi⟩ ∈ S) else decide (i = L - 1))

private theorem prefixOf_length {L : ℕ} (S : Finset (Fin (L - 1))) (d : ℕ) :
    (prefixOf S d).length = d := by
  simp [prefixOf]

private theorem mem_embedS_iff {L : ℕ} (hL : 1 ≤ L) (S : Finset (Fin (L - 1)))
    (d : ℕ) (hd : d < L) :
    (⟨d, hd⟩ : Fin L) ∈ embedS hL S ↔
      (if hd1 : d < L - 1 then decide (⟨d, hd1⟩ ∈ S) else decide (d = L - 1)) = true := by
  simp only [embedS, Finset.mem_insert, Finset.mem_image]
  by_cases hd1 : d < L - 1
  · rw [dite_eq_left hd1, decide_eq_true_eq]
    constructor
    · rintro (h1 | ⟨x, hxS, hx⟩)
      · have := congrArg Fin.val h1; dsimp only at this; omega
      · convert hxS using 1; exact Fin.ext (congrArg Fin.val hx).symm
    · intro hm; exact Or.inr ⟨⟨d, hd1⟩, hm, rfl⟩
  · rw [dite_eq_right hd1, decide_eq_true_eq]
    constructor
    · rintro (h1 | ⟨x, _, hx⟩)
      · exact congrArg Fin.val h1
      · have := congrArg Fin.val hx; dsimp only at this; have := x.isLt; omega
    · intro hdeq; exact Or.inl (Fin.ext hdeq)

private theorem prefixOf_count_true {L : ℕ} (hL : 1 ≤ L) (S : Finset (Fin (L - 1))) :
    ∀ d, d ≤ L → (prefixOf S d).count true = gridLayer (embedS hL S) d
  | 0, _ => by simp [prefixOf, gridLayer_zero]
  | d + 1, hd => by
    have ih := prefixOf_count_true hL S d (by omega)
    simp only [prefixOf, List.range_succ, List.map_append, List.count_append, List.map_cons,
      List.map_nil] at ih ⊢
    rw [ih, gridLayer_succ (embedS hL S) ⟨d, by omega⟩]
    have hmem := mem_embedS_iff hL S d (by omega)
    by_cases hm : (⟨d, by omega⟩ : Fin L) ∈ embedS hL S
    · have htr := hmem.mp hm
      rw [htr, ite_eq_left hm]
      rfl
    · have hfl : (if hd1 : d < L - 1 then decide (⟨d, hd1⟩ ∈ S)
          else decide (d = L - 1)) = false :=
        Bool.eq_false_iff.mpr (fun ht ↦ hm (hmem.mpr ht))
      rw [hfl, ite_eq_right hm]
      rfl

private theorem prefixOf_succ {L : ℕ} (hL : 1 ≤ L) (S : Finset (Fin (L - 1)))
    (d : ℕ) (hd : d < L) :
    prefixOf S (d + 1) = prefixOf S d ++ [decide ((⟨d, hd⟩ : Fin L) ∈ embedS hL S)] := by
  simp only [prefixOf, List.range_succ, List.map_append, List.map_cons, List.map_nil]
  congr 2
  have hmem := mem_embedS_iff hL S d hd
  by_cases hm : (⟨d, hd⟩ : Fin L) ∈ embedS hL S
  · rw [hmem.mp hm, decide_eq_true hm]
  · rw [decide_eq_false hm]
    exact Bool.eq_false_iff.mpr (fun ht ↦ hm (hmem.mpr ht))

private theorem card_embedS {L : ℕ} (hL : 1 ≤ L) (S : Finset (Fin (L - 1))) :
    (embedS hL S).card = S.card + 1 := by
  have hnot : (⟨L - 1, by omega⟩ : Fin L) ∉ S.image (fun x ↦ ⟨x.val, by omega⟩) := by
    simp only [Finset.mem_image]
    rintro ⟨x, _, hx⟩
    have := congrArg Fin.val hx; dsimp only at this; have := x.isLt; omega
  rw [embedS, Finset.card_insert_of_notMem hnot,
    Finset.card_image_of_injective (f := fun x : Fin (L - 1) ↦ (⟨x.val, by omega⟩ : Fin L))
      S (fun a b hab ↦ Fin.ext (congrArg (Fin.val : Fin L → ℕ) hab))]

private def mkTreeNode {L f : ℕ} (hL : 1 ≤ L) (hf : 1 ≤ f) (S : Finset (Fin (L - 1)))
    (hS : S.card ≤ min (f - 1) (L - 1)) (d : ℕ) (hd : d ≤ L) : InnerTreeNode L f :=
  some ⟨prefixOf S d, ⟨by rw [prefixOf_length]; exact hd, by
    rw [prefixOf_count_true hL S d hd]
    have h1 := gridLayer_le_card (embedS hL S) d
    have h2 := card_embedS hL S
    omega⟩⟩

private def treeFaultEdge {L f : ℕ} (hL : 1 ≤ L) (hf : 1 ≤ f) (S : Finset (Fin (L - 1)))
    (hS : S.card ≤ min (f - 1) (L - 1)) (x : Fin (L - 1)) :
    InnerTreeNode L f × InnerTreeNode L f :=
  (mkTreeNode hL hf S hS x.val (by omega),
   some ⟨prefixOf S x.val ++ [false], ⟨by simp [prefixOf_length]; omega, by
     have hc : ([false] : List Bool).count true = 0 := rfl
     rw [List.count_append, hc, add_zero, prefixOf_count_true hL S x.val (by omega)]
     have h1 := gridLayer_le_card (embedS hL S) x.val
     have h2 := card_embedS hL S
     omega⟩⟩)

private theorem treeWalkSet_avoid {L f : ℕ} (hL : 1 ≤ L) (hf : 1 ≤ f)
    (S : Finset (Fin (L - 1))) (hS : S.card ≤ min (f - 1) (L - 1)) :
    ∀ {x : InnerTreeNode L f}
      (q : Walk ((innerTreeDigraph L f).deleteEdges
        ((S.image (treeFaultEdge hL hf S hS) : Finset _) : Set _)).graph x none)
      (d : ℕ) (hd : d ≤ L), x = mkTreeNode hL hf S hS d hd →
      ∀ y ∈ embedS hL S, d ≤ y.val →
      (∀ z : Fin L, d ≤ z.val → z.val < y.val → (z ∈ treeWalkSet q ↔ z ∈ embedS hL S)) →
      y ∈ treeWalkSet q
  | _, .nil, _, _, hx => by cases hx
  | none, .cons h1 _, _, _, _ => False.elim h1.1
  | some ⟨xs, hxs⟩, .cons (v := none) h1 _, d, hd, hu => by
    intro y hyE hyge _
    have hxs_eq : xs = prefixOf S d := congrArg Subtype.val (Option.some.inj hu)
    subst hxs_eq
    have hd_lt : d < L := lt_of_le_of_lt hyge y.isLt
    rcases h1.1 with hcnt | hlen
    · rw [prefixOf_count_true hL S d hd] at hcnt
      have hlt_card : gridLayer (embedS hL S) d < (embedS hL S).card :=
        gridLayer_lt_card (embedS hL S) hyE hyge
      have h2 := card_embedS hL S
      omega
    · rw [prefixOf_length] at hlen; omega
  | some ⟨xs, hxs⟩, .cons (v := some ⟨ys, hys⟩) h1 q', d, hd, hu => by
    intro y hyE hyge hagree
    have hxs_eq : xs = prefixOf S d := congrArg Subtype.val (Option.some.inj hu)
    subst hxs_eq
    have hd_lt : d < L := by have := h1.1.2.1; rwa [prefixOf_length] at this
    let dFin : Fin L := ⟨d, hd_lt⟩
    have hlen_ys : ys.length = d + 1 := by
      rcases h1.1.2.2 with ⟨rfl, _⟩ | rfl <;> simp [prefixOf_length]
    have hd_not : dFin ∉ treeWalkSet q' := fun hm ↦ by
      have := treeWalkSet_ge q' rfl dFin hm; simp only [dFin] at this; omega
    simp only [treeWalkSet, prefixOf_length] at hagree ⊢
    by_cases hfalse : ys = prefixOf S d ++ [false]
    · rw [ite_eq_left hfalse]
      have hagree' : ∀ z : Fin L, d ≤ z.val → z.val < y.val →
          (z ∈ treeWalkSet q' ↔ z ∈ embedS hL S) := fun z hz1 hz2 ↦ by
        have h := hagree z hz1 hz2; rwa [ite_eq_left hfalse] at h
      by_cases hyd : y = dFin
      · subst hyd
        exfalso
        have hd1 : d < L - 1 := by
          have := (h1.1.2.2.resolve_right (by
            rw [hfalse]; intro hh; have := List.append_cancel_left hh; cases this)).2
          rw [prefixOf_length] at this; omega
        have hdS : (⟨d, hd1⟩ : Fin (L - 1)) ∈ S := by
          simp only [embedS, Finset.mem_insert, Finset.mem_image, dFin] at hyE
          rcases hyE with h1' | ⟨w, hwS, hw⟩
          · have := congrArg Fin.val h1'; dsimp only at this; omega
          · convert hwS using 1; exact Fin.ext (congrArg Fin.val hw).symm
        apply h1.2
        simp only [Finset.mem_coe, Finset.mem_image]
        refine ⟨⟨d, hd1⟩, hdS, Prod.ext rfl ?_⟩
        exact congrArg Option.some (Subtype.ext hfalse.symm)
      · have hy_gt : d + 1 ≤ y.val := by
          have hnev : y.val ≠ d := fun hh ↦ hyd (Fin.ext hh)
          omega
        have hd_notE : dFin ∉ embedS hL S := fun hm ↦
          hd_not ((hagree' dFin le_rfl (by dsimp only [dFin]; omega)).mpr hm)
        have hys_eq : (some ⟨ys, hys⟩ : InnerTreeNode L f) =
            mkTreeNode hL hf S hS (d + 1) (by omega) := by
          apply congrArg Option.some; apply Subtype.ext; dsimp only
          rw [hfalse, prefixOf_succ hL S d hd_lt, decide_eq_false hd_notE]
        exact treeWalkSet_avoid hL hf S hS q' (d + 1) (by omega) hys_eq y hyE hy_gt
          (fun z hz1 hz2 ↦ hagree' z (by omega) hz2)
    · rw [ite_eq_right hfalse]
      have hagree_ins : ∀ z : Fin L, d ≤ z.val → z.val < y.val →
          (z ∈ insert dFin (treeWalkSet q') ↔ z ∈ embedS hL S) := fun z hz1 hz2 ↦ by
        have h := hagree z hz1 hz2; rwa [ite_eq_right hfalse] at h
      by_cases hyd : y = dFin
      · rw [hyd]; exact Finset.mem_insert_self _ _
      · have hy_gt : d + 1 ≤ y.val := by
          have hnev : y.val ≠ d := fun hh ↦ hyd (Fin.ext hh)
          omega
        have hd_inE : dFin ∈ embedS hL S :=
          (hagree_ins dFin le_rfl (by dsimp only [dFin]; omega)).mp (Finset.mem_insert_self _ _)
        have htrue : ys = prefixOf S d ++ [true] :=
          h1.1.2.2.resolve_left (fun hc ↦ hfalse hc.1)
        have hys_eq : (some ⟨ys, hys⟩ : InnerTreeNode L f) =
            mkTreeNode hL hf S hS (d + 1) (by omega) := by
          apply congrArg Option.some; apply Subtype.ext; dsimp only
          rw [htrue, prefixOf_succ hL S d hd_lt, decide_eq_true hd_inE]
        have hagree' : ∀ z : Fin L, d + 1 ≤ z.val → z.val < y.val →
            (z ∈ treeWalkSet q' ↔ z ∈ embedS hL S) := by
          intro z hz1 hz2
          have hz_ne : z ≠ dFin := fun hh ↦ by
            have := congrArg Fin.val hh; dsimp only [dFin] at this; omega
          simpa [Finset.mem_insert, hz_ne] using hagree_ins z (by omega) hz2
        exact Finset.mem_insert_of_mem
          (treeWalkSet_avoid hL hf S hS q' (d + 1) (by omega) hys_eq y hyE hy_gt hagree')

private theorem treePath_aux {L f : ℕ} (hL : 1 ≤ L) (hf : 1 ≤ f)
    (S : Finset (Fin (L - 1))) (hS : S.card ≤ min (f - 1) (L - 1)) :
    ∀ (k : ℕ) (hk : k ≤ L),
      ∃ p : Walk ((innerTreeDigraph L f).deleteEdges
          ((S.image (treeFaultEdge hL hf S hS) : Finset _) : Set _)).graph
          (mkTreeNode hL hf S hS (L - k) (by omega)) none,
        p.length = k + 1 ∧
        p.weight ((innerTreeDigraph L f).deleteEdges
          ((S.image (treeFaultEdge hL hf S hS) : Finset _) : Set _)) =
          (k + 1 : ℝ) + ∑ y ∈ (embedS hL S).filter (fun y ↦ L - k ≤ y.val),
            (((L - y.val) * (L + 3) ^ (f - gridLayer (embedS hL S) y.val) : ℕ) : ℝ) ∧
        (∀ x : Fin (L - 1), L - k ≤ x.val → x ∉ S → treeFaultEdge hL hf S hS x ∈ p.edges)
  | 0, _ => by
    have hadj : ((innerTreeDigraph L f).deleteEdges
        ((S.image (treeFaultEdge hL hf S hS) : Finset _) : Set _)).graph.Adj
        (mkTreeNode hL hf S hS (L - 0) le_rfl) none := by
      refine ⟨Or.inr (by simp [prefixOf_length]), ?_⟩
      simp only [Finset.mem_coe, Finset.mem_image]
      rintro ⟨x, _, hx⟩; have h2 := congrArg Prod.snd hx; cases h2
    have hemp : (embedS hL S).filter (fun y ↦ L - 0 ≤ y.val) = ∅ := by
      ext y; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]; have := y.isLt; omega
    refine ⟨.cons hadj .nil, rfl, ?_, fun x hx _ ↦ by have := x.isLt; omega⟩
    rw [Walk.weight_cons, Walk.weight_nil, WeightedDigraph.deleteEdges_weight, hemp,
      Finset.sum_empty, add_zero]
    simp [innerTreeDigraph]
  | k + 1, hk => by
    obtain ⟨p, hlen, hwt, hhor⟩ := treePath_aux hL hf S hS k (by omega)
    let d := L - (k + 1)
    have hd_lt : d < L := by omega
    have hd_succ : d + 1 = L - k := by omega
    let dFin : Fin L := ⟨d, hd_lt⟩
    have hcnt_lt : (prefixOf S d).count true < f := by
      rw [prefixOf_count_true hL S d (by omega)]
      have hlt_card : gridLayer (embedS hL S) d < (embedS hL S).card :=
        gridLayer_lt_card (embedS hL S) (y := ⟨L - 1, by omega⟩)
          (Finset.mem_insert_self _ _) (by dsimp only; omega)
      have h2 := card_embedS hL S
      omega
    have hps : prefixOf S (L - k) = prefixOf S d ++ [decide (dFin ∈ embedS hL S)] := by
      rw [← hd_succ]; exact prefixOf_succ hL S d hd_lt
    by_cases hdE : dFin ∈ embedS hL S
    · have hps_t : prefixOf S (L - k) = prefixOf S d ++ [true] := by
        simpa [decide_eq_true hdE] using hps
      have hne_f : prefixOf S (L - k) ≠ prefixOf S d ++ [false] := by
        rw [hps_t]; intro h; have := List.append_cancel_left h; cases this
      have hadj : ((innerTreeDigraph L f).deleteEdges
          ((S.image (treeFaultEdge hL hf S hS) : Finset _) : Set _)).graph.Adj
          (mkTreeNode hL hf S hS d (by omega)) (mkTreeNode hL hf S hS (L - k) (by omega)) := by
        refine ⟨⟨hcnt_lt, by rw [prefixOf_length]; exact hd_lt, Or.inr hps_t⟩, ?_⟩
        simp only [Finset.mem_coe, Finset.mem_image]
        rintro ⟨x, _, hx⟩
        have h1 := congrArg Subtype.val (Option.some.inj (congrArg Prod.fst hx))
        have h2 := congrArg Subtype.val (Option.some.inj (congrArg Prod.snd hx))
        dsimp only at h1 h2
        exact hne_f (h2.symm.trans (by rw [h1]))
      have hfilt : (embedS hL S).filter (fun y ↦ d ≤ y.val) =
          insert dFin ((embedS hL S).filter (fun y ↦ L - k ≤ y.val)) := by
        ext y; simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · intro ⟨hyE, hyge⟩
          by_cases hyeq : y = dFin
          · left; exact hyeq
          · right; have hnev : y.val ≠ d := fun hh ↦ hyeq (Fin.ext hh)
            exact ⟨hyE, by omega⟩
        · rintro (rfl | ⟨hyE, hyge⟩)
          · exact ⟨hdE, le_rfl⟩
          · exact ⟨hyE, by omega⟩
      have hd_not : dFin ∉ (embedS hL S).filter (fun y ↦ L - k ≤ y.val) := by
        simp only [Finset.mem_filter, dFin]; omega
      refine ⟨.cons hadj p, by simp [hlen], ?_, ?_⟩
      · rw [Walk.weight_cons, WeightedDigraph.deleteEdges_weight, hwt, hfilt,
          Finset.sum_insert hd_not]
        have hw : (innerTreeDigraph L f).weight (mkTreeNode hL hf S hS d (by omega))
            (mkTreeNode hL hf S hS (L - k) (by omega)) =
            1 + (((L - d) * (L + 3) ^ (f - gridLayer (embedS hL S) d) : ℕ) : ℝ) := by
          simp only [innerTreeDigraph, mkTreeNode, ite_eq_right hne_f, prefixOf_length,
            prefixOf_count_true hL S d (by omega)]
        rw [hw]; simp only [dFin]; push_cast; ring
      · intro x hx hxnot
        have hne : x.val ≠ d := by
          intro hxd
          apply hxnot
          simp only [embedS, Finset.mem_insert, Finset.mem_image, dFin] at hdE
          rcases hdE with h1 | ⟨y, hyS, hy⟩
          · have := congrArg Fin.val h1; dsimp only at this; have := x.isLt; omega
          · have := congrArg Fin.val hy; dsimp only at this
            have : x = y := Fin.ext (by omega)
            rwa [this]
        exact List.mem_cons_of_mem _ (hhor x (by omega) hxnot)
    · have hd1 : d < L - 1 := by
        by_contra hge
        apply hdE
        have : dFin = ⟨L - 1, by omega⟩ := Fin.ext (by dsimp only [dFin]; omega)
        rw [this]; exact Finset.mem_insert_self _ _
      have hps_f : prefixOf S (L - k) = prefixOf S d ++ [false] := by
        simpa [decide_eq_false hdE] using hps
      have hd_notS : (⟨d, hd1⟩ : Fin (L - 1)) ∉ S := fun hm ↦
        hdE (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨d, hd1⟩, hm, rfl⟩))
      have hadj : ((innerTreeDigraph L f).deleteEdges
          ((S.image (treeFaultEdge hL hf S hS) : Finset _) : Set _)).graph.Adj
          (mkTreeNode hL hf S hS d (by omega)) (mkTreeNode hL hf S hS (L - k) (by omega)) := by
        refine ⟨⟨hcnt_lt, by rw [prefixOf_length]; exact hd_lt,
          Or.inl ⟨hps_f, by rw [prefixOf_length]; omega⟩⟩, ?_⟩
        simp only [Finset.mem_coe, Finset.mem_image]
        rintro ⟨x, hxS, hx⟩
        have h1 := congrArg (fun u ↦ u.1.length) (Option.some.inj (congrArg Prod.fst hx))
        simp only [prefixOf_length] at h1
        have hxf : x = ⟨d, hd1⟩ := Fin.ext h1
        exact hd_notS (hxf ▸ hxS)
      have hfilt : (embedS hL S).filter (fun y ↦ d ≤ y.val) =
          (embedS hL S).filter (fun y ↦ L - k ≤ y.val) := by
        ext y; simp only [Finset.mem_filter]
        constructor
        · intro ⟨hyE, hyge⟩
          have hne : y ≠ dFin := fun hh ↦ hdE (hh ▸ hyE)
          have hnev : y.val ≠ d := fun hh ↦ hne (Fin.ext hh)
          exact ⟨hyE, by omega⟩
        · intro ⟨hyE, hyge⟩; exact ⟨hyE, by omega⟩
      refine ⟨.cons hadj p, by simp [hlen], ?_, ?_⟩
      · rw [Walk.weight_cons, WeightedDigraph.deleteEdges_weight, hwt, hfilt]
        have hw : (innerTreeDigraph L f).weight (mkTreeNode hL hf S hS d (by omega))
            (mkTreeNode hL hf S hS (L - k) (by omega)) = 1 := by
          simp only [innerTreeDigraph, mkTreeNode, ite_eq_left hps_f]
        rw [hw]; push_cast; ring
      · intro x hx hxnot
        simp only [Walk.edges_cons, List.mem_cons]
        by_cases hxd : x.val = d
        · left
          refine Prod.ext ?_ ?_
          · exact congrArg Option.some (Subtype.ext (by dsimp only; rw [hxd]))
          · exact congrArg Option.some (Subtype.ext (by dsimp only; rw [hxd, hps_f]))
        · right; exact hhor x (by omega) hxnot

/-- Every `(L + 1, f)`-replacement path covering of the Section 5.1 binary inner-tree + sink
digraph `innerTreeDigraph L f` (`L ≥ 1, f ≥ 1`) has covering value at least
`∑ i ∈ Finset.range f, (L - 1).choose i` (`subsec:lower_construction`, `main.tex:1402-1432`). -/
theorem innerTree_rpc_lower_bound {L f : ℕ} (hL : 1 ≤ L) (hf : 1 ≤ f)
    (C : ReplacementPathCovering (innerTreeDigraph L f) (L + 1) f) :
    ∑ i ∈ Finset.range f, (L - 1).choose i ≤ C.coveringValue := by
  classical
  let r := min (f - 1) (L - 1)
  have hsum_eq : ∑ i ∈ Finset.range f, (L - 1).choose i =
      ∑ i ∈ Finset.range (r + 1), (L - 1).choose i := by
    by_cases hfl : f - 1 ≤ L - 1
    · rw [show r + 1 = f by omega]
    · rw [show r = L - 1 by omega]
      symm
      refine Finset.sum_subset (Finset.range_mono (by omega)) (fun i hi hnot ↦ ?_)
      simp only [Finset.mem_range] at hi hnot
      exact Nat.choose_eq_zero_of_lt (by omega)
  rw [hsum_eq]
  let ι := { S : Finset (Fin (L - 1)) // S.card ≤ r }
  let F : ι → Finset (InnerTreeNode L f × InnerTreeNode L f) :=
    fun S ↦ S.1.image (treeFaultEdge hL hf S.1 S.2)
  have hF_adj : ∀ S : ι, ∀ e ∈ F S, (innerTreeDigraph L f).graph.Adj e.1 e.2 := by
    intro S e he
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp he
    refine ⟨?_, by simp [prefixOf_length]; omega, Or.inl ⟨rfl, by simp [prefixOf_length]; omega⟩⟩
    rw [prefixOf_count_true hL S.1 x.val (by omega)]
    have hlt_card : gridLayer (embedS hL S.1) x.val < (embedS hL S.1).card :=
      gridLayer_lt_card (embedS hL S.1) (y := ⟨L - 1, by omega⟩)
        (Finset.mem_insert_self _ _) (by dsimp only; have := x.isLt; omega)
    have h2 := card_embedS hL S.1
    omega
  have hF_card : ∀ S : ι, (F S).card ≤ f := fun S ↦
    Finset.card_image_le.trans (S.2.trans (by omega))
  have hwalk_root : ∀ S : ι,
      ∃ p : Walk ((innerTreeDigraph L f).deleteEdges (F S : Set _)).graph
          (mkTreeNode hL hf S.1 S.2 0 (Nat.zero_le _)) none,
        p.length = L + 1 ∧
        p.weight ((innerTreeDigraph L f).deleteEdges (F S : Set _)) =
          (L + 1 : ℝ) + ∑ y ∈ embedS hL S.1,
            (((L - y.val) * (L + 3) ^ (f - gridLayer (embedS hL S.1) y.val) : ℕ) : ℝ) ∧
        (∀ x : Fin (L - 1), x ∉ S.1 → treeFaultEdge hL hf S.1 S.2 x ∈ p.edges) := by
    intro S
    obtain ⟨p, hlen, hwt, hhor⟩ := treePath_aux hL hf S.1 S.2 L le_rfl
    have hz : L - L = 0 := Nat.sub_self L
    have hfilt0 : (embedS hL S.1).filter (fun y ↦ L - L ≤ y.val) = embedS hL S.1 := by
      ext y; simp
    rw [hfilt0] at hwt
    have hs_eq : mkTreeNode hL hf S.1 S.2 (L - L) (by omega) =
        mkTreeNode hL hf S.1 S.2 0 (Nat.zero_le _) := by
      apply congrArg Option.some; apply Subtype.ext; dsimp only; rw [hz]
    have hcast_walk : ∀ {a b : InnerTreeNode L f} (heq : a = b)
        (w : Walk ((innerTreeDigraph L f).deleteEdges (F S : Set _)).graph a none),
        (heq ▸ w : Walk ((innerTreeDigraph L f).deleteEdges (F S : Set _)).graph b none).length =
          w.length ∧
        (heq ▸ w : Walk ((innerTreeDigraph L f).deleteEdges (F S : Set _)).graph b none).weight
          ((innerTreeDigraph L f).deleteEdges (F S : Set _)) =
          w.weight ((innerTreeDigraph L f).deleteEdges (F S : Set _)) ∧
        (heq ▸ w : Walk ((innerTreeDigraph L f).deleteEdges (F S : Set _)).graph b none).edges =
          w.edges := by
      rintro _ _ rfl _; exact ⟨rfl, rfl, rfl⟩
    obtain ⟨hc_len, hc_wt, hc_edg⟩ := hcast_walk hs_eq p
    refine ⟨hs_eq ▸ p, hc_len.trans hlen, hc_wt.trans hwt, fun x hx ↦ ?_⟩
    rw [hc_edg]; exact hhor x (by omega) hx
  choose P hP_len hP_wt hP_hor using hwalk_root
  have hwt_lt_of_ne : ∀ (S : ι)
      (q : Walk ((innerTreeDigraph L f).deleteEdges (F S : Set _)).graph
        (mkTreeNode hL hf S.1 S.2 0 (Nat.zero_le _)) none),
      treeWalkSet q ≠ embedS hL S.1 →
      (P S).weight ((innerTreeDigraph L f).deleteEdges (F S : Set _)) <
        q.weight ((innerTreeDigraph L f).deleteEdges (F S : Set _)) := by
    intro S q hne
    have hdiff_ne : (symmDiff (treeWalkSet q) (embedS hL S.1)).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp; exact hne (symmDiff_eq_bot.mp hemp)
    let d₀ := (symmDiff (treeWalkSet q) (embedS hL S.1)).min' hdiff_ne
    have hd₀_mem : d₀ ∈ symmDiff (treeWalkSet q) (embedS hL S.1) := Finset.min'_mem _ hdiff_ne
    have hagree : ∀ z : Fin L, z.val < d₀.val → (z ∈ treeWalkSet q ↔ z ∈ embedS hL S.1) := by
      intro z hz
      have hnot : z ∉ symmDiff (treeWalkSet q) (embedS hL S.1) := fun hm ↦
        not_le.mpr hz (Finset.min'_le _ z hm)
      simp only [Finset.mem_symmDiff, not_or, not_and_or, not_not] at hnot
      tauto
    rcases Finset.mem_symmDiff.mp hd₀_mem with ⟨hd₀T, hd₀E⟩ | ⟨hd₀E, hd₀T⟩
    · have hcardT := treeWalkSet_card q rfl
      simp only [prefixOf, List.range_zero, List.map_nil, List.count_nil, zero_add] at hcardT
      have hcardS : (embedS hL S.1).card ≤ f := by rw [card_embedS]; omega
      have hgap := baseB_lex_gap (embedS hL S.1) (treeWalkSet q) hcardS hcardT d₀ hd₀T hd₀E hagree
      have hgap_real : (∑ y ∈ embedS hL S.1,
            (((L - y.val) * (L + 3) ^ (f - gridLayer (embedS hL S.1) y.val) : ℕ) : ℝ)) +
            (L + 1 : ℝ) ≤
          ∑ y ∈ treeWalkSet q,
            (((L - y.val) * (L + 3) ^ (f - gridLayer (treeWalkSet q) y.val) : ℕ) : ℝ) := by
        exact_mod_cast hgap
      have hq_ge := treeWalkSet_weight_ge q rfl
      simp only [prefixOf, List.range_zero, List.map_nil, List.count_nil, zero_add] at hq_ge
      rw [hP_wt S]
      linarith
    · exact absurd (treeWalkSet_avoid hL hf S.1 S.2 q 0 (Nat.zero_le _) rfl d₀ hd₀E
        (Nat.zero_le _) (fun z _ hz ↦ hagree z hz)) hd₀T
  have hP_set : ∀ S : ι, treeWalkSet (P S) = embedS hL S.1 := by
    intro S
    by_contra hne
    exact lt_irrefl _ (hwt_lt_of_ne S (P S) hne)
  rw [← card_finset_card_le (L - 1) r]
  refine rpc_coveringValue_ge_of_skew_system (innerTreeDigraph L f) C F
    (fun S ↦ mkTreeNode hL hf S.1 S.2 0 (Nat.zero_le _)) (fun _ ↦ none)
    hF_adj hF_card P (fun S ↦ by rw [hP_len])
    (fun S q hle e he ↦ by
      have hset : treeWalkSet q = embedS hL S.1 := by
        by_contra hne
        exact not_lt.mpr hle (hwt_lt_of_ne S q hne)
      have hedges := treeWalkSet_edges_eq (P S) q ((hP_set S).trans hset.symm)
      rwa [← hedges])
    (fun S q ↦ by
      by_cases hset : treeWalkSet q = embedS hL S.1
      · have hedges := treeWalkSet_edges_eq (P S) q ((hP_set S).trans hset.symm)
        have hwt_eq : ∀ {u v : InnerTreeNode L f}
            (w₁ w₂ : Walk ((innerTreeDigraph L f).deleteEdges (F S : Set _)).graph u v),
            w₁.edges = w₂.edges →
            w₁.weight ((innerTreeDigraph L f).deleteEdges (F S : Set _)) =
              w₂.weight ((innerTreeDigraph L f).deleteEdges (F S : Set _)) := by
          intro u v w₁
          induction w₁ with
          | nil =>
            intro w₂ he; cases w₂ with | nil => rfl | cons _ _ => simp at he
          | cons _ w₁' ih =>
            intro w₂ he
            cases w₂ with
            | nil => simp at he
            | cons _ w₂' =>
              simp only [Walk.edges_cons, List.cons.injEq, Prod.mk.injEq] at he
              obtain ⟨⟨_, rfl⟩, htl⟩ := he
              simp only [Walk.weight_cons, ih w₂' htl]
        exact le_of_eq (hwt_eq (P S) q hedges)
      · exact le_of_lt (hwt_lt_of_ne S q hset)) ?_
  intro S₁ S₂ hne
  have hdiff_ne : (symmDiff S₁.1 S₂.1).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp; exact hne (Subtype.ext (symmDiff_eq_bot.mp hemp))
  let d₀ := (symmDiff S₁.1 S₂.1).min' hdiff_ne
  have hd₀_mem : d₀ ∈ symmDiff S₁.1 S₂.1 := Finset.min'_mem _ hdiff_ne
  have hagree : ∀ z : Fin (L - 1), z.val < d₀.val → (z ∈ S₁.1 ↔ z ∈ S₂.1) := by
    intro z hz
    have hnot : z ∉ symmDiff S₁.1 S₂.1 := fun hm ↦
      not_le.mpr hz (Finset.min'_le _ z hm)
    simp only [Finset.mem_symmDiff, not_or, not_and_or, not_not] at hnot
    tauto
  have hpref_eq : prefixOf S₁.1 d₀.val = prefixOf S₂.1 d₀.val := by
    simp only [prefixOf]
    refine List.map_congr_left (fun i hi ↦ ?_)
    rw [List.mem_range] at hi
    have hi1 : i < L - 1 := lt_trans hi d₀.isLt
    simp only [dite_eq_left hi1, decide_eq_decide]
    exact hagree ⟨i, hi1⟩ hi
  have hfe_eq : treeFaultEdge hL hf S₁.1 S₁.2 d₀ = treeFaultEdge hL hf S₂.1 S₂.2 d₀ := by
    refine Prod.ext ?_ ?_
    · exact congrArg Option.some (Subtype.ext hpref_eq)
    · exact congrArg Option.some (Subtype.ext (by dsimp only; rw [hpref_eq]))
  rcases Finset.mem_symmDiff.mp hd₀_mem with ⟨hd₁, hd₂⟩ | ⟨hd₂, hd₁⟩
  · right
    refine ⟨treeFaultEdge hL hf S₂.1 S₂.2 d₀, hP_hor S₂ d₀ hd₂, ?_⟩
    rw [← hfe_eq]
    exact Finset.mem_image_of_mem _ hd₁
  · left
    refine ⟨treeFaultEdge hL hf S₁.1 S₁.2 d₀, hP_hor S₁ d₀ hd₁, ?_⟩
    rw [hfe_eq]
    exact Finset.mem_image_of_mem _ hd₂

attribute [nolint defsWithUnderscore] InnerTreeNode innerTreeDigraph

end Papers.arxiv_2604_27966
