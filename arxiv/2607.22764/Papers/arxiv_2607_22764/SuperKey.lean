module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Russell A. Brown, "A Comparison of Two
   Dynamic k-d Trees", arXiv:2607.22764, https://arxiv.org/abs/2607.22764. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.DataStructure.SearchTree.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Tree.Basic
public import Mathlib.Order.PiLex

import Mathlib.Tactic.Linarith

/-!
# Cyclic Super-Keys and Static k-d Trees

This module formalizes Bentley's cyclic super-key orderings on `k`-dimensional tuples
`Lex (Fin k → α)` and the static/dynamic `k`-d tree operations referenced in Sections 1 and 2 of
Russell A. Brown, *A Comparison of Two Dynamic k-d Trees* (`arXiv:2607.22764`).

Unlike leaf-only `k-d*` trees, tuples are stored in both internal and leaf nodes of a
`BinaryTree (Lex (Fin k → α))`. At recursion depth `d`, comparisons use the cyclic super-key
`superKey d x : Lex (Fin k → α)` starting at coordinate `d % k` (`main.tex:105-111`).

## Main definitions

- `lexLtBool`: computable Boolean comparator agreeing with `(<)` on `Lex (Fin k → α)`.
- `superKey`, `superKeyEquiv`, `superKeyLt`: cyclic permutation super-keys and their strict
  linear orders.
- `KdOrdered`: cyclic super-key binary-search-tree invariant on `BinaryTree (Lex (Fin k → α))`.
- `kdContains`, `kdSearchVisits`: search and node-visit counter for a static `k`-d tree.
- `buildKdTree`: median-splitting static `k`-d tree builder producing height `≤ Nat.log 2 n + 1`.
- `kdInsert`, `kdRebalance`: single-tree insertion and full subtree rebalancing.
- `kdMin`, `kdMax`, `kdDelete`: depth-preserving `k`-d tree deletion without height increase.

## Main results

- `superKey_add_dim`, `superKey_injective`: periodicity and injectivity of cyclic super-keys.
- `kdContains_eq_true`, `kdSearchVisits_le_height`: search correctness and height bound.
- `kdElements_buildKdTree`, `kdOrdered_buildKdTree`, `height_buildKdTree_le`: correctness and
  logarithmic height bound for balanced static `k`-d tree construction.
- `kdElements_kdDelete`, `kdOrdered_kdDelete`, `height_kdDelete_le`: deletion correctness and
  monotonicity of tree height (`main.tex:199`).
-/

public section

namespace Papers.arxiv_2607_22764

open Cslib.DataStructure

section LexComparator

variable {k : ℕ} {α : Type*} [LinearOrder α]

/-- Computable Boolean strict lexicographic comparison on `Lex (Fin k → α)`. -/
def lexLtBool (x y : Lex (Fin k → α)) : Bool :=
  decide (∃ i : Fin k, (∀ j : Fin k, j < i → ofLex x j = ofLex y j) ∧ ofLex x i < ofLex y i)

/-- `lexLtBool` agrees identically with the strict order `(<)` on `Lex (Fin k → α)`. -/
theorem lexLtBool_eq_true (x y : Lex (Fin k → α)) : lexLtBool x y = true ↔ x < y := by
  unfold lexLtBool
  rw [decide_eq_true_eq]
  rfl

theorem lexLtBool_eq_false (x y : Lex (Fin k → α)) : lexLtBool x y = false ↔ ¬ (x < y) := by
  rw [← Bool.not_eq_true, lexLtBool_eq_true]

/-- Computable Boolean non-strict lexicographic comparison on `Lex (Fin k → α)`. -/
def lexLeBool (x y : Lex (Fin k → α)) : Bool :=
  !lexLtBool y x

/-- `lexLeBool` agrees identically with `(≤)` on `Lex (Fin k → α)`. -/
theorem lexLeBool_eq_true (x y : Lex (Fin k → α)) : lexLeBool x y = true ↔ x ≤ y := by
  unfold lexLeBool
  rw [Bool.not_eq_true', lexLtBool_eq_false]
  exact ⟨le_of_not_gt, not_lt_of_ge⟩

/-- Computable Boolean equality test on `Lex (Fin k → α)`. -/
def lexEqBool (x y : Lex (Fin k → α)) : Bool :=
  !lexLtBool x y && !lexLtBool y x

/-- `lexEqBool` agrees identically with `(=)` on `Lex (Fin k → α)`. -/
theorem lexEqBool_eq_true (x y : Lex (Fin k → α)) : lexEqBool x y = true ↔ x = y := by
  unfold lexEqBool
  rw [Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true', lexLtBool_eq_false,
    lexLtBool_eq_false]
  constructor
  · intro ⟨h1, h2⟩
    exact le_antisymm (le_of_not_gt h2) (le_of_not_gt h1)
  · rintro rfl
    exact ⟨lt_irrefl _, lt_irrefl _⟩

/-- Computable point update on functions out of `Lex (Fin k → α)`, avoiding `DecidableEq`
diamonds on `Lex (Fin k → α)`. -/
def updateKey {γ : Type*} (f : Lex (Fin k → α) → γ) (x : Lex (Fin k → α)) (v : γ)
    (y : Lex (Fin k → α)) : γ :=
  if lexEqBool y x then v else f y

@[simp]
theorem updateKey_self {γ : Type*} (f : Lex (Fin k → α) → γ) (x : Lex (Fin k → α)) (v : γ) :
    updateKey f x v x = v := by
  unfold updateKey
  have h : lexEqBool x x = true := (lexEqBool_eq_true x x).mpr rfl
  simp [h]

theorem updateKey_of_ne {γ : Type*} (f : Lex (Fin k → α) → γ) {x y : Lex (Fin k → α)} (v : γ)
    (h : y ≠ x) : updateKey f x v y = f y := by
  unfold updateKey
  have hf : lexEqBool y x = false := by
    cases hb : lexEqBool y x
    · rfl
    · exact absurd ((lexEqBool_eq_true y x).mp hb) h
  simp [hf]

end LexComparator

section SuperKey

variable {k : ℕ} [NeZero k] {α : Type*}

/-- Cyclic coordinate rotation by `d` positions on `Fin k`: coordinate `j` of the rotated
super-key reads coordinate `(d + j) % k` of the original tuple (`main.tex:107`). -/
def cyclicShift (d : ℕ) (j : Fin k) : Fin k :=
  ⟨(d + j.1) % k, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne k))⟩

/-- Cyclic super-key at tree depth `d`: permutes the coordinates of a `k`-tuple cyclically
starting at `d % k` (`main.tex:107`). -/
def superKey (d : ℕ) (x : Lex (Fin k → α)) : Lex (Fin k → α) :=
  toLex (fun j : Fin k ↦ ofLex x (cyclicShift d j))

theorem ofLex_superKey_apply (d : ℕ) (x : Lex (Fin k → α)) (j : Fin k) :
    ofLex (superKey d x) j =
      ofLex x ⟨(d + j.1) % k, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne k))⟩ := by
  rfl

/-- At depth `0`, the cyclic super-key is the identity (`x_0 : x_1 : ... : x_{k-1}`). -/
@[simp]
theorem superKey_zero (x : Lex (Fin k → α)) : superKey 0 x = x := by
  apply ofLex.injective
  funext j
  simp only [ofLex_superKey_apply, zero_add]
  exact congrArg (ofLex x) (Fin.ext (Nat.mod_eq_of_lt j.2))

/-- Shifting depth by a full cycle `k` yields the identical super-key (`main.tex:105`). -/
theorem superKey_add_dim (d : ℕ) (x : Lex (Fin k → α)) : superKey (d + k) x = superKey d x := by
  apply ofLex.injective
  funext j
  simp only [ofLex_superKey_apply]
  exact congrArg (ofLex x) (Fin.ext (by
    change (d + k + j.1) % k = (d + j.1) % k
    rw [Nat.add_right_comm, Nat.add_mod_right]))

/-- The super-key depends only on `d % k`. -/
theorem superKey_mod (d : ℕ) (x : Lex (Fin k → α)) : superKey (d % k) x = superKey d x := by
  apply ofLex.injective
  funext j
  simp only [ofLex_superKey_apply]
  exact congrArg (ofLex x) (Fin.ext (by
    change (d % k + j.1) % k = (d + j.1) % k
    rw [Nat.mod_add_mod]))

/-- Composing cyclic super-keys adds their shifts. -/
theorem superKey_comp (d₁ d₂ : ℕ) (x : Lex (Fin k → α)) :
    superKey d₁ (superKey d₂ x) = superKey (d₂ + d₁) x := by
  apply ofLex.injective
  funext j
  simp only [ofLex_superKey_apply]
  exact congrArg (ofLex x) (Fin.ext (by
    change (d₂ + (d₁ + j.1) % k) % k = (d₂ + d₁ + j.1) % k
    rw [Nat.add_mod_mod, Nat.add_assoc]))

/-- Cyclic super-key rotation as an equivalence on `Lex (Fin k → α)`. -/
def superKeyEquiv (d : ℕ) : Lex (Fin k → α) ≃ Lex (Fin k → α) where
  toFun := superKey d
  invFun := superKey (k - d % k)
  left_inv x := by
    rw [superKey_comp]
    have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
    have hle : d % k ≤ k := le_of_lt (Nat.mod_lt d hk)
    rw [← superKey_mod (d + (k - d % k))]
    have hmod : (d + (k - d % k)) % k = 0 := by
      rw [Nat.add_mod, Nat.add_mod_mod]
      have hsum : d % k + (k - d % k) = k := by omega
      rw [hsum, Nat.mod_self]
    rw [hmod, superKey_zero]
  right_inv x := by
    rw [superKey_comp]
    have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
    have hle : d % k ≤ k := le_of_lt (Nat.mod_lt d hk)
    rw [← superKey_mod ((k - d % k) + d)]
    have hmod : ((k - d % k) + d) % k = 0 := by
      rw [Nat.add_comm, Nat.add_mod, Nat.add_mod_mod]
      have hsum : d % k + (k - d % k) = k := by omega
      rw [hsum, Nat.mod_self]
    rw [hmod, superKey_zero]

@[simp]
theorem superKeyEquiv_apply (d : ℕ) (x : Lex (Fin k → α)) :
    superKeyEquiv d x = superKey d x := by
  rfl

/-- Distinct `k`-tuples always have distinct cyclic super-keys at every depth `d`. -/
theorem superKey_injective (d : ℕ) :
    Function.Injective (superKey (k := k) (α := α) d) :=
  (superKeyEquiv d).injective

@[simp]
theorem superKey_eq_iff (d : ℕ) {x y : Lex (Fin k → α)} :
    superKey d x = superKey d y ↔ x = y :=
  (superKey_injective d).eq_iff

variable [LinearOrder α]

/-- Strict comparison of `k`-tuples by their depth-`d` cyclic super-key (`main.tex:107`). -/
def superKeyLt (d : ℕ) (x y : Lex (Fin k → α)) : Prop :=
  superKey d x < superKey d y

theorem superKeyLt_iff (d : ℕ) (x y : Lex (Fin k → α)) :
    superKeyLt d x y ↔ superKey d x < superKey d y := Iff.rfl

theorem superKeyLt_irrefl (d : ℕ) (x : Lex (Fin k → α)) : ¬ superKeyLt d x x :=
  lt_irrefl _

theorem superKeyLt_trans {d : ℕ} {x y z : Lex (Fin k → α)}
    (hxy : superKeyLt d x y) (hyz : superKeyLt d y z) : superKeyLt d x z :=
  lt_trans hxy hyz

theorem superKeyLt_asymm {d : ℕ} {x y : Lex (Fin k → α)} (hxy : superKeyLt d x y) :
    ¬ superKeyLt d y x :=
  lt_asymm hxy

private theorem eq_of_not_lexLtBool {d : ℕ} {x a : Lex (Fin k → α)}
    (hxa : ¬ lexLtBool (superKey d x) (superKey d a) = true)
    (hax : ¬ lexLtBool (superKey d a) (superKey d x) = true) : x = a := by
  have hxa' : ¬ (superKey d x < superKey d a) := fun h ↦ hxa ((lexLtBool_eq_true _ _).mpr h)
  have hax' : ¬ (superKey d a < superKey d x) := fun h ↦ hax ((lexLtBool_eq_true _ _).mpr h)
  exact superKey_injective d (le_antisymm (le_of_not_gt hax') (le_of_not_gt hxa'))

theorem superKeyLt_trichotomous (d : ℕ) (x y : Lex (Fin k → α)) :
    superKeyLt d x y ∨ x = y ∨ superKeyLt d y x := by
  rcases lt_trichotomy (superKey d x) (superKey d y) with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl ((superKey_injective d) h))
  · exact Or.inr (Or.inr h)

/-- Concrete 3D super-key illustration (`main.tex:107`): on `(1, 5, 2)` and `(2, 3, 2)`,
`x:y:z` compares coordinate `0` (`1 < 2`), `y:z:x` compares coordinate `1` (`3 < 5`), and
`z:x:y` ties at coordinate `2` (`2 = 2`) and breaks ties at coordinate `0` (`1 < 2`). -/
theorem superKey_3d_cyclic_example :
    let p : Lex (Fin 3 → ℕ) := toLex ![1, 5, 2]
    let q : Lex (Fin 3 → ℕ) := toLex ![2, 3, 2]
    superKeyLt 0 p q ∧ superKeyLt 1 q p ∧ superKeyLt 2 p q := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨0, ?_, ?_⟩
    · intro j hj; exact absurd hj (Fin.not_lt_zero j)
    · decide
  · refine ⟨0, ?_, ?_⟩
    · intro j hj; exact absurd hj (Fin.not_lt_zero j)
    · decide
  · refine ⟨1, ?_, ?_⟩
    · intro j hj
      have hj0 : j = 0 := by omega
      subst hj0
      decide
    · decide

end SuperKey

section KdElements

variable {k : ℕ} {α : Type*} [LinearOrder α]

/-- The finite set of `k`-dimensional tuples stored across all internal and leaf nodes of a
static `k`-d tree, reusing `Cslib.DataStructure.SearchTree.elements`. -/
noncomputable abbrev kdElements (t : BinaryTree (Lex (Fin k → α))) : Finset (Lex (Fin k → α)) :=
  SearchTree.elements t

@[simp]
theorem kdElements_nil : kdElements (.nil : BinaryTree (Lex (Fin k → α))) = ∅ := by
  rfl

@[simp]
theorem kdElements_node (a : Lex (Fin k → α)) (l r : BinaryTree (Lex (Fin k → α))) :
    kdElements (.node a l r) = Insert.insert a (kdElements l ∪ kdElements r) := by
  ext x
  simp only [Finset.mem_insert, Finset.mem_union]
  exact SearchTree.mem_elements_node

theorem mem_kdElements_node {x a : Lex (Fin k → α)} {l r : BinaryTree (Lex (Fin k → α))} :
    x ∈ kdElements (.node a l r) ↔ x = a ∨ x ∈ kdElements l ∨ x ∈ kdElements r :=
  SearchTree.mem_elements_node

/-- A `k`-d tree is empty iff its tuple set is empty. -/
theorem kdElements_eq_empty_iff {t : BinaryTree (Lex (Fin k → α))} :
    kdElements t = ∅ ↔ t = .nil := by
  cases t with
  | nil => simp
  | node a l r =>
    simp only [kdElements_node, reduceCtorEq, iff_false]
    exact Finset.insert_ne_empty a _

end KdElements

section StaticKdTree

variable {k : ℕ} [NeZero k] {α : Type*} [LinearOrder α]

/-- Cyclic super-key ordering invariant for a static `k`-d tree rooted at depth `d`:
every tuple in the left subtree precedes the root under `superKey d`, every tuple in the right
subtree succeeds the root under `superKey d`, and children satisfy the invariant at depth `d + 1`
(`main.tex:105-111`). -/
def KdOrdered (d : ℕ) : BinaryTree (Lex (Fin k → α)) → Prop
  | .nil => True
  | .node a l r =>
      KdOrdered (d + 1) l ∧ KdOrdered (d + 1) r ∧
        (∀ x ∈ kdElements l, superKeyLt d x a) ∧
        (∀ x ∈ kdElements r, superKeyLt d a x)

@[simp]
theorem kdOrdered_nil (d : ℕ) : KdOrdered d (.nil : BinaryTree (Lex (Fin k → α))) := trivial

theorem kdOrdered_node_iff {d : ℕ} {a : Lex (Fin k → α)} {l r : BinaryTree (Lex (Fin k → α))} :
    KdOrdered d (.node a l r) ↔
      KdOrdered (d + 1) l ∧ KdOrdered (d + 1) r ∧
        (∀ x ∈ kdElements l, superKeyLt d x a) ∧
        (∀ x ∈ kdElements r, superKeyLt d a x) := Iff.rfl

theorem KdOrdered.disjoint_elements {d : ℕ} {a : Lex (Fin k → α)}
    {l r : BinaryTree (Lex (Fin k → α))} (h : KdOrdered d (.node a l r)) :
    Disjoint (kdElements l) (kdElements r) := by
  rw [Finset.disjoint_left]
  intro x hxl hxr
  exact superKeyLt_irrefl d x (superKeyLt_trans (h.2.2.1 x hxl) (h.2.2.2 x hxr))

theorem KdOrdered.notMem_elements_union {d : ℕ} {a : Lex (Fin k → α)}
    {l r : BinaryTree (Lex (Fin k → α))} (h : KdOrdered d (.node a l r)) :
    a ∉ kdElements l ∪ kdElements r := by
  rw [Finset.mem_union, not_or]
  exact ⟨fun hl ↦ superKeyLt_irrefl d a (h.2.2.1 a hl),
    fun hr ↦ superKeyLt_irrefl d a (h.2.2.2 a hr)⟩

/-- Every valid static `k`-d tree stores each tuple in a unique node, so the cardinality of its
stored tuple set equals `BinaryTree.numNodes`. -/
theorem card_kdElements {d : ℕ} {t : BinaryTree (Lex (Fin k → α))} (ht : KdOrdered d t) :
    (kdElements t).card = t.numNodes := by
  induction t generalizing d with
  | nil => simp [BinaryTree.numNodes]
  | node a l r ihl ihr =>
    rw [kdElements_node, Finset.card_insert_of_notMem ht.notMem_elements_union,
      Finset.card_union_of_disjoint ht.disjoint_elements, ihl ht.1, ihr ht.2.1]
    simp [BinaryTree.numNodes]

/-- Membership search in a static `k`-d tree starting at depth `d`, comparing by `superKey d`. -/
def kdContains (d : ℕ) (x : Lex (Fin k → α)) :
    BinaryTree (Lex (Fin k → α)) → Bool
  | .nil => false
  | .node a l r =>
      if lexLtBool (superKey d x) (superKey d a) then kdContains (d + 1) x l
      else if lexLtBool (superKey d a) (superKey d x) then kdContains (d + 1) x r
      else true

/-- Number of internal-node visits performed by `kdContains`. -/
def kdSearchVisits (d : ℕ) (x : Lex (Fin k → α)) :
    BinaryTree (Lex (Fin k → α)) → ℕ
  | .nil => 0
  | .node a l r =>
      if lexLtBool (superKey d x) (superKey d a) then 1 + kdSearchVisits (d + 1) x l
      else if lexLtBool (superKey d a) (superKey d x) then 1 + kdSearchVisits (d + 1) x r
      else 1

/-- Membership search in an ordered static `k`-d tree agrees exactly with `kdElements`. -/
theorem kdContains_eq_true {d : ℕ} {t : BinaryTree (Lex (Fin k → α))} (ht : KdOrdered d t)
    (x : Lex (Fin k → α)) : kdContains d x t = true ↔ x ∈ kdElements t := by
  induction t generalizing d with
  | nil => simp [kdContains]
  | node a l r ihl ihr =>
    obtain ⟨hl, hr, hla, har⟩ := ht
    simp only [kdContains]
    split_ifs with hxa hax
    · have hxa' : superKey d x < superKey d a := (lexLtBool_eq_true _ _).mp hxa
      rw [ihl hl, mem_kdElements_node]
      constructor
      · exact fun h ↦ Or.inr (Or.inl h)
      · rintro (rfl | h | h)
        · exact absurd hxa' (lt_irrefl _)
        · exact h
        · exact absurd (lt_trans hxa' (har x h)) (lt_irrefl _)
    · have hax' : superKey d a < superKey d x := (lexLtBool_eq_true _ _).mp hax
      rw [ihr hr, mem_kdElements_node]
      constructor
      · exact fun h ↦ Or.inr (Or.inr h)
      · rintro (rfl | h | h)
        · exact absurd hax' (lt_irrefl _)
        · exact absurd (lt_trans (hla x h) hax') (lt_irrefl _)
        · exact h
    · have hEq : x = a := eq_of_not_lexLtBool hxa hax
      subst hEq
      simp

/-- Search visits at most the height of the static `k`-d tree. -/
theorem kdSearchVisits_le_height (d : ℕ) (x : Lex (Fin k → α))
    (t : BinaryTree (Lex (Fin k → α))) :
    kdSearchVisits d x t ≤ t.height := by
  induction t generalizing d with
  | nil => simp [kdSearchVisits, BinaryTree.height]
  | node a l r ihl ihr =>
    simp only [kdSearchVisits, BinaryTree.height]
    split_ifs
    · have := ihl (d + 1); omega
    · have := ihr (d + 1); omega
    · omega

/-! ### Balanced Static k-d Tree Construction (`main.tex:154, 165, 192, 199`) -/

private theorem card_filter_lt_median {β : Type*} [LinearOrder β] (S : Finset β)
    (hne : S.Nonempty) :
    let sorted := S.sort (· ≤ ·)
    let mid := sorted.length / 2
    let hmid : mid < sorted.length :=
      Nat.div_lt_self ((Finset.length_sort (s := S) (· ≤ ·)).symm ▸ hne.card_pos) (by decide)
    let pivot := sorted[mid]
    (S.filter (· < pivot)).card ≤ S.card / 2 ∧
      (S.filter (pivot < ·)).card ≤ S.card / 2 := by
  classical
  intro sorted mid hmid pivot
  have hlen : sorted.length = S.card := Finset.length_sort (s := S) (· ≤ ·)
  have hpw : sorted.Pairwise (· ≤ ·) := Finset.pairwise_sort S (· ≤ ·)
  have hlt_sub : ∀ x ∈ S.filter (· < pivot), x ∈ sorted.take mid := by
    intro x hx
    obtain ⟨hxS, hxlt⟩ := Finset.mem_filter.mp hx
    obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp ((Finset.mem_sort (s := S) (· ≤ ·)).mpr hxS)
    have him : i < mid := by
      by_contra hge
      have hle : mid ≤ i := Nat.le_of_not_lt hge
      rcases lt_or_eq_of_le hle with hlt | rfl
      · have hple : pivot ≤ sorted[i] := (List.pairwise_iff_getElem.mp hpw) mid i hmid hi hlt
        change pivot ≤ (S.sort (· ≤ ·))[i] at hple
        rw [hget] at hple
        exact not_lt_of_ge hple hxlt
      · have hpeq : pivot = x := hget
        exact lt_irrefl _ (hpeq ▸ hxlt)
    exact List.mem_iff_getElem.mpr
      ⟨i, by rw [List.length_take]; omega,
        by rw [List.getElem_take]; exact hget⟩
  have hgt_sub : ∀ x ∈ S.filter (pivot < ·), x ∈ sorted.drop (mid + 1) := by
    intro x hx
    obtain ⟨hxS, hxgt⟩ := Finset.mem_filter.mp hx
    obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp ((Finset.mem_sort (s := S) (· ≤ ·)).mpr hxS)
    have hi' : i < sorted.length := hi
    have hmi : mid + 1 ≤ i := by
      by_contra hlt
      have hle : i ≤ mid := by omega
      rcases lt_or_eq_of_le hle with hlt' | rfl
      · have hle' : sorted[i] ≤ pivot := (List.pairwise_iff_getElem.mp hpw) i mid hi' hmid hlt'
        change (S.sort (· ≤ ·))[i] ≤ pivot at hle'
        rw [hget] at hle'
        exact not_lt_of_ge hle' hxgt
      · have hpeq : pivot = x := hget
        exact lt_irrefl _ (hpeq ▸ hxgt)
    refine List.mem_iff_getElem.mpr ⟨i - (mid + 1), by rw [List.length_drop]; omega, ?_⟩
    rw [List.getElem_drop]
    have heq : mid + 1 + (i - (mid + 1)) = i := by omega
    simp only [heq]
    exact hget
  constructor
  · calc (S.filter (· < pivot)).card
        ≤ (sorted.take mid).toFinset.card :=
          Finset.card_le_card (fun x hx ↦ List.mem_toFinset.mpr (hlt_sub x hx))
      _ ≤ (sorted.take mid).length := List.toFinset_card_le _
      _ ≤ mid := List.length_take_le _ _
      _ = S.card / 2 := by simp [mid, hlen]
  · calc (S.filter (pivot < ·)).card
        ≤ (sorted.drop (mid + 1)).toFinset.card :=
          Finset.card_le_card (fun x hx ↦ List.mem_toFinset.mpr (hgt_sub x hx))
      _ ≤ (sorted.drop (mid + 1)).length := List.toFinset_card_le _
      _ = sorted.length - (mid + 1) := List.length_drop
      _ ≤ S.card / 2 := by simp [mid, hlen]; omega

/-- Median pivot of a nonempty finite set of tuples under the depth-`d` cyclic super-key. -/
noncomputable def medianPivot (d : ℕ) (S : Finset (Lex (Fin k → α))) (hne : S.Nonempty) :
    Lex (Fin k → α) :=
  let keys : Finset (Lex (Fin k → α)) := S.map (superKeyEquiv d).toEmbedding
  let sorted := keys.sort (· ≤ ·)
  have hkeys : keys.Nonempty := Finset.Nonempty.map hne
  have hmid : sorted.length / 2 < sorted.length :=
    Nat.div_lt_self ((Finset.length_sort (s := keys) (· ≤ ·)).symm ▸ hkeys.card_pos) (by decide)
  (superKeyEquiv d).symm sorted[sorted.length / 2]

theorem medianPivot_mem (d : ℕ) {S : Finset (Lex (Fin k → α))} (hne : S.Nonempty) :
    medianPivot d S hne ∈ S := by
  unfold medianPivot
  set keys := S.map (superKeyEquiv d).toEmbedding
  have hkeys : keys.Nonempty := Finset.Nonempty.map hne
  have hmid : (keys.sort (· ≤ ·)).length / 2 < (keys.sort (· ≤ ·)).length :=
    Nat.div_lt_self ((Finset.length_sort (s := keys) (· ≤ ·)).symm ▸ hkeys.card_pos) (by decide)
  have hmem : (keys.sort (· ≤ ·))[(keys.sort (· ≤ ·)).length / 2] ∈ keys :=
    (Finset.mem_sort (s := keys) (· ≤ ·)).mp (List.getElem_mem hmid)
  obtain ⟨x, hxS, hxEq⟩ := Finset.mem_map.mp hmem
  have hEq : (superKeyEquiv d).symm ((keys.sort (· ≤ ·))[(keys.sort (· ≤ ·)).length / 2]) = x := by
    rw [← hxEq]
    exact (superKeyEquiv d).symm_apply_apply x
  change (superKeyEquiv d).symm ((keys.sort (· ≤ ·))[(keys.sort (· ≤ ·)).length / 2]) ∈ S
  rwa [hEq]

theorem card_filter_lt_medianPivot (d : ℕ) {S : Finset (Lex (Fin k → α))} (hne : S.Nonempty) :
    (S.filter (fun x ↦ lexLtBool (superKey d x) (superKey d (medianPivot d S hne)))).card ≤
        S.card / 2 ∧
      (S.filter (fun x ↦ lexLtBool (superKey d (medianPivot d S hne)) (superKey d x))).card ≤
        S.card / 2 := by
  classical
  set keys := S.map (superKeyEquiv d).toEmbedding
  have hkeys : keys.Nonempty := Finset.Nonempty.map hne
  have hcard : keys.card = S.card := Finset.card_map _
  have hmid : (keys.sort (· ≤ ·)).length / 2 < (keys.sort (· ≤ ·)).length :=
    Nat.div_lt_self ((Finset.length_sort (s := keys) (· ≤ ·)).symm ▸ hkeys.card_pos) (by decide)
  have hpiv : superKey d (medianPivot d S hne) =
      (keys.sort (· ≤ ·))[(keys.sort (· ≤ ·)).length / 2] := by
    change superKeyEquiv d ((superKeyEquiv d).symm _) = _
    exact (superKeyEquiv d).apply_symm_apply _
  have hsplit := card_filter_lt_median keys hkeys
  have hL : (S.filter (fun x ↦ lexLtBool (superKey d x) (superKey d (medianPivot d S hne)))).card =
      (keys.filter (· < superKey d (medianPivot d S hne))).card := by
    rw [← Finset.card_map (superKeyEquiv d).toEmbedding]
    congr 1
    ext y
    simp only [Finset.mem_map, Finset.mem_filter, Equiv.toEmbedding_apply, superKeyEquiv_apply,
      lexLtBool_eq_true, keys]
    constructor
    · rintro ⟨x, ⟨hxS, hxlt⟩, rfl⟩
      exact ⟨⟨x, hxS, rfl⟩, hxlt⟩
    · rintro ⟨⟨x, hxS, rfl⟩, hylt⟩
      exact ⟨x, ⟨hxS, hylt⟩, rfl⟩
  have hR : (S.filter (fun x ↦ lexLtBool (superKey d (medianPivot d S hne)) (superKey d x))).card =
      (keys.filter (superKey d (medianPivot d S hne) < ·)).card := by
    rw [← Finset.card_map (superKeyEquiv d).toEmbedding]
    congr 1
    ext y
    simp only [Finset.mem_map, Finset.mem_filter, Equiv.toEmbedding_apply, superKeyEquiv_apply,
      lexLtBool_eq_true, keys]
    constructor
    · rintro ⟨x, ⟨hxS, hxgt⟩, rfl⟩
      exact ⟨⟨x, hxS, rfl⟩, hxgt⟩
    · rintro ⟨⟨x, hxS, rfl⟩, hygt⟩
      exact ⟨x, ⟨hxS, hygt⟩, rfl⟩
  rw [hL, hR, hpiv, ← hcard]
  dsimp only at hsplit
  refine ⟨?_, ?_⟩
  · convert hsplit.1 using 2
    ext z
    simp only [Finset.mem_filter]
    exact and_congr_right fun _ ↦ Iff.rfl
  · convert hsplit.2 using 2
    ext z
    simp only [Finset.mem_filter]
    exact and_congr_right fun _ ↦ Iff.rfl

private noncomputable def buildKdTreeAux (d : ℕ) (S : Finset (Lex (Fin k → α))) :
    BinaryTree (Lex (Fin k → α)) :=
  if hne : S.Nonempty then
    let pivot := medianPivot d S hne
    let leftSet := S.filter (fun x ↦ lexLtBool (superKey d x) (superKey d pivot))
    let rightSet := S.filter (fun x ↦ lexLtBool (superKey d pivot) (superKey d x))
    have hpivot : pivot ∈ S := medianPivot_mem d hne
    have hL : leftSet.card < S.card :=
      Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub ↦
        lt_irrefl _ ((lexLtBool_eq_true _ _).mp (Finset.mem_filter.mp (hsub hpivot)).2)⟩
    have hR : rightSet.card < S.card :=
      Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub ↦
        lt_irrefl _ ((lexLtBool_eq_true _ _).mp (Finset.mem_filter.mp (hsub hpivot)).2)⟩
    .node pivot (buildKdTreeAux (d + 1) leftSet) (buildKdTreeAux (d + 1) rightSet)
  else
    .nil
termination_by S.card

/-- Build a balanced static `k`-d tree from a finite set of tuples by recursively selecting the
median tuple under the depth-`d` cyclic super-key (`main.tex:154`). -/
noncomputable def buildKdTree (d : ℕ) (S : Finset (Lex (Fin k → α))) :
    BinaryTree (Lex (Fin k → α)) :=
  buildKdTreeAux d S

@[simp]
theorem buildKdTree_empty (d : ℕ) :
    buildKdTree d (∅ : Finset (Lex (Fin k → α))) = .nil := by
  unfold buildKdTree
  rw [buildKdTreeAux]
  simp

/-- `buildKdTree` stores every element of `S` and no others. -/
theorem kdElements_buildKdTree (d : ℕ) (S : Finset (Lex (Fin k → α))) :
    kdElements (buildKdTree d S) = S := by
  unfold buildKdTree
  induction hcard : S.card using Nat.strong_induction_on generalizing d S with
  | ind n ih =>
    rw [buildKdTreeAux]
    split_ifs with hne
    · set pivot := medianPivot d S hne
      set leftSet := S.filter (fun x ↦ lexLtBool (superKey d x) (superKey d pivot))
      set rightSet := S.filter (fun x ↦ lexLtBool (superKey d pivot) (superKey d x))
      have hpivot : pivot ∈ S := medianPivot_mem d hne
      have hL : leftSet.card < n := hcard ▸
        Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub ↦
          lt_irrefl _ ((lexLtBool_eq_true _ _).mp (Finset.mem_filter.mp (hsub hpivot)).2)⟩
      have hR : rightSet.card < n := hcard ▸
        Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub ↦
          lt_irrefl _ ((lexLtBool_eq_true _ _).mp (Finset.mem_filter.mp (hsub hpivot)).2)⟩
      rw [kdElements_node, ih _ hL (d + 1) leftSet rfl, ih _ hR (d + 1) rightSet rfl]
      ext x
      simp only [Finset.mem_insert, Finset.mem_union, leftSet, rightSet, Finset.mem_filter,
        lexLtBool_eq_true]
      constructor
      · rintro (rfl | ⟨hx, _⟩ | ⟨hx, _⟩)
        · exact hpivot
        · exact hx
        · exact hx
      · intro hx
        rcases superKeyLt_trichotomous d x pivot with hlt | rfl | hgt
        · exact Or.inr (Or.inl ⟨hx, hlt⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨hx, hgt⟩)
    · simp [Finset.not_nonempty_iff_eq_empty.mp hne]

/-- `buildKdTree` always produces a validly ordered cyclic `k`-d tree. -/
theorem kdOrdered_buildKdTree (d : ℕ) (S : Finset (Lex (Fin k → α))) :
    KdOrdered d (buildKdTree d S) := by
  unfold buildKdTree
  induction hcard : S.card using Nat.strong_induction_on generalizing d S with
  | ind n ih =>
    rw [buildKdTreeAux]
    split_ifs with hne
    · set pivot := medianPivot d S hne
      set leftSet := S.filter (fun x ↦ lexLtBool (superKey d x) (superKey d pivot))
      set rightSet := S.filter (fun x ↦ lexLtBool (superKey d pivot) (superKey d x))
      have hpivot : pivot ∈ S := medianPivot_mem d hne
      have hL : leftSet.card < n := hcard ▸
        Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub ↦
          lt_irrefl _ ((lexLtBool_eq_true _ _).mp (Finset.mem_filter.mp (hsub hpivot)).2)⟩
      have hR : rightSet.card < n := hcard ▸
        Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub ↦
          lt_irrefl _ ((lexLtBool_eq_true _ _).mp (Finset.mem_filter.mp (hsub hpivot)).2)⟩
      refine ⟨ih _ hL (d + 1) leftSet rfl, ih _ hR (d + 1) rightSet rfl, ?_, ?_⟩
      · intro x hx
        have hx' : x ∈ leftSet := (kdElements_buildKdTree (d + 1) leftSet) ▸ hx
        exact (lexLtBool_eq_true _ _).mp (Finset.mem_filter.mp hx').2
      · intro x hx
        have hx' : x ∈ rightSet := (kdElements_buildKdTree (d + 1) rightSet) ▸ hx
        exact (lexLtBool_eq_true _ _).mp (Finset.mem_filter.mp hx').2
    · exact trivial

/-- The node count of `buildKdTree d S` equals `S.card`. -/
theorem numNodes_buildKdTree (d : ℕ) (S : Finset (Lex (Fin k → α))) :
    (buildKdTree d S).numNodes = S.card := by
  rw [← card_kdElements (kdOrdered_buildKdTree d S), kdElements_buildKdTree]

private theorem log_half_add_one {n : ℕ} (hn : 2 ≤ n) :
    Nat.log 2 (n / 2) + 1 = Nat.log 2 n := by
  symm
  rw [Nat.log_eq_iff (by omega)]
  have hlo : 2 ^ Nat.log 2 (n / 2) ≤ n / 2 := Nat.pow_log_le_self 2 (by omega)
  have hhi : n / 2 < 2 ^ (Nat.log 2 (n / 2) + 1) :=
    Nat.lt_pow_succ_log_self (by decide) (n / 2)
  constructor
  · rw [pow_succ]; omega
  · rw [pow_succ]; omega

/-- Logarithmic height bound for median-splitting static `k`-d trees: every nonempty balanced
static `k`-d tree on `n` tuples has height at most `Nat.log 2 n + 1`. -/
theorem height_buildKdTree_le (d : ℕ) {S : Finset (Lex (Fin k → α))} (hne : S.Nonempty) :
    (buildKdTree d S).height ≤ Nat.log 2 S.card + 1 := by
  unfold buildKdTree
  induction hcard : S.card using Nat.strong_induction_on generalizing d S with
  | ind n ih =>
    rw [buildKdTreeAux]
    split_ifs
    set pivot := medianPivot d S hne
    set leftSet := S.filter (fun x ↦ lexLtBool (superKey d x) (superKey d pivot))
    set rightSet := S.filter (fun x ↦ lexLtBool (superKey d pivot) (superKey d x))
    have hsplit := card_filter_lt_medianPivot d hne
    have hLle : leftSet.card ≤ S.card / 2 := hsplit.1
    have hRle : rightSet.card ≤ S.card / 2 := hsplit.2
    have hpos : 0 < S.card := hne.card_pos
    have hhalf_lt : S.card / 2 < n := by omega
    have hSub : ∀ (T : Finset (Lex (Fin k → α))), T.card ≤ S.card / 2 →
        (buildKdTreeAux (d + 1) T).height ≤ Nat.log 2 S.card := by
      intro T hTle
      by_cases hTne : T.Nonempty
      · have h1 := ih T.card (lt_of_le_of_lt hTle hhalf_lt) (d + 1) hTne rfl
        have h2 : Nat.log 2 T.card ≤ Nat.log 2 (S.card / 2) := Nat.log_mono_right hTle
        have hge2 : 2 ≤ S.card := by
          have : 1 ≤ T.card := hTne.card_pos
          omega
        have hlog := log_half_add_one hge2
        omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp hTne]
        change (buildKdTree (d + 1) ∅).height ≤ _
        rw [buildKdTree_empty]
        exact Nat.zero_le _
    have hLheight := hSub leftSet hLle
    have hRheight := hSub rightSet hRle
    rw [← hcard]
    simp only [BinaryTree.height]
    exact Nat.succ_le_succ (max_le hLheight hRheight)

/-! ### Single-Tree Insertion and Rebalancing (`main.tex:217`) -/

/-- Insert a tuple `x` into a single `k`-d tree rooted at depth `d` without rebalancing. -/
def kdInsert (d : ℕ) (x : Lex (Fin k → α)) :
    BinaryTree (Lex (Fin k → α)) → BinaryTree (Lex (Fin k → α))
  | .nil => .node x .nil .nil
  | .node a l r =>
      if lexLtBool (superKey d x) (superKey d a) then .node a (kdInsert (d + 1) x l) r
      else if lexLtBool (superKey d a) (superKey d x) then .node a l (kdInsert (d + 1) x r)
      else .node a l r

@[simp]
theorem kdElements_kdInsert (d : ℕ) (x : Lex (Fin k → α)) (t : BinaryTree (Lex (Fin k → α))) :
    kdElements (kdInsert d x t) = Insert.insert x (kdElements t) := by
  induction t generalizing d with
  | nil => simp [kdInsert]
  | node a l r ihl ihr =>
    simp only [kdInsert]
    split_ifs with hxa hax
    · ext y; simp [ihl]; tauto
    · ext y; simp [ihr]; tauto
    · have hEq : x = a := eq_of_not_lexLtBool hxa hax
      subst hEq
      ext y; simp

/-- Single-tree insertion preserves the cyclic `k`-d tree ordering invariant. -/
theorem kdOrdered_kdInsert {d : ℕ} {t : BinaryTree (Lex (Fin k → α))} (ht : KdOrdered d t)
    (x : Lex (Fin k → α)) : KdOrdered d (kdInsert d x t) := by
  induction t generalizing d with
  | nil => simp [kdInsert, KdOrdered]
  | node a l r ihl ihr =>
    obtain ⟨hl, hr, hla, har⟩ := ht
    simp only [kdInsert]
    split_ifs with hxa hax
    · refine ⟨ihl hl, hr, ?_, har⟩
      intro y hy
      rw [kdElements_kdInsert, Finset.mem_insert] at hy
      rcases hy with rfl | hy
      · exact (lexLtBool_eq_true _ _).mp hxa
      · exact hla y hy
    · refine ⟨hl, ihr hr, hla, ?_⟩
      intro y hy
      rw [kdElements_kdInsert, Finset.mem_insert] at hy
      rcases hy with rfl | hy
      · exact (lexLtBool_eq_true _ _).mp hax
      · exact har y hy
    · exact ⟨hl, hr, hla, har⟩

/-- Rebalance a `k`-d tree rooted at depth `d` by rebuilding it as a balanced static `k`-d tree
on the exact same set of tuples (`main.tex:199, 217`). -/
noncomputable def kdRebalance (d : ℕ) (t : BinaryTree (Lex (Fin k → α))) :
    BinaryTree (Lex (Fin k → α)) :=
  buildKdTree d (kdElements t)

@[simp]
theorem kdElements_kdRebalance (d : ℕ) (t : BinaryTree (Lex (Fin k → α))) :
    kdElements (kdRebalance d t) = kdElements t :=
  kdElements_buildKdTree d (kdElements t)

theorem kdOrdered_kdRebalance (d : ℕ) (t : BinaryTree (Lex (Fin k → α))) :
    KdOrdered d (kdRebalance d t) :=
  kdOrdered_buildKdTree d (kdElements t)

theorem numNodes_kdRebalance {d : ℕ} {t : BinaryTree (Lex (Fin k → α))} (ht : KdOrdered d t) :
    (kdRebalance d t).numNodes = t.numNodes := by
  rw [kdRebalance, numNodes_buildKdTree, card_kdElements ht]

theorem height_kdRebalance_le (d : ℕ) {t : BinaryTree (Lex (Fin k → α))}
    (hne : (kdElements t).Nonempty) :
    (kdRebalance d t).height ≤ Nat.log 2 (kdElements t).card + 1 :=
  height_buildKdTree_le d hne

/-! ### Depth-Preserving Static k-d Tree Deletion (`main.tex:159, 199`) -/

/-- Minimum of two tuples under `superKey targetDim`. -/
def superKeyMin (targetDim : ℕ) (x y : Lex (Fin k → α)) : Lex (Fin k → α) :=
  if lexLeBool (superKey targetDim x) (superKey targetDim y) then x else y

/-- Maximum of two tuples under `superKey targetDim`. -/
def superKeyMax (targetDim : ℕ) (x y : Lex (Fin k → α)) : Lex (Fin k → α) :=
  if lexLeBool (superKey targetDim x) (superKey targetDim y) then y else x

private theorem superKeyMin_choice (targetDim : ℕ) (x y : Lex (Fin k → α)) :
    superKeyMin targetDim x y = x ∨ superKeyMin targetDim x y = y := by
  unfold superKeyMin; split_ifs <;> simp

private theorem superKey_superKeyMin_le_left (targetDim : ℕ) (x y : Lex (Fin k → α)) :
    superKey targetDim (superKeyMin targetDim x y) ≤ superKey targetDim x := by
  unfold superKeyMin
  split_ifs with h
  · exact le_rfl
  · have hnot : ¬ (superKey targetDim x ≤ superKey targetDim y) :=
      fun hle ↦ h ((lexLeBool_eq_true _ _).mpr hle)
    exact le_of_lt (lt_of_not_ge hnot)

private theorem superKey_superKeyMin_le_right (targetDim : ℕ) (x y : Lex (Fin k → α)) :
    superKey targetDim (superKeyMin targetDim x y) ≤ superKey targetDim y := by
  unfold superKeyMin
  split_ifs with h
  · exact (lexLeBool_eq_true _ _).mp h
  · exact le_rfl

private theorem superKeyMax_choice (targetDim : ℕ) (x y : Lex (Fin k → α)) :
    superKeyMax targetDim x y = x ∨ superKeyMax targetDim x y = y := by
  unfold superKeyMax; split_ifs <;> simp

private theorem superKey_le_superKeyMax_left (targetDim : ℕ) (x y : Lex (Fin k → α)) :
    superKey targetDim x ≤ superKey targetDim (superKeyMax targetDim x y) := by
  unfold superKeyMax
  split_ifs with h
  · exact (lexLeBool_eq_true _ _).mp h
  · exact le_rfl

private theorem superKey_le_superKeyMax_right (targetDim : ℕ) (x y : Lex (Fin k → α)) :
    superKey targetDim y ≤ superKey targetDim (superKeyMax targetDim x y) := by
  unfold superKeyMax
  split_ifs with h
  · exact le_rfl
  · have hnot : ¬ (superKey targetDim x ≤ superKey targetDim y) :=
      fun hle ↦ h ((lexLeBool_eq_true _ _).mpr hle)
    exact le_of_lt (lt_of_not_ge hnot)

/-- Optional minimum tuple in a `k`-d subtree under `superKey targetDim` (returning `none` iff
the subtree is `.nil`), pruning the right branch whenever `d % k = targetDim % k`. -/
def kdMinOpt (targetDim : ℕ) : (d : ℕ) → BinaryTree (Lex (Fin k → α)) → Option (Lex (Fin k → α))
  | _, .nil => none
  | d, .node a l r =>
      let bestL := match kdMinOpt targetDim (d + 1) l with
        | none => a
        | some ml => superKeyMin targetDim a ml
      if d % k = targetDim % k then some bestL
      else
        match kdMinOpt targetDim (d + 1) r with
        | none => some bestL
        | some mr => some (superKeyMin targetDim bestL mr)

/-- Optional maximum tuple in a `k`-d subtree under `superKey targetDim` (returning `none` iff
the subtree is `.nil`), pruning the left branch whenever `d % k = targetDim % k`. -/
def kdMaxOpt (targetDim : ℕ) : (d : ℕ) → BinaryTree (Lex (Fin k → α)) → Option (Lex (Fin k → α))
  | _, .nil => none
  | d, .node a l r =>
      let bestR := match kdMaxOpt targetDim (d + 1) r with
        | none => a
        | some mr => superKeyMax targetDim a mr
      if d % k = targetDim % k then some bestR
      else
        match kdMaxOpt targetDim (d + 1) l with
        | none => some bestR
        | some ml => some (superKeyMax targetDim bestR ml)

theorem kdMinOpt_eq_none_iff {targetDim d : ℕ} {t : BinaryTree (Lex (Fin k → α))} :
    kdMinOpt targetDim d t = none ↔ t = .nil := by
  cases t with
  | nil => simp [kdMinOpt]
  | node a l r =>
    simp only [kdMinOpt, reduceCtorEq, iff_false]
    split_ifs
    · simp
    · cases kdMinOpt targetDim (d + 1) r <;> simp

theorem kdMaxOpt_eq_none_iff {targetDim d : ℕ} {t : BinaryTree (Lex (Fin k → α))} :
    kdMaxOpt targetDim d t = none ↔ t = .nil := by
  cases t with
  | nil => simp [kdMaxOpt]
  | node a l r =>
    simp only [kdMaxOpt, reduceCtorEq, iff_false]
    split_ifs
    · simp
    · cases kdMaxOpt targetDim (d + 1) l <;> simp

theorem kdMinOpt_mem {targetDim d : ℕ} {t : BinaryTree (Lex (Fin k → α))}
    {m : Lex (Fin k → α)} (hm : kdMinOpt targetDim d t = some m) :
    m ∈ kdElements t := by
  induction t generalizing d m with
  | nil => simp [kdMinOpt] at hm
  | node a l r ihl ihr =>
    simp only [kdMinOpt] at hm
    have hbestL :
        (match kdMinOpt targetDim (d + 1) l with
          | none => a
          | some ml => superKeyMin targetDim a ml) ∈ kdElements (.node a l r) := by
      cases hL : kdMinOpt targetDim (d + 1) l with
      | none => exact mem_kdElements_node.mpr (Or.inl rfl)
      | some ml =>
        dsimp only
        rcases superKeyMin_choice targetDim a ml with h | h
        · rw [h]; exact mem_kdElements_node.mpr (Or.inl rfl)
        · rw [h]; exact mem_kdElements_node.mpr (Or.inr (Or.inl (ihl hL)))
    split_ifs at hm
    · exact Option.some.inj hm ▸ hbestL
    · cases hR : kdMinOpt targetDim (d + 1) r with
      | none =>
        rw [hR] at hm
        exact Option.some.inj hm ▸ hbestL
      | some mr =>
        rw [hR] at hm
        rw [← Option.some.inj hm]
        rcases superKeyMin_choice targetDim _ mr with h | h
        · rw [h]; exact hbestL
        · rw [h]; exact mem_kdElements_node.mpr (Or.inr (Or.inr (ihr hR)))

theorem kdMinOpt_le {targetDim d : ℕ} {t : BinaryTree (Lex (Fin k → α))} (ho : KdOrdered d t)
    {m : Lex (Fin k → α)} (hm : kdMinOpt targetDim d t = some m)
    {y : Lex (Fin k → α)} (hy : y ∈ kdElements t) :
    superKey targetDim m ≤ superKey targetDim y := by
  induction t generalizing d m y with
  | nil => simp [kdMinOpt] at hm
  | node a l r ihl ihr =>
    obtain ⟨hol, hor, _, har⟩ := ho
    simp only [kdMinOpt] at hm
    set bestL := match kdMinOpt targetDim (d + 1) l with
      | none => a
      | some ml => superKeyMin targetDim a ml
    have hbestL_a : superKey targetDim bestL ≤ superKey targetDim a := by
      dsimp only [bestL]
      cases kdMinOpt targetDim (d + 1) l with
      | none => exact le_rfl
      | some ml => exact superKey_superKeyMin_le_left targetDim a ml
    have hbestL_l : ∀ z ∈ kdElements l, superKey targetDim bestL ≤ superKey targetDim z := by
      intro z hz
      dsimp only [bestL]
      cases hL : kdMinOpt targetDim (d + 1) l with
      | none =>
        have hlNil : l = .nil := kdMinOpt_eq_none_iff.mp hL
        subst hlNil; simp at hz
      | some ml =>
        exact (superKey_superKeyMin_le_right targetDim a ml).trans (ihl hol hL hz)
    split_ifs at hm with hmod
    · rw [← Option.some.inj hm]
      rw [mem_kdElements_node] at hy
      rcases hy with rfl | hyl | hyr
      · exact hbestL_a
      · exact hbestL_l y hyl
      · have hlt : superKey d a < superKey d y := har y hyr
        rw [← superKey_mod d a, ← superKey_mod d y, hmod,
          superKey_mod targetDim a, superKey_mod targetDim y] at hlt
        exact hbestL_a.trans (le_of_lt hlt)
    · cases hR : kdMinOpt targetDim (d + 1) r with
      | none =>
        rw [hR] at hm
        rw [← Option.some.inj hm]
        rw [mem_kdElements_node] at hy
        rcases hy with rfl | hyl | hyr
        · exact hbestL_a
        · exact hbestL_l y hyl
        · have hrNil : r = .nil := kdMinOpt_eq_none_iff.mp hR
          subst hrNil; simp at hyr
      | some mr =>
        rw [hR] at hm
        rw [← Option.some.inj hm]
        rw [mem_kdElements_node] at hy
        rcases hy with rfl | hyl | hyr
        · exact (superKey_superKeyMin_le_left targetDim bestL mr).trans hbestL_a
        · exact (superKey_superKeyMin_le_left targetDim bestL mr).trans (hbestL_l y hyl)
        · exact (superKey_superKeyMin_le_right targetDim bestL mr).trans (ihr hor hR hyr)

theorem kdMaxOpt_mem {targetDim d : ℕ} {t : BinaryTree (Lex (Fin k → α))}
    {m : Lex (Fin k → α)} (hm : kdMaxOpt targetDim d t = some m) :
    m ∈ kdElements t := by
  induction t generalizing d m with
  | nil => simp [kdMaxOpt] at hm
  | node a l r ihl ihr =>
    simp only [kdMaxOpt] at hm
    have hbestR :
        (match kdMaxOpt targetDim (d + 1) r with
          | none => a
          | some mr => superKeyMax targetDim a mr) ∈ kdElements (.node a l r) := by
      cases hR : kdMaxOpt targetDim (d + 1) r with
      | none => exact mem_kdElements_node.mpr (Or.inl rfl)
      | some mr =>
        dsimp only
        rcases superKeyMax_choice targetDim a mr with h | h
        · rw [h]; exact mem_kdElements_node.mpr (Or.inl rfl)
        · rw [h]; exact mem_kdElements_node.mpr (Or.inr (Or.inr (ihr hR)))
    split_ifs at hm
    · exact Option.some.inj hm ▸ hbestR
    · cases hL : kdMaxOpt targetDim (d + 1) l with
      | none =>
        rw [hL] at hm
        exact Option.some.inj hm ▸ hbestR
      | some ml =>
        rw [hL] at hm
        rw [← Option.some.inj hm]
        rcases superKeyMax_choice targetDim _ ml with h | h
        · rw [h]; exact hbestR
        · rw [h]; exact mem_kdElements_node.mpr (Or.inr (Or.inl (ihl hL)))

theorem le_kdMaxOpt {targetDim d : ℕ} {t : BinaryTree (Lex (Fin k → α))} (ho : KdOrdered d t)
    {m : Lex (Fin k → α)} (hm : kdMaxOpt targetDim d t = some m)
    {y : Lex (Fin k → α)} (hy : y ∈ kdElements t) :
    superKey targetDim y ≤ superKey targetDim m := by
  induction t generalizing d m y with
  | nil => simp [kdMaxOpt] at hm
  | node a l r ihl ihr =>
    obtain ⟨hol, hor, hla, _⟩ := ho
    simp only [kdMaxOpt] at hm
    set bestR := match kdMaxOpt targetDim (d + 1) r with
      | none => a
      | some mr => superKeyMax targetDim a mr
    have ha_bestR : superKey targetDim a ≤ superKey targetDim bestR := by
      dsimp only [bestR]
      cases kdMaxOpt targetDim (d + 1) r with
      | none => exact le_rfl
      | some mr => exact superKey_le_superKeyMax_left targetDim a mr
    have hr_bestR : ∀ z ∈ kdElements r, superKey targetDim z ≤ superKey targetDim bestR := by
      intro z hz
      dsimp only [bestR]
      cases hR : kdMaxOpt targetDim (d + 1) r with
      | none =>
        have hrNil : r = .nil := kdMaxOpt_eq_none_iff.mp hR
        subst hrNil; simp at hz
      | some mr =>
        exact (ihr hor hR hz).trans (superKey_le_superKeyMax_right targetDim a mr)
    split_ifs at hm with hmod
    · rw [← Option.some.inj hm]
      rw [mem_kdElements_node] at hy
      rcases hy with rfl | hyl | hyr
      · exact ha_bestR
      · have hlt : superKey d y < superKey d a := hla y hyl
        rw [← superKey_mod d y, ← superKey_mod d a, hmod,
          superKey_mod targetDim y, superKey_mod targetDim a] at hlt
        exact (le_of_lt hlt).trans ha_bestR
      · exact hr_bestR y hyr
    · cases hL : kdMaxOpt targetDim (d + 1) l with
      | none =>
        rw [hL] at hm
        rw [← Option.some.inj hm]
        rw [mem_kdElements_node] at hy
        rcases hy with rfl | hyl | hyr
        · exact ha_bestR
        · have hlNil : l = .nil := kdMaxOpt_eq_none_iff.mp hL
          subst hlNil; simp at hyl
        · exact hr_bestR y hyr
      | some ml =>
        rw [hL] at hm
        rw [← Option.some.inj hm]
        rw [mem_kdElements_node] at hy
        rcases hy with rfl | hyl | hyr
        · exact ha_bestR.trans (superKey_le_superKeyMax_left targetDim bestR ml)
        · exact (ihl hol hL hyl).trans (superKey_le_superKeyMax_right targetDim bestR ml)
        · exact (hr_bestR y hyr).trans (superKey_le_superKeyMax_left targetDim bestR ml)

/-- Depth-preserving deletion of a tuple `x` from a static `k`-d tree rooted at depth `d`:
replaces an internal match by the `superKey d`-minimum of its right subtree (or, if the right
subtree is empty, the `superKey d`-maximum of its left subtree) and deletes that replacement
recursively (`main.tex:159, 199`). -/
def kdDelete (d : ℕ) (x : Lex (Fin k → α)) :
    BinaryTree (Lex (Fin k → α)) → BinaryTree (Lex (Fin k → α))
  | .nil => .nil
  | .node a l r =>
      if lexLtBool (superKey d x) (superKey d a) then .node a (kdDelete (d + 1) x l) r
      else if lexLtBool (superKey d a) (superKey d x) then .node a l (kdDelete (d + 1) x r)
      else
        match kdMinOpt d (d + 1) r with
        | some m => .node m l (kdDelete (d + 1) m r)
        | none =>
            match kdMaxOpt d (d + 1) l with
            | some m => .node m (kdDelete (d + 1) m l) .nil
            | none => .nil
termination_by t => t.numNodes
decreasing_by
  all_goals simp [BinaryTree.numNodes]; omega

/-- Deleting `x` from an ordered `k`-d tree removes `x` and leaves all other tuples intact. -/
theorem kdElements_kdDelete {d : ℕ} {t : BinaryTree (Lex (Fin k → α))} (ht : KdOrdered d t)
    (x : Lex (Fin k → α)) : kdElements (kdDelete d x t) = (kdElements t).erase x := by
  induction hn : t.numNodes using Nat.strong_induction_on generalizing d x t with
  | ind n ih =>
    cases t with
    | nil => simp [kdDelete]
    | node a l r =>
      obtain ⟨hl, hr, hla, har⟩ := ht
      have hLlt : l.numNodes < n := by simp [BinaryTree.numNodes] at hn; omega
      have hRlt : r.numNodes < n := by simp [BinaryTree.numNodes] at hn; omega
      rw [kdDelete]
      split_ifs with hxa hax
      · have hxa' : superKey d x < superKey d a := (lexLtBool_eq_true _ _).mp hxa
        have hxr : x ∉ kdElements r := fun hx ↦
          lt_irrefl _ (lt_trans hxa' (har x hx))
        have hne : a ≠ x := fun h ↦ lt_irrefl _ (h ▸ hxa')
        rw [kdElements_node, ih _ hLlt hl x rfl, kdElements_node,
          Finset.erase_insert_of_ne hne, Finset.erase_union_distrib,
          Finset.erase_eq_of_notMem hxr]
      · have hax' : superKey d a < superKey d x := (lexLtBool_eq_true _ _).mp hax
        have hxl : x ∉ kdElements l := fun hx ↦
          lt_irrefl _ (lt_trans (hla x hx) hax')
        have hne : a ≠ x := fun h ↦ lt_irrefl _ (h ▸ hax')
        rw [kdElements_node, ih _ hRlt hr x rfl, kdElements_node,
          Finset.erase_insert_of_ne hne, Finset.erase_union_distrib,
          Finset.erase_eq_of_notMem hxl]
      · have hEq : x = a := eq_of_not_lexLtBool hxa hax
        subst hEq
        have hx_not : x ∉ kdElements l ∪ kdElements r :=
          KdOrdered.notMem_elements_union ⟨hl, hr, hla, har⟩
        rw [kdElements_node, Finset.erase_insert hx_not]
        cases hmin : kdMinOpt d (d + 1) r with
        | some m =>
          have hm : m ∈ kdElements r := kdMinOpt_mem hmin
          rw [kdElements_node, ih _ hRlt hr m rfl]
          ext y
          simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_erase]
          constructor
          · rintro (rfl | hyl | ⟨_, hyr⟩)
            · exact Or.inr hm
            · exact Or.inl hyl
            · exact Or.inr hyr
          · rintro (hyl | hyr)
            · exact Or.inr (Or.inl hyl)
            · by_cases hym : y = m
              · exact Or.inl hym
              · exact Or.inr (Or.inr ⟨hym, hyr⟩)
        | none =>
          have hrNil : r = .nil := kdMinOpt_eq_none_iff.mp hmin
          subst hrNil
          cases hmax : kdMaxOpt d (d + 1) l with
          | some m =>
            have hm : m ∈ kdElements l := kdMaxOpt_mem hmax
            rw [kdElements_node, ih _ hLlt hl m rfl]
            ext y
            simp only [kdElements_nil, Finset.union_empty, Finset.mem_insert, Finset.mem_erase]
            constructor
            · rintro (rfl | ⟨_, hyl⟩)
              · exact hm
              · exact hyl
            · intro hyl
              by_cases hym : y = m
              · exact Or.inl hym
              · exact Or.inr ⟨hym, hyl⟩
          | none =>
            have hlNil : l = .nil := kdMaxOpt_eq_none_iff.mp hmax
            subst hlNil
            simp

/-- Depth-preserving `k`-d tree deletion preserves the cyclic `k`-d tree ordering invariant. -/
theorem kdOrdered_kdDelete {d : ℕ} {t : BinaryTree (Lex (Fin k → α))} (ht : KdOrdered d t)
    (x : Lex (Fin k → α)) : KdOrdered d (kdDelete d x t) := by
  induction hn : t.numNodes using Nat.strong_induction_on generalizing d x t with
  | ind n ih =>
    cases t with
    | nil => simp [kdDelete]
    | node a l r =>
      obtain ⟨hl, hr, hla, har⟩ := ht
      have hLlt : l.numNodes < n := by simp [BinaryTree.numNodes] at hn; omega
      have hRlt : r.numNodes < n := by simp [BinaryTree.numNodes] at hn; omega
      rw [kdDelete]
      split_ifs with hxa hax
      · refine ⟨ih _ hLlt hl x rfl, hr, ?_, har⟩
        intro y hy
        rw [kdElements_kdDelete hl x] at hy
        exact hla y (Finset.mem_of_mem_erase hy)
      · refine ⟨hl, ih _ hRlt hr x rfl, hla, ?_⟩
        intro y hy
        rw [kdElements_kdDelete hr x] at hy
        exact har y (Finset.mem_of_mem_erase hy)
      · cases hmin : kdMinOpt d (d + 1) r with
        | some m =>
          have hm : m ∈ kdElements r := kdMinOpt_mem hmin
          refine ⟨hl, ih _ hRlt hr m rfl, ?_, ?_⟩
          · intro y hy
            exact superKeyLt_trans (hla y hy) (har m hm)
          · intro y hy
            rw [kdElements_kdDelete hr m] at hy
            obtain ⟨hym, hyr⟩ := Finset.mem_erase.mp hy
            have hle : superKey d m ≤ superKey d y := kdMinOpt_le hr hmin hyr
            exact lt_of_le_of_ne hle (fun heq ↦ hym ((superKey_injective d heq).symm))
        | none =>
          cases hmax : kdMaxOpt d (d + 1) l with
          | some m =>
            refine ⟨ih _ hLlt hl m rfl, trivial, ?_, ?_⟩
            · intro y hy
              rw [kdElements_kdDelete hl m] at hy
              obtain ⟨hym, hyl⟩ := Finset.mem_erase.mp hy
              have hle : superKey d y ≤ superKey d m := le_kdMaxOpt hl hmax hyl
              exact lt_of_le_of_ne hle (fun heq ↦ hym (superKey_injective d heq))
            · intro y hy; simp at hy
          | none => exact trivial

/-- Deleting a present tuple decreases `numNodes` by exactly `1`. -/
theorem numNodes_kdDelete_of_mem {d : ℕ} {t : BinaryTree (Lex (Fin k → α))} (ht : KdOrdered d t)
    {x : Lex (Fin k → α)} (hx : x ∈ kdElements t) :
    (kdDelete d x t).numNodes = t.numNodes - 1 := by
  rw [← card_kdElements (kdOrdered_kdDelete ht x), kdElements_kdDelete ht x,
    Finset.card_erase_of_mem hx, card_kdElements ht]

/-- Deletion from a static `k`-d tree can only decrease, never increase, the height (depth)
of the tree (`main.tex:199`). -/
theorem height_kdDelete_le (d : ℕ) (x : Lex (Fin k → α)) (t : BinaryTree (Lex (Fin k → α))) :
    (kdDelete d x t).height ≤ t.height := by
  induction hn : t.numNodes using Nat.strong_induction_on generalizing d x t with
  | ind n ih =>
    cases t with
    | nil => simp [kdDelete]
    | node a l r =>
      have hLlt : l.numNodes < n := by simp [BinaryTree.numNodes] at hn; omega
      have hRlt : r.numNodes < n := by simp [BinaryTree.numNodes] at hn; omega
      rw [kdDelete]
      simp only [BinaryTree.height]
      split_ifs
      · have h := ih _ hLlt (d + 1) x l rfl
        simp only [BinaryTree.height]
        omega
      · have h := ih _ hRlt (d + 1) x r rfl
        simp only [BinaryTree.height]
        omega
      · cases kdMinOpt d (d + 1) r with
        | some m =>
          have h := ih _ hRlt (d + 1) m r rfl
          simp only [BinaryTree.height]
          omega
        | none =>
          cases kdMaxOpt d (d + 1) l with
          | some m =>
            have h := ih _ hLlt (d + 1) m l rfl
            simp only [BinaryTree.height]
            omega
          | none =>
            simp [BinaryTree.height]

end StaticKdTree

end Papers.arxiv_2607_22764
