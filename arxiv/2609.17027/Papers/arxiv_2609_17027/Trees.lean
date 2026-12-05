module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Junjie Liao,
"Palindromic Length in Free Groups: Reflections, Noncrossing Matchings, and Catalan Forms",
arXiv:2609.17027v1 (2026-09-15), https://arxiv.org/abs/2609.17027v1.
Original paper copyright (c) 2026 Junjie Liao, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author or licensor is implied.
See README.md. -/

public import Mathlib.Combinatorics.Enumerative.Catalan.Tree
public import Mathlib.Data.Fintype.Sum
public import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# Ordered Full Binary Trees, Contour Words, and Catalan Word Templates

This module develops the combinatorial tree and word-template infrastructure for the Catalan
normal-form theory of palindromic length in free groups, under standard Lean axioms.

Ordered full binary trees with `k` leaves are represented on Mathlib's canonical carrier
`BinaryTree Unit` (where `BinaryTree.nil` is a single leaf and `BinaryTree.node () l r` is an
internal binary branch). On top of `BinaryTree Unit`, we construct:

1. Leaf counting (`leafCount`), leaf and internal vertex index types (`LeafVertex`,
   `InternalVertex`), subtree addresses (`TreeVertex`), and the Catalan enumeration formulas
   relating `k`-leaf trees to `catalan (k - 1)` and `(2 * k - 2).choose (k - 1) / k`.
2. Literal Coxeter contour words (`coxeterContourWord`) and subtree contour words
   (`coxeterSubtreeWord`), proving contiguous-infix preservation of chain conditions and the mod-2
   subtree length-parity law when all leaf words have odd length.
3. Multi-way ordered contour trees (`MultiContour`) and their literal binary refinement into
   ordered full binary trees via empty boundary words on inserted binary nodes.
4. Free-word palindromes (`IsPalindromeWord`), parity-dependent boundary return words
   (`returnWord`), literal Catalan word templates (`catalanTemplateWord`, `IsCatalanInstance`),
   empty assignments, cherry `(+2)` leaf padding (`cherryPad`), and the explicit template
   classifications for `k = 1, 2, 3, 4` leaves, culminating in Frid's five four-palindrome forms
   (`IsFridFourForm`).

## Main declarations

* `leafCount`: number of leaves of an ordered full binary tree `BinaryTree Unit`.
* `mem_treesOfNumNodesEq_iff_leafCount`: membership in `BinaryTree.treesOfNumNodesEq (k - 1)`
  characterized by `leafCount T = k` for `1 ≤ k`.
* `card_treesOfLeafCount_eq_catalan`, `mul_catalan_pred_eq_choose`, `catalan_pred_eq_choose_div`:
  Catalan enumeration formulas for `k`-leaf full binary trees.
* `LeafVertex`, `InternalVertex`, `TreeVertex`: typed leaf indices, internal branch indices, and
  subtree addresses of a `BinaryTree Unit`.
* `coxeterContourWord`, `coxeterSubtreeWord`: literal recursive contour word of a labeled binary
  tree and of the subtree rooted at a vertex.
* `coxeterContourWord_length_mod_two`, `coxeterSubtreeWord_length_mod_two`: parity of a contour
  subtree word equals its leaf count modulo `2` whenever every leaf carries an odd-length word.
* `MultiContour`, `MultiContour.exists_binary_refinement`: multi-way contour trees and literal
  letter-for-letter binary refinement preserving leaf count and leaf palindromes.
* `IsPalindromeWord`: freely reduced words invariant under reversal.
* `returnWord`: parity-dependent return operation sending `A` to `FreeGroup.invRev A` for even `r`
  and `A.reverse` for odd `r`.
* `catalanTemplateWord`, `IsCatalanInstance`: literal Catalan template evaluation and literal
  template-instance predicate.
* `cherryPad`, `IsCatalanInstance.cherryPad`, `IsCatalanInstance.exists_pad_even`: `(+2)`-leaf
  cherry padding preserving literal Catalan template instances.
* `fridForm1`, `fridForm2`, `fridForm3`, `fridForm4`, `fridForm5`, `IsFridFourForm`: Frid's five
  four-leaf word forms.
* `treesOfNumNodesEq_three_card`, `exists_mem_treesOfNumNodesEq_three_isCatalanInstance_iff`,
  `exists_leafCount_eq_four_isCatalanInstance_iff`: exact equivalence between `4`-leaf Catalan
  template instances and Frid's five forms, alongside the `k = 1, 2, 3` specializations
  `exists_mem_treesOfNumNodesEq_zero_isCatalanInstance_iff`,
  `exists_mem_treesOfNumNodesEq_one_isCatalanInstance_iff`, and
  `exists_mem_treesOfNumNodesEq_two_isCatalanInstance_iff`.

## Source correspondence

Source: Junjie Liao, `arXiv:2609.17027v1` (2026-09-15).

* Section 2 (palindrome words): `IsPalindromeWord`.
* Section 4, Proposition 4.4 (`prop:contour`, binary refinement step):
  `MultiContour`, `MultiContour.WellFormed`, `MultiContour.exists_binary_refinement`.
* Section 5, return-word definition (`\rho_r(A)`): `returnWord`.
* Section 5, Lemma 5.5 (`lem:subtree-parity`, `eq:leaf-parity`):
  `coxeterContourWord_length_mod_two`, `coxeterSubtreeWord_length_mod_two`.
* Section 5, Eq. (`eq:catalan-template`) and literal instances:
  `catalanTemplateWord`, `IsCatalanInstance`, `isCatalanInstance_node_iff`.
* Section 6, first templates (`k = 1, 2, 3`), Theorem 6.3 (`thm:catalan` Catalan count, empty
  assignment, and cherry padding): `card_treesOfLeafCount_eq_catalan`,
  `mul_catalan_pred_eq_choose`, `catalan_pred_eq_choose_div`, `catalanTemplateWord_empty`,
  `isCatalanInstance_nil`, `cherryPad`, `IsCatalanInstance.cherryPad`,
  `IsCatalanInstance.exists_pad_even`, `exists_mem_treesOfNumNodesEq_zero_isCatalanInstance_iff`,
  `exists_mem_treesOfNumNodesEq_one_isCatalanInstance_iff`,
  `exists_mem_treesOfNumNodesEq_two_isCatalanInstance_iff`.
* Section 7, five four-leaf shapes and Corollary 7.1 (`cor:frid` template classification):
  `fridForm1`–`fridForm5`, `IsFridFourForm`, `treesOfNumNodesEq_three_card`,
  `exists_mem_treesOfNumNodesEq_three_isCatalanInstance_iff`,
  `exists_leafCount_eq_four_isCatalanInstance_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_17027

open BinaryTree

/-! ### 1. Leaf counts and Catalan enumeration on `BinaryTree Unit` -/

/-- Number of leaves of an ordered full binary tree `BinaryTree Unit`, where `nil` is a single leaf
and `node u l r` has `leafCount l + leafCount r` leaves. -/
def leafCount : BinaryTree Unit → ℕ
  | nil => 1
  | node _ l r => leafCount l + leafCount r

/-- Defining recursion for `leafCount`. -/
theorem leafCount_def (T : BinaryTree Unit) :
    leafCount T = match T with | nil => 1 | node _ l r => leafCount l + leafCount r := by
  cases T <;> rfl

@[simp, grind =]
theorem leafCount_nil : leafCount (nil : BinaryTree Unit) = 1 := by rfl

@[simp, grind =]
theorem leafCount_node (u : Unit) (l r : BinaryTree Unit) :
    leafCount (node u l r) = leafCount l + leafCount r := by rfl

/-- `leafCount` agrees with `BinaryTree.numLeaves`. -/
theorem leafCount_eq_numLeaves (T : BinaryTree Unit) : leafCount T = T.numLeaves := by
  induction T with
  | nil => rfl
  | node _ l r ihl ihr => simp [ihl, ihr]

/-- Every ordered full binary tree has at least one leaf. -/
theorem leafCount_pos (T : BinaryTree Unit) : 0 < leafCount T := by
  rw [leafCount_eq_numLeaves]
  exact T.numLeaves_pos

/-- The leaf count of an ordered full binary tree is never zero. -/
theorem leafCount_ne_zero (T : BinaryTree Unit) : leafCount T ≠ 0 :=
  (leafCount_pos T).ne'

/-- An ordered full binary tree with `n` internal nodes has `n + 1` leaves. -/
theorem leafCount_eq_numNodes_add_one (T : BinaryTree Unit) :
    leafCount T = T.numNodes + 1 := by
  rw [leafCount_eq_numLeaves]
  exact T.numLeaves_eq_numNodes_succ

/-- The number of internal nodes of an ordered full binary tree is one less than its leaf count. -/
theorem numNodes_eq_leafCount_sub_one (T : BinaryTree Unit) :
    T.numNodes = leafCount T - 1 := by
  rw [leafCount_eq_numNodes_add_one]
  omega

/-- An ordered full binary tree has exactly one leaf if and only if it is `nil`. -/
@[simp, grind =]
theorem leafCount_eq_one_iff {T : BinaryTree Unit} : leafCount T = 1 ↔ T = nil := by
  cases T with
  | nil => simp
  | node u l r =>
    have hl := leafCount_pos l
    have hr := leafCount_pos r
    simp only [leafCount_node, reduceCtorEq, iff_false]
    omega

/-- For `1 ≤ k`, an ordered full binary tree belongs to `treesOfNumNodesEq (k - 1)` if and only if
it has `k` leaves. -/
theorem mem_treesOfNumNodesEq_iff_leafCount {T : BinaryTree Unit} {k : ℕ} (hk : 1 ≤ k) :
    T ∈ treesOfNumNodesEq (k - 1) ↔ leafCount T = k := by
  rw [mem_treesOfNumNodesEq, leafCount_eq_numNodes_add_one]
  omega

/-- The number of ordered full binary trees with `k - 1` internal nodes (equivalently `k` leaves
when `1 ≤ k`) equals `catalan (k - 1)`. -/
theorem card_treesOfLeafCount_eq_catalan {k : ℕ} :
    (treesOfNumNodesEq (k - 1)).card = catalan (k - 1) :=
  treesOfNumNodesEq_card_eq_catalan (k - 1)

/-- For `1 ≤ k`, `catalan (k - 1) * k` equals the central binomial coefficient
`(2 * k - 2).choose (k - 1)`. -/
theorem mul_catalan_pred_eq_choose {k : ℕ} (hk : 1 ≤ k) :
    catalan (k - 1) * k = (2 * k - 2).choose (k - 1) := by
  have hk1 : k - 1 + 1 = k := by omega
  have hk2 : 2 * (k - 1) = 2 * k - 2 := by omega
  calc
    catalan (k - 1) * k = (k - 1 + 1) * catalan (k - 1) := by rw [hk1, Nat.mul_comm]
    _ = (k - 1).centralBinom := succ_mul_catalan_eq_centralBinom (k - 1)
    _ = (2 * k - 2).choose (k - 1) := by rw [Nat.centralBinom_eq_two_mul_choose, hk2]

/-- For `1 ≤ k`, the Catalan number `catalan (k - 1)` is given explicitly by
`(2 * k - 2).choose (k - 1) / k`. -/
theorem catalan_pred_eq_choose_div {k : ℕ} (hk : 1 ≤ k) :
    catalan (k - 1) = (2 * k - 2).choose (k - 1) / k := by
  have hk1 : k - 1 + 1 = k := by omega
  have hk2 : 2 * (k - 1) = 2 * k - 2 := by omega
  rw [catalan_eq_centralBinom_div, Nat.centralBinom_eq_two_mul_choose, hk1, hk2]

/-! ### 2. Leaf vertices, internal vertices, and subtree addresses -/

/-- Type of leaf vertices of an ordered full binary tree `T : BinaryTree Unit`, ordered from left
to right as iterated binary sums of `Unit`. -/
@[expose, reducible]
def LeafVertex : BinaryTree Unit → Type
  | nil => Unit
  | node _ l r => LeafVertex l ⊕ LeafVertex r

/-- Finite-type structure on `LeafVertex T`. -/
@[reducible]
instance instFintypeLeafVertex : (T : BinaryTree Unit) → Fintype (LeafVertex T)
  | nil => inferInstanceAs (Fintype Unit)
  | node _ l r => @instFintypeSum _ _ (instFintypeLeafVertex l) (instFintypeLeafVertex r)

/-- Decidable equality on `LeafVertex T`. -/
instance instDecidableEqLeafVertex : (T : BinaryTree Unit) → DecidableEq (LeafVertex T)
  | nil => inferInstanceAs (DecidableEq Unit)
  | node _ l r =>
    let _ := instDecidableEqLeafVertex l
    let _ := instDecidableEqLeafVertex r
    inferInstanceAs (DecidableEq (LeafVertex l ⊕ LeafVertex r))

/-- The cardinality of `LeafVertex T` equals `leafCount T`. -/
theorem card_leafVertex (T : BinaryTree Unit) : Fintype.card (LeafVertex T) = leafCount T := by
  induction T with
  | nil =>
    exact Fintype.card_unit
  | node _ l r ihl ihr =>
    rw [leafCount_node, ← ihl, ← ihr]
    exact Fintype.card_sum

/-- Type of internal branch vertices of an ordered full binary tree `T : BinaryTree Unit`, ordered
in preorder with the root as `Sum.inl ()`. -/
@[expose, reducible]
def InternalVertex : BinaryTree Unit → Type
  | nil => Empty
  | node _ l r => Unit ⊕ InternalVertex l ⊕ InternalVertex r

/-- Finite-type structure on `InternalVertex T`. -/
@[reducible]
instance instFintypeInternalVertex : (T : BinaryTree Unit) → Fintype (InternalVertex T)
  | nil => inferInstanceAs (Fintype Empty)
  | node _ l r =>
    @instFintypeSum Unit _ inferInstance
      (@instFintypeSum _ _ (instFintypeInternalVertex l) (instFintypeInternalVertex r))

/-- Decidable equality on `InternalVertex T`. -/
instance instDecidableEqInternalVertex : (T : BinaryTree Unit) → DecidableEq (InternalVertex T)
  | nil => inferInstanceAs (DecidableEq Empty)
  | node _ l r =>
    let _ := instDecidableEqInternalVertex l
    let _ := instDecidableEqInternalVertex r
    inferInstanceAs (DecidableEq (Unit ⊕ InternalVertex l ⊕ InternalVertex r))

/-- The cardinality of `InternalVertex T` equals `T.numNodes`. -/
theorem card_internalVertex (T : BinaryTree Unit) :
    Fintype.card (InternalVertex T) = T.numNodes := by
  induction T with
  | nil =>
    exact Fintype.card_eq_zero
  | node _ l r ihl ihr =>
    change Fintype.card (Unit ⊕ InternalVertex l ⊕ InternalVertex r) =
      l.numNodes + r.numNodes + 1
    rw [Fintype.card_sum, Fintype.card_unit, Fintype.card_sum, ihl, ihr]
    omega

/-- Address of a vertex (either leaf or internal) inside an ordered full binary tree `T`, recording
the path from the root to that vertex. -/
inductive TreeVertex : BinaryTree Unit → Type
  | root {T : BinaryTree Unit} : TreeVertex T
  | left {l r : BinaryTree Unit} : TreeVertex l → TreeVertex (BinaryTree.node () l r)
  | right {l r : BinaryTree Unit} : TreeVertex r → TreeVertex (BinaryTree.node () l r)
  deriving DecidableEq

namespace TreeVertex

/-- The subtree of `T` rooted at the vertex `z : TreeVertex T`. -/
@[expose]
def subtree {T : BinaryTree Unit} : TreeVertex T → BinaryTree Unit
  | .root => T
  | .left z => z.subtree
  | .right z => z.subtree

/-- Defining equations for `TreeVertex.subtree`. -/
theorem subtree_def {T : BinaryTree Unit} (z : TreeVertex T) :
    z.subtree = match z with | .root => T | .left z' => z'.subtree | .right z' => z'.subtree := by
  cases z <;> rfl

@[simp, grind =]
theorem subtree_root (T : BinaryTree Unit) : (root : TreeVertex T).subtree = T := rfl

@[simp, grind =]
theorem subtree_left {l r : BinaryTree Unit} (z : TreeVertex l) :
    (left z : TreeVertex (node () l r)).subtree = z.subtree := rfl

@[simp, grind =]
theorem subtree_right {l r : BinaryTree Unit} (z : TreeVertex r) :
    (right z : TreeVertex (node () l r)).subtree = z.subtree := rfl

/-- Restrict an internal-vertex labeling of `T` to the subtree rooted at `z`. -/
@[expose]
def restrictInternal {α : Type*} {T : BinaryTree Unit} :
    (z : TreeVertex T) → (InternalVertex T → α) → (InternalVertex z.subtree → α)
  | .root, U => U
  | .left z, U => z.restrictInternal (fun x ↦ U (Sum.inr (Sum.inl x)))
  | .right z, U => z.restrictInternal (fun x ↦ U (Sum.inr (Sum.inr x)))

/-- Defining recursion for `TreeVertex.restrictInternal`. -/
theorem restrictInternal_def {α : Type*} {T : BinaryTree Unit}
    (z : TreeVertex T) (U : InternalVertex T → α) :
    z.restrictInternal U = match z with
      | .root => U
      | .left z' => z'.restrictInternal (fun x ↦ U (Sum.inr (Sum.inl x)))
      | .right z' => z'.restrictInternal (fun x ↦ U (Sum.inr (Sum.inr x))) := by
  cases z <;> rfl

@[simp, grind =]
theorem restrictInternal_root {α : Type*} {T : BinaryTree Unit} (U : InternalVertex T → α) :
    (root : TreeVertex T).restrictInternal U = U := rfl

@[simp, grind =]
theorem restrictInternal_left {α : Type*} {l r : BinaryTree Unit}
    (z : TreeVertex l) (U : InternalVertex (node () l r) → α) :
    (left z : TreeVertex (node () l r)).restrictInternal U =
      z.restrictInternal (fun x ↦ U (Sum.inr (Sum.inl x))) := rfl

@[simp, grind =]
theorem restrictInternal_right {α : Type*} {l r : BinaryTree Unit}
    (z : TreeVertex r) (U : InternalVertex (node () l r) → α) :
    (right z : TreeVertex (node () l r)).restrictInternal U =
      z.restrictInternal (fun x ↦ U (Sum.inr (Sum.inr x))) := rfl

/-- Restrict a leaf-vertex labeling of `T` to the subtree rooted at `z`. -/
@[expose]
def restrictLeaf {α : Type*} {T : BinaryTree Unit} :
    (z : TreeVertex T) → (LeafVertex T → α) → (LeafVertex z.subtree → α)
  | .root, Q => Q
  | .left z, Q => z.restrictLeaf (fun x ↦ Q (Sum.inl x))
  | .right z, Q => z.restrictLeaf (fun x ↦ Q (Sum.inr x))

/-- Defining recursion for `TreeVertex.restrictLeaf`. -/
theorem restrictLeaf_def {α : Type*} {T : BinaryTree Unit}
    (z : TreeVertex T) (Q : LeafVertex T → α) :
    z.restrictLeaf Q = match z with
      | .root => Q
      | .left z' => z'.restrictLeaf (fun x ↦ Q (Sum.inl x))
      | .right z' => z'.restrictLeaf (fun x ↦ Q (Sum.inr x)) := by
  cases z <;> rfl

@[simp, grind =]
theorem restrictLeaf_root {α : Type*} {T : BinaryTree Unit} (Q : LeafVertex T → α) :
    (root : TreeVertex T).restrictLeaf Q = Q := rfl

@[simp, grind =]
theorem restrictLeaf_left {α : Type*} {l r : BinaryTree Unit}
    (z : TreeVertex l) (Q : LeafVertex (node () l r) → α) :
    (left z : TreeVertex (node () l r)).restrictLeaf Q =
      z.restrictLeaf (fun x ↦ Q (Sum.inl x)) := rfl

@[simp, grind =]
theorem restrictLeaf_right {α : Type*} {l r : BinaryTree Unit}
    (z : TreeVertex r) (Q : LeafVertex (node () l r) → α) :
    (right z : TreeVertex (node () l r)).restrictLeaf Q =
      z.restrictLeaf (fun x ↦ Q (Sum.inr x)) := rfl

/-- Every restricted internal label in `z.subtree` arises from some internal vertex of `T`. -/
theorem exists_eq_restrictInternal_apply {α : Type*} {T : BinaryTree Unit}
    (z : TreeVertex T) (U : InternalVertex T → α) (y : InternalVertex z.subtree) :
    ∃ x : InternalVertex T, z.restrictInternal U y = U x := by
  induction z with
  | root => exact ⟨y, rfl⟩
  | left z ih =>
    obtain ⟨x, hx⟩ := ih (fun x ↦ U (Sum.inr (Sum.inl x))) y
    exact ⟨Sum.inr (Sum.inl x), hx⟩
  | right z ih =>
    obtain ⟨x, hx⟩ := ih (fun x ↦ U (Sum.inr (Sum.inr x))) y
    exact ⟨Sum.inr (Sum.inr x), hx⟩

/-- Every restricted leaf label in `z.subtree` arises from some leaf vertex of `T`. -/
theorem exists_eq_restrictLeaf_apply {α : Type*} {T : BinaryTree Unit}
    (z : TreeVertex T) (Q : LeafVertex T → α) (y : LeafVertex z.subtree) :
    ∃ x : LeafVertex T, z.restrictLeaf Q y = Q x := by
  induction z with
  | root => exact ⟨y, rfl⟩
  | left z ih =>
    obtain ⟨x, hx⟩ := ih (fun x ↦ Q (Sum.inl x)) y
    exact ⟨Sum.inl x, hx⟩
  | right z ih =>
    obtain ⟨x, hx⟩ := ih (fun x ↦ Q (Sum.inr x)) y
    exact ⟨Sum.inr x, hx⟩

end TreeVertex

/-! ### 3. Coxeter contour words and subtree length parity -/

/-- Literal contour word over an alphabet `B` associated to an ordered full binary tree `T`, an
internal boundary-word assignment `U`, and a leaf-word assignment `Q`: at a leaf it is `Q ()`, and
at an internal node it wraps `U_root` and `U_root.reverse` around the left and right contour
words. -/
def coxeterContourWord {B : Type*} :
    (T : BinaryTree Unit) → (InternalVertex T → List B) → (LeafVertex T → List B) → List B
  | nil, _, Q => Q ()
  | node _ l r, U, Q =>
    U (Sum.inl ()) ++
      coxeterContourWord l (fun x ↦ U (Sum.inr (Sum.inl x))) (fun x ↦ Q (Sum.inl x)) ++
      coxeterContourWord r (fun x ↦ U (Sum.inr (Sum.inr x))) (fun x ↦ Q (Sum.inr x)) ++
      (U (Sum.inl ())).reverse

/-- Defining recursion for `coxeterContourWord`. -/
theorem coxeterContourWord_def {B : Type*} (T : BinaryTree Unit)
    (U : InternalVertex T → List B) (Q : LeafVertex T → List B) :
    coxeterContourWord T U Q = match T with
      | nil => Q ()
      | node _ l r =>
        U (Sum.inl ()) ++
          coxeterContourWord l (fun x ↦ U (Sum.inr (Sum.inl x))) (fun x ↦ Q (Sum.inl x)) ++
          coxeterContourWord r (fun x ↦ U (Sum.inr (Sum.inr x))) (fun x ↦ Q (Sum.inr x)) ++
          (U (Sum.inl ())).reverse := by
  cases T <;> rfl

@[simp, grind =]
theorem coxeterContourWord_nil {B : Type*}
    (U : InternalVertex (nil : BinaryTree Unit) → List B)
    (Q : LeafVertex (nil : BinaryTree Unit) → List B) :
    coxeterContourWord nil U Q = Q () := by rfl

@[simp, grind =]
theorem coxeterContourWord_node {B : Type*} (u : Unit) (l r : BinaryTree Unit)
    (U : InternalVertex (node u l r) → List B) (Q : LeafVertex (node u l r) → List B) :
    coxeterContourWord (node u l r) U Q =
      U (Sum.inl ()) ++
        coxeterContourWord l (fun x ↦ U (Sum.inr (Sum.inl x))) (fun x ↦ Q (Sum.inl x)) ++
        coxeterContourWord r (fun x ↦ U (Sum.inr (Sum.inr x))) (fun x ↦ Q (Sum.inr x)) ++
        (U (Sum.inl ())).reverse := by rfl

/-- Contour word of the subtree rooted at a vertex `z : TreeVertex T`. -/
def coxeterSubtreeWord {B : Type*} {T : BinaryTree Unit}
    (z : TreeVertex T) (U : InternalVertex T → List B) (Q : LeafVertex T → List B) : List B :=
  coxeterContourWord z.subtree (z.restrictInternal U) (z.restrictLeaf Q)

/-- Unfolding identity for `coxeterSubtreeWord`. -/
theorem coxeterSubtreeWord_def {B : Type*} {T : BinaryTree Unit}
    (z : TreeVertex T) (U : InternalVertex T → List B) (Q : LeafVertex T → List B) :
    coxeterSubtreeWord z U Q =
      coxeterContourWord z.subtree (z.restrictInternal U) (z.restrictLeaf Q) := by rfl

@[simp, grind =]
theorem coxeterSubtreeWord_root {B : Type*} {T : BinaryTree Unit}
    (U : InternalVertex T → List B) (Q : LeafVertex T → List B) :
    coxeterSubtreeWord (.root : TreeVertex T) U Q = coxeterContourWord T U Q := by rfl

@[simp, grind =]
theorem coxeterSubtreeWord_left {B : Type*} {l r : BinaryTree Unit}
    (z : TreeVertex l) (U : InternalVertex (node () l r) → List B)
    (Q : LeafVertex (node () l r) → List B) :
    coxeterSubtreeWord (.left z : TreeVertex (node () l r)) U Q =
      coxeterSubtreeWord z (fun x ↦ U (Sum.inr (Sum.inl x))) (fun x ↦ Q (Sum.inl x)) := by rfl

@[simp, grind =]
theorem coxeterSubtreeWord_right {B : Type*} {l r : BinaryTree Unit}
    (z : TreeVertex r) (U : InternalVertex (node () l r) → List B)
    (Q : LeafVertex (node () l r) → List B) :
    coxeterSubtreeWord (.right z : TreeVertex (node () l r)) U Q =
      coxeterSubtreeWord z (fun x ↦ U (Sum.inr (Sum.inr x))) (fun x ↦ Q (Sum.inr x)) := by rfl

/-- For every vertex `z` of `T`, the subtree contour word `coxeterSubtreeWord z U Q` occurs as a
contiguous infix of the root contour word `coxeterContourWord T U Q`. -/
theorem coxeterSubtreeWord_isInfix {B : Type*} {T : BinaryTree Unit}
    (z : TreeVertex T) (U : InternalVertex T → List B) (Q : LeafVertex T → List B) :
    (coxeterSubtreeWord z U Q).IsInfix (coxeterContourWord T U Q) := by
  induction z with
  | root => exact List.infix_refl _
  | @left l r z ih =>
    obtain ⟨s, t, hst⟩ :=
      ih (fun x ↦ U (Sum.inr (Sum.inl x))) (fun x ↦ Q (Sum.inl x))
    refine ⟨U (Sum.inl ()) ++ s,
      t ++ coxeterContourWord r (fun x ↦ U (Sum.inr (Sum.inr x))) (fun x ↦ Q (Sum.inr x)) ++
        (U (Sum.inl ())).reverse, ?_⟩
    simp only [coxeterSubtreeWord_left, coxeterContourWord_node]
    rw [← hst]
    simp [List.append_assoc]
  | @right l r z ih =>
    obtain ⟨s, t, hst⟩ :=
      ih (fun x ↦ U (Sum.inr (Sum.inr x))) (fun x ↦ Q (Sum.inr x))
    refine ⟨U (Sum.inl ()) ++
      coxeterContourWord l (fun x ↦ U (Sum.inr (Sum.inl x))) (fun x ↦ Q (Sum.inl x)) ++ s,
      t ++ (U (Sum.inl ())).reverse, ?_⟩
    simp only [coxeterSubtreeWord_right, coxeterContourWord_node]
    rw [← hst]
    simp [List.append_assoc]

/-- Any adjacent-letter chain property satisfied by the root contour word `coxeterContourWord T U Q`
is inherited by every subtree contour word `coxeterSubtreeWord z U Q`. -/
theorem isChain_coxeterSubtreeWord {B : Type*} {R : B → B → Prop} {T : BinaryTree Unit}
    (z : TreeVertex T) {U : InternalVertex T → List B} {Q : LeafVertex T → List B}
    (h : (coxeterContourWord T U Q).IsChain R) :
    (coxeterSubtreeWord z U Q).IsChain R :=
  h.infix (coxeterSubtreeWord_isInfix z U Q)

/-- If every leaf word `Q x` has odd length, then the length of `coxeterContourWord T U Q` has the
same parity modulo `2` as the leaf count `leafCount T`. -/
theorem coxeterContourWord_length_mod_two {B : Type*} (T : BinaryTree Unit)
    (U : InternalVertex T → List B) (Q : LeafVertex T → List B)
    (hQ : ∀ x : LeafVertex T, Odd (Q x).length) :
    (coxeterContourWord T U Q).length % 2 = leafCount T % 2 := by
  induction T with
  | nil =>
    obtain ⟨m, hm⟩ := hQ ()
    simp only [coxeterContourWord_nil, hm, leafCount_nil]
    omega
  | node _ l r ihl ihr =>
    have hl :=
      ihl (fun x ↦ U (Sum.inr (Sum.inl x))) (fun x ↦ Q (Sum.inl x)) (fun x ↦ hQ (Sum.inl x))
    have hr :=
      ihr (fun x ↦ U (Sum.inr (Sum.inr x))) (fun x ↦ Q (Sum.inr x)) (fun x ↦ hQ (Sum.inr x))
    simp only [coxeterContourWord_node, List.length_append, List.length_reverse, leafCount_node]
    omega

/-- If every leaf word `Q x` of `T` has odd length, then for any vertex `z : TreeVertex T`, the
subtree contour word `coxeterSubtreeWord z U Q` has length congruent to `leafCount z.subtree`
modulo `2`. -/
theorem coxeterSubtreeWord_length_mod_two {B : Type*} {T : BinaryTree Unit}
    (z : TreeVertex T) (U : InternalVertex T → List B) (Q : LeafVertex T → List B)
    (hQ : ∀ x : LeafVertex T, Odd (Q x).length) :
    (coxeterSubtreeWord z U Q).length % 2 = leafCount z.subtree % 2 := by
  refine coxeterContourWord_length_mod_two z.subtree (z.restrictInternal U) (z.restrictLeaf Q) ?_
  intro y
  obtain ⟨x, hx⟩ := z.exists_eq_restrictLeaf_apply Q y
  rw [hx]
  exact hQ x

/-! ### 4. Multi-way contour trees and binary refinement -/

/-- Ordered multi-way contour tree over an alphabet `B`, with leaf words `leaf Q` and internal
vertices `branch U cs` carrying a boundary word `U` and an ordered list of children `cs`. -/
inductive MultiContour (B : Type*) : Type _
  | leaf (word : List B) : MultiContour B
  | branch (boundary : List B) (children : List (MultiContour B)) : MultiContour B

namespace MultiContour

/-- Total contour word represented by a multi-way contour tree `M : MultiContour B`. -/
def word {B : Type*} : MultiContour B → List B
  | leaf Q => Q
  | branch U cs => U ++ (cs.map word).flatten ++ U.reverse

/-- Defining equations for `MultiContour.word`. -/
theorem word_def {B : Type*} (M : MultiContour B) :
    M.word = match M with
      | leaf Q => Q
      | branch U cs => U ++ (cs.map word).flatten ++ U.reverse := by
  cases M <;> rw [word]

@[simp, grind =]
theorem word_leaf {B : Type*} (Q : List B) : (leaf Q).word = Q := by
  rw [word]

@[simp, grind =]
theorem word_branch {B : Type*} (U : List B) (cs : List (MultiContour B)) :
    (branch U cs).word = U ++ (cs.map word).flatten ++ U.reverse := by
  rw [word]

/-- Number of leaves of a multi-way contour tree `M : MultiContour B`. -/
def leafCount {B : Type*} : MultiContour B → ℕ
  | leaf _ => 1
  | branch _ cs => (cs.map leafCount).sum

/-- Defining equations for `MultiContour.leafCount`. -/
theorem leafCount_def {B : Type*} (M : MultiContour B) :
    M.leafCount = match M with
      | leaf _ => 1
      | branch _ cs => (cs.map leafCount).sum := by
  cases M <;> rw [leafCount]

@[simp, grind =]
theorem leafCount_leaf {B : Type*} (Q : List B) : (leaf Q).leafCount = 1 := by
  rw [leafCount]

@[simp, grind =]
theorem leafCount_branch {B : Type*} (U : List B) (cs : List (MultiContour B)) :
    (branch U cs).leafCount = (cs.map leafCount).sum := by
  rw [leafCount]

/-- Well-formedness predicate for a multi-way contour tree: every leaf carries an odd-length
palindrome word, and every internal branch has at least two well-formed children. -/
def WellFormed {B : Type*} : MultiContour B → Prop
  | leaf Q => Odd Q.length ∧ Q.reverse = Q
  | branch _ cs => 2 ≤ cs.length ∧ ∀ c, c ∈ cs → WellFormed c

/-- Defining characterization for `MultiContour.WellFormed`. -/
theorem wellFormed_def {B : Type*} (M : MultiContour B) :
    M.WellFormed ↔ match M with
      | leaf Q => Odd Q.length ∧ Q.reverse = Q
      | branch _ cs => 2 ≤ cs.length ∧ ∀ c, c ∈ cs → WellFormed c := by
  cases M <;> simp [WellFormed]

@[simp, grind =]
theorem wellFormed_leaf {B : Type*} {Q : List B} :
    (leaf Q).WellFormed ↔ Odd Q.length ∧ Q.reverse = Q := by
  rw [WellFormed]

@[simp, grind =]
theorem wellFormed_branch {B : Type*} {U : List B} {cs : List (MultiContour B)} :
    (branch U cs).WellFormed ↔ 2 ≤ cs.length ∧ ∀ c ∈ cs, c.WellFormed := by
  rw [WellFormed]

/-- Combine two binary contour decompositions under a new root with boundary word `W`. -/
private theorem combine_binary_contours {B : Type*} (W : List B)
    {k₁ k₂ : ℕ} {w₁ w₂ : List B}
    (h₁ : ∃ (T : BinaryTree Unit) (U : InternalVertex T → List B) (Q : LeafVertex T → List B),
      Papers.arxiv_2609_17027.leafCount T = k₁ ∧
        (∀ x, Odd (Q x).length ∧ (Q x).reverse = Q x) ∧
        coxeterContourWord T U Q = w₁)
    (h₂ : ∃ (T : BinaryTree Unit) (U : InternalVertex T → List B) (Q : LeafVertex T → List B),
      Papers.arxiv_2609_17027.leafCount T = k₂ ∧
        (∀ x, Odd (Q x).length ∧ (Q x).reverse = Q x) ∧
        coxeterContourWord T U Q = w₂) :
    ∃ (T : BinaryTree Unit) (U : InternalVertex T → List B) (Q : LeafVertex T → List B),
      Papers.arxiv_2609_17027.leafCount T = k₁ + k₂ ∧
        (∀ x, Odd (Q x).length ∧ (Q x).reverse = Q x) ∧
        coxeterContourWord T U Q = W ++ w₁ ++ w₂ ++ W.reverse := by
  obtain ⟨T₁, U₁, Q₁, hk₁, hQ₁, hw₁⟩ := h₁
  obtain ⟨T₂, U₂, Q₂, hk₂, hQ₂, hw₂⟩ := h₂
  refine ⟨BinaryTree.node () T₁ T₂, Sum.elim (fun _ ↦ W) (Sum.elim U₁ U₂), Sum.elim Q₁ Q₂,
    by simp [hk₁, hk₂], ?_, ?_⟩
  · rintro (x | x)
    · exact hQ₁ x
    · exact hQ₂ x
  · rw [coxeterContourWord_node]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [hw₁, hw₂]

/-- Fold a nonempty list of already-refined multi-way contours using empty boundary words `[]` on
each newly inserted binary node. -/
private theorem refine_nonempty_children {B : Type*} :
    ∀ (c : MultiContour B) (cs : List (MultiContour B)),
      (∀ m ∈ c :: cs,
        ∃ (T : BinaryTree Unit) (U : InternalVertex T → List B) (Q : LeafVertex T → List B),
          Papers.arxiv_2609_17027.leafCount T = m.leafCount ∧
            (∀ x, Odd (Q x).length ∧ (Q x).reverse = Q x) ∧
            coxeterContourWord T U Q = m.word) →
      ∃ (T : BinaryTree Unit) (U : InternalVertex T → List B) (Q : LeafVertex T → List B),
        Papers.arxiv_2609_17027.leafCount T = ((c :: cs).map leafCount).sum ∧
          (∀ x, Odd (Q x).length ∧ (Q x).reverse = Q x) ∧
          coxeterContourWord T U Q = ((c :: cs).map word).flatten
  | c, [], h => by
    obtain ⟨T, U, Q, hk, hQ, hw⟩ := h c List.mem_cons_self
    exact ⟨T, U, Q, by simp [hk], hQ, by simp [hw]⟩
  | c, c' :: cs, h => by
    have hc := h c List.mem_cons_self
    have htail := refine_nonempty_children c' cs (fun m hm ↦ h m (List.mem_cons_of_mem c hm))
    obtain ⟨T, U, Q, hk, hQ, hw⟩ := combine_binary_contours [] hc htail
    exact ⟨T, U, Q, by simpa using hk, hQ, by simpa using hw⟩

private theorem exists_binary_refinement_aux {B : Type*} :
    ∀ (n : ℕ) (M : MultiContour B), sizeOf M < n → M.WellFormed →
      ∃ (T : BinaryTree Unit) (U : InternalVertex T → List B) (Q : LeafVertex T → List B),
        Papers.arxiv_2609_17027.leafCount T = M.leafCount ∧
          (∀ x, Odd (Q x).length ∧ (Q x).reverse = Q x) ∧
          coxeterContourWord T U Q = M.word
  | 0, _, hlt, _ => absurd hlt (Nat.not_lt_zero _)
  | n + 1, leaf Q₀, _, hM => by
    rw [wellFormed_leaf] at hM
    exact ⟨BinaryTree.nil, Empty.elim, fun _ ↦ Q₀, by simp, fun _ ↦ hM, by simp⟩
  | n + 1, branch U₀ cs, hlt, hM => by
    rw [wellFormed_branch] at hM
    obtain ⟨hcs2, hwf⟩ := hM
    rcases cs with _ | ⟨c₁, _ | ⟨c₂, rest⟩⟩
    · simp at hcs2
    · simp at hcs2
    · have hall : ∀ m ∈ c₁ :: c₂ :: rest,
          ∃ (T : BinaryTree Unit) (U : InternalVertex T → List B) (Q : LeafVertex T → List B),
            Papers.arxiv_2609_17027.leafCount T = m.leafCount ∧
              (∀ x, Odd (Q x).length ∧ (Q x).reverse = Q x) ∧
              coxeterContourWord T U Q = m.word := by
        intro m hm
        refine exists_binary_refinement_aux n m ?_ (hwf m hm)
        have hsz := List.sizeOf_lt_of_mem hm
        rw [MultiContour.branch.sizeOf_spec] at hlt
        omega
      have hc₁ := hall c₁ List.mem_cons_self
      have htail :=
        refine_nonempty_children c₂ rest (fun m hm ↦ hall m (List.mem_cons_of_mem c₁ hm))
      obtain ⟨T, U, Q, hk, hQ, hw⟩ := combine_binary_contours U₀ hc₁ htail
      refine ⟨T, U, Q, ?_, hQ, ?_⟩
      · simpa [leafCount_branch] using hk
      · simpa [word_branch, List.append_assoc] using hw

/-- Binary refinement of a well-formed multi-way contour tree: replacing every vertex of valence
at least `2` by an ordered full binary tree with empty boundary words on newly inserted binary
nodes produces an ordered full binary tree `T` with the same leaf count, odd palindrome leaf words,
and literally identical contour word `M.word`. -/
theorem exists_binary_refinement {B : Type*} {M : MultiContour B} (hM : M.WellFormed) :
    ∃ (T : BinaryTree Unit) (U : InternalVertex T → List B) (Q : LeafVertex T → List B),
      Papers.arxiv_2609_17027.leafCount T = M.leafCount ∧
        (∀ x, Odd (Q x).length ∧ (Q x).reverse = Q x) ∧
        coxeterContourWord T U Q = M.word :=
  exists_binary_refinement_aux (sizeOf M + 1) M (Nat.lt_succ_self _) hM

end MultiContour

/-! ### 5. Free-group palindromes, parity return words, and Catalan templates -/

/-- A word over signed free-group generators `X × Bool` is a palindrome word if it is freely
reduced and equal to its own reversal. -/
def IsPalindromeWord {X : Type*} (u : List (X × Bool)) : Prop :=
  FreeGroup.IsReduced u ∧ u.reverse = u

/-- Defining conjunction for `IsPalindromeWord`. -/
theorem isPalindromeWord_def {X : Type*} (u : List (X × Bool)) :
    IsPalindromeWord u ↔ FreeGroup.IsReduced u ∧ u.reverse = u := Iff.rfl

@[grind =]
theorem isPalindromeWord_iff {X : Type*} {u : List (X × Bool)} :
    IsPalindromeWord u ↔ FreeGroup.IsReduced u ∧ u.reverse = u := Iff.rfl

@[simp]
theorem isPalindromeWord_nil {X : Type*} : IsPalindromeWord ([] : List (X × Bool)) :=
  ⟨FreeGroup.IsReduced.nil, rfl⟩

@[simp]
theorem isPalindromeWord_singleton {X : Type*} (a : X × Bool) : IsPalindromeWord [a] :=
  ⟨FreeGroup.IsReduced.singleton, rfl⟩

/-- Every palindrome word is freely reduced. -/
theorem IsPalindromeWord.isReduced {X : Type*} {u : List (X × Bool)} (h : IsPalindromeWord u) :
    FreeGroup.IsReduced u := h.1

/-- Every palindrome word equals its reversal. -/
theorem IsPalindromeWord.reverse_eq {X : Type*} {u : List (X × Bool)} (h : IsPalindromeWord u) :
    u.reverse = u := h.2

/-- Parity-dependent boundary return word: for a word `A` enclosing `r` leaves, `returnWord r A` is
the formal inverse `FreeGroup.invRev A` when `r` is even and the plain reversal `A.reverse` when
`r` is odd. -/
def returnWord {X : Type*} (r : ℕ) (A : List (X × Bool)) : List (X × Bool) :=
  if r % 2 = 0 then FreeGroup.invRev A else A.reverse

/-- Defining conditional formula for `returnWord`. -/
theorem returnWord_def {X : Type*} (r : ℕ) (A : List (X × Bool)) :
    returnWord r A = if r % 2 = 0 then FreeGroup.invRev A else A.reverse := by rfl

/-- When `r` is even, `returnWord r A` is `FreeGroup.invRev A`. -/
theorem returnWord_of_even {X : Type*} {r : ℕ} (hr : Even r) (A : List (X × Bool)) :
    returnWord r A = FreeGroup.invRev A := by
  simp [returnWord_def, Nat.even_iff.mp hr]

/-- When `r` is odd, `returnWord r A` is `A.reverse`. -/
theorem returnWord_of_odd {X : Type*} {r : ℕ} (hr : Odd r) (A : List (X × Bool)) :
    returnWord r A = A.reverse := by
  have hne : r % 2 ≠ 0 := by
    rw [Nat.odd_iff] at hr
    omega
  simp [returnWord_def, hne]

@[simp, grind =]
theorem returnWord_nil {X : Type*} (r : ℕ) : returnWord r ([] : List (X × Bool)) = [] := by
  simp [returnWord_def]

/-- `returnWord r A` depends on `r` only through `r % 2`. -/
theorem returnWord_mod_two {X : Type*} (r : ℕ) (A : List (X × Bool)) :
    returnWord (r % 2) A = returnWord r A := by
  simp [returnWord_def]

/-- Equal parities modulo `2` yield identical return words. -/
theorem returnWord_eq_of_mod_two_eq {X : Type*} {r₁ r₂ : ℕ} (h : r₁ % 2 = r₂ % 2)
    (A : List (X × Bool)) : returnWord r₁ A = returnWord r₂ A := by
  rw [← returnWord_mod_two r₁, ← returnWord_mod_two r₂, h]

@[simp, grind =]
theorem length_returnWord {X : Type*} (r : ℕ) (A : List (X × Bool)) :
    (returnWord r A).length = A.length := by
  rw [returnWord_def]
  split_ifs <;> simp

/-- Literal Catalan word template associated to an ordered full binary tree `T : BinaryTree Unit`,
an internal-vertex free-word assignment `A`, and a leaf-vertex word assignment `P`. -/
def catalanTemplateWord {X : Type*} :
    (T : BinaryTree Unit) →
      (InternalVertex T → List (X × Bool)) →
      (LeafVertex T → List (X × Bool)) → List (X × Bool)
  | .nil, _, P => P ()
  | .node _ l r, A, P =>
    A (Sum.inl ()) ++
      catalanTemplateWord l (fun x ↦ A (Sum.inr (Sum.inl x))) (fun x ↦ P (Sum.inl x)) ++
      catalanTemplateWord r (fun x ↦ A (Sum.inr (Sum.inr x))) (fun x ↦ P (Sum.inr x)) ++
      returnWord (leafCount l + leafCount r) (A (Sum.inl ()))

/-- Defining recursion for `catalanTemplateWord`. -/
theorem catalanTemplateWord_def {X : Type*} (T : BinaryTree Unit)
    (A : InternalVertex T → List (X × Bool)) (P : LeafVertex T → List (X × Bool)) :
    catalanTemplateWord T A P = match T with
      | .nil => P ()
      | .node _ l r =>
        A (Sum.inl ()) ++
          catalanTemplateWord l (fun x ↦ A (Sum.inr (Sum.inl x))) (fun x ↦ P (Sum.inl x)) ++
          catalanTemplateWord r (fun x ↦ A (Sum.inr (Sum.inr x))) (fun x ↦ P (Sum.inr x)) ++
          returnWord (leafCount l + leafCount r) (A (Sum.inl ())) := by
  cases T <;> rfl

@[simp, grind =]
theorem catalanTemplateWord_nil {X : Type*}
    (A : InternalVertex (BinaryTree.nil : BinaryTree Unit) → List (X × Bool))
    (P : LeafVertex (BinaryTree.nil : BinaryTree Unit) → List (X × Bool)) :
    catalanTemplateWord .nil A P = P () := by rfl

@[simp, grind =]
theorem catalanTemplateWord_node {X : Type*} (u : Unit) (l r : BinaryTree Unit)
    (A : InternalVertex (BinaryTree.node u l r) → List (X × Bool))
    (P : LeafVertex (BinaryTree.node u l r) → List (X × Bool)) :
    catalanTemplateWord (.node u l r) A P =
      A (Sum.inl ()) ++
        catalanTemplateWord l (fun x ↦ A (Sum.inr (Sum.inl x))) (fun x ↦ P (Sum.inl x)) ++
        catalanTemplateWord r (fun x ↦ A (Sum.inr (Sum.inr x))) (fun x ↦ P (Sum.inr x)) ++
        returnWord (leafCount l + leafCount r) (A (Sum.inl ())) := by rfl

/-- A free word `w` is a literal instance of the Catalan template `T` if there exist arbitrary
internal words `A` and leaf palindrome words `P` whose literal template concatenation equals `w`. -/
def IsCatalanInstance {X : Type*} (T : BinaryTree Unit) (w : List (X × Bool)) : Prop :=
  ∃ (A : InternalVertex T → List (X × Bool)) (P : LeafVertex T → List (X × Bool)),
    (∀ x, IsPalindromeWord (P x)) ∧ catalanTemplateWord T A P = w

/-- Defining existential formula for `IsCatalanInstance`. -/
theorem isCatalanInstance_def {X : Type*} (T : BinaryTree Unit) (w : List (X × Bool)) :
    IsCatalanInstance T w ↔
      ∃ (A : InternalVertex T → List (X × Bool)) (P : LeafVertex T → List (X × Bool)),
        (∀ x, IsPalindromeWord (P x)) ∧ catalanTemplateWord T A P = w := Iff.rfl

@[grind =]
theorem isCatalanInstance_iff {X : Type*} {T : BinaryTree Unit} {w : List (X × Bool)} :
    IsCatalanInstance T w ↔
      ∃ (A : InternalVertex T → List (X × Bool)) (P : LeafVertex T → List (X × Bool)),
        (∀ x, IsPalindromeWord (P x)) ∧ catalanTemplateWord T A P = w := Iff.rfl

/-- A word is a literal instance of the single-leaf tree `BinaryTree.nil` if and only if it is a
palindrome word. -/
@[simp]
theorem isCatalanInstance_nil_tree_iff {X : Type*} {w : List (X × Bool)} :
    IsCatalanInstance .nil w ↔ IsPalindromeWord w := by
  constructor
  · rintro ⟨_, P, hP, rfl⟩
    exact hP ()
  · intro hw
    exact ⟨Empty.elim, fun _ ↦ w, fun _ ↦ hw, by rfl⟩

/-- Recursive decomposition of literal Catalan template instances at an internal binary node. -/
theorem isCatalanInstance_node_iff {X : Type*} {u : Unit} {l r : BinaryTree Unit}
    {w : List (X × Bool)} :
    IsCatalanInstance (.node u l r) w ↔
      ∃ A wL wR : List (X × Bool),
        IsCatalanInstance l wL ∧ IsCatalanInstance r wR ∧
          w = A ++ wL ++ wR ++ returnWord (leafCount l + leafCount r) A := by
  constructor
  · rintro ⟨A, P, hP, rfl⟩
    exact ⟨A (Sum.inl ()),
      catalanTemplateWord l (fun x ↦ A (Sum.inr (Sum.inl x))) (fun x ↦ P (Sum.inl x)),
      catalanTemplateWord r (fun x ↦ A (Sum.inr (Sum.inr x))) (fun x ↦ P (Sum.inr x)),
      ⟨_, _, fun x ↦ hP (Sum.inl x), by rfl⟩,
      ⟨_, _, fun x ↦ hP (Sum.inr x), by rfl⟩, by rfl⟩
  · rintro ⟨A₀, _, _, ⟨AL, PL, hPL, rfl⟩, ⟨AR, PR, hPR, rfl⟩, rfl⟩
    refine ⟨Sum.elim (fun _ ↦ A₀) (Sum.elim AL AR), Sum.elim PL PR, ?_, by rfl⟩
    rintro (x | x)
    · exact hPL x
    · exact hPR x

/-! ### 6. Empty assignments and cherry `(+2)` leaf padding -/

/-- Assigning the empty word to every internal vertex and every leaf of `T` evaluates literally to
the empty word. -/
@[simp]
theorem catalanTemplateWord_empty {X : Type*} (T : BinaryTree Unit) :
    catalanTemplateWord T (fun _ ↦ ([] : List (X × Bool))) (fun _ ↦ []) = [] := by
  induction T with
  | nil => rfl
  | node _ l r ihl ihr => simp [ihl, ihr]

/-- The empty word is a literal instance of the Catalan template of every ordered full binary
tree `T`. -/
@[simp]
theorem isCatalanInstance_nil {X : Type*} (T : BinaryTree Unit) :
    IsCatalanInstance T ([] : List (X × Bool)) :=
  ⟨fun _ ↦ [], fun _ ↦ [], fun _ ↦ isPalindromeWord_nil, catalanTemplateWord_empty T⟩

/-- Cherry padding operation attaching a two-leaf cherry `node () nil nil` on the right of `T`,
increasing the leaf count by `2`. -/
def cherryPad (T : BinaryTree Unit) : BinaryTree Unit :=
  BinaryTree.node () T (BinaryTree.node () .nil .nil)

/-- Unfolding identity for `cherryPad`. -/
theorem cherryPad_def (T : BinaryTree Unit) :
    cherryPad T = BinaryTree.node () T (BinaryTree.node () .nil .nil) := by rfl

@[simp, grind =]
theorem leafCount_cherryPad (T : BinaryTree Unit) :
    leafCount (cherryPad T) = leafCount T + 2 := by
  simp [cherryPad]

@[simp, grind =]
theorem numNodes_cherryPad (T : BinaryTree Unit) : (cherryPad T).numNodes = T.numNodes + 2 := by
  simp [cherryPad]

/-- Cherry padding preserves literal Catalan template instances without changing the word `w`, by
assigning empty words to the new root and to the adjoined cherry. -/
theorem IsCatalanInstance.cherryPad {X : Type*} {T : BinaryTree Unit} {w : List (X × Bool)}
    (h : IsCatalanInstance T w) :
    IsCatalanInstance (Papers.arxiv_2609_17027.cherryPad T) w := by
  rw [cherryPad_def, isCatalanInstance_node_iff]
  exact ⟨[], w, [], h, isCatalanInstance_nil _, by simp⟩

/-- Iterating cherry padding `d` times produces an ordered full binary tree with
`leafCount T + 2 * d` leaves having `w` as a literal Catalan template instance. -/
theorem IsCatalanInstance.exists_pad_even {X : Type*} {T : BinaryTree Unit} {w : List (X × Bool)}
    (h : IsCatalanInstance T w) (d : ℕ) :
    ∃ T' : BinaryTree Unit, leafCount T' = leafCount T + 2 * d ∧ IsCatalanInstance T' w := by
  induction d with
  | zero => exact ⟨T, by simp, h⟩
  | succ d ih =>
    obtain ⟨T', hleaf, hinst⟩ := ih
    refine ⟨Papers.arxiv_2609_17027.cherryPad T', ?_, hinst.cherryPad⟩
    rw [leafCount_cherryPad, hleaf]
    omega

/-- Any literal Catalan instance on a tree `T` with `leafCount T ≤ k` and
`leafCount T % 2 = k % 2` pads to a literal Catalan instance on a `k`-leaf ordered full binary
tree. -/
theorem IsCatalanInstance.exists_of_le_of_mod_two_eq {X : Type*} {T : BinaryTree Unit}
    {w : List (X × Bool)} (h : IsCatalanInstance T w) {k : ℕ}
    (hle : leafCount T ≤ k) (hmod : leafCount T % 2 = k % 2) :
    ∃ T' : BinaryTree Unit, leafCount T' = k ∧ IsCatalanInstance T' w := by
  obtain ⟨T', hleaf, hinst⟩ := h.exists_pad_even ((k - leafCount T) / 2)
  refine ⟨T', ?_, hinst⟩
  omega

/-! ### 7. Small leaf-count classifications (`k = 1, 2, 3`) and Frid's five forms (`k = 4`) -/

private lemma numNodes_eq_zero_iff {T : BinaryTree Unit} : T.numNodes = 0 ↔ T = .nil := by
  cases T <;> simp

private lemma numNodes_eq_one_iff {T : BinaryTree Unit} :
    T.numNodes = 1 ↔ T = .node () .nil .nil := by
  cases T with
  | nil => simp
  | node u l r =>
    have hsplit : l.numNodes + r.numNodes + 1 = 1 ↔ l.numNodes = 0 ∧ r.numNodes = 0 := by omega
    rw [BinaryTree.numNodes, hsplit, numNodes_eq_zero_iff, numNodes_eq_zero_iff]
    cases u
    simp

private lemma numNodes_eq_two_iff {T : BinaryTree Unit} :
    T.numNodes = 2 ↔
      T = .node () .nil (.node () .nil .nil) ∨ T = .node () (.node () .nil .nil) .nil := by
  cases T with
  | nil => simp
  | node u l r =>
    have hsplit : l.numNodes + r.numNodes + 1 = 2 ↔
        l.numNodes = 0 ∧ r.numNodes = 1 ∨ l.numNodes = 1 ∧ r.numNodes = 0 := by
      omega
    rw [BinaryTree.numNodes, hsplit]
    simp only [numNodes_eq_zero_iff, numNodes_eq_one_iff]
    cases u
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (h | h) <;> injection h with _ hl hr <;> subst hl hr <;> simp

private lemma numNodes_eq_three_iff {T : BinaryTree Unit} :
    T.numNodes = 3 ↔
      T = .node () .nil (.node () .nil (.node () .nil .nil)) ∨
      T = .node () .nil (.node () (.node () .nil .nil) .nil) ∨
      T = .node () (.node () .nil .nil) (.node () .nil .nil) ∨
      T = .node () (.node () .nil (.node () .nil .nil)) .nil ∨
      T = .node () (.node () (.node () .nil .nil) .nil) .nil := by
  cases T with
  | nil => simp
  | node u l r =>
    have hsplit : l.numNodes + r.numNodes + 1 = 3 ↔
        l.numNodes = 0 ∧ r.numNodes = 2 ∨
        l.numNodes = 1 ∧ r.numNodes = 1 ∨
        l.numNodes = 2 ∧ r.numNodes = 0 := by
      omega
    rw [BinaryTree.numNodes, hsplit]
    simp only [numNodes_eq_zero_iff, numNodes_eq_one_iff, numNodes_eq_two_iff]
    cases u
    constructor
    · rintro (⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl | rfl, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    · rintro (h | h | h | h | h) <;> injection h with _ hl hr <;> subst hl hr <;> simp

/-- Equivalence between `1`-leaf Catalan template instances (indexed by `treesOfNumNodesEq 0`) and
palindrome words. -/
theorem exists_mem_treesOfNumNodesEq_zero_isCatalanInstance_iff {X : Type*}
    {w : List (X × Bool)} :
    (∃ T ∈ BinaryTree.treesOfNumNodesEq 0, IsCatalanInstance T w) ↔ IsPalindromeWord w := by
  simp

/-- Equivalence between `1`-leaf Catalan template instances and palindrome words. -/
theorem exists_leafCount_eq_one_isCatalanInstance_iff {X : Type*} {w : List (X × Bool)} :
    (∃ T : BinaryTree Unit, leafCount T = 1 ∧ IsCatalanInstance T w) ↔ IsPalindromeWord w := by
  simp

private lemma isCatalanInstance_cherry_iff {X : Type*} {w : List (X × Bool)} :
    IsCatalanInstance (.node () .nil .nil) w ↔
      ∃ A P Q : List (X × Bool),
        IsPalindromeWord P ∧ IsPalindromeWord Q ∧ w = A ++ P ++ Q ++ FreeGroup.invRev A := by
  rw [isCatalanInstance_node_iff]
  have hret : ∀ A : List (X × Bool),
      returnWord (leafCount BinaryTree.nil + leafCount BinaryTree.nil) A = FreeGroup.invRev A :=
    fun _ ↦ rfl
  simp only [isCatalanInstance_nil_tree_iff, hret]

/-- Equivalence between `2`-leaf Catalan template instances (indexed by `treesOfNumNodesEq 1`) and
literal words of the form `A ++ P ++ Q ++ FreeGroup.invRev A` with palindromes `P, Q`. -/
theorem exists_mem_treesOfNumNodesEq_one_isCatalanInstance_iff {X : Type*}
    {w : List (X × Bool)} :
    (∃ T ∈ BinaryTree.treesOfNumNodesEq 1, IsCatalanInstance T w) ↔
      ∃ A P Q : List (X × Bool),
        IsPalindromeWord P ∧ IsPalindromeWord Q ∧ w = A ++ P ++ Q ++ FreeGroup.invRev A := by
  simp only [BinaryTree.mem_treesOfNumNodesEq, numNodes_eq_one_iff, exists_eq_left,
    isCatalanInstance_cherry_iff]

/-- Equivalence between `2`-leaf Catalan template instances and literal words of the form
`A ++ P ++ Q ++ FreeGroup.invRev A` with palindromes `P, Q`. -/
theorem exists_leafCount_eq_two_isCatalanInstance_iff {X : Type*} {w : List (X × Bool)} :
    (∃ T : BinaryTree Unit, leafCount T = 2 ∧ IsCatalanInstance T w) ↔
      ∃ A P Q : List (X × Bool),
        IsPalindromeWord P ∧ IsPalindromeWord Q ∧ w = A ++ P ++ Q ++ FreeGroup.invRev A := by
  simp only [← mem_treesOfNumNodesEq_iff_leafCount (by decide : 1 ≤ 2),
    show 2 - 1 = 1 from rfl]
  exact exists_mem_treesOfNumNodesEq_one_isCatalanInstance_iff

private lemma isCatalanInstance_three_right_iff {X : Type*} {w : List (X × Bool)} :
    IsCatalanInstance (.node () .nil (.node () .nil .nil)) w ↔
      ∃ A B P Q R : List (X × Bool),
        IsPalindromeWord P ∧ IsPalindromeWord Q ∧ IsPalindromeWord R ∧
          w = A ++ P ++ B ++ Q ++ R ++ FreeGroup.invRev B ++ A.reverse := by
  rw [isCatalanInstance_node_iff]
  have hret : ∀ A : List (X × Bool),
      returnWord (leafCount BinaryTree.nil + leafCount (BinaryTree.node () .nil .nil)) A =
        A.reverse := fun _ ↦ rfl
  simp only [isCatalanInstance_nil_tree_iff, isCatalanInstance_cherry_iff, hret]
  constructor
  · rintro ⟨A, P, _, hP, ⟨B, Q, R, hQ, hR, rfl⟩, rfl⟩
    exact ⟨A, B, P, Q, R, hP, hQ, hR, by simp [List.append_assoc]⟩
  · rintro ⟨A, B, P, Q, R, hP, hQ, hR, rfl⟩
    exact ⟨A, P, B ++ Q ++ R ++ FreeGroup.invRev B, hP, ⟨B, Q, R, hQ, hR, rfl⟩,
      by simp [List.append_assoc]⟩

private lemma isCatalanInstance_three_left_iff {X : Type*} {w : List (X × Bool)} :
    IsCatalanInstance (.node () (.node () .nil .nil) .nil) w ↔
      ∃ A B P Q R : List (X × Bool),
        IsPalindromeWord P ∧ IsPalindromeWord Q ∧ IsPalindromeWord R ∧
          w = A ++ B ++ P ++ Q ++ FreeGroup.invRev B ++ R ++ A.reverse := by
  rw [isCatalanInstance_node_iff]
  have hret : ∀ A : List (X × Bool),
      returnWord (leafCount (BinaryTree.node () .nil .nil) + leafCount BinaryTree.nil) A =
        A.reverse := fun _ ↦ rfl
  simp only [isCatalanInstance_cherry_iff, isCatalanInstance_nil_tree_iff, hret]
  constructor
  · rintro ⟨A, _, R, ⟨B, P, Q, hP, hQ, rfl⟩, hR, rfl⟩
    exact ⟨A, B, P, Q, R, hP, hQ, hR, by simp [List.append_assoc]⟩
  · rintro ⟨A, B, P, Q, R, hP, hQ, hR, rfl⟩
    exact ⟨A, B ++ P ++ Q ++ FreeGroup.invRev B, R, ⟨B, P, Q, hP, hQ, rfl⟩, hR,
      by simp [List.append_assoc]⟩

/-- Equivalence between `3`-leaf Catalan template instances (indexed by `treesOfNumNodesEq 2`) and
the two literal three-palindrome forms `A P B Q R B⁻¹ rev(A)` and `A B P Q B⁻¹ R rev(A)`. -/
theorem exists_mem_treesOfNumNodesEq_two_isCatalanInstance_iff {X : Type*}
    {w : List (X × Bool)} :
    (∃ T ∈ BinaryTree.treesOfNumNodesEq 2, IsCatalanInstance T w) ↔
      ∃ A B P Q R : List (X × Bool),
        IsPalindromeWord P ∧ IsPalindromeWord Q ∧ IsPalindromeWord R ∧
          (w = A ++ P ++ B ++ Q ++ R ++ FreeGroup.invRev B ++ A.reverse ∨
            w = A ++ B ++ P ++ Q ++ FreeGroup.invRev B ++ R ++ A.reverse) := by
  simp only [BinaryTree.mem_treesOfNumNodesEq, numNodes_eq_two_iff]
  constructor
  · rintro ⟨T, rfl | rfl, hT⟩
    · obtain ⟨A, B, P, Q, R, hP, hQ, hR, hw⟩ := isCatalanInstance_three_right_iff.mp hT
      exact ⟨A, B, P, Q, R, hP, hQ, hR, Or.inl hw⟩
    · obtain ⟨A, B, P, Q, R, hP, hQ, hR, hw⟩ := isCatalanInstance_three_left_iff.mp hT
      exact ⟨A, B, P, Q, R, hP, hQ, hR, Or.inr hw⟩
  · rintro ⟨A, B, P, Q, R, hP, hQ, hR, hw | hw⟩
    · exact ⟨_, Or.inl rfl, isCatalanInstance_three_right_iff.mpr ⟨A, B, P, Q, R, hP, hQ, hR, hw⟩⟩
    · exact ⟨_, Or.inr rfl, isCatalanInstance_three_left_iff.mpr ⟨A, B, P, Q, R, hP, hQ, hR, hw⟩⟩

/-- Equivalence between `3`-leaf Catalan template instances and the two literal three-palindrome
forms `A P B Q R B⁻¹ rev(A)` and `A B P Q B⁻¹ R rev(A)`. -/
theorem exists_leafCount_eq_three_isCatalanInstance_iff {X : Type*} {w : List (X × Bool)} :
    (∃ T : BinaryTree Unit, leafCount T = 3 ∧ IsCatalanInstance T w) ↔
      ∃ A B P Q R : List (X × Bool),
        IsPalindromeWord P ∧ IsPalindromeWord Q ∧ IsPalindromeWord R ∧
          (w = A ++ P ++ B ++ Q ++ R ++ FreeGroup.invRev B ++ A.reverse ∨
            w = A ++ B ++ P ++ Q ++ FreeGroup.invRev B ++ R ++ A.reverse) := by
  simp only [← mem_treesOfNumNodesEq_iff_leafCount (by decide : 1 ≤ 3),
    show 3 - 1 = 2 from rfl]
  exact exists_mem_treesOfNumNodesEq_two_isCatalanInstance_iff

/-- First of Frid's five four-leaf word forms, corresponding to the tree shape `P(Q(RS))`:
`A P B Q C R S C⁻¹ rev(B) A⁻¹`. -/
def fridForm1 {X : Type*} (A B C P Q R S : List (X × Bool)) : List (X × Bool) :=
  A ++ P ++ B ++ Q ++ C ++ R ++ S ++ FreeGroup.invRev C ++ B.reverse ++ FreeGroup.invRev A

/-- Unfolding formula for `fridForm1`. -/
theorem fridForm1_def {X : Type*} (A B C P Q R S : List (X × Bool)) :
    fridForm1 A B C P Q R S =
      A ++ P ++ B ++ Q ++ C ++ R ++ S ++ FreeGroup.invRev C ++ B.reverse ++ FreeGroup.invRev A :=
  by rfl

/-- Second of Frid's five four-leaf word forms, corresponding to the tree shape `P((QR)S)`:
`A P B C Q R C⁻¹ S rev(B) A⁻¹`. -/
def fridForm2 {X : Type*} (A B C P Q R S : List (X × Bool)) : List (X × Bool) :=
  A ++ P ++ B ++ C ++ Q ++ R ++ FreeGroup.invRev C ++ S ++ B.reverse ++ FreeGroup.invRev A

/-- Unfolding formula for `fridForm2`. -/
theorem fridForm2_def {X : Type*} (A B C P Q R S : List (X × Bool)) :
    fridForm2 A B C P Q R S =
      A ++ P ++ B ++ C ++ Q ++ R ++ FreeGroup.invRev C ++ S ++ B.reverse ++ FreeGroup.invRev A :=
  by rfl

/-- Third of Frid's five four-leaf word forms, corresponding to the balanced tree shape `(PQ)(RS)`:
`A B P Q B⁻¹ C R S C⁻¹ A⁻¹`. -/
def fridForm3 {X : Type*} (A B C P Q R S : List (X × Bool)) : List (X × Bool) :=
  A ++ B ++ P ++ Q ++ FreeGroup.invRev B ++ C ++ R ++ S ++ FreeGroup.invRev C ++ FreeGroup.invRev A

/-- Unfolding formula for `fridForm3`. -/
theorem fridForm3_def {X : Type*} (A B C P Q R S : List (X × Bool)) :
    fridForm3 A B C P Q R S =
      A ++ B ++ P ++ Q ++ FreeGroup.invRev B ++ C ++ R ++ S ++
        FreeGroup.invRev C ++ FreeGroup.invRev A :=
  by rfl

/-- Fourth of Frid's five four-leaf word forms, corresponding to the tree shape `(P(QR))S`:
`A B P C Q R C⁻¹ rev(B) S A⁻¹`. -/
def fridForm4 {X : Type*} (A B C P Q R S : List (X × Bool)) : List (X × Bool) :=
  A ++ B ++ P ++ C ++ Q ++ R ++ FreeGroup.invRev C ++ B.reverse ++ S ++ FreeGroup.invRev A

/-- Unfolding formula for `fridForm4`. -/
theorem fridForm4_def {X : Type*} (A B C P Q R S : List (X × Bool)) :
    fridForm4 A B C P Q R S =
      A ++ B ++ P ++ C ++ Q ++ R ++ FreeGroup.invRev C ++ B.reverse ++ S ++ FreeGroup.invRev A :=
  by rfl

/-- Fifth of Frid's five four-leaf word forms, corresponding to the tree shape `((PQ)R)S`:
`A B C P Q C⁻¹ R rev(B) S A⁻¹`. -/
def fridForm5 {X : Type*} (A B C P Q R S : List (X × Bool)) : List (X × Bool) :=
  A ++ B ++ C ++ P ++ Q ++ FreeGroup.invRev C ++ R ++ B.reverse ++ S ++ FreeGroup.invRev A

/-- Unfolding formula for `fridForm5`. -/
theorem fridForm5_def {X : Type*} (A B C P Q R S : List (X × Bool)) :
    fridForm5 A B C P Q R S =
      A ++ B ++ C ++ P ++ Q ++ FreeGroup.invRev C ++ R ++ B.reverse ++ S ++ FreeGroup.invRev A :=
  by rfl

/-- Predicate asserting that a word `w` is a literal instance of one of Frid's five four-leaf forms
with arbitrary words `A, B, C` and palindrome words `P, Q, R, S`. -/
def IsFridFourForm {X : Type*} (w : List (X × Bool)) : Prop :=
  ∃ A B C P Q R S : List (X × Bool),
    IsPalindromeWord P ∧ IsPalindromeWord Q ∧ IsPalindromeWord R ∧ IsPalindromeWord S ∧
      (w = fridForm1 A B C P Q R S ∨
        w = fridForm2 A B C P Q R S ∨
        w = fridForm3 A B C P Q R S ∨
        w = fridForm4 A B C P Q R S ∨
        w = fridForm5 A B C P Q R S)

/-- Defining existential disjunction for `IsFridFourForm`. -/
theorem isFridFourForm_def {X : Type*} (w : List (X × Bool)) :
    IsFridFourForm w ↔
      ∃ A B C P Q R S : List (X × Bool),
        IsPalindromeWord P ∧ IsPalindromeWord Q ∧ IsPalindromeWord R ∧ IsPalindromeWord S ∧
          (w = fridForm1 A B C P Q R S ∨
            w = fridForm2 A B C P Q R S ∨
            w = fridForm3 A B C P Q R S ∨
            w = fridForm4 A B C P Q R S ∨
            w = fridForm5 A B C P Q R S) := Iff.rfl

@[grind =]
theorem isFridFourForm_iff {X : Type*} {w : List (X × Bool)} :
    IsFridFourForm w ↔
      ∃ A B C P Q R S : List (X × Bool),
        IsPalindromeWord P ∧ IsPalindromeWord Q ∧ IsPalindromeWord R ∧ IsPalindromeWord S ∧
          (w = fridForm1 A B C P Q R S ∨
            w = fridForm2 A B C P Q R S ∨
            w = fridForm3 A B C P Q R S ∨
            w = fridForm4 A B C P Q R S ∨
            w = fridForm5 A B C P Q R S) := Iff.rfl

/-- There are exactly `5` ordered full binary trees with `3` internal nodes (`4` leaves). -/
theorem treesOfNumNodesEq_three_card : (BinaryTree.treesOfNumNodesEq 3).card = 5 := by
  rw [BinaryTree.treesOfNumNodesEq_card_eq_catalan, catalan_three]

private lemma isCatalanInstance_four_1_iff {X : Type*} {w : List (X × Bool)} :
    IsCatalanInstance (.node () .nil (.node () .nil (.node () .nil .nil))) w ↔
      ∃ A B C P Q R S : List (X × Bool),
        IsPalindromeWord P ∧ IsPalindromeWord Q ∧ IsPalindromeWord R ∧ IsPalindromeWord S ∧
          w = fridForm1 A B C P Q R S := by
  rw [isCatalanInstance_node_iff]
  have hret : ∀ A : List (X × Bool),
      returnWord (leafCount BinaryTree.nil +
        leafCount (BinaryTree.node () .nil (.node () .nil .nil))) A = FreeGroup.invRev A :=
    fun _ ↦ rfl
  simp only [isCatalanInstance_nil_tree_iff, isCatalanInstance_three_right_iff, hret]
  constructor
  · rintro ⟨A, P, _, hP, ⟨B, C, Q, R, S, hQ, hR, hS, rfl⟩, rfl⟩
    exact ⟨A, B, C, P, Q, R, S, hP, hQ, hR, hS, by simp [fridForm1_def, List.append_assoc]⟩
  · rintro ⟨A, B, C, P, Q, R, S, hP, hQ, hR, hS, rfl⟩
    exact ⟨A, P, B ++ Q ++ C ++ R ++ S ++ FreeGroup.invRev C ++ B.reverse, hP,
      ⟨B, C, Q, R, S, hQ, hR, hS, rfl⟩, by simp [fridForm1_def, List.append_assoc]⟩

private lemma isCatalanInstance_four_2_iff {X : Type*} {w : List (X × Bool)} :
    IsCatalanInstance (.node () .nil (.node () (.node () .nil .nil) .nil)) w ↔
      ∃ A B C P Q R S : List (X × Bool),
        IsPalindromeWord P ∧ IsPalindromeWord Q ∧ IsPalindromeWord R ∧ IsPalindromeWord S ∧
          w = fridForm2 A B C P Q R S := by
  rw [isCatalanInstance_node_iff]
  have hret : ∀ A : List (X × Bool),
      returnWord (leafCount BinaryTree.nil +
        leafCount (BinaryTree.node () (.node () .nil .nil) .nil)) A = FreeGroup.invRev A :=
    fun _ ↦ rfl
  simp only [isCatalanInstance_nil_tree_iff, isCatalanInstance_three_left_iff, hret]
  constructor
  · rintro ⟨A, P, _, hP, ⟨B, C, Q, R, S, hQ, hR, hS, rfl⟩, rfl⟩
    exact ⟨A, B, C, P, Q, R, S, hP, hQ, hR, hS, by simp [fridForm2_def, List.append_assoc]⟩
  · rintro ⟨A, B, C, P, Q, R, S, hP, hQ, hR, hS, rfl⟩
    exact ⟨A, P, B ++ C ++ Q ++ R ++ FreeGroup.invRev C ++ S ++ B.reverse, hP,
      ⟨B, C, Q, R, S, hQ, hR, hS, rfl⟩, by simp [fridForm2_def, List.append_assoc]⟩

private lemma isCatalanInstance_four_3_iff {X : Type*} {w : List (X × Bool)} :
    IsCatalanInstance (.node () (.node () .nil .nil) (.node () .nil .nil)) w ↔
      ∃ A B C P Q R S : List (X × Bool),
        IsPalindromeWord P ∧ IsPalindromeWord Q ∧ IsPalindromeWord R ∧ IsPalindromeWord S ∧
          w = fridForm3 A B C P Q R S := by
  rw [isCatalanInstance_node_iff]
  have hret : ∀ A : List (X × Bool),
      returnWord (leafCount (BinaryTree.node () .nil .nil) +
        leafCount (BinaryTree.node () .nil .nil)) A = FreeGroup.invRev A :=
    fun _ ↦ rfl
  simp only [isCatalanInstance_cherry_iff, hret]
  constructor
  · rintro ⟨A, _, _, ⟨B, P, Q, hP, hQ, rfl⟩, ⟨C, R, S, hR, hS, rfl⟩, rfl⟩
    exact ⟨A, B, C, P, Q, R, S, hP, hQ, hR, hS, by simp [fridForm3_def, List.append_assoc]⟩
  · rintro ⟨A, B, C, P, Q, R, S, hP, hQ, hR, hS, rfl⟩
    exact ⟨A, B ++ P ++ Q ++ FreeGroup.invRev B, C ++ R ++ S ++ FreeGroup.invRev C,
      ⟨B, P, Q, hP, hQ, rfl⟩, ⟨C, R, S, hR, hS, rfl⟩,
      by simp [fridForm3_def, List.append_assoc]⟩

private lemma isCatalanInstance_four_4_iff {X : Type*} {w : List (X × Bool)} :
    IsCatalanInstance (.node () (.node () .nil (.node () .nil .nil)) .nil) w ↔
      ∃ A B C P Q R S : List (X × Bool),
        IsPalindromeWord P ∧ IsPalindromeWord Q ∧ IsPalindromeWord R ∧ IsPalindromeWord S ∧
          w = fridForm4 A B C P Q R S := by
  rw [isCatalanInstance_node_iff]
  have hret : ∀ A : List (X × Bool),
      returnWord (leafCount (BinaryTree.node () .nil (.node () .nil .nil)) +
        leafCount BinaryTree.nil) A = FreeGroup.invRev A :=
    fun _ ↦ rfl
  simp only [isCatalanInstance_three_right_iff, isCatalanInstance_nil_tree_iff, hret]
  constructor
  · rintro ⟨A, _, S, ⟨B, C, P, Q, R, hP, hQ, hR, rfl⟩, hS, rfl⟩
    exact ⟨A, B, C, P, Q, R, S, hP, hQ, hR, hS, by simp [fridForm4_def, List.append_assoc]⟩
  · rintro ⟨A, B, C, P, Q, R, S, hP, hQ, hR, hS, rfl⟩
    exact ⟨A, B ++ P ++ C ++ Q ++ R ++ FreeGroup.invRev C ++ B.reverse, S,
      ⟨B, C, P, Q, R, hP, hQ, hR, rfl⟩, hS, by simp [fridForm4_def, List.append_assoc]⟩

private lemma isCatalanInstance_four_5_iff {X : Type*} {w : List (X × Bool)} :
    IsCatalanInstance (.node () (.node () (.node () .nil .nil) .nil) .nil) w ↔
      ∃ A B C P Q R S : List (X × Bool),
        IsPalindromeWord P ∧ IsPalindromeWord Q ∧ IsPalindromeWord R ∧ IsPalindromeWord S ∧
          w = fridForm5 A B C P Q R S := by
  rw [isCatalanInstance_node_iff]
  have hret : ∀ A : List (X × Bool),
      returnWord (leafCount (BinaryTree.node () (.node () .nil .nil) .nil) +
        leafCount BinaryTree.nil) A = FreeGroup.invRev A :=
    fun _ ↦ rfl
  simp only [isCatalanInstance_three_left_iff, isCatalanInstance_nil_tree_iff, hret]
  constructor
  · rintro ⟨A, _, S, ⟨B, C, P, Q, R, hP, hQ, hR, rfl⟩, hS, rfl⟩
    exact ⟨A, B, C, P, Q, R, S, hP, hQ, hR, hS, by simp [fridForm5_def, List.append_assoc]⟩
  · rintro ⟨A, B, C, P, Q, R, S, hP, hQ, hR, hS, rfl⟩
    exact ⟨A, B ++ C ++ P ++ Q ++ FreeGroup.invRev C ++ R ++ B.reverse, S,
      ⟨B, C, P, Q, R, hP, hQ, hR, rfl⟩, hS, by simp [fridForm5_def, List.append_assoc]⟩

/-- A word `w` is a literal Catalan template instance of one of the `5` ordered full binary trees
with `3` internal nodes (`4` leaves) if and only if `w` belongs to Frid's five four-leaf forms
`IsFridFourForm w`. -/
theorem exists_mem_treesOfNumNodesEq_three_isCatalanInstance_iff {X : Type*}
    {w : List (X × Bool)} :
    (∃ T ∈ BinaryTree.treesOfNumNodesEq 3, IsCatalanInstance T w) ↔ IsFridFourForm w := by
  simp only [BinaryTree.mem_treesOfNumNodesEq, numNodes_eq_three_iff, isFridFourForm_iff]
  constructor
  · rintro ⟨T, rfl | rfl | rfl | rfl | rfl, hT⟩
    · obtain ⟨A, B, C, P, Q, R, S, hP, hQ, hR, hS, hw⟩ := isCatalanInstance_four_1_iff.mp hT
      exact ⟨A, B, C, P, Q, R, S, hP, hQ, hR, hS, Or.inl hw⟩
    · obtain ⟨A, B, C, P, Q, R, S, hP, hQ, hR, hS, hw⟩ := isCatalanInstance_four_2_iff.mp hT
      exact ⟨A, B, C, P, Q, R, S, hP, hQ, hR, hS, Or.inr (Or.inl hw)⟩
    · obtain ⟨A, B, C, P, Q, R, S, hP, hQ, hR, hS, hw⟩ := isCatalanInstance_four_3_iff.mp hT
      exact ⟨A, B, C, P, Q, R, S, hP, hQ, hR, hS, Or.inr (Or.inr (Or.inl hw))⟩
    · obtain ⟨A, B, C, P, Q, R, S, hP, hQ, hR, hS, hw⟩ := isCatalanInstance_four_4_iff.mp hT
      exact ⟨A, B, C, P, Q, R, S, hP, hQ, hR, hS, Or.inr (Or.inr (Or.inr (Or.inl hw)))⟩
    · obtain ⟨A, B, C, P, Q, R, S, hP, hQ, hR, hS, hw⟩ := isCatalanInstance_four_5_iff.mp hT
      exact ⟨A, B, C, P, Q, R, S, hP, hQ, hR, hS, Or.inr (Or.inr (Or.inr (Or.inr hw)))⟩
  · rintro ⟨A, B, C, P, Q, R, S, hP, hQ, hR, hS, hw | hw | hw | hw | hw⟩
    · exact ⟨_, Or.inl rfl,
        isCatalanInstance_four_1_iff.mpr ⟨A, B, C, P, Q, R, S, hP, hQ, hR, hS, hw⟩⟩
    · exact ⟨_, Or.inr (Or.inl rfl),
        isCatalanInstance_four_2_iff.mpr ⟨A, B, C, P, Q, R, S, hP, hQ, hR, hS, hw⟩⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)),
        isCatalanInstance_four_3_iff.mpr ⟨A, B, C, P, Q, R, S, hP, hQ, hR, hS, hw⟩⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inl rfl))),
        isCatalanInstance_four_4_iff.mpr ⟨A, B, C, P, Q, R, S, hP, hQ, hR, hS, hw⟩⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr rfl))),
        isCatalanInstance_four_5_iff.mpr ⟨A, B, C, P, Q, R, S, hP, hQ, hR, hS, hw⟩⟩

/-- A word `w` is a literal Catalan template instance of some `4`-leaf ordered full binary tree if
and only if `w` belongs to Frid's five four-leaf forms `IsFridFourForm w`. -/
theorem exists_leafCount_eq_four_isCatalanInstance_iff {X : Type*} {w : List (X × Bool)} :
    (∃ T : BinaryTree Unit, leafCount T = 4 ∧ IsCatalanInstance T w) ↔ IsFridFourForm w := by
  simp only [← mem_treesOfNumNodesEq_iff_leafCount (by decide : 1 ≤ 4),
    show 4 - 1 = 3 from rfl]
  exact exists_mem_treesOfNumNodesEq_three_isCatalanInstance_iff

end Papers.arxiv_2609_17027
