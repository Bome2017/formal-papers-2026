module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Treschev \\ Steklov Mathematical
   Institute of Russian Academy of Sciences, "Combinatorics of Hamiltonian Normal Forms",
   arXiv:2605.02839 (v2), https://arxiv.org/abs/2605.02839, DOI:
   https://doi.org/10.1134/s1560354726050035. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Tree.Basic
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Papers.arxiv_2605_02839.Defs
public import Papers.arxiv_2605_02839.FullBinaryTrees

/-!
# Marked Full Binary Trees and Neighboring Leaf Pairs

This module formalizes the marked full binary tree ($\mathcal{T}_s^\circ$) theory from
Section 2.5, Section 7, and Section 8 of D. Treschev, *Combinatorics of Hamiltonian Normal Forms*
(`arXiv:2605.02839` v2):

- Marked full binary trees (`MFBT := BinaryTree Bool`), where `false` encodes an unmarked internal
  vertex (ordinary product $t_1 t_2$, `mulMFBT`) and `true` encodes a marked internal vertex
  ($\circ$-product $t_1 \circ t_2$, `cmulMFBT`), together with `toFBT`, `FBT.toMFBT`, and
  `numVerticesM_eq`.
- The finite sets $\mathcal{T}_s^\circ$ (`markedTreesOfLeaves`) and their enumeration
  $\#\mathcal{T}_{s+1}^\circ = 2^s C_s$ (`card_markedTreesOfLeaves_succ`).
- Right factorizations (`rightProductM`, `basicRightFactorsM`, `rightBackslashLenM`),
  Lemma 7.1 (`\label{lem:right+}`, `lem_right_unique`, `lem_right_length`,
  `lem_right_all_factorizations`), and Example 7.1 (`example7_1MarkedTree`).
- Definition 2.2 (`\label{dfn:pair}`, `leafPairOfVertex`, `leafPairOfVertex_spec`,
  `leafPairOfVertex_bijective`), associating each internal vertex path with a unique adjacent
  pair of leaves.
- The multilinear operator $Q[t]$ (`opQMarked`) for $t \in \mathcal{T}_s^\circ$, Equations (8.1)
  and (8.2) (`\label{homom}`, `opQMarked_mul`, `opQMarked_cmul`), and the
  example (`\label{mfbt}`, `opQMarked_example_mfbt`).
- Marked backslash codes (`backslashCodeM`), Lemma 7.2, and
  Corollary 7.1 (`cor_backslashCodeM_injective`) are formalized in `MarkedBackslashCodes.lean`.
-/

namespace Papers.arxiv_2605_02839

open scoped BigOperators

public section

/-! ## Section 2.5 & Section 7: Marked Full Binary Trees and Enumeration -/

/-- A marked full binary tree (MFBT) $t \in \mathcal{T}^\circ$, modeled as `BinaryTree Bool`:
`.nil` represents $\tau$, `.node false t₁ t₂` represents $t_1 t_2$, and `.node true t₁ t₂`
represents $t_1 \circ t_2$. -/
abbrev MFBT : Type := BinaryTree Bool

/-- The simplest marked full binary tree $\tau \in \mathcal{T}_1^\circ$. -/
def tauMFBT : MFBT := BinaryTree.nil

theorem tauMFBT_def : tauMFBT = BinaryTree.nil := by rfl

/-- Ordinary product $t_1 t_2$ of two marked full binary trees (unmarked root). -/
def mulMFBT (t₁ t₂ : MFBT) : MFBT := BinaryTree.node false t₁ t₂

@[simp] theorem mulMFBT_apply (t₁ t₂ : MFBT) :
    mulMFBT t₁ t₂ = BinaryTree.node false t₁ t₂ := by rfl

/-- Marked product $t_1 \circ t_2$ of two marked full binary trees (marked root). -/
def cmulMFBT (t₁ t₂ : MFBT) : MFBT := BinaryTree.node true t₁ t₂

@[simp] theorem cmulMFBT_apply (t₁ t₂ : MFBT) :
    cmulMFBT t₁ t₂ = BinaryTree.node true t₁ t₂ := by rfl

@[simp] theorem numLeaves_tauMFBT : tauMFBT.numLeaves = 1 := by rfl

theorem numLeaves_eq_one_iff_MFBT (t : MFBT) : t.numLeaves = 1 ↔ t = .nil := by
  cases t with
  | nil => simp
  | node _ t₁ t₂ =>
    have h₁ := t₁.numLeaves_pos; have h₂ := t₂.numLeaves_pos
    simp only [BinaryTree.numLeaves, reduceCtorEq, iff_false]; omega

/-- Total number of vertices (internal nodes and leaves) of a marked full binary tree $t$. -/
def numVerticesM (t : MFBT) : ℕ := t.numNodes + t.numLeaves

@[simp] theorem numVerticesM_nil : numVerticesM .nil = 1 := by rfl

@[simp] theorem numVerticesM_node (b : Bool) (t₁ t₂ : MFBT) :
    numVerticesM (.node b t₁ t₂) = numVerticesM t₁ + numVerticesM t₂ + 1 := by
  simp only [numVerticesM, BinaryTree.numNodes, BinaryTree.numLeaves]; omega

/-- Any marked full binary tree $t \in \mathcal{T}_s^\circ$ with $s$ leaves has $2s - 1$
vertices. -/
theorem numVerticesM_eq (t : MFBT) : numVerticesM t = 2 * t.numLeaves - 1 := by
  have h := t.numLeaves_eq_numNodes_succ; have hp := t.numLeaves_pos
  rw [numVerticesM]; omega

/-- Forget all vertex marks, projecting an `MFBT` to its underlying unmarked `FBT`. -/
def toFBT : MFBT → FBT
  | .nil => .nil
  | .node _ t₁ t₂ => .node () (toFBT t₁) (toFBT t₂)

@[simp] theorem toFBT_nil : toFBT .nil = .nil := by rfl
@[simp] theorem toFBT_node (b : Bool) (t₁ t₂ : MFBT) :
    toFBT (.node b t₁ t₂) = .node () (toFBT t₁) (toFBT t₂) := by rfl

/-- Embed an unmarked `FBT` as an `MFBT` with all internal vertices unmarked. -/
def FBT.toMFBT : FBT → MFBT
  | .nil => .nil
  | .node _ t₁ t₂ => .node false (FBT.toMFBT t₁) (FBT.toMFBT t₂)

@[simp] theorem FBT.toMFBT_nil : FBT.toMFBT .nil = .nil := by rfl
@[simp] theorem FBT.toMFBT_node (t₁ t₂ : FBT) :
    FBT.toMFBT (.node () t₁ t₂) = .node false t₁.toMFBT t₂.toMFBT := by rfl

@[simp] theorem toFBT_toMFBT (t : FBT) : toFBT t.toMFBT = t := by
  induction t with
  | nil => rfl
  | node u _ _ ih₁ ih₂ => cases u; simp [ih₁, ih₂]

@[simp] theorem numLeaves_toFBT (t : MFBT) : (toFBT t).numLeaves = t.numLeaves := by
  induction t with | nil => simp | node _ _ _ ih₁ ih₂ => simp [ih₁, ih₂]

@[simp] theorem numLeaves_toMFBT (t : FBT) : t.toMFBT.numLeaves = t.numLeaves := by
  induction t with
  | nil => simp
  | node u _ _ ih₁ ih₂ => cases u; simp [ih₁, ih₂]

/-- The finite set $\mathcal{T}_s^\circ$ of all marked full binary trees with $s$ leaves. -/
def markedTreesOfLeaves : ℕ → Finset MFBT
  | 0 => ∅
  | 1 => {.nil}
  | s + 2 =>
    (Finset.univ : Finset (Fin (s + 1))).biUnion fun i =>
      (Finset.univ : Finset Bool).biUnion fun b =>
        (markedTreesOfLeaves (i.val + 1)).biUnion fun t₁ =>
          (markedTreesOfLeaves (s - i.val + 1)).image fun t₂ => .node b t₁ t₂
termination_by s => s
decreasing_by all_goals have := i.isLt; omega

@[simp] theorem markedTreesOfLeaves_zero : markedTreesOfLeaves 0 = ∅ := by rw [markedTreesOfLeaves]
@[simp] theorem markedTreesOfLeaves_one : markedTreesOfLeaves 1 = {.nil} := by
  rw [markedTreesOfLeaves]

theorem markedTreesOfLeaves_succ_succ (s : ℕ) :
    markedTreesOfLeaves (s + 2) =
      (Finset.univ : Finset (Fin (s + 1))).biUnion fun i =>
        (Finset.univ : Finset Bool).biUnion fun b =>
          (markedTreesOfLeaves (i.val + 1)).biUnion fun t₁ =>
            (markedTreesOfLeaves (s - i.val + 1)).image fun t₂ => .node b t₁ t₂ := by
  rw [markedTreesOfLeaves]

/-- A marked tree $t$ belongs to $\mathcal{T}_s^\circ$ (`markedTreesOfLeaves s`) iff
$t.\mathrm{numLeaves} = s$. -/
theorem mem_markedTreesOfLeaves_iff (s : ℕ) (t : MFBT) :
    t ∈ markedTreesOfLeaves s ↔ t.numLeaves = s := by
  induction s using Nat.strong_induction_on generalizing t with
  | ind s ih =>
    rcases s with _ | _ | s
    · have hp := t.numLeaves_pos
      simp only [markedTreesOfLeaves_zero, Finset.notMem_empty]
      exact ⟨False.elim, fun h => by omega⟩
    · rw [Nat.zero_add, markedTreesOfLeaves_one, Finset.mem_singleton, numLeaves_eq_one_iff_MFBT]
    · rw [markedTreesOfLeaves_succ_succ]
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨i, b, t₁, ht₁, t₂, ht₂, rfl⟩
        have h₁ := (ih (i.val + 1) (by omega) t₁).mp ht₁
        have h₂ := (ih (s - i.val + 1) (by omega) t₂).mp ht₂
        simp only [BinaryTree.numLeaves, h₁, h₂]; have := i.isLt; omega
      · intro ht; cases t with
        | nil => simp at ht
        | node b t₁ t₂ =>
          simp only [BinaryTree.numLeaves] at ht
          have h₁ := t₁.numLeaves_pos; have h₂ := t₂.numLeaves_pos
          refine ⟨⟨t₁.numLeaves - 1, by omega⟩, b, t₁, ?_, t₂, ?_, rfl⟩
          · rw [ih (t₁.numLeaves - 1 + 1) (by omega)]; omega
          · rw [ih (s - (t₁.numLeaves - 1) + 1) (by omega)]; omega

/-- Summation over $\mathcal{T}_{s+2}^\circ$ decomposes along the root split $t = t_1 \cdot_b t_2$
with $b \in \mathrm{Bool}$, $t_1 \in \mathcal{T}_{i+1}^\circ$, and
$t_2 \in \mathcal{T}_{s-i+1}^\circ$. -/
theorem sum_markedTreesOfLeaves_succ_succ {M : Type*} [AddCommMonoid M] (s : ℕ) (f : MFBT → M) :
    ∑ t ∈ markedTreesOfLeaves (s + 2), f t =
      ∑ i : Fin (s + 1), ∑ b : Bool, ∑ t₁ ∈ markedTreesOfLeaves (i.val + 1),
        ∑ t₂ ∈ markedTreesOfLeaves (s - i.val + 1), f (.node b t₁ t₂) := by
  rw [markedTreesOfLeaves_succ_succ, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun b _ => ?_; rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun t₁ _ => ?_
        rw [Finset.sum_image]
        intro u₁ _ u₂ _ h
        exact (BinaryTree.node.inj h).2.2
      · intro u₁ _ u₂ _ hne
        refine Finset.disjoint_left.mpr fun t ht₁ ht₂ => ?_
        rcases Finset.mem_image.mp ht₁ with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp ht₂ with ⟨_, _, hEq⟩
        exact hne (BinaryTree.node.inj hEq).2.1.symm
    · intro b₁ _ b₂ _ hne
      refine Finset.disjoint_left.mpr fun t ht₁ ht₂ => ?_
      rcases Finset.mem_biUnion.mp ht₁ with ⟨_, _, ht₁'⟩
      rcases Finset.mem_image.mp ht₁' with ⟨_, _, rfl⟩
      rcases Finset.mem_biUnion.mp ht₂ with ⟨_, _, ht₂'⟩
      rcases Finset.mem_image.mp ht₂' with ⟨_, _, hEq⟩
      exact hne (BinaryTree.node.inj hEq).1.symm
  · intro i _ j _ hij
    refine Finset.disjoint_left.mpr fun t hti htj => ?_
    rcases Finset.mem_biUnion.mp hti with ⟨_, _, hti_b⟩
    rcases Finset.mem_biUnion.mp hti_b with ⟨u₁, hu₁, hti'⟩
    rcases Finset.mem_image.mp hti' with ⟨_, _, rfl⟩
    rcases Finset.mem_biUnion.mp htj with ⟨_, _, htj_b⟩
    rcases Finset.mem_biUnion.mp htj_b with ⟨u₂, hu₂, htj'⟩
    rcases Finset.mem_image.mp htj' with ⟨_, _, hEq⟩
    have hu : u₁ = u₂ := (BinaryTree.node.inj hEq).2.1.symm
    subst hu
    have h₁ := (mem_markedTreesOfLeaves_iff (i.val + 1) u₁).mp hu₁
    have h₂ := (mem_markedTreesOfLeaves_iff (j.val + 1) u₁).mp hu₂
    apply hij; ext; omega

/-- Enumeration of $\mathcal{T}_{s+1}^\circ$: the number of marked full binary trees with
$s + 1$ leaves equals $2^s C_s$. -/
theorem card_markedTreesOfLeaves_succ (s : ℕ) :
    (markedTreesOfLeaves (s + 1)).card = 2 ^ s * catalan s := by
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    rcases s with _ | s
    · simp
    · rw [Finset.card_eq_sum_ones, sum_markedTreesOfLeaves_succ_succ, catalan_succ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi₁ : i.val < s + 1 := i.isLt; have hi₂ : s - i.val < s + 1 := by omega
      simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_bool,
        ih i.val hi₁, ih (s - i.val) hi₂]
      calc 2 * (2 ^ i.val * catalan i.val * (2 ^ (s - i.val) * catalan (s - i.val)))
          = 2 * (2 ^ i.val * 2 ^ (s - i.val)) * (catalan i.val * catalan (s - i.val)) := by ring
        _ = 2 ^ (s + 1) * (catalan i.val * catalan (s - i.val)) := by
            rw [← pow_add, show i.val + (s - i.val) = s by omega, pow_succ']

/-! ## Section 7.1: Marked Right Factorizations and Lemma 7.1 -/

/-- Right-associated product of a list of `(factor, isMarked)` pairs onto a base tree. -/
def rightProductM (factors : List (MFBT × Bool)) (base : MFBT) : MFBT :=
  factors.foldr (fun p acc => BinaryTree.node p.2 p.1 acc) base

@[simp] theorem rightProductM_nil (base : MFBT) : rightProductM [] base = base := by rfl
@[simp] theorem rightProductM_cons (p : MFBT × Bool) (fs : List (MFBT × Bool)) (base : MFBT) :
    rightProductM (p :: fs) base = BinaryTree.node p.2 p.1 (rightProductM fs base) := by rfl

theorem rightProductM_append (f₁ f₂ : List (MFBT × Bool)) (base : MFBT) :
    rightProductM (f₁ ++ f₂) base = rightProductM f₁ (rightProductM f₂ base) := by
  induction f₁ with | nil => rfl | cons _ _ ih => simp [ih]

/-- The list of `(factor, isMarked)` pairs above $\tau$ in the basic right factorization of
$t \in \mathcal{T}^\circ$ (Lemma 7.1). -/
def basicRightFactorsM : MFBT → List (MFBT × Bool)
  | .nil => []
  | .node b t₁ t₂ => (t₁, b) :: basicRightFactorsM t₂

@[simp] theorem basicRightFactorsM_nil : basicRightFactorsM .nil = [] := by rfl
@[simp] theorem basicRightFactorsM_node (b : Bool) (t₁ t₂ : MFBT) :
    basicRightFactorsM (.node b t₁ t₂) = (t₁, b) :: basicRightFactorsM t₂ := by rfl

/-- Number of vertices on the right backslash line of a marked full binary tree $t$. -/
def rightBackslashLenM : MFBT → ℕ
  | .nil => 1
  | .node _ _ t₂ => rightBackslashLenM t₂ + 1

@[simp] theorem rightBackslashLenM_nil : rightBackslashLenM .nil = 1 := by rfl
@[simp] theorem rightBackslashLenM_node (b : Bool) (t₁ t₂ : MFBT) :
    rightBackslashLenM (.node b t₁ t₂) = rightBackslashLenM t₂ + 1 := by rfl

theorem rightBackslashLenM_pos (t : MFBT) : 1 ≤ rightBackslashLenM t := by
  cases t <;> simp

theorem rightBackslashLenM_le_numLeaves (t : MFBT) : rightBackslashLenM t ≤ t.numLeaves := by
  induction t with
  | nil => exact le_rfl
  | node _ t₁ _ _ ih₂ =>
    have h₁ := t₁.numLeaves_pos; simp only [rightBackslashLenM_node, BinaryTree.numLeaves]; omega

@[simp] theorem rightProductM_basicRightFactorsM (t : MFBT) :
    rightProductM (basicRightFactorsM t) .nil = t := by
  induction t with | nil => rfl | node _ _ _ _ ih₂ => simp [ih₂]

@[simp] theorem basicRightFactorsM_rightProductM (factors : List (MFBT × Bool)) (base : MFBT) :
    basicRightFactorsM (rightProductM factors base) = factors ++ basicRightFactorsM base := by
  induction factors with | nil => rfl | cons _ _ ih => simp [ih]

/-- Lemma 7.1 (`\label{lem:right+}`, uniqueness): `rightProductM factors .nil = t` iff
`factors = basicRightFactorsM t`. -/
theorem lem_right_unique (t : MFBT) (factors : List (MFBT × Bool)) :
    rightProductM factors .nil = t ↔ factors = basicRightFactorsM t :=
  ⟨fun h => by simpa using congrArg basicRightFactorsM h,
    by rintro rfl; exact rightProductM_basicRightFactorsM t⟩

/-- Lemma 7.1 (`\label{lem:right+}`, length): `(basicRightFactorsM t).length + 1` equals the
number of vertices on the right backslash line of $t$. -/
theorem lem_right_length (t : MFBT) :
    (basicRightFactorsM t).length + 1 = rightBackslashLenM t := by
  induction t with | nil => rfl | node _ _ _ _ ih₂ => simp [← ih₂]

/-- Lemma 7.1 (`\label{lem:right+}`, all right factorizations): any right factorization
$t = t_k \cdots t_{l+1} \cdot \hat t_l$ groups a suffix $\hat t_l = t_l \cdots t_1$ of the basic
right factorization of $t$. -/
theorem lem_right_all_factorizations (t : MFBT) (factors : List (MFBT × Bool)) (base : MFBT) :
    rightProductM factors base = t ↔
      ∃ m ≤ (basicRightFactorsM t).length,
        factors = (basicRightFactorsM t).take m ∧
          base = rightProductM ((basicRightFactorsM t).drop m) .nil := by
  constructor
  · intro h
    have hbf : basicRightFactorsM t = factors ++ basicRightFactorsM base := by
      rw [← h, basicRightFactorsM_rightProductM]
    refine ⟨factors.length, ?_, ?_, ?_⟩
    · rw [hbf, List.length_append]; omega
    · rw [hbf, List.take_left]
    · rw [hbf, List.drop_left, rightProductM_basicRightFactorsM]
  · rintro ⟨m, _, rfl, rfl⟩
    rw [← rightProductM_append, List.take_append_drop, rightProductM_basicRightFactorsM]

/-- The 5-leaf marked tree from Example 7.1 (`hamcomb05.tex:1051-1067`),
$(\tau \circ \tau)\,\tau\,\tau\circ\tau$. -/
def example7_1MarkedTree : MFBT :=
  mulMFBT (cmulMFBT tauMFBT tauMFBT) (mulMFBT tauMFBT (cmulMFBT tauMFBT tauMFBT))

/-- Example 7.1 (`hamcomb05.tex:1051-1067`): basic right factorization of
`example7_1MarkedTree`. -/
theorem basicRightFactorsM_example7_1MarkedTree :
    basicRightFactorsM example7_1MarkedTree =
      [(BinaryTree.node true .nil .nil, false), (.nil, false), (.nil, true)] := by rfl

theorem rightProductM_example7_1MarkedTree :
    rightProductM [(BinaryTree.node true .nil .nil, false), (.nil, false), (.nil, true)] .nil =
      example7_1MarkedTree := by rfl

/-! ## Section 2.5: Neighboring Leaf Pairs Associated with Internal Vertices (Definition 2.2) -/

/-- Test whether a `Bool` path (`false` = left, `true` = right) addresses an internal vertex
of $t$. -/
def isInternalPath : MFBT → List Bool → Bool
  | .nil, _ => false
  | .node _ _ _, [] => true
  | .node _ l _, false :: p => isInternalPath l p
  | .node _ _ r, true :: p => isInternalPath r p

/-- Subtree rooted at path `p` in `t`, or `none` if `p` leaves `t`. -/
def subtreeAt : MFBT → List Bool → Option MFBT
  | t, [] => some t
  | .nil, _ :: _ => none
  | .node _ l _, false :: p => subtreeAt l p
  | .node _ _ r, true :: p => subtreeAt r p

/-- Path from the root of `t` to its leftmost leaf. -/
def leftmostLeafPath : MFBT → List Bool
  | .nil => []
  | .node _ l _ => false :: leftmostLeafPath l

/-- Path from the root of `t` to its rightmost leaf. -/
def rightmostLeafPath : MFBT → List Bool
  | .nil => []
  | .node _ _ r => true :: rightmostLeafPath r

@[simp] theorem rightmostLeafPath_nil : rightmostLeafPath .nil = [] := by rfl
@[simp] theorem rightmostLeafPath_node (b : Bool) (l r : MFBT) :
    rightmostLeafPath (.node b l r) = true :: rightmostLeafPath r := by rfl

/-- Left-to-right 0-based leaf index of a leaf path in `t`, or `none` if not a leaf path. -/
def leafIndexOfPath : MFBT → List Bool → Option ℕ
  | .nil, [] => some 0
  | .nil, _ :: _ => none
  | .node _ _ _, [] => none
  | .node _ l _, false :: q => leafIndexOfPath l q
  | .node _ l r, true :: q => (leafIndexOfPath r q).map (l.numLeaves + ·)

/-- Definition 2.2 (`\label{dfn:pair}`, `hamcomb05.tex:478-482`):
to an internal vertex path `p` (`false` = left, `true` = right) in $t$, associate the 0-based
indices `(j, j + 1)` of the rightmost leaf of its left subtree and leftmost leaf of its right
subtree. -/
def leafPairOfVertex : MFBT → List Bool → Option (ℕ × ℕ)
  | .nil, _ => none
  | .node _ l _, [] => some (l.numLeaves - 1, l.numLeaves)
  | .node _ l _, false :: p => leafPairOfVertex l p
  | .node _ l r, true :: p =>
    (leafPairOfVertex r p).map fun q => (l.numLeaves + q.1, l.numLeaves + q.2)

@[simp] theorem leafPairOfVertex_nil (p : List Bool) : leafPairOfVertex .nil p = none := by rfl
@[simp] theorem leafPairOfVertex_node_nil (b : Bool) (l r : MFBT) :
    leafPairOfVertex (.node b l r) [] = some (l.numLeaves - 1, l.numLeaves) := by rfl
@[simp] theorem leafPairOfVertex_node_false (b : Bool) (l r : MFBT) (p : List Bool) :
    leafPairOfVertex (.node b l r) (false :: p) = leafPairOfVertex l p := by rfl
@[simp] theorem leafPairOfVertex_node_true (b : Bool) (l r : MFBT) (p : List Bool) :
    leafPairOfVertex (.node b l r) (true :: p) =
      (leafPairOfVertex r p).map fun q => (l.numLeaves + q.1, l.numLeaves + q.2) := by rfl

private theorem leafIndexOfPath_leftmostLeafPath (t : MFBT) :
    leafIndexOfPath t (leftmostLeafPath t) = some 0 := by
  induction t with
  | nil => rfl
  | node _ _ _ ih _ => simp [leftmostLeafPath, leafIndexOfPath, ih]

private theorem leafIndexOfPath_rightmostLeafPath (t : MFBT) :
    leafIndexOfPath t (rightmostLeafPath t) = some (t.numLeaves - 1) := by
  induction t with
  | nil => rfl
  | node _ _ r _ ih =>
    have hr := r.numLeaves_pos
    simp only [rightmostLeafPath, leafIndexOfPath, ih, Option.map_some, BinaryTree.numLeaves]
    congr 2; omega

private theorem leafPairOfVertex_subtree (t : MFBT) (p : List Bool) (j₁ j₂ : ℕ)
    (hp : leafPairOfVertex t p = some (j₁, j₂)) :
    j₂ = j₁ + 1 ∧ j₂ < t.numLeaves ∧
    ∃ b l r, subtreeAt t p = some (.node b l r) ∧
      leafIndexOfPath t (p ++ false :: rightmostLeafPath l) = some j₁ ∧
      leafIndexOfPath t (p ++ true :: leftmostLeafPath r) = some j₂ := by
  induction t generalizing p j₁ j₂ with
  | nil => simp at hp
  | node b₀ l₀ r₀ ih₁ ih₂ =>
    have hl₀ := l₀.numLeaves_pos; have hr₀ := r₀.numLeaves_pos
    cases p with
    | nil =>
      simp only [leafPairOfVertex_node_nil, Option.some.injEq, Prod.mk.injEq] at hp
      rcases hp with ⟨rfl, rfl⟩
      exact ⟨by omega, by simp; omega, b₀, l₀, r₀, rfl,
        by simp [leafIndexOfPath, leafIndexOfPath_rightmostLeafPath],
        by simp [leafIndexOfPath, leafIndexOfPath_leftmostLeafPath]⟩
    | cons dir p =>
      cases dir with
      | false =>
        rcases ih₁ p j₁ j₂ hp with ⟨rfl, hlt, b, l, r, hs, hi₁, hi₂⟩
        exact ⟨rfl, by simp; omega, b, l, r, hs,
          by simp only [List.cons_append, leafIndexOfPath, hi₁],
          by simp only [List.cons_append, leafIndexOfPath, hi₂]⟩
      | true =>
        simp only [leafPairOfVertex_node_true, Option.map_eq_some_iff] at hp
        rcases hp with ⟨⟨a, c⟩, hac, hEq⟩
        rcases ih₂ p a c hac with ⟨rfl, hlt, b, l, r, hs, hi₁, hi₂⟩
        have e₁ : l₀.numLeaves + a = j₁ := congrArg Prod.fst hEq
        have e₂ : l₀.numLeaves + (a + 1) = j₂ := congrArg Prod.snd hEq
        exact ⟨by omega, by simp; omega, b, l, r, hs,
          by simp only [List.cons_append, leafIndexOfPath, hi₁, Option.map_some, e₁],
          by simp only [List.cons_append, leafIndexOfPath, hi₂, Option.map_some, e₂]⟩

private theorem isInternalPath_iff_isSome_leafPairOfVertex (t : MFBT) (p : List Bool) :
    isInternalPath t p = true ↔ (leafPairOfVertex t p).isSome := by
  induction t generalizing p with
  | nil => cases p <;> simp [isInternalPath]
  | node _ l r ih₁ ih₂ =>
    cases p with
    | nil => simp [isInternalPath]
    | cons dir p => cases dir <;> simp [isInternalPath, ih₁, ih₂]

/-- Definition 2.2: `leafPairOfVertex t p` is defined iff `p` is a valid
internal vertex path, and returns `(j, j + 1)` where `j < t.numLeaves - 1` is the rightmost leaf
of the left subtree of `p` and `j + 1` is the leftmost leaf of the right subtree of `p`. -/
theorem leafPairOfVertex_spec (t : MFBT) (p : List Bool) :
    (isInternalPath t p = true ↔ (leafPairOfVertex t p).isSome) ∧
    (∀ j₁ j₂, leafPairOfVertex t p = some (j₁, j₂) →
      j₂ = j₁ + 1 ∧ j₂ < t.numLeaves ∧
      ∃ b l r, subtreeAt t p = some (.node b l r) ∧
        leafIndexOfPath t (p ++ false :: rightmostLeafPath l) = some j₁ ∧
        leafIndexOfPath t (p ++ true :: leftmostLeafPath r) = some j₂) :=
  ⟨isInternalPath_iff_isSome_leafPairOfVertex t p, fun j₁ j₂ hp =>
    leafPairOfVertex_subtree t p j₁ j₂ hp⟩

private theorem leafPairOfVertex_fst_lt {t : MFBT} {p : List Bool}
    (hp : isInternalPath t p = true) :
    (leafPairOfVertex t p).elim 0 Prod.fst < t.numLeaves - 1 := by
  rcases Option.isSome_iff_exists.mp
    ((isInternalPath_iff_isSome_leafPairOfVertex t p).mp hp) with ⟨⟨j₁, j₂⟩, hj⟩
  rcases leafPairOfVertex_subtree t p j₁ j₂ hj with ⟨rfl, hlt, _⟩
  simp only [hj, Option.elim_some]; omega

/-- Map each valid internal vertex path of `t` to its adjacent leaf-pair index in
`Fin (t.numLeaves - 1)` (Definition 2.2). -/
def leafPairIndex (t : MFBT) (p : {p : List Bool // isInternalPath t p = true}) :
    Fin (t.numLeaves - 1) :=
  ⟨(leafPairOfVertex t p.1).elim 0 Prod.fst, leafPairOfVertex_fst_lt p.2⟩

theorem leafPairIndex_eq (t : MFBT) (p : {p : List Bool // isInternalPath t p = true}) :
    leafPairOfVertex t p.1 = some ((leafPairIndex t p).1, (leafPairIndex t p).1 + 1) := by
  rcases Option.isSome_iff_exists.mp
    ((isInternalPath_iff_isSome_leafPairOfVertex t p.1).mp p.2) with ⟨⟨j₁, j₂⟩, hj⟩
  rcases leafPairOfVertex_subtree t p.1 j₁ j₂ hj with ⟨rfl, _⟩
  simp [leafPairIndex, hj]

private theorem internalPathOfIndex_exists (t : MFBT) (j : ℕ) (hj : j < t.numLeaves - 1) :
    ∃ p : List Bool, isInternalPath t p = true ∧ leafPairOfVertex t p = some (j, j + 1) := by
  induction t generalizing j with
  | nil => simp at hj
  | node _ l r ih₁ ih₂ =>
    have hl := l.numLeaves_pos; have hr := r.numLeaves_pos
    simp only [BinaryTree.numLeaves] at hj
    rcases lt_trichotomy (j + 1) l.numLeaves with hlt | heq | hgt
    · rcases ih₁ j (by omega) with ⟨p, hint, hpair⟩
      exact ⟨false :: p, by simp [isInternalPath, hint], by simp [hpair]⟩
    · exact ⟨[], by simp [isInternalPath], by simp [show l.numLeaves = j + 1 by omega]⟩
    · rcases ih₂ (j - l.numLeaves) (by omega) with ⟨p, hint, hpair⟩
      refine ⟨true :: p, by simp [isInternalPath, hint], ?_⟩
      simp only [leafPairOfVertex_node_true, hpair, Option.map_some]; congr 2 <;> omega

private theorem leafPairOfVertex_inj :
    ∀ (t : MFBT) (p₁ p₂ : List Bool) (j : ℕ),
      leafPairOfVertex t p₁ = some (j, j + 1) →
      leafPairOfVertex t p₂ = some (j, j + 1) → p₁ = p₂
  | .nil, _, _, _, h₁, _ => by simp at h₁
  | .node _ _ _, [], [], _, _, _ => rfl
  | .node _ l _, false :: p₁, false :: p₂, j, h₁, h₂ =>
    congrArg (false :: ·) (leafPairOfVertex_inj l p₁ p₂ j h₁ h₂)
  | .node _ l r, true :: p₁, true :: p₂, j, h₁, h₂ => by
    simp only [leafPairOfVertex_node_true, Option.map_eq_some_iff] at h₁ h₂
    rcases h₁ with ⟨⟨a₁, c₁⟩, hac₁, hEq₁⟩; rcases h₂ with ⟨⟨a₂, c₂⟩, hac₂, hEq₂⟩
    rcases leafPairOfVertex_subtree r p₁ a₁ c₁ hac₁ with ⟨rfl, _⟩
    rcases leafPairOfVertex_subtree r p₂ a₂ c₂ hac₂ with ⟨rfl, _⟩
    have ha : a₁ = a₂ := by
      have e₁ := congrArg Prod.fst hEq₁; have e₂ := congrArg Prod.fst hEq₂; omega
    subst ha; exact congrArg (true :: ·) (leafPairOfVertex_inj r p₁ p₂ a₁ hac₁ hac₂)
  | .node _ l _, [], false :: p₂, j, h₁, h₂ => by
    simp only [leafPairOfVertex_node_nil, Option.some.injEq, Prod.mk.injEq] at h₁
    have := (leafPairOfVertex_subtree l p₂ j (j + 1) h₂).2.1; omega
  | .node _ l _, false :: p₁, [], j, h₁, h₂ => by
    simp only [leafPairOfVertex_node_nil, Option.some.injEq, Prod.mk.injEq] at h₂
    have := (leafPairOfVertex_subtree l p₁ j (j + 1) h₁).2.1; omega
  | .node _ _ _, [], true :: p₂, j, h₁, h₂ => by
    simp only [leafPairOfVertex_node_nil, Option.some.injEq, Prod.mk.injEq] at h₁
    simp only [leafPairOfVertex_node_true, Option.map_eq_some_iff] at h₂
    rcases h₂ with ⟨_, _, hEq⟩; have := congrArg Prod.fst hEq; omega
  | .node _ _ _, true :: p₁, [], j, h₁, h₂ => by
    simp only [leafPairOfVertex_node_nil, Option.some.injEq, Prod.mk.injEq] at h₂
    simp only [leafPairOfVertex_node_true, Option.map_eq_some_iff] at h₁
    rcases h₁ with ⟨_, _, hEq⟩; have := congrArg Prod.fst hEq; omega
  | .node _ l _, false :: p₁, true :: p₂, j, h₁, h₂ => by
    have := (leafPairOfVertex_subtree l p₁ j (j + 1) h₁).2.1
    simp only [leafPairOfVertex_node_true, Option.map_eq_some_iff] at h₂
    rcases h₂ with ⟨_, _, hEq⟩; have := congrArg Prod.fst hEq; omega
  | .node _ l _, true :: p₁, false :: p₂, j, h₁, h₂ => by
    have := (leafPairOfVertex_subtree l p₂ j (j + 1) h₂).2.1
    simp only [leafPairOfVertex_node_true, Option.map_eq_some_iff] at h₁
    rcases h₁ with ⟨_, _, hEq⟩; have := congrArg Prod.fst hEq; omega

/-- Definition 2.2: `leafPairIndex t` gives a bijection between the valid
internal vertex paths of `t` and adjacent leaf-pair indices `Fin (t.numLeaves - 1)`. -/
theorem leafPairOfVertex_bijective (t : MFBT) : Function.Bijective (leafPairIndex t) := by
  constructor
  · intro p₁ p₂ hEq
    have hj : (leafPairIndex t p₁).1 = (leafPairIndex t p₂).1 := congrArg Fin.val hEq
    have h₁ := leafPairIndex_eq t p₁; have h₂ := leafPairIndex_eq t p₂; rw [hj] at h₁
    ext1; exact leafPairOfVertex_inj t p₁.1 p₂.1 (leafPairIndex t p₂).1 h₁ h₂
  · intro j
    rcases internalPathOfIndex_exists t j.1 j.isLt with ⟨p, hint, hpair⟩
    refine ⟨⟨p, hint⟩, ?_⟩
    have h' := leafPairIndex_eq t ⟨p, hint⟩; rw [hpair, Option.some.injEq] at h'
    ext; exact (congrArg Prod.fst h').symm

/-! ## Section 2.5 & Section 8: Multilinear Operator $Q[t]$ on Marked Trees -/

/-- The multilinear operator $Q[t]$ associated with a marked full binary tree
$t \in \mathcal{T}_s^\circ$ (Section 2.5 and Section 8), inserting $\mathcal{A}$ on the right
subtree iff the root is marked (`true`). -/
noncomputable def opQMarked {n : ℕ} (lam : Fin n → ℂ) :
    MFBT → (ℕ → FormalSeries n) → FormalSeries n
  | .nil, G => G 0
  | .node false t₁ t₂, G =>
    poissonBracket (opB lam (opQMarked lam t₁ G))
      (opQMarked lam t₂ (fun i => G (i + t₁.numLeaves)))
  | .node true t₁ t₂, G =>
    poissonBracket (opB lam (opQMarked lam t₁ G))
      (opA lam (opQMarked lam t₂ (fun i => G (i + t₁.numLeaves))))

@[simp] theorem opQMarked_nil {n : ℕ} (lam : Fin n → ℂ) (G : ℕ → FormalSeries n) :
    opQMarked lam .nil G = G 0 := by rfl
@[simp] theorem opQMarked_node_false {n : ℕ} (lam : Fin n → ℂ) (t₁ t₂ : MFBT)
    (G : ℕ → FormalSeries n) :
    opQMarked lam (.node false t₁ t₂) G = poissonBracket (opB lam (opQMarked lam t₁ G))
      (opQMarked lam t₂ (fun i => G (i + t₁.numLeaves))) := by rfl
@[simp] theorem opQMarked_node_true {n : ℕ} (lam : Fin n → ℂ) (t₁ t₂ : MFBT)
    (G : ℕ → FormalSeries n) :
    opQMarked lam (.node true t₁ t₂) G = poissonBracket (opB lam (opQMarked lam t₁ G))
      (opA lam (opQMarked lam t₂ (fun i => G (i + t₁.numLeaves)))) := by rfl

theorem opQMarked_congr {n : ℕ} (lam : Fin n → ℂ) (t : MFBT) {G₁ G₂ : ℕ → FormalSeries n}
    (hG : ∀ i < t.numLeaves, G₁ i = G₂ i) : opQMarked lam t G₁ = opQMarked lam t G₂ := by
  induction t generalizing G₁ G₂ with
  | nil => exact hG 0 (by simp)
  | node b t₁ t₂ ih₁ ih₂ =>
    have h₁ := ih₁ (fun i hi => hG i (by simp; omega))
    have h₂ := ih₂ (fun i hi => hG (i + t₁.numLeaves) (by simp; omega))
    cases b <;> simp only [opQMarked_node_false, opQMarked_node_true, h₁, h₂]

/-- Equation (8.1) (`\label{homom}`, Section 8):
$\{\mathcal{B} Q[t_1](G'), Q[t_2](G'')\} = Q[t_1 t_2](G', G'')$. -/
theorem opQMarked_mul {n : ℕ} (lam : Fin n → ℂ) (t₁ t₂ : MFBT) (G : ℕ → FormalSeries n) :
    poissonBracket (opB lam (opQMarked lam t₁ G))
      (opQMarked lam t₂ (fun i => G (i + t₁.numLeaves))) =
      opQMarked lam (mulMFBT t₁ t₂) G := by rfl

/-- Equation (8.2) (`\label{homom1}`, Section 8):
$\{\mathcal{B} Q[t_1](G'), \mathcal{A} Q[t_2](G'')\} = Q[t_1 \circ t_2](G', G'')$. -/
theorem opQMarked_cmul {n : ℕ} (lam : Fin n → ℂ) (t₁ t₂ : MFBT) (G : ℕ → FormalSeries n) :
    poissonBracket (opB lam (opQMarked lam t₁ G))
      (opA lam (opQMarked lam t₂ (fun i => G (i + t₁.numLeaves)))) =
      opQMarked lam (cmulMFBT t₁ t₂) G := by rfl

@[simp] theorem opQMarked_toMFBT {n : ℕ} (lam : Fin n → ℂ) (t : FBT) (G : ℕ → FormalSeries n) :
    opQMarked lam t.toMFBT G = opQ lam t G := by
  induction t generalizing G with
  | nil => simp
  | node u _ _ ih₁ ih₂ =>
    cases u
    simp only [FBT.toMFBT_node, opQMarked_node_false, ← opQ_node, ih₁, ih₂, numLeaves_toMFBT]

/-- The 5-leaf marked full binary tree from Equation (`\label{mfbt}`, `hamcomb05.tex:460-500`). -/
def exampleMFBT : MFBT :=
  cmulMFBT (mulMFBT tauMFBT tauMFBT) (cmulMFBT tauMFBT (mulMFBT tauMFBT tauMFBT))

/-- Evaluation of $Q[t](G_0, \ldots, G_4)$ on Equation (`\label{mfbt}`, `hamcomb05.tex:460-500`):
$Q[t](G_1,\ldots,G_5) = \{\mathcal{B}\{\mathcal{B}G_1,G_2\}, \mathcal{A}\{\mathcal{B}G_3,
\mathcal{A}\{\mathcal{B}G_4, G_5\}\}\}$. -/
theorem opQMarked_example_mfbt {n : ℕ} (lam : Fin n → ℂ) (G : ℕ → FormalSeries n) :
    opQMarked lam exampleMFBT G =
      poissonBracket (opB lam (poissonBracket (opB lam (G 0)) (G 1)))
        (opA lam (poissonBracket (opB lam (G 2))
          (opA lam (poissonBracket (opB lam (G 3)) (G 4))))) := by rfl

end

end Papers.arxiv_2605_02839
