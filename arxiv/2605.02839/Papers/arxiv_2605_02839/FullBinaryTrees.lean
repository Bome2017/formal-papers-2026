module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Treschev,
   "Combinatorics of Hamiltonian Normal Forms", arXiv:2605.02839 (v2),
   https://arxiv.org/abs/2605.02839, DOI: https://doi.org/10.1134/s1560354726050035.
   Original paper copyright (c) 2026 D. Treschev, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_02839.Defs
public import Mathlib.Data.Tree.Basic
public import Mathlib.Combinatorics.Enumerative.Catalan.Tree

/-!
# Full Binary Trees, Backslash Codes, and Multilinear Operators $Q[t]$

This module formalizes the unmarked full binary tree ($\mathcal{T}_s$) theory from Section 2.5
and Section 7 of D. Treschev, *Combinatorics of Hamiltonian Normal Forms* (`arXiv:2605.02839` v2).
Marked full binary trees ($\mathcal{T}_s^\circ$) are formalized in `MarkedBinaryTrees.lean`.

- Unmarked full binary trees (`FBT := BinaryTree Unit`), non-commutative and non-associative tree
  multiplication (`mulFBT`), leaf and vertex counts (`BinaryTree.numLeaves`, `FBT.numVertices`),
  the finite sets $\mathcal{T}_s$ (`treesOfLeaves`), and their enumeration by Catalan numbers.
- Unmarked right factorizations and basic right factorizations (`rightProduct`,
  `basicRightFactors`, `rightBackslashLen`), the unmarked-FBT ($\mathcal{T}_s$) special cases of
  Lemma 7.1 (`lem_right_unique_unmarked`, `lem_right_length_unmarked`,
  `lem_right_all_factorizations_unmarked`) used for Lemma 7.3 and
  Proposition 8.2, Example 7.1, and Equation (2.8).
- Unmarked backslash codes $\backslash k_1, \ldots, k_s \backslash$ (`backslashCode`), the
  unmarked-FBT ($\mathcal{T}_s$) special case of Lemma 7.2 (`\label{lem:composition}`,
  `lem_exp_code_unmarked`) used for Lemma 7.3 and Proposition 8.2, and Lemma 7.3
  (`\label{lem:backslash}`, `lem_backslash_iff_unique_tree`,
  `lem_backslash_iff_unique_tree_ge_two`, together with the $s = 1$ boundary analysis
  `lem_backslash_s_eq_one_discrepancy`).
- The $s$-linear operator $Q[t]$ (`opQ`) associated with an unmarked full binary tree
  $t \in \mathcal{T}_s$, its homomorphism identity (`opQ_node`), and its evaluation on
  Equation (2.8) (`opQ_example2_6Tree`).
-/

namespace Papers.arxiv_2605_02839

open scoped BigOperators

public section

/-! ## Section 2.5 & Section 7: Full Binary Trees and Catalan Enumeration -/

/-- A full binary tree (FBT) $t \in \mathcal{T}$, modeled as `BinaryTree Unit`: `.nil` represents
a single leaf $\tau$, and `.node () t₁ t₂` represents $t_1 t_2$. -/
abbrev FBT : Type :=
  BinaryTree Unit

/-- The simplest full binary tree $\tau \in \mathcal{T}_1$, consisting of a single leaf. -/
def tauFBT : FBT :=
  BinaryTree.nil

theorem tauFBT_def : tauFBT = BinaryTree.nil := by
  rfl

/-- Multiplication $t = t_1 t_2$ of two full binary trees, obtained by joining their roots by
slash and backslash branches (Section 7, page 16). -/
def mulFBT (t₁ t₂ : FBT) : FBT :=
  BinaryTree.node () t₁ t₂

@[simp]
theorem mulFBT_apply (t₁ t₂ : FBT) : mulFBT t₁ t₂ = BinaryTree.node () t₁ t₂ := by
  rfl

/-- Concrete witness that FBT multiplication is neither commutative (for $t_1 = \tau\tau$,
$t_2 = \tau$) nor associative (for $\tau, \tau, \tau$): $(\tau\tau)\tau \ne \tau(\tau\tau)$. -/
theorem mulFBT_tau_tau_ne :
    mulFBT (mulFBT tauFBT tauFBT) tauFBT ≠ mulFBT tauFBT (mulFBT tauFBT tauFBT) := by
  decide

/-- Concrete 5-leaf witness that $t_1 t_2 \ne t_2 t_1$ for $t_1 = (\tau\tau)\tau$ and
$t_2 = \tau\tau$ (illustrating non-commutativity of FBT multiplication in Section 7, page 16). -/
theorem mulFBT_diagram_not_comm :
    mulFBT (mulFBT (mulFBT tauFBT tauFBT) tauFBT) (mulFBT tauFBT tauFBT) ≠
      mulFBT (mulFBT tauFBT tauFBT) (mulFBT (mulFBT tauFBT tauFBT) tauFBT) := by
  decide

/-- Multiplication of full binary trees is not commutative. -/
theorem mulFBT_not_comm : ¬ ∀ t₁ t₂ : FBT, mulFBT t₁ t₂ = mulFBT t₂ t₁ := by
  intro h
  exact mulFBT_tau_tau_ne (h (mulFBT tauFBT tauFBT) tauFBT)

/-- Multiplication of full binary trees is not associative. -/
theorem mulFBT_not_assoc :
    ¬ ∀ t₁ t₂ t₃ : FBT, mulFBT (mulFBT t₁ t₂) t₃ = mulFBT t₁ (mulFBT t₂ t₃) := by
  intro h
  exact mulFBT_tau_tau_ne (h tauFBT tauFBT tauFBT)

@[simp]
theorem numLeaves_tauFBT : tauFBT.numLeaves = 1 := by
  rfl

theorem FBT.numLeaves_eq_one_iff (t : FBT) : t.numLeaves = 1 ↔ t = .nil := by
  cases t with
  | nil => simp
  | node _ t₁ t₂ =>
    have h₁ := t₁.numLeaves_pos
    have h₂ := t₂.numLeaves_pos
    simp only [BinaryTree.numLeaves, reduceCtorEq, iff_false]
    omega

/-- Number of vertices (including leaves) of a full binary tree $t$. -/
def FBT.numVertices (t : FBT) : ℕ :=
  t.numNodes + t.numLeaves

@[simp]
theorem FBT.numVertices_nil : FBT.numVertices .nil = 1 := by
  rfl

@[simp]
theorem FBT.numVertices_node (t₁ t₂ : FBT) :
    FBT.numVertices (BinaryTree.node () t₁ t₂) = t₁.numVertices + t₂.numVertices + 1 := by
  simp only [FBT.numVertices, BinaryTree.numNodes, BinaryTree.numLeaves]
  omega

/-- Any full binary tree $t \in \mathcal{T}_s$ with $s$ leaves has $2s - 1$ vertices
(Section 2.5, page 8). -/
theorem FBT.numVertices_eq (t : FBT) : t.numVertices = 2 * t.numLeaves - 1 := by
  have h := t.numLeaves_eq_numNodes_succ
  have hp := t.numLeaves_pos
  rw [FBT.numVertices]
  omega

/-- The finite set $\mathcal{T}_s$ of all full binary trees with $s$ leaves. -/
def treesOfLeaves : ℕ → Finset FBT
  | 0 => ∅
  | s + 1 => BinaryTree.treesOfNumNodesEq s

@[simp]
theorem treesOfLeaves_zero : treesOfLeaves 0 = ∅ := by
  rfl

@[simp]
theorem treesOfLeaves_one : treesOfLeaves 1 = {BinaryTree.nil} := by
  simp [treesOfLeaves]

/-- A tree $t$ belongs to $\mathcal{T}_s$ (`treesOfLeaves s`) if and only if $t$ has $s$ leaves. -/
theorem mem_treesOfLeaves_iff (s : ℕ) (t : FBT) :
    t ∈ treesOfLeaves s ↔ t.numLeaves = s := by
  cases s with
  | zero =>
    have hp := t.numLeaves_pos
    simp only [treesOfLeaves_zero, Finset.notMem_empty, false_iff]
    omega
  | succ s =>
    rw [treesOfLeaves, BinaryTree.mem_treesOfNumNodesEq, t.numLeaves_eq_numNodes_succ]
    omega

/-- Summation over $\mathcal{T}_{s+2}$ decomposes along the root split $t = t_1 t_2$ with
$t_1 \in \mathcal{T}_{i+1}$ and $t_2 \in \mathcal{T}_{s-i+1}$ for $0 \le i \le s$. -/
theorem sum_treesOfLeaves_succ_succ {M : Type*} [AddCommMonoid M] (s : ℕ) (f : FBT → M) :
    ∑ t ∈ treesOfLeaves (s + 2), f t =
      ∑ i : Fin (s + 1), ∑ t₁ ∈ treesOfLeaves (i.val + 1),
        ∑ t₂ ∈ treesOfLeaves (s - i.val + 1), f (BinaryTree.node () t₁ t₂) := by
  rw [treesOfLeaves, BinaryTree.treesOfNumNodesEq_succ, Finset.sum_biUnion]
  · simp only [BinaryTree.pairwiseNode, Finset.sum_map, Finset.sum_product]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range]
    rfl
  · intro ij₁ _ ij₂ _ hne
    refine Finset.disjoint_left.mpr fun t ht₁ ht₂ => ?_
    simp only [BinaryTree.pairwiseNode, Finset.mem_map, Finset.mem_product,
      BinaryTree.mem_treesOfNumNodesEq] at ht₁ ht₂
    rcases ht₁ with ⟨⟨x₁, y₁⟩, ⟨hx₁, hy₁⟩, rfl⟩
    rcases ht₂ with ⟨⟨x₂, y₂⟩, ⟨hx₂, hy₂⟩, hEq⟩
    rcases BinaryTree.node.inj hEq with ⟨_, rfl, rfl⟩
    exact hne (Prod.ext (hx₁.symm.trans hx₂) (hy₁.symm.trans hy₂))

/-- The number of full binary trees with $s + 1$ leaves equals the $s$-th Catalan number
$\#\mathcal{T}_{s+1} = C_s$ (Section 2.5, page 8). -/
theorem card_treesOfLeaves_succ (s : ℕ) :
    (treesOfLeaves (s + 1)).card = catalan s :=
  BinaryTree.treesOfNumNodesEq_card_eq_catalan s

/-- Catalan factorial identity $\#\mathcal{T}_{s+1} \cdot (s+1)!\, s! = (2s)!$, expressing
$\#\mathcal{T}_{s+1} = \frac{(2s)!}{(s+1)!\, s!}$ (Section 2.5, page 8). -/
theorem card_treesOfLeaves_mul_factorial (s : ℕ) :
    (treesOfLeaves (s + 1)).card * (s + 1).factorial * s.factorial = (2 * s).factorial := by
  rw [card_treesOfLeaves_succ, Nat.factorial_succ]
  calc
    catalan s * ((s + 1) * s.factorial) * s.factorial
        = ((s + 1) * catalan s) * s.factorial * s.factorial := by ring
    _ = s.centralBinom * s.factorial * (2 * s - s).factorial := by
        rw [succ_mul_catalan_eq_centralBinom, Nat.two_mul, Nat.add_sub_cancel]
    _ = (2 * s).factorial := by
        rw [Nat.centralBinom]
        exact Nat.choose_mul_factorial_mul_factorial (by omega)

/-! ## Section 7: Right Factorizations and Basic Right Factorization -/

/-- Right-associated product $t_k (t_{k-1} (\cdots (t_2 t_1)))$ of a list of left factors
`[t_k, ..., t_2]` onto a right base tree `t_1` (Definition 7.1, page 16). -/
def rightProduct (factors : List FBT) (base : FBT) : FBT :=
  factors.foldr (BinaryTree.node ()) base

@[simp]
theorem rightProduct_nil (base : FBT) : rightProduct [] base = base := by
  rfl

@[simp]
theorem rightProduct_cons (t : FBT) (factors : List FBT) (base : FBT) :
    rightProduct (t :: factors) base = BinaryTree.node () t (rightProduct factors base) := by
  rfl

theorem rightProduct_append (f₁ f₂ : List FBT) (base : FBT) :
    rightProduct (f₁ ++ f₂) base = rightProduct f₁ (rightProduct f₂ base) := by
  induction f₁ with
  | nil => rfl
  | cons t f₁ ih => simp [ih]

/-- The list $[t_k, \ldots, t_2]$ of non-$\tau$ factors in the unique basic right factorization
$t = t_k \cdots t_2 \tau$ of a full binary tree $t$ (Definition 7.1, Lemma 7.1). -/
def basicRightFactors : FBT → List FBT
  | .nil => []
  | .node _ t₁ t₂ => t₁ :: basicRightFactors t₂

@[simp]
theorem basicRightFactors_nil : basicRightFactors .nil = [] := by
  rfl

@[simp]
theorem basicRightFactors_node (t₁ t₂ : FBT) :
    basicRightFactors (.node () t₁ t₂) = t₁ :: basicRightFactors t₂ := by
  rfl

/-- The number of vertices on the right backslash side of a full binary tree $t$. -/
def FBT.rightBackslashLen : FBT → ℕ
  | .nil => 1
  | .node _ _ t₂ => FBT.rightBackslashLen t₂ + 1

@[simp]
theorem FBT.rightBackslashLen_nil : FBT.rightBackslashLen .nil = 1 := by
  rfl

@[simp]
theorem FBT.rightBackslashLen_node (t₁ t₂ : FBT) :
    FBT.rightBackslashLen (BinaryTree.node () t₁ t₂) = t₂.rightBackslashLen + 1 := by
  rfl

theorem FBT.rightBackslashLen_pos (t : FBT) : 1 ≤ t.rightBackslashLen := by
  cases t with
  | nil => simp
  | node u _ _ => cases u; simp

theorem FBT.rightBackslashLen_le_numLeaves (t : FBT) :
    t.rightBackslashLen ≤ t.numLeaves := by
  induction t with
  | nil => exact le_rfl
  | node u t₁ t₂ _ ih₂ =>
    cases u
    have h₁ := t₁.numLeaves_pos
    simp only [FBT.rightBackslashLen_node, BinaryTree.numLeaves]
    omega

@[simp]
theorem rightProduct_basicRightFactors (t : FBT) :
    rightProduct (basicRightFactors t) .nil = t := by
  induction t with
  | nil => rfl
  | node u t₁ t₂ _ ih₂ => cases u; simp [ih₂]

@[simp]
theorem basicRightFactors_rightProduct (factors : List FBT) (base : FBT) :
    basicRightFactors (rightProduct factors base) = factors ++ basicRightFactors base := by
  induction factors with
  | nil => rfl
  | cons t factors ih => simp [ih]

/-- Unmarked-FBT ($\mathcal{T}_s$) special case of Lemma 7.1 (uniqueness of basic right
factorization), used for Lemma 7.3 and
Proposition 8.2; marked FBTs ($\mathcal{T}_s^\circ$) are formalized in
`MarkedBinaryTrees.lean`. -/
theorem lem_right_unique_unmarked (t : FBT) (factors : List FBT) :
    rightProduct factors .nil = t ↔ factors = basicRightFactors t := by
  constructor
  · intro h
    have h' := congrArg basicRightFactors h
    simpa using h'
  · rintro rfl
    exact rightProduct_basicRightFactors t

/-- Unmarked-FBT ($\mathcal{T}_s$) special case of Lemma 7.1 (factor count),
used for Lemma 7.3 and Proposition 8.2; marked
FBTs ($\mathcal{T}_s^\circ$) are formalized in `MarkedBinaryTrees.lean`. -/
theorem lem_right_length_unmarked (t : FBT) :
    (basicRightFactors t).length + 1 = t.rightBackslashLen := by
  induction t with
  | nil => rfl
  | node u t₁ t₂ _ ih₂ =>
    cases u
    simp [← ih₂]

/-- Unmarked-FBT ($\mathcal{T}_s$) special case of Lemma 7.1 (classification of all right
factorizations), used for Lemma 7.3 and
Proposition 8.2; marked FBTs ($\mathcal{T}_s^\circ$) are formalized in
`MarkedBinaryTrees.lean`. -/
theorem lem_right_all_factorizations_unmarked (t : FBT) (factors : List FBT) (base : FBT) :
    rightProduct factors base = t ↔
      ∃ m ≤ (basicRightFactors t).length,
        factors = (basicRightFactors t).take m ∧
          base = rightProduct ((basicRightFactors t).drop m) .nil := by
  constructor
  · intro h
    have hbf : basicRightFactors t = factors ++ basicRightFactors base := by
      rw [← h, basicRightFactors_rightProduct]
    refine ⟨factors.length, ?_, ?_, ?_⟩
    · rw [hbf, List.length_append]
      omega
    · rw [hbf, List.take_left]
    · rw [hbf, List.drop_left, rightProduct_basicRightFactors]
  · rintro ⟨m, _, rfl, rfl⟩
    rw [← rightProduct_append, List.take_append_drop, rightProduct_basicRightFactors]

/-- The 4-leaf full binary tree from Equation (2.8) (`\label{tree}`, `hamcomb05.tex:443-451`). -/
def example2_6Tree : FBT :=
  BinaryTree.node () (BinaryTree.node () .nil (BinaryTree.node () .nil .nil)) .nil

@[simp]
theorem numLeaves_example2_6Tree : example2_6Tree.numLeaves = 4 := by
  rfl

@[simp]
theorem numVertices_example2_6Tree : example2_6Tree.numVertices = 7 := by
  rfl

/-- The 5-leaf unmarked projection of the full binary tree from Example 7.1 (page 16; see
`MarkedBinaryTrees.example7_1MarkedTree` for the marked tree). -/
def example7_1Tree : FBT :=
  BinaryTree.node () (BinaryTree.node () .nil .nil)
    (BinaryTree.node () .nil (BinaryTree.node () .nil .nil))

/-- Unmarked projection of Example 7.1 (page 16; see
`MarkedBinaryTrees.example7_1MarkedTree` for the marked tree): the basic right factorization of
`example7_1Tree` is $(\tau\tau)\,\tau\,\tau\,\tau$. -/
theorem basicRightFactors_example7_1Tree :
    basicRightFactors example7_1Tree = [BinaryTree.node () .nil .nil, .nil, .nil] := by
  rfl

/-! ## Section 2.5 & Section 8: Multilinear Operator $Q[t]$ -/

/-- The multilinear operator $Q[t]$ associated with a full binary tree $t \in \mathcal{T}_s$
(Section 2.5, page 8, and Section 8, page 17), taking leaf arguments $G_0, G_1, \ldots$ starting
at index $0$. -/
noncomputable def opQ {n : ℕ} (lam : Fin n → ℂ) : FBT → (ℕ → FormalSeries n) → FormalSeries n
  | .nil, G => G 0
  | .node _ t₁ t₂, G =>
    poissonBracket (opB lam (opQ lam t₁ G)) (opQ lam t₂ (fun i => G (i + t₁.numLeaves)))

@[simp]
theorem opQ_nil {n : ℕ} (lam : Fin n → ℂ) (G : ℕ → FormalSeries n) :
    opQ lam .nil G = G 0 := by
  rfl

/-- Homomorphism identity (8.1) (`\label{homom}`, Section 8, page 17):
$\{\mathcal{B} Q[t_1](G'), Q[t_2](G'')\} = Q[t_1 t_2](G', G'')$. -/
@[simp]
theorem opQ_node {n : ℕ} (lam : Fin n → ℂ) (t₁ t₂ : FBT) (G : ℕ → FormalSeries n) :
    poissonBracket (opB lam (opQ lam t₁ G)) (opQ lam t₂ (fun i => G (i + t₁.numLeaves))) =
      opQ lam (BinaryTree.node () t₁ t₂) G := by
  rfl

theorem opQ_congr {n : ℕ} (lam : Fin n → ℂ) (t : FBT) {G₁ G₂ : ℕ → FormalSeries n}
    (hG : ∀ i < t.numLeaves, G₁ i = G₂ i) :
    opQ lam t G₁ = opQ lam t G₂ := by
  induction t generalizing G₁ G₂ with
  | nil =>
    exact hG 0 (by simp)
  | node _ t₁ t₂ ih₁ ih₂ =>
    rw [← opQ_node, ← opQ_node,
      ih₁ (fun i hi => hG i (by simp; omega)),
      ih₂ (fun i hi => hG (i + t₁.numLeaves) (by simp; omega))]

/-- Evaluation of $Q[t](G_0, G_1, G_2, G_3)$ on the 4-leaf unmarked tree `example2_6Tree`
from Equation (2.8) (`\label{tree}`, `hamcomb05.tex:443-451`). -/
theorem opQ_example2_6Tree {n : ℕ} (lam : Fin n → ℂ) (G : ℕ → FormalSeries n) :
    opQ lam example2_6Tree G =
      poissonBracket
        (opB lam
          (poissonBracket (opB lam (G 0))
            (poissonBracket (opB lam (G 1)) (G 2))))
        (G 3) := by
  rfl

/-! ## Section 7: Backslash Codes $\backslash k_1, \ldots, k_s \backslash$ -/

/-- Increment the last entry of a non-empty list of natural numbers by $1$. -/
def incLast : List ℕ → List ℕ
  | [] => []
  | [x] => [x + 1]
  | x :: y :: xs => x :: incLast (y :: xs)

@[simp]
theorem incLast_nil : incLast [] = [] := by
  rfl

@[simp]
theorem incLast_singleton (x : ℕ) : incLast [x] = [x + 1] := by
  rfl

@[simp]
theorem incLast_cons_cons (x y : ℕ) (xs : List ℕ) :
    incLast (x :: y :: xs) = x :: incLast (y :: xs) := by
  rfl

/-- Decrement the last entry of a non-empty list of natural numbers by $1$. -/
def decLast : List ℕ → List ℕ
  | [] => []
  | [x] => [x - 1]
  | x :: y :: xs => x :: decLast (y :: xs)

@[simp]
theorem decLast_nil : decLast [] = [] := by
  rfl

@[simp]
theorem decLast_singleton (x : ℕ) : decLast [x] = [x - 1] := by
  rfl

@[simp]
theorem decLast_cons_cons (x y : ℕ) (xs : List ℕ) :
    decLast (x :: y :: xs) = x :: decLast (y :: xs) := by
  rfl

theorem incLast_append_singleton (xs : List ℕ) (x : ℕ) :
    incLast (xs ++ [x]) = xs ++ [x + 1] := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b ys =>
      simp only [List.cons_append, incLast_cons_cons]
      exact congrArg (a :: ·) ih

theorem decLast_append_singleton (xs : List ℕ) (x : ℕ) :
    decLast (xs ++ [x]) = xs ++ [x - 1] := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b ys =>
      simp only [List.cons_append, decLast_cons_cons]
      exact congrArg (a :: ·) ih

@[simp]
theorem length_incLast (l : List ℕ) : (incLast l).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b ys => simp [ih]

@[simp]
theorem length_decLast (l : List ℕ) : (decLast l).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b ys => simp [ih]

@[simp]
theorem decLast_incLast (l : List ℕ) : decLast (incLast l) = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b ys =>
      have hne : incLast (b :: ys) ≠ [] := by
        intro h
        have hlen := congrArg List.length h
        simp at hlen
      rcases List.exists_cons_of_ne_nil hne with ⟨c, cs, hcs⟩
      rw [incLast_cons_cons, hcs, decLast_cons_cons, ← hcs, ih]

theorem incLast_decLast {l : List ℕ} (hpos : ∀ x ∈ l, 1 ≤ x) :
    incLast (decLast l) = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil =>
      have ha : 1 ≤ a := hpos a (by simp)
      simp
      omega
    | cons b ys =>
      simp only [decLast_cons_cons]
      have hne : decLast (b :: ys) ≠ [] := by
        intro h
        have hlen := congrArg List.length h
        simp at hlen
      rcases List.exists_cons_of_ne_nil hne with ⟨c, cs, hcs⟩
      rw [hcs, incLast_cons_cons, ← hcs, ih (fun x hx => hpos x (List.mem_cons_of_mem a hx))]

theorem sum_incLast {l : List ℕ} (hl : l ≠ []) :
    (incLast l).sum = l.sum + 1 := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b ys =>
      simp only [incLast_cons_cons, List.sum_cons, ih (List.cons_ne_nil b ys)]
      omega

theorem sum_decLast {l : List ℕ} (hl : l ≠ []) (hpos : ∀ x ∈ l, 1 ≤ x) :
    (decLast l).sum + 1 = l.sum := by
  have h1 : incLast (decLast l) = l := incLast_decLast hpos
  have hne : decLast l ≠ [] := by
    intro h
    apply hl
    have hlen := congrArg List.length h
    rw [length_decLast] at hlen
    exact List.eq_nil_of_length_eq_zero hlen
  have h2 := sum_incLast hne
  rw [h1] at h2
  omega

theorem take_incLast_of_lt (l : List ℕ) {i : ℕ} (hi : i < l.length) :
    (incLast l).take i = l.take i := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    cases l with
    | nil =>
      have hi0 : i = 0 := by
        simp at hi
        omega
      subst hi0
      rfl
    | cons b ys =>
      cases i with
      | zero => rfl
      | succ i =>
        simp only [incLast_cons_cons, List.take_succ_cons]
        refine congrArg (a :: ·) (ih ?_)
        simp at hi ⊢
        omega

theorem take_decLast_of_lt (l : List ℕ) {i : ℕ} (hi : i < l.length) :
    (decLast l).take i = l.take i := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    cases l with
    | nil =>
      have hi0 : i = 0 := by
        simp at hi
        omega
      subst hi0
      rfl
    | cons b ys =>
      cases i with
      | zero => rfl
      | succ i =>
        simp only [decLast_cons_cons, List.take_succ_cons]
        refine congrArg (a :: ·) (ih ?_)
        simp at hi ⊢
        omega

theorem one_le_of_mem_incLast {l : List ℕ} (h : ∀ x ∈ l, 1 ≤ x) :
    ∀ x ∈ incLast l, 1 ≤ x := by
  induction l with
  | nil => intro x hx; simp at hx
  | cons a l ih =>
    cases l with
    | nil =>
      intro x hx
      simp only [incLast_singleton, List.mem_singleton] at hx
      omega
    | cons b ys =>
      intro x hx
      simp only [incLast_cons_cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact h x (by simp)
      · exact ih (fun y hy => h y (List.mem_cons_of_mem a hy)) x hx

/-- The backslash code $\backslash k_1, \ldots, k_s \backslash$ of a full binary tree $t$
(Section 2.5, page 8, and Section 7, page 17), listing the numbers of vertices on the $s$
backslash lines $l_1, \ldots, l_s$ from left to right. -/
def backslashCode : FBT → List ℕ
  | .nil => [1]
  | .node _ t₁ t₂ => backslashCode t₁ ++ incLast (backslashCode t₂)

@[simp]
theorem backslashCode_nil : backslashCode .nil = [1] := by
  rfl

@[simp]
theorem backslashCode_node (t₁ t₂ : FBT) :
    backslashCode (.node () t₁ t₂) = backslashCode t₁ ++ incLast (backslashCode t₂) := by
  rfl

/-- The backslash code of the 4-leaf tree `example2_6Tree` from Equation (2.8) is
$\backslash 1, 1, 3, 2 \backslash$ (`hamcomb05.tex:443-456`). -/
theorem backslashCode_example2_6Tree :
    backslashCode example2_6Tree = [1, 1, 3, 2] := by
  rfl

@[simp]
theorem length_backslashCode (t : FBT) :
    (backslashCode t).length = t.numLeaves := by
  induction t with
  | nil => rfl
  | node u t₁ t₂ ih₁ ih₂ =>
    cases u
    simp [ih₁, ih₂]

theorem backslashCode_ne_nil (t : FBT) : backslashCode t ≠ [] := by
  intro h
  have hlen := congrArg List.length h
  rw [length_backslashCode] at hlen
  exact t.numLeaves_pos.ne' hlen

/-- Unmarked-FBT ($\mathcal{T}_s$) special case of Lemma 7.2 (`\label{lem:composition}`,
v1 `\label{lem:exp-code}`), used for Lemma 7.3 and Proposition 8.2; marked FBTs
($\mathcal{T}_s^\circ$) are formalized in
`MarkedBackslashCodes.lean`. -/
theorem lem_exp_code_unmarked (t : FBT) :
    backslashCode t =
      ((basicRightFactors t).map backslashCode).flatten ++ [t.rightBackslashLen] := by
  induction t with
  | nil => rfl
  | node u t₁ t₂ _ ih₂ =>
    cases u
    simp only [backslashCode_node, basicRightFactors_node, List.map_cons, List.flatten_cons,
      FBT.rightBackslashLen_node]
    rw [ih₂, incLast_append_singleton, List.append_assoc]

/-- The last entry $k_s$ of the backslash code of $t$ equals `t.rightBackslashLen`. -/
theorem getLast_backslashCode (t : FBT) :
    (backslashCode t).getLast (backslashCode_ne_nil t) = t.rightBackslashLen := by
  have h := lem_exp_code_unmarked t
  have hne : ((basicRightFactors t).map backslashCode).flatten ++ [t.rightBackslashLen] ≠ [] := by
    simp
  rw [List.getLast_congr (backslashCode_ne_nil t) hne h, List.getLast_append_singleton]

/-- Validity predicate for backslash codes $\backslash k_1, \ldots, k_s \backslash$
(Lemma 7.3):
non-empty list of positive integers satisfying $\sum_{i=1}^j k_i \le 2j - 1$ for $1 \le j \le s - 1$
and $\sum_{i=1}^s k_i = 2s - 1$. -/
def IsValidBackslashCode (k : List ℕ) : Prop :=
  k ≠ [] ∧
    (∀ x ∈ k, 1 ≤ x) ∧
    (∀ j < k.length - 1, (k.take (j + 1)).sum ≤ 2 * (j + 1) - 1) ∧
    k.sum = 2 * k.length - 1

theorem isValidBackslashCode_iff (k : List ℕ) :
    IsValidBackslashCode k ↔
      k ≠ [] ∧
        (∀ x ∈ k, 1 ≤ x) ∧
        (∀ j < k.length - 1, (k.take (j + 1)).sum ≤ 2 * (j + 1) - 1) ∧
        k.sum = 2 * k.length - 1 := by
  rfl

/-- When $s = k.\mathrm{length} \ge 2$, the prefix bound $\sum_{i=1}^{s-1} k_i \le 2(s-1) - 1$
and total sum $\sum_{i=1}^s k_i = 2s - 1$ automatically force $k_s \ge 2$
(Condition (1) of Lemma 7.3 for $s \ge 2$). -/
theorem two_le_getLast_of_isValidBackslashCode {k : List ℕ} (hk : IsValidBackslashCode k)
    (hlen : 2 ≤ k.length) :
    2 ≤ k.getLast ((isValidBackslashCode_iff k).mp hk).1 := by
  rcases (isValidBackslashCode_iff k).mp hk with ⟨hne, _, hpref, hsum⟩
  have hsplit : k.take (k.length - 1) ++ [k.getLast hne] = k := by
    rw [← List.dropLast_eq_take]
    exact List.dropLast_append_getLast hne
  have hsum_split : (k.take (k.length - 1)).sum + k.getLast hne = k.sum := by
    have h := congrArg List.sum hsplit
    rw [List.sum_append, List.sum_singleton] at h
    exact h
  have hpref_last : (k.take (k.length - 1)).sum ≤ 2 * (k.length - 1) - 1 := by
    have hlt : k.length - 2 < k.length - 1 := by omega
    have h1 := hpref (k.length - 2) hlt
    have heq : k.length - 2 + 1 = k.length - 1 := by omega
    rwa [heq] at h1
  omega

/-- Boundary note for Lemma 7.3 (`\label{lem:backslash}`, `hamcomb05.tex:1117-1126`) at
$s = 1$: the unique tree $\tau \in \mathcal{T}_1$ has backslash code $[1]$ satisfying
$k_1 = 2(1) - 1 = 1$, whereas literally requiring $k_s \ge 2$ at $s = 1$ conflicts with
$k_1 = 2(1) - 1 = 1$. -/
theorem lem_backslash_s_eq_one_discrepancy :
    backslashCode tauFBT = [1] ∧
      IsValidBackslashCode (backslashCode tauFBT) ∧
      ¬ ∃ k : List ℕ, k.length = 1 ∧ k.sum = 2 * k.length - 1 ∧ ∀ x ∈ k, 2 ≤ x := by
  refine ⟨rfl, ?_, ?_⟩
  · refine ⟨by simp [tauFBT_def], ?_, ?_, by simp [tauFBT_def]⟩
    · intro x hx
      simp only [tauFBT_def, backslashCode_nil, List.mem_singleton] at hx
      omega
    · intro j hj
      simp [tauFBT_def] at hj
  · rintro ⟨k, hlen, hsum, hge⟩
    rcases k with _ | ⟨x, _ | _⟩
    · simp at hlen
    · have hx : 2 ≤ x := hge x (by simp)
      simp at hlen hsum
      omega
    · simp at hlen

/-- In `backslashCode (.node () t₁ t₂)`, the prefix of length $t_1.\mathrm{numLeaves}$ has sum
$2 t_1.\mathrm{numLeaves} - 1$, while every longer proper prefix of length
$t_1.\mathrm{numLeaves} < m < (t_1 t_2).\mathrm{numLeaves}$ has sum $\le 2m - 2$. -/
theorem sum_backslashCode (t : FBT) :
    (backslashCode t).sum = 2 * t.numLeaves - 1 := by
  induction t with
  | nil => rfl
  | node u t₁ t₂ ih₁ ih₂ =>
    cases u
    have h₁ := t₁.numLeaves_pos
    have h₂ := t₂.numLeaves_pos
    simp only [backslashCode_node, List.sum_append, sum_incLast (backslashCode_ne_nil t₂),
      ih₁, ih₂, BinaryTree.numLeaves]
    omega

theorem isValidBackslashCode_backslashCode (t : FBT) :
    IsValidBackslashCode (backslashCode t) := by
  induction t with
  | nil =>
    refine ⟨by simp, ?_, ?_, by simp⟩
    · intro x hx
      simp at hx
      omega
    · intro j hj
      simp at hj
  | node u t₁ t₂ ih₁ ih₂ =>
    cases u
    rcases ih₁ with ⟨_, hpos₁, hpref₁, hsum₁⟩
    rcases ih₂ with ⟨hne₂, hpos₂, hpref₂, hsum₂⟩
    have hl₁ : (backslashCode t₁).length = t₁.numLeaves := length_backslashCode t₁
    have hl₂ : (backslashCode t₂).length = t₂.numLeaves := length_backslashCode t₂
    have hp₁ := t₁.numLeaves_pos
    have hp₂ := t₂.numLeaves_pos
    refine ⟨backslashCode_ne_nil (.node () t₁ t₂), ?_, ?_, ?_⟩
    · intro x hx
      simp only [backslashCode_node, List.mem_append] at hx
      rcases hx with hx | hx
      · exact hpos₁ x hx
      · exact one_le_of_mem_incLast hpos₂ x hx
    · intro j hj
      simp only [backslashCode_node, List.length_append, length_incLast, hl₁, hl₂] at hj
      simp only [backslashCode_node]
      rcases lt_trichotomy (j + 1) t₁.numLeaves with hlt | heq | hgt
      · rw [List.take_append_of_le_length (by omega)]
        exact hpref₁ j (by omega)
      · rw [heq, ← hl₁, List.take_left, hsum₁, hl₁]
      · have hle : (backslashCode t₁).length ≤ j + 1 := by omega
        rw [List.take_append, List.take_of_length_le hle,
          take_incLast_of_lt (backslashCode t₂) (by omega), List.sum_append, hsum₁, hl₁]
        have h2 : j + 1 - t₁.numLeaves = (j - t₁.numLeaves) + 1 := by omega
        rw [h2]
        have hsub := hpref₂ (j - t₁.numLeaves) (by omega)
        omega
    · rw [length_backslashCode, sum_backslashCode]

theorem sum_take_backslashCode_node_eq (t₁ t₂ : FBT) :
    ((backslashCode (.node () t₁ t₂)).take t₁.numLeaves).sum = 2 * t₁.numLeaves - 1 := by
  simp only [backslashCode_node, ← length_backslashCode t₁, List.take_left]
  rw [length_backslashCode, sum_backslashCode]

theorem sum_take_backslashCode_node_lt (t₁ t₂ : FBT) {m : ℕ}
    (hm₁ : t₁.numLeaves < m) (hm₂ : m < (BinaryTree.node () t₁ t₂).numLeaves) :
    ((backslashCode (.node () t₁ t₂)).take m).sum ≤ 2 * m - 2 := by
  have hl₁ : (backslashCode t₁).length = t₁.numLeaves := length_backslashCode t₁
  have hl₂ : (backslashCode t₂).length = t₂.numLeaves := length_backslashCode t₂
  have hp₁ := t₁.numLeaves_pos
  rcases isValidBackslashCode_backslashCode t₂ with ⟨_, _, hpref₂, _⟩
  simp only [BinaryTree.numLeaves] at hm₂
  have htake : (incLast (backslashCode t₂)).take (m - t₁.numLeaves) =
      (backslashCode t₂).take (m - t₁.numLeaves) :=
    take_incLast_of_lt (backslashCode t₂) (by omega)
  simp only [backslashCode_node, List.take_append,
    List.take_of_length_le (by omega : (backslashCode t₁).length ≤ m),
    hl₁, htake, List.sum_append, sum_backslashCode]
  have hm_eq : m - t₁.numLeaves = (m - t₁.numLeaves - 1) + 1 := by omega
  rw [hm_eq]
  have hsub := hpref₂ (m - t₁.numLeaves - 1) (by omega)
  omega

/-- Injectivity of `backslashCode`: distinct full binary trees have distinct backslash codes. -/
theorem backslashCode_injective : Function.Injective backslashCode := by
  intro t
  induction t with
  | nil =>
    intro u hu
    have hlen := congrArg List.length hu
    simp only [backslashCode_nil, List.length_singleton, length_backslashCode] at hlen
    exact ((FBT.numLeaves_eq_one_iff u).mp hlen.symm).symm
  | node v₁ t₁ t₂ ih₁ ih₂ =>
    cases v₁
    intro u hu
    have hlen := congrArg List.length hu
    simp only [length_backslashCode] at hlen
    cases u with
    | nil =>
      have hp₁ := t₁.numLeaves_pos
      have hp₂ := t₂.numLeaves_pos
      simp only [BinaryTree.numLeaves] at hlen
      omega
    | node v₂ u₁ u₂ =>
      cases v₂
      have hs : t₁.numLeaves = u₁.numLeaves := by
        rcases lt_trichotomy t₁.numLeaves u₁.numLeaves with hlt | heq | hgt
        · have hm₂ : u₁.numLeaves < (BinaryTree.node () t₁ t₂).numLeaves := by
            rw [hlen, BinaryTree.numLeaves]
            have := u₂.numLeaves_pos
            omega
          have hle := sum_take_backslashCode_node_lt t₁ t₂ hlt hm₂
          rw [hu, sum_take_backslashCode_node_eq] at hle
          have := u₁.numLeaves_pos
          omega
        · exact heq
        · have hm₂ : t₁.numLeaves < (BinaryTree.node () u₁ u₂).numLeaves := by
            rw [← hlen, BinaryTree.numLeaves]
            have := t₂.numLeaves_pos
            omega
          have hle := sum_take_backslashCode_node_lt u₁ u₂ hgt hm₂
          rw [← hu, sum_take_backslashCode_node_eq] at hle
          have := t₁.numLeaves_pos
          omega
      have htake : (backslashCode (.node () t₁ t₂)).take t₁.numLeaves =
          (backslashCode (.node () u₁ u₂)).take u₁.numLeaves := by
        rw [hu, hs]
      simp only [backslashCode_node, ← length_backslashCode t₁, ← length_backslashCode u₁,
        List.take_left] at htake
      have hdrop : (backslashCode (.node () t₁ t₂)).drop t₁.numLeaves =
          (backslashCode (.node () u₁ u₂)).drop u₁.numLeaves := by
        rw [hu, hs]
      simp only [backslashCode_node, ← length_backslashCode t₁, ← length_backslashCode u₁,
        List.drop_left] at hdrop
      have hdrop' : backslashCode t₂ = backslashCode u₂ := by
        have := congrArg decLast hdrop
        simpa using this
      rw [ih₁ htake, ih₂ hdrop']

private theorem sum_take_one_eq_one_of_isValidBackslashCode {k : List ℕ}
    (hk : IsValidBackslashCode k) (hlen : 2 ≤ k.length) :
    (k.take 1).sum = 1 := by
  rcases hk with ⟨_, hpos, hpref, _⟩
  have hle : (k.take 1).sum ≤ 1 := by
    have := hpref 0 (by omega)
    simpa using this
  rcases k with _ | ⟨x, xs⟩
  · simp at hlen
  · have hx : 1 ≤ x := hpos x (by simp)
    simp only [List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil, add_zero] at hle ⊢
    omega

private theorem one_le_of_mem_decLast {l : List ℕ} (hne : l ≠ [])
    (hpos : ∀ x ∈ l, 1 ≤ x) (hlast : 2 ≤ l.getLast hne) :
    ∀ x ∈ decLast l, 1 ≤ x := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    cases l with
    | nil =>
      intro x hx
      simp only [List.getLast_singleton] at hlast
      simp only [decLast_singleton, List.mem_singleton] at hx
      omega
    | cons b ys =>
      intro x hx
      simp only [decLast_cons_cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hpos x (by simp)
      · exact ih (List.cons_ne_nil b ys) (fun y hy => hpos y (List.mem_cons_of_mem a hy))
          (by simpa using hlast) x hx

/-- Every valid backslash code `k` is the backslash code of some full binary tree $t$. -/
theorem exists_backslashCode_of_isValidBackslashCode (k : List ℕ)
    (hk : IsValidBackslashCode k) :
    ∃ t : FBT, backslashCode t = k := by
  generalize hs : k.length = s
  induction s using Nat.strong_induction_on generalizing k with
  | ind s ih =>
    rcases hk with ⟨hne, hpos, hpref, hsum⟩
    have hs_pos : 1 ≤ s := by
      rw [← hs]
      exact List.length_pos_of_ne_nil hne
    rcases eq_or_lt_of_le hs_pos with hs1 | hs2
    · rcases k with _ | ⟨x, _ | _⟩
      · contradiction
      · simp only [List.length_singleton, List.sum_cons, List.sum_nil, add_zero] at hsum
        have hx : x = 1 := by omega
        subst hx
        exact ⟨.nil, rfl⟩
      · simp at hs
        omega
    · have hk_valid : IsValidBackslashCode k := ⟨hne, hpos, hpref, hsum⟩
      let S : Finset ℕ :=
        (Finset.Icc 1 (s - 1)).filter fun j => (k.take j).sum = 2 * j - 1
      have h1_mem : 1 ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨le_rfl, by omega⟩, ?_⟩
        simpa using sum_take_one_eq_one_of_isValidBackslashCode hk_valid (by omega)
      let j : ℕ := S.max' ⟨1, h1_mem⟩
      have hj_mem : j ∈ S := Finset.max'_mem S ⟨1, h1_mem⟩
      simp only [S, Finset.mem_filter, Finset.mem_Icc] at hj_mem
      rcases hj_mem with ⟨⟨hj_ge, hj_le⟩, hj_sum⟩
      have hj_max : ∀ m, j < m → m ≤ s - 1 → (k.take m).sum ≤ 2 * m - 2 := by
        intro m hjm hms
        have hnot : m ∉ S := fun hm => not_lt_of_ge (Finset.le_max' S m hm) hjm
        simp only [S, Finset.mem_filter, Finset.mem_Icc] at hnot
        have hne_sum : (k.take m).sum ≠ 2 * m - 1 := fun heq => hnot ⟨⟨by omega, hms⟩, heq⟩
        have hle_sum : (k.take m).sum ≤ 2 * m - 1 := by
          have h1 := hpref (m - 1) (by omega)
          have hm1 : m - 1 + 1 = m := by omega
          rwa [hm1] at h1
        omega
      let k₁ : List ℕ := k.take j
      let l₂ : List ℕ := k.drop j
      let k₂ : List ℕ := decLast l₂
      have hk₁_len : k₁.length = j := by
        simp [k₁, hs]
        omega
      have hl₂_len : l₂.length = s - j := by
        simp [l₂, hs]
      have hk₂_len : k₂.length = s - j := by
        simp [k₂, hl₂_len]
      have hk₁_valid : IsValidBackslashCode k₁ := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro h
          have h0 := congrArg List.length h
          simp only [List.length_nil] at h0
          omega
        · intro x hx
          exact hpos x (List.mem_of_mem_take hx)
        · intro i hi
          rw [hk₁_len] at hi
          have htake : k₁.take (i + 1) = k.take (i + 1) := by
            simp only [k₁, List.take_take]
            rw [Nat.min_eq_left (by omega)]
          rw [htake]
          exact hpref i (by omega)
        · rw [hk₁_len]
          exact hj_sum
      have hl₂_ne : l₂ ≠ [] := by
        intro h
        have h0 := congrArg List.length h
        simp only [List.length_nil] at h0
        omega
      have hl₂_pos : ∀ x ∈ l₂, 1 ≤ x := fun x hx => hpos x (List.mem_of_mem_drop hx)
      have hl₂_sum : l₂.sum = 2 * (s - j) := by
        have hsplit : (k.take j).sum + (k.drop j).sum = k.sum := by
          rw [← List.sum_append, List.take_append_drop]
        change (k.take j).sum + l₂.sum = k.sum at hsplit
        omega
      have hl₂_take_sum : ∀ i, 1 ≤ i → i < s - j → (l₂.take i).sum ≤ 2 * i - 1 := by
        intro i hi₁ hi₂
        have happ : k.take j ++ l₂.take i = k.take (j + i) := by
          simp [l₂, List.take_add]
        have hsum_app : (k.take j).sum + (l₂.take i).sum = (k.take (j + i)).sum := by
          rw [← List.sum_append, happ]
        have hmax := hj_max (j + i) (by omega) (by omega)
        omega
      have hl₂_last : 2 ≤ l₂.getLast hl₂_ne := by
        have hsplit : l₂.take (l₂.length - 1) ++ [l₂.getLast hl₂_ne] = l₂ := by
          rw [← List.dropLast_eq_take]
          exact List.dropLast_append_getLast hl₂_ne
        have hsum_split : (l₂.take (l₂.length - 1)).sum + l₂.getLast hl₂_ne = l₂.sum := by
          have h := congrArg List.sum hsplit
          rw [List.sum_append, List.sum_singleton] at h
          exact h
        rw [hl₂_len] at hsum_split
        rcases eq_or_lt_of_le (by omega : 1 ≤ s - j) with h1 | hgt
        · rw [← h1] at hsum_split hl₂_sum
          simp at hsum_split
          omega
        · have hle := hl₂_take_sum (s - j - 1) (by omega) (by omega)
          omega
      have hk₂_valid : IsValidBackslashCode k₂ := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro h
          have h0 := congrArg List.length h
          simp only [List.length_nil] at h0
          omega
        · exact one_le_of_mem_decLast hl₂_ne hl₂_pos hl₂_last
        · intro i hi
          rw [hk₂_len] at hi
          have htake : k₂.take (i + 1) = l₂.take (i + 1) := by
            exact take_decLast_of_lt l₂ (by omega)
          rw [htake]
          exact hl₂_take_sum (i + 1) (by omega) (by omega)
        · have hsum_k₂ : k₂.sum + 1 = l₂.sum := sum_decLast hl₂_ne hl₂_pos
          rw [hk₂_len]
          omega
      rcases ih j (by omega) k₁ hk₁_valid hk₁_len with ⟨t₁, ht₁⟩
      rcases ih (s - j) (by omega) k₂ hk₂_valid hk₂_len with ⟨t₂, ht₂⟩
      refine ⟨BinaryTree.node () t₁ t₂, ?_⟩
      simp only [backslashCode_node, ht₁, ht₂]
      change k.take j ++ incLast (decLast l₂) = k
      rw [incLast_decLast hl₂_pos]
      exact List.take_append_drop j k

/-- **Lemma 7.3** (`\label{lem:backslash}`, `hamcomb05.tex:1117-1126`):
a sequence $k = (k_1, \ldots, k_s)$ satisfies `IsValidBackslashCode k` if and only if there exists
a unique full binary tree $t$ with `backslashCode t = k`. -/
theorem lem_backslash_iff_unique_tree (k : List ℕ) :
    IsValidBackslashCode k ↔ ∃! t : FBT, backslashCode t = k := by
  constructor
  · intro hk
    rcases exists_backslashCode_of_isValidBackslashCode k hk with ⟨t, ht⟩
    exact ⟨t, ht, fun u hu => backslashCode_injective (hu.trans ht.symm)⟩
  · rintro ⟨t, rfl, _⟩
    exact isValidBackslashCode_backslashCode t

/-- **Lemma 7.3** for $s \ge 2$ with the literal condition $k_s \ge 2$ included explicitly:
for any list $k$ of length $s \ge 2$, the literal conditions (1) and (2) hold if and only if
there exists a unique $t \in \mathcal{T}_s$ with `backslashCode t = k`. -/
theorem lem_backslash_iff_unique_tree_ge_two (k : List ℕ) (hs : 2 ≤ k.length) :
    (∃ hne : k ≠ [],
      (∀ x ∈ k, 1 ≤ x) ∧
      2 ≤ k.getLast hne ∧
      (∀ j < k.length - 1, (k.take (j + 1)).sum ≤ 2 * (j + 1) - 1) ∧
      k.sum = 2 * k.length - 1) ↔
      ∃! t : FBT, backslashCode t = k := by
  rw [← lem_backslash_iff_unique_tree]
  constructor
  · rintro ⟨hne, hpos, _, hpref, hsum⟩
    exact ⟨hne, hpos, hpref, hsum⟩
  · intro hk
    rcases (isValidBackslashCode_iff k).mp hk with ⟨hne, hpos, hpref, hsum⟩
    exact ⟨hne, hpos, two_le_getLast_of_isValidBackslashCode hk hs, hpref, hsum⟩

end

end Papers.arxiv_2605_02839
