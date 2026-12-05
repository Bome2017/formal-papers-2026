module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benoit Cloitre, "Counting with Hiccup
   Sequences", arXiv:2610.13908, https://arxiv.org/abs/2610.13908v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.RecursiveTree.OrderedTree
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2610_13908.Basic

/-!
# Nested Recurrences, General Increments, and Postorder Tree Models for Hiccup Sequences

This module formalizes Section 4 of Benoît Cloitre, *Counting with Hiccup Sequences*
(`arXiv:2610.13908v1`).

We first establish the nested recurrence
$$C_q(n) = q + C_q\bigl(n - C_q(n - 1)\bigr) \qquad (n > q)$$
for the complement counting function $C_q$ of the standard $(0, q + 2, 1, 2)$-hiccup sequence
$a_q$, verify that both arguments on the right lie in $\{1, \ldots, n - 1\}$, deduce uniqueness
from the initial values $C_q(n) = n$ ($1 \le n \le q$), and prove that every half-open interval
$(n, a_q(n)]$ contains $q$ missing integers.

In Subsection 4.1, we extend this analysis to general $(0, x, 1, k + 1)$-hiccup sequences $g$ with
$x \ge 2$ and $k \ge 1$. Denoting by $U(n)$ the number of positive integers at most $n$ outside
$\mathrm{im}(g)$ (with $U(0) = 0$), we prove the linear relation
$$g(n) = n + x - k - 1 + k U(n)$$
and, for $n \ge \max\{2, k, x - 1\}$, the nested recurrence
$$U(n) = x - k - 1 + \sum_{i = 1}^{k} U\bigl(n - i + 1 - U(n - i)\bigr)$$
with every recursive argument strictly between $0$ and $n$, together with the $x = k + 1$
specialization recovering the meta-Fibonacci sequence $a_{0, k}$ of Ruskey and Deugau.

In Subsection 4.2, we construct the postorder leaf-labeling tree model on `OrderedTree Unit`:
complete $k$-ary trees $K_h$ and recursive hiccup trees $T_h$ obtained by attaching $T_{h - 1}$
followed by $x - 2$ copies of $K_h$ to a new root. Whenever $|T_h| \ge n \ge 1$, the $1$-indexed
postorder leaf labels of $T_h$ at most $n$ coincide with the positive integers at most $n$ missing
from the $(0, x, 1, k + 1)$-hiccup sequence, and their count equals $U(n)$ independently of $h$.

## Main declarations

* `OrderedTree.isLeafNode`, `OrderedTree.postOrderNodes`, `OrderedTree.length_postOrderNodes`:
  leaf predicate and left-to-right postorder subtree traversal of a rooted ordered tree.
* `HiccupSequence.hiccupComplCount_nested_rec`,
  `HiccupSequence.hiccupComplCount_nested_arg_mem_Icc`,
  `HiccupSequence.eq_hiccupComplCount_of_nested_rec`,
  `HiccupSequence.existsUnique_hiccupComplCount_nested_rec`,
  `HiccupSequence.ncard_missing_Ioc_stdHiccupSeq`: nested recurrence, argument bounds, uniqueness
  characterization of $C_q$, and missing-integer count in $(n, a_q(n)]$.
* `HiccupSequence.intCast_hiccupSeq_general_transform`,
  `HiccupSequence.hiccupMissingCount_general_arg_bounds`,
  `HiccupSequence.intCast_hiccupMissingCount_general_nested`: linear transform, argument bounds,
  and nested recurrence for general $(0, x, 1, k + 1)$-hiccup sequences.
* `HiccupSequence.hiccupMissingCount_ruskey_deugau_of_le`,
  `HiccupSequence.hiccupMissingCount_ruskey_deugau_nested`,
  `HiccupSequence.hiccupSeq_ruskey_deugau_eq`,
  `HiccupSequence.eq_hiccupMissingCount_ruskey_deugau_of_nested_rec`: the $x = k + 1$
  Ruskey–Deugau specialization.
* `HiccupSequence.postOrderLeafLabels`, `HiccupSequence.completeKaryTree`,
  `HiccupSequence.hiccupTreeInit`, `HiccupSequence.hiccupTree`,
  `HiccupSequence.add_two_le_nodeCount_hiccupTree`,
  `HiccupSequence.postOrderLeafLabels_hiccupTree_inter_Iic`,
  `HiccupSequence.ncard_postOrderLeafLabels_hiccupTree_le`: postorder leaf labels, complete $k$-ary
  and hiccup trees, unbounded vertex counts, and equality between postorder leaf labels up to $n$
  and missing positive integers up to $n$.

## Source correspondence

* Section 4:
  `HiccupSequence.hiccupComplCount_nested_rec`,
  `HiccupSequence.hiccupComplCount_nested_arg_mem_Icc`,
  `HiccupSequence.eq_hiccupComplCount_of_nested_rec`,
  `HiccupSequence.existsUnique_hiccupComplCount_nested_rec`,
  `HiccupSequence.ncard_missing_Ioc_stdHiccupSeq`.
* Section 4.1: `HiccupSequence.intCast_hiccupSeq_general_transform`,
  `HiccupSequence.hiccupMissingCount_general_arg_bounds`,
  `HiccupSequence.intCast_hiccupMissingCount_general_nested`,
  `HiccupSequence.hiccupMissingCount_ruskey_deugau_of_le`,
  `HiccupSequence.hiccupMissingCount_ruskey_deugau_nested`,
  `HiccupSequence.hiccupSeq_ruskey_deugau_eq`,
  `HiccupSequence.eq_hiccupMissingCount_ruskey_deugau_of_nested_rec`.
* Section 4.2: `OrderedTree.isLeafNode`,
  `OrderedTree.postOrderNodes`, `OrderedTree.length_postOrderNodes`,
  `HiccupSequence.postOrderLeafLabels`, `HiccupSequence.completeKaryTree`,
  `HiccupSequence.hiccupTreeInit`, `HiccupSequence.hiccupTree`,
  `HiccupSequence.add_two_le_nodeCount_hiccupTree`,
  `HiccupSequence.exists_le_nodeCount_hiccupTree`,
  `HiccupSequence.length_children_hiccupTree`,
  `HiccupSequence.postOrderLeafLabels_hiccupTree_inter_Iic`,
  `HiccupSequence.ncard_postOrderLeafLabels_hiccupTree_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace OrderedTree

section PostOrder

variable {α : Type*}

/-- Boolean test checking whether the root vertex of an ordered tree is a leaf (has no children). -/
def isLeafNode : OrderedTree α → Bool
  | .node _ [] => true
  | .node _ (_ :: _) => false

theorem isLeafNode_def (t : OrderedTree α) :
    t.isLeafNode = match t with
      | .node _ [] => true
      | .node _ (_ :: _) => false :=
  rfl

@[simp, grind =]
theorem isLeafNode_leaf (l : α) : (node l []).isLeafNode = true :=
  rfl

@[simp, grind =]
theorem isLeafNode_cons (l : α) (c : OrderedTree α) (cs : List (OrderedTree α)) :
    (node l (c :: cs)).isLeafNode = false :=
  rfl

/-- An ordered tree is a leaf node if and only if its list of direct children is empty. -/
theorem isLeafNode_eq_true_iff (t : OrderedTree α) :
    t.isLeafNode = true ↔ t.children = [] := by
  cases t with
  | node l cs =>
    cases cs <;> simp

/-- An ordered tree is not a leaf node if and only if its list of direct children is nonempty. -/
theorem isLeafNode_eq_false_iff (t : OrderedTree α) :
    t.isLeafNode = false ↔ t.children ≠ [] := by
  cases t with
  | node l cs =>
    cases cs <;> simp

/-- Left-to-right postorder traversal of subtrees of a rooted ordered tree, visiting the child
subtrees from left to right and then the root subtree itself. -/
def postOrderNodes : OrderedTree α → List (OrderedTree α)
  | .node l cs => (cs.flatMap postOrderNodes) ++ [.node l cs]

theorem postOrderNodes_def (t : OrderedTree α) :
    t.postOrderNodes = match t with
      | .node l cs => (cs.flatMap postOrderNodes) ++ [.node l cs] := by
  cases t
  rw [postOrderNodes]

@[simp, grind =]
theorem postOrderNodes_node (l : α) (cs : List (OrderedTree α)) :
    (node l cs).postOrderNodes = cs.flatMap postOrderNodes ++ [node l cs] := by
  rw [postOrderNodes]

/-- The postorder subtree list of a single leaf `node l []` is `[node l []]`. -/
theorem postOrderNodes_leaf (l : α) : (node l []).postOrderNodes = [node l []] := by
  simp

/-- The number of subtrees visited in postorder equals the vertex count `t.nodeCount`. -/
@[simp, grind =]
theorem length_postOrderNodes (t : OrderedTree α) :
    t.postOrderNodes.length = t.nodeCount := by
  induction t with
  | node l cs ih =>
    rw [postOrderNodes_node, nodeCount_node, List.length_append, List.length_singleton,
      Nat.add_comm]
    congr 1
    induction cs with
    | nil => rfl
    | cons c cs ihcs =>
      simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
      rw [ih c List.mem_cons_self, ihcs fun d hd ↦ ih d (List.mem_cons_of_mem c hd)]

/-- The postorder traversal list of any ordered tree is nonempty. -/
theorem postOrderNodes_ne_nil (t : OrderedTree α) : t.postOrderNodes ≠ [] := by
  cases t
  simp

end PostOrder

end OrderedTree

namespace HiccupSequence

/-! ### Helper Lemmas on Value Counts for `(0, x, 1, k + 1)`-Hiccup Sequences -/

/-- Number of positive integers at most `m` belonging to the range of `hiccupSeq 0 x 1 (k + 1)`. -/
private noncomputable def valCount (x k m : ℕ) : ℕ :=
  m - hiccupMissingCount 0 x 1 (k + 1) m

private lemma monotone_valCount (x k : ℕ) : Monotone (valCount x k) := by
  classical
  refine monotone_nat_of_le_succ fun m ↦ ?_
  dsimp only [valCount]
  rw [hiccupMissingCount_succ]
  have hle := hiccupMissingCount_le 0 x 1 (k + 1) m
  split_ifs <;> omega

private lemma valCount_hiccupSeq {x k i : ℕ} (hx : 2 ≤ x) (hi : 1 ≤ i) :
    valCount x k (hiccupSeq 0 x 1 (k + 1) i) = i := by
  have hpart := hiccupSeq_eq_add_hiccupMissingCount_hiccupSeq (j := 0) (x := x) (y := 1)
    (z := k + 1) (by omega) le_rfl (by omega) hi
  dsimp only [valCount]
  omega

private lemma hiccupSeq_notMem_missingSet {x k i : ℕ} (hi : 1 ≤ i) :
    hiccupSeq 0 x 1 (k + 1) i ∉ hiccupMissingSet 0 x 1 (k + 1) := by
  rw [mem_hiccupMissingSet_iff]
  exact fun h ↦ h.2 (hiccupSeq_mem_hiccupRange hi)

private lemma hiccupMissingCount_hiccupSeq_eq_sub_one {x k i : ℕ} (hx : 2 ≤ x) (hi : 1 ≤ i) :
    hiccupMissingCount 0 x 1 (k + 1) (hiccupSeq 0 x 1 (k + 1) i) =
      hiccupMissingCount 0 x 1 (k + 1) (hiccupSeq 0 x 1 (k + 1) i - 1) := by
  set g := hiccupSeq 0 x 1 (k + 1) i
  have hg2 : 2 ≤ g := by
    have hle := le_hiccupSeq (j := 0) (x := x) (y := 1) (z := k + 1) hi
    omega
  have hnot : (g - 1) + 1 ∉ hiccupMissingSet 0 x 1 (k + 1) := by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ g)]
    exact hiccupSeq_notMem_missingSet hi
  simpa [Nat.sub_add_cancel (by omega : 1 ≤ g)] using
    hiccupMissingCount_succ_of_notMem (j := 0) (x := x) (y := 1) (z := k + 1)
      (n := g - 1) hnot

private lemma valCount_hiccupSeq_sub_one {x k i : ℕ} (hx : 2 ≤ x) (hi : 1 ≤ i) :
    valCount x k (hiccupSeq 0 x 1 (k + 1) i - 1) = i - 1 := by
  have hpart := hiccupSeq_eq_add_hiccupMissingCount_hiccupSeq (j := 0) (x := x) (y := 1)
    (z := k + 1) (by omega) le_rfl (by omega) hi
  have heq := hiccupMissingCount_hiccupSeq_eq_sub_one (k := k) hx hi
  dsimp only [valCount]
  omega

private lemma le_hiccupSeq_sub_missingCount {x k t : ℕ} (hx : 2 ≤ x) (ht : 1 ≤ t) :
    t ≤ hiccupSeq 0 x 1 (k + 1) (t - hiccupMissingCount 0 x 1 (k + 1) (t - 1)) := by
  set r := t - hiccupMissingCount 0 x 1 (k + 1) (t - 1)
  have hle_cnt := hiccupMissingCount_le 0 x 1 (k + 1) (t - 1)
  have hr1 : 1 ≤ r := by omega
  have hr_eq : valCount x k (t - 1) = r - 1 := by
    dsimp only [valCount]
    omega
  by_contra! hlt
  have hmono : valCount x k (hiccupSeq 0 x 1 (k + 1) r) ≤ valCount x k (t - 1) :=
    monotone_valCount x k (by omega)
  rw [valCount_hiccupSeq hx hr1, hr_eq] at hmono
  omega

private lemma hiccupSeq_pred_lt_of_two_le_sub_missingCount {x k t : ℕ} (hx : 2 ≤ x) (ht : 1 ≤ t)
    (hr : 2 ≤ t - hiccupMissingCount 0 x 1 (k + 1) (t - 1)) :
    hiccupSeq 0 x 1 (k + 1) (t - hiccupMissingCount 0 x 1 (k + 1) (t - 1) - 1) < t := by
  set r := t - hiccupMissingCount 0 x 1 (k + 1) (t - 1)
  have hle_cnt := hiccupMissingCount_le 0 x 1 (k + 1) (t - 1)
  have hr_eq : valCount x k (t - 1) = r - 1 := by
    dsimp only [valCount]
    omega
  by_contra! hle
  have hmono : valCount x k (t - 1) ≤ valCount x k (hiccupSeq 0 x 1 (k + 1) (r - 1) - 1) :=
    monotone_valCount x k (by omega)
  rw [hr_eq, valCount_hiccupSeq_sub_one hx (by omega)] at hmono
  omega

/-! ### Section 4.0: Nested Recurrence for `C_q` -/

/-- For $q \ge 1$ and $n > q$, both recursive arguments $n - 1$ and $n - C_q(n - 1)$ in the nested
recurrence for $C_q(n)$ lie in $\{1, \ldots, n - 1\}$. -/
theorem hiccupComplCount_nested_arg_mem_Icc {q n : ℕ} (hq : 1 ≤ q) (hn : q < n) :
    n - 1 ∈ Set.Icc 1 (n - 1) ∧ n - hiccupComplCount q (n - 1) ∈ Set.Icc 1 (n - 1) := by
  have hlo : 1 ≤ hiccupComplCount q (n - 1) := one_le_hiccupComplCount hq (by omega)
  have hhi : hiccupComplCount q (n - 1) ≤ n - 1 := hiccupComplCount_le_self q (n - 1)
  simp only [Set.mem_Icc]
  omega

/-- Nested recurrence for the complement counting function $C_q$ of $a_q$: for $q \ge 1$ and
$n > q$, $C_q(n) = q + C_q(n - C_q(n - 1))$. -/
theorem hiccupComplCount_nested_rec {q n : ℕ} (hq : 1 ≤ q) (hn : q < n) :
    hiccupComplCount q n = q + hiccupComplCount q (n - hiccupComplCount q (n - 1)) := by
  set r := n - hiccupComplCount q (n - 1)
  have hr_eq : r = n - hiccupMissingCount 0 (q + 2) 1 2 (n - 1) := by
    rw [← hiccupComplCount_eq_missingCount hq]
  have hr_mem : r ∈ Set.Icc 1 (n - 1) := (hiccupComplCount_nested_arg_mem_Icc hq hn).2
  have hr1 : 1 ≤ r := hr_mem.1
  have hn_le : n ≤ stdHiccupSeq q r := by
    rw [stdHiccupSeq_def, hr_eq]
    exact le_hiccupSeq_sub_missingCount (x := q + 2) (k := 1) (by omega) (by omega)
  have har_le : stdHiccupSeq q r ≤ n + 1 := by
    rcases eq_or_lt_of_le hr1 with hr_one | hr2
    · rw [← hr_one, stdHiccupSeq_one]
      omega
    · have hlt : stdHiccupSeq q (r - 1) < n := by
        rw [stdHiccupSeq_def, hr_eq]
        exact hiccupSeq_pred_lt_of_two_le_sub_missingCount (x := q + 2) (k := 1) (by omega)
          (by omega) (hr_eq ▸ hr2)
      have hstep : stdHiccupSeq q r ≤ stdHiccupSeq q (r - 1) + 2 := by
        simpa [Nat.sub_add_cancel (by omega : 1 ≤ r)] using
          stdHiccupSeq_succ_le (q := q) (n := r - 1) (by omega)
      omega
  have hCn : hiccupComplCount q n = hiccupComplCount q (stdHiccupSeq q r) := by
    rcases eq_or_lt_of_le hn_le with heq | hlt
    · rw [heq]
    · have har_eq : stdHiccupSeq q r = n + 1 := by omega
      rw [har_eq, hiccupComplCount_eq_missingCount hq, hiccupComplCount_eq_missingCount hq]
      have hnot : n + 1 ∉ hiccupMissingSet 0 (q + 2) 1 2 := by
        rw [← har_eq, stdHiccupSeq_def]
        exact hiccupSeq_notMem_missingSet hr1
      exact (hiccupMissingCount_succ_of_notMem hnot).symm
  rw [hCn, hiccupComplCount_stdHiccupSeq hq hr1, Nat.add_comm]

/-- Uniqueness of the complement counting function $C_q$ from its initial values $F(n) = n$ on
$1 \le n \le q$ and nested recurrence $F(n) = q + F(n - F(n - 1))$ for $n > q$. -/
theorem eq_hiccupComplCount_of_nested_rec {q : ℕ} (hq : 1 ≤ q) {F : ℕ → ℕ}
    (hinit : ∀ n, 1 ≤ n → n ≤ q → F n = n)
    (hrec : ∀ n, q < n → F n = q + F (n - F (n - 1))) {n : ℕ} (hn : 1 ≤ n) :
    F n = hiccupComplCount q n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases le_or_gt n q with hnq | hnq
    · rw [hinit n hn hnq, hiccupComplCount_of_le hq (by omega)]
    · obtain ⟨⟨hpred1, _⟩, ⟨harg1, harg2⟩⟩ := hiccupComplCount_nested_arg_mem_Icc hq hnq
      have hFn1 : F (n - 1) = hiccupComplCount q (n - 1) := ih (n - 1) (by omega) hpred1
      rw [hrec n hnq, hFn1, ih (n - hiccupComplCount q (n - 1)) (by omega) harg1,
        ← hiccupComplCount_nested_rec hq hnq]

/-- Existence and uniqueness characterization of `hiccupComplCount q` ($q \ge 1$) among sequences
$F : \mathbb{N} \to \mathbb{N}$ with $F(0) = 0$, $F(n) = n$ for $1 \le n \le q$, and
$F(n) = q + F(n - F(n - 1))$ for $n > q$. -/
theorem existsUnique_hiccupComplCount_nested_rec {q : ℕ} (hq : 1 ≤ q) :
    ∃! F : ℕ → ℕ, F 0 = 0 ∧ (∀ n, 1 ≤ n → n ≤ q → F n = n) ∧
      ∀ n, q < n → F n = q + F (n - F (n - 1)) := by
  refine ⟨hiccupComplCount q, ⟨hiccupComplCount_zero q,
    fun n _ hnq ↦ hiccupComplCount_of_le hq (by omega),
    fun n hnq ↦ hiccupComplCount_nested_rec hq hnq⟩, ?_⟩
  rintro F ⟨hF0, hFinit, hFrec⟩
  funext n
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [hF0, hiccupComplCount_zero]
  · exact eq_hiccupComplCount_of_nested_rec hq hFinit hFrec (by omega)

/-- For $q, n \ge 1$, the half-open interval $(n, a_q(n)]$ contains $q$ positive integers missing
from $a_q$. -/
theorem ncard_missing_Ioc_stdHiccupSeq {q n : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n) :
    {m ∈ Set.Ioc n (stdHiccupSeq q n) | m ∈ hiccupMissingSet 0 (q + 2) 1 2}.ncard = q := by
  set N := stdHiccupSeq q n
  have hnN : n ≤ N := by
    have := le_stdHiccupSeq (q := q) hn
    omega
  let A : Set ℕ := {m : ℕ | m ∈ hiccupMissingSet 0 (q + 2) 1 2 ∧ m ≤ n}
  let B : Set ℕ := {m ∈ Set.Ioc n N | m ∈ hiccupMissingSet 0 (q + 2) 1 2}
  let C : Set ℕ := {m : ℕ | m ∈ hiccupMissingSet 0 (q + 2) 1 2 ∧ m ≤ N}
  have hfinA : A.Finite := (Set.finite_Iic n).subset fun _ hm ↦ hm.2
  have hfinB : B.Finite := (Set.finite_Iic N).subset fun _ hm ↦ hm.1.2
  have hdisj : Disjoint A B := Set.disjoint_left.mpr fun m hmA hmB ↦ by
    have := hmA.2
    have := hmB.1.1
    omega
  have hunion : A ∪ B = C := by
    ext m
    simp only [Set.mem_union, A, B, C, Set.mem_ofPred_eq, Set.mem_Ioc]
    constructor
    · rintro (⟨hm, hmn⟩ | ⟨⟨_, hmN⟩, hm⟩)
      · exact ⟨hm, hmn.trans hnN⟩
      · exact ⟨hm, hmN⟩
    · rintro ⟨hm, hmN⟩
      rcases le_or_gt m n with hmn | hmn
      · exact Or.inl ⟨hm, hmn⟩
      · exact Or.inr ⟨⟨hmn, hmN⟩, hm⟩
  have hcardA : A.ncard = hiccupComplCount q n := by
    rw [← Nat.card_coe_set_eq, ← hiccupMissingCount_eq_natCard,
      ← hiccupComplCount_eq_missingCount hq]
  have hcardC : C.ncard = hiccupComplCount q N := by
    rw [← Nat.card_coe_set_eq, ← hiccupMissingCount_eq_natCard,
      ← hiccupComplCount_eq_missingCount hq]
  have hsum : (A ∪ B).ncard = A.ncard + B.ncard := Set.ncard_union_eq hdisj hfinA hfinB
  rw [hunion, hcardC, hcardA, hiccupComplCount_stdHiccupSeq hq hn] at hsum
  change B.ncard = q
  omega

/-! ### Subsection 4.1: General Increments (`z = k + 1`) -/

/-- Linear relation between the $(0, x, 1, k + 1)$-hiccup sequence $g$ and its missing-integer
counting function $U$: for $x \ge 2$, $k \ge 1$, and $n \ge 1$,
$g(n) = n + x - k - 1 + k U(n)$. -/
theorem intCast_hiccupSeq_general_transform {x k n : ℕ} (hx : 2 ≤ x) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    (hiccupSeq 0 x 1 (k + 1) n : ℤ) =
      (n : ℤ) + x - k - 1 + (k : ℤ) * hiccupMissingCount 0 x 1 (k + 1) n := by
  have hseq := hiccupSeq_zero_one_succ_eq hx hk hn
  have hcnt := one_le_hiccupMissingCount (j := 0) (x := x) (y := 1) (z := k + 1) hx hn
  have hmul : k * (hiccupMissingCount 0 x 1 (k + 1) n - 1) + k =
      k * hiccupMissingCount 0 x 1 (k + 1) n := by
    rw [← Nat.mul_add_one, Nat.sub_add_cancel hcnt]
  have hnat : hiccupSeq 0 x 1 (k + 1) n + k =
      n + x - 1 + k * hiccupMissingCount 0 x 1 (k + 1) n := by
    omega
  omega

/-- Range bounds for the recursive arguments of the general nested recurrence: for $x \ge 2$,
$n \ge \max\{2, k, x - 1\}$, and $1 \le i \le k$, the inner count satisfies
$U(n - i) \le n - i$ and the outer argument $n - i + 1 - U(n - i)$ is a positive integer strictly
smaller than $n$. -/
theorem hiccupMissingCount_general_arg_bounds {x k n i : ℕ} (hx : 2 ≤ x)
    (hn : max 2 (max k (x - 1)) ≤ n) (hi : i ∈ Finset.Icc 1 k) :
    hiccupMissingCount 0 x 1 (k + 1) (n - i) ≤ n - i ∧
      1 ≤ n - i + 1 - hiccupMissingCount 0 x 1 (k + 1) (n - i) ∧
      n - i + 1 - hiccupMissingCount 0 x 1 (k + 1) (n - i) < n := by
  obtain ⟨hi1, hik⟩ := Finset.mem_Icc.mp hi
  have hn2 : 2 ≤ n := le_of_max_le_left hn
  have hnk : k ≤ n := le_of_max_le_left (le_of_max_le_right hn)
  have hle : hiccupMissingCount 0 x 1 (k + 1) (n - i) ≤ n - i :=
    hiccupMissingCount_le 0 x 1 (k + 1) (n - i)
  refine ⟨hle, by omega, ?_⟩
  rcases eq_or_ne (n - i) 0 with hzero | hpos
  · rw [hzero, hiccupMissingCount_zero]
    omega
  · have hpos1 : 1 ≤ hiccupMissingCount 0 x 1 (k + 1) (n - i) :=
      one_le_hiccupMissingCount hx (by omega)
    omega

private lemma hiccupSeq_succ_of_mem_missingSet {x k j : ℕ} (hx : 2 ≤ x) (hk : 1 ≤ k)
    (hj : 1 ≤ j) (hm : j + 1 ∈ hiccupMissingSet 0 x 1 (k + 1)) :
    hiccupSeq 0 x 1 (k + 1) (j + 1) = hiccupSeq 0 x 1 (k + 1) j + (k + 1) := by
  have h1 := hiccupSeq_zero_one_succ_eq hx hk hj
  have h2 := hiccupSeq_zero_one_succ_eq hx hk (n := j + 1) (by omega)
  have hcnt := one_le_hiccupMissingCount (j := 0) (x := x) (y := 1) (z := k + 1) hx hj
  rw [hiccupMissingCount_succ_of_mem hm] at h2
  have hmul : k * (hiccupMissingCount 0 x 1 (k + 1) j + 1 - 1) =
      k * (hiccupMissingCount 0 x 1 (k + 1) j - 1) + k := by
    rw [show hiccupMissingCount 0 x 1 (k + 1) j + 1 - 1 =
      (hiccupMissingCount 0 x 1 (k + 1) j - 1) + 1 by omega, Nat.mul_add, mul_one]
  omega

private lemma hiccupSeq_succ_of_notMem_missingSet {x k j : ℕ} (hx : 2 ≤ x) (hk : 1 ≤ k)
    (hj : 1 ≤ j) (hm : j + 1 ∉ hiccupMissingSet 0 x 1 (k + 1)) :
    hiccupSeq 0 x 1 (k + 1) (j + 1) = hiccupSeq 0 x 1 (k + 1) j + 1 := by
  have h1 := hiccupSeq_zero_one_succ_eq hx hk hj
  have h2 := hiccupSeq_zero_one_succ_eq hx hk (n := j + 1) (by omega)
  rw [hiccupMissingCount_succ_of_notMem hm] at h2
  omega

private lemma mem_missingSet_iff_exists_skipped_block {x k m : ℕ} (hx : 2 ≤ x) (hk : 1 ≤ k)
    (hm : x ≤ m) :
    m ∈ hiccupMissingSet 0 x 1 (k + 1) ↔
      ∃ i < k, ∃ j, 1 ≤ j ∧ j + 1 ∈ hiccupMissingSet 0 x 1 (k + 1) ∧
        m = hiccupSeq 0 x 1 (k + 1) j + 1 + i := by
  constructor
  · intro hmem
    set r := (m + 1) - hiccupMissingCount 0 x 1 (k + 1) m
    have hr2 : 2 ≤ r := by
      have hv1 : 1 ≤ valCount x k m := by
        calc
          1 = valCount x k (hiccupSeq 0 x 1 (k + 1) 1) := (valCount_hiccupSeq hx le_rfl).symm
          _ ≤ valCount x k m := monotone_valCount x k (by simpa using hm)
      dsimp only [valCount] at hv1
      omega
    have hlt_hi : m < hiccupSeq 0 x 1 (k + 1) r := by
      have := le_hiccupSeq_sub_missingCount (x := x) (k := k) (t := m + 1) hx (by omega)
      simpa [r] using this
    have hle_lo : hiccupSeq 0 x 1 (k + 1) (r - 1) ≤ m := by
      have hlt_prev := hiccupSeq_pred_lt_of_two_le_sub_missingCount (x := x) (k := k) (t := m + 1)
        hx (by omega) (by simpa only [Nat.add_sub_cancel] using hr2)
      simpa only [Nat.add_sub_cancel] using Nat.le_of_lt_succ hlt_prev
    set j := r - 1
    have hj1 : 1 ≤ j := by omega
    have hr_eq : r = j + 1 := by omega
    rw [hr_eq] at hlt_hi
    have hne : hiccupSeq 0 x 1 (k + 1) j ≠ m := fun heq ↦
      hiccupSeq_notMem_missingSet hj1 (heq ▸ hmem)
    have hj_mem : j + 1 ∈ hiccupMissingSet 0 x 1 (k + 1) := by
      by_contra hj_not
      have hstep := hiccupSeq_succ_of_notMem_missingSet hx hk hj1 hj_not
      omega
    have hstep := hiccupSeq_succ_of_mem_missingSet hx hk hj1 hj_mem
    refine ⟨m - (hiccupSeq 0 x 1 (k + 1) j + 1), by omega, j, hj1, hj_mem, by omega⟩
  · rintro ⟨i, hik, j, hj1, hj_mem, rfl⟩
    have hstep := hiccupSeq_succ_of_mem_missingSet hx hk hj1 hj_mem
    refine ⟨by omega, ?_⟩
    rw [mem_hiccupRange_iff]
    rintro ⟨s, hs1, hseq⟩
    rcases le_or_gt s j with hsj | hsj
    · have hmono := (strictMonoOn_hiccupSeq (j := 0) (x := x) le_rfl
        (by omega : 1 ≤ k + 1)).monotoneOn hs1 hj1 hsj
      omega
    · have hmono := (strictMonoOn_hiccupSeq (j := 0) (x := x) le_rfl
        (by omega : 1 ≤ k + 1)).monotoneOn (show 1 ≤ j + 1 by omega) hs1 (by omega : j + 1 ≤ s)
      omega

private lemma skipped_block_index_unique {x k i₁ i₂ j₁ j₂ : ℕ} (hx : 2 ≤ x) (hk : 1 ≤ k)
    (hi₁ : i₁ < k) (hi₂ : i₂ < k) (hj₁ : 1 ≤ j₁) (hj₂ : 1 ≤ j₂)
    (hm₁ : j₁ + 1 ∈ hiccupMissingSet 0 x 1 (k + 1))
    (hm₂ : j₂ + 1 ∈ hiccupMissingSet 0 x 1 (k + 1))
    (heq : hiccupSeq 0 x 1 (k + 1) j₁ + 1 + i₁ = hiccupSeq 0 x 1 (k + 1) j₂ + 1 + i₂) :
    i₁ = i₂ := by
  have hstep₁ := hiccupSeq_succ_of_mem_missingSet hx hk hj₁ hm₁
  have hstep₂ := hiccupSeq_succ_of_mem_missingSet hx hk hj₂ hm₂
  have hj_eq : j₁ = j₂ := by
    rcases lt_trichotomy j₁ j₂ with hlt | heqj | hgt
    · have hmono := (strictMonoOn_hiccupSeq (j := 0) (x := x) le_rfl
        (by omega : 1 ≤ k + 1)).monotoneOn (show 1 ≤ j₁ + 1 by omega) hj₂ (by omega : j₁ + 1 ≤ j₂)
      omega
    · exact heqj
    · have hmono := (strictMonoOn_hiccupSeq (j := 0) (x := x) le_rfl
        (by omega : 1 ≤ k + 1)).monotoneOn (show 1 ≤ j₂ + 1 by omega) hj₁ (by omega : j₂ + 1 ≤ j₁)
      omega
  subst hj_eq
  omega

/-- Auxiliary extended nested term $\widetilde{F}(z) = 1$ for $z \le 0$ and
$U(z - U(z - 1))$ for $z \ge 1$. -/
private noncomputable def extNestedTerm (x k : ℕ) (z : ℤ) : ℤ :=
  if z ≤ 0 then 1
  else
    let t := z.toNat
    (hiccupMissingCount 0 x 1 (k + 1) (t - hiccupMissingCount 0 x 1 (k + 1) (t - 1)) : ℤ)

/-- Indicator of $\delta_j = g(j) + 1$ at miss steps $j + 1 \in M$ ($j \ge 1$). -/
private noncomputable def skippedStartIndicator (x k : ℕ) (z : ℤ) : ℤ := by
  classical
  exact if ∃ j, 1 ≤ j ∧ j + 1 ∈ hiccupMissingSet 0 x 1 (k + 1) ∧
      z = (hiccupSeq 0 x 1 (k + 1) j : ℤ) + 1
    then 1 else 0

private lemma skippedStartIndicator_of_exists {x k : ℕ} {z : ℤ}
    (h : ∃ j, 1 ≤ j ∧ j + 1 ∈ hiccupMissingSet 0 x 1 (k + 1) ∧
      z = (hiccupSeq 0 x 1 (k + 1) j : ℤ) + 1) :
    skippedStartIndicator x k z = 1 := by
  dsimp only [skippedStartIndicator]
  split_ifs
  rfl

private lemma skippedStartIndicator_of_not_exists {x k : ℕ} {z : ℤ}
    (h : ¬ ∃ j, 1 ≤ j ∧ j + 1 ∈ hiccupMissingSet 0 x 1 (k + 1) ∧
      z = (hiccupSeq 0 x 1 (k + 1) j : ℤ) + 1) :
    skippedStartIndicator x k z = 0 := by
  dsimp only [skippedStartIndicator]
  split_ifs
  rfl

private lemma extNestedTerm_of_le {x k : ℕ} (hx : 2 ≤ x) {z : ℤ} (hz : z ≤ x) :
    extNestedTerm x k z = 1 := by
  dsimp only [extNestedTerm]
  split_ifs with hz0
  · rfl
  · set t := z.toNat
    have ht1 : 1 ≤ t := by omega
    have htx : t ≤ x := by omega
    rw [hiccupMissingCount_of_lt (by omega : t - 1 < x),
      show t - (t - 1) = 1 by omega, hiccupMissingCount_of_lt hx]
    rfl

private lemma extNestedTerm_nat_succ_sub {x k t : ℕ} (hx : 2 ≤ x) (ht : 1 ≤ t) :
    extNestedTerm x k ((t + 1 : ℕ) : ℤ) - extNestedTerm x k (t : ℤ) =
      skippedStartIndicator x k ((t + 1 : ℕ) : ℤ) := by
  have hpos1 : ¬ (((t + 1 : ℕ) : ℤ) ≤ 0) := by omega
  have hpos2 : ¬ ((t : ℤ) ≤ 0) := by omega
  simp only [extNestedTerm, hpos1, hpos2, ↓reduceIte, Int.toNat_natCast, Nat.add_sub_cancel]
  by_cases ht_mem : t ∈ hiccupMissingSet 0 x 1 (k + 1)
  · have hU : hiccupMissingCount 0 x 1 (k + 1) t =
        hiccupMissingCount 0 x 1 (k + 1) (t - 1) + 1 := by
      simpa [Nat.sub_add_cancel ht] using
        hiccupMissingCount_succ_of_mem (j := 0) (x := x) (y := 1) (z := k + 1) (n := t - 1)
          (by simpa [Nat.sub_add_cancel ht] using ht_mem)
    have hle := hiccupMissingCount_le 0 x 1 (k + 1) (t - 1)
    have harg : t + 1 - hiccupMissingCount 0 x 1 (k + 1) t =
        t - hiccupMissingCount 0 x 1 (k + 1) (t - 1) := by omega
    have hno : ¬ ∃ j, 1 ≤ j ∧ j + 1 ∈ hiccupMissingSet 0 x 1 (k + 1) ∧
        ((t + 1 : ℕ) : ℤ) = (hiccupSeq 0 x 1 (k + 1) j : ℤ) + 1 := by
      rintro ⟨j, hj1, _, heq⟩
      have hj_eq : hiccupSeq 0 x 1 (k + 1) j = t := by omega
      exact hiccupSeq_notMem_missingSet hj1 (hj_eq ▸ ht_mem)
    rw [harg, skippedStartIndicator_of_not_exists hno, sub_self]
  · have ht_range : t ∈ hiccupRange 0 x 1 (k + 1) := by
      by_contra hnr
      exact ht_mem ⟨ht, hnr⟩
    rcases mem_hiccupRange_iff.mp ht_range with ⟨j, hj1, rfl⟩
    have hU : hiccupMissingCount 0 x 1 (k + 1) (hiccupSeq 0 x 1 (k + 1) j) =
        hiccupMissingCount 0 x 1 (k + 1) (hiccupSeq 0 x 1 (k + 1) j - 1) :=
      hiccupMissingCount_hiccupSeq_eq_sub_one hx hj1
    have hv := valCount_hiccupSeq_sub_one (x := x) (k := k) hx hj1
    dsimp only [valCount] at hv
    have hle_cnt := hiccupMissingCount_le 0 x 1 (k + 1) (hiccupSeq 0 x 1 (k + 1) j - 1)
    have harg1 : hiccupSeq 0 x 1 (k + 1) j -
        hiccupMissingCount 0 x 1 (k + 1) (hiccupSeq 0 x 1 (k + 1) j - 1) = j := by omega
    have harg2 : hiccupSeq 0 x 1 (k + 1) j + 1 -
        hiccupMissingCount 0 x 1 (k + 1) (hiccupSeq 0 x 1 (k + 1) j) = j + 1 := by omega
    rw [harg1, harg2]
    by_cases hj_mem : j + 1 ∈ hiccupMissingSet 0 x 1 (k + 1)
    · rw [skippedStartIndicator_of_exists ⟨j, hj1, hj_mem, by push_cast; ring⟩,
        hiccupMissingCount_succ_of_mem hj_mem]
      push_cast
      ring
    · have hno : ¬ ∃ i, 1 ≤ i ∧ i + 1 ∈ hiccupMissingSet 0 x 1 (k + 1) ∧
          ((hiccupSeq 0 x 1 (k + 1) j + 1 : ℕ) : ℤ) =
            (hiccupSeq 0 x 1 (k + 1) i : ℤ) + 1 := by
        rintro ⟨i, hi1, hi_mem, heq⟩
        have hij : i = j :=
          injOn_hiccupSeq (j := 0) (x := x) le_rfl (by omega : 1 ≤ k + 1) hi1 hj1 (by omega)
        exact hj_mem (hij ▸ hi_mem)
      rw [skippedStartIndicator_of_not_exists hno, hiccupMissingCount_succ_of_notMem hj_mem,
        sub_self]

private lemma extNestedTerm_sub_pred {x k : ℕ} (hx : 2 ≤ x) (z : ℤ) :
    extNestedTerm x k z - extNestedTerm x k (z - 1) = skippedStartIndicator x k z := by
  rcases le_or_gt z 1 with hz1 | hz1
  · rw [extNestedTerm_of_le hx (by omega), extNestedTerm_of_le hx (by omega), sub_self]
    refine (skippedStartIndicator_of_not_exists ?_).symm
    rintro ⟨j, hj1, _, heq⟩
    have hge := le_hiccupSeq (j := 0) (x := x) (y := 1) (z := k + 1) hj1
    omega
  · set t := (z - 1).toNat
    have ht1 : 1 ≤ t := by omega
    have hz_eq : z = ((t + 1 : ℕ) : ℤ) := by omega
    have hz1_eq : z - 1 = (t : ℤ) := by omega
    rw [hz1_eq, hz_eq, extNestedTerm_nat_succ_sub hx ht1]

private lemma intCast_hiccupMissingCount_eq_sum_range {x k n : ℕ} (hx : 2 ≤ x) (hk : 1 ≤ k)
    (hn : x - 1 ≤ n) :
    (hiccupMissingCount 0 x 1 (k + 1) n : ℤ) =
      (x : ℤ) - k - 1 + ∑ i ∈ Finset.range k, extNestedTerm x k ((n : ℤ) - i) := by
  classical
  obtain ⟨d, rfl⟩ : ∃ d, n = (x - 1) + d := ⟨n - (x - 1), by omega⟩
  clear hn
  induction d with
  | zero =>
    simp only [Nat.add_zero]
    rw [hiccupMissingCount_of_lt (by omega : x - 1 < x)]
    have hsum : ∑ i ∈ Finset.range k, extNestedTerm x k (((x - 1 : ℕ) : ℤ) - i) = k := by
      have hterm : ∀ i ∈ Finset.range k, extNestedTerm x k (((x - 1 : ℕ) : ℤ) - i) = 1 :=
        fun i _ ↦ extNestedTerm_of_le hx (by omega)
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [hsum]
    omega
  | succ d ih =>
    set m := (x - 1) + d
    have hm_ge : x ≤ m + 1 := by omega
    have hdiff_sum :
        (∑ i ∈ Finset.range k, extNestedTerm x k (((m + 1 : ℕ) : ℤ) - i)) -
          (∑ i ∈ Finset.range k, extNestedTerm x k ((m : ℤ) - i)) =
        if m + 1 ∈ hiccupMissingSet 0 x 1 (k + 1) then 1 else 0 := by
      rw [← Finset.sum_sub_distrib]
      have hcongr : ∀ i ∈ Finset.range k,
          extNestedTerm x k (((m + 1 : ℕ) : ℤ) - i) - extNestedTerm x k ((m : ℤ) - i) =
            skippedStartIndicator x k (((m + 1 : ℕ) : ℤ) - i) := by
        intro i _
        have hsub : ((m : ℤ) - i) = (((m + 1 : ℕ) : ℤ) - i) - 1 := by push_cast; ring
        rw [hsub, extNestedTerm_sub_pred hx]
      rw [Finset.sum_congr rfl hcongr]
      split_ifs with hmem
      · obtain ⟨i₀, hi₀, j₀, hj₀1, hj₀_mem, hmj₀⟩ :=
          (mem_missingSet_iff_exists_skipped_block hx hk hm_ge).mp hmem
        have hterm : ∀ i ∈ Finset.range k,
            skippedStartIndicator x k (((m + 1 : ℕ) : ℤ) - i) = if i = i₀ then 1 else 0 := by
          intro i hi
          have hik : i < k := Finset.mem_range.mp hi
          split_ifs with heq
          · subst heq
            exact skippedStartIndicator_of_exists ⟨j₀, hj₀1, hj₀_mem, by omega⟩
          · refine skippedStartIndicator_of_not_exists ?_
            rintro ⟨j, hj1, hj_mem, hcast⟩
            have hnat : hiccupSeq 0 x 1 (k + 1) j + 1 + i =
                hiccupSeq 0 x 1 (k + 1) j₀ + 1 + i₀ := by omega
            exact heq (skipped_block_index_unique hx hk hik hi₀ hj1 hj₀1 hj_mem hj₀_mem hnat)
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
        have hi₀_mem : i₀ ∈ Finset.range k := Finset.mem_range.mpr hi₀
        split_ifs
        rfl
      · refine Finset.sum_eq_zero fun i hi ↦ skippedStartIndicator_of_not_exists ?_
        rintro ⟨j, hj1, hj_mem, hcast⟩
        exact hmem ((mem_missingSet_iff_exists_skipped_block hx hk hm_ge).mpr
          ⟨i, Finset.mem_range.mp hi, j, hj1, hj_mem, by omega⟩)
    have hU_succ : (hiccupMissingCount 0 x 1 (k + 1) (m + 1) : ℤ) =
        hiccupMissingCount 0 x 1 (k + 1) m +
          if m + 1 ∈ hiccupMissingSet 0 x 1 (k + 1) then 1 else 0 := by
      rw [hiccupMissingCount_succ]
      split_ifs <;> push_cast <;> ring
    change (hiccupMissingCount 0 x 1 (k + 1) (m + 1) : ℤ) =
      (x : ℤ) - k - 1 + ∑ i ∈ Finset.range k, extNestedTerm x k (((m + 1 : ℕ) : ℤ) - i)
    linarith

/-- Nested recurrence for the missing-integer counting function $U$ of the $(0, x, 1, k + 1)$-hiccup
sequence: for $x \ge 2$, $k \ge 1$, and $n \ge \max\{2, k, x - 1\}$,
$U(n) = x - k - 1 + \sum_{i = 1}^k U(n - i + 1 - U(n - i))$. -/
theorem intCast_hiccupMissingCount_general_nested {x k n : ℕ} (hx : 2 ≤ x) (hk : 1 ≤ k)
    (hn : max 2 (max k (x - 1)) ≤ n) :
    (hiccupMissingCount 0 x 1 (k + 1) n : ℤ) =
      (x : ℤ) - k - 1 +
        ∑ i ∈ Finset.Icc 1 k,
          (hiccupMissingCount 0 x 1 (k + 1)
            (n - i + 1 - hiccupMissingCount 0 x 1 (k + 1) (n - i)) : ℤ) := by
  have hnk : k ≤ n := le_of_max_le_left (le_of_max_le_right hn)
  have hnx : x - 1 ≤ n := le_of_max_le_right (le_of_max_le_right hn)
  rw [intCast_hiccupMissingCount_eq_sum_range hx hk hnx]
  congr 1
  refine Finset.sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_range] at hj
    rw [Finset.mem_Icc]
    omega
  · intro j₁ _ j₂ _ heq
    omega
  · intro i hi
    rw [Finset.mem_Icc] at hi
    exact ⟨i - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro j hj
    have hjk : j < k := Finset.mem_range.mp hj
    have hpos : ¬ (((n : ℤ) - j) ≤ 0) := by omega
    have htoNat : ((n : ℤ) - j).toNat = n - (j + 1) + 1 := by omega
    have hsub1 : n - (j + 1) + 1 - 1 = n - (j + 1) := by omega
    simp only [extNestedTerm, hpos, ↓reduceIte, htoNat, hsub1]

/-! #### Ruskey–Deugau specialization (`x = k + 1`) -/

/-- For the $(0, k + 1, 1, k + 1)$-hiccup sequence and every $n \le k$, all positive integers up to
$n$ are missing, so $U(n) = n$. -/
theorem hiccupMissingCount_ruskey_deugau_of_le {k n : ℕ} (hn : n ≤ k) :
    hiccupMissingCount 0 (k + 1) 1 (k + 1) n = n :=
  hiccupMissingCount_of_lt (by omega)

/-- Homogeneous natural-number nested recurrence for the missing-integer counting function $U$ of
the $(0, k + 1, 1, k + 1)$-hiccup sequence: for $k \ge 1$ and $n \ge \max\{2, k\}$,
$U(n) = \sum_{i = 1}^k U(n - i + 1 - U(n - i))$, matching the Ruskey–Deugau recurrence for
$a_{0, k}$. -/
theorem hiccupMissingCount_ruskey_deugau_nested {k n : ℕ} (hk : 1 ≤ k) (hn : max 2 k ≤ n) :
    hiccupMissingCount 0 (k + 1) 1 (k + 1) n =
      ∑ i ∈ Finset.Icc 1 k,
        hiccupMissingCount 0 (k + 1) 1 (k + 1)
          (n - i + 1 - hiccupMissingCount 0 (k + 1) 1 (k + 1) (n - i)) := by
  have hcast := intCast_hiccupMissingCount_general_nested (x := k + 1) (k := k) (n := n)
    (Nat.succ_le_succ hk) hk (by omega)
  have hconst : ((k + 1 : ℕ) : ℤ) - k - 1 = 0 := by push_cast; ring
  rw [hconst, zero_add] at hcast
  exact_mod_cast hcast

/-- Linear relation $g(n) = n + k U(n)$ for the $(0, k + 1, 1, k + 1)$-hiccup sequence
($k, n \ge 1$), recovering the Ruskey–Deugau identity $b_k(n) = n + k a_{0, k}(n)$. -/
theorem hiccupSeq_ruskey_deugau_eq {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    hiccupSeq 0 (k + 1) 1 (k + 1) n =
      n + k * hiccupMissingCount 0 (k + 1) 1 (k + 1) n := by
  have hcast := intCast_hiccupSeq_general_transform (x := k + 1) (k := k) (n := n)
    (Nat.succ_le_succ hk) hk hn
  have hrhs : (n : ℤ) + (k + 1 : ℕ) - k - 1 + (k : ℤ) *
      hiccupMissingCount 0 (k + 1) 1 (k + 1) n =
      ((n + k * hiccupMissingCount 0 (k + 1) 1 (k + 1) n : ℕ) : ℤ) := by
    push_cast
    ring
  rw [hrhs] at hcast
  exact_mod_cast hcast

/-- For $k \ge 2$, the missing-integer counting function $U$ of the $(0, k + 1, 1, k + 1)$-hiccup
sequence is uniquely determined on $\mathbb{N}_{\ge 1}$ by the Ruskey–Deugau initial values
$F(n) = n$ ($1 \le n \le k$) and recurrence
$F(n) = \sum_{i = 1}^k F(n - i + 1 - F(n - i))$ ($n > k$). -/
theorem eq_hiccupMissingCount_ruskey_deugau_of_nested_rec {k : ℕ} (hk : 2 ≤ k) {F : ℕ → ℕ}
    (hinit : ∀ n, 1 ≤ n → n ≤ k → F n = n)
    (hrec : ∀ n, k < n → F n = ∑ i ∈ Finset.Icc 1 k, F (n - i + 1 - F (n - i)))
    {n : ℕ} (hn : 1 ≤ n) :
    F n = hiccupMissingCount 0 (k + 1) 1 (k + 1) n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases le_or_gt n k with hnk | hnk
    · rw [hinit n hn hnk, hiccupMissingCount_ruskey_deugau_of_le hnk]
    · rw [hrec n hnk, hiccupMissingCount_ruskey_deugau_nested (by omega) (by omega)]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      obtain ⟨hi1, hik⟩ := Finset.mem_Icc.mp hi
      have hinner : F (n - i) = hiccupMissingCount 0 (k + 1) 1 (k + 1) (n - i) :=
        ih (n - i) (by omega) (by omega)
      obtain ⟨_, harg1, harg2⟩ := hiccupMissingCount_general_arg_bounds (x := k + 1) (k := k)
        (n := n) (by omega) (by omega) hi
      rw [hinner]
      exact ih _ harg2 harg1

/-! ### Subsection 4.2: Postorder Leaf-Labeling Tree Model -/

/-- Set of $1$-indexed postorder labels of leaf vertices in a rooted ordered tree `t`. -/
def postOrderLeafLabels {α : Type*} (t : OrderedTree α) : Set ℕ :=
  {m : ℕ | ∃ (h1 : 1 ≤ m) (h2 : m ≤ t.postOrderNodes.length),
    (t.postOrderNodes[m - 1]'(by omega)).isLeafNode = true}

theorem postOrderLeafLabels_def {α : Type*} (t : OrderedTree α) :
    postOrderLeafLabels t =
      {m : ℕ | ∃ (h1 : 1 ≤ m) (h2 : m ≤ t.postOrderNodes.length),
        (t.postOrderNodes[m - 1]'(by omega)).isLeafNode = true} :=
  rfl

@[simp, grind =]
theorem mem_postOrderLeafLabels_iff {α : Type*} {t : OrderedTree α} {m : ℕ} :
    m ∈ postOrderLeafLabels t ↔
      ∃ (h1 : 1 ≤ m) (h2 : m ≤ t.postOrderNodes.length),
        (t.postOrderNodes[m - 1]'(by omega)).isLeafNode = true :=
  Iff.rfl

/-- Complete ordered $k$-ary tree $K_h$ of height $h$, with $K_0$ a single leaf and $K_{h + 1}$
having $k$ child copies of $K_h$. -/
def completeKaryTree (k : ℕ) : ℕ → OrderedTree Unit
  | 0 => .node () []
  | h + 1 => .node () (List.replicate k (completeKaryTree k h))

@[simp, grind =]
theorem completeKaryTree_zero (k : ℕ) : completeKaryTree k 0 = .node () [] :=
  rfl

@[simp, grind =]
theorem completeKaryTree_succ (k h : ℕ) :
    completeKaryTree k (h + 1) = .node () (List.replicate k (completeKaryTree k h)) :=
  rfl

/-- Initial single-leaf tree $T_{-1}$ for the recursive hiccup tree family. -/
def hiccupTreeInit : OrderedTree Unit :=
  .node () []

theorem hiccupTreeInit_def : hiccupTreeInit = .node () [] :=
  rfl

/-- Recursive hiccup tree $T_h$ ($h \ge 0$) obtained by attaching to a new root, in left-to-right
order, $T_{h - 1}$ followed by $x - 2$ copies of the complete $k$-ary tree $K_h$. -/
def hiccupTree (x k : ℕ) : ℕ → OrderedTree Unit
  | 0 => .node () (hiccupTreeInit :: List.replicate (x - 2) (completeKaryTree k 0))
  | h + 1 => .node () (hiccupTree x k h :: List.replicate (x - 2) (completeKaryTree k (h + 1)))

@[simp, grind =]
theorem hiccupTree_zero (x k : ℕ) :
    hiccupTree x k 0 =
      .node () (hiccupTreeInit :: List.replicate (x - 2) (completeKaryTree k 0)) :=
  rfl

@[simp, grind =]
theorem hiccupTree_succ (x k h : ℕ) :
    hiccupTree x k (h + 1) =
      .node () (hiccupTree x k h :: List.replicate (x - 2) (completeKaryTree k (h + 1))) :=
  rfl

/-- The vertex count of `hiccupTree x k h` grows without bound: $|T_h| \ge h + 2$ for every
$h \in \mathbb{N}$. -/
theorem add_two_le_nodeCount_hiccupTree (x k h : ℕ) :
    h + 2 ≤ (hiccupTree x k h).nodeCount := by
  induction h with
  | zero =>
    simp only [hiccupTree_zero, OrderedTree.nodeCount_node, List.map_cons, List.sum_cons,
      hiccupTreeInit]
    omega
  | succ h ih =>
    simp only [hiccupTree_succ, OrderedTree.nodeCount_node, List.map_cons, List.sum_cons]
    omega

/-- For every target bound $n \in \mathbb{N}$, there exists a height $h$ such that
$|T_h| \ge n$. -/
theorem exists_le_nodeCount_hiccupTree (x k n : ℕ) :
    ∃ h, n ≤ (hiccupTree x k h).nodeCount :=
  ⟨n, (Nat.le_add_right n 2).trans (add_two_le_nodeCount_hiccupTree x k n)⟩

/-- For $x \ge 2$, the root of every hiccup tree $T_h$ has $x - 1$ direct children. -/
theorem length_children_hiccupTree {x : ℕ} (hx : 2 ≤ x) (k h : ℕ) :
    (hiccupTree x k h).children.length = x - 1 := by
  cases h <;>
    simp only [hiccupTree_zero, hiccupTree_succ, OrderedTree.children_node, List.length_cons,
      List.length_replicate] <;>
    omega

/-! #### Postorder Leaf-Word Morphism Machinery -/

/-- Postorder leaf-status word of an ordered tree (`true` for leaf `0`, `false` for internal vertex
`1`). -/
private def postOrderLeafWord {α : Type*} (t : OrderedTree α) : List Bool :=
  t.postOrderNodes.map OrderedTree.isLeafNode

private lemma length_postOrderLeafWord {α : Type*} (t : OrderedTree α) :
    (postOrderLeafWord t).length = t.nodeCount := by
  simp [postOrderLeafWord]

private lemma postOrderLeafWord_node {α : Type*} (l : α) (cs : List (OrderedTree α)) :
    postOrderLeafWord (.node l cs) =
      cs.flatMap postOrderLeafWord ++ [(.node l cs : OrderedTree α).isLeafNode] := by
  rw [postOrderLeafWord, OrderedTree.postOrderNodes_node, List.map_append, List.map_flatMap,
    List.map_singleton]
  rfl

private lemma mem_postOrderLeafLabels_iff_getElem? {α : Type*} {t : OrderedTree α} {m : ℕ} :
    m ∈ postOrderLeafLabels t ↔ 1 ≤ m ∧ (postOrderLeafWord t)[m - 1]? = some true := by
  rw [mem_postOrderLeafLabels_iff]
  constructor
  · rintro ⟨hm1, hm2, hleaf⟩
    refine ⟨hm1, ?_⟩
    have hlt : m - 1 < (postOrderLeafWord t).length := by
      simp only [postOrderLeafWord, List.length_map]
      omega
    rw [List.getElem?_eq_getElem hlt]
    simp [postOrderLeafWord, hleaf]
  · rintro ⟨hm1, hget⟩
    have hlt : m - 1 < (postOrderLeafWord t).length := by
      by_contra! hge
      rw [List.getElem?_eq_none hge] at hget
      cases hget
    rw [List.getElem?_eq_getElem hlt] at hget
    simp only [Option.some.injEq, postOrderLeafWord, List.getElem_map] at hget
    have hlen : (postOrderLeafWord t).length = t.postOrderNodes.length := by
      simp [postOrderLeafWord]
    exact ⟨hm1, by omega, hget⟩

/-- Single-letter morphism $\phi_k$: `true ↦ true^k ++ [false]` (`0 ↦ 0^k 1`),
`false ↦ [false]` (`1 ↦ 1`). -/
private def leafMorphismStep (k : ℕ) : Bool → List Bool
  | true => List.replicate k true ++ [false]
  | false => [false]

/-- Free-monoid extension of $\phi_k$ to `List Bool`. -/
private def leafMorphism (k : ℕ) (w : List Bool) : List Bool :=
  w.flatMap (leafMorphismStep k)

private lemma leafMorphism_append (k : ℕ) (u v : List Bool) :
    leafMorphism k (u ++ v) = leafMorphism k u ++ leafMorphism k v :=
  List.flatMap_append

private lemma leafMorphism_singleton (k : ℕ) (b : Bool) :
    leafMorphism k [b] = leafMorphismStep k b := by
  simp [leafMorphism]

private lemma flatMap_replicate_eq_replicate_flatMap {α β : Type*} (n : ℕ) (a : α)
    (f : α → List β) :
    (List.replicate n a).flatMap f = (List.replicate n (f a)).flatten := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

private lemma flatten_replicate_singleton {α : Type*} (n : ℕ) (a : α) :
    (List.replicate n [a]).flatten = List.replicate n a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, List.singleton_append, ih, ← List.replicate_succ]

private lemma leafMorphism_flatten_replicate (k n : ℕ) (w : List Bool) :
    leafMorphism k (List.replicate n w).flatten =
      (List.replicate n (leafMorphism k w)).flatten := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ, List.flatten_cons, leafMorphism_append, ih]

private lemma postOrderLeafWord_completeKaryTree_zero (k : ℕ) :
    postOrderLeafWord (completeKaryTree k 0) = [true] := by
  simp [postOrderLeafWord]

private lemma postOrderLeafWord_completeKaryTree_succ {k : ℕ} (hk : 1 ≤ k) (h : ℕ) :
    postOrderLeafWord (completeKaryTree k (h + 1)) =
      (List.replicate k (postOrderLeafWord (completeKaryTree k h))).flatten ++ [false] := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [completeKaryTree_succ, postOrderLeafWord_node,
    flatMap_replicate_eq_replicate_flatMap]
  simp [List.replicate_succ]

private lemma leafMorphism_completeKaryTree {k : ℕ} (hk : 1 ≤ k) (h : ℕ) :
    leafMorphism k (postOrderLeafWord (completeKaryTree k h)) =
      postOrderLeafWord (completeKaryTree k (h + 1)) := by
  induction h with
  | zero =>
    rw [postOrderLeafWord_completeKaryTree_zero, leafMorphism_singleton,
      postOrderLeafWord_completeKaryTree_succ hk, postOrderLeafWord_completeKaryTree_zero,
      flatten_replicate_singleton, leafMorphismStep]
  | succ h ih =>
    rw [postOrderLeafWord_completeKaryTree_succ hk h, leafMorphism_append,
      leafMorphism_flatten_replicate, ih, leafMorphism_singleton,
      leafMorphismStep, postOrderLeafWord_completeKaryTree_succ hk (h + 1)]

/-- Block $W_h^{x - 2} 1$ appended when passing from $T_{h - 1}$ to $T_h$. -/
private def hiccupTreeBlock (x k h : ℕ) : List Bool :=
  (List.replicate (x - 2) (postOrderLeafWord (completeKaryTree k h))).flatten ++ [false]

private lemma leafMorphism_hiccupTreeBlock {k : ℕ} (hk : 1 ≤ k) (x h : ℕ) :
    leafMorphism k (hiccupTreeBlock x k h) = hiccupTreeBlock x k (h + 1) := by
  simp only [hiccupTreeBlock, leafMorphism_append, leafMorphism_flatten_replicate,
    leafMorphism_completeKaryTree hk, leafMorphism_singleton, leafMorphismStep]

private lemma postOrderLeafWord_hiccupTree_zero {x : ℕ} (hx : 2 ≤ x) (k : ℕ) :
    postOrderLeafWord (hiccupTree x k 0) = List.replicate (x - 1) true ++ [false] := by
  rw [hiccupTree_zero, postOrderLeafWord_node]
  simp only [List.flatMap_cons, OrderedTree.isLeafNode_cons, hiccupTreeInit,
    flatMap_replicate_eq_replicate_flatMap, postOrderLeafWord_completeKaryTree_zero,
    flatten_replicate_singleton]
  have hinit : postOrderLeafWord (.node () [] : OrderedTree Unit) = [true] := by
    simp [postOrderLeafWord]
  rw [hinit, show x - 1 = 1 + (x - 2) by omega, List.replicate_add]
  simp

private lemma postOrderLeafWord_hiccupTree_succ (x k h : ℕ) :
    postOrderLeafWord (hiccupTree x k (h + 1)) =
      postOrderLeafWord (hiccupTree x k h) ++ hiccupTreeBlock x k (h + 1) := by
  rw [hiccupTree_succ, postOrderLeafWord_node]
  simp only [List.flatMap_cons, OrderedTree.isLeafNode_cons,
    flatMap_replicate_eq_replicate_flatMap, hiccupTreeBlock, List.append_assoc]

private lemma isPrefix_postOrderLeafWord_hiccupTree {x k h₁ h₂ : ℕ} (hh : h₁ ≤ h₂) :
    postOrderLeafWord (hiccupTree x k h₁) <+: postOrderLeafWord (hiccupTree x k h₂) := by
  obtain ⟨d, rfl⟩ : ∃ d, h₂ = h₁ + d := ⟨h₂ - h₁, by omega⟩
  induction d with
  | zero => exact List.prefix_refl _
  | succ d ih =>
    exact (ih (by omega)).trans ⟨hiccupTreeBlock x k (h₁ + d + 1),
      (postOrderLeafWord_hiccupTree_succ x k (h₁ + d)).symm⟩

/-- Concatenation $\prod_{j = 1}^{h} (W_j^{x - 2} 1)$ of blocks after $T_0$. -/
private def hiccupTreeTail (x k : ℕ) : ℕ → List Bool
  | 0 => []
  | h + 1 => hiccupTreeTail x k h ++ hiccupTreeBlock x k (h + 1)

private lemma postOrderLeafWord_hiccupTree_eq_tail {x : ℕ} (hx : 2 ≤ x) (k h : ℕ) :
    postOrderLeafWord (hiccupTree x k h) =
      (List.replicate (x - 1) true ++ [false]) ++ hiccupTreeTail x k h := by
  induction h with
  | zero => rw [postOrderLeafWord_hiccupTree_zero hx, hiccupTreeTail, List.append_nil]
  | succ h ih =>
    rw [postOrderLeafWord_hiccupTree_succ, ih, hiccupTreeTail, List.append_assoc]

private lemma leafMorphism_postOrderLeafWord_hiccupTree {x k : ℕ} (hx : 2 ≤ x) (hk : 1 ≤ k)
    (h : ℕ) :
    leafMorphism k (postOrderLeafWord (hiccupTree x k h)) =
      (List.replicate k true ++ [false]) ++ hiccupTreeTail x k (h + 1) := by
  induction h with
  | zero =>
    have hw0 : postOrderLeafWord (hiccupTree x k 0) = true :: hiccupTreeBlock x k 0 := by
      rw [postOrderLeafWord_hiccupTree_zero hx]
      simp only [hiccupTreeBlock, postOrderLeafWord_completeKaryTree_zero,
        flatten_replicate_singleton]
      rw [show x - 1 = 1 + (x - 2) by omega, List.replicate_add]
      simp
    rw [hw0, show (true :: hiccupTreeBlock x k 0) = [true] ++ hiccupTreeBlock x k 0 from rfl,
      leafMorphism_append, leafMorphism_singleton, leafMorphismStep,
      leafMorphism_hiccupTreeBlock hk]
    simp [hiccupTreeTail]
  | succ h ih =>
    rw [postOrderLeafWord_hiccupTree_succ, leafMorphism_append, ih,
      leafMorphism_hiccupTreeBlock hk]
    simp only [hiccupTreeTail, List.append_assoc]

/-- Fundamental self-similarity of the finite postorder leaf words:
`word(T_{h + 1}) = (true^{x - 1} ++ [false]) ++ Φ_k(word(T_h).drop 1)`. -/
private lemma postOrderLeafWord_hiccupTree_succ_eq_morphism_drop {x k : ℕ} (hx : 2 ≤ x)
    (hk : 1 ≤ k) (h : ℕ) :
    postOrderLeafWord (hiccupTree x k (h + 1)) =
      (List.replicate (x - 1) true ++ [false]) ++
        leafMorphism k ((postOrderLeafWord (hiccupTree x k h)).drop 1) := by
  have hcons : postOrderLeafWord (hiccupTree x k h) =
      true :: (postOrderLeafWord (hiccupTree x k h)).drop 1 := by
    have heq := postOrderLeafWord_hiccupTree_eq_tail hx k h
    obtain ⟨m, hm⟩ : ∃ m, x - 1 = m + 1 := ⟨x - 2, by omega⟩
    rw [hm, List.replicate_succ] at heq
    simp only [List.cons_append] at heq
    rw [heq]
    rfl
  have hmorph := leafMorphism_postOrderLeafWord_hiccupTree hx hk h
  rw [hcons,
    show (true :: (postOrderLeafWord (hiccupTree x k h)).drop 1) =
      [true] ++ (postOrderLeafWord (hiccupTree x k h)).drop 1 from rfl,
    leafMorphism_append, leafMorphism_singleton, leafMorphismStep] at hmorph
  have htail : leafMorphism k ((postOrderLeafWord (hiccupTree x k h)).drop 1) =
      hiccupTreeTail x k (h + 1) := List.append_cancel_left hmorph
  rw [htail, postOrderLeafWord_hiccupTree_eq_tail hx k (h + 1)]

/-- Canonical `0`-indexed bit of the stabilized infinite postorder word of `hiccupTree x k`. -/
private def hiccupTreeBit (x k i : ℕ) : Bool :=
  (postOrderLeafWord (hiccupTree x k i))[i]'(by
    rw [length_postOrderLeafWord]
    have := add_two_le_nodeCount_hiccupTree x k i
    omega)

private lemma getElem?_postOrderLeafWord_hiccupTree {x k h i : ℕ}
    (hi : i < (postOrderLeafWord (hiccupTree x k h)).length) :
    (postOrderLeafWord (hiccupTree x k h))[i]? = some (hiccupTreeBit x k i) := by
  have hi_len : i < (postOrderLeafWord (hiccupTree x k i)).length := by
    rw [length_postOrderLeafWord]
    have := add_two_le_nodeCount_hiccupTree x k i
    omega
  have hpref_h := isPrefix_postOrderLeafWord_hiccupTree (x := x) (k := k) (Nat.le_max_left h i)
  have hpref_i := isPrefix_postOrderLeafWord_hiccupTree (x := x) (k := k) (Nat.le_max_right h i)
  rcases hpref_h with ⟨uh, huh⟩
  rcases hpref_i with ⟨ui, hui⟩
  have hmax_eq :
      (postOrderLeafWord (hiccupTree x k (max h i)))[i]? =
        (postOrderLeafWord (hiccupTree x k h))[i]? := by
    rw [← huh, List.getElem?_append_left hi]
  have hmax_eq' :
      (postOrderLeafWord (hiccupTree x k (max h i)))[i]? =
        (postOrderLeafWord (hiccupTree x k i))[i]? := by
    rw [← hui, List.getElem?_append_left hi_len]
  rw [← hmax_eq, hmax_eq', List.getElem?_eq_getElem hi_len]
  rfl

/-- Morphism-generated prefix of length $g(r)$ matching the first $r$ steps of the hiccup rule. -/
private def hiccupPrefixWord (x k : ℕ) : ℕ → List Bool
  | 0 => []
  | 1 => List.replicate (x - 1) true ++ [false]
  | d + 2 => hiccupPrefixWord x k (d + 1) ++ leafMorphismStep k (hiccupTreeBit x k (d + 1))

private lemma hiccupPrefixWord_succ_succ (x k d : ℕ) :
    hiccupPrefixWord x k (d + 2) =
      hiccupPrefixWord x k (d + 1) ++ leafMorphismStep k (hiccupTreeBit x k (d + 1)) :=
  rfl

private lemma hiccupPrefixWord_eq_morphism_range' (x k d : ℕ) :
    hiccupPrefixWord x k (d + 1) =
      (List.replicate (x - 1) true ++ [false]) ++
        leafMorphism k ((List.range' 1 d).map (hiccupTreeBit x k)) := by
  induction d with
  | zero => simp [hiccupPrefixWord, leafMorphism]
  | succ d ih =>
    rw [show d + 1 + 1 = d + 2 from rfl, hiccupPrefixWord_succ_succ, ih, List.range'_1_concat,
      List.map_append, List.map_singleton, leafMorphism_append, leafMorphism_singleton,
      Nat.add_comm 1 d, List.append_assoc]

private lemma isPrefix_flatMap {α β : Type*} {u v : List α} (h : u <+: v) (f : α → List β) :
    u.flatMap f <+: v.flatMap f := by
  rcases h with ⟨w, rfl⟩
  exact ⟨w.flatMap f, List.flatMap_append.symm⟩

private lemma map_hiccupTreeBit_isPrefix_drop (x k d : ℕ) :
    (List.range' 1 d).map (hiccupTreeBit x k) <+:
      (postOrderLeafWord (hiccupTree x k d)).drop 1 := by
  have hw_len : d + 2 ≤ (postOrderLeafWord (hiccupTree x k d)).length := by
    rw [length_postOrderLeafWord]
    exact add_two_le_nodeCount_hiccupTree x k d
  have htake : ((postOrderLeafWord (hiccupTree x k d)).drop 1).take d =
      (List.range' 1 d).map (hiccupTreeBit x k) := by
    apply List.ext_getElem?
    intro j
    rcases lt_or_ge j d with hjd | hjd
    · have hj1 : 1 + j < (postOrderLeafWord (hiccupTree x k d)).length := by omega
      have hjr : j < (List.range' 1 d).length := by simp [hjd]
      rw [List.getElem?_take_of_lt hjd, List.getElem?_drop,
        getElem?_postOrderLeafWord_hiccupTree hj1, List.getElem?_map,
        List.getElem?_eq_getElem hjr, List.getElem_range']
      simp
    · have hlen1 : (((postOrderLeafWord (hiccupTree x k d)).drop 1).take d).length ≤ j :=
        (List.length_take_le _ _).trans hjd
      have hlen2 : ((List.range' 1 d).map (hiccupTreeBit x k)).length ≤ j := by
        simp only [List.length_map, List.length_range']
        exact hjd
      rw [List.getElem?_eq_none hlen1, List.getElem?_eq_none hlen2]
  rw [← htake]
  exact List.take_prefix d ((postOrderLeafWord (hiccupTree x k d)).drop 1)

private lemma hiccupPrefixWord_isPrefix {x k : ℕ} (hx : 2 ≤ x) (hk : 1 ≤ k) (d : ℕ) :
    hiccupPrefixWord x k (d + 1) <+: postOrderLeafWord (hiccupTree x k (d + 1)) := by
  rw [hiccupPrefixWord_eq_morphism_range', postOrderLeafWord_hiccupTree_succ_eq_morphism_drop hx hk]
  exact List.prefix_append_right_inj _ |>.mpr
    (isPrefix_flatMap (map_hiccupTreeBit_isPrefix_drop x k d) _)

private lemma getElem?_hiccupPrefixWord_eq_bit {x k d i : ℕ} (hx : 2 ≤ x) (hk : 1 ≤ k)
    (hi : i < (hiccupPrefixWord x k (d + 1)).length) :
    (hiccupPrefixWord x k (d + 1))[i]? = some (hiccupTreeBit x k i) := by
  obtain ⟨u, hu⟩ := hiccupPrefixWord_isPrefix hx hk d
  have hi' : i < (postOrderLeafWord (hiccupTree x k (d + 1))).length := by
    rw [← hu, List.length_append]
    omega
  rw [← getElem?_postOrderLeafWord_hiccupTree hi', ← hu, List.getElem?_append_left hi]

private lemma hiccupPrefixWord_spec {x k : ℕ} (hx : 2 ≤ x) (hk : 1 ≤ k) (d : ℕ) :
    (hiccupPrefixWord x k (d + 1)).length = hiccupSeq 0 x 1 (k + 1) (d + 1) ∧
      ∀ m, 1 ≤ m → m ≤ hiccupSeq 0 x 1 (k + 1) (d + 1) →
        ((hiccupPrefixWord x k (d + 1))[m - 1]? = some false ↔
          ∃ j ∈ Set.Icc 1 (d + 1), hiccupSeq 0 x 1 (k + 1) j = m) := by
  induction d with
  | zero =>
    simp only [Nat.zero_add, hiccupPrefixWord, List.length_append, List.length_replicate,
      List.length_singleton, hiccupSeq_one]
    refine ⟨by omega, fun m hm1 hmx ↦ ?_⟩
    rcases lt_or_eq_of_le hmx with hlt | hm_eq
    · have hget : (List.replicate (x - 1) true ++ [false])[m - 1]? = some true := by
        rw [List.getElem?_append_left (by rw [List.length_replicate]; omega),
          List.getElem?_replicate_of_lt (by omega)]
      rw [hget]
      simp only [Option.some.injEq, Bool.true_eq_false, false_iff]
      rintro ⟨j, ⟨hj1, hj2⟩, heq⟩
      have hj_eq : j = 1 := by omega
      subst hj_eq
      rw [hiccupSeq_one] at heq
      omega
    · rw [hm_eq]
      have hget : (List.replicate (x - 1) true ++ [false])[x - 1]? = some false := by
        rw [List.getElem?_append_right (by simp), List.length_replicate, Nat.sub_self]
        rfl
      rw [hget]
      exact ⟨fun _ ↦ ⟨1, ⟨le_rfl, le_rfl⟩, hiccupSeq_one 0 x 1 (k + 1)⟩, fun _ ↦ rfl⟩
  | succ d ih =>
    obtain ⟨hlen, hmem_iff⟩ := ih
    set G := hiccupSeq 0 x 1 (k + 1) (d + 1)
    have hG_ge : d + 2 ≤ G := by
      have hle := le_hiccupSeq (j := 0) (x := x) (y := 1) (z := k + 1) (n := d + 1) (by omega)
      rw [show min 1 (k + 1) = 1 by omega, mul_one] at hle
      omega
    have hbit_get :
        (hiccupPrefixWord x k (d + 1))[d + 1]? = some (hiccupTreeBit x k (d + 1)) :=
      getElem?_hiccupPrefixWord_eq_bit hx hk (by omega)
    have hhit_iff : hiccupTreeBit x k (d + 1) = false ↔ IsHiccupHit 0 x 1 (k + 1) (d + 2) := by
      have hspec := hmem_iff (d + 2) (by omega) hG_ge
      rw [show d + 2 - 1 = d + 1 by omega, hbit_get, Option.some.injEq] at hspec
      rw [hspec, isHiccupHit_iff]
      simp only [show d + 2 - 1 = d + 1 by omega]
      exact ⟨fun ⟨j, hj, heq⟩ ↦ ⟨by omega, j, hj, by omega⟩,
        fun ⟨_, j, hj, heq⟩ ↦ ⟨j, hj, by omega⟩⟩
    rw [show d + 1 + 1 = d + 2 from rfl, hiccupPrefixWord_succ_succ]
    cases hbit : hiccupTreeBit x k (d + 1)
    · have hhit : IsHiccupHit 0 x 1 (k + 1) (d + 2) := hhit_iff.mp hbit
      have hstep : hiccupSeq 0 x 1 (k + 1) (d + 2) = G + 1 := by
        simpa [G] using hiccupSeq_eq_add_of_isHiccupHit hhit
      rw [leafMorphismStep, hstep]
      refine ⟨by simp [hlen], fun m hm1 hm_hi ↦ ?_⟩
      rcases le_or_gt m G with hmG | hmG
      · rw [List.getElem?_append_left (by omega), hmem_iff m hm1 hmG]
        constructor
        · rintro ⟨j, ⟨hj1, hj2⟩, rfl⟩
          exact ⟨j, ⟨hj1, by omega⟩, rfl⟩
        · rintro ⟨j, ⟨hj1, hj2⟩, rfl⟩
          rcases eq_or_lt_of_le hj2 with rfl | hlt
          · omega
          · exact ⟨j, ⟨hj1, by omega⟩, rfl⟩
      · have hm_eq : m = G + 1 := by omega
        subst hm_eq
        rw [Nat.add_sub_cancel, List.getElem?_append_right (by omega), hlen, Nat.sub_self]
        exact ⟨fun _ ↦ ⟨d + 2, ⟨by omega, le_rfl⟩, hstep⟩, fun _ ↦ rfl⟩
    · have hnot_hit : ¬ IsHiccupHit 0 x 1 (k + 1) (d + 2) := fun h ↦
        Bool.noConfusion (hhit_iff.mpr h ▸ hbit)
      have hmiss : IsHiccupMiss 0 x 1 (k + 1) (d + 2) :=
        (isHiccupMiss_iff_not_isHiccupHit (by omega)).mpr hnot_hit
      have hstep : hiccupSeq 0 x 1 (k + 1) (d + 2) = G + (k + 1) := by
        simpa [G] using hiccupSeq_eq_add_of_isHiccupMiss hmiss
      rw [leafMorphismStep, hstep]
      refine ⟨by simp [hlen], fun m hm1 hm_hi ↦ ?_⟩
      rcases le_or_gt m G with hmG | hmG
      · rw [List.getElem?_append_left (by omega), hmem_iff m hm1 hmG]
        constructor
        · rintro ⟨j, ⟨hj1, hj2⟩, rfl⟩
          exact ⟨j, ⟨hj1, by omega⟩, rfl⟩
        · rintro ⟨j, ⟨hj1, hj2⟩, rfl⟩
          rcases eq_or_lt_of_le hj2 with rfl | hlt
          · omega
          · exact ⟨j, ⟨hj1, by omega⟩, rfl⟩
      · rcases lt_or_eq_of_le hm_hi with hm_lt | hm_eq
        · rw [List.getElem?_append_right (by omega), hlen,
            List.getElem?_append_left (by rw [List.length_replicate]; omega),
            List.getElem?_replicate_of_lt (by omega)]
          simp only [Option.some.injEq, Bool.true_eq_false, false_iff]
          rintro ⟨j, ⟨hj1, hj2⟩, rfl⟩
          rcases eq_or_lt_of_le hj2 with rfl | hlt
          · rw [hstep] at hm_lt
            omega
          · have hmono := (strictMonoOn_hiccupSeq (j := 0) (x := x) le_rfl
              (by omega : 1 ≤ k + 1)).monotoneOn hj1 (show 1 ≤ d + 1 by omega)
              (by omega : j ≤ d + 1)
            change hiccupSeq 0 x 1 (k + 1) j ≤ G at hmono
            omega
        · subst hm_eq
          have hidx : G + (k + 1) - 1 = G + k := by omega
          rw [hidx, List.getElem?_append_right (by omega), hlen,
            show G + k - G = k by omega, List.getElem?_append_right (by simp),
            List.length_replicate, Nat.sub_self]
          exact ⟨fun _ ↦ ⟨d + 2, ⟨by omega, le_rfl⟩, hstep⟩, fun _ ↦ rfl⟩

/-- For $x \ge 2$, $k \ge 1$, $n \ge 1$, and any height $h$ with $|T_h| \ge n$, the $1$-indexed
postorder leaf labels of $T_h = \mathrm{hiccupTree}\ x\ k\ h$ at most $n$ are precisely the
positive integers at most $n$ missing from the $(0, x, 1, k + 1)$-hiccup sequence. -/
theorem postOrderLeafLabels_hiccupTree_inter_Iic {x k n h : ℕ} (hx : 2 ≤ x) (hk : 1 ≤ k)
    (hn : 1 ≤ n) (hh : n ≤ (hiccupTree x k h).nodeCount) :
    {m ∈ postOrderLeafLabels (hiccupTree x k h) | m ≤ n} =
      {m ∈ hiccupMissingSet 0 x 1 (k + 1) | m ≤ n} := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  clear hn
  obtain ⟨hlen_pref, hmem_pref⟩ := hiccupPrefixWord_spec hx hk d
  have hG_ge : d + 2 ≤ hiccupSeq 0 x 1 (k + 1) (d + 1) := by
    have hle := le_hiccupSeq (j := 0) (x := x) (y := 1) (z := k + 1) (n := d + 1) (by omega)
    rw [show min 1 (k + 1) = 1 by omega, mul_one] at hle
    omega
  ext m
  simp only [Set.mem_ofPred_eq, mem_postOrderLeafLabels_iff_getElem?, mem_hiccupMissingSet_iff]
  constructor
  · rintro ⟨⟨hm1, hget⟩, hmn⟩
    refine ⟨⟨hm1, ?_⟩, hmn⟩
    have hm_tree : m - 1 < (postOrderLeafWord (hiccupTree x k h)).length := by
      rw [length_postOrderLeafWord]
      omega
    have hm_pref : m - 1 < (hiccupPrefixWord x k (d + 1)).length := by omega
    rw [getElem?_postOrderLeafWord_hiccupTree hm_tree, Option.some.injEq] at hget
    rw [mem_hiccupRange_iff]
    rintro ⟨j, hj1, rfl⟩
    set M := hiccupSeq 0 x 1 (k + 1) j
    have hj_le : j ≤ d + 1 := by
      by_contra! hgt
      have hlt := strictMonoOn_hiccupSeq (j := 0) (x := x) le_rfl (by omega : 1 ≤ k + 1)
        (show 1 ≤ d + 1 by omega) hj1 hgt
      omega
    have hfalse : (hiccupPrefixWord x k (d + 1))[M - 1]? = some false :=
      (hmem_pref M hm1 (by omega)).mpr ⟨j, ⟨hj1, hj_le⟩, rfl⟩
    rw [getElem?_hiccupPrefixWord_eq_bit hx hk hm_pref, hget] at hfalse
    cases hfalse
  · rintro ⟨⟨hm1, hnot_range⟩, hmn⟩
    refine ⟨⟨hm1, ?_⟩, hmn⟩
    have hm_tree : m - 1 < (postOrderLeafWord (hiccupTree x k h)).length := by
      rw [length_postOrderLeafWord]
      omega
    have hm_pref : m - 1 < (hiccupPrefixWord x k (d + 1)).length := by omega
    rw [getElem?_postOrderLeafWord_hiccupTree hm_tree, Option.some.injEq]
    cases hbit : hiccupTreeBit x k (m - 1)
    · exfalso
      have hfalse : (hiccupPrefixWord x k (d + 1))[m - 1]? = some false := by
        rw [getElem?_hiccupPrefixWord_eq_bit hx hk hm_pref, hbit]
      obtain ⟨j, ⟨hj1, _⟩, rfl⟩ := (hmem_pref m hm1 (by omega)).mp hfalse
      exact hnot_range (hiccupSeq_mem_hiccupRange hj1)
    · rfl

/-- For $x \ge 2$, $k \ge 1$, $n \ge 1$, and any height $h$ with $|T_h| \ge n$, the number of
$1$-indexed postorder leaf labels of $T_h$ at most $n$ equals $U(n) =
\mathrm{hiccupMissingCount}\ 0\ x\ 1\ (k + 1)\ n$, independently of $h$. -/
theorem ncard_postOrderLeafLabels_hiccupTree_le {x k n h : ℕ} (hx : 2 ≤ x) (hk : 1 ≤ k)
    (hn : 1 ≤ n) (hh : n ≤ (hiccupTree x k h).nodeCount) :
    {m ∈ postOrderLeafLabels (hiccupTree x k h) | m ≤ n}.ncard =
      hiccupMissingCount 0 x 1 (k + 1) n := by
  rw [postOrderLeafLabels_hiccupTree_inter_Iic hx hk hn hh, ← Nat.card_coe_set_eq,
    ← hiccupMissingCount_eq_natCard]

end HiccupSequence
