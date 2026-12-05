module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Kazemi, Mert Ozates, "Exact Joint
   MAP Decoding for Unknown Load and Message Counts in Orthogonal Unsourced Random Access",
   arXiv:2610.20389 (v1), https://arxiv.org/abs/2610.20389v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Data.List.Basic
public import Mathlib.Data.Nat.Log

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Verified Functional Braun Min-Heap with Linear-Time Initialization and Logarithmic Sift-Down

This module provides a verified functional Braun min-heap in `namespace Papers.arxiv_2610_20389`
under standard Lean axioms to formalize the min-heap data structure, exact correctness, and
`O(M + K_{\max} \log M)` comparison complexity of Algorithm 1 in Section III of Mohammad Kazemi
and Mert Ozates, *Exact Joint MAP Decoding for Unknown Load and Message Counts in Orthogonal
Unsourced Random Access*, `arXiv:2610.20389v1`.

## Mathematical overview

A Braun binary tree `BraunHeap α` satisfies:
1. **Heap order (`BraunHeap.IsMinHeap`)**: every node's key is at most the key of every element in
   its left and right subtrees (`BraunHeap.IsMinHeap.root_le`).
2. **Braun balance (`BraunHeap.IsBraun`)**: at every node `node x l r`,
   `r.size ≤ l.size ≤ r.size + 1`, so recursion along either child halves the subtree size and
   `replaceRoot` (pop minimum and insert updated key in one pass) performs at most
   `2 * Nat.log 2 t.size` comparisons while preserving size, Braun balance, min-heap order, and
   element multiplicities (`countP`).
3. **Bottom-up linear-time construction (`buildBraunHeap`)**: recursive even/odd split (`evensOdds`)
   followed by `siftDown` constructs an exact Braun min-heap on `M = xs.length` items in at most
   `4 * M` key comparisons (`buildBraunHeapCmp_le`), establishing `O(M)` initialization and
   `O(K_{\max} \log M)` total pop/replace cost.

## Main declarations

* `Papers.arxiv_2610_20389.BraunHeap`: binary tree carrier for min-heap entries.
* `Papers.arxiv_2610_20389.BraunHeap.IsBraun`,
  `Papers.arxiv_2610_20389.BraunHeap.IsMinHeap`: Braun size-balance and min-heap invariants.
* `Papers.arxiv_2610_20389.siftDown`, `Papers.arxiv_2610_20389.siftDownCmp`,
  `Papers.arxiv_2610_20389.replaceRoot`, `Papers.arxiv_2610_20389.replaceRootCmp`:
  logarithmic sift-down and root replacement with exact comparison-count bounds.
* `Papers.arxiv_2610_20389.evensOdds`, `Papers.arxiv_2610_20389.buildBraunHeap`,
  `Papers.arxiv_2610_20389.buildBraunHeapCmp`, `Papers.arxiv_2610_20389.buildBraunHeapCmp_le`:
  linear-time bottom-up Braun heap construction (`≤ 4 * xs.length` comparisons).

## Source correspondence

* `main.tex` lines 85–103: Section III min-heap implementation and
  `O(M + K_{\max} \log M)` time and `O(M + K_{\max})` memory complexity of Algorithm 1.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_20389

/-- Binary tree carrier for functional Braun min-heaps. -/
inductive BraunHeap (α : Type*) : Type _
  | nil : BraunHeap α
  | node : α → BraunHeap α → BraunHeap α → BraunHeap α
  deriving DecidableEq, Repr

namespace BraunHeap

variable {α : Type*}

/-- Number of elements stored in a `BraunHeap`. -/
def size : BraunHeap α → ℕ
  | nil => 0
  | node _ l r => 1 + l.size + r.size

@[simp] theorem size_nil : (nil : BraunHeap α).size = 0 := by rfl
@[simp] theorem size_node (x : α) (l r : BraunHeap α) :
    (node x l r).size = 1 + l.size + r.size := by rfl

/-- Membership predicate on a `BraunHeap`. -/
def Mem (a : α) : BraunHeap α → Prop
  | nil => False
  | node x l r => a = x ∨ l.Mem a ∨ r.Mem a

@[simp] theorem not_mem_nil (a : α) : ¬ (nil : BraunHeap α).Mem a := id
@[simp] theorem mem_node_iff {a x : α} {l r : BraunHeap α} :
    (node x l r).Mem a ↔ a = x ∨ l.Mem a ∨ r.Mem a := by rfl

/-- Boolean predicate count across all nodes of a `BraunHeap`, tracking exact element
multiplicities. -/
def countP (p : α → Bool) : BraunHeap α → ℕ
  | nil => 0
  | node x l r => (if p x then 1 else 0) + l.countP p + r.countP p

@[simp] theorem countP_nil (p : α → Bool) : (nil : BraunHeap α).countP p = 0 := by rfl
@[simp] theorem countP_node (p : α → Bool) (x : α) (l r : BraunHeap α) :
    (node x l r).countP p = (if p x then 1 else 0) + l.countP p + r.countP p := by rfl

theorem mem_iff_countP_pos [DecidableEq α] {a : α} {t : BraunHeap α} :
    t.Mem a ↔ 0 < t.countP (fun x ↦ decide (x = a)) := by
  induction t with
  | nil => simp
  | node x l r ihl ihr =>
    simp only [mem_node_iff, countP_node, decide_eq_true_eq]
    by_cases hax : a = x
    · subst hax
      simp only [↓reduceIte, true_or, true_iff]
      omega
    · have hxa : x ≠ a := Ne.symm hax
      simp only [hax, hxa, ↓reduceIte, false_or, zero_add, ihl, ihr]
      omega

theorem exists_mem_of_countP_pos {p : α → Bool} {t : BraunHeap α} (h : 0 < t.countP p) :
    ∃ x : α, t.Mem x ∧ p x = true := by
  induction t with
  | nil => simp at h
  | node x l r ihl ihr =>
    simp only [countP_node] at h
    by_cases hpx : p x = true
    · exact ⟨x, Or.inl rfl, hpx⟩
    · simp only [hpx, Bool.false_eq_true, ↓reduceIte, zero_add] at h
      by_cases hl : 0 < l.countP p
      · rcases ihl hl with ⟨y, hym, hyp⟩
        exact ⟨y, Or.inr (Or.inl hym), hyp⟩
      · have hr : 0 < r.countP p := by omega
        rcases ihr hr with ⟨y, hym, hyp⟩
        exact ⟨y, Or.inr (Or.inr hym), hyp⟩

theorem countP_eq_zero_iff_forall_mem {p : α → Bool} {t : BraunHeap α} :
    t.countP p = 0 ↔ ∀ x : α, t.Mem x → p x = false := by
  induction t with
  | nil => simp
  | node x l r ihl ihr =>
    simp only [countP_node, mem_node_iff, or_imp, forall_and, forall_eq]
    constructor
    · intro h
      have h1 : (if p x then 1 else 0) = 0 := by omega
      have h2 : l.countP p = 0 := by omega
      have h3 : r.countP p = 0 := by omega
      refine ⟨?_, ihl.mp h2, ihr.mp h3⟩
      cases hpx : p x <;> simp_all
    · rintro ⟨hx, hl, hr⟩
      rw [ihl.mpr hl, ihr.mpr hr, hx]
      simp

/-- Braun balance invariant: at every node, `r.size ≤ l.size ≤ r.size + 1`. -/
def IsBraun : BraunHeap α → Prop
  | nil => True
  | node _ l r => r.size ≤ l.size ∧ l.size ≤ r.size + 1 ∧ l.IsBraun ∧ r.IsBraun

@[simp] theorem isBraun_nil : (nil : BraunHeap α).IsBraun := trivial
@[simp] theorem isBraun_node_iff {x : α} {l r : BraunHeap α} :
    (node x l r).IsBraun ↔ r.size ≤ l.size ∧ l.size ≤ r.size + 1 ∧ l.IsBraun ∧ r.IsBraun := by
  rfl

/-- Min-heap order invariant with respect to a key function `key : α → K`: every node's key is at
most the key of every element in its left and right subtrees, recursively. -/
def IsMinHeap {K : Type*} [LE K] (key : α → K) : BraunHeap α → Prop
  | nil => True
  | node x l r =>
    (∀ y, l.Mem y → key x ≤ key y) ∧
    (∀ y, r.Mem y → key x ≤ key y) ∧
    l.IsMinHeap key ∧ r.IsMinHeap key

@[simp] theorem isMinHeap_nil {K : Type*} [LE K] (key : α → K) :
    (nil : BraunHeap α).IsMinHeap key := trivial

@[simp] theorem isMinHeap_node_iff {K : Type*} [LE K] {key : α → K} {x : α} {l r : BraunHeap α} :
    (node x l r).IsMinHeap key ↔
      (∀ y, l.Mem y → key x ≤ key y) ∧
      (∀ y, r.Mem y → key x ≤ key y) ∧
      l.IsMinHeap key ∧ r.IsMinHeap key := by
  rfl

/-- Root key optimality: in any `IsMinHeap`, the root key is less than or equal to the key of every
element in the heap. -/
theorem IsMinHeap.root_le {K : Type*} [Preorder K] {key : α → K} {x : α} {l r : BraunHeap α}
    (h : (node x l r).IsMinHeap key) {y : α} (hy : (node x l r).Mem y) :
    key x ≤ key y := by
  rcases hy with rfl | hyl | hyr
  · exact le_rfl
  · exact h.1 y hyl
  · exact h.2.1 y hyr

/-- Peek at the minimum element stored at the root of a `BraunHeap`. -/
def peek? : BraunHeap α → Option α
  | nil => none
  | node x _ _ => some x

@[simp] theorem peek?_nil : (nil : BraunHeap α).peek? = none := by rfl
@[simp] theorem peek?_node (x : α) (l r : BraunHeap α) :
    (node x l r).peek? = some x := by rfl

theorem IsMinHeap.peek?_le {K : Type*} [Preorder K] {key : α → K} {t : BraunHeap α}
    (h : t.IsMinHeap key) {x y : α} (hpeek : t.peek? = some x) (hy : t.Mem y) :
    key x ≤ key y := by
  cases t with
  | nil => simp at hpeek
  | node z l r =>
    simp only [peek?_node, Option.some.injEq] at hpeek
    subst hpeek
    exact h.root_le hy

end BraunHeap

/-! ### 1. Sift-down, root replacement, and logarithmic comparison bound -/

section SiftDown

variable {α K : Type*} [LinearOrder K]

/-- Sift an element `x` down into two child heaps `l` and `r`, restoring `BraunHeap.IsMinHeap`. -/
def siftDown (key : α → K) (x : α) (l r : BraunHeap α) : BraunHeap α :=
  match l, r with
  | .nil, r => .node x .nil r
  | .node lx ll lr, .nil =>
    if key x ≤ key lx then .node x (.node lx ll lr) .nil
    else .node lx (siftDown key x ll lr) .nil
  | .node lx ll lr, .node rx rl rr =>
    if key lx ≤ key rx then
      if key x ≤ key lx then .node x (.node lx ll lr) (.node rx rl rr)
      else .node lx (siftDown key x ll lr) (.node rx rl rr)
    else
      if key x ≤ key rx then .node x (.node lx ll lr) (.node rx rl rr)
      else .node rx (.node lx ll lr) (siftDown key x rl rr)
termination_by l.size + r.size
decreasing_by
  all_goals
    simp_wf
    first
    | done
    | omega

/-- Exact number of key comparisons performed by `siftDown key x l r`. -/
def siftDownCmp (key : α → K) (x : α) (l r : BraunHeap α) : ℕ :=
  match l, r with
  | .nil, _ => 0
  | .node lx ll lr, .nil =>
    if key x ≤ key lx then 1 else 1 + siftDownCmp key x ll lr
  | .node lx ll lr, .node rx rl rr =>
    if key lx ≤ key rx then
      if key x ≤ key lx then 2 else 2 + siftDownCmp key x ll lr
    else
      if key x ≤ key rx then 2 else 2 + siftDownCmp key x rl rr
termination_by l.size + r.size
decreasing_by
  all_goals
    simp_wf
    first
    | done
    | omega

/-- `siftDown` preserves total node count `1 + l.size + r.size`. -/
@[simp]
theorem size_siftDown (key : α → K) (x : α) (l r : BraunHeap α) :
    (siftDown key x l r).size = 1 + l.size + r.size := by
  fun_induction siftDown key x l r with
  | case1 r => simp
  | case2 lx ll lr hx => simp
  | case3 lx ll lr hx ih => simp [ih]
  | case4 lx ll lr rx rl rr hlr hx => simp
  | case5 lx ll lr rx rl rr hlr hx ih => simp [ih]
  | case6 lx ll lr rx rl rr hlr hx => simp
  | case7 lx ll lr rx rl rr hlr hx ih => simp [ih]

/-- `siftDown` preserves exact `countP` multiplicities of all elements. -/
@[simp]
theorem countP_siftDown (key : α → K) (p : α → Bool) (x : α) (l r : BraunHeap α) :
    (siftDown key x l r).countP p = (if p x then 1 else 0) + l.countP p + r.countP p := by
  fun_induction siftDown key x l r with
  | case1 r => simp
  | case2 lx ll lr hx => simp
  | case3 lx ll lr hx ih => simp [ih]; omega
  | case4 lx ll lr rx rl rr hlr hx => simp
  | case5 lx ll lr rx rl rr hlr hx ih => simp [ih]; omega
  | case6 lx ll lr rx rl rr hlr hx => simp
  | case7 lx ll lr rx rl rr hlr hx ih => simp [ih]; omega

/-- Membership characterization for `siftDown`: `y` belongs to `siftDown key x l r` iff `y = x` or
`y` belongs to `l` or `r`. -/
@[simp]
theorem mem_siftDown_iff (key : α → K) (x : α) (l r : BraunHeap α) (y : α) :
    (siftDown key x l r).Mem y ↔ y = x ∨ l.Mem y ∨ r.Mem y := by
  classical
  rw [BraunHeap.mem_iff_countP_pos, countP_siftDown]
  simp only [BraunHeap.mem_iff_countP_pos, decide_eq_true_eq]
  by_cases hyx : y = x
  · subst hyx; simp
  · have hxy : x ≠ y := Ne.symm hyx
    simp [hyx, hxy]

/-- `siftDown` preserves the Braun size-balance invariant whenever `r.size ≤ l.size ≤ r.size + 1`
and `l, r` are Braun trees. -/
theorem isBraun_siftDown (key : α → K) (x : α) {l r : BraunHeap α}
    (hlr1 : r.size ≤ l.size) (hlr2 : l.size ≤ r.size + 1)
    (hl : l.IsBraun) (hr : r.IsBraun) :
    (siftDown key x l r).IsBraun := by
  fun_induction siftDown key x l r with
  | case1 r =>
    simp only [BraunHeap.size_nil, nonpos_iff_eq_zero] at hlr1
    cases r with
    | nil => simp
    | node _ _ _ => simp at hlr1
  | case2 lx ll lr hx =>
    exact ⟨hlr1, hlr2, hl, hr⟩
  | case3 lx ll lr hx ih =>
    simp only [BraunHeap.size_node, BraunHeap.size_nil] at hlr2
    simp only [BraunHeap.isBraun_node_iff, BraunHeap.size_nil, size_siftDown] at hl ⊢
    refine ⟨by omega, by omega, ih hl.1 hl.2.1 hl.2.2.1 hl.2.2.2, trivial⟩
  | case4 lx ll lr rx rl rr _ _ =>
    exact ⟨hlr1, hlr2, hl, hr⟩
  | case5 lx ll lr rx rl rr _ _ ih =>
    simp only [BraunHeap.isBraun_node_iff, size_siftDown] at hl ⊢
    have hsz : (BraunHeap.node lx ll lr).size = 1 + ll.size + lr.size := rfl
    rw [hsz] at hlr1 hlr2
    exact ⟨hlr1, hlr2, ih hl.1 hl.2.1 hl.2.2.1 hl.2.2.2, hr⟩
  | case6 lx ll lr rx rl rr _ _ =>
    exact ⟨hlr1, hlr2, hl, hr⟩
  | case7 lx ll lr rx rl rr _ _ ih =>
    simp only [BraunHeap.isBraun_node_iff, size_siftDown] at hr ⊢
    have hsz : (BraunHeap.node rx rl rr).size = 1 + rl.size + rr.size := rfl
    rw [hsz] at hlr1 hlr2
    exact ⟨hlr1, hlr2, hl, ih hr.1 hr.2.1 hr.2.2.1 hr.2.2.2⟩

/-- `siftDown` establishes `BraunHeap.IsMinHeap` whenever both subtrees `l` and `r` are Braun
min-heaps with `r.size ≤ l.size`. -/
theorem isMinHeap_siftDown (key : α → K) (x : α) {l r : BraunHeap α}
    (hl_braun : l.IsBraun) (hr_braun : r.IsBraun)
    (hlr1 : r.size ≤ l.size) (hl : l.IsMinHeap key) (hr : r.IsMinHeap key) :
    (siftDown key x l r).IsMinHeap key := by
  fun_induction siftDown key x l r with
  | case1 r =>
    cases r with
    | nil => simp
    | node _ _ _ => simp at hlr1
  | case2 lx ll lr hx =>
    refine ⟨?_, by simp, hl, trivial⟩
    intro y hy
    exact le_trans hx (hl.root_le hy)
  | case3 lx ll lr hx ih =>
    simp only [BraunHeap.isMinHeap_node_iff] at hl ⊢
    have hxl : key lx ≤ key x := le_of_not_ge hx
    refine ⟨?_, by simp, ih hl_braun.2.2.1 hl_braun.2.2.2 hl_braun.1 hl.2.2.1 hl.2.2.2, trivial⟩
    intro y hy
    rw [mem_siftDown_iff] at hy
    rcases hy with rfl | hyll | hylr
    · exact hxl
    · exact hl.1 y hyll
    · exact hl.2.1 y hylr
  | case4 lx ll lr rx rl rr hlr hx =>
    refine ⟨?_, ?_, hl, hr⟩
    · intro y hy
      exact le_trans hx (hl.root_le hy)
    · intro y hy
      exact le_trans (le_trans hx hlr) (hr.root_le hy)
  | case5 lx ll lr rx rl rr hlr hx ih =>
    simp only [BraunHeap.isMinHeap_node_iff] at hl ⊢
    have hxl : key lx ≤ key x := le_of_not_ge hx
    refine ⟨?_, ?_, ih hl_braun.2.2.1 hl_braun.2.2.2 hl_braun.1 hl.2.2.1 hl.2.2.2, hr⟩
    · intro y hy
      rw [mem_siftDown_iff] at hy
      rcases hy with rfl | hyll | hylr
      · exact hxl
      · exact hl.1 y hyll
      · exact hl.2.1 y hylr
    · intro y hy
      exact le_trans hlr (hr.root_le hy)
  | case6 lx ll lr rx rl rr hlr hx =>
    have hrl : key rx ≤ key lx := le_of_not_ge hlr
    refine ⟨?_, ?_, hl, hr⟩
    · intro y hy
      exact le_trans (le_trans hx hrl) (hl.root_le hy)
    · intro y hy
      exact le_trans hx (hr.root_le hy)
  | case7 lx ll lr rx rl rr hlr hx ih =>
    simp only [BraunHeap.isMinHeap_node_iff] at hr ⊢
    have hrl : key rx ≤ key lx := le_of_not_ge hlr
    have hxr : key rx ≤ key x := le_of_not_ge hx
    refine ⟨?_, ?_, hl, ih hr_braun.2.2.1 hr_braun.2.2.2 hr_braun.1 hr.2.2.1 hr.2.2.2⟩
    · intro y hy
      exact le_trans hrl (hl.root_le hy)
    · intro y hy
      rw [mem_siftDown_iff] at hy
      rcases hy with rfl | hyrl | hyrr
      · exact hxr
      · exact hr.1 y hyrl
      · exact hr.2.1 y hyrr

private lemma one_le_log2_of_two_le {n : ℕ} (hn : 2 ≤ n) : 1 ≤ Nat.log 2 n :=
  Nat.le_log_of_pow_le (by decide) (by simpa using hn)

private lemma two_add_two_log2_le (m n : ℕ) (hm : 1 ≤ m) (hmn : 2 * m ≤ n) :
    2 + 2 * Nat.log 2 m ≤ 2 * Nat.log 2 n := by
  have hm0 : m ≠ 0 := by omega
  have hpow : 2 ^ (Nat.log 2 m + 1) ≤ n := by
    calc
      2 ^ (Nat.log 2 m + 1) = 2 * 2 ^ Nat.log 2 m := by ring
      _ ≤ 2 * m := Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 hm0)
      _ ≤ n := hmn
  have hlog : Nat.log 2 m + 1 ≤ Nat.log 2 n :=
    Nat.le_log_of_pow_le (by decide) hpow
  omega

/-- Logarithmic comparison bound for `siftDown`: when `r.size ≤ l.size ≤ r.size + 1` and both
children are Braun trees, `siftDownCmp key x l r ≤ 2 * Nat.log 2 (1 + l.size + r.size)`. -/
theorem siftDownCmp_le (key : α → K) (x : α) {l r : BraunHeap α}
    (hlr1 : r.size ≤ l.size) (hlr2 : l.size ≤ r.size + 1)
    (hl : l.IsBraun) (hr : r.IsBraun) :
    siftDownCmp key x l r ≤ 2 * Nat.log 2 (1 + l.size + r.size) := by
  fun_induction siftDownCmp key x l r with
  | case1 r => simp
  | case2 lx ll lr hx =>
    have hlog := one_le_log2_of_two_le (by simp; omega : 2 ≤ 1 + (BraunHeap.node lx ll lr).size + 0)
    simp only [BraunHeap.size_nil]
    omega
  | case3 lx ll lr hx ih =>
    have hih := ih hl.1 hl.2.1 hl.2.2.1 hl.2.2.2
    have hstep := two_add_two_log2_le (1 + ll.size + lr.size) (1 + (1 + ll.size + lr.size) + 0)
      (by omega) (by simp only [BraunHeap.size_node, BraunHeap.size_nil] at hlr2 ⊢; omega)
    simp only [BraunHeap.size_node, BraunHeap.size_nil]
    omega
  | case4 lx ll lr rx rl rr hlr hx =>
    have hlog := one_le_log2_of_two_le
      (by simp; omega : 2 ≤ 1 + (BraunHeap.node lx ll lr).size + (BraunHeap.node rx rl rr).size)
    omega
  | case5 lx ll lr rx rl rr hlr hx ih =>
    have hih := ih hl.1 hl.2.1 hl.2.2.1 hl.2.2.2
    have hstep := two_add_two_log2_le (1 + ll.size + lr.size)
      (1 + (1 + ll.size + lr.size) + (1 + rl.size + rr.size))
      (by omega) (by simp only [BraunHeap.size_node] at hlr2 ⊢; omega)
    simp only [BraunHeap.size_node]
    omega
  | case6 lx ll lr rx rl rr hlr hx =>
    have hlog := one_le_log2_of_two_le
      (by simp; omega : 2 ≤ 1 + (BraunHeap.node lx ll lr).size + (BraunHeap.node rx rl rr).size)
    omega
  | case7 lx ll lr rx rl rr hlr hx ih =>
    have hih := ih hr.1 hr.2.1 hr.2.2.1 hr.2.2.2
    have hstep := two_add_two_log2_le (1 + rl.size + rr.size)
      (1 + (1 + ll.size + lr.size) + (1 + rl.size + rr.size))
      (by omega) (by simp only [BraunHeap.size_node] at hlr1 ⊢; omega)
    simp only [BraunHeap.size_node]
    omega

/-- Pop the minimum element at the root of a nonempty Braun min-heap and replace it with `x'`,
sifting `x'` down to restore `IsMinHeap` in one pass. -/
def replaceRoot (key : α → K) (x' : α) : BraunHeap α → α × BraunHeap α
  | .nil => (x', .node x' .nil .nil)
  | .node x l r => (x, siftDown key x' l r)

/-- Exact number of key comparisons performed by `replaceRoot key x' t`. -/
def replaceRootCmp (key : α → K) (x' : α) : BraunHeap α → ℕ
  | .nil => 0
  | .node _ l r => siftDownCmp key x' l r

@[simp]
theorem fst_replaceRoot_node (key : α → K) (x' x : α) (l r : BraunHeap α) :
    (replaceRoot key x' (.node x l r)).1 = x := by
  rfl

@[simp]
theorem snd_replaceRoot_node (key : α → K) (x' x : α) (l r : BraunHeap α) :
    (replaceRoot key x' (.node x l r)).2 = siftDown key x' l r := by
  rfl

@[simp]
theorem replaceRootCmp_node (key : α → K) (x' x : α) (l r : BraunHeap α) :
    replaceRootCmp key x' (.node x l r) = siftDownCmp key x' l r := by
  rfl

theorem size_snd_replaceRoot (key : α → K) (x' : α) {t : BraunHeap α} (ht : 0 < t.size) :
    (replaceRoot key x' t).2.size = t.size := by
  cases t with
  | nil => simp at ht
  | node x l r => simp

theorem countP_snd_replaceRoot (key : α → K) (p : α → Bool) (x' : α) {t : BraunHeap α}
    (ht : 0 < t.size) :
    (replaceRoot key x' t).2.countP p + (if p (replaceRoot key x' t).1 then 1 else 0) =
      t.countP p + (if p x' then 1 else 0) := by
  cases t with
  | nil => simp at ht
  | node x l r =>
    simp only [fst_replaceRoot_node, snd_replaceRoot_node, countP_siftDown, BraunHeap.countP_node]
    omega

theorem isBraun_snd_replaceRoot (key : α → K) (x' : α) {t : BraunHeap α} (hb : t.IsBraun) :
    (replaceRoot key x' t).2.IsBraun := by
  cases t with
  | nil => simp [replaceRoot]
  | node x l r => exact isBraun_siftDown key x' hb.1 hb.2.1 hb.2.2.1 hb.2.2.2

theorem isMinHeap_snd_replaceRoot (key : α → K) (x' : α) {t : BraunHeap α}
    (hb : t.IsBraun) (hm : t.IsMinHeap key) :
    (replaceRoot key x' t).2.IsMinHeap key := by
  cases t with
  | nil => simp [replaceRoot]
  | node x l r => exact isMinHeap_siftDown key x' hb.2.2.1 hb.2.2.2 hb.1 hm.2.2.1 hm.2.2.2

theorem replaceRootCmp_le (key : α → K) (x' : α) {t : BraunHeap α} (hb : t.IsBraun) :
    replaceRootCmp key x' t ≤ 2 * Nat.log 2 t.size := by
  cases t with
  | nil => simp [replaceRootCmp]
  | node x l r =>
    simp only [replaceRootCmp_node, BraunHeap.size_node]
    exact siftDownCmp_le key x' hb.1 hb.2.1 hb.2.2.1 hb.2.2.2

end SiftDown

/-! ### 2. Linear-time bottom-up Braun min-heap construction (`O(M)` comparisons) -/

section BuildHeap

variable {α : Type*}

/-- Split a list into even-indexed and odd-indexed elements, preserving exact Braun length balance
`(evensOdds xs).2.length ≤ (evensOdds xs).1.length ≤ (evensOdds xs).2.length + 1`. -/
def evensOdds : List α → List α × List α
  | [] => ([], [])
  | [x] => ([x], [])
  | x :: y :: rest => (x :: (evensOdds rest).1, y :: (evensOdds rest).2)

@[simp] theorem evensOdds_nil : (evensOdds ([] : List α)) = ([], []) := by rfl
@[simp] theorem evensOdds_singleton (x : α) : evensOdds [x] = ([x], []) := by rfl
@[simp] theorem evensOdds_cons_cons (x y : α) (rest : List α) :
    evensOdds (x :: y :: rest) = (x :: (evensOdds rest).1, y :: (evensOdds rest).2) := by
  rfl

theorem length_evensOdds_le (xs : List α) :
    (evensOdds xs).2.length ≤ (evensOdds xs).1.length := by
  fun_induction evensOdds xs with
  | case1 => simp
  | case2 x => simp
  | case3 x y rest ih => simp; omega

theorem length_evensOdds_fst_le (xs : List α) :
    (evensOdds xs).1.length ≤ (evensOdds xs).2.length + 1 := by
  fun_induction evensOdds xs with
  | case1 => simp
  | case2 x => simp
  | case3 x y rest ih => simp; omega

theorem length_evensOdds_add (xs : List α) :
    (evensOdds xs).1.length + (evensOdds xs).2.length = xs.length := by
  fun_induction evensOdds xs with
  | case1 => simp
  | case2 x => simp
  | case3 x y rest ih => simp; omega

theorem countP_evensOdds (p : α → Bool) (xs : List α) :
    (evensOdds xs).1.countP p + (evensOdds xs).2.countP p = xs.countP p := by
  fun_induction evensOdds xs with
  | case1 => simp
  | case2 x => simp [List.countP_singleton]
  | case3 x y rest ih =>
    simp only [List.countP_cons]
    omega

theorem mem_evensOdds_iff (xs : List α) (a : α) :
    a ∈ (evensOdds xs).1 ∨ a ∈ (evensOdds xs).2 ↔ a ∈ xs := by
  fun_induction evensOdds xs with
  | case1 => simp
  | case2 x => simp
  | case3 x y rest ih =>
    simp only [List.mem_cons]
    constructor
    · rintro ((rfl | h1) | (rfl | h2))
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (ih.mp (Or.inl h1)))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (ih.mp (Or.inr h2)))
    · rintro (rfl | rfl | hrest)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr (Or.inl rfl)
      · rcases ih.mpr hrest with h1 | h2
        · exact Or.inl (Or.inr h1)
        · exact Or.inr (Or.inr h2)

variable {K : Type*} [LinearOrder K]

/-- Bottom-up linear-time construction of a Braun min-heap from a list `xs`. -/
def buildBraunHeap (key : α → K) : List α → BraunHeap α
  | [] => .nil
  | x :: rest =>
    siftDown key x (buildBraunHeap key (evensOdds rest).1) (buildBraunHeap key (evensOdds rest).2)
termination_by xs => xs.length
decreasing_by
  all_goals
    simp_wf
    have h := length_evensOdds_add rest
    omega

/-- Exact number of key comparisons performed by `buildBraunHeap key xs`. -/
def buildBraunHeapCmp (key : α → K) : List α → ℕ
  | [] => 0
  | x :: rest =>
    buildBraunHeapCmp key (evensOdds rest).1 + buildBraunHeapCmp key (evensOdds rest).2 +
      siftDownCmp key x (buildBraunHeap key (evensOdds rest).1)
        (buildBraunHeap key (evensOdds rest).2)
termination_by xs => xs.length
decreasing_by
  all_goals
    simp_wf
    have h := length_evensOdds_add rest
    omega

@[simp]
theorem buildBraunHeap_nil (key : α → K) : buildBraunHeap key ([] : List α) = .nil :=
  buildBraunHeap.eq_1 key

theorem buildBraunHeap_cons (key : α → K) (x : α) (rest : List α) :
    buildBraunHeap key (x :: rest) =
      siftDown key x (buildBraunHeap key (evensOdds rest).1)
        (buildBraunHeap key (evensOdds rest).2) :=
  buildBraunHeap.eq_2 key x rest

@[simp]
theorem buildBraunHeapCmp_nil (key : α → K) : buildBraunHeapCmp key ([] : List α) = 0 :=
  buildBraunHeapCmp.eq_1 key

theorem buildBraunHeapCmp_cons (key : α → K) (x : α) (rest : List α) :
    buildBraunHeapCmp key (x :: rest) =
      buildBraunHeapCmp key (evensOdds rest).1 + buildBraunHeapCmp key (evensOdds rest).2 +
        siftDownCmp key x (buildBraunHeap key (evensOdds rest).1)
          (buildBraunHeap key (evensOdds rest).2) :=
  buildBraunHeapCmp.eq_2 key x rest

@[simp]
theorem size_buildBraunHeap (key : α → K) (xs : List α) :
    (buildBraunHeap key xs).size = xs.length := by
  fun_induction buildBraunHeap key xs with
  | case1 => simp
  | case2 x rest ih1 ih2 =>
    have hlen := length_evensOdds_add rest
    simp only [size_siftDown, ih1, ih2, List.length_cons]
    omega

@[simp]
theorem countP_buildBraunHeap (key : α → K) (p : α → Bool) (xs : List α) :
    (buildBraunHeap key xs).countP p = xs.countP p := by
  fun_induction buildBraunHeap key xs with
  | case1 => simp
  | case2 x rest ih1 ih2 =>
    have hcnt := countP_evensOdds p rest
    simp only [countP_siftDown, ih1, ih2, List.countP_cons]
    omega

@[simp]
theorem mem_buildBraunHeap_iff (key : α → K) (xs : List α) (a : α) :
    (buildBraunHeap key xs).Mem a ↔ a ∈ xs := by
  classical
  rw [BraunHeap.mem_iff_countP_pos, countP_buildBraunHeap, List.countP_pos_iff]
  simp

theorem isBraun_buildBraunHeap (key : α → K) (xs : List α) :
    (buildBraunHeap key xs).IsBraun := by
  fun_induction buildBraunHeap key xs with
  | case1 => simp
  | case2 x rest ih1 ih2 =>
    refine isBraun_siftDown key x ?_ ?_ ih1 ih2
    · simp only [size_buildBraunHeap]
      exact length_evensOdds_le rest
    · simp only [size_buildBraunHeap]
      exact length_evensOdds_fst_le rest

theorem isMinHeap_buildBraunHeap (key : α → K) (xs : List α) :
    (buildBraunHeap key xs).IsMinHeap key := by
  fun_induction buildBraunHeap key xs with
  | case1 => simp
  | case2 x rest ih1 ih2 =>
    refine isMinHeap_siftDown key x
      (isBraun_buildBraunHeap key _) (isBraun_buildBraunHeap key _) ?_ ih1 ih2
    simp only [size_buildBraunHeap]
    exact length_evensOdds_le rest

private lemma two_mul_log2_le_add_three {n n₁ n₂ : ℕ}
    (hn : 4 ≤ n) (hsum : n = 1 + n₁ + n₂) (hle1 : n₂ ≤ n₁) (hle2 : n₁ ≤ n₂ + 1) :
    2 * Nat.log 2 n ≤ Nat.log 2 n₁ + Nat.log 2 n₂ + 3 := by
  set k := Nat.log 2 n
  have hk2 : 2 ≤ k := Nat.le_log_of_pow_le (by decide) (by simpa using hn)
  have hpowk : 2 ^ k ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hk1_pow : 2 ^ k = 2 * 2 ^ (k - 1) := by
    have hk_eq : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hk_eq]
    ring
  have hn1_pow : 2 ^ (k - 1) ≤ n₁ := by omega
  have hlog1 : k - 1 ≤ Nat.log 2 n₁ := Nat.le_log_of_pow_le (by decide) hn1_pow
  have hk2_pow : 2 ^ (k - 1) = 2 * 2 ^ (k - 2) := by
    have hk1_eq : k - 1 = (k - 2) + 1 := by omega
    conv_lhs => rw [hk1_eq]
    ring
  have hpow2_pos : 1 ≤ 2 ^ (k - 2) := Nat.one_le_two_pow
  have hn2_pow : 2 ^ (k - 2) ≤ n₂ := by omega
  have hlog2 : k - 2 ≤ Nat.log 2 n₂ := Nat.le_log_of_pow_le (by decide) hn2_pow
  omega

private lemma buildBraunHeapCmp_potential (key : α → K) :
    ∀ (m : ℕ) (xs : List α), xs.length = m → 1 ≤ m →
      buildBraunHeapCmp key xs + 2 * (Nat.log 2 m + 1) ≤ 4 * m := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro xs hlen hm1
    cases xs with
    | nil => simp at hlen; omega
    | cons x rest =>
      rw [buildBraunHeapCmp_cons]
      have hsift :
          siftDownCmp key x (buildBraunHeap key (evensOdds rest).1)
            (buildBraunHeap key (evensOdds rest).2) ≤ 2 * Nat.log 2 m := by
        have h := siftDownCmp_le key x
          (by simp only [size_buildBraunHeap]; exact length_evensOdds_le rest)
          (by simp only [size_buildBraunHeap]; exact length_evensOdds_fst_le rest)
          (isBraun_buildBraunHeap key _) (isBraun_buildBraunHeap key _)
        simp only [size_buildBraunHeap] at h
        have hsum : 1 + (evensOdds rest).1.length + (evensOdds rest).2.length = m := by
          have := length_evensOdds_add rest
          simp only [List.length_cons] at hlen
          omega
        rwa [hsum] at h
      have hadd := length_evensOdds_add rest
      have hle1 := length_evensOdds_le rest
      have hle2 := length_evensOdds_fst_le rest
      simp only [List.length_cons] at hlen
      by_cases hm4 : m < 4
      · interval_cases m
        · have hn1 : (evensOdds rest).1.length = 0 := by omega
          have hn2 : (evensOdds rest).2.length = 0 := by omega
          have h1 : (evensOdds rest).1 = [] := List.length_eq_zero_iff.mp hn1
          have h2 : (evensOdds rest).2 = [] := List.length_eq_zero_iff.mp hn2
          rw [h1, h2] at hsift ⊢
          rw [buildBraunHeapCmp_nil]
          have hlog : Nat.log 2 1 = 0 := by decide
          omega
        · have hn1 : (evensOdds rest).1.length = 1 := by omega
          have hn2 : (evensOdds rest).2.length = 0 := by omega
          have h1 := ih 1 (by omega) (evensOdds rest).1 hn1 (by omega)
          have h2 : (evensOdds rest).2 = [] := List.length_eq_zero_iff.mp hn2
          rw [h2] at hsift ⊢
          rw [buildBraunHeapCmp_nil]
          have hlog2 : Nat.log 2 2 = 1 := by decide
          omega
        · have hn1 : (evensOdds rest).1.length = 1 := by omega
          have hn2 : (evensOdds rest).2.length = 1 := by omega
          have h1 := ih 1 (by omega) (evensOdds rest).1 hn1 (by omega)
          have h2 := ih 1 (by omega) (evensOdds rest).2 hn2 (by omega)
          have hlog3 : Nat.log 2 3 = 1 := by decide
          omega
      · have hn1_pos : 1 ≤ (evensOdds rest).1.length := by omega
        have hn2_pos : 1 ≤ (evensOdds rest).2.length := by omega
        have h1 := ih (evensOdds rest).1.length (by omega) (evensOdds rest).1 rfl hn1_pos
        have h2 := ih (evensOdds rest).2.length (by omega) (evensOdds rest).2 rfl hn2_pos
        have hlog := two_mul_log2_le_add_three
          (by omega : 4 ≤ m)
          (by omega : m = 1 + (evensOdds rest).1.length + (evensOdds rest).2.length)
          hle1 hle2
        omega

/-- **Linear-time Braun min-heap construction (`O(M)` comparisons)**: building a Braun min-heap
from any list `xs` of length `M = xs.length` performs at most `4 * xs.length` key comparisons. -/
theorem buildBraunHeapCmp_le (key : α → K) (xs : List α) :
    buildBraunHeapCmp key xs ≤ 4 * xs.length := by
  cases xs with
  | nil => simp
  | cons x rest =>
    have h := buildBraunHeapCmp_potential key (x :: rest).length (x :: rest) rfl (by simp)
    omega

end BuildHeap

end Papers.arxiv_2610_20389
