module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean Cardinal, Rose McCarty, Yelena
   Yuditsky, "Biclique decompositions from Welzl orders", arXiv:2606.09785,
   https://arxiv.org/abs/2606.09785. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2606_09785.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Balanced Binary Interval Trees and Maximal Dyadic Decompositions

Supporting data structure for Lemma `lem:bipbc_from_cont`, Theorem `thm:bc_from_avg_cont`,
and Theorem `thm:alg` (`main.tex:341-371, 480-487`) of
Jean Cardinal, Rose McCarty, and Yelena Yuditsky,
*Biclique decompositions from Welzl orders* (`arXiv:2606.09785`):

- **Balanced binary tree on `[0, n)`** (`IntervalTree`, `IntervalTree.build`), with exact node
  count `2n - 1` and height `≤ Nat.clog 2 n`.
- **Bottom-up `0/1/?` labeling and top-down maximal-node collection**
  (`IntervalTree.maximalNodesTimeM`) in `Cslib.Algorithms.Lean.TimeM` running in at most
  `2 * t.nodeCount` steps (`≤ 4n` ticks, `main.tex:483`).
- **Sharp multi-interval dyadic decomposition bound** (`IntervalTree.maximalNodes_fin_length_le`):
  a proper subset of `Fin n` with `k` maximal runs decomposes into at most `2 * k * ⌈log₂ n⌉`
  maximal dyadic intervals.
- **Counterexample to the intermediate claim in `main.tex:348`**
  (`dyadic_interval_decomp_counterexample_sixteen`): `[1, 14]` in `Fin 16` (`⌈log₂ 16⌉ = 4`)
  decomposes into `6` maximal dyadic intervals (two per level on levels `2, 3, 4`).
-/

public section

namespace Papers.arxiv_2606_09785

open Finset Cslib.Algorithms.Lean

/-! ### 1. Balanced Binary Interval Tree -/

section IntervalTree

/-- A balanced binary tree whose leaves are the integers in `[lo, hi)` and whose internal nodes
correspond to dyadic-like half-open intervals `[lo, hi)` (`main.tex:346`). -/
inductive IntervalTree : Type where
  | leaf (i : ℕ) : IntervalTree
  | node (lo mid hi : ℕ) (left right : IntervalTree) : IntervalTree
  deriving DecidableEq, Repr

/-- Left endpoint of the interval represented by a tree node. -/
def IntervalTree.lo : IntervalTree → ℕ
  | .leaf i => i
  | .node lo _ _ _ _ => lo

/-- Right (exclusive) endpoint of the interval represented by a tree node. -/
def IntervalTree.hi : IntervalTree → ℕ
  | .leaf i => i + 1
  | .node _ _ hi _ _ => hi

/-- Well-formedness invariant: `lo < hi`, split point `lo < mid < hi`, and children cover
`[lo, mid)` and `[mid, hi)` recursively. -/
def IntervalTree.WellFormed : IntervalTree → Prop
  | .leaf _ => True
  | .node lo mid hi l r =>
      lo < mid ∧ mid < hi ∧
      l.lo = lo ∧ l.hi = mid ∧ r.lo = mid ∧ r.hi = hi ∧
      l.WellFormed ∧ r.WellFormed

/-- Height (maximum root-to-leaf edge distance) of an `IntervalTree`. -/
def IntervalTree.height : IntervalTree → ℕ
  | .leaf _ => 0
  | .node _ _ _ l r => max l.height r.height + 1

/-- Total number of nodes (leaves and internal nodes) of an `IntervalTree`. -/
def IntervalTree.nodeCount : IntervalTree → ℕ
  | .leaf _ => 1
  | .node _ _ _ l r => 1 + l.nodeCount + r.nodeCount

/-- List of all intervals `(lo, hi)` appearing at nodes of `t`. -/
def IntervalTree.allIntervals : IntervalTree → List (ℕ × ℕ)
  | .leaf i => [(i, i + 1)]
  | .node lo _ hi l r => (lo, hi) :: (l.allIntervals ++ r.allIntervals)

/-- List of all **proper** (non-root) node intervals of `t`. -/
def IntervalTree.properIntervals : IntervalTree → List (ℕ × ℕ)
  | .leaf _ => []
  | .node _ _ _ l r => l.allIntervals ++ r.allIntervals

/-- Construct a balanced binary `IntervalTree` on the non-empty interval `[lo, hi)` by splitting
at `mid = lo + (hi - lo) / 2`. -/
def IntervalTree.build (lo hi : ℕ) : IntervalTree :=
  if h : lo + 1 < hi then
    let mid := lo + (hi - lo) / 2
    .node lo mid hi (IntervalTree.build lo mid) (IntervalTree.build mid hi)
  else
    .leaf lo
termination_by hi - lo
decreasing_by all_goals omega

/-- Fuel-indexed structurally recursive version of `IntervalTree.build` (for kernel evaluation). -/
def IntervalTree.buildFuel : ℕ → ℕ → ℕ → IntervalTree
  | 0, lo, _ => .leaf lo
  | fuel + 1, lo, hi =>
      if lo + 1 < hi then
        let mid := lo + (hi - lo) / 2
        .node lo mid hi (IntervalTree.buildFuel fuel lo mid) (IntervalTree.buildFuel fuel mid hi)
      else
        .leaf lo

theorem IntervalTree.build_eq_buildFuel {fuel lo hi : ℕ} (h : hi - lo ≤ fuel) :
    IntervalTree.build lo hi = IntervalTree.buildFuel fuel lo hi := by
  induction fuel generalizing lo hi with
  | zero =>
    unfold IntervalTree.build
    have hnot : ¬ lo + 1 < hi := by omega
    simp [hnot, buildFuel]
  | succ fuel ih =>
    unfold IntervalTree.build
    simp only [buildFuel]
    split_ifs with hlt
    · congr 1
      · exact ih (by omega)
      · exact ih (by omega)
    · rfl

theorem IntervalTree.build_lo (lo hi : ℕ) : (IntervalTree.build lo hi).lo = lo := by
  unfold IntervalTree.build
  split_ifs <;> rfl

theorem IntervalTree.build_hi {lo hi : ℕ} (h : lo < hi) : (IntervalTree.build lo hi).hi = hi := by
  unfold IntervalTree.build
  split_ifs with hlt
  · rfl
  · dsimp [IntervalTree.hi]; omega

theorem IntervalTree.build_wellFormed {lo hi : ℕ} (h : lo < hi) :
    (IntervalTree.build lo hi).WellFormed := by
  induction d : hi - lo using Nat.strong_induction_on generalizing lo hi with
  | _ d ih =>
    unfold IntervalTree.build
    split_ifs with hlt
    · have hmid1 : lo < lo + (hi - lo) / 2 := by omega
      have hmid2 : lo + (hi - lo) / 2 < hi := by omega
      refine ⟨hmid1, hmid2, build_lo _ _, build_hi hmid1, build_lo _ _, build_hi hmid2, ?_, ?_⟩
      · exact ih (lo + (hi - lo) / 2 - lo) (by omega) hmid1 rfl
      · exact ih (hi - (lo + (hi - lo) / 2)) (by omega) hmid2 rfl
    · trivial

theorem IntervalTree.allIntervals_length (t : IntervalTree) :
    t.allIntervals.length = t.nodeCount := by
  induction t with
  | leaf _ => rfl
  | node _ _ _ l r ihl ihr =>
    simp [allIntervals, nodeCount, ihl, ihr]
    omega

theorem IntervalTree.properIntervals_length_lt (t : IntervalTree) :
    t.properIntervals.length + 1 = t.nodeCount := by
  cases t with
  | leaf _ => rfl
  | node _ _ _ l r =>
    simp [properIntervals, nodeCount, allIntervals_length]
    omega

theorem IntervalTree.nodeCount_eq {t : IntervalTree} (ht : t.WellFormed) :
    t.nodeCount = 2 * (t.hi - t.lo) - 1 := by
  induction t with
  | leaf i => simp [nodeCount, hi, lo]
  | node lo mid hi l r ihl ihr =>
    obtain ⟨h1, h2, hll, hlh, hrl, hrh, hlw, hrw⟩ := ht
    simp only [nodeCount, IntervalTree.lo, IntervalTree.hi]
    rw [ihl hlw, ihr hrw, hll, hlh, hrl, hrh]
    omega

theorem IntervalTree.build_height_le {lo hi : ℕ} (h : lo < hi) :
    (IntervalTree.build lo hi).height ≤ Nat.clog 2 (hi - lo) := by
  induction hm : hi - lo using Nat.strong_induction_on generalizing lo hi with
  | _ m ih =>
    unfold IntervalTree.build
    split_ifs with hlt
    · have hmid1 : lo < lo + (hi - lo) / 2 := by omega
      have hmid2 : lo + (hi - lo) / 2 < hi := by omega
      have hl := ih (lo + (hi - lo) / 2 - lo) (by omega) hmid1 rfl
      have hr := ih (hi - (lo + (hi - lo) / 2)) (by omega) hmid2 rfl
      have hlen1 : lo + (hi - lo) / 2 - lo ≤ (hi - lo + 1) / 2 := by omega
      have hlen2 : hi - (lo + (hi - lo) / 2) = (hi - lo + 1) / 2 := by omega
      have hclog : Nat.clog 2 ((hi - lo + 1) / 2) + 1 = Nat.clog 2 (hi - lo) := by
        rw [Nat.clog_of_one_lt (by omega : 1 < 2) (by omega : 1 < hi - lo)]
        congr 2
      have hl' : Nat.clog 2 (lo + (hi - lo) / 2 - lo) ≤ Nat.clog 2 ((hi - lo + 1) / 2) :=
        Nat.clog_mono_right 2 hlen1
      have hr' : (IntervalTree.build (lo + (hi - lo) / 2) hi).height ≤
          Nat.clog 2 ((hi - lo + 1) / 2) := hlen2 ▸ hr
      have hcm : Nat.clog 2 (hi - lo) = Nat.clog 2 m := by rw [hm]
      simp only [IntervalTree.height]
      omega
    · simp [IntervalTree.height]

private lemma IntervalTree.countP_mem_allIntervals_eq_zero_of_outside {u : IntervalTree}
    (hu : u.WellFormed) {i : ℕ} (hout : i < u.lo ∨ u.hi ≤ i) :
    u.allIntervals.countP (fun ab ↦ decide (ab.1 ≤ i ∧ i < ab.2)) = 0 := by
  induction u with
  | leaf a =>
    simp only [IntervalTree.lo, IntervalTree.hi] at hout
    simp only [allIntervals, List.countP_cons, List.countP_nil]
    split_ifs with h
    · have := of_decide_eq_true h; omega
    · rfl
  | node lo' mid' hi' l' r' ihl' ihr' =>
    obtain ⟨h1', h2', hll', hlh', hrl', hrh', hlw', hrw'⟩ := hu
    simp only [IntervalTree.lo, IntervalTree.hi] at hout
    have hnot : ¬ (lo' ≤ i ∧ i < hi') := by omega
    simp only [allIntervals, List.countP_cons, List.countP_append, hnot, decide_false,
      Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    rw [ihl' hlw' (by rw [hll', hlh']; omega), ihr' hrw' (by rw [hrl', hrh']; omega)]

/-- Every element `i ∈ [lo, hi)` belongs to at most `t.height + 1` intervals in `t.allIntervals`. -/
theorem IntervalTree.countP_mem_allIntervals_le {t : IntervalTree} (ht : t.WellFormed) (i : ℕ) :
    t.allIntervals.countP (fun ab ↦ decide (ab.1 ≤ i ∧ i < ab.2)) ≤ t.height + 1 := by
  induction t with
  | leaf a =>
    simp only [allIntervals, height, List.countP_cons, List.countP_nil]
    split_ifs <;> omega
  | node lo mid hi l r ihl ihr =>
    obtain ⟨h1, h2, hll, hlh, hrl, hrh, hlw, hrw⟩ := ht
    simp only [allIntervals, height, List.countP_cons, List.countP_append]
    by_cases hlt : i < mid
    · have hr0 := countP_mem_allIntervals_eq_zero_of_outside hrw (i := i)
        (by rw [hrl]; exact Or.inl hlt)
      have hl := ihl hlw
      split_ifs <;> omega
    · have hl0 := countP_mem_allIntervals_eq_zero_of_outside hlw (i := i)
        (by rw [hlh]; exact Or.inr (by omega))
      have hr := ihr hrw
      split_ifs <;> omega

/-- Every element `i` belongs to at most `t.height` **proper** (non-root) intervals of `t`. -/
theorem IntervalTree.countP_mem_properIntervals_le {t : IntervalTree} (ht : t.WellFormed) (i : ℕ) :
    t.properIntervals.countP (fun ab ↦ decide (ab.1 ≤ i ∧ i < ab.2)) ≤ t.height := by
  cases t with
  | leaf a => simp [properIntervals, height]
  | node lo mid hi l r =>
    obtain ⟨h1, h2, hll, hlh, hrl, hrh, hlw, hrw⟩ := ht
    simp only [properIntervals, height, List.countP_append]
    by_cases hlt : i < mid
    · rw [countP_mem_allIntervals_eq_zero_of_outside hrw (Or.inl (by rw [hrl]; exact hlt))]
      have hl := countP_mem_allIntervals_le hlw i
      omega
    · rw [countP_mem_allIntervals_eq_zero_of_outside hlw (Or.inr (by rw [hlh]; omega))]
      have hr := countP_mem_allIntervals_le hrw i
      omega

private lemma IntervalTree.mem_allIntervals_bounds {u : IntervalTree} (hu : u.WellFormed)
    {ab : ℕ × ℕ} (hab : ab ∈ u.allIntervals) :
    u.lo ≤ ab.1 ∧ ab.1 < ab.2 ∧ ab.2 ≤ u.hi := by
  induction u with
  | leaf a =>
    simp only [allIntervals, List.mem_singleton] at hab
    subst hab; simp [lo, hi]
  | node lo mid hi l r ihl ihr =>
    obtain ⟨h1, h2, hll, hlh, hrl, hrh, hlw, hrw⟩ := hu
    simp only [allIntervals, List.mem_cons, List.mem_append] at hab
    rcases hab with rfl | hl | hr
    · exact ⟨le_rfl, by omega, le_rfl⟩
    · have h := ihl hlw hl; rw [hll, hlh] at h; exact ⟨h.1, h.2.1, h.2.2.trans h2.le⟩
    · have h := ihr hrw hr; rw [hrl, hrh] at h; exact ⟨h1.le.trans h.1, h.2.1, h.2.2⟩

/-- All intervals in `t.allIntervals` are pairwise distinct when `t` is well-formed. -/
theorem IntervalTree.allIntervals_nodup {t : IntervalTree} (ht : t.WellFormed) :
    t.allIntervals.Nodup := by
  induction t with
  | leaf a => simp [allIntervals]
  | node lo mid hi l r ihl ihr =>
    obtain ⟨h1, h2, hll, hlh, hrl, hrh, hlw, hrw⟩ := ht
    simp only [allIntervals, List.nodup_cons, List.nodup_append, List.mem_append, not_or]
    refine ⟨⟨fun hl ↦ ?_, fun hr ↦ ?_⟩, ihl hlw, ihr hrw, fun ab₁ hl ab₂ hr hEq ↦ ?_⟩
    · have h := mem_allIntervals_bounds hlw hl; rw [hlh] at h; omega
    · have h := mem_allIntervals_bounds hrw hr; rw [hrl] at h; omega
    · subst hEq
      have hL := mem_allIntervals_bounds hlw hl; rw [hll, hlh] at hL
      have hR := mem_allIntervals_bounds hrw hr; rw [hrl, hrh] at hR
      omega

theorem IntervalTree.properIntervals_nodup {t : IntervalTree} (ht : t.WellFormed) :
    t.properIntervals.Nodup := by
  cases t with
  | leaf _ => simp [properIntervals]
  | node _ _ _ l r => exact (List.nodup_cons.mp (allIntervals_nodup ht)).2

/-! ### 2. Bottom-Up `0/1/?` Labeling and Maximal Dyadic Decomposition -/

/-- Node labels `0 / 1 / ?` (none / all / some of the leaves in the subtree satisfy `p`),
matching `main.tex:483`. -/
inductive NodeLabel : Type where
  | none : NodeLabel
  | all : NodeLabel
  | some : NodeLabel
  deriving DecidableEq, Repr

/-- Combine two child labels into their parent label. -/
def NodeLabel.combine : NodeLabel → NodeLabel → NodeLabel
  | .none, .none => .none
  | .all, .all => .all
  | _, _ => .some

/-- A labeled interval tree produced by the bottom-up pass (`main.tex:483`). -/
inductive LabeledTree : Type where
  | leaf (i : ℕ) (lbl : NodeLabel) : LabeledTree
  | node (lo mid hi : ℕ) (lbl : NodeLabel) (left right : LabeledTree) : LabeledTree
  deriving DecidableEq, Repr

/-- Root label of a `LabeledTree`. -/
def LabeledTree.label : LabeledTree → NodeLabel
  | .leaf _ lbl => lbl
  | .node _ _ _ lbl _ _ => lbl

/-- Bottom-up `0/1/?` labeling pass in `TimeM ℕ` (`1` tick per node). -/
def IntervalTree.labelBottomUp (t : IntervalTree) (p : ℕ → Bool) : TimeM ℕ LabeledTree :=
  match t with
  | .leaf i => do
      TimeM.tick 1
      return .leaf i (if p i then .all else .none)
  | .node lo mid hi l r => do
      let ll ← l.labelBottomUp p
      let rl ← r.labelBottomUp p
      TimeM.tick 1
      return .node lo mid hi (ll.label.combine rl.label) ll rl

/-- Top-down collection of maximal `1`-labeled nodes in `TimeM ℕ` (`1` tick per visited node). -/
def LabeledTree.collectMaximal (lt : LabeledTree) : TimeM ℕ (List (ℕ × ℕ)) :=
  match lt with
  | .leaf i lbl => do
      TimeM.tick 1
      return if lbl == .all then [(i, i + 1)] else []
  | .node lo _ hi lbl l r => do
      TimeM.tick 1
      match lbl with
      | .all => return [(lo, hi)]
      | .none => return []
      | .some => do
          let ls ← l.collectMaximal
          let rs ← r.collectMaximal
          return ls ++ rs

/-- Combined bottom-up + top-down maximal dyadic interval decomposition of `p` on `t`,
running in at most `2 * t.nodeCount` steps (`O(n)` time per vertex, `main.tex:483`). -/
def IntervalTree.maximalNodesTimeM (t : IntervalTree) (p : ℕ → Bool) : TimeM ℕ (List (ℕ × ℕ)) := do
  let lt ← t.labelBottomUp p
  lt.collectMaximal

/-- Pure value of the maximal dyadic intervals of `t` contained in `{i | p i = true}`. -/
def IntervalTree.maximalNodes (t : IntervalTree) (p : ℕ → Bool) : List (ℕ × ℕ) :=
  (t.maximalNodesTimeM p).ret

/-- Return value of `maximalNodesTimeM` equals `maximalNodes`. -/
@[simp]
theorem IntervalTree.maximalNodesTimeM_ret (t : IntervalTree) (p : ℕ → Bool) :
    (t.maximalNodesTimeM p).ret = t.maximalNodes p := by
  rfl

/-- Exact runtime of `labelBottomUp` is `t.nodeCount`. -/
theorem IntervalTree.labelBottomUp_time (t : IntervalTree) (p : ℕ → Bool) :
    (t.labelBottomUp p).time = t.nodeCount := by
  induction t with
  | leaf i => simp [labelBottomUp, nodeCount]
  | node lo mid hi l r ihl ihr =>
    simp only [labelBottomUp, nodeCount, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure,
      ihl, ihr]
    omega

/-- Top-down collection runs in at most `t.nodeCount` steps. -/
theorem IntervalTree.collectMaximal_time_le (t : IntervalTree) (p : ℕ → Bool) :
    ((t.labelBottomUp p).ret.collectMaximal).time ≤ t.nodeCount := by
  induction t with
  | leaf i => simp [labelBottomUp, LabeledTree.collectMaximal, nodeCount]
  | node lo mid hi l r ihl ihr =>
    simp only [labelBottomUp, TimeM.ret_bind, TimeM.ret_pure,
      LabeledTree.collectMaximal, nodeCount, TimeM.time_bind, TimeM.time_tick]
    cases ((l.labelBottomUp p).ret.label.combine (r.labelBottomUp p).ret.label) <;>
      simp [TimeM.time_bind, TimeM.time_pure] <;> omega

/-- `maximalNodesTimeM` runs in at most `2 * t.nodeCount` steps (`≤ 4 * n`, `main.tex:483`). -/
theorem IntervalTree.maximalNodesTimeM_time_le (t : IntervalTree) (p : ℕ → Bool) :
    (t.maximalNodesTimeM p).time ≤ 2 * t.nodeCount := by
  simp only [maximalNodesTimeM, TimeM.time_bind, labelBottomUp_time]
  have h := collectMaximal_time_le t p
  omega

private lemma IntervalTree.labelBottomUp_node_label (lo mid hi : ℕ) (l r : IntervalTree)
    (p : ℕ → Bool) :
    ((IntervalTree.node lo mid hi l r).labelBottomUp p).ret.label =
      (l.labelBottomUp p).ret.label.combine (r.labelBottomUp p).ret.label := by
  simp [labelBottomUp, LabeledTree.label]

/-- Semantic specification of the bottom-up `0/1/?` label on a well-formed tree. -/
theorem IntervalTree.labelBottomUp_spec {t : IntervalTree} (ht : t.WellFormed) (p : ℕ → Bool) :
    (((t.labelBottomUp p).ret.label = .all ↔ ∀ i, t.lo ≤ i → i < t.hi → p i = true) ∧
     ((t.labelBottomUp p).ret.label = .none ↔ ∀ i, t.lo ≤ i → i < t.hi → p i = false)) := by
  induction t with
  | leaf a =>
    simp only [labelBottomUp, TimeM.ret_bind, TimeM.ret_pure,
      LabeledTree.label, IntervalTree.lo, IntervalTree.hi]
    cases hpa : p a
    · constructor
      · constructor
        · intro h; simp at h
        · intro hall; have := hall a le_rfl (by omega); simp [hpa] at this
      · constructor
        · intro _ i h1 h2
          have hi : i = a := by omega
          subst hi
          exact hpa
        · intro _; simp
    · constructor
      · constructor
        · intro _ i h1 h2
          have hi : i = a := by omega
          subst hi
          exact hpa
        · intro _; simp
      · constructor
        · intro h; simp at h
        · intro hall; have := hall a le_rfl (by omega); simp [hpa] at this
  | node lo mid hi l r ihl ihr =>
    obtain ⟨h1, h2, hll, hlh, hrl, hrh, hlw, hrw⟩ := ht
    obtain ⟨hl_all, hl_none⟩ := ihl hlw
    obtain ⟨hr_all, hr_none⟩ := ihr hrw
    rw [hll, hlh] at hl_all hl_none
    rw [hrl, hrh] at hr_all hr_none
    rw [labelBottomUp_node_label]
    simp only [IntervalTree.lo, IntervalTree.hi]
    constructor
    · constructor
      · intro hcomb i hlo hhi
        cases hl : (l.labelBottomUp p).ret.label <;> cases hr : (r.labelBottomUp p).ret.label
        all_goals
          rw [hl, hr] at hcomb
          simp only [NodeLabel.combine] at hcomb
          try exact absurd hcomb (by decide)
        by_cases hlt : i < mid
        · exact hl_all.mp hl i hlo hlt
        · exact hr_all.mp hr i (by omega) hhi
      · intro hall
        have hl : (l.labelBottomUp p).ret.label = .all :=
          hl_all.mpr fun i hlo hlt ↦ hall i hlo (hlt.trans h2)
        have hr : (r.labelBottomUp p).ret.label = .all :=
          hr_all.mpr fun i hge hhi ↦ hall i (h1.le.trans hge) hhi
        rw [hl, hr]; rfl
    · constructor
      · intro hcomb i hlo hhi
        cases hl : (l.labelBottomUp p).ret.label <;> cases hr : (r.labelBottomUp p).ret.label
        all_goals
          rw [hl, hr] at hcomb
          simp only [NodeLabel.combine] at hcomb
          try exact absurd hcomb (by decide)
        by_cases hlt : i < mid
        · exact hl_none.mp hl i hlo hlt
        · exact hr_none.mp hr i (by omega) hhi
      · intro hnone
        have hl : (l.labelBottomUp p).ret.label = .none :=
          hl_none.mpr fun i hlo hlt ↦ hnone i hlo (hlt.trans h2)
        have hr : (r.labelBottomUp p).ret.label = .none :=
          hr_none.mpr fun i hge hhi ↦ hnone i (h1.le.trans hge) hhi
        rw [hl, hr]; rfl

/-- Exact unfolding of `maximalNodes` at a leaf. -/
theorem IntervalTree.maximalNodes_leaf (a : ℕ) (p : ℕ → Bool) :
    (IntervalTree.leaf a).maximalNodes p = if p a then [(a, a + 1)] else [] := by
  cases hpa : p a <;>
    simp [maximalNodes, maximalNodesTimeM, labelBottomUp, LabeledTree.collectMaximal, hpa]

/-- Exact unfolding of `maximalNodes` at an internal node. -/
theorem IntervalTree.maximalNodes_node {lo mid hi : ℕ} {l r : IntervalTree}
    (ht : (IntervalTree.node lo mid hi l r).WellFormed) (p : ℕ → Bool) :
    (IntervalTree.node lo mid hi l r).maximalNodes p =
      if (∀ i, lo ≤ i → i < hi → p i = true) then [(lo, hi)]
      else if (∀ i, lo ≤ i → i < hi → p i = false) then []
      else l.maximalNodes p ++ r.maximalNodes p := by
  have ⟨hall, hnone⟩ := labelBottomUp_spec ht p
  rw [labelBottomUp_node_label] at hall hnone
  simp only [IntervalTree.lo, IntervalTree.hi] at hall hnone
  have hunf : (IntervalTree.node lo mid hi l r).maximalNodes p =
      match (l.labelBottomUp p).ret.label.combine (r.labelBottomUp p).ret.label with
      | .all => [(lo, hi)]
      | .none => []
      | .some => l.maximalNodes p ++ r.maximalNodes p := by
    simp only [maximalNodes, maximalNodesTimeM, labelBottomUp, LabeledTree.collectMaximal,
      TimeM.ret_bind, TimeM.ret_pure]
    cases (l.labelBottomUp p).ret.label.combine (r.labelBottomUp p).ret.label <;> simp
  rw [hunf]
  cases hlbl : (l.labelBottomUp p).ret.label.combine (r.labelBottomUp p).ret.label
  · have hnt : ∀ i, lo ≤ i → i < hi → p i = false := hnone.mp hlbl
    have hna : ¬ ∀ i, lo ≤ i → i < hi → p i = true := by
      intro ha
      have h1 := ha lo le_rfl (by obtain ⟨h1, h2, _⟩ := ht; omega)
      have h2 := hnt lo le_rfl (by obtain ⟨h1, h2, _⟩ := ht; omega)
      simp [h1] at h2
    split_ifs; rfl
  · have ha : ∀ i, lo ≤ i → i < hi → p i = true := hall.mp hlbl
    split_ifs; rfl
  · have hna : ¬ ∀ i, lo ≤ i → i < hi → p i = true := fun ha ↦ by
      have h := hall.mpr ha; rw [hlbl] at h; cases h
    have hnn : ¬ ∀ i, lo ≤ i → i < hi → p i = false := fun hn ↦ by
      have h := hnone.mpr hn; rw [hlbl] at h; cases h
    split_ifs; rfl

/-- Every interval output by `maximalNodes` is an interval of `t.allIntervals`. -/
theorem IntervalTree.maximalNodes_subset_allIntervals {t : IntervalTree} (ht : t.WellFormed)
    (p : ℕ → Bool) : ∀ ab ∈ t.maximalNodes p, ab ∈ t.allIntervals := by
  induction t with
  | leaf a =>
    intro ab hab
    rw [maximalNodes_leaf] at hab
    split_ifs at hab with hpa
    · simpa [allIntervals] using hab
    · simp at hab
  | node lo mid hi l r ihl ihr =>
    have ⟨_, _, _, _, _, _, hlw, hrw⟩ := ht
    intro ab hab
    rw [maximalNodes_node ht] at hab
    split_ifs at hab
    · simp only [List.mem_singleton] at hab; subst hab; simp [allIntervals]
    · simp at hab
    · simp only [List.mem_append, allIntervals, List.mem_cons] at hab ⊢
      rcases hab with hl | hr
      · exact Or.inr (Or.inl (ihl hlw ab hl))
      · exact Or.inr (Or.inr (ihr hrw ab hr))

/-- Every interval output by `maximalNodes` is contained in `{i | p i = true}` and in
`[t.lo, t.hi)`. -/
theorem IntervalTree.maximalNodes_all_true {t : IntervalTree} (ht : t.WellFormed) (p : ℕ → Bool)
    {ab : ℕ × ℕ} (hab : ab ∈ t.maximalNodes p) :
    t.lo ≤ ab.1 ∧ ab.1 < ab.2 ∧ ab.2 ≤ t.hi ∧ ∀ i, ab.1 ≤ i → i < ab.2 → p i = true := by
  induction t with
  | leaf a =>
    rw [maximalNodes_leaf] at hab
    split_ifs at hab with hpa
    · simp only [List.mem_singleton] at hab; subst hab
      refine ⟨le_rfl, by omega, le_rfl, fun i h1 h2 ↦ ?_⟩
      have hi : i = a := by omega
      subst hi
      exact hpa
    · simp at hab
  | node lo mid hi l r ihl ihr =>
    have ⟨h1, h2, hll, hlh, hrl, hrh, hlw, hrw⟩ := ht
    rw [maximalNodes_node ht] at hab
    split_ifs at hab with hall hnone
    · simp only [List.mem_singleton] at hab; subst hab
      exact ⟨le_rfl, by omega, le_rfl, hall⟩
    · simp at hab
    · simp only [List.mem_append] at hab
      rcases hab with hl | hr
      · have h := ihl hlw hl; rw [hll, hlh] at h
        exact ⟨h.1, h.2.1, h.2.2.1.trans h2.le, h.2.2.2⟩
      · have h := ihr hrw hr; rw [hrl, hrh] at h
        exact ⟨h1.le.trans h.1, h.2.1, h.2.2.1, h.2.2.2⟩

private lemma IntervalTree.maximalNodes_eq_nil_of_all_false {t : IntervalTree} (ht : t.WellFormed)
    (p : ℕ → Bool) (hfalse : ∀ i, t.lo ≤ i → i < t.hi → p i = false) :
    t.maximalNodes p = [] := by
  by_contra hne
  obtain ⟨ab, hab⟩ := List.exists_mem_of_ne_nil _ hne
  have hsub := maximalNodes_all_true ht p hab
  have hpt := hsub.2.2.2 ab.1 le_rfl hsub.2.1
  have hpf := hfalse ab.1 hsub.1 (lt_of_lt_of_le hsub.2.1 hsub.2.2.1)
  simp [hpt] at hpf

private lemma IntervalTree.maximalNodes_length_eq_one_of_all_true {t : IntervalTree}
    (ht : t.WellFormed) (p : ℕ → Bool) (htrue : ∀ i, t.lo ≤ i → i < t.hi → p i = true) :
    (t.maximalNodes p).length = 1 := by
  cases t with
  | leaf a =>
    have hpa : p a = true := htrue a le_rfl (by simp [hi])
    simp [maximalNodes_leaf, hpa]
  | node lo mid hi l r =>
    rw [maximalNodes_node ht]
    simp only [IntervalTree.lo, IntervalTree.hi] at htrue
    split_ifs; rfl

/-- Partition property: for every `i ∈ [t.lo, t.hi)`, `i` belongs to **exactly one** interval in
`t.maximalNodes p` if `p i = true`, and `0` intervals if `p i = false`. -/
theorem IntervalTree.countP_mem_maximalNodes {t : IntervalTree} (ht : t.WellFormed) (p : ℕ → Bool)
    {i : ℕ} (hlo : t.lo ≤ i) (hhi : i < t.hi) :
    (t.maximalNodes p).countP (fun ab ↦ decide (ab.1 ≤ i ∧ i < ab.2)) = if p i then 1 else 0 := by
  induction t with
  | leaf a =>
    simp only [IntervalTree.lo, IntervalTree.hi] at hlo hhi
    have hia : i = a := by omega
    subst hia
    rw [maximalNodes_leaf]
    cases p i <;> simp
  | node lo mid hi l r ihl ihr =>
    have ⟨h1, h2, hll, hlh, hrl, hrh, hlw, hrw⟩ := ht
    simp only [IntervalTree.lo, IntervalTree.hi] at hlo hhi
    rw [maximalNodes_node ht]
    by_cases hall : ∀ j, lo ≤ j → j < hi → p j = true
    · have hite : (if ∀ j, lo ≤ j → j < hi → p j = true then [(lo, hi)]
          else if ∀ j, lo ≤ j → j < hi → p j = false then []
          else l.maximalNodes p ++ r.maximalNodes p) = [(lo, hi)] := by
        split_ifs; rfl
      rw [hite]
      simp [hall i hlo hhi, hlo, hhi]
    · by_cases hnone : ∀ j, lo ≤ j → j < hi → p j = false
      · have hite : (if ∀ j, lo ≤ j → j < hi → p j = true then [(lo, hi)]
            else if ∀ j, lo ≤ j → j < hi → p j = false then []
            else l.maximalNodes p ++ r.maximalNodes p) = [] := by
          split_ifs; rfl
        rw [hite]
        simp [hnone i hlo hhi]
      · have hite : (if ∀ j, lo ≤ j → j < hi → p j = true then [(lo, hi)]
            else if ∀ j, lo ≤ j → j < hi → p j = false then []
            else l.maximalNodes p ++ r.maximalNodes p) =
            l.maximalNodes p ++ r.maximalNodes p := by
          split_ifs; rfl
        rw [hite, List.countP_append]
        by_cases hlt : i < mid
        · have hr0 : (r.maximalNodes p).countP (fun ab ↦ decide (ab.1 ≤ i ∧ i < ab.2)) = 0 := by
            rw [List.countP_eq_zero]
            intro ab hab hmem
            have hsub := maximalNodes_all_true hrw p hab
            rw [hrl] at hsub
            have := of_decide_eq_true hmem
            omega
          rw [hr0, Nat.add_zero]
          exact ihl hlw (hll ▸ hlo) (hlh ▸ hlt)
        · have hl0 : (l.maximalNodes p).countP (fun ab ↦ decide (ab.1 ≤ i ∧ i < ab.2)) = 0 := by
            rw [List.countP_eq_zero]
            intro ab hab hmem
            have hsub := maximalNodes_all_true hlw p hab
            rw [hlh] at hsub
            have := of_decide_eq_true hmem
            omega
          rw [hl0, Nat.zero_add]
          exact ihr hrw (hrl ▸ (by omega)) (hrh ▸ hhi)

/-- `maximalNodes` has no duplicates. -/
theorem IntervalTree.maximalNodes_nodup {t : IntervalTree} (ht : t.WellFormed) (p : ℕ → Bool) :
    (t.maximalNodes p).Nodup := by
  induction t with
  | leaf a => rw [maximalNodes_leaf]; split_ifs <;> simp
  | node lo mid hi l r ihl ihr =>
    have ⟨h1, h2, hll, hlh, hrl, hrh, hlw, hrw⟩ := ht
    rw [maximalNodes_node ht]
    split_ifs
    · simp
    · simp
    · rw [List.nodup_append]
      refine ⟨ihl hlw, ihr hrw, fun ab₁ hl ab₂ hr hEq ↦ ?_⟩
      subst hEq
      have hL := maximalNodes_all_true hlw p hl; rw [hlh] at hL
      have hR := maximalNodes_all_true hrw p hr; rw [hrl] at hR
      omega

/-- If `p` is `false` at some point in `[t.lo, t.hi)`, then every interval in `t.maximalNodes p`
is a **proper** (non-root) interval of `t`. -/
theorem IntervalTree.maximalNodes_subset_properIntervals {t : IntervalTree} (ht : t.WellFormed)
    (p : ℕ → Bool) {j : ℕ} (hj1 : t.lo ≤ j) (hj2 : j < t.hi) (hfalse : p j = false) :
    ∀ ab ∈ t.maximalNodes p, ab ∈ t.properIntervals := by
  cases t with
  | leaf a =>
    simp only [IntervalTree.lo, IntervalTree.hi] at hj1 hj2
    have hja : j = a := by omega
    subst hja
    intro ab hab
    rw [maximalNodes_leaf, hfalse] at hab
    simp at hab
  | node lo mid hi l r =>
    have ⟨_, _, _, _, _, _, hlw, hrw⟩ := ht
    intro ab hab
    rw [maximalNodes_node ht] at hab
    have hna : ¬ ∀ i, lo ≤ i → i < hi → p i = true := fun hall ↦ by
      have := hall j hj1 hj2; simp [hfalse] at this
    simp only [hna, ↓reduceIte] at hab
    split_ifs at hab
    · simp at hab
    · simp only [List.mem_append, properIntervals] at hab ⊢
      rcases hab with hl | hr
      · exact Or.inl (maximalNodes_subset_allIntervals hlw p ab hl)
      · exact Or.inr (maximalNodes_subset_allIntervals hrw p ab hr)

/-- Prefix bound: if `p` agrees with `[t.lo, b)` on `[t.lo, t.hi)` with `b < t.hi`, then
`(t.maximalNodes p).length ≤ t.height`. -/
theorem IntervalTree.maximalNodes_prefix_length_le {t : IntervalTree} (ht : t.WellFormed)
    (p : ℕ → Bool) (b : ℕ) (hb : b < t.hi)
    (hp : ∀ i, t.lo ≤ i → i < t.hi → (p i = true ↔ i < b)) :
    (t.maximalNodes p).length ≤ t.height := by
  induction t with
  | leaf a =>
    simp only [IntervalTree.lo, IntervalTree.hi] at hb hp
    have hpa : p a = false := Bool.eq_false_iff.mpr fun h ↦ by
      have := (hp a le_rfl (by omega)).mp h; omega
    simp [maximalNodes_leaf, hpa, height]
  | node lo mid hi l r ihl ihr =>
    have ⟨h1, h2, hll, hlh, hrl, hrh, hlw, hrw⟩ := ht
    simp only [IntervalTree.lo, IntervalTree.hi] at hb hp
    rw [maximalNodes_node ht]
    by_cases hblo : b ≤ lo
    · have hnone : ∀ i, lo ≤ i → i < hi → p i = false := fun i hi1 hi2 ↦
        Bool.eq_false_iff.mpr fun h ↦ by have := (hp i hi1 hi2).mp h; omega
      have hna : ¬ ∀ i, lo ≤ i → i < hi → p i = true := fun hall ↦ by
        have hpf := hnone lo le_rfl (by omega)
        have hpt := hall lo le_rfl (by omega)
        simp [hpt] at hpf
      split_ifs
      exact Nat.zero_le _
    · push Not at hblo
      have hna : ¬ ∀ i, lo ≤ i → i < hi → p i = true := fun hall ↦ by
        have := (hp b hblo.le hb).mp (hall b hblo.le hb); omega
      simp only [hna, ↓reduceIte]
      split_ifs with hnone
      · simp
      · rw [List.length_append]
        by_cases hbm : b < mid
        · have hr0 : r.maximalNodes p = [] :=
            maximalNodes_eq_nil_of_all_false hrw p fun i hi1 hi2 ↦
              Bool.eq_false_iff.mpr fun h ↦ by
                have := (hp i (h1.le.trans (hrl ▸ hi1)) (hrh ▸ hi2)).mp h
                rw [hrl] at hi1; omega
          rw [hr0, List.length_nil, Nat.add_zero]
          have hl := ihl hlw (hlh ▸ hbm) (fun i hi1 hi2 ↦ hp i (hll ▸ hi1) ((hlh ▸ hi2).trans h2))
          simp only [height]; omega
        · have hl1 : (l.maximalNodes p).length = 1 :=
            maximalNodes_length_eq_one_of_all_true hlw p fun i hi1 hi2 ↦ by
              rw [hll] at hi1; rw [hlh] at hi2
              exact (hp i hi1 (hi2.trans h2)).mpr (by omega)
          by_cases hbmeq : b = mid
          · have hr0 : r.maximalNodes p = [] :=
              maximalNodes_eq_nil_of_all_false hrw p fun i hi1 hi2 ↦
                Bool.eq_false_iff.mpr fun h ↦ by
                  have := (hp i (h1.le.trans (hrl ▸ hi1)) (hrh ▸ hi2)).mp h
                  rw [hrl] at hi1; omega
            rw [hr0, hl1]; simp [height]
          · have hr := ihr hrw (hrh ▸ hb)
              (fun i hi1 hi2 ↦ hp i (h1.le.trans (hrl ▸ hi1)) (hrh ▸ hi2))
            rw [hl1]; simp only [height]; omega

/-- Suffix bound: if `p` agrees with `[a, t.hi)` on `[t.lo, t.hi)` with `t.lo < a`, then
`(t.maximalNodes p).length ≤ t.height`. -/
theorem IntervalTree.maximalNodes_suffix_length_le {t : IntervalTree} (ht : t.WellFormed)
    (p : ℕ → Bool) (a : ℕ) (ha : t.lo < a)
    (hp : ∀ i, t.lo ≤ i → i < t.hi → (p i = true ↔ a ≤ i)) :
    (t.maximalNodes p).length ≤ t.height := by
  induction t with
  | leaf x =>
    simp only [IntervalTree.lo, IntervalTree.hi] at ha hp
    have hpx : p x = false := Bool.eq_false_iff.mpr fun h ↦ by
      have := (hp x le_rfl (by omega)).mp h; omega
    simp [maximalNodes_leaf, hpx, height]
  | node lo mid hi l r ihl ihr =>
    have ⟨h1, h2, hll, hlh, hrl, hrh, hlw, hrw⟩ := ht
    simp only [IntervalTree.lo, IntervalTree.hi] at ha hp
    rw [maximalNodes_node ht]
    have hna : ¬ ∀ i, lo ≤ i → i < hi → p i = true := fun hall ↦ by
      have := (hp lo le_rfl (by omega)).mp (hall lo le_rfl (by omega)); omega
    simp only [hna, ↓reduceIte]
    split_ifs with hnone
    · simp
    · rw [List.length_append]
      by_cases ham : mid < a
      · have hl0 : l.maximalNodes p = [] :=
          maximalNodes_eq_nil_of_all_false hlw p fun i hi1 hi2 ↦
            Bool.eq_false_iff.mpr fun h ↦ by
              have := (hp i (hll ▸ hi1) ((hlh ▸ hi2).trans h2)).mp h
              rw [hlh] at hi2; omega
        rw [hl0, List.length_nil, Nat.zero_add]
        have hr := ihr hrw (hrl ▸ ham) (fun i hi1 hi2 ↦ hp i (h1.le.trans (hrl ▸ hi1)) (hrh ▸ hi2))
        simp only [height]; omega
      · have hr1 : (r.maximalNodes p).length = 1 :=
          maximalNodes_length_eq_one_of_all_true hrw p fun i hi1 hi2 ↦ by
            rw [hrl] at hi1; rw [hrh] at hi2
            exact (hp i (h1.le.trans hi1) hi2).mpr (by omega)
        by_cases hameq : a = mid
        · have hl0 : l.maximalNodes p = [] :=
            maximalNodes_eq_nil_of_all_false hlw p fun i hi1 hi2 ↦
              Bool.eq_false_iff.mpr fun h ↦ by
                have := (hp i (hll ▸ hi1) ((hlh ▸ hi2).trans h2)).mp h
                rw [hlh] at hi2; omega
          rw [hl0, hr1]; simp [height]
        · have hl := ihl hlw (hll ▸ ha)
            (fun i hi1 hi2 ↦ hp i (hll ▸ hi1) ((hlh ▸ hi2).trans h2))
          rw [hr1]; simp only [height]; omega

/-- Single-interval bound: any proper subinterval `[a, b)` of `[t.lo, t.hi)` decomposes into at
most `2 * t.height` maximal dyadic intervals of `t` (repairs the factor-of-2 slip in
`main.tex:348`). -/
theorem IntervalTree.maximalNodes_interval_length_le {t : IntervalTree} (ht : t.WellFormed)
    (p : ℕ → Bool) (a b : ℕ) (hproper : t.lo < a ∨ b < t.hi)
    (hp : ∀ i, t.lo ≤ i → i < t.hi → (p i = true ↔ a ≤ i ∧ i < b)) :
    (t.maximalNodes p).length ≤ 2 * t.height := by
  induction t with
  | leaf x =>
    simp only [IntervalTree.lo, IntervalTree.hi] at hproper hp
    have hpx : p x = false := Bool.eq_false_iff.mpr fun h ↦ by
      have := (hp x le_rfl (by omega)).mp h; omega
    simp [maximalNodes_leaf, hpx, height]
  | node lo mid hi l r ihl ihr =>
    have ⟨h1, h2, hll, hlh, hrl, hrh, hlw, hrw⟩ := ht
    simp only [IntervalTree.lo, IntervalTree.hi] at hproper hp
    rw [maximalNodes_node ht]
    have hna : ¬ ∀ i, lo ≤ i → i < hi → p i = true := fun hall ↦ by
      rcases hproper with hlt | hlt
      · have := (hp lo le_rfl (by omega)).mp (hall lo le_rfl (by omega)); omega
      · by_cases hblo : b ≤ lo
        · have := (hp lo le_rfl (by omega)).mp (hall lo le_rfl (by omega)); omega
        · have := (hp b (by omega) hlt).mp (hall b (by omega) hlt); omega
    simp only [hna, ↓reduceIte]
    split_ifs with hnone
    · simp
    · rw [List.length_append]
      by_cases hbm : b ≤ mid
      · have hr0 : r.maximalNodes p = [] :=
          maximalNodes_eq_nil_of_all_false hrw p fun i hi1 hi2 ↦
            Bool.eq_false_iff.mpr fun h ↦ by
              have := (hp i (h1.le.trans (hrl ▸ hi1)) (hrh ▸ hi2)).mp h
              rw [hrl] at hi1; omega
        rw [hr0, List.length_nil, Nat.add_zero]
        by_cases hlfull : a ≤ lo ∧ b = mid
        · have hl1 : (l.maximalNodes p).length = 1 :=
            maximalNodes_length_eq_one_of_all_true hlw p fun i hi1 hi2 ↦ by
              rw [hll] at hi1; rw [hlh] at hi2
              exact (hp i hi1 (hi2.trans h2)).mpr ⟨by omega, by omega⟩
          rw [hl1]; simp only [height]; omega
        · have hpropL : l.lo < a ∨ b < l.hi := by rw [hll, hlh]; omega
          have hl := ihl hlw hpropL (fun i hi1 hi2 ↦ hp i (hll ▸ hi1) ((hlh ▸ hi2).trans h2))
          simp only [height]; omega
      · by_cases ham : mid ≤ a
        · have hl0 : l.maximalNodes p = [] :=
            maximalNodes_eq_nil_of_all_false hlw p fun i hi1 hi2 ↦
              Bool.eq_false_iff.mpr fun h ↦ by
                have := (hp i (hll ▸ hi1) ((hlh ▸ hi2).trans h2)).mp h
                rw [hlh] at hi2; omega
          rw [hl0, List.length_nil, Nat.zero_add]
          by_cases hrfull : a = mid ∧ hi ≤ b
          · have hr1 : (r.maximalNodes p).length = 1 :=
              maximalNodes_length_eq_one_of_all_true hrw p fun i hi1 hi2 ↦ by
                rw [hrl] at hi1; rw [hrh] at hi2
                exact (hp i (h1.le.trans hi1) hi2).mpr ⟨by omega, by omega⟩
            rw [hr1]; simp only [height]; omega
          · have hpropR : r.lo < a ∨ b < r.hi := by rw [hrl, hrh]; omega
            have hr := ihr hrw hpropR
              (fun i hi1 hi2 ↦ hp i (h1.le.trans (hrl ▸ hi1)) (hrh ▸ hi2))
            simp only [height]; omega
        · have hl_le : (l.maximalNodes p).length ≤ l.height + 1 := by
            by_cases hal : lo < a
            · have := maximalNodes_suffix_length_le hlw p a (hll ▸ hal) fun i hi1 hi2 ↦ by
                rw [hp i (hll ▸ hi1) ((hlh ▸ hi2).trans h2)]
                have : i < mid := hlh ▸ hi2
                omega
              omega
            · have hl1 : (l.maximalNodes p).length = 1 :=
                maximalNodes_length_eq_one_of_all_true hlw p fun i hi1 hi2 ↦ by
                  rw [hll] at hi1; rw [hlh] at hi2
                  exact (hp i hi1 (hi2.trans h2)).mpr ⟨by omega, by omega⟩
              omega
          have hr_le : (r.maximalNodes p).length ≤ r.height + 1 := by
            by_cases hbh : b < hi
            · have := maximalNodes_prefix_length_le hrw p b (hrh ▸ hbh) fun i hi1 hi2 ↦ by
                rw [hp i (h1.le.trans (hrl ▸ hi1)) (hrh ▸ hi2)]
                have : mid ≤ i := hrl ▸ hi1
                omega
              omega
            · have hr1 : (r.maximalNodes p).length = 1 :=
                maximalNodes_length_eq_one_of_all_true hrw p fun i hi1 hi2 ↦ by
                  rw [hrl] at hi1; rw [hrh] at hi2
                  exact (hp i (h1.le.trans hi1) hi2).mpr ⟨by omega, by omega⟩
              omega
          simp only [height]
          omega

private theorem IntervalTree.mem_maximalNodes_of_le_of_eqOn {t : IntervalTree} (ht : t.WellFormed)
    (p q : ℕ → Bool) (hqp : ∀ i, t.lo ≤ i → i < t.hi → q i = true → p i = true)
    {ab : ℕ × ℕ} (hab : ab ∈ t.maximalNodes p)
    (heq : ∀ i, ab.1 ≤ i → i < ab.2 → q i = true) :
    ab ∈ t.maximalNodes q := by
  induction t with
  | leaf x =>
    rw [maximalNodes_leaf] at hab ⊢
    split_ifs at hab with hpx
    · simp only [List.mem_singleton] at hab; subst hab
      have hqx : q x = true := heq x le_rfl (by omega)
      simp [hqx]
    · simp at hab
  | node lo mid hi l r ihl ihr =>
    have ⟨h1, h2, hll, hlh, hrl, hrh, hlw, hrw⟩ := ht
    have hsub_all := maximalNodes_all_true ht p hab
    simp only [IntervalTree.lo, IntervalTree.hi] at hsub_all
    rw [maximalNodes_node ht p] at hab
    rw [maximalNodes_node ht q]
    split_ifs at hab with hpall hpnone
    · simp only [List.mem_singleton] at hab; subst hab
      dsimp only at heq
      split_ifs; simp
    · simp at hab
    · have hqna : ¬ ∀ i, lo ≤ i → i < hi → q i = true := fun hqa ↦
        hpall fun i hi1 hi2 ↦ hqp i hi1 hi2 (hqa i hi1 hi2)
      have hqnn : ¬ ∀ i, lo ≤ i → i < hi → q i = false := fun hqn ↦ by
        have h1' := heq ab.1 le_rfl hsub_all.2.1
        have h2' := hqn ab.1 hsub_all.1 (lt_of_lt_of_le hsub_all.2.1 hsub_all.2.2.1)
        simp [h1'] at h2'
      simp only [hqna, hqnn, ↓reduceIte, List.mem_append]
      simp only [List.mem_append] at hab
      rcases hab with hl | hr
      · exact Or.inl (ihl hlw
          (fun i hi1 hi2 hq ↦ hqp i (hll ▸ hi1) ((hlh ▸ hi2).trans h2) hq) hl)
      · exact Or.inr (ihr hrw
          (fun i hi1 hi2 hq ↦ hqp i (h1.le.trans (hrl ▸ hi1)) (hrh ▸ hi2) hq) hr)

/-- Multi-interval bound: if `p : Fin n → Bool` is `false` at some point in `Fin n` (so no
interval is all of `[0, n)`) and has `k = finIntervalCount (fun i ↦ p i = true)` maximal runs,
then `(IntervalTree.build 0 n).maximalNodes (fun i ↦ if h : i < n then p ⟨i, h⟩ else false)`
has length at most `2 * k * Nat.clog 2 n`. -/
theorem IntervalTree.maximalNodes_fin_length_le {n : ℕ} (hn : 0 < n) (p : Fin n → Bool)
    (hfalse : ∃ j : Fin n, p j = false) :
    ((IntervalTree.build 0 n).maximalNodes
        (fun i ↦ if h : i < n then p ⟨i, h⟩ else false)).length
      ≤ 2 * finIntervalCount (fun i : Fin n ↦ p i = true) * Nat.clog 2 n := by
  classical
  let t := IntervalTree.build 0 n
  have ht : t.WellFormed := IntervalTree.build_wellFormed hn
  have htlo : t.lo = 0 := IntervalTree.build_lo 0 n
  have hthi : t.hi = n := IntervalTree.build_hi hn
  have hth : t.height ≤ Nat.clog 2 n := by simpa using IntervalTree.build_height_le hn
  let pN : ℕ → Bool := fun i ↦ if h : i < n then p ⟨i, h⟩ else false
  let starts : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦
    p i = true ∧ ∀ h : 0 < i.1, ¬ p ⟨i.1 - 1, by omega⟩ = true
  have hstarts_card : starts.card = finIntervalCount (fun i : Fin n ↦ p i = true) :=
    (finIntervalCount_eq_card_filter (fun i : Fin n ↦ p i = true)).symm
  let endCand (s : Fin n) : Finset ℕ := (Finset.range (n + 1)).filter fun e ↦
    s.1 < e ∧ ∀ h : e < n, p ⟨e, h⟩ = false
  have hend_ne : ∀ s : Fin n, (endCand s).Nonempty := fun s ↦
    ⟨n, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), s.2, fun h ↦ absurd h (lt_irrefl _)⟩⟩
  let runEnd (s : Fin n) : ℕ := (endCand s).min' (hend_ne s)
  have hrunEnd_mem : ∀ s : Fin n, runEnd s ∈ endCand s := fun s ↦ Finset.min'_mem _ (hend_ne s)
  have hrunEnd_le : ∀ s : Fin n, runEnd s ≤ n := fun s ↦
    Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp (hrunEnd_mem s)).1)
  have hrunEnd_gt : ∀ s : Fin n, s.1 < runEnd s := fun s ↦
    (Finset.mem_filter.mp (hrunEnd_mem s)).2.1
  have hrunEnd_false : ∀ (s : Fin n) (h : runEnd s < n), p ⟨runEnd s, h⟩ = false := fun s h ↦
    (Finset.mem_filter.mp (hrunEnd_mem s)).2.2 h
  have hrun_true : ∀ s ∈ starts, ∀ i, s.1 ≤ i → i < runEnd s → pN i = true := by
    intro s hs i hi1 hi2
    have hi_lt : i < n := lt_of_lt_of_le hi2 (hrunEnd_le s)
    simp only [pN, hi_lt, ↓reduceDIte]
    by_cases his : i = s.1
    · exact (Fin.ext his : (⟨i, hi_lt⟩ : Fin n) = s) ▸ (Finset.mem_filter.mp hs).2.1
    · by_contra hnt
      have hpf : p ⟨i, hi_lt⟩ = false := Bool.eq_false_iff.mpr hnt
      have hi_mem : i ∈ endCand s := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), by omega, fun _ ↦ hpf⟩
      have hmin : runEnd s ≤ i := Finset.min'_le _ i hi_mem
      omega
  let q (s : Fin n) (i : ℕ) : Bool := decide (s.1 ≤ i ∧ i < runEnd s)
  have hq_len : ∀ s ∈ starts, (t.maximalNodes (q s)).length ≤ 2 * t.height := by
    intro s hs
    have hprop : t.lo < s.1 ∨ runEnd s < t.hi := by
      rw [htlo, hthi]
      by_contra hnot
      push Not at hnot
      obtain ⟨j, hj⟩ := hfalse
      have hj_true := hrun_true s hs j.1 (by omega) (by have := j.2; omega)
      simp only [pN, j.2, ↓reduceDIte] at hj_true
      simp [hj] at hj_true
    exact maximalNodes_interval_length_le ht (q s) s.1 (runEnd s) hprop (fun i _ _ ↦ by
      simp [q])
  have hsub_union : (t.maximalNodes pN).toFinset ⊆
      starts.biUnion (fun s ↦ (t.maximalNodes (q s)).toFinset) := by
    intro ab hab
    rw [List.mem_toFinset] at hab
    have hsub := maximalNodes_all_true ht pN hab
    rw [htlo, hthi] at hsub
    have ha_lt : ab.1 < n := lt_of_lt_of_le hsub.2.1 hsub.2.2.1
    have hpa : p ⟨ab.1, ha_lt⟩ = true := by
      have := hsub.2.2.2 ab.1 le_rfl hsub.2.1
      simpa [pN, ha_lt] using this
    let S : Finset ℕ := (Finset.range (ab.1 + 1)).filter fun a ↦
      ∀ k : Fin n, a ≤ k.1 → k.1 ≤ ab.1 → p k = true
    have haS : ab.1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      fun k h1 h2 ↦ (Fin.ext (by dsimp; omega) : k = ⟨ab.1, ha_lt⟩) ▸ hpa⟩
    let a := S.min' ⟨ab.1, haS⟩
    have ha_mem : a ∈ S := Finset.min'_mem S ⟨ab.1, haS⟩
    have ha_le : a ≤ ab.1 := Finset.min'_le S ab.1 haS
    have ha_lt_n : a < n := lt_of_le_of_lt ha_le ha_lt
    have ha_all : ∀ k : Fin n, a ≤ k.1 → k.1 ≤ ab.1 → p k = true :=
      (Finset.mem_filter.mp ha_mem).2
    let s : Fin n := ⟨a, ha_lt_n⟩
    have hs_mem : s ∈ starts := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_all s le_rfl ha_le, fun hpos hprev ↦ ?_⟩
      have hmem' : a - 1 ∈ S := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), fun k h1 h2 ↦ ?_⟩
        by_cases hka : k.1 = a - 1
        · exact (Fin.ext hka : k = ⟨a - 1, by omega⟩) ▸ hprev
        · exact ha_all k (by omega) h2
      have hmin' : a ≤ a - 1 := Finset.min'_le S (a - 1) hmem'
      have hpos' : 0 < a := hpos
      omega
    have hab2_le : ab.2 ≤ runEnd s := by
      by_contra hlt
      push Not at hlt
      have he_lt : runEnd s < n := lt_of_lt_of_le hlt hsub.2.2.1
      have he_false : p ⟨runEnd s, he_lt⟩ = false := hrunEnd_false s he_lt
      by_cases hle1 : runEnd s ≤ ab.1
      · have htrue := ha_all ⟨runEnd s, he_lt⟩ (hrunEnd_gt s).le hle1
        simp [he_false] at htrue
      · have htrue := hsub.2.2.2 (runEnd s) (by omega) hlt
        simp only [pN, he_lt, ↓reduceDIte] at htrue
        simp [he_false] at htrue
    refine Finset.mem_biUnion.mpr ⟨s, hs_mem, List.mem_toFinset.mpr ?_⟩
    refine mem_maximalNodes_of_le_of_eqOn ht pN (q s) ?_ hab ?_
    · intro i _ _ hqi
      have hqi' : s.1 ≤ i ∧ i < runEnd s := of_decide_eq_true hqi
      exact hrun_true s hs_mem i hqi'.1 hqi'.2
    · intro i hi1 hi2
      exact decide_eq_true ⟨ha_le.trans hi1, lt_of_lt_of_le hi2 hab2_le⟩
  calc (t.maximalNodes pN).length
      = (t.maximalNodes pN).toFinset.card :=
          (List.toFinset_card_of_nodup (maximalNodes_nodup ht pN)).symm
    _ ≤ (starts.biUnion (fun s ↦ (t.maximalNodes (q s)).toFinset)).card :=
        Finset.card_le_card hsub_union
    _ ≤ ∑ s ∈ starts, (t.maximalNodes (q s)).toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ s ∈ starts, (t.maximalNodes (q s)).length :=
        Finset.sum_le_sum fun s _ ↦ List.toFinset_card_le _
    _ ≤ ∑ _s ∈ starts, (2 * t.height) := Finset.sum_le_sum hq_len
    _ = starts.card * (2 * t.height) := by simp
    _ = 2 * finIntervalCount (fun i : Fin n ↦ p i = true) * t.height := by
        rw [hstarts_card]; ring
    _ ≤ 2 * finIntervalCount (fun i : Fin n ↦ p i = true) * Nat.clog 2 n :=
        Nat.mul_le_mul_left _ hth

/-! ### 3. Counterexample to the Intermediate Dyadic-Interval Claim (`main.tex:348`) -/

/-- Counterexample refuting the intermediate claim in the proof of Lemma `lem:bipbc_from_cont`
(`main.tex:348`) that every interval decomposes into at most `⌈log₂ n⌉` maximal dyadic intervals
(at most one per level). For `n = 16` (`⌈log₂ 16⌉ = 4`), the single interval `[1, 14]` decomposes
into `6` maximal dyadic intervals `[(1, 2), (2, 4), (4, 8), (8, 12), (12, 14), (14, 15)]`, with
two nodes at each of levels `2, 3, 4`. -/
theorem dyadic_interval_decomp_counterexample_sixteen :
    let p : Fin 16 → Bool := fun i ↦ decide (1 ≤ i.1 ∧ i.1 < 15)
    let pN : ℕ → Bool := fun i ↦ decide (1 ≤ i ∧ i < 15)
    finIntervalCount (fun i : Fin 16 ↦ p i = true) = 1 ∧
      (IntervalTree.build 0 16).maximalNodes pN =
        [(1, 2), (2, 4), (4, 8), (8, 12), (12, 14), (14, 15)] ∧
      Nat.clog 2 16 < ((IntervalTree.build 0 16).maximalNodes pN).length := by
  have h1 : finIntervalCount (fun i : Fin 16 ↦ decide (1 ≤ i.1 ∧ i.1 < 15) = true) = 1 := by
    rw [finIntervalCount_eq_card_filter]
    have hcard : (Finset.univ.filter fun i : Fin 16 ↦
        (decide (1 ≤ i.1 ∧ i.1 < 15) = true) ∧
          ∀ h : 0 < i.1, ¬ decide (1 ≤ (⟨i.1 - 1, by omega⟩ : Fin 16).1 ∧
            (⟨i.1 - 1, by omega⟩ : Fin 16).1 < 15) = true) = {(1 : Fin 16)} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        decide_eq_true_eq]
      constructor
      · rintro ⟨⟨hlo, _⟩, hprev⟩
        by_contra hne
        have hgt : 1 < i.1 := by
          have : i.1 ≠ 1 := fun h ↦ hne (Fin.ext h)
          omega
        exact hprev (by omega) ⟨by omega, by omega⟩
      · rintro rfl
        exact ⟨⟨by omega, by omega⟩, fun _ h ↦ by omega⟩
    rw [hcard]
    simp
  have h2 : (IntervalTree.build 0 16).maximalNodes (fun i ↦ decide (1 ≤ i ∧ i < 15)) =
      [(1, 2), (2, 4), (4, 8), (8, 12), (12, 14), (14, 15)] := by
    rw [IntervalTree.build_eq_buildFuel (fuel := 16) (by omega)]
    decide
  have h3 : Nat.clog 2 16 = 4 := by decide
  refine ⟨h1, h2, ?_⟩
  rw [h2, h3]
  decide

end IntervalTree

end Papers.arxiv_2606_09785
