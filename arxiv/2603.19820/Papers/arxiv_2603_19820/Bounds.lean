module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elvio G. Amparore, "Range-Based Set
   Reconciliation via Range-Summarizable Order-Statistics Stores", arXiv:2603.19820,
   https://arxiv.org/abs/2603.19820. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_19820.AugBPlusTreeUpdate
public import Papers.arxiv_2603_19820.Reconciliation
import Mathlib.Tactic.Ring

/-!
# Execution-Sensitive Local Cost Bounds (Appendix B)

Formalization of Appendix B (`sec:bounds`) of Elvio G. Amparore, *"Range-Based Set Reconciliation
via Range-Summarizable Order-Statistics Stores"* (`arXiv:2603.19820`).

## Main definitions

- `ReconTree.numInternalFor`, `ReconTree.numSkipLeavesFor`, `ReconTree.numIdListLeavesFor`,
  `ReconTree.numLeavesFor`, `ReconTree.totalEnumeratedFor`: per-peer reconciliation-tree counters.
- `ReconTree.peerResponderCost`, `ReconTree.totalResponderCost`: responder-side local work summed
  over a reconciliation tree.
- `sortedSymmDiffM`: linear-time two-pointer sorted-list merge computing the symmetric difference.
- `ReconTree.receiverIdListCost`, `ReconTree.totalReceiverEnumerated`,
  `ReconTree.bilateralLocalCost`: receiver-side and full bilateral local work (Remark B.4).
- `ReconRun`: bundled valid two-peer reconciliation execution over `augBPlusTreeTimedRSOS`.

## Main results

- `lemma_B_2_skip`, `lemma_B_2_idList`, `lemma_B_2_split` and
  `lemma_B_2_skip_isBigO`, `lemma_B_2_idList_isBigO`, `lemma_B_2_split_isBigO`:
  Lemma B.2 (`lem:single-step-cost`) — single responder step costs `O(h)` (`Skip`),
  `O(h + k)` (`IdList`), and `O(b h)` (`Split`).
- `theorem_B_3_peer_exact`, `theorem_B_3_total_exact`, `theorem_B_3_simplified_exact`,
  `theorem_B_3_bQh_exact`, `theorem_B_3_bounded_threshold_exact`, and `CostIsBigO` theorems
  `theorem_B_3_main_isBigO`, `theorem_B_3_simplified_isBigO`, `theorem_B_3_fixed_b_isBigO`,
  `theorem_B_3_bounded_threshold_isBigO`: Theorem B.3 (`thm:execution-sensitive-cost`) and its
  fixed-`b` and bounded-threshold (`eq:qh-bound`) simplifications.
- `remark_B_4_bilateral_exact`, `remark_B_4_bilateral_isBigO`: Remark B.4 bilateral local work
  including receiver-side `IdList` enumeration and sorted merge.

## References

- E. G. Amparore, *Range-Based Set Reconciliation via Range-Summarizable Order-Statistics Stores*,
  arXiv:2603.19820 (2026), Appendix B (Lemma B.2, Theorem B.3, Remark B.4).
-/

public section

universe u v

namespace Papers.arxiv_2603_19820

open Cslib (CostIsBigO)
open Cslib.Algorithms.Lean

/-! ### Lemma B.2 (`lem:single-step-cost`): Cost of one responder step -/

section LemmaB2

variable {α : Type} {M : Type u} {F : Type v}
  [LinearOrder α] [AddMonoid M] [DecidableEq F]

/-- Lemma B.2, part 1 (`lem:single-step-cost`, `Skip` case): a `Skip` answer on an
aggregate-augmented B+-tree of minimum degree `t_deg ≥ 2` and height `h` costs at most
`13 * t_deg * h` ticks (`O(h)` for fixed page size `B = 2 * t_deg`). -/
theorem lemma_B_2_skip {t_deg : ℕ} (ht : 2 ≤ t_deg) (φ : α → M)
    {s : AugBPlusStore α M} (hs : AugBPlusTree.StoreInv t_deg φ s)
    (fp : RangeAggregate M → F) (l u : Bound α) (fY : F) (b t_thr : ℕ)
    (hskip : (respondM (augBPlusTreeTimedRSOS t_deg ht φ) s fp l u fY b t_thr).ret =
      Response.skip l u) :
    (respondM (augBPlusTreeTimedRSOS t_deg ht φ) s fp l u fY b t_thr).time ≤
      13 * t_deg * s.tree.height := by
  have hagg := (theorem_5_2_exact ht φ hs).2.2.2.1 l u
  have h1 := time_respondM_le_skip (augBPlusTreeTimedRSOS t_deg ht φ) s fp l u fY b t_thr
    (12 * t_deg * s.tree.height) hskip hagg
  have hh : 1 ≤ s.tree.height := s.tree.height_pos
  have hmul : 1 ≤ t_deg * s.tree.height := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hring : 13 * t_deg * s.tree.height = 12 * t_deg * s.tree.height + t_deg * s.tree.height := by
    ring
  omega

/-- Lemma B.2, part 2 (`lem:single-step-cost`, `IdList` case): an `IdList` answer returning
`items` costs at most `25 * t_deg * h + 6 * items.length` ticks (`O(h + k)` for fixed page size
`B = 2 * t_deg`, where `k = |S ∩ [l, u)| = items.length`). -/
theorem lemma_B_2_idList {t_deg : ℕ} (ht : 2 ≤ t_deg) (φ : α → M)
    {s : AugBPlusStore α M} (hs : AugBPlusTree.StoreInv t_deg φ s)
    (fp : RangeAggregate M → F) (l u : Bound α) (fY : F) (b t_thr : ℕ) {items : List α}
    (hid : (respondM (augBPlusTreeTimedRSOS t_deg ht φ) s fp l u fY b t_thr).ret =
      Response.idList l u items) :
    items.length = (rangeSlice s.tree.toFinset l u).card ∧
      (respondM (augBPlusTreeTimedRSOS t_deg ht φ) s fp l u fY b t_thr).time ≤
        25 * t_deg * s.tree.height + 6 * items.length := by
  have hresp : respond (augBPlusTreeRSOS t_deg ht φ) s fp l u fY b t_thr =
      Response.idList l u items := by
    simpa only [ret_respondM] using hid
  have hspec := respond_eq_idList_spec (augBPlusTreeRSOS t_deg ht φ) hs fp l u fY b t_thr hresp
  have hlen : items.length = (rangeSlice s.tree.toFinset l u).card := by
    rw [hspec.1]
    exact Finset.length_sort (s := rangeSlice s.tree.toFinset l u) (· ≤ ·)
  have hagg := (theorem_5_2_exact ht φ hs).2.2.2.1 l u
  have henum := (theorem_5_2_exact ht φ hs).2.2.2.2.1 l u
  have h1 := time_respondM_le_idList (augBPlusTreeTimedRSOS t_deg ht φ) s fp l u fY b t_thr
    (12 * t_deg * s.tree.height)
    (12 * t_deg * s.tree.height + 6 * (rangeSlice s.tree.toFinset l u).card)
    hid hagg henum
  have hh : 1 ≤ s.tree.height := s.tree.height_pos
  have hmul : 1 ≤ t_deg * s.tree.height := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hring : 25 * t_deg * s.tree.height =
      12 * t_deg * s.tree.height + 12 * t_deg * s.tree.height + t_deg * s.tree.height := by ring
  exact ⟨hlen, by omega⟩

/-- Lemma B.2, part 3 (`lem:single-step-cost`, `Split` case): a `Split` answer with branching
factor `b ≥ 1` on `[l, u)` (`l ≤ u`) costs at most `44 * t_deg * b * h` ticks (`O(b h)` for fixed
page size `B = 2 * t_deg`). -/
theorem lemma_B_2_split {t_deg : ℕ} (ht : 2 ≤ t_deg) (φ : α → M)
    {s : AugBPlusStore α M} (hs : AugBPlusTree.StoreInv t_deg φ s)
    (fp : RangeAggregate M → F) {l u : Bound α} (hlu : l ≤ u) (fY : F)
    {b t_thr : ℕ} (hb : 1 ≤ b) {children : List (Bound α × Bound α × F)}
    (hsplit : (respondM (augBPlusTreeTimedRSOS t_deg ht φ) s fp l u fY b t_thr).ret =
      Response.split children) :
    (respondM (augBPlusTreeTimedRSOS t_deg ht φ) s fp l u fY b t_thr).time ≤
      44 * t_deg * b * s.tree.height := by
  have hex := theorem_5_2_exact ht φ hs
  have h1 := time_respondM_le_split (augBPlusTreeTimedRSOS t_deg ht φ) hs fp hlu fY hb hsplit
    hex.2.2.2.1 (hex.2.1 l) hex.2.2.1
  have hh : 1 ≤ s.tree.height := s.tree.height_pos
  set X := t_deg * b * s.tree.height
  set Y := t_deg * s.tree.height
  have htbh : 2 * b ≤ X := by
    calc 2 * b ≤ t_deg * b := Nat.mul_le_mul_right b ht
      _ ≤ (t_deg * b) * s.tree.height := Nat.le_mul_of_pos_right _ hh
  have hth_le : Y ≤ X := by
    have : t_deg * 1 * s.tree.height ≤ t_deg * b * s.tree.height :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left t_deg hb)
    simpa [X, Y] using this
  have hsub : 4 * t_deg * s.tree.height + (b - 1) * (4 * t_deg * s.tree.height) = 4 * X := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
    simp only [Nat.succ_sub_one, Nat.succ_eq_add_one, X]
    ring
  have hring1 : (b + 2) * (12 * t_deg * s.tree.height) = 12 * X + 24 * Y := by
    dsimp only [X, Y]; ring
  have hring2 : 44 * t_deg * b * s.tree.height = 44 * X := by
    dsimp only [X]; ring
  omega

end LemmaB2

/-- Bundled single-step `Skip` query instance for `Cslib.CostIsBigO`. -/
structure SkipStepInput (α : Type) (M : Type u) (F : Type v)
    [LinearOrder α] [AddMonoid M] [DecidableEq F]
    (t_deg : ℕ) (ht : 2 ≤ t_deg) (φ : α → M) (fp : RangeAggregate M → F) where
  /-- Responder store state. -/
  store : WFStore t_deg φ
  /-- Lower query bound. -/
  l : Bound α
  /-- Upper query bound. -/
  u : Bound α
  /-- Peer comparison value. -/
  fY : F
  /-- Branching factor. -/
  b : ℕ
  /-- Threshold. -/
  t_thr : ℕ
  /-- The responder returns `Skip`. -/
  isSkip : (respondM (augBPlusTreeTimedRSOS t_deg ht φ) store.1 fp l u fY b t_thr).ret =
    Response.skip l u

/-- Bundled single-step `IdList` query instance for `Cslib.CostIsBigO`. -/
structure IdListStepInput (α : Type) (M : Type u) (F : Type v)
    [LinearOrder α] [AddMonoid M] [DecidableEq F]
    (t_deg : ℕ) (ht : 2 ≤ t_deg) (φ : α → M) (fp : RangeAggregate M → F) where
  /-- Responder store state. -/
  store : WFStore t_deg φ
  /-- Lower query bound. -/
  l : Bound α
  /-- Upper query bound. -/
  u : Bound α
  /-- Peer comparison value. -/
  fY : F
  /-- Branching factor. -/
  b : ℕ
  /-- Threshold. -/
  t_thr : ℕ
  /-- Returned items. -/
  items : List α
  /-- The responder returns `IdList`. -/
  isIdList : (respondM (augBPlusTreeTimedRSOS t_deg ht φ) store.1 fp l u fY b t_thr).ret =
    Response.idList l u items

/-- Bundled single-step `Split` query instance for `Cslib.CostIsBigO`. -/
structure SplitStepInput (α : Type) (M : Type u) (F : Type v)
    [LinearOrder α] [AddMonoid M] [DecidableEq F]
    (t_deg : ℕ) (ht : 2 ≤ t_deg) (φ : α → M) (fp : RangeAggregate M → F) where
  /-- Responder store state. -/
  store : WFStore t_deg φ
  /-- Lower query bound. -/
  l : Bound α
  /-- Upper query bound. -/
  u : Bound α
  /-- Valid interval ordering `l ≤ u`. -/
  hlu : l ≤ u
  /-- Peer comparison value. -/
  fY : F
  /-- Branching factor. -/
  b : ℕ
  /-- `1 ≤ b`. -/
  hb : 1 ≤ b
  /-- Threshold. -/
  t_thr : ℕ
  /-- Returned child summaries. -/
  children : List (Bound α × Bound α × F)
  /-- The responder returns `Split`. -/
  isSplit : (respondM (augBPlusTreeTimedRSOS t_deg ht φ) store.1 fp l u fY b t_thr).ret =
    Response.split children

section LemmaB2BigO

variable {α : Type} {M : Type u} {F : Type v}
  [LinearOrder α] [AddMonoid M] [DecidableEq F]

/-- Lemma B.2 (`lem:single-step-cost`), `Skip` asymptotic bound: `O(h)`. -/
theorem lemma_B_2_skip_isBigO {t_deg : ℕ} (ht : 2 ≤ t_deg) (φ : α → M)
    (fp : RangeAggregate M → F) :
    CostIsBigO Filter.atTop (fun h : ℕ ↦ (h : ℝ))
      (fun q : SkipStepInput α M F t_deg ht φ fp ↦ q.store.1.tree.height)
      (fun q ↦ (respondM (augBPlusTreeTimedRSOS t_deg ht φ) q.store.1 fp q.l q.u q.fY q.b
        q.t_thr).time) :=
  CostIsBigO.of_le_add_mul 0 (13 * t_deg) fun q ↦ by
    simpa using lemma_B_2_skip ht φ q.store.2 fp q.l q.u q.fY q.b q.t_thr q.isSkip

/-- Lemma B.2 (`lem:single-step-cost`), `IdList` asymptotic bound: `O(h + k)`. -/
theorem lemma_B_2_idList_isBigO {t_deg : ℕ} (ht : 2 ≤ t_deg) (φ : α → M)
    (fp : RangeAggregate M → F) :
    CostIsBigO Filter.atTop (fun n : ℕ ↦ (n : ℝ))
      (fun q : IdListStepInput α M F t_deg ht φ fp ↦
        q.store.1.tree.height + q.items.length)
      (fun q ↦ (respondM (augBPlusTreeTimedRSOS t_deg ht φ) q.store.1 fp q.l q.u q.fY q.b
        q.t_thr).time) :=
  CostIsBigO.of_le_add_mul 0 (25 * t_deg) fun q ↦ by
    have h := (lemma_B_2_idList ht φ q.store.2 fp q.l q.u q.fY q.b q.t_thr q.isIdList).2
    have hmul : 6 * q.items.length ≤ 25 * t_deg * q.items.length :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.zero_add, Nat.mul_add]
    omega

/-- Lemma B.2 (`lem:single-step-cost`), `Split` asymptotic bound: `O(b * h)`. -/
theorem lemma_B_2_split_isBigO {t_deg : ℕ} (ht : 2 ≤ t_deg) (φ : α → M)
    (fp : RangeAggregate M → F) :
    CostIsBigO Filter.atTop (fun n : ℕ ↦ (n : ℝ))
      (fun q : SplitStepInput α M F t_deg ht φ fp ↦ q.b * q.store.1.tree.height)
      (fun q ↦ (respondM (augBPlusTreeTimedRSOS t_deg ht φ) q.store.1 fp q.l q.u q.fY q.b
        q.t_thr).time) :=
  CostIsBigO.of_le_add_mul 0 (44 * t_deg) fun q ↦ by
    have h := lemma_B_2_split ht φ q.store.2 fp q.hlu q.fY q.hb q.isSplit
    have hring : 44 * t_deg * (q.b * q.store.1.tree.height) =
        44 * t_deg * q.b * q.store.1.tree.height := by ring
    omega

end LemmaB2BigO

/-! ### Per-peer and total responder local cost (Theorem B.3) -/

namespace ReconTree

variable {α : Type}

/-- Number of internal (`Split`) nodes answered by peer `p`. -/
def numInternalFor (p : Peer) : ReconTree α → ℕ
  | .skip _ _ _ => 0
  | .idList _ _ _ _ => 0
  | .split r _ _ cs => (if r = p then 1 else 0) + (cs.map (numInternalFor p)).sum

/-- Number of `Skip` leaves answered by peer `p`. -/
def numSkipLeavesFor (p : Peer) : ReconTree α → ℕ
  | .skip r _ _ => if r = p then 1 else 0
  | .idList _ _ _ _ => 0
  | .split _ _ _ cs => (cs.map (numSkipLeavesFor p)).sum

/-- Number of `IdList` leaves answered by peer `p`. -/
def numIdListLeavesFor (p : Peer) : ReconTree α → ℕ
  | .skip _ _ _ => 0
  | .idList r _ _ _ => if r = p then 1 else 0
  | .split _ _ _ cs => (cs.map (numIdListLeavesFor p)).sum

/-- Total number of leaves answered by peer `p`. -/
def numLeavesFor (p : Peer) (T : ReconTree α) : ℕ :=
  T.numSkipLeavesFor p + T.numIdListLeavesFor p

/-- Total number of explicitly enumerated items returned by peer `p` over all `IdList` leaves. -/
def totalEnumeratedFor (p : Peer) : ReconTree α → ℕ
  | .skip _ _ _ => 0
  | .idList r _ _ items => if r = p then items.length else 0
  | .split _ _ _ cs => (cs.map (totalEnumeratedFor p)).sum

private theorem list_sum_map_le {β : Type*} {f g : β → ℕ} (ls : List β)
    (h : ∀ x ∈ ls, f x ≤ g x) : (ls.map f).sum ≤ (ls.map g).sum := by
  induction ls with
  | nil => simp
  | cons a tl ih =>
    have ha := h a (List.mem_cons_self ..)
    have htl := ih fun d hd ↦ h d (List.mem_cons_of_mem _ hd)
    simp only [List.map_cons, List.sum_cons]
    omega

/-- Per-peer internal node count is bounded by the total internal node count `I`. -/
theorem numInternalFor_le (p : Peer) (T : ReconTree α) : T.numInternalFor p ≤ T.numInternal := by
  match T with
  | .skip _ _ _ => simp [numInternalFor]
  | .idList _ _ _ _ => simp [numInternalFor]
  | .split r _ _ cs =>
    have hsum := list_sum_map_le cs fun c _ ↦ numInternalFor_le p c
    simp only [numInternalFor, numInternal_split]
    split_ifs <;> omega

/-- Per-peer `Skip` leaf count is bounded by `L_skip`. -/
theorem numSkipLeavesFor_le (p : Peer) (T : ReconTree α) :
    T.numSkipLeavesFor p ≤ T.numSkipLeaves := by
  match T with
  | .skip r _ _ => simp only [numSkipLeavesFor, numSkipLeaves_skip]; split_ifs <;> omega
  | .idList _ _ _ _ => simp [numSkipLeavesFor]
  | .split _ _ _ cs =>
    simp only [numSkipLeavesFor, numSkipLeaves_split]
    exact list_sum_map_le cs fun c _ ↦ numSkipLeavesFor_le p c

/-- Per-peer `IdList` leaf count is bounded by `L_id`. -/
theorem numIdListLeavesFor_le (p : Peer) (T : ReconTree α) :
    T.numIdListLeavesFor p ≤ T.numIdListLeaves := by
  match T with
  | .skip _ _ _ => simp [numIdListLeavesFor]
  | .idList r _ _ _ => simp only [numIdListLeavesFor, numIdListLeaves_idList]; split_ifs <;> omega
  | .split _ _ _ cs =>
    simp only [numIdListLeavesFor, numIdListLeaves_split]
    exact list_sum_map_le cs fun c _ ↦ numIdListLeavesFor_le p c

/-- Per-peer leaf count is bounded by `L`. -/
theorem numLeavesFor_le (p : Peer) (T : ReconTree α) : T.numLeavesFor p ≤ T.numLeaves := by
  rw [numLeavesFor, numLeaves_eq_add]
  have h1 := T.numSkipLeavesFor_le p
  have h2 := T.numIdListLeavesFor_le p
  omega

/-- Per-peer enumerated item count is bounded by `K`. -/
theorem totalEnumeratedFor_le (p : Peer) (T : ReconTree α) :
    T.totalEnumeratedFor p ≤ T.totalEnumerated := by
  match T with
  | .skip _ _ _ => simp [totalEnumeratedFor]
  | .idList r _ _ items =>
    simp only [totalEnumeratedFor, totalEnumerated_idList]
    split_ifs <;> omega
  | .split _ _ _ cs =>
    simp only [totalEnumeratedFor, totalEnumerated_split]
    exact list_sum_map_le cs fun c _ ↦ totalEnumeratedFor_le p c

private theorem numSkipLeavesFor_add (T : ReconTree α) :
    T.numSkipLeavesFor .x + T.numSkipLeavesFor .y = T.numSkipLeaves := by
  match T with
  | .skip r _ _ => cases r <;> simp [numSkipLeavesFor]
  | .idList _ _ _ _ => simp [numSkipLeavesFor]
  | .split _ _ _ cs =>
    simp only [numSkipLeavesFor, numSkipLeaves_split]
    have ih : ∀ c ∈ cs, c.numSkipLeavesFor .x + c.numSkipLeavesFor .y = c.numSkipLeaves :=
      fun c _ ↦ numSkipLeavesFor_add c
    induction cs with
    | nil => simp
    | cons c tl iht =>
      have hc := ih c (List.mem_cons_self ..)
      have htl := iht fun d hd ↦ ih d (List.mem_cons_of_mem _ hd)
      simp only [List.map_cons, List.sum_cons]
      omega

private theorem numIdListLeavesFor_add (T : ReconTree α) :
    T.numIdListLeavesFor .x + T.numIdListLeavesFor .y = T.numIdListLeaves := by
  match T with
  | .skip _ _ _ => simp [numIdListLeavesFor]
  | .idList r _ _ _ => cases r <;> simp [numIdListLeavesFor]
  | .split _ _ _ cs =>
    simp only [numIdListLeavesFor, numIdListLeaves_split]
    have ih : ∀ c ∈ cs, c.numIdListLeavesFor .x + c.numIdListLeavesFor .y = c.numIdListLeaves :=
      fun c _ ↦ numIdListLeavesFor_add c
    induction cs with
    | nil => simp
    | cons c tl iht =>
      have hc := ih c (List.mem_cons_self ..)
      have htl := iht fun d hd ↦ ih d (List.mem_cons_of_mem _ hd)
      simp only [List.map_cons, List.sum_cons]
      omega

private theorem numLeavesFor_add (T : ReconTree α) :
    T.numLeavesFor .x + T.numLeavesFor .y = T.numLeaves := by
  rw [numLeavesFor, numLeavesFor, numLeaves_eq_add]
  have h1 := numSkipLeavesFor_add T
  have h2 := numIdListLeavesFor_add T
  omega

private theorem numInternalFor_add (T : ReconTree α) :
    T.numInternalFor .x + T.numInternalFor .y = T.numInternal := by
  match T with
  | .skip _ _ _ => simp [numInternalFor]
  | .idList _ _ _ _ => simp [numInternalFor]
  | .split r _ _ cs =>
    have hsum : (cs.map (numInternalFor .x)).sum + (cs.map (numInternalFor .y)).sum =
        (cs.map numInternal).sum := by
      have ih : ∀ c ∈ cs, c.numInternalFor .x + c.numInternalFor .y = c.numInternal :=
        fun c _ ↦ numInternalFor_add c
      clear r
      induction cs with
      | nil => simp
      | cons c tl iht =>
        have hc := ih c (List.mem_cons_self ..)
        have htl := iht fun d hd ↦ ih d (List.mem_cons_of_mem _ hd)
        simp only [List.map_cons, List.sum_cons]
        omega
    cases r <;> simp [numInternalFor] <;> omega

private theorem totalEnumeratedFor_add (T : ReconTree α) :
    T.totalEnumeratedFor .x + T.totalEnumeratedFor .y = T.totalEnumerated := by
  match T with
  | .skip _ _ _ => simp [totalEnumeratedFor]
  | .idList r _ _ items => cases r <;> simp [totalEnumeratedFor]
  | .split _ _ _ cs =>
    simp only [totalEnumeratedFor, totalEnumerated_split]
    have ih : ∀ c ∈ cs, c.totalEnumeratedFor .x + c.totalEnumeratedFor .y = c.totalEnumerated :=
      fun c _ ↦ totalEnumeratedFor_add c
    induction cs with
    | nil => simp
    | cons c tl iht =>
      have hc := ih c (List.mem_cons_self ..)
      have htl := iht fun d hd ↦ ih d (List.mem_cons_of_mem _ hd)
      simp only [List.map_cons, List.sum_cons]
      omega

section CostDefs

variable {M : Type u} {F : Type v} [LinearOrder α] [AddMonoid M] [DecidableEq F] {φ : α → M}

/-- Local responder work performed at a single query node `(r, l, u)` by peer `r`. -/
def nodeResponderCost (O : TimedRSOS α M φ) (sX sY : O.State)
    (fp : RangeAggregate M → F) (b t_thr : ℕ) (r : Peer) (l u : Bound α) : ℕ :=
  match r with
  | .x => (respondM O sX fp l u (fp (O.aggregateM sY l u).ret) b t_thr).time
  | .y => (respondM O sY fp l u (fp (O.aggregateM sX l u).ret) b t_thr).time

/-- Total responder-side local work performed by peer `p` while answering its queries in `T`
(Theorem B.3, `thm:execution-sensitive-cost`). -/
def peerResponderCost (p : Peer) (O : TimedRSOS α M φ) (sX sY : O.State)
    (fp : RangeAggregate M → F) (b t_thr : ℕ) : ReconTree α → ℕ
  | .skip r l u => if r = p then nodeResponderCost O sX sY fp b t_thr r l u else 0
  | .idList r l u _ => if r = p then nodeResponderCost O sX sY fp b t_thr r l u else 0
  | .split r l u cs =>
    (if r = p then nodeResponderCost O sX sY fp b t_thr r l u else 0) +
      (cs.map (peerResponderCost p O sX sY fp b t_thr)).sum

/-- Combined responder-side local work summed across both peers over all nodes of `T`. -/
def totalResponderCost (O : TimedRSOS α M φ) (sX sY : O.State)
    (fp : RangeAggregate M → F) (b t_thr : ℕ) : ReconTree α → ℕ
  | .skip r l u => nodeResponderCost O sX sY fp b t_thr r l u
  | .idList r l u _ => nodeResponderCost O sX sY fp b t_thr r l u
  | .split r l u cs =>
    nodeResponderCost O sX sY fp b t_thr r l u +
      (cs.map (totalResponderCost O sX sY fp b t_thr)).sum

/-- `totalResponderCost` equals the sum of the two peers' individual responder costs. -/
theorem totalResponderCost_eq_add (O : TimedRSOS α M φ) (sX sY : O.State)
    (fp : RangeAggregate M → F) (b t_thr : ℕ) (T : ReconTree α) :
    T.totalResponderCost O sX sY fp b t_thr =
      T.peerResponderCost .x O sX sY fp b t_thr + T.peerResponderCost .y O sX sY fp b t_thr := by
  match T with
  | .skip r l u => cases r <;> simp [totalResponderCost, peerResponderCost]
  | .idList r l u items => cases r <;> simp [totalResponderCost, peerResponderCost]
  | .split r l u cs =>
    have hsum : (cs.map (totalResponderCost O sX sY fp b t_thr)).sum =
        (cs.map (peerResponderCost .x O sX sY fp b t_thr)).sum +
          (cs.map (peerResponderCost .y O sX sY fp b t_thr)).sum := by
      have ih : ∀ c ∈ cs, c.totalResponderCost O sX sY fp b t_thr =
          c.peerResponderCost .x O sX sY fp b t_thr +
            c.peerResponderCost .y O sX sY fp b t_thr :=
        fun c _ ↦ totalResponderCost_eq_add O sX sY fp b t_thr c
      clear r l u
      induction cs with
      | nil => simp
      | cons c tl iht =>
        have hc := ih c (List.mem_cons_self ..)
        have htl := iht fun d hd ↦ ih d (List.mem_cons_of_mem _ hd)
        simp only [List.map_cons, List.sum_cons, hc, htl]
        omega
    cases r <;> simp [totalResponderCost, peerResponderCost, hsum] <;> omega

end CostDefs

end ReconTree

/-! ### Theorem B.3 (`thm:execution-sensitive-cost`): Execution-sensitive local cost -/

section TheoremB3

variable {α : Type} {M : Type u} {F : Type v}
  [LinearOrder α] [AddMonoid M] [DecidableEq F]

/-- Helper for summing linear bounds over child reconciliation trees. -/
private theorem sum_child_cost_le {β : Type*} (ls : List β) (cost f₁ f₂ f₃ : β → ℕ)
    (c₁ c₂ c₃ : ℕ) (h : ∀ x ∈ ls, cost x ≤ c₁ * f₁ x + c₂ * f₂ x + c₃ * f₃ x) :
    (ls.map cost).sum ≤
      c₁ * (ls.map f₁).sum + c₂ * (ls.map f₂).sum + c₃ * (ls.map f₃).sum := by
  induction ls with
  | nil => simp
  | cons a tl ih =>
    have ha := h a (List.mem_cons_self ..)
    have htl := ih fun d hd ↦ h d (List.mem_cons_of_mem _ hd)
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    omega

omit [LinearOrder α] in
private theorem numLeavesFor_split (p r : Peer) (l u : Bound α) (cs : List (ReconTree α)) :
    (ReconTree.split r l u cs).numLeavesFor p = (cs.map (ReconTree.numLeavesFor p)).sum := by
  rw [ReconTree.numLeavesFor]
  simp only [ReconTree.numSkipLeavesFor, ReconTree.numIdListLeavesFor]
  induction cs with
  | nil => simp
  | cons c tl iht =>
    simp only [List.map_cons, List.sum_cons]
    rw [ReconTree.numLeavesFor]
    omega

/-- **Theorem B.3 (`thm:execution-sensitive-cost`), per-peer exact bound**:
On a valid reconciliation tree `T` where peer `p` holds an aggregate-augmented B+-tree of minimum
degree `t_deg ≥ 2` and height `h_p`, the responder-side local work performed by peer `p` satisfies
`T_loc(p) ≤ 25 * t_deg * h_p * L_p + 44 * t_deg * b * h_p * I_p + 6 * K_p`. -/
theorem theorem_B_3_peer_exact {t_deg : ℕ} (ht : 2 ≤ t_deg) (φ : α → M)
    {sX sY : AugBPlusStore α M}
    (hsX : AugBPlusTree.StoreInv t_deg φ sX) (hsY : AugBPlusTree.StoreInv t_deg φ sY)
    (fp : RangeAggregate M → F) {b t_thr : ℕ} (hb : 1 ≤ b)
    (p : Peer) {T : ReconTree α}
    (hv : T.Valid (augBPlusTreeRSOS t_deg ht φ) (augBPlusTreeRSOS t_deg ht φ) sX sY fp b t_thr) :
    let hp := match p with | .x => sX.tree.height | .y => sY.tree.height
    T.peerResponderCost p (augBPlusTreeTimedRSOS t_deg ht φ) sX sY fp b t_thr ≤
      25 * t_deg * hp * T.numLeavesFor p +
        44 * t_deg * b * hp * T.numInternalFor p +
        6 * T.totalEnumeratedFor p := by
  induction hv with
  | skipX l u _ hresp =>
    cases p with
    | x =>
      have hskip : (respondM (augBPlusTreeTimedRSOS t_deg ht φ) sX fp l u
          (fp ((augBPlusTreeTimedRSOS t_deg ht φ).aggregateM sY l u).ret) b t_thr).ret =
          Response.skip l u := by
        simpa only [ret_respondM] using hresp
      have hcost := lemma_B_2_skip ht φ hsX fp l u _ b t_thr hskip
      dsimp only at hcost
      simp only [ReconTree.peerResponderCost, ReconTree.nodeResponderCost, ReconTree.numLeavesFor,
        ReconTree.numSkipLeavesFor, ReconTree.numIdListLeavesFor, ReconTree.numInternalFor,
        ReconTree.totalEnumeratedFor, ↓reduceIte, add_zero, mul_zero, Nat.mul_one]
      have hle : 13 * t_deg * sX.tree.height ≤ 25 * t_deg * sX.tree.height :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right t_deg (by omega))
      omega
    | y =>
      simp [ReconTree.peerResponderCost]
  | skipY l u _ hresp =>
    cases p with
    | x => simp [ReconTree.peerResponderCost]
    | y =>
      have hskip : (respondM (augBPlusTreeTimedRSOS t_deg ht φ) sY fp l u
          (fp ((augBPlusTreeTimedRSOS t_deg ht φ).aggregateM sX l u).ret) b t_thr).ret =
          Response.skip l u := by
        simpa only [ret_respondM] using hresp
      have hcost := lemma_B_2_skip ht φ hsY fp l u _ b t_thr hskip
      dsimp only at hcost
      simp only [ReconTree.peerResponderCost, ReconTree.nodeResponderCost, ReconTree.numLeavesFor,
        ReconTree.numSkipLeavesFor, ReconTree.numIdListLeavesFor, ReconTree.numInternalFor,
        ReconTree.totalEnumeratedFor, ↓reduceIte, add_zero, mul_zero, Nat.mul_one]
      have hle : 13 * t_deg * sY.tree.height ≤ 25 * t_deg * sY.tree.height :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right t_deg (by omega))
      omega
  | idListX l u _ items hresp =>
    cases p with
    | x =>
      have hid : (respondM (augBPlusTreeTimedRSOS t_deg ht φ) sX fp l u
          (fp ((augBPlusTreeTimedRSOS t_deg ht φ).aggregateM sY l u).ret) b t_thr).ret =
          Response.idList l u items := by
        simpa only [ret_respondM] using hresp
      have hcost := (lemma_B_2_idList ht φ hsX fp l u _ b t_thr hid).2
      dsimp only at hcost
      simp only [ReconTree.peerResponderCost, ReconTree.nodeResponderCost, ReconTree.numLeavesFor,
        ReconTree.numSkipLeavesFor, ReconTree.numIdListLeavesFor, ReconTree.numInternalFor,
        ReconTree.totalEnumeratedFor, ↓reduceIte, zero_add, mul_zero, Nat.mul_one]
      omega
    | y => simp [ReconTree.peerResponderCost]
  | idListY l u _ items hresp =>
    cases p with
    | x => simp [ReconTree.peerResponderCost]
    | y =>
      have hid : (respondM (augBPlusTreeTimedRSOS t_deg ht φ) sY fp l u
          (fp ((augBPlusTreeTimedRSOS t_deg ht φ).aggregateM sX l u).ret) b t_thr).ret =
          Response.idList l u items := by
        simpa only [ret_respondM] using hresp
      have hcost := (lemma_B_2_idList ht φ hsY fp l u _ b t_thr hid).2
      dsimp only at hcost
      simp only [ReconTree.peerResponderCost, ReconTree.nodeResponderCost, ReconTree.numLeavesFor,
        ReconTree.numSkipLeavesFor, ReconTree.numIdListLeavesFor, ReconTree.numInternalFor,
        ReconTree.totalEnumeratedFor, ↓reduceIte, zero_add, mul_zero, Nat.mul_one]
      omega
  | splitX l u hlu childSummaries cs hresp _ _ ih =>
    have hleaves : (ReconTree.split .x l u cs).numLeavesFor p =
        (cs.map (ReconTree.numLeavesFor p)).sum :=
      numLeavesFor_split p .x l u cs
    cases p with
    | x =>
      have hsum := sum_child_cost_le cs
        (ReconTree.peerResponderCost .x (augBPlusTreeTimedRSOS t_deg ht φ) sX sY fp b t_thr)
        (ReconTree.numLeavesFor .x) (ReconTree.numInternalFor .x) (ReconTree.totalEnumeratedFor .x)
        (25 * t_deg * sX.tree.height) (44 * t_deg * b * sX.tree.height) 6 ih
      have hsp : (respondM (augBPlusTreeTimedRSOS t_deg ht φ) sX fp l u
          (fp ((augBPlusTreeTimedRSOS t_deg ht φ).aggregateM sY l u).ret) b t_thr).ret =
          Response.split childSummaries := by
        simpa only [ret_respondM] using hresp
      have hcost := lemma_B_2_split ht φ hsX fp hlu _ hb hsp
      dsimp only at hcost
      simp only [ReconTree.peerResponderCost, ReconTree.nodeResponderCost, hleaves,
        ReconTree.numInternalFor, ReconTree.totalEnumeratedFor, ↓reduceIte, Nat.mul_add,
        Nat.mul_one] at hsum ⊢
      omega
    | y =>
      have hsum := sum_child_cost_le cs
        (ReconTree.peerResponderCost .y (augBPlusTreeTimedRSOS t_deg ht φ) sX sY fp b t_thr)
        (ReconTree.numLeavesFor .y) (ReconTree.numInternalFor .y) (ReconTree.totalEnumeratedFor .y)
        (25 * t_deg * sY.tree.height) (44 * t_deg * b * sY.tree.height) 6 ih
      simpa [ReconTree.peerResponderCost, hleaves, ReconTree.numInternalFor,
        ReconTree.totalEnumeratedFor] using hsum
  | splitY l u hlu childSummaries cs hresp _ _ ih =>
    have hleaves : (ReconTree.split .y l u cs).numLeavesFor p =
        (cs.map (ReconTree.numLeavesFor p)).sum :=
      numLeavesFor_split p .y l u cs
    cases p with
    | x =>
      have hsum := sum_child_cost_le cs
        (ReconTree.peerResponderCost .x (augBPlusTreeTimedRSOS t_deg ht φ) sX sY fp b t_thr)
        (ReconTree.numLeavesFor .x) (ReconTree.numInternalFor .x) (ReconTree.totalEnumeratedFor .x)
        (25 * t_deg * sX.tree.height) (44 * t_deg * b * sX.tree.height) 6 ih
      simpa [ReconTree.peerResponderCost, hleaves, ReconTree.numInternalFor,
        ReconTree.totalEnumeratedFor] using hsum
    | y =>
      have hsum := sum_child_cost_le cs
        (ReconTree.peerResponderCost .y (augBPlusTreeTimedRSOS t_deg ht φ) sX sY fp b t_thr)
        (ReconTree.numLeavesFor .y) (ReconTree.numInternalFor .y) (ReconTree.totalEnumeratedFor .y)
        (25 * t_deg * sY.tree.height) (44 * t_deg * b * sY.tree.height) 6 ih
      have hsp : (respondM (augBPlusTreeTimedRSOS t_deg ht φ) sY fp l u
          (fp ((augBPlusTreeTimedRSOS t_deg ht φ).aggregateM sX l u).ret) b t_thr).ret =
          Response.split childSummaries := by
        simpa only [ret_respondM] using hresp
      have hcost := lemma_B_2_split ht φ hsY fp hlu _ hb hsp
      dsimp only at hcost
      simp only [ReconTree.peerResponderCost, ReconTree.nodeResponderCost, hleaves,
        ReconTree.numInternalFor, ReconTree.totalEnumeratedFor, ↓reduceIte, Nat.mul_add,
        Nat.mul_one] at hsum ⊢
      omega

/-- **Theorem B.3 (`thm:execution-sensitive-cost`), combined exact bound
(`eq:execution-sensitive-main`)**:
Summing over both peers on a valid reconciliation tree `T` with
`h = max sX.tree.height sY.tree.height`,
`T_loc ≤ 44 * t_deg * (h * L + b * h * I + K)`. -/
theorem theorem_B_3_total_exact {t_deg : ℕ} (ht : 2 ≤ t_deg) (φ : α → M)
    {sX sY : AugBPlusStore α M}
    (hsX : AugBPlusTree.StoreInv t_deg φ sX) (hsY : AugBPlusTree.StoreInv t_deg φ sY)
    (fp : RangeAggregate M → F) {b t_thr : ℕ} (hb : 1 ≤ b)
    {T : ReconTree α}
    (hv : T.Valid (augBPlusTreeRSOS t_deg ht φ) (augBPlusTreeRSOS t_deg ht φ) sX sY fp b t_thr) :
    let h := max sX.tree.height sY.tree.height
    T.totalResponderCost (augBPlusTreeTimedRSOS t_deg ht φ) sX sY fp b t_thr ≤
      44 * t_deg * (h * T.numLeaves + b * h * T.numInternal + T.totalEnumerated) := by
  have hx := theorem_B_3_peer_exact ht φ hsX hsY fp hb .x hv
  have hy := theorem_B_3_peer_exact ht φ hsX hsY fp hb .y hv
  dsimp only at hx hy
  have htot := T.totalResponderCost_eq_add (augBPlusTreeTimedRSOS t_deg ht φ) sX sY fp b t_thr
  set h := max sX.tree.height sY.tree.height
  have hx_h : sX.tree.height ≤ h := le_max_left _ _
  have hy_h : sY.tree.height ≤ h := le_max_right _ _
  have hadd_leaves := ReconTree.numLeavesFor_add T
  have hadd_int := ReconTree.numInternalFor_add T
  have hadd_enum := ReconTree.totalEnumeratedFor_add T
  have h1 : 25 * t_deg * sX.tree.height * T.numLeavesFor .x +
      25 * t_deg * sY.tree.height * T.numLeavesFor .y ≤
      25 * t_deg * h * T.numLeaves := by
    calc 25 * t_deg * sX.tree.height * T.numLeavesFor .x +
          25 * t_deg * sY.tree.height * T.numLeavesFor .y
        ≤ 25 * t_deg * h * T.numLeavesFor .x + 25 * t_deg * h * T.numLeavesFor .y :=
          Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hx_h))
            (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hy_h))
      _ = 25 * t_deg * h * (T.numLeavesFor .x + T.numLeavesFor .y) := by rw [← Nat.mul_add]
      _ = 25 * t_deg * h * T.numLeaves := by rw [hadd_leaves]
  have h2 : 44 * t_deg * b * sX.tree.height * T.numInternalFor .x +
      44 * t_deg * b * sY.tree.height * T.numInternalFor .y ≤
      44 * t_deg * b * h * T.numInternal := by
    calc 44 * t_deg * b * sX.tree.height * T.numInternalFor .x +
          44 * t_deg * b * sY.tree.height * T.numInternalFor .y
        ≤ 44 * t_deg * b * h * T.numInternalFor .x + 44 * t_deg * b * h * T.numInternalFor .y :=
          Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hx_h))
            (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hy_h))
      _ = 44 * t_deg * b * h * (T.numInternalFor .x + T.numInternalFor .y) := by rw [← Nat.mul_add]
      _ = 44 * t_deg * b * h * T.numInternal := by rw [hadd_int]
  have h3 : 25 * t_deg * h * T.numLeaves ≤ 44 * t_deg * (h * T.numLeaves) := by
    have : 25 * t_deg * h * T.numLeaves = 25 * (t_deg * (h * T.numLeaves)) := by ring
    have : 44 * t_deg * (h * T.numLeaves) = 44 * (t_deg * (h * T.numLeaves)) := by ring
    omega
  have h4 : 44 * t_deg * b * h * T.numInternal = 44 * t_deg * (b * h * T.numInternal) := by ring
  have h5 : 6 * T.totalEnumerated ≤ 44 * t_deg * T.totalEnumerated :=
    Nat.mul_le_mul_right _ (by omega)
  have hring : 44 * t_deg * (h * T.numLeaves + b * h * T.numInternal + T.totalEnumerated) =
      44 * t_deg * (h * T.numLeaves) + 44 * t_deg * (b * h * T.numInternal) +
        44 * t_deg * T.totalEnumerated := by ring
  omega

/-- **Theorem B.3 (`eq:execution-sensitive-simplified`)**: since `L ≤ Q`,
`T_loc ≤ 44 * t_deg * (h * Q + b * h * I + K)`. -/
theorem theorem_B_3_simplified_exact {t_deg : ℕ} (ht : 2 ≤ t_deg) (φ : α → M)
    {sX sY : AugBPlusStore α M}
    (hsX : AugBPlusTree.StoreInv t_deg φ sX) (hsY : AugBPlusTree.StoreInv t_deg φ sY)
    (fp : RangeAggregate M → F) {b t_thr : ℕ} (hb : 1 ≤ b)
    {T : ReconTree α}
    (hv : T.Valid (augBPlusTreeRSOS t_deg ht φ) (augBPlusTreeRSOS t_deg ht φ) sX sY fp b t_thr) :
    let h := max sX.tree.height sY.tree.height
    T.totalResponderCost (augBPlusTreeTimedRSOS t_deg ht φ) sX sY fp b t_thr ≤
      44 * t_deg * (h * T.numQueries + b * h * T.numInternal + T.totalEnumerated) := by
  have h1 := theorem_B_3_total_exact ht φ hsX hsY fp hb hv
  have hL := Nat.mul_le_mul_left (max sX.tree.height sY.tree.height) T.numLeaves_le_numQueries
  exact h1.trans (Nat.mul_le_mul_left (44 * t_deg) (by omega))

/-- **Theorem B.3 (`main.tex:1828` & Section 5.1)**: since `L ≤ Q` and `I ≤ Q`,
`T_loc ≤ 88 * t_deg * (b * Q * h + K)`. -/
theorem theorem_B_3_bQh_exact {t_deg : ℕ} (ht : 2 ≤ t_deg) (φ : α → M)
    {sX sY : AugBPlusStore α M}
    (hsX : AugBPlusTree.StoreInv t_deg φ sX) (hsY : AugBPlusTree.StoreInv t_deg φ sY)
    (fp : RangeAggregate M → F) {b t_thr : ℕ} (hb : 1 ≤ b)
    {T : ReconTree α}
    (hv : T.Valid (augBPlusTreeRSOS t_deg ht φ) (augBPlusTreeRSOS t_deg ht φ) sX sY fp b t_thr) :
    let h := max sX.tree.height sY.tree.height
    T.totalResponderCost (augBPlusTreeTimedRSOS t_deg ht φ) sX sY fp b t_thr ≤
      88 * t_deg * (b * T.numQueries * h + T.totalEnumerated) := by
  have h1 := theorem_B_3_simplified_exact ht φ hsX hsY fp hb hv
  set h := max sX.tree.height sY.tree.height
  have hI : b * h * T.numInternal ≤ b * T.numQueries * h := by
    calc b * h * T.numInternal ≤ b * h * T.numQueries :=
          Nat.mul_le_mul_left _ T.numInternal_le_numQueries
      _ = b * T.numQueries * h := by ring
  have hQ : h * T.numQueries ≤ b * T.numQueries * h := by
    calc h * T.numQueries = 1 * (T.numQueries * h) := by ring
      _ ≤ b * (T.numQueries * h) := Nat.mul_le_mul_right _ hb
      _ = b * T.numQueries * h := by ring
  have hstep : 44 * t_deg * (h * T.numQueries + b * h * T.numInternal + T.totalEnumerated) ≤
      88 * t_deg * (b * T.numQueries * h + T.totalEnumerated) := by
    have hring : 88 * t_deg * (b * T.numQueries * h + T.totalEnumerated) =
        44 * t_deg * (2 * (b * T.numQueries * h) + 2 * T.totalEnumerated) := by ring
    rw [hring]
    exact Nat.mul_le_mul_left (44 * t_deg) (by omega)
  exact h1.trans hstep

/-- **Theorem B.3, bounded-threshold simplification (`eq:qh-bound`)**:
Since every `IdList` leaf in a valid tree returns at most `t_thr` items (`K ≤ t_thr * Q`) and
`1 ≤ h`, `T_loc ≤ 88 * t_deg * (b + t_thr) * (Q * h)`. -/
theorem theorem_B_3_bounded_threshold_exact {t_deg : ℕ} (ht : 2 ≤ t_deg) (φ : α → M)
    {sX sY : AugBPlusStore α M}
    (hsX : AugBPlusTree.StoreInv t_deg φ sX) (hsY : AugBPlusTree.StoreInv t_deg φ sY)
    (fp : RangeAggregate M → F) {b t_thr : ℕ} (hb : 1 ≤ b)
    {T : ReconTree α}
    (hv : T.Valid (augBPlusTreeRSOS t_deg ht φ) (augBPlusTreeRSOS t_deg ht φ) sX sY fp b t_thr) :
    let h := max sX.tree.height sY.tree.height
    T.totalResponderCost (augBPlusTreeTimedRSOS t_deg ht φ) sX sY fp b t_thr ≤
      88 * t_deg * (b + t_thr) * (T.numQueries * h) := by
  dsimp only
  have h1 := theorem_B_3_bQh_exact ht φ hsX hsY fp hb hv
  dsimp only at h1
  have hthr := hv.thresholdLe hsX hsY
  have hK : T.totalEnumerated ≤ t_thr * T.numQueries :=
    ReconTree.totalEnumerated_le_mul_queries hthr
  set h := max sX.tree.height sY.tree.height
  have hh : 1 ≤ h := le_trans sX.tree.height_pos (le_max_left _ _)
  have hKh : T.totalEnumerated ≤ t_thr * (T.numQueries * h) := by
    calc T.totalEnumerated ≤ t_thr * T.numQueries := hK
      _ ≤ (t_thr * T.numQueries) * h := Nat.le_mul_of_pos_right _ hh
      _ = t_thr * (T.numQueries * h) := by ring
  have hring1 : b * T.numQueries * h = b * (T.numQueries * h) := by ring
  have hring2 : 88 * t_deg * (b + t_thr) * (T.numQueries * h) =
      88 * t_deg * (b * (T.numQueries * h) + t_thr * (T.numQueries * h)) := by ring
  rw [hring2]
  exact h1.trans (Nat.mul_le_mul_left (88 * t_deg) (by omega))

end TheoremB3

/-- Valid two-peer reconciliation execution over `augBPlusTreeTimedRSOS`, used as the input domain
for `Cslib.CostIsBigO` formulations of Theorem B.3. -/
structure ReconRun (α : Type) (M : Type u) (F : Type v)
    [LinearOrder α] [AddMonoid M] [DecidableEq F]
    (t_deg : ℕ) (ht : 2 ≤ t_deg) (φ : α → M) (fp : RangeAggregate M → F) where
  /-- Store state of peer `X`. -/
  sX : WFStore t_deg φ
  /-- Store state of peer `Y`. -/
  sY : WFStore t_deg φ
  /-- Protocol branching factor `b ≥ 1`. -/
  b : ℕ
  /-- `1 ≤ b`. -/
  hb : 1 ≤ b
  /-- Protocol `IdList` threshold `t`. -/
  t_thr : ℕ
  /-- Reconciliation tree produced by the execution. -/
  tree : ReconTree α
  /-- Every node of `tree` corresponds to a valid `respond` step. -/
  valid : tree.Valid (augBPlusTreeRSOS t_deg ht φ) (augBPlusTreeRSOS t_deg ht φ)
    sX.1 sY.1 fp b t_thr

section TheoremB3BigO

variable {α : Type} {M : Type u} {F : Type v}
  [LinearOrder α] [AddMonoid M] [DecidableEq F]

/-- Maximum height `h = max h_X h_Y` of the two peers' B+-trees in a `ReconRun`. -/
abbrev ReconRun.height {t_deg : ℕ} {ht : 2 ≤ t_deg} {φ : α → M} {fp : RangeAggregate M → F}
    (R : ReconRun α M F t_deg ht φ fp) : ℕ :=
  max R.sX.1.tree.height R.sY.1.tree.height

/-- Total responder local cost of a `ReconRun`. -/
abbrev ReconRun.cost {t_deg : ℕ} {ht : 2 ≤ t_deg} {φ : α → M} {fp : RangeAggregate M → F}
    (R : ReconRun α M F t_deg ht φ fp) : ℕ :=
  R.tree.totalResponderCost (augBPlusTreeTimedRSOS t_deg ht φ) R.sX.1 R.sY.1 fp R.b R.t_thr

/-- **Theorem B.3 (`eq:execution-sensitive-main`)**, asymptotic `Cslib.CostIsBigO`:
`T_loc = O(h L + b h I + K)` for fixed page capacity `B = 2 * t_deg`. -/
theorem theorem_B_3_main_isBigO {t_deg : ℕ} (ht : 2 ≤ t_deg) (φ : α → M)
    (fp : RangeAggregate M → F) :
    CostIsBigO Filter.atTop (fun n : ℕ ↦ (n : ℝ))
      (fun R : ReconRun α M F t_deg ht φ fp ↦
        R.height * R.tree.numLeaves + R.b * R.height * R.tree.numInternal +
          R.tree.totalEnumerated)
      (fun R ↦ R.cost) :=
  CostIsBigO.of_le_add_mul 0 (44 * t_deg) fun R ↦ by
    simpa using theorem_B_3_total_exact ht φ R.sX.2 R.sY.2 fp R.hb R.valid

/-- **Theorem B.3 (`eq:execution-sensitive-simplified`)**, asymptotic `Cslib.CostIsBigO`:
`T_loc = O(h Q + b h I + K)` for fixed page capacity `B = 2 * t_deg`. -/
theorem theorem_B_3_simplified_isBigO {t_deg : ℕ} (ht : 2 ≤ t_deg) (φ : α → M)
    (fp : RangeAggregate M → F) :
    CostIsBigO Filter.atTop (fun n : ℕ ↦ (n : ℝ))
      (fun R : ReconRun α M F t_deg ht φ fp ↦
        R.height * R.tree.numQueries + R.b * R.height * R.tree.numInternal +
          R.tree.totalEnumerated)
      (fun R ↦ R.cost) :=
  CostIsBigO.of_le_add_mul 0 (44 * t_deg) fun R ↦ by
    simpa using theorem_B_3_simplified_exact ht φ R.sX.2 R.sY.2 fp R.hb R.valid

/-- **Theorem B.3**, fixed-`b` simplification (`main.tex:1790-1793`):
for fixed `b ≥ 1` and fixed page capacity `B = 2 * t_deg`, `T_loc = O(Q h + K)`. -/
theorem theorem_B_3_fixed_b_isBigO {t_deg : ℕ} (ht : 2 ≤ t_deg) (φ : α → M)
    (fp : RangeAggregate M → F) (b₀ : ℕ) :
    CostIsBigO Filter.atTop (fun n : ℕ ↦ (n : ℝ))
      (fun R : { R : ReconRun α M F t_deg ht φ fp // R.b = b₀ } ↦
        R.1.tree.numQueries * R.1.height + R.1.tree.totalEnumerated)
      (fun R ↦ R.1.cost) :=
  CostIsBigO.of_le_add_mul 0 (88 * t_deg * max b₀ 1) fun ⟨R, hRb⟩ ↦ by
    have h1 := theorem_B_3_bQh_exact ht φ R.sX.2 R.sY.2 fp R.hb R.valid
    have hb1 : R.b ≤ max b₀ 1 := by rw [hRb]; exact le_max_left _ _
    have h1m : 1 ≤ max b₀ 1 := le_max_right _ _
    have hstep1 : R.b * R.tree.numQueries * R.height ≤
        max b₀ 1 * (R.tree.numQueries * R.height) := by
      calc R.b * R.tree.numQueries * R.height = R.b * (R.tree.numQueries * R.height) := by ring
        _ ≤ max b₀ 1 * (R.tree.numQueries * R.height) := Nat.mul_le_mul_right _ hb1
    have hstep2 : R.tree.totalEnumerated ≤ max b₀ 1 * R.tree.totalEnumerated :=
      Nat.le_mul_of_pos_left _ h1m
    have hring : 0 + 88 * t_deg * max b₀ 1 *
          (R.tree.numQueries * R.height + R.tree.totalEnumerated) =
        88 * t_deg * (max b₀ 1 * (R.tree.numQueries * R.height) +
          max b₀ 1 * R.tree.totalEnumerated) := by ring
    rw [hring]
    exact h1.trans (Nat.mul_le_mul_left (88 * t_deg) (Nat.add_le_add hstep1 hstep2))

/-- **Theorem B.3**, bounded-threshold simplification (`eq:qh-bound`, `main.tex:1854-1858`):
for fixed `b` and fixed threshold `t`, `T_loc = O(Q h)`. -/
theorem theorem_B_3_bounded_threshold_isBigO {t_deg : ℕ} (ht : 2 ≤ t_deg) (φ : α → M)
    (fp : RangeAggregate M → F) (b₀ t₀ : ℕ) :
    CostIsBigO Filter.atTop (fun n : ℕ ↦ (n : ℝ))
      (fun R : { R : ReconRun α M F t_deg ht φ fp // R.b = b₀ ∧ R.t_thr = t₀ } ↦
        R.1.tree.numQueries * R.1.height)
      (fun R ↦ R.1.cost) :=
  CostIsBigO.of_le_add_mul 0 (88 * t_deg * (b₀ + t₀)) fun ⟨R, hRb, hRt⟩ ↦ by
    have h1 := theorem_B_3_bounded_threshold_exact ht φ R.sX.2 R.sY.2 fp R.hb R.valid
    dsimp only [ReconRun.cost, ReconRun.height]
    rw [hRb, hRt] at h1 ⊢
    simpa using h1

end TheoremB3BigO

/-! ### Remark B.4 (`main.tex:1832-1837`): Receiver-side work at `IdList` leaves -/

section RemarkB4

variable {α : Type} [LinearOrder α]

/-- Linear-time two-pointer sorted-list merge computing the symmetric difference of two strictly
increasing lists (used at the receiver of an `IdList` leaf in Remark B.4). -/
def sortedSymmDiffM : List α → List α → TimeM ℕ (List α)
  | [], ys => tickAdd (ys.length + 1) (pure ys)
  | x :: xs, [] => tickAdd (xs.length + 2) (pure (x :: xs))
  | x :: xs, y :: ys =>
    tickAdd 1 <|
      if x < y then
        Bind.bind (sortedSymmDiffM xs (y :: ys)) fun tl ↦ pure (x :: tl)
      else if y < x then
        Bind.bind (sortedSymmDiffM (x :: xs) ys) fun tl ↦ pure (y :: tl)
      else
        sortedSymmDiffM xs ys
termination_by xs ys => xs.length + ys.length

/-- Time bound for `sortedSymmDiffM`: at most `xs.length + ys.length + 1` ticks. -/
theorem time_sortedSymmDiffM_le :
    ∀ xs ys : List α, (sortedSymmDiffM xs ys).time ≤ xs.length + ys.length + 1
  | [], ys => by simp [sortedSymmDiffM]
  | x :: xs, [] => by simp [sortedSymmDiffM]
  | x :: xs, y :: ys => by
    rw [sortedSymmDiffM, time_tickAdd]
    by_cases h1 : x < y
    · simp only [h1, ↓reduceIte, TimeM.time_bind, TimeM.time_pure, add_zero, List.length_cons]
      have := time_sortedSymmDiffM_le xs (y :: ys)
      simp only [List.length_cons] at this
      omega
    · by_cases h2 : y < x
      · simp only [h1, h2, ↓reduceIte, TimeM.time_bind, TimeM.time_pure, add_zero, List.length_cons]
        have := time_sortedSymmDiffM_le (x :: xs) ys
        simp only [List.length_cons] at this
        omega
      · simp only [h1, h2, ↓reduceIte, List.length_cons]
        have := time_sortedSymmDiffM_le xs ys
        omega
termination_by xs ys => xs.length + ys.length

/-- Correctness of `sortedSymmDiffM`: on strictly increasing lists `xs, ys`, returns the exact
symmetric difference `symmDiff xs.toFinset ys.toFinset`. -/
theorem ret_sortedSymmDiffM_toFinset :
    ∀ {xs ys : List α}, xs.Pairwise (· < ·) → ys.Pairwise (· < ·) →
      (sortedSymmDiffM xs ys).ret.toFinset = symmDiff xs.toFinset ys.toFinset
  | [], ys, _, _ => by
    simp [sortedSymmDiffM, symmDiff_def]
  | x :: xs, [], _, _ => by
    simp [sortedSymmDiffM, symmDiff_def]
  | x :: xs, y :: ys, hxs, hys => by
    rw [List.pairwise_cons] at hxs hys
    rw [sortedSymmDiffM, ret_tickAdd]
    by_cases h1 : x < y
    · have ih := ret_sortedSymmDiffM_toFinset hxs.2 (List.pairwise_cons.mpr hys)
      have hx_not_yys : ¬ (x = y ∨ x ∈ ys) := by
        rintro (rfl | hmem)
        · exact lt_irrefl x h1
        · exact lt_irrefl x (h1.trans (hys.1 x hmem))
      simp only [h1, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure]
      ext z
      simp only [List.toFinset_cons, Finset.mem_insert, ih, Finset.mem_symmDiff, List.mem_toFinset]
      constructor
      · rintro (rfl | h)
        · exact Or.inl ⟨Or.inl rfl, hx_not_yys⟩
        · rcases h with ⟨hz1, hz2⟩ | ⟨hz1, hz2⟩
          · exact Or.inl ⟨Or.inr hz1, hz2⟩
          · refine Or.inr ⟨hz1, fun h' ↦ ?_⟩
            rcases h' with rfl | h''
            · exact hx_not_yys hz1
            · exact hz2 h''
      · rintro (⟨rfl | hz1, hz2⟩ | ⟨hz1, hz2⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨hz1, hz2⟩)
        · exact Or.inr (Or.inr ⟨hz1, fun h ↦ hz2 (Or.inr h)⟩)
    · by_cases h2 : y < x
      · have ih := ret_sortedSymmDiffM_toFinset (List.pairwise_cons.mpr hxs) hys.2
        have hy_not_xxs : ¬ (y = x ∨ y ∈ xs) := by
          rintro (rfl | hmem)
          · exact lt_irrefl y h2
          · exact lt_irrefl y (h2.trans (hxs.1 y hmem))
        simp only [h1, h2, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure]
        ext z
        simp only [List.toFinset_cons, Finset.mem_insert, ih, Finset.mem_symmDiff,
          List.mem_toFinset]
        constructor
        · rintro (rfl | h)
          · exact Or.inr ⟨Or.inl rfl, hy_not_xxs⟩
          · rcases h with ⟨hz1, hz2⟩ | ⟨hz1, hz2⟩
            · refine Or.inl ⟨hz1, fun h' ↦ ?_⟩
              rcases h' with rfl | h''
              · exact hy_not_xxs hz1
              · exact hz2 h''
            · exact Or.inr ⟨Or.inr hz1, hz2⟩
        · rintro (⟨hz1, hz2⟩ | ⟨rfl | hz1, hz2⟩)
          · exact Or.inr (Or.inl ⟨hz1, fun h ↦ hz2 (Or.inr h)⟩)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr ⟨hz1, hz2⟩)
      · have hxy : x = y := le_antisymm (le_of_not_gt h2) (le_of_not_gt h1)
        subst hxy
        have ih := ret_sortedSymmDiffM_toFinset hxs.2 hys.2
        have hx_not_xs : x ∉ xs := fun h ↦ lt_irrefl x (hxs.1 x h)
        have hx_not_ys : x ∉ ys := fun h ↦ lt_irrefl x (hys.1 x h)
        simp only [h1, ↓reduceIte, ih]
        ext z
        simp only [Finset.mem_symmDiff, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset]
        constructor
        · rintro (⟨hz1, hz2⟩ | ⟨hz1, hz2⟩)
          · refine Or.inl ⟨Or.inr hz1, fun h ↦ ?_⟩
            rcases h with rfl | h'
            · exact hx_not_xs hz1
            · exact hz2 h'
          · refine Or.inr ⟨Or.inr hz1, fun h ↦ ?_⟩
            rcases h with rfl | h'
            · exact hx_not_ys hz1
            · exact hz2 h'
        · rintro (⟨rfl | hz1, hz2⟩ | ⟨rfl | hz1, hz2⟩)
          · exact absurd (Or.inl rfl) hz2
          · exact Or.inl ⟨hz1, fun h ↦ hz2 (Or.inr h)⟩
          · exact absurd (Or.inl rfl) hz2
          · exact Or.inr ⟨hz1, fun h ↦ hz2 (Or.inr h)⟩
termination_by xs ys => xs.length + ys.length

variable {M : Type u} {F : Type v} [AddMonoid M] [DecidableEq F] {φ : α → M}

/-- Receiver-side work at all `IdList` leaves of `T` (Remark B.4): at each `IdList` leaf, the
receiving peer enumerates its local slice `[l, u)` and runs `sortedSymmDiffM` against the received
list `items`. -/
def ReconTree.receiverIdListCost (O : TimedRSOS α M φ) (sX sY : O.State) : ReconTree α → ℕ
  | .skip _ _ _ => 0
  | .idList .x l u items =>
    let loc := O.enumerateM sY l u
    loc.time + (sortedSymmDiffM items loc.ret).time
  | .idList .y l u items =>
    let loc := O.enumerateM sX l u
    loc.time + (sortedSymmDiffM loc.ret items).time
  | .split _ _ _ cs => (cs.map (ReconTree.receiverIdListCost O sX sY)).sum

/-- Total number of items enumerated locally by the receiver across all `IdList` leaves
(`K_recv` in Remark B.4). -/
def ReconTree.totalReceiverEnumerated (O : TimedRSOS α M φ) (sX sY : O.State) : ReconTree α → ℕ
  | .skip _ _ _ => 0
  | .idList .x l u _ => (rangeSlice (O.toFinset sY) l u).card
  | .idList .y l u _ => (rangeSlice (O.toFinset sX) l u).card
  | .split _ _ _ cs => (cs.map (ReconTree.totalReceiverEnumerated O sX sY)).sum

/-- Full bilateral local work of a reconciliation run (Remark B.4): responder work plus
receiver-side `IdList` enumeration and sorted-merge work. -/
def ReconTree.bilateralLocalCost (O : TimedRSOS α M φ) (sX sY : O.State)
    (fp : RangeAggregate M → F) (b t_thr : ℕ) (T : ReconTree α) : ℕ :=
  T.totalResponderCost O sX sY fp b t_thr + T.receiverIdListCost O sX sY

/-- Receiver-side `IdList` cost bound (Remark B.4): at most
`13 * t_deg * h * L_id + K_send + 7 * K_recv`. -/
theorem receiverIdListCost_le {t_deg : ℕ} (ht : 2 ≤ t_deg) (φ : α → M)
    {sX sY : AugBPlusStore α M}
    (hsX : AugBPlusTree.StoreInv t_deg φ sX) (hsY : AugBPlusTree.StoreInv t_deg φ sY)
    (T : ReconTree α) :
    let O := augBPlusTreeTimedRSOS t_deg ht φ
    let h := max sX.tree.height sY.tree.height
    T.receiverIdListCost O sX sY ≤
      13 * t_deg * h * T.numIdListLeaves + T.totalEnumerated +
        7 * T.totalReceiverEnumerated O sX sY := by
  dsimp only
  have hhX : sX.tree.height ≤ max sX.tree.height sY.tree.height := le_max_left _ _
  have hhY : sY.tree.height ≤ max sX.tree.height sY.tree.height := le_max_right _ _
  have hh_pos : 1 ≤ max sX.tree.height sY.tree.height := le_trans sX.tree.height_pos hhX
  have hth : 1 ≤ t_deg * max sX.tree.height sY.tree.height :=
    Nat.one_le_iff_ne_zero.mpr (by positivity)
  match T with
  | .skip _ _ _ => simp [ReconTree.receiverIdListCost]
  | .idList p l u items =>
    cases p with
    | x =>
      have henum := (theorem_5_2_exact ht φ hsY).2.2.2.2.1 l u
      have hret := (augBPlusTreeTimedRSOS t_deg ht φ).enumerate_spec sY hsY l u
      have hlen : ((augBPlusTreeTimedRSOS t_deg ht φ).enumerateM sY l u).ret.length =
          (rangeSlice sY.tree.toFinset l u).card := by
        rw [hret]
        exact Finset.length_sort (s := rangeSlice sY.tree.toFinset l u) (· ≤ ·)
      have hmerge := time_sortedSymmDiffM_le items
        ((augBPlusTreeTimedRSOS t_deg ht φ).enumerateM sY l u).ret
      dsimp only at henum hlen hmerge
      have hmul : 12 * t_deg * sY.tree.height ≤
          12 * t_deg * max sX.tree.height sY.tree.height :=
        Nat.mul_le_mul_left (12 * t_deg) hhY
      have hring : 13 * t_deg * max sX.tree.height sY.tree.height =
          12 * t_deg * max sX.tree.height sY.tree.height +
            t_deg * max sX.tree.height sY.tree.height := by ring
      simp only [ReconTree.receiverIdListCost, ReconTree.numIdListLeaves_idList,
        ReconTree.totalEnumerated_idList, ReconTree.totalReceiverEnumerated, Nat.mul_one]
      omega
    | y =>
      have henum := (theorem_5_2_exact ht φ hsX).2.2.2.2.1 l u
      have hret := (augBPlusTreeTimedRSOS t_deg ht φ).enumerate_spec sX hsX l u
      have hlen : ((augBPlusTreeTimedRSOS t_deg ht φ).enumerateM sX l u).ret.length =
          (rangeSlice sX.tree.toFinset l u).card := by
        rw [hret]
        exact Finset.length_sort (s := rangeSlice sX.tree.toFinset l u) (· ≤ ·)
      have hmerge := time_sortedSymmDiffM_le
        ((augBPlusTreeTimedRSOS t_deg ht φ).enumerateM sX l u).ret items
      dsimp only at henum hlen hmerge
      have hmul : 12 * t_deg * sX.tree.height ≤
          12 * t_deg * max sX.tree.height sY.tree.height :=
        Nat.mul_le_mul_left (12 * t_deg) hhX
      have hring : 13 * t_deg * max sX.tree.height sY.tree.height =
          12 * t_deg * max sX.tree.height sY.tree.height +
            t_deg * max sX.tree.height sY.tree.height := by ring
      simp only [ReconTree.receiverIdListCost, ReconTree.numIdListLeaves_idList,
        ReconTree.totalEnumerated_idList, ReconTree.totalReceiverEnumerated, Nat.mul_one]
      omega
  | .split _ _ _ cs =>
    have ih : ∀ c ∈ cs, c.receiverIdListCost (augBPlusTreeTimedRSOS t_deg ht φ) sX sY ≤
        13 * t_deg * max sX.tree.height sY.tree.height * c.numIdListLeaves +
          1 * c.totalEnumerated +
          7 * c.totalReceiverEnumerated (augBPlusTreeTimedRSOS t_deg ht φ) sX sY := fun c _ ↦ by
      simpa [Nat.one_mul] using receiverIdListCost_le ht φ hsX hsY c
    have hsum := sum_child_cost_le cs
      (ReconTree.receiverIdListCost (augBPlusTreeTimedRSOS t_deg ht φ) sX sY)
      ReconTree.numIdListLeaves ReconTree.totalEnumerated
      (ReconTree.totalReceiverEnumerated (augBPlusTreeTimedRSOS t_deg ht φ) sX sY)
      (13 * t_deg * max sX.tree.height sY.tree.height) 1 7 ih
    simpa [ReconTree.receiverIdListCost, ReconTree.numIdListLeaves_split,
      ReconTree.totalEnumerated_split, ReconTree.totalReceiverEnumerated, Nat.one_mul] using hsum

/-- **Remark B.4 (`main.tex:1832-1837`)**, full bilateral local work bound:
`T_bilat ≤ 57 * t_deg * (h * L + b * h * I + K_send + K_recv)`. -/
theorem remark_B_4_bilateral_exact {t_deg : ℕ} (ht : 2 ≤ t_deg) (φ : α → M)
    {sX sY : AugBPlusStore α M}
    (hsX : AugBPlusTree.StoreInv t_deg φ sX) (hsY : AugBPlusTree.StoreInv t_deg φ sY)
    (fp : RangeAggregate M → F) {b t_thr : ℕ} (hb : 1 ≤ b)
    {T : ReconTree α}
    (hv : T.Valid (augBPlusTreeRSOS t_deg ht φ) (augBPlusTreeRSOS t_deg ht φ) sX sY fp b t_thr) :
    let O := augBPlusTreeTimedRSOS t_deg ht φ
    let h := max sX.tree.height sY.tree.height
    T.bilateralLocalCost O sX sY fp b t_thr ≤
      57 * t_deg *
        (h * T.numLeaves + b * h * T.numInternal +
          T.totalEnumerated + T.totalReceiverEnumerated O sX sY) := by
  dsimp only
  have h1 := theorem_B_3_total_exact ht φ hsX hsY fp hb hv
  have h2 := receiverIdListCost_le ht φ hsX hsY T
  dsimp only at h1 h2
  set h := max sX.tree.height sY.tree.height
  set Kr := T.totalReceiverEnumerated (augBPlusTreeTimedRSOS t_deg ht φ) sX sY
  have hLid : 13 * t_deg * h * T.numIdListLeaves ≤ 13 * t_deg * (h * T.numLeaves) := by
    calc 13 * t_deg * h * T.numIdListLeaves ≤ 13 * t_deg * h * T.numLeaves :=
          Nat.mul_le_mul_left _ T.numIdListLeaves_le_numLeaves
      _ = 13 * t_deg * (h * T.numLeaves) := by ring
  have hI : 44 * t_deg * (b * h * T.numInternal) ≤ 57 * t_deg * (b * h * T.numInternal) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right t_deg (by omega))
  have hK : 44 * t_deg * T.totalEnumerated + T.totalEnumerated ≤
      57 * t_deg * T.totalEnumerated := by
    have : T.totalEnumerated ≤ 13 * t_deg * T.totalEnumerated :=
      Nat.le_mul_of_pos_left _ (by omega)
    have hring : 57 * t_deg * T.totalEnumerated =
        44 * t_deg * T.totalEnumerated + 13 * t_deg * T.totalEnumerated := by ring
    omega
  have hKr : 7 * Kr ≤ 57 * t_deg * Kr :=
    Nat.mul_le_mul_right _ (by omega)
  have hL : 44 * t_deg * (h * T.numLeaves) + 13 * t_deg * (h * T.numLeaves) =
      57 * t_deg * (h * T.numLeaves) := by ring
  have hring : 57 * t_deg *
        (h * T.numLeaves + b * h * T.numInternal + T.totalEnumerated + Kr) =
      57 * t_deg * (h * T.numLeaves) + 57 * t_deg * (b * h * T.numInternal) +
        57 * t_deg * T.totalEnumerated + 57 * t_deg * Kr := by ring
  have hring2 : 44 * t_deg * (h * T.numLeaves + b * h * T.numInternal + T.totalEnumerated) =
      44 * t_deg * (h * T.numLeaves) + 44 * t_deg * (b * h * T.numInternal) +
        44 * t_deg * T.totalEnumerated := by ring
  unfold ReconTree.bilateralLocalCost
  omega

/-- **Remark B.4**, asymptotic `Cslib.CostIsBigO` bilateral local work:
`T_bilat = O(h L + b h I + K_send + K_recv)` for fixed page capacity `B = 2 * t_deg`. -/
theorem remark_B_4_bilateral_isBigO {t_deg : ℕ} (ht : 2 ≤ t_deg) (φ : α → M)
    (fp : RangeAggregate M → F) :
    CostIsBigO Filter.atTop (fun n : ℕ ↦ (n : ℝ))
      (fun R : ReconRun α M F t_deg ht φ fp ↦
        R.height * R.tree.numLeaves + R.b * R.height * R.tree.numInternal +
          R.tree.totalEnumerated +
          R.tree.totalReceiverEnumerated (augBPlusTreeTimedRSOS t_deg ht φ) R.sX.1 R.sY.1)
      (fun R ↦
        R.tree.bilateralLocalCost (augBPlusTreeTimedRSOS t_deg ht φ) R.sX.1 R.sY.1 fp R.b
          R.t_thr) :=
  CostIsBigO.of_le_add_mul 0 (57 * t_deg) fun R ↦ by
    simpa using remark_B_4_bilateral_exact ht φ R.sX.2 R.sY.2 fp R.hb R.valid

end RemarkB4

end Papers.arxiv_2603_19820
