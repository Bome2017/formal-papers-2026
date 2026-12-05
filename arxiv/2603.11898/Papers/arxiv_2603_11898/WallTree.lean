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

public import Papers.arxiv_2603_11898.Defs

import Mathlib.Tactic.Linarith

/-!
# Static Complete Binary Rank Tree and Sorted-List Helpers

Static rank-indexed active-wall tree (`WallTree`) supporting predecessor lookup, suffix extraction,
and insertion in `O((extracted + 1) log m)` steps, plus sorted-list deduplication and indexing
helpers for the bottom-to-top hive-graph sweep (`lem:1d_dominance_fc`).

## Main definitions

* `ActiveWall`, `WallTree`: rank-indexed complete binary tree of active vertical walls.
* `WallTree.empty`, `WallTree.insert`, `WallTree.maxActive`, `WallTree.pred`,
  `WallTree.extractFrom`, `WallTree.insertList`.
* `dedupSortedTimed`, `indexList`: `O(n)` deduplication and `0`-based indexing of sorted keys.

## Main results

* `WallTree.extractFrom_spec`, `WallTree.pred_spec`, `WallTree.insertList_append_spec`:
  exact sorted-list semantics and amortized `O(log m)` per extracted/inserted wall.
-/

public section

namespace Papers.arxiv_2603_11898

/-! ### Part 2: Static complete binary rank tree for active hive-graph vertical walls -/

/-- An active upward vertical wall during the bottom-to-top hive-graph sweep:
rank in the sorted distinct `x`-coordinates, actual `x`-coordinate, and pointer to the
highest `HiveNode` directly below the interval starting at `x`. -/
@[ext]
public structure ActiveWall (α : Type*) where
  /-- Rank in `{0, ..., 2^depth - 1}`. -/
  rank : ℕ
  /-- Actual `x`-coordinate. -/
  x : α
  /-- Pointer to the highest hive node directly below `[x, next_wall)`. -/
  ptr : Option ℕ

/-- Static complete binary rank tree of fixed depth storing active walls at its leaves. -/
public inductive WallTree (α : Type*) : Type _ where
  /-- Leaf storing at most one active wall. -/
  | leaf (val : Option (ActiveWall α)) : WallTree α
  /-- Internal node storing the total count of active leaves in its subtree. -/
  | branch (count : ℕ) (left right : WallTree α) : WallTree α

/-- Active leaf count of a `WallTree`. -/
@[expose] public def WallTree.activeCount {α : Type*} : WallTree α → ℕ
  | .leaf none => 0
  | .leaf (some _) => 1
  | .branch c _ _ => c

/-- Build an empty `WallTree` of depth `d` (`2^d` empty leaves) in `2^(d+1) - 1` steps. -/
public def WallTree.empty (α : Type*) : ℕ → Timed (WallTree α)
  | 0 => ⟨.leaf none, 1⟩
  | d + 1 =>
    let rL := WallTree.empty α d
    let rR := WallTree.empty α d
    ⟨.branch 0 rL.val rR.val, rL.steps + rR.steps + 1⟩

/-- In-order list of all active walls stored in a `WallTree`. -/
@[expose] public def WallTree.toList {α : Type*} : WallTree α → List (ActiveWall α)
  | .leaf none => []
  | .leaf (some w) => [w]
  | .branch _ l r => l.toList ++ r.toList

/-- Structural well-formedness of a `WallTree` of depth `d` covering rank interval
`[base, base + 2^d)`: exact `activeCount` cache and every stored wall at its exact leaf rank. -/
public def WallTree.Valid {α : Type*} : ℕ → ℕ → WallTree α → Prop
  | 0, base, .leaf val => ∀ w, val = some w → w.rank = base
  | d + 1, base, .branch c l r =>
    c = l.toList.length + r.toList.length ∧
      l.Valid d base ∧ r.Valid d (base + 2 ^ d)
  | _, _, _ => False

/-- `activeCount` equals `toList.length` for any valid `WallTree`. -/
public theorem WallTree.activeCount_eq_length {α : Type*} {d base : ℕ} {t : WallTree α}
    (hv : t.Valid d base) : t.activeCount = t.toList.length := by
  cases d with
  | zero =>
    cases t with
    | leaf v => cases v <;> simp [WallTree.activeCount, WallTree.toList]
    | branch _ _ _ => cases hv
  | succ d =>
    cases t with
    | leaf _ => cases hv
    | branch c l r =>
      simp only [WallTree.activeCount, WallTree.toList, List.length_append]
      exact hv.1

/-- Every wall in a valid `WallTree` has rank in `[base, base + 2^d)`. -/
public theorem WallTree.mem_toList_rank_bounds {α : Type*} :
    ∀ {d base : ℕ} {t : WallTree α}, t.Valid d base →
      ∀ w ∈ t.toList, base ≤ w.rank ∧ w.rank < base + 2 ^ d := by
  intro d
  induction d with
  | zero =>
    intro base t hv w hw
    cases t with
    | leaf v =>
      cases v with
      | none => simp [WallTree.toList] at hw
      | some w₀ =>
        simp only [WallTree.toList, List.mem_singleton] at hw
        subst hw
        have := hv w rfl
        omega
    | branch _ _ _ => cases hv
  | succ d ih =>
    intro base t hv w hw
    cases t with
    | leaf _ => cases hv
    | branch c l r =>
      obtain ⟨_, hvl, hvr⟩ := hv
      simp only [WallTree.toList, List.mem_append] at hw
      rcases hw with hl | hr
      · obtain ⟨h1, h2⟩ := ih hvl w hl
        have hpow : 2 ^ d ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ d)
        omega
      · obtain ⟨h1, h2⟩ := ih hvr w hr
        have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; omega
        omega

/-- `WallTree.toList` is strictly increasing in `rank`. -/
public theorem WallTree.toList_pairwise_rank {α : Type*} :
    ∀ {d base : ℕ} {t : WallTree α}, t.Valid d base →
      t.toList.Pairwise fun a b ↦ a.rank < b.rank := by
  intro d
  induction d with
  | zero =>
    intro base t hv
    cases t with
    | leaf v => cases v <;> simp [WallTree.toList]
    | branch _ _ _ => cases hv
  | succ d ih =>
    intro base t hv
    cases t with
    | leaf _ => cases hv
    | branch c l r =>
      obtain ⟨_, hvl, hvr⟩ := hv
      simp only [WallTree.toList, List.pairwise_append]
      refine ⟨ih hvl, ih hvr, fun a ha b hb ↦ ?_⟩
      have ha' := WallTree.mem_toList_rank_bounds hvl a ha
      have hb' := WallTree.mem_toList_rank_bounds hvr b hb
      omega

/-- `WallTree.empty` is valid, has empty `toList`, and takes `2^(d+1) - 1` steps. -/
public theorem WallTree.empty_spec (α : Type*) (d base : ℕ) :
    (WallTree.empty α d).val.Valid d base ∧
      (WallTree.empty α d).val.toList = [] ∧
      (WallTree.empty α d).steps + 1 ≤ 2 ^ (d + 1) := by
  induction d generalizing base with
  | zero => simp [WallTree.empty, WallTree.Valid, WallTree.toList]
  | succ d ih =>
    obtain ⟨hvl, hll, hsl⟩ := ih base
    obtain ⟨hvr, hlr, hsr⟩ := ih (base + 2 ^ d)
    simp only [WallTree.empty, WallTree.Valid, WallTree.toList, List.append_eq_nil_iff]
    refine ⟨⟨by simp [hll], hvl, hvr⟩, ⟨hll, hlr⟩, ?_⟩
    have hpow : 2 ^ (d + 1 + 1) = 2 ^ (d + 1) + 2 ^ (d + 1) := by rw [pow_succ]; omega
    omega

/-- Insert (or overwrite) an active wall `w` at its leaf `w.rank`, charging `≤ d + 1` steps. -/
public def WallTree.insert {α : Type*} : ℕ → ℕ → ActiveWall α → WallTree α → Timed (WallTree α)
  | 0, _, w, .leaf _ => ⟨.leaf (some w), 1⟩
  | d + 1, base, w, .branch _ l r =>
    let mid := base + 2 ^ d
    if w.rank < mid then
      let rl := l.insert d base w
      ⟨.branch (rl.val.activeCount + r.activeCount) rl.val r, rl.steps + 1⟩
    else
      let rr := r.insert d mid w
      ⟨.branch (l.activeCount + rr.val.activeCount) l rr.val, rr.steps + 1⟩
  | _, _, _, t => ⟨t, 1⟩

/-- `WallTree.insert` preserves validity, inserts `w` in sorted rank order (assuming no existing
wall has rank `w.rank`), and takes `≤ d + 1` steps. -/
public theorem WallTree.insert_spec {α : Type*} :
    ∀ {d base : ℕ} {t : WallTree α} (w : ActiveWall α),
      t.Valid d base → base ≤ w.rank → w.rank < base + 2 ^ d →
      (∀ u ∈ t.toList, u.rank ≠ w.rank) →
      let r := t.insert d base w
      r.val.Valid d base ∧
        r.val.toList =
          (t.toList.filter fun u ↦ decide (u.rank < w.rank)) ++ w ::
            (t.toList.filter fun u ↦ decide (w.rank < u.rank)) ∧
        r.steps ≤ d + 1 := by
  intro d
  induction d with
  | zero =>
    intro base t w hv hlo hhi hfresh
    cases t with
    | branch _ _ _ => cases hv
    | leaf v =>
      have hwbase : w.rank = base := by omega
      cases v with
      | none =>
        simp [WallTree.insert, WallTree.Valid, WallTree.toList, hwbase]
      | some u =>
        exfalso
        exact hfresh u (by simp [WallTree.toList]) (by rw [hv u rfl, hwbase])
  | succ d ih =>
    intro base t w hv hlo hhi hfresh
    cases t with
    | leaf _ => cases hv
    | branch c l r =>
      obtain ⟨_, hvl, hvr⟩ := hv
      have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; omega
      unfold WallTree.insert
      dsimp only
      split_ifs with hlt
      · obtain ⟨hvl', hll', hsl'⟩ := ih w hvl hlo hlt
          (fun u hu ↦ hfresh u (by simp [WallTree.toList, hu]))
        have hr_gt : ∀ u ∈ r.toList, w.rank < u.rank := fun u hu ↦ by
          have := WallTree.mem_toList_rank_bounds hvr u hu
          omega
        have hr_lt_nil : (r.toList.filter fun u ↦ decide (u.rank < w.rank)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro u hu
          simp [not_lt.mpr (le_of_lt (hr_gt u hu))]
        have hr_gt_all : (r.toList.filter fun u ↦ decide (w.rank < u.rank)) = r.toList := by
          rw [List.filter_eq_self]
          intro u hu
          exact decide_eq_true (hr_gt u hu)
        refine ⟨⟨?_, hvl', hvr⟩, ?_, by dsimp; omega⟩
        · rw [WallTree.activeCount_eq_length hvl', WallTree.activeCount_eq_length hvr]
        · simp [WallTree.toList, hll', List.filter_append, hr_lt_nil, hr_gt_all, List.append_assoc]
      · have hge : base + 2 ^ d ≤ w.rank := le_of_not_gt hlt
        obtain ⟨hvr', hlr', hsr'⟩ := ih w hvr hge (by omega)
          (fun u hu ↦ hfresh u (by simp [WallTree.toList, hu]))
        have hl_lt : ∀ u ∈ l.toList, u.rank < w.rank := fun u hu ↦ by
          have := WallTree.mem_toList_rank_bounds hvl u hu
          omega
        have hl_lt_all : (l.toList.filter fun u ↦ decide (u.rank < w.rank)) = l.toList := by
          rw [List.filter_eq_self]
          intro u hu
          exact decide_eq_true (hl_lt u hu)
        have hl_gt_nil : (l.toList.filter fun u ↦ decide (w.rank < u.rank)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro u hu
          simp [not_lt.mpr (le_of_lt (hl_lt u hu))]
        refine ⟨⟨?_, hvl, hvr'⟩, ?_, by dsimp; omega⟩
        · rw [WallTree.activeCount_eq_length hvl, WallTree.activeCount_eq_length hvr']
        · simp [WallTree.toList, hlr', List.filter_append, hl_lt_all, hl_gt_nil, List.append_assoc]

/-- Rightmost active wall strictly before rank `idx` (i.e. largest active leaf `< idx`),
charging `≤ 2 * d + 2` steps. -/
public def WallTree.maxActive {α : Type*} : ℕ → WallTree α → Timed (Option (ActiveWall α))
  | 0, .leaf v => ⟨v, 1⟩
  | d + 1, .branch c l r =>
    if c = 0 then ⟨none, 1⟩
    else if r.activeCount > 0 then
      let rr := r.maxActive d
      ⟨rr.val, rr.steps + 1⟩
    else
      let rl := l.maxActive d
      ⟨rl.val, rl.steps + 1⟩
  | _, _ => ⟨none, 1⟩

/-- `maxActive` returns `t.toList.getLast?` in `≤ d + 1` steps. -/
public theorem WallTree.maxActive_spec {α : Type*} :
    ∀ {d base : ℕ} {t : WallTree α}, t.Valid d base →
      (t.maxActive d).val = t.toList.getLast? ∧ (t.maxActive d).steps ≤ d + 1 := by
  intro d
  induction d with
  | zero =>
    intro base t hv
    cases t with
    | branch _ _ _ => cases hv
    | leaf v => cases v <;> simp [WallTree.maxActive, WallTree.toList]
  | succ d ih =>
    intro base t hv
    cases t with
    | leaf _ => cases hv
    | branch c l r =>
      obtain ⟨hc, hvl, hvr⟩ := hv
      obtain ⟨hl_eq, hl_st⟩ := ih hvl
      obtain ⟨hr_eq, hr_st⟩ := ih hvr
      unfold WallTree.maxActive
      rw [WallTree.activeCount_eq_length hvr]
      split_ifs with hc0 hrpos
      · have hl0 : l.toList = [] := List.eq_nil_of_length_eq_zero (by omega)
        have hr0 : r.toList = [] := List.eq_nil_of_length_eq_zero (by omega)
        simp [WallTree.toList, hl0, hr0]
      · have hr_ne : r.toList ≠ [] := List.ne_nil_of_length_pos hrpos
        refine ⟨?_, by dsimp; omega⟩
        simp [WallTree.toList, List.getLast?_append_of_ne_nil _ hr_ne, hr_eq]
      · have hr0 : r.toList = [] := List.eq_nil_of_length_eq_zero (by omega)
        refine ⟨?_, by dsimp; omega⟩
        simp [WallTree.toList, hr0, hl_eq]

/-- Find the rightmost active wall with `rank < idx`, charging `≤ 2 * d + 2` steps. -/
public def WallTree.pred {α : Type*} : ℕ → ℕ → ℕ → WallTree α → Timed (Option (ActiveWall α))
  | 0, base, idx, .leaf v =>
    if base < idx then ⟨v, 1⟩ else ⟨none, 1⟩
  | d + 1, base, idx, .branch c l r =>
    if c = 0 then ⟨none, 1⟩
    else
      let mid := base + 2 ^ d
      if idx ≤ mid then
        let rl := l.pred d base idx
        ⟨rl.val, rl.steps + 1⟩
      else
        let rr := r.pred d mid idx
        match rr.val with
        | some w => ⟨some w, rr.steps + 1⟩
        | none =>
          let rl := l.maxActive d
          ⟨rl.val, rr.steps + rl.steps + 1⟩
  | _, _, _, _ => ⟨none, 1⟩

/-- `WallTree.pred` returns `(t.toList.filter (·.rank < idx)).getLast?` in `≤ 3 * d + 2` steps
(and `≤ 2 * d + 1` steps when returning `none`). -/
public theorem WallTree.pred_spec {α : Type*} :
    ∀ {d base : ℕ} (idx : ℕ) {t : WallTree α}, t.Valid d base →
      (t.pred d base idx).val = (t.toList.filter fun u ↦ decide (u.rank < idx)).getLast? ∧
        (t.pred d base idx).steps ≤ 3 * d + 2 ∧
        ((t.pred d base idx).val = none → (t.pred d base idx).steps ≤ 2 * d + 1) := by
  intro d
  induction d with
  | zero =>
    intro base idx t hv
    cases t with
    | branch _ _ _ => cases hv
    | leaf v =>
      cases v with
      | none =>
        unfold WallTree.pred
        split_ifs <;> simp [WallTree.toList]
      | some w =>
        have hwr := hv w rfl
        unfold WallTree.pred
        split_ifs with hlt <;> simp [WallTree.toList, hwr, hlt]
  | succ d ih =>
    intro base idx t hv
    cases t with
    | leaf _ => cases hv
    | branch c l r =>
      obtain ⟨hc, hvl, hvr⟩ := hv
      unfold WallTree.pred
      dsimp only
      split_ifs with hc0 hle
      · have hl0 : l.toList = [] := List.eq_nil_of_length_eq_zero (by omega)
        have hr0 : r.toList = [] := List.eq_nil_of_length_eq_zero (by omega)
        refine ⟨by simp [WallTree.toList, hl0, hr0], by dsimp; omega, fun _ ↦ by dsimp; omega⟩
      · obtain ⟨hl_eq, hl_st, hl_none⟩ := ih idx hvl
        have hr_nil : (r.toList.filter fun u ↦ decide (u.rank < idx)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro u hu
          have := WallTree.mem_toList_rank_bounds hvr u hu
          simp; omega
        refine ⟨?_, by dsimp; omega, fun hnone ↦ by dsimp at hnone ⊢; have := hl_none hnone; omega⟩
        simp [WallTree.toList, List.filter_append, hr_nil, hl_eq]
      · obtain ⟨hr_eq, hr_st, hr_none⟩ := ih idx hvr
        obtain ⟨hmax_eq, hmax_st⟩ := WallTree.maxActive_spec hvl
        have hl_all : (l.toList.filter fun u ↦ decide (u.rank < idx)) = l.toList := by
          rw [List.filter_eq_self]
          intro u hu
          have := WallTree.mem_toList_rank_bounds hvl u hu
          exact decide_eq_true (by omega)
        cases hr_val : (r.pred d (base + 2 ^ d) idx).val with
        | some w =>
          have hr_ne : (r.toList.filter fun u ↦ decide (u.rank < idx)) ≠ [] := by
            intro hnil
            rw [hnil] at hr_eq
            simp [hr_val] at hr_eq
          refine ⟨?_, by dsimp; omega, fun h ↦ by simp at h⟩
          simp only [WallTree.toList, List.filter_append, List.getLast?_append_of_ne_nil _ hr_ne]
          rw [← hr_eq, hr_val]
        | none =>
          have hr_nil : (r.toList.filter fun u ↦ decide (u.rank < idx)) = [] :=
            List.getLast?_eq_none_iff.mp (by rw [← hr_eq, hr_val])
          have hr_st_none := hr_none hr_val
          refine ⟨?_, by dsimp; omega, fun hnone ↦ ?_⟩
          · simp [WallTree.toList, List.filter_append, hl_all, hr_nil, hmax_eq]
          · dsimp only at hnone ⊢
            have hl_nil : l.toList = [] := List.getLast?_eq_none_iff.mp (by rw [← hmax_eq, hnone])
            have hl_st_1 : (l.maxActive d).steps = 1 := by
              cases d with
              | zero =>
                cases l with
                | branch _ _ _ => cases hvl
                | leaf v => cases v <;> rfl
              | succ d' =>
                cases l with
                | leaf _ => cases hvl
                | branch cl _ _ =>
                  have hcl0 : cl = 0 := by
                    have := WallTree.activeCount_eq_length hvl
                    simpa [WallTree.activeCount, hl_nil] using this
                  simp [WallTree.maxActive, hcl0]
            omega

/-- Extract and remove all active walls with `idx ≤ rank` from `WallTree`, returning them in
sorted order together with the updated tree. Skips empty subtrees (`count = 0`) in `1` step. -/
public def WallTree.extractFrom {α : Type*} :
    ℕ → ℕ → ℕ → WallTree α → Timed (List (ActiveWall α) × WallTree α)
  | 0, base, idx, .leaf v =>
    if idx ≤ base then
      match v with
      | none => ⟨([], .leaf none), 1⟩
      | some w => ⟨([w], .leaf none), 1⟩
    else
      ⟨([], .leaf v), 1⟩
  | d + 1, base, idx, .branch c l r =>
    if c = 0 then
      ⟨([], .branch 0 l r), 1⟩
    else
      let mid := base + 2 ^ d
      if idx ≤ mid then
        let rl := l.extractFrom d base idx
        let rr := r.extractFrom d mid idx
        ⟨(rl.val.1 ++ rr.val.1,
            .branch (rl.val.2.activeCount + rr.val.2.activeCount) rl.val.2 rr.val.2),
          rl.steps + rr.steps + 1⟩
      else
        let rr := r.extractFrom d mid idx
        ⟨(rr.val.1, .branch (l.activeCount + rr.val.2.activeCount) l rr.val.2), rr.steps + 1⟩
  | _, _, _, t => ⟨([], t), 1⟩

/-- Helper: when `idx ≤ base`, `extractFrom` visits only subtrees with active leaves, taking
`≤ 2 * t.toList.length * (d + 1) + 1` steps. -/
private theorem WallTree.extractFrom_steps_all {α : Type*} :
    ∀ {d base : ℕ} (idx : ℕ) {t : WallTree α}, t.Valid d base → idx ≤ base →
      (t.extractFrom d base idx).steps ≤ 2 * t.toList.length * (d + 1) + 1 := by
  intro d
  induction d with
  | zero =>
    intro base idx t hv _
    cases t with
    | branch _ _ _ => cases hv
    | leaf v =>
      cases v with
      | none => simp [WallTree.extractFrom, WallTree.toList]
      | some _ => unfold WallTree.extractFrom; split_ifs; simp [WallTree.toList]
  | succ d ih =>
    intro base idx t hv hle
    cases t with
    | leaf _ => cases hv
    | branch c l r =>
      obtain ⟨hc, hvl, hvr⟩ := hv
      unfold WallTree.extractFrom
      dsimp only
      have hmid : idx ≤ base + 2 ^ d := le_trans hle (Nat.le_add_right _ _)
      split_ifs with hc0
      · dsimp; omega
      · have hl_st := ih idx hvl hle
        have hr_st := ih idx hvr hmid
        have hlen : (WallTree.branch c l r).toList.length = l.toList.length + r.toList.length :=
          List.length_append
        rw [hlen]
        have hne_both : 1 ≤ l.toList.length + r.toList.length := by omega
        by_cases hl0 : l.toList.length = 0
        · have hl1 : (l.extractFrom d base idx).steps = 1 := by
            cases d with
            | zero =>
              cases l with
              | branch _ _ _ => cases hvl
              | leaf v =>
                cases v with
                | none => simp [WallTree.extractFrom]
                | some _ => simp [WallTree.toList] at hl0
            | succ d' =>
              cases l with
              | leaf _ => cases hvl
              | branch cl _ _ =>
                have hcl0 : cl = 0 := by
                  have := WallTree.activeCount_eq_length hvl
                  simpa [WallTree.activeCount] using this.trans hl0
                simp [WallTree.extractFrom, hcl0]
          dsimp; nlinarith
        · by_cases hr0 : r.toList.length = 0
          · have hr1 : (r.extractFrom d (base + 2 ^ d) idx).steps = 1 := by
              cases d with
              | zero =>
                cases r with
                | branch _ _ _ => cases hvr
                | leaf v =>
                  cases v with
                  | none => simp [WallTree.extractFrom]
                  | some _ => simp [WallTree.toList] at hr0
              | succ d' =>
                cases r with
                | leaf _ => cases hvr
                | branch cr _ _ =>
                  have hcr0 : cr = 0 := by
                    have := WallTree.activeCount_eq_length hvr
                    simpa [WallTree.activeCount] using this.trans hr0
                  simp [WallTree.extractFrom, hcr0]
            dsimp; nlinarith
          · dsimp; nlinarith

/-- Full specification of `WallTree.extractFrom`:
1. Output tree is valid;
2. Extracted list equals `t.toList.filter (idx ≤ ·.rank)`;
3. Remaining tree's `toList` equals `t.toList.filter (·.rank < idx)`;
4. Steps `≤ (2 * extracted.length + 2) * (d + 1)`. -/
public theorem WallTree.extractFrom_spec {α : Type*} :
    ∀ {d base : ℕ} (idx : ℕ) {t : WallTree α}, t.Valid d base →
      let r := t.extractFrom d base idx
      r.val.2.Valid d base ∧
        r.val.1 = (t.toList.filter fun u ↦ decide (idx ≤ u.rank)) ∧
        r.val.2.toList = (t.toList.filter fun u ↦ decide (u.rank < idx)) ∧
        r.steps ≤ (2 * r.val.1.length + 2) * (d + 1) := by
  intro d
  induction d with
  | zero =>
    intro base idx t hv
    cases t with
    | branch _ _ _ => cases hv
    | leaf v =>
      cases v with
      | none =>
        unfold WallTree.extractFrom
        split_ifs <;> simp [WallTree.Valid, WallTree.toList]
      | some w =>
        have hwr := hv w rfl
        unfold WallTree.extractFrom
        split_ifs with hle
        · simp [WallTree.Valid, WallTree.toList, hwr, hle, not_lt_of_ge hle]
        · have hlt : base < idx := lt_of_not_ge hle
          simp [WallTree.Valid, WallTree.toList, hwr, hle, hlt]
  | succ d ih =>
    intro base idx t hv
    cases t with
    | leaf _ => cases hv
    | branch c l r =>
      obtain ⟨hc, hvl, hvr⟩ := hv
      unfold WallTree.extractFrom
      dsimp only
      split_ifs with hc0 hle
      · have hl0 : l.toList = [] := List.eq_nil_of_length_eq_zero (by omega)
        have hr0 : r.toList = [] := List.eq_nil_of_length_eq_zero (by omega)
        refine ⟨⟨by omega, hvl, hvr⟩, ?_, ?_, by dsimp; nlinarith⟩ <;>
          simp [WallTree.toList, hl0, hr0]
      · obtain ⟨hvl', hl_ext, hl_rem, hl_st⟩ := ih idx hvl
        obtain ⟨hvr', hr_ext, hr_rem, hr_st⟩ := ih idx hvr
        have hval : (WallTree.branch ((l.extractFrom d base idx).val.2.activeCount +
            (r.extractFrom d (base + 2 ^ d) idx).val.2.activeCount)
            (l.extractFrom d base idx).val.2 (r.extractFrom d (base + 2 ^ d) idx).val.2).Valid
            (d + 1) base := by
          refine ⟨?_, hvl', hvr'⟩
          rw [WallTree.activeCount_eq_length hvl', WallTree.activeCount_eq_length hvr']
        refine ⟨hval, ?_, ?_, ?_⟩
        · simp [WallTree.toList, List.filter_append, hl_ext, hr_ext]
        · simp [WallTree.toList, List.filter_append, hl_rem, hr_rem]
        · have hr_all : (r.extractFrom d (base + 2 ^ d) idx).val.1 = r.toList := by
            rw [hr_ext, List.filter_eq_self]
            intro u hu
            have := WallTree.mem_toList_rank_bounds hvr u hu
            exact decide_eq_true (by omega)
          have hr_st_all := WallTree.extractFrom_steps_all idx hvr hle
          dsimp only
          rw [List.length_append, hr_all]
          nlinarith
      · obtain ⟨hvr', hr_ext, hr_rem, hr_st⟩ := ih idx hvr
        have hl_lt : ∀ u ∈ l.toList, u.rank < idx := fun u hu ↦ by
          have := WallTree.mem_toList_rank_bounds hvl u hu
          omega
        have hl_ge_nil : (l.toList.filter fun u ↦ decide (idx ≤ u.rank)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro u hu
          simp [not_le.mpr (hl_lt u hu)]
        have hl_lt_all : (l.toList.filter fun u ↦ decide (u.rank < idx)) = l.toList := by
          rw [List.filter_eq_self]
          intro u hu
          exact decide_eq_true (hl_lt u hu)
        refine ⟨⟨?_, hvl, hvr'⟩, ?_, ?_, ?_⟩
        · rw [WallTree.activeCount_eq_length hvl, WallTree.activeCount_eq_length hvr']
        · simp [WallTree.toList, List.filter_append, hl_ge_nil, hr_ext]
        · simp [WallTree.toList, List.filter_append, hl_lt_all, hr_rem]
        · dsimp only; nlinarith


/-- Deduplicate consecutive equal elements in a sorted list, charging `1` step per element. -/
public def dedupSortedTimed {α : Type*} [DecidableEq α] : List α → Timed (List α)
  | [] => ⟨[], 1⟩
  | [x] => ⟨[x], 1⟩
  | x :: y :: rest =>
    let r := dedupSortedTimed (y :: rest)
    if x = y then ⟨r.val, r.steps + 1⟩ else ⟨x :: r.val, r.steps + 1⟩

/-- `dedupSortedTimed` on a `≤`-sorted list produces a `<`-strictly-sorted list with the same
elements, length `≤ xs.length`, and steps `≤ xs.length + 1`. -/
public theorem dedupSortedTimed_spec {α : Type*} [LinearOrder α] (xs : List α)
    (hpw : xs.Pairwise (· ≤ ·)) :
    let r := dedupSortedTimed xs
    r.val.Pairwise (· < ·) ∧
      (∀ x, x ∈ r.val ↔ x ∈ xs) ∧
      r.val.length ≤ xs.length ∧
      r.steps ≤ xs.length + 1 := by
  induction xs with
  | nil => simp [dedupSortedTimed]
  | cons x xs ih =>
    cases xs with
    | nil => simp [dedupSortedTimed]
    | cons y rest =>
      rw [List.pairwise_cons] at hpw
      obtain ⟨hpw', hmem', hlen', hst'⟩ := ih hpw.2
      unfold dedupSortedTimed
      split_ifs with hxy
      · subst hxy
        refine ⟨hpw', fun z ↦ ?_, by simp at hlen' ⊢; omega, by simp at hst' ⊢; omega⟩
        rw [hmem']
        simp
      · have hxlt : x < y := lt_of_le_of_ne (hpw.1 y (by simp)) hxy
        refine ⟨List.pairwise_cons.mpr ⟨?_, hpw'⟩, fun z ↦ ?_,
          by simp at hlen' ⊢; omega, by simp at hst' ⊢; omega⟩
        · intro z hz
          have hz' : z ∈ y :: rest := (hmem' z).mp hz
          rcases List.mem_cons.mp hz' with rfl | hzr
          · exact hxlt
          · exact lt_of_lt_of_le hxlt ((List.pairwise_cons.mp hpw.2).1 z hzr)
        · simp [hmem']

/-- Pair each element of a list with its `0`-based index. -/
public def indexList {α : Type*} (start : ℕ) : List α → List (α × ℕ)
  | [] => []
  | x :: xs => (x, start) :: indexList (start + 1) xs

/-- Exact membership characterization of `indexList`: `(x, j) ∈ indexList base l` iff
`base ≤ j` and `l[j - base]? = some x`. -/
public theorem mem_indexList_iff {α : Type*} (l : List α) (base : ℕ) (x : α) (j : ℕ) :
    (x, j) ∈ indexList base l ↔ base ≤ j ∧ l[j - base]? = some x := by
  induction l generalizing base with
  | nil => simp [indexList]
  | cons a t iht =>
    simp only [indexList, List.mem_cons, Prod.mk.injEq, iht]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨hle, hget⟩)
      · exact ⟨le_rfl, by simp⟩
      · refine ⟨by omega, ?_⟩
        have hsub : j - base = (j - (base + 1)) + 1 := by omega
        rw [hsub]; exact hget
    · rintro ⟨hle, hget⟩
      by_cases hjb : j = base
      · left; subst hjb; simp at hget; exact ⟨hget.symm, rfl⟩
      · right
        have hsub : j - base = (j - (base + 1)) + 1 := by omega
        rw [hsub] at hget
        exact ⟨by omega, hget⟩

/-- Specification of `indexList` on a strictly increasing list: length, sortedness, exact
predecessor lookup for every member, and order isomorphism between keys and indices. -/
public theorem indexList_spec {α : Type*} [LinearOrder α] (xs : List α) (start : ℕ)
    (hpw : xs.Pairwise (· < ·)) :
    (indexList start xs).length = xs.length ∧
      (indexList start xs).Pairwise (fun a b ↦ a.1 ≤ b.1) ∧
      (∀ x ∈ xs, ∃ idx, idx < start + xs.length ∧ start ≤ idx ∧
        ((indexList start xs).filter fun p ↦ decide (p.1 ≤ x)).getLast? = some (x, idx)) ∧
      (∀ p ∈ indexList start xs, ∀ q ∈ indexList start xs, p.1 < q.1 ↔ p.2 < q.2) := by
  induction xs generalizing start with
  | nil => simp [indexList]
  | cons a l ih =>
    rw [List.pairwise_cons] at hpw
    obtain ⟨hlen, hpw_l, hlast, hord⟩ := ih (start + 1) hpw.2
    have hmem_gt : ∀ p ∈ indexList (start + 1) l, a < p.1 ∧ start < p.2 := by
      have aux : ∀ (ys : List α) (s : ℕ), (∀ y ∈ ys, a < y) → start < s →
          ∀ p ∈ indexList s ys, a < p.1 ∧ start < p.2 := by
        intro ys
        induction ys with
        | nil => intro _ _ _ _ hm; simp [indexList] at hm
        | cons y ys' ihy =>
          intro s hy hs p hp
          rcases List.mem_cons.mp hp with rfl | htl
          · exact ⟨hy y (by simp), hs⟩
          · exact ihy (s + 1) (fun z hz ↦ hy z (List.mem_cons_of_mem _ hz)) (by omega) p htl
      exact aux l (start + 1) hpw.1 (by omega)
    refine ⟨by simp [indexList, hlen], ?_, ?_, ?_⟩
    · simp only [indexList, List.pairwise_cons]
      exact ⟨fun p hp ↦ le_of_lt (hmem_gt p hp).1, hpw_l⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hxl
      · refine ⟨start, by simp, le_rfl, ?_⟩
        have hnil : ((indexList (start + 1) l).filter fun p ↦ decide (p.1 ≤ x)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro p hp
          simp [not_le.mpr (hmem_gt p hp).1]
        simp [indexList, hnil]
      · obtain ⟨idx, hlt, hge, heq⟩ := hlast x hxl
        have hne : ((indexList (start + 1) l).filter fun p ↦ decide (p.1 ≤ x)) ≠ [] := by
          intro hnil
          rw [hnil] at heq
          simp at heq
        refine ⟨idx, by simp; omega, by omega, ?_⟩
        simp [indexList, le_of_lt (hpw.1 x hxl), List.getLast?_cons_of_ne_nil hne, heq]
    · intro p hp q hq
      rcases List.mem_cons.mp hp with rfl | hpl <;> rcases List.mem_cons.mp hq with rfl | hql
      · simp
      · have h := hmem_gt q hql
        simp [h.1, h.2]
      · have h := hmem_gt p hpl
        simp [not_lt_of_gt h.1, not_lt_of_gt h.2]
      · exact hord p hpl q hql

/-- Insert a list of active walls into a `WallTree`, accumulating steps. -/
public def WallTree.insertList {α : Type*} (d base : ℕ) :
    List (ActiveWall α) → WallTree α → Timed (WallTree α)
  | [], t => ⟨t, 1⟩
  | w :: ws, t =>
    let r1 := t.insert d base w
    let r2 := WallTree.insertList d base ws r1.val
    ⟨r2.val, r1.steps + r2.steps⟩

/-- Inserting a sorted list of fresh walls all strictly greater in rank than every existing wall
appends them to `toList` and takes `≤ ws.length * (d + 1) + 1` steps. -/
public theorem WallTree.insertList_append_spec {α : Type*} (d : ℕ) :
    ∀ (ws : List (ActiveWall α)) (t : WallTree α),
      t.Valid d 0 →
      ws.Pairwise (fun a b ↦ a.rank < b.rank) →
      (∀ w ∈ ws, w.rank < 2 ^ d) →
      (∀ u ∈ t.toList, ∀ w ∈ ws, u.rank < w.rank) →
      let r := WallTree.insertList d 0 ws t
      r.val.Valid d 0 ∧
        r.val.toList = t.toList ++ ws ∧
        r.steps ≤ ws.length * (d + 1) + 1 := by
  intro ws
  induction ws with
  | nil =>
    intro t hv _ _ _
    simp [WallTree.insertList, hv]
  | cons w rest ih =>
    intro t hv hpw hlt hlt_t
    rw [List.pairwise_cons] at hpw
    have hfresh : ∀ u ∈ t.toList, u.rank ≠ w.rank := fun u hu ↦
      ne_of_lt (hlt_t u hu w (by simp))
    obtain ⟨hv1, hl1, hs1⟩ := WallTree.insert_spec w hv (Nat.zero_le _)
      (by simpa using hlt w (by simp)) hfresh
    have htl_all : (t.toList.filter fun u ↦ decide (u.rank < w.rank)) = t.toList := by
      rw [List.filter_eq_self]
      intro u hu
      exact decide_eq_true (hlt_t u hu w (by simp))
    have hgt_nil : (t.toList.filter fun u ↦ decide (w.rank < u.rank)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro u hu
      simp [not_lt.mpr (le_of_lt (hlt_t u hu w (by simp)))]
    rw [htl_all, hgt_nil] at hl1
    have hlt_t1 : ∀ u ∈ (t.insert d 0 w).val.toList, ∀ w' ∈ rest, u.rank < w'.rank := by
      intro u hu w' hw'
      rw [hl1] at hu
      rcases List.mem_append.mp hu with hut | huw
      · exact hlt_t u hut w' (List.mem_cons_of_mem _ hw')
      · simp only [List.mem_singleton] at huw
        subst huw
        exact hpw.1 w' hw'
    obtain ⟨hv2, hl2, hs2⟩ := ih (t.insert d 0 w).val hv1 hpw.2
      (fun w' hw' ↦ hlt w' (List.mem_cons_of_mem _ hw')) hlt_t1
    refine ⟨hv2, ?_, ?_⟩
    · simp only [WallTree.insertList, hl2, hl1, List.append_assoc, List.singleton_append]
    · simp only [WallTree.insertList, List.length_cons]
      nlinarith

/-- Any element remaining in `(WallTree.insertList d base ws t).val.toList` was either already in
`t.toList` or belongs to `ws`. -/
public theorem WallTree.mem_insertList_toList {α : Type*} (d base : ℕ) :
    ∀ (ws : List (ActiveWall α)) (t : WallTree α) (u : ActiveWall α),
      u ∈ (WallTree.insertList d base ws t).val.toList → u ∈ t.toList ∨ u ∈ ws := by
  have hins : ∀ (dd bb : ℕ) (w : ActiveWall α) (tt : WallTree α) (z : ActiveWall α),
      z ∈ (tt.insert dd bb w).val.toList → z ∈ tt.toList ∨ z = w := by
    intro dd
    induction dd with
    | zero =>
      intro bb w tt z hz
      cases tt with
      | leaf _ =>
        simp only [WallTree.insert, WallTree.toList, List.mem_singleton] at hz
        exact Or.inr hz
      | branch _ _ _ =>
        simp only [WallTree.insert] at hz
        exact Or.inl hz
    | succ dd ihd =>
      intro bb w tt z hz
      cases tt with
      | leaf _ =>
        simp only [WallTree.insert] at hz
        exact Or.inl hz
      | branch _ l r =>
        unfold WallTree.insert at hz
        dsimp only at hz
        split_ifs at hz
        · simp only [WallTree.toList, List.mem_append] at hz
          rcases hz with hl | hr
          · rcases ihd bb w l z hl with h | h
            · exact Or.inl (by simp [WallTree.toList, h])
            · exact Or.inr h
          · exact Or.inl (by simp [WallTree.toList, hr])
        · simp only [WallTree.toList, List.mem_append] at hz
          rcases hz with hl | hr
          · exact Or.inl (by simp [WallTree.toList, hl])
          · rcases ihd (bb + 2 ^ dd) w r z hr with h | h
            · exact Or.inl (by simp [WallTree.toList, h])
            · exact Or.inr h
  intro ws
  induction ws with
  | nil => intro t u hu; exact Or.inl hu
  | cons w tl ih =>
    intro t u hu
    rcases ih (t.insert d base w).val u hu with ht1 | htl1
    · rcases hins d base w t u ht1 with h | rfl
      · exact Or.inl h
      · exact Or.inr (by simp)
    · exact Or.inr (List.mem_cons_of_mem _ htl1)

end Papers.arxiv_2603_11898
