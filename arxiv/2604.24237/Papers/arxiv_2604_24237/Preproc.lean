module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simeon Pawlowski, Vincent Froese,
   "Computational Complexity of the Interval Ordering Problem", arXiv:2604.24237,
   https://arxiv.org/abs/2604.24237. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_24237.SortingAndCompression
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Preprocessing Covered Intervals and Sizes in `O(n^3)` Time (Lemma 3)

This module formalizes Lemma 3 (`lem:preproc`) from Section 3 of Pawlowski and Froese
(arXiv:2604.24237): given a coordinate-compressed interval instance `ci`, compute all covered
intervals `𝒞*_ℐ` in topological order with respect to proper subinterval inclusion, their `O(1)`
membership and containment-count tables (`isCovered`, `containedCount`), and the top-level interval
components of `C(ℐ)`, all in `O(n^3)` time.

## Main definitions

* `Papers.arxiv_2604_24237.tallyRangeM`, `checkCoveredPairM`, `computeTopCompsM`: sweep-line
  subroutines in `O(n + m)` time.
* `Papers.arxiv_2604_24237.preprocCoveredIntervalsM`: full `O(n^3)` preprocessing algorithm
  (Lemma 3).

## Main results

* `preprocCoveredIntervalsM_time_le` (Lemma 3, `lem:preproc`): runs in `O(n^3)` time.
* `preprocCoveredIntervalsM_spec` (Lemma 3, `lem:preproc`): establishes `ValidPreproc`,
  `|𝒞*_ℐ| ≤ n^2`, and the exact top-level interval decomposition of `C(ℐ)`.
-/

public section

namespace Papers.arxiv_2604_24237

open Cslib.Algorithms.Lean (TimeM)

/-! ### Sweep-line subroutines for covered-interval detection -/

/-- Sweep-line tally of intervals contained in `[l, r)` in `O(n + m)` time. -/
@[expose] def tallyRangeAuxM (l r : ℕ) :
    List CompressedInterval → ℕ → Array ℕ → Array ℕ → TimeM ℕ (ℕ × Array ℕ × Array ℕ)
  | [], cnt, starts, ends => do
    TimeM.tick 1
    return (cnt, starts, ends)
  | cI :: rest, cnt, starts, ends => do
    TimeM.tick 1
    if decide (l ≤ cI.l ∧ cI.r ≤ r) then
      let starts' := starts.setIfInBounds cI.l (starts.getD cI.l 0 + 1)
      let ends' := ends.setIfInBounds cI.r (ends.getD cI.r 0 + 1)
      tallyRangeAuxM l r rest (cnt + 1) starts' ends'
    else
      tallyRangeAuxM l r rest cnt starts ends

/-- Initialize `starts`/`ends` arrays of size `m` and tally intervals in `[l, r)`. -/
@[expose] def tallyRangeM (m l r : ℕ) (intervals : List CompressedInterval) :
    TimeM ℕ (ℕ × Array ℕ × Array ℕ) := do
  TimeM.tick m
  tallyRangeAuxM l r intervals 0 (Array.replicate m 0) (Array.replicate m 0)

private theorem tallyRangeAuxM_time (l r : ℕ) (intervals : List CompressedInterval)
    (cnt : ℕ) (starts ends : Array ℕ) :
    (tallyRangeAuxM l r intervals cnt starts ends).time = intervals.length + 1 := by
  induction intervals generalizing cnt starts ends with
  | nil => simp [tallyRangeAuxM]
  | cons cI rest ih =>
    unfold tallyRangeAuxM
    simp only [TimeM.time_bind, TimeM.time_tick, List.length_cons]
    split_ifs <;> rw [ih] <;> omega

private theorem tallyRangeM_time (m l r : ℕ) (intervals : List CompressedInterval) :
    (tallyRangeM m l r intervals).time = m + intervals.length + 1 := by
  unfold tallyRangeM
  simp only [TimeM.time_bind, TimeM.time_tick, tallyRangeAuxM_time]
  omega

private theorem tallyRangeAuxM_spec (m l r : ℕ) (intervals : List CompressedInterval)
    (cnt : ℕ) (starts ends : Array ℕ) (hs : starts.size = m) (he : ends.size = m) :
    let res := (tallyRangeAuxM l r intervals cnt starts ends).ret
    res.1 = cnt + (intervals.filter (fun cI => decide (l ≤ cI.l ∧ cI.r ≤ r))).length ∧
    res.2.1.size = m ∧ res.2.2.size = m ∧
    (∀ i : ℕ, i < m → res.2.1.getD i 0 = starts.getD i 0 +
      (intervals.filter (fun cI => decide (l ≤ cI.l ∧ cI.r ≤ r ∧ cI.l = i))).length) ∧
    (∀ i : ℕ, i < m → res.2.2.getD i 0 = ends.getD i 0 +
      (intervals.filter (fun cI => decide (l ≤ cI.l ∧ cI.r ≤ r ∧ cI.r = i))).length) := by
  induction intervals generalizing cnt starts ends with
  | nil => simp [tallyRangeAuxM, hs, he]
  | cons cI rest ih =>
    unfold tallyRangeAuxM
    simp only [TimeM.ret_bind]
    by_cases hcond : l ≤ cI.l ∧ cI.r ≤ r
    · have hdec : decide (l ≤ cI.l ∧ cI.r ≤ r) = true := decide_eq_true hcond
      simp only [hdec, ↓reduceIte]
      set starts' := starts.setIfInBounds cI.l (starts.getD cI.l 0 + 1)
      set ends' := ends.setIfInBounds cI.r (ends.getD cI.r 0 + 1)
      have hs' : starts'.size = m := by simp [starts', hs]
      have he' : ends'.size = m := by simp [ends', he]
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih (cnt + 1) starts' ends' hs' he'
      refine ⟨?_, h2, h3, ?_, ?_⟩
      · simp only [List.filter_cons, hdec, ↓reduceIte, List.length_cons]
        omega
      · intro i hi
        rw [h4 i hi]
        have hget : starts'.getD i 0 = starts.getD i 0 + (if cI.l = i then 1 else 0) := by
          unfold starts' Array.getD
          by_cases heq : cI.l = i
          · subst heq; simp [hs, hi]
          · simp [hs, hi, heq]
        rw [hget]
        simp only [List.filter_cons]
        by_cases heq : cI.l = i
        · have hd : decide (l ≤ cI.l ∧ cI.r ≤ r ∧ cI.l = i) = true :=
            decide_eq_true ⟨hcond.1, hcond.2, heq⟩
          rw [hd]; simp only [heq, ↓reduceIte, List.length_cons]; omega
        · have hd : decide (l ≤ cI.l ∧ cI.r ≤ r ∧ cI.l = i) = false :=
            decide_eq_false (fun h => heq h.2.2)
          rw [hd]; simp only [heq, ↓reduceIte, Bool.false_eq_true]; omega
      · intro i hi
        rw [h5 i hi]
        have hget : ends'.getD i 0 = ends.getD i 0 + (if cI.r = i then 1 else 0) := by
          unfold ends' Array.getD
          by_cases heq : cI.r = i
          · subst heq; simp [he, hi]
          · simp [he, hi, heq]
        rw [hget]
        simp only [List.filter_cons]
        by_cases heq : cI.r = i
        · have hd : decide (l ≤ cI.l ∧ cI.r ≤ r ∧ cI.r = i) = true :=
            decide_eq_true ⟨hcond.1, hcond.2, heq⟩
          rw [hd]; simp only [heq, ↓reduceIte, List.length_cons]; omega
        · have hd : decide (l ≤ cI.l ∧ cI.r ≤ r ∧ cI.r = i) = false :=
            decide_eq_false (fun h => heq h.2.2)
          rw [hd]; simp only [heq, ↓reduceIte, Bool.false_eq_true]; omega
    · have hdec : decide (l ≤ cI.l ∧ cI.r ≤ r) = false := decide_eq_false hcond
      simp only [hdec, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih cnt starts ends hs he
      refine ⟨?_, h2, h3, ?_, ?_⟩
      · simp only [List.filter_cons, hdec, Bool.false_eq_true, ↓reduceIte]; exact h1
      · intro i hi
        have hd : decide (l ≤ cI.l ∧ cI.r ≤ r ∧ cI.l = i) = false :=
          decide_eq_false (fun h => hcond ⟨h.1, h.2.1⟩)
        simp only [List.filter_cons, hd, Bool.false_eq_true, ↓reduceIte]; exact h4 i hi
      · intro i hi
        have hd : decide (l ≤ cI.l ∧ cI.r ≤ r ∧ cI.r = i) = false :=
          decide_eq_false (fun h => hcond ⟨h.1, h.2.1⟩)
        simp only [List.filter_cons, hd, Bool.false_eq_true, ↓reduceIte]; exact h5 i hi

private theorem active_step_identity (l r k : ℕ) (intervals : List CompressedInterval) :
    (intervals.filter (fun cI => decide (l ≤ cI.l ∧ cI.r ≤ r ∧ cI.l < k ∧ k ≤ cI.r))).length +
    (intervals.filter (fun cI => decide (l ≤ cI.l ∧ cI.r ≤ r ∧ cI.l = k))).length =
    (intervals.filter (fun cI => decide (l ≤ cI.l ∧ cI.r ≤ r ∧ cI.l ≤ k ∧ k < cI.r))).length +
    (intervals.filter (fun cI => decide (l ≤ cI.l ∧ cI.r ≤ r ∧ cI.r = k))).length := by
  induction intervals with
  | nil => simp
  | cons cI rest ih =>
    have hlt := cI.lt
    simp only [List.filter_cons]
    by_cases h1 : l ≤ cI.l ∧ cI.r ≤ r
    · rcases lt_trichotomy cI.l k with hl | hl | hl <;>
        rcases lt_trichotomy k cI.r with hr | hr | hr
      · have hA : decide (l ≤ cI.l ∧ cI.r ≤ r ∧ cI.l < k ∧ k ≤ cI.r) = true :=
          decide_eq_true ⟨h1.1, h1.2, hl, le_of_lt hr⟩
        have hB : decide (l ≤ cI.l ∧ cI.r ≤ r ∧ cI.l = k) = false := decide_eq_false (by omega)
        have hC : decide (l ≤ cI.l ∧ cI.r ≤ r ∧ cI.l ≤ k ∧ k < cI.r) = true :=
          decide_eq_true ⟨h1.1, h1.2, le_of_lt hl, hr⟩
        have hD : decide (l ≤ cI.l ∧ cI.r ≤ r ∧ cI.r = k) = false := decide_eq_false (by omega)
        simp only [hA, hB, hC, hD, ↓reduceIte, Bool.false_eq_true, List.length_cons]; omega
      · have hA : decide (l ≤ cI.l ∧ cI.r ≤ r ∧ cI.l < k ∧ k ≤ cI.r) = true :=
          decide_eq_true ⟨h1.1, h1.2, hl, by omega⟩
        have hB : decide (l ≤ cI.l ∧ cI.r ≤ r ∧ cI.l = k) = false := decide_eq_false (by omega)
        have hC : decide (l ≤ cI.l ∧ cI.r ≤ r ∧ cI.l ≤ k ∧ k < cI.r) = false :=
          decide_eq_false (by omega)
        have hD : decide (l ≤ cI.l ∧ cI.r ≤ r ∧ cI.r = k) = true :=
          decide_eq_true ⟨h1.1, h1.2, hr.symm⟩
        simp only [hA, hB, hC, hD, ↓reduceIte, Bool.false_eq_true, List.length_cons]; omega
      · have hA : decide (l ≤ cI.l ∧ cI.r ≤ r ∧ cI.l < k ∧ k ≤ cI.r) = false :=
          decide_eq_false (by omega)
        have hB : decide (l ≤ cI.l ∧ cI.r ≤ r ∧ cI.l = k) = false := decide_eq_false (by omega)
        have hC : decide (l ≤ cI.l ∧ cI.r ≤ r ∧ cI.l ≤ k ∧ k < cI.r) = false :=
          decide_eq_false (by omega)
        have hD : decide (l ≤ cI.l ∧ cI.r ≤ r ∧ cI.r = k) = false := decide_eq_false (by omega)
        simp only [hA, hB, hC, hD, Bool.false_eq_true, ↓reduceIte]; exact ih
      · have hA : decide (l ≤ cI.l ∧ cI.r ≤ r ∧ cI.l < k ∧ k ≤ cI.r) = false :=
          decide_eq_false (by omega)
        have hB : decide (l ≤ cI.l ∧ cI.r ≤ r ∧ cI.l = k) = true :=
          decide_eq_true ⟨h1.1, h1.2, hl⟩
        have hC : decide (l ≤ cI.l ∧ cI.r ≤ r ∧ cI.l ≤ k ∧ k < cI.r) = true :=
          decide_eq_true ⟨h1.1, h1.2, by omega, hr⟩
        have hD : decide (l ≤ cI.l ∧ cI.r ≤ r ∧ cI.r = k) = false := decide_eq_false (by omega)
        simp only [hA, hB, hC, hD, ↓reduceIte, Bool.false_eq_true, List.length_cons]; omega
      · omega
      · omega
      · have hA : decide (l ≤ cI.l ∧ cI.r ≤ r ∧ cI.l < k ∧ k ≤ cI.r) = false :=
          decide_eq_false (by omega)
        have hB : decide (l ≤ cI.l ∧ cI.r ≤ r ∧ cI.l = k) = false := decide_eq_false (by omega)
        have hC : decide (l ≤ cI.l ∧ cI.r ≤ r ∧ cI.l ≤ k ∧ k < cI.r) = false :=
          decide_eq_false (by omega)
        have hD : decide (l ≤ cI.l ∧ cI.r ≤ r ∧ cI.r = k) = false := decide_eq_false (by omega)
        simp only [hA, hB, hC, hD, Bool.false_eq_true, ↓reduceIte]; exact ih
      · omega
      · omega
    · have ha : decide (l ≤ cI.l ∧ cI.r ≤ r ∧ cI.l < k ∧ k ≤ cI.r) = false :=
        decide_eq_false (fun h => h1 ⟨h.1, h.2.1⟩)
      have hb : decide (l ≤ cI.l ∧ cI.r ≤ r ∧ cI.l = k) = false :=
        decide_eq_false (fun h => h1 ⟨h.1, h.2.1⟩)
      have hc : decide (l ≤ cI.l ∧ cI.r ≤ r ∧ cI.l ≤ k ∧ k < cI.r) = false :=
        decide_eq_false (fun h => h1 ⟨h.1, h.2.1⟩)
      have hd : decide (l ≤ cI.l ∧ cI.r ≤ r ∧ cI.r = k) = false :=
        decide_eq_false (fun h => h1 ⟨h.1, h.2.1⟩)
      simp only [ha, hb, hc, hd, Bool.false_eq_true, ↓reduceIte]
      exact ih

/-- Linear sweep over cells `k, k+1, ..., r - 1` checking if every cell has `active > 0`. -/
@[expose] def sweepAllCoveredM (starts ends : Array ℕ) (r : ℕ) (k active : ℕ) : TimeM ℕ Bool :=
  if _h : k < r then do
    TimeM.tick 1
    let active' := active + starts.getD k 0 - ends.getD k 0
    if active' == 0 then
      return false
    else
      sweepAllCoveredM starts ends r (k + 1) active'
  else do
    TimeM.tick 1
    return true
termination_by r - k

private theorem sweepAllCoveredM_time_le (starts ends : Array ℕ) (r k active : ℕ) :
    (sweepAllCoveredM starts ends r k active).time ≤ (r - k) + 1 := by
  fun_induction sweepAllCoveredM starts ends r k active with
  | case1 k active h ih =>
    simp only [TimeM.time_bind, TimeM.time_tick]
    split_ifs
    · simp only [TimeM.time_pure]; omega
    · omega
  | case2 k active h => simp

private theorem sweepAllCoveredM_spec {m l r : ℕ} (hr : r ≤ m)
    {intervals : List CompressedInterval} {starts ends : Array ℕ}
    (hstarts : ∀ i < m, starts.getD i 0 =
      (intervals.filter (fun cI => decide (l ≤ cI.l ∧ cI.r ≤ r ∧ cI.l = i))).length)
    (hends : ∀ i < m, ends.getD i 0 =
      (intervals.filter (fun cI => decide (l ≤ cI.l ∧ cI.r ≤ r ∧ cI.r = i))).length)
    (k active : ℕ)
    (hact : active = (intervals.filter (fun cI =>
      decide (l ≤ cI.l ∧ cI.r ≤ r ∧ cI.l < k ∧ k ≤ cI.r))).length) :
    (sweepAllCoveredM starts ends r k active).ret = true ↔
      ∀ j : ℕ, k ≤ j → j < r →
        ∃ cI ∈ intervals, l ≤ cI.l ∧ cI.r ≤ r ∧ cI.l ≤ j ∧ j < cI.r := by
  fun_induction sweepAllCoveredM starts ends r k active with
  | case1 k active h ih =>
    simp only [TimeM.ret_bind]
    set active' := active + starts.getD k 0 - ends.getD k 0
    have hact' : active' = (intervals.filter (fun cI =>
        decide (l ≤ cI.l ∧ cI.r ≤ r ∧ cI.l ≤ k ∧ k < cI.r))).length := by
      have hid := active_step_identity l r k intervals
      have hs := hstarts k (lt_of_lt_of_le h hr)
      have he := hends k (lt_of_lt_of_le h hr)
      dsimp only [active']
      omega
    by_cases h0 : active' = 0
    · simp only [h0, beq_self_eq_true, ↓reduceIte, TimeM.ret_pure, Bool.false_eq_true, false_iff,
        not_forall, not_exists, not_and]
      refine ⟨k, le_refl k, h, fun cI hcI h1 h2 h3 h4 => ?_⟩
      have hmem : cI ∈ intervals.filter (fun cI =>
          decide (l ≤ cI.l ∧ cI.r ≤ r ∧ cI.l ≤ k ∧ k < cI.r)) :=
        List.mem_filter.mpr ⟨hcI, decide_eq_true ⟨h1, h2, h3, h4⟩⟩
      have hpos := List.length_pos_of_mem hmem
      omega
    · have hbeq : (active' == 0) = false := beq_false_of_ne h0
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      have hact_next : active' = (intervals.filter (fun cI =>
          decide (l ≤ cI.l ∧ cI.r ≤ r ∧ cI.l < k + 1 ∧ k + 1 ≤ cI.r))).length :=
        hact'
      rw [ih hact_next]
      constructor
      · intro hall j hkj hjr
        rcases eq_or_lt_of_le hkj with rfl | hlt
        · have hne : (intervals.filter (fun cI =>
              decide (l ≤ cI.l ∧ cI.r ≤ r ∧ cI.l ≤ k ∧ k < cI.r))) ≠ [] := by
            intro hempty; rw [hempty] at hact'; simp at hact'; omega
          obtain ⟨cI, hcI⟩ := List.exists_mem_of_ne_nil _ hne
          obtain ⟨hcI_m, hdec⟩ := List.mem_filter.mp hcI
          exact ⟨cI, hcI_m, of_decide_eq_true hdec⟩
        · exact hall j (by omega) hjr
      · intro hall j hkj hjr
        exact hall j (by omega) hjr
  | case2 k active h =>
    simp only [TimeM.ret_bind, TimeM.ret_pure, true_iff]
    intro j hkj hjr; omega

/-- Check in `O(n + m)` time whether `[l, r)` is a covered interval and return `|ℐ_{[l, r)}|`. -/
@[expose] def checkCoveredPairM (m l r : ℕ) (intervals : List CompressedInterval) :
    TimeM ℕ (Bool × ℕ) := do
  let res ← tallyRangeM m l r intervals
  let ok ← sweepAllCoveredM res.2.1 res.2.2 r l 0
  return (ok, res.1)

theorem checkCoveredPairM_time_le (m l r : ℕ) (hr : r ≤ m) (intervals : List CompressedInterval) :
    (checkCoveredPairM m l r intervals).time ≤ intervals.length + 2 * m + 2 := by
  unfold checkCoveredPairM
  simp only [TimeM.time_bind, TimeM.time_pure, tallyRangeM_time]
  have h2 := sweepAllCoveredM_time_le
    (tallyRangeM m l r intervals).ret.2.1 (tallyRangeM m l r intervals).ret.2.2 r l 0
  omega

/-- Sweep over `[0, m - 1)` extracting maximal runs of `active > 0` (top-level components of
`C(ℐ)`) in `O(n + m)` time. -/
@[expose] def sweepTopCompsAuxM (starts ends : Array ℕ) (limit k active : ℕ)
    (curStart : Option ℕ) : TimeM ℕ (List (ℕ × ℕ)) :=
  if _h : k < limit then do
    TimeM.tick 1
    let active' := active + starts.getD k 0 - ends.getD k 0
    if active' == 0 then
      match curStart with
      | none => sweepTopCompsAuxM starts ends limit (k + 1) 0 none
      | some s => do
        let tail ← sweepTopCompsAuxM starts ends limit (k + 1) 0 none
        return (s, k) :: tail
    else
      match curStart with
      | none => sweepTopCompsAuxM starts ends limit (k + 1) active' (some k)
      | some s => sweepTopCompsAuxM starts ends limit (k + 1) active' (some s)
  else do
    TimeM.tick 1
    match curStart with
    | none => return []
    | some s => return [(s, limit)]
termination_by limit - k

/-- Compute top-level interval components of `C(ℐ)` in `O(n + m)` time. -/
@[expose] def computeTopCompsM (m : ℕ) (intervals : List CompressedInterval) :
    TimeM ℕ (List (ℕ × ℕ)) := do
  let res ← tallyRangeM m 0 m intervals
  sweepTopCompsAuxM res.2.1 res.2.2 (m - 1) 0 0 none

private theorem sweepTopCompsAuxM_time_le (starts ends : Array ℕ) (limit k active : ℕ)
    (curStart : Option ℕ) :
    (sweepTopCompsAuxM starts ends limit k active curStart).time ≤ (limit - k) + 1 := by
  fun_induction sweepTopCompsAuxM starts ends limit k active curStart with
  | case1 k active curStart h ih1 ih2 ih3 =>
    simp only [TimeM.time_bind, TimeM.time_tick]
    split_ifs <;> cases curStart with
    | none => simp only; omega
    | some s =>
      simp only [TimeM.time_bind, TimeM.time_pure]
      have := ih3 s
      omega
  | case2 k active curStart h =>
    simp only [TimeM.time_bind, TimeM.time_tick]
    cases curStart <;> simp

private theorem sweepTopCompsAuxM_spec {m limit : ℕ} (hlim : limit < m)
    {intervals : List CompressedInterval}
    (hbd_int : ∀ cI ∈ intervals, cI.r < m)
    {starts ends : Array ℕ}
    (hstarts : ∀ i < m, starts.getD i 0 =
      (intervals.filter (fun cI => decide (0 ≤ cI.l ∧ cI.r ≤ m ∧ cI.l = i))).length)
    (hends : ∀ i < m, ends.getD i 0 =
      (intervals.filter (fun cI => decide (0 ≤ cI.l ∧ cI.r ≤ m ∧ cI.r = i))).length)
    (k active : ℕ) (hk : k ≤ limit) (curStart : Option ℕ)
    (hact : active = (intervals.filter (fun cI =>
      decide (0 ≤ cI.l ∧ cI.r ≤ m ∧ cI.l < k ∧ k ≤ cI.r))).length)
    (hcur : match curStart with
      | none => True
      | some s => s < k ∧ ∀ j, s ≤ j → j < k → ∃ cI ∈ intervals, cI.l ≤ j ∧ j < cI.r) :
    let out := (sweepTopCompsAuxM starts ends limit k active curStart).ret
    out.Pairwise (fun a b => a.2 < b.1) ∧
    (∀ q ∈ out, q.1 < q.2 ∧ q.2 ≤ limit ∧
      (match curStart with | none => k ≤ q.1 | some s => s ≤ q.1)) ∧
    (∀ j : ℕ, (j < limit ∧
      ((match curStart with | none => False | some s => s ≤ j ∧ j < k) ∨
       (k ≤ j ∧ ∃ cI ∈ intervals, cI.l ≤ j ∧ j < cI.r))) ↔
      ∃ q ∈ out, q.1 ≤ j ∧ j < q.2) := by
  fun_induction sweepTopCompsAuxM starts ends limit k active curStart with
  | case1 k active curStart h ih1 ih2 ih3 =>
    simp only [TimeM.ret_bind]
    set active' := active + starts.getD k 0 - ends.getD k 0
    have hact' : active' = (intervals.filter (fun cI =>
        decide (0 ≤ cI.l ∧ cI.r ≤ m ∧ cI.l ≤ k ∧ k < cI.r))).length := by
      have hid := active_step_identity 0 m k intervals
      have hs := hstarts k (lt_trans h hlim)
      have he := hends k (lt_trans h hlim)
      dsimp only [active']; omega
    have hact_next : active' = (intervals.filter (fun cI =>
        decide (0 ≤ cI.l ∧ cI.r ≤ m ∧ cI.l < k + 1 ∧ k + 1 ≤ cI.r))).length :=
      hact'
    by_cases h0 : active' = 0
    · have hno_k : ∀ cI ∈ intervals, ¬ (cI.l ≤ k ∧ k < cI.r) := by
        intro cI hcI hcov
        have hmem : cI ∈ intervals.filter (fun cI =>
            decide (0 ≤ cI.l ∧ cI.r ≤ m ∧ cI.l ≤ k ∧ k < cI.r)) :=
          List.mem_filter.mpr ⟨hcI, decide_eq_true ⟨Nat.zero_le _, le_of_lt (hbd_int cI hcI),
            hcov.1, hcov.2⟩⟩
        have := List.length_pos_of_mem hmem; omega
      have hact0 : 0 = (intervals.filter (fun cI =>
          decide (0 ≤ cI.l ∧ cI.r ≤ m ∧ cI.l < k + 1 ∧ k + 1 ≤ cI.r))).length := h0 ▸ hact_next
      simp only [h0, beq_self_eq_true, ↓reduceIte]
      cases curStart with
      | none =>
        obtain ⟨hpw, hbd, hiff⟩ := ih1 (by omega) hact0 trivial
        refine ⟨hpw, fun q hq => ⟨(hbd q hq).1, (hbd q hq).2.1, by have := (hbd q hq).2.2; omega⟩,
          fun j => ?_⟩
        rw [← hiff j]
        simp only [false_or]
        constructor
        · rintro ⟨hj, hkj, cI, hcI, h1, h2⟩
          have hne : j ≠ k := fun heq => hno_k cI hcI (heq ▸ ⟨h1, h2⟩)
          exact ⟨hj, by omega, cI, hcI, h1, h2⟩
        · rintro ⟨hj, hkj, cI, hcI, h1, h2⟩
          exact ⟨hj, by omega, cI, hcI, h1, h2⟩
      | some s =>
        obtain ⟨hpw, hbd, hiff⟩ := ih1 (by omega) hact0 trivial
        simp only [TimeM.ret_bind, TimeM.ret_pure]
        refine ⟨List.pairwise_cons.mpr ⟨fun q hq => by have := (hbd q hq).2.2; omega, hpw⟩,
          fun q hq => ?_, fun j => ?_⟩
        · rcases List.mem_cons.mp hq with rfl | hq'
          · exact ⟨hcur.1, le_of_lt h, le_refl _⟩
          · have := hbd q hq'; exact ⟨this.1, this.2.1, by omega⟩
        · simp only [List.mem_cons, exists_eq_or_imp, ← hiff j, false_or]
          constructor
          · rintro ⟨hj, (⟨h1, h2⟩ | ⟨hkj, cI, hcI, h1, h2⟩)⟩
            · exact Or.inl ⟨h1, h2⟩
            · have hne : j ≠ k := fun heq => hno_k cI hcI (heq ▸ ⟨h1, h2⟩)
              exact Or.inr ⟨hj, by omega, cI, hcI, h1, h2⟩
          · rintro (⟨h1, h2⟩ | ⟨hj, hkj, cI, hcI, h1, h2⟩)
            · exact ⟨by omega, Or.inl ⟨h1, h2⟩⟩
            · exact ⟨hj, Or.inr ⟨by omega, cI, hcI, h1, h2⟩⟩
    · have hbeq : (active' == 0) = false := beq_false_of_ne h0
      have hex_k : ∃ cI ∈ intervals, cI.l ≤ k ∧ k < cI.r := by
        have hne : intervals.filter (fun cI =>
            decide (0 ≤ cI.l ∧ cI.r ≤ m ∧ cI.l ≤ k ∧ k < cI.r)) ≠ [] := by
          intro hempty; rw [hempty] at hact'; simp at hact'; omega
        obtain ⟨cI, hcI⟩ := List.exists_mem_of_ne_nil _ hne
        obtain ⟨hcI_m, hdec⟩ := List.mem_filter.mp hcI
        have h' := of_decide_eq_true hdec
        exact ⟨cI, hcI_m, h'.2.2.1, h'.2.2.2⟩
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      cases curStart with
      | none =>
        have hcur_next : k < k + 1 ∧ ∀ j, k ≤ j → j < k + 1 →
            ∃ cI ∈ intervals, cI.l ≤ j ∧ j < cI.r := by
          refine ⟨by omega, fun j h1 h2 => ?_⟩
          have hjk : j = k := by omega
          rw [hjk]; exact hex_k
        obtain ⟨hpw, hbd, hiff⟩ := ih2 (by omega) hact_next hcur_next
        refine ⟨hpw, hbd, fun j => ?_⟩
        rw [← hiff j]
        simp only [false_or]
        constructor
        · rintro ⟨hj, hkj, cI, hcI, h1, h2⟩
          by_cases hjk : j = k
          · exact ⟨hj, Or.inl ⟨by omega, by omega⟩⟩
          · exact ⟨hj, Or.inr ⟨by omega, cI, hcI, h1, h2⟩⟩
        · rintro ⟨hj, (⟨h1, h2⟩ | ⟨hkj, cI, hcI, h1, h2⟩)⟩
          · have hjk : j = k := by omega
            rw [hjk]; exact ⟨by omega, le_refl _, hex_k⟩
          · exact ⟨hj, by omega, cI, hcI, h1, h2⟩
      | some s =>
        have hcur_next : s < k + 1 ∧ ∀ j, s ≤ j → j < k + 1 →
            ∃ cI ∈ intervals, cI.l ≤ j ∧ j < cI.r := by
          refine ⟨by omega, fun j h1 h2 => ?_⟩
          by_cases hjk : j < k
          · exact hcur.2 j h1 hjk
          · have hjk' : j = k := by omega
            rw [hjk']; exact hex_k
        obtain ⟨hpw, hbd, hiff⟩ := ih3 s (by omega) hact_next hcur_next
        refine ⟨hpw, hbd, fun j => ?_⟩
        rw [← hiff j]
        constructor
        · rintro ⟨hj, (⟨h1, h2⟩ | ⟨hkj, cI, hcI, h1, h2⟩)⟩
          · exact ⟨hj, Or.inl ⟨h1, by omega⟩⟩
          · by_cases hjk : j = k
            · exact ⟨hj, Or.inl ⟨by omega, by omega⟩⟩
            · exact ⟨hj, Or.inr ⟨by omega, cI, hcI, h1, h2⟩⟩
        · rintro ⟨hj, (⟨h1, h2⟩ | ⟨hkj, cI, hcI, h1, h2⟩)⟩
          · by_cases hjk : j < k
            · exact ⟨hj, Or.inl ⟨h1, hjk⟩⟩
            · have hjk' : j = k := by omega
              rw [hjk']; exact ⟨by omega, Or.inr ⟨le_refl _, hex_k⟩⟩
          · exact ⟨hj, Or.inr ⟨by omega, cI, hcI, h1, h2⟩⟩
  | case2 k active curStart h =>
    simp only [TimeM.ret_bind]
    cases curStart with
    | none =>
      simp only [TimeM.ret_pure, List.Pairwise.nil, List.not_mem_nil, false_implies, implies_true,
        false_and, exists_false, iff_false, true_and, false_or]
      intro j; rintro ⟨hj, hkj, _⟩; omega
    | some s =>
      have hkeq : k = limit := by omega
      subst hkeq
      simp only [TimeM.ret_pure, List.pairwise_singleton, List.mem_singleton, forall_eq,
        exists_eq_left, true_and]
      refine ⟨⟨hcur.1, le_refl _, le_refl _⟩, fun j => ?_⟩
      constructor
      · rintro ⟨hj, (⟨h1, h2⟩ | ⟨h1, _⟩)⟩
        · exact ⟨h1, h2⟩
        · omega
      · rintro ⟨h1, h2⟩
        exact ⟨h2, Or.inl ⟨h1, h2⟩⟩

/-! ### Main `O(n^3)` preprocessing loop (Lemma 3, `lem:preproc`) -/

/-- Inner loop over `r` from `m - 1` down to `l + 1` (prepending covered pairs so that smaller `r`
comes earlier in `coveredList`). -/
@[expose] def preprocInnerM (m l : ℕ) (intervals : List CompressedInterval) :
    ℕ → List (ℕ × ℕ) → Array Bool → Array ℕ →
      TimeM ℕ (List (ℕ × ℕ) × Array Bool × Array ℕ)
  | 0, acc, isCov, cntTbl => do
    TimeM.tick 1
    return (acc, isCov, cntTbl)
  | r + 1, acc, isCov, cntTbl =>
    if l < r + 1 then do
      let res ← checkCoveredPairM m l (r + 1) intervals
      TimeM.tick 1
      let isCov' := gridTableSet isCov m l (r + 1) res.1
      let cntTbl' := gridTableSet cntTbl m l (r + 1) res.2
      let acc' := if res.1 then (l, r + 1) :: acc else acc
      preprocInnerM m l intervals r acc' isCov' cntTbl'
    else do
      TimeM.tick 1
      return (acc, isCov, cntTbl)

/-- Outer loop over `l` from `0` up to `m - 1` (prepending larger `l` later so larger `l` comes
earlier in `coveredList`). -/
@[expose] def preprocOuterM (m : ℕ) (intervals : List CompressedInterval) (l : ℕ)
    (acc : List (ℕ × ℕ)) (isCov : Array Bool) (cntTbl : Array ℕ) :
    TimeM ℕ (List (ℕ × ℕ) × Array Bool × Array ℕ) :=
  if _h : l < m then do
    let out ← preprocInnerM m l intervals (m - 1) acc isCov cntTbl
    preprocOuterM m intervals (l + 1) out.1 out.2.1 out.2.2
  else do
    TimeM.tick 1
    return (acc, isCov, cntTbl)
termination_by m - l

/-- **Lemma 3 (`lem:preproc`)**: Compute all covered intervals `𝒞*_ℐ` in topological order,
`isCovered`, `containedCount`, and the top-level components of `C(ℐ)` in `O(n^3)` time. -/
@[expose] def preprocCoveredIntervalsM (ci : CompressedInstance) :
    TimeM ℕ (List (ℕ × ℕ) × Array Bool × Array ℕ × List (ℕ × ℕ)) := do
  let m := ci.pts.size
  TimeM.tick (m * m)
  let out ← preprocOuterM m ci.intervals 0 []
    (gridTableInit m false) (gridTableInit m 0)
  let topComps ← computeTopCompsM m ci.intervals
  return (out.1, out.2.1, out.2.2, topComps)

private theorem preprocInnerM_time_le (m l : ℕ) (intervals : List CompressedInterval)
    (r : ℕ) (hr : r < m) (acc : List (ℕ × ℕ)) (isCov : Array Bool) (cntTbl : Array ℕ) :
    (preprocInnerM m l intervals r acc isCov cntTbl).time ≤
      r * (intervals.length + 2 * m + 3) + 1 := by
  induction r generalizing acc isCov cntTbl with
  | zero => simp [preprocInnerM]
  | succ r ih =>
    unfold preprocInnerM
    split_ifs with hlt
    · simp only [TimeM.time_bind, TimeM.time_tick]
      set res := (checkCoveredPairM m l (r + 1) intervals).ret
      have h1 := checkCoveredPairM_time_le m l (r + 1) (by omega) intervals
      have h2 := ih (by omega) (if res.1 then (l, r + 1) :: acc else acc)
        (gridTableSet isCov m l (r + 1) res.1) (gridTableSet cntTbl m l (r + 1) res.2)
      have hmul : (r + 1) * (intervals.length + 2 * m + 3) =
          r * (intervals.length + 2 * m + 3) + (intervals.length + 2 * m + 3) :=
        Nat.succ_mul _ _
      omega
    · simp

private theorem preprocOuterM_time_le (m : ℕ) (intervals : List CompressedInterval) (l : ℕ)
    (acc : List (ℕ × ℕ)) (isCov : Array Bool) (cntTbl : Array ℕ) :
    (preprocOuterM m intervals l acc isCov cntTbl).time ≤
      (m - l) * (m * (intervals.length + 2 * m + 3) + 1) + 1 := by
  fun_induction preprocOuterM m intervals l acc isCov cntTbl with
  | case1 l acc isCov cntTbl h ih =>
    simp only [TimeM.time_bind]
    have h1 := preprocInnerM_time_le m l intervals (m - 1) (by omega) acc isCov cntTbl
    have hle1 : (m - 1) * (intervals.length + 2 * m + 3) ≤ m * (intervals.length + 2 * m + 3) :=
      Nat.mul_le_mul_right _ (Nat.sub_le m 1)
    have hmul : (m - l) * (m * (intervals.length + 2 * m + 3) + 1) =
        (m - (l + 1)) * (m * (intervals.length + 2 * m + 3) + 1) +
        (m * (intervals.length + 2 * m + 3) + 1) := by
      have : m - l = (m - (l + 1)) + 1 := by omega
      rw [this, Nat.succ_mul]
    have h2 := ih (preprocInnerM m l intervals (m - 1) acc isCov cntTbl).ret
    omega
  | case2 l acc isCov cntTbl h =>
    simp

/-- **Lemma 3 (`lem:preproc`) running time**: `preprocCoveredIntervalsM` runs in `O(n^3)` time
whenever `m = ci.pts.size ≤ 2 * n`. -/
theorem preprocCoveredIntervalsM_time_le (ci : CompressedInstance)
    (hm : ci.pts.size ≤ 2 * ci.intervals.length) :
    let n := ci.intervals.length
    (preprocCoveredIntervalsM ci).time ≤ 24 * n ^ 3 + 18 * n ^ 2 + 7 * n + 4 := by
  unfold preprocCoveredIntervalsM
  simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure]
  set m := ci.pts.size
  set n := ci.intervals.length
  have h1 : (preprocOuterM m ci.intervals 0 [] (gridTableInit m false) (gridTableInit m 0)).time ≤
      m * (m * (n + 2 * m + 3) + 1) + 1 := by
    simpa only [Nat.sub_zero] using
      preprocOuterM_time_le m ci.intervals 0 [] (gridTableInit m false) (gridTableInit m 0)
  have h2 : (computeTopCompsM m ci.intervals).time ≤ n + 2 * m + 2 := by
    unfold computeTopCompsM
    simp only [TimeM.time_bind, tallyRangeM_time]
    have hs := sweepTopCompsAuxM_time_le
      (tallyRangeM m 0 m ci.intervals).ret.2.1 (tallyRangeM m 0 m ci.intervals).ret.2.2
      (m - 1) 0 0 none
    omega
  have hm2 : m * m ≤ 4 * n ^ 2 := by nlinarith
  have hm3 : m * (m * (n + 2 * m + 3) + 1) ≤ 20 * n ^ 3 + 12 * n ^ 2 + 2 * n := by
    nlinarith
  omega

/-- Auxiliary correctness bridge: cell-level coverage in `[l, r)` equals `IsCoveredInterval`. -/
private theorem isCoveredInterval_iff_cells {ℐ : Finset RealInterval} {ci : CompressedInstance}
    (hpts_sorted : ci.pts.toList.Pairwise (· < ·))
    (hbd : ∀ c ∈ ci.intervals, c.r < ci.pts.size)
    (hmem : ∀ I : RealInterval, I ∈ ℐ ↔
      ∃ c ∈ ci.intervals, ∃ hr : c.r < ci.pts.size,
        I.startPt = ci.pts[c.l]'(lt_trans c.lt hr) ∧ I.endPt = ci.pts[c.r]'hr)
    {l r : ℕ} (hlr : l < r) (hr : r < ci.pts.size) :
    IsCoveredInterval ℐ ⟨ci.pts[l]'(lt_trans hlr hr), ci.pts[r]'hr,
      (List.pairwise_iff_getElem.mp hpts_sorted) l r (lt_trans hlr hr) hr hlr⟩ ↔
    ∀ j : ℕ, l ≤ j → j < r →
      ∃ cI ∈ ci.intervals, l ≤ cI.l ∧ cI.r ≤ r ∧ cI.l ≤ j ∧ j < cI.r := by
  let g : EndpointGrid := ⟨ci.pts.toList, hpts_sorted⟩
  set C : RealInterval := g.intervalOfIdx l r hlr hr
  have hC_eq : (⟨ci.pts[l]'(lt_trans hlr hr), ci.pts[r]'hr,
      (List.pairwise_iff_getElem.mp hpts_sorted) l r (lt_trans hlr hr) hr hlr⟩ : RealInterval) =
      C := rfl
  rw [hC_eq]
  constructor
  · intro hcov j hlj hjr
    have hcov_ind : coveredArea (induced ℐ C.toSet) = C.toSet :=
      coveredArea_induced_eq_of_mem_coveredAreas
        (mem_coveredAreas.mpr (isCoveredInterval_iff.mp hcov))
    have hxC : ci.pts[j]'(lt_trans hjr hr) ∈ C.toSet := by
      refine ⟨g.getElem_le_getElem (lt_trans hlr hr) (lt_trans hjr hr) hlj,
        g.getElem_lt_getElem (lt_trans hjr hr) hr hjr⟩
    rw [← hcov_ind, mem_coveredArea] at hxC
    obtain ⟨I, hI_ind, hxI⟩ := hxC
    obtain ⟨hI_ℐ, hI_sub⟩ := mem_induced.mp hI_ind
    obtain ⟨cI, hcI, hcIr, hcs, hce⟩ := (hmem I).mp hI_ℐ
    refine ⟨cI, hcI, ?_, ?_, ?_, ?_⟩
    · by_contra hlt; push Not at hlt
      obtain ⟨h1, _⟩ := (RealInterval.toSet_subset_iff I C).mp hI_sub
      have h1' : g.pts[l]'(lt_trans hlr hr) ≤ g.pts[cI.l]'(lt_trans cI.lt hcIr) := hcs ▸ h1
      exact not_lt.mpr h1' (g.getElem_lt_getElem (lt_trans cI.lt hcIr) (lt_trans hlr hr) hlt)
    · by_contra hlt; push Not at hlt
      obtain ⟨_, h2⟩ := (RealInterval.toSet_subset_iff I C).mp hI_sub
      have h2' : g.pts[cI.r]'hcIr ≤ g.pts[r]'hr := hce ▸ h2
      exact not_lt.mpr h2' (g.getElem_lt_getElem hr hcIr hlt)
    · by_contra hlt; push Not at hlt
      have h1' : g.pts[cI.l]'(lt_trans cI.lt hcIr) ≤ g.pts[j]'(lt_trans hjr hr) := hcs ▸ hxI.1
      exact not_lt.mpr h1' (g.getElem_lt_getElem (lt_trans hjr hr) (lt_trans cI.lt hcIr) hlt)
    · by_contra hle; push Not at hle
      have h2' : g.pts[j]'(lt_trans hjr hr) < g.pts[cI.r]'hcIr := hce ▸ hxI.2
      exact not_le.mpr h2' (g.getElem_le_getElem hcIr (lt_trans hjr hr) hle)
  · intro hall
    refine isCoveredInterval_iff.mpr ⟨induced ℐ C.toSet, induced_subset ℐ C.toSet, ?_⟩
    apply Set.Subset.antisymm (coveredArea_induced_subset ℐ C.toSet)
    intro x hxC
    have hx_mask : x ∈ g.setOfMask (g.maskOfIdx l r) := by
      rw [g.setOfMask_maskOfIdx hlr hr]; exact hxC
    obtain ⟨k, hk_mask, hxk⟩ := g.mem_setOfMask.mp hx_mask
    obtain ⟨hlk, hkr⟩ := g.mem_maskOfIdx.mp hk_mask
    obtain ⟨cI, hcI, h1, h2, h3, h4⟩ := hall k.val hlk hkr
    have hcIr := hbd cI hcI
    let I : RealInterval := g.intervalOfIdx cI.l cI.r cI.lt hcIr
    have hI_ℐ : I ∈ ℐ := (hmem I).mpr ⟨cI, hcI, hcIr, rfl, rfl⟩
    have hI_sub : I.toSet ⊆ C.toSet := by
      rw [RealInterval.toSet_subset_iff]
      exact ⟨g.getElem_le_getElem (lt_trans hlr hr) (lt_trans cI.lt hcIr) h1,
        g.getElem_le_getElem hcIr hr h2⟩
    refine mem_coveredArea.mpr ⟨I, mem_induced.mpr ⟨hI_ℐ, hI_sub⟩, ?_⟩
    rw [← g.setOfMask_maskOfIdx cI.lt hcIr]
    exact g.mem_setOfMask.mpr ⟨k, g.mem_maskOfIdx.mpr ⟨h3, h4⟩, hxk⟩

private theorem card_induced_eq_filter_length {ℐ : Finset RealInterval} {ci : CompressedInstance}
    (hpts_sorted : ci.pts.toList.Pairwise (· < ·))
    (hnd : ci.intervals.Nodup)
    (hbd : ∀ c ∈ ci.intervals, c.r < ci.pts.size)
    (hmem : ∀ I : RealInterval, I ∈ ℐ ↔
      ∃ c ∈ ci.intervals, ∃ hr : c.r < ci.pts.size,
        I.startPt = ci.pts[c.l]'(lt_trans c.lt hr) ∧ I.endPt = ci.pts[c.r]'hr)
    {l r : ℕ} (hlr : l < r) (hr : r < ci.pts.size) :
    (ci.intervals.filter (fun cI => decide (l ≤ cI.l ∧ cI.r ≤ r))).length =
      (induced ℐ (Set.Ico (ci.pts[l]'(lt_trans hlr hr)) (ci.pts[r]'hr))).card := by
  classical
  let g : EndpointGrid := ⟨ci.pts.toList, hpts_sorted⟩
  set C : RealInterval := g.intervalOfIdx l r hlr hr
  set flt := ci.intervals.filter (fun cI => decide (l ≤ cI.l ∧ cI.r ≤ r))
  have hflt_nd : flt.Nodup := hnd.filter _
  rw [← List.toFinset_card_of_nodup hflt_nd]
  refine Finset.card_bij
    (fun c (hc : c ∈ flt.toFinset) =>
      g.intervalOfIdx c.l c.r c.lt (hbd c (List.mem_filter.mp (List.mem_toFinset.mp hc)).1))
    ?_ ?_ ?_
  · intro c hc
    obtain ⟨hc_in, hdec⟩ := List.mem_filter.mp (List.mem_toFinset.mp hc)
    obtain ⟨h1, h2⟩ := of_decide_eq_true hdec
    have hcIr := hbd c hc_in
    refine mem_induced.mpr ⟨(hmem _).mpr ⟨c, hc_in, hcIr, rfl, rfl⟩, ?_⟩
    change (g.intervalOfIdx c.l c.r c.lt hcIr).toSet ⊆ C.toSet
    rw [RealInterval.toSet_subset_iff]
    exact ⟨g.getElem_le_getElem (lt_trans hlr hr) (lt_trans c.lt hcIr) h1,
      g.getElem_le_getElem hcIr hr h2⟩
  · intro c₁ hc₁ c₂ hc₂ heq
    have hr₁ := hbd c₁ (List.mem_filter.mp (List.mem_toFinset.mp hc₁)).1
    have hr₂ := hbd c₂ (List.mem_filter.mp (List.mem_toFinset.mp hc₂)).1
    have hs := congrArg RealInterval.startPt heq
    have he := congrArg RealInterval.endPt heq
    exact CompressedInterval.ext
      (g.getElem_inj (lt_trans c₁.lt hr₁) (lt_trans c₂.lt hr₂) hs)
      (g.getElem_inj hr₁ hr₂ he)
  · intro I hI
    obtain ⟨hI_ℐ, hI_sub⟩ := mem_induced.mp hI
    obtain ⟨c, hc_in, hcIr, hcs, hce⟩ := (hmem I).mp hI_ℐ
    have hI_subC : I.toSet ⊆ C.toSet := hI_sub
    obtain ⟨h1, h2⟩ := (RealInterval.toSet_subset_iff I C).mp hI_subC
    have hl_le : l ≤ c.l := by
      by_contra hlt; push Not at hlt
      have h1' : g.pts[l]'(lt_trans hlr hr) ≤ g.pts[c.l]'(lt_trans c.lt hcIr) := hcs ▸ h1
      exact not_lt.mpr h1' (g.getElem_lt_getElem (lt_trans c.lt hcIr) (lt_trans hlr hr) hlt)
    have hr_le : c.r ≤ r := by
      by_contra hlt; push Not at hlt
      have h2' : g.pts[c.r]'hcIr ≤ g.pts[r]'hr := hce ▸ h2
      exact not_lt.mpr h2' (g.getElem_lt_getElem hr hcIr hlt)
    refine ⟨c, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hc_in, decide_eq_true ⟨hl_le, hr_le⟩⟩),
      RealInterval.ext hcs.symm hce.symm⟩

/-- **Lemma 3 (`lem:preproc`) correctness**: `preprocCoveredIntervalsM` establishes `ValidPreproc`,
the bound `coveredList.length ≤ ℐ.card ^ 2`, and the top-level interval decomposition of `C(ℐ)`. -/
theorem preprocCoveredIntervalsM_spec {ℐ : Finset RealInterval} {ci : CompressedInstance}
    (hpts_sorted : ci.pts.toList.Pairwise (· < ·))
    (hpts_eq : ∀ x : ℝ, x ∈ ci.pts.toList ↔ x ∈ endpointsFinset ℐ)
    (hbd : ∀ c ∈ ci.intervals, c.r < ci.pts.size)
    (hnd : ci.intervals.Nodup)
    (hmem : ∀ I : RealInterval, I ∈ ℐ ↔
      ∃ c ∈ ci.intervals, ∃ hr : c.r < ci.pts.size,
        I.startPt = ci.pts[c.l]'(lt_trans c.lt hr) ∧ I.endPt = ci.pts[c.r]'hr) :
    let res := (preprocCoveredIntervalsM ci).ret
    let coveredList := res.1
    let isCovered := res.2.1
    let containedCount := res.2.2.1
    let topComps := res.2.2.2
    ∃ (hpre : ValidPreproc ℐ ci coveredList isCovered containedCount),
      coveredList.length ≤ ℐ.card ^ 2 ∧
      (∃ htop_bd : ∀ q ∈ topComps, q.1 < q.2 ∧ q.2 < ci.pts.size,
        topComps.length ≤ ℐ.card ∧
        IsIntervalDecomposition (coveredArea ℐ)
          (topComps.pmap (fun q (hq : q.1 < q.2 ∧ q.2 < ci.pts.size) =>
            hpre.toGrid.intervalOfIdx q.1 q.2 hq.1 hq.2) htop_bd)) := by
  classical
  set m := ci.pts.size
  let g : EndpointGrid := ⟨ci.pts.toList, hpts_sorted⟩
  let IsDone (lCur rCur : ℕ) (p : ℕ × ℕ) : Prop :=
    p.1 < p.2 ∧ p.2 < m ∧ (p.1 < lCur ∨ (p.1 = lCur ∧ rCur < p.2))
  let Inv (lCur rCur : ℕ) (acc : List (ℕ × ℕ)) (isCov : Array Bool) (cntTbl : Array ℕ) : Prop :=
    isCov.size = m * m ∧ cntTbl.size = m * m ∧
    acc.Nodup ∧
    acc.Pairwise (fun p q => q.1 < p.1 ∨ (q.1 = p.1 ∧ p.2 < q.2)) ∧
    (∀ p : ℕ × ℕ, p ∈ acc ↔ ∃ (hlr : p.1 < p.2) (hr : p.2 < m),
      IsDone lCur rCur p ∧
      IsCoveredInterval ℐ ⟨ci.pts[p.1]'(lt_trans hlr hr), ci.pts[p.2]'hr,
        (List.pairwise_iff_getElem.mp hpts_sorted) p.1 p.2 (lt_trans hlr hr) hr hlr⟩) ∧
    (∀ l r : ℕ, (hlr : l < r) → (hr : r < m) → IsDone lCur rCur (l, r) →
      (gridTableGet isCov m l r false = true ↔
        IsCoveredInterval ℐ ⟨ci.pts[l]'(lt_trans hlr hr), ci.pts[r]'hr,
          (List.pairwise_iff_getElem.mp hpts_sorted) l r (lt_trans hlr hr) hr hlr⟩) ∧
      gridTableGet cntTbl m l r 0 =
        (induced ℐ (Set.Ico (ci.pts[l]'(lt_trans hlr hr)) (ci.pts[r]'hr))).card)
  have hInner : ∀ (l : ℕ) (hl : l < m) (r : ℕ) (hr : r < m)
      (acc : List (ℕ × ℕ)) (isCov : Array Bool) (cntTbl : Array ℕ),
      Inv l r acc isCov cntTbl →
      let out := (preprocInnerM m l ci.intervals r acc isCov cntTbl).ret
      Inv (l + 1) (m - 1) out.1 out.2.1 out.2.2 := by
    intro l hl r
    induction r with
    | zero =>
      intro hr acc isCov cntTbl hI
      simp only [preprocInnerM, TimeM.ret_bind, TimeM.ret_pure]
      have hDone_eq : ∀ p : ℕ × ℕ, IsDone (l + 1) (m - 1) p ↔ IsDone l 0 p := fun p => by
        dsimp only [IsDone]; omega
      refine ⟨hI.1, hI.2.1, hI.2.2.1, hI.2.2.2.1, fun p => ?_, fun l' r' hl'r' hr' hd => ?_⟩
      · rw [hI.2.2.2.2.1 p]; simp [hDone_eq]
      · exact hI.2.2.2.2.2 l' r' hl'r' hr' ((hDone_eq _).mp hd)
    | succ r ih =>
      intro hr acc isCov cntTbl hI
      unfold preprocInnerM
      by_cases hlt : l < r + 1
      · simp only [hlt, ↓reduceIte, TimeM.ret_bind]
        set pair := (checkCoveredPairM m l (r + 1) ci.intervals).ret
        set ok := pair.1
        set cnt := pair.2
        have hcheck : (ok = true ↔ IsCoveredInterval ℐ ⟨ci.pts[l]'(lt_trans hlt hr),
            ci.pts[r + 1]'hr,
            (List.pairwise_iff_getElem.mp hpts_sorted) l (r + 1) (lt_trans hlt hr) hr hlt⟩) ∧
            cnt = (induced ℐ (Set.Ico (ci.pts[l]'(lt_trans hlt hr)) (ci.pts[r + 1]'hr))).card := by
          have htally := tallyRangeAuxM_spec m l (r + 1) ci.intervals 0
            (Array.replicate m 0) (Array.replicate m 0) (by simp) (by simp)
          have hzero_l : (ci.intervals.filter (fun cI =>
              decide (l ≤ cI.l ∧ cI.r ≤ r + 1 ∧ cI.l < l ∧ l ≤ cI.r))).length = 0 := by
            have hnil : ci.intervals.filter (fun cI =>
                decide (l ≤ cI.l ∧ cI.r ≤ r + 1 ∧ cI.l < l ∧ l ≤ cI.r)) = [] := by
              rw [List.filter_eq_nil_iff]
              intro cI _ hdec
              have h := of_decide_eq_true hdec
              omega
            rw [hnil]; rfl
          have hst : ∀ i < m, (tallyRangeM m l (r + 1) ci.intervals).ret.2.1.getD i 0 =
              (ci.intervals.filter (fun cI =>
                decide (l ≤ cI.l ∧ cI.r ≤ r + 1 ∧ cI.l = i))).length := by
            intro i hi
            simpa [tallyRangeM, Array.getD, hi] using htally.2.2.2.1 i hi
          have hen : ∀ i < m, (tallyRangeM m l (r + 1) ci.intervals).ret.2.2.getD i 0 =
              (ci.intervals.filter (fun cI =>
                decide (l ≤ cI.l ∧ cI.r ≤ r + 1 ∧ cI.r = i))).length := by
            intro i hi
            simpa [tallyRangeM, Array.getD, hi] using htally.2.2.2.2 i hi
          have hsweep := sweepAllCoveredM_spec (le_of_lt hr) hst hen l 0 hzero_l.symm
          have hcov_iff := isCoveredInterval_iff_cells hpts_sorted hbd hmem hlt hr
          have hcnt_eq := card_induced_eq_filter_length hpts_sorted hnd hbd hmem hlt hr
          constructor
          · dsimp only [ok, pair, checkCoveredPairM]
            simp only [TimeM.ret_bind, TimeM.ret_pure]
            exact hsweep.trans hcov_iff.symm
          · dsimp only [cnt, pair, checkCoveredPairM, tallyRangeM]
            simp only [TimeM.ret_bind, TimeM.ret_pure]
            have h1 := htally.1
            simp only [Nat.zero_add] at h1
            exact h1.trans hcnt_eq
        have hI_next : Inv l r (if ok then (l, r + 1) :: acc else acc)
            (gridTableSet isCov m l (r + 1) ok) (gridTableSet cntTbl m l (r + 1) cnt) := by
          have hnot_in : (l, r + 1) ∉ acc := by
            intro hmem_acc
            obtain ⟨_, _, hdone, _⟩ := (hI.2.2.2.2.1 _).mp hmem_acc
            dsimp only [IsDone] at hdone; omega
          have hstep_done : ∀ p : ℕ × ℕ, IsDone l r p ↔
              IsDone l (r + 1) p ∨ p = (l, r + 1) := fun p => by
            dsimp only [IsDone]
            constructor
            · rintro ⟨h1, h2, h3 | ⟨h3, h4⟩⟩
              · exact Or.inl ⟨h1, h2, Or.inl h3⟩
              · by_cases heq : p.2 = r + 1
                · exact Or.inr (Prod.ext h3 heq)
                · exact Or.inl ⟨h1, h2, Or.inr ⟨h3, by omega⟩⟩
            · rintro (⟨h1, h2, h3 | ⟨h3, h4⟩⟩ | rfl)
              · exact ⟨h1, h2, Or.inl h3⟩
              · exact ⟨h1, h2, Or.inr ⟨h3, by omega⟩⟩
              · exact ⟨hlt, hr, Or.inr ⟨rfl, by omega⟩⟩
          refine ⟨by rw [gridTableSet_size, hI.1], by rw [gridTableSet_size, hI.2.1], ?_, ?_, ?_,
            ?_⟩
          · split_ifs
            · exact List.nodup_cons.mpr ⟨hnot_in, hI.2.2.1⟩
            · exact hI.2.2.1
          · split_ifs
            · refine List.pairwise_cons.mpr ⟨fun q hq => ?_, hI.2.2.2.1⟩
              obtain ⟨_, _, hdone, _⟩ := (hI.2.2.2.2.1 q).mp hq
              dsimp only [IsDone] at hdone; omega
            · exact hI.2.2.2.1
          · intro p
            by_cases hok : ok = true
            · simp only [hok, ↓reduceIte, List.mem_cons, hI.2.2.2.2.1 p]
              constructor
              · rintro (rfl | ⟨hlr', hr', hd, hcov⟩)
                · exact ⟨hlt, hr, (hstep_done _).mpr (Or.inr rfl), hcheck.1.mp hok⟩
                · exact ⟨hlr', hr', (hstep_done _).mpr (Or.inl hd), hcov⟩
              · rintro ⟨hlr', hr', hd, hcov⟩
                rcases (hstep_done p).mp hd with hd' | rfl
                · exact Or.inr ⟨hlr', hr', hd', hcov⟩
                · exact Or.inl rfl
            · have hok_f : ok = false := Bool.eq_false_iff.mpr hok
              simp only [hok_f, Bool.false_eq_true, ↓reduceIte, hI.2.2.2.2.1 p]
              constructor
              · rintro ⟨hlr', hr', hd, hcov⟩
                exact ⟨hlr', hr', (hstep_done _).mpr (Or.inl hd), hcov⟩
              · rintro ⟨hlr', hr', hd, hcov⟩
                rcases (hstep_done p).mp hd with hd' | rfl
                · exact ⟨hlr', hr', hd', hcov⟩
                · exact absurd (hcheck.1.mpr hcov) hok
          · intro l' r' hl'r' hr' hd
            rcases (hstep_done (l', r')).mp hd with hd' | hpair
            · have hne : (l, r + 1) ≠ (l', r') := by
                intro heq; rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
                dsimp only [IsDone] at hd'; omega
              rw [gridTableGet_set_ne hr hr' hne, gridTableGet_set_ne hr hr' hne]
              exact hI.2.2.2.2.2 l' r' hl'r' hr' hd'
            · rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
              rw [gridTableGet_set_eq hI.1 hl hr, gridTableGet_set_eq hI.2.1 hl hr]
              exact hcheck
        exact ih (by omega) _ _ _ hI_next
      · simp only [hlt, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure]
        have hDone_eq : ∀ p : ℕ × ℕ, IsDone (l + 1) (m - 1) p ↔ IsDone l (r + 1) p := fun p => by
          dsimp only [IsDone]; omega
        refine ⟨hI.1, hI.2.1, hI.2.2.1, hI.2.2.2.1, fun p => ?_, fun l' r' hl'r' hr' hd => ?_⟩
        · rw [hI.2.2.2.2.1 p]; simp [hDone_eq]
        · exact hI.2.2.2.2.2 l' r' hl'r' hr' ((hDone_eq _).mp hd)
  have hOuter : ∀ (rem : ℕ) (l : ℕ) (hrem : m - l = rem)
      (acc : List (ℕ × ℕ)) (isCov : Array Bool) (cntTbl : Array ℕ),
      Inv l (m - 1) acc isCov cntTbl →
      let out := (preprocOuterM m ci.intervals l acc isCov cntTbl).ret
      Inv m (m - 1) out.1 out.2.1 out.2.2 := by
    intro rem
    induction rem with
    | zero =>
      intro l hrem acc isCov cntTbl hI
      have hnot : ¬ l < m := by omega
      unfold preprocOuterM
      simp only [hnot, ↓reduceDIte, TimeM.ret_bind, TimeM.ret_pure]
      have hDone_eq : ∀ p : ℕ × ℕ, IsDone m (m - 1) p ↔ IsDone l (m - 1) p := fun p => by
        dsimp only [IsDone]; omega
      refine ⟨hI.1, hI.2.1, hI.2.2.1, hI.2.2.2.1, fun p => ?_, fun l' r' hl'r' hr' hd => ?_⟩
      · rw [hI.2.2.2.2.1 p]; simp [hDone_eq]
      · exact hI.2.2.2.2.2 l' r' hl'r' hr' ((hDone_eq _).mp hd)
    | succ rem ih =>
      intro l hrem acc isCov cntTbl hI
      have hl : l < m := by omega
      unfold preprocOuterM
      simp only [hl, ↓reduceDIte, TimeM.ret_bind]
      exact ih (l + 1) (by omega) _ _ _ (hInner l hl (m - 1) (by omega) acc isCov cntTbl hI)
  have hInit : Inv 0 (m - 1) [] (gridTableInit m false) (gridTableInit m 0) := by
    refine ⟨gridTableInit_size m false, gridTableInit_size m 0, List.nodup_nil, List.Pairwise.nil,
      fun p => ?_, fun l r hlr hr hd => ?_⟩
    · simp only [List.not_mem_nil, false_iff, not_exists]
      intro hlr hr hd; dsimp only [IsDone] at hd; omega
    · dsimp only [IsDone] at hd; omega
  have hFinal := hOuter m 0 (by omega) [] (gridTableInit m false) (gridTableInit m 0) hInit
  have hAllDone : ∀ l r : ℕ, l < r → r < m → IsDone m (m - 1) (l, r) :=
    fun l r hlr hr => ⟨hlr, hr, Or.inl (lt_trans hlr hr)⟩
  set out := (preprocOuterM m ci.intervals 0 [] (gridTableInit m false) (gridTableInit m 0)).ret
  have hpre : ValidPreproc ℐ ci out.1 out.2.1 out.2.2 := {
    pts_sorted := hpts_sorted
    pts_eq_endpoints := hpts_eq
    intervals_inBounds := hbd
    intervals_nodup := hnd
    intervals_mem_iff := hmem
    isCovered_size := hFinal.1
    containedCount_size := hFinal.2.1
    isCovered_spec := fun l r hlr hr => (hFinal.2.2.2.2.2 l r hlr hr (hAllDone l r hlr hr)).1
    containedCount_spec := fun l r hlr hr => (hFinal.2.2.2.2.2 l r hlr hr (hAllDone l r hlr hr)).2
    coveredList_nodup := hFinal.2.2.1
    coveredList_mem_iff := fun p => by
      rw [hFinal.2.2.2.2.1 p]
      exact ⟨fun ⟨hlr, hr, _, hc⟩ => ⟨hlr, hr, hc⟩,
        fun ⟨hlr, hr, hc⟩ => ⟨hlr, hr, hAllDone p.1 p.2 hlr hr, hc⟩⟩
    coveredList_topo := hFinal.2.2.2.1.imp fun {p q} h => by omega
  }
  have hlen_cov : out.1.length ≤ ℐ.card ^ 2 := by
    rw [← List.toFinset_card_of_nodup hpre.coveredList_nodup]
    have hle : out.1.toFinset.card ≤ (coveredIntervalsFinset ℐ).card := by
      refine Finset.card_le_card_of_injOn
        (fun p => if h : p.1 < p.2 ∧ p.2 < m then
            g.intervalOfIdx p.1 p.2 h.1 h.2
          else ⟨0, 1, by norm_num⟩) ?_ ?_
      · intro p hp
        obtain ⟨hlr, hr, hcov⟩ := (hpre.coveredList_mem_iff p).mp (List.mem_toFinset.mp hp)
        have hcond : p.1 < p.2 ∧ p.2 < m := ⟨hlr, hr⟩
        simp only [hcond]
        exact mem_coveredIntervalsFinset.mpr hcov
      · intro p hp q hq heq
        obtain ⟨hlp, hrp, _⟩ := (hpre.coveredList_mem_iff p).mp (List.mem_toFinset.mp hp)
        obtain ⟨hlq, hrq, _⟩ := (hpre.coveredList_mem_iff q).mp (List.mem_toFinset.mp hq)
        have hcp : p.1 < p.2 ∧ p.2 < m := ⟨hlp, hrp⟩
        have hcq : q.1 < q.2 ∧ q.2 < m := ⟨hlq, hrq⟩
        simp only [hcp, hcq] at heq
        exact Prod.ext
          (g.getElem_inj (lt_trans hlp hrp) (lt_trans hlq hrq) (congrArg RealInterval.startPt heq))
          (g.getElem_inj hrp hrq (congrArg RealInterval.endPt heq))
    exact le_trans hle (card_coveredIntervalsFinset_le ℐ)
  set topComps := (computeTopCompsM m ci.intervals).ret
  have htop : ∃ htop_bd : ∀ q ∈ topComps, q.1 < q.2 ∧ q.2 < ci.pts.size,
      topComps.length ≤ ℐ.card ∧
      IsIntervalDecomposition (coveredArea ℐ)
        (topComps.pmap (fun q (hq : q.1 < q.2 ∧ q.2 < ci.pts.size) =>
          hpre.toGrid.intervalOfIdx q.1 q.2 hq.1 hq.2) htop_bd) := by
    by_cases hm0 : m = 0
    · have hℐ_empty : ℐ = ∅ := by
        ext I; simp only [Finset.notMem_empty, iff_false]
        intro hI
        have hx := (hpts_eq I.startPt).mpr (startPt_mem_endpointsFinset hI)
        have hlen0 : ci.pts.toList.length = 0 := hm0
        rw [List.length_eq_zero_iff.mp hlen0] at hx
        exact List.not_mem_nil hx
      have htop_nil : topComps = [] := by
        dsimp only [topComps, computeTopCompsM]
        simp only [hm0, Nat.zero_sub, TimeM.ret_bind]
        unfold sweepTopCompsAuxM
        simp
      refine ⟨fun q hq => by rw [htop_nil] at hq; exact absurd hq List.not_mem_nil,
        by rw [htop_nil]; simp, ?_⟩
      have hcov0 : coveredArea ℐ = ∅ := by rw [hℐ_empty, coveredArea_empty]
      rw [hcov0]
      simp only [htop_nil, List.pmap_nil]
      exact isIntervalDecomposition_iff.mpr ⟨List.Pairwise.nil, by simp⟩
    · have hm_pos : 0 < m := by omega
      have htally := tallyRangeAuxM_spec m 0 m ci.intervals 0
        (Array.replicate m 0) (Array.replicate m 0) (by simp) (by simp)
      have hst : ∀ i < m, (tallyRangeM m 0 m ci.intervals).ret.2.1.getD i 0 =
          (ci.intervals.filter (fun cI => decide (0 ≤ cI.l ∧ cI.r ≤ m ∧ cI.l = i))).length := by
        intro i hi; simpa [tallyRangeM, Array.getD, hi] using htally.2.2.2.1 i hi
      have hen : ∀ i < m, (tallyRangeM m 0 m ci.intervals).ret.2.2.getD i 0 =
          (ci.intervals.filter (fun cI => decide (0 ≤ cI.l ∧ cI.r ≤ m ∧ cI.r = i))).length := by
        intro i hi; simpa [tallyRangeM, Array.getD, hi] using htally.2.2.2.2 i hi
      have hzero : 0 = (ci.intervals.filter (fun cI =>
          decide (0 ≤ cI.l ∧ cI.r ≤ m ∧ cI.l < 0 ∧ 0 ≤ cI.r))).length := by
        have hnil : ci.intervals.filter (fun cI =>
            decide (0 ≤ cI.l ∧ cI.r ≤ m ∧ cI.l < 0 ∧ 0 ≤ cI.r)) = [] := by
          rw [List.filter_eq_nil_iff]; intro cI _; simp
        rw [hnil]; rfl
      have hsp := sweepTopCompsAuxM_spec (m := m) (limit := m - 1) (by omega) hbd hst hen 0 0
        (Nat.zero_le _) none hzero trivial
      have htop_bd : ∀ q ∈ topComps, q.1 < q.2 ∧ q.2 < ci.pts.size := fun q hq => by
        have hq' := hsp.2.1 q hq
        exact ⟨hq'.1, by omega⟩
      have hdecomp : IsIntervalDecomposition (coveredArea ℐ)
          (topComps.pmap (fun q (hq : q.1 < q.2 ∧ q.2 < ci.pts.size) =>
            hpre.toGrid.intervalOfIdx q.1 q.2 hq.1 hq.2) htop_bd) := by
        have hpw : (topComps.pmap (fun q (hq : q.1 < q.2 ∧ q.2 < ci.pts.size) =>
            hpre.toGrid.intervalOfIdx q.1 q.2 hq.1 hq.2) htop_bd).Pairwise
            (fun I J => I.endPt < J.startPt) := by
          rw [List.pairwise_iff_getElem]
          intro i j hi hj hij
          simp only [List.length_pmap] at hi hj
          simp only [List.getElem_pmap]
          have hrel := List.pairwise_iff_getElem.mp hsp.1 i j hi hj hij
          have hbi := htop_bd topComps[i] (List.getElem_mem hi)
          have hbj := htop_bd topComps[j] (List.getElem_mem hj)
          exact hpre.toGrid.getElem_lt_getElem hbi.2 (lt_trans hbj.1 hbj.2) hrel
        refine isIntervalDecomposition_iff.mpr ⟨hpw, ?_⟩
        have hcov_mask : coveredArea ℐ = hpre.toGrid.setOfMask
            (Finset.univ.filter fun k => ∃ cI ∈ ci.intervals, cI.l ≤ k.val ∧ k.val < cI.r) := by
          ext x
          rw [mem_coveredArea, hpre.toGrid.mem_setOfMask]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨I, hI, hxI⟩
            obtain ⟨cI, hcI, hcIr, hcs, hce⟩ := (hmem I).mp hI
            have hx' : x ∈ (hpre.toGrid.intervalOfIdx cI.l cI.r cI.lt hcIr).toSet := by
              change ci.pts[cI.l]'(lt_trans cI.lt hcIr) ≤ x ∧ x < ci.pts[cI.r]'hcIr
              rw [← hcs, ← hce]
              exact hxI
            rw [← hpre.toGrid.setOfMask_maskOfIdx cI.lt hcIr, hpre.toGrid.mem_setOfMask] at hx'
            obtain ⟨k, hk, hxk⟩ := hx'
            obtain ⟨h1, h2⟩ := hpre.toGrid.mem_maskOfIdx.mp hk
            exact ⟨k, ⟨cI, hcI, h1, h2⟩, hxk⟩
          · rintro ⟨k, ⟨cI, hcI, h1, h2⟩, hxk⟩
            have hcIr := hbd cI hcI
            refine ⟨hpre.toGrid.intervalOfIdx cI.l cI.r cI.lt hcIr,
              (hmem _).mpr ⟨cI, hcI, hcIr, rfl, rfl⟩, ?_⟩
            rw [← hpre.toGrid.setOfMask_maskOfIdx cI.lt hcIr]
            exact hpre.toGrid.mem_setOfMask.mpr ⟨k, hpre.toGrid.mem_maskOfIdx.mpr ⟨h1, h2⟩, hxk⟩
        have htop_mask : (⋃ I ∈ topComps.pmap (fun q (hq : q.1 < q.2 ∧ q.2 < ci.pts.size) =>
              hpre.toGrid.intervalOfIdx q.1 q.2 hq.1 hq.2) htop_bd, I.toSet) =
            hpre.toGrid.setOfMask
              (Finset.univ.filter fun k => ∃ q ∈ topComps, q.1 ≤ k.val ∧ k.val < q.2) := by
          ext x
          rw [hpre.toGrid.mem_setOfMask]
          simp only [Set.mem_iUnion, exists_prop, List.mem_pmap, Finset.mem_filter, Finset.mem_univ,
            true_and]
          constructor
          · rintro ⟨_, ⟨q, hq, rfl⟩, hx⟩
            have hqbd := htop_bd q hq
            rw [← hpre.toGrid.setOfMask_maskOfIdx hqbd.1 hqbd.2, hpre.toGrid.mem_setOfMask] at hx
            obtain ⟨k, hk, hxk⟩ := hx
            obtain ⟨h1, h2⟩ := hpre.toGrid.mem_maskOfIdx.mp hk
            exact ⟨k, ⟨q, hq, h1, h2⟩, hxk⟩
          · rintro ⟨k, ⟨q, hq, h1, h2⟩, hxk⟩
            have hqbd := htop_bd q hq
            refine ⟨hpre.toGrid.intervalOfIdx q.1 q.2 hqbd.1 hqbd.2, ⟨q, hq, rfl⟩, ?_⟩
            rw [← hpre.toGrid.setOfMask_maskOfIdx hqbd.1 hqbd.2]
            exact hpre.toGrid.mem_setOfMask.mpr ⟨k, hpre.toGrid.mem_maskOfIdx.mpr ⟨h1, h2⟩, hxk⟩
        rw [htop_mask, hcov_mask]
        congr 1; ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hk_lt : k.val < m - 1 := k.isLt
        have hiff := hsp.2.2 k.val
        simp only [false_or, Nat.zero_le, true_and, hk_lt] at hiff
        exact hiff
      have htop_len : topComps.length ≤ ℐ.card := by
        simpa using hdecomp.length_le_card ℐ (by ext x; simp [mem_coveredArea])
      exact ⟨htop_bd, htop_len, hdecomp⟩
  dsimp only [preprocCoveredIntervalsM]
  simp only [TimeM.ret_bind, TimeM.ret_pure]
  exact ⟨hpre, hlen_cov, htop⟩

end Papers.arxiv_2604_24237
