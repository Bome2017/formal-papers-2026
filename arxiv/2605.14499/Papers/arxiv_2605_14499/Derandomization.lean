module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajiv Raman, Siddhartha Sarkar, Jatin
   Yadav, "Hitting Axis-Parallel Segments with Weighted Points", arXiv:2605.14499,
   https://arxiv.org/abs/2605.14499. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_14499.Unweighted
public import Papers.arxiv_2605_14499.Directions

import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Derandomization by Conditional Expectations (Appendix C)

Formalizes Appendix C (`sec:derandomization`, `main.tex:1308-1373`) of Rajiv Raman, Siddhartha
Sarkar, and Jatin Yadav, "Hitting Axis-Parallel Segments with Weighted Points" (`arXiv:2605.14499`).

## Main definitions

- `lineBreakpoints`: the `≤ m + 1` fractional-part breakpoints `{a_j}` along a line of `m` points.
- `condExpPrefix`: exact conditional expectation `Φ_k(u_1, …, u_k)` after fixing the first `k`
  line shifts to breakpoint intervals.
- `IsMaximalUnselectedBlock`, `vertIntervalsInBlock`: maximal consecutive unselected runs along a
  vertical line and the vertical segments contained inside each run.

## Main results

- `card_lineBreakpoints_le`: at most `m + 1` breakpoints on a line of `m` points.
- `lineSelect_eq_of_same_breakpoint_side`: Phase I selection on a line is constant on each
  breakpoint interval (`main.tex:1344-1349`).
- `condExpPrefix_tower` & `derandomize_product_cost`: tower property and deterministic
  conditional-expectation shift selection achieving cost at most the randomized expectation
  (`main.tex:1330-1342`).
- `vertLinePhase2Cost_eq_sum_maximalBlocks`: exact polynomial-size block-enumeration identity for
  Phase II cost (`main.tex:1351-1361`).
- `deterministic_weighted_axis_parallel_approx`, `deterministic_unweighted_axis_parallel_approx`,
  `deterministic_horSeg_vertLine_weighted_approx`, `deterministic_d_orient_weighted_approx`:
  deterministic counterparts of Theorems `thm:wt`, `thm:unwt`, `thm:line`, and `thm:d-orient`
  (`main.tex:1363-1373`).
-/

public section

namespace Papers.arxiv_2605_14499

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Set

/-! ### 1. Finite Breakpoint Partition on a Line (`main.tex:1344-1349`) -/

/-- The finite set of fractional-part breakpoints `{linePrefix x j | 0 ≤ j ≤ m}` in `[0, 1)`. -/
noncomputable def lineBreakpoints {m : ℕ} (x : Fin m → ℝ) : Finset ℝ := by
  classical
  exact (Finset.range (m + 1)).image fun j => Int.fract (linePrefix x j)

/-- `0` is always a breakpoint (corresponding to `j = 0`, `linePrefix x 0 = 0`). -/
theorem zero_mem_lineBreakpoints {m : ℕ} (x : Fin m → ℝ) : (0 : ℝ) ∈ lineBreakpoints x := by
  classical
  unfold lineBreakpoints
  exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ m), by simp⟩

/-- A line with `m` points has at most `m + 1` breakpoints (`main.tex:1346-1347`). -/
theorem card_lineBreakpoints_le {m : ℕ} (x : Fin m → ℝ) : (lineBreakpoints x).card ≤ m + 1 := by
  classical
  unfold lineBreakpoints
  exact Finset.card_image_le.trans_eq (Finset.card_range (m + 1))

/-- Every breakpoint lies in `[0, 1)`. -/
theorem mem_lineBreakpoints_Ico {m : ℕ} (x : Fin m → ℝ) {b : ℝ} (hb : b ∈ lineBreakpoints x) :
    b ∈ Set.Ico (0 : ℝ) 1 := by
  classical
  unfold lineBreakpoints at hb
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hb
  exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

/-- `inShiftedLattice a b u` is `1`-periodic in `u`: it depends only on `Int.fract u`. -/
theorem inShiftedLattice_iff_fract (a b u : ℝ) :
    inShiftedLattice a b u ↔ inShiftedLattice a b (Int.fract u) := by
  simp only [inShiftedLattice_iff]
  constructor
  · rintro ⟨k, h1, h2⟩
    refine ⟨⌊u⌋ + k, ?_, ?_⟩
    · have := Int.floor_add_fract u; push_cast; linarith
    · have := Int.floor_add_fract u; push_cast; linarith
  · rintro ⟨k, h1, h2⟩
    refine ⟨k - ⌊u⌋, ?_, ?_⟩
    · have := Int.floor_add_fract u; push_cast; linarith
    · have := Int.floor_add_fract u; push_cast; linarith

/-- When `0 ≤ lo ≤ hi ≤ 1`, `inShiftedLattice lo hi u` is equivalent to `Int.fract u ∈ [lo, hi)`. -/
theorem inShiftedLattice_iff_fract_mem_Ico {lo hi : ℝ} (hlo : 0 ≤ lo) (hhi : hi ≤ 1) (u : ℝ) :
    inShiftedLattice lo hi u ↔ Int.fract u ∈ Set.Ico lo hi := by
  rw [inShiftedLattice_iff_fract, inShiftedLattice_iff, Set.mem_Ico]
  have hf0 := Int.fract_nonneg u
  have hf1 := Int.fract_lt_one u
  constructor
  · rintro ⟨k, h1, h2⟩
    have hk0 : k = 0 := by
      have hgt : (-1 : ℝ) < (k : ℝ) := by linarith
      have hlt : (k : ℝ) < 1 := by linarith
      have hgt' : (-1 : ℤ) < k := by exact_mod_cast hgt
      have hlt' : k < (1 : ℤ) := by exact_mod_cast hlt
      omega
    subst hk0
    simp only [Int.cast_zero, add_zero] at h1 h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨0, by simpa using h1, by simpa using h2⟩

/-- For `b - a ≤ 1`, `inShiftedLattice a b u` depends only on which side of `Int.fract a` and
`Int.fract b` the fractional part `Int.fract u` lies on. -/
theorem inShiftedLattice_iff_of_same_side {a b u v : ℝ} (hlen : b - a ≤ 1)
    (ha : Int.fract a ≤ Int.fract u ↔ Int.fract a ≤ Int.fract v)
    (hb : Int.fract b ≤ Int.fract u ↔ Int.fract b ≤ Int.fract v) :
    inShiftedLattice a b u ↔ inShiftedLattice a b v := by
  rw [inShiftedLattice_iff_fract a b u, inShiftedLattice_iff_fract a b v]
  have hmem (w : ℝ) (hw : w ∈ Set.Ico (0 : ℝ) 1) :
      inShiftedLattice a b w ↔
        w ∈ (if b - (⌊a⌋ : ℝ) ≤ 1 then Set.Ico (a - ⌊a⌋) (b - ⌊a⌋)
             else Set.Ico (a - ⌊a⌋) 1 ∪ Set.Ico 0 (b - ⌊a⌋ - 1)) := by
    have hset := Set.ext_iff.mp (inShiftedLattice_set_eq hlen) w
    simp only [Set.mem_ofPred_eq, hw, true_and] at hset
    exact hset
  rw [hmem _ ⟨Int.fract_nonneg u, Int.fract_lt_one u⟩,
    hmem _ ⟨Int.fract_nonneg v, Int.fract_lt_one v⟩]
  have hfa : a - (⌊a⌋ : ℝ) = Int.fract a := rfl
  split_ifs with hcase
  · rcases lt_or_eq_of_le hcase with hlt | heq
    · by_cases hab : a ≤ b
      · have hfl' : ⌊b⌋ = ⌊a⌋ := Int.floor_eq_iff.mpr ⟨by linarith [Int.floor_le a], by linarith⟩
        have hfb : b - (⌊a⌋ : ℝ) = Int.fract b := by rw [← hfl']; rfl
        simp only [Set.mem_Ico, hfa, hfb]
        exact and_congr ha (not_iff_not.mp (by simpa only [not_lt] using hb))
      · simp only [Set.mem_Ico]
        have h1 : ¬ (a - ⌊a⌋ ≤ Int.fract u ∧ Int.fract u < b - ⌊a⌋) := fun h => by linarith
        have h2 : ¬ (a - ⌊a⌋ ≤ Int.fract v ∧ Int.fract v < b - ⌊a⌋) := fun h => by linarith
        exact iff_of_false h1 h2
    · have h1 : b - (⌊a⌋ : ℝ) = 1 := heq
      simp only [Set.mem_Ico, hfa, h1, Int.fract_lt_one, and_true]
      exact ha
  · push Not at hcase
    have hfl : ⌊b⌋ = ⌊a⌋ + 1 := by
      refine Int.floor_eq_iff.mpr ⟨by push_cast; linarith, ?_⟩
      have := Int.lt_floor_add_one a
      push_cast; linarith
    have hfb : b - (⌊a⌋ : ℝ) - 1 = Int.fract b := by
      change b - (⌊a⌋ : ℝ) - 1 = b - (⌊b⌋ : ℝ)
      rw [hfl]; push_cast; ring
    simp only [Set.mem_union, Set.mem_Ico, hfa, hfb, Int.fract_lt_one, Int.fract_nonneg,
      and_true, true_and]
    exact or_congr ha (not_iff_not.mp (by simpa only [not_lt] using hb))

/-- **Piecewise Constancy on Breakpoint Intervals (`main.tex:1344-1349`)**: if `u` and `v` lie on
the same side of every breakpoint in `lineBreakpoints x`, then `lineSelect x u = lineSelect x v`. -/
theorem lineSelect_eq_of_same_breakpoint_side {m : ℕ} {x : Fin m → ℝ}
    (hx : ∀ i, x i ≤ 1) {u v : ℝ}
    (hside : ∀ b ∈ lineBreakpoints x, b ≤ Int.fract u ↔ b ≤ Int.fract v) :
    lineSelect x u = lineSelect x v := by
  ext i
  rw [mem_lineSelect, mem_lineSelect]
  have hlen : linePrefix x (i.val + 1) - linePrefix x i.val ≤ 1 := by
    rw [linePrefix_succ]; linarith [hx i]
  have hmem1 : Int.fract (linePrefix x i.val) ∈ lineBreakpoints x := by
    classical
    unfold lineBreakpoints
    exact Finset.mem_image.mpr ⟨i.val, Finset.mem_range.mpr (by omega), rfl⟩
  have hmem2 : Int.fract (linePrefix x (i.val + 1)) ∈ lineBreakpoints x := by
    classical
    unfold lineBreakpoints
    exact Finset.mem_image.mpr ⟨i.val + 1, Finset.mem_range.mpr (by omega), rfl⟩
  exact inShiftedLattice_iff_of_same_side hlen (hside _ hmem1) (hside _ hmem2)

/-! ### 2. Sorted Breakpoint Cells and Exact Conditional Expectations (`main.tex:1316-1342`) -/

/-- Sorted list of breakpoints for a nonempty finite set `B ⊆ [0, 1)` containing `0`. -/
noncomputable def sortedBreakpoints (B : Finset ℝ) : List ℝ :=
  B.sort (· ≤ ·)

/-- Lower endpoint of breakpoint cell `s`. -/
noncomputable def cellLo (B : Finset ℝ) (s : Fin (sortedBreakpoints B).length) : ℝ :=
  (sortedBreakpoints B)[s]

/-- Upper endpoint of breakpoint cell `s` (either the next breakpoint or `1`). -/
noncomputable def cellHi (B : Finset ℝ) (s : Fin (sortedBreakpoints B).length) : ℝ :=
  if h : s.val + 1 < (sortedBreakpoints B).length then
    (sortedBreakpoints B)[s.val + 1]
  else 1

/-- Probability mass `cellHi B s - cellLo B s` of breakpoint cell `s`. -/
noncomputable def cellProb (B : Finset ℝ) (s : Fin (sortedBreakpoints B).length) : ℝ :=
  cellHi B s - cellLo B s

/-- Periodic shift cell `{u : ℝ | inShiftedLattice (cellLo B s) (cellHi B s) u}`. -/
noncomputable def cellSet (B : Finset ℝ) (s : Fin (sortedBreakpoints B).length) : Set ℝ :=
  {u : ℝ | inShiftedLattice (cellLo B s) (cellHi B s) u}

private lemma sortedBreakpoints_strictMono (B : Finset ℝ)
    {i j : Fin (sortedBreakpoints B).length} (hij : i < j) :
    (sortedBreakpoints B)[i] < (sortedBreakpoints B)[j] := by
  have hle : (sortedBreakpoints B)[i] ≤ (sortedBreakpoints B)[j] :=
    List.pairwise_iff_getElem.mp (Finset.pairwise_sort B (· ≤ ·)) i.val j.val i.isLt j.isLt hij
  have hne : (sortedBreakpoints B)[i] ≠ (sortedBreakpoints B)[j] := fun h =>
    ne_of_lt hij (Fin.ext ((List.Nodup.getElem_inj_iff (Finset.sort_nodup B (· ≤ ·))).mp h))
  exact lt_of_le_of_ne hle hne

private lemma cellLo_mem (B : Finset ℝ) (s : Fin (sortedBreakpoints B).length) :
    cellLo B s ∈ B := by
  have hm : (sortedBreakpoints B)[s] ∈ sortedBreakpoints B := List.getElem_mem s.isLt
  exact (Finset.mem_sort (· ≤ ·)).mp hm

private lemma sortedBreakpoints_nonempty {B : Finset ℝ} (h0 : (0 : ℝ) ∈ B) :
    0 < (sortedBreakpoints B).length := by
  have hm : (0 : ℝ) ∈ sortedBreakpoints B := (Finset.mem_sort (· ≤ ·)).mpr h0
  exact List.length_pos_of_mem hm

private lemma sortedBreakpoints_zero_eq {B : Finset ℝ} (h0 : (0 : ℝ) ∈ B)
    (hB : ∀ b ∈ B, b ∈ Set.Ico (0 : ℝ) 1) :
    (sortedBreakpoints B)[0]'(sortedBreakpoints_nonempty h0) = 0 := by
  have hge : (0 : ℝ) ≤ (sortedBreakpoints B)[0]'(sortedBreakpoints_nonempty h0) :=
    (hB _ (cellLo_mem B ⟨0, sortedBreakpoints_nonempty h0⟩)).1
  obtain ⟨j, hj, hj0⟩ := List.mem_iff_getElem.mp ((Finset.mem_sort (· ≤ ·)).mpr h0)
  have hle : (sortedBreakpoints B)[0]'(sortedBreakpoints_nonempty h0) ≤ 0 := by
    rcases Nat.eq_zero_or_pos j with rfl | hpos
    · exact hj0.le
    · rw [← hj0]
      exact (sortedBreakpoints_strictMono B (i := ⟨0, sortedBreakpoints_nonempty h0⟩)
        (j := ⟨j, hj⟩) hpos).le
  exact le_antisymm hle hge

private lemma cellLo_lt_cellHi {B : Finset ℝ} (hB : ∀ b ∈ B, b ∈ Set.Ico (0 : ℝ) 1)
    (s : Fin (sortedBreakpoints B).length) : cellLo B s < cellHi B s := by
  unfold cellLo cellHi
  split_ifs with h
  · exact sortedBreakpoints_strictMono B (i := s) (j := ⟨s.val + 1, h⟩) (Nat.lt_succ_self _)
  · exact (hB _ (cellLo_mem B s)).2

private lemma cellHi_le_one {B : Finset ℝ} (hB : ∀ b ∈ B, b ∈ Set.Ico (0 : ℝ) 1)
    (s : Fin (sortedBreakpoints B).length) : cellHi B s ≤ 1 := by
  unfold cellHi
  split_ifs with h
  · exact (hB _ (cellLo_mem B ⟨s.val + 1, h⟩)).2.le
  · exact le_rfl

private lemma cellProb_nonneg {B : Finset ℝ} (hB : ∀ b ∈ B, b ∈ Set.Ico (0 : ℝ) 1)
    (s : Fin (sortedBreakpoints B).length) : 0 ≤ cellProb B s :=
  sub_nonneg.mpr (cellLo_lt_cellHi hB s).le

private lemma sum_cellProb_eq_one {B : Finset ℝ} (h0 : (0 : ℝ) ∈ B)
    (hB : ∀ b ∈ B, b ∈ Set.Ico (0 : ℝ) 1) :
    ∑ s : Fin (sortedBreakpoints B).length, cellProb B s = 1 := by
  set L := sortedBreakpoints B
  have hpos : 0 < L.length := sortedBreakpoints_nonempty h0
  have htele : ∀ n : ℕ, (hn : n ≤ L.length) → 0 < n →
      ∑ s : Fin L.length with s.val < n, cellProb B s =
        (if h : n < L.length then L[n] else 1) - L[0] := by
    intro n
    induction n with
    | zero => intro _ h; omega
    | succ n ih =>
      intro hn _
      rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · have hflt : Finset.univ.filter (fun s : Fin L.length => s.val < 1) = {⟨0, hpos⟩} := by
          ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun h => Fin.ext (by dsimp only; omega), fun h => by rw [h]; exact Nat.zero_lt_one⟩
        rw [hflt, Finset.sum_singleton]
        unfold cellProb cellHi cellLo; rfl
      · have hlt : n < L.length := Nat.lt_of_succ_le hn
        have hflt : Finset.univ.filter (fun s : Fin L.length => s.val < n + 1) =
            insert ⟨n, hlt⟩ (Finset.univ.filter fun s : Fin L.length => s.val < n) := by
          ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · intro h; rcases Nat.lt_succ_iff_lt_or_eq.mp h with h1 | h2
            · exact Or.inr h1
            · exact Or.inl (Fin.ext h2)
          · rintro (rfl | h1)
            · exact Nat.lt_succ_self _
            · exact Nat.lt_succ_of_lt h1
        have hnot : (⟨n, hlt⟩ : Fin L.length) ∉
            Finset.univ.filter (fun s : Fin L.length => s.val < n) := by simp
        rw [hflt, Finset.sum_insert hnot, ih (le_of_lt hlt) hn_pos, dite_eq_left hlt]
        have hcp : cellProb B ⟨n, hlt⟩ =
            (if h : n + 1 < L.length then L[n + 1] else 1) - L[n] := rfl
        rw [hcp]; ring
  have hall : (Finset.univ : Finset (Fin L.length)) =
      Finset.univ.filter fun s : Fin L.length => s.val < L.length := by
    ext s; simp
  rw [hall, htele L.length le_rfl hpos]
  have hnotlt : ¬ L.length < L.length := lt_irrefl _
  rw [dite_eq_right hnotlt, sortedBreakpoints_zero_eq h0 hB, sub_zero]

private lemma existsUnique_mem_cellSet {B : Finset ℝ} (h0 : (0 : ℝ) ∈ B)
    (hB : ∀ b ∈ B, b ∈ Set.Ico (0 : ℝ) 1) (u : ℝ) :
    ∃! s : Fin (sortedBreakpoints B).length, u ∈ cellSet B s := by
  set L := sortedBreakpoints B
  have hpos : 0 < L.length := sortedBreakpoints_nonempty h0
  let S : Finset (Fin L.length) := Finset.univ.filter fun s => L[s] ≤ Int.fract u
  have hSne : S.Nonempty := ⟨⟨0, hpos⟩, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, by
      change (sortedBreakpoints B)[0]'(sortedBreakpoints_nonempty h0) ≤ Int.fract u
      rw [sortedBreakpoints_zero_eq h0 hB]; exact Int.fract_nonneg u⟩⟩
  let s₀ := S.max' hSne
  have hs₀_lo : cellLo B s₀ ≤ Int.fract u := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
  have hs₀_hi : Int.fract u < cellHi B s₀ := by
    unfold cellHi
    split_ifs with h
    · by_contra hle
      push Not at hle
      have hmem : (⟨s₀.val + 1, h⟩ : Fin L.length) ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩
      have hm := Fin.le_iff_val_le_val.mp (Finset.le_max' S ⟨s₀.val + 1, h⟩ hmem)
      dsimp only at hm; omega
    · exact Int.fract_lt_one u
  refine ⟨s₀, ?_, ?_⟩
  · exact (inShiftedLattice_iff_fract_mem_Ico (hB _ (cellLo_mem B s₀)).1
      (cellHi_le_one hB s₀) u).mpr ⟨hs₀_lo, hs₀_hi⟩
  · intro s hs
    have hs_ico := (inShiftedLattice_iff_fract_mem_Ico (hB _ (cellLo_mem B s)).1
      (cellHi_le_one hB s) u).mp hs
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : s.val + 1 < L.length := lt_of_le_of_lt hlt s₀.isLt
      have hhi_eq : cellHi B s = L[s.val + 1] := dite_eq_left h1
      have hle : L[s.val + 1] ≤ L[s₀] := by
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with heq | hlt2
        · exact le_of_eq (by congr 1)
        · exact (sortedBreakpoints_strictMono B (i := ⟨s.val + 1, h1⟩) (j := s₀) hlt2).le
      have hs₀_lo' : L[s₀] ≤ Int.fract u := hs₀_lo
      linarith [hs_ico.2, hs₀_lo', hhi_eq, hle]
    · have h1 : s₀.val + 1 < L.length := lt_of_le_of_lt hgt s.isLt
      have hhi_eq : cellHi B s₀ = L[s₀.val + 1] := dite_eq_left h1
      have hle : L[s₀.val + 1] ≤ L[s] := by
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with heq | hlt2
        · exact le_of_eq (by congr 1)
        · exact (sortedBreakpoints_strictMono B (i := ⟨s₀.val + 1, h1⟩) (j := s) hlt2).le
      have hs_lo' : L[s] ≤ Int.fract u := hs_ico.1
      linarith [hs_lo', hs₀_hi, hhi_eq, hle]

private lemma same_side_of_mem_cellSet {B : Finset ℝ}
    (hB : ∀ b ∈ B, b ∈ Set.Ico (0 : ℝ) 1) {s : Fin (sortedBreakpoints B).length}
    {u : ℝ} (hu : u ∈ cellSet B s) :
    ∀ b ∈ B, b ≤ Int.fract u ↔ b ≤ Int.fract (cellLo B s) := by
  have hu_ico := (inShiftedLattice_iff_fract_mem_Ico (hB _ (cellLo_mem B s)).1
    (cellHi_le_one hB s) u).mp hu
  have hfl : Int.fract (cellLo B s) = cellLo B s :=
    Int.fract_eq_self.mpr (hB _ (cellLo_mem B s))
  rw [hfl]
  intro b hb
  obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp ((Finset.mem_sort (· ≤ ·)).mpr hb)
  rcases le_or_gt r s.val with hle | hgt
  · have h1 : (sortedBreakpoints B)[r] ≤ cellLo B s := by
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact le_rfl
      · exact (sortedBreakpoints_strictMono B (i := ⟨r, hr⟩) (j := s) hlt).le
    exact iff_of_true (h1.trans hu_ico.1) h1
  · have h1 : cellLo B s < (sortedBreakpoints B)[r] :=
      sortedBreakpoints_strictMono B (i := s) (j := ⟨r, hr⟩) hgt
    have hs1 : s.val + 1 < (sortedBreakpoints B).length := lt_of_le_of_lt hgt hr
    have hhi : cellHi B s = (sortedBreakpoints B)[s.val + 1] := dite_eq_left hs1
    have h2 : cellHi B s ≤ (sortedBreakpoints B)[r] := by
      rw [hhi]
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with heq | hlt2
      · exact le_of_eq (by congr 1)
      · exact (sortedBreakpoints_strictMono B (i := ⟨s.val + 1, hs1⟩) (j := ⟨r, hr⟩) hlt2).le
    exact iff_of_false (not_le_of_gt (lt_of_lt_of_le hu_ico.2 h2)) (not_le_of_gt h1)

/-- Finite product cell expectation formula: if `C : (Fin r → ℝ) → ℝ` is constant on every
breakpoint cell, then its integral over `piUnitUniform (Fin r)` equals the exact finite weighted
sum over cell tuples. -/
theorem integral_eq_sum_cells {r : ℕ} (B : Fin r → Finset ℝ)
    (h0 : ∀ j, (0 : ℝ) ∈ B j) (hB : ∀ j, ∀ b ∈ B j, b ∈ Set.Ico (0 : ℝ) 1)
    (C : (Fin r → ℝ) → ℝ)
    (hconst : ∀ (ω₁ ω₂ : Fin r → ℝ),
      (∀ j, ∀ b ∈ B j, b ≤ Int.fract (ω₁ j) ↔ b ≤ Int.fract (ω₂ j)) → C ω₁ = C ω₂) :
    ∫ ω, C ω ∂(piUnitUniform (Fin r)) =
      ∑ σ : (∀ j : Fin r, Fin (sortedBreakpoints (B j)).length),
        (∏ j : Fin r, cellProb (B j) (σ j)) * C (fun j => cellLo (B j) (σ j)) := by
  classical
  let μ := piUnitUniform (Fin r)
  let Cell (σ : ∀ j : Fin r, Fin (sortedBreakpoints (B j)).length) : Set (Fin r → ℝ) :=
    {ω | ∀ j : Fin r, ω j ∈ cellSet (B j) (σ j)}
  have hmeas_cell (σ : ∀ j : Fin r, Fin (sortedBreakpoints (B j)).length) :
      MeasurableSet (Cell σ) := by
    have heq : Cell σ = ⋂ j : Fin r, (fun ω : Fin r → ℝ => ω j) ⁻¹' cellSet (B j) (σ j) := by
      ext ω; simp [Cell]
    rw [heq]
    exact MeasurableSet.iInter fun j =>
      measurable_pi_apply j (measurableSet_inShiftedLattice_all _ _)
  have hprob_cell (σ : ∀ j : Fin r, Fin (sortedBreakpoints (B j)).length) :
      μ.real (Cell σ) = ∏ j : Fin r, cellProb (B j) (σ j) := by
    have hset : Cell σ = {ω | ∀ j ∈ (Finset.univ : Finset (Fin r)), ω j ∈ cellSet (B j) (σ j)} := by
      ext ω; simp [Cell]
    rw [Measure.real, hset, piUnitUniform_finset_inter Finset.univ _, ENNReal.toReal_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hlo : 0 ≤ cellLo (B j) (σ j) := (hB j _ (cellLo_mem (B j) (σ j))).1
    have hhi : cellHi (B j) (σ j) ≤ 1 := cellHi_le_one (hB j) (σ j)
    have hlt : cellLo (B j) (σ j) < cellHi (B j) (σ j) := cellLo_lt_cellHi (hB j) (σ j)
    change (unitUniformMeasure {u | inShiftedLattice (cellLo (B j) (σ j))
      (cellHi (B j) (σ j)) u}).toReal = cellHi (B j) (σ j) - cellLo (B j) (σ j)
    rw [← Measure.real, unitUniformMeasure_real_inShiftedLattice hlt.le (by linarith)]
  have hpt (ω : Fin r → ℝ) : C ω = ∑ σ : (∀ j : Fin r, Fin (sortedBreakpoints (B j)).length),
      if ω ∈ Cell σ then C (fun j => cellLo (B j) (σ j)) else 0 := by
    choose σ₀ hσ₀ huniq using fun j : Fin r => existsUnique_mem_cellSet (h0 j) (hB j) (ω j)
    have hmem₀ : ω ∈ Cell σ₀ := hσ₀
    have honly : ∀ σ, ω ∈ Cell σ ↔ σ = σ₀ := fun σ =>
      ⟨fun h => funext fun j => huniq j (σ j) (h j), fun h => h ▸ hmem₀⟩
    rw [Finset.sum_eq_single σ₀]
    · rw [ite_eq_left hmem₀]
      exact hconst ω (fun j => cellLo (B j) (σ₀ j)) fun j =>
        same_side_of_mem_cellSet (hB j) (hσ₀ j)
    · intro σ _ hne
      exact ite_eq_right fun h => hne ((honly σ).mp h)
    · intro h; exact absurd (Finset.mem_univ σ₀) h
  have hfun : C = fun ω => ∑ σ : (∀ j : Fin r, Fin (sortedBreakpoints (B j)).length),
      if ω ∈ Cell σ then C (fun j => cellLo (B j) (σ j)) else 0 := funext hpt
  conv_lhs => rw [hfun]
  dsimp only
  rw [integral_finsetSum (s := Finset.univ)
    (f := fun σ ω => if ω ∈ Cell σ then C (fun j => cellLo (B j) (σ j)) else 0)
    (fun σ _ => integrable_ite_const (hmeas_cell σ) _)]
  refine Finset.sum_congr rfl fun σ _ => ?_
  exact (integral_ite_const (hmeas_cell σ) _).trans
    (congrArg (· * C (fun j => cellLo (B j) (σ j))) (hprob_cell σ))

/-- Conditional expectation `Φ_k(u_0, …, u_{k-1})` of a breakpoint-piecewise-constant cost `C`
given fixed cell indices on the first `k` coordinates (`main.tex:1319-1324`). -/
noncomputable def condExpPrefix {r : ℕ} (B : Fin r → Finset ℝ) (C : (Fin r → ℝ) → ℝ)
    (k : ℕ) (hk : k ≤ r)
    (u : ∀ j : Fin k, Fin (sortedBreakpoints (B ⟨j.val, lt_of_lt_of_le j.isLt hk⟩)).length) : ℝ :=
  ∑ τ : (∀ j : Fin (r - k), Fin (sortedBreakpoints (B ⟨k + j.val, by omega⟩)).length),
    (∏ j : Fin (r - k), cellProb (B ⟨k + j.val, by omega⟩) (τ j)) *
      C (fun i : Fin r =>
        if h : i.val < k then cellLo (B ⟨i.val, lt_of_lt_of_le h hk⟩) (u ⟨i.val, h⟩)
        else cellLo (B ⟨k + (i.val - k), by omega⟩) (τ ⟨i.val - k, by omega⟩))

/-- At `k = 0`, `condExpPrefix` equals the unconditional randomized expectation `Φ_0 = 𝔼[C(U)]`. -/
theorem condExpPrefix_zero {r : ℕ} (B : Fin r → Finset ℝ)
    (h0 : ∀ j, (0 : ℝ) ∈ B j) (hB : ∀ j, ∀ b ∈ B j, b ∈ Set.Ico (0 : ℝ) 1)
    (C : (Fin r → ℝ) → ℝ)
    (hconst : ∀ (ω₁ ω₂ : Fin r → ℝ),
      (∀ j, ∀ b ∈ B j, b ≤ Int.fract (ω₁ j) ↔ b ≤ Int.fract (ω₂ j)) → C ω₁ = C ω₂) :
    condExpPrefix B C 0 (Nat.zero_le r) (fun j => Fin.elim0 j) =
      ∫ ω, C ω ∂(piUnitUniform (Fin r)) := by
  rw [integral_eq_sum_cells B h0 hB C hconst]
  unfold condExpPrefix
  let e : (∀ j : Fin (r - 0), Fin (sortedBreakpoints (B ⟨0 + j.val, by omega⟩)).length) ≃
      (∀ j : Fin r, Fin (sortedBreakpoints (B j)).length) :=
    { toFun := fun τ j => cast (by congr 2; ext; simp) (τ ⟨j.val, by omega⟩)
      invFun := fun σ j => cast (by congr 2; ext; simp) (σ ⟨j.val, by omega⟩)
      left_inv := fun τ => by
        funext j; simp
      right_inv := fun σ => by
        funext j; simp }
  refine Fintype.sum_equiv e _ _ fun τ => ?_
  refine congrArg₂ (· * ·) ?_ ?_
  · let eFin : Fin (r - 0) ≃ Fin r := finCongr (Nat.sub_zero r)
    refine Fintype.prod_equiv eFin _ _ fun j => ?_
    dsimp only [e, eFin]
    congr 1
    · ext; simp
    · exact (cast_heq _ _).symm
  · congr 1; funext i
    have hnot : ¬ i.val < 0 := Nat.not_lt_zero _
    rw [dite_eq_right hnot]
    dsimp only [e]
    congr 1
    · ext; simp
    · exact (cast_heq _ _).symm

/-- At `k = r`, `condExpPrefix` equals the deterministic cost `C(u)` (`main.tex:1341`). -/
theorem condExpPrefix_full {r : ℕ} (B : Fin r → Finset ℝ) (C : (Fin r → ℝ) → ℝ)
    (u : ∀ j : Fin r, Fin (sortedBreakpoints (B j)).length) :
    condExpPrefix B C r le_rfl u = C (fun j => cellLo (B j) (u j)) := by
  unfold condExpPrefix
  have hsub : Subsingleton (∀ j : Fin (r - r),
      Fin (sortedBreakpoints (B ⟨r + j.val, by omega⟩)).length) :=
    ⟨fun a b => funext fun j => Fin.elim0 (cast (by rw [Nat.sub_self]) j)⟩
  have hne : Nonempty (∀ j : Fin (r - r),
      Fin (sortedBreakpoints (B ⟨r + j.val, by omega⟩)).length) :=
    ⟨fun j => Fin.elim0 (cast (by rw [Nat.sub_self]) j)⟩
  rw [Fintype.sum_subsingleton _ hne.some]
  have hemp : (Finset.univ : Finset (Fin (r - r))) = ∅ := by
    ext j; exact Fin.elim0 (cast (by rw [Nat.sub_self]) j)
  rw [hemp, Finset.prod_empty, one_mul]
  congr 1; funext i
  rw [dite_eq_left i.isLt]

/-- Extending a `k`-prefix of cell indices by one step `s` at coordinate `k`. -/
def snocCell {r : ℕ} (B : Fin r → Finset ℝ) {k : ℕ} (hk : k < r)
    (u : ∀ j : Fin k, Fin (sortedBreakpoints (B ⟨j.val, lt_of_lt_of_le j.isLt hk.le⟩)).length)
    (s : Fin (sortedBreakpoints (B ⟨k, hk⟩)).length) :
    ∀ j : Fin (k + 1), Fin (sortedBreakpoints (B ⟨j.val, by omega⟩)).length :=
  fun j =>
    if h : j.val < k then u ⟨j.val, h⟩
    else cast (congrArg (fun idx => Fin (sortedBreakpoints (B idx)).length)
      (Fin.ext (by dsimp only; have := j.isLt; omega))) s

private lemma cellProb_heq {B₁ B₂ : Finset ℝ} {s₁ : Fin (sortedBreakpoints B₁).length}
    {s₂ : Fin (sortedBreakpoints B₂).length} (hB : B₁ = B₂) (hs : s₁ ≍ s₂) :
    cellProb B₁ s₁ = cellProb B₂ s₂ := by
  subst hB; cases eq_of_heq hs; rfl

private lemma cellLo_heq {B₁ B₂ : Finset ℝ} {s₁ : Fin (sortedBreakpoints B₁).length}
    {s₂ : Fin (sortedBreakpoints B₂).length} (hB : B₁ = B₂) (hs : s₁ ≍ s₂) :
    cellLo B₁ s₁ = cellLo B₂ s₂ := by
  subst hB; cases eq_of_heq hs; rfl

/-- **Tower Property (`main.tex:1330-1333`)**: averaging `Φ_{k+1}(u, s)` over the breakpoint cells
`s` of coordinate `k` recovers `Φ_k(u)`. -/
theorem condExpPrefix_tower {r : ℕ} (B : Fin r → Finset ℝ) (C : (Fin r → ℝ) → ℝ)
    {k : ℕ} (hk : k < r)
    (u : ∀ j : Fin k, Fin (sortedBreakpoints (B ⟨j.val, lt_of_lt_of_le j.isLt hk.le⟩)).length) :
    ∑ s : Fin (sortedBreakpoints (B ⟨k, hk⟩)).length,
        cellProb (B ⟨k, hk⟩) s * condExpPrefix B C (k + 1) hk (snocCell B hk u s) =
      condExpPrefix B C k hk.le u := by
  unfold condExpPrefix
  simp_rw [Finset.mul_sum]
  rw [← Fintype.sum_prod_type']
  let e : (Fin (sortedBreakpoints (B ⟨k, hk⟩)).length ×
        (∀ j : Fin (r - (k + 1)), Fin (sortedBreakpoints (B ⟨k + 1 + j.val, by omega⟩)).length)) ≃
      (∀ j : Fin (r - k), Fin (sortedBreakpoints (B ⟨k + j.val, by omega⟩)).length) :=
    { toFun := fun ⟨s, τ⟩ j =>
        if h : j.val = 0 then
          cast (congrArg (fun idx => Fin (sortedBreakpoints (B idx)).length)
            (Fin.ext (by dsimp only; omega))) s
        else
          cast (congrArg (fun idx => Fin (sortedBreakpoints (B idx)).length)
            (Fin.ext (by have := j.isLt; dsimp only; omega)))
            (τ ⟨j.val - 1, by have := j.isLt; omega⟩)
      invFun := fun τ =>
        (cast (congrArg (fun idx => Fin (sortedBreakpoints (B idx)).length)
            (Fin.ext (by dsimp only; omega))) (τ ⟨0, by omega⟩),
         fun j => cast (congrArg (fun idx => Fin (sortedBreakpoints (B idx)).length)
            (Fin.ext (by have := j.isLt; dsimp only; omega)))
           (τ ⟨j.val + 1, by have := j.isLt; omega⟩))
      left_inv := fun ⟨s, τ⟩ => by
        refine Prod.ext ?_ ?_
        · simp
        · funext j; simp
      right_inv := fun τ => by
        funext j
        by_cases hj : j.val = 0
        · simp only [dite_eq_left hj]
          apply eq_of_heq
          refine (cast_heq _ _).trans ((cast_heq _ _).trans ?_)
          congr 1; ext; dsimp only; omega
        · simp only [dite_eq_right hj]
          apply eq_of_heq
          refine (cast_heq _ _).trans ((cast_heq _ _).trans ?_)
          congr 1; ext; dsimp only; omega }
  refine Fintype.sum_equiv e _ _ fun ⟨s, τ⟩ => ?_
  rw [← mul_assoc]
  refine congrArg₂ (· * ·) ?_ ?_
  · have hzero : (⟨0, by omega⟩ : Fin (r - k)) ∈ (Finset.univ : Finset (Fin (r - k))) :=
      Finset.mem_univ _
    rw [← Finset.mul_prod_erase Finset.univ _ hzero]
    refine congrArg₂ (· * ·) ?_ ?_
    · dsimp only [e]; simp
    · let z0 : Fin (r - k) := ⟨0, by omega⟩
      let eRest : Fin (r - (k + 1)) ≃ {j : Fin (r - k) // j ∈ Finset.univ.erase z0} :=
        { toFun := fun j => ⟨⟨j.val + 1, by omega⟩, by simp [z0]⟩
          invFun := fun j => ⟨j.1.val - 1, by
            have hne := (Finset.mem_erase.mp j.2).1
            have : j.1.val ≠ 0 := fun h => hne (Fin.ext h)
            omega⟩
          left_inv := fun j => by ext; simp
          right_inv := fun j => by
            ext; dsimp only
            have hne := (Finset.mem_erase.mp j.2).1
            have : j.1.val ≠ 0 := fun h => hne (Fin.ext h)
            omega }
      have hprod_att : ∏ x ∈ Finset.univ.erase z0,
            cellProb (B ⟨k + x.val, by omega⟩) (e (s, τ) x) =
          ∏ x ∈ (Finset.univ.erase z0).attach,
            cellProb (B ⟨k + x.1.val, by omega⟩) (e (s, τ) x.1) :=
        (Finset.prod_attach (Finset.univ.erase z0)
          (fun x => cellProb (B ⟨k + x.val, by omega⟩) (e (s, τ) x))).symm
      rw [show (⟨0, by omega⟩ : Fin (r - k)) = z0 from rfl, hprod_att]
      refine Fintype.prod_equiv eRest _ _ fun j => ?_
      have hne : j.val + 1 ≠ 0 := Nat.succ_ne_zero _
      simp only [e, eRest, Equiv.coe_fn_mk, dite_eq_right hne]
      refine cellProb_heq (congrArg B (Fin.ext (by dsimp only; omega))) ?_
      refine HEq.trans ?_ (cast_heq _ _).symm
      congr 1
  · congr 1; funext i
    by_cases hi1 : i.val < k
    · have hi2 : i.val < k + 1 := Nat.lt_succ_of_lt hi1
      rw [dite_eq_left hi2, dite_eq_left hi1]
      dsimp only [snocCell]; rw [dite_eq_left hi1]
    · by_cases hik : i.val = k
      · have hi2 : i.val < k + 1 := by omega
        rw [dite_eq_left hi2, dite_eq_right hi1]
        have hsub0 : i.val - k = 0 := by omega
        simp only [snocCell, e, Equiv.coe_fn_mk, dite_eq_right hi1, dite_eq_left hsub0]
        exact cellLo_heq (congrArg B (Fin.ext (by dsimp only; omega)))
          ((cast_heq _ _).trans (cast_heq _ _).symm)
      · have hi2 : ¬ i.val < k + 1 := by omega
        rw [dite_eq_right hi2, dite_eq_right hi1]
        have hsub : i.val - k ≠ 0 := by omega
        simp only [e, Equiv.coe_fn_mk, dite_eq_right hsub]
        refine cellLo_heq (congrArg B (Fin.ext (by dsimp only; omega))) ?_
        refine HEq.trans ?_ (cast_heq _ _).symm
        congr 1

/-- **Method of Conditional Expectations (`main.tex:1334-1342`)**: iterating the greedy choice
`s* ∈ argmin_s Φ_{k+1}(u, s)` over `k = 0, …, r - 1` produces a deterministic breakpoint vector
`u*` with `u* j ∈ B j` and `C u* ≤ ∫ ω, C ω ∂(piUnitUniform (Fin r))`. -/
theorem derandomize_fin_cost {r : ℕ} (B : Fin r → Finset ℝ)
    (h0 : ∀ j, (0 : ℝ) ∈ B j) (hB : ∀ j, ∀ b ∈ B j, b ∈ Set.Ico (0 : ℝ) 1)
    (C : (Fin r → ℝ) → ℝ)
    (hconst : ∀ (ω₁ ω₂ : Fin r → ℝ),
      (∀ j, ∀ b ∈ B j, b ≤ Int.fract (ω₁ j) ↔ b ≤ Int.fract (ω₂ j)) → C ω₁ = C ω₂) :
    ∃ ustar : Fin r → ℝ, (∀ j, ustar j ∈ B j) ∧
      C ustar ≤ ∫ ω, C ω ∂(piUnitUniform (Fin r)) := by
  have hstep : ∀ (k : ℕ) (hk : k ≤ r),
      ∃ u : ∀ j : Fin k, Fin (sortedBreakpoints (B ⟨j.val, lt_of_lt_of_le j.isLt hk⟩)).length,
        condExpPrefix B C k hk u ≤ ∫ ω, C ω ∂(piUnitUniform (Fin r)) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨fun j => Fin.elim0 j, (condExpPrefix_zero B h0 hB C hconst).le⟩
    | succ k ih =>
      intro hk
      obtain ⟨u, hu⟩ := ih (Nat.le_of_succ_le hk)
      have hne : (Finset.univ : Finset (Fin (sortedBreakpoints (B ⟨k, hk⟩)).length)).Nonempty :=
        ⟨⟨0, sortedBreakpoints_nonempty (h0 ⟨k, hk⟩)⟩, Finset.mem_univ _⟩
      obtain ⟨sstar, -, hmin⟩ := Finset.exists_min_image Finset.univ
        (fun s => condExpPrefix B C (k + 1) hk (snocCell B hk u s)) hne
      have hle_avg : condExpPrefix B C (k + 1) hk (snocCell B hk u sstar) ≤
          condExpPrefix B C k (Nat.le_of_succ_le hk) u := by
        rw [← condExpPrefix_tower B C hk u]
        calc condExpPrefix B C (k + 1) hk (snocCell B hk u sstar)
            = (∑ s : Fin (sortedBreakpoints (B ⟨k, hk⟩)).length, cellProb (B ⟨k, hk⟩) s) *
                condExpPrefix B C (k + 1) hk (snocCell B hk u sstar) := by
              rw [sum_cellProb_eq_one (h0 ⟨k, hk⟩) (hB ⟨k, hk⟩), one_mul]
          _ = ∑ s : Fin (sortedBreakpoints (B ⟨k, hk⟩)).length,
                cellProb (B ⟨k, hk⟩) s *
                  condExpPrefix B C (k + 1) hk (snocCell B hk u sstar) := Finset.sum_mul _ _ _
          _ ≤ ∑ s : Fin (sortedBreakpoints (B ⟨k, hk⟩)).length,
                cellProb (B ⟨k, hk⟩) s *
                  condExpPrefix B C (k + 1) hk (snocCell B hk u s) :=
              Finset.sum_le_sum fun s _ =>
                mul_le_mul_of_nonneg_left (hmin s (Finset.mem_univ s))
                  (cellProb_nonneg (hB ⟨k, hk⟩) s)
      exact ⟨snocCell B hk u sstar, hle_avg.trans hu⟩
  obtain ⟨u, hu⟩ := hstep r le_rfl
  rw [condExpPrefix_full] at hu
  exact ⟨fun j => cellLo (B j) (u j), fun j => cellLo_mem (B j) (u j), hu⟩

/-- Coordinate-reindexed version of `derandomize_fin_cost` for any finite index type `ι`. -/
theorem derandomize_product_cost {ι : Type*} [Fintype ι] (B : ι → Finset ℝ)
    (h0 : ∀ i, (0 : ℝ) ∈ B i) (hB : ∀ i, ∀ b ∈ B i, b ∈ Set.Ico (0 : ℝ) 1)
    (C : (ι → ℝ) → ℝ)
    (hconst : ∀ (ω₁ ω₂ : ι → ℝ),
      (∀ i, ∀ b ∈ B i, b ≤ Int.fract (ω₁ i) ↔ b ≤ Int.fract (ω₂ i)) → C ω₁ = C ω₂) :
    ∃ ustar : ι → ℝ, (∀ i, ustar i ∈ B i) ∧
      C ustar ≤ ∫ ω, C ω ∂(piUnitUniform ι) := by
  classical
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let B' : Fin (Fintype.card ι) → Finset ℝ := fun j => B (e j)
  let C' : (Fin (Fintype.card ι) → ℝ) → ℝ := fun ω => C (fun i => ω (e.symm i))
  have hconst' : ∀ (ω₁ ω₂ : Fin (Fintype.card ι) → ℝ),
      (∀ j, ∀ b ∈ B' j, b ≤ Int.fract (ω₁ j) ↔ b ≤ Int.fract (ω₂ j)) → C' ω₁ = C' ω₂ := by
    intro ω₁ ω₂ h
    exact hconst _ _ fun i b hb => by
      simpa only [B', Equiv.apply_symm_apply] using h (e.symm i) b (by simpa [B'] using hb)
  obtain ⟨u', hu'mem, hu'le⟩ := derandomize_fin_cost B' (fun j => h0 (e j)) (fun j => hB (e j))
    C' hconst'
  have hint_eq : ∫ ω, C' ω ∂(piUnitUniform (Fin (Fintype.card ι))) =
      ∫ ω, C ω ∂(piUnitUniform ι) := by
    rw [integral_eq_sum_cells B' (fun j => h0 (e j)) (fun j => hB (e j)) C' hconst']
    let μ := piUnitUniform ι
    let Cell (σ : ∀ i : ι, Fin (sortedBreakpoints (B i)).length) : Set (ι → ℝ) :=
      {ω | ∀ i : ι, ω i ∈ cellSet (B i) (σ i)}
    have hmeas_cell (σ : ∀ i : ι, Fin (sortedBreakpoints (B i)).length) :
        MeasurableSet (Cell σ) := by
      have heq : Cell σ = ⋂ i : ι, (fun ω : ι → ℝ => ω i) ⁻¹' cellSet (B i) (σ i) := by
        ext ω; simp [Cell]
      rw [heq]
      exact MeasurableSet.iInter fun i =>
        measurable_pi_apply i (measurableSet_inShiftedLattice_all _ _)
    have hprob_cell (σ : ∀ i : ι, Fin (sortedBreakpoints (B i)).length) :
        μ.real (Cell σ) = ∏ i : ι, cellProb (B i) (σ i) := by
      have hset : Cell σ = {ω | ∀ i ∈ (Finset.univ : Finset ι), ω i ∈ cellSet (B i) (σ i)} := by
        ext ω; simp [Cell]
      rw [Measure.real, hset, piUnitUniform_finset_inter Finset.univ _, ENNReal.toReal_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hlo : 0 ≤ cellLo (B i) (σ i) := (hB i _ (cellLo_mem (B i) (σ i))).1
      have hhi : cellHi (B i) (σ i) ≤ 1 := cellHi_le_one (hB i) (σ i)
      have hlt : cellLo (B i) (σ i) < cellHi (B i) (σ i) := cellLo_lt_cellHi (hB i) (σ i)
      change (unitUniformMeasure {u | inShiftedLattice (cellLo (B i) (σ i))
        (cellHi (B i) (σ i)) u}).toReal = cellHi (B i) (σ i) - cellLo (B i) (σ i)
      rw [← Measure.real, unitUniformMeasure_real_inShiftedLattice hlt.le (by linarith)]
    have hpt (ω : ι → ℝ) : C ω = ∑ σ : (∀ i : ι, Fin (sortedBreakpoints (B i)).length),
        if ω ∈ Cell σ then C (fun i => cellLo (B i) (σ i)) else 0 := by
      choose σ₀ hσ₀ huniq using fun i : ι => existsUnique_mem_cellSet (h0 i) (hB i) (ω i)
      have hmem₀ : ω ∈ Cell σ₀ := hσ₀
      have honly : ∀ σ, ω ∈ Cell σ ↔ σ = σ₀ := fun σ =>
        ⟨fun h => funext fun i => huniq i (σ i) (h i), fun h => h ▸ hmem₀⟩
      rw [Finset.sum_eq_single σ₀]
      · rw [ite_eq_left hmem₀]
        exact hconst ω (fun i => cellLo (B i) (σ₀ i)) fun i =>
          same_side_of_mem_cellSet (hB i) (hσ₀ i)
      · intro σ _ hne
        exact ite_eq_right fun h => hne ((honly σ).mp h)
      · intro h; exact absurd (Finset.mem_univ σ₀) h
    have hfun : C = fun ω => ∑ σ : (∀ i : ι, Fin (sortedBreakpoints (B i)).length),
        if ω ∈ Cell σ then C (fun i => cellLo (B i) (σ i)) else 0 := funext hpt
    conv_rhs => rw [hfun]
    dsimp only
    rw [integral_finsetSum (s := Finset.univ)
      (f := fun σ ω => if ω ∈ Cell σ then C (fun i => cellLo (B i) (σ i)) else 0)
      (fun σ _ => integrable_ite_const (hmeas_cell σ) _)]
    have hterm : ∀ σ : (∀ i : ι, Fin (sortedBreakpoints (B i)).length),
        (∫ ω, (if ω ∈ Cell σ then C (fun i => cellLo (B i) (σ i)) else 0)
            ∂(piUnitUniform ι)) =
          (∏ i : ι, cellProb (B i) (σ i)) * C (fun i => cellLo (B i) (σ i)) := fun σ =>
      (integral_ite_const (hmeas_cell σ) _).trans
        (congrArg (· * C (fun i => cellLo (B i) (σ i))) (hprob_cell σ))
    simp_rw [hterm]
    let eσ : (∀ j : Fin (Fintype.card ι), Fin (sortedBreakpoints (B' j)).length) ≃
        (∀ i : ι, Fin (sortedBreakpoints (B i)).length) :=
      { toFun := fun σ i => cast (by simp [B']) (σ (e.symm i))
        invFun := fun σ j => σ (e j)
        left_inv := fun σ => by
          funext j
          apply eq_of_heq
          refine (cast_heq _ _).trans ?_
          congr 1
          exact e.symm_apply_apply j
        right_inv := fun σ => by
          funext i
          dsimp only
          apply eq_of_heq
          refine (cast_heq _ _).trans ?_
          congr 1
          exact e.apply_symm_apply i }
    refine Fintype.sum_equiv eσ _ _ fun σ => ?_
    congr 1
    · refine Fintype.prod_equiv e _ _ fun j => ?_
      dsimp only [eσ, B']
      congr 1
      apply eq_of_heq
      refine ((cast_heq _ _).trans ?_).symm
      congr 1
      exact e.symm_apply_apply j
    · dsimp only [C', eσ]
      congr 1; funext i
      congr 1
      · simp [B']
      · exact (cast_heq _ _).symm
  refine ⟨fun i => u' (e.symm i), fun i => ?_, ?_⟩
  · simpa only [B', Equiv.apply_symm_apply] using hu'mem (e.symm i)
  · exact hu'le.trans_eq hint_eq

/-! ### 3. Polynomial-Size Maximal-Block Enumeration Formula (`main.tex:1351-1361`) -/

/-- Predicate that `[a, b]` is a maximal consecutive run of unselected (`false`) indices. -/
@[expose] def IsMaximalUnselectedBlock {m : ℕ} (sel : Fin m → Bool) (a b : Fin m) : Prop :=
  a ≤ b ∧
  (∀ i : Fin m, a ≤ i → i ≤ b → sel i = false) ∧
  (∀ h : 0 < a.val, sel ⟨a.val - 1, by omega⟩ = true) ∧
  (∀ h : b.val + 1 < m, sel ⟨b.val + 1, h⟩ = true)

instance instDecidableIsMaximalUnselectedBlock {m : ℕ} (sel : Fin m → Bool) (a b : Fin m) :
    Decidable (IsMaximalUnselectedBlock sel a b) := by
  unfold IsMaximalUnselectedBlock
  infer_instance

/-- Vertical segment index intervals on vertical line `xv` lying entirely within `[a, b]`. -/
noncomputable def vertIntervalsInBlock (inst : AxisParallelInstance) (xv : ℝ)
    (a b : Fin (vertLinePts inst.points xv).length) :
    Finset (Fin (vertLinePts inst.points xv).length × Fin (vertLinePts inst.points xv).length) := by
  classical
  let L := vertLinePts inst.points xv
  exact (inst.vertSegs.filter fun s => s.x = xv).biUnion fun s =>
    let S : Finset (Fin L.length) := Finset.univ.filter fun i => s.contains L[i]
    if h : S.Nonempty then
      if a ≤ S.min' h ∧ S.max' h ≤ b then {(S.min' h, S.max' h)} else ∅
    else ∅

/-- **Exact Block-Enumeration Identity (`main.tex:1353-1359`)**: the Phase II repair cost on any
vertical line `xv` decomposes as the sum, over all `O(m²)` candidate blocks `[a, b]`, of the
indicator that `[a, b]` is a maximal unselected block times `opt1D (vertIntervalsInBlock a b)`. -/
theorem vertLinePhase2Cost_eq_sum_maximalBlocks (inst : AxisParallelInstance)
    {Q₁ : Finset (ℝ × ℝ)} (hQ₁ : Q₁ ⊆ inst.points) (xv : ℝ) :
    let L := vertLinePts inst.points xv
    let sel : Fin L.length → Bool := fun i => decide (L[i] ∈ Q₁)
    vertLinePhase2Cost inst Q₁ xv =
      ∑ a : Fin L.length, ∑ b : Fin L.length,
        if IsMaximalUnselectedBlock sel a b then
          opt1D (vertIntervalsInBlock inst xv a b) (fun i => inst.weight L[i])
        else 0 := by
  classical
  intro L sel
  let w : Fin L.length → ℝ := fun i => inst.weight L[i]
  have hw : ∀ i, 0 ≤ w i := fun i =>
    inst.weight_nonneg _ (mem_vertLinePts.mp (List.getElem_mem i.isLt)).1
  let Bset : Finset (Fin L.length × Fin L.length) :=
    Finset.univ.filter fun p => IsMaximalUnselectedBlock sel p.1 p.2
  have hsum_eq : ∑ a : Fin L.length, ∑ b : Fin L.length,
        (if IsMaximalUnselectedBlock sel a b then opt1D (vertIntervalsInBlock inst xv a b) w
         else 0) =
      ∑ p ∈ Bset, opt1D (vertIntervalsInBlock inst xv p.1 p.2) w := by
    rw [← Fintype.sum_prod_type', Finset.sum_filter]
  rw [hsum_eq, vertLinePhase2Cost_eq]
  have hblk_valid (p : Fin L.length × Fin L.length) :
      ∀ iv ∈ vertIntervalsInBlock inst xv p.1 p.2, iv.1 ≤ iv.2 := by
    intro iv hiv
    simp only [vertIntervalsInBlock, Finset.mem_biUnion, Finset.mem_filter] at hiv
    obtain ⟨s, -, hsiv⟩ := hiv
    split_ifs at hsiv with h1 h2
    · simp only [Finset.mem_singleton] at hsiv
      subst hsiv
      exact Finset.min'_le _ _ (Finset.max'_mem _ h1)
    · simp at hsiv
    · simp at hsiv
  have hblk_disj : ∀ p₁ ∈ Bset, ∀ p₂ ∈ Bset, p₁ ≠ p₂ →
      Disjoint (Finset.Icc p₁.1 p₁.2) (Finset.Icc p₂.1 p₂.2) := by
    intro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ hne
    obtain ⟨hab₁, hun₁, hpre₁, hnxt₁⟩ := (Finset.mem_filter.mp hp₁).2
    obtain ⟨hab₂, hun₂, hpre₂, hnxt₂⟩ := (Finset.mem_filter.mp hp₂).2
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    obtain ⟨ha₁i, hib₁⟩ := Finset.mem_Icc.mp hi₁
    obtain ⟨ha₂i, hib₂⟩ := Finset.mem_Icc.mp hi₂
    have ha₁i' : a₁.val ≤ i.val := Fin.le_iff_val_le_val.mp ha₁i
    have hib₁' : i.val ≤ b₁.val := Fin.le_iff_val_le_val.mp hib₁
    have ha₂i' : a₂.val ≤ i.val := Fin.le_iff_val_le_val.mp ha₂i
    have hib₂' : i.val ≤ b₂.val := Fin.le_iff_val_le_val.mp hib₂
    have ha_eq : a₁ = a₂ := by
      by_contra hne_a
      rcases lt_or_gt_of_ne hne_a with hlt | hgt
      · have hpos : 0 < a₂.val := lt_of_le_of_lt (Nat.zero_le _) hlt
        have htrue := hpre₂ hpos
        have hfalse := hun₁ ⟨a₂.val - 1, by omega⟩
          (Fin.le_iff_val_le_val.mpr (by dsimp only; omega))
          (Fin.le_iff_val_le_val.mpr (by dsimp only; omega))
        rw [htrue] at hfalse; exact Bool.noConfusion hfalse
      · have hpos : 0 < a₁.val := lt_of_le_of_lt (Nat.zero_le _) hgt
        have htrue := hpre₁ hpos
        have hfalse := hun₂ ⟨a₁.val - 1, by omega⟩
          (Fin.le_iff_val_le_val.mpr (by dsimp only; omega))
          (Fin.le_iff_val_le_val.mpr (by dsimp only; omega))
        rw [htrue] at hfalse; exact Bool.noConfusion hfalse
    have hb_eq : b₁ = b₂ := by
      by_contra hne_b
      rcases lt_or_gt_of_ne hne_b with hlt | hgt
      · have hltm : b₁.val + 1 < L.length := lt_of_le_of_lt hlt b₂.isLt
        have htrue := hnxt₁ hltm
        have hfalse := hun₂ ⟨b₁.val + 1, hltm⟩
          (Fin.le_iff_val_le_val.mpr (by dsimp only; omega))
          (Fin.le_iff_val_le_val.mpr (by dsimp only; omega))
        rw [htrue] at hfalse; exact Bool.noConfusion hfalse
      · have hltm : b₂.val + 1 < L.length := lt_of_le_of_lt hgt b₁.isLt
        have htrue := hnxt₂ hltm
        have hfalse := hun₁ ⟨b₂.val + 1, hltm⟩
          (Fin.le_iff_val_le_val.mpr (by dsimp only; omega))
          (Fin.le_iff_val_le_val.mpr (by dsimp only; omega))
        rw [htrue] at hfalse; exact Bool.noConfusion hfalse
    exact hne (Prod.ext ha_eq hb_eq)
  have hmem_res_iff (iv : Fin L.length × Fin L.length) :
      iv ∈ residualVertIntervals inst Q₁ xv ↔
        ∃ p ∈ Bset, iv ∈ vertIntervalsInBlock inst xv p.1 p.2 := by
    rw [mem_residualVertIntervals]
    constructor
    · rintro ⟨s, hsV, hsx, hsun, hSne, rfl⟩
      let S : Finset (Fin L.length) := Finset.univ.filter fun i => s.contains L[i]
      have hSne' : S.Nonempty := hSne
      have hall_un : ∀ i : Fin L.length, S.min' hSne' ≤ i → i ≤ S.max' hSne' → sel i = false := by
        intro i h1 h2
        simp only [sel, decide_eq_false_iff_not]
        intro hmem
        refine hsun L[i] hmem ?_
        have hmin_s : s.contains L[S.min' hSne'] :=
          (Finset.mem_filter.mp (Finset.min'_mem S hSne')).2
        have hmax_s : s.contains L[S.max' hSne'] :=
          (Finset.mem_filter.mp (Finset.max'_mem S hSne')).2
        have hx_i : L[i].1 = xv := (mem_vertLinePts.mp (List.getElem_mem i.isLt)).2
        exact ⟨hx_i.trans hsx.symm, hmin_s.2.1.trans (vertLinePts_snd_mono h1),
          (vertLinePts_snd_mono h2).trans hmax_s.2.2⟩
      let before : Finset (Fin L.length) :=
        Finset.univ.filter fun u => u < S.min' hSne' ∧ sel u = true
      let after : Finset (Fin L.length) :=
        Finset.univ.filter fun u => S.max' hSne' < u ∧ sel u = true
      let a : Fin L.length :=
        if h : before.Nonempty then
          ⟨(before.max' h).val + 1, lt_of_le_of_lt
            (Fin.lt_def.mp (Finset.mem_filter.mp (Finset.max'_mem before h)).2.1)
            (S.min' hSne').isLt⟩
        else ⟨0, Nat.pos_of_ne_zero (by have := (S.min' hSne').isLt; omega)⟩
      let b : Fin L.length :=
        if h : after.Nonempty then
          ⟨(after.min' h).val - 1, by have := (after.min' h).isLt; omega⟩
        else ⟨L.length - 1, by have := (S.min' hSne').isLt; omega⟩
      have ha_le : a ≤ S.min' hSne' := by
        dsimp only [a]; split_ifs with h
        · exact Fin.le_iff_val_le_val.mpr
            (Fin.lt_def.mp (Finset.mem_filter.mp (Finset.max'_mem before h)).2.1)
        · exact Fin.le_iff_val_le_val.mpr (Nat.zero_le _)
      have hmax_le_b : S.max' hSne' ≤ b := by
        dsimp only [b]; split_ifs with h
        · have hm := Fin.lt_def.mp (Finset.mem_filter.mp (Finset.min'_mem after h)).2.1
          exact Fin.le_iff_val_le_val.mpr (by dsimp only; omega)
        · exact Fin.le_iff_val_le_val.mpr (by have := (S.max' hSne').isLt; dsimp only; omega)
      have hab_mem : (a, b) ∈ Bset := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ha_le.trans ((Finset.min'_le S _ (Finset.max'_mem S hSne')).trans hmax_le_b),
          ?_, ?_, ?_⟩
        · intro i hai hib
          by_cases h1 : i < S.min' hSne'
          · by_contra hne
            have ht : sel i = true := Bool.eq_true_of_not_eq_false hne
            have hbi : i ∈ before := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, ht⟩
            have hne_b : before.Nonempty := ⟨i, hbi⟩
            have hle := Fin.le_iff_val_le_val.mp (Finset.le_max' before i hbi)
            have hai' := Fin.le_iff_val_le_val.mp hai
            dsimp only [a] at hai'; rw [dite_eq_left hne_b] at hai'; dsimp only at hai'; omega
          · by_cases h2 : S.max' hSne' < i
            · by_contra hne
              have ht : sel i = true := Bool.eq_true_of_not_eq_false hne
              have hai_a : i ∈ after := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, ht⟩
              have hne_a : after.Nonempty := ⟨i, hai_a⟩
              have hle := Fin.le_iff_val_le_val.mp (Finset.min'_le after i hai_a)
              have hib' := Fin.le_iff_val_le_val.mp hib
              dsimp only [b] at hib'; rw [dite_eq_left hne_a] at hib'; dsimp only at hib'
              have hpos_m : 0 < (after.min' hne_a).val :=
                lt_of_le_of_lt (Nat.zero_le _)
                  (Fin.lt_def.mp (Finset.mem_filter.mp (Finset.min'_mem after hne_a)).2.1)
              omega
            · exact hall_un i (not_lt.mp h1) (not_lt.mp h2)
        · intro hpos
          dsimp only [a] at hpos ⊢
          split_ifs at hpos ⊢ with h
          · simpa using (Finset.mem_filter.mp (Finset.max'_mem before h)).2.2
          · simp at hpos
        · intro hlt
          dsimp only [b] at hlt ⊢
          split_ifs at hlt ⊢ with h
          · have hpos_m : 0 < (after.min' h).val :=
              lt_of_le_of_lt (Nat.zero_le _)
                (Fin.lt_def.mp (Finset.mem_filter.mp (Finset.min'_mem after h)).2.1)
            have hidx : (⟨(after.min' h).val - 1 + 1, hlt⟩ : Fin L.length) = after.min' h := by
              ext; dsimp only; omega
            rw [hidx]
            exact (Finset.mem_filter.mp (Finset.min'_mem after h)).2.2
          · dsimp only at hlt; omega
      refine ⟨(a, b), hab_mem, ?_⟩
      simp only [vertIntervalsInBlock, Finset.mem_biUnion, Finset.mem_filter]
      refine ⟨s, ⟨hsV, hsx⟩, ?_⟩
      rw [dite_eq_left hSne', ite_eq_left ⟨ha_le, hmax_le_b⟩]
      exact Finset.mem_singleton_self _
    · rintro ⟨⟨a, b⟩, hpB, hiv⟩
      obtain ⟨-, hun, -, -⟩ := (Finset.mem_filter.mp hpB).2
      simp only [vertIntervalsInBlock, Finset.mem_biUnion, Finset.mem_filter] at hiv
      obtain ⟨s, ⟨hsV, hsx⟩, hsiv⟩ := hiv
      split_ifs at hsiv with hSne hsub
      · simp only [Finset.mem_singleton] at hsiv
        subst hsiv
        refine ⟨s, hsV, hsx, ?_, hSne, rfl⟩
        intro p hpQ hps
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp
          (mem_vertLinePts.mpr ⟨hQ₁ hpQ, hps.1.trans hsx⟩)
        let S : Finset (Fin L.length) := Finset.univ.filter fun j => s.contains L[j]
        have hiS : (⟨i, hi⟩ : Fin L.length) ∈ S :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hps⟩
        have hlo : a ≤ ⟨i, hi⟩ := hsub.1.trans (Finset.min'_le S ⟨i, hi⟩ hiS)
        have hhi : (⟨i, hi⟩ : Fin L.length) ≤ b := (Finset.le_max' S ⟨i, hi⟩ hiS).trans hsub.2
        have hf := hun ⟨i, hi⟩ hlo hhi
        simp only [sel, decide_eq_false_iff_not] at hf
        exact hf hpQ
      · simp at hsiv
      · simp at hsiv
  refine le_antisymm ?_ ?_
  · choose Qp hQp_hit hQp_val using fun p : {p // p ∈ Bset} =>
      exists_opt1D (vertIntervalsInBlock inst xv p.1.1 p.1.2) w hw (hblk_valid p.1)
    let Q : Finset (Fin L.length) := Bset.attach.biUnion Qp
    have hQ_hit : Is1DHittingSet (residualVertIntervals inst Q₁ xv) Q := by
      rw [is1DHittingSet_iff]
      intro iv hiv
      obtain ⟨p, hpB, hivp⟩ := (hmem_res_iff iv).mp hiv
      obtain ⟨i, hiQ, h1, h2⟩ := (is1DHittingSet_iff _ _).mp (hQp_hit ⟨p, hpB⟩) iv hivp
      exact ⟨i, Finset.mem_biUnion.mpr ⟨⟨p, hpB⟩, Finset.mem_attach _ _, hiQ⟩, h1, h2⟩
    have hle := opt1D_le_of_is1DHittingSet hw hQ_hit
    calc opt1D (residualVertIntervals inst Q₁ xv) w
        ≤ ∑ i ∈ Q, w i := hle
      _ ≤ ∑ p ∈ Bset.attach, ∑ i ∈ Qp p, w i :=
          sum_biUnion_le_of_nonneg fun _ _ i _ => hw i
      _ = ∑ p ∈ Bset.attach, opt1D (vertIntervalsInBlock inst xv p.1.1 p.1.2) w :=
          Finset.sum_congr rfl fun p _ => hQp_val p
      _ = ∑ p ∈ Bset, opt1D (vertIntervalsInBlock inst xv p.1 p.2) w :=
          Finset.sum_attach Bset fun p => opt1D (vertIntervalsInBlock inst xv p.1 p.2) w
  · obtain ⟨Q, hQ_hit, hQ_val⟩ := exists_opt1D (residualVertIntervals inst Q₁ xv) w hw
      (residualVertIntervals_valid inst Q₁ xv)
    have hQp (p : Fin L.length × Fin L.length) (hp : p ∈ Bset) :
        opt1D (vertIntervalsInBlock inst xv p.1 p.2) w ≤
          ∑ i ∈ Q ∩ Finset.Icc p.1 p.2, w i := by
      refine opt1D_le_of_is1DHittingSet hw ?_
      rw [is1DHittingSet_iff]
      intro iv hiv
      have hiv_res : iv ∈ residualVertIntervals inst Q₁ xv :=
        (hmem_res_iff iv).mpr ⟨p, hp, hiv⟩
      obtain ⟨i, hiQ, h1, h2⟩ := (is1DHittingSet_iff _ _).mp hQ_hit iv hiv_res
      simp only [vertIntervalsInBlock, Finset.mem_biUnion, Finset.mem_filter] at hiv
      obtain ⟨s, -, hsiv⟩ := hiv
      split_ifs at hsiv with hSne hsub
      · simp only [Finset.mem_singleton] at hsiv
        subst hsiv
        exact ⟨i, Finset.mem_inter.mpr ⟨hiQ, Finset.mem_Icc.mpr ⟨hsub.1.trans h1, h2.trans hsub.2⟩⟩,
          h1, h2⟩
      · simp at hsiv
      · simp at hsiv
    have hdisj_Q : Set.PairwiseDisjoint (Bset : Set (Fin L.length × Fin L.length))
        (fun p => Q ∩ Finset.Icc p.1 p.2) := by
      intro p₁ hp₁ p₂ hp₂ hne
      dsimp only [Function.onFun]
      exact (hblk_disj p₁ hp₁ p₂ hp₂ hne).mono Finset.inter_subset_right Finset.inter_subset_right
    calc ∑ p ∈ Bset, opt1D (vertIntervalsInBlock inst xv p.1 p.2) w
        ≤ ∑ p ∈ Bset, ∑ i ∈ Q ∩ Finset.Icc p.1 p.2, w i := Finset.sum_le_sum hQp
      _ = ∑ i ∈ Bset.biUnion (fun p => Q ∩ Finset.Icc p.1 p.2), w i :=
          (Finset.sum_biUnion hdisj_Q).symm
      _ ≤ ∑ i ∈ Q, w i := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.biUnion_subset.mpr fun _ _ => Finset.inter_subset_left) (fun i _ _ => hw i)
      _ = opt1D (residualVertIntervals inst Q₁ xv) w := hQ_val

/-! ### 4. Deterministic Approximation Theorems (`main.tex:1363-1373`) -/

private lemma phase1Select_const_on_breakpoints (P : Finset (ℝ × ℝ)) {x : (ℝ × ℝ) → ℝ}
    (hx : ∀ p ∈ P, 0 ≤ x p ∧ x p ≤ 1) {ω₁ ω₂ : horY P → ℝ}
    (hside : ∀ y : horY P, ∀ b ∈ lineBreakpoints (horLineX P x y.1),
      b ≤ Int.fract (ω₁ y) ↔ b ≤ Int.fract (ω₂ y)) :
    phase1Select P x ω₁ = phase1Select P x ω₂ := by
  ext p
  by_cases hp : p ∈ P
  · rw [mem_phase1Select_iff P x ω₁ hp, mem_phase1Select_iff P x ω₂ hp]
    have hsel_eq : lineSelect (horLineX P x p.2) (ω₁ ⟨p.2, mem_horY_of_mem hp⟩) =
        lineSelect (horLineX P x p.2) (ω₂ ⟨p.2, mem_horY_of_mem hp⟩) :=
      lineSelect_eq_of_same_breakpoint_side
        (fun i => by
          rw [horLineX_apply]
          exact (hx _ (mem_horLinePts.mp (List.getElem_mem i.isLt)).1).2)
        (hside ⟨p.2, mem_horY_of_mem hp⟩)
    rw [hsel_eq]
  · exact iff_of_false (fun h => hp (phase1Select_subset P x ω₁ h))
      (fun h => hp (phase1Select_subset P x ω₂ h))

/-- **Appendix C Theorem — Weighted Axis-Parallel Segments (`main.tex:1363-1367`)**:
there is a deterministic shift vector `u` chosen from the `≤ m + 1` per-line fractional-part
breakpoints such that `twoPhaseSelect inst x u` is a valid hitting set of weight at most
`(1 + 2 / e) * LP ≤ (1 + 2 / e) * OPT`. -/
theorem deterministic_weighted_axis_parallel_approx (inst : AxisParallelInstance) :
    ∃ (x : (ℝ × ℝ) → ℝ) (u : horY inst.points → ℝ),
      inst.IsLPFeasible x ∧
      (∀ y : horY inst.points, u y ∈ lineBreakpoints (horLineX inst.points x y.1)) ∧
      inst.IsHittingSet (twoPhaseSelect inst x u) ∧
      inst.setWeight (twoPhaseSelect inst x u) ≤ (1 + 2 / Real.exp 1) * inst.lpOpt ∧
      inst.setWeight (twoPhaseSelect inst x u) ≤ (1 + 2 / Real.exp 1) * inst.optCost := by
  classical
  obtain ⟨x, hx, hxlp⟩ := inst.exists_lpOpt
  have hx' := (AxisParallelInstance.isLPFeasible_iff inst x).mp hx
  let B : horY inst.points → Finset ℝ := fun y => lineBreakpoints (horLineX inst.points x y.1)
  let C : (horY inst.points → ℝ) → ℝ := fun ω => inst.setWeight (twoPhaseSelect inst x ω)
  have hconst : ∀ ω₁ ω₂ : horY inst.points → ℝ,
      (∀ y, ∀ b ∈ B y, b ≤ Int.fract (ω₁ y) ↔ b ≤ Int.fract (ω₂ y)) → C ω₁ = C ω₂ := by
    intro ω₁ ω₂ h
    have hp1 := phase1Select_const_on_breakpoints inst.points hx'.1 h
    simp only [C, twoPhaseSelect_eq, hp1]
  obtain ⟨u, hu_mem, hu_le⟩ := derandomize_product_cost B
    (fun y => zero_mem_lineBreakpoints _) (fun y _ hb => mem_lineBreakpoints_Ico _ hb) C hconst
  let μ := piUnitUniform (horY inst.points)
  have hmeas_alg : Measurable (fun ω => inst.setWeight (twoPhaseSelect inst x ω)) := by
    have heq : (fun ω => inst.setWeight (twoPhaseSelect inst x ω)) =
        fun ω => inst.setWeight (phase1Select inst.points x ω ∪
          phase2Select inst (phase1Select inst.points x ω)) := by
      funext ω; rw [twoPhaseSelect_eq]
    rw [heq]
    exact measurable_comp_phase1Select inst.points x
      (fun Q₁ => inst.setWeight (Q₁ ∪ phase2Select inst Q₁))
  have hint_alg : Integrable (fun ω => inst.setWeight (twoPhaseSelect inst x ω)) μ :=
    Integrable.of_bound hmeas_alg.aestronglyMeasurable (inst.setWeight inst.points)
      (Filter.Eventually.of_forall fun ω => by
        have hsub := ((AxisParallelInstance.isHittingSet_iff _ _).mp
          (twoPhaseSelect_isHittingSet inst hx ω)).1
        rw [Real.norm_of_nonneg (inst.setWeight_nonneg hsub)]
        exact inst.setWeight_mono hsub (Finset.Subset.refl _))
  have hint_ph1 : Integrable (fun ω => inst.setWeight (phase1Select inst.points x ω)) μ :=
    Integrable.of_bound
      (measurable_comp_phase1Select inst.points x inst.setWeight).aestronglyMeasurable
      (inst.setWeight inst.points)
      (Filter.Eventually.of_forall fun ω => by
        have hsub := phase1Select_subset inst.points x ω
        rw [Real.norm_of_nonneg (inst.setWeight_nonneg hsub)]
        exact inst.setWeight_mono hsub (Finset.Subset.refl _))
  let heavyEvt (xv : ℝ) (i : Fin (vertLinePts inst.points xv).length)
      (ω : horY inst.points → ℝ) : Prop :=
    decide ((vertLinePts inst.points xv)[i] ∈ phase1Select inst.points x ω) = false ∧
    1 ≤ blockMass (fun j => x (vertLinePts inst.points xv)[j])
      (fun j => decide ((vertLinePts inst.points xv)[j] ∈ phase1Select inst.points x ω)) i
  have hmeas_E (xv : ℝ) (i : Fin (vertLinePts inst.points xv).length) :
      MeasurableSet {ω | heavyEvt xv i ω} := by
    obtain ⟨hm, -, -⟩ := vertLine_phase1_indep inst.points hx'.1 xv
    have hm2 : Measurable (fun ω =>
        blockMass (fun j => x (vertLinePts inst.points xv)[j])
          (fun j => decide ((vertLinePts inst.points xv)[j] ∈ phase1Select inst.points x ω)) i) :=
      (measurable_of_finite (fun f : Fin (vertLinePts inst.points xv).length → Bool =>
        blockMass (fun j => x (vertLinePts inst.points xv)[j]) f i)).comp (Measurable.of_eval hm)
    exact ((hm i) (measurableSet_singleton false)).inter (hm2 measurableSet_Ici)
  let U : (horY inst.points → ℝ) → ℝ := fun ω =>
    inst.setWeight (phase1Select inst.points x ω) +
      ∑ xv ∈ vertX inst.points, ∑ i : Fin (vertLinePts inst.points xv).length,
        if heavyEvt xv i ω then
          inst.weight (vertLinePts inst.points xv)[i] * x (vertLinePts inst.points xv)[i]
        else 0
  have hint_ph2 : Integrable (fun ω => ∑ xv ∈ vertX inst.points,
      ∑ i : Fin (vertLinePts inst.points xv).length,
        if heavyEvt xv i ω then
          inst.weight (vertLinePts inst.points xv)[i] * x (vertLinePts inst.points xv)[i]
        else 0) μ :=
    integrable_finsetSum _ fun xv _ => integrable_finsetSum _ fun i _ =>
      integrable_ite_const (hmeas_E xv i) _
  have hle_U : ∀ ω, C ω ≤ U ω := fun ω => by
    dsimp only [C, U]
    rw [twoPhaseSelect_eq]
    refine (inst.setWeight_union_le (phase1Select_subset inst.points x ω)).trans
      (add_le_add le_rfl
        ((setWeight_phase2Select_le inst _).trans (Finset.sum_le_sum fun xv _ => ?_)))
    exact vertLinePhase2Cost_le_weighted_heavyBlock inst hx (phase1Select inst.points x ω) xv
  have hE_le : ∫ ω, C ω ∂μ ≤ (1 + 2 / Real.exp 1) * inst.lpValue x := by
    refine (integral_mono hint_alg (hint_ph1.add hint_ph2) hle_U).trans ?_
    change ∫ ω, (inst.setWeight (phase1Select inst.points x ω) + _) ∂μ ≤ _
    rw [integral_add hint_ph1 hint_ph2]
    have hph1_eq : ∫ ω, inst.setWeight (phase1Select inst.points x ω) ∂μ = inst.lpValue x := by
      rw [AxisParallelInstance.lpValue_eq]
      simpa only [AxisParallelInstance.setWeight_eq] using
        phase1_expected_cost_eq_lp inst.points inst.weight hx'.1
    rw [hph1_eq, integral_finsetSum _ fun xv _ => integrable_finsetSum _ fun i _ =>
      integrable_ite_const (hmeas_E xv i) _]
    have hph2_le : ∑ xv ∈ vertX inst.points,
        ∫ ω, (∑ i : Fin (vertLinePts inst.points xv).length,
          if heavyEvt xv i ω then
            inst.weight (vertLinePts inst.points xv)[i] * x (vertLinePts inst.points xv)[i]
          else 0) ∂μ ≤ (2 / Real.exp 1) * inst.lpValue x := by
      have hline (xv : ℝ) :
          ∫ ω, (∑ i : Fin (vertLinePts inst.points xv).length,
            if heavyEvt xv i ω then
              inst.weight (vertLinePts inst.points xv)[i] * x (vertLinePts inst.points xv)[i]
            else 0) ∂μ ≤
          (2 / Real.exp 1) * ∑ p ∈ inst.points with p.1 = xv, inst.weight p * x p := by
        rw [integral_finsetSum _ fun i _ => integrable_ite_const (hmeas_E xv i) _]
        obtain ⟨hm, hind, hsurv⟩ := vertLine_phase1_indep inst.points hx'.1 xv
        have hstep : ∑ i : Fin (vertLinePts inst.points xv).length,
            ∫ ω, (if heavyEvt xv i ω then
              inst.weight (vertLinePts inst.points xv)[i] * x (vertLinePts inst.points xv)[i]
            else 0) ∂μ ≤
            ∑ i : Fin (vertLinePts inst.points xv).length,
              (2 / Real.exp 1) *
                (inst.weight (vertLinePts inst.points xv)[i] *
                  x (vertLinePts inst.points xv)[i]) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [integral_ite_const (hmeas_E xv i)]
          have hP := (mem_vertLinePts.mp (List.getElem_mem i.isLt)).1
          have hprob : μ.real {ω | heavyEvt xv i ω} ≤ 2 / Real.exp 1 := by
            have hrb := (runMass_bounds_of_indep
              (x := fun j : Fin (vertLinePts inst.points xv).length =>
                x (vertLinePts inst.points xv)[j])
              (r := 1) zero_lt_one hm hind (fun j => by
                rw [hsurv j, one_mul]
                linarith [Real.add_one_le_exp (-x (vertLinePts inst.points xv)[j])]) i).2.2.2
            have hrb' : μ.real {ω | heavyEvt xv i ω} ≤ (1 + 1) * Real.exp (-1) := hrb
            rw [Real.exp_neg] at hrb'
            rw [div_eq_mul_inv]
            linarith
          exact mul_le_mul_of_nonneg_right hprob
            (mul_nonneg (inst.weight_nonneg _ hP) (hx'.1 _ hP).1)
        refine hstep.trans_eq ?_
        rw [← Finset.mul_sum]; congr 1
        have himg : (Finset.univ : Finset (Fin (vertLinePts inst.points xv).length)).image
            (fun i => (vertLinePts inst.points xv)[i]) =
            inst.points.filter (fun p => p.1 = xv) := by
          ext p; rw [Finset.mem_image, Finset.mem_filter]
          constructor
          · rintro ⟨i, -, rfl⟩; exact mem_vertLinePts.mp (List.getElem_mem i.isLt)
          · intro hp
            obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp (mem_vertLinePts.mpr hp)
            exact ⟨⟨i, hi⟩, Finset.mem_univ _, heq⟩
        rw [← himg]
        exact (Finset.sum_image
          (f := fun p => inst.weight p * x p)
          (g := fun i : Fin (vertLinePts inst.points xv).length => (vertLinePts inst.points xv)[i])
          fun i _ j _ hij =>
            Fin.ext ((List.Nodup.getElem_inj_iff (nodup_vertLinePts inst.points xv)).mp hij)).symm
      refine (Finset.sum_le_sum fun xv _ => hline xv).trans_eq ?_
      rw [← Finset.mul_sum, sum_vertX_fiberwise, AxisParallelInstance.lpValue_eq]
    linarith [hph2_le]
  have hlp_le : inst.setWeight (twoPhaseSelect inst x u) ≤ (1 + 2 / Real.exp 1) * inst.lpOpt := by
    rw [← hxlp]; exact hu_le.trans hE_le
  exact ⟨x, u, hx, hu_mem, twoPhaseSelect_isHittingSet inst hx u, hlp_le,
    hlp_le.trans (mul_le_mul_of_nonneg_left inst.lpOpt_le_optCost (by positivity))⟩

/-- **Appendix C Theorem — Unweighted Axis-Parallel Segments (`main.tex:1363-1367`)**:
deterministic `(1 + 1 / (e - 1))`-approximation via finite conditional expectations. -/
theorem deterministic_unweighted_axis_parallel_approx (inst : AxisParallelInstance)
    (hUnwt : ∀ p ∈ inst.points, inst.weight p = 1) :
    ∃ (x : (ℝ × ℝ) → ℝ) (u : horY inst.points → ℝ),
      inst.IsLPFeasible x ∧
      (∀ y : horY inst.points, u y ∈ lineBreakpoints (horLineX inst.points x y.1)) ∧
      inst.IsHittingSet (twoPhaseSelect inst x u) ∧
      inst.setWeight (twoPhaseSelect inst x u) ≤ (1 + 1 / (Real.exp 1 - 1)) * inst.lpOpt ∧
      inst.setWeight (twoPhaseSelect inst x u) ≤ (1 + 1 / (Real.exp 1 - 1)) * inst.optCost := by
  classical
  obtain ⟨x, hx, hxlp⟩ := inst.exists_lpOpt
  have hx' := (AxisParallelInstance.isLPFeasible_iff inst x).mp hx
  let B : horY inst.points → Finset ℝ := fun y => lineBreakpoints (horLineX inst.points x y.1)
  let C : (horY inst.points → ℝ) → ℝ := fun ω => inst.setWeight (twoPhaseSelect inst x ω)
  have hconst : ∀ ω₁ ω₂ : horY inst.points → ℝ,
      (∀ y, ∀ b ∈ B y, b ≤ Int.fract (ω₁ y) ↔ b ≤ Int.fract (ω₂ y)) → C ω₁ = C ω₂ := by
    intro ω₁ ω₂ h
    have hp1 := phase1Select_const_on_breakpoints inst.points hx'.1 h
    simp only [C, twoPhaseSelect_eq, hp1]
  obtain ⟨u, hu_mem, hu_le⟩ := derandomize_product_cost B
    (fun y => zero_mem_lineBreakpoints _) (fun y _ hb => mem_lineBreakpoints_Ico _ hb) C hconst
  let μ := piUnitUniform (horY inst.points)
  have hmeas_alg : Measurable C := by
    have heq : C = fun ω => inst.setWeight (phase1Select inst.points x ω ∪
        phase2Select inst (phase1Select inst.points x ω)) := by
      funext ω; simp only [C, twoPhaseSelect_eq]
    rw [heq]
    exact measurable_comp_phase1Select inst.points x
      (fun Q₁ => inst.setWeight (Q₁ ∪ phase2Select inst Q₁))
  have hint_alg : Integrable C μ :=
    Integrable.of_bound hmeas_alg.aestronglyMeasurable (inst.setWeight inst.points)
      (Filter.Eventually.of_forall fun ω => by
        have hsub := ((AxisParallelInstance.isHittingSet_iff _ _).mp
          (twoPhaseSelect_isHittingSet inst hx ω)).1
        rw [Real.norm_of_nonneg (inst.setWeight_nonneg hsub)]
        exact inst.setWeight_mono hsub (Finset.Subset.refl _))
  have hint_ph1 : Integrable (fun ω => inst.setWeight (phase1Select inst.points x ω)) μ :=
    Integrable.of_bound
      (measurable_comp_phase1Select inst.points x inst.setWeight).aestronglyMeasurable
      (inst.setWeight inst.points)
      (Filter.Eventually.of_forall fun ω => by
        have hsub := phase1Select_subset inst.points x ω
        rw [Real.norm_of_nonneg (inst.setWeight_nonneg hsub)]
        exact inst.setWeight_mono hsub (Finset.Subset.refl _))
  have hint_line (xv : ℝ) : Integrable
      (fun ω => vertLinePhase2Cost inst (phase1Select inst.points x ω) xv) μ := by
    have hml := measurable_comp_phase1Select inst.points x fun Q₁ => vertLinePhase2Cost inst Q₁ xv
    refine Integrable.of_bound hml.aestronglyMeasurable ((vertLinePts inst.points xv).length : ℝ)
      (Filter.Eventually.of_forall fun ω => ?_)
    have hnn : 0 ≤ vertLinePhase2Cost inst (phase1Select inst.points x ω) xv := by
      obtain ⟨Q, _, hQ⟩ := exists_opt1D
        (residualVertIntervals inst (phase1Select inst.points x ω) xv)
        (fun i => inst.weight (vertLinePts inst.points xv)[i])
        (fun i => inst.weight_nonneg _ (mem_vertLinePts.mp (List.getElem_mem i.isLt)).1)
        (residualVertIntervals_valid inst _ xv)
      rw [vertLinePhase2Cost_eq, ← hQ]
      exact Finset.sum_nonneg fun i _ =>
        inst.weight_nonneg _ (mem_vertLinePts.mp (List.getElem_mem i.isLt)).1
    have hle_len : vertLinePhase2Cost inst (phase1Select inst.points x ω) xv ≤
        ((vertLinePts inst.points xv).length : ℝ) := by
      have hhit : Is1DHittingSet (residualVertIntervals inst (phase1Select inst.points x ω) xv)
          Finset.univ := by
        rw [is1DHittingSet_iff]
        intro iv hiv; exact ⟨iv.1, Finset.mem_univ _, le_rfl,
          residualVertIntervals_valid inst _ xv iv hiv⟩
      have hle := opt1D_le_of_is1DHittingSet
        (fun i => inst.weight_nonneg _ (mem_vertLinePts.mp (List.getElem_mem i.isLt)).1) hhit
      have h1 : ∑ i : Fin (vertLinePts inst.points xv).length,
          inst.weight (vertLinePts inst.points xv)[i] =
          ((vertLinePts inst.points xv).length : ℝ) := by
        have hc : ∑ i : Fin (vertLinePts inst.points xv).length,
            inst.weight (vertLinePts inst.points xv)[i] =
            ∑ _i : Fin (vertLinePts inst.points xv).length, (1 : ℝ) :=
          Finset.sum_congr rfl fun i _ => hUnwt _ (mem_vertLinePts.mp (List.getElem_mem i.isLt)).1
        rw [hc]; simp
      rw [vertLinePhase2Cost_eq]; exact hle.trans_eq h1
    rwa [Real.norm_of_nonneg hnn]
  have hint_ph2 : Integrable (fun ω => ∑ xv ∈ vertX inst.points,
      vertLinePhase2Cost inst (phase1Select inst.points x ω) xv) μ :=
    integrable_finsetSum _ fun xv _ => hint_line xv
  have hle_U : ∀ ω, C ω ≤ inst.setWeight (phase1Select inst.points x ω) +
      ∑ xv ∈ vertX inst.points, vertLinePhase2Cost inst (phase1Select inst.points x ω) xv :=
    fun ω => by
      dsimp only [C]; rw [twoPhaseSelect_eq]
      exact (inst.setWeight_union_le (phase1Select_subset inst.points x ω)).trans
        (add_le_add le_rfl (setWeight_phase2Select_le inst _))
  have hE_le : ∫ ω, C ω ∂μ ≤ (1 + 1 / (Real.exp 1 - 1)) * inst.lpValue x := by
    refine (integral_mono hint_alg (hint_ph1.add hint_ph2) hle_U).trans ?_
    change ∫ ω, (inst.setWeight (phase1Select inst.points x ω) +
      ∑ xv ∈ vertX inst.points, vertLinePhase2Cost inst (phase1Select inst.points x ω) xv) ∂μ ≤ _
    rw [integral_add hint_ph1 hint_ph2, integral_finsetSum _ fun xv _ => hint_line xv]
    have hph1_eq : ∫ ω, inst.setWeight (phase1Select inst.points x ω) ∂μ = inst.lpValue x := by
      rw [AxisParallelInstance.lpValue_eq]
      simpa only [AxisParallelInstance.setWeight_eq] using
        phase1_expected_cost_eq_lp inst.points inst.weight hx'.1
    have hph2_le : ∑ xv ∈ vertX inst.points,
        ∫ ω, vertLinePhase2Cost inst (phase1Select inst.points x ω) xv ∂μ ≤
        (1 / (Real.exp 1 - 1)) * inst.lpValue x := by
      calc ∑ xv ∈ vertX inst.points,
            ∫ ω, vertLinePhase2Cost inst (phase1Select inst.points x ω) xv ∂μ
          ≤ ∑ xv ∈ vertX inst.points,
              (1 / (Real.exp 1 - 1)) * ∑ p ∈ inst.points with p.1 = xv, x p :=
            Finset.sum_le_sum fun xv _ =>
              unweighted_line_phase2_expected_cost_le inst hUnwt hx xv
        _ = (1 / (Real.exp 1 - 1)) * ∑ p ∈ inst.points, x p := by
            rw [← Finset.mul_sum, sum_vertX_fiberwise]
        _ = (1 / (Real.exp 1 - 1)) * inst.lpValue x := by
            congr 1; rw [AxisParallelInstance.lpValue_eq]
            exact Finset.sum_congr rfl fun p hp => by rw [hUnwt p hp, one_mul]
    linarith [hph1_eq, hph2_le]
  have hratio_nn : (0 : ℝ) ≤ 1 + 1 / (Real.exp 1 - 1) := by
    have : (0 : ℝ) < Real.exp 1 - 1 := by linarith [Real.add_one_lt_exp (one_ne_zero)]
    positivity
  have hlp_le : inst.setWeight (twoPhaseSelect inst x u) ≤
      (1 + 1 / (Real.exp 1 - 1)) * inst.lpOpt := by
    rw [← hxlp]; exact hu_le.trans hE_le
  exact ⟨x, u, hx, hu_mem, twoPhaseSelect_isHittingSet inst hx u, hlp_le,
    hlp_le.trans (mul_le_mul_of_nonneg_left inst.lpOpt_le_optCost hratio_nn)⟩

/-- **Appendix C Theorem — `d`-Orientation Weighted Segments (`main.tex:1369-1372`)**:
the same conditional-expectation procedure fixes the primary-orientation line shifts one at a time
to deterministically achieve the `ln d + ln ln d + 7` approximation ratio. -/
theorem deterministic_d_orient_weighted_approx (inst : DOrientInstance) :
    ∃ (k : ℕ) (hkd : k ≤ inst.d) (x : (ℝ × ℝ) → ℝ) (u : PrimaryIdx inst k hkd → ℝ),
      1 ≤ k ∧ inst.IsLPFeasible x ∧
      (∀ z : PrimaryIdx inst k hkd,
        u z ∈ lineBreakpoints
          (dirLineX (inst.dirs ⟨z.1.val, lt_of_lt_of_le z.1.isLt hkd⟩) inst.points x z.2.1)) ∧
      inst.IsHittingSet (dOrientSelect inst k hkd x u) ∧
      inst.setWeight (dOrientSelect inst k hkd x u) ≤
        (Real.log (inst.d : ℝ) + Real.log (Real.log (inst.d : ℝ)) + 7) * inst.lpOpt ∧
      inst.setWeight (dOrientSelect inst k hkd x u) ≤
        (Real.log (inst.d : ℝ) + Real.log (Real.log (inst.d : ℝ)) + 7) * inst.optCost := by
  classical
  obtain ⟨x, hx, hxlp⟩ := inst.exists_lpOpt
  have hx' := (DOrientInstance.isLPFeasible_iff inst x).mp hx
  let k : ℕ := min inst.d ⌈Real.log (inst.d : ℝ) + Real.log (Real.log (inst.d : ℝ))⌉₊
  obtain ⟨hk1, hkd, hparam⟩ := d_orient_param_bound inst.hd
  let B : PrimaryIdx inst k hkd → Finset ℝ := fun z =>
    lineBreakpoints
      (dirLineX (inst.dirs ⟨z.1.val, lt_of_lt_of_le z.1.isLt hkd⟩) inst.points x z.2.1)
  let C : (PrimaryIdx inst k hkd → ℝ) → ℝ := fun ω => inst.setWeight (dOrientSelect inst k hkd x ω)
  have hconst : ∀ ω₁ ω₂ : PrimaryIdx inst k hkd → ℝ,
      (∀ z, ∀ b ∈ B z, b ≤ Int.fract (ω₁ z) ↔ b ≤ Int.fract (ω₂ z)) → C ω₁ = C ω₂ := by
    intro ω₁ ω₂ h
    have hp1 : primarySelect inst k hkd x ω₁ = primarySelect inst k hkd x ω₂ := by
      ext p
      by_cases hp : p ∈ inst.points
      · rw [mem_primarySelect_iff, mem_primarySelect_iff]
        refine exists_congr fun t => ?_
        let dt := inst.dirs ⟨t.val, lt_of_lt_of_le t.isLt hkd⟩
        rw [mem_dirRoundSelect_iff dt inst.points x _ hp,
          mem_dirRoundSelect_iff dt inst.points x _ hp]
        let z : PrimaryIdx inst k hkd := ⟨t, ⟨dt.perp p, mem_dirOffsets_of_mem hp⟩⟩
        have hsel := lineSelect_eq_of_same_breakpoint_side
          (fun i => by
            rw [dirLineX_apply]
            exact (hx'.1 _ (mem_dirLinePts.mp (List.getElem_mem i.isLt)).1).2) (h z)
        rw [hsel]
      · exact iff_of_false (fun h1 => hp (primarySelect_subset inst k hkd x ω₁ h1))
          (fun h2 => hp (primarySelect_subset inst k hkd x ω₂ h2))
    simp only [C, dOrientSelect_congr inst k hkd x hp1]
  obtain ⟨u, hu_mem, hu_le⟩ := derandomize_product_cost B
    (fun z => zero_mem_lineBreakpoints _) (fun z _ hb => mem_lineBreakpoints_Ico _ hb) C hconst
  obtain ⟨hvalid, -, hmaster⟩ := d_orient_master_approx_of_lp inst hk1 hkd hx
  have hlp_nn : 0 ≤ inst.lpValue x := by
    rw [DOrientInstance.lpValue_eq]
    exact Finset.sum_nonneg fun p hp => mul_nonneg (inst.weight_nonneg p hp) (hx'.1 p hp).1
  have hbound : inst.setWeight (dOrientSelect inst k hkd x u) ≤
      (Real.log (inst.d : ℝ) + Real.log (Real.log (inst.d : ℝ)) + 7) * inst.lpValue x :=
    (hu_le.trans hmaster).trans (mul_le_mul_of_nonneg_right hparam hlp_nn)
  have hratio_nn : (0 : ℝ) ≤ Real.log (inst.d : ℝ) + Real.log (Real.log (inst.d : ℝ)) + 7 :=
    le_trans (by positivity) hparam
  rw [hxlp] at hbound
  exact ⟨k, hkd, x, u, hk1, hx, hu_mem, hvalid u, hbound,
    hbound.trans (mul_le_mul_of_nonneg_left inst.lpOpt_le_optCost hratio_nn)⟩

end Papers.arxiv_2605_14499

