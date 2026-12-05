module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peyman Afshani, Rezaul Chowdhury, Inge Li
   Gørtz, Mayank Goswami, Francesco Silvestri, Mariafiore Tognon, "How many users have been here
   for a long time? Efficient solutions for counting long aggregated visits", arXiv:2601.09489,
   https://arxiv.org/abs/2601.09489. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_09489.ColoredStaircase
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Scale Uniform Strips for 2D Colored Dominance Counting

This module provides the multi-scale uniform-strip decomposition, strict `y`-cap and left-frontier
color compression, multi-scale query loop (`multiScaleLoop`), and global space/probe bounds used
by `Papers.arxiv_2601_09489.ColoredDominance` to construct an optimal `StaticCellProbeScheme`
for 2D Colored Dominance Counting (Section 4.4.2, `main.tex:903-920`).

## Main definitions
- `scaleT`, `topLevel`, `levelStrips`: doubly exponential scale thresholds `t_j = w ^ (2 ^ j)` and
  uniform strips of width `t_j ^ 2`.
- `stripYCap`, `stripLeftColors`: strict `y`-cap where prefix color count exceeds `t_j` and the
  left-frontier colors strictly below that cap.
- `levelHdrSz`, `totalHdrEnd`, `levelHdrOff`, `multiScaleLoop`: deterministic header layout and
  read-only multi-scale query tree descending across levels `j = 0, ..., topLevel N w`.

## Main results
- `strip_compression_exact`: exact equivalence between global `coloredDomRankCount` and the
  compressed `(m_L + d')`-point strip instance for queries below `stripYCap`.
- `multiScaleLoop_step_stop`, `multiScaleLoop_step_advance`: one-step evaluation and probe-count
  equations for `multiScaleLoop`.
- `multiScale_space_le`: global `O(N + U + 1)`-word space bound across all levels and strips.

All proofs use standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2601_09489

open Finset Cslib.CellProbe
open scoped BigOperators

/-! ### 1. Multi-Scale Uniform Strip Parameters & Arithmetic Bounds (`w ≥ 12`) -/

/-- Scale threshold `t_j = w ^ (2 ^ j)` at level `j`. -/
@[expose] def scaleT (w j : ℕ) : ℕ :=
  w ^ (2 ^ j)

/-- Evaluation formula for `scaleT`. -/
theorem scaleT_eq (w j : ℕ) : scaleT w j = w ^ (2 ^ j) := by rfl

/-- Top level index `L` for `N` points and word size `w`: smallest `j ≤ Nat.log 2 w` with
`N ≤ w ^ (2 ^ j)`. -/
def topLevel (N w : ℕ) : ℕ :=
  (Finset.range (Nat.log 2 w + 1)).filter (fun j => N ≤ scaleT w j)
    |>.min |>.getD (Nat.log 2 w)

/-- Number of uniform strips of width `t_j ^ 2` partitioning `[0, N)` at level `j`. -/
@[expose] def levelStrips (N w j : ℕ) : ℕ :=
  (N + scaleT w j ^ 2 - 1) / scaleT w j ^ 2

private theorem pow_log_gt_self_mul (w : ℕ) : w ≤ 2 * 2 ^ Nat.log 2 w := by
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) w
  rw [pow_succ'] at h
  omega

private theorem scaleT_top_ge {N w : ℕ} (hw : 12 ≤ w) (hN : N < 2 ^ w) :
    N ≤ scaleT w (Nat.log 2 w) := by
  unfold scaleT
  have h8 : 8 ≤ w := by omega
  have h1 : 2 ^ (3 * 2 ^ Nat.log 2 w) = 8 ^ (2 ^ Nat.log 2 w) := by
    rw [pow_mul]; norm_num
  have h2 : w ≤ 3 * 2 ^ Nat.log 2 w := by
    have := pow_log_gt_self_mul w; omega
  calc N ≤ 2 ^ w := hN.le
    _ ≤ 2 ^ (3 * 2 ^ Nat.log 2 w) := Nat.pow_le_pow_right (by decide) h2
    _ = 8 ^ (2 ^ Nat.log 2 w) := h1
    _ ≤ w ^ (2 ^ Nat.log 2 w) := Nat.pow_le_pow_left h8 _

/-- Specification of `topLevel N w`: it lies in `[0, Nat.log 2 w]`, satisfies `N ≤ scaleT w L`,
and is minimal with this property. -/
theorem topLevel_spec {N w : ℕ} (hw : 12 ≤ w) (hN : N < 2 ^ w) :
    topLevel N w ≤ Nat.log 2 w ∧
    N ≤ scaleT w (topLevel N w) ∧
    ∀ j < topLevel N w, scaleT w j < N := by
  unfold topLevel
  set S := (Finset.range (Nat.log 2 w + 1)).filter (fun j => N ≤ scaleT w j)
  have hmem : Nat.log 2 w ∈ S :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_self _), scaleT_top_ge hw hN⟩
  have hne : S.Nonempty := ⟨Nat.log 2 w, hmem⟩
  obtain ⟨m, hm⟩ := Finset.min_of_nonempty hne
  have hm_mem : m ∈ S := Finset.mem_of_min hm
  rw [hm]
  dsimp only [Option.getD]
  refine ⟨by have := mem_range.mp (mem_filter.mp hm_mem).1; omega,
    (mem_filter.mp hm_mem).2, fun j hj => ?_⟩
  by_contra hnot
  have hj_mem : j ∈ S := mem_filter.mpr ⟨mem_range.mpr (by
    have := mem_range.mp (mem_filter.mp hm_mem).1; omega), not_lt.mp hnot⟩
  have hle : m ≤ j := Finset.min_le_of_eq hj_mem hm
  omega

/-- The top level index never exceeds `N`. -/
theorem topLevel_le_N {N w : ℕ} (hw : 12 ≤ w) (hN : N < 2 ^ w) :
    topLevel N w ≤ N := by
  by_cases h0 : topLevel N w = 0
  · omega
  · have hlt := (topLevel_spec hw hN).2.2 (topLevel N w - 1) (by omega)
    have hpow : topLevel N w ≤ 2 ^ (topLevel N w - 1) := by
      have hind : ∀ k : ℕ, k + 1 ≤ 2 ^ k := by
        intro k
        induction k with
        | zero => decide
        | succ k ih => rw [pow_succ']; omega
      have := hind (topLevel N w - 1)
      omega
    have hsc : 2 ^ (topLevel N w - 1) ≤ scaleT w (topLevel N w - 1) := by
      unfold scaleT
      have h1 : 2 ^ (topLevel N w - 1) ≤ 2 ^ (2 ^ (topLevel N w - 1)) :=
        Nat.le_of_lt Nat.lt_two_pow_self
      exact h1.trans (Nat.pow_le_pow_left (by omega) _)
    omega

private theorem scaleT_ge_two_pow {w j : ℕ} (hw : 12 ≤ w) :
    2 ^ (j + 1) ≤ scaleT w j := by
  unfold scaleT
  have h1 : j + 1 ≤ 2 ^ j := by
    induction j with
    | zero => decide
    | succ j ih => rw [pow_succ']; omega
  calc 2 ^ (j + 1) ≤ 2 ^ (2 ^ j) := Nat.pow_le_pow_right (by decide) h1
    _ ≤ w ^ (2 ^ j) := Nat.pow_le_pow_left (by omega) _

private theorem sum_div_two_pow_le (M k : ℕ) :
    (∑ j ∈ Finset.range k, M / 2 ^ (j + 1)) ≤ M := by
  induction k generalizing M with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.zero_add, pow_one]
    have hrew : ∀ j : ℕ, M / 2 ^ (j + 1 + 1) = (M / 2) / 2 ^ (j + 1) := fun j => by
      rw [pow_succ', Nat.div_div_eq_div_mul]
    simp_rw [hrew]
    have hrec := ih (M / 2)
    omega

private theorem sum_pow_two_lt (k : ℕ) : (∑ j ∈ Finset.range k, 2 ^ j) < 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ']
    omega

private theorem log_scaleT_pred_mul_le {N w : ℕ} (hw : 12 ≤ w) (hN : N < 2 ^ w)
    (hL : 0 < topLevel N w) :
    2 ^ (topLevel N w - 1) * Nat.log 2 w < w := by
  have hlt := (topLevel_spec hw hN).2.2 (topLevel N w - 1) (by omega)
  have h1 : 2 ^ (Nat.log 2 w) ≤ w := Nat.pow_log_le_self 2 (by omega)
  have h2 : 2 ^ (2 ^ (topLevel N w - 1) * Nat.log 2 w) < 2 ^ w := by
    calc 2 ^ (2 ^ (topLevel N w - 1) * Nat.log 2 w)
        = (2 ^ (Nat.log 2 w)) ^ (2 ^ (topLevel N w - 1)) := by rw [← pow_mul, mul_comm]
      _ ≤ w ^ (2 ^ (topLevel N w - 1)) := Nat.pow_le_pow_left h1 _
      _ = scaleT w (topLevel N w - 1) := rfl
      _ < N := hlt
      _ < 2 ^ w := hN
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2

private theorem log_scaleT_pred_le_logN {N w : ℕ} (hw : 12 ≤ w) (hN : N < 2 ^ w)
    (hL : 0 < topLevel N w) :
    2 ^ (topLevel N w - 1) * Nat.log 2 w ≤ Nat.log 2 N := by
  have hlt := (topLevel_spec hw hN).2.2 (topLevel N w - 1) (by omega)
  have h1 : 2 ^ (Nat.log 2 w) ≤ w := Nat.pow_log_le_self 2 (by omega)
  have h2 : 2 ^ (2 ^ (topLevel N w - 1) * Nat.log 2 w) ≤ N := by
    calc 2 ^ (2 ^ (topLevel N w - 1) * Nat.log 2 w)
        = (2 ^ (Nat.log 2 w)) ^ (2 ^ (topLevel N w - 1)) := by rw [← pow_mul, mul_comm]
      _ ≤ w ^ (2 ^ (topLevel N w - 1)) := Nat.pow_le_pow_left h1 _
      _ ≤ N := hlt.le
  have hlog := Nat.log_mono_right (b := 2) h2
  rwa [Nat.log_pow (by decide : 1 < 2)] at hlog

/-- For `N > 0` and `w ≥ 12`, every level has at least one uniform strip. -/
theorem levelStrips_pos {N w j : ℕ} (hN : 0 < N) (hw : 12 ≤ w) :
    0 < levelStrips N w j := by
  unfold levelStrips
  have hpos : 0 < scaleT w j ^ 2 := Nat.pow_pos (Nat.pow_pos (by omega))
  exact (Nat.le_div_iff_mul_le hpos).mpr (by omega)

/-- Upper bound `levelStrips N w j - 1 ≤ N / scaleT w j ^ 2`. -/
theorem levelStrips_sub_one_le {N w j : ℕ} (hw : 12 ≤ w) :
    levelStrips N w j - 1 ≤ N / scaleT w j ^ 2 := by
  set M := scaleT w j ^ 2
  change (N + M - 1) / M - 1 ≤ N / M
  have hpos : 0 < M := Nat.pow_pos (Nat.pow_pos (by omega))
  have hdm := Nat.div_add_mod N M
  have hml := Nat.mod_lt N hpos
  have hlt : N + M - 1 < M * (N / M + 2) := by rw [Nat.mul_add]; omega
  have hdiv : (N + M - 1) / M < N / M + 2 := Nat.div_lt_of_lt_mul hlt
  exact Nat.sub_le_iff_le_add.mpr (Nat.lt_succ_iff.mp hdiv)

/-- The uniform strips at level `j` cover `[0, N)`. -/
theorem levelStrips_mul_ge {N w j : ℕ} (hw : 12 ≤ w) :
    N ≤ levelStrips N w j * scaleT w j ^ 2 := by
  set W := scaleT w j ^ 2
  have hWpos : 0 < W := Nat.pow_pos (Nat.pow_pos (by omega))
  have hdm := Nat.div_add_mod (N + W - 1) W
  have hml := Nat.mod_lt (N + W - 1) hWpos
  have hcomm : W * levelStrips N w j = levelStrips N w j * W := Nat.mul_comm _ _
  have hKdef : levelStrips N w j = (N + W - 1) / W := rfl
  rw [← hKdef] at hdm
  omega

private theorem levelStrips_top_eq_one {N w : ℕ} (hNpos : 0 < N) (hw : 12 ≤ w) (hN : N < 2 ^ w) :
    levelStrips N w (topLevel N w) = 1 := by
  unfold levelStrips
  have hle : N ≤ scaleT w (topLevel N w) := (topLevel_spec hw hN).2.1
  have hsq : scaleT w (topLevel N w) ≤ scaleT w (topLevel N w) ^ 2 :=
    Nat.le_self_pow (by decide) _
  have hpos : 0 < scaleT w (topLevel N w) ^ 2 := Nat.pow_pos (Nat.pow_pos (by omega))
  have h1 : 1 ≤ (N + scaleT w (topLevel N w) ^ 2 - 1) / scaleT w (topLevel N w) ^ 2 :=
    (Nat.le_div_iff_mul_le hpos).mpr (by omega)
  have h2 : (N + scaleT w (topLevel N w) ^ 2 - 1) / scaleT w (topLevel N w) ^ 2 < 2 :=
    Nat.div_lt_of_lt_mul (by omega)
  omega

/-! ### 2. Strict `y`-Cap & Left-Frontier Strip Compression -/

/-- Strict `y`-cap at `x`-rank `s` for threshold `t`: smallest `y ∈ univ.image ys` where
`coloredDomRankCount ys cs s y > t`, or fallback `U` if no such `y` exists. -/
noncomputable def stripYCap {N n : ℕ} (ys : Fin N → ℕ) (cs : Fin N → Fin n)
    (U t s : ℕ) : ℕ := by
  classical
  exact
    let badY := (univ.image ys).filter fun y => t < coloredDomRankCount ys cs s y
    if h : badY.Nonempty then badY.min' h else U

/-- Every `stripYCap` lies at or below the coordinate bound `U`. -/
theorem stripYCap_le_U {N n : ℕ} (ys : Fin N → ℕ) (cs : Fin N → Fin n)
    {U t s : ℕ} (hy : ∀ i, ys i < U) :
    stripYCap ys cs U t s ≤ U := by
  classical
  unfold stripYCap
  dsimp only
  split_ifs with h
  · have hm := mem_filter.mp (min'_mem _ h)
    obtain ⟨i, _, hi⟩ := mem_image.mp hm.1
    rw [← hi]
    exact (hy i).le
  · exact le_rfl

/-- Below `stripYCap`, the prefix `x`-rank `s` dominates at most `t` colors. -/
theorem stripYCap_below {N n : ℕ} (ys : Fin N → ℕ) (cs : Fin N → Fin n)
    {U t s qy : ℕ} (h : qy < stripYCap ys cs U t s) :
    coloredDomRankCount ys cs s qy ≤ t := by
  classical
  let S_le := (univ.image ys).filter (· ≤ qy)
  by_cases hne : S_le.Nonempty
  · let yStar := S_le.max' hne
    have hyStar_mem : yStar ∈ S_le := max'_mem S_le hne
    have hyStar_im : yStar ∈ univ.image ys := (mem_filter.mp hyStar_mem).1
    have hyStar_le : yStar ≤ qy := (mem_filter.mp hyStar_mem).2
    have hle_t : coloredDomRankCount ys cs s yStar ≤ t := by
      by_contra hgt
      have hbad : yStar ∈ (univ.image ys).filter fun y => t < coloredDomRankCount ys cs s y :=
        mem_filter.mpr ⟨hyStar_im, not_le.mp hgt⟩
      have hbad_ne : ((univ.image ys).filter fun y => t < coloredDomRankCount ys cs s y).Nonempty :=
        ⟨yStar, hbad⟩
      have hmin_le : stripYCap ys cs U t s ≤ yStar := by
        unfold stripYCap
        dsimp only
        simp only [hbad_ne, ↓reduceDIte]
        exact min'_le _ yStar hbad
      omega
    have heq : coloredDomRankCount ys cs s qy = coloredDomRankCount ys cs s yStar := by
      refine coloredDomRankCount_eq_of_iff ys cs s qy ys cs s yStar fun c => ?_
      constructor <;> rintro ⟨i, hi, hyi, hci⟩
      · exact ⟨i, hi, le_max' S_le (ys i)
          (mem_filter.mpr ⟨mem_image.mpr ⟨i, mem_univ i, rfl⟩, hyi⟩), hci⟩
      · exact ⟨i, hi, hyi.trans hyStar_le, hci⟩
    omega
  · have hzero : coloredDomRankCount ys cs s qy = 0 := by
      refine coloredDomRankCount_eq_zero_of_all_gt ys cs fun i => ?_
      by_contra hle
      exact hne ⟨ys i, mem_filter.mpr ⟨mem_image.mpr ⟨i, mem_univ i, rfl⟩, not_lt.mp hle⟩⟩
    omega

/-- At or above `stripYCap` (with `qy < U` and `s ≤ rx`), the dominated color count strictly
exceeds `t`. -/
theorem stripYCap_above {N n : ℕ} (ys : Fin N → ℕ) (cs : Fin N → Fin n)
    {U t s rx qy : ℕ} (hqy : qy < U) (hge : stripYCap ys cs U t s ≤ qy) (hrx : s ≤ rx) :
    t < coloredDomRankCount ys cs rx qy := by
  classical
  unfold stripYCap at hge
  dsimp only at hge
  split_ifs at hge with hbad
  · have hm := (mem_filter.mp (min'_mem _ hbad)).2
    exact lt_of_lt_of_le hm (coloredDomRankCount_mono ys cs hrx hge)
  · omega

/-- At the top level (`N ≤ t`), `stripYCap` equals `U`. -/
theorem stripYCap_eq_U_of_ge {N n : ℕ} (ys : Fin N → ℕ) (cs : Fin N → Fin n)
    {U t s : ℕ} (hN : N ≤ t) :
    stripYCap ys cs U t s = U := by
  classical
  unfold stripYCap
  dsimp only
  split_ifs with hbad
  · exfalso
    let yMin := ((univ.image ys).filter fun y => t < coloredDomRankCount ys cs s y).min' hbad
    have hm : t < coloredDomRankCount ys cs s yMin := (mem_filter.mp (min'_mem _ hbad)).2
    have hle : coloredDomRankCount ys cs s yMin ≤ N := coloredDomRankCount_le_points ys cs s yMin
    omega
  · rfl

/-- Left-frontier colors for strip starting at `s` with cap `yCap`: distinct colors appearing at
some `i < s` with `ys i < yCap`. -/
noncomputable def stripLeftColors {N n : ℕ} (ys : Fin N → ℕ) (cs : Fin N → Fin n)
    (U t s : ℕ) : Finset (Fin n) := by
  classical
  exact univ.filter fun c : Fin n =>
    ∃ i : Fin N, i.val < s ∧ ys i < stripYCap ys cs U t s ∧ cs i = c

/-- At most `t` colors appear in the left frontier strictly below `stripYCap`. -/
theorem card_stripLeftColors_le_t {N n : ℕ} (ys : Fin N → ℕ) (cs : Fin N → Fin n)
    (U t s : ℕ) : (stripLeftColors ys cs U t s).card ≤ t := by
  classical
  by_cases h0 : stripYCap ys cs U t s = 0
  · have hemp : stripLeftColors ys cs U t s = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro c hc
      rcases (mem_filter.mp hc).2 with ⟨_, _, hy, _⟩
      omega
    rw [hemp, card_empty]; exact Nat.zero_le t
  · have hle := stripYCap_below ys cs (U := U) (t := t) (s := s)
      (qy := stripYCap ys cs U t s - 1) (by omega)
    have heq : (stripLeftColors ys cs U t s).card =
        coloredDomRankCount ys cs s (stripYCap ys cs U t s - 1) := by
      unfold stripLeftColors
      refine coloredDomRankCount_eq_card_filter ys cs s (stripYCap ys cs U t s - 1) _ fun c => ?_
      constructor <;> rintro ⟨i, hi, hy, hc⟩ <;> exact ⟨i, hi, by omega, hc⟩
    omega

/-- The leftmost strip (`s = 0`) has an empty left frontier. -/
theorem card_stripLeftColors_zero {N n : ℕ} (ys : Fin N → ℕ) (cs : Fin N → Fin n)
    (U t : ℕ) : (stripLeftColors ys cs U t 0).card = 0 := by
  classical
  rw [card_eq_zero, eq_empty_iff_forall_notMem]
  intro c hc
  rcases (mem_filter.mp hc).2 with ⟨i, hi, _⟩
  omega

/-- The left frontier at `x`-rank `s` has at most `s` colors. -/
theorem card_stripLeftColors_le_s {N n : ℕ} (ys : Fin N → ℕ) (cs : Fin N → Fin n)
    (U t s : ℕ) : (stripLeftColors ys cs U t s).card ≤ s := by
  classical
  have hsub : stripLeftColors ys cs U t s ⊆
      (univ.filter fun i : Fin N => i.val < s).image cs := by
    intro c hc
    rcases (mem_filter.mp hc).2 with ⟨i, hi, _, rfl⟩
    exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, hi⟩, rfl⟩
  have h1 := (card_le_card hsub).trans card_image_le
  have h2 : (univ.filter fun i : Fin N => i.val < s).card ≤ s := by
    have hmap : (univ.filter fun i : Fin N => i.val < s).card =
        ((univ.filter fun i : Fin N => i.val < s).image Fin.val).card :=
      (Finset.card_image_of_injective _ Fin.val_injective).symm
    rw [hmap]
    exact (card_le_card (fun x hx => by
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      exact mem_range.mpr (mem_filter.mp hi).2)).trans_eq (card_range s)
  exact h1.trans h2

/-- Compressed strip data (`m_L` left-frontier minimum-`y` points followed by `d'` strip points)
with exact equivalence to global `coloredDomRankCount` for all `rx ∈ [s, s + d']` and `qy < yCap`.
-/
theorem strip_compression_exact {N n : ℕ} (ys : Fin N → ℕ) (cs : Fin N → Fin n)
    {U t s d' : ℕ} (hsd : s + d' ≤ N) :
    let m_L := (stripLeftColors ys cs U t s).card
    ∃ (leftYs : Fin m_L → ℕ) (stripYs : Fin (m_L + d') → ℕ) (stripCs : Fin (m_L + d') → Fin n),
      (∀ p : Fin m_L, leftYs p < stripYCap ys cs U t s) ∧
      (∀ p : Fin (m_L + d'), stripYs p =
        if h : p.val < m_L then leftYs ⟨p.val, h⟩
        else ys ⟨s + (p.val - m_L), by omega⟩) ∧
      (∀ rx qy, s ≤ rx → rx ≤ s + d' → qy < stripYCap ys cs U t s →
        coloredDomRankCount stripYs stripCs (m_L + (rx - s)) qy =
          coloredDomRankCount ys cs rx qy) := by
  classical
  intro m_L
  let Lset := stripLeftColors ys cs U t s
  let Llist := Lset.toList
  have hlen : Llist.length = m_L := Finset.length_toList Lset
  let leftC : Fin m_L → Fin n := fun p => Llist[p.val]'(by omega)
  have hleftC_mem : ∀ p : Fin m_L, leftC p ∈ Lset := fun p =>
    Finset.mem_toList.mp (List.getElem_mem _)
  have hleftC_surj : ∀ c ∈ Lset, ∃ p : Fin m_L, leftC p = c := fun c hc => by
    obtain ⟨j, hj, hget⟩ := List.getElem_of_mem (Finset.mem_toList.mpr hc)
    exact ⟨⟨j, hlen ▸ hj⟩, hget⟩
  let candY (c : Fin n) : Finset ℕ :=
    (univ.filter fun i : Fin N => i.val < s ∧ ys i < stripYCap ys cs U t s ∧ cs i = c).image ys
  have hcand_ne : ∀ p : Fin m_L, (candY (leftC p)).Nonempty := fun p => by
    rcases (mem_filter.mp (hleftC_mem p)).2 with ⟨i, hi, hy, hc⟩
    exact ⟨ys i, mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, hi, hy, hc⟩, rfl⟩⟩
  let leftYs : Fin m_L → ℕ := fun p => (candY (leftC p)).min' (hcand_ne p)
  have hleftY_lt : ∀ p : Fin m_L, leftYs p < stripYCap ys cs U t s := fun p => by
    obtain ⟨i, hi, hyi⟩ := mem_image.mp (min'_mem _ (hcand_ne p))
    dsimp only [leftYs]
    rw [← hyi]
    exact (mem_filter.mp hi).2.2.1
  let stripYs : Fin (m_L + d') → ℕ := fun p =>
    if h : p.val < m_L then leftYs ⟨p.val, h⟩ else ys ⟨s + (p.val - m_L), by omega⟩
  let stripCs : Fin (m_L + d') → Fin n := fun p =>
    if h : p.val < m_L then leftC ⟨p.val, h⟩ else cs ⟨s + (p.val - m_L), by omega⟩
  refine ⟨leftYs, stripYs, stripCs, hleftY_lt, fun _ => rfl, fun rx qy hsrx hrx hqy => ?_⟩
  refine coloredDomRankCount_eq_of_iff stripYs stripCs (m_L + (rx - s)) qy ys cs rx qy fun c => ?_
  constructor
  · rintro ⟨p, hp, hyp, hcp⟩
    dsimp only [stripYs, stripCs] at hyp hcp
    split_ifs at hyp hcp with hlt
    · have hmin_mem : leftYs ⟨p.val, hlt⟩ ∈ candY (leftC ⟨p.val, hlt⟩) := min'_mem _ _
      obtain ⟨i, hi, hyi⟩ := mem_image.mp hmin_mem
      have hi' := (mem_filter.mp hi).2
      exact ⟨i, lt_of_lt_of_le hi'.1 hsrx, hyi.symm ▸ hyp, hi'.2.2.trans hcp⟩
    · exact ⟨⟨s + (p.val - m_L), by omega⟩, by dsimp only; omega, hyp, hcp⟩
  · rintro ⟨i, hi, hyi, hci⟩
    by_cases his : i.val < s
    · have hcL : c ∈ Lset := mem_filter.mpr ⟨mem_univ c, i, his, lt_of_le_of_lt hyi hqy, hci⟩
      obtain ⟨p, rfl⟩ := hleftC_surj c hcL
      refine ⟨⟨p.val, by omega⟩, by dsimp only; omega, ?_, ?_⟩
      · dsimp only [stripYs]
        simp only [p.isLt, ↓reduceDIte]
        have hmem_c : ys i ∈ candY (leftC p) :=
          mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, his, lt_of_le_of_lt hyi hqy, hci⟩, rfl⟩
        exact (min'_le _ (ys i) hmem_c).trans hyi
      · dsimp only [stripCs]; simp only [p.isLt, ↓reduceDIte]
    · refine ⟨⟨m_L + (i.val - s), by omega⟩, by dsimp only; omega, ?_, ?_⟩
      · dsimp only [stripYs]
        have hnot : ¬ m_L + (i.val - s) < m_L := by omega
        simp only [hnot, ↓reduceDIte]
        have heq : (⟨s + (m_L + (i.val - s) - m_L), by omega⟩ : Fin N) = i :=
          Fin.ext (by dsimp only; omega)
        rwa [heq]
      · dsimp only [stripCs]
        have hnot : ¬ m_L + (i.val - s) < m_L := by omega
        simp only [hnot, ↓reduceDIte]
        have heq : (⟨s + (m_L + (i.val - s) - m_L), by omega⟩ : Fin N) = i :=
          Fin.ext (by dsimp only; omega)
        rwa [heq]

/-! ### 3. Multi-Scale Query Loop & One-Step Equations (`w ≥ 12`) -/

/-- Header block size (`6` words per strip) at level `j`. -/
@[expose] def levelHdrSz (N w : ℕ) (j : Fin (topLevel N w + 1)) : ℕ :=
  6 * levelStrips N w j.val

/-- Evaluation formula for `levelHdrSz`. -/
theorem levelHdrSz_eq (N w : ℕ) (j : Fin (topLevel N w + 1)) :
    levelHdrSz N w j = 6 * levelStrips N w j.val := by rfl

/-- Total words before the strip payload region (`U + N + ∑ j, 6 * K_j`). -/
@[expose] def totalHdrEnd (U N w : ℕ) : ℕ :=
  U + N + ∑ j : Fin (topLevel N w + 1), levelHdrSz N w j

/-- Evaluation formula for `totalHdrEnd`. -/
theorem totalHdrEnd_eq (U N w : ℕ) :
    totalHdrEnd U N w = U + N + ∑ j : Fin (topLevel N w + 1), levelHdrSz N w j := by rfl

/-- Deterministic header base offset for level `j` (`6` words per strip header). -/
@[expose] def levelHdrOff (U N w : ℕ) (j : Fin (topLevel N w + 1)) : ℕ :=
  U + N + blockOffset (levelHdrSz N w) j

/-- Evaluation formula for `levelHdrOff`. -/
theorem levelHdrOff_eq (U N w : ℕ) (j : Fin (topLevel N w + 1)) :
    levelHdrOff U N w j = U + N + blockOffset (levelHdrSz N w) j := by rfl

/-- Read a `2`-word integer (`hi * 2 ^ w + lo`) from cells `off` and `off + 1`. -/
private def readPair {S w : ℕ} (off : ℕ) (hoff : off + 2 ≤ S) : ProbeTree S w ℕ :=
  (ProbeTree.read ⟨off, by omega⟩) >>= fun hi =>
  (ProbeTree.read ⟨off + 1, by omega⟩) >>= fun lo =>
  pure (hi.val * 2 ^ w + lo.val)

private theorem isReadOnly_readPair {S w : ℕ} (off : ℕ) (hoff : off + 2 ≤ S) :
    IsReadOnly (readPair (S := S) (w := w) off hoff) :=
  isReadOnly_bind (isReadOnly_read _) fun _ =>
    isReadOnly_bind (isReadOnly_read _) fun _ => isReadOnly_pure _

private theorem readPair_probes {S w : ℕ} (off : ℕ) (hoff : off + 2 ≤ S) (mem : Mem S w) :
    (readPair (S := S) (w := w) off hoff).probes mem = 2 := by
  unfold readPair
  rw [probes_bind_of_readOnly (isReadOnly_read _), ProbeTree.probes_read,
    probes_bind_of_readOnly (isReadOnly_read _), ProbeTree.probes_read, ProbeTree.probes_pure]

private theorem readPair_eval {S w : ℕ} (off : ℕ) (hoff : off + 2 ≤ S) (mem : Mem S w) :
    (readPair (S := S) (w := w) off hoff).eval mem =
      (mem ⟨off, by omega⟩).val * 2 ^ w + (mem ⟨off + 1, by omega⟩).val := by
  unfold readPair
  rw [ProbeTree.eval_bind, ProbeTree.eval_read, ProbeTree.nextMem_read,
    ProbeTree.eval_bind, ProbeTree.eval_read, ProbeTree.nextMem_read, ProbeTree.eval_pure]

/-- Top-level multi-scale query loop from level `j` up to `L := topLevel N w`. -/
def multiScaleLoop {S_tot U N w B : ℕ} (useFusion : Bool)
    (hw : 12 ≤ w) (hNpos : 0 < N)
    (hhdr : totalHdrEnd U N w ≤ S_tot)
    (qStrip : ∀ (stripOff m k_y : ℕ),
      m + 1 < 2 ^ w → k_y ≤ m →
      stripOff + stripColoredDomSpace m w B useFusion ≤ S_tot →
      (Fin m → ProbeTree S_tot w ℕ) → ℕ → ℕ → ProbeTree S_tot w ℕ)
    (rx qy : ℕ) : (j : ℕ) → j ≤ topLevel N w + 1 → ProbeTree S_tot w ℕ
  | j, hj =>
      if hlt : j ≤ topLevel N w then
        let jFin : Fin (topLevel N w + 1) := ⟨j, by omega⟩
        let K := levelStrips N w j
        have hKpos : 0 < K := levelStrips_pos hNpos hw
        let i := if rx < N then rx / scaleT w j ^ 2 else K - 1
        have hi_lt : i < K := by
          dsimp only [i]
          split_ifs with hrx
          · have hK_ge : N ≤ K * scaleT w j ^ 2 := levelStrips_mul_ge hw
            exact Nat.div_lt_of_lt_mul (by
              have : rx < K * scaleT w j ^ 2 := lt_of_lt_of_le hrx hK_ge
              linarith [mul_comm K (scaleT w j ^ 2)])
          · omega
        let hBase := levelHdrOff U N w jFin + 6 * i
        have hhBase : hBase + 6 ≤ S_tot := by
          have hbo := blockOffset_add_le (levelHdrSz N w) jFin
          dsimp only [hBase]
          unfold levelHdrOff levelHdrSz at hbo ⊢
          unfold totalHdrEnd levelHdrSz at hhdr
          have hjv : jFin.val = j := rfl
          rw [hjv] at hbo
          omega
        (ProbeTree.read ⟨hBase, by omega⟩) >>= fun yCapW =>
        if qy < yCapW.val then
          (ProbeTree.read ⟨hBase + 1, by omega⟩) >>= fun mLW =>
          (ProbeTree.read ⟨hBase + 2, by omega⟩) >>= fun dW =>
          (ProbeTree.read ⟨hBase + 3, by omega⟩) >>= fun kyW =>
          (readPair (hBase + 4) (by omega)) >>= fun leftOff =>
          let m_L := mLW.val
          let d' := dW.val
          let m := m_L + d'
          let k_y := kyW.val
          let stripOff := leftOff + m_L
          let s_i := i * scaleT w j ^ 2
          if hok : m + 1 < 2 ^ w ∧ k_y ≤ m ∧ m ≤ 2 * scaleT w j ^ 2 ∧
              stripOff + stripColoredDomSpace m w B useFusion ≤ S_tot ∧
              leftOff + m_L ≤ S_tot ∧ U + s_i + d' ≤ S_tot then
            let readY : Fin m → ProbeTree S_tot w ℕ := fun p =>
              if hp : p.val < m_L then
                (ProbeTree.read ⟨leftOff + p.val, by omega⟩) >>= fun wd => pure wd.val
              else
                (ProbeTree.read ⟨U + s_i + (p.val - m_L), by omega⟩) >>= fun wd => pure wd.val
            qStrip stripOff m k_y hok.1 hok.2.1 hok.2.2.2.1 readY (m_L + (rx - s_i)) qy
          else pure 0
        else
          multiScaleLoop useFusion hw hNpos hhdr qStrip rx qy (j + 1) (by omega)
      else pure 0
termination_by j _ => topLevel N w + 1 - j

/-- `multiScaleLoop` is read-only whenever `qStrip` is read-only. -/
theorem isReadOnly_multiScaleLoop {S_tot U N w B : ℕ} (useFusion : Bool)
    (hw : 12 ≤ w) (hNpos : 0 < N)
    (hhdr : totalHdrEnd U N w ≤ S_tot)
    (qStrip : ∀ (stripOff m k_y : ℕ),
      m + 1 < 2 ^ w → k_y ≤ m →
      stripOff + stripColoredDomSpace m w B useFusion ≤ S_tot →
      (Fin m → ProbeTree S_tot w ℕ) → ℕ → ℕ → ProbeTree S_tot w ℕ)
    (hroStrip : ∀ stripOff m k_y hm hky hst readY rx qy,
      (∀ p, IsReadOnly (readY p)) →
      IsReadOnly (qStrip stripOff m k_y hm hky hst readY rx qy))
    (rx qy : ℕ) :
    ∀ (j : ℕ) (hj : j ≤ topLevel N w + 1),
      IsReadOnly (multiScaleLoop useFusion hw hNpos hhdr qStrip rx qy j hj) := by
  intro j
  induction hk : topLevel N w + 1 - j generalizing j with
  | zero =>
    intro hj
    unfold multiScaleLoop
    have hnot : ¬ j ≤ topLevel N w := by omega
    simp only [hnot, ↓reduceDIte]
    exact isReadOnly_pure 0
  | succ k ih =>
    intro hj
    unfold multiScaleLoop
    have hlt : j ≤ topLevel N w := by omega
    simp only [hlt, ↓reduceDIte]
    refine isReadOnly_bind (isReadOnly_read _) fun yCapW => ?_
    by_cases hqy_lt : qy < yCapW.val
    · simp only [hqy_lt, ↓reduceIte]
      refine isReadOnly_bind (isReadOnly_read _) fun mLW =>
        isReadOnly_bind (isReadOnly_read _) fun dW =>
        isReadOnly_bind (isReadOnly_read _) fun kyW =>
        isReadOnly_bind (isReadOnly_readPair _ _) fun leftOff => ?_
      split <;> split
      · refine hroStrip _ _ _ _ _ _ _ _ _ fun p => ?_
        split <;> exact isReadOnly_bind (isReadOnly_read _) fun _ => isReadOnly_pure _
      · exact isReadOnly_pure 0
      · refine hroStrip _ _ _ _ _ _ _ _ _ fun p => ?_
        split <;> exact isReadOnly_bind (isReadOnly_read _) fun _ => isReadOnly_pure _
      · exact isReadOnly_pure 0
    · simp only [hqy_lt, ↓reduceIte]
      exact ih (j + 1) (by omega) (by omega)

/-- One-step evaluation and probe count when `multiScaleLoop` stops at level `j` (`qy < yCap`). -/
theorem multiScaleLoop_step_stop {S_tot U N w B : ℕ} (useFusion : Bool)
    (hw : 12 ≤ w) (hNpos : 0 < N)
    (hhdr : totalHdrEnd U N w ≤ S_tot)
    (qStrip : ∀ (stripOff m k_y : ℕ),
      m + 1 < 2 ^ w → k_y ≤ m →
      stripOff + stripColoredDomSpace m w B useFusion ≤ S_tot →
      (Fin m → ProbeTree S_tot w ℕ) → ℕ → ℕ → ProbeTree S_tot w ℕ)
    (mem : Mem S_tot w) (rx qy j : ℕ) (hj : j ≤ topLevel N w)
    (yCap m_L d' k_y leftOff : ℕ)
    (hhB : levelHdrOff U N w ⟨j, by omega⟩ +
      6 * (if rx < N then rx / scaleT w j ^ 2 else levelStrips N w j - 1) + 6 ≤ S_tot)
    (hyCap : (mem ⟨levelHdrOff U N w ⟨j, by omega⟩ +
      6 * (if rx < N then rx / scaleT w j ^ 2 else levelStrips N w j - 1), by omega⟩).val = yCap)
    (hmL : (mem ⟨levelHdrOff U N w ⟨j, by omega⟩ +
      6 * (if rx < N then rx / scaleT w j ^ 2 else levelStrips N w j - 1) + 1, by omega⟩).val = m_L)
    (hd' : (mem ⟨levelHdrOff U N w ⟨j, by omega⟩ +
      6 * (if rx < N then rx / scaleT w j ^ 2 else levelStrips N w j - 1) + 2, by omega⟩).val = d')
    (hky : (mem ⟨levelHdrOff U N w ⟨j, by omega⟩ +
      6 * (if rx < N then rx / scaleT w j ^ 2 else levelStrips N w j - 1) + 3, by omega⟩).val = k_y)
    (hleft : (mem ⟨levelHdrOff U N w ⟨j, by omega⟩ +
        6 * (if rx < N then rx / scaleT w j ^ 2 else levelStrips N w j - 1) + 4, by omega⟩).val *
        2 ^ w +
      (mem ⟨levelHdrOff U N w ⟨j, by omega⟩ +
        6 * (if rx < N then rx / scaleT w j ^ 2 else levelStrips N w j - 1) + 5, by omega⟩).val =
        leftOff)
    (hqy : qy < yCap)
    (hok : (m_L + d') + 1 < 2 ^ w ∧ k_y ≤ m_L + d' ∧ m_L + d' ≤ 2 * scaleT w j ^ 2 ∧
      (leftOff + m_L) + stripColoredDomSpace (m_L + d') w B useFusion ≤ S_tot ∧
      leftOff + m_L ≤ S_tot ∧
      U + (if rx < N then rx / scaleT w j ^ 2 else levelStrips N w j - 1) * scaleT w j ^ 2 + d' ≤
        S_tot) :
    let s_i := (if rx < N then rx / scaleT w j ^ 2 else levelStrips N w j - 1) * scaleT w j ^ 2
    let readY : Fin (m_L + d') → ProbeTree S_tot w ℕ := fun p =>
      if hp : p.val < m_L then
        (ProbeTree.read ⟨leftOff + p.val, by omega⟩) >>= fun wd => pure wd.val
      else
        (ProbeTree.read ⟨U + s_i + (p.val - m_L), by omega⟩) >>= fun wd => pure wd.val
    (multiScaleLoop useFusion hw hNpos hhdr qStrip rx qy j (by omega)).eval mem =
      (qStrip (leftOff + m_L) (m_L + d') k_y hok.1 hok.2.1 hok.2.2.2.1
        readY (m_L + (rx - s_i)) qy).eval mem ∧
    (multiScaleLoop useFusion hw hNpos hhdr qStrip rx qy j (by omega)).probes mem =
      6 + (qStrip (leftOff + m_L) (m_L + d') k_y hok.1 hok.2.1 hok.2.2.2.1
        readY (m_L + (rx - s_i)) qy).probes mem := by
  intro s_i readY
  subst hmL; subst hd'; subst hky; subst hleft
  have h5eq : (⟨levelHdrOff U N w ⟨j, by omega⟩ +
      6 * (if rx < N then rx / scaleT w j ^ 2 else levelStrips N w j - 1) + 4 + 1,
      by omega⟩ : Fin S_tot) =
      ⟨levelHdrOff U N w ⟨j, by omega⟩ +
        6 * (if rx < N then rx / scaleT w j ^ 2 else levelStrips N w j - 1) + 5, by omega⟩ :=
    Fin.ext rfl
  constructor
  · conv_lhs => unfold multiScaleLoop
    simp only [hj, ↓reduceDIte]
    rw [ProbeTree.eval_bind, ProbeTree.eval_read, ProbeTree.nextMem_read]
    simp only [hyCap, hqy, ↓reduceIte]
    rw [ProbeTree.eval_bind, ProbeTree.eval_read, ProbeTree.nextMem_read,
      ProbeTree.eval_bind, ProbeTree.eval_read, ProbeTree.nextMem_read,
      ProbeTree.eval_bind, ProbeTree.eval_read, ProbeTree.nextMem_read,
      ProbeTree.eval_bind, (isReadOnly_readPair _ _).nextMem_eq, readPair_eval]
    simp only [h5eq, hok, and_self, ↓reduceDIte]
    rfl
  · conv_lhs => unfold multiScaleLoop
    simp only [hj, ↓reduceDIte]
    rw [probes_bind_of_readOnly (isReadOnly_read _), ProbeTree.probes_read, ProbeTree.eval_read]
    simp only [hyCap, hqy, ↓reduceIte]
    rw [probes_bind_of_readOnly (isReadOnly_read _), ProbeTree.probes_read, ProbeTree.eval_read,
      probes_bind_of_readOnly (isReadOnly_read _), ProbeTree.probes_read, ProbeTree.eval_read,
      probes_bind_of_readOnly (isReadOnly_read _), ProbeTree.probes_read, ProbeTree.eval_read,
      probes_bind_of_readOnly (isReadOnly_readPair _ _), readPair_probes, readPair_eval]
    simp only [h5eq, hok, and_self, ↓reduceDIte]
    dsimp only [readY, s_i]
    omega

/-- One-step evaluation and probe count when `multiScaleLoop` advances from `j` to `j + 1`
(`yCap ≤ qy`). -/
theorem multiScaleLoop_step_advance {S_tot U N w B : ℕ} (useFusion : Bool)
    (hw : 12 ≤ w) (hNpos : 0 < N)
    (hhdr : totalHdrEnd U N w ≤ S_tot)
    (qStrip : ∀ (stripOff m k_y : ℕ),
      m + 1 < 2 ^ w → k_y ≤ m →
      stripOff + stripColoredDomSpace m w B useFusion ≤ S_tot →
      (Fin m → ProbeTree S_tot w ℕ) → ℕ → ℕ → ProbeTree S_tot w ℕ)
    (mem : Mem S_tot w) (rx qy j : ℕ) (hj : j ≤ topLevel N w) (yCap : ℕ)
    (hhB : levelHdrOff U N w ⟨j, by omega⟩ +
      6 * (if rx < N then rx / scaleT w j ^ 2 else levelStrips N w j - 1) + 6 ≤ S_tot)
    (hyCap : (mem ⟨levelHdrOff U N w ⟨j, by omega⟩ +
      6 * (if rx < N then rx / scaleT w j ^ 2 else levelStrips N w j - 1), by omega⟩).val = yCap)
    (hqy : yCap ≤ qy) :
    (multiScaleLoop useFusion hw hNpos hhdr qStrip rx qy j (by omega)).eval mem =
      (multiScaleLoop useFusion hw hNpos hhdr qStrip rx qy (j + 1) (by omega)).eval mem ∧
    (multiScaleLoop useFusion hw hNpos hhdr qStrip rx qy j (by omega)).probes mem =
      1 + (multiScaleLoop useFusion hw hNpos hhdr qStrip rx qy (j + 1) (by omega)).probes mem := by
  have hnot : ¬ qy < yCap := not_lt.mpr hqy
  constructor
  · conv_lhs => unfold multiScaleLoop
    simp only [hj, ↓reduceDIte]
    rw [ProbeTree.eval_bind, ProbeTree.eval_read, ProbeTree.nextMem_read]
    simp only [hyCap, hnot, ↓reduceIte]
  · conv_lhs => unfold multiScaleLoop
    simp only [hj, ↓reduceDIte]
    rw [probes_bind_of_readOnly (isReadOnly_read _), ProbeTree.probes_read, ProbeTree.eval_read]
    simp only [hyCap, hnot, ↓reduceIte]

/-! ### 4. Global `O(N + U + 1)` Space Bound -/

/-- Per-level bit-width cap used in `multiScale_space_le`. -/
private def levelBitsCap (L w j : ℕ) : ℕ :=
  if j < L then 2 * 2 ^ j * (Nat.log 2 w + 1) + 3 else w

/-- Per-level wavelet-height cap used in `multiScale_space_le`. -/
private def levelHCap (useFusion : Bool) (L w j : ℕ) : ℕ :=
  if useFusion then
    if j < L then 10 * 2 ^ j + 1 else w / (Nat.log 2 w / 4) + 2
  else
    if j < L then 2 * 2 ^ j * (Nat.log 2 w + 1) + 3 else w + 1

private theorem sum_div_le {ι : Type*} (s : Finset ι) (f : ι → ℕ) (d : ℕ) :
    (∑ x ∈ s, f x / d) ≤ (∑ x ∈ s, f x) / d := by
  by_cases hd0 : d = 0
  · subst hd0; simp
  · refine (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hd0)).mpr ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun x _ => Nat.div_mul_le_self (f x) d

private theorem bits_le_levelBitsCap {N w j m : ℕ} (hw : 12 ≤ w) (hN : N + 1 < 2 ^ w)
    (hmN : m ≤ N) (hm2t2 : m ≤ 2 * scaleT w j ^ 2) :
    max 1 (Nat.log 2 (m + 1) + 1) ≤ levelBitsCap (topLevel N w) w j := by
  unfold levelBitsCap
  split_ifs with hjL
  · have hw_lt : w < 2 ^ (Nat.log 2 w + 1) := Nat.lt_pow_succ_log_self (by decide) w
    have hsc : scaleT w j ≤ 2 ^ (2 ^ j * (Nat.log 2 w + 1)) := by
      unfold scaleT
      calc w ^ (2 ^ j) ≤ (2 ^ (Nat.log 2 w + 1)) ^ (2 ^ j) := Nat.pow_le_pow_left hw_lt.le _
        _ = 2 ^ (2 ^ j * (Nat.log 2 w + 1)) := by rw [← pow_mul, mul_comm]
    have hm_lt : m + 1 < 2 ^ (2 * 2 ^ j * (Nat.log 2 w + 1) + 2) := by
      calc m + 1 ≤ 2 * scaleT w j ^ 2 + 1 := by omega
        _ ≤ 2 * (2 ^ (2 ^ j * (Nat.log 2 w + 1))) ^ 2 + 1 := by gcongr
        _ = 2 ^ (2 * 2 ^ j * (Nat.log 2 w + 1) + 1) + 1 := by
            rw [← pow_mul, ← pow_succ']
            have : 2 ^ j * (Nat.log 2 w + 1) * 2 + 1 =
                2 * 2 ^ j * (Nat.log 2 w + 1) + 1 := by ring
            rw [this]
        _ < 2 ^ (2 * 2 ^ j * (Nat.log 2 w + 1) + 2) := by
            have hstep : 2 ^ (2 * 2 ^ j * (Nat.log 2 w + 1) + 2) =
                2 * 2 ^ (2 * 2 ^ j * (Nat.log 2 w + 1) + 1) :=
              pow_succ' 2 (2 * 2 ^ j * (Nat.log 2 w + 1) + 1)
            have : 1 < 2 ^ (2 * 2 ^ j * (Nat.log 2 w + 1) + 1) :=
              Nat.one_lt_pow (by omega) (by decide)
            omega
    have hlog : Nat.log 2 (m + 1) < 2 * 2 ^ j * (Nat.log 2 w + 1) + 2 :=
      Nat.log_lt_of_lt_pow (by omega) hm_lt
    exact max_le (by omega) (by omega)
  · have hm_lt : m + 1 < 2 ^ w := by omega
    have hlog : Nat.log 2 (m + 1) < w := Nat.log_lt_of_lt_pow (by omega) hm_lt
    exact max_le (by omega) (by omega)

private theorem waveletHeight_le_levelHCap {N w B j m : ℕ} (useFusion : Bool)
    (hw : 12 ≤ w) (hN : N + 1 < 2 ^ w)
    (hcfg : (useFusion = false ∧ w < 2 ^ 24 ∧ B = 2) ∨
      (useFusion = true ∧ 2 ^ 24 ≤ w ∧ B = 2 ^ (Nat.log 2 w / 4)))
    (hmN : m ≤ N) (hm2t2 : m ≤ 2 * scaleT w j ^ 2) :
    waveletHeight B (m + 1) ≤ levelHCap useFusion (topLevel N w) w j := by
  unfold levelHCap
  rcases hcfg with ⟨rfl, _, rfl⟩ | ⟨rfl, hw24, rfl⟩
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hb := bits_le_levelBitsCap hw hN hmN hm2t2
    unfold levelBitsCap at hb
    have hwv : waveletHeight 2 (m + 1) ≤ Nat.log 2 (m + 1) + 1 :=
      waveletHeight_le_log2_succ (by decide)
    split_ifs at hb ⊢
    · exact hwv.trans ((le_max_right 1 _).trans hb)
    · exact hwv.trans (Nat.le_succ_of_le ((le_max_right 1 _).trans hb))
  · simp only [↓reduceIte]
    set Lw := Nat.log 2 w
    have hL24 : 24 ≤ Lw := by
      have h1 := Nat.log_mono_right (b := 2) hw24
      rwa [Nat.log_pow (by decide : 1 < 2) 24] at h1
    set Bf := 2 ^ (Lw / 4)
    have hB64 : 64 ≤ Bf := by
      have : 2 ^ 6 ≤ 2 ^ (Lw / 4) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    split_ifs with hjL
    · have hw_lt_B5 : w < Bf ^ 5 := by
        have hw1 : w < 2 ^ (Lw + 1) := Nat.lt_pow_succ_log_self (by decide) w
        calc w < 2 ^ (Lw + 1) := hw1
          _ ≤ 2 ^ ((Lw / 4) * 5) := Nat.pow_le_pow_right (by decide) (by omega)
          _ = Bf ^ 5 := pow_mul 2 (Lw / 4) 5
      have hsc : scaleT w j ≤ Bf ^ (5 * 2 ^ j) := by
        unfold scaleT
        calc w ^ (2 ^ j) ≤ (Bf ^ 5) ^ (2 ^ j) := Nat.pow_le_pow_left hw_lt_B5.le _
          _ = Bf ^ (5 * 2 ^ j) := (pow_mul Bf 5 _).symm
      have hpos : 0 < (Bf ^ (5 * 2 ^ j)) ^ 2 := Nat.pow_pos (Nat.pow_pos (by omega))
      have hm_strict : m + 1 < Bf ^ (10 * 2 ^ j + 1) := by
        calc m + 1 ≤ 3 * scaleT w j ^ 2 := by
              have : 1 ≤ scaleT w j ^ 2 := Nat.pow_pos (Nat.pow_pos (by omega))
              omega
          _ ≤ 3 * (Bf ^ (5 * 2 ^ j)) ^ 2 := Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hsc 2)
          _ < Bf * (Bf ^ (5 * 2 ^ j)) ^ 2 := Nat.mul_lt_mul_of_pos_right (by omega) hpos
          _ = Bf ^ (10 * 2 ^ j + 1) := by
              rw [← pow_mul, ← pow_succ']
              have : 5 * 2 ^ j * 2 + 1 = 10 * 2 ^ j + 1 := by ring
              rw [this]
      exact waveletHeight_le_of_le_pow hm_strict.le
    · have hBpow : 2 ^ w ≤ Bf ^ (w / (Lw / 4) + 1) := by
        have hdm := Nat.div_add_mod w (Lw / 4)
        have hml := Nat.mod_lt w (by omega : 0 < Lw / 4)
        have hmul : w ≤ (Lw / 4) * (w / (Lw / 4) + 1) := by rw [Nat.mul_add]; omega
        calc 2 ^ w ≤ 2 ^ ((Lw / 4) * (w / (Lw / 4) + 1)) := Nat.pow_le_pow_right (by decide) hmul
          _ = Bf ^ (w / (Lw / 4) + 1) := pow_mul 2 (Lw / 4) _
      have hm_le : m + 1 ≤ Bf ^ (w / (Lw / 4) + 1) := (by omega : m + 1 ≤ 2 ^ w).trans hBpow
      exact (waveletHeight_le_of_le_pow hm_le).trans (by omega)

private theorem sum_levelBitsCap_le {N w : ℕ} (hw : 12 ≤ w) (hN : N < 2 ^ w) :
    (∑ j ∈ Finset.range (topLevel N w + 1), levelBitsCap (topLevel N w) w j) ≤ 12 * w := by
  set L := topLevel N w with hL_def
  rw [Finset.sum_range_succ]
  have htop : levelBitsCap L w L = w := by simp [levelBitsCap]
  rw [htop]
  by_cases hL0 : L = 0
  · rw [hL0]; simp; omega
  · have hLpos : 0 < L := Nat.pos_of_ne_zero hL0
    have hpred : 2 ^ (L - 1) * Nat.log 2 w < w := hL_def ▸ log_scaleT_pred_mul_le hw hN hLpos
    have hlog3 : 3 ≤ Nat.log 2 w := by
      have h1 : Nat.log 2 8 ≤ Nat.log 2 w := Nat.log_mono_right (by omega)
      have h2 : Nat.log 2 8 = 3 := by decide
      omega
    have hL_le_w : L ≤ w := by
      have h1 : L ≤ Nat.log 2 w := (topLevel_spec hw hN).1
      have h2 : Nat.log 2 w < w := Nat.log_lt_self 2 (by omega)
      omega
    have hsum_lt : (∑ j ∈ Finset.range L, levelBitsCap L w j) ≤
        2 * 2 ^ L * (Nat.log 2 w + 1) + 3 * L := by
      have hrew : ∀ j ∈ Finset.range L, levelBitsCap L w j = 2 * 2 ^ j * (Nat.log 2 w + 1) + 3 :=
        fun j hj => by simp [levelBitsCap, mem_range.mp hj]
      rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        smul_eq_mul, mul_comm L 3]
      have hfac : (∑ j ∈ Finset.range L, 2 * 2 ^ j * (Nat.log 2 w + 1)) =
          2 * (∑ j ∈ Finset.range L, 2 ^ j) * (Nat.log 2 w + 1) := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]
      rw [hfac]
      have hlt2 := (sum_pow_two_lt L).le
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hlt2)) _
    have h2L : 2 ^ L = 2 * 2 ^ (L - 1) := by
      have : L = (L - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    have hterm : 2 * 2 ^ L * (Nat.log 2 w + 1) ≤ 8 * w := by
      rw [h2L]
      have h1 : Nat.log 2 w + 1 ≤ 2 * Nat.log 2 w := by omega
      calc 2 * (2 * 2 ^ (L - 1)) * (Nat.log 2 w + 1)
          ≤ 2 * (2 * 2 ^ (L - 1)) * (2 * Nat.log 2 w) := Nat.mul_le_mul_left _ h1
        _ = 8 * (2 ^ (L - 1) * Nat.log 2 w) := by ring
        _ ≤ 8 * w := Nat.mul_le_mul_left 8 hpred.le
    omega

private theorem sum_levelHCap_le {N w B : ℕ} (useFusion : Bool) (hw : 12 ≤ w) (hN : N < 2 ^ w)
    (hcfg : (useFusion = false ∧ w < 2 ^ 24 ∧ B = 2) ∨
      (useFusion = true ∧ 2 ^ 24 ≤ w ∧ B = 2 ^ (Nat.log 2 w / 4))) :
    (∑ j ∈ Finset.range (topLevel N w + 1), levelHCap useFusion (topLevel N w) w j) ≤
      40 * digitsPerWord w B := by
  set L := topLevel N w with hL_def
  have hLspec := topLevel_spec hw hN
  rcases hcfg with ⟨rfl, _, rfl⟩ | ⟨rfl, hw24, rfl⟩
  · have hS2 : digitsPerWord w 2 = w / 2 := by
      rw [digitsPerWord_eq, show Nat.log 2 2 = 1 by decide]
      exact max_eq_right (by omega)
    rw [hS2]
    have hle : ∀ j ∈ Finset.range (L + 1), levelHCap false L w j ≤ levelBitsCap L w j + 1 :=
      fun j _ => by
        unfold levelHCap levelBitsCap
        simp only [Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> omega
    have hsum1 : (∑ j ∈ Finset.range (L + 1), levelHCap false L w j) ≤ 12 * w + (L + 1) := by
      calc _ ≤ ∑ j ∈ Finset.range (L + 1), (levelBitsCap L w j + 1) := Finset.sum_le_sum hle
        _ = (∑ j ∈ Finset.range (L + 1), levelBitsCap L w j) + (L + 1) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
        _ ≤ 12 * w + (L + 1) := Nat.add_le_add_right (sum_levelBitsCap_le hw hN) _
    have hL_lt_w : L + 1 ≤ w := by
      have : L ≤ Nat.log 2 w := hLspec.1
      have : Nat.log 2 w < w := Nat.log_lt_self 2 (by omega)
      omega
    omega
  · set Lw := Nat.log 2 w with hLw_def
    have hL24 : 24 ≤ Lw := by
      have h1 := Nat.log_mono_right (b := 2) hw24
      rwa [Nat.log_pow (by decide : 1 < 2) 24] at h1
    set Bf := 2 ^ (Lw / 4)
    have hlogB : Nat.log 2 Bf = Lw / 4 := Nat.log_pow (by decide) (Lw / 4)
    have hS2 : digitsPerWord w Bf = w / (Lw / 4 + 1) := by
      rw [digitsPerWord_eq, hlogB]
      exact max_eq_right ((Nat.le_div_iff_mul_le (by omega)).mpr (by
        have : Lw < w := Nat.log_lt_self 2 (by omega); omega))
    have hw_le_LwS2 : w ≤ Lw * digitsPerWord w Bf := by
      rw [hS2]
      have hdm := Nat.div_add_mod w (Lw / 4 + 1)
      have hml := Nat.mod_lt w (by omega : 0 < Lw / 4 + 1)
      have hge1 : 1 ≤ w / (Lw / 4 + 1) := (Nat.le_div_iff_mul_le (by omega)).mpr (by
        have : Lw < w := Nat.log_lt_self 2 (by omega); omega)
      have h1 : w ≤ (Lw / 4 + 1) * (w / (Lw / 4 + 1) + 1) := by rw [Nat.mul_add]; omega
      have h2 : w / (Lw / 4 + 1) + 1 ≤ 2 * (w / (Lw / 4 + 1)) := by omega
      have h3 : 2 * (Lw / 4 + 1) ≤ Lw := by omega
      calc w ≤ (Lw / 4 + 1) * (2 * (w / (Lw / 4 + 1))) :=
            h1.trans (Nat.mul_le_mul_left _ h2)
        _ = (2 * (Lw / 4 + 1)) * (w / (Lw / 4 + 1)) := by ring
        _ ≤ Lw * (w / (Lw / 4 + 1)) := Nat.mul_le_mul_right _ h3
    have hS2_ge1 : 1 ≤ digitsPerWord w Bf := by
      rw [hS2]; exact (Nat.le_div_iff_mul_le (by omega)).mpr (by
        have : Lw < w := Nat.log_lt_self 2 (by omega); omega)
    have htop_le : w / (Lw / 4) + 2 ≤ 12 * digitsPerWord w Bf := by
      have h1 : w / (Lw / 4) ≤ 5 * (w / Lw) + 5 := by
        have h5 : Lw ≤ 5 * (Lw / 4) := by omega
        have hdm := Nat.div_add_mod w Lw
        have hml := Nat.mod_lt w (by omega : 0 < Lw)
        have hlt : w < (Lw / 4) * (5 * (w / Lw) + 5) := by
          calc w < Lw * (w / Lw + 1) := by rw [Nat.mul_add]; omega
            _ ≤ 5 * (Lw / 4) * (w / Lw + 1) := Nat.mul_le_mul_right _ h5
            _ = (Lw / 4) * (5 * (w / Lw) + 5) := by ring
        exact (Nat.div_lt_of_lt_mul hlt).le
      have h2 : w / Lw ≤ digitsPerWord w Bf :=
        (Nat.div_le_iff_le_mul_add_pred (by omega)).mpr (by
          have : Lw * digitsPerWord w Bf = digitsPerWord w Bf * Lw := Nat.mul_comm _ _
          omega)
      omega
    rw [Finset.sum_range_succ]
    have htop_eq : levelHCap true L w L = w / (Lw / 4) + 2 := by
      unfold levelHCap; simp [hLw_def]
    rw [htop_eq]
    by_cases hL0 : L = 0
    · rw [hL0]; simp; omega
    · have hLpos : 0 < L := Nat.pos_of_ne_zero hL0
      have hpred : 2 ^ (L - 1) * Lw < w := hL_def ▸ hLw_def ▸ log_scaleT_pred_mul_le hw hN hLpos
      have hrew : ∀ j ∈ Finset.range L, levelHCap true L w j = 10 * 2 ^ j + 1 := fun j hj => by
        unfold levelHCap; simp [mem_range.mp hj]
      rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        smul_eq_mul, mul_one, ← Finset.mul_sum]
      have hlt2 := (sum_pow_two_lt L).le
      have h2L : 2 ^ L = 2 * 2 ^ (L - 1) := by
        have : L = (L - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ']
      have hLw2_le_w : Lw * Lw ≤ w := by
        have h2Lw : 2 ^ Lw ≤ w := Nat.pow_log_le_self 2 (by omega)
        have hind : ∀ k : ℕ, 24 ≤ k → k * k ≤ 2 ^ k := by
          intro k hk
          induction k, hk using Nat.le_induction with
          | base => norm_num
          | succ m hm ih =>
            rw [pow_succ']
            have : (m + 1) * (m + 1) ≤ 2 * (m * m) := by nlinarith
            exact this.trans (Nat.mul_le_mul_left 2 ih)
        exact (hind Lw hL24).trans h2Lw
      have hmul_Lw : (10 * 2 ^ L + L) * Lw ≤ 21 * w := by
        rw [h2L]
        have h1 : 10 * (2 * 2 ^ (L - 1)) * Lw = 20 * (2 ^ (L - 1) * Lw) := by ring
        have h2 : L * Lw ≤ Lw * Lw := Nat.mul_le_mul_right Lw hLspec.1
        have h3 : (10 * (2 * 2 ^ (L - 1)) + L) * Lw =
            10 * (2 * 2 ^ (L - 1)) * Lw + L * Lw := by ring
        omega
      have hpre_le : 10 * 2 ^ L + L ≤ 21 * digitsPerWord w Bf := by
        have h3 : (10 * 2 ^ L + L) * Lw ≤ (21 * digitsPerWord w Bf) * Lw := by
          calc (10 * 2 ^ L + L) * Lw ≤ 21 * w := hmul_Lw
            _ ≤ 21 * (Lw * digitsPerWord w Bf) := Nat.mul_le_mul_left 21 hw_le_LwS2
            _ = (21 * digitsPerWord w Bf) * Lw := by ring
        exact Nat.le_of_mul_le_mul_right h3 (by omega : 0 < Lw)
      have hle_sum : 10 * (∑ j ∈ Finset.range L, 2 ^ j) + L ≤ 10 * 2 ^ L + L :=
        Nat.add_le_add_right (Nat.mul_le_mul_left 10 hlt2) L
      omega

private theorem sum_waveletHeight_flat_le {N w B : ℕ} (hw : 12 ≤ w) (hNpos : 0 < N)
    (hN : N + 1 < 2 ^ w) (hB2 : 2 ≤ B)
    (mOf : (j : Fin (topLevel N w + 1)) → Fin (levelStrips N w j.val) → ℕ)
    (hmN : ∀ j i, mOf j i ≤ N)
    (hm2t2 : ∀ j i, mOf j i ≤ 2 * scaleT w j.val ^ 2) :
    (∑ j : Fin (topLevel N w + 1), ∑ i : Fin (levelStrips N w j.val),
      waveletHeight B (mOf j i + 1)) ≤ 18 * N + 2 := by
  have hN' : N < 2 ^ w := by omega
  let L := topLevel N w
  have hL_le_N : L ≤ N := topLevel_le_N hw hN'
  have hlev : ∀ j : Fin (L + 1),
      (∑ i : Fin (levelStrips N w j.val), waveletHeight B (mOf j i + 1)) ≤
      (if j.val < L then 4 * (N / 2 ^ (j.val + 1)) + (2 * 2 ^ j.val * (Nat.log 2 w + 1) + 3)
       else Nat.log 2 (N + 1) + 1) := by
    intro j
    split_ifs with hjL
    · have hbound_i : ∀ i : Fin (levelStrips N w j.val),
          waveletHeight B (mOf j i + 1) ≤ 2 * 2 ^ j.val * (Nat.log 2 w + 1) + 3 := fun i => by
        have hb := bits_le_levelBitsCap hw hN (hmN j i) (hm2t2 j i)
        unfold levelBitsCap at hb
        have hjL' : j.val < topLevel N w := hjL
        simp only [hjL', ↓reduceIte] at hb
        exact (waveletHeight_le_log2_succ hB2).trans ((le_max_right 1 _).trans hb)
      have hK_le : levelStrips N w j.val ≤ N / scaleT w j.val ^ 2 + 1 := by
        have := levelStrips_sub_one_le (N := N) (w := w) (j := j.val) hw; omega
      have h4t : 2 * 2 ^ j.val * (Nat.log 2 w + 1) + 3 ≤ 4 * scaleT w j.val := by
        unfold scaleT
        have hlog_le : Nat.log 2 w + 1 ≤ w := by
          have : Nat.log 2 w < w := Nat.log_lt_self 2 (by omega); omega
        have h2j_le : 2 ^ j.val ≤ w ^ (2 ^ j.val - 1) := by
          have h1 : 2 ^ j.val ≤ 2 ^ (2 ^ j.val - 1) := by
            have hstep : ∀ k : ℕ, k ≤ 2 ^ k - 1 := by
              intro k
              induction k with
              | zero => decide
              | succ k ih =>
                have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
                rw [pow_succ']; omega
            exact Nat.pow_le_pow_right (by decide) (hstep j.val)
          exact h1.trans (Nat.pow_le_pow_left (by omega) _)
        have hmul : 2 ^ j.val * (Nat.log 2 w + 1) ≤ w ^ (2 ^ j.val) := by
          calc 2 ^ j.val * (Nat.log 2 w + 1)
              ≤ w ^ (2 ^ j.val - 1) * w := Nat.mul_le_mul h2j_le hlog_le
            _ = w ^ (2 ^ j.val - 1 + 1) := (pow_succ w _).symm
            _ = w ^ (2 ^ j.val) := by
                have : 1 ≤ 2 ^ j.val := Nat.one_le_two_pow; congr 1; omega
        have hw_ge12 : 12 ≤ w ^ (2 ^ j.val) :=
          (show 12 ≤ w from hw).trans (Nat.le_self_pow (by positivity) w)
        have h2mul : 2 * 2 ^ j.val * (Nat.log 2 w + 1) =
            2 * (2 ^ j.val * (Nat.log 2 w + 1)) := by ring
        omega
      calc _ ≤ ∑ _i : Fin (levelStrips N w j.val), (2 * 2 ^ j.val * (Nat.log 2 w + 1) + 3) :=
            Finset.sum_le_sum fun i _ => hbound_i i
        _ = levelStrips N w j.val * (2 * 2 ^ j.val * (Nat.log 2 w + 1) + 3) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        _ ≤ (N / scaleT w j.val ^ 2 + 1) * (2 * 2 ^ j.val * (Nat.log 2 w + 1) + 3) :=
            Nat.mul_le_mul_right _ hK_le
        _ = (N / scaleT w j.val ^ 2) * (2 * 2 ^ j.val * (Nat.log 2 w + 1) + 3) +
              (2 * 2 ^ j.val * (Nat.log 2 w + 1) + 3) := by ring
        _ ≤ (N / scaleT w j.val ^ 2) * (4 * scaleT w j.val) +
              (2 * 2 ^ j.val * (Nat.log 2 w + 1) + 3) :=
            Nat.add_le_add_right (Nat.mul_le_mul_left _ h4t) _
        _ ≤ 4 * (N / 2 ^ (j.val + 1)) + (2 * 2 ^ j.val * (Nat.log 2 w + 1) + 3) := by
            refine Nat.add_le_add_right ?_ _
            have hdiv_t : (N / scaleT w j.val ^ 2) * scaleT w j.val ≤ N / scaleT w j.val := by
              have htpos : 0 < scaleT w j.val := Nat.pow_pos (by omega)
              refine (Nat.le_div_iff_mul_le htpos).mpr ?_
              calc (N / scaleT w j.val ^ 2) * scaleT w j.val * scaleT w j.val
                  = (N / scaleT w j.val ^ 2) * scaleT w j.val ^ 2 := by ring
                _ ≤ N := Nat.div_mul_le_self N _
            have hdiv2 : N / scaleT w j.val ≤ N / 2 ^ (j.val + 1) :=
              Nat.div_le_div_left (scaleT_ge_two_pow hw) (Nat.two_pow_pos _)
            calc (N / scaleT w j.val ^ 2) * (4 * scaleT w j.val)
                = 4 * ((N / scaleT w j.val ^ 2) * scaleT w j.val) := by ring
              _ ≤ 4 * (N / 2 ^ (j.val + 1)) := Nat.mul_le_mul_left 4 (hdiv_t.trans hdiv2)
    · have hjEq : j.val = topLevel N w := by have := j.isLt; dsimp only [L] at this; omega
      have hK1 : levelStrips N w j.val = 1 := by
        rw [hjEq]; exact levelStrips_top_eq_one hNpos hw hN'
      have hbound_i : ∀ i : Fin (levelStrips N w j.val),
          waveletHeight B (mOf j i + 1) ≤ Nat.log 2 (N + 1) + 1 := fun i =>
        (waveletHeight_le_log2_succ hB2).trans (Nat.add_le_add_right
          (Nat.log_mono_right (by have := hmN j i; omega)) 1)
      calc _ ≤ ∑ _i : Fin (levelStrips N w j.val), (Nat.log 2 (N + 1) + 1) :=
            Finset.sum_le_sum fun i _ => hbound_i i
        _ = Nat.log 2 (N + 1) + 1 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hK1, smul_eq_mul, one_mul]
  calc _ ≤ ∑ j : Fin (L + 1),
        (if j.val < L then 4 * (N / 2 ^ (j.val + 1)) + (2 * 2 ^ j.val * (Nat.log 2 w + 1) + 3)
         else Nat.log 2 (N + 1) + 1) := Finset.sum_le_sum fun j _ => hlev j
    _ = ∑ j ∈ Finset.range (L + 1),
        (if j < L then 4 * (N / 2 ^ (j + 1)) + (2 * 2 ^ j * (Nat.log 2 w + 1) + 3)
         else Nat.log 2 (N + 1) + 1) :=
        Fin.sum_univ_eq_sum_range (fun j =>
          if j < L then 4 * (N / 2 ^ (j + 1)) + (2 * 2 ^ j * (Nat.log 2 w + 1) + 3)
          else Nat.log 2 (N + 1) + 1) (L + 1)
    _ = (∑ j ∈ Finset.range L,
          (4 * (N / 2 ^ (j + 1)) + (2 * 2 ^ j * (Nat.log 2 w + 1) + 3))) +
        (Nat.log 2 (N + 1) + 1) := by
        rw [Finset.sum_range_succ]
        simp only [lt_irrefl, ↓reduceIte]
        congr 1
        exact Finset.sum_congr rfl fun j hj => by simp [mem_range.mp hj]
    _ ≤ 18 * N + 2 := by
        have hlogN1 : Nat.log 2 (N + 1) ≤ N := by
          have := Nat.log_lt_self 2 (by omega : N + 1 ≠ 0); omega
        by_cases hL0 : L = 0
        · rw [hL0]; simp; omega
        · have hLpos : 0 < L := Nat.pos_of_ne_zero hL0
          have hpredN : 2 ^ (L - 1) * Nat.log 2 w ≤ Nat.log 2 N :=
            log_scaleT_pred_le_logN hw hN' hLpos
          have hlogN : Nat.log 2 N ≤ N := (Nat.log_lt_self 2 (by omega)).le
          have hlog3 : 3 ≤ Nat.log 2 w := by
            have h1 : Nat.log 2 8 ≤ Nat.log 2 w := Nat.log_mono_right (by omega)
            have h2 : Nat.log 2 8 = 3 := by decide
            omega
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
            Finset.sum_const, Finset.card_range, smul_eq_mul]
          have h1 : 4 * (∑ j ∈ Finset.range L, N / 2 ^ (j + 1)) ≤ 4 * N :=
            Nat.mul_le_mul_left 4 (sum_div_two_pow_le N L)
          have hfac : (∑ j ∈ Finset.range L, 2 * 2 ^ j * (Nat.log 2 w + 1)) =
              2 * (∑ j ∈ Finset.range L, 2 ^ j) * (Nat.log 2 w + 1) := by
            rw [← Finset.sum_mul, ← Finset.mul_sum]
          rw [hfac]
          have h2L : 2 ^ L = 2 * 2 ^ (L - 1) := by
            have : L = (L - 1) + 1 := by omega
            conv_lhs => rw [this, pow_succ']
          have h2 : 2 * (∑ j ∈ Finset.range L, 2 ^ j) * (Nat.log 2 w + 1) ≤ 8 * N := by
            calc 2 * (∑ j ∈ Finset.range L, 2 ^ j) * (Nat.log 2 w + 1)
                ≤ 2 * 2 ^ L * (2 * Nat.log 2 w) :=
                  Nat.mul_le_mul (Nat.mul_le_mul_left 2 (sum_pow_two_lt L).le) (by omega)
              _ = 8 * (2 ^ (L - 1) * Nat.log 2 w) := by rw [h2L]; ring
              _ ≤ 8 * N := Nat.mul_le_mul_left 8 (hpredN.trans hlogN)
          omega

/-- Total space bound: for `N ≥ 1`, `w ≥ 12`, and `N + 1 < 2 ^ w`, the sum of all headers,
left-frontier arrays, and per-strip payloads fits in `1200 * (N + U + 1)` words. -/
theorem multiScale_space_le {U n N w B : ℕ} (useFusion : Bool)
    (hw : 12 ≤ w) (hNpos : 0 < N) (hN : N + 1 < 2 ^ w)
    (hcfg : (useFusion = false ∧ w < 2 ^ 24 ∧ B = 2) ∨
      (useFusion = true ∧ 2 ^ 24 ≤ w ∧ B = 2 ^ (Nat.log 2 w / 4)))
    (ys : Fin N → ℕ) (cs : Fin N → Fin n) :
    let L := topLevel N w
    let hdrEnd := totalHdrEnd U N w
    let stripChunk (j : Fin (L + 1)) (i : Fin (levelStrips N w j.val)) : ℕ :=
      let s_i := i.val * scaleT w j.val ^ 2
      let s_next := min N ((i.val + 1) * scaleT w j.val ^ 2)
      let m_L := (stripLeftColors ys cs U (scaleT w j.val) s_i).card
      let d' := s_next - s_i
      m_L + stripColoredDomSpace (m_L + d') w B useFusion
    hdrEnd + (∑ j : Fin (L + 1), ∑ i : Fin (levelStrips N w j.val), stripChunk j i) ≤
      1200 * (N + U + 1) := by
  intro L hdrEnd stripChunk
  have hN' : N < 2 ^ w := by omega
  have hLspec := topLevel_spec hw hN'
  have hL_le_N : L ≤ N := topLevel_le_N hw hN'
  have hB2 : 2 ≤ B := by
    rcases hcfg with ⟨_, _, rfl⟩ | ⟨_, hw24, rfl⟩
    · decide
    · have hL24 : 24 ≤ Nat.log 2 w := by
        have h1 := Nat.log_mono_right (b := 2) hw24
        rwa [Nat.log_pow (by decide : 1 < 2) 24] at h1
      have : 2 ^ 1 ≤ 2 ^ (Nat.log 2 w / 4) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
  have hsumK : (∑ j ∈ Finset.range (L + 1), levelStrips N w j) ≤ 2 * N + 1 := by
    have hle1 : ∀ j, levelStrips N w j ≤ N / 2 ^ (j + 1) + 1 := fun j => by
      have h1 := levelStrips_sub_one_le (N := N) (w := w) (j := j) hw
      have h2 : 2 ^ (j + 1) ≤ scaleT w j ^ 2 :=
        (scaleT_ge_two_pow hw).trans (Nat.le_self_pow (by decide) _)
      have h3 : N / scaleT w j ^ 2 ≤ N / 2 ^ (j + 1) :=
        Nat.div_le_div_left h2 (Nat.two_pow_pos _)
      omega
    calc (∑ j ∈ Finset.range (L + 1), levelStrips N w j)
        ≤ ∑ j ∈ Finset.range (L + 1), (N / 2 ^ (j + 1) + 1) :=
          Finset.sum_le_sum fun j _ => hle1 j
      _ = (∑ j ∈ Finset.range (L + 1), N / 2 ^ (j + 1)) + (L + 1) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
      _ ≤ N + (L + 1) := Nat.add_le_add_right (sum_div_two_pow_le N (L + 1)) _
      _ ≤ 2 * N + 1 := by omega
  have hhdr_le : hdrEnd ≤ U + 13 * N + 6 := by
    dsimp only [hdrEnd]; unfold totalHdrEnd levelHdrSz
    rw [Fin.sum_univ_eq_sum_range (fun j => 6 * levelStrips N w j) (L + 1), ← Finset.mul_sum]
    omega
  have hsum_d' : ∀ j : Fin (L + 1),
      (∑ i : Fin (levelStrips N w j.val),
        (min N ((i.val + 1) * scaleT w j.val ^ 2) - i.val * scaleT w j.val ^ 2)) = N := by
    intro j
    set W := scaleT w j.val ^ 2
    set K := levelStrips N w j.val
    have hKW : N ≤ K * W := levelStrips_mul_ge hw
    have htele : ∀ k : ℕ, k ≤ K →
        (∑ i ∈ Finset.range k, (min N ((i + 1) * W) - min N (i * W))) = min N (k * W) := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih (by omega)]
        have hmono : min N (k * W) ≤ min N ((k + 1) * W) :=
          min_le_min_left N (Nat.mul_le_mul_right W (Nat.le_succ k))
        omega
    have hrew : (∑ i : Fin K, (min N ((i.val + 1) * W) - i.val * W)) =
        ∑ i ∈ Finset.range K, (min N ((i + 1) * W) - min N (i * W)) := by
      rw [Fin.sum_univ_eq_sum_range (fun i => min N ((i + 1) * W) - i * W) K]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi_lt : i < K := mem_range.mp hi
      have hiW_le : i * W ≤ N := by
        have hsub : K - 1 ≤ N / W := levelStrips_sub_one_le (N := N) (w := w) (j := j.val) hw
        have hile : i ≤ N / W := by omega
        exact (Nat.mul_le_mul_right W hile).trans (Nat.div_mul_le_self N W)
      rw [min_eq_right hiW_le]
    rw [hrew, htele K le_rfl, min_eq_left hKW]
  have hsum_mL : ∀ j : Fin (L + 1),
      (∑ i : Fin (levelStrips N w j.val),
        (stripLeftColors ys cs U (scaleT w j.val) (i.val * scaleT w j.val ^ 2)).card) ≤
      N / scaleT w j.val := by
    intro j
    set K := levelStrips N w j.val
    have hKpos : 0 < K := levelStrips_pos hNpos hw
    have hK1 : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
    rcases hK1 with ⟨K', hK'⟩
    have hsplit : (∑ i : Fin K,
        (stripLeftColors ys cs U (scaleT w j.val) (i.val * scaleT w j.val ^ 2)).card) =
        (∑ i ∈ Finset.range K,
          (stripLeftColors ys cs U (scaleT w j.val) (i * scaleT w j.val ^ 2)).card) :=
      Fin.sum_univ_eq_sum_range
        (fun i => (stripLeftColors ys cs U (scaleT w j.val) (i * scaleT w j.val ^ 2)).card) K
    rw [hsplit, hK', Finset.sum_range_succ']
    simp only [Nat.zero_mul, card_stripLeftColors_zero, add_zero]
    have hle1 : (∑ i ∈ Finset.range K',
        (stripLeftColors ys cs U (scaleT w j.val) ((i + 1) * scaleT w j.val ^ 2)).card) ≤
        K' * scaleT w j.val := by
      calc _ ≤ ∑ _i ∈ Finset.range K', scaleT w j.val :=
            Finset.sum_le_sum fun _ _ => card_stripLeftColors_le_t ys cs U _ _
        _ = K' * scaleT w j.val := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    have hK'_le : K' ≤ N / scaleT w j.val ^ 2 := by
      have := levelStrips_sub_one_le (N := N) (w := w) (j := j.val) hw; omega
    have hdiv_t : (N / scaleT w j.val ^ 2) * scaleT w j.val ≤ N / scaleT w j.val := by
      have htpos : 0 < scaleT w j.val := Nat.pow_pos (by omega)
      refine (Nat.le_div_iff_mul_le htpos).mpr ?_
      calc (N / scaleT w j.val ^ 2) * scaleT w j.val * scaleT w j.val
          = (N / scaleT w j.val ^ 2) * scaleT w j.val ^ 2 := by ring
        _ ≤ N := Nat.div_mul_le_self N _
    exact hle1.trans ((Nat.mul_le_mul_right _ hK'_le).trans hdiv_t)
  have hsum_all_mL : (∑ j : Fin (L + 1), ∑ i : Fin (levelStrips N w j.val),
      (stripLeftColors ys cs U (scaleT w j.val) (i.val * scaleT w j.val ^ 2)).card) ≤ N := by
    calc _ ≤ ∑ j : Fin (L + 1), (N / 2 ^ (j.val + 1)) :=
          Finset.sum_le_sum fun j _ =>
            (hsum_mL j).trans (Nat.div_le_div_left (scaleT_ge_two_pow hw) (Nat.two_pow_pos _))
      _ = ∑ j ∈ Finset.range (L + 1), (N / 2 ^ (j + 1)) :=
          Fin.sum_univ_eq_sum_range (fun j => N / 2 ^ (j + 1)) (L + 1)
      _ ≤ N := sum_div_two_pow_le N (L + 1)
  let mOf (j : Fin (L + 1)) (i : Fin (levelStrips N w j.val)) : ℕ :=
    (stripLeftColors ys cs U (scaleT w j.val) (i.val * scaleT w j.val ^ 2)).card +
      (min N ((i.val + 1) * scaleT w j.val ^ 2) - i.val * scaleT w j.val ^ 2)
  have hm_bounds : ∀ (j : Fin (L + 1)) (i : Fin (levelStrips N w j.val)),
      mOf j i ≤ N ∧ mOf j i ≤ 2 * scaleT w j.val ^ 2 := by
    intro j i
    set s_i := i.val * scaleT w j.val ^ 2
    set m_L := (stripLeftColors ys cs U (scaleT w j.val) s_i).card
    set d' := min N ((i.val + 1) * scaleT w j.val ^ 2) - s_i
    have hmL_s : m_L ≤ s_i := card_stripLeftColors_le_s ys cs U _ s_i
    have hmL_t : m_L ≤ scaleT w j.val := card_stripLeftColors_le_t ys cs U _ s_i
    have ht_sq : scaleT w j.val ≤ scaleT w j.val ^ 2 := Nat.le_self_pow (by decide) _
    have hd'_le : d' ≤ scaleT w j.val ^ 2 := by
      have h1 : min N ((i.val + 1) * scaleT w j.val ^ 2) ≤ (i.val + 1) * scaleT w j.val ^ 2 :=
        min_le_right _ _
      have h2 : (i.val + 1) * scaleT w j.val ^ 2 = s_i + scaleT w j.val ^ 2 := by
        dsimp only [s_i]; ring
      omega
    have hsi_le : s_i ≤ N := by
      have hsub := levelStrips_sub_one_le (N := N) (w := w) (j := j.val) hw
      have hi_le : i.val ≤ N / scaleT w j.val ^ 2 := by have := i.isLt; omega
      exact (Nat.mul_le_mul_right _ hi_le).trans (Nat.div_mul_le_self N _)
    have hmin_le : min N ((i.val + 1) * scaleT w j.val ^ 2) ≤ N := min_le_left _ _
    change m_L + d' ≤ N ∧ m_L + d' ≤ 2 * scaleT w j.val ^ 2
    exact ⟨by omega, by omega⟩
  have hsum_m_plus_1 : ∀ j : Fin (L + 1),
      (∑ i : Fin (levelStrips N w j.val), (mOf j i + 1)) ≤ 4 * N := by
    intro j
    dsimp only [mOf]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one, hsum_d' j]
    have h1 := hsum_mL j
    have h2 : N / scaleT w j.val ≤ N := Nat.div_le_self N _
    have h3 : levelStrips N w j.val ≤ N + 1 := by
      have ha := levelStrips_sub_one_le (N := N) (w := w) (j := j.val) hw
      have hb : N / scaleT w j.val ^ 2 ≤ N := Nat.div_le_self N _
      omega
    omega
  have hsum_bitsCap : (∑ j ∈ Finset.range (L + 1), levelBitsCap L w j) ≤ 12 * w :=
    sum_levelBitsCap_le hw hN'
  have hsum_hCap_div : (∑ j ∈ Finset.range (L + 1), levelHCap useFusion L w j) ≤
      40 * digitsPerWord w B :=
    sum_levelHCap_le useFusion hw hN' hcfg
  have hsum_h_flat : (∑ j : Fin (L + 1), ∑ i : Fin (levelStrips N w j.val),
      waveletHeight B (mOf j i + 1)) ≤ 18 * N + 2 :=
    sum_waveletHeight_flat_le hw hNpos hN hB2 mOf (fun j i => (hm_bounds j i).1)
      (fun j i => (hm_bounds j i).2)
  have hstrip_le : ∀ j i,
      stripColoredDomSpace (mOf j i) w B useFusion ≤
      (2 * mOf j i * levelBitsCap L w j.val / w) +
      (if useFusion then 4 * (mOf j i / B) else 0) +
      (6 * levelHCap useFusion L w j.val * ((mOf j i + 1) / digitsPerWord w B)) +
      (6 * waveletHeight B (mOf j i + 1)) +
      2 := by
    intro j i
    have hm_lt : mOf j i + 1 < 2 ^ w := by have := (hm_bounds j i).1; omega
    have h1 := stripColoredDomSpace_le useFusion hB2 hm_lt
    have hb := bits_le_levelBitsCap hw hN (hm_bounds j i).1 (hm_bounds j i).2
    have hh := waveletHeight_le_levelHCap useFusion hw hN hcfg (hm_bounds j i).1 (hm_bounds j i).2
    have hdiv1 : 2 * mOf j i * max 1 (Nat.log 2 (mOf j i + 1) + 1) / w ≤
        2 * mOf j i * levelBitsCap L w j.val / w :=
      Nat.div_le_div_right (Nat.mul_le_mul_left _ hb)
    have hwv1 : 2 * (waveletHeight B (mOf j i + 1) *
          (3 * ((mOf j i + 1) / digitsPerWord w B) + 3)) =
        6 * waveletHeight B (mOf j i + 1) * ((mOf j i + 1) / digitsPerWord w B) +
        6 * waveletHeight B (mOf j i + 1) := by ring
    have hwv2 : 6 * waveletHeight B (mOf j i + 1) * ((mOf j i + 1) / digitsPerWord w B) ≤
        6 * levelHCap useFusion L w j.val * ((mOf j i + 1) / digitsPerWord w B) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 6 hh)
    dsimp only at h1
    split_ifs at h1 ⊢ <;> omega
  have hT1 : (∑ j : Fin (L + 1), ∑ i : Fin (levelStrips N w j.val),
      2 * mOf j i * levelBitsCap L w j.val / w) ≤ 48 * N := by
    have hlev : ∀ j : Fin (L + 1),
        (∑ i : Fin (levelStrips N w j.val), 2 * mOf j i * levelBitsCap L w j.val / w) ≤
        4 * N * levelBitsCap L w j.val / w := fun j => by
      refine (sum_div_le _ _ w).trans (Nat.div_le_div_right ?_)
      have hfac : (∑ i : Fin (levelStrips N w j.val), 2 * mOf j i * levelBitsCap L w j.val) =
          2 * (∑ i : Fin (levelStrips N w j.val), mOf j i) * levelBitsCap L w j.val := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]
      rw [hfac]
      have hm_sum : (∑ i : Fin (levelStrips N w j.val), mOf j i) ≤ 2 * N := by
        dsimp only [mOf]
        rw [Finset.sum_add_distrib, hsum_d' j]
        have := (hsum_mL j).trans (Nat.div_le_self N _)
        omega
      calc 2 * (∑ i : Fin (levelStrips N w j.val), mOf j i) * levelBitsCap L w j.val
          ≤ 2 * (2 * N) * levelBitsCap L w j.val :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hm_sum)
        _ = 4 * N * levelBitsCap L w j.val := by ring
    calc _ ≤ ∑ j : Fin (L + 1), (4 * N * levelBitsCap L w j.val / w) :=
          Finset.sum_le_sum fun j _ => hlev j
      _ ≤ (∑ j : Fin (L + 1), 4 * N * levelBitsCap L w j.val) / w := sum_div_le _ _ w
      _ = (4 * N * ∑ j ∈ Finset.range (L + 1), levelBitsCap L w j) / w := by
          rw [← Finset.mul_sum,
            Fin.sum_univ_eq_sum_range (fun j => levelBitsCap L w j) (L + 1)]
      _ ≤ (4 * N * (12 * w)) / w :=
          Nat.div_le_div_right (Nat.mul_le_mul_left _ hsum_bitsCap)
      _ = 48 * N := by
          have : 4 * N * (12 * w) = (48 * N) * w := by ring
          rw [this, Nat.mul_div_cancel _ (by omega)]
  have hT2 : (∑ j : Fin (L + 1), ∑ i : Fin (levelStrips N w j.val),
      if useFusion then 4 * (mOf j i / B) else 0) ≤ 4 * N := by
    rcases hcfg with ⟨rfl, _, _⟩ | ⟨rfl, hw24, rfl⟩
    · simp
    · simp only [↓reduceIte]
      set Lw := Nat.log 2 w
      have hL24 : 24 ≤ Lw := by
        have h1 := Nat.log_mono_right (b := 2) hw24
        rwa [Nat.log_pow (by decide : 1 < 2) 24] at h1
      set Bf := 2 ^ (Lw / 4)
      have h2L_le_B : 2 * (Lw + 1) ≤ Bf := by
        have hind : ∀ k : ℕ, 6 ≤ k → 8 * k + 8 ≤ 2 ^ k := by
          intro k hk
          induction k, hk using Nat.le_induction with
          | base => norm_num
          | succ m hm ih => rw [pow_succ]; omega
        have h1 := hind (Lw / 4) (by omega)
        have h2 : 2 * (Lw + 1) ≤ 8 * (Lw / 4) + 8 := by omega
        exact h2.trans h1
      have hlev : ∀ j : Fin (L + 1),
          (∑ i : Fin (levelStrips N w j.val), 4 * (mOf j i / Bf)) ≤ 8 * N / Bf := fun j => by
        rw [← Finset.mul_sum]
        have hm_sum : (∑ i : Fin (levelStrips N w j.val), mOf j i) ≤ 2 * N := by
          dsimp only [mOf]
          rw [Finset.sum_add_distrib, hsum_d' j]
          have := (hsum_mL j).trans (Nat.div_le_self N _)
          omega
        have h1 : (∑ i : Fin (levelStrips N w j.val), mOf j i / Bf) ≤ (2 * N) / Bf :=
          (sum_div_le _ _ Bf).trans (Nat.div_le_div_right hm_sum)
        have h2 : 4 * (2 * N / Bf) ≤ 8 * N / Bf := by
          refine (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr ?_
          calc 4 * (2 * N / Bf) * Bf = 4 * ((2 * N / Bf) * Bf) := by ring
            _ ≤ 4 * (2 * N) := Nat.mul_le_mul_left 4 (Nat.div_mul_le_self _ _)
            _ = 8 * N := by ring
        exact (Nat.mul_le_mul_left 4 h1).trans h2
      calc _ ≤ ∑ _j : Fin (L + 1), (8 * N / Bf) := Finset.sum_le_sum fun j _ => hlev j
        _ = (L + 1) * (8 * N / Bf) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        _ ≤ 4 * N := by
            have hL1 : 2 * (L + 1) ≤ Bf := by have := hLspec.1; omega
            have hmul : 2 * ((L + 1) * (8 * N / Bf)) ≤ 8 * N := by
              calc 2 * ((L + 1) * (8 * N / Bf))
                  = (2 * (L + 1)) * (8 * N / Bf) := by ring
                _ ≤ Bf * (8 * N / Bf) := Nat.mul_le_mul_right _ hL1
                _ ≤ 8 * N := Nat.mul_div_le _ _
            omega
  have hT3 : (∑ j : Fin (L + 1), ∑ i : Fin (levelStrips N w j.val),
      6 * levelHCap useFusion L w j.val * ((mOf j i + 1) / digitsPerWord w B)) ≤ 960 * N := by
    set S₂ := digitsPerWord w B
    have hS2_pos : 0 < S₂ := by
      dsimp only [S₂]; rw [digitsPerWord_eq]; exact lt_of_lt_of_le (by decide) (le_max_left 1 _)
    have hlev : ∀ j : Fin (L + 1),
        (∑ i : Fin (levelStrips N w j.val), 6 * levelHCap useFusion L w j.val *
          ((mOf j i + 1) / S₂)) ≤
        24 * N * levelHCap useFusion L w j.val / S₂ := fun j => by
      rw [← Finset.mul_sum]
      have h1 : (∑ i : Fin (levelStrips N w j.val), (mOf j i + 1) / S₂) ≤ (4 * N) / S₂ :=
        (sum_div_le _ _ S₂).trans (Nat.div_le_div_right (hsum_m_plus_1 j))
      refine (Nat.mul_le_mul_left _ h1).trans ?_
      refine (Nat.le_div_iff_mul_le hS2_pos).mpr ?_
      calc 6 * levelHCap useFusion L w j.val * (4 * N / S₂) * S₂
          = 6 * levelHCap useFusion L w j.val * ((4 * N / S₂) * S₂) := by ring
        _ ≤ 6 * levelHCap useFusion L w j.val * (4 * N) :=
          Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
        _ = 24 * N * levelHCap useFusion L w j.val := by ring
    calc _ ≤ ∑ j : Fin (L + 1), (24 * N * levelHCap useFusion L w j.val / S₂) :=
          Finset.sum_le_sum fun j _ => hlev j
      _ ≤ (∑ j : Fin (L + 1), 24 * N * levelHCap useFusion L w j.val) / S₂ := sum_div_le _ _ S₂
      _ = (24 * N * ∑ j ∈ Finset.range (L + 1), levelHCap useFusion L w j) / S₂ := by
          rw [← Finset.mul_sum,
            Fin.sum_univ_eq_sum_range (fun j => levelHCap useFusion L w j) (L + 1)]
      _ ≤ (24 * N * (40 * S₂)) / S₂ :=
          Nat.div_le_div_right (Nat.mul_le_mul_left _ hsum_hCap_div)
      _ = 960 * N := by
          have : 24 * N * (40 * S₂) = (960 * N) * S₂ := by ring
          rw [this, Nat.mul_div_cancel _ hS2_pos]
  have hT4 : (∑ j : Fin (L + 1), ∑ i : Fin (levelStrips N w j.val),
      6 * waveletHeight B (mOf j i + 1)) ≤ 108 * N + 12 := by
    have : ∀ j : Fin (L + 1),
        (∑ i : Fin (levelStrips N w j.val), 6 * waveletHeight B (mOf j i + 1)) =
        6 * ∑ i : Fin (levelStrips N w j.val), waveletHeight B (mOf j i + 1) :=
      fun j => (Finset.mul_sum _ _ _).symm
    simp_rw [this, ← Finset.mul_sum]
    omega
  have hT5 : (∑ j : Fin (L + 1), ∑ _i : Fin (levelStrips N w j.val), (2 : ℕ)) ≤ 4 * N + 2 := by
    have hrew : (∑ j : Fin (L + 1), ∑ _i : Fin (levelStrips N w j.val), (2 : ℕ)) =
        2 * ∑ j ∈ Finset.range (L + 1), levelStrips N w j := by
      rw [Fin.sum_univ_eq_sum_range (fun j => ∑ _i : Fin (levelStrips N w j), (2 : ℕ)) (L + 1),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
    rw [hrew]
    omega
  have hsum_payload : (∑ j : Fin (L + 1), ∑ i : Fin (levelStrips N w j.val),
      stripColoredDomSpace (mOf j i) w B useFusion) ≤ 1160 * N + 20 := by
    calc (∑ j : Fin (L + 1), ∑ i : Fin (levelStrips N w j.val),
            stripColoredDomSpace (mOf j i) w B useFusion)
        ≤ ∑ j : Fin (L + 1), ∑ i : Fin (levelStrips N w j.val),
            ((2 * mOf j i * levelBitsCap L w j.val / w) +
              (if useFusion then 4 * (mOf j i / B) else 0) +
              (6 * levelHCap useFusion L w j.val * ((mOf j i + 1) / digitsPerWord w B)) +
              (6 * waveletHeight B (mOf j i + 1)) + 2) :=
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => hstrip_le j i
      _ = (∑ j : Fin (L + 1), ∑ i : Fin (levelStrips N w j.val),
            2 * mOf j i * levelBitsCap L w j.val / w) +
          (∑ j : Fin (L + 1), ∑ i : Fin (levelStrips N w j.val),
            if useFusion then 4 * (mOf j i / B) else 0) +
          (∑ j : Fin (L + 1), ∑ i : Fin (levelStrips N w j.val),
            6 * levelHCap useFusion L w j.val * ((mOf j i + 1) / digitsPerWord w B)) +
          (∑ j : Fin (L + 1), ∑ i : Fin (levelStrips N w j.val),
            6 * waveletHeight B (mOf j i + 1)) +
          (∑ j : Fin (L + 1), ∑ _i : Fin (levelStrips N w j.val), (2 : ℕ)) := by
          simp only [Finset.sum_add_distrib]
      _ ≤ 1160 * N + 20 := by omega
  have hsplit_chunk : (∑ j : Fin (L + 1), ∑ i : Fin (levelStrips N w j.val), stripChunk j i) =
      (∑ j : Fin (L + 1), ∑ i : Fin (levelStrips N w j.val),
        (stripLeftColors ys cs U (scaleT w j.val) (i.val * scaleT w j.val ^ 2)).card) +
      (∑ j : Fin (L + 1), ∑ i : Fin (levelStrips N w j.val),
        stripColoredDomSpace (mOf j i) w B useFusion) := by
    simp only [stripChunk, mOf, Finset.sum_add_distrib]
  rw [hsplit_chunk]
  omega

end Papers.arxiv_2601_09489
