module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Dasdan, "Bounds on Longest Simple
   Cycles in Weighted Directed Graphs via Optimum Cycle Means", arXiv:2601.00094,
   https://arxiv.org/abs/2601.00094. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_00094.Defs
public import Papers.arxiv_2601_00094.OptimumMeans

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Longest Simple Cycle Bounds and Weight Shifting

This module formalizes Sections 6 and 7 of `arXiv:2601.00094` (Ali Dasdan, *Bounds on Longest
Simple Cycles in Weighted Directed Graphs via Optimum Cycle Means*) under standard Lean axioms.

## Main results

* `Papers.arxiv_2601_00094.lem_longest_mean_bounds_mean`, `lem_longest_mean_bounds_weight`
  (Lemma 6.1, `lem:longest-mean-bounds`): `λ_min ≤ λ(L) ≤ λ_max` and
  `|L| λ_min ≤ w(L) ≤ |L| λ_max` (proved for any simple cycle `L`, hence any max-weight or
  max-length cycle).
* `Papers.arxiv_2601_00094.cor_sign_conditions_pos_min`, `cor_sign_conditions_neg_max`,
  `cor_sign_conditions_zero_min`, `cor_sign_conditions_zero_max_weight`,
  `cor_sign_conditions_zero_max_length` (Corollary 6.1, `cor:sign-conditions`, with sharp
  `w(L_l) ≤ 0` for max-length cycles when `λ_max = 0`; see `Witnesses.lean` for the
  counterexample to `w(L_l) = 0`).
* `Papers.arxiv_2601_00094.lem_mean_domination` (Lemma 7.1, `lem:mean_domination`):
  `λ_max ≥ 0 → λ(L_w) ≥ λ(L_l)`.
* `Papers.arxiv_2601_00094.lem_max_weight_key` (Lemma 7.2, `lem:max-weight-key`):
  `λ_max * (|L_w| - |C_max|) ≥ 0`.
* `Papers.arxiv_2601_00094.thm_max_weight_pos`, `thm_max_weight_pos_strong`,
  `thm_max_weight_neg`, `thm_max_weight_zero` (Theorem 7.1, `thm:max-weight`, with the sharp
  reversed weight inequality `w(L_w) ≥ (min_{C ∈ 𝒞_max} |C|) λ_max` when `λ_max < 0`; see
  `Witnesses.lean` for the counterexample to the opposite direction).
* `Papers.arxiv_2601_00094.lem_max_length_key` (Lemma 7.3, `lem:max-length-key`),
  `thm_max_length_pos`, `thm_max_length_zero` (Theorem 7.2, `thm:max-length`),
  `cor_max_length_length_bound` (Corollary 7.1, `cor:max-length-length-bound`), and
  `rem_weight_shift` (Remark 1, `rem:weight-shift`).
-/

public section

namespace Papers.arxiv_2601_00094

open TauCeti

section LongestBasics

variable {V : Type*} {D : Digraph V} {w : Assignment D.AdjHom ℝ}

/-- Trivial edge-weight bounds (`main.tex:269`): for any simple cycle `L` (in particular any
max-weight or max-length cycle), `|L| w_min ≤ w(L) ≤ |L| w_max`. -/
theorem longest_trivial_edge_weight_bounds [Finite V] (L : SimpleCycle D) :
    (L.length : ℝ) * minEdgeWeight D w ≤ L.weight w ∧
    L.weight w ≤ (L.length : ℝ) * maxEdgeWeight D w := by
  obtain ⟨h1, h2, h3, h4⟩ := lem_basic_bounds_weight (w := w) L
  exact ⟨le_trans h1 h2, le_trans h3 h4⟩

/-- **Lemma 6.1 (`lem:longest-mean-bounds`, `eq:longest1`, `main.tex:277`)**: for any simple cycle
`L` (in particular any max-weight or max-length cycle), `λ_min ≤ λ(L) ≤ λ_max`. -/
theorem lem_longest_mean_bounds_mean [Finite V] (L : SimpleCycle D) :
    minCycleMean D w ≤ L.mean w ∧ L.mean w ≤ maxCycleMean D w :=
  ⟨minCycleMean_le L, le_maxCycleMean L⟩

/-- **Lemma 6.1 (`lem:longest-mean-bounds`, `eq:longest2`, `main.tex:282`)**: for any simple cycle
`L` (in particular any max-weight or max-length cycle), `|L| λ_min ≤ w(L) ≤ |L| λ_max`. -/
theorem lem_longest_mean_bounds_weight [Finite V] (L : SimpleCycle D) :
    (L.length : ℝ) * minCycleMean D w ≤ L.weight w ∧
    L.weight w ≤ (L.length : ℝ) * maxCycleMean D w := by
  obtain ⟨_, h2, h3, _⟩ := lem_basic_bounds_weight (w := w) L
  exact ⟨h2, h3⟩

/-- **Corollary 6.1(1) (`cor:sign-conditions`, `main.tex:297`)**:
`λ_min > 0 → w(L) > 0` for any simple cycle `L` (in particular max-weight or max-length). -/
theorem cor_sign_conditions_pos_min [Finite V] (L : SimpleCycle D)
    (hpos : 0 < minCycleMean D w) :
    0 < L.weight w := by
  have h1 := (lem_longest_mean_bounds_weight (w := w) L).1
  have hmul : 0 < (L.length : ℝ) * minCycleMean D w := mul_pos L.length_cast_pos hpos
  linarith

/-- **Corollary 6.1(2) (`cor:sign-conditions`, `main.tex:298`)**:
`λ_max < 0 → w(L) < 0` for any simple cycle `L` (in particular max-weight or max-length). -/
theorem cor_sign_conditions_neg_max [Finite V] (L : SimpleCycle D)
    (hneg : maxCycleMean D w < 0) :
    L.weight w < 0 := by
  have h2 := (lem_longest_mean_bounds_weight (w := w) L).2
  have hmul : (L.length : ℝ) * maxCycleMean D w < 0 :=
    mul_neg_of_pos_of_neg L.length_cast_pos hneg
  linarith

/-- **Corollary 6.1(3) (`cor:sign-conditions`, `main.tex:299`)**:
`λ_min = 0 → w(L) ≥ 0` for any simple cycle `L` (in particular max-weight or max-length). -/
theorem cor_sign_conditions_zero_min [Finite V] (L : SimpleCycle D)
    (hzero : minCycleMean D w = 0) :
    0 ≤ L.weight w := by
  have h1 := (lem_longest_mean_bounds_weight (w := w) L).1
  rw [hzero, mul_zero] at h1
  exact h1

/-- **Corollary 6.1(4) (`cor:sign-conditions`, `main.tex:300`, max-weight case)**:
`λ_max = 0 → w(L_w) = 0` for any max-weight cycle `L_w`. -/
theorem cor_sign_conditions_zero_max_weight [Finite V] {Lw : SimpleCycle D}
    (hLw : IsMaxWeightCycle D w Lw) (hzero : maxCycleMean D w = 0) :
    Lw.weight w = 0 := by
  obtain ⟨cmax, hcmax⟩ := exists_maxCriticalCycle (w := w) ⟨Lw⟩
  have hle : Lw.weight w ≤ 0 := by
    have h2 := (lem_basic_bounds_weight (w := w) Lw).2.2.1
    rw [hzero, mul_zero] at h2
    exact h2
  have hge : 0 ≤ Lw.weight w := by
    have hc0 : cmax.weight w = 0 := by
      rw [hcmax.weight_eq, hzero, mul_zero]
    rw [← hc0]
    exact (isMaxWeightCycle_iff.mp hLw) cmax
  exact le_antisymm hle hge

/-- **Corollary 6.1(4) (`cor:sign-conditions`, `main.tex:300`, sharp max-length bound)**:
for any simple cycle `L` (in particular a max-length cycle `L_l`), `λ_max = 0` yields `w(L) ≤ 0`
(equality can fail strictly for `L_l`; see `counterexample_cor_sign_conditions_maxLength` in
`Witnesses.lean`). -/
theorem cor_sign_conditions_zero_max_length [Finite V] (Ll : SimpleCycle D)
    (hzero : maxCycleMean D w = 0) :
    Ll.weight w ≤ 0 := by
  have h2 := (lem_longest_mean_bounds_weight (w := w) Ll).2
  rw [hzero, mul_zero] at h2
  exact h2

end LongestBasics

section LongestExtensions

variable {V : Type*} {D : Digraph V} {w : Assignment D.AdjHom ℝ}

/-- **Lemma 7.1 (`lem:mean_domination`, `main.tex:309-330`)**: if `λ_max ≥ 0`, the cycle mean of a
max-weight cycle `L_w` dominates that of a max-length cycle `L_l`: `λ(L_l) ≤ λ(L_w)`. -/
theorem lem_mean_domination [Finite V] {Lw Ll : SimpleCycle D}
    (hLw : IsMaxWeightCycle D w Lw) (hLl : IsMaxLengthCycle D Ll)
    (hnonneg : 0 ≤ maxCycleMean D w) :
    Ll.mean w ≤ Lw.mean w := by
  rcases eq_or_lt_of_le hnonneg with hzero | hpos
  · have h0 : maxCycleMean D w = 0 := hzero.symm
    have hwt : Lw.weight w = 0 := cor_sign_conditions_zero_max_weight hLw h0
    have hLw_mean : Lw.mean w = 0 := by
      apply mul_left_cancel₀ Lw.length_cast_ne_zero
      rw [← Lw.weight_eq_length_mul_mean w, hwt, mul_zero]
    rw [hLw_mean, ← h0]
    exact le_maxCycleMean Ll
  · obtain ⟨cmax, hcmax⟩ := exists_maxCriticalCycle (w := w) ⟨Lw⟩
    have hcmax_pos : 0 < cmax.weight w := by
      rw [hcmax.weight_eq]
      exact mul_pos cmax.length_cast_pos hpos
    have hLw_pos : 0 < Lw.weight w := lt_of_lt_of_le hcmax_pos ((isMaxWeightCycle_iff.mp hLw) cmax)
    have hLw_mean_pos : 0 < Lw.mean w := by
      rw [Lw.lt_mean_iff w 0, mul_zero]
      exact hLw_pos
    by_cases hLl_wt : Ll.weight w ≤ 0
    · have hLl_mean_le : Ll.mean w ≤ 0 := by
        rw [Ll.mean_le_iff w 0, mul_zero]
        exact hLl_wt
      exact le_of_lt (lt_of_le_of_lt hLl_mean_le hLw_mean_pos)
    · push Not at hLl_wt
      have hwt_le : Ll.weight w ≤ Lw.weight w := (isMaxWeightCycle_iff.mp hLw) Ll
      have hlen_le : (Lw.length : ℝ) ≤ (Ll.length : ℝ) :=
        Nat.cast_le.mpr ((isMaxLengthCycle_iff.mp hLl) Lw)
      have h1 : Ll.weight w / (Ll.length : ℝ) ≤ Ll.weight w / (Lw.length : ℝ) :=
        div_le_div_of_nonneg_left (le_of_lt hLl_wt) Lw.length_cast_pos hlen_le
      have h2 : Ll.weight w / (Lw.length : ℝ) ≤ Lw.weight w / (Lw.length : ℝ) :=
        div_le_div_of_nonneg_right hwt_le (le_of_lt Lw.length_cast_pos)
      have hLl_eq : Ll.mean w = Ll.weight w / (Ll.length : ℝ) := by
        apply mul_left_cancel₀ Ll.length_cast_ne_zero
        rw [← Ll.weight_eq_length_mul_mean w, mul_div_cancel₀ _ Ll.length_cast_ne_zero]
      have hLw_eq : Lw.mean w = Lw.weight w / (Lw.length : ℝ) := by
        apply mul_left_cancel₀ Lw.length_cast_ne_zero
        rw [← Lw.weight_eq_length_mul_mean w, mul_div_cancel₀ _ Lw.length_cast_ne_zero]
      rw [hLl_eq, hLw_eq]
      exact le_trans h1 h2

/-- **Lemma 7.2 (`lem:max-weight-key`, `main.tex:344-355`)**: for any max-weight cycle `L_w` and
any max-critical cycle `C_max`, `λ_max * (|L_w| - |C_max|) ≥ 0`. -/
theorem lem_max_weight_key [Finite V] {Lw cmax : SimpleCycle D}
    (hLw : IsMaxWeightCycle D w Lw) (hcmax : IsMaxCriticalCycle D w cmax) :
    0 ≤ maxCycleMean D w * ((Lw.length : ℝ) - (cmax.length : ℝ)) := by
  have h1 : (cmax.length : ℝ) * maxCycleMean D w ≤ Lw.weight w := by
    rw [← hcmax.weight_eq]
    exact (isMaxWeightCycle_iff.mp hLw) cmax
  have h2 : Lw.weight w ≤ (Lw.length : ℝ) * maxCycleMean D w :=
    (lem_basic_bounds_weight (w := w) Lw).2.2.1
  linarith

/-- Stronger weight bound for max-weight cycles: unconditionally,
`w(L_w) ≥ (max_{C ∈ 𝒞_max} |C|) * λ_max`. -/
theorem thm_max_weight_pos_strong [Finite V] {Lw : SimpleCycle D}
    (hLw : IsMaxWeightCycle D w Lw) :
    (maxCritMaxLength D w : ℝ) * maxCycleMean D w ≤ Lw.weight w := by
  obtain ⟨cmax, hcmax, hlen⟩ := exists_eq_maxCritMaxLength (w := w) ⟨Lw⟩
  rw [← hlen, ← hcmax.weight_eq]
  exact (isMaxWeightCycle_iff.mp hLw) cmax

/-- **Theorem 7.1(1) (`thm:max-weight`, `main.tex:362-365`)**: if `λ_max > 0`, then
`|L_w| ≥ max_{C ∈ 𝒞_max} |C|` and `w(L_w) ≥ (max_{C ∈ 𝒞_max} |C|) * λ_min`. -/
theorem thm_max_weight_pos [Finite V] {Lw : SimpleCycle D}
    (hLw : IsMaxWeightCycle D w Lw) (hpos : 0 < maxCycleMean D w) :
    maxCritMaxLength D w ≤ Lw.length ∧
    (maxCritMaxLength D w : ℝ) * minCycleMean D w ≤ Lw.weight w := by
  obtain ⟨cmax, hcmax, hlen⟩ := exists_eq_maxCritMaxLength (w := w) ⟨Lw⟩
  have hkey := lem_max_weight_key hLw hcmax
  have hdiff : 0 ≤ (Lw.length : ℝ) - (cmax.length : ℝ) :=
    nonneg_of_mul_nonneg_right hkey hpos
  have hlen_le : maxCritMaxLength D w ≤ Lw.length := by
    rw [← hlen]
    exact (Nat.cast_le (α := ℝ)).mp (by linarith)
  have hwt_le : (maxCritMaxLength D w : ℝ) * minCycleMean D w ≤ Lw.weight w := by
    have hmin_le : minCycleMean D w ≤ maxCycleMean D w := minCycleMean_le_maxCycleMean ⟨Lw⟩
    have hmul : (maxCritMaxLength D w : ℝ) * minCycleMean D w ≤
        (maxCritMaxLength D w : ℝ) * maxCycleMean D w :=
      mul_le_mul_of_nonneg_left hmin_le (Nat.cast_nonneg _)
    exact le_trans hmul (thm_max_weight_pos_strong hLw)
  exact ⟨hlen_le, hwt_le⟩

/-- **Theorem 7.1(2) (`thm:max-weight`, `main.tex:366-369`, sharp weight direction)**:
if `λ_max < 0`, then `|L_w| ≤ min_{C ∈ 𝒞_max} |C|` and
`w(L_w) ≥ (min_{C ∈ 𝒞_max} |C|) * λ_max` (the reversed direction `≤` in the source is refuted by
`counterexample_thm_maxWeight_neg_weight` in `Witnesses.lean`). -/
theorem thm_max_weight_neg [Finite V] {Lw : SimpleCycle D}
    (hLw : IsMaxWeightCycle D w Lw) (hneg : maxCycleMean D w < 0) :
    Lw.length ≤ maxCritMinLength D w ∧
    (maxCritMinLength D w : ℝ) * maxCycleMean D w ≤ Lw.weight w := by
  obtain ⟨cmax, hcmax, hlen⟩ := exists_eq_maxCritMinLength (w := w) ⟨Lw⟩
  have hkey := lem_max_weight_key hLw hcmax
  have hdiff : (Lw.length : ℝ) - (cmax.length : ℝ) ≤ 0 :=
    nonpos_of_mul_nonneg_right hkey hneg
  have hlen_le : Lw.length ≤ maxCritMinLength D w := by
    rw [← hlen]
    exact (Nat.cast_le (α := ℝ)).mp (by linarith)
  have hwt_ge : (maxCritMinLength D w : ℝ) * maxCycleMean D w ≤ Lw.weight w := by
    rw [← hlen, ← hcmax.weight_eq]
    exact (isMaxWeightCycle_iff.mp hLw) cmax
  exact ⟨hlen_le, hwt_ge⟩

/-- **Theorem 7.1(3) (`thm:max-weight`, `main.tex:370`)**: if `λ_max = 0`, then `w(L_w) = 0`. -/
theorem thm_max_weight_zero [Finite V] {Lw : SimpleCycle D}
    (hLw : IsMaxWeightCycle D w Lw) (hzero : maxCycleMean D w = 0) :
    Lw.weight w = 0 :=
  cor_sign_conditions_zero_max_weight hLw hzero

/-- **Lemma 7.3 (`lem:max-length-key`, `main.tex:404-412`)**: for any simple cycle `L` (in
particular a max-length cycle `L_l`) and any min-critical cycle `C_min`,
`w(C_min) * |L| / |C_min| = |L| * λ_min ≤ w(L)`. -/
theorem lem_max_length_key [Finite V] (Ll : SimpleCycle D) {cmin : SimpleCycle D}
    (hcmin : IsMinCriticalCycle D w cmin) :
    cmin.weight w * (Ll.length : ℝ) / (cmin.length : ℝ) =
      (Ll.length : ℝ) * minCycleMean D w ∧
    (Ll.length : ℝ) * minCycleMean D w ≤ Ll.weight w := by
  refine ⟨?_, (lem_longest_mean_bounds_weight (w := w) Ll).1⟩
  rw [hcmin.weight_eq, mul_assoc, mul_div_cancel_left₀ _ cmin.length_cast_ne_zero, mul_comm]

/-- **Theorem 7.2(1) (`thm:max-length`, `main.tex:419-420`)**: if `λ_min > 0`, then
`w(L_l) ≥ max_{C ∈ 𝒞_min} w(C)`. -/
theorem thm_max_length_pos [Finite V] {Ll : SimpleCycle D}
    (hLl : IsMaxLengthCycle D Ll) (hpos : 0 < minCycleMean D w) :
    minCritMaxWeight D w ≤ Ll.weight w := by
  obtain ⟨cmin, hcmin, hwt⟩ := exists_eq_minCritMaxWeight (w := w) ⟨Ll⟩
  rw [← hwt, hcmin.weight_eq]
  have hlen : (cmin.length : ℝ) ≤ (Ll.length : ℝ) :=
    Nat.cast_le.mpr ((isMaxLengthCycle_iff.mp hLl) cmin)
  have hmul : (cmin.length : ℝ) * minCycleMean D w ≤ (Ll.length : ℝ) * minCycleMean D w :=
    mul_le_mul_of_nonneg_right hlen (le_of_lt hpos)
  exact le_trans hmul (lem_max_length_key Ll hcmin).2

/-- **Theorem 7.2(3) (`thm:max-length`, `main.tex:425-426`)**: if `λ_min = 0`, then
`w(L_l) ≥ 0` (see also `lem_longest_mean_bounds_weight` for Case 2 `λ_min < 0`). -/
theorem thm_max_length_zero [Finite V] (Ll : SimpleCycle D)
    (hzero : minCycleMean D w = 0) :
    0 ≤ Ll.weight w :=
  cor_sign_conditions_zero_min Ll hzero

/-- **Corollary 7.1 (`cor:max-length-length-bound`, `main.tex:446-459`)**: if `λ_min > 0`, then
`|L_l| ≥ (max_{C ∈ 𝒞_min} w(C)) / λ_max`. -/
theorem cor_max_length_length_bound [Finite V] {Ll : SimpleCycle D}
    (hLl : IsMaxLengthCycle D Ll) (hpos : 0 < minCycleMean D w) :
    minCritMaxWeight D w / maxCycleMean D w ≤ (Ll.length : ℝ) := by
  have hmax_pos : 0 < maxCycleMean D w :=
    lt_of_lt_of_le hpos (minCycleMean_le_maxCycleMean ⟨Ll⟩)
  rw [div_le_iff₀ hmax_pos]
  exact le_trans (thm_max_length_pos hLl hpos) (lem_longest_mean_bounds_weight (w := w) Ll).2

/-- Shifting all edge weights by `-k` shifts `λ_min` by `-k`. -/
theorem minCycleMean_shiftWeight [Finite V] (hC : Nonempty (SimpleCycle D)) (k : ℝ) :
    minCycleMean D (shiftWeight w k) = minCycleMean D w - k := by
  apply le_antisymm
  · obtain ⟨c, hc⟩ := exists_minCriticalCycle (w := w) hC
    calc
      minCycleMean D (shiftWeight w k) ≤ c.mean (shiftWeight w k) := minCycleMean_le c
      _ = c.mean w - k := c.mean_shiftWeight w k
      _ = minCycleMean D w - k := by rw [isMinCriticalCycle_iff.mp hc]
  · refine le_minCycleMean hC fun c ↦ ?_
    rw [c.mean_shiftWeight w k]
    linarith [minCycleMean_le (w := w) c]

/-- Shifting all edge weights by `-k` shifts `λ_max` by `-k`. -/
theorem maxCycleMean_shiftWeight [Finite V] (hC : Nonempty (SimpleCycle D)) (k : ℝ) :
    maxCycleMean D (shiftWeight w k) = maxCycleMean D w - k := by
  apply le_antisymm
  · refine maxCycleMean_le hC fun c ↦ ?_
    rw [c.mean_shiftWeight w k]
    linarith [le_maxCycleMean (w := w) c]
  · obtain ⟨c, hc⟩ := exists_maxCriticalCycle (w := w) hC
    calc
      maxCycleMean D w - k = c.mean w - k := by rw [isMaxCriticalCycle_iff.mp hc]
      _ = c.mean (shiftWeight w k) := (c.mean_shiftWeight w k).symm
      _ ≤ maxCycleMean D (shiftWeight w k) := le_maxCycleMean c

/-- **Remark 1 (`rem:weight-shift`, `main.tex:461-476`)**: subtracting `λ_min` from every edge
weight yields `w' = shiftWeight w λ_min` with `λ'_min = 0`, `λ'_max = λ_max - λ_min`, zero weight
on all min-critical cycles (`w'(C_min) = 0`), and `w'(L) ≥ 0 ↔ w(L) ≥ |L| λ_min` for every simple
cycle `L`. -/
theorem rem_weight_shift [Finite V] (hC : Nonempty (SimpleCycle D)) :
    let w' := shiftWeight w (minCycleMean D w)
    minCycleMean D w' = 0 ∧
    maxCycleMean D w' = maxCycleMean D w - minCycleMean D w ∧
    (∀ c : SimpleCycle D, IsMinCriticalCycle D w c → c.weight w' = 0) ∧
    (∀ L : SimpleCycle D,
      (0 ≤ L.weight w' ↔ (L.length : ℝ) * minCycleMean D w ≤ L.weight w)) := by
  intro w'
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [w']
    rw [minCycleMean_shiftWeight hC, sub_self]
  · dsimp only [w']
    exact maxCycleMean_shiftWeight hC _
  · intro c hc
    dsimp only [w']
    rw [c.weight_shiftWeight, hc.weight_eq, sub_self]
  · intro L
    dsimp only [w']
    rw [L.weight_shiftWeight]
    exact sub_nonneg

end LongestExtensions

end Papers.arxiv_2601_00094
