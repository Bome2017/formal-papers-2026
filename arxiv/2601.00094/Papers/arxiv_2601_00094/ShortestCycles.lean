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

import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Shortest Simple Cycle Bounds

This module formalizes Section 8 (`sec:shortest-results`) of `arXiv:2601.00094` (Ali Dasdan,
*Bounds on Longest Simple Cycles in Weighted Directed Graphs via Optimum Cycle Means*) under
standard Lean axioms.

## Main results

* `Papers.arxiv_2601_00094.lem_shortest_mean_bounds` (Lemma 8.1, `lem:shortest-mean-bounds`):
  `|S| λ_min ≤ w(S) ≤ |S| λ_max` (proved for any simple cycle `S`, hence any min-weight or
  min-length cycle).
* `Papers.arxiv_2601_00094.lem_min_weight_key` (Lemma 8.2, `lem:min-weight-key`):
  `w(C_min) * (|C_min| - |S_w|) ≥ 0`.
* `Papers.arxiv_2601_00094.thm_min_weight_pos`, `thm_min_weight_neg`, `thm_min_weight_zero`
  (Theorem 8.1, `thm:min-weight`).
* `Papers.arxiv_2601_00094.lem_min_length_key_uncond`, `lem_min_length_key_of_nonneg`
  (Lemma 8.3, `lem:min-length-key`, showing the unconditional algebraic dual and the exact
  `w(S_l) ≤ min_{C ∈ 𝒞_max} w(C)` bound when `λ_max ≥ 0`; see `Witnesses.lean` for the
  counterexample when `λ_max < 0`).
* `Papers.arxiv_2601_00094.thm_minlength_bounds_pos`,
  `thm_minlength_bounds_neg_of_max_nonneg`, `thm_minlength_bounds_neg_uncond`,
  `thm_minlength_bounds_zero` (Theorem 8.2, `thm:minlength-bounds`, with counterexample for
  case 2 when `λ_max < 0` in `Witnesses.lean`).
-/

public section

namespace Papers.arxiv_2601_00094

open TauCeti

section ShortestCycles

variable {V : Type*} {D : Digraph V} {w : Assignment D.AdjHom ℝ}

/-- **Lemma 8.1 (`lem:shortest-mean-bounds`, `main.tex:494-500`)**: for any simple cycle `S`
(in particular any min-weight or min-length cycle), `|S| λ_min ≤ w(S) ≤ |S| λ_max`. -/
theorem lem_shortest_mean_bounds [Finite V] (S : SimpleCycle D) :
    (S.length : ℝ) * minCycleMean D w ≤ S.weight w ∧
    S.weight w ≤ (S.length : ℝ) * maxCycleMean D w := by
  obtain ⟨_, h2, h3, _⟩ := lem_basic_bounds_weight (w := w) S
  exact ⟨h2, h3⟩

/-- **Lemma 8.2 (`lem:min-weight-key`, `main.tex:509-512`)**: for any min-weight cycle `S_w` and
any min-critical cycle `C_min`, `w(C_min) * (|C_min| - |S_w|) ≥ 0`. -/
theorem lem_min_weight_key [Finite V] {Sw cmin : SimpleCycle D}
    (hSw : IsMinWeightCycle D w Sw) (hcmin : IsMinCriticalCycle D w cmin) :
    0 ≤ cmin.weight w * ((cmin.length : ℝ) - (Sw.length : ℝ)) := by
  have h1 : (Sw.length : ℝ) * minCycleMean D w ≤ Sw.weight w :=
    (lem_basic_bounds_weight (w := w) Sw).2.1
  have h2 : Sw.weight w ≤ (cmin.length : ℝ) * minCycleMean D w := by
    rw [← hcmin.weight_eq]
    exact (isMinWeightCycle_iff.mp hSw) cmin
  have hlam : 0 ≤ minCycleMean D w * ((cmin.length : ℝ) - (Sw.length : ℝ)) := by linarith
  rw [hcmin.weight_eq, mul_assoc]
  exact mul_nonneg (le_of_lt cmin.length_cast_pos) hlam

/-- Unconditional upper bound on `w(S_w)` in terms of `min_{C ∈ 𝒞_min} |C|` and `λ_max`. -/
private theorem min_weight_le_minCritMinLength_mul_maxCycleMean [Finite V] {Sw : SimpleCycle D}
    (hSw : IsMinWeightCycle D w Sw) :
    Sw.weight w ≤ (minCritMinLength D w : ℝ) * maxCycleMean D w := by
  obtain ⟨cmin, hcmin, hlen⟩ := exists_eq_minCritMinLength (w := w) ⟨Sw⟩
  have h1 : Sw.weight w ≤ cmin.weight w := (isMinWeightCycle_iff.mp hSw) cmin
  have h2 : cmin.weight w ≤ (cmin.length : ℝ) * maxCycleMean D w := by
    rw [hcmin.weight_eq]
    exact mul_le_mul_of_nonneg_left (minCycleMean_le_maxCycleMean ⟨Sw⟩) (Nat.cast_nonneg _)
  rw [← hlen]
  exact le_trans h1 h2

/-- **Theorem 8.1(1) (`thm:min-weight`, `main.tex:519-522`)**: if `λ_min > 0`, then
`|S_w| ≤ min_{C ∈ 𝒞_min} |C|` and `w(S_w) ≤ (min_{C ∈ 𝒞_min} |C|) * λ_max`. -/
theorem thm_min_weight_pos [Finite V] {Sw : SimpleCycle D}
    (hSw : IsMinWeightCycle D w Sw) (hpos : 0 < minCycleMean D w) :
    Sw.length ≤ minCritMinLength D w ∧
    Sw.weight w ≤ (minCritMinLength D w : ℝ) * maxCycleMean D w := by
  obtain ⟨cmin, hcmin, hlen⟩ := exists_eq_minCritMinLength (w := w) ⟨Sw⟩
  have hcmin_pos : 0 < cmin.weight w := by
    rw [hcmin.weight_eq]
    exact mul_pos cmin.length_cast_pos hpos
  have hdiff : 0 ≤ (cmin.length : ℝ) - (Sw.length : ℝ) :=
    nonneg_of_mul_nonneg_right (lem_min_weight_key hSw hcmin) hcmin_pos
  have hlen_le : Sw.length ≤ minCritMinLength D w := by
    rw [← hlen]
    exact (Nat.cast_le (α := ℝ)).mp (by linarith)
  exact ⟨hlen_le, min_weight_le_minCritMinLength_mul_maxCycleMean hSw⟩

/-- **Theorem 8.1(2) (`thm:min-weight`, `main.tex:523-526`)**: if `λ_min < 0`, then
`|S_w| ≥ max_{C ∈ 𝒞_min} |C|` and `w(S_w) ≤ (min_{C ∈ 𝒞_min} |C|) * λ_max`. -/
theorem thm_min_weight_neg [Finite V] {Sw : SimpleCycle D}
    (hSw : IsMinWeightCycle D w Sw) (hneg : minCycleMean D w < 0) :
    minCritMaxLength D w ≤ Sw.length ∧
    Sw.weight w ≤ (minCritMinLength D w : ℝ) * maxCycleMean D w := by
  obtain ⟨cmin, hcmin, hlen⟩ := exists_eq_minCritMaxLength (w := w) ⟨Sw⟩
  have hcmin_neg : cmin.weight w < 0 := by
    rw [hcmin.weight_eq]
    exact mul_neg_of_pos_of_neg cmin.length_cast_pos hneg
  have hdiff : (cmin.length : ℝ) - (Sw.length : ℝ) ≤ 0 :=
    nonpos_of_mul_nonneg_right (lem_min_weight_key hSw hcmin) hcmin_neg
  have hlen_ge : minCritMaxLength D w ≤ Sw.length := by
    rw [← hlen]
    exact (Nat.cast_le (α := ℝ)).mp (by linarith)
  exact ⟨hlen_ge, min_weight_le_minCritMinLength_mul_maxCycleMean hSw⟩

/-- **Theorem 8.1(3) (`thm:min-weight`, `main.tex:527`)**: if `λ_min = 0`, then `w(S_w) = 0`. -/
theorem thm_min_weight_zero [Finite V] {Sw : SimpleCycle D}
    (hSw : IsMinWeightCycle D w Sw) (hzero : minCycleMean D w = 0) :
    Sw.weight w = 0 := by
  obtain ⟨cmin, hcmin⟩ := exists_minCriticalCycle (w := w) ⟨Sw⟩
  have hge : 0 ≤ Sw.weight w := by
    have h1 := (lem_basic_bounds_weight (w := w) Sw).2.1
    rw [hzero, mul_zero] at h1
    exact h1
  have hle : Sw.weight w ≤ 0 := by
    have hc0 : cmin.weight w = 0 := by
      rw [hcmin.weight_eq, hzero, mul_zero]
    rw [← hc0]
    exact (isMinWeightCycle_iff.mp hSw) cmin
  exact le_antisymm hle hge

/-- **Lemma 8.3 (`lem:min-length-key`, `main.tex:538-541`, unconditional algebraic dual)**:
for any simple cycle `S` (in particular a min-length cycle `S_l`) and any max-critical cycle
`C_max`, `w(S) ≤ |S| * λ_max = w(C_max) * |S| / |C_max|`. -/
theorem lem_min_length_key_uncond [Finite V] (Sl : SimpleCycle D) {cmax : SimpleCycle D}
    (hcmax : IsMaxCriticalCycle D w cmax) :
    Sl.weight w ≤ (Sl.length : ℝ) * maxCycleMean D w ∧
    (Sl.length : ℝ) * maxCycleMean D w =
      cmax.weight w * (Sl.length : ℝ) / (cmax.length : ℝ) := by
  refine ⟨(lem_shortest_mean_bounds (w := w) Sl).2, ?_⟩
  rw [hcmax.weight_eq, mul_assoc, mul_div_cancel_left₀ _ cmax.length_cast_ne_zero, mul_comm]

/-- **Lemma 8.3 (`lem:min-length-key`, `main.tex:538-541`, repaired with `λ_max ≥ 0`)**:
when `λ_max ≥ 0`, any min-length cycle `S_l` satisfies `w(S_l) ≤ min_{C ∈ 𝒞_max} w(C)`
(this fails when `λ_max < 0`; see `counterexample_lem_minLength_key` in `Witnesses.lean`). -/
theorem lem_min_length_key_of_nonneg [Finite V] {Sl : SimpleCycle D}
    (hSl : IsMinLengthCycle D Sl) (hnonneg : 0 ≤ maxCycleMean D w) :
    Sl.weight w ≤ maxCritMinWeight D w := by
  obtain ⟨cmax, hcmax, hwt⟩ := exists_eq_maxCritMinWeight (w := w) ⟨Sl⟩
  rw [← hwt, hcmax.weight_eq]
  have hlen : (Sl.length : ℝ) ≤ (cmax.length : ℝ) :=
    Nat.cast_le.mpr ((isMinLengthCycle_iff.mp hSl) cmax)
  have hmul : (Sl.length : ℝ) * maxCycleMean D w ≤ (cmax.length : ℝ) * maxCycleMean D w :=
    mul_le_mul_of_nonneg_right hlen hnonneg
  exact le_trans (lem_shortest_mean_bounds (w := w) Sl).2 hmul

/-- **Theorem 8.2(1) (`thm:minlength-bounds`, `main.tex:547-548`)**: if `λ_min > 0`, then
`|S_l| ≤ min_{C ∈ 𝒞_max} (w(C) / λ_min)`. -/
theorem thm_minlength_bounds_pos [Finite V] {Sl : SimpleCycle D}
    (hSl : IsMinLengthCycle D Sl) (hpos : 0 < minCycleMean D w) :
    (Sl.length : ℝ) ≤
      sInf ((fun c : SimpleCycle D ↦ c.weight w / minCycleMean D w) '' maxCriticalCycles D w) := by
  have hne : ((fun c : SimpleCycle D ↦ c.weight w / minCycleMean D w) ''
      maxCriticalCycles D w).Nonempty := (maxCriticalCycles_nonempty ⟨Sl⟩).image _
  refine le_csInf hne ?_
  rintro _ ⟨c, hc, rfl⟩
  rw [le_div_iff₀ hpos]
  have hmax_nonneg : 0 ≤ maxCycleMean D w :=
    le_of_lt (lt_of_lt_of_le hpos (minCycleMean_le_maxCycleMean ⟨Sl⟩))
  have h1 : (Sl.length : ℝ) * minCycleMean D w ≤ Sl.weight w :=
    (lem_shortest_mean_bounds (w := w) Sl).1
  have h2 : Sl.weight w ≤ c.weight w :=
    le_trans (lem_min_length_key_of_nonneg hSl hmax_nonneg)
      (maxCritMinWeight_le (mem_maxCriticalCycles_iff.mp hc))
  exact le_trans h1 h2

/-- **Theorem 8.2(2) (`thm:minlength-bounds`, `main.tex:549-550`, unconditional algebraic bound)**:
whenever `λ_min < 0`, any simple cycle `S` satisfies `w(S) / λ_min ≤ |S|`. -/
theorem thm_minlength_bounds_neg_uncond [Finite V] (Sl : SimpleCycle D)
    (hneg : minCycleMean D w < 0) :
    Sl.weight w / minCycleMean D w ≤ (Sl.length : ℝ) := by
  rw [div_le_iff_of_neg hneg]
  exact (lem_shortest_mean_bounds (w := w) Sl).1

/-- **Theorem 8.2(2) (`thm:minlength-bounds`, `main.tex:549-550`, repaired with `λ_max ≥ 0`)**:
when `λ_min < 0` and `λ_max ≥ 0`, `|S_l| ≥ max_{C ∈ 𝒞_max} (w(C) / λ_min)` (this fails when
`λ_max < 0`; see `counterexample_thm_minLength_neg` in `Witnesses.lean`). -/
theorem thm_minlength_bounds_neg_of_max_nonneg [Finite V] {Sl : SimpleCycle D}
    (hSl : IsMinLengthCycle D Sl) (hneg : minCycleMean D w < 0)
    (hmax_nonneg : 0 ≤ maxCycleMean D w) :
    sSup ((fun c : SimpleCycle D ↦ c.weight w / minCycleMean D w) '' maxCriticalCycles D w) ≤
      (Sl.length : ℝ) := by
  have hne : ((fun c : SimpleCycle D ↦ c.weight w / minCycleMean D w) ''
      maxCriticalCycles D w).Nonempty := (maxCriticalCycles_nonempty ⟨Sl⟩).image _
  refine csSup_le hne ?_
  rintro _ ⟨c, hc, rfl⟩
  have h1 : c.weight w / minCycleMean D w ≤ Sl.weight w / minCycleMean D w := by
    have hle : Sl.weight w ≤ c.weight w :=
      le_trans (lem_min_length_key_of_nonneg hSl hmax_nonneg)
        (maxCritMinWeight_le (mem_maxCriticalCycles_iff.mp hc))
    rw [div_le_iff_of_neg hneg, div_mul_cancel₀ _ (ne_of_lt hneg)]
    exact hle
  exact le_trans h1 (thm_minlength_bounds_neg_uncond Sl hneg)

/-- **Theorem 8.2(3) (`thm:minlength-bounds`, `main.tex:551-552`)**: if `λ_min = 0`, then
`w(S_l) ≥ 0`. -/
theorem thm_minlength_bounds_zero [Finite V] (Sl : SimpleCycle D)
    (hzero : minCycleMean D w = 0) :
    0 ≤ Sl.weight w := by
  have h1 := (lem_shortest_mean_bounds (w := w) Sl).1
  rw [hzero, mul_zero] at h1
  exact h1

end ShortestCycles

end Papers.arxiv_2601_00094
