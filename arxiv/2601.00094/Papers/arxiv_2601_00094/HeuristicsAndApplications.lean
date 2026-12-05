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
public import Papers.arxiv_2601_00094.LongestCycles
public import Papers.arxiv_2601_00094.OptimumMeans

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Heuristic Cycle-Mean Estimators, Gap Analysis, and Path-Bound Applications

This module formalizes Section 9 (`sec:heuristic`, Propositions 9.1–9.5 and the bound gap ratio
inequality `ρ ≤ 2δ`) and Section 13 (`sec:applications`, Corollary 13.1 on longest simple paths
and structural cycle-length-to-weight transfer) of `arXiv:2601.00094` (Ali Dasdan, *Bounds on
Longest Simple Cycles in Weighted Directed Graphs via Optimum Cycle Means*) under standard Lean
axioms.

## Main results

* `Papers.arxiv_2601_00094.prop_am_gm` (Proposition 9.1, `prop:am-gm`):
  `λ_min > 0 → λ_geo ≤ λ_avg`, with equality iff `λ_min = λ_max`.
* `Papers.arxiv_2601_00094.prop_abs_approx_error` (Proposition 9.2, `prop:abs-approx-error`):
  `|λ(L) - λ_avg| ≤ (λ_max - λ_min) / 2`.
* `Papers.arxiv_2601_00094.prop_rel_approx_error` (Proposition 9.3, `prop:rel-approx-error`):
  `λ_max + λ_min ≠ 0 → |λ(L) - λ_avg| / |λ_avg| ≤ δ`.
* `Papers.arxiv_2601_00094.prop_abs_approx_error_geo` (Proposition 9.4,
  `prop:abs-approx-error-geo`): `λ_min > 0 → |λ(L) - λ_geo| ≤ λ_max - λ_min`.
* `Papers.arxiv_2601_00094.prop_rel_approx_error_geo` (Proposition 9.5,
  `prop:rel-approx-error-geo`):
  `λ_min > 0 → |λ(L) - λ_geo| / |λ_geo| ≤ (λ_max - λ_min) / √(λ_min · λ_max)`.
* `Papers.arxiv_2601_00094.boundGapRatio_le_two_mul_weightDispersion` (`main.tex:682-683`):
  `λ_min > 0 → ρ ≤ 2δ`.
* `Papers.arxiv_2601_00094.cor_path_bounds_length`, `cor_path_bounds_length_real`,
  `cor_path_bounds_weight`, `cor_path_bounds_weight_of_pos_max` (Corollary 13.1,
  `main.tex:1178-1191`): lower bounds on max-length and max-weight simple paths.
* `Papers.arxiv_2601_00094.structural_cycle_length_to_maxWeight`,
  `structural_cycle_length_ge_to_longest_of_nonneg` (`main.tex:1210-1215`): translating
  structural cycle-length bounds into weighted cycle bounds.
-/

public section

namespace Papers.arxiv_2601_00094

open TauCeti

section HeuristicEstimates

variable {V : Type*} {D : Digraph V} {w : Assignment D.AdjHom ℝ}

/-- **Proposition 9.1 (`prop:am-gm`, `main.tex:579-588`)**: when `λ_min > 0`,
`λ_geo ≤ λ_avg`, with equality if and only if `λ_min = λ_max`. -/
theorem prop_am_gm [Finite V] (hC : Nonempty (SimpleCycle D)) (hpos : 0 < minCycleMean D w) :
    geoCycleMean D w ≤ avgCycleMean D w ∧
    (geoCycleMean D w = avgCycleMean D w ↔ minCycleMean D w = maxCycleMean D w) := by
  have hmax_pos : 0 < maxCycleMean D w := lt_of_lt_of_le hpos (minCycleMean_le_maxCycleMean hC)
  have havg_pos : 0 < avgCycleMean D w := by
    have h2 := two_mul_avgCycleMean (D := D) (w := w)
    linarith
  have hsq_geo : geoCycleMean D w ^ 2 = minCycleMean D w * maxCycleMean D w :=
    geoCycleMean_sq (le_of_lt hpos) (le_of_lt hmax_pos)
  have hsq_diff : avgCycleMean D w ^ 2 - geoCycleMean D w ^ 2 =
      ((maxCycleMean D w - minCycleMean D w) / 2) ^ 2 := by
    have h2 := two_mul_avgCycleMean (D := D) (w := w)
    rw [hsq_geo]
    nlinarith
  have hle : geoCycleMean D w ≤ avgCycleMean D w := by
    have hsq_nn : 0 ≤ ((maxCycleMean D w - minCycleMean D w) / 2) ^ 2 := sq_nonneg _
    nlinarith [geoCycleMean_nonneg (D := D) (w := w)]
  refine ⟨hle, ?_⟩
  constructor
  · intro heq
    rw [heq, sub_self] at hsq_diff
    have hzero : (maxCycleMean D w - minCycleMean D w) / 2 = 0 :=
      sq_eq_zero_iff.mp hsq_diff.symm
    linarith
  · intro heq
    have hsq_eq : geoCycleMean D w ^ 2 = avgCycleMean D w ^ 2 := by
      rw [heq, sub_self, zero_div, zero_pow (by norm_num)] at hsq_diff
      linarith
    nlinarith [geoCycleMean_nonneg (D := D) (w := w)]

/-- **Proposition 9.2 (`prop:abs-approx-error`, `main.tex:590-600`)**: for any simple cycle `L`
(in particular a max-weight or max-length cycle),
`|λ(L) - λ_avg| ≤ (λ_max - λ_min) / 2`. -/
theorem prop_abs_approx_error [Finite V] (L : SimpleCycle D) :
    |L.mean w - avgCycleMean D w| ≤ (maxCycleMean D w - minCycleMean D w) / 2 := by
  have hmin : minCycleMean D w ≤ L.mean w := minCycleMean_le L
  have hmax : L.mean w ≤ maxCycleMean D w := le_maxCycleMean L
  have h2 := two_mul_avgCycleMean (D := D) (w := w)
  rw [abs_le]
  constructor <;> linarith

/-- **Proposition 9.3 (`prop:rel-approx-error`, `main.tex:610-629`)**: when `λ_max + λ_min ≠ 0`
(so `δ` is defined), `|λ(L) - λ_avg| / |λ_avg| ≤ δ`. -/
theorem prop_rel_approx_error [Finite V] (L : SimpleCycle D)
    (hsum : maxCycleMean D w + minCycleMean D w ≠ 0) :
    |L.mean w - avgCycleMean D w| / |avgCycleMean D w| ≤ weightDispersion D w := by
  have havg_ne : avgCycleMean D w ≠ 0 := by
    intro h0
    apply hsum
    have h2 := two_mul_avgCycleMean (D := D) (w := w)
    linarith
  have habs_pos : 0 < |avgCycleMean D w| := abs_pos.mpr havg_ne
  rw [weightDispersion_eq_half_div_abs_avg]
  exact div_le_div_of_nonneg_right (prop_abs_approx_error L) (le_of_lt habs_pos)

/-- When `λ_min > 0`, the geometric mean `λ_geo` lies in `[λ_min, λ_max]`. -/
theorem minCycleMean_le_geoCycleMean_le_maxCycleMean [Finite V]
    (hC : Nonempty (SimpleCycle D)) (hpos : 0 < minCycleMean D w) :
    minCycleMean D w ≤ geoCycleMean D w ∧ geoCycleMean D w ≤ maxCycleMean D w := by
  have hle : minCycleMean D w ≤ maxCycleMean D w := minCycleMean_le_maxCycleMean hC
  have hmax_pos : 0 < maxCycleMean D w := lt_of_lt_of_le hpos hle
  have hsq : geoCycleMean D w ^ 2 = minCycleMean D w * maxCycleMean D w :=
    geoCycleMean_sq (le_of_lt hpos) (le_of_lt hmax_pos)
  have hgeo_nn : 0 ≤ geoCycleMean D w := geoCycleMean_nonneg
  constructor <;> nlinarith

/-- **Proposition 9.4 (`prop:abs-approx-error-geo`, `main.tex:636-649`)**: when `λ_min > 0`,
`|λ(L) - λ_geo| ≤ λ_max - λ_min`. -/
theorem prop_abs_approx_error_geo [Finite V] (L : SimpleCycle D)
    (hpos : 0 < minCycleMean D w) :
    |L.mean w - geoCycleMean D w| ≤ maxCycleMean D w - minCycleMean D w := by
  have hmin : minCycleMean D w ≤ L.mean w := minCycleMean_le L
  have hmax : L.mean w ≤ maxCycleMean D w := le_maxCycleMean L
  obtain ⟨hgmin, hgmax⟩ := minCycleMean_le_geoCycleMean_le_maxCycleMean (w := w) ⟨L⟩ hpos
  rw [abs_le]
  constructor <;> linarith

/-- **Proposition 9.5 (`prop:rel-approx-error-geo`, `main.tex:651-666`)**: when `λ_min > 0`,
`|λ(L) - λ_geo| / |λ_geo| ≤ (λ_max - λ_min) / √(λ_min · λ_max)`. -/
theorem prop_rel_approx_error_geo [Finite V] (L : SimpleCycle D)
    (hpos : 0 < minCycleMean D w) :
    |L.mean w - geoCycleMean D w| / |geoCycleMean D w| ≤
      (maxCycleMean D w - minCycleMean D w) /
        Real.sqrt (minCycleMean D w * maxCycleMean D w) := by
  have hmax_pos : 0 < maxCycleMean D w :=
    lt_of_lt_of_le hpos (minCycleMean_le_maxCycleMean ⟨L⟩)
  have hgeo_pos : 0 < geoCycleMean D w := geoCycleMean_pos hpos hmax_pos
  have habs : |geoCycleMean D w| = Real.sqrt (minCycleMean D w * maxCycleMean D w) := by
    rw [abs_of_pos hgeo_pos, ← geoCycleMean_sq (le_of_lt hpos) (le_of_lt hmax_pos),
      Real.sqrt_sq (le_of_lt hgeo_pos)]
  rw [habs]
  exact div_le_div_of_nonneg_right (prop_abs_approx_error_geo L hpos)
    (Real.sqrt_nonneg _)

/-- **Section 9 (`main.tex:682-683`)**: when `λ_min > 0`, the bound gap ratio `ρ` and weight
dispersion `δ` satisfy `ρ ≤ 2δ`. -/
theorem boundGapRatio_le_two_mul_weightDispersion [Finite V]
    (hC : Nonempty (SimpleCycle D)) (hpos : 0 < minCycleMean D w) :
    boundGapRatio D w ≤ 2 * weightDispersion D w := by
  have hle : minCycleMean D w ≤ maxCycleMean D w := minCycleMean_le_maxCycleMean hC
  have hmax_pos : 0 < maxCycleMean D w := lt_of_lt_of_le hpos hle
  have hsum_pos : 0 < maxCycleMean D w + minCycleMean D w := by linarith
  have hdiff_nn : 0 ≤ maxCycleMean D w - minCycleMean D w := sub_nonneg.mpr hle
  have hrho : boundGapRatio D w * maxCycleMean D w = maxCycleMean D w - minCycleMean D w := by
    have h := boundGapRatio_mul_abs (D := D) (w := w) (ne_of_gt hmax_pos)
    rwa [abs_of_pos hmax_pos] at h
  have hdelta : weightDispersion D w * (maxCycleMean D w + minCycleMean D w) =
      maxCycleMean D w - minCycleMean D w := by
    have h := weightDispersion_mul_abs (D := D) (w := w) (ne_of_gt hsum_pos)
    rwa [abs_of_pos hsum_pos] at h
  have havg_le : maxCycleMean D w + minCycleMean D w ≤ 2 * maxCycleMean D w := by linarith
  have hdelta_nn : 0 ≤ weightDispersion D w := by
    nlinarith
  nlinarith

end HeuristicEstimates

section Applications

variable {V : Type*} {D : Digraph V} {w : Assignment D.AdjHom ℝ}

/-- **Corollary 13.1 (Path length bounds, `main.tex:1181`)**: for any max-length simple path `P_l`
and max-length simple cycle `L_l`, `max_{C ∈ 𝒞_max} |C| - 1 ≤ |L_l| - 1 ≤ |P_l|` (with all
lengths positive, so natural subtraction does not truncate). -/
theorem cor_path_bounds_length [Finite V] {Pl : SimplePath D} {Ll : SimpleCycle D}
    (hPl : IsMaxLengthPath D Pl) (hLl : IsMaxLengthCycle D Ll) :
    1 ≤ maxCritMaxLength D w ∧
    maxCritMaxLength D w - 1 ≤ Ll.length - 1 ∧
    Ll.length - 1 ≤ Pl.length := by
  obtain ⟨cmax, hcmax, hlen⟩ := exists_eq_maxCritMaxLength (w := w) ⟨Ll⟩
  have hcmax_pos : 1 ≤ maxCritMaxLength D w := by
    rw [← hlen]
    exact cmax.length_pos
  have hcrit_le : maxCritMaxLength D w ≤ Ll.length := by
    rw [← hlen]
    exact (isMaxLengthCycle_iff.mp hLl) cmax
  obtain ⟨p, _, _, hplen, _⟩ := Ll.exists_toSimplePath
  have hp_le : p.length ≤ Pl.length := (isMaxLengthPath_iff.mp hPl) p
  exact ⟨hcmax_pos, Nat.sub_le_sub_right hcrit_le 1, by omega⟩

/-- Real-valued form of **Corollary 13.1 (`main.tex:1181`)**:
`(max_{C ∈ 𝒞_max} |C| : ℝ) - 1 ≤ (|L_l| : ℝ) - 1 ≤ (|P_l| : ℝ)`. -/
theorem cor_path_bounds_length_real [Finite V] {Pl : SimplePath D} {Ll : SimpleCycle D}
    (hPl : IsMaxLengthPath D Pl) (hLl : IsMaxLengthCycle D Ll) :
    (maxCritMaxLength D w : ℝ) - 1 ≤ (Ll.length : ℝ) - 1 ∧
    (Ll.length : ℝ) - 1 ≤ (Pl.length : ℝ) := by
  obtain ⟨hpos, h1, h2⟩ := cor_path_bounds_length (w := w) hPl hLl
  have hLl_pos : 1 ≤ Ll.length := Ll.length_pos
  have h1' : ((maxCritMaxLength D w - 1 : ℕ) : ℝ) ≤ ((Ll.length - 1 : ℕ) : ℝ) :=
    Nat.cast_le.mpr h1
  have h2' : ((Ll.length - 1 : ℕ) : ℝ) ≤ (Pl.length : ℝ) :=
    Nat.cast_le.mpr h2
  rw [Nat.cast_sub hpos, Nat.cast_sub hLl_pos, Nat.cast_one] at h1'
  rw [Nat.cast_sub hLl_pos, Nat.cast_one] at h2'
  exact ⟨h1', h2'⟩

/-- **Corollary 13.1 (Path weight bound, `main.tex:1182`)**: for any max-weight simple path `P_w`
and any simple cycle `L_w` (in particular a max-weight cycle), `w(P_w) ≥ w(L_w) - w_max`. -/
theorem cor_path_bounds_weight [Finite V] {Pw : SimplePath D} (Lw : SimpleCycle D)
    (hPw : IsMaxWeightPath D w Pw) :
    Lw.weight w - maxEdgeWeight D w ≤ Pw.weight w := by
  obtain ⟨p, e, _, _, hwt⟩ := Lw.exists_toSimplePath
  have hp_le : p.weight w ≤ Pw.weight w := (isMaxWeightPath_iff.mp hPw) p
  have he_le : w e ≤ maxEdgeWeight D w := le_maxEdgeWeight e
  linarith [hwt w]

/-- **Corollary 13.1 positive-mean refinement (`main.tex:1186-1191`)**: when `λ_max > 0`,
`w(P_w) ≥ (max_{C ∈ 𝒞_max} |C|) · λ_min - w_max`. -/
theorem cor_path_bounds_weight_of_pos_max [Finite V] (hC : Nonempty (SimpleCycle D))
    {Pw : SimplePath D} (hPw : IsMaxWeightPath D w Pw) (hpos : 0 < maxCycleMean D w) :
    (maxCritMaxLength D w : ℝ) * minCycleMean D w - maxEdgeWeight D w ≤ Pw.weight w := by
  obtain ⟨Lw, hLw⟩ := exists_isMaxWeightCycle (w := w) hC
  have h1 := (thm_max_weight_pos hLw hpos).2
  have h2 := cor_path_bounds_weight Lw hPw
  linarith

/-- **Section 13 structural cycle-length transfer (`main.tex:1210-1215`)**: any simple cycle of
length `ℓ` induces the weight bound `w(L_w) ≥ ℓ · λ_min` for a max-weight cycle `L_w`. -/
theorem structural_cycle_length_to_maxWeight [Finite V] {Lw c : SimpleCycle D}
    (hLw : IsMaxWeightCycle D w Lw) {ell : ℕ} (hell : c.length = ell) :
    (ell : ℝ) * minCycleMean D w ≤ Lw.weight w := by
  have h1 : (c.length : ℝ) * minCycleMean D w ≤ c.weight w :=
    (lem_basic_bounds_weight (w := w) c).2.1
  have h2 : c.weight w ≤ Lw.weight w := (isMaxWeightCycle_iff.mp hLw) c
  rw [← hell]
  exact le_trans h1 h2

/-- **Section 13 structural cycle-length transfer (`main.tex:1210-1215`, `λ_min ≥ 0`)**: when
`λ_min ≥ 0` and `D` contains a simple cycle of length at least `ℓ`, any max-weight or max-length
cycle `L` satisfies `w(L) ≥ ℓ · λ_min`. -/
theorem structural_cycle_length_ge_to_longest_of_nonneg [Finite V] {L c : SimpleCycle D}
    (hL : IsMaxWeightCycle D w L ∨ IsMaxLengthCycle D L) (hnonneg : 0 ≤ minCycleMean D w)
    {ell : ℕ} (hell : ell ≤ c.length) :
    (ell : ℝ) * minCycleMean D w ≤ L.weight w := by
  rcases hL with hLw | hLl
  · have h1 : (ell : ℝ) * minCycleMean D w ≤ (c.length : ℝ) * minCycleMean D w :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hell) hnonneg
    exact le_trans h1 (structural_cycle_length_to_maxWeight hLw rfl)
  · have hlen : ell ≤ L.length := le_trans hell ((isMaxLengthCycle_iff.mp hLl) c)
    have h1 : (ell : ℝ) * minCycleMean D w ≤ (L.length : ℝ) * minCycleMean D w :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlen) hnonneg
    exact le_trans h1 (lem_longest_mean_bounds_weight (w := w) L).1

end Applications

end Papers.arxiv_2601_00094
