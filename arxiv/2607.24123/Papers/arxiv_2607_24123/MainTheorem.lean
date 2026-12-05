module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yagub N. Aliyev, Narmin N. Aliyeva,
   Zamina E. Guliyeva, "Optimal bounds for the ratio of differences of quadratic, arithmetic, and
   harmonic means", arXiv:2607.24123, https://arxiv.org/abs/2607.24123. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_24123.MeansAndLimit
public import Papers.arxiv_2607_24123.MonotoneProfile
public import Papers.arxiv_2607_24123.SimplexAndBoundary

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Order.Basic

/-!
# Optimal Bounds for the Ratio of Differences of Means

This module combines the interior two-value reduction and monotone l'Hôpital profile analysis
with the boundary analysis to establish the main theorem of Aliyev, Aliyeva, and Guliyeva for
`n ≥ 3`: the sharp double inequality
`1 / √n ≤ (A_n - H_n) / (Q_n - H_n) ≤ √((n - 1) / n)` on all non-constant tuples of
nonnegative real numbers, together with exact characterizations of both equality cases, explicit
extremal witnesses, cleared-denominator and continuously extended formulations, Mitev's special
cases `n = 3, 4, 5`, candidate extremal values for general power means `P_α`, and compiling
counterexamples witnessing the two minor typographical discrepancies in the source preprint.
All results are proved under standard Lean axioms.

## Main declarations

* `interior_case_strict_bounds`: strict inequalities
  `1 / √n < meanDiffRatio x < √((n - 1) / n)` on all non-constant tuples with strictly positive
  entries for `n ≥ 3`.
* `meanDiffRatio_bounds`, `meanDiffRatio_left_eq_iff`, `meanDiffRatio_right_eq_iff`,
  `exists_meanDiffRatio_eq_lower`, `exists_meanDiffRatio_eq_upper`: sharp bounds
  `1 / √n ≤ meanDiffRatio x ≤ √((n - 1) / n)` on all non-constant nonnegative tuples for `n ≥ 3`,
  exact characterizations of equality at both endpoints, and explicit extremal witnesses.
* `optimal_meanDiffRatio_bounds_iff`, `left_eq_optimal_meanDiffRatio_iff`,
  `right_eq_optimal_meanDiffRatio_iff`, `cleared_meanDiffRatio_bounds_iff`,
  `extendedMeanDiffRatio`, `extended_meanDiffRatio_bounds_iff`: optimality of the constants `C₁`
  and `C₂` in quotient, cleared-denominator, and continuously extended forms.
* `mitev_three_optimal_bounds_iff`, `mitev_four_optimal_bounds_iff`,
  `mitev_five_optimal_bounds_iff`: specialization of the sharp bounds to `n = 3`, `n = 4`, and
  `n = 5`.
* `powerMean_diffRatio_single_nonzero`, `powerMean_diffRatio_single_zero`: evaluation of
  `(A_n - H_n) / (P_α - H_n)` at the single-nonzero and single-zero boundary tuples for `α > 1`.
* `paperAuxF_not_continuousOn_three`, `secondDeriv_profileHarm_three_one_third_discrepancy`:
  disproof of continuity of the unadjusted piecewise function `paperAuxF` on `unitSimplex 3` and
  verification of the second-derivative formula discrepancy at `n = 3`, `x = 1 / 3`.

## Source correspondence

* `sn-article.tex`:
  * Section 1 (lines 188–189): `mitev_three_optimal_bounds_iff`,
    `mitev_four_optimal_bounds_iff`, `mitev_five_optimal_bounds_iff`.
  * Section 1, Theorem 1.1 (lines 191–193): `meanDiffRatio_bounds`, `meanDiffRatio_left_eq_iff`,
    `meanDiffRatio_right_eq_iff`, `optimal_meanDiffRatio_bounds_iff`,
    `left_eq_optimal_meanDiffRatio_iff`, `right_eq_optimal_meanDiffRatio_iff`,
    `cleared_meanDiffRatio_bounds_iff`, `extendedMeanDiffRatio`,
    `extended_meanDiffRatio_bounds_iff`.
  * Section 3, case `x_1 > 0` (lines 323–376): `interior_case_strict_bounds`.
  * Section 3, Remark 1 (lines 393–400): `powerMean_diffRatio_single_nonzero`,
    `powerMean_diffRatio_single_zero`.

## Formalization notes

* In `sn-article.tex` (Section 3, lines 306–313), the piecewise
  auxiliary function `f(x_1, …, x_n)` is defined to equal `2 / 3` at `(1 / n, …, 1 / n)` and
  `(Q_n - 1 / n) / (H_n - 1 / n)` elsewhere on the unit simplex, and is claimed to be continuous
  at `(1 / n, …, 1 / n)` by Eq. (2.1). Since `(Q_n - 1 / n) / (H_n - 1 / n) → -1 / 2` at the
  center (`repairedAuxF`), the literal function `paperAuxF` is discontinuous on `unitSimplex 3`
  (`paperAuxF_not_continuousOn_three`).
* In `sn-article.tex` (Section 3, line 365), the displayed formula
  for `h''(x)` omits a factor `n - 1` in the numerator and a factor `n` before `(n - 2) x` in
  the denominator (`secondDeriv_profileHarm_three_one_third_discrepancy`).
-/

@[expose] public section

namespace Papers.arxiv_2607_24123

/-! ### Interior Case Strict Bounds -/

/-- **Interior strict bounds**: for `n ≥ 3` and any non-constant tuple `x : Fin n → ℝ` with
strictly positive entries, `1 / √n < meanDiffRatio x < √((n - 1) / n)`. -/
theorem interior_case_strict_bounds {n : ℕ} (hn : 3 ≤ n) {x : Fin n → ℝ} (hx : ∀ i, 0 < x i)
    (hne : ∃ i j, x i ≠ x j) :
    1 / Real.sqrt n < meanDiffRatio x ∧ meanDiffRatio x < Real.sqrt ((n - 1 : ℝ) / n) := by
  have hn_pos : 0 < n := by omega
  have hn_real_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hn1_pos : (0 : ℝ) < n - 1 := by
    have : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn
    linarith
  set S : ℝ := ∑ i : Fin n, x i
  have hS_pos : 0 < S :=
    Finset.sum_pos (fun i _ ↦ hx i) (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn_pos))
  set y : Fin n → ℝ := fun i ↦ S⁻¹ * x i
  have hy_pos : ∀ i, 0 < y i := fun i ↦ mul_pos (inv_pos.mpr hS_pos) (hx i)
  have hy_sum : ∑ i : Fin n, y i = 1 := by
    dsimp [y]
    rw [← Finset.mul_sum]
    exact inv_mul_cancel₀ hS_pos.ne'
  have hy_ne : ∃ i j, y i ≠ y j := by
    obtain ⟨i, j, hij⟩ := hne
    exact ⟨i, j, fun h ↦ hij (mul_left_cancel₀ (inv_ne_zero hS_pos.ne') h)⟩
  have hratio_eq : meanDiffRatio y = meanDiffRatio x :=
    meanDiffRatio_smul (inv_pos.mpr hS_pos) x
  obtain ⟨t_min, ht_min, t_max, ht_max, hH_min, hH_max, hQ_max, hQ_min⟩ :=
    exists_twoValue_sandwich hn hy_pos hy_sum hy_ne
  change harmonicMean (tupleProfile n t_min) = harmonicMean y at hH_min
  change harmonicMean (tupleProfile n t_max) = harmonicMean y at hH_max
  change quadraticMean (tupleProfile n t_max) ≤ quadraticMean y at hQ_max
  change quadraticMean y ≤ quadraticMean (tupleProfile n t_min) at hQ_min
  have hAy : arithmeticMean y = 1 / (n : ℝ) := by
    rw [arithmeticMean_def, hy_sum]
  have hHA : harmonicMean y < arithmeticMean y :=
    harmonicMean_lt_arithmeticMean_of_ne (fun i ↦ (hy_pos i).le) hy_ne
  have hHQ : harmonicMean y < quadraticMean y :=
    harmonicMean_lt_quadraticMean_of_ne (fun i ↦ (hy_pos i).le) hy_ne
  have hinv_mem : 1 / (n : ℝ) ∈ Set.Icc 0 (1 / (n - 1 : ℝ)) :=
    ⟨by positivity, one_div_le_one_div_of_le hn1_pos (by linarith)⟩
  have hH_inv : harmonicMean (tupleProfile n (1 / (n : ℝ))) = 1 / (n : ℝ) := by
    rw [harmonicMean_tupleProfile hn hinv_mem, profileHarm_inv hn]
  have ht_min_ne : t_min ≠ 1 / (n : ℝ) := by
    intro h
    rw [h, hH_inv, ← hAy] at hH_min
    exact hHA.ne hH_min.symm
  have ht_max_ne : t_max ≠ 1 / (n : ℝ) := by
    intro h
    rw [h, hH_inv, ← hAy] at hH_max
    exact hHA.ne hH_max.symm
  have hnum_pos : 0 < arithmeticMean y - harmonicMean y := sub_pos.mpr hHA
  have hden_y_pos : 0 < quadraticMean y - harmonicMean y := sub_pos.mpr hHQ
  have hlow_le : meanDiffRatio (tupleProfile n t_min) ≤ meanDiffRatio y := by
    rw [meanDiffRatio_def, meanDiffRatio_def, arithmeticMean_tupleProfile hn t_min, ← hAy, hH_min]
    exact div_le_div_of_nonneg_left hnum_pos.le hden_y_pos (sub_le_sub_right hQ_min _)
  have hden_max_pos : 0 < quadraticMean (tupleProfile n t_max) - harmonicMean y := by
    have hmem_max := meanDiffRatio_tupleProfile_bounds hn ht_max ht_max_ne
    have hpos_ratio : 0 < meanDiffRatio (tupleProfile n t_max) :=
      lt_trans (by positivity) hmem_max.1
    rw [meanDiffRatio_def, arithmeticMean_tupleProfile hn t_max, ← hAy, hH_max] at hpos_ratio
    by_contra hle
    push Not at hle
    have : (arithmeticMean y - harmonicMean y) /
        (quadraticMean (tupleProfile n t_max) - harmonicMean y) ≤ 0 :=
      div_nonpos_of_nonneg_of_nonpos hnum_pos.le hle
    linarith
  have hhigh_le : meanDiffRatio y ≤ meanDiffRatio (tupleProfile n t_max) := by
    rw [meanDiffRatio_def, meanDiffRatio_def, arithmeticMean_tupleProfile hn t_max, ← hAy, hH_max]
    exact div_le_div_of_nonneg_left hnum_pos.le hden_max_pos (sub_le_sub_right hQ_max _)
  have hb_min := meanDiffRatio_tupleProfile_bounds hn ht_min ht_min_ne
  have hb_max := meanDiffRatio_tupleProfile_bounds hn ht_max ht_max_ne
  rw [← hratio_eq]
  exact ⟨hb_min.1.trans_le hlow_le, hhigh_le.trans_lt hb_max.2⟩

/-! ### Main Bounds, Equality Characterizations, and Attainment Witnesses -/

/-- **Main sharp double inequality**: for `n ≥ 3` and any non-constant tuple `x : Fin n → ℝ` of
nonnegative real numbers, `1 / √n ≤ meanDiffRatio x ≤ √((n - 1) / n)`. -/
theorem meanDiffRatio_bounds {n : ℕ} (hn : 3 ≤ n) {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hne : ∃ i j, x i ≠ x j) :
    1 / Real.sqrt n ≤ meanDiffRatio x ∧ meanDiffRatio x ≤ Real.sqrt ((n - 1 : ℝ) / n) := by
  by_cases hpos : ∀ i, 0 < x i
  · obtain ⟨hlo, hhi⟩ := interior_case_strict_bounds hn hpos hne
    exact ⟨hlo.le, hhi.le⟩
  · push Not at hpos
    obtain ⟨i₀, hi₀⟩ := hpos
    exact boundary_case_bounds hn hx hne ⟨i₀, le_antisymm hi₀ (hx i₀)⟩

/-- **Left equality characterization**: for `n ≥ 3` and any non-constant nonnegative tuple `x`,
`meanDiffRatio x = 1 / √n` if and only if `x` has a single positive coordinate and all other
coordinates vanish. -/
theorem meanDiffRatio_left_eq_iff {n : ℕ} (hn : 3 ≤ n) {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hne : ∃ i j, x i ≠ x j) :
    meanDiffRatio x = 1 / Real.sqrt n ↔ ∃ k, 0 < x k ∧ ∀ i, i ≠ k → x i = 0 := by
  constructor
  · intro heq
    by_cases hpos : ∀ i, 0 < x i
    · linarith [(interior_case_strict_bounds hn hpos hne).1]
    · push Not at hpos
      obtain ⟨i₀, hi₀⟩ := hpos
      exact (boundary_case_left_eq_iff hn hx hne ⟨i₀, le_antisymm hi₀ (hx i₀)⟩).mp heq
  · rintro ⟨k, hxk, hother⟩
    have h0 : ∃ i, x i = 0 := by
      by_cases hk0 : k.val = 0
      · refine ⟨⟨1, by omega⟩, hother ⟨1, by omega⟩ fun h ↦ ?_⟩
        have hv : (1 : ℕ) = k.val := congrArg Fin.val h
        omega
      · refine ⟨⟨0, by omega⟩, hother ⟨0, by omega⟩ fun h ↦ ?_⟩
        have hv : (0 : ℕ) = k.val := congrArg Fin.val h
        omega
    exact (boundary_case_left_eq_iff hn hx hne h0).mpr ⟨k, hxk, hother⟩

/-- **Right equality characterization**: for `n ≥ 3` and any non-constant nonnegative tuple `x`,
`meanDiffRatio x = √((n - 1) / n)` if and only if `x` vanishes at a single coordinate and takes a
common positive value on all other coordinates. -/
theorem meanDiffRatio_right_eq_iff {n : ℕ} (hn : 3 ≤ n) {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hne : ∃ i j, x i ≠ x j) :
    meanDiffRatio x = Real.sqrt ((n - 1 : ℝ) / n) ↔
      ∃ k c, 0 < c ∧ x k = 0 ∧ ∀ i, i ≠ k → x i = c := by
  constructor
  · intro heq
    by_cases hpos : ∀ i, 0 < x i
    · linarith [(interior_case_strict_bounds hn hpos hne).2]
    · push Not at hpos
      obtain ⟨i₀, hi₀⟩ := hpos
      exact (boundary_case_right_eq_iff hn hx hne ⟨i₀, le_antisymm hi₀ (hx i₀)⟩).mp heq
  · rintro ⟨k, c, hc, hxk0, hother⟩
    exact (boundary_case_right_eq_iff hn hx hne ⟨k, hxk0⟩).mpr ⟨k, c, hc, hxk0, hother⟩

/-- Explicit non-constant nonnegative tuple attaining the lower bound `1 / √n` for `n ≥ 3`. -/
theorem exists_meanDiffRatio_eq_lower {n : ℕ} (hn : 3 ≤ n) :
    ∃ x : Fin n → ℝ, (∀ i, 0 ≤ x i) ∧ (∃ i j, x i ≠ x j) ∧
      meanDiffRatio x = 1 / Real.sqrt n := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  let x : Fin n → ℝ := fun i ↦ if i = i₀ then 1 else 0
  have hx : ∀ i, 0 ≤ x i := fun i ↦ by
    dsimp [x]
    split_ifs <;> norm_num
  have hne : ∃ i j, x i ≠ x j := by
    refine ⟨i₀, i₁, ?_⟩
    have hi01 : i₁ ≠ i₀ := by
      intro h
      have hv : (1 : ℕ) = 0 := congrArg Fin.val h
      omega
    simp [x, hi01]
  refine ⟨x, hx, hne, (meanDiffRatio_left_eq_iff hn hx hne).mpr ⟨i₀, ?_, ?_⟩⟩
  · simp [x]
  · intro i hi
    simp [x, hi]

/-- Explicit non-constant nonnegative tuple attaining the upper bound `√((n - 1) / n)` for
`n ≥ 3`. -/
theorem exists_meanDiffRatio_eq_upper {n : ℕ} (hn : 3 ≤ n) :
    ∃ x : Fin n → ℝ, (∀ i, 0 ≤ x i) ∧ (∃ i j, x i ≠ x j) ∧
      meanDiffRatio x = Real.sqrt ((n - 1 : ℝ) / n) := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  let x : Fin n → ℝ := fun i ↦ if i = i₀ then 0 else 1
  have hx : ∀ i, 0 ≤ x i := fun i ↦ by
    dsimp [x]
    split_ifs <;> norm_num
  have hne : ∃ i j, x i ≠ x j := by
    refine ⟨i₀, i₁, ?_⟩
    have hi01 : i₁ ≠ i₀ := by
      intro h
      have hv : (1 : ℕ) = 0 := congrArg Fin.val h
      omega
    simp [x, hi01]
  refine ⟨x, hx, hne, (meanDiffRatio_right_eq_iff hn hx hne).mpr ⟨i₀, 1, zero_lt_one, ?_, ?_⟩⟩
  · simp [x]
  · intro i hi
    simp [x, hi]

/-! ### Theorem 1.1: Optimal Constants in Quotient, Cleared, and Extended Forms -/

/-- **Theorem 1.1 (quotient form)**: for `n ≥ 3`, constants `C₁, C₂` satisfy
`C₁ ≤ (A_n - H_n) / (Q_n - H_n) ≤ C₂` for all non-constant nonnegative tuples `x` if and only if
`C₁ ≤ 1 / √n` and `√((n - 1) / n) ≤ C₂`. -/
theorem optimal_meanDiffRatio_bounds_iff {n : ℕ} (hn : 3 ≤ n) (C₁ C₂ : ℝ) :
    (∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → (∃ i j, x i ≠ x j) →
      C₁ ≤ meanDiffRatio x ∧ meanDiffRatio x ≤ C₂) ↔
      C₁ ≤ 1 / Real.sqrt n ∧ Real.sqrt ((n - 1 : ℝ) / n) ≤ C₂ := by
  constructor
  · intro h
    obtain ⟨x_lo, hx_lo, hne_lo, heq_lo⟩ := exists_meanDiffRatio_eq_lower hn
    obtain ⟨x_hi, hx_hi, hne_hi, heq_hi⟩ := exists_meanDiffRatio_eq_upper hn
    exact ⟨heq_lo ▸ (h x_lo hx_lo hne_lo).1, heq_hi ▸ (h x_hi hx_hi hne_hi).2⟩
  · rintro ⟨hC₁, hC₂⟩ x hx hne
    obtain ⟨hlo, hhi⟩ := meanDiffRatio_bounds hn hx hne
    exact ⟨hC₁.trans hlo, hhi.trans hC₂⟩

/-- **Theorem 1.1 (left equality with optimal constant `C₁`)**: for `n ≥ 3` and any valid lower
bound `C₁`, equality `meanDiffRatio x = C₁` holds if and only if `C₁ = 1 / √n` and `x` vanishes
at all coordinates except one. -/
theorem left_eq_optimal_meanDiffRatio_iff {n : ℕ} (hn : 3 ≤ n) {C₁ : ℝ}
    (hC₁ : ∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → (∃ i j, x i ≠ x j) → C₁ ≤ meanDiffRatio x)
    {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) (hne : ∃ i j, x i ≠ x j) :
    meanDiffRatio x = C₁ ↔ C₁ = 1 / Real.sqrt n ∧ ∃ k, 0 < x k ∧ ∀ i, i ≠ k → x i = 0 := by
  have hC₁_le : C₁ ≤ 1 / Real.sqrt n := by
    obtain ⟨x_lo, hx_lo, hne_lo, heq_lo⟩ := exists_meanDiffRatio_eq_lower hn
    exact heq_lo ▸ hC₁ x_lo hx_lo hne_lo
  constructor
  · intro heq
    have hlo : 1 / Real.sqrt n ≤ meanDiffRatio x := (meanDiffRatio_bounds hn hx hne).1
    have hC₁_eq : C₁ = 1 / Real.sqrt n := le_antisymm hC₁_le (heq ▸ hlo)
    exact ⟨hC₁_eq, (meanDiffRatio_left_eq_iff hn hx hne).mp (heq.trans hC₁_eq)⟩
  · rintro ⟨rfl, hex⟩
    exact (meanDiffRatio_left_eq_iff hn hx hne).mpr hex

/-- **Theorem 1.1 (right equality with optimal constant `C₂`)**: for `n ≥ 3` and any valid upper
bound `C₂`, equality `meanDiffRatio x = C₂` holds if and only if `C₂ = √((n - 1) / n)` and `x`
vanishes at one coordinate and takes a common positive value on all other coordinates. -/
theorem right_eq_optimal_meanDiffRatio_iff {n : ℕ} (hn : 3 ≤ n) {C₂ : ℝ}
    (hC₂ : ∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → (∃ i j, x i ≠ x j) → meanDiffRatio x ≤ C₂)
    {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) (hne : ∃ i j, x i ≠ x j) :
    meanDiffRatio x = C₂ ↔
      C₂ = Real.sqrt ((n - 1 : ℝ) / n) ∧ ∃ k c, 0 < c ∧ x k = 0 ∧ ∀ i, i ≠ k → x i = c := by
  have hC₂_ge : Real.sqrt ((n - 1 : ℝ) / n) ≤ C₂ := by
    obtain ⟨x_hi, hx_hi, hne_hi, heq_hi⟩ := exists_meanDiffRatio_eq_upper hn
    exact heq_hi ▸ hC₂ x_hi hx_hi hne_hi
  constructor
  · intro heq
    have hhi : meanDiffRatio x ≤ Real.sqrt ((n - 1 : ℝ) / n) := (meanDiffRatio_bounds hn hx hne).2
    have hC₂_eq : C₂ = Real.sqrt ((n - 1 : ℝ) / n) := le_antisymm (heq ▸ hhi) hC₂_ge
    exact ⟨hC₂_eq, (meanDiffRatio_right_eq_iff hn hx hne).mp (heq.trans hC₂_eq)⟩
  · rintro ⟨rfl, hex⟩
    exact (meanDiffRatio_right_eq_iff hn hx hne).mpr hex

/-- **Theorem 1.1 (cleared-denominator form)**: for `n ≥ 3`, constants `C₁, C₂` satisfy
`C₁ * (Q_n - H_n) ≤ A_n - H_n ≤ C₂ * (Q_n - H_n)` for all nonnegative tuples `x` (including
constant tuples) if and only if `C₁ ≤ 1 / √n` and `√((n - 1) / n) ≤ C₂`. -/
theorem cleared_meanDiffRatio_bounds_iff {n : ℕ} (hn : 3 ≤ n) (C₁ C₂ : ℝ) :
    (∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) →
      C₁ * (quadraticMean x - harmonicMean x) ≤ arithmeticMean x - harmonicMean x ∧
      arithmeticMean x - harmonicMean x ≤ C₂ * (quadraticMean x - harmonicMean x)) ↔
      C₁ ≤ 1 / Real.sqrt n ∧ Real.sqrt ((n - 1 : ℝ) / n) ≤ C₂ := by
  have hn_pos : 0 < n := by omega
  constructor
  · intro h
    refine (optimal_meanDiffRatio_bounds_iff hn C₁ C₂).mp fun x hx hne ↦ ?_
    have hHQ_pos : 0 < quadraticMean x - harmonicMean x :=
      sub_pos.mpr (harmonicMean_lt_quadraticMean_of_ne hx hne)
    obtain ⟨h1, h2⟩ := h x hx
    exact ⟨(le_div_iff₀ hHQ_pos).mpr h1, (div_le_iff₀ hHQ_pos).mpr h2⟩
  · rintro ⟨hC₁, hC₂⟩ x hx
    by_cases hne : ∃ i j, x i ≠ x j
    · obtain ⟨hlo, hhi⟩ := (optimal_meanDiffRatio_bounds_iff hn C₁ C₂).mpr ⟨hC₁, hC₂⟩ x hx hne
      have hHQ_pos : 0 < quadraticMean x - harmonicMean x :=
        sub_pos.mpr (harmonicMean_lt_quadraticMean_of_ne hx hne)
      exact ⟨(le_div_iff₀ hHQ_pos).mp hlo, (div_le_iff₀ hHQ_pos).mp hhi⟩
    · push Not at hne
      let i₀ : Fin n := ⟨0, hn_pos⟩
      have hx_const : x = fun _ : Fin n ↦ x i₀ := funext fun i ↦ hne i i₀
      rw [hx_const, arithmeticMean_const hn_pos, quadraticMean_const hn_pos (hx i₀),
        harmonicMean_const hn_pos (hx i₀), sub_self, mul_zero, mul_zero]
      exact ⟨le_rfl, le_rfl⟩

/-- Continuous extension of `meanDiffRatio` across positive constant tuples `(c, …, c)` (`c > 0`),
defined to take the diagonal limit value `2 / 3` on positive constant tuples and `meanDiffRatio x`
elsewhere. -/
noncomputable def extendedMeanDiffRatio {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  if (∀ i j, x i = x j) ∧ (∃ i, 0 < x i) then 2 / 3 else meanDiffRatio x

/-- Unfolding lemma for `extendedMeanDiffRatio`. -/
theorem extendedMeanDiffRatio_def {n : ℕ} (x : Fin n → ℝ) :
    extendedMeanDiffRatio x =
      if (∀ i j, x i = x j) ∧ (∃ i, 0 < x i) then 2 / 3 else meanDiffRatio x :=
  rfl

/-- **Theorem 1.1 (continuously extended form)**: for `n ≥ 3`, constants `C₁, C₂` satisfy
`C₁ ≤ extendedMeanDiffRatio x ≤ C₂` for all nonzero nonnegative tuples `x` if and only if
`C₁ ≤ 1 / √n` and `√((n - 1) / n) ≤ C₂`. -/
theorem extended_meanDiffRatio_bounds_iff {n : ℕ} (hn : 3 ≤ n) (C₁ C₂ : ℝ) :
    (∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → (∃ i, 0 < x i) →
      C₁ ≤ extendedMeanDiffRatio x ∧ extendedMeanDiffRatio x ≤ C₂) ↔
      C₁ ≤ 1 / Real.sqrt n ∧ Real.sqrt ((n - 1 : ℝ) / n) ≤ C₂ := by
  have hn3 : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hn_pos : (0 : ℝ) < n := by linarith
  constructor
  · intro h
    refine (optimal_meanDiffRatio_bounds_iff hn C₁ C₂).mp fun x hx hne ↦ ?_
    have hnot_const : ¬ ∀ i j, x i = x j := by
      intro hall
      obtain ⟨i, j, hij⟩ := hne
      exact hij (hall i j)
    have hex_pos : ∃ i, 0 < x i := by
      obtain ⟨i, j, hij⟩ := hne
      by_cases hi : x i = 0
      · exact ⟨j, lt_of_le_of_ne (hx j) fun h ↦ hij (hi.trans h)⟩
      · exact ⟨i, lt_of_le_of_ne (hx i) (Ne.symm hi)⟩
    have hext : extendedMeanDiffRatio x = meanDiffRatio x := by
      rw [extendedMeanDiffRatio_def]
      split_ifs with hcond
      · exact absurd hcond.1 hnot_const
      · rfl
    rw [← hext]
    exact h x hx hex_pos
  · rintro ⟨hC₁, hC₂⟩ x hx hex_pos
    by_cases hconst : ∀ i j, x i = x j
    · have hext : extendedMeanDiffRatio x = 2 / 3 := by
        rw [extendedMeanDiffRatio_def]
        split_ifs with hcond
        · rfl
        · exact absurd ⟨hconst, hex_pos⟩ hcond
      rw [hext]
      have hlow_23 : 1 / Real.sqrt n ≤ 2 / 3 := by
        have hsqn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
        rw [div_le_div_iff₀ hsqn_pos (by norm_num : (0 : ℝ) < 3)]
        have hsq : (3 : ℝ) ^ 2 ≤ (2 * Real.sqrt n) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hn_pos.le]
          linarith
        nlinarith
      have h23_high : 2 / 3 ≤ Real.sqrt ((n - 1 : ℝ) / n) := by
        have hle_div : (2 / 3 : ℝ) ^ 2 ≤ (n - 1 : ℝ) / n := by
          rw [le_div_iff₀ hn_pos]
          linarith
        exact Real.le_sqrt_of_sq_le hle_div
      exact ⟨hC₁.trans hlow_23, h23_high.trans hC₂⟩
    · have hne : ∃ i j, x i ≠ x j := by
        push Not at hconst
        exact hconst
      have hext : extendedMeanDiffRatio x = meanDiffRatio x := by
        rw [extendedMeanDiffRatio_def]
        split_ifs with hcond
        · exact absurd hcond.1 hconst
        · rfl
      rw [hext]
      exact (optimal_meanDiffRatio_bounds_iff hn C₁ C₂).mpr ⟨hC₁, hC₂⟩ x hx hne

/-! ### Mitev's Special Cases (`n = 3, 4, 5`) -/

/-- **Mitev's optimal bounds for `n = 3`**: constants `C₁, C₂` satisfy
`C₁ ≤ (A_3 - H_3) / (Q_3 - H_3) ≤ C₂` for all non-constant nonnegative triples if and only if
`C₁ ≤ √3 / 3` and `√6 / 3 ≤ C₂`. -/
theorem mitev_three_optimal_bounds_iff (C₁ C₂ : ℝ) :
    (∀ x : Fin 3 → ℝ, (∀ i, 0 ≤ x i) → (∃ i j, x i ≠ x j) →
      C₁ ≤ meanDiffRatio x ∧ meanDiffRatio x ≤ C₂) ↔
      C₁ ≤ Real.sqrt 3 / 3 ∧ Real.sqrt 6 / 3 ≤ C₂ := by
  have h1 : 1 / Real.sqrt (3 : ℕ) = Real.sqrt 3 / 3 := by
    have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    have hpos3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    simp only [Nat.cast_ofNat]
    rw [div_eq_div_iff hpos3.ne' (by norm_num : (3 : ℝ) ≠ 0)]
    linarith
  have h2 : Real.sqrt (((3 : ℕ) - 1 : ℝ) / (3 : ℕ)) = Real.sqrt 6 / 3 := by
    have harg : (((3 : ℕ) - 1 : ℝ) / (3 : ℕ)) = 6 / 3 ^ 2 := by norm_num
    rw [harg, Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [optimal_meanDiffRatio_bounds_iff (by decide : 3 ≤ 3), h1, h2]

/-- **Mitev's optimal bounds for `n = 4`**: constants `C₁, C₂` satisfy
`C₁ ≤ (A_4 - H_4) / (Q_4 - H_4) ≤ C₂` for all non-constant nonnegative quadruples if and only if
`C₁ ≤ 1 / 2` and `√3 / 2 ≤ C₂`. -/
theorem mitev_four_optimal_bounds_iff (C₁ C₂ : ℝ) :
    (∀ x : Fin 4 → ℝ, (∀ i, 0 ≤ x i) → (∃ i j, x i ≠ x j) →
      C₁ ≤ meanDiffRatio x ∧ meanDiffRatio x ≤ C₂) ↔
      C₁ ≤ 1 / 2 ∧ Real.sqrt 3 / 2 ≤ C₂ := by
  have h1 : 1 / Real.sqrt (4 : ℕ) = 1 / 2 := by
    have hfour : ((4 : ℕ) : ℝ) = 2 ^ 2 := by norm_num
    rw [hfour, Real.sqrt_sq (by norm_num)]
  have h2 : Real.sqrt (((4 : ℕ) - 1 : ℝ) / (4 : ℕ)) = Real.sqrt 3 / 2 := by
    have harg : (((4 : ℕ) - 1 : ℝ) / (4 : ℕ)) = 3 / 2 ^ 2 := by norm_num
    rw [harg, Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [optimal_meanDiffRatio_bounds_iff (by decide : 3 ≤ 4), h1, h2]

/-- **Mitev's optimal bounds for `n = 5`**: constants `C₁, C₂` satisfy
`C₁ ≤ (A_5 - H_5) / (Q_5 - H_5) ≤ C₂` for all non-constant nonnegative quintuples if and only if
`C₁ ≤ √5 / 5` and `2 √5 / 5 ≤ C₂`. -/
theorem mitev_five_optimal_bounds_iff (C₁ C₂ : ℝ) :
    (∀ x : Fin 5 → ℝ, (∀ i, 0 ≤ x i) → (∃ i j, x i ≠ x j) →
      C₁ ≤ meanDiffRatio x ∧ meanDiffRatio x ≤ C₂) ↔
      C₁ ≤ Real.sqrt 5 / 5 ∧ 2 * Real.sqrt 5 / 5 ≤ C₂ := by
  have h1 : 1 / Real.sqrt (5 : ℕ) = Real.sqrt 5 / 5 := by
    have hsq5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
    have hpos5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    simp only [Nat.cast_ofNat]
    rw [div_eq_div_iff hpos5.ne' (by norm_num : (5 : ℝ) ≠ 0)]
    linarith
  have h2 : Real.sqrt (((5 : ℕ) - 1 : ℝ) / (5 : ℕ)) = 2 * Real.sqrt 5 / 5 := by
    have harg : (((5 : ℕ) - 1 : ℝ) / (5 : ℕ)) = 2 ^ 2 * 5 / 5 ^ 2 := by norm_num
    rw [harg, Real.sqrt_div (by norm_num), Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [optimal_meanDiffRatio_bounds_iff (by decide : 3 ≤ 5), h1, h2]

/-! ### Power-Mean Candidate Values -/

/-- **Power-mean candidate value at the single-nonzero boundary tuple**: for `n ≥ 3` and `α > 1`,
evaluating `(A_n - H_n) / (P_α - H_n)` on `(0, …, 0, 1, 0, …, 0)` yields `n ^ (1 / α - 1)`. -/
theorem powerMean_diffRatio_single_nonzero {n : ℕ} (hn : 3 ≤ n) {α : ℝ} (hα : 1 < α) (k : Fin n) :
    (arithmeticMean (fun i : Fin n ↦ if i = k then (1 : ℝ) else 0) -
        harmonicMean (fun i : Fin n ↦ if i = k then (1 : ℝ) else 0)) /
      (powerMean α (fun i : Fin n ↦ if i = k then (1 : ℝ) else 0) -
        harmonicMean (fun i : Fin n ↦ if i = k then (1 : ℝ) else 0)) =
      (n : ℝ) ^ (1 / α - 1) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hα_pos : 0 < α := zero_lt_one.trans hα
  set x : Fin n → ℝ := fun i ↦ if i = k then 1 else 0
  have hH : harmonicMean x = 0 := by
    by_cases hk0 : k.val = 0
    · refine harmonicMean_of_exists_zero ⟨⟨1, by omega⟩, ?_⟩
      have hi1 : (⟨1, by omega⟩ : Fin n) ≠ k := fun h ↦ by
        have hv : (1 : ℕ) = k.val := congrArg Fin.val h
        omega
      simp [x, hi1]
    · refine harmonicMean_of_exists_zero ⟨⟨0, by omega⟩, ?_⟩
      have hi0 : (⟨0, by omega⟩ : Fin n) ≠ k := fun h ↦ by
        have hv : (0 : ℕ) = k.val := congrArg Fin.val h
        omega
      simp [x, hi0]
  have hA : arithmeticMean x = 1 / (n : ℝ) := by
    rw [arithmeticMean_def]
    have hsum : ∑ i : Fin n, x i = 1 := by
      simp [x]
    rw [hsum]
  have hP : powerMean α x = (n : ℝ) ^ (-(1 / α)) := by
    rw [powerMean_def]
    have hsum : ∑ i : Fin n, x i ^ α = 1 := by
      have hterm : ∀ i : Fin n, x i ^ α = if i = k then 1 else 0 := by
        intro i
        dsimp [x]
        split_ifs
        · exact Real.one_rpow α
        · exact Real.zero_rpow hα_pos.ne'
      simp [hterm]
    rw [hsum, one_div, Real.inv_rpow hn_pos.le, Real.rpow_neg hn_pos.le]
  rw [hA, hH, hP, sub_zero, sub_zero, one_div, ← Real.rpow_neg_one, ← Real.rpow_sub hn_pos]
  ring_nf

/-- **Power-mean candidate value at the single-zero boundary tuple**: for `n ≥ 3` and `α > 1`,
evaluating `(A_n - H_n) / (P_α - H_n)` on `(1, …, 1, 0, 1, …, 1)` yields
`((n - 1) / n) ^ (1 - 1 / α)`. -/
theorem powerMean_diffRatio_single_zero {n : ℕ} (hn : 3 ≤ n) {α : ℝ} (hα : 1 < α) (k : Fin n) :
    (arithmeticMean (fun i : Fin n ↦ if i = k then (0 : ℝ) else 1) -
        harmonicMean (fun i : Fin n ↦ if i = k then (0 : ℝ) else 1)) /
      (powerMean α (fun i : Fin n ↦ if i = k then (0 : ℝ) else 1) -
        harmonicMean (fun i : Fin n ↦ if i = k then (0 : ℝ) else 1)) =
      ((n - 1 : ℝ) / n) ^ (1 - 1 / α) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < n - 1 := by
    have : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn
    linarith
  have hα_pos : 0 < α := zero_lt_one.trans hα
  set x : Fin n → ℝ := fun i ↦ if i = k then 0 else 1
  have hH : harmonicMean x = 0 :=
    harmonicMean_of_exists_zero ⟨k, by simp [x]⟩
  have hsum_x : ∑ i : Fin n, x i = (n - 1 : ℝ) := by
    rw [← Finset.add_sum_erase Finset.univ x (Finset.mem_univ k)]
    have hxk : x k = 0 := by simp [x]
    have hrest : ∀ i ∈ Finset.univ.erase k, x i = 1 := by
      intro i hi
      simp [x, (Finset.mem_erase.mp hi).1]
    rw [hxk, zero_add, Finset.sum_congr rfl hrest, Finset.sum_const, Finset.card_erase_of_mem
      (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      Nat.cast_sub (by omega), Nat.cast_one]
  have hA : arithmeticMean x = (n - 1 : ℝ) / n := by
    rw [arithmeticMean_def, hsum_x]
  have hP : powerMean α x = ((n - 1 : ℝ) / n) ^ (1 / α) := by
    rw [powerMean_def]
    have hterm : ∀ i : Fin n, x i ^ α = x i := by
      intro i
      dsimp [x]
      split_ifs
      · exact Real.zero_rpow hα_pos.ne'
      · exact Real.one_rpow α
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i, hsum_x]
  have hr_pos : 0 < (n - 1 : ℝ) / n := div_pos hn1_pos hn_pos
  rw [hA, hH, hP, sub_zero, sub_zero]
  conv_lhs =>
    arg 1
    rw [← Real.rpow_one ((n - 1 : ℝ) / n)]
  rw [← Real.rpow_sub hr_pos]

/-! ### Formalization Note Counterexamples -/

/-- **Counterexample to continuity of `paperAuxF` at `(1 / 3, 1 / 3, 1 / 3)`**: the literal
piecewise formula in Section 3 of the preprint assigns `2 / 3` at the center `(1 / 3, 1 / 3, 1 / 3)`
and `(Q_3 - 1 / 3) / (H_3 - 1 / 3) < 0` elsewhere on `unitSimplex 3`, so `paperAuxF` is not
continuous on `unitSimplex 3`. -/
theorem paperAuxF_not_continuousOn_three :
    ¬ ContinuousOn (paperAuxF (n := 3)) (unitSimplex 3) := by
  intro hcont
  set c : Fin 3 → ℝ := fun _ ↦ 1 / 3
  set v : Fin 3 → ℝ := fun i ↦ if i = 0 then 1 else 0
  set γ : ℝ → Fin 3 → ℝ := fun t i ↦ (1 - t) * c i + t * v i
  have hc_mem : c ∈ unitSimplex 3 := by
    refine ⟨fun _ ↦ by norm_num, ?_⟩
    simp [c]
  have hv_mem : v ∈ unitSimplex 3 := by
    refine ⟨fun i ↦ ?_, ?_⟩
    · dsimp [v]
      split_ifs <;> norm_num
    · simp [v]
  have hγ_cont : Continuous γ := by
    refine continuous_pi fun i ↦ ?_
    exact ((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const)
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ unitSimplex 3 := by
    intro t ht
    refine ⟨fun i ↦ ?_, ?_⟩
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (hc_mem.1 i))
        (mul_nonneg ht.1 (hv_mem.1 i))
    · simp only [γ, Finset.sum_add_distrib, ← Finset.mul_sum, hc_mem.2, hv_mem.2]
      ring
  have hγ0 : γ 0 = c := by
    ext i
    simp [γ]
  have hcomp : ContinuousOn (fun t ↦ paperAuxF (γ t)) (Set.Icc (0 : ℝ) 1) :=
    hcont.comp hγ_cont.continuousOn hγ_mem
  have htend :
      Filter.Tendsto (fun t ↦ paperAuxF (γ t)) (nhdsWithin 0 (Set.Ioo 0 1)) (nhds (2 / 3)) := by
    have hc_val : paperAuxF (γ 0) = 2 / 3 := by
      rw [hγ0, paperAuxF_def]
      split_ifs with h
      · rfl
      · exfalso
        apply h
        intro i
        simp [c]
    rw [← hc_val]
    exact (hcomp 0 (Set.left_mem_Icc.mpr zero_le_one)).tendsto.mono_left
      (nhdsWithin_mono 0 Set.Ioo_subset_Icc_self)
  have hev_nonpos : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioo 0 1), paperAuxF (γ t) ≤ 0 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hnotc : ¬ ∀ i, γ t i = 1 / ((3 : ℕ) : ℝ) := by
      intro hall
      have h0 := hall 0
      simp only [γ, c, v, ↓reduceIte, mul_one, Nat.cast_ofNat] at h0
      linarith [ht.1]
    have hfp : paperAuxF (γ t) = repairedAuxF (γ t) := by
      rw [paperAuxF_def, repairedAuxF_def]
      split_ifs
      rfl
    rw [hfp]
    exact (repairedAuxF_neg (by decide : 2 ≤ 3) (hγ_mem t (Set.Ioo_subset_Icc_self ht))).le
  have hneBot : (nhdsWithin (0 : ℝ) (Set.Ioo 0 1)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by simp [closure_Ioo zero_ne_one])
  have hle : (2 / 3 : ℝ) ≤ 0 := le_of_tendsto htend hev_nonpos
  linarith

/-- **Second-derivative formula discrepancy at `n = 3`, `x = 1 / 3`**: the true second derivative
of `profileHarm 3` at `1 / 3` equals `-12`, whereas the preprint's displayed formula evaluates to
`-54 / 25`. -/
theorem secondDeriv_profileHarm_three_one_third_discrepancy :
    deriv (deriv (profileHarm 3)) (1 / 3) = -12 ∧
      paperHarmSecondDerivExpr 3 (1 / 3) = -54 / 25 ∧
      deriv (deriv (profileHarm 3)) (1 / 3) ≠ paperHarmSecondDerivExpr 3 (1 / 3) :=
  secondDeriv_profileHarm_three_one_third_ne_paper

end Papers.arxiv_2607_24123
