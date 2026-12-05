module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Korsky, "North-East Lattice Paths
   with Few Collinear Vertices", arXiv:2607.02832 (v1), https://arxiv.org/abs/2607.02832.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.Coprime.Basic

import PaperLib.NumberTheory.Farey.Neighbors

/-!
# Farey-Neighbor-Plus-Mediant Rational Approximation on `[0, 1]`

This module formalizes the Farey-neighbor-plus-mediant uniform rational approximation lemma on the
unit interval `[0, 1]` from Samuel Korsky, *North-East Lattice Paths with Few Collinear Vertices*
(`arXiv:2607.02832v1`). Given any density `α ∈ [0, 1]` and order `h ≥ 2`, choosing among the two
consecutive order-`h` Farey fractions bracketing `α` together with their mediant yields a reduced
rational `p / q` with `0 ≤ p ≤ q` and `1 ≤ q ≤ 2h` improving the basic Dirichlet constant from `1/8`
to `1/4`:
`(1 / (2q)) * (1 / h - q * |α - p / q|) ≥ 1 / (4h^2)`.

## Main declarations

- `Papers.arxiv_2607_02832.exists_coprime_farey_mediant_approx`: Farey-neighbor-plus-mediant
  approximation on `[0, 1]` for natural-number orders `h ≥ 2`.
- `Papers.arxiv_2607_02832.exists_coprime_farey_mediant_approx_int`: integer-order formulation of
  Farey-neighbor-plus-mediant approximation on `[0, 1]` for `h : ℤ` with `2 ≤ h`.

## Source correspondence

- `Gerver.tex` (`arXiv:2607.02832v1`):
  - : `Papers.arxiv_2607_02832.exists_coprime_farey_mediant_approx`,
    `Papers.arxiv_2607_02832.exists_coprime_farey_mediant_approx_int`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_02832

open Rat

private lemma farey_mediant_scale_max {x y θ : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) (hy0 : 0 < y)
    (hy1 : y ≤ 1) (hs : 1 < x + y) :
    1 / 4 ≤ (1 - θ / y) / (2 * x) ∨
      1 / 4 ≤ (1 - (1 - θ) / x) / (2 * y) ∨
      1 / 4 ≤ 1 / (2 * (x + y)) - |θ - y / (x + y)| / (2 * x * y) := by
  by_cases h1 : 1 / 4 ≤ (1 - θ / y) / (2 * x)
  · exact Or.inl h1
  by_cases h2 : 1 / 4 ≤ (1 - (1 - θ) / x) / (2 * y)
  · exact Or.inr (Or.inl h2)
  refine Or.inr (Or.inr ?_)
  push Not at h1 h2
  set s : ℝ := x + y
  have hs0 : 0 < s := by linarith
  have hxy0 : 0 < 2 * x * y := by positivity
  have hθ_low : y * (1 - x / 2) < θ := by
    have hmul : 1 - θ / y < x / 2 := by
      have h := (div_lt_iff₀ (by positivity : 0 < 2 * x)).mp h1
      linarith
    have hdiv : y - θ < y * (x / 2) := by
      have h := mul_lt_mul_of_pos_left hmul hy0
      field_simp at h
      linarith
    linarith
  have hθ_high : θ < 1 - x + x * y / 2 := by
    have hmul : 1 - (1 - θ) / x < y / 2 := by
      have h := (div_lt_iff₀ (by positivity : 0 < 2 * y)).mp h2
      linarith
    have hdiv : x - (1 - θ) < x * (y / 2) := by
      have h := mul_lt_mul_of_pos_left hmul hx0
      field_simp at h
      linarith
    linarith
  have habs : |θ - y / s| ≤ x * y * (2 - s) / (2 * s) := by
    rw [abs_sub_le_iff]
    refine ⟨?_, ?_⟩
    · have hId : y / s + x * y * (2 - s) / (2 * s) - (1 - x + x * y / 2) =
          -x * (y - 1) * (s - 1) / s := by
        dsimp [s]
        field_simp
        ring
      have hnonneg : 0 ≤ -x * (y - 1) * (s - 1) / s :=
        div_nonneg (mul_nonneg (by nlinarith) (by linarith)) hs0.le
      linarith
    · have hId : y / s - x * y * (2 - s) / (2 * s) - y * (1 - x / 2) =
          y * (x - 1) * (s - 1) / s := by
        dsimp [s]
        field_simp
        ring
      have hnonpos : y * (x - 1) * (s - 1) / s ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by nlinarith) (by linarith))
          hs0.le
      linarith
  have hdiv_le : |θ - y / s| / (2 * x * y) ≤ (2 - s) / (4 * s) := by
    rw [div_le_iff₀ hxy0]
    calc
      |θ - y / s| ≤ x * y * (2 - s) / (2 * s) := habs
      _ = (2 - s) / (4 * s) * (2 * x * y) := by
        field_simp
        ring
  have hgoal_eq : 1 / (2 * s) - (2 - s) / (4 * s) = 1 / 4 := by
    field_simp
    ring
  linarith

private lemma div_four_mul_sq_le {H C : ℝ} (hC : 1 / 4 ≤ C) :
    1 / (4 * H ^ 2) ≤ C / H ^ 2 := by
  rw [show 1 / (4 * H ^ 2) = (1 / 4 : ℝ) / H ^ 2 by ring]
  exact div_le_div_of_nonneg_right hC (sq_nonneg H)

private lemma exists_farey_mediant_rat {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) {h : ℕ}
    (hh : 2 ≤ h) :
    ∃ r : ℚ, 0 ≤ r ∧ r ≤ 1 ∧ r.den ≤ 2 * h ∧
      1 / (4 * (h : ℝ) ^ 2) ≤
        1 / (2 * (r.den : ℝ)) * (1 / (h : ℝ) - (r.den : ℝ) * |α - (r : ℝ)|) := by
  classical
  have hh1 : 1 ≤ h := Nat.one_le_of_lt hh
  have hH_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh1
  by_cases hmem : ∃ r ∈ fareyFinset h, (r : ℝ) = α
  · rcases hmem with ⟨r, hr, rfl⟩
    rcases mem_fareyFinset.mp hr with ⟨⟨hr0, hr1⟩, hr_den⟩
    have hq_pos : (0 : ℝ) < (r.den : ℝ) := Nat.cast_pos.mpr r.den_pos
    have hq_le : (r.den : ℝ) ≤ (h : ℝ) := Nat.cast_le.mpr hr_den
    refine ⟨r, hr0, hr1, by omega, ?_⟩
    rw [sub_self, abs_zero, mul_zero, sub_zero]
    calc
      1 / (4 * (h : ℝ) ^ 2)
        ≤ 1 / (2 * (r.den : ℝ) * (h : ℝ)) := by
          refine one_div_le_one_div_of_le (by positivity) ?_
          nlinarith
      _ = 1 / (2 * (r.den : ℝ)) * (1 / (h : ℝ)) := by ring
  · have hα0 : 0 < α :=
      lt_of_le_of_ne hα.1 fun heq ↦
        hmem ⟨0, zero_mem_fareyFinset hh1, Rat.cast_zero.trans heq⟩
    have hα1 : α < 1 :=
      lt_of_le_of_ne hα.2 fun heq ↦
        hmem ⟨1, one_mem_fareyFinset hh1, Rat.cast_one.trans heq.symm⟩
    let S_left := (fareyFinset h).filter fun s : ℚ ↦ (s : ℝ) < α
    let S_right := (fareyFinset h).filter fun s : ℚ ↦ α < (s : ℝ)
    have hne_left : S_left.Nonempty :=
      ⟨0, Finset.mem_filter.mpr ⟨zero_mem_fareyFinset hh1, by rw [Rat.cast_zero]; exact hα0⟩⟩
    have hne_right : S_right.Nonempty :=
      ⟨1, Finset.mem_filter.mpr ⟨one_mem_fareyFinset hh1, by rw [Rat.cast_one]; exact hα1⟩⟩
    set r : ℚ := S_left.max' hne_left
    set r' : ℚ := S_right.min' hne_right
    have hr_flt : r ∈ S_left := S_left.max'_mem hne_left
    have hr'_flt : r' ∈ S_right := S_right.min'_mem hne_right
    rcases Finset.mem_filter.mp hr_flt with ⟨hr_mem, hr_lt_α⟩
    rcases Finset.mem_filter.mp hr'_flt with ⟨hr'_mem, hα_lt_r'⟩
    have hrr'_real : (r : ℝ) < (r' : ℝ) := hr_lt_α.trans hα_lt_r'
    have hrr' : r < r' := Rat.cast_lt.mp hrr'_real
    have hcon : IsConsecutiveFarey h r r' := by
      refine isConsecutiveFarey_iff.mpr ⟨hr_mem, hr'_mem, hrr', fun s hs ⟨hrs, hsr'⟩ ↦ ?_⟩
      rcases lt_trichotomy (s : ℝ) α with hs_lt | hs_eq | hs_gt
      · exact not_le_of_gt hrs (S_left.le_max' s (Finset.mem_filter.mpr ⟨hs, hs_lt⟩))
      · exact hmem ⟨s, hs, hs_eq⟩
      · exact not_le_of_gt hsr' (S_right.min'_le s (Finset.mem_filter.mpr ⟨hs, hs_gt⟩))
    have hneigh : AreFareyNeighbors r r' := hcon.areFareyNeighbors
    rcases mem_fareyFinset.mp hr_mem with ⟨⟨hr0, hr1⟩, hr_den⟩
    rcases mem_fareyFinset.mp hr'_mem with ⟨⟨hr'0, hr'1⟩, hr'_den⟩
    set H : ℝ := (h : ℝ)
    set q : ℝ := (r.den : ℝ)
    set q' : ℝ := (r'.den : ℝ)
    have hq_pos : 0 < q := Nat.cast_pos.mpr r.den_pos
    have hq'_pos : 0 < q' := Nat.cast_pos.mpr r'.den_pos
    have hq_le : q ≤ H := Nat.cast_le.mpr hr_den
    have hq'_le : q' ≤ H := Nat.cast_le.mpr hr'_den
    have hsum_gt : H < q + q' := by
      dsimp [H, q, q']
      exact_mod_cast hcon.lt_add_den
    set x : ℝ := q / H
    set y : ℝ := q' / H
    have hx0 : 0 < x := div_pos hq_pos hH_pos
    have hx1 : x ≤ 1 := (div_le_one hH_pos).mpr hq_le
    have hy0 : 0 < y := div_pos hq'_pos hH_pos
    have hy1 : y ≤ 1 := (div_le_one hH_pos).mpr hq'_le
    have hs_gt : 1 < x + y := by
      dsimp [x, y]
      rw [← add_div, one_lt_div hH_pos]
      exact hsum_gt
    have hgap : (r' : ℝ) - (r : ℝ) = 1 / (q * q') := hneigh.cast_sub_eq
    have hgap_ne : (r' : ℝ) - (r : ℝ) ≠ 0 := sub_ne_zero.mpr hrr'_real.ne'
    set θ : ℝ := (α - (r : ℝ)) / ((r' : ℝ) - (r : ℝ))
    have hα_sub_r : α - (r : ℝ) = θ / (q * q') := by
      calc
        α - (r : ℝ) = θ * ((r' : ℝ) - (r : ℝ)) := (div_mul_cancel₀ _ hgap_ne).symm
        _ = θ / (q * q') := by rw [hgap]; ring
    have hr'_sub_α : (r' : ℝ) - α = (1 - θ) / (q * q') := by
      calc
        (r' : ℝ) - α = (1 - θ) * ((r' : ℝ) - (r : ℝ)) := by
          dsimp [θ]
          field_simp [hgap_ne]
          ring
        _ = (1 - θ) / (q * q') := by rw [hgap]; ring
    rcases farey_mediant_scale_max hx0 hx1 hy0 hy1 hs_gt with hC1 | hC2 | hC3
    · refine ⟨r, hr0, hr1, by omega, ?_⟩
      have habs : |α - (r : ℝ)| = θ / (q * q') := by
        rw [abs_of_pos (sub_pos.mpr hr_lt_α), hα_sub_r]
      have hscale :
          1 / (2 * q) * (1 / H - q * |α - (r : ℝ)|) = ((1 - θ / y) / (2 * x)) / H ^ 2 := by
        rw [habs]
        dsimp [x, y]
        field_simp
      rw [hscale]
      exact div_four_mul_sq_le hC1
    · refine ⟨r', hr'0, hr'1, by omega, ?_⟩
      have habs : |α - (r' : ℝ)| = (1 - θ) / (q * q') := by
        rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hα_lt_r'), hr'_sub_α]
      have hscale :
          1 / (2 * q') * (1 / H - q' * |α - (r' : ℝ)|) =
            ((1 - (1 - θ) / x) / (2 * y)) / H ^ 2 := by
        rw [habs]
        dsimp [x, y]
        field_simp
      rw [hscale]
      exact div_four_mul_sq_le hC2
    · set m : ℚ := mediant r r'
      have hm0 : 0 ≤ m := hr0.trans (le_mediant hrr'.le)
      have hm1 : m ≤ 1 := (mediant_le hrr'.le).trans hr'1
      have hm_den : m.den = r.den + r'.den := hneigh.den_mediant
      have hm_den_le : m.den ≤ 2 * h := by omega
      have hm_den_real : (m.den : ℝ) = q + q' := by
        rw [hm_den]
        push_cast
        rfl
      have hm_sub_r : (m : ℝ) - (r : ℝ) = 1 / (q * (q + q')) := by
        have hQ := congrArg (fun t : ℚ ↦ (t : ℝ)) hneigh.mediant_sub_left
        push_cast at hQ
        exact hQ
      have hα_sub_m : α - (m : ℝ) = (θ - y / (x + y)) / (q * q') := by
        calc
          α - (m : ℝ) = (α - (r : ℝ)) - ((m : ℝ) - (r : ℝ)) := by ring
          _ = θ / (q * q') - 1 / (q * (q + q')) := by rw [hα_sub_r, hm_sub_r]
          _ = (θ - y / (x + y)) / (q * q') := by
            dsimp [x, y]
            field_simp
      have habs : |α - (m : ℝ)| = |θ - y / (x + y)| / (q * q') := by
        rw [hα_sub_m, abs_div, abs_of_pos (mul_pos hq_pos hq'_pos)]
      refine ⟨m, hm0, hm1, hm_den_le, ?_⟩
      have hscale :
          1 / (2 * (m.den : ℝ)) * (1 / H - (m.den : ℝ) * |α - (m : ℝ)|) =
            (1 / (2 * (x + y)) - |θ - y / (x + y)| / (2 * x * y)) / H ^ 2 := by
        rw [hm_den_real, habs]
        set A : ℝ := |θ - y / (x + y)|
        dsimp [x, y]
        field_simp
      rw [hscale]
      exact div_four_mul_sq_le hC3

/-- For every real `α ∈ [0, 1]` and every natural number `h ≥ 2`, there exist coprime integers
`p, q` with `0 ≤ p ≤ q` and `1 ≤ q ≤ 2h` satisfying
`(1 / (2q)) * (1 / h - q * |α - p / q|) ≥ 1 / (4h^2)`. -/
theorem exists_coprime_farey_mediant_approx {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) {h : ℕ}
    (hh : 2 ≤ h) :
    ∃ p q : ℤ, IsCoprime p q ∧ 0 ≤ p ∧ p ≤ q ∧ 1 ≤ q ∧ q ≤ 2 * (h : ℤ) ∧
      1 / (4 * (h : ℝ) ^ 2) ≤
        1 / (2 * (q : ℝ)) * (1 / (h : ℝ) - (q : ℝ) * |α - (p : ℝ) / (q : ℝ)|) := by
  rcases exists_farey_mediant_rat hα hh with ⟨r, hr0, hr1, hr_den, hineq⟩
  have hp0 : 0 ≤ r.num := Rat.num_nonneg.mpr hr0
  have hpq : r.num ≤ (r.den : ℤ) := by
    have hden_pos : (0 : ℚ) < (r.den : ℚ) := Nat.cast_pos.mpr r.den_pos
    have hQ : (r.num : ℚ) ≤ (r.den : ℚ) := by rwa [← r.num_div_den, div_le_one hden_pos] at hr1
    exact_mod_cast hQ
  have hq1 : 1 ≤ (r.den : ℤ) := Int.ofNat_le.mpr r.den_pos
  have hq2h : (r.den : ℤ) ≤ 2 * (h : ℤ) := by exact_mod_cast hr_den
  have hcast_div : (r.num : ℝ) / ((r.den : ℤ) : ℝ) = (r : ℝ) := by
    conv_rhs => rw [← r.num_div_den]
    push_cast
    rfl
  refine ⟨r.num, (r.den : ℤ), r.isCoprime_num_den, hp0, hpq, hq1, hq2h, ?_⟩
  rw [hcast_div, Int.cast_natCast]
  exact hineq

/-- Integer-order formulation of Farey-neighbor-plus-mediant approximation on `[0, 1]`: for every
real `α ∈ [0, 1]` and every integer `h ≥ 2`, there exist coprime integers `p, q` with `0 ≤ p ≤ q`
and `1 ≤ q ≤ 2h` satisfying `(1 / (2q)) * (1 / h - q * |α - p / q|) ≥ 1 / (4h^2)`. -/
theorem exists_coprime_farey_mediant_approx_int {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) {h : ℤ}
    (hh : 2 ≤ h) :
    ∃ p q : ℤ, IsCoprime p q ∧ 0 ≤ p ∧ p ≤ q ∧ 1 ≤ q ∧ q ≤ 2 * h ∧
      1 / (4 * (h : ℝ) ^ 2) ≤
        1 / (2 * (q : ℝ)) * (1 / (h : ℝ) - (q : ℝ) * |α - (p : ℝ) / (q : ℝ)|) := by
  let n : ℕ := h.toNat
  have hn_cast : (n : ℤ) = h := Int.toNat_of_nonneg (le_trans (by decide : (0 : ℤ) ≤ 2) hh)
  have hn2 : 2 ≤ n := Int.ofNat_le.mp (hn_cast.symm ▸ hh)
  have hn_real : (n : ℝ) = (h : ℝ) := by rw [← Int.cast_natCast, hn_cast]
  rcases exists_coprime_farey_mediant_approx hα hn2 with
    ⟨p, q, hcop, hp0, hpq, hq1, hq2n, hineq⟩
  rw [hn_cast] at hq2n
  rw [hn_real] at hineq
  exact ⟨p, q, hcop, hp0, hpq, hq1, hq2n, hineq⟩

end Papers.arxiv_2607_02832
