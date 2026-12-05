module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Javaheri, "A new arrangement
   inequality (revised and extended version)", arXiv:2610.33653 (v1),
   https://arxiv.org/abs/2610.33653. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_33653.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Case `n = 4` in the Triangle Region

This module formalizes the sharpened $n = 4$ cyclic arrangement inequality in the triangle region
$b \le a + 1$, $a \le b + 1$, $1 \le a + b$ (where $c = (a + b + 1) / 2$), together with the
exact characterization of the equality cases.

## Main declarations

- `Papers.«arxiv-2610.33653».prop_n4_ineq`: the sharpened $4$-variable cyclic inequality with the
  nonnegative remainder term $(1 - 1/c)(x^c - y^c + z^c - t^c)^2$.
- `Papers.«arxiv-2610.33653».holdsFor_four`: `HoldsFor a b 4` for all `(a, b)` in
  `InTriangleRegion`.
- `Papers.«arxiv-2610.33653».prop_n4_eq_iff`: necessary and sufficient condition for equality in
  the $n = 4$ arrangement inequality on $[0, \infty)^4$.

## Source correspondence

From `arrangement_revised.tex` (`arXiv:2610.33653v1`):
- Section 3 (`\label{prop:n4}`, `\label{eq:n4}`): `prop_n4_ineq`, `holdsFor_four`,
  `prop_n4_eq_iff`.

-/

public section

namespace Papers.arxiv_2610_33653

private lemma n4_p1_le {a b x y z : ℝ} (h : InTriangleRegion a b)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    x ^ a * y ^ b * z ≤
      (1 - a / exponentC a b) * (y * z) ^ exponentC a b +
        (1 - b / exponentC a b) * (x * z) ^ exponentC a b +
        (1 - 1 / exponentC a b) * (x * y) ^ exponentC a b := by
  set c := exponentC a b
  obtain ⟨hac, hbc, h1c⟩ := inTriangleRegion_iff_le_exponentC.mp h
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one h1c
  have hc_ne : c ≠ 0 := hc_pos.ne'
  have h2c : 2 * c = a + b + 1 := two_mul_exponentC a b
  have hw1 : 0 ≤ 1 - a / c := sub_nonneg.mpr ((div_le_one hc_pos).mpr hac)
  have hw2 : 0 ≤ 1 - b / c := sub_nonneg.mpr ((div_le_one hc_pos).mpr hbc)
  have hw3 : 0 ≤ 1 - 1 / c := sub_nonneg.mpr ((div_le_one hc_pos).mpr h1c)
  have hw_sum : (1 - a / c) + (1 - b / c) + (1 - 1 / c) = 1 := by
    field_simp
    linarith
  have hgm := Real.geom_mean_le_arith_mean3_weighted hw1 hw2 hw3
    (Real.rpow_nonneg (mul_nonneg hy hz) c)
    (Real.rpow_nonneg (mul_nonneg hx hz) c)
    (Real.rpow_nonneg (mul_nonneg hx hy) c) hw_sum
  have hca : 0 ≤ c - a := sub_nonneg.mpr hac
  have hcb : 0 ≤ c - b := sub_nonneg.mpr hbc
  have hc1 : 0 ≤ c - 1 := sub_nonneg.mpr h1c
  have h_lhs :
      ((y * z) ^ c) ^ (1 - a / c) * ((x * z) ^ c) ^ (1 - b / c) *
          ((x * y) ^ c) ^ (1 - 1 / c) = x ^ a * y ^ b * z := by
    rw [← Real.rpow_mul (mul_nonneg hy hz), ← Real.rpow_mul (mul_nonneg hx hz),
      ← Real.rpow_mul (mul_nonneg hx hy)]
    have e1 : c * (1 - a / c) = c - a := by field_simp
    have e2 : c * (1 - b / c) = c - b := by field_simp
    have e3 : c * (1 - 1 / c) = c - 1 := by field_simp
    rw [e1, e2, e3, Real.mul_rpow hy hz, Real.mul_rpow hx hz, Real.mul_rpow hx hy]
    calc
      y ^ (c - a) * z ^ (c - a) * (x ^ (c - b) * z ^ (c - b)) * (x ^ (c - 1) * y ^ (c - 1)) =
          (x ^ (c - b) * x ^ (c - 1)) * (y ^ (c - a) * y ^ (c - 1)) *
            (z ^ (c - a) * z ^ (c - b)) := by ring
      _ = x ^ ((c - b) + (c - 1)) * y ^ ((c - a) + (c - 1)) * z ^ ((c - a) + (c - b)) := by
          rw [← Real.rpow_add_of_nonneg hx hcb hc1,
            ← Real.rpow_add_of_nonneg hy hca hc1,
            ← Real.rpow_add_of_nonneg hz hca hcb]
      _ = x ^ a * y ^ b * z := by
          have ea : (c - b) + (c - 1) = a := by linarith
          have eb : (c - a) + (c - 1) = b := by linarith
          have ez : (c - a) + (c - b) = 1 := by linarith
          rw [ea, eb, ez, Real.rpow_one]
  linarith

private lemma n4_p2a_geom_eq {a b x y : ℝ} (h : InTriangleRegion a b)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ((x ^ exponentC a b) ^ 2) ^ (1 - b / exponentC a b) *
        (x ^ exponentC a b * y ^ exponentC a b) ^ (b / exponentC a b) =
      x ^ (a + 1) * y ^ b := by
  set c := exponentC a b
  have hb0 : 0 ≤ b := (inTriangleRegion_nonneg h).2
  obtain ⟨_, _, h1c⟩ := inTriangleRegion_iff_le_exponentC.mp h
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one h1c
  have hc_ne : c ≠ 0 := hc_pos.ne'
  have h2c : 2 * c = a + b + 1 := two_mul_exponentC a b
  rw [← Real.rpow_two (x ^ c), ← Real.rpow_mul hx, ← Real.rpow_mul hx,
    ← Real.mul_rpow hx hy, ← Real.rpow_mul (mul_nonneg hx hy)]
  have e1 : c * (2 : ℝ) * (1 - b / c) = 2 * c - 2 * b := by field_simp
  have e2 : c * (b / c) = b := by field_simp
  rw [e1, e2, Real.mul_rpow hx hy]
  have h2cb : 0 ≤ 2 * c - 2 * b := by
    rw [inTriangleRegion_def] at h
    linarith
  calc
    x ^ (2 * c - 2 * b) * (x ^ b * y ^ b) = (x ^ (2 * c - 2 * b) * x ^ b) * y ^ b := by ring
    _ = x ^ ((2 * c - 2 * b) + b) * y ^ b := by
        rw [← Real.rpow_add_of_nonneg hx h2cb hb0]
    _ = x ^ (a + 1) * y ^ b := by
        have ea : (2 * c - 2 * b) + b = a + 1 := by linarith
        rw [ea]

private lemma n4_p2b_geom_eq {a b x y : ℝ} (h : InTriangleRegion a b)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ((y ^ exponentC a b) ^ 2) ^ (1 - a / exponentC a b) *
        (x ^ exponentC a b * y ^ exponentC a b) ^ (a / exponentC a b) =
      x ^ a * y ^ (b + 1) := by
  set c := exponentC a b
  have ha0 : 0 ≤ a := (inTriangleRegion_nonneg h).1
  obtain ⟨_, _, h1c⟩ := inTriangleRegion_iff_le_exponentC.mp h
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one h1c
  have hc_ne : c ≠ 0 := hc_pos.ne'
  have h2c : 2 * c = a + b + 1 := two_mul_exponentC a b
  rw [← Real.rpow_two (y ^ c), ← Real.rpow_mul hy, ← Real.rpow_mul hy,
    ← Real.mul_rpow hx hy, ← Real.rpow_mul (mul_nonneg hx hy)]
  have e1 : c * (2 : ℝ) * (1 - a / c) = 2 * c - 2 * a := by field_simp
  have e2 : c * (a / c) = a := by field_simp
  rw [e1, e2, Real.mul_rpow hx hy]
  have h2ca : 0 ≤ 2 * c - 2 * a := by
    rw [inTriangleRegion_def] at h
    linarith
  calc
    y ^ (2 * c - 2 * a) * (x ^ a * y ^ a) = x ^ a * (y ^ (2 * c - 2 * a) * y ^ a) := by ring
    _ = x ^ a * y ^ ((2 * c - 2 * a) + a) := by
        rw [← Real.rpow_add_of_nonneg hy h2ca ha0]
    _ = x ^ a * y ^ (b + 1) := by
        have eb : (2 * c - 2 * a) + a = b + 1 := by linarith
        rw [eb]

private lemma n4_p2a_le {a b x y : ℝ} (h : InTriangleRegion a b) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x ^ (a + 1) * y ^ b ≤
      (1 - b / exponentC a b) * (x ^ exponentC a b) ^ 2 +
        (b / exponentC a b) * (x ^ exponentC a b * y ^ exponentC a b) := by
  set c := exponentC a b
  have hb0 : 0 ≤ b := (inTriangleRegion_nonneg h).2
  obtain ⟨_, hbc, h1c⟩ := inTriangleRegion_iff_le_exponentC.mp h
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one h1c
  have hw1 : 0 ≤ 1 - b / c := sub_nonneg.mpr ((div_le_one hc_pos).mpr hbc)
  have hw2 : 0 ≤ b / c := div_nonneg hb0 hc_pos.le
  have hw_sum : (1 - b / c) + b / c = 1 := by ring
  rw [← n4_p2a_geom_eq h hx hy]
  exact Real.geom_mean_le_arith_mean2_weighted hw1 hw2
    (sq_nonneg _) (mul_nonneg (Real.rpow_nonneg hx c) (Real.rpow_nonneg hy c)) hw_sum

private lemma n4_p2b_le {a b x y : ℝ} (h : InTriangleRegion a b) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x ^ a * y ^ (b + 1) ≤
      (1 - a / exponentC a b) * (y ^ exponentC a b) ^ 2 +
        (a / exponentC a b) * (x ^ exponentC a b * y ^ exponentC a b) := by
  set c := exponentC a b
  have ha0 : 0 ≤ a := (inTriangleRegion_nonneg h).1
  obtain ⟨hac, _, h1c⟩ := inTriangleRegion_iff_le_exponentC.mp h
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one h1c
  have hw1 : 0 ≤ 1 - a / c := sub_nonneg.mpr ((div_le_one hc_pos).mpr hac)
  have hw2 : 0 ≤ a / c := div_nonneg ha0 hc_pos.le
  have hw_sum : (1 - a / c) + a / c = 1 := by ring
  rw [← n4_p2b_geom_eq h hx hy]
  exact Real.geom_mean_le_arith_mean2_weighted hw1 hw2
    (sq_nonneg _) (mul_nonneg (Real.rpow_nonneg hx c) (Real.rpow_nonneg hy c)) hw_sum

private lemma n4_p2a_eq_imp {a b x y : ℝ} (h : InTriangleRegion a b) (hb_pos : 0 < b)
    (hbc : b < exponentC a b) (hx : 0 < x) (hy : 0 ≤ y)
    (heq : x ^ (a + 1) * y ^ b =
      (1 - b / exponentC a b) * (x ^ exponentC a b) ^ 2 +
        (b / exponentC a b) * (x ^ exponentC a b * y ^ exponentC a b)) :
    x = y := by
  set c := exponentC a b
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one (inTriangleRegion_iff_le_exponentC.mp h).2.2
  have hw1 : 0 < 1 - b / c := sub_pos.mpr ((div_lt_one hc_pos).mpr hbc)
  have hw2 : 0 < b / c := div_pos hb_pos hc_pos
  have hw_sum : (1 - b / c) + b / c = 1 := by ring
  rw [← n4_p2a_geom_eq h hx.le hy, Real.geom_mean_eq_arith_mean2_weighted_iff_of_pos hw1 hw2
    (sq_nonneg _) (mul_nonneg (Real.rpow_nonneg hx.le c) (Real.rpow_nonneg hy c)) hw_sum] at heq
  have hxc_pos : 0 < x ^ c := Real.rpow_pos_of_pos hx c
  have hxc_eq : x ^ c = y ^ c := by
    rw [sq] at heq
    exact mul_left_cancel₀ hxc_pos.ne' heq
  exact (Real.rpow_left_inj hx.le hy hc_pos.ne').mp hxc_eq

private lemma n4_p2b_eq_imp {a b x y : ℝ} (h : InTriangleRegion a b) (ha_pos : 0 < a)
    (hac : a < exponentC a b) (hx : 0 ≤ x) (hy : 0 < y)
    (heq : x ^ a * y ^ (b + 1) =
      (1 - a / exponentC a b) * (y ^ exponentC a b) ^ 2 +
        (a / exponentC a b) * (x ^ exponentC a b * y ^ exponentC a b)) :
    x = y := by
  set c := exponentC a b
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one (inTriangleRegion_iff_le_exponentC.mp h).2.2
  have hw1 : 0 < 1 - a / c := sub_pos.mpr ((div_lt_one hc_pos).mpr hac)
  have hw2 : 0 < a / c := div_pos ha_pos hc_pos
  have hw_sum : (1 - a / c) + a / c = 1 := by ring
  rw [← n4_p2b_geom_eq h hx hy.le, Real.geom_mean_eq_arith_mean2_weighted_iff_of_pos hw1 hw2
    (sq_nonneg _) (mul_nonneg (Real.rpow_nonneg hx c) (Real.rpow_nonneg hy.le c)) hw_sum] at heq
  have hyc_pos : 0 < y ^ c := Real.rpow_pos_of_pos hy c
  have hyc_eq : y ^ c = x ^ c := by
    rw [sq, mul_comm (x ^ c) (y ^ c)] at heq
    exact mul_left_cancel₀ hyc_pos.ne' heq
  exact (Real.rpow_left_inj hx hy.le hc_pos.ne').mp hyc_eq.symm

private noncomputable def n4ShiftRHS (a b X Y Z T : ℝ) : ℝ :=
  (1 - b / exponentC a b) * X ^ 2 + (1 - a / exponentC a b) * Y ^ 2 +
    (4 - 3 / exponentC a b) * (X * Y) +
    (1 - a / exponentC a b) * (Y * Z + Y * T) +
    (1 - b / exponentC a b) * (X * Z + X * T)

private lemma n4ShiftRHS_def (a b X Y Z T : ℝ) :
    n4ShiftRHS a b X Y Z T =
      (1 - b / exponentC a b) * X ^ 2 + (1 - a / exponentC a b) * Y ^ 2 +
        (4 - 3 / exponentC a b) * (X * Y) +
        (1 - a / exponentC a b) * (Y * Z + Y * T) +
        (1 - b / exponentC a b) * (X * Z + X * T) := rfl

private lemma n4_shift_split {a b x y z t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x + y + z + t) * (x ^ a * y ^ b) =
      x ^ (a + 1) * y ^ b + x ^ a * y ^ (b + 1) + x ^ a * y ^ b * z + x ^ a * y ^ b * t := by
  rw [Real.rpow_add_of_nonneg hx ha zero_le_one, Real.rpow_one,
    Real.rpow_add_of_nonneg hy hb zero_le_one, Real.rpow_one]
  ring

private lemma n4_shift_rhs_eq {a b x y z t : ℝ} (h : InTriangleRegion a b)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (ht : 0 ≤ t) :
    ((1 - b / exponentC a b) * (x ^ exponentC a b) ^ 2 +
        (b / exponentC a b) * (x ^ exponentC a b * y ^ exponentC a b)) +
      ((1 - a / exponentC a b) * (y ^ exponentC a b) ^ 2 +
        (a / exponentC a b) * (x ^ exponentC a b * y ^ exponentC a b)) +
      ((1 - a / exponentC a b) * (y * z) ^ exponentC a b +
        (1 - b / exponentC a b) * (x * z) ^ exponentC a b +
        (1 - 1 / exponentC a b) * (x * y) ^ exponentC a b) +
      ((1 - a / exponentC a b) * (y * t) ^ exponentC a b +
        (1 - b / exponentC a b) * (x * t) ^ exponentC a b +
        (1 - 1 / exponentC a b) * (x * y) ^ exponentC a b) =
      n4ShiftRHS a b (x ^ exponentC a b) (y ^ exponentC a b)
        (z ^ exponentC a b) (t ^ exponentC a b) := by
  have hc_ne : (a + b + 1) / 2 ≠ 0 := by
    rw [← exponentC_def]
    exact (lt_of_lt_of_le zero_lt_one (inTriangleRegion_iff_le_exponentC.mp h).2.2).ne'
  have hden : a + b + 1 ≠ 0 := fun h0 ↦ hc_ne (by simp [h0])
  rw [Real.mul_rpow hy hz, Real.mul_rpow hx hz, Real.mul_rpow hx hy, Real.mul_rpow hy ht,
    Real.mul_rpow hx ht, n4ShiftRHS_def, exponentC_def]
  field_simp
  ring

private lemma n4_shift_le {a b x y z t : ℝ} (h : InTriangleRegion a b)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (ht : 0 ≤ t) :
    (x + y + z + t) * (x ^ a * y ^ b) ≤
      n4ShiftRHS a b (x ^ exponentC a b) (y ^ exponentC a b)
        (z ^ exponentC a b) (t ^ exponentC a b) := by
  obtain ⟨ha, hb⟩ := inTriangleRegion_nonneg h
  rw [n4_shift_split ha hb hx hy, ← n4_shift_rhs_eq h hx hy hz ht]
  exact add_le_add
    (add_le_add
      (add_le_add (n4_p2a_le h hx hy) (n4_p2b_le h hx hy))
      (n4_p1_le h hx hy hz))
    (n4_p1_le h hx hy ht)

private lemma n4_shift_eq_p2a {a b x y z t : ℝ} (h : InTriangleRegion a b)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (ht : 0 ≤ t)
    (heq : (x + y + z + t) * (x ^ a * y ^ b) =
      n4ShiftRHS a b (x ^ exponentC a b) (y ^ exponentC a b)
        (z ^ exponentC a b) (t ^ exponentC a b)) :
    x ^ (a + 1) * y ^ b =
      (1 - b / exponentC a b) * (x ^ exponentC a b) ^ 2 +
        (b / exponentC a b) * (x ^ exponentC a b * y ^ exponentC a b) := by
  obtain ⟨ha, hb⟩ := inTriangleRegion_nonneg h
  rw [n4_shift_split ha hb hx hy, ← n4_shift_rhs_eq h hx hy hz ht] at heq
  have h1 := n4_p2a_le h hx hy
  have h2 := n4_p2b_le h hx hy
  have h3 := n4_p1_le h hx hy hz
  have h4 := n4_p1_le h hx hy ht
  linarith

private lemma n4_shift_eq_p2b {a b x y z t : ℝ} (h : InTriangleRegion a b)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (ht : 0 ≤ t)
    (heq : (x + y + z + t) * (x ^ a * y ^ b) =
      n4ShiftRHS a b (x ^ exponentC a b) (y ^ exponentC a b)
        (z ^ exponentC a b) (t ^ exponentC a b)) :
    x ^ a * y ^ (b + 1) =
      (1 - a / exponentC a b) * (y ^ exponentC a b) ^ 2 +
        (a / exponentC a b) * (x ^ exponentC a b * y ^ exponentC a b) := by
  obtain ⟨ha, hb⟩ := inTriangleRegion_nonneg h
  rw [n4_shift_split ha hb hx hy, ← n4_shift_rhs_eq h hx hy hz ht] at heq
  have h1 := n4_p2a_le h hx hy
  have h2 := n4_p2b_le h hx hy
  have h3 := n4_p1_le h hx hy hz
  have h4 := n4_p1_le h hx hy ht
  linarith

private lemma n4_four_shift_rhs_sum {a b X Y Z T : ℝ} (hc_ne : exponentC a b ≠ 0) :
    n4ShiftRHS a b X Y Z T + n4ShiftRHS a b Y Z T X +
        n4ShiftRHS a b Z T X Y + n4ShiftRHS a b T X Y Z =
      (X + Y + Z + T) ^ 2 - (1 - 1 / exponentC a b) * (X - Y + Z - T) ^ 2 := by
  rw [exponentC_def] at hc_ne
  have hden : a + b + 1 ≠ 0 := fun h0 ↦ hc_ne (by simp [h0])
  simp only [n4ShiftRHS_def, exponentC_def]
  field_simp
  ring

/-- Sharpened cyclic arrangement inequality for `n = 4` in the triangle region, retaining the
nonnegative alternating remainder term `(1 - 1 / c) * (x^c - y^c + z^c - t^c)^2`. -/
theorem prop_n4_ineq {a b : ℝ} (h : InTriangleRegion a b)
    {x y z t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (ht : 0 ≤ t) :
    (x + y + z + t) * (x ^ a * y ^ b + y ^ a * z ^ b + z ^ a * t ^ b + t ^ a * x ^ b) ≤
      (x ^ exponentC a b + y ^ exponentC a b + z ^ exponentC a b + t ^ exponentC a b) ^ 2 -
        (1 - 1 / exponentC a b) *
          (x ^ exponentC a b - y ^ exponentC a b + z ^ exponentC a b - t ^ exponentC a b) ^ 2 := by
  have hc_ne : exponentC a b ≠ 0 :=
    (lt_of_lt_of_le zero_lt_one (inTriangleRegion_iff_le_exponentC.mp h).2.2).ne'
  have h1 := n4_shift_le h hx hy hz ht
  have h2 := n4_shift_le h hy hz ht hx
  have h3 := n4_shift_le h hz ht hx hy
  have h4 := n4_shift_le h ht hx hy hz
  have h_sum := n4_four_shift_rhs_sum (a := a) (b := b)
    (X := x ^ exponentC a b) (Y := y ^ exponentC a b)
    (Z := z ^ exponentC a b) (T := t ^ exponentC a b) hc_ne
  have h_lhs :
      (x + y + z + t) * (x ^ a * y ^ b + y ^ a * z ^ b + z ^ a * t ^ b + t ^ a * x ^ b) =
        (x + y + z + t) * (x ^ a * y ^ b) + (y + z + t + x) * (y ^ a * z ^ b) +
          (z + t + x + y) * (z ^ a * t ^ b) + (t + x + y + z) * (t ^ a * x ^ b) := by
    ring
  linarith

/-- The cyclic arrangement inequality holds for `n = 4` whenever `(a, b)` lies in the triangle
region `b ≤ a + 1`, `a ≤ b + 1`, `1 ≤ a + b`. -/
theorem holdsFor_four {a b : ℝ} (h : InTriangleRegion a b) : HoldsFor a b 4 := by
  rw [holdsFor_def]
  intro x hx
  have h1c : 1 ≤ exponentC a b := (inTriangleRegion_iff_le_exponentC.mp h).2.2
  have hc_pos : 0 < exponentC a b := lt_of_lt_of_le zero_lt_one h1c
  have h_rem : 0 ≤ 1 - 1 / exponentC a b := sub_nonneg.mpr ((div_le_one hc_pos).mpr h1c)
  have hcyc0 : cycNext (0 : Fin 4) = 1 := Fin.ext (by simp [cycNext_val])
  have hcyc1 : cycNext (1 : Fin 4) = 2 := Fin.ext (by simp [cycNext_val])
  have hcyc2 : cycNext (2 : Fin 4) = 3 := Fin.ext (by simp [cycNext_val])
  have hcyc3 : cycNext (3 : Fin 4) = 0 := Fin.ext (by simp [cycNext_val])
  simp only [cyclicSum_def, Fin.sum_univ_four, hcyc0, hcyc1, hcyc2, hcyc3]
  have hineq := prop_n4_ineq h (hx 0) (hx 1) (hx 2) (hx 3)
  have hsq : 0 ≤
      (1 - 1 / exponentC a b) *
        (x 0 ^ exponentC a b - x 1 ^ exponentC a b +
          x 2 ^ exponentC a b - x 3 ^ exponentC a b) ^ 2 :=
    mul_nonneg h_rem (sq_nonneg _)
  linarith

/-- For `(a, b)` in the triangle region and nonnegative `x : Fin 4 → ℝ`, equality holds in the
`n = 4` cyclic arrangement inequality if and only if `(a, b) = (0, 1)`, `(a, b) = (1, 0)`, or
all four coordinates of `x` are equal. -/
theorem prop_n4_eq_iff {a b : ℝ} (h : InTriangleRegion a b)
    {x : Fin 4 → ℝ} (hx : ∀ i, 0 ≤ x i) :
    (∑ i : Fin 4, x i) * cyclicSum a b x = (∑ i : Fin 4, x i ^ exponentC a b) ^ 2 ↔
      (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (∀ i j : Fin 4, x i = x j) := by
  constructor
  · intro heq
    by_cases ha0 : a = 0
    · have hb1 : b = 1 := by rw [inTriangleRegion_def] at h; linarith
      exact Or.inl ⟨ha0, hb1⟩
    by_cases hb0 : b = 0
    · have ha1 : a = 1 := by rw [inTriangleRegion_def] at h; linarith
      exact Or.inr (Or.inl ⟨ha1, hb0⟩)
    obtain ⟨ha_nn, hb_nn⟩ := inTriangleRegion_nonneg h
    have ha_pos : 0 < a := lt_of_le_of_ne ha_nn (Ne.symm ha0)
    have hb_pos : 0 < b := lt_of_le_of_ne hb_nn (Ne.symm hb0)
    by_cases hall0 : ∀ i : Fin 4, x i = 0
    · exact Or.inr (Or.inr fun i j ↦ by rw [hall0 i, hall0 j])
    push Not at hall0
    obtain ⟨i₀, hi₀⟩ := hall0
    have hi₀_pos : 0 < x i₀ := lt_of_le_of_ne (hx i₀) (Ne.symm hi₀)
    have hcyc0 : cycNext (0 : Fin 4) = 1 := Fin.ext (by simp [cycNext_val])
    have hcyc1 : cycNext (1 : Fin 4) = 2 := Fin.ext (by simp [cycNext_val])
    have hcyc2 : cycNext (2 : Fin 4) = 3 := Fin.ext (by simp [cycNext_val])
    have hcyc3 : cycNext (3 : Fin 4) = 0 := Fin.ext (by simp [cycNext_val])
    simp only [cyclicSum_def, Fin.sum_univ_four, hcyc0, hcyc1, hcyc2, hcyc3] at heq
    obtain ⟨hac, hbc, h1c⟩ := inTriangleRegion_iff_le_exponentC.mp h
    have hc_pos : 0 < exponentC a b := lt_of_lt_of_le zero_lt_one h1c
    have h_rem : 0 ≤ 1 - 1 / exponentC a b := sub_nonneg.mpr ((div_le_one hc_pos).mpr h1c)
    have hsq : 0 ≤
        (1 - 1 / exponentC a b) *
          (x 0 ^ exponentC a b - x 1 ^ exponentC a b +
            x 2 ^ exponentC a b - x 3 ^ exponentC a b) ^ 2 :=
      mul_nonneg h_rem (sq_nonneg _)
    have h1 := n4_shift_le h (hx 0) (hx 1) (hx 2) (hx 3)
    have h2 := n4_shift_le h (hx 1) (hx 2) (hx 3) (hx 0)
    have h3 := n4_shift_le h (hx 2) (hx 3) (hx 0) (hx 1)
    have h4 := n4_shift_le h (hx 3) (hx 0) (hx 1) (hx 2)
    have h_sum := n4_four_shift_rhs_sum (a := a) (b := b)
      (X := x 0 ^ exponentC a b) (Y := x 1 ^ exponentC a b)
      (Z := x 2 ^ exponentC a b) (T := x 3 ^ exponentC a b) hc_pos.ne'
    have h_lhs :
        (x 0 + x 1 + x 2 + x 3) *
            (x 0 ^ a * x 1 ^ b + x 1 ^ a * x 2 ^ b +
              x 2 ^ a * x 3 ^ b + x 3 ^ a * x 0 ^ b) =
          (x 0 + x 1 + x 2 + x 3) * (x 0 ^ a * x 1 ^ b) +
            (x 1 + x 2 + x 3 + x 0) * (x 1 ^ a * x 2 ^ b) +
            (x 2 + x 3 + x 0 + x 1) * (x 2 ^ a * x 3 ^ b) +
            (x 3 + x 0 + x 1 + x 2) * (x 3 ^ a * x 0 ^ b) := by
      ring
    have heq1 : (x 0 + x 1 + x 2 + x 3) * (x 0 ^ a * x 1 ^ b) =
        n4ShiftRHS a b (x 0 ^ exponentC a b) (x 1 ^ exponentC a b)
          (x 2 ^ exponentC a b) (x 3 ^ exponentC a b) := by linarith
    have heq2 : (x 1 + x 2 + x 3 + x 0) * (x 1 ^ a * x 2 ^ b) =
        n4ShiftRHS a b (x 1 ^ exponentC a b) (x 2 ^ exponentC a b)
          (x 3 ^ exponentC a b) (x 0 ^ exponentC a b) := by linarith
    have heq3 : (x 2 + x 3 + x 0 + x 1) * (x 2 ^ a * x 3 ^ b) =
        n4ShiftRHS a b (x 2 ^ exponentC a b) (x 3 ^ exponentC a b)
          (x 0 ^ exponentC a b) (x 1 ^ exponentC a b) := by linarith
    have heq4 : (x 3 + x 0 + x 1 + x 2) * (x 3 ^ a * x 0 ^ b) =
        n4ShiftRHS a b (x 3 ^ exponentC a b) (x 0 ^ exponentC a b)
          (x 1 ^ exponentC a b) (x 2 ^ exponentC a b) := by linarith
    refine Or.inr (Or.inr ?_)
    have h_const : x 0 = x 1 ∧ x 1 = x 2 ∧ x 2 = x 3 ∧ x 3 = x 0 := by
      by_cases hbc_lt : b < exponentC a b
      · have imp01 : 0 < x 0 → x 0 = x 1 := fun hpos ↦
          n4_p2a_eq_imp h hb_pos hbc_lt hpos (hx 1)
            (n4_shift_eq_p2a h (hx 0) (hx 1) (hx 2) (hx 3) heq1)
        have imp12 : 0 < x 1 → x 1 = x 2 := fun hpos ↦
          n4_p2a_eq_imp h hb_pos hbc_lt hpos (hx 2)
            (n4_shift_eq_p2a h (hx 1) (hx 2) (hx 3) (hx 0) heq2)
        have imp23 : 0 < x 2 → x 2 = x 3 := fun hpos ↦
          n4_p2a_eq_imp h hb_pos hbc_lt hpos (hx 3)
            (n4_shift_eq_p2a h (hx 2) (hx 3) (hx 0) (hx 1) heq3)
        have imp30 : 0 < x 3 → x 3 = x 0 := fun hpos ↦
          n4_p2a_eq_imp h hb_pos hbc_lt hpos (hx 0)
            (n4_shift_eq_p2a h (hx 3) (hx 0) (hx 1) (hx 2) heq4)
        fin_cases i₀
        · have e01 := imp01 hi₀_pos
          have e12 := imp12 (e01 ▸ hi₀_pos)
          have e23 := imp23 (e12 ▸ e01 ▸ hi₀_pos)
          exact ⟨e01, e12, e23, by linarith⟩
        · have e12 := imp12 hi₀_pos
          have e23 := imp23 (e12 ▸ hi₀_pos)
          have e30 := imp30 (e23 ▸ e12 ▸ hi₀_pos)
          exact ⟨by linarith, e12, e23, e30⟩
        · have e23 := imp23 hi₀_pos
          have e30 := imp30 (e23 ▸ hi₀_pos)
          have e01 := imp01 (e30 ▸ e23 ▸ hi₀_pos)
          exact ⟨e01, by linarith, e23, e30⟩
        · have e30 := imp30 hi₀_pos
          have e01 := imp01 (e30 ▸ hi₀_pos)
          have e12 := imp12 (e01 ▸ e30 ▸ hi₀_pos)
          exact ⟨e01, e12, by linarith, e30⟩
      · have hac_lt : a < exponentC a b := by
          linarith [two_mul_exponentC a b]
        have imp01 : 0 < x 1 → x 0 = x 1 := fun hpos ↦
          n4_p2b_eq_imp h ha_pos hac_lt (hx 0) hpos
            (n4_shift_eq_p2b h (hx 0) (hx 1) (hx 2) (hx 3) heq1)
        have imp12 : 0 < x 2 → x 1 = x 2 := fun hpos ↦
          n4_p2b_eq_imp h ha_pos hac_lt (hx 1) hpos
            (n4_shift_eq_p2b h (hx 1) (hx 2) (hx 3) (hx 0) heq2)
        have imp23 : 0 < x 3 → x 2 = x 3 := fun hpos ↦
          n4_p2b_eq_imp h ha_pos hac_lt (hx 2) hpos
            (n4_shift_eq_p2b h (hx 2) (hx 3) (hx 0) (hx 1) heq3)
        have imp30 : 0 < x 0 → x 3 = x 0 := fun hpos ↦
          n4_p2b_eq_imp h ha_pos hac_lt (hx 3) hpos
            (n4_shift_eq_p2b h (hx 3) (hx 0) (hx 1) (hx 2) heq4)
        fin_cases i₀
        · have e30 := imp30 hi₀_pos
          have e23 := imp23 (e30.symm ▸ hi₀_pos)
          have e12 := imp12 (e23.symm ▸ e30.symm ▸ hi₀_pos)
          exact ⟨by linarith, e12, e23, e30⟩
        · have e01 := imp01 hi₀_pos
          have e30 := imp30 (e01.symm ▸ hi₀_pos)
          have e23 := imp23 (e30.symm ▸ e01.symm ▸ hi₀_pos)
          exact ⟨e01, by linarith, e23, e30⟩
        · have e12 := imp12 hi₀_pos
          have e01 := imp01 (e12.symm ▸ hi₀_pos)
          have e30 := imp30 (e01.symm ▸ e12.symm ▸ hi₀_pos)
          exact ⟨e01, e12, by linarith, e30⟩
        · have e23 := imp23 hi₀_pos
          have e12 := imp12 (e23.symm ▸ hi₀_pos)
          have e01 := imp01 (e12.symm ▸ e23.symm ▸ hi₀_pos)
          exact ⟨e01, e12, e23, by linarith⟩
    obtain ⟨h01, h12, h23, _⟩ := h_const
    intro i j
    fin_cases i <;> fin_cases j <;> simp [h01, h12, h23]
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hconst)
    · have hc : exponentC 0 1 = 1 := by rw [exponentC_def]; norm_num
      simp only [hc, Real.rpow_one, cyclicSum_def, Real.rpow_zero, one_mul, sum_cycNext, ← sq]
    · have hc : exponentC 1 0 = 1 := by rw [exponentC_def]; norm_num
      simp only [hc, Real.rpow_one, cyclicSum_def, Real.rpow_zero, mul_one, ← sq]
    · have hxi : ∀ i : Fin 4, x i = x 0 := fun i ↦ hconst i 0
      simp only [cyclicSum_def, hxi, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_ofNat]
      rcases eq_or_lt_of_le (hx 0) with hu0 | hu_pos
      · have hc_ne : exponentC a b ≠ 0 :=
          (lt_of_lt_of_le zero_lt_one (inTriangleRegion_iff_le_exponentC.mp h).2.2).ne'
        rw [← hu0, Real.zero_rpow hc_ne]
        simp
      · calc
          4 * x 0 * (4 * (x 0 ^ a * x 0 ^ b)) = 16 * (x 0 ^ (1 : ℝ) * (x 0 ^ a * x 0 ^ b)) := by
              rw [Real.rpow_one]
              ring
          _ = 16 * x 0 ^ (1 + a + b) := by
              rw [← Real.rpow_add hu_pos, ← Real.rpow_add hu_pos, add_assoc]
          _ = 16 * (x 0 ^ exponentC a b * x 0 ^ exponentC a b) := by
              have h2c : exponentC a b + exponentC a b = 1 + a + b := by
                linarith [two_mul_exponentC a b]
              rw [← Real.rpow_add hu_pos, h2c]
          _ = (4 * x 0 ^ exponentC a b) ^ 2 := by ring

end Papers.arxiv_2610_33653
