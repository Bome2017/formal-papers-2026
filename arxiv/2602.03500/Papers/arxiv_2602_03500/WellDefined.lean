module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Risto Korhonen, Chengliang Tan, "n-th
   Tropical Nevanlinna Theory", arXiv:2602.03500, https://arxiv.org/abs/2602.03500. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_03500.Basic
public import Mathlib.Analysis.Convex.Basic

import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Algebra.Polynomial

/-!
# Well-Defined Tropical Functions and Convexity of the Characteristic Function

Formalization of the first half of Section 4 of *n-th Tropical Nevanlinna Theory*
(`arXiv:2602.03500`): the `2`-nd tropical meromorphic counterexample to monotonicity and convexity
of `T(r, f)`, well-defined polynomials and tropical meromorphic functions,
uniform sign of derivatives, and non-negativity, monotonicity,
and convexity of `T(r, f)` and its left derivatives.

## Source correspondence

* Section 4 of
  `tropical_tan.tex` (`arXiv:2602.03500`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped Polynomial

namespace Papers.arxiv_2602_03500

/-! ### 1. Counterexample to Monotonicity and Convexity of `T(r, f)` -/

/-- Piecewise quadratic `2`-nd tropical meromorphic function whose characteristic function is
neither monotone nor convex on `[0, ∞)`. -/
def example4Fun (x : ℝ) : ℝ :=
  if 0 ≤ x then -(x - ⌊x⌋) * (x - ⌊x⌋ - 1) else (x - ⌊x⌋) * (x - ⌊x⌋ - 1)

theorem example4Fun_def (x : ℝ) :
    example4Fun x = if 0 ≤ x then -(x - ⌊x⌋) * (x - ⌊x⌋ - 1) else (x - ⌊x⌋) * (x - ⌊x⌋ - 1) := rfl

private def example4Poly (k : ℤ) : ℝ[X] :=
  (if 0 ≤ k then (-1 : ℝ[X]) else 1) * (Polynomial.X - Polynomial.C (k : ℝ)) *
    (Polynomial.X - Polynomial.C ((k : ℝ) + 1))

private lemma example4Poly_natDegree_le (k : ℤ) : (example4Poly k).natDegree ≤ 2 := by
  have h0 : (if 0 ≤ k then (-1 : ℝ[X]) else 1).natDegree ≤ 0 := by split_ifs <;> simp
  have h1 : (Polynomial.X - Polynomial.C (k : ℝ)).natDegree ≤ 1 :=
    (Polynomial.natDegree_sub_le _ _).trans (by simp)
  have h2 : (Polynomial.X - Polynomial.C ((k : ℝ) + 1)).natDegree ≤ 1 :=
    (Polynomial.natDegree_sub_le _ _).trans (by simp)
  have h01 := Polynomial.natDegree_mul_le (p := if 0 ≤ k then (-1 : ℝ[X]) else 1)
    (q := Polynomial.X - Polynomial.C (k : ℝ))
  exact Polynomial.natDegree_mul_le.trans (by omega)

private lemma example4Fun_eq_poly (k : ℤ) {x : ℝ} (hx : x ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1)) :
    example4Fun x = (example4Poly k).eval x := by
  rcases eq_or_lt_of_le hx.1 with rfl | hkx
  · rw [example4Fun_def, Int.floor_intCast, example4Poly]; split_ifs <;> simp
  · rcases eq_or_lt_of_le hx.2 with rfl | hxk
    · have hfl : ⌊(k : ℝ) + 1⌋ = k + 1 := by
        rw [show (k : ℝ) + 1 = ((k + 1 : ℤ) : ℝ) by push_cast; ring, Int.floor_intCast]
      rw [example4Fun_def, hfl, example4Poly]; push_cast; split_ifs <;> simp
    · rw [example4Fun_def, Int.floor_eq_iff.mpr ⟨hkx.le, hxk⟩, example4Poly]
      by_cases hk : 0 ≤ k
      · have hx0 : 0 ≤ x := le_trans (by exact_mod_cast hk) hkx.le
        simp only [hx0, hk, ↓reduceIte, Polynomial.eval_mul, Polynomial.eval_neg,
          Polynomial.eval_one, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]; ring
      · have hk1 : (k : ℝ) + 1 ≤ 0 := by exact_mod_cast (show k + 1 ≤ 0 by omega)
        have hx0 : ¬ (0 ≤ x) := not_le.mpr (lt_of_lt_of_le hxk hk1)
        simp only [hx0, hk, ↓reduceIte, Polynomial.eval_mul, Polynomial.eval_one,
          Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]; ring

private lemma isPiecewisePolyOn_of_eqOn {n : ℕ} {f : ℝ → ℝ} {P : ℝ[X]} (hP : P.natDegree ≤ n)
    {a b : ℝ} (hEq : Set.EqOn f P.eval (Set.Icc a b)) : IsPiecewisePolyOn n f a b :=
  ⟨P.continuous.continuousOn.congr fun _ ht ↦ hEq ht, fun _ ↦
    ⟨1, fun i ↦ if i = 0 then a else b, fun _ ↦ P, rfl, rfl,
      fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all,
      fun i ↦ ⟨hP, fun t ht ↦ by fin_cases i; exact hEq ht⟩⟩⟩

private lemma example4Fun_isPiecewisePolyOn_int (K : ℤ) :
    ∀ m : ℕ, IsPiecewisePolyOn 2 example4Fun (K : ℝ) ((K : ℝ) + (m : ℝ))
  | 0 => by
    simpa using isPiecewisePolyOn_of_eqOn (P := Polynomial.C (example4Fun K)) (by simp)
      fun t ht ↦ by simp [le_antisymm ht.2 ht.1]
  | m + 1 => (example4Fun_isPiecewisePolyOn_int K m).join
      (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by push_cast; linarith) <|
      isPiecewisePolyOn_of_eqOn (example4Poly_natDegree_le (K + m)) fun t ht ↦
        example4Fun_eq_poly (K + m)
          ⟨by push_cast at ht ⊢; linarith [ht.1], by push_cast at ht ⊢; linarith [ht.2]⟩

/-- `example4Fun` is a `2`-nd tropical meromorphic function. -/
theorem example4Fun_meromorphic : IsTropicalMeromorphic 2 example4Fun := by
  have hpp : ∀ a b : ℝ, a ≤ b → IsPiecewisePolyOn 2 example4Fun a b := fun a b _ ↦ by
    let K : ℤ := ⌊a⌋; let m : ℕ := (⌈b⌉ - K).toNat
    have hKm : (⌈b⌉ : ℝ) ≤ (K : ℝ) + (m : ℝ) := by exact_mod_cast (show ⌈b⌉ ≤ K + (m : ℤ) by omega)
    exact (example4Fun_isPiecewisePolyOn_int K m).mono (Int.floor_le a) ((Int.le_ceil b).trans hKm)
  exact ⟨continuous_iff_continuousAt.mpr fun x ↦ (hpp (x - 1) (x + 1) (by linarith)).continuousOn
    |>.continuousAt (Icc_mem_nhds (by linarith) (by linarith)), hpp⟩

private lemma example4Fun_rightPoly_int (k : ℤ) : rightPoly example4Fun (k : ℝ) = example4Poly k :=
  rightPoly_eq_of_eqOn zero_lt_one fun _ ht ↦ example4Fun_eq_poly k ht

private lemma example4Fun_leftPoly_int (k : ℤ) :
    leftPoly example4Fun (k : ℝ) = example4Poly (k - 1) :=
  leftPoly_eq_of_eqOn zero_lt_one fun _ ht ↦
    example4Fun_eq_poly (k - 1) ⟨by push_cast; linarith [ht.1], by push_cast; linarith [ht.2]⟩

private lemma example4Fun_rightPoly_eq_leftPoly_of_not_int {x : ℝ} (hx : ∀ k : ℤ, x ≠ (k : ℝ)) :
    rightPoly example4Fun x = leftPoly example4Fun x := by
  let k : ℤ := ⌊x⌋
  have hkx : (k : ℝ) < x := lt_of_le_of_ne (Int.floor_le x) (hx k).symm
  have hxk : x < (k : ℝ) + 1 := Int.lt_floor_add_one x
  exact (rightPoly_eq_of_eqOn (sub_pos.mpr hxk) fun _ ht ↦
      example4Fun_eq_poly k ⟨le_trans hkx.le ht.1, by linarith [ht.2]⟩).trans
    (leftPoly_eq_of_eqOn (sub_pos.mpr hkx) fun _ ht ↦
      example4Fun_eq_poly k ⟨by linarith [ht.1], le_trans ht.2 hxk.le⟩).symm

private lemma example4Fun_tropJump_one_int (k : ℤ) :
    tropJump example4Fun 1 (k : ℝ) = if 0 < k then 2 else if k = 0 then 0 else -2 := by
  have hd : ∀ m : ℤ, ∀ x : ℝ, (Polynomial.derivative (example4Poly m)).eval x =
      (if 0 ≤ m then (-1 : ℝ) else 1) * (2 * x - 2 * (m : ℝ) - 1) := fun m x ↦ by
    have h0 : Polynomial.derivative (if 0 ≤ m then (-1 : ℝ[X]) else 1) = 0 := by split_ifs <;> simp
    simp only [example4Poly, Polynomial.derivative_mul, Polynomial.derivative_sub,
      Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, h0]; split_ifs <;> simp <;> ring
  rw [tropJump_def, show (1 + 1 : ℕ) = 2 by rfl, sgnRight_sq, sgnLeft_sq, one_mul, one_mul,
    Function.iterate_one, Nat.factorial_one, Nat.cast_one, div_one, example4Fun_rightPoly_int,
    example4Fun_leftPoly_int, hd, hd]; push_cast
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · simp [not_lt.mpr hk.le, hk.ne, show ¬ (0 : ℤ) ≤ k by omega, show ¬ (1 : ℤ) ≤ k by omega]; ring
  · simp; ring
  · simp [hk, hk.le, show (1 : ℤ) ≤ k by omega]; ring

private lemma example4Fun_tropJump_two (x : ℝ) : tropJump example4Fun 2 x = 0 := by
  have hd2 : ∀ m : ℤ, ∀ y : ℝ,
      (Polynomial.derivative^[2] (example4Poly m)).eval y = if 0 ≤ m then (-2 : ℝ) else 2 := by
    intro m y
    have hq : example4Poly m = (if 0 ≤ m then (-1 : ℝ[X]) else 1) *
        (Polynomial.X ^ 2 - Polynomial.C (2 * (m : ℝ) + 1) * Polynomial.X +
          Polynomial.C ((m : ℝ) * ((m : ℝ) + 1))) := by
      rw [example4Poly]; simp only [Polynomial.C_add, Polynomial.C_mul, Polynomial.C_ofNat]; ring
    rw [hq]; split_ifs <;> simp [Function.iterate_succ_apply'] <;> ring
  by_cases hint : ∃ k : ℤ, x = (k : ℝ)
  · rcases hint with ⟨k, rfl⟩
    rw [tropJump_def, example4Fun_rightPoly_int, example4Fun_leftPoly_int, hd2, hd2]
    rcases lt_trichotomy k 0 with hk | rfl | hk
    · have hk' : (k : ℝ) < 0 := Int.cast_lt_zero.mpr hk
      simp [sgnRight_neg hk', sgnLeft_neg hk', show ¬ (0 : ℤ) ≤ k by omega,
        show ¬ (1 : ℤ) ≤ k by omega]
    · simp; norm_num
    · have hk' : (0 : ℝ) < (k : ℝ) := Int.cast_pos.mpr hk
      simp [sgnRight_pos hk', sgnLeft_pos hk', hk.le, show (1 : ℤ) ≤ k by omega]
  · have hnot : ∀ k : ℤ, x ≠ (k : ℝ) := fun k h ↦ hint ⟨k, h⟩
    rw [tropJump_eq_polyDerivJump_of_ne_zero _ _ (by simpa using hnot 0),
      polyDerivJump_eq_zero_of_eq (example4Fun_rightPoly_eq_leftPoly_of_not_int hnot), mul_zero]

/-- Proximity function of `example4Fun` for `r ≥ 0`. -/
theorem example4Fun_tropProximity {r : ℝ} (hr : 0 ≤ r) :
    tropProximity example4Fun r = -(r - ⌊r⌋) * (r - ⌊r⌋ - 1) / 2 := by
  have hfr_eq : example4Fun r = -(r - ⌊r⌋) * (r - ⌊r⌋ - 1) := by
    rw [example4Fun_def, ite_eq_left hr]
  have hfr_nn : 0 ≤ example4Fun r := by
    rw [hfr_eq]; nlinarith [Int.floor_le r, Int.lt_floor_add_one r]
  have hfneg_np : example4Fun (-r) ≤ 0 := by
    rcases eq_or_lt_of_le hr with rfl | hrp
    · simp [example4Fun_def]
    · rw [example4Fun_def, ite_eq_right (not_le.mpr (neg_lt_zero.mpr hrp))]
      nlinarith [Int.floor_le (-r), Int.lt_floor_add_one (-r)]
  rw [tropProximity_def, max_eq_left hfr_nn, max_eq_right hfneg_np, add_zero, hfr_eq]

/-- The `2`-nd counting function of `example4Fun` vanishes identically. -/
theorem example4Fun_tropCounting_two (r : ℝ) : tropCounting example4Fun 2 r = 0 := by
  rw [tropCounting_eq_sum example4Fun_meromorphic ⟨by omega, le_rfl⟩ r (S := ∅)]
  · simp
  · intro x _ hlt; rw [example4Fun_tropJump_two] at hlt; exact (lt_irrefl 0 hlt).elim

/-- The sum of the `1`-st and `2`-nd counting functions of `example4Fun` equals `N^{(1)}`. -/
theorem example4Fun_tropCounting_sum (r : ℝ) :
    ∑ j ∈ Finset.Icc 1 2, tropCounting example4Fun j r = tropCounting example4Fun 1 r := by
  rw [show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide,
    Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), example4Fun_tropCounting_two, add_zero]

/-- The `1`-st counting function of `example4Fun` for `r ≥ 0`. -/
theorem example4Fun_tropCounting_one {r : ℝ} (hr : 0 ≤ r) :
    tropCounting example4Fun 1 r = (⌊r⌋ : ℝ) * r - (⌊r⌋ : ℝ) * ((⌊r⌋ : ℝ) + 1) / 2 := by
  classical
  let m : ℕ := ⌊r⌋₊
  have hm_cast : (m : ℝ) = (⌊r⌋ : ℝ) := by exact_mod_cast Int.natCast_floor_eq_floor hr
  let S : Finset ℝ := (Finset.Icc 1 m).image (fun i : ℕ ↦ -(i : ℝ))
  have hS : ∀ x ∈ Set.Ioo (-r) r, tropJump example4Fun 1 x < 0 → x ∈ S := fun x hx hlt ↦ by
    by_cases hint : ∃ k : ℤ, x = (k : ℝ)
    · rcases hint with ⟨k, rfl⟩; rw [example4Fun_tropJump_one_int] at hlt
      have hk_neg : k < 0 := by
        by_contra hge
        rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hpos
        · simp at hlt
        · simp [hpos] at hlt; norm_num at hlt
      let i : ℕ := (-k).toNat
      have hi_eq : -(i : ℝ) = (k : ℝ) := by
        have : ((i : ℤ) : ℝ) = (-k : ℤ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
        push_cast at this; linarith
      exact Finset.mem_image.mpr ⟨i, Finset.mem_Icc.mpr
        ⟨by omega, Nat.le_floor (by linarith [hx.1, hi_eq])⟩, hi_eq⟩
    · have hnot : ∀ k : ℤ, x ≠ (k : ℝ) := fun k h ↦ hint ⟨k, h⟩
      rw [tropJump_eq_polyDerivJump_of_ne_zero _ _ (by simpa using hnot 0),
        polyDerivJump_eq_zero_of_eq (example4Fun_rightPoly_eq_leftPoly_of_not_int hnot),
        mul_zero] at hlt
      exact (lt_irrefl 0 hlt).elim
  rw [tropCounting_eq_sum example4Fun_meromorphic ⟨le_rfl, by omega⟩ r hS]
  have hsub : ∑ x ∈ S.filter (fun x ↦ -r < x ∧ x < r),
      max (-tropJump example4Fun 1 x) 0 * (r - |x|) ^ 1 =
      ∑ x ∈ S, max (-tropJump example4Fun 1 x) 0 * (r - |x|) ^ 1 := by
    refine Finset.sum_subset (Finset.filter_subset _ S) fun x hxS hxnot ↦ ?_
    rcases Finset.mem_image.mp hxS with ⟨i, hi, rfl⟩
    rcases Finset.mem_Icc.mp hi with ⟨hi1, him⟩
    have hir : (i : ℝ) ≤ r := (Nat.le_floor_iff hr).mp him
    have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
    have heq : (i : ℝ) = r := by
      by_contra hne
      exact hxnot (Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨i, hi, rfl⟩, by linarith [lt_of_le_of_ne hir hne], by linarith⟩)
    rw [abs_neg, abs_of_pos hi_pos, heq, sub_self, pow_one, mul_zero]
  have hsum_id : ∀ k : ℕ, ∑ i ∈ Finset.Icc 1 k, (r - (i : ℝ)) =
      (k : ℝ) * r - (k : ℝ) * ((k : ℝ) + 1) / 2 := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_Icc_succ_top (Nat.succ_pos k), ih]; push_cast; ring
  rw [hsub, Finset.sum_image (fun _ _ _ _ h ↦ Nat.cast_injective (neg_injective h))]
  have hterm : ∑ i ∈ Finset.Icc 1 m,
      max (-tropJump example4Fun 1 (-(i : ℝ))) 0 * (r - |-(i : ℝ)|) ^ 1 =
      2 * ∑ i ∈ Finset.Icc 1 m, (r - (i : ℝ)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hjump : tropJump example4Fun 1 (-(i : ℝ)) = -2 := by
      rw [show (-(i : ℝ)) = ((-(i : ℤ) : ℤ) : ℝ) by push_cast; ring, example4Fun_tropJump_one_int]
      simp [show -(i : ℤ) ≠ 0 by omega]
    rw [hjump, neg_neg, max_eq_left (by norm_num : (0 : ℝ) ≤ 2), abs_neg,
      abs_of_nonneg (Nat.cast_nonneg i), pow_one]
  rw [hterm, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0), hsum_id, hm_cast]

/-- Closed-form formula for the characteristic function of `example4Fun` on `[0, ∞)`. -/
theorem example4Fun_tropChar {r : ℝ} (hr : 0 ≤ r) :
    tropChar 2 example4Fun r =
      -(1 / 2) * r ^ 2 + (2 * (⌊r⌋ : ℝ) + 1 / 2) * r - (⌊r⌋ : ℝ) * ((⌊r⌋ : ℝ) + 1) := by
  rw [tropChar_def, example4Fun_tropProximity hr, example4Fun_tropCounting_sum,
    example4Fun_tropCounting_one hr]; ring

/-- The characteristic function of `example4Fun` is not monotone on `[0, ∞)`. -/
theorem example4Fun_tropChar_not_mono : ¬ MonotoneOn (tropChar 2 example4Fun) (Set.Ici 0) := by
  intro hmono
  have hle := hmono (by norm_num : (1 / 2 : ℝ) ∈ Set.Ici 0) (by norm_num : (1 : ℝ) ∈ Set.Ici 0)
    (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have h1 : ⌊(1 / 2 : ℝ)⌋ = 0 := Int.floor_eq_iff.mpr (by norm_num)
  have h2 : ⌊(1 : ℝ)⌋ = 1 := Int.floor_eq_iff.mpr (by norm_num)
  rw [example4Fun_tropChar (by norm_num), example4Fun_tropChar (by norm_num), h1, h2] at hle
  norm_num at hle

/-- The characteristic function of `example4Fun` is not convex on `[0, ∞)`. -/
theorem example4Fun_tropChar_not_convex : ¬ ConvexOn ℝ (Set.Ici 0) (tropChar 2 example4Fun) := by
  intro hconv
  have hle := hconv.2 (by norm_num : (0 : ℝ) ∈ Set.Ici 0) (by norm_num : (1 : ℝ) ∈ Set.Ici 0)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add] at hle
  have h0 : ⌊(0 : ℝ)⌋ = 0 := Int.floor_eq_iff.mpr (by norm_num)
  have h1 : ⌊(1 / 2 : ℝ)⌋ = 0 := Int.floor_eq_iff.mpr (by norm_num)
  have h2 : ⌊(1 : ℝ)⌋ = 1 := Int.floor_eq_iff.mpr (by norm_num)
  rw [example4Fun_tropChar (by norm_num), example4Fun_tropChar (by norm_num),
    example4Fun_tropChar (by norm_num), h0, h1, h2] at hle
  norm_num at hle

/-! ### 2. Well-Defined Polynomials and Well-Defined Tropical Meromorphic Functions -/

/-- A real polynomial `P` is well-defined if its non-constant terms all have the same parity
(all even or all odd) and all non-constant coefficients have uniform sign. -/
def IsWellDefinedPoly (P : ℝ[X]) : Prop :=
  ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
    ((∀ k ≥ 1, Even k → P.coeff k = 0) ∨ (∀ k ≥ 1, Odd k → P.coeff k = 0)) ∧
    ∀ k ≥ 1, 0 ≤ s * P.coeff k

theorem isWellDefinedPoly_def (P : ℝ[X]) :
    IsWellDefinedPoly P ↔ ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ((∀ k ≥ 1, Even k → P.coeff k = 0) ∨ (∀ k ≥ 1, Odd k → P.coeff k = 0)) ∧
      ∀ k ≥ 1, 0 ≤ s * P.coeff k := Iff.rfl

/-- Every constant or linear polynomial is well-defined. -/
theorem isWellDefinedPoly_of_natDegree_le_one {P : ℝ[X]} (hP : P.natDegree ≤ 1) :
    IsWellDefinedPoly P := by
  refine ⟨if 0 ≤ P.coeff 1 then 1 else -1, by split_ifs <;> simp,
    Or.inl fun k hk ⟨m, hm⟩ ↦ Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), fun k hk ↦ ?_⟩
  rcases eq_or_lt_of_le hk with rfl | hgt
  · split_ifs with h <;> [simpa using h; linarith [not_le.mp h]]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hP hgt), mul_zero]

/-- Negation preserves well-defined polynomials. -/
theorem isWellDefinedPoly_neg {P : ℝ[X]} (hP : IsWellDefinedPoly P) : IsWellDefinedPoly (-P) := by
  rcases hP with ⟨s, hs, hpar, hsign⟩
  exact ⟨-s, hs.elim (fun h ↦ Or.inr (by simp [h])) (fun h ↦ Or.inl (by simp [h])),
    hpar.elim (fun h ↦ Or.inl fun k hk he ↦ by simp [h k hk he])
      (fun h ↦ Or.inr fun k hk ho ↦ by simp [h k hk ho]),
    fun k hk ↦ by rw [Polynomial.coeff_neg, neg_mul_neg]; exact hsign k hk⟩

private lemma coeff_comp_neg_X (P : ℝ[X]) (k : ℕ) :
    (P.comp (-Polynomial.X)).coeff k = (-1 : ℝ) ^ k * P.coeff k := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, ihp, ihq, mul_add]
  | monomial n a =>
    rw [Polynomial.monomial_comp, show (-Polynomial.X : ℝ[X]) = Polynomial.C (-1) * Polynomial.X
      by simp, mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_monomial]
    by_cases hkn : k = n <;> [subst hkn; skip] <;> simp [*, mul_comm, Ne.symm]

/-- Composition with `-X` preserves well-defined polynomials. -/
theorem isWellDefinedPoly_comp_neg {P : ℝ[X]} (hP : IsWellDefinedPoly P) :
    IsWellDefinedPoly (P.comp (-Polynomial.X)) := by
  rcases hP with ⟨s, hs, hpar, hsign⟩
  rcases hpar with heven | hodd
  · refine ⟨-s, hs.elim (fun h ↦ Or.inr (by simp [h])) (fun h ↦ Or.inl (by simp [h])),
      Or.inl fun k hk he ↦ by rw [coeff_comp_neg_X, heven k hk he, mul_zero], fun k hk ↦ ?_⟩
    rw [coeff_comp_neg_X]
    rcases Nat.even_or_odd k with he | ho
    · rw [heven k hk he, mul_zero, mul_zero]
    · rw [Odd.neg_one_pow ho]; linarith [hsign k hk]
  · refine ⟨s, hs, Or.inr fun k hk ho ↦ by rw [coeff_comp_neg_X, hodd k hk ho, mul_zero],
      fun k hk ↦ ?_⟩
    rw [coeff_comp_neg_X]
    rcases Nat.even_or_odd k with he | ho
    · rw [Even.neg_one_pow he, one_mul]; exact hsign k hk
    · rw [hodd k hk ho, mul_zero, mul_zero]

/-- Any binomial `a * X ^ k + c` is well-defined. -/
theorem isWellDefinedPoly_C_mul_X_pow_add_C (a c : ℝ) (k : ℕ) :
    IsWellDefinedPoly (Polynomial.C a * Polynomial.X ^ k + Polynomial.C c) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine isWellDefinedPoly_of_natDegree_le_one ?_
    simp only [pow_zero, mul_one, ← Polynomial.C_add]
    exact (Polynomial.natDegree_C _).le.trans zero_le_one
  · refine ⟨if 0 ≤ a then 1 else -1, by split_ifs <;> simp, ?_, fun j hj ↦ ?_⟩
    · rcases Nat.even_or_odd k with hek | hok
      · refine Or.inr fun j hj hoj ↦ ?_
        have hjk : j ≠ k := fun h ↦ by subst h; exact (Nat.not_even_iff_odd.mpr hoj) hek
        rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, ite_eq_right hjk,
          Polynomial.coeff_C, ite_eq_right (by omega : j ≠ 0), add_zero]
      · refine Or.inl fun j hj hej ↦ ?_
        have hjk : j ≠ k := fun h ↦ by subst h; exact (Nat.not_even_iff_odd.mpr hok) hej
        rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, ite_eq_right hjk,
          Polynomial.coeff_C, ite_eq_right (by omega : j ≠ 0), add_zero]
    · rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C,
        ite_eq_right (by omega : j ≠ 0), add_zero]
      split_ifs with ha hjk <;> [simpa using ha; simp; linarith [not_le.mp ha]; simp]

/-- An `n`-th tropical meromorphic function is well-defined if every local right and left
polynomial piece is a well-defined polynomial. -/
def IsWellDefinedTropical (n : ℕ) (f : ℝ → ℝ) : Prop :=
  IsTropicalMeromorphic n f ∧
    ∀ x : ℝ, IsWellDefinedPoly (rightPoly f x) ∧ IsWellDefinedPoly (leftPoly f x)

theorem isWellDefinedTropical_def (n : ℕ) (f : ℝ → ℝ) :
    IsWellDefinedTropical n f ↔ IsTropicalMeromorphic n f ∧
      ∀ x : ℝ, IsWellDefinedPoly (rightPoly f x) ∧ IsWellDefinedPoly (leftPoly f x) := Iff.rfl

theorem IsWellDefinedTropical.isTropicalMeromorphic {n : ℕ} {f : ℝ → ℝ}
    (hf : IsWellDefinedTropical n f) : IsTropicalMeromorphic n f := hf.1

theorem IsWellDefinedTropical.rightPoly {n : ℕ} {f : ℝ → ℝ} (hf : IsWellDefinedTropical n f)
    (x : ℝ) : IsWellDefinedPoly (rightPoly f x) := (hf.2 x).1

theorem IsWellDefinedTropical.leftPoly {n : ℕ} {f : ℝ → ℝ} (hf : IsWellDefinedTropical n f)
    (x : ℝ) : IsWellDefinedPoly (leftPoly f x) := (hf.2 x).2

theorem IsWellDefinedTropical.neg {n : ℕ} {f : ℝ → ℝ} (hf : IsWellDefinedTropical n f) :
    IsWellDefinedTropical n (-f) :=
  ⟨hf.1.neg, fun x ↦ by
    rw [rightPoly_neg, leftPoly_neg]
    exact ⟨isWellDefinedPoly_neg (hf.2 x).1, isWellDefinedPoly_neg (hf.2 x).2⟩⟩

theorem IsWellDefinedTropical.comp_neg {n : ℕ} {f : ℝ → ℝ} (hf : IsWellDefinedTropical n f) :
    IsWellDefinedTropical n (fun t ↦ f (-t)) :=
  ⟨hf.1.comp_neg, fun x ↦ by
    rw [rightPoly_comp_neg, leftPoly_comp_neg]
    exact ⟨isWellDefinedPoly_comp_neg (hf.2 (-x)).2, isWellDefinedPoly_comp_neg (hf.2 (-x)).1⟩⟩

/-- Every `1`-st tropical meromorphic function is automatically well-defined. -/
theorem isWellDefinedTropical_of_one {f : ℝ → ℝ} (hf : IsTropicalMeromorphic 1 f) :
    IsWellDefinedTropical 1 f :=
  ⟨hf, fun x ↦ ⟨isWellDefinedPoly_of_natDegree_le_one (rightPoly_natDegree_le hf x),
    isWellDefinedPoly_of_natDegree_le_one (leftPoly_natDegree_le hf x)⟩⟩

/-! ### 3. Uniform Sign of Derivatives of Well-Defined Polynomials -/

private lemma coeff_iterate_derivative_eq (P : ℝ[X]) :
    ∀ l k : ℕ, (Polynomial.derivative^[l] P).coeff k =
      ((k + l).descFactorial l : ℝ) * P.coeff (k + l)
  | 0, _ => by simp
  | l + 1, k => by
    rw [Function.iterate_succ_apply', Polynomial.coeff_derivative,
      coeff_iterate_derivative_eq P l (k + 1)]
    have hdf : (k + (l + 1)).descFactorial (l + 1) = (k + 1) * (k + 1 + l).descFactorial l := by
      rw [show k + (l + 1) = (k + l) + 1 by omega, Nat.descFactorial_succ]
      simp only [show k + l + 1 - l = k + 1 by omega, show k + 1 + l = k + l + 1 by omega]
    rw [hdf, show k + (l + 1) = k + 1 + l by omega]; push_cast; ring

private lemma eval_iterate_derivative_nonneg_of_coeff_nonneg {P : ℝ[X]}
    (hP : ∀ k ≥ 1, 0 ≤ P.coeff k) {l : ℕ} (hl : 1 ≤ l) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ (Polynomial.derivative^[l] P).eval r := by
  rw [Polynomial.eval_eq_sum_range]
  exact Finset.sum_nonneg fun k _ ↦ by
    rw [coeff_iterate_derivative_eq]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hP (k + l) (by omega))) (pow_nonneg hr k)

private lemma wellDefinedPoly_deriv_nonneg_of_eval_le {P : ℝ[X]} (hP : IsWellDefinedPoly P)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hle : P.eval a ≤ P.eval b) :
    ∀ l ≥ 1, ∀ r ≥ 0, 0 ≤ (Polynomial.derivative^[l] P).eval r := by
  rcases hP with ⟨s, hs, _, hsign⟩
  rcases hs with rfl | rfl
  · exact fun l hl r hr ↦
      eval_iterate_derivative_nonneg_of_coeff_nonneg (fun k hk ↦ by simpa using hsign k hk) hl hr
  · have hnp : ∀ k ≥ 1, P.coeff k ≤ 0 := fun k hk ↦ by linarith [hsign k hk]
    have hnn : ∀ k ∈ Finset.range (P.natDegree + 1), 0 ≤ (-P.coeff k) * (b ^ k - a ^ k) := fun k _ ↦
      match k with
      | 0 => by simp
      | k + 1 => mul_nonneg (neg_nonneg.mpr (hnp _ (Nat.succ_pos k)))
          (sub_nonneg.mpr (pow_le_pow_left₀ ha hab.le _))
    have hsum : ∑ k ∈ Finset.range (P.natDegree + 1), (-P.coeff k) * (b ^ k - a ^ k) =
        -(P.eval b - P.eval a) := by
      rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, ← Finset.sum_sub_distrib,
        ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hsum0 : ∑ k ∈ Finset.range (P.natDegree + 1), (-P.coeff k) * (b ^ k - a ^ k) = 0 := by
      linarith [Finset.sum_nonneg hnn]
    have hcz : ∀ k ≥ 1, P.coeff k = 0 := fun k hk ↦ by
      by_cases hkd : k ≤ P.natDegree
      · rcases mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0 k
            (Finset.mem_range.mpr (Nat.lt_succ_of_le hkd))) with h0 | h0
        · linarith
        · exact absurd h0 (sub_pos.mpr (pow_lt_pow_left₀ hab ha (by omega))).ne'
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.mp hkd)
    exact fun l hl r hr ↦
      eval_iterate_derivative_nonneg_of_coeff_nonneg (fun k hk ↦ by rw [hcz k hk]) hl hr

private lemma wellDefinedPoly_deriv_nonpos_of_eval_ge {P : ℝ[X]} (hP : IsWellDefinedPoly P)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hge : P.eval b ≤ P.eval a) :
    ∀ l ≥ 1, ∀ r ≥ 0, (Polynomial.derivative^[l] P).eval r ≤ 0 := fun l hl r hr ↦ by
  have hnn := wellDefinedPoly_deriv_nonneg_of_eval_le (isWellDefinedPoly_neg hP) ha hab
    (by simp [hge]) l hl r hr
  rw [Polynomial.iterate_derivative_neg, Polynomial.eval_neg] at hnn; linarith

/-- Uniform sign of all positive-order derivatives of `P(δ r)` on `(0, ∞)` for a well-defined
polynomial `P` and `δ ∈ {1, -1}`. -/
theorem wellDefinedPoly_deriv_uniform_sign {P : ℝ[X]} (hP : IsWellDefinedPoly P)
    {δ : ℝ} (hδ : δ = 1 ∨ δ = -1) :
    (∀ l ≥ 1, ∀ r > 0, 0 ≤ (Polynomial.derivative^[l]
        (P.comp (Polynomial.C δ * Polynomial.X))).eval r) ∨
      (∀ l ≥ 1, ∀ r > 0, (Polynomial.derivative^[l]
        (P.comp (Polynomial.C δ * Polynomial.X))).eval r ≤ 0) := by
  have hQ : IsWellDefinedPoly (P.comp (Polynomial.C δ * Polynomial.X)) := by
    rcases hδ with rfl | rfl <;> [simpa using hP; simpa using isWellDefinedPoly_comp_neg hP]
  rcases hQ with ⟨s, hs, _, hsign⟩
  rcases hs with rfl | rfl
  · exact Or.inl fun l hl r hr ↦ eval_iterate_derivative_nonneg_of_coeff_nonneg
      (fun k hk ↦ by simpa using hsign k hk) hl hr.le
  · refine Or.inr fun l hl r hr ↦ ?_
    have hnn := eval_iterate_derivative_nonneg_of_coeff_nonneg
      (P := -(P.comp (Polynomial.C δ * Polynomial.X)))
      (fun k hk ↦ by rw [Polynomial.coeff_neg]; linarith [hsign k hk]) hl hr.le
    rw [Polynomial.iterate_derivative_neg, Polynomial.eval_neg] at hnn; linarith

/-- Direct positive-axis form of uniform sign for derivatives of a well-defined polynomial. -/
theorem wellDefinedPoly_deriv_uniform_sign_pos {P : ℝ[X]} (hP : IsWellDefinedPoly P) :
    (∀ l ≥ 1, ∀ r > 0, 0 ≤ (Polynomial.derivative^[l] P).eval r) ∨
      (∀ l ≥ 1, ∀ r > 0, (Polynomial.derivative^[l] P).eval r ≤ 0) := by
  simpa using wellDefinedPoly_deriv_uniform_sign hP (Or.inl rfl)

/-! ### 4. Piecewise Polynomiality, Monotonicity, and Convexity of `T(r, f)` -/

private def hingePow (c : ℝ) (j : ℕ) (r : ℝ) : ℝ := (max (r - c) 0) ^ j

private lemma hingePow_meromorphic {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) (c : ℝ) :
    IsTropicalMeromorphic n (hingePow c j) := by
  have hlin : (Polynomial.X - Polynomial.C c).natDegree ≤ 1 :=
    (Polynomial.natDegree_sub_le _ _).trans (by simp)
  have hdeg : ((Polynomial.X - Polynomial.C c) ^ j).natDegree ≤ n :=
    Polynomial.natDegree_pow_le.trans ((Nat.mul_le_mul_left j hlin).trans (by omega))
  have hz : ∀ r ≤ c, hingePow c j r = (0 : ℝ[X]).eval r := fun r hr ↦ by
    simp [hingePow, max_eq_right (sub_nonpos.mpr hr), zero_pow (by omega : j ≠ 0)]
  have hp : ∀ r ≥ c, hingePow c j r = ((Polynomial.X - Polynomial.C c) ^ j).eval r := fun r hr ↦ by
    simp [hingePow, max_eq_left (sub_nonneg.mpr hr)]
  refine ⟨((continuous_id.sub continuous_const).max continuous_const).pow j, fun a b _ ↦ ?_⟩
  rcases le_or_gt b c with hbc | hcb
  · exact isPiecewisePolyOn_of_eqOn (P := 0) (by simp) fun _ ht ↦ hz _ (ht.2.trans hbc)
  · rcases le_or_gt c a with hca | hac
    · exact isPiecewisePolyOn_of_eqOn hdeg fun _ ht ↦ hp _ (hca.trans ht.1)
    · exact (isPiecewisePolyOn_of_eqOn (P := 0) (by simp) fun _ ht ↦ hz _ ht.2).join hac.le hcb.le
        (isPiecewisePolyOn_of_eqOn hdeg fun _ ht ↦ hp _ ht.1)

private lemma rightPoly_hingePow {j : ℕ} (hj : 1 ≤ j) (c r : ℝ) :
    rightPoly (hingePow c j) r = if c ≤ r then (Polynomial.X - Polynomial.C c) ^ j else 0 := by
  split_ifs with h
  · exact rightPoly_eq_of_eqOn zero_lt_one fun t ht ↦ by
      simp [hingePow, max_eq_left (sub_nonneg.mpr (h.trans ht.1))]
  · exact rightPoly_eq_of_eqOn (sub_pos.mpr (not_le.mp h)) fun t ht ↦ by
      have htc : t ≤ c := by linarith [ht.2]
      simp [hingePow, max_eq_right (sub_nonpos.mpr htc), zero_pow (by omega : j ≠ 0)]

private lemma leftPoly_hingePow {j : ℕ} (hj : 1 ≤ j) (c r : ℝ) :
    leftPoly (hingePow c j) r = if c < r then (Polynomial.X - Polynomial.C c) ^ j else 0 := by
  split_ifs with h
  · exact leftPoly_eq_of_eqOn (sub_pos.mpr h) fun t ht ↦ by
      have hct : c ≤ t := by linarith [ht.1]
      simp [hingePow, max_eq_left (sub_nonneg.mpr hct)]
  · exact leftPoly_eq_of_eqOn zero_lt_one fun t ht ↦ by
      simp [hingePow, max_eq_right (sub_nonpos.mpr (ht.2.trans (not_lt.mp h))),
        zero_pow (by omega : j ≠ 0)]

private lemma iterate_derivative_sum {ι : Type*} (s : Finset ι) (P : ι → ℝ[X]) (l : ℕ) :
    Polynomial.derivative^[l] (∑ i ∈ s, P i) = ∑ i ∈ s, Polynomial.derivative^[l] (P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, iterate_map_add Polynomial.derivative, ih, Finset.sum_insert ha]

private lemma isTropicalMeromorphic_finset_sum {ι : Type*} {n : ℕ} (s : Finset ι)
    (g : ι → ℝ → ℝ) (hg : ∀ i ∈ s, IsTropicalMeromorphic n (g i)) :
    IsTropicalMeromorphic n (fun t ↦ ∑ i ∈ s, g i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isTropicalMeromorphic_const n 0
  | insert a s ha ih =>
    rw [show (fun t ↦ ∑ i ∈ insert a s, g i t) = g a + fun t ↦ ∑ i ∈ s, g i t by
      ext t; simp [Finset.sum_insert ha]]
    exact (hg a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma rightPoly_finset_sum {ι : Type*} {n : ℕ} (s : Finset ι) (g : ι → ℝ → ℝ)
    (hg : ∀ i ∈ s, IsTropicalMeromorphic n (g i)) (x : ℝ) :
    rightPoly (fun t ↦ ∑ i ∈ s, g i t) x = ∑ i ∈ s, rightPoly (g i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact rightPoly_eq_of_eqOn zero_lt_one fun _ _ ↦ by simp
  | insert a s ha ih =>
    rw [show (fun t ↦ ∑ i ∈ insert a s, g i t) = g a + fun t ↦ ∑ i ∈ s, g i t by
      ext t; simp [Finset.sum_insert ha], rightPoly_add (hg a (Finset.mem_insert_self a s))
      (isTropicalMeromorphic_finset_sum s g fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

private lemma leftPoly_finset_sum {ι : Type*} {n : ℕ} (s : Finset ι) (g : ι → ℝ → ℝ)
    (hg : ∀ i ∈ s, IsTropicalMeromorphic n (g i)) (x : ℝ) :
    leftPoly (fun t ↦ ∑ i ∈ s, g i t) x = ∑ i ∈ s, leftPoly (g i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact leftPoly_eq_of_eqOn zero_lt_one fun _ _ ↦ by simp
  | insert a s ha ih =>
    rw [show (fun t ↦ ∑ i ∈ insert a s, g i t) = g a + fun t ↦ ∑ i ∈ s, g i t by
      ext t; simp [Finset.sum_insert ha], leftPoly_add (hg a (Finset.mem_insert_self a s))
      (isTropicalMeromorphic_finset_sum s g fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

private lemma tropCounting_eq_hingePow_sum {n : ℕ} {f : ℝ → ℝ} (hf : IsTropicalMeromorphic n f)
    {j : ℕ} (hj : j ∈ Set.Icc 1 n) {R : ℝ} {S : Finset ℝ}
    (hS : ∀ x ∈ Set.Ioo (-R) R, tropJump f j x < 0 → x ∈ S) {r : ℝ} (hr : r ≤ R) :
    tropCounting f j r =
      ((1 / 2 : ℝ) • fun t ↦ ∑ x ∈ S, (max (-tropJump f j x) 0 • hingePow |x| j) t) r := by
  classical
  have hj0 : j ≠ 0 := Nat.one_le_iff_ne_zero.mp hj.1
  simp only [Pi.smul_apply, smul_eq_mul, one_div, inv_mul_eq_div]
  rcases le_or_gt r 0 with hr0 | hrp
  · rw [tropCounting_nonpos hr0, Finset.sum_eq_zero fun x _ ↦ by
      simp [hingePow, max_eq_right (sub_nonpos.mpr (hr0.trans (abs_nonneg x))),
        zero_pow hj0], zero_div]
  · rw [tropCounting_eq_sum hf hj r (S := S) fun x hx hlt ↦
      hS x ⟨by linarith [hx.1], by linarith [hx.2]⟩ hlt]
    congr 1
    refine (Finset.sum_congr rfl fun x hx ↦ ?_).trans
      (Finset.sum_subset (Finset.filter_subset _ S) fun x hxS hxnot ↦ ?_)
    · simp [hingePow, max_eq_left (sub_nonneg.mpr (abs_lt.mpr (Finset.mem_filter.mp hx).2).le)]
    · have hle : r ≤ |x| := by
        by_contra hlt; exact hxnot (Finset.mem_filter.mpr ⟨hxS, abs_lt.mp (not_le.mp hlt)⟩)
      simp [hingePow, max_eq_right (sub_nonpos.mpr hle), zero_pow hj0]

private lemma tropCounting_meromorphic {n : ℕ} {f : ℝ → ℝ} (hf : IsTropicalMeromorphic n f)
    {j : ℕ} (hj : j ∈ Set.Icc 1 n) : IsTropicalMeromorphic n (tropCounting f j) := by
  classical
  have hpp : ∀ a b : ℝ, a ≤ b → IsPiecewisePolyOn n (tropCounting f j) a b := fun a b hab ↦ by
    let R := max b 1; let S := (finite_tropJump_ne_zero hf (-R) R).toFinset
    let G : ℝ → ℝ := (1 / 2 : ℝ) • fun t ↦ ∑ x ∈ S, (max (-tropJump f j x) 0 • hingePow |x| j) t
    have hGb := ((isTropicalMeromorphic_finset_sum S
      (fun x ↦ max (-tropJump f j x) 0 • hingePow |x| j)
      fun x _ ↦ (hingePow_meromorphic hj.1 hj.2 |x|).smul _).smul (1 / 2)).isPiecewisePolyOn hab
    have hEq : Set.EqOn (tropCounting f j) G (Set.Icc a b) := fun t ht ↦
      tropCounting_eq_hingePow_sum hf hj (R := R) (S := S)
        (fun x hx hlt ↦ (Set.Finite.mem_toFinset _).mpr ⟨⟨hx.1.le, hx.2.le⟩, j, hj, hlt.ne⟩)
        (ht.2.trans (le_max_left b 1))
    refine ⟨hGb.continuousOn.congr fun _ ht ↦ hEq ht, fun hlt ↦ ?_⟩
    obtain ⟨k, pts, polys, h0, hk, hmono, hpolys⟩ := hGb.2 hlt
    exact ⟨k, pts, polys, h0, hk, hmono, fun i ↦ ⟨(hpolys i).1, fun t ht ↦
      (hEq ⟨h0 ▸ (hmono.monotone (Fin.zero_le _)).trans ht.1,
        ht.2.trans (hk ▸ hmono.monotone (Fin.le_last _))⟩).trans ((hpolys i).2 t ht)⟩⟩
  exact ⟨continuous_iff_continuousAt.mpr fun r ↦ (hpp (r - 1) (r + 1) (by linarith)).continuousOn
    |>.continuousAt (Icc_mem_nhds (by linarith) (by linarith)), hpp⟩

private lemma tropChar_eq_split (n : ℕ) (f : ℝ → ℝ) :
    tropChar n f = (1 / 2 : ℝ) • ((fun r ↦ max (f r) 0) + (fun r ↦ max (f (-r)) 0)) +
      fun r ↦ ∑ j ∈ Finset.Icc 1 n, tropCounting f j r := by
  ext r; simp only [tropChar_def, tropProximity_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- The `n`-th tropical characteristic function `T(r, f)` is globally `n`-th tropical
meromorphic on `ℝ`. -/
theorem tropChar_meromorphic {n : ℕ} {f : ℝ → ℝ} (hf : IsTropicalMeromorphic n f) :
    IsTropicalMeromorphic n (tropChar n f) := by
  rw [tropChar_eq_split]
  exact (((hf.max (isTropicalMeromorphic_const n 0)).add
    (hf.comp_neg.max (isTropicalMeromorphic_const n 0))).smul (1 / 2)).add
    (isTropicalMeromorphic_finset_sum (Finset.Icc 1 n) (fun j ↦ tropCounting f j)
      fun j hj ↦ tropCounting_meromorphic hf (Finset.mem_Icc.mp hj))

/-- `T(r, f)` is `n`-piecewise polynomial on `[0, R]` for every `R ≥ 0`. -/
theorem tropChar_isPiecewisePolyOn {n : ℕ} {f : ℝ → ℝ} (hf : IsTropicalMeromorphic n f)
    {R : ℝ} (hR : 0 ≤ R) : IsPiecewisePolyOn n (tropChar n f) 0 R :=
  (tropChar_meromorphic hf).isPiecewisePolyOn hR

/-- `T(r, f)` is continuous on `[0, ∞)`. -/
theorem tropChar_continuousOn {n : ℕ} {f : ℝ → ℝ} (hf : IsTropicalMeromorphic n f) :
    ContinuousOn (tropChar n f) (Set.Ici 0) :=
  (tropChar_meromorphic hf).continuous.continuousOn

/-- Left-hand `l`-th derivative `T^{(l)}(r⁻, f)` of the characteristic function at `r`. -/
def tropCharLeftDeriv (n : ℕ) (f : ℝ → ℝ) (l : ℕ) (r : ℝ) : ℝ :=
  (Polynomial.derivative^[l] (leftPoly (tropChar n f) r)).eval r

theorem tropCharLeftDeriv_def (n : ℕ) (f : ℝ → ℝ) (l : ℕ) (r : ℝ) :
    tropCharLeftDeriv n f l r =
      (Polynomial.derivative^[l] (leftPoly (tropChar n f) r)).eval r := rfl

theorem tropCharLeftDeriv_zero {n : ℕ} {f : ℝ → ℝ} (hf : IsTropicalMeromorphic n f) (r : ℝ) :
    tropCharLeftDeriv n f 0 r = tropChar n f r := by
  simp [tropCharLeftDeriv_def, leftPoly_eval (tropChar_meromorphic hf)]

private lemma rightPoly_tropChar {n : ℕ} {f : ℝ → ℝ} (hf : IsTropicalMeromorphic n f) (x : ℝ) :
    rightPoly (tropChar n f) x =
      (1 / 2 : ℝ) • (rightPoly (fun t ↦ max (f t) 0) x + rightPoly (fun t ↦ max (f (-t)) 0) x) +
      ∑ j ∈ Finset.Icc 1 n, rightPoly (tropCounting f j) x := by
  have h1 := hf.max (isTropicalMeromorphic_const n 0)
  have h2 := hf.comp_neg.max (isTropicalMeromorphic_const n 0)
  have hN := isTropicalMeromorphic_finset_sum (Finset.Icc 1 n) (fun j ↦ tropCounting f j)
    fun j hj ↦ tropCounting_meromorphic hf (Finset.mem_Icc.mp hj)
  rw [tropChar_eq_split, rightPoly_add ((h1.add h2).smul (1 / 2)) hN, rightPoly_smul,
    rightPoly_add h1 h2, rightPoly_finset_sum _ _ fun j hj ↦
      tropCounting_meromorphic hf (Finset.mem_Icc.mp hj)]

private lemma leftPoly_tropChar {n : ℕ} {f : ℝ → ℝ} (hf : IsTropicalMeromorphic n f) (x : ℝ) :
    leftPoly (tropChar n f) x =
      (1 / 2 : ℝ) • (leftPoly (fun t ↦ max (f t) 0) x + leftPoly (fun t ↦ max (f (-t)) 0) x) +
      ∑ j ∈ Finset.Icc 1 n, leftPoly (tropCounting f j) x := by
  have h1 := hf.max (isTropicalMeromorphic_const n 0)
  have h2 := hf.comp_neg.max (isTropicalMeromorphic_const n 0)
  have hN := isTropicalMeromorphic_finset_sum (Finset.Icc 1 n) (fun j ↦ tropCounting f j)
    fun j hj ↦ tropCounting_meromorphic hf (Finset.mem_Icc.mp hj)
  rw [tropChar_eq_split, leftPoly_add ((h1.add h2).smul (1 / 2)) hN, leftPoly_smul,
    leftPoly_add h1 h2, leftPoly_finset_sum _ _ fun j hj ↦
      tropCounting_meromorphic hf (Finset.mem_Icc.mp hj)]

private lemma eval_iterate_derivative_X_sub_C_pow (r₀ : ℝ) (l j : ℕ) :
    (Polynomial.derivative^[l] ((Polynomial.X - Polynomial.C r₀) ^ j)).eval r₀ =
      if l = j then (j.factorial : ℝ) else 0 := by
  have hsh : ∀ P : ℝ[X], ∀ k : ℕ,
      Polynomial.derivative^[k] (P.comp (Polynomial.X + Polynomial.C (-r₀))) =
      (Polynomial.derivative^[k] P).comp (Polynomial.X + Polynomial.C (-r₀)) := fun P k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, Polynomial.derivative_comp, Polynomial.derivative_add,
        Polynomial.derivative_X, Polynomial.derivative_C, add_zero, one_mul,
        Function.iterate_succ_apply']
  have hcomp : (Polynomial.X - Polynomial.C r₀) ^ j =
      (Polynomial.X ^ j).comp (Polynomial.X + Polynomial.C (-r₀)) := by
    rw [Polynomial.pow_comp, Polynomial.X_comp, Polynomial.C_neg, sub_eq_add_neg]
  rw [hcomp, hsh, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
    add_neg_cancel, ← Polynomial.coeff_zero_eq_eval_zero, coeff_iterate_derivative_eq, zero_add,
    Nat.descFactorial_self, Polynomial.coeff_X_pow]
  split_ifs with h <;> [subst h; skip] <;> simp

private lemma rightPoly_leftPoly_tropCounting_eq {n : ℕ} {f : ℝ → ℝ}
    (hf : IsTropicalMeromorphic n f) {j : ℕ} (hj : j ∈ Set.Icc 1 n) (r₀ : ℝ) (S : Finset ℝ)
    (hS : ∀ x ∈ Set.Ioo (-(r₀ + 1)) (r₀ + 1), tropJump f j x < 0 → x ∈ S) :
    rightPoly (tropCounting f j) r₀ =
      (1 / 2 : ℝ) • ∑ x ∈ S, max (-tropJump f j x) 0 • rightPoly (hingePow |x| j) r₀ ∧
    leftPoly (tropCounting f j) r₀ =
      (1 / 2 : ℝ) • ∑ x ∈ S, max (-tropJump f j x) 0 • leftPoly (hingePow |x| j) r₀ := by
  let G : ℝ → ℝ := (1 / 2 : ℝ) • fun t ↦ ∑ x ∈ S, (max (-tropJump f j x) 0 • hingePow |x| j) t
  have hGt : ∀ x ∈ S, IsTropicalMeromorphic n (max (-tropJump f j x) 0 • hingePow |x| j) :=
    fun x _ ↦ (hingePow_meromorphic hj.1 hj.2 |x|).smul _
  have hG : IsTropicalMeromorphic n G := (isTropicalMeromorphic_finset_sum S _ hGt).smul (1 / 2)
  have hEq : ∀ t ≤ r₀ + 1, tropCounting f j t = G t := fun t ht ↦
    tropCounting_eq_hingePow_sum hf hj (R := r₀ + 1) (S := S) hS ht
  constructor
  · obtain ⟨δ, hδ, hδEq⟩ := exists_eqOn_rightPoly hG r₀
    rw [rightPoly_eq_of_eqOn (lt_min hδ zero_lt_one) (P := rightPoly G r₀) fun t ht ↦
        (hEq t (by linarith [ht.2, min_le_right δ 1])).trans
          (hδEq ⟨ht.1, by linarith [ht.2, min_le_left δ 1]⟩),
      rightPoly_smul, rightPoly_finset_sum S _ hGt]
    congr 1; exact Finset.sum_congr rfl fun x _ ↦ rightPoly_smul _ _ _
  · obtain ⟨δ, hδ, hδEq⟩ := exists_eqOn_leftPoly hG r₀
    rw [leftPoly_eq_of_eqOn hδ (P := leftPoly G r₀) fun t ht ↦
        (hEq t (by linarith [ht.2])).trans (hδEq ht), leftPoly_smul, leftPoly_finset_sum S _ hGt]
    congr 1; exact Finset.sum_congr rfl fun x _ ↦ leftPoly_smul _ _ _

private lemma rightPoly_sub_leftPoly_tropCounting {n : ℕ} {f : ℝ → ℝ}
    (hf : IsTropicalMeromorphic n f) {j : ℕ} (hj : j ∈ Set.Icc 1 n) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    rightPoly (tropCounting f j) r₀ - leftPoly (tropCounting f j) r₀ =
      ((max (-tropJump f j r₀) 0 + max (-tropJump f j (-r₀)) 0) / 2) •
        (Polynomial.X - Polynomial.C r₀) ^ j := by
  classical
  let S := insert r₀ (insert (-r₀) (finite_tropJump_ne_zero hf (-(r₀ + 1)) (r₀ + 1)).toFinset)
  obtain ⟨hR, hL⟩ := rightPoly_leftPoly_tropCounting_eq hf hj r₀ S fun x hx hlt ↦
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      ((Set.Finite.mem_toFinset _).mpr ⟨⟨hx.1.le, hx.2.le⟩, j, hj, hlt.ne⟩))
  rw [hR, hL, ← smul_sub, ← Finset.sum_sub_distrib]
  have hterm : ∀ x ∈ S, max (-tropJump f j x) 0 • rightPoly (hingePow |x| j) r₀ -
      max (-tropJump f j x) 0 • leftPoly (hingePow |x| j) r₀ = if x = r₀ ∨ x = -r₀ then
        max (-tropJump f j x) 0 • (Polynomial.X - Polynomial.C r₀) ^ j else 0 := fun x _ ↦ by
    rw [← smul_sub, rightPoly_hingePow hj.1, leftPoly_hingePow hj.1]
    rcases lt_trichotomy |x| r₀ with hlt | heq | hgt
    · have : ¬ (x = r₀ ∨ x = -r₀) := by rintro (rfl | rfl) <;> simp [abs_of_pos hr₀] at hlt
      simp [hlt.le, hlt, this]
    · simp [heq, (abs_eq hr₀.le).mp heq]
    · have : ¬ (x = r₀ ∨ x = -r₀) := by rintro (rfl | rfl) <;> simp [abs_of_pos hr₀] at hgt
      simp [not_le.mpr hgt, not_lt.mpr hgt.le, this]
  have hsub : ({r₀, -r₀} : Finset ℝ) ⊆ S := by
    intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact Finset.mem_insert_self _ _
    · rw [Finset.mem_singleton.mp hx']; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_subset hsub fun x _ hxnot ↦ by
      have : ¬ (x = r₀ ∨ x = -r₀) := by rintro (rfl | rfl) <;> exact hxnot (by simp)
      simp [this], Finset.sum_pair (by linarith : r₀ ≠ -r₀)]
  simp only [true_or, or_true, ↓reduceIte, ← add_smul, smul_smul]; ring_nf

private lemma rightPoly_max_zero_cases {n : ℕ} {f : ℝ → ℝ} (hf : IsTropicalMeromorphic n f)
    (x₀ : ℝ) : ∃ δ > 0, (rightPoly (fun t ↦ max (f t) 0) x₀ = rightPoly f x₀ ∧
      ∀ t ∈ Set.Icc x₀ (x₀ + δ), 0 ≤ f t ∧ f t = (rightPoly f x₀).eval t) ∨
    (rightPoly (fun t ↦ max (f t) 0) x₀ = 0 ∧ ∀ t ∈ Set.Icc x₀ (x₀ + δ), f t ≤ 0) := by
  obtain ⟨δ₁, hδ₁, hEq₁⟩ := exists_eqOn_rightPoly hf x₀
  obtain ⟨δ₂, hδ₂, hEq₂⟩ := exists_eqOn_rightPoly (hf.max (isTropicalMeromorphic_const n 0)) x₀
  let δ := min δ₁ δ₂; have hδ : 0 < δ := lt_min hδ₁ hδ₂
  set P := rightPoly f x₀; set Q := rightPoly (fun t ↦ max (f t) 0) x₀
  have hprod : (Q - P) * Q = 0 := Polynomial.eq_of_infinite_eval_eq ((Q - P) * Q) 0
    ((Set.Icc_infinite (lt_add_of_pos_right x₀ hδ)).mono fun t ht ↦ by
      have h1 : f t = P.eval t := hEq₁ ⟨ht.1, by linarith [ht.2, min_le_left δ₁ δ₂]⟩
      have h2 : max (f t) 0 = Q.eval t := hEq₂ ⟨ht.1, by linarith [ht.2, min_le_right δ₁ δ₂]⟩
      change ((Q - P) * Q).eval t = (0 : ℝ[X]).eval t
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_zero, ← h1, ← h2]
      rcases le_total (f t) 0 with h | h <;> simp [h])
  rcases mul_eq_zero.mp hprod with hQP | hQ0
  · have hEq : Q = P := sub_eq_zero.mp hQP
    refine ⟨δ, hδ, Or.inl ⟨hEq, fun t ht ↦ ?_⟩⟩
    have h1 := hEq₁ ⟨ht.1, by linarith [ht.2, min_le_left δ₁ δ₂]⟩
    have h2 := hEq₂ ⟨ht.1, by linarith [ht.2, min_le_right δ₁ δ₂]⟩
    dsimp at h1 h2; rw [hEq, ← h1] at h2; exact ⟨h2 ▸ le_max_right (f t) 0, h1⟩
  · refine ⟨δ, hδ, Or.inr ⟨hQ0, fun t ht ↦ ?_⟩⟩
    have h2 := hEq₂ ⟨ht.1, by linarith [ht.2, min_le_right δ₁ δ₂]⟩
    dsimp at h2; rw [hQ0, Polynomial.eval_zero] at h2; exact h2 ▸ le_max_left (f t) 0

private lemma leftPoly_max_zero_cases {n : ℕ} {f : ℝ → ℝ} (hf : IsTropicalMeromorphic n f)
    (x₀ : ℝ) : ∃ δ > 0, (leftPoly (fun t ↦ max (f t) 0) x₀ = leftPoly f x₀ ∧
      ∀ t ∈ Set.Icc (x₀ - δ) x₀, 0 ≤ f t ∧ f t = (leftPoly f x₀).eval t) ∨
    (leftPoly (fun t ↦ max (f t) 0) x₀ = 0 ∧ ∀ t ∈ Set.Icc (x₀ - δ) x₀, f t ≤ 0) := by
  obtain ⟨δ, hδ, h⟩ := rightPoly_max_zero_cases hf.comp_neg (-x₀)
  have hL : leftPoly (fun t ↦ max (f t) 0) x₀ =
      (rightPoly (fun t ↦ max (f (-t)) 0) (-x₀)).comp (-Polynomial.X) := by
    have := leftPoly_comp_neg (fun t ↦ max (f (-t)) 0) x₀
    simpa [Polynomial.comp_assoc] using this
  have hLf : leftPoly f x₀ = (rightPoly (fun t ↦ f (-t)) (-x₀)).comp (-Polynomial.X) := by
    simpa using leftPoly_comp_neg (fun t ↦ f (-t)) x₀
  refine ⟨δ, hδ, h.elim (fun ⟨hP, hI⟩ ↦ Or.inl ⟨by rw [hL, hP, hLf], fun t ht ↦ ?_⟩)
    (fun ⟨hP, hI⟩ ↦ Or.inr ⟨by rw [hL, hP, Polynomial.zero_comp], fun t ht ↦ by
      simpa using hI (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩)⟩
  have h1 := hI (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  simpa [hLf] using h1

private lemma max_zero_deriv_jump_add_pole_nonneg {n : ℕ} {f : ℝ → ℝ}
    (hf : IsWellDefinedTropical n f) {l : ℕ} (hl : 1 ≤ l) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    0 ≤ (Polynomial.derivative^[l] (rightPoly (fun t ↦ max (f t) 0) r₀)).eval r₀ -
      (Polynomial.derivative^[l] (leftPoly (fun t ↦ max (f t) 0) r₀)).eval r₀ +
      (l.factorial : ℝ) * max (-tropJump f l r₀) 0 := by
  have hfact : (0 : ℝ) < (l.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos l)
  have hj_eq : (l.factorial : ℝ) * (-tropJump f l r₀) =
      (Polynomial.derivative^[l] (leftPoly f r₀)).eval r₀ -
      (Polynomial.derivative^[l] (rightPoly f r₀)).eval r₀ := by
    rw [tropJump_def, sgnRight_pos hr₀, sgnLeft_pos hr₀, one_pow, one_mul, one_mul]
    field_simp [hfact.ne']; ring
  rw [mul_max_of_nonneg _ _ hfact.le, mul_zero, hj_eq]
  obtain ⟨δR, hδR, hR⟩ := rightPoly_max_zero_cases hf.1 r₀
  obtain ⟨δL, hδL, hL⟩ := leftPoly_max_zero_cases hf.1 r₀
  rcases hR with ⟨hRP, hRnn⟩ | ⟨hRP, hRnp⟩ <;> rcases hL with ⟨hLP, hLnn⟩ | ⟨hLP, hLnp⟩
  · rw [hRP, hLP]; linarith [le_max_left ((Polynomial.derivative^[l] (leftPoly f r₀)).eval r₀ -
      (Polynomial.derivative^[l] (rightPoly f r₀)).eval r₀) 0]
  · rw [hRP, hLP]; simp only [Polynomial.iterate_derivative_zero, Polynomial.eval_zero, sub_zero]
    have hf0 : f r₀ = 0 := le_antisymm (hLnp r₀ ⟨by linarith, le_rfl⟩)
      (hRnn r₀ ⟨le_rfl, by linarith⟩).1
    have hle : (rightPoly f r₀).eval r₀ ≤ (rightPoly f r₀).eval (r₀ + δR) := by
      rw [rightPoly_eval hf.1 r₀, hf0, ← (hRnn (r₀ + δR) ⟨by linarith, le_rfl⟩).2]
      exact (hRnn (r₀ + δR) ⟨by linarith, le_rfl⟩).1
    linarith [wellDefinedPoly_deriv_nonneg_of_eval_le (hf.rightPoly r₀) hr₀.le
      (by linarith : r₀ < r₀ + δR) hle l hl r₀ hr₀.le, le_max_right
      ((Polynomial.derivative^[l] (leftPoly f r₀)).eval r₀ -
        (Polynomial.derivative^[l] (rightPoly f r₀)).eval r₀) 0]
  · rw [hRP, hLP]; simp only [Polynomial.iterate_derivative_zero, Polynomial.eval_zero, zero_sub]
    let δ := min r₀ δL; have hδ : 0 < δ := lt_min hr₀ hδL
    have hf0 : f r₀ = 0 := le_antisymm (hRnp r₀ ⟨le_rfl, by linarith⟩)
      (hLnn r₀ ⟨by linarith, le_rfl⟩).1
    have hmem : r₀ - δ ∈ Set.Icc (r₀ - δL) r₀ := ⟨by linarith [min_le_right r₀ δL], by linarith⟩
    have hge : (leftPoly f r₀).eval r₀ ≤ (leftPoly f r₀).eval (r₀ - δ) := by
      rw [leftPoly_eval hf.1 r₀, hf0, ← (hLnn _ hmem).2]; exact (hLnn _ hmem).1
    linarith [wellDefinedPoly_deriv_nonpos_of_eval_ge (hf.leftPoly r₀)
      (by linarith [min_le_left r₀ δL]) (by linarith : r₀ - δ < r₀) hge l hl r₀ hr₀.le,
      le_max_right ((Polynomial.derivative^[l] (leftPoly f r₀)).eval r₀ -
        (Polynomial.derivative^[l] (rightPoly f r₀)).eval r₀) 0]
  · rw [hRP, hLP]; simp only [Polynomial.iterate_derivative_zero, Polynomial.eval_zero, sub_zero,
      zero_add]; exact le_max_right _ _

private lemma tropChar_deriv_jump_nonneg {n : ℕ} {f : ℝ → ℝ} (hf : IsWellDefinedTropical n f)
    {l : ℕ} (hl : l ∈ Set.Icc 1 n) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    (Polynomial.derivative^[l] (leftPoly (tropChar n f) r₀)).eval r₀ ≤
      (Polynomial.derivative^[l] (rightPoly (tropChar n f) r₀)).eval r₀ := by
  have hN_jump : (Polynomial.derivative^[l] (∑ j ∈ Finset.Icc 1 n,
        rightPoly (tropCounting f j) r₀)).eval r₀ -
      (Polynomial.derivative^[l] (∑ j ∈ Finset.Icc 1 n,
        leftPoly (tropCounting f j) r₀)).eval r₀ =
      ((l.factorial : ℝ) / 2) * (max (-tropJump f l r₀) 0 + max (-tropJump f l (-r₀)) 0) := by
    rw [← Polynomial.eval_sub, ← iterate_map_sub Polynomial.derivative, ← Finset.sum_sub_distrib,
      Finset.sum_congr rfl fun j hj ↦
        rightPoly_sub_leftPoly_tropCounting hf.1 (Finset.mem_Icc.mp hj) hr₀,
      iterate_derivative_sum, ← Polynomial.coe_evalRingHom, map_sum]
    simp only [Polynomial.coe_evalRingHom]
    have hsum : ∑ j ∈ Finset.Icc 1 n, (Polynomial.derivative^[l]
        (((max (-tropJump f j r₀) 0 + max (-tropJump f j (-r₀)) 0) / 2) •
          (Polynomial.X - Polynomial.C r₀) ^ j)).eval r₀ =
        ∑ j ∈ Finset.Icc 1 n, if l = j then
          ((max (-tropJump f j r₀) 0 + max (-tropJump f j (-r₀)) 0) / 2) * (j.factorial : ℝ)
        else 0 := Finset.sum_congr rfl fun j _ ↦ by
      rw [Polynomial.iterate_derivative_smul, Polynomial.eval_smul, smul_eq_mul,
        eval_iterate_derivative_X_sub_C_pow]; split_ifs <;> simp
    rw [hsum, Finset.sum_ite_eq (Finset.Icc 1 n) l, ite_eq_left (Finset.mem_Icc.mpr hl)]; ring
  have h1 := max_zero_deriv_jump_add_pole_nonneg hf hl.1 hr₀
  have h2 := max_zero_deriv_jump_add_pole_nonneg hf.comp_neg hl.1 hr₀
  rw [show tropJump (fun t ↦ f (-t)) l r₀ = tropJump f l (-r₀) by
    simpa using tropJump_neg_arg f l (-r₀)] at h2
  rw [rightPoly_tropChar hf.1, leftPoly_tropChar hf.1]
  simp only [iterate_map_add Polynomial.derivative, Polynomial.iterate_derivative_smul,
    Polynomial.eval_add, Polynomial.eval_smul, smul_eq_mul]
  linarith [hN_jump]

private lemma tropChar_rightPoly_zero_of_nonpos_neg {n : ℕ} {f : ℝ → ℝ}
    (hf : IsWellDefinedTropical n f) (hR2 : rightPoly (fun t ↦ max (f (-t)) 0) 0 = 0)
    (hf0_np : f 0 ≤ 0) {l : ℕ} (hl : 1 ≤ l) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ (Polynomial.derivative^[l] (rightPoly (tropChar n f) 0)).eval r := by
  have hcnt0 : ∀ j ∈ Finset.Icc 1 n,
      rightPoly (tropCounting f j) 0 = (max (-tropJump f j 0) 0 / 2) • Polynomial.X ^ j := by
    classical
    intro j hj
    let S := insert (0 : ℝ) (finite_tropJump_ne_zero hf.1 (-1) 1).toFinset
    rw [(rightPoly_leftPoly_tropCounting_eq hf.1 (Finset.mem_Icc.mp hj) 0 S fun x hx hlt ↦
      Finset.mem_insert_of_mem ((Set.Finite.mem_toFinset _).mpr
        ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, j, Finset.mem_Icc.mp hj, hlt.ne⟩)).1]
    have hterm : ∀ x ∈ S, max (-tropJump f j x) 0 • rightPoly (hingePow |x| j) 0 =
        if x = 0 then max (-tropJump f j 0) 0 • Polynomial.X ^ j else 0 := fun x _ ↦ by
      rw [rightPoly_hingePow (Finset.mem_Icc.mp hj).1]
      by_cases hx : x = 0
      · subst hx; simp
      · simp [hx, not_le.mpr (abs_pos.mpr hx)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' S (0 : ℝ),
      ite_eq_left (Finset.mem_insert_self 0 _), smul_smul]; ring_nf
  have hR1_nn : 0 ≤ (Polynomial.derivative^[l] (rightPoly (fun t ↦ max (f t) 0) 0)).eval r := by
    obtain ⟨δ₁, hδ₁, h1⟩ := rightPoly_max_zero_cases hf.1 0
    rcases h1 with ⟨hRP, h1nn⟩ | ⟨hRP, _⟩
    · rw [hRP]
      have hf0 : f 0 = 0 := le_antisymm hf0_np (h1nn 0 ⟨le_rfl, by linarith⟩).1
      have hle : (rightPoly f 0).eval 0 ≤ (rightPoly f 0).eval δ₁ := by
        rw [rightPoly_eval hf.1 0, hf0, ← (h1nn δ₁ ⟨hδ₁.le, by linarith⟩).2]
        exact (h1nn δ₁ ⟨hδ₁.le, by linarith⟩).1
      exact wellDefinedPoly_deriv_nonneg_of_eval_le (hf.rightPoly 0) le_rfl hδ₁ hle l hl r hr
    · rw [hRP]; simp
  rw [rightPoly_tropChar hf.1, hR2, add_zero, Finset.sum_congr rfl hcnt0,
    iterate_map_add Polynomial.derivative, Polynomial.iterate_derivative_smul,
    iterate_derivative_sum, Polynomial.eval_add, Polynomial.eval_smul, smul_eq_mul,
    ← Polynomial.coe_evalRingHom, map_sum]
  simp only [Polynomial.coe_evalRingHom]
  refine add_nonneg (mul_nonneg (by norm_num) hR1_nn) (Finset.sum_nonneg fun j _ ↦ ?_)
  rw [Polynomial.iterate_derivative_smul, Polynomial.eval_smul, smul_eq_mul]
  exact mul_nonneg (div_nonneg (le_max_right _ _) (by norm_num))
    (eval_iterate_derivative_nonneg_of_coeff_nonneg (P := Polynomial.X ^ j)
      (fun k _ ↦ by rw [Polynomial.coeff_X_pow]; split_ifs <;> norm_num) hl hr)

private lemma tropChar_rightPoly_zero_deriv_nonneg {n : ℕ} {f : ℝ → ℝ}
    (hf : IsWellDefinedTropical n f) {l : ℕ} (hl : 1 ≤ l) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ (Polynomial.derivative^[l] (rightPoly (tropChar n f) 0)).eval r := by
  obtain ⟨δ₂, hδ₂, h2⟩ := rightPoly_max_zero_cases hf.1.comp_neg 0
  rcases h2 with ⟨_, h2nn⟩ | ⟨hR2, h2np⟩
  · obtain ⟨δ₁, hδ₁, h1⟩ := rightPoly_max_zero_cases hf.1 0
    rcases h1 with ⟨_, _⟩ | ⟨hR1, h1np⟩
    · have hEq_j : ∀ t ≥ (0 : ℝ), tropChar n f t = tropChar n (-f) t + f 0 := fun t ht ↦ by
        rcases eq_or_lt_of_le ht with rfl | htp
        · simp only [tropChar_def, tropCounting_nonpos le_rfl, Finset.sum_const_zero, add_zero,
            tropProximity_def, neg_zero, Pi.neg_apply]
          rcases le_total (f 0) 0 with h | h <;> simp [h]
        · exact tropJensenFormula hf.1 htp
      obtain ⟨δ', hδ', hδ'Eq⟩ := exists_eqOn_rightPoly (tropChar_meromorphic hf.1.neg) 0
      have hRj : rightPoly (tropChar n f) 0 = rightPoly (tropChar n (-f)) 0 + Polynomial.C (f 0) :=
        rightPoly_eq_of_eqOn hδ' fun t ht ↦ by
          have hv := hδ'Eq ht; dsimp at hv ⊢
          rw [hEq_j t ht.1, Polynomial.eval_add, Polynomial.eval_C, hv]
      rw [hRj, iterate_map_add Polynomial.derivative, Polynomial.iterate_derivative_C hl, add_zero]
      exact tropChar_rightPoly_zero_of_nonpos_neg hf.neg
        (rightPoly_eq_of_eqOn hδ₂ fun t ht ↦ by simp [(h2nn t ht).1])
        (by simpa using (h2nn 0 ⟨le_rfl, by linarith⟩).1) hl hr
    · rw [show tropChar n f = tropChar n (fun t ↦ f (-t)) by
        ext t; exact (tropChar_neg_arg hf.1 t).symm]
      exact tropChar_rightPoly_zero_of_nonpos_neg hf.comp_neg
        (by simpa only [neg_neg] using hR1) (by simpa using h1np 0 ⟨le_rfl, by linarith⟩) hl hr
  · exact tropChar_rightPoly_zero_of_nonpos_neg hf hR2
      (by simpa using h2np 0 ⟨le_rfl, by linarith⟩) hl hr

private lemma leftDeriv_le_of_jump_and_next_nonneg {n : ℕ} {T : ℝ → ℝ}
    (hT : IsTropicalMeromorphic n T) (l : ℕ) {a b : ℝ} (hab : a ≤ b)
    (hjump : ∀ r₀ ∈ Set.Ico a b, (Polynomial.derivative^[l] (leftPoly T r₀)).eval r₀ ≤
      (Polynomial.derivative^[l] (rightPoly T r₀)).eval r₀)
    (hnext : ∀ r ∈ Set.Ioo a b, 0 ≤ (Polynomial.derivative^[l + 1] (leftPoly T r)).eval r) :
    (Polynomial.derivative^[l] (leftPoly T a)).eval a ≤
      (Polynomial.derivative^[l] (leftPoly T b)).eval b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · obtain ⟨k, pts, polys, h0, hk, hmono, hpolys⟩ := (hT.isPiecewisePolyOn hab).2 hlt
    have hstep : ∀ i : Fin k,
        (Polynomial.derivative^[l] (leftPoly T (pts i.castSucc))).eval (pts i.castSucc) ≤
        (Polynomial.derivative^[l] (leftPoly T (pts i.succ))).eval (pts i.succ) := fun i ↦ by
      let u := pts i.castSucc; let v := pts i.succ
      have huv : u < v := hmono Fin.castSucc_lt_succ
      have hau : a ≤ u := h0 ▸ hmono.monotone (Fin.zero_le _)
      have hvb : v ≤ b := hk ▸ hmono.monotone (Fin.le_last _)
      have hr : rightPoly T u = polys i := rightPoly_eq_of_eqOn (sub_pos.mpr huv) fun t ht ↦
        (hpolys i).2 t ⟨ht.1, by linarith [ht.2]⟩
      have hl_v : leftPoly T v = polys i := leftPoly_eq_of_eqOn (sub_pos.mpr huv) fun t ht ↦
        (hpolys i).2 t ⟨by linarith [ht.1], ht.2⟩
      let Q := Polynomial.derivative^[l] (polys i)
      have hQ : Q.eval u ≤ Q.eval v := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc u v) Q.continuous.continuousOn
          Q.differentiable.differentiableOn (fun t ht ↦ ?_) ⟨le_rfl, huv.le⟩ ⟨huv.le, le_rfl⟩ huv.le
        rw [interior_Icc] at ht
        have hlt_p : leftPoly T t = polys i := leftPoly_eq_of_eqOn (sub_pos.mpr ht.1)
          fun s hs ↦ (hpolys i).2 s ⟨by linarith [hs.1], hs.2.trans ht.2.le⟩
        rw [Polynomial.deriv, ← Function.iterate_succ_apply' Polynomial.derivative l, ← hlt_p]
        exact hnext t ⟨lt_of_le_of_lt hau ht.1, lt_of_lt_of_le ht.2 hvb⟩
      exact (hjump u ⟨hau, lt_of_lt_of_le huv hvb⟩).trans (by rw [hr, hl_v]; exact hQ)
    have hind : ∀ j : ℕ, (hj : j ≤ k) →
        (Polynomial.derivative^[l] (leftPoly T (pts 0))).eval (pts 0) ≤
        (Polynomial.derivative^[l] (leftPoly T (pts ⟨j, Nat.lt_succ_of_le hj⟩))).eval
          (pts ⟨j, Nat.lt_succ_of_le hj⟩) := fun j ↦ by
      induction j with
      | zero => intro _; exact le_rfl
      | succ j ih => intro hj; exact (ih (Nat.le_of_succ_le hj)).trans (hstep ⟨j, hj⟩)
    simpa [h0, hk] using hind k le_rfl

private lemma tropCharLeftDeriv_nonneg_and_mono {n : ℕ} {f : ℝ → ℝ}
    (hf : IsWellDefinedTropical n f) :
    ∀ d ≤ n, (∀ r > 0, 0 ≤ tropCharLeftDeriv n f (n - d) r) ∧
      MonotoneOn (tropCharLeftDeriv n f (n - d)) (Set.Ioi 0) := by
  have hT := tropChar_meromorphic hf.1
  obtain ⟨ε, hε, hEq0⟩ := exists_eqOn_rightPoly hT 0
  have hstep : ∀ l ≤ n, (∀ r > 0, 0 ≤ (Polynomial.derivative^[l + 1]
        (leftPoly (tropChar n f) r)).eval r) →
      (∀ r > 0, 0 ≤ tropCharLeftDeriv n f l r) ∧
        MonotoneOn (tropCharLeftDeriv n f l) (Set.Ioi 0) := fun l hl hnext ↦ by
    have hmono : MonotoneOn (tropCharLeftDeriv n f l) (Set.Ioi 0) := fun a ha b _ hab ↦
      leftDeriv_le_of_jump_and_next_nonneg hT l hab
        (fun r₀ hr₀ ↦ by
          rcases Nat.eq_zero_or_pos l with rfl | hlp
          · simp [leftPoly_eval hT, rightPoly_eval hT]
          · exact tropChar_deriv_jump_nonneg hf ⟨hlp, hl⟩ (lt_of_lt_of_le ha hr₀.1))
        (fun r hr ↦ hnext r (lt_trans ha hr.1))
    refine ⟨fun r hr ↦ ?_, hmono⟩
    let r₁ := min r ε; have hr₁ : 0 < r₁ := lt_min hr hε
    have hl_eq : leftPoly (tropChar n f) r₁ = rightPoly (tropChar n f) 0 :=
      leftPoly_eq_of_eqOn hr₁ fun t ht ↦
        hEq0 ⟨by linarith [ht.1], by linarith [ht.2, min_le_right r ε]⟩
    have hnn1 : 0 ≤ tropCharLeftDeriv n f l r₁ := by
      rcases Nat.eq_zero_or_pos l with rfl | hlp
      · rw [tropCharLeftDeriv_zero hf.1]; exact tropChar_nonneg hf.1 r₁
      · rw [tropCharLeftDeriv_def, hl_eq]; exact tropChar_rightPoly_zero_deriv_nonneg hf hlp hr₁.le
    exact hnn1.trans (hmono hr₁ hr (min_le_left r ε))
  intro d; induction d with
  | zero =>
    intro _; simp only [Nat.sub_zero]
    exact hstep n le_rfl fun r _ ↦ by
      rw [Polynomial.iterate_derivative_eq_zero
        ((leftPoly_natDegree_le hT r).trans_lt (Nat.lt_succ_self n)), Polynomial.eval_zero]
  | succ d ih =>
    intro hd
    exact hstep (n - (d + 1)) (Nat.sub_le n (d + 1)) fun r hr ↦ by
      rw [show n - (d + 1) + 1 = n - d by omega]; exact (ih (Nat.le_of_succ_le hd)).1 r hr

/-- Non-negativity of all left derivatives `T^{(l)}(r⁻, f)` (`0 ≤ l ≤ n`) on `(0, ∞)` for a
well-defined `n`-th tropical meromorphic function. -/
theorem tropCharLeftDeriv_nonneg {n : ℕ} {f : ℝ → ℝ} (hf : IsWellDefinedTropical n f)
    {l : ℕ} (hl : l ≤ n) {r : ℝ} (hr : 0 < r) : 0 ≤ tropCharLeftDeriv n f l r := by
  have h := (tropCharLeftDeriv_nonneg_and_mono hf (n - l) (Nat.sub_le n l)).1 r hr
  rwa [Nat.sub_sub_self hl] at h

/-- Monotonicity of all left derivatives `T^{(l)}(r⁻, f)` (`0 ≤ l ≤ n`) on `(0, ∞)` for a
well-defined `n`-th tropical meromorphic function. -/
theorem tropCharLeftDeriv_mono {n : ℕ} {f : ℝ → ℝ} (hf : IsWellDefinedTropical n f)
    {l : ℕ} (hl : l ≤ n) : MonotoneOn (tropCharLeftDeriv n f l) (Set.Ioi 0) := by
  have h := (tropCharLeftDeriv_nonneg_and_mono hf (n - l) (Nat.sub_le n l)).2
  rwa [Nat.sub_sub_self hl] at h

/-- Monotonicity of `T(r, f)` on `[0, ∞)` for any well-defined `n`-th tropical meromorphic
function. -/
theorem tropChar_mono_of_wellDefined {n : ℕ} {f : ℝ → ℝ} (hf : IsWellDefinedTropical n f) :
    MonotoneOn (tropChar n f) (Set.Ici 0) := by
  have hT := tropChar_meromorphic hf.1
  have hmono_pos : MonotoneOn (tropChar n f) (Set.Ioi 0) := fun a ha b hb hab ↦ by
    have h := tropCharLeftDeriv_mono hf (Nat.zero_le n) ha hb hab
    rwa [tropCharLeftDeriv_zero hf.1, tropCharLeftDeriv_zero hf.1] at h
  intro a ha b hb hab
  rcases eq_or_lt_of_le ha with rfl | hap
  · rcases eq_or_lt_of_le hb with rfl | hbp
    · exact le_rfl
    · have htend : Filter.Tendsto (tropChar n f) (nhdsWithin 0 (Set.Ioi 0))
          (nhds (tropChar n f 0)) :=
        hT.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      refine le_of_tendsto htend (Filter.eventually_of_mem
        (inter_mem_nhdsWithin (Set.Ioi 0) (Iio_mem_nhds hbp)) ?_)
      rintro t ⟨ht0, htb⟩; exact hmono_pos ht0 hbp htb.le
  · exact hmono_pos hap (lt_of_lt_of_le hap hab) hab

private lemma piecewise_le_of_leftDeriv_ge {n : ℕ} {T : ℝ → ℝ} (hT : IsTropicalMeromorphic n T)
    {a b m : ℝ} (hab : a ≤ b)
    (hderiv : ∀ t ∈ Set.Ioo a b, m ≤ (leftPoly T t).derivative.eval t) :
    T a - m * a ≤ T b - m * b := by
  have hlin : IsTropicalMeromorphic (max n 1) (fun t ↦ (Polynomial.C m * Polynomial.X).eval t) :=
    isTropicalMeromorphic_poly _ <| (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  have hTm : IsTropicalMeromorphic (max n 1)
      (T - fun t ↦ (Polynomial.C m * Polynomial.X).eval t) :=
    (hT.mono_deg (le_max_left n 1)).sub hlin
  have hle := leftDeriv_le_of_jump_and_next_nonneg hTm 0 hab
    (fun r₀ _ ↦ by
      rw [Function.iterate_zero_apply, Function.iterate_zero_apply,
        leftPoly_eval hTm, rightPoly_eval hTm])
    (fun r hr ↦ by
      rw [Function.iterate_one, leftPoly_sub hT hlin, leftPoly_poly, Polynomial.derivative_sub,
        Polynomial.derivative_C_mul_X, Polynomial.eval_sub, Polynomial.eval_C]
      linarith [hderiv r hr])
  rw [Function.iterate_zero_apply, Function.iterate_zero_apply,
    leftPoly_eval hTm, leftPoly_eval hTm] at hle
  simpa using hle

private lemma tropChar_supporting_tangent {n : ℕ} {f : ℝ → ℝ} (hf : IsWellDefinedTropical n f)
    {c : ℝ} (hc : 0 < c) {x : ℝ} (hx : 0 ≤ x) :
    tropChar n f c + tropCharLeftDeriv n f 1 c * (x - c) ≤ tropChar n f x := by
  have hT := tropChar_meromorphic hf.1
  have hD1_mono : MonotoneOn (tropCharLeftDeriv n f 1) (Set.Ioi 0) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h0 : ∀ t, tropCharLeftDeriv 0 f 1 t = 0 := fun t ↦ by
        rw [tropCharLeftDeriv_def, Polynomial.iterate_derivative_eq_zero
          ((leftPoly_natDegree_le hT t).trans_lt Nat.zero_lt_one), Polynomial.eval_zero]
      intro a _ b _ _; simp [h0]
    · exact tropCharLeftDeriv_mono hf hn
  have hpos : ∀ y > 0, tropChar n f c + tropCharLeftDeriv n f 1 c * (y - c) ≤ tropChar n f y := by
    intro y hy
    rcases le_total c y with hcy | hyc
    · linarith [piecewise_le_of_leftDeriv_ge hT hcy (m := tropCharLeftDeriv n f 1 c) fun t ht ↦ by
        simpa [tropCharLeftDeriv_def] using hD1_mono hc (lt_trans hc ht.1) ht.1.le]
    · have h := piecewise_le_of_leftDeriv_ge hT.neg hyc (m := -tropCharLeftDeriv n f 1 c)
        fun t ht ↦ by
          rw [leftPoly_neg, Polynomial.derivative_neg, Polynomial.eval_neg]
          have hmt := hD1_mono (lt_trans hy ht.1) hc ht.2.le
          simp only [tropCharLeftDeriv_def, Function.iterate_one] at hmt ⊢; linarith
      simp only [Pi.neg_apply] at h; linarith
  rcases eq_or_lt_of_le hx with rfl | hxp
  · have htend1 : Filter.Tendsto (fun t ↦ tropChar n f c + tropCharLeftDeriv n f 1 c * (t - c))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (tropChar n f c + tropCharLeftDeriv n f 1 c * (0 - c))) :=
      (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const)))
        |>.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact le_of_tendsto_of_tendsto htend1
      (hT.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ hpos t ht)
  · exact hpos x hxp

/-- Convexity of `T(r, f)` on `[0, ∞)` for any well-defined `n`-th tropical meromorphic
function. -/
theorem tropChar_convexOn_of_wellDefined {n : ℕ} {f : ℝ → ℝ} (hf : IsWellDefinedTropical n f) :
    ConvexOn ℝ (Set.Ici 0) (tropChar n f) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  let c := a * x + b * y
  rcases eq_or_lt_of_le (add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)) with hc0 | hcp
  · have hax : a * x = 0 := by nlinarith [mul_nonneg ha hx, mul_nonneg hb hy]
    have hby : b * y = 0 := by nlinarith [mul_nonneg ha hx, mul_nonneg hb hy]
    rcases mul_eq_zero.mp hax with rfl | rfl
    · have : b = 1 := by linarith
      subst this; simp at hc0 ⊢
    · rcases mul_eq_zero.mp hby with rfl | rfl
      · have : a = 1 := by linarith
        subst this; simp
      · simp [← add_mul, hab]
  · have h1 := tropChar_supporting_tangent hf hcp hx
    have h2 := tropChar_supporting_tangent hf hcp hy
    have hlin : a * (tropChar n f c + tropCharLeftDeriv n f 1 c * (x - c)) +
        b * (tropChar n f c + tropCharLeftDeriv n f 1 c * (y - c)) = tropChar n f c := by
      have h0 : a * (x - c) + b * (y - c) = 0 := by dsimp [c]; nlinarith
      calc _ = (a + b) * tropChar n f c +
              tropCharLeftDeriv n f 1 c * (a * (x - c) + b * (y - c)) := by ring
        _ = tropChar n f c := by rw [hab, h0]; ring
    nlinarith

end Papers.arxiv_2602_03500
