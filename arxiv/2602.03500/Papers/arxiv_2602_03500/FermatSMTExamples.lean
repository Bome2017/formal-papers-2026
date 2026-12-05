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

public import Papers.arxiv_2602_03500.FermatSMT

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Topology.Algebra.Polynomial

/-!
# Counterexample and Sharpness Examples for the Ordinary Fermat Second Main Theorem

Formalization of the counterexample and sharpness examples accompanying the second main theorem
for ordinary homogeneous Fermat polynomials (`arXiv:2602.03500`, Examples 5.9 and 5.10):
- Example 5.9 (`example59Curve`, `example59_upper_fails`): the growth condition
  `\limsup_{r \to \infty} r / T_f(r) = 0` cannot be omitted in Theorem 5.8.
- Example 5.10 (`example510F1`, `example510F2`, `example510G_counting_eq`,
  `example510H_counting_sharp_upper`): sharpness of both the lower bound `\theta T_f(r)^n`
  and upper bound `\Theta T_f(r)^n`.

## Main declarations

* `Papers.arxiv_2602_03500.example59Curve`, `Papers.arxiv_2602_03500.example59Curve_reduced`,
  `Papers.arxiv_2602_03500.example59_tropCartanChar`,
  `Papers.arxiv_2602_03500.example59_not_growth`,
  `Papers.arxiv_2602_03500.example59_limsup_ne_zero`,
  `Papers.arxiv_2602_03500.example59_eval`, `Papers.arxiv_2602_03500.example59_counting`,
  `Papers.arxiv_2602_03500.example59_upper_fails`: counterexample when the growth assumption is
  dropped.
* `Papers.arxiv_2602_03500.example510F1`, `Papers.arxiv_2602_03500.example510F2`,
  `Papers.arxiv_2602_03500.example510F1_entire`, `Papers.arxiv_2602_03500.example510F2_entire`,
  `Papers.arxiv_2602_03500.example510G_reduced`, `Papers.arxiv_2602_03500.example510H_reduced`,
  `Papers.arxiv_2602_03500.example510G_tropCartanChar_asymp`,
  `Papers.arxiv_2602_03500.example510G_growth`,
  `Papers.arxiv_2602_03500.example510G_counting_eq`,
  `Papers.arxiv_2602_03500.example510H_tropCartanChar_asymp`,
  `Papers.arxiv_2602_03500.example510H_growth`,
  `Papers.arxiv_2602_03500.example510H_counting_asymp_sq`,
  `Papers.arxiv_2602_03500.example510H_counting_sharp_upper`: sharpness examples for both bounds.

## Source correspondence

* Section 5 (–, Example 5.9, and Example 5.10) of `tropical_tan.tex`
  (`arXiv:2602.03500`).

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped Polynomial

namespace Papers.arxiv_2602_03500

private def rSlope (g : ℝ → ℝ) (x : ℝ) : ℝ := (rightPoly g x).derivative.eval x

private def lSlope (g : ℝ → ℝ) (x : ℝ) : ℝ := (leftPoly g x).derivative.eval x

private lemma tropJump_one_eq_sub_slopes (g : ℝ → ℝ) (x : ℝ) :
    tropJump g 1 x = rSlope g x - lSlope g x := by
  rw [tropJump_def, show (1 + 1 : ℕ) = 2 by rfl, sgnRight_sq, sgnLeft_sq]
  simp [rSlope, lSlope]

/-! ### 4. Counterexample When the Growth Hypothesis Is Dropped (Example 5.9) -/

/-- The reduced `1`-st tropical holomorphic curve `f = [0 : 2x]` in `\mathbb{T}\mathbb{P}^1`. -/
def example59Curve : Fin 2 → ℝ → ℝ := ![fun _ ↦ 0, fun x ↦ 2 * x]

theorem example59Curve_def : example59Curve = ![fun _ ↦ 0, fun x ↦ 2 * x] := by rfl

@[simp, grind =] theorem example59Curve_zero (x : ℝ) : example59Curve 0 x = 0 := by rfl

@[simp, grind =] theorem example59Curve_one (x : ℝ) : example59Curve 1 x = 2 * x := by rfl

/-- `example59Curve` is a reduced representation of a `1`-st tropical holomorphic curve. -/
theorem example59Curve_reduced : IsReducedRep 1 1 example59Curve := by
  have h1 : IsTropicalEntire 1 (fun x : ℝ ↦ 2 * x) := by
    have hpoly : (fun x : ℝ ↦ 2 * x) = fun x ↦ (Polynomial.C (2 : ℝ) * Polynomial.X).eval x := by
      ext x; simp
    refine ⟨hpoly ▸ isTropicalMeromorphic_poly _ ((Polynomial.natDegree_C_mul_le _ _).trans
      (by simp)), fun x j hj ↦ ?_⟩
    obtain rfl : j = 1 := le_antisymm hj.2 hj.1
    rw [hpoly, tropJump_def, rightPoly_poly, leftPoly_poly, show (1 + 1 : ℕ) = 2 by rfl,
      sgnRight_sq, sgnLeft_sq]
    simp
  refine ⟨fun i ↦ ?_, fun x j hj ↦ ⟨0, ?_⟩⟩
  · fin_cases i
    · exact isTropicalEntire_const 1 0
    · exact h1
  · obtain rfl : j = 1 := le_antisymm hj.2 hj.1
    change tropJump (fun _ ↦ (0 : ℝ)) 1 x = 0
    have h0 : (fun _ : ℝ ↦ (0 : ℝ)) = fun t ↦ (Polynomial.C (0 : ℝ)).eval t := by ext; simp
    rw [h0, tropJump_def, rightPoly_poly, leftPoly_poly]; simp

/-- The Cartan characteristic of `[0 : 2x]` satisfies `T_f(r) = r` for all `r ≥ 0`. -/
theorem example59_tropCartanChar {r : ℝ} (hr : 0 ≤ r) :
    tropCartanChar example59Curve r = r := by
  rw [tropCartanChar_def, example59Curve_def, curveMax_pair, curveMax_pair, curveMax_pair]
  rw [max_eq_right (by linarith : (0 : ℝ) ≤ 2 * r),
    max_eq_left (by linarith : 2 * (-r) ≤ 0), mul_zero, max_self]
  ring

/-- The curve `[0 : 2x]` fails the limit growth condition `r / T_f(r) → 0`. -/
theorem example59_not_growth :
    ¬ Filter.Tendsto (fun r ↦ r / tropCartanChar example59Curve r) Filter.atTop (nhds 0) := by
  intro ht
  have h1 : Filter.Tendsto (fun r ↦ r / tropCartanChar example59Curve r) Filter.atTop (nhds 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with r hr
    rw [example59_tropCartanChar hr.le, div_self hr.ne']
  exact one_ne_zero (tendsto_nhds_unique h1 ht)

/-- The curve `[0 : 2x]` fails the limsup growth condition
`\limsup_{r \to \infty} r / T_f(r) = 0`. -/
theorem example59_limsup_ne_zero :
    Filter.limsup (fun r ↦ ENNReal.ofReal r / ENNReal.ofReal (tropCartanChar example59Curve r))
      Filter.atTop ≠ 0 := by
  intro hlim
  have ht := ((isLittleO_id_tropCartanChar_iff_tendsto_div example59Curve_reduced.1).mp
    ((isLittleO_id_tropCartanChar_iff_limsup_eq_zero example59Curve_reduced.1).mpr hlim)).2
  exact example59_not_growth ht

/-- Evaluating `x_0^2 + 2 x_1^2` on `[0 : 2x]` yields `8 x^2`. -/
theorem example59_eval (x : ℝ) :
    evalOrdinaryFermatPoly 2 ![1, 2] example59Curve x = 8 * x ^ 2 := by
  rw [evalOrdinaryFermatPoly_apply, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, example59Curve_zero, example59Curve_one]
  ring

/-- For `f = [0 : 2x]` and `\mathcal{P}(x) = x_0^2 + 2 x_1^2`, the total root counting function
equals `8 r^2` for all `r > 0`. -/
theorem example59_counting {r : ℝ} (hr : 0 < r) :
    ∑ j ∈ Finset.Icc 1 2,
      tropCounting (tropInv (evalOrdinaryFermatPoly 2 ![1, 2] example59Curve)) j r = 8 * r ^ 2 := by
  have heq : evalOrdinaryFermatPoly 2 ![1, 2] example59Curve =
      fun x ↦ (Polynomial.C (8 : ℝ) * Polynomial.X ^ 2).eval x := by
    ext x; rw [example59_eval]; simp
  have hent : IsTropicalEntire 2 (evalOrdinaryFermatPoly 2 ![1, 2] example59Curve) := by
    rw [heq]
    refine ⟨isTropicalMeromorphic_poly _ ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)),
      fun x j hj ↦ ?_⟩
    rcases (show j = 1 ∨ j = 2 by have := hj.1; have := hj.2; omega) with rfl | rfl
    · rw [tropJump_def, rightPoly_poly, leftPoly_poly, show (1 + 1 : ℕ) = 2 by rfl,
        sgnRight_sq, sgnLeft_sq]; simp
    · rw [tropJump_def, rightPoly_poly, leftPoly_poly]
      rcases eq_or_ne x 0 with rfl | hx
      · simp [Function.iterate_succ_apply', sgnRight_zero, sgnLeft_zero]; norm_num
      · rw [sgnRight_eq_sgnLeft_of_ne_zero hx]; ring_nf; exact le_rfl
  rw [sum_tropCounting_tropInv_of_entire hent hr, example59_eval, example59_eval, example59_eval]
  ring

/-- Without the growth hypothesis, the upper bound `\Theta T_f^2(r) = 6 r^2` fails for
`f = [0 : 2x]` and `\mathcal{P}(x) = x_0^2 + 2 x_1^2`. -/
theorem example59_upper_fails :
    ¬ ∃ E : ℝ → ℝ, E =o[Filter.atTop] (fun r ↦ (tropCartanChar example59Curve r) ^ 2) ∧
      ∀ᶠ r in Filter.atTop,
        (∑ j ∈ Finset.Icc 1 2,
            tropCounting (tropInv (evalOrdinaryFermatPoly 2 ![1, 2] example59Curve)) j r) + E r ≤
          (2 : ℝ) ^ (2 - 1) * (∑ i : Fin 2, (![1, 2] : Fin 2 → ℝ) i) *
            (tropCartanChar example59Curve r) ^ 2 := by
  rintro ⟨E, hE, hev⟩
  have hcontra : ∀ᶠ (r : ℝ) in Filter.atTop, False := by
    filter_upwards [hev, Asymptotics.isLittleO_iff.mp hE zero_lt_one,
      Filter.eventually_gt_atTop (0 : ℝ)] with r hle hEr hr
    rw [example59_counting hr, example59_tropCartanChar hr.le, Fin.sum_univ_two] at hle
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.reduceSub, pow_one] at hle
    rw [example59_tropCartanChar hr.le, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg r), one_mul, abs_le] at hEr
    nlinarith [sq_pos_of_pos hr]
  obtain ⟨r, hr⟩ := hcontra.exists
  exact hr

/-! ### 5. Sharpness Examples for the Lower and Upper Bounds (Example 5.10) -/

/-- First `1`-st tropical entire sharpness function, equal to `0` for `x ≤ 1` and
`(2 k - 1) x - (2 k^2 - 1)` on `[2 k - 1, 2 k + 1)` for `k ≥ 1`. -/
def example510F1 (x : ℝ) : ℝ :=
  if x ≤ 1 then 0
  else
    let k : ℝ := (Nat.floor ((x + 1) / 2) : ℝ)
    (2 * k - 1) * x - (2 * k ^ 2 - 1)

theorem example510F1_def :
    example510F1 = fun x ↦
      if x ≤ 1 then 0
      else (2 * (Nat.floor ((x + 1) / 2) : ℝ) - 1) * x -
        (2 * (Nat.floor ((x + 1) / 2) : ℝ) ^ 2 - 1) := by rfl

/-- Second `1`-st tropical entire sharpness function, equal to `0` for `x ≤ 2` and
`2 k x - 2 k (k + 1)` on `[2 k, 2 k + 2)` for `k ≥ 1`. -/
def example510F2 (x : ℝ) : ℝ :=
  if x ≤ 2 then 0
  else
    let k : ℝ := (Nat.floor (x / 2) : ℝ)
    2 * k * x - 2 * k * (k + 1)

theorem example510F2_def :
    example510F2 = fun x ↦
      if x ≤ 2 then 0
      else 2 * (Nat.floor (x / 2) : ℝ) * x -
        2 * (Nat.floor (x / 2) : ℝ) * ((Nat.floor (x / 2) : ℝ) + 1) := by rfl

private def segPoly1 (k : ℕ) : ℝ[X] :=
  Polynomial.C (2 * (k : ℝ) - 1) * Polynomial.X - Polynomial.C (2 * (k : ℝ) ^ 2 - 1)

private def segPoly2 (k : ℕ) : ℝ[X] :=
  Polynomial.C (2 * (k : ℝ)) * Polynomial.X - Polynomial.C (2 * (k : ℝ) * ((k : ℝ) + 1))

private lemma segPoly1_eval (k : ℕ) (x : ℝ) :
    (segPoly1 k).eval x = (2 * (k : ℝ) - 1) * x - (2 * (k : ℝ) ^ 2 - 1) := by
  simp only [segPoly1, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]

private lemma segPoly2_eval (k : ℕ) (x : ℝ) :
    (segPoly2 k).eval x = 2 * (k : ℝ) * x - 2 * (k : ℝ) * ((k : ℝ) + 1) := by
  simp only [segPoly2, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]

private lemma segPoly1_natDegree_le (k : ℕ) : (segPoly1 k).natDegree ≤ 1 :=
  (Polynomial.natDegree_sub_le _ _).trans (max_le
    ((Polynomial.natDegree_C_mul_le _ _).trans (by simp))
    ((Polynomial.natDegree_C _).le.trans (Nat.zero_le 1)))

private lemma segPoly2_natDegree_le (k : ℕ) : (segPoly2 k).natDegree ≤ 1 :=
  (Polynomial.natDegree_sub_le _ _).trans (max_le
    ((Polynomial.natDegree_C_mul_le _ _).trans (by simp))
    ((Polynomial.natDegree_C _).le.trans (Nat.zero_le 1)))

private lemma example510F1_eq_segPoly1 {k : ℕ} (hk : 1 ≤ k) {x : ℝ}
    (hx : x ∈ Set.Icc (2 * (k : ℝ) - 1) (2 * (k : ℝ) + 1)) :
    example510F1 x = (segPoly1 k).eval x := by
  rw [segPoly1_eval, example510F1_def]
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  rcases eq_or_lt_of_le hx.2 with rfl | hlt
  · have hgt : ¬ (2 * (k : ℝ) + 1 ≤ 1) := by linarith
    have hfl : Nat.floor ((2 * (k : ℝ) + 1 + 1) / 2) = k + 1 := by
      rw [show (2 * (k : ℝ) + 1 + 1) / 2 = ((k + 1 : ℕ) : ℝ) by push_cast; ring,
        Nat.floor_natCast]
    simp only [hgt, ↓reduceIte, hfl]
    push_cast; ring
  · rcases le_or_gt x 1 with hx1 | hx1
    · have hkeq : (k : ℝ) = 1 := by linarith [hx.1]
      have hxeq : x = 1 := by linarith [hx.1]
      simp only [hx1, ↓reduceIte]
      rw [hkeq, hxeq]; ring
    · have hfl : Nat.floor ((x + 1) / 2) = k := by
        rw [Nat.floor_eq_iff (by linarith)]
        constructor <;> linarith [hx.1]
      simp only [not_le.mpr hx1, ↓reduceIte, hfl]

private lemma example510F2_eq_segPoly2 {k : ℕ} (hk : 1 ≤ k) {x : ℝ}
    (hx : x ∈ Set.Icc (2 * (k : ℝ)) (2 * (k : ℝ) + 2)) :
    example510F2 x = (segPoly2 k).eval x := by
  rw [segPoly2_eval, example510F2_def]
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  rcases eq_or_lt_of_le hx.2 with rfl | hlt
  · have hgt : ¬ (2 * (k : ℝ) + 2 ≤ 2) := by linarith
    have hfl : Nat.floor ((2 * (k : ℝ) + 2) / 2) = k + 1 := by
      rw [show (2 * (k : ℝ) + 2) / 2 = ((k + 1 : ℕ) : ℝ) by push_cast; ring,
        Nat.floor_natCast]
    simp only [hgt, ↓reduceIte, hfl]
    push_cast; ring
  · rcases le_or_gt x 2 with hx2 | hx2
    · have hkeq : (k : ℝ) = 1 := by linarith [hx.1]
      have hxeq : x = 2 := by linarith [hx.1]
      simp only [hx2, ↓reduceIte]
      rw [hkeq, hxeq]; ring
    · have hfl : Nat.floor (x / 2) = k := by
        rw [Nat.floor_eq_iff (by linarith)]
        constructor <;> linarith [hx.1]
      simp only [not_le.mpr hx2, ↓reduceIte, hfl]

private lemma isPiecewisePolyOn_of_eqOn {n : ℕ} {f : ℝ → ℝ} {P : ℝ[X]} (hP : P.natDegree ≤ n)
    {a b : ℝ} (hEq : Set.EqOn f P.eval (Set.Icc a b)) : IsPiecewisePolyOn n f a b :=
  ⟨P.continuous.continuousOn.congr fun _ ht ↦ hEq ht, fun _ ↦
    ⟨1, fun i ↦ if i = 0 then a else b, fun _ ↦ P, rfl, rfl,
      fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all,
      fun i ↦ ⟨hP, fun t ht ↦ by fin_cases i; exact hEq ht⟩⟩⟩

private lemma example510F1_meromorphic : IsTropicalMeromorphic 1 example510F1 := by
  have hpos : ∀ N : ℕ, IsPiecewisePolyOn 1 example510F1 1 (2 * (N : ℝ) + 1) := fun N ↦ by
    induction N with
    | zero =>
      rw [Nat.cast_zero, mul_zero, zero_add]
      exact isPiecewisePolyOn_of_eqOn (P := 0) (by simp) fun _ ht ↦ by
        rw [example510F1_def]; simp [ht.2]
    | succ N ih =>
      exact ih.join (by linarith [Nat.cast_nonneg (α := ℝ) N]) (by push_cast; linarith) <|
        isPiecewisePolyOn_of_eqOn (segPoly1_natDegree_le (N + 1)) fun _ ht ↦
          example510F1_eq_segPoly1 (by omega)
            ⟨by push_cast; linarith [ht.1], by push_cast at ht ⊢; linarith [ht.2]⟩
  have hp : ∀ a b : ℝ, a ≤ b → IsPiecewisePolyOn 1 example510F1 a b := fun a b _ ↦ by
    obtain ⟨N, hN⟩ := exists_nat_gt ((max b 1 - 1) / 2)
    have hneg : IsPiecewisePolyOn 1 example510F1 (min a 1) 1 :=
      isPiecewisePolyOn_of_eqOn (P := 0) (by simp) fun _ ht ↦ by
        rw [example510F1_def]; simp [ht.2]
    exact (hneg.join (min_le_right a 1) (by linarith [Nat.cast_nonneg (α := ℝ) N]) (hpos N)).mono
      (min_le_left a 1) (by linarith [le_max_left b 1])
  exact ⟨continuous_iff_continuousAt.mpr fun x ↦ (hp (x - 1) (x + 1) (by linarith)).continuousOn
    |>.continuousAt (Icc_mem_nhds (by linarith) (by linarith)), hp⟩

private lemma example510F2_meromorphic : IsTropicalMeromorphic 1 example510F2 := by
  have hpos : ∀ N : ℕ, IsPiecewisePolyOn 1 example510F2 2 (2 * (N : ℝ) + 2) := fun N ↦ by
    induction N with
    | zero =>
      rw [Nat.cast_zero, mul_zero, zero_add]
      exact isPiecewisePolyOn_of_eqOn (P := 0) (by simp) fun _ ht ↦ by
        rw [example510F2_def]; simp [ht.2]
    | succ N ih =>
      exact ih.join (by linarith [Nat.cast_nonneg (α := ℝ) N]) (by push_cast; linarith) <|
        isPiecewisePolyOn_of_eqOn (segPoly2_natDegree_le (N + 1)) fun _ ht ↦
          example510F2_eq_segPoly2 (by omega)
            ⟨by push_cast; linarith [ht.1], by push_cast at ht ⊢; linarith [ht.2]⟩
  have hp : ∀ a b : ℝ, a ≤ b → IsPiecewisePolyOn 1 example510F2 a b := fun a b _ ↦ by
    obtain ⟨N, hN⟩ := exists_nat_gt ((max b 2 - 2) / 2)
    have hneg : IsPiecewisePolyOn 1 example510F2 (min a 2) 2 :=
      isPiecewisePolyOn_of_eqOn (P := 0) (by simp) fun _ ht ↦ by
        rw [example510F2_def]; simp [ht.2]
    exact (hneg.join (min_le_right a 2) (by linarith [Nat.cast_nonneg (α := ℝ) N]) (hpos N)).mono
      (min_le_left a 2) (by linarith [le_max_left b 2])
  exact ⟨continuous_iff_continuousAt.mpr fun x ↦ (hp (x - 1) (x + 1) (by linarith)).continuousOn
    |>.continuousAt (Icc_mem_nhds (by linarith) (by linarith)), hp⟩

private lemma example510F1_jump_info (x : ℝ) :
    0 ≤ tropJump example510F1 1 x ∧
      (tropJump example510F1 1 x ≠ 0 → ∃ k : ℕ, 1 ≤ k ∧ x = 2 * (k : ℝ) - 1) := by
  rcases lt_trichotomy x 1 with hx | rfl | hx
  · have hr : rightPoly example510F1 x = 0 :=
      rightPoly_eq_of_eqOn (by linarith : 0 < (1 - x) / 2) fun t ht ↦ by
        rw [example510F1_def]; simp [show t ≤ 1 by linarith [ht.2]]
    have hl : leftPoly example510F1 x = 0 :=
      leftPoly_eq_of_eqOn zero_lt_one fun t ht ↦ by
        rw [example510F1_def]; simp [show t ≤ 1 by linarith [ht.2]]
    rw [tropJump_one_eq_sub_slopes, rSlope, lSlope, hr, hl]; simp
  · have hr : rightPoly example510F1 1 = segPoly1 1 :=
      rightPoly_eq_of_eqOn (by norm_num : (0 : ℝ) < 2) fun _ ht ↦
        example510F1_eq_segPoly1 le_rfl
          ⟨by norm_num at ht ⊢; exact ht.1, by norm_num at ht ⊢; exact ht.2⟩
    have hl : leftPoly example510F1 1 = 0 :=
      leftPoly_eq_of_eqOn zero_lt_one fun _ ht ↦ by rw [example510F1_def]; simp [ht.2]
    rw [tropJump_one_eq_sub_slopes, rSlope, lSlope, hr, hl]
    refine ⟨by simp [segPoly1], fun _ ↦ ⟨1, le_rfl, by norm_num⟩⟩
  · generalize hk_def : Nat.floor ((x + 1) / 2) = k
    have hk_ge1 : 1 ≤ k := by
      rw [← hk_def]; exact Nat.le_floor (by push_cast; linarith)
    have hk_le : 2 * (k : ℝ) - 1 ≤ x := by
      linarith [hk_def ▸ Nat.floor_le (by linarith : 0 ≤ (x + 1) / 2)]
    have hk_lt : x < 2 * (k : ℝ) + 1 := by
      linarith [hk_def ▸ Nat.lt_floor_add_one ((x + 1) / 2)]
    have hr : rightPoly example510F1 x = segPoly1 k :=
      rightPoly_eq_of_eqOn (sub_pos.mpr hk_lt) fun _ ht ↦
        example510F1_eq_segPoly1 hk_ge1 ⟨le_trans hk_le ht.1, by linarith [ht.2]⟩
    rcases eq_or_lt_of_le hk_le with hkeq | hklt
    · have hk2 : 2 ≤ k := by
        by_contra hlt; have hk1 : k = 1 := by omega
        subst hk1; norm_num at hkeq; linarith
      obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      have hl : leftPoly example510F1 x = segPoly1 k' :=
        leftPoly_eq_of_eqOn (by norm_num : (0 : ℝ) < 2) fun _ ht ↦
          example510F1_eq_segPoly1 (by omega)
            ⟨by push_cast at hkeq; linarith [ht.1], by push_cast at hkeq; linarith [ht.2]⟩
      rw [tropJump_one_eq_sub_slopes, rSlope, lSlope, hr, hl]
      have hderiv : (segPoly1 k'.succ).derivative.eval x - (segPoly1 k').derivative.eval x = 2 := by
        simp only [segPoly1, Polynomial.derivative_sub, Polynomial.derivative_mul,
          Polynomial.derivative_C, zero_mul, zero_add, Polynomial.derivative_X, mul_one,
          sub_zero, Polynomial.eval_C, Nat.cast_succ]
        ring
      refine ⟨by linarith, fun _ ↦ ⟨k' + 1, by omega, hkeq.symm⟩⟩
    · have hl : leftPoly example510F1 x = segPoly1 k :=
        leftPoly_eq_of_eqOn (sub_pos.mpr hklt) fun _ ht ↦
          example510F1_eq_segPoly1 hk_ge1 ⟨by linarith [ht.1], le_trans ht.2 hk_lt.le⟩
      rw [tropJump_one_eq_sub_slopes, rSlope, lSlope, hr, hl]; simp

private lemma example510F2_jump_info (x : ℝ) :
    0 ≤ tropJump example510F2 1 x ∧
      (tropJump example510F2 1 x ≠ 0 → ∃ k : ℕ, 1 ≤ k ∧ x = 2 * (k : ℝ)) := by
  rcases lt_trichotomy x 2 with hx | rfl | hx
  · have hr : rightPoly example510F2 x = 0 :=
      rightPoly_eq_of_eqOn (by linarith : 0 < (2 - x) / 2) fun t ht ↦ by
        rw [example510F2_def]; simp [show t ≤ 2 by linarith [ht.2]]
    have hl : leftPoly example510F2 x = 0 :=
      leftPoly_eq_of_eqOn zero_lt_one fun t ht ↦ by
        rw [example510F2_def]; simp [show t ≤ 2 by linarith [ht.2]]
    rw [tropJump_one_eq_sub_slopes, rSlope, lSlope, hr, hl]; simp
  · have hr : rightPoly example510F2 2 = segPoly2 1 :=
      rightPoly_eq_of_eqOn (by norm_num : (0 : ℝ) < 2) fun _ ht ↦
        example510F2_eq_segPoly2 le_rfl
          ⟨by norm_num at ht ⊢; exact ht.1, by norm_num at ht ⊢; exact ht.2⟩
    have hl : leftPoly example510F2 2 = 0 :=
      leftPoly_eq_of_eqOn zero_lt_one fun _ ht ↦ by rw [example510F2_def]; simp [ht.2]
    rw [tropJump_one_eq_sub_slopes, rSlope, lSlope, hr, hl]
    refine ⟨by simp [segPoly2], fun _ ↦ ⟨1, le_rfl, by norm_num⟩⟩
  · generalize hk_def : Nat.floor (x / 2) = k
    have hk_ge1 : 1 ≤ k := by
      rw [← hk_def]; exact Nat.le_floor (by push_cast; linarith)
    have hk_le : 2 * (k : ℝ) ≤ x := by
      linarith [hk_def ▸ Nat.floor_le (by linarith : 0 ≤ x / 2)]
    have hk_lt : x < 2 * (k : ℝ) + 2 := by
      linarith [hk_def ▸ Nat.lt_floor_add_one (x / 2)]
    have hr : rightPoly example510F2 x = segPoly2 k :=
      rightPoly_eq_of_eqOn (sub_pos.mpr hk_lt) fun _ ht ↦
        example510F2_eq_segPoly2 hk_ge1 ⟨le_trans hk_le ht.1, by linarith [ht.2]⟩
    rcases eq_or_lt_of_le hk_le with hkeq | hklt
    · have hk2 : 2 ≤ k := by
        by_contra hlt; have hk1 : k = 1 := by omega
        subst hk1; norm_num at hkeq; linarith
      obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      have hl : leftPoly example510F2 x = segPoly2 k' :=
        leftPoly_eq_of_eqOn (by norm_num : (0 : ℝ) < 2) fun _ ht ↦
          example510F2_eq_segPoly2 (by omega)
            ⟨by push_cast at hkeq; linarith [ht.1], by push_cast at hkeq; linarith [ht.2]⟩
      rw [tropJump_one_eq_sub_slopes, rSlope, lSlope, hr, hl]
      have hderiv : (segPoly2 k'.succ).derivative.eval x - (segPoly2 k').derivative.eval x = 2 := by
        simp only [segPoly2, Polynomial.derivative_sub, Polynomial.derivative_mul,
          Polynomial.derivative_C, zero_mul, zero_add, Polynomial.derivative_X, mul_one,
          sub_zero, Polynomial.eval_C, Nat.cast_succ]
        ring
      refine ⟨by linarith, fun _ ↦ ⟨k' + 1, by omega, hkeq.symm⟩⟩
    · have hl : leftPoly example510F2 x = segPoly2 k :=
        leftPoly_eq_of_eqOn (sub_pos.mpr hklt) fun _ ht ↦
          example510F2_eq_segPoly2 hk_ge1 ⟨by linarith [ht.1], le_trans ht.2 hk_lt.le⟩
      rw [tropJump_one_eq_sub_slopes, rSlope, lSlope, hr, hl]; simp

/-- `example510F1` is `1`-st tropical entire. -/
theorem example510F1_entire : IsTropicalEntire 1 example510F1 :=
  ⟨example510F1_meromorphic, fun x j hj ↦ by
    obtain rfl : j = 1 := le_antisymm hj.2 hj.1
    exact (example510F1_jump_info x).1⟩

/-- `example510F2` is `1`-st tropical entire. -/
theorem example510F2_entire : IsTropicalEntire 1 example510F2 :=
  ⟨example510F2_meromorphic, fun x j hj ↦ by
    obtain rfl : j = 1 := le_antisymm hj.2 hj.1
    exact (example510F2_jump_info x).1⟩

/-- The curve `g = [0 : f_1]` is a reduced representation of a `1`-st tropical holomorphic curve. -/
theorem example510G_reduced : IsReducedRep 1 1 ![fun _ ↦ 0, example510F1] := by
  refine ⟨fun i ↦ ?_, fun x j hj ↦ ⟨0, ?_⟩⟩
  · fin_cases i
    · exact isTropicalEntire_const 1 0
    · exact example510F1_entire
  · obtain rfl : j = 1 := le_antisymm hj.2 hj.1
    change tropJump (fun _ ↦ (0 : ℝ)) 1 x = 0
    have h0 : (fun _ : ℝ ↦ (0 : ℝ)) = fun t ↦ (Polynomial.C (0 : ℝ)).eval t := by ext; simp
    rw [h0, tropJump_def, rightPoly_poly, leftPoly_poly]; simp

/-- The curve `h = [f_1 : f_2]` is a reduced representation of a `1`-st tropical holomorphic curve
(since `f_1` has roots at odd positive integers and `f_2` at even positive integers). -/
theorem example510H_reduced : IsReducedRep 1 1 ![example510F1, example510F2] := by
  refine ⟨fun i ↦ ?_, fun x j hj ↦ ?_⟩
  · fin_cases i
    · exact example510F1_entire
    · exact example510F2_entire
  · obtain rfl : j = 1 := le_antisymm hj.2 hj.1
    by_cases h1 : tropJump example510F1 1 x = 0
    · exact ⟨0, h1⟩
    · refine ⟨1, ?_⟩
      by_contra h2
      obtain ⟨k₁, _, hk1⟩ := (example510F1_jump_info x).2 h1
      obtain ⟨k₂, _, hk2⟩ := (example510F2_jump_info x).2 h2
      have hcast : (2 * k₁ : ℕ) = 2 * k₂ + 1 := by
        exact_mod_cast (show (2 * (k₁ : ℝ)) = 2 * (k₂ : ℝ) + 1 by linarith)
      omega

private lemma example510F1_bounds {x : ℝ} (hx : 1 ≤ x) :
    (x - 1) ^ 2 / 2 ≤ example510F1 x ∧ example510F1 x ≤ (x - 1) ^ 2 / 2 + 1 / 2 := by
  let k := Nat.floor ((x + 1) / 2)
  have hk_ge1 : 1 ≤ k := Nat.le_floor (by push_cast; linarith)
  have hk_le : 2 * (k : ℝ) - 1 ≤ x := by
    linarith [Nat.floor_le (by linarith : 0 ≤ (x + 1) / 2)]
  have hk_lt : x < 2 * (k : ℝ) + 1 := by linarith [Nat.lt_floor_add_one ((x + 1) / 2)]
  rw [example510F1_eq_segPoly1 hk_ge1 ⟨hk_le, hk_lt.le⟩, segPoly1_eval]
  have hid : (2 * (k : ℝ) - 1) * x - (2 * (k : ℝ) ^ 2 - 1) - (x - 1) ^ 2 / 2 =
      1 / 2 - (x - 2 * (k : ℝ)) ^ 2 / 2 := by ring
  have hsq : (x - 2 * (k : ℝ)) ^ 2 ≤ 1 := by
    have : |x - 2 * (k : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    nlinarith [sq_abs (x - 2 * (k : ℝ))]
  constructor <;> nlinarith [sq_nonneg (x - 2 * (k : ℝ))]

private lemma example510F2_bounds {x : ℝ} (hx : 2 ≤ x) :
    (x - 1) ^ 2 / 2 - 1 / 2 ≤ example510F2 x ∧ example510F2 x ≤ (x - 1) ^ 2 / 2 := by
  let k := Nat.floor (x / 2)
  have hk_ge1 : 1 ≤ k := Nat.le_floor (by push_cast; linarith)
  have hk_le : 2 * (k : ℝ) ≤ x := by linarith [Nat.floor_le (by linarith : 0 ≤ x / 2)]
  have hk_lt : x < 2 * (k : ℝ) + 2 := by linarith [Nat.lt_floor_add_one (x / 2)]
  rw [example510F2_eq_segPoly2 hk_ge1 ⟨hk_le, hk_lt.le⟩, segPoly2_eval]
  have hid : 2 * (k : ℝ) * x - 2 * (k : ℝ) * ((k : ℝ) + 1) - (x - 1) ^ 2 / 2 =
      -((x - (2 * (k : ℝ) + 1)) ^ 2 / 2) := by ring
  have hsq : (x - (2 * (k : ℝ) + 1)) ^ 2 ≤ 1 := by
    have : |x - (2 * (k : ℝ) + 1)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    nlinarith [sq_abs (x - (2 * (k : ℝ) + 1))]
  constructor <;> nlinarith [sq_nonneg (x - (2 * (k : ℝ) + 1))]

private lemma example510F1_nonneg (x : ℝ) : 0 ≤ example510F1 x := by
  rcases le_or_gt x 1 with hx | hx
  · rw [example510F1_def]; simp [hx]
  · linarith [(example510F1_bounds hx.le).1, sq_nonneg (x - 1)]

private lemma example510F2_le_example510F1 (x : ℝ) : example510F2 x ≤ example510F1 x := by
  rcases le_or_gt x 2 with hx | hx
  · rw [example510F2_def]; simp [hx, example510F1_nonneg x]
  · linarith [(example510F2_bounds hx.le).2, (example510F1_bounds (by linarith)).1]

private lemma example510G_tropCartanChar_eq {r : ℝ} (hr : 0 ≤ r) :
    tropCartanChar ![fun _ ↦ 0, example510F1] r = example510F1 r / 2 := by
  rw [tropCartanChar_def, curveMax_pair, curveMax_pair, curveMax_pair,
    max_eq_right (example510F1_nonneg r), max_eq_right (example510F1_nonneg (-r)),
    max_eq_right (example510F1_nonneg 0),
    show example510F1 (-r) = 0 by rw [example510F1_def]; simp [show -r ≤ 1 by linarith],
    show example510F1 0 = 0 by rw [example510F1_def]; norm_num]
  ring

private lemma example510H_tropCartanChar_eq (r : ℝ) :
    tropCartanChar ![example510F1, example510F2] r =
      tropCartanChar ![fun _ ↦ 0, example510F1] r := by
  simp only [tropCartanChar_def, curveMax_pair, max_eq_left (example510F2_le_example510F1 _),
    max_eq_right (example510F1_nonneg _)]

/-- Asymptotics `T_g(r) = r^2 / 4 + o(r^2)` for the lower-bound sharpness curve `g = [0 : f_1]`. -/
theorem example510G_tropCartanChar_asymp :
    (fun r ↦ tropCartanChar ![fun _ ↦ 0, example510F1] r - r ^ 2 / 4)
      =o[Filter.atTop] (fun r ↦ r ^ 2) := by
  have hO : (fun r ↦ tropCartanChar ![fun _ ↦ 0, example510F1] r - r ^ 2 / 4)
      =O[Filter.atTop] (fun r ↦ r) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨1, ?_⟩
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with r hr
    rw [example510G_tropCartanChar_eq (by linarith), Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (show (0 : ℝ) < r by linarith), one_mul]
    obtain ⟨h1, h2⟩ := example510F1_bounds hr
    have hsq : (r - 1) ^ 2 = r ^ 2 - 2 * r + 1 := by ring
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  refine hO.trans_isLittleO ?_
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Filter.eventually_ge_atTop (max (1 / c) 1)] with r hr
  have hr1 : 1 ≤ r := le_trans (le_max_right _ _) hr
  have hrc : 1 / c ≤ r := le_trans (le_max_left _ _) hr
  have hcr : 1 ≤ c * r := by
    have := mul_le_mul_of_nonneg_left hrc hc.le
    rwa [mul_one_div_cancel hc.ne'] at this
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by linarith), abs_of_pos (by positivity)]
  nlinarith

/-- The lower-bound sharpness curve `g = [0 : f_1]` satisfies the growth assumption
`\limsup_{r \to \infty} r / T_g(r) = 0`. -/
theorem example510G_growth :
    Filter.limsup
      (fun r ↦ ENNReal.ofReal r / ENNReal.ofReal (tropCartanChar ![fun _ ↦ 0, example510F1] r))
      Filter.atTop = 0 := by
  rw [← isLittleO_id_tropCartanChar_iff_limsup_eq_zero example510G_reduced.1,
    Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Filter.eventually_ge_atTop (max (16 / c) 4)] with r hr
  have hr4 : 4 ≤ r := le_trans (le_max_right _ _) hr
  have hrc : 16 / c ≤ r := le_trans (le_max_left _ _) hr
  have hcr : 16 ≤ c * r := by
    have := mul_le_mul_of_nonneg_left hrc hc.le
    rwa [mul_div_cancel₀ _ hc.ne'] at this
  have hT_ge : r ^ 2 / 16 ≤ tropCartanChar ![fun _ ↦ 0, example510F1] r := by
    rw [example510G_tropCartanChar_eq (by linarith)]
    have hb := (example510F1_bounds (by linarith : 1 ≤ r)).1
    have hsq : r ^ 2 / 8 ≤ (r - 1) ^ 2 / 2 := by nlinarith
    linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by linarith),
    abs_of_nonneg (tropCartanChar_nonneg example510G_reduced.1 (by linarith))]
  nlinarith

/-- Sharpness of the lower bound: for `g = [0 : f_1]` and `\mathcal{P}_1(x) = x_0 + x_1`,
`N^{(1)}(r, 1_0 \oslash (\mathcal{P}_1 \circ g)) = T_g(r)` for all `r > 0`. -/
theorem example510G_counting_eq {r : ℝ} (hr : 0 < r) :
    tropCounting (tropInv (evalOrdinaryFermatPoly 1 ![1, 1] ![fun _ ↦ 0, example510F1])) 1 r =
      tropCartanChar ![fun _ ↦ 0, example510F1] r := by
  have heq : evalOrdinaryFermatPoly 1 ![1, 1] ![fun _ ↦ 0, example510F1] = example510F1 := by
    ext x; rw [evalOrdinaryFermatPoly_apply, Fin.sum_univ_two]; simp
  have hsum := sum_tropCounting_tropInv_of_entire example510F1_entire hr
  rw [Finset.Icc_self, Finset.sum_singleton] at hsum
  rw [heq, hsum, example510G_tropCartanChar_eq hr.le,
    show example510F1 (-r) = 0 by rw [example510F1_def]; simp [show -r ≤ 1 by linarith],
    show example510F1 0 = 0 by rw [example510F1_def]; norm_num]
  ring

/-- Asymptotics `T_h(r) = r^2 / 4 + o(r^2)` for the upper-bound sharpness curve
`h = [f_1 : f_2]`. -/
theorem example510H_tropCartanChar_asymp :
    (fun r ↦ tropCartanChar ![example510F1, example510F2] r - r ^ 2 / 4)
      =o[Filter.atTop] (fun r ↦ r ^ 2) := by
  simpa only [example510H_tropCartanChar_eq] using example510G_tropCartanChar_asymp

/-- The upper-bound sharpness curve `h = [f_1 : f_2]` satisfies the growth assumption
`\limsup_{r \to \infty} r / T_h(r) = 0`. -/
theorem example510H_growth :
    Filter.limsup
      (fun r ↦ ENNReal.ofReal r / ENNReal.ofReal (tropCartanChar ![example510F1, example510F2] r))
      Filter.atTop = 0 := by
  simpa only [example510H_tropCartanChar_eq] using example510G_growth

private lemma example510H_counting_eq {r : ℝ} (hr : 0 < r) :
    tropCounting (tropInv (evalOrdinaryFermatPoly 1 ![1, 1] ![example510F1, example510F2])) 1 r =
      (example510F1 r + example510F2 r) / 2 := by
  have heq : evalOrdinaryFermatPoly 1 ![1, 1] ![example510F1, example510F2] =
      example510F1 + example510F2 := by
    ext x; rw [evalOrdinaryFermatPoly_apply, Fin.sum_univ_two]; simp
  have hsum := sum_tropCounting_tropInv_of_entire (example510F1_entire.add example510F2_entire) hr
  rw [Finset.Icc_self, Finset.sum_singleton] at hsum
  rw [heq, hsum]
  simp only [Pi.add_apply,
    show example510F1 (-r) = 0 by rw [example510F1_def]; simp [show -r ≤ 1 by linarith],
    show example510F2 (-r) = 0 by rw [example510F2_def]; simp [show -r ≤ 2 by linarith],
    show example510F1 0 = 0 by rw [example510F1_def]; norm_num,
    show example510F2 0 = 0 by rw [example510F2_def]; norm_num]
  ring

/-- Asymptotics `N^{(1)}(r, 1_0 \oslash (\mathcal{P}_2 \circ h)) = r^2 / 2 + o(r^2)` for
`h = [f_1 : f_2]` and `\mathcal{P}_2(x) = x_0 + x_1`. -/
theorem example510H_counting_asymp_sq :
    (fun r ↦ tropCounting
        (tropInv (evalOrdinaryFermatPoly 1 ![1, 1] ![example510F1, example510F2])) 1 r - r ^ 2 / 2)
      =o[Filter.atTop] (fun r ↦ r ^ 2) := by
  have hO : (fun r ↦ tropCounting
        (tropInv (evalOrdinaryFermatPoly 1 ![1, 1] ![example510F1, example510F2])) 1 r - r ^ 2 / 2)
      =O[Filter.atTop] (fun r ↦ r) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨2, ?_⟩
    filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with r hr
    rw [example510H_counting_eq (by linarith), Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (show (0 : ℝ) < r by linarith)]
    obtain ⟨h1, h2⟩ := example510F1_bounds (by linarith)
    obtain ⟨h3, h4⟩ := example510F2_bounds hr
    have hsq : (r - 1) ^ 2 = r ^ 2 - 2 * r + 1 := by ring
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  refine hO.trans_isLittleO ?_
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Filter.eventually_ge_atTop (max (1 / c) 1)] with r hr
  have hr1 : 1 ≤ r := le_trans (le_max_right _ _) hr
  have hrc : 1 / c ≤ r := le_trans (le_max_left _ _) hr
  have hcr : 1 ≤ c * r := by
    have := mul_le_mul_of_nonneg_left hrc hc.le
    rwa [mul_one_div_cancel hc.ne'] at this
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by linarith), abs_of_pos (by positivity)]
  nlinarith

/-- Sharpness of the upper bound: for `h = [f_1 : f_2]` and `\mathcal{P}_2(x) = x_0 + x_1`,
`N^{(1)}(r, 1_0 \oslash (\mathcal{P}_2 \circ h)) = 2 T_h(r) + o(T_h(r))`. -/
theorem example510H_counting_sharp_upper :
    (fun r ↦ tropCounting
        (tropInv (evalOrdinaryFermatPoly 1 ![1, 1] ![example510F1, example510F2])) 1 r -
        2 * tropCartanChar ![example510F1, example510F2] r)
      =o[Filter.atTop] tropCartanChar ![example510F1, example510F2] := by
  have hO : (fun r ↦ tropCounting
        (tropInv (evalOrdinaryFermatPoly 1 ![1, 1] ![example510F1, example510F2])) 1 r -
        2 * tropCartanChar ![example510F1, example510F2] r)
      =O[Filter.atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨1 / 2, ?_⟩
    filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with r hr
    rw [example510H_counting_eq (by linarith), example510H_tropCartanChar_eq,
      example510G_tropCartanChar_eq (by linarith), Real.norm_eq_abs, Real.norm_eq_abs,
      abs_one, mul_one, abs_le]
    obtain ⟨h1, h2⟩ := example510F1_bounds (by linarith)
    obtain ⟨h3, h4⟩ := example510F2_bounds hr
    constructor <;> linarith
  have h1_o : (fun _ : ℝ ↦ (1 : ℝ)) =o[Filter.atTop]
      tropCartanChar ![example510F1, example510F2] :=
    (Asymptotics.isBigO_iff.mpr ⟨1, by
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with r hr
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, abs_of_pos (by linarith), one_mul]
      exact hr⟩).trans_isLittleO
      ((isLittleO_id_tropCartanChar_iff_limsup_eq_zero example510H_reduced.1).mpr
        example510H_growth)
  exact hO.trans_isLittleO h1_o

end Papers.arxiv_2602_03500
