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

public import Papers.arxiv_2602_03500.Casoratian
public import Papers.arxiv_2602_03500.HyperExp
public import Papers.arxiv_2602_03500.WellDefined

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Section 6 Counterexamples for the Tropical Casoratian Relation

Formalization of the two Section 6 sharpness examples from *n-th Tropical Nevanlinna Theory*
(`arXiv:2602.03500`):

1. **Higher-degree counterexample (Example 6.3)**: the `2`-nd tropical holomorphic well-defined
   curve `f = [f₀ : f₁]` with `f₀(x) = ±x²` and `f₁(x) = -f₀(x)` has `T_f(r) = r²`, zero
   componentwise root counting, and Casoratian root counting `r²`, showing that for `n ≥ 2` the
   error term in the tropical Casoratian relation cannot be simplified to `o(T_f(r) / r^σ)`
   outside a set of finite logarithmic measure.
2. **Hyper-order sharpness example (Corollary 6.4)**: the `1`-st tropical holomorphic curve
   `f = [0 : e_α]` (`α > 1`) has unit hyper-order `ρ₂(T_f) = 1`, Casoratian `α · e_α`, and
   Casoratian root counting `α` times the componentwise sum, showing that the growth hypothesis
   `ρ₂ < 1` cannot be dropped.

## Main declarations

* `Papers.arxiv_2602_03500.example63F0`, `Papers.arxiv_2602_03500.example63F1`,
  `Papers.arxiv_2602_03500.example63Curve`, `Papers.arxiv_2602_03500.example63_reduced`,
  `Papers.arxiv_2602_03500.example63_wellDefined`,
  `Papers.arxiv_2602_03500.example63_casoratian_eq`,
  `Papers.arxiv_2602_03500.example63_tropCartanChar`,
  `Papers.arxiv_2602_03500.example63_sum_counting_components`,
  `Papers.arxiv_2602_03500.example63_sum_counting_casoratian`,
  `Papers.arxiv_2602_03500.example63_simplified_rhs_fails`: signed-quadratic `2`-nd tropical
  holomorphic curve counterexample.
* `Papers.arxiv_2602_03500.sharpness64Curve`,
  `Papers.arxiv_2602_03500.sharpness64_reduced`,
  `Papers.arxiv_2602_03500.sharpness64_tropCartanChar`,
  `Papers.arxiv_2602_03500.sharpness64_hyperOrder`,
  `Papers.arxiv_2602_03500.sharpness64_casoratian`,
  `Papers.arxiv_2602_03500.sharpness64_sum_counting`,
  `Papers.arxiv_2602_03500.sharpness64_casoratian_counting`,
  `Papers.arxiv_2602_03500.sharpness64_cor63_fails`: hyper-exponential sharpness example for
  the unit hyper-order threshold.

## Source correspondence

* Section 6 (Example 6.3 and the sharpness example following Corollary ) of
  `tropical_tan.tex` (`arXiv:2602.03500`).

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped Polynomial

namespace Papers.arxiv_2602_03500

/-! ### 1. Higher-Degree Tropical Casoratian Counterexample -/

/-- First coordinate `f₀(x) = -x²` (`x ≤ 0`), `x²` (`x > 0`) of the signed-quadratic `2`-nd
tropical holomorphic curve. -/
def example63F0 (x : ℝ) : ℝ :=
  if x ≤ 0 then -x ^ 2 else x ^ 2

theorem example63F0_def (x : ℝ) :
    example63F0 x = if x ≤ 0 then -x ^ 2 else x ^ 2 := by
  rfl

/-- Second coordinate `f₁(x) = x²` (`x ≤ 0`), `-x²` (`x > 0`) of the signed-quadratic `2`-nd
tropical holomorphic curve. -/
def example63F1 (x : ℝ) : ℝ :=
  if x ≤ 0 then x ^ 2 else -x ^ 2

theorem example63F1_def (x : ℝ) :
    example63F1 x = if x ≤ 0 then x ^ 2 else -x ^ 2 := by
  rfl

/-- The signed-quadratic `2`-nd tropical holomorphic curve `[f₀ : f₁]`. -/
def example63Curve : Fin 2 → ℝ → ℝ :=
  ![example63F0, example63F1]

theorem example63Curve_def : example63Curve = ![example63F0, example63F1] := by
  rfl

@[simp] theorem example63Curve_zero : example63Curve 0 = example63F0 := by
  rfl

@[simp] theorem example63Curve_one : example63Curve 1 = example63F1 := by
  rfl

/-- The first coordinate agrees everywhere with the signed quadratic `example1Fun`. -/
theorem example63F0_eq_example1Fun (x : ℝ) : example63F0 x = example1Fun x := by
  rw [example63F0_def]
  split_ifs with hx
  · exact (example1Fun_eq_neg_sq_of_nonpos hx).symm
  · exact (example1Fun_eq_sq_of_nonneg (not_le.mp hx).le).symm

/-- The second coordinate is the pointwise negation of the first coordinate. -/
theorem example63F1_eq_neg_example63F0 (x : ℝ) : example63F1 x = -example63F0 x := by
  rw [example63F1_def, example63F0_def]
  split_ifs <;> ring

private lemma example63F0_eq_fun : example63F0 = example1Fun :=
  funext example63F0_eq_example1Fun

private lemma example63F1_eq_fun : example63F1 = -example1Fun :=
  funext fun x ↦ by rw [example63F1_eq_neg_example63F0, example63F0_eq_example1Fun]; rfl

private lemma example63F1_nowhereVanishing : IsTropicalNowhereVanishingEntire 2 example63F1 := by
  rw [example63F1_eq_fun]
  have hjump : ∀ x : ℝ, ∀ j ∈ Set.Icc 1 2, tropJump (-example1Fun) j x = 0 := fun x j hj ↦ by
    rw [tropJump_neg, example1Fun_nowhereVanishing.tropJump_eq_zero x hj, neg_zero]
  exact ⟨⟨example1Fun_nowhereVanishing.isTropicalEntire.isTropicalMeromorphic.neg,
    fun x j hj ↦ (hjump x j hj).ge⟩, hjump⟩

/-- The signed-quadratic curve is a reduced representation of a `2`-nd tropical holomorphic
curve. -/
theorem example63_reduced : IsReducedRep 2 1 example63Curve := by
  refine ⟨fun i ↦ ?_, fun x j hj ↦ ⟨0, ?_⟩⟩
  · fin_cases i
    · change IsTropicalEntire 2 (example63Curve 0)
      rw [example63Curve_zero, example63F0_eq_fun]
      exact example1Fun_nowhereVanishing.isTropicalEntire
    · change IsTropicalEntire 2 (example63Curve 1)
      rw [example63Curve_one]
      exact example63F1_nowhereVanishing.isTropicalEntire
  · rw [example63Curve_zero, example63F0_eq_fun]
    exact example1Fun_nowhereVanishing.tropJump_eq_zero x hj

/-- Every coordinate quotient `f_i ⊘ f_0` of the signed-quadratic curve is a well-defined `2`-nd
tropical meromorphic function. -/
theorem example63_wellDefined :
    ∀ i : Fin 2, IsWellDefinedTropical 2 (tropDiv (example63Curve i) (example63Curve 0)) := by
  intro i
  fin_cases i
  · change IsWellDefinedTropical 2 (tropDiv (example63Curve 0) (example63Curve 0))
    have hzero : tropDiv (example63Curve 0) (example63Curve 0) = fun _ ↦ (0 : ℝ) := by
      ext x; simp
    rw [hzero]
    refine ⟨isTropicalMeromorphic_const 2 0, fun x ↦ ⟨?_, ?_⟩⟩
    · have hr : rightPoly (fun _ ↦ (0 : ℝ)) x = 0 :=
        rightPoly_eq_of_eqOn zero_lt_one fun _ _ ↦ by simp
      rw [hr]
      exact isWellDefinedPoly_of_natDegree_le_one (by simp)
    · have hl : leftPoly (fun _ ↦ (0 : ℝ)) x = 0 :=
        leftPoly_eq_of_eqOn zero_lt_one fun _ _ ↦ by simp
      rw [hl]
      exact isWellDefinedPoly_of_natDegree_le_one (by simp)
  · change IsWellDefinedTropical 2 (tropDiv (example63Curve 1) (example63Curve 0))
    have hdiv : tropDiv (example63Curve 1) (example63Curve 0) = (-2 : ℝ) • example1Fun := by
      ext x
      simp only [example63Curve_one, example63Curve_zero, tropDiv_def, Pi.sub_apply,
        example63F1_eq_neg_example63F0, example63F0_eq_example1Fun, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hdiv]
    refine ⟨example1Fun_nowhereVanishing.isTropicalEntire.isTropicalMeromorphic.smul (-2),
      fun x ↦ ⟨?_, ?_⟩⟩
    · by_cases hx : 0 ≤ x
      · have hr : rightPoly ((-2 : ℝ) • example1Fun) x =
            Polynomial.C (-2) * Polynomial.X ^ 2 + Polynomial.C 0 :=
          rightPoly_eq_of_eqOn zero_lt_one fun t ht ↦ by
            simp only [Pi.smul_apply, smul_eq_mul, map_zero, add_zero, Polynomial.eval_mul,
              Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
            rw [example1Fun_eq_sq_of_nonneg (le_trans hx ht.1)]
        rw [hr]
        exact isWellDefinedPoly_C_mul_X_pow_add_C (-2) 0 2
      · have hr : rightPoly ((-2 : ℝ) • example1Fun) x =
            Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C 0 :=
          rightPoly_eq_of_eqOn (neg_pos.mpr (not_le.mp hx)) fun t ht ↦ by
            simp only [Pi.smul_apply, smul_eq_mul, map_zero, add_zero, Polynomial.eval_mul,
              Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
            rw [example1Fun_eq_neg_sq_of_nonpos (by linarith [ht.2])]
            ring
        rw [hr]
        exact isWellDefinedPoly_C_mul_X_pow_add_C 2 0 2
    · by_cases hx : x ≤ 0
      · have hl : leftPoly ((-2 : ℝ) • example1Fun) x =
            Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C 0 :=
          leftPoly_eq_of_eqOn zero_lt_one fun t ht ↦ by
            simp only [Pi.smul_apply, smul_eq_mul, map_zero, add_zero, Polynomial.eval_mul,
              Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
            rw [example1Fun_eq_neg_sq_of_nonpos (le_trans ht.2 hx)]
            ring
        rw [hl]
        exact isWellDefinedPoly_C_mul_X_pow_add_C 2 0 2
      · have hl : leftPoly ((-2 : ℝ) • example1Fun) x =
            Polynomial.C (-2) * Polynomial.X ^ 2 + Polynomial.C 0 :=
          leftPoly_eq_of_eqOn (not_le.mp hx) fun t ht ↦ by
            simp only [Pi.smul_apply, smul_eq_mul, map_zero, add_zero, Polynomial.eval_mul,
              Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
            rw [example1Fun_eq_sq_of_nonneg (by linarith [ht.1])]
        rw [hl]
        exact isWellDefinedPoly_C_mul_X_pow_add_C (-2) 0 2

/-- Closed-form piecewise-polynomial expression for the tropical Casoratian of the
signed-quadratic curve. -/
theorem example63_casoratian_eq (x : ℝ) :
    tropCasoratian example63Curve x =
      if x ≤ -1 then -2 * x - 1
      else if x ≤ 0 then 2 * x ^ 2 + 2 * x + 1
      else 2 * x + 1 := by
  rw [example63Curve_def, tropCasoratian_pair]
  simp only [example63F0_def, example63F1_def]
  split_ifs <;> first
    | linarith
    | exact (max_eq_right (by nlinarith)).trans (by ring)

/-- The tropical Cartan characteristic function of the signed-quadratic curve is `r²`. -/
theorem example63_tropCartanChar {r : ℝ} (_hr : 0 ≤ r) :
    tropCartanChar example63Curve r = r ^ 2 := by
  have hmax : ∀ x : ℝ, curveMax example63Curve x = x ^ 2 := fun x ↦ by
    rw [example63Curve_def, curveMax_pair, example63F0_def, example63F1_def]
    split_ifs
    · exact max_eq_right (by nlinarith)
    · exact max_eq_left (by nlinarith)
  rw [tropCartanChar_def, hmax, hmax, hmax]
  ring

/-- The total componentwise root counting function of the signed-quadratic curve vanishes
identically. -/
theorem example63_sum_counting_components (r : ℝ) :
    ∑ i : Fin 2, ∑ j ∈ Finset.Icc 1 2, tropCounting (tropInv (example63Curve i)) j r = 0 := by
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j hj ↦ ?_
  have hjI : j ∈ Set.Icc 1 2 := Finset.mem_Icc.mp hj
  fin_cases i
  · change tropCounting (tropInv (example63Curve 0)) j r = 0
    have hinv : tropInv (example63Curve 0) = example63F1 := by
      ext x; simp [example63F1_eq_neg_example63F0]
    rw [hinv]
    exact tropCounting_eq_zero_of_entire example63F1_nowhereVanishing.isTropicalEntire hjI r
  · change tropCounting (tropInv (example63Curve 1)) j r = 0
    have hinv : tropInv (example63Curve 1) = example1Fun := by
      ext x; simp [example63F1_eq_neg_example63F0, example63F0_eq_example1Fun]
    rw [hinv]
    exact tropCounting_eq_zero_of_entire example1Fun_nowhereVanishing.isTropicalEntire hjI r

private lemma example63_casoratian_rightPoly (x : ℝ) :
    rightPoly (tropCasoratian example63Curve) x =
      if x < -1 then -2 * Polynomial.X - 1
      else if x < 0 then 2 * Polynomial.X ^ 2 + 2 * Polynomial.X + 1
      else 2 * Polynomial.X + 1 := by
  split_ifs with hx1 hx0
  · refine rightPoly_eq_of_eqOn (sub_pos.mpr hx1) fun t ht ↦ ?_
    rw [example63_casoratian_eq, ite_eq_left_iff.mpr (fun h ↦ absurd (by linarith [ht.2]) h)]
    simp
  · refine rightPoly_eq_of_eqOn (neg_pos.mpr hx0) fun t ht ↦ ?_
    by_cases ht1 : t = -1
    · subst ht1; rw [example63_casoratian_eq]; simp; norm_num
    · have hgt1 : -1 < t := lt_of_le_of_ne (le_trans (not_lt.mp hx1) ht.1) (Ne.symm ht1)
      rw [example63_casoratian_eq, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hgt1)),
        ite_eq_left_iff.mpr (fun h ↦ absurd (by linarith [ht.2]) h)]
      simp
  · refine rightPoly_eq_of_eqOn zero_lt_one fun t ht ↦ ?_
    have hge0 : 0 ≤ t := le_trans (not_lt.mp hx0) ht.1
    by_cases ht0 : t = 0
    · subst ht0; rw [example63_casoratian_eq]; simp
    · have hgt0 : 0 < t := lt_of_le_of_ne hge0 (Ne.symm ht0)
      rw [example63_casoratian_eq, ite_eq_right_iff.mpr (fun h ↦ by linarith),
        ite_eq_right_iff.mpr (fun h ↦ by linarith)]
      simp

private lemma example63_casoratian_leftPoly (x : ℝ) :
    leftPoly (tropCasoratian example63Curve) x =
      if x ≤ -1 then -2 * Polynomial.X - 1
      else if x ≤ 0 then 2 * Polynomial.X ^ 2 + 2 * Polynomial.X + 1
      else 2 * Polynomial.X + 1 := by
  split_ifs with hx1 hx0
  · refine leftPoly_eq_of_eqOn zero_lt_one fun t ht ↦ ?_
    rw [example63_casoratian_eq, ite_eq_left_iff.mpr (fun h ↦ absurd (le_trans ht.2 hx1) h)]
    simp
  · refine leftPoly_eq_of_eqOn (sub_pos.mpr (not_le.mp hx1)) fun t ht ↦ ?_
    by_cases ht1 : t = -1
    · subst ht1; rw [example63_casoratian_eq]; simp; norm_num
    · have hgt1 : -1 < t := lt_of_le_of_ne (by linarith [ht.1]) (Ne.symm ht1)
      rw [example63_casoratian_eq, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hgt1)),
        ite_eq_left_iff.mpr (fun h ↦ absurd (le_trans ht.2 hx0) h)]
      simp
  · refine leftPoly_eq_of_eqOn (not_le.mp hx0) fun t ht ↦ ?_
    by_cases ht0 : t = 0
    · subst ht0; rw [example63_casoratian_eq]; simp
    · have hgt0 : 0 < t := lt_of_le_of_ne (by linarith [ht.1]) (Ne.symm ht0)
      rw [example63_casoratian_eq, ite_eq_right_iff.mpr (fun h ↦ by linarith),
        ite_eq_right_iff.mpr (fun h ↦ by linarith)]
      simp

private lemma example63_casoratian_jump_one (x : ℝ) :
    tropJump (tropCasoratian example63Curve) 1 x = 0 := by
  rw [tropJump_def, example63_casoratian_rightPoly, example63_casoratian_leftPoly]
  rcases lt_trichotomy x (-1) with hx1 | rfl | hx1
  · simp [hx1, hx1.le, sgnRight_neg (by linarith : x < 0), sgnLeft_neg (by linarith : x < 0)]
  · simp [sgnRight_neg (by norm_num : (-1 : ℝ) < 0), sgnLeft_neg (by norm_num : (-1 : ℝ) < 0)]
    norm_num
  · rcases lt_trichotomy x 0 with hx0 | rfl | hx0
    · simp [not_lt.mpr hx1.le, not_le.mpr hx1, hx0, hx0.le, sgnRight_neg hx0, sgnLeft_neg hx0]
    · simp; norm_num
    · simp [not_lt.mpr hx1.le, not_le.mpr hx1, not_lt.mpr hx0.le, not_le.mpr hx0,
        sgnRight_pos hx0, sgnLeft_pos hx0]

private lemma example63_casoratian_jump_two (x : ℝ) :
    tropJump (tropCasoratian example63Curve) 2 x =
      if x = -1 then -2 else if x = 0 then 2 else 0 := by
  rw [tropJump_def, example63_casoratian_rightPoly, example63_casoratian_leftPoly]
  rcases lt_trichotomy x (-1) with hx1 | rfl | hx1
  · have hne1 : x ≠ -1 := hx1.ne
    have hne0 : x ≠ 0 := by linarith
    simp [hx1, hx1.le, hne1, hne0, sgnRight_neg (by linarith : x < 0),
      sgnLeft_neg (by linarith : x < 0)]
  · simp [sgnRight_neg (by norm_num : (-1 : ℝ) < 0), sgnLeft_neg (by norm_num : (-1 : ℝ) < 0),
      Function.iterate_succ_apply']
    norm_num
  · rcases lt_trichotomy x 0 with hx0 | rfl | hx0
    · have hne1 : x ≠ -1 := hx1.ne'
      have hne0 : x ≠ 0 := hx0.ne
      simp [not_lt.mpr hx1.le, not_le.mpr hx1, hx0, hx0.le, hne1, hne0,
        sgnRight_neg hx0, sgnLeft_neg hx0]
    · simp [Function.iterate_succ_apply']
      norm_num
    · have hne1 : x ≠ -1 := hx1.ne'
      have hne0 : x ≠ 0 := hx0.ne'
      simp [not_lt.mpr hx1.le, not_le.mpr hx1, not_lt.mpr hx0.le, not_le.mpr hx0,
        hne1, hne0, sgnRight_pos hx0, sgnLeft_pos hx0]

/-- For every `r > 0`, the total root counting function of the Casoratian of the
signed-quadratic curve equals `r²`. -/
theorem example63_sum_counting_casoratian {r : ℝ} (hr : 0 < r) :
    ∑ j ∈ Finset.Icc 1 2, tropCounting (tropInv (tropCasoratian example63Curve)) j r = r ^ 2 := by
  have hC_mer : IsTropicalMeromorphic 2 (tropCasoratian example63Curve) :=
    tropCasoratian_meromorphic fun i ↦ example63_reduced.isTropHolomorphicCurve.meromorphic i
  have hinv_mer : IsTropicalMeromorphic 2 (tropInv (tropCasoratian example63Curve)) :=
    hC_mer.tropInv
  have h1 : tropCounting (tropInv (tropCasoratian example63Curve)) 1 r = 0 := by
    rw [tropCounting_eq_sum hinv_mer ⟨le_rfl, by omega⟩ r (S := ∅)]
    · simp
    · intro x _ hneg
      rw [tropInv_def, tropJump_neg, example63_casoratian_jump_one, neg_zero] at hneg
      exact absurd hneg (lt_irrefl 0)
  have h2 : tropCounting (tropInv (tropCasoratian example63Curve)) 2 r = r ^ 2 := by
    rw [tropCounting_eq_sum hinv_mer ⟨by omega, le_rfl⟩ r (S := {(0 : ℝ)})]
    · have hfilt : ({(0 : ℝ)} : Finset ℝ).filter (fun x ↦ -r < x ∧ x < r) = {0} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
        rintro rfl
        exact ⟨by linarith, hr⟩
      rw [hfilt, Finset.sum_singleton, tropInv_def, tropJump_neg, example63_casoratian_jump_two]
      simp [abs_zero]
    · intro x _ hneg
      rw [tropInv_def, tropJump_neg, example63_casoratian_jump_two] at hneg
      by_cases hx0 : x = 0
      · simp [hx0]
      · by_cases hx1 : x = -1
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx1 h)] at hneg
          norm_num at hneg
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx1),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hx0)] at hneg
          norm_num at hneg
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  rw [hIcc, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), h1, h2, zero_add]

/-- The simplified Casoratian counting relation with error `o(T_f(r) / r^σ)` outside a set of
finite logarithmic measure fails for the signed-quadratic `2`-nd tropical holomorphic curve. -/
theorem example63_simplified_rhs_fails {σ : ℝ} (hσ : 0 < σ) (E : Set ℝ)
    (hE : MeasureTheory.HasFiniteLogMeasure E) :
    ¬ ((fun r ↦
        (∑ i : Fin 2, ∑ j ∈ Finset.Icc 1 2, tropCounting (tropInv (example63Curve i)) j r) -
          ∑ j ∈ Finset.Icc 1 2, tropCounting (tropInv (tropCasoratian example63Curve)) j r)
      =o[Filter.atTop ⊓ Filter.principal Eᶜ]
      (fun r ↦ tropCartanChar example63Curve r / r ^ σ)) := by
  intro ho
  have hbound := (ho.bound (by norm_num : (0 : ℝ) < 1 / 2))
  rw [Filter.eventually_inf_principal] at hbound
  have hev : ∀ᶠ r : ℝ in Filter.atTop, 1 ≤ r ∧
      (r ∈ Eᶜ →
        ‖(∑ i : Fin 2, ∑ j ∈ Finset.Icc 1 2, tropCounting (tropInv (example63Curve i)) j r) -
          ∑ j ∈ Finset.Icc 1 2, tropCounting (tropInv (tropCasoratian example63Curve)) j r‖ ≤
        (1 / 2) * ‖tropCartanChar example63Curve r / r ^ σ‖) :=
    (Filter.eventually_ge_atTop (1 : ℝ)).and hbound
  obtain ⟨r, hrE, hr1, hineq⟩ := (hE.frequently_notMem.and_eventually hev).exists
  have hspec := hineq hrE
  have hrpos : 0 < r := by linarith
  rw [example63_sum_counting_components r, example63_sum_counting_casoratian hrpos,
    example63_tropCartanChar hrpos.le, zero_sub, norm_neg, Real.norm_of_nonneg (sq_nonneg r),
    Real.norm_of_nonneg (div_nonneg (sq_nonneg r) (Real.rpow_nonneg hrpos.le σ))] at hspec
  have hrpow_ge : 1 ≤ r ^ σ := Real.one_le_rpow hr1 hσ.le
  have hdiv_le : r ^ 2 / r ^ σ ≤ r ^ 2 := div_le_self (sq_nonneg r) hrpow_ge
  have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hrpos
  linarith

/-! ### 2. Hyper-Order Sharpness Example for `n = 1` -/

/-- The `1`-st tropical holomorphic curve `[0 : e_α]` parameterized by `α > 1`. -/
def sharpness64Curve (α : ℝ) : Fin 2 → ℝ → ℝ :=
  ![fun _ ↦ 0, tropHyperExp α]

theorem sharpness64Curve_def (α : ℝ) :
    sharpness64Curve α = ![fun _ ↦ 0, tropHyperExp α] := by
  rfl

@[simp] theorem sharpness64Curve_zero (α : ℝ) :
    sharpness64Curve α 0 = fun _ ↦ 0 := by
  rfl

@[simp] theorem sharpness64Curve_one (α : ℝ) :
    sharpness64Curve α 1 = tropHyperExp α := by
  rfl

private lemma tropHyperExp_eq_tropHyperExpN_one {α : ℝ} (hα : 1 < α) :
    tropHyperExp α = tropHyperExpN 1 α :=
  funext fun x ↦ (tropHyperExpN_one_eq hα x).symm

private lemma tropHyperExp_entire_one {α : ℝ} (hα : 1 < α) :
    IsTropicalEntire 1 (tropHyperExp α) := by
  rw [tropHyperExp_eq_tropHyperExpN_one hα]
  exact tropHyperExpN_isTropicalEntire 1 hα

private lemma tropHyperExp_nonneg {α : ℝ} (hα : 1 < α) (x : ℝ) :
    0 ≤ tropHyperExp α x := by
  rw [← tropHyperExpN_one_eq hα x]
  exact tropHyperExpN_nonneg 1 hα x

/-- For `α > 1`, `[0 : e_α]` is a reduced representation of a `1`-st tropical holomorphic curve. -/
theorem sharpness64_reduced {α : ℝ} (hα : 1 < α) :
    IsReducedRep 1 1 (sharpness64Curve α) := by
  refine ⟨fun i ↦ ?_, fun x j _ ↦ ⟨0, ?_⟩⟩
  · fin_cases i
    · change IsTropicalEntire 1 (sharpness64Curve α 0)
      rw [sharpness64Curve_zero]
      exact isTropicalEntire_const 1 0
    · change IsTropicalEntire 1 (sharpness64Curve α 1)
      rw [sharpness64Curve_one]
      exact tropHyperExp_entire_one hα
  · rw [sharpness64Curve_zero]
    have hr : rightPoly (fun _ ↦ (0 : ℝ)) x = 0 :=
      rightPoly_eq_of_eqOn zero_lt_one fun _ _ ↦ by simp
    have hl : leftPoly (fun _ ↦ (0 : ℝ)) x = 0 :=
      leftPoly_eq_of_eqOn zero_lt_one fun _ _ ↦ by simp
    simp [tropJump_def, hr, hl]

/-- Exact formula for the tropical Cartan characteristic function of `[0 : e_α]`. -/
theorem sharpness64_tropCartanChar {α : ℝ} (hα : 1 < α) (r : ℝ) :
    tropCartanChar (sharpness64Curve α) r = tropChar 1 (tropHyperExp α) r - tropHyperExp α 0 := by
  have hmax : ∀ x : ℝ, curveMax (sharpness64Curve α) x = tropHyperExp α x := fun x ↦ by
    rw [sharpness64Curve_def, curveMax_pair]
    exact max_eq_right (tropHyperExp_nonneg hα x)
  rw [tropCartanChar_def, hmax, hmax, hmax,
    tropChar_eq_tropProximity_of_entire (tropHyperExp_entire_one hα) r, tropProximity_def,
    max_eq_left (tropHyperExp_nonneg hα r), max_eq_left (tropHyperExp_nonneg hα (-r))]

/-- The tropical Cartan characteristic function of `[0 : e_α]` has hyper-order `1`. -/
theorem sharpness64_hyperOrder {α : ℝ} (hα : 1 < α) :
    MeasureTheory.logHyperOrder (tropCartanChar (sharpness64Curve α)) = 1 := by
  have hord : MeasureTheory.logHyperOrder (tropChar 1 (tropHyperExp α)) = 1 := by
    rw [tropHyperExp_eq_tropHyperExpN_one hα, ← tropHyperOrder_def]
    exact tropHyperExpN_hyperOrder le_rfl hα
  refine le_antisymm ?_ ?_
  · rw [← hord]
    refine MeasureTheory.logHyperOrder_le_of_eventually_le 1 0 ?_
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with r hr
    refine ⟨tropCartanChar_nonneg (sharpness64_reduced hα).isTropHolomorphicCurve hr, ?_⟩
    rw [sharpness64_tropCartanChar hα r, one_mul, add_zero]
    linarith [tropHyperExp_nonneg hα 0]
  · rw [← hord]
    refine MeasureTheory.logHyperOrder_le_of_eventually_le 1 (tropHyperExp α 0) ?_
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with r _
    refine ⟨tropChar_nonneg (tropHyperExp_entire_one hα).isTropicalMeromorphic r, ?_⟩
    rw [sharpness64_tropCartanChar hα r]
    ring_nf
    exact le_rfl

/-- The tropical Casoratian of `[0 : e_α]` equals `α · e_α`. -/
theorem sharpness64_casoratian {α : ℝ} (hα : 1 < α) (x : ℝ) :
    tropCasoratian (sharpness64Curve α) x = α * tropHyperExp α x := by
  have hαabs : 1 < |α| := by rwa [abs_of_pos (by linarith)]
  rw [sharpness64Curve_def, tropCasoratian_pair, zero_add, add_zero,
    tropHyperExp_shift_one hαabs x]
  exact max_eq_left (by nlinarith [tropHyperExp_nonneg hα x])

/-- For `r > 0`, the sum of componentwise root counting functions of `[0 : e_α]` equals
`T(r, e_α) - e_α(0)`. -/
theorem sharpness64_sum_counting {α : ℝ} (hα : 1 < α) {r : ℝ} (hr : 0 < r) :
    ∑ i : Fin 2, tropCounting (tropInv (sharpness64Curve α i)) 1 r =
      tropChar 1 (tropHyperExp α) r - tropHyperExp α 0 := by
  rw [Fin.sum_univ_two, sharpness64Curve_zero, sharpness64Curve_one]
  have h0 : tropCounting (tropInv (fun _ ↦ (0 : ℝ))) 1 r = 0 := by
    have hinv : tropInv (fun _ ↦ (0 : ℝ)) = fun _ ↦ 0 := by ext x; simp
    rw [hinv]
    exact tropCounting_eq_zero_of_entire (isTropicalEntire_const 1 0) ⟨le_rfl, le_rfl⟩ r
  have h1 : tropCounting (tropInv (tropHyperExp α)) 1 r =
      tropChar 1 (tropHyperExp α) r - tropHyperExp α 0 := by
    have hsum := sum_tropCounting_tropInv_of_entire (tropHyperExp_entire_one hα) hr
    simp only [Finset.Icc_self, Finset.sum_singleton] at hsum
    rw [hsum, tropChar_eq_tropProximity_of_entire (tropHyperExp_entire_one hα) r,
      tropProximity_def, max_eq_left (tropHyperExp_nonneg hα r),
      max_eq_left (tropHyperExp_nonneg hα (-r))]
  rw [h0, zero_add, h1]

/-- For `r > 0`, the Casoratian root counting function of `[0 : e_α]` equals
`α * (T(r, e_α) - e_α(0))`. -/
theorem sharpness64_casoratian_counting {α : ℝ} (hα : 1 < α) {r : ℝ} (hr : 0 < r) :
    tropCounting (tropInv (tropCasoratian (sharpness64Curve α))) 1 r =
      α * (tropChar 1 (tropHyperExp α) r - tropHyperExp α 0) := by
  have hC_ent : IsTropicalEntire 1 (tropCasoratian (sharpness64Curve α)) :=
    tropCasoratian_entire_one (sharpness64_reduced hα).isTropHolomorphicCurve
  have hsum := sum_tropCounting_tropInv_of_entire hC_ent hr
  simp only [Finset.Icc_self, Finset.sum_singleton] at hsum
  rw [hsum, sharpness64_casoratian hα r, sharpness64_casoratian hα (-r),
    sharpness64_casoratian hα 0,
    tropChar_eq_tropProximity_of_entire (tropHyperExp_entire_one hα) r,
    tropProximity_def, max_eq_left (tropHyperExp_nonneg hα r),
    max_eq_left (tropHyperExp_nonneg hα (-r))]
  ring

private lemma sharpness64_tropCartanChar_eventually_pos {α : ℝ} (hα : 1 < α) :
    ∀ᶠ r : ℝ in Filter.atTop, 0 < tropCartanChar (sharpness64Curve α) r := by
  have h0pos : 0 < tropHyperExp α 0 := by
    rw [tropHyperExp_def]
    simp only [Int.floor_zero, zpow_zero, Int.cast_zero, sub_zero, zero_add, one_mul]
    exact one_div_pos.mpr (sub_pos.mpr hα)
  obtain ⟨k, hk⟩ := (tendsto_pow_atTop_atTop_of_one_lt hα).eventually_gt_atTop 2 |>.exists
  filter_upwards [Filter.eventually_ge_atTop (k : ℝ)] with r hr
  have hk_val : tropHyperExp α (k : ℝ) = α ^ k * tropHyperExp α 0 := by
    rw [tropHyperExp_def, tropHyperExp_def]
    simp [Int.floor_natCast]
  have hmono : tropHyperExp α (k : ℝ) ≤ tropHyperExp α r := by
    rw [← tropHyperExpN_one_eq hα (k : ℝ), ← tropHyperExpN_one_eq hα r]
    exact tropHyperExpN_monotone 1 hα hr
  rw [sharpness64_tropCartanChar hα r,
    tropChar_eq_tropProximity_of_entire (tropHyperExp_entire_one hα) r,
    tropProximity_def, max_eq_left (tropHyperExp_nonneg hα r),
    max_eq_left (tropHyperExp_nonneg hα (-r))]
  have hgt : 2 * tropHyperExp α 0 < tropHyperExp α r :=
    lt_of_lt_of_le (by rw [hk_val]; exact mul_lt_mul_of_pos_right hk h0pos) hmono
  linarith [tropHyperExp_nonneg hα (-r)]

/-- For `α > 1`, `[0 : e_α]` has hyper-order `1` and violates the `n = 1` tropical Casoratian
counting relation outside every exceptional set of finite logarithmic measure. -/
theorem sharpness64_cor63_fails {α : ℝ} (hα : 1 < α) {σ : ℝ} (hσ : 0 < σ) (E : Set ℝ)
    (hE : MeasureTheory.HasFiniteLogMeasure E) :
    ¬ ((fun r ↦
        (∑ i : Fin 2, tropCounting (tropInv (sharpness64Curve α i)) 1 r) -
          tropCounting (tropInv (tropCasoratian (sharpness64Curve α))) 1 r)
      =o[Filter.atTop ⊓ Filter.principal Eᶜ]
      (fun r ↦ tropCartanChar (sharpness64Curve α) r / r ^ σ)) := by
  intro ho
  have hε : 0 < (α - 1) / 2 := by linarith
  have hbound := ho.bound hε
  rw [Filter.eventually_inf_principal] at hbound
  have hev : ∀ᶠ r : ℝ in Filter.atTop,
      (1 ≤ r ∧ 0 < tropCartanChar (sharpness64Curve α) r) ∧
      (r ∈ Eᶜ →
        ‖(∑ i : Fin 2, tropCounting (tropInv (sharpness64Curve α i)) 1 r) -
          tropCounting (tropInv (tropCasoratian (sharpness64Curve α))) 1 r‖ ≤
        ((α - 1) / 2) * ‖tropCartanChar (sharpness64Curve α) r / r ^ σ‖) :=
    ((Filter.eventually_ge_atTop (1 : ℝ)).and
      (sharpness64_tropCartanChar_eventually_pos hα)).and hbound
  obtain ⟨r, hrE, ⟨hr1, hTpos⟩, hineq⟩ := (hE.frequently_notMem.and_eventually hev).exists
  have hspec := hineq hrE
  have hrpos : 0 < r := by linarith
  rw [sharpness64_sum_counting hα hrpos, sharpness64_casoratian_counting hα hrpos,
    ← sharpness64_tropCartanChar hα r] at hspec
  have hlhs : tropCartanChar (sharpness64Curve α) r -
      α * tropCartanChar (sharpness64Curve α) r =
      -((α - 1) * tropCartanChar (sharpness64Curve α) r) := by ring
  rw [hlhs, norm_neg, Real.norm_of_nonneg (mul_nonneg (by linarith) hTpos.le),
    Real.norm_of_nonneg (div_nonneg hTpos.le (Real.rpow_nonneg hrpos.le σ))] at hspec
  have hdiv_le : tropCartanChar (sharpness64Curve α) r / r ^ σ ≤
      tropCartanChar (sharpness64Curve α) r :=
    div_le_self hTpos.le (Real.one_le_rpow hr1 hσ.le)
  have hmul_pos : 0 < (α - 1) * tropCartanChar (sharpness64Curve α) r :=
    mul_pos (sub_pos.mpr hα) hTpos
  nlinarith

end Papers.arxiv_2602_03500
