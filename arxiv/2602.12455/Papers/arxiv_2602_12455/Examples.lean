module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. H. Alizadeh, F. Lara, "Existence Results
   and KKT Optimality Conditions for Generalized Quasiconvex Functions", arXiv:2602.12455,
   https://arxiv.org/abs/2602.12455. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2602_12455/README.md.
-/

public import Papers.arxiv_2602_12455.Existence
public import Papers.arxiv_2602_12455.Properties

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Worked Examples and Erratum Counterexamples

Formalization of all examples, remarks, and erratum counterexamples from Sections 2, 3, and 4 of
Alizadeh–Lara (`arXiv:2602.12455`):

## Main declarations

* `Papers.arxiv_2602_12455.quasiconvexOn_min_abs_one`, `not_convexOn_min_abs_one`: Section 2
  quasiconvex nonconvex function `f x = min |x| 1` (`AL-2026.tex:142`).
* `Papers.arxiv_2602_12455.sqrtAbsReal`, `not_exists_isRealEConvexOn_sqrtAbsReal`,
  `not_exists_isEConvex_sqrtAbsReal`, `negSqReal`, `isRealEConvexOn_negSqReal`,
  `isRealEQuasiconvexOn_negSqReal`: Example 3 (`\label{ex.3}`, `AL-2026.tex:278-313`).
* `Papers.arxiv_2602_12455.remark4Fun`, `not_exists_isRealEQuasiconvexOn_remark4Fun`,
  `not_exists_isEQuasiconvex_remark4Fun`: Remark 4 (`AL-2026.tex:317-344`).
* `Papers.arxiv_2602_12455.thm5_converse_counterexample_proper_subset`,
  `thm5_converse_counterexample_nonconvex_omega`: counterexamples to the un-repaired converse of
  Theorem 5 (`AL-2026.tex:350-357`).
* `Papers.arxiv_2602_12455.sinSqrtAbsReal`, `not_exists_isEQuasiconvex_sinSqrtAbsReal`,
  `not_exists_isRealEQuasiconvexOn_sinSqrtAbsReal`: Example 9 (`AL-2026.tex:437-439`).
* `Papers.arxiv_2602_12455.example11Fun`, `isRealEConvexOn_example11Fun`,
  `realArgminOn_example11Fun_eq`, `isStrictLocalMinOn_example11Fun_zero`,
  `quasiconvexOn_isStrictGlobalMinOn_of_isStrictLocalMinOn`: Example 11 (`AL-2026.tex:478-497`).
* `Papers.arxiv_2602_12455.example13Fun`, `realArgminOn_example13Fun_eq`,
  `not_convex_realArgminOn_example13Fun`, `not_isCoercive_example13Fun`,
  `isRealEQuasiconvexOn_example13Fun`, `not_isRealEConvexOn_example13Fun`,
  `exists_and_isCompact_argmin_example13Fun`: Example 13 (`\label{exam:exist}`,
  `AL-2026.tex:588-632`).
* `Papers.arxiv_2602_12455.prop14_counterexample_domain_subset`: counterexample to the
  `Ω ⊆ dom f` hypothesis of Proposition 14 (`AL-2026.tex:652-679`).

## Source correspondence

Read against `AL-2026.tex`:
* Section 2 (`AL-2026.tex:142`): `quasiconvexOn_min_abs_one`, `not_convexOn_min_abs_one`.
* Example 3 (`\label{ex.3}`, `AL-2026.tex:278-313`): `sqrtAbsReal`, `negSqReal`.
* Remark 4 (`AL-2026.tex:317-344`): `remark4Fun`.
* Theorem 5 (`\label{Th 3.6. Huang}`, `AL-2026.tex:350-357`):
  `thm5_converse_counterexample_proper_subset`, `thm5_converse_counterexample_nonconvex_omega`.
* Example 9 (`AL-2026.tex:437-439`): `sinSqrtAbsReal`.
* Example 11 (`AL-2026.tex:478-497`): `example11Fun`.
* Example 13 (`\label{exam:exist}`, `AL-2026.tex:588-632`): `example13Inner`, `example13Fun`.
* Proposition 14 (`\label{suff:constraint}`, `AL-2026.tex:652-679`):
  `prop14_counterexample_domain_subset`.

## Formalization Notes

* Theorem 5 converse (`AL-2026.tex:356`): `thm5_converse_counterexample_proper_subset` and
  `thm5_converse_counterexample_nonconvex_omega` show that `\eqref{eq(conv=mon)}` on a general
  open subset `Ω ⊂ dom f` does not imply $2e$-quasiconvexity on `dom f` or on `co(Ω)`.
* Example 11 (`AL-2026.tex:496`): `realArgminOn_example11Fun_eq` proves `argmin f = {2}`
  (with `f 2 = -2 < 0 = f 0`), whereas the paper states `argmin f = {0, 2}`.
* Example 13 (`AL-2026.tex:602`): `not_isRealEConvexOn_example13Fun` proves `f` is not
  `2|x - y|`-convex (though `isRealEQuasiconvexOn_example13Fun` confirms it is
  `2|x - y|`-quasiconvex, which is all Theorem 12 requires).
* Proposition 14 (`AL-2026.tex:653`): `prop14_counterexample_domain_subset` constructs
  `f(x) = min x 0` and `Ω = [0, ∞)` satisfying all stated hypotheses with `Ω ⊂ dom f` while
  `argmin_Ω f = [0, ∞)` is unbounded.
-/

public section

namespace Papers.arxiv_2602_12455

open Filter Set Topology

private theorem abs_abs_sub_abs_le (a b : ℝ) : |(|a| - |b|)| ≤ |a - b| :=
  abs_sub_le_iff.2 ⟨abs_sub_abs_le_abs_sub a b, by
    simpa [abs_sub_comm] using abs_sub_abs_le_abs_sub b a⟩

/-! ### Section 2 Inline Example: `f(x) = min |x| 1` -/

section Section2Example

/-- `f(x) = min |x| 1` is quasiconvex on `ℝ` (`AL-2026.tex:142`). -/
theorem quasiconvexOn_min_abs_one :
    QuasiconvexOn ℝ Set.univ (fun x : ℝ ↦ min |x| 1) := by
  refine quasiconvexOn_iff_le_max.2 ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have habs_comb : |a • x + b • y| ≤ max |x| |y| := by
    calc
      |a • x + b • y| = |a * x + b * y| := by simp [smul_eq_mul]
      _ ≤ |a * x| + |b * y| := abs_add_le _ _
      _ = a * |x| + b * |y| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * max |x| |y| + b * max |x| |y| := by
          gcongr
          · exact le_max_left _ _
          · exact le_max_right _ _
      _ = (a + b) * max |x| |y| := by ring
      _ = max |x| |y| := by rw [hab, one_mul]
  have hmin_mono : min |a • x + b • y| 1 ≤ min (max |x| |y|) 1 :=
    min_le_min_right 1 habs_comb
  rcases le_total |x| |y| with hxy | hyx
  · rw [max_eq_right hxy] at hmin_mono
    exact hmin_mono.trans (le_max_right _ _)
  · rw [max_eq_left hyx] at hmin_mono
    exact hmin_mono.trans (le_max_left _ _)

/-- `f(x) = min |x| 1` is not convex on `ℝ` (`AL-2026.tex:142`). -/
theorem not_convexOn_min_abs_one :
    ¬ ConvexOn ℝ Set.univ (fun x : ℝ ↦ min |x| 1) := by
  intro hconv
  have hmid := hconv.2 (mem_univ (0 : ℝ)) (mem_univ (2 : ℝ))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  norm_num [smul_eq_mul] at hmid

end Section2Example

/-! ### Example 3 -/

section Example3

/-- The function `f(x) = √|x|` from Example 3(i) (`AL-2026.tex:281-282`). -/
noncomputable def sqrtAbsReal (x : ℝ) : ℝ :=
  Real.sqrt |x|

/-- Definitional unfolding of `sqrtAbsReal`. -/
theorem sqrtAbsReal_def (x : ℝ) : sqrtAbsReal x = Real.sqrt |x| := (rfl)

@[simp, grind =] theorem sqrtAbsReal_apply (x : ℝ) : sqrtAbsReal x = Real.sqrt |x| := (rfl)

/-- `sqrtAbsReal` is quasiconvex on `ℝ` (`AL-2026.tex:282`). -/
theorem quasiconvexOn_sqrtAbsReal : QuasiconvexOn ℝ Set.univ sqrtAbsReal := by
  refine quasiconvexOn_iff_le_max.2 ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have habs_comb : |a • x + b • y| ≤ max |x| |y| := by
    calc
      |a • x + b • y| = |a * x + b * y| := by simp [smul_eq_mul]
      _ ≤ |a * x| + |b * y| := abs_add_le _ _
      _ = a * |x| + b * |y| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * max |x| |y| + b * max |x| |y| := by
          gcongr
          · exact le_max_left _ _
          · exact le_max_right _ _
      _ = (a + b) * max |x| |y| := by ring
      _ = max |x| |y| := by rw [hab, one_mul]
  have hsqrt := Real.sqrt_le_sqrt habs_comb
  rcases le_total |x| |y| with hxy | hyx
  · rw [max_eq_right hxy] at hsqrt
    exact hsqrt.trans (le_max_right _ _)
  · rw [max_eq_left hyx] at hsqrt
    exact hsqrt.trans (le_max_left _ _)

/-- Consequently, `sqrtAbsReal` is $e$-quasiconvex for every real error bifunction `e`
(`AL-2026.tex:282`). -/
theorem isRealEQuasiconvexOn_sqrtAbsReal {e : ℝ → ℝ → ℝ} (he : IsRealErrorBifunction e) :
    IsRealEQuasiconvexOn e Set.univ sqrtAbsReal := by
  refine isRealEQuasiconvexOn_iff.2 ⟨convex_univ, he, fun x _ y _ t ht0 ht1 ↦ ?_⟩
  have hq := (quasiconvexOn_iff_le_max.1 quasiconvexOn_sqrtAbsReal).2 (mem_univ x) (mem_univ y)
    ht0.le (sub_nonneg.2 ht1.le) (add_sub_cancel t 1)
  have herr : 0 ≤ t * (1 - t) * e x y :=
    mul_nonneg (mul_nonneg ht0.le (sub_nonneg.2 ht1.le)) (he.nonneg x y)
  linarith

private theorem sqrtAbsReal_no_finite_bound (c : ℝ)
    (hstep : ∀ t : ℝ, 0 < t → t < 1 →
      sqrtAbsReal (t • (1 : ℝ) + (1 - t) • (0 : ℝ)) ≤
        t * sqrtAbsReal 1 + (1 - t) * sqrtAbsReal 0 + t * (1 - t) * c) :
    False := by
  obtain ⟨n, hn⟩ := exists_nat_gt (|c|)
  set m : ℝ := (n : ℝ) + 2
  have hm_pos : 0 < m := by positivity
  have hm_gt_one : 1 < m := by dsimp [m]; linarith [show (0 : ℝ) ≤ (n : ℝ) by positivity]
  set t : ℝ := (1 / m) ^ 2
  have ht0 : 0 < t := by positivity
  have ht1 : t < 1 := by
    have h1m : 1 / m < 1 := (div_lt_one hm_pos).2 hm_gt_one
    nlinarith [show 0 < 1 / m by positivity]
  have hconv := hstep t ht0 ht1
  have hleft : sqrtAbsReal (t • (1 : ℝ) + (1 - t) • (0 : ℝ)) = 1 / m := by
    simp only [sqrtAbsReal_apply, smul_eq_mul, mul_one, mul_zero, add_zero, t,
      abs_of_pos (sq_pos_of_pos (one_div_pos.2 hm_pos)), Real.sqrt_sq (one_div_pos.2 hm_pos).le]
  have h1 : sqrtAbsReal 1 = 1 := by simp [sqrtAbsReal_apply]
  have h0 : sqrtAbsReal 0 = 0 := by simp [sqrtAbsReal_apply]
  rw [hleft, h1, h0] at hconv
  have herr_le : t * (1 - t) * c ≤ (1 / m) ^ 2 * |c| := by
    have hprod : t * (1 - t) ≤ t * 1 := mul_le_mul_of_nonneg_left (by linarith) ht0.le
    calc
      t * (1 - t) * c ≤ t * (1 - t) * |c| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (mul_nonneg ht0.le (sub_nonneg.2 ht1.le))
      _ ≤ (t * 1) * |c| := mul_le_mul_of_nonneg_right hprod (abs_nonneg _)
      _ = (1 / m) ^ 2 * |c| := by simp [t]
  have hbound : 1 / m ≤ (1 / m) ^ 2 * (1 + |c|) := by
    have : t * 1 + (1 - t) * 0 = (1 / m) ^ 2 := by simp [t]
    nlinarith
  have hmul := mul_le_mul_of_nonneg_left hbound (sq_nonneg m)
  have hlhs : m ^ 2 * (1 / m) = m := by field_simp [hm_pos.ne']
  have hrhs : m ^ 2 * ((1 / m) ^ 2 * (1 + |c|)) = 1 + |c| := by field_simp [hm_pos.ne']
  rw [hlhs, hrhs] at hmul
  dsimp [m] at hmul
  linarith

/-- Example 3(i) (`AL-2026.tex:282-291`): there is no real error bifunction `e` for which
`sqrtAbsReal` is $e$-convex on `ℝ`. -/
theorem not_exists_isRealEConvexOn_sqrtAbsReal :
    ¬ ∃ e : ℝ → ℝ → ℝ, IsRealEConvexOn e Set.univ sqrtAbsReal := by
  rintro ⟨e, he⟩
  exact sqrtAbsReal_no_finite_bound (e 1 0) fun t ht0 ht1 ↦
    he.ineq (mem_univ (1 : ℝ)) (mem_univ (0 : ℝ)) ht0 ht1

/-- Extended-real formulation of Example 3(i): `(sqrtAbsReal · : EReal)` is not $e$-convex for
any extended-real error bifunction `e`. -/
theorem not_exists_isEConvex_sqrtAbsReal :
    ¬ ∃ e : ℝ → ℝ → EReal, IsEConvex e (fun x : ℝ ↦ (sqrtAbsReal x : EReal)) := by
  rintro ⟨e, he⟩
  have he_top : e 1 0 ≠ ⊤ := he.dom_ne_top (EReal.coe_ne_top _) (EReal.coe_ne_top _)
  have he_bot : e 1 0 ≠ ⊥ := he.isErrorBifunction.ne_bot 1 0
  set c : ℝ := (e 1 0).toReal
  have hc : e 1 0 = (c : EReal) := (EReal.coe_toReal he_top he_bot).symm
  refine sqrtAbsReal_no_finite_bound c fun t ht0 ht1 ↦ ?_
  have hconv := he.ineq (x := 1) (y := 0) ht0 ht1
  rwa [hc, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add,
    ← EReal.coe_add, EReal.coe_le_coe_iff] at hconv

/-- The function `f(x) = -x^2` from Example 3(ii) (`AL-2026.tex:294`). -/
def negSqReal (x : ℝ) : ℝ :=
  -x ^ 2

/-- Definitional unfolding of `negSqReal`. -/
theorem negSqReal_def (x : ℝ) : negSqReal x = -x ^ 2 := (rfl)

@[simp, grind =] theorem negSqReal_apply (x : ℝ) : negSqReal x = -x ^ 2 := (rfl)

/-- `negSqReal` is not quasiconvex on `ℝ` (`AL-2026.tex:295`). -/
theorem not_quasiconvexOn_negSqReal : ¬ QuasiconvexOn ℝ Set.univ negSqReal := by
  intro hq
  have hmid := (quasiconvexOn_iff_le_max.1 hq).2 (mem_univ (-1 : ℝ)) (mem_univ (1 : ℝ))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  norm_num [negSqReal_apply, smul_eq_mul] at hmid

/-- Example 3(ii) (`AL-2026.tex:297-311`): `f(x) = -x^2` is $e$-convex on `ℝ` with
`e(x, y) = (x - y)^2`. -/
theorem isRealEConvexOn_negSqReal :
    IsRealEConvexOn (fun x y : ℝ ↦ (x - y) ^ 2) Set.univ negSqReal := by
  refine isRealEConvexOn_iff.2 ⟨convex_univ,
    isRealErrorBifunction_iff.2 ⟨fun _ _ ↦ sq_nonneg _, fun x y ↦ by ring⟩,
    fun x _ y _ t _ _ ↦ ?_⟩
  simp only [negSqReal_apply, smul_eq_mul]
  have hid : -(t * x + (1 - t) * y) ^ 2 =
      t * (-x ^ 2) + (1 - t) * (-y ^ 2) + t * (1 - t) * (x - y) ^ 2 := by ring
  linarith

/-- Consequently, `f(x) = -x^2` is $e$-quasiconvex on `ℝ` with `e(x, y) = (x - y)^2`
(`AL-2026.tex:295-296`). -/
theorem isRealEQuasiconvexOn_negSqReal :
    IsRealEQuasiconvexOn (fun x y : ℝ ↦ (x - y) ^ 2) Set.univ negSqReal :=
  isRealEConvexOn_negSqReal.isRealEQuasiconvexOn

end Example3

/-! ### Remark 4 (`AL-2026.tex:317-344`) -/

section Remark4

/-- Piecewise function from Remark 4 (`AL-2026.tex:320-326`): `1` outside `(-3, 1)`, `|x + 2|` on
`(-3, -1)`, and `√|x|` on `[-1, 1]`. -/
noncomputable def remark4Fun (x : ℝ) : ℝ :=
  if x ≤ -3 ∨ 1 ≤ x then 1 else if x < -1 then |x + 2| else Real.sqrt |x|

private theorem remark4Fun_no_finite_bound (c : ℝ)
    (hstep : ∀ t : ℝ, 0 < t → t < 1 →
      remark4Fun (t • (-2 : ℝ) + (1 - t) • (0 : ℝ)) ≤
        max (remark4Fun (-2)) (remark4Fun 0) + t * (1 - t) * c) :
    False := by
  obtain ⟨n, hn⟩ := exists_nat_gt (|c|)
  set m : ℝ := (n : ℝ) + 2
  have hm_pos : 0 < m := by positivity
  have hm_gt_two : 2 < m := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := (abs_nonneg c).trans_lt hn
    dsimp [m]; linarith
  have hm_sq_gt4 : 4 < m ^ 2 := by nlinarith
  set t : ℝ := 1 / m ^ 2
  have ht0 : 0 < t := by positivity
  have ht1 : t < 1 := (div_lt_one (sq_pos_of_pos hm_pos)).2 (by linarith)
  have hq := hstep t ht0 ht1
  have hf_neg2 : remark4Fun (-2) = 0 := by
    unfold remark4Fun
    split_ifs <;> norm_num at *
  have hf_zero : remark4Fun 0 = 0 := by
    unfold remark4Fun
    split_ifs <;> norm_num at *
  have hcomb : t • (-2 : ℝ) + (1 - t) • (0 : ℝ) = -2 * t := by
    simp [smul_eq_mul]; ring
  have h2t_le : 2 * t ≤ 1 := by
    have : 2 / m ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hm_pos)).2 (by linarith)
    have hrew : 2 * t = 2 / m ^ 2 := by dsimp [t]; ring
    linarith
  have hf_comb : remark4Fun (-2 * t) = Real.sqrt 2 / m := by
    unfold remark4Fun
    rw [ite_eq_right_iff.2 (by rintro (h | h) <;> linarith),
      ite_eq_right_iff.2 (by intro h; linarith)]
    have habs : |-2 * t| = 2 * (1 / m) ^ 2 := by
      rw [abs_of_nonpos (by linarith)]
      dsimp [t]; ring_nf
    rw [habs, Real.sqrt_mul (by norm_num), Real.sqrt_sq (one_div_pos.2 hm_pos).le]
    ring
  rw [hcomb, hf_comb, hf_neg2, hf_zero, max_self, zero_add] at hq
  have herr_le : t * (1 - t) * c ≤ (1 / m ^ 2) * |c| := by
    have hprod : t * (1 - t) ≤ t * 1 := mul_le_mul_of_nonneg_left (by linarith) ht0.le
    calc
      t * (1 - t) * c ≤ t * (1 - t) * |c| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (mul_nonneg ht0.le (sub_nonneg.2 ht1.le))
      _ ≤ (t * 1) * |c| := mul_le_mul_of_nonneg_right hprod (abs_nonneg _)
      _ = (1 / m ^ 2) * |c| := by simp [t]
  have hsqrt_ge : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.2 (by norm_num)
  have hbound : 1 / m ≤ (1 / m ^ 2) * |c| := by
    have h1m : 1 / m ≤ Real.sqrt 2 / m := div_le_div_of_nonneg_right hsqrt_ge hm_pos.le
    linarith
  have hmul := mul_le_mul_of_nonneg_left hbound (sq_nonneg m)
  have hlhs : m ^ 2 * (1 / m) = m := by field_simp [hm_pos.ne']
  have hrhs : m ^ 2 * ((1 / m ^ 2) * |c|) = |c| := by field_simp [hm_pos.ne']
  rw [hlhs, hrhs] at hmul
  dsimp [m] at hmul
  linarith

/-- Remark 4 (`AL-2026.tex:328-344`): `remark4Fun` is not $e$-quasiconvex on `ℝ` for any real
error bifunction `e`. -/
theorem not_exists_isRealEQuasiconvexOn_remark4Fun :
    ¬ ∃ e : ℝ → ℝ → ℝ, IsRealEQuasiconvexOn e Set.univ remark4Fun := by
  rintro ⟨e, he⟩
  exact remark4Fun_no_finite_bound (e (-2) 0) fun t ht0 ht1 ↦
    he.ineq (mem_univ (-2 : ℝ)) (mem_univ (0 : ℝ)) ht0 ht1

/-- Extended-real formulation of Remark 4: `(remark4Fun · : EReal)` is not $e$-quasiconvex for
any extended-real error bifunction `e`. -/
theorem not_exists_isEQuasiconvex_remark4Fun :
    ¬ ∃ e : ℝ → ℝ → EReal, IsEQuasiconvex e (fun x : ℝ ↦ (remark4Fun x : EReal)) := by
  rintro ⟨e, he⟩
  have he_top : e (-2) 0 ≠ ⊤ := he.dom_ne_top (EReal.coe_ne_top _) (EReal.coe_ne_top _)
  have he_bot : e (-2) 0 ≠ ⊥ := he.isErrorBifunction.ne_bot (-2) 0
  set c : ℝ := (e (-2) 0).toReal
  have hc : e (-2) 0 = (c : EReal) := (EReal.coe_toReal he_top he_bot).symm
  refine remark4Fun_no_finite_bound c fun t ht0 ht1 ↦ ?_
  have hq := he.ineq (x := -2) (y := 0) ht0 ht1
  rcases le_total (remark4Fun (-2)) (remark4Fun 0) with hle | hle
  · rw [max_eq_right (EReal.coe_le_coe_iff.2 hle), hc, ← EReal.coe_mul,
      ← EReal.coe_add, EReal.coe_le_coe_iff] at hq
    rw [max_eq_right hle]
    exact hq
  · rw [max_eq_left (EReal.coe_le_coe_iff.2 hle), hc, ← EReal.coe_mul,
      ← EReal.coe_add, EReal.coe_le_coe_iff] at hq
    rw [max_eq_left hle]
    exact hq

end Remark4

/-! ### Theorem 5 Converse Erratum Counterexamples (`AL-2026.tex:350-357`) -/

section Theorem5Counterexamples

/-- First counterexample to the un-repaired converse of Theorem 5 (`AL-2026.tex:356`): on the
open convex proper subset `Ω = (0, 1) ⊂ ℝ = dom f`, `f(x) = -x^2` satisfies `\eqref{eq(conv=mon)}`
with `e ≡ 0`, yet `f` is not `2e`-quasiconvex on `dom f = ℝ`. -/
theorem thm5_converse_counterexample_proper_subset :
    ∃ (Ω : Set ℝ) (f : ℝ → ℝ) (e : ℝ → ℝ → ℝ),
      Ω.Nonempty ∧ IsOpen Ω ∧ Convex ℝ Ω ∧ Ω ⊂ Set.univ ∧
      IsRealErrorBifunction e ∧
      (∀ x ∈ Ω, DifferentiableAt ℝ f x) ∧
      (∀ x ∈ Ω, ∀ y ∈ Ω, f y ≤ f x → inner ℝ (gradient f x) (y - x) ≤ e x y) ∧
      ¬ IsRealEQuasiconvexOn (fun x y ↦ 2 * e x y) Set.univ f := by
  refine ⟨Set.Ioo 0 1, negSqReal, fun _ _ ↦ 0, ⟨1 / 2, by norm_num⟩, isOpen_Ioo,
    convex_Ioo 0 1, ⟨Set.subset_univ _, fun hsub ↦ by
      have : (0 : ℝ) ∈ Set.Ioo 0 1 := hsub (mem_univ 0)
      norm_num at this⟩,
    isRealErrorBifunction_iff.2 ⟨fun _ _ ↦ le_rfl, fun _ _ ↦ rfl⟩,
    fun x _ ↦ ((differentiableAt_id.pow 2).neg),
    fun x hx y hy hle ↦ ?_,
    fun hq ↦ not_quasiconvexOn_negSqReal ?_⟩
  · have hgrad : gradient negSqReal x = -2 * x := by
      have hd : HasDerivAt negSqReal (-2 * x) x := by
        have hmul : HasDerivAt (fun z : ℝ ↦ -(z * z)) (-(1 * x + x * 1)) x :=
          ((hasDerivAt_id x).mul (hasDerivAt_id x)).neg
        convert hmul using 1
        · ext z; simp [negSqReal, sq]
        · ring
      rw [gradient_eq_deriv, hd.deriv]
      simp
    simp only [negSqReal_apply] at hle
    have hxy : x ≤ y := by nlinarith [hx.1, hy.1]
    rw [hgrad]
    simp only [RCLike.inner_apply, conj_trivial]
    nlinarith [hx.1]
  · refine quasiconvexOn_iff_le_max.2 ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; simp
    · rcases eq_or_lt_of_le hb with rfl | hb_pos
      · have ha1 : a = 1 := by linarith
        subst ha1; simp
      · have ha1 : a < 1 := by linarith
        have hb_eq : b = 1 - a := by linarith
        subst hb_eq
        simpa using hq.ineq (mem_univ x) (mem_univ y) ha_pos ha1

/-- Smooth bump function `f(x) = (1 - x^2)^2` on `(-1, 1)` and `0` elsewhere, used to refute the
un-repaired converse of Theorem 5 when `Ω` is open but nonconvex (`AL-2026.tex:356`). -/
noncomputable def bumpQuarticReal (x : ℝ) : ℝ :=
  if |x| < 1 then (1 - x ^ 2) ^ 2 else 0

private theorem hasDerivAt_bumpQuarticReal (x : ℝ) :
    HasDerivAt bumpQuarticReal (if |x| < 1 then -4 * x * (1 - x ^ 2) else 0) x := by
  by_cases hx_lt : |x| < 1
  · rw [ite_eq_left_iff.2 (fun h ↦ absurd hx_lt h)]
    have hd : HasDerivAt (fun z : ℝ ↦ (1 - z ^ 2) ^ 2) (-4 * x * (1 - x ^ 2)) x := by
      have h1 : HasDerivAt (fun z : ℝ ↦ 1 - z * z) (0 - (1 * x + x * 1)) x :=
        (hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).mul (hasDerivAt_id x))
      have h2 := h1.mul h1
      convert h2 using 1
      · ext z; simp [sq]
      · ring
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hx_lt] with z hz
    simp [bumpQuarticReal, hz]
  · rw [ite_eq_right_iff.2 (fun h ↦ absurd h hx_lt)]
    have hx_ge : 1 ≤ |x| := not_lt.1 hx_lt
    rcases eq_or_lt_of_le hx_ge with hx_eq_symm | hx_gt
    · have hx_eq : |x| = 1 := hx_eq_symm.symm
      rw [hasDerivAt_iff_tendsto_slope_zero]
      have hbound : ∀ t : ℝ, ‖t⁻¹ • (bumpQuarticReal (x + t) - bumpQuarticReal x)‖ ≤ 4 * |t| := by
        intro t
        have hfx : bumpQuarticReal x = 0 := by simp [bumpQuarticReal, hx_eq]
        rw [hfx, sub_zero, Real.norm_eq_abs, smul_eq_mul, abs_mul, abs_inv]
        by_cases hxt : |x + t| < 1
        · have hdiff : |1 - (x + t) ^ 2| ≤ 2 * |t| := by
            have hxsq : x ^ 2 = 1 := by
              have : |x| ^ 2 = 1 := by rw [hx_eq]; norm_num
              simpa [sq_abs] using this
            have hrew : 1 - (x + t) ^ 2 = -t * (2 * x + t) := by
              linarith [show (x + t) ^ 2 = x ^ 2 + 2 * x * t + t ^ 2 by ring]
            rw [hrew, abs_mul, abs_neg]
            have h2xt : |2 * x + t| ≤ 2 := by
              have hlt1 : -1 < x + t ∧ x + t < 1 := abs_lt.1 hxt
              rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).1 hx_eq with hpos1 | hneg1
              · rw [hpos1, abs_of_pos (by linarith)]; linarith
              · rw [hneg1, abs_of_neg (by linarith)]; linarith
            calc
              |t| * |2 * x + t| ≤ |t| * 2 := mul_le_mul_of_nonneg_left h2xt (abs_nonneg t)
              _ = 2 * |t| := mul_comm _ _
          have hsq : |(1 - (x + t) ^ 2) ^ 2| ≤ 4 * |t| ^ 2 := by
            rw [abs_pow]
            nlinarith [abs_nonneg (1 - (x + t) ^ 2), abs_nonneg t]
          simp only [bumpQuarticReal, hxt, ↓reduceIte]
          by_cases ht0 : t = 0
          · subst ht0; simp
          · calc
              |t|⁻¹ * |(1 - (x + t) ^ 2) ^ 2| ≤ |t|⁻¹ * (4 * |t| ^ 2) :=
                mul_le_mul_of_nonneg_left hsq (inv_nonneg.2 (abs_nonneg t))
              _ = 4 * |t| := by field_simp [abs_ne_zero.2 ht0]
        · simp [bumpQuarticReal, hxt, abs_nonneg t]
      have htend0 : Tendsto (fun t : ℝ ↦ 4 * |t|) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
        have hcont : Continuous (fun t : ℝ ↦ 4 * |t|) := continuous_const.mul continuous_abs
        simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
      exact squeeze_zero_norm (fun t ↦ hbound t) htend0
    · refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hx_gt] with z hz
      simp [bumpQuarticReal, not_lt.2 hz.le]

/-- Second counterexample to the un-repaired converse of Theorem 5 (`AL-2026.tex:356`): on the
nonempty open disconnected set `Ω = (-2, -1) ∪ (1, 2)`, `bumpQuarticReal` is globally
differentiable and satisfies `\eqref{eq(conv=mon)}` with `e ≡ 0`, yet it is not `2e`-quasiconvex
on `dom f = ℝ` (nor on `co(Ω)`). -/
theorem thm5_converse_counterexample_nonconvex_omega :
    ∃ (Ω : Set ℝ) (f : ℝ → ℝ) (e : ℝ → ℝ → ℝ),
      Ω.Nonempty ∧ IsOpen Ω ∧
      IsRealErrorBifunction e ∧
      (∀ x : ℝ, DifferentiableAt ℝ f x) ∧
      (∀ x ∈ Ω, ∀ y ∈ Ω, f y ≤ f x → inner ℝ (gradient f x) (y - x) ≤ e x y) ∧
      ¬ IsRealEQuasiconvexOn (fun x y ↦ 2 * e x y) Set.univ f := by
  let Ω : Set ℝ := Set.Ioo (-2) (-1) ∪ Set.Ioo 1 2
  refine ⟨Ω, bumpQuarticReal, fun _ _ ↦ 0, ⟨3 / 2, Or.inr (by norm_num)⟩,
    isOpen_Ioo.union isOpen_Ioo,
    isRealErrorBifunction_iff.2 ⟨fun _ _ ↦ le_rfl, fun _ _ ↦ rfl⟩,
    fun x ↦ (hasDerivAt_bumpQuarticReal x).differentiableAt,
    fun x hx _ _ _ ↦ ?_,
    fun hq ↦ ?_⟩
  · have hx_not : ¬ |x| < 1 := by
      rcases hx with ⟨_, hx2⟩ | ⟨hx1, _⟩
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    have hgrad : gradient bumpQuarticReal x = 0 := by
      rw [gradient_eq_deriv, (hasDerivAt_bumpQuarticReal x).deriv,
        ite_eq_right_iff.2 (fun h ↦ absurd h hx_not)]
      simp
    simp [hgrad]
  · have hmid := hq.ineq (mem_univ (-3 / 2 : ℝ)) (mem_univ (3 / 2 : ℝ))
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    have hcomb : (1 / 2 : ℝ) • (-3 / 2 : ℝ) + (1 - 1 / 2 : ℝ) • (3 / 2 : ℝ) = 0 := by
      simp [smul_eq_mul]; ring
    have hf0 : bumpQuarticReal 0 = 1 := by simp [bumpQuarticReal]
    have hfl : bumpQuarticReal (-3 / 2) = 0 := by
      unfold bumpQuarticReal
      exact ite_eq_right_iff.2 (by norm_num)
    have hfr : bumpQuarticReal (3 / 2) = 0 := by
      unfold bumpQuarticReal
      exact ite_eq_right_iff.2 (by norm_num)
    rw [hcomb, hf0, hfl, hfr] at hmid
    norm_num at hmid

end Theorem5Counterexamples

/-! ### Example 9 (`AL-2026.tex:437-439`) -/

section Example9

/-- The function `f(x) = sin(√|x|)` from Example 9 (`AL-2026.tex:438`). -/
noncomputable def sinSqrtAbsReal (x : ℝ) : ℝ :=
  Real.sin (Real.sqrt |x|)

/-- Definitional unfolding of `sinSqrtAbsReal`. -/
theorem sinSqrtAbsReal_def (x : ℝ) : sinSqrtAbsReal x = Real.sin (Real.sqrt |x|) := (rfl)

@[simp, grind =] theorem sinSqrtAbsReal_apply (x : ℝ) :
    sinSqrtAbsReal x = Real.sin (Real.sqrt |x|) := (rfl)

/-- `sinSqrtAbsReal` is not quasiconvex on `ℝ` (`AL-2026.tex:438`). -/
theorem not_quasiconvexOn_sinSqrtAbsReal :
    ¬ QuasiconvexOn ℝ Set.univ sinSqrtAbsReal := by
  intro hq
  have hmid := (quasiconvexOn_iff_le_max.1 hq).2 (mem_univ (0 : ℝ)) (mem_univ (Real.pi ^ 2))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hf0 : sinSqrtAbsReal 0 = 0 := by simp [sinSqrtAbsReal_apply]
  have hfpi : sinSqrtAbsReal (Real.pi ^ 2) = 0 := by
    simp [sinSqrtAbsReal_apply, Real.sqrt_sq Real.pi_pos.le]
  have hcomb : (1 / 2 : ℝ) • (0 : ℝ) + (1 / 2 : ℝ) • (Real.pi ^ 2) = Real.pi ^ 2 / 2 := by
    simp [smul_eq_mul]; ring
  have harg : Real.sqrt |Real.pi ^ 2 / 2| = Real.pi / Real.sqrt 2 := by
    rw [abs_of_pos (by positivity), Real.sqrt_div (sq_nonneg _), Real.sqrt_sq Real.pi_pos.le]
  have hpos_arg : 0 < Real.pi / Real.sqrt 2 := by positivity
  have hlt_pi : Real.pi / Real.sqrt 2 < Real.pi := by
    refine div_lt_self Real.pi_pos ?_
    exact Real.lt_sqrt_of_sq_lt (by norm_num)
  have hsin_pos : 0 < sinSqrtAbsReal (Real.pi ^ 2 / 2) := by
    rw [sinSqrtAbsReal_apply, harg]
    exact Real.sin_pos_of_pos_of_lt_pi hpos_arg hlt_pi
  rw [hcomb, hf0, hfpi, max_self] at hmid
  linarith

private theorem sinSqrtAbsReal_ray_lower_bound (k : ℕ) :
    let m : ℝ := (k : ℝ) + 4
    let t : ℝ := 1 / m ^ 2
    0 < t ∧ t < 1 ∧ (1 / 2 : ℝ) * m ≤ sinSqrtAbsReal (t • Real.pi ^ 2 + (1 - t) • (0 : ℝ)) / t := by
  intro m t
  have hm_pos : 0 < m := by positivity
  have hm_ge4 : 4 ≤ m := by dsimp [m]; linarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]
  have hm_sq_gt1 : 1 < m ^ 2 := by nlinarith
  have ht0 : 0 < t := by positivity
  have ht1 : t < 1 := (div_lt_one (sq_pos_of_pos hm_pos)).2 hm_sq_gt1
  refine ⟨ht0, ht1, ?_⟩
  have hcomb : t • Real.pi ^ 2 + (1 - t) • (0 : ℝ) = (Real.pi / m) ^ 2 := by
    simp only [smul_eq_mul, mul_zero, add_zero, t]
    ring_nf
  have harg : sinSqrtAbsReal ((Real.pi / m) ^ 2) = Real.sin (Real.pi / m) := by
    simp [sinSqrtAbsReal_apply, Real.sqrt_sq (div_nonneg Real.pi_pos.le hm_pos.le)]
  set θ : ℝ := Real.pi / m
  have hθ_pos : 0 < θ := by positivity
  have hsin_ge : 2 / m ≤ Real.sin θ := by
    have hθ_le_one : θ ≤ 1 := by
      have hpi4 : Real.pi < 4 := Real.pi_lt_four
      exact (div_le_one hm_pos).2 (by linarith)
    have hcube : θ - θ ^ 3 / 4 < Real.sin θ := by
      have := Real.sin_gt_sub_cube hθ_pos
      have hθ3_pos : 0 ≤ θ ^ 3 := by positivity
      linarith
    have hθ3 : θ ^ 3 ≤ θ := by
      have hθ2 : θ ^ 2 ≤ 1 := by nlinarith
      nlinarith
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hnum : (2 : ℝ) ≤ (3 / 4 : ℝ) * Real.pi := by linarith
    have hdiv : 2 / m ≤ (3 / 4 : ℝ) * θ := by
      have : (3 / 4 : ℝ) * θ = ((3 / 4 : ℝ) * Real.pi) / m := by dsimp [θ]; ring
      rw [this]
      exact div_le_div_of_nonneg_right hnum hm_pos.le
    linarith
  rw [hcomb, harg]
  calc
    (1 / 2 : ℝ) * m ≤ 2 * m := by linarith
    _ = (2 / m) / t := by dsimp [t]; field_simp [hm_pos.ne']
    _ ≤ Real.sin θ / t := div_le_div_of_nonneg_right hsin_ge ht0.le

/-- Example 9 (`AL-2026.tex:438-439`): there is no real error bifunction `e` for which
`sinSqrtAbsReal` is $e$-quasiconvex on `ℝ`. -/
theorem not_exists_isRealEQuasiconvexOn_sinSqrtAbsReal :
    ¬ ∃ e : ℝ → ℝ → ℝ, IsRealEQuasiconvexOn e Set.univ sinSqrtAbsReal := by
  rintro ⟨e, he⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * |e (Real.pi ^ 2) 0|)
  obtain ⟨ht0, ht1, hray⟩ := sinSqrtAbsReal_ray_lower_bound k
  set m : ℝ := (k : ℝ) + 4
  set t : ℝ := 1 / m ^ 2
  have hq := he.ineq (mem_univ (Real.pi ^ 2)) (mem_univ (0 : ℝ)) ht0 ht1
  have hfpi : sinSqrtAbsReal (Real.pi ^ 2) = 0 := by
    simp [sinSqrtAbsReal_apply, Real.sqrt_sq Real.pi_pos.le]
  have hf0 : sinSqrtAbsReal 0 = 0 := by simp [sinSqrtAbsReal_apply]
  rw [hfpi, hf0, max_self, zero_add] at hq
  have hdiv : sinSqrtAbsReal (t • Real.pi ^ 2 + (1 - t) • (0 : ℝ)) / t ≤
      (1 - t) * e (Real.pi ^ 2) 0 := by
    rw [div_le_iff₀ ht0]
    linarith [show t * (1 - t) * e (Real.pi ^ 2) 0 =
        ((1 - t) * e (Real.pi ^ 2) 0) * t by ring]
  have herr_le : (1 - t) * e (Real.pi ^ 2) 0 ≤ |e (Real.pi ^ 2) 0| := by
    calc
      (1 - t) * e (Real.pi ^ 2) 0 ≤ (1 - t) * |e (Real.pi ^ 2) 0| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (sub_nonneg.2 ht1.le)
      _ ≤ 1 * |e (Real.pi ^ 2) 0| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ = |e (Real.pi ^ 2) 0| := one_mul _
  simp only [smul_eq_mul] at hdiv
  dsimp [m] at hray
  linarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]

/-- Example 9 via Proposition 8 (`AL-2026.tex:438-439`): `(sinSqrtAbsReal · : EReal)` is not
$e$-quasiconvex for any extended-real error bifunction `e`, deduced directly from Proposition 8
(`not_exists_isEQuasiconvex_of_limsup_eq_top`) at `x₁ = π^2` and `x₂ = 0`. -/
theorem not_exists_isEQuasiconvex_sinSqrtAbsReal :
    ¬ ∃ e : ℝ → ℝ → EReal, IsEQuasiconvex e (fun x : ℝ ↦ (sinSqrtAbsReal x : EReal)) := by
  let f : ℝ → EReal := fun x ↦ (sinSqrtAbsReal x : EReal)
  have hf1 : f (Real.pi ^ 2) = 0 := by
    simp [f, sinSqrtAbsReal_apply, Real.sqrt_sq Real.pi_pos.le]
  have hf2 : f 0 = 0 := by simp [f, sinSqrtAbsReal_apply]
  have hlimsup :
      Filter.limsup (fun t : ℝ ↦ ((t⁻¹ : ℝ) : EReal) * f (t • Real.pi ^ 2 + (1 - t) • (0 : ℝ)))
        (nhdsWithin 0 (Set.Ioi 0)) = ⊤ := by
    refine (EReal.eq_top_iff_forall_lt _).2 fun r ↦ ?_
    have hle_lim : ((r + 1 : ℝ) : EReal) ≤
        Filter.limsup (fun t : ℝ ↦ ((t⁻¹ : ℝ) : EReal) * f (t • Real.pi ^ 2 + (1 - t) • (0 : ℝ)))
          (nhdsWithin 0 (Set.Ioi 0)) := by
      refine le_limsup_of_frequently_le ?_
      rw [frequently_iff]
      intro U hU
      rw [mem_nhdsWithin] at hU
      obtain ⟨V, hV_open, h0V, hVU⟩ := hU
      obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.1 hV_open 0 h0V
      obtain ⟨k, hk⟩ := exists_nat_gt (δ⁻¹ + 2 * |r| + 2)
      obtain ⟨ht0, _, hray⟩ := sinSqrtAbsReal_ray_lower_bound k
      set m : ℝ := (k : ℝ) + 4
      set t : ℝ := 1 / m ^ 2
      refine ⟨t, hVU ⟨hball ?_, ht0⟩, ?_⟩
      · rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht0]
        have hm_gt : 1 < m := by dsimp [m]; linarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]
        have hm_gt_inv : 1 / δ < m := by
          have : δ⁻¹ < m := by
            dsimp [m]; linarith [show (0 : ℝ) ≤ (k : ℝ) by positivity, abs_nonneg r]
          simpa [one_div] using this
        have h1_lt : 1 < m * δ := (div_lt_iff₀ hδ_pos).1 hm_gt_inv
        have h1m : 1 / m < δ := (div_lt_iff₀ (by positivity : 0 < m)).2 (by linarith)
        have hsq_lt : t < 1 / m := by
          dsimp [t]
          rw [div_lt_div_iff₀ (sq_pos_of_pos (by positivity)) (by positivity)]
          nlinarith [show 0 < m by positivity]
        exact hsq_lt.trans h1m
      · simp only [f, ← EReal.coe_mul, inv_mul_eq_div, EReal.coe_le_coe_iff]
        have hk_pos : (0 : ℝ) ≤ (k : ℝ) := by positivity
        have hr_le : r + 1 ≤ (1 / 2 : ℝ) * m := by
          have h1 : r ≤ |r| := le_abs_self r
          have hδ_nonneg : 0 ≤ δ⁻¹ := inv_nonneg.2 hδ_pos.le
          dsimp [m]; linarith
        exact hr_le.trans hray
    exact (EReal.coe_lt_coe_iff.2 (by linarith)).trans_le hle_lim
  exact not_exists_isEQuasiconvex_of_limsup_eq_top hf1 hf2 (fun _ ↦ EReal.coe_ne_bot _) hlimsup

end Example9

/-! ### Example 11 (`AL-2026.tex:478-497`) -/

section Example11

/-- Every strict local minimizer of a quasiconvex function on a convex set `K` is a strict global
minimizer (`AL-2026.tex:478`, `\cite[Theorem 1.32]{Ansari-book}`). -/
theorem quasiconvexOn_isStrictGlobalMinOn_of_isStrictLocalMinOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E} (hK : Convex ℝ K)
    {f : E → ℝ} (hf : QuasiconvexOn ℝ K f) {x₀ : E} (hx₀ : x₀ ∈ K)
    {ε : ℝ} (hε : 0 < ε) (hloc : ∀ y ∈ K ∩ Metric.ball x₀ ε, y ≠ x₀ → f x₀ < f y) :
    ∀ y ∈ K, y ≠ x₀ → f x₀ < f y := by
  intro y hy hyx₀
  by_contra hle; push Not at hle
  have hy_sub : 0 < ‖y - x₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hyx₀)
  set t : ℝ := min (1 / 2) (ε / (2 * ‖y - x₀‖))
  have ht0 : 0 < t := lt_min (by norm_num) (by positivity)
  have ht1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  set z : E := t • y + (1 - t) • x₀
  have hzK : z ∈ K := hK hy hx₀ ht0.le (sub_nonneg.2 ht1.le) (add_sub_cancel t 1)
  have hz_sub : z - x₀ = t • (y - x₀) := by module
  have hz_ne : z ≠ x₀ := by
    intro hzeq
    have h0 : ‖t • (y - x₀)‖ = 0 := by rw [← hz_sub, hzeq, sub_self, norm_zero]
    rw [norm_smul, Real.norm_of_nonneg ht0.le, mul_eq_zero] at h0
    rcases h0 with ht_eq | hy_eq
    · linarith
    · linarith
  have hz_ball : z ∈ Metric.ball x₀ ε := by
    rw [Metric.mem_ball, dist_eq_norm, hz_sub, norm_smul, Real.norm_of_nonneg ht0.le]
    have ht_le : t ≤ ε / (2 * ‖y - x₀‖) := min_le_right _ _
    calc
      t * ‖y - x₀‖ ≤ (ε / (2 * ‖y - x₀‖)) * ‖y - x₀‖ :=
        mul_le_mul_of_nonneg_right ht_le (norm_nonneg _)
      _ = ε / 2 := by field_simp [hy_sub.ne']
      _ < ε := half_lt_self hε
  have hfz_gt : f x₀ < f z := hloc z ⟨hzK, hz_ball⟩ hz_ne
  have hq := (quasiconvexOn_iff_le_max.1 hf).2 hy hx₀ ht0.le
    (sub_nonneg.2 ht1.le) (add_sub_cancel t 1)
  rw [max_eq_right hle] at hq
  linarith

/-- Piecewise linear function from Example 11 (`AL-2026.tex:482-490`). -/
noncomputable def example11Fun (x : ℝ) : ℝ :=
  if 2 < x then x - 4 else if 1 ≤ x then -3 * x + 4 else |x|

/-- Closed-form identity `f(x) = 2 ||x - 1| - 1| - |x|` from Example 11 (`AL-2026.tex:494`). -/
theorem example11Fun_eq_abs (x : ℝ) :
    example11Fun x = 2 * |(|x - 1| - 1)| - |x| := by
  unfold example11Fun
  by_cases h2 : 2 < x
  · rw [ite_eq_left_iff.2 (fun h ↦ absurd h2 h)]
    have ha1 : |x - 1| = x - 1 := abs_of_pos (by linarith)
    have ha2 : |x - 1 - 1| = x - 2 := by rw [abs_of_pos (by linarith)]; ring
    have ha3 : |x| = x := abs_of_pos (by linarith)
    rw [ha1, ha2, ha3]; ring
  · rw [ite_eq_right_iff.2 (fun h ↦ absurd h h2)]
    have hx_le2 : x ≤ 2 := not_lt.1 h2
    by_cases h1 : 1 ≤ x
    · rw [ite_eq_left_iff.2 (fun h ↦ absurd h1 h)]
      have ha1 : |x - 1| = x - 1 := abs_of_nonneg (by linarith)
      have ha2 : |x - 1 - 1| = -(x - 2) := by rw [abs_of_nonpos (by linarith)]; ring
      have ha3 : |x| = x := abs_of_pos (by linarith)
      rw [ha1, ha2, ha3]; ring
    · rw [ite_eq_right_iff.2 (fun h ↦ absurd h h1)]
      have hx_lt1 : x < 1 := not_le.1 h1
      have ha1 : |x - 1| = -(x - 1) := abs_of_nonpos (by linarith)
      rcases le_or_gt 0 x with hx0 | hx0
      · have ha2 : |-(x - 1) - 1| = x := by
          have : -(x - 1) - 1 = -x := by ring
          rw [this, abs_neg, abs_of_nonneg hx0]
        have ha3 : |x| = x := abs_of_nonneg hx0
        rw [ha1, ha2, ha3]; ring
      · have ha2 : |-(x - 1) - 1| = -x := by
          have : -(x - 1) - 1 = -x := by ring
          rw [this, abs_of_pos (by linarith)]
        have ha3 : |x| = -x := abs_of_neg hx0
        rw [ha1, ha2, ha3]; ring

/-- `example11Fun` is not quasiconvex on `ℝ` (`AL-2026.tex:492`). -/
theorem not_quasiconvexOn_example11Fun :
    ¬ QuasiconvexOn ℝ Set.univ example11Fun := by
  intro hq
  have hmid := (quasiconvexOn_iff_le_max.1 hq).2 (mem_univ (0 : ℝ)) (mem_univ (2 : ℝ))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hf0 : example11Fun 0 = 0 := by unfold example11Fun; split_ifs <;> norm_num at *
  have hf1 : example11Fun 1 = 1 := by unfold example11Fun; split_ifs <;> norm_num at *
  have hf2 : example11Fun 2 = -2 := by unfold example11Fun; split_ifs <;> norm_num at *
  have hcomb : (1 / 2 : ℝ) • (0 : ℝ) + (1 / 2 : ℝ) • (2 : ℝ) = 1 := by simp [smul_eq_mul]
  rw [hcomb, hf0, hf1, hf2] at hmid
  norm_num at hmid

private theorem isRealEConvexOn_neg_abs :
    IsRealEConvexOn (fun x y : ℝ ↦ 2 * |x - y|) Set.univ (fun x : ℝ ↦ -|x|) := by
  have hlip : LipschitzWith 1 (fun x : ℝ ↦ -|x|) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
    have hrew : -|x| - -|y| = -(|x| - |y|) := by ring
    rw [hrew, abs_neg]
    exact abs_abs_sub_abs_le x y
  simpa [Real.norm_eq_abs, NNReal.coe_one] using LipschitzWith.isRealEConvexOn convex_univ hlip

/-- Example 11 (`AL-2026.tex:495`): `example11Fun` is $e$-convex on `ℝ` with
`e(x, y) = 6 * |x - y|`. -/
theorem isRealEConvexOn_example11Fun :
    IsRealEConvexOn (fun x y : ℝ ↦ 6 * |x - y|) Set.univ example11Fun := by
  have hg1 : IsRealEConvexOn (fun x y : ℝ ↦ 4 * |x - y|) Set.univ
      (fun x : ℝ ↦ 2 * |(|x - 1| - 1)|) := by
    have hlip : LipschitzWith 2 (fun x : ℝ ↦ 2 * |(|x - 1| - 1)|) := by
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      rw [Real.dist_eq, Real.dist_eq, NNReal.coe_ofNat]
      have h1 : |(|(|x - 1| - 1)| - |(|y - 1| - 1)|)| ≤ |x - y| := by
        calc
          |(|(|x - 1| - 1)| - |(|y - 1| - 1)|)| ≤ |(|x - 1| - 1) - (|y - 1| - 1)| :=
            abs_abs_sub_abs_le _ _
          _ = |(|x - 1| - |y - 1|)| := by ring_nf
          _ ≤ |(x - 1) - (y - 1)| := abs_abs_sub_abs_le _ _
          _ = |x - y| := by ring_nf
      have hrew : 2 * |(|x - 1| - 1)| - 2 * |(|y - 1| - 1)| =
          2 * (|(|x - 1| - 1)| - |(|y - 1| - 1)|) := by ring
      rw [hrew, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hbase := LipschitzWith.isRealEConvexOn convex_univ hlip
    refine isRealEConvexOn_iff.2 ⟨convex_univ,
      isRealErrorBifunction_iff.2 ⟨fun _ _ ↦ by positivity, fun x y ↦ by rw [abs_sub_comm]⟩,
      fun x _ y _ t ht0 ht1 ↦ ?_⟩
    have hstep := hbase.ineq (mem_univ x) (mem_univ y) ht0 ht1
    simp only [Real.norm_eq_abs, NNReal.coe_ofNat] at hstep
    linarith [show t * (1 - t) * (2 * (2 * |x - y|)) = t * (1 - t) * (4 * |x - y|) by ring]
  refine isRealEConvexOn_iff.2 ⟨convex_univ,
    isRealErrorBifunction_iff.2 ⟨fun _ _ ↦ by positivity, fun x y ↦ by rw [abs_sub_comm]⟩,
    fun x _ y _ t ht0 ht1 ↦ ?_⟩
  rw [example11Fun_eq_abs, example11Fun_eq_abs, example11Fun_eq_abs]
  have h1 := hg1.ineq (mem_univ x) (mem_univ y) ht0 ht1
  have h2 := isRealEConvexOn_neg_abs.ineq (mem_univ x) (mem_univ y) ht0 ht1
  linarith [show t * (1 - t) * (4 * |x - y|) + t * (1 - t) * (2 * |x - y|) =
    t * (1 - t) * (6 * |x - y|) by ring]

/-- Consequently, `example11Fun` is $e$-quasiconvex on `ℝ` with `e(x, y) = 6 * |x - y|`
(`AL-2026.tex:496`). -/
theorem isRealEQuasiconvexOn_example11Fun :
    IsRealEQuasiconvexOn (fun x y : ℝ ↦ 6 * |x - y|) Set.univ example11Fun :=
  isRealEConvexOn_example11Fun.isRealEQuasiconvexOn

/-- Erratum verification for Example 11 (`AL-2026.tex:496`): the true global minimizer set of
`example11Fun` on `ℝ` is `{2}` (with `f 2 = -2 < 0 = f 0`), not `{0, 2}`. -/
theorem realArgminOn_example11Fun_eq :
    realArgminOn example11Fun Set.univ = {2} := by
  have hf2 : example11Fun 2 = -2 := by unfold example11Fun; split_ifs <;> norm_num at *
  have hge : ∀ x : ℝ, -2 ≤ example11Fun x := by
    intro x
    unfold example11Fun
    split_ifs with h2 h1
    · linarith
    · linarith
    · linarith [abs_nonneg x]
  ext x
  rw [mem_realArgminOn_iff, isRealGlobalMinOn_iff, mem_singleton_iff]
  constructor
  · rintro ⟨_, hmin⟩
    have hle2 := hmin 2 (mem_univ 2)
    rw [hf2] at hle2
    unfold example11Fun at hle2
    split_ifs at hle2 with h2 h1
    · linarith
    · linarith
    · linarith [abs_nonneg x]
  · rintro rfl
    exact ⟨mem_univ 2, fun y _ ↦ hf2 ▸ hge y⟩

/-- In Example 11 (`AL-2026.tex:496`), `0` is a strict local minimizer of `example11Fun` on
`(-1, 1)` (with `f 0 = 0`), yet not a global minimizer (`f 2 = -2 < 0`). -/
theorem isStrictLocalMinOn_example11Fun_zero :
    (∀ y ∈ Metric.ball (0 : ℝ) 1, y ≠ 0 → example11Fun 0 < example11Fun y) ∧
      ¬ IsRealGlobalMinOn example11Fun Set.univ 0 := by
  have hf0 : example11Fun 0 = 0 := by unfold example11Fun; split_ifs <;> norm_num at *
  refine ⟨fun y hy hy0 ↦ ?_, fun hmin ↦ ?_⟩
  · rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hy
    have hfy : example11Fun y = |y| := by
      unfold example11Fun
      rw [ite_eq_right_iff.2 (fun h ↦ by linarith [hy.2]),
        ite_eq_right_iff.2 (fun h ↦ by linarith [hy.2])]
    rw [hf0, hfy]
    exact abs_pos.2 hy0
  · have hmem : (0 : ℝ) ∈ realArgminOn example11Fun Set.univ := mem_realArgminOn_iff.2 hmin
    rw [realArgminOn_example11Fun_eq, mem_singleton_iff] at hmem
    norm_num at hmem

end Example11

/-! ### Example 13 (`\label{exam:exist}`, `AL-2026.tex:588-632`) -/

section Example13

/-- Auxiliary function `g(x) = max {||x| - 1|, x^2 - 3}` from Example 13 (`AL-2026.tex:590`). -/
noncomputable def example13Inner (x : ℝ) : ℝ :=
  max (|(|x| - 1)|) (x ^ 2 - 3)

/-- Objective function `f(x) = min {g(x), 6}` from Example 13 (`AL-2026.tex:590`). -/
noncomputable def example13Fun (x : ℝ) : ℝ :=
  min (example13Inner x) 6

/-- Example 13 (`AL-2026.tex:598`): `realArgminOn example13Fun Set.univ = {-1, 1}`. -/
theorem realArgminOn_example13Fun_eq :
    realArgminOn example13Fun Set.univ = {-1, 1} := by
  have hf_neg1 : example13Fun (-1) = 0 := by norm_num [example13Fun, example13Inner]
  have hf_pos1 : example13Fun 1 = 0 := by norm_num [example13Fun, example13Inner]
  have hge : ∀ x : ℝ, 0 ≤ example13Fun x := fun x ↦
    le_min (le_trans (abs_nonneg _) (le_max_left _ _)) (by norm_num)
  ext x
  rw [mem_realArgminOn_iff, isRealGlobalMinOn_iff, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨_, hmin⟩
    have hle := hmin 1 (mem_univ 1)
    rw [hf_pos1] at hle
    have hmin_le : min (example13Inner x) 6 ≤ 0 := hle
    have hmax_le : example13Inner x ≤ 0 := by
      rcases min_le_iff.1 hmin_le with h1 | h2
      · exact h1
      · norm_num at h2
    have habs_le : |(|x| - 1)| ≤ 0 := (le_max_left _ _).trans hmax_le
    have habs_eq : |x| = 1 := sub_eq_zero.1 (abs_nonpos_iff.1 habs_le)
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).1 habs_eq with h1 | hm1
    · exact Or.inr h1
    · exact Or.inl hm1
  · rintro (rfl | rfl)
    · exact ⟨mem_univ _, fun y _ ↦ hf_neg1 ▸ hge y⟩
    · exact ⟨mem_univ _, fun y _ ↦ hf_pos1 ▸ hge y⟩

/-- Example 13 (`AL-2026.tex:598`): `argmin example13Fun = {-1, 1}` is nonconvex. -/
theorem not_convex_realArgminOn_example13Fun :
    ¬ Convex ℝ (realArgminOn example13Fun Set.univ) := by
  intro hconv
  rw [realArgminOn_example13Fun_eq] at hconv
  have hmid := hconv (by simp : (-1 : ℝ) ∈ ({-1, 1} : Set ℝ))
    (by simp : (1 : ℝ) ∈ ({-1, 1} : Set ℝ))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  norm_num [smul_eq_mul] at hmid

/-- Example 13 (`AL-2026.tex:598`): `example13Fun` is not coercive since `f(x) = 6` for
`|x| ≥ 3`. -/
theorem not_isCoercive_example13Fun :
    ¬ IsCoercive (fun x : ℝ ↦ (example13Fun x : EReal)) := by
  intro hcoerc
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 (isCoercive_iff.1 hcoerc 6)
  have hmem : max (|R| + 1) 3 ∈ sublevelSet (fun x : ℝ ↦ (example13Fun x : EReal)) 6 := by
    rw [mem_sublevelSet_iff, EReal.coe_le_coe_iff]
    exact min_le_right _ _
  have hle := hR _ hmem
  rw [Real.norm_eq_abs, abs_of_pos (by positivity)] at hle
  linarith [le_max_left (|R| + 1) 3, le_abs_self R]

/-- Example 13 (`AL-2026.tex:598`): `example13Fun` is not quasiconvex on `ℝ`. -/
theorem not_quasiconvexOn_example13Fun :
    ¬ QuasiconvexOn ℝ Set.univ example13Fun := by
  intro hq
  have hmid := (quasiconvexOn_iff_le_max.1 hq).2 (mem_univ (-1 : ℝ)) (mem_univ (1 : ℝ))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hcomb : (1 / 2 : ℝ) • (-1 : ℝ) + (1 / 2 : ℝ) • (1 : ℝ) = 0 := by simp [smul_eq_mul]
  rw [hcomb] at hmid
  norm_num [example13Fun, example13Inner] at hmid

/-- Example 13 (`AL-2026.tex:600`): `g(x) = max {||x| - 1|, x^2 - 3}` is $e$-convex on `ℝ` with
`e(x, y) = 2 * |x - y|`. -/
theorem isRealEConvexOn_example13Inner :
    IsRealEConvexOn (fun x y : ℝ ↦ 2 * |x - y|) Set.univ example13Inner := by
  have he_bif : IsRealErrorBifunction (fun x y : ℝ ↦ 2 * |x - y|) :=
    isRealErrorBifunction_iff.2 ⟨fun _ _ ↦ by positivity, fun x y ↦ by rw [abs_sub_comm]⟩
  have hg1 : IsRealEConvexOn (fun x y : ℝ ↦ 2 * |x - y|) Set.univ (fun x : ℝ ↦ |(|x| - 1)|) := by
    have hlip : LipschitzWith 1 (fun x : ℝ ↦ |(|x| - 1)|) := by
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
      calc
        |(|(|x| - 1)| - |(|y| - 1)|)| ≤ |(|x| - 1) - (|y| - 1)| := abs_abs_sub_abs_le _ _
        _ = |(|x| - |y|)| := by ring_nf
        _ ≤ |x - y| := abs_abs_sub_abs_le x y
    simpa [Real.norm_eq_abs, NNReal.coe_one] using LipschitzWith.isRealEConvexOn convex_univ hlip
  have hg2 : IsRealEConvexOn (fun x y : ℝ ↦ 2 * |x - y|) Set.univ (fun x : ℝ ↦ x ^ 2 - 3) := by
    have hconv : ConvexOn ℝ Set.univ (fun x : ℝ ↦ x ^ 2 - 3) := by
      refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
      simp only [smul_eq_mul]
      have hsq : (a * x + b * y) ^ 2 ≤ a * x ^ 2 + b * y ^ 2 := by
        have hdiff : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 =
            a * b * (x - y) ^ 2 := by
          calc
            a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2
              = (a + b) * (a * x ^ 2 + b * y ^ 2) - (a * x + b * y) ^ 2 := by rw [hab, one_mul]
            _ = a * b * (x - y) ^ 2 := by ring
        have hpos_ab : 0 ≤ a * b * (x - y) ^ 2 := by positivity
        linarith
      linarith
    refine isRealEConvexOn_iff.2 ⟨convex_univ, he_bif, fun x _ y _ t ht0 ht1 ↦ ?_⟩
    have hc := hconv.2 (mem_univ x) (mem_univ y) ht0.le (sub_nonneg.2 ht1.le) (add_sub_cancel t 1)
    simp only [smul_eq_mul] at hc ⊢
    have herr : 0 ≤ t * (1 - t) * (2 * |x - y|) :=
      mul_nonneg (mul_nonneg ht0.le (sub_nonneg.2 ht1.le)) (by positivity)
    linarith
  refine isRealEConvexOn_iff.2 ⟨convex_univ, he_bif, fun x _ y _ t ht0 ht1 ↦ ?_⟩
  unfold example13Inner
  refine max_le ?_ ?_
  · exact (hg1.ineq (mem_univ x) (mem_univ y) ht0 ht1).trans (by
      have := le_max_left (|(|x| - 1)|) (x ^ 2 - 3)
      have := le_max_left (|(|y| - 1)|) (y ^ 2 - 3)
      nlinarith)
  · exact (hg2.ineq (mem_univ x) (mem_univ y) ht0 ht1).trans (by
      have := le_max_right (|(|x| - 1)|) (x ^ 2 - 3)
      have := le_max_right (|(|y| - 1)|) (y ^ 2 - 3)
      nlinarith)

/-- Example 13 (`AL-2026.tex:600-614`): `f(x) = min {g(x), 6}` is $e$-quasiconvex on `ℝ` with
`e(x, y) = 2 * |x - y|`. -/
theorem isRealEQuasiconvexOn_example13Fun :
    IsRealEQuasiconvexOn (fun x y : ℝ ↦ 2 * |x - y|) Set.univ example13Fun := by
  have he_bif : IsRealErrorBifunction (fun x y : ℝ ↦ 2 * |x - y|) :=
    isRealErrorBifunction_iff.2 ⟨fun _ _ ↦ by positivity, fun x y ↦ by rw [abs_sub_comm]⟩
  refine isRealEQuasiconvexOn_iff.2 ⟨convex_univ, he_bif, fun x _ y _ t ht0 ht1 ↦ ?_⟩
  by_cases hgt : 3 < |x| ∨ 3 < |y|
  · have hmax6 : max (example13Fun x) (example13Fun y) = 6 := by
      have hle : max (example13Fun x) (example13Fun y) ≤ 6 :=
        max_le (min_le_right _ _) (min_le_right _ _)
      rcases hgt with hx | hy
      · have hfx : example13Fun x = 6 := by
          unfold example13Fun example13Inner
          refine min_eq_right (le_trans ?_ (le_max_right _ _))
          have : 9 < x ^ 2 := by nlinarith [sq_abs x]
          linarith
        linarith [le_max_left (example13Fun x) (example13Fun y)]
      · have hfy : example13Fun y = 6 := by
          unfold example13Fun example13Inner
          refine min_eq_right (le_trans ?_ (le_max_right _ _))
          have : 9 < y ^ 2 := by nlinarith [sq_abs y]
          linarith
        linarith [le_max_right (example13Fun x) (example13Fun y)]
    rw [hmax6]
    have herr : 0 ≤ t * (1 - t) * (2 * |x - y|) :=
      mul_nonneg (mul_nonneg ht0.le (sub_nonneg.2 ht1.le)) (by positivity)
    have hmin6 : example13Fun (t • x + (1 - t) • y) ≤ 6 := min_le_right _ _
    linarith
  · push Not at hgt
    have hfx : example13Fun x = example13Inner x := by
      unfold example13Fun example13Inner
      refine min_eq_left (max_le ?_ ?_)
      · have : -3 ≤ x ∧ x ≤ 3 := abs_le.1 hgt.1
        rw [abs_le]; constructor <;> linarith [abs_nonneg x, hgt.1]
      · have : x ^ 2 ≤ 9 := by nlinarith [sq_abs x, hgt.1, abs_nonneg x]
        linarith
    have hfy : example13Fun y = example13Inner y := by
      unfold example13Fun example13Inner
      refine min_eq_left (max_le ?_ ?_)
      · have : -3 ≤ y ∧ y ≤ 3 := abs_le.1 hgt.2
        rw [abs_le]; constructor <;> linarith [abs_nonneg y, hgt.2]
      · have : y ^ 2 ≤ 9 := by nlinarith [sq_abs y, hgt.2, abs_nonneg y]
        linarith
    have hg := isRealEConvexOn_example13Inner.ineq (mem_univ x) (mem_univ y) ht0 ht1
    have hconv_max : t * example13Inner x + (1 - t) * example13Inner y ≤
        max (example13Inner x) (example13Inner y) := by
      rcases le_total (example13Inner x) (example13Inner y) with hxy | hyx
      · rw [max_eq_right hxy]; nlinarith
      · rw [max_eq_left hyx]; nlinarith
    rw [hfx, hfy]
    exact (min_le_left _ _).trans (hg.trans (by linarith))

/-- Erratum verification for Example 13 (`AL-2026.tex:602`): `f(x) = min {g(x), 6}` is NOT
$e$-convex with `e(x, y) = 2 * |x - y|` (tested at `x = 29 / 10`, `y = 31 / 10`, `t = 1 / 2`). -/
theorem not_isRealEConvexOn_example13Fun :
    ¬ IsRealEConvexOn (fun x y : ℝ ↦ 2 * |x - y|) Set.univ example13Fun := by
  intro hconv
  have hmid := hconv.ineq (mem_univ (29 / 10 : ℝ)) (mem_univ (31 / 10 : ℝ))
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  have hcomb : (1 / 2 : ℝ) • (29 / 10 : ℝ) + (1 - 1 / 2 : ℝ) • (31 / 10 : ℝ) = 3 := by
    simp [smul_eq_mul]; ring
  have hf3 : example13Fun 3 = 6 := by norm_num [example13Fun, example13Inner]
  have hf29 : example13Fun (29 / 10) = 541 / 100 := by
    unfold example13Fun example13Inner
    norm_num
  have hf31 : example13Fun (31 / 10) = 6 := by
    unfold example13Fun example13Inner
    norm_num
  have habs : |(29 / 10 : ℝ) - 31 / 10| = 1 / 5 := by norm_num
  rw [hcomb, hf3, hf29, hf31, habs] at hmid
  norm_num at hmid

/-- Example 13 (`AL-2026.tex:617-628`): `f^∞_q(u) > 2|u|` for every `u ≠ 0`. -/
theorem qAsymptoticFun_example13Fun_ge {u : ℝ} (hu : u ≠ 0) :
    ((2 * |u| : ℝ) : EReal) <
      qAsymptoticFun (fun x : ℝ ↦ (example13Fun x : EReal)) u := by
  let fE : ℝ → EReal := fun x ↦ (example13Fun x : EReal)
  have hge_of_pos (v : ℝ) (hv : 0 < v) : ((59 / 10 * v : ℝ) : EReal) ≤ qAsymptoticFun fE v := by
    set t : ℝ := 1 / (10 * v)
    have ht_pos : 0 < t := by positivity
    have hmem := TauCeti.mul_sub_toReal_le_recessionFun (f := fE) (x := 29 / 10)
      (d := v) (EReal.coe_ne_top _) (EReal.coe_ne_bot _) ht_pos
    have h29 : example13Fun (29 / 10) = 541 / 100 := by
      unfold example13Fun example13Inner; norm_num
    have h30 : example13Fun (29 / 10 + t • v) = 6 := by
      have harg : 29 / 10 + t • v = 3 := by
        simp only [smul_eq_mul, t]; field_simp [hv.ne']; norm_num
      rw [harg]
      norm_num [example13Fun, example13Inner]
    have hslope : ((t⁻¹ : ℝ) : EReal) * (fE (29 / 10 + t • v) - (fE (29 / 10)).toReal) =
        ((59 / 10 * v : ℝ) : EReal) := by
      simp only [fE, EReal.toReal_coe, h29, h30, ← EReal.coe_sub, ← EReal.coe_mul,
        EReal.coe_eq_coe_iff]
      dsimp [t]
      field_simp [hv.ne']
      ring
    rwa [hslope, ← qAsymptoticFun_def] at hmem
  rcases lt_trichotomy u 0 with hneg | rfl | hpos
  · have hpos_neg : 0 < -u := neg_pos.2 hneg
    set t : ℝ := 1 / (10 * (-u))
    have ht_pos : 0 < t := by positivity
    have hmem := TauCeti.mul_sub_toReal_le_recessionFun (f := fE) (x := -29 / 10)
      (d := u) (EReal.coe_ne_top _) (EReal.coe_ne_bot _) ht_pos
    have h29 : example13Fun (-29 / 10) = 541 / 100 := by
      unfold example13Fun example13Inner; norm_num
    have h30 : example13Fun (-29 / 10 + t • u) = 6 := by
      have harg : -29 / 10 + t • u = -3 := by
        simp only [smul_eq_mul, t]; field_simp [hneg.ne]; norm_num
      rw [harg]
      norm_num [example13Fun, example13Inner]
    have hslope : ((t⁻¹ : ℝ) : EReal) * (fE (-29 / 10 + t • u) - (fE (-29 / 10)).toReal) =
        ((59 / 10 * (-u) : ℝ) : EReal) := by
      simp only [fE, EReal.toReal_coe, h29, h30, ← EReal.coe_sub, ← EReal.coe_mul,
        EReal.coe_eq_coe_iff]
      dsimp [t]
      field_simp [hneg.ne]
      ring
    rw [hslope, ← qAsymptoticFun_def] at hmem
    rw [abs_of_neg hneg]
    exact (EReal.coe_lt_coe_iff.2 (by linarith)).trans_le hmem
  · exact absurd rfl hu
  · rw [abs_of_pos hpos]
    exact (EReal.coe_lt_coe_iff.2 (by linarith)).trans_le (hge_of_pos u hpos)

/-- Application of **Theorem 12** (`exists_and_isCompact_argmin`) to Example 13
(`AL-2026.tex:627-631`): `(argmin f).Nonempty ∧ IsCompact (argmin f)`. -/
theorem exists_and_isCompact_argmin_example13Fun :
    (argmin (fun x : ℝ ↦ (example13Fun x : EReal))).Nonempty ∧
      IsCompact (argmin (fun x : ℝ ↦ (example13Fun x : EReal))) := by
  let fE : ℝ → EReal := fun x ↦ (example13Fun x : EReal)
  let eE : ℝ → ℝ → EReal := fun x y ↦ ((2 * |x - y| : ℝ) : EReal)
  have hf_proper : TauCeti.IsProper fE :=
    TauCeti.isProper_iff.2 ⟨fun x ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩⟩
  have hcont : Continuous example13Fun := by
    unfold example13Fun example13Inner
    fun_prop
  have hf_lsc : LowerSemicontinuous fE := (EReal.continuous_coe_iff.2 hcont).lowerSemicontinuous
  have he_bif : IsRealErrorBifunction (fun x y : ℝ ↦ 2 * |x - y|) :=
    isRealErrorBifunction_iff.2 ⟨fun _ _ ↦ by positivity, fun x y ↦ by rw [abs_sub_comm]⟩
  have hf_eqcx : IsEQuasiconvex eE fE := by
    have h1 := (isRealEQuasiconvexOn_iff_isEQuasiconvex_indicator
      (K := Set.univ) (f := example13Fun) he_bif).1
      isRealEQuasiconvexOn_example13Fun
    simpa [fE, eE] using h1
  have he_usc : UpperSemicontinuous (Function.uncurry eE) := by
    have hcont_e : Continuous (fun p : ℝ × ℝ ↦ 2 * |p.1 - p.2|) := by fun_prop
    exact (EReal.continuous_coe_iff.2 hcont_e).upperSemicontinuous
  have he_hom : ∀ (lam : ℝ) (x y : ℝ), 0 ≤ lam →
      eE (lam • x) (lam • y) = (lam : EReal) * eE x y := by
    intro lam x y hlam
    simp only [eE, smul_eq_mul, ← EReal.coe_mul, EReal.coe_eq_coe_iff]
    have habs : |lam * x - lam * y| = lam * |x - y| := by
      rw [← mul_sub, abs_mul, abs_of_nonneg hlam]
    rw [habs]
    ring
  exact exists_and_isCompact_argmin hf_proper hf_lsc hf_eqcx he_usc he_hom
    (fun u hu ↦ by simpa [eE] using qAsymptoticFun_example13Fun_ge hu)

end Example13

/-! ### Proposition 14 Erratum Counterexample (`AL-2026.tex:652-679`) -/

section Proposition14Counterexample

/-- Counterexample to the un-repaired **Proposition 14** (`\label{suff:constraint}`,
`AL-2026.tex:652-658`): with `Ω = [0, ∞)` and `f(x) = min x 0`, `Ω` is closed and convex,
`f` is proper, lower semicontinuous, and `0`-quasiconvex on `ℝ` with `Ω ⊂ dom f = ℝ`, and
`Ω^∞ ∩ K_q(f, 0) = {0}`, yet `argminOn f Ω = [0, ∞)` is unbounded (hence not compact). -/
theorem prop14_counterexample_domain_subset :
    ∃ (Ω : Set ℝ) (f : ℝ → EReal) (e : ℝ → ℝ → EReal),
      IsClosed Ω ∧ Convex ℝ Ω ∧
      IsErrorBifunction e ∧ UpperSemicontinuous (Function.uncurry e) ∧
      (∀ (lam : ℝ) (x y : ℝ), 0 ≤ lam → e (lam • x) (lam • y) = (lam : EReal) * e x y) ∧
      TauCeti.IsProper f ∧ LowerSemicontinuous f ∧ IsEQuasiconvex e f ∧
      Ω ⊂ {x : ℝ | f x ≠ ⊤} ∧
      (asymptoticCone ℝ Ω) ∩ sublevelConeKq f e = {0} ∧
      ¬ IsCompact (argminOn f Ω) := by
  let Ω : Set ℝ := Set.Ici 0
  let f : ℝ → EReal := fun x ↦ ((min x 0 : ℝ) : EReal)
  let e : ℝ → ℝ → EReal := zeroErrorBifunction ℝ
  have h0Ω : (0 : ℝ) ∈ Ω := by simp [Ω]
  have hΩ_ne : Ω.Nonempty := ⟨0, h0Ω⟩
  have hf_proper : TauCeti.IsProper f :=
    TauCeti.isProper_iff.2 ⟨fun x ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩⟩
  have hf_lsc : LowerSemicontinuous f := by
    have hcont : Continuous (fun x : ℝ ↦ min x (0 : ℝ)) := by fun_prop
    exact (EReal.continuous_coe_iff.2 hcont).lowerSemicontinuous
  have hdom_univ : {x : ℝ | f x ≠ ⊤} = Set.univ := by
    ext x; simp [f]
  have hf_qcx : QuasiconvexOn ℝ {x : ℝ | f x ≠ ⊤} f := by
    refine quasiconvexOn_iff_le_max.2 ⟨by rw [hdom_univ]; exact convex_univ,
      fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [f]
    rcases le_total x y with hxy | hyx
    · rw [max_eq_right (EReal.coe_le_coe_iff.2 (min_le_min_right 0 hxy)), EReal.coe_le_coe_iff]
      have hcomb : a • x + b • y ≤ y := by
        have h1 : a * (x - y) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha (sub_nonpos.2 hxy)
        have h2 : a * x + b * y - y = a * (x - y) := by
          calc
            a * x + b * y - y = a * x + b * y - (a + b) * y := by rw [hab, one_mul]
            _ = a * (x - y) := by ring
        simp only [smul_eq_mul]; linarith
      exact min_le_min_right 0 hcomb
    · rw [max_eq_left (EReal.coe_le_coe_iff.2 (min_le_min_right 0 hyx)), EReal.coe_le_coe_iff]
      have hcomb : a • x + b • y ≤ x := by
        have h1 : b * (y - x) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb (sub_nonpos.2 hyx)
        have h2 : a * x + b * y - x = b * (y - x) := by
          calc
            a * x + b * y - x = a * x + b * y - (a + b) * x := by rw [hab, one_mul]
            _ = b * (y - x) := by ring
        simp only [smul_eq_mul]; linarith
      exact min_le_min_right 0 hcomb
  have hf_eqcx : IsEQuasiconvex e f :=
    QuasiconvexOn.isEQuasiconvex hf_qcx isErrorBifunction_zero
      (fun _ _ _ _ ↦ by simp [e, zeroErrorBifunction_apply])
  have he_usc : UpperSemicontinuous (Function.uncurry e) := by
    have hconst : Function.uncurry e = fun _ : ℝ × ℝ ↦ (0 : EReal) := by
      ext p; exact zeroErrorBifunction_apply p.1 p.2
    rw [hconst]
    exact upperSemicontinuous_const
  have hinter : (asymptoticCone ℝ Ω) ∩ sublevelConeKq f e = {0} := by
    ext u
    simp only [mem_inter_iff, mem_sublevelConeKq_iff, mem_singleton_iff, e,
      zeroErrorBifunction_apply]
    constructor
    · rintro ⟨hu_cone, hq_le⟩
      have hu_rec : u ∈ Set.recessionCone ℝ Ω := by
        rw [← (convex_Ici (0 : ℝ)).recessionCone_eq_asymptoticCone isClosed_Ici hΩ_ne] at hu_cone
        exact hu_cone
      have hu_nonneg : 0 ≤ u := by
        have h1 := (Set.mem_recessionCone.1 hu_rec) (x := 0) h0Ω (t := 1) zero_le_one
        simpa [Ω, smul_eq_mul] using h1
      rcases eq_or_lt_of_le hu_nonneg with rfl | hu_pos
      · rfl
      · exfalso
        set t : ℝ := 1 / u
        have ht_pos : 0 < t := by positivity
        have hmem := TauCeti.mul_sub_toReal_le_recessionFun (f := f) (x := -1) (d := u)
          (EReal.coe_ne_top _) (EReal.coe_ne_bot _) ht_pos
        have harg : (-1 : ℝ) + t • u = 0 := by
          simp only [smul_eq_mul, t]; field_simp [hu_pos.ne']; ring
        have hslope : ((t⁻¹ : ℝ) : EReal) * (f (-1 + t • u) - (f (-1)).toReal) = (u : EReal) := by
          rw [harg]
          simp only [f, EReal.toReal_coe, min_self,
            min_eq_left (by norm_num : (-1 : ℝ) ≤ 0), ← EReal.coe_sub, ← EReal.coe_mul,
            EReal.coe_eq_coe_iff]
          dsimp [t]
          field_simp [hu_pos.ne']
          ring
        rw [hslope, ← qAsymptoticFun_def] at hmem
        have hle := hmem.trans hq_le
        rw [← EReal.coe_zero, EReal.coe_le_coe_iff] at hle
        linarith
    · rintro rfl
      refine ⟨(convex_Ici (0 : ℝ)).recessionCone_eq_asymptoticCone isClosed_Ici hΩ_ne ▸
        zero_mem _, ?_⟩
      rw [qAsymptoticFun_eq_sSup_dom]
      refine sSup_le ?_
      rintro q ⟨x, _, _, t, ht, rfl⟩
      simp [f]
  have hargmin_eq : argminOn f Ω = Set.Ici 0 := by
    ext x
    simp only [mem_argminOn_iff, isGlobalMinOn_iff, Ω, mem_Ici, f, EReal.coe_le_coe_iff]
    constructor
    · exact fun h ↦ h.1
    · intro hx
      refine ⟨hx, fun y hy ↦ ?_⟩
      rw [min_eq_right hx, min_eq_right hy]
  refine ⟨Ω, f, e, isClosed_Ici, convex_Ici 0, isErrorBifunction_zero, he_usc,
    fun lam _ _ _ ↦ by simp [e, zeroErrorBifunction_apply],
    hf_proper, hf_lsc, hf_eqcx,
    ⟨fun _ _ ↦ EReal.coe_ne_top _, fun hsub ↦ by
      have : (-1 : ℝ) ∈ Ω := hsub (by simp [f])
      norm_num [Ω] at this⟩,
    hinter, fun hcomp ↦ ?_⟩
  rw [hargmin_eq] at hcomp
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hcomp.isBounded
  have hle := hR (max R 0 + 1) (le_trans (le_max_right R 0) (by linarith))
  rw [Real.norm_eq_abs, abs_of_pos (by positivity)] at hle
  linarith [le_max_left R 0]

end Proposition14Counterexample

end Papers.arxiv_2602_12455
