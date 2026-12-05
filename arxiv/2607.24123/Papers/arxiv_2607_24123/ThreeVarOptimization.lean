module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zamina E. Guliyeva, Narmin N. Aliyeva,
   Yagub N. Aliyev, "Optimal bounds for the ratio of differences of quadratic, arithmetic, and
   harmonic means", arXiv:2607.24123, https://arxiv.org/abs/2607.24123. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Three-Variable Symmetric Optimization

This module formalizes the Cauchy–Maclaurin three-variable symmetric optimization argument for
positive real triples `(x, y, z)` with fixed sum `x + y + z = β` and fixed reciprocal sum
`x⁻¹ + y⁻¹ + z⁻¹ = α`, proved under standard Lean axioms.

## Main declarations

- `threeVarKappa`, `threeVarKappaStar`: Auxiliary quadratic polynomials governing the domain of
  the curve parametrization and the ordering `x ≤ y ≤ z`.
- `threeVarMinRoot`, `threeVarMaxRoot`: The two roots of `threeVarKappaStar` bounding the
  middle coordinate `y`.
- `threeVarParamX`, `threeVarParamZ`, `threeVarProfile`: Explicit parametrization of the outer
  coordinates `x, z` and the sum of squares `x ^ 2 + y ^ 2 + z ^ 2` as functions of `y = t`.
- `hasDerivAt_threeVarProfile`, `threeVarProfile_deriv_eq`, `strictAntiOn_threeVarProfile`:
  Differentiation and strict antitonicity of the sum-of-squares profile on
  `[threeVarMinRoot α β, threeVarMaxRoot α β]`.
- `three_var_sum_sq_strictAnti`, `three_var_sum_sq_max_min`: Strict antitonicity of
  `x ^ 2 + y ^ 2 + z ^ 2` with respect to the middle coordinate `y` and characterization of the
  global extrema at `x = y < z` (maximum) and `x < y = z` (minimum).
- `exists_three_var_eq_pair_gt`, `exists_three_var_eq_pair_lt`: Perturbation lemmas coalescing two
  of three positive coordinates while preserving `x + y + z` and `x⁻¹ + y⁻¹ + z⁻¹`.

## Source correspondence

- Formalizes Lemma 2.2 of `sn-article.tex` (lines 238–291),
  including the explicit derivative formula and the two-equal-variables reduction used in
  Section 3 (line 323).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_24123

/-! ### Parametric Quadratics and Sum-of-Squares Profile -/

/-- The outer quadratic polynomial `α t ^ 2 - (β α - 3) t + β` whose nonpositivity characterizes
the real curve `x + y + z = β`, `x⁻¹ + y⁻¹ + z⁻¹ = α` at `y = t`. -/
def threeVarKappa (α β t : ℝ) : ℝ :=
  α * t ^ 2 - (β * α - 3) * t + β

/-- The inner quadratic polynomial `2 α t ^ 2 - (β α + 3) t + 2 β` whose nonpositivity
characterizes the ordered branch `x ≤ y ≤ z` at `y = t`. -/
def threeVarKappaStar (α β t : ℝ) : ℝ :=
  2 * α * t ^ 2 - (β * α + 3) * t + 2 * β

/-- The smaller root of `threeVarKappaStar α β`. -/
noncomputable def threeVarMinRoot (α β : ℝ) : ℝ :=
  (α * β + 3 - Real.sqrt ((α * β - 9) * (α * β - 1))) / (4 * α)

/-- The larger root of `threeVarKappaStar α β`. -/
noncomputable def threeVarMaxRoot (α β : ℝ) : ℝ :=
  (α * β + 3 + Real.sqrt ((α * β - 9) * (α * β - 1))) / (4 * α)

/-- The smaller outer coordinate `x` as a function of the middle coordinate `t`. -/
noncomputable def threeVarParamX (α β t : ℝ) : ℝ :=
  (β - t - Real.sqrt ((β - t) ^ 2 - 4 * t * (β - t) / (α * t - 1))) / 2

/-- The larger outer coordinate `z` as a function of the middle coordinate `t`. -/
noncomputable def threeVarParamZ (α β t : ℝ) : ℝ :=
  (β - t + Real.sqrt ((β - t) ^ 2 - 4 * t * (β - t) / (α * t - 1))) / 2

/-- The sum of squares `x ^ 2 + t ^ 2 + z ^ 2` along the constraint curve at `y = t`. -/
noncomputable def threeVarProfile (α β t : ℝ) : ℝ :=
  2 * t ^ 2 - 2 * β * t + β ^ 2 - 2 * t * (β - t) / (α * t - 1)

/-! ### Quadratic Roots and Ordering Intervals -/

/-- For `0 < α` and `9 < α * β`, `threeVarKappa α β t < threeVarKappaStar α β t` for all `t`. -/
theorem threeVarKappa_lt_threeVarKappaStar {α β : ℝ} (hα : 0 < α) (hαβ : 9 < α * β) (t : ℝ) :
    threeVarKappa α β t < threeVarKappaStar α β t := by
  unfold threeVarKappa threeVarKappaStar
  have hsq : 0 ≤ α * (t - 3 / α) ^ 2 := by positivity
  have hrem : 0 < (α * β - 9) / α := div_pos (by linarith) hα
  have hid :
      2 * α * t ^ 2 - (β * α + 3) * t + 2 * β - (α * t ^ 2 - (β * α - 3) * t + β) =
        α * (t - 3 / α) ^ 2 + (α * β - 9) / α := by
    field_simp [hα.ne']
    ring
  linarith

private lemma threeVarDiscStar_nonneg {α β : ℝ} (hαβ : 9 < α * β) :
    0 ≤ (α * β - 9) * (α * β - 1) := by
  have h1 : 0 < α * β - 9 := by linarith
  have h2 : 0 < α * β - 1 := by linarith
  positivity

private lemma threeVarKappaStar_factor {α β : ℝ} (hα : α ≠ 0) (hαβ : 9 < α * β) (t : ℝ) :
    threeVarKappaStar α β t =
      2 * α * (t - threeVarMinRoot α β) * (t - threeVarMaxRoot α β) := by
  unfold threeVarKappaStar threeVarMinRoot threeVarMaxRoot
  have hsq :
      Real.sqrt ((α * β - 9) * (α * β - 1)) ^ 2 = (α * β - 9) * (α * β - 1) :=
    Real.sq_sqrt (threeVarDiscStar_nonneg hαβ)
  have h4 : 4 * α ≠ 0 := mul_ne_zero (by norm_num) hα
  apply mul_right_cancel₀ (pow_ne_zero 2 h4)
  have hid :
      2 * α * (t - (α * β + 3 - Real.sqrt ((α * β - 9) * (α * β - 1))) / (4 * α)) *
          (t - (α * β + 3 + Real.sqrt ((α * β - 9) * (α * β - 1))) / (4 * α)) * (4 * α) ^ 2 =
        2 * α * (4 * α * t - (α * β + 3 - Real.sqrt ((α * β - 9) * (α * β - 1)))) *
          (4 * α * t - (α * β + 3 + Real.sqrt ((α * β - 9) * (α * β - 1)))) := by
    field_simp [h4]
  rw [hid]
  linear_combination 2 * α * hsq

/-- For `0 < α` and `9 < α * β`, the smaller root satisfies `1 / α < threeVarMinRoot α β`. -/
theorem one_div_lt_threeVarMinRoot {α β : ℝ} (hα : 0 < α) (hαβ : 9 < α * β) :
    1 / α < threeVarMinRoot α β := by
  unfold threeVarMinRoot
  set s := Real.sqrt ((α * β - 9) * (α * β - 1))
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = (α * β - 9) * (α * β - 1) := Real.sq_sqrt (threeVarDiscStar_nonneg hαβ)
  have hp1 : 0 < α * β - 1 := by linarith
  have hs_lt : s < α * β - 1 := by nlinarith
  have hnum : 4 < α * β + 3 - s := by linarith
  rw [div_lt_div_iff₀ hα (by positivity)]
  nlinarith

/-- For `0 < α` and `9 < α * β`, the smaller root satisfies `threeVarMinRoot α β < β / 3`. -/
theorem threeVarMinRoot_lt_third {α β : ℝ} (hα : 0 < α) (hαβ : 9 < α * β) :
    threeVarMinRoot α β < β / 3 := by
  unfold threeVarMinRoot
  have hs_pos : 0 < Real.sqrt ((α * β - 9) * (α * β - 1)) := by
    refine Real.sqrt_pos.mpr ?_
    have h1 : 0 < α * β - 9 := by linarith
    have h2 : 0 < α * β - 1 := by linarith
    positivity
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- For `0 < α` and `9 < α * β`, the larger root satisfies `β / 3 < threeVarMaxRoot α β`. -/
theorem third_lt_threeVarMaxRoot {α β : ℝ} (hα : 0 < α) (hαβ : 9 < α * β) :
    β / 3 < threeVarMaxRoot α β := by
  unfold threeVarMaxRoot
  set s := Real.sqrt ((α * β - 9) * (α * β - 1))
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = (α * β - 9) * (α * β - 1) := Real.sq_sqrt (threeVarDiscStar_nonneg hαβ)
  have hp9 : 0 < α * β - 9 := by linarith
  have hs_gt : α * β - 9 < 3 * s := by nlinarith
  rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
  linarith

/-- For `0 < α` and `9 < α * β`, the larger root satisfies `threeVarMaxRoot α β < β`. -/
theorem threeVarMaxRoot_lt {α β : ℝ} (hα : 0 < α) (hαβ : 9 < α * β) :
    threeVarMaxRoot α β < β := by
  unfold threeVarMaxRoot
  set s := Real.sqrt ((α * β - 9) * (α * β - 1))
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = (α * β - 9) * (α * β - 1) := Real.sq_sqrt (threeVarDiscStar_nonneg hαβ)
  have hp1 : 0 < α * β - 1 := by linarith
  have hs_lt : s < 3 * (α * β - 1) := by nlinarith
  rw [div_lt_iff₀ (by positivity)]
  linarith

/-- For `0 < α` and `9 < α * β`, `threeVarMinRoot α β < threeVarMaxRoot α β`. -/
theorem threeVarMinRoot_lt_threeVarMaxRoot {α β : ℝ} (hα : 0 < α) (hαβ : 9 < α * β) :
    threeVarMinRoot α β < threeVarMaxRoot α β :=
  lt_trans (threeVarMinRoot_lt_third hα hαβ) (third_lt_threeVarMaxRoot hα hαβ)

/-- `threeVarKappaStar α β t ≤ 0` holds if and only if `t` lies in
`[threeVarMinRoot α β, threeVarMaxRoot α β]`. -/
theorem threeVarKappaStar_nonpos_iff {α β : ℝ} (hα : 0 < α) (hαβ : 9 < α * β) (t : ℝ) :
    threeVarKappaStar α β t ≤ 0 ↔ t ∈ Set.Icc (threeVarMinRoot α β) (threeVarMaxRoot α β) := by
  rw [threeVarKappaStar_factor hα.ne' hαβ t, Set.mem_Icc]
  have hlt : threeVarMinRoot α β < threeVarMaxRoot α β := threeVarMinRoot_lt_threeVarMaxRoot hα hαβ
  constructor
  · intro h
    have hprod : (t - threeVarMinRoot α β) * (t - threeVarMaxRoot α β) ≤ 0 := by nlinarith
    constructor
    · by_contra ht
      push Not at ht
      have : 0 < (t - threeVarMinRoot α β) * (t - threeVarMaxRoot α β) :=
        mul_pos_of_neg_of_neg (by linarith) (by linarith)
      linarith
    · by_contra ht
      push Not at ht
      have : 0 < (t - threeVarMinRoot α β) * (t - threeVarMaxRoot α β) :=
        mul_pos (by linarith) (by linarith)
      linarith
  · rintro ⟨h1, h2⟩
    have hprod : (t - threeVarMinRoot α β) * (t - threeVarMaxRoot α β) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    nlinarith

/-- On `[threeVarMinRoot α β, threeVarMaxRoot α β]`, `threeVarKappa α β t` is strictly negative. -/
theorem threeVarKappa_neg_of_mem_Icc {α β t : ℝ} (hα : 0 < α) (hαβ : 9 < α * β)
    (ht : t ∈ Set.Icc (threeVarMinRoot α β) (threeVarMaxRoot α β)) :
    threeVarKappa α β t < 0 :=
  lt_of_lt_of_le (threeVarKappa_lt_threeVarKappaStar hα hαβ t)
    ((threeVarKappaStar_nonpos_iff hα hαβ t).mpr ht)

/-- On `[threeVarMinRoot α β, threeVarMaxRoot α β]`, `1 < α * t`. -/
theorem one_lt_mul_of_mem_Icc {α β t : ℝ} (hα : 0 < α) (hαβ : 9 < α * β)
    (ht : t ∈ Set.Icc (threeVarMinRoot α β) (threeVarMaxRoot α β)) :
    1 < α * t := by
  have h1 : 1 / α < t := lt_of_lt_of_le (one_div_lt_threeVarMinRoot hα hαβ) ht.1
  have h2 : α * (1 / α) < α * t := mul_lt_mul_of_pos_left h1 hα
  simpa [mul_inv_cancel₀ hα.ne'] using h2

/-- On `[threeVarMinRoot α β, threeVarMaxRoot α β]`, `t < β`. -/
theorem lt_of_mem_Icc {α β t : ℝ} (hα : 0 < α) (hαβ : 9 < α * β)
    (ht : t ∈ Set.Icc (threeVarMinRoot α β) (threeVarMaxRoot α β)) :
    t < β :=
  lt_of_le_of_lt ht.2 (threeVarMaxRoot_lt hα hαβ)

/-! ### Curve Parametrization and Converse Characterization -/

private lemma threeVarDisc_eq {α β t : ℝ} (hαt : α * t - 1 ≠ 0) :
    (β - t) ^ 2 - 4 * t * (β - t) / (α * t - 1) =
      (β - t) * (-threeVarKappa α β t) / (α * t - 1) := by
  refine (eq_div_iff hαt).mpr ?_
  rw [sub_mul, div_mul_cancel₀ _ hαt]
  unfold threeVarKappa
  ring

private lemma threeVarDisc_sub_sq_eq {α β t : ℝ} (hαt : α * t - 1 ≠ 0) :
    (β - t) ^ 2 - 4 * t * (β - t) / (α * t - 1) - (β - 3 * t) ^ 2 =
      4 * t * (-threeVarKappaStar α β t) / (α * t - 1) := by
  refine (eq_div_iff hαt).mpr ?_
  rw [sub_mul, sub_mul, div_mul_cancel₀ _ hαt]
  unfold threeVarKappaStar
  ring

private lemma threeVarDisc_pos {α β t : ℝ} (hα : 0 < α) (hαβ : 9 < α * β)
    (ht : t ∈ Set.Icc (threeVarMinRoot α β) (threeVarMaxRoot α β)) :
    0 < (β - t) ^ 2 - 4 * t * (β - t) / (α * t - 1) := by
  have hαt : 0 < α * t - 1 := by linarith [one_lt_mul_of_mem_Icc hα hαβ ht]
  have hβt : 0 < β - t := by linarith [lt_of_mem_Icc hα hαβ ht]
  have hk : threeVarKappa α β t < 0 := threeVarKappa_neg_of_mem_Icc hα hαβ ht
  rw [threeVarDisc_eq hαt.ne']
  exact div_pos (mul_pos hβt (by linarith)) hαt

/-- Every `t ∈ [threeVarMinRoot α β, threeVarMaxRoot α β]` yields a positive ordered triple
`(threeVarParamX α β t, t, threeVarParamZ α β t)` on the constraint curve with sum of squares
equal to `threeVarProfile α β t`. -/
theorem threeVarParam_props {α β t : ℝ} (hα : 0 < α) (hαβ : 9 < α * β)
    (ht : t ∈ Set.Icc (threeVarMinRoot α β) (threeVarMaxRoot α β)) :
    0 < threeVarParamX α β t ∧
      threeVarParamX α β t ≤ t ∧
      t ≤ threeVarParamZ α β t ∧
      threeVarParamX α β t < threeVarParamZ α β t ∧
      threeVarParamX α β t + t + threeVarParamZ α β t = β ∧
      (threeVarParamX α β t)⁻¹ + t⁻¹ + (threeVarParamZ α β t)⁻¹ = α ∧
      (threeVarParamX α β t) ^ 2 + t ^ 2 + (threeVarParamZ α β t) ^ 2 = threeVarProfile α β t := by
  have hαt : 0 < α * t - 1 := by linarith [one_lt_mul_of_mem_Icc hα hαβ ht]
  have ht_pos : 0 < t := pos_of_mul_pos_right (by linarith : 0 < α * t) hα.le
  have hβt : 0 < β - t := by linarith [lt_of_mem_Icc hα hαβ ht]
  have hks : threeVarKappaStar α β t ≤ 0 := (threeVarKappaStar_nonpos_iff hα hαβ t).mpr ht
  set D := (β - t) ^ 2 - 4 * t * (β - t) / (α * t - 1)
  have hD_pos : 0 < D := threeVarDisc_pos hα hαβ ht
  have hD_lt : D < (β - t) ^ 2 := by
    have hfrac : 0 < 4 * t * (β - t) / (α * t - 1) := div_pos (by positivity) hαt
    dsimp [D]
    linarith
  set s := Real.sqrt D
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hD_pos
  have hs_sq : s ^ 2 = D := Real.sq_sqrt hD_pos.le
  have hs_lt : s < β - t := by nlinarith
  have hdiff_le : (β - 3 * t) ^ 2 ≤ D := by
    have hge : 0 ≤ D - (β - 3 * t) ^ 2 := by
      dsimp [D]
      rw [threeVarDisc_sub_sq_eq hαt.ne']
      exact div_nonneg (mul_nonneg (by positivity) (by linarith)) hαt.le
    linarith
  have habs_le : |β - 3 * t| ≤ s := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hdiff_le
  have h_le1 : β - 3 * t ≤ s := (abs_le.mp habs_le).2
  have h_le2 : -(β - 3 * t) ≤ s := by linarith [(abs_le.mp habs_le).1]
  have hx_def : threeVarParamX α β t = (β - t - s) / 2 := rfl
  have hz_def : threeVarParamZ α β t = (β - t + s) / 2 := rfl
  have hsum : threeVarParamX α β t + t + threeVarParamZ α β t = β := by
    rw [hx_def, hz_def]; ring
  have hprod : threeVarParamX α β t * threeVarParamZ α β t = t * (β - t) / (α * t - 1) := by
    rw [hx_def, hz_def]
    have : ((β - t - s) / 2) * ((β - t + s) / 2) = ((β - t) ^ 2 - s ^ 2) / 4 := by ring
    rw [this, hs_sq]
    dsimp [D]
    ring
  have hx_pos : 0 < threeVarParamX α β t := by rw [hx_def]; linarith
  have hz_pos : 0 < threeVarParamZ α β t := by rw [hz_def]; linarith
  have hrecip : (threeVarParamX α β t)⁻¹ + t⁻¹ + (threeVarParamZ α β t)⁻¹ = α := by
    have hxz : threeVarParamX α β t + threeVarParamZ α β t = β - t := by linarith
    have h1 :
        (threeVarParamX α β t)⁻¹ + (threeVarParamZ α β t)⁻¹ =
          (threeVarParamX α β t + threeVarParamZ α β t) /
            (threeVarParamX α β t * threeVarParamZ α β t) := by
      field_simp [hx_pos.ne', hz_pos.ne']
      ring
    rw [add_right_comm, h1, hxz, hprod]
    field_simp [ht_pos.ne', hβt.ne', hαt.ne']
    ring
  have hsq_sum :
      (threeVarParamX α β t) ^ 2 + t ^ 2 + (threeVarParamZ α β t) ^ 2 = threeVarProfile α β t := by
    rw [hx_def, hz_def]
    unfold threeVarProfile
    have h1 :
        ((β - t - s) / 2) ^ 2 + t ^ 2 + ((β - t + s) / 2) ^ 2 =
          ((β - t) ^ 2 + s ^ 2) / 2 + t ^ 2 := by ring
    rw [h1, hs_sq]
    dsimp [D]
    ring
  refine ⟨hx_pos, ?_, ?_, ?_, hsum, hrecip, hsq_sum⟩
  · rw [hx_def]; linarith
  · rw [hz_def]; linarith
  · rw [hx_def, hz_def]; linarith

/-- On `[threeVarMinRoot α β, threeVarMaxRoot α β]`, `threeVarParamX α β t = t` holds if and only
if `t = threeVarMinRoot α β`. -/
theorem threeVarParamX_eq_iff {α β t : ℝ} (hα : 0 < α) (hαβ : 9 < α * β)
    (ht : t ∈ Set.Icc (threeVarMinRoot α β) (threeVarMaxRoot α β)) :
    threeVarParamX α β t = t ↔ t = threeVarMinRoot α β := by
  have hαt : 0 < α * t - 1 := by linarith [one_lt_mul_of_mem_Icc hα hαβ ht]
  have ht_pos : 0 < t := pos_of_mul_pos_right (by linarith : 0 < α * t) hα.le
  set D := (β - t) ^ 2 - 4 * t * (β - t) / (α * t - 1)
  have hD_pos : 0 < D := threeVarDisc_pos hα hαβ ht
  have hs_sq : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD_pos.le
  constructor
  · intro hxt
    have h1 : Real.sqrt D = β - 3 * t := by
      unfold threeVarParamX at hxt
      change (β - t - Real.sqrt D) / 2 = t at hxt
      linarith
    have h2 : D - (β - 3 * t) ^ 2 = 0 := by rw [← hs_sq, h1]; ring
    have h3 : 4 * t * (-threeVarKappaStar α β t) / (α * t - 1) = 0 := by
      rw [← threeVarDisc_sub_sq_eq hαt.ne']; exact h2
    have hks0 : threeVarKappaStar α β t = 0 := by
      have hnum : 4 * t * (-threeVarKappaStar α β t) = 0 :=
        (div_eq_zero_iff.mp h3).resolve_right hαt.ne'
      nlinarith
    rw [threeVarKappaStar_factor hα.ne' hαβ t] at hks0
    rcases mul_eq_zero.mp hks0 with hleft | hmax
    · rcases mul_eq_zero.mp hleft with h2α | hmin
      · linarith
      · exact sub_eq_zero.mp hmin
    · exfalso
      have ht_eq : t = threeVarMaxRoot α β := sub_eq_zero.mp hmax
      have ht_gt : β / 3 < t := ht_eq ▸ third_lt_threeVarMaxRoot hα hαβ
      have hs_pos : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD_pos
      linarith
  · intro ht_eq
    subst ht_eq
    have hks0 : threeVarKappaStar α β (threeVarMinRoot α β) = 0 := by
      rw [threeVarKappaStar_factor hα.ne' hαβ]; ring
    have h2 : D - (β - 3 * threeVarMinRoot α β) ^ 2 = 0 := by
      dsimp [D]
      rw [threeVarDisc_sub_sq_eq hαt.ne', hks0]
      ring
    have hlt3 : β - 3 * threeVarMinRoot α β > 0 := by
      linarith [threeVarMinRoot_lt_third hα hαβ]
    have h1 : Real.sqrt D = β - 3 * threeVarMinRoot α β := by
      have hs_nonneg : 0 ≤ Real.sqrt D := Real.sqrt_nonneg _
      nlinarith
    unfold threeVarParamX
    change (β - threeVarMinRoot α β - Real.sqrt D) / 2 = threeVarMinRoot α β
    linarith

/-- On `[threeVarMinRoot α β, threeVarMaxRoot α β]`, `t = threeVarParamZ α β t` holds if and only
if `t = threeVarMaxRoot α β`. -/
theorem threeVarParamZ_eq_iff {α β t : ℝ} (hα : 0 < α) (hαβ : 9 < α * β)
    (ht : t ∈ Set.Icc (threeVarMinRoot α β) (threeVarMaxRoot α β)) :
    t = threeVarParamZ α β t ↔ t = threeVarMaxRoot α β := by
  have hαt : 0 < α * t - 1 := by linarith [one_lt_mul_of_mem_Icc hα hαβ ht]
  have ht_pos : 0 < t := pos_of_mul_pos_right (by linarith : 0 < α * t) hα.le
  set D := (β - t) ^ 2 - 4 * t * (β - t) / (α * t - 1)
  have hD_pos : 0 < D := threeVarDisc_pos hα hαβ ht
  have hs_sq : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD_pos.le
  constructor
  · intro htz
    have h1 : Real.sqrt D = 3 * t - β := by
      unfold threeVarParamZ at htz
      change t = (β - t + Real.sqrt D) / 2 at htz
      linarith
    have h2 : D - (β - 3 * t) ^ 2 = 0 := by rw [← hs_sq, h1]; ring
    have h3 : 4 * t * (-threeVarKappaStar α β t) / (α * t - 1) = 0 := by
      rw [← threeVarDisc_sub_sq_eq hαt.ne']; exact h2
    have hks0 : threeVarKappaStar α β t = 0 := by
      have hnum : 4 * t * (-threeVarKappaStar α β t) = 0 :=
        (div_eq_zero_iff.mp h3).resolve_right hαt.ne'
      nlinarith
    rw [threeVarKappaStar_factor hα.ne' hαβ t] at hks0
    rcases mul_eq_zero.mp hks0 with hleft | hmax
    · rcases mul_eq_zero.mp hleft with h2α | hmin
      · linarith
      · exfalso
        have ht_eq : t = threeVarMinRoot α β := sub_eq_zero.mp hmin
        have ht_lt : t < β / 3 := ht_eq ▸ threeVarMinRoot_lt_third hα hαβ
        have hs_pos : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD_pos
        linarith
    · exact sub_eq_zero.mp hmax
  · intro ht_eq
    subst ht_eq
    have hks0 : threeVarKappaStar α β (threeVarMaxRoot α β) = 0 := by
      rw [threeVarKappaStar_factor hα.ne' hαβ]; ring
    have h2 : D - (β - 3 * threeVarMaxRoot α β) ^ 2 = 0 := by
      dsimp [D]
      rw [threeVarDisc_sub_sq_eq hαt.ne', hks0]
      ring
    have hgt3 : 3 * threeVarMaxRoot α β - β > 0 := by
      linarith [third_lt_threeVarMaxRoot hα hαβ]
    have h1 : Real.sqrt D = 3 * threeVarMaxRoot α β - β := by
      have hs_nonneg : 0 ≤ Real.sqrt D := Real.sqrt_nonneg _
      nlinarith
    unfold threeVarParamZ
    change threeVarMaxRoot α β = (β - threeVarMaxRoot α β + Real.sqrt D) / 2
    linarith

/-- For any positive triple `x ≤ y ≤ z` with `x < z`, the reciprocal sum `α = x⁻¹ + y⁻¹ + z⁻¹`
and sum `β = x + y + z` satisfy `0 < α`, `0 < β`, and `9 < α * β`. -/
theorem threeVar_params_pos_and_gt_nine {x y z : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hyz : y ≤ z)
    (hxz : x < z) :
    0 < x⁻¹ + y⁻¹ + z⁻¹ ∧ 0 < x + y + z ∧ 9 < (x⁻¹ + y⁻¹ + z⁻¹) * (x + y + z) := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  have hz : 0 < z := lt_of_lt_of_le hy hyz
  refine ⟨by positivity, by positivity, ?_⟩
  have h1 : 0 ≤ (x - y) ^ 2 / (x * y) := by positivity
  have h2 : 0 ≤ (y - z) ^ 2 / (y * z) := by positivity
  have h3 : 0 < (z - x) ^ 2 / (z * x) := div_pos (sq_pos_of_pos (by linarith)) (by positivity)
  have hid :
      (x⁻¹ + y⁻¹ + z⁻¹) * (x + y + z) - 9 =
        (x - y) ^ 2 / (x * y) + (y - z) ^ 2 / (y * z) + (z - x) ^ 2 / (z * x) := by
    field_simp [hx.ne', hy.ne', hz.ne']
    ring
  linarith

/-- Conversely, any positive ordered triple `x ≤ y ≤ z` with `x < z` lies on the curve
parametrized at `y ∈ [threeVarMinRoot α β, threeVarMaxRoot α β]`. -/
theorem threeVar_mem_Icc_and_param_eq {x y z : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hyz : y ≤ z)
    (hxz : x < z) :
    let β := x + y + z
    let α := x⁻¹ + y⁻¹ + z⁻¹
    y ∈ Set.Icc (threeVarMinRoot α β) (threeVarMaxRoot α β) ∧
      x = threeVarParamX α β y ∧
      z = threeVarParamZ α β y ∧
      x ^ 2 + y ^ 2 + z ^ 2 = threeVarProfile α β y := by
  dsimp only
  set β := x + y + z
  set α := x⁻¹ + y⁻¹ + z⁻¹
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  have hz : 0 < z := lt_of_lt_of_le hy hyz
  have hxz_pos : 0 < x + z := by positivity
  obtain ⟨hα, _, hαβ⟩ := threeVar_params_pos_and_gt_nine hx hxy hyz hxz
  have hαy_eq : α * y - 1 = y * (x + z) / (x * z) := by
    dsimp [α]; field_simp [hx.ne', hy.ne', hz.ne']; ring
  have hαy : 0 < α * y - 1 := by
    rw [hαy_eq]; positivity
  have hβy_eq : β - y = x + z := by dsimp [β]; ring
  have hquot_eq : y * (β - y) / (α * y - 1) = x * z := by
    rw [hβy_eq, hαy_eq]
    field_simp [hy.ne', hxz_pos.ne']
  have hdisc : (β - y) ^ 2 - 4 * y * (β - y) / (α * y - 1) = (z - x) ^ 2 := by
    have h4 : 4 * y * (β - y) / (α * y - 1) = 4 * (y * (β - y) / (α * y - 1)) := by ring
    rw [h4, hquot_eq, hβy_eq]
    ring
  have hsqrt : Real.sqrt ((β - y) ^ 2 - 4 * y * (β - y) / (α * y - 1)) = z - x := by
    rw [hdisc, Real.sqrt_sq (by linarith)]
  have hx_eq : x = threeVarParamX α β y := by
    unfold threeVarParamX
    rw [hsqrt]
    dsimp [β]
    ring
  have hz_eq : z = threeVarParamZ α β y := by
    unfold threeVarParamZ
    rw [hsqrt]
    dsimp [β]
    ring
  have hks : threeVarKappaStar α β y ≤ 0 := by
    have h1 : 4 * y * (-threeVarKappaStar α β y) / (α * y - 1) = (z - x) ^ 2 - (β - 3 * y) ^ 2 := by
      rw [← threeVarDisc_sub_sq_eq hαy.ne', hdisc]
    have h2 : 0 ≤ (z - x) ^ 2 - (β - 3 * y) ^ 2 := by
      have hid : (z - x) ^ 2 - (β - 3 * y) ^ 2 = 4 * (y - x) * (z - y) := by
        dsimp [β]; ring
      rw [hid]
      nlinarith
    have h3 : 0 ≤ 4 * y * (-threeVarKappaStar α β y) / (α * y - 1) := by linarith
    have h4 : 0 ≤ 4 * y * (-threeVarKappaStar α β y) :=
      (div_nonneg_iff.mp h3).elim (fun h => h.1) (fun h => by linarith)
    nlinarith
  have hprof : x ^ 2 + y ^ 2 + z ^ 2 = threeVarProfile α β y := by
    unfold threeVarProfile
    have h2 : 2 * y * (β - y) / (α * y - 1) = 2 * (y * (β - y) / (α * y - 1)) := by ring
    rw [h2, hquot_eq]
    dsimp [β]
    ring
  exact ⟨(threeVarKappaStar_nonpos_iff hα hαβ y).mp hks, hx_eq, hz_eq, hprof⟩

/-! ### Derivative and Strict Monotonicity of the Profile -/

/-- Derivative of `threeVarProfile α β` at any `t` with `α * t ≠ 1`. -/
theorem hasDerivAt_threeVarProfile {α β t : ℝ} (hαt : α * t ≠ 1) :
    HasDerivAt (threeVarProfile α β)
      (4 * t - 2 * β - 2 * (-α * t ^ 2 + 2 * t - β) / (α * t - 1) ^ 2) t := by
  have hden : α * t - 1 ≠ 0 := sub_ne_zero.mpr hαt
  have hnum : HasDerivAt (fun s => 2 * s * (β - s)) (2 * (β - t) + 2 * t * (-1)) t := by
    have h1 : HasDerivAt (fun s => 2 * s) (2 * 1) t := (hasDerivAt_id t).const_mul 2
    have h2 : HasDerivAt (fun s => β - s) (0 - 1) t :=
      (hasDerivAt_const t β).fun_sub (hasDerivAt_id t)
    simpa using h1.fun_mul h2
  have hden_d : HasDerivAt (fun s => α * s - 1) α t := by
    simpa using ((hasDerivAt_id t).const_mul α).sub_const 1
  have hquot :
      HasDerivAt (fun s => 2 * s * (β - s) / (α * s - 1))
        (((2 * (β - t) + 2 * t * (-1)) * (α * t - 1) - 2 * t * (β - t) * α) / (α * t - 1) ^ 2) t :=
    hnum.div hden_d hden
  have hpoly : HasDerivAt (fun s => 2 * s ^ 2 - 2 * β * s + β ^ 2) (4 * t - 2 * β) t := by
    have h1 : HasDerivAt (fun s => 2 * s ^ 2) (2 * (2 * t ^ (2 - 1))) t :=
      (hasDerivAt_pow 2 t).const_mul 2
    have h2 : HasDerivAt (fun s => 2 * β * s) (2 * β) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * β)
    convert (h1.fun_sub h2).add_const (β ^ 2) using 1
    ring
  have hsub := hpoly.fun_sub hquot
  unfold threeVarProfile
  convert hsub using 1
  apply mul_right_cancel₀ (pow_ne_zero 2 hden)
  simp only [sub_mul, div_mul_cancel₀ _ (pow_ne_zero 2 hden)]
  ring

/-- Exact factored form of the derivative of `threeVarProfile` along a triple `(x, y, z)`. -/
theorem threeVarProfile_deriv_eq {x y z : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hxz : x + z ≠ 0) :
    let β := x + y + z
    let α := x⁻¹ + y⁻¹ + z⁻¹
    4 * y - 2 * β - 2 * (-α * y ^ 2 + 2 * y - β) / (α * y - 1) ^ 2 =
      -2 * (y - x) * (z - y) * (x * y + y * z + z * x) / (y ^ 2 * (x + z)) := by
  dsimp only
  set β := x + y + z
  set α := x⁻¹ + y⁻¹ + z⁻¹
  have hαy : α * y - 1 ≠ 0 := by
    have hid : α * y - 1 = y * (x + z) / (x * z) := by
      dsimp [α]; field_simp [hx, hy, hz]; ring
    rw [hid]
    exact div_ne_zero (mul_ne_zero hy hxz) (mul_ne_zero hx hz)
  have hden : y ^ 2 * (x + z) ≠ 0 := mul_ne_zero (pow_ne_zero 2 hy) hxz
  have hmul : (α * y - 1) ^ 2 * (y ^ 2 * (x + z)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hαy) hden
  apply mul_right_cancel₀ hmul
  calc
    (4 * y - 2 * β - 2 * (-α * y ^ 2 + 2 * y - β) / (α * y - 1) ^ 2) *
        ((α * y - 1) ^ 2 * (y ^ 2 * (x + z)))
      = ((4 * y - 2 * β) * (α * y - 1) ^ 2 - 2 * (-α * y ^ 2 + 2 * y - β)) *
          (y ^ 2 * (x + z)) := by
        rw [sub_mul, div_mul_eq_mul_div, mul_comm (2 * (-α * y ^ 2 + 2 * y - β)),
          mul_assoc ((α * y - 1) ^ 2), mul_div_cancel_left₀ _ (pow_ne_zero 2 hαy)]; ring
    _ = -2 * (y - x) * (z - y) * (x * y + y * z + z * x) * (α * y - 1) ^ 2 := by
        dsimp [α, β]; field_simp [hx, hy, hz]; ring
    _ = (-2 * (y - x) * (z - y) * (x * y + y * z + z * x) / (y ^ 2 * (x + z))) *
          ((α * y - 1) ^ 2 * (y ^ 2 * (x + z))) := by
        rw [mul_left_comm, div_mul_cancel₀ _ hden]; ring

/-- `threeVarProfile α β` is strictly antitone on `[threeVarMinRoot α β, threeVarMaxRoot α β]`
whenever `0 < α`, `0 < β`, and `9 < α * β`. -/
theorem strictAntiOn_threeVarProfile {α β : ℝ} (hα : 0 < α) (hαβ : 9 < α * β) :
    StrictAntiOn (threeVarProfile α β) (Set.Icc (threeVarMinRoot α β) (threeVarMaxRoot α β)) := by
  set D := Set.Icc (threeVarMinRoot α β) (threeVarMaxRoot α β)
  have hdiff : ∀ t ∈ D, DifferentiableAt ℝ (threeVarProfile α β) t := by
    intro t ht
    have hαt : α * t ≠ 1 := by linarith [one_lt_mul_of_mem_Icc hα hαβ ht]
    exact (hasDerivAt_threeVarProfile hαt).differentiableAt
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (fun t ht => (hdiff t ht).continuousAt.continuousWithinAt) ?_
  intro t ht
  rw [interior_Icc] at ht
  have ht_mem : t ∈ D := Set.Ioo_subset_Icc_self ht
  have hαt : α * t ≠ 1 := by linarith [one_lt_mul_of_mem_Icc hα hαβ ht_mem]
  rw [(hasDerivAt_threeVarProfile hαt).deriv]
  obtain ⟨hx_pos, hxt, htz, _, hsum, hrecip, _⟩ := threeVarParam_props hα hαβ ht_mem
  set x := threeVarParamX α β t
  set z := threeVarParamZ α β t
  have hx_ne : x ≠ t := fun h => ht.1.ne' ((threeVarParamX_eq_iff hα hαβ ht_mem).mp h)
  have hz_ne : t ≠ z := fun h => ht.2.ne ((threeVarParamZ_eq_iff hα hαβ ht_mem).mp h)
  have hxt_lt : x < t := lt_of_le_of_ne hxt hx_ne
  have htz_lt : t < z := lt_of_le_of_ne htz hz_ne
  have ht_pos : 0 < t := lt_trans hx_pos hxt_lt
  have hz_pos : 0 < z := lt_trans ht_pos htz_lt
  have hβ_eq : x + t + z = β := hsum
  have hα_eq : x⁻¹ + t⁻¹ + z⁻¹ = α := hrecip
  rw [← hβ_eq, ← hα_eq, threeVarProfile_deriv_eq hx_pos.ne' ht_pos.ne' hz_pos.ne' (by linarith)]
  have hnum : 0 < 2 * (t - x) * (z - t) * (x * t + t * z + z * x) := by
    have h1 : 0 < t - x := by linarith
    have h2 : 0 < z - t := by linarith
    have h3 : 0 < x * t + t * z + z * x := by positivity
    positivity
  have hden : 0 < t ^ 2 * (x + z) := by positivity
  have hneg :
      -2 * (t - x) * (z - t) * (x * t + t * z + z * x) / (t ^ 2 * (x + z)) =
        -(2 * (t - x) * (z - t) * (x * t + t * z + z * x) / (t ^ 2 * (x + z))) := by ring
  rw [hneg]
  exact neg_lt_zero.mpr (div_pos hnum hden)

/-! ### Main Three-Variable Optimization Theorems -/

/-- For two ordered triples of positive reals with the same sum and reciprocal sum,
`x ^ 2 + y ^ 2 + z ^ 2` strictly decreases as the middle coordinate `y` increases. -/
theorem three_var_sum_sq_strictAnti {x₁ y₁ z₁ x₂ y₂ z₂ : ℝ}
    (hx₁ : 0 < x₁) (hxy₁ : x₁ ≤ y₁) (hyz₁ : y₁ ≤ z₁) (hxz₁ : x₁ < z₁)
    (hx₂ : 0 < x₂) (hxy₂ : x₂ ≤ y₂) (hyz₂ : y₂ ≤ z₂) (hxz₂ : x₂ < z₂)
    (hsum : x₁ + y₁ + z₁ = x₂ + y₂ + z₂)
    (hrecip : x₁⁻¹ + y₁⁻¹ + z₁⁻¹ = x₂⁻¹ + y₂⁻¹ + z₂⁻¹)
    (hy : y₁ < y₂) :
    x₂ ^ 2 + y₂ ^ 2 + z₂ ^ 2 < x₁ ^ 2 + y₁ ^ 2 + z₁ ^ 2 := by
  set β := x₁ + y₁ + z₁
  set α := x₁⁻¹ + y₁⁻¹ + z₁⁻¹
  obtain ⟨hα, _, hαβ⟩ := threeVar_params_pos_and_gt_nine hx₁ hxy₁ hyz₁ hxz₁
  obtain ⟨hy₁_mem, _, _, hprof₁⟩ := threeVar_mem_Icc_and_param_eq hx₁ hxy₁ hyz₁ hxz₁
  obtain ⟨hy₂_mem, _, _, hprof₂⟩ := threeVar_mem_Icc_and_param_eq hx₂ hxy₂ hyz₂ hxz₂
  rw [← hsum] at hy₂_mem hprof₂
  rw [← hrecip] at hy₂_mem hprof₂
  rw [hprof₁, hprof₂]
  exact strictAntiOn_threeVarProfile hα hαβ hy₁_mem hy₂_mem hy

/-- Global minimum (at `x < y = z`) and maximum (at `x = y < z`) of `x ^ 2 + y ^ 2 + z ^ 2`
over ordered positive triples with fixed sum `β` and reciprocal sum `α`. -/
theorem three_var_sum_sq_max_min {x y z : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hyz : y ≤ z)
    (hxz : x < z) :
    let β := x + y + z
    let α := x⁻¹ + y⁻¹ + z⁻¹
    (threeVarProfile α β (threeVarMaxRoot α β) ≤ x ^ 2 + y ^ 2 + z ^ 2 ∧
      (threeVarProfile α β (threeVarMaxRoot α β) = x ^ 2 + y ^ 2 + z ^ 2 ↔ x < y ∧ y = z)) ∧
    (x ^ 2 + y ^ 2 + z ^ 2 ≤ threeVarProfile α β (threeVarMinRoot α β) ∧
      (x ^ 2 + y ^ 2 + z ^ 2 = threeVarProfile α β (threeVarMinRoot α β) ↔ x = y ∧ y < z)) := by
  dsimp only
  set β := x + y + z
  set α := x⁻¹ + y⁻¹ + z⁻¹
  obtain ⟨hα, _, hαβ⟩ := threeVar_params_pos_and_gt_nine hx hxy hyz hxz
  obtain ⟨hy_mem, hx_eq, hz_eq, hprof⟩ := threeVar_mem_Icc_and_param_eq hx hxy hyz hxz
  have hmin_mem : threeVarMinRoot α β ∈ Set.Icc (threeVarMinRoot α β) (threeVarMaxRoot α β) :=
    Set.left_mem_Icc.mpr (threeVarMinRoot_lt_threeVarMaxRoot hα hαβ).le
  have hmax_mem : threeVarMaxRoot α β ∈ Set.Icc (threeVarMinRoot α β) (threeVarMaxRoot α β) :=
    Set.right_mem_Icc.mpr (threeVarMinRoot_lt_threeVarMaxRoot hα hαβ).le
  have hanti := strictAntiOn_threeVarProfile hα hαβ
  rw [hprof]
  refine ⟨⟨hanti.antitoneOn hy_mem hmax_mem hy_mem.2, ?_⟩,
    ⟨hanti.antitoneOn hmin_mem hy_mem hy_mem.1, ?_⟩⟩
  · constructor
    · intro heq
      have hymax : y = threeVarMaxRoot α β := (hanti.injOn hmax_mem hy_mem heq).symm
      have hyz_eq : y = z := by
        rw [hz_eq]
        exact (threeVarParamZ_eq_iff hα hαβ hy_mem).mpr hymax
      exact ⟨by linarith, hyz_eq⟩
    · rintro ⟨_, hyz_eq⟩
      have hymax : y = threeVarMaxRoot α β :=
        (threeVarParamZ_eq_iff hα hαβ hy_mem).mp (hyz_eq.trans hz_eq)
      exact congrArg (threeVarProfile α β) hymax.symm
  · constructor
    · intro heq
      have hymin : y = threeVarMinRoot α β := hanti.injOn hy_mem hmin_mem heq
      have hxy_eq : x = y := by
        rw [hx_eq]
        exact (threeVarParamX_eq_iff hα hαβ hy_mem).mpr hymin
      exact ⟨hxy_eq, by linarith⟩
    · rintro ⟨hxy_eq, _⟩
      have hymin : y = threeVarMinRoot α β :=
        (threeVarParamX_eq_iff hα hαβ hy_mem).mp (hx_eq.symm.trans hxy_eq)
      exact congrArg (threeVarProfile α β) hymin

/-- Perturbation coalescing the two smaller coordinates (`x' = y' < z'`) while preserving
`x + y + z` and `x⁻¹ + y⁻¹ + z⁻¹` and weakly increasing `x ^ 2 + y ^ 2 + z ^ 2`. -/
theorem exists_three_var_eq_pair_gt {x y z : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hyz : y < z) :
    ∃ x' y' z',
      0 < x' ∧ x' = y' ∧ y' < z' ∧
      x' + y' + z' = x + y + z ∧
      x'⁻¹ + y'⁻¹ + z'⁻¹ = x⁻¹ + y⁻¹ + z⁻¹ ∧
      x ^ 2 + y ^ 2 + z ^ 2 ≤ x' ^ 2 + y' ^ 2 + z' ^ 2 := by
  have hxz : x < z := lt_of_le_of_lt hxy hyz
  set β := x + y + z
  set α := x⁻¹ + y⁻¹ + z⁻¹
  obtain ⟨hα, _, hαβ⟩ := threeVar_params_pos_and_gt_nine hx hxy hyz.le hxz
  set y' := threeVarMinRoot α β
  set x' := threeVarParamX α β y'
  set z' := threeVarParamZ α β y'
  have hy'_mem : y' ∈ Set.Icc (threeVarMinRoot α β) (threeVarMaxRoot α β) :=
    Set.left_mem_Icc.mpr (threeVarMinRoot_lt_threeVarMaxRoot hα hαβ).le
  obtain ⟨hx'_pos, _, _, hx'z', hsum', hrecip', hprof'⟩ := threeVarParam_props hα hαβ hy'_mem
  have hx'y' : x' = y' := (threeVarParamX_eq_iff hα hαβ hy'_mem).mpr rfl
  have hy'z' : y' < z' := hx'y' ▸ hx'z'
  obtain ⟨_, ⟨hle, _⟩⟩ := three_var_sum_sq_max_min hx hxy hyz.le hxz
  refine ⟨x', y', z', hx'_pos, hx'y', hy'z', hsum', hrecip', ?_⟩
  rw [hprof']
  exact hle

/-- Strict perturbation coalescing the two smaller coordinates (`x' = y' < z'`) when `x < y < z`. -/
theorem exists_three_var_eq_pair_gt_strict {x y z : ℝ} (hx : 0 < x) (hxy : x < y) (hyz : y < z) :
    ∃ x' y' z',
      0 < x' ∧ x' = y' ∧ y' < z' ∧
      x' + y' + z' = x + y + z ∧
      x'⁻¹ + y'⁻¹ + z'⁻¹ = x⁻¹ + y⁻¹ + z⁻¹ ∧
      x ^ 2 + y ^ 2 + z ^ 2 < x' ^ 2 + y' ^ 2 + z' ^ 2 := by
  obtain ⟨x', y', z', hx'_pos, hx'y', hy'z', hsum', hrecip', _⟩ :=
    exists_three_var_eq_pair_gt hx hxy.le hyz
  refine ⟨x', y', z', hx'_pos, hx'y', hy'z', hsum', hrecip', ?_⟩
  have hxz : x < z := lt_trans hxy hyz
  have hxz' : x' < z' := hx'y' ▸ hy'z'
  obtain ⟨hα, _, hαβ⟩ := threeVar_params_pos_and_gt_nine hx hxy.le hyz.le hxz
  have hy_lt : threeVarMinRoot (x⁻¹ + y⁻¹ + z⁻¹) (x + y + z) < y := by
    obtain ⟨hy_mem, hx_eq, _, _⟩ := threeVar_mem_Icc_and_param_eq hx hxy.le hyz.le hxz
    have hne : y ≠ threeVarMinRoot (x⁻¹ + y⁻¹ + z⁻¹) (x + y + z) := by
      intro h
      have : x = y := hx_eq.trans ((threeVarParamX_eq_iff hα hαβ hy_mem).mpr h)
      linarith
    exact lt_of_le_of_ne hy_mem.1 hne.symm
  have hy'_eq : y' = threeVarMinRoot (x⁻¹ + y⁻¹ + z⁻¹) (x + y + z) := by
    obtain ⟨hy'_mem, hx'_eq, _, _⟩ :=
      threeVar_mem_Icc_and_param_eq hx'_pos hx'y'.le hy'z'.le hxz'
    rw [hsum', hrecip'] at hy'_mem hx'_eq
    exact (threeVarParamX_eq_iff hα hαβ hy'_mem).mp (hx'_eq.symm.trans hx'y')
  exact three_var_sum_sq_strictAnti hx'_pos hx'y'.le hy'z'.le hxz' hx hxy.le hyz.le hxz
    hsum' hrecip' (by linarith)

/-- Perturbation coalescing the two larger coordinates (`x' < y' = z'`) while preserving
`x + y + z` and `x⁻¹ + y⁻¹ + z⁻¹` and weakly decreasing `x ^ 2 + y ^ 2 + z ^ 2`. -/
theorem exists_three_var_eq_pair_lt {x y z : ℝ} (hx : 0 < x) (hxy : x < y) (hyz : y ≤ z) :
    ∃ x' y' z',
      0 < x' ∧ x' < y' ∧ y' = z' ∧
      x' + y' + z' = x + y + z ∧
      x'⁻¹ + y'⁻¹ + z'⁻¹ = x⁻¹ + y⁻¹ + z⁻¹ ∧
      x' ^ 2 + y' ^ 2 + z' ^ 2 ≤ x ^ 2 + y ^ 2 + z ^ 2 := by
  have hxz : x < z := lt_of_lt_of_le hxy hyz
  set β := x + y + z
  set α := x⁻¹ + y⁻¹ + z⁻¹
  obtain ⟨hα, _, hαβ⟩ := threeVar_params_pos_and_gt_nine hx hxy.le hyz hxz
  set y' := threeVarMaxRoot α β
  set x' := threeVarParamX α β y'
  set z' := threeVarParamZ α β y'
  have hy'_mem : y' ∈ Set.Icc (threeVarMinRoot α β) (threeVarMaxRoot α β) :=
    Set.right_mem_Icc.mpr (threeVarMinRoot_lt_threeVarMaxRoot hα hαβ).le
  obtain ⟨hx'_pos, _, _, hx'z', hsum', hrecip', hprof'⟩ := threeVarParam_props hα hαβ hy'_mem
  have hy'z' : y' = z' := (threeVarParamZ_eq_iff hα hαβ hy'_mem).mpr rfl
  have hx'y' : x' < y' := hy'z' ▸ hx'z'
  obtain ⟨⟨hle, _⟩, _⟩ := three_var_sum_sq_max_min hx hxy.le hyz hxz
  refine ⟨x', y', z', hx'_pos, hx'y', hy'z', hsum', hrecip', ?_⟩
  rw [hprof']
  exact hle

/-- Strict perturbation coalescing the two larger coordinates (`x' < y' = z'`) when `x < y < z`. -/
theorem exists_three_var_eq_pair_lt_strict {x y z : ℝ} (hx : 0 < x) (hxy : x < y) (hyz : y < z) :
    ∃ x' y' z',
      0 < x' ∧ x' < y' ∧ y' = z' ∧
      x' + y' + z' = x + y + z ∧
      x'⁻¹ + y'⁻¹ + z'⁻¹ = x⁻¹ + y⁻¹ + z⁻¹ ∧
      x' ^ 2 + y' ^ 2 + z' ^ 2 < x ^ 2 + y ^ 2 + z ^ 2 := by
  obtain ⟨x', y', z', hx'_pos, hx'y', hy'z', hsum', hrecip', _⟩ :=
    exists_three_var_eq_pair_lt hx hxy hyz.le
  have hxz : x < z := lt_trans hxy hyz
  have hxz' : x' < z' := hy'z' ▸ hx'y'
  obtain ⟨hα, _, hαβ⟩ := threeVar_params_pos_and_gt_nine hx hxy.le hyz.le hxz
  have hy_lt : y < threeVarMaxRoot (x⁻¹ + y⁻¹ + z⁻¹) (x + y + z) := by
    obtain ⟨hy_mem, _, hz_eq, _⟩ := threeVar_mem_Icc_and_param_eq hx hxy.le hyz.le hxz
    have hne : y ≠ threeVarMaxRoot (x⁻¹ + y⁻¹ + z⁻¹) (x + y + z) := by
      intro h
      have : y = z := by
        rw [hz_eq]
        exact (threeVarParamZ_eq_iff hα hαβ hy_mem).mpr h
      linarith
    exact lt_of_le_of_ne hy_mem.2 hne
  have hy'_eq : y' = threeVarMaxRoot (x⁻¹ + y⁻¹ + z⁻¹) (x + y + z) := by
    obtain ⟨hy'_mem, _, hz'_eq, _⟩ :=
      threeVar_mem_Icc_and_param_eq hx'_pos hx'y'.le hy'z'.le hxz'
    rw [hsum', hrecip'] at hy'_mem hz'_eq
    exact (threeVarParamZ_eq_iff hα hαβ hy'_mem).mp (hy'z'.trans hz'_eq)
  refine ⟨x', y', z', hx'_pos, hx'y', hy'z', hsum', hrecip', ?_⟩
  exact three_var_sum_sq_strictAnti hx hxy.le hyz.le hxz hx'_pos hx'y'.le hy'z'.le hxz'
    hsum'.symm hrecip'.symm (by linarith)

end Papers.arxiv_2607_24123
