module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Puthawala, "Maximal Equidistant
   Spacings", arXiv:2602.18440v1, https://arxiv.org/abs/2602.18440v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_18440.GluingFormulas
public import Papers.arxiv_2602_18440.RadiusCriteria

/-!
# Canonical Equilateral Normal Form Parameters and Coordinate Centers

This module formalizes the explicit coordinate parameters, radii, and center configurations of
non-coinciding maximal equidistant spacings in equilateral normal form, together with their
pairwise distance equations, orthocentricity, unique inner-center convex-hull property, outer
affine independence, center-span dimension, extent-gluing algebraic identities, and off-by-one
index-shift discrepancy witness from Subsection 2.6 of Michael Puthawala, *Maximal Equidistant
Spacings* (`arXiv:2602.18440v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_18440.normalFormDenom`,
  `Papers.arxiv_2602_18440.normalFormAlphaZero`,
  `Papers.arxiv_2602_18440.normalFormAlphaPos`,
  `Papers.arxiv_2602_18440.normalFormInnerRadius`: explicit normal-form coordinate parameters,
  positivity bounds, and extent-gluing algebraic identities.
* `Papers.arxiv_2602_18440.canonicalNonCoincidingRadii`,
  `Papers.arxiv_2602_18440.canonicalNonCoincidingCenters`: canonical radii and coordinate centers
  in `ℝ^n` (`k' + k - 2 ≤ n`) for `k'` zero-radius classes and `k` positive-radius classes.
* `Papers.arxiv_2602_18440.canonicalNonCoincidingCenters_norm_sub_sq`,
  `Papers.arxiv_2602_18440.canonicalNonCoincidingCenters_isOrthocentricSystem`,
  `Papers.arxiv_2602_18440.canonicalNonCoincidingCenters_zero_mem_convexHull`,
  `Papers.arxiv_2602_18440.canonicalNonCoincidingCenters_outer_affineIndependent`,
  `Papers.arxiv_2602_18440.finrank_vectorSpan_canonicalNonCoincidingCenters`: pairwise distance
  equations across all five index-pair regimes, orthocentricity, unique inner center at the origin,
  outer affine independence, and dimension `k' + k - 2`.
* `Papers.arxiv_2602_18440.canonicalInnerRadius_two_one_ne_unshifted`,
  `Papers.arxiv_2602_18440.no_spacing_two_zero_one_pos_inner_radius_unshifted`: concrete
  counterexample showing that for `(k', k) = (2, 1)` and `r = 1 / 2`, the inner radius of any
  `3`-class spacing with two zero-radius classes equals `√(3 / 4)` rather than the unshifted value
  `√(5 / 8)`.

## Source correspondence

* `\label{prop:characterization-of-equilateral-normal-form}`,
  `\label{eqn:proof:prop:characterization-of-equilateral-normal-form:1}`–
  `\label{eqn:proof:prop:characterization-of-equilateral-normal-form:6}`:
  `normalFormDenom`, `normalFormAlphaZero`, `normalFormAlphaPos`, `normalFormInnerRadius`,
  `normalFormDenom_div_eq_one_sub_extents`,
  `normalFormInnerRadius_sq_add_alphaZero_sq_add_extent_eq_one`,
  `canonicalNonCoincidingRadii`, `canonicalNonCoincidingCenters`,
  `canonicalNonCoincidingCenters_norm_sub_sq`,
  `canonicalNonCoincidingCenters_isOrthocentricSystem`,
  `canonicalNonCoincidingCenters_zero_mem_convexHull`,
  `finrank_vectorSpan_canonicalNonCoincidingCenters`,
  `canonicalInnerRadius_two_one_ne_unshifted`,
  `no_spacing_two_zero_one_pos_inner_radius_unshifted`.

## Formalization Notes

* In `\label{prop:characterization-of-equilateral-normal-form}` (`arXiv:2602.18440v1`,
  `main.tex:1793, 1797, 1801`) and `\label{prop:equidistant-spacings-from-signatures}`
  (`main.tex:2067–2068, 2085`), the `k'` zero-radius centers form a `(k' - 1)`-simplex of squared
  circumradius `(k' - 1) / (2 k')` and the `k - 1` outer positive-radius centers form a
  `(k - 2)`-simplex of squared circumradius `(1 - 2 r²) (k - 2) / (2 (k - 1))`, shifting
  `(k' + 1, k)` to `(k', k - 1)` with denominator `k' + k - 1 - 2 k' r²`
  (`canonicalInnerRadius_two_one_ne_unshifted`,
  `no_spacing_two_zero_one_pos_inner_radius_unshifted`).
-/

public section

noncomputable section

open Affine AffineSubspace EuclideanGeometry Finset Function Module Submodule
open scoped Pointwise InnerProductSpace RealInnerProductSpace EuclideanSpace

namespace Papers.arxiv_2602_18440

local notation:max "Euc " n:arg => EuclideanSpace ℝ (Fin n)

/-! ### Section 1: Canonical Equilateral Normal Form Parameters and Algebraic Identities -/

/-- Denominator `k' + k - 1 - 2 k' r^2` occurring in the canonical equilateral normal form
offsets and inner radius for `k'` zero-radius classes, `k` positive-radius classes, and common
outer positive radius `r`. -/
def normalFormDenom (k' k : ℕ) (r : ℝ) : ℝ :=
  (k' : ℝ) + (k : ℝ) - 1 - 2 * (k' : ℝ) * r ^ 2

theorem normalFormDenom_def (k' k : ℕ) (r : ℝ) :
    normalFormDenom k' k r = (k' : ℝ) + (k : ℝ) - 1 - 2 * (k' : ℝ) * r ^ 2 := by rfl

/-- Vertical offset `α_0` of the `k'` zero-radius centers in equilateral normal form. -/
def normalFormAlphaZero (k' k : ℕ) (r : ℝ) : ℝ :=
  if k' = 0 then 0 else
    (1 / (2 * (k' : ℝ))) *
      Real.sqrt (2 * (k' : ℝ) * ((k : ℝ) - 1) / normalFormDenom k' k r)

theorem normalFormAlphaZero_def (k' k : ℕ) (r : ℝ) :
    normalFormAlphaZero k' k r =
      if k' = 0 then 0 else
        (1 / (2 * (k' : ℝ))) *
          Real.sqrt (2 * (k' : ℝ) * ((k : ℝ) - 1) / normalFormDenom k' k r) := by rfl

/-- Vertical offset `α_{>0}` of the `k - 1` outer positive-radius centers in equilateral normal
form. -/
def normalFormAlphaPos (k' k : ℕ) (r : ℝ) : ℝ :=
  if k ≤ 1 then 0 else
    ((1 - 2 * r ^ 2) / (2 * ((k : ℝ) - 1))) *
      Real.sqrt (2 * (k' : ℝ) * ((k : ℝ) - 1) / normalFormDenom k' k r)

theorem normalFormAlphaPos_def (k' k : ℕ) (r : ℝ) :
    normalFormAlphaPos k' k r =
      if k ≤ 1 then 0 else
        ((1 - 2 * r ^ 2) / (2 * ((k : ℝ) - 1))) *
          Real.sqrt (2 * (k' : ℝ) * ((k : ℝ) - 1) / normalFormDenom k' k r) := by rfl

/-- Inner class radius `r_in` in equilateral normal form. -/
def normalFormInnerRadius (k' k : ℕ) (r : ℝ) : ℝ :=
  Real.sqrt (1 / 2 + (1 - 2 * r ^ 2) / (2 * normalFormDenom k' k r))

theorem normalFormInnerRadius_def (k' k : ℕ) (r : ℝ) :
    normalFormInnerRadius k' k r =
      Real.sqrt (1 / 2 + (1 - 2 * r ^ 2) / (2 * normalFormDenom k' k r)) := by rfl

private lemma two_mul_sq_lt_one_of_mem_Ioo {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) (Real.sqrt 2 / 2)) :
    2 * r ^ 2 < 1 := by
  have hsq := (sq_lt_sq₀ hr.1.le (by positivity)).mpr hr.2
  rw [div_pow, Real.sq_sqrt zero_le_two] at hsq
  linarith

/-- For `1 ≤ k`, `3 ≤ k' + k`, and `r ∈ (0, √2 / 2)`, `normalFormDenom k' k r` is strictly
positive. -/
theorem normalFormDenom_pos {k' k : ℕ} {r : ℝ} (hk : 1 ≤ k) (hsum : 3 ≤ k' + k)
    (hr : r ∈ Set.Ioo (0 : ℝ) (Real.sqrt 2 / 2)) : 0 < normalFormDenom k' k r := by
  have h2r : 2 * r ^ 2 < 1 := two_mul_sq_lt_one_of_mem_Ioo hr
  have htot : (3 : ℝ) ≤ (k' : ℝ) + (k : ℝ) := by exact_mod_cast hsum
  rw [normalFormDenom_def]
  rcases Nat.eq_zero_or_pos k' with rfl | hk'pos
  · simp at htot ⊢; linarith
  · have hk'_pos : (0 : ℝ) < (k' : ℝ) := Nat.cast_pos.mpr hk'pos
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hmul : 2 * (k' : ℝ) * r ^ 2 < (k' : ℝ) := by nlinarith
    linarith

/-- Squared value of `normalFormInnerRadius`. -/
theorem normalFormInnerRadius_sq {k' k : ℕ} {r : ℝ} (hk : 1 ≤ k) (hsum : 3 ≤ k' + k)
    (hr : r ∈ Set.Ioo (0 : ℝ) (Real.sqrt 2 / 2)) :
    normalFormInnerRadius k' k r ^ 2 =
      1 / 2 + (1 - 2 * r ^ 2) / (2 * normalFormDenom k' k r) := by
  have hd : 0 < normalFormDenom k' k r := normalFormDenom_pos hk hsum hr
  have h2r : 2 * r ^ 2 < 1 := two_mul_sq_lt_one_of_mem_Ioo hr
  rw [normalFormInnerRadius_def, Real.sq_sqrt]
  have hfrac : 0 < (1 - 2 * r ^ 2) / (2 * normalFormDenom k' k r) :=
    div_pos (by linarith) (by linarith)
  linarith

/-- `normalFormInnerRadius k' k r` is nonnegative. -/
theorem normalFormInnerRadius_nonneg (k' k : ℕ) (r : ℝ) :
    0 ≤ normalFormInnerRadius k' k r := by
  rw [normalFormInnerRadius_def]; exact Real.sqrt_nonneg _

/-- The inner radius in equilateral normal form is strictly greater than `√2 / 2`. -/
theorem sqrt_two_div_two_lt_normalFormInnerRadius {k' k : ℕ} {r : ℝ} (hk : 1 ≤ k)
    (hsum : 3 ≤ k' + k) (hr : r ∈ Set.Ioo (0 : ℝ) (Real.sqrt 2 / 2)) :
    Real.sqrt 2 / 2 < normalFormInnerRadius k' k r := by
  have hd : 0 < normalFormDenom k' k r := normalFormDenom_pos hk hsum hr
  have h2r : 2 * r ^ 2 < 1 := two_mul_sq_lt_one_of_mem_Ioo hr
  have hsq : (Real.sqrt 2 / 2) ^ 2 < normalFormInnerRadius k' k r ^ 2 := by
    rw [div_pow, Real.sq_sqrt zero_le_two, normalFormInnerRadius_sq hk hsum hr]
    have hfrac : 0 < (1 - 2 * r ^ 2) / (2 * normalFormDenom k' k r) :=
      div_pos (by linarith) (by linarith)
    linarith
  exact (sq_lt_sq₀ (by positivity) (normalFormInnerRadius_nonneg k' k r)).mp hsq

/-- Whenever `2 ≤ k` (so there is at least one outer positive-radius class of radius `r`), the
inner radius satisfies `normalFormInnerRadius k' k r < √(1 - r ^ 2)`. -/
theorem normalFormInnerRadius_lt_sqrt_one_sub_sq {k' k : ℕ} {r : ℝ} (hk : 2 ≤ k)
    (hsum : 3 ≤ k' + k) (hr : r ∈ Set.Ioo (0 : ℝ) (Real.sqrt 2 / 2)) :
    normalFormInnerRadius k' k r < Real.sqrt (1 - r ^ 2) := by
  have hd : 0 < normalFormDenom k' k r := normalFormDenom_pos (by omega) hsum hr
  have h2r : 2 * r ^ 2 < 1 := two_mul_sq_lt_one_of_mem_Ioo hr
  have h1mr : 0 < 1 - r ^ 2 := by nlinarith [hr.1]
  have hden_gt : 1 < normalFormDenom k' k r := by
    rw [normalFormDenom_def]
    rcases Nat.eq_zero_or_pos k' with rfl | hk'pos
    · have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 3 ≤ k by omega)
      simp; linarith
    · have hk'_pos : (0 : ℝ) < (k' : ℝ) := Nat.cast_pos.mpr hk'pos
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hmul : 2 * (k' : ℝ) * r ^ 2 < (k' : ℝ) := by nlinarith
      linarith
  have hsq : normalFormInnerRadius k' k r ^ 2 < 1 - r ^ 2 := by
    rw [normalFormInnerRadius_sq (by omega) hsum hr]
    have h1 : (1 - 2 * r ^ 2) / (2 * normalFormDenom k' k r) < (1 - 2 * r ^ 2) / 2 :=
      div_lt_div_of_pos_left (by linarith) (by norm_num) (by linarith)
    linarith
  exact (sq_lt_sq₀ (normalFormInnerRadius_nonneg k' k r) (Real.sqrt_nonneg _)).mp
    (by rwa [Real.sq_sqrt h1mr.le])

/-- For all `1 ≤ k`, `3 ≤ k' + k`, and `r ∈ (0, √2 / 2)`, `normalFormInnerRadius k' k r < 1`. -/
theorem normalFormInnerRadius_lt_one {k' k : ℕ} {r : ℝ} (hk : 1 ≤ k) (hsum : 3 ≤ k' + k)
    (hr : r ∈ Set.Ioo (0 : ℝ) (Real.sqrt 2 / 2)) :
    normalFormInnerRadius k' k r < 1 := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · have h2r : 2 * r ^ 2 < 1 := two_mul_sq_lt_one_of_mem_Ioo hr
    have hk'2 : (2 : ℝ) ≤ (k' : ℝ) := by exact_mod_cast (show 2 ≤ k' by omega)
    have hden_eq : normalFormDenom k' 1 r = (k' : ℝ) * (1 - 2 * r ^ 2) := by
      rw [normalFormDenom_def]; push_cast; ring
    have hsq : normalFormInnerRadius k' 1 r ^ 2 < 1 := by
      rw [normalFormInnerRadius_sq le_rfl hsum hr, hden_eq]
      have hk'_pos : (0 : ℝ) < (k' : ℝ) := by linarith
      have h12 : 1 - 2 * r ^ 2 ≠ 0 := by linarith
      have hfrac :
          (1 - 2 * r ^ 2) / (2 * ((k' : ℝ) * (1 - 2 * r ^ 2))) = 1 / (2 * (k' : ℝ)) := by
        field_simp [hk'_pos.ne', h12]
      rw [hfrac]
      have hle : 1 / (2 * (k' : ℝ)) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    exact (sq_lt_sq₀ (normalFormInnerRadius_nonneg k' 1 r) zero_le_one).mp (by simpa using hsq)
  · exact (normalFormInnerRadius_lt_sqrt_one_sub_sq hk2 hsum hr).trans_le
      (Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg r]))

/-- When `k = 1` (no outer positive-radius classes), `normalFormInnerRadius k' 1 r` equals
`√(((k' : ℝ) + 1) / (2 * (k' : ℝ)))`, independent of `r ∈ (0, √2 / 2)`. -/
theorem normalFormInnerRadius_one_eq {k' : ℕ} {r : ℝ} (hk' : 2 ≤ k')
    (hr : r ∈ Set.Ioo (0 : ℝ) (Real.sqrt 2 / 2)) :
    normalFormInnerRadius k' 1 r = Real.sqrt (((k' : ℝ) + 1) / (2 * (k' : ℝ))) := by
  have h2r : 2 * r ^ 2 < 1 := two_mul_sq_lt_one_of_mem_Ioo hr
  have hk'_pos : (0 : ℝ) < (k' : ℝ) := Nat.cast_pos.mpr (by omega)
  have h12 : 1 - 2 * r ^ 2 ≠ 0 := by linarith
  have hden_eq : normalFormDenom k' 1 r = (k' : ℝ) * (1 - 2 * r ^ 2) := by
    rw [normalFormDenom_def]; push_cast; ring
  have hsq : normalFormInnerRadius k' 1 r ^ 2 = ((k' : ℝ) + 1) / (2 * (k' : ℝ)) := by
    rw [normalFormInnerRadius_sq le_rfl (by omega) hr, hden_eq]
    field_simp [hk'_pos.ne', h12]
  exact (sq_eq_sq₀ (normalFormInnerRadius_nonneg k' 1 r) (Real.sqrt_nonneg _)).mp
    (hsq.trans (Real.sq_sqrt (by positivity)).symm)

/-- Squared identity for `normalFormAlphaZero`. -/
theorem normalFormAlphaZero_sq {k' k : ℕ} {r : ℝ} (hk' : 1 ≤ k') (hk : 1 ≤ k)
    (hsum : 3 ≤ k' + k) (hr : r ∈ Set.Ioo (0 : ℝ) (Real.sqrt 2 / 2)) :
    normalFormAlphaZero k' k r ^ 2 =
      ((k : ℝ) - 1) / (2 * (k' : ℝ) * normalFormDenom k' k r) := by
  have hd : 0 < normalFormDenom k' k r := normalFormDenom_pos hk hsum hr
  have hk'0 : k' ≠ 0 := by omega
  have hk'_pos : (0 : ℝ) < (k' : ℝ) := Nat.cast_pos.mpr hk'
  have hk1 : (0 : ℝ) ≤ (k : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  rw [normalFormAlphaZero_def, ite_eq_right hk'0, mul_pow,
    Real.sq_sqrt (div_nonneg (by positivity) hd.le)]
  field_simp [hk'_pos.ne', hd.ne']

/-- Squared identity for `normalFormAlphaPos`. -/
theorem normalFormAlphaPos_sq {k' k : ℕ} {r : ℝ} (hk : 2 ≤ k) (hsum : 3 ≤ k' + k)
    (hr : r ∈ Set.Ioo (0 : ℝ) (Real.sqrt 2 / 2)) :
    normalFormAlphaPos k' k r ^ 2 =
      (1 - 2 * r ^ 2) ^ 2 * (k' : ℝ) / (2 * ((k : ℝ) - 1) * normalFormDenom k' k r) := by
  have hd : 0 < normalFormDenom k' k r := normalFormDenom_pos (by omega) hsum hr
  have hk_not_le : ¬ k ≤ 1 := by omega
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hk'_nn : (0 : ℝ) ≤ (k' : ℝ) := Nat.cast_nonneg k'
  rw [normalFormAlphaPos_def, ite_eq_right hk_not_le, mul_pow,
    Real.sq_sqrt (div_nonneg (by positivity) hd.le)]
  field_simp [hk1_pos.ne', hd.ne']

private lemma normalFormAlphaZero_add_alphaPos_sq {k' k : ℕ} {r : ℝ} (hk' : 1 ≤ k') (hk : 2 ≤ k)
    (hsum : 3 ≤ k' + k) (hr : r ∈ Set.Ioo (0 : ℝ) (Real.sqrt 2 / 2)) :
    (normalFormAlphaZero k' k r + normalFormAlphaPos k' k r) ^ 2 =
      normalFormDenom k' k r / (2 * (k' : ℝ) * ((k : ℝ) - 1)) := by
  have hd : 0 < normalFormDenom k' k r := normalFormDenom_pos (by omega) hsum hr
  have hk'0 : k' ≠ 0 := by omega
  have hk_not_le : ¬ k ≤ 1 := by omega
  have hk'_pos : (0 : ℝ) < (k' : ℝ) := Nat.cast_pos.mpr hk'
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hcoeff : 1 / (2 * (k' : ℝ)) + (1 - 2 * r ^ 2) / (2 * ((k : ℝ) - 1)) =
      normalFormDenom k' k r / (2 * (k' : ℝ) * ((k : ℝ) - 1)) := by
    rw [normalFormDenom_def]
    field_simp [hk'_pos.ne', hk1_pos.ne']
    ring
  rw [normalFormAlphaZero_def, ite_eq_right hk'0, normalFormAlphaPos_def, ite_eq_right hk_not_le,
    ← add_mul, hcoeff, mul_pow, Real.sq_sqrt (div_nonneg (by positivity) hd.le)]
  field_simp [hk'_pos.ne', hk1_pos.ne', hd.ne']

/-- Extent-gluing identity for `1 - ext^2(Y|_0) - ext^2(Y|_{>0})` in the proof of Proposition 2.6.9
(with `(k', k - 1)` simplex vertex counts). -/
theorem normalFormDenom_div_eq_one_sub_extents {k' k : ℕ} (hk' : 1 ≤ k') (hk : 2 ≤ k) (r : ℝ) :
    1 - ((k' : ℝ) - 1) / (2 * (k' : ℝ)) -
        (2 * r ^ 2 + ((k : ℝ) - 1) - 1) / (2 * ((k : ℝ) - 1)) =
      normalFormDenom k' k r / (2 * (k' : ℝ) * ((k : ℝ) - 1)) := by
  have hk'_pos : (0 : ℝ) < (k' : ℝ) := Nat.cast_pos.mpr hk'
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  rw [normalFormDenom_def]
  field_simp [hk'_pos.ne', hk1_pos.ne']
  ring

/-- Algebraic balance `r_I^2 + α_0^2 + ext^2(Y|_0) = 1` from `main.tex:1835` (Prop. 2.6.9). -/
theorem normalFormInnerRadius_sq_add_alphaZero_sq_add_extent_eq_one {k' k : ℕ} {r : ℝ}
    (hk' : 1 ≤ k') (hk : 1 ≤ k) (hsum : 3 ≤ k' + k)
    (hr : r ∈ Set.Ioo (0 : ℝ) (Real.sqrt 2 / 2)) :
    normalFormInnerRadius k' k r ^ 2 + normalFormAlphaZero k' k r ^ 2 +
        ((k' : ℝ) - 1) / (2 * (k' : ℝ)) = 1 := by
  have hd : 0 < normalFormDenom k' k r := normalFormDenom_pos hk hsum hr
  have hk'_pos : (0 : ℝ) < (k' : ℝ) := Nat.cast_pos.mpr hk'
  have hden := normalFormDenom_def k' k r
  rw [normalFormInnerRadius_sq hk hsum hr, normalFormAlphaZero_sq hk' hk hsum hr]
  field_simp [hk'_pos.ne', hd.ne']
  linear_combination -hden

/-! ### Section 2: Coordinate Block Embeddings and Canonical Non-Coinciding Centers -/

private lemma stdEquilateralPoints_norm_sq {l : ℝ} (hl : 0 ≤ l) {m : ℕ} (hm : 1 ≤ m)
    (i : Fin m) : ‖stdEquilateralPoints l m i‖ ^ 2 = l ^ 2 * ((m : ℝ) - 1) / (2 * (m : ℝ)) := by
  have huniv_ne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have hcw := (Finset.univ : Finset (Fin m)).sum_centroidWeights_eq_one_of_nonempty ℝ huniv_ne
  have hcent : (Finset.univ : Finset (Fin m)).centroid ℝ (stdEquilateralPoints l m) = 0 := by
    rw [Finset.centroid_def, Finset.affineCombination_eq_linear_combination _ _ _ hcw]
    simp only [Finset.centroidWeights_apply, Finset.card_univ, Fintype.card_fin]
    rw [← Finset.smul_sum, sum_stdEquilateralPoints, smul_zero]
  have hsq := norm_sub_centroid_sq_of_pairwise_norm_sub_eq hm
    (fun a b hab ↦ norm_sub_stdEquilateralPoints hl hab) i
  rw [hcent, sub_zero, Nat.cast_pred hm] at hsq
  exact hsq

private lemma norm_single_sq {n : ℕ} (t : Fin n) (α : ℝ) :
    ‖(EuclideanSpace.single t α : Euc n)‖ ^ 2 = α ^ 2 := by
  have hsmul : (EuclideanSpace.single t α : Euc n) = α • EuclideanSpace.single t (1 : ℝ) := by
    ext s; simp [EuclideanSpace.single]
  rw [hsmul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    EuclideanSpace.orthonormal_single.norm_eq_one t, one_pow, mul_one]

private lemma single_sub_single {n : ℕ} (t : Fin n) (a b : ℝ) :
    (EuclideanSpace.single t a : Euc n) - EuclideanSpace.single t b =
      EuclideanSpace.single t (a - b) := by
  ext s
  change (EuclideanSpace.single t a : Euc n) s - (EuclideanSpace.single t b : Euc n) s =
    (EuclideanSpace.single t (a - b) : Euc n) s
  by_cases hs : s = t
  · subst hs; simp [EuclideanSpace.single]
  · simp [EuclideanSpace.single, hs]

private def embedBlock {d n : ℕ} (offset : ℕ) (_hoff : offset + d ≤ n) (u : Euc d) : Euc n :=
  WithLp.toLp 2 fun t : Fin n ↦
    if ht : offset ≤ t.1 ∧ t.1 < offset + d then u ⟨t.1 - offset, by omega⟩ else 0

private lemma embedBlock_apply_lt {d n : ℕ} (offset : ℕ) (hoff : offset + d ≤ n) (u : Euc d)
    {t : Fin n} (ht : t.1 < offset ∨ offset + d ≤ t.1) : embedBlock offset hoff u t = 0 := by
  change (if h : offset ≤ t.1 ∧ t.1 < offset + d then u ⟨t.1 - offset, by omega⟩ else 0) = 0
  have hneg : ¬ (offset ≤ t.1 ∧ t.1 < offset + d) := by omega
  exact dite_eq_right hneg

private lemma embedBlock_sub {d n : ℕ} (offset : ℕ) (hoff : offset + d ≤ n) (u v : Euc d) :
    embedBlock offset hoff u - embedBlock offset hoff v = embedBlock offset hoff (u - v) := by
  ext t
  change (if ht : offset ≤ t.1 ∧ t.1 < offset + d then u ⟨t.1 - offset, by omega⟩ else 0) -
      (if ht : offset ≤ t.1 ∧ t.1 < offset + d then v ⟨t.1 - offset, by omega⟩ else 0) =
    if ht : offset ≤ t.1 ∧ t.1 < offset + d then (u - v) ⟨t.1 - offset, by omega⟩ else 0
  split_ifs with ht <;> simp

private lemma embedBlock_norm_sq {d n : ℕ} (offset : ℕ) (hoff : offset + d ≤ n) (u : Euc d) :
    ‖embedBlock offset hoff u‖ ^ 2 = ‖u‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  let emb : Fin d ↪ Fin n :=
    ⟨fun s ↦ ⟨offset + s.1, by omega⟩, fun a b h ↦ by
      have hv : offset + a.1 = offset + b.1 := congrArg Fin.val h
      exact Fin.ext (by omega)⟩
  have hmap : (∑ s : Fin d, (u s) ^ 2) =
      ∑ t ∈ Finset.univ.map emb, (embedBlock offset hoff u t) ^ 2 := by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hval : (emb s).1 = offset + s.1 := rfl
    have hcond : offset ≤ (emb s).1 ∧ (emb s).1 < offset + d := by rw [hval]; omega
    have happ : embedBlock offset hoff u (emb s) = u s := by
      change (if ht : offset ≤ (emb s).1 ∧ (emb s).1 < offset + d then
        u ⟨(emb s).1 - offset, by omega⟩ else 0) = u s
      rw [dite_eq_left hcond]
      apply congrArg u
      apply Fin.ext
      dsimp only
      rw [hval]
      omega
    rw [happ]
  rw [hmap]
  refine (Finset.sum_subset (Finset.subset_univ _) fun t _ ht_not ↦ ?_).symm
  have hneg : ¬ (offset ≤ t.1 ∧ t.1 < offset + d) := fun ht ↦ ht_not <| by
    rw [Finset.mem_map]
    refine ⟨⟨t.1 - offset, by omega⟩, Finset.mem_univ _, ?_⟩
    apply Fin.ext
    change offset + (t.1 - offset) = t.1
    omega
  have h0 : embedBlock offset hoff u t = 0 := by
    change (if ht : offset ≤ t.1 ∧ t.1 < offset + d then u ⟨t.1 - offset, by omega⟩ else 0) = 0
    exact dite_eq_right hneg
  rw [h0]; ring

private lemma embedBlock_inner_eq_zero_of_disjoint {d₁ d₂ n : ℕ} (off₁ off₂ : ℕ)
    (h₁ : off₁ + d₁ ≤ n) (h₂ : off₂ + d₂ ≤ n) (hdisj : off₁ + d₁ ≤ off₂ ∨ off₂ + d₂ ≤ off₁)
    (u : Euc d₁) (v : Euc d₂) :
    ⟪embedBlock off₁ h₁ u, embedBlock off₂ h₂ v⟫_ℝ = 0 := by
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun t _ ↦ ?_
  by_cases ht1 : off₁ ≤ t.1 ∧ t.1 < off₁ + d₁
  · have ht2 : t.1 < off₂ ∨ off₂ + d₂ ≤ t.1 := by omega
    rw [embedBlock_apply_lt off₂ h₂ v ht2]; simp
  · have ht1' : t.1 < off₁ ∨ off₁ + d₁ ≤ t.1 := by omega
    rw [embedBlock_apply_lt off₁ h₁ u ht1']; simp

private lemma embedBlock_inner_single_eq_zero {d n : ℕ} (offset : ℕ) (hoff : offset + d ≤ n)
    (u : Euc d) {axis : Fin n} (haxis : axis.1 < offset ∨ offset + d ≤ axis.1) (α : ℝ) :
    ⟪embedBlock offset hoff u, EuclideanSpace.single axis α⟫_ℝ = 0 := by
  simp [EuclideanSpace.inner_single_right, embedBlock_apply_lt offset hoff u haxis]

/-- Canonical radii for an equilateral normal form spacing with `k'` zero-radius classes and `k`
positive-radius classes: class `0` has radius `normalFormInnerRadius k' k r`, classes
`1, ..., k - 1` have radius `r`, and classes `k, ..., k' + k - 1` have radius `0`. -/
def canonicalNonCoincidingRadii (k' k : ℕ) (r : ℝ) (i : Fin (k' + k)) : ℝ :=
  if i.1 = 0 then normalFormInnerRadius k' k r
  else if i.1 < k then r
  else 0

theorem canonicalNonCoincidingRadii_def (k' k : ℕ) (r : ℝ) (i : Fin (k' + k)) :
    canonicalNonCoincidingRadii k' k r i =
      if i.1 = 0 then normalFormInnerRadius k' k r
      else if i.1 < k then r else 0 := by rfl

/-- Canonical center configuration in `ℝ^n` (`k' + k - 2 ≤ n`) for an equilateral normal form
spacing with `k'` zero-radius classes and `k` positive-radius classes:
* Class `0` (inner) lies at `0`.
* Classes `1, ..., k - 1` (outer positive-radius) lie at `stdEquilateralPoints √(1 - 2 r^2) (k - 1)`
  in coordinates `[k' - 1, (k' - 1) + (k - 2))` plus `-normalFormAlphaPos k' k r` at coordinate
  `(k' - 1) + (k - 2)` when `1 ≤ k' ∧ 2 ≤ k`.
* Classes `k, ..., k' + k - 1` (zero-radius) lie at `stdEquilateralPoints 1 k'` in coordinates
  `[0, k' - 1)` plus `+normalFormAlphaZero k' k r` at coordinate `(k' - 1) + (k - 2)` when
  `1 ≤ k' ∧ 2 ≤ k`. -/
def canonicalNonCoincidingCenters (k' k n : ℕ) (r : ℝ) (hdim : k' + k - 2 ≤ n)
    (i : Fin (k' + k)) : Euc n :=
  if _h0 : i.1 = 0 then 0
  else if _hk_lt : i.1 < k then
    embedBlock (k' - 1) (by omega)
        (stdEquilateralPoints (Real.sqrt (1 - 2 * r ^ 2)) (k - 1) ⟨i.1 - 1, by omega⟩) +
      if _hboth : 1 ≤ k' ∧ 2 ≤ k then
        EuclideanSpace.single ⟨(k' - 1) + (k - 2), by omega⟩ (-normalFormAlphaPos k' k r)
      else 0
  else if _hk1 : 1 ≤ k then
    embedBlock 0 (by omega)
        (stdEquilateralPoints 1 k' ⟨i.1 - k, by omega⟩) +
      if _hboth : 1 ≤ k' ∧ 2 ≤ k then
        EuclideanSpace.single ⟨(k' - 1) + (k - 2), by omega⟩ (normalFormAlphaZero k' k r)
      else 0
  else 0

@[simp] theorem canonicalNonCoincidingCenters_zero {k' k n : ℕ} (r : ℝ) (hdim : k' + k - 2 ≤ n)
    (hpos : 0 < k' + k) :
    canonicalNonCoincidingCenters k' k n r hdim ⟨0, hpos⟩ = 0 := by
  unfold canonicalNonCoincidingCenters; simp

/-- Every coordinate `t ≥ k' + k - 2` of `canonicalNonCoincidingCenters` vanishes. -/
theorem canonicalNonCoincidingCenters_coord_eq_zero {k' k n : ℕ} (r : ℝ)
    (hdim : k' + k - 2 ≤ n) (i : Fin (k' + k)) {t : Fin n} (ht : k' + k - 2 ≤ t.1) :
    canonicalNonCoincidingCenters k' k n r hdim i t = 0 := by
  unfold canonicalNonCoincidingCenters
  split_ifs with h0 hk_lt hboth hk1 hboth2
  · simp
  · rw [PiLp.add_apply, embedBlock_apply_lt _ _ _ (Or.inr (by omega)), zero_add]
    have hne : t ≠ ⟨(k' - 1) + (k - 2), by omega⟩ := fun heq ↦ by
      have hv : t.1 = (k' - 1) + (k - 2) := congrArg Fin.val heq
      omega
    simp [EuclideanSpace.single, hne]
  · rw [add_zero]
    exact embedBlock_apply_lt _ _ _ (Or.inr (by omega))
  · rw [PiLp.add_apply, embedBlock_apply_lt _ _ _ (Or.inr (by omega)), zero_add]
    have hne : t ≠ ⟨(k' - 1) + (k - 2), by omega⟩ := fun heq ↦ by
      have hv : t.1 = (k' - 1) + (k - 2) := congrArg Fin.val heq
      omega
    simp [EuclideanSpace.single, hne]
  · rw [add_zero]
    exact embedBlock_apply_lt _ _ _ (Or.inr (by omega))
  · simp

/-- Pairwise squared-distance equations for `canonicalNonCoincidingCenters` and
`canonicalNonCoincidingRadii` across all 5 index-pair cases (outer-pos/outer-pos, zero/zero,
outer-pos/zero, outer-pos/inner, zero/inner). -/
theorem canonicalNonCoincidingCenters_norm_sub_sq {k' k n : ℕ} {r : ℝ}
    (hk : 1 ≤ k) (hsum : 3 ≤ k' + k) (hr : r ∈ Set.Ioo (0 : ℝ) (Real.sqrt 2 / 2))
    (hdim : k' + k - 2 ≤ n) {i j : Fin (k' + k)} (hij : i ≠ j) :
    ‖canonicalNonCoincidingCenters k' k n r hdim i -
        canonicalNonCoincidingCenters k' k n r hdim j‖ ^ 2 =
      1 - canonicalNonCoincidingRadii k' k r i ^ 2 -
        canonicalNonCoincidingRadii k' k r j ^ 2 := by
  have h2r : 2 * r ^ 2 < 1 := two_mul_sq_lt_one_of_mem_Ioo hr
  have hl_nn : 0 ≤ Real.sqrt (1 - 2 * r ^ 2) := Real.sqrt_nonneg _
  have hl_sq : Real.sqrt (1 - 2 * r ^ 2) ^ 2 = 1 - 2 * r ^ 2 := Real.sq_sqrt (by linarith)
  have hd_pos : 0 < normalFormDenom k' k r := normalFormDenom_pos hk hsum hr
  have hden_def := normalFormDenom_def k' k r
  have hnorm_zero : ∀ m : Fin (k' + k), m.1 ≠ 0 →
      ‖canonicalNonCoincidingCenters k' k n r hdim m‖ ^ 2 =
        1 - normalFormInnerRadius k' k r ^ 2 - canonicalNonCoincidingRadii k' k r m ^ 2 := by
    intro m hm0
    rw [canonicalNonCoincidingRadii_def, ite_eq_right hm0, normalFormInnerRadius_sq hk hsum hr]
    unfold canonicalNonCoincidingCenters
    rw [dite_eq_right hm0]
    by_cases hmk : m.1 < k
    · rw [dite_eq_left hmk, ite_eq_left hmk]
      by_cases hboth : 1 ≤ k' ∧ 2 ≤ k
      · rw [dite_eq_left hboth]
        have horth : ⟪embedBlock (d := k - 1 - 1) (n := n) (k' - 1) (by omega)
              (stdEquilateralPoints (Real.sqrt (1 - 2 * r ^ 2)) (k - 1) ⟨m.1 - 1, by omega⟩),
            EuclideanSpace.single ⟨(k' - 1) + (k - 2), by omega⟩
              (-normalFormAlphaPos k' k r)⟫_ℝ = 0 :=
          embedBlock_inner_single_eq_zero (d := k - 1 - 1) (n := n) (k' - 1) (by omega) _
            (Or.inr (by change (k' - 1) + (k - 1 - 1) ≤ (k' - 1) + (k - 2); omega)) _
        rw [norm_add_sq_real, horth, embedBlock_norm_sq,
          stdEquilateralPoints_norm_sq hl_nn (by omega), hl_sq,
          norm_single_sq, neg_sq, normalFormAlphaPos_sq hboth.2 hsum hr]
        have hk1_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := Nat.cast_pred (by omega)
        rw [hk1_cast]
        have hk1_ne : (k : ℝ) - 1 ≠ 0 := by
          have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hboth.2
          linarith
        field_simp [hk1_ne, hd_pos.ne']
        linear_combination (2 * r ^ 2 - 1) * hden_def
      · rw [dite_eq_right hboth, add_zero, embedBlock_norm_sq,
          stdEquilateralPoints_norm_sq hl_nn (by omega), hl_sq]
        have hk'0 : k' = 0 := by omega
        subst hk'0
        have hk1_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := Nat.cast_pred (by omega)
        have hden0 : normalFormDenom 0 k r = (k : ℝ) - 1 := by rw [normalFormDenom_def]; simp
        rw [hk1_cast, hden0]
        have hk1_ne : (k : ℝ) - 1 ≠ 0 := by
          have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 3 ≤ k by omega)
          linarith
        field_simp [hk1_ne]; ring
    · rw [dite_eq_right hmk, dite_eq_left hk, ite_eq_right hmk]
      by_cases hboth : 1 ≤ k' ∧ 2 ≤ k
      · rw [dite_eq_left hboth]
        have horth : ⟪embedBlock (d := k' - 1) (n := n) 0 (by omega)
              (stdEquilateralPoints 1 k' ⟨m.1 - k, by omega⟩),
            EuclideanSpace.single ⟨(k' - 1) + (k - 2), by omega⟩
              (normalFormAlphaZero k' k r)⟫_ℝ = 0 :=
          embedBlock_inner_single_eq_zero (d := k' - 1) (n := n) 0 (by omega) _
            (Or.inr (by change 0 + (k' - 1) ≤ (k' - 1) + (k - 2); omega)) _
        rw [norm_add_sq_real, horth, embedBlock_norm_sq,
          stdEquilateralPoints_norm_sq zero_le_one hboth.1,
          norm_single_sq, normalFormAlphaZero_sq hboth.1 hk hsum hr]
        have hk'_pos : (0 : ℝ) < (k' : ℝ) := Nat.cast_pos.mpr hboth.1
        field_simp [hk'_pos.ne', hd_pos.ne']
        linear_combination -hden_def
      · rw [dite_eq_right hboth, add_zero, embedBlock_norm_sq,
          stdEquilateralPoints_norm_sq zero_le_one (by omega)]
        have hk1_eq : k = 1 := by omega
        subst hk1_eq
        have hden1 : normalFormDenom k' 1 r = (k' : ℝ) * (1 - 2 * r ^ 2) := by
          rw [normalFormDenom_def]; push_cast; ring
        rw [hden1]
        have hk'_pos : (0 : ℝ) < (k' : ℝ) := Nat.cast_pos.mpr (by omega)
        have h12_ne : 1 - 2 * r ^ 2 ≠ 0 := by linarith
        field_simp [hk'_pos.ne', h12_ne]; ring
  have hcross : ∀ a b : Fin (k' + k), a.1 ≠ 0 → a.1 < k → ¬ b.1 < k →
      ‖canonicalNonCoincidingCenters k' k n r hdim a -
          canonicalNonCoincidingCenters k' k n r hdim b‖ ^ 2 = 1 - r ^ 2 := by
    intro a b ha0 hak hbk
    have hb0 : b.1 ≠ 0 := by omega
    have hboth : 1 ≤ k' ∧ 2 ≤ k := ⟨by omega, by omega⟩
    let axis : Fin n := ⟨(k' - 1) + (k - 2), by omega⟩
    let u : Euc n := embedBlock (k' - 1) (by omega)
      (stdEquilateralPoints (Real.sqrt (1 - 2 * r ^ 2)) (k - 1) ⟨a.1 - 1, by omega⟩)
    let v : Euc n := embedBlock 0 (by omega)
      (stdEquilateralPoints 1 k' ⟨b.1 - k, by omega⟩)
    let w : Euc n := EuclideanSpace.single axis
      (-normalFormAlphaPos k' k r - normalFormAlphaZero k' k r)
    have hca : canonicalNonCoincidingCenters k' k n r hdim a =
        u + EuclideanSpace.single axis (-normalFormAlphaPos k' k r) := by
      unfold canonicalNonCoincidingCenters
      rw [dite_eq_right ha0, dite_eq_left hak, dite_eq_left hboth]
    have hcb : canonicalNonCoincidingCenters k' k n r hdim b =
        v + EuclideanSpace.single axis (normalFormAlphaZero k' k r) := by
      unfold canonicalNonCoincidingCenters
      rw [dite_eq_right hb0, dite_eq_right hbk, dite_eq_left hk, dite_eq_left hboth]
    have hsub : canonicalNonCoincidingCenters k' k n r hdim a -
        canonicalNonCoincidingCenters k' k n r hdim b = (u - v) + w := by
      rw [hca, hcb, show (u + EuclideanSpace.single axis (-normalFormAlphaPos k' k r)) -
          (v + EuclideanSpace.single axis (normalFormAlphaZero k' k r)) =
        (u - v) + (EuclideanSpace.single axis (-normalFormAlphaPos k' k r) -
          EuclideanSpace.single axis (normalFormAlphaZero k' k r)) by abel,
        single_sub_single]
    have huv_orth : ⟪u, v⟫_ℝ = 0 :=
      embedBlock_inner_eq_zero_of_disjoint (k' - 1) 0 (by omega) (by omega) (Or.inr (by omega)) _ _
    have huw_orth : ⟪u, w⟫_ℝ = 0 :=
      embedBlock_inner_single_eq_zero (k' - 1) (by omega) _
        (Or.inr (by change (k' - 1) + (k - 1 - 1) ≤ (k' - 1) + (k - 2); omega)) _
    have hvw_orth : ⟪v, w⟫_ℝ = 0 :=
      embedBlock_inner_single_eq_zero 0 (by omega) _
        (Or.inr (by change 0 + (k' - 1) ≤ (k' - 1) + (k - 2); omega)) _
    have huvw_orth : ⟪u - v, w⟫_ℝ = 0 := by rw [inner_sub_left, huw_orth, hvw_orth, sub_zero]
    have hw_sq : ‖w‖ ^ 2 = (normalFormAlphaZero k' k r + normalFormAlphaPos k' k r) ^ 2 := by
      dsimp only [w]; rw [norm_single_sq]; ring
    rw [hsub, norm_add_sq_real, huvw_orth, norm_sub_sq_real, huv_orth,
      embedBlock_norm_sq, embedBlock_norm_sq,
      stdEquilateralPoints_norm_sq hl_nn (by omega), hl_sq,
      stdEquilateralPoints_norm_sq zero_le_one hboth.1, hw_sq,
      normalFormAlphaZero_add_alphaPos_sq hboth.1 hboth.2 hsum hr]
    have hk1_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := Nat.cast_pred (by omega)
    rw [hk1_cast]
    have hk'_pos : (0 : ℝ) < (k' : ℝ) := Nat.cast_pos.mpr hboth.1
    have hk1_ne : (k : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hboth.2
      linarith
    field_simp [hk'_pos.ne', hk1_ne]
    linear_combination hden_def
  by_cases hi0 : i.1 = 0
  · have hj0 : j.1 ≠ 0 := fun h ↦ hij (Fin.ext (hi0.trans h.symm))
    have hi_eq : canonicalNonCoincidingCenters k' k n r hdim i = 0 := by
      unfold canonicalNonCoincidingCenters; exact dite_eq_left hi0
    rw [hi_eq, zero_sub, norm_neg, hnorm_zero j hj0,
      canonicalNonCoincidingRadii_def k' k r i, ite_eq_left hi0]
  · by_cases hj0 : j.1 = 0
    · have hj_eq : canonicalNonCoincidingCenters k' k n r hdim j = 0 := by
        unfold canonicalNonCoincidingCenters; exact dite_eq_left hj0
      rw [hj_eq, sub_zero, hnorm_zero i hi0,
        canonicalNonCoincidingRadii_def k' k r j, ite_eq_left hj0]
      ring
    · have hij_val : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
      by_cases hik : i.1 < k
      · by_cases hjk : j.1 < k
        · have hsub : canonicalNonCoincidingCenters k' k n r hdim i -
              canonicalNonCoincidingCenters k' k n r hdim j =
              embedBlock (k' - 1) (by omega)
                (stdEquilateralPoints (Real.sqrt (1 - 2 * r ^ 2)) (k - 1) ⟨i.1 - 1, by omega⟩ -
                  stdEquilateralPoints (Real.sqrt (1 - 2 * r ^ 2)) (k - 1)
                    ⟨j.1 - 1, by omega⟩) := by
            unfold canonicalNonCoincidingCenters
            rw [dite_eq_right hi0, dite_eq_left hik, dite_eq_right hj0, dite_eq_left hjk,
              add_sub_add_right_eq_sub, embedBlock_sub]
          have hidx_ne : (⟨i.1 - 1, by omega⟩ : Fin (k - 1)) ≠ ⟨j.1 - 1, by omega⟩ :=
            fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega
          rw [hsub, embedBlock_norm_sq, norm_sub_stdEquilateralPoints hl_nn hidx_ne, hl_sq,
            canonicalNonCoincidingRadii_def k' k r i, ite_eq_right hi0, ite_eq_left hik,
            canonicalNonCoincidingRadii_def k' k r j, ite_eq_right hj0, ite_eq_left hjk]
          ring
        · rw [hcross i j hi0 hik hjk,
            canonicalNonCoincidingRadii_def k' k r i, ite_eq_right hi0, ite_eq_left hik,
            canonicalNonCoincidingRadii_def k' k r j, ite_eq_right hj0, ite_eq_right hjk]
          ring
      · by_cases hjk : j.1 < k
        · rw [norm_sub_rev, hcross j i hj0 hjk hik,
            canonicalNonCoincidingRadii_def k' k r i, ite_eq_right hi0, ite_eq_right hik,
            canonicalNonCoincidingRadii_def k' k r j, ite_eq_right hj0, ite_eq_left hjk]
          ring
        · have hsub : canonicalNonCoincidingCenters k' k n r hdim i -
              canonicalNonCoincidingCenters k' k n r hdim j =
              embedBlock 0 (by omega)
                (stdEquilateralPoints 1 k' ⟨i.1 - k, by omega⟩ -
                  stdEquilateralPoints 1 k' ⟨j.1 - k, by omega⟩) := by
            unfold canonicalNonCoincidingCenters
            rw [dite_eq_right hi0, dite_eq_right hik, dite_eq_left hk,
              dite_eq_right hj0, dite_eq_right hjk, dite_eq_left hk,
              add_sub_add_right_eq_sub, embedBlock_sub]
          have hidx_ne : (⟨i.1 - k, by omega⟩ : Fin k') ≠ ⟨j.1 - k, by omega⟩ :=
            fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega
          rw [hsub, embedBlock_norm_sq, norm_sub_stdEquilateralPoints zero_le_one hidx_ne,
            canonicalNonCoincidingRadii_def k' k r i, ite_eq_right hi0, ite_eq_right hik,
            canonicalNonCoincidingRadii_def k' k r j, ite_eq_right hj0, ite_eq_right hjk]
          ring

/-- Every radius in `canonicalNonCoincidingRadii` lies in `[0, 1]`. -/
theorem canonicalNonCoincidingRadii_mem_Icc {k' k : ℕ} {r : ℝ} (hk : 1 ≤ k)
    (hsum : 3 ≤ k' + k) (hr : r ∈ Set.Ioo (0 : ℝ) (Real.sqrt 2 / 2)) (i : Fin (k' + k)) :
    canonicalNonCoincidingRadii k' k r i ∈ Set.Icc 0 1 := by
  have h2r : 2 * r ^ 2 < 1 := two_mul_sq_lt_one_of_mem_Ioo hr
  rw [canonicalNonCoincidingRadii_def]
  split_ifs
  · exact ⟨normalFormInnerRadius_nonneg k' k r, (normalFormInnerRadius_lt_one hk hsum hr).le⟩
  · exact ⟨hr.1.le, by nlinarith [hr.1]⟩
  · exact ⟨le_rfl, zero_le_one⟩

/-- Inverse-sum Egerváry equation for `canonicalNonCoincidingRadii`. -/
theorem sum_inv_half_sub_canonicalNonCoincidingRadii_sq {k' k : ℕ} {r : ℝ}
    (hk : 1 ≤ k) (hsum : 3 ≤ k' + k) (hr : r ∈ Set.Ioo (0 : ℝ) (Real.sqrt 2 / 2)) :
    (∑ i : Fin (k' + k), (1 / 2 - canonicalNonCoincidingRadii k' k r i ^ 2)⁻¹) = 0 := by
  have h2r : 2 * r ^ 2 < 1 := two_mul_sq_lt_one_of_mem_Ioo hr
  let z : Fin (k' + k) := ⟨0, by omega⟩
  let embPos : Fin (k - 1) ↪ Fin (k' + k) :=
    ⟨fun a ↦ ⟨a.1 + 1, by omega⟩, fun a b h ↦ by
      have hv : a.1 + 1 = b.1 + 1 := congrArg Fin.val h
      exact Fin.ext (by omega)⟩
  let embZero : Fin k' ↪ Fin (k' + k) :=
    ⟨fun b ↦ ⟨k + b.1, by omega⟩, fun a b h ↦ by
      have hv : k + a.1 = k + b.1 := congrArg Fin.val h
      exact Fin.ext (by omega)⟩
  have hdisj : Disjoint (Finset.univ.map embPos) (Finset.univ.map embZero) := by
    rw [Finset.disjoint_left]; intro j hj1 hj2
    rw [Finset.mem_map] at hj1 hj2
    rcases hj1 with ⟨a, _, ha⟩; rcases hj2 with ⟨b, _, hb⟩
    have hval : a.1 + 1 = k + b.1 := congrArg Fin.val (ha.trans hb.symm)
    omega
  have huniv : (Finset.univ : Finset (Fin (k' + k))) =
      insert z (Finset.univ.map embPos ∪ Finset.univ.map embZero) := by
    ext j
    simp only [Finset.mem_univ, true_iff, Finset.mem_insert, Finset.mem_union, Finset.mem_map,
      true_and]
    by_cases hj0 : j.1 = 0
    · exact Or.inl (Fin.ext hj0)
    · by_cases hjk : j.1 < k
      · refine Or.inr (Or.inl ⟨⟨j.1 - 1, by omega⟩, Fin.ext ?_⟩)
        change (j.1 - 1) + 1 = j.1; omega
      · refine Or.inr (Or.inr ⟨⟨j.1 - k, by omega⟩, Fin.ext ?_⟩)
        change k + (j.1 - k) = j.1; omega
  have hz_notMem : z ∉ Finset.univ.map embPos ∪ Finset.univ.map embZero := by
    simp only [Finset.mem_union, Finset.mem_map, Finset.mem_univ, true_and, not_or, not_exists]
    refine ⟨fun a h ↦ ?_, fun b h ↦ ?_⟩
    · have hv : a.1 + 1 = 0 := congrArg Fin.val h; omega
    · have hv : k + b.1 = 0 := congrArg Fin.val h; omega
  rw [huniv, Finset.sum_insert hz_notMem, Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map]
  have hp_val : ∀ a : Fin (k - 1),
      (1 / 2 - canonicalNonCoincidingRadii k' k r (embPos a) ^ 2)⁻¹ = (1 / 2 - r ^ 2)⁻¹ :=
    fun a ↦ by
      have hv : (embPos a).1 = a.1 + 1 := rfl
      rw [canonicalNonCoincidingRadii_def, ite_eq_right (by rw [hv]; omega),
        ite_eq_left (by rw [hv]; omega)]
  have hz_val : ∀ b : Fin k',
      (1 / 2 - canonicalNonCoincidingRadii k' k r (embZero b) ^ 2)⁻¹ = 2 :=
    fun b ↦ by
      have hv : (embZero b).1 = k + b.1 := rfl
      rw [canonicalNonCoincidingRadii_def, ite_eq_right (by rw [hv]; omega),
        ite_eq_right (by rw [hv]; omega)]
      norm_num
  have h0_val : (1 / 2 - canonicalNonCoincidingRadii k' k r z ^ 2)⁻¹ =
      (-((1 - 2 * r ^ 2) / (2 * normalFormDenom k' k r)))⁻¹ := by
    have hv : z.1 = 0 := rfl
    rw [canonicalNonCoincidingRadii_def, ite_eq_left hv, normalFormInnerRadius_sq hk hsum hr]
    congr 1; ring
  simp_rw [h0_val, hp_val, hz_val, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have hk1_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := Nat.cast_pred hk
  rw [hk1_cast]
  have hd_pos : 0 < normalFormDenom k' k r := normalFormDenom_pos hk hsum hr
  have h12_ne : 1 - 2 * r ^ 2 ≠ 0 := by linarith
  have hhalf_ne : 1 / 2 - r ^ 2 ≠ 0 := by linarith
  have hden_def := normalFormDenom_def k' k r
  field_simp [hd_pos.ne', h12_ne, hhalf_ne]
  linear_combination -2 * hden_def

/-- `canonicalNonCoincidingCenters` forms a full non-degenerate orthocentric system of `k' + k`
points in `ℝ^n`. -/
theorem canonicalNonCoincidingCenters_isOrthocentricSystem {k' k n : ℕ} {r : ℝ}
    (hk : 1 ≤ k) (hsum : 3 ≤ k' + k) (hr : r ∈ Set.Ioo (0 : ℝ) (Real.sqrt 2 / 2))
    (hdim : k' + k - 2 ≤ n) :
    IsOrthocentricSystem (canonicalNonCoincidingCenters k' k n r hdim ∘
      finCongr (by omega : (k' + k - 2) + 2 = k' + k)) := by
  set d := k' + k - 2
  have hd : 1 ≤ d := by omega
  let e := finCongr (by omega : d + 2 = k' + k)
  let x : Fin (d + 2) → Euc n := canonicalNonCoincidingCenters k' k n r hdim ∘ e
  let lam : Fin (d + 2) → ℝ := fun p ↦ 1 / 2 - canonicalNonCoincidingRadii k' k r (e p) ^ 2
  have h2r : 2 * r ^ 2 < 1 := two_mul_sq_lt_one_of_mem_Ioo hr
  have hr_in_gt := sqrt_two_div_two_lt_normalFormInnerRadius hk hsum hr
  have hr_in_sq_gt : 1 / 2 < normalFormInnerRadius k' k r ^ 2 := by
    have hsq := (sq_lt_sq₀ (by positivity) (normalFormInnerRadius_nonneg k' k r)).mpr hr_in_gt
    rw [div_pow, Real.sq_sqrt zero_le_two] at hsq; linarith
  have hlam_ne : ∀ p : Fin (d + 2), lam p ≠ 0 := fun p ↦ by
    dsimp [lam]; rw [canonicalNonCoincidingRadii_def]
    split_ifs
    · linarith
    · linarith
    · norm_num
  have hdist : ∀ p q : Fin (d + 2), p ≠ q → ‖x p - x q‖ ^ 2 = lam p + lam q := fun p q hpq ↦ by
    dsimp [x, lam]
    rw [canonicalNonCoincidingCenters_norm_sub_sq hk hsum hr hdim (e.injective.ne hpq)]
    ring
  have hsum_inv : ∑ p : Fin (d + 2), (lam p)⁻¹ = 0 := by
    rw [e.sum_comp (fun i ↦ (1 / 2 - canonicalNonCoincidingRadii k' k r i ^ 2)⁻¹)]
    exact sum_inv_half_sub_canonicalNonCoincidingRadii_sq hk hsum hr
  have hpos_pair : ∀ p q : Fin (d + 2), p ≠ q → 0 < lam p + lam q := fun p q hpq ↦ by
    dsimp [lam]
    have hp_rad := canonicalNonCoincidingRadii_def k' k r (e p)
    have hq_rad := canonicalNonCoincidingRadii_def k' k r (e q)
    have hneq_e : (e p).1 ≠ (e q).1 := Fin.val_ne_of_ne (e.injective.ne hpq)
    rw [hp_rad, hq_rad]
    split_ifs with hp0 hpk hq0 hqk
    · omega
    · have hlt := normalFormInnerRadius_lt_sqrt_one_sub_sq (by omega) hsum hr
      have hsq := (sq_lt_sq₀ (normalFormInnerRadius_nonneg k' k r) (Real.sqrt_nonneg _)).mpr hlt
      rw [Real.sq_sqrt (by nlinarith [hr.1])] at hsq; linarith
    · have hlt := normalFormInnerRadius_lt_one hk hsum hr
      have hsq := (sq_lt_sq₀ (normalFormInnerRadius_nonneg k' k r) zero_le_one).mpr hlt
      linarith
    · have hlt := normalFormInnerRadius_lt_sqrt_one_sub_sq (by omega) hsum hr
      have hsq := (sq_lt_sq₀ (normalFormInnerRadius_nonneg k' k r) (Real.sqrt_nonneg _)).mpr hlt
      rw [Real.sq_sqrt (by nlinarith [hr.1])] at hsq; linarith
    · linarith
    · nlinarith [hr.1]
    · have hlt := normalFormInnerRadius_lt_one hk hsum hr
      have hsq := (sq_lt_sq₀ (normalFormInnerRadius_nonneg k' k r) zero_le_one).mpr hlt
      linarith
    · nlinarith [hr.1]
    · norm_num
  have h21 := ((isOrthocentricSystem_tfae hd x).out 2 1).mp
  exact h21 ⟨lam, hlam_ne, hdist, hsum_inv, hpos_pair⟩

/-- Inner-class convex-hull property of `canonicalNonCoincidingCenters`: the origin `c 0 = 0` lies
in the convex hull of the remaining `k' + k - 1` outer centers. -/
theorem canonicalNonCoincidingCenters_zero_mem_convexHull {k' k n : ℕ} {r : ℝ}
    (hk : 1 ≤ k) (hsum : 3 ≤ k' + k) (hr : r ∈ Set.Ioo (0 : ℝ) (Real.sqrt 2 / 2))
    (hdim : k' + k - 2 ≤ n) :
    let z : Fin (k' + k) := ⟨0, by omega⟩
    canonicalNonCoincidingCenters k' k n r hdim z ∈
      convexHull ℝ
        (canonicalNonCoincidingCenters k' k n r hdim '' ({z}ᶜ : Set (Fin (k' + k)))) := by
  intro z
  have hsys := canonicalNonCoincidingCenters_isOrthocentricSystem hk hsum hr hdim
  have hd : 1 ≤ k' + k - 2 := by omega
  let e := finCongr (by omega : (k' + k - 2) + 2 = k' + k)
  set c := canonicalNonCoincidingCenters k' k n r hdim
  obtain ⟨u, hu_mem, -⟩ := existsUnique_mem_convexHull_compl_of_isOrthocentricSystem hd hsys
  have hu0 : (e u).1 = 0 := by
    by_contra hne0
    have h2r : 2 * r ^ 2 < 1 := two_mul_sq_lt_one_of_mem_Ioo hr
    have hru_sq : canonicalNonCoincidingRadii k' k r (e u) ^ 2 < 1 / 2 := by
      rw [canonicalNonCoincidingRadii_def, ite_eq_right hne0]
      split_ifs <;> nlinarith [hr.1]
    have hrange : (c ∘ e) '' ({u}ᶜ : Set (Fin ((k' + k - 2) + 2))) =
        Set.range (fun q : {q : Fin ((k' + k - 2) + 2) // q ≠ u} ↦ c (e q.1)) := by
      ext y; simp [Set.mem_image, Set.mem_range]
    rw [hrange, convexHull_range_eq_exists_affineCombination] at hu_mem
    obtain ⟨fs, w, hw_nn, hw_sum, hw_eq⟩ := hu_mem
    rw [Finset.affineCombination_eq_linear_combination fs _ w hw_sum] at hw_eq
    have hsum0 : ∑ q ∈ fs, w q • (c (e q.1) - c (e u)) = 0 := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw_sum, one_smul]
      exact sub_eq_zero.mpr hw_eq
    have hin0 : ⟪∑ q ∈ fs, w q • (c (e q.1) - c (e u)),
        ∑ m ∈ fs, w m • (c (e m.1) - c (e u))⟫_ℝ = 0 := by rw [hsum0, inner_zero_left]
    rw [sum_inner (𝕜 := ℝ)] at hin0
    simp_rw [inner_sum (𝕜 := ℝ), inner_smul_left, inner_smul_right, RCLike.conj_to_real] at hin0
    have hpair_nn : ∀ q ∈ fs, ∀ m ∈ fs,
        0 ≤ w q * (w m * ⟪c (e q.1) - c (e u), c (e m.1) - c (e u)⟫_ℝ) := by
      intro q hq m hm
      refine mul_nonneg (hw_nn q hq) (mul_nonneg (hw_nn m hm) ?_)
      by_cases hqm : q = m
      · subst hqm; rw [real_inner_self_eq_norm_sq]; positivity
      · have hqm_e : e q.1 ≠ e m.1 := e.injective.ne fun h ↦ hqm (Subtype.ext h)
        have hqu_e : e q.1 ≠ e u := e.injective.ne q.2
        have hmu_e : e m.1 ≠ e u := e.injective.ne m.2
        have hn := norm_sub_sq_real (c (e q.1) - c (e u)) (c (e m.1) - c (e u))
        rw [show (c (e q.1) - c (e u)) - (c (e m.1) - c (e u)) = c (e q.1) - c (e m.1) by abel,
          canonicalNonCoincidingCenters_norm_sub_sq hk hsum hr hdim hqu_e,
          canonicalNonCoincidingCenters_norm_sub_sq hk hsum hr hdim hmu_e,
          canonicalNonCoincidingCenters_norm_sub_sq hk hsum hr hdim hqm_e] at hn
        linarith
    obtain ⟨q₀, hq₀, hwq₀⟩ : ∃ q₀ ∈ fs, 0 < w q₀ := by
      by_contra! hall; linarith [Finset.sum_nonpos hall]
    have hrow0 := (Finset.sum_eq_zero_iff_of_nonneg fun q hq ↦
      Finset.sum_nonneg fun m hm ↦ hpair_nn q hq m hm).mp hin0 q₀ hq₀
    have hdiag0 := (Finset.sum_eq_zero_iff_of_nonneg fun m hm ↦
      hpair_nn q₀ hq₀ m hm).mp hrow0 q₀ hq₀
    rw [real_inner_self_eq_norm_sq] at hdiag0
    have hne_vec : (c ∘ e) q₀.1 - (c ∘ e) u ≠ 0 :=
      sub_ne_zero.mpr ((hsys.injective hd).ne q₀.2)
    dsimp only [Function.comp_apply] at hne_vec
    linarith [mul_pos hwq₀ (mul_pos hwq₀ (pow_pos (norm_pos_iff.mpr hne_vec) 2))]
  have heu : e u = z := Fin.ext hu0
  have himg : (c ∘ e) '' ({u}ᶜ : Set (Fin ((k' + k - 2) + 2))) =
      c '' ({z}ᶜ : Set (Fin (k' + k))) := by
    ext y
    simp only [Set.mem_image, Function.comp_apply, Set.mem_compl_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨q, hqu, hy⟩ ↦ ⟨e q, fun hez ↦ hqu (e.injective (hez.trans heu.symm)), hy⟩,
      fun ⟨j, hjz, hy⟩ ↦ ⟨e.symm j, fun hqu ↦ hjz (by rw [← e.apply_symm_apply j, hqu, heu]),
        by simp [hy]⟩⟩
  change c z ∈ convexHull ℝ (c '' ({z}ᶜ : Set (Fin (k' + k))))
  rw [← himg, ← heu]
  exact hu_mem

/-- The `k' + k - 1` outer centers of `canonicalNonCoincidingCenters` (indices `j ≠ 0`) are
affinely independent. -/
theorem canonicalNonCoincidingCenters_outer_affineIndependent {k' k n : ℕ} {r : ℝ}
    (hk : 1 ≤ k) (hsum : 3 ≤ k' + k) (hr : r ∈ Set.Ioo (0 : ℝ) (Real.sqrt 2 / 2))
    (hdim : k' + k - 2 ≤ n) :
    let z : Fin (k' + k) := ⟨0, by omega⟩
    AffineIndependent ℝ
      (fun j : {j : Fin (k' + k) // j ≠ z} ↦ canonicalNonCoincidingCenters k' k n r hdim j.1) := by
  intro z
  have hsys := canonicalNonCoincidingCenters_isOrthocentricSystem hk hsum hr hdim
  let e := finCongr (by omega : (k' + k - 2) + 2 = k' + k)
  have hind0 : AffineIndependent ℝ
      ((canonicalNonCoincidingCenters k' k n r hdim ∘ e) ∘
        (0 : Fin ((k' + k - 2) + 2)).succAbove) :=
    (hsys 0).1
  let emb : {j : Fin (k' + k) // j ≠ z} ↪ Fin (k' + k - 2 + 1) :=
    ⟨fun j ↦ ⟨j.1.1 - 1, by
        have hj0 : j.1.1 ≠ 0 := fun h ↦ j.2 (Fin.ext h)
        omega⟩,
      fun a b h ↦ by
        have hv : a.1.1 - 1 = b.1.1 - 1 := congrArg Fin.val h
        have ha0 : a.1.1 ≠ 0 := fun h0 ↦ a.2 (Fin.ext h0)
        have hb0 : b.1.1 ≠ 0 := fun h0 ↦ b.2 (Fin.ext h0)
        exact Subtype.ext (Fin.ext (by omega))⟩
  have hcomp : (fun j : {j : Fin (k' + k) // j ≠ z} ↦
        canonicalNonCoincidingCenters k' k n r hdim j.1) =
      ((canonicalNonCoincidingCenters k' k n r hdim ∘ e) ∘
        (0 : Fin ((k' + k - 2) + 2)).succAbove) ∘ emb := by
    funext j
    dsimp only [Function.comp_apply]
    apply congrArg (canonicalNonCoincidingCenters k' k n r hdim)
    have hj0 : j.1.1 ≠ 0 := fun h ↦ j.2 (Fin.ext h)
    apply Fin.ext
    change j.1.1 = (j.1.1 - 1) + 1
    omega
  rw [hcomp]
  exact hind0.comp_embedding emb

/-- The affine direction of `canonicalNonCoincidingCenters` has dimension `k' + k - 2`. -/
theorem finrank_vectorSpan_canonicalNonCoincidingCenters {k' k n : ℕ} {r : ℝ}
    (hk : 1 ≤ k) (hsum : 3 ≤ k' + k) (hr : r ∈ Set.Ioo (0 : ℝ) (Real.sqrt 2 / 2))
    (hdim : k' + k - 2 ≤ n) :
    Module.finrank ℝ (vectorSpan ℝ (Set.range (canonicalNonCoincidingCenters k' k n r hdim))) =
      k' + k - 2 := by
  have hsys := canonicalNonCoincidingCenters_isOrthocentricSystem hk hsum hr hdim
  let e := finCongr (by omega : (k' + k - 2) + 2 = k' + k)
  have hrange : Set.range (canonicalNonCoincidingCenters k' k n r hdim ∘ e) =
      Set.range (canonicalNonCoincidingCenters k' k n r hdim) := e.surjective.range_comp _
  rw [← hrange]
  obtain ⟨hind0, ho0⟩ := hsys 0
  have hspan : affineSpan ℝ (Set.range ((canonicalNonCoincidingCenters k' k n r hdim ∘ e) ∘
      (0 : Fin ((k' + k - 2) + 2)).succAbove)) =
      affineSpan ℝ (Set.range (canonicalNonCoincidingCenters k' k n r hdim ∘ e)) := by
    refine le_antisymm (affineSpan_mono ℝ (Set.range_comp_subset_range _ _)) ?_
    rw [affineSpan_le]; rintro _ ⟨p, rfl⟩
    by_cases hp0 : p = 0
    · exact hp0 ▸ ho0.mem_affineSpan
    · obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hp0
      exact ha ▸ mem_affineSpan ℝ (Set.mem_range_self a)
  rw [← direction_affineSpan, ← hspan, direction_affineSpan,
    hind0.finrank_vectorSpan (Fintype.card_fin ((k' + k - 2) + 1))]

/-! ### Section 3: Off-by-One Simplex-Index Discrepancy Witness -/

/-- At `(k', k) = (2, 1)` and `r = 1 / 2`, `normalFormInnerRadius 2 1 (1 / 2)` equals `√(3 / 4)`
whereas the unshifted expression
`√(1 / 2 + (1 - 2 * r ^ 2) / (2 * (k + k' - 2 * k' * r ^ 2 - 2 * r ^ 2 + 1)))` evaluates to
`√(5 / 8) ≠ √(3 / 4)`. -/
theorem canonicalInnerRadius_two_one_ne_unshifted :
    normalFormInnerRadius 2 1 (1 / 2) = Real.sqrt (3 / 4) ∧
    normalFormInnerRadius 2 1 (1 / 2) ≠
      Real.sqrt (1 / 2 + (1 - 2 * (1 / 2 : ℝ) ^ 2) /
        (2 * ((1 : ℝ) + 2 - 2 * 2 * (1 / 2 : ℝ) ^ 2 - 2 * (1 / 2 : ℝ) ^ 2 + 1))) := by
  have hr : (1 / 2 : ℝ) ∈ Set.Ioo 0 (Real.sqrt 2 / 2) := by
    refine ⟨by norm_num, ?_⟩
    rw [← sq_lt_sq₀ (by norm_num) (by positivity), div_pow, div_pow, Real.sq_sqrt zero_le_two]
    norm_num
  have heq : normalFormInnerRadius 2 1 (1 / 2) = Real.sqrt (3 / 4) := by
    rw [normalFormInnerRadius_one_eq (by decide) hr]
    norm_num
  refine ⟨heq, ?_⟩
  rw [heq]
  intro hbad
  have hsq := congrArg (· ^ 2) hbad
  rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

/-- Geometric witness: for *every* equidistant spacing `Y : EquidistantSpacing 3 n` whose classes
`1` and `2` have radius `0` and whose class `0` is an inner class (`(k', k) = (2, 1)`),
`Y.radius 0` equals `√(3 / 4)` and never equals the unshifted value `√(5 / 8)`. -/
theorem no_spacing_two_zero_one_pos_inner_radius_unshifted {n : ℕ} (Y : EquidistantSpacing 3 n)
    (hin : Y.IsInnerClass 0) (hr1 : Y.radius 1 = 0) (hr2 : Y.radius 2 = 0) :
    Y.radius 0 = Real.sqrt (3 / 4) ∧ Y.radius 0 ≠ Real.sqrt (5 / 8) := by
  have h12 : ‖Y.center 1 - Y.center 2‖ ^ 2 = 1 := by
    rw [Y.norm_center_sub_center_sq (by decide), hr1, hr2]; ring
  have h01 : ‖Y.center 0 - Y.center 1‖ ^ 2 = 1 - Y.radius 0 ^ 2 := by
    rw [Y.norm_center_sub_center_sq (by decide), hr1]; ring
  have h02 : ‖Y.center 0 - Y.center 2‖ ^ 2 = 1 - Y.radius 0 ^ 2 := by
    rw [Y.norm_center_sub_center_sq (by decide), hr2]; ring
  rw [EquidistantSpacing.isInnerClass_iff] at hin
  have himg : Y.center '' ({(0 : Fin 3)}ᶜ : Set (Fin 3)) = {Y.center 1, Y.center 2} := by
    ext x
    simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_insert_iff]
    constructor
    · rintro ⟨i, hi0, rfl⟩
      fin_cases i
      · exact absurd rfl hi0
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨1, by decide, rfl⟩
      · exact ⟨2, by decide, rfl⟩
  rw [himg, convexHull_pair] at hin
  rcases hin with ⟨a, b, ha, hb, hab, hcomb⟩
  have hdiff : Y.center 0 - Y.center 1 = b • (Y.center 2 - Y.center 1) := by
    calc Y.center 0 - Y.center 1
        = (a • Y.center 1 + b • Y.center 2) - (a + b) • Y.center 1 := by
          rw [hcomb, hab, one_smul]
      _ = b • (Y.center 2 - Y.center 1) := by module
  have hdiff2 : Y.center 0 - Y.center 2 = a • (Y.center 1 - Y.center 2) := by
    calc Y.center 0 - Y.center 2
        = (a • Y.center 1 + b • Y.center 2) - (a + b) • Y.center 2 := by
          rw [hcomb, hab, one_smul]
      _ = a • (Y.center 1 - Y.center 2) := by module
  have hb_sq : ‖Y.center 0 - Y.center 1‖ ^ 2 = b ^ 2 := by
    rw [hdiff, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_sub_rev, h12, mul_one]
  have ha_sq : ‖Y.center 0 - Y.center 2‖ ^ 2 = a ^ 2 := by
    rw [hdiff2, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, h12, mul_one]
  have hab_eq : a = b := (sq_eq_sq₀ ha hb).mp (ha_sq.symm.trans (h02.trans (h01.symm.trans hb_sq)))
  have hb_val : b = 1 / 2 := by linarith
  have hr0_sq : Y.radius 0 ^ 2 = 3 / 4 := by nlinarith [h01, hb_sq, hb_val]
  have hr0_eq : Y.radius 0 = Real.sqrt (3 / 4) :=
    (sq_eq_sq₀ (Y.radius_nonneg 0) (Real.sqrt_nonneg _)).mp
      (hr0_sq.trans (Real.sq_sqrt (by norm_num)).symm)
  refine ⟨hr0_eq, ?_⟩
  rw [hr0_eq]
  intro hbad
  have hsq := congrArg (· ^ 2) hbad
  rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

end Papers.arxiv_2602_18440

end
