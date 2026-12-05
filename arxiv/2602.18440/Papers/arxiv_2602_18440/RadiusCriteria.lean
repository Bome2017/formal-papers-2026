module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Puthawala, "Maximal Equidistant
   Spacings", arXiv:2602.18440v1, https://arxiv.org/abs/2602.18440v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_18440.Isometries
public import Papers.arxiv_2602_18440.SignatureCombinatorics

/-!
# Radius Criteria, Equilateral Normal Form Predicate, and Geometric Signature Extraction

This module formalizes the radius criteria for coinciding centers and inner classes of maximal
equidistant spacings, existence of solutions to the outer-inner extent equation, the equilateral
normal form predicate, and the geometric signature maps (`signature` and `sortedSignature`) from
Subsections 2.6 and 2.7 of Michael Puthawala, *Maximal Equidistant Spacings*
(`arXiv:2602.18440v1`), under standard Lean axioms.

## Main declarations

* `EquidistantSpacing.IsMaximal.sqrt_two_div_two_le_radius_of_isInnerClass`,
  `EquidistantSpacing.IsMaximal.exists_isInnerClass_and_sqrt_two_div_two_le_radius`,
  `Papers.arxiv_2602_18440.exampleRhombus_inner_radius_lt`: inner-class radius bounds and $I = 2$
  sharpness witness.
* `Papers.arxiv_2602_18440.EquidistantSpacing.IsMaximal.centersCoincide_iff_exists_radius_eq`,
  `Papers.arxiv_2602_18440.EquidistantSpacing.IsMaximal.not_centersCoincide_iff_exists_radius_gt`,
  `Papers.arxiv_2602_18440.EquidistantSpacing.IsMaximalNonCoinciding.isInnerClass_tfae`:
  radius characterizations of coinciding centers and inner classes.
* `Papers.arxiv_2602_18440.exists_inner_radius_of_le_half`,
  `Papers.arxiv_2602_18440.exists_inner_radius_of_extent_sq`: existence of solutions to the
  outer-inner extent equation.
* `Papers.arxiv_2602_18440.EquidistantSpacing.IsEquilateralNormalForm`: equilateral normal form
  predicate on maximal equidistant spacings.
* `Papers.arxiv_2602_18440.EquidistantSpacing.signature`,
  `Papers.arxiv_2602_18440.EquidistantSpacing.sortedSignature`: geometric signature and
  fully-sorted signature maps from `EquidistantSpacing I n` to `SpacingSignature`.
* `Papers.arxiv_2602_18440.IsInnerSquashStretchIsoBy`,
  `Papers.arxiv_2602_18440.AreInnerSquashStretchIsomorphic`,
  `Papers.arxiv_2602_18440.AreInnerSpacingIsometric`,
  `Papers.arxiv_2602_18440.MaxSpacingInnerIsoClass`,
  `Papers.arxiv_2602_18440.MaxSpacingNeqInnerIsoClass`: inner-class-preserving squash-and-stretch
  and spacing isometry equivalences and maximal quotient carriers.

## Source correspondence

* `\label{cor:nec-conditions-on-radius-for-maximal-equidistant-spacing}`,
  `\label{lem:existence-of-soln-to-extent-condition}`:
  `EquidistantSpacing.IsMaximal.sqrt_two_div_two_le_radius_of_isInnerClass`,
  `EquidistantSpacing.IsMaximal.exists_isInnerClass_and_sqrt_two_div_two_le_radius`,
  `exampleRhombus_inner_radius_lt`,
  `EquidistantSpacing.IsMaximal.centersCoincide_iff_exists_radius_eq`,
  `EquidistantSpacing.IsMaximal.centersCoincide_iff_forall_radius_eq`,
  `EquidistantSpacing.IsMaximal.not_centersCoincide_iff_exists_radius_gt`,
  `EquidistantSpacing.IsMaximalNonCoinciding.isInnerClass_tfae`,
  `EquidistantSpacing.IsMaximalNonCoinciding.isInnerClass_iff_forall_radius_le`,
  `exists_inner_radius_of_le_half`, `exists_inner_radius_of_extent_sq`.
* `\label{def:equilateral-normal-form}`: `EquidistantSpacing.IsEquilateralNormalForm`.
* `\label{def:signagure-of-equidistant-spacing}`,
  `\label{prop:sig-as-a-map-on-iso-classes-of-mps}`:
  `EquidistantSpacing.signature`, `EquidistantSpacing.sortedSignature`,
  `IsInnerSquashStretchIsoBy`, `AreInnerSquashStretchIsomorphic`, `AreInnerSpacingIsometric`,
  `MaxSpacingInnerIsoClass`, `MaxSpacingNeqInnerIsoClass`.

## Formalization Notes

* In `\label{cor:nec-conditions-on-radius-for-maximal-equidistant-spacing}` (`arXiv:2602.18440v1`),
  every inner class satisfies $r_i \ge \sqrt{2}/2$ when $I \ge 3$, whereas at $I = 2$ (where both
  classes are inner since their centers coincide) at least one class satisfies $r_i \ge \sqrt{2}/2$
  while the other can have $r_i < \sqrt{2}/2$ (`exampleRhombus_inner_radius_lt`).
-/

public section

noncomputable section

open Affine AffineSubspace EuclideanGeometry Finset Function Module Submodule
open scoped Pointwise InnerProductSpace RealInnerProductSpace EuclideanSpace

namespace Papers.arxiv_2602_18440

/-! ### Section 1: Radius Criteria for Maximal Spacings and Extent Equation -/

namespace EquidistantSpacing

variable {I n : ℕ}

/-- In a maximal equidistant spacing with `3 ≤ I`, if any class has radius `√2 / 2`, then all
centers coincide. -/
theorem IsMaximal.centersCoincide_of_radius_eq {Y : EquidistantSpacing I n} (hY : Y.IsMaximal)
    (hI : 3 ≤ I) {i : Fin I} (hr : Y.radius i = Real.sqrt 2 / 2) : Y.CentersCoincide := by
  let j : Fin I := if i = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hij : i ≠ j := by
    dsimp only [j]; split_ifs with hi0 <;> [(rw [hi0]; simp [Fin.ext_iff]); exact hi0]
  have hproj : Y.projCenterCompl (by omega) j = Y.center i :=
    (Y.projCenterCompl_eq_center_iff_radius_eq hI hij).mpr hr
  rw [hY.projCenterCompl_eq_center (by omega) j] at hproj
  exact hY.centersCoincide_of_center_eq hij.symm hproj

/-- In a non-coinciding maximal spacing, the inner class has radius strictly greater than
`√2 / 2`. -/
theorem IsMaximalNonCoinciding.sqrt_two_div_two_lt_radius_of_isInnerClass
    {Y : EquidistantSpacing I n} (hY : Y.IsMaximalNonCoinciding) {i : Fin I}
    (hi : Y.IsInnerClass i) : Real.sqrt 2 / 2 < Y.radius i := by
  by_contra! hle
  have hri_sq : Y.radius i ^ 2 ≤ 1 / 2 := by
    have hsq := sq_le_sq₀ (Y.radius_nonneg i) (by positivity) |>.mpr hle
    rw [div_pow, Real.sq_sqrt zero_le_two] at hsq; linarith
  have hmem : Y.center i ∈ convexHull ℝ (Set.range fun j : {j : Fin I // j ≠ i} ↦ Y.center j.1) :=
    by rw [isInnerClass_iff] at hi; convert hi using 2; ext x; simp
  rw [convexHull_range_eq_exists_affineCombination] at hmem
  obtain ⟨fs, w, hw_nonneg, hw_sum, hw_eq⟩ := hmem
  rw [Finset.affineCombination_eq_linear_combination fs _ w hw_sum] at hw_eq
  have hsum0 : ∑ j ∈ fs, w j • (Y.center j.1 - Y.center i) = 0 := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw_sum, one_smul, hw_eq,
      sub_self]
  have hin0 : ⟪∑ j ∈ fs, w j • (Y.center j.1 - Y.center i),
      ∑ k ∈ fs, w k • (Y.center k.1 - Y.center i)⟫_ℝ = 0 := by rw [hsum0, inner_zero_left]
  rw [sum_inner (𝕜 := ℝ)] at hin0
  simp_rw [inner_sum (𝕜 := ℝ), inner_smul_left, inner_smul_right, RCLike.conj_to_real] at hin0
  have hpair_nonneg : ∀ j ∈ fs, ∀ k ∈ fs,
      0 ≤ w j * (w k * ⟪Y.center j.1 - Y.center i, Y.center k.1 - Y.center i⟫_ℝ) := by
    intro j hj k hk
    refine mul_nonneg (hw_nonneg j hj) (mul_nonneg (hw_nonneg k hk) ?_)
    by_cases hjk : j = k
    · subst hjk; rw [real_inner_self_eq_norm_sq]; positivity
    · have hjk_val : j.1 ≠ k.1 := fun h ↦ hjk (Subtype.ext h)
      have hn := norm_sub_sq_real (Y.center j.1 - Y.center i) (Y.center k.1 - Y.center i)
      rw [show (Y.center j.1 - Y.center i) - (Y.center k.1 - Y.center i) =
            Y.center j.1 - Y.center k.1 by abel,
        Y.norm_center_sub_center_sq j.2, Y.norm_center_sub_center_sq k.2,
        Y.norm_center_sub_center_sq hjk_val] at hn; linarith
  obtain ⟨j₀, hj₀, hwj₀⟩ : ∃ j₀ ∈ fs, 0 < w j₀ := by
    by_contra! hall; linarith [Finset.sum_nonpos hall]
  have hrow0 := (Finset.sum_eq_zero_iff_of_nonneg fun j hj ↦
    Finset.sum_nonneg fun k hk ↦ hpair_nonneg j hj k hk).mp hin0 j₀ hj₀
  have hdiag0 := (Finset.sum_eq_zero_iff_of_nonneg fun k hk ↦
    hpair_nonneg j₀ hj₀ k hk).mp hrow0 j₀ hj₀
  rw [real_inner_self_eq_norm_sq] at hdiag0
  have hne : Y.center j₀.1 - Y.center i ≠ 0 := sub_ne_zero.mpr (hY.center_injective.ne j₀.2)
  linarith [mul_pos hwj₀ (mul_pos hwj₀ (pow_pos (norm_pos_iff.mpr hne) 2))]

/-- Necessary radius condition for maximal equidistant spacings (`3 ≤ I`): every inner class `i`
satisfies `√2 / 2 ≤ Y.radius i`. -/
theorem IsMaximal.sqrt_two_div_two_le_radius_of_isInnerClass {Y : EquidistantSpacing I n}
    (hY : Y.IsMaximal) (hI : 3 ≤ I) {i : Fin I} (hi : Y.IsInnerClass i) :
    Real.sqrt 2 / 2 ≤ Y.radius i := by
  by_cases hc : Y.CentersCoincide
  · exact (hc.radius_eq_sqrt_two_div_two hI i).ge
  · exact (IsMaximalNonCoinciding.sqrt_two_div_two_lt_radius_of_isInnerClass ⟨hY, hc⟩ hi).le

/-- Two-class maximal equidistant spacings (`I = 2`) always possess an inner class of radius at
least `√2 / 2`. -/
theorem IsMaximal.exists_isInnerClass_and_sqrt_two_div_two_le_radius {Y : EquidistantSpacing 2 n}
    (hY : Y.IsMaximal) : ∃ i : Fin 2, Y.IsInnerClass i ∧ Real.sqrt 2 / 2 ≤ Y.radius i := by
  have hc : Y.CentersCoincide := by
    by_contra hnc; exact absurd (IsMaximalNonCoinciding.three_le ⟨hY, hnc⟩) (by decide)
  have hsum : Y.radius 0 ^ 2 + Y.radius 1 ^ 2 = 1 := by
    have e := Y.norm_center_sub_center_sq (by decide : (0 : Fin 2) ≠ 1)
    rw [hc 0 1, sub_self, norm_zero] at e; linarith
  rcases le_total (1 / 2 : ℝ) (Y.radius 0 ^ 2) with h0 | h1
  · refine ⟨0, hc.isInnerClass (by decide) 0, ?_⟩
    rw [← sq_le_sq₀ (by positivity) (Y.radius_nonneg 0), div_pow, Real.sq_sqrt zero_le_two]
    linarith
  · refine ⟨1, hc.isInnerClass (by decide) 1, ?_⟩
    rw [← sq_le_sq₀ (by positivity) (Y.radius_nonneg 1), div_pow, Real.sq_sqrt zero_le_two]
    linarith

/-- Determination of center coincidence for maximal spacings (`3 ≤ I`, existential form):
`Y.CentersCoincide` holds iff some class has radius `√2 / 2`. -/
theorem IsMaximal.centersCoincide_iff_exists_radius_eq {Y : EquidistantSpacing I n}
    (hY : Y.IsMaximal) (hI : 3 ≤ I) :
    Y.CentersCoincide ↔ ∃ i : Fin I, Y.radius i = Real.sqrt 2 / 2 :=
  ⟨fun hc ↦ ⟨⟨0, Y.one_le⟩, hc.radius_eq_sqrt_two_div_two hI _⟩,
    fun ⟨_, hr⟩ ↦ hY.centersCoincide_of_radius_eq hI hr⟩

/-- Determination of center coincidence for maximal spacings (`3 ≤ I`, universal form):
`Y.CentersCoincide` holds iff every class has radius `√2 / 2`. -/
theorem IsMaximal.centersCoincide_iff_forall_radius_eq {Y : EquidistantSpacing I n}
    (hY : Y.IsMaximal) (hI : 3 ≤ I) :
    Y.CentersCoincide ↔ ∀ i : Fin I, Y.radius i = Real.sqrt 2 / 2 :=
  ⟨fun hc i ↦ hc.radius_eq_sqrt_two_div_two hI i,
    fun hall ↦ hY.centersCoincide_of_radius_eq hI (hall ⟨0, Y.one_le⟩)⟩

/-- Determination of non-coinciding centers for maximal spacings (`3 ≤ I`): `¬ Y.CentersCoincide`
holds iff some class has radius strictly greater than `√2 / 2`. -/
theorem IsMaximal.not_centersCoincide_iff_exists_radius_gt {Y : EquidistantSpacing I n}
    (hY : Y.IsMaximal) (hI : 3 ≤ I) :
    ¬ Y.CentersCoincide ↔ ∃ i : Fin I, Real.sqrt 2 / 2 < Y.radius i := by
  refine ⟨fun hnc ↦ ?_, fun ⟨i, hgt⟩ hc ↦ ?_⟩
  · have hYnc : Y.IsMaximalNonCoinciding := ⟨hY, hnc⟩
    obtain ⟨i, hi, -⟩ := hYnc.existsUnique_isInnerClass
    exact ⟨i, hYnc.sqrt_two_div_two_lt_radius_of_isInnerClass hi⟩
  · linarith [hc.radius_eq_sqrt_two_div_two hI i]

/-- Three-way characterization of the inner class in a non-coinciding maximal spacing:
1. `Y.IsInnerClass i`;
2. `√2 / 2 < Y.radius i`;
3. `∀ j ≠ i, Y.radius j < Y.radius i`. -/
theorem IsMaximalNonCoinciding.isInnerClass_tfae {Y : EquidistantSpacing I n}
    (hY : Y.IsMaximalNonCoinciding) (i : Fin I) :
    List.TFAE
      [Y.IsInnerClass i,
       Real.sqrt 2 / 2 < Y.radius i,
       ∀ j : Fin I, j ≠ i → Y.radius j < Y.radius i] := by
  tfae_have 1 → 2 := hY.sqrt_two_div_two_lt_radius_of_isInnerClass
  tfae_have 2 → 3 := fun hgt j hji ↦ by
    have hsq := sq_lt_sq₀ (by positivity) (Y.radius_nonneg i) |>.mpr hgt
    rw [div_pow, Real.sq_sqrt zero_le_two] at hsq
    have hnorm := Y.norm_center_sub_center_sq hji
    have hlt_sq : Y.radius j ^ 2 < Y.radius i ^ 2 := by
      nlinarith [sq_nonneg ‖Y.center j - Y.center i‖]
    exact (sq_lt_sq₀ (Y.radius_nonneg j) (Y.radius_nonneg i)).mp hlt_sq
  tfae_have 3 → 1 := fun hmax ↦ by
    obtain ⟨i₀, hi₀, -⟩ := hY.existsUnique_isInnerClass
    by_cases hii₀ : i = i₀
    · exact hii₀ ▸ hi₀
    · have hi₀_gt := hY.sqrt_two_div_two_lt_radius_of_isInnerClass hi₀
      have hsq := sq_lt_sq₀ (by positivity) (Y.radius_nonneg i₀) |>.mpr hi₀_gt
      rw [div_pow, Real.sq_sqrt zero_le_two] at hsq
      have hnorm := Y.norm_center_sub_center_sq hii₀
      have hlt_i : Y.radius i ^ 2 < Y.radius i₀ ^ 2 := by
        nlinarith [sq_nonneg ‖Y.center i - Y.center i₀‖]
      linarith [(sq_lt_sq₀ (Y.radius_nonneg i) (Y.radius_nonneg i₀)).mp hlt_i,
        hmax i₀ (Ne.symm hii₀)]
  tfae_finish

/-- Radius characterization (`> √2 / 2`) of the inner class in `Y.IsMaximalNonCoinciding`. -/
theorem IsMaximalNonCoinciding.isInnerClass_iff_radius_gt {Y : EquidistantSpacing I n}
    (hY : Y.IsMaximalNonCoinciding) (i : Fin I) :
    Y.IsInnerClass i ↔ Real.sqrt 2 / 2 < Y.radius i :=
  (hY.isInnerClass_tfae i).out 1 2

/-- Strict argmax characterization of the inner class in `Y.IsMaximalNonCoinciding`. -/
theorem IsMaximalNonCoinciding.isInnerClass_iff_forall_radius_lt {Y : EquidistantSpacing I n}
    (hY : Y.IsMaximalNonCoinciding) (i : Fin I) :
    Y.IsInnerClass i ↔ ∀ j : Fin I, j ≠ i → Y.radius j < Y.radius i :=
  (hY.isInnerClass_tfae i).out 1 3

/-- Weak-inequality argmax characterization of the inner class in `Y.IsMaximalNonCoinciding`:
`Y.IsInnerClass i ↔ ∀ j, Y.radius j ≤ Y.radius i`. -/
theorem IsMaximalNonCoinciding.isInnerClass_iff_forall_radius_le {Y : EquidistantSpacing I n}
    (hY : Y.IsMaximalNonCoinciding) (i : Fin I) :
    Y.IsInnerClass i ↔ ∀ j : Fin I, Y.radius j ≤ Y.radius i := by
  rw [hY.isInnerClass_iff_forall_radius_lt i]
  refine ⟨fun h j ↦ if hji : j = i then hji ▸ le_rfl else (h j hji).le, fun hle ↦ ?_⟩
  obtain ⟨i₀, hi₀, -⟩ := hY.existsUnique_isInnerClass
  have hi₀_lt := (hY.isInnerClass_iff_forall_radius_lt i₀).mp hi₀
  obtain rfl : i = i₀ := by by_contra hne; linarith [hi₀_lt i hne, hle i₀]
  exact hi₀_lt

/-- Every non-inner class of a non-coinciding maximal spacing has radius strictly less than
`√2 / 2`. -/
theorem IsMaximalNonCoinciding.radius_lt_sqrt_two_div_two_of_isNonInnerClass
    {Y : EquidistantSpacing I n} (hY : Y.IsMaximalNonCoinciding) {j : Fin I}
    (hj : Y.IsNonInnerClass j) : Y.radius j < Real.sqrt 2 / 2 := by
  obtain ⟨i₀, hi₀, -⟩ := hY.existsUnique_isInnerClass
  have hji₀ : j ≠ i₀ := fun h ↦ hj (h ▸ hi₀)
  have hi₀_gt := hY.sqrt_two_div_two_lt_radius_of_isInnerClass hi₀
  have hsq := sq_lt_sq₀ (by positivity) (Y.radius_nonneg i₀) |>.mpr hi₀_gt
  rw [div_pow, Real.sq_sqrt zero_le_two] at hsq
  have hnorm := Y.norm_center_sub_center_sq hji₀
  have hlt : Y.radius j ^ 2 < (Real.sqrt 2 / 2) ^ 2 := by
    rw [div_pow, Real.sq_sqrt zero_le_two]
    nlinarith [sq_nonneg ‖Y.center j - Y.center i₀‖]
  exact (sq_lt_sq₀ (Y.radius_nonneg j) (by positivity)).mp hlt

end EquidistantSpacing

/-- Sharpness of `3 ≤ I` for universal inner-class radius bounds: in `exampleStretchedRhombus`
(`I = 2`), both classes are inner classes (since centers coincide at `0`), yet class `0` has radius
`3 / 5 < √2 / 2`. -/
theorem exampleRhombus_inner_radius_lt :
    exampleStretchedRhombus.IsMaximal ∧ exampleStretchedRhombus.IsInnerClass 0 ∧
      exampleStretchedRhombus.radius 0 < Real.sqrt 2 / 2 := by
  have hmaxc := isMaximalCoinciding_exampleStretchedRhombus
  have hr0 : exampleStretchedRhombus.radius 0 = 3 / 5 := by simp
  refine ⟨hmaxc.1, hmaxc.2.isInnerClass (by decide) 0, ?_⟩
  rw [hr0, ← sq_lt_sq₀ (by norm_num) (by positivity), div_pow, div_pow, Real.sq_sqrt zero_le_two]
  norm_num

/-- Existence of an inner radius `r_in ∈ [√2 / 2, √(1 - r_out ^ 2))` solving the outer-inner
extent equation `γ = 1 - r_in ^ 2 - (2 * r_in ^ 2 - 1) ^ 2 / (4 * (1 - r_in ^ 2 - r_out ^ 2))`
whenever `γ ≤ 1 / 2` and `r_out ∈ [0, √2 / 2)`. -/
theorem exists_inner_radius_of_le_half {γ r_out : ℝ} (hγ : γ ≤ 1 / 2)
    (hr_out0 : 0 ≤ r_out) (hr_out : r_out < Real.sqrt 2 / 2) :
    ∃ r_in : ℝ, Real.sqrt 2 / 2 ≤ r_in ∧ r_in < Real.sqrt (1 - r_out ^ 2) ∧
      γ = 1 - r_in ^ 2 - (2 * r_in ^ 2 - 1) ^ 2 / (4 * (1 - r_in ^ 2 - r_out ^ 2)) := by
  obtain ⟨a, ha_def⟩ : ∃ a : ℝ, a = r_out ^ 2 := ⟨r_out ^ 2, rfl⟩
  have ha_lt : a < 1 / 2 := by
    have hsq := sq_lt_sq₀ hr_out0 (by positivity) |>.mpr hr_out
    rw [div_pow, Real.sq_sqrt zero_le_two, ← ha_def] at hsq; linarith
  have hden_pos : 0 < 4 * (1 - a - γ) := by linarith
  obtain ⟨x, hx_lin⟩ : ∃ x : ℝ, 4 * (1 - a - γ) * x = 3 - 4 * a - 4 * (1 - a) * γ :=
    ⟨(3 - 4 * a - 4 * (1 - a) * γ) / (4 * (1 - a - γ)), mul_div_cancel₀ _ hden_pos.ne'⟩
  have hx_sub_half : 4 * (1 - a - γ) * (x - 1 / 2) = (1 - 2 * a) * (1 - 2 * γ) := by
    linear_combination hx_lin
  have hx_ge_half : 1 / 2 ≤ x := by
    have hnn : 0 ≤ 4 * (1 - a - γ) * (x - 1 / 2) := by
      rw [hx_sub_half]; exact mul_nonneg (by linarith) (by linarith)
    nlinarith
  have h1ma_sub_x : 4 * (1 - a - γ) * (1 - a - x) = (1 - 2 * a) ^ 2 := by
    linear_combination -hx_lin
  have hx_lt_1ma : x < 1 - a := by
    have hpos : 0 < 4 * (1 - a - γ) * (1 - a - x) := by
      rw [h1ma_sub_x]; exact pow_pos (by linarith) 2
    nlinarith
  let r_in := Real.sqrt x
  have hrin_sq : r_in ^ 2 = x := Real.sq_sqrt (by linarith)
  refine ⟨r_in, ?_, ?_, ?_⟩
  · rw [← sq_le_sq₀ (by positivity) (Real.sqrt_nonneg x), hrin_sq, div_pow,
      Real.sq_sqrt zero_le_two]; linarith
  · rw [← ha_def]; exact Real.sqrt_lt_sqrt (by linarith) hx_lt_1ma
  · rw [hrin_sq, ← ha_def]
    have h1xa : 1 - x - a ≠ 0 := by linarith
    field_simp [h1xa]
    nlinarith [hx_lin]

/-- Extent-form specialization: for any `ext ∈ [0, √2 / 2]` and `r_out ∈ [0, √2 / 2)`, there exists
`r_in ∈ [√2 / 2, √(1 - r_out ^ 2))` solving the outer-inner extent equation with `γ = ext ^ 2`. -/
theorem exists_inner_radius_of_extent_sq {ext r_out : ℝ} (hext0 : 0 ≤ ext)
    (hext : ext ≤ Real.sqrt 2 / 2) (hr_out0 : 0 ≤ r_out) (hr_out : r_out < Real.sqrt 2 / 2) :
    ∃ r_in : ℝ, Real.sqrt 2 / 2 ≤ r_in ∧ r_in < Real.sqrt (1 - r_out ^ 2) ∧
      ext ^ 2 = 1 - r_in ^ 2 - (2 * r_in ^ 2 - 1) ^ 2 / (4 * (1 - r_in ^ 2 - r_out ^ 2)) := by
  have hext_sq : ext ^ 2 ≤ 1 / 2 := by
    have hsq := sq_le_sq₀ hext0 (by positivity) |>.mpr hext
    rw [div_pow, Real.sq_sqrt zero_le_two] at hsq; linarith
  exact exists_inner_radius_of_le_half hext_sq hr_out0 hr_out

/-! ### Section 2: Equilateral Normal Form Predicate and Geometric Signatures -/

namespace EquidistantSpacing

variable {I n : ℕ}

/-- A maximal equidistant spacing `Y` is in *equilateral normal form* when there exists
`r ∈ (0, √2 / 2)` such that every non-inner positive-radius class of `Y` has radius `r`. -/
@[expose] def IsEquilateralNormalForm (Y : EquidistantSpacing I n) : Prop :=
  Y.IsMaximal ∧ ∃ r ∈ Set.Ioo 0 (Real.sqrt 2 / 2),
    ∀ i : Fin I, Y.IsNonInnerClass i → 0 < Y.radius i → Y.radius i = r

theorem isEquilateralNormalForm_def (Y : EquidistantSpacing I n) :
    Y.IsEquilateralNormalForm =
      (Y.IsMaximal ∧ ∃ r ∈ Set.Ioo 0 (Real.sqrt 2 / 2),
        ∀ i : Fin I, Y.IsNonInnerClass i → 0 < Y.radius i → Y.radius i = r) := by rfl

@[simp] theorem isEquilateralNormalForm_iff {Y : EquidistantSpacing I n} :
    Y.IsEquilateralNormalForm ↔
      Y.IsMaximal ∧ ∃ r ∈ Set.Ioo 0 (Real.sqrt 2 / 2),
        ∀ i : Fin I, Y.IsNonInnerClass i → 0 < Y.radius i → Y.radius i = r := by rfl

private lemma half_mem_Ioo_sqrt_two_div_two : (1 / 2 : ℝ) ∈ Set.Ioo 0 (Real.sqrt 2 / 2) := by
  refine ⟨by norm_num, ?_⟩
  rw [← sq_lt_sq₀ (by norm_num) (by positivity), div_pow, div_pow, Real.sq_sqrt zero_le_two]
  norm_num

/-- Every coinciding-center maximal spacing with `2 ≤ I` is automatically in equilateral normal
form (all classes are inner classes). -/
theorem IsMaximalCoinciding.isEquilateralNormalForm_of_two_le {Y : EquidistantSpacing I n}
    (hY : Y.IsMaximalCoinciding) (hI : 2 ≤ I) : Y.IsEquilateralNormalForm :=
  ⟨hY.1, 1 / 2, half_mem_Ioo_sqrt_two_div_two,
    fun i hni _ ↦ absurd (hY.2.isInnerClass hI i) hni⟩

/-- Number `m` of zero-dimension (equivalently zero-radius) classes of `Y`. -/
def zeroDimCount (Y : EquidistantSpacing I n) : ℕ :=
  #{i : Fin I | Module.finrank ℝ (Y.classDirection i) = 0}

theorem zeroDimCount_def (Y : EquidistantSpacing I n) :
    Y.zeroDimCount = #{i : Fin I | Module.finrank ℝ (Y.classDirection i) = 0} := by rfl

theorem zeroDimCount_eq_card_radius_eq_zero (Y : EquidistantSpacing I n) :
    Y.zeroDimCount = #{i : Fin I | Y.radius i = 0} := by
  rw [zeroDimCount_def]; congr 1; ext i
  simp [Y.radius_eq_zero_iff_finrank_classDirection_eq_zero]

/-- Multiset of positive class dimensions `Module.finrank ℝ (Y.classDirection i)` of `Y`. -/
def posDimMultiset (Y : EquidistantSpacing I n) : Multiset ℕ :=
  ((Finset.univ.filter fun i : Fin I ↦ 0 < Module.finrank ℝ (Y.classDirection i)).val).map
    fun i ↦ Module.finrank ℝ (Y.classDirection i)

theorem posDimMultiset_def (Y : EquidistantSpacing I n) :
    Y.posDimMultiset =
      ((Finset.univ.filter fun i : Fin I ↦ 0 < Module.finrank ℝ (Y.classDirection i)).val).map
        fun i ↦ Module.finrank ℝ (Y.classDirection i) := by rfl

private lemma one_le_of_mem_sort_posDimMultiset (Y : EquidistantSpacing I n) :
    ∀ d ∈ Y.posDimMultiset.sort (· ≥ ·), 1 ≤ d := by
  intro d hd
  rw [Multiset.mem_sort, posDimMultiset_def, Multiset.mem_map] at hd
  obtain ⟨i, hi, rfl⟩ := hd
  exact (Finset.mem_filter.mp (Finset.mem_val.mp hi)).2

/-- Fully-sorted combinatorial signature of `Y`, sorting all positive-radius class dimensions in
nonincreasing order `d_1 ≥ d_2 ≥ ... ≥ d_k`. -/
def sortedSignature (Y : EquidistantSpacing I n) : SpacingSignature where
  zeroCount := Y.zeroDimCount
  posDims := Y.posDimMultiset.sort (· ≥ ·)
  pos_of_mem := one_le_of_mem_sort_posDimMultiset Y
  tail_sorted := List.Pairwise.drop (Multiset.pairwise_sort Y.posDimMultiset (· ≥ ·))

theorem sortedSignature_zeroCount (Y : EquidistantSpacing I n) :
    Y.sortedSignature.zeroCount = Y.zeroDimCount := by unfold sortedSignature; rfl

theorem sortedSignature_posDims (Y : EquidistantSpacing I n) :
    Y.sortedSignature.posDims = Y.posDimMultiset.sort (· ≥ ·) := by unfold sortedSignature; rfl

theorem sortedSignature_isFullySorted (Y : EquidistantSpacing I n) :
    Y.sortedSignature.IsFullySorted := by
  rw [SpacingSignature.isFullySorted_iff, sortedSignature_posDims]
  exact Multiset.pairwise_sort Y.posDimMultiset (· ≥ ·)

/-- Geometric signature `sig(Y) = (m, (d_1, ..., d_k))` of an equidistant spacing `Y`:
when centers do not coincide and `Y` has a unique positive-dimensional inner class `i₀`, `d_1` is
`finrank ℝ (Y.classDirection i₀)` and `d_2 ≥ ... ≥ d_k` sorts the remaining positive class
dimensions; otherwise (in particular whenever `Y.CentersCoincide`), all positive class dimensions
are sorted in nonincreasing order `d_1 ≥ ... ≥ d_k`. -/
def signature (Y : EquidistantSpacing I n) : SpacingSignature :=
  @dite _ (¬ Y.CentersCoincide ∧
      ∃! i : Fin I, Y.IsInnerClass i ∧ 0 < Module.finrank ℝ (Y.classDirection i))
    (Classical.dec _)
    (fun h ↦
      let i₀ := h.2.choose
      let tailMs : Multiset ℕ :=
        ((Finset.univ.filter fun j : Fin I ↦
            j ≠ i₀ ∧ 0 < Module.finrank ℝ (Y.classDirection j)).val).map
          fun j ↦ Module.finrank ℝ (Y.classDirection j)
      { zeroCount := Y.zeroDimCount
        posDims := Module.finrank ℝ (Y.classDirection i₀) :: tailMs.sort (· ≥ ·)
        pos_of_mem := by
          intro d hd
          rcases List.mem_cons.mp hd with rfl | htail
          · exact h.2.choose_spec.1.2
          · rw [Multiset.mem_sort, Multiset.mem_map] at htail
            obtain ⟨j, hj, rfl⟩ := htail
            exact (Finset.mem_filter.mp (Finset.mem_val.mp hj)).2.2
        tail_sorted := by
          simp only [List.drop_succ_cons, List.drop_zero]
          exact Multiset.pairwise_sort tailMs (· ≥ ·) })
    (fun _ ↦ Y.sortedSignature)

/-- On coinciding-center spacings, `Y.signature` equals `Y.sortedSignature`. -/
theorem CentersCoincide.signature_eq_sortedSignature {Y : EquidistantSpacing I n}
    (hc : Y.CentersCoincide) : Y.signature = Y.sortedSignature := by
  unfold signature
  exact dite_eq_right fun h ↦ h.1 hc

/-- On non-coinciding maximal spacings with inner class `i₀`, `Y.signature` places
`finrank ℝ (Y.classDirection i₀)` first, followed by the sorted outer positive class dimensions. -/
theorem IsMaximalNonCoinciding.signature_posDims_of_isInnerClass {Y : EquidistantSpacing I n}
    (hY : Y.IsMaximalNonCoinciding) {i₀ : Fin I} (hi₀ : Y.IsInnerClass i₀) :
    Y.signature.posDims =
      Module.finrank ℝ (Y.classDirection i₀) ::
        (((Finset.univ.filter fun j : Fin I ↦
            j ≠ i₀ ∧ 0 < Module.finrank ℝ (Y.classDirection j)).val).map
          fun j ↦ Module.finrank ℝ (Y.classDirection j)).sort (· ≥ ·) := by
  have hi₀_pos : 0 < Module.finrank ℝ (Y.classDirection i₀) :=
    (Y.radius_pos_iff_finrank_classDirection_pos i₀).mp
      (lt_trans (by positivity) (hY.sqrt_two_div_two_lt_radius_of_isInnerClass hi₀))
  have hex : ¬ Y.CentersCoincide ∧
      ∃! i : Fin I, Y.IsInnerClass i ∧ 0 < Module.finrank ℝ (Y.classDirection i) := by
    refine ⟨hY.2, i₀, ⟨hi₀, hi₀_pos⟩, fun j ⟨hj, _⟩ ↦ ?_⟩
    obtain ⟨u, _, hu_uniq⟩ := hY.existsUnique_isInnerClass
    exact (hu_uniq j hj).trans (hu_uniq i₀ hi₀).symm
  have hsig : Y.signature =
      (let i₀' := hex.2.choose
       let tailMs : Multiset ℕ :=
         ((Finset.univ.filter fun j : Fin I ↦
             j ≠ i₀' ∧ 0 < Module.finrank ℝ (Y.classDirection j)).val).map
           fun j ↦ Module.finrank ℝ (Y.classDirection j)
       { zeroCount := Y.zeroDimCount
         posDims := Module.finrank ℝ (Y.classDirection i₀') :: tailMs.sort (· ≥ ·)
         pos_of_mem := by
           intro d hd
           rcases List.mem_cons.mp hd with rfl | htail
           · exact hex.2.choose_spec.1.2
           · rw [Multiset.mem_sort, Multiset.mem_map] at htail
             obtain ⟨j, hj, rfl⟩ := htail
             exact (Finset.mem_filter.mp (Finset.mem_val.mp hj)).2.2
         tail_sorted := by
           simp only [List.drop_succ_cons, List.drop_zero]
           exact Multiset.pairwise_sort tailMs (· ≥ ·) }) := by
    unfold signature
    exact dite_eq_left hex
  rw [congrArg SpacingSignature.posDims hsig]
  dsimp only
  have hchoose : hex.2.choose = i₀ := hex.2.choose_spec.2 i₀ ⟨hi₀, hi₀_pos⟩ |>.symm
  rw [hchoose]

@[simp] theorem signature_zeroCount (Y : EquidistantSpacing I n) :
    Y.signature.zeroCount = Y.zeroDimCount := by
  unfold signature; split_ifs
  · rfl
  · exact sortedSignature_zeroCount Y

/-- `Y.signature.posDims` is always a permutation of `Y.sortedSignature.posDims`. -/
theorem signature_posDims_perm_sortedSignature (Y : EquidistantSpacing I n) :
    Y.signature.posDims.Perm Y.sortedSignature.posDims := by
  unfold signature
  split_ifs with h
  · set i₀ := h.2.choose
    have hi₀_pos : 0 < Module.finrank ℝ (Y.classDirection i₀) := h.2.choose_spec.1.2
    rw [sortedSignature_posDims, ← Multiset.coe_eq_coe, ← Multiset.cons_coe,
      Multiset.sort_eq _ (· ≥ ·), Multiset.sort_eq _ (· ≥ ·), posDimMultiset_def]
    have hsplit : (Finset.univ.filter fun j : Fin I ↦ 0 < Module.finrank ℝ (Y.classDirection j)) =
        insert i₀ (Finset.univ.filter fun j : Fin I ↦
          j ≠ i₀ ∧ 0 < Module.finrank ℝ (Y.classDirection j)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      exact ⟨fun hj ↦ if hji : j = i₀ then Or.inl hji else Or.inr ⟨hji, hj⟩,
        fun hj ↦ hj.elim (fun hji ↦ hji ▸ hi₀_pos) And.right⟩
    have hnotMem : i₀ ∉ Finset.univ.filter fun j : Fin I ↦
        j ≠ i₀ ∧ 0 < Module.finrank ℝ (Y.classDirection j) := by simp
    rw [hsplit, Finset.insert_val_of_notMem hnotMem, Multiset.map_cons]
  · exact List.Perm.refl _

@[simp] theorem sortedSignature_posCount (Y : EquidistantSpacing I n) :
    Y.sortedSignature.posCount = #{i : Fin I | 0 < Y.radius i} := by
  rw [SpacingSignature.posCount_def, sortedSignature_posDims, Multiset.length_sort,
    posDimMultiset_def, Multiset.card_map, ← Finset.card_def]
  congr 1; ext i; simp [Y.radius_pos_iff_finrank_classDirection_pos]

@[simp] theorem signature_posCount (Y : EquidistantSpacing I n) :
    Y.signature.posCount = #{i : Fin I | 0 < Y.radius i} := by
  rw [SpacingSignature.posCount_def, (Y.signature_posDims_perm_sortedSignature).length_eq,
    ← SpacingSignature.posCount_def, sortedSignature_posCount]

@[simp] theorem sortedSignature_classCount (Y : EquidistantSpacing I n) :
    Y.sortedSignature.classCount = I := by
  rw [SpacingSignature.classCount_eq_zeroCount_add_posCount, sortedSignature_zeroCount,
    zeroDimCount_def, sortedSignature_posCount]
  have hpos : #{i : Fin I | 0 < Y.radius i} =
      #{i : Fin I | ¬ (Module.finrank ℝ (Y.classDirection i) = 0)} := by
    congr 1; ext i
    simp [Y.radius_pos_iff_finrank_classDirection_pos, Nat.pos_iff_ne_zero]
  rw [hpos, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]

@[simp] theorem signature_classCount (Y : EquidistantSpacing I n) :
    Y.signature.classCount = I := by
  rw [SpacingSignature.classCount_eq_zeroCount_add_posCount, signature_zeroCount,
    signature_posCount, ← sortedSignature_zeroCount, ← sortedSignature_posCount,
    ← SpacingSignature.classCount_eq_zeroCount_add_posCount, sortedSignature_classCount]

@[simp] theorem sortedSignature_dimSum (Y : EquidistantSpacing I n) :
    Y.sortedSignature.dimSum = ∑ i : Fin I, Module.finrank ℝ (Y.classDirection i) := by
  rw [SpacingSignature.dimSum_def, sortedSignature_posDims, ← Multiset.sum_coe,
    Multiset.sort_eq _ (· ≥ ·), posDimMultiset_def]
  change ∑ i ∈ Finset.univ.filter (fun i : Fin I ↦ 0 < Module.finrank ℝ (Y.classDirection i)),
      Module.finrank ℝ (Y.classDirection i) =
    ∑ i : Fin I, Module.finrank ℝ (Y.classDirection i)
  refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hi
  exact hi

@[simp] theorem signature_dimSum (Y : EquidistantSpacing I n) :
    Y.signature.dimSum = ∑ i : Fin I, Module.finrank ℝ (Y.classDirection i) := by
  rw [SpacingSignature.dimSum_def, (Y.signature_posDims_perm_sortedSignature).sum_eq,
    ← SpacingSignature.dimSum_def, sortedSignature_dimSum]

end EquidistantSpacing

/-! ### Section 3: Inner-Class-Preserving Squash-and-Stretch and Spacing Isometries -/

local notation:max "Euc " n:arg => EuclideanSpace ℝ (Fin n)

/-- `Y` and `Y'` are *inner-preserving squash-and-stretch isomorphic by `f`* when `f` is a
squash-and-stretch isomorphism from `Y` to `Y'` that preserves `IsInnerClass` indexwise. -/
@[expose] def IsInnerSquashStretchIsoBy {I n : ℕ} (Y Y' : EquidistantSpacing I n)
    (f : Euc n → Euc n) : Prop :=
  IsSquashStretchIsoBy Y Y' f ∧ ∀ i : Fin I, Y.IsInnerClass i ↔ Y'.IsInnerClass i

theorem isInnerSquashStretchIsoBy_def {I n : ℕ} (Y Y' : EquidistantSpacing I n)
    (f : Euc n → Euc n) :
    IsInnerSquashStretchIsoBy Y Y' f =
      (IsSquashStretchIsoBy Y Y' f ∧ ∀ i : Fin I, Y.IsInnerClass i ↔ Y'.IsInnerClass i) := by rfl

@[simp] theorem isInnerSquashStretchIsoBy_iff {I n : ℕ} {Y Y' : EquidistantSpacing I n}
    {f : Euc n → Euc n} :
    IsInnerSquashStretchIsoBy Y Y' f ↔
      IsSquashStretchIsoBy Y Y' f ∧ ∀ i : Fin I, Y.IsInnerClass i ↔ Y'.IsInnerClass i := by rfl

/-- Existential form of inner-preserving squash-and-stretch isomorphism. -/
@[expose] def AreInnerSquashStretchIsomorphic {I n : ℕ} (Y Y' : EquidistantSpacing I n) : Prop :=
  ∃ f : Euc n → Euc n, IsInnerSquashStretchIsoBy Y Y' f

theorem areInnerSquashStretchIsomorphic_def {I n : ℕ} (Y Y' : EquidistantSpacing I n) :
    AreInnerSquashStretchIsomorphic Y Y' =
      ∃ f : Euc n → Euc n, IsInnerSquashStretchIsoBy Y Y' f := by rfl

@[simp] theorem areInnerSquashStretchIsomorphic_iff {I n : ℕ} {Y Y' : EquidistantSpacing I n} :
    AreInnerSquashStretchIsomorphic Y Y' ↔
      ∃ f : Euc n → Euc n, IsInnerSquashStretchIsoBy Y Y' f := by rfl

theorem AreInnerSquashStretchIsomorphic.to_areSquashStretchIsomorphic {I n : ℕ}
    {Y Y' : EquidistantSpacing I n} (h : AreInnerSquashStretchIsomorphic Y Y') :
    AreSquashStretchIsomorphic Y Y' :=
  let ⟨f, hf, _⟩ := h; ⟨f, hf⟩

theorem AreInnerSquashStretchIsomorphic.refl {I n : ℕ} (Y : EquidistantSpacing I n) :
    AreInnerSquashStretchIsomorphic Y Y :=
  ⟨id, IsSquashStretchIsoBy.refl Y, fun _ ↦ Iff.rfl⟩

theorem AreInnerSquashStretchIsomorphic.symm {I n : ℕ} {Y Y' : EquidistantSpacing I n}
    (h : AreInnerSquashStretchIsomorphic Y Y') : AreInnerSquashStretchIsomorphic Y' Y := by
  obtain ⟨f, hf, hinn⟩ := h
  obtain ⟨g, hg⟩ := hf.symm
  exact ⟨g, hg, fun i ↦ (hinn i).symm⟩

theorem AreInnerSquashStretchIsomorphic.trans {I n : ℕ} {Y₁ Y₂ Y₃ : EquidistantSpacing I n}
    (h₁₂ : AreInnerSquashStretchIsomorphic Y₁ Y₂)
    (h₂₃ : AreInnerSquashStretchIsomorphic Y₂ Y₃) :
    AreInnerSquashStretchIsomorphic Y₁ Y₃ := by
  obtain ⟨f, hf, hf_in⟩ := h₁₂; obtain ⟨g, hg, hg_in⟩ := h₂₃
  exact ⟨g ∘ f, hf.trans hg, fun i ↦ (hf_in i).trans (hg_in i)⟩

/-- On coinciding-center spacings, every squash-and-stretch isomorphism automatically preserves
`IsInnerClass`. -/
theorem EquidistantSpacing.CentersCoincide.areSquashStretchIsomorphic_iff_inner {I n : ℕ}
    {Y Y' : EquidistantSpacing I n} (hc : Y.CentersCoincide) :
    AreSquashStretchIsomorphic Y Y' ↔ AreInnerSquashStretchIsomorphic Y Y' := by
  refine ⟨fun ⟨f, hf⟩ ↦ ⟨f, hf, fun i ↦ ?_⟩,
    AreInnerSquashStretchIsomorphic.to_areSquashStretchIsomorphic⟩
  have hc' : Y'.CentersCoincide := hf.centersCoincide_iff.mpr hc
  rcases le_or_gt 2 I with hI2 | hI1
  · exact ⟨fun _ ↦ hc'.isInnerClass hI2 i, fun _ ↦ hc.isInnerClass hI2 i⟩
  · have hIeq : I = 1 := by have := Y.one_le; omega
    subst hIeq
    have hempty : ({i}ᶜ : Set (Fin 1)) = ∅ := by ext j; fin_cases i; fin_cases j; simp
    simp [EquidistantSpacing.isInnerClass_iff, hempty]

/-- One-step generator of inner-preserving spacing isometries: Euclidean rigid motion, class
permutation, or inner-preserving squash-and-stretch isomorphism. -/
@[expose] def InnerSpacingIsoStep {I n : ℕ} (Y Y' : EquidistantSpacing I n) : Prop :=
  AreTriviallyIsomorphic Y Y' ∨ (∃ σ : Fin I ≃ Fin I, Y' = Y.permuteClasses σ) ∨
    AreInnerSquashStretchIsomorphic Y Y'

/-- Spacing isometry equivalence generated by Euclidean rigid motions, class permutations, and
inner-preserving squash-and-stretch isomorphisms. -/
@[expose] def AreInnerSpacingIsometric {I n : ℕ} :
    EquidistantSpacing I n → EquidistantSpacing I n → Prop :=
  Relation.EqvGen InnerSpacingIsoStep

theorem areInnerSpacingIsometric_def {I n : ℕ} (Y Y' : EquidistantSpacing I n) :
    AreInnerSpacingIsometric Y Y' = Relation.EqvGen InnerSpacingIsoStep Y Y' := by rfl

section
variable {I n : ℕ} {Y Y' Y₁ Y₂ Y₃ : EquidistantSpacing I n}

theorem AreInnerSpacingIsometric.of_triviallyIsomorphic (h : AreTriviallyIsomorphic Y Y') :
    AreInnerSpacingIsometric Y Y' := by exact Relation.EqvGen.rel _ _ (Or.inl h)
theorem AreInnerSpacingIsometric.of_mapAffineIsometryEquiv (Y : EquidistantSpacing I n)
    (U : Euc n ≃ᵃⁱ[ℝ] Euc n) : AreInnerSpacingIsometric Y (Y.mapAffineIsometryEquiv U) := by
  exact (AreInnerSpacingIsometric.of_triviallyIsomorphic
    ⟨U, isTriviallyIsomorphicBy_iff_eq_mapAffineIsometryEquiv.mpr rfl⟩).symm
theorem AreInnerSpacingIsometric.of_permuteClasses (Y : EquidistantSpacing I n)
    (σ : Fin I ≃ Fin I) : AreInnerSpacingIsometric Y (Y.permuteClasses σ) := by
  exact Relation.EqvGen.rel _ _ (Or.inr (Or.inl ⟨σ, rfl⟩))
theorem AreInnerSpacingIsometric.of_innerSquashStretchIsomorphic
    (h : AreInnerSquashStretchIsomorphic Y Y') : AreInnerSpacingIsometric Y Y' := by
  exact Relation.EqvGen.rel _ _ (Or.inr (Or.inr h))
theorem AreInnerSpacingIsometric.refl (Y : EquidistantSpacing I n) :
    AreInnerSpacingIsometric Y Y := by exact Relation.EqvGen.refl Y
theorem AreInnerSpacingIsometric.symm (h : AreInnerSpacingIsometric Y Y') :
    AreInnerSpacingIsometric Y' Y := by exact Relation.EqvGen.symm _ _ h
theorem AreInnerSpacingIsometric.trans (h₁₂ : AreInnerSpacingIsometric Y₁ Y₂)
    (h₂₃ : AreInnerSpacingIsometric Y₂ Y₃) : AreInnerSpacingIsometric Y₁ Y₃ := by
  exact Relation.EqvGen.trans _ _ _ h₁₂ h₂₃
theorem equivalence_areInnerSpacingIsometric (I n : ℕ) :
    Equivalence (@AreInnerSpacingIsometric I n) := by
  exact Relation.EqvGen.is_equivalence InnerSpacingIsoStep

theorem AreInnerSpacingIsometric.to_areSpacingIsometric (h : AreInnerSpacingIsometric Y Y') :
    AreSpacingIsometric Y Y' := by
  induction h with
  | rel _ _ hstep =>
    rcases hstep with htriv | hperm | hss
    · exact AreSpacingIsometric.of_triviallyIsomorphic htriv
    · rcases hperm with ⟨σ, rfl⟩; exact AreSpacingIsometric.of_permuteClasses _ σ
    · exact AreSpacingIsometric.of_squashStretchIsomorphic hss.to_areSquashStretchIsomorphic
  | refl A => exact AreSpacingIsometric.refl A
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- On coinciding-center spacings, `AreSpacingIsometric` and `AreInnerSpacingIsometric` coincide. -/
theorem EquidistantSpacing.CentersCoincide.areSpacingIsometric_iff_inner
    (hc : Y.CentersCoincide) : AreSpacingIsometric Y Y' ↔ AreInnerSpacingIsometric Y Y' := by
  refine ⟨fun h ↦ ?_, AreInnerSpacingIsometric.to_areSpacingIsometric⟩
  have haux : ∀ A B : EquidistantSpacing I n, AreSpacingIsometric A B →
      A.CentersCoincide → AreInnerSpacingIsometric A B := by
    intro A B hAB; induction hAB with
    | rel X Z hstep =>
      intro hXc; rcases hstep with htriv | ⟨σ, rfl⟩ | hss
      · exact AreInnerSpacingIsometric.of_triviallyIsomorphic htriv
      · exact AreInnerSpacingIsometric.of_permuteClasses X σ
      · exact AreInnerSpacingIsometric.of_innerSquashStretchIsomorphic
          (hXc.areSquashStretchIsomorphic_iff_inner.mp hss)
    | refl X => exact fun _ ↦ AreInnerSpacingIsometric.refl X
    | symm X Z hXZ ih =>
      exact fun hZc ↦ (ih ((AreSpacingIsometric.centersCoincide_iff hXZ).mpr hZc)).symm
    | trans X W Z hXW _ ih₁ ih₂ =>
      exact fun hXc ↦
        (ih₁ hXc).trans (ih₂ ((AreSpacingIsometric.centersCoincide_iff hXW).mp hXc))
  exact haux Y Y' h hc

end

/-- Setoid of inner-preserving spacing isometries on maximal equidistant spacings. -/
@[expose] def maxSpacingInnerIsoSetoid (I n : ℕ) :
    Setoid {Y : EquidistantSpacing I n // Y.IsMaximal} where
  r Y Y' := AreInnerSpacingIsometric Y.1 Y'.1
  iseqv := ⟨fun Y ↦ AreInnerSpacingIsometric.refl Y.1, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩
/-- Setoid of inner-preserving spacing isometries on non-coinciding maximal spacings. -/
@[expose] def maxSpacingNeqInnerIsoSetoid (I n : ℕ) :
    Setoid {Y : EquidistantSpacing I n // Y.IsMaximalNonCoinciding} where
  r Y Y' := AreInnerSpacingIsometric Y.1 Y'.1
  iseqv := ⟨fun Y ↦ AreInnerSpacingIsometric.refl Y.1, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Quotient of maximal equidistant spacings modulo inner-preserving spacing isometries. -/
@[expose] def MaxSpacingInnerIsoClass (I n : ℕ) : Type := Quotient (maxSpacingInnerIsoSetoid I n)
/-- Quotient of non-coinciding maximal equidistant spacings modulo inner-preserving spacing
isometries. -/
@[expose] def MaxSpacingNeqInnerIsoClass (I n : ℕ) : Type :=
  Quotient (maxSpacingNeqInnerIsoSetoid I n)

/-- Quotient projection into `MaxSpacingInnerIsoClass I n`. -/
@[expose] def MaxSpacingInnerIsoClass.mk {I n : ℕ}
    (Y : {Y : EquidistantSpacing I n // Y.IsMaximal}) :
    MaxSpacingInnerIsoClass I n := Quotient.mk (maxSpacingInnerIsoSetoid I n) Y
@[simp] theorem MaxSpacingInnerIsoClass.mk_eq_mk_iff {I n : ℕ}
    {Y Y' : {Y : EquidistantSpacing I n // Y.IsMaximal}} :
    MaxSpacingInnerIsoClass.mk Y = MaxSpacingInnerIsoClass.mk Y' ↔
      AreInnerSpacingIsometric Y.1 Y'.1 := by
  exact Quotient.eq (r := maxSpacingInnerIsoSetoid I n)
/-- Quotient projection into `MaxSpacingNeqInnerIsoClass I n`. -/
@[expose] def MaxSpacingNeqInnerIsoClass.mk {I n : ℕ}
    (Y : {Y : EquidistantSpacing I n // Y.IsMaximalNonCoinciding}) :
    MaxSpacingNeqInnerIsoClass I n := Quotient.mk (maxSpacingNeqInnerIsoSetoid I n) Y
@[simp] theorem MaxSpacingNeqInnerIsoClass.mk_eq_mk_iff {I n : ℕ}
    {Y Y' : {Y : EquidistantSpacing I n // Y.IsMaximalNonCoinciding}} :
    MaxSpacingNeqInnerIsoClass.mk Y = MaxSpacingNeqInnerIsoClass.mk Y' ↔
      AreInnerSpacingIsometric Y.1 Y'.1 := by
  exact Quotient.eq (r := maxSpacingNeqInnerIsoSetoid I n)

end Papers.arxiv_2602_18440
