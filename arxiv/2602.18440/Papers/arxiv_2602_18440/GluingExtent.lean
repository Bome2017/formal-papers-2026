module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Puthawala, "Maximal Equidistant
   Spacings", arXiv:2602.18440v1, https://arxiv.org/abs/2602.18440v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_18440.Gluing

/-!
# Glueability Characterizations, Extent Bounds, and Benchmark Examples

This module formalizes Subsection 2.4 (`examp:gluings` through
`cor:gluing-spacings-in-the-same-space`) of Michael Puthawala, *Maximal Equidistant Spacings*
(`arXiv:2602.18440v1`), building on `Papers.arxiv_2602_18440.Gluing`, under standard
Lean axioms.

## Main declarations

* `exampleGluing2DPair1`, `exampleGluing2DPair2`, `exampleGluing3DPair1`, `exampleGluing3DPair2`,
  `exampleGluingNonGlueable1`, `exampleGluingNonGlueable2`: concrete glueable and non-glueable
  benchmark pairs in $\mathbb{R}^2$ and $\mathbb{R}^3$.
* `exists_areGlueable_iff_extent_le_one`: elementary characterization of glueability (`ext ≤ 1`).
* `areGlueableIn_of_extent_sq_add_le_one`, `areGlueableIn_of_extent_sq_add_eq_one`,
  `extent_sq_add_le_one_of_areGlueableIn`, `extent_sq_add_eq_one_of_areGlueableIn_minimalDim`:
  extent characterizations of glueability and minimal ambient dimension bounds.
* `areGlueableIn_sameDim_iff`: same-space glueability characterization.

## Source correspondence

* `\label{examp:gluings}`: `exampleGluing2DPair1`, `exampleGluing2DPair2`,
  `exampleGluing3DPair1`, `exampleGluing3DPair2`, `exampleGluingNonGlueable1`,
  `exampleGluingNonGlueable2`.
* `\label{prop:elementary-properties-of-extent}`: `exists_areGlueable_iff_extent_le_one`.
* `\label{prop:extent-characterizes-gluablity}`: `areGlueableIn_of_extent_sq_add_le_one`,
  `areGlueableIn_of_extent_sq_add_eq_one`, `extent_sq_add_le_one_of_areGlueableIn`,
  `extent_sq_add_eq_one_of_areGlueableIn_minimalDim`.
* `\label{cor:gluing-spacings-in-the-same-space}`: `areGlueableIn_sameDim_iff`.
-/

@[expose] public section

noncomputable section

open Affine AffineSubspace Finset Function Module Submodule
open scoped ENNReal InnerProductSpace RealInnerProductSpace EuclideanSpace

namespace Papers.arxiv_2602_18440

lemma norm_eq_of_sq {n : ℕ} {v : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 ≤ r)
    (h : ‖v‖ ^ 2 = r ^ 2) : ‖v‖ = r :=
  (sq_eq_sq₀ (norm_nonneg v) hr).mp h

lemma zero_mem_affineSpan_pair_neg {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    {p : EuclideanSpace ℝ (Fin n)} (hp1 : p ∈ S) (hp2 : -p ∈ S) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ affineSpan ℝ S := by
  have hmid : AffineMap.lineMap p (-p) (1 / 2 : ℝ) = 0 := by
    rw [AffineMap.lineMap_apply_module]; simp; ring_nf; simp
  rw [← hmid]
  exact AffineMap.lineMap_mem (1 / 2 : ℝ) (mem_affineSpan ℝ hp1) (mem_affineSpan ℝ hp2)

private lemma hasGlueSite_of_extent_sq_lt_one {I n : ℕ} {Y : EquidistantSpacing I n}
    {a b : ℝ≥0∞} (hab : Y.extent ^ 2 + a ≤ b) (hb : b ≤ 1) : Y.HasGlueSite := by
  rw [EquidistantSpacing.hasGlueSite_iff_extent_le_one]
  by_contra! hgt
  have hsq : 1 < Y.extent ^ 2 := by
    have h1 : (1 : ℝ≥0∞) ^ 2 < Y.extent ^ 2 := by
      calc (1 : ℝ≥0∞) ^ 2 = 1 * 1 := by ring
        _ < Y.extent * Y.extent := ENNReal.mul_lt_mul hgt hgt
        _ = Y.extent ^ 2 := by ring
    simpa using h1
  exact not_le_of_gt (lt_of_lt_of_le hsq (le_trans le_self_add hab)) hb

private lemma isometry_sub_right' {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) :
    Isometry (fun x : EuclideanSpace ℝ (Fin n) ↦ x - c) :=
  Isometry.of_dist_eq fun x y ↦ by simp [dist_eq_norm]

private lemma isometry_add_right' {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) :
    Isometry (fun x : EuclideanSpace ℝ (Fin n) ↦ x + c) :=
  Isometry.of_dist_eq fun x y ↦ by simp [dist_eq_norm]

lemma single_smul_one' {n : ℕ} (k : Fin n) (α : ℝ) :
    (EuclideanSpace.single k α : EuclideanSpace ℝ (Fin n)) =
      α • (EuclideanSpace.single k (1 : ℝ) : EuclideanSpace ℝ (Fin n)) := by
  ext i
  change (EuclideanSpace.single k α : EuclideanSpace ℝ (Fin n)) i =
    α * (EuclideanSpace.single k (1 : ℝ) : EuclideanSpace ℝ (Fin n)) i
  simp [EuclideanSpace.single]

lemma norm_single' {n : ℕ} (k : Fin n) (α : ℝ) :
    ‖(EuclideanSpace.single k α : EuclideanSpace ℝ (Fin n))‖ = |α| := by
  rw [single_smul_one', norm_smul, Real.norm_eq_abs,
    EuclideanSpace.orthonormal_single.norm_eq_one k, mul_one]

/-! ### Section 4: Benchmark Gluing Examples (Example 2.4.3) -/

/-- First 2D benchmark spacing in Example 2.4.3: `{(±√2/2, 0)} ⊆ ℝ^2`. -/
def exampleGluing2DPair1 : EquidistantSpacing 1 2 where
  classes _ := {!₂[Real.sqrt 2 / 2, 0], !₂[-Real.sqrt 2 / 2, 0]}
  isEquidistant := by
    refine IsEquidistantSpacing.of_eq_one rfl (fun _ ↦ ⟨!₂[Real.sqrt 2 / 2, 0], by simp⟩)
      0 (Real.sqrt 2 / 2) (by positivity) (by nlinarith [Real.sq_sqrt zero_le_two]) ?_
    rintro _ y (rfl | rfl) <;> refine norm_eq_of_sq (by positivity) ?_ <;>
      · rw [sub_zero, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        simp [div_pow, Real.sq_sqrt zero_le_two]

/-- Second 2D benchmark spacing in Example 2.4.3: `{(0, ±√2/2)} ⊆ ℝ^2`. -/
def exampleGluing2DPair2 : EquidistantSpacing 1 2 where
  classes _ := {!₂[0, Real.sqrt 2 / 2], !₂[0, -Real.sqrt 2 / 2]}
  isEquidistant := by
    refine IsEquidistantSpacing.of_eq_one rfl (fun _ ↦ ⟨!₂[0, Real.sqrt 2 / 2], by simp⟩)
      0 (Real.sqrt 2 / 2) (by positivity) (by nlinarith [Real.sq_sqrt zero_le_two]) ?_
    rintro _ y (rfl | rfl) <;> refine norm_eq_of_sq (by positivity) ?_ <;>
      · rw [sub_zero, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        simp [div_pow, Real.sq_sqrt zero_le_two]

theorem canDirectGlue_exampleGluing2D :
    CanDirectGlue exampleGluing2DPair1 exampleGluing2DPair2 := by
  rintro x hx y hy
  rw [EquidistantSpacing.mem_locus_iff] at hx hy
  obtain ⟨i₁, hx⟩ := hx; obtain ⟨i₂, hy⟩ := hy
  have hi₁ : i₁ = 0 := Subsingleton.elim _ _; have hi₂ : i₂ = 0 := Subsingleton.elim _ _
  subst hi₁ hi₂
  change x ∈ ({!₂[Real.sqrt 2 / 2, 0], !₂[-Real.sqrt 2 / 2, 0]} : Set _) at hx
  change y ∈ ({!₂[0, Real.sqrt 2 / 2], !₂[0, -Real.sqrt 2 / 2]} : Set _) at hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    refine norm_eq_of_sq zero_le_one ?_ <;>
    · rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [div_pow, Real.sq_sqrt zero_le_two]; norm_num

theorem isBinaryGluingIn_exampleGluing2D :
    IsBinaryGluingIn exampleGluing2DPair1 exampleGluing2DPair2
      (directGlue exampleGluing2DPair1 exampleGluing2DPair2 canDirectGlue_exampleGluing2D) :=
  isBinaryGluingIn_directGlue _ _ _

theorem exampleGluing2DPair1_glueSite :
    exampleGluing2DPair1.glueSite exampleGluing2DPair1.hasGlueSite_of_one = 0 ∧
    exampleGluing2DPair1.glueRadius exampleGluing2DPair1.hasGlueSite_of_one = Real.sqrt 2 / 2 := by
  have hneg : -!₂[Real.sqrt 2 / 2, 0] = !₂[-Real.sqrt 2 / 2, 0] := by
    ext k; fin_cases k <;> simp [neg_div]
  have hp1 : !₂[Real.sqrt 2 / 2, 0] ∈ exampleGluing2DPair1.locus :=
    (exampleGluing2DPair1.mem_locus_iff).mpr ⟨0, by simp [exampleGluing2DPair1]⟩
  have hp2 : -!₂[Real.sqrt 2 / 2, 0] ∈ exampleGluing2DPair1.locus := by
    rw [hneg]
    exact (exampleGluing2DPair1.mem_locus_iff).mpr ⟨0, by simp [exampleGluing2DPair1]⟩
  have h := exampleGluing2DPair1.eq_glueSite_and_glueRadius_of_mem_affineSpan
    exampleGluing2DPair1.hasGlueSite_of_one (c := 0) (r := Real.sqrt 2 / 2)
    (zero_mem_affineSpan_pair_neg hp1 hp2)
    (fun y hy ↦ by
      rw [EquidistantSpacing.mem_locus_iff] at hy
      obtain ⟨i, hy⟩ := hy; have hi : i = 0 := Subsingleton.elim _ _; subst hi
      change y ∈ ({!₂[Real.sqrt 2 / 2, 0], !₂[-Real.sqrt 2 / 2, 0]} : Set _) at hy
      rcases hy with rfl | rfl <;>
        refine norm_eq_of_sq (div_nonneg (Real.sqrt_nonneg _) zero_le_two) ?_ <;>
        · rw [sub_zero, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
          simp [div_pow, Real.sq_sqrt zero_le_two])
  exact ⟨h.1.symm, h.2.symm⟩

theorem exampleGluing2DPair2_glueSite :
    exampleGluing2DPair2.glueSite exampleGluing2DPair2.hasGlueSite_of_one = 0 ∧
    exampleGluing2DPair2.glueRadius exampleGluing2DPair2.hasGlueSite_of_one = Real.sqrt 2 / 2 := by
  have hneg : -!₂[0, Real.sqrt 2 / 2] = !₂[0, -Real.sqrt 2 / 2] := by
    ext k; fin_cases k <;> simp [neg_div]
  have hp1 : !₂[0, Real.sqrt 2 / 2] ∈ exampleGluing2DPair2.locus :=
    (exampleGluing2DPair2.mem_locus_iff).mpr ⟨0, by simp [exampleGluing2DPair2]⟩
  have hp2 : -!₂[0, Real.sqrt 2 / 2] ∈ exampleGluing2DPair2.locus := by
    rw [hneg]
    exact (exampleGluing2DPair2.mem_locus_iff).mpr ⟨0, by simp [exampleGluing2DPair2]⟩
  have h := exampleGluing2DPair2.eq_glueSite_and_glueRadius_of_mem_affineSpan
    exampleGluing2DPair2.hasGlueSite_of_one (c := 0) (r := Real.sqrt 2 / 2)
    (zero_mem_affineSpan_pair_neg hp1 hp2)
    (fun y hy ↦ by
      rw [EquidistantSpacing.mem_locus_iff] at hy
      obtain ⟨i, hy⟩ := hy; have hi : i = 0 := Subsingleton.elim _ _; subst hi
      change y ∈ ({!₂[0, Real.sqrt 2 / 2], !₂[0, -Real.sqrt 2 / 2]} : Set _) at hy
      rcases hy with rfl | rfl <;>
        refine norm_eq_of_sq (div_nonneg (Real.sqrt_nonneg _) zero_le_two) ?_ <;>
        · rw [sub_zero, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
          simp [div_pow, Real.sq_sqrt zero_le_two])
  exact ⟨h.1.symm, h.2.symm⟩

/-- First 3D benchmark spacing in Example 2.4.3:
`Y₁ = {(0, 0, ±√6/3)}`, `Y₂ = {(0, √3/3, 0)}` in `ℝ^3`. -/
def exampleGluing3DPair1 : EquidistantSpacing 2 3 where
  classes i := match i with
    | ⟨0, _⟩ => {!₂[0, 0, Real.sqrt 6 / 3], !₂[0, 0, -Real.sqrt 6 / 3]}
    | ⟨1, _⟩ => {!₂[0, Real.sqrt 3 / 3, 0]}
  isEquidistant := by
    refine IsEquidistantSpacing.of_two_le (le_refl 2) ?_ ?_
    · intro i; fin_cases i
      · exact ⟨!₂[0, 0, Real.sqrt 6 / 3], by simp⟩
      · exact ⟨!₂[0, Real.sqrt 3 / 3, 0], by simp⟩
    · intro i j hij x hx y hy
      fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
      · change x ∈ ({!₂[0, 0, Real.sqrt 6 / 3], !₂[0, 0, -Real.sqrt 6 / 3]} : Set _) at hx
        change y ∈ ({!₂[0, Real.sqrt 3 / 3, 0]} : Set _) at hy
        rw [Set.mem_singleton_iff] at hy; subst hy
        rcases hx with rfl | rfl <;> refine norm_eq_of_sq zero_le_one ?_ <;>
          · rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
            simp [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6),
              Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
      · change x ∈ ({!₂[0, Real.sqrt 3 / 3, 0]} : Set _) at hx
        change y ∈ ({!₂[0, 0, Real.sqrt 6 / 3], !₂[0, 0, -Real.sqrt 6 / 3]} : Set _) at hy
        rw [Set.mem_singleton_iff] at hx; subst hx
        rcases hy with rfl | rfl <;> refine norm_eq_of_sq zero_le_one ?_ <;>
          · rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
            simp [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6),
              Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num

/-- Second 3D benchmark spacing in Example 2.4.3:
`Y₁ = {(-1/2, -1/√12, 0)}`, `Y₂ = {(1/2, -1/√12, 0)}` in `ℝ^3`. -/
def exampleGluing3DPair2 : EquidistantSpacing 2 3 where
  classes i := match i with
    | ⟨0, _⟩ => {!₂[-1 / 2, -(1 / Real.sqrt 12), 0]}
    | ⟨1, _⟩ => {!₂[1 / 2, -(1 / Real.sqrt 12), 0]}
  isEquidistant := by
    refine IsEquidistantSpacing.of_two_le (le_refl 2) ?_ ?_
    · intro i; fin_cases i
      · exact ⟨!₂[-1 / 2, -(1 / Real.sqrt 12), 0], by simp⟩
      · exact ⟨!₂[1 / 2, -(1 / Real.sqrt 12), 0], by simp⟩
    · intro i j hij x hx y hy
      fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
      · change x ∈ ({!₂[-1 / 2, -(1 / Real.sqrt 12), 0]} : Set _) at hx
        change y ∈ ({!₂[1 / 2, -(1 / Real.sqrt 12), 0]} : Set _) at hy
        rw [Set.mem_singleton_iff] at hx hy; subst hx hy
        refine norm_eq_of_sq zero_le_one ?_
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; simp; norm_num
      · change x ∈ ({!₂[1 / 2, -(1 / Real.sqrt 12), 0]} : Set _) at hx
        change y ∈ ({!₂[-1 / 2, -(1 / Real.sqrt 12), 0]} : Set _) at hy
        rw [Set.mem_singleton_iff] at hx hy; subst hx hy
        refine norm_eq_of_sq zero_le_one ?_
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; simp; norm_num

theorem canDirectGlue_exampleGluing3D :
    CanDirectGlue exampleGluing3DPair1 exampleGluing3DPair2 := by
  rintro x hx y hy
  rw [EquidistantSpacing.mem_locus_iff] at hx hy
  obtain ⟨i₁, hx⟩ := hx; obtain ⟨i₂, hy⟩ := hy
  have hsq12 : Real.sqrt 12 ^ 2 = 12 := Real.sq_sqrt (by norm_num)
  have hsq6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3_12 : Real.sqrt 3 / 3 + 1 / Real.sqrt 12 = Real.sqrt 3 / 2 := by
    have hsqrt12 : Real.sqrt 12 = 2 * Real.sqrt 3 := by
      rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by norm_num)]
    rw [hsqrt12]
    have hpos : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hpos]; linarith [hsq3]
  fin_cases i₁ <;> fin_cases i₂
  · change x ∈ ({!₂[0, 0, Real.sqrt 6 / 3], !₂[0, 0, -Real.sqrt 6 / 3]} : Set _) at hx
    change y ∈ ({!₂[-1 / 2, -(1 / Real.sqrt 12), 0]} : Set _) at hy
    rw [Set.mem_singleton_iff] at hy; subst hy
    rcases hx with rfl | rfl <;> refine norm_eq_of_sq zero_le_one ?_ <;>
      · rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
        simp [div_pow, hsq6, hsq12]; norm_num
  · change x ∈ ({!₂[0, 0, Real.sqrt 6 / 3], !₂[0, 0, -Real.sqrt 6 / 3]} : Set _) at hx
    change y ∈ ({!₂[1 / 2, -(1 / Real.sqrt 12), 0]} : Set _) at hy
    rw [Set.mem_singleton_iff] at hy; subst hy
    rcases hx with rfl | rfl <;> refine norm_eq_of_sq zero_le_one ?_ <;>
      · rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
        simp [div_pow, hsq6, hsq12]; norm_num
  · change x ∈ ({!₂[0, Real.sqrt 3 / 3, 0]} : Set _) at hx
    change y ∈ ({!₂[-1 / 2, -(1 / Real.sqrt 12), 0]} : Set _) at hy
    rw [Set.mem_singleton_iff] at hx hy; subst hx hy
    refine norm_eq_of_sq zero_le_one ?_
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    change (0 - (-1 / 2 : ℝ)) ^ 2 + (Real.sqrt 3 / 3 - -(1 / Real.sqrt 12)) ^ 2 + (0 - 0) ^ 2 =
      1 ^ 2
    rw [sub_neg_eq_add, h3_12]; norm_num [div_pow, hsq3]
  · change x ∈ ({!₂[0, Real.sqrt 3 / 3, 0]} : Set _) at hx
    change y ∈ ({!₂[1 / 2, -(1 / Real.sqrt 12), 0]} : Set _) at hy
    rw [Set.mem_singleton_iff] at hx hy; subst hx hy
    refine norm_eq_of_sq zero_le_one ?_
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    change (0 - (1 / 2 : ℝ)) ^ 2 + (Real.sqrt 3 / 3 - -(1 / Real.sqrt 12)) ^ 2 + (0 - 0) ^ 2 =
      1 ^ 2
    rw [sub_neg_eq_add, h3_12]; norm_num [div_pow, hsq3]

/-- First non-glueable benchmark spacing in Example 2.4.3: `{(±1, 0)} ⊆ ℝ^2` (extent `1`). -/
def exampleGluingNonGlueable1 : EquidistantSpacing 1 2 where
  classes _ := {!₂[1, 0], !₂[-1, 0]}
  isEquidistant := by
    refine IsEquidistantSpacing.of_eq_one rfl (fun _ ↦ ⟨!₂[1, 0], by simp⟩)
      0 1 zero_le_one le_rfl ?_
    rintro _ y (rfl | rfl) <;> refine norm_eq_of_sq zero_le_one ?_ <;>
      · rw [sub_zero, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp

/-- Second non-glueable benchmark spacing in Example 2.4.3: `{(0, ±1)} ⊆ ℝ^2` (extent `1`). -/
def exampleGluingNonGlueable2 : EquidistantSpacing 1 2 where
  classes _ := {!₂[0, 1], !₂[0, -1]}
  isEquidistant := by
    refine IsEquidistantSpacing.of_eq_one rfl (fun _ ↦ ⟨!₂[0, 1], by simp⟩)
      0 1 zero_le_one le_rfl ?_
    rintro _ y (rfl | rfl) <;> refine norm_eq_of_sq zero_le_one ?_ <;>
      · rw [sub_zero, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp

theorem exampleGluingNonGlueable1_extent : exampleGluingNonGlueable1.extent = 1 := by
  rw [EquidistantSpacing.extent_of_one]
  have hneg : -!₂[(1 : ℝ), 0] = !₂[(-1 : ℝ), 0] := by ext k; fin_cases k <;> simp
  have hp1 : !₂[(1 : ℝ), 0] ∈ exampleGluingNonGlueable1.classes 0 := by
    simp [exampleGluingNonGlueable1]
  have hp2 : -!₂[(1 : ℝ), 0] ∈ exampleGluingNonGlueable1.classes 0 := by
    rw [hneg]; simp [exampleGluingNonGlueable1]
  have h := exampleGluingNonGlueable1.eq_center_and_radius_of_mem_classAffineSpan (i := 0)
    (c := 0) (r := 1)
    (by rw [EquidistantSpacing.classAffineSpan_def]; exact zero_mem_affineSpan_pair_neg hp1 hp2)
    (fun y hy ↦ by
      change y ∈ ({!₂[(1 : ℝ), 0], !₂[(-1 : ℝ), 0]} : Set _) at hy
      rcases hy with rfl | rfl <;> refine norm_eq_of_sq zero_le_one ?_ <;>
        · rw [sub_zero, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp)
  rw [← h.2]; simp

theorem exampleGluingNonGlueable2_extent : exampleGluingNonGlueable2.extent = 1 := by
  rw [EquidistantSpacing.extent_of_one]
  have hneg : -!₂[(0 : ℝ), 1] = !₂[(0 : ℝ), -1] := by ext k; fin_cases k <;> simp
  have hp1 : !₂[(0 : ℝ), 1] ∈ exampleGluingNonGlueable2.classes 0 := by
    simp [exampleGluingNonGlueable2]
  have hp2 : -!₂[(0 : ℝ), 1] ∈ exampleGluingNonGlueable2.classes 0 := by
    rw [hneg]; simp [exampleGluingNonGlueable2]
  have h := exampleGluingNonGlueable2.eq_center_and_radius_of_mem_classAffineSpan (i := 0)
    (c := 0) (r := 1)
    (by rw [EquidistantSpacing.classAffineSpan_def]; exact zero_mem_affineSpan_pair_neg hp1 hp2)
    (fun y hy ↦ by
      change y ∈ ({!₂[(0 : ℝ), 1], !₂[(0 : ℝ), -1]} : Set _) at hy
      rcases hy with rfl | rfl <;> refine norm_eq_of_sq zero_le_one ?_ <;>
        · rw [sub_zero, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp)
  rw [← h.2]; simp

/-- `exampleGluingNonGlueable1` and `exampleGluingNonGlueable2` are not glueable in any
Euclidean dimension, even though both have extent `1`. -/
theorem not_areGlueable_exampleGluingNonGlueable :
    ¬ AreGlueable exampleGluingNonGlueable1 exampleGluingNonGlueable2 := by
  rintro ⟨m, Z, f₁, f₂, hf₁, hf₂, h1, h2⟩
  let y₁p := f₁ !₂[1, 0]; let y₁m := f₁ !₂[-1, 0]
  let y₂p := f₂ !₂[0, 1]; let y₂m := f₂ !₂[0, -1]
  have hy₁p : y₁p ∈ Z.classes (finSumFinEquiv (Sum.inl 0)) := by
    rw [h1 0]; exact Set.mem_image_of_mem f₁ (by simp [exampleGluingNonGlueable1])
  have hy₁m : y₁m ∈ Z.classes (finSumFinEquiv (Sum.inl 0)) := by
    rw [h1 0]; exact Set.mem_image_of_mem f₁ (by simp [exampleGluingNonGlueable1])
  have hy₂p : y₂p ∈ Z.classes (finSumFinEquiv (Sum.inr 0)) := by
    rw [h2 0]; exact Set.mem_image_of_mem f₂ (by simp [exampleGluingNonGlueable2])
  have hy₂m : y₂m ∈ Z.classes (finSumFinEquiv (Sum.inr 0)) := by
    rw [h2 0]; exact Set.mem_image_of_mem f₂ (by simp [exampleGluingNonGlueable2])
  have hne : finSumFinEquiv (Sum.inl (0 : Fin 1)) ≠ finSumFinEquiv (Sum.inr (0 : Fin 1)) := by
    intro h; cases finSumFinEquiv.injective h
  have hd_pp : ‖y₁p - y₂p‖ ^ 2 = 1 := by rw [Z.norm_sub_eq_one hne hy₁p hy₂p]; norm_num
  have hd_pm : ‖y₁p - y₂m‖ ^ 2 = 1 := by rw [Z.norm_sub_eq_one hne hy₁p hy₂m]; norm_num
  have hd_mp : ‖y₁m - y₂p‖ ^ 2 = 1 := by rw [Z.norm_sub_eq_one hne hy₁m hy₂p]; norm_num
  have hd_mm : ‖y₁m - y₂m‖ ^ 2 = 1 := by rw [Z.norm_sub_eq_one hne hy₁m hy₂m]; norm_num
  have hd₁ : ‖y₁p - y₁m‖ ^ 2 = 4 := by
    rw [← dist_eq_norm, hf₁.dist_eq, dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp; norm_num
  have hd₂ : ‖y₂p - y₂m‖ ^ 2 = 4 := by
    rw [← dist_eq_norm, hf₂.dist_eq, dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp; norm_num
  have hpar : ‖y₁p - y₂p‖ ^ 2 + ‖y₁p - y₂m‖ ^ 2 + ‖y₁m - y₂p‖ ^ 2 + ‖y₁m - y₂m‖ ^ 2 =
      ‖y₁p - y₁m‖ ^ 2 + ‖y₂p - y₂m‖ ^ 2 + 4 * ‖((1 / 2 : ℝ) • (y₁p + y₁m)) -
        ((1 / 2 : ℝ) • (y₂p + y₂m))‖ ^ 2 := by
    simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_add_left,
      inner_add_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    ring
  rw [hd_pp, hd_pm, hd_mp, hd_mm, hd₁, hd₂] at hpar
  nlinarith [sq_nonneg ‖((1 / 2 : ℝ) • (y₁p + y₁m)) - ((1 / 2 : ℝ) • (y₂p + y₂m))‖]

/-! ### Section 5: Extent Characterizations of Glueability (Props 2.4.5–2.4.6, Cor 2.4.7) -/

private def prodEmbed1 {n₁ n₂ : ℕ} (c₁ : EuclideanSpace ℝ (Fin n₁)) :
    EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin (n₁ + n₂ + 1)) := fun x ↦
  EuclideanSpace.equiv (Fin (n₁ + n₂ + 1)) ℝ |>.symm fun k ↦
    if h : k.1 < n₁ then (x - c₁) ⟨k.1, h⟩ else 0

private def prodEmbed2 {n₁ n₂ : ℕ} (c₂ : EuclideanSpace ℝ (Fin n₂)) (α : ℝ) :
    EuclideanSpace ℝ (Fin n₂) → EuclideanSpace ℝ (Fin (n₁ + n₂ + 1)) := fun y ↦
  EuclideanSpace.equiv (Fin (n₁ + n₂ + 1)) ℝ |>.symm fun k ↦
    if _ : k.1 < n₁ then 0
    else if _ : k.1 < n₁ + n₂ then (y - c₂) ⟨k.1 - n₁, by omega⟩
    else α

private def prodEmbed1Flat {n₁ n₂ : ℕ} (c₁ : EuclideanSpace ℝ (Fin n₁)) :
    EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin (n₁ + n₂)) := fun x ↦
  EuclideanSpace.equiv (Fin (n₁ + n₂)) ℝ |>.symm fun k ↦
    if h : k.1 < n₁ then (x - c₁) ⟨k.1, h⟩ else 0

private def prodEmbed2Flat {n₁ n₂ : ℕ} (c₂ : EuclideanSpace ℝ (Fin n₂)) :
    EuclideanSpace ℝ (Fin n₂) → EuclideanSpace ℝ (Fin (n₁ + n₂)) := fun y ↦
  EuclideanSpace.equiv (Fin (n₁ + n₂)) ℝ |>.symm fun k ↦
    if _ : k.1 < n₁ then 0 else (y - c₂) ⟨k.1 - n₁, by omega⟩

private lemma prodEmbed1_apply {n₁ n₂ : ℕ} (c₁ x : EuclideanSpace ℝ (Fin n₁))
    (k : Fin (n₁ + n₂ + 1)) :
    prodEmbed1 (n₂ := n₂) c₁ x k = if h : k.1 < n₁ then (x - c₁) ⟨k.1, h⟩ else 0 := rfl

private lemma prodEmbed2_apply {n₁ n₂ : ℕ} (c₂ : EuclideanSpace ℝ (Fin n₂)) (α : ℝ)
    (y : EuclideanSpace ℝ (Fin n₂)) (k : Fin (n₁ + n₂ + 1)) :
    prodEmbed2 (n₁ := n₁) c₂ α y k =
      if _ : k.1 < n₁ then 0
      else if _ : k.1 < n₁ + n₂ then (y - c₂) ⟨k.1 - n₁, by omega⟩
      else α := rfl

private lemma prodEmbed1Flat_apply {n₁ n₂ : ℕ} (c₁ x : EuclideanSpace ℝ (Fin n₁))
    (k : Fin (n₁ + n₂)) :
    prodEmbed1Flat (n₂ := n₂) c₁ x k = if h : k.1 < n₁ then (x - c₁) ⟨k.1, h⟩ else 0 := rfl

private lemma prodEmbed2Flat_apply {n₁ n₂ : ℕ} (c₂ y : EuclideanSpace ℝ (Fin n₂))
    (k : Fin (n₁ + n₂)) :
    prodEmbed2Flat (n₁ := n₁) c₂ y k =
      if _ : k.1 < n₁ then 0 else (y - c₂) ⟨k.1 - n₁, by omega⟩ := rfl

private lemma prodEmbed1_isometry {n₁ n₂ : ℕ} (c₁ : EuclideanSpace ℝ (Fin n₁)) :
    Isometry (prodEmbed1 (n₂ := n₂) c₁) := by
  refine Isometry.of_dist_eq fun x y ↦ ?_
  change dist (prodEmbed1 (n₂ := n₂) c₁ x) (prodEmbed1 (n₂ := n₂) c₁ y) = dist x y
  rw [dist_eq_norm, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_add,
    Fin.sum_univ_add]
  have h1 : ∀ i : Fin n₁,
      (prodEmbed1 (n₂ := n₂) c₁ x (Fin.castAdd 1 (Fin.castAdd n₂ i)) -
        prodEmbed1 (n₂ := n₂) c₁ y (Fin.castAdd 1 (Fin.castAdd n₂ i))) ^ 2 =
      (x i - y i) ^ 2 := fun i ↦ by
    simp only [prodEmbed1_apply, Fin.val_castAdd, i.isLt, dite_eq_left]
    have hi : (⟨i.1, i.isLt⟩ : Fin n₁) = i := rfl
    rw [hi]; simp only [PiLp.sub_apply]; ring
  have h2 : ∀ j : Fin n₂,
      (prodEmbed1 (n₂ := n₂) c₁ x (Fin.castAdd 1 (Fin.natAdd n₁ j)) -
        prodEmbed1 (n₂ := n₂) c₁ y (Fin.castAdd 1 (Fin.natAdd n₁ j))) ^ 2 = 0 := fun j ↦ by
    simp [prodEmbed1_apply]
  have h3 :
      (prodEmbed1 (n₂ := n₂) c₁ x (Fin.natAdd (n₁ + n₂) (0 : Fin 1)) -
        prodEmbed1 (n₂ := n₂) c₁ y (Fin.natAdd (n₁ + n₂) (0 : Fin 1))) ^ 2 = 0 := by
    simp [prodEmbed1_apply]
  simp_rw [PiLp.sub_apply, h1, h2, Fin.sum_univ_one, h3, Finset.sum_const_zero, add_zero]

private lemma prodEmbed1Flat_isometry {n₁ n₂ : ℕ} (c₁ : EuclideanSpace ℝ (Fin n₁)) :
    Isometry (prodEmbed1Flat (n₂ := n₂) c₁) := by
  refine Isometry.of_dist_eq fun x y ↦ ?_
  change dist (prodEmbed1Flat (n₂ := n₂) c₁ x) (prodEmbed1Flat (n₂ := n₂) c₁ y) = dist x y
  rw [dist_eq_norm, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_add]
  have h1 : ∀ i : Fin n₁,
      (prodEmbed1Flat (n₂ := n₂) c₁ x (Fin.castAdd n₂ i) -
        prodEmbed1Flat (n₂ := n₂) c₁ y (Fin.castAdd n₂ i)) ^ 2 =
      (x i - y i) ^ 2 := fun i ↦ by
    simp only [prodEmbed1Flat_apply, Fin.val_castAdd, i.isLt, dite_eq_left]
    have hi : (⟨i.1, i.isLt⟩ : Fin n₁) = i := rfl
    rw [hi]; simp only [PiLp.sub_apply]; ring
  have h2 : ∀ j : Fin n₂,
      (prodEmbed1Flat (n₂ := n₂) c₁ x (Fin.natAdd n₁ j) -
        prodEmbed1Flat (n₂ := n₂) c₁ y (Fin.natAdd n₁ j)) ^ 2 = 0 := fun j ↦ by
    simp [prodEmbed1Flat_apply]
  simp_rw [PiLp.sub_apply, h1, h2, Finset.sum_const_zero, add_zero]

private lemma prodEmbed2_isometry {n₁ n₂ : ℕ} (c₂ : EuclideanSpace ℝ (Fin n₂)) (α : ℝ) :
    Isometry (prodEmbed2 (n₁ := n₁) c₂ α) := by
  refine Isometry.of_dist_eq fun x y ↦ ?_
  change dist (prodEmbed2 (n₁ := n₁) c₂ α x) (prodEmbed2 (n₁ := n₁) c₂ α y) = dist x y
  rw [dist_eq_norm, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_add,
    Fin.sum_univ_add]
  have h1 : ∀ i : Fin n₁,
      (prodEmbed2 (n₁ := n₁) c₂ α x (Fin.castAdd 1 (Fin.castAdd n₂ i)) -
        prodEmbed2 (n₁ := n₁) c₂ α y (Fin.castAdd 1 (Fin.castAdd n₂ i))) ^ 2 = 0 := fun i ↦ by
    simp [prodEmbed2_apply, i.isLt]
  have h2 : ∀ j : Fin n₂,
      (prodEmbed2 (n₁ := n₁) c₂ α x (Fin.castAdd 1 (Fin.natAdd n₁ j)) -
        prodEmbed2 (n₁ := n₁) c₂ α y (Fin.castAdd 1 (Fin.natAdd n₁ j))) ^ 2 =
      (x j - y j) ^ 2 := fun j ↦ by
    have hn1 : ¬ (Fin.castAdd 1 (Fin.natAdd n₁ j)).1 < n₁ := by simp
    have hn2 : (Fin.castAdd 1 (Fin.natAdd n₁ j)).1 < n₁ + n₂ := by simp [j.isLt]
    have hj : (⟨(Fin.castAdd 1 (Fin.natAdd n₁ j)).1 - n₁, by omega⟩ : Fin n₂) = j := by ext; simp
    simp only [prodEmbed2_apply]
    split_ifs
    simp only [hj, PiLp.sub_apply]; ring
  have h3 :
      (prodEmbed2 (n₁ := n₁) c₂ α x (Fin.natAdd (n₁ + n₂) (0 : Fin 1)) -
        prodEmbed2 (n₁ := n₁) c₂ α y (Fin.natAdd (n₁ + n₂) (0 : Fin 1))) ^ 2 = 0 := by
    simp [prodEmbed2_apply]
  simp_rw [PiLp.sub_apply, h1, h2, Fin.sum_univ_one, h3, Finset.sum_const_zero, zero_add, add_zero]

private lemma prodEmbed2Flat_isometry {n₁ n₂ : ℕ} (c₂ : EuclideanSpace ℝ (Fin n₂)) :
    Isometry (prodEmbed2Flat (n₁ := n₁) c₂) := by
  refine Isometry.of_dist_eq fun x y ↦ ?_
  change dist (prodEmbed2Flat (n₁ := n₁) c₂ x) (prodEmbed2Flat (n₁ := n₁) c₂ y) = dist x y
  rw [dist_eq_norm, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_add]
  have h1 : ∀ i : Fin n₁,
      (prodEmbed2Flat (n₁ := n₁) c₂ x (Fin.castAdd n₂ i) -
        prodEmbed2Flat (n₁ := n₁) c₂ y (Fin.castAdd n₂ i)) ^ 2 = 0 := fun i ↦ by
    simp [prodEmbed2Flat_apply, i.isLt]
  have h2 : ∀ j : Fin n₂,
      (prodEmbed2Flat (n₁ := n₁) c₂ x (Fin.natAdd n₁ j) -
        prodEmbed2Flat (n₁ := n₁) c₂ y (Fin.natAdd n₁ j)) ^ 2 =
      (x j - y j) ^ 2 := fun j ↦ by
    have hn1 : ¬ (Fin.natAdd n₁ j).1 < n₁ := by simp
    have hj : (⟨(Fin.natAdd n₁ j).1 - n₁, by omega⟩ : Fin n₂) = j := by ext; simp
    simp only [prodEmbed2Flat_apply]
    split_ifs
    simp only [hj, PiLp.sub_apply]; ring
  simp_rw [PiLp.sub_apply, h1, h2, Finset.sum_const_zero, zero_add]

private lemma norm_prodEmbed1_sub_prodEmbed2 {n₁ n₂ : ℕ}
    (c₁ x : EuclideanSpace ℝ (Fin n₁)) (c₂ y : EuclideanSpace ℝ (Fin n₂)) (α : ℝ) :
    ‖prodEmbed1 (n₂ := n₂) c₁ x - prodEmbed2 (n₁ := n₁) c₂ α y‖ ^ 2 =
      ‖x - c₁‖ ^ 2 + ‖y - c₂‖ ^ 2 + α ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_add, Fin.sum_univ_add]
  have h1 : ∀ i : Fin n₁,
      (prodEmbed1 (n₂ := n₂) c₁ x (Fin.castAdd 1 (Fin.castAdd n₂ i)) -
        prodEmbed2 (n₁ := n₁) c₂ α y (Fin.castAdd 1 (Fin.castAdd n₂ i))) ^ 2 =
      (x i - c₁ i) ^ 2 := fun i ↦ by
    simp [prodEmbed1_apply, prodEmbed2_apply, i.isLt, PiLp.sub_apply]
  have h2 : ∀ j : Fin n₂,
      (prodEmbed1 (n₂ := n₂) c₁ x (Fin.castAdd 1 (Fin.natAdd n₁ j)) -
        prodEmbed2 (n₁ := n₁) c₂ α y (Fin.castAdd 1 (Fin.natAdd n₁ j))) ^ 2 =
      (y j - c₂ j) ^ 2 := fun j ↦ by
    have hn1 : ¬ (Fin.castAdd 1 (Fin.natAdd n₁ j)).1 < n₁ := by simp
    have hn2 : (Fin.castAdd 1 (Fin.natAdd n₁ j)).1 < n₁ + n₂ := by simp [j.isLt]
    have hj : (⟨(Fin.castAdd 1 (Fin.natAdd n₁ j)).1 - n₁, by omega⟩ : Fin n₂) = j := by ext; simp
    simp only [prodEmbed1_apply, prodEmbed2_apply]
    split_ifs
    simp only [hj, PiLp.sub_apply]; ring
  have h3 :
      (prodEmbed1 (n₂ := n₂) c₁ x (Fin.natAdd (n₁ + n₂) (0 : Fin 1)) -
        prodEmbed2 (n₁ := n₁) c₂ α y (Fin.natAdd (n₁ + n₂) (0 : Fin 1))) ^ 2 = α ^ 2 := by
    simp [prodEmbed1_apply, prodEmbed2_apply]
  simp_rw [PiLp.sub_apply, h1, h2, Fin.sum_univ_one, h3]

private lemma norm_prodEmbed1Flat_sub_prodEmbed2Flat {n₁ n₂ : ℕ}
    (c₁ x : EuclideanSpace ℝ (Fin n₁)) (c₂ y : EuclideanSpace ℝ (Fin n₂)) :
    ‖prodEmbed1Flat (n₂ := n₂) c₁ x - prodEmbed2Flat (n₁ := n₁) c₂ y‖ ^ 2 =
      ‖x - c₁‖ ^ 2 + ‖y - c₂‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_add]
  have h1 : ∀ i : Fin n₁,
      (prodEmbed1Flat (n₂ := n₂) c₁ x (Fin.castAdd n₂ i) -
        prodEmbed2Flat (n₁ := n₁) c₂ y (Fin.castAdd n₂ i)) ^ 2 =
      (x i - c₁ i) ^ 2 := fun i ↦ by
    simp [prodEmbed1Flat_apply, prodEmbed2Flat_apply, i.isLt, PiLp.sub_apply]
  have h2 : ∀ j : Fin n₂,
      (prodEmbed1Flat (n₂ := n₂) c₁ x (Fin.natAdd n₁ j) -
        prodEmbed2Flat (n₁ := n₁) c₂ y (Fin.natAdd n₁ j)) ^ 2 =
      (y j - c₂ j) ^ 2 := fun j ↦ by
    have hn1 : ¬ (Fin.natAdd n₁ j).1 < n₁ := by simp
    have hj : (⟨(Fin.natAdd n₁ j).1 - n₁, by omega⟩ : Fin n₂) = j := by ext; simp
    simp only [prodEmbed1Flat_apply, prodEmbed2Flat_apply]
    split_ifs
    simp only [hj, PiLp.sub_apply]; ring
  simp_rw [PiLp.sub_apply, h1, h2]

/-- Proposition 2.4.6, sufficient condition: if
`Y₁.extent ^ 2 + Y₂.extent ^ 2 ≤ 1`, then `Y₁` and `Y₂` glue in `ℝ^(n₁ + n₂ + 1)`. -/
theorem areGlueableIn_of_extent_sq_add_le_one {I₁ n₁ I₂ n₂ : ℕ}
    (Y₁ : EquidistantSpacing I₁ n₁) (Y₂ : EquidistantSpacing I₂ n₂)
    (hext : Y₁.extent ^ 2 + Y₂.extent ^ 2 ≤ 1) :
    AreGlueableIn Y₁ Y₂ (n₁ + n₂ + 1) := by
  classical
  have h₁ : Y₁.HasGlueSite :=
    hasGlueSite_of_extent_sq_lt_one (a := Y₂.extent ^ 2) (b := 1) hext le_rfl
  have h₂ : Y₂.HasGlueSite :=
    hasGlueSite_of_extent_sq_lt_one (a := Y₁.extent ^ 2) (b := 1)
      (add_comm (Y₂.extent ^ 2) _ ▸ hext) le_rfl
  have hsq_le : Y₁.glueRadius h₁ ^ 2 + Y₂.glueRadius h₂ ^ 2 ≤ 1 := by
    rw [Y₁.extent_sq_eq_ofReal h₁, Y₂.extent_sq_eq_ofReal h₂,
      ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← ENNReal.ofReal_one] at hext
    exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp hext
  let f₁ := prodEmbed1 (n₂ := n₂) (Y₁.glueSite h₁)
  let α : ℝ := Real.sqrt (1 - Y₁.glueRadius h₁ ^ 2 - Y₂.glueRadius h₂ ^ 2)
  let f₂ := prodEmbed2 (n₁ := n₁) (Y₂.glueSite h₂) α
  have hf₁ : Isometry f₁ := prodEmbed1_isometry _
  have hf₂ : Isometry f₂ := prodEmbed2_isometry _ _
  have hcd : CanDirectGlue (Y₁.mapIsometry f₁ hf₁) (Y₂.mapIsometry f₂ hf₂) := by
    rintro x hx y hy
    rw [EquidistantSpacing.mapIsometry_locus, Set.mem_image] at hx hy
    obtain ⟨x₀, hx₀, rfl⟩ := hx; obtain ⟨y₀, hy₀, rfl⟩ := hy
    refine norm_eq_of_sq zero_le_one ?_
    rw [norm_prodEmbed1_sub_prodEmbed2, Y₁.norm_sub_glueSite_eq_glueRadius h₁ hx₀,
      Y₂.norm_sub_glueSite_eq_glueRadius h₂ hy₀, Real.sq_sqrt (by linarith)]
    ring
  refine ⟨directGlue (Y₁.mapIsometry f₁ hf₁) (Y₂.mapIsometry f₂ hf₂) hcd,
    f₁, f₂, hf₁, hf₂, fun i₁ ↦ ?_, fun i₂ ↦ ?_⟩
  · rw [directGlue_classes_inl, EquidistantSpacing.mapIsometry_classes]
  · rw [directGlue_classes_inr, EquidistantSpacing.mapIsometry_classes]

/-- Proposition 2.4.6, equality case: if
`Y₁.extent ^ 2 + Y₂.extent ^ 2 = 1`, then `Y₁` and `Y₂` glue in `ℝ^(n₁ + n₂)`. -/
theorem areGlueableIn_of_extent_sq_add_eq_one {I₁ n₁ I₂ n₂ : ℕ}
    (Y₁ : EquidistantSpacing I₁ n₁) (Y₂ : EquidistantSpacing I₂ n₂)
    (hext : Y₁.extent ^ 2 + Y₂.extent ^ 2 = 1) :
    AreGlueableIn Y₁ Y₂ (n₁ + n₂) := by
  classical
  have h₁ : Y₁.HasGlueSite :=
    hasGlueSite_of_extent_sq_lt_one (a := Y₂.extent ^ 2) (b := 1) hext.le le_rfl
  have h₂ : Y₂.HasGlueSite :=
    hasGlueSite_of_extent_sq_lt_one (a := Y₁.extent ^ 2) (b := 1)
      (add_comm (Y₂.extent ^ 2) _ ▸ hext.le) le_rfl
  have hsq_eq : Y₁.glueRadius h₁ ^ 2 + Y₂.glueRadius h₂ ^ 2 = 1 := by
    rw [Y₁.extent_sq_eq_ofReal h₁, Y₂.extent_sq_eq_ofReal h₂,
      ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← ENNReal.ofReal_one] at hext
    have h := congrArg ENNReal.toReal hext
    simpa [ENNReal.toReal_ofReal (by positivity :
      0 ≤ Y₁.glueRadius h₁ ^ 2 + Y₂.glueRadius h₂ ^ 2)] using h
  let f₁ := prodEmbed1Flat (n₂ := n₂) (Y₁.glueSite h₁)
  let f₂ := prodEmbed2Flat (n₁ := n₁) (Y₂.glueSite h₂)
  have hf₁ : Isometry f₁ := prodEmbed1Flat_isometry _
  have hf₂ : Isometry f₂ := prodEmbed2Flat_isometry _
  have hcd : CanDirectGlue (Y₁.mapIsometry f₁ hf₁) (Y₂.mapIsometry f₂ hf₂) := by
    rintro x hx y hy
    rw [EquidistantSpacing.mapIsometry_locus, Set.mem_image] at hx hy
    obtain ⟨x₀, hx₀, rfl⟩ := hx; obtain ⟨y₀, hy₀, rfl⟩ := hy
    refine norm_eq_of_sq zero_le_one ?_
    rw [norm_prodEmbed1Flat_sub_prodEmbed2Flat, Y₁.norm_sub_glueSite_eq_glueRadius h₁ hx₀,
      Y₂.norm_sub_glueSite_eq_glueRadius h₂ hy₀, hsq_eq]; norm_num
  refine ⟨directGlue (Y₁.mapIsometry f₁ hf₁) (Y₂.mapIsometry f₂ hf₂) hcd,
    f₁, f₂, hf₁, hf₂, fun i₁ ↦ ?_, fun i₂ ↦ ?_⟩
  · rw [directGlue_classes_inl, EquidistantSpacing.mapIsometry_classes]
  · rw [directGlue_classes_inr, EquidistantSpacing.mapIsometry_classes]

/-- Proposition 2.4.5: a spacing `Y` is glueable
with some spacing `Y'` if and only if `Y.extent ≤ 1`. -/
theorem exists_areGlueable_iff_extent_le_one {I n : ℕ} (Y : EquidistantSpacing I n) :
    (∃ I' n', ∃ Y' : EquidistantSpacing I' n', AreGlueable Y Y') ↔ Y.extent ≤ 1 := by
  classical
  constructor
  · rintro ⟨I', n', Y', m, Z, hZ⟩
    obtain ⟨_, _, _, _, h₁, _, _⟩ := hZ.recolor_two_glueSite_and_radius
    exact (Y.hasGlueSite_iff_extent_le_one).mp h₁
  · intro hext
    let Y' : EquidistantSpacing 1 0 :=
      { classes _ := {0}
        isEquidistant := IsEquidistantSpacing.of_eq_one rfl (fun _ ↦ ⟨0, by simp⟩)
          0 0 le_rfl zero_le_one (fun _ _ hy ↦ by rw [Set.mem_singleton_iff] at hy; simp [hy]) }
    have hY'ext : Y'.extent = 0 := by
      rw [EquidistantSpacing.extent_of_one]
      have h0 : Y'.radius 0 = 0 := (Y'.eq_center_and_radius_of_mem_classAffineSpan (i := 0)
        (c := 0) (r := 0)
        (by rw [EquidistantSpacing.classAffineSpan_def]
            exact mem_affineSpan ℝ (by simp [Y']))
        (fun y hy ↦ by
          change y ∈ ({(0 : EuclideanSpace ℝ (Fin 0))} : Set _) at hy
          rw [Set.mem_singleton_iff] at hy; simp [hy])).2.symm
      rw [h0]; simp
    have hsum : Y.extent ^ 2 + Y'.extent ^ 2 ≤ 1 := by
      rw [hY'ext, zero_pow (by decide), add_zero, ← one_pow 2]
      exact pow_le_pow_left' hext 2
    exact ⟨1, 0, Y', n + 0 + 1, areGlueableIn_of_extent_sq_add_le_one Y Y' hsum⟩

lemma directGlue_glueSite_data {I₁ I₂ m : ℕ}
    {Y₁ : EquidistantSpacing I₁ m} {Y₂ : EquidistantSpacing I₂ m}
    (hcd : CanDirectGlue Y₁ Y₂) :
    ∃ (h₁ : Y₁.HasGlueSite) (h₂ : Y₂.HasGlueSite),
      Y₁.glueRadius h₁ ^ 2 + ‖Y₁.glueSite h₁ - Y₂.glueSite h₂‖ ^ 2 + Y₂.glueRadius h₂ ^ 2 = 1 ∧
      (∀ x ∈ Y₁.locus, ∀ y ∈ Y₂.locus,
        ⟪x - Y₁.glueSite h₁, y - Y₂.glueSite h₂⟫_ℝ = 0 ∧
        ⟪x - Y₁.glueSite h₁, Y₁.glueSite h₁ - Y₂.glueSite h₂⟫_ℝ = 0 ∧
        ⟪Y₁.glueSite h₁ - Y₂.glueSite h₂, y - Y₂.glueSite h₂⟫_ℝ = 0) := by
  classical
  obtain ⟨y₂₀, hy₂₀⟩ := Y₂.locus_nonempty
  obtain ⟨y₁₀, hy₁₀⟩ := Y₁.locus_nonempty
  have h₁ : Y₁.HasGlueSite :=
    Y₁.hasGlueSite_of_forall_norm_sub_eq zero_le_one le_rfl (fun x hx ↦ hcd x hx y₂₀ hy₂₀)
  have h₂ : Y₂.HasGlueSite :=
    Y₂.hasGlueSite_of_forall_norm_sub_eq zero_le_one le_rfl
      (fun y hy ↦ by rw [norm_sub_rev]; exact hcd y₁₀ hy₁₀ y hy)
  let Z := directGlue Y₁ Y₂ hcd
  let p : Fin 2 → Set (Fin (I₁ + I₂)) :=
    ![finSumFinEquiv '' (Set.range Sum.inl), finSumFinEquiv '' (Set.range Sum.inr)]
  have hp : (∀ j, (p j).Nonempty) ∧ Pairwise (Disjoint on p) ∧ (⋃ j, p j) = Set.univ := by
    refine ⟨?_, ?_, ?_⟩
    · intro j; fin_cases j
      · exact ⟨finSumFinEquiv (Sum.inl ⟨0, Y₁.one_le⟩), Set.mem_image_of_mem _ ⟨_, rfl⟩⟩
      · exact ⟨finSumFinEquiv (Sum.inr ⟨0, Y₂.one_le⟩), Set.mem_image_of_mem _ ⟨_, rfl⟩⟩
    · intro a b hab; fin_cases a <;> fin_cases b <;> try exact absurd rfl hab
      all_goals
        rw [Function.onFun, Set.disjoint_left]
        rintro idx ⟨s₁, ⟨i, rfl⟩, rfl⟩ ⟨s₂, ⟨j, rfl⟩, heq⟩
        cases finSumFinEquiv.injective heq
    · ext idx; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      rcases hidx : finSumFinEquiv.symm idx with i₁ | i₂
      · refine ⟨0, ?_⟩
        have h : idx = finSumFinEquiv (Sum.inl i₁) :=
          finSumFinEquiv.symm.injective (by simp [hidx])
        rw [h]; exact Set.mem_image_of_mem finSumFinEquiv ⟨i₁, rfl⟩
      · refine ⟨1, ?_⟩
        have h : idx = finSumFinEquiv (Sum.inr i₂) :=
          finSumFinEquiv.symm.injective (by simp [hidx])
        rw [h]; exact Set.mem_image_of_mem finSumFinEquiv ⟨i₂, rfl⟩
  let Z₂ := Z.recolor p (le_refl 2) hp
  have hcls0 : Z₂.classes 0 = Y₁.locus := by
    ext z
    simp only [Z₂, Z, EquidistantSpacing.recolor_classes, p, Matrix.cons_val_zero, Set.mem_iUnion,
      Set.mem_image, Set.mem_range, exists_exists_eq_and, EquidistantSpacing.mem_locus_iff]
    exact ⟨fun ⟨_, ⟨i₁, rfl⟩, hz⟩ ↦ ⟨i₁, by rwa [directGlue_classes_inl] at hz⟩,
      fun ⟨i₁, hz⟩ ↦ ⟨_, ⟨i₁, rfl⟩, by rwa [directGlue_classes_inl]⟩⟩
  have hcls1 : Z₂.classes 1 = Y₂.locus := by
    ext z
    simp only [Z₂, Z, EquidistantSpacing.recolor_classes, p, Matrix.cons_val_one,
      Matrix.cons_val_zero, Set.mem_iUnion, Set.mem_image, Set.mem_range, exists_exists_eq_and,
      EquidistantSpacing.mem_locus_iff]
    exact ⟨fun ⟨_, ⟨i₂, rfl⟩, hz⟩ ↦ ⟨i₂, by rwa [directGlue_classes_inr] at hz⟩,
      fun ⟨i₂, hz⟩ ↦ ⟨_, ⟨i₂, rfl⟩, by rwa [directGlue_classes_inr]⟩⟩
  have hc0 := Z₂.eq_center_and_radius_of_mem_classAffineSpan (i := 0)
    (c := Y₁.glueSite h₁) (r := Y₁.glueRadius h₁)
    (by rw [EquidistantSpacing.classAffineSpan_def, hcls0]
        exact Y₁.glueSite_mem_affineSpan_locus h₁)
    (fun y hy ↦ by rw [hcls0] at hy; exact Y₁.norm_sub_glueSite_eq_glueRadius h₁ hy)
  have hc1 := Z₂.eq_center_and_radius_of_mem_classAffineSpan (i := 1)
    (c := Y₂.glueSite h₂) (r := Y₂.glueRadius h₂)
    (by rw [EquidistantSpacing.classAffineSpan_def, hcls1]
        exact Y₂.glueSite_mem_affineSpan_locus h₂)
    (fun y hy ↦ by rw [hcls1] at hy; exact Y₂.norm_sub_glueSite_eq_glueRadius h₂ hy)
  have hsq : Y₁.glueRadius h₁ ^ 2 + ‖Y₁.glueSite h₁ - Y₂.glueSite h₂‖ ^ 2 +
      Y₂.glueRadius h₂ ^ 2 = 1 := by
    have h := Z₂.norm_center_sub_center_sq (i := 0) (j := 1) (by decide)
    rw [← hc0.1, ← hc0.2, ← hc1.1, ← hc1.2] at h; linarith
  refine ⟨h₁, h₂, hsq, fun x hx y hy ↦ ?_⟩
  have hxZ : x ∈ Z₂.classes 0 := by rwa [hcls0]
  have hyZ : y ∈ Z₂.classes 1 := by rwa [hcls1]
  refine ⟨?_, ?_, ?_⟩
  · rw [hc0.1, hc1.1]
    exact (Z₂.classDirection_ortho (i := 0) (j := 1) (by decide)).inner_eq
      (Z₂.sub_center_mem_classDirection hxZ) (Z₂.sub_center_mem_classDirection hyZ)
  · rw [hc0.1, hc1.1]
    exact Z₂.inner_sub_center_center_sub_center_eq_zero 0 1 hxZ
  · rw [hc0.1, hc1.1, real_inner_comm]
    exact Z₂.inner_sub_center_center_sub_center_eq_zero 0 1 hyZ

private lemma isOrtho_vectorSpan_directGlue {I₁ I₂ m : ℕ}
    {Y₁ : EquidistantSpacing I₁ m} {Y₂ : EquidistantSpacing I₂ m}
    (hcd : CanDirectGlue Y₁ Y₂) :
    ∃ (h₁ : Y₁.HasGlueSite) (h₂ : Y₂.HasGlueSite),
      Y₁.glueRadius h₁ ^ 2 + ‖Y₁.glueSite h₁ - Y₂.glueSite h₂‖ ^ 2 + Y₂.glueRadius h₂ ^ 2 = 1 ∧
      vectorSpan ℝ Y₁.locus ⟂ vectorSpan ℝ Y₂.locus ∧
      (Y₁.glueSite h₁ - Y₂.glueSite h₂) ∈ (vectorSpan ℝ Y₁.locus ⊔ vectorSpan ℝ Y₂.locus)ᗮ := by
  obtain ⟨h₁, h₂, hsq, hortho⟩ := directGlue_glueSite_data hcd
  have hV12 : vectorSpan ℝ Y₁.locus ⟂ vectorSpan ℝ Y₂.locus := by
    rw [vectorSpan_def, vectorSpan_def, Submodule.isOrtho_span]
    rintro _ ⟨x₁, hx₁, x₂, hx₂, rfl⟩ _ ⟨y₁, hy₁, y₂, hy₂, rfl⟩
    change ⟪x₁ -ᵥ x₂, y₁ -ᵥ y₂⟫_ℝ = 0
    have heq1 : x₁ -ᵥ x₂ = (x₁ - Y₁.glueSite h₁) - (x₂ - Y₁.glueSite h₁) := by
      rw [vsub_eq_sub]; abel
    have heq2 : y₁ -ᵥ y₂ = (y₁ - Y₂.glueSite h₂) - (y₂ - Y₂.glueSite h₂) := by
      rw [vsub_eq_sub]; abel
    rw [heq1, heq2, inner_sub_left]
    rw [inner_sub_right (x₁ - Y₁.glueSite h₁), inner_sub_right (x₂ - Y₁.glueSite h₁),
      (hortho x₁ hx₁ y₁ hy₁).1, (hortho x₁ hx₁ y₂ hy₂).1,
      (hortho x₂ hx₂ y₁ hy₁).1, (hortho x₂ hx₂ y₂ hy₂).1]; norm_num
  have hc_orth : Y₁.glueSite h₁ - Y₂.glueSite h₂ ∈
      (vectorSpan ℝ Y₁.locus ⊔ vectorSpan ℝ Y₂.locus)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    rcases Submodule.mem_sup.mp hw with ⟨u, hu, v, hv, rfl⟩
    rw [inner_add_left]
    have hu0 : ⟪u, Y₁.glueSite h₁ - Y₂.glueSite h₂⟫_ℝ = 0 := by
      rw [vectorSpan_def] at hu
      refine Submodule.span_induction ?_ (by simp)
        (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
        (fun r a _ ha ↦ by rw [inner_smul_left, ha, mul_zero]) hu
      rintro _ ⟨x₁, hx₁, x₂, hx₂, rfl⟩
      obtain ⟨y₀, hy₀⟩ := Y₂.locus_nonempty
      change ⟪x₁ -ᵥ x₂, Y₁.glueSite h₁ - Y₂.glueSite h₂⟫_ℝ = 0
      have heq1 : x₁ -ᵥ x₂ = (x₁ - Y₁.glueSite h₁) - (x₂ - Y₁.glueSite h₁) := by
        rw [vsub_eq_sub]; abel
      rw [heq1, inner_sub_left, (hortho x₁ hx₁ y₀ hy₀).2.1, (hortho x₂ hx₂ y₀ hy₀).2.1, sub_zero]
    have hv0 : ⟪v, Y₁.glueSite h₁ - Y₂.glueSite h₂⟫_ℝ = 0 := by
      rw [vectorSpan_def] at hv
      refine Submodule.span_induction ?_ (by simp)
        (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
        (fun r a _ ha ↦ by rw [inner_smul_left, ha, mul_zero]) hv
      rintro _ ⟨y₁, hy₁, y₂, hy₂, rfl⟩
      obtain ⟨x₀, hx₀⟩ := Y₁.locus_nonempty
      change ⟪y₁ -ᵥ y₂, Y₁.glueSite h₁ - Y₂.glueSite h₂⟫_ℝ = 0
      have heq2 : y₁ -ᵥ y₂ = (y₁ - Y₂.glueSite h₂) - (y₂ - Y₂.glueSite h₂) := by
        rw [vsub_eq_sub]; abel
      have h1 := (hortho x₀ hx₀ y₁ hy₁).2.2
      have h2 := (hortho x₀ hx₀ y₂ hy₂).2.2
      rw [real_inner_comm] at h1 h2
      rw [heq2, inner_sub_left, h1, h2, sub_zero]
    rw [hu0, hv0, add_zero]
  exact ⟨h₁, h₂, hsq, hV12, hc_orth⟩

/-- Proposition 2.4.6, necessary condition: if
`Y₁` and `Y₂` glue in `ℝ^m`, then `Y₁.extent ^ 2 + Y₂.extent ^ 2 ≤ 1`. -/
theorem extent_sq_add_le_one_of_areGlueableIn {I₁ n₁ I₂ n₂ m : ℕ}
    {Y₁ : EquidistantSpacing I₁ n₁} {Y₂ : EquidistantSpacing I₂ n₂}
    (h : AreGlueableIn Y₁ Y₂ m) :
    Y₁.extent ^ 2 + Y₂.extent ^ 2 ≤ 1 := by
  classical
  rcases h with ⟨Z, hZ⟩
  obtain ⟨f₁, f₂, hf₁, hf₂, hcd, rfl⟩ := hZ.exists_directGlue
  obtain ⟨h₁', h₂', hsq, _⟩ := directGlue_glueSite_data hcd
  have h₁ : Y₁.HasGlueSite := (Y₁.mapIsometry_hasGlueSite f₁ hf₁).mp h₁'
  have h₂ : Y₂.HasGlueSite := (Y₂.mapIsometry_hasGlueSite f₂ hf₂).mp h₂'
  rw [Y₁.extent_sq_eq_ofReal h₁, Y₂.extent_sq_eq_ofReal h₂,
    ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← ENNReal.ofReal_one,
    ENNReal.ofReal_le_ofReal_iff zero_le_one]
  rw [← Y₁.mapIsometry_glueRadius f₁ hf₁ h₁, ← Y₂.mapIsometry_glueRadius f₂ hf₂ h₂]
  have hr1 : (Y₁.mapIsometry f₁ hf₁).glueRadius
      ((Y₁.mapIsometry_hasGlueSite f₁ hf₁).mpr h₁) =
      (Y₁.mapIsometry f₁ hf₁).glueRadius h₁' := rfl
  have hr2 : (Y₂.mapIsometry f₂ hf₂).glueRadius
      ((Y₂.mapIsometry_hasGlueSite f₂ hf₂).mpr h₂) =
      (Y₂.mapIsometry f₂ hf₂).glueRadius h₂' := rfl
  rw [hr1, hr2]
  nlinarith [sq_nonneg ‖(Y₁.mapIsometry f₁ hf₁).glueSite h₁' -
    (Y₂.mapIsometry f₂ hf₂).glueSite h₂'‖]

/-- Proposition 2.4.6, minimal-dimension
necessary equality: if `Y₁` and `Y₂` glue in `ℝ^(d₁ + d₂)` where
`d₁ = finrank(vectorSpan ℝ Y₁.locus)` and `d₂ = finrank(vectorSpan ℝ Y₂.locus)`, then
`Y₁.extent ^ 2 + Y₂.extent ^ 2 = 1`. -/
theorem extent_sq_add_eq_one_of_areGlueableIn_locusDim {I₁ n₁ I₂ n₂ : ℕ}
    {Y₁ : EquidistantSpacing I₁ n₁} {Y₂ : EquidistantSpacing I₂ n₂}
    (h : AreGlueableIn Y₁ Y₂
      (Module.finrank ℝ (vectorSpan ℝ Y₁.locus) + Module.finrank ℝ (vectorSpan ℝ Y₂.locus))) :
    Y₁.extent ^ 2 + Y₂.extent ^ 2 = 1 := by
  classical
  rcases h with ⟨Z, hZ⟩
  obtain ⟨f₁, f₂, hf₁, hf₂, hcd, rfl⟩ := hZ.exists_directGlue
  let Y₁' := Y₁.mapIsometry f₁ hf₁
  let Y₂' := Y₂.mapIsometry f₂ hf₂
  obtain ⟨h₁', h₂', hsq, hV12, hc_orth⟩ := isOrtho_vectorSpan_directGlue hcd
  have h₁ : Y₁.HasGlueSite := (Y₁.mapIsometry_hasGlueSite f₁ hf₁).mp h₁'
  have h₂ : Y₂.HasGlueSite := (Y₂.mapIsometry_hasGlueSite f₂ hf₂).mp h₂'
  have hdim1 : Module.finrank ℝ (vectorSpan ℝ Y₁'.locus) =
      Module.finrank ℝ (vectorSpan ℝ Y₁.locus) := by
    change Module.finrank ℝ (vectorSpan ℝ (Y₁.mapIsometry f₁ hf₁).locus) = _
    rw [Y₁.mapIsometry_locus]; exact finrank_vectorSpan_image_of_isometry f₁ hf₁ Y₁.locus
  have hdim2 : Module.finrank ℝ (vectorSpan ℝ Y₂'.locus) =
      Module.finrank ℝ (vectorSpan ℝ Y₂.locus) := by
    change Module.finrank ℝ (vectorSpan ℝ (Y₂.mapIsometry f₂ hf₂).locus) = _
    rw [Y₂.mapIsometry_locus]; exact finrank_vectorSpan_image_of_isometry f₂ hf₂ Y₂.locus
  have hV_sum : Module.finrank ℝ ↥(vectorSpan ℝ Y₁'.locus ⊔ vectorSpan ℝ Y₂'.locus) =
      Module.finrank ℝ (vectorSpan ℝ Y₁.locus) + Module.finrank ℝ (vectorSpan ℝ Y₂.locus) := by
    have hinf : vectorSpan ℝ Y₁'.locus ⊓ vectorSpan ℝ Y₂'.locus = ⊥ :=
      disjoint_iff.mp hV12.disjoint
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq
      (vectorSpan ℝ Y₁'.locus) (vectorSpan ℝ Y₂'.locus)
    rw [hinf, finrank_bot, add_zero, hdim1, hdim2] at hadd; exact hadd
  have hfull : vectorSpan ℝ Y₁'.locus ⊔ vectorSpan ℝ Y₂'.locus = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [hV_sum, finrank_euclideanSpace_fin]
  rw [hfull] at hc_orth
  have hc0 : Y₁'.glueSite h₁' - Y₂'.glueSite h₂' = 0 :=
    inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp hc_orth _ trivial)
  rw [hc0, norm_zero, zero_pow (by decide), add_zero] at hsq
  rw [Y₁.extent_sq_eq_ofReal h₁, Y₂.extent_sq_eq_ofReal h₂,
    ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← ENNReal.ofReal_one]
  congr 1
  have hr1 : Y₁.glueRadius h₁ = Y₁'.glueRadius h₁' :=
    (Y₁.mapIsometry_glueRadius f₁ hf₁ h₁).symm
  have hr2 : Y₂.glueRadius h₂ = Y₂'.glueRadius h₂' :=
    (Y₂.mapIsometry_glueRadius f₂ hf₂ h₂).symm
  rw [hr1, hr2, hsq]

/-- Minimal-dimension phrasing of Proposition 2.4.6:
if `n₁` and `n₂` are the minimal dimensions in which `Y₁` and `Y₂` isometrically embed, and
`Y₁` and `Y₂` glue in `ℝ^(n₁ + n₂)`, then `Y₁.extent ^ 2 + Y₂.extent ^ 2 = 1`. -/
theorem extent_sq_add_eq_one_of_areGlueableIn_minimalDim {I₁ n₁ I₂ n₂ : ℕ}
    (Y₁ : EquidistantSpacing I₁ n₁) (Y₂ : EquidistantSpacing I₂ n₂)
    (hmin₁ : ∀ k, Y₁.IsometricEmbedsInto k → n₁ ≤ k)
    (hmin₂ : ∀ k, Y₂.IsometricEmbedsInto k → n₂ ≤ k)
    (h : AreGlueableIn Y₁ Y₂ (n₁ + n₂)) :
    Y₁.extent ^ 2 + Y₂.extent ^ 2 = 1 := by
  have hd₁ : Module.finrank ℝ (vectorSpan ℝ Y₁.locus) = n₁ :=
    le_antisymm (by have h1 := Submodule.finrank_le (vectorSpan ℝ Y₁.locus)
                    rwa [finrank_euclideanSpace_fin] at h1)
      (hmin₁ _ (Y₁.isometricEmbedsInto_iff_finrank_le.mpr le_rfl))
  have hd₂ : Module.finrank ℝ (vectorSpan ℝ Y₂.locus) = n₂ :=
    le_antisymm (by have h2 := Submodule.finrank_le (vectorSpan ℝ Y₂.locus)
                    rwa [finrank_euclideanSpace_fin] at h2)
      (hmin₂ _ (Y₂.isometricEmbedsInto_iff_finrank_le.mpr le_rfl))
  exact extent_sq_add_eq_one_of_areGlueableIn_locusDim (by rwa [hd₁, hd₂])

private lemma exists_linearIsometry_map_to_coordSpan {n : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (s : Fin (Module.finrank ℝ W) ↪ Fin n) :
    ∃ U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
      W.map U.toLinearMap =
        Submodule.span ℝ (Set.range fun j : Fin (Module.finrank ℝ W) ↦
          (EuclideanSpace.single (s j) (1 : ℝ) : EuclideanSpace ℝ (Fin n))) := by
  let V : Fin 1 → Submodule ℝ (EuclideanSpace ℝ (Fin n)) := fun _ ↦ W
  let V' : Fin 1 → Submodule ℝ (EuclideanSpace ℝ (Fin n)) := fun _ ↦
    Submodule.span ℝ (Set.range fun j : Fin (Module.finrank ℝ W) ↦
      (EuclideanSpace.single (s j) (1 : ℝ) : EuclideanSpace ℝ (Fin n)))
  have hon : Orthonormal ℝ (fun j : Fin (Module.finrank ℝ W) ↦
      (EuclideanSpace.single (s j) (1 : ℝ) : EuclideanSpace ℝ (Fin n))) :=
    EuclideanSpace.orthonormal_single.comp s s.injective
  have hdim : ∀ i : Fin 1, Module.finrank ℝ (V i) = Module.finrank ℝ (V' i) := fun _ ↦ by
    change Module.finrank ℝ W = _
    rw [finrank_span_eq_card hon.linearIndependent, Fintype.card_fin]
  obtain ⟨U, _, hU⟩ := exists_rotation_map_subspaces (V := V) (V' := V')
    (fun i j h ↦ absurd (Subsingleton.elim i j) h)
    (fun i j h ↦ absurd (Subsingleton.elim i j) h) hdim
  exact ⟨U, hU 0⟩

private lemma coordSpan_isOrtho {n d₁ d₂ : ℕ}
    (s₁ : Fin d₁ ↪ Fin n) (s₂ : Fin d₂ ↪ Fin n)
    (hdisj : Disjoint (Set.range s₁) (Set.range s₂)) :
    Submodule.span ℝ (Set.range fun i : Fin d₁ ↦
        (EuclideanSpace.single (s₁ i) (1 : ℝ) : EuclideanSpace ℝ (Fin n))) ⟂
      Submodule.span ℝ (Set.range fun j : Fin d₂ ↦
        (EuclideanSpace.single (s₂ j) (1 : ℝ) : EuclideanSpace ℝ (Fin n))) := by
  rw [Submodule.isOrtho_span]
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  have hne : s₁ i ≠ s₂ j := fun h ↦
    Set.disjoint_left.mp hdisj ⟨i, rfl⟩ (h ▸ ⟨j, rfl⟩)
  exact EuclideanSpace.orthonormal_single.inner_eq_zero hne

private lemma coordSpan_mem_orthogonal_single {n d : ℕ}
    (s : Fin d ↪ Fin n) (k : Fin n) (hk : k ∉ Set.range s) :
    ∀ v ∈ Submodule.span ℝ (Set.range fun i : Fin d ↦
        (EuclideanSpace.single (s i) (1 : ℝ) : EuclideanSpace ℝ (Fin n))),
      ⟪v, EuclideanSpace.single k (1 : ℝ)⟫_ℝ = 0 := by
  intro v hv
  refine Submodule.span_induction ?_ (by simp)
    (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
    (fun r a _ ha ↦ by rw [inner_smul_left, ha, mul_zero]) hv
  rintro _ ⟨i, rfl⟩
  exact EuclideanSpace.orthonormal_single.inner_eq_zero (fun h ↦ hk ⟨i, h⟩)

/-- Corollary 2.4.7:
two spacings `Y₁ : EquidistantSpacing I₁ n` and `Y₂ : EquidistantSpacing I₂ n` glue in `ℝ^n` if
and only if `Y₁.extent ^ 2 + Y₂.extent ^ 2 ≤ 1` and either `Y₁.extent ^ 2 + Y₂.extent ^ 2 = 1`
with `d₁ + d₂ ≤ n`, or `Y₁.extent ^ 2 + Y₂.extent ^ 2 < 1` with `d₁ + d₂ + 1 ≤ n` (equivalently
`1 ≤ n` and `d₁ + d₂ ≤ n - 1`, where `dᵢ = finrank (vectorSpan ℝ Yᵢ.locus)`). -/
theorem areGlueableIn_sameDim_iff {I₁ I₂ n : ℕ}
    (Y₁ : EquidistantSpacing I₁ n) (Y₂ : EquidistantSpacing I₂ n) :
    AreGlueableIn Y₁ Y₂ n ↔
      Y₁.extent ^ 2 + Y₂.extent ^ 2 ≤ 1 ∧
        ((Y₁.extent ^ 2 + Y₂.extent ^ 2 = 1 ∧
          Module.finrank ℝ (vectorSpan ℝ Y₁.locus) +
            Module.finrank ℝ (vectorSpan ℝ Y₂.locus) ≤ n) ∨
        (Y₁.extent ^ 2 + Y₂.extent ^ 2 < 1 ∧
          Module.finrank ℝ (vectorSpan ℝ Y₁.locus) +
            Module.finrank ℝ (vectorSpan ℝ Y₂.locus) + 1 ≤ n)) := by
  classical
  constructor
  · intro h
    have hle := extent_sq_add_le_one_of_areGlueableIn h
    refine ⟨hle, ?_⟩
    rcases h with ⟨Z, hZ⟩
    obtain ⟨f₁, f₂, hf₁, hf₂, hcd, rfl⟩ := hZ.exists_directGlue
    obtain ⟨h₁', h₂', hsq, hV12, hc_orth⟩ := isOrtho_vectorSpan_directGlue hcd
    let Y₁' := Y₁.mapIsometry f₁ hf₁
    let Y₂' := Y₂.mapIsometry f₂ hf₂
    have hdim1 : Module.finrank ℝ (vectorSpan ℝ Y₁'.locus) =
        Module.finrank ℝ (vectorSpan ℝ Y₁.locus) := by
      change Module.finrank ℝ (vectorSpan ℝ (Y₁.mapIsometry f₁ hf₁).locus) = _
      rw [Y₁.mapIsometry_locus]; exact finrank_vectorSpan_image_of_isometry f₁ hf₁ Y₁.locus
    have hdim2 : Module.finrank ℝ (vectorSpan ℝ Y₂'.locus) =
        Module.finrank ℝ (vectorSpan ℝ Y₂.locus) := by
      change Module.finrank ℝ (vectorSpan ℝ (Y₂.mapIsometry f₂ hf₂).locus) = _
      rw [Y₂.mapIsometry_locus]; exact finrank_vectorSpan_image_of_isometry f₂ hf₂ Y₂.locus
    have hinf12 : vectorSpan ℝ Y₁'.locus ⊓ vectorSpan ℝ Y₂'.locus = ⊥ :=
      disjoint_iff.mp hV12.disjoint
    have hadd1 := Submodule.finrank_sup_add_finrank_inf_eq
      (vectorSpan ℝ Y₁'.locus) (vectorSpan ℝ Y₂'.locus)
    rw [hinf12, finrank_bot, add_zero, hdim1, hdim2] at hadd1
    rcases eq_or_lt_of_le hle with heq | hlt
    · left
      refine ⟨heq, ?_⟩
      have hle_n := Submodule.finrank_le (vectorSpan ℝ Y₁'.locus ⊔ vectorSpan ℝ Y₂'.locus)
      rw [finrank_euclideanSpace_fin] at hle_n
      omega
    · right
      refine ⟨hlt, ?_⟩
      have h₁ : Y₁.HasGlueSite := (Y₁.mapIsometry_hasGlueSite f₁ hf₁).mp h₁'
      have h₂ : Y₂.HasGlueSite := (Y₂.mapIsometry_hasGlueSite f₂ hf₂).mp h₂'
      have hsum_lt : Y₁'.glueRadius h₁' ^ 2 + Y₂'.glueRadius h₂' ^ 2 < 1 := by
        rw [Y₁.extent_sq_eq_ofReal h₁, Y₂.extent_sq_eq_ofReal h₂,
          ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← ENNReal.ofReal_one,
          ENNReal.ofReal_lt_ofReal_iff zero_lt_one] at hlt
        have hr1 : Y₁.glueRadius h₁ = Y₁'.glueRadius h₁' :=
          (Y₁.mapIsometry_glueRadius f₁ hf₁ h₁).symm
        have hr2 : Y₂.glueRadius h₂ = Y₂'.glueRadius h₂' :=
          (Y₂.mapIsometry_glueRadius f₂ hf₂ h₂).symm
        rwa [← hr1, ← hr2]
      have hc_ne : Y₁'.glueSite h₁' - Y₂'.glueSite h₂' ≠ 0 := by
        intro hz; rw [hz, norm_zero, zero_pow (by decide), add_zero] at hsq; linarith
      let Vc := Submodule.span ℝ {Y₁'.glueSite h₁' - Y₂'.glueSite h₂'}
      have hVc_orth : Vc ⟂ (vectorSpan ℝ Y₁'.locus ⊔ vectorSpan ℝ Y₂'.locus) := by
        rw [Submodule.isOrtho_iff_le]
        intro v hv
        rcases Submodule.mem_span_singleton.mp hv with ⟨r, rfl⟩
        exact Submodule.smul_mem _ r hc_orth
      have hinfc : Vc ⊓ (vectorSpan ℝ Y₁'.locus ⊔ vectorSpan ℝ Y₂'.locus) = ⊥ :=
        disjoint_iff.mp hVc_orth.disjoint
      have hadd2 := Submodule.finrank_sup_add_finrank_inf_eq Vc
        (vectorSpan ℝ Y₁'.locus ⊔ vectorSpan ℝ Y₂'.locus)
      rw [hinfc, finrank_bot, add_zero, finrank_span_singleton hc_ne] at hadd2
      have hle_n := Submodule.finrank_le (Vc ⊔ (vectorSpan ℝ Y₁'.locus ⊔ vectorSpan ℝ Y₂'.locus))
      rw [finrank_euclideanSpace_fin] at hle_n
      omega
  · rintro ⟨hle, (⟨heq, hdim⟩ | ⟨hlt, hdim⟩)⟩
    · have h₁ : Y₁.HasGlueSite :=
        hasGlueSite_of_extent_sq_lt_one (a := Y₂.extent ^ 2) (b := 1) heq.le le_rfl
      have h₂ : Y₂.HasGlueSite :=
        hasGlueSite_of_extent_sq_lt_one (a := Y₁.extent ^ 2) (b := 1)
          (add_comm (Y₂.extent ^ 2) _ ▸ heq.le) le_rfl
      have hsq_eq : Y₁.glueRadius h₁ ^ 2 + Y₂.glueRadius h₂ ^ 2 = 1 := by
        rw [Y₁.extent_sq_eq_ofReal h₁, Y₂.extent_sq_eq_ofReal h₂,
          ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← ENNReal.ofReal_one] at heq
        have ht := congrArg ENNReal.toReal heq
        simpa [ENNReal.toReal_ofReal (by positivity :
          0 ≤ Y₁.glueRadius h₁ ^ 2 + Y₂.glueRadius h₂ ^ 2)] using ht
      set d₁ := Module.finrank ℝ (vectorSpan ℝ Y₁.locus)
      set d₂ := Module.finrank ℝ (vectorSpan ℝ Y₂.locus)
      let s₁ : Fin d₁ ↪ Fin n := ⟨fun i ↦ ⟨i.1, by omega⟩, fun a b h ↦
        Fin.ext (by simpa using congrArg Fin.val h)⟩
      let s₂ : Fin d₂ ↪ Fin n := ⟨fun j ↦ ⟨d₁ + j.1, by omega⟩, fun a b h ↦
        Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega)⟩
      have hdisj : Disjoint (Set.range s₁) (Set.range s₂) := by
        rw [Set.disjoint_left]
        rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
        have hv : (s₂ j).1 = (s₁ i).1 := congrArg Fin.val hj
        change d₁ + j.1 = i.1 at hv
        have hi := i.isLt
        omega
      obtain ⟨U₁, hU₁⟩ := exists_linearIsometry_map_to_coordSpan (vectorSpan ℝ Y₁.locus) s₁
      obtain ⟨U₂, hU₂⟩ := exists_linearIsometry_map_to_coordSpan (vectorSpan ℝ Y₂.locus) s₂
      let f₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
        fun x ↦ U₁ (x - Y₁.glueSite h₁)
      let f₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
        fun y ↦ U₂ (y - Y₂.glueSite h₂)
      have hf₁ : Isometry f₁ := U₁.isometry.comp (isometry_sub_right' (Y₁.glueSite h₁))
      have hf₂ : Isometry f₂ := U₂.isometry.comp (isometry_sub_right' (Y₂.glueSite h₂))
      have hV12 := coordSpan_isOrtho s₁ s₂ hdisj
      have hcd : CanDirectGlue (Y₁.mapIsometry f₁ hf₁) (Y₂.mapIsometry f₂ hf₂) := by
        rintro x hx y hy
        rw [EquidistantSpacing.mapIsometry_locus, Set.mem_image] at hx hy
        obtain ⟨x₀, hx₀, rfl⟩ := hx; obtain ⟨y₀, hy₀, rfl⟩ := hy
        have hx_mem : U₁ (x₀ - Y₁.glueSite h₁) ∈
            Submodule.span ℝ (Set.range fun i : Fin d₁ ↦
              (EuclideanSpace.single (s₁ i) (1 : ℝ) : EuclideanSpace ℝ (Fin n))) := by
          rw [← hU₁]; refine Submodule.mem_map_of_mem ?_
          change x₀ -ᵥ Y₁.glueSite h₁ ∈ vectorSpan ℝ Y₁.locus
          rw [← direction_affineSpan]
          exact AffineSubspace.vsub_mem_direction (mem_affineSpan ℝ hx₀)
            (Y₁.glueSite_mem_affineSpan_locus h₁)
        have hy_mem : U₂ (y₀ - Y₂.glueSite h₂) ∈
            Submodule.span ℝ (Set.range fun j : Fin d₂ ↦
              (EuclideanSpace.single (s₂ j) (1 : ℝ) : EuclideanSpace ℝ (Fin n))) := by
          rw [← hU₂]; refine Submodule.mem_map_of_mem ?_
          change y₀ -ᵥ Y₂.glueSite h₂ ∈ vectorSpan ℝ Y₂.locus
          rw [← direction_affineSpan]
          exact AffineSubspace.vsub_mem_direction (mem_affineSpan ℝ hy₀)
            (Y₂.glueSite_mem_affineSpan_locus h₂)
        have ho := hV12.inner_eq hx_mem hy_mem
        refine norm_eq_of_sq zero_le_one ?_
        rw [norm_sub_sq_real]
        have hnx : ‖f₁ x₀‖ = Y₁.glueRadius h₁ := by
          dsimp only [f₁]; rw [U₁.norm_map, Y₁.norm_sub_glueSite_eq_glueRadius h₁ hx₀]
        have hny : ‖f₂ y₀‖ = Y₂.glueRadius h₂ := by
          dsimp only [f₂]; rw [U₂.norm_map, Y₂.norm_sub_glueSite_eq_glueRadius h₂ hy₀]
        change ‖f₁ x₀‖ ^ 2 - 2 * ⟪f₁ x₀, f₂ y₀⟫_ℝ + ‖f₂ y₀‖ ^ 2 = 1 ^ 2
        rw [ho, hnx, hny]; linarith
      refine ⟨directGlue (Y₁.mapIsometry f₁ hf₁) (Y₂.mapIsometry f₂ hf₂) hcd,
        f₁, f₂, hf₁, hf₂, fun i₁ ↦ ?_, fun i₂ ↦ ?_⟩
      · rw [directGlue_classes_inl, EquidistantSpacing.mapIsometry_classes]
      · rw [directGlue_classes_inr, EquidistantSpacing.mapIsometry_classes]
    · have h₁ : Y₁.HasGlueSite :=
        hasGlueSite_of_extent_sq_lt_one (a := Y₂.extent ^ 2) (b := 1) hlt.le le_rfl
      have h₂ : Y₂.HasGlueSite :=
        hasGlueSite_of_extent_sq_lt_one (a := Y₁.extent ^ 2) (b := 1)
          (add_comm (Y₂.extent ^ 2) _ ▸ hlt.le) le_rfl
      have hsq_lt : Y₁.glueRadius h₁ ^ 2 + Y₂.glueRadius h₂ ^ 2 < 1 := by
        rw [Y₁.extent_sq_eq_ofReal h₁, Y₂.extent_sq_eq_ofReal h₂,
          ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← ENNReal.ofReal_one,
          ENNReal.ofReal_lt_ofReal_iff zero_lt_one] at hlt
        exact hlt
      set d₁ := Module.finrank ℝ (vectorSpan ℝ Y₁.locus)
      set d₂ := Module.finrank ℝ (vectorSpan ℝ Y₂.locus)
      let kLast : Fin n := ⟨n - 1, by omega⟩
      let s₁ : Fin d₁ ↪ Fin n := ⟨fun i ↦ ⟨i.1, by omega⟩, fun a b h ↦
        Fin.ext (by simpa using congrArg Fin.val h)⟩
      let s₂ : Fin d₂ ↪ Fin n := ⟨fun j ↦ ⟨d₁ + j.1, by omega⟩, fun a b h ↦
        Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega)⟩
      have hdisj : Disjoint (Set.range s₁) (Set.range s₂) := by
        rw [Set.disjoint_left]
        rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
        have hv : (s₂ j).1 = (s₁ i).1 := congrArg Fin.val hj
        change d₁ + j.1 = i.1 at hv
        have hi := i.isLt
        omega
      have hk1 : kLast ∉ Set.range s₁ := by
        rintro ⟨i, hi⟩
        have hv : (s₁ i).1 = kLast.1 := congrArg Fin.val hi
        change i.1 = n - 1 at hv
        have hi_lt : i.1 < d₁ := i.isLt
        omega
      have hk2 : kLast ∉ Set.range s₂ := by
        rintro ⟨j, hj⟩
        have hv : (s₂ j).1 = kLast.1 := congrArg Fin.val hj
        change d₁ + j.1 = n - 1 at hv
        have hj_lt : j.1 < d₂ := j.isLt
        omega
      obtain ⟨U₁, hU₁⟩ := exists_linearIsometry_map_to_coordSpan (vectorSpan ℝ Y₁.locus) s₁
      obtain ⟨U₂, hU₂⟩ := exists_linearIsometry_map_to_coordSpan (vectorSpan ℝ Y₂.locus) s₂
      let α : ℝ := Real.sqrt (1 - Y₁.glueRadius h₁ ^ 2 - Y₂.glueRadius h₂ ^ 2)
      let shift : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single kLast α
      let f₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
        fun x ↦ U₁ (x - Y₁.glueSite h₁)
      let f₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
        fun y ↦ U₂ (y - Y₂.glueSite h₂) + shift
      have hf₁ : Isometry f₁ := U₁.isometry.comp (isometry_sub_right' (Y₁.glueSite h₁))
      have hf₂ : Isometry f₂ :=
        (isometry_add_right' shift).comp (U₂.isometry.comp (isometry_sub_right' (Y₂.glueSite h₂)))
      have hV12 := coordSpan_isOrtho s₁ s₂ hdisj
      have hcd : CanDirectGlue (Y₁.mapIsometry f₁ hf₁) (Y₂.mapIsometry f₂ hf₂) := by
        rintro x hx y hy
        rw [EquidistantSpacing.mapIsometry_locus, Set.mem_image] at hx hy
        obtain ⟨x₀, hx₀, rfl⟩ := hx; obtain ⟨y₀, hy₀, rfl⟩ := hy
        have hx_mem : U₁ (x₀ - Y₁.glueSite h₁) ∈
            Submodule.span ℝ (Set.range fun i : Fin d₁ ↦
              (EuclideanSpace.single (s₁ i) (1 : ℝ) : EuclideanSpace ℝ (Fin n))) := by
          rw [← hU₁]; refine Submodule.mem_map_of_mem ?_
          change x₀ -ᵥ Y₁.glueSite h₁ ∈ vectorSpan ℝ Y₁.locus
          rw [← direction_affineSpan]
          exact AffineSubspace.vsub_mem_direction (mem_affineSpan ℝ hx₀)
            (Y₁.glueSite_mem_affineSpan_locus h₁)
        have hy_mem : U₂ (y₀ - Y₂.glueSite h₂) ∈
            Submodule.span ℝ (Set.range fun j : Fin d₂ ↦
              (EuclideanSpace.single (s₂ j) (1 : ℝ) : EuclideanSpace ℝ (Fin n))) := by
          rw [← hU₂]; refine Submodule.mem_map_of_mem ?_
          change y₀ -ᵥ Y₂.glueSite h₂ ∈ vectorSpan ℝ Y₂.locus
          rw [← direction_affineSpan]
          exact AffineSubspace.vsub_mem_direction (mem_affineSpan ℝ hy₀)
            (Y₂.glueSite_mem_affineSpan_locus h₂)
        have ho12 := hV12.inner_eq hx_mem hy_mem
        have ho1s : ⟪U₁ (x₀ - Y₁.glueSite h₁), shift⟫_ℝ = 0 := by
          dsimp only [shift]
          rw [single_smul_one', inner_smul_right,
            coordSpan_mem_orthogonal_single s₁ kLast hk1 _ hx_mem, mul_zero]
        have ho2s : ⟪U₂ (y₀ - Y₂.glueSite h₂), shift⟫_ℝ = 0 := by
          dsimp only [shift]
          rw [single_smul_one', inner_smul_right,
            coordSpan_mem_orthogonal_single s₂ kLast hk2 _ hy_mem, mul_zero]
        refine norm_eq_of_sq zero_le_one ?_
        have hdecomp : f₁ x₀ - f₂ y₀ =
            U₁ (x₀ - Y₁.glueSite h₁) - (U₂ (y₀ - Y₂.glueSite h₂) + shift) := rfl
        rw [hdecomp, norm_sub_sq_real, norm_add_sq_real, inner_add_right, ho12, ho1s, ho2s]
        have hnx : ‖U₁ (x₀ - Y₁.glueSite h₁)‖ = Y₁.glueRadius h₁ := by
          rw [U₁.norm_map, Y₁.norm_sub_glueSite_eq_glueRadius h₁ hx₀]
        have hny : ‖U₂ (y₀ - Y₂.glueSite h₂)‖ = Y₂.glueRadius h₂ := by
          rw [U₂.norm_map, Y₂.norm_sub_glueSite_eq_glueRadius h₂ hy₀]
        have hns : ‖shift‖ ^ 2 = 1 - Y₁.glueRadius h₁ ^ 2 - Y₂.glueRadius h₂ ^ 2 := by
          dsimp only [shift, α]
          rw [norm_single', sq_abs, Real.sq_sqrt (by linarith)]
        change ‖U₁ (x₀ - Y₁.glueSite h₁)‖ ^ 2 - 2 * (0 + 0) +
            (‖U₂ (y₀ - Y₂.glueSite h₂)‖ ^ 2 + 2 * 0 + ‖shift‖ ^ 2) = 1 ^ 2
        rw [hnx, hny, hns]; ring
      refine ⟨directGlue (Y₁.mapIsometry f₁ hf₁) (Y₂.mapIsometry f₂ hf₂) hcd,
        f₁, f₂, hf₁, hf₂, fun i₁ ↦ ?_, fun i₂ ↦ ?_⟩
      · rw [directGlue_classes_inl, EquidistantSpacing.mapIsometry_classes]
      · rw [directGlue_classes_inr, EquidistantSpacing.mapIsometry_classes]

end Papers.arxiv_2602_18440

end
