module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Puthawala, "Maximal Equidistant
   Spacings", arXiv:2602.18440v1, https://arxiv.org/abs/2602.18440v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_18440.GluingExtent

/-!
# Glued Extent, Glue-Site Formulas, and Coordinate Calculations

This module formalizes the remaining Subsection 2.4 propositions
(`prop:extent-of-glueable-equidistant-spacings` through `prop:calc-2`) of Michael Puthawala,
*Maximal Equidistant Spacings* (`arXiv:2602.18440v1`), building on
`Papers.arxiv_2602_18440.GluingExtent`, under standard Lean axioms.

## Main declarations

* `directGlue_sphere_center_and_radius`: exact circumcenter and circumradius formulas on any direct
  gluing with `Y₁.extent ^ 2 + Y₂.extent ^ 2 < 1` (both finite-extent and `r > 1` regimes).
* `glueRadius_directGlue_eq`, `glueRadius_directGlue_of_eq_glueRadius`,
  `glued_extent_formula_div_zero_counterexample`: glued extent formula and the `e₁ = e₂ = √2/2`
  division-by-zero boundary erratum witness.
* `glueSite_directGlue_eq`, `exists_glueable_not_hasGlueSite_glued`: glued glue-site formula and
  concrete 2D counterexample where `e₁^2 + e₂^2 < 1` yet the glued spacing has infinite extent.
* `equilateralSpacing`, `equilateralSpacing_glueSite_and_extent`: extent `√(n / (2 (n + 1)))`
  of the `(n + 1)`-class equilateral spacing in `ℝ^n`.
* `glueSite_directGlue_calc1`, `glueSite_directGlue_calc2`: coordinate calculations Calc I and
  Calc II.

## Source correspondence

* `\label{prop:extent-of-glueable-equidistant-spacings}`: `glueRadius_directGlue_eq`,
  `glueRadius_directGlue_of_eq_glueRadius`, `glued_extent_formula_div_zero_counterexample`.
* `\label{cor:glue-site-of-gluing}`: `glueSite_directGlue_eq`,
  `exists_glueable_not_hasGlueSite_glued`.
* `\label{cor:extent-of-equidistant-spacing}`: `equilateralSpacing`,
  `equilateralSpacing_glueSite_and_extent`.
* `\label{prop:calc-1}`: `glueSite_directGlue_calc1`.
* `\label{prop:calc-2}`: `glueSite_directGlue_calc2`.

## Formalization Notes

* `glued_extent_formula_div_zero_counterexample`: in Proposition
  `\ref{prop:extent-of-glueable-equidistant-spacings}`, when `e₁ = e₂ = √2 / 2` (`e₁² + e₂² = 1`),
  the rational expression `√(1 - 4 e₁² e₂²) / (2 √(1 - e₁² - e₂²))` degenerates to `0 / 0`,
  whereas the glued spacing (`exampleGluing2DPair1` and `exampleGluing2DPair2`) has finite extent
  `√2 / 2 ≠ 0`.
* `exists_glueable_not_hasGlueSite_glued`: Corollary `\ref{cor:glue-site-of-gluing}` asserts that
  whenever `Y₁` and `Y₂` glue together, the glued spacing has a glue site given by the formula;
  however, for `Y₁ = {(±√(4/5), 0)}` and `Y₂ = {(0, √(1/5))}` in `ℝ²` (`e₁² + e₂² = 4/5 < 1`),
  `Y₁` and `Y₂` glue directly in `ℝ²` while the resulting spacing has circumradius `√5 / 2 > 1`
  and hence no glue site (`extent = ⊤`).
-/

@[expose] public section

noncomputable section

open Affine AffineSubspace Finset Function Module Submodule
open scoped ENNReal InnerProductSpace RealInnerProductSpace EuclideanSpace

namespace Papers.arxiv_2602_18440

/-! ### Section 6: Glued Extent, Glue Site, and Boundary Counterexamples
    (Prop 2.4.8, Cor 2.4.9) -/

/-- Exact circumsphere center and radius of `directGlue Y₁ Y₂ hcd` in
`affineSpan ℝ (Y₁.locus ∪ Y₂.locus)`: whenever `Y₁.extent ^ 2 + Y₂.extent ^ 2 < 1`, the point
`c_∨ = (1 / 2) • (c₁ + c₂) + δ • (c₁ - c₂)` with `δ = (e₁^2 - e₂^2) / (2 (1 - e₁^2 - e₂^2))`
lies in `affineSpan ℝ (directGlue Y₁ Y₂ hcd).locus` and satisfies
`‖z - c_∨‖ = √((1 - 4 e₁^2 e₂^2) / (4 (1 - e₁^2 - e₂^2)))` for every `z` in the glued locus. -/
theorem directGlue_sphere_center_and_radius {I₁ I₂ n : ℕ}
    {Y₁ : EquidistantSpacing I₁ n} {Y₂ : EquidistantSpacing I₂ n}
    (hcd : CanDirectGlue Y₁ Y₂)
    (hlt : Y₁.extent ^ 2 + Y₂.extent ^ 2 < 1) :
    ∃ (h₁ : Y₁.HasGlueSite) (h₂ : Y₂.HasGlueSite),
      let e₁ := Y₁.glueRadius h₁
      let e₂ := Y₂.glueRadius h₂
      let δ := (e₁ ^ 2 - e₂ ^ 2) / (2 * (1 - e₁ ^ 2 - e₂ ^ 2))
      let cVee := (1 / 2 : ℝ) • (Y₁.glueSite h₁ + Y₂.glueSite h₂) +
        δ • (Y₁.glueSite h₁ - Y₂.glueSite h₂)
      let rVee := Real.sqrt ((1 - 4 * e₁ ^ 2 * e₂ ^ 2) / (4 * (1 - e₁ ^ 2 - e₂ ^ 2)))
      0 < 1 - e₁ ^ 2 - e₂ ^ 2 ∧
      0 ≤ (1 - 4 * e₁ ^ 2 * e₂ ^ 2) / (4 * (1 - e₁ ^ 2 - e₂ ^ 2)) ∧
      cVee ∈ affineSpan ℝ (directGlue Y₁ Y₂ hcd).locus ∧
      (∀ z ∈ (directGlue Y₁ Y₂ hcd).locus, ‖z - cVee‖ = rVee) := by
  classical
  obtain ⟨h₁, h₂, hsq, hortho⟩ := directGlue_glueSite_data hcd
  have hγ_pos : 0 < 1 - Y₁.glueRadius h₁ ^ 2 - Y₂.glueRadius h₂ ^ 2 := by
    rw [Y₁.extent_sq_eq_ofReal h₁, Y₂.extent_sq_eq_ofReal h₂,
      ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← ENNReal.ofReal_one,
      ENNReal.ofReal_lt_ofReal_iff zero_lt_one] at hlt
    linarith
  have hnorm_c : ‖Y₁.glueSite h₁ - Y₂.glueSite h₂‖ ^ 2 =
      1 - Y₁.glueRadius h₁ ^ 2 - Y₂.glueRadius h₂ ^ 2 := by linarith
  have h1_4_nonneg : 0 ≤ 1 - 4 * Y₁.glueRadius h₁ ^ 2 * Y₂.glueRadius h₂ ^ 2 := by
    have hr1 : Y₁.glueRadius h₁ ^ 2 ≤ 1 := by
      have := Y₁.glueRadius_nonneg h₁; have := Y₁.glueRadius_le_one h₁; nlinarith
    have hr2 : Y₂.glueRadius h₂ ^ 2 ≤ 1 := by
      have := Y₂.glueRadius_nonneg h₂; have := Y₂.glueRadius_le_one h₂; nlinarith
    have hsum : Y₁.glueRadius h₁ ^ 2 + Y₂.glueRadius h₂ ^ 2 < 1 := by linarith
    have hmul : 4 * Y₁.glueRadius h₁ ^ 2 * Y₂.glueRadius h₂ ^ 2 ≤
        (Y₁.glueRadius h₁ ^ 2 + Y₂.glueRadius h₂ ^ 2) ^ 2 := by
      nlinarith [sq_nonneg (Y₁.glueRadius h₁ ^ 2 - Y₂.glueRadius h₂ ^ 2)]
    nlinarith
  have hfrac_nonneg : 0 ≤ (1 - 4 * Y₁.glueRadius h₁ ^ 2 * Y₂.glueRadius h₂ ^ 2) /
      (4 * (1 - Y₁.glueRadius h₁ ^ 2 - Y₂.glueRadius h₂ ^ 2)) :=
    div_nonneg h1_4_nonneg (by positivity)
  refine ⟨h₁, h₂, ?_⟩
  intro e₁ e₂ δ cVee rVee
  refine ⟨hγ_pos, hfrac_nonneg, ?_, ?_⟩
  · have hc1 : Y₁.glueSite h₁ ∈ affineSpan ℝ (directGlue Y₁ Y₂ hcd).locus := by
      rw [directGlue_locus]
      exact affineSpan_mono ℝ Set.subset_union_left (Y₁.glueSite_mem_affineSpan_locus h₁)
    have hc2 : Y₂.glueSite h₂ ∈ affineSpan ℝ (directGlue Y₁ Y₂ hcd).locus := by
      rw [directGlue_locus]
      exact affineSpan_mono ℝ Set.subset_union_right (Y₂.glueSite_mem_affineSpan_locus h₂)
    have hcomb : cVee = AffineMap.lineMap (Y₁.glueSite h₁) (Y₂.glueSite h₂) (1 / 2 - δ) := by
      rw [AffineMap.lineMap_apply_module]; dsimp only [cVee]; module
    rw [hcomb]; exact AffineMap.lineMap_mem (1 / 2 - δ) hc1 hc2
  · intro z hz
    rw [directGlue_locus, Set.mem_union] at hz
    refine norm_eq_of_sq (Real.sqrt_nonneg _) ?_
    rw [Real.sq_sqrt hfrac_nonneg]
    have hγne : 1 - e₁ ^ 2 - e₂ ^ 2 ≠ 0 := hγ_pos.ne'
    rcases hz with hz₁ | hz₂
    · obtain ⟨y₀, hy₀⟩ := Y₂.locus_nonempty
      have ho := (hortho z hz₁ y₀ hy₀).2.1
      have hcVee_sub : Y₁.glueSite h₁ - cVee =
          (1 / 2 - δ) • (Y₁.glueSite h₁ - Y₂.glueSite h₂) := by
        dsimp only [cVee]; module
      have ho_z : ⟪z - Y₁.glueSite h₁, Y₁.glueSite h₁ - cVee⟫_ℝ = 0 := by
        rw [hcVee_sub, inner_smul_right, ho, mul_zero]
      rw [show z - cVee = (z - Y₁.glueSite h₁) + (Y₁.glueSite h₁ - cVee) by abel,
        norm_add_sq_real, ho_z, Y₁.norm_sub_glueSite_eq_glueRadius h₁ hz₁,
        hcVee_sub, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hnorm_c]
      dsimp only [e₁, e₂, δ]
      have h1 : (1 - Y₁.glueRadius h₁ ^ 2 - Y₂.glueRadius h₂ ^ 2) ≠ 0 := hγne
      field_simp [h1]; ring
    · obtain ⟨x₀, hx₀⟩ := Y₁.locus_nonempty
      have ho := (hortho x₀ hx₀ z hz₂).2.2
      have hcVee_sub : Y₂.glueSite h₂ - cVee =
          -(1 / 2 + δ) • (Y₁.glueSite h₁ - Y₂.glueSite h₂) := by
        dsimp only [cVee]; module
      have ho_z : ⟪z - Y₂.glueSite h₂, Y₂.glueSite h₂ - cVee⟫_ℝ = 0 := by
        rw [hcVee_sub, inner_smul_right, real_inner_comm, ho, mul_zero]
      rw [show z - cVee = (z - Y₂.glueSite h₂) + (Y₂.glueSite h₂ - cVee) by abel,
        norm_add_sq_real, ho_z, Y₂.norm_sub_glueSite_eq_glueRadius h₂ hz₂,
        hcVee_sub, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hnorm_c]
      dsimp only [e₁, e₂, δ]
      have h1 : (1 - Y₁.glueRadius h₁ ^ 2 - Y₂.glueRadius h₂ ^ 2) ≠ 0 := hγne
      field_simp [h1]; ring

/-- Proposition 2.4.8:
for any direct gluing `Z = directGlue Y₁ Y₂ hcd` with finite glued extent (`Z.HasGlueSite`),
if `Y₁.extent ^ 2 + Y₂.extent ^ 2 < 1` then `Z.glueRadius` equals
`√(1 - 4 e₁^2 e₂^2) / (2 √(1 - e₁^2 - e₂^2))`. -/
theorem glueRadius_directGlue_eq {I₁ I₂ n : ℕ}
    {Y₁ : EquidistantSpacing I₁ n} {Y₂ : EquidistantSpacing I₂ n}
    (hcd : CanDirectGlue Y₁ Y₂) (hZ : (directGlue Y₁ Y₂ hcd).HasGlueSite)
    (hlt : Y₁.extent ^ 2 + Y₂.extent ^ 2 < 1) :
    ∃ (h₁ : Y₁.HasGlueSite) (h₂ : Y₂.HasGlueSite),
      let e₁ := Y₁.glueRadius h₁
      let e₂ := Y₂.glueRadius h₂
      (directGlue Y₁ Y₂ hcd).glueRadius hZ =
        Real.sqrt (1 - 4 * e₁ ^ 2 * e₂ ^ 2) / (2 * Real.sqrt (1 - e₁ ^ 2 - e₂ ^ 2)) := by
  obtain ⟨h₁, h₂, _, _, hc_mem, hdist⟩ := directGlue_sphere_center_and_radius hcd hlt
  refine ⟨h₁, h₂, ?_⟩
  have h := (directGlue Y₁ Y₂ hcd).eq_glueSite_and_glueRadius_of_mem_affineSpan hZ hc_mem hdist
  rw [← h.2]
  have h1_4 : 0 ≤ 1 - 4 * Y₁.glueRadius h₁ ^ 2 * Y₂.glueRadius h₂ ^ 2 := by
    have hmul : 4 * Y₁.glueRadius h₁ ^ 2 * Y₂.glueRadius h₂ ^ 2 ≤
        (Y₁.glueRadius h₁ ^ 2 + Y₂.glueRadius h₂ ^ 2) ^ 2 := by
      nlinarith [sq_nonneg (Y₁.glueRadius h₁ ^ 2 - Y₂.glueRadius h₂ ^ 2)]
    rw [Y₁.extent_sq_eq_ofReal h₁, Y₂.extent_sq_eq_ofReal h₂,
      ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← ENNReal.ofReal_one,
      ENNReal.ofReal_lt_ofReal_iff zero_lt_one] at hlt
    nlinarith
  rw [Real.sqrt_div h1_4, show (4 : ℝ) * (1 - Y₁.glueRadius h₁ ^ 2 - Y₂.glueRadius h₂ ^ 2) =
      2 ^ 2 * (1 - Y₁.glueRadius h₁ ^ 2 - Y₂.glueRadius h₂ ^ 2) by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]

/-- Proposition 2.4.8 boundary case (`e₁^2 + e₂^2 = 1` with `e₁ = e₂`): when
`Y₁.extent ^ 2 + Y₂.extent ^ 2 = 1` and both spacings share the same glue radius, both glue sites
coincide and the glued spacing has glue site `c₁ = c₂` and glue radius `√2 / 2`. -/
theorem glueRadius_directGlue_of_eq_glueRadius {I₁ I₂ n : ℕ}
    {Y₁ : EquidistantSpacing I₁ n} {Y₂ : EquidistantSpacing I₂ n}
    (hcd : CanDirectGlue Y₁ Y₂)
    (h1eq : Y₁.extent ^ 2 + Y₂.extent ^ 2 = 1)
    (heq : ∀ (h₁ : Y₁.HasGlueSite) (h₂ : Y₂.HasGlueSite), Y₁.glueRadius h₁ = Y₂.glueRadius h₂) :
    ∃ (h₁ : Y₁.HasGlueSite) (_ : Y₂.HasGlueSite) (hZ : (directGlue Y₁ Y₂ hcd).HasGlueSite),
      (directGlue Y₁ Y₂ hcd).glueSite hZ = Y₁.glueSite h₁ ∧
      (directGlue Y₁ Y₂ hcd).glueRadius hZ = Real.sqrt 2 / 2 := by
  classical
  obtain ⟨h₁, _h₂, hsq, _⟩ := directGlue_glueSite_data hcd
  have h1sq : Y₁.glueRadius h₁ ^ 2 + Y₂.glueRadius _h₂ ^ 2 = 1 := by
    rw [Y₁.extent_sq_eq_ofReal h₁, Y₂.extent_sq_eq_ofReal _h₂,
      ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← ENNReal.ofReal_one] at h1eq
    have ht := congrArg ENNReal.toReal h1eq
    simpa [ENNReal.toReal_ofReal (by positivity :
      0 ≤ Y₁.glueRadius h₁ ^ 2 + Y₂.glueRadius _h₂ ^ 2)] using ht
  have hc_eq : Y₁.glueSite h₁ = Y₂.glueSite _h₂ := by
    have hnorm0 : ‖Y₁.glueSite h₁ - Y₂.glueSite _h₂‖ ^ 2 = 0 := by linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0))
  have hr_eq : Y₁.glueRadius h₁ = Y₂.glueRadius _h₂ := heq h₁ _h₂
  have hr1 : Y₁.glueRadius h₁ = Real.sqrt 2 / 2 := by
    have h2 : Y₁.glueRadius h₁ ^ 2 = (Real.sqrt 2 / 2) ^ 2 := by
      rw [div_pow, Real.sq_sqrt zero_le_two]
      rw [← hr_eq] at h1sq
      linarith
    exact (sq_eq_sq₀ (Y₁.glueRadius_nonneg h₁) (by positivity)).mp h2
  have hdist : ∀ z ∈ (directGlue Y₁ Y₂ hcd).locus,
      ‖z - Y₁.glueSite h₁‖ = Real.sqrt 2 / 2 := by
    intro z hz; rw [directGlue_locus, Set.mem_union] at hz
    rcases hz with hz₁ | hz₂
    · rw [Y₁.norm_sub_glueSite_eq_glueRadius h₁ hz₁, hr1]
    · rw [hc_eq, Y₂.norm_sub_glueSite_eq_glueRadius _h₂ hz₂, ← hr_eq, hr1]
  have hZ : (directGlue Y₁ Y₂ hcd).HasGlueSite :=
    (directGlue Y₁ Y₂ hcd).hasGlueSite_of_forall_norm_sub_eq
      (by positivity) (by nlinarith [Real.sq_sqrt zero_le_two]) hdist
  have hcmem : Y₁.glueSite h₁ ∈ affineSpan ℝ (directGlue Y₁ Y₂ hcd).locus := by
    rw [directGlue_locus]
    exact affineSpan_mono ℝ Set.subset_union_left (Y₁.glueSite_mem_affineSpan_locus h₁)
  have hres := (directGlue Y₁ Y₂ hcd).eq_glueSite_and_glueRadius_of_mem_affineSpan hZ hcmem hdist
  exact ⟨h₁, _h₂, hZ, hres.1.symm, hres.2.symm⟩

/-- Boundary erratum witness for Proposition 2.4.8:
for `exampleGluing2DPair1` and `exampleGluing2DPair2`, `e₁ = e₂ = √2 / 2` so `1 - e₁^2 - e₂^2 = 0`
and `√(1 - 4 e₁^2 e₂^2) / (2 √(1 - e₁^2 - e₂^2))` evaluates to `0`, whereas the true glued extent
is `√2 / 2 > 0`. -/
theorem glued_extent_formula_div_zero_counterexample :
    let e₁ := exampleGluing2DPair1.glueRadius exampleGluing2DPair1.hasGlueSite_of_one
    let e₂ := exampleGluing2DPair2.glueRadius exampleGluing2DPair2.hasGlueSite_of_one
    exampleGluing2DPair1.extent ^ 2 + exampleGluing2DPair2.extent ^ 2 = 1 ∧
    Real.sqrt (1 - 4 * e₁ ^ 2 * e₂ ^ 2) / (2 * Real.sqrt (1 - e₁ ^ 2 - e₂ ^ 2)) = 0 ∧
    (directGlue exampleGluing2DPair1 exampleGluing2DPair2 canDirectGlue_exampleGluing2D).extent =
      ENNReal.ofReal (Real.sqrt 2 / 2) ∧
    (ENNReal.ofReal (Real.sqrt 2 / 2) : ℝ≥0∞) ≠ 0 := by
  intro e₁ e₂
  have he1 : e₁ = Real.sqrt 2 / 2 := exampleGluing2DPair1_glueSite.2
  have he2 : e₂ = Real.sqrt 2 / 2 := exampleGluing2DPair2_glueSite.2
  have he1sq : e₁ ^ 2 = 1 / 2 := by rw [he1, div_pow, Real.sq_sqrt zero_le_two]; norm_num
  have he2sq : e₂ ^ 2 = 1 / 2 := by rw [he2, div_pow, Real.sq_sqrt zero_le_two]; norm_num
  have hext1 : exampleGluing2DPair1.extent = ENNReal.ofReal (Real.sqrt 2 / 2) := by
    rw [exampleGluing2DPair1.extent_eq_ofReal exampleGluing2DPair1.hasGlueSite_of_one]
    exact congrArg ENNReal.ofReal he1
  have hext2 : exampleGluing2DPair2.extent = ENNReal.ofReal (Real.sqrt 2 / 2) := by
    rw [exampleGluing2DPair2.extent_eq_ofReal exampleGluing2DPair2.hasGlueSite_of_one]
    exact congrArg ENNReal.ofReal he2
  have hsum : exampleGluing2DPair1.extent ^ 2 + exampleGluing2DPair2.extent ^ 2 = 1 := by
    rw [hext1, hext2]
    have hp : (ENNReal.ofReal (Real.sqrt 2 / 2)) ^ 2 = ENNReal.ofReal (1 / 2) := by
      rw [← ENNReal.ofReal_pow (by positivity), div_pow, Real.sq_sqrt zero_le_two]; norm_num
    rw [hp, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hform : Real.sqrt (1 - 4 * e₁ ^ 2 * e₂ ^ 2) / (2 * Real.sqrt (1 - e₁ ^ 2 - e₂ ^ 2)) = 0 := by
    rw [he1sq, he2sq]; norm_num
  have hextZ :
      (directGlue exampleGluing2DPair1 exampleGluing2DPair2 canDirectGlue_exampleGluing2D).extent =
        ENNReal.ofReal (Real.sqrt 2 / 2) := by
    obtain ⟨_, _, hZ, _, hrZ⟩ :=
      glueRadius_directGlue_of_eq_glueRadius canDirectGlue_exampleGluing2D hsum (fun _ _ ↦ by
        change exampleGluing2DPair1.glueRadius exampleGluing2DPair1.hasGlueSite_of_one =
          exampleGluing2DPair2.glueRadius exampleGluing2DPair2.hasGlueSite_of_one
        exact he1.trans he2.symm)
    rw [(directGlue _ _ _).extent_eq_ofReal hZ, hrZ]
  refine ⟨hsum, hform, hextZ, ?_⟩
  rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
  positivity

/-- Corollary 2.4.9: when `Y₁` and `Y₂` glue directly and
`Y₁.extent ^ 2 + Y₂.extent ^ 2 < 1`, if the glued spacing has a glue site `hZ` (`extent ≤ 1`),
then `Z.glueSite hZ = (1/2) (c₁ + c₂) + δ (c₁ - c₂)` where
`δ = (e₁^2 - e₂^2) / (2 (1 - e₁^2 - e₂^2))`. -/
theorem glueSite_directGlue_eq {I₁ I₂ n : ℕ}
    {Y₁ : EquidistantSpacing I₁ n} {Y₂ : EquidistantSpacing I₂ n}
    (hcd : CanDirectGlue Y₁ Y₂) (hZ : (directGlue Y₁ Y₂ hcd).HasGlueSite)
    (hlt : Y₁.extent ^ 2 + Y₂.extent ^ 2 < 1) :
    ∃ (h₁ : Y₁.HasGlueSite) (h₂ : Y₂.HasGlueSite),
      let e₁ := Y₁.glueRadius h₁
      let e₂ := Y₂.glueRadius h₂
      let δ := (e₁ ^ 2 - e₂ ^ 2) / (2 * (1 - e₁ ^ 2 - e₂ ^ 2))
      (directGlue Y₁ Y₂ hcd).glueSite hZ =
        (1 / 2 : ℝ) • (Y₁.glueSite h₁ + Y₂.glueSite h₂) +
          δ • (Y₁.glueSite h₁ - Y₂.glueSite h₂) := by
  obtain ⟨h₁, h₂, _, _, hc_mem, hdist⟩ := directGlue_sphere_center_and_radius hcd hlt
  refine ⟨h₁, h₂, ?_⟩
  have h := (directGlue Y₁ Y₂ hcd).eq_glueSite_and_glueRadius_of_mem_affineSpan hZ hc_mem hdist
  exact h.1.symm

/-- Erratum witness for Corollary 2.4.9: two spacings in `ℝ^2`
(`Y₁ = {(±√(4/5), 0)}` with `e₁ = √(4/5)` and `Y₂ = {(0, √(1/5))}` with `e₂ = 0`) glue directly
with `e₁^2 + e₂^2 = 4/5 < 1`, yet `directGlue Y₁ Y₂` has circumradius `√5 / 2 > 1`, hence no glue
site and infinite extent `⊤`. -/
theorem exists_glueable_not_hasGlueSite_glued :
    ∃ (Y₁ : EquidistantSpacing 1 2) (Y₂ : EquidistantSpacing 1 2)
      (hcd : CanDirectGlue Y₁ Y₂),
      Y₁.extent ^ 2 + Y₂.extent ^ 2 < 1 ∧
      ¬ (directGlue Y₁ Y₂ hcd).HasGlueSite ∧
      (directGlue Y₁ Y₂ hcd).extent = ⊤ := by
  let a : ℝ := Real.sqrt (4 / 5)
  let b : ℝ := Real.sqrt (1 / 5)
  have ha_sq : a ^ 2 = 4 / 5 := Real.sq_sqrt (by norm_num)
  have hb_sq : b ^ 2 = 1 / 5 := Real.sq_sqrt (by norm_num)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by norm_num)
  have hb_pos : 0 < b := Real.sqrt_pos.mpr (by norm_num)
  let Y₁ : EquidistantSpacing 1 2 :=
    { classes _ := {!₂[a, 0], !₂[-a, 0]}
      isEquidistant := by
        refine IsEquidistantSpacing.of_eq_one rfl (fun _ ↦ ⟨!₂[a, 0], by simp⟩)
          0 a ha_pos.le (Real.sqrt_le_one.mpr (by norm_num)) ?_
        rintro _ y (rfl | rfl) <;> refine norm_eq_of_sq ha_pos.le ?_ <;>
          · rw [sub_zero, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [ha_sq] }
  let Y₂ : EquidistantSpacing 1 2 :=
    { classes _ := {!₂[0, b]}
      isEquidistant := IsEquidistantSpacing.of_eq_one rfl (fun _ ↦ ⟨!₂[0, b], by simp⟩)
        !₂[0, b] 0 le_rfl zero_le_one
        (fun _ y hy ↦ by rw [Set.mem_singleton_iff] at hy; simp [hy]) }
  have hcd : CanDirectGlue Y₁ Y₂ := by
    rintro x hx y hy
    rw [EquidistantSpacing.mem_locus_iff] at hx hy
    obtain ⟨i₁, hx⟩ := hx; obtain ⟨i₂, hy⟩ := hy
    have hi₁ : i₁ = 0 := Subsingleton.elim _ _; have hi₂ : i₂ = 0 := Subsingleton.elim _ _
    subst hi₁ hi₂
    change x ∈ ({!₂[a, 0], !₂[-a, 0]} : Set _) at hx
    change y ∈ ({!₂[0, b]} : Set _) at hy
    rw [Set.mem_singleton_iff] at hy; subst hy
    rcases hx with rfl | rfl <;> refine norm_eq_of_sq zero_le_one ?_ <;>
      · rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [ha_sq, hb_sq]; norm_num
  have h₁ : Y₁.HasGlueSite := Y₁.hasGlueSite_of_one
  have h₂ : Y₂.HasGlueSite := Y₂.hasGlueSite_of_one
  have hneg : -!₂[a, 0] = !₂[-a, 0] := by ext k; fin_cases k <;> simp
  have hp1 : !₂[a, 0] ∈ Y₁.locus := by
    rw [EquidistantSpacing.mem_locus_iff]
    exact ⟨0, by change !₂[a, 0] ∈ ({!₂[a, 0], !₂[-a, 0]} : Set _); simp⟩
  have hp2 : -!₂[a, 0] ∈ Y₁.locus := by
    rw [hneg, EquidistantSpacing.mem_locus_iff]
    exact ⟨0, by change !₂[-a, 0] ∈ ({!₂[a, 0], !₂[-a, 0]} : Set _); simp⟩
  have h1cr := Y₁.eq_glueSite_and_glueRadius_of_mem_affineSpan h₁
    (zero_mem_affineSpan_pair_neg hp1 hp2)
    (fun y hy ↦ by
      rw [EquidistantSpacing.mem_locus_iff] at hy
      obtain ⟨i, hy⟩ := hy; have hi : i = 0 := Subsingleton.elim _ _; subst hi
      change y ∈ ({!₂[a, 0], !₂[-a, 0]} : Set _) at hy
      rcases hy with rfl | rfl <;> refine norm_eq_of_sq ha_pos.le ?_ <;>
        · rw [sub_zero, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [ha_sq])
  have hq : !₂[0, b] ∈ Y₂.locus := by
    rw [EquidistantSpacing.mem_locus_iff]
    exact ⟨0, by change !₂[0, b] ∈ ({!₂[0, b]} : Set _); simp⟩
  have h2cr := Y₂.eq_glueSite_and_glueRadius_of_mem_affineSpan h₂ (c := !₂[0, b]) (r := 0)
    (mem_affineSpan ℝ hq)
    (fun y hy ↦ by
      rw [EquidistantSpacing.mem_locus_iff] at hy
      obtain ⟨i, hy⟩ := hy; have hi : i = 0 := Subsingleton.elim _ _; subst hi
      change y ∈ ({!₂[0, b]} : Set _) at hy
      rw [Set.mem_singleton_iff] at hy; simp [hy])
  have hlt : Y₁.extent ^ 2 + Y₂.extent ^ 2 < 1 := by
    rw [Y₁.extent_sq_eq_ofReal h₁, Y₂.extent_sq_eq_ofReal h₂, ← h1cr.2, ← h2cr.2,
      ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← ENNReal.ofReal_one,
      ENNReal.ofReal_lt_ofReal_iff zero_lt_one, ha_sq]
    norm_num
  have hno : ¬ (directGlue Y₁ Y₂ hcd).HasGlueSite := by
    intro hZ
    obtain ⟨c, r, hr0, hr1, hdist⟩ := (directGlue Y₁ Y₂ hcd).hasGlueSite_iff.mp hZ
    have h1 : ‖!₂[a, 0] - c‖ ^ 2 = r ^ 2 := by
      rw [hdist !₂[a, 0] (by rw [directGlue_locus]; left; exact hp1)]
    have h2 : ‖!₂[-a, 0] - c‖ ^ 2 = r ^ 2 := by
      rw [hdist !₂[-a, 0] (by rw [directGlue_locus]; left; rw [← hneg]; exact hp2)]
    have h3 : ‖!₂[0, b] - c‖ ^ 2 = r ^ 2 := by
      rw [hdist !₂[0, b] (by rw [directGlue_locus]; right; exact hq)]
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at h1 h2 h3
    simp only [PiLp.sub_apply] at h1 h2 h3
    have hc0 : c 0 = 0 := by
      have h1' : (a - c 0) ^ 2 + (0 - c 1) ^ 2 = r ^ 2 := h1
      have h2' : (-a - c 0) ^ 2 + (0 - c 1) ^ 2 = r ^ 2 := h2
      have : 4 * a * c 0 = 0 := by linarith
      nlinarith
    have h1'' : (a - c 0) ^ 2 + (0 - c 1) ^ 2 = r ^ 2 := h1
    have h3'' : (0 - c 0) ^ 2 + (b - c 1) ^ 2 = r ^ 2 := h3
    rw [hc0] at h1'' h3''
    have hc1 : c 1 = -3 / 2 * b := by
      have hdiff : b ^ 2 - 2 * b * c 1 - a ^ 2 = 0 := by linarith
      rw [ha_sq, hb_sq] at hdiff
      have hcb : 2 * b * c 1 = -3 / 5 := by linarith
      have : 2 * b * (c 1 - (-3 / 2 * b)) = 0 := by
        calc 2 * b * (c 1 - (-3 / 2 * b))
          _ = 2 * b * c 1 + 3 * b ^ 2 := by ring
          _ = -3 / 5 + 3 * (1 / 5) := by rw [hcb, hb_sq]
          _ = 0 := by norm_num
      nlinarith
    rw [hc1] at h3''
    have hr_sq : r ^ 2 = 5 / 4 := by
      calc r ^ 2
        _ = (0 - 0) ^ 2 + (b - (-3 / 2 * b)) ^ 2 := h3''.symm
        _ = (25 / 4) * b ^ 2 := by ring
        _ = 5 / 4 := by rw [hb_sq]; norm_num
    nlinarith [sq_nonneg r]
  refine ⟨Y₁, Y₂, hcd, hlt, hno, ?_⟩
  rw [EquidistantSpacing.extent_eq_top_iff]
  exact hno

/-! ### Section 7: Equilateral Extent & Coordinate Calculations I and II
    (Cor 2.4.10, Props 2.4.11–2.4.12) -/

/-- The canonical equilateral equidistant spacing in `ℝ^n` with `n + 1` singleton classes at the
vertices of `stdEquilateralPoints 1 (n + 1)` (for `n ≥ 1`) or `{0}` in `ℝ^0`. -/
def equilateralSpacing : (n : ℕ) → EquidistantSpacing (n + 1) n
  | 0 =>
    { classes _ := {0}
      isEquidistant := IsEquidistantSpacing.of_eq_one rfl (fun _ ↦ ⟨0, by simp⟩)
        0 0 le_rfl zero_le_one (fun _ y hy ↦ by rw [Set.mem_singleton_iff] at hy; simp [hy]) }
  | m + 1 =>
    { classes i := {stdEquilateralPoints 1 (m + 2) i}
      isEquidistant := by
        refine IsEquidistantSpacing.of_two_le (by omega) (fun _ ↦ ⟨_, Set.mem_singleton _⟩)
          fun i j hij x hx y hy ↦ ?_
        rw [Set.mem_singleton_iff] at hx hy; subst hx hy
        exact norm_sub_stdEquilateralPoints zero_le_one hij }

/-- Corollary 2.4.10:
the equilateral spacing with `n + 1` vertices in `ℝ^n` has glue radius `√(n / (2 * (n + 1)))` and
extent `ENNReal.ofReal √(n / (2 * (n + 1)))`. -/
theorem equilateralSpacing_glueSite_and_extent (n : ℕ) :
    ∃ h : (equilateralSpacing n).HasGlueSite,
      (equilateralSpacing n).glueSite h = 0 ∧
      (equilateralSpacing n).glueRadius h = Real.sqrt ((n : ℝ) / (2 * (n + 1))) ∧
      (equilateralSpacing n).extent = ENNReal.ofReal (Real.sqrt ((n : ℝ) / (2 * (n + 1)))) := by
  rcases n with _ | m
  · have hloc : (equilateralSpacing 0).locus = {0} := by
      ext x; rw [EquidistantSpacing.mem_locus_iff]
      exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨0, hx⟩⟩
    have hgs : (equilateralSpacing 0).HasGlueSite := (equilateralSpacing 0).hasGlueSite_of_one
    have hcr := (equilateralSpacing 0).eq_glueSite_and_glueRadius_of_mem_affineSpan hgs
      (c := 0) (r := 0) (mem_affineSpan ℝ (by rw [hloc]; simp))
      (fun y hy ↦ by rw [hloc, Set.mem_singleton_iff] at hy; simp [hy])
    refine ⟨hgs, hcr.1.symm, ?_, ?_⟩
    · rw [← hcr.2]; simp
    · rw [(equilateralSpacing 0).extent_eq_ofReal hgs, ← hcr.2]; simp
  · have hloc : (equilateralSpacing (m + 1)).locus =
        Set.range (stdEquilateralPoints 1 (m + 2)) := by
      ext x
      simp only [EquidistantSpacing.mem_locus_iff, Set.mem_range, equilateralSpacing,
        Set.mem_singleton_iff, eq_comm]
    have huniv_ne : (Finset.univ : Finset (Fin (m + 2))).Nonempty :=
      ⟨0, Finset.mem_univ _⟩
    have hcw := (Finset.univ : Finset (Fin (m + 2))).sum_centroidWeights_eq_one_of_nonempty
      ℝ huniv_ne
    have hcent : (Finset.univ : Finset (Fin (m + 2))).centroid ℝ
        (stdEquilateralPoints 1 (m + 2)) = 0 := by
      rw [Finset.centroid_def, Finset.affineCombination_eq_linear_combination _ _ _ hcw]
      simp only [Finset.centroidWeights_apply, Finset.card_univ, Fintype.card_fin,
        Nat.cast_add, Nat.cast_ofNat]
      rw [← Finset.smul_sum, sum_stdEquilateralPoints, smul_zero]
    have hmem_rad := norm_sub_centroid_of_pairwise_norm_sub_eq (k := m + 2) (n := m + 1)
      (by omega) zero_le_one
      (fun a b hab ↦ norm_sub_stdEquilateralPoints (l := 1) zero_le_one hab)
    rw [hcent] at hmem_rad
    have hdist : ∀ y ∈ (equilateralSpacing (m + 1)).locus,
        ‖y - 0‖ = Real.sqrt (((m + 1 : ℕ) : ℝ) / (2 * ((m + 1 : ℕ) + 1))) := by
      intro y hy; rw [hloc, Set.mem_range] at hy; obtain ⟨i, rfl⟩ := hy
      have hc := hmem_rad.2 i
      rw [hc]
      push_cast; ring_nf
    have hr_le : Real.sqrt (((m + 1 : ℕ) : ℝ) / (2 * ((m + 1 : ℕ) + 1))) ≤ 1 := by
      rw [Real.sqrt_le_one, div_le_one (by positivity)]; linarith
    have hgs : (equilateralSpacing (m + 1)).HasGlueSite :=
      (equilateralSpacing (m + 1)).hasGlueSite_of_forall_norm_sub_eq
        (Real.sqrt_nonneg _) hr_le hdist
    have h0_mem : (0 : EuclideanSpace ℝ (Fin (m + 1))) ∈
        affineSpan ℝ (equilateralSpacing (m + 1)).locus := by
      rw [hloc]
      exact hmem_rad.1
    have hcr := (equilateralSpacing (m + 1)).eq_glueSite_and_glueRadius_of_mem_affineSpan
      hgs h0_mem hdist
    refine ⟨hgs, hcr.1.symm, hcr.2.symm, ?_⟩
    rw [(equilateralSpacing (m + 1)).extent_eq_ofReal hgs, hcr.2.symm]

/-- Proposition 2.4.11 (`\label{prop:calc-1}`, Calc I):
for two directly glueable spacings `Y₁, Y₂` in `ℝ^n` (`1 ≤ n`) with `c₁ = 0` and
`c₂ = (0, ..., 0, γ)` where `γ = √(1 - e₁^2 - e₂^2) > 0`, the glued circumcenter is
`(0, ..., 0, (1 - 2 e₁^2) / (2 √(1 - e₁^2 - e₂^2)))`. -/
theorem glueSite_directGlue_calc1 {I₁ I₂ n : ℕ} (hn : 1 ≤ n)
    {Y₁ : EquidistantSpacing I₁ n} {Y₂ : EquidistantSpacing I₂ n}
    (hcd : CanDirectGlue Y₁ Y₂) (h₁ : Y₁.HasGlueSite) (h₂ : Y₂.HasGlueSite)
    (hlt : Y₁.extent ^ 2 + Y₂.extent ^ 2 < 1)
    (hc1 : Y₁.glueSite h₁ = 0)
    (hc2 : Y₂.glueSite h₂ = EuclideanSpace.single ⟨n - 1, by omega⟩
      (Real.sqrt (1 - Y₁.glueRadius h₁ ^ 2 - Y₂.glueRadius h₂ ^ 2))) :
    let e₁ := Y₁.glueRadius h₁
    let e₂ := Y₂.glueRadius h₂
    let δ := (e₁ ^ 2 - e₂ ^ 2) / (2 * (1 - e₁ ^ 2 - e₂ ^ 2))
    let cVee := (1 / 2 : ℝ) • (Y₁.glueSite h₁ + Y₂.glueSite h₂) +
      δ • (Y₁.glueSite h₁ - Y₂.glueSite h₂)
    cVee = EuclideanSpace.single ⟨n - 1, by omega⟩
      ((1 - 2 * e₁ ^ 2) / (2 * Real.sqrt (1 - e₁ ^ 2 - e₂ ^ 2))) := by
  intro e₁ e₂ δ cVee
  have _ := hcd
  have hγ_pos : 0 < 1 - e₁ ^ 2 - e₂ ^ 2 := by
    rw [Y₁.extent_sq_eq_ofReal h₁, Y₂.extent_sq_eq_ofReal h₂,
      ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← ENNReal.ofReal_one,
      ENNReal.ofReal_lt_ofReal_iff zero_lt_one] at hlt
    linarith
  have hγne : Real.sqrt (1 - e₁ ^ 2 - e₂ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hγ_pos).ne'
  dsimp only [cVee]
  rw [hc1, hc2, zero_add, zero_sub, smul_neg, ← sub_eq_add_neg, ← sub_smul]
  ext k
  change (1 / 2 - δ) * (EuclideanSpace.single ⟨n - 1, by omega⟩
      (Real.sqrt (1 - e₁ ^ 2 - e₂ ^ 2)) : EuclideanSpace ℝ (Fin n)) k =
    (EuclideanSpace.single ⟨n - 1, by omega⟩
      ((1 - 2 * e₁ ^ 2) / (2 * Real.sqrt (1 - e₁ ^ 2 - e₂ ^ 2))) :
        EuclideanSpace ℝ (Fin n)) k
  by_cases hk : k = ⟨n - 1, by omega⟩
  · subst hk
    simp only [EuclideanSpace.single]
    dsimp only [δ]
    have hsq : Real.sqrt (1 - e₁ ^ 2 - e₂ ^ 2) ^ 2 = 1 - e₁ ^ 2 - e₂ ^ 2 :=
      Real.sq_sqrt hγ_pos.le
    simp only [PiLp.single_apply, ite_true]
    field_simp [hγne, hγ_pos.ne']
    rw [hsq]; ring
  · simp [EuclideanSpace.single, hk]

/-- Proposition 2.4.12 (`\label{prop:calc-2}`, Calc II):
if `c₁` and `c₂` both lie on the last-coordinate axis `ℝ ⋅ e_{n-1}`, their glued circumcenter
`cVee` lies at `0`, and `‖c₁ - c₂‖ = √(1 - e₁^2 - e₂^2) > 0`, then
`c₁ = ∓ ((1 - 2 e₁^2) / (2 √(1 - e₁^2 - e₂^2))) • e_{n-1}` and
`c₂ = ± ((1 - 2 e₂^2) / (2 √(1 - e₁^2 - e₂^2))) • e_{n-1}`. -/
theorem glueSite_directGlue_calc2 {I₁ I₂ n : ℕ} (hn : 1 ≤ n)
    {Y₁ : EquidistantSpacing I₁ n} {Y₂ : EquidistantSpacing I₂ n}
    (hcd : CanDirectGlue Y₁ Y₂) (h₁ : Y₁.HasGlueSite) (h₂ : Y₂.HasGlueSite)
    (hlt : Y₁.extent ^ 2 + Y₂.extent ^ 2 < 1)
    {t₁ t₂ : ℝ}
    (hc1 : Y₁.glueSite h₁ = EuclideanSpace.single ⟨n - 1, by omega⟩ t₁)
    (hc2 : Y₂.glueSite h₂ = EuclideanSpace.single ⟨n - 1, by omega⟩ t₂)
    (hcVee_zero :
      let e₁ := Y₁.glueRadius h₁
      let e₂ := Y₂.glueRadius h₂
      let δ := (e₁ ^ 2 - e₂ ^ 2) / (2 * (1 - e₁ ^ 2 - e₂ ^ 2))
      (1 / 2 : ℝ) • (Y₁.glueSite h₁ + Y₂.glueSite h₂) +
        δ • (Y₁.glueSite h₁ - Y₂.glueSite h₂) = 0) :
    let e₁ := Y₁.glueRadius h₁
    let e₂ := Y₂.glueRadius h₂
    let γ := Real.sqrt (1 - e₁ ^ 2 - e₂ ^ 2)
    (Y₁.glueSite h₁ = EuclideanSpace.single ⟨n - 1, by omega⟩ (-(1 - 2 * e₁ ^ 2) / (2 * γ)) ∧
      Y₂.glueSite h₂ = EuclideanSpace.single ⟨n - 1, by omega⟩ ((1 - 2 * e₂ ^ 2) / (2 * γ))) ∨
    (Y₁.glueSite h₁ = EuclideanSpace.single ⟨n - 1, by omega⟩ ((1 - 2 * e₁ ^ 2) / (2 * γ)) ∧
      Y₂.glueSite h₂ = EuclideanSpace.single ⟨n - 1, by omega⟩ (-(1 - 2 * e₂ ^ 2) / (2 * γ))) := by
  intro e₁ e₂ γ
  obtain ⟨h₁', h₂', hsq, _⟩ := directGlue_glueSite_data hcd
  have hγ_pos : 0 < 1 - e₁ ^ 2 - e₂ ^ 2 := by
    rw [Y₁.extent_sq_eq_ofReal h₁, Y₂.extent_sq_eq_ofReal h₂,
      ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← ENNReal.ofReal_one,
      ENNReal.ofReal_lt_ofReal_iff zero_lt_one] at hlt
    linarith
  have hγsq : γ ^ 2 = 1 - e₁ ^ 2 - e₂ ^ 2 := Real.sq_sqrt hγ_pos.le
  have hγne : γ ≠ 0 := (Real.sqrt_pos.mpr hγ_pos).ne'
  have hdiff_sq : (t₁ - t₂) ^ 2 = γ ^ 2 := by
    have hnorm : ‖Y₁.glueSite h₁ - Y₂.glueSite h₂‖ ^ 2 = γ ^ 2 := by
      change Y₁.glueRadius h₁' ^ 2 + ‖Y₁.glueSite h₁' - Y₂.glueSite h₂'‖ ^ 2 +
          Y₂.glueRadius h₂' ^ 2 = 1 at hsq
      have hr1 : Y₁.glueRadius h₁' = e₁ := rfl
      have hr2 : Y₂.glueRadius h₂' = e₂ := rfl
      have hs1 : Y₁.glueSite h₁' = Y₁.glueSite h₁ := rfl
      have hs2 : Y₂.glueSite h₂' = Y₂.glueSite h₂ := rfl
      rw [hr1, hr2, hs1, hs2] at hsq
      linarith [hγsq]
    have hsub : Y₁.glueSite h₁ - Y₂.glueSite h₂ =
        EuclideanSpace.single ⟨n - 1, by omega⟩ (t₁ - t₂) := by
      rw [hc1, hc2]
      ext k
      change (EuclideanSpace.single ⟨n - 1, by omega⟩ t₁ : EuclideanSpace ℝ (Fin n)) k -
          (EuclideanSpace.single ⟨n - 1, by omega⟩ t₂ : EuclideanSpace ℝ (Fin n)) k =
        (EuclideanSpace.single ⟨n - 1, by omega⟩ (t₁ - t₂) : EuclideanSpace ℝ (Fin n)) k
      by_cases hk : k = ⟨n - 1, by omega⟩
      · subst hk; simp [EuclideanSpace.single]
      · simp [EuclideanSpace.single, hk]
    rw [hsub, norm_single', sq_abs] at hnorm
    exact hnorm
  have hcoord : (1 / 2 : ℝ) * (t₁ + t₂) +
      ((e₁ ^ 2 - e₂ ^ 2) / (2 * (1 - e₁ ^ 2 - e₂ ^ 2))) * (t₁ - t₂) = 0 := by
    have hlast := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨n - 1, by omega⟩) hcVee_zero
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, PiLp.zero_apply,
      hc1, hc2] at hlast
    simpa [EuclideanSpace.single] using hlast
  have hsign : t₁ - t₂ = γ ∨ t₁ - t₂ = -γ := sq_eq_sq_iff_eq_or_eq_neg.mp hdiff_sq
  have hγ2 : 1 - e₁ ^ 2 - e₂ ^ 2 = γ ^ 2 := hγsq.symm
  rw [hγ2] at hcoord
  rcases hsign with hd | hd
  · right
    have ht1 : t₁ = (1 - 2 * e₁ ^ 2) / (2 * γ) := by
      have h1 : t₂ = t₁ - γ := by linarith
      have hd1 : t₁ - (t₁ - γ) = γ := by ring
      rw [h1, hd1] at hcoord
      field_simp [hγne] at hcoord ⊢
      linarith
    have ht2 : t₂ = -(1 - 2 * e₂ ^ 2) / (2 * γ) := by
      have hsub2 : t₂ = t₁ - γ := by linarith
      rw [hsub2, ht1]
      field_simp [hγne]
      nlinarith [hγsq]
    exact ⟨by rw [hc1, ht1], by rw [hc2, ht2]⟩
  · left
    have ht1 : t₁ = -(1 - 2 * e₁ ^ 2) / (2 * γ) := by
      have h1 : t₂ = t₁ + γ := by linarith
      have hd1 : t₁ - (t₁ + γ) = -γ := by ring
      rw [h1, hd1] at hcoord
      field_simp [hγne] at hcoord ⊢
      linarith
    have ht2 : t₂ = (1 - 2 * e₂ ^ 2) / (2 * γ) := by
      have hsub2 : t₂ = t₁ + γ := by linarith
      rw [hsub2, ht1]
      field_simp [hγne]
      nlinarith [hγsq]
    exact ⟨by rw [hc1, ht1], by rw [hc2, ht2]⟩

end Papers.arxiv_2602_18440

end
