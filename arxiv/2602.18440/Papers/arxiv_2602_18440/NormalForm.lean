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
# Outer-Inner Squash-and-Stretch, Equilateral Normal Forms, and Isometry Invariance

This module formalizes glue-site membership in the centers affine hull, outer-inner
squash-and-stretch extensions, equilateral center glue-radius formulas, iterated inner-outer
squash-and-stretch reductions, existence of equilateral normal forms for all maximal equidistant
spacings, and spacing-isometry invariance from Subsection 2.6 of Michael Puthawala,
*Maximal Equidistant Spacings* (`arXiv:2602.18440v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_18440.EquidistantSpacing.glueSite_mem_centersAffineSpan`,
  `Papers.arxiv_2602_18440.EquidistantSpacing.norm_center_sub_glueSite_sq_add_radius_sq`:
  every glue site of an equidistant spacing lies in `Y.centersAffineSpan` and satisfies
  `‖Y.center i - Y.glueSite h‖ ^ 2 + Y.radius i ^ 2 = Y.glueRadius h ^ 2`.
* `Papers.arxiv_2602_18440.exists_outerInnerExtension`: outer-inner squash-and-stretch extension
  adjoining two new classes (`c_out`, `c_in`) with prescribed radii `(r_out, r_in)` and
  `c_in ∈ segment ℝ c_out (affineProj Y.centersAffineSpan c_out)`.
* `Papers.arxiv_2602_18440.EquidistantSpacing.radius_eq_of_three_le_of_pairwise_center_dist`,
  `Papers.arxiv_2602_18440.EquidistantSpacing.glueRadius_sq_of_equilateral_centers`,
  `Papers.arxiv_2602_18440.exists_equilateral_centers_glueRadius_sq_ne_shifted`,
  `Papers.arxiv_2602_18440.exists_two_classes_center_dist_radii_ne`: equilateral center
  glue-radius formula `(2 r^2 + k - 1) / (2 k)` and boundary counterexamples.
* `EquidistantSpacing.IsMaximalNonCoinciding.exists_innerOuterSquashStretch_step`,
  `EquidistantSpacing.IsMaximalNonCoinciding.exists_innerSquashStretchIso_outer_radii_eq`,
  `EquidistantSpacing.IsMaximalNonCoinciding.exists_innerSquashStretchIso_posRadius`:
  single-step and iterated inner-outer squash-and-stretch reductions and inner-radius formula
  `√((I - 2 r^2) / (2 (I - 1)))` on positive-radius non-coinciding maximal spacings.
* `EquidistantSpacing.IsMaximal.exists_areInnerSpacingIsometric_equilateralNormalForm`,
  `EquidistantSpacing.IsMaximal.exists_areSpacingIsometric_equilateralNormalForm`:
  every maximal equidistant spacing is spacing-isometric to a spacing in equilateral normal form.
* `Papers.arxiv_2602_18440.AreSpacingIsometric.normalFormInvariants_eq`,
  `Papers.arxiv_2602_18440.AreSpacingIsometric.equilateralNormalForm_iff`: invariance of
  equilateral normal forms and their combinatorial parameters under spacing isometries.

## Source correspondence

* `\label{prop:outer-inner-squash-stretch}`,
  `\label{eqn:prop:outer-inner-squash-stretch:extent-condition}`:
  `EquidistantSpacing.glueSite_mem_centersAffineSpan`,
  `EquidistantSpacing.norm_center_sub_glueSite_sq_add_radius_sq`, `exists_outerInnerExtension`.
* `\label{cor:calc-3}`: `EquidistantSpacing.radius_eq_of_three_le_of_pairwise_center_dist`,
  `EquidistantSpacing.glueRadius_sq_of_equilateral_centers`,
  `exists_equilateral_centers_glueRadius_sq_ne_shifted`, `exists_two_classes_center_dist_radii_ne`.
* `\label{lem:squash-stretches-of-maximal-positive-radius-equidistant-spacings}`:
  `EquidistantSpacing.IsMaximalNonCoinciding.exists_innerOuterSquashStretch_step`,
  `EquidistantSpacing.IsMaximalNonCoinciding.exists_innerSquashStretchIso_outer_radii_eq`,
  `EquidistantSpacing.IsMaximalNonCoinciding.exists_innerSquashStretchIso_posRadius`,
  `exists_coinciding_posRadius_inner_no_squashStretch_radius`,
  `no_spacing_three_classes_outer_half_inner_shifted`.
* `\label{thm:maximal-equidistant-spacings-have-equilateral-normal-forms}`:
  `EquidistantSpacing.IsMaximalCoinciding.exists_innerSquashStretchIso_radii_eq_of_two`,
  `EquidistantSpacing.IsMaximalCoinciding.exists_innerSquashStretchIso_radius_eq_of_one`,
  `EquidistantSpacing.IsMaximal.exists_areInnerSpacingIsometric_equilateralNormalForm`,
  `EquidistantSpacing.IsMaximal.exists_areSpacingIsometric_equilateralNormalForm`.
* `\label{prop:invariance-of-equilateral-normal-form}`:
  `AreSpacingIsometric.zeroDimCount_eq`,
  `AreSpacingIsometric.normalFormInvariants_eq`,
  `AreSpacingIsometric.equilateralNormalForm_iff`,
  `AreInnerSpacingIsometric.equilateralNormalForm_iff`.

## Formalization Notes

* In Proposition 2.6.1 (`arXiv:2602.18440v1`, `main.tex:1580`), the center assignments are swapped
  relative to the statement and `main.tex:1598, 1607, 1734`: setting
  $c_{\mathrm{in}} = c^* + \beta e_1$ and $c_{\mathrm{out}} = c^* + (\alpha + \beta) e_1$ places
  $c_{\mathrm{in}}$ on the segment $\overline{c_{\mathrm{out}} c^*}$.
* In Corollary 2.6.6 (`arXiv:2602.18440v1`), for $k$ classes whose centers
  have pairwise squared distance $1 - 2 r^2$, constant radius $r_i = r$ follows automatically when
  $k \ge 3$ (`exists_two_classes_center_dist_radii_ne` for $k = 2$), and the squared glue radius of
  $k$ classes is $(2 r^2 + k - 1) / (2 k)$ rather than $(2 r^2 + k) / (2 (k + 1))$
  (`exists_equilateral_centers_glueRadius_sq_ne_shifted`).
* In Lemma 2.6.7 (`arXiv:2602.18440v1`), squash-and-stretch reduction to outer radius
  $r \in (0, \sqrt{2}/2)$ applies to non-coinciding maximal spacings
  $\mathcal{Y} \in \mathrm{MPS}_{\neq}$
  (`exists_coinciding_posRadius_inner_no_squashStretch_radius`), and the resulting inner radius for
  $I$ classes ($I - 1$ outer classes) is $\sqrt{(I - 2 r^2) / (2 (I - 1))}$ rather than
  $\sqrt{(I + 1 - 2 r^2) / (2 I)}$ (`no_spacing_three_classes_outer_half_inner_shifted`).
-/

public section

noncomputable section

open Affine AffineSubspace EuclideanGeometry Finset Function Module Submodule
open scoped Pointwise InnerProductSpace RealInnerProductSpace EuclideanSpace

namespace Papers.arxiv_2602_18440

local notation:max "Euc " n:arg => EuclideanSpace ℝ (Fin n)

private lemma norm_eq_one_of_sq_nf {n : ℕ} {v : Euc n} (h : ‖v‖ ^ 2 = 1) : ‖v‖ = 1 := by
  nlinarith [norm_nonneg v]

private lemma center_and_radius_eq_of_classes_eq_nf {I₁ I₂ n : ℕ}
    {Y₁ : EquidistantSpacing I₁ n} {Y₂ : EquidistantSpacing I₂ n} {i₁ : Fin I₁} {i₂ : Fin I₂}
    (h : Y₁.classes i₁ = Y₂.classes i₂) :
    Y₁.center i₁ = Y₂.center i₂ ∧ Y₁.radius i₁ = Y₂.radius i₂ := by
  have hspan : Y₁.classAffineSpan i₁ = Y₂.classAffineSpan i₂ := by
    simp [EquidistantSpacing.classAffineSpan_def, h]
  exact Y₂.eq_center_and_radius_of_mem_classAffineSpan
    (hspan ▸ Y₁.center_mem_classAffineSpan i₁)
    fun y hy ↦ Y₁.norm_sub_center_eq_radius (h.symm ▸ hy)

private lemma half_mem_Ioo_sqrt_two_div_two_nf :
    (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) (Real.sqrt 2 / 2) := by
  refine ⟨by norm_num, ?_⟩
  rw [← sq_lt_sq₀ (by norm_num) (by positivity), div_pow, div_pow, Real.sq_sqrt zero_le_two]
  norm_num

/-! ### Section 1: Glue-Site Membership in the Centers Affine Span -/

namespace EquidistantSpacing

variable {I n : ℕ}

/-- The affine hull `Y.centersAffineSpan` of all class centers is nonempty as a set. -/
theorem centersAffineSpan_nonempty (Y : EquidistantSpacing I n) :
    (Y.centersAffineSpan : Set (Euc n)).Nonempty :=
  let ⟨i⟩ := Y.nonempty_fin
  ⟨Y.center i, Y.center_mem_centersAffineSpan i⟩

/-- Nonempty coercion instance on `Y.centersAffineSpan` for orthogonal projections. -/
instance instNonemptyCentersAffineSpan (Y : EquidistantSpacing I n) :
    Nonempty Y.centersAffineSpan :=
  Y.centersAffineSpan_nonempty.to_subtype

/-- `Y.centersAffineSpan` is contained in the affine hull `affineSpan ℝ Y.locus`. -/
theorem centersAffineSpan_le_affineSpan_locus (Y : EquidistantSpacing I n) :
    Y.centersAffineSpan ≤ affineSpan ℝ Y.locus := by
  rw [centersAffineSpan_def, affineSpan_le]
  rintro _ ⟨i, rfl⟩
  exact affineSpan_mono ℝ (Y.classes_subset_locus i) (Y.center_mem_classAffineSpan i)

/-- `Y.centersDirection` is contained in `vectorSpan ℝ Y.locus`. -/
theorem centersDirection_le_vectorSpan_locus (Y : EquidistantSpacing I n) :
    Y.centersDirection ≤ vectorSpan ℝ Y.locus := by
  rw [centersDirection_def, ← direction_affineSpan]
  exact AffineSubspace.direction_le Y.centersAffineSpan_le_affineSpan_locus

/-- Tri-part decomposition of `vectorSpan ℝ Y.locus` into `Y.centersDirection` and the supremum of
all class directions `Y.classDirection i`. -/
theorem vectorSpan_locus_eq (Y : EquidistantSpacing I n) :
    vectorSpan ℝ Y.locus = Y.centersDirection ⊔ ⨆ i : Fin I, Y.classDirection i := by
  refine le_antisymm ?_ (sup_le Y.centersDirection_le_vectorSpan_locus (iSup_le fun i ↦ ?_))
  · let i₀ : Fin I := ⟨0, Y.one_le⟩
    let W := Y.centersDirection ⊔ ⨆ i : Fin I, Y.classDirection i
    have hsub : Y.locus ⊆ (AffineSubspace.mk' (Y.center i₀) W : Set (Euc n)) := by
      intro y hy
      obtain ⟨i, hyi⟩ := Y.mem_locus_iff.mp hy
      rw [AffineSubspace.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub,
        show y - Y.center i₀ = (y - Y.center i) + (Y.center i - Y.center i₀) by abel]
      refine W.add_mem ?_ ?_
      · exact le_sup_of_le_right (le_iSup Y.classDirection i) (Y.sub_center_mem_classDirection hyi)
      · exact Submodule.mem_sup_left (AffineSubspace.vsub_mem_direction
          (Y.center_mem_centersAffineSpan i) (Y.center_mem_centersAffineSpan i₀))
    have hle := AffineSubspace.direction_le (affineSpan_le.mpr hsub)
    rwa [direction_affineSpan, AffineSubspace.direction_mk'] at hle
  · rw [classDirection_eq_vectorSpan]
    exact vectorSpan_mono ℝ (Y.classes_subset_locus i)

/-- Pythagorean relation between each class center/radius and the glue site/glue radius:
`‖Y.center i - Y.glueSite h‖ ^ 2 + Y.radius i ^ 2 = Y.glueRadius h ^ 2`. -/
theorem norm_center_sub_glueSite_sq_add_radius_sq (Y : EquidistantSpacing I n)
    (h : Y.HasGlueSite) (i : Fin I) :
    ‖Y.center i - Y.glueSite h‖ ^ 2 + Y.radius i ^ 2 = Y.glueRadius h ^ 2 := by
  have hmem : (Y.glueSite h, Y.glueRadius h) ∈ Y.equidistantPairs i :=
    (Y.mem_equidistantPairs_iff).mpr fun y hy ↦ Y.norm_sub_glueSite_of_mem_classes h hy
  have hsq := (Y.orthogonalProjection_eq_center_of_mem_equidistantPairs hmem).2
  rw [norm_sub_rev]
  linarith

/-- Whenever `Y` has a glue site, `Y.glueSite h` lies in the affine hull `Y.centersAffineSpan` of
the class centers. -/
theorem glueSite_mem_centersAffineSpan (Y : EquidistantSpacing I n) (h : Y.HasGlueSite) :
    Y.glueSite h ∈ Y.centersAffineSpan := by
  let i₀ : Fin I := ⟨0, Y.one_le⟩
  let W : Submodule ℝ (Euc n) := ⨆ i : Fin I, Y.classDirection i
  have hgs_orth : ∀ i : Fin I, Y.glueSite h - Y.center i₀ ∈ (Y.classDirection i)ᗮ := fun i ↦ by
    have hmem : (Y.glueSite h, Y.glueRadius h) ∈ Y.equidistantPairs i :=
      (Y.mem_equidistantPairs_iff).mpr fun y hy ↦ Y.norm_sub_glueSite_of_mem_classes h hy
    have hproj : Y.projClassAffineSpan i (Y.glueSite h) = Y.center i :=
      (Y.orthogonalProjection_eq_center_of_mem_equidistantPairs hmem).1
    have ho₁ : Y.glueSite h - Y.center i ∈ (Y.classDirection i)ᗮ := by
      rw [← hproj]; exact Y.sub_projClassAffineSpan_mem_orthogonal i (Y.glueSite h)
    have ho₂ : Y.center i - Y.center i₀ ∈ (Y.classDirection i)ᗮ :=
      Submodule.isOrtho_iff_le.mp (Y.classDirection_ortho_centersDirection i).symm
        (AffineSubspace.vsub_mem_direction (Y.center_mem_centersAffineSpan i)
          (Y.center_mem_centersAffineSpan i₀))
    rw [show Y.glueSite h - Y.center i₀ =
          (Y.glueSite h - Y.center i) + (Y.center i - Y.center i₀) by abel]
    exact (Y.classDirection i)ᗮ.add_mem ho₁ ho₂
  have hgs_W : Y.glueSite h - Y.center i₀ ∈ Wᗮ := by
    change Y.glueSite h - Y.center i₀ ∈ (⨆ i : Fin I, Y.classDirection i)ᗮ
    rw [← Submodule.iInf_orthogonal, Submodule.mem_iInf]
    exact hgs_orth
  have hc_W : Y.centersDirection ≤ Wᗮ := by
    change Y.centersDirection ≤ (⨆ i : Fin I, Y.classDirection i)ᗮ
    rw [← Submodule.iInf_orthogonal, le_iInf_iff]
    exact fun i ↦ Submodule.isOrtho_iff_le.mp (Y.classDirection_ortho_centersDirection i).symm
  have hdiff_locus : Y.glueSite h - Y.center i₀ ∈ vectorSpan ℝ Y.locus := by
    rw [← direction_affineSpan]
    exact AffineSubspace.vsub_mem_direction (Y.glueSite_mem_affineSpan_locus h)
      (Y.centersAffineSpan_le_affineSpan_locus (Y.center_mem_centersAffineSpan i₀))
  rw [Y.vectorSpan_locus_eq] at hdiff_locus
  obtain ⟨u, hu, w, hw, huw⟩ := Submodule.mem_sup.mp hdiff_locus
  have hw_orth : w ∈ Wᗮ := by
    have heq : w = (Y.glueSite h - Y.center i₀) - u := by rw [← huw]; abel
    rw [heq]
    exact Wᗮ.sub_mem hgs_W (hc_W hu)
  have hw0 : w = 0 := by
    have hm : w ∈ W ⊓ Wᗮ := ⟨hw, hw_orth⟩
    rwa [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hm
  have hgs_eq : Y.glueSite h = u +ᵥ Y.center i₀ := by
    rw [vadd_eq_add]
    have : Y.glueSite h - Y.center i₀ = u := by rw [← huw, hw0, add_zero]
    rw [← this]; abel
  rw [hgs_eq]
  exact AffineSubspace.vadd_mem_of_mem_direction hu (Y.center_mem_centersAffineSpan i₀)

end EquidistantSpacing

/-! ### Section 2: Outer-Inner Squash-and-Stretch Extension -/

/-- Outer-inner squash-and-stretch extension: given `Y : EquidistantSpacing I₀ n` with glue site
`h : Y.HasGlueSite`, a subspace `V` orthogonal to `vectorSpan ℝ Y.locus`, and radii
`r_out ∈ [0, √2 / 2)` and `r_in ∈ [√2 / 2, √(1 - r_out ^ 2))` satisfying the extent equation
`Y.glueRadius h ^ 2 = 1 - r_in ^ 2 - (2 * r_in ^ 2 - 1) ^ 2 / (4 * (1 - r_in ^ 2 - r_out ^ 2))`
together with `2 ≤ finrank V` (and `3 ≤ finrank V` when `0 < r_out`), there exist centers
`c_out, c_in ∈ ℝ^n` and an extended spacing `Y' : EquidistantSpacing (I₀ + 2) n` preserving all
classes of `Y`, realizing centers `(c_out, c_in)` and radii `(r_out, r_in)` on the two adjoined
classes, and placing `c_in` on the segment between `c_out` and
`affineProj Y.centersAffineSpan c_out = Y.glueSite h`. -/
theorem exists_outerInnerExtension {I₀ n : ℕ} (Y : EquidistantSpacing I₀ n) (h : Y.HasGlueSite)
    (V : Submodule ℝ (Euc n)) (hV : V ⟂ vectorSpan ℝ Y.locus)
    {r_out r_in : ℝ} (hr_out0 : 0 ≤ r_out) (hr_out : r_out < Real.sqrt 2 / 2)
    (hr_in0 : Real.sqrt 2 / 2 ≤ r_in) (hr_in : r_in < Real.sqrt (1 - r_out ^ 2))
    (hext : Y.glueRadius h ^ 2 =
      1 - r_in ^ 2 - (2 * r_in ^ 2 - 1) ^ 2 / (4 * (1 - r_in ^ 2 - r_out ^ 2)))
    (hdim2 : 2 ≤ Module.finrank ℝ V) (hdim3 : 0 < r_out → 3 ≤ Module.finrank ℝ V) :
    ∃ (c_out c_in : Euc n) (Y' : EquidistantSpacing (I₀ + 2) n),
      Y'.center (Fin.natAdd I₀ (0 : Fin 2)) = c_out ∧
      Y'.center (Fin.natAdd I₀ (1 : Fin 2)) = c_in ∧
      Y'.radius (Fin.natAdd I₀ (0 : Fin 2)) = r_out ∧
      Y'.radius (Fin.natAdd I₀ (1 : Fin 2)) = r_in ∧
      (∀ i : Fin I₀, Y'.classes (Fin.castAdd 2 i) = Y.classes i) ∧
      affineProj Y.centersAffineSpan c_out = Y.glueSite h ∧
      c_in ∈ segment ℝ c_out (affineProj Y.centersAffineSpan c_out) := by
  have hr_out_sq : r_out ^ 2 < 1 / 2 := by
    have hsq := sq_lt_sq₀ hr_out0 (by positivity) |>.mpr hr_out
    rw [div_pow, Real.sq_sqrt zero_le_two] at hsq; linarith
  have hr_in_pos : 0 < r_in := lt_of_lt_of_le (by positivity) hr_in0
  have hr_in_ge : 1 / 2 ≤ r_in ^ 2 := by
    have hsq := sq_le_sq₀ (by positivity) hr_in_pos.le |>.mpr hr_in0
    rw [div_pow, Real.sq_sqrt zero_le_two] at hsq; linarith
  have hr_in_lt : r_in ^ 2 < 1 - r_out ^ 2 := by
    have hsq := sq_lt_sq₀ hr_in_pos.le (Real.sqrt_nonneg _) |>.mpr hr_in
    rwa [Real.sq_sqrt (by linarith)] at hsq
  have hdiff_pos : 0 < 1 - r_in ^ 2 - r_out ^ 2 := by linarith
  let α : ℝ := Real.sqrt (1 - r_in ^ 2 - r_out ^ 2)
  have hα_pos : 0 < α := Real.sqrt_pos.mpr hdiff_pos
  have hα_sq : α ^ 2 = 1 - r_in ^ 2 - r_out ^ 2 := Real.sq_sqrt hdiff_pos.le
  let β : ℝ := (2 * r_in ^ 2 - 1) / (2 * α)
  have hβ_nonneg : 0 ≤ β := div_nonneg (by linarith) (by positivity)
  have hβ_sq : β ^ 2 = (2 * r_in ^ 2 - 1) ^ 2 / (4 * (1 - r_in ^ 2 - r_out ^ 2)) := by
    dsimp only [β]; rw [div_pow, mul_pow, hα_sq]; ring
  have hid_in : r_in ^ 2 + β ^ 2 + Y.glueRadius h ^ 2 = 1 := by rw [hext, hβ_sq]; ring
  have hid_out : r_out ^ 2 + (α + β) ^ 2 = r_in ^ 2 + β ^ 2 := by
    have h2αβ : 2 * α * β = 2 * r_in ^ 2 - 1 := by
      dsimp only [β]; have h2ne : 2 * α ≠ 0 := by positivity
      field_simp [h2ne]
    calc r_out ^ 2 + (α + β) ^ 2
        = (r_out ^ 2 + α ^ 2) + 2 * α * β + β ^ 2 := by ring
      _ = (1 - r_in ^ 2) + (2 * r_in ^ 2 - 1) + β ^ 2 := by
            rw [h2αβ, show r_out ^ 2 + α ^ 2 = 1 - r_in ^ 2 by linarith [hα_sq]]
      _ = r_in ^ 2 + β ^ 2 := by ring
  let bV := stdOrthonormalBasis ℝ V
  let e₁ : Euc n := (bV ⟨0, by omega⟩ : Euc n)
  let e₂ : Euc n := (bV ⟨1, by omega⟩ : Euc n)
  have he₁_mem : e₁ ∈ V := (bV ⟨0, by omega⟩).2
  have he₂_mem : e₂ ∈ V := (bV ⟨1, by omega⟩).2
  have he₁_norm : ‖e₁‖ = 1 := (Submodule.norm_coe _).trans (bV.orthonormal.1 _)
  have he₂_norm : ‖e₂‖ = 1 := (Submodule.norm_coe _).trans (bV.orthonormal.1 _)
  have he₂_ne : e₂ ≠ 0 := fun h0 ↦ by simp [h0] at he₂_norm
  have he₁₂ : ⟪e₁, e₂⟫_ℝ = 0 := bV.orthonormal.2 (by simp [Fin.ext_iff])
  let cStar := Y.glueSite h
  let c_in : Euc n := cStar + β • e₁
  let c_out : Euc n := cStar + (α + β) • e₁
  let W_out : Submodule ℝ (Euc n) :=
    if hpos : 0 < r_out then Submodule.span ℝ {(bV ⟨2, hdim3 hpos⟩ : Euc n)} else ⊥
  let W_in : Submodule ℝ (Euc n) := Submodule.span ℝ {e₂}
  have hW_out_le_V : W_out ≤ V := by
    dsimp only [W_out]; split_ifs with hpos
    · rw [Submodule.span_singleton_le_iff_mem]; exact (bV ⟨2, hdim3 hpos⟩).2
    · exact bot_le
  have hW_out_e₁ : ∀ w ∈ W_out, ⟪w, e₁⟫_ℝ = 0 := by
    intro w hw; dsimp only [W_out] at hw; split_ifs at hw with hpos
    · rcases Submodule.mem_span_singleton.mp hw with ⟨t, rfl⟩
      have ho : ⟪(bV ⟨2, hdim3 hpos⟩ : Euc n), e₁⟫_ℝ = 0 :=
        bV.orthonormal.2 (by simp [Fin.ext_iff])
      rw [inner_smul_left, RCLike.conj_to_real, ho, mul_zero]
    · rw [(Submodule.mem_bot ℝ).mp hw, inner_zero_left]
  have hW_out_in : W_out ⟂ W_in := by
    dsimp only [W_out, W_in]; split_ifs with hpos
    · rw [Submodule.isOrtho_span]; rintro _ ⟨rfl⟩ _ ⟨rfl⟩
      exact bV.orthonormal.2 (by simp [Fin.ext_iff])
    · exact Submodule.isOrtho_bot_left
  let r₂ : Fin 2 → ℝ := ![r_out, r_in]
  let c₂ : Fin 2 → Euc n := ![c_out, c_in]
  let V₂ : Fin 2 → Submodule ℝ (Euc n) := ![W_out, W_in]
  have hr₂ : ∀ j, r₂ j ∈ Set.Icc 0 1 := fun j ↦ by
    fin_cases j <;> simp only [r₂, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Set.mem_Icc]
    · exact ⟨hr_out0, by nlinarith [norm_nonneg r_out]⟩
    · exact ⟨hr_in_pos.le, by nlinarith [sq_nonneg r_out]⟩
  have hc₂ : ∀ i j, i ≠ j → ‖c₂ i - c₂ j‖ ^ 2 = 1 - r₂ i ^ 2 - r₂ j ^ 2 := fun i j hij ↦ by
    have hdiff_c : c_out - c_in = α • e₁ := by dsimp only [c_out, c_in]; module
    have hnorm_c : ‖c_out - c_in‖ ^ 2 = 1 - r_in ^ 2 - r_out ^ 2 := by
      rw [hdiff_c, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, he₁_norm, hα_sq]; ring
    fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
    · simp only [c₂, r₂, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith
    · simp only [c₂, r₂, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [norm_sub_rev]; linarith
  have hdim₂ : ∀ j, 0 < r₂ j ↔ 0 < Module.finrank ℝ (V₂ j) := fun j ↦ by
    fin_cases j
    · change 0 < r_out ↔ 0 < Module.finrank ℝ W_out
      rw [Nat.pos_iff_ne_zero, ne_eq, Submodule.finrank_eq_zero]
      dsimp only [W_out]
      split_ifs with hpos
      · have he₃_norm : ‖(bV ⟨2, hdim3 hpos⟩ : Euc n)‖ = 1 :=
          (Submodule.norm_coe _).trans (bV.orthonormal.1 _)
        have he₃_ne : (bV ⟨2, hdim3 hpos⟩ : Euc n) ≠ 0 := fun h0 ↦ by simp [h0] at he₃_norm
        simp [he₃_ne, hpos]
      · simp [hpos]
    · change 0 < r_in ↔ 0 < Module.finrank ℝ W_in
      dsimp only [W_in]
      rw [finrank_span_singleton he₂_ne]; simp [hr_in_pos]
  have hV₂_ortho : Pairwise (fun i j ↦ V₂ i ⟂ V₂ j) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
    · exact hW_out_in
    · exact hW_out_in.symm
  have hV₂_cen : ∀ j, V₂ j ⟂ vectorSpan ℝ (Set.range c₂) := fun j ↦ by
    rw [isOrtho_vectorSpan_range_iff_forall_inner_eq_zero]
    intro a b w hw
    have hsub_e₁ : ∃ t : ℝ, c₂ a - c₂ b = t • e₁ := by
      fin_cases a <;> fin_cases b
      · exact ⟨0, by simp⟩
      · exact ⟨α, by simp only [c₂, c_out, c_in, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
          Matrix.cons_val_one]; module⟩
      · exact ⟨-α, by simp only [c₂, c_out, c_in, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
          Matrix.cons_val_one]; module⟩
      · exact ⟨0, by simp⟩
    obtain ⟨t, ht⟩ := hsub_e₁
    rw [ht, inner_smul_right]
    fin_cases j
    · rw [hW_out_e₁ w hw, mul_zero]
    · rcases Submodule.mem_span_singleton.mp hw with ⟨s, rfl⟩
      rw [inner_smul_left, RCLike.conj_to_real, real_inner_comm, he₁₂, mul_zero, mul_zero]
  let Y₂ := constructSpacing (by decide) r₂ hr₂ c₂ V₂ hc₂ hdim₂ hV₂_ortho hV₂_cen
  have hcd : CanDirectGlue Y Y₂ := by
    intro x hx y hy
    apply norm_eq_one_of_sq_nf
    have hx_vec : x - cStar ∈ vectorSpan ℝ Y.locus := Y.sub_glueSite_mem_vectorSpan_locus h hx
    have hx_norm : ‖x - cStar‖ = Y.glueRadius h := Y.norm_sub_glueSite_eq_glueRadius h hx
    obtain ⟨j, hyj⟩ := Y₂.mem_locus_iff.mp hy
    rw [constructSpacing_classes] at hyj
    obtain ⟨hys, hyA⟩ := hyj
    rw [Metric.mem_sphere, dist_eq_norm] at hys
    rw [AffineSubspace.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub] at hyA
    fin_cases j
    · simp only [c₂, r₂, V₂, Fin.zero_eta, Matrix.cons_val_zero] at hys hyA
      have hwV : y - c_out ∈ V := hW_out_le_V hyA
      have hv_in_V : (α + β) • e₁ + (y - c_out) ∈ V := V.add_mem (V.smul_mem _ he₁_mem) hwV
      have ho1 : ⟪x - cStar, (α + β) • e₁ + (y - c_out)⟫_ℝ = 0 :=
        hV.symm.inner_eq hx_vec hv_in_V
      have ho2 : ⟪(α + β) • e₁, y - c_out⟫_ℝ = 0 := by
        rw [inner_smul_left, RCLike.conj_to_real, real_inner_comm, hW_out_e₁ _ hyA, mul_zero]
      rw [show x - y = (x - cStar) - ((α + β) • e₁ + (y - c_out)) by
            dsimp only [c_out]; abel,
        norm_sub_sq_real, ho1, norm_add_sq_real, ho2, hx_norm, hys,
        norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, he₁_norm]
      linarith [hid_in, hid_out]
    · simp only [c₂, r₂, V₂, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero] at hys hyA
      rcases Submodule.mem_span_singleton.mp hyA with ⟨s, hs⟩
      have hwV : y - c_in ∈ V := by rw [← hs]; exact V.smul_mem s he₂_mem
      have hv_in_V : β • e₁ + (y - c_in) ∈ V := V.add_mem (V.smul_mem _ he₁_mem) hwV
      have ho1 : ⟪x - cStar, β • e₁ + (y - c_in)⟫_ℝ = 0 :=
        hV.symm.inner_eq hx_vec hv_in_V
      have ho2 : ⟪β • e₁, y - c_in⟫_ℝ = 0 := by
        rw [← hs, inner_smul_left, inner_smul_right, RCLike.conj_to_real, he₁₂, mul_zero, mul_zero]
      rw [show x - y = (x - cStar) - (β • e₁ + (y - c_in)) by
            dsimp only [c_in]; abel,
        norm_sub_sq_real, ho1, norm_add_sq_real, ho2, hx_norm, hys,
        norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, he₁_norm]
      linarith [hid_in]
  let Y' := directGlue Y Y₂ hcd
  have hcr0 := center_and_radius_eq_of_classes_eq_nf (directGlue_classes_natAdd Y Y₂ hcd 0)
  have hcr1 := center_and_radius_eq_of_classes_eq_nf (directGlue_classes_natAdd Y Y₂ hcd 1)
  have hproj : affineProj Y.centersAffineSpan c_out = cStar := by
    rw [affineProj_eq_iff]
    refine ⟨Y.glueSite_mem_centersAffineSpan h, ?_⟩
    rw [show c_out - cStar = (α + β) • e₁ by dsimp only [c_out]; abel]
    exact Submodule.orthogonal_le Y.centersDirection_le_vectorSpan_locus
      (Submodule.isOrtho_iff_le.mp hV (V.smul_mem (α + β) he₁_mem))
  have hseg : c_in ∈ segment ℝ c_out cStar := by
    have hαβ_pos : 0 < α + β := by linarith
    refine ⟨β / (α + β), α / (α + β), div_nonneg hβ_nonneg hαβ_pos.le,
      div_nonneg hα_pos.le hαβ_pos.le, ?_, ?_⟩
    · field_simp [hαβ_pos.ne']; ring
    · dsimp only [c_out, c_in]
      rw [smul_add, smul_smul, div_mul_cancel₀ _ hαβ_pos.ne']
      have hcomb : (β / (α + β)) • cStar + β • e₁ + (α / (α + β)) • cStar =
          (β / (α + β) + α / (α + β)) • cStar + β • e₁ := by module
      have h1 : β / (α + β) + α / (α + β) = 1 := by field_simp [hαβ_pos.ne']; ring
      rw [hcomb, h1, one_smul]
  refine ⟨c_out, c_in, Y', ?_, ?_, ?_, ?_, fun i ↦ directGlue_classes_castAdd Y Y₂ hcd i,
    hproj, hproj ▸ hseg⟩
  · rw [hcr0.1]; exact constructSpacing_center _ _ _ _ _ _ _ _ _ 0
  · rw [hcr1.1]; exact constructSpacing_center _ _ _ _ _ _ _ _ _ 1
  · rw [hcr0.2]; exact constructSpacing_radius _ _ _ _ _ _ _ _ _ 0
  · rw [hcr1.2]; exact constructSpacing_radius _ _ _ _ _ _ _ _ _ 1

/-! ### Section 3: Equilateral Center Glue Radius (Calc III) and Sharpness Witnesses -/

namespace EquidistantSpacing

variable {k n : ℕ}

/-- When `3 ≤ k`, `0 ≤ r`, and every pair of distinct centers of `Y : EquidistantSpacing k n` has
squared distance `1 - 2 * r ^ 2`, every class of `Y` automatically has radius `r`. -/
theorem radius_eq_of_three_le_of_pairwise_center_dist (Y : EquidistantSpacing k n) (hk : 3 ≤ k)
    {r : ℝ} (hr0 : 0 ≤ r)
    (hdist : ∀ i j : Fin k, i ≠ j → ‖Y.center i - Y.center j‖ ^ 2 = 1 - 2 * r ^ 2)
    (i : Fin k) : Y.radius i = r := by
  let j : Fin k := if i = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hij : i ≠ j := by
    dsimp only [j]; split_ifs with hi0 <;> [(rw [hi0]; simp [Fin.ext_iff]); exact hi0]
  obtain ⟨m, hmi, hmj⟩ := Fin.exists_ne_and_ne_of_two_lt i j hk
  have e1 : 1 - Y.radius i ^ 2 - Y.radius j ^ 2 = 1 - 2 * r ^ 2 :=
    (Y.norm_center_sub_center_sq hij).symm.trans (hdist i j hij)
  have e2 : 1 - Y.radius i ^ 2 - Y.radius m ^ 2 = 1 - 2 * r ^ 2 :=
    (Y.norm_center_sub_center_sq hmi.symm).symm.trans (hdist i m hmi.symm)
  have e3 : 1 - Y.radius j ^ 2 - Y.radius m ^ 2 = 1 - 2 * r ^ 2 :=
    (Y.norm_center_sub_center_sq hmj.symm).symm.trans (hdist j m hmj.symm)
  have hsq : Y.radius i ^ 2 = r ^ 2 := by linarith
  exact (sq_eq_sq₀ (Y.radius_nonneg i) hr0).mp hsq

/-- For any `Y : EquidistantSpacing k n` whose classes share a common radius `r`, `Y` possesses a
glue site at the centroid of its centers with squared glue radius
`(2 * r ^ 2 + (k : ℝ) - 1) / (2 * (k : ℝ))`. -/
theorem glueRadius_sq_of_equilateral_centers (Y : EquidistantSpacing k n) {r : ℝ}
    (hrad : ∀ i : Fin k, Y.radius i = r) :
    ∃ h : Y.HasGlueSite, Y.glueRadius h ^ 2 = (2 * r ^ 2 + (k : ℝ) - 1) / (2 * (k : ℝ)) := by
  have hk1 : 1 ≤ k := Y.one_le
  have hr_mem : r ∈ Set.Icc 0 1 := hrad ⟨0, hk1⟩ ▸ Y.radius_mem_Icc ⟨0, hk1⟩
  rcases eq_or_lt_of_le hk1 with hkeq | hk2
  · subst hkeq
    refine ⟨Y.hasGlueSite_of_one, ?_⟩
    rw [Y.glueRadius_of_one, hrad 0]
    norm_num
  · have h2r : 0 ≤ 1 - 2 * r ^ 2 := by
      have e := Y.norm_center_sub_center_sq (show (⟨0, by omega⟩ : Fin k) ≠ ⟨1, by omega⟩ by
        simp [Fin.ext_iff])
      rw [hrad, hrad] at e
      nlinarith [sq_nonneg ‖Y.center ⟨0, by omega⟩ - Y.center ⟨1, by omega⟩‖]
    let l : ℝ := Real.sqrt (1 - 2 * r ^ 2)
    have hl_nonneg : 0 ≤ l := Real.sqrt_nonneg _
    have hl_sq : l ^ 2 = 1 - 2 * r ^ 2 := Real.sq_sqrt h2r
    have hv : ∀ i j : Fin k, i ≠ j → ‖Y.center i - Y.center j‖ = l := fun i j hij ↦ by
      rw [← sq_eq_sq₀ (norm_nonneg _) hl_nonneg, Y.norm_center_sub_center_sq hij, hrad i, hrad j,
        hl_sq]
      ring
    let cStar : Euc n := (Finset.univ : Finset (Fin k)).centroid ℝ Y.center
    obtain ⟨hc_mem, _⟩ := norm_sub_centroid_of_pairwise_norm_sub_eq hk1 hl_nonneg hv
    have hc_locus : cStar ∈ affineSpan ℝ Y.locus :=
      Y.centersAffineSpan_le_affineSpan_locus hc_mem
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
    have hval_nonneg : 0 ≤ (2 * r ^ 2 + (k : ℝ) - 1) / (2 * (k : ℝ)) := by
      apply div_nonneg _ (by positivity)
      have hk_ge : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk1
      nlinarith
    have hval_le_one : (2 * r ^ 2 + (k : ℝ) - 1) / (2 * (k : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    let R : ℝ := Real.sqrt ((2 * r ^ 2 + (k : ℝ) - 1) / (2 * (k : ℝ)))
    have hdist_locus : ∀ y ∈ Y.locus, ‖y - cStar‖ = R := by
      intro y hy
      obtain ⟨i, hyi⟩ := Y.mem_locus_iff.mp hy
      rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt hval_nonneg]
      have ho : ⟪y - Y.center i, Y.center i - cStar⟫_ℝ = 0 :=
        (Y.classDirection_ortho_centersDirection i).inner_eq (Y.sub_center_mem_classDirection hyi)
          (AffineSubspace.vsub_mem_direction (Y.center_mem_centersAffineSpan i) hc_mem)
      have hcent_sq := norm_sub_centroid_sq_of_pairwise_norm_sub_eq hk1 hv i
      change ‖Y.center i - cStar‖ ^ 2 = l ^ 2 * ((k - 1 : ℕ) : ℝ) / (2 * (k : ℝ)) at hcent_sq
      rw [Nat.cast_pred hk1, hl_sq] at hcent_sq
      rw [show y - cStar = (y - Y.center i) + (Y.center i - cStar) by abel,
        norm_add_sq_real, ho, Y.norm_sub_center_eq_radius hyi, hrad i, hcent_sq]
      field_simp [hk_pos.ne']
      ring
    have hgs : Y.HasGlueSite :=
      Y.hasGlueSite_of_forall_norm_sub_eq (Real.sqrt_nonneg _)
        (Real.sqrt_le_one.mpr hval_le_one) hdist_locus
    have heq := Y.eq_glueSite_and_glueRadius_of_mem_affineSpan hgs hc_locus hdist_locus
    exact ⟨hgs, by rw [← heq.2, Real.sq_sqrt hval_nonneg]⟩

end EquidistantSpacing

/-- Concrete `2`-class singleton spacing in `ℝ^1` (`c_0 = 0`, `c_1 = 1`, `k = 2`, `r = 0`) whose
squared glue radius is `1 / 4 = (2 * 0 ^ 2 + 2 - 1) / (2 * 2)` rather than the shifted value
`(2 * 0 ^ 2 + 2) / (2 * (2 + 1)) = 1 / 3`. -/
theorem exists_equilateral_centers_glueRadius_sq_ne_shifted :
    ∃ Y : EquidistantSpacing 2 1,
      Y.center 0 = 0 ∧ Y.center 1 = !₂[(1 : ℝ)] ∧
      (∀ i : Fin 2, Y.radius i = 0) ∧
      (∀ i j : Fin 2, i ≠ j → ‖Y.center i - Y.center j‖ ^ 2 = 1 - 2 * (0 : ℝ) ^ 2) ∧
      ∃ h : Y.HasGlueSite,
        Y.glueRadius h ^ 2 = 1 / 4 ∧
        Y.glueRadius h ^ 2 ≠ (2 * (0 : ℝ) ^ 2 + 2) / (2 * (2 + 1)) := by
  let c : Fin 2 → Euc 1 := ![0, !₂[(1 : ℝ)]]
  let r : Fin 2 → ℝ := fun _ ↦ 0
  let V : Fin 2 → Submodule ℝ (Euc 1) := fun _ ↦ ⊥
  have hc : ∀ i j : Fin 2, i ≠ j → ‖c i - c j‖ ^ 2 = 1 - r i ^ 2 - r j ^ 2 := fun i j hij ↦ by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
    fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
    all_goals simp [c, r]
  let Y := constructSpacing (by decide) r (fun _ ↦ ⟨le_rfl, zero_le_one⟩) c V hc
    (fun _ ↦ by simp [r, V]) (fun _ _ _ ↦ Submodule.isOrtho_bot_left)
    (fun _ ↦ Submodule.isOrtho_bot_left)
  have hYc0 : Y.center 0 = 0 := constructSpacing_center _ _ _ _ _ _ _ _ _ 0
  have hYc1 : Y.center 1 = !₂[(1 : ℝ)] := constructSpacing_center _ _ _ _ _ _ _ _ _ 1
  have hYr : ∀ i : Fin 2, Y.radius i = 0 := constructSpacing_radius _ _ _ _ _ _ _ _ _
  obtain ⟨hgs, hsq⟩ := Y.glueRadius_sq_of_equilateral_centers hYr
  have hsq_val : Y.glueRadius hgs ^ 2 = 1 / 4 := by rw [hsq]; norm_num
  refine ⟨Y, hYc0, hYc1, hYr, ?_, hgs, hsq_val, by rw [hsq_val]; norm_num⟩
  intro i j hij
  rw [Y.norm_center_sub_center_sq hij, hYr i, hYr j]; ring

/-- Two-class witness in `ℝ^3` (`r_0 = 3 / 10`, `r_1 = 4 / 10`, `r = √2 / 4 ∈ (0, √2 / 2)`) whose
distinct centers satisfy `‖Y.center i - Y.center j‖ ^ 2 = 1 - 2 * r ^ 2` for `i ≠ j` while its two
class radii are distinct (`Y.radius 0 ≠ Y.radius 1`), showing `3 ≤ k` is required in
`EquidistantSpacing.radius_eq_of_three_le_of_pairwise_center_dist`. -/
theorem exists_two_classes_center_dist_radii_ne :
    ∃ (Y : EquidistantSpacing 2 3) (r : ℝ),
      r ∈ Set.Ioo (0 : ℝ) (Real.sqrt 2 / 2) ∧
      (∀ i j : Fin 2, i ≠ j → ‖Y.center i - Y.center j‖ ^ 2 = 1 - 2 * r ^ 2) ∧
      Y.radius 0 ≠ Y.radius 1 := by
  let r : ℝ := Real.sqrt 2 / 4
  have hr_mem : r ∈ Set.Ioo (0 : ℝ) (Real.sqrt 2 / 2) := by
    refine ⟨by positivity, ?_⟩
    have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
    dsimp only [r]; linarith
  have h2r_sq : 2 * r ^ 2 = 1 / 4 := by
    dsimp only [r]; rw [div_pow, Real.sq_sqrt zero_le_two]; norm_num
  let rad : Fin 2 → ℝ := ![3 / 10, 4 / 10]
  let cen : Fin 2 → Euc 3 := ![0, !₂[Real.sqrt 3 / 2, 0, 0]]
  let u₀ : Euc 3 := !₂[(0 : ℝ), 1, 0]
  let u₁ : Euc 3 := !₂[(0 : ℝ), 0, 1]
  have hu₀_ne : u₀ ≠ 0 := fun h ↦ one_ne_zero (congrArg (fun v : Euc 3 ↦ v 1) h)
  have hu₁_ne : u₁ ≠ 0 := fun h ↦ one_ne_zero (congrArg (fun v : Euc 3 ↦ v 2) h)
  let V : Fin 2 → Submodule ℝ (Euc 3) := ![Submodule.span ℝ {u₀}, Submodule.span ℝ {u₁}]
  have hrad_mem : ∀ i, rad i ∈ Set.Icc 0 1 := fun i ↦ by fin_cases i <;> simp [rad] <;> norm_num
  have hcen_dist : ∀ i j : Fin 2, i ≠ j → ‖cen i - cen j‖ ^ 2 = 1 - rad i ^ 2 - rad j ^ 2 := by
    intro i j hij
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
    all_goals simp [cen, rad, div_pow, hsq3]; norm_num
  have hdim : ∀ i, 0 < rad i ↔ 0 < Module.finrank ℝ (V i) := fun i ↦ by
    fin_cases i
    · change (0 : ℝ) < 3 / 10 ↔ 0 < Module.finrank ℝ (Submodule.span ℝ {u₀})
      rw [finrank_span_singleton hu₀_ne]; norm_num
    · change (0 : ℝ) < 4 / 10 ↔ 0 < Module.finrank ℝ (Submodule.span ℝ {u₁})
      rw [finrank_span_singleton hu₁_ne]; norm_num
  have hVo : Pairwise (fun i j ↦ V i ⟂ V j) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
    all_goals
      simp only [V, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [Submodule.isOrtho_span]; rintro _ ⟨rfl⟩ _ ⟨rfl⟩
      simp [u₀, u₁, PiLp.inner_apply, Fin.sum_univ_three]
  have hVc : ∀ i, V i ⟂ vectorSpan ℝ (Set.range cen) := fun i ↦ by
    rw [isOrtho_vectorSpan_range_iff_forall_inner_eq_zero]
    intro a b v hv
    fin_cases i
    · rcases Submodule.mem_span_singleton.mp hv with ⟨t, rfl⟩
      fin_cases a <;> fin_cases b <;> simp [cen, u₀, PiLp.inner_apply, Fin.sum_univ_three]
    · rcases Submodule.mem_span_singleton.mp hv with ⟨t, rfl⟩
      fin_cases a <;> fin_cases b <;> simp [cen, u₁, PiLp.inner_apply, Fin.sum_univ_three]
  let Y := constructSpacing (by decide) rad hrad_mem cen V hcen_dist hdim hVo hVc
  have hYr0 : Y.radius 0 = 3 / 10 := constructSpacing_radius _ _ _ _ _ _ _ _ _ 0
  have hYr1 : Y.radius 1 = 4 / 10 := constructSpacing_radius _ _ _ _ _ _ _ _ _ 1
  refine ⟨Y, r, hr_mem, ?_, by rw [hYr0, hYr1]; norm_num⟩
  intro i j hij
  rw [Y.norm_center_sub_center_sq hij, h2r_sq]
  fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
  all_goals simp only [Fin.zero_eta, Fin.mk_one, hYr0, hYr1]; norm_num

/-! ### Section 4: Single-Step and Iterated Inner-Outer Squash-and-Stretch -/

private lemma pairwise_classDirection_ortho_nf {I n : ℕ} (Y : EquidistantSpacing I n) :
    Pairwise (fun i j ↦ Y.classDirection i ⟂ Y.classDirection j) :=
  fun _ _ hab ↦ Y.classDirection_ortho hab

private lemma isSquashStretchIsoBy_mkSquashStretchMap_constructSpacing {I n : ℕ}
    {Y : EquidistantSpacing I n} (hY : Y.IsMaximal)
    (r' : Fin I → ℝ) (hr' : ∀ i, r' i ∈ Set.Icc 0 1)
    (c' : Fin I → Euc n)
    (hc' : ∀ i j, i ≠ j → ‖c' i - c' j‖ ^ 2 = 1 - r' i ^ 2 - r' j ^ 2)
    (hdim' : ∀ i, 0 < r' i ↔ 0 < Module.finrank ℝ (Y.classDirection i))
    (hVcenters : ∀ i, Y.classDirection i ⟂ vectorSpan ℝ (Set.range c'))
    (hc'_iff : ∀ i j : Fin I, Y.center i = Y.center j ↔ c' i = c' j)
    (δ : Fin I → ℝ) (hδ_pos : ∀ i, 0 < δ i) (hδ_rad : ∀ i, δ i * Y.radius i = r' i) :
    IsSquashStretchIsoBy Y
      (constructSpacing Y.one_le r' hr' c' Y.classDirection hc' hdim'
        (pairwise_classDirection_ortho_nf Y) hVcenters)
      (mkSquashStretchMap Y c' δ) := by
  have hc'_imp : ∀ i j : Fin I, Y.center i = Y.center j → c' i = c' j :=
    fun i j h ↦ (hc'_iff i j).mp h
  refine ⟨isSquashStretchOf_mkSquashStretchMap Y hc'_iff (fun i ↦ (hδ_pos i).ne'), fun i ↦ ?_⟩
  ext z
  rw [constructSpacing_classes, Y.classes_eq_sphere_inter_of_isMaximal hY i]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, ⟨hxs, hxA⟩, rfl⟩
    rw [mkSquashStretchMap_apply_of_mem Y hc'_imp δ hxA]
    rw [Metric.mem_sphere, dist_eq_norm] at hxs
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (hδ_pos i), hxs, hδ_rad i]
    · rw [AffineSubspace.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, add_sub_cancel_left]
      exact (Y.classDirection i).smul_mem (δ i)
        (AffineSubspace.vsub_mem_direction hxA (Y.center_mem_classAffineSpan i))
  · rintro ⟨hzs, hzA⟩
    rw [Metric.mem_sphere, dist_eq_norm] at hzs
    rw [AffineSubspace.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub] at hzA
    let x : Euc n := (δ i)⁻¹ • (z - c' i) + Y.center i
    have hxA : x ∈ Y.classAffineSpan i :=
      AffineSubspace.vadd_mem_of_mem_direction ((Y.classDirection i).smul_mem (δ i)⁻¹ hzA)
        (Y.center_mem_classAffineSpan i)
    refine ⟨x, ⟨?_, hxA⟩, ?_⟩
    · rw [Metric.mem_sphere, dist_eq_norm]; dsimp only [x]
      rw [add_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hδ_pos i),
        hzs, ← hδ_rad i, inv_mul_cancel_left₀ (hδ_pos i).ne']
    · rw [mkSquashStretchMap_apply_of_mem Y hc'_imp δ hxA]; dsimp only [x]
      rw [add_sub_cancel_right, smul_inv_smul₀ (hδ_pos i).ne']; abel

namespace EquidistantSpacing

variable {I n : ℕ}

/-- Single-step inner-outer squash-and-stretch on a non-coinciding maximal spacing: given the inner
class `i_in`, any positive-radius outer class `j ≠ i_in`, and any target outer radius
`r' ∈ (0, √2 / 2)`, there exists an inner-preserving squash-and-stretch `f` mapping `Y` to `Y'`
with `Y'.radius j = r'` and leaving every class `k ∉ {j, i_in}` pointwise unchanged. -/
theorem IsMaximalNonCoinciding.exists_innerOuterSquashStretch_step {Y : EquidistantSpacing I n}
    (hY : Y.IsMaximalNonCoinciding) {i_in j : Fin I} (hi_in : Y.IsInnerClass i_in)
    (hij : j ≠ i_in) (hrj : 0 < Y.radius j) {r' : ℝ}
    (hr' : r' ∈ Set.Ioo (0 : ℝ) (Real.sqrt 2 / 2)) :
    ∃ (Y' : EquidistantSpacing I n) (f : Euc n → Euc n),
      IsInnerSquashStretchIsoBy Y Y' f ∧
      Y'.IsMaximalNonCoinciding ∧
      Y'.radius j = r' ∧
      ∀ k : Fin I, k ≠ j → k ≠ i_in → Y'.classes k = Y.classes k := by
  have hI3 : 3 ≤ I := hY.three_le
  have hri_in_gt : Real.sqrt 2 / 2 < Y.radius i_in :=
    hY.sqrt_two_div_two_lt_radius_of_isInnerClass hi_in
  have hri_in_pos : 0 < Y.radius i_in := lt_trans (by positivity) hri_in_gt
  have hri_in_sq : 1 / 2 < Y.radius i_in ^ 2 := by
    have hsq := sq_lt_sq₀ (by positivity) hri_in_pos.le |>.mpr hri_in_gt
    rw [div_pow, Real.sq_sqrt zero_le_two] at hsq; linarith
  have hr'_sq_lt : r' ^ 2 < 1 / 2 := by
    have hsq := sq_lt_sq₀ hr'.1.le (by positivity) |>.mpr hr'.2
    rw [div_pow, Real.sq_sqrt zero_le_two] at hsq; linarith
  have hr'_le_one : r' ≤ 1 := by nlinarith [hr'.1]
  let S : Set (Fin I) := {j, i_in}ᶜ
  let A_S : AffineSubspace ℝ (Euc n) := affineSpan ℝ (Y.center '' S)
  let _ : Nonempty A_S := Y.nonempty_affineSpan_center_pair_compl hI3 j i_in
  set cStar : Euc n := affineProj A_S (Y.center j)
  have hcStar_in : affineProj A_S (Y.center i_in) = cStar :=
    (Y.affineProj_center_pair_compl_eq j i_in).symm
  have hcStar_mem : cStar ∈ A_S := affineProj_mem A_S (Y.center j)
  have hcStar_centers : cStar ∈ Y.centersAffineSpan :=
    affineSpan_mono ℝ (Set.image_subset_range Y.center S) hcStar_mem
  have hb_mem_AS : ∀ b : Fin I, b ≠ j → b ≠ i_in → Y.center b ∈ A_S := fun b hbj hbi ↦
    mem_affineSpan ℝ (Set.mem_image_of_mem Y.center (by simp [S, hbj, hbi]))
  set γ : ℝ := 1 - Y.radius i_in ^ 2 - ‖Y.center i_in - cStar‖ ^ 2
  have hγ_lt : γ < 1 / 2 := by
    dsimp only [γ]; nlinarith [sq_nonneg ‖Y.center i_in - cStar‖]
  have hγ_eq : ∀ k : Fin I, k ≠ j → k ≠ i_in →
      Y.radius k ^ 2 + ‖Y.center k - cStar‖ ^ 2 = γ := fun k hkj hki ↦ by
    have hpyth := norm_sub_sq_eq_norm_sub_affineProj_sq_add (Y.center i_in) (hb_mem_AS k hkj hki)
    rw [hcStar_in, Y.norm_center_sub_center_sq hki.symm, norm_sub_rev cStar (Y.center k)] at hpyth
    dsimp only [γ]; linarith
  have hcj_ne : Y.center j - Y.center i_in ≠ 0 := sub_ne_zero.mpr (hY.center_injective.ne hij)
  have hnorm_cj_pos : 0 < ‖Y.center j - Y.center i_in‖ := norm_pos_iff.mpr hcj_ne
  set e : Euc n := ‖Y.center j - Y.center i_in‖⁻¹ • (Y.center j - Y.center i_in)
  have he_norm : ‖e‖ = 1 := by
    dsimp only [e]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hnorm_cj_pos,
      inv_mul_cancel₀ hnorm_cj_pos.ne']
  have he_centers : e ∈ Y.centersDirection :=
    Y.centersDirection.smul_mem _
      (AffineSubspace.vsub_mem_direction (Y.center_mem_centersAffineSpan j)
        (Y.center_mem_centersAffineSpan i_in))
  have he_orth : e ∈ A_S.directionᗮ := by
    have h1 : Y.center j - cStar ∈ A_S.directionᗮ := sub_affineProj_mem_orthogonal A_S (Y.center j)
    have h2 : Y.center i_in - cStar ∈ A_S.directionᗮ := by
      rw [← hcStar_in]; exact sub_affineProj_mem_orthogonal A_S (Y.center i_in)
    have hsub : Y.center j - Y.center i_in = (Y.center j - cStar) - (Y.center i_in - cStar) := by
      abel
    dsimp only [e]; rw [hsub]
    exact A_S.directionᗮ.smul_mem _ (A_S.directionᗮ.sub_mem h1 h2)
  have horth_cStar_e : ∀ b : Fin I, b ≠ j → b ≠ i_in →
      ∀ s : ℝ, ⟪s • e, cStar - Y.center b⟫_ℝ = 0 := fun b hbj hbi s ↦ by
    have hdir : cStar - Y.center b ∈ A_S.direction :=
      AffineSubspace.vsub_mem_direction hcStar_mem (hb_mem_AS b hbj hbi)
    rw [inner_smul_left, RCLike.conj_to_real,
      Submodule.inner_left_of_mem_orthogonal hdir he_orth, mul_zero]
  clear_value cStar γ e
  obtain ⟨r_in', hr_in'_ge, hr_in'_lt, hγ_rin⟩ :=
    exists_inner_radius_of_le_half hγ_lt.le hr'.1.le hr'.2
  have hr_in'_pos : 0 < r_in' := lt_of_lt_of_le (by positivity) hr_in'_ge
  have hr_in'_gt : Real.sqrt 2 / 2 < r_in' := by
    refine lt_of_le_of_ne hr_in'_ge fun heq ↦ ?_
    have hsq : r_in' ^ 2 = 1 / 2 := by
      rw [← heq, div_pow, Real.sq_sqrt zero_le_two]; norm_num
    rw [hsq] at hγ_rin; norm_num at hγ_rin; linarith
  have hr_in'_sq_gt : 1 / 2 < r_in' ^ 2 := by
    have hsq := sq_lt_sq₀ (by positivity) hr_in'_pos.le |>.mpr hr_in'_gt
    rw [div_pow, Real.sq_sqrt zero_le_two] at hsq; linarith
  have hr_in'_sq_lt : r_in' ^ 2 < 1 - r' ^ 2 := by
    have hsq := sq_lt_sq₀ hr_in'_pos.le (Real.sqrt_nonneg _) |>.mpr hr_in'_lt
    rwa [Real.sq_sqrt (by linarith)] at hsq
  have hr_in'_le_one : r_in' ≤ 1 :=
    hr_in'_lt.le.trans (Real.sqrt_le_one.mpr (by linarith [sq_nonneg r']))
  have hdiff_pos : 0 < 1 - r_in' ^ 2 - r' ^ 2 := by linarith
  set α : ℝ := Real.sqrt (1 - r_in' ^ 2 - r' ^ 2)
  have hα_pos : 0 < α := Real.sqrt_pos.mpr hdiff_pos
  have hα_sq : α ^ 2 = 1 - r_in' ^ 2 - r' ^ 2 := Real.sq_sqrt hdiff_pos.le
  set β : ℝ := (2 * r_in' ^ 2 - 1) / (2 * α)
  have hβ_pos : 0 < β := div_pos (by linarith) (by positivity)
  have hβ_sq : β ^ 2 = (2 * r_in' ^ 2 - 1) ^ 2 / (4 * (1 - r_in' ^ 2 - r' ^ 2)) := by
    dsimp only [β]; rw [div_pow, mul_pow, hα_sq]; ring
  have hid_in : r_in' ^ 2 + β ^ 2 + γ = 1 := by rw [hγ_rin, hβ_sq]; ring
  have hid_out : r' ^ 2 + (α + β) ^ 2 = r_in' ^ 2 + β ^ 2 := by
    have h2αβ : 2 * α * β = 2 * r_in' ^ 2 - 1 := by
      dsimp only [β]; have h2ne : 2 * α ≠ 0 := by positivity
      field_simp [h2ne]
    calc r' ^ 2 + (α + β) ^ 2
        = (r' ^ 2 + α ^ 2) + 2 * α * β + β ^ 2 := by ring
      _ = (1 - r_in' ^ 2) + (2 * r_in' ^ 2 - 1) + β ^ 2 := by
            rw [h2αβ, show r' ^ 2 + α ^ 2 = 1 - r_in' ^ 2 by linarith [hα_sq]]
      _ = r_in' ^ 2 + β ^ 2 := by ring
  clear_value α β
  let c_in' : Euc n := cStar + β • e
  let c_j' : Euc n := cStar + (α + β) • e
  let rad' : Fin I → ℝ := fun k ↦ if k = j then r' else if k = i_in then r_in' else Y.radius k
  let cen' : Fin I → Euc n :=
    fun k ↦ if k = j then c_j' else if k = i_in then c_in' else Y.center k
  have hrad'_mem : ∀ k, rad' k ∈ Set.Icc 0 1 := fun k ↦ by
    dsimp only [rad']
    split_ifs with hkj hki
    · exact ⟨hr'.1.le, hr'_le_one⟩
    · exact ⟨hr_in'_pos.le, hr_in'_le_one⟩
    · exact Y.radius_mem_Icc k
  have hcen'_dist_aux : ∀ a b : Fin I, a ≠ b →
      ‖cen' a - cen' b‖ ^ 2 = 1 - rad' a ^ 2 - rad' b ^ 2 := by
    have hpair_ji : ‖c_j' - c_in'‖ ^ 2 = 1 - r' ^ 2 - r_in' ^ 2 := by
      have hd : c_j' - c_in' = α • e := by dsimp only [c_j', c_in']; module
      rw [hd, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, he_norm, hα_sq]; ring
    have hpair_jS : ∀ b : Fin I, b ≠ j → b ≠ i_in →
        ‖c_j' - Y.center b‖ ^ 2 = 1 - r' ^ 2 - Y.radius b ^ 2 := fun b hbj hbi ↦ by
      rw [show c_j' - Y.center b = (α + β) • e + (cStar - Y.center b) by dsimp only [c_j']; abel,
        norm_add_sq_real, horth_cStar_e b hbj hbi (α + β),
        norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, he_norm, norm_sub_rev cStar (Y.center b)]
      linarith [hγ_eq b hbj hbi, hid_in, hid_out]
    have hpair_iS : ∀ b : Fin I, b ≠ j → b ≠ i_in →
        ‖c_in' - Y.center b‖ ^ 2 = 1 - r_in' ^ 2 - Y.radius b ^ 2 := fun b hbj hbi ↦ by
      rw [show c_in' - Y.center b = β • e + (cStar - Y.center b) by dsimp only [c_in']; abel,
        norm_add_sq_real, horth_cStar_e b hbj hbi β,
        norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, he_norm, norm_sub_rev cStar (Y.center b)]
      linarith [hγ_eq b hbj hbi, hid_in]
    intro a b hab
    by_cases haj : a = j
    · by_cases hbi : b = i_in
      · simp only [cen', rad', haj, hbi, hij.symm, ↓reduceIte]
        exact hpair_ji
      · have hbj : b ≠ j := fun h ↦ hab (haj.trans h.symm)
        simp only [cen', rad', haj, hbj, hbi, ↓reduceIte]
        exact hpair_jS b hbj hbi
    · by_cases hai : a = i_in
      · by_cases hbj : b = j
        · simp only [cen', rad', hai, hbj, hij.symm, ↓reduceIte]
          rw [norm_sub_rev]; linarith [hpair_ji]
        · have hbi : b ≠ i_in := fun h ↦ hab (hai.trans h.symm)
          simp only [cen', rad', hai, hij.symm, hbj, hbi, ↓reduceIte]
          exact hpair_iS b hbj hbi
      · by_cases hbj : b = j
        · simp only [cen', rad', haj, hai, hbj, ↓reduceIte]
          rw [norm_sub_rev]; linarith [hpair_jS a haj hai]
        · by_cases hbi : b = i_in
          · simp only [cen', rad', haj, hai, hbi, hij.symm, ↓reduceIte]
            rw [norm_sub_rev]; linarith [hpair_iS a haj hai]
          · simp only [cen', rad', haj, hai, hbj, hbi, ↓reduceIte]
            exact Y.norm_center_sub_center_sq hab
  have hdim' : ∀ k, 0 < rad' k ↔ 0 < Module.finrank ℝ (Y.classDirection k) := fun k ↦ by
    rw [← Y.radius_pos_iff_finrank_classDirection_pos k]
    dsimp only [rad']
    split_ifs with hkj hki
    · rw [hkj]; exact ⟨fun _ ↦ hrj, fun _ ↦ hr'.1⟩
    · rw [hki]; exact ⟨fun _ ↦ hri_in_pos, fun _ ↦ hr_in'_pos⟩
    · exact Iff.rfl
  have hVcen' : ∀ k, Y.classDirection k ⟂ vectorSpan ℝ (Set.range cen') := fun k ↦ by
    have hmem_all : ∀ a : Fin I, cen' a ∈ Y.centersAffineSpan := fun a ↦ by
      dsimp only [cen']
      split_ifs with haj hai
      · rw [show c_j' = (α + β) • e +ᵥ cStar by dsimp only [c_j']; rw [vadd_eq_add, add_comm]]
        exact AffineSubspace.vadd_mem_of_mem_direction
          (Y.centersDirection.smul_mem _ he_centers) hcStar_centers
      · rw [show c_in' = β • e +ᵥ cStar by dsimp only [c_in']; rw [vadd_eq_add, add_comm]]
        exact AffineSubspace.vadd_mem_of_mem_direction
          (Y.centersDirection.smul_mem _ he_centers) hcStar_centers
      · exact Y.center_mem_centersAffineSpan a
    have hle : vectorSpan ℝ (Set.range cen') ≤ Y.centersDirection := by
      rw [← direction_affineSpan, centersDirection_def]
      refine AffineSubspace.direction_le (affineSpan_le.mpr ?_)
      rintro _ ⟨a, rfl⟩; exact hmem_all a
    exact (Y.classDirection_ortho_centersDirection k).mono_right hle
  have hcen'_inj : Function.Injective cen' := by
    intro a b heq
    by_contra hab
    have hzero : ‖cen' a - cen' b‖ ^ 2 = 0 := by rw [heq, sub_self, norm_zero, sq, zero_mul]
    by_cases hai : a = i_in
    · by_cases hbj : b = j
      · rw [hcen'_dist_aux a b hab] at hzero
        simp only [rad', hai, hij.symm, hbj, ↓reduceIte] at hzero; linarith
      · have hbi : b ≠ i_in := fun h ↦ hab (hai.trans h.symm)
        have hpos_b : ‖c_in' - Y.center b‖ ^ 2 = β ^ 2 + ‖Y.center b - cStar‖ ^ 2 := by
          rw [show c_in' - Y.center b = β • e + (cStar - Y.center b) by dsimp only [c_in']; abel,
            norm_add_sq_real, horth_cStar_e b hbj hbi β,
            norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, he_norm, norm_sub_rev cStar (Y.center b)]
          ring
        have hcen_a : cen' a = c_in' := by simp only [cen', hai, hij.symm, ↓reduceIte]
        have hcen_b : cen' b = Y.center b := by simp only [cen', hbj, hbi, ↓reduceIte]
        rw [hcen_a, hcen_b, hpos_b] at hzero
        nlinarith [sq_pos_of_pos hβ_pos, sq_nonneg ‖Y.center b - cStar‖]
    · by_cases hbi : b = i_in
      · by_cases haj : a = j
        · rw [hcen'_dist_aux a b hab] at hzero
          simp only [rad', haj, hbi, hij.symm, ↓reduceIte] at hzero; linarith
        · have pos_a : ‖c_in' - Y.center a‖ ^ 2 = β ^ 2 + ‖Y.center a - cStar‖ ^ 2 := by
            rw [show c_in' - Y.center a = β • e + (cStar - Y.center a) by dsimp only [c_in']; abel,
              norm_add_sq_real, horth_cStar_e a haj hai β,
              norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, he_norm,
              norm_sub_rev cStar (Y.center a)]
            ring
          have hcen_b : cen' b = c_in' := by simp only [cen', hbi, hij.symm, ↓reduceIte]
          have hcen_a : cen' a = Y.center a := by simp only [cen', haj, hai, ↓reduceIte]
          rw [hcen_a, hcen_b, norm_sub_rev, pos_a] at hzero
          nlinarith [sq_pos_of_pos hβ_pos, sq_nonneg ‖Y.center a - cStar‖]
      · have hra_lt : rad' a ^ 2 < 1 / 2 := by
          dsimp only [rad']; split_ifs with haj
          · exact hr'_sq_lt
          · have hlt := hY.radius_lt_sqrt_two_div_two_of_isNonInnerClass
              (fun ha_in ↦ hai (by
                obtain ⟨u, _, hu⟩ := hY.existsUnique_isInnerClass
                exact (hu a ha_in).trans (hu i_in hi_in).symm))
            have hsq := sq_lt_sq₀ (Y.radius_nonneg a) (by positivity) |>.mpr hlt
            rw [div_pow, Real.sq_sqrt zero_le_two] at hsq; linarith
        have hrb_lt : rad' b ^ 2 < 1 / 2 := by
          dsimp only [rad']; split_ifs with hbj
          · exact hr'_sq_lt
          · have hlt := hY.radius_lt_sqrt_two_div_two_of_isNonInnerClass
              (fun hb_in ↦ hbi (by
                obtain ⟨u, _, hu⟩ := hY.existsUnique_isInnerClass
                exact (hu b hb_in).trans (hu i_in hi_in).symm))
            have hsq := sq_lt_sq₀ (Y.radius_nonneg b) (by positivity) |>.mpr hlt
            rw [div_pow, Real.sq_sqrt zero_le_two] at hsq; linarith
        rw [hcen'_dist_aux a b hab] at hzero
        linarith
  have hc'_iff : ∀ a b : Fin I, Y.center a = Y.center b ↔ cen' a = cen' b := fun a b ↦
    ⟨fun h ↦ congrArg cen' (hY.center_injective h), fun h ↦ congrArg Y.center (hcen'_inj h)⟩
  let δ : Fin I → ℝ :=
    fun k ↦ if k = j then r' / Y.radius j else if k = i_in then r_in' / Y.radius i_in else 1
  have hδ_pos : ∀ k, 0 < δ k := fun k ↦ by
    dsimp only [δ]; split_ifs
    · exact div_pos hr'.1 hrj
    · exact div_pos hr_in'_pos hri_in_pos
    · exact zero_lt_one
  have hδ_rad : ∀ k, δ k * Y.radius k = rad' k := fun k ↦ by
    dsimp only [δ, rad']; split_ifs with hkj hki
    · rw [hkj]; exact div_mul_cancel₀ r' hrj.ne'
    · rw [hki]; exact div_mul_cancel₀ r_in' hri_in_pos.ne'
    · exact one_mul _
  let Y' := constructSpacing Y.one_le rad' hrad'_mem cen' Y.classDirection hcen'_dist_aux
    hdim' (pairwise_classDirection_ortho_nf Y) hVcen'
  let f := mkSquashStretchMap Y cen' δ
  have hiso : IsSquashStretchIsoBy Y Y' f :=
    isSquashStretchIsoBy_mkSquashStretchMap_constructSpacing hY.1 rad' hrad'_mem cen'
      hcen'_dist_aux hdim' hVcen' hc'_iff δ hδ_pos hδ_rad
  have hY' : Y'.IsMaximalNonCoinciding := hiso.isMaximalNonCoinciding_iff.mpr hY
  have hY'_rin : Y'.radius i_in = r_in' := by
    change (constructSpacing _ _ _ _ _ _ _ _ _).radius i_in = r_in'
    rw [constructSpacing_radius]; simp [rad', hij.symm]
  have hi_in' : Y'.IsInnerClass i_in :=
    (hY'.isInnerClass_iff_radius_gt i_in).mpr (hY'_rin ▸ hr_in'_gt)
  have hinn_iff : ∀ k : Fin I, Y.IsInnerClass k ↔ Y'.IsInnerClass k := fun k ↦ by
    obtain ⟨u₁, _, hu₁⟩ := hY.existsUnique_isInnerClass
    obtain ⟨u₂, _, hu₂⟩ := hY'.existsUnique_isInnerClass
    have hk₁ : Y.IsInnerClass k ↔ k = i_in :=
      ⟨fun hk ↦ (hu₁ k hk).trans (hu₁ i_in hi_in).symm, fun h ↦ h ▸ hi_in⟩
    have hk₂ : Y'.IsInnerClass k ↔ k = i_in :=
      ⟨fun hk ↦ (hu₂ k hk).trans (hu₂ i_in hi_in').symm, fun h ↦ h ▸ hi_in'⟩
    exact hk₁.trans hk₂.symm
  refine ⟨Y', f, ⟨hiso, hinn_iff⟩, hY', ?_, fun k hkj hki ↦ ?_⟩
  · change (constructSpacing _ _ _ _ _ _ _ _ _).radius j = r'
    rw [constructSpacing_radius]; simp [rad']
  · change (constructSpacing _ _ _ _ _ _ _ _ _).classes k = Y.classes k
    rw [constructSpacing_classes, Y.classes_eq_sphere_inter_of_isMaximal hY.1 k,
      ← AffineSubspace.mk'_eq (Y.center_mem_classAffineSpan k), ← Y.classDirection_def]
    simp [cen', rad', hkj, hki]

/-- Iterated inner-outer squash-and-stretch reduction on any non-coinciding maximal spacing: for
every `r ∈ (0, √2 / 2)`, `Y` is inner-preserving squash-and-stretch isomorphic to a non-coinciding
maximal spacing `Y'` in equilateral normal form whose positive-radius outer classes all have radius
`r` and whose zero-radius classes remain pointwise equal to those of `Y`. -/
theorem IsMaximalNonCoinciding.exists_innerSquashStretchIso_outer_radii_eq
    {Y : EquidistantSpacing I n} (hY : Y.IsMaximalNonCoinciding)
    {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) (Real.sqrt 2 / 2)) :
    ∃ Y' : EquidistantSpacing I n,
      AreInnerSquashStretchIsomorphic Y Y' ∧
      Y'.IsMaximalNonCoinciding ∧
      (∀ j : Fin I, Y'.IsNonInnerClass j → 0 < Y'.radius j → Y'.radius j = r) ∧
      Y'.IsEquilateralNormalForm ∧
      (∀ k : Fin I, Y.radius k = 0 → Y'.classes k = Y.classes k) := by
  classical
  let badSet (Z : EquidistantSpacing I n) : Finset (Fin I) :=
    Finset.univ.filter fun j : Fin I ↦ Z.IsNonInnerClass j ∧ 0 < Z.radius j ∧ Z.radius j ≠ r
  suffices haux : ∀ (m : ℕ) (Z : EquidistantSpacing I n), Z.IsMaximalNonCoinciding →
      #(badSet Z) = m →
      ∃ Y' : EquidistantSpacing I n,
        AreInnerSquashStretchIsomorphic Z Y' ∧
        Y'.IsMaximalNonCoinciding ∧
        (∀ j : Fin I, Y'.IsNonInnerClass j → 0 < Y'.radius j → Y'.radius j = r) ∧
        Y'.IsEquilateralNormalForm ∧
        (∀ k : Fin I, Z.radius k = 0 → Y'.classes k = Z.classes k) from
    haux #(badSet Y) Y hY rfl
  intro m
  induction m with
  | zero =>
    intro Z hZ hcard
    have houter : ∀ j : Fin I, Z.IsNonInnerClass j → 0 < Z.radius j → Z.radius j = r := by
      intro j hj hpos
      by_contra hne
      have hmem : j ∈ badSet Z := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj, hpos, hne⟩
      rw [Finset.card_eq_zero.mp hcard] at hmem
      exact Finset.notMem_empty j hmem
    exact ⟨Z, AreInnerSquashStretchIsomorphic.refl Z, hZ, houter,
      ⟨hZ.1, r, hr, houter⟩, fun _ _ ↦ rfl⟩
  | succ m ih =>
    intro Z hZ hcard
    have hne_set : (badSet Z).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨j, hj_mem⟩ := hne_set
    obtain ⟨_, hj_non, hrj_pos, hrj_ne⟩ := Finset.mem_filter.mp hj_mem
    obtain ⟨i_in, hi_in, _⟩ := hZ.existsUnique_isInnerClass
    have hij : j ≠ i_in := fun h ↦ hj_non (h ▸ hi_in)
    obtain ⟨Z₁, f₁, hiso₁, hZ₁, hZ₁_rj, hZ₁_fix⟩ :=
      hZ.exists_innerOuterSquashStretch_step hi_in hij hrj_pos hr
    have hbad_eq : badSet Z₁ = (badSet Z).erase j := by
      ext p
      simp only [badSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
        EquidistantSpacing.isNonInnerClass_iff]
      constructor
      · rintro ⟨hp_non₁, hp_pos₁, hp_ne₁⟩
        have hpj : p ≠ j := fun h ↦ hp_ne₁ (h ▸ hZ₁_rj)
        have hp_non : ¬ Z.IsInnerClass p := fun hp_in ↦ hp_non₁ ((hiso₁.2 p).mp hp_in)
        have hpi : p ≠ i_in := fun h ↦ hp_non (h ▸ hi_in)
        have hrad_eq : Z₁.radius p = Z.radius p :=
          (center_and_radius_eq_of_classes_eq_nf (hZ₁_fix p hpj hpi)).2
        exact ⟨hpj, hp_non, hrad_eq ▸ hp_pos₁, hrad_eq ▸ hp_ne₁⟩
      · rintro ⟨hpj, hp_non, hp_pos, hp_ne⟩
        have hpi : p ≠ i_in := fun h ↦ hp_non (h ▸ hi_in)
        have hrad_eq : Z₁.radius p = Z.radius p :=
          (center_and_radius_eq_of_classes_eq_nf (hZ₁_fix p hpj hpi)).2
        exact ⟨fun hp_in₁ ↦ hp_non ((hiso₁.2 p).mpr hp_in₁),
          hrad_eq.symm ▸ hp_pos, hrad_eq.symm ▸ hp_ne⟩
    have hcard₁ : #(badSet Z₁) = m := by
      rw [hbad_eq, Finset.card_erase_of_mem hj_mem, hcard, Nat.add_sub_cancel]
    obtain ⟨Y', hiso₂, hY', houter, henf, hfix₂⟩ := ih Z₁ hZ₁ hcard₁
    refine ⟨Y', AreInnerSquashStretchIsomorphic.trans ⟨f₁, hiso₁⟩ hiso₂, hY', houter, henf, ?_⟩
    intro k hk0
    have hkj : k ≠ j := fun h ↦ hrj_pos.ne' (h ▸ hk0)
    have hri_pos : 0 < Z.radius i_in :=
      lt_trans (by positivity) (hZ.sqrt_two_div_two_lt_radius_of_isInnerClass hi_in)
    have hki : k ≠ i_in := fun h ↦ hri_pos.ne' (h ▸ hk0)
    have hZ₁_k0 : Z₁.radius k = 0 :=
      ((center_and_radius_eq_of_classes_eq_nf (hZ₁_fix k hkj hki)).2).trans hk0
    rw [hfix₂ k hZ₁_k0, hZ₁_fix k hkj hki]

/-- In any spacing `Y : EquidistantSpacing I n` with `3 ≤ I`, an inner class `i_in`, and uniform
outer radius `r ∈ [0, √2 / 2)` on all `j ≠ i_in`, the inner radius is uniquely determined as
`√(((I : ℝ) - 2 * r ^ 2) / (2 * ((I : ℝ) - 1)))`. -/
theorem inner_radius_eq_of_outer_radii_eq (Y : EquidistantSpacing I n) (hI : 3 ≤ I)
    {i_in : Fin I} (hi_in : Y.IsInnerClass i_in) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r < Real.sqrt 2 / 2) (houter : ∀ j : Fin I, j ≠ i_in → Y.radius j = r) :
    Y.radius i_in = Real.sqrt (((I : ℝ) - 2 * r ^ 2) / (2 * ((I : ℝ) - 1))) := by
  rcases I with _ | _ | m
  · omega
  · omega
  · have hm1 : 1 ≤ m := by omega
    have hr_sq_lt : r ^ 2 < 1 / 2 := by
      have hsq := sq_lt_sq₀ hr0 (by positivity) |>.mpr hr
      rw [div_pow, Real.sq_sqrt zero_le_two] at hsq; linarith
    have hl_sq_pos : 0 < 1 - 2 * r ^ 2 := by linarith
    let l : ℝ := Real.sqrt (1 - 2 * r ^ 2)
    have hl_pos : 0 < l := Real.sqrt_pos.mpr hl_sq_pos
    have hl_sq : l ^ 2 = 1 - 2 * r ^ 2 := Real.sq_sqrt hl_sq_pos.le
    let v : Fin (m + 1) → Euc n := Y.center ∘ i_in.succAbove
    have hv : ∀ a b : Fin (m + 1), a ≠ b → ‖v a - v b‖ = l := fun a b hab ↦ by
      have hne : i_in.succAbove a ≠ i_in.succAbove b :=
        fun h ↦ hab (i_in.succAbove_right_injective h)
      dsimp only [v, Function.comp_apply]
      rw [← sq_eq_sq₀ (norm_nonneg _) hl_pos.le, Y.norm_center_sub_center_sq hne,
        houter _ (i_in.succAbove_ne a), houter _ (i_in.succAbove_ne b), hl_sq]
      ring
    have hrange : Set.range v = Y.center '' ({i_in}ᶜ : Set (Fin (m + 2))) := by
      ext p
      simp only [v, Set.mem_range, Function.comp_apply, Set.mem_image, Set.mem_compl_iff,
        Set.mem_singleton_iff]
      exact ⟨fun ⟨a, ha⟩ ↦ ⟨i_in.succAbove a, i_in.succAbove_ne a, ha⟩,
        fun ⟨j, hj, hp⟩ ↦ let ⟨a, ha⟩ := Fin.exists_succAbove_eq hj; ⟨a, ha ▸ hp⟩⟩
    have hc_mem : Y.center i_in ∈ affineSpan ℝ (Set.range v) := by
      rw [hrange]
      exact convexHull_subset_affineSpan _ hi_in
    let c₀ : Euc n := (Finset.univ : Finset (Fin (m + 1))).centroid ℝ v
    obtain ⟨hc₀_mem, _⟩ := norm_sub_centroid_of_pairwise_norm_sub_eq (by omega) hl_pos.le hv
    have hva_in : ∀ a : Fin (m + 1), ‖v a - Y.center i_in‖ ^ 2 = 1 - Y.radius i_in ^ 2 - r ^ 2 :=
      fun a ↦ by
        dsimp only [v, Function.comp_apply]
        rw [Y.norm_center_sub_center_sq (i_in.succAbove_ne a), houter _ (i_in.succAbove_ne a)]
        ring
    have hva_c₀ : ∀ a : Fin (m + 1),
        ‖v a - c₀‖ ^ 2 = l ^ 2 * ((m : ℝ) / (2 * ((m : ℝ) + 1))) := fun a ↦ by
      have hsq := norm_sub_centroid_sq_of_pairwise_norm_sub_eq (by omega) hv a
      change ‖v a - c₀‖ ^ 2 = l ^ 2 * ((m + 1 - 1 : ℕ) : ℝ) / (2 * ((m + 1 : ℕ) : ℝ)) at hsq
      rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, mul_div_assoc] at hsq
      exact hsq
    let w : Euc n := Y.center i_in - c₀
    have hw_span : w ∈ vectorSpan ℝ (Set.range v) := by
      rw [← direction_affineSpan]
      exact AffineSubspace.vsub_mem_direction hc_mem hc₀_mem
    have hw_orth : Submodule.span ℝ {w} ⟂ vectorSpan ℝ (Set.range v) := by
      rw [isOrtho_vectorSpan_range_iff_forall_inner_eq_zero]
      intro a b u hu
      rcases Submodule.mem_span_singleton.mp hu with ⟨t, rfl⟩
      have ha : ‖v a - c₀‖ ^ 2 - 2 * ⟪v a - c₀, w⟫_ℝ + ‖w‖ ^ 2 = 1 - Y.radius i_in ^ 2 - r ^ 2 := by
        rw [← norm_sub_sq_real, show (v a - c₀) - w = v a - Y.center i_in by dsimp only [w]; abel,
          hva_in a]
      have hb : ‖v b - c₀‖ ^ 2 - 2 * ⟪v b - c₀, w⟫_ℝ + ‖w‖ ^ 2 = 1 - Y.radius i_in ^ 2 - r ^ 2 := by
        rw [← norm_sub_sq_real, show (v b - c₀) - w = v b - Y.center i_in by dsimp only [w]; abel,
          hva_in b]
      have heq_inner : ⟪v a - c₀, w⟫_ℝ = ⟪v b - c₀, w⟫_ℝ := by
        linarith [hva_c₀ a, hva_c₀ b]
      rw [inner_smul_left, RCLike.conj_to_real,
        show v a - v b = (v a - c₀) - (v b - c₀) by abel,
        inner_sub_right, real_inner_comm (v a - c₀) w, real_inner_comm (v b - c₀) w,
        heq_inner, sub_self, mul_zero]
    have hw0 : w = 0 := inner_self_eq_zero.mp
      (hw_orth.inner_eq (Submodule.mem_span_singleton_self w) hw_span)
    have hci_eq : Y.center i_in = c₀ := sub_eq_zero.mp hw0
    have hcr_sq : 1 - Y.radius i_in ^ 2 - r ^ 2 =
        (1 - 2 * r ^ 2) * ((m : ℝ) / (2 * ((m : ℝ) + 1))) := by
      have h0 := hva_in 0
      rw [hci_eq, hva_c₀ 0, hl_sq] at h0
      exact h0.symm
    have hri_sq : Y.radius i_in ^ 2 =
        (((m + 2 : ℕ) : ℝ) - 2 * r ^ 2) / (2 * (((m + 2 : ℕ) : ℝ) - 1)) := by
      have hlin : Y.radius i_in ^ 2 = 1 - r ^ 2 -
          (1 - 2 * r ^ 2) * ((m : ℝ) / (2 * ((m : ℝ) + 1))) := by linarith
      rw [hlin]
      push_cast
      rw [show (m : ℝ) + 2 - 1 = (m : ℝ) + 1 by ring]
      field_simp
      ring
    have hrhs_nonneg : 0 ≤ (((m + 2 : ℕ) : ℝ) - 2 * r ^ 2) / (2 * (((m + 2 : ℕ) : ℝ) - 1)) := by
      rw [← hri_sq]; exact sq_nonneg _
    exact (sq_eq_sq₀ (Y.radius_nonneg i_in) (Real.sqrt_nonneg _)).mp
      (hri_sq.trans (Real.sq_sqrt hrhs_nonneg).symm)

/-- Squash-and-stretch normal form on positive-radius non-coinciding maximal spacings: if every
class of `Y` has positive radius and `r ∈ (0, √2 / 2)`, there exists `Y'` inner-preserving
squash-and-stretch isomorphic to `Y` whose outer classes all have radius `r` and whose unique inner
class has radius `√(((I : ℝ) - 2 * r ^ 2) / (2 * ((I : ℝ) - 1)))`. -/
theorem IsMaximalNonCoinciding.exists_innerSquashStretchIso_posRadius
    {Y : EquidistantSpacing I n} (hY : Y.IsMaximalNonCoinciding)
    (hpos : ∀ i : Fin I, 0 < Y.radius i) {r : ℝ}
    (hr : r ∈ Set.Ioo (0 : ℝ) (Real.sqrt 2 / 2)) :
    ∃ Y' : EquidistantSpacing I n,
      AreInnerSquashStretchIsomorphic Y Y' ∧
      Y'.IsMaximalNonCoinciding ∧
      Y'.IsEquilateralNormalForm ∧
      (∀ i : Fin I, Y'.IsInnerClass i →
        Y'.radius i = Real.sqrt (((I : ℝ) - 2 * r ^ 2) / (2 * ((I : ℝ) - 1)))) ∧
      (∀ j : Fin I, Y'.IsNonInnerClass j → Y'.radius j = r) := by
  obtain ⟨Y', hiso, hY', houter, henf, _⟩ := hY.exists_innerSquashStretchIso_outer_radii_eq hr
  rcases hiso with ⟨f, hf, hf_in⟩
  have hY'_pos : ∀ j : Fin I, 0 < Y'.radius j := fun j ↦ (hf.radius_pos_iff j).mpr (hpos j)
  have houter_all : ∀ j : Fin I, Y'.IsNonInnerClass j → Y'.radius j = r :=
    fun j hj ↦ houter j hj (hY'_pos j)
  refine ⟨Y', ⟨f, hf, hf_in⟩, hY', henf, fun i hi ↦ ?_, houter_all⟩
  refine Y'.inner_radius_eq_of_outer_radii_eq hY'.three_le hi hr.1.le hr.2 fun j hji ↦ ?_
  refine houter_all j fun hj_in ↦ hji ?_
  obtain ⟨u, _, hu⟩ := hY'.existsUnique_isInnerClass
  exact (hu j hj_in).trans (hu i hi).symm

end EquidistantSpacing

/-- Concrete `3`-class maximal coinciding spacing in `ℝ^3` (orthogonal unit-axis spheres of radius
`√2 / 2` centered at `0`) in which every class is an inner class and has positive radius, yet no
squash-and-stretch spacing `Y'` has outer radii `1 / 2`. -/
theorem exists_coinciding_posRadius_inner_no_squashStretch_radius :
    ∃ Y : EquidistantSpacing 3 3,
      Y.IsMaximalCoinciding ∧
      (∀ i : Fin 3, Y.IsInnerClass i ∧ 0 < Y.radius i) ∧
      ¬ ∃ (Y' : EquidistantSpacing 3 3) (i_in : Fin 3),
          AreSquashStretchIsomorphic Y Y' ∧ ∀ j : Fin 3, j ≠ i_in → Y'.radius j = 1 / 2 := by
  let s : ℝ := Real.sqrt 2 / 2
  have hs_pos : 0 < s := by positivity
  have hs_le : s ≤ 1 := by
    have hsq : s ^ 2 = 1 / 2 := by dsimp only [s]; rw [div_pow, Real.sq_sqrt zero_le_two]; norm_num
    nlinarith
  let rad : Fin 3 → ℝ := fun _ ↦ s
  have hrad_mem : ∀ i : Fin 3, rad i ∈ Set.Icc 0 1 := fun _ ↦ ⟨hs_pos.le, hs_le⟩
  let cen : Fin 3 → Euc 3 := fun _ ↦ 0
  let V : Fin 3 → Submodule ℝ (Euc 3) :=
    fun i ↦ Submodule.span ℝ {(EuclideanSpace.single i (1 : ℝ) : Euc 3)}
  have hcen : ∀ i j : Fin 3, i ≠ j → ‖cen i - cen j‖ ^ 2 = 1 - rad i ^ 2 - rad j ^ 2 := by
    intro i j _; simp only [cen, rad, s, sub_self, norm_zero, div_pow, Real.sq_sqrt zero_le_two]
    norm_num
  have hdim : ∀ i : Fin 3, 0 < rad i ↔ 0 < Module.finrank ℝ (V i) := fun i ↦ by
    dsimp only [rad, V]
    have hne : (EuclideanSpace.single i (1 : ℝ) : Euc 3) ≠ 0 :=
      EuclideanSpace.orthonormal_single.ne_zero i
    rw [finrank_span_singleton hne]; simp [hs_pos]
  have hVo : Pairwise (fun i j : Fin 3 ↦ V i ⟂ V j) := fun i j hij ↦ by
    dsimp only [V]; rw [Submodule.isOrtho_span]; rintro _ ⟨rfl⟩ _ ⟨rfl⟩
    exact EuclideanSpace.orthonormal_single.inner_eq_zero hij
  have hVc : ∀ i : Fin 3, V i ⟂ vectorSpan ℝ (Set.range cen) := fun _ ↦ by
    have hrng : Set.range cen = {0} := by ext x; simp [cen]
    rw [hrng, vectorSpan_singleton]; exact Submodule.isOrtho_bot_right
  let Y := constructSpacing (by decide) rad hrad_mem cen V hcen hdim hVo hVc
  have hYmaxc : Y.IsMaximalCoinciding := by
    refine Y.isMaximal_of_coinciding_full (fun i ↦ ?_) ?_
    · dsimp only [Y]
      rw [constructSpacing_classes, constructSpacing_center, constructSpacing_radius,
        constructSpacing_classAffineSpan]
    · rw [Fin.sum_univ_three]
      have h1 : ∀ i : Fin 3, Module.finrank ℝ (Y.classDirection i) = 1 := fun i ↦ by
        dsimp only [Y]
        rw [constructSpacing_classDirection]
        exact finrank_span_singleton (EuclideanSpace.orthonormal_single.ne_zero i)
      rw [h1 0, h1 1, h1 2]
  refine ⟨Y, hYmaxc, fun i ↦ ⟨hYmaxc.2.isInnerClass (by decide) i, ?_⟩, ?_⟩
  · dsimp only [Y]; rw [constructSpacing_radius]; exact hs_pos
  · rintro ⟨Y', i_in, hiso, hrad'⟩
    have hc' : Y'.CentersCoincide := hiso.centersCoincide_iff.mp hYmaxc.2
    let j : Fin 3 := if i_in = 0 then 1 else 0
    have hji : j ≠ i_in := by dsimp only [j]; fin_cases i_in <;> decide
    have hr1 := hrad' j hji
    have hr2 := hc'.radius_eq_sqrt_two_div_two (by decide) j
    have hsq : (1 / 2 : ℝ) ^ 2 = (Real.sqrt 2 / 2) ^ 2 := by rw [← hr1, hr2]
    rw [div_pow, div_pow, Real.sq_sqrt zero_le_two] at hsq
    norm_num at hsq

/-- For any `3`-class spacing `Y : EquidistantSpacing 3 n` with inner class `i_in` and outer radii
`1 / 2`, `Y.radius i_in` equals `√(5 / 8)` and never equals the unshifted value
`√((3 + 1 - 2 * (1 / 2) ^ 2) / (2 * 3)) = √(7 / 12)`. -/
theorem no_spacing_three_classes_outer_half_inner_shifted {n : ℕ} (Y : EquidistantSpacing 3 n)
    (i_in : Fin 3) (hi_in : Y.IsInnerClass i_in)
    (houter : ∀ j : Fin 3, j ≠ i_in → Y.radius j = 1 / 2) :
    Y.radius i_in ≠ Real.sqrt ((3 + 1 - 2 * (1 / 2 : ℝ) ^ 2) / (2 * 3)) := by
  have hri := Y.inner_radius_eq_of_outer_radii_eq (by decide) hi_in (by norm_num)
    half_mem_Ioo_sqrt_two_div_two_nf.2 houter
  rw [hri]
  intro heq
  have hsq := congrArg (· ^ 2) heq
  rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

/-! ### Section 5: Existence of Equilateral Normal Forms for All Maximal Spacings -/

namespace EquidistantSpacing

variable {I n : ℕ}

/-- Any `2`-class maximal coinciding spacing with positive radii is inner-preserving
squash-and-stretch isomorphic to a maximal coinciding spacing whose classes both have radius
`√2 / 2`. -/
theorem IsMaximalCoinciding.exists_innerSquashStretchIso_radii_eq_of_two
    {Y : EquidistantSpacing 2 n} (hY : Y.IsMaximalCoinciding)
    (hpos : ∀ i : Fin 2, 0 < Y.radius i) :
    ∃ Y' : EquidistantSpacing 2 n,
      AreInnerSquashStretchIsomorphic Y Y' ∧
      Y'.IsMaximalCoinciding ∧
      ∀ i : Fin 2, Y'.radius i = Real.sqrt 2 / 2 := by
  let s : ℝ := Real.sqrt 2 / 2
  have hs_pos : 0 < s := by positivity
  have hs_le : s ≤ 1 := by
    have hsq : s ^ 2 = 1 / 2 := by dsimp only [s]; rw [div_pow, Real.sq_sqrt zero_le_two]; norm_num
    nlinarith
  let r' : Fin 2 → ℝ := fun _ ↦ s
  have hr'_mem : ∀ i : Fin 2, r' i ∈ Set.Icc 0 1 := fun _ ↦ ⟨hs_pos.le, hs_le⟩
  let c' : Fin 2 → Euc n := fun _ ↦ Y.center 0
  have hc' : ∀ i j : Fin 2, i ≠ j → ‖c' i - c' j‖ ^ 2 = 1 - r' i ^ 2 - r' j ^ 2 := by
    intro i j _; simp only [c', r', s, sub_self, norm_zero, div_pow, Real.sq_sqrt zero_le_two]
    norm_num
  have hdim' : ∀ i : Fin 2, 0 < r' i ↔ 0 < Module.finrank ℝ (Y.classDirection i) := fun i ↦ by
    rw [← Y.radius_pos_iff_finrank_classDirection_pos i]
    exact ⟨fun _ ↦ hpos i, fun _ ↦ hs_pos⟩
  have hVc : ∀ i : Fin 2, Y.classDirection i ⟂ vectorSpan ℝ (Set.range c') := fun _ ↦ by
    have hrng : Set.range c' = {Y.center 0} := by ext x; simp [c']
    rw [hrng, vectorSpan_singleton]; exact Submodule.isOrtho_bot_right
  have hc'_iff : ∀ i j : Fin 2, Y.center i = Y.center j ↔ c' i = c' j :=
    fun i j ↦ ⟨fun _ ↦ rfl, fun _ ↦ hY.2 i j⟩
  let δ : Fin 2 → ℝ := fun i ↦ s / Y.radius i
  have hδ_pos : ∀ i : Fin 2, 0 < δ i := fun i ↦ div_pos hs_pos (hpos i)
  have hδ_rad : ∀ i : Fin 2, δ i * Y.radius i = r' i := fun i ↦ div_mul_cancel₀ s (hpos i).ne'
  let Y' := constructSpacing Y.one_le r' hr'_mem c' Y.classDirection hc'
    hdim' (pairwise_classDirection_ortho_nf Y) hVc
  have hiso := isSquashStretchIsoBy_mkSquashStretchMap_constructSpacing hY.1 r'
    hr'_mem c' hc' hdim' hVc hc'_iff δ hδ_pos hδ_rad
  exact ⟨Y', hY.2.areSquashStretchIsomorphic_iff_inner.mp ⟨_, hiso⟩,
    hiso.isMaximalCoinciding_iff.mpr hY,
    fun i ↦ constructSpacing_radius _ _ _ _ _ _ _ _ _ i⟩

/-- Any `1`-class maximal coinciding spacing in `ℝ^n` (`1 ≤ n`) is inner-preserving
squash-and-stretch isomorphic to a maximal coinciding spacing of any prescribed radius
`r ∈ (0, 1]`. -/
theorem IsMaximalCoinciding.exists_innerSquashStretchIso_radius_eq_of_one
    {Y : EquidistantSpacing 1 n} (hY : Y.IsMaximalCoinciding) (hn : 1 ≤ n)
    {r : ℝ} (hr : r ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ Y' : EquidistantSpacing 1 n,
      AreInnerSquashStretchIsomorphic Y Y' ∧
      Y'.IsMaximalCoinciding ∧
      Y'.radius 0 = r := by
  obtain ⟨i₀, hi₀_pos⟩ := hY.1.exists_radius_pos hn
  have hr0_pos : 0 < Y.radius 0 := by rwa [Subsingleton.elim i₀ 0] at hi₀_pos
  let r' : Fin 1 → ℝ := fun _ ↦ r
  have hr'_mem : ∀ i : Fin 1, r' i ∈ Set.Icc 0 1 := fun _ ↦ ⟨hr.1.le, hr.2⟩
  let c' : Fin 1 → Euc n := fun _ ↦ Y.center 0
  have hc' : ∀ i j : Fin 1, i ≠ j → ‖c' i - c' j‖ ^ 2 = 1 - r' i ^ 2 - r' j ^ 2 :=
    fun i j hij ↦ absurd (Subsingleton.elim i j) hij
  have hdim' : ∀ i : Fin 1, 0 < r' i ↔ 0 < Module.finrank ℝ (Y.classDirection i) := fun i ↦ by
    rw [← Y.radius_pos_iff_finrank_classDirection_pos i, Subsingleton.elim i 0]
    exact ⟨fun _ ↦ hr0_pos, fun _ ↦ hr.1⟩
  have hVc : ∀ i : Fin 1, Y.classDirection i ⟂ vectorSpan ℝ (Set.range c') := fun _ ↦ by
    have hrng : Set.range c' = {Y.center 0} := by ext x; simp [c']
    rw [hrng, vectorSpan_singleton]; exact Submodule.isOrtho_bot_right
  have hc'_iff : ∀ i j : Fin 1, Y.center i = Y.center j ↔ c' i = c' j :=
    fun i j ↦ ⟨fun _ ↦ rfl, fun _ ↦ hY.2 i j⟩
  let δ : Fin 1 → ℝ := fun i ↦ r / Y.radius i
  have hδ_pos : ∀ i : Fin 1, 0 < δ i := fun i ↦ by
    rw [Subsingleton.elim i 0]; exact div_pos hr.1 hr0_pos
  have hδ_rad : ∀ i : Fin 1, δ i * Y.radius i = r' i := fun i ↦ by
    dsimp only [δ, r']; rw [Subsingleton.elim i 0]; exact div_mul_cancel₀ r hr0_pos.ne'
  let Y' := constructSpacing Y.one_le r' hr'_mem c' Y.classDirection hc'
    hdim' (pairwise_classDirection_ortho_nf Y) hVc
  have hiso := isSquashStretchIsoBy_mkSquashStretchMap_constructSpacing hY.1 r'
    hr'_mem c' hc' hdim' hVc hc'_iff δ hδ_pos hδ_rad
  exact ⟨Y', hY.2.areSquashStretchIsomorphic_iff_inner.mp ⟨_, hiso⟩,
    hiso.isMaximalCoinciding_iff.mpr hY,
    constructSpacing_radius _ _ _ _ _ _ _ _ _ 0⟩

/-- Every maximal equidistant spacing `Y` is inner-preserving spacing-isometric to an equidistant
spacing `Y'` in equilateral normal form. -/
theorem IsMaximal.exists_areInnerSpacingIsometric_equilateralNormalForm
    {Y : EquidistantSpacing I n} (hY : Y.IsMaximal) :
    ∃ Y' : EquidistantSpacing I n,
      AreInnerSpacingIsometric Y Y' ∧ Y'.IsEquilateralNormalForm := by
  by_cases hc : Y.CentersCoincide
  · have hYc : Y.IsMaximalCoinciding := ⟨hY, hc⟩
    rcases le_or_gt 2 I with hI2 | hI1
    · exact ⟨Y, AreInnerSpacingIsometric.refl Y, hYc.isEquilateralNormalForm_of_two_le hI2⟩
    · have hIeq : I = 1 := by have := Y.one_le; omega
      subst hIeq
      rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · refine ⟨Y, AreInnerSpacingIsometric.refl Y,
          ⟨hY, 1 / 2, half_mem_Ioo_sqrt_two_div_two_nf, fun i _ hpos ↦ ?_⟩⟩
        have hle := Submodule.finrank_le (Y.classDirection i)
        rw [finrank_euclideanSpace_fin] at hle
        have h0 := (Y.radius_eq_zero_iff_finrank_classDirection_eq_zero i).mpr (by omega)
        linarith
      · obtain ⟨Y', hiso, hY'c, hr0⟩ :=
          hYc.exists_innerSquashStretchIso_radius_eq_of_one hn_pos
            (r := 1 / 2) ⟨by norm_num, by norm_num⟩
        refine ⟨Y', AreInnerSpacingIsometric.of_innerSquashStretchIsomorphic hiso,
          ⟨hY'c.1, 1 / 2, half_mem_Ioo_sqrt_two_div_two_nf, fun i _ _ ↦ ?_⟩⟩
        rwa [Subsingleton.elim i 0]
  · have hYnc : Y.IsMaximalNonCoinciding := ⟨hY, hc⟩
    obtain ⟨Y', hiso, _, _, henf, _⟩ :=
      hYnc.exists_innerSquashStretchIso_outer_radii_eq half_mem_Ioo_sqrt_two_div_two_nf
    exact ⟨Y', AreInnerSpacingIsometric.of_innerSquashStretchIsomorphic hiso, henf⟩

/-- Every maximal equidistant spacing `Y` is spacing-isometric (`AreSpacingIsometric`) to an
equidistant spacing `Y'` in equilateral normal form. -/
theorem IsMaximal.exists_areSpacingIsometric_equilateralNormalForm
    {Y : EquidistantSpacing I n} (hY : Y.IsMaximal) :
    ∃ Y' : EquidistantSpacing I n,
      AreSpacingIsometric Y Y' ∧ Y'.IsEquilateralNormalForm := by
  obtain ⟨Y', hiso, henf⟩ := hY.exists_areInnerSpacingIsometric_equilateralNormalForm
  exact ⟨Y', hiso.to_areSpacingIsometric, henf⟩

end EquidistantSpacing

/-! ### Section 6: Spacing-Isometry Invariance of Equilateral Normal Form Parameters -/

/-- `EquidistantSpacing.zeroDimCount` is invariant under `AreSpacingIsometric`. -/
theorem AreSpacingIsometric.zeroDimCount_eq {I n : ℕ} {Y Y' : EquidistantSpacing I n}
    (h : AreSpacingIsometric Y Y') : Y.zeroDimCount = Y'.zeroDimCount := by
  rw [Y.zeroDimCount_eq_card_radius_eq_zero, Y'.zeroDimCount_eq_card_radius_eq_zero]
  exact h.card_radius_eq_zero

/-- Spacing isometries preserve all combinatorial parameters determining equilateral normal forms:
center coincidence, the number of zero-dimension classes `zeroDimCount`, and the number of
positive-radius classes. -/
theorem AreSpacingIsometric.normalFormInvariants_eq {I n : ℕ} {Y Y' : EquidistantSpacing I n}
    (h : AreSpacingIsometric Y Y') :
    (Y.CentersCoincide ↔ Y'.CentersCoincide) ∧
      Y.zeroDimCount = Y'.zeroDimCount ∧
      #{i : Fin I | 0 < Y.radius i} = #{i : Fin I | 0 < Y'.radius i} :=
  ⟨h.centersCoincide_iff, h.zeroDimCount_eq, h.card_radius_pos⟩

/-- Spacing-isometric equidistant spacings admit identical spacing-isometric equilateral normal
forms. -/
theorem AreSpacingIsometric.equilateralNormalForm_iff {I n : ℕ} {Y Y' : EquidistantSpacing I n}
    (h : AreSpacingIsometric Y Y') (Z : EquidistantSpacing I n) :
    (AreSpacingIsometric Y Z ∧ Z.IsEquilateralNormalForm) ↔
      (AreSpacingIsometric Y' Z ∧ Z.IsEquilateralNormalForm) :=
  ⟨fun ⟨hYZ, hZ⟩ ↦ ⟨h.symm.trans hYZ, hZ⟩, fun ⟨hY'Z, hZ⟩ ↦ ⟨h.trans hY'Z, hZ⟩⟩

/-- Inner-preserving spacing-isometric equidistant spacings admit identical inner-preserving
spacing-isometric equilateral normal forms. -/
theorem AreInnerSpacingIsometric.equilateralNormalForm_iff {I n : ℕ}
    {Y Y' : EquidistantSpacing I n} (h : AreInnerSpacingIsometric Y Y')
    (Z : EquidistantSpacing I n) :
    (AreInnerSpacingIsometric Y Z ∧ Z.IsEquilateralNormalForm) ↔
      (AreInnerSpacingIsometric Y' Z ∧ Z.IsEquilateralNormalForm) :=
  ⟨fun ⟨hYZ, hZ⟩ ↦ ⟨h.symm.trans hYZ, hZ⟩, fun ⟨hY'Z, hZ⟩ ↦ ⟨h.trans hY'Z, hZ⟩⟩

end Papers.arxiv_2602_18440

end
