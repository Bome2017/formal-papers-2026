module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saikat Roy, "Polyhedral norms and smooth
   Hahn-Banach extension", arXiv:2606.03701, https://arxiv.org/abs/2606.03701, DOI:
   https://doi.org/10.1090/proc/17812. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PolyhedralBanach.SmoothPoint

/-!
# Preliminaries for Smooth Hahn--Banach Extensions in Polyhedral Spaces

Formalization of the foundational results recalled in Sections 1 and 2 of Saikat Roy,
*Polyhedral norms and smooth Hahn--Banach extension* (`arXiv:2606.03701`,
`Manuscript.tex`), together with the compiling counterexample for
Lemma 2.3 (`\label{smooth}`). Underlying general theory is reused directly from
`PaperLib.Analysis.PolyhedralBanach.SmoothPoint` and
`PaperLib.Analysis.PolyhedralBanach.UnitBall`.

## Main declarations

- `Papers.arxiv_2606_03701.singer_extreme_extension`: Singer's extreme Hahn--Banach extension
  theorem for real and complex normed spaces.
- `Papers.arxiv_2606_03701.relint_face_eq_pos_convex_combo_finset` and
  `Papers.arxiv_2606_03701.relint_face_eq_pos_convex_combo`: Rockafellar's strictly positive
  convex-combination description of the relative interior of a face of the unit ball of a
  polyhedral space (in enumeration-free `Finset` form and `Fin n`-enumerated form).
- `Papers.arxiv_2606_03701.isFacet_closedBall_iff_existsUnique_absNormAttainmentSet`: facet
  characterization via absolute norm-attainment sets of extreme points of the dual closed unit ball
  (for nontrivial finite-dimensional polyhedral spaces).
- `Papers.arxiv_2606_03701.mem_smoothPoints_dual_iff_absNormAttainmentSet_singleton` and
  `Papers.arxiv_2606_03701.mem_smoothPoints_dual_iff_norm_eq_one_and_singleton`:
  characterizations of smooth points of the dual unit sphere of a finite-dimensional real Banach
  space via singleton absolute norm-attainment sets.
- `Papers.arxiv_2606_03701.erratum_lemma_smooth_fails_without_unit_norm`: compiling disproof
  showing that `‖f‖ = 1` cannot be omitted in Lemma 2.3 (witnessed by `f = 2 • id` on `ℝ`).
- `Papers.arxiv_2606_03701.sphere_eq_setOf_sSup_abs_extremePoints_dual`: supremum
  characterization of the unit sphere of a finite-dimensional polyhedral space over dual extreme
  points.
- `Papers.arxiv_2606_03701.mem_smoothPoints_iff_exists_isFacet_relint`: characterization of
  smooth points of a finite-dimensional polyhedral space as relative-interior points of facets of
  the closed unit ball.

## Source correspondence

- Specification file: `Manuscript.tex` (Sections 1–2, lines 76–165).
- `\label{Thm: Singer}` (Theorem 1.1, lines 85–87): `singer_extreme_extension`.
- `\label{prop:smooth}` (Proposition 2.1, lines 129–135):
  `relint_face_eq_pos_convex_combo_finset` and `relint_face_eq_pos_convex_combo`.
- Proposition 2.2 (lines 142–144): `isFacet_closedBall_iff_existsUnique_absNormAttainmentSet`.
- Smooth points and facet relative interiors (line 146):
  `mem_smoothPoints_iff_exists_isFacet_relint`.
- `\label{smooth}` (Lemma 2.3, lines 148–150):
  `mem_smoothPoints_dual_iff_absNormAttainmentSet_singleton` (with
  `f ∈ Metric.sphere (0 : StrongDual ℝ Z) 1`),
  `mem_smoothPoints_dual_iff_norm_eq_one_and_singleton`, and
  `erratum_lemma_smooth_fails_without_unit_norm`.
- Dual polyhedrality and Krein--Milman dual ball representation (lines 156–159): reused from
  `NormedSpace.IsPolyhedral.dual` and `NormedSpace.IsPolyhedral.convexHull_extremePoints_closedBall`
  in `PaperLib.Analysis.PolyhedralBanach.UnitBall`.
- `\label{unit sphere}` (Equation (2.1), lines 161–163):
  `sphere_eq_setOf_sSup_abs_extremePoints_dual`.
-/

public section

namespace Papers.arxiv_2606_03701

/-! ### Singer's extreme extension theorem -/

/-- Every real extreme point of the dual closed unit ball of a subspace `Y` of a real or complex
normed space `Z` extends to a real extreme point of the dual closed unit ball of `Z`. -/
theorem singer_extreme_extension {𝕜 Z : Type*} [RCLike 𝕜] [NormedAddCommGroup Z]
    [NormedSpace 𝕜 Z] (Y : Submodule 𝕜 Z) {f : StrongDual 𝕜 Y}
    (hf : f ∈ (Metric.closedBall (0 : StrongDual 𝕜 Y) 1).extremePoints ℝ) :
    ∃ g ∈ (Metric.closedBall (0 : StrongDual 𝕜 Z) 1).extremePoints ℝ,
      g.comp Y.subtypeL = f :=
  StrongDual.exists_extremePoints_extension Y hf

/-! ### Faces, facets, relative interiors, and unit-sphere characterization -/

/-- In a finite-dimensional polyhedral real Banach space `X`, the relative interior of a face `F`
of the closed unit ball consists precisely of all strictly positive convex combinations of the
finite set of extreme points of `F`. -/
theorem relint_face_eq_pos_convex_combo_finset {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] (hX : NormedSpace.IsPolyhedral X) {F : Set X}
    (hF : Convex.IsFace (Metric.closedBall (0 : X) 1) F) :
    intrinsicInterior ℝ F =
      {x : X | ∃ w : X → ℝ,
        (∀ v ∈ (hX.isPolytope_closedBall.of_isFace hF).extremePoints_finite.toFinset, 0 < w v) ∧
        (∑ v ∈ (hX.isPolytope_closedBall.of_isFace hF).extremePoints_finite.toFinset, w v = 1) ∧
        ∑ v ∈ (hX.isPolytope_closedBall.of_isFace hF).extremePoints_finite.toFinset,
          w v • v = x} := by
  ext x
  exact (hX.isPolytope_closedBall.of_isFace hF).mem_intrinsicInterior_iff_exists_pos_combo

/-- In a finite-dimensional polyhedral real Banach space `X`, the relative interior of a face `F`
of the closed unit ball whose extreme points are enumerated injectively by `v : Fin n → X` consists
precisely of all strictly positive convex combinations of `v 0, …, v (n - 1)`. -/
theorem relint_face_eq_pos_convex_combo {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] (hX : NormedSpace.IsPolyhedral X) {F : Set X}
    (hF : Convex.IsFace (Metric.closedBall (0 : X) 1) F) {n : ℕ} {v : Fin n → X}
    (hv_inj : Function.Injective v) (hv_range : F.extremePoints ℝ = Set.range v) :
    intrinsicInterior ℝ F =
      {x : X | ∃ w : Fin n → ℝ, (∀ k, 0 < w k) ∧ ∑ k, w k = 1 ∧ ∑ k, w k • v k = x} := by
  ext x
  exact (hX.isPolytope_closedBall.of_isFace hF).mem_intrinsicInterior_iff_exists_fin_pos_combo
    hv_inj hv_range

/-- In a nontrivial finite-dimensional polyhedral real Banach space `X`, a subset `F` is a facet of
the closed unit ball if and only if `F` is the absolute norm-attainment set of a unique extreme
point of the dual closed unit ball. -/
theorem isFacet_closedBall_iff_existsUnique_absNormAttainmentSet {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [Nontrivial X]
    (hX : NormedSpace.IsPolyhedral X) {F : Set X} :
    Convex.IsFacet (Metric.closedBall (0 : X) 1) F ↔
      ∃! f : StrongDual ℝ X,
        f ∈ (Metric.closedBall (0 : StrongDual ℝ X) 1).extremePoints ℝ ∧
          F = f.absNormAttainmentSet :=
  hX.isFacet_iff_existsUnique_absNormAttainmentSet

/-- In a finite-dimensional polyhedral real Banach space `X`, a point `x` is a smooth point of the
unit sphere if and only if `x` lies in the relative interior of some facet of the closed unit
ball. -/
theorem mem_smoothPoints_iff_exists_isFacet_relint {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X] (hX : NormedSpace.IsPolyhedral X) {x : X} :
    x ∈ NormedSpace.smoothPoints X ↔
      ∃ F : Set X, Convex.IsFacet (Metric.closedBall (0 : X) 1) F ∧
        x ∈ intrinsicInterior ℝ F := by
  by_cases hnt : Nontrivial X
  · exact hX.mem_smoothPoints_iff_exists_isFacet_intrinsicInterior
  · rw [not_nontrivial_iff_subsingleton] at hnt
    refine ⟨fun hx ↦ ?_, ?_⟩
    · have hx1 : ‖x‖ = 1 := (NormedSpace.mem_smoothPoints_iff.mp hx).1
      rw [Subsingleton.elim x 0, norm_zero] at hx1
      norm_num at hx1
    · rintro ⟨F, hF, _⟩
      obtain ⟨y, hyF⟩ := hF.2.1
      have hy0 : y = 0 := Subsingleton.elim y 0
      exact False.elim <| hF.2.2.1 (Set.Subset.antisymm hF.1.subset fun z _ ↦ by
        have hz0 : z = 0 := Subsingleton.elim z 0
        rwa [hz0, ← hy0])

/-- In a finite-dimensional polyhedral real Banach space `X`, the unit sphere consists precisely of
those vectors whose supremum of `|f x|` over all extreme points `f` of the dual closed unit ball
equals `1`. -/
theorem sphere_eq_setOf_sSup_abs_extremePoints_dual {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X] (hX : NormedSpace.IsPolyhedral X) :
    Metric.sphere (0 : X) 1 =
      {x : X | sSup ((fun f : StrongDual ℝ X ↦ |f x|) ''
        (Metric.closedBall (0 : StrongDual ℝ X) 1).extremePoints ℝ) = 1} := by
  ext x
  exact hX.mem_sphere_iff_sSup_extremePoints_dual

/-! ### Smoothness in finite-dimensional dual spaces -/

/-- A unit functional `f` on a finite-dimensional real normed space `Z` is a smooth point of the
dual unit sphere if and only if its absolute norm-attainment set is a singleton on the unit sphere
of `Z`. -/
theorem mem_smoothPoints_dual_iff_absNormAttainmentSet_singleton {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] {f : StrongDual ℝ Z}
    (hf : f ∈ Metric.sphere (0 : StrongDual ℝ Z) 1) :
    f ∈ NormedSpace.smoothPoints (StrongDual ℝ Z) ↔
      ∃ z₀ ∈ Metric.sphere (0 : Z) 1, f.absNormAttainmentSet = {z₀} :=
  NormedSpace.mem_smoothPoints_strongDual_iff_exists_absNormAttainmentSet_eq_singleton
    (mem_sphere_zero_iff_norm.mp hf)

/-- An unnormalized functional `f` on a finite-dimensional real normed space `Z` is a smooth point
of the dual unit sphere if and only if `‖f‖ = 1` and its absolute norm-attainment set is a
singleton on the unit sphere of `Z`. -/
theorem mem_smoothPoints_dual_iff_norm_eq_one_and_singleton {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] {f : StrongDual ℝ Z} :
    f ∈ NormedSpace.smoothPoints (StrongDual ℝ Z) ↔
      ‖f‖ = 1 ∧ ∃ z₀ ∈ Metric.sphere (0 : Z) 1, f.absNormAttainmentSet = {z₀} :=
  NormedSpace.mem_smoothPoints_strongDual_iff

/-- Counterexample showing that unit-norm normalization cannot be omitted in the dual smooth-point
characterization: on `ℝ`, the functional `2 • id` attains its absolute norm uniquely at `1 ∈ S_ℝ`,
yet fails to lie in `NormedSpace.smoothPoints (StrongDual ℝ ℝ)` because its norm is `2 ≠ 1`. -/
theorem erratum_lemma_smooth_fails_without_unit_norm :
    (1 : ℝ) ∈ Metric.sphere (0 : ℝ) 1 ∧
      StrongDual.absNormAttainmentSet ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) = {1} ∧
      ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ : StrongDual ℝ ℝ) ∉
        NormedSpace.smoothPoints (StrongDual ℝ ℝ) := by
  let f : StrongDual ℝ ℝ := (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  have hnorm : ‖f‖ = 2 := by
    change ‖(2 : ℝ) • ContinuousLinearMap.id ℝ ℝ‖ = 2
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), ContinuousLinearMap.norm_id, mul_one]
  refine ⟨by simp, ?_, fun h ↦ ?_⟩
  · ext x
    simp only [StrongDual.mem_absNormAttainmentSet_iff, hnorm, smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul, Real.norm_eq_abs, Set.mem_singleton_iff, f]
    constructor
    · rintro ⟨_, hx⟩; linarith
    · rintro rfl; norm_num
  · have h1 : ‖f‖ = 1 := (NormedSpace.mem_smoothPoints_iff.mp h).1
    linarith

end Papers.arxiv_2606_03701
