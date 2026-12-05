module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric L. Grinberg, Mehmet Z. Orhon, "A Wild
   Steiner-Lehmus Chase", arXiv:2601.15591 (v1), https://arxiv.org/abs/2601.15591, DOI:
   https://doi.org/10.1080/00255572.2025.2594896. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_15591.SideBySideChase
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# The Steiner–Lehmus Theorem and Equal-Bisectors Corollary

This module establishes the main theorem of Grinberg and Orhon (`arXiv:2601.15591v1`), Section 3:
in any Euclidean triangle `△ A B C`, if the interior angle at `A` is strictly larger than the
interior angle at `B`, then the internal angle bisector segment from `A` to `BC` is strictly
shorter than the internal angle bisector segment from `B` to `AC` (*"The larger angle has the
smaller bisector"*). As an immediate corollary, a triangle with two equal internal angle
bisectors is isosceles.

## Main declarations

- `Papers.arxiv_2601_15591.steiner_lehmus_bisector_lt`: main theorem (`∠ A B C < ∠ B A C` implies
  `internalBisectorLength A B C < internalBisectorLength B A C`).
- `Papers.arxiv_2601_15591.steiner_lehmus_bisector_lt_of_sbtw`: purely geometric
  (`Sbtw`-characterized) formulation of the main theorem.
- `Papers.arxiv_2601_15591.steiner_lehmus_bisector_lt_iff`: strict monotonicity equivalence.
- `Papers.arxiv_2601_15591.steiner_lehmus_eq_bisectors`: equal internal angle bisectors imply
  equal base angles and equal opposite sides (`dist C A = dist C B`).
- `Papers.arxiv_2601_15591.steiner_lehmus_eq_bisectors_of_sbtw`: purely geometric
  (`Sbtw`-characterized) formulation of the equal-bisectors theorem.
- `Papers.arxiv_2601_15591.triangleInternalBisectorLength`,
  `Papers.arxiv_2601_15591.triangle_steiner_lehmus_bisector_lt`,
  `Papers.arxiv_2601_15591.triangle_steiner_lehmus_eq_bisectors`: formulations on Mathlib's
  `Affine.Triangle ℝ P`.
- `Papers.arxiv_2601_15591.scalene_example_witness`,
  `Papers.arxiv_2601_15591.isosceles_example_witness`: concrete non-vacuity checks on scalene
  and isosceles triangles in `EuclideanSpace ℝ (Fin 2)`.

## Source correspondence

- Compiled source `2023_08_21_steiner_lehmus_-grinberg_orhon.tex`
  (`arXiv:2601.15591v1`), Abstract (line 80), Section 1 (line 92), and Section 3 (`Theorem*`,
  lines 134–141 and 247–255).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_15591

open scoped EuclideanGeometry
open Real

section MainTheorem

variable {V : Type*} {P : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]

private lemma not_collinear_swap_AB {A B C : P} (hABC : ¬Collinear ℝ ({A, B, C} : Set P)) :
    ¬Collinear ℝ ({B, A, C} : Set P) := by
  intro h
  apply hABC
  have hset : ({A, B, C} : Set P) = {B, A, C} := by
    ext x
    simp [or_left_comm]
  rwa [hset]

private lemma not_collinear_swap_BC {A B C : P} (hABC : ¬Collinear ℝ ({A, B, C} : Set P)) :
    ¬Collinear ℝ ({A, C, B} : Set P) := by
  intro h
  apply hABC
  have hset : ({A, B, C} : Set P) = {A, C, B} := by
    ext x
    simp [or_comm]
  rwa [hset]

private lemma isosceles_bisector_length_eq {A B C : P}
    (hABC : ¬Collinear ℝ ({A, B, C} : Set P)) (hang : ∠ B A C = ∠ A B C) :
    internalBisectorLength A B C = internalBisectorLength B A C := by
  have ha : 2 * (∠ A B C / 2) = ∠ A B C := by ring
  have hsin_ne : Real.sin (∠ A B C) ≠ 0 :=
    ne_of_gt (Real.sin_pos_of_pos_of_lt_pi
      (EuclideanGeometry.angle_pos_of_not_collinear hABC)
      (EuclideanGeometry.angle_lt_pi_of_not_collinear hABC))
  have hsin2b : Real.sin (2 * (∠ A B C / 2)) ≠ 0 := by
    rwa [ha]
  have hlos1 := law_of_sines_lower_triangle hABC
  have hlos2 := law_of_sines_lower_triangle (not_collinear_swap_AB hABC)
  have hgamma : ∠ B C A + ∠ A B C / 2 = ∠ A C B + ∠ B A C / 2 := by
    rw [EuclideanGeometry.angle_comm B C A, hang]
  rw [hgamma, dist_comm B A, hang] at hlos2
  rw [hang] at hlos1
  have heq_div :
      Real.sin (2 * (∠ A B C / 2)) / internalBisectorLength A B C =
        Real.sin (2 * (∠ A B C / 2)) / internalBisectorLength B A C :=
    hlos1.symm.trans hlos2
  have hℓ1_ne : internalBisectorLength A B C ≠ 0 :=
    ne_of_gt (internalBisectorLength_pos hABC)
  have hℓ2_ne : internalBisectorLength B A C ≠ 0 :=
    ne_of_gt (internalBisectorLength_pos (not_collinear_swap_AB hABC))
  field_simp [hsin2b, hℓ1_ne, hℓ2_ne] at heq_div
  exact heq_div.symm

/-- **Main Theorem (Grinberg & Orhon, Section 3 — "The larger angle has the smaller bisector").**
Let `△ A B C` be a non-degenerate Euclidean triangle with `∠ B < ∠ A` (`∠ A B C < ∠ B A C`).
Then the internal angle bisector segment from `A` to `BC` is strictly shorter than the internal
angle bisector segment from `B` to `AC`. -/
theorem steiner_lehmus_bisector_lt {A B C : P} (hABC : ¬Collinear ℝ ({A, B, C} : Set P))
    (hlt : ∠ A B C < ∠ B A C) :
    internalBisectorLength A B C < internalBisectorLength B A C :=
  (internalBisectorLength_lt_dist_comparisonPoint hABC hlt).trans
    (dist_comparisonPoint_lt_internalBisectorLength hABC hlt)

/-- Purely geometric (`Sbtw`-characterized) formulation of the Steiner–Lehmus main theorem:
if `F` lies strictly between `B` and `C` with `∠ B A F = ∠ F A C`, `E` lies strictly between `A`
and `C` with `∠ A B E = ∠ E B C`, and `∠ A B C < ∠ B A C`, then `dist A F < dist B E`. -/
theorem steiner_lehmus_bisector_lt_of_sbtw {A B C F E : P}
    (hABC : ¬Collinear ℝ ({A, B, C} : Set P)) (hF : Sbtw ℝ B F C) (hF_ang : ∠ B A F = ∠ F A C)
    (hE : Sbtw ℝ A E C) (hE_ang : ∠ A B E = ∠ E B C) (hlt : ∠ A B C < ∠ B A C) :
    dist A F < dist B E := by
  have hF_eq : F = internalBisectorFoot A B C :=
    eq_internalBisectorFoot_of_sbtw_of_angle_eq hABC hF hF_ang
  have hE_eq : E = internalBisectorFoot B A C :=
    eq_internalBisectorFoot_of_sbtw_of_angle_eq (not_collinear_swap_AB hABC) hE hE_ang
  rw [hF_eq, hE_eq, ← internalBisectorLength_def, ← internalBisectorLength_def]
  exact steiner_lehmus_bisector_lt hABC hlt

/-- Strict monotonicity equivalence between base angles and internal angle bisector lengths. -/
theorem steiner_lehmus_bisector_lt_iff {A B C : P} (hABC : ¬Collinear ℝ ({A, B, C} : Set P)) :
    internalBisectorLength A B C < internalBisectorLength B A C ↔ ∠ A B C < ∠ B A C := by
  refine ⟨fun hlen ↦ ?_, steiner_lehmus_bisector_lt hABC⟩
  rcases lt_trichotomy (∠ A B C) (∠ B A C) with hlt | heq | hgt
  · exact hlt
  · exfalso
    have hlen_eq := isosceles_bisector_length_eq hABC heq.symm
    linarith
  · exfalso
    have hlen_gt := steiner_lehmus_bisector_lt (not_collinear_swap_AB hABC) hgt
    linarith

/-- **Steiner–Lehmus Equal Bisectors Theorem (Abstract & Section 1).**
In any non-degenerate Euclidean triangle `△ A B C`, if the internal angle bisectors from `A` and `B`
have equal length, then `∠ A = ∠ B` and `dist C A = dist C B` (the triangle is isosceles). -/
theorem steiner_lehmus_eq_bisectors {A B C : P} (hABC : ¬Collinear ℝ ({A, B, C} : Set P))
    (heq : internalBisectorLength A B C = internalBisectorLength B A C) :
    ∠ B A C = ∠ A B C ∧ dist C A = dist C B := by
  have hang : ∠ B A C = ∠ A B C := by
    rcases lt_trichotomy (∠ A B C) (∠ B A C) with hlt | heq_ang | hgt
    · exfalso
      have hlen := steiner_lehmus_bisector_lt hABC hlt
      linarith
    · exact heq_ang.symm
    · exfalso
      have hlen := steiner_lehmus_bisector_lt (not_collinear_swap_AB hABC) hgt
      linarith
  have hACB_ne_pi : ∠ A C B ≠ π :=
    ne_of_lt (EuclideanGeometry.angle_lt_pi_of_not_collinear (not_collinear_swap_BC hABC))
  have hang' : ∠ C A B = ∠ C B A := by
    rw [EuclideanGeometry.angle_comm C A B, EuclideanGeometry.angle_comm C B A]
    exact hang
  exact ⟨hang, EuclideanGeometry.dist_eq_of_angle_eq_angle_of_angle_ne_pi hang' hACB_ne_pi⟩

/-- Purely geometric (`Sbtw`-characterized) formulation of the Steiner–Lehmus equal-bisectors
theorem: if `F` lies strictly between `B` and `C` with `∠ B A F = ∠ F A C`, `E` lies strictly
between `A` and `C` with `∠ A B E = ∠ E B C`, and `dist A F = dist B E`, then `∠ B A C = ∠ A B C`
and `dist C A = dist C B`. -/
theorem steiner_lehmus_eq_bisectors_of_sbtw {A B C F E : P}
    (hABC : ¬Collinear ℝ ({A, B, C} : Set P)) (hF : Sbtw ℝ B F C) (hF_ang : ∠ B A F = ∠ F A C)
    (hE : Sbtw ℝ A E C) (hE_ang : ∠ A B E = ∠ E B C) (heq : dist A F = dist B E) :
    ∠ B A C = ∠ A B C ∧ dist C A = dist C B := by
  have hF_eq : F = internalBisectorFoot A B C :=
    eq_internalBisectorFoot_of_sbtw_of_angle_eq hABC hF hF_ang
  have hE_eq : E = internalBisectorFoot B A C :=
    eq_internalBisectorFoot_of_sbtw_of_angle_eq (not_collinear_swap_AB hABC) hE hE_ang
  rw [hF_eq, hE_eq, ← internalBisectorLength_def, ← internalBisectorLength_def] at heq
  exact steiner_lehmus_eq_bisectors hABC heq

/-- Length of the internal angle bisector from vertex `T.points i` to the opposite side
`T.points j`–`T.points k` in a bundled `Affine.Triangle ℝ P`. -/
noncomputable def triangleInternalBisectorLength (T : Affine.Triangle ℝ P) (i j k : Fin 3) : ℝ :=
  internalBisectorLength (T.points i) (T.points j) (T.points k)

/-- Unfolding formula for `triangleInternalBisectorLength`. -/
theorem triangleInternalBisectorLength_def (T : Affine.Triangle ℝ P) (i j k : Fin 3) :
    triangleInternalBisectorLength T i j k =
      internalBisectorLength (T.points i) (T.points j) (T.points k) := by
  rfl

/-- Bundled `Affine.Triangle` version of the main theorem: the larger interior angle has the
shorter internal angle bisector. -/
theorem triangle_steiner_lehmus_bisector_lt (T : Affine.Triangle ℝ P) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hlt : ∠ (T.points i) (T.points j) (T.points k) < ∠ (T.points j) (T.points i) (T.points k)) :
    triangleInternalBisectorLength T i j k < triangleInternalBisectorLength T j i k :=
  steiner_lehmus_bisector_lt
    ((affineIndependent_iff_not_collinear_of_ne hij hik hjk).mp T.independent) hlt

/-- Bundled `Affine.Triangle` version of the Steiner–Lehmus equal-bisectors theorem. -/
theorem triangle_steiner_lehmus_eq_bisectors (T : Affine.Triangle ℝ P) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (heq : triangleInternalBisectorLength T i j k = triangleInternalBisectorLength T j i k) :
    ∠ (T.points j) (T.points i) (T.points k) = ∠ (T.points i) (T.points j) (T.points k) ∧
      dist (T.points k) (T.points i) = dist (T.points k) (T.points j) :=
  steiner_lehmus_eq_bisectors
    ((affineIndependent_iff_not_collinear_of_ne hij hik hjk).mp T.independent) heq

end MainTheorem

section NonVacuityCheck

private lemma dist_pi2 (x₁ y₁ x₂ y₂ : ℝ) :
    dist (!₂[x₁, y₁] : EuclideanSpace ℝ (Fin 2)) !₂[x₂, y₂] =
      √((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

private lemma not_collinear_scalene_pi2 :
    ¬Collinear ℝ
      ({(!₂[(0 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)), !₂[4, 0], !₂[1, 2]} :
        Set (EuclideanSpace ℝ (Fin 2))) := by
  let pts : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
    ![!₂[(0 : ℝ), 0], !₂[4, 0], !₂[1, 2]]
  have hind : AffineIndependent ℝ pts := by
    rw [affineIndependent_iff_of_fintype]
    intro w hsum hcomb i
    rw [Fin.sum_univ_three] at hsum
    rw [Finset.univ.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero w pts
      (by rw [Fin.sum_univ_three]; exact hsum) (0 : EuclideanSpace ℝ (Fin 2)),
      Finset.weightedVSubOfPoint_apply, Fin.sum_univ_three] at hcomb
    have h0 : (w 0 • (pts 0 -ᵥ 0) + w 1 • (pts 1 -ᵥ 0) + w 2 • (pts 2 -ᵥ 0)).ofLp 0 = 0 := by
      rw [hcomb]
      rfl
    have h1 : (w 0 • (pts 0 -ᵥ 0) + w 1 • (pts 1 -ᵥ 0) + w 2 • (pts 2 -ᵥ 0)).ofLp 1 = 0 := by
      rw [hcomb]
      rfl
    simp only [pts, vsub_eq_sub, sub_zero, Matrix.cons_val, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul] at h0 h1
    fin_cases i <;> dsimp <;> linarith
  exact affineIndependent_iff_not_collinear_set.mp hind

/-- Concrete intended-domain sanity check: on the non-isosceles scalene triangle in
`EuclideanSpace ℝ (Fin 2)` with vertices `A = (0, 0)`, `B = (4, 0)`, `C = (1, 2)`, the points are
non-collinear, `∠ B < ∠ A`, and the internal bisector from `A` is strictly shorter than that
from `B`. -/
theorem scalene_example_witness :
    let A : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
    let B : EuclideanSpace ℝ (Fin 2) := !₂[4, 0]
    let C : EuclideanSpace ℝ (Fin 2) := !₂[1, 2]
    ¬Collinear ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))) ∧
      ∠ A B C < ∠ B A C ∧
      internalBisectorLength A B C < internalBisectorLength B A C := by
  intro A B C
  have hABC : ¬Collinear ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))) :=
    not_collinear_scalene_pi2
  have hdCA : dist C A = √5 := by
    change dist (!₂[(1 : ℝ), 2] : EuclideanSpace ℝ (Fin 2)) !₂[0, 0] = √5
    rw [dist_pi2]
    norm_num
  have hdCB : dist C B = √13 := by
    change dist (!₂[(1 : ℝ), 2] : EuclideanSpace ℝ (Fin 2)) !₂[4, 0] = √13
    rw [dist_pi2]
    norm_num
  have hang : ∠ A B C < ∠ B A C := by
    have hCAB : ¬Collinear ℝ ({C, A, B} : Set (EuclideanSpace ℝ (Fin 2))) := by
      intro h
      apply hABC
      have hset : ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))) = {C, A, B} := by
        ext x
        simp [or_left_comm, or_comm]
      rwa [hset]
    rw [EuclideanGeometry.angle_comm A B C, EuclideanGeometry.angle_comm B A C,
      EuclideanGeometry.angle_lt_iff_dist_lt hCAB, hdCA, hdCB]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact ⟨hABC, hang, steiner_lehmus_bisector_lt hABC hang⟩

private lemma not_collinear_isosceles_pi2 :
    ¬Collinear ℝ
      ({(!₂[(0 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)), !₂[2, 0], !₂[1, 2]} :
        Set (EuclideanSpace ℝ (Fin 2))) := by
  let pts : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
    ![!₂[(0 : ℝ), 0], !₂[2, 0], !₂[1, 2]]
  have hind : AffineIndependent ℝ pts := by
    rw [affineIndependent_iff_of_fintype]
    intro w hsum hcomb i
    rw [Fin.sum_univ_three] at hsum
    rw [Finset.univ.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero w pts
      (by rw [Fin.sum_univ_three]; exact hsum) (0 : EuclideanSpace ℝ (Fin 2)),
      Finset.weightedVSubOfPoint_apply, Fin.sum_univ_three] at hcomb
    have h0 : (w 0 • (pts 0 -ᵥ 0) + w 1 • (pts 1 -ᵥ 0) + w 2 • (pts 2 -ᵥ 0)).ofLp 0 = 0 := by
      rw [hcomb]
      rfl
    have h1 : (w 0 • (pts 0 -ᵥ 0) + w 1 • (pts 1 -ᵥ 0) + w 2 • (pts 2 -ᵥ 0)).ofLp 1 = 0 := by
      rw [hcomb]
      rfl
    simp only [pts, vsub_eq_sub, sub_zero, Matrix.cons_val, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul] at h0 h1
    fin_cases i <;> dsimp <;> linarith
  exact affineIndependent_iff_not_collinear_set.mp hind

/-- Concrete intended-domain sanity check: on the isosceles triangle in `EuclideanSpace ℝ (Fin 2)`
with vertices `A = (0, 0)`, `B = (2, 0)`, `C = (1, 2)`, the points are non-collinear, the two
internal angle bisectors have equal length, `∠ B A C = ∠ A B C`, and `dist C A = dist C B`. -/
theorem isosceles_example_witness :
    let A : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
    let B : EuclideanSpace ℝ (Fin 2) := !₂[2, 0]
    let C : EuclideanSpace ℝ (Fin 2) := !₂[1, 2]
    ¬Collinear ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))) ∧
      internalBisectorLength A B C = internalBisectorLength B A C ∧
      ∠ B A C = ∠ A B C ∧ dist C A = dist C B := by
  intro A B C
  have hABC : ¬Collinear ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))) :=
    not_collinear_isosceles_pi2
  have hdCA : dist C A = √5 := by
    change dist (!₂[(1 : ℝ), 2] : EuclideanSpace ℝ (Fin 2)) !₂[0, 0] = √5
    rw [dist_pi2]
    norm_num
  have hdCB : dist C B = √5 := by
    change dist (!₂[(1 : ℝ), 2] : EuclideanSpace ℝ (Fin 2)) !₂[2, 0] = √5
    rw [dist_pi2]
    norm_num
  have hd : dist C A = dist C B := hdCA.trans hdCB.symm
  have hang : ∠ B A C = ∠ A B C := by
    rw [EuclideanGeometry.angle_comm B A C, EuclideanGeometry.angle_comm A B C]
    exact EuclideanGeometry.angle_eq_angle_of_dist_eq hd
  exact ⟨hABC, isosceles_bisector_length_eq hABC hang, hang, hd⟩

end NonVacuityCheck

end Papers.arxiv_2601_15591
