module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Triloki Nath and Manohar Choudhary, "Minimal Perimeter Triangle in Nonconvex Quadrangle:
Generalized Fagnano Problem", arXiv:2601.11552, https://arxiv.org/abs/2601.11552. Original paper
copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2601_11552/README.md. -/

public import Papers.arxiv_2601_11552.QuadrangleDefs

import Mathlib.Geometry.Euclidean.Triangle

/-!
# Auxiliary Triangles and Quadrangle Geometry (`arXiv:2601.11552`)

Geometric constructions and existence/acuteness/admissibility theorems for the two auxiliary
triangles arising in the generalized Fagnano problem on a nonconvex acute quadrangle `ABCD`:

* **Perpendicular through `C` to `AC`**: `perpOnRayAB` and `perpOnRayAD`, orthogonality and
  uniqueness on lines `AB` and `AD`, angular existence conditions (`\eqref{existence}`), and
  non-simultaneous failure (`exists_perpOnRay_sbtw`).
* **Case (A) auxiliary triangle `△AMN`**: collinearity `Sbtw ℝ M C N`, acuteness
  `IsAcuteTriangle A M N`, orthic foot identification `orthicFoot A M N = C`, and generalized
  Fagnano admissibility `caseA_orthic_isAdmissible`.
* **Case (B) auxiliary triangle `△ABW`**: unique intersection `extBCtoAD` of ray `BC` with segment
  `AD`, strict order `Sbtw ℝ A N W` when `M` misses `AB`, acuteness `IsAcuteTriangle A B W`,
  altitude foot containment `Sbtw ℝ B (orthicFoot A B W) C`, and generalized Fagnano admissibility
  `caseB_orthic_isAdmissible`.

## Main declarations

* `Papers.arxiv_2601_11552.perpOnRayAB`, `Papers.arxiv_2601_11552.perpOnRayAD`:
  intersections of the line through `C` perpendicular to `AC` with lines `AB` and `AD`.
* `Papers.arxiv_2601_11552.perpOnRayAB_wbtw_iff`, `perpOnRayAB_wbtw_iff_angle_bca`,
  `perpOnRayAB_sbtw_iff`, `perpOnRayAD_wbtw_iff`, `perpOnRayAD_wbtw_iff_angle_dca`,
  `perpOnRayAD_sbtw_iff`, `exists_perpOnRay_sbtw`: characterization of when the perpendicular meets
  segments `AB` and `AD`, and proof that it strictly meets at least one.
* `Papers.arxiv_2601_11552.caseA_sbtw_M_C_N`, `caseA_isAcuteTriangle`, `caseA_orthicFoot_eq_C`,
  `caseA_orthic_isAdmissible`: structural properties of `△AMN` in Case (A).
* `Papers.arxiv_2601_11552.existsUnique_extBCtoAD`, `Papers.arxiv_2601_11552.extBCtoAD`,
  `extBCtoAD_sbtw_ad`, `extBCtoAD_sbtw_bc`, `extBCtoAD_sbtw_N_W`, `caseB_isAcuteTriangle`,
  `caseB_orthicFoot_sbtw_BC`, `caseB_orthic_isAdmissible`: existence, uniqueness, and Case (B)
  properties of `△ABW`.

## Source correspondence

Formalizes the geometric constructions, angular existence criteria, and auxiliary-triangle lemmas
of `FNC_Final_Draft.tex` (Section 4, Theorem `\label{maintheorem}`,
Equation `\eqref{existence}`, Case (A) lines 181, 290, 330, 339, and Case (B) lines 183, 445-456):
* Perpendicular to `AC` through `C` and `\eqref{existence}`: `perpOnRayAB`, `perpOnRayAD`,
  `perpOnRayAB_wbtw_iff`, `perpOnRayAD_wbtw_iff`, `exists_perpOnRay_sbtw`.
* Auxiliary triangle `△AMN` (Case (A)): `caseA_sbtw_M_C_N`, `caseA_isAcuteTriangle`,
  `caseA_orthicFoot_eq_C`, `caseA_orthic_isAdmissible`.
* Auxiliary triangle `△ABW` (Case (B)): `existsUnique_extBCtoAD`, `extBCtoAD`,
  `extBCtoAD_sbtw_N_W`, `caseB_isAcuteTriangle`, `caseB_orthicFoot_sbtw_BC`,
  `caseB_orthic_isAdmissible`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_11552

open EuclideanGeometry
open scoped Real EuclideanGeometry RealInnerProductSpace

section QuadrangleGeometry

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-! ### Private Helpers -/

private lemma angle_lt_pi_div_two_iff_inner_pos (A B C : P) :
    ∠ A B C < π / 2 ↔ 0 < ⟪A -ᵥ B, C -ᵥ B⟫ := by
  rw [angle, ← not_le, ← not_le, InnerProductGeometry.inner_nonpos_iff_pi_div_two_le_angle]

private lemma pi_div_two_le_angle_iff_inner_nonpos (A B C : P) :
    π / 2 ≤ ∠ A B C ↔ ⟪A -ᵥ B, C -ᵥ B⟫ ≤ 0 := by
  rw [angle, InnerProductGeometry.inner_nonpos_iff_pi_div_two_le_angle]

private lemma pi_div_two_lt_angle_iff_inner_neg (A B C : P) :
    π / 2 < ∠ A B C ↔ ⟪A -ᵥ B, C -ᵥ B⟫ < 0 := by
  rw [angle, InnerProductGeometry.inner_neg_iff_pi_div_two_lt_angle]

private lemma eq_zero_of_smul_vsub_add_smul_vsub {A B D : P}
    (h : AffineIndependent ℝ ![A, B, D]) {c₁ c₂ : ℝ}
    (hc : c₁ • (B -ᵥ A) + c₂ • (D -ᵥ A) = 0) : c₁ = 0 ∧ c₂ = 0 := by
  let w : Fin 3 → ℝ := ![-(c₁ + c₂), c₁, c₂]
  have hwsum : ∑ i : Fin 3, w i = 0 := by simp [w, Fin.sum_univ_three]
  have hcomb : Finset.univ.weightedVSub ![A, B, D] w = 0 := by
    rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hwsum A,
      Finset.weightedVSubOfPoint_apply, Fin.sum_univ_three]
    simpa [w] using hc
  have h0 := h Finset.univ w hwsum hcomb
  exact ⟨h0 1 (Finset.mem_univ _), h0 2 (Finset.mem_univ _)⟩

private lemma mem_line_iff_exists_lineMap {A B M : P} :
    M ∈ line[ℝ, A, B] ↔ ∃ r : ℝ, M = AffineMap.lineMap A B r := by
  constructor
  · intro hM
    have hdir : M -ᵥ A ∈ (line[ℝ, A, B] : AffineSubspace ℝ P).direction :=
      AffineSubspace.vsub_mem_direction hM (left_mem_affineSpan_pair ℝ A B)
    rw [_root_.direction_affineSpan, Set.pair_comm, vectorSpan_pair,
      Submodule.mem_span_singleton] at hdir
    rcases hdir with ⟨r, hr⟩
    refine ⟨r, ?_⟩
    rw [AffineMap.lineMap_apply, hr, vsub_vadd]
  · rintro ⟨r, rfl⟩
    exact AffineMap.lineMap_mem_affineSpan_pair _ _ _

private lemma exists_pos_smul_of_sameRay_ne_zero {u v : V}
    (h : SameRay ℝ u v) (hu : u ≠ 0) (hv : v ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ r • u = v :=
  (exists_pos_left_iff_sameRay hu hv).mpr h

/-! ### Perpendicular Through `C` to `AC` on Rays `AB` and `AD` -/

/-- Intersection of the line through `C` perpendicular to `AC` with line `AB`, parameterized on
`AffineMap.lineMap A B`. -/
noncomputable def perpOnRayAB (A B C : P) : P :=
  AffineMap.lineMap A B (‖C -ᵥ A‖ ^ 2 / ⟪B -ᵥ A, C -ᵥ A⟫)

/-- Definitional unfolding of `perpOnRayAB`. -/
theorem perpOnRayAB_def (A B C : P) :
    perpOnRayAB A B C = AffineMap.lineMap A B (‖C -ᵥ A‖ ^ 2 / ⟪B -ᵥ A, C -ᵥ A⟫) := by
  rfl

/-- Intersection of the line through `C` perpendicular to `AC` with line `AD`, parameterized on
`AffineMap.lineMap A D`. -/
noncomputable def perpOnRayAD (A D C : P) : P :=
  AffineMap.lineMap A D (‖C -ᵥ A‖ ^ 2 / ⟪D -ᵥ A, C -ᵥ A⟫)

/-- Definitional unfolding of `perpOnRayAD`. -/
theorem perpOnRayAD_def (A D C : P) :
    perpOnRayAD A D C = AffineMap.lineMap A D (‖C -ᵥ A‖ ^ 2 / ⟪D -ᵥ A, C -ᵥ A⟫) := by
  rfl

private lemma perpOnRayAD_eq (A D C : P) : perpOnRayAD A D C = perpOnRayAB A D C := by
  rw [perpOnRayAD_def, perpOnRayAB_def]

/-- In a nonconvex acute quadrangle `ABCD`, `0 < ⟪B -ᵥ A, C -ᵥ A⟫`. -/
theorem IsNonconvexAcuteQuadrangle.inner_ab_ac_pos {A B C D : P}
    (h : IsNonconvexAcuteQuadrangle A B C D) : 0 < ⟪B -ᵥ A, C -ᵥ A⟫ :=
  (angle_lt_pi_div_two_iff_inner_pos B A C).mp h.angle_bac_lt_pi_div_two

/-- In a nonconvex acute quadrangle `ABCD`, `0 < ⟪D -ᵥ A, C -ᵥ A⟫`. -/
theorem IsNonconvexAcuteQuadrangle.inner_ad_ac_pos {A B C D : P}
    (h : IsNonconvexAcuteQuadrangle A B C D) : 0 < ⟪D -ᵥ A, C -ᵥ A⟫ :=
  h.symm.inner_ab_ac_pos

/-- In a nonconvex acute quadrangle `ABCD`, `0 < ⟪B -ᵥ A, D -ᵥ A⟫`. -/
theorem IsNonconvexAcuteQuadrangle.inner_ab_ad_pos {A B C D : P}
    (h : IsNonconvexAcuteQuadrangle A B C D) : 0 < ⟪B -ᵥ A, D -ᵥ A⟫ :=
  (angle_lt_pi_div_two_iff_inner_pos B A D).mp h.angle_bad_lt

/-- `perpOnRayAB A B C` lies on the line `line[ℝ, A, B]`. -/
theorem perpOnRayAB_mem_line (A B C : P) : perpOnRayAB A B C ∈ line[ℝ, A, B] := by
  rw [perpOnRayAB_def]
  exact AffineMap.lineMap_mem_affineSpan_pair _ _ _

/-- `perpOnRayAD A D C` lies on the line `line[ℝ, A, D]`. -/
theorem perpOnRayAD_mem_line (A D C : P) : perpOnRayAD A D C ∈ line[ℝ, A, D] := by
  rw [perpOnRayAD_eq]
  exact perpOnRayAB_mem_line A D C

/-- When `⟪B -ᵥ A, C -ᵥ A⟫ ≠ 0`, `perpOnRayAB A B C -ᵥ C` is orthogonal to `C -ᵥ A`. -/
theorem inner_perpOnRayAB_vsub_eq_zero_of_ne_zero {A B C : P} (hne : ⟪B -ᵥ A, C -ᵥ A⟫ ≠ 0) :
    ⟪perpOnRayAB A B C -ᵥ C, C -ᵥ A⟫ = 0 := by
  rw [perpOnRayAB_def, AffineMap.lineMap_apply, vadd_vsub_assoc,
    ← neg_vsub_eq_vsub_rev C A, inner_add_left, inner_neg_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hne, add_neg_cancel]

/-- In a nonconvex acute quadrangle `ABCD`, `perpOnRayAB A B C -ᵥ C` is orthogonal to `C -ᵥ A`. -/
theorem IsNonconvexAcuteQuadrangle.inner_perpOnRayAB_vsub_eq_zero {A B C D : P}
    (h : IsNonconvexAcuteQuadrangle A B C D) :
    ⟪perpOnRayAB A B C -ᵥ C, C -ᵥ A⟫ = 0 :=
  inner_perpOnRayAB_vsub_eq_zero_of_ne_zero h.inner_ab_ac_pos.ne'

/-- In a nonconvex acute quadrangle `ABCD`, `perpOnRayAD A D C -ᵥ C` is orthogonal to `C -ᵥ A`. -/
theorem IsNonconvexAcuteQuadrangle.inner_perpOnRayAD_vsub_eq_zero {A B C D : P}
    (h : IsNonconvexAcuteQuadrangle A B C D) :
    ⟪perpOnRayAD A D C -ᵥ C, C -ᵥ A⟫ = 0 := by
  rw [perpOnRayAD_eq]
  exact h.symm.inner_perpOnRayAB_vsub_eq_zero

/-- Uniqueness on `line[ℝ, A, B]`: when `⟪B -ᵥ A, C -ᵥ A⟫ ≠ 0`, any `M ∈ line[ℝ, A, B]` with
`⟪M -ᵥ C, C -ᵥ A⟫ = 0` equals `perpOnRayAB A B C`. -/
theorem eq_perpOnRayAB_of_mem_line {A B C M : P} (hM : M ∈ line[ℝ, A, B])
    (horth : ⟪M -ᵥ C, C -ᵥ A⟫ = 0) (hne : ⟪B -ᵥ A, C -ᵥ A⟫ ≠ 0) :
    M = perpOnRayAB A B C := by
  rcases mem_line_iff_exists_lineMap.mp hM with ⟨r, rfl⟩
  rw [AffineMap.lineMap_apply, vadd_vsub_assoc, ← neg_vsub_eq_vsub_rev C A,
    inner_add_left, inner_neg_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    add_neg_eq_zero] at horth
  have hr : r = ‖C -ᵥ A‖ ^ 2 / ⟪B -ᵥ A, C -ᵥ A⟫ := (eq_div_iff hne).mpr horth
  rw [perpOnRayAB_def, hr, AffineMap.lineMap_apply]

/-- In a nonconvex acute quadrangle `ABCD`, any `M ∈ line[ℝ, A, B]` with `⟪M -ᵥ C, C -ᵥ A⟫ = 0`
equals `perpOnRayAB A B C`. -/
theorem IsNonconvexAcuteQuadrangle.eq_perpOnRayAB {A B C D M : P}
    (h : IsNonconvexAcuteQuadrangle A B C D) (hM : M ∈ line[ℝ, A, B])
    (horth : ⟪M -ᵥ C, C -ᵥ A⟫ = 0) :
    M = perpOnRayAB A B C :=
  eq_perpOnRayAB_of_mem_line hM horth h.inner_ab_ac_pos.ne'

/-- In a nonconvex acute quadrangle `ABCD`, any `N ∈ line[ℝ, A, D]` with `⟪N -ᵥ C, C -ᵥ A⟫ = 0`
equals `perpOnRayAD A D C`. -/
theorem IsNonconvexAcuteQuadrangle.eq_perpOnRayAD {A B C D N : P}
    (h : IsNonconvexAcuteQuadrangle A B C D) (hN : N ∈ line[ℝ, A, D])
    (horth : ⟪N -ᵥ C, C -ᵥ A⟫ = 0) :
    N = perpOnRayAD A D C := by
  rw [perpOnRayAD_eq]
  exact h.symm.eq_perpOnRayAB hN horth

private lemma one_sub_perp_ratio {A B C : P} (hne : ⟪B -ᵥ A, C -ᵥ A⟫ ≠ 0) :
    1 - ‖C -ᵥ A‖ ^ 2 / ⟪B -ᵥ A, C -ᵥ A⟫ = ⟪B -ᵥ C, C -ᵥ A⟫ / ⟪B -ᵥ A, C -ᵥ A⟫ := by
  have hnum : ⟪B -ᵥ C, C -ᵥ A⟫ = ⟪B -ᵥ A, C -ᵥ A⟫ - ‖C -ᵥ A‖ ^ 2 := by
    rw [show B -ᵥ C = (B -ᵥ A) - (C -ᵥ A) from (vsub_sub_vsub_cancel_right B C A).symm,
      inner_sub_left, real_inner_self_eq_norm_sq]
  rw [hnum, sub_div, div_self hne]

/-- Characterization of `Wbtw ℝ A (perpOnRayAB A B C) B` by `0 ≤ ⟪B -ᵥ C, C -ᵥ A⟫`. -/
theorem perpOnRayAB_wbtw_iff_inner_nonneg {A B C D : P}
    (h : IsNonconvexAcuteQuadrangle A B C D) :
    Wbtw ℝ A (perpOnRayAB A B C) B ↔ 0 ≤ ⟪B -ᵥ C, C -ᵥ A⟫ := by
  have hpos : 0 < ⟪B -ᵥ A, C -ᵥ A⟫ := h.inner_ab_ac_pos
  have hnum : 0 < ‖C -ᵥ A‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (vsub_ne_zero.mpr h.ne_ac.symm))
  have hrpos : 0 < ‖C -ᵥ A‖ ^ 2 / ⟪B -ᵥ A, C -ᵥ A⟫ := div_pos hnum hpos
  rw [perpOnRayAB_def, wbtw_lineMap_iff, or_iff_right h.ne_ab, Set.mem_Icc,
    and_iff_right hrpos.le, ← sub_nonneg, one_sub_perp_ratio hpos.ne']
  exact ⟨fun hx ↦ by simpa [hpos.ne'] using mul_nonneg hx hpos.le,
    fun hx ↦ div_nonneg hx hpos.le⟩

/-- Characterization of `Wbtw ℝ A (perpOnRayAB A B C) B` in terms of `∠ B C A`. -/
theorem perpOnRayAB_wbtw_iff_angle_bca {A B C D : P}
    (h : IsNonconvexAcuteQuadrangle A B C D) :
    Wbtw ℝ A (perpOnRayAB A B C) B ↔ π / 2 ≤ ∠ B C A := by
  rw [perpOnRayAB_wbtw_iff_inner_nonneg h, pi_div_two_le_angle_iff_inner_nonpos,
    ← neg_vsub_eq_vsub_rev C A, inner_neg_right, neg_nonpos]

/-- Necessary and sufficient angular condition for `perpOnRayAB A B C` to lie on segment `AB`:
`Wbtw ℝ A (perpOnRayAB A B C) B ↔ ∠ A B C ≤ π / 2 - ∠ B A C`. -/
theorem perpOnRayAB_wbtw_iff {A B C D : P} (h : IsNonconvexAcuteQuadrangle A B C D) :
    Wbtw ℝ A (perpOnRayAB A B C) B ↔ ∠ A B C ≤ π / 2 - ∠ B A C := by
  rw [perpOnRayAB_wbtw_iff_angle_bca h]
  have hsum := angle_add_angle_add_angle_eq_pi A h.ne_bc.symm
  rw [angle_comm C A B] at hsum
  constructor <;> intro hle <;> linarith

/-- Characterization of `Sbtw ℝ A (perpOnRayAB A B C) B` by `0 < ⟪B -ᵥ C, C -ᵥ A⟫`. -/
theorem perpOnRayAB_sbtw_iff_inner_pos {A B C D : P}
    (h : IsNonconvexAcuteQuadrangle A B C D) :
    Sbtw ℝ A (perpOnRayAB A B C) B ↔ 0 < ⟪B -ᵥ C, C -ᵥ A⟫ := by
  have hpos : 0 < ⟪B -ᵥ A, C -ᵥ A⟫ := h.inner_ab_ac_pos
  have hnum : 0 < ‖C -ᵥ A‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (vsub_ne_zero.mpr h.ne_ac.symm))
  have hrpos : 0 < ‖C -ᵥ A‖ ^ 2 / ⟪B -ᵥ A, C -ᵥ A⟫ := div_pos hnum hpos
  rw [perpOnRayAB_def, sbtw_lineMap_iff, and_iff_right h.ne_ab, Set.mem_Ioo,
    and_iff_right hrpos, ← sub_pos, one_sub_perp_ratio hpos.ne',
    div_pos_iff_of_pos_right hpos]

/-- Characterization of `Sbtw ℝ A (perpOnRayAB A B C) B` in terms of `∠ B C A`. -/
theorem perpOnRayAB_sbtw_iff_angle_bca {A B C D : P}
    (h : IsNonconvexAcuteQuadrangle A B C D) :
    Sbtw ℝ A (perpOnRayAB A B C) B ↔ π / 2 < ∠ B C A := by
  rw [perpOnRayAB_sbtw_iff_inner_pos h, pi_div_two_lt_angle_iff_inner_neg,
    ← neg_vsub_eq_vsub_rev C A, inner_neg_right, neg_lt_zero]

/-- Strict existence condition on ray `AB`: `Sbtw ℝ A (perpOnRayAB A B C) B` if and only if
`∠ A B C < π / 2 - ∠ B A C`. -/
theorem perpOnRayAB_sbtw_iff {A B C D : P} (h : IsNonconvexAcuteQuadrangle A B C D) :
    Sbtw ℝ A (perpOnRayAB A B C) B ↔ ∠ A B C < π / 2 - ∠ B A C := by
  rw [perpOnRayAB_sbtw_iff_angle_bca h]
  have hsum := angle_add_angle_add_angle_eq_pi A h.ne_bc.symm
  rw [angle_comm C A B] at hsum
  constructor <;> intro hlt <;> linarith

/-- Characterization of `Wbtw ℝ A (perpOnRayAD A D C) D` by `0 ≤ ⟪D -ᵥ C, C -ᵥ A⟫`. -/
theorem perpOnRayAD_wbtw_iff_inner_nonneg {A B C D : P}
    (h : IsNonconvexAcuteQuadrangle A B C D) :
    Wbtw ℝ A (perpOnRayAD A D C) D ↔ 0 ≤ ⟪D -ᵥ C, C -ᵥ A⟫ := by
  rw [perpOnRayAD_eq]
  exact perpOnRayAB_wbtw_iff_inner_nonneg h.symm

/-- Characterization of `Wbtw ℝ A (perpOnRayAD A D C) D` in terms of `∠ D C A`. -/
theorem perpOnRayAD_wbtw_iff_angle_dca {A B C D : P}
    (h : IsNonconvexAcuteQuadrangle A B C D) :
    Wbtw ℝ A (perpOnRayAD A D C) D ↔ π / 2 ≤ ∠ D C A := by
  rw [perpOnRayAD_eq]
  exact perpOnRayAB_wbtw_iff_angle_bca h.symm

/-- Necessary and sufficient angular condition for `perpOnRayAD A D C` to lie on segment `AD`:
`Wbtw ℝ A (perpOnRayAD A D C) D ↔ ∠ A D C ≤ π / 2 - ∠ D A C`. -/
theorem perpOnRayAD_wbtw_iff {A B C D : P} (h : IsNonconvexAcuteQuadrangle A B C D) :
    Wbtw ℝ A (perpOnRayAD A D C) D ↔ ∠ A D C ≤ π / 2 - ∠ D A C := by
  rw [perpOnRayAD_eq]
  exact perpOnRayAB_wbtw_iff h.symm

/-- Characterization of `Sbtw ℝ A (perpOnRayAD A D C) D` by `0 < ⟪D -ᵥ C, C -ᵥ A⟫`. -/
theorem perpOnRayAD_sbtw_iff_inner_pos {A B C D : P}
    (h : IsNonconvexAcuteQuadrangle A B C D) :
    Sbtw ℝ A (perpOnRayAD A D C) D ↔ 0 < ⟪D -ᵥ C, C -ᵥ A⟫ := by
  rw [perpOnRayAD_eq]
  exact perpOnRayAB_sbtw_iff_inner_pos h.symm

/-- Characterization of `Sbtw ℝ A (perpOnRayAD A D C) D` in terms of `∠ D C A`. -/
theorem perpOnRayAD_sbtw_iff_angle_dca {A B C D : P}
    (h : IsNonconvexAcuteQuadrangle A B C D) :
    Sbtw ℝ A (perpOnRayAD A D C) D ↔ π / 2 < ∠ D C A := by
  rw [perpOnRayAD_eq]
  exact perpOnRayAB_sbtw_iff_angle_bca h.symm

/-- Strict existence condition on ray `AD`: `Sbtw ℝ A (perpOnRayAD A D C) D` if and only if
`∠ A D C < π / 2 - ∠ D A C`. -/
theorem perpOnRayAD_sbtw_iff {A B C D : P} (h : IsNonconvexAcuteQuadrangle A B C D) :
    Sbtw ℝ A (perpOnRayAD A D C) D ↔ ∠ A D C < π / 2 - ∠ D A C := by
  rw [perpOnRayAD_eq]
  exact perpOnRayAB_sbtw_iff h.symm

/-- Non-simultaneous failure: in a nonconvex acute quadrangle `ABCD`, the perpendicular through `C`
to `AC` meets at least one of segments `AB` or `AD` strictly in its interior. -/
theorem exists_perpOnRay_sbtw {A B C D : P} (h : IsNonconvexAcuteQuadrangle A B C D) :
    Sbtw ℝ A (perpOnRayAB A B C) B ∨ Sbtw ℝ A (perpOnRayAD A D C) D := by
  rw [perpOnRayAB_sbtw_iff_angle_bca h, perpOnRayAD_sbtw_iff_angle_dca h]
  have hpi : π < ∠ B C A + ∠ D C A := by
    simpa only [angle_comm A C D] using h.reflex_angle_at_C.1
  by_contra hnot
  push Not at hnot
  linarith

/-- Non-simultaneous failure (weak version): in a nonconvex acute quadrangle `ABCD`, the
perpendicular through `C` to `AC` meets at least one of closed segments `AB` or `AD`. -/
theorem exists_perpOnRay_wbtw {A B C D : P} (h : IsNonconvexAcuteQuadrangle A B C D) :
    Wbtw ℝ A (perpOnRayAB A B C) B ∨ Wbtw ℝ A (perpOnRayAD A D C) D :=
  (exists_perpOnRay_sbtw h).elim (fun h1 ↦ Or.inl h1.wbtw) (fun h2 ↦ Or.inr h2.wbtw)

/-! ### Case (A): Auxiliary Triangle `△AMN` -/

private lemma perpOnRayAB_vsub_left (A B C : P) :
    perpOnRayAB A B C -ᵥ A = (‖C -ᵥ A‖ ^ 2 / ⟪B -ᵥ A, C -ᵥ A⟫) • (B -ᵥ A) := by
  rw [perpOnRayAB_def, AffineMap.lineMap_apply, vadd_vsub]

private lemma caseA_inner_at_M_pos {A B C D : P} (h : IsNonconvexAcuteQuadrangle A B C D)
    (hMCN : Sbtw ℝ (perpOnRayAB A B C) C (perpOnRayAD A D C)) :
    0 < ⟪A -ᵥ perpOnRayAB A B C, perpOnRayAD A D C -ᵥ perpOnRayAB A B C⟫ := by
  set M := perpOnRayAB A B C
  set N := perpOnRayAD A D C
  have hCM_ne : C -ᵥ M ≠ 0 := vsub_ne_zero.mpr hMCN.ne_left
  have hNM_ne : N -ᵥ M ≠ 0 := vsub_ne_zero.mpr hMCN.left_ne_right.symm
  obtain ⟨r, hr, hreq⟩ :=
    exists_pos_smul_of_sameRay_ne_zero hMCN.wbtw.sameRay_vsub_left hCM_ne hNM_ne
  have hACM : ⟪A -ᵥ M, C -ᵥ M⟫ = ‖C -ᵥ M‖ ^ 2 := by
    have hperp : ⟪A -ᵥ C, C -ᵥ M⟫ = 0 := by
      rw [← neg_vsub_eq_vsub_rev C A, ← neg_vsub_eq_vsub_rev M C, inner_neg_left, inner_neg_right,
        neg_neg, real_inner_comm, h.inner_perpOnRayAB_vsub_eq_zero]
    rw [show A -ᵥ M = (A -ᵥ C) + (C -ᵥ M) from (vsub_add_vsub_cancel A C M).symm,
      inner_add_left, hperp, zero_add, real_inner_self_eq_norm_sq]
  rw [← hreq, inner_smul_right, hACM]
  exact mul_pos hr (sq_pos_of_pos (norm_pos_iff.mpr hCM_ne))

/-- In a nonconvex acute quadrangle `ABCD`, `C` lies strictly between `perpOnRayAB A B C` and
`perpOnRayAD A D C`. -/
theorem caseA_sbtw_M_C_N {A B C D : P} (h : IsNonconvexAcuteQuadrangle A B C D) :
    Sbtw ℝ (perpOnRayAB A B C) C (perpOnRayAD A D C) := by
  obtain ⟨_, tB, tD, _, htB, htD, _, hC⟩ := h.exists_barycentric
  set M := perpOnRayAB A B C
  set N := perpOnRayAD A D C
  let α : ℝ := ‖C -ᵥ A‖ ^ 2 / ⟪B -ᵥ A, C -ᵥ A⟫
  let β : ℝ := ‖C -ᵥ A‖ ^ 2 / ⟪D -ᵥ A, C -ᵥ A⟫
  have hnum : 0 < ‖C -ᵥ A‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (vsub_ne_zero.mpr h.ne_ac.symm))
  have hα : 0 < α := div_pos hnum h.inner_ab_ac_pos
  have hβ : 0 < β := div_pos hnum h.inner_ad_ac_pos
  have hM : M -ᵥ A = α • (B -ᵥ A) := perpOnRayAB_vsub_left A B C
  have hN : N -ᵥ A = β • (D -ᵥ A) := by
    rw [show N = perpOnRayAB A D C from perpOnRayAD_eq A D C]
    exact perpOnRayAB_vsub_left A D C
  let s₁ : ℝ := tB / α
  let s₂ : ℝ := tD / β
  have hs₁ : 0 < s₁ := div_pos htB hα
  have hs₂ : 0 < s₂ := div_pos htD hβ
  have hC_MN : C -ᵥ A = s₁ • (M -ᵥ A) + s₂ • (N -ᵥ A) := by
    rw [hM, hN, smul_smul, smul_smul, div_mul_cancel₀ _ hα.ne', div_mul_cancel₀ _ hβ.ne', hC]
  have hinnerM : ⟪M -ᵥ A, C -ᵥ A⟫ = ‖C -ᵥ A‖ ^ 2 := by
    rw [hM, real_inner_smul_left, div_mul_cancel₀ _ h.inner_ab_ac_pos.ne']
  have hinnerN : ⟪N -ᵥ A, C -ᵥ A⟫ = ‖C -ᵥ A‖ ^ 2 := by
    rw [hN, real_inner_smul_left, div_mul_cancel₀ _ h.inner_ad_ac_pos.ne']
  have hsum : s₁ + s₂ = 1 := by
    have hdot := congrArg (fun v : V ↦ ⟪v, C -ᵥ A⟫) hC_MN
    rw [real_inner_self_eq_norm_sq, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      hinnerM, hinnerN, ← add_mul] at hdot
    exact (mul_left_cancel₀ hnum.ne' (by linarith)).symm
  have hMN_ne : M ≠ N := by
    intro hEq
    have h0 : α • (B -ᵥ A) + (-β) • (D -ᵥ A) = 0 := by
      rw [← hM, neg_smul, ← hN, hEq, add_neg_cancel]
    have hzero := (eq_zero_of_smul_vsub_add_smul_vsub h.affineIndependent h0).1
    exact hα.ne' hzero
  have hC_lineMap : C = AffineMap.lineMap M N s₂ := by
    rw [AffineMap.lineMap_apply, eq_vadd_iff_vsub_eq]
    have hs₁' : s₁ = 1 - s₂ := by linarith
    rw [← vsub_sub_vsub_cancel_right C M A, hC_MN, hs₁',
      show N -ᵥ M = (N -ᵥ A) - (M -ᵥ A) from (vsub_sub_vsub_cancel_right N M A).symm]
    module
  rw [hC_lineMap, sbtw_lineMap_iff]
  exact ⟨hMN_ne, hs₂, by linarith⟩

/-- In a nonconvex acute quadrangle `ABCD`, the auxiliary triangle `△(A, M, N)` with
`M = perpOnRayAB A B C` and `N = perpOnRayAD A D C` is acute. -/
theorem caseA_isAcuteTriangle {A B C D : P} (h : IsNonconvexAcuteQuadrangle A B C D) :
    IsAcuteTriangle A (perpOnRayAB A B C) (perpOnRayAD A D C) := by
  have hMCN := caseA_sbtw_M_C_N h
  have hnum : 0 < ‖C -ᵥ A‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (vsub_ne_zero.mpr h.ne_ac.symm))
  have hα : 0 < ‖C -ᵥ A‖ ^ 2 / ⟪B -ᵥ A, C -ᵥ A⟫ := div_pos hnum h.inner_ab_ac_pos
  have hβ : 0 < ‖C -ᵥ A‖ ^ 2 / ⟪D -ᵥ A, C -ᵥ A⟫ := div_pos hnum h.inner_ad_ac_pos
  rw [isAcuteTriangle_iff_inner_pos]
  refine ⟨?_, caseA_inner_at_M_pos h hMCN, ?_⟩
  · rw [perpOnRayAB_vsub_left A B C, perpOnRayAD_eq, perpOnRayAB_vsub_left A D C,
      real_inner_smul_left, inner_smul_right]
    exact mul_pos hα (mul_pos hβ h.inner_ab_ad_pos)
  · rw [perpOnRayAD_eq]
    rw [perpOnRayAD_eq] at hMCN
    exact caseA_inner_at_M_pos h.symm hMCN.symm

/-- In a nonconvex acute quadrangle `ABCD`, `C` is the orthic foot of `A` onto the line through
`perpOnRayAB A B C` and `perpOnRayAD A D C`. -/
theorem caseA_orthicFoot_eq_C {A B C D : P} (h : IsNonconvexAcuteQuadrangle A B C D) :
    orthicFoot A (perpOnRayAB A B C) (perpOnRayAD A D C) = C := by
  refine orthicFoot_eq_iff.mpr ⟨(caseA_sbtw_M_C_N h).wbtw.mem_affineSpan, ?_⟩
  rw [_root_.direction_affineSpan, Set.pair_comm, vectorSpan_pair,
    Submodule.mem_orthogonal_singleton_iff_inner_left,
    show perpOnRayAD A D C -ᵥ perpOnRayAB A B C =
      (perpOnRayAD A D C -ᵥ C) - (perpOnRayAB A B C -ᵥ C) from
        (vsub_sub_vsub_cancel_right _ _ C).symm,
    real_inner_comm, inner_sub_left, ← neg_vsub_eq_vsub_rev C A, inner_neg_right,
    inner_neg_right, h.inner_perpOnRayAD_vsub_eq_zero, h.inner_perpOnRayAB_vsub_eq_zero,
    neg_zero, sub_self]

/-- When `M = perpOnRayAB A B C` lies on segment `AB`, the orthic foot of `N = perpOnRayAD A D C`
onto `line[ℝ, A, M]` lies strictly between `A` and `B`. -/
theorem caseA_orthicFoot_N_sbtw_AB {A B C D : P} (h : IsNonconvexAcuteQuadrangle A B C D)
    (hM : Wbtw ℝ A (perpOnRayAB A B C) B) :
    Sbtw ℝ A (orthicFoot (perpOnRayAD A D C) A (perpOnRayAB A B C)) B :=
  hM.trans_sbtw_left (caseA_isAcuteTriangle h).rotate.rotate.sbtw_orthicFoot

/-- When `N = perpOnRayAD A D C` lies on segment `AD`, the orthic foot of `M = perpOnRayAB A B C`
onto `line[ℝ, A, N]` lies strictly between `A` and `D`. -/
theorem caseA_orthicFoot_M_sbtw_AD {A B C D : P} (h : IsNonconvexAcuteQuadrangle A B C D)
    (hN : Wbtw ℝ A (perpOnRayAD A D C) D) :
    Sbtw ℝ A (orthicFoot (perpOnRayAB A B C) A (perpOnRayAD A D C)) D :=
  hN.trans_sbtw_left (caseA_isAcuteTriangle h).symm_right.rotate.rotate.sbtw_orthicFoot

/-- When `perpOnRayAB A B C` lies on `AB` and `perpOnRayAD A D C` lies on `AD`, the orthic
triangle of `△(A, M, N)` is admissible for the generalized Fagnano problem on `ABCD`. -/
theorem caseA_orthic_isAdmissible {A B C D : P} (h : IsNonconvexAcuteQuadrangle A B C D)
    (hM : Wbtw ℝ A (perpOnRayAB A B C) B) (hN : Wbtw ℝ A (perpOnRayAD A D C) D) :
    IsAdmissibleGenFagnano A B C D
      (orthicFoot (perpOnRayAD A D C) A (perpOnRayAB A B C))
      (orthicFoot (perpOnRayAB A B C) A (perpOnRayAD A D C)) C :=
  isAdmissibleGenFagnano_iff.mpr
    ⟨(caseA_orthicFoot_N_sbtw_AB h hM).wbtw, (caseA_orthicFoot_M_sbtw_AD h hN).wbtw,
      Or.inl (wbtw_self_right ℝ B C)⟩

/-! ### Case (B): Auxiliary Triangle `△ABW` -/

/-- For every nonconvex acute quadrangle `ABCD`, there is a unique point `W` lying strictly
between `A` and `D` with `C` strictly between `B` and `W`. -/
theorem existsUnique_extBCtoAD {A B C D : P} (h : IsNonconvexAcuteQuadrangle A B C D) :
    ∃! W : P, Sbtw ℝ A W D ∧ Sbtw ℝ B C W := by
  obtain ⟨tA, tB, tD, htA, htB, htD, hsum, hC⟩ := h.exists_barycentric
  let s : ℝ := tA + tD
  have hs_pos : 0 < s := add_pos htA htD
  have hs_lt : s < 1 := by linarith
  let W : P := AffineMap.lineMap A D (tD / s)
  have hAWD : Sbtw ℝ A W D :=
    sbtw_lineMap_iff.mpr ⟨h.ne_ad, div_pos htD hs_pos, (div_lt_one hs_pos).mpr (by linarith)⟩
  have hCB_expr : C -ᵥ B = (-s) • (B -ᵥ A) + tD • (D -ᵥ A) := by
    rw [← vsub_sub_vsub_cancel_right C B A, hC]
    have hcoeff : tB - 1 = -s := by linarith
    rw [← hcoeff]
    module
  have hWB : s • (W -ᵥ B) = C -ᵥ B := by
    have hWA : W -ᵥ A = (tD / s) • (D -ᵥ A) := by
      dsimp only [W]; rw [AffineMap.lineMap_apply, vadd_vsub]
    rw [← vsub_sub_vsub_cancel_right W B A, hWA, smul_sub, smul_smul,
      mul_div_cancel₀ _ hs_pos.ne', hCB_expr, neg_smul, add_comm]
    module
  have hBW_ne : B ≠ W := by
    intro hEq
    rw [← hEq, vsub_self, smul_zero] at hWB
    exact h.ne_bc.symm (vsub_eq_zero_iff_eq.mp hWB.symm)
  have hBCW : Sbtw ℝ B C W := by
    have hC_lineMap : C = AffineMap.lineMap B W s := by
      rw [AffineMap.lineMap_apply, eq_vadd_iff_vsub_eq]
      exact hWB.symm
    rw [hC_lineMap, sbtw_lineMap_iff]
    exact ⟨hBW_ne, hs_pos, hs_lt⟩
  refine ⟨W, ⟨hAWD, hBCW⟩, ?_⟩
  rintro W' ⟨hAD', hBC'⟩
  rcases mem_line_iff_exists_lineMap.mp hAD'.wbtw.mem_affineSpan with ⟨r₁, hr₁⟩
  rcases mem_line_iff_exists_lineMap.mp hBC'.right_mem_affineSpan with ⟨r₂, hr₂⟩
  have hW'A : W' -ᵥ A = r₁ • (D -ᵥ A) := by rw [hr₁, AffineMap.lineMap_apply, vadd_vsub]
  have hW'B : W' -ᵥ B = r₂ • (C -ᵥ B) := by rw [hr₂, AffineMap.lineMap_apply, vadd_vsub]
  have hcomb : (1 - r₂ * s) • (B -ᵥ A) + (r₂ * tD - r₁) • (D -ᵥ A) = 0 := by
    have hsplit : W' -ᵥ A = (W' -ᵥ B) + (B -ᵥ A) := (vsub_add_vsub_cancel W' B A).symm
    rw [hW'A, hW'B, hCB_expr] at hsplit
    have hsub := congrArg (fun v : V ↦ v - r₁ • (D -ᵥ A)) hsplit
    rw [sub_self] at hsub
    calc
      (1 - r₂ * s) • (B -ᵥ A) + (r₂ * tD - r₁) • (D -ᵥ A)
          = r₂ • (-s • (B -ᵥ A) + tD • (D -ᵥ A)) + (B -ᵥ A) - r₁ • (D -ᵥ A) := by module
      _ = 0 := hsub.symm
  obtain ⟨hc1, hc2⟩ := eq_zero_of_smul_vsub_add_smul_vsub h.affineIndependent hcomb
  have hr₂_eq : r₂ = s⁻¹ := eq_inv_of_mul_eq_one_left (by linarith)
  have hr₁_eq : r₁ = tD / s := by rw [div_eq_mul_inv, ← hr₂_eq]; linarith
  rw [hr₁, hr₁_eq]

/-- The unique intersection point `W` of ray `BC` (beyond `C`) with segment `AD` in a nonconvex
acute quadrangle `ABCD`. -/
noncomputable def extBCtoAD {A B C D : P} (h : IsNonconvexAcuteQuadrangle A B C D) : P :=
  (existsUnique_extBCtoAD h).choose

/-- Definitional unfolding of `extBCtoAD`. -/
theorem extBCtoAD_def {A B C D : P} (h : IsNonconvexAcuteQuadrangle A B C D) :
    extBCtoAD h = (existsUnique_extBCtoAD h).choose := by
  rfl

/-- Specification of `extBCtoAD`: `Sbtw ℝ A (extBCtoAD h) D` and `Sbtw ℝ B C (extBCtoAD h)`. -/
theorem extBCtoAD_spec {A B C D : P} (h : IsNonconvexAcuteQuadrangle A B C D) :
    Sbtw ℝ A (extBCtoAD h) D ∧ Sbtw ℝ B C (extBCtoAD h) := by
  rw [extBCtoAD_def]
  exact (existsUnique_extBCtoAD h).choose_spec.1

/-- Uniqueness characterization of `extBCtoAD`. -/
theorem extBCtoAD_eq {A B C D W : P} (h : IsNonconvexAcuteQuadrangle A B C D)
    (hAD : Sbtw ℝ A W D) (hBC : Sbtw ℝ B C W) : W = extBCtoAD h := by
  rw [extBCtoAD_def]
  exact (existsUnique_extBCtoAD h).choose_spec.2 W ⟨hAD, hBC⟩

/-- `extBCtoAD h` lies strictly between `A` and `D`. -/
theorem extBCtoAD_sbtw_ad {A B C D : P} (h : IsNonconvexAcuteQuadrangle A B C D) :
    Sbtw ℝ A (extBCtoAD h) D :=
  (extBCtoAD_spec h).1

/-- `C` lies strictly between `B` and `extBCtoAD h`. -/
theorem extBCtoAD_sbtw_bc {A B C D : P} (h : IsNonconvexAcuteQuadrangle A B C D) :
    Sbtw ℝ B C (extBCtoAD h) :=
  (extBCtoAD_spec h).2

private lemma inner_extBCtoAD_vsub_pos {A B C D : P} (h : IsNonconvexAcuteQuadrangle A B C D)
    (hM : ¬ Wbtw ℝ A (perpOnRayAB A B C) B) :
    0 < ⟪extBCtoAD h -ᵥ C, C -ᵥ A⟫ := by
  have hneg : ⟪B -ᵥ C, C -ᵥ A⟫ < 0 :=
    lt_of_not_ge ((perpOnRayAB_wbtw_iff_inner_nonneg h).not.mp hM)
  have hBCW := extBCtoAD_sbtw_bc h
  obtain ⟨r, hr, hreq⟩ := exists_pos_smul_of_sameRay_ne_zero hBCW.wbtw.sameRay_vsub
    (vsub_ne_zero.mpr h.ne_bc.symm) (vsub_ne_zero.mpr hBCW.ne_right.symm)
  have hdot : ⟪extBCtoAD h -ᵥ C, C -ᵥ A⟫ = r * (-⟪B -ᵥ C, C -ᵥ A⟫) := by
    rw [← hreq, real_inner_smul_left, ← neg_vsub_eq_vsub_rev B C, inner_neg_left]
  rw [hdot]
  exact mul_pos hr (neg_pos.mpr hneg)

/-- When the perpendicular to `AC` through `C` misses segment `AB`, `N = perpOnRayAD A D C` lies
strictly between `A` and `W = extBCtoAD h`. -/
theorem extBCtoAD_sbtw_N_W {A B C D : P} (h : IsNonconvexAcuteQuadrangle A B C D)
    (hM : ¬ Wbtw ℝ A (perpOnRayAB A B C) B) :
    Sbtw ℝ A (perpOnRayAD A D C) (extBCtoAD h) := by
  have hAWD := extBCtoAD_sbtw_ad h
  obtain ⟨γ, hγ, hγeq⟩ := hAWD.mem_image_Ioo
  rw [Set.mem_Ioo] at hγ
  have hWA : extBCtoAD h -ᵥ A = γ • (D -ᵥ A) := by
    rw [← hγeq, AffineMap.lineMap_apply, vadd_vsub]
  have hW_inner : ‖C -ᵥ A‖ ^ 2 < ⟪extBCtoAD h -ᵥ A, C -ᵥ A⟫ := by
    have hsplit : extBCtoAD h -ᵥ A = (extBCtoAD h -ᵥ C) + (C -ᵥ A) :=
      (vsub_add_vsub_cancel (extBCtoAD h) C A).symm
    rw [hsplit, inner_add_left, real_inner_self_eq_norm_sq]
    linarith [inner_extBCtoAD_vsub_pos h hM]
  let β : ℝ := ‖C -ᵥ A‖ ^ 2 / ⟪D -ᵥ A, C -ᵥ A⟫
  have hnum : 0 < ‖C -ᵥ A‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (vsub_ne_zero.mpr h.ne_ac.symm))
  have had : 0 < ⟪D -ᵥ A, C -ᵥ A⟫ := h.inner_ad_ac_pos
  have hβ_pos : 0 < β := div_pos hnum had
  have hβ_lt : β < γ := by
    rw [div_lt_iff₀ had]
    calc
      ‖C -ᵥ A‖ ^ 2 < ⟪extBCtoAD h -ᵥ A, C -ᵥ A⟫ := hW_inner
      _ = γ * ⟪D -ᵥ A, C -ᵥ A⟫ := by rw [hWA, real_inner_smul_left]
  have hNA : perpOnRayAD A D C -ᵥ A = β • (D -ᵥ A) := by
    rw [perpOnRayAD_eq]
    exact perpOnRayAB_vsub_left A D C
  have hN_lineMap : perpOnRayAD A D C = AffineMap.lineMap A (extBCtoAD h) (β / γ) := by
    rw [AffineMap.lineMap_apply, eq_vadd_iff_vsub_eq, hNA, hWA, smul_smul,
      div_mul_cancel₀ _ hγ.1.ne']
  rw [hN_lineMap, sbtw_lineMap_iff]
  exact ⟨hAWD.left_ne, div_pos hβ_pos hγ.1, (div_lt_one hγ.1).mpr hβ_lt⟩

/-- When the perpendicular to `AC` through `C` misses `AB`, the auxiliary triangle
`△(A, B, extBCtoAD h)` is acute. -/
theorem caseB_isAcuteTriangle {A B C D : P} (h : IsNonconvexAcuteQuadrangle A B C D)
    (hM : ¬ Wbtw ℝ A (perpOnRayAB A B C) B) :
    IsAcuteTriangle A B (extBCtoAD h) := by
  have hAWD := extBCtoAD_sbtw_ad h
  have hBCW := extBCtoAD_sbtw_bc h
  have hANW := extBCtoAD_sbtw_N_W h hM
  obtain ⟨rA, hrA, hrAeq⟩ := exists_pos_smul_of_sameRay_ne_zero hAWD.wbtw.sameRay_vsub_left
    (vsub_ne_zero.mpr hAWD.ne_left) (vsub_ne_zero.mpr h.ne_ad.symm)
  obtain ⟨rB, hrB, hrBeq⟩ := exists_pos_smul_of_sameRay_ne_zero hBCW.wbtw.sameRay_vsub_left
    (vsub_ne_zero.mpr h.ne_bc.symm) (vsub_ne_zero.mpr hBCW.left_ne_right.symm)
  obtain ⟨rNW, hrNW, hrNWeq⟩ := exists_pos_smul_of_sameRay_ne_zero hANW.wbtw.sameRay_vsub
    (vsub_ne_zero.mpr hANW.ne_left) (vsub_ne_zero.mpr hANW.ne_right.symm)
  obtain ⟨rAW, hrAW, hrAWeq⟩ := exists_pos_smul_of_sameRay_ne_zero hANW.symm.wbtw.sameRay_vsub_left
    (vsub_ne_zero.mpr hANW.ne_right) (vsub_ne_zero.mpr hAWD.left_ne)
  obtain ⟨rCW, hrCW, hrCWeq⟩ := exists_pos_smul_of_sameRay_ne_zero hBCW.symm.wbtw.sameRay_vsub_left
    (vsub_ne_zero.mpr hBCW.ne_right) (vsub_ne_zero.mpr hBCW.left_ne_right)
  have hANC : 0 < ⟪A -ᵥ perpOnRayAD A D C, C -ᵥ perpOnRayAD A D C⟫ := by
    have hC_ne_N : C ≠ perpOnRayAD A D C := by
      intro hEq
      apply h.not_collinear_acd
      rw [show ({A, C, D} : Set P) = {C, A, D} from Set.insert_comm A C {D}]
      exact collinear_insert_of_mem_affineSpan_pair (hEq ▸ perpOnRayAD_mem_line A D C)
    have hperp : ⟪A -ᵥ C, C -ᵥ perpOnRayAD A D C⟫ = 0 := by
      rw [← neg_vsub_eq_vsub_rev C A, ← neg_vsub_eq_vsub_rev (perpOnRayAD A D C) C,
        inner_neg_left, inner_neg_right, neg_neg, real_inner_comm,
        h.inner_perpOnRayAD_vsub_eq_zero]
    rw [show A -ᵥ perpOnRayAD A D C = (A -ᵥ C) + (C -ᵥ perpOnRayAD A D C) from
        (vsub_add_vsub_cancel A C _).symm,
      inner_add_left, hperp, zero_add, real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr (vsub_ne_zero.mpr hC_ne_N))
  have hWN_CN_neg : ⟪extBCtoAD h -ᵥ perpOnRayAD A D C, C -ᵥ perpOnRayAD A D C⟫ < 0 := by
    rw [← hrNWeq, real_inner_smul_left, ← neg_vsub_eq_vsub_rev A (perpOnRayAD A D C),
      inner_neg_left, mul_neg]
    exact neg_lt_zero.mpr (mul_pos hrNW hANC)
  have hNWCW : 0 < ⟪perpOnRayAD A D C -ᵥ extBCtoAD h, C -ᵥ extBCtoAD h⟫ := by
    have hNW_eq : perpOnRayAD A D C -ᵥ extBCtoAD h = -(extBCtoAD h -ᵥ perpOnRayAD A D C) :=
      (neg_vsub_eq_vsub_rev (extBCtoAD h) (perpOnRayAD A D C)).symm
    have hCW_eq : C -ᵥ extBCtoAD h =
        (C -ᵥ perpOnRayAD A D C) - (extBCtoAD h -ᵥ perpOnRayAD A D C) :=
      (vsub_sub_vsub_cancel_right C (extBCtoAD h) (perpOnRayAD A D C)).symm
    rw [hNW_eq, hCW_eq, inner_neg_left, inner_sub_right, neg_sub, real_inner_self_eq_norm_sq]
    have hWN_pos : 0 < ‖extBCtoAD h -ᵥ perpOnRayAD A D C‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (vsub_ne_zero.mpr hANW.ne_right.symm))
    linarith
  rw [isAcuteTriangle_iff_inner_pos]
  refine ⟨?_, ?_, ?_⟩
  · rw [← mul_pos_iff_of_pos_left hrA, ← inner_smul_right, hrAeq]
    exact h.inner_ab_ad_pos
  · rw [← hrBeq, inner_smul_right]
    exact mul_pos hrB ((angle_lt_pi_div_two_iff_inner_pos A B C).mp h.angle_abc_lt)
  · rw [← hrAWeq, ← hrCWeq, real_inner_smul_left, inner_smul_right]
    exact mul_pos hrAW (mul_pos hrCW hNWCW)

/-- The orthic foot of `A` onto `line[ℝ, B, extBCtoAD h]` equals `orthicFoot A B C`. -/
theorem caseB_orthicFoot_eq {A B C D : P} (h : IsNonconvexAcuteQuadrangle A B C D) :
    orthicFoot A B (extBCtoAD h) = orthicFoot A B C := by
  have hBCW := extBCtoAD_sbtw_bc h
  have hline : line[ℝ, B, extBCtoAD h] = line[ℝ, B, C] := by
    refine le_antisymm ?_ ?_
    · exact affineSpan_pair_le_of_mem_of_mem (left_mem_affineSpan_pair ℝ B C)
        hBCW.right_mem_affineSpan
    · exact affineSpan_pair_le_of_mem_of_mem (left_mem_affineSpan_pair ℝ B (extBCtoAD h))
        hBCW.wbtw.mem_affineSpan
  refine orthicFoot_eq_iff.mpr ⟨?_, ?_⟩ <;>
    · rw [hline]
      first | exact orthicFoot_mem_line A B C | exact vsub_orthicFoot_mem_orthogonal A B C

/-- When the perpendicular to `AC` through `C` misses `AB`, the altitude foot from `A` to `BW`
lies strictly between `B` and `C`. -/
theorem caseB_orthicFoot_sbtw_BC {A B C D : P} (h : IsNonconvexAcuteQuadrangle A B C D)
    (hM : ¬ Wbtw ℝ A (perpOnRayAB A B C) B) :
    Sbtw ℝ B (orthicFoot A B (extBCtoAD h)) C := by
  rw [caseB_orthicFoot_eq h, sbtw_orthicFoot_iff_inner_pos h.ne_bc]
  have hneg : ⟪B -ᵥ C, C -ᵥ A⟫ < 0 :=
    lt_of_not_ge ((perpOnRayAB_wbtw_iff_inner_nonneg h).not.mp hM)
  refine ⟨?_, ?_⟩
  · rw [real_inner_comm]
    exact (angle_lt_pi_div_two_iff_inner_pos A B C).mp h.angle_abc_lt
  · rw [← neg_vsub_eq_vsub_rev C A, inner_neg_right, neg_pos]
    exact hneg

/-- When the perpendicular to `AC` through `C` misses `AB`, the orthic triangle of
`△(A, B, extBCtoAD h)` is admissible for the generalized Fagnano problem on `ABCD`. -/
theorem caseB_orthic_isAdmissible {A B C D : P} (h : IsNonconvexAcuteQuadrangle A B C D)
    (hM : ¬ Wbtw ℝ A (perpOnRayAB A B C) B) :
    IsAdmissibleGenFagnano A B C D
      (orthicFoot (extBCtoAD h) A B)
      (orthicFoot B A (extBCtoAD h))
      (orthicFoot A B (extBCtoAD h)) := by
  have htri := caseB_isAcuteTriangle h hM
  have hX : Wbtw ℝ A (orthicFoot (extBCtoAD h) A B) B :=
    htri.rotate.rotate.sbtw_orthicFoot.wbtw
  have hY : Wbtw ℝ A (orthicFoot B A (extBCtoAD h)) D :=
    ((extBCtoAD_sbtw_ad h).trans_left htri.symm_left.sbtw_orthicFoot).wbtw
  have hZ : Wbtw ℝ B (orthicFoot A B (extBCtoAD h)) C :=
    (caseB_orthicFoot_sbtw_BC h hM).wbtw
  exact isAdmissibleGenFagnano_iff.mpr ⟨hX, hY, Or.inl hZ⟩

end QuadrangleGeometry

end Papers.arxiv_2601_11552
