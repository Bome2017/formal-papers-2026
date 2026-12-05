module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Triloki Nath and Manohar Choudhary, "Minimal Perimeter Triangle in Nonconvex Quadrangle:
Generalized Fagnano Problem", arXiv:2601.11552, https://arxiv.org/abs/2601.11552. Original paper
copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2601_11552/README.md. -/

public import Papers.arxiv_2601_11552.Defs

import Mathlib.Geometry.Euclidean.Triangle

/-!
# Nonconvex Acute Quadrangles and Generalized Fagnano Admissibility (`arXiv:2601.11552`)

Core quadrangle definitions, barycentric extraction, vertex non-collinearity and distinctness, angle
splitting and reflex-angle identities, admissible triangle configurations, and the collinear
$\angle BCD = 180^\circ$ boundary predicate for Triloki Nath and Manohar Choudhary, *Minimal
Perimeter Triangle in Nonconvex Quadrangle: Generalized Fagnano Problem*
(`FNC_Final_Draft.tex`).

## Main declarations

* `Papers.arxiv_2601_11552.IsNonconvexAcuteQuadrangle`: quadrangle `ABCD` with `C` in the open
  interior of `△ABD` and acute angles at `A`, `B`, `D`, together with barycentric extraction,
  pairwise distinctness, non-collinearity of all four triples, angle-splitting at `A`, and reflex
  angle relations at `C`.
* `Papers.arxiv_2601_11552.IsAdmissibleGenFagnano`: admissible triangle `△XYZ` with `X ∈ AB`,
  `Y ∈ AD`, and `Z ∈ BC ∪ CD`.
* `Papers.arxiv_2601_11552.IsCollinearAcuteQuadrangle`: collinear boundary case `Sbtw ℝ B C D`
  reducing `IsAdmissibleGenFagnano` to `IsInscribedInTriangle`.

## Source correspondence

Formalizes the quadrangle setup of `FNC_Final_Draft.tex` (Section 3
`\label{Generalized Fagnano Problem}`, lines 142–170):
* Nonconvex acute quadrangle $ABCD$ with reflex angle at $C$ and admissible triangles $\triangle
  XYZ$: `IsNonconvexAcuteQuadrangle`, `IsAdmissibleGenFagnano`.
* Degenerate collinear boundary case $\angle BCD = 180^\circ$ (lines 151–154):
  `IsCollinearAcuteQuadrangle`, `isAdmissibleGenFagnano_iff_isInscribedInTriangle_of_wbtw`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_11552

open EuclideanGeometry
open scoped Real EuclideanGeometry

/-! ### Nonconvex Acute Quadrangles and Generalized Fagnano Admissibility -/

section NonconvexAcuteQuadrangle

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

private lemma not_collinear_iff_affineIndependent_quad (A B C : P) :
    ¬ Collinear ℝ ({A, B, C} : Set P) ↔ AffineIndependent ℝ ![A, B, C] :=
  (affineIndependent_iff_not_collinear_set (k := ℝ)).symm

private def finTwoEquivNeZeroQuad : Fin 2 ≃ {k : Fin 3 // k ≠ 0} :=
  ⟨fun j ↦ ⟨j.succ, Fin.succ_ne_zero j⟩, fun ⟨k, hk⟩ ↦ k.pred hk,
    fun j ↦ Fin.pred_succ j, fun ⟨k, hk⟩ ↦ Subtype.ext (Fin.succ_pred k hk)⟩

private lemma linearIndependent_vsub_abd {A B D : P}
    (h : AffineIndependent ℝ ![A, B, D]) : LinearIndependent ℝ ![B -ᵥ A, D -ᵥ A] := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ ![A, B, D] 0] at h
  have hcomp : ((fun k : {k : Fin 3 // k ≠ 0} ↦ ![A, B, D] k -ᵥ ![A, B, D] 0) ∘
      finTwoEquivNeZeroQuad) = ![B -ᵥ A, D -ᵥ A] := by
    ext j; fin_cases j <;> rfl
  exact hcomp ▸ h.comp finTwoEquivNeZeroQuad finTwoEquivNeZeroQuad.injective

/-- A quadrangle `ABCD` is a nonconvex acute quadrangle (with reflex angle at `C`) if `(A, B, D)`
are affinely independent, `C` lies in the open interior of `△ABD`, and the three angles `∠ B A D`,
`∠ A B C`, and `∠ A D C` are strictly acute (`< π / 2`). -/
def IsNonconvexAcuteQuadrangle (A B C D : P) : Prop :=
  ∃ h : AffineIndependent ℝ ![A, B, D],
    C ∈ (triangleOfPoints h).interior ∧
      ∠ B A D < π / 2 ∧ ∠ A B C < π / 2 ∧ ∠ A D C < π / 2

/-- Definitional unfolding of `IsNonconvexAcuteQuadrangle`. -/
theorem isNonconvexAcuteQuadrangle_def (A B C D : P) :
    IsNonconvexAcuteQuadrangle A B C D =
      (∃ h : AffineIndependent ℝ ![A, B, D],
        C ∈ (triangleOfPoints h).interior ∧
          ∠ B A D < π / 2 ∧ ∠ A B C < π / 2 ∧ ∠ A D C < π / 2) := by
  rfl

/-- Characterization of `IsNonconvexAcuteQuadrangle`. -/
@[simp, grind =]
theorem isNonconvexAcuteQuadrangle_iff {A B C D : P} :
    IsNonconvexAcuteQuadrangle A B C D ↔
      ∃ h : AffineIndependent ℝ ![A, B, D],
        C ∈ (triangleOfPoints h).interior ∧
          ∠ B A D < π / 2 ∧ ∠ A B C < π / 2 ∧ ∠ A D C < π / 2 := by
  rfl

/-- Vertices `(A, B, D)` of a nonconvex acute quadrangle `ABCD` are affinely independent. -/
theorem IsNonconvexAcuteQuadrangle.affineIndependent {A B C D : P}
    (h : IsNonconvexAcuteQuadrangle A B C D) : AffineIndependent ℝ ![A, B, D] := h.choose

/-- Vertex `C` of a nonconvex acute quadrangle `ABCD` lies in the interior of `△ABD`. -/
theorem IsNonconvexAcuteQuadrangle.mem_interior {A B C D : P}
    (h : IsNonconvexAcuteQuadrangle A B C D) :
    C ∈ (triangleOfPoints h.affineIndependent).interior := h.choose_spec.1

/-- The angle `∠ B A D` of a nonconvex acute quadrangle `ABCD` is strictly less than `π / 2`. -/
theorem IsNonconvexAcuteQuadrangle.angle_bad_lt {A B C D : P}
    (h : IsNonconvexAcuteQuadrangle A B C D) : ∠ B A D < π / 2 := h.choose_spec.2.1

/-- The angle `∠ A B C` of a nonconvex acute quadrangle `ABCD` is strictly less than `π / 2`. -/
theorem IsNonconvexAcuteQuadrangle.angle_abc_lt {A B C D : P}
    (h : IsNonconvexAcuteQuadrangle A B C D) : ∠ A B C < π / 2 := h.choose_spec.2.2.1

/-- The angle `∠ A D C` of a nonconvex acute quadrangle `ABCD` is strictly less than `π / 2`. -/
theorem IsNonconvexAcuteQuadrangle.angle_adc_lt {A B C D : P}
    (h : IsNonconvexAcuteQuadrangle A B C D) : ∠ A D C < π / 2 := h.choose_spec.2.2.2

/-- Strict barycentric coordinate representation of `C` inside `△ABD` for a nonconvex acute
quadrangle `ABCD`: `∃ tA tB tD > 0, tA + tB + tD = 1 ∧ C -ᵥ A = tB • (B -ᵥ A) + tD • (D -ᵥ A)`. -/
theorem IsNonconvexAcuteQuadrangle.exists_barycentric {A B C D : P}
    (h : IsNonconvexAcuteQuadrangle A B C D) :
    ∃ tA tB tD : ℝ, 0 < tA ∧ 0 < tB ∧ 0 < tD ∧ tA + tB + tD = 1 ∧
      C -ᵥ A = tB • (B -ᵥ A) + tD • (D -ᵥ A) := by
  obtain ⟨w, hwsum, hwIoo, hcomb⟩ := h.mem_interior
  refine ⟨w 0, w 1, w 2, (hwIoo 0).1, (hwIoo 1).1, (hwIoo 2).1, ?_, ?_⟩
  · rw [Fin.sum_univ_three] at hwsum; linarith
  · rw [← hcomb, Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hwsum A,
      vadd_vsub, Finset.weightedVSubOfPoint_apply, Fin.sum_univ_three]; simp

private lemma affineIndependent_of_vsub_linearCombination {A B C D : P}
    (h : AffineIndependent ℝ ![A, B, D]) {tB tD : ℝ} (htD : tD ≠ 0)
    (hC : C -ᵥ A = tB • (B -ᵥ A) + tD • (D -ᵥ A)) :
    AffineIndependent ℝ ![A, B, C] := by
  have hli := linearIndependent_vsub_abd h
  rw [affineIndependent_iff_linearIndependent_vsub ℝ ![A, B, C] 0,
    ← linearIndependent_equiv finTwoEquivNeZeroQuad]
  have hcomp : ((fun k : {k : Fin 3 // k ≠ 0} ↦ ![A, B, C] k -ᵥ ![A, B, C] 0) ∘
      finTwoEquivNeZeroQuad) = ![B -ᵥ A, C -ᵥ A] := by
    ext j; fin_cases j <;> rfl
  rw [hcomp, Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_two] at hc
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hc
  rw [hC] at hc
  have hc' : (c 0 + c 1 * tB) • (B -ᵥ A) + (c 1 * tD) • (D -ᵥ A) = 0 := by rw [← hc]; module
  have hlin := Fintype.linearIndependent_iff.mp hli ![c 0 + c 1 * tB, c 1 * tD]
    (by simpa [Fin.sum_univ_two] using hc')
  have hc1 : c 1 = 0 := (mul_eq_zero.mp (hlin 1)).resolve_right htD
  have hc0 : c 0 = 0 := by simpa [hc1] using hlin 0
  intro i; fin_cases i <;> assumption

private lemma affineIndependent_bcd_of_barycentric {A B C D : P}
    (h : AffineIndependent ℝ ![A, B, D]) {tA tB tD : ℝ} (htA : tA ≠ 0) (htsum : tA + tB + tD = 1)
    (hC : C -ᵥ A = tB • (B -ᵥ A) + tD • (D -ᵥ A)) :
    AffineIndependent ℝ ![B, C, D] := by
  let σ : Fin 3 ≃ Fin 3 :=
    ⟨![1, 2, 0], ![2, 0, 1], fun i ↦ by fin_cases i <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩
  have hbda : AffineIndependent ℝ ![B, D, A] := by
    have hc : ![A, B, D] ∘ σ = ![B, D, A] := by ext i; fin_cases i <;> rfl
    exact hc ▸ h.comp_embedding σ.toEmbedding
  have hCB : C -ᵥ B = tD • (D -ᵥ B) + tA • (A -ᵥ B) := by
    rw [← vsub_sub_vsub_cancel_right C B A, hC,
      show A -ᵥ B = -(B -ᵥ A) from (neg_vsub_eq_vsub_rev B A).symm,
      show D -ᵥ B = (D -ᵥ A) - (B -ᵥ A) from (vsub_sub_vsub_cancel_right D B A).symm,
      show tB = 1 - tA - tD by linarith]
    module
  have hBDC := affineIndependent_of_vsub_linearCombination hbda htA hCB
  have hc' : ![B, D, C] ∘ Equiv.swap (1 : Fin 3) 2 = ![B, C, D] := by ext i; fin_cases i <;> rfl
  exact hc' ▸ hBDC.comp_embedding (Equiv.swap (1 : Fin 3) 2).toEmbedding

/-- The three vertices `(A, B, D)` of a nonconvex acute quadrangle `ABCD` are non-collinear. -/
theorem IsNonconvexAcuteQuadrangle.not_collinear_abd {A B C D : P}
    (h : IsNonconvexAcuteQuadrangle A B C D) : ¬ Collinear ℝ ({A, B, D} : Set P) :=
  (not_collinear_iff_affineIndependent_quad A B D).mpr h.affineIndependent

/-- The three vertices `(A, B, C)` of a nonconvex acute quadrangle `ABCD` are non-collinear. -/
theorem IsNonconvexAcuteQuadrangle.not_collinear_abc {A B C D : P}
    (h : IsNonconvexAcuteQuadrangle A B C D) : ¬ Collinear ℝ ({A, B, C} : Set P) := by
  obtain ⟨_, _, tD, _, _, htD, _, hC⟩ := h.exists_barycentric
  exact (not_collinear_iff_affineIndependent_quad A B C).mpr
    (affineIndependent_of_vsub_linearCombination h.affineIndependent htD.ne' hC)

/-- The three vertices `(A, C, D)` of a nonconvex acute quadrangle `ABCD` are non-collinear. -/
theorem IsNonconvexAcuteQuadrangle.not_collinear_acd {A B C D : P}
    (h : IsNonconvexAcuteQuadrangle A B C D) : ¬ Collinear ℝ ({A, C, D} : Set P) := by
  obtain ⟨_, tB, _, _, htB, _, _, hC⟩ := h.exists_barycentric
  have hadb : AffineIndependent ℝ ![A, D, B] := by
    have hc : ![A, B, D] ∘ Equiv.swap (1 : Fin 3) 2 = ![A, D, B] := by ext i; fin_cases i <;> rfl
    exact hc ▸ h.affineIndependent.comp_embedding (Equiv.swap (1 : Fin 3) 2).toEmbedding
  have hadc := affineIndependent_of_vsub_linearCombination hadb htB.ne' (by rw [add_comm]; exact hC)
  have hc' : ![A, D, C] ∘ Equiv.swap (1 : Fin 3) 2 = ![A, C, D] := by ext i; fin_cases i <;> rfl
  exact (not_collinear_iff_affineIndependent_quad A C D).mpr
    (hc' ▸ hadc.comp_embedding (Equiv.swap (1 : Fin 3) 2).toEmbedding)

/-- The three vertices `(B, C, D)` of a nonconvex acute quadrangle `ABCD` are non-collinear. -/
theorem IsNonconvexAcuteQuadrangle.not_collinear_bcd {A B C D : P}
    (h : IsNonconvexAcuteQuadrangle A B C D) : ¬ Collinear ℝ ({B, C, D} : Set P) := by
  obtain ⟨tA, _, _, htA, _, _, hsum, hC⟩ := h.exists_barycentric
  exact (not_collinear_iff_affineIndependent_quad B C D).mpr
    (affineIndependent_bcd_of_barycentric h.affineIndependent htA.ne' hsum hC)

/-- In a nonconvex acute quadrangle `ABCD`, `A ≠ B`. -/
theorem IsNonconvexAcuteQuadrangle.ne_ab {A B C D : P} (h : IsNonconvexAcuteQuadrangle A B C D) :
    A ≠ B := ne₁₂_of_not_collinear h.not_collinear_abd

/-- In a nonconvex acute quadrangle `ABCD`, `A ≠ C`. -/
theorem IsNonconvexAcuteQuadrangle.ne_ac {A B C D : P} (h : IsNonconvexAcuteQuadrangle A B C D) :
    A ≠ C := ne₁₃_of_not_collinear h.not_collinear_abc

/-- In a nonconvex acute quadrangle `ABCD`, `A ≠ D`. -/
theorem IsNonconvexAcuteQuadrangle.ne_ad {A B C D : P} (h : IsNonconvexAcuteQuadrangle A B C D) :
    A ≠ D := ne₁₃_of_not_collinear h.not_collinear_abd

/-- In a nonconvex acute quadrangle `ABCD`, `B ≠ C`. -/
theorem IsNonconvexAcuteQuadrangle.ne_bc {A B C D : P} (h : IsNonconvexAcuteQuadrangle A B C D) :
    B ≠ C := ne₂₃_of_not_collinear h.not_collinear_abc

/-- In a nonconvex acute quadrangle `ABCD`, `B ≠ D`. -/
theorem IsNonconvexAcuteQuadrangle.ne_bd {A B C D : P} (h : IsNonconvexAcuteQuadrangle A B C D) :
    B ≠ D := ne₂₃_of_not_collinear h.not_collinear_abd

/-- In a nonconvex acute quadrangle `ABCD`, `C ≠ D`. -/
theorem IsNonconvexAcuteQuadrangle.ne_cd {A B C D : P} (h : IsNonconvexAcuteQuadrangle A B C D) :
    C ≠ D := ne₂₃_of_not_collinear h.not_collinear_acd

/-- In a nonconvex acute quadrangle `ABCD`, `0 < ∠ B A C`. -/
theorem IsNonconvexAcuteQuadrangle.angle_bac_pos {A B C D : P}
    (h : IsNonconvexAcuteQuadrangle A B C D) : 0 < ∠ B A C := by
  apply angle_pos_of_not_collinear
  rw [show ({B, A, C} : Set P) = {A, B, C} from Set.insert_comm B A {C}]
  exact h.not_collinear_abc

/-- In a nonconvex acute quadrangle `ABCD`, `0 < ∠ C A D`. -/
theorem IsNonconvexAcuteQuadrangle.angle_cad_pos {A B C D : P}
    (h : IsNonconvexAcuteQuadrangle A B C D) : 0 < ∠ C A D := by
  apply angle_pos_of_not_collinear
  rw [show ({C, A, D} : Set P) = {A, C, D} from Set.insert_comm C A {D}]
  exact h.not_collinear_acd

private lemma exists_sbtw_ray_ac_diag_bd {A B C D : P} (h : IsNonconvexAcuteQuadrangle A B C D) :
    ∃ X : P, Sbtw ℝ B X D ∧ Sbtw ℝ A C X := by
  obtain ⟨tA, tB, tD, htA, htB, htD, hsum, hC⟩ := h.exists_barycentric
  let s : ℝ := tB + tD
  have hs_pos : 0 < s := add_pos htB htD
  let X : P := AffineMap.lineMap B D (tD / s)
  have hBXD : Sbtw ℝ B X D :=
    sbtw_lineMap_iff.mpr ⟨h.ne_bd, div_pos htD hs_pos, (div_lt_one hs_pos).mpr (by linarith)⟩
  have hXA : X -ᵥ A = s⁻¹ • (C -ᵥ A) := by
    have hX_def : X -ᵥ A = (1 - tD / s) • (B -ᵥ A) + (tD / s) • (D -ᵥ A) := by
      dsimp only [X]
      rw [AffineMap.lineMap_apply, vadd_vsub_assoc, ← vsub_sub_vsub_cancel_right D B A]; module
    have h1 : 1 - tD / s = tB / s := by
      rw [eq_div_iff hs_pos.ne', sub_mul, one_mul, div_mul_cancel₀ _ hs_pos.ne']; ring
    rw [hX_def, h1, hC, smul_add, smul_smul, smul_smul, div_eq_inv_mul, div_eq_inv_mul]
  have hC_lineMap : C = AffineMap.lineMap A X s := by
    apply vsub_left_cancel (p := A)
    rw [AffineMap.lineMap_apply, vadd_vsub_assoc, vsub_self, add_zero, hXA, smul_smul,
      mul_inv_cancel₀ hs_pos.ne', one_smul]
  have hAX : A ≠ X := fun hEq ↦ h.not_collinear_abd (by
    rw [hEq, show ({X, B, D} : Set P) = {B, X, D} from Set.insert_comm X B {D}]
    exact hBXD.wbtw.collinear)
  exact ⟨X, hBXD, hC_lineMap ▸ sbtw_lineMap_iff.mpr ⟨hAX, hs_pos, by linarith⟩⟩

/-- In a nonconvex acute quadrangle `ABCD`, `∠ B A C + ∠ C A D = ∠ B A D`. -/
theorem IsNonconvexAcuteQuadrangle.angle_bac_add_cad_eq_bad {A B C D : P}
    (h : IsNonconvexAcuteQuadrangle A B C D) : ∠ B A C + ∠ C A D = ∠ B A D := by
  obtain ⟨X, hBXD, hACX⟩ := exists_sbtw_ray_ac_diag_bd h
  exact angle_add_angle_eq_of_sbtw_of_sameRay hBXD hACX.wbtw.sameRay_vsub_left.symm h.ne_ac.symm

/-- In a nonconvex acute quadrangle `ABCD`, `∠ B A C < π / 2`. -/
theorem IsNonconvexAcuteQuadrangle.angle_bac_lt_pi_div_two {A B C D : P}
    (h : IsNonconvexAcuteQuadrangle A B C D) : ∠ B A C < π / 2 := by
  linarith [h.angle_bac_add_cad_eq_bad, h.angle_cad_pos, h.angle_bad_lt]

/-- In a nonconvex acute quadrangle `ABCD`, `∠ C A D < π / 2`. -/
theorem IsNonconvexAcuteQuadrangle.angle_cad_lt_pi_div_two {A B C D : P}
    (h : IsNonconvexAcuteQuadrangle A B C D) : ∠ C A D < π / 2 := by
  linarith [h.angle_bac_add_cad_eq_bad, h.angle_bac_pos, h.angle_bad_lt]

/-- In a nonconvex acute quadrangle `ABCD`, `0 < ∠ A B C`. -/
theorem IsNonconvexAcuteQuadrangle.angle_abc_pos {A B C D : P}
    (h : IsNonconvexAcuteQuadrangle A B C D) : 0 < ∠ A B C :=
  angle_pos_of_not_collinear h.not_collinear_abc

/-- In a nonconvex acute quadrangle `ABCD`, `0 < ∠ A D C`. -/
theorem IsNonconvexAcuteQuadrangle.angle_adc_pos {A B C D : P}
    (h : IsNonconvexAcuteQuadrangle A B C D) : 0 < ∠ A D C := by
  apply angle_pos_of_not_collinear
  rw [show ({A, D, C} : Set P) = {A, C, D} by ext x; simp [or_comm]]; exact h.not_collinear_acd

/-- In a nonconvex acute quadrangle `ABCD`, `0 < ∠ B C A`. -/
theorem IsNonconvexAcuteQuadrangle.angle_bca_pos {A B C D : P}
    (h : IsNonconvexAcuteQuadrangle A B C D) : 0 < ∠ B C A := by
  apply angle_pos_of_not_collinear
  rw [show ({B, C, A} : Set P) = {A, B, C} by ext x; simp [or_comm, or_left_comm]]
  exact h.not_collinear_abc

/-- In a nonconvex acute quadrangle `ABCD`, `0 < ∠ D C A`. -/
theorem IsNonconvexAcuteQuadrangle.angle_dca_pos {A B C D : P}
    (h : IsNonconvexAcuteQuadrangle A B C D) : 0 < ∠ D C A := by
  apply angle_pos_of_not_collinear
  rw [show ({D, C, A} : Set P) = {A, C, D} by ext x; simp [or_comm, or_left_comm]]
  exact h.not_collinear_acd

/-- In a nonconvex acute quadrangle `ABCD`, `0 < ∠ B C D`. -/
theorem IsNonconvexAcuteQuadrangle.angle_bcd_pos {A B C D : P}
    (h : IsNonconvexAcuteQuadrangle A B C D) : 0 < ∠ B C D :=
  angle_pos_of_not_collinear h.not_collinear_bcd

/-- In a nonconvex acute quadrangle `ABCD`, `∠ B C D < π`. -/
theorem IsNonconvexAcuteQuadrangle.angle_bcd_lt_pi {A B C D : P}
    (h : IsNonconvexAcuteQuadrangle A B C D) : ∠ B C D < π :=
  angle_lt_pi_of_not_collinear h.not_collinear_bcd

/-- Reflex angle relations at `C` in a nonconvex acute quadrangle `ABCD`:
`π < ∠ B C A + ∠ A C D` and `∠ B C A + ∠ A C D + ∠ B C D = 2 * π`. -/
theorem IsNonconvexAcuteQuadrangle.reflex_angle_at_C {A B C D : P}
    (h : IsNonconvexAcuteQuadrangle A B C D) :
    π < ∠ B C A + ∠ A C D ∧ ∠ B C A + ∠ A C D + ∠ B C D = 2 * π := by
  obtain ⟨X, hBXD, hACX⟩ := exists_sbtw_ray_ac_diag_bd h
  have hpi : ∠ A C X = π := hACX.angle₁₂₃_eq_pi
  have hB : ∠ B C A + ∠ B C X = π := angle_add_angle_eq_pi_of_angle_eq_pi B hpi
  have hD : ∠ D C A + ∠ D C X = π := angle_add_angle_eq_pi_of_angle_eq_pi D hpi
  have hBCD : ∠ B C X + ∠ X C D = ∠ B C D := angle_add_angle_eq_of_sbtw hBXD
  have hsum : ∠ B C A + ∠ A C D + ∠ B C D = 2 * π := by
    rw [angle_comm A C D, ← hBCD, angle_comm X C D]; linarith
  exact ⟨by linarith [h.angle_bcd_lt_pi], hsum⟩

/-- Swapping `B` and `D` preserves `IsNonconvexAcuteQuadrangle`. -/
theorem IsNonconvexAcuteQuadrangle.symm {A B C D : P}
    (h : IsNonconvexAcuteQuadrangle A B C D) : IsNonconvexAcuteQuadrangle A D C B := by
  have hcomp : ![A, B, D] ∘ Equiv.swap (1 : Fin 3) 2 = ![A, D, B] := by ext i; fin_cases i <;> rfl
  have hadb : AffineIndependent ℝ ![A, D, B] :=
    hcomp ▸ h.affineIndependent.comp_embedding (Equiv.swap (1 : Fin 3) 2).toEmbedding
  have hint : C ∈ (triangleOfPoints hadb).interior := by
    have hre : triangleOfPoints hadb =
        (triangleOfPoints h.affineIndependent).reindex (Equiv.swap (1 : Fin 3) 2) := by
      ext i; fin_cases i <;> rfl
    rw [hre, Affine.Simplex.interior_reindex]; exact h.mem_interior
  refine ⟨hadb, hint, ?_, h.angle_adc_lt, h.angle_abc_lt⟩
  rw [angle_comm]; exact h.angle_bad_lt

end NonconvexAcuteQuadrangle

section AdmissibleAndCollinear

variable {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]

/-- A triangle `(X, Y, Z)` is admissible for the generalized Fagnano problem on quadrangle `ABCD` if
`X` lies on segment `AB`, `Y` lies on segment `AD`, and `Z` lies on `BC` or `CD`. -/
def IsAdmissibleGenFagnano (A B C D X Y Z : P) : Prop :=
  Wbtw ℝ A X B ∧ Wbtw ℝ A Y D ∧ (Wbtw ℝ B Z C ∨ Wbtw ℝ C Z D)

/-- Definitional unfolding of `IsAdmissibleGenFagnano`. -/
theorem isAdmissibleGenFagnano_def (A B C D X Y Z : P) :
    IsAdmissibleGenFagnano A B C D X Y Z =
      (Wbtw ℝ A X B ∧ Wbtw ℝ A Y D ∧ (Wbtw ℝ B Z C ∨ Wbtw ℝ C Z D)) := by rfl

/-- Equivalence unfolding of `IsAdmissibleGenFagnano`. -/
@[simp, grind =] theorem isAdmissibleGenFagnano_iff {A B C D X Y Z : P} :
    IsAdmissibleGenFagnano A B C D X Y Z ↔
      Wbtw ℝ A X B ∧ Wbtw ℝ A Y D ∧ (Wbtw ℝ B Z C ∨ Wbtw ℝ C Z D) := by rfl

/-- Symmetry swapping `B ↔ D` and `X ↔ Y` preserves `IsAdmissibleGenFagnano`. -/
theorem IsAdmissibleGenFagnano.symm {A B C D X Y Z : P}
    (h : IsAdmissibleGenFagnano A B C D X Y Z) : IsAdmissibleGenFagnano A D C B Y X Z :=
  ⟨h.2.1, h.1, h.2.2.elim (fun h1 ↦ Or.inr h1.symm) (fun h2 ↦ Or.inl h2.symm)⟩

/-- Degenerate boundary quadrangle where `A, B, D` are non-collinear and `C` lies strictly between
`B` and `D` (`∠ B C D = π`). -/
def IsCollinearAcuteQuadrangle (A B C D : P) : Prop :=
  ¬ Collinear ℝ ({A, B, D} : Set P) ∧ Sbtw ℝ B C D

/-- Definitional unfolding of `IsCollinearAcuteQuadrangle`. -/
theorem isCollinearAcuteQuadrangle_def (A B C D : P) :
    IsCollinearAcuteQuadrangle A B C D = (¬ Collinear ℝ ({A, B, D} : Set P) ∧ Sbtw ℝ B C D) := by
  rfl

/-- Equivalence unfolding of `IsCollinearAcuteQuadrangle`. -/
@[simp, grind =] theorem isCollinearAcuteQuadrangle_iff {A B C D : P} :
    IsCollinearAcuteQuadrangle A B C D ↔ ¬ Collinear ℝ ({A, B, D} : Set P) ∧ Sbtw ℝ B C D := by
  rfl

/-- In a collinear acute quadrangle `ABCD`, `(A, B, D)` are not collinear. -/
theorem IsCollinearAcuteQuadrangle.not_collinear {A B C D : P}
    (h : IsCollinearAcuteQuadrangle A B C D) : ¬ Collinear ℝ ({A, B, D} : Set P) := h.1

/-- In a collinear acute quadrangle `ABCD`, `C` lies strictly between `B` and `D`. -/
theorem IsCollinearAcuteQuadrangle.sbtw {A B C D : P}
    (h : IsCollinearAcuteQuadrangle A B C D) : Sbtw ℝ B C D := h.2

/-- In a collinear acute quadrangle `ABCD`, `C` lies weakly between `B` and `D`. -/
theorem IsCollinearAcuteQuadrangle.wbtw {A B C D : P}
    (h : IsCollinearAcuteQuadrangle A B C D) : Wbtw ℝ B C D := h.2.wbtw

/-- Symmetry swapping `B` and `D` preserves `IsCollinearAcuteQuadrangle`. -/
theorem IsCollinearAcuteQuadrangle.symm {A B C D : P}
    (h : IsCollinearAcuteQuadrangle A B C D) : IsCollinearAcuteQuadrangle A D C B := by
  refine ⟨?_, h.2.symm⟩
  have hset : ({A, D, B} : Set P) = {A, B, D} := by ext x; simp [or_comm]
  rw [hset]; exact h.1

private lemma wbtw_or_wbtw_iff_wbtw_of_wbtw {B C D Z : P} (hBCD : Wbtw ℝ B C D) :
    (Wbtw ℝ B Z C ∨ Wbtw ℝ C Z D) ↔ Wbtw ℝ B Z D := by
  constructor
  · exact fun h ↦ h.elim hBCD.trans_left hBCD.trans_right
  · intro hBZD
    obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := hBCD
    obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hBZD
    rcases le_total t s with hts | hst
    · left
      by_cases hs : s = 0
      · subst hs; obtain rfl : t = 0 := le_antisymm hts ht0; simp
      · have hspos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs)
        refine ⟨t / s, ⟨div_nonneg ht0 hs0, (div_le_one hspos).mpr hts⟩, ?_⟩
        rw [AffineMap.lineMap_apply, AffineMap.lineMap_apply, vadd_vsub, smul_smul,
          div_mul_cancel₀ _ hs, AffineMap.lineMap_apply]
    · right
      by_cases hs : s = 1
      · subst hs; obtain rfl : t = 1 := le_antisymm ht1 hst; simp
      · have hspos : 0 < 1 - s := sub_pos.mpr (lt_of_le_of_ne hs1 hs)
        refine ⟨(t - s) / (1 - s),
          ⟨div_nonneg (sub_nonneg.mpr hst) hspos.le,
            (div_le_one hspos).mpr (sub_le_sub_right ht1 s)⟩, ?_⟩
        apply vsub_left_cancel (p := B)
        rw [AffineMap.lineMap_apply, AffineMap.lineMap_apply, AffineMap.lineMap_apply,
          vadd_vsub_assoc, vadd_vsub, vsub_vadd_eq_vsub_sub,
          show D -ᵥ B - s • (D -ᵥ B) = (1 - s) • (D -ᵥ B) by module,
          smul_smul, div_mul_cancel₀ _ hspos.ne', ← add_smul, sub_add_cancel, vadd_vsub]

/-- When `Wbtw ℝ B C D`, generalized Fagnano admissibility for `ABCD` coincides with being
inscribed in `△ABD` (with vertices `(Z, Y, X)` on `(BD, DA, AB)`). -/
theorem isAdmissibleGenFagnano_iff_isInscribedInTriangle_of_wbtw {A B C D X Y Z : P}
    (hBCD : Wbtw ℝ B C D) :
    IsAdmissibleGenFagnano A B C D X Y Z ↔ IsInscribedInTriangle A B D Z Y X := by
  simp only [isAdmissibleGenFagnano_iff, isInscribedInTriangle_iff, wbtw_comm (x := D) (z := A),
    wbtw_or_wbtw_iff_wbtw_of_wbtw hBCD]
  tauto

end AdmissibleAndCollinear

end Papers.arxiv_2601_11552
