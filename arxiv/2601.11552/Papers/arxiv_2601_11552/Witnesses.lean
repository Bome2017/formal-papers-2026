module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Triloki Nath and Manohar Choudhary, "Minimal Perimeter Triangle in Nonconvex Quadrangle:
Generalized Fagnano Problem", arXiv:2601.11552, https://arxiv.org/abs/2601.11552. Original paper
copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2601_11552/README.md. -/

public import Papers.arxiv_2601_11552.MainTheorem
public import Papers.arxiv_2601_11552.TriangleInequalities

/-!
# Planar Witnesses and Proof-Step Counterexamples (`arXiv:2601.11552`)

Concrete non-degenerate planar witnesses in `EuclideanSpace ℝ (Fin 2)` and `ℂ` demonstrating
joint satisfiability of every hypothesis bundle in the classical and generalized Fagnano theorems,
together with Lean counterexamples for the Fact 2 proof-step assumption and the Case 3–4 wording
and collinear equality edge cases in Triloki Nath and Manohar Choudhary, *Minimal Perimeter Triangle
in Nonconvex Quadrangle: Generalized Fagnano Problem*
(`FNC_Final_Draft.tex`).

## Main declarations

* `Papers.arxiv_2601_11552.acuteTriangleWitness`: acute triangle in `EuclideanSpace ℝ (Fin 2)`.
* `Papers.arxiv_2601_11552.caseAQuadWitness`, `Papers.arxiv_2601_11552.caseBQuadWitness`,
  `Papers.arxiv_2601_11552.caseBSymmQuadWitness`,
  `Papers.arxiv_2601_11552.collinearQuadWitness`: nonconvex acute quadrangles covering Case (A),
  Case (B1), Case (B2), and the collinear boundary case.
* `Papers.arxiv_2601_11552.caseAQuadWitness_polygon_isSimple`,
  `Papers.arxiv_2601_11552.caseBQuadWitness_polygon_isSimple`: polygon simplicity checks in
  `EuclideanSpace ℝ (Fin 2)` and `ℂ`.
* `Papers.arxiv_2601_11552.fact2_proof_largest_side_counterexample`: counterexample showing the
  altitude foot from `A` onto `BC` can lie outside segment `BC` when `BC` is fixed (line 232).
* `Papers.arxiv_2601_11552.caseA_errata_counterexample`: counterexamples witnessing the Case 3
  `Y = N` boundary ambiguity and collinear equality `|XY| = |XZ| + |ZY|` in Cases 3–4
  (lines 395, 404, 418).

## Source correspondence

* Section 4, Fact 2 proof step (line 232): `fact2_proof_largest_side_counterexample`.
* Section 4, Case (A) proof (lines 395, 404, 418): `caseA_errata_counterexample`.
* Joint satisfiability of Theorem `\label{classicalFagnanoTheorem}`, Theorem `\label{maintheorem}`,
  and the collinear boundary remark: `acuteTriangleWitness`, `caseAQuadWitness`, `caseBQuadWitness`,
  `caseBSymmQuadWitness`, `collinearQuadWitness`.

## Formalization Notes

See [`README.md#formalization-notes`](../../README.md#formalization-notes) for detailed explanations
of
`fact2_proof_largest_side_counterexample` and `caseA_errata_counterexample`.
-/

public section

namespace Papers.arxiv_2601_11552

open EuclideanGeometry
open scoped Real EuclideanGeometry RealInnerProductSpace

section PlanarHelpers

private lemma angle_lt_pi_div_two_iff_inner_pos_fin2 (A B C : EuclideanSpace ℝ (Fin 2)) :
    ∠ A B C < π / 2 ↔ 0 < ⟪A -ᵥ B, C -ᵥ B⟫ := by
  rw [angle, ← not_le, ← not_le, InnerProductGeometry.inner_nonpos_iff_pi_div_two_le_angle]

private lemma inner_fin_two (x y : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp only [star_trivial, mul_comm]

private lemma affineIndependent_fin2_of_det_ne_zero {A B D : EuclideanSpace ℝ (Fin 2)}
    (hdet : (B 0 - A 0) * (D 1 - A 1) - (B 1 - A 1) * (D 0 - A 0) ≠ 0) :
    AffineIndependent ℝ ![A, B, D] := by
  let e : Fin 2 ≃ {k : Fin 3 // k ≠ 0} :=
    ⟨fun j ↦ ⟨j.succ, Fin.succ_ne_zero j⟩, fun ⟨k, hk⟩ ↦ k.pred hk,
      fun j ↦ Fin.pred_succ j, fun ⟨k, hk⟩ ↦ Subtype.ext (Fin.succ_pred k hk)⟩
  rw [affineIndependent_iff_linearIndependent_vsub ℝ ![A, B, D] 0, ← linearIndependent_equiv e]
  have hcomp : ((fun k : {k : Fin 3 // k ≠ 0} ↦ ![A, B, D] k -ᵥ ![A, B, D] 0) ∘ e) =
      ![B - A, D - A] := by ext j; fin_cases j <;> rfl
  rw [hcomp, Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_two] at hc
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hc
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hc
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul] at h0 h1
  have hc0 : c 0 * ((B 0 - A 0) * (D 1 - A 1) - (B 1 - A 1) * (D 0 - A 0)) = 0 := by
    linear_combination (D 1 - A 1) * h0 - (D 0 - A 0) * h1
  have hc1 : c 1 * ((B 0 - A 0) * (D 1 - A 1) - (B 1 - A 1) * (D 0 - A 0)) = 0 := by
    linear_combination -(B 1 - A 1) * h0 + (B 0 - A 0) * h1
  intro i; fin_cases i
  · exact (mul_eq_zero.mp hc0).resolve_right hdet
  · exact (mul_eq_zero.mp hc1).resolve_right hdet

private lemma isNonconvexAcuteQuadrangle_fin2 {A B C D : EuclideanSpace ℝ (Fin 2)}
    (w₀ w₁ w₂ : ℝ) (hw₀ : 0 < w₀) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hsum : w₀ + w₁ + w₂ = 1)
    (hC₀ : C 0 = w₀ * A 0 + w₁ * B 0 + w₂ * D 0)
    (hC₁ : C 1 = w₀ * A 1 + w₁ * B 1 + w₂ * D 1)
    (hdet : (B 0 - A 0) * (D 1 - A 1) - (B 1 - A 1) * (D 0 - A 0) ≠ 0)
    (hA : 0 < (B 0 - A 0) * (D 0 - A 0) + (B 1 - A 1) * (D 1 - A 1))
    (hB : 0 < (A 0 - B 0) * (C 0 - B 0) + (A 1 - B 1) * (C 1 - B 1))
    (hD : 0 < (A 0 - D 0) * (C 0 - D 0) + (A 1 - D 1) * (C 1 - D 1)) :
    IsNonconvexAcuteQuadrangle A B C D := by
  have hind : AffineIndependent ℝ ![A, B, D] := affineIndependent_fin2_of_det_ne_zero hdet
  refine isNonconvexAcuteQuadrangle_iff.mpr ⟨hind, ?_, ?_, ?_, ?_⟩
  · refine ⟨![w₀, w₁, w₂], by simp [Fin.sum_univ_three]; linarith, fun i ↦ ?_, ?_⟩
    · fin_cases i
      · exact ⟨hw₀, by dsimp; linarith⟩
      · exact ⟨hw₁, by dsimp; linarith⟩
      · exact ⟨hw₂, by dsimp; linarith⟩
    · have hw1 : ∑ i : Fin 3, ![w₀, w₁, w₂] i = 1 := by simp [Fin.sum_univ_three]; linarith
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1, Fin.sum_univ_three]
      ext j; fin_cases j <;> simp [triangleOfPoints_points_zero, triangleOfPoints_points_one,
        triangleOfPoints_points_two, hC₀, hC₁]
  · rw [angle_lt_pi_div_two_iff_inner_pos_fin2, vsub_eq_sub, vsub_eq_sub, inner_fin_two]
    simpa [PiLp.sub_apply] using hA
  · rw [angle_lt_pi_div_two_iff_inner_pos_fin2, vsub_eq_sub, vsub_eq_sub, inner_fin_two]
    simpa [PiLp.sub_apply] using hB
  · rw [angle_lt_pi_div_two_iff_inner_pos_fin2, vsub_eq_sub, vsub_eq_sub, inner_fin_two]
    simpa [PiLp.sub_apply] using hD

private lemma dist_fin2_eq {x y : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 ≤ r)
    (hsq : (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 = r ^ 2) : dist x y = r := by
  refine (sq_eq_sq₀ dist_nonneg hr).mp ?_
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simpa [PiLp.sub_apply] using hsq

private lemma sbtw_fin2_of_coords {P Q R : EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hPQ : P 0 ≠ Q 0) (ht0 : 0 < t) (ht1 : t < 1)
    (hr0 : R 0 = (1 - t) * P 0 + t * Q 0) (hr1 : R 1 = (1 - t) * P 1 + t * Q 1) :
    Sbtw ℝ P R Q := by
  have hline : R = AffineMap.lineMap P Q t := by
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
    ext i
    fin_cases i
    · change R 0 = (t • (Q - P) + P) 0
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      linarith
    · change R 1 = (t • (Q - P) + P) 1
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      linarith
  rw [hline, sbtw_lineMap_iff]
  exact ⟨fun hEq ↦ hPQ (congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hEq), ht0, ht1⟩

end PlanarHelpers

/-! ### Concrete Non-Degenerate Planar Witnesses -/

section PlanarWitnesses

/-- Positive acute-triangle witness in `EuclideanSpace ℝ (Fin 2)`:
`A = (0, 0)`, `B = (4, 0)`, `C = (1, 3)` satisfies `IsAcuteTriangle A B C`. -/
theorem acuteTriangleWitness :
    IsAcuteTriangle (!₂[(0 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) !₂[4, 0] !₂[1, 3] := by
  rw [isAcuteTriangle_iff_inner_pos]
  simp only [vsub_eq_sub, inner_fin_two, PiLp.sub_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  norm_num

/-- Non-degenerate Case (A) nonconvex acute quadrangle witness in `EuclideanSpace ℝ (Fin 2)`:
`A = (0, 0)`, `B = (4, 2)`, `C = (2, 0)`, `D = (4, -2)` satisfies `IsNonconvexAcuteQuadrangle`,
has perpendicular intersections `M = (2, 1)` on `AB` and `N = (2, -1)` on `AD`, unique minimal
admissible triangle `((6 / 5, 3 / 5), (6 / 5, -3 / 5), (2, 0))` of perimeter `16 / 5`, and
`16 / 5 < 4 = 2 * dist M N`. -/
theorem caseAQuadWitness :
    let A : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
    let B : EuclideanSpace ℝ (Fin 2) := !₂[4, 2]
    let C : EuclideanSpace ℝ (Fin 2) := !₂[2, 0]
    let D : EuclideanSpace ℝ (Fin 2) := !₂[4, -2]
    let M := perpOnRayAB A B C
    let N := perpOnRayAD A D C
    let P₀ := orthicFoot N A M
    let Q₀ := orthicFoot M A N
    IsNonconvexAcuteQuadrangle A B C D ∧
      Wbtw ℝ A M B ∧ Wbtw ℝ A N D ∧
      M = !₂[2, 1] ∧ N = !₂[2, -1] ∧
      (P₀, Q₀, C) = (!₂[6 / 5, 3 / 5], !₂[6 / 5, -3 / 5], !₂[2, 0]) ∧
      trianglePerimeter P₀ Q₀ C = 16 / 5 ∧
      2 * dist M N = 4 ∧
      trianglePerimeter P₀ Q₀ C < 2 * dist M N ∧
      IsAdmissibleGenFagnano A B C D P₀ Q₀ C ∧
      (∀ X Y Z, IsAdmissibleGenFagnano A B C D X Y Z →
        16 / 5 ≤ trianglePerimeter X Y Z ∧
        (16 / 5 = trianglePerimeter X Y Z ↔
          X = !₂[6 / 5, 3 / 5] ∧ Y = !₂[6 / 5, -3 / 5] ∧ Z = !₂[2, 0])) := by
  intro A B C D M N P₀ Q₀
  have hquad : IsNonconvexAcuteQuadrangle A B C D := by
    refine isNonconvexAcuteQuadrangle_fin2 (1 / 2) (1 / 4) (1 / 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    all_goals simp only [A, B, C, D, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have hM_eq : M = !₂[2, 1] := by
    dsimp only [M]
    rw [perpOnRayAB_def, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, inner_fin_two,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    ext i; fin_cases i <;>
      simp [A, B, C, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply] <;> norm_num
  have hN_eq : N = !₂[2, -1] := by
    dsimp only [N]
    rw [perpOnRayAD_def, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, inner_fin_two,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    ext i; fin_cases i <;>
      simp [A, C, D, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply] <;> norm_num
  have hM_wbtw : Wbtw ℝ A M B := by
    rw [hM_eq]
    refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
    ext i; fin_cases i <;> simp [A, B]; norm_num
  have hN_wbtw : Wbtw ℝ A N D := by
    rw [hN_eq]
    refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
    ext i; fin_cases i <;> simp [A, D]; norm_num
  have hP₀_eq : P₀ = !₂[6 / 5, 3 / 5] := by
    dsimp only [P₀]
    rw [orthicFoot_eq_lineMap, hM_eq, hN_eq, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
      inner_fin_two, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    ext i; fin_cases i <;>
      simp [A, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply] <;> norm_num
  have hQ₀_eq : Q₀ = !₂[6 / 5, -3 / 5] := by
    dsimp only [Q₀]
    rw [orthicFoot_eq_lineMap, hM_eq, hN_eq, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
      inner_fin_two, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    ext i; fin_cases i <;>
      simp [A, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply] <;> norm_num
  have hper_eq : trianglePerimeter P₀ Q₀ C = 16 / 5 := by
    rw [trianglePerimeter_def, hP₀_eq, hQ₀_eq]
    have hd1 : dist (!₂[6 / 5, 3 / 5] : EuclideanSpace ℝ (Fin 2)) !₂[6 / 5, -3 / 5] = 6 / 5 := by
      refine dist_fin2_eq (by norm_num) ?_
      simp; norm_num
    have hd2 : dist (!₂[6 / 5, -3 / 5] : EuclideanSpace ℝ (Fin 2)) C = 1 := by
      refine dist_fin2_eq (by norm_num) ?_
      simp [C]; norm_num
    have hd3 : dist C (!₂[6 / 5, 3 / 5] : EuclideanSpace ℝ (Fin 2)) = 1 := by
      refine dist_fin2_eq (by norm_num) ?_
      simp [C]; norm_num
    rw [hd1, hd2, hd3]
    norm_num
  have h2MN : 2 * dist M N = 4 := by
    have hd : dist M N = 2 := by
      rw [hM_eq, hN_eq]
      refine dist_fin2_eq (by norm_num) ?_
      simp; norm_num
    rw [hd]; norm_num
  have hadm₀ := caseA_orthic_isAdmissible hquad hM_wbtw hN_wbtw
  refine ⟨hquad, hM_wbtw, hN_wbtw, hM_eq, hN_eq, Prod.ext hP₀_eq (Prod.ext hQ₀_eq rfl),
    hper_eq, h2MN, by linarith, hadm₀, fun X Y Z hadm ↦ ?_⟩
  have hmin := caseA_minPerimeter hquad hM_wbtw hN_wbtw hadm
  change trianglePerimeter P₀ Q₀ C ≤ trianglePerimeter X Y Z ∧
    (trianglePerimeter P₀ Q₀ C = trianglePerimeter X Y Z ↔ X = P₀ ∧ Y = Q₀ ∧ Z = C) at hmin
  rw [hper_eq, hP₀_eq, hQ₀_eq] at hmin
  exact hmin

/-- Non-degenerate Case (B1) nonconvex acute quadrangle witness in `EuclideanSpace ℝ (Fin 2)`:
`A = (0, 0)`, `B = (3, 3)`, `C = (4, 0)`, `D = (10, -6)` satisfies `IsNonconvexAcuteQuadrangle`,
the perpendicular to `AC` at `C` misses `AB` and meets `AD`, and `extBCtoAD h = (5, -3)`. -/
theorem caseBQuadWitness :
    let A : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
    let B : EuclideanSpace ℝ (Fin 2) := !₂[3, 3]
    let C : EuclideanSpace ℝ (Fin 2) := !₂[4, 0]
    let D : EuclideanSpace ℝ (Fin 2) := !₂[10, -6]
    ∃ h : IsNonconvexAcuteQuadrangle A B C D,
      ¬ Wbtw ℝ A (perpOnRayAB A B C) B ∧
      Wbtw ℝ A (perpOnRayAD A D C) D ∧
      extBCtoAD h = !₂[5, -3] ∧
      IsAdmissibleGenFagnano A B C D
        (orthicFoot !₂[5, -3] A B) (orthicFoot B !₂[5, -3] A) (orthicFoot A B !₂[5, -3]) ∧
      (∀ X Y Z, IsAdmissibleGenFagnano A B C D X Y Z →
        trianglePerimeter (orthicFoot !₂[5, -3] A B) (orthicFoot B !₂[5, -3] A)
          (orthicFoot A B !₂[5, -3]) ≤ trianglePerimeter X Y Z) ∧
      trianglePerimeter (orthicFoot !₂[5, -3] A B) (orthicFoot B !₂[5, -3] A)
        (orthicFoot A B !₂[5, -3]) < 2 * dist B !₂[5, -3] := by
  intro A B C D
  have hquad : IsNonconvexAcuteQuadrangle A B C D := by
    refine isNonconvexAcuteQuadrangle_fin2 (1 / 4) (1 / 2) (1 / 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    all_goals simp only [A, B, C, D, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have hM_not : ¬ Wbtw ℝ A (perpOnRayAB A B C) B := by
    rw [perpOnRayAB_wbtw_iff_inner_nonneg hquad, vsub_eq_sub, vsub_eq_sub, inner_fin_two, not_le]
    simp only [A, B, C, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hN_wbtw : Wbtw ℝ A (perpOnRayAD A D C) D := by
    rw [perpOnRayAD_wbtw_iff_inner_nonneg hquad, vsub_eq_sub, vsub_eq_sub, inner_fin_two]
    simp only [A, C, D, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hW_eq : extBCtoAD hquad = !₂[5, -3] := by
    refine (extBCtoAD_eq hquad ?_ ?_).symm
    · have hAD : (!₂[5, -3] : EuclideanSpace ℝ (Fin 2)) = AffineMap.lineMap A D (1 / 2 : ℝ) := by
        rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
        ext i; fin_cases i <;> simp [A, D] <;> norm_num
      rw [hAD, sbtw_lineMap_iff]
      refine ⟨?_, by norm_num, by norm_num⟩
      intro heq
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
      simp [A, D] at h0
    · have hBC : C = AffineMap.lineMap B (!₂[5, -3] : EuclideanSpace ℝ (Fin 2)) (1 / 2 : ℝ) := by
        rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
        ext i; fin_cases i <;> simp [B, C] <;> norm_num
      rw [hBC, sbtw_lineMap_iff]
      refine ⟨?_, by norm_num, by norm_num⟩
      intro heq
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
      simp [B] at h0
  have hadm₀ : IsAdmissibleGenFagnano A B C D (orthicFoot !₂[5, -3] A B)
      (orthicFoot B !₂[5, -3] A) (orthicFoot A B !₂[5, -3]) := by
    have h' := caseB_orthic_isAdmissible hquad hM_not
    rw [hW_eq, orthicFoot_comm B A !₂[5, -3]] at h'
    exact h'
  refine ⟨hquad, hM_not, hN_wbtw, hW_eq, hadm₀, fun X Y Z hadm ↦ ?_, ?_⟩
  · have hmin := (caseB_minPerimeter hquad hM_not hadm).1
    rwa [hW_eq] at hmin
  · have hlt := caseB_minPerimeter_lt_two_mul_dist hquad hM_not
    rwa [hW_eq] at hlt

/-- Non-degenerate symmetric Case (B2) nonconvex acute quadrangle witness in
`EuclideanSpace ℝ (Fin 2)`: `A = (0, 0)`, `B = (10, -6)`, `C = (4, 0)`, `D = (3, 3)` satisfies
`IsNonconvexAcuteQuadrangle`, and the perpendicular to `AC` at `C` meets `AB` and misses `AD`. -/
theorem caseBSymmQuadWitness :
    let A : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
    let B : EuclideanSpace ℝ (Fin 2) := !₂[10, -6]
    let C : EuclideanSpace ℝ (Fin 2) := !₂[4, 0]
    let D : EuclideanSpace ℝ (Fin 2) := !₂[3, 3]
    ∃ h : IsNonconvexAcuteQuadrangle A B C D,
      Wbtw ℝ A (perpOnRayAB A B C) B ∧
      ¬ Wbtw ℝ A (perpOnRayAD A D C) D ∧
      extBCtoAD h.symm = !₂[5, -3] := by
  obtain ⟨hquad, hM_not, hN_wbtw, hW_eq, _⟩ := caseBQuadWitness
  refine ⟨hquad.symm, ?_, ?_, hW_eq⟩
  · simpa only [perpOnRayAD_def, perpOnRayAB_def] using hN_wbtw
  · simpa only [perpOnRayAD_def, perpOnRayAB_def] using hM_not

/-- Degenerate collinear boundary witness in `EuclideanSpace ℝ (Fin 2)`:
`A = (0, 0)`, `B = (4, 0)`, `C = (5 / 2, 3 / 2)`, `D = (1, 3)` satisfies
`IsCollinearAcuteQuadrangle A B C D ∧ IsAcuteTriangle A B D`. -/
theorem collinearQuadWitness :
    let A : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
    let B : EuclideanSpace ℝ (Fin 2) := !₂[4, 0]
    let C : EuclideanSpace ℝ (Fin 2) := !₂[5 / 2, 3 / 2]
    let D : EuclideanSpace ℝ (Fin 2) := !₂[1, 3]
    IsCollinearAcuteQuadrangle A B C D ∧ IsAcuteTriangle A B D := by
  intro A B C D
  have hacute : IsAcuteTriangle A B D := acuteTriangleWitness
  have hBC : C = AffineMap.lineMap B D (1 / 2 : ℝ) := by
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
    ext i; fin_cases i <;> simp [B, C, D] <;> norm_num
  have hBCD : Sbtw ℝ B C D := by
    rw [hBC, sbtw_lineMap_iff]
    exact ⟨hacute.ne_bc, by norm_num, by norm_num⟩
  exact ⟨isCollinearAcuteQuadrangle_iff.mpr ⟨hacute.not_collinear, hBCD⟩, hacute⟩

/-- Polygon simplicity check for `caseAQuadWitness` in both `EuclideanSpace ℝ (Fin 2)` and `ℂ`
(via `Complex.orthonormalBasisOneI.repr.symm`). -/
theorem caseAQuadWitness_polygon_isSimple :
    let A : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
    let B : EuclideanSpace ℝ (Fin 2) := !₂[4, 2]
    let C : EuclideanSpace ℝ (Fin 2) := !₂[2, 0]
    let D : EuclideanSpace ℝ (Fin 2) := !₂[4, -2]
    (⟨![A, B, C, D]⟩ : Polygon (EuclideanSpace ℝ (Fin 2)) 4).IsSimple ℝ ∧
      (⟨![0, 4 + 2 * Complex.I, 2, 4 - 2 * Complex.I]⟩ : Polygon ℂ 4).IsSimple ℝ := by
  obtain ⟨hquad, _⟩ := caseAQuadWitness
  refine ⟨hquad.polygon_isSimple, ?_⟩
  have heq : (⟨![0, 4 + 2 * Complex.I, 2, 4 - 2 * Complex.I]⟩ : Polygon ℂ 4) =
      (⟨![!₂[(0 : ℝ), 0], !₂[4, 2], !₂[2, 0], !₂[4, -2]]⟩ :
        Polygon (EuclideanSpace ℝ (Fin 2)) 4).map Complex.orthonormalBasisOneI.repr.symm := by
    congr 1; ext i; fin_cases i <;>
      simp [Complex.orthonormalBasisOneI_repr_symm_apply]; ring
  rw [heq]
  exact hquad.map_complex_polygon_isSimple

/-- Polygon simplicity check for `caseBQuadWitness` in both `EuclideanSpace ℝ (Fin 2)` and `ℂ`
(via `Complex.orthonormalBasisOneI.repr.symm`). -/
theorem caseBQuadWitness_polygon_isSimple :
    let A : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
    let B : EuclideanSpace ℝ (Fin 2) := !₂[3, 3]
    let C : EuclideanSpace ℝ (Fin 2) := !₂[4, 0]
    let D : EuclideanSpace ℝ (Fin 2) := !₂[10, -6]
    (⟨![A, B, C, D]⟩ : Polygon (EuclideanSpace ℝ (Fin 2)) 4).IsSimple ℝ ∧
      (⟨![0, 3 + 3 * Complex.I, 4, 10 - 6 * Complex.I]⟩ : Polygon ℂ 4).IsSimple ℝ := by
  obtain ⟨hquad, _⟩ := caseBQuadWitness
  refine ⟨hquad.polygon_isSimple, ?_⟩
  have heq : (⟨![0, 3 + 3 * Complex.I, 4, 10 - 6 * Complex.I]⟩ : Polygon ℂ 4) =
      (⟨![!₂[(0 : ℝ), 0], !₂[3, 3], !₂[4, 0], !₂[10, -6]]⟩ :
        Polygon (EuclideanSpace ℝ (Fin 2)) 4).map Complex.orthonormalBasisOneI.repr.symm := by
    congr 1; ext i; fin_cases i <;>
      simp [Complex.orthonormalBasisOneI_repr_symm_apply]; ring
  rw [heq]
  exact hquad.map_complex_polygon_isSimple

end PlanarWitnesses

/-! ### Source Proof-Step Counterexamples -/

section Counterexamples

/-- Counterexample in `EuclideanSpace ℝ (Fin 2)` showing that when base `BC` of an affinely
independent triangle `△ABC` is not the largest side, the altitude foot `orthicFoot A B C` need
not lie on segment `BC`: for `A = (-1, 1)`, `B = (0, 0)`, `C = (1, 0)`, and interior point
`E = (0, 1 / 4)` of `△ABC`, `E ∈ (triangleOfPoints h).interior`, `dist B C < dist A B`, and
`¬ Wbtw ℝ B (orthicFoot A B C) C`, while `trianglePerimeter E B C < trianglePerimeter A B C`
still holds. -/
theorem fact2_proof_largest_side_counterexample :
    let A : EuclideanSpace ℝ (Fin 2) := !₂[-1, 1]
    let B : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
    let C : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let E : EuclideanSpace ℝ (Fin 2) := !₂[0, 1 / 4]
    (∃ h : AffineIndependent ℝ ![A, B, C], E ∈ (triangleOfPoints h).interior) ∧
      dist B C < dist A B ∧
      ¬ Wbtw ℝ B (orthicFoot A B C) C ∧
      trianglePerimeter E B C < trianglePerimeter A B C := by
  intro A B C E
  have haff : AffineIndependent ℝ ![A, B, C] :=
    affineIndependent_fin2_of_det_ne_zero (by simp [A, B, C])
  let w : Fin 3 → ℝ := ![1 / 4, 1 / 2, 1 / 4]
  have hw1 : ∑ i : Fin 3, w i = 1 := by
    rw [Fin.sum_univ_three]
    dsimp [w]
    norm_num
  have hE : E ∈ (triangleOfPoints haff).interior := by
    refine ⟨w, hw1, fun i ↦ ?_, ?_⟩
    · fin_cases i <;> dsimp [w] <;> norm_num
    · rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1, Fin.sum_univ_three]
      ext j
      fin_cases j <;> simp [w, triangleOfPoints_points_zero, triangleOfPoints_points_one,
        triangleOfPoints_points_two, A, B, C, E]
  have hdist : dist B C < dist A B := by
    refine (sq_lt_sq₀ dist_nonneg dist_nonneg).mp ?_
    simp only [dist_eq_norm, ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, Fin.sum_univ_two, star_trivial, PiLp.sub_apply, A, B, C,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hbc : B ≠ C := by
    intro heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    simp [B, C] at h0
  have hfoot : ¬ Wbtw ℝ B (orthicFoot A B C) C := by
    rw [wbtw_orthicFoot_iff_inner_nonneg hbc, not_and_or]
    left
    rw [not_le, vsub_eq_sub, vsub_eq_sub, inner_fin_two]
    simp only [PiLp.sub_apply, A, B, C, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  exact ⟨⟨haff, hE⟩, hdist, hfoot, fact_two_triangle_interior_perimeter_lt hE⟩

/-- Planar configurations on `A = (0, 0)`, `B = (4, 2)`, `C = (2, 0)`, `D = (4, -2)` in
`EuclideanSpace ℝ (Fin 2)` (with `M = (2, 1)` on `AB` and `N = (2, -1)` on `AD`):
* `(X₀, Y₀, Z₀) = ((1, 1/2), (2, -1), (3, 1))` is admissible with `X₀` strictly between `A` and
  `M`, `Y₀ = N`, `¬ Sbtw ℝ A Y₀ N`, and acute angle `∠ N M X₀ < π / 2`;
* `(X₃, Y₃, Z₃) = ((7/2, 7/4), (3/2, -3/4), (5/2, 1/2))` satisfies strict mixed order
  `Sbtw ℝ M X₃ B`, `Sbtw ℝ A Y₃ N`, `Sbtw ℝ B Z₃ C`, while
  `¬ (dist Y₃ X₃ < dist X₃ Z₃ + dist Y₃ Z₃)`;
* `(X₄, Y₄, Z₄) = ((3, 3/2), (3, -3/2), (3, 1))` satisfies strict extended order `Sbtw ℝ M X₄ B`,
  `Sbtw ℝ N Y₄ D`, `Sbtw ℝ B Z₄ C`, while `¬ (dist X₄ Y₄ < dist X₄ Z₄ + dist Z₄ Y₄)`. -/
theorem caseA_errata_counterexample :
    let A : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
    let B : EuclideanSpace ℝ (Fin 2) := !₂[4, 2]
    let C : EuclideanSpace ℝ (Fin 2) := !₂[2, 0]
    let D : EuclideanSpace ℝ (Fin 2) := !₂[4, -2]
    let M := perpOnRayAB A B C
    let N := perpOnRayAD A D C
    let X₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 1 / 2]
    let Y₀ : EuclideanSpace ℝ (Fin 2) := !₂[2, -1]
    let Z₀ : EuclideanSpace ℝ (Fin 2) := !₂[3, 1]
    let X₃ : EuclideanSpace ℝ (Fin 2) := !₂[7 / 2, 7 / 4]
    let Y₃ : EuclideanSpace ℝ (Fin 2) := !₂[3 / 2, -3 / 4]
    let Z₃ : EuclideanSpace ℝ (Fin 2) := !₂[5 / 2, 1 / 2]
    let X₄ : EuclideanSpace ℝ (Fin 2) := !₂[3, 3 / 2]
    let Y₄ : EuclideanSpace ℝ (Fin 2) := !₂[3, -3 / 2]
    let Z₄ : EuclideanSpace ℝ (Fin 2) := !₂[3, 1]
    IsNonconvexAcuteQuadrangle A B C D ∧
      Wbtw ℝ A M B ∧ Wbtw ℝ A N D ∧
      IsAdmissibleGenFagnano A B C D X₀ Y₀ Z₀ ∧
      Sbtw ℝ A X₀ M ∧ Y₀ = N ∧ ¬ Sbtw ℝ A Y₀ N ∧ ∠ N M X₀ < π / 2 ∧
      IsAdmissibleGenFagnano A B C D X₃ Y₃ Z₃ ∧
      Sbtw ℝ A M X₃ ∧ Sbtw ℝ M X₃ B ∧ Sbtw ℝ A Y₃ N ∧ Sbtw ℝ B Z₃ C ∧
      ¬ (dist Y₃ X₃ < dist X₃ Z₃ + dist Y₃ Z₃) ∧
      IsAdmissibleGenFagnano A B C D X₄ Y₄ Z₄ ∧
      Sbtw ℝ M X₄ B ∧ Sbtw ℝ N Y₄ D ∧ Sbtw ℝ B Z₄ C ∧
      ¬ (dist X₄ Y₄ < dist X₄ Z₄ + dist Z₄ Y₄) := by
  intro A B C D M N X₀ Y₀ Z₀ X₃ Y₃ Z₃ X₄ Y₄ Z₄
  have hquad : IsNonconvexAcuteQuadrangle A B C D := by
    refine isNonconvexAcuteQuadrangle_fin2 (1 / 2) (1 / 4) (1 / 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    all_goals simp only [A, B, C, D, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have hM_eq : M = !₂[2, 1] := by
    dsimp only [M]
    rw [perpOnRayAB_def, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, inner_fin_two,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    ext i; fin_cases i <;>
      simp [A, B, C, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply] <;> norm_num
  have hN_eq : N = !₂[2, -1] := by
    dsimp only [N]
    rw [perpOnRayAD_def, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, inner_fin_two,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    ext i; fin_cases i <;>
      simp [A, C, D, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply] <;> norm_num
  have hM_wbtw : Wbtw ℝ A M B := by
    rw [hM_eq]
    exact (sbtw_fin2_of_coords (P := A) (Q := B) (R := !₂[2, 1]) (t := 1 / 2)
      (by simp [A, B]) (by norm_num) (by norm_num)
      (by simp [A, B]; norm_num) (by simp [A, B])).wbtw
  have hN_wbtw : Wbtw ℝ A N D := by
    rw [hN_eq]
    exact (sbtw_fin2_of_coords (P := A) (Q := D) (R := !₂[2, -1]) (t := 1 / 2)
      (by simp [A, D]) (by norm_num) (by norm_num)
      (by simp [A, D]; norm_num) (by simp [A, D])).wbtw
  have hX₀M : Sbtw ℝ A X₀ M := by
    rw [hM_eq]
    exact sbtw_fin2_of_coords (P := A) (Q := !₂[2, 1]) (R := X₀) (t := 1 / 2)
      (by simp [A]) (by norm_num) (by norm_num)
      (by simp [A, X₀]) (by simp [A, X₀])
  have hY₀N : Y₀ = N := hN_eq.symm
  have hnot_Y₀ : ¬ Sbtw ℝ A Y₀ N := by
    rw [hY₀N]; exact fun hS ↦ hS.ne_right rfl
  have hZ₀ : Sbtw ℝ B Z₀ C :=
    sbtw_fin2_of_coords (P := B) (Q := C) (R := Z₀) (t := 1 / 2)
      (by simp [B, C]) (by norm_num) (by norm_num)
      (by simp [B, C, Z₀]; norm_num) (by simp [B, C, Z₀]; norm_num)
  have hX₀B : Wbtw ℝ A X₀ B := hM_wbtw.trans_left hX₀M.wbtw
  have hY₀D : Wbtw ℝ A Y₀ D := by rw [hY₀N]; exact hN_wbtw
  have hangle₀ : ∠ N M X₀ < π / 2 := by
    rw [angle_lt_pi_div_two_iff_inner_pos_fin2, vsub_eq_sub, vsub_eq_sub, inner_fin_two,
      hM_eq, hN_eq]
    simp [X₀]; norm_num
  have hAMX₃ : Sbtw ℝ A M X₃ := by
    rw [hM_eq]
    exact sbtw_fin2_of_coords (P := A) (Q := X₃) (R := !₂[2, 1]) (t := 4 / 7)
      (by simp [A, X₃]; norm_num) (by norm_num) (by norm_num)
      (by simp [A, X₃]; norm_num) (by simp [A, X₃])
  have hMX₃B : Sbtw ℝ M X₃ B := by
    rw [hM_eq]
    exact sbtw_fin2_of_coords (P := !₂[2, 1]) (Q := B) (R := X₃) (t := 3 / 4)
      (by simp [B]) (by norm_num) (by norm_num)
      (by simp [B, X₃]; norm_num) (by simp [B, X₃]; norm_num)
  have hX₃B : Wbtw ℝ A X₃ B := hM_wbtw.trans_right hMX₃B.wbtw
  have hY₃N : Sbtw ℝ A Y₃ N := by
    rw [hN_eq]
    exact sbtw_fin2_of_coords (P := A) (Q := !₂[2, -1]) (R := Y₃) (t := 3 / 4)
      (by simp [A]) (by norm_num) (by norm_num)
      (by simp [A, Y₃]; norm_num) (by simp [A, Y₃]; norm_num)
  have hY₃D : Wbtw ℝ A Y₃ D := hN_wbtw.trans_left hY₃N.wbtw
  have hZ₃ : Sbtw ℝ B Z₃ C :=
    sbtw_fin2_of_coords (P := B) (Q := C) (R := Z₃) (t := 3 / 4)
      (by simp [B, C]) (by norm_num) (by norm_num)
      (by simp [B, C, Z₃]; norm_num) (by simp [B, C, Z₃]; norm_num)
  have hcol₃ : ¬ (dist Y₃ X₃ < dist X₃ Z₃ + dist Y₃ Z₃) := by
    have hw : Wbtw ℝ X₃ Z₃ Y₃ :=
      (sbtw_fin2_of_coords (P := X₃) (Q := Y₃) (R := Z₃) (t := 1 / 2)
        (by simp [X₃, Y₃]) (by norm_num) (by norm_num)
        (by simp [X₃, Y₃, Z₃]; norm_num) (by simp [X₃, Y₃, Z₃]; norm_num)).wbtw
    rw [dist_comm Y₃ X₃, dist_comm Y₃ Z₃, ← dist_eq_add_dist_iff_wbtw.mpr hw]
    exact lt_irrefl _
  have hMX₄B : Sbtw ℝ M X₄ B := by
    rw [hM_eq]
    exact sbtw_fin2_of_coords (P := !₂[2, 1]) (Q := B) (R := X₄) (t := 1 / 2)
      (by simp [B]) (by norm_num) (by norm_num)
      (by simp [B, X₄]; norm_num) (by simp [B, X₄]; norm_num)
  have hNY₄D : Sbtw ℝ N Y₄ D := by
    rw [hN_eq]
    exact sbtw_fin2_of_coords (P := !₂[2, -1]) (Q := D) (R := Y₄) (t := 1 / 2)
      (by simp [D]) (by norm_num) (by norm_num)
      (by simp [D, Y₄]; norm_num) (by simp [D, Y₄]; norm_num)
  have hX₄B : Wbtw ℝ A X₄ B := hM_wbtw.trans_right hMX₄B.wbtw
  have hY₄D : Wbtw ℝ A Y₄ D := hN_wbtw.trans_right hNY₄D.wbtw
  have hZ₄ : Sbtw ℝ B Z₄ C :=
    sbtw_fin2_of_coords (P := B) (Q := C) (R := Z₄) (t := 1 / 2)
      (by simp [B, C]) (by norm_num) (by norm_num)
      (by simp [B, C, Z₄]; norm_num) (by simp [B, C, Z₄]; norm_num)
  have hcol₄ : ¬ (dist X₄ Y₄ < dist X₄ Z₄ + dist Z₄ Y₄) := by
    have hw : Wbtw ℝ X₄ Z₄ Y₄ := by
      refine ⟨1 / 6, ⟨by norm_num, by norm_num⟩, ?_⟩
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
      ext i; fin_cases i <;>
        simp [Fin.isValue, X₄, Y₄, Z₄, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply]; norm_num
    rw [← dist_eq_add_dist_iff_wbtw.mpr hw]
    exact lt_irrefl _
  exact ⟨hquad, hM_wbtw, hN_wbtw,
    isAdmissibleGenFagnano_iff.mpr ⟨hX₀B, hY₀D, Or.inl hZ₀.wbtw⟩,
    hX₀M, hY₀N, hnot_Y₀, hangle₀,
    isAdmissibleGenFagnano_iff.mpr ⟨hX₃B, hY₃D, Or.inl hZ₃.wbtw⟩,
    hAMX₃, hMX₃B, hY₃N, hZ₃, hcol₃,
    isAdmissibleGenFagnano_iff.mpr ⟨hX₄B, hY₄D, Or.inl hZ₄.wbtw⟩,
    hMX₄B, hNY₄D, hZ₄, hcol₄⟩

end Counterexamples

end Papers.arxiv_2601_11552
