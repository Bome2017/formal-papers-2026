module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John TM Campbell, "Patterned Numbers: A
   Novel Number Classification with Structural and Quantum Algebraic Perspectives",
   arXiv:2601.07846 (v1), https://arxiv.org/abs/2601.07846. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_07846.DragonAndSeahorse

import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Seahorse Witness, Non-Vacuity, and TikZ Seahorse Figure

This module proves non-vacuity of the three seahorse conditions (`IsSeahorseTurns`) on a 12-turn
closed Swiss-cross witness (`seahorseWitnessTurns`), exhibits a concrete symmetric
`dragonTessellation`, and formalizes the Section 8.1.4 TikZ seahorse figure (`seahorseFigVertices`)
from Campbell (2026), *Patterned Numbers: A Novel Number Classification with Structural and Quantum
Algebraic Perspectives* (`arXiv:2601.07846v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2601_07846.seahorseWitnessTurns`: 12-turn Swiss-cross turn sequence.
* `Papers.arxiv_2601_07846.isSeahorseTurns_seahorseWitnessTurns`,
  `Papers.arxiv_2601_07846.exists_isSeahorseTurns`: joint non-vacuity proof establishing all three
  seahorse conditions simultaneously.
* `Papers.arxiv_2601_07846.antiDiagReflection`,
  `Papers.arxiv_2601_07846.symmetricTessellation_antiDiag`: nontrivial reflection symmetry of a
  concrete patterned dragon tessellation (`main.tex:292`).
* `Papers.arxiv_2601_07846.seahorseFigVertices`, `Papers.arxiv_2601_07846.seahorseFigTurns`,
  `Papers.arxiv_2601_07846.isCompact_seahorseFigSet`: formalization of the TikZ seahorse curve
  (`main.tex:312-321`).

## Source correspondence

* `main.tex:278-295` (Section 8.1.3): `antiDiagReflection`, `symmetricTessellation_antiDiag`.
* `main.tex:301-325` (Section 8.1.4): `seahorseWitnessTurns`,
  `noThreeConsecutiveSame_seahorseWitnessTurns`, `hasUniqueBoundedComplement_seahorseWitness`,
  `hasEndpointReflectionSymmetry_seahorseWitness`, `isSeahorseTurns_seahorseWitnessTurns`,
  `exists_isSeahorseTurns`, `seahorseFigVertices`, `seahorseFigCornerTurns`, `seahorseFigTurns`,
  `seahorseFigVertices_eq`, `isCompact_seahorseFigSet`.
-/

public section

namespace Papers.arxiv_2601_07846

open Set

private lemma vec2_eq_of_coords {z : Plane} {a b : ℝ} (h0 : z 0 = a) (h1 : z 1 = b) :
    z = !₂[a, b] := by
  ext i
  fin_cases i <;> simp [h0, h1]

private lemma vec2_add_vec2 (a b c d : ℝ) : !₂[a, b] + !₂[c, d] = !₂[a + c, b + d] := by
  ext i
  fin_cases i <;> simp

private noncomputable def antiDiagReflectionLinear : Plane ≃ₗᵢ[ℝ] Plane where
  toFun v := !₂[-v 1, -v 0]
  invFun v := !₂[-v 1, -v 0]
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv v := by ext i; fin_cases i <;> simp
  map_add' u v := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r u := by ext i; fin_cases i <;> simp
  norm_map' v := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [add_comm]

/-- Anti-diagonal reflection `(x, y) ↦ (-y, -x)` across the line `x + y = 0`. -/
noncomputable def antiDiagReflection : Plane ≃ᵃⁱ[ℝ] Plane :=
  antiDiagReflectionLinear.toAffineIsometryEquiv

/-- Coordinate evaluation of `antiDiagReflection`. -/
@[simp]
theorem antiDiagReflection_apply (x y : ℝ) :
    antiDiagReflection !₂[x, y] = !₂[-y, -x] := by
  ext i
  fin_cases i <;> simp [antiDiagReflection, antiDiagReflectionLinear]

/-- `antiDiagReflection` is an involutive line reflection (`det = -1`). -/
theorem isReflection_antiDiagReflection : IsReflection antiDiagReflection := by
  rw [isReflection_def]
  constructor
  · let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    have heq : antiDiagReflection.linearIsometryEquiv = antiDiagReflectionLinear :=
      LinearIsometryEquiv.toAffineIsometryEquiv_linearIsometryEquiv _
    rw [heq, ← LinearMap.det_toMatrix b]
    have hM : LinearMap.toMatrix b b
        (antiDiagReflectionLinear.toLinearEquiv : Plane →ₗ[ℝ] Plane) = !![0, -1; -1, 0] := by
      ext i j
      rw [LinearMap.toMatrix_apply]
      fin_cases i <;> fin_cases j <;>
        simp [b, antiDiagReflectionLinear, EuclideanSpace.basisFun_apply]
    have hlin : (antiDiagReflectionLinear : Plane →ₗ[ℝ] Plane) =
        (antiDiagReflectionLinear.toLinearEquiv : Plane →ₗ[ℝ] Plane) := rfl
    rw [hlin, hM, Matrix.det_fin_two]
    norm_num
  · ext v i
    fin_cases i <;> simp [antiDiagReflection, antiDiagReflectionLinear]

/-- Example symmetric patterned dragon tessellation under `antiDiagReflection`. -/
theorem symmetricTessellation_antiDiag (k : ℕ) :
    antiDiagReflection ''
        dragonTessellation k [AffineIsometryEquiv.refl ℝ Plane, antiDiagReflection] =
      dragonTessellation k [AffineIsometryEquiv.refl ℝ Plane, antiDiagReflection] := by
  have hsq : antiDiagReflection.trans antiDiagReflection = AffineIsometryEquiv.refl ℝ Plane :=
    ((isReflection_iff antiDiagReflection).mp isReflection_antiDiagReflection).2
  have hsymm : antiDiagReflection.symm = antiDiagReflection := by
    refine AffineIsometryEquiv.ext fun v ↦ ?_
    rw [AffineIsometryEquiv.symm_apply_eq]
    exact (congrArg (fun e : Plane ≃ᵃⁱ[ℝ] Plane ↦ e v) hsq).symm
  refine dragonTessellation_image_eq antiDiagReflection ?_ ?_ <;>
    · intro R hR
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hR
      rcases hR with rfl | rfl
      · simp [AffineIsometryEquiv.refl_trans, hsymm]
      · simp [hsq, hsymm]

/-- 12-turn symmetric closed Swiss-cross loop witness satisfying all three seahorse conditions
(`NoThreeConsecutiveSame`, `HasUniqueBoundedComplement`, `HasEndpointReflectionSymmetry`).
The first 11 turns reach `(0, -1)` facing `(0, 1)`, and the 12th turn `.R` closes the final unit
edge back to `(0, 0)` facing `(1, 0)`. -/
def seahorseWitnessTurns : List Turn :=
  [.L, .L, .R, .L, .L, .R, .L, .L, .R, .L, .L, .R]

/-- Definitional unfolding of `seahorseWitnessTurns`. -/
theorem seahorseWitnessTurns_def :
    seahorseWitnessTurns = [.L, .L, .R, .L, .L, .R, .L, .L, .R, .L, .L, .R] := (rfl)

/-- `seahorseWitnessTurns` satisfies Condition 1 (`NoThreeConsecutiveSame`). -/
theorem noThreeConsecutiveSame_seahorseWitnessTurns :
    NoThreeConsecutiveSame seahorseWitnessTurns := by
  decide

private def swissVertices : List Plane :=
  [!₂[0, 0], !₂[1, 0], !₂[1, 1], !₂[0, 1], !₂[0, 2], !₂[-1, 2], !₂[-1, 1],
   !₂[-2, 1], !₂[-2, 0], !₂[-1, 0], !₂[-1, -1], !₂[0, -1], !₂[0, 0]]

private lemma turtleVertices_seahorseWitnessTurns :
    turtleVertices seahorseWitnessTurns = swissVertices := by
  rw [seahorseWitnessTurns, swissVertices, turtleVertices_def]
  simp only [List.scanl_cons, List.scanl_nil, List.map_cons, List.map_nil, turtleStep_apply,
    turnRot_L_apply, turnRot_R_apply, zero_add]
  have h0 : (0 : Plane) = !₂[0, 0] := vec2_eq_of_coords rfl rfl
  simp only [h0, vec2_add_vec2]
  norm_num

/-- `seahorseWitnessTurns` returns to the basepoint `0` with initial heading `(1, 0)`. -/
theorem turtleState_seahorseWitnessTurns :
    turtleState seahorseWitnessTurns = (0, !₂[1, 0]) := by
  rw [turtleState_def, seahorseWitnessTurns]
  simp only [List.foldl_cons, List.foldl_nil, turtleStep_apply, turnRot_L_apply, turnRot_R_apply,
    zero_add]
  have h0 : (0 : Plane) = !₂[0, 0] := vec2_eq_of_coords rfl rfl
  simp only [h0, vec2_add_vec2]
  norm_num

private def swissInterior : Set Plane :=
  rectIoo (-1) 0 (-1) 2 ∪ rectIoo (-2) 1 0 1

private def swissClosedBox : Set Plane :=
  rectIcc (-1) 0 (-1) 2 ∪ rectIcc (-2) 1 0 1

private lemma isOpen_swissInterior : IsOpen swissInterior :=
  (isOpen_rectIoo (-1) 0 (-1) 2).union (isOpen_rectIoo (-2) 1 0 1)

private lemma isClosed_swissClosedBox : IsClosed swissClosedBox :=
  (isClosed_rectIcc (-1) 0 (-1) 2).union (isClosed_rectIcc (-2) 1 0 1)

private lemma isBounded_swissClosedBox : Bornology.IsBounded swissClosedBox :=
  (isBounded_rectIcc (-1) 0 (-1) 2).union (isBounded_rectIcc (-2) 1 0 1)

private lemma isPathConnected_swissInterior : IsPathConnected swissInterior := by
  have hconv1 := convex_rect_Ioo (-1) 0 (-1) 2
  have hconv2 := convex_rect_Ioo (-2) 1 0 1
  have hm : !₂[-1 / 2, 1 / 2] ∈ rectIoo (-1) 0 (-1) 2 ∩ rectIoo (-2) 1 0 1 := by
    simp only [mem_inter_iff, mem_rectIoo]
    exact ⟨⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩,
      ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩⟩
  exact (hconv1.isPathConnected ⟨_, hm.1⟩).union (hconv2.isPathConnected ⟨_, hm.2⟩) ⟨_, hm⟩

private lemma swissVertices_subset_closedBox_diff :
    ∀ z : Plane, z ∈ polylineSet swissVertices ↔ z ∈ swissClosedBox ∧ z ∉ swissInterior := by
  intro z
  have e0 : z ∈ segment ℝ swissVertices[0] swissVertices[1] ↔
      z 0 ∈ Set.Icc 0 1 ∧ z 1 = 0 := mem_segment_horizontal_iff (by norm_num)
  have e1 : z ∈ segment ℝ swissVertices[1] swissVertices[2] ↔
      z 0 = 1 ∧ z 1 ∈ Set.Icc 0 1 := mem_segment_vertical_iff (by norm_num)
  have e2 : z ∈ segment ℝ swissVertices[2] swissVertices[3] ↔
      z 0 ∈ Set.Icc 0 1 ∧ z 1 = 1 := by
    change z ∈ segment ℝ !₂[1, 1] !₂[0, 1] ↔ _
    rw [segment_symm]; exact mem_segment_horizontal_iff (by norm_num)
  have e3 : z ∈ segment ℝ swissVertices[3] swissVertices[4] ↔
      z 0 = 0 ∧ z 1 ∈ Set.Icc 1 2 := mem_segment_vertical_iff (by norm_num)
  have e4 : z ∈ segment ℝ swissVertices[4] swissVertices[5] ↔
      z 0 ∈ Set.Icc (-1) 0 ∧ z 1 = 2 := by
    change z ∈ segment ℝ !₂[0, 2] !₂[-1, 2] ↔ _
    rw [segment_symm]; exact mem_segment_horizontal_iff (by norm_num)
  have e5 : z ∈ segment ℝ swissVertices[5] swissVertices[6] ↔
      z 0 = -1 ∧ z 1 ∈ Set.Icc 1 2 := by
    change z ∈ segment ℝ !₂[-1, 2] !₂[-1, 1] ↔ _
    rw [segment_symm]; exact mem_segment_vertical_iff (by norm_num)
  have e6 : z ∈ segment ℝ swissVertices[6] swissVertices[7] ↔
      z 0 ∈ Set.Icc (-2) (-1) ∧ z 1 = 1 := by
    change z ∈ segment ℝ !₂[-1, 1] !₂[-2, 1] ↔ _
    rw [segment_symm]; exact mem_segment_horizontal_iff (by norm_num)
  have e7 : z ∈ segment ℝ swissVertices[7] swissVertices[8] ↔
      z 0 = -2 ∧ z 1 ∈ Set.Icc 0 1 := by
    change z ∈ segment ℝ !₂[-2, 1] !₂[-2, 0] ↔ _
    rw [segment_symm]; exact mem_segment_vertical_iff (by norm_num)
  have e8 : z ∈ segment ℝ swissVertices[8] swissVertices[9] ↔
      z 0 ∈ Set.Icc (-2) (-1) ∧ z 1 = 0 := mem_segment_horizontal_iff (by norm_num)
  have e9 : z ∈ segment ℝ swissVertices[9] swissVertices[10] ↔
      z 0 = -1 ∧ z 1 ∈ Set.Icc (-1) 0 := by
    change z ∈ segment ℝ !₂[-1, 0] !₂[-1, -1] ↔ _
    rw [segment_symm]; exact mem_segment_vertical_iff (by norm_num)
  have e10 : z ∈ segment ℝ swissVertices[10] swissVertices[11] ↔
      z 0 ∈ Set.Icc (-1) 0 ∧ z 1 = -1 := mem_segment_horizontal_iff (by norm_num)
  have e11 : z ∈ segment ℝ swissVertices[11] swissVertices[12] ↔
      z 0 = 0 ∧ z 1 ∈ Set.Icc (-1) 0 := mem_segment_vertical_iff (by norm_num)
  constructor
  · intro hz
    rw [swissVertices] at hz
    simp only [polylineSet_cons_cons, polylineSet_singleton, mem_union, mem_singleton_iff] at hz
    change (z ∈ segment ℝ swissVertices[0] swissVertices[1] ∨
        z ∈ segment ℝ swissVertices[1] swissVertices[2] ∨
        z ∈ segment ℝ swissVertices[2] swissVertices[3] ∨
        z ∈ segment ℝ swissVertices[3] swissVertices[4] ∨
        z ∈ segment ℝ swissVertices[4] swissVertices[5] ∨
        z ∈ segment ℝ swissVertices[5] swissVertices[6] ∨
        z ∈ segment ℝ swissVertices[6] swissVertices[7] ∨
        z ∈ segment ℝ swissVertices[7] swissVertices[8] ∨
        z ∈ segment ℝ swissVertices[8] swissVertices[9] ∨
        z ∈ segment ℝ swissVertices[9] swissVertices[10] ∨
        z ∈ segment ℝ swissVertices[10] swissVertices[11] ∨
        z ∈ segment ℝ swissVertices[11] swissVertices[12] ∨ z = !₂[0, 0]) at hz
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11] at hz
    simp only [swissClosedBox, swissInterior, mem_union, mem_rectIcc, mem_rectIoo,
      Set.mem_Icc, Set.mem_Ioo]
    rcases hz with ⟨⟨h0, h1⟩, h2⟩ | ⟨h0, ⟨h1, h2⟩⟩ | ⟨⟨h0, h1⟩, h2⟩ | ⟨h0, ⟨h1, h2⟩⟩ |
      ⟨⟨h0, h1⟩, h2⟩ | ⟨h0, ⟨h1, h2⟩⟩ | ⟨⟨h0, h1⟩, h2⟩ | ⟨h0, ⟨h1, h2⟩⟩ | ⟨⟨h0, h1⟩, h2⟩ |
      ⟨h0, ⟨h1, h2⟩⟩ | ⟨⟨h0, h1⟩, h2⟩ | ⟨h0, ⟨h1, h2⟩⟩ | rfl
    · exact ⟨Or.inr ⟨⟨by linarith, h1⟩, ⟨by linarith, by linarith⟩⟩,
        fun hi ↦ by rcases hi with ⟨⟨_, _⟩, ⟨_, _⟩⟩ | ⟨⟨_, _⟩, ⟨_, _⟩⟩ <;> linarith⟩
    · exact ⟨Or.inr ⟨⟨by linarith, by linarith⟩, ⟨h1, h2⟩⟩,
        fun hi ↦ by rcases hi with ⟨⟨_, _⟩, ⟨_, _⟩⟩ | ⟨⟨_, _⟩, ⟨_, _⟩⟩ <;> linarith⟩
    · exact ⟨Or.inr ⟨⟨by linarith, h1⟩, ⟨by linarith, by linarith⟩⟩,
        fun hi ↦ by rcases hi with ⟨⟨_, _⟩, ⟨_, _⟩⟩ | ⟨⟨_, _⟩, ⟨_, _⟩⟩ <;> linarith⟩
    · exact ⟨Or.inl ⟨⟨by linarith, by linarith⟩, ⟨by linarith, h2⟩⟩,
        fun hi ↦ by rcases hi with ⟨⟨_, _⟩, ⟨_, _⟩⟩ | ⟨⟨_, _⟩, ⟨_, _⟩⟩ <;> linarith⟩
    · exact ⟨Or.inl ⟨⟨h0, h1⟩, ⟨by linarith, by linarith⟩⟩,
        fun hi ↦ by rcases hi with ⟨⟨_, _⟩, ⟨_, _⟩⟩ | ⟨⟨_, _⟩, ⟨_, _⟩⟩ <;> linarith⟩
    · exact ⟨Or.inl ⟨⟨by linarith, by linarith⟩, ⟨by linarith, h2⟩⟩,
        fun hi ↦ by rcases hi with ⟨⟨_, _⟩, ⟨_, _⟩⟩ | ⟨⟨_, _⟩, ⟨_, _⟩⟩ <;> linarith⟩
    · exact ⟨Or.inr ⟨⟨h0, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
        fun hi ↦ by rcases hi with ⟨⟨_, _⟩, ⟨_, _⟩⟩ | ⟨⟨_, _⟩, ⟨_, _⟩⟩ <;> linarith⟩
    · exact ⟨Or.inr ⟨⟨by linarith, by linarith⟩, ⟨h1, h2⟩⟩,
        fun hi ↦ by rcases hi with ⟨⟨_, _⟩, ⟨_, _⟩⟩ | ⟨⟨_, _⟩, ⟨_, _⟩⟩ <;> linarith⟩
    · exact ⟨Or.inr ⟨⟨h0, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
        fun hi ↦ by rcases hi with ⟨⟨_, _⟩, ⟨_, _⟩⟩ | ⟨⟨_, _⟩, ⟨_, _⟩⟩ <;> linarith⟩
    · exact ⟨Or.inl ⟨⟨by linarith, by linarith⟩, ⟨h1, by linarith⟩⟩,
        fun hi ↦ by rcases hi with ⟨⟨_, _⟩, ⟨_, _⟩⟩ | ⟨⟨_, _⟩, ⟨_, _⟩⟩ <;> linarith⟩
    · exact ⟨Or.inl ⟨⟨h0, h1⟩, ⟨by linarith, by linarith⟩⟩,
        fun hi ↦ by rcases hi with ⟨⟨_, _⟩, ⟨_, _⟩⟩ | ⟨⟨_, _⟩, ⟨_, _⟩⟩ <;> linarith⟩
    · exact ⟨Or.inl ⟨⟨by linarith, by linarith⟩, ⟨h1, by linarith⟩⟩,
        fun hi ↦ by rcases hi with ⟨⟨_, _⟩, ⟨_, _⟩⟩ | ⟨⟨_, _⟩, ⟨_, _⟩⟩ <;> linarith⟩
    · refine ⟨Or.inl ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩, ?_⟩
      rintro (⟨⟨hx, _⟩, ⟨_, _⟩⟩ | ⟨⟨_, _⟩, ⟨hy, _⟩⟩) <;>
        [ (have : (!₂[0, 0] : Plane) 0 = 0 := rfl; linarith) ;
          (have : (!₂[0, 0] : Plane) 1 = 0 := rfl; linarith) ]
  · rintro ⟨hzb, hzi⟩
    simp only [swissClosedBox, mem_union, mem_rectIcc, Set.mem_Icc] at hzb
    simp only [swissInterior, mem_union, mem_rectIoo, Set.mem_Ioo] at hzi
    rcases hzb with ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩ | ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
    · rcases eq_or_lt_of_le hx0 with hx | hx
      · by_cases hy : z 1 ≤ 0
        · exact mem_polylineSet_of_idx swissVertices 9 (by decide) (e9.mpr ⟨hx.symm, ⟨hy0, hy⟩⟩)
        · by_cases hy' : 1 ≤ z 1
          · exact mem_polylineSet_of_idx swissVertices 5 (by decide) (e5.mpr ⟨hx.symm, ⟨hy', hy1⟩⟩)
          · exfalso; exact hzi (Or.inr ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩)
      · rcases eq_or_lt_of_le hx1 with hx' | hx'
        · by_cases hy : z 1 ≤ 0
          · exact mem_polylineSet_of_idx swissVertices 11 (by decide) (e11.mpr ⟨hx', ⟨hy0, hy⟩⟩)
          · by_cases hy' : 1 ≤ z 1
            · exact mem_polylineSet_of_idx swissVertices 3 (by decide) (e3.mpr ⟨hx', ⟨hy', hy1⟩⟩)
            · exfalso; exact hzi (Or.inr ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩)
        · rcases eq_or_lt_of_le hy0 with hy | hy
          · exact mem_polylineSet_of_idx swissVertices 10 (by decide)
              (e10.mpr ⟨⟨hx0, hx1⟩, hy.symm⟩)
          · rcases eq_or_lt_of_le hy1 with hy' | hy'
            · exact mem_polylineSet_of_idx swissVertices 4 (by decide) (e4.mpr ⟨⟨hx0, hx1⟩, hy'⟩)
            · exfalso; exact hzi (Or.inl ⟨⟨hx, hx'⟩, ⟨hy, hy'⟩⟩)
    · rcases eq_or_lt_of_le hy0 with hy | hy
      · by_cases hx : z 0 ≤ -1
        · exact mem_polylineSet_of_idx swissVertices 8 (by decide) (e8.mpr ⟨⟨hx0, hx⟩, hy.symm⟩)
        · by_cases hx' : 0 ≤ z 0
          · exact mem_polylineSet_of_idx swissVertices 0 (by decide) (e0.mpr ⟨⟨hx', hx1⟩, hy.symm⟩)
          · exfalso; exact hzi (Or.inl ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩)
      · rcases eq_or_lt_of_le hy1 with hy' | hy'
        · by_cases hx : z 0 ≤ -1
          · exact mem_polylineSet_of_idx swissVertices 6 (by decide) (e6.mpr ⟨⟨hx0, hx⟩, hy'⟩)
          · by_cases hx' : 0 ≤ z 0
            · exact mem_polylineSet_of_idx swissVertices 2 (by decide) (e2.mpr ⟨⟨hx', hx1⟩, hy'⟩)
            · exfalso; exact hzi (Or.inl ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩)
        · rcases eq_or_lt_of_le hx0 with hx | hx
          · exact mem_polylineSet_of_idx swissVertices 7 (by decide) (e7.mpr ⟨hx.symm, ⟨hy0, hy1⟩⟩)
          · rcases eq_or_lt_of_le hx1 with hx' | hx'
            · exact mem_polylineSet_of_idx swissVertices 1 (by decide) (e1.mpr ⟨hx', ⟨hy0, hy1⟩⟩)
            · exfalso; exact hzi (Or.inr ⟨⟨hx, hx'⟩, ⟨hy, hy'⟩⟩)

private lemma isPathConnected_swissExterior : IsPathConnected swissClosedBoxᶜ := by
  have hbox_mem : ∀ z : Plane, z ∈ swissClosedBoxᶜ ↔
      ¬ (z 0 ∈ Set.Icc (-1) 0 ∧ z 1 ∈ Set.Icc (-1) 2) ∧
      ¬ (z 0 ∈ Set.Icc (-2) 1 ∧ z 1 ∈ Set.Icc 0 1) := fun z ↦ by
    simp [swissClosedBox, mem_rectIcc]
  refine ⟨!₂[10, 10], ?_, fun p hp ↦ ?_⟩
  · rw [hbox_mem]; norm_num
  · have hp_eq : p = !₂[p 0, p 1] := vec2_eq_of_coords rfl rfl
    rw [hp_eq]
    by_cases hy2 : 2 < p 1
    · refine joinedIn_hv_symm (fun z _ hz1 ↦ ?_) (fun z hz0 _ ↦ ?_)
      · rw [hbox_mem, hz1]
        exact ⟨fun ⟨_, h⟩ ↦ by linarith [h.2], fun ⟨_, h⟩ ↦ by linarith [h.2]⟩
      · rw [hbox_mem, hz0]; norm_num
    · by_cases hy_neg : p 1 < -1
      · refine joinedIn_hv_symm (fun z _ hz1 ↦ ?_) (fun z hz0 _ ↦ ?_)
        · rw [hbox_mem, hz1]
          exact ⟨fun ⟨_, h⟩ ↦ by linarith [h.1], fun ⟨_, h⟩ ↦ by linarith [h.1]⟩
        · rw [hbox_mem, hz0]; norm_num
      · by_cases hx1 : 1 < p 0
        · refine joinedIn_vh_symm (fun z hz0 _ ↦ ?_) (fun z _ hz1 ↦ ?_)
          · rw [hbox_mem, hz0]
            exact ⟨fun ⟨h, _⟩ ↦ by linarith [h.2], fun ⟨h, _⟩ ↦ by linarith [h.2]⟩
          · rw [hbox_mem, hz1]; norm_num
        · by_cases hx_neg : p 0 < -2
          · refine joinedIn_vh_symm (fun z hz0 _ ↦ ?_) (fun z _ hz1 ↦ ?_)
            · rw [hbox_mem, hz0]
              exact ⟨fun ⟨h, _⟩ ↦ by linarith [h.1], fun ⟨h, _⟩ ↦ by linarith [h.1]⟩
            · rw [hbox_mem, hz1]; norm_num
          · have hp' := (hbox_mem p).mp hp
            have hpx0 : -2 ≤ p 0 := not_lt.mp hx_neg
            have hpx1 : p 0 ≤ 1 := not_lt.mp hx1
            have hpy0 : -1 ≤ p 1 := not_lt.mp hy_neg
            have hpy1 : p 1 ≤ 2 := not_lt.mp hy2
            by_cases hy_gt : 1 < p 1
            · have hpx_out : p 0 < -1 ∨ 0 < p 0 := by
                by_contra h
                push Not at h
                exact hp'.1 ⟨⟨h.1, h.2⟩, ⟨hpy0, hpy1⟩⟩
              refine joinedIn_vh_symm (fun z hz0 hz1 ↦ ?_) (fun z _ hz1 ↦ ?_)
              · rw [hbox_mem, hz0]
                have hz1_gt : 1 < z 1 := by
                  have hmin : 1 < min (p 1) 10 := lt_min hy_gt (by norm_num)
                  linarith [hz1.1]
                refine ⟨fun ⟨hx, _⟩ ↦ ?_, fun ⟨_, hy⟩ ↦ by linarith [hy.2]⟩
                rcases hpx_out with h | h <;> linarith [hx.1, hx.2]
              · rw [hbox_mem, hz1]; norm_num
            · have hy_lt : p 1 < 0 := by
                by_contra h
                push Not at h
                exact hp'.2 ⟨⟨hpx0, hpx1⟩, ⟨h, not_lt.mp hy_gt⟩⟩
              have hpx_out : p 0 < -1 ∨ 0 < p 0 := by
                by_contra h
                push Not at h
                exact hp'.1 ⟨⟨h.1, h.2⟩, ⟨hpy0, hpy1⟩⟩
              rcases hpx_out with hx_l | hx_r
              · have hj1 : JoinedIn swissClosedBoxᶜ !₂[p 0, p 1] !₂[-10, p 1] :=
                  joinedIn_hseg fun z hz0 hz1 ↦ by
                    rw [hbox_mem, hz1]
                    have hz0_lt : z 0 < -1 := by
                      have hmax : max (p 0) (-10) < -1 := max_lt hx_l (by norm_num)
                      linarith [hz0.2]
                    exact ⟨fun ⟨hx, _⟩ ↦ by linarith [hx.1], fun ⟨_, hy⟩ ↦ by linarith [hy.1]⟩
                have hj2 : JoinedIn swissClosedBoxᶜ !₂[-10, p 1] !₂[-10, 10] :=
                  joinedIn_vseg fun z hz0 _ ↦ by rw [hbox_mem, hz0]; norm_num
                have hj3 : JoinedIn swissClosedBoxᶜ !₂[-10, 10] !₂[10, 10] :=
                  joinedIn_hseg fun z _ hz1 ↦ by rw [hbox_mem, hz1]; norm_num
                exact ((hj1.trans hj2).trans hj3).symm
              · have hj1 : JoinedIn swissClosedBoxᶜ !₂[p 0, p 1] !₂[10, p 1] :=
                  joinedIn_hseg fun z hz0 hz1 ↦ by
                    rw [hbox_mem, hz1]
                    have hz0_gt : 0 < z 0 := by
                      have hmin : 0 < min (p 0) 10 := lt_min hx_r (by norm_num)
                      linarith [hz0.1]
                    exact ⟨fun ⟨hx, _⟩ ↦ by linarith [hx.2], fun ⟨_, hy⟩ ↦ by linarith [hy.1]⟩
                have hj2 : JoinedIn swissClosedBoxᶜ !₂[10, p 1] !₂[10, 10] :=
                  joinedIn_vseg fun z hz0 _ ↦ by rw [hbox_mem, hz0]; norm_num
                exact (hj1.trans hj2).symm

/-- `seahorseWitnessTurns` satisfies Condition 2 (`HasUniqueBoundedComplement`). -/
theorem hasUniqueBoundedComplement_seahorseWitness :
    HasUniqueBoundedComplement (polylineSet (turtleVertices seahorseWitnessTurns)) := by
  rw [turtleVertices_seahorseWitnessTurns, hasUniqueBoundedComplement_iff]
  let S := polylineSet swissVertices
  have hS_eq : ∀ z, z ∈ Sᶜ ↔ z ∈ swissInterior ∨ z ∈ swissClosedBoxᶜ := by
    intro z
    rw [mem_compl_iff, swissVertices_subset_closedBox_diff z]
    by_cases h1 : z ∈ swissInterior <;> by_cases h2 : z ∈ swissClosedBox <;> simp [h1, h2]
  have hInt_sub : swissInterior ⊆ Sᶜ := fun z hz ↦ (hS_eq z).mpr (Or.inl hz)
  have hExt_sub : swissClosedBoxᶜ ⊆ Sᶜ := fun z hz ↦ (hS_eq z).mpr (Or.inr hz)
  have hInt_fr : closure swissInterior ∩ Sᶜ ⊆ swissInterior := by
    rintro z ⟨hzcl, hzSc⟩
    have hcl_sub : closure swissInterior ⊆ swissClosedBox :=
      closure_minimal (fun w hw ↦ by
        simp only [swissInterior, mem_union, mem_rectIoo] at hw
        simp only [swissClosedBox, mem_union, mem_rectIcc]
        rcases hw with ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩ | ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
        · left; exact ⟨⟨hx0.le, hx1.le⟩, ⟨hy0.le, hy1.le⟩⟩
        · right; exact ⟨⟨hx0.le, hx1.le⟩, ⟨hy0.le, hy1.le⟩⟩) isClosed_swissClosedBox
    rcases (hS_eq z).mp hzSc with h | h
    · exact h
    · exact absurd (hcl_sub hzcl) h
  have hExt_fr : closure swissClosedBoxᶜ ∩ Sᶜ ⊆ swissClosedBoxᶜ := by
    rintro z ⟨hzcl, hzSc⟩
    rcases (hS_eq z).mp hzSc with hzInt | hzExt
    · exfalso
      have hsub : closure swissClosedBoxᶜ ⊆ swissInteriorᶜ :=
        closure_minimal (fun w hw hwi ↦ hw (by
          simp only [swissInterior, mem_union, mem_rectIoo] at hwi
          simp only [swissClosedBox, mem_union, mem_rectIcc]
          rcases hwi with ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩ | ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
          · left; exact ⟨⟨hx0.le, hx1.le⟩, ⟨hy0.le, hy1.le⟩⟩
          · right; exact ⟨⟨hx0.le, hx1.le⟩, ⟨hy0.le, hy1.le⟩⟩))
          isOpen_swissInterior.isClosed_compl
      exact hsub hzcl hzInt
    · exact hzExt
  have hp0 : !₂[-1 / 2, 1 / 2] ∈ swissInterior := by
    simp only [swissInterior, mem_union, mem_rectIoo]
    left; refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  have hcomp_int : connectedComponentIn Sᶜ !₂[-1 / 2, 1 / 2] = swissInterior :=
    connectedComponentIn_compl_eq_of_isOpen isOpen_swissInterior
      isPathConnected_swissInterior.isConnected.isPreconnected hInt_sub hInt_fr hp0
  have hbd_int : Bornology.IsBounded swissInterior :=
    isBounded_swissClosedBox.subset fun z hz ↦ by
      simp only [swissInterior, mem_union, mem_rectIoo] at hz
      simp only [swissClosedBox, mem_union, mem_rectIcc]
      rcases hz with ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩ | ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
      · left; exact ⟨⟨hx0.le, hx1.le⟩, ⟨hy0.le, hy1.le⟩⟩
      · right; exact ⟨⟨hx0.le, hx1.le⟩, ⟨hy0.le, hy1.le⟩⟩
  refine ⟨swissInterior,
    ⟨mem_connectedComponentsOf.mpr ⟨!₂[-1 / 2, 1 / 2], hInt_sub hp0, hcomp_int.symm⟩, hbd_int⟩, ?_⟩
  rintro C ⟨hCmem, hCbd⟩
  rw [mem_connectedComponentsOf] at hCmem
  rcases hCmem with ⟨z, hzSc, rfl⟩
  rcases (hS_eq z).mp hzSc with hzInt | hzExt
  · exact connectedComponentIn_compl_eq_of_isOpen isOpen_swissInterior
      isPathConnected_swissInterior.isConnected.isPreconnected hInt_sub hInt_fr hzInt
  · exfalso
    have hcomp_ext : connectedComponentIn Sᶜ z = swissClosedBoxᶜ :=
      connectedComponentIn_compl_eq_of_isOpen isClosed_swissClosedBox.isOpen_compl
        isPathConnected_swissExterior.isConnected.isPreconnected hExt_sub hExt_fr hzExt
    rw [hcomp_ext] at hCbd
    exact not_isBounded_compl_of_isBounded isBounded_swissClosedBox hCbd

/-- `seahorseWitnessTurns` satisfies Condition 3 (`HasEndpointReflectionSymmetry`) via the
anti-diagonal reflection `(x, y) ↦ (-y, -x)` fixing `(0, 0)`. -/
theorem hasEndpointReflectionSymmetry_seahorseWitness :
    HasEndpointReflectionSymmetry 0 (turtleState seahorseWitnessTurns).1
      (polylineSet (turtleVertices seahorseWitnessTurns)) := by
  rw [turtleVertices_seahorseWitnessTurns, turtleState_seahorseWitnessTurns,
    hasEndpointReflectionSymmetry_iff]
  refine ⟨antiDiagReflection, isReflection_antiDiagReflection, ?_, ?_⟩
  · have hsub : antiDiagReflection '' polylineSet swissVertices ⊆ polylineSet swissVertices := by
      rintro _ ⟨z, hz, rfl⟩
      rw [swissVertices_subset_closedBox_diff] at hz ⊢
      have h0 : (antiDiagReflection z) 0 = -z 1 := rfl
      have h1 : (antiDiagReflection z) 1 = -z 0 := rfl
      simp only [swissClosedBox, swissInterior, mem_union, mem_rectIcc, mem_rectIoo] at hz ⊢
      refine ⟨?_, ?_⟩
      · rcases hz.1 with ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩ | ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
        · right; refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith
        · left; refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith
      · intro hi
        apply hz.2
        rcases hi with ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩ | ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
        · right; refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith
        · left; refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith
    refine Subset.antisymm hsub fun z hz ↦ ⟨antiDiagReflection z, hsub ⟨z, hz, rfl⟩, ?_⟩
    have hinv := ((isReflection_iff antiDiagReflection).mp isReflection_antiDiagReflection).2
    exact congrArg (fun (e : Plane ≃ᵃⁱ[ℝ] Plane) ↦ e z) hinv
  · ext i
    fin_cases i <;> simp [antiDiagReflection, antiDiagReflectionLinear]

/-- **Non-Vacuity of `IsSeahorseTurns`**: the 12-turn Swiss-cross loop satisfies all three
seahorse conditions simultaneously. -/
theorem isSeahorseTurns_seahorseWitnessTurns : IsSeahorseTurns seahorseWitnessTurns :=
  (isSeahorseTurns_iff seahorseWitnessTurns).mpr
    ⟨noThreeConsecutiveSame_seahorseWitnessTurns,
      hasUniqueBoundedComplement_seahorseWitness,
      hasEndpointReflectionSymmetry_seahorseWitness⟩

/-- Existence of a turn sequence satisfying all seahorse conditions. -/
theorem exists_isSeahorseTurns : ∃ turns : List Turn, IsSeahorseTurns turns :=
  ⟨seahorseWitnessTurns, isSeahorseTurns_seahorseWitnessTurns⟩

/-- Concrete 6-step planar seahorse figure vertices. -/
noncomputable def seahorseFigVertices : List Plane :=
  [!₂[0, 0], !₂[1, 0], !₂[1, 1], !₂[0, 1], !₂[0, 2], !₂[-1, 2], !₂[-1, 3]]

/-- Definitional unfolding of `seahorseFigVertices`. -/
theorem seahorseFigVertices_def :
    seahorseFigVertices =
      [!₂[0, 0], !₂[1, 0], !₂[1, 1], !₂[0, 1], !₂[0, 2], !₂[-1, 2], !₂[-1, 3]] := (rfl)

/-- The 5 interior corner turns `[.L, .L, .R, .L, .R]` of `seahorseFigVertices`. -/
def seahorseFigCornerTurns : List Turn :=
  [.L, .L, .R, .L, .R]

/-- Definitional unfolding of `seahorseFigCornerTurns`. -/
theorem seahorseFigCornerTurns_def :
    seahorseFigCornerTurns = [.L, .L, .R, .L, .R] := (rfl)

/-- 6-turn sequence generating `seahorseFigVertices`. -/
def seahorseFigTurns : List Turn :=
  [.L, .L, .R, .L, .R, .L]

/-- Definitional unfolding of `seahorseFigTurns`. -/
theorem seahorseFigTurns_def :
    seahorseFigTurns = [.L, .L, .R, .L, .R, .L] := (rfl)

/-- `seahorseFigCornerTurns` satisfies Condition 1 (`NoThreeConsecutiveSame`). -/
theorem noThreeConsecutiveSame_seahorseFigCornerTurns :
    NoThreeConsecutiveSame seahorseFigCornerTurns := by
  decide

/-- `seahorseFigTurns` satisfies Condition 1 (`NoThreeConsecutiveSame`). -/
theorem noThreeConsecutiveSame_seahorseFigTurns :
    NoThreeConsecutiveSame seahorseFigTurns := by
  decide

/-- Verification that `seahorseFigVertices` equals `turtleVertices seahorseFigTurns`. -/
theorem seahorseFigVertices_eq : seahorseFigVertices = turtleVertices seahorseFigTurns := by
  rw [seahorseFigVertices, seahorseFigTurns, turtleVertices_def]
  simp only [List.scanl_cons, List.scanl_nil, List.map_cons, List.map_nil, turtleStep_apply,
    turnRot_L_apply, turnRot_R_apply, zero_add]
  have h0 : (0 : Plane) = !₂[0, 0] := vec2_eq_of_coords rfl rfl
  simp only [h0, vec2_add_vec2]
  norm_num

/-- The concrete 6-step seahorse polyline `polylineSet seahorseFigVertices` is compact. -/
theorem isCompact_seahorseFigSet : IsCompact (polylineSet seahorseFigVertices) :=
  isCompact_polylineSet seahorseFigVertices

end Papers.arxiv_2601_07846
