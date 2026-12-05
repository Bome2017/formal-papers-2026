module

/- Source paper attribution (adapted work):
   Adapted from: Yunjiang Jiang, "A 0.41275 lower bound for the
   three-dimensional Blaschke--Lebesgue problem", arXiv:2610.13964v1,
   https://arxiv.org/abs/2610.13964v1. Copyright (c) 2026 Yunjiang Jiang,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization;
   no endorsement by the original author is implied.
-/

public import PaperLib.Geometry.Euclidean.Tetrahedron
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2610_13964.Constants
public import Papers.arxiv_2610_13964.EdgeCalculus
public import Papers.arxiv_2610_13964.SharpDeficit

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Geometry.Euclidean.Volume.Basic
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-!
# Exterior Dihedral Angles and Edge-Spindle Volume Lower Bound (`arXiv:2610.13964`)

Formalization of Section 5.2 (quantitative exterior dihedral angle bounds, Euclidean Schläfli
identity, and the edge-spindle volume lower bound `\eqref{eq:angles}` and `\eqref{eq:edgefinal}`)
from Yunjiang Jiang, *A $0.41275$ lower bound for the three-dimensional Blaschke--Lebesgue problem*
(`Blaschke_Lebesgue_ANALYTIC_FINAL.tex`, lines 403--451).

## Main declarations

- **Exterior dihedral angle**: `Papers.«arxiv-2610.13964».extDihedralAngle`,
  `Papers.«arxiv-2610.13964».extDihedralAngle_def`,
  `Papers.«arxiv-2610.13964».extDihedralAngle_comm`,
  `Papers.«arxiv-2610.13964».extDihedralAngle_eq_pi_sub_dihedralAngle`,
  `Papers.«arxiv-2610.13964».cos_extDihedralAngle_eq_inner_outwardUnitNormal`,
  `Papers.«arxiv-2610.13964».cos_extDihedralAngle_eq_neg_cos_dihedralAngle`,
  `Papers.«arxiv-2610.13964».extDihedralAngle_nonneg`,
  `Papers.«arxiv-2610.13964».extDihedralAngle_le_pi`,
  `Papers.«arxiv-2610.13964».extDihedralAngle_self`,
  `Papers.«arxiv-2610.13964».extDihedralAngle_pos`,
  `Papers.«arxiv-2610.13964».extDihedralAngle_lt_pi`,
  `Papers.«arxiv-2610.13964».extDihedralAngle_reindex`,
  `Papers.«arxiv-2610.13964».extDihedralAngle_map`,
  `Papers.«arxiv-2610.13964».extDihedralAngle_regularTetrahedron`.
- **Cayley--Menger deficit polynomials**: `Papers.«arxiv-2610.13964».edgeAngleN`,
  `Papers.«arxiv-2610.13964».faceHeronQuarter`,
  `Papers.«arxiv-2610.13964».faceHeronQuarter_pos_of_distinct`,
  `Papers.«arxiv-2610.13964».cos_extDihedralAngle_eq_neg_div_sqrt`,
  `Papers.«arxiv-2610.13964».extDihedralAngle_eq_arccos`.
- **Deficit-interpolation path and derivatives**: `Papers.«arxiv-2610.13964».edgeAnglePathN`,
  `Papers.«arxiv-2610.13964».edgeAnglePathNDeriv`, `Papers.«arxiv-2610.13964».edgeAnglePathP`,
  `Papers.«arxiv-2610.13964».edgeAnglePathPDeriv`, `Papers.«arxiv-2610.13964».edgeAnglePath`,
  `Papers.«arxiv-2610.13964».edgeAnglePathDeriv`, `Papers.«arxiv-2610.13964».tetGramDetPoly`,
  `Papers.«arxiv-2610.13964».hasDerivAt_edgeAnglePath`,
  `Papers.«arxiv-2610.13964».abs_edgeAnglePathDeriv_le`,
  `Papers.«arxiv-2610.13964».schlaefli_identity`.
- **Main exported estimates (`\eqref{eq:angles}`, `\eqref{eq:edgefinal}`)**:
  `Papers.«arxiv-2610.13964».extDihedralAngle_le`,
  `Papers.«arxiv-2610.13964».pi_div_two_lt_extDihedralAngle`,
  `Papers.«arxiv-2610.13964».sum_extDihedralAngle_ge`,
  `Papers.«arxiv-2610.13964».edge_spindles_volume_ge`.

## Source correspondence

- Section 5.2 (lines 403--438, `\eqref{eq:angles}`): `extDihedralAngle`, `edgeAngleN`,
  `faceHeronQuarter`, `cos_extDihedralAngle_eq_neg_div_sqrt`, `extDihedralAngle_eq_arccos`,
  `edgeAnglePath`, `hasDerivAt_edgeAnglePath`, `abs_edgeAnglePathDeriv_le`, `schlaefli_identity`,
  `extDihedralAngle_le`, `pi_div_two_lt_extDihedralAngle`, `sum_extDihedralAngle_ge`.
- Section 5.2 (lines 439--451, `\eqref{eq:edgefinal}`): `edge_spindles_volume_ge`.

-/

@[expose] public section

namespace Papers.arxiv_2610_13964

open Set
open scoped RealInnerProductSpace

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Exterior Dihedral Angle and Cayley--Menger Polynomial Formula -/

/-- Exterior dihedral angle between faces opposite vertices `k` and `l` of a nondegenerate
tetrahedron in `ℝ^3`, defined as the angle between their outward unit normals. -/
noncomputable def extDihedralAngle (T : Affine.Simplex ℝ E3 3) (k l : Fin 4) : ℝ :=
  InnerProductGeometry.angle (T.outwardUnitNormal k) (T.outwardUnitNormal l)

/-- Definitional unfolding of `extDihedralAngle`. -/
theorem extDihedralAngle_def (T : Affine.Simplex ℝ E3 3) (k l : Fin 4) :
    extDihedralAngle T k l =
      InnerProductGeometry.angle (T.outwardUnitNormal k) (T.outwardUnitNormal l) := rfl

/-- Symmetry of `extDihedralAngle`. -/
theorem extDihedralAngle_comm (T : Affine.Simplex ℝ E3 3) (k l : Fin 4) :
    extDihedralAngle T k l = extDihedralAngle T l k :=
  InnerProductGeometry.angle_comm _ _

/-- Relation `extDihedralAngle T k l = π - T.dihedralAngle k l` with the interior angle. -/
theorem extDihedralAngle_eq_pi_sub_dihedralAngle (T : Affine.Simplex ℝ E3 3) (k l : Fin 4) :
    extDihedralAngle T k l = Real.pi - T.dihedralAngle k l := by
  rw [extDihedralAngle_def, T.dihedralAngle_eq_pi_sub_angle_outwardUnitNormal k l]; ring

/-- Cosine of `extDihedralAngle T k l` equals the inner product of the outward unit normals. -/
theorem cos_extDihedralAngle_eq_inner_outwardUnitNormal (T : Affine.Simplex ℝ E3 3)
    (k l : Fin 4) :
    Real.cos (extDihedralAngle T k l) = ⟪T.outwardUnitNormal k, T.outwardUnitNormal l⟫ := by
  rw [extDihedralAngle_def, InnerProductGeometry.cos_angle, T.norm_outwardUnitNormal k,
    T.norm_outwardUnitNormal l, mul_one, div_one]

/-- Cosine of `extDihedralAngle T k l` equals `-cos (T.dihedralAngle k l)`. -/
theorem cos_extDihedralAngle_eq_neg_cos_dihedralAngle (T : Affine.Simplex ℝ E3 3) (k l : Fin 4) :
    Real.cos (extDihedralAngle T k l) = -Real.cos (T.dihedralAngle k l) := by
  rw [extDihedralAngle_eq_pi_sub_dihedralAngle, Real.cos_pi_sub]

/-- Nonnegativity of `extDihedralAngle`. -/
theorem extDihedralAngle_nonneg (T : Affine.Simplex ℝ E3 3) (k l : Fin 4) :
    0 ≤ extDihedralAngle T k l := InnerProductGeometry.angle_nonneg _ _

/-- Upper bound `extDihedralAngle T k l ≤ π`. -/
theorem extDihedralAngle_le_pi (T : Affine.Simplex ℝ E3 3) (k l : Fin 4) :
    extDihedralAngle T k l ≤ Real.pi := InnerProductGeometry.angle_le_pi _ _

/-- The exterior dihedral angle of a face with itself is `0`. -/
@[simp]
theorem extDihedralAngle_self (T : Affine.Simplex ℝ E3 3) (k : Fin 4) :
    extDihedralAngle T k k = 0 := by
  rw [extDihedralAngle_eq_pi_sub_dihedralAngle, T.dihedralAngle_self, sub_self]

/-- Strict positivity of `extDihedralAngle T k l` for distinct faces `k ≠ l`. -/
theorem extDihedralAngle_pos (T : Affine.Simplex ℝ E3 3) {k l : Fin 4} (hkl : k ≠ l) :
    0 < extDihedralAngle T k l := by
  rw [extDihedralAngle_eq_pi_sub_dihedralAngle]
  linarith [T.dihedralAngle_lt_pi (by decide : 2 ≤ 3) hkl]

/-- Strict upper bound `extDihedralAngle T k l < π` for distinct faces `k ≠ l`. -/
theorem extDihedralAngle_lt_pi (T : Affine.Simplex ℝ E3 3) {k l : Fin 4} (hkl : k ≠ l) :
    extDihedralAngle T k l < Real.pi := by
  rw [extDihedralAngle_eq_pi_sub_dihedralAngle]
  linarith [T.dihedralAngle_pos (by decide : 2 ≤ 3) hkl]

/-- Reindexing vertices permutes `extDihedralAngle` by `e.symm`. -/
@[simp]
theorem extDihedralAngle_reindex (T : Affine.Simplex ℝ E3 3) (e : Fin 4 ≃ Fin 4) (k l : Fin 4) :
    extDihedralAngle (T.reindex e) k l = extDihedralAngle T (e.symm k) (e.symm l) := by
  simp only [extDihedralAngle_eq_pi_sub_dihedralAngle, T.dihedralAngle_reindex]

/-- Affine isometries preserve `extDihedralAngle`. -/
@[simp]
theorem extDihedralAngle_map (T : Affine.Simplex ℝ E3 3) (f : E3 →ᵃⁱ[ℝ] E3) (k l : Fin 4) :
    extDihedralAngle (T.map f.toAffineMap f.injective) k l = extDihedralAngle T k l := by
  simp only [extDihedralAngle_eq_pi_sub_dihedralAngle, T.dihedralAngle_map]

/-- Numerator polynomial `N(A, B, C, D₁, E, F₁)` in the six squared-edge deficits. -/
noncomputable def edgeAngleN (A B C D₁ E F₁ : ℝ) : ℝ :=
  1 / 4 - (B + C + D₁ + E) / 4 + F₁ / 2 - A ^ 2 / 4 + A * (B + C + D₁ + E) / 4 -
    A * F₁ / 2 - B * C / 4 + B * E / 4 + C * D₁ / 4 - D₁ * E / 4

/-- Definitional unfolding of `edgeAngleN`. -/
theorem edgeAngleN_def (A B C D₁ E F₁ : ℝ) :
    edgeAngleN A B C D₁ E F₁ =
      1 / 4 - (B + C + D₁ + E) / 4 + F₁ / 2 - A ^ 2 / 4 + A * (B + C + D₁ + E) / 4 -
        A * F₁ / 2 - B * C / 4 + B * E / 4 + C * D₁ / 4 - D₁ * E / 4 := rfl

/-- Face Heron polynomial divided by `4` in the three squared-edge deficits `(A, B, D₁)`. -/
noncomputable def faceHeronQuarter (A B D₁ : ℝ) : ℝ :=
  3 / 4 - (A + B + D₁) / 2 - (A ^ 2 + B ^ 2 + D₁ ^ 2) / 4 +
    (A * B + A * D₁ + B * D₁) / 2

/-- Definitional unfolding of `faceHeronQuarter`. -/
theorem faceHeronQuarter_def (A B D₁ : ℝ) :
    faceHeronQuarter A B D₁ =
      3 / 4 - (A + B + D₁) / 2 - (A ^ 2 + B ^ 2 + D₁ ^ 2) / 4 +
        (A * B + A * D₁ + B * D₁) / 2 := rfl

private lemma faceHeronQuarter_symm₁₂ (A B D₁ : ℝ) :
    faceHeronQuarter A B D₁ = faceHeronQuarter B A D₁ := by
  rw [faceHeronQuarter_def, faceHeronQuarter_def]; ring

private lemma faceHeronQuarter_symm₂₃ (A B D₁ : ℝ) :
    faceHeronQuarter A B D₁ = faceHeronQuarter A D₁ B := by
  rw [faceHeronQuarter_def, faceHeronQuarter_def]; ring

private lemma cayleyMenger_reindex_data (T : Affine.Simplex ℝ E3 3)
    {i j k l : Fin 4} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    let a := dist (T.points i) (T.points j) ^ 2
    let b := dist (T.points i) (T.points k) ^ 2
    let c := dist (T.points i) (T.points l) ^ 2
    let d := dist (T.points j) (T.points k) ^ 2
    let e := dist (T.points j) (T.points l) ^ 2
    let f := dist (T.points k) (T.points l) ^ 2
    let N := edgeAngleN (1 - a) (1 - b) (1 - c) (1 - d) (1 - e) (1 - f)
    let P := faceHeronQuarter (1 - a) (1 - b) (1 - d)
    let Q := faceHeronQuarter (1 - a) (1 - c) (1 - e)
    0 < P ∧ 0 < Q ∧ Real.cos (extDihedralAngle T k l) = -N / Real.sqrt (P * Q) := by
  intro a b c d e f N P Q
  let g : Fin 4 → Fin 4 := ![i, j, k, l]
  have hg_inj : Function.Injective g := by
    intro x y hxy
    fin_cases x <;> fin_cases y <;>
      simp [g, hij, hik, hil, hjk, hjl, hkl, hij.symm, hik.symm, hil.symm,
        hjk.symm, hjl.symm, hkl.symm] at hxy ⊢
  let σ : Fin 4 ≃ Fin 4 := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
  let T' : Affine.Simplex ℝ E3 3 := T.reindex σ.symm
  have hp : T'.points 0 = T.points i ∧ T'.points 1 = T.points j ∧
      T'.points 2 = T.points k ∧ T'.points 3 = T.points l := by simp [T', σ, g]
  have hs23 : ((2 : Fin 4).castSucc.succAbove 0 = (0 : Fin 4).castSucc) ∧
      ((2 : Fin 4).castSucc.succAbove 1 = (1 : Fin 4).castSucc) ∧
      ((2 : Fin 4).castSucc.succAbove 2 = (3 : Fin 4).castSucc) ∧
      ((2 : Fin 4).castSucc.succAbove 3 = Fin.last 4) ∧
      ((3 : Fin 4).castSucc.succAbove 0 = (0 : Fin 4).castSucc) ∧
      ((3 : Fin 4).castSucc.succAbove 1 = (1 : Fin 4).castSucc) ∧
      ((3 : Fin 4).castSucc.succAbove 2 = (2 : Fin 4).castSucc) ∧
      ((3 : Fin 4).castSucc.succAbove 3 = Fin.last 4) := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hcof : T'.cayleyMengerCofactor 2 3 = 4 * N := by
    rw [T'.cayleyMengerCofactor_def, show (-1 : ℝ) ^ (((2 : Fin 4) : ℕ) + ((3 : Fin 4) : ℕ)) = -1
      by norm_num, Matrix.det_fin_four]
    simp only [T'.cayleyMengerSubmatrix_apply, hs23.1, hs23.2.1, hs23.2.2.1, hs23.2.2.2.1,
      hs23.2.2.2.2.1, hs23.2.2.2.2.2.1, hs23.2.2.2.2.2.2.1, hs23.2.2.2.2.2.2.2,
      T'.cayleyMengerMatrix_castSucc_self, T'.cayleyMengerMatrix_castSucc_castSucc,
      T'.cayleyMengerMatrix_castSucc_last, T'.cayleyMengerMatrix_last_castSucc,
      T'.cayleyMengerMatrix_last_last, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2,
      dist_comm (T.points j) (T.points i), dist_comm (T.points l) (T.points i),
      dist_comm (T.points l) (T.points j), dist_comm (T.points l) (T.points k)]
    dsimp only [N, a, b, c, d, e, f]; rw [edgeAngleN_def]; ring
  have hmin3 : T'.cayleyMengerFaceMinor 3 = -4 * P := by
    rw [T'.cayleyMengerFaceMinor_def, Matrix.det_fin_four]
    simp only [T'.cayleyMengerSubmatrix_apply, hs23.2.2.2.2.1, hs23.2.2.2.2.2.1,
      hs23.2.2.2.2.2.2.1, hs23.2.2.2.2.2.2.2, T'.cayleyMengerMatrix_castSucc_self,
      T'.cayleyMengerMatrix_castSucc_castSucc, T'.cayleyMengerMatrix_castSucc_last,
      T'.cayleyMengerMatrix_last_castSucc, T'.cayleyMengerMatrix_last_last, hp.1, hp.2.1, hp.2.2.1,
      dist_comm (T.points j) (T.points i), dist_comm (T.points k) (T.points i),
      dist_comm (T.points k) (T.points j)]
    dsimp only [P, a, b, d]; rw [faceHeronQuarter_def]; ring
  have hmin2 : T'.cayleyMengerFaceMinor 2 = -4 * Q := by
    rw [T'.cayleyMengerFaceMinor_def, Matrix.det_fin_four]
    simp only [T'.cayleyMengerSubmatrix_apply, hs23.1, hs23.2.1, hs23.2.2.1, hs23.2.2.2.1,
      T'.cayleyMengerMatrix_castSucc_self, T'.cayleyMengerMatrix_castSucc_castSucc,
      T'.cayleyMengerMatrix_castSucc_last, T'.cayleyMengerMatrix_last_castSucc,
      T'.cayleyMengerMatrix_last_last, hp.1, hp.2.1, hp.2.2.2,
      dist_comm (T.points j) (T.points i), dist_comm (T.points l) (T.points i),
      dist_comm (T.points l) (T.points j)]
    dsimp only [Q, a, c, e]; rw [faceHeronQuarter_def]; ring
  have hP_pos : 0 < P := by
    linarith [T'.cayleyMengerFaceMinor_eq_neg_sixteen_mul_volume_sq 3,
      sq_pos_of_pos (Affine.Simplex.volume_pos (T'.faceOpposite 3))]
  have hQ_pos : 0 < Q := by
    linarith [T'.cayleyMengerFaceMinor_eq_neg_sixteen_mul_volume_sq 2,
      sq_pos_of_pos (Affine.Simplex.volume_pos (T'.faceOpposite 2))]
  have hcos : Real.cos (extDihedralAngle T k l) = -N / Real.sqrt (P * Q) := by
    rw [show extDihedralAngle T k l = extDihedralAngle T' 2 3 by
        simp only [extDihedralAngle_reindex, T', Equiv.symm_symm, σ, g]; rfl,
      cos_extDihedralAngle_eq_neg_cos_dihedralAngle,
      T'.cos_dihedralAngle_eq_cayleyMengerCofactor_div 2 3, hcof, hmin2, hmin3,
      show (-4 * Q) * (-4 * P) = 4 ^ 2 * (P * Q) by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    field_simp [(Real.sqrt_pos.mpr (mul_pos hP_pos hQ_pos)).ne']
  exact ⟨hP_pos, hQ_pos, hcos⟩

/-- Strict positivity of `faceHeronQuarter` on the squared-edge deficits of a triangular face. -/
theorem faceHeronQuarter_pos_of_distinct (T : Affine.Simplex ℝ E3 3)
    {i j k l : Fin 4} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    0 < faceHeronQuarter (1 - dist (T.points i) (T.points j) ^ 2)
      (1 - dist (T.points i) (T.points k) ^ 2)
      (1 - dist (T.points j) (T.points k) ^ 2) :=
  (cayleyMenger_reindex_data T hij hik hil hjk hjl hkl).1

/-- Cayley--Menger formula for `Real.cos (extDihedralAngle T k l)` in terms of the six
squared-edge deficits along the opposite edge `{i, j}`. -/
theorem cos_extDihedralAngle_eq_neg_div_sqrt (T : Affine.Simplex ℝ E3 3)
    {i j k l : Fin 4} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    let A := 1 - dist (T.points i) (T.points j) ^ 2
    let B := 1 - dist (T.points i) (T.points k) ^ 2
    let C := 1 - dist (T.points i) (T.points l) ^ 2
    let D₁ := 1 - dist (T.points j) (T.points k) ^ 2
    let E := 1 - dist (T.points j) (T.points l) ^ 2
    let F₁ := 1 - dist (T.points k) (T.points l) ^ 2
    Real.cos (extDihedralAngle T k l) =
      -edgeAngleN A B C D₁ E F₁ /
        Real.sqrt (faceHeronQuarter A B D₁ * faceHeronQuarter A C E) :=
  (cayleyMenger_reindex_data T hij hik hil hjk hjl hkl).2.2

/-- Exact `Real.arccos` formula for `extDihedralAngle T k l` in terms of the six deficits. -/
theorem extDihedralAngle_eq_arccos (T : Affine.Simplex ℝ E3 3)
    {i j k l : Fin 4} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    let A := 1 - dist (T.points i) (T.points j) ^ 2
    let B := 1 - dist (T.points i) (T.points k) ^ 2
    let C := 1 - dist (T.points i) (T.points l) ^ 2
    let D₁ := 1 - dist (T.points j) (T.points k) ^ 2
    let E := 1 - dist (T.points j) (T.points l) ^ 2
    let F₁ := 1 - dist (T.points k) (T.points l) ^ 2
    extDihedralAngle T k l = Real.arccos (-edgeAngleN A B C D₁ E F₁ /
      Real.sqrt (faceHeronQuarter A B D₁ * faceHeronQuarter A C E)) := by
  dsimp only
  rw [← cos_extDihedralAngle_eq_neg_div_sqrt T hij hik hil hjk hjl hkl,
    Real.arccos_cos (extDihedralAngle_nonneg T k l) (extDihedralAngle_le_pi T k l)]

private lemma arccos_neg_one_third : Real.arccos (-(1 / 3 : ℝ)) = betaZero := by
  rw [Real.arccos_eq_pi_div_two_sub_arcsin, Real.arcsin_neg, sub_neg_eq_add,
    betaZero_def, phiZero_def]

/-- Every exterior dihedral angle between distinct faces of `EuclideanGeometry.regularTetrahedron`
equals `betaZero`. -/
theorem extDihedralAngle_regularTetrahedron {k l : Fin 4} (hkl : k ≠ l) :
    extDihedralAngle EuclideanGeometry.regularTetrahedron k l = betaZero := by
  obtain ⟨i, j, hij, hik, hil, hjk, hjl⟩ :
      ∃ i j : Fin 4, i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l := by
    fin_cases k <;> fin_cases l
    all_goals first | exact absurd rfl hkl | exact ⟨0, 1, by decide⟩ | exact ⟨0, 2, by decide⟩ |
      exact ⟨0, 3, by decide⟩ | exact ⟨1, 2, by decide⟩ | exact ⟨1, 3, by decide⟩ |
      exact ⟨2, 3, by decide⟩
  have hdist : ∀ a b : Fin 4, a ≠ b →
      dist (EuclideanGeometry.regularTetrahedron.points a)
        (EuclideanGeometry.regularTetrahedron.points b) ^ 2 = 8 := by
    intro a b hab
    rw [EuclideanGeometry.regularTetrahedron_points, EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
    fin_cases a <;> fin_cases b
    all_goals first | exact absurd rfl hab | (simp [Real.dist_eq]; norm_num)
  rw [extDihedralAngle_eq_arccos EuclideanGeometry.regularTetrahedron hij hik hil hjk hjl hkl,
    hdist i j hij, hdist i k hik, hdist i l hil, hdist j k hjk, hdist j l hjl, hdist k l hkl,
    show edgeAngleN (1 - 8) (1 - 8) (1 - 8) (1 - 8) (1 - 8) (1 - 8) = 16 by
      rw [edgeAngleN_def]; norm_num,
    show faceHeronQuarter (1 - 8) (1 - 8) (1 - 8) = 48 by rw [faceHeronQuarter_def]; norm_num,
    show (48 * 48 : ℝ) = 48 ^ 2 by ring, Real.sqrt_sq (by norm_num)]
  norm_num [← arccos_neg_one_third]

/-! ### 2. Deficit-Interpolation Path and Derivative Bounds -/

private lemma edgeAngleN_pos_of_simplex {A B C D₁ E F₁ : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hD₁ : 0 ≤ D₁) (hE : 0 ≤ E) (hF₁ : 0 ≤ F₁)
    (hsum : A + B + C + D₁ + E + F₁ ≤ 6 / 100) : 0 < edgeAngleN A B C D₁ E F₁ := by
  rw [edgeAngleN_def]
  have hmul : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y → x ≤ 6 / 100 → y ≤ 6 / 100 →
      x * y ≤ (6 / 100) * (6 / 100) := fun _ hy hx' hy' ↦ mul_le_mul hx' hy' hy (by norm_num)
  have hAA : A ^ 2 ≤ (6 / 100) * (6 / 100) := by
    rw [sq]; exact hmul hA hA (by linarith) (by linarith)
  have hAF := hmul hA hF₁ (by linarith) (by linarith)
  have hBC := hmul hB hC (by linarith) (by linarith)
  have hDE := hmul hD₁ hE (by linarith) (by linarith)
  have h1 := mul_nonneg hA (show 0 ≤ B + C + D₁ + E by linarith)
  linarith [mul_nonneg hB hE, mul_nonneg hC hD₁]

private lemma edgeAngleN_le_of_simplex {A B C D₁ E F₁ : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hD₁ : 0 ≤ D₁) (hE : 0 ≤ E) (hF₁ : 0 ≤ F₁)
    (hsum : A + B + C + D₁ + E + F₁ ≤ 6 / 100) : edgeAngleN A B C D₁ E F₁ ≤ 2818 / 10000 := by
  rw [edgeAngleN_def]
  have hBE := mul_le_mul_of_nonneg_left (show E ≤ 6 / 100 by linarith) hB
  have hCD := mul_le_mul_of_nonneg_left (show D₁ ≤ 6 / 100 by linarith) hC
  have hBCDE := mul_le_mul_of_nonneg_left (show 6 / 100 ≤ 1 - A by linarith)
    (show 0 ≤ B + C + D₁ + E by linarith)
  have hFA := mul_le_mul (show F₁ ≤ 6 / 100 by linarith) (show 1 - A ≤ 1 by linarith)
    (show 0 ≤ 1 - A by linarith) (by norm_num)
  linarith [sq_nonneg A, mul_nonneg hB hC, mul_nonneg hD₁ hE]

private lemma faceHeronQuarter_ge_of_simplex {A B D₁ : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hD₁ : 0 ≤ D₁) (hsum : A + B + D₁ ≤ 6 / 100) :
    7191 / 10000 ≤ faceHeronQuarter A B D₁ := by
  rw [faceHeronQuarter_def, show 3 / 4 - (A + B + D₁) / 2 - (A ^ 2 + B ^ 2 + D₁ ^ 2) / 4 +
      (A * B + A * D₁ + B * D₁) / 2 =
    3 / 4 - (A + B + D₁) / 2 - (A + B + D₁) ^ 2 / 4 + (A * B + A * D₁ + B * D₁) by ring]
  have hS2 : (A + B + D₁) ^ 2 ≤ (6 / 100) ^ 2 := sq_le_sq' (by linarith) hsum
  linarith [mul_nonneg hA hB, mul_nonneg hA hD₁, mul_nonneg hB hD₁]

/-- Deficit-interpolated numerator `N_e(t)` along the segment `t ↦ t • δ`. -/
noncomputable def edgeAnglePathN (A B C D₁ E F₁ t : ℝ) : ℝ :=
  edgeAngleN (t * A) (t * B) (t * C) (t * D₁) (t * E) (t * F₁)

/-- Definitional unfolding of `edgeAnglePathN`. -/
theorem edgeAnglePathN_def (A B C D₁ E F₁ t : ℝ) : edgeAnglePathN A B C D₁ E F₁ t =
    edgeAngleN (t * A) (t * B) (t * C) (t * D₁) (t * E) (t * F₁) := rfl

/-- Derivative `N_e'(t)` of `edgeAnglePathN` in partial-derivative form. -/
noncomputable def edgeAnglePathNDeriv (A B C D₁ E F₁ t : ℝ) : ℝ :=
  (-(t * A) / 2 + (t * B + t * C + t * D₁ + t * E) / 4 - (t * F₁) / 2) * A +
    (-1 / 4 + (t * A - t * C + t * E) / 4) * B + (-1 / 4 + (t * A - t * B + t * D₁) / 4) * C +
    (-1 / 4 + (t * A + t * C - t * E) / 4) * D₁ + (-1 / 4 + (t * A + t * B - t * D₁) / 4) * E +
    (1 / 2 - (t * A) / 2) * F₁

/-- Definitional unfolding of `edgeAnglePathNDeriv`. -/
theorem edgeAnglePathNDeriv_def (A B C D₁ E F₁ t : ℝ) : edgeAnglePathNDeriv A B C D₁ E F₁ t =
    (-(t * A) / 2 + (t * B + t * C + t * D₁ + t * E) / 4 - (t * F₁) / 2) * A +
      (-1 / 4 + (t * A - t * C + t * E) / 4) * B + (-1 / 4 + (t * A - t * B + t * D₁) / 4) * C +
      (-1 / 4 + (t * A + t * C - t * E) / 4) * D₁ +
      (-1 / 4 + (t * A + t * B - t * D₁) / 4) * E + (1 / 2 - (t * A) / 2) * F₁ := rfl

/-- Deficit-interpolated face polynomial `P(t)` along the segment `t ↦ t • δ`. -/
noncomputable def edgeAnglePathP (A B D₁ t : ℝ) : ℝ :=
  faceHeronQuarter (t * A) (t * B) (t * D₁)

/-- Definitional unfolding of `edgeAnglePathP`. -/
theorem edgeAnglePathP_def (A B D₁ t : ℝ) :
    edgeAnglePathP A B D₁ t = faceHeronQuarter (t * A) (t * B) (t * D₁) := rfl

/-- Derivative `P'(t)` of `edgeAnglePathP` in partial-derivative form. -/
noncomputable def edgeAnglePathPDeriv (A B D₁ t : ℝ) : ℝ :=
  (-1 / 2 - (t * A) / 2 + (t * B + t * D₁) / 2) * A +
    (-1 / 2 - (t * B) / 2 + (t * A + t * D₁) / 2) * B +
    (-1 / 2 - (t * D₁) / 2 + (t * A + t * B) / 2) * D₁

/-- Definitional unfolding of `edgeAnglePathPDeriv`. -/
theorem edgeAnglePathPDeriv_def (A B D₁ t : ℝ) : edgeAnglePathPDeriv A B D₁ t =
    (-1 / 2 - (t * A) / 2 + (t * B + t * D₁) / 2) * A +
      (-1 / 2 - (t * B) / 2 + (t * A + t * D₁) / 2) * B +
      (-1 / 2 - (t * D₁) / 2 + (t * A + t * B) / 2) * D₁ := rfl

private lemma edgeAnglePathP_symm₁₂ (A B D₁ t : ℝ) :
    edgeAnglePathP A B D₁ t = edgeAnglePathP B A D₁ t := faceHeronQuarter_symm₁₂ _ _ _

private lemma edgeAnglePathP_rot (A B D₁ t : ℝ) :
    edgeAnglePathP A B D₁ t = edgeAnglePathP B D₁ A t := by
  rw [edgeAnglePathP_symm₁₂, edgeAnglePathP_def, edgeAnglePathP_def, faceHeronQuarter_symm₂₃]

private lemma edgeAnglePathPDeriv_symm₁₂ (A B D₁ t : ℝ) :
    edgeAnglePathPDeriv A B D₁ t = edgeAnglePathPDeriv B A D₁ t := by
  rw [edgeAnglePathPDeriv_def, edgeAnglePathPDeriv_def]; ring

private lemma edgeAnglePathPDeriv_rot (A B D₁ t : ℝ) :
    edgeAnglePathPDeriv A B D₁ t = edgeAnglePathPDeriv B D₁ A t := by
  rw [edgeAnglePathPDeriv_def, edgeAnglePathPDeriv_def]; ring

/-- Deficit-interpolated exterior dihedral angle
`β_e(t) = arccos (-N_e(t) / √(P_e(t) * Q_e(t)))`. -/
noncomputable def edgeAnglePath (A B C D₁ E F₁ t : ℝ) : ℝ :=
  Real.arccos (-edgeAnglePathN A B C D₁ E F₁ t /
    Real.sqrt (edgeAnglePathP A B D₁ t * edgeAnglePathP A C E t))

/-- Definitional unfolding of `edgeAnglePath`. -/
theorem edgeAnglePath_def (A B C D₁ E F₁ t : ℝ) :
    edgeAnglePath A B C D₁ E F₁ t = Real.arccos (-edgeAnglePathN A B C D₁ E F₁ t /
      Real.sqrt (edgeAnglePathP A B D₁ t * edgeAnglePathP A C E t)) := rfl

/-- Closed-form derivative `β_e'(t)` of `edgeAnglePath` on `[0, 1]`. -/
noncomputable def edgeAnglePathDeriv (A B C D₁ E F₁ t : ℝ) : ℝ :=
  (2 * edgeAnglePathNDeriv A B C D₁ E F₁ t - edgeAnglePathN A B C D₁ E F₁ t *
    (edgeAnglePathPDeriv A B D₁ t / edgeAnglePathP A B D₁ t +
      edgeAnglePathPDeriv A C E t / edgeAnglePathP A C E t)) /
    (2 * Real.sqrt (edgeAnglePathP A B D₁ t * edgeAnglePathP A C E t -
      edgeAnglePathN A B C D₁ E F₁ t ^ 2))

/-- Definitional unfolding of `edgeAnglePathDeriv`. -/
theorem edgeAnglePathDeriv_def (A B C D₁ E F₁ t : ℝ) : edgeAnglePathDeriv A B C D₁ E F₁ t =
    (2 * edgeAnglePathNDeriv A B C D₁ E F₁ t - edgeAnglePathN A B C D₁ E F₁ t *
      (edgeAnglePathPDeriv A B D₁ t / edgeAnglePathP A B D₁ t +
        edgeAnglePathPDeriv A C E t / edgeAnglePathP A C E t)) /
      (2 * Real.sqrt (edgeAnglePathP A B D₁ t * edgeAnglePathP A C E t -
        edgeAnglePathN A B C D₁ E F₁ t ^ 2)) := rfl

/-- At `t = 0`, `edgeAnglePath` evaluates to `betaZero`. -/
theorem edgeAnglePath_zero (A B C D₁ E F₁ : ℝ) :
    edgeAnglePath A B C D₁ E F₁ 0 = betaZero := by
  rw [edgeAnglePath_def, edgeAnglePathN_def, edgeAnglePathP_def, edgeAnglePathP_def]
  simp only [zero_mul]
  rw [show edgeAngleN 0 0 0 0 0 0 = 1 / 4 by rw [edgeAngleN_def]; norm_num,
    show faceHeronQuarter 0 0 0 = 3 / 4 by rw [faceHeronQuarter_def]; norm_num,
    show (3 / 4 : ℝ) * (3 / 4) = (3 / 4) ^ 2 by ring, Real.sqrt_sq (by norm_num)]
  norm_num [← arccos_neg_one_third]

/-- At `t = 1`, `edgeAnglePath` evaluated on the six edge deficits equals `extDihedralAngle`. -/
theorem edgeAnglePath_one_eq_extDihedralAngle (T : Affine.Simplex ℝ E3 3)
    {i j k l : Fin 4} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    edgeAnglePath (1 - dist (T.points i) (T.points j) ^ 2)
      (1 - dist (T.points i) (T.points k) ^ 2) (1 - dist (T.points i) (T.points l) ^ 2)
      (1 - dist (T.points j) (T.points k) ^ 2) (1 - dist (T.points j) (T.points l) ^ 2)
      (1 - dist (T.points k) (T.points l) ^ 2) 1 = extDihedralAngle T k l := by
  rw [edgeAnglePath_def, edgeAnglePathN_def, edgeAnglePathP_def, edgeAnglePathP_def]
  simp only [one_mul]; exact (extDihedralAngle_eq_arccos T hij hik hil hjk hjl hkl).symm

/-- `HasDerivAt` for `edgeAnglePathN`. -/
theorem hasDerivAt_edgeAnglePathN (A B C D₁ E F₁ t : ℝ) :
    HasDerivAt (edgeAnglePathN A B C D₁ E F₁) (edgeAnglePathNDeriv A B C D₁ E F₁ t) t := by
  let c₁ : ℝ := -(B + C + D₁ + E) / 4 + F₁ / 2
  let c₂ : ℝ := -A ^ 2 / 4 + A * (B + C + D₁ + E) / 4 - A * F₁ / 2 -
    B * C / 4 + B * E / 4 + C * D₁ / 4 - D₁ * E / 4
  have hfun : edgeAnglePathN A B C D₁ E F₁ = fun s ↦ 1 / 4 + s * c₁ + s ^ 2 * c₂ := by
    funext s; rw [edgeAnglePathN_def, edgeAngleN_def]; dsimp only [c₁, c₂]; ring
  have hd : HasDerivAt (fun s : ℝ ↦ 1 / 4 + s * c₁ + s ^ 2 * c₂) (c₁ + 2 * t * c₂) t := by
    convert ((hasDerivAt_const t (1 / 4 : ℝ)).fun_add ((hasDerivAt_id' t).mul_const c₁)).fun_add
      ((hasDerivAt_pow 2 t).mul_const c₂) using 1; ring
  rw [hfun]; refine hd.congr_deriv ?_; rw [edgeAnglePathNDeriv_def]; dsimp only [c₁, c₂]; ring

/-- `HasDerivAt` for `edgeAnglePathP`. -/
theorem hasDerivAt_edgeAnglePathP (A B D₁ t : ℝ) :
    HasDerivAt (edgeAnglePathP A B D₁) (edgeAnglePathPDeriv A B D₁ t) t := by
  let c₁ : ℝ := -(A + B + D₁) / 2
  let c₂ : ℝ := -(A ^ 2 + B ^ 2 + D₁ ^ 2) / 4 + (A * B + A * D₁ + B * D₁) / 2
  have hfun : edgeAnglePathP A B D₁ = fun s ↦ 3 / 4 + s * c₁ + s ^ 2 * c₂ := by
    funext s; rw [edgeAnglePathP_def, faceHeronQuarter_def]; dsimp only [c₁, c₂]; ring
  have hd : HasDerivAt (fun s : ℝ ↦ 3 / 4 + s * c₁ + s ^ 2 * c₂) (c₁ + 2 * t * c₂) t := by
    convert ((hasDerivAt_const t (3 / 4 : ℝ)).fun_add ((hasDerivAt_id' t).mul_const c₁)).fun_add
      ((hasDerivAt_pow 2 t).mul_const c₂) using 1; ring
  rw [hfun]; refine hd.congr_deriv ?_; rw [edgeAnglePathPDeriv_def]; dsimp only [c₁, c₂]; ring

/-- Positivity and upper bound `0 < N(t) ≤ 2818 / 10000` along `[0, 1]`. -/
theorem edgeAnglePathN_bounds {A B C D₁ E F₁ t : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hD₁ : 0 ≤ D₁) (hE : 0 ≤ E) (hF₁ : 0 ≤ F₁)
    (hsum : A + B + C + D₁ + E + F₁ ≤ 6 / 100) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < edgeAnglePathN A B C D₁ E F₁ t ∧ edgeAnglePathN A B C D₁ E F₁ t ≤ 2818 / 10000 := by
  have htsum : t * A + t * B + t * C + t * D₁ + t * E + t * F₁ ≤ 6 / 100 := by
    have := mul_le_of_le_one_left (by linarith : 0 ≤ A + B + C + D₁ + E + F₁) ht.2; linarith
  rw [edgeAnglePathN_def]
  exact ⟨edgeAngleN_pos_of_simplex (mul_nonneg ht.1 hA) (mul_nonneg ht.1 hB) (mul_nonneg ht.1 hC)
      (mul_nonneg ht.1 hD₁) (mul_nonneg ht.1 hE) (mul_nonneg ht.1 hF₁) htsum,
    edgeAngleN_le_of_simplex (mul_nonneg ht.1 hA) (mul_nonneg ht.1 hB) (mul_nonneg ht.1 hC)
      (mul_nonneg ht.1 hD₁) (mul_nonneg ht.1 hE) (mul_nonneg ht.1 hF₁) htsum⟩

/-- Lower bound `7191 / 10000 ≤ P(t)` along `[0, 1]`. -/
theorem edgeAnglePathP_ge {A B D₁ t : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hD₁ : 0 ≤ D₁) (hsum : A + B + D₁ ≤ 6 / 100)
    (ht : t ∈ Icc (0 : ℝ) 1) : 7191 / 10000 ≤ edgeAnglePathP A B D₁ t := by
  have htsum : t * A + t * B + t * D₁ ≤ 6 / 100 := by
    have := mul_le_of_le_one_left (by linarith : 0 ≤ A + B + D₁) ht.2; linarith
  rw [edgeAnglePathP_def]
  exact faceHeronQuarter_ge_of_simplex
    (mul_nonneg ht.1 hA) (mul_nonneg ht.1 hB) (mul_nonneg ht.1 hD₁) htsum

private lemma abs_mul_le_const_mul (M c : ℝ) {x : ℝ} (hc : |c| ≤ M) (hx : 0 ≤ x) :
    |c * x| ≤ M * x := by rw [abs_mul, abs_of_nonneg hx]; exact mul_le_mul_of_nonneg_right hc hx

private lemma abs_add_three (a₁ a₂ a₃ : ℝ) : |a₁ + a₂ + a₃| ≤ |a₁| + |a₂| + |a₃| := by
  linarith [abs_add_le (a₁ + a₂) a₃, abs_add_le a₁ a₂]

private lemma abs_add_six (a₁ a₂ a₃ a₄ a₅ a₆ : ℝ) :
    |a₁ + a₂ + a₃ + a₄ + a₅ + a₆| ≤ |a₁| + |a₂| + |a₃| + |a₄| + |a₅| + |a₆| := by
  linarith [abs_add_three (a₁ + a₂ + a₃ + a₄) a₅ a₆, abs_add_three (a₁ + a₂) a₃ a₄,
    abs_add_le a₁ a₂]

/-- Derivative bound `|N'(t)| ≤ (1 / 2) * D` along `[0, 1]`. -/
theorem abs_edgeAnglePathNDeriv_le {A B C D₁ E F₁ t : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hD₁ : 0 ≤ D₁) (hE : 0 ≤ E) (hF₁ : 0 ≤ F₁)
    (hsum : A + B + C + D₁ + E + F₁ ≤ 6 / 100) (ht : t ∈ Icc (0 : ℝ) 1) :
    |edgeAnglePathNDeriv A B C D₁ E F₁ t| ≤ (1 / 2) * (A + B + C + D₁ + E + F₁) := by
  have htA := mul_nonneg ht.1 hA; have htB := mul_nonneg ht.1 hB; have htC := mul_nonneg ht.1 hC
  have htD₁ := mul_nonneg ht.1 hD₁; have htE := mul_nonneg ht.1 hE; have htF₁ := mul_nonneg ht.1 hF₁
  have htsum : t * A + t * B + t * C + t * D₁ + t * E + t * F₁ ≤ 6 / 100 := by
    have := mul_le_of_le_one_left (by linarith : 0 ≤ A + B + C + D₁ + E + F₁) ht.2; linarith
  have h1 := abs_mul_le_const_mul (1 / 2)
    (-(t * A) / 2 + (t * B + t * C + t * D₁ + t * E) / 4 - (t * F₁) / 2)
    (abs_le.mpr ⟨by linarith, by linarith⟩) hA
  have h2 := abs_mul_le_const_mul (1 / 2) (-1 / 4 + (t * A - t * C + t * E) / 4)
    (abs_le.mpr ⟨by linarith, by linarith⟩) hB
  have h3 := abs_mul_le_const_mul (1 / 2) (-1 / 4 + (t * A - t * B + t * D₁) / 4)
    (abs_le.mpr ⟨by linarith, by linarith⟩) hC
  have h4 := abs_mul_le_const_mul (1 / 2) (-1 / 4 + (t * A + t * C - t * E) / 4)
    (abs_le.mpr ⟨by linarith, by linarith⟩) hD₁
  have h5 := abs_mul_le_const_mul (1 / 2) (-1 / 4 + (t * A + t * B - t * D₁) / 4)
    (abs_le.mpr ⟨by linarith, by linarith⟩) hE
  have h6 := abs_mul_le_const_mul (1 / 2) (1 / 2 - (t * A) / 2)
    (abs_le.mpr ⟨by linarith, by linarith⟩) hF₁
  rw [edgeAnglePathNDeriv_def]; exact (abs_add_six _ _ _ _ _ _).trans (by linarith)

/-- Derivative bound `|P'(t)| ≤ (53 / 100) * (A + B + D₁)` along `[0, 1]`. -/
theorem abs_edgeAnglePathPDeriv_le {A B D₁ t : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hD₁ : 0 ≤ D₁) (hsum : A + B + D₁ ≤ 6 / 100)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    |edgeAnglePathPDeriv A B D₁ t| ≤ (53 / 100) * (A + B + D₁) := by
  have htA := mul_nonneg ht.1 hA; have htB := mul_nonneg ht.1 hB; have htD₁ := mul_nonneg ht.1 hD₁
  have htsum : t * A + t * B + t * D₁ ≤ 6 / 100 := by
    have := mul_le_of_le_one_left (by linarith : 0 ≤ A + B + D₁) ht.2; linarith
  have h1 := abs_mul_le_const_mul (53 / 100) (-1 / 2 - (t * A) / 2 + (t * B + t * D₁) / 2)
    (abs_le.mpr ⟨by linarith, by linarith⟩) hA
  have h2 := abs_mul_le_const_mul (53 / 100) (-1 / 2 - (t * B) / 2 + (t * A + t * D₁) / 2)
    (abs_le.mpr ⟨by linarith, by linarith⟩) hB
  have h3 := abs_mul_le_const_mul (53 / 100) (-1 / 2 - (t * D₁) / 2 + (t * A + t * B) / 2)
    (abs_le.mpr ⟨by linarith, by linarith⟩) hD₁
  rw [edgeAnglePathPDeriv_def]; exact (abs_add_three _ _ _).trans (by linarith)

private lemma path_radicand_lower {A B C D₁ E F₁ t : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hD₁ : 0 ≤ D₁) (hE : 0 ≤ E) (hF₁ : 0 ≤ F₁)
    (hsum : A + B + C + D₁ + E + F₁ ≤ 6 / 100) (ht : t ∈ Icc (0 : ℝ) 1) :
    ((7191 / 10000 : ℝ) * (919 / 1000)) ^ 2 <
      edgeAnglePathP A B D₁ t * edgeAnglePathP A C E t - edgeAnglePathN A B C D₁ E F₁ t ^ 2 := by
  obtain ⟨_, hN_le⟩ := edgeAnglePathN_bounds hA hB hC hD₁ hE hF₁ hsum ht
  have hP_ge := edgeAnglePathP_ge hA hB hD₁ (by linarith) ht
  have hQ_ge := edgeAnglePathP_ge hA hC hE (by linarith) ht
  have hN2 := sq_le_sq' (by linarith) hN_le
  have hPQ := mul_le_mul hP_ge hQ_ge (by norm_num) (by linarith)
  linarith

/-- Differentiability `HasDerivAt edgeAnglePath (edgeAnglePathDeriv ...) t` on `[0, 1]`. -/
theorem hasDerivAt_edgeAnglePath {A B C D₁ E F₁ t : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hD₁ : 0 ≤ D₁) (hE : 0 ≤ E) (hF₁ : 0 ≤ F₁)
    (hsum : A + B + C + D₁ + E + F₁ ≤ 6 / 100) (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (edgeAnglePath A B C D₁ E F₁) (edgeAnglePathDeriv A B C D₁ E F₁ t) t := by
  obtain ⟨_, hN_le⟩ := edgeAnglePathN_bounds hA hB hC hD₁ hE hF₁ hsum ht
  have hP_ge := edgeAnglePathP_ge hA hB hD₁ (by linarith) ht
  have hQ_ge := edgeAnglePathP_ge hA hC hE (by linarith) ht
  have hrad := path_radicand_lower hA hB hC hD₁ hE hF₁ hsum ht
  set N := edgeAnglePathN A B C D₁ E F₁ t; set N' := edgeAnglePathNDeriv A B C D₁ E F₁ t
  set P := edgeAnglePathP A B D₁ t; set P' := edgeAnglePathPDeriv A B D₁ t
  set Q := edgeAnglePathP A C E t; set Q' := edgeAnglePathPDeriv A C E t
  have hP_pos : 0 < P := by linarith
  have hQ_pos : 0 < Q := by linarith
  have hPQ_pos := mul_pos hP_pos hQ_pos
  have hS_pos := Real.sqrt_pos.mpr hPQ_pos
  have hsub_pos : 0 < P * Q - N ^ 2 := lt_trans (by positivity) hrad
  have hc_deriv : HasDerivAt
      (fun s ↦ -edgeAnglePathN A B C D₁ E F₁ s /
        Real.sqrt (edgeAnglePathP A B D₁ s * edgeAnglePathP A C E s))
      ((-N' * Real.sqrt (P * Q) - (-N) * ((P' * Q + P * Q') / (2 * Real.sqrt (P * Q)))) /
        Real.sqrt (P * Q) ^ 2) t := by
    have hS_deriv : HasDerivAt
        (fun s ↦ Real.sqrt (edgeAnglePathP A B D₁ s * edgeAnglePathP A C E s))
        ((P' * Q + P * Q') / (2 * Real.sqrt (P * Q))) t := by
      convert ((hasDerivAt_edgeAnglePathP A B D₁ t).fun_mul
        (hasDerivAt_edgeAnglePathP A C E t)).sqrt hPQ_pos.ne' using 1
    exact (hasDerivAt_edgeAnglePathN A B C D₁ E F₁ t).neg.fun_div hS_deriv hS_pos.ne'
  have hS_ge : (7191 / 10000 : ℝ) ≤ Real.sqrt (P * Q) :=
    Real.le_sqrt_of_sq_le (by rw [sq]; exact mul_le_mul hP_ge hQ_ge (by norm_num) (by linarith))
  have hc_lt_one : -N / Real.sqrt (P * Q) < 1 := (div_lt_one hS_pos).mpr (by linarith)
  have hc_gt_neg_one : -1 < -N / Real.sqrt (P * Q) := by rw [lt_div_iff₀ hS_pos]; linarith
  have hcomp := (Real.hasDerivAt_arccos hc_gt_neg_one.ne' hc_lt_one.ne).comp t hc_deriv
  rw [show (Real.arccos ∘ fun s ↦ -edgeAnglePathN A B C D₁ E F₁ s /
      Real.sqrt (edgeAnglePathP A B D₁ s * edgeAnglePathP A C E s)) =
      edgeAnglePath A B C D₁ E F₁ from funext fun _ ↦ rfl] at hcomp
  refine hcomp.congr_deriv ?_; rw [edgeAnglePathDeriv_def]
  have hS_sq := Real.sq_sqrt hPQ_pos.le
  rw [show Real.sqrt (1 - (-N / Real.sqrt (P * Q)) ^ 2) =
      Real.sqrt (P * Q - N ^ 2) / Real.sqrt (P * Q) by
    rw [show 1 - (-N / Real.sqrt (P * Q)) ^ 2 = (P * Q - N ^ 2) / (P * Q) by
      field_simp [hS_pos.ne']; rw [hS_sq], Real.sqrt_div hsub_pos.le]]
  have hsub_ne := (Real.sqrt_pos.mpr hsub_pos).ne'
  change -(1 / (Real.sqrt (P * Q - N ^ 2) / Real.sqrt (P * Q))) *
      ((-N' * Real.sqrt (P * Q) - -N * ((P' * Q + P * Q') / (2 * Real.sqrt (P * Q)))) /
        Real.sqrt (P * Q) ^ 2) =
    (2 * N' - N * (P' / P + Q' / Q)) / (2 * Real.sqrt (P * Q - N ^ 2))
  rw [hS_sq]; field_simp [hS_pos.ne', hsub_ne, hP_pos.ne', hQ_pos.ne']; rw [hS_sq]; ring

/-- Derivative bound `|edgeAnglePathDeriv A B C D₁ E F₁ t| ≤ (11 / 10) * D` on `[0, 1]`. -/
theorem abs_edgeAnglePathDeriv_le {A B C D₁ E F₁ t : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hD₁ : 0 ≤ D₁) (hE : 0 ≤ E) (hF₁ : 0 ≤ F₁)
    (hsum : A + B + C + D₁ + E + F₁ ≤ 6 / 100) (ht : t ∈ Icc (0 : ℝ) 1) :
    |edgeAnglePathDeriv A B C D₁ E F₁ t| ≤ (11 / 10) * (A + B + C + D₁ + E + F₁) := by
  obtain ⟨hN_pos, hN_le⟩ := edgeAnglePathN_bounds hA hB hC hD₁ hE hF₁ hsum ht
  have hP_ge := edgeAnglePathP_ge hA hB hD₁ (by linarith) ht
  have hQ_ge := edgeAnglePathP_ge hA hC hE (by linarith) ht
  have hrad := path_radicand_lower hA hB hC hD₁ hE hF₁ hsum ht
  have hN'_le := abs_edgeAnglePathNDeriv_le hA hB hC hD₁ hE hF₁ hsum ht
  have hP'_le := abs_edgeAnglePathPDeriv_le hA hB hD₁ (by linarith) ht
  have hQ'_le := abs_edgeAnglePathPDeriv_le hA hC hE (by linarith) ht
  set N := edgeAnglePathN A B C D₁ E F₁ t; set N' := edgeAnglePathNDeriv A B C D₁ E F₁ t
  set P := edgeAnglePathP A B D₁ t; set P' := edgeAnglePathPDeriv A B D₁ t
  set Q := edgeAnglePathP A C E t; set Q' := edgeAnglePathPDeriv A C E t
  set D := A + B + C + D₁ + E + F₁
  have hD_nn : 0 ≤ D := by linarith
  have hP_pos : 0 < P := by linarith
  have hQ_pos : 0 < Q := by linarith
  have hden_ge := Real.le_sqrt_of_sq_le hrad.le
  have hden_pos : 0 < Real.sqrt (P * Q - N ^ 2) := lt_of_lt_of_le (by norm_num) hden_ge
  have hNP : N / P ≤ 392 / 1000 := (div_le_iff₀ hP_pos).mpr
    (by linarith [mul_le_mul_of_nonneg_left hP_ge (by norm_num : (0 : ℝ) ≤ 392 / 1000)])
  have hNQ : N / Q ≤ 392 / 1000 := (div_le_iff₀ hQ_pos).mpr
    (by linarith [mul_le_mul_of_nonneg_left hQ_ge (by norm_num : (0 : ℝ) ≤ 392 / 1000)])
  have hnum_eq : edgeAnglePathDeriv A B C D₁ E F₁ t =
      (N' - (N / (2 * P)) * P' - (N / (2 * Q)) * Q') / Real.sqrt (P * Q - N ^ 2) := by
    rw [edgeAnglePathDeriv_def]
    change (2 * N' - N * (P' / P + Q' / Q)) / (2 * Real.sqrt (P * Q - N ^ 2)) = _
    field_simp [hP_pos.ne', hQ_pos.ne', hden_pos.ne']; ring
  have hNP2 : |N / (2 * P)| ≤ 392 / 2000 := by
    rw [abs_of_nonneg (div_nonneg hN_pos.le (by positivity))]
    linarith [show N / (2 * P) = (N / P) / 2 by ring]
  have hNQ2 : |N / (2 * Q)| ≤ 392 / 2000 := by
    rw [abs_of_nonneg (div_nonneg hN_pos.le (by positivity))]
    linarith [show N / (2 * Q) = (N / Q) / 2 by ring]
  have htP := mul_le_mul hNP2 (hP'_le.trans (mul_le_mul_of_nonneg_left
    (show A + B + D₁ ≤ D by linarith) (by norm_num))) (abs_nonneg P') (by norm_num)
  have htQ := mul_le_mul hNQ2 (hQ'_le.trans (mul_le_mul_of_nonneg_left
    (show A + C + E ≤ D by linarith) (by norm_num))) (abs_nonneg Q') (by norm_num)
  rw [← abs_neg (N / (2 * P)), ← abs_mul] at htP
  rw [← abs_neg (N / (2 * Q)), ← abs_mul] at htQ
  have htri := abs_add_three N' (-(N / (2 * P)) * P') (-(N / (2 * Q)) * Q')
  rw [← show N' - (N / (2 * P)) * P' - (N / (2 * Q)) * Q' =
    N' + -(N / (2 * P)) * P' + -(N / (2 * Q)) * Q' by ring] at htri
  have hnum_abs : |N' - (N / (2 * P)) * P' - (N / (2 * Q)) * Q'| ≤
      (5 / 10 + (392 / 1000) * (53 / 100)) * D := by linarith
  have hconst := mul_le_mul_of_nonneg_right (by norm_num :
    (5 / 10 + (392 / 1000) * (53 / 100) : ℝ) ≤ (11 / 10) * ((7191 / 10000) * (919 / 1000))) hD_nn
  rw [hnum_eq, abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
  nlinarith [mul_le_mul_of_nonneg_left hden_ge hD_nn]

/-! ### 3. Euclidean Schläfli Identity and Angle-Sum Estimate -/

/-- The `3 × 3` Gram determinant polynomial of a tetrahedron in its six squared-edge deficits. -/
noncomputable def tetGramDetPoly (A₀₁ A₀₂ A₀₃ A₁₂ A₁₃ A₂₃ : ℝ) : ℝ :=
  let a := 1 - A₀₁; let b := 1 - A₀₂; let c := 1 - A₀₃
  let u := (a + b - (1 - A₁₂)) / 2; let v := (a + c - (1 - A₁₃)) / 2
  let w := (b + c - (1 - A₂₃)) / 2
  a * b * c + 2 * u * v * w - a * w ^ 2 - b * v ^ 2 - c * u ^ 2

/-- Definitional unfolding of `tetGramDetPoly`. -/
theorem tetGramDetPoly_def (A₀₁ A₀₂ A₀₃ A₁₂ A₁₃ A₂₃ : ℝ) :
    tetGramDetPoly A₀₁ A₀₂ A₀₃ A₁₂ A₁₃ A₂₃ =
      let a := 1 - A₀₁; let b := 1 - A₀₂; let c := 1 - A₀₃
      let u := (a + b - (1 - A₁₂)) / 2; let v := (a + c - (1 - A₁₃)) / 2
      let w := (b + c - (1 - A₂₃)) / 2
      a * b * c + 2 * u * v * w - a * w ^ 2 - b * v ^ 2 - c * u ^ 2 := rfl

private lemma face_sum_N_eq (δ₀₁ δ₀₂ δ₀₃ δ₁₂ δ₁₃ δ₂₃ t : ℝ) :
    (edgeAnglePathN δ₀₁ δ₀₂ δ₀₃ δ₁₂ δ₁₃ δ₂₃ t + edgeAnglePathN δ₀₂ δ₀₁ δ₀₃ δ₁₂ δ₂₃ δ₁₃ t +
      edgeAnglePathN δ₁₂ δ₀₁ δ₁₃ δ₀₂ δ₂₃ δ₀₃ t = edgeAnglePathP δ₀₁ δ₀₂ δ₁₂ t) ∧
    (edgeAnglePathN δ₀₁ δ₀₂ δ₀₃ δ₁₂ δ₁₃ δ₂₃ t + edgeAnglePathN δ₀₃ δ₀₁ δ₀₂ δ₁₃ δ₂₃ δ₁₂ t +
      edgeAnglePathN δ₁₃ δ₀₁ δ₁₂ δ₀₃ δ₂₃ δ₀₂ t = edgeAnglePathP δ₀₁ δ₀₃ δ₁₃ t) ∧
    (edgeAnglePathN δ₀₂ δ₀₁ δ₀₃ δ₁₂ δ₂₃ δ₁₃ t + edgeAnglePathN δ₀₃ δ₀₁ δ₀₂ δ₁₃ δ₂₃ δ₁₂ t +
      edgeAnglePathN δ₂₃ δ₀₂ δ₁₂ δ₀₃ δ₁₃ δ₀₁ t = edgeAnglePathP δ₀₂ δ₀₃ δ₂₃ t) ∧
    (edgeAnglePathN δ₁₂ δ₀₁ δ₁₃ δ₀₂ δ₂₃ δ₀₃ t + edgeAnglePathN δ₁₃ δ₀₁ δ₁₂ δ₀₃ δ₂₃ δ₀₂ t +
      edgeAnglePathN δ₂₃ δ₀₂ δ₁₂ δ₀₃ δ₁₃ δ₀₁ t = edgeAnglePathP δ₁₂ δ₁₃ δ₂₃ t) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [edgeAnglePathN_def, edgeAnglePathP_def,
    edgeAngleN_def, faceHeronQuarter_def] <;> ring

private lemma face_sum_NDeriv_eq (δ₀₁ δ₀₂ δ₀₃ δ₁₂ δ₁₃ δ₂₃ t : ℝ) :
    (edgeAnglePathNDeriv δ₀₁ δ₀₂ δ₀₃ δ₁₂ δ₁₃ δ₂₃ t + edgeAnglePathNDeriv δ₀₂ δ₀₁ δ₀₃ δ₁₂ δ₂₃ δ₁₃ t +
      edgeAnglePathNDeriv δ₁₂ δ₀₁ δ₁₃ δ₀₂ δ₂₃ δ₀₃ t = edgeAnglePathPDeriv δ₀₁ δ₀₂ δ₁₂ t) ∧
    (edgeAnglePathNDeriv δ₀₁ δ₀₂ δ₀₃ δ₁₂ δ₁₃ δ₂₃ t + edgeAnglePathNDeriv δ₀₃ δ₀₁ δ₀₂ δ₁₃ δ₂₃ δ₁₂ t +
      edgeAnglePathNDeriv δ₁₃ δ₀₁ δ₁₂ δ₀₃ δ₂₃ δ₀₂ t = edgeAnglePathPDeriv δ₀₁ δ₀₃ δ₁₃ t) ∧
    (edgeAnglePathNDeriv δ₀₂ δ₀₁ δ₀₃ δ₁₂ δ₂₃ δ₁₃ t + edgeAnglePathNDeriv δ₀₃ δ₀₁ δ₀₂ δ₁₃ δ₂₃ δ₁₂ t +
      edgeAnglePathNDeriv δ₂₃ δ₀₂ δ₁₂ δ₀₃ δ₁₃ δ₀₁ t = edgeAnglePathPDeriv δ₀₂ δ₀₃ δ₂₃ t) ∧
    (edgeAnglePathNDeriv δ₁₂ δ₀₁ δ₁₃ δ₀₂ δ₂₃ δ₀₃ t + edgeAnglePathNDeriv δ₁₃ δ₀₁ δ₁₂ δ₀₃ δ₂₃ δ₀₂ t +
      edgeAnglePathNDeriv δ₂₃ δ₀₂ δ₁₂ δ₀₃ δ₁₃ δ₀₁ t = edgeAnglePathPDeriv δ₁₂ δ₁₃ δ₂₃ t) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [edgeAnglePathNDeriv_def, edgeAnglePathPDeriv_def] <;> ring

private lemma edge_detG_identities (A₀₁ A₀₂ A₀₃ A₁₂ A₁₃ A₂₃ : ℝ) :
    (faceHeronQuarter A₀₁ A₀₂ A₁₂ * faceHeronQuarter A₀₁ A₀₃ A₁₃ -
      edgeAngleN A₀₁ A₀₂ A₀₃ A₁₂ A₁₃ A₂₃ ^ 2 = (1 - A₀₁) * tetGramDetPoly A₀₁ A₀₂ A₀₃ A₁₂ A₁₃ A₂₃) ∧
    (faceHeronQuarter A₀₂ A₀₁ A₁₂ * faceHeronQuarter A₀₂ A₀₃ A₂₃ -
      edgeAngleN A₀₂ A₀₁ A₀₃ A₁₂ A₂₃ A₁₃ ^ 2 = (1 - A₀₂) * tetGramDetPoly A₀₁ A₀₂ A₀₃ A₁₂ A₁₃ A₂₃) ∧
    (faceHeronQuarter A₀₃ A₀₁ A₁₃ * faceHeronQuarter A₀₃ A₀₂ A₂₃ -
      edgeAngleN A₀₃ A₀₁ A₀₂ A₁₃ A₂₃ A₁₂ ^ 2 = (1 - A₀₃) * tetGramDetPoly A₀₁ A₀₂ A₀₃ A₁₂ A₁₃ A₂₃) ∧
    (faceHeronQuarter A₁₂ A₀₁ A₀₂ * faceHeronQuarter A₁₂ A₁₃ A₂₃ -
      edgeAngleN A₁₂ A₀₁ A₁₃ A₀₂ A₂₃ A₀₃ ^ 2 = (1 - A₁₂) * tetGramDetPoly A₀₁ A₀₂ A₀₃ A₁₂ A₁₃ A₂₃) ∧
    (faceHeronQuarter A₁₃ A₀₁ A₀₃ * faceHeronQuarter A₁₃ A₁₂ A₂₃ -
      edgeAngleN A₁₃ A₀₁ A₁₂ A₀₃ A₂₃ A₀₂ ^ 2 = (1 - A₁₃) * tetGramDetPoly A₀₁ A₀₂ A₀₃ A₁₂ A₁₃ A₂₃) ∧
    (faceHeronQuarter A₂₃ A₀₂ A₀₃ * faceHeronQuarter A₂₃ A₁₂ A₁₃ -
      edgeAngleN A₂₃ A₀₂ A₁₂ A₀₃ A₁₃ A₀₁ ^ 2 =
      (1 - A₂₃) * tetGramDetPoly A₀₁ A₀₂ A₀₃ A₁₂ A₁₃ A₂₃) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [faceHeronQuarter_def, edgeAngleN_def, tetGramDetPoly_def] <;> ring

private lemma schlaefli_alg {N01 N02 N03 N12 N13 N23 N01' N02' N03' N12' N13' N23'
    P0 P1 P2 P3 P0' P1' P2' P3' : ℝ} (hP0 : P0 ≠ 0) (hP1 : P1 ≠ 0) (hP2 : P2 ≠ 0)
    (hP3 : P3 ≠ 0) (hS3 : N01 + N02 + N12 = P3) (hS2 : N01 + N03 + N13 = P2)
    (hS1 : N02 + N03 + N23 = P1) (hS0 : N12 + N13 + N23 = P0) (hS3' : N01' + N02' + N12' = P3')
    (hS2' : N01' + N03' + N13' = P2') (hS1' : N02' + N03' + N23' = P1')
    (hS0' : N12' + N13' + N23' = P0') :
    (2 * N01' - N01 * (P3' / P3 + P2' / P2)) + (2 * N02' - N02 * (P3' / P3 + P1' / P1)) +
      (2 * N03' - N03 * (P2' / P2 + P1' / P1)) + (2 * N12' - N12 * (P3' / P3 + P0' / P0)) +
      (2 * N13' - N13 * (P2' / P2 + P0' / P0)) + (2 * N23' - N23 * (P1' / P1 + P0' / P0)) = 0 := by
  rw [show (2 * N01' - N01 * (P3' / P3 + P2' / P2)) + (2 * N02' - N02 * (P3' / P3 + P1' / P1)) +
      (2 * N03' - N03 * (P2' / P2 + P1' / P1)) + (2 * N12' - N12 * (P3' / P3 + P0' / P0)) +
      (2 * N13' - N13 * (P2' / P2 + P0' / P0)) + (2 * N23' - N23 * (P1' / P1 + P0' / P0)) =
      2 * (N01' + N02' + N03' + N12' + N13' + N23') -
        ((N01 + N02 + N12) * (P3' / P3) + (N01 + N03 + N13) * (P2' / P2) +
          (N02 + N03 + N23) * (P1' / P1) + (N12 + N13 + N23) * (P0' / P0)) by ring,
    hS3, hS2, hS1, hS0, mul_div_cancel₀ _ hP3, mul_div_cancel₀ _ hP2,
    mul_div_cancel₀ _ hP1, mul_div_cancel₀ _ hP0, ← hS3', ← hS2', ← hS1', ← hS0']
  ring

/-- **Euclidean Schläfli identity** along the deficit-interpolation path:
`∑_e √(1 - t * δ_e) * β_e'(t) = 0` for all `t ∈ [0, 1]`. -/
theorem schlaefli_identity {δ₀₁ δ₀₂ δ₀₃ δ₁₂ δ₁₃ δ₂₃ t : ℝ}
    (h01 : 0 ≤ δ₀₁) (h02 : 0 ≤ δ₀₂) (h03 : 0 ≤ δ₀₃)
    (h12 : 0 ≤ δ₁₂) (h13 : 0 ≤ δ₁₃) (h23 : 0 ≤ δ₂₃)
    (hsum : δ₀₁ + δ₀₂ + δ₀₃ + δ₁₂ + δ₁₃ + δ₂₃ ≤ 6 / 100) (ht : t ∈ Icc (0 : ℝ) 1) :
    Real.sqrt (1 - t * δ₀₁) * edgeAnglePathDeriv δ₀₁ δ₀₂ δ₀₃ δ₁₂ δ₁₃ δ₂₃ t +
      Real.sqrt (1 - t * δ₀₂) * edgeAnglePathDeriv δ₀₂ δ₀₁ δ₀₃ δ₁₂ δ₂₃ δ₁₃ t +
      Real.sqrt (1 - t * δ₀₃) * edgeAnglePathDeriv δ₀₃ δ₀₁ δ₀₂ δ₁₃ δ₂₃ δ₁₂ t +
      Real.sqrt (1 - t * δ₁₂) * edgeAnglePathDeriv δ₁₂ δ₀₁ δ₁₃ δ₀₂ δ₂₃ δ₀₃ t +
      Real.sqrt (1 - t * δ₁₃) * edgeAnglePathDeriv δ₁₃ δ₀₁ δ₁₂ δ₀₃ δ₂₃ δ₀₂ t +
      Real.sqrt (1 - t * δ₂₃) * edgeAnglePathDeriv δ₂₃ δ₀₂ δ₁₂ δ₀₃ δ₁₃ δ₀₁ t = 0 := by
  set detG := tetGramDetPoly (t * δ₀₁) (t * δ₀₂) (t * δ₀₃) (t * δ₁₂) (t * δ₁₃) (t * δ₂₃)
  have h1_lt : ∀ {δ : ℝ}, 0 ≤ δ → δ ≤ 6 / 100 → 0 < 1 - t * δ := fun hδ0 hδ ↦ by
    have := (mul_le_of_le_one_left hδ0 ht.2).trans hδ; linarith
  have hdets := edge_detG_identities (t * δ₀₁) (t * δ₀₂) (t * δ₀₃) (t * δ₁₂) (t * δ₁₃) (t * δ₂₃)
  have hrad01 : 0 < edgeAnglePathP δ₀₁ δ₀₂ δ₁₂ t * edgeAnglePathP δ₀₁ δ₀₃ δ₁₃ t -
      edgeAnglePathN δ₀₁ δ₀₂ δ₀₃ δ₁₂ δ₁₃ δ₂₃ t ^ 2 :=
    lt_trans (by positivity) (path_radicand_lower h01 h02 h03 h12 h13 h23 hsum ht)
  have hdetG_pos : 0 < detG := by
    rw [show edgeAnglePathP δ₀₁ δ₀₂ δ₁₂ t * edgeAnglePathP δ₀₁ δ₀₃ δ₁₃ t -
        edgeAnglePathN δ₀₁ δ₀₂ δ₀₃ δ₁₂ δ₁₃ δ₂₃ t ^ 2 = (1 - t * δ₀₁) * detG by
      simpa only [edgeAnglePathP_def, edgeAnglePathN_def] using hdets.1] at hrad01
    exact pos_of_mul_pos_right hrad01 (h1_lt h01 (by linarith)).le
  have hsq_detG := Real.sqrt_pos.mpr hdetG_pos
  have hterm (A B C D₁ E F₁ : ℝ) (hA : 0 < 1 - t * A)
      (hdet : edgeAnglePathP A B D₁ t * edgeAnglePathP A C E t -
        edgeAnglePathN A B C D₁ E F₁ t ^ 2 = (1 - t * A) * detG) :
      Real.sqrt (1 - t * A) * edgeAnglePathDeriv A B C D₁ E F₁ t =
        (2 * edgeAnglePathNDeriv A B C D₁ E F₁ t - edgeAnglePathN A B C D₁ E F₁ t *
          (edgeAnglePathPDeriv A B D₁ t / edgeAnglePathP A B D₁ t +
            edgeAnglePathPDeriv A C E t / edgeAnglePathP A C E t)) / (2 * Real.sqrt detG) := by
    rw [edgeAnglePathDeriv_def, hdet, Real.sqrt_mul hA.le]
    field_simp [(Real.sqrt_pos.mpr hA).ne', hsq_detG.ne']
  rw [hterm δ₀₁ δ₀₂ δ₀₃ δ₁₂ δ₁₃ δ₂₃ (h1_lt h01 (by linarith)) hdets.1,
    hterm δ₀₂ δ₀₁ δ₀₃ δ₁₂ δ₂₃ δ₁₃ (h1_lt h02 (by linarith)) hdets.2.1,
    hterm δ₀₃ δ₀₁ δ₀₂ δ₁₃ δ₂₃ δ₁₂ (h1_lt h03 (by linarith)) hdets.2.2.1,
    hterm δ₁₂ δ₀₁ δ₁₃ δ₀₂ δ₂₃ δ₀₃ (h1_lt h12 (by linarith)) hdets.2.2.2.1,
    hterm δ₁₃ δ₀₁ δ₁₂ δ₀₃ δ₂₃ δ₀₂ (h1_lt h13 (by linarith)) hdets.2.2.2.2.1,
    hterm δ₂₃ δ₀₂ δ₁₂ δ₀₃ δ₁₃ δ₀₁ (h1_lt h23 (by linarith)) hdets.2.2.2.2.2]
  have hcpos : (0 : ℝ) < 7191 / 10000 := by norm_num
  have hP0_pos := hcpos.trans_le (edgeAnglePathP_ge h12 h13 h23 (by linarith) ht)
  have hP1_pos := hcpos.trans_le (edgeAnglePathP_ge h02 h03 h23 (by linarith) ht)
  have hP2_pos := hcpos.trans_le (edgeAnglePathP_ge h01 h03 h13 (by linarith) ht)
  have hP3_pos := hcpos.trans_le (edgeAnglePathP_ge h01 h02 h12 (by linarith) ht)
  rw [edgeAnglePathP_symm₁₂ δ₀₂ δ₀₁ δ₁₂ t, edgeAnglePathPDeriv_symm₁₂ δ₀₂ δ₀₁ δ₁₂ t,
    edgeAnglePathP_symm₁₂ δ₀₃ δ₀₁ δ₁₃ t, edgeAnglePathPDeriv_symm₁₂ δ₀₃ δ₀₁ δ₁₃ t,
    edgeAnglePathP_symm₁₂ δ₀₃ δ₀₂ δ₂₃ t, edgeAnglePathPDeriv_symm₁₂ δ₀₃ δ₀₂ δ₂₃ t,
    edgeAnglePathP_rot δ₁₂ δ₀₁ δ₀₂ t, edgeAnglePathPDeriv_rot δ₁₂ δ₀₁ δ₀₂ t,
    edgeAnglePathP_rot δ₁₃ δ₀₁ δ₀₃ t, edgeAnglePathPDeriv_rot δ₁₃ δ₀₁ δ₀₃ t,
    edgeAnglePathP_symm₁₂ δ₁₃ δ₁₂ δ₂₃ t, edgeAnglePathPDeriv_symm₁₂ δ₁₃ δ₁₂ δ₂₃ t,
    edgeAnglePathP_rot δ₂₃ δ₀₂ δ₀₃ t, edgeAnglePathPDeriv_rot δ₂₃ δ₀₂ δ₀₃ t,
    edgeAnglePathP_rot δ₂₃ δ₁₂ δ₁₃ t, edgeAnglePathPDeriv_rot δ₂₃ δ₁₂ δ₁₃ t,
    ← add_div, ← add_div, ← add_div, ← add_div, ← add_div]
  obtain ⟨hS3, hS2, hS1, hS0⟩ := face_sum_N_eq δ₀₁ δ₀₂ δ₀₃ δ₁₂ δ₁₃ δ₂₃ t
  obtain ⟨hS3', hS2', hS1', hS0'⟩ := face_sum_NDeriv_eq δ₀₁ δ₀₂ δ₀₃ δ₁₂ δ₁₃ δ₂₃ t
  exact div_eq_zero_iff.mpr (Or.inl (schlaefli_alg hP0_pos.ne' hP1_pos.ne' hP2_pos.ne' hP3_pos.ne'
    hS3 hS2 hS1 hS0 hS3' hS2' hS1' hS0'))

private lemma one_sub_sqrt_one_sub_le {δ t : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 6 / 100)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    0 ≤ 1 - Real.sqrt (1 - t * δ) ∧ 1 - Real.sqrt (1 - t * δ) ≤ (25 / 49) * t * δ := by
  have htδ0 := mul_nonneg ht.1 hδ0
  have htδ : t * δ ≤ 6 / 100 := (mul_le_of_le_one_left hδ0 ht.2).trans hδ
  have hsq_ge : (24 / 25 : ℝ) ≤ Real.sqrt (1 - t * δ) := Real.le_sqrt_of_sq_le (by linarith)
  have hsq : Real.sqrt (1 - t * δ) ^ 2 = 1 - t * δ := Real.sq_sqrt (by linarith)
  have hprod : (1 - Real.sqrt (1 - t * δ)) * (1 + Real.sqrt (1 - t * δ)) = t * δ := by linarith
  have hnn : 0 ≤ 1 - Real.sqrt (1 - t * δ) := by
    have : Real.sqrt (1 - t * δ) ≤ 1 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩; linarith
  have hle := mul_le_mul_of_nonneg_right (by linarith : (49 / 25 : ℝ) ≤ 1 + Real.sqrt (1 - t * δ))
    hnn
  exact ⟨hnn, by linarith⟩

private lemma edgeAnglePath_endpoint_le {A B C D₁ E F₁ : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hD₁ : 0 ≤ D₁) (hE : 0 ≤ E) (hF₁ : 0 ≤ F₁)
    (hsum : A + B + C + D₁ + E + F₁ ≤ 6 / 100) :
    edgeAnglePath A B C D₁ E F₁ 1 ≤ betaZero + (11 / 10) * (A + B + C + D₁ + E + F₁) := by
  let D := A + B + C + D₁ + E + F₁
  let g : ℝ → ℝ := fun t ↦ (11 / 10) * D * t - edgeAnglePath A B C D₁ E F₁ t
  have hd : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt g ((11 / 10) * D - edgeAnglePathDeriv A B C D₁ E F₁ t) t := fun t ht ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ (11 / 10) * D * s) ((11 / 10) * D) t := by
      simpa using (hasDerivAt_id' t).const_mul ((11 / 10) * D)
    exact hlin.fun_sub (hasDerivAt_edgeAnglePath hA hB hC hD₁ hE hF₁ hsum ht)
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hd t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht ↦ by linarith [(abs_le.mp (abs_edgeAnglePathDeriv_le hA hB hC hD₁ hE hF₁ hsum
      (interior_subset ht))).2]) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  dsimp only [g] at hmono; rw [mul_zero, zero_sub, mul_one, edgeAnglePath_zero] at hmono; linarith

private lemma sum_edgeAnglePath_ge {δ₀₁ δ₀₂ δ₀₃ δ₁₂ δ₁₃ δ₂₃ : ℝ}
    (h01 : 0 ≤ δ₀₁) (h02 : 0 ≤ δ₀₂) (h03 : 0 ≤ δ₀₃)
    (h12 : 0 ≤ δ₁₂) (h13 : 0 ≤ δ₁₃) (h23 : 0 ≤ δ₂₃)
    (hsum : δ₀₁ + δ₀₂ + δ₀₃ + δ₁₂ + δ₁₃ + δ₂₃ ≤ 6 / 100) :
    let D := δ₀₁ + δ₀₂ + δ₀₃ + δ₁₂ + δ₁₃ + δ₂₃
    6 * betaZero - (3 / 10) * D ^ 2 ≤
      edgeAnglePath δ₀₁ δ₀₂ δ₀₃ δ₁₂ δ₁₃ δ₂₃ 1 + edgeAnglePath δ₀₂ δ₀₁ δ₀₃ δ₁₂ δ₂₃ δ₁₃ 1 +
        edgeAnglePath δ₀₃ δ₀₁ δ₀₂ δ₁₃ δ₂₃ δ₁₂ 1 + edgeAnglePath δ₁₂ δ₀₁ δ₁₃ δ₀₂ δ₂₃ δ₀₃ 1 +
        edgeAnglePath δ₁₃ δ₀₁ δ₁₂ δ₀₃ δ₂₃ δ₀₂ 1 + edgeAnglePath δ₂₃ δ₀₂ δ₁₂ δ₀₃ δ₁₃ δ₀₁ 1 := by
  intro D; let K : ℝ := (25 / 49) * (11 / 10) * D ^ 2
  let S : ℝ → ℝ := fun t ↦ edgeAnglePath δ₀₁ δ₀₂ δ₀₃ δ₁₂ δ₁₃ δ₂₃ t +
    edgeAnglePath δ₀₂ δ₀₁ δ₀₃ δ₁₂ δ₂₃ δ₁₃ t + edgeAnglePath δ₀₃ δ₀₁ δ₀₂ δ₁₃ δ₂₃ δ₁₂ t +
    edgeAnglePath δ₁₂ δ₀₁ δ₁₃ δ₀₂ δ₂₃ δ₀₃ t + edgeAnglePath δ₁₃ δ₀₁ δ₁₂ δ₀₃ δ₂₃ δ₀₂ t +
    edgeAnglePath δ₂₃ δ₀₂ δ₁₂ δ₀₃ δ₁₃ δ₀₁ t
  let S' : ℝ → ℝ := fun t ↦ edgeAnglePathDeriv δ₀₁ δ₀₂ δ₀₃ δ₁₂ δ₁₃ δ₂₃ t +
    edgeAnglePathDeriv δ₀₂ δ₀₁ δ₀₃ δ₁₂ δ₂₃ δ₁₃ t +
    edgeAnglePathDeriv δ₀₃ δ₀₁ δ₀₂ δ₁₃ δ₂₃ δ₁₂ t +
    edgeAnglePathDeriv δ₁₂ δ₀₁ δ₁₃ δ₀₂ δ₂₃ δ₀₃ t +
    edgeAnglePathDeriv δ₁₃ δ₀₁ δ₁₂ δ₀₃ δ₂₃ δ₀₂ t +
    edgeAnglePathDeriv δ₂₃ δ₀₂ δ₁₂ δ₀₃ δ₁₃ δ₀₁ t
  let F : ℝ → ℝ := fun t ↦ S t + (K / 2) * t ^ 2
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt F (S' t + K * t) t := fun t ht ↦ by
    have hS : HasDerivAt S (S' t) t :=
      (((((hasDerivAt_edgeAnglePath h01 h02 h03 h12 h13 h23 hsum ht).fun_add
        (hasDerivAt_edgeAnglePath h02 h01 h03 h12 h23 h13 (by linarith) ht)).fun_add
        (hasDerivAt_edgeAnglePath h03 h01 h02 h13 h23 h12 (by linarith) ht)).fun_add
        (hasDerivAt_edgeAnglePath h12 h01 h13 h02 h23 h03 (by linarith) ht)).fun_add
        (hasDerivAt_edgeAnglePath h13 h01 h12 h03 h23 h02 (by linarith) ht)).fun_add
        (hasDerivAt_edgeAnglePath h23 h02 h12 h03 h13 h01 (by linarith) ht)
    exact hS.fun_add (by convert (hasDerivAt_pow 2 t).const_mul (K / 2) using 1; ring)
  have hnonneg : ∀ t ∈ interior (Icc (0 : ℝ) 1), 0 ≤ S' t + K * t := fun t ht ↦ by
    have ht_icc := interior_subset ht
    have ht_nn := ht_icc.1; have hD_nn : 0 ≤ D := by linarith
    have hsch := schlaefli_identity h01 h02 h03 h12 h13 h23 hsum ht_icc
    let term (A B C D₁ E F₁ : ℝ) := (1 - Real.sqrt (1 - t * A)) * edgeAnglePathDeriv A B C D₁ E F₁ t
    have hb : ∀ {A B C D₁ E F₁ : ℝ}, 0 ≤ A → 0 ≤ B → 0 ≤ C → 0 ≤ D₁ → 0 ≤ E → 0 ≤ F₁ →
        A + B + C + D₁ + E + F₁ = D → |term A B C D₁ E F₁| ≤ (25 / 49) * (11 / 10) * t * D * A := by
      intro A B C D₁ E F₁ hA hB hC hD₁ hE hF₁ hsum'
      have hβ' : |edgeAnglePathDeriv A B C D₁ E F₁ t| ≤ (11 / 10) * D := by
        rw [← hsum']
        exact abs_edgeAnglePathDeriv_le hA hB hC hD₁ hE hF₁ (hsum'.symm ▸ hsum) ht_icc
      obtain ⟨hnn, hle⟩ := one_sub_sqrt_one_sub_le hA (by linarith) ht_icc
      dsimp only [term]; rw [abs_mul, abs_of_nonneg hnn]
      have hmul := mul_le_mul hle hβ' (abs_nonneg _) (by positivity)
      linarith [show ((25 / 49 : ℝ) * t * A) * ((11 / 10) * D) =
        (25 / 49) * (11 / 10) * t * D * A by ring]
    have he01 := hb h01 h02 h03 h12 h13 h23 rfl
    have he02 := hb h02 h01 h03 h12 h23 h13 (by dsimp [D]; ring)
    have he03 := hb h03 h01 h02 h13 h23 h12 (by dsimp [D]; ring)
    have he12 := hb h12 h01 h13 h02 h23 h03 (by dsimp [D]; ring)
    have he13 := hb h13 h01 h12 h03 h23 h02 (by dsimp [D]; ring)
    have he23 := hb h23 h02 h12 h03 h13 h01 (by dsimp [D]; ring)
    have hS'_eq : S' t = term δ₀₁ δ₀₂ δ₀₃ δ₁₂ δ₁₃ δ₂₃ + term δ₀₂ δ₀₁ δ₀₃ δ₁₂ δ₂₃ δ₁₃ +
        term δ₀₃ δ₀₁ δ₀₂ δ₁₃ δ₂₃ δ₁₂ + term δ₁₂ δ₀₁ δ₁₃ δ₀₂ δ₂₃ δ₀₃ +
        term δ₁₃ δ₀₁ δ₁₂ δ₀₃ δ₂₃ δ₀₂ + term δ₂₃ δ₀₂ δ₁₂ δ₀₃ δ₁₃ δ₀₁ := by
      dsimp only [S', term]; linarith
    have hsum_abs : |S' t| ≤ K * t := by
      have htri := abs_add_six (term δ₀₁ δ₀₂ δ₀₃ δ₁₂ δ₁₃ δ₂₃) (term δ₀₂ δ₀₁ δ₀₃ δ₁₂ δ₂₃ δ₁₃)
        (term δ₀₃ δ₀₁ δ₀₂ δ₁₃ δ₂₃ δ₁₂) (term δ₁₂ δ₀₁ δ₁₃ δ₀₂ δ₂₃ δ₀₃)
        (term δ₁₃ δ₀₁ δ₁₂ δ₀₃ δ₂₃ δ₀₂) (term δ₂₃ δ₀₂ δ₁₂ δ₀₃ δ₁₃ δ₀₁)
      rw [hS'_eq]; dsimp only [K, D] at he01 he02 he03 he12 he13 he23 ⊢; linarith
    linarith [(abs_le.mp hsum_abs).1]
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hd t (interior_subset ht)).hasDerivWithinAt) hnonneg
    ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  rw [show F 0 = 6 * betaZero by dsimp only [F, S]; simp only [edgeAnglePath_zero]; ring] at hmono
  dsimp only [F, S] at hmono
  have hK2 : K / 2 ≤ (3 / 10) * D ^ 2 := by dsimp only [K]; nlinarith [sq_nonneg D]
  linarith

/-! ### 4. Main Exported Theorems (`\eqref{eq:angles}` and `\eqref{eq:edgefinal}`) -/

/-- Expansion of `totalDeficit x` as the sum of the six pairwise edge deficits. -/
lemma totalDeficit_eq_sum_six (x : Fin 4 → E3) :
    totalDeficit x = edgeDeficit x 0 1 + edgeDeficit x 0 2 + edgeDeficit x 0 3 +
      edgeDeficit x 1 2 + edgeDeficit x 1 3 + edgeDeficit x 2 3 := by
  simp only [totalDeficit_def, edgeDeficit_def, Fin.sum_univ_four, Fin.isValue,
    show ¬((0 : Fin 4) < 0) ∧ (0 : Fin 4) < 1 ∧ (0 : Fin 4) < 2 ∧ (0 : Fin 4) < 3 ∧
      ¬((1 : Fin 4) < 0) ∧ ¬((1 : Fin 4) < 1) ∧ (1 : Fin 4) < 2 ∧ (1 : Fin 4) < 3 ∧
      ¬((2 : Fin 4) < 0) ∧ ¬((2 : Fin 4) < 1) ∧ ¬((2 : Fin 4) < 2) ∧ (2 : Fin 4) < 3 ∧
      ¬((3 : Fin 4) < 0) ∧ ¬((3 : Fin 4) < 1) ∧ ¬((3 : Fin 4) < 2) ∧ ¬((3 : Fin 4) < 3) by
      decide, ite_true, ite_false]
  ring

private lemma edgeDeficit_eq_one_sub_dist_sq (x : Fin 4 → E3) (i j : Fin 4) :
    edgeDeficit x i j = 1 - dist (x i) (x j) ^ 2 := by rw [edgeDeficit_def, dist_eq_norm]

private lemma sum_six_eq_totalDeficit (x : Fin 4 → E3) {k l : Fin 4} (hkl : k ≠ l) :
    ∃ i j : Fin 4, i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧
      edgeDeficit x i j + edgeDeficit x i k + edgeDeficit x i l +
        edgeDeficit x j k + edgeDeficit x j l + edgeDeficit x k l = totalDeficit x := by
  rw [totalDeficit_eq_sum_six]
  have h10 := edgeDeficit_comm x 1 0; have h20 := edgeDeficit_comm x 2 0
  have h30 := edgeDeficit_comm x 3 0; have h21 := edgeDeficit_comm x 2 1
  have h31 := edgeDeficit_comm x 3 1; have h32 := edgeDeficit_comm x 3 2
  rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
    rcases (by fin_cases l <;> simp : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) with rfl | rfl | rfl | rfl
  all_goals first | exact absurd rfl hkl |
    exact ⟨2, 3, by decide, by decide, by decide, by decide, by decide, by linarith⟩ |
    exact ⟨1, 3, by decide, by decide, by decide, by decide, by decide, by linarith⟩ |
    exact ⟨1, 2, by decide, by decide, by decide, by decide, by decide, by linarith⟩ |
    exact ⟨0, 3, by decide, by decide, by decide, by decide, by decide, by linarith⟩ |
    exact ⟨0, 2, by decide, by decide, by decide, by decide, by decide, by linarith⟩ |
    exact ⟨0, 1, by decide, by decide, by decide, by decide, by decide, by linarith⟩

/-- Upper bound `extDihedralAngle T k l ≤ betaZero + (11 / 10) * totalDeficit T.points`
(`\eqref{eq:angles}`, part 1). -/
theorem extDihedralAngle_le (T : Affine.Simplex ℝ E3 3)
    (hdiam : ∀ i j, ‖T.points i - T.points j‖ ≤ 1)
    (hD : totalDeficit T.points ≤ 6 / 100) {k l : Fin 4} (hkl : k ≠ l) :
    extDihedralAngle T k l ≤ betaZero + (11 / 10) * totalDeficit T.points := by
  obtain ⟨i, j, hij, hik, hil, hjk, hjl, htot⟩ := sum_six_eq_totalDeficit T.points hkl
  have hn : ∀ a b, 0 ≤ edgeDeficit T.points a b := fun a b ↦
    edgeDeficit_nonneg_of_norm_le_one (hdiam a b)
  have hle := edgeAnglePath_endpoint_le (hn i j) (hn i k) (hn i l) (hn j k) (hn j l) (hn k l)
    (by linarith)
  rw [htot] at hle; simp only [edgeDeficit_eq_one_sub_dist_sq] at hle
  rwa [edgeAnglePath_one_eq_extDihedralAngle T hij hik hil hjk hjl hkl] at hle

/-- Strict lower bound `π / 2 < extDihedralAngle T k l` (`\eqref{eq:angles}`, part 3). -/
theorem pi_div_two_lt_extDihedralAngle (T : Affine.Simplex ℝ E3 3)
    (hdiam : ∀ i j, ‖T.points i - T.points j‖ ≤ 1)
    (hD : totalDeficit T.points ≤ 6 / 100) {k l : Fin 4} (hkl : k ≠ l) :
    Real.pi / 2 < extDihedralAngle T k l := by
  obtain ⟨i, j, hij, hik, hil, hjk, hjl, htot⟩ := sum_six_eq_totalDeficit T.points hkl
  have hn : ∀ a b, 0 ≤ edgeDeficit T.points a b :=
    fun a b ↦ edgeDeficit_nonneg_of_norm_le_one (hdiam a b)
  have hN_pos := edgeAngleN_pos_of_simplex (hn i j) (hn i k) (hn i l) (hn j k) (hn j l) (hn k l)
    (by linarith)
  have hPQ_pos := faceHeronQuarter_pos_of_distinct T hij hik hil hjk hjl hkl
  have hQP_pos := faceHeronQuarter_pos_of_distinct T hij hil hik hjl hjk hkl.symm
  have hcos := cos_extDihedralAngle_eq_neg_div_sqrt T hij hik hil hjk hjl hkl
  dsimp only at hcos; simp only [← edgeDeficit_eq_one_sub_dist_sq] at hcos hPQ_pos hQP_pos
  have hcos_neg : Real.cos (extDihedralAngle T k l) < 0 := by
    rw [hcos, neg_div]
    exact neg_lt_zero.mpr (div_pos hN_pos (Real.sqrt_pos.mpr (mul_pos hPQ_pos hQP_pos)))
  by_contra hle; push Not at hle
  linarith [Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [extDihedralAngle_nonneg T k l, Real.pi_pos], hle⟩]

private lemma edgeAnglePath_one_eq (T : Affine.Simplex ℝ E3 3)
    {i j k l : Fin 4} (h : i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l) :
    edgeAnglePath (edgeDeficit T.points i j) (edgeDeficit T.points i k)
      (edgeDeficit T.points i l) (edgeDeficit T.points j k)
      (edgeDeficit T.points j l) (edgeDeficit T.points k l) 1 = extDihedralAngle T k l := by
  simp only [edgeDeficit_eq_one_sub_dist_sq]
  exact edgeAnglePath_one_eq_extDihedralAngle T h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
    h.2.2.2.2.2

/-- Lower bound `6 * betaZero - (3 / 10) * totalDeficit T.points ^ 2 ≤ ∑_e extDihedralAngle`
on the sum of the six exterior dihedral angles (`\eqref{eq:angles}`, part 2). -/
theorem sum_extDihedralAngle_ge (T : Affine.Simplex ℝ E3 3)
    (hdiam : ∀ i j, ‖T.points i - T.points j‖ ≤ 1)
    (hD : totalDeficit T.points ≤ 6 / 100) :
    6 * betaZero - (3 / 10) * totalDeficit T.points ^ 2 ≤
      extDihedralAngle T 2 3 + extDihedralAngle T 1 3 + extDihedralAngle T 1 2 +
        extDihedralAngle T 0 3 + extDihedralAngle T 0 2 + extDihedralAngle T 0 1 := by
  have hn : ∀ a b, 0 ≤ edgeDeficit T.points a b := fun a b ↦
    edgeDeficit_nonneg_of_norm_le_one (hdiam a b)
  have hge := sum_edgeAnglePath_ge (hn 0 1) (hn 0 2) (hn 0 3) (hn 1 2) (hn 1 3) (hn 2 3)
    (by rw [← totalDeficit_eq_sum_six]; exact hD)
  dsimp only at hge; rw [← totalDeficit_eq_sum_six T.points] at hge
  have he01 := edgeAnglePath_one_eq T (i := 0) (j := 1) (k := 2) (l := 3) (by decide)
  have he02 := edgeAnglePath_one_eq T (i := 0) (j := 2) (k := 1) (l := 3) (by decide)
  rw [edgeDeficit_comm T.points 2 1] at he02
  have he03 := edgeAnglePath_one_eq T (i := 0) (j := 3) (k := 1) (l := 2) (by decide)
  rw [edgeDeficit_comm T.points 3 1, edgeDeficit_comm T.points 3 2] at he03
  have he12 := edgeAnglePath_one_eq T (i := 1) (j := 2) (k := 0) (l := 3) (by decide)
  rw [edgeDeficit_comm T.points 1 0, edgeDeficit_comm T.points 2 0] at he12
  have he13 := edgeAnglePath_one_eq T (i := 1) (j := 3) (k := 0) (l := 2) (by decide)
  rw [edgeDeficit_comm T.points 1 0, edgeDeficit_comm T.points 3 0,
    edgeDeficit_comm T.points 3 2] at he13
  have he23 := edgeAnglePath_one_eq T (i := 2) (j := 3) (k := 0) (l := 1) (by decide)
  rw [edgeDeficit_comm T.points 2 0, edgeDeficit_comm T.points 2 1,
    edgeDeficit_comm T.points 3 0, edgeDeficit_comm T.points 3 1] at he23
  linarith

private lemma spindleJ_dist_bounds {T : Affine.Simplex ℝ E3 3}
    (hdiam : ∀ a b, ‖T.points a - T.points b‖ ≤ 1) (i j : Fin 4) :
    0 ≤ JZero - spindleJ (dist (T.points i) (T.points j)) ∧
      JZero - spindleJ (dist (T.points i) (T.points j)) ≤ jZero * edgeDeficit T.points i j := by
  have hδ1 : edgeDeficit T.points i j ≤ 1 := by
    rw [edgeDeficit_def]; linarith [sq_nonneg ‖T.points i - T.points j‖]
  have hsqrt : Real.sqrt (1 - edgeDeficit T.points i j) = dist (T.points i) (T.points j) := by
    rw [edgeDeficit_def, show 1 - (1 - ‖T.points i - T.points j‖ ^ 2) =
      ‖T.points i - T.points j‖ ^ 2 by ring, Real.sqrt_sq (norm_nonneg _), dist_eq_norm]
  have hsub := spindleJ_one_sub_le (edgeDeficit_nonneg_of_norm_le_one (hdiam i j)) hδ1
  rwa [hsqrt, spindleJ_one, ← JZero_def, ← jZero_def] at hsub

/-- Total edge-spindle volume lower bound (`\eqref{eq:edgefinal}`):
`3 β_0 J_0 - (β_0 j_0 / 2) D - 0.016 D^2 ≤ (1 / 2) ∑_e β_e J(ℓ_e)`. -/
theorem edge_spindles_volume_ge (T : Affine.Simplex ℝ E3 3)
    (hdiam : ∀ i j, ‖T.points i - T.points j‖ ≤ 1)
    (hD : totalDeficit T.points ≤ 6 / 100) :
    3 * betaZero * JZero - (betaZero * jZero / 2) * totalDeficit T.points -
        (16 / 1000) * totalDeficit T.points ^ 2 ≤
      (1 / 2) * (extDihedralAngle T 2 3 * spindleJ (dist (T.points 0) (T.points 1)) +
        extDihedralAngle T 1 3 * spindleJ (dist (T.points 0) (T.points 2)) +
        extDihedralAngle T 1 2 * spindleJ (dist (T.points 0) (T.points 3)) +
        extDihedralAngle T 0 3 * spindleJ (dist (T.points 1) (T.points 2)) +
        extDihedralAngle T 0 2 * spindleJ (dist (T.points 1) (T.points 3)) +
        extDihedralAngle T 0 1 * spindleJ (dist (T.points 2) (T.points 3))) := by
  set D := totalDeficit T.points
  set Sβ := extDihedralAngle T 2 3 + extDihedralAngle T 1 3 + extDihedralAngle T 1 2 +
    extDihedralAngle T 0 3 + extDihedralAngle T 0 2 + extDihedralAngle T 0 1
  set SJ := extDihedralAngle T 2 3 * spindleJ (dist (T.points 0) (T.points 1)) +
    extDihedralAngle T 1 3 * spindleJ (dist (T.points 0) (T.points 2)) +
    extDihedralAngle T 1 2 * spindleJ (dist (T.points 0) (T.points 3)) +
    extDihedralAngle T 0 3 * spindleJ (dist (T.points 1) (T.points 2)) +
    extDihedralAngle T 0 2 * spindleJ (dist (T.points 1) (T.points 3)) +
    extDihedralAngle T 0 1 * spindleJ (dist (T.points 2) (T.points 3))
  have hsum_J := mul_le_mul_of_nonneg_right (sum_extDihedralAngle_ge T hdiam hD)
    (lt_trans (by norm_num) JZero_gt).le
  have hterm : ∀ {k l i j : Fin 4}, k ≠ l →
      extDihedralAngle T k l * (JZero - spindleJ (dist (T.points i) (T.points j))) ≤
        (betaZero + (11 / 10) * D) * jZero * edgeDeficit T.points i j := by
    intro k l i j hkl
    have hD_nn := totalDeficit_nonneg hdiam
    obtain ⟨hJ_nn, hJ_le⟩ := spindleJ_dist_bounds hdiam i j
    linarith [mul_le_mul (extDihedralAngle_le T hdiam hD hkl) hJ_le hJ_nn
      (by linarith [betaZero_gt_pi_div_two, Real.pi_pos])]
  have hsum_rhs : (betaZero + (11 / 10) * D) * jZero * (edgeDeficit T.points 0 1 +
      edgeDeficit T.points 0 2 + edgeDeficit T.points 0 3 + edgeDeficit T.points 1 2 +
      edgeDeficit T.points 1 3 + edgeDeficit T.points 2 3) =
      (betaZero + (11 / 10) * D) * jZero * D := by rw [← totalDeficit_eq_sum_six]
  have hs : Sβ * JZero - SJ ≤ (betaZero + (11 / 10) * D) * jZero * D := by
    have hid : Sβ * JZero - SJ =
        extDihedralAngle T 2 3 * (JZero - spindleJ (dist (T.points 0) (T.points 1))) +
        extDihedralAngle T 1 3 * (JZero - spindleJ (dist (T.points 0) (T.points 2))) +
        extDihedralAngle T 1 2 * (JZero - spindleJ (dist (T.points 0) (T.points 3))) +
        extDihedralAngle T 0 3 * (JZero - spindleJ (dist (T.points 1) (T.points 2))) +
        extDihedralAngle T 0 2 * (JZero - spindleJ (dist (T.points 1) (T.points 3))) +
        extDihedralAngle T 0 1 * (JZero - spindleJ (dist (T.points 2) (T.points 3))) := by
      dsimp only [Sβ, SJ]; ring
    linarith [hterm (i := 0) (j := 1) (by decide : (2 : Fin 4) ≠ 3),
      hterm (i := 0) (j := 2) (by decide : (1 : Fin 4) ≠ 3),
      hterm (i := 0) (j := 3) (by decide : (1 : Fin 4) ≠ 2),
      hterm (i := 1) (j := 2) (by decide : (0 : Fin 4) ≠ 3),
      hterm (i := 1) (j := 3) (by decide : (0 : Fin 4) ≠ 2),
      hterm (i := 2) (j := 3) (by decide : (0 : Fin 4) ≠ 1)]
  have hquad_mul := mul_le_mul_of_nonneg_right (by linarith [JZero_lt, jZero_lt] :
    (3 / 20 : ℝ) * JZero + (11 / 20) * jZero ≤ 16 / 1000) (sq_nonneg D)
  linarith [show (6 * betaZero - (3 / 10) * D ^ 2) * JZero -
      (betaZero + (11 / 10) * D) * jZero * D = 6 * betaZero * JZero - betaZero * jZero * D -
        2 * (((3 / 20 : ℝ) * JZero + (11 / 20) * jZero) * D ^ 2) by ring]

end Papers.arxiv_2610_13964
