module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Korotov, "On degeneration of
   tetrahedra under longest-edge n-section refinement", arXiv:2609.29153,
   https://arxiv.org/abs/2609.29153. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_29153.Refinement
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Small-n Base Family (2 ≤ n ≤ 5) and Flat-Tetrahedron Degeneration

Formalizes Section 4 (, `2 ≤ n ≤ 5`) of the paper under standard Lean axioms,
together with the temporary edge-preservation ratio from Section 7:

- Discriminant `deltaSmall n = n - (n - 1)^2 / 4` and characterization `0 < deltaSmall n ↔ n ≤ 5`
- Canonical base family `smallTet` (`E_n(a)`) and first child `smallIntermediateTet` (`U_n(a)`)
- Exact squared edge lengths (`eq:initialedges`, `eq:intermediate`), unique longest edge `AD` in
  `E_n(a)`, unique longest edge `BD` in `U_n(a)` for `3 ≤ n ≤ 5`, and tied longest edges
  `BD, CD` for `n = 2`
- Exact two-step congruence (`eq:smallcycle`) and concrete infinite descendant sequence
  `smallDescendantSeq`
- Subsection 4.1 (`n = 2` bisection recovery and divergence of Horst's quotient `q(E_2(a_k))`)
- Subsection 4.2 & Section 7 (normalized volume decay `eq:smallvol` and temporary edge
  ratio `→ 1`)
- Subsection 4.3 (dihedral angle degeneration `→ 0` and `→ π`, failing minimum angle, maximum
  angle, normalized volume, and shape regularity)

## Main declarations

- `deltaSmall`, `deltaSmall_pos`, `deltaSmall_pos_iff`, `deltaSmall_two`
- `smallTetPoints`, `smallTet`, `smallTet_volume`, `smallIntermediateTet`
- `smallTet_edge_dist_sq`, `smallTet_maxEdgeLength`, `smallTet_isUniqueLongestEdge_AD`
- `smallIntermediateTet_edge_dist_sq`, `smallIntermediateTet_maxEdgeLength`,
  `smallIntermediateTet_isUniqueLongestEdge_BD`, `smallIntermediateTet_bisection_longestEdges`
- `smallTet_twoStep_congruence`, `smallDescendantSeq`, `smallDescendantSeq_even_congr`,
  `smallDescendantSeq_odd_congr`, `smallDescendantSeq_isLE`, `smallDescendantSeq_isUniqueLE`,
  `smallDescendantSeq_two_equal_longest_odd`
- `smallTet_two_coords`, `smallTet_two_height_bcd`, `tendsto_horstQuotient_smallTet_two`,
  `tendsto_maxEdgeLength_smallTet_two`
- `smallTet_normalizedVolume`, `tendsto_normalizedVolume_smallDescendantSeq`,
  `small_tempEdgeRatio_eq`, `small_tempEdgeRatio_tendsto`
- `smallTet_dihedralAngle_CD`, `tendsto_smallTet_dihedralAngle_CD`,
  `smallIntermediateTet_dihedralAngle_MC_tendsto`
- `smallDescendantSeq_not_minAngle`, `smallDescendantSeq_not_maxAngle`,
  `smallDescendantSeq_not_normalizedVolume`, `smallDescendantSeq_not_shapeRegularity`

## Source correspondence

- `LE-n-Section-Tets-ARXIV.tex` (`arXiv:2609.29153`):
  - Section 4 (L260-399): , `eq:smallcoords`, `eq:initialedges`,
    `eq:intermediate`, `eq:smallcycle`, Subsection 4.1, Subsection 4.2 (`eq:smallvol`),
    Subsection 4.3 (`eq:smallangle`)
  - Section 7 (L597-601): temporary edge-preservation ratio `h_{U_n(a)} / h_{E_n(a)} → 1`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_29153

open Filter Topology
open scoped EuclideanGeometry Matrix RealInnerProductSpace

/-! ### 1. Discriminant Δ_n, Canonical Base E_n(a), and First Child U_n(a) -/

/-- Discriminant `Δ_n = n - (n - 1)^2 / 4` controlling positivity for `2 ≤ n ≤ 5`. -/
@[expose] noncomputable def deltaSmall (n : ℕ) : ℝ :=
  (n : ℝ) - ((n : ℝ) - 1) ^ 2 / 4

theorem deltaSmall_def (n : ℕ) :
    deltaSmall n = (n : ℝ) - ((n : ℝ) - 1) ^ 2 / 4 := rfl

@[simp]
theorem deltaSmall_two : deltaSmall 2 = 7 / 4 := by
  norm_num [deltaSmall_def]

theorem deltaSmall_pos_iff {n : ℕ} (hn2 : 2 ≤ n) : 0 < deltaSmall n ↔ n ≤ 5 := by
  constructor
  · intro hpos
    by_contra hlt
    have h6r : (6 : ℝ) ≤ n := by exact_mod_cast (by omega : 6 ≤ n)
    have hid : deltaSmall n = (8 - ((n : ℝ) - 3) ^ 2) / 4 := by rw [deltaSmall_def]; ring
    have hsq : (9 : ℝ) ≤ ((n : ℝ) - 3) ^ 2 := by nlinarith
    linarith
  · intro hn5
    interval_cases n <;> norm_num [deltaSmall_def]

theorem deltaSmall_pos {n : ℕ} (hn2 : 2 ≤ n) (hn5 : n ≤ 5) : 0 < deltaSmall n :=
  (deltaSmall_pos_iff hn2).mpr hn5

/-- Vertex tuple `(A, B, C, D)` of `E_n(a)` (`eq:smallcoords`). -/
@[expose] noncomputable def smallTetPoints (n : ℕ) (a : ℝ) : Fin 4 → Vec3 :=
  ![mkVec3 0 0 a, mkVec3 0 0 0, mkVec3 (Real.sqrt a) 0 0,
    mkVec3 (((n : ℝ) - 1) / 2 * Real.sqrt a) (Real.sqrt (deltaSmall n * a)) 0]

theorem smallTetPoints_def (n : ℕ) (a : ℝ) :
    smallTetPoints n a = ![mkVec3 0 0 a, mkVec3 0 0 0, mkVec3 (Real.sqrt a) 0 0,
      mkVec3 (((n : ℝ) - 1) / 2 * Real.sqrt a) (Real.sqrt (deltaSmall n * a)) 0] := rfl

@[simp] theorem smallTetPoints_zero (n : ℕ) (a : ℝ) : smallTetPoints n a 0 = mkVec3 0 0 a := rfl
@[simp] theorem smallTetPoints_one (n : ℕ) (a : ℝ) : smallTetPoints n a 1 = mkVec3 0 0 0 := rfl
@[simp] theorem smallTetPoints_two (n : ℕ) (a : ℝ) :
  smallTetPoints n a 2 = mkVec3 (Real.sqrt a) 0 0 := rfl
@[simp] theorem smallTetPoints_three (n : ℕ) (a : ℝ) :
  smallTetPoints n a 3 =
    mkVec3 (((n : ℝ) - 1) / 2 * Real.sqrt a) (Real.sqrt (deltaSmall n * a)) 0 := rfl

private lemma fin4_cases {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (i : Fin 4) : P i := by
  fin_cases i <;> assumption

private lemma fin4_pair_cases {P : Fin 4 → Fin 4 → Prop}
    (h00 : P 0 0) (h01 : P 0 1) (h02 : P 0 2) (h03 : P 0 3)
    (h10 : P 1 0) (h11 : P 1 1) (h12 : P 1 2) (h13 : P 1 3)
    (h20 : P 2 0) (h21 : P 2 1) (h22 : P 2 2) (h23 : P 2 3)
    (h30 : P 3 0) (h31 : P 3 1) (h32 : P 3 2) (h33 : P 3 3)
    (i j : Fin 4) : P i j := by
  fin_cases i <;> fin_cases j <;> assumption

private lemma sqrt_pow_nat {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    (Real.sqrt x) ^ k = Real.sqrt (x ^ k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, ih, ← Real.sqrt_mul (pow_nonneg hx k)]

/-- Affine independence of the four vertices `smallTetPoints n a` for `2 ≤ n ≤ 5` and `a > 0`. -/
theorem affineIndependent_smallTetPoints {n : ℕ} (hn2 : 2 ≤ n) (hn5 : n ≤ 5)
    {a : ℝ} (ha : 0 < a) : AffineIndependent ℝ (smallTetPoints n a) := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ (smallTetPoints n a) 0]
  let e3 : Fin 3 ≃ {x : Fin 4 // x ≠ 0} :=
    { toFun := fun i ↦ ⟨i.succ, Fin.succ_ne_zero i⟩
      invFun := fun x ↦ x.1.pred x.2
      left_inv := fun i ↦ Fin.pred_succ i
      right_inv := fun x ↦ Subtype.ext (Fin.succ_pred x.1 x.2) }
  rw [← linearIndependent_equiv e3]
  refine Fintype.linearIndependent_iff.mpr fun c hc k ↦ ?_
  have hsum :
      c 0 • (smallTetPoints n a 1 -ᵥ smallTetPoints n a 0) +
        c 1 • (smallTetPoints n a 2 -ᵥ smallTetPoints n a 0) +
        c 2 • (smallTetPoints n a 3 -ᵥ smallTetPoints n a 0) = 0 := by
    simpa [Fin.sum_univ_three, e3, add_assoc] using hc
  have hsqa : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  have hsqΔ : Real.sqrt (deltaSmall n * a) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos (deltaSmall_pos hn2 hn5) ha)).ne'
  have h1 : c 2 * Real.sqrt (deltaSmall n * a) = 0 := by
    simpa [vsub_eq_sub] using congrArg (fun v : Vec3 ↦ v 1) hsum
  have hc2 : c 2 = 0 := (mul_eq_zero.mp h1).resolve_right hsqΔ
  have h0 : c 1 * Real.sqrt a + c 2 * (((n : ℝ) - 1) / 2 * Real.sqrt a) = 0 := by
    simpa [vsub_eq_sub] using congrArg (fun v : Vec3 ↦ v 0) hsum
  have hc1 : c 1 = 0 := by
    rw [hc2, zero_mul, add_zero] at h0
    exact (mul_eq_zero.mp h0).resolve_right hsqa
  have h2 : c 0 * (-a) + c 1 * (-a) + c 2 * (-a) = 0 := by
    simpa [vsub_eq_sub] using congrArg (fun v : Vec3 ↦ v 2) hsum
  have hc0 : c 0 = 0 := by
    rw [hc1, hc2] at h2
    simp only [zero_mul, add_zero] at h2
    exact (mul_eq_zero.mp h2).resolve_right (neg_ne_zero.mpr ha.ne')
  fin_cases k <;> assumption

/-- Canonical nondegenerate tetrahedron `E_n(a)` for `2 ≤ n ≤ 5` and `a > 0`. -/
@[expose] noncomputable def smallTet (n : ℕ) (hn2 : 2 ≤ n) (hn5 : n ≤ 5) {a : ℝ} (ha : 0 < a) :
    Tet where
  points := smallTetPoints n a
  independent := affineIndependent_smallTetPoints hn2 hn5 ha

@[simp]
theorem smallTet_points (n : ℕ) (hn2 : 2 ≤ n) (hn5 : n ≤ 5) {a : ℝ} (ha : 0 < a) :
    (smallTet n hn2 hn5 ha).points = smallTetPoints n a := rfl

theorem smallTet_volume (n : ℕ) (hn2 : 2 ≤ n) (hn5 : n ≤ 5) {a : ℝ} (ha : 0 < a) :
    (smallTet n hn2 hn5 ha).volume = Real.sqrt (deltaSmall n) / 6 * a ^ 2 := by
  rw [tetVolume_eq_abs_det_div_six]
  have hΔ : 0 < deltaSmall n := deltaSmall_pos hn2 hn5
  have hdet : (tetEdgeMatrix (smallTet n hn2 hn5 ha)).det =
      -(Real.sqrt (deltaSmall n) * a ^ 2) := by
    rw [Matrix.det_fin_three]
    have hs2 : (2 : Fin 3).succ = (3 : Fin 4) := rfl
    simp only [tetEdgeMatrix_apply, smallTet_points, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, hs2, smallTetPoints_one, smallTetPoints_zero,
      smallTetPoints_two, smallTetPoints_three, vsub_eq_sub, mkVec3_sub, mkVec3_zero,
      mkVec3_one, mkVec3_two]
    have hmul : Real.sqrt a * Real.sqrt (deltaSmall n * a) = Real.sqrt (deltaSmall n) * a := by
      rw [Real.sqrt_mul hΔ.le, ← mul_assoc, mul_comm (Real.sqrt a), mul_assoc,
        Real.mul_self_sqrt ha.le, mul_comm]
    linarith [show (0 - a) * (Real.sqrt a * Real.sqrt (deltaSmall n * a)) =
      -(Real.sqrt (deltaSmall n) * a ^ 2) by rw [hmul]; ring]
  rw [hdet, abs_neg, abs_of_nonneg (by positivity)]
  ring

theorem smallTet_edge_AD (n : ℕ) (hn2 : 2 ≤ n) (hn5 : n ≤ 5) {a : ℝ} (ha : 0 < a) :
    s(smallTetPoints n a 0, smallTetPoints n a 3) ∈ tetEdges (smallTet n hn2 hn5 ha) :=
  mem_tetEdges_of_ne (by decide : (0 : Fin 4) ≠ 3)

/-- First retained child `U_n(a)` after subdividing edge `AD` of `E_n(a)` and keeping the
subtetrahedron adjacent to `D`. -/
noncomputable def smallIntermediateTet (n : ℕ) (hn2 : 2 ≤ n) (hn5 : n ≤ 5) {a : ℝ}
    (ha : 0 < a) : Tet :=
  edgeNSectionChild (smallTet n hn2 hn5 ha) n hn2
    (smallTetPoints n a 0) (smallTetPoints n a 3) (smallTet_edge_AD n hn2 hn5 ha)
    ⟨n - 1, by omega⟩

@[simp]
theorem smallIntermediateTet_points_zero (n : ℕ) (hn2 : 2 ≤ n) (hn5 : n ≤ 5) {a : ℝ}
    (ha : 0 < a) :
    (smallIntermediateTet n hn2 hn5 ha).points 0 =
      subdivPoint (smallTetPoints n a 0) (smallTetPoints n a 3) n (n - 1) := by
  simp [smallIntermediateTet]

@[simp]
theorem smallIntermediateTet_points_one (n : ℕ) (hn2 : 2 ≤ n) (hn5 : n ≤ 5) {a : ℝ}
    (ha : 0 < a) :
    (smallIntermediateTet n hn2 hn5 ha).points 1 = smallTetPoints n a 3 := by
  have h1 : (n - 1) + 1 = n := by omega
  simp [smallIntermediateTet, h1, show n ≠ 0 by omega]

private lemma smallIntermediateTet_otherVertices (n : ℕ) (hn2 : 2 ≤ n) (hn5 : n ≤ 5)
    {a : ℝ} (ha : 0 < a) :
    otherVertex0 (smallTet n hn2 hn5 ha) (smallTet_edge_AD n hn2 hn5 ha) =
        smallTetPoints n a 1 ∧
      otherVertex1 (smallTet n hn2 hn5 ha) (smallTet_edge_AD n hn2 hn5 ha) =
        smallTetPoints n a 2 := by
  have hinj := (smallTet n hn2 hn5 ha).independent.injective
  refine otherVertices_eq_of_lt (smallTet_edge_AD n hn2 hn5 ha) (by decide : (1 : Fin 4) < 2)
    (hinj.ne (by decide : (1 : Fin 4) ≠ 0)) (hinj.ne (by decide : (1 : Fin 4) ≠ 3))
    (hinj.ne (by decide : (2 : Fin 4) ≠ 0)) (hinj.ne (by decide : (2 : Fin 4) ≠ 3))

@[simp]
theorem smallIntermediateTet_points_two (n : ℕ) (hn2 : 2 ≤ n) (hn5 : n ≤ 5) {a : ℝ}
    (ha : 0 < a) :
    (smallIntermediateTet n hn2 hn5 ha).points 2 = smallTetPoints n a 1 := by
  rw [smallIntermediateTet, edgeNSectionChild_points_two,
    (smallIntermediateTet_otherVertices n hn2 hn5 ha).1]

@[simp]
theorem smallIntermediateTet_points_three (n : ℕ) (hn2 : 2 ≤ n) (hn5 : n ≤ 5) {a : ℝ}
    (ha : 0 < a) :
    (smallIntermediateTet n hn2 hn5 ha).points 3 = smallTetPoints n a 2 := by
  rw [smallIntermediateTet, edgeNSectionChild_points_three,
    (smallIntermediateTet_otherVertices n hn2 hn5 ha).2]

theorem smallIntermediateTet_edge_BD {n : ℕ} (hn2 : 2 ≤ n) (hn5 : n ≤ 5) {a : ℝ}
    (ha : 0 < a) :
    s(smallTetPoints n a 1, smallTetPoints n a 3) ∈
      tetEdges (smallIntermediateTet n hn2 hn5 ha) := by
  rw [← smallIntermediateTet_points_two n hn2 hn5 ha,
    ← smallIntermediateTet_points_one n hn2 hn5 ha]
  exact mem_tetEdges_of_ne (by decide : (2 : Fin 4) ≠ 1)

/-! ### 2. Squared Edge Lengths (`eq:initialedges`, `eq:intermediate`) and Longest Edges -/

/-- Exact squared edge lengths `(AB, AC, AD, BC, BD, CD)` of `E_n(a)` (`eq:initialedges`). -/
theorem smallTet_edge_dist_sq {n : ℕ} (hn2 : 2 ≤ n) (hn5 : n ≤ 5) {a : ℝ} (ha : 0 < a) :
    let A := smallTetPoints n a 0
    let B := smallTetPoints n a 1
    let C := smallTetPoints n a 2
    let D := smallTetPoints n a 3
    dist A B ^ 2 = a ^ 2 ∧ dist A C ^ 2 = a + a ^ 2 ∧
    dist A D ^ 2 = (n : ℝ) * a + a ^ 2 ∧ dist B C ^ 2 = a ∧
    dist B D ^ 2 = (n : ℝ) * a ∧ dist C D ^ 2 = 2 * a := by
  have hΔ : 0 < deltaSmall n := deltaSmall_pos hn2 hn5
  have hsqa : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
  have hsqΔ : Real.sqrt (deltaSmall n * a) ^ 2 = deltaSmall n * a :=
    Real.sq_sqrt (mul_pos hΔ ha).le
  have hBD : (((n : ℝ) - 1) / 2 * Real.sqrt a) ^ 2 + Real.sqrt (deltaSmall n * a) ^ 2 =
      (n : ℝ) * a := by rw [mul_pow, hsqa, hsqΔ, deltaSmall_def]; ring
  have hCD : (Real.sqrt a - ((n : ℝ) - 1) / 2 * Real.sqrt a) ^ 2 +
      Real.sqrt (deltaSmall n * a) ^ 2 = 2 * a := by
    have hf : (Real.sqrt a - ((n : ℝ) - 1) / 2 * Real.sqrt a) ^ 2 =
        (1 - ((n : ℝ) - 1) / 2) ^ 2 * Real.sqrt a ^ 2 := by ring
    rw [hf, hsqa, hsqΔ, deltaSmall_def]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [smallTetPoints]
  · simp [smallTetPoints, hsqa]
  · simp [smallTetPoints]; linarith
  · simp [smallTetPoints, hsqa]
  · simp [smallTetPoints]; linarith
  · simp [smallTetPoints]; linarith

/-- Exact squared edge lengths `(MB, MC, MD, BC, BD, CD)` of `U_n(a)` (`eq:intermediate`). -/
theorem smallIntermediateTet_edge_dist_sq {n : ℕ} (hn2 : 2 ≤ n) (hn5 : n ≤ 5) {a : ℝ}
    (ha : 0 < a) :
    let A := smallTetPoints n a 0
    let B := smallTetPoints n a 1
    let C := smallTetPoints n a 2
    let D := smallTetPoints n a 3
    let M := subdivPoint A D n (n - 1)
    dist M B ^ 2 = ((n : ℝ) - 1) ^ 2 / n * a + a ^ 2 / (n : ℝ) ^ 2 ∧
    dist M C ^ 2 = a + a ^ 2 / (n : ℝ) ^ 2 ∧
    dist M D ^ 2 = a / n + a ^ 2 / (n : ℝ) ^ 2 ∧
    dist B C ^ 2 = a ∧ dist B D ^ 2 = (n : ℝ) * a ∧ dist C D ^ 2 = 2 * a := by
  obtain ⟨hAB, hAC, hAD, hBC, hBD, hCD⟩ := smallTet_edge_dist_sq hn2 hn5 ha
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  refine ⟨?_, ?_, ?_, hBC, hBD, hCD⟩
  · rw [subdivPoint_def, dist_sq_lineMap_right, hn1, hAB, dist_comm _ (smallTetPoints n a 1),
      hBD, hAD]
    field_simp [hn0]; ring
  · rw [subdivPoint_def, dist_sq_lineMap_right, hn1, hAC, dist_comm _ (smallTetPoints n a 2),
      hCD, hAD]
    field_simp [hn0]; ring
  · have hlen := dist_subdivPoint (smallTetPoints n a 0) (smallTetPoints n a 3)
      (by omega : n ≠ 0) (n - 1) n
    rw [subdivPoint_self _ _ (by omega : n ≠ 0), hn1] at hlen
    have habs : |((n : ℝ) - 1) - n| = 1 := by norm_num
    rw [hlen, habs, mul_pow, div_pow, one_pow, hAD]
    field_simp [hn0]

private lemma dist_lt_of_sq_lt {u₁ v₁ u₂ v₂ : Vec3} (h : dist u₁ v₁ ^ 2 < dist u₂ v₂ ^ 2) :
    dist u₁ v₁ < dist u₂ v₂ :=
  (sq_lt_sq₀ dist_nonneg dist_nonneg).mp h

private lemma dist_le_of_sq_le {u₁ v₁ u₂ v₂ : Vec3} (h : dist u₁ v₁ ^ 2 ≤ dist u₂ v₂ ^ 2) :
    dist u₁ v₁ ≤ dist u₂ v₂ :=
  (sq_le_sq₀ dist_nonneg dist_nonneg).mp h

/-- Edge `AD` is the unique longest edge of `E_n(a)` for all `2 ≤ n ≤ 5` and `a > 0`. -/
theorem smallTet_isUniqueLongestEdge_AD {n : ℕ} (hn2 : 2 ≤ n) (hn5 : n ≤ 5) {a : ℝ}
    (ha : 0 < a) :
    IsUniqueLongestEdge (smallTet n hn2 hn5 ha)
      s(smallTetPoints n a 0, smallTetPoints n a 3) := by
  obtain ⟨hAB, hAC, hAD, hBC, hBD, hCD⟩ := smallTet_edge_dist_sq hn2 hn5 ha
  have hn_ge2 : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  refine isUniqueLongestEdge_of_lt (smallTet_edge_AD n hn2 hn5 ha) fun e' he' hne ↦ ?_
  obtain ⟨i, j, hij, rfl⟩ := mem_tetEdges_iff.mp he'
  simp only [smallTet_points, edgeLength_mk] at hne ⊢
  refine fin4_pair_cases (P := fun i j ↦ i ≠ j →
      s(smallTetPoints n a i, smallTetPoints n a j) ≠
        s(smallTetPoints n a 0, smallTetPoints n a 3) →
      dist (smallTetPoints n a i) (smallTetPoints n a j) <
        dist (smallTetPoints n a 0) (smallTetPoints n a 3))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ i j hij hne
  · intro h; exact absurd rfl h
  · intro _ _; exact dist_lt_of_sq_lt (by rw [hAB, hAD]; nlinarith)
  · intro _ _; exact dist_lt_of_sq_lt (by rw [hAC, hAD]; nlinarith)
  · intro _ h; exact absurd rfl h
  · intro _ _; rw [dist_comm]; exact dist_lt_of_sq_lt (by rw [hAB, hAD]; nlinarith)
  · intro h; exact absurd rfl h
  · intro _ _; exact dist_lt_of_sq_lt (by rw [hBC, hAD]; nlinarith)
  · intro _ _; exact dist_lt_of_sq_lt (by rw [hBD, hAD]; nlinarith)
  · intro _ _; rw [dist_comm]; exact dist_lt_of_sq_lt (by rw [hAC, hAD]; nlinarith)
  · intro _ _; rw [dist_comm]; exact dist_lt_of_sq_lt (by rw [hBC, hAD]; nlinarith)
  · intro h; exact absurd rfl h
  · intro _ _; exact dist_lt_of_sq_lt (by rw [hCD, hAD]; nlinarith)
  · intro _ h; exact absurd Sym2.eq_swap.symm h
  · intro _ _; rw [dist_comm]; exact dist_lt_of_sq_lt (by rw [hBD, hAD]; nlinarith)
  · intro _ _; rw [dist_comm]; exact dist_lt_of_sq_lt (by rw [hCD, hAD]; nlinarith)
  · intro h; exact absurd rfl h

theorem smallTet_maxEdgeLength {n : ℕ} (hn2 : 2 ≤ n) (hn5 : n ≤ 5) {a : ℝ} (ha : 0 < a) :
    (smallTet n hn2 hn5 ha).maxEdgeLength = Real.sqrt ((n : ℝ) * a + a ^ 2) := by
  have huniq := smallTet_isUniqueLongestEdge_AD hn2 hn5 ha
  obtain ⟨_, _, hAD, _, _, _⟩ := smallTet_edge_dist_sq hn2 hn5 ha
  rw [← huniq.1.2, edgeLength_mk, ← Real.sqrt_sq dist_nonneg, hAD]

private lemma smallIntermediateTet_edges_le_BD {n : ℕ} (hn2 : 2 ≤ n) (hn5 : n ≤ 5)
    {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    let A := smallTetPoints n a 0
    let B := smallTetPoints n a 1
    let C := smallTetPoints n a 2
    let D := smallTetPoints n a 3
    let M := subdivPoint A D n (n - 1)
    dist M B ^ 2 < dist B D ^ 2 ∧ dist M C ^ 2 < dist B D ^ 2 ∧
    dist M D ^ 2 < dist B D ^ 2 ∧ dist B C ^ 2 < dist B D ^ 2 ∧
    dist C D ^ 2 ≤ dist B D ^ 2 := by
  obtain ⟨hMB, hMC, hMD, hBC, hBD, hCD⟩ := smallIntermediateTet_edge_dist_sq hn2 hn5 ha
  have hn_ge2 : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
  dsimp only
  rw [hMB, hMC, hMD, hBC, hBD, hCD]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hd : (n : ℝ) * a - (((n : ℝ) - 1) ^ 2 / n * a + a ^ 2 / (n : ℝ) ^ 2) =
        a * ((2 * (n : ℝ) ^ 2 - n - a) / (n : ℝ) ^ 2) := by field_simp [hn0]; ring
    have hnum : 0 < 2 * (n : ℝ) ^ 2 - n - a := by nlinarith
    linarith [mul_pos ha (div_pos hnum (sq_pos_of_pos hn_pos))]
  · have hd : (n : ℝ) * a - (a + a ^ 2 / (n : ℝ) ^ 2) =
        a * (((n : ℝ) - 1) * (n : ℝ) ^ 2 - a) / (n : ℝ) ^ 2 := by field_simp [hn0]; ring
    have hnum : 0 < ((n : ℝ) - 1) * (n : ℝ) ^ 2 - a := by nlinarith
    linarith [div_pos (mul_pos ha hnum) (sq_pos_of_pos hn_pos)]
  · have hd : (n : ℝ) * a - (a / n + a ^ 2 / (n : ℝ) ^ 2) =
        a * ((n : ℝ) ^ 3 - n - a) / (n : ℝ) ^ 2 := by field_simp [hn0]; ring
    have hnum : 0 < (n : ℝ) ^ 3 - n - a := by nlinarith
    linarith [div_pos (mul_pos ha hnum) (sq_pos_of_pos hn_pos)]
  · nlinarith
  · nlinarith

theorem smallIntermediateTet_maxEdgeLength {n : ℕ} (hn2 : 2 ≤ n) (hn5 : n ≤ 5)
    {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    (smallIntermediateTet n hn2 hn5 ha).maxEdgeLength = Real.sqrt ((n : ℝ) * a) := by
  obtain ⟨_, _, _, _, hBD, _⟩ := smallIntermediateTet_edge_dist_sq hn2 hn5 ha
  obtain ⟨hMB, hMC, hMD, hBC, hCD⟩ := smallIntermediateTet_edges_le_BD hn2 hn5 ha ha1
  have hle : (smallIntermediateTet n hn2 hn5 ha).maxEdgeLength ≤
      dist (smallTetPoints n a 1) (smallTetPoints n a 3) := by
    rw [maxEdgeLength_eq_sup'_tetEdges]
    refine Finset.sup'_le _ _ fun e' he' ↦ ?_
    obtain ⟨i, j, hij, rfl⟩ := mem_tetEdges_iff.mp he'
    rw [edgeLength_mk]
    refine fin4_pair_cases (P := fun i j ↦ i ≠ j →
        dist ((smallIntermediateTet n hn2 hn5 ha).points i)
          ((smallIntermediateTet n hn2 hn5 ha).points j) ≤
        dist (smallTetPoints n a 1) (smallTetPoints n a 3))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ i j hij <;>
      simp only [smallIntermediateTet_points_zero, smallIntermediateTet_points_one,
        smallIntermediateTet_points_two, smallIntermediateTet_points_three]
    · intro h; exact absurd rfl h
    · intro _; exact dist_le_of_sq_le hMD.le
    · intro _; exact dist_le_of_sq_le hMB.le
    · intro _; exact dist_le_of_sq_le hMC.le
    · intro _; exact dist_le_of_sq_le (by rw [dist_comm]; exact hMD.le)
    · intro h; exact absurd rfl h
    · intro _; rw [dist_comm]
    · intro _; exact dist_le_of_sq_le (by rw [dist_comm]; exact hCD)
    · intro _; exact dist_le_of_sq_le (by rw [dist_comm]; exact hMB.le)
    · intro _; exact le_rfl
    · intro h; exact absurd rfl h
    · intro _; exact dist_le_of_sq_le hBC.le
    · intro _; exact dist_le_of_sq_le (by rw [dist_comm]; exact hMC.le)
    · intro _; exact dist_le_of_sq_le hCD
    · intro _; exact dist_le_of_sq_le (by rw [dist_comm]; exact hBC.le)
    · intro h; exact absurd rfl h
  rw [le_antisymm hle (edgeLength_le_maxEdgeLength (smallIntermediateTet_edge_BD hn2 hn5 ha)),
    ← Real.sqrt_sq dist_nonneg, hBD]

/-- For `3 ≤ n ≤ 5` and `0 < a ≤ 1`, edge `BD` is the unique longest edge of `U_n(a)`. -/
theorem smallIntermediateTet_isUniqueLongestEdge_BD {n : ℕ} (hn3 : 3 ≤ n) (hn5 : n ≤ 5)
    {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    IsUniqueLongestEdge (smallIntermediateTet n (by omega) hn5 ha)
      s(smallTetPoints n a 1, smallTetPoints n a 3) := by
  have hn2 : 2 ≤ n := by omega
  obtain ⟨_, _, _, _, hBD, hCD⟩ := smallIntermediateTet_edge_dist_sq hn2 hn5 ha
  obtain ⟨hMB, hMC, hMD, hBC, _⟩ := smallIntermediateTet_edges_le_BD hn2 hn5 ha ha1
  have hCD_lt : dist (smallTetPoints n a 2) (smallTetPoints n a 3) ^ 2 <
      dist (smallTetPoints n a 1) (smallTetPoints n a 3) ^ 2 := by
    have hn3r : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    rw [hCD, hBD]; nlinarith
  refine isUniqueLongestEdge_of_lt (smallIntermediateTet_edge_BD hn2 hn5 ha) fun e' he' hne ↦ ?_
  obtain ⟨i, j, hij, rfl⟩ := mem_tetEdges_iff.mp he'
  rw [edgeLength_mk]
  refine fin4_pair_cases (P := fun i j ↦ i ≠ j →
      s((smallIntermediateTet n hn2 hn5 ha).points i,
        (smallIntermediateTet n hn2 hn5 ha).points j) ≠
        s(smallTetPoints n a 1, smallTetPoints n a 3) →
      dist ((smallIntermediateTet n hn2 hn5 ha).points i)
        ((smallIntermediateTet n hn2 hn5 ha).points j) <
      dist (smallTetPoints n a 1) (smallTetPoints n a 3))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ i j hij hne <;>
    simp only [smallIntermediateTet_points_zero, smallIntermediateTet_points_one,
      smallIntermediateTet_points_two, smallIntermediateTet_points_three]
  · intro h _; exact absurd rfl h
  · intro _ _; exact dist_lt_of_sq_lt hMD
  · intro _ _; exact dist_lt_of_sq_lt hMB
  · intro _ _; exact dist_lt_of_sq_lt hMC
  · intro _ _; exact dist_lt_of_sq_lt (by rw [dist_comm]; exact hMD)
  · intro h _; exact absurd rfl h
  · intro _ h; exact absurd Sym2.eq_swap.symm h
  · intro _ _; exact dist_lt_of_sq_lt (by rw [dist_comm]; exact hCD_lt)
  · intro _ _; exact dist_lt_of_sq_lt (by rw [dist_comm]; exact hMB)
  · intro _ h; exact absurd rfl h
  · intro h _; exact absurd rfl h
  · intro _ _; exact dist_lt_of_sq_lt hBC
  · intro _ _; exact dist_lt_of_sq_lt (by rw [dist_comm]; exact hMC)
  · intro _ _; exact dist_lt_of_sq_lt hCD_lt
  · intro _ _; exact dist_lt_of_sq_lt (by rw [dist_comm]; exact hBC)
  · intro h _; exact absurd rfl h

/-- For `n = 2` and `0 < a ≤ 1`, both `BD` and `CD` are distinct longest edges of `U_2(a)`. -/
theorem smallIntermediateTet_bisection_longestEdges {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    let U := smallIntermediateTet 2 (by decide) (by decide) ha
    let eBD := s(smallTetPoints 2 a 1, smallTetPoints 2 a 3)
    let eCD := s(smallTetPoints 2 a 2, smallTetPoints 2 a 3)
    IsLongestEdge U eBD ∧ IsLongestEdge U eCD ∧ eBD ≠ eCD := by
  intro U eBD eCD
  have hmax := smallIntermediateTet_maxEdgeLength (by decide : 2 ≤ 2) (by decide : 2 ≤ 5) ha ha1
  obtain ⟨_, _, _, _, hBD, hCD⟩ :=
    smallIntermediateTet_edge_dist_sq (by decide : 2 ≤ 2) (by decide : 2 ≤ 5) ha
  have hCD_mem : eCD ∈ tetEdges U := by
    change s(smallTetPoints 2 a 2, smallTetPoints 2 a 3) ∈ tetEdges U
    rw [← smallIntermediateTet_points_three 2 (by decide) (by decide) ha,
      ← smallIntermediateTet_points_one 2 (by decide) (by decide) ha]
    exact mem_tetEdges_of_ne (by decide : (3 : Fin 4) ≠ 1)
  have hBD_len : edgeLength eBD = U.maxEdgeLength := by
    rw [edgeLength_mk, hmax, ← Real.sqrt_sq dist_nonneg, hBD]
  have hCD_len : edgeLength eCD = U.maxEdgeLength := by
    rw [edgeLength_mk, hmax, ← Real.sqrt_sq dist_nonneg, hCD]; norm_num
  refine ⟨⟨smallIntermediateTet_edge_BD (by decide) (by decide) ha, hBD_len⟩,
    ⟨hCD_mem, hCD_len⟩, ?_⟩
  intro heq
  rw [Sym2.eq_iff] at heq
  have hinj := (smallTet 2 (by decide) (by decide) ha).independent.injective
  rcases heq with ⟨h12, _⟩ | ⟨h13, _⟩
  · change (smallTet 2 (by decide) (by decide) ha).points 1 =
      (smallTet 2 (by decide) (by decide) ha).points 2 at h12
    exact absurd (hinj h12) (by decide : (1 : Fin 4) ≠ 2)
  · change (smallTet 2 (by decide) (by decide) ha).points 1 =
      (smallTet 2 (by decide) (by decide) ha).points 3 at h13
    exact absurd (hinj h13) (by decide : (1 : Fin 4) ≠ 3)

/-! ### 3. Two-Step Congruence (`eq:smallcycle`) and Concrete Descendant Sequence -/

private lemma dist_eq_of_six {p q : Fin 4 → Vec3}
    (h01 : dist (p 0) (p 1) = dist (q 0) (q 1))
    (h02 : dist (p 0) (p 2) = dist (q 0) (q 2))
    (h03 : dist (p 0) (p 3) = dist (q 0) (q 3))
    (h12 : dist (p 1) (p 2) = dist (q 1) (q 2))
    (h13 : dist (p 1) (p 3) = dist (q 1) (q 3))
    (h23 : dist (p 2) (p 3) = dist (q 2) (q 3)) :
    ∀ i j : Fin 4, dist (p i) (p j) = dist (q i) (q j) := by
  refine fin4_pair_cases (P := fun i j ↦ dist (p i) (p j) = dist (q i) (q j))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp
  · exact h01
  · exact h02
  · exact h03
  · exact (dist_comm (p 1) (p 0)).trans (h01.trans (dist_comm (q 0) (q 1)))
  · simp
  · exact h12
  · exact h13
  · exact (dist_comm (p 2) (p 0)).trans (h02.trans (dist_comm (q 0) (q 2)))
  · exact (dist_comm (p 2) (p 1)).trans (h12.trans (dist_comm (q 1) (q 2)))
  · simp
  · exact h23
  · exact (dist_comm (p 3) (p 0)).trans (h03.trans (dist_comm (q 0) (q 3)))
  · exact (dist_comm (p 3) (p 1)).trans (h13.trans (dist_comm (q 1) (q 3)))
  · exact (dist_comm (p 3) (p 2)).trans (h23.trans (dist_comm (q 2) (q 3)))
  · simp

/-- Exact two-step congruence (`eq:smallcycle`): subdividing `BD` of `U_n(a)` and keeping the
child adjacent to `N = subdivPoint B D n (n - 1)` produces a tetrahedron congruent to
`E_n(a / n)`. -/
theorem smallTet_twoStep_congruence {n : ℕ} (hn2 : 2 ≤ n) (hn5 : n ≤ 5) {a : ℝ} (ha : 0 < a) :
    let U := smallIntermediateTet n hn2 hn5 ha
    let V := edgeNSectionChild U n hn2 (smallTetPoints n a 1) (smallTetPoints n a 3)
      (smallIntermediateTet_edge_BD hn2 hn5 ha) ⟨n - 2, by omega⟩
    ∃ f : Vec3 ≃ᵃⁱ[ℝ] Vec3,
      mapTet (V.reindex (Equiv.swap 0 2)) f =
        smallTet n hn2 hn5 (div_pos ha (by positivity : (0 : ℝ) < n)) := by
  intro U V
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
  have ha' : 0 < a / n := div_pos ha hn_pos
  set A := smallTetPoints n a 0
  set B := smallTetPoints n a 1
  set C := smallTetPoints n a 2
  set D := smallTetPoints n a 3
  set M := subdivPoint A D n (n - 1)
  set P := subdivPoint B D n (n - 2)
  set N := subdivPoint B D n (n - 1)
  have hBD := smallIntermediateTet_edge_BD hn2 hn5 ha
  have hov : otherVertex0 U hBD = M ∧ otherVertex1 U hBD = C := by
    have hinj := (smallIntermediateTet n hn2 hn5 ha).independent.injective
    have hlt := otherVertices_eq_of_lt (T := smallIntermediateTet n hn2 hn5 ha) hBD
      (by decide : (0 : Fin 4) < 3)
      (by rw [← smallIntermediateTet_points_two n hn2 hn5 ha]
          exact hinj.ne (by decide : (0 : Fin 4) ≠ 2))
      (by rw [← smallIntermediateTet_points_one n hn2 hn5 ha]
          exact hinj.ne (by decide : (0 : Fin 4) ≠ 1))
      (by rw [← smallIntermediateTet_points_two n hn2 hn5 ha]
          exact hinj.ne (by decide : (3 : Fin 4) ≠ 2))
      (by rw [← smallIntermediateTet_points_one n hn2 hn5 ha]
          exact hinj.ne (by decide : (3 : Fin 4) ≠ 1))
    rw [smallIntermediateTet_points_zero, smallIntermediateTet_points_three] at hlt
    exact hlt
  have hV0 : V.points 0 = P := by
    dsimp only [V]; rw [edgeNSectionChild_points_zero]
  have hV1 : V.points 1 = N := by
    have hsucc : (n - 2) + 1 = n - 1 := by omega
    dsimp only [V]; rw [edgeNSectionChild_points_one, hsucc]
  have hV2 : V.points 2 = M := by
    dsimp only [V]; rw [edgeNSectionChild_points_two, hov.1]
  have hV3 : V.points 3 = C := by
    dsimp only [V]; rw [edgeNSectionChild_points_three, hov.2]
  have hp0 : (V.reindex (Equiv.swap 0 2)).points 0 = M := by
    rw [Affine.Simplex.reindex_points]; exact hV2
  have hp1 : (V.reindex (Equiv.swap 0 2)).points 1 = N := by
    rw [Affine.Simplex.reindex_points]; exact hV1
  have hp2 : (V.reindex (Equiv.swap 0 2)).points 2 = P := by
    rw [Affine.Simplex.reindex_points]; exact hV0
  have hp3 : (V.reindex (Equiv.swap 0 2)).points 3 = C := by
    rw [Affine.Simplex.reindex_points]; exact hV3
  have hst := twoStepStencil_map hn2 a (Real.sqrt a) 0
    (((n : ℝ) - 1) / 2 * Real.sqrt a) (Real.sqrt (deltaSmall n * a))
  dsimp only at hst
  have hAeq : mkVec3 0 0 a = A := rfl
  have hBeq : mkVec3 0 0 0 = B := rfl
  have hCeq : mkVec3 (Real.sqrt a) 0 0 = C := rfl
  have hDeq : mkVec3 (((n : ℝ) - 1) / 2 * Real.sqrt a) (Real.sqrt (deltaSmall n * a)) 0 = D := rfl
  rw [hAeq, hBeq, hCeq, hDeq] at hst
  obtain ⟨hMN, _, hPN, hCN⟩ := hst
  obtain ⟨_, _, _, hBC, hBD', hCD⟩ := smallTet_edge_dist_sq hn2 hn5 ha
  obtain ⟨_, hMC, _, _, _, _⟩ := smallIntermediateTet_edge_dist_sq hn2 hn5 ha
  obtain ⟨hq01, hq02, hq03, hq12, hq13, hq23⟩ := smallTet_edge_dist_sq hn2 hn5 ha'
  have eq_of_sq {x₁ y₁ x₂ y₂ : Vec3} (h : dist x₁ y₁ ^ 2 = dist x₂ y₂ ^ 2) :
      dist x₁ y₁ = dist x₂ y₂ :=
    le_antisymm (dist_le_of_sq_le h.le) (dist_le_of_sq_le h.symm.le)
  have hDnorm : ‖D‖ ^ 2 = (n : ℝ) * a := by
    have h0 : dist B D ^ 2 = (n : ℝ) * a := hBD'
    have hB0 : B = 0 := by simp [B]
    rw [dist_eq_norm, hB0, zero_sub, norm_neg] at h0
    exact h0
  have hdist_sq_MN : dist M N ^ 2 = (a / n) ^ 2 := by
    rw [dist_eq_norm, hMN, norm_sq_mkVec3]; ring
  have hdist_sq_MP : dist M P ^ 2 = a / n + (a / n) ^ 2 := by
    rw [dist_eq_norm, show M - P = (M - N) - (P - N) by abel, hMN, hPN]
    have horth : ⟪mkVec3 0 0 (a / n), (-((1 : ℝ) / n)) • D⟫ = 0 := by simp [D]
    rw [norm_sub_sq_real, horth, norm_sq_mkVec3, norm_smul, norm_neg,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / n), mul_pow, hDnorm]
    field_simp [hn0]; ring
  have hdist_sq_MC : dist M C ^ 2 = (n : ℝ) * (a / n) + (a / n) ^ 2 := by
    rw [hMC]; field_simp [hn0]
  have hdist_sq_NP : dist N P ^ 2 = a / n := by
    rw [dist_comm, dist_eq_norm, hPN, norm_smul, norm_neg,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / n), mul_pow, hDnorm]
    field_simp [hn0]
  have hdist_sq_NC : dist N C ^ 2 = (n : ℝ) * (a / n) := by
    have horth : ⟪mkVec3 0 0 (a / n), C - N⟫ = 0 := by rw [hCN]; simp [C, D]
    have hMC' : dist M C ^ 2 = (a / n) ^ 2 + ‖C - N‖ ^ 2 := by
      rw [dist_eq_norm, show M - C = (M - N) - (C - N) by abel, norm_sub_sq_real, hMN, horth,
        norm_sq_mkVec3]; ring
    rw [hMC] at hMC'
    rw [dist_comm, dist_eq_norm]
    field_simp [hn0] at hMC' ⊢
    have hsq : (n : ℝ) ^ 2 * ‖C - N‖ ^ 2 = (n : ℝ) ^ 2 * a := by linarith
    exact mul_left_cancel₀ (pow_ne_zero 2 hn0) hsq
  have hdist_sq_PC : dist P C ^ 2 = 2 * (a / n) := by
    have hn2' : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
      rw [Nat.cast_sub hn2, Nat.cast_ofNat]
    rw [show P = subdivPoint B D n (n - 2) from rfl, subdivPoint_def, dist_sq_lineMap_right, hn2',
      hBC, dist_comm D C, hCD, hBD']
    field_simp [hn0]; ring
  have hdist := dist_eq_of_six
    (p := (V.reindex (Equiv.swap 0 2)).points)
    (q := (smallTet n hn2 hn5 ha').points)
    (by rw [hp0, hp1, smallTet_points]; exact eq_of_sq (hdist_sq_MN.trans hq01.symm))
    (by rw [hp0, hp2, smallTet_points]; exact eq_of_sq (hdist_sq_MP.trans hq02.symm))
    (by rw [hp0, hp3, smallTet_points]; exact eq_of_sq (hdist_sq_MC.trans hq03.symm))
    (by rw [hp1, hp2, smallTet_points]; exact eq_of_sq (hdist_sq_NP.trans hq12.symm))
    (by rw [hp1, hp3, smallTet_points]; exact eq_of_sq (hdist_sq_NC.trans hq13.symm))
    (by rw [hp2, hp3, smallTet_points]; exact eq_of_sq (hdist_sq_PC.trans hq23.symm))
  obtain ⟨f, hf⟩ := EuclideanGeometry.exists_affineIsometryEquiv_of_dist_eq _ _ hdist
  refine ⟨f, ?_⟩
  ext i : 1
  exact hf i

private structure SmallPairData (n : ℕ) (hn2 : 2 ≤ n) (hn5 : n ≤ 5) (k : ℕ) where
  fEven : Vec3 ≃ᵃⁱ[ℝ] Vec3
  σEven : Fin 4 ≃ Fin 4
  fOdd : Vec3 ≃ᵃⁱ[ℝ] Vec3
  σOdd : Fin 4 ≃ Fin 4
  evenTet : Tet
  oddTet : Tet
  nextTet : Tet
  even_eq : evenTet = (mapTet (smallTet n hn2 hn5
    (div_pos one_pos (pow_pos (by positivity : (0 : ℝ) < n) k))) fEven).reindex σEven
  odd_eq : oddTet = (mapTet (smallIntermediateTet n hn2 hn5
    (div_pos one_pos (pow_pos (by positivity : (0 : ℝ) < n) k))) fOdd).reindex σOdd
  step_even : IsLEChild n hn2 evenTet oddTet
  step_odd : IsLEChild n hn2 oddTet nextTet
  step_even_uniq : 3 ≤ n → IsUniqueLEChild n hn2 evenTet oddTet
  step_odd_uniq : 3 ≤ n → IsUniqueLEChild n hn2 oddTet nextTet
  next_f : Vec3 ≃ᵃⁱ[ℝ] Vec3
  next_σ : Fin 4 ≃ Fin 4
  next_eq : nextTet = (mapTet (smallTet n hn2 hn5
    (div_pos one_pos (pow_pos (by positivity : (0 : ℝ) < n) (k + 1)))) next_f).reindex next_σ

private lemma ak_pos (n k : ℕ) (hn2 : 2 ≤ n) : 0 < (1 : ℝ) / (n : ℝ) ^ k :=
  div_pos one_pos (pow_pos (by positivity : (0 : ℝ) < n) k)

private lemma ak_le_one (n k : ℕ) (hn2 : 2 ≤ n) : (1 : ℝ) / (n : ℝ) ^ k ≤ 1 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  exact div_le_one_of_le₀ (one_le_pow₀ hn1) (by positivity)

private noncomputable def buildSmallPair {n : ℕ} (hn2 : 2 ≤ n) (hn5 : n ≤ 5) (k : ℕ)
    (f : Vec3 ≃ᵃⁱ[ℝ] Vec3) (σ : Fin 4 ≃ Fin 4) : SmallPairData n hn2 hn5 k := by
  classical
  let ak : ℝ := 1 / (n : ℝ) ^ k
  have hak : 0 < ak := ak_pos n k hn2
  have hak1 : ak ≤ 1 := ak_le_one n k hn2
  let E := smallTet n hn2 hn5 hak
  let U := smallIntermediateTet n hn2 hn5 hak
  let hBD := smallIntermediateTet_edge_BD hn2 hn5 hak
  let V := edgeNSectionChild U n hn2 (smallTetPoints n ak 1) (smallTetPoints n ak 3)
    hBD ⟨n - 2, by omega⟩
  have hEU : IsLEChild n hn2 E U :=
    ⟨smallTetPoints n ak 0, smallTetPoints n ak 3, smallTet_edge_AD n hn2 hn5 hak,
      (smallTet_isUniqueLongestEdge_AD hn2 hn5 hak).1,
      mem_edgeNSection_iff.mpr ⟨⟨n - 1, by omega⟩, rfl⟩⟩
  have hUV : IsLEChild n hn2 U V := by
    have hmax := smallIntermediateTet_maxEdgeLength hn2 hn5 hak hak1
    obtain ⟨_, _, _, _, hBDsq, _⟩ := smallIntermediateTet_edge_dist_sq hn2 hn5 hak
    have hlong : IsLongestEdge U s(smallTetPoints n ak 1, smallTetPoints n ak 3) := by
      refine ⟨hBD, ?_⟩
      dsimp only [U]
      rw [edgeLength_mk, hmax, ← Real.sqrt_sq dist_nonneg, hBDsq]
    exact ⟨smallTetPoints n ak 1, smallTetPoints n ak 3, hBD, hlong,
      mem_edgeNSection_iff.mpr ⟨⟨n - 2, by omega⟩, rfl⟩⟩
  let g := (smallTet_twoStep_congruence hn2 hn5 hak).choose
  have hg : mapTet (V.reindex (Equiv.swap 0 2)) g =
      smallTet n hn2 hn5 (div_pos hak (by positivity : (0 : ℝ) < n)) :=
    (smallTet_twoStep_congruence hn2 hn5 hak).choose_spec
  have hE1_eq : smallTet n hn2 hn5 (div_pos hak (by positivity : (0 : ℝ) < n)) =
      smallTet n hn2 hn5 (ak_pos n (k + 1) hn2) := by
    have har : ak / n = 1 / (n : ℝ) ^ (k + 1) := by simp [ak, pow_succ]; ring
    ext i : 1; simp [smallTet, har]
  have hV_eq : V = (mapTet (smallTet n hn2 hn5 (ak_pos n (k + 1) hn2)) g.symm).reindex
      (Equiv.swap 0 2) := by
    have h1 : V.reindex (Equiv.swap 0 2) =
        mapTet (smallTet n hn2 hn5 (ak_pos n (k + 1) hn2)) g.symm := by
      dsimp only [V, U] at hg ⊢
      rw [← hE1_eq, ← hg]
      ext i : 1; simp
    calc
      V = (V.reindex (Equiv.swap 0 2)).reindex (Equiv.swap 0 2) := by
        ext i : 1; simp [Affine.Simplex.reindex_points]
      _ = _ := by rw [h1]
  have hpair : ∃ (σ1 σ2 : Fin 4 ≃ Fin 4),
      IsLEChild n hn2 ((mapTet E f).reindex σ) ((mapTet U f).reindex σ1) ∧
      IsLEChild n hn2 ((mapTet U f).reindex σ1) ((mapTet V f).reindex σ2) ∧
      (3 ≤ n →
        IsUniqueLEChild n hn2 ((mapTet E f).reindex σ) ((mapTet U f).reindex σ1) ∧
        IsUniqueLEChild n hn2 ((mapTet U f).reindex σ1) ((mapTet V f).reindex σ2)) := by
    by_cases hn3 : 3 ≤ n
    · have hEUu : IsUniqueLEChild n hn2 E U :=
        ⟨smallTetPoints n ak 0, smallTetPoints n ak 3, smallTet_edge_AD n hn2 hn5 hak,
          smallTet_isUniqueLongestEdge_AD hn2 hn5 hak,
          mem_edgeNSection_iff.mpr ⟨⟨n - 1, by omega⟩, rfl⟩⟩
      have hUVu : IsUniqueLEChild n hn2 U V :=
        ⟨smallTetPoints n ak 1, smallTetPoints n ak 3, hBD,
          smallIntermediateTet_isUniqueLongestEdge_BD hn3 hn5 hak hak1,
          mem_edgeNSection_iff.mpr ⟨⟨n - 2, by omega⟩, rfl⟩⟩
      obtain ⟨σ1, h1⟩ := isUniqueLEChild_reindex_exists σ (isUniqueLEChild_mapTet f hEUu)
      obtain ⟨σ2, h2⟩ := isUniqueLEChild_reindex_exists σ1 (isUniqueLEChild_mapTet f hUVu)
      exact ⟨σ1, σ2, h1.isLEChild, h2.isLEChild, fun _ ↦ ⟨h1, h2⟩⟩
    · obtain ⟨σ1, h1⟩ := isLEChild_reindex_exists σ (isLEChild_mapTet f hEU)
      obtain ⟨σ2, h2⟩ := isLEChild_reindex_exists σ1 (isLEChild_mapTet f hUV)
      exact ⟨σ1, σ2, h1, h2, fun h ↦ absurd h hn3⟩
  let σ1 := hpair.choose
  let σ2 := hpair.choose_spec.choose
  have hspec := hpair.choose_spec.choose_spec
  let nextf : Vec3 ≃ᵃⁱ[ℝ] Vec3 := g.symm.trans f
  let nextσ : Fin 4 ≃ Fin 4 := (Equiv.swap 0 2).trans σ2
  have hnext : (mapTet V f).reindex σ2 =
      (mapTet (smallTet n hn2 hn5 (ak_pos n (k + 1) hn2)) nextf).reindex nextσ := by
    rw [hV_eq, mapTet_reindex]
    ext i : 1
    simp [Affine.Simplex.reindex_points, nextf, nextσ, mapTet_points]
  exact
    { fEven := f, σEven := σ, fOdd := f, σOdd := σ1,
      evenTet := (mapTet E f).reindex σ, oddTet := (mapTet U f).reindex σ1,
      nextTet := (mapTet V f).reindex σ2, even_eq := rfl, odd_eq := rfl,
      step_even := hspec.1, step_odd := hspec.2.1,
      step_even_uniq := fun h ↦ (hspec.2.2 h).1, step_odd_uniq := fun h ↦ (hspec.2.2 h).2,
      next_f := nextf, next_σ := nextσ, next_eq := hnext }

private noncomputable def smallPairSeq (n : ℕ) (hn2 : 2 ≤ n) (hn5 : n ≤ 5) :
    (k : ℕ) → SmallPairData n hn2 hn5 k
  | 0 => buildSmallPair hn2 hn5 0 (AffineIsometryEquiv.refl ℝ Vec3) (Equiv.refl (Fin 4))
  | k + 1 =>
    let prev := smallPairSeq n hn2 hn5 k
    buildSmallPair hn2 hn5 (k + 1) prev.next_f prev.next_σ

private lemma smallPairSeq_next_eq_even (n : ℕ) (hn2 : 2 ≤ n) (hn5 : n ≤ 5) (k : ℕ) :
    (smallPairSeq n hn2 hn5 k).nextTet = (smallPairSeq n hn2 hn5 (k + 1)).evenTet := by
  rw [(smallPairSeq n hn2 hn5 k).next_eq, (smallPairSeq n hn2 hn5 (k + 1)).even_eq]; rfl

/-- Concrete infinite longest-edge `n`-section descendant sequence starting from `E_n(1)` for any
`2 ≤ n ≤ 5`. -/
noncomputable def smallDescendantSeq (n : ℕ) (hn2 : 2 ≤ n) (hn5 : n ≤ 5) (m : ℕ) : Tet :=
  if m % 2 = 0 then (smallPairSeq n hn2 hn5 (m / 2)).evenTet
  else (smallPairSeq n hn2 hn5 (m / 2)).oddTet

private lemma smallPairSeq_congr {n : ℕ} (hn2 : 2 ≤ n) (hn5 : n ≤ 5) {k₁ k₂ : ℕ} (h : k₁ = k₂) :
    (smallPairSeq n hn2 hn5 k₁).evenTet = (smallPairSeq n hn2 hn5 k₂).evenTet ∧
    (smallPairSeq n hn2 hn5 k₁).oddTet = (smallPairSeq n hn2 hn5 k₂).oddTet := by
  subst h; exact ⟨rfl, rfl⟩

private lemma smallDescendantSeq_even (n : ℕ) (hn2 : 2 ≤ n) (hn5 : n ≤ 5) (k : ℕ) :
    smallDescendantSeq n hn2 hn5 (2 * k) = (smallPairSeq n hn2 hn5 k).evenTet := by
  simp only [smallDescendantSeq, Nat.mul_mod_right, ↓reduceIte]
  exact (smallPairSeq_congr hn2 hn5 (by omega)).1

private lemma smallDescendantSeq_odd (n : ℕ) (hn2 : 2 ≤ n) (hn5 : n ≤ 5) (k : ℕ) :
    smallDescendantSeq n hn2 hn5 (2 * k + 1) = (smallPairSeq n hn2 hn5 k).oddTet := by
  have hmod : ¬ (2 * k + 1) % 2 = 0 := by omega
  simp only [smallDescendantSeq, hmod, ↓reduceIte]
  exact (smallPairSeq_congr hn2 hn5 (by omega)).2

theorem smallDescendantSeq_even_congr (n : ℕ) (hn2 : 2 ≤ n) (hn5 : n ≤ 5) (k : ℕ) :
    ∃ (f : Vec3 ≃ᵃⁱ[ℝ] Vec3) (σ : Fin 4 ≃ Fin 4),
      smallDescendantSeq n hn2 hn5 (2 * k) =
        (mapTet (smallTet n hn2 hn5
          (div_pos one_pos (pow_pos (by positivity : (0 : ℝ) < n) k))) f).reindex σ := by
  rw [smallDescendantSeq_even]
  exact ⟨_, _, (smallPairSeq n hn2 hn5 k).even_eq⟩

theorem smallDescendantSeq_odd_congr (n : ℕ) (hn2 : 2 ≤ n) (hn5 : n ≤ 5) (k : ℕ) :
    ∃ (f : Vec3 ≃ᵃⁱ[ℝ] Vec3) (σ : Fin 4 ≃ Fin 4),
      smallDescendantSeq n hn2 hn5 (2 * k + 1) =
        (mapTet (smallIntermediateTet n hn2 hn5
          (div_pos one_pos (pow_pos (by positivity : (0 : ℝ) < n) k))) f).reindex σ := by
  rw [smallDescendantSeq_odd]
  exact ⟨_, _, (smallPairSeq n hn2 hn5 k).odd_eq⟩

theorem smallDescendantSeq_isLE (n : ℕ) (hn2 : 2 ≤ n) (hn5 : n ≤ 5) :
    IsLEDescendantSeq n hn2 (smallDescendantSeq n hn2 hn5) := by
  intro m
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · rw [smallDescendantSeq_even, smallDescendantSeq_odd]
    exact (smallPairSeq n hn2 hn5 k).step_even
  · rw [smallDescendantSeq_odd, show 2 * k + 1 + 1 = 2 * (k + 1) by omega,
      smallDescendantSeq_even, ← smallPairSeq_next_eq_even]
    exact (smallPairSeq n hn2 hn5 k).step_odd

theorem smallDescendantSeq_isUniqueLE {n : ℕ} (hn3 : 3 ≤ n) (hn5 : n ≤ 5) :
    IsUniqueLEDescendantSeq n (by omega) (smallDescendantSeq n (by omega) hn5) := by
  intro m
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · rw [smallDescendantSeq_even, smallDescendantSeq_odd]
    exact (smallPairSeq n (by omega) hn5 k).step_even_uniq hn3
  · rw [smallDescendantSeq_odd, show 2 * k + 1 + 1 = 2 * (k + 1) by omega,
      smallDescendantSeq_even, ← smallPairSeq_next_eq_even]
    exact (smallPairSeq n (by omega) hn5 k).step_odd_uniq hn3

theorem smallDescendantSeq_two_equal_longest_odd (k : ℕ) :
    let T := smallDescendantSeq 2 (by decide) (by decide) (2 * k + 1)
    ∃ e₁ e₂ : Sym2 Vec3,
      e₁ ≠ e₂ ∧ IsLongestEdge T e₁ ∧ IsLongestEdge T e₂ ∧ edgeLength e₁ = edgeLength e₂ := by
  intro T
  obtain ⟨f, σ, hT⟩ := smallDescendantSeq_odd_congr 2 (by decide) (by decide) k
  obtain ⟨hBD, hCD, hne⟩ := smallIntermediateTet_bisection_longestEdges
    (ak_pos 2 k (by decide)) (ak_le_one 2 k (by decide))
  let e₁ := Sym2.map f
    s(smallTetPoints 2 (1 / (2 : ℝ) ^ k) 1, smallTetPoints 2 (1 / (2 : ℝ) ^ k) 3)
  let e₂ := Sym2.map f
    s(smallTetPoints 2 (1 / (2 : ℝ) ^ k) 2, smallTetPoints 2 (1 / (2 : ℝ) ^ k) 3)
  refine ⟨e₁, e₂, ?_, ?_, ?_, ?_⟩
  · intro heq; apply hne
    have hf : Function.Injective (Sym2.map f) := by
      intro x y hxy
      induction x using Sym2.ind with
      | _ a b =>
        induction y using Sym2.ind with
        | _ c d =>
          simp only [Sym2.map_mk, Sym2.eq_iff, f.injective.eq_iff] at hxy ⊢; exact hxy
    exact hf heq
  · dsimp only [T]; rw [hT, reindexTet_isLongestEdge]; exact (mapTet_isLongestEdge _ f).mpr hBD
  · dsimp only [T]; rw [hT, reindexTet_isLongestEdge]; exact (mapTet_isLongestEdge _ f).mpr hCD
  · simp only [e₁, e₂, Sym2.map_mk, edgeLength_mk, f.dist_map]
    exact hBD.2.trans hCD.2.symm

/-! ### 4. Bisection Recovery (Subsection 4.1), Normalized Volume (4.2), and Edge Ratio (7) -/

/-- Exact coordinate and midpoint recovery for `n = 2` (Subsection 4.1). -/
theorem smallTet_two_coords {a : ℝ} (ha : 0 < a) :
    smallTetPoints 2 a 0 = mkVec3 0 0 a ∧
    smallTetPoints 2 a 1 = mkVec3 0 0 0 ∧
    smallTetPoints 2 a 2 = mkVec3 (Real.sqrt a) 0 0 ∧
    smallTetPoints 2 a 3 = mkVec3 (Real.sqrt a / 2) (Real.sqrt (7 * a) / 2) 0 ∧
    subdivPoint (smallTetPoints 2 a 0) (smallTetPoints 2 a 3) 2 (2 - 1) =
      midpoint ℝ (smallTetPoints 2 a 0) (smallTetPoints 2 a 3) ∧
    subdivPoint (smallTetPoints 2 a 1) (smallTetPoints 2 a 3) 2 (2 - 1) =
      midpoint ℝ (smallTetPoints 2 a 1) (smallTetPoints 2 a 3) ∧
    subdivPoint (smallTetPoints 2 a 1) (smallTetPoints 2 a 3) 2 (2 - 2) =
      smallTetPoints 2 a 1 := by
  have hy : Real.sqrt (deltaSmall 2 * a) = Real.sqrt (7 * a) / 2 := by
    rw [deltaSmall_two, show (7 / 4 : ℝ) * a = (7 * a) / (2 ^ 2 : ℝ) by ring,
      Real.sqrt_div (by positivity), Real.sqrt_sq (by norm_num)]
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · rw [smallTetPoints_three, hy]; apply vec3_ext <;> simp; ring
  · simp [subdivPoint_def, AffineMap.lineMap_apply_module, midpoint_eq_smul_add]; norm_num
  · simp [subdivPoint_def, AffineMap.lineMap_apply_module, midpoint_eq_smul_add]
  · simp

private lemma mem_vectorSpan_tet (T : Tet) (v : Vec3) :
    v ∈ vectorSpan ℝ (Set.range T.points) := by
  obtain ⟨α, hα⟩ := T.coordLinear_bijective.surjective v
  rw [← hα]
  change (∑ i : Fin 3, α i • (T.points i.succ -ᵥ T.points 0)) ∈ vectorSpan ℝ (Set.range T.points)
  exact Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ _ (vsub_mem_vectorSpan ℝ ⟨i.succ, rfl⟩ ⟨0, rfl⟩)

private lemma inner_vsub_eq_of_values {T : Tet} (v : Vec3) (val : Fin 4 → ℝ)
    (hval : ∀ i : Fin 4, ⟪v, T.points i⟫ = val i) (j k : Fin 4) :
    ⟪v, T.points j -ᵥ T.points k⟫ = val j - val k := by
  rw [vsub_eq_sub, inner_sub_right, hval j, hval k]

private theorem smallTet_barycentricGrad_zero {n : ℕ} (hn2 : 2 ≤ n) (hn5 : n ≤ 5)
    {a : ℝ} (ha : 0 < a) :
    (smallTet n hn2 hn5 ha).barycentricGrad 0 = mkVec3 0 0 (1 / a) := by
  symm
  refine (smallTet n hn2 hn5 ha).barycentricGrad_eq_of_inner_vsub 0 (mem_vectorSpan_tet _ _) ?_
  have hval : ∀ i : Fin 4,
      ⟪mkVec3 0 0 (1 / a), (smallTet n hn2 hn5 ha).points i⟫ = ![1, 0, 0, 0] i := by
    refine fin4_cases ?_ ?_ ?_ ?_
    · simp [smallTet_points, smallTetPoints, inv_mul_cancel₀ ha.ne']
    · simp [smallTet_points, smallTetPoints]
    · simp [smallTet_points, smallTetPoints]
    · simp [smallTet_points, smallTetPoints]
  intro j k
  rw [inner_vsub_eq_of_values _ _ hval]
  fin_cases j <;> fin_cases k <;> norm_num

theorem smallTet_height_zero {n : ℕ} (hn2 : 2 ≤ n) (hn5 : n ≤ 5) {a : ℝ} (ha : 0 < a) :
    (smallTet n hn2 hn5 ha).height 0 = a := by
  have hnorm := (smallTet n hn2 hn5 ha).norm_barycentricGrad 0
  rw [smallTet_barycentricGrad_zero hn2 hn5 ha] at hnorm
  have hlen : ‖mkVec3 0 0 (1 / a)‖ = 1 / a := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_mkVec3, zero_pow two_ne_zero, zero_add, zero_add,
      Real.sqrt_sq (by positivity : 0 ≤ 1 / a)]
  rw [hlen, one_div] at hnorm
  exact inv_injective hnorm.symm

/-- For `E_2(a)`, the altitude opposite `A` (`height 0`) equals `a` and Horst's quotient
satisfies `q(E_2(a)) ≥ √((2 + a) / a)`. -/
theorem smallTet_two_height_bcd {a : ℝ} (ha : 0 < a) :
    (smallTet 2 (by decide) (by decide) ha).height 0 = a ∧
      Real.sqrt ((2 + a) / a) ≤ horstQuotient (smallTet 2 (by decide) (by decide) ha) := by
  have hh : (smallTet 2 (by decide) (by decide) ha).height 0 = a :=
    smallTet_height_zero (by decide) (by decide) ha
  refine ⟨hh, ?_⟩
  have hle := le_horstQuotient_of_height (smallTet 2 (by decide) (by decide) ha) 0
  rw [hh, smallTet_maxEdgeLength (by decide) (by decide) ha] at hle
  have heq : Real.sqrt ((2 : ℕ) * a + a ^ 2) / a = Real.sqrt ((2 + a) / a) := by
    rw [show Real.sqrt ((2 : ℕ) * a + a ^ 2) / a =
          Real.sqrt ((2 : ℕ) * a + a ^ 2) / Real.sqrt (a ^ 2) by rw [Real.sqrt_sq ha.le],
      ← Real.sqrt_div (by positivity : 0 ≤ (2 : ℕ) * a + a ^ 2)]
    congr 1; push_cast; field_simp [ha.ne']
  rwa [heq] at hle

/-- Divergence of Horst's quotient `q(E_2(a_0 2^{-k})) → ∞` along even descendants. -/
theorem tendsto_horstQuotient_smallTet_two {a₀ : ℝ} (ha₀ : 0 < a₀) :
    Tendsto
      (fun k : ℕ ↦
        horstQuotient (smallTet 2 (by decide) (by decide)
          (div_pos ha₀ (pow_pos (by norm_num : (0 : ℝ) < 2) k))))
      atTop atTop := by
  have hpow : Tendsto (fun k : ℕ ↦ Real.sqrt (2 / a₀) * (Real.sqrt 2) ^ k) atTop atTop :=
    Tendsto.const_mul_atTop (Real.sqrt_pos.mpr (by positivity))
      (tendsto_pow_atTop_atTop_of_one_lt (by
        rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)))
  refine tendsto_atTop_mono (fun k ↦ ?_) hpow
  have hak : 0 < a₀ / (2 : ℝ) ^ k := div_pos ha₀ (pow_pos (by norm_num : (0 : ℝ) < 2) k)
  have h1 : Real.sqrt (2 / a₀) * (Real.sqrt 2) ^ k ≤
      Real.sqrt ((2 + a₀ / (2 : ℝ) ^ k) / (a₀ / (2 : ℝ) ^ k)) := by
    rw [sqrt_pow_nat (by norm_num : (0 : ℝ) ≤ 2) k, ← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    have hmul : 2 / a₀ * (2 : ℝ) ^ k = 2 / (a₀ / (2 : ℝ) ^ k) := by field_simp [ha₀.ne']
    rw [hmul]
    exact div_le_div_of_nonneg_right (by linarith) hak.le
  exact h1.trans (smallTet_two_height_bcd hak).2

/-- Convergence to zero of the maximal diameter `h_{E_2(a_0 2^{-k})} → 0`. -/
theorem tendsto_maxEdgeLength_smallTet_two {a₀ : ℝ} (ha₀ : 0 < a₀) :
    Tendsto
      (fun k : ℕ ↦
        (smallTet 2 (by decide) (by decide)
          (div_pos ha₀ (pow_pos (by norm_num : (0 : ℝ) < 2) k))).maxEdgeLength)
      atTop (nhds 0) := by
  have ha_lim : Tendsto (fun k : ℕ ↦ a₀ / (2 : ℝ) ^ k) atTop (nhds 0) := by
    simpa [div_eq_mul_inv, one_div] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul a₀
  have hrad0 : Tendsto (fun k : ℕ ↦ 2 * (a₀ / (2 : ℝ) ^ k) + (a₀ / (2 : ℝ) ^ k) ^ 2)
      atTop (nhds 0) := by
    convert (ha_lim.const_mul 2).add (ha_lim.pow 2) using 1; norm_num
  have hlim : Tendsto (fun k : ℕ ↦
      Real.sqrt (2 * (a₀ / (2 : ℝ) ^ k) + (a₀ / (2 : ℝ) ^ k) ^ 2)) atTop (nhds 0) := by
    convert Real.continuous_sqrt.continuousAt.tendsto.comp hrad0 using 1
    · rfl
    · congr 1; exact Real.sqrt_zero.symm
  refine hlim.congr fun k ↦ ?_
  rw [smallTet_maxEdgeLength (by decide) (by decide)
    (div_pos ha₀ (pow_pos (by norm_num : (0 : ℝ) < 2) k))]
  norm_num

/-- Normalized volume formula (`eq:smallvol`) for `E_n(a)`. -/
theorem smallTet_normalizedVolume {n : ℕ} (hn2 : 2 ≤ n) (hn5 : n ≤ 5) {a : ℝ} (ha : 0 < a) :
    normalizedVolume (smallTet n hn2 hn5 ha) =
      Real.sqrt (deltaSmall n) / 6 * Real.sqrt a / ((n : ℝ) + a) ^ ((3 : ℝ) / 2) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  rw [normalizedVolume_def, smallTet_volume, smallTet_maxEdgeLength hn2 hn5 ha]
  have hmax : Real.sqrt ((n : ℝ) * a + a ^ 2) = Real.sqrt a * Real.sqrt ((n : ℝ) + a) := by
    rw [show (n : ℝ) * a + a ^ 2 = a * ((n : ℝ) + a) by ring, Real.sqrt_mul ha.le]
  have hrpow : Real.sqrt ((n : ℝ) + a) ^ 3 = ((n : ℝ) + a) ^ ((3 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hsqa : Real.sqrt a ^ 3 = a * Real.sqrt a := by rw [pow_succ, Real.sq_sqrt ha.le]
  rw [hmax, mul_pow, hsqa, hrpow]
  have hsqa_ne : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  have hrpow_ne : ((n : ℝ) + a) ^ ((3 : ℝ) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos (by positivity) _).ne'
  calc
    Real.sqrt (deltaSmall n) / 6 * a ^ 2 / (a * Real.sqrt a * ((n : ℝ) + a) ^ ((3 : ℝ) / 2))
      = Real.sqrt (deltaSmall n) / 6 * (a / Real.sqrt a) / ((n : ℝ) + a) ^ ((3 : ℝ) / 2) := by
          field_simp [ha.ne', hsqa_ne, hrpow_ne]
    _ = Real.sqrt (deltaSmall n) / 6 * Real.sqrt a / ((n : ℝ) + a) ^ ((3 : ℝ) / 2) := by
          rw [show a / Real.sqrt a = Real.sqrt a from by
            field_simp [hsqa_ne]; exact (Real.sq_sqrt ha.le).symm]

private lemma reindexTet_normalizedVolume (T : Tet) (σ : Fin 4 ≃ Fin 4) :
    normalizedVolume (T.reindex σ) = normalizedVolume T := by
  simp [normalizedVolume_def, Affine.Simplex.volume_reindex, reindexTet_maxEdgeLength]

private lemma tendsto_one_div_pow_zero {n : ℕ} (hn2 : 2 ≤ n) :
    Tendsto (fun k : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ k) atTop (nhds 0) := by
  have hlt : (1 : ℝ) / n < 1 := by
    rw [div_lt_one (by positivity)]; exact_mod_cast (by omega : 1 < n)
  simpa [one_div, inv_pow] using
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ 1 / n) hlt

theorem tendsto_normalizedVolume_smallDescendantSeq {n : ℕ} (hn2 : 2 ≤ n) (hn5 : n ≤ 5) :
    Tendsto (fun k : ℕ ↦ normalizedVolume (smallDescendantSeq n hn2 hn5 (2 * k)))
      atTop (nhds 0) := by
  have ha_lim := tendsto_one_div_pow_zero hn2
  have hnum : Tendsto (fun k : ℕ ↦ Real.sqrt (deltaSmall n) / 6 *
      Real.sqrt (1 / (n : ℝ) ^ k)) atTop (nhds 0) := by
    simpa [Real.sqrt_zero, mul_zero] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp ha_lim).const_mul
        (Real.sqrt (deltaSmall n) / 6)
  have hden_base : Tendsto (fun k : ℕ ↦ (n : ℝ) + 1 / (n : ℝ) ^ k) atTop (nhds (n : ℝ)) := by
    simpa [add_zero] using tendsto_const_nhds.add ha_lim
  have hden : Tendsto (fun k : ℕ ↦ ((n : ℝ) + 1 / (n : ℝ) ^ k) ^ ((3 : ℝ) / 2))
      atTop (nhds ((n : ℝ) ^ ((3 : ℝ) / 2))) :=
    (ContinuousAt.rpow_const continuousAt_id (Or.inl (by positivity : (n : ℝ) ≠ 0))).tendsto.comp
      hden_base
  have hdiv : Tendsto (fun k : ℕ ↦ Real.sqrt (deltaSmall n) / 6 * Real.sqrt (1 / (n : ℝ) ^ k) /
      ((n : ℝ) + 1 / (n : ℝ) ^ k) ^ ((3 : ℝ) / 2)) atTop
      (nhds (0 / (n : ℝ) ^ ((3 : ℝ) / 2))) :=
    hnum.div hden (Real.rpow_pos_of_pos (by positivity) _).ne'
  rw [zero_div] at hdiv
  refine hdiv.congr fun k ↦ ?_
  obtain ⟨f, σ, hk⟩ := smallDescendantSeq_even_congr n hn2 hn5 k
  rw [hk, reindexTet_normalizedVolume, mapTet_normalizedVolume,
    smallTet_normalizedVolume hn2 hn5 (ak_pos n k hn2)]

/-- Temporary edge-preservation ratio for `0 < a ≤ 1`:
`h_{U_n(a)} / h_{E_n(a)} = √(n / (n + a))` (Section 7). -/
theorem small_tempEdgeRatio_eq {n : ℕ} (hn2 : 2 ≤ n) (hn5 : n ≤ 5) {a : ℝ} (ha : 0 < a)
    (ha1 : a ≤ 1) :
    (smallIntermediateTet n hn2 hn5 ha).maxEdgeLength / (smallTet n hn2 hn5 ha).maxEdgeLength =
      Real.sqrt ((n : ℝ) / ((n : ℝ) + a)) := by
  rw [smallIntermediateTet_maxEdgeLength hn2 hn5 ha ha1, smallTet_maxEdgeLength hn2 hn5 ha,
    ← Real.sqrt_div (by positivity)]
  congr 1; field_simp [ha.ne']

/-- Asymptotic temporary edge-preservation ratio `h_{U_n(a)} / h_{E_n(a)} → 1` as `a → 0⁺`. -/
theorem small_tempEdgeRatio_tendsto (n : ℕ) (hn2 : 2 ≤ n) (hn5 : n ≤ 5) :
    Tendsto
      (fun a : ℝ ↦
        if ha : 0 < a then
          (smallIntermediateTet n hn2 hn5 ha).maxEdgeLength /
            (smallTet n hn2 hn5 ha).maxEdgeLength
        else 0)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  have hden : Tendsto (fun a : ℝ ↦ (n : ℝ) + a) (nhds 0) (nhds ((n : ℝ) + 0)) :=
    (tendsto_const_nhds (x := (n : ℝ))).add tendsto_id
  rw [add_zero] at hden
  have hq : Tendsto (fun a : ℝ ↦ (n : ℝ) / ((n : ℝ) + a)) (nhds 0) (nhds ((n : ℝ) / (n : ℝ))) :=
    (tendsto_const_nhds (x := (n : ℝ))).div hden hn_ne
  rw [div_self hn_ne] at hq
  have hlim : Tendsto (fun a : ℝ ↦ Real.sqrt ((n : ℝ) / ((n : ℝ) + a)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    convert (Real.continuous_sqrt.continuousAt.tendsto.comp hq).mono_left nhdsWithin_le_nhds
      using 1
    · rfl
    · congr 1; exact Real.sqrt_one.symm
  refine hlim.congr' ?_
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with a ha
  rw [dite_eq_left ha.1, small_tempEdgeRatio_eq hn2 hn5 ha.1 ha.2]

/-! ### 5. Angle Degeneration and Failure of All Regularity Criteria (Subsection 4.3) -/

private theorem smallTet_barycentricGrad_one {n : ℕ} (hn2 : 2 ≤ n) (hn5 : n ≤ 5)
    {a : ℝ} (ha : 0 < a) :
    (smallTet n hn2 hn5 ha).barycentricGrad 1 =
      mkVec3 (-1 / Real.sqrt a)
        (((n : ℝ) - 3) / (2 * Real.sqrt (deltaSmall n * a))) (-1 / a) := by
  symm
  refine (smallTet n hn2 hn5 ha).barycentricGrad_eq_of_inner_vsub 1 (mem_vectorSpan_tet _ _) ?_
  have hΔ : 0 < deltaSmall n := deltaSmall_pos hn2 hn5
  have hsqa : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  have hsqΔ : Real.sqrt (deltaSmall n * a) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos hΔ ha)).ne'
  set v := mkVec3 (-1 / Real.sqrt a) (((n : ℝ) - 3) / (2 * Real.sqrt (deltaSmall n * a))) (-1 / a)
  have hval : ∀ i : Fin 4, ⟪v, (smallTet n hn2 hn5 ha).points i⟫ = ![-1, 0, -1, -1] i := by
    refine fin4_cases ?_ ?_ ?_ ?_
    · simp only [Matrix.cons_val_zero, smallTet_points, smallTetPoints_zero, v, inner_mkVec3,
        mul_zero, zero_add]; field_simp [ha.ne']
    · simp [v, smallTetPoints]
    · simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, smallTet_points,
        smallTetPoints_two, v, inner_mkVec3, mul_zero, add_zero]; field_simp [hsqa]
    · simp only [Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons, smallTet_points,
        smallTetPoints_three, v, inner_mkVec3, mul_zero, add_zero]; field_simp [hsqa, hsqΔ]; ring
  intro j k
  rw [inner_vsub_eq_of_values _ _ hval]
  fin_cases j <;> fin_cases k <;> norm_num

/-- Explicit interior dihedral angle `eq:smallangle` at edge `CD` of `E_n(a)`. -/
theorem smallTet_dihedralAngle_CD {n : ℕ} (hn2 : 2 ≤ n) (hn5 : n ≤ 5) {a : ℝ} (ha : 0 < a) :
    (smallTet n hn2 hn5 ha).dihedralAngle 0 1 =
      Real.arctan (Real.sqrt (2 * a / deltaSmall n)) := by
  have hΔ : 0 < deltaSmall n := deltaSmall_pos hn2 hn5
  have hcos := (smallTet n hn2 hn5 ha).cos_dihedralAngle 0 1
  rw [smallTet_barycentricGrad_zero hn2 hn5 ha, smallTet_barycentricGrad_one hn2 hn5 ha] at hcos
  have hinner :
      -⟪mkVec3 0 0 (1 / a),
        mkVec3 (-1 / Real.sqrt a) (((n : ℝ) - 3) / (2 * Real.sqrt (deltaSmall n * a)))
          (-1 / a)⟫ = 1 / a ^ 2 := by
    simp only [inner_mkVec3, zero_mul, zero_add]; ring
  have hnorm0 : ‖mkVec3 0 0 (1 / a)‖ = 1 / a := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_mkVec3, zero_pow two_ne_zero, zero_add, zero_add,
      Real.sqrt_sq (by positivity : 0 ≤ 1 / a)]
  have hnorm1 :
      ‖mkVec3 (-1 / Real.sqrt a) (((n : ℝ) - 3) / (2 * Real.sqrt (deltaSmall n * a)))
          (-1 / a)‖ =
        (1 / a) * Real.sqrt (1 + 2 * a / deltaSmall n) := by
    have hsq :
        ‖mkVec3 (-1 / Real.sqrt a) (((n : ℝ) - 3) / (2 * Real.sqrt (deltaSmall n * a)))
            (-1 / a)‖ ^ 2 =
          ((1 / a) * Real.sqrt (1 + 2 * a / deltaSmall n)) ^ 2 := by
      rw [norm_sq_mkVec3, mul_pow, Real.sq_sqrt (by positivity)]
      have h1 : (-1 / Real.sqrt a) ^ 2 = 1 / a := by rw [div_pow, Real.sq_sqrt ha.le]; norm_num
      have h2 : (((n : ℝ) - 3) / (2 * Real.sqrt (deltaSmall n * a))) ^ 2 =
          ((n : ℝ) - 3) ^ 2 / (4 * (deltaSmall n * a)) := by
        rw [div_pow, mul_pow, Real.sq_sqrt (mul_pos hΔ ha).le]; ring
      rw [h1, h2]
      have hid : 4 * deltaSmall n + ((n : ℝ) - 3) ^ 2 = 8 := by rw [deltaSmall_def]; ring
      field_simp [ha.ne', hΔ.ne']; rw [hid]; ring
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  rw [hinner, hnorm0, hnorm1] at hcos
  have hcos_eq : Real.cos ((smallTet n hn2 hn5 ha).dihedralAngle 0 1) =
      Real.cos (Real.arctan (Real.sqrt (2 * a / deltaSmall n))) := by
    rw [hcos, Real.cos_arctan, Real.sq_sqrt (by positivity : 0 ≤ 2 * a / deltaSmall n)]
    field_simp [ha.ne']
  refine Real.injOn_cos
    ⟨(smallTet n hn2 hn5 ha).dihedralAngle_nonneg 0 1,
      (smallTet n hn2 hn5 ha).dihedralAngle_le_pi 0 1⟩
    ⟨Real.arctan_nonneg.mpr (Real.sqrt_nonneg _),
      (Real.arctan_lt_pi_div_two _).le.trans (by linarith [Real.pi_pos.le])⟩ hcos_eq

theorem tendsto_smallTet_dihedralAngle_CD (n : ℕ) (hn2 : 2 ≤ n) (hn5 : n ≤ 5) :
    Tendsto
      (fun k : ℕ ↦
        (smallTet n hn2 hn5
          (div_pos one_pos (pow_pos (by positivity : (0 : ℝ) < n) k))).dihedralAngle 0 1)
      atTop (nhds 0) := by
  have ha_lim := tendsto_one_div_pow_zero hn2
  have hq : Tendsto (fun k : ℕ ↦ 2 * (1 / (n : ℝ) ^ k) / deltaSmall n)
      atTop (nhds (2 * 0 / deltaSmall n)) :=
    (ha_lim.const_mul 2).div_const (deltaSmall n)
  rw [mul_zero, zero_div] at hq
  have harg : Tendsto (fun k : ℕ ↦ Real.sqrt (2 * (1 / (n : ℝ) ^ k) / deltaSmall n))
      atTop (nhds (Real.sqrt 0)) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp hq
  rw [Real.sqrt_zero] at harg
  have hlim : Tendsto (fun k : ℕ ↦ Real.arctan (Real.sqrt (2 * (1 / (n : ℝ) ^ k) / deltaSmall n)))
      atTop (nhds (Real.arctan 0)) :=
    Real.continuous_arctan.continuousAt.tendsto.comp harg
  rw [Real.arctan_zero] at hlim
  exact hlim.congr fun k ↦ (smallTet_dihedralAngle_CD hn2 hn5 (ak_pos n k hn2)).symm

private theorem smallIntermediateTet_barycentricGrad_one {n : ℕ} (hn2 : 2 ≤ n) (hn5 : n ≤ 5)
    {a : ℝ} (ha : 0 < a) :
    (smallIntermediateTet n hn2 hn5 ha).barycentricGrad 1 =
      mkVec3 0 (1 / Real.sqrt (deltaSmall n * a)) (-((n : ℝ) - 1) / a) := by
  symm
  refine (smallIntermediateTet n hn2 hn5 ha).barycentricGrad_eq_of_inner_vsub 1
    (mem_vectorSpan_tet _ _) ?_
  have hΔ : 0 < deltaSmall n := deltaSmall_pos hn2 hn5
  have hsqΔ : Real.sqrt (deltaSmall n * a) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos hΔ ha)).ne'
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  set v := mkVec3 0 (1 / Real.sqrt (deltaSmall n * a)) (-((n : ℝ) - 1) / a)
  have hvA : ⟪v, smallTetPoints n a 0⟫ = -((n : ℝ) - 1) := by
    simp only [v, smallTetPoints_zero, inner_mkVec3, mul_zero, zero_add]; field_simp [ha.ne']
  have hvD : ⟪v, smallTetPoints n a 3⟫ = 1 := by
    simp [v, smallTetPoints_three]; field_simp [hsqΔ]
  have hval : ∀ i : Fin 4,
      ⟪v, (smallIntermediateTet n hn2 hn5 ha).points i⟫ = ![0, 1, 0, 0] i := by
    refine fin4_cases ?_ ?_ ?_ ?_
    · simp only [Matrix.cons_val_zero, smallIntermediateTet_points_zero, subdivPoint_eq_add,
        inner_add_right, real_inner_smul_right, hvA, hvD, hn1]
      field_simp [hn0]; ring
    · rw [smallIntermediateTet_points_one]; exact hvD
    · simp [v, smallTetPoints]
    · simp [v, smallTetPoints]
  intro j k
  rw [inner_vsub_eq_of_values _ _ hval]
  fin_cases j <;> fin_cases k <;> norm_num

private theorem smallIntermediateTet_barycentricGrad_two {n : ℕ} (hn2 : 2 ≤ n) (hn5 : n ≤ 5)
    {a : ℝ} (ha : 0 < a) :
    (smallIntermediateTet n hn2 hn5 ha).barycentricGrad 2 =
      mkVec3 (-1 / Real.sqrt a)
        (((n : ℝ) - 3) / (2 * Real.sqrt (deltaSmall n * a))) (-1 / a) := by
  symm
  refine (smallIntermediateTet n hn2 hn5 ha).barycentricGrad_eq_of_inner_vsub 2
    (mem_vectorSpan_tet _ _) ?_
  have hΔ : 0 < deltaSmall n := deltaSmall_pos hn2 hn5
  have hsqa : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  have hsqΔ : Real.sqrt (deltaSmall n * a) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos hΔ ha)).ne'
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  set v := mkVec3 (-1 / Real.sqrt a) (((n : ℝ) - 3) / (2 * Real.sqrt (deltaSmall n * a))) (-1 / a)
  have hvA : ⟪v, smallTetPoints n a 0⟫ = -1 := by
    simp only [v, smallTetPoints_zero, inner_mkVec3, mul_zero, zero_add]; field_simp [ha.ne']
  have hvD : ⟪v, smallTetPoints n a 3⟫ = -1 := by
    simp only [v, smallTetPoints_three, inner_mkVec3, mul_zero, add_zero]
    field_simp [hsqa, hsqΔ]; ring
  have hval : ∀ i : Fin 4,
      ⟪v, (smallIntermediateTet n hn2 hn5 ha).points i⟫ = ![-1, -1, 0, -1] i := by
    refine fin4_cases ?_ ?_ ?_ ?_
    · simp only [Matrix.cons_val_zero, smallIntermediateTet_points_zero, subdivPoint_eq_add,
        inner_add_right, real_inner_smul_right, hvA, hvD, hn1]
      field_simp [hn0]; ring
    · rw [smallIntermediateTet_points_one]; exact hvD
    · simp [v, smallTetPoints]
    · simp only [Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons,
        smallIntermediateTet_points_three, smallTetPoints_two, v, inner_mkVec3,
        mul_zero, add_zero]
      field_simp [hsqa]
  intro j k
  rw [inner_vsub_eq_of_values _ _ hval]
  fin_cases j <;> fin_cases k <;> norm_num

/-- Limit `cos (α_{MC}(U_n(a_k))) → -1` along `a_k = n^{-k}`. -/
theorem smallIntermediateTet_cos_dihedralAngle_MC_tendsto (n : ℕ) (hn2 : 2 ≤ n) (hn5 : n ≤ 5) :
    Tendsto
      (fun k : ℕ ↦
        Real.cos ((smallIntermediateTet n hn2 hn5
          (div_pos one_pos (pow_pos (by positivity : (0 : ℝ) < n) k))).dihedralAngle 1 2))
      atTop (nhds (-1)) := by
  have hΔ : 0 < deltaSmall n := deltaSmall_pos hn2 hn5
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have hn2r : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    linarith
  have hcos_eq (a : ℝ) (ha : 0 < a) :
      Real.cos ((smallIntermediateTet n hn2 hn5 ha).dihedralAngle 1 2) =
        -(((n : ℝ) - 3) / (2 * deltaSmall n) * a + ((n : ℝ) - 1)) /
          (Real.sqrt (a / deltaSmall n + ((n : ℝ) - 1) ^ 2) *
            Real.sqrt ((1 + ((n : ℝ) - 3) ^ 2 / (4 * deltaSmall n)) * a + 1)) := by
    rw [Affine.Simplex.cos_dihedralAngle, smallIntermediateTet_barycentricGrad_one hn2 hn5 ha,
      smallIntermediateTet_barycentricGrad_two hn2 hn5 ha]
    set v1 := mkVec3 0 (1 / Real.sqrt (deltaSmall n * a)) (-((n : ℝ) - 1) / a)
    set v2 := mkVec3 (-1 / Real.sqrt a) (((n : ℝ) - 3) / (2 * Real.sqrt (deltaSmall n * a)))
      (-1 / a)
    set w1 := a • v1
    set w2 := a • v2
    have hsc : -⟪v1, v2⟫ / (‖v1‖ * ‖v2‖) = -⟪w1, w2⟫ / (‖w1‖ * ‖w2‖) := by
      dsimp only [w1, w2]
      rw [real_inner_smul_left, real_inner_smul_right, norm_smul, norm_smul,
        Real.norm_of_nonneg ha.le]
      field_simp [ha.ne']
    rw [hsc]
    have hsqa' : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
    have hsqΔ' : Real.sqrt (a * deltaSmall n) ^ 2 = a * deltaSmall n :=
      Real.sq_sqrt (mul_pos ha hΔ).le
    have hw_in : ⟪w1, w2⟫ = ((n : ℝ) - 3) / (2 * deltaSmall n) * a + ((n : ℝ) - 1) := by
      simp only [w1, w2, v1, v2, mkVec3_smul, inner_mkVec3, mul_zero, zero_mul, zero_add]
      field_simp [ha.ne', hΔ.ne', (Real.sqrt_pos.mpr (mul_pos hΔ ha)).ne']
      rw [hsqΔ']; ring
    have hw1_norm : ‖w1‖ = Real.sqrt (a / deltaSmall n + ((n : ℝ) - 1) ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg _)]; congr 1
      simp only [w1, v1, mkVec3_smul, norm_sq_mkVec3, mul_zero, zero_pow two_ne_zero, zero_add]
      field_simp [ha.ne', hΔ.ne', (Real.sqrt_pos.mpr (mul_pos hΔ ha)).ne']
      rw [hsqΔ']; ring
    have hw2_norm : ‖w2‖ = Real.sqrt ((1 + ((n : ℝ) - 3) ^ 2 / (4 * deltaSmall n)) * a + 1) := by
      rw [← Real.sqrt_sq (norm_nonneg _)]; congr 1
      simp only [w2, v2, mkVec3_smul, norm_sq_mkVec3]
      field_simp [ha.ne', hΔ.ne', (Real.sqrt_pos.mpr ha).ne',
        (Real.sqrt_pos.mpr (mul_pos hΔ ha)).ne']
      rw [hsqa', hsqΔ']; ring
    rw [hw_in, hw1_norm, hw2_norm]
  have ha_lim := tendsto_one_div_pow_zero hn2
  have hnum : Tendsto (fun k : ℕ ↦
      -(((n : ℝ) - 3) / (2 * deltaSmall n) * (1 / (n : ℝ) ^ k) + ((n : ℝ) - 1)))
      atTop (nhds (-((n : ℝ) - 1))) := by
    simpa using ((ha_lim.const_mul (((n : ℝ) - 3) / (2 * deltaSmall n))).add_const
      ((n : ℝ) - 1)).neg
  have hden1 : Tendsto (fun k : ℕ ↦
      Real.sqrt ((1 / (n : ℝ) ^ k) / deltaSmall n + ((n : ℝ) - 1) ^ 2))
      atTop (nhds ((n : ℝ) - 1)) := by
    have hrad := (ha_lim.div_const (deltaSmall n)).add_const (((n : ℝ) - 1) ^ 2)
    convert Real.continuous_sqrt.continuousAt.tendsto.comp hrad using 1
    · rfl
    · rw [zero_div, zero_add, Real.sqrt_sq hn1_pos.le]
  have hden2 : Tendsto (fun k : ℕ ↦
      Real.sqrt ((1 + ((n : ℝ) - 3) ^ 2 / (4 * deltaSmall n)) * (1 / (n : ℝ) ^ k) + 1))
      atTop (nhds 1) := by
    have hrad := (ha_lim.const_mul (1 + ((n : ℝ) - 3) ^ 2 / (4 * deltaSmall n))).add_const 1
    convert Real.continuous_sqrt.continuousAt.tendsto.comp hrad using 1
    · rfl
    · rw [mul_zero, zero_add, Real.sqrt_one]
  have hlim : Tendsto (fun k : ℕ ↦
      -(((n : ℝ) - 3) / (2 * deltaSmall n) * (1 / (n : ℝ) ^ k) + ((n : ℝ) - 1)) /
        (Real.sqrt ((1 / (n : ℝ) ^ k) / deltaSmall n + ((n : ℝ) - 1) ^ 2) *
          Real.sqrt ((1 + ((n : ℝ) - 3) ^ 2 / (4 * deltaSmall n)) * (1 / (n : ℝ) ^ k) + 1)))
      atTop (nhds (-1)) := by
    convert hnum.div (hden1.mul hden2) (mul_ne_zero hn1_pos.ne' one_ne_zero) using 1
    field_simp [hn1_pos.ne']
  exact hlim.congr fun k ↦ (hcos_eq _ (ak_pos n k hn2)).symm

/-- Interior dihedral angle at edge `MC` of `U_n(a_k)` tends to `π`. -/
theorem smallIntermediateTet_dihedralAngle_MC_tendsto (n : ℕ) (hn2 : 2 ≤ n) (hn5 : n ≤ 5) :
    Tendsto
      (fun k : ℕ ↦
        (smallIntermediateTet n hn2 hn5
          (div_pos one_pos (pow_pos (by positivity : (0 : ℝ) < n) k))).dihedralAngle 1 2)
      atTop (nhds Real.pi) := by
  have harc : Tendsto (fun k : ℕ ↦
      Real.arccos (Real.cos
        ((smallIntermediateTet n hn2 hn5 (ak_pos n k hn2)).dihedralAngle 1 2)))
      atTop (nhds Real.pi) := by
    convert Real.continuous_arccos.continuousAt.tendsto.comp
      (smallIntermediateTet_cos_dihedralAngle_MC_tendsto n hn2 hn5) using 1
    · rfl
    · congr 1; exact Real.arccos_neg_one.symm
  refine harc.congr fun k ↦ ?_
  exact Real.arccos_cos
    ((smallIntermediateTet n hn2 hn5 (ak_pos n k hn2)).dihedralAngle_nonneg 1 2)
    ((smallIntermediateTet n hn2 hn5 (ak_pos n k hn2)).dihedralAngle_le_pi 1 2)

theorem smallDescendantSeq_not_minAngle (n : ℕ) (hn2 : 2 ≤ n) (hn5 : n ≤ 5) :
    ¬ SeqSatisfiesMinAngle (smallDescendantSeq n hn2 hn5) := by
  rintro ⟨α₀, hα₀, hcond⟩
  obtain ⟨k, hk⟩ := ((tendsto_smallTet_dihedralAngle_CD n hn2 hn5).eventually
    (gt_mem_nhds hα₀)).exists
  obtain ⟨f, σ, hcongr⟩ := smallDescendantSeq_even_congr n hn2 hn5 k
  have hmem : (smallTet n hn2 hn5 (ak_pos n k hn2)).dihedralAngle 0 1 ∈
      elementAngles (smallDescendantSeq n hn2 hn5 (2 * k)) := by
    rw [hcongr, reindexTet_elementAngles, mapTet_elementAngles]
    exact mem_elementAngles_of_dihedral (by decide : (0 : Fin 4) ≠ 1)
  linarith [hcond (2 * k) _ hmem]

theorem smallDescendantSeq_not_maxAngle (n : ℕ) (hn2 : 2 ≤ n) (hn5 : n ≤ 5) :
    ¬ SeqSatisfiesMaxAngle (smallDescendantSeq n hn2 hn5) := by
  rintro ⟨α₁, hα₁, hcond⟩
  obtain ⟨k, hk⟩ := ((smallIntermediateTet_dihedralAngle_MC_tendsto n hn2 hn5).eventually
    (lt_mem_nhds hα₁)).exists
  obtain ⟨f, σ, hcongr⟩ := smallDescendantSeq_odd_congr n hn2 hn5 k
  have hmem : (smallIntermediateTet n hn2 hn5 (ak_pos n k hn2)).dihedralAngle 1 2 ∈
      elementAngles (smallDescendantSeq n hn2 hn5 (2 * k + 1)) := by
    rw [hcongr, reindexTet_elementAngles, mapTet_elementAngles]
    exact mem_elementAngles_of_dihedral (by decide : (1 : Fin 4) ≠ 2)
  linarith [hcond (2 * k + 1) _ hmem]

theorem smallDescendantSeq_not_normalizedVolume (n : ℕ) (hn2 : 2 ≤ n) (hn5 : n ≤ 5) :
    ¬ SeqSatisfiesNormalizedVolume (smallDescendantSeq n hn2 hn5) := by
  rintro ⟨c, hc, hcond⟩
  obtain ⟨k, hk⟩ := ((tendsto_normalizedVolume_smallDescendantSeq hn2 hn5).eventually
    (gt_mem_nhds hc)).exists
  linarith [hcond (2 * k)]

private lemma reindexTet_shapeRatio (T : Tet) (σ : Fin 4 ≃ Fin 4) :
    shapeRatio (T.reindex σ) = shapeRatio T := by
  simp [shapeRatio_def, reindexTet_maxEdgeLength]

theorem smallDescendantSeq_not_shapeRegularity (n : ℕ) (hn2 : 2 ≤ n) (hn5 : n ≤ 5) :
    ¬ SeqSatisfiesShapeRegularity (smallDescendantSeq n hn2 hn5) := by
  rintro ⟨C, hC, hcond⟩
  have hn1 : (1 : ℝ) < Real.sqrt n := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by exact_mod_cast (by omega : 1 < n))
  have ht : Tendsto (fun k : ℕ ↦ Real.sqrt n * (Real.sqrt n) ^ k) atTop atTop :=
    Tendsto.const_mul_atTop (Real.sqrt_pos.mpr (by positivity))
      (tendsto_pow_atTop_atTop_of_one_lt hn1)
  obtain ⟨k, hk⟩ := (ht.eventually_gt_atTop C).exists
  obtain ⟨f, σ, hcongr⟩ := smallDescendantSeq_even_congr n hn2 hn5 k
  have hT := hcond (2 * k)
  rw [hcongr, reindexTet_shapeRatio, mapTet_shapeRatio, shapeRatio_def] at hT
  have hak := ak_pos n k hn2
  have hinr : (smallTet n hn2 hn5 hak).inradius ≤ 1 / (n : ℝ) ^ k :=
    (inradius_le_height (smallTet n hn2 hn5 hak) 0).trans_eq (smallTet_height_zero hn2 hn5 hak)
  have hmax : Real.sqrt ((n : ℝ) * (1 / (n : ℝ) ^ k)) ≤
      (smallTet n hn2 hn5 hak).maxEdgeLength := by
    rw [smallTet_maxEdgeLength hn2 hn5 hak]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (1 / (n : ℝ) ^ k)])
  have hge : Real.sqrt n * (Real.sqrt n) ^ k ≤
      (smallTet n hn2 hn5 hak).maxEdgeLength / (smallTet n hn2 hn5 hak).inradius := by
    have h1 : Real.sqrt ((n : ℝ) * (1 / (n : ℝ) ^ k)) / (1 / (n : ℝ) ^ k) =
        Real.sqrt n * (Real.sqrt n) ^ k := by
      rw [mul_one_div, Real.sqrt_div (by positivity),
        ← sqrt_pow_nat (by positivity : (0 : ℝ) ≤ n) k, div_div]
      have hpow : (n : ℝ) ^ k = (Real.sqrt n) ^ k * (Real.sqrt n) ^ k := by
        rw [← mul_pow, Real.mul_self_sqrt (by positivity)]
      rw [hpow]
      field_simp [(pow_pos (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < n)) k).ne']
    rw [← h1]
    exact div_le_div₀ ((Real.sqrt_nonneg _).trans hmax) hmax
      (smallTet n hn2 hn5 hak).inradius_pos hinr
  linarith

end Papers.arxiv_2609_29153
