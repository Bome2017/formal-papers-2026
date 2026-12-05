module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Korotov, "The longest-edge bisection
   algorithm may produce degenerating tetrahedra", arXiv:2608.23139,
   https://arxiv.org/abs/2608.23139. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.TetrahedronCayleyMenger.DihedralStiffness
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2608_23139.Family

import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Volumes, Dihedral Angles, Mesh Degeneration, and Decay Rates

Formalizes Section 3 (`\eqref{eq:volume}`--`\eqref{eq:rates}`, Theorem `\label{thm:failure}`) of
Sergey Korotov, *"The longest-edge bisection algorithm may produce degenerating tetrahedra"*
(`arXiv:2608.23139`).

## Main declarations

* **Volumes, heights, diameters, and normalized volume (`\eqref{eq:volume}`)**:
  `Papers.arxiv_2608_23139.familyE_base_volume`,
  `Papers.arxiv_2608_23139.familyE_height_zero`,
  `Papers.arxiv_2608_23139.familyE_volume`,
  `Papers.arxiv_2608_23139.familyO_height_zero`,
  `Papers.arxiv_2608_23139.familyO_volume`,
  `Papers.arxiv_2608_23139.diam_closedSimplex_familyE_sq`,
  `Papers.arxiv_2608_23139.diam_closedSimplex_familyE`,
  `Papers.arxiv_2608_23139.diam_closedSimplex_familyO_sq`,
  `Papers.arxiv_2608_23139.normalizedVolume_familyE`.
* **Mesh quality predicates and positive non-vacuity witnesses**:
  `Papers.arxiv_2608_23139.IsShapeRegularFamily`,
  `Papers.arxiv_2608_23139.HasMinAngleBound`,
  `Papers.arxiv_2608_23139.HasMaxAngleBound`,
  `Papers.arxiv_2608_23139.const_simplex_isShapeRegular`,
  `Papers.arxiv_2608_23139.const_simplex_hasMinAngleBound`,
  `Papers.arxiv_2608_23139.const_simplex_hasMaxAngleBound`,
  `Papers.arxiv_2608_23139.const_familyE_satisfies_quality_conditions`,
  `Papers.arxiv_2608_23139.const_stdEuclideanSimplex_satisfies_quality_conditions`.
* **Dihedral angles `\delta(a)` and `\Theta(a)` (`\eqref{eq:minfail}`, `\eqref{eq:maxfail}`)**:
  `Papers.arxiv_2608_23139.delta`, `Papers.arxiv_2608_23139.delta_eq_arctan`,
  `Papers.arxiv_2608_23139.Theta`, `Papers.arxiv_2608_23139.cos_Theta_eq`,
  `Papers.arxiv_2608_23139.Theta_eq_arccos`.
* **Simultaneous failure theorem and decay rates (`\eqref{eq:rates}`)**:
  `Papers.arxiv_2608_23139.normalizedVolume_bisectOrbit_even`,
  `Papers.arxiv_2608_23139.tendsto_normalizedVolume_zero`,
  `Papers.arxiv_2608_23139.tendsto_delta_zero`,
  `Papers.arxiv_2608_23139.tendsto_cos_Theta_neg_one`,
  `Papers.arxiv_2608_23139.tendsto_Theta_pi`,
  `Papers.arxiv_2608_23139.not_isShapeRegularFamily_bisectOrbit`,
  `Papers.arxiv_2608_23139.not_hasMinAngleBound_bisectOrbit`,
  `Papers.arxiv_2608_23139.not_hasMaxAngleBound_bisectOrbit`,
  `Papers.arxiv_2608_23139.three_simultaneous_failures`,
  `Papers.arxiv_2608_23139.arctan_sqrt_isEquivalent`,
  `Papers.arxiv_2608_23139.pi_sub_arccos_isEquivalent`,
  `Papers.arxiv_2608_23139.delta_isEquivalent_of_eqOn`,
  `Papers.arxiv_2608_23139.pi_sub_Theta_isEquivalent_of_eqOn`,
  `Papers.arxiv_2608_23139.isEquivalent_normalizedVolume_seq`,
  `Papers.arxiv_2608_23139.isEquivalent_delta_seq`,
  `Papers.arxiv_2608_23139.isEquivalent_pi_sub_Theta_seq`.

## Source correspondence

* Section 3 (`main.tex`):
  - Mesh quality conditions (shape regularity, minimum- and maximum-angle conditions):
    `IsShapeRegularFamily`, `HasMinAngleBound`, `HasMaxAngleBound`
  - `\eqref{eq:volume}`: `familyE_base_volume`, `familyE_height_zero`, `familyE_volume`,
    `familyO_volume`, `diam_closedSimplex_familyE_sq`, `diam_closedSimplex_familyO_sq`
  - Theorem `\label{thm:failure}`:
    - `\eqref{eq:regfail}`: `normalizedVolume_familyE`, `normalizedVolume_bisectOrbit_even`,
      `tendsto_normalizedVolume_zero`, `not_isShapeRegularFamily_bisectOrbit`
    - `\eqref{eq:minfail}`: `delta`, `delta_eq_arctan`, `tendsto_delta_zero`,
      `bisectOrbit_even_dihedralAngle_zero_one`, `not_hasMinAngleBound_bisectOrbit`
    - `\eqref{eq:maxfail}`: `Theta`, `cos_Theta_eq`, `Theta_eq_arccos`, `tendsto_cos_Theta_neg_one`,
      `tendsto_Theta_pi`, `bisectOrbit_odd_dihedralAngle_one_two`,
      `not_hasMaxAngleBound_bisectOrbit`
    - Combined statement: `three_simultaneous_failures`
  - `\eqref{eq:rates}`: `arctan_sqrt_isEquivalent`, `pi_sub_arccos_isEquivalent`,
    `delta_isEquivalent_of_eqOn`, `pi_sub_Theta_isEquivalent_of_eqOn`,
    `isEquivalent_normalizedVolume_seq`, `isEquivalent_delta_seq`, `isEquivalent_pi_sub_Theta_seq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_23139

open Filter
open scoped Asymptotics EuclideanGeometry RealInnerProductSpace Topology

local notation "Euc3" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Inner-Product Helpers, Barycentric Gradients, and Volumes `\eqref{eq:volume}` -/

section HelpersAndVolumes

private lemma inner_euc3 (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    ⟪(!₂[x₁, y₁, z₁] : Euc3), !₂[x₂, y₂, z₂]⟫ = x₁ * x₂ + y₁ * y₂ + z₁ * z₂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  change ![x₂, y₂, z₂] 0 * ![x₁, y₁, z₁] 0 + ![x₂, y₂, z₂] 1 * ![x₁, y₁, z₁] 1 +
    ![x₂, y₂, z₂] 2 * ![x₁, y₁, z₁] 2 = _
  change x₂ * x₁ + y₂ * y₁ + z₂ * z₁ = _
  ring

private lemma norm_sq_euc3 (x y z : ℝ) :
    ‖(!₂[x, y, z] : Euc3)‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_euc3]
  ring

private lemma mem_vectorSpan_euc3 (s : Affine.Simplex ℝ Euc3 3) (v : Euc3) :
    v ∈ vectorSpan ℝ (Set.range s.points) := by
  have htop : vectorSpan ℝ (Set.range s.points) = ⊤ := by
    rw [← Affine.Simplex.span_edgeVecs_eq_vectorSpan s]
    apply Submodule.eq_top_of_finrank_eq
    have hli : LinearIndependent ℝ (fun i : Fin 3 ↦ s.points i.succ -ᵥ s.points 0) := by
      simpa only [vsub_eq_sub] using s.linearIndependent_points_succ_sub_zero
    rw [finrank_span_eq_card hli, Fintype.card_fin, finrank_euclideanSpace_fin]
  rw [htop]
  exact Submodule.mem_top

private lemma sub_zero_euc3 (v : Euc3) : v - !₂[0, 0, 0] = v := by
  ext k
  fin_cases k <;> simp

private lemma barycentricGrad_eq_of_inner_vsub_base (s : Affine.Simplex ℝ Euc3 3)
    (i k₀ : Fin 4) (v : Euc3)
    (h : ∀ j : Fin 4, ⟪v, s.points j - s.points k₀⟫ =
      (if j = i then (1 : ℝ) else 0) - (if k₀ = i then 1 else 0)) :
    s.barycentricGrad i = v := by
  symm
  refine s.barycentricGrad_eq_of_inner_vsub i (mem_vectorSpan_euc3 s v) fun j k ↦ ?_
  have hsub : s.points j -ᵥ s.points k =
      (s.points j - s.points k₀) - (s.points k - s.points k₀) := by
    simp [vsub_eq_sub]
  rw [hsub, inner_sub_right, h j, h k]
  ring

/-- The `0`-th barycentric gradient of `E(a)` (orthogonal to base `BCD`) is `(0, 0, 1 / a)`. -/
theorem familyE_barycentricGrad_zero {a : ℝ} (ha : 0 < a) :
    (familyE ha).barycentricGrad 0 = !₂[0, 0, 1 / a] := by
  refine barycentricGrad_eq_of_inner_vsub_base (familyE ha) 0 1 !₂[0, 0, 1 / a] fun j ↦ ?_
  rw [familyE_points, familyEVertices_one, vertexB_def, sub_zero_euc3]
  rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
  · rw [familyEVertices_zero, vertexA_def, inner_euc3]; norm_num; field_simp [ha.ne']
  · rw [familyEVertices_one, vertexB_def, inner_euc3]; norm_num
  · rw [familyEVertices_two, vertexC_def, inner_euc3]; norm_num
  · rw [familyEVertices_three, vertexD_def, inner_euc3]; norm_num

/-- The `1`-st barycentric gradient of `E(a)` (orthogonal to face `ACD`) is
`(-1 / √a, -1 / √(7a), -1 / a)`. -/
theorem familyE_barycentricGrad_one {a : ℝ} (ha : 0 < a) :
    (familyE ha).barycentricGrad 1 =
      !₂[-1 / Real.sqrt a, -1 / Real.sqrt (7 * a), -1 / a] := by
  have hsqa : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  have hsq7a : Real.sqrt (7 * a) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  refine barycentricGrad_eq_of_inner_vsub_base (familyE ha) 1 1
    !₂[-1 / Real.sqrt a, -1 / Real.sqrt (7 * a), -1 / a] fun j ↦ ?_
  rw [familyE_points, familyEVertices_one, vertexB_def, sub_zero_euc3]
  rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
  · rw [familyEVertices_zero, vertexA_def, inner_euc3]; norm_num; field_simp [ha.ne']
  · rw [familyEVertices_one, vertexB_def, inner_euc3]; norm_num
  · rw [familyEVertices_two, vertexC_def, inner_euc3]; norm_num; field_simp [hsqa]
  · rw [familyEVertices_three, vertexD_def, inner_euc3]; norm_num; field_simp [hsqa, hsq7a]; ring

/-- The `0`-th barycentric gradient of `O(a)` (orthogonal to base `BDC`) is `(0, 0, 2 / a)`. -/
theorem familyO_barycentricGrad_zero {a : ℝ} (ha : 0 < a) :
    (familyO ha).barycentricGrad 0 = !₂[0, 0, 2 / a] := by
  refine barycentricGrad_eq_of_inner_vsub_base (familyO ha) 0 1 !₂[0, 0, 2 / a] fun j ↦ ?_
  rw [familyO_points, familyOVertices_one, vertexB_def, sub_zero_euc3]
  rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
  · rw [familyOVertices_zero, midpointM_eq, inner_euc3]; norm_num
    exact ha.ne'
  · rw [familyOVertices_one, vertexB_def, inner_euc3]; norm_num
  · rw [familyOVertices_two, vertexD_def, inner_euc3]; norm_num
  · rw [familyOVertices_three, vertexC_def, inner_euc3]; norm_num

/-- The `1`-st barycentric gradient of `O(a)` (orthogonal to face `MDC`) is
`(-1 / √a, -1 / √(7a), -1 / a)`. -/
theorem familyO_barycentricGrad_one {a : ℝ} (ha : 0 < a) :
    (familyO ha).barycentricGrad 1 =
      !₂[-1 / Real.sqrt a, -1 / Real.sqrt (7 * a), -1 / a] := by
  have hsqa : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  have hsq7a : Real.sqrt (7 * a) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  refine barycentricGrad_eq_of_inner_vsub_base (familyO ha) 1 1
    !₂[-1 / Real.sqrt a, -1 / Real.sqrt (7 * a), -1 / a] fun j ↦ ?_
  rw [familyO_points, familyOVertices_one, vertexB_def, sub_zero_euc3]
  rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
  · rw [familyOVertices_zero, midpointM_eq, inner_euc3]; norm_num
    field_simp [ha.ne', hsqa, hsq7a]; ring
  · rw [familyOVertices_one, vertexB_def, inner_euc3]; norm_num
  · rw [familyOVertices_two, vertexD_def, inner_euc3]; norm_num; field_simp [hsqa, hsq7a]; ring
  · rw [familyOVertices_three, vertexC_def, inner_euc3]; norm_num; field_simp [hsqa]

/-- The `2`-nd barycentric gradient of `O(a)` (orthogonal to face `MBC`) is
`(0, 2 / √(7a), -1 / a)`. -/
theorem familyO_barycentricGrad_two {a : ℝ} (ha : 0 < a) :
    (familyO ha).barycentricGrad 2 = !₂[0, 2 / Real.sqrt (7 * a), -1 / a] := by
  have hsq7a : Real.sqrt (7 * a) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  refine barycentricGrad_eq_of_inner_vsub_base (familyO ha) 2 1
    !₂[0, 2 / Real.sqrt (7 * a), -1 / a] fun j ↦ ?_
  rw [familyO_points, familyOVertices_one, vertexB_def, sub_zero_euc3]
  rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
  · rw [familyOVertices_zero, midpointM_eq, inner_euc3]; norm_num; field_simp [ha.ne', hsq7a]; ring
  · rw [familyOVertices_one, vertexB_def, inner_euc3]; norm_num
  · rw [familyOVertices_two, vertexD_def, inner_euc3]; norm_num
    exact (Real.sqrt_pos.mpr ha).ne'
  · rw [familyOVertices_three, vertexC_def, inner_euc3]; norm_num

/-- Area `|BCD| = (√7 / 4) * a` of the base triangle of `E(a)`. -/
theorem familyE_base_volume {a : ℝ} (ha : 0 < a) :
    ((familyE ha).faceOpposite 0).volume = (Real.sqrt 7 / 4) * a := by
  let t := (familyE ha).faceOpposite 0
  have hgram_det := Affine.Simplex.det_gram_eq_factorial_mul_volume_sq t
  have hpts0 : t.points 0 = vertexB := by
    simp [t, Affine.Simplex.faceOpposite_point_eq_point_succAbove, Fin.succAbove]
  have hpts1 : t.points 1 = vertexC a := by
    simp [t, Affine.Simplex.faceOpposite_point_eq_point_succAbove, Fin.succAbove]
  have hpts2 : t.points 2 = vertexD a := by
    simp [t, Affine.Simplex.faceOpposite_point_eq_point_succAbove, Fin.succAbove]
  have hv0 : t.points (0 : Fin 2).succ -ᵥ t.points 0 = !₂[Real.sqrt a, 0, 0] := by
    change t.points 1 - t.points 0 = _
    rw [hpts1, hpts0, vertexC_def, vertexB_def]
    ext k; fin_cases k <;> simp
  have hv1 : t.points (1 : Fin 2).succ -ᵥ t.points 0 =
      !₂[Real.sqrt a / 2, Real.sqrt (7 * a) / 2, 0] := by
    change t.points 2 - t.points 0 = _
    rw [hpts2, hpts0, vertexD_def, vertexB_def]
    ext k; fin_cases k <;> simp
  have hsa : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
  have hs7a : Real.sqrt (7 * a) ^ 2 = 7 * a := Real.sq_sqrt (by positivity)
  have hg00 : ⟪t.points (0 : Fin 2).succ -ᵥ t.points 0,
      t.points (0 : Fin 2).succ -ᵥ t.points 0⟫ = a := by
    rw [hv0, inner_euc3]
    nlinarith [hsa]
  have hg01 : ⟪t.points (0 : Fin 2).succ -ᵥ t.points 0,
      t.points (1 : Fin 2).succ -ᵥ t.points 0⟫ = a / 2 := by
    rw [hv0, hv1, inner_euc3]
    nlinarith [hsa]
  have hg10 : ⟪t.points (1 : Fin 2).succ -ᵥ t.points 0,
      t.points (0 : Fin 2).succ -ᵥ t.points 0⟫ = a / 2 := by
    rw [real_inner_comm, hg01]
  have hg11 : ⟪t.points (1 : Fin 2).succ -ᵥ t.points 0,
      t.points (1 : Fin 2).succ -ᵥ t.points 0⟫ = 2 * a := by
    rw [hv1, inner_euc3]
    nlinarith [hsa, hs7a]
  rw [Matrix.det_fin_two] at hgram_det
  simp only [Matrix.gram_apply, Nat.factorial] at hgram_det
  rw [hg00, hg11, hg01, hg10] at hgram_det
  have hsq : t.volume ^ 2 = ((Real.sqrt 7 / 4) * a) ^ 2 := by
    have h7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
    calc
      t.volume ^ 2 = (2 * t.volume) ^ 2 / 4 := by ring
      _ = (a * (2 * a) - a / 2 * (a / 2)) / 4 := by
          have hcast : (((2 * (1 * 1) : ℕ) : ℝ) * t.volume) ^ 2 = (2 * t.volume) ^ 2 := by
            norm_num
          linarith
      _ = 7 / 16 * a ^ 2 := by ring
      _ = ((Real.sqrt 7 / 4) * a) ^ 2 := by rw [mul_pow, div_pow, h7]; ring
  have hvpos : 0 ≤ t.volume := t.volume_pos.le
  have hrhs : 0 ≤ (Real.sqrt 7 / 4) * a := by positivity
  exact (sq_eq_sq₀ hvpos hrhs).mp hsq

/-- The altitude height of `E(a)` from vertex `A` (`0`) to base `BCD` equals `a`. -/
theorem familyE_height_zero {a : ℝ} (ha : 0 < a) : (familyE ha).height 0 = a := by
  have hnorm := (familyE ha).norm_barycentricGrad 0
  rw [familyE_barycentricGrad_zero ha] at hnorm
  have hnsq : ‖(!₂[0, 0, 1 / a] : Euc3)‖ ^ 2 = (1 / a) ^ 2 := by
    rw [norm_sq_euc3]; ring
  have hn : ‖(!₂[0, 0, 1 / a] : Euc3)‖ = 1 / a :=
    (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hnsq
  rw [hn, one_div] at hnorm
  exact inv_injective hnorm.symm

/-- Volume `|E(a)| = (√7 / 12) * a²` of `E(a)`. -/
theorem familyE_volume {a : ℝ} (ha : 0 < a) :
    (familyE ha).volume = (Real.sqrt 7 / 12) * a ^ 2 := by
  have hvol := (familyE ha).volume_eq 0
  rw [familyE_height_zero ha, familyE_base_volume ha] at hvol
  norm_num at hvol
  linarith

/-- The altitude height of `O(a)` from vertex `M` (`0`) to base `BDC` equals `a / 2`. -/
theorem familyO_height_zero {a : ℝ} (ha : 0 < a) : (familyO ha).height 0 = a / 2 := by
  have hnorm := (familyO ha).norm_barycentricGrad 0
  rw [familyO_barycentricGrad_zero ha] at hnorm
  have hnsq : ‖(!₂[0, 0, 2 / a] : Euc3)‖ ^ 2 = (2 / a) ^ 2 := by
    rw [norm_sq_euc3]; ring
  have hn : ‖(!₂[0, 0, 2 / a] : Euc3)‖ = 2 / a :=
    (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hnsq
  rw [hn, show (2 / a) = (a / 2)⁻¹ by field_simp [ha.ne']] at hnorm
  exact inv_injective hnorm.symm

/-- Volume `|O(a)| = (√7 / 24) * a²` of the first bisection child `O(a)`. -/
theorem familyO_volume {a : ℝ} (ha : 0 < a) :
    (familyO ha).volume = (Real.sqrt 7 / 24) * a ^ 2 := by
  have hface : (familyO ha).faceOpposite 0 =
      ((familyE ha).faceOpposite 0).reindex (Equiv.swap 1 2) := by
    refine Affine.Simplex.ext fun k ↦ ?_
    simp only [Affine.Simplex.reindex_points, Function.comp_apply,
      Affine.Simplex.faceOpposite_point_eq_point_succAbove, Fin.succAbove_zero,
      familyO_points, familyE_points]
    rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
    · rw [show (Equiv.swap (1 : Fin 3) 2).symm 0 = 0 by decide]; rfl
    · rw [show (Equiv.swap (1 : Fin 3) 2).symm 1 = 2 by decide]; rfl
    · rw [show (Equiv.swap (1 : Fin 3) 2).symm 2 = 1 by decide]; rfl
  have hfvol : ((familyO ha).faceOpposite 0).volume = (Real.sqrt 7 / 4) * a := by
    rw [hface, Affine.Simplex.volume_reindex, familyE_base_volume ha]
  have hvol := (familyO ha).volume_eq 0
  rw [familyO_height_zero ha, hfvol] at hvol
  norm_num at hvol
  linarith

/-- Squared diameter `h_{E(a)}² = a * (2 + a)` of `E(a)`. -/
theorem diam_closedSimplex_familyE_sq {a : ℝ} (ha : 0 < a) :
    Metric.diam (familyE ha).closedSimplex ^ 2 = a * (2 + a) := by
  rw [Affine.Simplex.diam_closedSimplex_eq_maxEdgeLength, maxEdgeLength_familyE ha,
    Real.sq_sqrt (by positivity)]
  ring

/-- Diameter `h_{E(a)} = √a * √(2 + a)` of `E(a)`. -/
theorem diam_closedSimplex_familyE {a : ℝ} (ha : 0 < a) :
    Metric.diam (familyE ha).closedSimplex = Real.sqrt a * Real.sqrt (2 + a) := by
  rw [Affine.Simplex.diam_closedSimplex_eq_maxEdgeLength, maxEdgeLength_familyE ha,
    show 2 * a + a ^ 2 = a * (2 + a) by ring, Real.sqrt_mul ha.le]

/-- Squared diameter `h_{O(a)}² = 2a` of `O(a)` for `0 < a ≤ 1`. -/
theorem diam_closedSimplex_familyO_sq {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    Metric.diam (familyO ha).closedSimplex ^ 2 = 2 * a := by
  rw [Affine.Simplex.diam_closedSimplex_eq_maxEdgeLength, maxEdgeLength_familyO ha ha1,
    Real.sq_sqrt (by positivity)]

/-- Normalized volume ratio `|E(a)| / h_{E(a)}³`. -/
theorem normalizedVolume_familyE {a : ℝ} (ha : 0 < a) :
    (familyE ha).volume / Metric.diam (familyE ha).closedSimplex ^ 3 =
      (Real.sqrt 7 / 12) * (Real.sqrt a / (2 + a) ^ (3 / 2 : ℝ)) := by
  rw [familyE_volume ha, diam_closedSimplex_familyE ha, mul_pow]
  have hsqa : Real.sqrt a ^ 3 = a * Real.sqrt a := by
    rw [pow_succ, Real.sq_sqrt ha.le]
  have hsq2a : Real.sqrt (2 + a) ^ 3 = (2 + a) ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((2 + a) ^ (1 / 2 : ℝ)) 3,
      ← Real.rpow_mul (by positivity)]
    norm_num
  have hsqa_ne : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  have hrpow_ne : (2 + a) ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
  rw [hsqa, hsq2a]
  field_simp [ha.ne', hsqa_ne, hrpow_ne]
  rw [Real.sq_sqrt ha.le]

end HelpersAndVolumes

/-! ### 2. Mesh Quality Predicates and Positive Non-Vacuity Witnesses -/

section MeshQuality

/-- Shape regularity of a sequence of tetrahedra `T`: there exists `c > 0` such that
`|T_k| ≥ c · diam(T_k)³` for all `k`. -/
def IsShapeRegularFamily (T : ℕ → Affine.Simplex ℝ Euc3 3) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, c * Metric.diam (T k).closedSimplex ^ 3 ≤ (T k).volume

theorem isShapeRegularFamily_def (T : ℕ → Affine.Simplex ℝ Euc3 3) :
    IsShapeRegularFamily T =
      (∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, c * Metric.diam (T k).closedSimplex ^ 3 ≤ (T k).volume) := rfl

theorem isShapeRegularFamily_iff (T : ℕ → Affine.Simplex ℝ Euc3 3) :
    IsShapeRegularFamily T ↔
      ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, c * Metric.diam (T k).closedSimplex ^ 3 ≤ (T k).volume :=
  Iff.rfl

/-- Tetrahedral minimum-angle condition for a sequence `T`: there exists `α₀ > 0` bounding all
triangular face angles and all interior dihedral angles from below throughout the sequence. -/
def HasMinAngleBound (T : ℕ → Affine.Simplex ℝ Euc3 3) : Prop :=
  ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ k : ℕ,
    (∀ i j l : Fin 4, i ≠ j → i ≠ l → j ≠ l →
      α₀ ≤ ∠ ((T k).points i) ((T k).points j) ((T k).points l)) ∧
    (∀ i j : Fin 4, i ≠ j → α₀ ≤ (T k).dihedralAngle i j)

theorem hasMinAngleBound_def (T : ℕ → Affine.Simplex ℝ Euc3 3) :
    HasMinAngleBound T =
      (∃ α₀ : ℝ, 0 < α₀ ∧ ∀ k : ℕ,
        (∀ i j l : Fin 4, i ≠ j → i ≠ l → j ≠ l →
          α₀ ≤ ∠ ((T k).points i) ((T k).points j) ((T k).points l)) ∧
        (∀ i j : Fin 4, i ≠ j → α₀ ≤ (T k).dihedralAngle i j)) := rfl

theorem hasMinAngleBound_iff (T : ℕ → Affine.Simplex ℝ Euc3 3) :
    HasMinAngleBound T ↔
      ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ k : ℕ,
        (∀ i j l : Fin 4, i ≠ j → i ≠ l → j ≠ l →
          α₀ ≤ ∠ ((T k).points i) ((T k).points j) ((T k).points l)) ∧
        (∀ i j : Fin 4, i ≠ j → α₀ ≤ (T k).dihedralAngle i j) :=
  Iff.rfl

/-- Tetrahedral maximum-angle condition for a sequence `T`: there exists `α₁ < π` bounding all
triangular face angles and all interior dihedral angles from above throughout the sequence. -/
def HasMaxAngleBound (T : ℕ → Affine.Simplex ℝ Euc3 3) : Prop :=
  ∃ α₁ : ℝ, α₁ < Real.pi ∧ ∀ k : ℕ,
    (∀ i j l : Fin 4, i ≠ j → i ≠ l → j ≠ l →
      ∠ ((T k).points i) ((T k).points j) ((T k).points l) ≤ α₁) ∧
    (∀ i j : Fin 4, i ≠ j → (T k).dihedralAngle i j ≤ α₁)

theorem hasMaxAngleBound_def (T : ℕ → Affine.Simplex ℝ Euc3 3) :
    HasMaxAngleBound T =
      (∃ α₁ : ℝ, α₁ < Real.pi ∧ ∀ k : ℕ,
        (∀ i j l : Fin 4, i ≠ j → i ≠ l → j ≠ l →
          ∠ ((T k).points i) ((T k).points j) ((T k).points l) ≤ α₁) ∧
        (∀ i j : Fin 4, i ≠ j → (T k).dihedralAngle i j ≤ α₁)) := rfl

theorem hasMaxAngleBound_iff (T : ℕ → Affine.Simplex ℝ Euc3 3) :
    HasMaxAngleBound T ↔
      ∃ α₁ : ℝ, α₁ < Real.pi ∧ ∀ k : ℕ,
        (∀ i j l : Fin 4, i ≠ j → i ≠ l → j ≠ l →
          ∠ ((T k).points i) ((T k).points j) ((T k).points l) ≤ α₁) ∧
        (∀ i j : Fin 4, i ≠ j → (T k).dihedralAngle i j ≤ α₁) :=
  Iff.rfl

private lemma not_collinear_simplex_triple (T : Affine.Simplex ℝ Euc3 3)
    {i j l : Fin 4} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    ¬ Collinear ℝ ({T.points i, T.points j, T.points l} : Set Euc3) := by
  rw [← affineIndependent_iff_not_collinear_set]
  let f : Fin 3 ↪ Fin 4 :=
    { toFun := ![i, j, l]
      inj' := fun a b hab ↦ by
        fin_cases a <;> fin_cases b <;> simp_all }
  have hcomp : T.points ∘ f = ![T.points i, T.points j, T.points l] := by
    ext k
    fin_cases k <;> rfl
  rw [← hcomp]
  exact T.independent.comp_embedding f

private lemma simplex_face_angle_pos (T : Affine.Simplex ℝ Euc3 3)
    {i j l : Fin 4} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    0 < ∠ (T.points i) (T.points j) (T.points l) :=
  EuclideanGeometry.angle_pos_of_not_collinear (not_collinear_simplex_triple T hij hil hjl)

private lemma simplex_face_angle_lt_pi (T : Affine.Simplex ℝ Euc3 3)
    {i j l : Fin 4} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    ∠ (T.points i) (T.points j) (T.points l) < Real.pi :=
  EuclideanGeometry.angle_lt_pi_of_not_collinear (not_collinear_simplex_triple T hij hil hjl)

private lemma exists_pos_le_finset {α : Type*} (s : Finset α) (hs : s.Nonempty) (f : α → ℝ)
    (hf : ∀ a ∈ s, 0 < f a) : ∃ m : ℝ, 0 < m ∧ ∀ a ∈ s, m ≤ f a :=
  ⟨s.inf' hs f, (Finset.lt_inf'_iff hs).mpr hf, fun _ ha ↦ Finset.inf'_le f ha⟩

private lemma exists_lt_pi_ge_finset {α : Type*} (s : Finset α) (hs : s.Nonempty) (f : α → ℝ)
    (hf : ∀ a ∈ s, f a < Real.pi) : ∃ M : ℝ, M < Real.pi ∧ ∀ a ∈ s, f a ≤ M :=
  ⟨s.sup' hs f, (Finset.sup'_lt_iff hs).mpr hf, fun _ ha ↦ Finset.le_sup' f ha⟩

/-- Non-vacuity witness: every constant sequence of a nondegenerate tetrahedron is shape regular. -/
theorem const_simplex_isShapeRegular (T₀ : Affine.Simplex ℝ Euc3 3) :
    IsShapeRegularFamily (fun _ ↦ T₀) := by
  have hd : 0 < Metric.diam T₀.closedSimplex := by
    rw [Affine.Simplex.diam_closedSimplex_eq_maxEdgeLength]
    exact T₀.maxEdgeLength_pos
  have hv : 0 < T₀.volume := T₀.volume_pos
  refine ⟨T₀.volume / Metric.diam T₀.closedSimplex ^ 3, by positivity, fun _ ↦ ?_⟩
  rw [div_mul_cancel₀ _ (pow_ne_zero 3 hd.ne')]

/-- Non-vacuity witness: every constant sequence of a nondegenerate tetrahedron satisfies the
minimum-angle condition. -/
theorem const_simplex_hasMinAngleBound (T₀ : Affine.Simplex ℝ Euc3 3) :
    HasMinAngleBound (fun _ ↦ T₀) := by
  let triples : Finset (Fin 4 × Fin 4 × Fin 4) :=
    Finset.univ.filter fun p ↦ p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2
  let pairs : Finset (Fin 4 × Fin 4) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
  have htri : triples.Nonempty :=
    ⟨(0, 1, 2), by simp only [triples, Finset.mem_filter, Finset.mem_univ]; decide⟩
  have hpair : pairs.Nonempty :=
    ⟨(0, 1), by simp only [pairs, Finset.mem_filter, Finset.mem_univ]; decide⟩
  obtain ⟨m₁, hm₁, hm₁_le⟩ := exists_pos_le_finset triples htri
      (fun p ↦ ∠ (T₀.points p.1) (T₀.points p.2.1) (T₀.points p.2.2)) fun p hp ↦ by
    simp only [triples, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact simplex_face_angle_pos T₀ hp.1 hp.2.1 hp.2.2
  obtain ⟨m₂, hm₂, hm₂_le⟩ := exists_pos_le_finset pairs hpair
      (fun p ↦ T₀.dihedralAngle p.1 p.2) fun p hp ↦ by
    simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact T₀.dihedralAngle_pos (by decide : 2 ≤ 3) hp
  refine ⟨min m₁ m₂, lt_min hm₁ hm₂, fun _ ↦ ⟨fun i j l hij hil hjl ↦ ?_, fun i j hij ↦ ?_⟩⟩
  · refine (min_le_left _ _).trans (hm₁_le (i, j, l) ?_)
    simp only [triples, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hij, hil, hjl⟩
  · refine (min_le_right _ _).trans (hm₂_le (i, j) ?_)
    simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hij

/-- Non-vacuity witness: every constant sequence of a nondegenerate tetrahedron satisfies the
maximum-angle condition. -/
theorem const_simplex_hasMaxAngleBound (T₀ : Affine.Simplex ℝ Euc3 3) :
    HasMaxAngleBound (fun _ ↦ T₀) := by
  let triples : Finset (Fin 4 × Fin 4 × Fin 4) :=
    Finset.univ.filter fun p ↦ p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2
  let pairs : Finset (Fin 4 × Fin 4) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
  have htri : triples.Nonempty :=
    ⟨(0, 1, 2), by simp only [triples, Finset.mem_filter, Finset.mem_univ]; decide⟩
  have hpair : pairs.Nonempty :=
    ⟨(0, 1), by simp only [pairs, Finset.mem_filter, Finset.mem_univ]; decide⟩
  obtain ⟨M₁, hM₁, hM₁_ge⟩ := exists_lt_pi_ge_finset triples htri
      (fun p ↦ ∠ (T₀.points p.1) (T₀.points p.2.1) (T₀.points p.2.2)) fun p hp ↦ by
    simp only [triples, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact simplex_face_angle_lt_pi T₀ hp.1 hp.2.1 hp.2.2
  obtain ⟨M₂, hM₂, hM₂_ge⟩ := exists_lt_pi_ge_finset pairs hpair
      (fun p ↦ T₀.dihedralAngle p.1 p.2) fun p hp ↦ by
    simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact T₀.dihedralAngle_lt_pi (by decide : 2 ≤ 3) hp
  refine ⟨max M₁ M₂, max_lt hM₁ hM₂, fun _ ↦ ⟨fun i j l hij hil hjl ↦ ?_, fun i j hij ↦ ?_⟩⟩
  · refine (hM₁_ge (i, j, l) ?_).trans (le_max_left _ _)
    simp only [triples, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hij, hil, hjl⟩
  · refine (hM₂_ge (i, j) ?_).trans (le_max_right _ _)
    simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hij

/-- The constant sequence at `E(1)` satisfies all three mesh quality conditions simultaneously. -/
theorem const_familyE_satisfies_quality_conditions :
    IsShapeRegularFamily (fun _ ↦ familyE zero_lt_one) ∧
      HasMinAngleBound (fun _ ↦ familyE zero_lt_one) ∧
      HasMaxAngleBound (fun _ ↦ familyE zero_lt_one) :=
  ⟨const_simplex_isShapeRegular (familyE zero_lt_one),
   const_simplex_hasMinAngleBound (familyE zero_lt_one),
   const_simplex_hasMaxAngleBound (familyE zero_lt_one)⟩

/-- The constant sequence at the standard `3`-simplex satisfies all three mesh quality conditions
simultaneously. -/
theorem const_stdEuclideanSimplex_satisfies_quality_conditions :
    IsShapeRegularFamily (fun _ ↦ Affine.Simplex.stdEuclideanSimplex 3) ∧
      HasMinAngleBound (fun _ ↦ Affine.Simplex.stdEuclideanSimplex 3) ∧
      HasMaxAngleBound (fun _ ↦ Affine.Simplex.stdEuclideanSimplex 3) :=
  ⟨const_simplex_isShapeRegular (Affine.Simplex.stdEuclideanSimplex 3),
   const_simplex_hasMinAngleBound (Affine.Simplex.stdEuclideanSimplex 3),
   const_simplex_hasMaxAngleBound (Affine.Simplex.stdEuclideanSimplex 3)⟩

end MeshQuality

/-! ### 3. Interior Dihedral Angles `\delta(a)` and `\Theta(a)` -/

section DihedralAngles

/-- The interior dihedral angle `\delta(a)` of `E(a)` along edge `CD` (between faces `BCD` and
`ACD`, opposite vertices `0:A` and `1:B`). -/
noncomputable def delta {a : ℝ} (ha : 0 < a) : ℝ := (familyE ha).dihedralAngle 0 1

theorem delta_def {a : ℝ} (ha : 0 < a) : delta ha = (familyE ha).dihedralAngle 0 1 := rfl

/-- Exact cosine `cos(\delta(a)) = √7 / √(8a + 7)`. -/
theorem cos_delta_eq {a : ℝ} (ha : 0 < a) :
    Real.cos (delta ha) = Real.sqrt 7 / Real.sqrt (8 * a + 7) := by
  rw [delta_def, Affine.Simplex.cos_dihedralAngle,
    familyE_barycentricGrad_zero ha, familyE_barycentricGrad_one ha]
  have hinner : -⟪(!₂[0, 0, 1 / a] : Euc3),
      !₂[-1 / Real.sqrt a, -1 / Real.sqrt (7 * a), -1 / a]⟫ = 1 / a ^ 2 := by
    rw [inner_euc3]
    ring
  have hn0 : ‖(!₂[0, 0, 1 / a] : Euc3)‖ = 1 / a := by
    refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [norm_sq_euc3]
    ring
  have hn1 : ‖(!₂[-1 / Real.sqrt a, -1 / Real.sqrt (7 * a), -1 / a] : Euc3)‖ =
      Real.sqrt (8 * a + 7) / (Real.sqrt 7 * a) := by
    have h1 : ‖(!₂[-1 / Real.sqrt a, -1 / Real.sqrt (7 * a), -1 / a] : Euc3)‖ ^ 2 =
        (8 * a + 7) / (7 * a ^ 2) := by
      rw [norm_sq_euc3, div_pow, div_pow, div_pow, neg_sq, one_pow,
        Real.sq_sqrt ha.le, Real.sq_sqrt (by positivity)]
      field_simp [ha.ne']
      ring
    have h2 : (Real.sqrt (8 * a + 7) / (Real.sqrt 7 * a)) ^ 2 = (8 * a + 7) / (7 * a ^ 2) := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by norm_num)]
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp (h1.trans h2.symm)
  rw [hinner, hn0, hn1]
  have hsq7 : Real.sqrt 7 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsq87 : Real.sqrt (8 * a + 7) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [ha.ne', hsq7, hsq87]

/-- Closed-form identity `\delta(a) = \arctan(√(8a / 7))`. -/
theorem delta_eq_arctan {a : ℝ} (ha : 0 < a) :
    delta ha = Real.arctan (Real.sqrt (8 * a / 7)) := by
  have h0 : 0 ≤ delta ha := (familyE ha).dihedralAngle_nonneg 0 1
  have hpi : delta ha ≤ Real.pi := (familyE ha).dihedralAngle_le_pi 0 1
  refine Real.injOn_cos ⟨h0, hpi⟩
    ⟨Real.arctan_nonneg.mpr (Real.sqrt_nonneg _),
      (Real.arctan_lt_pi_div_two _).le.trans (by linarith [Real.pi_pos])⟩ ?_
  rw [cos_delta_eq ha, Real.cos_arctan, Real.sq_sqrt (by positivity),
    show 1 + 8 * a / 7 = (8 * a + 7) / 7 by ring,
    Real.sqrt_div (by positivity), one_div_div]

/-- The interior dihedral angle `\Theta(a)` of `O(a)` along edge `MC` (between faces `MDC` and
`MBC`, opposite vertices `1:B` and `2:D`). -/
noncomputable def Theta {a : ℝ} (ha : 0 < a) : ℝ := (familyO ha).dihedralAngle 1 2

theorem Theta_def {a : ℝ} (ha : 0 < a) : Theta ha = (familyO ha).dihedralAngle 1 2 := rfl

/-- Exact cosine `cos(\Theta(a)) = (2a - 7) / √((4a + 7)(8a + 7))`. -/
theorem cos_Theta_eq {a : ℝ} (ha : 0 < a) :
    Real.cos (Theta ha) = (2 * a - 7) / Real.sqrt ((4 * a + 7) * (8 * a + 7)) := by
  rw [Theta_def, Affine.Simplex.cos_dihedralAngle,
    familyO_barycentricGrad_one ha, familyO_barycentricGrad_two ha]
  have hsqa : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
  have hsq7a : Real.sqrt (7 * a) ^ 2 = 7 * a := Real.sq_sqrt (by positivity)
  have hinner : -⟪(!₂[-1 / Real.sqrt a, -1 / Real.sqrt (7 * a), -1 / a] : Euc3),
      !₂[0, 2 / Real.sqrt (7 * a), -1 / a]⟫ = (2 * a - 7) / (7 * a ^ 2) := by
    rw [inner_euc3]
    have hsq7a_ne : Real.sqrt (7 * a) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [ha.ne', hsq7a_ne]
    rw [hsq7a]
    ring
  have hn1 : ‖(!₂[-1 / Real.sqrt a, -1 / Real.sqrt (7 * a), -1 / a] : Euc3)‖ =
      Real.sqrt (8 * a + 7) / (Real.sqrt 7 * a) := by
    have h1 : ‖(!₂[-1 / Real.sqrt a, -1 / Real.sqrt (7 * a), -1 / a] : Euc3)‖ ^ 2 =
        (8 * a + 7) / (7 * a ^ 2) := by
      rw [norm_sq_euc3, div_pow, div_pow, div_pow, neg_sq, one_pow, hsqa, hsq7a]
      field_simp [ha.ne']
      ring
    have h2 : (Real.sqrt (8 * a + 7) / (Real.sqrt 7 * a)) ^ 2 = (8 * a + 7) / (7 * a ^ 2) := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by norm_num)]
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp (h1.trans h2.symm)
  have hn2 : ‖(!₂[0, 2 / Real.sqrt (7 * a), -1 / a] : Euc3)‖ =
      Real.sqrt (4 * a + 7) / (Real.sqrt 7 * a) := by
    have h1 : ‖(!₂[0, 2 / Real.sqrt (7 * a), -1 / a] : Euc3)‖ ^ 2 =
        (4 * a + 7) / (7 * a ^ 2) := by
      rw [norm_sq_euc3, div_pow, div_pow, neg_sq, one_pow, hsq7a]
      field_simp [ha.ne']
      ring
    have h2 : (Real.sqrt (4 * a + 7) / (Real.sqrt 7 * a)) ^ 2 = (4 * a + 7) / (7 * a ^ 2) := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by norm_num)]
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp (h1.trans h2.symm)
  rw [hinner, hn1, hn2]
  have hsq7 : Real.sqrt 7 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsq47 : Real.sqrt (4 * a + 7) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsq87 : Real.sqrt (8 * a + 7) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hmul_sq : Real.sqrt ((4 * a + 7) * (8 * a + 7)) =
      Real.sqrt (4 * a + 7) * Real.sqrt (8 * a + 7) :=
    Real.sqrt_mul (by positivity) (8 * a + 7)
  rw [hmul_sq]
  field_simp [ha.ne', hsq7, hsq47, hsq87]
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7)]
  ring

/-- Inverse-cosine formula `\Theta(a) = \arccos((2a - 7) / √((4a + 7)(8a + 7)))`. -/
theorem Theta_eq_arccos {a : ℝ} (ha : 0 < a) :
    Theta ha = Real.arccos ((2 * a - 7) / Real.sqrt ((4 * a + 7) * (8 * a + 7))) := by
  have h0 : 0 ≤ Theta ha := (familyO ha).dihedralAngle_nonneg 1 2
  have hpi : Theta ha ≤ Real.pi := (familyO ha).dihedralAngle_le_pi 1 2
  rw [← cos_Theta_eq ha, Real.arccos_cos h0 hpi]

end DihedralAngles

/-! ### 4. Theorem `\label{thm:failure}` and Asymptotics `\eqref{eq:rates}` -/

section FailureAndAsymptotics

private lemma volume_map_equiv (s : Affine.Simplex ℝ Euc3 3) (f : Euc3 ≃ᵃⁱ[ℝ] Euc3) :
    (s.map f.toAffineMap f.injective).volume = s.volume :=
  s.volume_map f.toAffineIsometry

private lemma dihedralAngle_map_equiv (s : Affine.Simplex ℝ Euc3 3) (f : Euc3 ≃ᵃⁱ[ℝ] Euc3)
    (k l : Fin 4) :
    (s.map f.toAffineMap f.injective).dihedralAngle k l = s.dihedralAngle k l :=
  s.dihedralAngle_map f.toAffineIsometry k l

/-- The shape parameter sequence `a_k = 2^{-k}` converges to `0`. -/
theorem tendsto_aSeq_zero : Tendsto aSeq atTop (𝓝 0) := by
  have h : Tendsto (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  rw [show aSeq = (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ k) from funext aSeq_def]
  exact h

/-- The shape parameter sequence `a_k = 2^{-k}` converges to `0` from above (`𝓝[>] 0`). -/
theorem tendsto_aSeq_zero_nhdsGT : Tendsto aSeq atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_aSeq_zero, Eventually.of_forall aSeq_pos⟩

/-- Closed-form geometric decay `√(a_k) = 2^{-k / 2}`. -/
theorem sqrt_aSeq_eq_rpow (k : ℕ) : Real.sqrt (aSeq k) = (2 : ℝ) ^ (-(k : ℝ) / 2) := by
  rw [aSeq_def, Real.sqrt_eq_rpow, ← Real.rpow_natCast (2 : ℝ)⁻¹ k,
    ← Real.rpow_neg_one (2 : ℝ), ← Real.rpow_mul (by norm_num),
    ← Real.rpow_mul (by norm_num)]
  congr 1
  ring

/-- Exact volume of the `2k`-th orbit tetrahedron `E_k ≅ E(a_k)`. -/
theorem bisectOrbit_even_volume (k : ℕ) :
    (bisectOrbit (2 * k)).volume = (Real.sqrt 7 / 12) * aSeq k ^ 2 := by
  rw [bisectOrbit_even, volume_map_equiv, familyE_volume (aSeq_pos k)]

/-- Exact squared diameter of the `2k`-th orbit tetrahedron `E_k ≅ E(a_k)`. -/
theorem bisectOrbit_even_diam_sq (k : ℕ) :
    Metric.diam (bisectOrbit (2 * k)).closedSimplex ^ 2 = aSeq k * (2 + aSeq k) := by
  rw [bisectOrbit_even, Affine.Simplex.diam_closedSimplex_eq_maxEdgeLength,
    Affine.Simplex.maxEdgeLength_map_isometry, ← Affine.Simplex.diam_closedSimplex_eq_maxEdgeLength,
    diam_closedSimplex_familyE_sq (aSeq_pos k)]

/-- Exact normalized volume ratio `|E_k| / h_{E_k}³`. -/
theorem normalizedVolume_bisectOrbit_even (k : ℕ) :
    (bisectOrbit (2 * k)).volume / Metric.diam (bisectOrbit (2 * k)).closedSimplex ^ 3 =
      (Real.sqrt 7 / 12) * (Real.sqrt (aSeq k) / (2 + aSeq k) ^ (3 / 2 : ℝ)) := by
  rw [bisectOrbit_even, volume_map_equiv, Affine.Simplex.diam_closedSimplex_eq_maxEdgeLength,
    Affine.Simplex.maxEdgeLength_map_isometry, ← Affine.Simplex.diam_closedSimplex_eq_maxEdgeLength,
    normalizedVolume_familyE (aSeq_pos k)]

/-- The normalized volume ratio along `E_k` tends to `0`. -/
theorem tendsto_normalizedVolume_zero :
    Tendsto
      (fun k : ℕ ↦
        (bisectOrbit (2 * k)).volume / Metric.diam (bisectOrbit (2 * k)).closedSimplex ^ 3)
      atTop (𝓝 0) := by
  simp_rw [normalizedVolume_bisectOrbit_even]
  have hnum : Tendsto (fun k : ℕ ↦ Real.sqrt (aSeq k)) atTop (𝓝 0) := by
    simpa [Real.sqrt_zero] using tendsto_aSeq_zero.sqrt
  have hden :
      Tendsto (fun k : ℕ ↦ (2 + aSeq k) ^ (3 / 2 : ℝ)) atTop (𝓝 ((2 : ℝ) ^ (3 / 2 : ℝ))) := by
    have hbase : Tendsto (fun k : ℕ ↦ 2 + aSeq k) atTop (𝓝 (2 + 0)) :=
      tendsto_const_nhds.add tendsto_aSeq_zero
    simpa using hbase.rpow_const (Or.inl (by norm_num : (2 : ℝ) + 0 ≠ 0))
  have hden_ne : (2 : ℝ) ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have hlim := (tendsto_const_nhds (x := Real.sqrt 7 / 12)).mul (hnum.div hden hden_ne)
  rw [zero_div, mul_zero] at hlim
  exact hlim.congr fun _ ↦ rfl

/-- The dihedral angle `\delta(a_k)` of `E_k` at `CD` tends to `0`. -/
theorem tendsto_delta_zero : Tendsto (fun k : ℕ ↦ delta (aSeq_pos k)) atTop (𝓝 0) := by
  simp_rw [delta_eq_arctan]
  have harg : Tendsto (fun k : ℕ ↦ Real.sqrt (8 * aSeq k / 7)) atTop (𝓝 0) := by
    have hlin : Tendsto (fun k : ℕ ↦ 8 * aSeq k / 7) atTop (𝓝 0) := by
      have h' := ((tendsto_const_nhds (x := (8 : ℝ))).mul tendsto_aSeq_zero).div_const 7
      rw [mul_zero, zero_div] at h'
      exact h'.congr fun _ ↦ rfl
    have hsq := hlin.sqrt
    rw [Real.sqrt_zero] at hsq
    exact hsq.congr fun _ ↦ rfl
  have hcomp := (Real.continuous_arctan.tendsto 0).comp harg
  rw [Real.arctan_zero] at hcomp
  exact hcomp.congr fun _ ↦ rfl

/-- The cosine `cos(\Theta(a_k))` tends to `-1`. -/
theorem tendsto_cos_Theta_neg_one :
    Tendsto (fun k : ℕ ↦ Real.cos (Theta (aSeq_pos k))) atTop (𝓝 (-1)) := by
  simp_rw [cos_Theta_eq]
  have hnum : Tendsto (fun k : ℕ ↦ 2 * aSeq k - 7) atTop (𝓝 (-7)) := by
    have h' := ((tendsto_const_nhds (x := (2 : ℝ))).mul tendsto_aSeq_zero).sub_const 7
    rw [mul_zero, zero_sub] at h'
    exact h'.congr fun _ ↦ rfl
  have hden_in : Tendsto (fun k : ℕ ↦ (4 * aSeq k + 7) * (8 * aSeq k + 7)) atTop (𝓝 49) := by
    have h4 : Tendsto (fun k : ℕ ↦ 4 * aSeq k + 7) atTop (𝓝 7) := by
      have h' := ((tendsto_const_nhds (x := (4 : ℝ))).mul tendsto_aSeq_zero).add_const 7
      rw [mul_zero, zero_add] at h'
      exact h'.congr fun _ ↦ rfl
    have h8 : Tendsto (fun k : ℕ ↦ 8 * aSeq k + 7) atTop (𝓝 7) := by
      have h' := ((tendsto_const_nhds (x := (8 : ℝ))).mul tendsto_aSeq_zero).add_const 7
      rw [mul_zero, zero_add] at h'
      exact h'.congr fun _ ↦ rfl
    have hm := h4.mul h8
    rw [show (7 : ℝ) * 7 = 49 by norm_num] at hm
    exact hm.congr fun _ ↦ rfl
  have hden :
      Tendsto (fun k : ℕ ↦ Real.sqrt ((4 * aSeq k + 7) * (8 * aSeq k + 7))) atTop (𝓝 7) := by
    have hsq := hden_in.sqrt
    rw [show (49 : ℝ) = 7 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at hsq
    exact hsq.congr fun _ ↦ rfl
  have hdiv := hnum.div hden (by norm_num)
  rw [show (-7 : ℝ) / 7 = -1 by norm_num] at hdiv
  exact hdiv.congr fun _ ↦ rfl

/-- The dihedral angle `\Theta(a_k)` of `O_k` at `MC` tends to `π`. -/
theorem tendsto_Theta_pi : Tendsto (fun k : ℕ ↦ Theta (aSeq_pos k)) atTop (𝓝 Real.pi) := by
  have heq : ∀ k : ℕ, Theta (aSeq_pos k) = Real.arccos (Real.cos (Theta (aSeq_pos k))) := fun k ↦
    (Real.arccos_cos ((familyO (aSeq_pos k)).dihedralAngle_nonneg 1 2)
      ((familyO (aSeq_pos k)).dihedralAngle_le_pi 1 2)).symm
  have hcomp := (Real.continuous_arccos.tendsto (-1)).comp tendsto_cos_Theta_neg_one
  rw [Real.arccos_neg_one] at hcomp
  exact hcomp.congr fun k ↦ (heq k).symm

/-- The `(0, 1)` dihedral angle of `bisectOrbit (2 * k)` equals `\delta(a_k)`. -/
theorem bisectOrbit_even_dihedralAngle_zero_one (k : ℕ) :
    (bisectOrbit (2 * k)).dihedralAngle 0 1 = delta (aSeq_pos k) := by
  rw [bisectOrbit_even, dihedralAngle_map_equiv, delta_def]

/-- The `(1, 2)` dihedral angle of `bisectOrbit (2 * k + 1)` equals `\Theta(a_k)`. -/
theorem bisectOrbit_odd_dihedralAngle_one_two (k : ℕ) :
    (bisectOrbit (2 * k + 1)).dihedralAngle 1 2 = Theta (aSeq_pos k) := by
  rw [bisectOrbit_odd, dihedralAngle_map_equiv, Theta_def]

/-- The longest-edge bisection sequence `bisectOrbit` violates shape regularity. -/
theorem not_isShapeRegularFamily_bisectOrbit : ¬ IsShapeRegularFamily bisectOrbit := by
  rintro ⟨c, hc, hbound⟩
  obtain ⟨k, hk⟩ := (tendsto_normalizedVolume_zero.eventually (gt_mem_nhds hc)).exists
  have hdiam_pos : 0 < Metric.diam (bisectOrbit (2 * k)).closedSimplex := by
    rw [Affine.Simplex.diam_closedSimplex_eq_maxEdgeLength]
    exact (bisectOrbit (2 * k)).maxEdgeLength_pos
  have hpow_pos : 0 < Metric.diam (bisectOrbit (2 * k)).closedSimplex ^ 3 := pow_pos hdiam_pos 3
  have hle := (le_div_iff₀ hpow_pos).mpr (hbound (2 * k))
  linarith

/-- The longest-edge bisection sequence `bisectOrbit` violates the minimum-angle condition. -/
theorem not_hasMinAngleBound_bisectOrbit : ¬ HasMinAngleBound bisectOrbit := by
  rintro ⟨α₀, hα₀, hbound⟩
  obtain ⟨k, hk⟩ := (tendsto_delta_zero.eventually (gt_mem_nhds hα₀)).exists
  have hle := (hbound (2 * k)).2 0 1 (by decide)
  rw [bisectOrbit_even_dihedralAngle_zero_one] at hle
  linarith

/-- The longest-edge bisection sequence `bisectOrbit` violates the maximum-angle condition. -/
theorem not_hasMaxAngleBound_bisectOrbit : ¬ HasMaxAngleBound bisectOrbit := by
  rintro ⟨α₁, hα₁, hbound⟩
  obtain ⟨k, hk⟩ := (tendsto_Theta_pi.eventually (lt_mem_nhds hα₁)).exists
  have hle := (hbound (2 * k + 1)).2 1 2 (by decide)
  rw [bisectOrbit_odd_dihedralAngle_one_two] at hle
  linarith

/-- Three simultaneous failures: the admissible longest-edge bisection sequence `bisectOrbit`
starting from `E(1)` violates shape regularity, the tetrahedral minimum-angle condition, and the
tetrahedral maximum-angle condition simultaneously. -/
theorem three_simultaneous_failures :
    ¬ IsShapeRegularFamily bisectOrbit ∧
      ¬ HasMinAngleBound bisectOrbit ∧
      ¬ HasMaxAngleBound bisectOrbit :=
  ⟨not_isShapeRegularFamily_bisectOrbit,
   not_hasMinAngleBound_bisectOrbit,
   not_hasMaxAngleBound_bisectOrbit⟩

private lemma tendsto_arctan_div_self_one :
    Tendsto (fun u : ℝ ↦ Real.arctan u / u) (𝓝[≠] 0) (𝓝 1) := by
  have hderiv : HasDerivAt Real.arctan 1 0 := by
    simpa using Real.hasDerivAt_arctan 0
  exact (hasDerivAt_iff_tendsto_slope.mp hderiv).congr fun _ ↦ by simp [slope_def_field]

private lemma tendsto_arcsin_div_self_one :
    Tendsto (fun u : ℝ ↦ Real.arcsin u / u) (𝓝[≠] 0) (𝓝 1) := by
  have hderiv : HasDerivAt Real.arcsin 1 0 := by
    simpa using Real.hasDerivAt_arcsin (x := 0) (by norm_num) (by norm_num)
  exact (hasDerivAt_iff_tendsto_slope.mp hderiv).congr fun _ ↦ by simp [slope_def_field]

/-- Asymptotic equivalence `\arctan(√(8a / 7)) ~ √(8 / 7) * √a` as `a → 0⁺`. -/
theorem arctan_sqrt_isEquivalent :
    (fun a : ℝ ↦ Real.arctan (Real.sqrt (8 * a / 7))) ~[𝓝[>] 0]
      (fun a : ℝ ↦ Real.sqrt (8 / 7) * Real.sqrt a) := by
  let u : ℝ → ℝ := fun a ↦ Real.sqrt (8 * a / 7)
  have hu_tendsto : Tendsto u (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : Continuous (fun a : ℝ ↦ 8 * a / 7) := by fun_prop
      have h0 : Tendsto (fun a : ℝ ↦ 8 * a / 7) (𝓝 0) (𝓝 0) := by
        simpa using hcont.tendsto 0
      have hlin : Tendsto (fun a : ℝ ↦ 8 * a / 7) (𝓝[>] 0) (𝓝 0) :=
        h0.mono_left nhdsWithin_le_nhds
      have hsq := hlin.sqrt
      rw [Real.sqrt_zero] at hsq
      exact hsq.congr fun _ ↦ rfl
    · exact eventually_nhdsWithin_of_forall fun a (ha : 0 < a) ↦
        (Real.sqrt_pos.mpr (by positivity)).ne'
  have hratio : Tendsto (fun a : ℝ ↦ Real.arctan (u a) / (Real.sqrt (8 / 7) * Real.sqrt a))
      (𝓝[>] 0) (𝓝 1) := by
    refine (tendsto_arctan_div_self_one.comp hu_tendsto).congr' ?_
    refine eventually_nhdsWithin_of_forall fun a (ha : 0 < a) ↦ ?_
    dsimp only [Function.comp, u]
    rw [show 8 * a / 7 = (8 / 7) * a by ring, Real.sqrt_mul (by norm_num)]
  exact Asymptotics.isEquivalent_of_tendsto_one hratio

/-- Asymptotic equivalence `π - \arccos((2a - 7) / √((4a + 7)(8a + 7))) ~ (4 / √7) * √a` as
`a → 0⁺`. -/
theorem pi_sub_arccos_isEquivalent :
    (fun a : ℝ ↦ Real.pi - Real.arccos ((2 * a - 7) / Real.sqrt ((4 * a + 7) * (8 * a + 7))))
      ~[𝓝[>] 0]
      (fun a : ℝ ↦ (4 / Real.sqrt 7) * Real.sqrt a) := by
  let u : ℝ → ℝ := fun a ↦ Real.sqrt (28 * a * (a + 4) / ((4 * a + 7) * (8 * a + 7)))
  have hu_tendsto : Tendsto u (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : ContinuousAt (fun a : ℝ ↦ 28 * a * (a + 4) / ((4 * a + 7) * (8 * a + 7))) 0 :=
        ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
      have h0 : Tendsto (fun a : ℝ ↦ 28 * a * (a + 4) / ((4 * a + 7) * (8 * a + 7)))
          (𝓝[>] 0) (𝓝 0) := by
        have h' := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
        rw [show (28 : ℝ) * 0 * (0 + 4) / ((4 * 0 + 7) * (8 * 0 + 7)) = 0 by norm_num] at h'
        exact h'
      have hsq := h0.sqrt
      rw [Real.sqrt_zero] at hsq
      exact hsq.congr fun _ ↦ rfl
    · exact eventually_nhdsWithin_of_forall fun a (ha : 0 < a) ↦
        (Real.sqrt_pos.mpr (by positivity)).ne'
  have h1 : Tendsto (fun a : ℝ ↦ Real.arcsin (u a) / u a) (𝓝[>] 0) (𝓝 1) :=
    tendsto_arcsin_div_self_one.comp hu_tendsto
  have h2 : Tendsto (fun a : ℝ ↦ u a / ((4 / Real.sqrt 7) * Real.sqrt a)) (𝓝[>] 0) (𝓝 1) := by
    have hlim : Tendsto
        (fun a : ℝ ↦ Real.sqrt (49 * (a + 4) / (4 * (4 * a + 7) * (8 * a + 7))))
        (𝓝[>] 0) (𝓝 1) := by
      have hcont : ContinuousAt (fun a : ℝ ↦ 49 * (a + 4) / (4 * (4 * a + 7) * (8 * a + 7))) 0 :=
        ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
      have h0 : Tendsto (fun a : ℝ ↦ 49 * (a + 4) / (4 * (4 * a + 7) * (8 * a + 7)))
          (𝓝[>] 0) (𝓝 1) := by
        have h' := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
        rw [show (49 : ℝ) * (0 + 4) / (4 * (4 * 0 + 7) * (8 * 0 + 7)) = 1 by norm_num] at h'
        exact h'
      have hsq := h0.sqrt
      rw [Real.sqrt_one] at hsq
      exact hsq.congr fun _ ↦ rfl
    refine hlim.congr' (eventually_nhdsWithin_of_forall fun a (ha : 0 < a) ↦ ?_)
    dsimp only
    have hcoeff : 4 / Real.sqrt 7 = Real.sqrt (16 / 7) := by
      rw [Real.sqrt_div (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [hcoeff, ← Real.sqrt_mul (by norm_num)]
    dsimp only [u]
    rw [← Real.sqrt_div (by positivity)]
    congr 1
    field_simp [ha.ne']
    ring
  have hprod : Tendsto (fun a : ℝ ↦ Real.arcsin (u a) / ((4 / Real.sqrt 7) * Real.sqrt a))
      (𝓝[>] 0) (𝓝 1) := by
    have hmul : Tendsto (fun a : ℝ ↦
        (Real.arcsin (u a) / u a) * (u a / ((4 / Real.sqrt 7) * Real.sqrt a)))
        (𝓝[>] 0) (𝓝 (1 * 1)) := h1.mul h2
    rw [mul_one] at hmul
    refine hmul.congr' (eventually_nhdsWithin_of_forall fun a (ha : 0 < a) ↦ ?_)
    dsimp only
    have hua : u a ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hua]
  have hIoo : Set.Ioo (0 : ℝ) (7 / 2) ∈ 𝓝[>] (0 : ℝ) :=
    inter_mem_nhdsWithin (Set.Ioi (0 : ℝ)) (Iio_mem_nhds (by norm_num))
  have hratio : Tendsto
      (fun a : ℝ ↦
        (Real.pi - Real.arccos ((2 * a - 7) / Real.sqrt ((4 * a + 7) * (8 * a + 7)))) /
          ((4 / Real.sqrt 7) * Real.sqrt a))
      (𝓝[>] 0) (𝓝 1) := by
    refine hprod.congr' (eventually_of_mem hIoo fun a ha ↦ ?_)
    dsimp only
    rcases ha with ⟨ha0, ha72⟩
    have hden_pos : 0 < (4 * a + 7) * (8 * a + 7) := by positivity
    have hneg_eq :
        Real.pi - Real.arccos ((2 * a - 7) / Real.sqrt ((4 * a + 7) * (8 * a + 7))) =
          Real.arccos ((7 - 2 * a) / Real.sqrt ((4 * a + 7) * (8 * a + 7))) := by
      rw [show (7 - 2 * a) / Real.sqrt ((4 * a + 7) * (8 * a + 7)) =
        -((2 * a - 7) / Real.sqrt ((4 * a + 7) * (8 * a + 7))) by ring, Real.arccos_neg]
    have hnonneg : 0 ≤ (7 - 2 * a) / Real.sqrt ((4 * a + 7) * (8 * a + 7)) :=
      div_nonneg (by linarith) (Real.sqrt_nonneg _)
    rw [hneg_eq, Real.arccos_eq_arcsin hnonneg]
    have hsin : 1 - ((7 - 2 * a) / Real.sqrt ((4 * a + 7) * (8 * a + 7))) ^ 2 =
        28 * a * (a + 4) / ((4 * a + 7) * (8 * a + 7)) := by
      rw [div_pow, Real.sq_sqrt hden_pos.le]
      field_simp [hden_pos.ne']
      ring
    rw [hsin]
  exact Asymptotics.isEquivalent_of_tendsto_one hratio

/-- Asymptotic equivalence `\delta(a) ~ √(8 / 7) * √a` as `a → 0⁺` for any function agreeing
with `\delta` on `(0, ∞)`. -/
theorem delta_isEquivalent_of_eqOn (f : ℝ → ℝ) (hf : ∀ a (ha : 0 < a), f a = delta ha) :
    f ~[𝓝[>] 0] (fun a : ℝ ↦ Real.sqrt (8 / 7) * Real.sqrt a) := by
  refine arctan_sqrt_isEquivalent.congr_left ?_
  exact eventually_nhdsWithin_of_forall fun a (ha : 0 < a) ↦
    ((hf a ha).trans (delta_eq_arctan ha)).symm

/-- Asymptotic equivalence `π - \Theta(a) ~ (4 / √7) * √a` as `a → 0⁺` for any function agreeing
with `π - \Theta` on `(0, ∞)`. -/
theorem pi_sub_Theta_isEquivalent_of_eqOn (f : ℝ → ℝ)
    (hf : ∀ a (ha : 0 < a), f a = Real.pi - Theta ha) :
    f ~[𝓝[>] 0] (fun a : ℝ ↦ (4 / Real.sqrt 7) * Real.sqrt a) := by
  refine pi_sub_arccos_isEquivalent.congr_left ?_
  exact eventually_nhdsWithin_of_forall fun a (ha : 0 < a) ↦ by
    rw [hf a ha, Theta_eq_arccos ha]

/-- Sequential decay rate `|E_k| / h_{E_k}³ ~ (√7 / (12 · 2^{3/2})) · 2^{-k/2}`. -/
theorem isEquivalent_normalizedVolume_seq :
    (fun k : ℕ ↦
        (bisectOrbit (2 * k)).volume / Metric.diam (bisectOrbit (2 * k)).closedSimplex ^ 3)
      ~[atTop]
      (fun k : ℕ ↦ (Real.sqrt 7 / (12 * (2 : ℝ) ^ (3 / 2 : ℝ))) * (2 : ℝ) ^ (-(k : ℝ) / 2)) := by
  have hden :
      Tendsto (fun k : ℕ ↦ (2 + aSeq k) ^ (3 / 2 : ℝ)) atTop (𝓝 ((2 : ℝ) ^ (3 / 2 : ℝ))) := by
    simpa using (tendsto_const_nhds.add tendsto_aSeq_zero).rpow_const
      (Or.inl (by norm_num : (2 : ℝ) + 0 ≠ 0))
  have hratio : Tendsto
      (fun k : ℕ ↦
        ((bisectOrbit (2 * k)).volume / Metric.diam (bisectOrbit (2 * k)).closedSimplex ^ 3) /
          ((Real.sqrt 7 / (12 * (2 : ℝ) ^ (3 / 2 : ℝ))) * (2 : ℝ) ^ (-(k : ℝ) / 2)))
      atTop (𝓝 1) := by
    have hdiv : Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ (3 / 2 : ℝ) / (2 + aSeq k) ^ (3 / 2 : ℝ))
        atTop (𝓝 1) := by
      have hne : (2 : ℝ) ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
      have hdiv' := (tendsto_const_nhds (x := (2 : ℝ) ^ (3 / 2 : ℝ))).div hden hne
      rw [div_self hne] at hdiv'
      exact hdiv'.congr fun _ ↦ rfl
    refine hdiv.congr fun k ↦ ?_
    rw [normalizedVolume_bisectOrbit_even, ← sqrt_aSeq_eq_rpow]
    have hsq7 : Real.sqrt 7 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hsqa : Real.sqrt (aSeq k) ≠ 0 := (Real.sqrt_pos.mpr (aSeq_pos k)).ne'
    have h2 : (2 : ℝ) ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    have h2a : (2 + aSeq k) ^ (3 / 2 : ℝ) ≠ 0 :=
      (Real.rpow_pos_of_pos (by linarith [aSeq_pos k]) _).ne'
    field_simp [hsq7, hsqa, h2, h2a]
  exact Asymptotics.isEquivalent_of_tendsto_one hratio

/-- Sequential decay rate `\delta(a_k) ~ √(8 / 7) · 2^{-k/2}`. -/
theorem isEquivalent_delta_seq :
    (fun k : ℕ ↦ delta (aSeq_pos k)) ~[atTop]
      (fun k : ℕ ↦ Real.sqrt (8 / 7) * (2 : ℝ) ^ (-(k : ℝ) / 2)) := by
  have hc := arctan_sqrt_isEquivalent.comp_tendsto tendsto_aSeq_zero_nhdsGT
  refine (hc.congr_left (Eventually.of_forall fun k ↦ ?_)).congr_right
    (Eventually.of_forall fun k ↦ ?_)
  · exact (delta_eq_arctan (aSeq_pos k)).symm
  · dsimp only [Function.comp]
    rw [sqrt_aSeq_eq_rpow]

/-- Sequential decay rate `π - \Theta(a_k) ~ (4 / √7) · 2^{-k/2}`. -/
theorem isEquivalent_pi_sub_Theta_seq :
    (fun k : ℕ ↦ Real.pi - Theta (aSeq_pos k)) ~[atTop]
      (fun k : ℕ ↦ (4 / Real.sqrt 7) * (2 : ℝ) ^ (-(k : ℝ) / 2)) := by
  have hc := pi_sub_arccos_isEquivalent.comp_tendsto tendsto_aSeq_zero_nhdsGT
  refine (hc.congr_left (Eventually.of_forall fun k ↦ ?_)).congr_right
    (Eventually.of_forall fun k ↦ ?_)
  · dsimp only [Function.comp]
    rw [Theta_eq_arccos (aSeq_pos k)]
  · dsimp only [Function.comp]
    rw [sqrt_aSeq_eq_rpow]

/-- Ratio limit `\delta(a_k) / (√(8 / 7) · √(a_k)) → 1`. -/
theorem tendsto_delta_div_sqrt :
    Tendsto (fun k : ℕ ↦ delta (aSeq_pos k) / (Real.sqrt (8 / 7) * Real.sqrt (aSeq k)))
      atTop (𝓝 1) := by
  have heq : (fun k : ℕ ↦ delta (aSeq_pos k)) ~[atTop]
      (fun k : ℕ ↦ Real.sqrt (8 / 7) * Real.sqrt (aSeq k)) := by
    simpa only [sqrt_aSeq_eq_rpow] using isEquivalent_delta_seq
  refine (Asymptotics.isEquivalent_iff_tendsto_one (Eventually.of_forall fun k ↦ ?_)).mp heq
  exact mul_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne' (Real.sqrt_pos.mpr (aSeq_pos k)).ne'

/-- Ratio limit `(π - \Theta(a_k)) / ((4 / √7) · √(a_k)) → 1`. -/
theorem tendsto_pi_sub_Theta_div_sqrt :
    Tendsto
      (fun k : ℕ ↦ (Real.pi - Theta (aSeq_pos k)) / ((4 / Real.sqrt 7) * Real.sqrt (aSeq k)))
      atTop (𝓝 1) := by
  have heq : (fun k : ℕ ↦ Real.pi - Theta (aSeq_pos k)) ~[atTop]
      (fun k : ℕ ↦ (4 / Real.sqrt 7) * Real.sqrt (aSeq k)) := by
    simpa only [sqrt_aSeq_eq_rpow] using isEquivalent_pi_sub_Theta_seq
  refine (Asymptotics.isEquivalent_iff_tendsto_one (Eventually.of_forall fun k ↦ ?_)).mp heq
  exact mul_ne_zero (div_ne_zero (by norm_num) (Real.sqrt_pos.mpr (by norm_num)).ne')
    (Real.sqrt_pos.mpr (aSeq_pos k)).ne'

end FailureAndAsymptotics

end Papers.arxiv_2608_23139
