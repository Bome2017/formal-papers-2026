module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunjiang Jiang, "A 0.41275 lower bound for
   the three-dimensional Blaschke--Lebesgue problem", arXiv:2610.13964v1,
   https://arxiv.org/abs/2610.13964v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.ConstantWidth.Basic
public import Papers.arxiv_2610_13964.Constants
public import Papers.arxiv_2610_13964.EdgeAngles
public import Papers.arxiv_2610_13964.EdgeCalculus
public import Papers.arxiv_2610_13964.TetrahedronAndFaces

import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Edge Spindles and Face-Edge Orthonormal Frame (`arXiv:2610.13964`, Section 5)

Formalization of the 3D edge spindle containment in `K` (Section 5.1), the edge orthonormal
frame `(e, n_1, n_2)`, cylindrical containment in the exterior edge normal-cone wedge, and the
planar circumcenter decomposition in the face-edge frame (Section 5.3) from Yunjiang Jiang,
*A $0.41275$ lower bound for the three-dimensional Blaschke--Lebesgue problem*
(`Blaschke_Lebesgue_ANALYTIC_FINAL.tex`, lines 384--476).

## Main declarations

- **Edge frame & containment (`Section 5.1`)**: `Papers.«arxiv-2610.13964».edgeMidpoint`,
  `Papers.«arxiv-2610.13964».edgeUnitVec`,
  `Papers.«arxiv-2610.13964».spindle_mem_of_hasConstantWidth`.
- **Face-edge orthonormal frame (`Section 5.3`)**: `Papers.«arxiv-2610.13964».edgeOrthoNormal`,
  `Papers.«arxiv-2610.13964».edgeOrthonormalBasis`,
  `Papers.«arxiv-2610.13964».mem_edgeWedgeOpen_of_cyl`,
  `Papers.«arxiv-2610.13964».faceCircumcenter_mem_faceOpposite`,
  `Papers.«arxiv-2610.13964».faceCircumcenter_eq_midpoint_add_k`.

## Source correspondence

Source: `Blaschke_Lebesgue_ANALYTIC_FINAL.tex`:
- Section 5.1 (lines 386--401): `edgeMidpoint`, `edgeUnitVec`,
  `spindle_mem_of_hasConstantWidth`.
- Section 5.3 (lines 452--476): `edgeOrthoNormal`, `edgeOrthonormalBasis`,
  `mem_edgeWedgeOpen_of_cyl`, `faceCircumcenter_eq_midpoint_add_k`.
-/

@[expose] public section

namespace Papers.arxiv_2610_13964

open Filter MeasureTheory Set
open scoped RealInnerProductSpace Topology

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Edge midpoint, unit edge vector, and 3D spindle containment (`Section 5.1`) -/

/-- Midpoint `(1 / 2) • (T.points i + T.points j)` of the edge between vertices `i` and `j`. -/
noncomputable def edgeMidpoint (T : Affine.Simplex ℝ E3 3) (i j : Fin 4) : E3 :=
  (1 / 2 : ℝ) • (T.points i + T.points j)

/-- Definitional unfolding of `edgeMidpoint`. -/
theorem edgeMidpoint_def (T : Affine.Simplex ℝ E3 3) (i j : Fin 4) :
    edgeMidpoint T i j = (1 / 2 : ℝ) • (T.points i + T.points j) := rfl

/-- Unit vector `(dist (T.points i) (T.points j))⁻¹ • (T.points j - T.points i)` along edge `(i,
j)`.
-/
noncomputable def edgeUnitVec (T : Affine.Simplex ℝ E3 3) (i j : Fin 4) : E3 :=
  (dist (T.points i) (T.points j))⁻¹ • (T.points j - T.points i)

/-- Definitional unfolding of `edgeUnitVec`. -/
theorem edgeUnitVec_def (T : Affine.Simplex ℝ E3 3) (i j : Fin 4) :
    edgeUnitVec T i j = (dist (T.points i) (T.points j))⁻¹ • (T.points j - T.points i) := rfl

/-- Positivity of the edge length `dist (T.points i) (T.points j)` for `i ≠ j`. -/
lemma dist_edge_pos (T : Affine.Simplex ℝ E3 3) {i j : Fin 4} (hij : i ≠ j) :
    0 < dist (T.points i) (T.points j) :=
  dist_pos.mpr (T.independent.injective.ne hij)

/-- The unit edge vector `edgeUnitVec T i j` has Euclidean norm `1`. -/
lemma norm_edgeUnitVec (T : Affine.Simplex ℝ E3 3) {i j : Fin 4} (hij : i ≠ j) :
    ‖edgeUnitVec T i j‖ = 1 := by
  have hd : 0 < dist (T.points i) (T.points j) := dist_edge_pos T hij
  rw [edgeUnitVec_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd.le), ← dist_eq_norm',
    inv_mul_cancel₀ hd.ne']

/-- Expressing vertex `i` as `edgeMidpoint T i j - (ℓ / 2) • edgeUnitVec T i j`. -/
lemma point_i_eq_midpoint_sub (T : Affine.Simplex ℝ E3 3) {i j : Fin 4} (hij : i ≠ j) :
    T.points i = edgeMidpoint T i j - (dist (T.points i) (T.points j) / 2) • edgeUnitVec T i j := by
  have hd : dist (T.points i) (T.points j) ≠ 0 := (dist_edge_pos T hij).ne'
  rw [edgeMidpoint_def, edgeUnitVec_def, smul_smul,
    show dist (T.points i) (T.points j) / 2 * (dist (T.points i) (T.points j))⁻¹ = 1 / 2 by
      field_simp]
  module

/-- Expressing vertex `j` as `edgeMidpoint T i j + (ℓ / 2) • edgeUnitVec T i j`. -/
lemma point_j_eq_midpoint_add (T : Affine.Simplex ℝ E3 3) {i j : Fin 4} (hij : i ≠ j) :
    T.points j = edgeMidpoint T i j + (dist (T.points i) (T.points j) / 2) • edgeUnitVec T i j := by
  have hd : dist (T.points i) (T.points j) ≠ 0 := (dist_edge_pos T hij).ne'
  rw [edgeMidpoint_def, edgeUnitVec_def, smul_smul,
    show dist (T.points i) (T.points j) / 2 * (dist (T.points i) (T.points j))⁻¹ = 1 / 2 by
      field_simp]
  module

/-- Every unit ball containing the edge endpoints `T.points i` and `T.points j` contains the 3D
spindle `{m + z • e + t • v : |z| ≤ ℓ / 2, v ⊥ e, ‖v‖ = 1, 0 ≤ t ≤ t_0(z)}`, and hence any
width-one convex body `K` containing `T.points i` and `T.points j` contains it (`Section 5.1`). -/
theorem spindle_mem_of_hasConstantWidth {K : ConvexBody E3} (hw : K.HasConstantWidth 1)
    (T : Affine.Simplex ℝ E3 3) {i j : Fin 4} (hij : i ≠ j)
    (hi : T.points i ∈ (K : Set E3)) (hj : T.points j ∈ (K : Set E3))
    {v : E3} (hv_norm : ‖v‖ = 1) (hv_orth : ⟪v, edgeUnitVec T i j⟫ = 0)
    {z t : ℝ} (hz : |z| ≤ dist (T.points i) (T.points j) / 2)
    (ht0 : 0 ≤ t) (ht1 : t ≤ tZero (dist (T.points i) (T.points j)) z) :
    edgeMidpoint T i j + z • edgeUnitVec T i j + t • v ∈ (K : Set E3) := by
  set ℓ := dist (T.points i) (T.points j)
  set m := edgeMidpoint T i j
  set e := edgeUnitVec T i j
  have hℓ_pos : 0 < ℓ := dist_edge_pos T hij
  have he_norm : ‖e‖ = 1 := norm_edgeUnitVec T hij
  have hdiam : Metric.diam (K : Set E3) = 1 := hw.diam_coe
  have hℓ_le : ℓ ≤ 1 := hdiam ▸ Metric.dist_le_diam_of_mem K.isCompact.isBounded hi hj
  change m + z • e + t • v ∈ K
  rw [hw.mem_iff_forall_dist_le]
  intro y hy
  have hyi : ‖y - T.points i‖ ≤ 1 := by
    rw [← dist_eq_norm]; exact hdiam ▸ Metric.dist_le_diam_of_mem K.isCompact.isBounded hy hi
  have hyj : ‖y - T.points j‖ ≤ 1 := by
    rw [← dist_eq_norm]; exact hdiam ▸ Metric.dist_le_diam_of_mem K.isCompact.isBounded hy hj
  set w := y - m
  set q := ⟪w, e⟫
  set wPerp := w - q • e
  have hwi : y - T.points i = w + (ℓ / 2) • e := by
    rw [point_i_eq_midpoint_sub T hij]; simp [w, m, e]; abel
  have hwj : y - T.points j = w - (ℓ / 2) • e := by
    rw [point_j_eq_midpoint_add T hij]; simp [w, m, e]; abel
  have hsq_i : ‖w‖ ^ 2 + ℓ * q + ℓ ^ 2 / 4 ≤ 1 := by
    have h1 : ‖w + (ℓ / 2) • e‖ ^ 2 ≤ 1 := by
      rw [← hwi]; nlinarith [hyi, norm_nonneg (y - T.points i)]
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg (by positivity),
      he_norm, mul_one] at h1
    linarith [show 2 * (ℓ / 2 * q) = ℓ * q by ring, show (ℓ / 2) ^ 2 = ℓ ^ 2 / 4 by ring]
  have hsq_j : ‖w‖ ^ 2 - ℓ * q + ℓ ^ 2 / 4 ≤ 1 := by
    have h1 : ‖w - (ℓ / 2) • e‖ ^ 2 ≤ 1 := by
      rw [← hwj]; nlinarith [hyj, norm_nonneg (y - T.points j)]
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg (by positivity),
      he_norm, mul_one] at h1
    linarith [show 2 * (ℓ / 2 * q) = ℓ * q by ring, show (ℓ / 2) ^ 2 = ℓ ^ 2 / 4 by ring]
  have hw_abs : ‖w‖ ^ 2 + ℓ * |q| ≤ bEdge ℓ ^ 2 := by
    rw [bEdge_sq (by nlinarith)]
    rcases le_total 0 q with hq | hq
    · rw [abs_of_nonneg hq]; linarith
    · rw [abs_of_nonpos hq]; linarith
  have hw_orth : ⟪wPerp, e⟫ = 0 := by
    simp only [wPerp, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he_norm,
      one_pow, mul_one, q, sub_self]
  have hw_pyth : ‖w‖ ^ 2 = q ^ 2 + ‖wPerp‖ ^ 2 := by
    have hw_split : w = q • e + wPerp := by simp [wPerp]
    conv_lhs => rw [hw_split]
    rw [norm_add_sq_real, real_inner_smul_left, real_inner_comm wPerp e, hw_orth, mul_zero,
      mul_zero, add_zero, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, he_norm, one_pow, mul_one]
  have hperp_sq : ‖wPerp‖ ^ 2 + q ^ 2 + ℓ * |q| ≤ bEdge ℓ ^ 2 := by linarith
  have hperp_le_b : ‖wPerp‖ ≤ bEdge ℓ := by
    have h1 : ‖wPerp‖ ^ 2 ≤ bEdge ℓ ^ 2 := by
      nlinarith [sq_nonneg q, mul_nonneg hℓ_pos.le (abs_nonneg q)]
    nlinarith [norm_nonneg wPerp, bEdge_nonneg ℓ]
  have hdiff : (m + z • e + t • v) - y = (z - q) • e + (t • v - wPerp) := by
    simp only [w, wPerp]; module
  have horth_diff : ⟪(z - q) • e, t • v - wPerp⟫ = 0 := by
    rw [real_inner_smul_left, inner_sub_right, real_inner_smul_right, real_inner_comm v e, hv_orth,
      real_inner_comm wPerp e, hw_orth]
    ring
  have hnorm_diff_sq : ‖(m + z • e + t • v) - y‖ ^ 2 = (z - q) ^ 2 + ‖t • v - wPerp‖ ^ 2 := by
    rw [hdiff, norm_add_sq_real, horth_diff, mul_zero, add_zero, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs, he_norm, one_pow, mul_one]
  have hperp_tri : ‖t • v - wPerp‖ ≤ tZero ℓ z + ‖wPerp‖ := by
    calc ‖t • v - wPerp‖ ≤ ‖t • v‖ + ‖wPerp‖ := norm_sub_le _ _
      _ = t + ‖wPerp‖ := by rw [norm_smul, Real.norm_of_nonneg ht0, hv_norm, mul_one]
      _ ≤ tZero ℓ z + ‖wPerp‖ := by linarith
  have hz_sq : z ^ 2 ≤ 1 := by
    have : |z| ≤ 1 := hz.trans (by linarith)
    nlinarith [abs_nonneg z, sq_abs z]
  have ht0_add_b : tZero ℓ z + bEdge ℓ = Real.sqrt (1 - z ^ 2) := by
    rw [tZero_def]; ring
  have hspindle_unit : z ^ 2 + (tZero ℓ z + bEdge ℓ) ^ 2 = 1 := by
    rw [ht0_add_b, Real.sq_sqrt (by linarith)]; ring
  have hzq : -(ℓ * |q|) ≤ 2 * z * q := by
    have h1 : |2 * z * q| ≤ ℓ * |q| := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      nlinarith [abs_nonneg q]
    linarith [neg_abs_le (2 * z * q)]
  have hsq_le : (z - q) ^ 2 + (tZero ℓ z + ‖wPerp‖) ^ 2 ≤ 1 := by
    have ht0_nn : 0 ≤ tZero ℓ z := tZero_nonneg hz
    have hprod : q ^ 2 + ℓ * |q| ≤ (bEdge ℓ - ‖wPerp‖) * (2 * tZero ℓ z + bEdge ℓ + ‖wPerp‖) := by
      have hsub_nn : 0 ≤ bEdge ℓ - ‖wPerp‖ := sub_nonneg.mpr hperp_le_b
      calc q ^ 2 + ℓ * |q| ≤ bEdge ℓ ^ 2 - ‖wPerp‖ ^ 2 := by linarith
        _ = (bEdge ℓ - ‖wPerp‖) * (bEdge ℓ + ‖wPerp‖) := by ring
        _ ≤ (bEdge ℓ - ‖wPerp‖) * (2 * tZero ℓ z + bEdge ℓ + ‖wPerp‖) :=
            mul_le_mul_of_nonneg_left (by linarith) hsub_nn
    nlinarith
  have hfinal_sq : ‖(m + z • e + t • v) - y‖ ^ 2 ≤ 1 := by
    rw [hnorm_diff_sq]
    have h1 : ‖t • v - wPerp‖ ^ 2 ≤ (tZero ℓ z + ‖wPerp‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hperp_tri 2
    linarith
  have hfinal_norm : ‖(m + z • e + t • v) - y‖ ≤ 1 :=
    calc ‖(m + z • e + t • v) - y‖
        = Real.sqrt (‖(m + z • e + t • v) - y‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hfinal_sq
      _ = 1 := Real.sqrt_one
  change dist (m + z • e + t • v) y ≤ 1
  rw [dist_eq_norm]
  exact hfinal_norm

/-! ### 2. Face-edge frame, spherical triangle projection, and flank containment (`Section 5.3`) -/

private lemma faceOutNormal_eq_outwardUnitNormal (T : Affine.Simplex ℝ E3 3) (k : Fin 4) :
    faceOutNormal T k = T.outwardUnitNormal k := by
  rw [faceOutNormal_def, T.norm_barycentricGrad k, inv_inv,
    T.outwardUnitNormal_eq_neg_height_smul_barycentricGrad k, neg_smul]

/-- Orthogonality of `faceOutNormal T k` to `edgeUnitVec T i j`. -/
lemma inner_faceOutNormal_edgeUnitVec (T : Affine.Simplex ℝ E3 3)
    {i j k : Fin 4} (hki : k ≠ i) (hkj : k ≠ j) :
    ⟪faceOutNormal T k, edgeUnitVec T i j⟫ = 0 := by
  obtain ⟨mi, hmi⟩ := Fin.exists_succAbove_eq hki.symm
  obtain ⟨mj, hmj⟩ := Fin.exists_succAbove_eq hkj.symm
  have hpi : (T.faceOpposite k).points mi = T.points i := by
    simp [Affine.Simplex.faceOpposite_point_eq_point_succAbove, hmi]
  have hpj : (T.faceOpposite k).points mj = T.points j := by
    simp [Affine.Simplex.faceOpposite_point_eq_point_succAbove, hmj]
  rw [edgeUnitVec_def, real_inner_smul_right, ← hpi, ← hpj,
    inner_faceOutNormal_faceOpposite_points_sub, mul_zero]

/-- Inner product of `faceOutNormal T k` with `edgeMidpoint T i j` equals `faceHeightOrigin T k`. -/
lemma inner_faceOutNormal_midpoint (T : Affine.Simplex ℝ E3 3)
    {i j k : Fin 4} (hki : k ≠ i) (hkj : k ≠ j) :
    ⟪faceOutNormal T k, edgeMidpoint T i j⟫ = faceHeightOrigin T k := by
  obtain ⟨mi, hmi⟩ := Fin.exists_succAbove_eq hki.symm
  obtain ⟨mj, hmj⟩ := Fin.exists_succAbove_eq hkj.symm
  have hpi : (T.faceOpposite k).points mi = T.points i := by
    simp [Affine.Simplex.faceOpposite_point_eq_point_succAbove, hmi]
  have hpj : (T.faceOpposite k).points mj = T.points j := by
    simp [Affine.Simplex.faceOpposite_point_eq_point_succAbove, hmj]
  rw [edgeMidpoint_def, real_inner_smul_right, inner_add_right, ← hpi, ← hpj,
    inner_faceOutNormal_faceOpposite_point, inner_faceOutNormal_faceOpposite_point]
  ring

private lemma inner_faceOutNormal_opposite_sub_midpoint (T : Affine.Simplex ℝ E3 3)
    {i j k : Fin 4} (hki : k ≠ i) (hkj : k ≠ j) :
    ⟪faceOutNormal T k, T.points k - edgeMidpoint T i j⟫ = -T.height k := by
  rw [inner_sub_right, inner_faceOutNormal_eq, T.barycentricAffine_points]
  simp only [↓reduceIte, mul_one, inner_faceOutNormal_midpoint T hki hkj]
  ring

private lemma inner_faceOutNormal_other_sub_midpoint (T : Affine.Simplex ℝ E3 3)
    {i j k l : Fin 4} (hki : k ≠ i) (hkj : k ≠ j) (hkl : k ≠ l) :
    ⟪faceOutNormal T k, T.points l - edgeMidpoint T i j⟫ = 0 := by
  rw [inner_sub_right, inner_faceOutNormal_eq, T.barycentricAffine_points,
    ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hkl),
    mul_zero, sub_zero, inner_faceOutNormal_midpoint T hki hkj, sub_self]

/-- Second orthonormal normal vector `n₂` in the plane orthogonal to edge `(i, j)`, chosen so that
`faceOutNormal T l = cos β_e • faceOutNormal T k + sin β_e • n₂` where `β_e = extDihedralAngle T k
l`.
-/
noncomputable def edgeOrthoNormal (T : Affine.Simplex ℝ E3 3) (k l : Fin 4) : E3 :=
  (Real.sin (extDihedralAngle T k l))⁻¹ •
    (faceOutNormal T l - Real.cos (extDihedralAngle T k l) • faceOutNormal T k)

/-- The second edge orthonormal vector `edgeOrthoNormal T k l` has Euclidean norm `1`. -/
lemma norm_edgeOrthoNormal (T : Affine.Simplex ℝ E3 3) {k l : Fin 4} (hkl : k ≠ l) :
    ‖edgeOrthoNormal T k l‖ = 1 := by
  set β := extDihedralAngle T k l
  have hβ_pos : 0 < β := extDihedralAngle_pos T hkl
  have hβ_lt : β < Real.pi := extDihedralAngle_lt_pi T hkl
  have hsin_pos : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi hβ_pos hβ_lt
  have hcos : ⟪faceOutNormal T k, faceOutNormal T l⟫ = Real.cos β := by
    rw [faceOutNormal_eq_outwardUnitNormal, faceOutNormal_eq_outwardUnitNormal]
    exact (cos_extDihedralAngle_eq_inner_outwardUnitNormal T k l).symm
  have hdiff_sq : ‖faceOutNormal T l - Real.cos β • faceOutNormal T k‖ ^ 2 = Real.sin β ^ 2 := by
    rw [norm_sub_sq_real, norm_faceOutNormal, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      norm_faceOutNormal, one_pow, mul_one, real_inner_smul_right, real_inner_comm, hcos]
    linarith [Real.sin_sq_add_cos_sq β]
  rw [edgeOrthoNormal, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsin_pos.le)]
  have hdiff_norm : ‖faceOutNormal T l - Real.cos β • faceOutNormal T k‖ = Real.sin β := by
    nlinarith [norm_nonneg (faceOutNormal T l - Real.cos β • faceOutNormal T k)]
  rw [hdiff_norm, inv_mul_cancel₀ hsin_pos.ne']

/-- Orthogonality of `edgeOrthoNormal T k l` to `edgeUnitVec T i j`. -/
lemma inner_edgeOrthoNormal_edgeUnitVec (T : Affine.Simplex ℝ E3 3)
    {i j k l : Fin 4} (hki : k ≠ i) (hkj : k ≠ j) (hli : l ≠ i) (hlj : l ≠ j) :
    ⟪edgeOrthoNormal T k l, edgeUnitVec T i j⟫ = 0 := by
  rw [edgeOrthoNormal, real_inner_smul_left, inner_sub_left, real_inner_smul_left,
    inner_faceOutNormal_edgeUnitVec T hli hlj,
    inner_faceOutNormal_edgeUnitVec T hki hkj]
  ring

/-- Orthogonality of `edgeOrthoNormal T k l` to `faceOutNormal T k`. -/
lemma inner_edgeOrthoNormal_faceOutNormal (T : Affine.Simplex ℝ E3 3)
    (k l : Fin 4) :
    ⟪edgeOrthoNormal T k l, faceOutNormal T k⟫ = 0 := by
  have hcos : ⟪faceOutNormal T k, faceOutNormal T l⟫ = Real.cos (extDihedralAngle T k l) := by
    rw [faceOutNormal_eq_outwardUnitNormal, faceOutNormal_eq_outwardUnitNormal]
    exact (cos_extDihedralAngle_eq_inner_outwardUnitNormal T k l).symm
  rw [edgeOrthoNormal, real_inner_smul_left, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, norm_faceOutNormal, one_pow, mul_one, real_inner_comm,
    hcos, sub_self, mul_zero]

/-- Rotation formula expressing `faceOutNormal T l` in `(faceOutNormal T k, edgeOrthoNormal T k l)`.
-/
lemma faceOutNormal_other_eq (T : Affine.Simplex ℝ E3 3) {k l : Fin 4} (hkl : k ≠ l) :
    faceOutNormal T l =
      Real.cos (extDihedralAngle T k l) • faceOutNormal T k +
        Real.sin (extDihedralAngle T k l) • edgeOrthoNormal T k l := by
  have hsin_ne : Real.sin (extDihedralAngle T k l) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (extDihedralAngle_pos T hkl) (extDihedralAngle_lt_pi T hkl)).ne'
  rw [edgeOrthoNormal, smul_smul, mul_inv_cancel₀ hsin_ne, one_smul]
  abel

/-- Reflection formula expressing `edgeOrthoNormal T l k` in `(faceOutNormal T k, edgeOrthoNormal T
k l)`. -/
lemma edgeOrthoNormal_swap_eq (T : Affine.Simplex ℝ E3 3) {k l : Fin 4} (hkl : k ≠ l) :
    edgeOrthoNormal T l k =
      Real.sin (extDihedralAngle T k l) • faceOutNormal T k -
        Real.cos (extDihedralAngle T k l) • edgeOrthoNormal T k l := by
  set β := extDihedralAngle T k l
  have hcomm : extDihedralAngle T l k = β := extDihedralAngle_comm T l k
  have hsin_ne : Real.sin β ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (extDihedralAngle_pos T hkl) (extDihedralAngle_lt_pi T hkl)).ne'
  rw [edgeOrthoNormal, hcomm, faceOutNormal_other_eq T hkl]
  have hsc : Real.sin β ^ 2 + Real.cos β ^ 2 = 1 := Real.sin_sq_add_cos_sq β
  ext a
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp
  change (faceOutNormal T k a) - Real.cos β * ((faceOutNormal T k a) * Real.cos β +
      Real.sin β * (edgeOrthoNormal T k l a)) =
    Real.sin β * (Real.sin β * (faceOutNormal T k a) - Real.cos β * (edgeOrthoNormal T k l a))
  linear_combination -(faceOutNormal T k a) * hsc

/-- Strict negativity of `⟪edgeOrthoNormal T k l, T.points l - edgeMidpoint T i j⟫`. -/
lemma inner_edgeOrthoNormal_points_l_neg (T : Affine.Simplex ℝ E3 3)
    {i j k l : Fin 4} (hki : k ≠ i) (hkj : k ≠ j) (hli : l ≠ i) (hlj : l ≠ j) (hkl : k ≠ l) :
    ⟪edgeOrthoNormal T k l, T.points l - edgeMidpoint T i j⟫ < 0 := by
  have hsin_pos : 0 < Real.sin (extDihedralAngle T k l) :=
    Real.sin_pos_of_pos_of_lt_pi (extDihedralAngle_pos T hkl) (extDihedralAngle_lt_pi T hkl)
  have h1 := inner_faceOutNormal_opposite_sub_midpoint T hli hlj
  rw [faceOutNormal_other_eq T hkl, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    inner_faceOutNormal_other_sub_midpoint T hki hkj hkl, mul_zero, zero_add] at h1
  have hht := T.height_pos l
  nlinarith

private lemma inner_edgeOrthoNormal_points_k_neg (T : Affine.Simplex ℝ E3 3)
    {i j k l : Fin 4} (hki : k ≠ i) (hkj : k ≠ j) (hli : l ≠ i) (hlj : l ≠ j) (hkl : k ≠ l)
    (hβ_obtuse : Real.pi / 2 < extDihedralAngle T k l) :
    ⟪edgeOrthoNormal T k l, T.points k - edgeMidpoint T i j⟫ < 0 := by
  set β := extDihedralAngle T k l
  have hsin_pos : 0 < Real.sin β :=
    Real.sin_pos_of_pos_of_lt_pi (extDihedralAngle_pos T hkl) (extDihedralAngle_lt_pi T hkl)
  have hcos_neg : Real.cos β < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt hβ_obtuse
      (by linarith [extDihedralAngle_lt_pi T hkl, Real.pi_pos])
  have h1 := inner_faceOutNormal_other_sub_midpoint T hli hlj hkl.symm
  rw [faceOutNormal_other_eq T hkl, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    inner_faceOutNormal_opposite_sub_midpoint T hki hkj] at h1
  have hht := T.height_pos k
  nlinarith

/-- Orthonormality of the triple `(edgeUnitVec T i j, faceOutNormal T k, edgeOrthoNormal T k l)`.
-/
lemma edge_frame_orthonormal (T : Affine.Simplex ℝ E3 3)
    {i j k l : Fin 4} (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) (hli : l ≠ i) (hlj : l ≠ j)
    (hkl : k ≠ l) :
    Orthonormal ℝ ![edgeUnitVec T i j, faceOutNormal T k, edgeOrthoNormal T k l] := by
  rw [orthonormal_iff_ite]
  intro a b
  fin_cases a <;> fin_cases b <;> dsimp
  · rw [real_inner_self_eq_norm_sq, norm_edgeUnitVec T hij, one_pow]
  · rw [real_inner_comm]; exact inner_faceOutNormal_edgeUnitVec T hki hkj
  · rw [real_inner_comm]; exact inner_edgeOrthoNormal_edgeUnitVec T hki hkj hli hlj
  · exact inner_faceOutNormal_edgeUnitVec T hki hkj
  · rw [real_inner_self_eq_norm_sq, norm_faceOutNormal T k, one_pow]
  · rw [real_inner_comm]; exact inner_edgeOrthoNormal_faceOutNormal T k l
  · exact inner_edgeOrthoNormal_edgeUnitVec T hki hkj hli hlj
  · exact inner_edgeOrthoNormal_faceOutNormal T k l
  · rw [real_inner_self_eq_norm_sq, norm_edgeOrthoNormal T hkl, one_pow]

/-- Orthonormal basis `(edgeUnitVec T i j, faceOutNormal T k, edgeOrthoNormal T k l)` of `E3`. -/
noncomputable def edgeOrthonormalBasis (T : Affine.Simplex ℝ E3 3)
    {i j k l : Fin 4} (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) (hli : l ≠ i) (hlj : l ≠ j)
    (hkl : k ≠ l) : OrthonormalBasis (Fin 3) ℝ E3 :=
  OrthonormalBasis.mk (edge_frame_orthonormal T hij hki hkj hli hlj hkl)
    (le_of_eq (Submodule.eq_top_of_finrank_eq
      (by
        rw [finrank_span_eq_card
          (edge_frame_orthonormal T hij hki hkj hli hlj hkl).linearIndependent,
          Fintype.card_fin, finrank_euclideanSpace_fin])).symm)

/-- Evaluation of `edgeOrthonormalBasis` on basis indices `0`, `1`, and `2`. -/
lemma edgeOrthonormalBasis_apply (T : Affine.Simplex ℝ E3 3)
    {i j k l : Fin 4} (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) (hli : l ≠ i) (hlj : l ≠ j)
    (hkl : k ≠ l) :
    edgeOrthonormalBasis T hij hki hkj hli hlj hkl 0 = edgeUnitVec T i j ∧
      edgeOrthonormalBasis T hij hki hkj hli hlj hkl 1 = faceOutNormal T k ∧
      edgeOrthonormalBasis T hij hki hkj hli hlj hkl 2 = edgeOrthoNormal T k l := by
  simp [edgeOrthonormalBasis, OrthonormalBasis.coe_mk]

private lemma fin4_eq_or_eq_of_ne :
    ∀ {i j k l m : Fin 4}, i ≠ j → k ≠ i → k ≠ j → l ≠ i → l ≠ j → k ≠ l →
      m ≠ i → m ≠ j → m = k ∨ m = l := by
  decide

/-- Every point `edgeMidpoint T i j + z • e + r • (cos θ • n₁ + sin θ • n₂)` with `|z| < ℓ / 2`,
`0 < θ < β_e`, and `0 < r` lies inside `edgeWedgeOpen T i j`. -/
lemma mem_edgeWedgeOpen_of_cyl (T : Affine.Simplex ℝ E3 3)
    {i j k l : Fin 4} (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) (hli : l ≠ i) (hlj : l ≠ j)
    (hkl : k ≠ l) (hβ_obtuse : Real.pi / 2 < extDihedralAngle T k l)
    {z r θ : ℝ} (hz : |z| < dist (T.points i) (T.points j) / 2)
    (hr : 0 < r) (hθ0 : 0 < θ) (hθ1 : θ < extDihedralAngle T k l) :
    edgeMidpoint T i j + z • edgeUnitVec T i j +
        r • (Real.cos θ • faceOutNormal T k + Real.sin θ • edgeOrthoNormal T k l) ∈
      edgeWedgeOpen T i j := by
  set ℓ := dist (T.points i) (T.points j)
  set β := extDihedralAngle T k l
  set e := edgeUnitVec T i j
  set n₁ := faceOutNormal T k
  set n₂ := edgeOrthoNormal T k l
  set v := Real.cos θ • n₁ + Real.sin θ • n₂
  have hℓ_pos : 0 < ℓ := dist_edge_pos T hij
  have he_norm : ‖e‖ = 1 := norm_edgeUnitVec T hij
  have hn₁_norm : ‖n₁‖ = 1 := norm_faceOutNormal T k
  have hn₂_norm : ‖n₂‖ = 1 := norm_edgeOrthoNormal T hkl
  have hn₁₂ : ⟪n₁, n₂⟫ = 0 := by
    rw [real_inner_comm]; exact inner_edgeOrthoNormal_faceOutNormal T k l
  have hv_norm : ‖v‖ = 1 := by
    have hv_sq : ‖v‖ ^ 2 = 1 := by
      simp only [v, norm_add_sq_real, norm_smul, Real.norm_eq_abs, sq_abs,
        hn₁_norm, hn₂_norm, mul_one, real_inner_smul_left, real_inner_smul_right, hn₁₂]
      linarith [Real.sin_sq_add_cos_sq θ]
    nlinarith [norm_nonneg v]
  have hv_orth : ⟪v, T.points j - T.points i⟫ = 0 := by
    have hd : ℓ ≠ 0 := hℓ_pos.ne'
    have hji : T.points j - T.points i = ℓ • e := by
      rw [show e = edgeUnitVec T i j from rfl, edgeUnitVec_def, smul_smul,
        mul_inv_cancel₀ hd, one_smul]
    rw [hji, real_inner_smul_right]
    simp only [v, n₁, n₂, e, inner_add_left, real_inner_smul_left,
      inner_faceOutNormal_edgeUnitVec T hki hkj,
      inner_edgeOrthoNormal_edgeUnitVec T hki hkj hli hlj]
    ring
  have hv_m : ∀ m : Fin 4, m ≠ i → m ≠ j → ⟪v, T.points m - T.points i⟫ < 0 := by
    intro m hmi hmj
    have hmid_diff : T.points m - T.points i =
        (T.points m - edgeMidpoint T i j) + (ℓ / 2) • e := by
      rw [point_i_eq_midpoint_sub T hij]; module
    have hve : ⟪v, e⟫ = 0 := by
      simp only [v, n₁, n₂, e, inner_add_left, real_inner_smul_left,
        inner_faceOutNormal_edgeUnitVec T hki hkj,
        inner_edgeOrthoNormal_edgeUnitVec T hki hkj hli hlj]
      ring
    rw [hmid_diff, inner_add_right, real_inner_smul_right, hve, mul_zero, add_zero]
    rcases fin4_eq_or_eq_of_ne hij hki hkj hli hlj hkl hmi hmj with hmk | hml
    · rw [hmk]
      have hk1 := inner_faceOutNormal_opposite_sub_midpoint T hki hkj
      have hk2 := inner_edgeOrthoNormal_points_k_neg T hki hkj hli hlj hkl hβ_obtuse
      have hβ_lt : β < Real.pi := extDihedralAngle_lt_pi T hkl
      have hsin_β : 0 < Real.sin β :=
        Real.sin_pos_of_pos_of_lt_pi (extDihedralAngle_pos T hkl) hβ_lt
      have hsin_θ : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (hθ1.trans hβ_lt)
      have hsin_sub : 0 < Real.sin (β - θ) :=
        Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hθ1) (by linarith)
      have hdecomp : ⟪v, T.points k - edgeMidpoint T i j⟫ =
          (Real.sin (β - θ) / Real.sin β) * ⟪n₁, T.points k - edgeMidpoint T i j⟫ +
            (Real.sin θ / Real.sin β) * ⟪faceOutNormal T l, T.points k - edgeMidpoint T i j⟫ := by
        rw [faceOutNormal_other_eq T hkl, inner_add_left, real_inner_smul_left,
          real_inner_smul_left, Real.sin_sub]
        simp only [inner_add_left, real_inner_smul_left]
        field_simp; ring
      rw [hdecomp]
      have hkl_zero := inner_faceOutNormal_other_sub_midpoint T hli hlj hkl.symm
      have hht_k := T.height_pos k
      dsimp only [n₁]
      rw [hk1, hkl_zero, mul_zero, add_zero]
      nlinarith [div_pos hsin_sub hsin_β]
    · rw [hml]
      have hl1 := inner_faceOutNormal_other_sub_midpoint T hki hkj hkl
      have hl2 := inner_edgeOrthoNormal_points_l_neg T hki hkj hli hlj hkl
      have hsin_θ : 0 < Real.sin θ :=
        Real.sin_pos_of_pos_of_lt_pi hθ0 (hθ1.trans (extDihedralAngle_lt_pi T hkl))
      simp only [v, n₁, n₂, inner_add_left, real_inner_smul_left, hl1, mul_zero, zero_add]
      nlinarith
  set α := 1 / 2 + z / ℓ
  have hα : α ∈ Ioo (0 : ℝ) 1 := by
    obtain ⟨hz1, hz2⟩ := abs_lt.mp hz
    constructor
    · dsimp [α]
      have : 0 < (ℓ + 2 * z) / (2 * ℓ) := div_pos (by linarith) (by positivity)
      linarith [show (1 / 2 + z / ℓ : ℝ) = (ℓ + 2 * z) / (2 * ℓ) by field_simp]
    · dsimp [α]
      have : (ℓ + 2 * z) / (2 * ℓ) < 1 := by rw [div_lt_one (by positivity)]; linarith
      linarith [show (1 / 2 + z / ℓ : ℝ) = (ℓ + 2 * z) / (2 * ℓ) by field_simp]
  have hp_eq : (1 - α) • T.points i + α • T.points j = edgeMidpoint T i j + z • e := by
    have hd : ℓ ≠ 0 := hℓ_pos.ne'
    have hp_i : T.points i = edgeMidpoint T i j - (ℓ / 2) • e := point_i_eq_midpoint_sub T hij
    have hp_j : T.points j = edgeMidpoint T i j + (ℓ / 2) • e := point_j_eq_midpoint_add T hij
    have hcoeff : (1 - α) * (-(ℓ / 2)) + α * (ℓ / 2) = z := by
      dsimp [α]; field_simp; ring
    have hsum : (1 - α) + α = 1 := by ring
    calc (1 - α) • T.points i + α • T.points j
        = (1 - α) • (edgeMidpoint T i j - (ℓ / 2) • e) +
            α • (edgeMidpoint T i j + (ℓ / 2) • e) := by rw [hp_i, hp_j]
      _ = ((1 - α) + α) • edgeMidpoint T i j + ((1 - α) * (-(ℓ / 2)) + α * (ℓ / 2)) • e := by
          module
      _ = edgeMidpoint T i j + z • e := by rw [hsum, hcoeff, one_smul]
  rw [mem_edgeWedgeOpen_iff]
  exact ⟨edgeMidpoint T i j + z • e, v, α, r, hα, hp_eq.symm, hr, hv_norm, hv_orth, hv_m, rfl⟩

/-- Every pairwise squared-edge deficit `edgeDeficit x a b` (`a ≠ b`) is at most `totalDeficit x`
when all pairwise distances are at most `1`. -/
lemma edgeDeficit_le_totalDeficit {x : Fin 4 → E3}
    (hdiam : ∀ i j, ‖x i - x j‖ ≤ 1) {a b : Fin 4} (hab : a ≠ b) :
    edgeDeficit x a b ≤ totalDeficit x := by
  have hn : ∀ i j, 0 ≤ edgeDeficit x i j :=
    fun i j ↦ edgeDeficit_nonneg_of_norm_le_one (hdiam i j)
  rw [totalDeficit_eq_sum_six]
  have hcomm := edgeDeficit_comm x a b
  fin_cases a <;> fin_cases b <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hab hcomm ⊢ <;>
    try exact absurd rfl hab
  all_goals linarith [hn 0 1, hn 0 2, hn 0 3, hn 1 2, hn 1 3, hn 2 3]

/-- Acute triangle circumcenter lies inside the closed simplex `T.faceOpposite k`. -/
lemma faceCircumcenter_mem_faceOpposite (T : Affine.Simplex ℝ E3 3)
    {R : ℝ} (hsph : ∀ i, ‖T.points i‖ = R)
    (hdiam : ∀ i j, ‖T.points i - T.points j‖ ≤ 1)
    (hD : totalDeficit T.points ≤ 6 / 100) (k : Fin 4) :
    faceCircumcenter T k ∈ ((T.faceOpposite k).closedInterior : Set E3) := by
  let f := T.faceOpposite k
  let a₁ := (faceEdgeSq T k).1; let a₂ := (faceEdgeSq T k).2.1; let a₃ := (faceEdgeSq T k).2.2
  have ha_ge : ∀ m n : Fin 3, 94 / 100 ≤ ‖f.points m - f.points n‖ ^ 2 ∨ m = n := by
    intro m n
    by_cases hmn : m = n; · exact Or.inr hmn
    left
    have hm_eq : f.points m = T.points (k.succAbove m) := by
      simp [f, Affine.Simplex.faceOpposite_point_eq_point_succAbove]
    have hn_eq : f.points n = T.points (k.succAbove n) := by
      simp [f, Affine.Simplex.faceOpposite_point_eq_point_succAbove]
    rw [hm_eq, hn_eq]
    have hne : Fin.succAbove k m ≠ Fin.succAbove k n := (Fin.succAbove_right_injective).ne hmn
    have hle := edgeDeficit_le_totalDeficit hdiam hne
    rw [edgeDeficit_def] at hle
    linarith
  have hf_le : ∀ m n : Fin 3, ‖f.points m - f.points n‖ ^ 2 ≤ 1 := fun m n ↦ by
    have hm_eq : f.points m = T.points (k.succAbove m) := by
      simp [f, Affine.Simplex.faceOpposite_point_eq_point_succAbove]
    have hn_eq : f.points n = T.points (k.succAbove n) := by
      simp [f, Affine.Simplex.faceOpposite_point_eq_point_succAbove]
    rw [hm_eq, hn_eq]
    nlinarith [hdiam (k.succAbove m) (k.succAbove n),
      norm_nonneg (T.points (k.succAbove m) - T.points (k.succAbove n))]
  have ha₁ : 94 / 100 ≤ a₁ ∧ a₁ ≤ 1 := ⟨(ha_ge 1 2).resolve_right (by decide), hf_le 1 2⟩
  have ha₂ : 94 / 100 ≤ a₂ ∧ a₂ ≤ 1 := ⟨(ha_ge 2 0).resolve_right (by decide), hf_le 2 0⟩
  have ha₃ : 94 / 100 ≤ a₃ ∧ a₃ ≤ 1 := ⟨(ha_ge 0 1).resolve_right (by decide), hf_le 0 1⟩
  let H := faceHeron a₁ a₂ a₃
  have hH_pos : 0 < H := by
    rw [show H = faceHeron (faceEdgeSq T k).1 (faceEdgeSq T k).2.1 (faceEdgeSq T k).2.2 from rfl,
      ← faceOpposite_volume_sq_eq_faceHeron]
    have hv := Affine.Simplex.volume_pos f; positivity
  let w : Fin 3 → ℝ := ![a₁ * (a₂ + a₃ - a₁) / H, a₂ * (a₃ + a₁ - a₂) / H, a₃ * (a₁ + a₂ - a₃) / H]
  have hw_nn : ∀ m : Fin 3, 0 ≤ w m := by
    intro m; fin_cases m <;> dsimp [w] <;> exact div_nonneg (by nlinarith) hH_pos.le
  have hw_sum : ∑ m : Fin 3, w m = 1 := by
    rw [Fin.sum_univ_three]
    dsimp [w]
    have hH_eq : H = a₁ * (a₂ + a₃ - a₁) + a₂ * (a₃ + a₁ - a₂) + a₃ * (a₁ + a₂ - a₃) := by
      rw [show H = faceHeron a₁ a₂ a₃ from rfl, faceHeron_def]; ring
    rw [← add_div, ← add_div, ← hH_eq, div_self hH_pos.ne']
  have hq0 : ‖faceCircumcenter T k - f.points 0‖ ^ 2 = faceCircumSq T R k := by
    rw [norm_sub_rev]; exact norm_sub_faceCircumcenter_sq hsph k 0
  have hq1 : ‖faceCircumcenter T k - f.points 1‖ ^ 2 = faceCircumSq T R k := by
    rw [norm_sub_rev]; exact norm_sub_faceCircumcenter_sq hsph k 1
  have hq2 : ‖faceCircumcenter T k - f.points 2‖ ^ 2 = faceCircumSq T R k := by
    rw [norm_sub_rev]; exact norm_sub_faceCircumcenter_sq hsph k 2
  have hc_aff : faceCircumcenter T k ∈ affineSpan ℝ (Set.range f.points) := by
    obtain ⟨u, hu, hcu⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype
      (show faceCircumcenter T k ∈ affineSpan ℝ (Set.range T.points) by
        have hvec : vectorSpan ℝ (Set.range T.points) = ⊤ := Submodule.eq_top_of_finrank_eq <| by
          rw [T.independent.finrank_vectorSpan (by rw [Fintype.card_fin]),
            finrank_euclideanSpace_fin]
        rw [← direction_affineSpan] at hvec
        simpa using AffineSubspace.vadd_mem_of_mem_direction
          (show faceCircumcenter T k -ᵥ T.points 0 ∈ (affineSpan ℝ (Set.range T.points)).direction
            by
            rw [hvec]; trivial)
          (mem_affineSpan ℝ ⟨0, rfl⟩))
    rw [hcu, Affine.Simplex.affineCombination_mem_affineSpan_faceOpposite_iff hu,
      ← barycentricAffine_affineCombination T hu k, ← T.affineCombination_univ_eq_sum_smul hu,
      ← hcu, ← inner_faceOutNormal_eq_faceHeightOrigin_iff]
    simp [faceCircumcenter_def, real_inner_smul_right]
  obtain ⟨u, hu, hcu⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype hc_aff
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hu, Fin.sum_univ_three] at hcu
  have hu_eq : ∀ m : Fin 3, u m = w m := by
    let c₀ := faceCircumcenter T k
    have h01 : 2 * ⟪c₀ - f.points 0, f.points 1 - f.points 0⟫ = a₃ := by
      have h := norm_sub_sq_real (c₀ - f.points 0) (f.points 1 - f.points 0)
      rw [show (c₀ - f.points 0) - (f.points 1 - f.points 0) = c₀ - f.points 1 by abel] at h
      have : ‖f.points 1 - f.points 0‖ ^ 2 = a₃ := by rw [norm_sub_rev]; rfl
      linarith
    have h02 : 2 * ⟪c₀ - f.points 0, f.points 2 - f.points 0⟫ = a₂ := by
      have h := norm_sub_sq_real (c₀ - f.points 0) (f.points 2 - f.points 0)
      rw [show (c₀ - f.points 0) - (f.points 2 - f.points 0) = c₀ - f.points 2 by abel] at h
      have : ‖f.points 2 - f.points 0‖ ^ 2 = a₂ := rfl
      linarith
    have h12 : 2 * ⟪f.points 1 - f.points 0, f.points 2 - f.points 0⟫ = a₃ + a₂ - a₁ := by
      have h := norm_sub_sq_real (f.points 1 - f.points 0) (f.points 2 - f.points 0)
      rw [show (f.points 1 - f.points 0) - (f.points 2 - f.points 0) =
        f.points 1 - f.points 2 by abel] at h
      have : ‖f.points 1 - f.points 0‖ ^ 2 = a₃ := by rw [norm_sub_rev]; rfl
      have : ‖f.points 2 - f.points 0‖ ^ 2 = a₂ := rfl
      have : ‖f.points 1 - f.points 2‖ ^ 2 = a₁ := rfl
      linarith
    have hdiff_c : c₀ - f.points 0 =
        u 1 • (f.points 1 - f.points 0) + u 2 • (f.points 2 - f.points 0) := by
      have hu0 : u 0 = 1 - u 1 - u 2 := by rw [Fin.sum_univ_three] at hu; linarith
      rw [show c₀ = faceCircumcenter T k from rfl, hcu, hu0]; module
    have eq1 : 2 * u 1 * a₃ + u 2 * (a₃ + a₂ - a₁) = a₃ := by
      have h := congrArg (fun v : E3 ↦ 2 * ⟪v, f.points 1 - f.points 0⟫) hdiff_c
      rw [h01, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq,
        show ‖f.points 1 - f.points 0‖ ^ 2 = a₃ by rw [norm_sub_rev]; rfl] at h
      have hcomm12 : ⟪f.points 2 - f.points 0, f.points 1 - f.points 0⟫ =
          ⟪f.points 1 - f.points 0, f.points 2 - f.points 0⟫ := real_inner_comm _ _
      calc 2 * u 1 * a₃ + u 2 * (a₃ + a₂ - a₁)
          = 2 * (u 1 * a₃ + u 2 * ⟪f.points 2 - f.points 0, f.points 1 - f.points 0⟫) := by
            rw [hcomm12, ← h12]; ring
        _ = a₃ := h.symm
    have eq2 : u 1 * (a₃ + a₂ - a₁) + 2 * u 2 * a₂ = a₂ := by
      have h := congrArg (fun v : E3 ↦ 2 * ⟪v, f.points 2 - f.points 0⟫) hdiff_c
      rw [h02, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, show ‖f.points 2 - f.points 0‖ ^ 2 = a₂ from rfl] at h
      calc u 1 * (a₃ + a₂ - a₁) + 2 * u 2 * a₂
          = 2 * (u 1 * ⟪f.points 1 - f.points 0, f.points 2 - f.points 0⟫ + u 2 * a₂) := by
            rw [← h12]; ring
        _ = a₂ := h.symm
    have hH_def : H = 4 * a₂ * a₃ - (a₃ + a₂ - a₁) ^ 2 := by
      rw [show H = faceHeron a₁ a₂ a₃ from rfl, faceHeron_def]; ring
    have hu1 : u 1 = w 1 := by
      dsimp [w]; rw [eq_div_iff hH_pos.ne', hH_def]
      linear_combination 2 * a₂ * eq1 - (a₃ + a₂ - a₁) * eq2
    have hu2 : u 2 = w 2 := by
      dsimp [w]; rw [eq_div_iff hH_pos.ne', hH_def]
      linear_combination 2 * a₃ * eq2 - (a₃ + a₂ - a₁) * eq1
    have hu0 : u 0 = w 0 := by
      have hsu : u 0 + u 1 + u 2 = 1 := by rw [← Fin.sum_univ_three]; exact hu
      have hsw : w 0 + w 1 + w 2 = 1 := by rw [← Fin.sum_univ_three]; exact hw_sum
      linarith
    intro m; fin_cases m <;> assumption
  rw [← f.closedSimplex_eq_closedInterior, f.mem_closedSimplex_iff]
  refine ⟨w, hw_nn, hw_sum, ?_⟩
  rw [Fin.sum_univ_three, ← hu_eq 0, ← hu_eq 1, ← hu_eq 2, hcu]

/-- Characterization of the planar circumcenter of face opposite `k` in the edge frame:
`faceCircumcenter T k = edgeMidpoint T i j + √(q_k - ℓ^2 / 4) • (-edgeOrthoNormal T k l)`. -/
lemma faceCircumcenter_eq_midpoint_add_k (T : Affine.Simplex ℝ E3 3)
    {R : ℝ} (hsph : ∀ i, ‖T.points i‖ = R)
    (hdiam : ∀ i j, ‖T.points i - T.points j‖ ≤ 1)
    (hD : totalDeficit T.points ≤ 6 / 100)
    {i j k l : Fin 4} (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) (hli : l ≠ i) (hlj : l ≠ j)
    (hkl : k ≠ l) :
    faceCircumcenter T k = edgeMidpoint T i j +
      Real.sqrt (faceCircumSq T R k - dist (T.points i) (T.points j) ^ 2 / 4) •
        (-edgeOrthoNormal T k l) := by
  set b := edgeOrthonormalBasis T hij hki hkj hli hlj hkl
  obtain ⟨hb0, hb1, hb2⟩ := edgeOrthonormalBasis_apply T hij hki hkj hli hlj hkl
  set c₀ := faceCircumcenter T k
  set m := edgeMidpoint T i j
  set e := edgeUnitVec T i j
  set n₁ := faceOutNormal T k
  set f := -edgeOrthoNormal T k l
  set ℓ := dist (T.points i) (T.points j)
  set q := faceCircumSq T R k
  have hℓ_pos : 0 < ℓ := dist_edge_pos T hij
  obtain ⟨mi, hmi⟩ := Fin.exists_succAbove_eq hki.symm
  obtain ⟨mj, hmj⟩ := Fin.exists_succAbove_eq hkj.symm
  obtain ⟨ml, hml⟩ := Fin.exists_succAbove_eq hkl.symm
  have hqi : ‖c₀ - T.points i‖ ^ 2 = q := by
    have h1 : (T.faceOpposite k).points mi = T.points i := by
      simp [Affine.Simplex.faceOpposite_point_eq_point_succAbove, hmi]
    rw [← h1, norm_sub_rev]
    exact norm_sub_faceCircumcenter_sq hsph k mi
  have hqj : ‖c₀ - T.points j‖ ^ 2 = q := by
    have h1 : (T.faceOpposite k).points mj = T.points j := by
      simp [Affine.Simplex.faceOpposite_point_eq_point_succAbove, hmj]
    rw [← h1, norm_sub_rev]
    exact norm_sub_faceCircumcenter_sq hsph k mj
  have hql : ‖c₀ - T.points l‖ ^ 2 = q := by
    have h1 : (T.faceOpposite k).points ml = T.points l := by
      simp [Affine.Simplex.faceOpposite_point_eq_point_succAbove, hml]
    rw [← h1, norm_sub_rev]
    exact norm_sub_faceCircumcenter_sq hsph k ml
  have hp_i : T.points i = m - (ℓ / 2) • e := point_i_eq_midpoint_sub T hij
  have hp_j : T.points j = m + (ℓ / 2) • e := point_j_eq_midpoint_add T hij
  have horth_e : ⟪c₀ - m, e⟫ = 0 := by
    have hdiff : ‖c₀ - T.points i‖ ^ 2 - ‖c₀ - T.points j‖ ^ 2 = 2 * ℓ * ⟪c₀ - m, e⟫ := by
      calc ‖c₀ - T.points i‖ ^ 2 - ‖c₀ - T.points j‖ ^ 2
          = ‖c₀ - (m - (ℓ / 2) • e)‖ ^ 2 - ‖c₀ - (m + (ℓ / 2) • e)‖ ^ 2 := by
            rw [hp_i, hp_j]
        _ = ‖(c₀ - m) + (ℓ / 2) • e‖ ^ 2 - ‖(c₀ - m) - (ℓ / 2) • e‖ ^ 2 := by
            rw [show c₀ - (m - (ℓ / 2) • e) = (c₀ - m) + (ℓ / 2) • e by abel,
              show c₀ - (m + (ℓ / 2) • e) = (c₀ - m) - (ℓ / 2) • e by abel]
        _ = (‖c₀ - m‖ ^ 2 + 2 * ⟪c₀ - m, (ℓ / 2) • e⟫ + ‖(ℓ / 2) • e‖ ^ 2) -
              (‖c₀ - m‖ ^ 2 - 2 * ⟪c₀ - m, (ℓ / 2) • e⟫ + ‖(ℓ / 2) • e‖ ^ 2) := by
            rw [norm_add_sq_real (c₀ - m), norm_sub_sq_real (c₀ - m)]
        _ = 2 * ℓ * ⟪c₀ - m, e⟫ := by
            rw [real_inner_smul_right]; ring
    nlinarith [hqi, hqj]
  have horth_n₁ : ⟪c₀ - m, n₁⟫ = 0 := by
    have hm_in : ⟪n₁, m⟫ = faceHeightOrigin T k := inner_faceOutNormal_midpoint T hki hkj
    have hc_in : ⟪n₁, c₀⟫ = faceHeightOrigin T k := by
      simp [c₀, n₁, faceCircumcenter_def, real_inner_smul_right]
    calc ⟪c₀ - m, n₁⟫ = ⟪n₁, c₀⟫ - ⟪n₁, m⟫ := by
          rw [inner_sub_left, real_inner_comm c₀ n₁, real_inner_comm m n₁]
      _ = 0 := by linarith
  have hrepr := b.sum_repr (c₀ - m)
  rw [Fin.sum_univ_three, hb0, hb1, hb2] at hrepr
  have hc0 : (b.repr (c₀ - m)).ofLp 0 = 0 := by
    rw [OrthonormalBasis.repr_apply_apply, hb0, real_inner_comm]; exact horth_e
  have hc1 : (b.repr (c₀ - m)).ofLp 1 = 0 := by
    rw [OrthonormalBasis.repr_apply_apply, hb1, real_inner_comm]; exact horth_n₁
  set cf := -(b.repr (c₀ - m)).ofLp 2
  have hcm_eq : c₀ - m = cf • f := by
    rw [← hrepr, hc0, hc1]; dsimp [cf, f]; module
  have hf_norm : ‖f‖ = 1 := by simp [f, norm_edgeOrthoNormal T hkl]
  have hcm_sq : cf ^ 2 = q - ℓ ^ 2 / 4 := by
    have h1 : ‖c₀ - T.points i‖ ^ 2 = cf ^ 2 + ℓ ^ 2 / 4 := by
      calc ‖c₀ - T.points i‖ ^ 2
          = ‖c₀ - (m - (ℓ / 2) • e)‖ ^ 2 := by rw [hp_i]
        _ = ‖cf • f + (ℓ / 2) • e‖ ^ 2 := by
            rw [show c₀ - (m - (ℓ / 2) • e) = cf • f + (ℓ / 2) • e by rw [← hcm_eq]; abel]
        _ = cf ^ 2 + ℓ ^ 2 / 4 := by
            rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
              Real.norm_of_nonneg (by positivity), mul_pow, sq_abs, hf_norm,
              norm_edgeUnitVec T hij, one_pow, mul_one, mul_one,
              real_inner_smul_left, real_inner_smul_right]
            simp only [f, e, inner_neg_left, inner_edgeOrthoNormal_edgeUnitVec T hki hkj hli hlj]
            ring
    linarith [hqi]
  have hcf_pos : 0 < cf := by
    have hfl_pos : 0 < ⟪f, T.points l - m⟫ := by
      simp only [f, inner_neg_left, neg_pos]
      exact inner_edgeOrthoNormal_points_l_neg T hki hkj hli hlj hkl
    have hlm_sq : ‖T.points l - m‖ ^ 2 =
        (‖T.points l - T.points i‖ ^ 2 + ‖T.points l - T.points j‖ ^ 2) / 2 - ℓ ^ 2 / 4 := by
      have h1 : ‖T.points l - T.points i‖ ^ 2 = ‖(T.points l - m) + (ℓ / 2) • e‖ ^ 2 := by
        rw [hp_i, show T.points l - (m - (ℓ / 2) • e) = (T.points l - m) + (ℓ / 2) • e by abel]
      have h2 : ‖T.points l - T.points j‖ ^ 2 = ‖(T.points l - m) - (ℓ / 2) • e‖ ^ 2 := by
        rw [hp_j, show T.points l - (m + (ℓ / 2) • e) = (T.points l - m) - (ℓ / 2) • e by abel]
      rw [h1, h2, norm_add_sq_real (T.points l - m), norm_sub_sq_real (T.points l - m), norm_smul,
        Real.norm_of_nonneg (by positivity), norm_edgeUnitVec T hij, mul_one]
      ring
    have hinner_lm : 2 * (cf * ⟪f, T.points l - m⟫) =
        (‖T.points l - T.points i‖ ^ 2 + ‖T.points l - T.points j‖ ^ 2) / 2 - ℓ ^ 2 / 2 := by
      have h1 : ‖c₀ - T.points l‖ ^ 2 = ‖(c₀ - m) - (T.points l - m)‖ ^ 2 := by congr 1; abel
      rw [hql, norm_sub_sq_real, hcm_eq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hf_norm,
        one_pow, mul_one, hcm_sq, hlm_sq, real_inner_smul_left] at h1
      linarith
    have hli_ge : 94 / 100 ≤ ‖T.points l - T.points i‖ ^ 2 := by
      have := edgeDeficit_le_totalDeficit hdiam hli; rw [edgeDeficit_def] at this; linarith
    have hlj_ge : 94 / 100 ≤ ‖T.points l - T.points j‖ ^ 2 := by
      have := edgeDeficit_le_totalDeficit hdiam hlj; rw [edgeDeficit_def] at this; linarith
    have hℓ_le : ℓ ^ 2 ≤ 1 := by
      dsimp [ℓ]; rw [dist_eq_norm]
      nlinarith [hdiam i j, norm_nonneg (T.points i - T.points j)]
    nlinarith
  have hcf_eq : cf = Real.sqrt (q - ℓ ^ 2 / 4) := by
    rw [← hcm_sq, Real.sqrt_sq hcf_pos.le]
  calc c₀ = m + (c₀ - m) := by abel
    _ = m + Real.sqrt (q - ℓ ^ 2 / 4) • f := by rw [hcm_eq, hcf_eq]

end Papers.arxiv_2610_13964
