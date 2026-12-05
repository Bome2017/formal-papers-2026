module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazushi Ahara, "ChatGPT solved the dynamic
   construction problem of Malfatti circles", arXiv:2608.25169,
   https://arxiv.org/abs/2608.25169. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Geometry.Euclidean.Incenter.Basic
public import Mathlib.Geometry.Euclidean.Triangle

/-!
# Planar Triangle Orthonormal Side Frames, Half-Angle Cotangents, and Incenter Geometry

This module formalizes the planar Euclidean triangle geometry underlying the Malfatti and
Malfatti-like circle configurations under standard Lean axioms for an arbitrary nondegenerate
triangle `T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))`: side lengths and affine side lines,
interior angles and half-angle cotangents, unit side vectors, inward-pointing unit normals,
pairwise frame inner products, and incenter/inradius projections.

## Main declarations

* `Papers.arxiv_2608_25169.cycTriangle`: cyclic vertex permutation `(0, 1, 2) ↦ (1, 2, 0)` of a
  planar triangle.
* `Papers.arxiv_2608_25169.sideAB`, `sideBC`, `sideCA`, `lineAB`, `lineBC`, `lineCA`:
  Euclidean side lengths and side affine lines of a planar triangle.
* `Papers.arxiv_2608_25169.angleA`, `angleB`, `angleC`, `cotHalfA`, `cotHalfB`, `cotHalfC`,
  `cotHalf_add_eq_mul`: interior angles, half-angle cotangents, and their sum-product identity.
* `Papers.arxiv_2608_25169.unitDirAB`, `unitDirBC`, `unitDirCA`, `inwardNormalAB`,
  `inwardNormalBC`, `inwardNormalCA`: orthonormal side frames with inward-pointing unit normals.
* `Papers.arxiv_2608_25169.inner_inwardNormalAB_incenter`, `inner_inwardNormalBC_incenter`,
  `inner_inwardNormalCA_incenter`: signed heights of the incenter above the three sides.
* `Papers.arxiv_2608_25169.inradius_mul_cotHalf_AB`, `inradius_mul_cotHalf_BC`,
  `inradius_mul_cotHalf_CA`: expressions for the side lengths in terms of the inradius and
  half-angle cotangents.

## Source correspondence

* Triangle side frames, inward unit normals, interior angles, half-angle cotangents, and incenter
  tangent decompositions: Sections 1.3 and 2.1 of `arXiv:2608.25169`.
-/

public section

noncomputable section

open EuclideanGeometry
open scoped InnerProductSpace

namespace Papers.arxiv_2608_25169

variable (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))

/-- Cyclic vertex permutation of a planar triangle sending `(0, 1, 2)` to `(1, 2, 0)`. -/
@[expose] def cycTriangle : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  T.reindex (Equiv.addLeft (2 : Fin 3))

lemma cycTriangle_def : cycTriangle T = T.reindex (Equiv.addLeft (2 : Fin 3)) := by rfl

@[simp] lemma cycTriangle_points_zero : (cycTriangle T).points 0 = T.points 1 := by rfl
@[simp] lemma cycTriangle_points_one : (cycTriangle T).points 1 = T.points 2 := by rfl
@[simp] lemma cycTriangle_points_two : (cycTriangle T).points 2 = T.points 0 := by rfl
@[simp] lemma cycTriangle_incenter : (cycTriangle T).incenter = T.incenter := by
  simp [cycTriangle]
@[simp] lemma cycTriangle_inradius : (cycTriangle T).inradius = T.inradius := by
  simp [cycTriangle]

/-- The three vertices of a planar `Affine.Triangle` are non-collinear. -/
theorem not_collinear_points :
    ¬Collinear ℝ ({T.points 0, T.points 1, T.points 2} : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro hcol
  have hrange : ({T.points 0, T.points 1, T.points 2} : Set (EuclideanSpace ℝ (Fin 2))) =
      Set.range T.points := by
    ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
    exact ⟨by rintro (rfl | rfl | rfl) <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩],
      by rintro ⟨i, rfl⟩; fin_cases i <;> simp⟩
  rw [hrange] at hcol
  have h1 : Module.finrank ℝ (vectorSpan ℝ (Set.range T.points)) ≤ 1 :=
    Collinear.finrank_le_one hcol
  have h2 := T.independent.finrank_vectorSpan_add_one
  simp only [Fintype.card_fin] at h2; omega

/-- Length of side `AB` connecting vertices `0` and `1` of a planar triangle. -/
def sideAB : ℝ := dist (T.points 0) (T.points 1)

/-- Length of side `BC` connecting vertices `1` and `2` of a planar triangle. -/
def sideBC : ℝ := dist (T.points 1) (T.points 2)

/-- Length of side `CA` connecting vertices `2` and `0` of a planar triangle. -/
def sideCA : ℝ := dist (T.points 2) (T.points 0)

lemma sideAB_def : sideAB T = dist (T.points 0) (T.points 1) := by rfl
lemma sideBC_def : sideBC T = dist (T.points 1) (T.points 2) := by rfl
lemma sideCA_def : sideCA T = dist (T.points 2) (T.points 0) := by rfl

@[simp] lemma sideAB_cyc : sideAB (cycTriangle T) = sideBC T := by rfl
@[simp] lemma sideBC_cyc : sideBC (cycTriangle T) = sideCA T := by rfl
@[simp] lemma sideCA_cyc : sideCA (cycTriangle T) = sideAB T := by rfl

/-- Side `AB` of a nondegenerate triangle has strictly positive length. -/
theorem sideAB_pos : 0 < sideAB T := dist_pos.mpr (T.independent.injective.ne (by decide))

/-- Side `BC` of a nondegenerate triangle has strictly positive length. -/
theorem sideBC_pos : 0 < sideBC T := sideAB_pos (cycTriangle T)

/-- Side `CA` of a nondegenerate triangle has strictly positive length. -/
theorem sideCA_pos : 0 < sideCA T := sideBC_pos (cycTriangle T)

/-- Affine line spanned by vertices `0` and `1` of a planar triangle. -/
def lineAB : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
  affineSpan ℝ ({T.points 0, T.points 1} : Set (EuclideanSpace ℝ (Fin 2)))

/-- Affine line spanned by vertices `1` and `2` of a planar triangle. -/
def lineBC : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
  affineSpan ℝ ({T.points 1, T.points 2} : Set (EuclideanSpace ℝ (Fin 2)))

/-- Affine line spanned by vertices `2` and `0` of a planar triangle. -/
def lineCA : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
  affineSpan ℝ ({T.points 2, T.points 0} : Set (EuclideanSpace ℝ (Fin 2)))

lemma lineAB_def :
    lineAB T = affineSpan ℝ ({T.points 0, T.points 1} : Set (EuclideanSpace ℝ (Fin 2))) := by rfl
lemma lineBC_def :
    lineBC T = affineSpan ℝ ({T.points 1, T.points 2} : Set (EuclideanSpace ℝ (Fin 2))) := by rfl
lemma lineCA_def :
    lineCA T = affineSpan ℝ ({T.points 2, T.points 0} : Set (EuclideanSpace ℝ (Fin 2))) := by rfl

/-- The side line `AB` is nonempty. -/
theorem lineAB_nonempty : (lineAB T : Set (EuclideanSpace ℝ (Fin 2))).Nonempty :=
  ⟨T.points 0, mem_affineSpan ℝ (by simp)⟩

/-- The side line `BC` is nonempty. -/
theorem lineBC_nonempty : (lineBC T : Set (EuclideanSpace ℝ (Fin 2))).Nonempty :=
  lineAB_nonempty (cycTriangle T)

/-- The side line `CA` is nonempty. -/
theorem lineCA_nonempty : (lineCA T : Set (EuclideanSpace ℝ (Fin 2))).Nonempty :=
  lineBC_nonempty (cycTriangle T)

instance : Nonempty (lineAB T) := (lineAB_nonempty T).to_subtype
instance : Nonempty (lineBC T) := (lineBC_nonempty T).to_subtype
instance : Nonempty (lineCA T) := (lineCA_nonempty T).to_subtype

/-- The direction of side line `AB` is one-dimensional. -/
theorem finrank_direction_lineAB : Module.finrank ℝ (lineAB T).direction = 1 := by
  rw [lineAB, direction_affineSpan, Set.pair_comm, vectorSpan_pair]
  exact finrank_span_singleton (sub_ne_zero.mpr (T.independent.injective.ne (by decide)))

/-- The direction of side line `BC` is one-dimensional. -/
theorem finrank_direction_lineBC : Module.finrank ℝ (lineBC T).direction = 1 :=
  finrank_direction_lineAB (cycTriangle T)

/-- The direction of side line `CA` is one-dimensional. -/
theorem finrank_direction_lineCA : Module.finrank ℝ (lineCA T).direction = 1 :=
  finrank_direction_lineBC (cycTriangle T)

/-- Interior angle at vertex `A = T.points 0` of a planar triangle. -/
def angleA : ℝ := EuclideanGeometry.angle (T.points 1) (T.points 0) (T.points 2)

/-- Interior angle at vertex `B = T.points 1` of a planar triangle. -/
def angleB : ℝ := EuclideanGeometry.angle (T.points 2) (T.points 1) (T.points 0)

/-- Interior angle at vertex `C = T.points 2` of a planar triangle. -/
def angleC : ℝ := EuclideanGeometry.angle (T.points 0) (T.points 2) (T.points 1)

lemma angleA_def : angleA T = EuclideanGeometry.angle (T.points 1) (T.points 0) (T.points 2) := by
  rfl
lemma angleB_def : angleB T = EuclideanGeometry.angle (T.points 2) (T.points 1) (T.points 0) := by
  rfl
lemma angleC_def : angleC T = EuclideanGeometry.angle (T.points 0) (T.points 2) (T.points 1) := by
  rfl

@[simp] lemma angleA_cyc : angleA (cycTriangle T) = angleB T := by rfl
@[simp] lemma angleB_cyc : angleB (cycTriangle T) = angleC T := by rfl
@[simp] lemma angleC_cyc : angleC (cycTriangle T) = angleA T := by rfl

/-- The interior angle at vertex `A` lies strictly between `0` and `π`. -/
theorem angleA_bounds : 0 < angleA T ∧ angleA T < Real.pi := by
  have hnc : ¬Collinear ℝ ({T.points 1, T.points 0, T.points 2} :
      Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [Set.insert_comm (T.points 1) (T.points 0)]; exact not_collinear_points T
  exact ⟨angle_pos_of_not_collinear hnc, angle_lt_pi_of_not_collinear hnc⟩

/-- The interior angle at vertex `B` lies strictly between `0` and `π`. -/
theorem angleB_bounds : 0 < angleB T ∧ angleB T < Real.pi := angleA_bounds (cycTriangle T)

/-- The interior angle at vertex `C` lies strictly between `0` and `π`. -/
theorem angleC_bounds : 0 < angleC T ∧ angleC T < Real.pi := angleB_bounds (cycTriangle T)

/-- The interior angle at vertex `A` is strictly positive. -/
theorem angleA_pos : 0 < angleA T := (angleA_bounds T).1

/-- The interior angle at vertex `A` is strictly less than `π`. -/
theorem angleA_lt_pi : angleA T < Real.pi := (angleA_bounds T).2

/-- The interior angle at vertex `B` is strictly positive. -/
theorem angleB_pos : 0 < angleB T := (angleB_bounds T).1

/-- The interior angle at vertex `B` is strictly less than `π`. -/
theorem angleB_lt_pi : angleB T < Real.pi := (angleB_bounds T).2

/-- The interior angle at vertex `C` is strictly positive. -/
theorem angleC_pos : 0 < angleC T := (angleC_bounds T).1

/-- The interior angle at vertex `C` is strictly less than `π`. -/
theorem angleC_lt_pi : angleC T < Real.pi := (angleC_bounds T).2

/-- The three interior angles of a planar triangle sum to `π`. -/
theorem angleA_add_angleB_add_angleC : angleA T + angleB T + angleC T = Real.pi := by
  have h := EuclideanGeometry.angle_add_angle_add_angle_eq_pi (T.points 2)
    (T.independent.injective.ne (by decide : (1 : Fin 3) ≠ 0))
  rw [angle_comm (T.points 2) (T.points 0) (T.points 1),
    angle_comm (T.points 1) (T.points 2) (T.points 0),
    angle_comm (T.points 0) (T.points 1) (T.points 2)] at h
  simp only [angleA, angleB, angleC]; linarith

/-- Cotangent of half the interior angle at vertex `A`. -/
def cotHalfA : ℝ := Real.cos (angleA T / 2) / Real.sin (angleA T / 2)

/-- Cotangent of half the interior angle at vertex `B`. -/
def cotHalfB : ℝ := Real.cos (angleB T / 2) / Real.sin (angleB T / 2)

/-- Cotangent of half the interior angle at vertex `C`. -/
def cotHalfC : ℝ := Real.cos (angleC T / 2) / Real.sin (angleC T / 2)

lemma cotHalfA_def : cotHalfA T = Real.cos (angleA T / 2) / Real.sin (angleA T / 2) := by rfl
lemma cotHalfB_def : cotHalfB T = Real.cos (angleB T / 2) / Real.sin (angleB T / 2) := by rfl
lemma cotHalfC_def : cotHalfC T = Real.cos (angleC T / 2) / Real.sin (angleC T / 2) := by rfl

@[simp] lemma cotHalfA_cyc : cotHalfA (cycTriangle T) = cotHalfB T := by rfl
@[simp] lemma cotHalfB_cyc : cotHalfB (cycTriangle T) = cotHalfC T := by rfl
@[simp] lemma cotHalfC_cyc : cotHalfC (cycTriangle T) = cotHalfA T := by rfl

/-- The half-angle cotangent at vertex `A` is strictly positive. -/
theorem cotHalfA_pos : 0 < cotHalfA T := by
  have hpos := angleA_pos T; have hlt := angleA_lt_pi T
  exact div_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
    (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith))

/-- The half-angle cotangent at vertex `B` is strictly positive. -/
theorem cotHalfB_pos : 0 < cotHalfB T := cotHalfA_pos (cycTriangle T)

/-- The half-angle cotangent at vertex `C` is strictly positive. -/
theorem cotHalfC_pos : 0 < cotHalfC T := cotHalfB_pos (cycTriangle T)

/-- In any planar triangle, the sum of the three half-angle cotangents equals their product. -/
theorem cotHalf_add_eq_mul :
    cotHalfA T + cotHalfB T + cotHalfC T = cotHalfA T * cotHalfB T * cotHalfC T := by
  have hsum := angleA_add_angleB_add_angleC T
  obtain ⟨hA0, hA1⟩ := angleA_bounds T
  obtain ⟨hB0, hB1⟩ := angleB_bounds T
  obtain ⟨hC0, hC1⟩ := angleC_bounds T
  have hsA : Real.sin (angleA T / 2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  have hsB : Real.sin (angleB T / 2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  have hsC : Real.sin (angleC T / 2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  have hc_eq : angleC T / 2 = Real.pi / 2 - (angleA T / 2 + angleB T / 2) := by linarith
  rw [cotHalfA, cotHalfB, cotHalfC]
  field_simp [hsA, hsB, hsC]
  rw [hc_eq, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, Real.sin_add, Real.cos_add]
  ring

/-- Unit vector pointing from vertex `0` to vertex `1` along side `AB`. -/
def unitDirAB : EuclideanSpace ℝ (Fin 2) := (sideAB T)⁻¹ • (T.points 1 - T.points 0)

/-- Unit vector pointing from vertex `1` to vertex `2` along side `BC`. -/
def unitDirBC : EuclideanSpace ℝ (Fin 2) := (sideBC T)⁻¹ • (T.points 2 - T.points 1)

/-- Unit vector pointing from vertex `2` to vertex `0` along side `CA`. -/
def unitDirCA : EuclideanSpace ℝ (Fin 2) := (sideCA T)⁻¹ • (T.points 0 - T.points 2)

lemma unitDirAB_def : unitDirAB T = (sideAB T)⁻¹ • (T.points 1 - T.points 0) := by rfl
lemma unitDirBC_def : unitDirBC T = (sideBC T)⁻¹ • (T.points 2 - T.points 1) := by rfl
lemma unitDirCA_def : unitDirCA T = (sideCA T)⁻¹ • (T.points 0 - T.points 2) := by rfl

@[simp] lemma unitDirAB_cyc : unitDirAB (cycTriangle T) = unitDirBC T := by rfl
@[simp] lemma unitDirBC_cyc : unitDirBC (cycTriangle T) = unitDirCA T := by rfl
@[simp] lemma unitDirCA_cyc : unitDirCA (cycTriangle T) = unitDirAB T := by rfl

@[simp] theorem norm_unitDirAB : ‖unitDirAB T‖ = 1 := by
  rw [unitDirAB, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (sideAB_pos T),
    ← dist_eq_norm, dist_comm, ← sideAB_def, inv_mul_cancel₀ (sideAB_pos T).ne']

@[simp] theorem norm_unitDirBC : ‖unitDirBC T‖ = 1 := norm_unitDirAB (cycTriangle T)
@[simp] theorem norm_unitDirCA : ‖unitDirCA T‖ = 1 := norm_unitDirBC (cycTriangle T)

/-- Scaling `unitDirAB T` by `sideAB T` recovers the side vector `B - A`. -/
theorem sideAB_smul_unitDirAB : sideAB T • unitDirAB T = T.points 1 - T.points 0 := by
  rw [unitDirAB, smul_smul, mul_inv_cancel₀ (sideAB_pos T).ne', one_smul]

/-- Scaling `unitDirBC T` by `sideBC T` recovers the side vector `C - B`. -/
theorem sideBC_smul_unitDirBC : sideBC T • unitDirBC T = T.points 2 - T.points 1 :=
  sideAB_smul_unitDirAB (cycTriangle T)

/-- Scaling `unitDirCA T` by `sideCA T` recovers the side vector `A - C`. -/
theorem sideCA_smul_unitDirCA : sideCA T • unitDirCA T = T.points 0 - T.points 2 :=
  sideBC_smul_unitDirBC (cycTriangle T)

/-- Orthonormal basis expansion of a planar vector along orthogonal unit vectors `u` and `n`. -/
theorem eq_inner_smul_add_inner_smul_of_orthonormal
    {u n : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) (hn : ‖n‖ = 1) (hun : ⟪u, n⟫_ℝ = 0)
    (v : EuclideanSpace ℝ (Fin 2)) :
    v = ⟪u, v⟫_ℝ • u + ⟪n, v⟫_ℝ • n := by
  have hu2 : u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 = 1 := by
    have h := real_inner_self_eq_norm_sq u
    rw [hu, one_pow] at h
    simpa only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial, ← sq] using h
  have hn2 : n.ofLp 0 ^ 2 + n.ofLp 1 ^ 2 = 1 := by
    have h := real_inner_self_eq_norm_sq n
    rw [hn, one_pow] at h
    simpa only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial, ← sq] using h
  have hun' : u.ofLp 0 * n.ofLp 0 + u.ofLp 1 * n.ofLp 1 = 0 := by
    simpa [PiLp.inner_apply, Fin.sum_univ_two, mul_comm] using hun
  have hlag : (u.ofLp 0 * n.ofLp 1 - u.ofLp 1 * n.ofLp 0) ^ 2 = 1 := by
    calc (u.ofLp 0 * n.ofLp 1 - u.ofLp 1 * n.ofLp 0) ^ 2
        = (u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2) * (n.ofLp 0 ^ 2 + n.ofLp 1 ^ 2) -
          (u.ofLp 0 * n.ofLp 0 + u.ofLp 1 * n.ofLp 1) ^ 2 := by ring
      _ = 1 := by rw [hu2, hn2, hun']; ring
  have hn0_sq : u.ofLp 0 ^ 2 + n.ofLp 0 ^ 2 = 1 := by
    linear_combination (1 - u.ofLp 0 ^ 2) * hn2 + n.ofLp 1 ^ 2 * hu2 +
      (u.ofLp 0 * n.ofLp 0 - u.ofLp 1 * n.ofLp 1) * hun'
  have hn1_sq : u.ofLp 1 ^ 2 + n.ofLp 1 ^ 2 = 1 := by linear_combination hu2 + hn2 - hn0_sq
  have hcross : u.ofLp 0 * u.ofLp 1 + n.ofLp 0 * n.ofLp 1 = 0 := by
    have hsq : (u.ofLp 0 * u.ofLp 1 + n.ofLp 0 * n.ofLp 1) ^ 2 = 0 := by
      linear_combination (u.ofLp 0 ^ 2 + n.ofLp 0 ^ 2) * hn1_sq + hn0_sq - hlag
    exact eq_zero_of_pow_eq_zero hsq
  ext i; fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
    linear_combination -v.ofLp 0 * hn0_sq - v.ofLp 1 * hcross
  · simp only [Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
    linear_combination -v.ofLp 0 * hcross - v.ofLp 1 * hn1_sq

/-- Parseval norm-square identity for a planar vector in an orthonormal frame `(u, n)`. -/
theorem norm_sq_eq_inner_sq_add_inner_sq_of_orthonormal
    {u n : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) (hn : ‖n‖ = 1) (hun : ⟪u, n⟫_ℝ = 0)
    (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = ⟪u, v⟫_ℝ ^ 2 + ⟪n, v⟫_ℝ ^ 2 := by
  conv_lhs => rw [eq_inner_smul_add_inner_smul_of_orthonormal hu hn hun v]
  rw [norm_add_sq_real, norm_smul, norm_smul, hu, hn, inner_smul_left, inner_smul_right, hun]
  simp only [Real.norm_eq_abs, mul_one, mul_zero, sq_abs, RCLike.conj_to_real]; ring

/-- Inward unit normal to side `AB`, pointing strictly toward opposite vertex `C`. -/
def inwardNormalAB : EuclideanSpace ℝ (Fin 2) :=
  NormedSpace.normalize ((T.points 2 - T.points 0) -
    ⟪unitDirAB T, T.points 2 - T.points 0⟫_ℝ • unitDirAB T)

/-- Inward unit normal to side `BC`, pointing strictly toward opposite vertex `A`. -/
def inwardNormalBC : EuclideanSpace ℝ (Fin 2) :=
  NormedSpace.normalize ((T.points 0 - T.points 1) -
    ⟪unitDirBC T, T.points 0 - T.points 1⟫_ℝ • unitDirBC T)

/-- Inward unit normal to side `CA`, pointing strictly toward opposite vertex `B`. -/
def inwardNormalCA : EuclideanSpace ℝ (Fin 2) :=
  NormedSpace.normalize ((T.points 1 - T.points 2) -
    ⟪unitDirCA T, T.points 1 - T.points 2⟫_ℝ • unitDirCA T)

lemma inwardNormalAB_def :
    inwardNormalAB T = NormedSpace.normalize ((T.points 2 - T.points 0) -
      ⟪unitDirAB T, T.points 2 - T.points 0⟫_ℝ • unitDirAB T) := by rfl

lemma inwardNormalBC_def :
    inwardNormalBC T = NormedSpace.normalize ((T.points 0 - T.points 1) -
      ⟪unitDirBC T, T.points 0 - T.points 1⟫_ℝ • unitDirBC T) := by rfl

lemma inwardNormalCA_def :
    inwardNormalCA T = NormedSpace.normalize ((T.points 1 - T.points 2) -
      ⟪unitDirCA T, T.points 1 - T.points 2⟫_ℝ • unitDirCA T) := by rfl

@[simp] lemma inwardNormalAB_cyc : inwardNormalAB (cycTriangle T) = inwardNormalBC T := by rfl
@[simp] lemma inwardNormalBC_cyc : inwardNormalBC (cycTriangle T) = inwardNormalCA T := by rfl
@[simp] lemma inwardNormalCA_cyc : inwardNormalCA (cycTriangle T) = inwardNormalAB T := by rfl

private lemma inner_unitDirAB_opp_sub :
    ⟪unitDirAB T, T.points 2 - T.points 0⟫_ℝ = sideCA T * Real.cos (angleA T) := by
  have hc := InnerProductGeometry.cos_angle_mul_norm_mul_norm
    (T.points 1 - T.points 0) (T.points 2 - T.points 0)
  have hBA : ‖T.points 1 - T.points 0‖ = sideAB T := by
    rw [← dist_eq_norm, dist_comm, sideAB_def]
  have hCA : ‖T.points 2 - T.points 0‖ = sideCA T := by rw [← dist_eq_norm, sideCA_def]
  change Real.cos (angleA T) * (‖T.points 1 - T.points 0‖ * ‖T.points 2 - T.points 0‖) =
    ⟪T.points 1 - T.points 0, T.points 2 - T.points 0⟫_ℝ at hc
  rw [hBA, hCA] at hc
  rw [unitDirAB, real_inner_smul_left, ← hc]
  field_simp [(sideAB_pos T).ne']

private lemma norm_orthComp_AB :
    ‖(T.points 2 - T.points 0) - ⟪unitDirAB T, T.points 2 - T.points 0⟫_ℝ • unitDirAB T‖ =
      sideCA T * Real.sin (angleA T) := by
  set w := (T.points 2 - T.points 0) - ⟪unitDirAB T, T.points 2 - T.points 0⟫_ℝ • unitDirAB T
  have hCA : ‖T.points 2 - T.points 0‖ = sideCA T := by rw [← dist_eq_norm, sideCA_def]
  have hcomm : ⟪T.points 2 - T.points 0, unitDirAB T⟫_ℝ = sideCA T * Real.cos (angleA T) := by
    rw [real_inner_comm, inner_unitDirAB_opp_sub]
  have hsq : ‖w‖ ^ 2 = (sideCA T * Real.sin (angleA T)) ^ 2 := by
    rw [norm_sub_sq_real, hCA, norm_smul, norm_unitDirAB, Real.norm_eq_abs, mul_one, sq_abs,
      inner_smul_right, inner_unitDirAB_opp_sub, hcomm]
    linear_combination -sideCA T ^ 2 * Real.sin_sq_add_cos_sq (angleA T)
  exact (sq_eq_sq₀ (norm_nonneg w) (mul_nonneg (sideCA_pos T).le
    (Real.sin_pos_of_pos_of_lt_pi (angleA_pos T) (angleA_lt_pi T)).le)).mp hsq

private lemma sideCA_mul_sin_angleA_smul_inwardNormalAB :
    (sideCA T * Real.sin (angleA T)) • inwardNormalAB T =
      (T.points 2 - T.points 0) - ⟪unitDirAB T, T.points 2 - T.points 0⟫_ℝ • unitDirAB T := by
  have hpos : 0 < sideCA T * Real.sin (angleA T) :=
    mul_pos (sideCA_pos T) (Real.sin_pos_of_pos_of_lt_pi (angleA_pos T) (angleA_lt_pi T))
  rw [inwardNormalAB, NormedSpace.normalize, norm_orthComp_AB, smul_smul,
    mul_inv_cancel₀ hpos.ne', one_smul]

@[simp] theorem norm_inwardNormalAB : ‖inwardNormalAB T‖ = 1 := by
  rw [inwardNormalAB, NormedSpace.norm_normalize]
  intro h0
  have hn := norm_orthComp_AB T
  rw [h0, norm_zero] at hn
  linarith [mul_pos (sideCA_pos T) (Real.sin_pos_of_pos_of_lt_pi (angleA_pos T) (angleA_lt_pi T))]

@[simp] theorem norm_inwardNormalBC : ‖inwardNormalBC T‖ = 1 := norm_inwardNormalAB (cycTriangle T)
@[simp] theorem norm_inwardNormalCA : ‖inwardNormalCA T‖ = 1 := norm_inwardNormalBC (cycTriangle T)

@[simp] theorem inner_inwardNormalAB_unitDirAB : ⟪inwardNormalAB T, unitDirAB T⟫_ℝ = 0 := by
  apply mul_left_cancel₀
    (mul_pos (sideCA_pos T) (Real.sin_pos_of_pos_of_lt_pi (angleA_pos T) (angleA_lt_pi T))).ne'
  rw [← real_inner_smul_left, sideCA_mul_sin_angleA_smul_inwardNormalAB, inner_sub_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq, norm_unitDirAB,
    real_inner_comm (unitDirAB T)]
  ring

@[simp] theorem inner_unitDirAB_inwardNormalAB : ⟪unitDirAB T, inwardNormalAB T⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_inwardNormalAB_unitDirAB]

@[simp] theorem inner_inwardNormalBC_unitDirBC : ⟪inwardNormalBC T, unitDirBC T⟫_ℝ = 0 :=
  inner_inwardNormalAB_unitDirAB (cycTriangle T)
@[simp] theorem inner_unitDirBC_inwardNormalBC : ⟪unitDirBC T, inwardNormalBC T⟫_ℝ = 0 :=
  inner_unitDirAB_inwardNormalAB (cycTriangle T)
@[simp] theorem inner_inwardNormalCA_unitDirCA : ⟪inwardNormalCA T, unitDirCA T⟫_ℝ = 0 :=
  inner_inwardNormalBC_unitDirBC (cycTriangle T)
@[simp] theorem inner_unitDirCA_inwardNormalCA : ⟪unitDirCA T, inwardNormalCA T⟫_ℝ = 0 :=
  inner_unitDirBC_inwardNormalBC (cycTriangle T)

/-- `inwardNormalAB T` is orthogonal to the side vector `B - A`. -/
theorem inner_inwardNormalAB_sub_eq_zero : ⟪inwardNormalAB T, T.points 1 - T.points 0⟫_ℝ = 0 := by
  rw [← sideAB_smul_unitDirAB, real_inner_smul_right, inner_inwardNormalAB_unitDirAB, mul_zero]

/-- `inwardNormalBC T` is orthogonal to the side vector `C - B`. -/
theorem inner_inwardNormalBC_sub_eq_zero : ⟪inwardNormalBC T, T.points 2 - T.points 1⟫_ℝ = 0 :=
  inner_inwardNormalAB_sub_eq_zero (cycTriangle T)

/-- `inwardNormalCA T` is orthogonal to the side vector `A - C`. -/
theorem inner_inwardNormalCA_sub_eq_zero : ⟪inwardNormalCA T, T.points 0 - T.points 2⟫_ℝ = 0 :=
  inner_inwardNormalBC_sub_eq_zero (cycTriangle T)

/-- `inwardNormalAB T` lies in the orthogonal complement of `(lineAB T).direction`. -/
theorem inwardNormalAB_mem_direction_orthogonal : inwardNormalAB T ∈ (lineAB T).directionᗮ := by
  rw [lineAB, direction_affineSpan, Set.pair_comm, vectorSpan_pair,
    Submodule.mem_orthogonal_singleton_iff_inner_left]
  exact inner_inwardNormalAB_sub_eq_zero T

/-- `inwardNormalBC T` lies in the orthogonal complement of `(lineBC T).direction`. -/
theorem inwardNormalBC_mem_direction_orthogonal : inwardNormalBC T ∈ (lineBC T).directionᗮ :=
  inwardNormalAB_mem_direction_orthogonal (cycTriangle T)

/-- `inwardNormalCA T` lies in the orthogonal complement of `(lineCA T).direction`. -/
theorem inwardNormalCA_mem_direction_orthogonal : inwardNormalCA T ∈ (lineCA T).directionᗮ :=
  inwardNormalBC_mem_direction_orthogonal (cycTriangle T)

private lemma inner_inwardNormalAB_opp_eq_sin :
    ⟪inwardNormalAB T, T.points 2 - T.points 0⟫_ℝ = sideCA T * Real.sin (angleA T) := by
  have hip : ⟪inwardNormalAB T, (sideCA T * Real.sin (angleA T)) • inwardNormalAB T⟫_ℝ =
      ⟪inwardNormalAB T, (T.points 2 - T.points 0) -
        ⟪unitDirAB T, T.points 2 - T.points 0⟫_ℝ • unitDirAB T⟫_ℝ :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 2) => ⟪inwardNormalAB T, v⟫_ℝ)
      (sideCA_mul_sin_angleA_smul_inwardNormalAB T)
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq, norm_inwardNormalAB, inner_sub_right,
    real_inner_smul_right, inner_inwardNormalAB_unitDirAB] at hip
  linarith

private lemma inner_inwardNormalAB_opp_eq_height :
    ⟪inwardNormalAB T, T.points 2 - T.points 0⟫_ℝ = T.height 2 := by
  have hh := T.height_eq_sin_mul_dist (i₁ := 2) (i₂ := 0) (i₃ := 1)
    (by decide) (by decide) (by decide)
  rw [angle_comm (T.points 2) (T.points 0) (T.points 1)] at hh
  rw [inner_inwardNormalAB_opp_eq_sin, hh, sideCA_def, angleA_def, mul_comm]

/-- `inwardNormalAB T` points strictly toward opposite vertex `C`. -/
theorem inner_inwardNormalAB_opp_pos : 0 < ⟪inwardNormalAB T, T.points 2 - T.points 0⟫_ℝ := by
  rw [inner_inwardNormalAB_opp_eq_height]; exact T.height_pos 2

/-- `inwardNormalBC T` points strictly toward opposite vertex `A`. -/
theorem inner_inwardNormalBC_opp_pos : 0 < ⟪inwardNormalBC T, T.points 0 - T.points 1⟫_ℝ :=
  inner_inwardNormalAB_opp_pos (cycTriangle T)

/-- `inwardNormalCA T` points strictly toward opposite vertex `B`. -/
theorem inner_inwardNormalCA_opp_pos : 0 < ⟪inwardNormalCA T, T.points 1 - T.points 2⟫_ℝ :=
  inner_inwardNormalBC_opp_pos (cycTriangle T)

/-- Swapping vertices `0` and `1` of a planar triangle preserves `inwardNormalAB`. -/
theorem inwardNormal_swap_AB :
    inwardNormalAB (T.reindex (Equiv.swap (0 : Fin 3) 1)) = inwardNormalAB T := by
  let T' := T.reindex (Equiv.swap (0 : Fin 3) 1)
  have hp0 : T'.points 0 = T.points 1 := rfl
  have hp1 : T'.points 1 = T.points 0 := rfl
  have hp2 : T'.points 2 = T.points 2 := rfl
  have hside : sideAB T' = sideAB T := by simp [sideAB, hp0, hp1, dist_comm]
  have hu : unitDirAB T' = -unitDirAB T := by
    simp only [unitDirAB, hside, hp0, hp1, ← neg_sub (T.points 1) (T.points 0), smul_neg]
  have hw : (T'.points 2 - T'.points 0) -
        ⟪unitDirAB T', T'.points 2 - T'.points 0⟫_ℝ • unitDirAB T' =
      (T.points 2 - T.points 0) - ⟪unitDirAB T, T.points 2 - T.points 0⟫_ℝ • unitDirAB T := by
    have hrel : T.points 2 - T.points 1 =
        (T.points 2 - T.points 0) - sideAB T • unitDirAB T := by
      rw [sideAB_smul_unitDirAB]; abel
    rw [hp2, hp0, hu, hrel, inner_neg_left, smul_neg, neg_smul, neg_neg, inner_sub_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, norm_unitDirAB, one_pow, mul_one,
      sub_smul]
    abel
  rw [inwardNormalAB, inwardNormalAB, hw]

/-- Inner product of `unitDirAB T` and `unitDirCA T` in terms of `cos (angleA T)`. -/
theorem inner_unitDirAB_unitDirCA : ⟪unitDirAB T, unitDirCA T⟫_ℝ = -Real.cos (angleA T) := by
  have h := inner_unitDirAB_opp_sub T
  rw [show T.points 2 - T.points 0 = -(sideCA T • unitDirCA T) by
    rw [sideCA_smul_unitDirCA, neg_sub], inner_neg_right, real_inner_smul_right] at h
  apply mul_left_cancel₀ (sideCA_pos T).ne'; linarith

/-- Inner product of `inwardNormalAB T` and `unitDirCA T` in terms of `sin (angleA T)`. -/
theorem inner_inwardNormalAB_unitDirCA :
    ⟪inwardNormalAB T, unitDirCA T⟫_ℝ = -Real.sin (angleA T) := by
  have h := inner_inwardNormalAB_opp_eq_sin T
  rw [show T.points 2 - T.points 0 = -(sideCA T • unitDirCA T) by
    rw [sideCA_smul_unitDirCA, neg_sub], inner_neg_right, real_inner_smul_right] at h
  apply mul_left_cancel₀ (sideCA_pos T).ne'; linarith

/-- Inner product of `unitDirAB T` and `inwardNormalCA T` in terms of `sin (angleA T)`. -/
theorem inner_unitDirAB_inwardNormalCA :
    ⟪unitDirAB T, inwardNormalCA T⟫_ℝ = Real.sin (angleA T) := by
  let T_swap := (cycTriangle (cycTriangle T)).reindex (Equiv.swap (0 : Fin 3) 1)
  have hn : inwardNormalAB T_swap = inwardNormalCA T := by
    rw [inwardNormal_swap_AB, inwardNormalAB_cyc, inwardNormalBC_cyc]
  have h1 := inner_inwardNormalAB_opp_eq_sin T_swap
  have hp0 : T_swap.points 0 = T.points 0 := rfl
  have hp1 : T_swap.points 1 = T.points 2 := rfl
  have hp2 : T_swap.points 2 = T.points 1 := rfl
  have hA : angleA T_swap = angleA T := by simp only [angleA, hp0, hp1, hp2, angle_comm]
  have hCA : sideCA T_swap = sideAB T := by simp only [sideCA, sideAB, hp0, hp2, dist_comm]
  rw [hn, hp2, hp0, hCA, hA, ← sideAB_smul_unitDirAB, real_inner_smul_right, real_inner_comm] at h1
  exact mul_left_cancel₀ (sideAB_pos T).ne' h1

/-- Inner product of `inwardNormalAB T` and `inwardNormalCA T` in terms of `cos (angleA T)`. -/
theorem inner_inwardNormalAB_inwardNormalCA :
    ⟪inwardNormalAB T, inwardNormalCA T⟫_ℝ = -Real.cos (angleA T) := by
  have hexp := eq_inner_smul_add_inner_smul_of_orthonormal
    (norm_unitDirAB T) (norm_inwardNormalAB T) (inner_unitDirAB_inwardNormalAB T) (unitDirCA T)
  have h0 : ⟪unitDirCA T, inwardNormalCA T⟫_ℝ = 0 := inner_unitDirCA_inwardNormalCA T
  rw [hexp, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    inner_unitDirAB_unitDirCA, inner_inwardNormalAB_unitDirCA,
    inner_unitDirAB_inwardNormalCA] at h0
  apply mul_left_cancel₀ (Real.sin_pos_of_pos_of_lt_pi (angleA_pos T) (angleA_lt_pi T)).ne'
  linarith

/-- Inner product of `unitDirAB T` and `inwardNormalBC T` in terms of `sin (angleB T)`. -/
theorem inner_unitDirAB_inwardNormalBC :
    ⟪unitDirAB T, inwardNormalBC T⟫_ℝ = -Real.sin (angleB T) := by
  simpa only [inwardNormalAB_cyc, unitDirCA_cyc, angleA_cyc, real_inner_comm] using
    inner_inwardNormalAB_unitDirCA (cycTriangle T)

/-- Inner product of `inwardNormalAB T` and `inwardNormalBC T` in terms of `cos (angleB T)`. -/
theorem inner_inwardNormalAB_inwardNormalBC :
    ⟪inwardNormalAB T, inwardNormalBC T⟫_ℝ = -Real.cos (angleB T) := by
  simpa only [inwardNormalAB_cyc, inwardNormalCA_cyc, angleA_cyc, real_inner_comm] using
    inner_inwardNormalAB_inwardNormalCA (cycTriangle T)

/-- The signed height of `T.incenter` above side `AB` equals `T.inradius`. -/
theorem inner_inwardNormalAB_incenter :
    ⟪inwardNormalAB T, T.incenter - T.points 0⟫_ℝ = T.inradius := by
  have hwsum : ∑ i : Fin 3, T.excenterWeights ∅ i = 1 :=
    T.excenterExists_empty.sum_excenterWeights_eq_one
  have hsub : T.incenter - T.points 0 =
      ∑ i : Fin 3, T.excenterWeights ∅ i • (T.points i - T.points 0) := by
    rw [T.incenter_eq_affineCombination]
    simpa only [vsub_eq_sub] using
      (Finset.univ.sum_smul_vsub_const_eq_affineCombination_vsub
        (T.excenterWeights ∅) T.points (T.points 0) hwsum).symm
  rw [hsub, Fin.sum_univ_three, sub_self, smul_zero, zero_add, inner_add_right,
    inner_smul_right, inner_smul_right, inner_inwardNormalAB_sub_eq_zero, mul_zero, zero_add,
    inner_inwardNormalAB_opp_eq_height]
  have hpos : 0 < ∑ j : Fin 3, T.excenterWeightsUnnorm ∅ j := T.sum_excenterWeightsUnnorm_empty_pos
  rw [Affine.Simplex.excenterWeights, Pi.smul_apply, smul_eq_mul,
    Affine.Simplex.excenterWeightsUnnorm_empty_apply, T.inradius_eq_abs_inv_sum,
    abs_of_pos (inv_pos.mpr hpos), mul_assoc, inv_mul_cancel₀ (T.height_pos 2).ne', mul_one]

/-- The signed height of `T.incenter` above side `BC` equals `T.inradius`. -/
theorem inner_inwardNormalBC_incenter :
    ⟪inwardNormalBC T, T.incenter - T.points 1⟫_ℝ = T.inradius := by
  simpa using inner_inwardNormalAB_incenter (cycTriangle T)

/-- The signed height of `T.incenter` above side `CA` equals `T.inradius`. -/
theorem inner_inwardNormalCA_incenter :
    ⟪inwardNormalCA T, T.incenter - T.points 2⟫_ℝ = T.inradius := by
  simpa using inner_inwardNormalBC_incenter (cycTriangle T)

/-- The signed height of `T.incenter` above side `AB` measured from vertex `1` equals
`T.inradius`. -/
theorem inner_inwardNormalAB_incenter_one :
    ⟪inwardNormalAB T, T.incenter - T.points 1⟫_ℝ = T.inradius := by
  rw [show T.incenter - T.points 1 = (T.incenter - T.points 0) - (T.points 1 - T.points 0) by abel,
    inner_sub_right, inner_inwardNormalAB_incenter, inner_inwardNormalAB_sub_eq_zero, sub_zero]

/-- The signed height of `T.incenter` above side `CA` measured from vertex `0` equals
`T.inradius`. -/
theorem inner_inwardNormalCA_incenter_zero :
    ⟪inwardNormalCA T, T.incenter - T.points 0⟫_ℝ = T.inradius := by
  simpa using inner_inwardNormalAB_incenter_one (cycTriangle (cycTriangle T))

/-- Half-angle cotangent identity `(1 + cos θ) / sin θ = cos (θ / 2) / sin (θ / 2)` on `(0, π)`. -/
theorem one_add_cos_div_sin_eq_cotHalf {θ : ℝ} (h0 : 0 < θ) (hpi : θ < Real.pi) :
    (1 + Real.cos θ) / Real.sin θ = Real.cos (θ / 2) / Real.sin (θ / 2) := by
  have h2 : θ = 2 * (θ / 2) := by ring
  have hs : Real.sin (θ / 2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  have hc : Real.cos (θ / 2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'
  conv_lhs => rw [h2, Real.cos_two_mul, Real.sin_two_mul]
  have hsin_ne : 2 * Real.sin (θ / 2) * Real.cos (θ / 2) ≠ 0 := by positivity
  field_simp [hs, hc, hsin_ne]; ring

/-- Decomposition of a vector having equal inner products `s` with `inwardNormalAB T` and
`inwardNormalCA T` in the `AB` orthonormal side frame. -/
theorem eq_cotHalfA_smul_add_smul_of_inner_eq {v : EuclideanSpace ℝ (Fin 2)} {s : ℝ}
    (hAB : ⟪inwardNormalAB T, v⟫_ℝ = s) (hCA : ⟪inwardNormalCA T, v⟫_ℝ = s) :
    v = (s * cotHalfA T) • unitDirAB T + s • inwardNormalAB T := by
  have hexp := eq_inner_smul_add_inner_smul_of_orthonormal
    (norm_unitDirAB T) (norm_inwardNormalAB T) (inner_unitDirAB_inwardNormalAB T) v
  rw [hAB] at hexp
  have hip := congrArg (⟪·, inwardNormalCA T⟫_ℝ) hexp
  simp only [inner_add_left, real_inner_smul_left, inner_unitDirAB_inwardNormalCA,
    inner_inwardNormalAB_inwardNormalCA] at hip
  rw [real_inner_comm, hCA] at hip
  have hsin : Real.sin (angleA T) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (angleA_pos T) (angleA_lt_pi T)).ne'
  have ht : ⟪unitDirAB T, v⟫_ℝ = s * cotHalfA T := by
    rw [cotHalfA, ← one_add_cos_div_sin_eq_cotHalf (angleA_pos T) (angleA_lt_pi T)]
    apply mul_right_cancel₀ hsin; field_simp [hsin]; linarith
  rwa [ht] at hexp

/-- Decomposition of a vector having equal inner products `s` with `inwardNormalAB T` and
`inwardNormalBC T` in the `AB` orthonormal side frame. -/
theorem eq_neg_cotHalfB_smul_add_smul_of_inner_eq {v : EuclideanSpace ℝ (Fin 2)} {s : ℝ}
    (hAB : ⟪inwardNormalAB T, v⟫_ℝ = s) (hBC : ⟪inwardNormalBC T, v⟫_ℝ = s) :
    v = -(s * cotHalfB T) • unitDirAB T + s • inwardNormalAB T := by
  have hexp := eq_inner_smul_add_inner_smul_of_orthonormal
    (norm_unitDirAB T) (norm_inwardNormalAB T) (inner_unitDirAB_inwardNormalAB T) v
  rw [hAB] at hexp
  have hip := congrArg (⟪·, inwardNormalBC T⟫_ℝ) hexp
  simp only [inner_add_left, real_inner_smul_left, inner_unitDirAB_inwardNormalBC,
    inner_inwardNormalAB_inwardNormalBC] at hip
  rw [real_inner_comm, hBC] at hip
  have hsin : Real.sin (angleB T) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (angleB_pos T) (angleB_lt_pi T)).ne'
  have ht : ⟪unitDirAB T, v⟫_ℝ = -(s * cotHalfB T) := by
    rw [cotHalfB, ← one_add_cos_div_sin_eq_cotHalf (angleB_pos T) (angleB_lt_pi T)]
    apply mul_right_cancel₀ hsin; field_simp [hsin]; linarith
  rwa [ht] at hexp

/-- Decomposition of `T.incenter - T.points 0` in the `AB` orthonormal side frame. -/
theorem incenter_sub_zero_eq :
    T.incenter - T.points 0 =
      (T.inradius * cotHalfA T) • unitDirAB T + T.inradius • inwardNormalAB T :=
  eq_cotHalfA_smul_add_smul_of_inner_eq T
    (inner_inwardNormalAB_incenter T) (inner_inwardNormalCA_incenter_zero T)

/-- Decomposition of `T.incenter - T.points 1` in the `AB` orthonormal side frame. -/
theorem incenter_sub_one_eq_AB :
    T.incenter - T.points 1 =
      -(T.inradius * cotHalfB T) • unitDirAB T + T.inradius • inwardNormalAB T :=
  eq_neg_cotHalfB_smul_add_smul_of_inner_eq T
    (inner_inwardNormalAB_incenter_one T) (inner_inwardNormalBC_incenter T)

/-- Side length `AB` equals the inradius multiplied by `cot(A / 2) + cot(B / 2)`. -/
theorem inradius_mul_cotHalf_AB : T.inradius * (cotHalfA T + cotHalfB T) = sideAB T := by
  have hdiff : (T.incenter - T.points 0) - (T.incenter - T.points 1) =
      sideAB T • unitDirAB T := by rw [sideAB_smul_unitDirAB]; abel
  rw [incenter_sub_zero_eq, incenter_sub_one_eq_AB] at hdiff
  have hip := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => ⟪unitDirAB T, x⟫_ℝ) hdiff
  simp only [inner_sub_right, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq,
    norm_unitDirAB, one_pow, mul_one, inner_unitDirAB_inwardNormalAB, mul_zero, add_zero] at hip
  linarith

/-- Side length `BC` equals the inradius multiplied by `cot(B / 2) + cot(C / 2)`. -/
theorem inradius_mul_cotHalf_BC : T.inradius * (cotHalfB T + cotHalfC T) = sideBC T := by
  simpa using inradius_mul_cotHalf_AB (cycTriangle T)

/-- Side length `CA` equals the inradius multiplied by `cot(C / 2) + cot(A / 2)`. -/
theorem inradius_mul_cotHalf_CA : T.inradius * (cotHalfC T + cotHalfA T) = sideCA T := by
  simpa using inradius_mul_cotHalf_BC (cycTriangle T)

end Papers.arxiv_2608_25169
