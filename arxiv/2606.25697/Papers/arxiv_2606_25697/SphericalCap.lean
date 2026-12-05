module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ema Češek, Aleš Vavpetič, "A Quadratic
   $G^1$ Spline Approximation of the Sphere over Uniform Polyhedra", arXiv:2606.25697,
   https://arxiv.org/abs/2606.25697. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2606_25697.Preliminaries

/-!
# Spherical Cap Spline Approximation and Global Sphere Impossibility

Construction of a rotationally symmetric quadratic triangular Bézier spline approximating a
spherical cap over a regular curved $n$-gon (`n \ge 3`), verification of $G^1$ and $G^2$ continuity
across the $n$ radial seams via `characterisation_mirror_G1_G2`, and proof that spherical cap
approximations over the faces of a uniform polyhedron cannot be combined into a global $G^1$
approximation of the unit sphere.

## Main declarations

- `Papers.arxiv_2606_25697.rotZ`: rotation around the `z`-axis in `\mathbb{R}^3`, with group,
  linearity, inner-product, cross-product, unit-sphere, and Bézier patch equivariance lemmas.
- `Papers.arxiv_2606_25697.sphericalCapControl`,
  `Papers.arxiv_2606_25697.sphericalCapSectorControl`: control net of the fundamental spherical
  cap patch and its rotated sectors by `2\pi m / n`.
- `Papers.arxiv_2606_25697.sphericalCap_vertices_on_sphere`,
  `Papers.arxiv_2606_25697.sphericalCap_cross_u0_u1`,
  `Papers.arxiv_2606_25697.sphericalCap_tangent_z_eq`,
  `Papers.arxiv_2606_25697.sphericalCap_v00_v10_decomp`,
  `Papers.arxiv_2606_25697.sphericalCap_G1_params`: geometric derivation of the spherical cap
  control parameters.
- `Papers.arxiv_2606_25697.sphericalCap_erratum_cot_slip_at_three`: counterexample at `n = 3`
  showing the printed `\cot(\pi/n)` slip in Eq. `(1)` differs from `\cos^{-1}(\pi/n)`.
- `Papers.arxiv_2606_25697.sphericalCap_G1_G2_seams`: $G^1$ and $G^2$ continuity along all
  radial seams between adjacent sectors `m` and `m + 1`.
- `Papers.arxiv_2606_25697.sphericalCap_coplanar_boundary_height`,
  `Papers.arxiv_2606_25697.sphericalCap_no_global_G1_sphere`: impossibility of aligning boundary
  tangent planes with the great-circle planes of a uniform polyhedron to obtain a global $G^1$
  sphere approximation.

## Source correspondence

- `Archimedean.tex` (`arXiv:2606.25697`), Section 3, lines 213–270, including Eq. `(1)`.

## Formalization Notes

- In Eq. `(1)` (`\label{eq:CapParameters}`, line 235), the expression for `z` prints `\cot(\pi/n)`
  where `\cos^{-1}(\pi/n)` was substituted from `x` into `r - x \cos(\pi/n)`. See
  `Papers.arxiv_2606_25697.sphericalCap_erratum_cot_slip_at_three` and
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2606_25697

open scoped RealInnerProductSpace

/-- Rotation around the `z`-axis in `\mathbb{R}^3` by angle `\theta`. -/
@[expose] noncomputable def rotZ (θ : ℝ) (v : Vec3) : Vec3 :=
  vec3 (v 0 * Real.cos θ - v 1 * Real.sin θ) (v 0 * Real.sin θ + v 1 * Real.cos θ) (v 2)

@[simp]
lemma rotZ_apply_zero (θ : ℝ) (v : Vec3) :
    rotZ θ v 0 = v 0 * Real.cos θ - v 1 * Real.sin θ := rfl

@[simp]
lemma rotZ_apply_one (θ : ℝ) (v : Vec3) :
    rotZ θ v 1 = v 0 * Real.sin θ + v 1 * Real.cos θ := rfl

@[simp]
lemma rotZ_apply_two (θ : ℝ) (v : Vec3) :
    rotZ θ v 2 = v 2 := rfl

@[simp]
lemma rotZ_vec3 (θ x y z : ℝ) :
    rotZ θ (vec3 x y z) =
      vec3 (x * Real.cos θ - y * Real.sin θ) (x * Real.sin θ + y * Real.cos θ) z := rfl

@[simp]
lemma rotZ_zero (v : Vec3) : rotZ 0 v = v := by
  refine vec3_ext ?_ ?_ ?_ <;> simp

lemma rotZ_add (θ₁ θ₂ : ℝ) (v : Vec3) :
    rotZ (θ₁ + θ₂) v = rotZ θ₁ (rotZ θ₂ v) := by
  refine vec3_ext ?_ ?_ ?_
  · simp only [rotZ_apply_zero, rotZ_apply_one, Real.cos_add, Real.sin_add]
    ring
  · simp only [rotZ_apply_zero, rotZ_apply_one, Real.cos_add, Real.sin_add]
    ring
  · rfl

lemma rotZ_add_vec (θ : ℝ) (u v : Vec3) :
    rotZ θ (u + v) = rotZ θ u + rotZ θ v := by
  refine vec3_ext ?_ ?_ ?_
  · simp; ring
  · simp; ring
  · simp

lemma rotZ_sub_vec (θ : ℝ) (u v : Vec3) :
    rotZ θ (u - v) = rotZ θ u - rotZ θ v := by
  refine vec3_ext ?_ ?_ ?_
  · simp; ring
  · simp; ring
  · simp

lemma rotZ_smul (θ c : ℝ) (v : Vec3) :
    rotZ θ (c • v) = c • rotZ θ v := by
  refine vec3_ext ?_ ?_ ?_
  · simp; ring
  · simp; ring
  · simp

/-- Rotation around the `z`-axis by `\theta` as an `\mathbb{R}`-linear map on `Vec3`. -/
@[expose] noncomputable def rotZ_linear (θ : ℝ) : Vec3 →ₗ[ℝ] Vec3 where
  toFun := rotZ θ
  map_add' := rotZ_add_vec θ
  map_smul' c v := rotZ_smul θ c v

@[simp]
lemma rotZ_linear_apply (θ : ℝ) (v : Vec3) : rotZ_linear θ v = rotZ θ v := rfl

lemma rotZ_cross3 (θ : ℝ) (u v : Vec3) :
    rotZ θ (cross3 u v) = cross3 (rotZ θ u) (rotZ θ v) := by
  refine vec3_ext ?_ ?_ ?_
  · simp only [rotZ_apply_zero, rotZ_apply_one, rotZ_apply_two, cross3_apply_zero, cross3_apply_one]
    ring
  · simp only [rotZ_apply_zero, rotZ_apply_one, rotZ_apply_two, cross3_apply_zero, cross3_apply_one]
    ring
  · simp only [rotZ_apply_zero, rotZ_apply_one, rotZ_apply_two, cross3_apply_two]
    have hid :
        (u 0 * Real.cos θ - u 1 * Real.sin θ) * (v 0 * Real.sin θ + v 1 * Real.cos θ) -
        (u 0 * Real.sin θ + u 1 * Real.cos θ) * (v 0 * Real.cos θ - v 1 * Real.sin θ) =
        (u 0 * v 1 - u 1 * v 0) * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
    rw [hid, Real.sin_sq_add_cos_sq, mul_one]

lemma rotZ_inner (θ : ℝ) (u v : Vec3) :
    ⟪rotZ θ u, rotZ θ v⟫ = ⟪u, v⟫ := by
  simp only [inner_eq_coord, rotZ_apply_zero, rotZ_apply_one, rotZ_apply_two]
  have hid :
      (u 0 * Real.cos θ - u 1 * Real.sin θ) * (v 0 * Real.cos θ - v 1 * Real.sin θ) +
      (u 0 * Real.sin θ + u 1 * Real.cos θ) * (v 0 * Real.sin θ + v 1 * Real.cos θ) +
      u 2 * v 2 =
      (u 0 * v 0 + u 1 * v 1) * (Real.sin θ ^ 2 + Real.cos θ ^ 2) + u 2 * v 2 := by ring
  rw [hid, Real.sin_sq_add_cos_sq, mul_one]

@[simp]
lemma rotZ_mem_unitSphere3 (θ : ℝ) (v : Vec3) :
    rotZ θ v ∈ unitSphere3 ↔ v ∈ unitSphere3 := by
  rw [mem_unitSphere3_iff, mem_unitSphere3_iff]
  simp only [rotZ_apply_zero, rotZ_apply_one, rotZ_apply_two]
  have hid :
      (v 0 * Real.cos θ - v 1 * Real.sin θ) ^ 2 +
      (v 0 * Real.sin θ + v 1 * Real.cos θ) ^ 2 + v 2 ^ 2 =
      (v 0 ^ 2 + v 1 ^ 2) * (Real.sin θ ^ 2 + Real.cos θ ^ 2) + v 2 ^ 2 := by ring
  rw [hid, Real.sin_sq_add_cos_sq, mul_one]

lemma rotZ_quadPatch (θ : ℝ) (P : ℕ × ℕ × ℕ → Vec3) (ξ η : ℝ) :
    quadPatch (fun idx ↦ rotZ θ (P idx)) ξ η = rotZ θ (quadPatch P ξ η) := by
  simp only [quadPatch_apply, rotZ_add_vec, rotZ_smul]

private lemma rotZ_orthProjPlane (θ : ℝ) (u₀ u₁ v : Vec3) :
    orthProjPlane (rotZ θ u₀) (rotZ θ u₁) (rotZ θ v) = rotZ θ (orthProjPlane u₀ u₁ v) := by
  simp only [orthProjPlane_def, ← rotZ_cross3, rotZ_inner, rotZ_sub_vec, rotZ_smul]
  have hnorm : ‖rotZ θ (cross3 u₀ u₁)‖ ^ 2 = ‖cross3 u₀ u₁‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, rotZ_inner]
  rw [hnorm]

private lemma rotZ_reflectPlane (θ : ℝ) (P₀ u₀ u₁ X : Vec3) :
    reflectPlane (rotZ θ P₀) (rotZ θ u₀) (rotZ θ u₁) (rotZ θ X) =
      rotZ θ (reflectPlane P₀ u₀ u₁ X) := by
  have htwo (v : Vec3) : 2 • rotZ θ v = rotZ θ (2 • v) := by
    rw [two_smul, two_smul, rotZ_add_vec]
  simp only [reflectPlane_def, ← rotZ_sub_vec, rotZ_orthProjPlane, rotZ_add_vec, htwo]

/-- Control points `b_{2,0,0}, b_{0,2,0}, b_{0,0,2}, b_{0,1,1}, b_{1,1,0}, b_{1,0,1}` of the
fundamental quadratic triangular Bézier patch in the spherical cap spline over a regular
`n`-gon (Section 3, lines 219–225). -/
@[expose] noncomputable def sphericalCapControl
    (n : ℕ) (r s h x z : ℝ) (idx : ℕ × ℕ × ℕ) : Vec3 :=
  match idx with
  | (2, 0, 0) => vec3 0 0 (Real.sqrt (1 - r ^ 2) + h)
  | (0, 2, 0) =>
      vec3 (r * Real.cos (-Real.pi / n)) (r * Real.sin (-Real.pi / n)) (Real.sqrt (1 - r ^ 2))
  | (0, 0, 2) =>
      vec3 (r * Real.cos (Real.pi / n)) (r * Real.sin (Real.pi / n)) (Real.sqrt (1 - r ^ 2))
  | (0, 1, 1) => vec3 x 0 (Real.sqrt (1 - r ^ 2) + z)
  | (1, 1, 0) =>
      vec3 (s * Real.cos (-Real.pi / n)) (s * Real.sin (-Real.pi / n)) (Real.sqrt (1 - r ^ 2) + h)
  | (1, 0, 1) =>
      vec3 (s * Real.cos (Real.pi / n)) (s * Real.sin (Real.pi / n)) (Real.sqrt (1 - r ^ 2) + h)
  | _ => 0

@[simp]
lemma sphericalCapControl_200 (n : ℕ) (r s h x z : ℝ) :
    sphericalCapControl n r s h x z (2, 0, 0) = vec3 0 0 (Real.sqrt (1 - r ^ 2) + h) := rfl

@[simp]
lemma sphericalCapControl_020 (n : ℕ) (r s h x z : ℝ) :
    sphericalCapControl n r s h x z (0, 2, 0) =
      vec3 (r * Real.cos (-Real.pi / n)) (r * Real.sin (-Real.pi / n)) (Real.sqrt (1 - r ^ 2)) :=
  rfl

@[simp]
lemma sphericalCapControl_002 (n : ℕ) (r s h x z : ℝ) :
    sphericalCapControl n r s h x z (0, 0, 2) =
      vec3 (r * Real.cos (Real.pi / n)) (r * Real.sin (Real.pi / n)) (Real.sqrt (1 - r ^ 2)) :=
  rfl

@[simp]
lemma sphericalCapControl_011 (n : ℕ) (r s h x z : ℝ) :
    sphericalCapControl n r s h x z (0, 1, 1) = vec3 x 0 (Real.sqrt (1 - r ^ 2) + z) := rfl

@[simp]
lemma sphericalCapControl_110 (n : ℕ) (r s h x z : ℝ) :
    sphericalCapControl n r s h x z (1, 1, 0) =
      vec3 (s * Real.cos (-Real.pi / n)) (s * Real.sin (-Real.pi / n))
        (Real.sqrt (1 - r ^ 2) + h) :=
  rfl

@[simp]
lemma sphericalCapControl_101 (n : ℕ) (r s h x z : ℝ) :
    sphericalCapControl n r s h x z (1, 0, 1) =
      vec3 (s * Real.cos (Real.pi / n)) (s * Real.sin (Real.pi / n)) (Real.sqrt (1 - r ^ 2) + h) :=
  rfl

/-- Control net of the `m`-th sector patch of the spherical cap spline, obtained by rotating the
fundamental patch `sphericalCapControl n r s h x z` around the `z`-axis by `2\pi m / n`. -/
@[expose] noncomputable def sphericalCapSectorControl
    (n : ℕ) (r s h x z : ℝ) (m : ℕ) (idx : ℕ × ℕ × ℕ) : Vec3 :=
  rotZ (2 * Real.pi * (m : ℝ) / (n : ℝ)) (sphericalCapControl n r s h x z idx)

@[simp]
lemma sphericalCapSectorControl_zero (n : ℕ) (r s h x z : ℝ) :
    sphericalCapSectorControl n r s h x z 0 = sphericalCapControl n r s h x z := by
  ext idx
  simp [sphericalCapSectorControl]

lemma sphericalCapSectorControl_succ (n : ℕ) (r s h x z : ℝ) (m : ℕ) (idx : ℕ × ℕ × ℕ) :
    sphericalCapSectorControl n r s h x z (m + 1) idx =
      rotZ (2 * Real.pi / (n : ℝ)) (sphericalCapSectorControl n r s h x z m idx) := by
  simp only [sphericalCapSectorControl, Nat.cast_add, Nat.cast_one]
  have hang :
      2 * Real.pi * ((m : ℝ) + 1) / (n : ℝ) =
        2 * Real.pi / (n : ℝ) + 2 * Real.pi * (m : ℝ) / (n : ℝ) := by ring
  rw [hang, rotZ_add]

/-- The outer boundary vertices `b_{0,0,2}` and `b_{0,2,0}` lie on the unit sphere whenever
`r^2 \le 1`, and the central apex `b_{2,0,0}` lies on the unit sphere when
`h = 1 - \sqrt{1 - r^2}`. -/
theorem sphericalCap_vertices_on_sphere (n : ℕ) (r s h x z : ℝ) (hr : r ^ 2 ≤ 1) :
    sphericalCapControl n r s h x z (0, 0, 2) ∈ unitSphere3 ∧
    sphericalCapControl n r s h x z (0, 2, 0) ∈ unitSphere3 ∧
    (h = 1 - Real.sqrt (1 - r ^ 2) → sphericalCapControl n r s h x z (2, 0, 0) ∈ unitSphere3) := by
  have h1r : 0 ≤ 1 - r ^ 2 := sub_nonneg.mpr hr
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_unitSphere3_iff]
    simp only [sphericalCapControl_002, vec3_apply_zero, vec3_apply_one, vec3_apply_two]
    have hsq :
        (r * Real.cos (Real.pi / n)) ^ 2 + (r * Real.sin (Real.pi / n)) ^ 2 =
          r ^ 2 * (Real.sin (Real.pi / n) ^ 2 + Real.cos (Real.pi / n) ^ 2) := by ring
    rw [hsq, Real.sin_sq_add_cos_sq, mul_one, Real.sq_sqrt h1r]
    ring
  · rw [mem_unitSphere3_iff]
    simp only [sphericalCapControl_020, vec3_apply_zero, vec3_apply_one, vec3_apply_two]
    have hsq :
        (r * Real.cos (-Real.pi / n)) ^ 2 + (r * Real.sin (-Real.pi / n)) ^ 2 =
          r ^ 2 * (Real.sin (-Real.pi / n) ^ 2 + Real.cos (-Real.pi / n) ^ 2) := by ring
    rw [hsq, Real.sin_sq_add_cos_sq, mul_one, Real.sq_sqrt h1r]
    ring
  · intro hh
    rw [mem_unitSphere3_iff]
    simp only [sphericalCapControl_200, vec3_apply_zero, vec3_apply_one, vec3_apply_two, hh]
    ring

/-- Cross product `u_0 \times u_1` of the boundary edge legs `u_0 = b_{1,0,1} - b_{0,0,2}` and
`u_1 = b_{2,0,0} - b_{1,0,1}` (Section 3, line 226). -/
theorem sphericalCap_cross_u0_u1 (n : ℕ) (r s h x z : ℝ) :
    cross3
        (sphericalCapControl n r s h x z (1, 0, 1) - sphericalCapControl n r s h x z (0, 0, 2))
        (sphericalCapControl n r s h x z (2, 0, 0) - sphericalCapControl n r s h x z (1, 0, 1)) =
      vec3 (h * s * Real.sin (Real.pi / n)) (-h * s * Real.cos (Real.pi / n)) 0 := by
  simp only [sphericalCapControl_101, sphericalCapControl_002, sphericalCapControl_200,
    vec3_sub, cross3_vec3]
  refine vec3_ext ?_ ?_ ?_ <;> · simp; ring

/-- The control point `b_{0,1,1}` lies on the tangent planes at both `b_{0,0,2}` and `b_{0,2,0}`
(orthogonal to `u_0 \times (u_0 \times u_1)` and its symmetric counterpart) if and only if
`z = \frac{h}{r - s}(r - x \cos(\pi/n))` (Section 3, lines 226–227). -/
theorem sphericalCap_tangent_z_eq (n : ℕ) (r s h x z : ℝ)
    (hh : h ≠ 0) (hs : s ≠ 0) (hrs : r - s ≠ 0) :
    (⟪sphericalCapControl n r s h x z (0, 1, 1) - sphericalCapControl n r s h x z (0, 0, 2),
        cross3
          (sphericalCapControl n r s h x z (1, 0, 1) - sphericalCapControl n r s h x z (0, 0, 2))
          (cross3
            (sphericalCapControl n r s h x z (1, 0, 1) -
              sphericalCapControl n r s h x z (0, 0, 2))
            (sphericalCapControl n r s h x z (2, 0, 0) -
              sphericalCapControl n r s h x z (1, 0, 1)))⟫ = 0 ∧
      ⟪sphericalCapControl n r s h x z (0, 1, 1) - sphericalCapControl n r s h x z (0, 2, 0),
        cross3
          (sphericalCapControl n r s h x z (1, 1, 0) - sphericalCapControl n r s h x z (0, 2, 0))
          (cross3
            (sphericalCapControl n r s h x z (1, 1, 0) -
              sphericalCapControl n r s h x z (0, 2, 0))
            (sphericalCapControl n r s h x z (2, 0, 0) -
              sphericalCapControl n r s h x z (1, 1, 0)))⟫ = 0) ↔
      z = (h / (r - s)) * (r - x * Real.cos (Real.pi / n)) := by
  have hdot1 :
      ⟪sphericalCapControl n r s h x z (0, 1, 1) - sphericalCapControl n r s h x z (0, 0, 2),
        cross3
          (sphericalCapControl n r s h x z (1, 0, 1) - sphericalCapControl n r s h x z (0, 0, 2))
          (cross3
            (sphericalCapControl n r s h x z (1, 0, 1) -
              sphericalCapControl n r s h x z (0, 0, 2))
            (sphericalCapControl n r s h x z (2, 0, 0) -
              sphericalCapControl n r s h x z (1, 0, 1)))⟫ =
        h * s * (z * (r - s) - h * (r - x * Real.cos (Real.pi / n))) := by
    rw [sphericalCap_cross_u0_u1]
    simp only [sphericalCapControl_011, sphericalCapControl_002, sphericalCapControl_101,
      vec3_sub, cross3_vec3, inner_vec3]
    have hid :
        (x - r * Real.cos (Real.pi / n)) *
            ((s * Real.sin (Real.pi / n) - r * Real.sin (Real.pi / n)) * 0 -
              (Real.sqrt (1 - r ^ 2) + h - Real.sqrt (1 - r ^ 2)) *
                (-h * s * Real.cos (Real.pi / n))) +
          (0 - r * Real.sin (Real.pi / n)) *
            ((Real.sqrt (1 - r ^ 2) + h - Real.sqrt (1 - r ^ 2)) *
                (h * s * Real.sin (Real.pi / n)) -
              (s * Real.cos (Real.pi / n) - r * Real.cos (Real.pi / n)) * 0) +
          (Real.sqrt (1 - r ^ 2) + z - Real.sqrt (1 - r ^ 2)) *
            ((s * Real.cos (Real.pi / n) - r * Real.cos (Real.pi / n)) *
                (-h * s * Real.cos (Real.pi / n)) -
              (s * Real.sin (Real.pi / n) - r * Real.sin (Real.pi / n)) *
                (h * s * Real.sin (Real.pi / n))) =
          h * s * (z * (r - s) * (Real.sin (Real.pi / n) ^ 2 + Real.cos (Real.pi / n) ^ 2) -
            h * (r * (Real.sin (Real.pi / n) ^ 2 + Real.cos (Real.pi / n) ^ 2) -
              x * Real.cos (Real.pi / n))) := by ring
    rw [hid, Real.sin_sq_add_cos_sq]
    ring
  have hdot2 :
      ⟪sphericalCapControl n r s h x z (0, 1, 1) - sphericalCapControl n r s h x z (0, 2, 0),
        cross3
          (sphericalCapControl n r s h x z (1, 1, 0) - sphericalCapControl n r s h x z (0, 2, 0))
          (cross3
            (sphericalCapControl n r s h x z (1, 1, 0) -
              sphericalCapControl n r s h x z (0, 2, 0))
            (sphericalCapControl n r s h x z (2, 0, 0) -
              sphericalCapControl n r s h x z (1, 1, 0)))⟫ =
        h * s * (z * (r - s) - h * (r - x * Real.cos (Real.pi / n))) := by
    simp only [sphericalCapControl_011, sphericalCapControl_020, sphericalCapControl_110,
      sphericalCapControl_200, vec3_sub, cross3_vec3, inner_vec3, neg_div, Real.cos_neg,
      Real.sin_neg]
    have hid :
        (x - r * Real.cos (Real.pi / n)) *
            ((s * -Real.sin (Real.pi / n) - r * -Real.sin (Real.pi / n)) *
                ((s * Real.cos (Real.pi / n) - r * Real.cos (Real.pi / n)) *
                    (0 - s * -Real.sin (Real.pi / n)) -
                  (s * -Real.sin (Real.pi / n) - r * -Real.sin (Real.pi / n)) *
                    (0 - s * Real.cos (Real.pi / n))) -
              (Real.sqrt (1 - r ^ 2) + h - Real.sqrt (1 - r ^ 2)) *
                ((Real.sqrt (1 - r ^ 2) + h - Real.sqrt (1 - r ^ 2)) *
                    (0 - s * Real.cos (Real.pi / n)) -
                  (s * Real.cos (Real.pi / n) - r * Real.cos (Real.pi / n)) *
                    (Real.sqrt (1 - r ^ 2) + h - (Real.sqrt (1 - r ^ 2) + h)))) +
          (0 - r * -Real.sin (Real.pi / n)) *
            ((Real.sqrt (1 - r ^ 2) + h - Real.sqrt (1 - r ^ 2)) *
                ((s * -Real.sin (Real.pi / n) - r * -Real.sin (Real.pi / n)) *
                    (Real.sqrt (1 - r ^ 2) + h - (Real.sqrt (1 - r ^ 2) + h)) -
                  (Real.sqrt (1 - r ^ 2) + h - Real.sqrt (1 - r ^ 2)) *
                    (0 - s * -Real.sin (Real.pi / n))) -
              (s * Real.cos (Real.pi / n) - r * Real.cos (Real.pi / n)) *
                ((s * Real.cos (Real.pi / n) - r * Real.cos (Real.pi / n)) *
                    (0 - s * -Real.sin (Real.pi / n)) -
                  (s * -Real.sin (Real.pi / n) - r * -Real.sin (Real.pi / n)) *
                    (0 - s * Real.cos (Real.pi / n)))) +
          (Real.sqrt (1 - r ^ 2) + z - Real.sqrt (1 - r ^ 2)) *
            ((s * Real.cos (Real.pi / n) - r * Real.cos (Real.pi / n)) *
                ((Real.sqrt (1 - r ^ 2) + h - Real.sqrt (1 - r ^ 2)) *
                    (0 - s * Real.cos (Real.pi / n)) -
                  (s * Real.cos (Real.pi / n) - r * Real.cos (Real.pi / n)) *
                    (Real.sqrt (1 - r ^ 2) + h - (Real.sqrt (1 - r ^ 2) + h))) -
              (s * -Real.sin (Real.pi / n) - r * -Real.sin (Real.pi / n)) *
                ((s * -Real.sin (Real.pi / n) - r * -Real.sin (Real.pi / n)) *
                    (Real.sqrt (1 - r ^ 2) + h - (Real.sqrt (1 - r ^ 2) + h)) -
                  (Real.sqrt (1 - r ^ 2) + h - Real.sqrt (1 - r ^ 2)) *
                    (0 - s * -Real.sin (Real.pi / n)))) =
          h * s * (z * (r - s) * (Real.sin (Real.pi / n) ^ 2 + Real.cos (Real.pi / n) ^ 2) -
            h * (r * (Real.sin (Real.pi / n) ^ 2 + Real.cos (Real.pi / n) ^ 2) -
              x * Real.cos (Real.pi / n))) := by ring
    rw [hid, Real.sin_sq_add_cos_sq]
    ring
  rw [hdot1, hdot2, and_self]
  constructor
  · intro heq
    rcases mul_eq_zero.mp heq with hhs | hlin
    · exact absurd hhs (mul_ne_zero hh hs)
    · have hzr : z * (r - s) = h * (r - x * Real.cos (Real.pi / n)) := sub_eq_zero.mp hlin
      calc
        z = z * (r - s) / (r - s) := (mul_div_cancel_right₀ z hrs).symm
        _ = h * (r - x * Real.cos (Real.pi / n)) / (r - s) := by rw [hzr]
        _ = (h / (r - s)) * (r - x * Real.cos (Real.pi / n)) := (div_mul_eq_mul_div _ _ _).symm
  · intro hz
    have hzr : z * (r - s) = h * (r - x * Real.cos (Real.pi / n)) := by
      rw [hz, div_mul_eq_mul_div, div_mul_cancel₀ _ hrs]
    rw [hzr, sub_self, mul_zero]

/-- Decomposition of `v_{00} = b_{0,1,1} - b_{0,0,2}` and `v_{10} = b_{1,1,0} - b_{1,0,1}` in the
basis `\{u_0, u_1, u_0 \times u_1\}` when `z = \frac{h}{r - s}(r - x \cos(\pi/n))` (Section 3,
lines 228–229). -/
theorem sphericalCap_v00_v10_decomp (n : ℕ) (r s h x z : ℝ)
    (hh : h ≠ 0) (hs : s ≠ 0) (hrs : r - s ≠ 0)
    (hz : z = (h / (r - s)) * (r - x * Real.cos (Real.pi / n))) :
    sphericalCapControl n r s h x z (0, 1, 1) - sphericalCapControl n r s h x z (0, 0, 2) =
      ((r - x * Real.cos (Real.pi / n)) / (r - s)) •
        (sphericalCapControl n r s h x z (1, 0, 1) - sphericalCapControl n r s h x z (0, 0, 2)) +
      (x * Real.sin (Real.pi / n) / (h * s)) •
        cross3
          (sphericalCapControl n r s h x z (1, 0, 1) - sphericalCapControl n r s h x z (0, 0, 2))
          (sphericalCapControl n r s h x z (2, 0, 0) - sphericalCapControl n r s h x z (1, 0, 1)) ∧
    sphericalCapControl n r s h x z (1, 1, 0) - sphericalCapControl n r s h x z (1, 0, 1) =
      (2 * Real.sin (Real.pi / n) ^ 2) •
        (sphericalCapControl n r s h x z (2, 0, 0) - sphericalCapControl n r s h x z (1, 0, 1)) +
      (Real.sin (2 * Real.pi / n) / h) •
        cross3
          (sphericalCapControl n r s h x z (1, 0, 1) - sphericalCapControl n r s h x z (0, 0, 2))
          (sphericalCapControl n r s h x z (2, 0, 0) -
            sphericalCapControl n r s h x z (1, 0, 1)) := by
  have hhs : h * s ≠ 0 := mul_ne_zero hh hs
  rw [sphericalCap_cross_u0_u1]
  refine ⟨?_, ?_⟩
  · simp only [sphericalCapControl_011, sphericalCapControl_002, sphericalCapControl_101,
      vec3_sub, smul_vec3, vec3_add, hz]
    refine vec3_ext ?_ ?_ ?_
    · simp only [vec3_apply_zero]
      have h1 :
          (r - x * Real.cos (Real.pi / n)) / (r - s) *
              (s * Real.cos (Real.pi / n) - r * Real.cos (Real.pi / n)) =
            -(r - x * Real.cos (Real.pi / n)) * Real.cos (Real.pi / n) := by
        have hsr :
            s * Real.cos (Real.pi / n) - r * Real.cos (Real.pi / n) =
              -(r - s) * Real.cos (Real.pi / n) := by ring
        rw [hsr, div_mul_eq_mul_div]
        have hnum :
            (r - x * Real.cos (Real.pi / n)) * (-(r - s) * Real.cos (Real.pi / n)) =
              (-(r - x * Real.cos (Real.pi / n)) * Real.cos (Real.pi / n)) * (r - s) := by ring
        rw [hnum, mul_div_cancel_right₀ _ hrs]
      have h2 :
          x * Real.sin (Real.pi / n) / (h * s) * (h * s * Real.sin (Real.pi / n)) =
            x * Real.sin (Real.pi / n) ^ 2 := by
        rw [div_mul_eq_mul_div]
        have hnum :
            x * Real.sin (Real.pi / n) * (h * s * Real.sin (Real.pi / n)) =
              (x * Real.sin (Real.pi / n) ^ 2) * (h * s) := by ring
        rw [hnum, mul_div_cancel_right₀ _ hhs]
      rw [h1, h2]
      have hid :
          -(r - x * Real.cos (Real.pi / n)) * Real.cos (Real.pi / n) +
              x * Real.sin (Real.pi / n) ^ 2 =
            x * (Real.sin (Real.pi / n) ^ 2 + Real.cos (Real.pi / n) ^ 2) -
              r * Real.cos (Real.pi / n) := by ring
      rw [hid, Real.sin_sq_add_cos_sq, mul_one]
    · simp only [vec3_apply_one]
      have h1 :
          (r - x * Real.cos (Real.pi / n)) / (r - s) *
              (s * Real.sin (Real.pi / n) - r * Real.sin (Real.pi / n)) =
            -(r - x * Real.cos (Real.pi / n)) * Real.sin (Real.pi / n) := by
        have hsr :
            s * Real.sin (Real.pi / n) - r * Real.sin (Real.pi / n) =
              -(r - s) * Real.sin (Real.pi / n) := by ring
        rw [hsr, div_mul_eq_mul_div]
        have hnum :
            (r - x * Real.cos (Real.pi / n)) * (-(r - s) * Real.sin (Real.pi / n)) =
              (-(r - x * Real.cos (Real.pi / n)) * Real.sin (Real.pi / n)) * (r - s) := by ring
        rw [hnum, mul_div_cancel_right₀ _ hrs]
      have h2 :
          x * Real.sin (Real.pi / n) / (h * s) * (-h * s * Real.cos (Real.pi / n)) =
            -x * Real.sin (Real.pi / n) * Real.cos (Real.pi / n) := by
        rw [div_mul_eq_mul_div]
        have hnum :
            x * Real.sin (Real.pi / n) * (-h * s * Real.cos (Real.pi / n)) =
              (-x * Real.sin (Real.pi / n) * Real.cos (Real.pi / n)) * (h * s) := by ring
        rw [hnum, mul_div_cancel_right₀ _ hhs]
      rw [h1, h2]
      ring
    · simp only [vec3_apply_two]
      ring
  · simp only [sphericalCapControl_110, sphericalCapControl_101, sphericalCapControl_200,
      vec3_sub, smul_vec3, vec3_add, neg_div, Real.cos_neg, Real.sin_neg]
    have h2pi : 2 * Real.pi / (n : ℝ) = 2 * (Real.pi / (n : ℝ)) := by ring
    rw [h2pi, Real.sin_two_mul]
    refine vec3_ext ?_ ?_ ?_
    · simp only [vec3_apply_zero]
      have h2 :
          2 * Real.sin (Real.pi / n) * Real.cos (Real.pi / n) / h *
              (h * s * Real.sin (Real.pi / n)) =
            2 * s * Real.sin (Real.pi / n) ^ 2 * Real.cos (Real.pi / n) := by
        rw [div_mul_eq_mul_div]
        have hnum :
            2 * Real.sin (Real.pi / n) * Real.cos (Real.pi / n) *
                (h * s * Real.sin (Real.pi / n)) =
              (2 * s * Real.sin (Real.pi / n) ^ 2 * Real.cos (Real.pi / n)) * h := by ring
        rw [hnum, mul_div_cancel_right₀ _ hh]
      rw [h2]
      ring
    · simp only [vec3_apply_one]
      have h2 :
          2 * Real.sin (Real.pi / n) * Real.cos (Real.pi / n) / h *
              (-h * s * Real.cos (Real.pi / n)) =
            -2 * s * Real.sin (Real.pi / n) * Real.cos (Real.pi / n) ^ 2 := by
        rw [div_mul_eq_mul_div]
        have hnum :
            2 * Real.sin (Real.pi / n) * Real.cos (Real.pi / n) *
                (-h * s * Real.cos (Real.pi / n)) =
              (-2 * s * Real.sin (Real.pi / n) * Real.cos (Real.pi / n) ^ 2) * h := by ring
        rw [hnum, mul_div_cancel_right₀ _ hh]
      rw [h2]
      have hid :
          2 * Real.sin (Real.pi / n) ^ 2 * (0 - s * Real.sin (Real.pi / n)) +
              -2 * s * Real.sin (Real.pi / n) * Real.cos (Real.pi / n) ^ 2 =
            -2 * s * Real.sin (Real.pi / n) *
              (Real.sin (Real.pi / n) ^ 2 + Real.cos (Real.pi / n) ^ 2) := by ring
      rw [hid, Real.sin_sq_add_cos_sq]
      ring
    · simp only [vec3_apply_two]
      ring

/-- Eq. `(1)` (`\label{eq:CapParameters}`, lines 234–235): under `\cos(\pi/n) \ne 0` and
`r - s \ne 0`, the $G^1$ parameter relation
`(r - x \cos(\pi/n)) / (r - s) = 2 \sin^2(\pi/n)` together with
`z = \frac{h}{r - s}(r - x \cos(\pi/n))` holds if and only if
`x = \cos^{-1}(\pi/n)(s + (r - s)\cos(2\pi/n))` and `z = 2 h \sin^2(\pi/n)`. -/
theorem sphericalCap_G1_params (n : ℕ) (r s h x z : ℝ)
    (hcos : Real.cos (Real.pi / n) ≠ 0) (hrs : r - s ≠ 0) :
    ((r - x * Real.cos (Real.pi / n)) / (r - s) = 2 * Real.sin (Real.pi / n) ^ 2 ∧
      z = (h / (r - s)) * (r - x * Real.cos (Real.pi / n))) ↔
      (x = (Real.cos (Real.pi / n))⁻¹ * (s + (r - s) * Real.cos (2 * Real.pi / n)) ∧
        z = 2 * h * Real.sin (Real.pi / n) ^ 2) := by
  have h2pi : 2 * Real.pi / (n : ℝ) = 2 * (Real.pi / (n : ℝ)) := by ring
  have hcos2 : Real.cos (2 * Real.pi / (n : ℝ)) = 1 - 2 * Real.sin (Real.pi / (n : ℝ)) ^ 2 := by
    rw [h2pi, Real.cos_two_mul]
    have h1 := Real.sin_sq_add_cos_sq (Real.pi / (n : ℝ))
    linarith
  constructor
  · rintro ⟨hx_rel, hz_rel⟩
    have hnum : r - x * Real.cos (Real.pi / n) = 2 * (r - s) * Real.sin (Real.pi / n) ^ 2 := by
      have hmul := congrArg (fun t ↦ t * (r - s)) hx_rel
      rw [div_mul_cancel₀ _ hrs] at hmul
      linarith
    have hx_cos : x * Real.cos (Real.pi / n) = s + (r - s) * Real.cos (2 * Real.pi / n) := by
      rw [hcos2]
      linarith
    have hx : x = (Real.cos (Real.pi / n))⁻¹ * (s + (r - s) * Real.cos (2 * Real.pi / n)) := by
      calc
        x = ((Real.cos (Real.pi / n))⁻¹ * Real.cos (Real.pi / n)) * x := by
          rw [inv_mul_cancel₀ hcos, one_mul]
        _ = (Real.cos (Real.pi / n))⁻¹ * (x * Real.cos (Real.pi / n)) := by ring
        _ = (Real.cos (Real.pi / n))⁻¹ * (s + (r - s) * Real.cos (2 * Real.pi / n)) := by
          rw [hx_cos]
    have hz : z = 2 * h * Real.sin (Real.pi / n) ^ 2 := by
      rw [hz_rel, div_mul_eq_mul_div, hnum]
      have hnum2 :
          h * (2 * (r - s) * Real.sin (Real.pi / n) ^ 2) =
            (2 * h * Real.sin (Real.pi / n) ^ 2) * (r - s) := by ring
      rw [hnum2, mul_div_cancel_right₀ _ hrs]
    exact ⟨hx, hz⟩
  · rintro ⟨hx, hz⟩
    have hx_cos : x * Real.cos (Real.pi / n) = s + (r - s) * Real.cos (2 * Real.pi / n) := by
      rw [hx]
      calc
        (Real.cos (Real.pi / n))⁻¹ * (s + (r - s) * Real.cos (2 * Real.pi / n)) *
            Real.cos (Real.pi / n) =
          ((Real.cos (Real.pi / n))⁻¹ * Real.cos (Real.pi / n)) *
            (s + (r - s) * Real.cos (2 * Real.pi / n)) := by ring
        _ = s + (r - s) * Real.cos (2 * Real.pi / n) := by
          rw [inv_mul_cancel₀ hcos, one_mul]
    have hnum : r - x * Real.cos (Real.pi / n) = 2 * (r - s) * Real.sin (Real.pi / n) ^ 2 := by
      rw [hx_cos, hcos2]
      ring
    refine ⟨?_, ?_⟩
    · rw [hnum]
      have hnum2 :
          2 * (r - s) * Real.sin (Real.pi / n) ^ 2 =
            (2 * Real.sin (Real.pi / n) ^ 2) * (r - s) := by ring
      rw [hnum2, mul_div_cancel_right₀ _ hrs]
    · rw [hz, div_mul_eq_mul_div, hnum]
      have hnum2 :
          h * (2 * (r - s) * Real.sin (Real.pi / n) ^ 2) =
            (2 * h * Real.sin (Real.pi / n) ^ 2) * (r - s) := by ring
      rw [hnum2, mul_div_cancel_right₀ _ hrs]

/-- Erratum counterexample for Eq. `(1)` (`\label{eq:CapParameters}`, line 235): at `n = 3`,
`r = 1/2`, `s = 1/4`, `h = 1/2`, the true $G^1$ height `z = 2 h \sin^2(\pi/3) = 3/4` differs from
the printed `\cot(\pi/n)` slip
`\frac{h}{r - s}(r - \cot(\pi/3)(s + (r - s)\cos(2\pi/3))) = 1 - \frac{1}{4\sqrt{3}}`. -/
theorem sphericalCap_erratum_cot_slip_at_three :
    let n : ℕ := 3
    let r : ℝ := 1 / 2
    let s : ℝ := 1 / 4
    let h : ℝ := 1 / 2
    let zTrue : ℝ := 2 * h * Real.sin (Real.pi / (n : ℝ)) ^ 2
    let zPrinted : ℝ :=
      (h / (r - s)) *
        (r - (Real.tan (Real.pi / (n : ℝ)))⁻¹ * (s + (r - s) * Real.cos (2 * Real.pi / (n : ℝ))))
    zTrue ≠ zPrinted := by
  dsimp only
  have hcos3 : Real.cos (Real.pi / (3 : ℕ)) = 1 / 2 := by
    norm_num [Real.cos_pi_div_three]
  have hsin3 : Real.sin (Real.pi / (3 : ℕ)) = Real.sqrt 3 / 2 := by
    norm_num [Real.sin_pi_div_three]
  have htan3 : Real.tan (Real.pi / (3 : ℕ)) = Real.sqrt 3 := by
    rw [Real.tan_eq_sin_div_cos, hsin3, hcos3]
    ring
  have hcos23 : Real.cos (2 * Real.pi / (3 : ℕ)) = -(1 / 2) := by
    have hang : 2 * Real.pi / ((3 : ℕ) : ℝ) = 2 * (Real.pi / (3 : ℕ)) := by norm_num; ring
    rw [hang, Real.cos_two_mul, hcos3]
    norm_num
  rw [hsin3, htan3, hcos23]
  have htrue : 2 * (1 / 2 : ℝ) * (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  rw [htrue]
  intro heq
  have hsqrt : (Real.sqrt 3)⁻¹ = 1 := by linarith
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt3 : Real.sqrt 3 = 1 := inv_eq_one.mp hsqrt
  rw [hsqrt3] at hsq
  norm_num at hsq

private lemma trig_pos_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    0 < Real.sin (Real.pi / (n : ℝ)) ∧
    0 < Real.cos (Real.pi / (n : ℝ)) ∧
    0 < Real.sin (2 * Real.pi / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ge : (3 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have hpi_pos : 0 < Real.pi / (n : ℝ) := div_pos Real.pi_pos hn_pos
  have hpi_le : Real.pi / (n : ℝ) ≤ Real.pi / 3 :=
    div_le_div_of_nonneg_left Real.pi_nonneg (by norm_num) hn_ge
  have h2pi_pos : 0 < 2 * Real.pi / (n : ℝ) := div_pos (by positivity) hn_pos
  have h2pi_le : 2 * Real.pi / (n : ℝ) ≤ 2 * Real.pi / 3 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) hn_ge
  refine ⟨?_, ?_, ?_⟩
  · exact Real.sin_pos_of_pos_of_lt_pi hpi_pos (lt_of_le_of_lt hpi_le (by linarith [Real.pi_pos]))
  · exact Real.cos_pos_of_mem_Ioo
      ⟨by linarith, lt_of_le_of_lt hpi_le (by linarith [Real.pi_pos])⟩
  · exact Real.sin_pos_of_pos_of_lt_pi h2pi_pos (lt_of_le_of_lt h2pi_le (by linarith [Real.pi_pos]))

private lemma sphericalCapControl_swap_jk (n : ℕ) (r s h x z : ℝ)
    (i j k : ℕ) (hijk : i + j + k = 2) :
    sphericalCapControl n r s h x z (i, k, j) =
      vec3 (sphericalCapControl n r s h x z (i, j, k) 0)
           (-sphericalCapControl n r s h x z (i, j, k) 1)
           (sphericalCapControl n r s h x z (i, j, k) 2) := by
  rcases i with _ | _ | _ | i <;>
    rcases j with _ | _ | _ | j <;>
    rcases k with _ | _ | _ | k <;>
    first
    | exact absurd hijk (by omega)
    | simp [sphericalCapControl, neg_div, Real.cos_neg, Real.sin_neg]

private lemma sphericalCap_base_mirror_step (n : ℕ) (r s h x z : ℝ) (hhs : h * s ≠ 0) :
    let P := sphericalCapControl n r s h x z
    let u₀ := P (1, 0, 1) - P (0, 0, 2)
    let u₁ := P (2, 0, 0) - P (1, 0, 1)
    ∀ i j k : ℕ, i + j + k = 2 →
      rotZ (2 * Real.pi / (n : ℝ)) (P (i, k, j)) =
        reflectPlane (P (0, 0, 2)) u₀ u₁ (P (i, j, k)) := by
  intro P u₀ u₁ i j k hijk
  have h2pi : 2 * Real.pi / (n : ℝ) = 2 * (Real.pi / (n : ℝ)) := by ring
  have hcos2 :
      Real.cos (2 * Real.pi / (n : ℝ)) =
        Real.cos (Real.pi / (n : ℝ)) ^ 2 - Real.sin (Real.pi / (n : ℝ)) ^ 2 := by
    rw [h2pi, Real.cos_two_mul]
    have h1 := Real.sin_sq_add_cos_sq (Real.pi / (n : ℝ))
    linarith
  have hsin2 :
      Real.sin (2 * Real.pi / (n : ℝ)) =
        2 * Real.sin (Real.pi / (n : ℝ)) * Real.cos (Real.pi / (n : ℝ)) := by
    rw [h2pi, Real.sin_two_mul]
  have hrefl_formula : ∀ a b c : ℝ,
      reflectPlane (P (0, 0, 2)) u₀ u₁ (vec3 a b c) =
        vec3
          (a * (Real.cos (Real.pi / n) ^ 2 - Real.sin (Real.pi / n) ^ 2) +
            b * (2 * Real.sin (Real.pi / n) * Real.cos (Real.pi / n)))
          (a * (2 * Real.sin (Real.pi / n) * Real.cos (Real.pi / n)) -
            b * (Real.cos (Real.pi / n) ^ 2 - Real.sin (Real.pi / n) ^ 2))
          c := by
    intro a b c
    have hn :
        cross3 u₀ u₁ =
          vec3 (h * s * Real.sin (Real.pi / n)) (-h * s * Real.cos (Real.pi / n)) 0 :=
      sphericalCap_cross_u0_u1 n r s h x z
    rw [reflectPlane_def, orthProjPlane_def, hn]
    have hnorm :
        ‖vec3 (h * s * Real.sin (Real.pi / n)) (-h * s * Real.cos (Real.pi / n)) 0‖ ^ 2 =
          (h * s) ^ 2 := by
      rw [norm_sq_eq_coord]
      simp only [vec3_apply_zero, vec3_apply_one, vec3_apply_two]
      have hid :
          (h * s * Real.sin (Real.pi / n)) ^ 2 + (-h * s * Real.cos (Real.pi / n)) ^ 2 + 0 ^ 2 =
            (h * s) ^ 2 * (Real.sin (Real.pi / n) ^ 2 + Real.cos (Real.pi / n) ^ 2) := by ring
      rw [hid, Real.sin_sq_add_cos_sq, mul_one]
    rw [hnorm]
    simp only [P, sphericalCapControl_002, vec3_sub, inner_vec3, smul_vec3, two_smul, vec3_add]
    have hdot :
        ((a - r * Real.cos (Real.pi / n)) * (h * s * Real.sin (Real.pi / n)) +
          (b - r * Real.sin (Real.pi / n)) * (-h * s * Real.cos (Real.pi / n)) +
          (c - Real.sqrt (1 - r ^ 2)) * 0) / (h * s) ^ 2 =
        (a * Real.sin (Real.pi / n) - b * Real.cos (Real.pi / n)) / (h * s) := by
      have hnum :
          (a - r * Real.cos (Real.pi / n)) * (h * s * Real.sin (Real.pi / n)) +
            (b - r * Real.sin (Real.pi / n)) * (-h * s * Real.cos (Real.pi / n)) +
            (c - Real.sqrt (1 - r ^ 2)) * 0 =
          ((a * Real.sin (Real.pi / n) - b * Real.cos (Real.pi / n)) * (h * s)) := by ring
      rw [hnum, sq, mul_div_mul_right _ _ hhs]
    rw [hdot]
    refine vec3_ext ?_ ?_ ?_
    · simp only [vec3_apply_zero]
      have hterm :
          (a * Real.sin (Real.pi / n) - b * Real.cos (Real.pi / n)) / (h * s) *
              (h * s * Real.sin (Real.pi / n)) =
            (a * Real.sin (Real.pi / n) - b * Real.cos (Real.pi / n)) *
              Real.sin (Real.pi / n) := by
        rw [div_mul_eq_mul_div]
        have hnum :
            (a * Real.sin (Real.pi / n) - b * Real.cos (Real.pi / n)) *
                (h * s * Real.sin (Real.pi / n)) =
              ((a * Real.sin (Real.pi / n) - b * Real.cos (Real.pi / n)) *
                Real.sin (Real.pi / n)) * (h * s) := by ring
        rw [hnum, mul_div_cancel_right₀ _ hhs]
      rw [hterm]
      have h1 : Real.sin (Real.pi / n) ^ 2 + Real.cos (Real.pi / n) ^ 2 = 1 :=
        Real.sin_sq_add_cos_sq _
      linear_combination -a * h1
    · simp only [vec3_apply_one]
      have hterm :
          (a * Real.sin (Real.pi / n) - b * Real.cos (Real.pi / n)) / (h * s) *
              (-h * s * Real.cos (Real.pi / n)) =
            -(a * Real.sin (Real.pi / n) - b * Real.cos (Real.pi / n)) *
              Real.cos (Real.pi / n) := by
        rw [div_mul_eq_mul_div]
        have hnum :
            (a * Real.sin (Real.pi / n) - b * Real.cos (Real.pi / n)) *
                (-h * s * Real.cos (Real.pi / n)) =
              (-(a * Real.sin (Real.pi / n) - b * Real.cos (Real.pi / n)) *
                Real.cos (Real.pi / n)) * (h * s) := by ring
        rw [hnum, mul_div_cancel_right₀ _ hhs]
      rw [hterm]
      have h1 : Real.sin (Real.pi / n) ^ 2 + Real.cos (Real.pi / n) ^ 2 = 1 :=
        Real.sin_sq_add_cos_sq _
      linear_combination -b * h1
    · simp only [vec3_apply_two]
      ring
  have hswap : P (i, k, j) = vec3 (P (i, j, k) 0) (-P (i, j, k) 1) (P (i, j, k) 2) :=
    sphericalCapControl_swap_jk n r s h x z i j k hijk
  have hPeq : P (i, j, k) = vec3 (P (i, j, k) 0) (P (i, j, k) 1) (P (i, j, k) 2) := eq_vec3 _
  rw [hswap, rotZ_vec3, hcos2, hsin2]
  conv_rhs => rw [hPeq]
  rw [hrefl_formula]
  refine vec3_ext ?_ ?_ ?_
  · simp only [vec3_apply_zero]; ring
  · simp only [vec3_apply_one]; ring
  · simp only [vec3_apply_two]

/-- Adjacent rotated patches `m` and `m + 1` in the spherical cap spline join with both $G^1$ and
$G^2$ continuity along their shared radial boundary (with sector `m + 1` re-indexed via
`(i, j, k) \mapsto (i, k, j)` so the shared edge lies along `\eta = 0`), by Theorem 2.1
(`characterisation_mirror_G1_G2`). -/
theorem sphericalCap_G1_G2_seams (n : ℕ) (r s h x z : ℝ)
    (hn : 3 ≤ n) (hs0 : 0 < s) (hsr : s < r)
    (hh0 : 0 < h) (hx0 : 0 < x)
    (hx : x = (Real.cos (Real.pi / n))⁻¹ * (s + (r - s) * Real.cos (2 * Real.pi / n)))
    (hz : z = 2 * h * Real.sin (Real.pi / n) ^ 2)
    (m : ℕ) :
    let P_m := sphericalCapSectorControl n r s h x z m
    let Q_m1 : ℕ × ℕ × ℕ → Vec3 :=
      fun idx ↦ sphericalCapSectorControl n r s h x z (m + 1) (idx.1, idx.2.2, idx.2.1)
    IsG1ContinuousAlongEtaZero P_m Q_m1 ∧ IsG2ContinuousAlongEtaZero P_m Q_m1 := by
  intro P_m Q_m1
  rcases trig_pos_of_three_le hn with ⟨hsin_pos, hcos_pos, _⟩
  have hcos_ne : Real.cos (Real.pi / n) ≠ 0 := ne_of_gt hcos_pos
  have hrs : r - s ≠ 0 := sub_ne_zero.mpr (ne_of_gt hsr)
  have hhs_pos : 0 < h * s := mul_pos hh0 hs0
  have hhs_ne : h * s ≠ 0 := ne_of_gt hhs_pos
  let P₀ := sphericalCapControl n r s h x z
  let u₀ := P₀ (1, 0, 1) - P₀ (0, 0, 2)
  let u₁ := P₀ (2, 0, 0) - P₀ (1, 0, 1)
  let θm : ℝ := 2 * Real.pi * (m : ℝ) / (n : ℝ)
  have hu₀m : P_m (1, 0, 1) - P_m (0, 0, 2) = rotZ θm u₀ := by
    change rotZ θm (P₀ (1, 0, 1)) - rotZ θm (P₀ (0, 0, 2)) = rotZ θm u₀
    rw [← rotZ_sub_vec]
  have hu₁m : P_m (2, 0, 0) - P_m (1, 0, 1) = rotZ θm u₁ := by
    change rotZ θm (P₀ (2, 0, 0)) - rotZ θm (P₀ (1, 0, 1)) = rotZ θm u₁
    rw [← rotZ_sub_vec]
  have hnm :
      cross3 (P_m (1, 0, 1) - P_m (0, 0, 2)) (P_m (2, 0, 0) - P_m (1, 0, 1)) =
        rotZ θm (cross3 u₀ u₁) := by
    rw [hu₀m, hu₁m, rotZ_cross3]
  have hn0 : cross3 u₀ u₁ ≠ 0 := by
    rw [sphericalCap_cross_u0_u1]
    intro heq
    have hsq :
        (h * s * Real.sin (Real.pi / n)) ^ 2 + (-h * s * Real.cos (Real.pi / n)) ^ 2 = 0 := by
      have h0 := congrArg (fun v : Vec3 ↦ v 0) heq
      have h1 := congrArg (fun v : Vec3 ↦ v 1) heq
      simp only [vec3_apply_zero, vec3_apply_one, PiLp.zero_apply] at h0 h1
      rw [h0, h1]
      ring
    have hid :
        (h * s * Real.sin (Real.pi / n)) ^ 2 + (-h * s * Real.cos (Real.pi / n)) ^ 2 =
          (h * s) ^ 2 * (Real.sin (Real.pi / n) ^ 2 + Real.cos (Real.pi / n) ^ 2) := by ring
    rw [hid, Real.sin_sq_add_cos_sq, mul_one] at hsq
    apply hhs_ne
    nlinarith
  have hnoncol :
      cross3 (P_m (1, 0, 1) - P_m (0, 0, 2)) (P_m (2, 0, 0) - P_m (1, 0, 1)) ≠ 0 := by
    rw [hnm]
    intro heq
    apply hn0
    have hnorm := congrArg (fun v : Vec3 ↦ ‖v‖ ^ 2) heq
    rw [← real_inner_self_eq_norm_sq, rotZ_inner, real_inner_self_eq_norm_sq, norm_zero] at hnorm
    have h0 : ‖cross3 u₀ u₁‖ = 0 := by nlinarith [norm_nonneg (cross3 u₀ u₁)]
    exact norm_eq_zero.mp h0
  have hdot_v00 : 0 < ⟪P₀ (0, 1, 1) - P₀ (0, 0, 2), cross3 u₀ u₁⟫ := by
    rw [sphericalCap_cross_u0_u1]
    simp only [P₀, sphericalCapControl_011, sphericalCapControl_002, vec3_sub, inner_vec3]
    have hid :
        (x - r * Real.cos (Real.pi / n)) * (h * s * Real.sin (Real.pi / n)) +
          (0 - r * Real.sin (Real.pi / n)) * (-h * s * Real.cos (Real.pi / n)) +
          (Real.sqrt (1 - r ^ 2) + z - Real.sqrt (1 - r ^ 2)) * 0 =
        h * s * x * Real.sin (Real.pi / n) := by ring
    rw [hid]
    exact mul_pos (mul_pos hhs_pos hx0) hsin_pos
  have hdot_v10 : 0 < ⟪P₀ (1, 1, 0) - P₀ (1, 0, 1), cross3 u₀ u₁⟫ := by
    rw [sphericalCap_cross_u0_u1]
    simp only [P₀, sphericalCapControl_110, sphericalCapControl_101, vec3_sub, inner_vec3,
      neg_div, Real.cos_neg, Real.sin_neg]
    have hid :
        (s * Real.cos (Real.pi / n) - s * Real.cos (Real.pi / n)) *
            (h * s * Real.sin (Real.pi / n)) +
          (s * -Real.sin (Real.pi / n) - s * Real.sin (Real.pi / n)) *
            (-h * s * Real.cos (Real.pi / n)) +
          (Real.sqrt (1 - r ^ 2) + h - (Real.sqrt (1 - r ^ 2) + h)) * 0 =
        2 * (h * s) * s * Real.sin (Real.pi / n) * Real.cos (Real.pi / n) := by ring
    rw [hid]
    have h2hs : 0 < 2 * (h * s) := mul_pos (by norm_num) hhs_pos
    exact mul_pos (mul_pos (mul_pos h2hs hs0) hsin_pos) hcos_pos
  have hhalf01 :
      0 < ⟪P_m (0, 1, 1) - P_m (0, 0, 2),
            cross3 (P_m (1, 0, 1) - P_m (0, 0, 2)) (P_m (2, 0, 0) - P_m (1, 0, 1))⟫ *
          ⟪P_m (1, 1, 0) - P_m (1, 0, 1),
            cross3 (P_m (1, 0, 1) - P_m (0, 0, 2)) (P_m (2, 0, 0) - P_m (1, 0, 1))⟫ := by
    rw [hnm]
    dsimp only [P_m]
    simp only [sphericalCapSectorControl, ← rotZ_sub_vec]
    rw [rotZ_inner, rotZ_inner]
    exact mul_pos hdot_v00 hdot_v10
  have hmirror : ∀ i j k : ℕ, i + j + k = 2 →
      Q_m1 (i, j, k) = reflectPlane (P_m (0, 0, 2))
        (P_m (1, 0, 1) - P_m (0, 0, 2)) (P_m (2, 0, 0) - P_m (1, 0, 1)) (P_m (i, j, k)) := by
    intro i j k hijk
    dsimp only [Q_m1, P_m]
    rw [sphericalCapSectorControl_succ]
    simp only [sphericalCapSectorControl, ← rotZ_sub_vec, rotZ_reflectPlane]
    rw [← rotZ_add, add_comm (2 * Real.pi / (n : ℝ)) (2 * Real.pi * (m : ℝ) / (n : ℝ)), rotZ_add]
    exact congrArg (rotZ θm) (sphericalCap_base_mirror_step n r s h x z hhs_ne i j k hijk)
  have htfae := characterisation_mirror_G1_G2 P_m Q_m1 hnoncol hhalf01 hmirror
  have hparams := (sphericalCap_G1_params n r s h x z hcos_ne hrs).mpr ⟨hx, hz⟩
  have hdecomp :=
    sphericalCap_v00_v10_decomp n r s h x z (ne_of_gt hh0) (ne_of_gt hs0) hrs hparams.2
  have hcond2 : ∃ α : ℝ,
      orthProjPlane (P_m (1, 0, 1) - P_m (0, 0, 2)) (P_m (2, 0, 0) - P_m (1, 0, 1))
        (P_m (0, 1, 1) - P_m (0, 0, 2)) = α • (P_m (1, 0, 1) - P_m (0, 0, 2)) ∧
      orthProjPlane (P_m (1, 0, 1) - P_m (0, 0, 2)) (P_m (2, 0, 0) - P_m (1, 0, 1))
        (P_m (1, 1, 0) - P_m (1, 0, 1)) = α • (P_m (2, 0, 0) - P_m (1, 0, 1)) := by
    refine ⟨2 * Real.sin (Real.pi / n) ^ 2, ?_, ?_⟩
    · rw [hu₀m, hu₁m]
      have hv : P_m (0, 1, 1) - P_m (0, 0, 2) = rotZ θm (P₀ (0, 1, 1) - P₀ (0, 0, 2)) := by
        dsimp only [P_m]
        simp only [sphericalCapSectorControl, rotZ_sub_vec]
        rfl
      rw [hv, rotZ_orthProjPlane, hdecomp.1, hparams.1]
      have hproj :
          orthProjPlane u₀ u₁
            ((2 * Real.sin (Real.pi / n) ^ 2) • u₀ +
              (x * Real.sin (Real.pi / n) / (h * s)) • cross3 u₀ u₁) =
            (2 * Real.sin (Real.pi / n) ^ 2) • u₀ := by
        calc
          orthProjPlane u₀ u₁
              ((2 * Real.sin (Real.pi / n) ^ 2) • u₀ +
                (x * Real.sin (Real.pi / n) / (h * s)) • cross3 u₀ u₁) =
            orthProjPlane u₀ u₁
              ((2 * Real.sin (Real.pi / n) ^ 2) • u₀ + (0 : ℝ) • u₁ +
                (x * Real.sin (Real.pi / n) / (h * s)) • cross3 u₀ u₁) := by simp
          _ = (2 * Real.sin (Real.pi / n) ^ 2) • u₀ := by
            rw [orthProjPlane_basis_combo, zero_smul, add_zero]
      change rotZ θm (orthProjPlane u₀ u₁ _) = _
      rw [hproj, rotZ_smul]
    · rw [hu₀m, hu₁m]
      have hv : P_m (1, 1, 0) - P_m (1, 0, 1) = rotZ θm (P₀ (1, 1, 0) - P₀ (1, 0, 1)) := by
        dsimp only [P_m]
        simp only [sphericalCapSectorControl, rotZ_sub_vec]
        rfl
      rw [hv, rotZ_orthProjPlane, hdecomp.2]
      have hproj :
          orthProjPlane u₀ u₁
            ((2 * Real.sin (Real.pi / n) ^ 2) • u₁ +
              (Real.sin (2 * Real.pi / n) / h) • cross3 u₀ u₁) =
            (2 * Real.sin (Real.pi / n) ^ 2) • u₁ := by
        calc
          orthProjPlane u₀ u₁
              ((2 * Real.sin (Real.pi / n) ^ 2) • u₁ +
                (Real.sin (2 * Real.pi / n) / h) • cross3 u₀ u₁) =
            orthProjPlane u₀ u₁
              ((0 : ℝ) • u₀ + (2 * Real.sin (Real.pi / n) ^ 2) • u₁ +
                (Real.sin (2 * Real.pi / n) / h) • cross3 u₀ u₁) := by simp
          _ = (2 * Real.sin (Real.pi / n) ^ 2) • u₁ := by
            rw [orthProjPlane_basis_combo, zero_smul, zero_add]
      change rotZ θm (orthProjPlane u₀ u₁ _) = _
      rw [hproj, rotZ_smul]
  exact ⟨(htfae.out 2 1).mp hcond2, (htfae.out 2 3).mp hcond2⟩

/-- Placing `b_{0,1,1}` in the great-circle plane determined by the origin `0` and the outer
vertices `b_{0,2,0}` and `b_{0,0,2}` forces the apex offset height to satisfy
`h = \sqrt{1 - r^2} (2s - r) r^{-1} (1 + \cos(2\pi/n))^{-1}` (Section 3, line 269). -/
theorem sphericalCap_coplanar_boundary_height (n : ℕ) (r s h x z : ℝ)
    (hn : 3 ≤ n) (hr0 : 0 < r)
    (hx : x = (Real.cos (Real.pi / n))⁻¹ * (s + (r - s) * Real.cos (2 * Real.pi / n)))
    (hz : z = 2 * h * Real.sin (Real.pi / n) ^ 2) :
    ⟪sphericalCapControl n r s h x z (0, 1, 1),
      cross3 (sphericalCapControl n r s h x z (0, 2, 0))
             (sphericalCapControl n r s h x z (0, 0, 2))⟫ = 0 ↔
      h = Real.sqrt (1 - r ^ 2) * (2 * s - r) / (r * (1 + Real.cos (2 * Real.pi / n))) := by
  rcases trig_pos_of_three_le hn with ⟨hsin_pos, hcos_pos, _⟩
  have hcos_ne : Real.cos (Real.pi / n) ≠ 0 := ne_of_gt hcos_pos
  have hsin_ne : Real.sin (Real.pi / n) ≠ 0 := ne_of_gt hsin_pos
  have hr_ne : r ≠ 0 := ne_of_gt hr0
  have h2pi : 2 * Real.pi / (n : ℝ) = 2 * (Real.pi / (n : ℝ)) := by ring
  have hcos2 : Real.cos (2 * Real.pi / (n : ℝ)) = 2 * Real.cos (Real.pi / (n : ℝ)) ^ 2 - 1 := by
    rw [h2pi, Real.cos_two_mul]
  have h1cos2 : 1 + Real.cos (2 * Real.pi / (n : ℝ)) = 2 * Real.cos (Real.pi / (n : ℝ)) ^ 2 := by
    linarith
  have h1cos2_ne : 1 + Real.cos (2 * Real.pi / (n : ℝ)) ≠ 0 := by
    rw [h1cos2]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hcos_ne)
  have hdenom_ne : r * (1 + Real.cos (2 * Real.pi / (n : ℝ))) ≠ 0 :=
    mul_ne_zero hr_ne h1cos2_ne
  have hdot :
      ⟪sphericalCapControl n r s h x z (0, 1, 1),
        cross3 (sphericalCapControl n r s h x z (0, 2, 0))
               (sphericalCapControl n r s h x z (0, 0, 2))⟫ =
        2 * r * Real.sin (Real.pi / n) *
          (r * Real.cos (Real.pi / n) * (Real.sqrt (1 - r ^ 2) + z) -
            x * Real.sqrt (1 - r ^ 2)) := by
    simp only [sphericalCapControl_011, sphericalCapControl_020, sphericalCapControl_002,
      neg_div, Real.cos_neg, Real.sin_neg, cross3_vec3, inner_vec3]
    ring
  rw [hdot]
  have hpre_ne : 2 * r * Real.sin (Real.pi / n) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hr_ne) hsin_ne
  have hlin_id :
      Real.cos (Real.pi / n) *
          (r * Real.cos (Real.pi / n) * (Real.sqrt (1 - r ^ 2) + z) -
            x * Real.sqrt (1 - r ^ 2)) =
        Real.sin (Real.pi / n) ^ 2 *
          (r * h * (1 + Real.cos (2 * Real.pi / n)) - Real.sqrt (1 - r ^ 2) * (2 * s - r)) := by
    have hx_cos : x * Real.cos (Real.pi / n) = s + (r - s) * Real.cos (2 * Real.pi / n) := by
      rw [hx]
      calc
        (Real.cos (Real.pi / n))⁻¹ * (s + (r - s) * Real.cos (2 * Real.pi / n)) *
            Real.cos (Real.pi / n) =
          (Real.cos (Real.pi / n))⁻¹ * Real.cos (Real.pi / n) *
            (s + (r - s) * Real.cos (2 * Real.pi / n)) := by ring
        _ = s + (r - s) * Real.cos (2 * Real.pi / n) := by
          rw [inv_mul_cancel₀ hcos_ne, one_mul]
    have hcalc :
        Real.cos (Real.pi / n) *
            (r * Real.cos (Real.pi / n) * (Real.sqrt (1 - r ^ 2) + z) -
              x * Real.sqrt (1 - r ^ 2)) =
          r * Real.cos (Real.pi / n) ^ 2 * (Real.sqrt (1 - r ^ 2) + z) -
            (x * Real.cos (Real.pi / n)) * Real.sqrt (1 - r ^ 2) := by ring
    rw [hcalc, hx_cos, hz, h1cos2, hcos2]
    have h1 := Real.sin_sq_add_cos_sq (Real.pi / (n : ℝ))
    have hsin_sq : Real.sin (Real.pi / (n : ℝ)) ^ 2 = 1 - Real.cos (Real.pi / (n : ℝ)) ^ 2 := by
      linarith
    rw [hsin_sq]
    ring
  constructor
  · intro h0
    have hinner0 :
        r * Real.cos (Real.pi / n) * (Real.sqrt (1 - r ^ 2) + z) -
          x * Real.sqrt (1 - r ^ 2) = 0 :=
      (mul_eq_zero.mp h0).resolve_left hpre_ne
    have hmul0 :
        Real.sin (Real.pi / n) ^ 2 *
          (r * h * (1 + Real.cos (2 * Real.pi / n)) -
            Real.sqrt (1 - r ^ 2) * (2 * s - r)) = 0 := by
      rw [← hlin_id, hinner0, mul_zero]
    have hbal :
        r * h * (1 + Real.cos (2 * Real.pi / n)) = Real.sqrt (1 - r ^ 2) * (2 * s - r) :=
      sub_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_left (pow_ne_zero 2 hsin_ne))
    calc
      h = h * (r * (1 + Real.cos (2 * Real.pi / n))) /
            (r * (1 + Real.cos (2 * Real.pi / n))) :=
          (mul_div_cancel_right₀ h hdenom_ne).symm
      _ = (r * h * (1 + Real.cos (2 * Real.pi / n))) /
            (r * (1 + Real.cos (2 * Real.pi / n))) := by ring
      _ = Real.sqrt (1 - r ^ 2) * (2 * s - r) /
            (r * (1 + Real.cos (2 * Real.pi / n))) := by rw [hbal]
  · intro hh
    have hbal :
        r * h * (1 + Real.cos (2 * Real.pi / n)) = Real.sqrt (1 - r ^ 2) * (2 * s - r) := by
      calc
        r * h * (1 + Real.cos (2 * Real.pi / n)) =
            h * (r * (1 + Real.cos (2 * Real.pi / n))) := by ring
        _ = Real.sqrt (1 - r ^ 2) * (2 * s - r) := by
            rw [hh, div_mul_cancel₀ _ hdenom_ne]
    have hmul0 :
        Real.cos (Real.pi / n) *
          (r * Real.cos (Real.pi / n) * (Real.sqrt (1 - r ^ 2) + z) -
            x * Real.sqrt (1 - r ^ 2)) = 0 := by
      rw [hlin_id, hbal, sub_self, mul_zero]
    have hinner0 :
        r * Real.cos (Real.pi / n) * (Real.sqrt (1 - r ^ 2) + z) -
          x * Real.sqrt (1 - r ^ 2) = 0 :=
      (mul_eq_zero.mp hmul0).resolve_left hcos_ne
    rw [hinner0, mul_zero]

/-- Impossibility of combining spherical cap approximations over the faces of a uniform polyhedron
into a global $G^1$ sphere approximation (Section 3, line 269): when `b_{0,1,1}` lies in the plane
through `0`, `b_{0,2,0}`, `b_{0,0,2}` (`h = \sqrt{1-r^2}(2s-r)r^{-1}(1+\cos(2\pi/n))^{-1}`),
the bisector-symmetry $G^1$ condition
`((b_{1,1,0} - b_{0,2,0}) - \frac{1}{2}(b_{0,1,1} - b_{0,2,0})) \times`
`((b_{0,1,1} - b_{0,2,0}) \times (b_{0,0,2} - b_{0,1,1})) = 0`
cannot hold for any non-degenerate spherical cap (`3 \le n`, `0 < r`, `h \ne 0`). -/
theorem sphericalCap_no_global_G1_sphere (n : ℕ) (r s h x z : ℝ)
    (hn : 3 ≤ n) (hr0 : 0 < r) (hh_ne : h ≠ 0)
    (hz : z = 2 * h * Real.sin (Real.pi / n) ^ 2)
    (hh : h = Real.sqrt (1 - r ^ 2) * (2 * s - r) / (r * (1 + Real.cos (2 * Real.pi / n)))) :
    cross3
        ((sphericalCapControl n r s h x z (1, 1, 0) - sphericalCapControl n r s h x z (0, 2, 0)) -
          (1 / 2 : ℝ) •
            (sphericalCapControl n r s h x z (0, 1, 1) - sphericalCapControl n r s h x z (0, 2, 0)))
        (cross3
          (sphericalCapControl n r s h x z (0, 1, 1) - sphericalCapControl n r s h x z (0, 2, 0))
          (sphericalCapControl n r s h x z (0, 0, 2) - sphericalCapControl n r s h x z (0, 1, 1))) ≠
      0 := by
  rcases trig_pos_of_three_le hn with ⟨hsin_pos, _, _⟩
  have hsin_ne : Real.sin (Real.pi / n) ≠ 0 := ne_of_gt hsin_pos
  have hr_ne : r ≠ 0 := ne_of_gt hr0
  intro hcross0
  have hx_coord := congrArg (fun v : Vec3 ↦ v 0) hcross0
  have hz_coord := congrArg (fun v : Vec3 ↦ v 2) hcross0
  simp only [sphericalCapControl_110, sphericalCapControl_020, sphericalCapControl_011,
    sphericalCapControl_002, neg_div, Real.cos_neg, Real.sin_neg, vec3_sub, smul_vec3,
    cross3_vec3, vec3_apply_zero, vec3_apply_two, PiLp.zero_apply] at hx_coord hz_coord
  have hid_x :
      ((s * -Real.sin (Real.pi / n) - r * -Real.sin (Real.pi / n)) -
          1 / 2 * (0 - r * -Real.sin (Real.pi / n))) *
        ((x - r * Real.cos (Real.pi / n)) * (r * Real.sin (Real.pi / n) - 0) -
          (0 - r * -Real.sin (Real.pi / n)) * (r * Real.cos (Real.pi / n) - x)) -
      (Real.sqrt (1 - r ^ 2) + h - Real.sqrt (1 - r ^ 2) -
          1 / 2 * (Real.sqrt (1 - r ^ 2) + z - Real.sqrt (1 - r ^ 2))) *
        ((Real.sqrt (1 - r ^ 2) + z - Real.sqrt (1 - r ^ 2)) *
            (r * Real.cos (Real.pi / n) - x) -
          (x - r * Real.cos (Real.pi / n)) *
            (Real.sqrt (1 - r ^ 2) - (Real.sqrt (1 - r ^ 2) + z))) =
      r * (r - 2 * s) * Real.sin (Real.pi / n) ^ 2 * (x - r * Real.cos (Real.pi / n)) := by ring
  rw [hid_x] at hx_coord
  have hrs_or_x : r - 2 * s = 0 ∨ x - r * Real.cos (Real.pi / n) = 0 := by
    rcases mul_eq_zero.mp hx_coord with h1 | hxr
    · rcases mul_eq_zero.mp h1 with hr2s | hsin2
      · exact Or.inl ((mul_eq_zero.mp hr2s).resolve_left hr_ne)
      · exact absurd hsin2 (pow_ne_zero 2 hsin_ne)
    · exact Or.inr hxr
  rcases hrs_or_x with hr2s | hxr
  · have h2sr : 2 * s - r = 0 := by linarith
    apply hh_ne
    rw [hh, h2sr, mul_zero, zero_div]
  · have hx_eq : x = r * Real.cos (Real.pi / n) := sub_eq_zero.mp hxr
    rw [hx_eq] at hz_coord
    have hid_z :
        ((s * Real.cos (Real.pi / n) - r * Real.cos (Real.pi / n)) -
            1 / 2 * (r * Real.cos (Real.pi / n) - r * Real.cos (Real.pi / n))) *
          ((Real.sqrt (1 - r ^ 2) + z - Real.sqrt (1 - r ^ 2)) *
              (r * Real.cos (Real.pi / n) - r * Real.cos (Real.pi / n)) -
            (r * Real.cos (Real.pi / n) - r * Real.cos (Real.pi / n)) *
              (Real.sqrt (1 - r ^ 2) - (Real.sqrt (1 - r ^ 2) + z))) -
        ((s * -Real.sin (Real.pi / n) - r * -Real.sin (Real.pi / n)) -
            1 / 2 * (0 - r * -Real.sin (Real.pi / n))) *
          ((0 - r * -Real.sin (Real.pi / n)) *
              (Real.sqrt (1 - r ^ 2) - (Real.sqrt (1 - r ^ 2) + z)) -
            (Real.sqrt (1 - r ^ 2) + z - Real.sqrt (1 - r ^ 2)) *
              (r * Real.sin (Real.pi / n) - 0)) =
        r * (r - 2 * s) * z * Real.sin (Real.pi / n) ^ 2 := by ring
    rw [hid_z] at hz_coord
    have hrs_or_z : r - 2 * s = 0 ∨ z = 0 := by
      rcases mul_eq_zero.mp hz_coord with h1 | hsin2
      · rcases mul_eq_zero.mp h1 with hr2s | hz0
        · exact Or.inl ((mul_eq_zero.mp hr2s).resolve_left hr_ne)
        · exact Or.inr hz0
      · exact absurd hsin2 (pow_ne_zero 2 hsin_ne)
    rcases hrs_or_z with hr2s | hz0
    · have h2sr : 2 * s - r = 0 := by linarith
      apply hh_ne
      rw [hh, h2sr, mul_zero, zero_div]
    · rw [hz] at hz0
      have h2h : 2 * h = 0 := (mul_eq_zero.mp hz0).resolve_right (pow_ne_zero 2 hsin_ne)
      apply hh_ne
      linarith

/-- Corollary of `sphericalCap_no_global_G1_sphere` when the central apex `b_{2,0,0}` lies on the
unit sphere (`0 < r < 1` and `b_{2,0,0} \in \mathrm{unitSphere3}` force `h \ne 0`). -/
theorem sphericalCap_no_global_G1_sphere_apex_on_sphere (n : ℕ) (r s h x z : ℝ)
    (hn : 3 ≤ n) (hr0 : 0 < r) (hr1 : r < 1)
    (hapex : sphericalCapControl n r s h x z (2, 0, 0) ∈ unitSphere3)
    (hz : z = 2 * h * Real.sin (Real.pi / n) ^ 2)
    (hh : h = Real.sqrt (1 - r ^ 2) * (2 * s - r) / (r * (1 + Real.cos (2 * Real.pi / n)))) :
    cross3
        ((sphericalCapControl n r s h x z (1, 1, 0) - sphericalCapControl n r s h x z (0, 2, 0)) -
          (1 / 2 : ℝ) •
            (sphericalCapControl n r s h x z (0, 1, 1) - sphericalCapControl n r s h x z (0, 2, 0)))
        (cross3
          (sphericalCapControl n r s h x z (0, 1, 1) - sphericalCapControl n r s h x z (0, 2, 0))
          (sphericalCapControl n r s h x z (0, 0, 2) - sphericalCapControl n r s h x z (0, 1, 1))) ≠
      0 := by
  have hh_ne : h ≠ 0 := by
    intro hh0
    rw [mem_unitSphere3_iff] at hapex
    simp only [sphericalCapControl_200, vec3_apply_zero, vec3_apply_one, vec3_apply_two,
      hh0, add_zero] at hapex
    have h1r : 0 ≤ 1 - r ^ 2 := by nlinarith
    rw [Real.sq_sqrt h1r] at hapex
    nlinarith
  exact sphericalCap_no_global_G1_sphere n r s h x z hn hr0 hh_ne hz hh

end Papers.arxiv_2606_25697
