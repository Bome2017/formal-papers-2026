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

public import PaperLib.NumericalAnalysis.SimplexSpline.TriangularBezier
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.LinearAlgebra.CrossProduct

/-!
# Preliminaries: Quadratic Triangular Bézier Patches and Symmetric $G^1$/$G^2$ Splines

Three-dimensional Euclidean vector calculus, orthogonal projection and reflection across planes in
`\mathbb{R}^3`, directional and Fréchet derivatives of quadratic triangular Bézier patches along
boundary curves, definitions of $G^1$ and $G^2$ geometric continuity, the characterization
theorem for mirror-symmetric quadratic triangular Bézier splines (`thm:characterisation`), and
its perpendicular-bisector symmetric specialization.

## Main declarations

- `Papers.arxiv_2606_25697.Vec3`, `Papers.arxiv_2606_25697.unitSphere3`,
  `Papers.arxiv_2606_25697.vec3`, `Papers.arxiv_2606_25697.cross3`,
  `Papers.arxiv_2606_25697.orthProjPlane`, `Papers.arxiv_2606_25697.reflectPlane`:
  3D Euclidean space, unit sphere, cross product, plane projection, and plane reflection.
- `Papers.arxiv_2606_25697.quadPatch`, `Papers.arxiv_2606_25697.quadPatch_dxi`,
  `Papers.arxiv_2606_25697.quadPatch_deta`, `Papers.arxiv_2606_25697.quadPatch_dxixi`,
  `Papers.arxiv_2606_25697.quadPatch_dxieta`, `Papers.arxiv_2606_25697.quadPatch_detadeta`,
  `Papers.arxiv_2606_25697.hasFDerivAt_quadPatch`: quadratic triangular Bézier patches and
  their first and second partial derivatives.
- `Papers.arxiv_2606_25697.IsG1ContinuousAlongEtaZero`,
  `Papers.arxiv_2606_25697.IsG2ContinuousAlongEtaZero`: geometric $G^1$ and $G^2$ continuity
  conditions along the boundary curve `\eta = 0`.
- `characterisation_mirror_G1_G2`: Theorem 2.1 establishing the four-way equivalence of $G^1$
  continuity,
  collinearity of projected transverse control legs, $G^2$ continuity, and normal-vector
  alignment for mirror-symmetric patches.
- `Papers.arxiv_2606_25697.symmetric_patch_G1_iff`: bisector-symmetric specialization
  `\alpha = 1/2` and `(v_{00} - \frac{1}{2} u_0) \times (u_0 \times u_1) = 0`.

## Source correspondence

- `Archimedean.tex` (`arXiv:2606.25697`), Section 2, Theorem 2.1, and the
  bisector-symmetry remark following Theorem 2.1.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_25697

open scoped RealInnerProductSpace Matrix

/-- Three-dimensional Euclidean space `\mathbb{R}^3`. -/
abbrev Vec3 := EuclideanSpace ℝ (Fin 3)

/-- The unit sphere `\mathcal{S} = \{x \in \mathbb{R}^3 \mid \|x\| = 1\}` centered at the origin. -/
noncomputable def unitSphere3 : Set Vec3 :=
  Metric.sphere (0 : Vec3) 1

/-- Construct a vector `(x, y, z)^T \in \mathbb{R}^3`. -/
@[expose] noncomputable def vec3 (x y z : ℝ) : Vec3 :=
  WithLp.toLp 2 ![x, y, z]

@[simp]
lemma vec3_apply_zero (x y z : ℝ) : vec3 x y z 0 = x := rfl

@[simp]
lemma vec3_apply_one (x y z : ℝ) : vec3 x y z 1 = y := rfl

@[simp]
lemma vec3_apply_two (x y z : ℝ) : vec3 x y z 2 = z := rfl

lemma vec3_ext {u v : Vec3} (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
  ext i
  fin_cases i <;> assumption

lemma eq_vec3 (v : Vec3) : v = vec3 (v 0) (v 1) (v 2) :=
  vec3_ext rfl rfl rfl

@[simp]
lemma vec3_zero : vec3 0 0 0 = 0 :=
  vec3_ext rfl rfl rfl

@[simp]
lemma vec3_add (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    vec3 x₁ y₁ z₁ + vec3 x₂ y₂ z₂ = vec3 (x₁ + x₂) (y₁ + y₂) (z₁ + z₂) :=
  vec3_ext rfl rfl rfl

@[simp]
lemma vec3_sub (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    vec3 x₁ y₁ z₁ - vec3 x₂ y₂ z₂ = vec3 (x₁ - x₂) (y₁ - y₂) (z₁ - z₂) :=
  vec3_ext rfl rfl rfl

@[simp]
lemma vec3_neg (x y z : ℝ) :
    -vec3 x y z = vec3 (-x) (-y) (-z) :=
  vec3_ext rfl rfl rfl

@[simp]
lemma smul_vec3 (c x y z : ℝ) :
    c • vec3 x y z = vec3 (c * x) (c * y) (c * z) :=
  vec3_ext rfl rfl rfl

lemma inner_eq_coord (u v : Vec3) :
    ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]
  ring

@[simp]
lemma inner_vec3 (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    ⟪vec3 x₁ y₁ z₁, vec3 x₂ y₂ z₂⟫ = x₁ * x₂ + y₁ * y₂ + z₁ * z₂ := by
  simp [inner_eq_coord]

lemma norm_sq_eq_coord (v : Vec3) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_coord]
  ring

lemma mem_unitSphere3_iff (v : Vec3) :
    v ∈ unitSphere3 ↔ v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := by
  rw [unitSphere3, mem_sphere_zero_iff_norm]
  constructor
  · intro h
    rw [← norm_sq_eq_coord, h, one_pow]
  · intro h
    have hsq : ‖v‖ ^ 2 = 1 ^ 2 := by rw [norm_sq_eq_coord, h, one_pow]
    nlinarith [norm_nonneg v]

/-- Cross product `u \times v` in `\mathbb{R}^3`. -/
@[expose] noncomputable def cross3 (u v : Vec3) : Vec3 :=
  WithLp.toLp 2 (crossProduct u.ofLp v.ofLp)

@[simp]
lemma cross3_apply_zero (u v : Vec3) : cross3 u v 0 = u 1 * v 2 - u 2 * v 1 := by
  simp [cross3, cross_apply]

@[simp]
lemma cross3_apply_one (u v : Vec3) : cross3 u v 1 = u 2 * v 0 - u 0 * v 2 := by
  simp [cross3, cross_apply]

@[simp]
lemma cross3_apply_two (u v : Vec3) : cross3 u v 2 = u 0 * v 1 - u 1 * v 0 := by
  simp [cross3, cross_apply]

@[simp]
lemma cross3_vec3 (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    cross3 (vec3 x₁ y₁ z₁) (vec3 x₂ y₂ z₂) =
      vec3 (y₁ * z₂ - z₁ * y₂) (z₁ * x₂ - x₁ * z₂) (x₁ * y₂ - y₁ * x₂) :=
  vec3_ext (by simp) (by simp) (by simp)

@[simp]
lemma cross3_self (u : Vec3) : cross3 u u = 0 :=
  vec3_ext (by simp; ring) (by simp; ring) (by simp; ring)

lemma cross3_anticomm (u v : Vec3) : cross3 u v = -cross3 v u :=
  vec3_ext (by simp; ring) (by simp; ring) (by simp; ring)

@[simp]
lemma inner_cross3_self_left (u v : Vec3) : ⟪u, cross3 u v⟫ = 0 := by
  simp [inner_eq_coord]; ring

@[simp]
lemma inner_cross3_self_right (u v : Vec3) : ⟪v, cross3 u v⟫ = 0 := by
  simp [inner_eq_coord]; ring

lemma inner_cross3_swap (u v w : Vec3) : ⟪u, cross3 v w⟫ = ⟪cross3 u v, w⟫ := by
  simp [inner_eq_coord]; ring

lemma cross3_add_left (u₁ u₂ v : Vec3) : cross3 (u₁ + u₂) v = cross3 u₁ v + cross3 u₂ v :=
  vec3_ext (by simp; ring) (by simp; ring) (by simp; ring)

lemma cross3_add_right (u v₁ v₂ : Vec3) : cross3 u (v₁ + v₂) = cross3 u v₁ + cross3 u v₂ :=
  vec3_ext (by simp; ring) (by simp; ring) (by simp; ring)

lemma smul_cross3 (c : ℝ) (u v : Vec3) : cross3 (c • u) v = c • cross3 u v :=
  vec3_ext (by simp; ring) (by simp; ring) (by simp; ring)

lemma cross3_smul (c : ℝ) (u v : Vec3) : cross3 u (c • v) = c • cross3 u v :=
  vec3_ext (by simp; ring) (by simp; ring) (by simp; ring)

lemma cross3_cross3 (u v w : Vec3) :
    cross3 u (cross3 v w) = ⟪u, w⟫ • v - ⟪u, v⟫ • w :=
  vec3_ext (by simp [inner_eq_coord]; ring) (by simp [inner_eq_coord]; ring)
    (by simp [inner_eq_coord]; ring)

lemma norm_sq_cross3 (u v : Vec3) :
    ‖cross3 u v‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2 := by
  simp [norm_sq_eq_coord, inner_eq_coord]
  ring

/-- Basis decomposition in `\{u_0, u_1, u_0 \times u_1\}`: any vector `v \in \mathbb{R}^3`
decomposes uniquely as `\alpha_0 u_0 + \alpha_1 u_1 + \gamma (u_0 \times u_1)` when
`u_0 \times u_1 \ne 0`. -/
theorem existsUnique_basis_coords {u₀ u₁ : Vec3} (h : cross3 u₀ u₁ ≠ 0) (v : Vec3) :
    ∃! c : ℝ × ℝ × ℝ,
      v = c.1 • u₀ + c.2.1 • u₁ + c.2.2 • cross3 u₀ u₁ := by
  have hn0 : ‖cross3 u₀ u₁‖ ≠ 0 := norm_ne_zero_iff.mpr h
  have hn2 : ‖cross3 u₀ u₁‖ ^ 2 ≠ 0 := pow_ne_zero 2 hn0
  generalize hn_def : cross3 u₀ u₁ = n at hn0 hn2 ⊢
  let γ := ⟪v, n⟫ / ‖n‖ ^ 2
  let w := v - γ • n
  let α₀ := ⟪cross3 w u₁, n⟫ / ‖n‖ ^ 2
  let α₁ := ⟪cross3 u₀ w, n⟫ / ‖n‖ ^ 2
  have hw_orth : ⟪w, n⟫ = 0 := by
    simp only [w, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, γ]
    field_simp [hn0]
    ring
  have hlin : α₀ • u₀ + α₁ • u₁ = w := by
    have hid : ⟪cross3 w u₁, n⟫ • u₀ + ⟪cross3 u₀ w, n⟫ • u₁ = ‖n‖ ^ 2 • w := by
      have hid_any : ∀ x : Vec3,
          ⟪cross3 x u₁, cross3 u₀ u₁⟫ • u₀ + ⟪cross3 u₀ x, cross3 u₀ u₁⟫ • u₁ -
            ‖cross3 u₀ u₁‖ ^ 2 • x = -(⟪x, cross3 u₀ u₁⟫ • cross3 u₀ u₁) := fun x ↦
        vec3_ext
          (by simp [inner_eq_coord, norm_sq_eq_coord]; ring)
          (by simp [inner_eq_coord, norm_sq_eq_coord]; ring)
          (by simp [inner_eq_coord, norm_sq_eq_coord]; ring)
      have hid_coord := hid_any w
      rw [hn_def, hw_orth, zero_smul, neg_zero, sub_eq_zero] at hid_coord
      exact hid_coord
    dsimp [α₀, α₁]
    rw [div_eq_inv_mul, div_eq_inv_mul, mul_smul, mul_smul, ← smul_add, hid, smul_smul,
      inv_mul_cancel₀ hn2, one_smul]
  refine ⟨(α₀, α₁, γ), ?_, ?_⟩
  · dsimp only
    rw [hlin]
    simp [w]
  · rintro ⟨a₀, a₁, g⟩ rfl
    have hg_eq : g = γ := by
      have hdot : ⟪a₀ • u₀ + a₁ • u₁ + g • n, n⟫ = g * ‖n‖ ^ 2 := by
        subst hn_def
        simp [inner_add_left, inner_smul_left]
      dsimp [γ]
      rw [hdot, mul_div_cancel_right₀ _ hn2]
    have hw_eq : a₀ • u₀ + a₁ • u₁ = w := by simp [w, hg_eq]
    have ha₀ : a₀ = α₀ := by
      have hdot : ⟪cross3 (a₀ • u₀ + a₁ • u₁) u₁, n⟫ = a₀ * ‖n‖ ^ 2 := by
        subst hn_def
        rw [cross3_add_left, smul_cross3, smul_cross3, cross3_self, smul_zero, add_zero,
          inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
      dsimp [α₀]
      rw [← hw_eq, hdot, mul_div_cancel_right₀ _ hn2]
    have ha₁ : a₁ = α₁ := by
      have hdot : ⟪cross3 u₀ (a₀ • u₀ + a₁ • u₁), n⟫ = a₁ * ‖n‖ ^ 2 := by
        subst hn_def
        rw [cross3_add_right, cross3_smul, cross3_smul, cross3_self, smul_zero, zero_add,
          inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
      dsimp [α₁]
      rw [← hw_eq, hdot, mul_div_cancel_right₀ _ hn2]
    simp [ha₀, ha₁, hg_eq]

/-- Orthogonal projection `\mathcal{P}_{\Pi}` onto the linear plane
`\Pi = \mathrm{span}\{u_0, u_1\}` spanned by non-collinear `u_0, u_1 \in \mathbb{R}^3`. -/
@[expose] noncomputable def orthProjPlane (u₀ u₁ v : Vec3) : Vec3 :=
  v - (⟪v, cross3 u₀ u₁⟫ / ‖cross3 u₀ u₁‖ ^ 2) • cross3 u₀ u₁

lemma orthProjPlane_def (u₀ u₁ v : Vec3) :
    orthProjPlane u₀ u₁ v = v - (⟪v, cross3 u₀ u₁⟫ / ‖cross3 u₀ u₁‖ ^ 2) • cross3 u₀ u₁ :=
  rfl

@[simp]
lemma orthProjPlane_u₀ (u₀ u₁ : Vec3) : orthProjPlane u₀ u₁ u₀ = u₀ := by
  simp [orthProjPlane]

@[simp]
lemma orthProjPlane_u₁ (u₀ u₁ : Vec3) : orthProjPlane u₀ u₁ u₁ = u₁ := by
  simp [orthProjPlane]

@[simp]
lemma orthProjPlane_cross3 (u₀ u₁ : Vec3) : orthProjPlane u₀ u₁ (cross3 u₀ u₁) = 0 := by
  by_cases h : cross3 u₀ u₁ = 0
  · simp [orthProjPlane, h]
  · have hn2 : ‖cross3 u₀ u₁‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr h)
    rw [orthProjPlane, real_inner_self_eq_norm_sq, div_self hn2, one_smul, sub_self]

lemma orthProjPlane_add (u₀ u₁ v w : Vec3) :
    orthProjPlane u₀ u₁ (v + w) = orthProjPlane u₀ u₁ v + orthProjPlane u₀ u₁ w := by
  simp only [orthProjPlane, inner_add_left, add_div, add_smul]
  abel

lemma orthProjPlane_smul (u₀ u₁ : Vec3) (c : ℝ) (v : Vec3) :
    orthProjPlane u₀ u₁ (c • v) = c • orthProjPlane u₀ u₁ v := by
  simp only [orthProjPlane, inner_smul_left, RCLike.conj_to_real, mul_div_assoc, mul_smul,
    smul_sub]

@[simp]
lemma orthProjPlane_basis_combo (u₀ u₁ : Vec3) (a₀ a₁ g : ℝ) :
    orthProjPlane u₀ u₁ (a₀ • u₀ + a₁ • u₁ + g • cross3 u₀ u₁) = a₀ • u₀ + a₁ • u₁ := by
  simp [orthProjPlane_add, orthProjPlane_smul]

/-- Orthogonal reflection `\mathcal{R}_{\Pi}` across the affine plane `\Pi` passing through `P_0`
with tangent plane spanned by `u_0` and `u_1`. -/
@[expose] noncomputable def reflectPlane (P₀ u₀ u₁ X : Vec3) : Vec3 :=
  P₀ + (2 • orthProjPlane u₀ u₁ (X - P₀) - (X - P₀))

lemma reflectPlane_def (P₀ u₀ u₁ X : Vec3) :
    reflectPlane P₀ u₀ u₁ X = P₀ + (2 • orthProjPlane u₀ u₁ (X - P₀) - (X - P₀)) :=
  rfl

lemma reflectPlane_sub_self (P₀ u₀ u₁ X : Vec3) :
    reflectPlane P₀ u₀ u₁ X - P₀ = 2 • orthProjPlane u₀ u₁ (X - P₀) - (X - P₀) :=
  add_sub_cancel_left P₀ _

lemma reflectPlane_sub (P₀ u₀ u₁ X Y : Vec3) :
    reflectPlane P₀ u₀ u₁ X - reflectPlane P₀ u₀ u₁ Y =
      2 • orthProjPlane u₀ u₁ (X - Y) - (X - Y) := by
  have hdiff : X - Y = (X - P₀) - (Y - P₀) := by abel
  have hsub : (X - P₀) - (Y - P₀) = (X - P₀) + (-1 : ℝ) • (Y - P₀) := by
    rw [neg_one_smul, sub_eq_add_neg]
  rw [reflectPlane, reflectPlane, hdiff, hsub, orthProjPlane_add, orthProjPlane_smul,
    neg_one_smul]
  module

lemma reflectPlane_basis_combo (P₀ u₀ u₁ : Vec3) (a₀ a₁ g : ℝ) :
    reflectPlane P₀ u₀ u₁ (P₀ + (a₀ • u₀ + a₁ • u₁ + g • cross3 u₀ u₁)) =
      P₀ + (a₀ • u₀ + a₁ • u₁ - g • cross3 u₀ u₁) := by
  rw [reflectPlane]
  have hsub : P₀ + (a₀ • u₀ + a₁ • u₁ + g • cross3 u₀ u₁) - P₀ =
      a₀ • u₀ + a₁ • u₁ + g • cross3 u₀ u₁ := add_sub_cancel_left _ _
  rw [hsub, orthProjPlane_basis_combo, two_smul]
  abel

/-- Quadratic triangular Bézier patch `p : \mathbb{R}^2 \to \mathbb{R}^3` with control points
`P : \mathbb{N} \times \mathbb{N} \times \mathbb{N} \to \mathbb{R}^3`. -/
noncomputable def quadPatch (P : ℕ × ℕ × ℕ → Vec3) (ξ η : ℝ) : Vec3 :=
  Polynomial.triBezierPatch 2 P ξ η

lemma quadPatch_apply (P : ℕ × ℕ × ℕ → Vec3) (ξ η : ℝ) :
    quadPatch P ξ η =
      (1 - ξ - η) ^ 2 • P (0, 0, 2) +
      (2 * ξ * (1 - ξ - η)) • P (1, 0, 1) +
      ξ ^ 2 • P (2, 0, 0) +
      (2 * η * (1 - ξ - η)) • P (0, 1, 1) +
      (2 * ξ * η) • P (1, 1, 0) +
      η ^ 2 • P (0, 2, 0) :=
  Polynomial.triBezierPatch_two_apply P ξ η

/-- First partial derivative `\frac{\partial \mathbf{p}}{\partial \xi}(\xi, \eta)` of a quadratic
triangular Bézier patch. -/
noncomputable def quadPatch_dxi (P : ℕ × ℕ × ℕ → Vec3) (ξ η : ℝ) : Vec3 :=
  (2 * (1 - ξ - η)) • (P (1, 0, 1) - P (0, 0, 2)) +
  (2 * ξ) • (P (2, 0, 0) - P (1, 0, 1)) +
  (2 * η) • (P (1, 1, 0) - P (0, 1, 1))

/-- First partial derivative `\frac{\partial \mathbf{p}}{\partial \eta}(\xi, \eta)` of a quadratic
triangular Bézier patch. -/
noncomputable def quadPatch_deta (P : ℕ × ℕ × ℕ → Vec3) (ξ η : ℝ) : Vec3 :=
  (2 * (1 - ξ - η)) • (P (0, 1, 1) - P (0, 0, 2)) +
  (2 * ξ) • (P (1, 1, 0) - P (1, 0, 1)) +
  (2 * η) • (P (0, 2, 0) - P (0, 1, 1))

/-- Second partial derivative `\frac{\partial^2 \mathbf{p}}{\partial \xi^2}(\xi, \eta)`. -/
noncomputable def quadPatch_dxixi (P : ℕ × ℕ × ℕ → Vec3) (_ξ _η : ℝ) : Vec3 :=
  (2 : ℝ) • ((P (2, 0, 0) - P (1, 0, 1)) - (P (1, 0, 1) - P (0, 0, 2)))

/-- Mixed second partial derivative
`\frac{\partial^2 \mathbf{p}}{\partial \xi \partial \eta}(\xi, \eta)`. -/
noncomputable def quadPatch_dxieta (P : ℕ × ℕ × ℕ → Vec3) (_ξ _η : ℝ) : Vec3 :=
  (2 : ℝ) • ((P (1, 1, 0) - P (1, 0, 1)) - (P (0, 1, 1) - P (0, 0, 2)))

/-- Second partial derivative `\frac{\partial^2 \mathbf{p}}{\partial \eta^2}(\xi, \eta)`. -/
noncomputable def quadPatch_detadeta (P : ℕ × ℕ × ℕ → Vec3) (_ξ _η : ℝ) : Vec3 :=
  (2 : ℝ) • ((P (0, 2, 0) - P (0, 1, 1)) - (P (0, 1, 1) - P (0, 0, 2)))

/-- Fréchet differentiability of `quadPatch P` on `\mathbb{R} \times \mathbb{R}` with partial
derivatives `quadPatch_dxi P` and `quadPatch_deta P`. -/
theorem hasFDerivAt_quadPatch (P : ℕ × ℕ × ℕ → Vec3) (ξ η : ℝ) :
    HasFDerivAt (fun z : ℝ × ℝ ↦ quadPatch P z.1 z.2)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (quadPatch_dxi P ξ η) +
       (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (quadPatch_deta P ξ η)) (ξ, η) := by
  have hfst : HasFDerivAt (fun z : ℝ × ℝ ↦ z.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (ξ, η) :=
    hasFDerivAt_fst
  have hsnd : HasFDerivAt (fun z : ℝ × ℝ ↦ z.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (ξ, η) :=
    hasFDerivAt_snd
  have hlin : HasFDerivAt (fun z : ℝ × ℝ ↦ 1 - z.1 - z.2)
      (-ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ) (ξ, η) := by
    convert ((hasFDerivAt_const (1 : ℝ) (ξ, η)).sub hfst).sub hsnd using 1
    ext <;> simp
  have h1 : HasFDerivAt (fun z : ℝ × ℝ ↦ (1 - z.1 - z.2) ^ 2)
      ((2 * (1 - ξ - η)) • (-ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ))
      (ξ, η) := by
    convert hlin.mul hlin using 1
    · ext z; dsimp only [Pi.mul_apply]; ring
    · ext <;> simp <;> ring
  have h2 : HasFDerivAt (fun z : ℝ × ℝ ↦ 2 * z.1 * (1 - z.1 - z.2))
      ((2 * (1 - ξ - η) - 2 * ξ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
       (-2 * ξ) • ContinuousLinearMap.snd ℝ ℝ ℝ) (ξ, η) := by
    convert (hfst.const_mul 2).mul hlin using 1
    ext <;> simp; ring
  have h3 : HasFDerivAt (fun z : ℝ × ℝ ↦ z.1 ^ 2)
      ((2 * ξ) • ContinuousLinearMap.fst ℝ ℝ ℝ) (ξ, η) := by
    convert hfst.mul hfst using 1
    · ext z; dsimp only [Pi.mul_apply]; ring
    · ext <;> simp; ring
  have h4 : HasFDerivAt (fun z : ℝ × ℝ ↦ 2 * z.2 * (1 - z.1 - z.2))
      ((-2 * η) • ContinuousLinearMap.fst ℝ ℝ ℝ +
       (2 * (1 - ξ - η) - 2 * η) • ContinuousLinearMap.snd ℝ ℝ ℝ) (ξ, η) := by
    convert (hsnd.const_mul 2).mul hlin using 1
    ext <;> simp; ring
  have h5 : HasFDerivAt (fun z : ℝ × ℝ ↦ 2 * z.1 * z.2)
      ((2 * η) • ContinuousLinearMap.fst ℝ ℝ ℝ +
       (2 * ξ) • ContinuousLinearMap.snd ℝ ℝ ℝ) (ξ, η) := by
    convert (hfst.const_mul 2).mul hsnd using 1
    ext <;> simp; ring
  have h6 : HasFDerivAt (fun z : ℝ × ℝ ↦ z.2 ^ 2)
      ((2 * η) • ContinuousLinearMap.snd ℝ ℝ ℝ) (ξ, η) := by
    convert hsnd.mul hsnd using 1
    · ext z; dsimp only [Pi.mul_apply]; ring
    · ext <;> simp; ring
  have hsum :=
    (((((h1.smul_const (P (0, 0, 2))).add (h2.smul_const (P (1, 0, 1)))).add
      (h3.smul_const (P (2, 0, 0)))).add (h4.smul_const (P (0, 1, 1)))).add
      (h5.smul_const (P (1, 1, 0)))).add (h6.smul_const (P (0, 2, 0)))
  have heq : (fun z : ℝ × ℝ ↦ quadPatch P z.1 z.2) = fun z : ℝ × ℝ ↦
      (1 - z.1 - z.2) ^ 2 • P (0, 0, 2) + (2 * z.1 * (1 - z.1 - z.2)) • P (1, 0, 1) +
      z.1 ^ 2 • P (2, 0, 0) + (2 * z.2 * (1 - z.1 - z.2)) • P (0, 1, 1) +
      (2 * z.1 * z.2) • P (1, 1, 0) + z.2 ^ 2 • P (0, 2, 0) := by
    ext z i
    exact congrArg (fun v : Vec3 ↦ v i) (quadPatch_apply P z.1 z.2)
  rw [heq]
  refine hsum.congr_fderiv ?_
  ext <;> simp [quadPatch_dxi, quadPatch_deta] <;> ring

@[simp]
lemma quadPatch_eta_zero (P : ℕ × ℕ × ℕ → Vec3) (ξ : ℝ) :
    quadPatch P ξ 0 =
      (1 - ξ) ^ 2 • P (0, 0, 2) + (2 * ξ * (1 - ξ)) • P (1, 0, 1) + ξ ^ 2 • P (2, 0, 0) := by
  simp [quadPatch_apply]

@[simp]
lemma quadPatch_dxi_eta_zero (P : ℕ × ℕ × ℕ → Vec3) (ξ : ℝ) :
    quadPatch_dxi P ξ 0 =
      (2 * (1 - ξ)) • (P (1, 0, 1) - P (0, 0, 2)) + (2 * ξ) • (P (2, 0, 0) - P (1, 0, 1)) := by
  simp [quadPatch_dxi]

@[simp]
lemma quadPatch_deta_eta_zero (P : ℕ × ℕ × ℕ → Vec3) (ξ : ℝ) :
    quadPatch_deta P ξ 0 =
      (2 * (1 - ξ)) • (P (0, 1, 1) - P (0, 0, 2)) + (2 * ξ) • (P (1, 1, 0) - P (1, 0, 1)) := by
  simp [quadPatch_deta]

/-- Two quadratic triangular Bézier patches `P, Q` join with $G^1$ continuity along `\eta = 0`
if they share the boundary curve `p(\xi, 0) = q(\xi, 0)` on `[0, 1]` and there exist scalar
reparametrization coefficients `s_1(\xi) \ne 0` and `t_1(\xi)` such that
`\partial_\eta q(\xi, 0) = s_1(\xi) \partial_\eta p(\xi, 0) + t_1(\xi) \partial_\xi p(\xi, 0)`
for all `\xi \in [0, 1]`. -/
def IsG1ContinuousAlongEtaZero (P Q : ℕ × ℕ × ℕ → Vec3) : Prop :=
  (∀ ξ ∈ Set.Icc (0 : ℝ) 1, quadPatch P ξ 0 = quadPatch Q ξ 0) ∧
  ∃ s₁ t₁ : ℝ → ℝ, ∀ ξ ∈ Set.Icc (0 : ℝ) 1,
    s₁ ξ ≠ 0 ∧
    quadPatch_deta Q ξ 0 = s₁ ξ • quadPatch_deta P ξ 0 + t₁ ξ • quadPatch_dxi P ξ 0

/-- Two quadratic triangular Bézier patches `P, Q` join with $G^2$ continuity along `\eta = 0`
if they share the boundary curve `p(\xi, 0) = q(\xi, 0)` on `[0, 1]` and there exist scalar
reparametrization functions `s_1, t_1, s_2, t_2 : \mathbb{R} \to \mathbb{R}` with `s_1(\xi) \ne 0`
satisfying both the $G^1$ tangent-plane gluing equation and the second-order $G^2$ curvature
gluing equation on `[0, 1]`. -/
def IsG2ContinuousAlongEtaZero (P Q : ℕ × ℕ × ℕ → Vec3) : Prop :=
  (∀ ξ ∈ Set.Icc (0 : ℝ) 1, quadPatch P ξ 0 = quadPatch Q ξ 0) ∧
  ∃ s₁ t₁ s₂ t₂ : ℝ → ℝ, ∀ ξ ∈ Set.Icc (0 : ℝ) 1,
    s₁ ξ ≠ 0 ∧
    quadPatch_deta Q ξ 0 = s₁ ξ • quadPatch_deta P ξ 0 + t₁ ξ • quadPatch_dxi P ξ 0 ∧
    quadPatch_detadeta Q ξ 0 =
      (s₁ ξ ^ 2) • quadPatch_detadeta P ξ 0 +
      (2 * s₁ ξ * t₁ ξ) • quadPatch_dxieta P ξ 0 +
      (t₁ ξ ^ 2) • quadPatch_dxixi P ξ 0 +
      s₂ ξ • quadPatch_deta P ξ 0 +
      t₂ ξ • quadPatch_dxi P ξ 0

/-- Theorem 2.1: Let `P_{i,0,2-i}` (`i = 0, 1, 2`) be non-collinear
points spanning a plane `\Pi`, let `P_{0,1,1}, P_{1,1,0}` lie in the same open half-space
determined by `\Pi` (strictly generalizing the assumption that all `j > 0` control points lie in
that half-space), and let `Q_{i,j,2-i-j} = \mathcal{R}_{\Pi}(P_{i,j,2-i-j})`.
With `u_0 = P_{1,0,1} - P_{0,0,2}`, `u_1 = P_{2,0,0} - P_{1,0,1}`, `v_{00} = P_{0,1,1} - P_{0,0,2}`,
and `v_{10} = P_{1,1,0} - P_{1,0,1}`, the following four conditions are equivalent:
1. The spline formed by `p` and `q` is $G^1$ continuous along `\eta = 0`.
2. There exists `\alpha \in \mathbb{R}` such that `\mathcal{P}_{\Pi}(v_{00}) = \alpha u_0` and
   `\mathcal{P}_{\Pi}(v_{10}) = \alpha u_1`.
3. The spline formed by `p` and `q` is $G^2$ continuous along `\eta = 0`.
4. For every `\xi \in [0, 1]`, the tangent normal
   `\partial_\xi p(\xi, 0) \times \partial_\eta p(\xi, 0)` is a nonzero scalar multiple of
   `\partial_\xi p(\xi, 0) \times (u_0 \times u_1)`. -/
theorem characterisation_mirror_G1_G2
    (P Q : ℕ × ℕ × ℕ → Vec3)
    (hnoncol : cross3 (P (1, 0, 1) - P (0, 0, 2)) (P (2, 0, 0) - P (1, 0, 1)) ≠ 0)
    (hhalf01 :
      0 < ⟪P (0, 1, 1) - P (0, 0, 2),
            cross3 (P (1, 0, 1) - P (0, 0, 2)) (P (2, 0, 0) - P (1, 0, 1))⟫ *
          ⟪P (1, 1, 0) - P (1, 0, 1),
            cross3 (P (1, 0, 1) - P (0, 0, 2)) (P (2, 0, 0) - P (1, 0, 1))⟫)
    (hmirror : ∀ i j k : ℕ, i + j + k = 2 →
      Q (i, j, k) = reflectPlane (P (0, 0, 2))
        (P (1, 0, 1) - P (0, 0, 2)) (P (2, 0, 0) - P (1, 0, 1)) (P (i, j, k))) :
    List.TFAE [
      IsG1ContinuousAlongEtaZero P Q,
      ∃ α : ℝ,
        orthProjPlane (P (1, 0, 1) - P (0, 0, 2)) (P (2, 0, 0) - P (1, 0, 1))
          (P (0, 1, 1) - P (0, 0, 2)) = α • (P (1, 0, 1) - P (0, 0, 2)) ∧
        orthProjPlane (P (1, 0, 1) - P (0, 0, 2)) (P (2, 0, 0) - P (1, 0, 1))
          (P (1, 1, 0) - P (1, 0, 1)) = α • (P (2, 0, 0) - P (1, 0, 1)),
      IsG2ContinuousAlongEtaZero P Q,
      ∀ ξ ∈ Set.Icc (0 : ℝ) 1, ∃ lam : ℝ, lam ≠ 0 ∧
        cross3 (quadPatch_dxi P ξ 0) (quadPatch_deta P ξ 0) =
          lam • cross3 (quadPatch_dxi P ξ 0)
            (cross3 (P (1, 0, 1) - P (0, 0, 2)) (P (2, 0, 0) - P (1, 0, 1)))
    ] := by
  have hQ002 : Q (0, 0, 2) = P (0, 0, 2) := by
    rw [hmirror 0 0 2 rfl, reflectPlane_def, sub_self]
    simp [orthProjPlane]
  have hQ101 : Q (1, 0, 1) = P (1, 0, 1) := by
    rw [hmirror 1 0 1 rfl, reflectPlane_def, orthProjPlane_u₀, two_smul]
    abel
  have hQ200 : Q (2, 0, 0) = P (2, 0, 0) := by
    rw [hmirror 2 0 0 rfl, reflectPlane_def]
    have hsub : P (2, 0, 0) - P (0, 0, 2) =
        (P (1, 0, 1) - P (0, 0, 2)) + (P (2, 0, 0) - P (1, 0, 1)) := by abel
    rw [hsub, orthProjPlane_add, orthProjPlane_u₀, orthProjPlane_u₁, two_smul]
    abel
  have hbdry : ∀ ξ ∈ Set.Icc (0 : ℝ) 1, quadPatch P ξ 0 = quadPatch Q ξ 0 := by
    intro ξ _
    simp [quadPatch_eta_zero, hQ002, hQ101, hQ200]
  have hQ011_sub : Q (0, 1, 1) - Q (0, 0, 2) =
      2 • orthProjPlane (P (1, 0, 1) - P (0, 0, 2)) (P (2, 0, 0) - P (1, 0, 1))
        (P (0, 1, 1) - P (0, 0, 2)) - (P (0, 1, 1) - P (0, 0, 2)) := by
    rw [hQ002, hmirror 0 1 1 rfl, reflectPlane_sub_self]
  have hQ110_sub : Q (1, 1, 0) - Q (1, 0, 1) =
      2 • orthProjPlane (P (1, 0, 1) - P (0, 0, 2)) (P (2, 0, 0) - P (1, 0, 1))
        (P (1, 1, 0) - P (1, 0, 1)) - (P (1, 1, 0) - P (1, 0, 1)) := by
    rw [hmirror 1 1 0 rfl, hmirror 1 0 1 rfl, reflectPlane_sub]
  have hQ020_sub : Q (0, 2, 0) - Q (0, 1, 1) =
      2 • orthProjPlane (P (1, 0, 1) - P (0, 0, 2)) (P (2, 0, 0) - P (1, 0, 1))
        (P (0, 2, 0) - P (0, 1, 1)) - (P (0, 2, 0) - P (0, 1, 1)) := by
    rw [hmirror 0 2 0 rfl, hmirror 0 1 1 rfl, reflectPlane_sub]
  generalize hu₀ : P (1, 0, 1) - P (0, 0, 2) = u₀ at hnoncol hhalf01 hQ011_sub hQ110_sub hQ020_sub ⊢
  generalize hu₁ : P (2, 0, 0) - P (1, 0, 1) = u₁ at hnoncol hhalf01 hQ011_sub hQ110_sub hQ020_sub ⊢
  generalize hv₀₀ : P (0, 1, 1) - P (0, 0, 2) = v₀₀ at hhalf01 hQ011_sub ⊢
  generalize hv₁₀ : P (1, 1, 0) - P (1, 0, 1) = v₁₀ at hhalf01 hQ110_sub ⊢
  generalize hv₀₁ : P (0, 2, 0) - P (0, 1, 1) = v₀₁ at hQ020_sub ⊢
  rcases existsUnique_basis_coords hnoncol v₀₀ with ⟨⟨α₀, α₁, γ₀⟩, hv₀₀_eq, huniq⟩
  rcases existsUnique_basis_coords hnoncol v₁₀ with ⟨⟨β₀, β₁, γ₁⟩, hv₁₀_eq, huniq1⟩
  rcases existsUnique_basis_coords hnoncol v₀₁ with ⟨⟨δ₀, δ₁, γ₂⟩, hv₀₁_eq, _⟩
  generalize hn : cross3 u₀ u₁ = n at hnoncol hhalf01 hv₀₀_eq huniq hv₁₀_eq huniq1 hv₀₁_eq ⊢
  have hn2 : ‖n‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hnoncol)
  have hγ₀_dot : ⟪v₀₀, n⟫ = γ₀ * ‖n‖ ^ 2 := by
    rw [hv₀₀_eq, ← hn]
    simp [inner_add_left, inner_smul_left]
  have hγ₁_dot : ⟪v₁₀, n⟫ = γ₁ * ‖n‖ ^ 2 := by
    rw [hv₁₀_eq, ← hn]
    simp [inner_add_left, inner_smul_left]
  have hγ₀γ₁ : 0 < γ₀ * γ₁ := by
    have hprod : ⟪v₀₀, n⟫ * ⟪v₁₀, n⟫ = (γ₀ * γ₁) * (‖n‖ ^ 2) ^ 2 := by
      rw [hγ₀_dot, hγ₁_dot]; ring
    have hsq : 0 < (‖n‖ ^ 2) ^ 2 := sq_pos_of_ne_zero hn2
    nlinarith [hhalf01]
  have hγ_ne : ∀ ξ ∈ Set.Icc (0 : ℝ) 1, (1 - ξ) * γ₀ + ξ * γ₁ ≠ 0 := by
    intro ξ hξ heq
    rcases Set.mem_Icc.mp hξ with ⟨hξ0, hξ1⟩
    by_cases h0 : ξ = 0
    · subst h0; simp only [sub_zero, one_mul, zero_mul, add_zero] at heq
      subst heq; simp at hγ₀γ₁
    · by_cases h1 : ξ = 1
      · subst h1; simp only [sub_self, zero_mul, one_mul, zero_add] at heq
        subst heq; simp at hγ₀γ₁
      · have hξ0' : 0 < ξ := lt_of_le_of_ne hξ0 (Ne.symm h0)
        have hξ1' : 0 < 1 - ξ := sub_pos.mpr (lt_of_le_of_ne hξ1 h1)
        have hγ₁_eq : γ₁ = -(((1 - ξ) / ξ) * γ₀) := by
          have : ξ * γ₁ = -((1 - ξ) * γ₀) := by linarith
          calc
            γ₁ = (ξ * γ₁) / ξ := (mul_div_cancel_left₀ γ₁ (ne_of_gt hξ0')).symm
            _ = -(((1 - ξ) / ξ) * γ₀) := by rw [this]; ring
        rw [hγ₁_eq] at hγ₀γ₁
        have hpos : 0 < ((1 - ξ) / ξ) * γ₀ ^ 2 := by
          have : 0 < (1 - ξ) / ξ := div_pos hξ1' hξ0'
          nlinarith [sq_nonneg γ₀]
        linarith
  have hw₀₀ : Q (0, 1, 1) - Q (0, 0, 2) = α₀ • u₀ + α₁ • u₁ - γ₀ • n := by
    rw [hQ011_sub, hv₀₀_eq, ← hn, orthProjPlane_basis_combo, two_smul]
    abel
  have hw₁₀ : Q (1, 1, 0) - Q (1, 0, 1) = β₀ • u₀ + β₁ • u₁ - γ₁ • n := by
    rw [hQ110_sub, hv₁₀_eq, ← hn, orthProjPlane_basis_combo, two_smul]
    abel
  have hw₀₁ : Q (0, 2, 0) - Q (0, 1, 1) = δ₀ • u₀ + δ₁ • u₁ - γ₂ • n := by
    rw [hQ020_sub, hv₀₁_eq, ← hn, orthProjPlane_basis_combo, two_smul]
    abel
  have hp_dxi : ∀ ξ : ℝ, quadPatch_dxi P ξ 0 = (2 * (1 - ξ)) • u₀ + (2 * ξ) • u₁ := by
    intro ξ; simp [quadPatch_dxi_eta_zero, hu₀, hu₁]
  have hp_deta : ∀ ξ : ℝ, quadPatch_deta P ξ 0 =
      (2 * ((1 - ξ) * α₀ + ξ * β₀)) • u₀ +
      (2 * ((1 - ξ) * α₁ + ξ * β₁)) • u₁ +
      (2 * ((1 - ξ) * γ₀ + ξ * γ₁)) • n := by
    intro ξ
    rw [quadPatch_deta_eta_zero, hv₀₀, hv₁₀, hv₀₀_eq, hv₁₀_eq]
    module
  have hq_deta : ∀ ξ : ℝ, quadPatch_deta Q ξ 0 =
      (2 * ((1 - ξ) * α₀ + ξ * β₀)) • u₀ +
      (2 * ((1 - ξ) * α₁ + ξ * β₁)) • u₁ -
      (2 * ((1 - ξ) * γ₀ + ξ * γ₁)) • n := by
    intro ξ
    rw [quadPatch_deta_eta_zero, hw₀₀, hw₁₀]
    module
  have hlin0 : ∀ b₀ b₁ g₀ : ℝ,
      b₀ • u₀ + b₁ • u₁ + g₀ • n = 0 → b₀ = 0 ∧ b₁ = 0 ∧ g₀ = 0 := by
    intro b₀ b₁ g₀ hcomb
    have hnoncol' : cross3 u₀ u₁ ≠ 0 := hn.symm ▸ hnoncol
    rcases existsUnique_basis_coords hnoncol' 0 with ⟨_, _, huniq0⟩
    have hc1 := huniq0 (b₀, b₁, g₀) (by dsimp only; rw [hn]; exact hcomb.symm)
    have hc2 := huniq0 (0, 0, 0) (by simp)
    have heq := hc1.trans hc2.symm
    exact ⟨congrArg Prod.fst heq, congrArg (fun p ↦ p.2.1) heq, congrArg (fun p ↦ p.2.2) heq⟩
  have hcond2_iff :
      (∃ α : ℝ, orthProjPlane u₀ u₁ v₀₀ = α • u₀ ∧ orthProjPlane u₀ u₁ v₁₀ = α • u₁) ↔
        (α₁ = 0 ∧ β₀ = 0 ∧ β₁ = α₀) := by
    have hp0 : orthProjPlane u₀ u₁ v₀₀ = α₀ • u₀ + α₁ • u₁ := by
      rw [hv₀₀_eq, ← hn, orthProjPlane_basis_combo]
    have hp1 : orthProjPlane u₀ u₁ v₁₀ = β₀ • u₀ + β₁ • u₁ := by
      rw [hv₁₀_eq, ← hn, orthProjPlane_basis_combo]
    constructor
    · rintro ⟨α, h0, h1⟩
      have hd0 : (α₀ - α) • u₀ + α₁ • u₁ + (0 : ℝ) • n = 0 := by
        calc
          _ = (α₀ • u₀ + α₁ • u₁) - α • u₀ := by module
          _ = orthProjPlane u₀ u₁ v₀₀ - orthProjPlane u₀ u₁ v₀₀ := by rw [← hp0, h0]
          _ = 0 := sub_self _
      have hd1 : β₀ • u₀ + (β₁ - α) • u₁ + (0 : ℝ) • n = 0 := by
        calc
          _ = (β₀ • u₀ + β₁ • u₁) - α • u₁ := by module
          _ = orthProjPlane u₀ u₁ v₁₀ - orthProjPlane u₀ u₁ v₁₀ := by rw [← hp1, h1]
          _ = 0 := sub_self _
      rcases hlin0 (α₀ - α) α₁ 0 hd0 with ⟨ha0, hα₁, _⟩
      rcases hlin0 β₀ (β₁ - α) 0 hd1 with ⟨hβ₀, hb1, _⟩
      have hα₀ : α₀ = α := sub_eq_zero.mp ha0
      have hβ₁ : β₁ = α := sub_eq_zero.mp hb1
      exact ⟨hα₁, hβ₀, hβ₁.trans hα₀.symm⟩
    · rintro ⟨hα₁, hβ₀, hβ₁⟩
      exact ⟨α₀, by simp [hp0, hα₁], by simp [hp1, hβ₀, hβ₁]⟩
  have hstep_G1 : ∀ (ξ : ℝ) (s t : ℝ),
      quadPatch_deta Q ξ 0 = s • quadPatch_deta P ξ 0 + t • quadPatch_dxi P ξ 0 →
      (1 + s) * ((1 - ξ) * γ₀ + ξ * γ₁) = 0 ∧
      (1 - s) * ((1 - ξ) * α₀ + ξ * β₀) = t * (1 - ξ) ∧
      (1 - s) * ((1 - ξ) * α₁ + ξ * β₁) = t * ξ := by
    intro ξ s t heq
    have hzero : quadPatch_deta Q ξ 0 -
        (s • quadPatch_deta P ξ 0 + t • quadPatch_dxi P ξ 0) = 0 := sub_eq_zero.mpr heq
    have hcomb :
        (2 * ((1 - s) * ((1 - ξ) * α₀ + ξ * β₀) - t * (1 - ξ))) • u₀ +
        (2 * ((1 - s) * ((1 - ξ) * α₁ + ξ * β₁) - t * ξ)) • u₁ +
        (-(2 * (1 + s) * ((1 - ξ) * γ₀ + ξ * γ₁))) • n = 0 := by
      calc
        _ = quadPatch_deta Q ξ 0 -
            (s • quadPatch_deta P ξ 0 + t • quadPatch_dxi P ξ 0) := by
          rw [hq_deta, hp_deta, hp_dxi]; module
        _ = 0 := hzero
    rcases hlin0
      (2 * ((1 - s) * ((1 - ξ) * α₀ + ξ * β₀) - t * (1 - ξ)))
      (2 * ((1 - s) * ((1 - ξ) * α₁ + ξ * β₁) - t * ξ))
      (-(2 * (1 + s) * ((1 - ξ) * γ₀ + ξ * γ₁))) hcomb with ⟨h1, h2, h3⟩
    refine ⟨by linarith, by linarith, by linarith⟩
  tfae_have 1 → 2 := by
    rintro ⟨_, s₁, t₁, hG1⟩
    rw [hcond2_iff]
    rcases hstep_G1 (1 / 2) (s₁ (1 / 2)) (t₁ (1 / 2)) (hG1 (1 / 2) (by norm_num)).2 with
      ⟨hg12, ha12, hb12⟩
    have hs12 : s₁ (1 / 2) = -1 := by
      rcases mul_eq_zero.mp hg12 with h1s | hd
      · linarith
      · exact absurd hd (hγ_ne (1 / 2) (by norm_num))
    rw [hs12] at ha12 hb12
    rcases hstep_G1 (1 / 3) (s₁ (1 / 3)) (t₁ (1 / 3)) (hG1 (1 / 3) (by norm_num)).2 with
      ⟨hg13, ha13, hb13⟩
    have hs13 : s₁ (1 / 3) = -1 := by
      rcases mul_eq_zero.mp hg13 with h1s | hd
      · linarith
      · exact absurd hd (hγ_ne (1 / 3) (by norm_num))
    rw [hs13] at ha13 hb13
    rcases hstep_G1 (2 / 3) (s₁ (2 / 3)) (t₁ (2 / 3)) (hG1 (2 / 3) (by norm_num)).2 with
      ⟨hg23, ha23, hb23⟩
    have hs23 : s₁ (2 / 3) = -1 := by
      rcases mul_eq_zero.mp hg23 with h1s | hd
      · linarith
      · exact absurd hd (hγ_ne (2 / 3) (by norm_num))
    rw [hs23] at ha23 hb23
    have hrel12 : α₀ + β₀ = α₁ + β₁ := by linarith
    have hrel13 : 2 * α₀ + β₀ = 4 * α₁ + 2 * β₁ := by linarith
    have hrel23 : 2 * α₀ + 4 * β₀ = α₁ + 2 * β₁ := by linarith
    refine ⟨by linarith, by linarith, by linarith⟩
  tfae_have 2 → 3 := by
    intro h2
    rcases hcond2_iff.mp h2 with ⟨hα₁, hβ₀, hβ₁⟩
    refine ⟨hbdry, fun _ ↦ -1, fun _ ↦ 2 * α₀,
      fun ξ ↦ 2 * ((1 - 2 * α₀) * γ₀ + 2 * α₀ * γ₁ - γ₂) / ((1 - ξ) * γ₀ + ξ * γ₁),
      fun ξ ↦ 2 * α₀ * (γ₂ - (1 - 2 * α₀) * γ₀ - 2 * α₀ * γ₁) / ((1 - ξ) * γ₀ + ξ * γ₁), ?_⟩
    intro ξ hξ
    have hden : (1 - ξ) * γ₀ + ξ * γ₁ ≠ 0 := hγ_ne ξ hξ
    refine ⟨by norm_num, ?_, ?_⟩
    · rw [hq_deta, hp_deta, hp_dxi, hα₁, hβ₀, hβ₁]
      module
    · have hp_xixi : quadPatch_dxixi P ξ 0 = (2 : ℝ) • u₁ - (2 : ℝ) • u₀ := by
        simp [quadPatch_dxixi, hu₀, hu₁, smul_sub]
      have hp_xieta : quadPatch_dxieta P ξ 0 =
          (2 * α₀) • u₁ - (2 * α₀) • u₀ + (2 * (γ₁ - γ₀)) • n := by
        rw [quadPatch_dxieta, hv₁₀, hv₀₀, hv₁₀_eq, hv₀₀_eq, hα₁, hβ₀, hβ₁]
        module
      have hp_etadeta : quadPatch_detadeta P ξ 0 =
          (2 * δ₀ - 2 * α₀) • u₀ + (2 * δ₁) • u₁ + (2 * (γ₂ - γ₀)) • n := by
        rw [quadPatch_detadeta, hv₀₁, hv₀₀, hv₀₁_eq, hv₀₀_eq, hα₁]
        module
      have hq_etadeta : quadPatch_detadeta Q ξ 0 =
          (2 * δ₀ - 2 * α₀) • u₀ + (2 * δ₁) • u₁ - (2 * (γ₂ - γ₀)) • n := by
        rw [quadPatch_detadeta, hw₀₁, hw₀₀, hα₁]
        module
      rw [hq_etadeta, hp_etadeta, hp_xieta, hp_xixi, hp_deta, hp_dxi, hα₁, hβ₀, hβ₁]
      have hc1 :
          (-1 : ℝ) ^ 2 * (2 * δ₀ - 2 * α₀) + 2 * -1 * (2 * α₀) * -(2 * α₀) +
              (2 * α₀) ^ 2 * -2 +
              2 * ((1 - 2 * α₀) * γ₀ + 2 * α₀ * γ₁ - γ₂) / ((1 - ξ) * γ₀ + ξ * γ₁) *
                (2 * ((1 - ξ) * α₀)) +
              2 * α₀ * (γ₂ - (1 - 2 * α₀) * γ₀ - 2 * α₀ * γ₁) / ((1 - ξ) * γ₀ + ξ * γ₁) *
                (2 * (1 - ξ)) = 2 * δ₀ - 2 * α₀ := by
        have hzero_num :
            2 * ((1 - 2 * α₀) * γ₀ + 2 * α₀ * γ₁ - γ₂) / ((1 - ξ) * γ₀ + ξ * γ₁) *
              (2 * ((1 - ξ) * α₀)) +
            2 * α₀ * (γ₂ - (1 - 2 * α₀) * γ₀ - 2 * α₀ * γ₁) / ((1 - ξ) * γ₀ + ξ * γ₁) *
              (2 * (1 - ξ)) = 0 := by
          simp only [div_mul_eq_mul_div, ← add_div]
          rw [show 2 * ((1 - 2 * α₀) * γ₀ + 2 * α₀ * γ₁ - γ₂) * (2 * ((1 - ξ) * α₀)) +
              2 * α₀ * (γ₂ - (1 - 2 * α₀) * γ₀ - 2 * α₀ * γ₁) * (2 * (1 - ξ)) = 0 by ring,
            zero_div]
        linarith
      have hc2 :
          (-1 : ℝ) ^ 2 * (2 * δ₁) + 2 * -1 * (2 * α₀) * (2 * α₀) + (2 * α₀) ^ 2 * 2 +
              2 * ((1 - 2 * α₀) * γ₀ + 2 * α₀ * γ₁ - γ₂) / ((1 - ξ) * γ₀ + ξ * γ₁) *
                (2 * (ξ * α₀)) +
              2 * α₀ * (γ₂ - (1 - 2 * α₀) * γ₀ - 2 * α₀ * γ₁) / ((1 - ξ) * γ₀ + ξ * γ₁) *
                (2 * ξ) = 2 * δ₁ := by
        have hzero_num :
            2 * ((1 - 2 * α₀) * γ₀ + 2 * α₀ * γ₁ - γ₂) / ((1 - ξ) * γ₀ + ξ * γ₁) *
              (2 * (ξ * α₀)) +
            2 * α₀ * (γ₂ - (1 - 2 * α₀) * γ₀ - 2 * α₀ * γ₁) / ((1 - ξ) * γ₀ + ξ * γ₁) *
              (2 * ξ) = 0 := by
          simp only [div_mul_eq_mul_div, ← add_div]
          rw [show 2 * ((1 - 2 * α₀) * γ₀ + 2 * α₀ * γ₁ - γ₂) * (2 * (ξ * α₀)) +
              2 * α₀ * (γ₂ - (1 - 2 * α₀) * γ₀ - 2 * α₀ * γ₁) * (2 * ξ) = 0 by ring,
            zero_div]
        linarith
      have hc3 :
          (-1 : ℝ) ^ 2 * (2 * (γ₂ - γ₀)) + 2 * -1 * (2 * α₀) * (2 * (γ₁ - γ₀)) +
              2 * ((1 - 2 * α₀) * γ₀ + 2 * α₀ * γ₁ - γ₂) / ((1 - ξ) * γ₀ + ξ * γ₁) *
                (2 * ((1 - ξ) * γ₀ + ξ * γ₁)) = -(2 * (γ₂ - γ₀)) := by
        have hterm :
            2 * ((1 - 2 * α₀) * γ₀ + 2 * α₀ * γ₁ - γ₂) / ((1 - ξ) * γ₀ + ξ * γ₁) *
              (2 * ((1 - ξ) * γ₀ + ξ * γ₁)) =
            4 * ((1 - 2 * α₀) * γ₀ + 2 * α₀ * γ₁ - γ₂) := by
          calc
            _ = (2 * ((1 - 2 * α₀) * γ₀ + 2 * α₀ * γ₁ - γ₂) / ((1 - ξ) * γ₀ + ξ * γ₁) *
                  ((1 - ξ) * γ₀ + ξ * γ₁)) * 2 := by ring
            _ = (2 * ((1 - 2 * α₀) * γ₀ + 2 * α₀ * γ₁ - γ₂)) * 2 := by
                  rw [div_mul_cancel₀ _ hden]
            _ = _ := by ring
        rw [hterm]
        ring
      calc
        (2 * δ₀ - 2 * α₀) • u₀ + (2 * δ₁) • u₁ - (2 * (γ₂ - γ₀)) • n =
            ((-1 : ℝ) ^ 2 * (2 * δ₀ - 2 * α₀) + 2 * -1 * (2 * α₀) * -(2 * α₀) +
                (2 * α₀) ^ 2 * -2 +
                2 * ((1 - 2 * α₀) * γ₀ + 2 * α₀ * γ₁ - γ₂) / ((1 - ξ) * γ₀ + ξ * γ₁) *
                  (2 * ((1 - ξ) * α₀)) +
                2 * α₀ * (γ₂ - (1 - 2 * α₀) * γ₀ - 2 * α₀ * γ₁) / ((1 - ξ) * γ₀ + ξ * γ₁) *
                  (2 * (1 - ξ))) • u₀ +
            ((-1 : ℝ) ^ 2 * (2 * δ₁) + 2 * -1 * (2 * α₀) * (2 * α₀) + (2 * α₀) ^ 2 * 2 +
                2 * ((1 - 2 * α₀) * γ₀ + 2 * α₀ * γ₁ - γ₂) / ((1 - ξ) * γ₀ + ξ * γ₁) *
                  (2 * (ξ * α₀)) +
                2 * α₀ * (γ₂ - (1 - 2 * α₀) * γ₀ - 2 * α₀ * γ₁) / ((1 - ξ) * γ₀ + ξ * γ₁) *
                  (2 * ξ)) • u₁ +
            ((-1 : ℝ) ^ 2 * (2 * (γ₂ - γ₀)) + 2 * -1 * (2 * α₀) * (2 * (γ₁ - γ₀)) +
                2 * ((1 - 2 * α₀) * γ₀ + 2 * α₀ * γ₁ - γ₂) / ((1 - ξ) * γ₀ + ξ * γ₁) *
                  (2 * ((1 - ξ) * γ₀ + ξ * γ₁))) • n := by
          rw [hc1, hc2, hc3]; module
        _ = _ := by module
  tfae_have 3 → 1 := by
    rintro ⟨hbd, s₁, t₁, _, _, hG2⟩
    exact ⟨hbd, s₁, t₁, fun ξ hξ ↦ ⟨(hG2 ξ hξ).1, (hG2 ξ hξ).2.1⟩⟩
  tfae_have 2 → 4 := by
    intro h2 ξ hξ
    rcases hcond2_iff.mp h2 with ⟨hα₁, hβ₀, hβ₁⟩
    refine ⟨2 * ((1 - ξ) * γ₀ + ξ * γ₁), mul_ne_zero (by norm_num) (hγ_ne ξ hξ), ?_⟩
    rw [hp_dxi, hp_deta, hα₁, hβ₀, hβ₁]
    have hdecomp :
        (2 * ((1 - ξ) * α₀ + ξ * 0)) • u₀ + (2 * ((1 - ξ) * 0 + ξ * α₀)) • u₁ +
          (2 * ((1 - ξ) * γ₀ + ξ * γ₁)) • n =
        α₀ • ((2 * (1 - ξ)) • u₀ + (2 * ξ) • u₁) +
          (2 * ((1 - ξ) * γ₀ + ξ * γ₁)) • n := by
      module
    rw [hdecomp, cross3_add_right, cross3_smul, cross3_self, smul_zero, zero_add, cross3_smul]
  tfae_have 4 → 2 := by
    intro h4
    rw [hcond2_iff]
    have hcross_id : ∀ ξ : ℝ,
        cross3 (quadPatch_dxi P ξ 0) (quadPatch_deta P ξ 0) =
          (2 * ((1 - ξ) * γ₀ + ξ * γ₁)) • cross3 (quadPatch_dxi P ξ 0) n +
          (4 * ((1 - ξ) ^ 2 * α₁ + (1 - ξ) * ξ * (β₁ - α₀) - ξ ^ 2 * β₀)) • n := by
      intro ξ
      rw [hp_dxi, hp_deta]
      simp only [cross3_add_left, cross3_add_right, smul_cross3, cross3_smul, cross3_self,
        smul_zero, add_zero, zero_add]
      rw [cross3_anticomm u₁ u₀, hn]
      module
    have horth : ∀ ξ : ℝ, ⟪cross3 (quadPatch_dxi P ξ 0) n, n⟫ = 0 := fun ξ ↦
      (real_inner_comm _ _).trans (inner_cross3_self_right _ _)
    have hpoly : ∀ ξ ∈ Set.Icc (0 : ℝ) 1,
        (1 - ξ) ^ 2 * α₁ + (1 - ξ) * ξ * (β₁ - α₀) - ξ ^ 2 * β₀ = 0 := by
      intro ξ hξ
      rcases h4 ξ hξ with ⟨lam, _, heq⟩
      rw [hcross_id] at heq
      have hdot := congrArg (fun v ↦ ⟪v, n⟫) heq
      simp only [inner_add_left, inner_smul_left, horth, mul_zero, zero_add,
        RCLike.conj_to_real, real_inner_self_eq_norm_sq] at hdot
      have hzero : 4 * ((1 - ξ) ^ 2 * α₁ + (1 - ξ) * ξ * (β₁ - α₀) - ξ ^ 2 * β₀) = 0 := by
        rcases mul_eq_zero.mp hdot with h0 | hn0
        · exact h0
        · exact absurd hn0 hn2
      linarith
    have p0 := hpoly 0 (by norm_num)
    have p1 := hpoly 1 (by norm_num)
    have p12 := hpoly (1 / 2) (by norm_num)
    norm_num at p0 p1 p12
    refine ⟨p0, p1, by linarith⟩
  tfae_finish

/-- Bisector-symmetric specialization following Theorem 2.1: if `P` is symmetric with respect to
the perpendicular bisector plane of `P_{0,0,2}` and `P_{2,0,0}`, then
`\mathcal{P}_{\Pi}(v_{00}) = \alpha u_0` implies `\mathcal{P}_{\Pi}(v_{10}) = (1 - \alpha) u_1`,
and $G^1$ continuity holds if and only if `\alpha = 1/2`, equivalently
`(v_{00} - \frac{1}{2} u_0) \times (u_0 \times u_1) = 0`. -/
theorem symmetric_patch_G1_iff
    (P Q : ℕ × ℕ × ℕ → Vec3)
    (hnoncol : cross3 (P (1, 0, 1) - P (0, 0, 2)) (P (2, 0, 0) - P (1, 0, 1)) ≠ 0)
    (hhalf01 :
      0 < ⟪P (0, 1, 1) - P (0, 0, 2),
            cross3 (P (1, 0, 1) - P (0, 0, 2)) (P (2, 0, 0) - P (1, 0, 1))⟫ *
          ⟪P (1, 1, 0) - P (1, 0, 1),
            cross3 (P (1, 0, 1) - P (0, 0, 2)) (P (2, 0, 0) - P (1, 0, 1))⟫)
    (hmirror : ∀ i j k : ℕ, i + j + k = 2 →
      Q (i, j, k) = reflectPlane (P (0, 0, 2))
        (P (1, 0, 1) - P (0, 0, 2)) (P (2, 0, 0) - P (1, 0, 1)) (P (i, j, k)))
    (hsym_mid : P (1, 0, 1) - P (0, 0, 2) =
      reflectPlane (P (1, 0, 1))
        (cross3 (P (2, 0, 0) - P (0, 0, 2))
          (cross3 (P (1, 0, 1) - P (0, 0, 2)) (P (2, 0, 0) - P (1, 0, 1))))
        (cross3 (P (1, 0, 1) - P (0, 0, 2)) (P (2, 0, 0) - P (1, 0, 1)))
        (P (1, 0, 1)) -
      reflectPlane (P (1, 0, 1))
        (cross3 (P (2, 0, 0) - P (0, 0, 2))
          (cross3 (P (1, 0, 1) - P (0, 0, 2)) (P (2, 0, 0) - P (1, 0, 1))))
        (cross3 (P (1, 0, 1) - P (0, 0, 2)) (P (2, 0, 0) - P (1, 0, 1)))
        (P (2, 0, 0)))
    (hsym_leg : P (1, 1, 0) - P (2, 0, 0) =
      reflectPlane (P (1, 0, 1))
        (cross3 (P (2, 0, 0) - P (0, 0, 2))
          (cross3 (P (1, 0, 1) - P (0, 0, 2)) (P (2, 0, 0) - P (1, 0, 1))))
        (cross3 (P (1, 0, 1) - P (0, 0, 2)) (P (2, 0, 0) - P (1, 0, 1)))
        (P (0, 1, 1)) -
      reflectPlane (P (1, 0, 1))
        (cross3 (P (2, 0, 0) - P (0, 0, 2))
          (cross3 (P (1, 0, 1) - P (0, 0, 2)) (P (2, 0, 0) - P (1, 0, 1))))
        (cross3 (P (1, 0, 1) - P (0, 0, 2)) (P (2, 0, 0) - P (1, 0, 1)))
        (P (0, 0, 2))) :
    IsG1ContinuousAlongEtaZero P Q ↔
      cross3 ((P (0, 1, 1) - P (0, 0, 2)) -
        (1 / 2 : ℝ) • (P (1, 0, 1) - P (0, 0, 2)))
        (cross3 (P (1, 0, 1) - P (0, 0, 2)) (P (2, 0, 0) - P (1, 0, 1))) = 0 := by
  have htfae := characterisation_mirror_G1_G2 P Q hnoncol hhalf01 hmirror
  have h12 : IsG1ContinuousAlongEtaZero P Q ↔
      ∃ α : ℝ,
        orthProjPlane (P (1, 0, 1) - P (0, 0, 2)) (P (2, 0, 0) - P (1, 0, 1))
          (P (0, 1, 1) - P (0, 0, 2)) = α • (P (1, 0, 1) - P (0, 0, 2)) ∧
        orthProjPlane (P (1, 0, 1) - P (0, 0, 2)) (P (2, 0, 0) - P (1, 0, 1))
          (P (1, 1, 0) - P (1, 0, 1)) = α • (P (2, 0, 0) - P (1, 0, 1)) :=
    htfae.out 1 2
  rw [h12]
  have hrefl_vec : ∀ (h₁ n X Y : Vec3),
      reflectPlane (P (1, 0, 1)) h₁ n X - reflectPlane (P (1, 0, 1)) h₁ n Y =
        2 • orthProjPlane h₁ n (X - Y) - (X - Y) := fun h₁ n X Y ↦
    reflectPlane_sub (P (1, 0, 1)) h₁ n X Y
  rw [hrefl_vec] at hsym_mid hsym_leg
  have hsub_mid : P (1, 0, 1) - P (2, 0, 0) = -(P (2, 0, 0) - P (1, 0, 1)) := by abel
  have hsub_leg : P (1, 1, 0) - P (2, 0, 0) =
      (P (1, 1, 0) - P (1, 0, 1)) - (P (2, 0, 0) - P (1, 0, 1)) := by abel
  rw [hsub_mid] at hsym_mid
  rw [hsub_leg] at hsym_leg
  generalize hu₀ : P (1, 0, 1) - P (0, 0, 2) = u₀ at hnoncol hsym_mid hsym_leg ⊢
  generalize hu₁ : P (2, 0, 0) - P (1, 0, 1) = u₁ at hnoncol hsym_mid hsym_leg ⊢
  generalize hv₀₀ : P (0, 1, 1) - P (0, 0, 2) = v₀₀ at hsym_leg ⊢
  generalize hv₁₀ : P (1, 1, 0) - P (1, 0, 1) = v₁₀ at hsym_leg ⊢
  generalize hn : cross3 u₀ u₁ = n at hnoncol hsym_mid hsym_leg ⊢
  have hnoncol' : cross3 u₀ u₁ ≠ 0 := hn.symm ▸ hnoncol
  generalize hh₁ : cross3 (P (2, 0, 0) - P (0, 0, 2)) n = h₁ at hsym_mid hsym_leg ⊢
  have hn2 : ‖n‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hnoncol)
  have hsym_u : u₀ = -(2 • orthProjPlane h₁ n u₁ - u₁) := by
    have h1 := hsym_mid
    have hneg : -u₁ = (-1 : ℝ) • u₁ := by simp
    rw [hneg, orthProjPlane_smul, neg_one_smul, neg_one_smul] at h1
    calc
      u₀ = 2 • (-orthProjPlane h₁ n u₁) - -u₁ := h1
      _ = -(2 • orthProjPlane h₁ n u₁ - u₁) := by module
  have hlin0 : ∀ b₀ b₁ g₀ : ℝ,
      b₀ • u₀ + b₁ • u₁ + g₀ • cross3 u₀ u₁ = 0 → b₀ = 0 ∧ b₁ = 0 ∧ g₀ = 0 := by
    intro b₀ b₁ g₀ hcomb
    rcases existsUnique_basis_coords hnoncol' 0 with ⟨_, _, huniq0⟩
    have hc1 := huniq0 (b₀, b₁, g₀) (by dsimp only; exact hcomb.symm)
    have hc2 := huniq0 (0, 0, 0) (by simp)
    have heq := hc1.trans hc2.symm
    exact ⟨congrArg Prod.fst heq, congrArg (fun p ↦ p.2.1) heq, congrArg (fun p ↦ p.2.2) heq⟩
  have horth_bisect : ∀ α : ℝ,
      orthProjPlane u₀ u₁ v₀₀ = α • u₀ →
        orthProjPlane u₀ u₁ v₁₀ = (1 - α) • u₁ := by
    intro α hα
    rcases existsUnique_basis_coords hnoncol' v₀₀ with ⟨⟨a₀, a₁, g⟩, hv₀₀_eq, _⟩
    have hp0 : orthProjPlane u₀ u₁ v₀₀ = a₀ • u₀ + a₁ • u₁ := by
      rw [hv₀₀_eq, orthProjPlane_basis_combo]
    have hdiff0 : (a₀ - α) • u₀ + a₁ • u₁ + (0 : ℝ) • cross3 u₀ u₁ = 0 := by
      have : a₀ • u₀ + a₁ • u₁ = α • u₀ := hp0.symm.trans hα
      calc
        (a₀ - α) • u₀ + a₁ • u₁ + (0 : ℝ) • cross3 u₀ u₁ =
            (a₀ • u₀ + a₁ • u₁) - α • u₀ := by module
        _ = α • u₀ - α • u₀ := by rw [this]
        _ = 0 := sub_self _
    rcases hlin0 (a₀ - α) a₁ 0 hdiff0 with ⟨ha₀', ha₁, _⟩
    have ha₀ : a₀ = α := sub_eq_zero.mp ha₀'
    have hv₀₀_simp : v₀₀ = α • u₀ + g • n := by
      rw [hv₀₀_eq, ha₀, ha₁, hn]; simp
    have hrefl_n : 2 • orthProjPlane h₁ n n - n = n := by
      rw [orthProjPlane_u₁, two_smul]; abel
    have hrefl_u₀ : 2 • orthProjPlane h₁ n u₀ - u₀ = -u₁ := by
      have hinv : ∀ w : Vec3,
          2 • orthProjPlane h₁ n (2 • orthProjPlane h₁ n w - w) -
            (2 • orthProjPlane h₁ n w - w) = w := by
        intro w
        by_cases hhn : cross3 h₁ n = 0
        · simp [orthProjPlane, hhn]; module
        · have hhn2 : ‖cross3 h₁ n‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hhn)
          have hdot : ⟪cross3 h₁ n, cross3 h₁ n⟫ = ‖cross3 h₁ n‖ ^ 2 :=
            real_inner_self_eq_norm_sq _
          simp only [orthProjPlane, two_smul, inner_add_left, inner_sub_left,
            inner_smul_left, RCLike.conj_to_real]
          rw [hdot, div_mul_cancel₀ _ hhn2]
          module
      have hneg_u0 : 2 • orthProjPlane h₁ n u₁ - u₁ = -u₀ := by
        rw [hsym_u, neg_neg]
      have hu1_eq : u₁ = 2 • orthProjPlane h₁ n (-u₀) - (-u₀) := by
        have h := (hinv u₁).symm
        rwa [hneg_u0] at h
      calc
        2 • orthProjPlane h₁ n u₀ - u₀ =
            -(2 • orthProjPlane h₁ n (-u₀) - (-u₀)) := by
          have : u₀ = (-1 : ℝ) • (-u₀) := by simp
          conv_lhs => rw [this, orthProjPlane_smul, neg_one_smul]
          module
        _ = -u₁ := by rw [← hu1_eq]
    have hv₁₀_eq : v₁₀ = (1 - α) • u₁ + g • n := by
      have hstep : v₁₀ - u₁ = α • (2 • orthProjPlane h₁ n u₀ - u₀) +
          g • (2 • orthProjPlane h₁ n n - n) := by
        rw [hsym_leg, hv₀₀_simp, orthProjPlane_add, orthProjPlane_smul, orthProjPlane_smul]
        module
      rw [hrefl_u₀, hrefl_n] at hstep
      calc
        v₁₀ = (v₁₀ - u₁) + u₁ := (sub_add_cancel v₁₀ u₁).symm
        _ = (α • (-u₁) + g • n) + u₁ := by rw [hstep]
        _ = (1 - α) • u₁ + g • n := by module
    rw [hv₁₀_eq, ← hn]
    conv_lhs =>
      rw [← zero_add ((1 - α) • u₁ + g • cross3 u₀ u₁), ← zero_smul ℝ u₀, ← add_assoc]
    rw [orthProjPlane_basis_combo]
    module
  constructor
  · rintro ⟨α, h0, h1⟩
    have h1' := horth_bisect α h0
    have hdiff : (α - (1 - α)) • u₁ = 0 := by
      rw [sub_smul, ← h1, ← h1', sub_self]
    have hu₁_ne : u₁ ≠ 0 := by
      intro hu10
      apply hnoncol
      rw [← hn, hu10]
      exact vec3_ext (by simp) (by simp) (by simp)
    rcases smul_eq_zero.mp hdiff with hα_eq | hu10
    · have hα_half : α = 1 / 2 := by linarith
      rcases existsUnique_basis_coords hnoncol' v₀₀ with ⟨⟨a₀, a₁, g⟩, hv₀₀_eq, _⟩
      have hp0 : orthProjPlane u₀ u₁ v₀₀ = a₀ • u₀ + a₁ • u₁ := by
        rw [hv₀₀_eq, orthProjPlane_basis_combo]
      have hdiff0 : (a₀ - 1 / 2) • u₀ + a₁ • u₁ + (0 : ℝ) • cross3 u₀ u₁ = 0 := by
        have : a₀ • u₀ + a₁ • u₁ = (1 / 2 : ℝ) • u₀ := by rw [← hp0, h0, hα_half]
        calc
          (a₀ - 1 / 2) • u₀ + a₁ • u₁ + (0 : ℝ) • cross3 u₀ u₁ =
              (a₀ • u₀ + a₁ • u₁) - (1 / 2 : ℝ) • u₀ := by module
          _ = (1 / 2 : ℝ) • u₀ - (1 / 2 : ℝ) • u₀ := by rw [this]
          _ = 0 := sub_self _
      rcases hlin0 (a₀ - 1 / 2) a₁ 0 hdiff0 with ⟨ha₀', ha₁, _⟩
      have ha₀ : a₀ = 1 / 2 := sub_eq_zero.mp ha₀'
      have hv_sub : v₀₀ - (1 / 2 : ℝ) • u₀ = g • n := by
        rw [hv₀₀_eq, ha₀, ha₁, hn]; simp
      rw [hv_sub, smul_cross3, ← hn, cross3_self, smul_zero]
    · exact absurd hu10 hu₁_ne
  · intro hcross
    rcases existsUnique_basis_coords hnoncol' v₀₀ with ⟨⟨a₀, a₁, g⟩, hv₀₀_eq, _⟩
    have hsub : v₀₀ - (1 / 2 : ℝ) • u₀ = (a₀ - 1 / 2) • u₀ + a₁ • u₁ + g • n := by
      rw [hv₀₀_eq, hn]; module
    have hcross' : cross3 ((a₀ - 1 / 2) • u₀ + a₁ • u₁ + g • n) n = 0 := by
      rw [← hsub]; exact hcross
    rw [cross3_add_left, cross3_add_left, smul_cross3, smul_cross3, smul_cross3, cross3_self,
      smul_zero, add_zero] at hcross'
    have hdot0 : ⟪(a₀ - 1 / 2) • cross3 u₀ n + a₁ • cross3 u₁ n, u₀⟫ = 0 := by
      rw [hcross', inner_zero_left]
    have hdot1 : ⟪(a₀ - 1 / 2) • cross3 u₀ n + a₁ • cross3 u₁ n, u₁⟫ = 0 := by
      rw [hcross', inner_zero_left]
    have hd0 : ⟪(a₀ - 1 / 2) • cross3 u₀ n + a₁ • cross3 u₁ n, u₀⟫ = a₁ * ‖n‖ ^ 2 := by
      subst hn
      rw [inner_add_left, inner_smul_left, inner_smul_left, cross3_cross3, cross3_cross3,
        inner_sub_left, inner_smul_left, inner_smul_left, inner_sub_left, inner_smul_left,
        inner_smul_left]
      simp only [RCLike.conj_to_real, real_inner_self_eq_norm_sq]
      rw [norm_sq_cross3, real_inner_comm u₁ u₀]
      ring
    have hd1 : ⟪(a₀ - 1 / 2) • cross3 u₀ n + a₁ • cross3 u₁ n, u₁⟫ =
        -(a₀ - 1 / 2) * ‖n‖ ^ 2 := by
      subst hn
      rw [inner_add_left, inner_smul_left, inner_smul_left, cross3_cross3, cross3_cross3,
        inner_sub_left, inner_smul_left, inner_smul_left, inner_sub_left, inner_smul_left,
        inner_smul_left]
      simp only [RCLike.conj_to_real, real_inner_self_eq_norm_sq]
      rw [norm_sq_cross3, real_inner_comm u₁ u₀]
      ring
    have ha₁ : a₁ = 0 := by
      have : a₁ * ‖n‖ ^ 2 = 0 := hd0.symm.trans hdot0
      rcases mul_eq_zero.mp this with h0 | hn0
      · exact h0
      · exact absurd hn0 hn2
    have ha₀ : a₀ = 1 / 2 := by
      have : -(a₀ - 1 / 2) * ‖n‖ ^ 2 = 0 := hd1.symm.trans hdot1
      rcases mul_eq_zero.mp this with h0 | hn0
      · linarith
      · exact absurd hn0 hn2
    have hp0 : orthProjPlane u₀ u₁ v₀₀ = (1 / 2 : ℝ) • u₀ := by
      rw [hv₀₀_eq, ha₀, ha₁, orthProjPlane_basis_combo, zero_smul, add_zero]
    refine ⟨1 / 2, hp0, ?_⟩
    have hhalf_eq : (1 - (1 / 2 : ℝ)) • u₁ = (1 / 2 : ℝ) • u₁ := by norm_num
    rw [← hhalf_eq]
    exact horth_bisect (1 / 2) hp0

/-- Non-degenerate intended-domain witness for Theorem 2.1 (`characterisation_mirror_G1_G2`):
two non-planar quadratic triangular Bézier patches `P, Q` symmetric across the `yz`-plane
`\Pi = \{x = 0\}` satisfying all hypotheses and all four equivalent $G^1$/$G^2$ conditions. -/
theorem exists_nondegenerate_mirror_G1_G2_witness :
    ∃ P Q : ℕ × ℕ × ℕ → Vec3,
      cross3 (P (1, 0, 1) - P (0, 0, 2)) (P (2, 0, 0) - P (1, 0, 1)) ≠ 0 ∧
      0 < ⟪P (0, 1, 1) - P (0, 0, 2),
            cross3 (P (1, 0, 1) - P (0, 0, 2)) (P (2, 0, 0) - P (1, 0, 1))⟫ *
          ⟪P (1, 1, 0) - P (1, 0, 1),
            cross3 (P (1, 0, 1) - P (0, 0, 2)) (P (2, 0, 0) - P (1, 0, 1))⟫ ∧
      0 < ⟪P (0, 1, 1) - P (0, 0, 2),
            cross3 (P (1, 0, 1) - P (0, 0, 2)) (P (2, 0, 0) - P (1, 0, 1))⟫ *
          ⟪P (0, 2, 0) - P (0, 0, 2),
            cross3 (P (1, 0, 1) - P (0, 0, 2)) (P (2, 0, 0) - P (1, 0, 1))⟫ ∧
      IsG1ContinuousAlongEtaZero P Q ∧
      IsG2ContinuousAlongEtaZero P Q := by
  let P : ℕ × ℕ × ℕ → Vec3 := fun idx ↦
    match idx with
    | (0, 0, 2) => vec3 0 0 0
    | (1, 0, 1) => vec3 0 1 0
    | (2, 0, 0) => vec3 0 2 1
    | (0, 1, 1) => vec3 1 (1 / 2) 0
    | (1, 1, 0) => vec3 1 (3 / 2) (1 / 2)
    | (0, 2, 0) => vec3 2 1 0
    | _ => 0
  let u₀ := P (1, 0, 1) - P (0, 0, 2)
  let u₁ := P (2, 0, 0) - P (1, 0, 1)
  let Q : ℕ × ℕ × ℕ → Vec3 := fun idx ↦ reflectPlane (P (0, 0, 2)) u₀ u₁ (P idx)
  have hu₀ : u₀ = vec3 0 1 0 := by simp [u₀, P]
  have hu₁ : u₁ = vec3 0 1 1 := by simp [u₁, P]; norm_num
  have hn : cross3 u₀ u₁ = vec3 1 0 0 := by
    rw [hu₀, hu₁, cross3_vec3]; norm_num
  have hnoncol : cross3 u₀ u₁ ≠ 0 := by
    rw [hn]
    intro h0
    have h0' := congrArg (fun v : Vec3 ↦ v 0) h0
    simp at h0'
  have hv₀₀ : P (0, 1, 1) - P (0, 0, 2) = vec3 1 (1 / 2) 0 := by simp [P]
  have hv₁₀ : P (1, 1, 0) - P (1, 0, 1) = vec3 1 (1 / 2) (1 / 2) := by
    simp [P]; norm_num
  have hv₂₀ : P (0, 2, 0) - P (0, 0, 2) = vec3 2 1 0 := by simp [P]
  have hh01 : 0 < ⟪P (0, 1, 1) - P (0, 0, 2), cross3 u₀ u₁⟫ *
      ⟪P (1, 1, 0) - P (1, 0, 1), cross3 u₀ u₁⟫ := by
    rw [hv₀₀, hv₁₀, hn]; simp
  have hh2 : 0 < ⟪P (0, 1, 1) - P (0, 0, 2), cross3 u₀ u₁⟫ *
      ⟪P (0, 2, 0) - P (0, 0, 2), cross3 u₀ u₁⟫ := by
    rw [hv₀₀, hv₂₀, hn]; simp
  have htfae := characterisation_mirror_G1_G2 P Q hnoncol hh01 (fun _ _ _ _ ↦ rfl)
  have hcond2 : ∃ α : ℝ,
      orthProjPlane u₀ u₁ (P (0, 1, 1) - P (0, 0, 2)) = α • u₀ ∧
      orthProjPlane u₀ u₁ (P (1, 1, 0) - P (1, 0, 1)) = α • u₁ := by
    refine ⟨1 / 2, ?_, ?_⟩
    · rw [orthProjPlane_def, hn, hv₀₀, hu₀]
      simp [norm_sq_eq_coord]
    · rw [orthProjPlane_def, hn, hv₁₀, hu₁]
      simp [norm_sq_eq_coord]
  exact ⟨P, Q, hnoncol, hh01, hh2, (htfae.out 2 1).mp hcond2, (htfae.out 2 3).mp hcond2⟩

end Papers.arxiv_2606_25697
