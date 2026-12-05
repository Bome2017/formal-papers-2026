module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael López,
   "Circles-foliated stationary surfaces of the Dirichlet energy", arXiv:2605.11646,
   https://arxiv.org/abs/2605.11646. Original paper copyright © 2026 Rafael López, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import PaperLib.Geometry.DifferentialGeometry.ParametricSurface.MeanCurvature

import TauCeti.Geometry.Euclidean.Angle.Unoriented.CrossProduct

/-!
# Euclidean 3D Axis Rotations and Surfaces of Revolution

Extrinsic Euclidean 3D rotations about an affine axis (`rotateAroundAxis`), rotational symmetry
(`IsSurfaceOfRevolutionAround`), vertical axis parallelism (`IsAxisParallelToZ`), and elementary
orthonormal cross-product identities in `EuclideanSpace ℝ (Fin 3)`.

## Main declarations

- `rotateAroundAxis`, `rotateAroundAxis_def`, `rotateAroundAxis_zero`,
  `rotateAroundAxis_axisPoint`, `inner_rotateAroundAxis_sub_dir`,
  `norm_rotateAroundAxis_sub_axisPoint`, `rotateAroundAxis_add`,
  `rotateAroundAxis_zero_single_two`.
- `IsSurfaceOfRevolutionAround`, `isSurfaceOfRevolutionAround_def`,
  `isSurfaceOfRevolutionAround_iff`.
- `IsAxisParallelToZ`, `isAxisParallelToZ_def`, `isAxisParallelToZ_iff`,
  `isAxisParallelToZ_iff_coords`.
- `norm_sq_smul_add_smul_orthonormal`, `norm_cos_smul_add_sin_smul_eq_one`,
  `cross_orthonormal_ofLp`.

## Source correspondence

Corresponds to `arXiv:2605.11646`, Section 1: surfaces of revolution and
vertical axis parallelism in Theorems 1.2, 1.6, and Corollary 1.4.
-/

public section

namespace Papers.arxiv_2605_11646

open Matrix ParametricSurface WithLp
open scoped Matrix RealInnerProductSpace

noncomputable section

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

private lemma ofLp_dot_eq_inner (u w : ℝ³) : ofLp u ⬝ᵥ ofLp w = inner ℝ w u := by
  simp [EuclideanSpace.inner_eq_star_dotProduct]

private lemma ofLp_dot_self {v : ℝ³} (hv : ‖v‖ = 1) : ofLp v ⬝ᵥ ofLp v = 1 := by
  rw [ofLp_dot_eq_inner, real_inner_self_eq_norm_sq, hv, one_pow]

private lemma cross_self_cross_of_norm_eq_one {v : ℝ³} (hv : ‖v‖ = 1) (u : ℝ³) :
    toLp 2 (ofLp v ⨯₃ (ofLp v ⨯₃ ofLp u)) = -(u - inner ℝ u v • v) := by
  ext k
  have h := congrFun (cross_cross_eq_smul_sub_smul' (ofLp v) (ofLp v) (ofLp u)) k
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ofLp_dot_self hv, ofLp_dot_eq_inner] at h
  simp only [PiLp.neg_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  change (ofLp v ⨯₃ (ofLp v ⨯₃ ofLp u)) k = _
  linarith

private lemma norm_sq_cross_of_norm_eq_one {v : ℝ³} (hv : ‖v‖ = 1) (u : ℝ³) :
    ‖toLp 2 (ofLp v ⨯₃ ofLp u)‖ ^ 2 = ‖u - inner ℝ u v • v‖ ^ 2 := by
  have hvv : inner ℝ v v = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
  have h1 : ‖toLp 2 (ofLp v ⨯₃ ofLp u)‖ ^ 2 = ‖u‖ ^ 2 - inner ℝ u v ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      cross_dot_cross, ofLp_dot_self hv, ofLp_dot_eq_inner u u, ofLp_dot_eq_inner v u,
      ofLp_dot_eq_inner u v, real_inner_comm v u, real_inner_self_eq_norm_sq]
    ring
  have h2 : ‖u - inner ℝ u v • v‖ ^ 2 = ‖u‖ ^ 2 - inner ℝ u v ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm v u, hvv]
    rw [real_inner_self_eq_norm_sq]; ring
  exact h1.trans h2.symm

/-- Squared Euclidean norm of an orthonormal linear combination `α • u₁ + β • u₂`. -/
theorem norm_sq_smul_add_smul_orthonormal {u₁ u₂ : ℝ³} (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1)
    (h12 : inner ℝ u₁ u₂ = 0) (α β : ℝ) :
    ‖α • u₁ + β • u₂‖ ^ 2 = α ^ 2 + β ^ 2 := by
  have h21 : inner ℝ u₂ u₁ = 0 := by rw [real_inner_comm, h12]
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, h12, h21]
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu₁, hu₂]
  ring

/-- Unit norm of `Real.cos θ • u₁ + Real.sin θ • u₂` for orthonormal vectors `u₁, u₂ : ℝ³`. -/
theorem norm_cos_smul_add_sin_smul_eq_one {u₁ u₂ : ℝ³} (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1)
    (h12 : inner ℝ u₁ u₂ = 0) (θ : ℝ) :
    ‖Real.cos θ • u₁ + Real.sin θ • u₂‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [norm_sq_smul_add_smul_orthonormal hu₁ hu₂ h12, Real.cos_sq_add_sin_sq, one_pow]

/-- Triple cross-product identities `(u₁ × u₂) × u₁ = u₂` and `(u₁ × u₂) × u₂ = -u₁` for
orthonormal vectors `u₁, u₂ : ℝ³`. -/
theorem cross_orthonormal_ofLp {u₁ u₂ : ℝ³} (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1)
    (h12 : inner ℝ u₁ u₂ = 0) :
    (ofLp u₁ ⨯₃ ofLp u₂) ⨯₃ ofLp u₁ = ofLp u₂ ∧
      (ofLp u₁ ⨯₃ ofLp u₂) ⨯₃ ofLp u₂ = -ofLp u₁ := by
  have hd11 := ofLp_dot_self hu₁
  have hd22 := ofLp_dot_self hu₂
  have hd21 : ofLp u₂ ⬝ᵥ ofLp u₁ = 0 := by rw [ofLp_dot_eq_inner, h12]
  have hd12 : ofLp u₁ ⬝ᵥ ofLp u₂ = 0 := by rw [dotProduct_comm, hd21]
  exact ⟨by rw [cross_cross_eq_smul_sub_smul, hd11, hd21, one_smul, zero_smul, sub_zero],
    by rw [cross_cross_eq_smul_sub_smul, hd12, hd22, zero_smul, one_smul, zero_sub]⟩

/-- **Rodrigues rotation around an affine axis in `ℝ³`.** Rotates `x : ℝ³` by angle `ψ : ℝ` around
the affine line through `p₀ : ℝ³` directed by unit vector `v : ℝ³`. -/
noncomputable def rotateAroundAxis (p₀ v : ℝ³) (ψ : ℝ) (x : ℝ³) : ℝ³ :=
  p₀ + inner ℝ (x - p₀) v • v +
    Real.cos ψ • (x - p₀ - inner ℝ (x - p₀) v • v) +
    Real.sin ψ • toLp 2 (ofLp v ⨯₃ ofLp (x - p₀))

/-- Defining formula for `rotateAroundAxis`. -/
theorem rotateAroundAxis_def (p₀ v : ℝ³) (ψ : ℝ) (x : ℝ³) :
    rotateAroundAxis p₀ v ψ x = p₀ + inner ℝ (x - p₀) v • v +
      Real.cos ψ • (x - p₀ - inner ℝ (x - p₀) v • v) +
      Real.sin ψ • toLp 2 (ofLp v ⨯₃ ofLp (x - p₀)) := by rfl

@[simp] theorem rotateAroundAxis_zero (p₀ v x : ℝ³) : rotateAroundAxis p₀ v 0 x = x := by
  simp [rotateAroundAxis_def]

@[simp] theorem rotateAroundAxis_axisPoint (p₀ v : ℝ³) (ψ : ℝ) :
    rotateAroundAxis p₀ v ψ p₀ = p₀ := by simp [rotateAroundAxis_def]

/-- Rotating around a unit axis vector `v` preserves the signed axial coordinate `⟪x - p₀, v⟫`. -/
theorem inner_rotateAroundAxis_sub_dir {v : ℝ³} (hv : ‖v‖ = 1) (p₀ : ℝ³) (ψ : ℝ) (x : ℝ³) :
    inner ℝ (rotateAroundAxis p₀ v ψ x - p₀) v = inner ℝ (x - p₀) v := by
  have hvv : inner ℝ v v = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
  have hcv : inner ℝ (toLp 2 (ofLp v ⨯₃ ofLp (x - p₀))) v = 0 := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dot_self_cross]
  have hdiff : rotateAroundAxis p₀ v ψ x - p₀ = inner ℝ (x - p₀) v • v +
      Real.cos ψ • (x - p₀ - inner ℝ (x - p₀) v • v) +
      Real.sin ψ • toLp 2 (ofLp v ⨯₃ ofLp (x - p₀)) := by rw [rotateAroundAxis_def]; abel
  rw [hdiff]
  simp only [inner_add_left, inner_sub_left, real_inner_smul_left, hvv, hcv]
  ring

/-- Rotating around a unit axis vector `v` preserves Euclidean distance to `p₀`. -/
theorem norm_rotateAroundAxis_sub_axisPoint {v : ℝ³} (hv : ‖v‖ = 1) (p₀ : ℝ³) (ψ : ℝ) (x : ℝ³) :
    ‖rotateAroundAxis p₀ v ψ x - p₀‖ = ‖x - p₀‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  let u := x - p₀
  let a := inner ℝ u v • v
  let b := u - a
  let c : ℝ³ := toLp 2 (ofLp v ⨯₃ ofLp u)
  have hvv : inner ℝ v v = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
  have hab : inner ℝ a b = 0 := by
    dsimp [a, b]
    rw [inner_sub_right, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm v u, hvv]; ring
  have hac : inner ℝ a c = 0 := by
    dsimp [a, c]; rw [real_inner_smul_left]
    have hvc : inner ℝ v (toLp 2 (ofLp v ⨯₃ ofLp u)) = 0 := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, dot_self_cross]
    rw [hvc, mul_zero]
  have hbc : inner ℝ b c = 0 := by
    dsimp [b]; rw [inner_sub_left, hac]
    have huc : inner ℝ u c = 0 := by
      dsimp [c]; simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, dot_cross_self]
    rw [huc, sub_zero]
  have hcsq : ‖c‖ ^ 2 = ‖b‖ ^ 2 := norm_sq_cross_of_norm_eq_one hv u
  have hdiff : rotateAroundAxis p₀ v ψ x - p₀ = a + Real.cos ψ • b + Real.sin ψ • c := by
    dsimp [a, b, c, u]; rw [rotateAroundAxis_def]; abel
  have hu_eq : x - p₀ = a + b := (add_sub_cancel a u).symm
  have hba : inner ℝ b a = 0 := by rw [real_inner_comm, hab]
  have hca' : inner ℝ c a = 0 := by rw [real_inner_comm, hac]
  have hcb' : inner ℝ c b = 0 := by rw [real_inner_comm, hbc]
  rw [hdiff, hu_eq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    hab, hac, hbc, hba, hca', hcb']
  rw [real_inner_self_eq_norm_sq a, real_inner_self_eq_norm_sq b, real_inner_self_eq_norm_sq c,
    hcsq]
  linear_combination ‖b‖ ^ 2 * Real.cos_sq_add_sin_sq ψ

/-- **Group law for `rotateAroundAxis`.** Successive rotations by angles `ψ₂` and `ψ₁` around the
same unit axis `(p₀, v)` compose to rotation by `ψ₁ + ψ₂`. -/
theorem rotateAroundAxis_add {v : ℝ³} (hv : ‖v‖ = 1) (p₀ : ℝ³) (ψ₁ ψ₂ : ℝ) (x : ℝ³) :
    rotateAroundAxis p₀ v ψ₁ (rotateAroundAxis p₀ v ψ₂ x) =
      rotateAroundAxis p₀ v (ψ₁ + ψ₂) x := by
  let u := x - p₀
  let a := inner ℝ u v • v
  let b := u - a
  let c : ℝ³ := toLp 2 (ofLp v ⨯₃ ofLp u)
  have hinner : inner ℝ (rotateAroundAxis p₀ v ψ₂ x - p₀) v = inner ℝ u v :=
    inner_rotateAroundAxis_sub_dir hv p₀ ψ₂ x
  have hsub₂ : rotateAroundAxis p₀ v ψ₂ x - p₀ = a + Real.cos ψ₂ • b + Real.sin ψ₂ • c := by
    dsimp [a, b, c, u]; rw [rotateAroundAxis_def]; abel
  have hperp₂ : rotateAroundAxis p₀ v ψ₂ x - p₀ -
      inner ℝ (rotateAroundAxis p₀ v ψ₂ x - p₀) v • v = Real.cos ψ₂ • b + Real.sin ψ₂ • c := by
    rw [hinner, show inner ℝ u v • v = a from rfl, hsub₂]; abel
  have hca : ofLp v ⨯₃ ofLp a = 0 := by dsimp [a]; rw [map_smul, cross_self, smul_zero]
  have hcb : ofLp v ⨯₃ ofLp b = ofLp c := by dsimp [b, c]; rw [map_sub, hca, sub_zero]
  have hcc : ofLp v ⨯₃ ofLp c = -ofLp b := congrArg ofLp (cross_self_cross_of_norm_eq_one hv u)
  have hcross₂ : toLp 2 (ofLp v ⨯₃ ofLp (rotateAroundAxis p₀ v ψ₂ x - p₀)) =
      Real.cos ψ₂ • c - Real.sin ψ₂ • b := by
    ext k
    rw [hsub₂]
    simp only [ofLp_add, ofLp_smul, map_add, map_smul, hca, hcb, hcc, Pi.add_apply,
      Pi.smul_apply, Pi.neg_apply, Pi.zero_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [rotateAroundAxis_def, hperp₂, hinner, show inner ℝ u v • v = a from rfl, hcross₂,
    rotateAroundAxis_def, Real.cos_add, Real.sin_add]
  dsimp [a, b, c, u]; ext k
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- Rotation around the vertical `z`-axis through the origin agrees with `rotationZ`. -/
theorem rotateAroundAxis_zero_single_two (ψ : ℝ) (x : ℝ³) :
    rotateAroundAxis 0 (EuclideanSpace.single 2 1) ψ x = rotationZ ψ x := by
  ext k; fin_cases k <;>
    simp [rotateAroundAxis_def, EuclideanSpace.inner_single_right, cross_apply] <;> ring

/-- A subset `S ⊆ ℝ³` is a **surface of revolution** around the axis through `p₀` with unit
direction `v` if `‖v‖ = 1` and `S` is invariant under `rotateAroundAxis p₀ v ψ` for all `ψ ∈ ℝ`. -/
def IsSurfaceOfRevolutionAround (S : Set ℝ³) (p₀ v : ℝ³) : Prop :=
  ‖v‖ = 1 ∧ ∀ ψ : ℝ, ∀ x ∈ S, rotateAroundAxis p₀ v ψ x ∈ S

/-- Defining formula for `IsSurfaceOfRevolutionAround`. -/
theorem isSurfaceOfRevolutionAround_def (S : Set ℝ³) (p₀ v : ℝ³) :
    IsSurfaceOfRevolutionAround S p₀ v =
      (‖v‖ = 1 ∧ ∀ ψ : ℝ, ∀ x ∈ S, rotateAroundAxis p₀ v ψ x ∈ S) := by rfl

@[simp, grind =] theorem isSurfaceOfRevolutionAround_iff (S : Set ℝ³) (p₀ v : ℝ³) :
    IsSurfaceOfRevolutionAround S p₀ v ↔
      ‖v‖ = 1 ∧ ∀ ψ : ℝ, ∀ x ∈ S, rotateAroundAxis p₀ v ψ x ∈ S := by rfl

/-- A vector `v : ℝ³` is a **unit direction parallel to the `z`-axis** if `v = ± e₂`. -/
def IsAxisParallelToZ (v : ℝ³) : Prop :=
  v = EuclideanSpace.single 2 1 ∨ v = -EuclideanSpace.single 2 1

/-- Defining formula for `IsAxisParallelToZ`. -/
theorem isAxisParallelToZ_def (v : ℝ³) :
    IsAxisParallelToZ v = (v = EuclideanSpace.single 2 1 ∨ v = -EuclideanSpace.single 2 1) := by rfl

@[simp, grind =] theorem isAxisParallelToZ_iff (v : ℝ³) :
    IsAxisParallelToZ v ↔ v = EuclideanSpace.single 2 1 ∨ v = -EuclideanSpace.single 2 1 := by rfl

/-- A unit vector `v : ℝ³` is parallel to the `z`-axis if and only if `v 0 = 0 ∧ v 1 = 0`. -/
theorem isAxisParallelToZ_iff_coords {v : ℝ³} (hv : ‖v‖ = 1) :
    IsAxisParallelToZ v ↔ v 0 = 0 ∧ v 1 = 0 := by
  refine ⟨?_, fun ⟨h0, h1⟩ ↦ ?_⟩
  · rintro (rfl | rfl) <;> simp
  · have hsq : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := by
      have h := EuclideanSpace.real_norm_sq_eq v
      rw [hv, one_pow, Fin.sum_univ_three] at h; exact h.symm
    rcases sq_eq_one_iff.mp (show v 2 ^ 2 = 1 by nlinarith) with h2 | h2
    · exact Or.inl (by ext i; fin_cases i <;> simp [h0, h1, h2])
    · exact Or.inr (by ext i; fin_cases i <;> simp [h0, h1, h2])

end

end Papers.arxiv_2605_11646

end
