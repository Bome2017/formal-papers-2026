module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jörg Schröder, Maximilian Vorwerk,
   "Canonical structure of the LLG equation for exponential updates in micromagnetism",
   arXiv:2601.16122v1, https://arxiv.org/abs/2601.16122. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_16122.Defs

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Canonical Structure of the Landau-Lifshitz-Gilbert Equation

Three-dimensional Euclidean vector, axial-matrix, infinitesimal-rotation, and differential
identities for the canonical skew-symmetric LLG formulation (`arXiv:2601.16122v1`, §§2, 4), under
standard Lean axioms:
$$\partial_t \bm{m} = -\gamma \, \bm{m} \times \bm{H}^{\mathrm{eff}}
  + \alpha \, \bm{m} \times \partial_t \bm{m}
  = \bm{W}(\bm{m}, \bm{H}^{\mathrm{eff}}) \bm{m}, \qquad
  \bm{W} = \beta \bigl(\bm{\Omega}_{[\bm{H}^{\mathrm{eff}}]}
    - \alpha \, \bm{\Omega}_{[\bm{H}^{\mathrm{eff}} \times \bm{m}]}\bigr)
  = \bm{\Omega}_{[\bm{w}]},$$
together with continuous norm conservation, damped alignment, and Brown's equilibrium
$\bm{m} \times \bm{H}^{\mathrm{eff}} = \bm{0}$.

## Main declarations

* Coordinate vector operations and cross-product identities on `EuclideanSpace ℝ (Fin 3)`:
  `eta_vec3`, `vec3_zero`, `vec3_add`, `vec3_sub`, `vec3_neg`, `smul_vec3`, `vec3_eq_iff`,
  `inner_vec3`, `norm_vec3_sq`, `norm_vec3`, `crossVec_eq_vec3`, `crossVec_self`,
  `crossVec_anticomm`, `neg_crossVec`, `inner_self_crossVec`, `inner_crossVec_self_left`,
  `inner_crossVec_self_right`, `inner_self_crossVec_right`, `inner_crossVec_cyclic`,
  `inner_crossVec_crossVec`, `norm_crossVec_sq_add_inner_sq`, `norm_crossVec_sq`,
  `crossVec_crossVec`, `crossVec_crossVec_left`, `jacobi_crossVec`,
  `crossVec_self_crossVec_of_norm_eq_one`, `inner_crossVec_crossVec_field`,
  `crossVec_crossVec_eq_proj_sub`, and `neg_crossVec_crossVec_of_norm_eq_one`.
* Saturation magnetic moment $\bm{M} = M_s \bm{m}$ and unit-sphere derivative orthogonality:
  `magneticMoment_zero_right`, `magneticMoment_zero_left`, `norm_magneticMoment`,
  `norm_magneticMoment_eq_abs`, `hasDerivAt_norm_sq`, `inner_deriv_eq_zero_of_norm_eq_one`,
  `hasDerivAt_norm_of_norm_eq_one`, and `crossVec_self_crossVec_deriv_of_norm_eq_one`.
* Skew-symmetric axial matrix $\bm{\Omega}_{[\bm{v}]}$, dyadic outer product
  $\bm{u} \otimes \bm{v}$, and infinitesimal rotation: `axialMatrix_def`,
  `axialMatrix_zero_zero`, `axialMatrix_zero_one`, `axialMatrix_zero_two`,
  `axialMatrix_one_zero`, `axialMatrix_one_one`, `axialMatrix_one_two`,
  `axialMatrix_two_zero`, `axialMatrix_two_one`, `axialMatrix_two_two`, `axialMatrix_diag`,
  `trace_axialMatrix`, `axialMatrix_zero`, `axialMatrix_add`, `axialMatrix_neg`,
  `axialMatrix_sub`, `axialMatrix_smul`, `axialMatrixLinear`, `axialMatrixLinear_def`,
  `axialMatrixLinear_apply`, `axialMatrix_injective`, `axialMatrix_eq_iff`,
  `axialMatrix_eq_zero_iff`, `transpose_axialMatrix`, `axialMatrix_mem_skewAdjoint`,
  `toEuclideanLin_apply_coord`, `inner_toEuclideanLin_left`, `toEuclideanLin_axialMatrix`,
  `inner_toEuclideanLin_of_transpose_eq_neg`, `inner_self_toEuclideanLin_of_transpose_eq_neg`,
  `outerMatrix_def`, `outerMatrix_apply`, `transpose_outerMatrix`, `trace_outerMatrix`,
  `toEuclideanLin_outerMatrix`, `outerMatrix_mul_outerMatrix`, `axialMatrix_mul_axialMatrix`,
  `axialMatrix_sq_eq_outer_sub_norm_sq`, `axialMatrix_crossVec_eq_commutator`,
  `axialMatrix_crossVec_eq_outer_sub`,
  `axialMatrix_crossVec_eq_two_smul_infinitesimalRotation_mul`,
  `axialMatrix_crossVec_explicit`, and `toEuclideanLin_axialMatrix_crossVec`.
* Semi-implicit, explicit, and canonical skew-symmetric LLG forms: `one_add_sq_mul_llgBeta`,
  `llgBeta_zero_damping`, `llgBeta_zero_gyro`, `llgBeta_pos`, `llgBeta_ne_zero`,
  `IsSemiImplicitLLG.inner_self_eq_zero`, `IsSemiImplicitLLG.substituted_eq`,
  `explicitLLGRHS_eq_llgBeta`, `explicitLLGRHS_eq_reordered`, `explicitLLGRHS_zero_damping`,
  `explicitLLGRHS_precession_damping_orth`, `isSemiImplicitLLG_iff_eq_explicitLLGRHS`,
  `canonicalLLGMatrix_eq_axialMatrix`, `canonicalLLGMatrix_one_zero`,
  `canonicalLLGMatrix_zero_two`, `canonicalLLGMatrix_two_one`,
  `canonicalLLGVector_eq_vec3_of_entries`, `canonicalLLGMatrix_explicit`,
  `transpose_canonicalLLGMatrix`, `canonicalLLGMatrix_mem_skewAdjoint`,
  `trace_canonicalLLGMatrix`, `canonicalLLGMatrix_zero_damping`,
  `canonicalLLGVector_zero_damping`, `toEuclideanLin_canonicalLLGMatrix_eq_explicitLLGRHS`,
  `toEuclideanLin_canonicalLLGMatrix_eq_crossVec`, and `isSemiImplicitLLG_iff_canonical`.
* Continuous trajectory norm conservation, damped alignment rate, Brown's equilibrium, and
  non-vacuity witness: `norm_eq_norm_zero_of_hasDerivAt_skew`,
  `norm_eq_norm_zero_of_hasDerivAt_canonicalLLG`, `norm_eq_one_of_hasDerivAt_canonicalLLG`,
  `norm_eq_one_of_hasDerivAt_semiImplicitLLG`, `hasDerivAt_semiImplicitLLG_iff_canonical`,
  `inner_toEuclideanLin_canonicalLLGMatrix_field`,
  `norm_toEuclideanLin_canonicalLLGMatrix_sq`, `toEuclideanLin_canonicalLLGMatrix_eq_zero_iff`,
  `isSemiImplicitLLG_zero_iff`, and `exists_damped_precession_state`.

## Source correspondence

* `sec_magnetic_field_equations.tex` (lines 14–137):
  - Magnetic moment $\bm{M} = M_s \bm{m}$ and unit-director constraint (lines 14–18, 45):
    `norm_magneticMoment`, `norm_magneticMoment_eq_abs`, `hasDerivAt_norm_sq`,
    `inner_deriv_eq_zero_of_norm_eq_one`, `hasDerivAt_norm_of_norm_eq_one`,
    `crossVec_self_crossVec_deriv_of_norm_eq_one`.
  - Semi-implicit LLG  and substituted form
    (lines 19–49): `IsSemiImplicitLLG.inner_self_eq_zero`, `IsSemiImplicitLLG.substituted_eq`,
    `crossVec_self_crossVec_of_norm_eq_one`.
  - Explicit LLG  and reordered form
    (lines 52–65): `one_add_sq_mul_llgBeta`, `explicitLLGRHS_eq_llgBeta`,
    `explicitLLGRHS_eq_reordered`, `isSemiImplicitLLG_iff_eq_explicitLLGRHS`,
    `inner_crossVec_crossVec_field`, `crossVec_crossVec_eq_proj_sub`,
    `neg_crossVec_crossVec_of_norm_eq_one`, `explicitLLGRHS_precession_damping_orth`.
  - Skew-symmetric axial matrix $\bm{\Omega}_{[\bm{H}]}$ and product identities (lines 67–99):
    `toEuclideanLin_axialMatrix`, `outerMatrix_mul_outerMatrix`, `axialMatrix_mul_axialMatrix`,
    `axialMatrix_sq_eq_outer_sub_norm_sq`, `axialMatrix_crossVec_eq_commutator`,
    `axialMatrix_crossVec_eq_outer_sub`,
    `axialMatrix_crossVec_eq_two_smul_infinitesimalRotation_mul`,
    `axialMatrix_crossVec_explicit`, `toEuclideanLin_axialMatrix_crossVec`.
  - Canonical LLG equation  and axial vector representation
     (lines 102–136): `canonicalLLGMatrix_eq_axialMatrix`,
    `canonicalLLGMatrix_one_zero`, `canonicalLLGMatrix_zero_two`, `canonicalLLGMatrix_two_one`,
    `canonicalLLGVector_eq_vec3_of_entries`, `canonicalLLGMatrix_explicit`,
    `toEuclideanLin_canonicalLLGMatrix_eq_explicitLLGRHS`,
    `toEuclideanLin_canonicalLLGMatrix_eq_crossVec`, `isSemiImplicitLLG_iff_canonical`,
    `norm_eq_one_of_hasDerivAt_canonicalLLG`, `hasDerivAt_semiImplicitLLG_iff_canonical`.
* `sec_examples.tex` (lines 140–141):
  - Damped precession alignment toward effective field and Brown's equilibrium equation
    $\bm{m} \times \bm{H}^{\mathrm{eff}} = \bm{0}$:
    `inner_toEuclideanLin_canonicalLLGMatrix_field`, `norm_toEuclideanLin_canonicalLLGMatrix_sq`,
    `toEuclideanLin_canonicalLLGMatrix_eq_zero_iff`, `isSemiImplicitLLG_zero_iff`,
    `exists_damped_precession_state`, `inner_crossVec_crossVec_field`,
    `crossVec_crossVec_eq_proj_sub`, `neg_crossVec_crossVec_of_norm_eq_one`,
    `explicitLLGRHS_precession_damping_orth`.
-/

public section

noncomputable section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2601_16122

/-! ### Three-Dimensional Euclidean Vectors and Cross Product -/

private lemma inner_eq_dotProduct (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, v⟫_ℝ = u.ofLp ⬝ᵥ v.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

/-- Reconstruction of a `EuclideanSpace ℝ (Fin 3)` vector from its coordinates via `vec3`. -/
@[simp, grind =] theorem eta_vec3 (u : EuclideanSpace ℝ (Fin 3)) : vec3 (u 0) (u 1) (u 2) = u :=
  ext_fin_three (by simp) (by simp) (by simp)
/-- The vector `vec3 0 0 0` is the zero vector of `EuclideanSpace ℝ (Fin 3)`. -/
@[simp, grind =] theorem vec3_zero : vec3 0 0 0 = 0 :=
  ext_fin_three (by simp) (by simp) (by simp)
/-- Coordinatewise addition of `vec3` vectors. -/
theorem vec3_add (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    vec3 x₁ y₁ z₁ + vec3 x₂ y₂ z₂ = vec3 (x₁ + x₂) (y₁ + y₂) (z₁ + z₂) :=
  ext_fin_three (by simp) (by simp) (by simp)
/-- Coordinatewise subtraction of `vec3` vectors. -/
theorem vec3_sub (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    vec3 x₁ y₁ z₁ - vec3 x₂ y₂ z₂ = vec3 (x₁ - x₂) (y₁ - y₂) (z₁ - z₂) :=
  ext_fin_three (by simp) (by simp) (by simp)
/-- Coordinatewise negation of a `vec3` vector. -/
theorem vec3_neg (x y z : ℝ) : -vec3 x y z = vec3 (-x) (-y) (-z) :=
  ext_fin_three (by simp) (by simp) (by simp)
/-- Scalar multiplication of a `vec3` vector. -/
theorem smul_vec3 (c x y z : ℝ) : c • vec3 x y z = vec3 (c * x) (c * y) (c * z) :=
  ext_fin_three (by simp) (by simp) (by simp)
/-- Two `vec3` vectors are equal if and only if all three coordinates agree. -/
@[simp, grind =] theorem vec3_eq_iff {x₁ y₁ z₁ x₂ y₂ z₂ : ℝ} :
    vec3 x₁ y₁ z₁ = vec3 x₂ y₂ z₂ ↔ x₁ = x₂ ∧ y₁ = y₂ ∧ z₁ = z₂ :=
  ⟨fun h ↦ ⟨by simpa using congrArg (· 0) h, by simpa using congrArg (· 1) h,
    by simpa using congrArg (· 2) h⟩, fun ⟨hx, hy, hz⟩ ↦ by rw [hx, hy, hz]⟩

private lemma inner_eq_sum_fin_three (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]; simp only [RCLike.inner_apply, conj_trivial]; ring

private lemma norm_sq_eq_sum_fin_three (u : EuclideanSpace ℝ (Fin 3)) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

/-- Euclidean inner product of two `vec3` vectors. -/
@[simp, grind =] theorem inner_vec3 (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    ⟪vec3 x₁ y₁ z₁, vec3 x₂ y₂ z₂⟫_ℝ = x₁ * x₂ + y₁ * y₂ + z₁ * z₂ := by
  simp [inner_eq_sum_fin_three]
/-- Squared Euclidean norm of `vec3 x y z`. -/
@[simp, grind =] theorem norm_vec3_sq (x y z : ℝ) :
    ‖vec3 x y z‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by simp [norm_sq_eq_sum_fin_three]
/-- Euclidean norm of `vec3 x y z`. -/
theorem norm_vec3 (x y z : ℝ) : ‖vec3 x y z‖ = √(x ^ 2 + y ^ 2 + z ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg (vec3 x y z)), norm_vec3_sq]

/-- Explicit `vec3` representation of `crossVec u v`. -/
theorem crossVec_eq_vec3 (u v : EuclideanSpace ℝ (Fin 3)) :
    crossVec u v =
      vec3 (u 1 * v 2 - u 2 * v 1) (u 2 * v 0 - u 0 * v 2) (u 0 * v 1 - u 1 * v 0) :=
  ext_fin_three (by simp) (by simp) (by simp)
/-- The cross product of any vector with itself vanishes. -/
@[simp, grind =] theorem crossVec_self (u : EuclideanSpace ℝ (Fin 3)) : crossVec u u = 0 :=
  WithLp.ofLp_injective 2 (by rw [ofLp_crossVec, cross_self, WithLp.ofLp_zero])
/-- Anticommutativity of the cross product: $\bm{u} \times \bm{v} = -\bm{v} \times \bm{u}$. -/
theorem crossVec_anticomm (u v : EuclideanSpace ℝ (Fin 3)) : crossVec u v = -crossVec v u :=
  WithLp.ofLp_injective 2 (by rw [ofLp_crossVec, WithLp.ofLp_neg, ofLp_crossVec, cross_anticomm])
/-- Negating a cross product swaps its two arguments. -/
theorem neg_crossVec (u v : EuclideanSpace ℝ (Fin 3)) :
    -crossVec u v = crossVec v u := by rw [crossVec_anticomm, neg_neg]
/-- Orthogonality of $\bm{u}$ to $\bm{u} \times \bm{v}$. -/
@[simp, grind =] theorem inner_self_crossVec (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, crossVec u v⟫_ℝ = 0 := by rw [inner_eq_dotProduct, ofLp_crossVec, dot_self_cross]
/-- Orthogonality of $\bm{u} \times \bm{v}$ to $\bm{u}$. -/
@[simp, grind =] theorem inner_crossVec_self_left (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪crossVec u v, u⟫_ℝ = 0 := by rw [real_inner_comm, inner_self_crossVec]
/-- Orthogonality of $\bm{u} \times \bm{v}$ to $\bm{v}$. -/
@[simp, grind =] theorem inner_crossVec_self_right (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪crossVec u v, v⟫_ℝ = 0 := by
  rw [crossVec_anticomm, inner_neg_left, inner_crossVec_self_left, neg_zero]
/-- Orthogonality of $\bm{v}$ to $\bm{u} \times \bm{v}$. -/
@[simp, grind =] theorem inner_self_crossVec_right (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪v, crossVec u v⟫_ℝ = 0 := by rw [real_inner_comm, inner_crossVec_self_right]

/-- Cyclic invariance of the scalar triple product. -/
theorem inner_crossVec_cyclic (u v w : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, crossVec v w⟫_ℝ = ⟪v, crossVec w u⟫_ℝ := by
  simp only [inner_eq_dotProduct, ofLp_crossVec]; exact triple_product_permutation _ _ _
/-- Scalar quadruple product (Binet-Cauchy) identity in $\mathbb{R}^3$. -/
theorem inner_crossVec_crossVec (u v w x : EuclideanSpace ℝ (Fin 3)) :
    ⟪crossVec u v, crossVec w x⟫_ℝ = ⟪u, w⟫_ℝ * ⟪v, x⟫_ℝ - ⟪u, x⟫_ℝ * ⟪v, w⟫_ℝ := by
  simp only [inner_eq_dotProduct, ofLp_crossVec]; exact cross_dot_cross _ _ _ _
/-- Lagrange's identity $\|\bm{u} \times \bm{v}\|^2 + \langle \bm{u}, \bm{v} \rangle^2
= \|\bm{u}\|^2 \|\bm{v}\|^2$. -/
theorem norm_crossVec_sq_add_inner_sq (u v : EuclideanSpace ℝ (Fin 3)) :
    ‖crossVec u v‖ ^ 2 + ⟪u, v⟫_ℝ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, inner_crossVec_crossVec, real_inner_comm v u]; ring
/-- Squared norm of a cross product $\|\bm{u} \times \bm{v}\|^2$. -/
theorem norm_crossVec_sq (u v : EuclideanSpace ℝ (Fin 3)) :
    ‖crossVec u v‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫_ℝ ^ 2 := by
  linarith [norm_crossVec_sq_add_inner_sq u v]

/-- Right-associated Grassmann vector triple product identity. -/
theorem crossVec_crossVec (u v w : EuclideanSpace ℝ (Fin 3)) :
    crossVec u (crossVec v w) = ⟪u, w⟫_ℝ • v - ⟪u, v⟫_ℝ • w := by
  refine WithLp.ofLp_injective 2 ?_
  simpa only [ofLp_crossVec, WithLp.ofLp_sub, WithLp.ofLp_smul, inner_eq_dotProduct,
    dotProduct_comm u.ofLp v.ofLp] using cross_cross_eq_smul_sub_smul' u.ofLp v.ofLp w.ofLp
/-- Left-associated Grassmann vector triple product identity. -/
theorem crossVec_crossVec_left (u v w : EuclideanSpace ℝ (Fin 3)) :
    crossVec (crossVec u v) w = ⟪u, w⟫_ℝ • v - ⟪v, w⟫_ℝ • u := by
  refine WithLp.ofLp_injective 2 ?_
  simpa only [ofLp_crossVec, WithLp.ofLp_sub, WithLp.ofLp_smul, inner_eq_dotProduct] using
    cross_cross_eq_smul_sub_smul u.ofLp v.ofLp w.ofLp
/-- Jacobi identity for the Euclidean cross product. -/
theorem jacobi_crossVec (u v w : EuclideanSpace ℝ (Fin 3)) :
    crossVec u (crossVec v w) + crossVec v (crossVec w u) + crossVec w (crossVec u v) = 0 := by
  refine WithLp.ofLp_injective 2 ?_
  simpa only [WithLp.ofLp_add, ofLp_crossVec, WithLp.ofLp_zero] using jacobi_cross _ _ _
/-- Unit-director Grassmann reduction: $\bm{m} \times (\bm{m} \times \bm{v}) = -\bm{v}$ when
$\|\bm{m}\| = 1$ and $\bm{v} \cdot \bm{m} = 0$. -/
theorem crossVec_self_crossVec_of_norm_eq_one {m v : EuclideanSpace ℝ (Fin 3)} (hm : ‖m‖ = 1)
    (hvm : ⟪v, m⟫_ℝ = 0) : crossVec m (crossVec m v) = -v := by
  rw [crossVec_crossVec, real_inner_comm, hvm, real_inner_self_eq_norm_sq, hm, one_pow,
    zero_smul, one_smul, zero_sub]
/-- Mutual orthogonality of the precessional direction $\bm{H} \times \bm{m}$ and the damping
direction $(\bm{H} \times \bm{m}) \times \bm{m}$. -/
theorem inner_crossVec_crossVec_field (H m : EuclideanSpace ℝ (Fin 3)) :
    ⟪crossVec H m, crossVec (crossVec H m) m⟫_ℝ = 0 :=
  inner_self_crossVec (crossVec H m) m
/-- Tangent projection decomposition of the double cross product:
$(\bm{H} \times \bm{m}) \times \bm{m} =
  \langle \bm{H}, \bm{m} \rangle \bm{m} - \|\bm{m}\|^2 \bm{H}$. -/
theorem crossVec_crossVec_eq_proj_sub (H m : EuclideanSpace ℝ (Fin 3)) :
    crossVec (crossVec H m) m = ⟪H, m⟫_ℝ • m - ‖m‖ ^ 2 • H := by
  rw [crossVec_crossVec_left, real_inner_self_eq_norm_sq]
/-- For unit director $\|\bm{m}\| = 1$, $-(\bm{H} \times \bm{m}) \times \bm{m} =
\bm{H} - \langle \bm{H}, \bm{m} \rangle \bm{m}$ is the orthogonal projection of $\bm{H}$ onto
the tangent plane $T_{\bm{m}} S^2$. -/
theorem neg_crossVec_crossVec_of_norm_eq_one {m : EuclideanSpace ℝ (Fin 3)} (hm : ‖m‖ = 1)
    (H : EuclideanSpace ℝ (Fin 3)) :
    -crossVec (crossVec H m) m = H - ⟪H, m⟫_ℝ • m := by
  rw [crossVec_crossVec_eq_proj_sub, hm, one_pow, one_smul, neg_sub]

/-! ### Magnetic Moment and Unit-Director Time-Derivative Constraint -/

/-- At zero director, `magneticMoment` vanishes. -/
@[simp, grind =] theorem magneticMoment_zero_right (Ms : ℝ) :
    magneticMoment Ms 0 = 0 := by rw [magneticMoment_def, smul_zero]
/-- At zero saturation magnetization, `magneticMoment` vanishes. -/
@[simp, grind =] theorem magneticMoment_zero_left (m : EuclideanSpace ℝ (Fin 3)) :
    magneticMoment 0 m = 0 := by rw [magneticMoment_def, zero_smul]
/-- For $M_s \ge 0$ and $\|\bm{m}\| = 1$, the magnetic moment has norm $M_s$. -/
theorem norm_magneticMoment {Ms : ℝ} {m : EuclideanSpace ℝ (Fin 3)} (hMs : 0 ≤ Ms)
    (hm : ‖m‖ = 1) : ‖magneticMoment Ms m‖ = Ms := by
  rw [magneticMoment_def, norm_smul, Real.norm_of_nonneg hMs, hm, mul_one]
/-- For any saturation magnetization $M_s \in \mathbb{R}$ and unit director $\|\bm{m}\| = 1$,
$\|M_s \bm{m}\| = |M_s|$. -/
theorem norm_magneticMoment_eq_abs (Ms : ℝ) {m : EuclideanSpace ℝ (Fin 3)} (hm : ‖m‖ = 1) :
    ‖magneticMoment Ms m‖ = |Ms| := by
  rw [magneticMoment_def, norm_smul, Real.norm_eq_abs, hm, mul_one]

/-- Time derivative of the squared Euclidean norm:
$\partial_t \|\bm{m}(t)\|^2 = 2 (\partial_t \bm{m}) \cdot \bm{m}$. -/
theorem hasDerivAt_norm_sq {m : ℝ → EuclideanSpace ℝ (Fin 3)} {dm : EuclideanSpace ℝ (Fin 3)}
    {t : ℝ} (hd : HasDerivAt m dm t) :
    HasDerivAt (fun s ↦ ‖m s‖ ^ 2) (2 * ⟪dm, m t⟫_ℝ) t := by rw [real_inner_comm]; exact hd.norm_sq
/-- Along any unit-sphere trajectory $\|\bm{m}(s)\| = 1$,
$\partial_t \bm{m}(t) \cdot \bm{m}(t) = 0$. -/
theorem inner_deriv_eq_zero_of_norm_eq_one {m : ℝ → EuclideanSpace ℝ (Fin 3)}
    {dm : EuclideanSpace ℝ (Fin 3)} {t : ℝ} (hunit : ∀ s, ‖m s‖ = 1) (hd : HasDerivAt m dm t) :
    ⟪dm, m t⟫_ℝ = 0 := by
  linarith [(hasDerivAt_norm_sq hd).unique
    (by simpa only [hunit, one_pow] using hasDerivAt_const t (1 : ℝ))]
/-- Along any differentiable unit-norm trajectory $\|\bm{m}(s)\| = 1$,
$\partial_t \|\bm{m}(t)\| = 0$. -/
theorem hasDerivAt_norm_of_norm_eq_one {m : ℝ → EuclideanSpace ℝ (Fin 3)}
    {dm : EuclideanSpace ℝ (Fin 3)} {t : ℝ} (hunit : ∀ s, ‖m s‖ = 1) (hd : HasDerivAt m dm t) :
    HasDerivAt (fun s ↦ ‖m s‖) 0 t := by
  have hsqrt := (hasDerivAt_norm_sq hd).sqrt (by rw [hunit t]; norm_num)
  rw [inner_deriv_eq_zero_of_norm_eq_one hunit hd, mul_zero, zero_div] at hsqrt
  simpa only [Real.sqrt_sq (norm_nonneg _)] using hsqrt
/-- Along any differentiable unit-norm trajectory,
$\bm{m}(t) \times (\bm{m}(t) \times \partial_t \bm{m}(t)) = -\partial_t \bm{m}(t)$. -/
theorem crossVec_self_crossVec_deriv_of_norm_eq_one {m : ℝ → EuclideanSpace ℝ (Fin 3)}
    {dm : EuclideanSpace ℝ (Fin 3)} {t : ℝ} (hunit : ∀ s, ‖m s‖ = 1) (hd : HasDerivAt m dm t) :
    crossVec (m t) (crossVec (m t) dm) = -dm :=
  crossVec_self_crossVec_of_norm_eq_one (hunit t) (inner_deriv_eq_zero_of_norm_eq_one hunit hd)

/-! ### Skew-Symmetric Axial Matrix, Outer Product, and Infinitesimal Rotation -/

/-- Definitional unfolding of `axialMatrix` in $3 \times 3$ entry form. -/
theorem axialMatrix_def (v : EuclideanSpace ℝ (Fin 3)) :
    axialMatrix v = Matrix.of ![![0, -v 2, v 1], ![v 2, 0, -v 0], ![-v 1, v 0, 0]] :=
  TauCeti.crossProductMatrix_apply v.ofLp

/-- Entry $(0, 0)$ of `axialMatrix v`. -/
@[simp, grind =] theorem axialMatrix_zero_zero (v : EuclideanSpace ℝ (Fin 3)) :
    axialMatrix v 0 0 = 0 := by rw [axialMatrix_def]; rfl
/-- Entry $(0, 1)$ of `axialMatrix v`. -/
@[simp, grind =] theorem axialMatrix_zero_one (v : EuclideanSpace ℝ (Fin 3)) :
    axialMatrix v 0 1 = -v 2 := by rw [axialMatrix_def]; rfl
/-- Entry $(0, 2)$ of `axialMatrix v`. -/
@[simp, grind =] theorem axialMatrix_zero_two (v : EuclideanSpace ℝ (Fin 3)) :
    axialMatrix v 0 2 = v 1 := by rw [axialMatrix_def]; rfl
/-- Entry $(1, 0)$ of `axialMatrix v`. -/
@[simp, grind =] theorem axialMatrix_one_zero (v : EuclideanSpace ℝ (Fin 3)) :
    axialMatrix v 1 0 = v 2 := by rw [axialMatrix_def]; rfl
/-- Entry $(1, 1)$ of `axialMatrix v`. -/
@[simp, grind =] theorem axialMatrix_one_one (v : EuclideanSpace ℝ (Fin 3)) :
    axialMatrix v 1 1 = 0 := by rw [axialMatrix_def]; rfl
/-- Entry $(1, 2)$ of `axialMatrix v`. -/
@[simp, grind =] theorem axialMatrix_one_two (v : EuclideanSpace ℝ (Fin 3)) :
    axialMatrix v 1 2 = -v 0 := by rw [axialMatrix_def]; rfl
/-- Entry $(2, 0)$ of `axialMatrix v`. -/
@[simp, grind =] theorem axialMatrix_two_zero (v : EuclideanSpace ℝ (Fin 3)) :
    axialMatrix v 2 0 = -v 1 := by rw [axialMatrix_def]; rfl
/-- Entry $(2, 1)$ of `axialMatrix v`. -/
@[simp, grind =] theorem axialMatrix_two_one (v : EuclideanSpace ℝ (Fin 3)) :
    axialMatrix v 2 1 = v 0 := by rw [axialMatrix_def]; rfl
/-- Entry $(2, 2)$ of `axialMatrix v`. -/
@[simp, grind =] theorem axialMatrix_two_two (v : EuclideanSpace ℝ (Fin 3)) :
    axialMatrix v 2 2 = 0 := by rw [axialMatrix_def]; rfl

/-- Diagonal entries of `axialMatrix v` vanish. -/
theorem axialMatrix_diag (v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    axialMatrix v i i = 0 := by fin_cases i <;> simp
/-- The trace of `axialMatrix v` vanishes. -/
@[simp, grind =] theorem trace_axialMatrix (v : EuclideanSpace ℝ (Fin 3)) :
    (axialMatrix v).trace = 0 := by rw [Matrix.trace, Fin.sum_univ_three]; simp
/-- The axial matrix of the zero vector is the zero matrix. -/
@[simp, grind =] theorem axialMatrix_zero : axialMatrix 0 = 0 :=
  (TauCeti.crossProductMatrix ℝ).map_zero
/-- Additivity of `axialMatrix`. -/
theorem axialMatrix_add (u v : EuclideanSpace ℝ (Fin 3)) :
    axialMatrix (u + v) = axialMatrix u + axialMatrix v :=
  (TauCeti.crossProductMatrix ℝ).map_add _ _
/-- Negation compatibility of `axialMatrix`. -/
@[simp, grind =] theorem axialMatrix_neg (v : EuclideanSpace ℝ (Fin 3)) :
    axialMatrix (-v) = -axialMatrix v := (TauCeti.crossProductMatrix ℝ).map_neg v.ofLp
/-- Subtraction compatibility of `axialMatrix`. -/
theorem axialMatrix_sub (u v : EuclideanSpace ℝ (Fin 3)) :
    axialMatrix (u - v) = axialMatrix u - axialMatrix v :=
  (TauCeti.crossProductMatrix ℝ).map_sub _ _
/-- Scalar-multiplication compatibility of `axialMatrix`. -/
theorem axialMatrix_smul (c : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    axialMatrix (c • v) = c • axialMatrix v :=
  (TauCeti.crossProductMatrix ℝ).map_smul c v.ofLp

/-- `axialMatrix` bundled as an $\mathbb{R}$-linear map. -/
def axialMatrixLinear : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℝ where
  toFun := axialMatrix
  map_add' := axialMatrix_add
  map_smul' := axialMatrix_smul
/-- Definitional unfolding of `axialMatrixLinear`. -/
theorem axialMatrixLinear_def : axialMatrixLinear =
    { toFun := axialMatrix, map_add' := axialMatrix_add, map_smul' := axialMatrix_smul } := by
  rfl
/-- Evaluation of `axialMatrixLinear` is `axialMatrix`. -/
@[simp, grind =] theorem axialMatrixLinear_apply (v : EuclideanSpace ℝ (Fin 3)) :
    axialMatrixLinear v = axialMatrix v := by rfl

/-- The axial matrix map $\bm{v} \mapsto \bm{\Omega}_{[\bm{v}]}$ is injective. -/
theorem axialMatrix_injective : Function.Injective axialMatrix := by
  intro u v h; refine ext_fin_three ?_ ?_ ?_
  · simpa using congrFun (congrFun h 2) 1
  · simpa using congrFun (congrFun h 0) 2
  · simpa using congrFun (congrFun h 1) 0
/-- Two axial matrices are equal if and only if their axial vectors are equal. -/
@[simp, grind =] theorem axialMatrix_eq_iff {u v : EuclideanSpace ℝ (Fin 3)} :
    axialMatrix u = axialMatrix v ↔ u = v := axialMatrix_injective.eq_iff
/-- An axial matrix vanishes if and only if its axial vector vanishes. -/
@[simp, grind =] theorem axialMatrix_eq_zero_iff {v : EuclideanSpace ℝ (Fin 3)} :
    axialMatrix v = 0 ↔ v = 0 := by rw [← axialMatrix_zero, axialMatrix_eq_iff]
/-- Every axial matrix is skew-symmetric: $\bm{\Omega}_{[\bm{v}]}^T = -\bm{\Omega}_{[\bm{v}]}$. -/
@[grind =] theorem transpose_axialMatrix (v : EuclideanSpace ℝ (Fin 3)) :
    (axialMatrix v)ᵀ = -axialMatrix v := TauCeti.transpose_crossProductMatrix v.ofLp
/-- Every axial matrix belongs to `skewAdjoint (Matrix (Fin 3) (Fin 3) ℝ)`. -/
theorem axialMatrix_mem_skewAdjoint (v : EuclideanSpace ℝ (Fin 3)) :
    axialMatrix v ∈ skewAdjoint (Matrix (Fin 3) (Fin 3) ℝ) :=
  Matrix.mem_skewAdjoint_matrix_iff.mpr (transpose_axialMatrix v)

/-- Explicit coordinate formula for the Euclidean linear action of a $3 \times 3$ real matrix. -/
theorem toEuclideanLin_apply_coord (A : Matrix (Fin 3) (Fin 3) ℝ) (v : EuclideanSpace ℝ (Fin 3))
    (i : Fin 3) : A.toEuclideanLin v i = A i 0 * v 0 + A i 1 * v 1 + A i 2 * v 2 := by
  change (A *ᵥ v.ofLp) i = _; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
/-- Transpose adjointness for `Matrix.toEuclideanLin` on `EuclideanSpace ℝ (Fin 3)`. -/
theorem inner_toEuclideanLin_left (A : Matrix (Fin 3) (Fin 3) ℝ)
    (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪A.toEuclideanLin u, v⟫_ℝ = ⟪u, Aᵀ.toEuclideanLin v⟫_ℝ := by
  simp only [inner_eq_dotProduct]
  change (A *ᵥ u.ofLp) ⬝ᵥ v.ofLp = u.ofLp ⬝ᵥ (Aᵀ *ᵥ v.ofLp)
  rw [dotProduct_comm (A *ᵥ u.ofLp), Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    dotProduct_comm]
/-- Euclidean linear action of `axialMatrix u`:
$\bm{\Omega}_{[\bm{u}]} \bm{v} = \bm{u} \times \bm{v}$. -/
@[simp, grind =] theorem toEuclideanLin_axialMatrix (u v : EuclideanSpace ℝ (Fin 3)) :
    (axialMatrix u).toEuclideanLin v = crossVec u v := by
  refine WithLp.ofLp_injective 2 ?_
  change TauCeti.crossProductMatrix ℝ u.ofLp *ᵥ v.ofLp = (crossVec u v).ofLp
  rw [TauCeti.crossProductMatrix_mulVec, ofLp_crossVec]
/-- Quadratic orthogonality $\langle \bm{A} \bm{v}, \bm{v} \rangle = 0$ for skew-symmetric
$\bm{A}$. -/
theorem inner_toEuclideanLin_of_transpose_eq_neg {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : Aᵀ = -A)
    (v : EuclideanSpace ℝ (Fin 3)) : ⟪A.toEuclideanLin v, v⟫_ℝ = 0 := by
  have h : ⟪A.toEuclideanLin v, v⟫_ℝ = -⟪A.toEuclideanLin v, v⟫_ℝ := by
    calc ⟪A.toEuclideanLin v, v⟫_ℝ = ⟪v, Aᵀ.toEuclideanLin v⟫_ℝ := inner_toEuclideanLin_left A v v
      _ = -⟪A.toEuclideanLin v, v⟫_ℝ := by
            rw [hA, map_neg, LinearMap.neg_apply, inner_neg_right, real_inner_comm]
  linarith
/-- Symmetric quadratic orthogonality $\langle \bm{v}, \bm{A} \bm{v} \rangle = 0$ for skew-symmetric
$\bm{A}$. -/
theorem inner_self_toEuclideanLin_of_transpose_eq_neg {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : Aᵀ = -A) (v : EuclideanSpace ℝ (Fin 3)) :
    ⟪v, A.toEuclideanLin v⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_toEuclideanLin_of_transpose_eq_neg hA]

/-- Definitional unfolding of `outerMatrix`. -/
theorem outerMatrix_def (u v : EuclideanSpace ℝ (Fin 3)) :
    outerMatrix u v = Matrix.of fun i j ↦ u i * v j := by rfl
/-- Entry $(i, j)$ of `outerMatrix u v`. -/
@[simp, grind =] theorem outerMatrix_apply (u v : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    outerMatrix u v i j = u i * v j := Matrix.vecMulVec_apply u.ofLp v.ofLp i j
/-- Transpose of an outer product swaps the factors:
$(\bm{u} \otimes \bm{v})^T = \bm{v} \otimes \bm{u}$. -/
@[grind =] theorem transpose_outerMatrix (u v : EuclideanSpace ℝ (Fin 3)) :
    (outerMatrix u v)ᵀ = outerMatrix v u := Matrix.transpose_vecMulVec u.ofLp v.ofLp
/-- Trace of an outer product equals the Euclidean inner product. -/
@[grind =] theorem trace_outerMatrix (u v : EuclideanSpace ℝ (Fin 3)) :
    (outerMatrix u v).trace = ⟪u, v⟫_ℝ := by rw [Matrix.trace_vecMulVec, inner_eq_dotProduct]
/-- Action of `outerMatrix u v` on a vector `x`:
$(\bm{u} \otimes \bm{v}) \bm{x} = \langle \bm{v}, \bm{x} \rangle \bm{u}$. -/
@[simp, grind =] theorem toEuclideanLin_outerMatrix (u v x : EuclideanSpace ℝ (Fin 3)) :
    (outerMatrix u v).toEuclideanLin x = ⟪v, x⟫_ℝ • u := by
  refine WithLp.ofLp_injective 2 ?_
  change Matrix.vecMulVec u.ofLp v.ofLp *ᵥ x.ofLp = (⟪v, x⟫_ℝ • u).ofLp
  rw [Matrix.vecMulVec_mulVec, op_smul_eq_smul, inner_eq_dotProduct, WithLp.ofLp_smul]
/-- Composition of two dyadic outer products:
$(\bm{u} \otimes \bm{v})(\bm{w} \otimes \bm{x}) =
  \langle \bm{v}, \bm{w} \rangle (\bm{u} \otimes \bm{x})$. -/
theorem outerMatrix_mul_outerMatrix (u v w x : EuclideanSpace ℝ (Fin 3)) :
    outerMatrix u v * outerMatrix w x = ⟪v, w⟫_ℝ • outerMatrix u x := by
  change Matrix.vecMulVec u.ofLp v.ofLp * Matrix.vecMulVec w.ofLp x.ofLp =
    ⟪v, w⟫_ℝ • Matrix.vecMulVec u.ofLp x.ofLp
  rw [Matrix.vecMulVec_mul_vecMulVec, Matrix.vecMulVec_smul, inner_eq_dotProduct]

/-- Product of two axial matrices:
$\bm{\Omega}_{[\bm{u}]} \bm{\Omega}_{[\bm{v}]} =
  \bm{v} \otimes \bm{u} - \langle \bm{u}, \bm{v} \rangle \bm{1}$. -/
theorem axialMatrix_mul_axialMatrix (u v : EuclideanSpace ℝ (Fin 3)) :
    axialMatrix u * axialMatrix v = outerMatrix v u - ⟪u, v⟫_ℝ • 1 := by
  refine Matrix.toEuclideanLin.injective (LinearMap.ext fun x ↦ WithLp.ofLp_injective 2 ?_)
  have huv : ∀ a b : EuclideanSpace ℝ (Fin 3),
      TauCeti.crossProductMatrix ℝ a.ofLp *ᵥ b.ofLp = (crossVec a b).ofLp := fun a b ↦ by
    rw [TauCeti.crossProductMatrix_mulVec, ofLp_crossVec]
  change (axialMatrix u * axialMatrix v) *ᵥ x.ofLp =
    ((outerMatrix v u - ⟪u, v⟫_ℝ • (1 : Matrix (Fin 3) (Fin 3) ℝ)).toEuclideanLin x).ofLp
  rw [← Matrix.mulVec_mulVec, huv v x, huv u (crossVec v x), crossVec_crossVec,
    ← toEuclideanLin_outerMatrix v u x]
  simp [map_sub, map_smul]
/-- Square of an axial matrix:
$\bm{\Omega}_{[\bm{v}]}^2 = \bm{v} \otimes \bm{v} - \|\bm{v}\|^2 \bm{1}$. -/
theorem axialMatrix_sq_eq_outer_sub_norm_sq (v : EuclideanSpace ℝ (Fin 3)) :
    axialMatrix v ^ 2 = outerMatrix v v - (‖v‖ ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  rw [sq, axialMatrix_mul_axialMatrix, real_inner_self_eq_norm_sq]
/-- Lie-algebra commutator identity for axial matrices:
$\bm{\Omega}_{[\bm{H} \times \bm{m}]} =
  \bm{\Omega}_{[\bm{H}]} \bm{\Omega}_{[\bm{m}]} - \bm{\Omega}_{[\bm{m}]} \bm{\Omega}_{[\bm{H}]}$. -/
theorem axialMatrix_crossVec_eq_commutator (H m : EuclideanSpace ℝ (Fin 3)) :
    axialMatrix (crossVec H m) =
      axialMatrix H * axialMatrix m - axialMatrix m * axialMatrix H := by
  change TauCeti.crossProductMatrix ℝ (crossVec H m).ofLp = _
  rw [ofLp_crossVec]; exact TauCeti.crossProductMatrix_cross H.ofLp m.ofLp
/-- Outer-product representation of $\bm{\Omega}_{[\bm{H} \times \bm{m}]}$:
$\bm{\Omega}_{[\bm{H} \times \bm{m}]} = \bm{m} \otimes \bm{H} - \bm{H} \otimes \bm{m}$. -/
theorem axialMatrix_crossVec_eq_outer_sub (H m : EuclideanSpace ℝ (Fin 3)) :
    axialMatrix (crossVec H m) = outerMatrix m H - outerMatrix H m := by
  rw [axialMatrix_crossVec_eq_commutator, axialMatrix_mul_axialMatrix, axialMatrix_mul_axialMatrix,
    real_inner_comm m H, sub_sub_sub_cancel_right]
/-- Infinitesimal-rotation representation of $\bm{\Omega}_{[\bm{H} \times \bm{m}]}$:
$\bm{\Omega}_{[\bm{H} \times \bm{m}]} =
  2 \, \mathrm{skew}[\bm{\Omega}_{[\bm{H}]} \bm{\Omega}_{[\bm{m}]}]$. -/
theorem axialMatrix_crossVec_eq_two_smul_infinitesimalRotation_mul
    (H m : EuclideanSpace ℝ (Fin 3)) :
    axialMatrix (crossVec H m) =
      (2 : ℝ) • Matrix.infinitesimalRotation (axialMatrix H * axialMatrix m) := by
  rw [Matrix.infinitesimalRotation_def, smul_smul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num,
    one_smul, Matrix.transpose_mul, transpose_axialMatrix, transpose_axialMatrix, neg_mul_neg,
    axialMatrix_crossVec_eq_commutator]
/-- Explicit $3 \times 3$ matrix representation of $\bm{\Omega}_{[\bm{H} \times \bm{m}]}$. -/
theorem axialMatrix_crossVec_explicit (H m : EuclideanSpace ℝ (Fin 3)) :
    axialMatrix (crossVec H m) =
      Matrix.of
        ![![0, H 1 * m 0 - H 0 * m 1, H 2 * m 0 - H 0 * m 2],
          ![-H 1 * m 0 + H 0 * m 1, 0, H 2 * m 1 - H 1 * m 2],
          ![-H 2 * m 0 + H 0 * m 2, -H 2 * m 1 + H 1 * m 2, 0]] := by
  rw [axialMatrix_def]; ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
/-- Action of $\bm{\Omega}_{[\bm{H} \times \bm{m}]}$ on $\bm{m}$ reproduces
$(\bm{H} \times \bm{m}) \times \bm{m}$. -/
theorem toEuclideanLin_axialMatrix_crossVec (H m : EuclideanSpace ℝ (Fin 3)) :
    (axialMatrix (crossVec H m)).toEuclideanLin m = crossVec (crossVec H m) m :=
  toEuclideanLin_axialMatrix (crossVec H m) m

/-! ### Semi-Implicit, Explicit, and Canonical LLG Equations -/

/-- Multiplying `llgBeta γ α` by $1 + \alpha^2$ recovers $\gamma$. -/
@[simp, grind =] theorem one_add_sq_mul_llgBeta (γ α : ℝ) :
    (1 + α ^ 2) * llgBeta γ α = γ := by rw [llgBeta_def, mul_div_cancel₀ γ (one_add_sq_ne_zero α)]
/-- In the undamped limit $\alpha = 0$, $\beta(\gamma, 0) = \gamma$. -/
@[simp, grind =] theorem llgBeta_zero_damping (γ : ℝ) : llgBeta γ 0 = γ := by simp [llgBeta_def]
/-- When $\gamma = 0$, $\beta(0, \alpha) = 0$. -/
@[simp, grind =] theorem llgBeta_zero_gyro (α : ℝ) : llgBeta 0 α = 0 := by simp [llgBeta_def]
/-- When $\gamma > 0$, $\beta = \gamma / (1 + \alpha^2)$ is strictly positive. -/
theorem llgBeta_pos {γ : ℝ} (hγ : 0 < γ) (α : ℝ) :
    0 < llgBeta γ α := by rw [llgBeta_def]; exact div_pos hγ (one_add_sq_pos α)
/-- When $\gamma \ne 0$, $\beta = \gamma / (1 + \alpha^2)$ is nonzero. -/
theorem llgBeta_ne_zero {γ : ℝ} (hγ : γ ≠ 0) (α : ℝ) :
    llgBeta γ α ≠ 0 := by rw [llgBeta_def]; exact div_ne_zero hγ (one_add_sq_ne_zero α)

/-- Any tuple $(\bm{m}, \bm{H}, \partial_t \bm{m})$ satisfying `IsSemiImplicitLLG` obeys
$\langle \partial_t \bm{m}, \bm{m} \rangle = 0$. -/
theorem IsSemiImplicitLLG.inner_self_eq_zero {γ α : ℝ} {m H dm : EuclideanSpace ℝ (Fin 3)}
    (h : IsSemiImplicitLLG γ α m H dm) : ⟪dm, m⟫_ℝ = 0 := by
  rw [isSemiImplicitLLG_iff.mp h, inner_add_left, inner_smul_left, inner_smul_left,
    inner_crossVec_self_left, inner_crossVec_self_left, mul_zero, mul_zero, add_zero]
/-- Self-substitution of the semi-implicit LLG equation. -/
theorem IsSemiImplicitLLG.substituted_eq {γ α : ℝ} {m H dm : EuclideanSpace ℝ (Fin 3)}
    (h : IsSemiImplicitLLG γ α m H dm) :
    dm = -γ • crossVec m H - (α * γ) • crossVec m (crossVec m H) +
        α ^ 2 • crossVec m (crossVec m dm) := by
  have hdm := isSemiImplicitLLG_iff.mp h
  calc dm = -γ • crossVec m H + α • crossVec m (-γ • crossVec m H + α • crossVec m dm) := by
          conv_lhs => rw [hdm]; conv in crossVec m dm => rw [hdm]
    _ = _ := by rw [map_add, map_smul, map_smul, smul_add, smul_smul, smul_smul, ← sq]; module

/-- Expression of `explicitLLGRHS` in terms of `llgBeta`. -/
theorem explicitLLGRHS_eq_llgBeta (γ α : ℝ) (H m : EuclideanSpace ℝ (Fin 3)) :
    explicitLLGRHS γ α H m =
      -llgBeta γ α • crossVec m H - (α * llgBeta γ α) • crossVec m (crossVec m H) := by
  rw [explicitLLGRHS_def, llgBeta_def, mul_div_assoc]
/-- Reordered cross-product form of `explicitLLGRHS`:
$\beta \, \bm{H} \times \bm{m} - \alpha \beta \, (\bm{H} \times \bm{m}) \times \bm{m}$. -/
theorem explicitLLGRHS_eq_reordered (γ α : ℝ) (H m : EuclideanSpace ℝ (Fin 3)) :
    explicitLLGRHS γ α H m =
      llgBeta γ α • crossVec H m - (α * llgBeta γ α) • crossVec (crossVec H m) m := by
  rw [explicitLLGRHS_eq_llgBeta, crossVec_anticomm m H, smul_neg, neg_smul, neg_neg, map_neg,
    crossVec_anticomm (crossVec H m) m]
/-- In the undamped limit $\alpha = 0$, `explicitLLGRHS γ 0 H m` reduces to
$\gamma \, (\bm{H} \times \bm{m})$. -/
@[simp, grind =] theorem explicitLLGRHS_zero_damping (γ : ℝ) (H m : EuclideanSpace ℝ (Fin 3)) :
    explicitLLGRHS γ 0 H m = γ • crossVec H m := by simp [explicitLLGRHS_eq_reordered]
/-- Mutual orthogonality of the precessional torque $\beta \, \bm{H} \times \bm{m}$ and the
dissipative damping torque $-(\alpha \beta) \, (\bm{H} \times \bm{m}) \times \bm{m}$ in the
explicit LLG equation. -/
theorem explicitLLGRHS_precession_damping_orth (γ α : ℝ) (H m : EuclideanSpace ℝ (Fin 3)) :
    ⟪llgBeta γ α • crossVec H m, -((α * llgBeta γ α) • crossVec (crossVec H m) m)⟫_ℝ = 0 := by
  rw [inner_smul_left, inner_neg_right, inner_smul_right, inner_crossVec_crossVec_field]
  simp
/-- Equivalence between the semi-implicit and explicit LLG equations for unit $\|\bm{m}\| = 1$. -/
theorem isSemiImplicitLLG_iff_eq_explicitLLGRHS {γ α : ℝ} {m H dm : EuclideanSpace ℝ (Fin 3)}
    (hm : ‖m‖ = 1) :
    IsSemiImplicitLLG γ α m H dm ↔ dm = explicitLLGRHS γ α H m := by
  constructor
  · intro h
    have hsub := h.substituted_eq
    rw [crossVec_self_crossVec_of_norm_eq_one hm h.inner_self_eq_zero, smul_neg] at hsub
    have hmul : (1 + α ^ 2) • dm =
        -γ • crossVec m H - (α * γ) • crossVec m (crossVec m H) := by
      rw [add_smul, one_smul]; conv_lhs => enter [1]; rw [hsub]
      module
    rw [← inv_smul_smul₀ (one_add_sq_ne_zero α) dm, hmul, explicitLLGRHS_def, smul_sub, smul_smul,
      smul_smul]
    congr 2 <;> field_simp
  · rintro rfl
    rw [isSemiImplicitLLG_iff, explicitLLGRHS_eq_llgBeta]
    set u := crossVec m H; set β := llgBeta γ α
    have hdouble : crossVec m (crossVec m u) = -u :=
      crossVec_self_crossVec_of_norm_eq_one hm (inner_crossVec_self_left m H)
    have hγ : γ = (1 + α ^ 2) * β := (one_add_sq_mul_llgBeta γ α).symm
    calc -β • u - (α * β) • crossVec m u
        = (-((1 + α ^ 2) * β) + α * (α * β)) • u - (α * β) • crossVec m u := by congr 2; ring
      _ = -γ • u + α • (-β • crossVec m u - (α * β) • (-u)) := by rw [← hγ]; module
      _ = _ := by rw [map_sub, map_smul, map_smul, hdouble]

/-- The canonical LLG matrix equals the axial matrix of `canonicalLLGVector`:
$\bm{W} = \bm{\Omega}_{[\bm{w}]}$. -/
theorem canonicalLLGMatrix_eq_axialMatrix (γ α : ℝ) (H m : EuclideanSpace ℝ (Fin 3)) :
    canonicalLLGMatrix γ α H m = axialMatrix (canonicalLLGVector γ α H m) := by
  rw [canonicalLLGMatrix_def, canonicalLLGVector_def, axialMatrix_smul, axialMatrix_sub,
    axialMatrix_smul]
/-- Off-diagonal entry relation $W_{21} = w_3$ (`W 1 0 = w 2`). -/
theorem canonicalLLGMatrix_one_zero (γ α : ℝ) (H m : EuclideanSpace ℝ (Fin 3)) :
    canonicalLLGMatrix γ α H m 1 0 = canonicalLLGVector γ α H m 2 := by
  rw [canonicalLLGMatrix_eq_axialMatrix, axialMatrix_one_zero]
/-- Off-diagonal entry relation $W_{13} = w_2$ (`W 0 2 = w 1`). -/
theorem canonicalLLGMatrix_zero_two (γ α : ℝ) (H m : EuclideanSpace ℝ (Fin 3)) :
    canonicalLLGMatrix γ α H m 0 2 = canonicalLLGVector γ α H m 1 := by
  rw [canonicalLLGMatrix_eq_axialMatrix, axialMatrix_zero_two]
/-- Off-diagonal entry relation $W_{32} = w_1$ (`W 2 1 = w 0`). -/
theorem canonicalLLGMatrix_two_one (γ α : ℝ) (H m : EuclideanSpace ℝ (Fin 3)) :
    canonicalLLGMatrix γ α H m 2 1 = canonicalLLGVector γ α H m 0 := by
  rw [canonicalLLGMatrix_eq_axialMatrix, axialMatrix_two_one]
/-- Reconstruction of `canonicalLLGVector` from $(W_{32}, W_{13}, W_{21})$ of
`canonicalLLGMatrix`. -/
theorem canonicalLLGVector_eq_vec3_of_entries (γ α : ℝ) (H m : EuclideanSpace ℝ (Fin 3)) :
    canonicalLLGVector γ α H m =
      vec3 (canonicalLLGMatrix γ α H m 2 1) (canonicalLLGMatrix γ α H m 0 2)
        (canonicalLLGMatrix γ α H m 1 0) := by
  rw [canonicalLLGMatrix_two_one, canonicalLLGMatrix_zero_two, canonicalLLGMatrix_one_zero,
    eta_vec3]
/-- Explicit $3 \times 3$ matrix representation of `canonicalLLGMatrix`. -/
theorem canonicalLLGMatrix_explicit (γ α : ℝ) (H m : EuclideanSpace ℝ (Fin 3)) :
    canonicalLLGMatrix γ α H m =
      llgBeta γ α •
        Matrix.of
          ![![0, -H 2 - α * (H 1 * m 0 - H 0 * m 1),
              H 1 + α * (H 0 * m 2 - H 2 * m 0)],
            ![H 2 + α * (H 1 * m 0 - H 0 * m 1), 0,
              -H 0 - α * (H 2 * m 1 - H 1 * m 2)],
            ![-H 1 - α * (H 0 * m 2 - H 2 * m 0),
              H 0 + α * (H 2 * m 1 - H 1 * m 2), 0]] := by
  rw [canonicalLLGMatrix_def]; congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Skew-symmetry of the canonical LLG generator matrix: $\bm{W}^T = -\bm{W}$. -/
@[simp, grind =] theorem transpose_canonicalLLGMatrix (γ α : ℝ) (H m : EuclideanSpace ℝ (Fin 3)) :
    (canonicalLLGMatrix γ α H m)ᵀ = -canonicalLLGMatrix γ α H m := by
  rw [canonicalLLGMatrix_eq_axialMatrix, transpose_axialMatrix]
/-- The canonical LLG generator matrix lies in `skewAdjoint (Matrix (Fin 3) (Fin 3) ℝ)`. -/
theorem canonicalLLGMatrix_mem_skewAdjoint (γ α : ℝ) (H m : EuclideanSpace ℝ (Fin 3)) :
    canonicalLLGMatrix γ α H m ∈ skewAdjoint (Matrix (Fin 3) (Fin 3) ℝ) :=
  Matrix.mem_skewAdjoint_matrix_iff.mpr (transpose_canonicalLLGMatrix γ α H m)
/-- Trace of the canonical LLG matrix vanishes. -/
@[simp, grind =] theorem trace_canonicalLLGMatrix (γ α : ℝ) (H m : EuclideanSpace ℝ (Fin 3)) :
    (canonicalLLGMatrix γ α H m).trace = 0 := by
  rw [canonicalLLGMatrix_eq_axialMatrix, trace_axialMatrix]
/-- In the undamped limit $\alpha = 0$, `canonicalLLGMatrix γ 0 H m = γ • axialMatrix H`. -/
@[simp, grind =] theorem canonicalLLGMatrix_zero_damping (γ : ℝ)
    (H m : EuclideanSpace ℝ (Fin 3)) :
    canonicalLLGMatrix γ 0 H m = γ • axialMatrix H := by simp [canonicalLLGMatrix_def]
/-- In the undamped limit $\alpha = 0$, `canonicalLLGVector γ 0 H m = γ • H`. -/
@[simp, grind =] theorem canonicalLLGVector_zero_damping (γ : ℝ)
    (H m : EuclideanSpace ℝ (Fin 3)) :
    canonicalLLGVector γ 0 H m = γ • H := by ext i; simp

/-- Unconditional identity
$\bm{W}(\bm{m}, \bm{H}) \bm{m} = \mathrm{explicitLLGRHS}(\gamma, \alpha, \bm{H}, \bm{m})$. -/
theorem toEuclideanLin_canonicalLLGMatrix_eq_explicitLLGRHS (γ α : ℝ)
    (H m : EuclideanSpace ℝ (Fin 3)) :
    (canonicalLLGMatrix γ α H m).toEuclideanLin m = explicitLLGRHS γ α H m := by
  rw [canonicalLLGMatrix_def, map_smul, map_sub, map_smul, LinearMap.smul_apply,
    LinearMap.sub_apply, LinearMap.smul_apply, toEuclideanLin_axialMatrix,
    toEuclideanLin_axialMatrix, smul_sub, smul_smul, mul_comm (llgBeta γ α) α,
    explicitLLGRHS_eq_reordered]
/-- Action of `canonicalLLGMatrix` on $\bm{m}$ equals `crossVec (canonicalLLGVector γ α H m) m`. -/
theorem toEuclideanLin_canonicalLLGMatrix_eq_crossVec (γ α : ℝ)
    (H m : EuclideanSpace ℝ (Fin 3)) :
    (canonicalLLGMatrix γ α H m).toEuclideanLin m = crossVec (canonicalLLGVector γ α H m) m := by
  rw [canonicalLLGMatrix_eq_axialMatrix, toEuclideanLin_axialMatrix]
/-- Headline equivalence between the semi-implicit LLG equation and the canonical skew-symmetric
evolution equation $\partial_t \bm{m} = \bm{W}(\bm{m}, \bm{H}) \bm{m}$ for unit $\|\bm{m}\| = 1$. -/
theorem isSemiImplicitLLG_iff_canonical {γ α : ℝ} {m H dm : EuclideanSpace ℝ (Fin 3)}
    (hm : ‖m‖ = 1) :
    IsSemiImplicitLLG γ α m H dm ↔ dm = (canonicalLLGMatrix γ α H m).toEuclideanLin m := by
  rw [isSemiImplicitLLG_iff_eq_explicitLLGRHS hm,
    toEuclideanLin_canonicalLLGMatrix_eq_explicitLLGRHS]

/-! ### Continuous Trajectory Norm Conservation and Brown's Equilibrium Equation -/

private lemma norm_eq_norm_zero_of_inner_deriv_eq_zero {m dm : ℝ → EuclideanSpace ℝ (Fin 3)}
    (horth : ∀ s, ⟪dm s, m s⟫_ℝ = 0) (hd : ∀ s, HasDerivAt m (dm s) s) (t : ℝ) :
    ‖m t‖ = ‖m 0‖ := by
  have hf : ∀ s, HasDerivAt (fun τ ↦ ‖m τ‖ ^ 2) 0 s := fun s ↦ by
    simpa only [horth s, mul_zero] using hasDerivAt_norm_sq (hd s)
  exact (sq_eq_sq₀ (norm_nonneg (m t)) (norm_nonneg (m 0))).mp <|
    is_const_of_deriv_eq_zero (fun s ↦ (hf s).differentiableAt) (fun s ↦ (hf s).deriv) t 0

/-- Exact Euclidean norm conservation along any differentiable trajectory
$\partial_t \bm{m}(t) = \bm{A}(t) \bm{m}(t)$ driven by skew-symmetric matrices
$\bm{A}(t)^T = -\bm{A}(t)$. -/
theorem norm_eq_norm_zero_of_hasDerivAt_skew {m : ℝ → EuclideanSpace ℝ (Fin 3)}
    {A : ℝ → Matrix (Fin 3) (Fin 3) ℝ} (hskew : ∀ t, (A t)ᵀ = -A t)
    (hd : ∀ t, HasDerivAt m ((A t).toEuclideanLin (m t)) t) (t : ℝ) :
    ‖m t‖ = ‖m 0‖ :=
  norm_eq_norm_zero_of_inner_deriv_eq_zero
    (fun s ↦ inner_toEuclideanLin_of_transpose_eq_neg (hskew s) (m s)) hd t
/-- Exact Euclidean norm conservation along any differentiable canonical LLG trajectory. -/
theorem norm_eq_norm_zero_of_hasDerivAt_canonicalLLG (γ α : ℝ)
    {H m : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hd : ∀ t, HasDerivAt m ((canonicalLLGMatrix γ α (H t) (m t)).toEuclideanLin (m t)) t)
    (t : ℝ) : ‖m t‖ = ‖m 0‖ :=
  norm_eq_norm_zero_of_hasDerivAt_skew
    (fun s ↦ transpose_canonicalLLGMatrix γ α (H s) (m s)) hd t
/-- Unit-sphere invariance along any differentiable canonical LLG trajectory starting at
$\|\bm{m}(0)\| = 1$. -/
theorem norm_eq_one_of_hasDerivAt_canonicalLLG (γ α : ℝ)
    {H m : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hd : ∀ t, HasDerivAt m ((canonicalLLGMatrix γ α (H t) (m t)).toEuclideanLin (m t)) t)
    (hm0 : ‖m 0‖ = 1) (t : ℝ) :
    ‖m t‖ = 1 := by rw [norm_eq_norm_zero_of_hasDerivAt_canonicalLLG γ α hd t, hm0]
/-- Unit-sphere invariance along any differentiable semi-implicit LLG trajectory starting at
$\|\bm{m}(0)\| = 1$. -/
theorem norm_eq_one_of_hasDerivAt_semiImplicitLLG {γ α : ℝ}
    {H m dm : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hllg : ∀ t, IsSemiImplicitLLG γ α (m t) (H t) (dm t))
    (hd : ∀ t, HasDerivAt m (dm t) t) (hm0 : ‖m 0‖ = 1) (t : ℝ) :
    ‖m t‖ = 1 := by
  rw [norm_eq_norm_zero_of_inner_deriv_eq_zero (fun s ↦ (hllg s).inner_self_eq_zero) hd t, hm0]
/-- Global trajectory-level equivalence between the semi-implicit LLG equation and the canonical
skew-symmetric LLG evolution equation $\partial_t \bm{m}(t) = \bm{W}(\bm{m}(t), \bm{H}(t))
\bm{m}(t)$
for any differentiable trajectory with unit initial norm $\|\bm{m}(0)\| = 1$. -/
theorem hasDerivAt_semiImplicitLLG_iff_canonical {γ α : ℝ}
    {H m dm : ℝ → EuclideanSpace ℝ (Fin 3)} (hm0 : ‖m 0‖ = 1)
    (hd : ∀ t, HasDerivAt m (dm t) t) :
    (∀ t, IsSemiImplicitLLG γ α (m t) (H t) (dm t)) ↔
      (∀ t, dm t = (canonicalLLGMatrix γ α (H t) (m t)).toEuclideanLin (m t)) := by
  constructor
  · intro hllg t
    have hmt : ‖m t‖ = 1 := norm_eq_one_of_hasDerivAt_semiImplicitLLG hllg hd hm0 t
    exact (isSemiImplicitLLG_iff_canonical hmt).mp (hllg t)
  · intro hcan t
    have hd' : ∀ s, HasDerivAt m ((canonicalLLGMatrix γ α (H s) (m s)).toEuclideanLin (m s)) s :=
      fun s ↦ (hcan s) ▸ hd s
    have hmt : ‖m t‖ = 1 := norm_eq_one_of_hasDerivAt_canonicalLLG γ α hd' hm0 t
    exact (isSemiImplicitLLG_iff_canonical hmt).mpr (hcan t)

/-- Alignment rate $\langle \bm{W}(\bm{m}, \bm{H}) \bm{m}, \bm{H} \rangle
= \alpha \beta \, \|\bm{m} \times \bm{H}\|^2$. -/
theorem inner_toEuclideanLin_canonicalLLGMatrix_field (γ α : ℝ)
    (H m : EuclideanSpace ℝ (Fin 3)) :
    ⟪(canonicalLLGMatrix γ α H m).toEuclideanLin m, H⟫_ℝ =
      α * llgBeta γ α * ‖crossVec m H‖ ^ 2 := by
  have htriple : ⟪crossVec (crossVec H m) m, H⟫_ℝ = -‖crossVec m H‖ ^ 2 := by
    rw [real_inner_comm, inner_crossVec_cyclic, crossVec_anticomm H m, inner_neg_left,
      real_inner_self_eq_norm_sq]
  rw [toEuclideanLin_canonicalLLGMatrix_eq_explicitLLGRHS, explicitLLGRHS_eq_reordered,
    inner_sub_left, inner_smul_left, inner_smul_left, inner_crossVec_self_left, htriple]
  simp only [conj_trivial]; ring
/-- Squared Euclidean norm of the canonical LLG velocity for unit $\|\bm{m}\| = 1$:
$\|\bm{W}(\bm{m}, \bm{H}) \bm{m}\|^2 = \frac{\gamma^2}{1 + \alpha^2} \|\bm{m} \times \bm{H}\|^2$. -/
theorem norm_toEuclideanLin_canonicalLLGMatrix_sq {m : EuclideanSpace ℝ (Fin 3)} (hm : ‖m‖ = 1)
    (γ α : ℝ) (H : EuclideanSpace ℝ (Fin 3)) :
    ‖(canonicalLLGMatrix γ α H m).toEuclideanLin m‖ ^ 2 =
      (γ ^ 2 / (1 + α ^ 2)) * ‖crossVec m H‖ ^ 2 := by
  set u := crossVec H m
  have hv_norm : ‖crossVec u m‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [norm_crossVec_sq, hm, inner_crossVec_self_right]; ring
  have horth : ⟪llgBeta γ α • u, -(α * llgBeta γ α) • crossVec u m⟫_ℝ = 0 := by
    rw [inner_smul_left, neg_smul, inner_neg_right, inner_smul_right, inner_self_crossVec]; simp
  rw [toEuclideanLin_canonicalLLGMatrix_eq_explicitLLGRHS, explicitLLGRHS_eq_reordered,
    sub_eq_add_neg, ← neg_smul, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth,
    ← sq, ← sq, norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs, hv_norm, show u = -crossVec m H from crossVec_anticomm H m, norm_neg,
    llgBeta_def]
  field_simp [one_add_sq_ne_zero α]
/-- Brown's equilibrium equation for the canonical LLG form: when $\gamma \ne 0$,
$\bm{W}(\bm{m}, \bm{H}) \bm{m} = \bm{0} \iff \bm{m} \times \bm{H} = \bm{0}$. -/
theorem toEuclideanLin_canonicalLLGMatrix_eq_zero_iff {γ : ℝ} (hγ : γ ≠ 0) (α : ℝ)
    (H m : EuclideanSpace ℝ (Fin 3)) :
    (canonicalLLGMatrix γ α H m).toEuclideanLin m = 0 ↔ crossVec m H = 0 := by
  rw [toEuclideanLin_canonicalLLGMatrix_eq_explicitLLGRHS, explicitLLGRHS_eq_reordered,
    show llgBeta γ α • crossVec H m - (α * llgBeta γ α) • crossVec (crossVec H m) m =
      llgBeta γ α • (crossVec H m - α • crossVec (crossVec H m) m) by
        rw [smul_sub, smul_smul, mul_comm],
    smul_eq_zero_iff_right (llgBeta_ne_zero hγ α)]
  refine ⟨fun h ↦ ?_,
    fun h ↦ by simp [show crossVec H m = 0 by rw [crossVec_anticomm, h, neg_zero]]⟩
  have hinner : ⟪crossVec H m - α • crossVec (crossVec H m) m, crossVec H m⟫_ℝ = 0 := by
    rw [h, inner_zero_left]
  rw [inner_sub_left, inner_smul_left, inner_crossVec_self_left, conj_trivial, mul_zero,
    sub_zero, real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at hinner
  rw [crossVec_anticomm m H, hinner, neg_zero]
/-- Brown's equilibrium equation for the semi-implicit LLG form: when $\gamma \ne 0$,
`IsSemiImplicitLLG γ α m H 0 ↔ crossVec m H = 0`. -/
theorem isSemiImplicitLLG_zero_iff {γ : ℝ} (hγ : γ ≠ 0) (α : ℝ)
    (m H : EuclideanSpace ℝ (Fin 3)) :
    IsSemiImplicitLLG γ α m H 0 ↔ crossVec m H = 0 := by
  rw [isSemiImplicitLLG_iff, map_zero, smul_zero, add_zero, eq_comm, neg_smul, neg_eq_zero,
    smul_eq_zero_iff_right hγ]
/-- Non-vacuity witness on the damped-precession benchmark $\bm{m} = [1, 0, 0]^T$,
$\bm{H} = [0, 0, H_3]^T$ ($H_3 > 0$, $\gamma > 0$, $\alpha > 0$). -/
theorem exists_damped_precession_state {γ α H₃ : ℝ} (hγ : 0 < γ) (hα : 0 < α) (hH : 0 < H₃) :
    let m := vec3 1 0 0; let H := vec3 0 0 H₃
    let dm := (canonicalLLGMatrix γ α H m).toEuclideanLin m
    ‖m‖ = 1 ∧ IsSemiImplicitLLG γ α m H dm ∧ dm ≠ 0 ∧ ⟪dm, m⟫_ℝ = 0 ∧ 0 < ⟪dm, H⟫_ℝ := by
  intro m H dm
  have hm : ‖m‖ = 1 := by simp [m, norm_vec3]
  have hllg : IsSemiImplicitLLG γ α m H dm := (isSemiImplicitLLG_iff_canonical hm).mpr rfl
  have hcross_ne : crossVec m H ≠ 0 := by
    intro hc; have h1 : crossVec m H 1 = -H₃ := by simp [m, H]
    rw [hc, PiLp.zero_apply] at h1; linarith
  have hdm_ne : dm ≠ 0 := fun h0 ↦
    hcross_ne ((toEuclideanLin_canonicalLLGMatrix_eq_zero_iff hγ.ne' α H m).mp h0)
  have halign : 0 < ⟪dm, H⟫_ℝ := by
    rw [inner_toEuclideanLin_canonicalLLGMatrix_field]
    exact mul_pos (mul_pos hα (llgBeta_pos hγ α)) (sq_pos_of_pos (norm_pos_iff.mpr hcross_ne))
  exact ⟨hm, hllg, hdm_ne, hllg.inner_self_eq_zero, halign⟩

end Papers.arxiv_2601_16122
