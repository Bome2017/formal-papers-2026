module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Grundbacher, Tomasz Kobos,
   "John-type decompositions for affinely-optimal positions of convex bodies", arXiv:2602.14847
   (v1), https://arxiv.org/abs/2602.14847. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2602_14847.Defs
public import Mathlib.Analysis.InnerProductSpace.Spectrum

import PaperLib.Geometry.Convex.SmoothBody
import Mathlib.Analysis.MeanInequalities

/-!
# The Mean Ellipsoid Theorem and Spectral Diagonalization of Ellipsoids

Formalizes Section 4 (`sec:meanellipsoid`, lines 1193–1672 of
`John-TypeDecompositionsForAffinely-OptimalPositionsOfConvexBodies.tex`, `arXiv:2602.14847v1`),
covering spectral diagonalization and support/gauge representations of ellipsoids,
`\eqref{eq:ineq_alpha1}`–`\eqref{eq:ineq_alpha2}`, `lem:inner_mean_ellipsoid`,
`fig:example_outer`, `lem:technical`, `lem:outer_mean_ellipsoid`, and
`thm:general_mean_ellipsoid`.
-/

public section

namespace Papers.arxiv_2602_14847

open InnerProductSpace Metric Module Set
open scoped InnerProductSpace Pointwise RealInnerProductSpace Topology

/-! ### Diagonalized Ellipsoids, Operators, Support Functions, and Spectral Diagonalization -/

section DiagEllipsoids

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma inner_sum_basis_coord {ι : Type*} [Fintype ι]
    (v : OrthonormalBasis ι ℝ E) (c : ι → ℝ) (j : ι) :
    ⟪∑ i : ι, c i • v i, v j⟫_ℝ = c j := by
  classical
  rw [sum_inner, Finset.sum_eq_single j]
  · simp [real_inner_smul_left, v.orthonormal.1 j]
  · intro i _ hij; rw [real_inner_smul_left, v.orthonormal.2 hij, mul_zero]
  · intro hj; exact False.elim (hj (Finset.mem_univ j))

private lemma norm_sq_eq_sum_inner_sq {ι : Type*} [Fintype ι]
    (v : OrthonormalBasis ι ℝ E) (x : E) : ‖x‖ ^ 2 = ∑ i : ι, ⟪x, v i⟫_ℝ ^ 2 := by
  simpa [Real.norm_eq_abs, sq_abs, real_inner_comm] using (v.sum_sq_norm_inner_right x).symm

omit [InnerProductSpace ℝ E] in
private lemma frontier_vadd_eq (c : E) (S : Set E) : frontier (c +ᵥ S) = c +ᵥ frontier S := by
  have hEq (T : Set E) : (Homeomorph.addLeft c) '' T = c +ᵥ T := by
    ext z; simp only [mem_image, mem_vadd_set, Homeomorph.coe_addLeft, vadd_eq_add]
  rw [← hEq S, ← hEq (frontier S), (Homeomorph.addLeft c).image_frontier S]

private lemma frontier_smul_pos_eq {r : ℝ} (hr : 0 < r) (S : Set E) :
    frontier (r • S) = r • frontier S := by
  simpa [Set.image_smul] using ((Homeomorph.smulOfNeZero r hr.ne').image_frontier S).symm

private lemma sq_le_one_of_nonneg {a : ℝ} (ha : 0 ≤ a) : a ^ 2 ≤ 1 ↔ a ≤ 1 := by
  simp [abs_of_nonneg ha]

/-- Diagonal linear operator `x ↦ ∑ i, (β i * ⟪x, v i⟫) • v i` in an orthonormal basis `v`. -/
noncomputable def diagOp {ι : Type*} [Fintype ι]
    (v : OrthonormalBasis ι ℝ E) (β : ι → ℝ) : E →ₗ[ℝ] E where
  toFun x := ∑ i : ι, (β i * ⟪x, v i⟫_ℝ) • v i
  map_add' x y := by simp only [inner_add_left, mul_add, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [RingHom.id_apply, real_inner_smul_left, Finset.smul_sum, smul_smul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring_nf

@[simp]
theorem diagOp_apply {ι : Type*} [Fintype ι] (v : OrthonormalBasis ι ℝ E)
    (β : ι → ℝ) (x : E) : diagOp v β x = ∑ i : ι, (β i * ⟪x, v i⟫_ℝ) • v i := (rfl)

/-- Bilinear form evaluation of `diagOp v β`. -/
theorem inner_diagOp_eq {ι : Type*} [Fintype ι] (v : OrthonormalBasis ι ℝ E)
    (β : ι → ℝ) (x y : E) : ⟪x, diagOp v β y⟫_ℝ = ∑ i : ι, β i * ⟪x, v i⟫_ℝ * ⟪y, v i⟫_ℝ := by
  rw [diagOp_apply, inner_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_smul_right]; ring

/-- `diagOp v β` is symmetric. -/
theorem diagOp_isSymmetric {ι : Type*} [Fintype ι] (v : OrthonormalBasis ι ℝ E)
    (β : ι → ℝ) : (diagOp v β).IsSymmetric := fun x y ↦ by
  rw [real_inner_comm, inner_diagOp_eq, inner_diagOp_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- `diagOp v β` is positive definite when `β i > 0` for all `i`. -/
theorem inner_diagOp_pos {ι : Type*} [Fintype ι] (v : OrthonormalBasis ι ℝ E)
    {β : ι → ℝ} (hβ : ∀ i, 0 < β i) {x : E} (hx : x ≠ 0) : 0 < ⟪x, diagOp v β x⟫_ℝ := by
  rw [inner_diagOp_eq]
  have hne : ∃ i : ι, ⟪x, v i⟫_ℝ ≠ 0 := by
    by_contra hall; push Not at hall; apply hx; rw [← v.sum_repr' x]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [real_inner_comm, hall i, zero_smul]
  obtain ⟨i₀, hi₀⟩ := hne
  refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · rw [mul_assoc, ← sq]; exact mul_nonneg (hβ i).le (sq_nonneg _)
  · rw [mul_assoc, ← sq]; exact mul_pos (hβ i₀) (sq_pos_of_ne_zero hi₀)

/-- Linear equivalence sending `x` to `∑ i, (α i * ⟪x, v i⟫) • v i` for nonzero `α`. -/
noncomputable def diagLinearEquiv {ι : Type*} [Fintype ι]
    (v : OrthonormalBasis ι ℝ E) (α : ι → ℝ) (hα : ∀ i, α i ≠ 0) : E ≃ₗ[ℝ] E where
  toLinearMap := diagOp v α
  invFun := diagOp v (fun i ↦ (α i)⁻¹)
  left_inv x := by
    change ∑ i : ι, ((α i)⁻¹ * ⟪∑ j : ι, (α j * ⟪x, v j⟫_ℝ) • v j, v i⟫_ℝ) • v i = x
    exact (Finset.sum_congr rfl fun i _ ↦ by
      rw [inner_sum_basis_coord, ← mul_assoc, inv_mul_cancel₀ (hα i), one_mul,
        real_inner_comm]).trans (v.sum_repr' x)
  right_inv y := by
    change ∑ i : ι, (α i * ⟪∑ j : ι, ((α j)⁻¹ * ⟪y, v j⟫_ℝ) • v j, v i⟫_ℝ) • v i = y
    exact (Finset.sum_congr rfl fun i _ ↦ by
      rw [inner_sum_basis_coord, ← mul_assoc, mul_inv_cancel₀ (hα i), one_mul,
        real_inner_comm]).trans (v.sum_repr' y)

@[simp]
theorem diagLinearEquiv_apply {ι : Type*} [Fintype ι] (v : OrthonormalBasis ι ℝ E)
    (α : ι → ℝ) (hα : ∀ i, α i ≠ 0) (x : E) :
    diagLinearEquiv v α hα x = ∑ i : ι, (α i * ⟪x, v i⟫_ℝ) • v i := (rfl)

@[simp]
theorem diagLinearEquiv_symm_apply {ι : Type*} [Fintype ι] (v : OrthonormalBasis ι ℝ E)
    (α : ι → ℝ) (hα : ∀ i, α i ≠ 0) (y : E) :
    (diagLinearEquiv v α hα).symm y = ∑ i : ι, ((α i)⁻¹ * ⟪y, v i⟫_ℝ) • v i := (rfl)

private lemma norm_sq_diagLinearEquiv_symm {ι : Type*} [Fintype ι]
    (v : OrthonormalBasis ι ℝ E) (α : ι → ℝ) (hα : ∀ i, α i ≠ 0) (x : E) :
    ‖(diagLinearEquiv v α hα).symm x‖ ^ 2 = ∑ i : ι, ⟪x, v i⟫_ℝ ^ 2 / α i ^ 2 := by
  rw [norm_sq_eq_sum_inner_sq v]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [diagLinearEquiv_symm_apply, inner_sum_basis_coord, mul_pow, inv_pow, div_eq_inv_mul]

/-- A diagonalized ellipsoid with positive semi-axes equals `T '' closedBall 0 1`. -/
theorem diagEllipsoid_eq_image_closedBall {ι : Type*} [Fintype ι]
    (v : OrthonormalBasis ι ℝ E) {α : ι → ℝ} (hα : ∀ i, 0 < α i) :
    diagEllipsoid v α = diagLinearEquiv v α (fun i ↦ (hα i).ne') '' closedBall (0 : E) 1 := by
  let T := diagLinearEquiv v α (fun i ↦ (hα i).ne')
  ext x; rw [mem_diagEllipsoid_iff]
  refine ⟨fun hx ↦ ⟨T.symm x, ?_, T.apply_symm_apply x⟩, fun ⟨y, hy, hyx⟩ ↦ ?_⟩
  · rw [mem_closedBall_zero_iff, ← sq_le_one_of_nonneg (norm_nonneg _),
      norm_sq_diagLinearEquiv_symm]; exact hx
  · rw [← hyx, ← norm_sq_diagLinearEquiv_symm v α (fun i ↦ (hα i).ne'), T.symm_apply_apply]
    exact (sq_le_one_of_nonneg (norm_nonneg y)).mpr (mem_closedBall_zero_iff.mp hy)

/-- Every diagonalized ellipsoid with positive semi-axes is an affine ellipsoid. -/
theorem diagEllipsoid_isEllipsoid {ι : Type*} [Fintype ι]
    (v : OrthonormalBasis ι ℝ E) {α : ι → ℝ} (hα : ∀ i, 0 < α i) :
    Convex.IsEllipsoid (diagEllipsoid v α) :=
  ⟨(diagLinearEquiv v α (fun i ↦ (hα i).ne')).toAffineEquiv,
    by simpa using diagEllipsoid_eq_image_closedBall v hα⟩

private noncomputable def diagCoordMap {ι : Type*} [Fintype ι]
    (v : OrthonormalBasis ι ℝ E) (α : ι → ℝ) : E →L[ℝ] EuclideanSpace ℝ ι :=
  have : FiniteDimensional ℝ E := v.repr.symm.toLinearEquiv.finiteDimensional
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 fun i ↦ ⟪x, v i⟫_ℝ / α i
      map_add' := fun x y ↦ by ext i; simp [inner_add_left, add_div]
      map_smul' := fun c x ↦ by ext i; simp [real_inner_smul_left, mul_div_assoc] }

private lemma diagEllipsoid_eq_preimage_closedBall {ι : Type*} [Fintype ι]
    (v : OrthonormalBasis ι ℝ E) (α : ι → ℝ) :
    diagEllipsoid v α = diagCoordMap v α ⁻¹' closedBall (0 : EuclideanSpace ℝ ι) 1 := by
  ext x; rw [mem_diagEllipsoid_iff, mem_preimage, mem_closedBall_zero_iff,
    ← sq_le_one_of_nonneg (norm_nonneg _), EuclideanSpace.real_norm_sq_eq]
  rw [show ∑ i : ι, (diagCoordMap v α x).ofLp i ^ 2 = ∑ i : ι, ⟪x, v i⟫_ℝ ^ 2 / α i ^ 2 from
    Finset.sum_congr rfl fun i _ ↦ by dsimp [diagCoordMap]; rw [div_pow]]

/-- Every diagonalized ellipsoid is convex. -/
theorem diagEllipsoid_convex {ι : Type*} [Fintype ι] (v : OrthonormalBasis ι ℝ E) (α : ι → ℝ) :
    Convex ℝ (diagEllipsoid v α) :=
  diagEllipsoid_eq_preimage_closedBall v α ▸
    (convex_closedBall (0 : EuclideanSpace ℝ ι) 1).linear_preimage (diagCoordMap v α).toLinearMap

/-- Every diagonalized ellipsoid is closed. -/
theorem diagEllipsoid_isClosed {ι : Type*} [Fintype ι] (v : OrthonormalBasis ι ℝ E) (α : ι → ℝ) :
    IsClosed (diagEllipsoid v α) :=
  diagEllipsoid_eq_preimage_closedBall v α ▸
    isClosed_closedBall.preimage (diagCoordMap v α).continuous

/-- Every diagonalized ellipsoid with positive semi-axes is compact. -/
theorem diagEllipsoid_isCompact {ι : Type*} [Fintype ι]
    (v : OrthonormalBasis ι ℝ E) {α : ι → ℝ} (hα : ∀ i, 0 < α i) :
    IsCompact (diagEllipsoid v α) := by
  have : FiniteDimensional ℝ E := v.repr.symm.toLinearEquiv.finiteDimensional
  rw [diagEllipsoid_eq_image_closedBall v hα]
  exact (isCompact_closedBall (0 : E) 1).image
    (diagLinearEquiv v α (fun i ↦ (hα i).ne')).continuous_of_finiteDimensional

/-- The origin lies in the interior of any diagonalized ellipsoid with positive semi-axes. -/
theorem zero_mem_interior_diagEllipsoid {ι : Type*} [Fintype ι]
    (v : OrthonormalBasis ι ℝ E) {α : ι → ℝ} (hα : ∀ i, 0 < α i) :
    (0 : E) ∈ interior (diagEllipsoid v α) := by
  have : FiniteDimensional ℝ E := v.repr.symm.toLinearEquiv.finiteDimensional
  let T := (diagLinearEquiv v α (fun i ↦ (hα i).ne')).toContinuousLinearEquiv
  rw [diagEllipsoid_eq_image_closedBall v hα]
  change (0 : E) ∈ interior (T.toHomeomorph '' closedBall (0 : E) 1)
  rw [← T.toHomeomorph.image_interior]
  exact ⟨0, mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds 0 one_pos), map_zero T⟩

/-- Topological boundary of a diagonalized ellipsoid with positive semi-axes. -/
theorem frontier_diagEllipsoid {ι : Type*} [Fintype ι]
    (v : OrthonormalBasis ι ℝ E) {α : ι → ℝ} (hα : ∀ i, 0 < α i) :
    frontier (diagEllipsoid v α) = {x : E | ∑ i : ι, ⟪x, v i⟫_ℝ ^ 2 / α i ^ 2 = 1} := by
  have : FiniteDimensional ℝ E := v.repr.symm.toLinearEquiv.finiteDimensional
  let T := diagLinearEquiv v α (fun i ↦ (hα i).ne')
  let Th := T.toContinuousLinearEquiv.toHomeomorph
  rw [diagEllipsoid_eq_image_closedBall v hα]
  change frontier (Th '' closedBall (0 : E) 1) = _
  rw [← Th.image_frontier, frontier_closedBall (0 : E) one_ne_zero]
  ext x; simp only [mem_image, mem_sphere_zero_iff_norm, Set.mem_ofPred_eq]
  refine ⟨?_, fun hx ↦ ⟨T.symm x, ?_, T.apply_symm_apply x⟩⟩
  · rintro ⟨y, hy, rfl⟩
    have h1 := norm_sq_diagLinearEquiv_symm v α (fun i ↦ (hα i).ne') (Th y)
    rw [show Th y = T y from rfl] at h1 ⊢; rw [T.symm_apply_apply] at h1; rw [← h1, hy, one_pow]
  · have h1 := (norm_sq_diagLinearEquiv_symm v α (fun i ↦ (hα i).ne') x).trans hx
    nlinarith [norm_nonneg (T.symm x)]

/-- Quadratic-form and Minkowski-gauge representation of a diagonalized ellipsoid. -/
theorem diagEllipsoid_eq_setOf_inner_le_one {ι : Type*} [Fintype ι]
    (v : OrthonormalBasis ι ℝ E) {α : ι → ℝ} (hα : ∀ i, 0 < α i) :
    let S := diagOp v (fun i ↦ (α i ^ 2)⁻¹)
    S.IsSymmetric ∧ (∀ x ≠ 0, 0 < ⟪x, S x⟫_ℝ) ∧
      diagEllipsoid v α = {x : E | ⟪x, S x⟫_ℝ ≤ 1} ∧
      ∀ x : E, gauge (diagEllipsoid v α) x ^ 2 = ⟪x, S x⟫_ℝ := by
  intro S
  have hS_inner (x : E) : ⟪x, S x⟫_ℝ = ∑ i : ι, ⟪x, v i⟫_ℝ ^ 2 / α i ^ 2 := by
    rw [inner_diagOp_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [div_eq_inv_mul, mul_assoc, ← sq]
  refine ⟨diagOp_isSymmetric v _,
    fun x hx ↦ inner_diagOp_pos v (fun i ↦ inv_pos.mpr (sq_pos_of_pos (hα i))) hx,
    by ext x; rw [mem_diagEllipsoid_iff, Set.mem_ofPred_eq, hS_inner], fun x ↦ ?_⟩
  let T := diagLinearEquiv v α (fun i ↦ (hα i).ne')
  have hgauge_eq : gauge (diagEllipsoid v α) x = gauge (closedBall (0 : E) 1) (T.symm x) := by
    rw [diagEllipsoid_eq_image_closedBall v hα, gauge_def, gauge_def]
    congr 1; ext r; refine and_congr_right fun hr ↦ ?_
    change x ∈ r • (T '' closedBall (0 : E) 1) ↔ T.symm x ∈ r • closedBall (0 : E) 1
    rw [mem_smul_set_iff_inv_smul_mem₀ hr.ne', mem_smul_set_iff_inv_smul_mem₀ hr.ne', ← map_smul]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ by rwa [← hyx, T.symm_apply_apply],
      fun hy ↦ ⟨T.symm (r⁻¹ • x), hy, T.apply_symm_apply _⟩⟩
  rw [hgauge_eq, gauge_closedBall zero_le_one, div_one, hS_inner]
  exact norm_sq_diagLinearEquiv_symm v α (fun i ↦ (hα i).ne') x

/-- Uniform quadratic-form bound for `meanEllipsoid v α lam` across `lam ∈ [0, 1]`. -/
theorem inner_diagOp_bound {ι : Type*} [Fintype ι] (v : OrthonormalBasis ι ℝ E)
    {α : ι → ℝ} (hα : ∀ i, 0 < α i) :
    ∃ C : ℝ, 1 < C ∧ ∀ lam ∈ Icc (0 : ℝ) 1, ∀ x : E,
      ⟪x, diagOp v (fun i ↦ ((α i ^ lam) ^ 2)⁻¹) x⟫_ℝ ≤ C * ‖x‖ ^ 2 := by
  have hsum_nn : 0 ≤ ∑ i : ι, max 1 ((α i ^ 2)⁻¹) :=
    Finset.sum_nonneg fun i _ ↦ le_trans zero_le_one (le_max_left (1 : ℝ) ((α i ^ 2)⁻¹))
  refine ⟨2 + ∑ i : ι, max 1 ((α i ^ 2)⁻¹), by linarith, fun lam hlam x ↦ ?_⟩
  rw [inner_diagOp_eq]
  calc ∑ i : ι, ((α i ^ lam) ^ 2)⁻¹ * ⟪x, v i⟫_ℝ * ⟪x, v i⟫_ℝ
      = ∑ i : ι, ((α i ^ lam) ^ 2)⁻¹ * ⟪x, v i⟫_ℝ ^ 2 := Finset.sum_congr rfl fun i _ ↦ by ring
    _ ≤ ∑ i : ι, max 1 ((α i ^ 2)⁻¹) * ⟪x, v i⟫_ℝ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (by
          rcases le_or_gt 1 (α i) with h1 | h1
          · exact (inv_le_one_of_one_le₀ (by nlinarith [Real.one_le_rpow h1 hlam.1])).trans
              (le_max_left _ _)
          · have hr : α i ≤ α i ^ lam := by
              simpa using Real.rpow_le_rpow_of_exponent_ge (hα i) h1.le hlam.2
            exact (inv_anti₀ (sq_pos_of_pos (hα i))
              (by nlinarith [hα i, Real.rpow_pos_of_pos (hα i) lam])).trans (le_max_right _ _))
          (sq_nonneg _)
    _ ≤ (∑ i : ι, max 1 ((α i ^ 2)⁻¹)) * ‖x‖ ^ 2 := by
        rw [norm_sq_eq_sum_inner_sq v x, Finset.sum_mul]
        exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun j _ ↦ sq_nonneg ⟪x, v j⟫_ℝ) (Finset.mem_univ i))
          (le_trans zero_le_one (le_max_left _ _))
    _ ≤ (2 + ∑ i : ι, max 1 ((α i ^ 2)⁻¹)) * ‖x‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

private lemma sqrt_weighted_pos {ι : Type*} [Fintype ι] (v : OrthonormalBasis ι ℝ E)
    {α : ι → ℝ} (hα : ∀ i, 0 < α i) {a : E} (ha : a ≠ 0) :
    0 < √(∑ i : ι, α i ^ 2 * ⟪a, v i⟫_ℝ ^ 2) := by
  refine Real.sqrt_pos.mpr (lt_of_le_of_ne
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) fun h0 ↦ ha ?_)
  have hz := (Finset.sum_eq_zero_iff_of_nonneg
    fun i _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)).mp h0.symm
  rw [← v.sum_repr' a]
  exact Finset.sum_eq_zero fun i _ ↦ by
    have havi : ⟪a, v i⟫_ℝ = 0 := sq_eq_zero_iff.mp
      ((mul_eq_zero.mp (hz i (Finset.mem_univ i))).resolve_left (sq_pos_of_pos (hα i)).ne')
    rw [real_inner_comm, havi, zero_smul]

/-- Upper bound for the inner product of `a` with any point of `diagEllipsoid v α`. -/
theorem diagEllipsoid_inner_le {ι : Type*} [Fintype ι] (v : OrthonormalBasis ι ℝ E)
    {α : ι → ℝ} (hα : ∀ i, 0 < α i) (a : E) {x : E} (hx : x ∈ diagEllipsoid v α) :
    ⟪a, x⟫_ℝ ≤ √(∑ i : ι, α i ^ 2 * ⟪a, v i⟫_ℝ ^ 2) := by
  rw [mem_diagEllipsoid_iff] at hx
  have hinner : ⟪a, x⟫_ℝ = ∑ i : ι, (α i * ⟪a, v i⟫_ℝ) * (⟪x, v i⟫_ℝ / α i) := by
    rw [← v.sum_inner_mul_inner a x]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm (v i) x]; field_simp [(hα i).ne']
  have hcs : ⟪a, x⟫_ℝ ^ 2 ≤
      (∑ i : ι, α i ^ 2 * ⟪a, v i⟫_ℝ ^ 2) * (∑ i : ι, ⟪x, v i⟫_ℝ ^ 2 / α i ^ 2) := by
    rw [hinner]; simpa [mul_pow, div_pow] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i ↦ α i * ⟪a, v i⟫_ℝ) (fun i ↦ ⟪x, v i⟫_ℝ / α i)
  exact Real.le_sqrt_of_sq_le (hcs.trans (mul_le_of_le_one_right
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) hx))

/-- Characterization of equality in the support bound of `diagEllipsoid v α` for `a ≠ 0`. -/
theorem mem_diagEllipsoid_inner_eq_iff {ι : Type*} [Fintype ι] (v : OrthonormalBasis ι ℝ E)
    {α : ι → ℝ} (hα : ∀ i, 0 < α i) {a : E} (ha : a ≠ 0) {x : E}
    (hx : x ∈ diagEllipsoid v α) :
    ⟪a, x⟫_ℝ = √(∑ i : ι, α i ^ 2 * ⟪a, v i⟫_ℝ ^ 2) ↔
      x = (√(∑ i : ι, α i ^ 2 * ⟪a, v i⟫_ℝ ^ 2))⁻¹ •
        ∑ i : ι, (α i ^ 2 * ⟪a, v i⟫_ℝ) • v i := by
  set s : ℝ := √(∑ i : ι, α i ^ 2 * ⟪a, v i⟫_ℝ ^ 2)
  have hs_pos : 0 < s := sqrt_weighted_pos v hα ha
  have hs_sq : s ^ 2 = ∑ i : ι, α i ^ 2 * ⟪a, v i⟫_ℝ ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
  refine ⟨fun heq ↦ ?_, fun h ↦ ?_⟩
  · rw [mem_diagEllipsoid_iff] at hx
    let u : ι → ℝ := fun i ↦ α i * ⟪a, v i⟫_ℝ; let w : ι → ℝ := fun i ↦ ⟪x, v i⟫_ℝ / α i
    have hzero : ∑ i : ι, (s⁻¹ * u i - w i) ^ 2 = 0 := by
      have hexp : ∑ i : ι, (s⁻¹ * u i - w i) ^ 2 =
          s⁻¹ ^ 2 * (∑ i : ι, u i ^ 2) - 2 * s⁻¹ * (∑ i : ι, u i * w i) + ∑ i : ι, w i ^ 2 := by
        simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_pow, ← Finset.mul_sum]
        congr 1; congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      have hu_sq : ∑ i : ι, u i ^ 2 = s ^ 2 :=
        hs_sq ▸ Finset.sum_congr rfl fun i _ ↦ by dsimp [u]; ring
      have huw : ∑ i : ι, u i * w i = s := by
        rw [← heq, ← v.sum_inner_mul_inner a x]
        exact Finset.sum_congr rfl fun i _ ↦ by
          dsimp [u, w]; rw [real_inner_comm (v i) x]; field_simp [(hα i).ne']
      rw [hu_sq, huw, show s⁻¹ ^ 2 * s ^ 2 = 1 by field_simp [hs_pos.ne'],
        show 2 * s⁻¹ * s = 2 by field_simp [hs_pos.ne']] at hexp
      have hw_sq : ∑ i : ι, w i ^ 2 ≤ 1 := by simpa [w, div_pow] using hx
      linarith [Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ sq_nonneg (s⁻¹ * u i - w i)]
    rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _] at hzero
    rw [← v.sum_repr' x, Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi := congrArg (· * α i) (sub_eq_zero.mp (sq_eq_zero_iff.mp
      (hzero i (Finset.mem_univ i))))
    dsimp [u, w] at hi; rw [div_mul_cancel₀ _ (hα i).ne'] at hi
    rw [real_inner_comm, ← hi, smul_smul]; congr 1; ring
  · rw [h, real_inner_smul_right, inner_sum]
    have hsum : ∑ i : ι, ⟪a, (α i ^ 2 * ⟪a, v i⟫_ℝ) • v i⟫_ℝ = s ^ 2 := by
      rw [hs_sq]; exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_smul_right]; ring
    rw [hsum]; field_simp [hs_pos.ne']

/-- Support function of `diagEllipsoid v α` with attainment and equality characterization. -/
theorem diagEllipsoid_support {ι : Type*} [Fintype ι] (v : OrthonormalBasis ι ℝ E)
    {α : ι → ℝ} (hα : ∀ i, 0 < α i) (a : E) :
    (∀ x ∈ diagEllipsoid v α, ⟪a, x⟫_ℝ ≤ √(∑ i : ι, α i ^ 2 * ⟪a, v i⟫_ℝ ^ 2)) ∧
      (∃ x ∈ diagEllipsoid v α, ⟪a, x⟫_ℝ = √(∑ i : ι, α i ^ 2 * ⟪a, v i⟫_ℝ ^ 2)) ∧
      (a ≠ 0 → ∀ x ∈ diagEllipsoid v α,
        ⟪a, x⟫_ℝ = √(∑ i : ι, α i ^ 2 * ⟪a, v i⟫_ℝ ^ 2) ↔
          x = (√(∑ i : ι, α i ^ 2 * ⟪a, v i⟫_ℝ ^ 2))⁻¹ •
            ∑ i : ι, (α i ^ 2 * ⟪a, v i⟫_ℝ) • v i) := by
  refine ⟨fun x hx ↦ diagEllipsoid_inner_le v hα a hx, ?_,
    fun ha x hx ↦ mem_diagEllipsoid_inner_eq_iff v hα ha hx⟩
  by_cases ha : a = 0
  · exact ⟨0, zero_mem_diagEllipsoid v α, by simp [ha]⟩
  · set s : ℝ := √(∑ i : ι, α i ^ 2 * ⟪a, v i⟫_ℝ ^ 2)
    let x := s⁻¹ • ∑ i : ι, (α i ^ 2 * ⟪a, v i⟫_ℝ) • v i
    have hs_pos : 0 < s := sqrt_weighted_pos v hα ha
    have hs_sq : s ^ 2 = ∑ i : ι, α i ^ 2 * ⟪a, v i⟫_ℝ ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
    have hx_mem : x ∈ diagEllipsoid v α := by
      rw [mem_diagEllipsoid_iff]
      calc ∑ i : ι, ⟪x, v i⟫_ℝ ^ 2 / α i ^ 2
          = ∑ i : ι, (s⁻¹ * (α i ^ 2 * ⟪a, v i⟫_ℝ)) ^ 2 / α i ^ 2 :=
            Finset.sum_congr rfl fun i _ ↦ by
              dsimp [x]; rw [real_inner_smul_left, inner_sum_basis_coord]
        _ = s⁻¹ ^ 2 * s ^ 2 := by
            rw [hs_sq, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hai : α i ^ 2 ≠ 0 := pow_ne_zero 2 (hα i).ne'; field_simp
        _ ≤ 1 := by rw [← mul_pow, inv_mul_cancel₀ hs_pos.ne', one_pow]
    exact ⟨x, hx_mem, (mem_diagEllipsoid_inner_eq_iff v hα ha hx_mem).mpr rfl⟩

/-- Spectral diagonalization: every origin-centered ellipsoid `T '' closedBall 0 1` in a
finite-dimensional real inner product space equals `diagEllipsoid v α`. -/
theorem exists_diagEllipsoid_eq_of_isEllipsoid [FiniteDimensional ℝ E] (T : E ≃ₗ[ℝ] E) :
    ∃ (v : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
      (α : Fin (Module.finrank ℝ E) → ℝ),
      (∀ i, 0 < α i) ∧ diagEllipsoid v α = T '' closedBall (0 : E) 1 := by
  obtain ⟨P, ⟨hP_symm, hP_pos, hP_eq⟩, -⟩ := Convex.IsEllipsoid.eq_setOf_inner_le_one T rfl
  let v := hP_symm.eigenvectorBasis rfl; let lam := hP_symm.eigenvalues rfl
  have hlam : ∀ i, 0 < lam i := fun i ↦
    eigenvalue_pos_of_pos (hP_symm.hasEigenvalue_eigenvalues rfl i) hP_pos
  let α : Fin (Module.finrank ℝ E) → ℝ := fun i ↦ (√(lam i))⁻¹
  refine ⟨v, α, fun i ↦ inv_pos.mpr (Real.sqrt_pos.mpr (hlam i)), ?_⟩
  rw [hP_eq]; ext x; rw [mem_diagEllipsoid_iff, Set.mem_ofPred_eq]
  have hPx : P x = ∑ i, (lam i * ⟪x, v i⟫_ℝ) • v i := by
    conv_lhs => rw [← v.sum_repr' x, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, hP_symm.apply_eigenvectorBasis rfl i, real_inner_comm, smul_smul]
    simp only [v, lam, RCLike.ofReal_real_eq_id, id_eq]; congr 1; ring
  rw [hPx, inner_sum]
  refine iff_of_eq (congrArg (· ≤ 1) (Finset.sum_congr rfl fun i _ ↦ ?_))
  have hα_sq : α i ^ 2 = (lam i)⁻¹ := by dsimp [α]; rw [inv_pow, Real.sq_sqrt (hlam i).le]
  rw [real_inner_smul_right, hα_sq, div_inv_eq_mul]; ring

end DiagEllipsoids

/-! ### Scalar Power Inequalities and Lemma `lem:inner_mean_ellipsoid` -/

section InnerMeanEllipsoid

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Inequality `\eqref{eq:ineq_alpha1}`: `α ^ λ ≤ 1 - λ + λ * α` for `α > 0`, `λ ∈ [0, 1]`. -/
theorem rpow_le_one_sub_add_mul {α lam : ℝ} (hα : 0 < α) (hlam : lam ∈ Icc (0 : ℝ) 1) :
    α ^ lam ≤ 1 - lam + lam * α := by
  simpa [Real.one_rpow, mul_one] using Real.geom_mean_le_arith_mean2_weighted
    (sub_nonneg.mpr hlam.2) hlam.1 zero_le_one hα.le (sub_add_cancel 1 lam)

/-- Equality characterization for `\eqref{eq:ineq_alpha1}`. -/
theorem rpow_eq_one_sub_add_mul_iff {α lam : ℝ} (hα : 0 < α) (hlam : lam ∈ Icc (0 : ℝ) 1) :
    α ^ lam = 1 - lam + lam * α ↔ (lam = 0 ∨ lam = 1) ∨ α = 1 := by
  have h := Real.geom_mean_eq_arith_mean2_weighted_iff_of_nonneg (sub_nonneg.mpr hlam.2) hlam.1
    zero_le_one hα.le (sub_add_cancel 1 lam)
  simp only [Real.one_rpow, one_mul, mul_one] at h; rw [h, sub_eq_zero]; tauto

private lemma geom_mean_rpow_one {α lam : ℝ} (hα : 0 < α) :
    (α ^ lam) ^ (1 - lam) * (α ^ (lam - 1)) ^ lam = 1 := by
  rw [← Real.rpow_mul hα.le, ← Real.rpow_mul hα.le, ← Real.rpow_add hα,
    show lam * (1 - lam) + (lam - 1) * lam = 0 by ring, Real.rpow_zero]

/-- Inequality `\eqref{eq:ineq_alpha2}`: `1 - (1 - λ) * α ^ λ ≤ λ * α ^ (λ - 1)`. -/
theorem one_sub_mul_rpow_le {α lam : ℝ} (hα : 0 < α) (hlam : lam ∈ Icc (0 : ℝ) 1) :
    1 - (1 - lam) * α ^ lam ≤ lam * α ^ (lam - 1) := by
  have h := Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.mpr hlam.2) hlam.1
    (Real.rpow_pos_of_pos hα lam).le (Real.rpow_pos_of_pos hα (lam - 1)).le
    (sub_add_cancel 1 lam)
  rw [geom_mean_rpow_one hα] at h; linarith

/-- Equality characterization for `\eqref{eq:ineq_alpha2}`. -/
theorem one_sub_mul_rpow_eq_iff {α lam : ℝ} (hα : 0 < α) (hlam : lam ∈ Icc (0 : ℝ) 1) :
    1 - (1 - lam) * α ^ lam = lam * α ^ (lam - 1) ↔ (lam = 0 ∨ lam = 1) ∨ α = 1 := by
  have h := Real.geom_mean_eq_arith_mean2_weighted_iff_of_nonneg (sub_nonneg.mpr hlam.2) hlam.1
    (Real.rpow_pos_of_pos hα lam).le (Real.rpow_pos_of_pos hα (lam - 1)).le
    (sub_add_cancel 1 lam)
  have hrpow : α ^ lam = α ^ (lam - 1) ↔ α = 1 := by
    refine ⟨fun heq ↦ ?_, fun h1 ↦ by simp [h1]⟩
    have hdiv : α ^ lam / α ^ (lam - 1) = 1 := by
      rw [heq, div_self (Real.rpow_pos_of_pos hα _).ne']
    rw [← Real.rpow_sub hα] at hdiv; simpa [sub_sub_cancel] using hdiv
  rw [geom_mean_rpow_one hα] at h; rw [sub_eq_iff_eq_add', h, sub_eq_zero, hrpow]; tauto

/-- Existence of a valid shift parameter `μ ∈ [0, 1]` satisfying
`1 - (1 - λ) * α ^ λ ≤ μ ≤ λ * α ^ (λ - 1)`. -/
theorem exists_mu_meanEllipsoid {α lam : ℝ} (hα : 0 < α) (hlam : lam ∈ Icc (0 : ℝ) 1) :
    ∃ μ ∈ Icc (0 : ℝ) 1, 1 - (1 - lam) * α ^ lam ≤ μ ∧ μ ≤ lam * α ^ (lam - 1) :=
  ⟨max 0 (1 - (1 - lam) * α ^ lam), ⟨le_max_left _ _, max_le zero_le_one
    (by linarith [mul_nonneg (sub_nonneg.mpr hlam.2) (Real.rpow_pos_of_pos hα lam).le])⟩,
    le_max_right _ _, max_le (mul_nonneg hlam.1 (Real.rpow_pos_of_pos hα (lam - 1)).le)
      (one_sub_mul_rpow_le hα hlam)⟩

private lemma l2_add_le {ι : Type*} (s : Finset ι) (f g : ι → ℝ) :
    √(∑ i ∈ s, (f i + g i) ^ 2) ≤ √(∑ i ∈ s, f i ^ 2) + √(∑ i ∈ s, g i ^ 2) := by
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  have hcs : ∑ i ∈ s, f i * g i ≤ √(∑ i ∈ s, f i ^ 2) * √(∑ i ∈ s, g i ^ 2) := by
    simpa [Real.sqrt_mul (Finset.sum_nonneg fun i _ ↦ sq_nonneg (f i))] using
      Real.le_sqrt_of_sq_le (Finset.sum_mul_sq_le_sq_mul_sq s f g)
  have hsq : ∑ i ∈ s, (f i + g i) ^ 2 =
      (∑ i ∈ s, f i ^ 2) + 2 * (∑ i ∈ s, f i * g i) + ∑ i ∈ s, g i ^ 2 := by
    simp_rw [add_sq, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  calc ∑ i ∈ s, (f i + g i) ^ 2
      ≤ (∑ i ∈ s, f i ^ 2) + 2 * (√(∑ i ∈ s, f i ^ 2) * √(∑ i ∈ s, g i ^ 2)) +
          ∑ i ∈ s, g i ^ 2 := by linarith
    _ = (√(∑ i ∈ s, f i ^ 2) + √(∑ i ∈ s, g i ^ 2)) ^ 2 := by
        rw [add_sq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _),
          Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]; ring

private lemma sqrt_scale_abs_inner {ι : Type*} [Fintype ι] (v : OrthonormalBasis ι ℝ E)
    {c : ℝ} (hc : 0 ≤ c) (w : ι → ℝ) (a : E) :
    √(∑ i : ι, (c * (w i * |⟪a, v i⟫_ℝ|)) ^ 2) = c * √(∑ i : ι, w i ^ 2 * ⟪a, v i⟫_ℝ ^ 2) := by
  have hsum : ∑ i : ι, (c * (w i * |⟪a, v i⟫_ℝ|)) ^ 2 =
      c ^ 2 * ∑ i : ι, w i ^ 2 * ⟪a, v i⟫_ℝ ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_pow, mul_pow, sq_abs]
  rw [hsum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc]

private noncomputable def diagEllipsoidBody {ι : Type*} [Fintype ι]
    (v : OrthonormalBasis ι ℝ E) (α : ι → ℝ) (hα : ∀ i, 0 < α i) : ConvexBody E where
  carrier := diagEllipsoid v α
  convex' := diagEllipsoid_convex v α
  isCompact' := diagEllipsoid_isCompact v hα
  nonempty' := ⟨0, zero_mem_diagEllipsoid v α⟩

private lemma innerSupportFun_diagEllipsoidBody {ι : Type*} [Fintype ι]
    (v : OrthonormalBasis ι ℝ E) {α : ι → ℝ} (hα : ∀ i, 0 < α i) (a : E) :
    (diagEllipsoidBody v α hα).innerSupportFun a = √(∑ i : ι, α i ^ 2 * ⟪a, v i⟫_ℝ ^ 2) := by
  have hsup := diagEllipsoid_support v hα a
  refine le_antisymm ?_ ?_
  · rw [ConvexBody.innerSupportFun_le_iff]; intro x hx; rw [real_inner_comm]; exact hsup.1 x hx
  · obtain ⟨x, hx, heq⟩ := hsup.2.1
    rw [← heq, real_inner_comm]; exact (diagEllipsoidBody v α hα).inner_le_innerSupportFun a hx

private lemma inner_meanEllipsoid_support_le {ι : Type*} [Fintype ι]
    (v : OrthonormalBasis ι ℝ E) {α : ι → ℝ} (hα : ∀ i, 0 < α i)
    {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1) (a : E) :
    √(∑ i : ι, (α i ^ lam) ^ 2 * ⟪a, v i⟫_ℝ ^ 2) ≤
      (1 - lam) * √(∑ i : ι, ⟪a, v i⟫_ℝ ^ 2) +
        lam * √(∑ i : ι, α i ^ 2 * ⟪a, v i⟫_ℝ ^ 2) := by
  have hstep1 : ∑ i : ι, (α i ^ lam) ^ 2 * ⟪a, v i⟫_ℝ ^ 2 ≤
      ∑ i : ι, ((1 - lam) * (1 * |⟪a, v i⟫_ℝ|) + lam * (α i * |⟪a, v i⟫_ℝ|)) ^ 2 :=
    Finset.sum_le_sum fun i _ ↦ (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Real.rpow_pos_of_pos (hα i) lam).le
        (rpow_le_one_sub_add_mul (hα i) hlam) 2) (sq_nonneg _)).trans_eq
      (by rw [← sq_abs ⟪a, v i⟫_ℝ]; ring)
  have hmink := l2_add_le Finset.univ (fun i ↦ (1 - lam) * (1 * |⟪a, v i⟫_ℝ|))
    (fun i ↦ lam * (α i * |⟪a, v i⟫_ℝ|))
  rw [sqrt_scale_abs_inner v (sub_nonneg.mpr hlam.2), sqrt_scale_abs_inner v hlam.1] at hmink
  simpa using (Real.sqrt_le_sqrt hstep1).trans hmink

private lemma vadd_combo_eq {c₀ c₁ : E} {lam : ℝ} (S₀ S₁ : Set E) :
    (1 - lam) • (c₀ +ᵥ S₀) + lam • (c₁ +ᵥ S₁) =
      ((1 - lam) • c₀ + lam • c₁) +ᵥ ((1 - lam) • S₀ + lam • S₁) := by
  ext z; simp only [mem_add, mem_smul_set, mem_vadd_set, vadd_eq_add]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, _, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
    exact ⟨(1 - lam) • x + lam • y,
      ⟨(1 - lam) • x, ⟨x, hx, rfl⟩, lam • y, ⟨y, hy, rfl⟩, rfl⟩, by module⟩
  · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
    exact ⟨(1 - lam) • (c₀ + x), ⟨c₀ + x, ⟨x, hx, rfl⟩, rfl⟩,
      lam • (c₁ + y), ⟨c₁ + y, ⟨y, hy, rfl⟩, rfl⟩, by module⟩

private lemma innerSupportFun_meanCombo {ι : Type*} [Fintype ι] [FiniteDimensional ℝ E]
    (v : OrthonormalBasis ι ℝ E) {α : ι → ℝ} (hα : ∀ i, 0 < α i)
    {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1) (a : E) :
    have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
    let K₀ := diagEllipsoidBody v (fun i ↦ α i ^ (0 : ℝ)) fun i ↦ Real.rpow_pos_of_pos (hα i) 0
    let K₁ := diagEllipsoidBody v (fun i ↦ α i ^ (1 : ℝ)) fun i ↦ Real.rpow_pos_of_pos (hα i) 1
    ((1 - lam) • K₀ + lam • K₁).innerSupportFun a =
      (1 - lam) * √(∑ i : ι, ⟪a, v i⟫_ℝ ^ 2) + lam * √(∑ i : ι, α i ^ 2 * ⟪a, v i⟫_ℝ ^ 2) := by
  intro _ K₀ K₁
  rw [ConvexBody.innerSupportFun_eq_supportFun_toDual _ a, ConvexBody.supportFun_add,
    ConvexBody.supportFun_smul_eq_mul_of_nonneg (sub_nonneg.mpr hlam.2),
    ConvexBody.supportFun_smul_eq_mul_of_nonneg hlam.1,
    ← ConvexBody.innerSupportFun_eq_supportFun_toDual K₀ a,
    ← ConvexBody.innerSupportFun_eq_supportFun_toDual K₁ a,
    innerSupportFun_diagEllipsoidBody, innerSupportFun_diagEllipsoidBody]
  simp [Real.rpow_zero, Real.rpow_one]

/-- **Inner mean ellipsoid inclusion** (`lem:inner_mean_ellipsoid`):
`c_λ +ᵥ E_λ ⊆ (1 - λ)(E_0 + c_0) + λ(E_1 + c_1)`. -/
theorem lem_inner_mean_ellipsoid_subset {ι : Type*} [Fintype ι]
    (v : OrthonormalBasis ι ℝ E) (c₀ c₁ : E) {α : ι → ℝ} (hα : ∀ i, 0 < α i)
    {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1) :
    let c_lam := (1 - lam) • c₀ + lam • c₁
    c_lam +ᵥ meanEllipsoid v α lam ⊆
      (1 - lam) • (c₀ +ᵥ meanEllipsoid v α 0) + lam • (c₁ +ᵥ meanEllipsoid v α 1) := by
  rw [vadd_combo_eq]; refine Set.vadd_set_mono ?_
  have : FiniteDimensional ℝ E := v.repr.symm.toLinearEquiv.finiteDimensional
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let K₀ := diagEllipsoidBody v (fun i ↦ α i ^ (0 : ℝ)) fun i ↦ Real.rpow_pos_of_pos (hα i) 0
  let K₁ := diagEllipsoidBody v (fun i ↦ α i ^ (1 : ℝ)) fun i ↦ Real.rpow_pos_of_pos (hα i) 1
  let Klam := diagEllipsoidBody v (fun i ↦ α i ^ lam) fun i ↦ Real.rpow_pos_of_pos (hα i) lam
  have hB : (((1 - lam) • K₀ + lam • K₁ : ConvexBody E) : Set E) =
      (1 - lam) • meanEllipsoid v α 0 + lam • meanEllipsoid v α 1 := by
    simp [ConvexBody.coe_add, ConvexBody.coe_smul, K₀, K₁, diagEllipsoidBody, meanEllipsoid_def]
  rw [meanEllipsoid_def, ← show (Klam : Set E) = diagEllipsoid v (fun i ↦ α i ^ lam) from rfl,
    ← hB, ConvexBody.coe_subset_iff_forall_supportFun_le]
  intro f; let a : E := (InnerProductSpace.toDual ℝ E).symm f
  have hfa : f = InnerProductSpace.toDual ℝ E a := by simp [a]
  rw [hfa, ← ConvexBody.innerSupportFun_eq_supportFun_toDual Klam a,
    ← ConvexBody.innerSupportFun_eq_supportFun_toDual ((1 - lam) • K₀ + lam • K₁) a,
    innerSupportFun_diagEllipsoidBody, innerSupportFun_meanCombo v hα hlam a]
  exact inner_meanEllipsoid_support_le v hα hlam a

private lemma norm_eq_one_of_frontier_inter_equalAxes {ι : Type*} [Fintype ι]
    (v : OrthonormalBasis ι ℝ E) {α : ι → ℝ} (hα : ∀ i, 0 < α i) (lam : ℝ) {y : E}
    (hy_fr : y ∈ frontier (meanEllipsoid v α lam)) (hy_V : y ∈ equalAxesSubspace v α) :
    ‖y‖ = 1 := by
  rw [meanEllipsoid_def, frontier_diagEllipsoid v fun i ↦ Real.rpow_pos_of_pos (hα i) lam] at hy_fr
  rw [mem_equalAxesSubspace_iff] at hy_V
  have hsum : ∑ i : ι, ⟪y, v i⟫_ℝ ^ 2 = 1 := by
    rw [← hy_fr]
    exact Finset.sum_congr rfl fun i _ ↦ by by_cases hi : α i = 1 <;> simp [hi, hy_V i]
  rw [← norm_sq_eq_sum_inner_sq v] at hsum; nlinarith [norm_nonneg y]

private lemma eq_zero_of_inner_mean_support_eq {ι : Type*} [Fintype ι]
    (v : OrthonormalBasis ι ℝ E) {α : ι → ℝ} (hα : ∀ i, 0 < α i)
    {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) (a : E)
    (heq : √(∑ i : ι, (α i ^ lam) ^ 2 * ⟪a, v i⟫_ℝ ^ 2) =
      (1 - lam) * √(∑ i : ι, ⟪a, v i⟫_ℝ ^ 2) + lam * √(∑ i : ι, α i ^ 2 * ⟪a, v i⟫_ℝ ^ 2)) :
    ∀ i : ι, α i ≠ 1 → ⟪a, v i⟫_ℝ = 0 := by
  let f : ι → ℝ := fun i ↦ (1 - lam) * (1 * |⟪a, v i⟫_ℝ|) + lam * (α i * |⟪a, v i⟫_ℝ|)
  have hterm_le (i : ι) : (α i ^ lam) ^ 2 * ⟪a, v i⟫_ℝ ^ 2 ≤ f i ^ 2 :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.rpow_pos_of_pos (hα i) lam).le
      (rpow_le_one_sub_add_mul (hα i) (Ioo_subset_Icc_self hlam)) 2) (sq_nonneg _)).trans_eq
      (by dsimp [f]; rw [← sq_abs ⟪a, v i⟫_ℝ]; ring)
  have hsq_eq : ∑ i : ι, (α i ^ lam) ^ 2 * ⟪a, v i⟫_ℝ ^ 2 = ∑ i : ι, f i ^ 2 := by
    refine (Real.sqrt_inj (Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)).mp (le_antisymm
        (Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ hterm_le i)) ?_)
    rw [heq]
    have hmink := l2_add_le Finset.univ (fun i ↦ (1 - lam) * (1 * |⟪a, v i⟫_ℝ|))
      (fun i ↦ lam * (α i * |⟪a, v i⟫_ℝ|))
    rw [sqrt_scale_abs_inner v (sub_nonneg.mpr hlam.2.le),
      sqrt_scale_abs_inner v hlam.1.le] at hmink; simpa [f] using hmink
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sub_nonneg.mpr (hterm_le i)).mp
    (by rw [Finset.sum_sub_distrib, hsq_eq, sub_self])
  intro i hi; by_contra hne
  have hlt : α i ^ lam < 1 - lam + lam * α i := lt_of_le_of_ne
    (rpow_le_one_sub_add_mul (hα i) (Ioo_subset_Icc_self hlam))
    (mt (rpow_eq_one_sub_add_mul_iff (hα i) (Ioo_subset_Icc_self hlam)).mp (by
      rintro ((rfl | rfl) | hi1) <;> [exact hlam.1.ne rfl; exact hlam.2.ne rfl; exact hi hi1]))
  have hprod := mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hlt
    (Real.rpow_pos_of_pos (hα i) lam).le two_ne_zero) (sq_pos_of_ne_zero hne)
  have hfi : f i ^ 2 = (1 - lam + lam * α i) ^ 2 * ⟪a, v i⟫_ℝ ^ 2 := by
    dsimp [f]; rw [← sq_abs ⟪a, v i⟫_ℝ]; ring
  linarith [hterm i (Finset.mem_univ i)]

/-- **Inner mean ellipsoid boundary coincidence** (`lem:inner_mean_ellipsoid`):
for `λ ∈ (0, 1)`, the common boundary of `E_λ + c_λ` and `(1 - λ)(E_0 + c_0) + λ(E_1 + c_1)`
equals `∂(E_λ + c_λ) ∩ (𝒱_E + c_λ)`. -/
theorem lem_inner_mean_ellipsoid_inter_frontier {ι : Type*} [Fintype ι]
    (v : OrthonormalBasis ι ℝ E) (c₀ c₁ : E) {α : ι → ℝ} (hα : ∀ i, 0 < α i)
    {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) :
    let c_lam := (1 - lam) • c₀ + lam • c₁
    (c_lam +ᵥ meanEllipsoid v α lam) ∩
        frontier ((1 - lam) • (c₀ +ᵥ meanEllipsoid v α 0) + lam • (c₁ +ᵥ meanEllipsoid v α 1)) =
      frontier (c_lam +ᵥ meanEllipsoid v α lam) ∩ (c_lam +ᵥ (equalAxesSubspace v α : Set E)) := by
  intro c_lam
  rw [vadd_combo_eq, frontier_vadd_eq, frontier_vadd_eq, ← Set.vadd_set_inter,
    ← Set.vadd_set_inter]; congr 1
  have : FiniteDimensional ℝ E := v.repr.symm.toLinearEquiv.finiteDimensional
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let K₀ := diagEllipsoidBody v (fun i ↦ α i ^ (0 : ℝ)) fun i ↦ Real.rpow_pos_of_pos (hα i) 0
  let K₁ := diagEllipsoidBody v (fun i ↦ α i ^ (1 : ℝ)) fun i ↦ Real.rpow_pos_of_pos (hα i) 1
  let B : ConvexBody E := (1 - lam) • K₀ + lam • K₁
  have hB : (B : Set E) = (1 - lam) • meanEllipsoid v α 0 + lam • meanEllipsoid v α 1 := by
    simp [B, ConvexBody.coe_add, ConvexBody.coe_smul, K₀, K₁, diagEllipsoidBody,
      meanEllipsoid_def]
  have hsub : meanEllipsoid v α lam ⊆ (B : Set E) := by
    simpa [hB] using lem_inner_mean_ellipsoid_subset v (0 : E) 0 hα (Ioo_subset_Icc_self hlam)
  have hB_int : (0 : E) ∈ interior (B : Set E) := interior_mono hsub (by
    rw [meanEllipsoid_def]
    exact zero_mem_interior_diagEllipsoid v fun i ↦ Real.rpow_pos_of_pos (hα i) lam)
  ext y; simp only [mem_inter_iff, SetLike.mem_coe]
  refine ⟨fun ⟨hy_elam, hy_fr⟩ ↦ ⟨⟨subset_closure hy_elam,
      fun hy_int ↦ hy_fr.2 (hB ▸ interior_mono hsub hy_int)⟩, ?_⟩, fun ⟨hy_fr, hy_V⟩ ↦ ?_⟩
  · obtain ⟨a, ha⟩ := B.exists_isOuterNormal ⟨0, hB_int⟩ (hB ▸ hy_fr)
    have ha_ne : a ≠ 0 := fun h0 ↦ by have := ha.norm_eq_one; simp [h0] at this
    have hBa : B.innerSupportFun a = ⟪a, y⟫_ℝ := le_antisymm
      (ConvexBody.innerSupportFun_le_iff.mpr fun z hz ↦ by
        simpa [real_inner_comm] using ha.inner_le hz)
      (by rw [real_inner_comm]; exact B.inner_le_innerSupportFun a (hsub hy_elam))
    have hB_sup := innerSupportFun_meanCombo v hα (Ioo_subset_Icc_self hlam) a
    have hlam_sup := (diagEllipsoid_support v (fun i ↦ Real.rpow_pos_of_pos (hα i) lam) a).1 y
      (by rwa [← meanEllipsoid_def])
    have hsup_le := inner_meanEllipsoid_support_le v hα (Ioo_subset_Icc_self hlam) a
    change B.innerSupportFun a = _ at hB_sup
    have ha_coord := eq_zero_of_inner_mean_support_eq v hα hlam a (by linarith)
    have hy_repr := (mem_diagEllipsoid_inner_eq_iff v (fun i ↦ Real.rpow_pos_of_pos (hα i) lam)
      ha_ne (by rwa [← meanEllipsoid_def])).mp (by linarith)
    rw [mem_equalAxesSubspace_iff]; intro i hi
    rw [hy_repr, real_inner_smul_left, inner_sum_basis_coord, ha_coord i hi, mul_zero, mul_zero]
  · have hy_elam : y ∈ meanEllipsoid v α lam := by
      rw [meanEllipsoid_def] at hy_fr ⊢; exact (diagEllipsoid_isClosed v _).frontier_subset hy_fr
    refine ⟨hy_elam, hB ▸ ⟨subset_closure (hsub hy_elam), fun hy_int ↦ ?_⟩⟩
    have hy_norm : ‖y‖ = 1 := norm_eq_one_of_frontier_inter_equalAxes v hα lam hy_fr hy_V
    have hy_le_B : ∀ z ∈ (B : Set E), ⟪y, z⟫_ℝ ≤ ⟪y, y⟫_ℝ := by
      rintro z hz; rw [hB] at hz
      obtain ⟨_, ⟨z₀, hz₀, rfl⟩, _, ⟨z₁, hz₁, rfl⟩, rfl⟩ := hz
      have h0 := (diagEllipsoid_support v (fun i ↦ Real.rpow_pos_of_pos (hα i) 0) y).1 z₀
        (by simpa [meanEllipsoid_def] using hz₀)
      have h1 := (diagEllipsoid_support v (fun i ↦ Real.rpow_pos_of_pos (hα i) 1) y).1 z₁
        (by simpa [meanEllipsoid_def] using hz₁)
      rw [mem_equalAxesSubspace_iff] at hy_V
      have hs0 : √(∑ i : ι, (α i ^ (0 : ℝ)) ^ 2 * ⟪y, v i⟫_ℝ ^ 2) = 1 := by
        simp [← norm_sq_eq_sum_inner_sq v, hy_norm]
      have hs1 : √(∑ i : ι, (α i ^ (1 : ℝ)) ^ 2 * ⟪y, v i⟫_ℝ ^ 2) = 1 := by
        have hsum : ∑ i : ι, (α i ^ (1 : ℝ)) ^ 2 * ⟪y, v i⟫_ℝ ^ 2 = ∑ i : ι, ⟪y, v i⟫_ℝ ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ by by_cases hi : α i = 1 <;> simp [hi, hy_V i]
        rw [hsum, ← norm_sq_eq_sum_inner_sq v, hy_norm, one_pow, Real.sqrt_one]
      rw [hs0] at h0; rw [hs1] at h1
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hy_norm, one_pow]; nlinarith [hlam.1, hlam.2]
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp isOpen_interior y hy_int
    have hmem_ball : y + (δ / 2) • y ∈ ball y δ := by
      simpa [Metric.mem_ball, dist_eq_norm, norm_smul,
        Real.norm_of_nonneg (by positivity : 0 ≤ δ / 2), hy_norm] using half_lt_self hδ_pos
    have hle := hy_le_B _ (interior_subset (hδ_ball hmem_ball))
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hy_norm, one_pow]
      at hle; linarith

/-- Boundary consequence of `lem:inner_mean_ellipsoid` for a convex body `K` containing
`E_0 + c_0` and `E_1 + c_1`. -/
theorem inner_mean_ellipsoid_convex_boundary_subset {ι : Type*} [Fintype ι]
    (v : OrthonormalBasis ι ℝ E) (c₀ c₁ : E) {α : ι → ℝ} (hα : ∀ i, 0 < α i)
    {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) {K : Set E} (hK : Convex ℝ K)
    (hsub₀ : c₀ +ᵥ meanEllipsoid v α 0 ⊆ K) (hsub₁ : c₁ +ᵥ meanEllipsoid v α 1 ⊆ K) :
    let c_lam := (1 - lam) • c₀ + lam • c₁
    c_lam +ᵥ meanEllipsoid v α lam ⊆ K ∧
      ∀ x ∈ (c_lam +ᵥ meanEllipsoid v α lam) ∩ frontier K,
        x ∈ frontier (c_lam +ᵥ meanEllipsoid v α lam) ∧
          x ∈ c_lam +ᵥ ((equalAxesSubspace v α ⊓
            (Submodule.span ℝ {c₀ - c₁})ᗮ : Submodule ℝ E) : Set E) := by
  intro c_lam
  have hB_sub :
      (1 - lam) • (c₀ +ᵥ meanEllipsoid v α 0) + lam • (c₁ +ᵥ meanEllipsoid v α 1) ⊆ K := by
    rintro _ ⟨_, ⟨u, hu, rfl⟩, _, ⟨w, hw, rfl⟩, rfl⟩
    exact hK (hsub₀ hu) (hsub₁ hw) (sub_nonneg.mpr hlam.2.le) hlam.1.le (sub_add_cancel 1 lam)
  refine ⟨(lem_inner_mean_ellipsoid_subset v c₀ c₁ hα (Ioo_subset_Icc_self hlam)).trans hB_sub,
    fun x ⟨hx_elam, hx_frK⟩ ↦ ?_⟩
  have hB_cl : IsClosed
      ((1 - lam) • (c₀ +ᵥ meanEllipsoid v α 0) + lam • (c₁ +ᵥ meanEllipsoid v α 1)) := by
    have hc (t : ℝ) (c : E) : IsCompact (c +ᵥ meanEllipsoid v α t) := by
      rw [meanEllipsoid_def]
      exact (diagEllipsoid_isCompact v fun i ↦ Real.rpow_pos_of_pos (hα i) t).vadd c
    exact (((hc 0 c₀).smul (1 - lam)).add ((hc 1 c₁).smul lam)).isClosed
  have hx_frB : x ∈ frontier
      ((1 - lam) • (c₀ +ᵥ meanEllipsoid v α 0) + lam • (c₁ +ᵥ meanEllipsoid v α 1)) :=
    ⟨hB_cl.closure_eq.symm ▸
      lem_inner_mean_ellipsoid_subset v c₀ c₁ hα (Ioo_subset_Icc_self hlam) hx_elam,
      fun hx_int ↦ hx_frK.2 (interior_mono hB_sub hx_int)⟩
  have hfr_eq : (c_lam +ᵥ meanEllipsoid v α lam) ∩
      frontier ((1 - lam) • (c₀ +ᵥ meanEllipsoid v α 0) + lam • (c₁ +ᵥ meanEllipsoid v α 1)) =
      frontier (c_lam +ᵥ meanEllipsoid v α lam) ∩ (c_lam +ᵥ (equalAxesSubspace v α : Set E)) :=
    lem_inner_mean_ellipsoid_inter_frontier v c₀ c₁ hα hlam
  have hx_right :
      x ∈ frontier (c_lam +ᵥ meanEllipsoid v α lam) ∩
        (c_lam +ᵥ (equalAxesSubspace v α : Set E)) :=
    hfr_eq ▸ ⟨hx_elam, hx_frB⟩
  refine ⟨hx_right.1, ?_⟩; obtain ⟨y, hy_V, rfl⟩ := hx_right.2; refine ⟨y, ⟨hy_V, ?_⟩, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right]; by_contra hne
  set s : ℝ := ⟪c₀ - c₁, y⟫_ℝ
  have hy_norm : ‖y‖ = 1 := norm_eq_one_of_frontier_inter_equalAxes v hα lam
    (by have := hx_right.1; rwa [frontier_vadd_eq, vadd_mem_vadd_set_iff] at this) hy_V
  have hy_E1 : y ∈ meanEllipsoid v α 1 := by
    have h0 : y ∈ closedBall (0 : E) 1 ∩ (equalAxesSubspace v α : Set E) :=
      ⟨mem_closedBall_zero_iff.mpr hy_norm.le, hy_V⟩
    rw [← diagEllipsoid_inter_equalAxesSubspace] at h0; rw [meanEllipsoid_one]; exact h0.1
  let η : ℝ := min (min (lam / 2) ((1 - lam) / 2)) (|s| / (‖c₀ - c₁‖ ^ 2 + 1))
  have hη_pos : 0 < η := lt_min (lt_min (half_pos hlam.1) (half_pos (sub_pos.mpr hlam.2)))
    (div_pos (abs_pos.mpr hne) (by positivity))
  let ε : ℝ := if 0 < s then -η else η
  have hε_abs : |ε| = η := by dsimp [ε]; split_ifs <;> simp [abs_of_pos hη_pos]
  have h1ε_pos : 0 < 1 + ε := by
    have h1 : η ≤ lam / 2 := (min_le_left _ _).trans (min_le_left _ _)
    have h2 : η ≤ (1 - lam) / 2 := (min_le_left _ _).trans (min_le_right _ _)
    linarith [(abs_le.mp (hε_abs ▸ le_rfl : |ε| ≤ η)).1]
  let t : ℝ := (lam + ε) / (1 + ε)
  have ht_pos : 0 < t := div_pos (by
    have h1 : η ≤ lam / 2 := (min_le_left _ _).trans (min_le_left _ _)
    linarith [(abs_le.mp (hε_abs ▸ le_rfl : |ε| ≤ η)).1, hlam.1]) h1ε_pos
  have ht_lt : t < 1 := (div_lt_one h1ε_pos).mpr (by linarith [hlam.2])
  have ht_sub : (1 - t) * ε = t - lam := by dsimp [t]; field_simp [h1ε_pos.ne']; ring
  let w₀ : E := y + ε • (c₀ - c₁)
  have hw₀_lt : ‖w₀‖ < 1 := by
    have hnorm_sq : ‖w₀‖ ^ 2 = 1 + 2 * ε * s + ε ^ 2 * ‖c₀ - c₁‖ ^ 2 := by
      rw [show w₀ = y + ε • (c₀ - c₁) from rfl, norm_add_sq_real, hy_norm, one_pow, norm_smul,
        Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right,
        show ⟪y, c₀ - c₁⟫_ℝ = s from real_inner_comm _ _]; ring
    have hεs : ε * s = -η * |s| := by
      dsimp [ε]; split_ifs with hs
      · rw [abs_of_pos hs]
      · rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp hs) hne)]; ring
    have hη_sq : η * (‖c₀ - c₁‖ ^ 2 + 1) ≤ |s| :=
      (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    have hε_sq : ε ^ 2 = η ^ 2 := by rw [← sq_abs ε, hε_abs]
    have hquad : ‖w₀‖ ^ 2 < 1 := by nlinarith [sq_nonneg ‖c₀ - c₁‖]
    nlinarith [norm_nonneg w₀]
  let r : ℝ := (1 - t) * (1 - ‖w₀‖)
  have hball_sub : ball (c_lam +ᵥ y) r ⊆ K := fun z hz ↦ by
    let u := z - (c_lam +ᵥ y); let w := w₀ + (1 - t)⁻¹ • u
    have hw_norm : ‖w‖ ≤ 1 := by
      have h1 : ‖w‖ ≤ ‖w₀‖ + (1 - t)⁻¹ * ‖u‖ := (norm_add_le _ _).trans_eq (by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (sub_pos.mpr ht_lt).le)])
      have h2 := mul_lt_mul_of_pos_left (by simpa [u, dist_eq_norm] using hz : ‖u‖ < r)
        (inv_pos.mpr (sub_pos.mpr ht_lt))
      rw [← mul_assoc, inv_mul_cancel₀ (sub_pos.mpr ht_lt).ne', one_mul] at h2; linarith
    have hz_eq : z = (1 - t) • (c₀ +ᵥ w) + t • (c₁ +ᵥ y) := by
      have h1t : (1 - t) * (1 - t)⁻¹ = 1 := mul_inv_cancel₀ (sub_pos.mpr ht_lt).ne'
      calc z = (c_lam +ᵥ y) + u := by dsimp [u]; exact (add_sub_cancel _ z).symm
        _ = (1 - t) • c₀ + (1 - t) • (y + ε • (c₀ - c₁) + (1 - t)⁻¹ • u) + t • (c₁ + y) := by
            rw [vadd_eq_add, smul_add, smul_add, smul_smul, smul_smul, h1t, ht_sub, one_smul]
            dsimp [c_lam]; module
        _ = (1 - t) • (c₀ +ᵥ w) + t • (c₁ +ᵥ y) := by simp only [vadd_eq_add, smul_add, w, w₀]
    rw [hz_eq]
    exact hK (hsub₀ ⟨w, by rw [meanEllipsoid_zero, mem_closedBall_zero_iff]; exact hw_norm, rfl⟩)
      (hsub₁ ⟨y, hy_E1, rfl⟩) (sub_nonneg.mpr ht_lt.le) ht_pos.le (sub_add_cancel 1 t)
  exact hx_frK.2 (mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr
    ⟨r, mul_pos (sub_pos.mpr ht_lt) (sub_pos.mpr hw₀_lt), hball_sub⟩))

end InnerMeanEllipsoid

/-! ### Helper Membership Bridges & Counterexample `fig:example_outer` -/

section OuterHelpersAndCounterexample

private lemma mem_vadd_meanEllipsoid_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι] (v : OrthonormalBasis ι ℝ E)
    (α : ι → ℝ) (lam : ℝ) (c x : E) :
    x ∈ c +ᵥ meanEllipsoid v α lam ↔ ∑ i : ι, ⟪x - c, v i⟫_ℝ ^ 2 / (α i ^ lam) ^ 2 ≤ 1 := by
  rw [mem_vadd_set_iff_neg_vadd_mem, mem_meanEllipsoid_iff, vadd_eq_add, neg_add_eq_sub]

private lemma mem_frontier_vadd_meanEllipsoid_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι] (v : OrthonormalBasis ι ℝ E)
    {α : ι → ℝ} (hα : ∀ i, 0 < α i) (lam : ℝ) (c x : E) :
    x ∈ frontier (c +ᵥ meanEllipsoid v α lam) ↔
      ∑ i : ι, ⟪x - c, v i⟫_ℝ ^ 2 / (α i ^ lam) ^ 2 = 1 := by
  rw [frontier_vadd_eq, mem_vadd_set_iff_neg_vadd_mem, meanEllipsoid_def,
    frontier_diagEllipsoid v fun i ↦ Real.rpow_pos_of_pos (hα i) lam]
  simp [vadd_eq_add, neg_add_eq_sub]

/-- Explicit counterexample in `ℝ²` (`fig:example_outer`, L1351–1375) showing that
`(E_0 + c_0) ∩ (E_1 + c_1)` need not lie in `E_λ + c_t` for any `c_t ∈ [c_0, c_1]`. -/
theorem fig_example_outer :
    let E := EuclideanSpace ℝ (Fin 2)
    let v := EuclideanSpace.basisFun (Fin 2) ℝ
    let α : Fin 2 → ℝ := ![2, 1 / 4]
    let c₀ : E := 0
    let c₁ : E := !₂[7 / 5, 4 / 5]
    let lam : ℝ := 1 / 2
    let x : E := !₂[-3 / 5, 4 / 5]
    x ∈ (c₀ +ᵥ meanEllipsoid v α 0) ∩ (c₁ +ᵥ meanEllipsoid v α 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, x ∉ ((1 - t) • c₀ + t • c₁) +ᵥ meanEllipsoid v α lam := by
  intro E v α c₀ c₁ lam x
  have hcoord (z : E) (i : Fin 2) : ⟪z, v i⟫_ℝ = z i :=
    EuclideanSpace.inner_basisFun_real (Fin 2) z i
  refine ⟨⟨?_, ?_⟩, fun t _ hx ↦ ?_⟩
  · rw [mem_vadd_meanEllipsoid_iff, Fin.sum_univ_two]
    simp only [c₀, sub_zero, hcoord, Real.rpow_zero, one_pow, div_one, x,
      Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  · rw [mem_vadd_meanEllipsoid_iff, Fin.sum_univ_two]
    simp only [hcoord, PiLp.sub_apply, Real.rpow_one, x, c₁, α,
      Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  · rw [mem_vadd_meanEllipsoid_iff, Fin.sum_univ_two] at hx
    have h1 : ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = 2 := by
      rw [sq, ← Real.rpow_add (by norm_num)]; norm_num
    have h2 : ((1 / 4 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = 1 / 4 := by
      rw [sq, ← Real.rpow_add (by norm_num)]; norm_num
    simp only [hcoord, c₀, smul_zero, zero_add, α, lam, Matrix.cons_val_zero,
      Matrix.cons_val_one, h1, h2] at hx
    change (-3 / 5 - t * (7 / 5)) ^ 2 / 2 + (4 / 5 - t * (4 / 5)) ^ 2 / (1 / 4) ≤ 1 at hx
    nlinarith [sq_nonneg (177 * t - 107)]

end OuterHelpersAndCounterexample

/-! ### Technical Quadratic Inequality (`lem:technical`) -/

section TechnicalLemma

private lemma rpow_two_mul {a x : ℝ} (ha : 0 < a) : (a ^ x) ^ 2 = a ^ (2 * x) := by
  rw [sq, ← Real.rpow_add ha, two_mul]

private lemma tech_diff_eq (α lam μ : ℝ) (hα : 0 < α) (hlam : lam ∈ Ioo (0 : ℝ) 1)
    (x y : ℝ) :
    let θ₁ := (1 - μ) / ((1 - lam) * α ^ lam)
    let θ₂ := μ / (lam * α ^ (lam - 1))
    (1 - lam) * x ^ 2 + lam * y ^ 2 / α ^ 2 - ((1 - μ) * x + μ * y) ^ 2 / α ^ (2 * lam) =
      lam * (1 - lam) * (θ₁ * x - θ₂ * (y / α)) ^ 2 +
        (1 - lam) * (1 - θ₁ ^ 2) * x ^ 2 + lam * (1 - θ₂ ^ 2) * (y / α) ^ 2 := by
  intro θ₁ θ₂; dsimp only [θ₁, θ₂]; rw [Real.rpow_sub hα, Real.rpow_one, ← rpow_two_mul hα]
  field_simp [hlam.1.ne', (sub_pos.mpr hlam.2).ne', (Real.rpow_pos_of_pos hα lam).ne', hα.ne']
  ring

/-- Technical quadratic inequality (`lem:technical`): for `α > 0`, `λ ∈ [0, 1]`,
`μ ∈ [0, 1]` with `1 - (1 - λ) α^λ ≤ μ ≤ λ α^(λ - 1)`, and `x, y ∈ ℝ`,
`((1 - μ) x + μ y)^2 / α^(2 λ) ≤ (1 - λ) x^2 + λ y^2 / α^2`. -/
theorem lem_technical_le {α lam μ : ℝ} (hα : 0 < α) (hlam : lam ∈ Icc (0 : ℝ) 1)
    (hμ_mem : μ ∈ Icc (0 : ℝ) 1) (hμ_lower : 1 - (1 - lam) * α ^ lam ≤ μ)
    (hμ_upper : μ ≤ lam * α ^ (lam - 1)) (x y : ℝ) :
    ((1 - μ) * x + μ * y) ^ 2 / α ^ (2 * lam) ≤ (1 - lam) * x ^ 2 + lam * y ^ 2 / α ^ 2 := by
  rcases hlam.1.eq_or_lt with rfl | hlam_pos
  · exact le_of_eq_of_le (by simp [le_antisymm (by simpa using hμ_upper) hμ_mem.1]) le_rfl
  rcases hlam.2.eq_or_lt with rfl | hlam_lt
  · exact le_of_eq_of_le (by simp [le_antisymm hμ_mem.2 (by simpa using hμ_lower)]) le_rfl
  have hθ₁ : (1 - μ) / ((1 - lam) * α ^ lam) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hμ_mem.2)
        (mul_pos (sub_pos.mpr hlam_lt) (Real.rpow_pos_of_pos hα _)).le,
      (div_le_one (mul_pos (sub_pos.mpr hlam_lt) (Real.rpow_pos_of_pos hα _))).mpr
        (by linarith)⟩
  have hθ₂ : μ / (lam * α ^ (lam - 1)) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hμ_mem.1 (mul_pos hlam_pos (Real.rpow_pos_of_pos hα _)).le,
      (div_le_one (mul_pos hlam_pos (Real.rpow_pos_of_pos hα _))).mpr hμ_upper⟩
  have hdiff := tech_diff_eq α lam μ hα ⟨hlam_pos, hlam_lt⟩ x y; dsimp only at hdiff
  nlinarith [sq_nonneg ((1 - μ) / ((1 - lam) * α ^ lam) * x -
      μ / (lam * α ^ (lam - 1)) * (y / α)),
    mul_nonneg (sub_pos.mpr hlam_lt).le (show 0 ≤ 1 - ((1 - μ) / ((1 - lam) * α ^ lam)) ^ 2 by
      nlinarith [hθ₁.1, hθ₁.2]),
    mul_nonneg hlam_pos.le (show 0 ≤ 1 - (μ / (lam * α ^ (lam - 1))) ^ 2 by
      nlinarith [hθ₂.1, hθ₂.2]),
    sq_nonneg x, sq_nonneg (y / α), mul_nonneg hlam_pos.le (sub_pos.mpr hlam_lt).le]

/-- Equality characterization for `lem:technical`. -/
theorem lem_technical_eq_iff {α lam μ : ℝ} (hα : 0 < α) (hlam : lam ∈ Icc (0 : ℝ) 1)
    (hμ_mem : μ ∈ Icc (0 : ℝ) 1) (hμ_lower : 1 - (1 - lam) * α ^ lam ≤ μ)
    (hμ_upper : μ ≤ lam * α ^ (lam - 1)) {x y : ℝ} :
    ((1 - μ) * x + μ * y) ^ 2 / α ^ (2 * lam) = (1 - lam) * x ^ 2 + lam * y ^ 2 / α ^ 2 ↔
      (lam = 0 ∨ lam = 1) ∨ (α = 1 ∧ x = y) ∨ (x = 0 ∧ y = 0) := by
  refine ⟨fun heq ↦ ?_, ?_⟩
  · rcases hlam.1.eq_or_lt with rfl | hlam_pos; · exact Or.inl (Or.inl rfl)
    rcases hlam.2.eq_or_lt with rfl | hlam_lt; · exact Or.inl (Or.inr rfl)
    set θ₁ := (1 - μ) / ((1 - lam) * α ^ lam); set θ₂ := μ / (lam * α ^ (lam - 1))
    have hθ₁_0 : 0 ≤ θ₁ := div_nonneg (sub_nonneg.mpr hμ_mem.2)
      (mul_pos (sub_pos.mpr hlam_lt) (Real.rpow_pos_of_pos hα _)).le
    have hθ₁_1 : θ₁ ≤ 1 := (div_le_one
      (mul_pos (sub_pos.mpr hlam_lt) (Real.rpow_pos_of_pos hα _))).mpr (by linarith)
    have hθ₂_0 : 0 ≤ θ₂ := div_nonneg hμ_mem.1
      (mul_pos hlam_pos (Real.rpow_pos_of_pos hα _)).le
    have hθ₂_1 : θ₂ ≤ 1 := (div_le_one
      (mul_pos hlam_pos (Real.rpow_pos_of_pos hα _))).mpr hμ_upper
    have hsum0 : lam * (1 - lam) * (θ₁ * x - θ₂ * (y / α)) ^ 2 +
        (1 - lam) * (1 - θ₁ ^ 2) * x ^ 2 + lam * (1 - θ₂ ^ 2) * (y / α) ^ 2 = 0 := by
      have h := tech_diff_eq α lam μ hα ⟨hlam_pos, hlam_lt⟩ x y; dsimp only at h; linarith
    have ht1 : 0 ≤ lam * (1 - lam) * (θ₁ * x - θ₂ * (y / α)) ^ 2 := by positivity
    have ht2 : 0 ≤ (1 - lam) * (1 - θ₁ ^ 2) * x ^ 2 :=
      mul_nonneg (mul_nonneg (sub_pos.mpr hlam_lt).le (by nlinarith)) (sq_nonneg x)
    have ht3 : 0 ≤ lam * (1 - θ₂ ^ 2) * (y / α) ^ 2 :=
      mul_nonneg (mul_nonneg hlam_pos.le (by nlinarith)) (sq_nonneg _)
    have hz1 : θ₁ * x = θ₂ * (y / α) := sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp (by linarith)).resolve_left (mul_pos hlam_pos (sub_pos.mpr hlam_lt)).ne'))
    have hz2 : (1 - θ₁ ^ 2) * x ^ 2 = 0 :=
      (mul_eq_zero.mp (by linarith)).resolve_left (sub_pos.mpr hlam_lt).ne'
    have hz3 : (1 - θ₂ ^ 2) * (y / α) ^ 2 = 0 :=
      (mul_eq_zero.mp (by linarith)).resolve_left hlam_pos.ne'
    rcases eq_or_ne α 1 with rfl | hα1
    · simp only [Real.one_rpow, mul_one] at hμ_lower hμ_upper
      have hμ_eq : μ = lam := by linarith
      have h1 : θ₁ = 1 := by
        dsimp [θ₁]; rw [hμ_eq, Real.one_rpow, mul_one, div_self (sub_pos.mpr hlam_lt).ne']
      have h2 : θ₂ = 1 := by dsimp [θ₂]; rw [hμ_eq, Real.one_rpow, mul_one, div_self hlam_pos.ne']
      rw [h1, h2, div_one, one_mul, one_mul] at hz1; exact Or.inr (Or.inl ⟨rfl, hz1⟩)
    · have hlt : θ₁ < 1 ∨ θ₂ < 1 := by
        by_contra hall; push Not at hall
        have h1 : 1 - μ = (1 - lam) * α ^ lam := (div_eq_one_iff_eq
          (mul_pos (sub_pos.mpr hlam_lt) (Real.rpow_pos_of_pos hα _)).ne').mp
          (le_antisymm hθ₁_1 hall.1)
        have h2 : μ = lam * α ^ (lam - 1) := (div_eq_one_iff_eq
          (mul_pos hlam_pos (Real.rpow_pos_of_pos hα _)).ne').mp (le_antisymm hθ₂_1 hall.2)
        have hr : 1 - (1 - lam) * α ^ lam = lam * α ^ (lam - 1) := by linarith
        rw [one_sub_mul_rpow_eq_iff hα (Ioo_subset_Icc_self ⟨hlam_pos, hlam_lt⟩)] at hr
        rcases hr with (rfl | rfl) | h1_α
        · exact hlam_pos.ne rfl
        · exact hlam_lt.ne rfl
        · exact hα1 h1_α
      rcases hlt with h1 | h2
      · have hx0 : x = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hz2).resolve_left (by nlinarith))
        have hsum_zero : (1 - θ₂ ^ 2 + θ₂ ^ 2) * (y / α) ^ 2 = 0 := by
          calc (1 - θ₂ ^ 2 + θ₂ ^ 2) * (y / α) ^ 2
              = (1 - θ₂ ^ 2) * (y / α) ^ 2 + (θ₂ * (y / α)) ^ 2 := by ring
            _ = 0 := by rw [hz3, zero_add, ← hz1, hx0, mul_zero, zero_pow two_ne_zero]
        have hy_sq := (mul_eq_zero.mp hsum_zero).resolve_left (by linarith)
        exact Or.inr (Or.inr ⟨hx0, (div_eq_zero_iff.mp (sq_eq_zero_iff.mp hy_sq)).resolve_right
          hα.ne'⟩)
      · have hy0 : y = 0 := (div_eq_zero_iff.mp (sq_eq_zero_iff.mp
          ((mul_eq_zero.mp hz3).resolve_left (by nlinarith)))).resolve_right hα.ne'
        have hsum_zero : (1 - θ₁ ^ 2 + θ₁ ^ 2) * x ^ 2 = 0 := by
          calc (1 - θ₁ ^ 2 + θ₁ ^ 2) * x ^ 2
              = (1 - θ₁ ^ 2) * x ^ 2 + (θ₁ * x) ^ 2 := by ring
            _ = 0 := by rw [hz2, zero_add, hz1, hy0, zero_div, mul_zero, zero_pow two_ne_zero]
        exact Or.inr (Or.inr
          ⟨sq_eq_zero_iff.mp ((mul_eq_zero.mp hsum_zero).resolve_left (by linarith)), hy0⟩)
  · rintro ((rfl | rfl) | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · simp [le_antisymm (by simpa using hμ_upper) hμ_mem.1]
    · simp [le_antisymm hμ_mem.2 (by simpa using hμ_lower)]
    · simp only [Real.one_rpow, mul_one] at hμ_lower hμ_upper
      rw [show μ = lam by linarith]; simp [Real.one_rpow]; ring
    · simp

end TechnicalLemma

/-! ### Outer Mean Ellipsoid (`lem:outer_mean_ellipsoid`) -/

section OuterMeanEllipsoid

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Outer mean ellipsoid inclusion** (`lem:outer_mean_ellipsoid`):
`(E_0 + d_0) ∩ (E_1 + d_1) ⊆ E_λ + d_λ`. -/
theorem lem_outer_mean_ellipsoid_subset {ι : Type*} [Fintype ι]
    (v : OrthonormalBasis ι ℝ E) (d₀ d₁ : E) {α : ι → ℝ} (hα : ∀ i, 0 < α i)
    {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1) {μ : ι → ℝ}
    (hμ_mem : ∀ i, μ i ∈ Icc (0 : ℝ) 1)
    (hμ_lower : ∀ i, 1 - (1 - lam) * α i ^ lam ≤ μ i)
    (hμ_upper : ∀ i, μ i ≤ lam * α i ^ (lam - 1)) :
    let d_lam := ∑ i : ι, ((1 - μ i) * ⟪d₀, v i⟫_ℝ + μ i * ⟪d₁, v i⟫_ℝ) • v i
    (d₀ +ᵥ meanEllipsoid v α 0) ∩ (d₁ +ᵥ meanEllipsoid v α 1) ⊆
      d_lam +ᵥ meanEllipsoid v α lam := by
  intro d_lam x ⟨hx₀, hx₁⟩
  rw [mem_vadd_meanEllipsoid_iff] at hx₀ hx₁ ⊢
  calc ∑ i : ι, ⟪x - d_lam, v i⟫_ℝ ^ 2 / (α i ^ lam) ^ 2
      = ∑ i : ι, ((1 - μ i) * ⟪x - d₀, v i⟫_ℝ + μ i * ⟪x - d₁, v i⟫_ℝ) ^ 2 / α i ^ (2 * lam) :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [inner_sub_left, inner_sum_basis_coord, inner_sub_left, inner_sub_left,
            rpow_two_mul (hα i)]; congr 1; ring
    _ ≤ ∑ i : ι, ((1 - lam) * ⟪x - d₀, v i⟫_ℝ ^ 2 + lam * ⟪x - d₁, v i⟫_ℝ ^ 2 / α i ^ 2) :=
        Finset.sum_le_sum fun i _ ↦
          lem_technical_le (hα i) hlam (hμ_mem i) (hμ_lower i) (hμ_upper i) _ _
    _ = (1 - lam) * (∑ i : ι, ⟪x - d₀, v i⟫_ℝ ^ 2 / (α i ^ (0 : ℝ)) ^ 2) +
          lam * (∑ i : ι, ⟪x - d₁, v i⟫_ℝ ^ 2 / (α i ^ (1 : ℝ)) ^ 2) := by
        simp_rw [Finset.sum_add_distrib, mul_div_assoc, ← Finset.mul_sum, Real.rpow_zero,
          one_pow, div_one, Real.rpow_one]
    _ ≤ 1 := by
        nlinarith [mul_le_mul_of_nonneg_left hx₀ (sub_nonneg.mpr hlam.2),
          mul_le_mul_of_nonneg_left hx₁ hlam.1]

private lemma outer_mean_frontier_aux {ι : Type*} [Fintype ι]
    (v : OrthonormalBasis ι ℝ E) (d₀ d₁ : E) {α : ι → ℝ} (hα : ∀ i, 0 < α i)
    {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) {μ : ι → ℝ}
    (hμ_mem : ∀ i, μ i ∈ Icc (0 : ℝ) 1)
    (hμ_lower : ∀ i, 1 - (1 - lam) * α i ^ lam ≤ μ i)
    (hμ_upper : ∀ i, μ i ≤ lam * α i ^ (lam - 1)) {x : E}
    (hx₀ : x ∈ d₀ +ᵥ meanEllipsoid v α 0) (hx₁ : x ∈ d₁ +ᵥ meanEllipsoid v α 1)
    (hx_fr : x ∈ frontier
      ((∑ i : ι, ((1 - μ i) * ⟪d₀, v i⟫_ℝ + μ i * ⟪d₁, v i⟫_ℝ) • v i) +ᵥ
        meanEllipsoid v α lam)) :
    d₀ = d₁ ∧ x ∈ frontier (d₀ +ᵥ meanEllipsoid v α 0) ∩
      frontier (d₁ +ᵥ meanEllipsoid v α 1) ∩
      ((∑ i : ι, ((1 - μ i) * ⟪d₀, v i⟫_ℝ + μ i * ⟪d₁, v i⟫_ℝ) • v i) +ᵥ
        (equalAxesSubspace v α : Set E)) := by
  let d_lam := ∑ i : ι, ((1 - μ i) * ⟪d₀, v i⟫_ℝ + μ i * ⟪d₁, v i⟫_ℝ) • v i
  rw [mem_vadd_meanEllipsoid_iff] at hx₀ hx₁
  simp only [Real.rpow_zero, one_pow, div_one, Real.rpow_one] at hx₀ hx₁
  rw [mem_frontier_vadd_meanEllipsoid_iff v hα] at hx_fr
  have hcoord (i : ι) : ⟪x - d_lam, v i⟫_ℝ =
      (1 - μ i) * ⟪x - d₀, v i⟫_ℝ + μ i * ⟪x - d₁, v i⟫_ℝ := by
    rw [inner_sub_left, inner_sum_basis_coord, inner_sub_left, inner_sub_left]; ring
  have htech (i : ι) := lem_technical_le (hα i) (Ioo_subset_Icc_self hlam) (hμ_mem i)
    (hμ_lower i) (hμ_upper i) ⟪x - d₀, v i⟫_ℝ ⟪x - d₁, v i⟫_ℝ
  have hsum_le : 1 ≤ (1 - lam) * (∑ i : ι, ⟪x - d₀, v i⟫_ℝ ^ 2) +
      lam * (∑ i : ι, ⟪x - d₁, v i⟫_ℝ ^ 2 / α i ^ 2) := by
    calc 1 = ∑ i : ι, ⟪x - d_lam, v i⟫_ℝ ^ 2 / (α i ^ lam) ^ 2 := hx_fr.symm
      _ = ∑ i : ι, ((1 - μ i) * ⟪x - d₀, v i⟫_ℝ + μ i * ⟪x - d₁, v i⟫_ℝ) ^ 2 / α i ^ (2 * lam) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hcoord, rpow_two_mul (hα i)]
      _ ≤ ∑ i : ι, ((1 - lam) * ⟪x - d₀, v i⟫_ℝ ^ 2 + lam * ⟪x - d₁, v i⟫_ℝ ^ 2 / α i ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ htech i
      _ = _ := by simp_rw [Finset.sum_add_distrib, mul_div_assoc, ← Finset.mul_sum]
  have hs0 : ∑ i : ι, ⟪x - d₀, v i⟫_ℝ ^ 2 = 1 := by nlinarith [hlam.1, hlam.2]
  have hs1 : ∑ i : ι, ⟪x - d₁, v i⟫_ℝ ^ 2 / α i ^ 2 = 1 := by nlinarith [hlam.1, hlam.2]
  have hterm_eq (i : ι) : ((1 - μ i) * ⟪x - d₀, v i⟫_ℝ + μ i * ⟪x - d₁, v i⟫_ℝ) ^ 2 /
      α i ^ (2 * lam) =
      (1 - lam) * ⟪x - d₀, v i⟫_ℝ ^ 2 + lam * ⟪x - d₁, v i⟫_ℝ ^ 2 / α i ^ 2 := by
    have hsum_lhs : ∑ j : ι, ((1 - μ j) * ⟪x - d₀, v j⟫_ℝ + μ j * ⟪x - d₁, v j⟫_ℝ) ^ 2 /
        α j ^ (2 * lam) = 1 :=
      (Finset.sum_congr rfl fun j _ ↦ by rw [hcoord, rpow_two_mul (hα j)]).symm.trans hx_fr
    have hsum0 : ∑ j : ι, (((1 - lam) * ⟪x - d₀, v j⟫_ℝ ^ 2 +
        lam * ⟪x - d₁, v j⟫_ℝ ^ 2 / α j ^ 2) -
        ((1 - μ j) * ⟪x - d₀, v j⟫_ℝ + μ j * ⟪x - d₁, v j⟫_ℝ) ^ 2 / α j ^ (2 * lam)) = 0 := by
      simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_div_assoc, ← Finset.mul_sum]
      rw [hs0, hs1, hsum_lhs]; ring
    exact (sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
      fun j _ ↦ sub_nonneg.mpr (htech j)).mp hsum0 i (Finset.mem_univ i))).symm
  have hcoord_eq (i : ι) : ⟪x - d₀, v i⟫_ℝ = ⟪x - d₁, v i⟫_ℝ ∧
      (α i ≠ 1 → ⟪x - d₀, v i⟫_ℝ = 0) := by
    rcases (lem_technical_eq_iff (hα i) (Ioo_subset_Icc_self hlam) (hμ_mem i)
      (hμ_lower i) (hμ_upper i)).mp (hterm_eq i) with (rfl | rfl) | ⟨h1, hxy⟩ | ⟨h0, h1⟩
    · exact False.elim (hlam.1.ne' rfl)
    · exact False.elim (hlam.2.ne rfl)
    · exact ⟨hxy, fun hne ↦ False.elim (hne h1)⟩
    · exact ⟨by rw [h0, h1], fun _ ↦ h0⟩
  have hd_eq : d₀ = d₁ := sub_eq_zero.mp <| by
    rw [← v.sum_repr' (d₀ - d₁)]
    exact Finset.sum_eq_zero fun i _ ↦ by
      have hi := (hcoord_eq i).1; rw [inner_sub_left, inner_sub_left] at hi
      rw [real_inner_comm, inner_sub_left, show ⟪d₀, v i⟫_ℝ - ⟪d₁, v i⟫_ℝ = 0 by linarith,
        zero_smul]
  refine ⟨hd_eq, ⟨?_, ?_⟩, x - d_lam, ?_, by
      change d_lam + (x - d_lam) = x; exact add_sub_cancel _ x⟩
  · rw [mem_frontier_vadd_meanEllipsoid_iff v hα]; simpa [Real.rpow_zero] using hs0
  · rw [mem_frontier_vadd_meanEllipsoid_iff v hα]; simpa [Real.rpow_one] using hs1
  · rw [SetLike.mem_coe, mem_equalAxesSubspace_iff]
    intro i hi; rw [hcoord i, ← (hcoord_eq i).1, (hcoord_eq i).2 hi]; ring

/-- Boundary characterization for `lem:outer_mean_ellipsoid` when `d₀ = d₁`. -/
theorem lem_outer_mean_ellipsoid_inter_frontier_eq {ι : Type*} [Fintype ι]
    (v : OrthonormalBasis ι ℝ E) {d₀ d₁ : E} (hd : d₀ = d₁) {α : ι → ℝ} (hα : ∀ i, 0 < α i)
    {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) {μ : ι → ℝ}
    (hμ_mem : ∀ i, μ i ∈ Icc (0 : ℝ) 1)
    (hμ_lower : ∀ i, 1 - (1 - lam) * α i ^ lam ≤ μ i)
    (hμ_upper : ∀ i, μ i ≤ lam * α i ^ (lam - 1)) :
    let d_lam := ∑ i : ι, ((1 - μ i) * ⟪d₀, v i⟫_ℝ + μ i * ⟪d₁, v i⟫_ℝ) • v i
    (d₀ +ᵥ meanEllipsoid v α 0) ∩ (d₁ +ᵥ meanEllipsoid v α 1) ∩
        frontier (d_lam +ᵥ meanEllipsoid v α lam) =
      frontier (d₀ +ᵥ meanEllipsoid v α 0) ∩ frontier (d₁ +ᵥ meanEllipsoid v α 1) ∩
        (d_lam +ᵥ (equalAxesSubspace v α : Set E)) := by
  intro d_lam; ext x; constructor
  · rintro ⟨⟨hx₀, hx₁⟩, hx_fr⟩
    exact (outer_mean_frontier_aux v d₀ d₁ hα hlam hμ_mem hμ_lower hμ_upper hx₀ hx₁ hx_fr).2
  · rintro ⟨⟨hx₀, hx₁⟩, hx_V⟩
    have hd_lam : d_lam = d₀ := by
      dsimp [d_lam]; subst hd
      calc ∑ i : ι, ((1 - μ i) * ⟪d₀, v i⟫_ℝ + μ i * ⟪d₀, v i⟫_ℝ) • v i
          = ∑ i : ι, ⟪v i, d₀⟫_ℝ • v i := Finset.sum_congr rfl fun i _ ↦ by
            rw [real_inner_comm]; congr 1; ring
        _ = d₀ := v.sum_repr' d₀
    have hcl (t : ℝ) (d : E) : IsClosed (d +ᵥ meanEllipsoid v α t) := by
      rw [meanEllipsoid_def]; exact (diagEllipsoid_isClosed v _).vadd d
    refine ⟨⟨(hcl 0 d₀).frontier_subset hx₀, (hcl 1 d₁).frontier_subset hx₁⟩, ?_⟩
    rw [mem_frontier_vadd_meanEllipsoid_iff v hα] at hx₀ ⊢
    rw [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub, SetLike.mem_coe,
      mem_equalAxesSubspace_iff] at hx_V
    rw [hd_lam] at hx_V ⊢
    calc ∑ i : ι, ⟪x - d₀, v i⟫_ℝ ^ 2 / (α i ^ lam) ^ 2
        = ∑ i : ι, ⟪x - d₀, v i⟫_ℝ ^ 2 / (α i ^ (0 : ℝ)) ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ by by_cases hi : α i = 1 <;> simp [hi, hx_V i]
      _ = 1 := hx₀

/-- Boundary characterization for `lem:outer_mean_ellipsoid` when `d₀ ≠ d₁`. -/
theorem lem_outer_mean_ellipsoid_inter_frontier_ne {ι : Type*} [Fintype ι]
    (v : OrthonormalBasis ι ℝ E) {d₀ d₁ : E} (hd : d₀ ≠ d₁) {α : ι → ℝ} (hα : ∀ i, 0 < α i)
    {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) {μ : ι → ℝ}
    (hμ_mem : ∀ i, μ i ∈ Icc (0 : ℝ) 1)
    (hμ_lower : ∀ i, 1 - (1 - lam) * α i ^ lam ≤ μ i)
    (hμ_upper : ∀ i, μ i ≤ lam * α i ^ (lam - 1)) :
    let d_lam := ∑ i : ι, ((1 - μ i) * ⟪d₀, v i⟫_ℝ + μ i * ⟪d₁, v i⟫_ℝ) • v i
    (d₀ +ᵥ meanEllipsoid v α 0) ∩ (d₁ +ᵥ meanEllipsoid v α 1) ∩
        frontier (d_lam +ᵥ meanEllipsoid v α lam) = ∅ := by
  intro d_lam; rw [eq_empty_iff_forall_notMem]
  rintro x ⟨⟨hx₀, hx₁⟩, hx_fr⟩
  exact hd (outer_mean_frontier_aux v d₀ d₁ hα hlam hμ_mem hμ_lower hμ_upper hx₀ hx₁ hx_fr).1

end OuterMeanEllipsoid

/-! ### The General Mean Ellipsoid Theorem (`thm:general_mean_ellipsoid`) -/

section GeneralMeanEllipsoid

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma smul_vadd_eq (r : ℝ) (c : E) (S : Set E) :
    r • (c +ᵥ S) = (r • c) +ᵥ (r • S) := by
  ext z; simp only [mem_smul_set, mem_vadd_set, vadd_eq_add]; refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨r • x, ⟨x, hx, rfl⟩, (smul_add r c x).symm⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨c + x, ⟨x, hx, rfl⟩, smul_add r c x⟩

private lemma scale_vadd_meanEllipsoid {ι : Type*} [Fintype ι]
    (v : OrthonormalBasis ι ℝ E) {α : ι → ℝ} (hα : ∀ i, 0 < α i)
    {r₀ r₁ : ℝ} (hr₀ : 0 < r₀) (hr₁ : 0 < r₁) (lam : ℝ) (c : E) :
    r₀ • ((r₀⁻¹ • c) +ᵥ meanEllipsoid v (fun i ↦ (r₁ / r₀) * α i) lam) =
      c +ᵥ (r₀ ^ (1 - lam) * r₁ ^ lam) • meanEllipsoid v α lam := by
  have hrlam : 0 < r₀ ^ (1 - lam) * r₁ ^ lam :=
    mul_pos (Real.rpow_pos_of_pos hr₀ _) (Real.rpow_pos_of_pos hr₁ _)
  rw [smul_vadd_eq, smul_smul, mul_inv_cancel₀ hr₀.ne', one_smul, meanEllipsoid_def,
    meanEllipsoid_def, smul_diagEllipsoid v _ hr₀, smul_diagEllipsoid v _ hrlam]
  congr 2; ext i
  rw [Real.mul_rpow (div_pos hr₁ hr₀).le (hα i).le, Real.div_rpow hr₁.le hr₀.le,
    Real.rpow_sub hr₀, Real.rpow_one]
  have hpow : r₀ ^ lam ≠ 0 := (Real.rpow_pos_of_pos hr₀ lam).ne'; field_simp

private lemma span_smul_orthogonal {r : ℝ} (hr : r ≠ 0) (u : E) :
    (Submodule.span ℝ {r • u})ᗮ = (Submodule.span ℝ {u})ᗮ := by
  congr 1; apply le_antisymm <;> rw [Submodule.span_le, singleton_subset_iff, SetLike.mem_coe]
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_singleton u))
  · have hmem := Submodule.smul_mem _ r⁻¹ (Submodule.subset_span (mem_singleton (r • u)))
    rwa [smul_smul, inv_mul_cancel₀ hr, one_smul] at hmem

/-- **General Mean Ellipsoid Theorem** (`thm:general_mean_ellipsoid`):
simultaneous geometric-mean containment and boundary characterization for pairs of inner and
outer homothetic ellipsoids around convex bodies `K` and `L`. -/
theorem thm_general_mean_ellipsoid {ι : Type*} [Fintype ι]
    (v : OrthonormalBasis ι ℝ E) (c₀ c₁ d₀ d₁ : E) {α : ι → ℝ} (hα : ∀ i, 0 < α i)
    {r₀ r₁ R₀ R₁ : ℝ} (hr₀ : 0 < r₀) (hr₁ : 0 < r₁) (hR₀ : 0 < R₀) (hR₁ : 0 < R₁)
    {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1) {μ : ι → ℝ} (hμ_mem : ∀ i, μ i ∈ Icc (0 : ℝ) 1)
    (hμ_lower : ∀ i, 1 - (1 - lam) * ((R₁ / R₀) * α i) ^ lam ≤ μ i)
    (hμ_upper : ∀ i, μ i ≤ lam * ((R₁ / R₀) * α i) ^ (lam - 1))
    {K L : Set E} (hK : Convex ℝ K)
    (hK_sub₀ : c₀ +ᵥ r₀ • meanEllipsoid v α 0 ⊆ K)
    (hK_sub₁ : c₁ +ᵥ r₁ • meanEllipsoid v α 1 ⊆ K)
    (hL_sub : L ⊆ (d₀ +ᵥ R₀ • meanEllipsoid v α 0) ∩ (d₁ +ᵥ R₁ • meanEllipsoid v α 1)) :
    let c_lam := (1 - lam) • c₀ + lam • c₁
    let d_lam := ∑ i : ι, ((1 - μ i) * ⟪d₀, v i⟫_ℝ + μ i * ⟪d₁, v i⟫_ℝ) • v i
    let r_lam := r₀ ^ (1 - lam) * r₁ ^ lam
    let R_lam := R₀ ^ (1 - lam) * R₁ ^ lam
    c_lam +ᵥ r_lam • meanEllipsoid v α lam ⊆ K ∧
      L ⊆ d_lam +ᵥ R_lam • meanEllipsoid v α lam ∧
      (lam ∈ Ioo (0 : ℝ) 1 →
        (∀ x ∈ frontier (c_lam +ᵥ r_lam • meanEllipsoid v α lam) ∩ frontier K,
          x ∈ c_lam +ᵥ ((equalAxesSubspace v (fun i ↦ (r₁ / r₀) * α i) ⊓
            (Submodule.span ℝ {c₀ - c₁})ᗮ : Submodule ℝ E) : Set E)) ∧
        (∀ x ∈ frontier (d_lam +ᵥ R_lam • meanEllipsoid v α lam) ∩ frontier L,
          x ∈ d_lam +ᵥ (equalAxesSubspace v (fun i ↦ (R₁ / R₀) * α i) : Set E) ∧
            x ∈ frontier (d₀ +ᵥ R₀ • meanEllipsoid v α 0) ∩
              frontier (d₁ +ᵥ R₁ • meanEllipsoid v α 1) ∧
            d₀ = d₁)) := by
  intro c_lam d_lam r_lam R_lam
  let β : ι → ℝ := fun i ↦ (r₁ / r₀) * α i
  have hβ : ∀ i, 0 < β i := fun i ↦ mul_pos (div_pos hr₁ hr₀) (hα i)
  let c₀' : E := r₀⁻¹ • c₀; let c₁' : E := r₀⁻¹ • c₁
  let c_lam' : E := (1 - lam) • c₀' + lam • c₁'
  have hc_lam' : r₀⁻¹ • c_lam = c_lam' := by dsimp [c_lam', c₀', c₁', c_lam]; module
  have hc0_eq : r₀ • (c₀' +ᵥ meanEllipsoid v β 0) = c₀ +ᵥ r₀ • meanEllipsoid v α 0 := by
    simpa using scale_vadd_meanEllipsoid v hα hr₀ hr₁ 0 c₀
  have hc1_eq : r₀ • (c₁' +ᵥ meanEllipsoid v β 1) = c₁ +ᵥ r₁ • meanEllipsoid v α 1 := by
    simpa using scale_vadd_meanEllipsoid v hα hr₀ hr₁ 1 c₁
  have hsc_inner : r₀ • (c_lam' +ᵥ meanEllipsoid v β lam) =
      c_lam +ᵥ r_lam • meanEllipsoid v α lam := by
    simpa [hc_lam'] using scale_vadd_meanEllipsoid v hα hr₀ hr₁ lam c_lam
  have hK₀' : c₀' +ᵥ meanEllipsoid v β 0 ⊆ r₀⁻¹ • K := fun y hy ↦
    ⟨r₀ • y, hK_sub₀ (hc0_eq ▸ Set.smul_mem_smul_set hy),
      by change r₀⁻¹ • (r₀ • y) = y; rw [smul_smul, inv_mul_cancel₀ hr₀.ne', one_smul]⟩
  have hK₁' : c₁' +ᵥ meanEllipsoid v β 1 ⊆ r₀⁻¹ • K := fun y hy ↦
    ⟨r₀ • y, hK_sub₁ (hc1_eq ▸ Set.smul_mem_smul_set hy),
      by change r₀⁻¹ • (r₀ • y) = y; rw [smul_smul, inv_mul_cancel₀ hr₀.ne', one_smul]⟩
  have hK_conv' : Convex ℝ (r₀⁻¹ • K) := hK.smul r₀⁻¹
  have hK_inner : c_lam +ᵥ r_lam • meanEllipsoid v α lam ⊆ K := by
    have hK_inner' : c_lam' +ᵥ meanEllipsoid v β lam ⊆ r₀⁻¹ • K := by
      refine (lem_inner_mean_ellipsoid_subset v c₀' c₁' hβ hlam).trans ?_
      rintro _ ⟨_, ⟨u, hu, rfl⟩, _, ⟨w, hw, rfl⟩, rfl⟩
      exact hK_conv' (hK₀' hu) (hK₁' hw) (sub_nonneg.mpr hlam.2) hlam.1 (sub_add_cancel 1 lam)
    rw [← hsc_inner]; rintro _ ⟨y, hy, rfl⟩
    obtain ⟨z, hz, hyz⟩ := hK_inner' hy
    change r₀ • y ∈ K; rw [← hyz, smul_smul, mul_inv_cancel₀ hr₀.ne', one_smul]; exact hz
  let γ : ι → ℝ := fun i ↦ (R₁ / R₀) * α i
  have hγ : ∀ i, 0 < γ i := fun i ↦ mul_pos (div_pos hR₁ hR₀) (hα i)
  let d₀' : E := R₀⁻¹ • d₀; let d₁' : E := R₀⁻¹ • d₁
  let d_lam' : E := ∑ i : ι, ((1 - μ i) * ⟪d₀', v i⟫_ℝ + μ i * ⟪d₁', v i⟫_ℝ) • v i
  have hd_lam' : R₀⁻¹ • d_lam = d_lam' := by
    dsimp [d_lam', d₀', d₁', d_lam]; rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [smul_smul, real_inner_smul_left, real_inner_smul_left]; congr 1; ring
  have hd0_eq : R₀ • (d₀' +ᵥ meanEllipsoid v γ 0) = d₀ +ᵥ R₀ • meanEllipsoid v α 0 := by
    simpa using scale_vadd_meanEllipsoid v hα hR₀ hR₁ 0 d₀
  have hd1_eq : R₀ • (d₁' +ᵥ meanEllipsoid v γ 1) = d₁ +ᵥ R₁ • meanEllipsoid v α 1 := by
    simpa using scale_vadd_meanEllipsoid v hα hR₀ hR₁ 1 d₁
  have hsc_outer : R₀ • (d_lam' +ᵥ meanEllipsoid v γ lam) =
      d_lam +ᵥ R_lam • meanEllipsoid v α lam := by
    simpa [hd_lam'] using scale_vadd_meanEllipsoid v hα hR₀ hR₁ lam d_lam
  have hL_outer : L ⊆ d_lam +ᵥ R_lam • meanEllipsoid v α lam := fun x hx ↦ by
    have hx0' : R₀⁻¹ • x ∈ d₀' +ᵥ meanEllipsoid v γ 0 :=
      (mem_smul_set_iff_inv_smul_mem₀ hR₀.ne' _ x).mp (hd0_eq.symm ▸ (hL_sub hx).1)
    have hx1' : R₀⁻¹ • x ∈ d₁' +ᵥ meanEllipsoid v γ 1 :=
      (mem_smul_set_iff_inv_smul_mem₀ hR₀.ne' _ x).mp (hd1_eq.symm ▸ (hL_sub hx).2)
    rw [← hsc_outer]
    exact ⟨R₀⁻¹ • x,
      lem_outer_mean_ellipsoid_subset v d₀' d₁' hγ hlam hμ_mem hμ_lower hμ_upper ⟨hx0', hx1'⟩,
      by change R₀ • (R₀⁻¹ • x) = x; rw [smul_smul, mul_inv_cancel₀ hR₀.ne', one_smul]⟩
  refine ⟨hK_inner, hL_outer, fun hlam_oo ↦ ⟨fun x ⟨hx_frE, hx_frK⟩ ↦ ?_,
      fun x ⟨hx_frE, hx_frL⟩ ↦ ?_⟩⟩
  · have hx_mem' : r₀⁻¹ • x ∈ c_lam' +ᵥ meanEllipsoid v β lam := by
      have hcl : IsClosed (c_lam' +ᵥ meanEllipsoid v β lam) := by
        rw [meanEllipsoid_def]; exact (diagEllipsoid_isClosed v _).vadd _
      have hx_mem : x ∈ c_lam +ᵥ r_lam • meanEllipsoid v α lam := by
        rw [← hsc_inner]; exact (hcl.smul₀ r₀).frontier_subset (hsc_inner.symm ▸ hx_frE)
      rwa [← hsc_inner, mem_smul_set_iff_inv_smul_mem₀ hr₀.ne'] at hx_mem
    have hx_frK' : r₀⁻¹ • x ∈ frontier (r₀⁻¹ • K) := by
      rw [frontier_smul_pos_eq (inv_pos.mpr hr₀)]; exact Set.smul_mem_smul_set hx_frK
    obtain ⟨y, ⟨hy_V, hy_orth⟩, hy_eq⟩ := (inner_mean_ellipsoid_convex_boundary_subset v c₀' c₁'
      hβ hlam_oo hK_conv' hK₀' hK₁').2 (r₀⁻¹ • x) ⟨hx_mem', hx_frK'⟩ |>.2
    rw [show c₀' - c₁' = r₀⁻¹ • (c₀ - c₁) by dsimp [c₀', c₁']; module,
      span_smul_orthogonal (inv_ne_zero hr₀.ne')] at hy_orth
    refine ⟨r₀ • y, ⟨(equalAxesSubspace v β).smul_mem r₀ hy_V,
      (Submodule.span ℝ {c₀ - c₁})ᗮ.smul_mem r₀ hy_orth⟩, ?_⟩
    have hxy := congrArg (r₀ • ·) hy_eq; dsimp only at hxy; rw [vadd_eq_add, smul_add] at hxy
    have hcl0 : r₀ • ((1 - lam) • c₀' + lam • c₁') = c_lam := by
      rw [show (1 - lam) • c₀' + lam • c₁' = c_lam' from rfl, ← hc_lam', smul_smul,
        mul_inv_cancel₀ hr₀.ne', one_smul]
    rw [hcl0, smul_smul, mul_inv_cancel₀ hr₀.ne', one_smul] at hxy; simpa [vadd_eq_add] using hxy
  · have hcl_inter : IsClosed ((d₀ +ᵥ R₀ • meanEllipsoid v α 0) ∩
        (d₁ +ᵥ R₁ • meanEllipsoid v α 1)) := by
      have hcl (t r : ℝ) (d : E) : IsClosed (d +ᵥ r • meanEllipsoid v α t) := by
        rw [meanEllipsoid_def]; exact ((diagEllipsoid_isClosed v _).smul₀ r).vadd _
      exact (hcl 0 R₀ d₀).inter (hcl 1 R₁ d₁)
    have hx_cl := closure_minimal hL_sub hcl_inter (frontier_subset_closure hx_frL)
    have hx_sub0' : R₀⁻¹ • x ∈ d₀' +ᵥ meanEllipsoid v γ 0 :=
      (mem_smul_set_iff_inv_smul_mem₀ hR₀.ne' _ x).mp (hd0_eq.symm ▸ hx_cl.1)
    have hx_sub1' : R₀⁻¹ • x ∈ d₁' +ᵥ meanEllipsoid v γ 1 :=
      (mem_smul_set_iff_inv_smul_mem₀ hR₀.ne' _ x).mp (hd1_eq.symm ▸ hx_cl.2)
    have hx_fr' : R₀⁻¹ • x ∈ frontier (d_lam' +ᵥ meanEllipsoid v γ lam) := by
      rw [← hsc_outer, frontier_smul_pos_eq hR₀, mem_smul_set_iff_inv_smul_mem₀ hR₀.ne'] at hx_frE
      exact hx_frE
    obtain ⟨hd_eq', ⟨hx_fr0', hx_fr1'⟩, hx_V'⟩ := outer_mean_frontier_aux v d₀' d₁' hγ hlam_oo
      hμ_mem hμ_lower hμ_upper hx_sub0' hx_sub1' hx_fr'
    have hd_eq : d₀ = d₁ := by
      have := congrArg (R₀ • ·) hd_eq'; simpa [d₀', d₁', smul_smul, hR₀.ne'] using this
    refine ⟨?_, ⟨?_, ?_⟩, hd_eq⟩
    · obtain ⟨y, hy_V, hy_eq⟩ := hx_V'
      refine ⟨R₀ • y, (equalAxesSubspace v γ).smul_mem R₀ hy_V, ?_⟩
      have hxy := congrArg (R₀ • ·) hy_eq; dsimp only at hxy; rw [vadd_eq_add, smul_add] at hxy
      change R₀ • d_lam' + R₀ • y = R₀ • (R₀⁻¹ • x) at hxy
      rw [← hd_lam', smul_smul, mul_inv_cancel₀ hR₀.ne', one_smul,
        smul_smul, mul_inv_cancel₀ hR₀.ne', one_smul] at hxy; simpa [vadd_eq_add] using hxy
    · rw [← hd0_eq, frontier_smul_pos_eq hR₀]
      exact ⟨R₀⁻¹ • x, hx_fr0',
        by change R₀ • (R₀⁻¹ • x) = x; rw [smul_smul, mul_inv_cancel₀ hR₀.ne', one_smul]⟩
    · rw [← hd1_eq, frontier_smul_pos_eq hR₀]
      exact ⟨R₀⁻¹ • x, hx_fr1',
        by change R₀ • (R₀⁻¹ • x) = x; rw [smul_smul, mul_inv_cancel₀ hR₀.ne', one_smul]⟩

end GeneralMeanEllipsoid

end Papers.arxiv_2602_14847
