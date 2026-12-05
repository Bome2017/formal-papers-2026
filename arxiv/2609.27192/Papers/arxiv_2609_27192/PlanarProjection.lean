module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergii Myroshnychenko, Dmitry Ryabogin,
   Christos Saroglou, "On convex bodies with rotationally symmetric planar projections",
   arXiv:2609.27192, https://arxiv.org/abs/2609.27192. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.JohnUniqueness
public import PaperLib.Geometry.Convex.Tomography.Basic
public import PaperLib.Geometry.Sphere.LinearIsometry

import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Planar Rotations, Orthogonal Projections, and Complete Orthogonal Subgroups

This module formalizes the geometric foundations for planar rotations, orthogonal projections of
convex bodies, and complete orthogonal subgroups under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_27192.IsCompleteOrthogonalSubgroup`,
  `Papers.arxiv_2609_27192.isCompleteOrthogonalSubgroup_top`,
  `Papers.arxiv_2609_27192.isCompleteOrthogonalSubgroup_zpowers_finTwo`: complete orthogonal
  subgroups $G \le O(P)$, with benchmark confirmations for `⊤` on any nontrivial
  finite-dimensional real inner product space and cyclic rotation subgroups of order `q ≥ 3` on
  `EuclideanSpace ℝ (Fin 2)`.
- `Papers.arxiv_2609_27192.IsPlaneRotationByAngle`,
  `Papers.arxiv_2609_27192.exists_isPlaneRotationByAngle`,
  `Papers.arxiv_2609_27192.isPlaneRotationByAngle_iff_isRotation_and_inner`: planar rotation by
  angle $\theta$ in a $2$-dimensional inner product space, with determinant-$1$ orientation,
  inverse-angle symmetry, basis-free inner-product characterization, and universal existence.
- `Papers.arxiv_2609_27192.orthogonalProj`, `Papers.arxiv_2609_27192.coe_orthogonalProj`,
  `Papers.arxiv_2609_27192.innerSupportFun_orthogonalProj`: orthogonal projection $K \mid P$ of
  a convex body onto a subspace $P$ admitting an orthogonal projection, and
  $h_{K \mid P}(u) = h_K(u)$.
- `Papers.arxiv_2609_27192.HasCompleteProjectionSymmetry`: translational complete symmetry of
  $K \mid P$.

## Source correspondence

Formalizes `RotTransSC2_revised.tex` (`arXiv:2609.27192v1`),
Sections 1–2 (lines 132–150, 248–269).
-/

public section

open scoped Matrix RealInnerProductSpace InnerProductSpace Pointwise Topology
open MeasureTheory Metric Set

namespace Papers.arxiv_2609_27192

open LinearIsometryEquiv ConvexBody

/-! ### Complete Orthogonal Subgroups and Plane Rotations -/

section CompleteSubgroup

variable {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P]

/-- A subgroup $G \le O(P)$ is complete if every origin-symmetric ellipsoid preserved by every
element of $G$ is a centered Euclidean closed ball of positive radius. -/
def IsCompleteOrthogonalSubgroup (G : Subgroup (P ≃ₗᵢ[ℝ] P)) : Prop :=
  ∀ E_set : Set P, Convex.IsEllipsoid E_set → (∀ x ∈ E_set, -x ∈ E_set) →
    (∀ φ ∈ G, φ '' E_set = E_set) → ∃ r > 0, E_set = Metric.closedBall (0 : P) r

/-- Definitional unfolding of `IsCompleteOrthogonalSubgroup`. -/
theorem isCompleteOrthogonalSubgroup_def (G : Subgroup (P ≃ₗᵢ[ℝ] P)) :
    IsCompleteOrthogonalSubgroup G ↔
      ∀ E_set : Set P, Convex.IsEllipsoid E_set → (∀ x ∈ E_set, -x ∈ E_set) →
        (∀ φ ∈ G, φ '' E_set = E_set) → ∃ r > 0, E_set = Metric.closedBall (0 : P) r :=
  Iff.rfl

/-- Characterization of `IsCompleteOrthogonalSubgroup`. -/
@[simp, grind =]
theorem isCompleteOrthogonalSubgroup_iff {G : Subgroup (P ≃ₗᵢ[ℝ] P)} :
    IsCompleteOrthogonalSubgroup G ↔
      ∀ E_set : Set P, Convex.IsEllipsoid E_set → (∀ x ∈ E_set, -x ∈ E_set) →
        (∀ φ ∈ G, φ '' E_set = E_set) → ∃ r > 0, E_set = Metric.closedBall (0 : P) r :=
  Iff.rfl

/-- Monotonicity: any subgroup containing a complete orthogonal subgroup is complete. -/
theorem IsCompleteOrthogonalSubgroup.mono {G H : Subgroup (P ≃ₗᵢ[ℝ] P)} (hGH : G ≤ H)
    (hG : IsCompleteOrthogonalSubgroup G) : IsCompleteOrthogonalSubgroup H :=
  fun E_set hE hsymm hH ↦ hG E_set hE hsymm fun φ hφ ↦ hH φ (hGH hφ)

end CompleteSubgroup

section PlaneRotation

variable {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P]

/-- A linear isometry equivalence $\varphi \colon P \simeq_{\mathrm{li}} P$ is a plane rotation by
angle $\theta$ if there exists an orthonormal basis `(b 0, b 1)` of $P$ in which $\varphi$ acts by
$\cos\theta \cdot b_0 + \sin\theta \cdot b_1$ and $-\sin\theta \cdot b_0 + \cos\theta \cdot b_1$.
-/
def IsPlaneRotationByAngle (φ : P ≃ₗᵢ[ℝ] P) (θ : ℝ) : Prop :=
  ∃ b : OrthonormalBasis (Fin 2) ℝ P,
    φ (b 0) = Real.cos θ • b 0 + Real.sin θ • b 1 ∧
      φ (b 1) = (-Real.sin θ) • b 0 + Real.cos θ • b 1

/-- Definitional unfolding of `IsPlaneRotationByAngle`. -/
theorem isPlaneRotationByAngle_def (φ : P ≃ₗᵢ[ℝ] P) (θ : ℝ) :
    IsPlaneRotationByAngle φ θ ↔
      ∃ b : OrthonormalBasis (Fin 2) ℝ P,
        φ (b 0) = Real.cos θ • b 0 + Real.sin θ • b 1 ∧
          φ (b 1) = (-Real.sin θ) • b 0 + Real.cos θ • b 1 :=
  Iff.rfl

/-- Characterization of `IsPlaneRotationByAngle`. -/
@[simp, grind =]
theorem isPlaneRotationByAngle_iff {φ : P ≃ₗᵢ[ℝ] P} {θ : ℝ} :
    IsPlaneRotationByAngle φ θ ↔
      ∃ b : OrthonormalBasis (Fin 2) ℝ P,
        φ (b 0) = Real.cos θ • b 0 + Real.sin θ • b 1 ∧
          φ (b 1) = (-Real.sin θ) • b 0 + Real.cos θ • b 1 :=
  Iff.rfl

/-- Every plane rotation has determinant `1` and is therefore a rotation. -/
theorem IsPlaneRotationByAngle.isRotation {φ : P ≃ₗᵢ[ℝ] P} {θ : ℝ}
    (hφ : IsPlaneRotationByAngle φ θ) : φ.IsRotation := by
  obtain ⟨b, h0, h1⟩ := hφ
  rw [isRotation_iff, ← LinearMap.det_toMatrix b.toBasis]
  have hmat : LinearMap.toMatrix b.toBasis b.toBasis φ.toLinearMap =
      Matrix.of ![![Real.cos θ, -Real.sin θ], ![Real.sin θ, Real.cos θ]] := by
    ext i j
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis]
    fin_cases j <;> fin_cases i <;>
      simp [h0, h1]
  rw [hmat, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination Real.cos_sq_add_sin_sq θ

/-- The inverse of a plane rotation by angle $\theta$ is also a plane rotation by angle $\theta$
(with respect to the basis obtained by negating the second basis vector). -/
theorem IsPlaneRotationByAngle.symm {φ : P ≃ₗᵢ[ℝ] P} {θ : ℝ}
    (hφ : IsPlaneRotationByAngle φ θ) : IsPlaneRotationByAngle φ.symm θ := by
  obtain ⟨b, h0, h1⟩ := hφ
  let v : Fin 2 → P := ![b 0, -b 1]
  have hv_orth : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [v, b.orthonormal.norm_eq_one,
        b.orthonormal.inner_eq_zero, inner_neg_left, inner_neg_right]
  have hv_span : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
    intro x _
    have hx : x ∈ Submodule.span ℝ (Set.range b) := b.toBasis.span_eq ▸ Submodule.mem_top
    refine Submodule.span_le.mpr ?_ hx
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact Submodule.subset_span ⟨0, rfl⟩
    · have hmem : -b 1 ∈ Submodule.span ℝ (Set.range v) :=
        Submodule.subset_span ⟨1, rfl⟩
      simpa using Submodule.neg_mem _ hmem
  let b' : OrthonormalBasis (Fin 2) ℝ P := OrthonormalBasis.mk hv_orth hv_span
  have hb'0 : b' 0 = b 0 := by simp [b', v]
  have hb'1 : b' 1 = -b 1 := by simp [b', v]
  have hsymm0 : φ.symm (b 0) = Real.cos θ • b 0 + (-Real.sin θ) • b 1 := by
    apply φ.injective
    rw [φ.apply_symm_apply, _root_.map_add, _root_.map_smul, _root_.map_smul, h0, h1]
    have htrig : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    have hcalc : Real.cos θ • (Real.cos θ • b 0 + Real.sin θ • b 1) +
          (-Real.sin θ) • ((-Real.sin θ) • b 0 + Real.cos θ • b 1) =
          (Real.cos θ ^ 2 + Real.sin θ ^ 2) • b 0 := by
      module
    rw [hcalc, htrig, one_smul]
  have hsymm1 : φ.symm (b 1) = Real.sin θ • b 0 + Real.cos θ • b 1 := by
    apply φ.injective
    rw [φ.apply_symm_apply, _root_.map_add, _root_.map_smul, _root_.map_smul, h0, h1]
    have htrig : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    have hcalc : Real.sin θ • (Real.cos θ • b 0 + Real.sin θ • b 1) +
          Real.cos θ • ((-Real.sin θ) • b 0 + Real.cos θ • b 1) =
          (Real.cos θ ^ 2 + Real.sin θ ^ 2) • b 1 := by
      module
    rw [hcalc, htrig, one_smul]
  refine ⟨b', ?_, ?_⟩
  · rw [hb'0, hb'1, hsymm0, smul_neg, neg_smul]
  · rw [hb'0, hb'1, map_neg, hsymm1]
    module

/-- Every `2`-dimensional real inner product space admits a plane rotation by any angle $\theta$. -/
theorem exists_isPlaneRotationByAngle (hdim : Module.finrank ℝ P = 2) (θ : ℝ) :
    ∃ φ : P ≃ₗᵢ[ℝ] P, IsPlaneRotationByAngle φ θ := by
  have : FiniteDimensional ℝ P := Module.finite_of_finrank_eq_succ hdim
  let b : OrthonormalBasis (Fin 2) ℝ P := (stdOrthonormalBasis ℝ P).reindex (finCongr hdim)
  let M : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of ![![Real.cos θ, -Real.sin θ], ![Real.sin θ, Real.cos θ]]
  let T : P →ₗ[ℝ] P := Matrix.toLin b.toBasis b.toBasis M
  have hT0 : T (b 0) = Real.cos θ • b 0 + Real.sin θ • b 1 := by
    have h0 := Matrix.toLin_self b.toBasis b.toBasis M 0
    change T (b 0) = _ at h0
    rw [h0, Fin.sum_univ_two]
    simp [M]
  have hT1 : T (b 1) = (-Real.sin θ) • b 0 + Real.cos θ • b 1 := by
    have h1 := Matrix.toLin_self b.toBasis b.toBasis M 1
    change T (b 1) = _ at h1
    rw [h1, Fin.sum_univ_two]
    simp [M]
  have hT_inner : ∀ x y : P, ⟪T x, T y⟫_ℝ = ⟪x, y⟫_ℝ := by
    intro x y
    have hinner_b : ∀ i j : Fin 2, ⟪T (b i), T (b j)⟫_ℝ = ⟪b i, b j⟫_ℝ := by
      intro i j
      have h00 : ⟪b 0, b 0⟫_ℝ = 1 := by simp [b.orthonormal.norm_eq_one]
      have h11 : ⟪b 1, b 1⟫_ℝ = 1 := by simp [b.orthonormal.norm_eq_one]
      have h01 : ⟪b 0, b 1⟫_ℝ = 0 := b.orthonormal.inner_eq_zero (by decide)
      have h10 : ⟪b 1, b 0⟫_ℝ = 0 := b.orthonormal.inner_eq_zero (by decide)
      fin_cases i <;> fin_cases j
      · change ⟪T (b 0), T (b 0)⟫_ℝ = ⟪b 0, b 0⟫_ℝ
        rw [hT0, inner_add_left, inner_add_right, inner_add_right]
        simp only [real_inner_smul_left, real_inner_smul_right, h00, h11, h01, h10]
        linear_combination Real.cos_sq_add_sin_sq θ
      · change ⟪T (b 0), T (b 1)⟫_ℝ = ⟪b 0, b 1⟫_ℝ
        rw [hT0, hT1, inner_add_left, inner_add_right, inner_add_right]
        simp only [real_inner_smul_left, real_inner_smul_right, h00, h11, h01, h10]
        ring
      · change ⟪T (b 1), T (b 0)⟫_ℝ = ⟪b 1, b 0⟫_ℝ
        rw [hT0, hT1, inner_add_left, inner_add_right, inner_add_right]
        simp only [real_inner_smul_left, real_inner_smul_right, h00, h11, h01, h10]
        ring
      · change ⟪T (b 1), T (b 1)⟫_ℝ = ⟪b 1, b 1⟫_ℝ
        rw [hT1, inner_add_left, inner_add_right, inner_add_right]
        simp only [real_inner_smul_left, real_inner_smul_right, h00, h11, h01, h10]
        linear_combination Real.sin_sq_add_cos_sq θ
    rw [← b.toBasis.sum_repr x, ← b.toBasis.sum_repr y]
    simp only [map_sum, LinearMap.map_smul, sum_inner, inner_sum, real_inner_smul_left,
      real_inner_smul_right, OrthonormalBasis.coe_toBasis]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hinner_b j i]
  let f : P →ₗᵢ[ℝ] P := LinearMap.isometryOfInner T hT_inner
  have hfinj : Function.Injective f := f.isometry.injective
  have hfsurj : Function.Surjective f := LinearMap.surjective_of_injective hfinj
  let φ : P ≃ₗᵢ[ℝ] P := LinearIsometryEquiv.ofSurjective f hfsurj
  refine ⟨φ, b, ?_, ?_⟩
  · change T (b 0) = Real.cos θ • b 0 + Real.sin θ • b 1
    exact hT0
  · change T (b 1) = (-Real.sin θ) • b 0 + Real.cos θ • b 1
    exact hT1

/-- Basis-free characterization of `IsPlaneRotationByAngle` in a `2`-dimensional real inner product
space: $\varphi$ is a plane rotation by angle $\theta$ iff $\varphi$ is a rotation (`det = 1`) and
$\langle \varphi u, u \rangle = \cos\theta \, \|u\|^2$ for all $u \in P$. -/
theorem isPlaneRotationByAngle_iff_isRotation_and_inner (hdim : Module.finrank ℝ P = 2)
    {φ : P ≃ₗᵢ[ℝ] P} {θ : ℝ} :
    IsPlaneRotationByAngle φ θ ↔
      φ.IsRotation ∧ ∀ u : P, ⟪φ u, u⟫_ℝ = Real.cos θ * ‖u‖ ^ 2 := by
  have : FiniteDimensional ℝ P := Module.finite_of_finrank_eq_succ hdim
  constructor
  · intro hφ
    refine ⟨hφ.isRotation, fun u ↦ ?_⟩
    obtain ⟨b, h0, h1⟩ := hφ
    have hb : u = ⟪b 0, u⟫_ℝ • b 0 + ⟪b 1, u⟫_ℝ • b 1 := by
      have h := b.sum_repr' u
      rw [Fin.sum_univ_two] at h
      exact h.symm
    have h00 : ⟪b 0, b 0⟫_ℝ = 1 := by simp [b.orthonormal.norm_eq_one]
    have h11 : ⟪b 1, b 1⟫_ℝ = 1 := by simp [b.orthonormal.norm_eq_one]
    have h01 : ⟪b 0, b 1⟫_ℝ = 0 := b.orthonormal.inner_eq_zero (by decide)
    have h10 : ⟪b 1, b 0⟫_ℝ = 0 := b.orthonormal.inner_eq_zero (by decide)
    have hnorm : ‖u‖ ^ 2 = ⟪b 0, u⟫_ℝ ^ 2 + ⟪b 1, u⟫_ℝ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      conv_lhs => rw [hb]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        h00, h11, h01, h10]
      ring
    conv_lhs => rw [hb]
    simp only [_root_.map_add, _root_.map_smul, h0, h1, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, h00, h11, h01, h10]
    rw [hnorm]
    ring
  · rintro ⟨hrot, hinner⟩
    let b₀ : OrthonormalBasis (Fin 2) ℝ P := (stdOrthonormalBasis ℝ P).reindex (finCongr hdim)
    let e₀ : P := b₀ 0
    let e₁ : P := b₀ 1
    have he₀_norm : ‖e₀‖ = 1 := b₀.orthonormal.norm_eq_one 0
    have he₁_norm : ‖e₁‖ = 1 := b₀.orthonormal.norm_eq_one 1
    have he₀₁ : ⟪e₀, e₁⟫_ℝ = 0 := b₀.orthonormal.inner_eq_zero (by decide)
    have he₁₀ : ⟪e₁, e₀⟫_ℝ = 0 := b₀.orthonormal.inner_eq_zero (by decide)
    have hφ0_c0 : ⟪e₀, φ e₀⟫_ℝ = Real.cos θ := by
      rw [real_inner_comm, hinner e₀, he₀_norm, one_pow, mul_one]
    have hφ1_c1 : ⟪e₁, φ e₁⟫_ℝ = Real.cos θ := by
      rw [real_inner_comm, hinner e₁, he₁_norm, one_pow, mul_one]
    have hφ0_exp : φ e₀ = Real.cos θ • e₀ + ⟪e₁, φ e₀⟫_ℝ • e₁ := by
      have h := (b₀.sum_repr' (φ e₀)).symm
      rw [Fin.sum_univ_two] at h
      simpa [e₀, e₁, hφ0_c0] using h
    have hφ1_exp : φ e₁ = ⟪e₀, φ e₁⟫_ℝ • e₀ + Real.cos θ • e₁ := by
      have h := (b₀.sum_repr' (φ e₁)).symm
      rw [Fin.sum_univ_two] at h
      simpa [e₀, e₁, hφ1_c1] using h
    have hskew : ⟪e₀, φ e₁⟫_ℝ + ⟪e₁, φ e₀⟫_ℝ = 0 := by
      have hsum : ⟪φ (e₀ + e₁), e₀ + e₁⟫_ℝ = Real.cos θ * ‖e₀ + e₁‖ ^ 2 := hinner (e₀ + e₁)
      have hnsq : ‖e₀ + e₁‖ ^ 2 = 2 := by
        rw [norm_add_sq_real, he₀_norm, he₁_norm, he₀₁]; norm_num
      rw [hnsq, _root_.map_add, inner_add_left, inner_add_right, inner_add_right,
        hinner e₀, hinner e₁, he₀_norm, he₁_norm, one_pow, mul_one] at hsum
      have hcomm1 : ⟪φ e₀, e₁⟫_ℝ = ⟪e₁, φ e₀⟫_ℝ := real_inner_comm _ _
      have hcomm2 : ⟪φ e₁, e₀⟫_ℝ = ⟪e₀, φ e₁⟫_ℝ := real_inner_comm _ _
      linarith
    have hdet_eq : 1 = Real.cos θ * Real.cos θ - ⟪e₀, φ e₁⟫_ℝ * ⟪e₁, φ e₀⟫_ℝ := by
      rw [isRotation_iff, ← LinearMap.det_toMatrix b₀.toBasis] at hrot
      have hmat : LinearMap.toMatrix b₀.toBasis b₀.toBasis φ.toLinearMap =
          Matrix.of ![![Real.cos θ, ⟪e₀, φ e₁⟫_ℝ], ![⟪e₁, φ e₀⟫_ℝ, Real.cos θ]] := by
        ext i j
        rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis]
        have hrepr0 : b₀.toBasis.repr e₀ = Finsupp.single 0 1 := by
          simpa [e₀] using b₀.toBasis.repr_self 0
        have hrepr1 : b₀.toBasis.repr e₁ = Finsupp.single 1 1 := by
          simpa [e₁] using b₀.toBasis.repr_self 1
        fin_cases j <;> fin_cases i
        · change (b₀.toBasis.repr (φ e₀)) 0 = Real.cos θ
          rw [hφ0_exp, b₀.toBasis.repr.map_add, b₀.toBasis.repr.map_smul,
            b₀.toBasis.repr.map_smul, hrepr0, hrepr1]
          simp
        · change (b₀.toBasis.repr (φ e₀)) 1 = ⟪e₁, φ e₀⟫_ℝ
          rw [hφ0_exp, b₀.toBasis.repr.map_add, b₀.toBasis.repr.map_smul,
            b₀.toBasis.repr.map_smul, hrepr0, hrepr1]
          simp [inner_add_right, real_inner_smul_right, he₁₀, he₁_norm]
        · change (b₀.toBasis.repr (φ e₁)) 0 = ⟪e₀, φ e₁⟫_ℝ
          rw [hφ1_exp, b₀.toBasis.repr.map_add, b₀.toBasis.repr.map_smul,
            b₀.toBasis.repr.map_smul, hrepr0, hrepr1]
          simp [inner_add_right, real_inner_smul_right, he₀₁, he₀_norm]
        · change (b₀.toBasis.repr (φ e₁)) 1 = Real.cos θ
          rw [hφ1_exp, b₀.toBasis.repr.map_add, b₀.toBasis.repr.map_smul,
            b₀.toBasis.repr.map_smul, hrepr0, hrepr1]
          simp
      rw [hmat, Matrix.det_fin_two] at hrot
      simpa using hrot.symm
    have hsq_sin : ⟪e₁, φ e₀⟫_ℝ ^ 2 = Real.sin θ ^ 2 := by
      have h1 : ⟪e₀, φ e₁⟫_ℝ = -⟪e₁, φ e₀⟫_ℝ := by linarith
      rw [h1] at hdet_eq
      linarith [Real.cos_sq_add_sin_sq θ]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_sin with hs | hs
    · refine ⟨b₀, ?_, ?_⟩
      · simpa [e₀, e₁, hs] using hφ0_exp
      · have h01' : ⟪e₀, φ e₁⟫_ℝ = -Real.sin θ := by linarith
        simpa [e₀, e₁, h01'] using hφ1_exp
    · let v : Fin 2 → P := ![e₀, -e₁]
      have hv_orth : Orthonormal ℝ v := by
        rw [orthonormal_iff_ite]
        intro i j
        fin_cases i <;> fin_cases j <;>
          simp [v, he₀₁, he₁₀, inner_neg_left, inner_neg_right, he₀_norm, he₁_norm]
      have hv_span : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
        intro x _
        have hx : x ∈ Submodule.span ℝ (Set.range b₀) := b₀.toBasis.span_eq ▸ Submodule.mem_top
        refine Submodule.span_le.mpr ?_ hx
        rintro _ ⟨i, rfl⟩
        fin_cases i
        · exact Submodule.subset_span ⟨0, rfl⟩
        · have hmem : -e₁ ∈ Submodule.span ℝ (Set.range v) :=
            Submodule.subset_span ⟨1, rfl⟩
          simpa [e₁] using Submodule.neg_mem _ hmem
      let b' : OrthonormalBasis (Fin 2) ℝ P := OrthonormalBasis.mk hv_orth hv_span
      have hb'0 : b' 0 = e₀ := by simp [b', v]
      have hb'1 : b' 1 = -e₁ := by simp [b', v]
      have h01' : ⟪e₀, φ e₁⟫_ℝ = Real.sin θ := by linarith
      refine ⟨b', ?_, ?_⟩
      · rw [hb'0, hb'1, hφ0_exp, hs]
        module
      · rw [hb'0, hb'1, map_neg, hφ1_exp, h01']
        module

end PlaneRotation

/-! ### Convex-Body Orthogonal Projections and Complete Symmetry -/

section OrthogonalProj

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The orthogonal projection $K \mid P$ of a convex body `K : ConvexBody E` onto a subspace
`P : Submodule ℝ E` admitting an orthogonal projection. -/
noncomputable def orthogonalProj (P : Submodule ℝ E) [P.HasOrthogonalProjection]
    (K : ConvexBody E) : ConvexBody P :=
  K.map P.orthogonalProjectionOnto

/-- Definitional unfolding of `orthogonalProj`. -/
theorem orthogonalProj_def (P : Submodule ℝ E) [P.HasOrthogonalProjection] (K : ConvexBody E) :
    orthogonalProj P K = K.map P.orthogonalProjectionOnto := (rfl)

/-- The underlying set of `orthogonalProj P K` is `P.orthogonalProjectionOnto '' (K : Set E)`. -/
@[simp, norm_cast, grind =]
theorem coe_orthogonalProj (P : Submodule ℝ E) [P.HasOrthogonalProjection] (K : ConvexBody E) :
    (orthogonalProj P K : Set P) = P.orthogonalProjectionOnto '' (K : Set E) := by
  rw [orthogonalProj_def, ConvexBody.coe_map]

/-- Membership in `orthogonalProj P K`. -/
@[simp, grind =]
theorem mem_orthogonalProj_iff {P : Submodule ℝ E} [P.HasOrthogonalProjection]
    {K : ConvexBody E} {y : P} :
    y ∈ orthogonalProj P K ↔ ∃ x ∈ K, P.orthogonalProjectionOnto x = y := by
  rw [orthogonalProj_def, ConvexBody.mem_map]

/-- The inner support function of the orthogonal projection $K \mid P$ evaluated at $u \in P$
agrees with the ambient inner support function of $K$ at $(u : E)$: $h_{K \mid P}(u) = h_K(u)$. -/
theorem innerSupportFun_orthogonalProj (P : Submodule ℝ E) [P.HasOrthogonalProjection]
    (K : ConvexBody E) (u : P) :
    (orthogonalProj P K).innerSupportFun u = K.innerSupportFun (u : E) := by
  rw [ConvexBody.innerSupportFun_def, ConvexBody.innerSupportFun_def, coe_orthogonalProj]
  congr 1
  ext r
  simp only [mem_image]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, hr⟩
    refine ⟨x, hx, ?_⟩
    rwa [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right] at hr
  · rintro ⟨x, hx, hr⟩
    refine ⟨P.orthogonalProjectionOnto x, ⟨x, hx, rfl⟩, ?_⟩
    rwa [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]

/-- A convex body $K$ has complete projection symmetry onto $P$ with respect to a complete
orthogonal subgroup $G \le O(P)$ if every $\varphi \in G$ preserves $K \mid P$ up to a
translation in $P$. -/
def HasCompleteProjectionSymmetry (P : Submodule ℝ E) [P.HasOrthogonalProjection]
    (G : Subgroup (P ≃ₗᵢ[ℝ] P)) (K : ConvexBody E) : Prop :=
  IsCompleteOrthogonalSubgroup G ∧
    ∀ φ ∈ G, ∃ a : P, a +ᵥ (φ '' (orthogonalProj P K : Set P)) = (orthogonalProj P K : Set P)

/-- Definitional unfolding of `HasCompleteProjectionSymmetry`. -/
theorem hasCompleteProjectionSymmetry_def (P : Submodule ℝ E) [P.HasOrthogonalProjection]
    (G : Subgroup (P ≃ₗᵢ[ℝ] P)) (K : ConvexBody E) :
    HasCompleteProjectionSymmetry P G K ↔
      IsCompleteOrthogonalSubgroup G ∧
        ∀ φ ∈ G, ∃ a : P,
          a +ᵥ (φ '' (orthogonalProj P K : Set P)) = (orthogonalProj P K : Set P) :=
  Iff.rfl

/-- Characterization of `HasCompleteProjectionSymmetry`. -/
@[simp, grind =]
theorem hasCompleteProjectionSymmetry_iff {P : Submodule ℝ E} [P.HasOrthogonalProjection]
    {G : Subgroup (P ≃ₗᵢ[ℝ] P)} {K : ConvexBody E} :
    HasCompleteProjectionSymmetry P G K ↔
      IsCompleteOrthogonalSubgroup G ∧
        ∀ φ ∈ G, ∃ a : P,
          a +ᵥ (φ '' (orthogonalProj P K : Set P)) = (orthogonalProj P K : Set P) :=
  Iff.rfl

end OrthogonalProj

/-! ### Benchmark Confirmations for `IsCompleteOrthogonalSubgroup` -/

private lemma eq_closedBall_of_ellipsoid_commute {P : Type*} [NormedAddCommGroup P]
    [InnerProductSpace ℝ P] [FiniteDimensional ℝ P] [Nontrivial P]
    {E_set : Set P} (hE : Convex.IsEllipsoid E_set) (hsymm : ∀ x ∈ E_set, -x ∈ E_set)
    (hcomm_eig : ∀ Q : P →ₗ[ℝ] P, Q.IsSymmetric → (∀ x ≠ 0, 0 < ⟪x, Q x⟫_ℝ) →
      E_set = {x : P | ⟪x, Q x⟫_ℝ ≤ 1} → ∃ lam : ℝ, ∀ x : P, Q x = lam • x) :
    ∃ r > 0, E_set = Metric.closedBall (0 : P) r := by
  obtain ⟨A, c, hAc⟩ := Convex.isEllipsoid_iff_exists_linearEquiv_add.mp hE
  have hc0 : c = 0 := by
    have hneg : (fun x : P ↦ (A.trans (LinearEquiv.neg ℝ)) x + (-c)) ''
        Metric.closedBall (0 : P) 1 = (fun x : P ↦ A x + c) '' Metric.closedBall (0 : P) 1 := by
      have himg : (fun x : P ↦ (A.trans (LinearEquiv.neg ℝ)) x + (-c)) ''
          Metric.closedBall (0 : P) 1 = -E_set := by
        rw [hAc]
        ext y
        simp only [mem_image, mem_closedBall_zero_iff, Set.mem_neg, LinearEquiv.trans_apply,
          LinearEquiv.neg_apply]
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact ⟨x, hx, by module⟩
        · rintro ⟨x, hx, hxy⟩
          refine ⟨x, hx, ?_⟩
          have hneg' : -A x + -c = -(A x + c) := by module
          rw [hneg', hxy, neg_neg]
      have hsymm_eq : -E_set = E_set := by
        ext x
        simp only [Set.mem_neg]
        exact ⟨fun hx ↦ by simpa using hsymm (-x) hx, fun hx ↦ hsymm x hx⟩
      rw [himg, hsymm_eq, hAc]
    have hc_eq := Convex.IsEllipsoid.center_unique hneg
    have h2 : (2 : ℝ) • c = 0 := by rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr hc_eq.symm
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  have hE_lin : E_set = A '' Metric.closedBall (0 : P) 1 := by simpa [hc0] using hAc
  obtain ⟨Q, ⟨hQ_symm, hQ_pos, hQ_eq⟩, -⟩ := Convex.IsEllipsoid.eq_setOf_inner_le_one A hE_lin
  obtain ⟨lam, hQ_scalar⟩ := hcomm_eig Q hQ_symm hQ_pos hQ_eq
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : P)
  have hlam_pos : 0 < lam := by
    have h1 := hQ_pos x₀ hx₀
    rw [hQ_scalar x₀, inner_smul_right, real_inner_self_eq_norm_sq] at h1
    exact (mul_pos_iff.mp h1).elim And.left fun h ↦ absurd h.2 (not_lt_of_ge (sq_nonneg _))
  refine ⟨(√lam)⁻¹, inv_pos.mpr (Real.sqrt_pos.mpr hlam_pos), ?_⟩
  rw [hQ_eq]
  ext x
  simp only [Set.mem_ofPred_eq, hQ_scalar, inner_smul_right, real_inner_self_eq_norm_sq,
    mem_closedBall_zero_iff]
  have hsq : lam * ‖x‖ ^ 2 ≤ 1 ↔ (√lam * ‖x‖) ^ 2 ≤ 1 ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hlam_pos.le, one_pow]
  rw [hsq, sq_le_sq, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)), abs_one,
    ← le_div_iff₀' (Real.sqrt_pos.mpr hlam_pos), div_eq_inv_mul, mul_one]

/-- Positive benchmark: the full orthogonal group `⊤ ≤ P ≃ₗᵢ[ℝ] P` is complete on any nontrivial
finite-dimensional real inner product space. -/
theorem isCompleteOrthogonalSubgroup_top {P : Type*} [NormedAddCommGroup P]
    [InnerProductSpace ℝ P] [FiniteDimensional ℝ P] [Nontrivial P] :
    IsCompleteOrthogonalSubgroup (⊤ : Subgroup (P ≃ₗᵢ[ℝ] P)) := by
  intro E_set hE hsymm hinv
  refine eq_closedBall_of_ellipsoid_commute hE hsymm fun Q hQ_symm hQ_pos hQ_eq ↦ ?_
  have hn_pos : 0 < Module.finrank ℝ P := Module.finrank_pos
  let i₀ : Fin (Module.finrank ℝ P) := ⟨0, hn_pos⟩
  let lam : ℝ := hQ_symm.eigenvalues rfl i₀
  let v₀ : P := hQ_symm.eigenvectorBasis rfl i₀
  have hv₀_eig : Q v₀ = lam • v₀ :=
    Module.End.mem_eigenspace_iff.mp (hQ_symm.hasEigenvector_eigenvectorBasis rfl i₀).1
  have hv₀_norm : ‖v₀‖ = 1 := (hQ_symm.eigenvectorBasis rfl).orthonormal.norm_eq_one i₀
  refine ⟨lam, fun x ↦ ?_⟩
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  · have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    let u : P := ‖x‖⁻¹ • x
    have hu_norm : ‖u‖ = 1 := by
      simp [u, norm_smul, inv_mul_cancel₀ hnorm_pos.ne']
    obtain ⟨g, hg⟩ := (isPretransitive_unitSphere (𝕜 := ℝ) (E := P)).exists_smul_eq
      ⟨v₀, mem_sphere_zero_iff_norm.mpr hv₀_norm⟩
      ⟨u, mem_sphere_zero_iff_norm.mpr hu_norm⟩
    have hgu : g v₀ = u := by
      have hsub := congrArg Subtype.val hg
      simpa using hsub
    have hcomm := Convex.IsEllipsoid.commute_of_image_linearIsometryEquiv_eq hQ_symm hQ_pos hQ_eq
      (hinv g (Subgroup.mem_top g))
    have hQu : Q u = lam • u := by
      have h1 := LinearMap.congr_fun hcomm v₀
      change Q (g v₀) = g (Q v₀) at h1
      rw [hgu, hv₀_eig, _root_.map_smul g, hgu] at h1
      exact h1
    have hx_eq : x = ‖x‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hnorm_pos.ne']
    conv_lhs => rw [hx_eq]
    rw [Q.map_smul, hQu, smul_comm, ← hx_eq]

/-- Positive benchmark: on `EuclideanSpace ℝ (Fin 2)`, the cyclic subgroup generated by a rotation
of angle `2 * Real.pi / q` with `3 ≤ q` is complete. -/
theorem isCompleteOrthogonalSubgroup_zpowers_finTwo {q : ℕ} (hq : 3 ≤ q)
    {φ : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hφ : IsPlaneRotationByAngle φ (2 * Real.pi / q)) :
    IsCompleteOrthogonalSubgroup (Subgroup.zpowers φ) := by
  intro E_set hE hsymm hinv
  refine eq_closedBall_of_ellipsoid_commute hE hsymm fun Q hQ_symm hQ_pos hQ_eq ↦ ?_
  have hcomm := Convex.IsEllipsoid.commute_of_image_linearIsometryEquiv_eq hQ_symm hQ_pos hQ_eq
    (hinv φ (Subgroup.mem_zpowers φ))
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  let i₀ : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) := ⟨0, by omega⟩
  let lam : ℝ := hQ_symm.eigenvalues rfl i₀
  let v₀ : EuclideanSpace ℝ (Fin 2) := hQ_symm.eigenvectorBasis rfl i₀
  have hv₀_eig : Q v₀ = lam • v₀ :=
    Module.End.mem_eigenspace_iff.mp (hQ_symm.hasEigenvector_eigenvectorBasis rfl i₀).1
  have hv₀_norm : ‖v₀‖ = 1 := (hQ_symm.eigenvectorBasis rfl).orthonormal.norm_eq_one i₀
  have hQ_φv₀ : Q (φ v₀) = lam • φ v₀ := by
    have h1 := LinearMap.congr_fun hcomm v₀
    change Q (φ v₀) = φ (Q v₀) at h1
    rw [h1, hv₀_eig, _root_.map_smul]
  have hangle := (isPlaneRotationByAngle_iff_isRotation_and_inner hdim).mp hφ
  have hinner_val : ⟪φ v₀, v₀⟫_ℝ = Real.cos (2 * Real.pi / q) := by
    simpa [hv₀_norm] using hangle.2 v₀
  have hq_pos : (0 : ℝ) < q := by positivity
  have hlo : 0 < 2 * Real.pi / q := by positivity
  have hhi : 2 * Real.pi / q < Real.pi := by
    rw [div_lt_iff₀ hq_pos]
    have : (2 : ℝ) < q := by exact_mod_cast (by omega : 2 < q)
    nlinarith [Real.pi_pos]
  have hcos_lt_one : Real.cos (2 * Real.pi / q) < 1 := by
    simpa using Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hlo.le, hhi.le⟩ hlo
  have hcos_gt_neg_one : -1 < Real.cos (2 * Real.pi / q) := by
    have hcos_pi : Real.cos Real.pi = -1 := Real.cos_pi
    rw [← hcos_pi]
    exact Real.strictAntiOn_cos ⟨hlo.le, hhi.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hhi
  have hli : LinearIndependent ℝ ![v₀, φ v₀] := by
    refine Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_
    rw [Fin.sum_univ_two] at hc
    have hc' : c 0 • v₀ + c 1 • φ v₀ = 0 := hc
    have h0 : ⟪c 0 • v₀ + c 1 • φ v₀, v₀⟫_ℝ = 0 := by rw [hc', inner_zero_left]
    have h1 : ⟪c 0 • v₀ + c 1 • φ v₀, φ v₀⟫_ℝ = 0 := by rw [hc', inner_zero_left]
    simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hv₀_norm,
      φ.norm_map, one_pow, mul_one, hinner_val] at h0 h1
    rw [real_inner_comm (φ v₀) v₀, hinner_val] at h1
    have hmul : (1 - Real.cos (2 * Real.pi / q) ^ 2) * c 0 = 0 := by
      linear_combination h0 - Real.cos (2 * Real.pi / q) * h1
    have hpos_det : 1 - Real.cos (2 * Real.pi / q) ^ 2 ≠ 0 := by
      nlinarith [hcos_lt_one, hcos_gt_neg_one]
    have hc0 : c 0 = 0 := (mul_eq_zero.mp hmul).resolve_left hpos_det
    have hc1 : c 1 = 0 := by rw [hc0, zero_mul, zero_add] at h1; exact h1
    fin_cases i <;> assumption
  have hcard : Fintype.card (Fin 2) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by simp
  let basis2 : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    basisOfLinearIndependentOfCardEqFinrank hli hcard
  refine ⟨lam, fun x ↦ ?_⟩
  rw [← basis2.sum_repr x]
  simp only [Fin.sum_univ_two, smul_add, smul_smul]
  have hb0 : basis2 0 = v₀ := by simp [basis2]
  have hb1 : basis2 1 = φ v₀ := by simp [basis2]
  rw [hb0, hb1, Q.map_add, Q.map_smul, Q.map_smul, hv₀_eig, hQ_φv₀]
  module

end Papers.arxiv_2609_27192

end
