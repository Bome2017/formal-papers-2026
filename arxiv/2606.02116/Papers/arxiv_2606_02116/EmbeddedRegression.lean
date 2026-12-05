/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Estefanía Loayza-Romero, Benedikt Sibum, and Kathrin Welker, "Retraction based regression methods
on Riemannian manifolds", arXiv:2606.02116 (v1), https://arxiv.org/abs/2606.02116. Original paper
copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2606_02116/README.md. -/

public import PaperLib.Geometry.Riemannian.LpSphereRetraction
public import Papers.arxiv_2606_02116.RegressionFramework
public import TauCeti.Geometry.Manifold.RegularValue.Level
public import TauCeti.Geometry.Manifold.Riemannian.Induced
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic

public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Immersion
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Embedded Submanifold Gradients and $\ell_p$-Sphere Retraction Regression

This module formalizes Section 2 (`Chapters/preliminaries.tex`, lines 42–61), Section 3
(`Chapters/retraction_regression.tex`, lines 68–96), and Section 4 (`Chapters/application.tex` and
`Chapters/experimental_results.tex`) of Loayza-Romero, Sibum, and Welker (`arXiv:2606.02116`):

* `Papers.arxiv_2606_02116.embedded_covariantDerivative_inner_eq` and
  `Papers.arxiv_2606_02116.embedded_gradient_eq_starProjection`: Gauss formula for the induced
  Levi-Civita covariant derivative (`\eqref{eq: embedded covariant derivative}`) and orthogonal
  projection formula `dι_x(grad(f̃ ∘ ι)(x)) = P_x(grad^{eucl} f̃(ι(x)))`
  (`\eqref{eq: general embedded gradient}`).
* `Papers.arxiv_2606_02116.orthProjMatrix`,
  `Papers.arxiv_2606_02116.orthProjMatrix_mulVec_eq_starProjection_ker`, and
  `Papers.arxiv_2606_02116.isUnit_det_mul_transpose_of_surjective`: coordinate orthogonal
  projection matrix `P_x = E_n - J_φ(x)^T (J_φ(x) J_φ(x)^T)^{-1} J_φ(x)` onto `T_x M = ker dφ_x`
  (Eq. `(4)` / `\label{map: coordinate projection}`), its equivalence with
  `Submodule.starProjection`,
  and invertibility of `J_φ(x) J_φ(x)^T` at regular points.
* `Papers.arxiv_2606_02116.hasFDerivAt_tangentBundleDefiningMap_general`,
  `Papers.arxiv_2606_02116.tangentBundleJacobianMatrix`, and
  `Papers.arxiv_2606_02116.tangentBundleJacobianMatrix_mulVec`: Fréchet derivative and block
  Jacobian matrix `J_ψ(x, v)` of the induced tangent-bundle defining map
  `ψ(x, v) = (φ(x), dφ_x(v))`.
* `Papers.arxiv_2606_02116.embeddedGradientFormula`,
  `Papers.arxiv_2606_02116.embedded_gradient_objective`, and
  `Papers.arxiv_2606_02116.embedded_gradient_objective_from_sasaki`: embedded coordinate gradient
  formula (Eq. `(11)` / `\label{eq: embedded gradient objective fct}`) and its derivation from the
  Sasaki-metric gradient formula (Eq. `(10)`).
* `Papers.arxiv_2606_02116.isRegularValue_lpPotential_one`,
  `Papers.arxiv_2606_02116.lpUnitSphere_eq_potentialLevel`,
  `Papers.arxiv_2606_02116.lpUnitSphereChartedSpace`,
  `Papers.arxiv_2606_02116.isManifold_lpUnitSphere`,
  `Papers.arxiv_2606_02116.isSmoothEmbedding_coe_lpUnitSphere`, and
  `Papers.arxiv_2606_02116.lpUnitSphere_two_eq_sphere`: regular level-set smooth submanifold
  structure on `S_p^{n-1} ⊂ ℝ^n` (`1 < p`) and identification of `S_2^{n-1}` with `Metric.sphere`.
* `Papers.arxiv_2606_02116.lpSphereDefiningFunc`,
  `Papers.arxiv_2606_02116.lpSphereTangentBundleDefiningFunc`,
  `Papers.arxiv_2606_02116.lpSphereNormalizationRetraction`,
  `Papers.arxiv_2606_02116.lpSphereNormalizationInv`,
  `Papers.arxiv_2606_02116.lpSphereFeasibleComponent`,
  `Papers.arxiv_2606_02116.lpSphereFeasibleDomain`,
  `Papers.arxiv_2606_02116.lpSphereResidualMap`, and
  `Papers.arxiv_2606_02116.lpSphereObjective`: specialization to `S_p^{n-1}` (`1 < p`) and
  partial Fréchet derivatives `hasFDerivAt_lpSphereResidualMap_fst` and
  `fderiv_lpSphereResidualMap_snd_eq_smul_fst`.
* `Papers.arxiv_2606_02116.lpSphereDiffNormalizationTransport`,
  `Papers.arxiv_2606_02116.hasFDerivAt_lpSphereNormalizationRetraction`,
  `Papers.arxiv_2606_02116.lpSphereDiffNormalizationTransport_mem_lpTangentSubspace`,
  `Papers.arxiv_2606_02116.lpSphereDiffNormalizationTransport_zero`, and
  `Papers.arxiv_2606_02116.lpSphereDiffNormalizationTransport_two`: differentiated normalization
  vector transport and its `p = 2` reduction.
* `Papers.arxiv_2606_02116.sphereTwoRegressionWitness` and
  `Papers.arxiv_2606_02116.sphereTwo_mgradient_zero_witness`: non-vacuity witness on `S^2 = S_2^2`
  confirming non-emptiness of `V`, zero objective value, and vanishing Riemannian gradient at a
  ground-truth trajectory.
-/

public section

open Bundle CovariantDerivative Filter Function Manifold Matrix Set VectorField
open scoped Bundle ContDiff InnerProductSpace Manifold Matrix RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2606_02116

/-! ### 1. Embedded submanifold covariant derivative, gradient, and tangent-bundle Jacobian -/

section EmbeddedSubmanifold

/-- **Equation (`\eqref{eq: embedded covariant derivative}`, Section 2, p. 3)**:
for an isometric immersion `ι : M → F` into a real inner product space, the induced Levi-Civita
covariant derivative `∇_u V` satisfies `⟪dι_x(∇_u V), dι_x(w)⟫ = ⟪D_u (dι(V)), dι_x(w)⟫` for all
`w ∈ T_x M`, characterizing `dι_x(∇_u V)` as the orthogonal projection of `D_u(dι(V))` onto
`dι_x(T_x M)`. -/
theorem embedded_covariantDerivative_inner_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 3 M]
    [RiemannianBundle (TangentSpace I : M → Type _)]
    [IsContMDiffRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {ι : M → F} (hι : ContMDiff I 𝓘(ℝ, F) 3 ι)
    (hiso : ∀ (y : M) (u w : TangentSpace I y),
      inner ℝ u w = inner ℝ (mvfderiv I ι y u) (mvfderiv I ι y w))
    {V : Π y : M, TangentSpace I y}
    (hV : MDifferentiable I (I.prod 𝓘(ℝ, E)) (fun y ↦ TotalSpace.mk' E y (V y)))
    (x : M) (u w : TangentSpace I x) :
    inner ℝ (mvfderiv I ι x (leviCivitaConnection I M V x u)) (mvfderiv I ι x w) =
      inner ℝ (mvfderiv I (fun y ↦ mvfderiv I ι y (V y)) x u) (mvfderiv I ι x w) := by
  have _ : IsManifold I (minSmoothness ℝ 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField]
    infer_instance
  have _ : IsManifold I 1 M := IsManifold.of_le (n := 3) (by norm_num)
  have _ : IsManifold I (1 + 1) M := IsManifold.of_le (n := 3) (by norm_num)
  have _ : IsManifold I 2 M := IsManifold.of_le (n := 3) (by norm_num)
  have _ : IsContMDiffRiemannianBundle I 1 E (TangentSpace I : M → Type _) :=
    IsContMDiffRiemannianBundle.of_le (IB := I) (B := M) (E := (TangentSpace I : M → Type _))
      (by norm_num : (1 : ℕ∞ω) ≤ 2)
  let X : Π y : M, TangentSpace I y := FiberBundle.extend E u
  have hX : MDiffAt (T% X) x := FiberBundle.mdifferentiableAt_extend (I := I) E u
  have hX_at : X x = u := by simp [X]
  rw [← hiso x (leviCivitaConnection I M V x u) w, ← hX_at]
  exact (isLeviCivitaConnection_leviCivitaConnection (I := I)
    (M := M)).inner_apply_eq_inner_mvfderiv
    (hι.contMDiffAt.of_le (by norm_num)) hiso hX (hV x) w

/-- **Equation (`\eqref{eq: general embedded gradient}`, Section 2, p. 3)**:
for an isometric immersion `ι : M → F` into a real inner product space and a smooth extension
`f_ext : F → ℝ`, the pushforward of the Riemannian gradient of `f = f_ext ∘ ι` equals the orthogonal
projection of the Euclidean gradient `∇^{eucl} f_ext(ι(x))` onto `range(dι_x) = T_x M`. -/
theorem embedded_gradient_eq_starProjection
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (TangentSpace I : M → Type _)]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {ι : M → F} (hι : MDifferentiable I 𝓘(ℝ, F) ι)
    (hiso : ∀ (y : M) (u w : TangentSpace I y),
      inner ℝ u w = inner ℝ (mvfderiv I ι y u) (mvfderiv I ι y w))
    {f_ext : F → ℝ} (x : M) (hf_ext : DifferentiableAt ℝ f_ext (ι x)) :
    mvfderiv I ι x (TauCeti.Manifold.mgradient I (f_ext ∘ ι) x) =
      Submodule.starProjection (LinearMap.range (mvfderiv I ι x).toLinearMap)
        (gradient f_ext (ι x)) := by
  refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (K := LinearMap.range (mvfderiv I ι x).toLinearMap) ⟨_, rfl⟩ ?_).symm
  rintro _ ⟨w, rfl⟩
  have h1 := hiso x (TauCeti.Manifold.mgradient I (f_ext ∘ ι) x) w
  rw [inner_sub_left, sub_eq_zero, gradient, InnerProductSpace.toDual_symm_apply]
  change (fderiv ℝ f_ext (ι x)) (mvfderiv I ι x w) =
    inner ℝ (mvfderiv I ι x (TauCeti.Manifold.mgradient I (f_ext ∘ ι) x)) (mvfderiv I ι x w)
  rw [← h1, TauCeti.Manifold.inner_mgradient w,
    mvfderiv_comp x hf_ext.mdifferentiableAt (hι x),
    ContinuousLinearMap.comp_apply, mvfderiv_eq_fderiv]
  rfl

variable {k n : ℕ}

/-- Coordinate orthogonal projection matrix onto `ker J = T_x M` (Eq. `(4)` /
`\label{map: coordinate projection}`):
`P_x = E_n - J_φ(x)^T (J_φ(x) J_φ(x)^T)^{-1} J_φ(x)`. -/
def orthProjMatrix (J : Matrix (Fin k) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  1 - Jᵀ * (J * Jᵀ)⁻¹ * J

/-- Symmetry of the coordinate orthogonal projection matrix: `P_x^T = P_x`. -/
theorem orthProjMatrix_transpose (J : Matrix (Fin k) (Fin n) ℝ) :
    (orthProjMatrix J)ᵀ = orthProjMatrix J := by
  unfold orthProjMatrix
  rw [transpose_sub, transpose_one, transpose_mul, transpose_mul, transpose_transpose,
    transpose_nonsing_inv, transpose_mul, transpose_transpose, Matrix.mul_assoc]

/-- Left annihilation by `J`: `J * P_x = 0` whenever `J * J^T` is invertible. -/
theorem mul_orthProjMatrix (J : Matrix (Fin k) (Fin n) ℝ) (hJ : IsUnit (J * Jᵀ).det) :
    J * orthProjMatrix J = 0 := by
  unfold orthProjMatrix
  rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc J (Jᵀ * (J * Jᵀ)⁻¹) J,
    ← Matrix.mul_assoc J Jᵀ (J * Jᵀ)⁻¹, Matrix.mul_nonsing_inv _ hJ,
    Matrix.one_mul, sub_self]

/-- Idempotence of the coordinate orthogonal projection matrix: `P_x * P_x = P_x`. -/
theorem orthProjMatrix_mul_self (J : Matrix (Fin k) (Fin n) ℝ) (hJ : IsUnit (J * Jᵀ).det) :
    orthProjMatrix J * orthProjMatrix J = orthProjMatrix J := by
  calc
    orthProjMatrix J * orthProjMatrix J
        = (1 - Jᵀ * (J * Jᵀ)⁻¹ * J) * orthProjMatrix J := rfl
    _ = 1 * orthProjMatrix J - Jᵀ * (J * Jᵀ)⁻¹ * J * orthProjMatrix J :=
          Matrix.sub_mul _ _ _
    _ = orthProjMatrix J - Jᵀ * (J * Jᵀ)⁻¹ * (J * orthProjMatrix J) := by
          rw [Matrix.one_mul, Matrix.mul_assoc (Jᵀ * (J * Jᵀ)⁻¹) J]
    _ = orthProjMatrix J := by
          rw [mul_orthProjMatrix J hJ, Matrix.mul_zero, sub_zero]

/-- `P_x` maps every vector `v ∈ ℝ^n` into `ker J = T_x M`. -/
theorem mulVec_orthProjMatrix_ker (J : Matrix (Fin k) (Fin n) ℝ) (hJ : IsUnit (J * Jᵀ).det)
    (v : Fin n → ℝ) :
    J.mulVec ((orthProjMatrix J).mulVec v) = 0 := by
  rw [Matrix.mulVec_mulVec, mul_orthProjMatrix J hJ, Matrix.zero_mulVec]

/-- `P_x` fixes every tangent vector `v ∈ ker J = T_x M`. -/
theorem mulVec_orthProjMatrix_of_ker (J : Matrix (Fin k) (Fin n) ℝ) (v : Fin n → ℝ)
    (hv : J.mulVec v = 0) :
    (orthProjMatrix J).mulVec v = v := by
  unfold orthProjMatrix
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hv,
    Matrix.mulVec_zero, sub_zero]

/-- **Submersion full-rank invertibility**: at any regular point where the Jacobian matrix
`J : Matrix (Fin k) (Fin n) ℝ` has surjective action `J.mulVec`, the Gram matrix `J * J^T` is
invertible (`IsUnit (J * J^T).det`). -/
theorem isUnit_det_mul_transpose_of_surjective (J : Matrix (Fin k) (Fin n) ℝ)
    (hsurj : Function.Surjective J.mulVec) :
    IsUnit (J * Jᵀ).det := by
  have hdet : (J * Jᵀ).det ≠ 0 := by
    intro h0
    obtain ⟨y, hy0, hy⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have hdot : dotProduct (Jᵀ.mulVec y) (Jᵀ.mulVec y) = 0 := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
        Matrix.mulVec_mulVec, hy, zero_dotProduct]
    have hJTy : Jᵀ.mulVec y = 0 := by
      ext i
      have hsq : (Jᵀ.mulVec y i) ^ 2 = 0 := by
        have hsum : ∑ j : Fin n, (Jᵀ.mulVec y j) ^ 2 = 0 := by
          simpa only [dotProduct, sq] using hdot
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg _)).mp hsum i
          (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp hsq
    apply hy0
    ext j
    obtain ⟨w, hw⟩ := hsurj (Pi.single j 1)
    have h1 : dotProduct y (J.mulVec w) = 0 := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hJTy, zero_dotProduct]
    rw [hw] at h1
    simpa using h1
  exact IsUnit.mk0 _ hdet

/-- **Equivalence of `orthProjMatrix` with `Submodule.starProjection` onto `ker dφ_x`**:
when `L : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin k → ℝ)` has coordinate matrix `J` with `J * J^T`
invertible, applying `orthProjMatrix J` in standard coordinates coincides with orthogonal
projection onto `ker L = T_x M`. -/
theorem orthProjMatrix_mulVec_eq_starProjection_ker
    (J : Matrix (Fin k) (Fin n) ℝ) (hJ : IsUnit (J * Jᵀ).det)
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin k → ℝ))
    (hL : ∀ (v : EuclideanSpace ℝ (Fin n)) (i : Fin k),
      L v i = J.mulVec (WithLp.ofLp v) i)
    (v : EuclideanSpace ℝ (Fin n)) :
    WithLp.toLp 2 ((orthProjMatrix J).mulVec (WithLp.ofLp v)) =
      Submodule.starProjection (LinearMap.ker L.toLinearMap) v := by
  refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (K := LinearMap.ker L.toLinearMap) ?_ ?_).symm
  · rw [LinearMap.mem_ker]
    ext i
    rw [ContinuousLinearMap.coe_coe, hL]
    exact congrFun (mulVec_orthProjMatrix_ker J hJ (WithLp.ofLp v)) i
  · intro u hu
    have hu0 : J.mulVec (WithLp.ofLp u) = 0 := by
      ext i
      have hLu : L u i = 0 := congrFun (LinearMap.mem_ker.mp hu) i
      rwa [hL] at hLu
    have hdiff :
        WithLp.ofLp (v - WithLp.toLp 2 ((orthProjMatrix J).mulVec (WithLp.ofLp v))) =
          Jᵀ.mulVec ((J * Jᵀ)⁻¹.mulVec (J.mulVec (WithLp.ofLp v))) := by
      ext i
      simp [orthProjMatrix, Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    have hdot_eq :
        (∑ i : Fin n,
          WithLp.ofLp u i *
            WithLp.ofLp (v - WithLp.toLp 2 ((orthProjMatrix J).mulVec (WithLp.ofLp v))) i) =
        dotProduct
          (WithLp.ofLp (v - WithLp.toLp 2 ((orthProjMatrix J).mulVec (WithLp.ofLp v))))
          (WithLp.ofLp u) := by
      rw [dotProduct_comm]
      rfl
    rw [hdot_eq, hdiff, dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hu0]
    exact zero_dotProduct _

/-- **Fréchet derivative of the tangent-bundle defining map `ψ(x, v) = (φ(x), dφ_x(v))`**
(Section 3, p. 6):
`dψ_{(x, v)}(δx, δv) = (dφ_x(δx), (D_{δx} dφ)_x(v) + dφ_x(δv))`. -/
theorem hasFDerivAt_tangentBundleDefiningMap_general
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : E → F} {Dφ : E →L[ℝ] F} {Aφ : E →L[ℝ] E →L[ℝ] F} {x : E}
    (hφ : HasFDerivAt φ Dφ x) (hDφ : HasFDerivAt (fderiv ℝ φ) Aφ x)
    (v : E) :
    HasFDerivAt (fun z : E × E ↦ (φ z.1, fderiv ℝ φ z.1 z.2))
      ((Dφ.comp (ContinuousLinearMap.fst ℝ E E)).prod
        ((Aφ.flip v).comp (ContinuousLinearMap.fst ℝ E E) +
          Dφ.comp (ContinuousLinearMap.snd ℝ E E)))
      (x, v) := by
  have h1 : HasFDerivAt (fun z : E × E ↦ φ z.1)
      (Dφ.comp (ContinuousLinearMap.fst ℝ E E)) (x, v) :=
    hφ.comp (x, v) hasFDerivAt_fst
  have h2 : HasFDerivAt (fun z : E × E ↦ fderiv ℝ φ z.1 z.2)
      ((Aφ.flip v).comp (ContinuousLinearMap.fst ℝ E E) +
        Dφ.comp (ContinuousLinearMap.snd ℝ E E)) (x, v) := by
    have hD1 : HasFDerivAt (fun z : E × E ↦ fderiv ℝ φ z.1)
        (Aφ.comp (ContinuousLinearMap.fst ℝ E E)) (x, v) :=
      hDφ.comp (x, v) hasFDerivAt_fst
    have hclm := hD1.clm_apply hasFDerivAt_snd
    rw [hφ.fderiv] at hclm
    refine hclm.congr_fderiv ?_
    ext p <;> simp [add_comm]
  exact h1.prodMk h2

/-- Block Jacobian matrix `J_ψ(x, v)` of the tangent-bundle defining map
`ψ(x, v) = (φ(x), dφ_x(v))` in standard coordinates (Section 3, p. 6):
`J_ψ(x, v) = [[J_φ(x), 0], [v · A_φ(x), J_φ(x)]]`. -/
def tangentBundleJacobianMatrix (J_φ B : Matrix (Fin k) (Fin n) ℝ) :
    Matrix (Fin k ⊕ Fin k) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks J_φ 0 B J_φ

/-- Action of `J_ψ(x, v)` on decomposed tangent-bundle coordinates `(ξ^hor, ξ^ver)`
(Section 3, p. 6). -/
theorem tangentBundleJacobianMatrix_mulVec (J_φ B : Matrix (Fin k) (Fin n) ℝ)
    (ξ_hor ξ_ver : Fin n → ℝ) :
    (tangentBundleJacobianMatrix J_φ B).mulVec (Sum.elim ξ_hor ξ_ver) =
      Sum.elim (J_φ.mulVec ξ_hor) (B.mulVec ξ_hor + J_φ.mulVec ξ_ver) := by
  unfold tangentBundleJacobianMatrix
  rw [Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
    Matrix.zero_mulVec, add_zero]

/-- Coordinate representation of the embedded Riemannian gradient of `ℱ_R`
(Eq. `(11)` / `\label{eq: embedded gradient objective fct}`):
`grad ℱ_R(x, v) = ∑_{i=1}^m P_{(x, v)} (J_{h_i}(x, v)^T h_i(x, v))`. -/
def embeddedGradientFormula {N K m : ℕ} (J_ψ : Matrix (Fin K) (Fin N) ℝ)
    (J_h : Fin m → Matrix (Fin n) (Fin N) ℝ) (h : Fin m → (Fin n → ℝ)) : Fin N → ℝ :=
  ∑ i : Fin m, (orthProjMatrix J_ψ).mulVec ((J_h i)ᵀ.mulVec (h i))

/-- **Equation `(11)`**:
the sum of projected summand gradients equals the orthogonal projection `P_{(x, v)}` applied to
the Euclidean gradient `grad^{eucl} ℱ_R(x, v) = ∑_{i=1}^m J_{h_i}(x, v)^T h_i(x, v)`. -/
theorem embedded_gradient_objective {N K m : ℕ} (J_ψ : Matrix (Fin K) (Fin N) ℝ)
    (J_h : Fin m → Matrix (Fin n) (Fin N) ℝ) (h : Fin m → (Fin n → ℝ)) :
    embeddedGradientFormula J_ψ J_h h =
      (orthProjMatrix J_ψ).mulVec (∑ i : Fin m, (J_h i)ᵀ.mulVec (h i)) := by
  unfold embeddedGradientFormula
  rw [Matrix.mulVec_sum]

/-- **Derivation of Equation `(11)` from Equation `(10)` (`sasakiGradient_retractionObjective`)**:
when `TM` is an embedded submanifold of `ℝ^N` with regular defining map `ψ`
(`ker dψ_z = range dι_z`), the embedded Riemannian gradient `dι_z(grad ℱ_R(z))` computed via
`embedded_gradient_eq_starProjection` and `orthProjMatrix_mulVec_eq_starProjection_ker` agrees
with `embeddedGradientFormula`. -/
theorem embedded_gradient_objective_from_sasaki
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (TangentSpace I : M → Type _)]
    {N K m : ℕ}
    {ι : M → EuclideanSpace ℝ (Fin N)} (hι : MDifferentiable I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ι)
    (hiso : ∀ (y : M) (u w : TangentSpace I y),
      inner ℝ u w = inner ℝ (mvfderiv I ι y u) (mvfderiv I ι y w))
    {f_ext : EuclideanSpace ℝ (Fin N) → ℝ} (z : M)
    (hf_ext : DifferentiableAt ℝ f_ext (ι z))
    (J_ψ : Matrix (Fin K) (Fin N) ℝ) (hJ_ψ : IsUnit (J_ψ * J_ψᵀ).det)
    (L_ψ : EuclideanSpace ℝ (Fin N) →L[ℝ] (Fin K → ℝ))
    (hL_ψ : ∀ (v : EuclideanSpace ℝ (Fin N)) (i : Fin K),
      L_ψ v i = J_ψ.mulVec (WithLp.ofLp v) i)
    (hker_eq : LinearMap.ker L_ψ.toLinearMap = LinearMap.range (mvfderiv I ι z).toLinearMap)
    (J_h : Fin m → Matrix (Fin n) (Fin N) ℝ) (h : Fin m → (Fin n → ℝ))
    (hgrad_eucl : WithLp.ofLp (gradient f_ext (ι z)) =
      ∑ i : Fin m, (J_h i)ᵀ.mulVec (h i)) :
    WithLp.ofLp (mvfderiv I ι z (TauCeti.Manifold.mgradient I (f_ext ∘ ι) z)) =
      embeddedGradientFormula J_ψ J_h h := by
  rw [embedded_gradient_eq_starProjection I hι hiso z hf_ext]
  simp only [← hker_eq]
  rw [← orthProjMatrix_mulVec_eq_starProjection_ker J_ψ hJ_ψ L_ψ hL_ψ,
    WithLp.ofLp_toLp, hgrad_eucl, embedded_gradient_objective]

end EmbeddedSubmanifold

/-! ### 2. `p`-norm unit sphere `S_p^{n-1}` and retraction by normalization (Section 4) -/

section LpSphereRegression

variable {n : ℕ}

/-- The `ℓ_p` potential `φ_p` is `C^1` on `ℝ^{n+1}` for every `1 < p`. -/
theorem contDiff_lpPotential_one {p : ℝ} (hp : 1 < p) :
    ContDiff ℝ 1 (RiemannianGeometry.lpPotential (n := n + 1) p) := by
  have hp1_pos : 0 < p - 1 := by linarith
  have hcoord_cont : ∀ i : Fin (n + 1),
      Continuous (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦
        p * Real.sign (x i) * |x i| ^ (p - 1)) := by
    intro i
    have h1d : Continuous (fun t : ℝ ↦ p * Real.sign t * |t| ^ (p - 1)) := by
      rw [continuous_iff_continuousAt]
      intro t
      rcases lt_trichotomy t 0 with hneg | rfl | hpos
      · have hev : (fun s : ℝ ↦ p * Real.sign s * |s| ^ (p - 1)) =ᶠ[𝓝 t]
            fun s : ℝ ↦ p * (-1) * |s| ^ (p - 1) :=
          Filter.Eventually.mono (Iio_mem_nhds hneg) fun s hs ↦ by
            dsimp only; rw [Real.sign_of_neg hs]
        have hcont_neg : Continuous (fun s : ℝ ↦ p * (-1) * |s| ^ (p - 1)) :=
          continuous_const.mul (continuous_abs.rpow_const (fun _ ↦ Or.inr hp1_pos.le))
        exact hcont_neg.continuousAt.congr hev.symm
      · rw [ContinuousAt, Real.sign_zero, mul_zero, abs_zero, Real.zero_rpow hp1_pos.ne',
          mul_zero, tendsto_zero_iff_norm_tendsto_zero]
        have hlim : Tendsto (fun s : ℝ ↦ |p| * |s| ^ (p - 1)) (𝓝 0) (𝓝 0) := by
          have hc : Continuous (fun s : ℝ ↦ |p| * |s| ^ (p - 1)) :=
            continuous_const.mul (continuous_abs.rpow_const (fun _ ↦ Or.inr hp1_pos.le))
          simpa [abs_zero, Real.zero_rpow hp1_pos.ne'] using hc.tendsto 0
        refine squeeze_zero_norm (fun s ↦ ?_) hlim
        simp only [Real.norm_eq_abs, abs_mul, abs_abs]
        rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg s) _)]
        have hsign_le : |Real.sign s| ≤ 1 := by
          rcases lt_trichotomy s 0 with hneg | rfl | hpos
          · rw [Real.sign_of_neg hneg]; norm_num
          · rw [Real.sign_zero]; norm_num
          · rw [Real.sign_of_pos hpos]; norm_num
        calc |p| * |Real.sign s| * |s| ^ (p - 1)
            ≤ |p| * 1 * |s| ^ (p - 1) := by gcongr
          _ = |p| * |s| ^ (p - 1) := by ring
      · have hev : (fun s : ℝ ↦ p * Real.sign s * |s| ^ (p - 1)) =ᶠ[𝓝 t]
            fun s : ℝ ↦ p * 1 * |s| ^ (p - 1) :=
          Filter.Eventually.mono (Ioi_mem_nhds hpos) fun s hs ↦ by
            dsimp only; rw [Real.sign_of_pos hs]
        have hcont_pos : Continuous (fun s : ℝ ↦ p * 1 * |s| ^ (p - 1)) :=
          continuous_const.mul (continuous_abs.rpow_const (fun _ ↦ Or.inr hp1_pos.le))
        exact hcont_pos.continuousAt.congr hev.symm
    exact h1d.comp ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin (n + 1)) i).continuous)
  have hgrad_cont : Continuous (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦
      innerSL ℝ (RiemannianGeometry.lpPotentialGrad (n := n + 1) p x)) :=
    (innerSL ℝ (E := EuclideanSpace ℝ (Fin (n + 1)))).continuous.comp
      ((PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) ↦ ℝ)).comp
        (continuous_pi fun i ↦
          (hcoord_cont i).congr fun x ↦ (RiemannianGeometry.lpPotentialGrad_apply p x i).symm))
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun x ↦
    HasFDerivAt.differentiableAt (RiemannianGeometry.hasFDerivAt_lpPotential (n := n + 1) hp x), ?_⟩
  have hfderiv_eq : fderiv ℝ (RiemannianGeometry.lpPotential (n := n + 1) p) =
      fun x ↦ innerSL ℝ (RiemannianGeometry.lpPotentialGrad (n := n + 1) p x) :=
    funext fun x ↦ HasFDerivAt.fderiv (RiemannianGeometry.hasFDerivAt_lpPotential (n := n + 1) hp x)
  rw [hfderiv_eq]
  exact hgrad_cont

/-- **Regular value of the `ℓ_p` potential** (`1 < p`): `1` is a regular value of
`φ(x) = ∑_{i=1}^{n+1} |x_i|^p` on `ℝ^{n+1}`, since `dφ_x((r / p) • x) = r` at every point of
`S_p^n = φ⁻¹({1})`. -/
theorem isRegularValue_lpPotential_one {p : ℝ} (hp : 1 < p) :
    TauCeti.IsRegularValue 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) 𝓘(ℝ, ℝ)
      (RiemannianGeometry.lpPotential (n := n + 1) p) 1 := by
  have hp_pos : 0 < p := by linarith
  rw [TauCeti.isRegularValue_iff]
  intro x hx
  rw [TauCeti.isRegularPoint_iff]
  intro r
  let r' : ℝ := r
  let v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) x := (r' / p) • x
  refine ⟨v, ?_⟩
  have hmf : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) 𝓘(ℝ, ℝ)
      (RiemannianGeometry.lpPotential (n := n + 1) p) x =
      innerSL ℝ (RiemannianGeometry.lpPotentialGrad (n := n + 1) p x) :=
    (HasFDerivAt.hasMFDerivAt
      (RiemannianGeometry.hasFDerivAt_lpPotential (n := n + 1) hp x)).mfderiv
  rw [hmf]
  change inner ℝ (RiemannianGeometry.lpPotentialGrad (n := n + 1) p x) ((r' / p) • x) = r'
  rw [inner_smul_right,
    RiemannianGeometry.inner_lpPotentialGrad_self (n := n + 1) p x, hx, mul_one]
  field_simp [hp_pos.ne']

/-- Set-theoretic identification of `S_p^n` with the potential level set
`{x ∈ ℝ^{n+1} | φ_p(x) = 1}` for `0 < p`. -/
theorem lpUnitSphere_eq_potentialLevel {p : ℝ} (hp : 0 < p) :
    RiemannianGeometry.lpUnitSphere (n + 1) p =
      {x : EuclideanSpace ℝ (Fin (n + 1)) | RiemannianGeometry.lpPotential p x = 1} := by
  ext x
  exact RiemannianGeometry.mem_lpUnitSphere_iff_lpPotential hp x

/-- Preferred regular-level charted space atlas on the `ℓ_p` unit sphere
`{x ∈ ℝ^{n+1} | φ_p(x) = 1}` (`1 < p`), modelled on `Fin n → ℝ`. -/
noncomputable abbrev lpUnitSphereChartedSpace {p : ℝ} (hp : 1 < p) :
    ChartedSpace (Fin n → ℝ)
      {x : EuclideanSpace ℝ (Fin (n + 1)) // RiemannianGeometry.lpPotential p x = 1} :=
  TauCeti.regularLevelChartedSpace
    (fun x _ ↦ (contDiff_lpPotential_one (n := n) hp).contMDiff.contMDiffAt)
    (isRegularValue_lpPotential_one (n := n) hp) (by simp)

/-- For `1 < p`, the `ℓ_p` unit sphere `{x ∈ ℝ^{n+1} | φ_p(x) = 1}` is a `C^1` manifold of
dimension `n`. -/
theorem isManifold_lpUnitSphere {p : ℝ} (hp : 1 < p) :
    have : ChartedSpace (Fin n → ℝ)
        {x : EuclideanSpace ℝ (Fin (n + 1)) // RiemannianGeometry.lpPotential p x = 1} :=
      lpUnitSphereChartedSpace (n := n) hp
    IsManifold 𝓘(ℝ, Fin n → ℝ) 1
      {x : EuclideanSpace ℝ (Fin (n + 1)) // RiemannianGeometry.lpPotential p x = 1} :=
  TauCeti.isManifold_regularLevel le_rfl
    (fun x _ ↦ (contDiff_lpPotential_one (n := n) hp).contMDiff.contMDiffAt)
    (isRegularValue_lpPotential_one (n := n) hp) (by simp)

/-- For `1 < p`, the ambient inclusion `{x ∈ ℝ^{n+1} | φ_p(x) = 1} ↪ ℝ^{n+1}` is a `C^1`
smooth embedding. -/
theorem isSmoothEmbedding_coe_lpUnitSphere {p : ℝ} (hp : 1 < p) :
    have : ChartedSpace (Fin n → ℝ)
        {x : EuclideanSpace ℝ (Fin (n + 1)) // RiemannianGeometry.lpPotential p x = 1} :=
      lpUnitSphereChartedSpace (n := n) hp
    Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) 1
      (Subtype.val :
        {x : EuclideanSpace ℝ (Fin (n + 1)) // RiemannianGeometry.lpPotential p x = 1} →
        EuclideanSpace ℝ (Fin (n + 1))) :=
  TauCeti.isSmoothEmbedding_coe_regularLevel le_rfl
    (fun x _ ↦ (contDiff_lpPotential_one (n := n) hp).contMDiff.contMDiffAt)
    (isRegularValue_lpPotential_one (n := n) hp) (by simp)

/-- Set-theoretic identification of `S_2^{n-1}` with the Euclidean unit sphere
`Metric.sphere 0 1`. -/
theorem lpUnitSphere_two_eq_sphere (n : ℕ) :
    RiemannianGeometry.lpUnitSphere n 2 = Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
  ext x
  rw [RiemannianGeometry.mem_lpUnitSphere_iff 2 x,
    RiemannianGeometry.lpNorm_two_eq_norm, mem_sphere_zero_iff_norm]

/-- Defining function `φ(x) = ‖x‖_p^p = ∑_{i=1}^n |x_i|^p` of the `p`-norm unit sphere
`S_p^{n-1} = φ⁻¹({1})` (Section 4, p. 8). -/
def lpSphereDefiningFunc (p : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  RiemannianGeometry.lpPotential p x

/-- Tangent-bundle defining function `ψ(x, v) = (φ(x), dφ_x(v))` for `TS_p^{n-1} = ψ⁻¹({(1, 0)})`
(Section 4, p. 8). -/
def lpSphereTangentBundleDefiningFunc (p : ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) : ℝ × ℝ :=
  RiemannianGeometry.lpTangentBundleDefiningMap p z

/-- Retraction by normalization on `S_p^{n-1}`:
`R(x, v) = (x + v) / ‖x + v‖_p`. -/
def lpSphereNormalizationRetraction (p : ℝ) (x v : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  RiemannianGeometry.lpNormalizationRetraction p x v

/-- Pointwise inverse retraction on the open hemisphere `D_x = {y ∈ S_p^{n-1} | ⟨∇φ(x), y⟩ > 0}`
(Section 4, p. 8):
`R_x^{-1}(y) = p y / ⟨∇φ(x), y⟩ - x`. -/
def lpSphereNormalizationInv (p : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  RiemannianGeometry.lpNormalizationRetractionInv p x y

/-- Feasible component `V_{y_i} = {(x, v) | ⟨∇φ(y_i), x + t_i v⟩ > 0}` on `TS_p^{n-1}`
(Section 4, p. 9). -/
def lpSphereFeasibleComponent (p : ℝ) (D : RegressionDataSet (EuclideanSpace ℝ (Fin n)))
    (i : Fin D.m) : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  {z | 0 < inner ℝ (RiemannianGeometry.lpPotentialGrad p (D.y i)) (z.1 + D.t i • z.2)}

/-- Joint feasible domain `V = ⋂_{i=1}^m V_{y_i}` on `TS_p^{n-1}` (Section 4, p. 9). -/
def lpSphereFeasibleDomain (p : ℝ) (D : RegressionDataSet (EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  ⋂ i : Fin D.m, lpSphereFeasibleComponent p D i

/-- Explicit residual vector map `h_i : V_{y_i} → T_{y_i} S_p^{n-1}` for retraction by
normalization (Section 4, p. 9):
`h_i(x, v) = R_{y_i}^{-1}(R_x(t_i v)) = p (x + t_i v) / ⟨∇φ(y_i), x + t_i v⟩ - y_i`. -/
def lpSphereResidualMap (p : ℝ) (D : RegressionDataSet (EuclideanSpace ℝ (Fin n)))
    (i : Fin D.m) (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  (p / inner ℝ (RiemannianGeometry.lpPotentialGrad p (D.y i)) (z.1 + D.t i • z.2)) •
      (z.1 + D.t i • z.2) - D.y i

/-- Regression objective `ℱ_R(x, v) = (1 / 2) ∑_{i=1}^m ‖h_i(x, v)‖_{y_i}^2` on `S_p^{n-1}`. -/
def lpSphereObjective (p : ℝ) (D : RegressionDataSet (EuclideanSpace ℝ (Fin n)))
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin D.m, ‖lpSphereResidualMap p D i z‖ ^ 2

/-- Openness of each feasible component `V_{y_i}` on `ℝ^n × ℝ^n` (and hence on `TS_p^{n-1}`). -/
theorem isOpen_lpSphereFeasibleComponent (p : ℝ)
    (D : RegressionDataSet (EuclideanSpace ℝ (Fin n))) (i : Fin D.m) :
    IsOpen (lpSphereFeasibleComponent p D i) := by
  unfold lpSphereFeasibleComponent
  refine isOpen_lt continuous_const ?_
  exact continuous_const.inner (continuous_fst.add (continuous_snd.const_smul (D.t i)))

/-- Openness of the joint feasible domain `V = ⋂_{i=1}^m V_{y_i}` on `TS_p^{n-1}`. -/
theorem isOpen_lpSphereFeasibleDomain (p : ℝ)
    (D : RegressionDataSet (EuclideanSpace ℝ (Fin n))) :
    IsOpen (lpSphereFeasibleDomain p D) :=
  isOpen_iInter_of_finite fun i ↦ isOpen_lpSphereFeasibleComponent p D i

/-- **Equivalence of the feasible-domain condition and explicit closed-form residual**
(Section 4, p. 8–9): for `1 < p`, `x ∈ S_p^{n-1}`, and `v ∈ T_x S_p^{n-1}`,
`R_x(t_i v)` lies in the open hemisphere `D_{y_i}` if and only if `(x, v) ∈ V_{y_i}`, and on
`V_{y_i}` we have `R_{y_i}^{-1}(R_x(t_i v)) = h_i(x, v) ∈ T_{y_i} S_p^{n-1}`. -/
theorem lpSphere_feasible_and_residual_eq {p : ℝ} (hp : 1 < p)
    (D : RegressionDataSet (EuclideanSpace ℝ (Fin n)))
    (hy : ∀ i : Fin D.m, D.y i ∈ RiemannianGeometry.lpUnitSphere n p)
    (i : Fin D.m) {x v : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ RiemannianGeometry.lpUnitSphere n p)
    (hv : v ∈ RiemannianGeometry.lpTangentSubspace p x) :
    ((x, v) ∈ lpSphereFeasibleComponent p D i ↔
        lpSphereNormalizationRetraction p x (D.t i • v) ∈
          RiemannianGeometry.lpOpenHemisphere n p (D.y i)) ∧
      ((x, v) ∈ lpSphereFeasibleComponent p D i →
        lpSphereNormalizationInv p (D.y i)
            (lpSphereNormalizationRetraction p x (D.t i • v)) =
          lpSphereResidualMap p D i (x, v) ∧
        lpSphereResidualMap p D i (x, v) ∈ RiemannianGeometry.lpTangentSubspace p (D.y i)) := by
  have hp_pos : 0 < p := by linarith
  have htv : D.t i • v ∈ RiemannianGeometry.lpTangentSubspace p x :=
    (RiemannianGeometry.lpTangentSubspace p x).smul_mem (D.t i) hv
  have hnorm_ge : 1 ≤ RiemannianGeometry.lpNorm p (x + D.t i • v) :=
    RiemannianGeometry.one_le_lpNorm_add_of_mem_lpTangentSubspace hp hx htv
  have hnorm_pos : 0 < RiemannianGeometry.lpNorm p (x + D.t i • v) := by linarith
  have hhemi_x : lpSphereNormalizationRetraction p x (D.t i • v) ∈
      RiemannianGeometry.lpOpenHemisphere n p x :=
    RiemannianGeometry.lpNormalizationRetraction_mem_lpOpenHemisphere hp hx htv
  have hret_sphere :
      lpSphereNormalizationRetraction p x (D.t i • v) ∈ RiemannianGeometry.lpUnitSphere n p :=
    (RiemannianGeometry.mem_lpOpenHemisphere_iff _ _ _).mp hhemi_x |>.1
  have hinner_ret :
      inner ℝ (RiemannianGeometry.lpPotentialGrad p (D.y i))
          (lpSphereNormalizationRetraction p x (D.t i • v)) =
        (1 / RiemannianGeometry.lpNorm p (x + D.t i • v)) *
          inner ℝ (RiemannianGeometry.lpPotentialGrad p (D.y i)) (x + D.t i • v) := by
    unfold lpSphereNormalizationRetraction
    rw [RiemannianGeometry.lpNormalizationRetraction_def, inner_smul_right]
  refine ⟨?_, ?_⟩
  · constructor
    · intro hfeas
      rw [RiemannianGeometry.mem_lpOpenHemisphere_iff]
      refine ⟨hret_sphere, ?_⟩
      rw [hinner_ret]
      exact mul_pos (one_div_pos.mpr hnorm_pos) hfeas
    · intro hhemi
      have hpos : 0 < inner ℝ (RiemannianGeometry.lpPotentialGrad p (D.y i))
          (lpSphereNormalizationRetraction p x (D.t i • v)) :=
        ((RiemannianGeometry.mem_lpOpenHemisphere_iff _ _ _).mp hhemi).2
      rw [hinner_ret] at hpos
      exact (mul_pos_iff_of_pos_left (one_div_pos.mpr hnorm_pos)).mp hpos
  · intro hfeas
    have hhemi : lpSphereNormalizationRetraction p x (D.t i • v) ∈
        RiemannianGeometry.lpOpenHemisphere n p (D.y i) := by
      rw [RiemannianGeometry.mem_lpOpenHemisphere_iff]
      refine ⟨hret_sphere, ?_⟩
      rw [hinner_ret]
      exact mul_pos (one_div_pos.mpr hnorm_pos) hfeas
    have hinv_eq :
        lpSphereNormalizationInv p (D.y i)
            (lpSphereNormalizationRetraction p x (D.t i • v)) =
          lpSphereResidualMap p D i (x, v) := by
      unfold lpSphereNormalizationInv lpSphereNormalizationRetraction lpSphereResidualMap
      rw [RiemannianGeometry.lpNormalizationRetractionInv_def,
        RiemannianGeometry.lpNormalizationRetraction_def, inner_smul_right, smul_smul]
      congr 2
      have hnorm_ne : RiemannianGeometry.lpNorm p (x + D.t i • v) ≠ 0 := hnorm_pos.ne'
      have hfeas_ne :
          inner ℝ (RiemannianGeometry.lpPotentialGrad p (D.y i)) (x + D.t i • v) ≠ 0 :=
        hfeas.ne'
      field_simp [hnorm_ne, hfeas_ne]
    refine ⟨hinv_eq, ?_⟩
    rw [← hinv_eq]
    exact (RiemannianGeometry.lpNormalizationRetraction_lpNormalizationRetractionInv
      hp_pos (hy i) hhemi).1

/-- **Jacobian action of `ψ(x, v) = (φ(x), dφ_x(v))` on `TS_p^{n-1}`** (Section 4, p. 9):
for `2 ≤ p`, `dψ_{(x, v)}(δx, δv) = (⟨∇φ(x), δx⟩, ⟨Hess φ(x) v, δx⟩ + ⟨∇φ(x), δv⟩)`. -/
theorem lpSphereTangentBundleJacobian {p : ℝ} (hp : 2 ≤ p)
    (x v δx δv : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (lpSphereTangentBundleDefiningFunc p) (x, v) (δx, δv) =
      (inner ℝ (RiemannianGeometry.lpPotentialGrad p x) δx,
        inner ℝ (RiemannianGeometry.lpPotentialHess p x v) δx +
          inner ℝ (RiemannianGeometry.lpPotentialGrad p x) δv) := by
  have hf := RiemannianGeometry.hasFDerivAt_lpTangentBundleDefiningMap hp (x, v)
  change fderiv ℝ (RiemannianGeometry.lpTangentBundleDefiningMap p) (x, v) (δx, δv) = _
  rw [hf.fderiv]
  rfl

/-- **Partial Fréchet derivative `∂_x h_i(x, v)` of the `ℓ_p`-sphere residual map**
(Section 4, p. 9): `D_x h_i(x, v)(δx) = (p / ⟨∇φ(y_i), x + t_i v⟩^2) •
(⟨∇φ(y_i), x + t_i v⟩ • δx - ⟨∇φ(y_i), δx⟩ • (x + t_i v))`. -/
theorem hasFDerivAt_lpSphereResidualMap_fst (p : ℝ)
    (D : RegressionDataSet (EuclideanSpace ℝ (Fin n))) (i : Fin D.m)
    {x v : EuclideanSpace ℝ (Fin n)}
    (hden : inner ℝ (RiemannianGeometry.lpPotentialGrad p (D.y i)) (x + D.t i • v) ≠ 0) :
    HasFDerivAt (fun x' ↦ lpSphereResidualMap p D i (x', v))
      ((p / inner ℝ (RiemannianGeometry.lpPotentialGrad p (D.y i)) (x + D.t i • v) ^ 2) •
        ((inner ℝ (RiemannianGeometry.lpPotentialGrad p (D.y i)) (x + D.t i • v)) •
            ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) -
          (innerSL ℝ (RiemannianGeometry.lpPotentialGrad p (D.y i))).smulRight
            (x + D.t i • v)))
      x := by
  let g := RiemannianGeometry.lpPotentialGrad p (D.y i)
  let c := D.t i • v
  let s : EuclideanSpace ℝ (Fin n) → ℝ := fun x' ↦ inner ℝ g (x' + c)
  have hs : HasFDerivAt s (innerSL ℝ g) x := by
    have hadd : HasFDerivAt (fun x' : EuclideanSpace ℝ (Fin n) ↦ x' + c)
        (ContinuousLinearMap.id ℝ _) x :=
      (hasFDerivAt_id x).add_const c
    have hcomp := ((innerSL ℝ g).hasFDerivAt).comp x hadd
    exact hcomp.congr_fderiv (ContinuousLinearMap.comp_id _)
  have hquot : HasFDerivAt (fun x' ↦ p / s x')
      ((-p * ((s x) ^ 2)⁻¹) • innerSL ℝ g) x := by
    have hinv : HasFDerivAt (fun x' ↦ (s x')⁻¹) (-((s x ^ 2)⁻¹) • innerSL ℝ g) x := by
      have hc := (hasDerivAt_inv hden).comp_hasFDerivAt x hs
      refine hc.congr_fderiv ?_
      ext δ
      simp [smul_eq_mul, s, g, c]
    have hmul : HasFDerivAt (fun x' ↦ p * (s x')⁻¹) (p • (-((s x ^ 2)⁻¹) • innerSL ℝ g)) x :=
      hinv.const_mul p
    refine (hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x' ↦
      (div_eq_mul_inv p (s x')).symm)).congr_fderiv ?_
    ext δ
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
    ring
  have hvec : HasFDerivAt (fun x' : EuclideanSpace ℝ (Fin n) ↦ x' + c)
      (ContinuousLinearMap.id ℝ _) x :=
    (hasFDerivAt_id x).add_const c
  have hsmul := hquot.smul hvec
  have hsub := hsmul.sub_const (D.y i)
  have hfn_eq : (fun x' ↦ lpSphereResidualMap p D i (x', v)) =
      fun x' ↦ (p / s x') • (x' + c) - D.y i := rfl
  rw [hfn_eq]
  refine hsub.congr_fderiv ?_
  ext δ
  simp only [smul_apply, sub_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, add_apply, s, g, c]
  have hden2 : inner ℝ (RiemannianGeometry.lpPotentialGrad p (D.y i)) (x + D.t i • v) ^ 2 ≠ 0 :=
    pow_ne_zero 2 hden
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  field_simp [hden, hden2]
  ring

/-- **Relation `∂_v h_i(x, v) = t_i ∂_x h_i(x, v)` between the `v`- and `x`-derivatives of
`h_i`** (Section 4, p. 9). -/
theorem fderiv_lpSphereResidualMap_snd_eq_smul_fst (p : ℝ)
    (D : RegressionDataSet (EuclideanSpace ℝ (Fin n))) (i : Fin D.m)
    {x v : EuclideanSpace ℝ (Fin n)}
    (hden : inner ℝ (RiemannianGeometry.lpPotentialGrad p (D.y i)) (x + D.t i • v) ≠ 0) :
    fderiv ℝ (fun v' ↦ lpSphereResidualMap p D i (x, v')) v =
      D.t i • fderiv ℝ (fun x' ↦ lpSphereResidualMap p D i (x', v)) x := by
  have hx := hasFDerivAt_lpSphereResidualMap_fst p D i hden
  have hcomp_eq : (fun v' ↦ lpSphereResidualMap p D i (x, v')) =
      (fun x' ↦ lpSphereResidualMap p D i (x', v)) ∘
        (fun v' ↦ x + D.t i • (v' - v)) := by
    ext v'
    simp only [Function.comp_apply, lpSphereResidualMap]
    have hpt : x + D.t i • (v' - v) + D.t i • v = x + D.t i • v' := by
      rw [smul_sub]
      abel
    rw [hpt]
  have haff : HasFDerivAt (fun v' : EuclideanSpace ℝ (Fin n) ↦ x + D.t i • (v' - v))
      (D.t i • ContinuousLinearMap.id ℝ _) v := by
    have hsub : HasFDerivAt (fun v' : EuclideanSpace ℝ (Fin n) ↦ v' - v)
        (ContinuousLinearMap.id ℝ _) v :=
      (hasFDerivAt_id v).sub_const v
    simpa using (hsub.const_smul (D.t i)).const_add x
  have hx0 : HasFDerivAt (fun x' ↦ lpSphereResidualMap p D i (x', v))
      (fderiv ℝ (fun x' ↦ lpSphereResidualMap p D i (x', v)) x)
      (x + D.t i • (v - v)) := by
    simpa [hx.fderiv] using hx
  have hcomp := hx0.comp v haff
  rw [hcomp_eq, hcomp.fderiv]
  ext δ
  simp

/-- Differentiated normalization vector transport on `S_p^{n-1}`. -/
def lpSphereDiffNormalizationTransport (p : ℝ)
    (x η ξ : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  RiemannianGeometry.lpDiffNormalizationTransport p x η ξ

/-- **Fréchet derivative of `lpSphereNormalizationRetraction p x`** (`1 < p`):
`(dR_x)_η(ξ) = lpSphereDiffNormalizationTransport p x η ξ`. -/
theorem hasFDerivAt_lpSphereNormalizationRetraction {p : ℝ} (hp : 1 < p)
    {x η : EuclideanSpace ℝ (Fin n)} (hx : x ∈ RiemannianGeometry.lpUnitSphere n p)
    (hη : η ∈ RiemannianGeometry.lpTangentSubspace p x) :
    HasFDerivAt (lpSphereNormalizationRetraction p x)
      (RiemannianGeometry.lpDiffNormalizationTransportCLM p x η) η :=
  RiemannianGeometry.hasFDerivAt_lpNormalizationRetraction hp hx hη

/-- **Tangent-space preservation of `lpSphereDiffNormalizationTransport`** (`1 < p`):
for `x ∈ S_p^{n-1}` and `η ∈ T_x S_p^{n-1}`, `𝒯_{η_x}(ξ_x) ∈ T_{R_x(η_x)} S_p^{n-1}`. -/
theorem lpSphereDiffNormalizationTransport_mem_lpTangentSubspace {p : ℝ} (hp : 1 < p)
    {x η : EuclideanSpace ℝ (Fin n)} (hx : x ∈ RiemannianGeometry.lpUnitSphere n p)
    (hη : η ∈ RiemannianGeometry.lpTangentSubspace p x) (ξ : EuclideanSpace ℝ (Fin n)) :
    lpSphereDiffNormalizationTransport p x η ξ ∈
      RiemannianGeometry.lpTangentSubspace p (lpSphereNormalizationRetraction p x η) :=
  RiemannianGeometry.lpDiffNormalizationTransport_mem_lpTangentSubspace hp hx hη ξ

/-- **Consistency at zero of `lpSphereDiffNormalizationTransport`** (`1 < p`):
`𝒯_{0_x}(ξ_x) = ξ_x` for `x ∈ S_p^{n-1}` and `ξ_x ∈ T_x S_p^{n-1}`. -/
theorem lpSphereDiffNormalizationTransport_zero {p : ℝ} (hp : 1 < p)
    {x ξ : EuclideanSpace ℝ (Fin n)} (hx : x ∈ RiemannianGeometry.lpUnitSphere n p)
    (hξ : ξ ∈ RiemannianGeometry.lpTangentSubspace p x) :
    lpSphereDiffNormalizationTransport p x 0 ξ = ξ :=
  RiemannianGeometry.lpDiffNormalizationTransport_zero hp hx hξ

/-- Specialization of the differentiated normalization vector transport to `S_2^{n-1}`:
`𝒯_{η_x}(ξ_x) =
(1 / ‖x + η_x‖) (ξ_x - ⟨R_x(η_x), ξ_x⟩ R_x(η_x)) = (1 / ‖x + η_x‖) P_{R_x(η_x)}(ξ_x)`. -/
theorem lpSphereDiffNormalizationTransport_two (x η ξ : EuclideanSpace ℝ (Fin n)) :
    lpSphereDiffNormalizationTransport 2 x η ξ =
      (1 / ‖x + η‖) •
        (ξ - inner ℝ (lpSphereNormalizationRetraction 2 x η) ξ •
          lpSphereNormalizationRetraction 2 x η) :=
  RiemannianGeometry.lpDiffNormalizationTransport_two x η ξ

end LpSphereRegression

/-! ### 3. Concrete non-vacuity witness on the `2`-sphere `S^2 = S_2^2` (Section 4.1) -/

section SphereTwoWitness

/-- Ground-truth base point `x^* = (1, 0, 0) ∈ S_2^2 ⊂ ℝ^3`. -/
def witnessBasePoint : EuclideanSpace ℝ (Fin 3) :=
  !₂[1, 0, 0]

/-- Ground-truth tangent velocity `v^* = (0, 1, 0) ∈ T_{x^*} S_2^2 ⊂ ℝ^3` (`v^* ≠ 0`). -/
def witnessVelocity : EuclideanSpace ℝ (Fin 3) :=
  !₂[0, 1, 0]

/-- Two-point synthetic trajectory data set on `S_2^2` generated from `(x^*, v^*)` at times
`t_0 = 0` and `t_1 = 1`. -/
def witnessDataSet : RegressionDataSet (EuclideanSpace ℝ (Fin 3)) where
  m := 2
  t := ![0, 1]
  y := ![lpSphereNormalizationRetraction 2 witnessBasePoint ((0 : ℝ) • witnessVelocity),
    lpSphereNormalizationRetraction 2 witnessBasePoint ((1 : ℝ) • witnessVelocity)]

/-- **Intended-domain non-vacuity witness on `S^2 = S_2^2`**:
`x^* ∈ S_2^2`, `v^* ∈ T_{x^*} S_2^2` is nonzero, every observation `y_i` lies on `S_2^2`,
`(x^*, v^*)` belongs to the open feasible optimization domain `V = V_{y_0} ∩ V_{y_1}`, and the
retraction regression objective vanishes (`ℱ_R(x^*, v^*) = 0`) at `(x^*, v^*)`. -/
theorem sphereTwoRegressionWitness :
    witnessBasePoint ∈ RiemannianGeometry.lpUnitSphere 3 2 ∧
      witnessVelocity ∈ RiemannianGeometry.lpTangentSubspace 2 witnessBasePoint ∧
      witnessVelocity ≠ 0 ∧
      (∀ i : Fin witnessDataSet.m, witnessDataSet.y i ∈ RiemannianGeometry.lpUnitSphere 3 2) ∧
      (witnessBasePoint, witnessVelocity) ∈ lpSphereFeasibleDomain 2 witnessDataSet ∧
      lpSphereObjective 2 witnessDataSet (witnessBasePoint, witnessVelocity) = 0 := by
  have hx : witnessBasePoint ∈ RiemannianGeometry.lpUnitSphere 3 2 := by
    rw [RiemannianGeometry.mem_lpUnitSphere_iff_lpPotential (by norm_num),
      RiemannianGeometry.lpPotential_def, Fin.sum_univ_three]
    norm_num [witnessBasePoint]
  have hv : witnessVelocity ∈ RiemannianGeometry.lpTangentSubspace 2 witnessBasePoint := by
    rw [RiemannianGeometry.mem_lpTangentSubspace_iff, PiLp.inner_apply, Fin.sum_univ_three]
    simp [RiemannianGeometry.lpPotentialGrad_apply, witnessBasePoint, witnessVelocity]
  have hv_ne : witnessVelocity ≠ 0 := by
    intro h0
    have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 1) h0
    norm_num [witnessVelocity] at h1
  have hy : ∀ i : Fin witnessDataSet.m,
      witnessDataSet.y i ∈ RiemannianGeometry.lpUnitSphere 3 2 := by
    intro i
    fin_cases i
    · have hhemi := RiemannianGeometry.lpNormalizationRetraction_mem_lpOpenHemisphere (p := 2)
        (by norm_num) hx ((RiemannianGeometry.lpTangentSubspace 2 witnessBasePoint).smul_mem 0 hv)
      exact ((RiemannianGeometry.mem_lpOpenHemisphere_iff _ _ _).mp hhemi).1
    · have hhemi := RiemannianGeometry.lpNormalizationRetraction_mem_lpOpenHemisphere (p := 2)
        (by norm_num) hx ((RiemannianGeometry.lpTangentSubspace 2 witnessBasePoint).smul_mem 1 hv)
      exact ((RiemannianGeometry.mem_lpOpenHemisphere_iff _ _ _).mp hhemi).1
  have hfeas : (witnessBasePoint, witnessVelocity) ∈ lpSphereFeasibleDomain 2 witnessDataSet := by
    refine mem_iInter.mpr fun i ↦ ?_
    have hti : witnessDataSet.t i • witnessVelocity ∈
        RiemannianGeometry.lpTangentSubspace 2 witnessBasePoint :=
      (RiemannianGeometry.lpTangentSubspace 2 witnessBasePoint).smul_mem (witnessDataSet.t i) hv
    have hnorm_ge :
        1 ≤ RiemannianGeometry.lpNorm 2
          (witnessBasePoint + witnessDataSet.t i • witnessVelocity) :=
      RiemannianGeometry.one_le_lpNorm_add_of_mem_lpTangentSubspace (by norm_num) hx hti
    have hpos :
        0 < RiemannianGeometry.lpNorm 2
          (witnessBasePoint + witnessDataSet.t i • witnessVelocity) := by
      linarith
    have hy_eq : witnessDataSet.y i =
        lpSphereNormalizationRetraction 2 witnessBasePoint
          (witnessDataSet.t i • witnessVelocity) := by
      fin_cases i <;> rfl
    change 0 < inner ℝ (RiemannianGeometry.lpPotentialGrad 2 (witnessDataSet.y i))
      (witnessBasePoint + witnessDataSet.t i • witnessVelocity)
    rw [hy_eq]
    unfold lpSphereNormalizationRetraction
    rw [RiemannianGeometry.lpNormalizationRetraction_def]
    have hgrad2 : ∀ w : EuclideanSpace ℝ (Fin 3),
        RiemannianGeometry.lpPotentialGrad 2 w = (2 : ℝ) • w := by
      intro w
      ext j
      rw [PiLp.smul_apply, smul_eq_mul, RiemannianGeometry.lpPotentialGrad_apply,
        show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
      rcases lt_trichotomy (w j) 0 with hlt | hzero | hgt
      · rw [Real.sign_of_neg hlt, abs_of_neg hlt]
        ring
      · rw [hzero]
        simp
      · rw [Real.sign_of_pos hgt, abs_of_pos hgt]
        ring
    rw [hgrad2, inner_smul_left, inner_smul_left, real_inner_self_eq_norm_sq]
    simp only [starRingEnd_apply, star_trivial]
    have hnorm2 : ‖witnessBasePoint + witnessDataSet.t i • witnessVelocity‖ =
        RiemannianGeometry.lpNorm 2
          (witnessBasePoint + witnessDataSet.t i • witnessVelocity) :=
      (RiemannianGeometry.lpNorm_two_eq_norm _).symm
    rw [hnorm2]
    exact mul_pos (by norm_num) (mul_pos (one_div_pos.mpr hpos) (sq_pos_of_pos hpos))
  refine ⟨hx, hv, hv_ne, hy, hfeas, ?_⟩
  unfold lpSphereObjective
  rw [mul_eq_zero]
  right
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hres0 :
      lpSphereResidualMap 2 witnessDataSet i (witnessBasePoint, witnessVelocity) = 0 := by
    have hfeasi := mem_iInter.mp hfeas i
    have hrem :=
      (lpSphere_feasible_and_residual_eq (by norm_num) witnessDataSet hy i hx hv).2 hfeasi
    rw [← hrem.1]
    have hy_eq : witnessDataSet.y i =
        lpSphereNormalizationRetraction 2 witnessBasePoint
          (witnessDataSet.t i • witnessVelocity) := by
      fin_cases i <;> rfl
    rw [← hy_eq]
    exact RiemannianGeometry.lpNormalizationRetractionInv_self (by norm_num) (hy i)
  rw [hres0, norm_zero, sq, mul_zero]

/-- **Vanishing of the Riemannian gradient at the ground-truth witness on `S^2`**:
with the canonical round metric on `S^2 = Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`, the
Riemannian gradient `TauCeti.Manifold.mgradient` of `x ↦ ℱ_R(x, v^*)` vanishes at `x^*`. -/
theorem sphereTwo_mgradient_zero_witness :
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
    have hx_sphere : witnessBasePoint ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
      rw [← lpUnitSphere_two_eq_sphere]
      exact sphereTwoRegressionWitness.1
    TauCeti.Manifold.mgradient (𝓡 2)
      (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        lpSphereObjective 2 witnessDataSet (p.1, witnessVelocity))
      ⟨witnessBasePoint, hx_sphere⟩ = 0 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  have hx_sphere : witnessBasePoint ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    rw [← lpUnitSphere_two_eq_sphere]
    exact sphereTwoRegressionWitness.1
  let p₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨witnessBasePoint, hx_sphere⟩
  have hfeas := sphereTwoRegressionWitness.2.2.2.2.1
  have hobj0 := sphereTwoRegressionWitness.2.2.2.2.2
  have hdiff : DifferentiableAt ℝ
      (fun x : EuclideanSpace ℝ (Fin 3) ↦
        lpSphereObjective 2 witnessDataSet (x, witnessVelocity))
      witnessBasePoint := by
    unfold lpSphereObjective
    refine (DifferentiableAt.fun_sum fun i _ ↦ ?_).const_mul (1 / 2 : ℝ)
    have hden : inner ℝ (RiemannianGeometry.lpPotentialGrad 2 (witnessDataSet.y i))
        (witnessBasePoint + witnessDataSet.t i • witnessVelocity) ≠ 0 :=
      (mem_iInter.mp hfeas i).ne'
    have hres := (hasFDerivAt_lpSphereResidualMap_fst 2 witnessDataSet i hden).differentiableAt
    have hsq_eq : (fun x : EuclideanSpace ℝ (Fin 3) ↦
        ‖lpSphereResidualMap 2 witnessDataSet i (x, witnessVelocity)‖ ^ 2) =
        fun x ↦ inner ℝ (lpSphereResidualMap 2 witnessDataSet i (x, witnessVelocity))
          (lpSphereResidualMap 2 witnessDataSet i (x, witnessVelocity)) := by
      ext x
      exact (real_inner_self_eq_norm_sq _).symm
    rw [hsq_eq]
    exact hres.inner ℝ hres
  have hmin : IsLocalMin
      (fun x : EuclideanSpace ℝ (Fin 3) ↦
        lpSphereObjective 2 witnessDataSet (x, witnessVelocity))
      witnessBasePoint :=
    Filter.Eventually.of_forall fun x ↦ by
      change lpSphereObjective 2 witnessDataSet (witnessBasePoint, witnessVelocity) ≤
        lpSphereObjective 2 witnessDataSet (x, witnessVelocity)
      rw [hobj0]
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
  have hfderiv0 : fderiv ℝ
      (fun x : EuclideanSpace ℝ (Fin 3) ↦
        lpSphereObjective 2 witnessDataSet (x, witnessVelocity))
      witnessBasePoint = 0 :=
    hmin.fderiv_eq_zero
  refine (TauCeti.Manifold.eq_mgradient_iff.2 fun v ↦ ?_).symm
  rw [inner_zero_left]
  have hcomp_eq :
      (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        lpSphereObjective 2 witnessDataSet (p.1, witnessVelocity)) =
      (fun x : EuclideanSpace ℝ (Fin 3) ↦
        lpSphereObjective 2 witnessDataSet (x, witnessVelocity)) ∘
        ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
          EuclideanSpace ℝ (Fin 3)) := rfl
  rw [hcomp_eq,
    mvfderiv_comp p₀ hdiff.mdifferentiableAt
      ((contMDiff_coe_sphere (n := 2)).mdifferentiableAt one_ne_zero),
    ContinuousLinearMap.comp_apply, mvfderiv_eq_fderiv]
  change 0 = (fderiv ℝ
    (fun x : EuclideanSpace ℝ (Fin 3) ↦
      lpSphereObjective 2 witnessDataSet (x, witnessVelocity))
    witnessBasePoint) _
  rw [hfderiv0]
  rfl

end SphereTwoWitness

end Papers.arxiv_2606_02116

end
