module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Broms, Anna-Karin Tornberg, and Alex H.
   Barnett, "Preconditioning for near-contacts in large 2D Stokes flows: a locally compressed
   method of fundamental solutions", arXiv:2606.11273v1, https://arxiv.org/abs/2606.11273v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.StokesOseenExterior.ExteriorHardy.LerayCutoff
public import PaperLib.Analysis.StokesOseenExterior.TranslatingSphere.DragLaw
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Exterior 2D Stokes Kinematics, Far-Field Asymptotics, $\sqrt{e}$ Resonance, and Rigid-Body Matrix

This module develops the geometric, kinematical, far-field asymptotic, single-disk resonance, and
rigid-body matrix foundations for two-dimensional exterior Stokes flows around circular disk
suspensions (`arXiv:2606.11273v1`). The 2D Stokeslet matrix kernel, multi-source superpositions,
and exact circular Gauss's law for force and torque are developed in the companion module
`Papers.arxiv_2606_11273.StokesGauss`.

## Main declarations

* `planarPerp`, `planarPerpLIE`, `planarPerpCLM`, `rigidBodyBoundaryVel`: counterclockwise
  quarter-turn rotation on `EuclideanSpace ℝ (Fin 2)` and planar rigid-body boundary velocity
  fields, together with isometry, inner-product, polar-frame, strain-free Cauchy-stress, and
  two-point/circle recovery theorems.
* `particleClosureUnion`, `fluidDomain`, `diskHydrodynamicForce`, `diskHydrodynamicTorque`:
  multi-disk suspension geometry and circular boundary-traction integrals for hydrodynamic force
  and torque.
* `isBigO_sub_log_iff_planarStokesletVel`, `eq_of_isBigO_sub_planarStokesletVel`,
  `unique_farField_planarStokesletVel`, `singleDiskResonantVel`, `singleDiskResonantPress`,
  `circleAvg_planarStokesletVel_eq_zero_iff`: far-field $\mathcal{O}(1)$ equivalence, uniqueness
  of $(F_{\mathrm{tot}}, w)$ in the $o(1)$ Stokeslet far-field expansion, and the exact single-disk
  nonstandard-resistance resonance dichotomy at radius $r = \sqrt{e}$.
* `rigidBodyMatrix`, `rigidBodyMatrix_mulVec`, `rigidBodyMatrix_transpose_mulVec`,
  `posDef_rigidBodyMatrix_gram`, `isUnit_rigidBodyMatrix_gram`, `rank_rigidBodyMatrix_one`,
  `not_isUnit_rigidBodyMatrix_gram_one`: stacked $2N \times 3$ rigid-body kinematics and
  source-summation matrix, Gram positive-definiteness and invertibility for $\ge 2$ distinct
  nodes, and rank-$2$ non-invertibility at $N = 1$.

All declarations live in `Papers.arxiv_2606_11273`.

## Source correspondence

* `\label{stokeseq}`, `\label{eq:forces}` (Section 1):
  `planarPerp`, `rigidBodyBoundaryVel`, `particleClosureUnion`, `fluidDomain`,
  `diskHydrodynamicForce`, `diskHydrodynamicTorque`.
* `\label{r:uinfty}`, `\label{winfty}` (Section 1):
  `isBigO_sub_log_iff_planarStokesletVel`, `eq_of_isBigO_sub_planarStokesletVel`,
  `unique_farField_planarStokesletVel`, `circleAvg_planarStokesletVel`,
  `circleAvg_planarStokesletVel_eq_zero_iff`, `singleDiskResonantVel`, `singleDiskResonantPress`,
  `isHomogeneousStokesOn_singleDiskResonant`, `singleDiskResonantVel_of_norm_eq`,
  `singleDiskResonantVel_sqrt_exp_one_eq_zero`,
  `exists_singleDisk_dirichlet_zero_farField_of_ne_sqrt_exp`.
* `\label{force_eq}`, `\label{Kmat}` (Sections 3.4 and 4.1):
  `rigidBodyMatrix`, `rigidBodyMatrix_mulVec`, `rigidBodyMatrix_transpose_mulVec`,
  `rigidBodyMatrix_transpose_mulVec_ofLp`, `posDef_rigidBodyMatrix_gram`,
  `isUnit_rigidBodyMatrix_gram`, `det_rigidBodyMatrix_gram_pos`, `rank_rigidBodyMatrix_eq_three`,
  `rank_rigidBodyMatrix_one`, `rank_rigidBodyMatrix_gram_one`,
  `not_isUnit_rigidBodyMatrix_gram_one`, `not_posDef_rigidBodyMatrix_gram_one`.

## Formalization Notes

None in this module (see `Papers.arxiv_2606_11273.StokesGauss` for the outward-normal traction
sign convention between `\label{eq:forces}` and `\label{force_eq}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2606_11273

open Asymptotics Filter InnerProductSpace Laplacian _root_.MeasureTheory Metric Set TauCeti.PDE
  Topology
open scoped ContDiff Gradient Matrix RealInnerProductSpace

private abbrev Vec2 := EuclideanSpace ℝ (Fin 2)

/-! ### Planar perpendicular rotation and rigid-body boundary motion -/

section PlanarPerpAndRigidBody

/-- Counterclockwise quarter-turn rotation $x^\perp = (-x_1, x_0)$ on
`EuclideanSpace ℝ (Fin 2)`. -/
def planarPerp (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-x 1, x 0]

/-- Definitional unfolding of `planarPerp`. -/
theorem planarPerp_def (x : EuclideanSpace ℝ (Fin 2)) :
    planarPerp x = WithLp.toLp 2 ![-x 1, x 0] := by
  rw [planarPerp]

@[simp, grind =]
theorem planarPerp_apply_zero (x : EuclideanSpace ℝ (Fin 2)) : planarPerp x 0 = -x 1 := by
  rw [planarPerp_def]; rfl

@[simp, grind =]
theorem planarPerp_apply_one (x : EuclideanSpace ℝ (Fin 2)) : planarPerp x 1 = x 0 := by
  rw [planarPerp_def]; rfl

@[simp, grind =]
theorem planarPerp_zero : planarPerp 0 = 0 := by
  ext i; fin_cases i <;> simp

/-- Additivity of the planar quarter-turn rotation `planarPerp`. -/
@[simp, grind =]
theorem planarPerp_add (x y : EuclideanSpace ℝ (Fin 2)) :
    planarPerp (x + y) = planarPerp x + planarPerp y := by
  ext i; fin_cases i <;> simp [add_comm]

@[simp, grind =]
theorem planarPerp_neg (x : EuclideanSpace ℝ (Fin 2)) :
    planarPerp (-x) = -planarPerp x := by
  ext i; fin_cases i <;> simp

@[simp, grind =]
theorem planarPerp_sub (x y : EuclideanSpace ℝ (Fin 2)) :
    planarPerp (x - y) = planarPerp x - planarPerp y := by
  ext i; fin_cases i <;> simp [sub_eq_add_neg]

/-- Scalar homogeneity of the planar quarter-turn rotation `planarPerp`. -/
@[simp, grind =]
theorem planarPerp_smul (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    planarPerp (c • x) = c • planarPerp x := by
  ext i; fin_cases i <;> simp [mul_neg]

/-- Applying `planarPerp` twice negates every planar vector. -/
@[simp, grind =]
theorem planarPerp_planarPerp (x : EuclideanSpace ℝ (Fin 2)) :
    planarPerp (planarPerp x) = -x := by
  ext i; fin_cases i <;> simp

/-- Euclidean norm preservation under `planarPerp`. -/
@[simp, grind =]
theorem norm_planarPerp (x : EuclideanSpace ℝ (Fin 2)) : ‖planarPerp x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [planarPerp_apply_zero, planarPerp_apply_one, Real.norm_eq_abs, sq_abs, neg_sq]
  ring

/-- `planarPerp x = 0` if and only if `x = 0`. -/
@[simp, grind =]
theorem planarPerp_eq_zero_iff {x : EuclideanSpace ℝ (Fin 2)} : planarPerp x = 0 ↔ x = 0 := by
  rw [← norm_eq_zero, norm_planarPerp, norm_eq_zero]

/-- Orthogonality of `planarPerp x` and `x`. -/
@[simp, grind =]
theorem inner_planarPerp_self (x : EuclideanSpace ℝ (Fin 2)) : ⟪planarPerp x, x⟫_ℝ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [planarPerp_apply_zero, planarPerp_apply_one, RCLike.inner_apply, conj_trivial]
  ring

/-- Orthogonality of `x` and `planarPerp x`. -/
@[simp, grind =]
theorem inner_self_planarPerp (x : EuclideanSpace ℝ (Fin 2)) : ⟪x, planarPerp x⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_planarPerp_self]

/-- Inner-product preservation under `planarPerp`. -/
@[simp, grind =]
theorem inner_planarPerp_planarPerp (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪planarPerp x, planarPerp y⟫_ℝ = ⟪x, y⟫_ℝ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [planarPerp_apply_zero, planarPerp_apply_one, RCLike.inner_apply, conj_trivial]
  ring

/-- Skew-adjointness of `planarPerp` with respect to the Euclidean inner product. -/
theorem inner_planarPerp_left (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪planarPerp x, y⟫_ℝ = -⟪x, planarPerp y⟫_ℝ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [planarPerp_apply_zero, planarPerp_apply_one, RCLike.inner_apply, conj_trivial]
  ring

/-- Bundled linear isometry equivalence for the planar quarter-turn rotation `planarPerp`. -/
def planarPerpLIE : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun := planarPerp
  map_add' := planarPerp_add
  map_smul' := planarPerp_smul
  invFun x := -planarPerp x
  left_inv x := by simp
  right_inv x := by simp
  norm_map' := norm_planarPerp

@[simp, grind =]
theorem planarPerpLIE_apply (x : EuclideanSpace ℝ (Fin 2)) : planarPerpLIE x = planarPerp x := by
  rw [planarPerpLIE]; rfl

@[simp, grind =]
theorem planarPerpLIE_symm_apply (x : EuclideanSpace ℝ (Fin 2)) :
    planarPerpLIE.symm x = -planarPerp x := by
  rw [planarPerpLIE]; rfl

/-- Bundled continuous linear map for the planar quarter-turn rotation `planarPerp`. -/
def planarPerpCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  planarPerpLIE.toContinuousLinearEquiv.toContinuousLinearMap

/-- Definitional unfolding of `planarPerpCLM`. -/
theorem planarPerpCLM_def :
    planarPerpCLM = planarPerpLIE.toContinuousLinearEquiv.toContinuousLinearMap := by
  rw [planarPerpCLM]

@[simp, grind =]
theorem planarPerpCLM_apply (x : EuclideanSpace ℝ (Fin 2)) : planarPerpCLM x = planarPerp x := by
  rw [planarPerpCLM_def]; simp

/-- Polar-frame compatibility: rotating the radial unit vector `planarPolarVec θ` yields the
angular unit vector `planarPolarPerp θ`. -/
@[simp, grind =]
theorem planarPerp_planarPolarVec (θ : ℝ) :
    planarPerp (planarPolarVec θ) = planarPolarPerp θ := by
  ext i; fin_cases i <;> simp

@[simp, grind =]
theorem planarPerp_planarPolarPerp (θ : ℝ) :
    planarPerp (planarPolarPerp θ) = -planarPolarVec θ := by
  rw [← planarPerp_planarPolarVec, planarPerp_planarPerp]

/-- Rigid-body boundary velocity $g(x) = v + \mathrm{rot} \cdot (x - c)^\perp$ on
`EuclideanSpace ℝ (Fin 2)` for translational velocity $v$, center $c$, and angular velocity
`rot`. -/
def rigidBodyBoundaryVel (v c : EuclideanSpace ℝ (Fin 2)) (rot : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  v + rot • planarPerp (x - c)

/-- Definitional unfolding of `rigidBodyBoundaryVel`. -/
theorem rigidBodyBoundaryVel_def (v c : EuclideanSpace ℝ (Fin 2)) (rot : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    rigidBodyBoundaryVel v c rot x = v + rot • planarPerp (x - c) := by
  rw [rigidBodyBoundaryVel]

@[simp, grind =]
theorem rigidBodyBoundaryVel_self (v c : EuclideanSpace ℝ (Fin 2)) (rot : ℝ) :
    rigidBodyBoundaryVel v c rot c = v := by
  simp [rigidBodyBoundaryVel_def]

@[simp, grind =]
theorem rigidBodyBoundaryVel_zero (c x : EuclideanSpace ℝ (Fin 2)) :
    rigidBodyBoundaryVel 0 c 0 x = 0 := by
  simp [rigidBodyBoundaryVel_def]

/-- Additivity of `rigidBodyBoundaryVel` in the translational and angular velocity pair
`(v, rot)`. -/
theorem rigidBodyBoundaryVel_add (v₁ v₂ c : EuclideanSpace ℝ (Fin 2)) (rot₁ rot₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    rigidBodyBoundaryVel (v₁ + v₂) c (rot₁ + rot₂) x =
      rigidBodyBoundaryVel v₁ c rot₁ x + rigidBodyBoundaryVel v₂ c rot₂ x := by
  simp only [rigidBodyBoundaryVel_def, add_smul]
  abel

/-- Scalar homogeneity of `rigidBodyBoundaryVel` in the velocity pair `(v, rot)`. -/
theorem rigidBodyBoundaryVel_smul (a : ℝ) (v c : EuclideanSpace ℝ (Fin 2)) (rot : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    rigidBodyBoundaryVel (a • v) c (a * rot) x = a • rigidBodyBoundaryVel v c rot x := by
  rw [rigidBodyBoundaryVel_def, rigidBodyBoundaryVel_def, smul_add, mul_smul]

/-- Difference of a rigid-body velocity field between two points $x_1, x_2 \in \mathbb{R}^2$. -/
theorem rigidBodyBoundaryVel_sub_right (v c : EuclideanSpace ℝ (Fin 2)) (rot : ℝ)
    (x₁ x₂ : EuclideanSpace ℝ (Fin 2)) :
    rigidBodyBoundaryVel v c rot x₁ - rigidBodyBoundaryVel v c rot x₂ =
      rot • planarPerp (x₁ - x₂) := by
  have hsub : x₁ - c - (x₂ - c) = x₁ - x₂ := sub_sub_sub_cancel_right x₁ x₂ c
  rw [rigidBodyBoundaryVel_def, rigidBodyBoundaryVel_def, add_sub_add_left_eq_sub, ← smul_sub,
    ← planarPerp_sub, hsub]

/-- Explicit two-point recovery of the angular velocity `rot` from `rigidBodyBoundaryVel` at any
two distinct points $x_1 \ne x_2$. -/
theorem rigidBodyBoundaryVel_recover_angVel {v c x₁ x₂ : EuclideanSpace ℝ (Fin 2)} {rot : ℝ}
    (hx : x₁ ≠ x₂) :
    ⟪rigidBodyBoundaryVel v c rot x₁ - rigidBodyBoundaryVel v c rot x₂,
        planarPerp (x₁ - x₂)⟫_ℝ / ‖x₁ - x₂‖ ^ 2 = rot := by
  have hnz : ‖x₁ - x₂‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)
  rw [rigidBodyBoundaryVel_sub_right, real_inner_smul_left, real_inner_self_eq_norm_sq,
    norm_planarPerp, mul_div_cancel_right₀ _ (pow_ne_zero 2 hnz)]

/-- Uniqueness of the translational and angular velocities `(v, rot)` from values of
`rigidBodyBoundaryVel` at any two distinct points $x_1 \ne x_2$. -/
theorem rigidBodyBoundaryVel_unique_of_ne {v₁ v₂ c x₁ x₂ : EuclideanSpace ℝ (Fin 2)}
    {rot₁ rot₂ : ℝ} (hx : x₁ ≠ x₂)
    (h₁ : rigidBodyBoundaryVel v₁ c rot₁ x₁ = rigidBodyBoundaryVel v₂ c rot₂ x₁)
    (h₂ : rigidBodyBoundaryVel v₁ c rot₁ x₂ = rigidBodyBoundaryVel v₂ c rot₂ x₂) :
    v₁ = v₂ ∧ rot₁ = rot₂ := by
  have hrot : rot₁ = rot₂ := by
    rw [← rigidBodyBoundaryVel_recover_angVel (v := v₁) (c := c) (rot := rot₁) hx,
      ← rigidBodyBoundaryVel_recover_angVel (v := v₂) (c := c) (rot := rot₂) hx, h₁, h₂]
  refine ⟨?_, hrot⟩
  subst hrot
  simpa [rigidBodyBoundaryVel_def] using h₁

/-- Uniqueness of `(v, rot)` from boundary values of `rigidBodyBoundaryVel` on a circle of positive
radius $R > 0$ centered at $c$. -/
theorem rigidBodyBoundaryVel_unique_of_eqOn_sphere {R : ℝ} (hR : 0 < R)
    {v₁ v₂ c : EuclideanSpace ℝ (Fin 2)} {rot₁ rot₂ : ℝ}
    (h : Set.EqOn (rigidBodyBoundaryVel v₁ c rot₁) (rigidBodyBoundaryVel v₂ c rot₂)
      (Metric.sphere c R)) :
    v₁ = v₂ ∧ rot₁ = rot₂ := by
  let x₁ : Vec2 := c + R • planarPolarVec 0
  let x₂ : Vec2 := c - R • planarPolarVec 0
  have hx₁_mem : x₁ ∈ Metric.sphere c R := by
    rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_planarPolarVec, mul_one,
      Real.norm_of_nonneg hR.le]
  have hx₂_mem : x₂ ∈ Metric.sphere c R := by
    rw [mem_sphere, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, norm_planarPolarVec,
      mul_one, Real.norm_of_nonneg hR.le]
  have hx_ne : x₁ ≠ x₂ := by
    intro heq
    have hdiff : x₁ - x₂ = (2 * R) • planarPolarVec 0 := by dsimp [x₁, x₂]; module
    rw [heq, sub_self] at hdiff
    have hn := congrArg norm hdiff
    rw [norm_zero, norm_smul, norm_planarPolarVec, mul_one,
      Real.norm_of_nonneg (by positivity)] at hn
    linarith
  exact rigidBodyBoundaryVel_unique_of_ne hx_ne (h hx₁_mem) (h hx₂_mem)

/-- Every planar rigid-body velocity field is strain-free, so its Newtonian Cauchy stress with zero
pressure vanishes identically on $\mathbb{R}^2$. -/
theorem cauchyStress_rigidBodyBoundaryVel_zero (μ : ℝ) (v c : EuclideanSpace ℝ (Fin 2)) (rot : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    cauchyStress μ (rigidBodyBoundaryVel v c rot) 0 x = 0 := by
  have hfd : HasFDerivAt (rigidBodyBoundaryVel v c rot) (rot • planarPerpCLM) x := by
    have hsub : HasFDerivAt (fun y : Vec2 ↦ y - c) (ContinuousLinearMap.id ℝ Vec2) x :=
      (hasFDerivAt_id x).sub_const c
    have hrot : HasFDerivAt (fun y : Vec2 ↦ rot • planarPerpCLM (y - c))
        (rot • (planarPerpCLM.comp (ContinuousLinearMap.id ℝ Vec2))) x :=
      (planarPerpCLM.hasFDerivAt.comp x hsub).const_smul rot
    refine ((hasFDerivAt_const v x).add hrot).congr_of_eventuallyEq ?_ |>.congr_fderiv ?_
    · exact Eventually.of_forall fun y ↦ by simp [rigidBodyBoundaryVel_def]
    · ext w; simp
  refine ContinuousLinearMap.ext fun w ↦ ext_inner_right ℝ fun z ↦ ?_
  rw [zero_apply, inner_zero_left, cauchyStress_apply, Pi.zero_apply, zero_smul, neg_zero,
    zero_add, hfd.fderiv, real_inner_smul_left, inner_add_left,
    ContinuousLinearMap.adjoint_inner_left, smul_apply, smul_apply, planarPerpCLM_apply,
    planarPerpCLM_apply, real_inner_smul_left, real_inner_smul_right, inner_planarPerp_left w z]
  ring

end PlanarPerpAndRigidBody

/-! ### Multi-disk suspension geometry, far-field asymptotics, and $\sqrt{e}$ resonance -/

section DiskSuspensionAndResonance

/-- Union $\overline{\Omega} = \bigcup_{i = 1}^P \overline{B}(c^{(i)}, R^{(i)})$ of closed circular
particles in `EuclideanSpace ℝ (Fin 2)`. -/
def particleClosureUnion {P : ℕ} (c : Fin P → EuclideanSpace ℝ (Fin 2)) (R : Fin P → ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  ⋃ i, Metric.closedBall (c i) (R i)

/-- Definitional unfolding of `particleClosureUnion`. -/
theorem particleClosureUnion_def {P : ℕ} (c : Fin P → EuclideanSpace ℝ (Fin 2)) (R : Fin P → ℝ) :
    particleClosureUnion c R = ⋃ i, Metric.closedBall (c i) (R i) := by
  rw [particleClosureUnion]

@[simp, grind =]
theorem mem_particleClosureUnion {P : ℕ} {c : Fin P → EuclideanSpace ℝ (Fin 2)} {R : Fin P → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ particleClosureUnion c R ↔ ∃ i, x ∈ Metric.closedBall (c i) (R i) := by
  rw [particleClosureUnion_def, Set.mem_iUnion]

/-- Compactness of the finite closed-disk union `particleClosureUnion c R`. -/
theorem isCompact_particleClosureUnion {P : ℕ} (c : Fin P → EuclideanSpace ℝ (Fin 2))
    (R : Fin P → ℝ) : IsCompact (particleClosureUnion c R) := by
  rw [particleClosureUnion_def]
  exact isCompact_iUnion fun i ↦ isCompact_closedBall (c i) (R i)

/-- Closedness of `particleClosureUnion c R`. -/
theorem isClosed_particleClosureUnion {P : ℕ} (c : Fin P → EuclideanSpace ℝ (Fin 2))
    (R : Fin P → ℝ) : IsClosed (particleClosureUnion c R) :=
  (isCompact_particleClosureUnion c R).isClosed

/-- Exterior fluid domain $\mathbb{R}^2 \setminus \overline{\Omega}$ outside the union of $P$
closed circular particles. -/
def fluidDomain {P : ℕ} (c : Fin P → EuclideanSpace ℝ (Fin 2)) (R : Fin P → ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  (particleClosureUnion c R)ᶜ

/-- Definitional unfolding of `fluidDomain`. -/
theorem fluidDomain_def {P : ℕ} (c : Fin P → EuclideanSpace ℝ (Fin 2)) (R : Fin P → ℝ) :
    fluidDomain c R = (particleClosureUnion c R)ᶜ := by
  rw [fluidDomain]

@[simp, grind =]
theorem mem_fluidDomain {P : ℕ} {c : Fin P → EuclideanSpace ℝ (Fin 2)} {R : Fin P → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ fluidDomain c R ↔ ∀ i, R i < ‖x - c i‖ := by
  simp [fluidDomain_def, dist_eq_norm]

/-- Openness of the exterior fluid domain `fluidDomain c R`. -/
theorem isOpen_fluidDomain {P : ℕ} (c : Fin P → EuclideanSpace ℝ (Fin 2)) (R : Fin P → ℝ) :
    IsOpen (fluidDomain c R) := by
  rw [fluidDomain_def]
  exact (isClosed_particleClosureUnion c R).isOpen_compl

/-- Hydrodynamic force $f^{(i)} = \int_0^{2\pi} R^{(i)} \sigma(c^{(i)} + R^{(i)} e_\theta) e_\theta
\, d\theta$ exerted on disk $i$ across its circular boundary with outward unit normal $e_\theta$. -/
def diskHydrodynamicForce {P : ℕ} (μ : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2) → ℝ)
    (c : Fin P → EuclideanSpace ℝ (Fin 2)) (R : Fin P → ℝ) (i : Fin P) :
    EuclideanSpace ℝ (Fin 2) :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi),
    R i • cauchyStress μ u p (c i + R i • planarPolarVec θ) (planarPolarVec θ)

/-- Definitional unfolding of `diskHydrodynamicForce`. -/
theorem diskHydrodynamicForce_def {P : ℕ} (μ : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2) → ℝ)
    (c : Fin P → EuclideanSpace ℝ (Fin 2)) (R : Fin P → ℝ) (i : Fin P) :
    diskHydrodynamicForce μ u p c R i =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        R i • cauchyStress μ u p (c i + R i • planarPolarVec θ) (planarPolarVec θ) := by
  rw [diskHydrodynamicForce]

/-- Hydrodynamic torque $t^{(i)} = \int_0^{2\pi} R^{(i)} \langle (R^{(i)} e_\theta)^\perp,
\sigma(c^{(i)} + R^{(i)} e_\theta) e_\theta \rangle \, d\theta$ exerted on disk $i$. -/
def diskHydrodynamicTorque {P : ℕ} (μ : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2) → ℝ)
    (c : Fin P → EuclideanSpace ℝ (Fin 2)) (R : Fin P → ℝ) (i : Fin P) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi),
    R i * ⟪planarPerp (R i • planarPolarVec θ),
      cauchyStress μ u p (c i + R i • planarPolarVec θ) (planarPolarVec θ)⟫_ℝ

/-- Definitional unfolding of `diskHydrodynamicTorque`. -/
theorem diskHydrodynamicTorque_def {P : ℕ} (μ : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2) → ℝ)
    (c : Fin P → EuclideanSpace ℝ (Fin 2)) (R : Fin P → ℝ) (i : Fin P) :
    diskHydrodynamicTorque μ u p c R i =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        R i * ⟪planarPerp (R i • planarPolarVec θ),
          cauchyStress μ u p (c i + R i • planarPolarVec θ) (planarPolarVec θ)⟫_ℝ := by
  rw [diskHydrodynamicTorque]

private lemma planarStokesletVel_sub_log_isBigO (μ : ℝ) (F_tot : Vec2) :
    (fun x : Vec2 ↦ planarStokesletVel μ F_tot x -
        ((4 * Real.pi * μ)⁻¹ * (-Real.log ‖x‖)) • F_tot) =O[Filter.cocompact Vec2]
      (fun _ : Vec2 ↦ (1 : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound (|(4 * Real.pi * μ)⁻¹| * ‖F_tot‖) ?_
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop 0] with x hx
  have hdiff : planarStokesletVel μ F_tot x -
      ((4 * Real.pi * μ)⁻¹ * (-Real.log ‖x‖)) • F_tot =
      (4 * Real.pi * μ)⁻¹ • ((‖x‖ ^ (-2 : ℝ) * ⟪x, F_tot⟫_ℝ) • x) := by
    rw [planarStokesletVel_def, smul_add, smul_smul, add_sub_cancel_left]
  rw [hdiff, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos hx (-2 : ℝ)), Real.rpow_neg hx.le, Real.rpow_two,
    Real.norm_of_nonneg zero_le_one, mul_one]
  have hle : (‖x‖ ^ 2)⁻¹ * |⟪x, F_tot⟫_ℝ| * ‖x‖ ≤ ‖F_tot‖ := by
    calc (‖x‖ ^ 2)⁻¹ * |⟪x, F_tot⟫_ℝ| * ‖x‖
        ≤ (‖x‖ ^ 2)⁻¹ * (‖x‖ * ‖F_tot‖) * ‖x‖ := by
          gcongr; exact abs_real_inner_le_norm x F_tot
      _ = ‖F_tot‖ := by field_simp [hx.ne']
  exact mul_le_mul_of_nonneg_left hle (abs_nonneg _)

/-- **Far-field $\mathcal{O}(1)$ equivalence.** Subtracting the isotropic logarithmic term
$\frac{-\log \|x\|}{4\pi\mu} F_{\mathrm{tot}}$ from $u(x)$ is $\mathcal{O}(1)$ as
$\|x\| \to \infty$ if and only if subtracting the full planar Stokeslet
$\mathcal{U}^{\mathrm{St}}_{2, \mu}(F_{\mathrm{tot}})(x)$ is $\mathcal{O}(1)$ as
$\|x\| \to \infty$. -/
theorem isBigO_sub_log_iff_planarStokesletVel (μ : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (F_tot : EuclideanSpace ℝ (Fin 2)) :
    ((fun x ↦ u x - ((4 * Real.pi * μ)⁻¹ * (-Real.log ‖x‖)) • F_tot)
        =O[Filter.cocompact (EuclideanSpace ℝ (Fin 2))]
      (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ))) ↔
    ((fun x ↦ u x - planarStokesletVel μ F_tot x)
        =O[Filter.cocompact (EuclideanSpace ℝ (Fin 2))]
      (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ))) := by
  have hbd := planarStokesletVel_sub_log_isBigO μ F_tot
  exact ⟨fun h ↦ (h.sub hbd).congr' (Eventually.of_forall fun _ ↦ by dsimp only; abel)
      EventuallyEq.rfl,
    fun h ↦ (h.add hbd).congr' (Eventually.of_forall fun _ ↦ by dsimp only; abel)
      EventuallyEq.rfl⟩

private lemma tendsto_ray_cocompact :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) • planarPolarVec 0) atTop (Filter.cocompact Vec2) := by
  rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
  have hlin : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))
  refine hlin.congr fun n ↦ ?_
  have hpos : 0 < (n : ℝ) + 1 := by positivity
  rw [norm_smul, norm_planarPolarVec, mul_one, Real.norm_of_nonneg hpos.le]

/-- **Uniqueness of total force from $\mathcal{O}(1)$ Stokeslet asymptotics.** If $\mu > 0$ and
$u(x) - \mathcal{U}^{\mathrm{St}}_{2, \mu}(F_k)(x) = \mathcal{O}(1)$ as $\|x\| \to \infty$ for
$k = 1, 2$, then $F_1 = F_2$. -/
theorem eq_of_isBigO_sub_planarStokesletVel {μ : ℝ} (hμ : 0 < μ)
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {F₁ F₂ : EuclideanSpace ℝ (Fin 2)}
    (h₁ : (fun x ↦ u x - planarStokesletVel μ F₁ x)
      =O[Filter.cocompact (EuclideanSpace ℝ (Fin 2))] (fun _ ↦ (1 : ℝ)))
    (h₂ : (fun x ↦ u x - planarStokesletVel μ F₂ x)
      =O[Filter.cocompact (EuclideanSpace ℝ (Fin 2))] (fun _ ↦ (1 : ℝ))) :
    F₁ = F₂ := by
  by_contra hne
  have hdiff : (fun x ↦ planarStokesletVel μ (F₁ - F₂) x)
      =O[Filter.cocompact Vec2] (fun _ ↦ (1 : ℝ)) := by
    refine (h₂.sub h₁).congr' (Eventually.of_forall fun x ↦ ?_) EventuallyEq.rfl
    dsimp only
    have hexp : F₁ - F₂ = F₁ + -F₂ := sub_eq_add_neg F₁ F₂
    have hneg : planarStokesletVel μ (-F₂) x = -planarStokesletVel μ F₂ x := by
      simpa using planarStokesletVel_smul_force μ (-1 : ℝ) F₂ x
    rw [sub_sub_sub_cancel_left, hexp, planarStokesletVel_add_force, hneg, ← sub_eq_add_neg]
  obtain ⟨C, hC⟩ := hdiff.bound
  have htop := (tendsto_norm_planarStokesletVel_cocompact_atTop hμ
    (sub_ne_zero.mpr hne)).eventually_gt_atTop (max C 0 + 1)
  obtain ⟨n, hn₁, hn₂⟩ := (tendsto_ray_cocompact.eventually (hC.and htop)).exists
  simp only [Real.norm_of_nonneg zero_le_one, mul_one] at hn₁ hn₂
  linarith [le_max_left C 0]

/-- **Uniqueness of $(F_{\mathrm{tot}}, w)$ in the planar Stokeslet far-field expansion.** If
$\mu > 0$ and $u(x) = \mathcal{U}^{\mathrm{St}}_{2, \mu}(F_k)(x) + w_k + o(1)$ as
$\|x\| \to \infty$ for $k = 1, 2$, then $F_1 = F_2$ and $w_1 = w_2$. -/
theorem unique_farField_planarStokesletVel {μ : ℝ} (hμ : 0 < μ)
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {F₁ F₂ w₁ w₂ : EuclideanSpace ℝ (Fin 2)}
    (h₁ : (fun x ↦ u x - (planarStokesletVel μ F₁ x + w₁))
      =o[Filter.cocompact (EuclideanSpace ℝ (Fin 2))] (fun _ ↦ (1 : ℝ)))
    (h₂ : (fun x ↦ u x - (planarStokesletVel μ F₂ x + w₂))
      =o[Filter.cocompact (EuclideanSpace ℝ (Fin 2))] (fun _ ↦ (1 : ℝ))) :
    F₁ = F₂ ∧ w₁ = w₂ := by
  have hb₁ : (fun x ↦ u x - planarStokesletVel μ F₁ x)
      =O[Filter.cocompact Vec2] (fun _ ↦ (1 : ℝ)) :=
    (h₁.isBigO.add (Asymptotics.isBigO_const_const w₁ one_ne_zero (Filter.cocompact Vec2))).congr'
      (Eventually.of_forall fun _ ↦ by dsimp only; abel) EventuallyEq.rfl
  have hb₂ : (fun x ↦ u x - planarStokesletVel μ F₂ x)
      =O[Filter.cocompact Vec2] (fun _ ↦ (1 : ℝ)) :=
    (h₂.isBigO.add (Asymptotics.isBigO_const_const w₂ one_ne_zero (Filter.cocompact Vec2))).congr'
      (Eventually.of_forall fun _ ↦ by dsimp only; abel) EventuallyEq.rfl
  have hF : F₁ = F₂ := eq_of_isBigO_sub_planarStokesletVel hμ hb₁ hb₂
  refine ⟨hF, ?_⟩
  subst hF
  have hw_little : (fun _ : Vec2 ↦ w₁ - w₂) =o[Filter.cocompact Vec2] (fun _ ↦ (1 : ℝ)) :=
    (h₂.sub h₁).congr' (Eventually.of_forall fun _ ↦ by dsimp only; abel) EventuallyEq.rfl
  have htend : Tendsto (fun _ : ℕ ↦ w₁ - w₂) atTop (𝓝 0) :=
    ((Asymptotics.isLittleO_one_iff ℝ).mp hw_little).comp tendsto_ray_cocompact
  exact sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds htend)

/-- Fundamental integral $\int_0^{2\pi} \langle e_\theta, F \rangle e_\theta \, d\theta = \pi F$
of the rank-one radial projection over the unit circle. -/
theorem integral_zero_two_pi_inner_planarPolarVec_smul (F : EuclideanSpace ℝ (Fin 2)) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), ⟪planarPolarVec θ, F⟫_ℝ • planarPolarVec θ) =
      Real.pi • F := by
  have hint : IntervalIntegrable
      (fun θ : ℝ ↦ ⟪planarPolarVec θ, F⟫_ℝ • planarPolarVec θ) volume 0 (2 * Real.pi) :=
    ((Continuous.inner (𝕜 := ℝ) continuous_planarPolarVec continuous_const).smul
      continuous_planarPolarVec).intervalIntegrable _ _
  have hsin4 : Real.sin (2 * (2 * Real.pi)) = 0 := by
    rw [show 2 * (2 * Real.pi) = 0 + 2 * Real.pi + 2 * Real.pi by ring,
      Real.sin_add_two_pi, Real.sin_add_two_pi, Real.sin_zero]
  have hcos_sq : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ 2 = Real.pi := by
    have hd : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun t ↦ t / 2 + Real.sin (2 * t) / 4) (Real.cos θ ^ 2) θ := fun θ _ ↦ by
      refine (((hasDerivAt_id θ).div_const 2).add (((Real.hasDerivAt_sin (2 * θ)).comp θ
        ((hasDerivAt_id θ).const_mul 2)).div_const 4)).congr_deriv ?_
      rw [Real.cos_two_mul]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_cos.pow 2).intervalIntegrable _ _), hsin4, mul_zero, Real.sin_zero]
    ring
  have hsin_sq : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin θ ^ 2 = Real.pi := by
    have hd : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun t ↦ t / 2 - Real.sin (2 * t) / 4) (Real.sin θ ^ 2) θ := fun θ _ ↦ by
      refine (((hasDerivAt_id θ).div_const 2).sub (((Real.hasDerivAt_sin (2 * θ)).comp θ
        ((hasDerivAt_id θ).const_mul 2)).div_const 4)).congr_deriv ?_
      rw [Real.cos_two_mul, Real.sin_sq]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_sin.pow 2).intervalIntegrable _ _), hsin4, mul_zero, Real.sin_zero]
    ring
  have hsc : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin θ * Real.cos θ = 0 := by
    have hd : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun t ↦ Real.sin t ^ 2 / 2) (Real.sin θ * Real.cos θ) θ := fun θ _ ↦
      ((((hasDerivAt_pow 2 (Real.sin θ)).comp θ
        (Real.hasDerivAt_sin θ)).div_const 2).congr_deriv (by ring))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_sin.mul Real.continuous_cos).intervalIntegrable _ _)]
    simp
  ext a
  have hproj := (EuclideanSpace.proj (𝕜 := ℝ) a).intervalIntegral_comp_comm hint
  change (EuclideanSpace.proj (𝕜 := ℝ) a)
    (∫ θ in (0 : ℝ)..(2 * Real.pi), ⟪planarPolarVec θ, F⟫_ℝ • planarPolarVec θ) = Real.pi * F a
  rw [← hproj]
  have hin : ∀ θ : ℝ, ⟪planarPolarVec θ, F⟫_ℝ = Real.cos θ * F 0 + Real.sin θ * F 1 := fun θ ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [planarPolarVec_apply_zero, planarPolarVec_apply_one, RCLike.inner_apply,
      conj_trivial]
    ring
  fin_cases a
  · dsimp only [Fin.zero_eta]
    simp_rw [show ∀ θ : ℝ, (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))
        (⟪planarPolarVec θ, F⟫_ℝ • planarPolarVec θ) =
        F 0 * Real.cos θ ^ 2 + F 1 * (Real.sin θ * Real.cos θ) from fun θ ↦ by
      simp only [EuclideanSpace.proj, PiLp.proj_apply, PiLp.smul_apply, planarPolarVec_apply_zero,
        smul_eq_mul, hin θ]; ring]
    rw [intervalIntegral.integral_add
      ((by fun_prop : Continuous fun x ↦ F 0 * Real.cos x ^ 2).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun x ↦ F 1 * (Real.sin x * Real.cos x)).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hcos_sq, hsc]
    ring
  · dsimp only [Fin.mk_one]
    simp_rw [show ∀ θ : ℝ, (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
        (⟪planarPolarVec θ, F⟫_ℝ • planarPolarVec θ) =
        F 0 * (Real.sin θ * Real.cos θ) + F 1 * Real.sin θ ^ 2 from fun θ ↦ by
      simp only [EuclideanSpace.proj, PiLp.proj_apply, PiLp.smul_apply, planarPolarVec_apply_one,
        smul_eq_mul, hin θ]; ring]
    rw [intervalIntegral.integral_add
      ((by fun_prop : Continuous fun x ↦ F 0 * (Real.sin x * Real.cos x)).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun x ↦ F 1 * Real.sin x ^ 2).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hsc, hsin_sq]
    ring

/-- **Circular average of the planar Stokeslet.** For $r > 0$, the circular mean of
`planarStokesletVel μ F` over the circle $\|x\| = r$ equals
$\frac{1}{4\pi\mu}(-\log r + \frac{1}{2}) F$. -/
theorem circleAvg_planarStokesletVel (μ : ℝ) {r : ℝ} (hr : 0 < r)
    (F : EuclideanSpace ℝ (Fin 2)) :
    (2 * Real.pi)⁻¹ •
      (∫ θ in (0 : ℝ)..(2 * Real.pi), planarStokesletVel μ F (r • planarPolarVec θ)) =
      ((4 * Real.pi * μ)⁻¹ * (-Real.log r + 1 / 2)) • F := by
  have hpt : ∀ θ : ℝ, planarStokesletVel μ F (r • planarPolarVec θ) =
      (4 * Real.pi * μ)⁻¹ • ((-Real.log r) • F + ⟪planarPolarVec θ, F⟫_ℝ • planarPolarVec θ) := by
    intro θ
    rw [planarStokesletVel_def, norm_smul, norm_planarPolarVec, mul_one,
      Real.norm_of_nonneg hr.le, real_inner_smul_left, smul_smul, Real.rpow_neg hr.le,
      Real.rpow_two]
    exact congrArg ((4 * Real.pi * μ)⁻¹ • ((-Real.log r) • F + ·))
      (congrArg (· • planarPolarVec θ) (by field_simp [hr.ne']))
  simp_rw [hpt]
  have hint_proj : IntervalIntegrable
      (fun θ : ℝ ↦ ⟪planarPolarVec θ, F⟫_ℝ • planarPolarVec θ) volume 0 (2 * Real.pi) :=
    ((Continuous.inner (𝕜 := ℝ) continuous_planarPolarVec continuous_const).smul
      continuous_planarPolarVec).intervalIntegrable _ _
  rw [intervalIntegral.integral_smul,
    intervalIntegral.integral_add intervalIntegrable_const hint_proj,
    intervalIntegral.integral_const, integral_zero_two_pi_inner_planarPolarVec_smul,
    sub_zero, smul_add, smul_smul, smul_smul, smul_smul, ← add_smul, smul_smul]
  refine congrArg (· • F) ?_
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]

private lemma neg_log_add_half_eq_zero_iff {r : ℝ} (hr : 0 < r) :
    -Real.log r + 1 / 2 = 0 ↔ r = Real.sqrt (Real.exp 1) := by
  have hsqrt_pos : 0 < Real.sqrt (Real.exp 1) := Real.sqrt_pos.mpr (Real.exp_pos 1)
  have hlog_sqrt : Real.log (Real.sqrt (Real.exp 1)) = 1 / 2 := by
    rw [Real.log_sqrt (Real.exp_pos 1).le, Real.log_exp]
  exact ⟨fun h ↦ Real.log_injOn_pos hr hsqrt_pos (by linarith), fun h ↦ by subst h; linarith⟩

/-- **Single-disk Stokeslet circular-mean resonance at $r = \sqrt{e}$.** For $\mu > 0$, $r > 0$,
and $F \ne 0$, the circular average of `planarStokesletVel μ F` over $\|x\| = r$ vanishes if and
only if $r = \sqrt{e}$. -/
theorem circleAvg_planarStokesletVel_eq_zero_iff {μ r : ℝ} (hμ : 0 < μ) (hr : 0 < r)
    {F : EuclideanSpace ℝ (Fin 2)} (hF : F ≠ 0) :
    (2 * Real.pi)⁻¹ •
      (∫ θ in (0 : ℝ)..(2 * Real.pi), planarStokesletVel μ F (r • planarPolarVec θ)) = 0 ↔
      r = Real.sqrt (Real.exp 1) := by
  have hcoef_ne : (4 * Real.pi * μ)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
  rw [circleAvg_planarStokesletVel μ hr F, smul_eq_zero, or_iff_left hF, mul_eq_zero,
    or_iff_right hcoef_ne, neg_log_add_half_eq_zero_iff hr]

/-- Single-disk Stokeslet-plus-dipole velocity field
$u_{\mu, r, F}(x) = \mathcal{U}^{\mathrm{St}}_{2, \mu}(F)(x) + \frac{r^2}{8\pi\mu}
(\|x\|^{-2} F - 2 \|x\|^{-4} \langle x, F \rangle x)$ on `EuclideanSpace ℝ (Fin 2)`, realizing a
constant boundary trace on $\|x\| = r$ with zero translational remainder $w = 0$ at infinity. -/
def singleDiskResonantVel (μ r : ℝ) (F x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  planarStokesletVel μ F x +
    (r ^ 2 / (8 * Real.pi * μ)) •
      (‖x‖ ^ (-2 : ℝ) • F - (2 * ‖x‖ ^ (-4 : ℝ) * ⟪x, F⟫_ℝ) • x)

/-- Definitional unfolding of `singleDiskResonantVel`. -/
theorem singleDiskResonantVel_def (μ r : ℝ) (F x : EuclideanSpace ℝ (Fin 2)) :
    singleDiskResonantVel μ r F x =
      planarStokesletVel μ F x +
        (r ^ 2 / (8 * Real.pi * μ)) •
          (‖x‖ ^ (-2 : ℝ) • F - (2 * ‖x‖ ^ (-4 : ℝ) * ⟪x, F⟫_ℝ) • x) := by
  rw [singleDiskResonantVel]

@[simp, grind =]
theorem singleDiskResonantVel_zero_right (μ r : ℝ) (F : EuclideanSpace ℝ (Fin 2)) :
    singleDiskResonantVel μ r F 0 = 0 := by
  simp [singleDiskResonantVel_def]

/-- Pressure field $p_F(x) = \mathcal{P}^{\mathrm{St}}_2(F)(x)$ paired with
`singleDiskResonantVel`. -/
def singleDiskResonantPress (F x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  stokesletPress 2 F x

/-- Definitional unfolding of `singleDiskResonantPress`. -/
theorem singleDiskResonantPress_def (F x : EuclideanSpace ℝ (Fin 2)) :
    singleDiskResonantPress F x = stokesletPress 2 F x := by
  rw [singleDiskResonantPress]

@[simp, grind =]
theorem singleDiskResonantPress_zero_right (F : EuclideanSpace ℝ (Fin 2)) :
    singleDiskResonantPress F 0 = 0 := by
  simp [singleDiskResonantPress_def]

/-- **Classical homogeneous Stokes PDE satisfaction for `(singleDiskResonantVel,
singleDiskResonantPress)`.** For $\mu > 0$, any radius parameter $r \in \mathbb{R}$, and any force
$F \in \mathbb{R}^2$, the Stokeslet-plus-dipole pair solves the homogeneous classical Stokes
system on $\mathbb{R}^2 \setminus \{0\}$. -/
theorem isHomogeneousStokesOn_singleDiskResonant {μ : ℝ} (hμ : 0 < μ) (r : ℝ)
    (F : EuclideanSpace ℝ (Fin 2)) :
    IsHomogeneousStokesOn ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 2))) μ
      (singleDiskResonantVel μ r F) (singleDiskResonantPress F) := by
  let Ω : Set Vec2 := {0}ᶜ
  let φ : Vec2 → ℝ := fun y ↦ 1 * (‖y‖ ^ (-2 : ℝ) * ⟪y, F⟫_ℝ)
  have hhar : HarmonicOnNhd φ Ω := fun x hx ↦ by
    have hφ_eq : φ = fun y ↦ ⟪F, y⟫_ℝ * ‖y‖ ^ (-2 : ℝ) :=
      funext fun y ↦ by simp [φ, mul_comm, real_inner_comm]
    rw [hφ_eq]
    simpa [finrank_euclideanSpace, Fintype.card_fin] using
      TauCeti.harmonicAt_inner_mul_norm_rpow_neg_finrank F (mem_compl_singleton_iff.mp hx)
  have hgrad : ∀ x ∈ Ω,
      ∇ φ x = ‖x‖ ^ (-2 : ℝ) • F - (2 * ‖x‖ ^ (-4 : ℝ) * ⟪x, F⟫_ℝ) • x := fun x hx ↦ by
    rw [(hasGradientAt_dipole (-2 : ℝ) 1 F (mem_compl_singleton_iff.mp hx)).gradient, one_smul,
      show (-2 : ℝ) - 2 = -4 by norm_num, sub_eq_add_neg, ← neg_smul]
    congr 2; ring
  have hst := isHomogeneousStokesOn_iff.mp (isHomogeneousStokesOn_planarStokesletVel hμ F)
  have hdip := (isHomogeneousStokesOn_iff.mp
    (isHomogeneousStokesOn_gradient_of_harmonicOnNhd μ hhar)).smul isOpen_compl_singleton
    (r ^ 2 / (8 * Real.pi * μ))
  have hsum := hst.add isOpen_compl_singleton hdip
  simp only [smul_zero, add_zero] at hsum
  have heq_u : Set.EqOn (planarStokesletVel μ F + (r ^ 2 / (8 * Real.pi * μ)) • ∇ φ)
      (singleDiskResonantVel μ r F) Ω := fun x hx ↦ by
    simp [singleDiskResonantVel_def, hgrad x hx]
  have hp_eq : singleDiskResonantPress F = stokesletPress 2 F :=
    funext (singleDiskResonantPress_def F)
  rw [isHomogeneousStokesOn_iff, isClassicalStokesSolutionOn_iff, hp_eq]
  refine ⟨hsum.contDiffOn_vel.congr heq_u.symm, hsum.differentiableOn_press, fun x hx ↦ ?_,
    fun x hx ↦ ?_⟩
  · have hev := Filter.eventuallyEq_of_mem (isOpen_compl_singleton.mem_nhds hx) heq_u.symm
    rw [pointwiseDiv_apply, hev.fderiv_eq, ← pointwiseDiv_apply, hsum.pointwiseDiv_eq_zero hx]
  · have hev := Filter.eventuallyEq_of_mem (isOpen_compl_singleton.mem_nhds hx) heq_u.symm
    rw [stokesResidual_def, (laplacian_congr_nhds hev).eq_of_nhds, ← stokesResidual_def,
      hsum.stokesResidual_eq hx]

/-- **Zero far-field constant $w = 0$ for `singleDiskResonantVel`.** As $\|x\| \to \infty$,
`singleDiskResonantVel μ r F x - planarStokesletVel μ F x` is $o(1)$. -/
theorem isLittleO_singleDiskResonantVel_sub_planarStokesletVel (μ r : ℝ)
    (F : EuclideanSpace ℝ (Fin 2)) :
    (fun x ↦ singleDiskResonantVel μ r F x - planarStokesletVel μ F x)
      =o[Filter.cocompact (EuclideanSpace ℝ (Fin 2))]
      (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) := by
  rw [Asymptotics.isLittleO_one_iff]
  have hmaj : Tendsto (fun x : Vec2 ↦ (|r ^ 2 / (8 * Real.pi * μ)| * (3 * ‖F‖)) * (‖x‖ ^ 2)⁻¹)
      (Filter.cocompact Vec2) (𝓝 0) := by
    have hsq : Tendsto (fun x : Vec2 ↦ ‖x‖ ^ 2) (Filter.cocompact Vec2) atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_norm_cocompact_atTop
    simpa using (tendsto_inv_atTop_zero.comp hsq).const_mul
      (|r ^ 2 / (8 * Real.pi * μ)| * (3 * ‖F‖))
  refine squeeze_zero_norm' ?_ hmaj
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop 0] with x hx
  rw [singleDiskResonantVel_def, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    Real.rpow_neg hx.le, Real.rpow_two, Real.rpow_neg hx.le, Real.rpow_ofNat]
  have h1 : ‖(‖x‖ ^ 2)⁻¹ • F‖ = (‖x‖ ^ 2)⁻¹ * ‖F‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have h2 : ‖(2 * (‖x‖ ^ 4)⁻¹ * ⟪x, F⟫_ℝ) • x‖ ≤ 2 * (‖x‖ ^ 2)⁻¹ * ‖F‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos two_pos,
      abs_of_pos (inv_pos.mpr (pow_pos hx 4))]
    calc 2 * (‖x‖ ^ 4)⁻¹ * |⟪x, F⟫_ℝ| * ‖x‖
        ≤ 2 * (‖x‖ ^ 4)⁻¹ * (‖x‖ * ‖F‖) * ‖x‖ := by gcongr; exact abs_real_inner_le_norm x F
      _ = 2 * (‖x‖ ^ 2)⁻¹ * ‖F‖ := by field_simp [hx.ne']
  exact (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add h1.le h2))
    (abs_nonneg _)).trans_eq (by ring)

/-- **Constant boundary trace on $\|x\| = r$.** For $\mu \ne 0$ and $r > 0$, at every boundary
point $x \in \mathbb{R}^2$ with $\|x\| = r$, `singleDiskResonantVel μ r F x` equals the constant
translational velocity $\frac{1}{4\pi\mu}(-\log r + \frac{1}{2}) F$. -/
theorem singleDiskResonantVel_of_norm_eq {μ r : ℝ} (hμ : μ ≠ 0) (hr : 0 < r)
    (F : EuclideanSpace ℝ (Fin 2)) {x : EuclideanSpace ℝ (Fin 2)} (hx : ‖x‖ = r) :
    singleDiskResonantVel μ r F x =
      ((4 * Real.pi * μ)⁻¹ * (-Real.log r + 1 / 2)) • F := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [singleDiskResonantVel_def, planarStokesletVel_def, hx, Real.rpow_neg hr.le, Real.rpow_two,
    Real.rpow_neg hr.le, Real.rpow_ofNat]
  ext a
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp [hμ, hpi, hr.ne']
  ring

/-- **Resonant nullspace at radius $r = \sqrt{e}$.** For $\mu > 0$ and any nonzero force
$F \in \mathbb{R}^2 \setminus \{0\}$, `singleDiskResonantVel μ (Real.sqrt (Real.exp 1)) F` is an
exterior classical homogeneous Stokes velocity field on $\{x : \|x\| > \sqrt{e}\}$ that vanishes
identically on the boundary $\|x\| = \sqrt{e}$, has $w = 0$ in its far-field Stokeslet expansion,
and does not vanish in the exterior domain. -/
theorem singleDiskResonantVel_sqrt_exp_one_eq_zero {μ : ℝ} (hμ : 0 < μ)
    {F : EuclideanSpace ℝ (Fin 2)} (hF : F ≠ 0) :
    let r₀ := Real.sqrt (Real.exp 1)
    IsHomogeneousStokesOn {x : EuclideanSpace ℝ (Fin 2) | r₀ < ‖x‖} μ
      (singleDiskResonantVel μ r₀ F) (singleDiskResonantPress F) ∧
    (∀ x : EuclideanSpace ℝ (Fin 2), ‖x‖ = r₀ → singleDiskResonantVel μ r₀ F x = 0) ∧
    ((fun x ↦ singleDiskResonantVel μ r₀ F x - planarStokesletVel μ F x)
      =o[Filter.cocompact (EuclideanSpace ℝ (Fin 2))] (fun _ ↦ (1 : ℝ))) ∧
    (∃ x : EuclideanSpace ℝ (Fin 2), r₀ < ‖x‖ ∧ singleDiskResonantVel μ r₀ F x ≠ 0) := by
  intro r₀
  have hr₀_pos : 0 < r₀ := Real.sqrt_pos.mpr (Real.exp_pos 1)
  have hsub : {x : Vec2 | r₀ < ‖x‖} ⊆ {0}ᶜ := fun x hx hx0 ↦ by
    have hlt : r₀ < ‖x‖ := hx
    rw [mem_singleton_iff.mp hx0, norm_zero] at hlt; linarith
  refine ⟨(isHomogeneousStokesOn_singleDiskResonant hμ r₀ F).mono hsub, fun x hx ↦ ?_,
    isLittleO_singleDiskResonantVel_sub_planarStokesletVel μ r₀ F, ?_⟩
  · rw [singleDiskResonantVel_of_norm_eq hμ.ne' hr₀_pos F hx,
      (neg_log_add_half_eq_zero_iff hr₀_pos).mpr rfl, mul_zero, zero_smul]
  · have hn0 : ‖(0 : Vec2)‖ < 1 := by simp
    have hrem := (((Asymptotics.isLittleO_one_iff ℝ).mp
      (isLittleO_singleDiskResonantVel_sub_planarStokesletVel μ r₀ F)).norm).eventually
      (Iio_mem_nhds hn0)
    have hblow := (tendsto_norm_planarStokesletVel_cocompact_atTop hμ hF).eventually_gt_atTop 2
    have hgt := (tendsto_norm_cocompact_atTop (E := Vec2)).eventually_gt_atTop r₀
    obtain ⟨n, ⟨hn_rem, hn_blow⟩, hn_gt⟩ :=
      (tendsto_ray_cocompact.eventually ((hrem.and hblow).and hgt)).exists
    refine ⟨((n : ℝ) + 1) • planarPolarVec 0, hn_gt, fun hz ↦ ?_⟩
    simp only [hz, zero_sub, norm_neg] at hn_rem hn_blow
    linarith

/-- **Non-resonant single-disk Dirichlet solvability for $r \ne \sqrt{e}$.** For $\mu > 0$,
$r > 0$ with $r \ne \sqrt{e}$, and any prescribed constant translational velocity
$v \in \mathbb{R}^2$, setting $F = \frac{4\pi\mu}{1/2 - \log r} v$ yields an explicit classical
homogeneous Stokes flow `(singleDiskResonantVel μ r F, singleDiskResonantPress F)` on
$\{x : \|x\| > r\}$ with boundary value $v$ on $\|x\| = r$ and $w = 0$ at infinity. -/
theorem exists_singleDisk_dirichlet_zero_farField_of_ne_sqrt_exp {μ r : ℝ} (hμ : 0 < μ)
    (hr : 0 < r) (hr_ne : r ≠ Real.sqrt (Real.exp 1)) (v : EuclideanSpace ℝ (Fin 2)) :
    ∃ F : EuclideanSpace ℝ (Fin 2),
      IsHomogeneousStokesOn {x : EuclideanSpace ℝ (Fin 2) | r < ‖x‖} μ
        (singleDiskResonantVel μ r F) (singleDiskResonantPress F) ∧
      (∀ x : EuclideanSpace ℝ (Fin 2), ‖x‖ = r → singleDiskResonantVel μ r F x = v) ∧
      ((fun x ↦ singleDiskResonantVel μ r F x - planarStokesletVel μ F x)
        =o[Filter.cocompact (EuclideanSpace ℝ (Fin 2))] (fun _ ↦ (1 : ℝ))) := by
  have hden : -Real.log r + 1 / 2 ≠ 0 := mt (neg_log_add_half_eq_zero_iff hr).mp hr_ne
  let F : Vec2 := (4 * Real.pi * μ / (-Real.log r + 1 / 2)) • v
  have hsub : {x : Vec2 | r < ‖x‖} ⊆ {0}ᶜ := fun x hx hx0 ↦ by
    have hlt : r < ‖x‖ := hx
    rw [mem_singleton_iff.mp hx0, norm_zero] at hlt; linarith
  refine ⟨F, (isHomogeneousStokesOn_singleDiskResonant hμ r F).mono hsub, fun x hx ↦ ?_,
    isLittleO_singleDiskResonantVel_sub_planarStokesletVel μ r F⟩
  rw [singleDiskResonantVel_of_norm_eq hμ.ne' hr F hx]
  dsimp [F]
  rw [smul_smul]
  have h4μ : 4 * Real.pi * μ ≠ 0 := by positivity
  have h1 : (4 * Real.pi * μ)⁻¹ * (-Real.log r + 1 / 2) *
      (4 * Real.pi * μ / (-Real.log r + 1 / 2)) = 1 := by
    rw [mul_comm (4 * Real.pi * μ)⁻¹, mul_assoc, inv_mul_eq_div, div_div_cancel_left₀ h4μ,
      mul_inv_cancel₀ hden]
  rw [h1, one_smul]

end DiskSuspensionAndResonance

/-! ### Stacked $2N \times 3$ planar rigid-body matrix -/

section RigidBodyMatrix

/-- Stacked $2N \times 3$ planar rigid-body matrix whose $j$-th $2 \times 3$ block is
$\begin{bmatrix} I_2 & (\mathrm{pts}_j - c)^\perp \end{bmatrix}$, mapping rigid-body velocity
coordinates $(v_0, v_1, \mathrm{rot}) \in \mathbb{R}^3$ to boundary velocities at `pts` and (via
its transpose) stacked source strengths to net force and torque coordinates around `c`. -/
def rigidBodyMatrix {N : ℕ} (pts : Fin N → EuclideanSpace ℝ (Fin 2))
    (c : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin N × Fin 2) (Fin 3) ℝ :=
  Matrix.of fun ja ↦
    ![if ja.2 = 0 then 1 else 0, if ja.2 = 1 then 1 else 0, planarPerp (pts ja.1 - c) ja.2]

/-- Definitional unfolding of `rigidBodyMatrix`. -/
theorem rigidBodyMatrix_def {N : ℕ} (pts : Fin N → EuclideanSpace ℝ (Fin 2))
    (c : EuclideanSpace ℝ (Fin 2)) :
    rigidBodyMatrix pts c = Matrix.of fun ja ↦
      ![if ja.2 = 0 then 1 else 0, if ja.2 = 1 then 1 else 0, planarPerp (pts ja.1 - c) ja.2] := by
  rw [rigidBodyMatrix]

@[simp, grind =]
theorem rigidBodyMatrix_apply_zero {N : ℕ} (pts : Fin N → EuclideanSpace ℝ (Fin 2))
    (c : EuclideanSpace ℝ (Fin 2)) (j : Fin N) (a : Fin 2) :
    rigidBodyMatrix pts c (j, a) 0 = if a = 0 then 1 else 0 := by
  rw [rigidBodyMatrix_def]; simp

@[simp, grind =]
theorem rigidBodyMatrix_apply_one {N : ℕ} (pts : Fin N → EuclideanSpace ℝ (Fin 2))
    (c : EuclideanSpace ℝ (Fin 2)) (j : Fin N) (a : Fin 2) :
    rigidBodyMatrix pts c (j, a) 1 = if a = 1 then 1 else 0 := by
  rw [rigidBodyMatrix_def]; simp

@[simp, grind =]
theorem rigidBodyMatrix_apply_two {N : ℕ} (pts : Fin N → EuclideanSpace ℝ (Fin 2))
    (c : EuclideanSpace ℝ (Fin 2)) (j : Fin N) (a : Fin 2) :
    rigidBodyMatrix pts c (j, a) 2 = planarPerp (pts j - c) a := by
  rw [rigidBodyMatrix_def]; simp

/-- **Forward rigid-body velocity action.** Multiplying `rigidBodyMatrix pts c` by
$![v_0, v_1, \mathrm{rot}]$ evaluates `rigidBodyBoundaryVel v c rot (pts j)` at every node $j$ and
coordinate $a \in \{0, 1\}$. -/
@[simp, grind =]
theorem rigidBodyMatrix_mulVec {N : ℕ} (pts : Fin N → EuclideanSpace ℝ (Fin 2))
    (c v : EuclideanSpace ℝ (Fin 2)) (rot : ℝ) (j : Fin N) (a : Fin 2) :
    (rigidBodyMatrix pts c *ᵥ ![v 0, v 1, rot]) (j, a) =
      rigidBodyBoundaryVel v c rot (pts j) a := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three, rigidBodyBoundaryVel_def]
  fin_cases a <;> simp [mul_comm]

/-- **Transpose source-summation action.** Multiplying `(rigidBodyMatrix pts c)ᵀ` by a stacked
vector $\lambda \in \mathbb{R}^{2N}$ computes the summed force coordinates and net torque moment
$\sum_j \langle \lambda_j, (\mathrm{pts}_j - c)^\perp \rangle$. -/
theorem rigidBodyMatrix_transpose_mulVec {N : ℕ} (pts : Fin N → EuclideanSpace ℝ (Fin 2))
    (c : EuclideanSpace ℝ (Fin 2)) (lam : Fin N × Fin 2 → ℝ) :
    (rigidBodyMatrix pts c)ᵀ *ᵥ lam =
      ![∑ j : Fin N, lam (j, 0),
        ∑ j : Fin N, lam (j, 1),
        ∑ j : Fin N,
          ⟪WithLp.toLp 2 ![lam (j, 0), lam (j, 1)], planarPerp (pts j - c)⟫_ℝ] := by
  ext k
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp_rw [Fin.sum_univ_two, Matrix.transpose_apply]
  fin_cases k
  · simp
  · simp
  · change ∑ x : Fin N, (rigidBodyMatrix pts c (x, 0) 2 * lam (x, 0) +
        rigidBodyMatrix pts c (x, 1) 2 * lam (x, 1)) =
      ∑ j : Fin N, ⟪WithLp.toLp 2 ![lam (j, 0), lam (j, 1)], planarPerp (pts j - c)⟫_ℝ
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [rigidBodyMatrix_apply_two, rigidBodyMatrix_apply_two, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]

/-- Specialization of `rigidBodyMatrix_transpose_mulVec` to vector-valued source strengths
`lam : Fin N → EuclideanSpace ℝ (Fin 2)`. -/
theorem rigidBodyMatrix_transpose_mulVec_ofLp {N : ℕ}
    (pts lam : Fin N → EuclideanSpace ℝ (Fin 2)) (c : EuclideanSpace ℝ (Fin 2)) :
    (rigidBodyMatrix pts c)ᵀ *ᵥ (fun ja ↦ lam ja.1 ja.2) =
      ![(∑ j, lam j) 0, (∑ j, lam j) 1, ∑ j, ⟪lam j, planarPerp (pts j - c)⟫_ℝ] := by
  rw [rigidBodyMatrix_transpose_mulVec]
  ext k
  fin_cases k
  · simp
  · simp
  · change ∑ j : Fin N, ⟪WithLp.toLp 2 ![lam j 0, lam j 1], planarPerp (pts j - c)⟫_ℝ =
      ∑ j : Fin N, ⟪lam j, planarPerp (pts j - c)⟫_ℝ
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    ext a; fin_cases a <;> rfl

/-- Injectivity of `(rigidBodyMatrix pts c).mulVec` whenever `pts` contains at least two distinct
points. -/
theorem mulVec_rigidBodyMatrix_injective {N : ℕ} {pts : Fin N → EuclideanSpace ℝ (Fin 2)}
    (c : EuclideanSpace ℝ (Fin 2)) (hpts : ∃ j₁ j₂, pts j₁ ≠ pts j₂) :
    Function.Injective (rigidBodyMatrix pts c).mulVec := by
  obtain ⟨j₁, j₂, hj₁₂⟩ := hpts
  intro ξ₁ ξ₂ h
  let v₁ : Vec2 := WithLp.toLp 2 ![ξ₁ 0, ξ₁ 1]
  let v₂ : Vec2 := WithLp.toLp 2 ![ξ₂ 0, ξ₂ 1]
  have hξ₁ : ![v₁ 0, v₁ 1, ξ₁ 2] = ξ₁ := by ext k; fin_cases k <;> rfl
  have hξ₂ : ![v₂ 0, v₂ 1, ξ₂ 2] = ξ₂ := by ext k; fin_cases k <;> rfl
  have hpt : ∀ j : Fin N,
      rigidBodyBoundaryVel v₁ c (ξ₁ 2) (pts j) = rigidBodyBoundaryVel v₂ c (ξ₂ 2) (pts j) := by
    intro j
    ext a
    rw [← rigidBodyMatrix_mulVec, ← rigidBodyMatrix_mulVec, hξ₁, hξ₂]
    exact congrFun h (j, a)
  obtain ⟨hv, hrot⟩ := rigidBodyBoundaryVel_unique_of_ne hj₁₂ (hpt j₁) (hpt j₂)
  rw [← hξ₁, ← hξ₂, hv, hrot]

/-- **Positive-definiteness of the $3 \times 3$ rigid-body Gram matrix $K^T K$.** Whenever `pts`
contains at least two distinct nodes, `(rigidBodyMatrix pts c)ᵀ * rigidBodyMatrix pts c` is
strictly positive-definite. -/
theorem posDef_rigidBodyMatrix_gram {N : ℕ} {pts : Fin N → EuclideanSpace ℝ (Fin 2)}
    (c : EuclideanSpace ℝ (Fin 2)) (hpts : ∃ j₁ j₂, pts j₁ ≠ pts j₂) :
    ((rigidBodyMatrix pts c)ᵀ * rigidBodyMatrix pts c).PosDef := by
  have hsymm : ((rigidBodyMatrix pts c)ᵀ * rigidBodyMatrix pts c).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun ξ hξ ↦ ?_
  rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have hKξ : rigidBodyMatrix pts c *ᵥ ξ ≠ 0 := fun h0 ↦
    hξ (mulVec_rigidBodyMatrix_injective c hpts (h0.trans (Matrix.mulVec_zero _).symm))
  obtain ⟨ja, hja⟩ := Function.ne_iff.mp hKξ
  exact Finset.sum_pos' (fun i _ ↦ mul_self_nonneg _) ⟨ja, Finset.mem_univ ja, mul_self_pos.mpr hja⟩

/-- **Invertibility of $K^T K$ for $\ge 2$ distinct nodes.** -/
theorem isUnit_rigidBodyMatrix_gram {N : ℕ} {pts : Fin N → EuclideanSpace ℝ (Fin 2)}
    (c : EuclideanSpace ℝ (Fin 2)) (hpts : ∃ j₁ j₂, pts j₁ ≠ pts j₂) :
    IsUnit ((rigidBodyMatrix pts c)ᵀ * rigidBodyMatrix pts c) :=
  (posDef_rigidBodyMatrix_gram c hpts).isUnit

/-- **Strict positivity of $\det(K^T K)$ for $\ge 2$ distinct nodes.** -/
theorem det_rigidBodyMatrix_gram_pos {N : ℕ} {pts : Fin N → EuclideanSpace ℝ (Fin 2)}
    (c : EuclideanSpace ℝ (Fin 2)) (hpts : ∃ j₁ j₂, pts j₁ ≠ pts j₂) :
    0 < ((rigidBodyMatrix pts c)ᵀ * rigidBodyMatrix pts c).det :=
  (posDef_rigidBodyMatrix_gram c hpts).det_pos

/-- **Full column rank $3$ of `rigidBodyMatrix` for $\ge 2$ distinct nodes.** -/
theorem rank_rigidBodyMatrix_eq_three {N : ℕ} {pts : Fin N → EuclideanSpace ℝ (Fin 2)}
    (c : EuclideanSpace ℝ (Fin 2)) (hpts : ∃ j₁ j₂, pts j₁ ≠ pts j₂) :
    (rigidBodyMatrix pts c).rank = 3 := by
  rw [← Matrix.rank_transpose_mul_self]
  have hunit := isUnit_rigidBodyMatrix_gram c hpts
  have hsurj : ((rigidBodyMatrix pts c)ᵀ * rigidBodyMatrix pts c).mulVec.Surjective := by
    obtain ⟨U, hU⟩ := hunit
    intro w
    refine ⟨(↑U⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ w, ?_⟩
    rw [Matrix.mulVec_mulVec, ← hU, Units.mul_inv, Matrix.one_mulVec]
  rw [Matrix.mulVec_surjective_iff_rank_eq_card.mp hsurj, Fintype.card_fin]

/-- **Rank-$2$ degeneracy of `rigidBodyMatrix` when $N = 1$.** With a single point,
`rigidBodyMatrix pts c` has rank $2$. -/
theorem rank_rigidBodyMatrix_one (pts : Fin 1 → EuclideanSpace ℝ (Fin 2))
    (c : EuclideanSpace ℝ (Fin 2)) :
    (rigidBodyMatrix pts c).rank = 2 := by
  have hsurj : (rigidBodyMatrix pts c).mulVec.Surjective := by
    intro w
    let v : Vec2 := WithLp.toLp 2 ![w (0, 0), w (0, 1)]
    refine ⟨![v 0, v 1, 0], ?_⟩
    ext ⟨j, a⟩
    rw [Subsingleton.elim j 0, rigidBodyMatrix_mulVec, rigidBodyBoundaryVel_def, zero_smul,
      add_zero]
    fin_cases a <;> rfl
  rw [Matrix.mulVec_surjective_iff_rank_eq_card.mp hsurj, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin]

/-- **Rank-$2$ degeneracy of $K^T K$ when $N = 1$.** -/
theorem rank_rigidBodyMatrix_gram_one (pts : Fin 1 → EuclideanSpace ℝ (Fin 2))
    (c : EuclideanSpace ℝ (Fin 2)) :
    ((rigidBodyMatrix pts c)ᵀ * rigidBodyMatrix pts c).rank = 2 := by
  rw [Matrix.rank_transpose_mul_self, rank_rigidBodyMatrix_one]

/-- **Non-invertibility of $K^T K$ when $N = 1$.** -/
theorem not_isUnit_rigidBodyMatrix_gram_one (pts : Fin 1 → EuclideanSpace ℝ (Fin 2))
    (c : EuclideanSpace ℝ (Fin 2)) :
    ¬ IsUnit ((rigidBodyMatrix pts c)ᵀ * rigidBodyMatrix pts c) := by
  rintro ⟨U, hU⟩
  have hsurj : ((rigidBodyMatrix pts c)ᵀ * rigidBodyMatrix pts c).mulVec.Surjective := fun w ↦
    ⟨(↑U⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ w, by
      rw [Matrix.mulVec_mulVec, ← hU, Units.mul_inv, Matrix.one_mulVec]⟩
  have hr := Matrix.mulVec_surjective_iff_rank_eq_card.mp hsurj
  rw [rank_rigidBodyMatrix_gram_one, Fintype.card_fin] at hr
  omega

/-- **Failure of positive-definiteness of $K^T K$ when $N = 1$.** -/
theorem not_posDef_rigidBodyMatrix_gram_one (pts : Fin 1 → EuclideanSpace ℝ (Fin 2))
    (c : EuclideanSpace ℝ (Fin 2)) :
    ¬ ((rigidBodyMatrix pts c)ᵀ * rigidBodyMatrix pts c).PosDef :=
  fun hpd ↦ not_isUnit_rigidBodyMatrix_gram_one pts c hpd.isUnit

end RigidBodyMatrix

end Papers.arxiv_2606_11273

end
