/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization by Google DeepMind / The Formal Papers
   contributors) from: Miroslav Bulíček, Bjørn Fredrik Nielsen, Zdeněk Strakoš, "A note on
   the convergence of the eigenvalues in a subdomain to the continuous spectrum",
   arXiv:2607.08433v1, https://arxiv.org/abs/2607.08433. Original paper copyright (c) 2026
   Miroslav Bulíček, Bjørn Fredrik Nielsen, Zdeněk Strakoš, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import TauCeti.Analysis.PDE.DirichletProblem

import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Weak Operators, Preconditioned Operator, and Weyl Singular Sequences

This module sets up the functional-analytic framework for the generalized eigenvalue problem
`\nabla \cdot (K \nabla u) = \lambda \Delta u` with homogeneous Dirichlet boundary conditions on a
bounded open planar domain `\Omega \subset \mathbb{R}^2`.

## Main declarations

* `Papers.arxiv_2607_08433.diagTensor`: the `2 \times 2` diagonal permeability tensor
  `\mathrm{diag}(\kappa_1(x,y), \kappa_2(x,y))`.
* `Papers.arxiv_2607_08433.laplacianOp`: the weak negative Laplacian
  `\mathcal{L} : W^{1,2}_0(\Omega) \simeq_L H^{-1}(\Omega)`, invertible by Lax--Milgram on
  bounded domains.
* `Papers.arxiv_2607_08433.anisotropicOp`: the weak divergence operator
  `\mathcal{A} : W^{1,2}_0(\Omega) \to_L H^{-1}(\Omega)` associated with `K`.
* `Papers.arxiv_2607_08433.preconditionedOp`: the bounded preconditioned operator
  `\mathcal{L}^{-1}\mathcal{A} : W^{1,2}_0(\Omega) \to_L W^{1,2}_0(\Omega)`.
* `Papers.arxiv_2607_08433.h1SemiNorm`: the `H^1_0(\Omega)` gradient semi-norm `|\nabla u|_{L^2}`.
* `Papers.arxiv_2607_08433.mem_spectrum_of_weylSequence`: Weyl singular sequence criterion
  showing `\lambda \in \mathrm{sp}(T)` when `\|u_n\| \ge \beta > 0` and
  `\|(T - \lambda I) u_n\| \to 0`.

## Source correspondence

* `arxiv_version.tex` (`arXiv:2607.08433v1`):
  Equations `\eqref{eq:diag:tensor}`, `\eqref{eq:L}`, `\eqref{eq:A}`, `\eqref{eq:spectrum}`,
  `\eqref{eq:operator}`, and the Weyl singular sequence argument in Subsection `sec:proof`.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_08433

open Bornology MeasureTheory TopologicalSpace

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace in
/-- Unexposed implementation of the weak negative Laplacian isomorphism so downstream modules do
not unfold Lax--Milgram witness terms in kernel definitional equality checks. -/
def laplacianOpImpl
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :
    TauCeti.W1p0 volume Ω 2 ≃L[ℝ] StrongDual ℝ (TauCeti.W1p0 volume Ω 2) :=
  let h := TauCeti.PDE.exists_isCoercive_laplacian_of_isBounded (n := 1) hΩ
  h.choose_spec.continuousLinearEquivOfBilin.trans
    (InnerProductSpace.toDual ℝ (TauCeti.W1p0 volume Ω 2)).toContinuousLinearEquiv

end Papers.arxiv_2607_08433

end

end

@[expose] public section

noncomputable section

namespace Papers.arxiv_2607_08433

open Bornology Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Matrix Topology

section Domain

variable {Ω : Opens (EuclideanSpace ℝ (Fin 2))}

/-- On a bounded planar domain `\Omega`, the weak negative Laplacian
`\langle \mathcal{L} u, v \rangle = \int_\Omega \nabla u \cdot \nabla v` is a continuous linear
isomorphism `W^{1,2}_0(\Omega) \simeq_L H^{-1}(\Omega)` via Lax--Milgram. -/
def laplacianOp
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :
    TauCeti.W1p0 volume Ω 2 ≃L[ℝ] StrongDual ℝ (TauCeti.W1p0 volume Ω 2) :=
  laplacianOpImpl hΩ

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace in
/-- Evaluating `\mathcal{L} u` on `v \in W^{1,2}_0(\Omega)` yields the Dirichlet energy form
`\int_\Omega \nabla u \cdot \nabla v`. -/
theorem laplacianOp_apply
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (u v : TauCeti.W1p0 volume Ω 2) :
    laplacianOp hΩ u v =
      TauCeti.PDE.energyFormH1 (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0
        (u : TauCeti.W1p volume Ω 2) (v : TauCeti.W1p volume Ω 2) := by
  unfold laplacianOp laplacianOpImpl
  simp only [ContinuousLinearEquiv.trans_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    InnerProductSpace.toDual_apply_apply, IsCoercive.continuousLinearEquivOfBilin_apply,
    TauCeti.PDE.energyFormH1L0_apply]

/-- The `2 \times 2` diagonal permeability tensor
`K(x) = \mathrm{diag}(\kappa_1(x), \kappa_2(x))`. -/
def diagTensor (κ₁ κ₂ : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![κ₁ x, κ₂ x]

@[simp]
theorem diagTensor_zero_zero (κ₁ κ₂ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : diagTensor κ₁ κ₂ x 0 0 = κ₁ x := by
  simp [diagTensor]

@[simp]
theorem diagTensor_one_one (κ₁ κ₂ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : diagTensor κ₁ κ₂ x 1 1 = κ₂ x := by
  simp [diagTensor]

@[simp]
theorem diagTensor_zero_one (κ₁ κ₂ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : diagTensor κ₁ κ₂ x 0 1 = 0 := by
  simp [diagTensor]

@[simp]
theorem diagTensor_one_zero (κ₁ κ₂ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : diagTensor κ₁ κ₂ x 1 0 = 0 := by
  simp [diagTensor]

/-- Evaluating `\mathcal{L} u` on `v` as the set integral of the inner product of weak
gradients. -/
theorem laplacianOp_apply_eq_setIntegral
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (u v : TauCeti.W1p0 volume Ω 2) :
    laplacianOp hΩ u v =
      ∫ x in Ω, ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) x,
        TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2) x⟫_ℝ := by
  rw [laplacianOp_apply, TauCeti.PDE.energyFormH1_zero_zero_eq_setIntegral]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [TauCeti.PDE.matrixBilinearForm_one_apply, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, dotProduct_comm]

/-- Bounded measurable diagonal entries `\kappa_1, \kappa_2` produce an essentially bounded
energy integrand for the diagonal tensor `K = \mathrm{diag}(\kappa_1, \kappa_2)`. -/
theorem memLp_energyIntegrand_diagTensor
    {κ₁ κ₂ : EuclideanSpace ℝ (Fin 2) → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hκ₁_meas : AEStronglyMeasurable κ₁ (volume.restrict Ω))
    (hκ₂_meas : AEStronglyMeasurable κ₂ (volume.restrict Ω))
    (hκ₁_bound : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), |κ₁ x| ≤ M)
    (hκ₂_bound : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), |κ₂ x| ≤ M) :
    MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (diagTensor κ₁ κ₂ x) 0 0) ⊤
      (volume.restrict Ω) := by
  refine TauCeti.PDE.memLp_energyIntegrand_of_bounds (beta := 0) (gamma := 0) hM ?_
    aestronglyMeasurable_const aestronglyMeasurable_const ?_
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
  · have hcont : Continuous fun p : ℝ × ℝ ↦ Matrix.diagonal ![p.1, p.2] := by
      refine continuous_matrix fun i j ↦ ?_
      rcases i with ⟨_ | _ | _, hi⟩ <;> rcases j with ⟨_ | _ | _, hj⟩
      · exact continuous_fst
      · exact continuous_const
      · omega
      · exact continuous_const
      · exact continuous_snd
      · omega
      · omega
      · omega
      · omega
    exact hcont.comp_aestronglyMeasurable (hκ₁_meas.prodMk hκ₂_meas)
  · intro x hx η ξ
    have hdot : dotProduct η (Matrix.mulVec (diagTensor κ₁ κ₂ x) ξ) =
        κ₁ x * (η 0 * ξ 0) + κ₂ x * (η 1 * ξ 1) := by
      simp [diagTensor, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      ring
    rw [hdot]
    calc |κ₁ x * (η 0 * ξ 0) + κ₂ x * (η 1 * ξ 1)|
        ≤ |κ₁ x * (η 0 * ξ 0)| + |κ₂ x * (η 1 * ξ 1)| := abs_add_le _ _
      _ = |κ₁ x| * (|η 0| * |ξ 0|) + |κ₂ x| * (|η 1| * |ξ 1|) := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul]
      _ ≤ M * (|η 0| * |ξ 0|) + M * (|η 1| * |ξ 1|) := by
          gcongr
          · exact hκ₁_bound x hx
          · exact hκ₂_bound x hx
      _ = M * (|η 0| * |ξ 0| + |η 1| * |ξ 1|) := by ring
      _ ≤ M * (‖η‖ * ‖ξ‖) := by
          refine mul_le_mul_of_nonneg_left ?_ hM
          have hcs : |η 0| * |ξ 0| + |η 1| * |ξ 1| ≤
              Real.sqrt (|η 0| ^ 2 + |η 1| ^ 2) * Real.sqrt (|ξ 0| ^ 2 + |ξ 1| ^ 2) := by
            have hsq : (|η 0| * |ξ 0| + |η 1| * |ξ 1|) ^ 2 ≤
                (|η 0| ^ 2 + |η 1| ^ 2) * (|ξ 0| ^ 2 + |ξ 1| ^ 2) := by
              nlinarith [sq_nonneg (|η 0| * |ξ 1| - |η 1| * |ξ 0|)]
            calc |η 0| * |ξ 0| + |η 1| * |ξ 1|
                ≤ Real.sqrt ((|η 0| * |ξ 0| + |η 1| * |ξ 1|) ^ 2) :=
                  le_of_eq (Real.sqrt_sq (by positivity)).symm
              _ ≤ Real.sqrt ((|η 0| ^ 2 + |η 1| ^ 2) * (|ξ 0| ^ 2 + |ξ 1| ^ 2)) :=
                  Real.sqrt_le_sqrt hsq
              _ = Real.sqrt (|η 0| ^ 2 + |η 1| ^ 2) * Real.sqrt (|ξ 0| ^ 2 + |ξ 1| ^ 2) :=
                  Real.sqrt_mul (by positivity) _
          have hη_norm : Real.sqrt (|η 0| ^ 2 + |η 1| ^ 2) = ‖η‖ := by
            rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
            simp [sq_abs]
          have hξ_norm : Real.sqrt (|ξ 0| ^ 2 + |ξ 1| ^ 2) = ‖ξ‖ := by
            rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
            simp [sq_abs]
          rwa [hη_norm, hξ_norm] at hcs
      _ = M * ‖η‖ * ‖ξ‖ := by ring

/-- The weak divergence operator
`\langle \mathcal{A} u, v \rangle = \int_\Omega K \nabla u \cdot \nabla v`
as a bounded linear map `W^{1,2}_0(\Omega) \to_L H^{-1}(\Omega)`. -/
def anisotropicOp
    {κ₁ κ₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (diagTensor κ₁ κ₂ x) 0 0) ⊤
      (volume.restrict Ω)) :
    TauCeti.W1p0 volume Ω 2 →L[ℝ] StrongDual ℝ (TauCeti.W1p0 volume Ω 2) :=
  TauCeti.PDE.energyFormH1L0 hcoeff

/-- Evaluating `\mathcal{A} u` on `v \in W^{1,2}_0(\Omega)` yields the diagonal-tensor energy
form. -/
@[simp]
theorem anisotropicOp_apply
    {κ₁ κ₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (diagTensor κ₁ κ₂ x) 0 0) ⊤
      (volume.restrict Ω))
    (u v : TauCeti.W1p0 volume Ω 2) :
    anisotropicOp hcoeff u v =
      TauCeti.PDE.energyFormH1 (diagTensor κ₁ κ₂) 0 0
        (u : TauCeti.W1p volume Ω 2) (v : TauCeti.W1p volume Ω 2) :=
  TauCeti.PDE.energyFormH1L0_apply hcoeff u v

/-- Evaluating `\mathcal{A} u` on `v` as the explicit integral
`\int_\Omega (\kappa_1 \partial_x u \partial_x v + \kappa_2 \partial_y u \partial_y v)`. -/
theorem anisotropicOp_apply_eq_setIntegral
    {κ₁ κ₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (diagTensor κ₁ κ₂ x) 0 0) ⊤
      (volume.restrict Ω))
    (u v : TauCeti.W1p0 volume Ω 2) :
    anisotropicOp hcoeff u v =
      ∫ x in Ω,
        (κ₁ x * (TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) x 0 *
            TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2) x 0) +
          κ₂ x * (TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) x 1 *
            TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2) x 1)) := by
  rw [anisotropicOp_apply, TauCeti.PDE.energyFormH1_zero_zero_eq_setIntegral]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [TauCeti.PDE.matrixBilinearForm_apply, diagTensor, dotProduct, Matrix.mulVec,
    Fin.sum_univ_two]
  ring

/-- The preconditioned operator
`\mathcal{L}^{-1}\mathcal{A} : W^{1,2}_0(\Omega) \to_L W^{1,2}_0(\Omega)`
on a bounded domain `\Omega`. -/
def preconditionedOp
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {κ₁ κ₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (diagTensor κ₁ κ₂ x) 0 0) ⊤
      (volume.restrict Ω)) :
    TauCeti.W1p0 volume Ω 2 →L[ℝ] TauCeti.W1p0 volume Ω 2 :=
  (laplacianOp hΩ).symm.toContinuousLinearMap.comp (anisotropicOp hcoeff)

theorem preconditionedOp_apply
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {κ₁ κ₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (diagTensor κ₁ κ₂ x) 0 0) ⊤
      (volume.restrict Ω))
    (u : TauCeti.W1p0 volume Ω 2) :
    preconditionedOp hΩ hcoeff u = (laplacianOp hΩ).symm (anisotropicOp hcoeff u) := rfl

/-- Key algebraic identity linking `\mathcal{A} - \lambda \mathcal{L}` and
`\mathcal{L}^{-1}\mathcal{A} - \lambda \mathcal{I}`. -/
theorem laplacianOp_preconditionedOp_sub_smul
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {κ₁ κ₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (diagTensor κ₁ κ₂ x) 0 0) ⊤
      (volume.restrict Ω))
    (lam : ℝ) (u : TauCeti.W1p0 volume Ω 2) :
    laplacianOp hΩ
        ((preconditionedOp hΩ hcoeff -
          lam • ContinuousLinearMap.id ℝ (TauCeti.W1p0 volume Ω 2)) u) =
      anisotropicOp hcoeff u - lam • laplacianOp hΩ u := by
  simp only [preconditionedOp, FunLike.coe_sub, Pi.sub_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply,
    map_sub, map_smul, ContinuousLinearEquiv.apply_symm_apply]

/-- The shifted preconditioned operator `\mathcal{L}^{-1}\mathcal{A} - \lambda \mathcal{I}`. -/
def preconditionedOpSubSmul
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {κ₁ κ₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (diagTensor κ₁ κ₂ x) 0 0) ⊤
      (volume.restrict Ω))
    (lam : ℝ) :
    TauCeti.W1p0 volume Ω 2 →L[ℝ] TauCeti.W1p0 volume Ω 2 :=
  preconditionedOp hΩ hcoeff - lam • ContinuousLinearMap.id ℝ (TauCeti.W1p0 volume Ω 2)

/-- Operator norm `\|\mathcal{L}^{-1}\|_{H^{-1}(\Omega) \to H^1_0(\Omega)}`. -/
def laplacianInvOpNorm
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2)))) : ℝ :=
  ‖(laplacianOp hΩ).symm.toContinuousLinearMap‖

/-- Norm bound on `(\mathcal{L}^{-1}\mathcal{A} - \lambda \mathcal{I}) u` in terms of
`\|(\mathcal{A} - \lambda \mathcal{L}) u\|_{H^{-1}(\Omega)}`. -/
theorem norm_preconditionedOp_sub_smul_le
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {κ₁ κ₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (diagTensor κ₁ κ₂ x) 0 0) ⊤
      (volume.restrict Ω))
    (lam : ℝ) (u : TauCeti.W1p0 volume Ω 2) :
    ‖preconditionedOpSubSmul hΩ hcoeff lam u‖ ≤
      laplacianInvOpNorm hΩ *
        ‖anisotropicOp hcoeff u - lam • laplacianOp hΩ u‖ := by
  have heq := laplacianOp_preconditionedOp_sub_smul hΩ hcoeff lam u
  have h1 : (laplacianOp hΩ).symm
      (laplacianOp hΩ (preconditionedOpSubSmul hΩ hcoeff lam u)) =
      (laplacianOp hΩ).symm (anisotropicOp hcoeff u - lam • laplacianOp hΩ u) :=
    congrArg (laplacianOp hΩ).symm heq
  have h2 : (laplacianOp hΩ).symm
      (laplacianOp hΩ (preconditionedOpSubSmul hΩ hcoeff lam u)) =
      preconditionedOpSubSmul hΩ hcoeff lam u :=
    (laplacianOp hΩ).toLinearEquiv.symm_apply_apply _
  exact (congrArg norm (h2.symm.trans h1)).trans_le
    (((laplacianOp hΩ).symm.toContinuousLinearMap).le_opNorm _)

/-- The `H^1_0(\Omega)` gradient semi-norm `|u|_{H^1(\Omega)} = \|\nabla u\|_{L^2(\Omega)}`. -/
def h1SemiNorm (u : TauCeti.W1p0 volume Ω 2) : ℝ :=
  ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2)‖

theorem h1SemiNorm_def (u : TauCeti.W1p0 volume Ω 2) :
    h1SemiNorm u = ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2)‖ := rfl

/-- The squared `H^1_0(\Omega)` semi-norm equals `\langle \mathcal{L} u, u \rangle`. -/
theorem h1SemiNorm_sq_eq_laplacianOp
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (u : TauCeti.W1p0 volume Ω 2) :
    h1SemiNorm u ^ 2 = (laplacianOp hΩ u) u := by
  have hsq := TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq
    (u : TauCeti.W1p volume Ω 2)
  have hint : ∫ x in Ω, ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) x‖ ^ 2 =
      ∫ x in Ω, ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) x,
        TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) x⟫_ℝ :=
    integral_congr_ae (Filter.Eventually.of_forall fun x ↦ (real_inner_self_eq_norm_sq _).symm)
  exact hsq.symm.trans (hint.trans (laplacianOp_apply_eq_setIntegral hΩ u u).symm)

/-- The `H^1_0(\Omega)` semi-norm is bounded above by the full `W^{1,2}_0(\Omega)` graph norm. -/
theorem h1SemiNorm_le_norm
    (u : TauCeti.W1p0 volume Ω 2) :
    h1SemiNorm u ≤ ‖u‖ := by
  rw [h1SemiNorm, ← Submodule.norm_coe]
  exact TauCeti.W1p.norm_gradient_le (u : TauCeti.W1p volume Ω 2)

/-- Controlling a functional `F \in H^{-1}(\Omega)` on the unit `H^1_0`-semi-norm ball controls
its `H^{-1}(\Omega)` operator norm. -/
theorem norm_le_of_forall_h1SemiNorm_le_one
    (F : StrongDual ℝ (TauCeti.W1p0 volume Ω 2)) {C : ℝ} (hC : 0 ≤ C)
    (hF : ∀ ψ : TauCeti.W1p0 volume Ω 2, h1SemiNorm ψ ≤ 1 → |F ψ| ≤ C) :
    ‖F‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound F hC fun ψ ↦ ?_
  rw [Real.norm_eq_abs]
  by_cases hψ : ψ = 0
  · simp [hψ]
  · have hcoe_ne : (ψ : TauCeti.W1p volume Ω 2) ≠ 0 := Subtype.coe_ne_coe.mpr hψ
    have hpos : 0 < ‖(ψ : TauCeti.W1p volume Ω 2)‖ := norm_pos_iff.mpr hcoe_ne
    let ψ₁ : TauCeti.W1p0 volume Ω 2 :=
      ⟨‖(ψ : TauCeti.W1p volume Ω 2)‖⁻¹ • (ψ : TauCeti.W1p volume Ω 2),
        (TauCeti.w1p0Submodule volume Ω 2).smul_mem ‖(ψ : TauCeti.W1p volume Ω 2)‖⁻¹ ψ.2⟩
    have hscaled : h1SemiNorm ψ₁ ≤ 1 := by
      rw [h1SemiNorm]
      change ‖TauCeti.W1p.gradient (‖(ψ : TauCeti.W1p volume Ω 2)‖⁻¹ •
        (ψ : TauCeti.W1p volume Ω 2))‖ ≤ 1
      rw [← TauCeti.W1p.gradientL_apply, map_smul, TauCeti.W1p.gradientL_apply, norm_smul,
        Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos)]
      calc ‖(ψ : TauCeti.W1p volume Ω 2)‖⁻¹ * h1SemiNorm ψ ≤
            ‖(ψ : TauCeti.W1p volume Ω 2)‖⁻¹ * ‖(ψ : TauCeti.W1p volume Ω 2)‖ :=
            mul_le_mul_of_nonneg_left (TauCeti.W1p.norm_gradient_le _) (inv_nonneg.mpr hpos.le)
        _ = 1 := inv_mul_cancel₀ hpos.ne'
    have hψ₁_eq : ψ₁ = ‖(ψ : TauCeti.W1p volume Ω 2)‖⁻¹ • ψ :=
      Subtype.ext (Submodule.coe_smul _ ψ).symm
    have h1 := hF ψ₁ hscaled
    rw [hψ₁_eq, map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hpos),
      inv_mul_le_iff₀ hpos] at h1
    refine le_trans h1 ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (Submodule.norm_coe ψ).le hC

end Domain

/-- **Weyl singular sequence criterion**: if a sequence `(u_n)` in a real Banach space `V`
satisfies `\|u_n\| \ge \beta > 0` eventually and `\|(T - \lambda I) u_n\| \to 0` as `n \to \infty`,
then `\lambda` belongs to the real spectrum `\mathrm{spectrum}\;\mathbb{R}\;T`. -/
theorem mem_spectrum_of_weylSequence {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (T : V →L[ℝ] V) (lam : ℝ) (u : ℕ → V) {β : ℝ} (hβ : 0 < β)
    (hnorm : ∀ᶠ n in atTop, β ≤ ‖u n‖)
    (hres : Tendsto (fun n ↦ ‖(T - lam • ContinuousLinearMap.id ℝ V) (u n)‖) atTop (𝓝 0)) :
    lam ∈ spectrum ℝ T := by
  intro hunit
  obtain ⟨U, hU⟩ := hunit
  have hneg_unit : IsUnit (T - lam • ContinuousLinearMap.id ℝ V) := by
    refine ⟨-U, ?_⟩
    have hU' : (U : V →L[ℝ] V) = algebraMap ℝ (V →L[ℝ] V) lam - T := hU
    ext v
    simp [Units.val_neg, hU', Algebra.algebraMap_eq_smul_one, sub_eq_add_neg, add_comm]
  obtain ⟨R, hR⟩ := hneg_unit
  have hbound : ∀ n : ℕ, ‖u n‖ ≤ ‖((R⁻¹ : (V →L[ℝ] V)ˣ) : V →L[ℝ] V)‖ *
      ‖(T - lam • ContinuousLinearMap.id ℝ V) (u n)‖ := by
    intro n
    have hmul := congrArg (fun S : V →L[ℝ] V ↦ S (u n)) R.inv_mul
    have hid : ((R⁻¹ : (V →L[ℝ] V)ˣ) : V →L[ℝ] V)
        ((T - lam • ContinuousLinearMap.id ℝ V) (u n)) = u n := by
      simpa [hR] using hmul
    conv_lhs => rw [← hid]
    exact ContinuousLinearMap.le_opNorm _ _
  have htend0 : Tendsto (fun n ↦ ‖((R⁻¹ : (V →L[ℝ] V)ˣ) : V →L[ℝ] V)‖ *
      ‖(T - lam • ContinuousLinearMap.id ℝ V) (u n)‖) atTop (𝓝 0) := by
    simpa using hres.const_mul ‖((R⁻¹ : (V →L[ℝ] V)ˣ) : V →L[ℝ] V)‖
  have hev_lt : ∀ᶠ n in atTop, ‖u n‖ < β := by
    filter_upwards [htend0.eventually (gt_mem_nhds hβ)] with n hn
    exact (hbound n).trans_lt hn
  obtain ⟨n, hn1, hn2⟩ := (hnorm.and hev_lt).exists
  linarith

/-- Weyl sequence spectral membership specialized to `\mathcal{L}^{-1}\mathcal{A}` on
`W^{1,2}_0(\Omega)`. -/
theorem mem_spectrum_preconditionedOp_of_weylSequence
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {κ₁ κ₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (diagTensor κ₁ κ₂ x) 0 0) ⊤
      (volume.restrict Ω))
    (lam : ℝ) (u : ℕ → TauCeti.W1p0 volume Ω 2) {β : ℝ} (hβ : 0 < β)
    (hnorm : ∀ᶠ n in atTop, β ≤ h1SemiNorm (u n))
    (hres : Tendsto (fun n ↦ anisotropicOp hcoeff (u n) - lam • laplacianOp hΩ (u n))
      atTop (𝓝 0)) :
    lam ∈ spectrum ℝ (preconditionedOp hΩ hcoeff) := by
  have hres_norm := tendsto_zero_iff_norm_tendsto_zero.mp hres
  intro hunit
  obtain ⟨U, hU⟩ := hunit
  have hneg_unit : IsUnit (preconditionedOpSubSmul hΩ hcoeff lam) := by
    refine ⟨-U, ?_⟩
    have hU' : (U : TauCeti.W1p0 volume Ω 2 →L[ℝ] TauCeti.W1p0 volume Ω 2) =
        algebraMap ℝ (TauCeti.W1p0 volume Ω 2 →L[ℝ] TauCeti.W1p0 volume Ω 2) lam -
          preconditionedOp hΩ hcoeff := hU
    ext v
    simp only [preconditionedOpSubSmul, Units.val_neg, hU', Algebra.algebraMap_eq_smul_one,
      sub_apply, smul_apply, ContinuousLinearMap.id_apply, neg_sub]
    rfl
  obtain ⟨R, hR⟩ := hneg_unit
  let Rinv : TauCeti.W1p0 volume Ω 2 →L[ℝ] TauCeti.W1p0 volume Ω 2 :=
    ((R⁻¹ : (TauCeti.W1p0 volume Ω 2 →L[ℝ] TauCeti.W1p0 volume Ω 2)ˣ) :
      TauCeti.W1p0 volume Ω 2 →L[ℝ] TauCeti.W1p0 volume Ω 2)
  have hbound : ∀ n : ℕ, ‖u n‖ ≤ ‖Rinv‖ *
      (‖(laplacianOp hΩ).symm.toContinuousLinearMap‖ *
        ‖anisotropicOp hcoeff (u n) - lam • laplacianOp hΩ (u n)‖) := by
    intro n
    have hmul := congrArg (fun S : TauCeti.W1p0 volume Ω 2 →L[ℝ] TauCeti.W1p0 volume Ω 2 ↦
      S (u n)) R.inv_mul
    have hid : Rinv (preconditionedOpSubSmul hΩ hcoeff lam (u n)) = u n := by
      simpa [Rinv, hR] using hmul
    calc ‖u n‖ = ‖Rinv (preconditionedOpSubSmul hΩ hcoeff lam (u n))‖ := congrArg norm hid.symm
      _ ≤ ‖Rinv‖ * ‖preconditionedOpSubSmul hΩ hcoeff lam (u n)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖Rinv‖ * (‖(laplacianOp hΩ).symm.toContinuousLinearMap‖ *
            ‖anisotropicOp hcoeff (u n) - lam • laplacianOp hΩ (u n)‖) :=
          mul_le_mul_of_nonneg_left (norm_preconditionedOp_sub_smul_le hΩ hcoeff lam (u n))
            (norm_nonneg _)
  have htend0 : Tendsto (fun n ↦ ‖Rinv‖ *
      (‖(laplacianOp hΩ).symm.toContinuousLinearMap‖ *
        ‖anisotropicOp hcoeff (u n) - lam • laplacianOp hΩ (u n)‖)) atTop (𝓝 0) := by
    have hm := (hres_norm.const_mul ‖(laplacianOp hΩ).symm.toContinuousLinearMap‖).const_mul ‖Rinv‖
    simpa [mul_zero] using hm
  have hev_lt : ∀ᶠ n in atTop, ‖u n‖ < β := by
    filter_upwards [htend0.eventually (gt_mem_nhds hβ)] with n hn
    exact (hbound n).trans_lt hn
  have hev_ge : ∀ᶠ n in atTop, β ≤ ‖u n‖ := by
    filter_upwards [hnorm] with n hn
    exact hn.trans (h1SemiNorm_le_norm (u n))
  obtain ⟨n, hn1, hn2⟩ := (hev_ge.and hev_lt).exists
  linarith

/-- Closedness of the spectrum (`spectrum.isClosed`) upgrades an open spectral interval inclusion
`(k₁, k₂) ⊆ sp(T)` on a real Banach space to `[k₁, k₂] ⊆ sp(T)` whenever `k₁ < k₂`. -/
theorem Icc_subset_spectrum_of_Ioo_subset
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (T : V →L[ℝ] V) {k₁ k₂ : ℝ} (hk : k₁ < k₂)
    (hopen : Set.Ioo k₁ k₂ ⊆ spectrum ℝ T) :
    Set.Icc k₁ k₂ ⊆ spectrum ℝ T := by
  have hcl : IsClosed (spectrum ℝ T) := spectrum.isClosed T
  have hcl' : closure (Set.Ioo k₁ k₂) ⊆ spectrum ℝ T :=
    hcl.closure_subset_iff.mpr hopen
  rwa [closure_Ioo hk.ne] at hcl'

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup in
/-- Closedness of the spectrum (`spectrum.isClosed`) upgrades an open spectral interval inclusion
`(k₁, k₂) ⊆ sp(L⁻¹ A)` to the closed interval `[k₁, k₂] ⊆ sp(L⁻¹ A)` whenever `k₁ < k₂`. -/
theorem Icc_subset_spectrum_preconditionedOp_of_Ioo_subset
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {κ₁ κ₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (diagTensor κ₁ κ₂ x) 0 0) ⊤
      (volume.restrict Ω))
    {k₁ k₂ : ℝ} (hk : k₁ < k₂)
    (hopen : Set.Ioo k₁ k₂ ⊆ spectrum ℝ (preconditionedOp hΩ hcoeff)) :
    Set.Icc k₁ k₂ ⊆ spectrum ℝ (preconditionedOp hΩ hcoeff) :=
  Icc_subset_spectrum_of_Ioo_subset (preconditionedOp hΩ hcoeff) hk hopen

/-- Weak gradient representative `(x, y) ↦ ∇φ(x, y)` of a `W^{1,2}_0(S)` function. -/
def w1p0GradFun {S : Opens (EuclideanSpace ℝ (Fin 2))}
    (φ : TauCeti.W1p0 volume S 2) :
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  fun p ↦ TauCeti.W1p.gradient (φ : TauCeti.W1p volume S 2) p

/-- Componentwise local Lebesgue integrability of weak gradients in `W^{1,2}_0(S)` on any
bounded open subset `rectL ≤ S`. -/
lemma integrableOn_w1p0_gradient_component
    {S rectL : Opens (EuclideanSpace ℝ (Fin 2))}
    (hrect : rectL ≤ S)
    (hrect_bdd : Bornology.IsBounded (rectL : Set (EuclideanSpace ℝ (Fin 2))))
    (φ : TauCeti.W1p0 volume S 2) (i : Fin 2) :
    IntegrableOn
      (fun p : EuclideanSpace ℝ (Fin 2) ↦ w1p0GradFun φ p i)
      (rectL : Set (EuclideanSpace ℝ (Fin 2))) volume := by
  have hmem : MeasureTheory.MemLp
      (fun p : EuclideanSpace ℝ (Fin 2) ↦
        TauCeti.W1p.gradient (φ : TauCeti.W1p volume S 2) p i)
      2 (volume.restrict (rectL : Set (EuclideanSpace ℝ (Fin 2)))) :=
    MeasureTheory.MemLp.mono_measure
      (Measure.restrict_mono (SetLike.coe_subset_coe.mpr hrect) le_rfl)
      ((EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp
        (TauCeti.W1p.gradient (φ : TauCeti.W1p volume S 2)))
  have : IsFiniteMeasure (volume.restrict (rectL : Set (EuclideanSpace ℝ (Fin 2)))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hrect_bdd.measure_lt_top⟩
  exact MeasureTheory.MemLp.integrable one_le_two hmem

/-- `L^2` integrability of `‖∇u‖²` on `Ω` for any `u ∈ W^{1,2}(Ω)`. -/
lemma integrableOn_norm_gradient_sq
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (u : TauCeti.W1p volume Ω 2) :
    IntegrableOn
      (fun p : EuclideanSpace ℝ (Fin 2) ↦ ‖TauCeti.W1p.gradient u p‖ ^ 2)
      (Ω : Set (EuclideanSpace ℝ (Fin 2))) volume := by
  have h0 : MemLp (fun p : EuclideanSpace ℝ (Fin 2) ↦ TauCeti.W1p.gradient u p 0) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp_memLp (TauCeti.W1p.gradient u)
  have h1 : MemLp (fun p : EuclideanSpace ℝ (Fin 2) ↦ TauCeti.W1p.gradient u p 1) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp_memLp (TauCeti.W1p.gradient u)
  have hi0 : IntegrableOn (fun p : EuclideanSpace ℝ (Fin 2) ↦ TauCeti.W1p.gradient u p 0 ^ 2)
      (Ω : Set (EuclideanSpace ℝ (Fin 2))) volume :=
    (memLp_two_iff_integrable_sq h0.aestronglyMeasurable).mp h0
  have hi1 : IntegrableOn (fun p : EuclideanSpace ℝ (Fin 2) ↦ TauCeti.W1p.gradient u p 1 ^ 2)
      (Ω : Set (EuclideanSpace ℝ (Fin 2))) volume :=
    (memLp_two_iff_integrable_sq h1.aestronglyMeasurable).mp h1
  refine (hi0.add hi1).congr (Eventually.of_forall fun p ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs]

end Papers.arxiv_2607_08433
