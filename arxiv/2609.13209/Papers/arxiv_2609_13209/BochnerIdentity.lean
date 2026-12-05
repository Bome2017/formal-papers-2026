module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola Garofalo, "Calculations for a
   general maximum principle: 1993 notes on the normalized parabolic $p$-Laplacian",
   arXiv:2609.13209, https://arxiv.org/abs/2609.13209. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_13209.Operators

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace

/-!
# Bochner Maximum Principle Identities for Quasilinear Parabolic Equations

This module formalizes Parts II and III of Garofalo's 1993 handwritten notes
(`garofalo-1993-notes-scan.pdf`, PDF pp. 6--9 and pp. 1--3, reading pp. 2--5 and 7--9),
establishing equations (4)--(16) and the refined September 6, 1993 derivation (31)--(41) for
the auxiliary functional $P = \psi(\|\nabla u\|^2) - 2F(u)$ along solutions of the quasilinear
parabolic equation $\mathrm{tr}(A(\Phi, \nabla u) \circ H_u) = f(u) + \Phi'(\|\nabla u\|^2) u_t$.

## Main declarations

* `Papers.arxiv_2609_13209.timeDeriv`: partial time derivative $u_t(t, x)$.
* `Papers.arxiv_2609_13209.auxiliaryFunctional`: the Bochner functional
  $P(t, x) = \psi(\|\nabla u(t, x)\|^2) - 2F(u(t, x))$.
* `Papers.arxiv_2609_13209.quasilinearParabolicLHS`,
  `Papers.arxiv_2609_13209.normalizedParabolicLHS`,
  `Papers.arxiv_2609_13209.normalizedParabolicPDE`: the normalized parabolic equation
  $d_{ij} u_{ij} = \frac{f(u)}{\Lambda} + \frac{\Phi'}{\Lambda} u_t$ (equation (4)).
* `Papers.arxiv_2609_13209.gradient_auxiliaryFunctional`,
  `Papers.arxiv_2609_13209.timeDeriv_auxiliaryFunctional`: spatial gradient (equation (6)) and
  time derivative (equation (7)) of $P$.
* `Papers.arxiv_2609_13209.infinityLaplacian_of_gradient_auxiliaryFunctional_eq_zero`,
  `Papers.arxiv_2609_13209.inner_gradient_timeDeriv_of_timeDeriv_auxiliaryFunctional_eq_zero`:
  stationary consequences $\Delta_\infty u = \frac{f}{\Lambda}\|\nabla u\|^2$ (equations (11),
  (39)) and $\langle \nabla u_t, \nabla u\rangle = \frac{f}{\Lambda} u_t$ (equations (12), (38))
  when $\nabla P = 0$ and $P_t = 0$.
* `Papers.arxiv_2609_13209.fluxDivDirection`,
  `Papers.arxiv_2609_13209.fluxDivDirection_eq_fderiv`,
  `Papers.arxiv_2609_13209.differentiatedParabolicPDE`: differentiation of the PDE in direction
  $w$ yielding $\mathrm{div}(A(\Phi, \nabla u) \cdot H_u w) = f'(u)\langle \nabla u, w\rangle +
  \Phi'\langle \nabla u_t, w\rangle + 2\Phi''\langle H_u(\nabla u), w\rangle u_t$ (equations
  (5) and (32)).
* `Papers.arxiv_2609_13209.normalizedDiffusionDivInner`,
  `Papers.arxiv_2609_13209.normalizedDiffusionDivInner_eq`,
  `Papers.arxiv_2609_13209.normalizedDiffusionDivInner_eq_of_stationary`: structure divergence
  identity $d_{ij,j} u_i = \frac{2\Phi''}{\Lambda}(\|\nabla u\|^2\Delta u - \Delta_\infty u)$
  (equations (14), (35)) and PDE reduction $d_{ij,j} u_i = \frac{2\Phi''\|\nabla u\|^2}{\Lambda}
  u_t$ via both routes (equations (15)--(16) and equations (36)--(40)).
* `Papers.arxiv_2609_13209.bochnerDivTerm`,
  `Papers.arxiv_2609_13209.bochnerDivTerm_eq_general`,
  `Papers.arxiv_2609_13209.bochnerDivTerm_eq_of_stationary`: the Bochner identity
  $\mathrm{div}(D(\Phi, \nabla u) \cdot \nabla P) = 2\big(\mathrm{tr}(A(\Phi, \nabla u) \circ
  H_u^2) - \frac{f(u)^2}{\Lambda(\|\nabla u\|^2)}\big)$ at stationary points $\nabla P = 0$,
  $P_t = 0$ (equations (8), (10), (13), (31), (33), (41)).

## Source correspondence

* `garofalo-1993-notes-scan.pdf`, equations (4)--(16) (PDF pp.
  6--9) and equations (31)--(41) (PDF pp. 1--3): `normalizedParabolicPDE`,
  `gradient_auxiliaryFunctional`, `timeDeriv_auxiliaryFunctional`, `differentiatedParabolicPDE`,
  `normalizedDiffusionDivInner_eq`, `normalizedDiffusionDivInner_eq_of_stationary`,
  `bochnerDivTerm_eq_general`, `bochnerDivTerm_eq_of_stationary`.

## Formalization Notes

None.
-/

public section

noncomputable section

open InnerProductSpace Laplacian TauCeti TauCeti.PDE
open scoped Gradient InnerProductSpace Topology

namespace Papers.arxiv_2609_13209

/-- Partial time derivative $u_t(t, x) = \partial_t u(t, x)$ of a time-dependent scalar field
$u : \mathbb{R} \to E \to \mathbb{R}$. -/
@[expose] def timeDeriv {E : Type*} (u : ℝ → E → ℝ) (t : ℝ) (x : E) : ℝ :=
  deriv (fun τ ↦ u τ x) t

/-- Definitional unfolding of `timeDeriv`. -/
theorem timeDeriv_def {E : Type*} (u : ℝ → E → ℝ) (t : ℝ) (x : E) :
    timeDeriv u t x = deriv (fun τ ↦ u τ x) t :=
  rfl

section Bochner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The auxiliary Bochner functional $P(t, x) = \psi(\|\nabla u(t, x)\|^2) - 2F(u(t, x))$. -/
@[expose] def auxiliaryFunctional (ψ F : ℝ → ℝ) (u : ℝ → E → ℝ) (t : ℝ) (x : E) : ℝ :=
  ψ (‖∇ (u t) x‖ ^ 2) - 2 * F (u t x)

/-- Definitional unfolding of `auxiliaryFunctional`. -/
theorem auxiliaryFunctional_def (ψ F : ℝ → ℝ) (u : ℝ → E → ℝ) (t : ℝ) (x : E) :
    auxiliaryFunctional ψ F u t x = ψ (‖∇ (u t) x‖ ^ 2) - 2 * F (u t x) :=
  rfl

/-- Left-hand side $\mathrm{tr}(A(\Phi, \nabla u(x)) \circ H_u(x)) = a_{ij}(\nabla u) u_{ij}$
of the quasilinear parabolic equation (2). -/
@[expose] def quasilinearParabolicLHS (Φ : ℝ → ℝ) (u : E → ℝ) (x : E) : ℝ :=
  LinearMap.trace ℝ E
    ((diffusionOp Φ (∇ u x)).toLinearMap ∘ₗ (hessianOperator u x).toLinearMap)

/-- Definitional unfolding of `quasilinearParabolicLHS`. -/
theorem quasilinearParabolicLHS_def (Φ : ℝ → ℝ) (u : E → ℝ) (x : E) :
    quasilinearParabolicLHS Φ u x =
      LinearMap.trace ℝ E
        ((diffusionOp Φ (∇ u x)).toLinearMap ∘ₗ (hessianOperator u x).toLinearMap) :=
  rfl

/-- Left-hand side $\mathrm{tr}(D(\Phi, \nabla u(x)) \circ H_u(x)) = d_{ij} u_{ij}$ of the
normalized parabolic equation (4). -/
@[expose] def normalizedParabolicLHS (Φ : ℝ → ℝ) (u : E → ℝ) (x : E) : ℝ :=
  LinearMap.trace ℝ E
    ((normalizedDiffusionOp Φ (∇ u x)).toLinearMap ∘ₗ (hessianOperator u x).toLinearMap)

/-- Definitional unfolding of `normalizedParabolicLHS`. -/
theorem normalizedParabolicLHS_def (Φ : ℝ → ℝ) (u : E → ℝ) (x : E) :
    normalizedParabolicLHS Φ u x =
      LinearMap.trace ℝ E
        ((normalizedDiffusionOp Φ (∇ u x)).toLinearMap ∘ₗ (hessianOperator u x).toLinearMap) :=
  rfl

/-- Relationship $d_{ij} u_{ij} = (a_{ij} u_{ij}) / \Lambda(\|\nabla u\|^2)$. -/
theorem normalizedParabolicLHS_eq_div (Φ : ℝ → ℝ) (u : E → ℝ) (x : E) :
    normalizedParabolicLHS Φ u x =
      quasilinearParabolicLHS Φ u x / structureFn Φ (‖∇ u x‖ ^ 2) := by
  have hop : (normalizedDiffusionOp Φ (∇ u x)).toLinearMap ∘ₗ (hessianOperator u x).toLinearMap =
      (structureFn Φ (‖∇ u x‖ ^ 2))⁻¹ •
        ((diffusionOp Φ (∇ u x)).toLinearMap ∘ₗ (hessianOperator u x).toLinearMap) := by
    ext w
    simp [normalizedDiffusionOp_apply]
  rw [normalizedParabolicLHS_def, hop, map_smul, smul_eq_mul, quasilinearParabolicLHS_def,
    div_eq_inv_mul]

/-- **Equation (4)**: dividing the quasilinear parabolic equation
$a_{ij}(\nabla u) u_{ij} = f(u) + \Phi'(\|\nabla u\|^2) u_t$ by $\Lambda(\|\nabla u\|^2) \ne 0$
yields $d_{ij} u_{ij} = \frac{f(u)}{\Lambda} + \frac{\Phi'}{\Lambda} u_t$. -/
theorem normalizedParabolicPDE {Φ f : ℝ → ℝ} {u : ℝ → E → ℝ} {t : ℝ} {x : E}
    (hpde : quasilinearParabolicLHS Φ (u t) x =
      f (u t x) + deriv Φ (‖∇ (u t) x‖ ^ 2) * timeDeriv u t x)
    (hΛ : structureFn Φ (‖∇ (u t) x‖ ^ 2) ≠ 0) :
    normalizedParabolicLHS Φ (u t) x =
      f (u t x) / structureFn Φ (‖∇ (u t) x‖ ^ 2) +
        (deriv Φ (‖∇ (u t) x‖ ^ 2) / structureFn Φ (‖∇ (u t) x‖ ^ 2)) *
          timeDeriv u t x := by
  rw [normalizedParabolicLHS_eq_div, hpde]
  field_simp [hΛ]

/-! ### First derivatives of $P$ (Equations (6)--(7), (11)--(12), (38)--(39)) -/

/-- Spatial Fréchet derivative of $P(t, \cdot)$ at $x$ when $\psi' = \Lambda$ and $F' = f$. -/
theorem hasFDerivAt_auxiliaryFunctional_space {Φ f ψ F : ℝ → ℝ} {u : ℝ → E → ℝ} {t : ℝ} {x : E}
    (hu : ContDiffAt ℝ 2 (u t) x)
    (hψ : HasDerivAt ψ (structureFn Φ (‖∇ (u t) x‖ ^ 2)) (‖∇ (u t) x‖ ^ 2))
    (hF : HasDerivAt F (f (u t x)) (u t x)) :
    HasFDerivAt (auxiliaryFunctional ψ F u t)
      (innerSL ℝ ((2 * structureFn Φ (‖∇ (u t) x‖ ^ 2)) • hessianOperator (u t) x (∇ (u t) x) -
        (2 * f (u t x)) • ∇ (u t) x)) x := by
  have hg : HasFDerivAt (∇ (u t)) (hessianOperator (u t) x) x := hu.hasFDerivAt_gradient
  have hnormsq : HasFDerivAt (fun y ↦ ‖∇ (u t) y‖ ^ 2)
      ((2 : ℝ) • ((innerSL ℝ (∇ (u t) x)).comp (hessianOperator (u t) x))) x := by
    have hn2 := hg.norm_sq
    convert hn2 using 1
    ext w
    simp [two_smul]
  have h1 : HasFDerivAt (ψ ∘ fun y ↦ ‖∇ (u t) y‖ ^ 2)
      (structureFn Φ (‖∇ (u t) x‖ ^ 2) •
        ((2 : ℝ) • ((innerSL ℝ (∇ (u t) x)).comp (hessianOperator (u t) x)))) x :=
    HasDerivAt.comp_hasFDerivAt x hψ hnormsq
  have hfu : HasFDerivAt (u t) (innerSL ℝ (∇ (u t) x)) x := by
    have hgrad : HasGradientAt (u t) (∇ (u t) x) x :=
      (hu.differentiableAt (by norm_num)).hasGradientAt
    exact hasGradientAt_iff_hasFDerivAt.mp hgrad
  have h2 : HasFDerivAt (fun y ↦ 2 * F (u t y))
      ((2 : ℝ) • (f (u t x) • innerSL ℝ (∇ (u t) x))) x :=
    (HasDerivAt.comp_hasFDerivAt x hF hfu).const_mul (2 : ℝ)
  have hsub := h1.sub h2
  have heq_fn : (ψ ∘ fun y ↦ ‖∇ (u t) y‖ ^ 2) - (fun y ↦ 2 * F (u t y)) =
      auxiliaryFunctional ψ F u t :=
    rfl
  have heq_df : structureFn Φ (‖∇ (u t) x‖ ^ 2) •
        ((2 : ℝ) • ((innerSL ℝ (∇ (u t) x)).comp (hessianOperator (u t) x))) -
      (2 : ℝ) • (f (u t x) • innerSL ℝ (∇ (u t) x)) =
      innerSL ℝ ((2 * structureFn Φ (‖∇ (u t) x‖ ^ 2)) • hessianOperator (u t) x (∇ (u t) x) -
        (2 * f (u t x)) • ∇ (u t) x) := by
    ext w
    have hsymm : ⟪hessianOperator (u t) x (∇ (u t) x), w⟫_ℝ =
        ⟪∇ (u t) x, hessianOperator (u t) x w⟫_ℝ := by
      rw [inner_hessianOperator_left, real_inner_comm, inner_hessianOperator_left]
      exact (hu.isSymmSndFDerivAt (by norm_num)).eq (∇ (u t) x) w
    simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      inner_sub_left, inner_smul_left, RCLike.conj_to_real, hsymm, smul_eq_mul]
    ring
  rwa [heq_fn, heq_df] at hsub

/-- **Equation (6)**: spatial gradient
$\nabla P(t, x) = 2\Lambda(\|\nabla u\|^2) H_u(\nabla u) - 2f(u)\nabla u$. -/
theorem gradient_auxiliaryFunctional {Φ f ψ F : ℝ → ℝ} {u : ℝ → E → ℝ} {t : ℝ} {x : E}
    (hu : ContDiffAt ℝ 2 (u t) x)
    (hψ : HasDerivAt ψ (structureFn Φ (‖∇ (u t) x‖ ^ 2)) (‖∇ (u t) x‖ ^ 2))
    (hF : HasDerivAt F (f (u t x)) (u t x)) :
    ∇ (auxiliaryFunctional ψ F u t) x =
      (2 * structureFn Φ (‖∇ (u t) x‖ ^ 2)) • hessianOperator (u t) x (∇ (u t) x) -
        (2 * f (u t x)) • ∇ (u t) x :=
  (hasGradientAt_iff_hasFDerivAt.mpr (hasFDerivAt_auxiliaryFunctional_space hu hψ hF)).gradient

/-- **Equation (7)**: time derivative
$P_t(t, x) = 2\Lambda(\|\nabla u\|^2)\langle \nabla u_t, \nabla u\rangle - 2f(u) u_t$. -/
theorem timeDeriv_auxiliaryFunctional {Φ f ψ F : ℝ → ℝ} {u : ℝ → E → ℝ} {t : ℝ} {x : E}
    (hut : DifferentiableAt ℝ (fun τ ↦ u τ x) t)
    (hgradt : HasDerivAt (fun τ ↦ ∇ (u τ) x) (∇ (timeDeriv u t) x) t)
    (hψ : HasDerivAt ψ (structureFn Φ (‖∇ (u t) x‖ ^ 2)) (‖∇ (u t) x‖ ^ 2))
    (hF : HasDerivAt F (f (u t x)) (u t x)) :
    timeDeriv (auxiliaryFunctional ψ F u) t x =
      2 * structureFn Φ (‖∇ (u t) x‖ ^ 2) * ⟪∇ (timeDeriv u t) x, ∇ (u t) x⟫_ℝ -
        2 * f (u t x) * timeDeriv u t x := by
  have hnormsq : HasDerivAt (fun τ ↦ ‖∇ (u τ) x‖ ^ 2)
      ((2 : ℝ) * ⟪∇ (u t) x, ∇ (timeDeriv u t) x⟫_ℝ) t := by
    have hn2 := hgradt.norm_sq
    simpa [nsmul_eq_mul] using hn2
  have h1 : HasDerivAt (fun τ ↦ ψ (‖∇ (u τ) x‖ ^ 2))
      (structureFn Φ (‖∇ (u t) x‖ ^ 2) *
        ((2 : ℝ) * ⟪∇ (u t) x, ∇ (timeDeriv u t) x⟫_ℝ)) t :=
    HasDerivAt.comp t hψ hnormsq
  have h2 : HasDerivAt (fun τ ↦ 2 * F (u τ x)) (2 * (f (u t x) * timeDeriv u t x)) t :=
    (HasDerivAt.comp t hF hut.hasDerivAt).const_mul 2
  have hsub : HasDerivAt (fun τ ↦ auxiliaryFunctional ψ F u τ x)
      (structureFn Φ (‖∇ (u t) x‖ ^ 2) * ((2 : ℝ) * ⟪∇ (u t) x, ∇ (timeDeriv u t) x⟫_ℝ) -
        2 * (f (u t x) * timeDeriv u t x)) t :=
    h1.sub h2
  rw [timeDeriv_def, hsub.deriv, real_inner_comm (∇ (u t) x)]
  ring

/-- Vector form of the spatial stationarity condition $\nabla P = 0$:
$H_u(\nabla u) = \frac{f(u)}{\Lambda(\|\nabla u\|^2)}\nabla u$ when
$\Lambda(\|\nabla u\|^2) \ne 0$. -/
theorem hessianOperator_gradient_of_gradient_auxiliaryFunctional_eq_zero
    {Φ f ψ F : ℝ → ℝ} {u : ℝ → E → ℝ} {t : ℝ} {x : E}
    (hu : ContDiffAt ℝ 2 (u t) x)
    (hψ : HasDerivAt ψ (structureFn Φ (‖∇ (u t) x‖ ^ 2)) (‖∇ (u t) x‖ ^ 2))
    (hF : HasDerivAt F (f (u t x)) (u t x))
    (hDP : ∇ (auxiliaryFunctional ψ F u t) x = 0)
    (hΛ : structureFn Φ (‖∇ (u t) x‖ ^ 2) ≠ 0) :
    hessianOperator (u t) x (∇ (u t) x) =
      (f (u t x) / structureFn Φ (‖∇ (u t) x‖ ^ 2)) • ∇ (u t) x := by
  have hgrad := gradient_auxiliaryFunctional hu hψ hF
  rw [hDP] at hgrad
  have heq : (2 * structureFn Φ (‖∇ (u t) x‖ ^ 2)) • hessianOperator (u t) x (∇ (u t) x) =
      (2 * f (u t x)) • ∇ (u t) x :=
    sub_eq_zero.mp hgrad.symm
  have h2Λ : 2 * structureFn Φ (‖∇ (u t) x‖ ^ 2) ≠ 0 := mul_ne_zero two_ne_zero hΛ
  calc
    hessianOperator (u t) x (∇ (u t) x)
      = ((2 * structureFn Φ (‖∇ (u t) x‖ ^ 2))⁻¹ *
          (2 * structureFn Φ (‖∇ (u t) x‖ ^ 2))) • hessianOperator (u t) x (∇ (u t) x) := by
          rw [inv_mul_cancel₀ h2Λ, one_smul]
    _ = (2 * structureFn Φ (‖∇ (u t) x‖ ^ 2))⁻¹ •
          ((2 * structureFn Φ (‖∇ (u t) x‖ ^ 2)) • hessianOperator (u t) x (∇ (u t) x)) := by
          rw [smul_smul]
    _ = (2 * structureFn Φ (‖∇ (u t) x‖ ^ 2))⁻¹ • ((2 * f (u t x)) • ∇ (u t) x) := by
          rw [heq]
    _ = (f (u t x) / structureFn Φ (‖∇ (u t) x‖ ^ 2)) • ∇ (u t) x := by
          rw [smul_smul]
          congr 1
          field_simp [hΛ]

/-- **Equations (11) and (39)**: at a spatial critical point $\nabla P = 0$ with
$\Lambda(\|\nabla u\|^2) \ne 0$,
$\Delta_\infty u = \langle H_u(\nabla u), \nabla u\rangle = \frac{f(u)}{\Lambda}\|\nabla u\|^2$. -/
theorem infinityLaplacian_of_gradient_auxiliaryFunctional_eq_zero
    {Φ f ψ F : ℝ → ℝ} {u : ℝ → E → ℝ} {t : ℝ} {x : E}
    (hu : ContDiffAt ℝ 2 (u t) x)
    (hψ : HasDerivAt ψ (structureFn Φ (‖∇ (u t) x‖ ^ 2)) (‖∇ (u t) x‖ ^ 2))
    (hF : HasDerivAt F (f (u t x)) (u t x))
    (hDP : ∇ (auxiliaryFunctional ψ F u t) x = 0)
    (hΛ : structureFn Φ (‖∇ (u t) x‖ ^ 2) ≠ 0) :
    infinityLaplacian (u t) x =
      (f (u t x) / structureFn Φ (‖∇ (u t) x‖ ^ 2)) * ‖∇ (u t) x‖ ^ 2 := by
  rw [infinityLaplacian_def,
    hessianOperator_gradient_of_gradient_auxiliaryFunctional_eq_zero hu hψ hF hDP hΛ,
    inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]

/-- **Equations (12) and (38)**: at a temporal critical point $P_t = 0$ with
$\Lambda(\|\nabla u\|^2) \ne 0$,
$\langle \nabla u_t, \nabla u\rangle = \frac{f(u)}{\Lambda} u_t$. -/
theorem inner_gradient_timeDeriv_of_timeDeriv_auxiliaryFunctional_eq_zero
    {Φ f ψ F : ℝ → ℝ} {u : ℝ → E → ℝ} {t : ℝ} {x : E}
    (hut : DifferentiableAt ℝ (fun τ ↦ u τ x) t)
    (hgradt : HasDerivAt (fun τ ↦ ∇ (u τ) x) (∇ (timeDeriv u t) x) t)
    (hψ : HasDerivAt ψ (structureFn Φ (‖∇ (u t) x‖ ^ 2)) (‖∇ (u t) x‖ ^ 2))
    (hF : HasDerivAt F (f (u t x)) (u t x))
    (hPt : timeDeriv (auxiliaryFunctional ψ F u) t x = 0)
    (hΛ : structureFn Φ (‖∇ (u t) x‖ ^ 2) ≠ 0) :
    ⟪∇ (timeDeriv u t) x, ∇ (u t) x⟫_ℝ =
      (f (u t x) / structureFn Φ (‖∇ (u t) x‖ ^ 2)) * timeDeriv u t x := by
  have ht := timeDeriv_auxiliaryFunctional hut hgradt hψ hF
  rw [hPt] at ht
  have heq : 2 * structureFn Φ (‖∇ (u t) x‖ ^ 2) * ⟪∇ (timeDeriv u t) x, ∇ (u t) x⟫_ℝ =
      2 * f (u t x) * timeDeriv u t x :=
    sub_eq_zero.mp ht.symm
  have h2Λ : 2 * structureFn Φ (‖∇ (u t) x‖ ^ 2) ≠ 0 := mul_ne_zero two_ne_zero hΛ
  calc
    ⟪∇ (timeDeriv u t) x, ∇ (u t) x⟫_ℝ
      = (2 * structureFn Φ (‖∇ (u t) x‖ ^ 2) * ⟪∇ (timeDeriv u t) x, ∇ (u t) x⟫_ℝ) /
          (2 * structureFn Φ (‖∇ (u t) x‖ ^ 2)) := by
          rw [mul_div_cancel_left₀ _ h2Λ]
    _ = (2 * f (u t x) * timeDeriv u t x) / (2 * structureFn Φ (‖∇ (u t) x‖ ^ 2)) := by
          rw [heq]
    _ = (f (u t x) / structureFn Φ (‖∇ (u t) x‖ ^ 2)) * timeDeriv u t x := by
          field_simp [hΛ]

/-! ### Structure divergence identity (Equations (14)--(16) and (35)--(40)) -/

/-- The contracted divergence $\sum_{i,j} (\partial_j d_{ij})(\nabla u(x)) u_i(x)$ of the
normalized diffusion operator $D(\Phi, \nabla u)$, evaluated as the trace of the derivative of
$y \mapsto D(\Phi, \nabla u(y))(\nabla u(x))$ at $y = x$. -/
@[expose] def normalizedDiffusionDivInner (Φ : ℝ → ℝ) (u : E → ℝ) (x : E) : ℝ :=
  LinearMap.trace ℝ E
    (fderiv ℝ (fun y ↦ normalizedDiffusionOp Φ (∇ u y) (∇ u x)) x).toLinearMap

/-- Definitional unfolding of `normalizedDiffusionDivInner`. -/
theorem normalizedDiffusionDivInner_def (Φ : ℝ → ℝ) (u : E → ℝ) (x : E) :
    normalizedDiffusionDivInner Φ u x =
      LinearMap.trace ℝ E
        (fderiv ℝ (fun y ↦ normalizedDiffusionOp Φ (∇ u y) (∇ u x)) x).toLinearMap :=
  rfl

/-- **Equations (14) and (35)**: the structure divergence identity
$d_{ij,j} u_i = \frac{2\Phi''(\|\nabla u\|^2)}{\Lambda(\|\nabla u\|^2)}
\big(\|\nabla u\|^2 \Delta u - \Delta_\infty u\big)$. -/
theorem normalizedDiffusionDivInner_eq {Φ : ℝ → ℝ} {u : E → ℝ} {x : E}
    (hu : ContDiffAt ℝ 2 u x)
    (hΦ : ContDiffAt ℝ 3 Φ (‖∇ u x‖ ^ 2))
    (hΛ : structureFn Φ (‖∇ u x‖ ^ 2) ≠ 0) :
    normalizedDiffusionDivInner Φ u x =
      (2 * deriv (deriv Φ) (‖∇ u x‖ ^ 2) / structureFn Φ (‖∇ u x‖ ^ 2)) *
        (‖∇ u x‖ ^ 2 * Δ u x - infinityLaplacian u x) := by
  let v₀ : E := ∇ u x
  let H : E →L[ℝ] E := hessianOperator u x
  let α : ℝ → ℝ := fun s ↦ 2 * deriv (deriv Φ) s / structureFn Φ s
  let β : ℝ → ℝ := fun s ↦ deriv Φ s / structureFn Φ s
  have hΦ'3 : ContDiffAt ℝ 2 (deriv Φ) (‖v₀‖ ^ 2) :=
    (hΦ.fderiv_right (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)).clm_apply contDiffAt_const
  have hΦ''3 : ContDiffAt ℝ 1 (deriv (deriv Φ)) (‖v₀‖ ^ 2) :=
    (hΦ'3.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiffAt_const
  have hΛ_cont : ContDiffAt ℝ 1 (structureFn Φ) (‖v₀‖ ^ 2) := by
    have hΛ_fn : structureFn Φ = fun s ↦ 2 * s * deriv (deriv Φ) s + deriv Φ s :=
      funext (structureFn_def Φ)
    rw [hΛ_fn]
    exact ((contDiffAt_const.mul contDiffAt_id).mul hΦ''3).add
      (hΦ'3.of_le one_le_two)
  have hα_diff : DifferentiableAt ℝ α (‖v₀‖ ^ 2) :=
    ((contDiffAt_const.mul hΦ''3).differentiableAt one_ne_zero).div
      (hΛ_cont.differentiableAt one_ne_zero) hΛ
  have hβ_diff : DifferentiableAt ℝ β (‖v₀‖ ^ 2) :=
    ((hΦ'3.of_le one_le_two).differentiableAt one_ne_zero).div
      (hΛ_cont.differentiableAt one_ne_zero) hΛ
  have hg : HasFDerivAt (∇ u) H x := hu.hasFDerivAt_gradient
  have hnormsq : HasFDerivAt (fun y ↦ ‖∇ u y‖ ^ 2)
      ((2 : ℝ) • ((innerSL ℝ v₀).comp H)) x := by
    have hn2 := hg.norm_sq
    convert hn2 using 1
    ext w
    simp [two_smul, v₀, H]
  have hα_fderiv : HasFDerivAt (α ∘ fun y ↦ ‖∇ u y‖ ^ 2)
      (deriv α (‖v₀‖ ^ 2) • ((2 : ℝ) • ((innerSL ℝ v₀).comp H))) x :=
    HasDerivAt.comp_hasFDerivAt x hα_diff.hasDerivAt hnormsq
  have hβ_fderiv : HasFDerivAt (β ∘ fun y ↦ ‖∇ u y‖ ^ 2)
      (deriv β (‖v₀‖ ^ 2) • ((2 : ℝ) • ((innerSL ℝ v₀).comp H))) x :=
    HasDerivAt.comp_hasFDerivAt x hβ_diff.hasDerivAt hnormsq
  have hinner : HasFDerivAt (fun y ↦ ⟪∇ u y, v₀⟫_ℝ) ((innerSL ℝ v₀).comp H) x := by
    have hi : HasFDerivAt (fun y ↦ ⟪v₀, ∇ u y⟫_ℝ) ((innerSL ℝ v₀).comp H) x :=
      (innerSL ℝ v₀).hasFDerivAt.comp x hg
    convert hi using 1
    ext y
    exact real_inner_comm v₀ (∇ u y)
  have hfun : (fun y ↦ normalizedDiffusionOp Φ (∇ u y) v₀) =
      fun y ↦ ((α (‖∇ u y‖ ^ 2) * ⟪∇ u y, v₀⟫_ℝ) • ∇ u y) + β (‖∇ u y‖ ^ 2) • v₀ := by
    ext y
    simp only [normalizedDiffusionOp_apply, diffusionOp_apply, α, β, smul_add, smul_smul,
      div_eq_inv_mul]
    congr 1
    congr 1
    ring
  have hmul : HasFDerivAt (fun y ↦ α (‖∇ u y‖ ^ 2) * ⟪∇ u y, v₀⟫_ℝ)
      (α (‖v₀‖ ^ 2) • ((innerSL ℝ v₀).comp H) +
        ⟪v₀, v₀⟫_ℝ • (deriv α (‖v₀‖ ^ 2) • ((2 : ℝ) • ((innerSL ℝ v₀).comp H)))) x := by
    have hm := hα_fderiv.mul hinner
    have heq : (α ∘ fun y ↦ ‖∇ u y‖ ^ 2) x • ((innerSL ℝ v₀).comp H) +
        ⟪∇ u x, v₀⟫_ℝ • (deriv α (‖v₀‖ ^ 2) • ((2 : ℝ) • ((innerSL ℝ v₀).comp H))) =
        α (‖v₀‖ ^ 2) • ((innerSL ℝ v₀).comp H) +
          ⟪v₀, v₀⟫_ℝ • (deriv α (‖v₀‖ ^ 2) • ((2 : ℝ) • ((innerSL ℝ v₀).comp H))) := by
      ext w
      simp [v₀]
    rwa [heq] at hm
  have hterm1 : HasFDerivAt (fun y ↦ (α (‖∇ u y‖ ^ 2) * ⟪∇ u y, v₀⟫_ℝ) • ∇ u y)
      ((α (‖v₀‖ ^ 2) * ⟪v₀, v₀⟫_ℝ) • H +
        (α (‖v₀‖ ^ 2) • ((innerSL ℝ v₀).comp H) +
          ⟪v₀, v₀⟫_ℝ • (deriv α (‖v₀‖ ^ 2) • ((2 : ℝ) • ((innerSL ℝ v₀).comp H)))).smulRight
          v₀) x :=
    hmul.smul hg
  have hterm2 : HasFDerivAt (fun y ↦ β (‖∇ u y‖ ^ 2) • v₀)
      ((deriv β (‖v₀‖ ^ 2) • ((2 : ℝ) • ((innerSL ℝ v₀).comp H))).smulRight v₀) x :=
    hβ_fderiv.smul_const v₀
  have htot : HasFDerivAt (fun y ↦ ((α (‖∇ u y‖ ^ 2) * ⟪∇ u y, v₀⟫_ℝ) • ∇ u y) +
        β (‖∇ u y‖ ^ 2) • v₀)
      (((α (‖v₀‖ ^ 2) * ⟪v₀, v₀⟫_ℝ) • H +
        (α (‖v₀‖ ^ 2) • ((innerSL ℝ v₀).comp H) +
          ⟪v₀, v₀⟫_ℝ • (deriv α (‖v₀‖ ^ 2) • ((2 : ℝ) • ((innerSL ℝ v₀).comp H)))).smulRight
          v₀) +
        (deriv β (‖v₀‖ ^ 2) • ((2 : ℝ) • ((innerSL ℝ v₀).comp H))).smulRight v₀) x :=
    hterm1.add hterm2
  rw [normalizedDiffusionDivInner_def]
  change LinearMap.trace ℝ E
    (fderiv ℝ (fun y ↦ normalizedDiffusionOp Φ (∇ u y) v₀) x).toLinearMap = _
  rw [hfun, htot.fderiv]
  have hsum_id : ∀ᶠ s in 𝓝 (‖v₀‖ ^ 2), s * α s + β s = 1 := by
    have hΛ_ev : ∀ᶠ s in 𝓝 (‖v₀‖ ^ 2), structureFn Φ s ≠ 0 :=
      hΛ_cont.continuousAt.eventually_ne hΛ
    filter_upwards [hΛ_ev] with s hs
    simp only [α, β, structureFn_def] at hs ⊢
    field_simp [hs]
    have hs' : s * 2 * deriv (deriv Φ) s + deriv Φ s ≠ 0 := by
      simpa [mul_comm] using hs
    exact div_self hs'
  have hderiv_sum : (‖v₀‖ ^ 2) * deriv α (‖v₀‖ ^ 2) + α (‖v₀‖ ^ 2) + deriv β (‖v₀‖ ^ 2) = 0 := by
    have hd1 : HasDerivAt (fun s ↦ s * α s + β s)
        (1 * α (‖v₀‖ ^ 2) + (‖v₀‖ ^ 2) * deriv α (‖v₀‖ ^ 2) + deriv β (‖v₀‖ ^ 2))
        (‖v₀‖ ^ 2) :=
      ((hasDerivAt_id (‖v₀‖ ^ 2)).mul hα_diff.hasDerivAt).add hβ_diff.hasDerivAt
    have hd0 : deriv (fun s ↦ s * α s + β s) (‖v₀‖ ^ 2) = 0 := by
      rw [Filter.EventuallyEq.deriv_eq hsum_id]
      simp
    rw [hd1.deriv] at hd0
    linarith
  have htr_smul : ∀ (L : E →L[ℝ] ℝ),
      LinearMap.trace ℝ E (L.smulRight v₀).toLinearMap = L v₀ := by
    intro L
    let b := stdOrthonormalBasis ℝ E
    rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis]
    simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.smulRight_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply, inner_smul_right]
    have hsum : ∑ i, L (b i) * ⟪b i, v₀⟫_ℝ = L (∑ i, ⟪b i, v₀⟫_ℝ • b i) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    have hv : ∑ i, ⟪b i, v₀⟫_ℝ • b i = v₀ := by
      simpa only [OrthonormalBasis.repr_apply_apply] using b.sum_repr v₀
    rw [hsum, hv]
  have htrH : LinearMap.trace ℝ E H.toLinearMap = Δ u x := by
    rw [TauCeti.laplacian_eq_trace_iteratedGradientChain_one, iteratedGradientChain_succ,
      iteratedGradientChain_zero, fderiv_gradient]
  simp only [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul,
    map_add, map_smul, smul_eq_mul, htrH, htr_smul,
    add_apply, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    real_inner_self_eq_norm_sq, infinityLaplacian_def]
  have hcoeff : α (‖v₀‖ ^ 2) + ‖v₀‖ ^ 2 * (deriv α (‖v₀‖ ^ 2) * 2) +
      deriv β (‖v₀‖ ^ 2) * 2 = -α (‖v₀‖ ^ 2) := by
    linarith
  have hlin : (α (‖v₀‖ ^ 2) * ‖v₀‖ ^ 2) * Δ u x +
      (α (‖v₀‖ ^ 2) * ⟪v₀, H v₀⟫_ℝ +
        ‖v₀‖ ^ 2 * (deriv α (‖v₀‖ ^ 2) * (2 * ⟪v₀, H v₀⟫_ℝ))) +
      deriv β (‖v₀‖ ^ 2) * (2 * ⟪v₀, H v₀⟫_ℝ) =
      α (‖v₀‖ ^ 2) * (‖v₀‖ ^ 2 * Δ u x - ⟪H v₀, v₀⟫_ℝ) := by
    have hHsymm : ⟪v₀, H v₀⟫_ℝ = ⟪H v₀, v₀⟫_ℝ := real_inner_comm _ _
    rw [hHsymm]
    calc
      (α (‖v₀‖ ^ 2) * ‖v₀‖ ^ 2) * Δ u x +
          (α (‖v₀‖ ^ 2) * ⟪H v₀, v₀⟫_ℝ +
            ‖v₀‖ ^ 2 * (deriv α (‖v₀‖ ^ 2) * (2 * ⟪H v₀, v₀⟫_ℝ))) +
          deriv β (‖v₀‖ ^ 2) * (2 * ⟪H v₀, v₀⟫_ℝ)
        = (α (‖v₀‖ ^ 2) * ‖v₀‖ ^ 2) * Δ u x +
            (α (‖v₀‖ ^ 2) + ‖v₀‖ ^ 2 * (deriv α (‖v₀‖ ^ 2) * 2) +
              deriv β (‖v₀‖ ^ 2) * 2) * ⟪H v₀, v₀⟫_ℝ := by ring
      _ = (α (‖v₀‖ ^ 2) * ‖v₀‖ ^ 2) * Δ u x + (-α (‖v₀‖ ^ 2)) * ⟪H v₀, v₀⟫_ℝ := by rw [hcoeff]
      _ = α (‖v₀‖ ^ 2) * (‖v₀‖ ^ 2 * Δ u x - ⟪H v₀, v₀⟫_ℝ) := by ring
  simpa only [α, v₀, H] using hlin

/-- **Equations (15)--(16) and (36)--(40)**: under the quasilinear parabolic PDE
$2\Phi''\Delta_\infty u + \Phi' \Delta u = f(u) + \Phi' u_t$ and the spatial critical point
condition $\nabla P = 0$ ($\Delta_\infty u = \frac{f(u)}{\Lambda}\|\nabla u\|^2$), the structure
divergence simplifies to $d_{ij,j} u_i = \frac{2\Phi''(\|\nabla u\|^2)\|\nabla u\|^2}{\Lambda}
u_t$ whenever $\Phi'(\|\nabla u\|^2) \ne 0$ and $\Lambda(\|\nabla u\|^2) \ne 0$. -/
theorem normalizedDiffusionDivInner_eq_of_stationary
    {Φ f ψ F : ℝ → ℝ} {u : ℝ → E → ℝ} {t : ℝ} {x : E}
    (hu : ContDiffAt ℝ 2 (u t) x)
    (hΦ : ContDiffAt ℝ 3 Φ (‖∇ (u t) x‖ ^ 2))
    (hψ : HasDerivAt ψ (structureFn Φ (‖∇ (u t) x‖ ^ 2)) (‖∇ (u t) x‖ ^ 2))
    (hF : HasDerivAt F (f (u t x)) (u t x))
    (hpde : quasilinearParabolicLHS Φ (u t) x =
      f (u t x) + deriv Φ (‖∇ (u t) x‖ ^ 2) * timeDeriv u t x)
    (hDP : ∇ (auxiliaryFunctional ψ F u t) x = 0)
    (hΦ' : deriv Φ (‖∇ (u t) x‖ ^ 2) ≠ 0)
    (hΛ : structureFn Φ (‖∇ (u t) x‖ ^ 2) ≠ 0) :
    normalizedDiffusionDivInner Φ (u t) x =
      (2 * deriv (deriv Φ) (‖∇ (u t) x‖ ^ 2) * ‖∇ (u t) x‖ ^ 2 /
        structureFn Φ (‖∇ (u t) x‖ ^ 2)) * timeDeriv u t x := by
  rw [normalizedDiffusionDivInner_eq hu hΦ hΛ]
  have h11 := infinityLaplacian_of_gradient_auxiliaryFunctional_eq_zero hu hψ hF hDP hΛ
  have h15 : deriv Φ (‖∇ (u t) x‖ ^ 2) * Δ (u t) x =
      f (u t x) + deriv Φ (‖∇ (u t) x‖ ^ 2) * timeDeriv u t x -
        2 * deriv (deriv Φ) (‖∇ (u t) x‖ ^ 2) * infinityLaplacian (u t) x := by
    have htr := trace_diffusionOp_comp_hessianOperator Φ (u t) x
    rw [← quasilinearParabolicLHS_def, hpde] at htr
    linarith
  have hΔ : ‖∇ (u t) x‖ ^ 2 * Δ (u t) x - infinityLaplacian (u t) x =
      ‖∇ (u t) x‖ ^ 2 * timeDeriv u t x := by
    have hmul : deriv Φ (‖∇ (u t) x‖ ^ 2) *
        (‖∇ (u t) x‖ ^ 2 * Δ (u t) x - infinityLaplacian (u t) x) =
        deriv Φ (‖∇ (u t) x‖ ^ 2) * (‖∇ (u t) x‖ ^ 2 * timeDeriv u t x) := by
      have hΛ_def : structureFn Φ (‖∇ (u t) x‖ ^ 2) =
          2 * ‖∇ (u t) x‖ ^ 2 * deriv (deriv Φ) (‖∇ (u t) x‖ ^ 2) +
            deriv Φ (‖∇ (u t) x‖ ^ 2) :=
        structureFn_def _ _
      have h11' : structureFn Φ (‖∇ (u t) x‖ ^ 2) * infinityLaplacian (u t) x =
          f (u t x) * ‖∇ (u t) x‖ ^ 2 := by
        rw [h11]
        field_simp [hΛ]
      calc
        deriv Φ (‖∇ (u t) x‖ ^ 2) *
            (‖∇ (u t) x‖ ^ 2 * Δ (u t) x - infinityLaplacian (u t) x)
          = ‖∇ (u t) x‖ ^ 2 * (deriv Φ (‖∇ (u t) x‖ ^ 2) * Δ (u t) x) -
              deriv Φ (‖∇ (u t) x‖ ^ 2) * infinityLaplacian (u t) x := by ring
        _ = ‖∇ (u t) x‖ ^ 2 * (f (u t x) + deriv Φ (‖∇ (u t) x‖ ^ 2) * timeDeriv u t x -
              2 * deriv (deriv Φ) (‖∇ (u t) x‖ ^ 2) * infinityLaplacian (u t) x) -
              deriv Φ (‖∇ (u t) x‖ ^ 2) * infinityLaplacian (u t) x := by rw [h15]
        _ = f (u t x) * ‖∇ (u t) x‖ ^ 2 +
              deriv Φ (‖∇ (u t) x‖ ^ 2) * (‖∇ (u t) x‖ ^ 2 * timeDeriv u t x) -
              (2 * ‖∇ (u t) x‖ ^ 2 * deriv (deriv Φ) (‖∇ (u t) x‖ ^ 2) +
                deriv Φ (‖∇ (u t) x‖ ^ 2)) * infinityLaplacian (u t) x := by ring
        _ = f (u t x) * ‖∇ (u t) x‖ ^ 2 +
              deriv Φ (‖∇ (u t) x‖ ^ 2) * (‖∇ (u t) x‖ ^ 2 * timeDeriv u t x) -
              structureFn Φ (‖∇ (u t) x‖ ^ 2) * infinityLaplacian (u t) x := by rw [← hΛ_def]
        _ = deriv Φ (‖∇ (u t) x‖ ^ 2) * (‖∇ (u t) x‖ ^ 2 * timeDeriv u t x) := by
              rw [h11']
              ring
    exact mul_left_cancel₀ hΦ' hmul
  rw [hΔ]
  ring

/-- **Equations (5) and (32)**: differentiating the quasilinear parabolic equation
$a_{ij}(\nabla u) u_{ij} = f(u) + \Phi'(\|\nabla u\|^2) u_t$ in direction $w$ yields
$\mathrm{div}(A(\Phi, \nabla u) \cdot H_u w) = f'(u)\langle \nabla u, w\rangle +
\Phi'\langle \nabla u_t, w\rangle + 2\Phi''\langle H_u(\nabla u), w\rangle u_t$. -/
@[expose] def fluxDivDirection (Φ : ℝ → ℝ) (u : E → ℝ) (x w : E) : ℝ :=
  LinearMap.trace ℝ E
    (fderiv ℝ (fun y ↦ diffusionOp Φ (∇ u y) (hessianOperator u y w)) x).toLinearMap

/-- Definitional unfolding of `fluxDivDirection`. -/
theorem fluxDivDirection_def (Φ : ℝ → ℝ) (u : E → ℝ) (x w : E) :
    fluxDivDirection Φ u x w =
      LinearMap.trace ℝ E
        (fderiv ℝ (fun y ↦ diffusionOp Φ (∇ u y) (hessianOperator u y w)) x).toLinearMap :=
  rfl

omit [FiniteDimensional ℝ E] in
private lemma differentiableAt_pi_iff_of_orthonormalBasis {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) {g : E → E} {x : E} :
    DifferentiableAt ℝ g x ↔ ∀ j, DifferentiableAt ℝ (fun y ↦ ⟪g y, b j⟫_ℝ) x := by
  constructor
  · intro hg j
    have hi := (innerSL ℝ (b j)).differentiableAt.comp x hg
    convert hi using 1
    ext y
    exact real_inner_comm (b j) (g y)
  · intro hcoord
    have heq : g = fun y ↦ ∑ j, ⟪b j, g y⟫_ℝ • b j := by
      ext y
      simpa only [OrthonormalBasis.repr_apply_apply] using (b.sum_repr (g y)).symm
    rw [heq]
    have hsum : DifferentiableAt ℝ (∑ j, fun y ↦ ⟪b j, g y⟫_ℝ • b j) x := by
      refine DifferentiableAt.sum fun j _ ↦ ?_
      have hj : DifferentiableAt ℝ (fun y ↦ ⟪b j, g y⟫_ℝ) x := by
        convert hcoord j using 1
        ext y; exact real_inner_comm (g y) (b j)
      exact hj.smul_const (b j)
    convert hsum using 1
    ext y
    simp [Finset.sum_apply]

/-- Commutation of differentiation and divergence:
$\mathrm{div}(A(\Phi, \nabla u) \cdot H_u w)(x) =
D_x(\mathrm{tr}(A(\Phi, \nabla u) \circ H_u))(x)(w)$. -/
theorem fluxDivDirection_eq_fderiv {Φ : ℝ → ℝ} {u : E → ℝ} {x : E}
    (hu : ContDiffAt ℝ 3 u x) (hΦ : ContDiffAt ℝ 3 Φ (‖∇ u x‖ ^ 2)) (w : E) :
    fluxDivDirection Φ u x w = fderiv ℝ (quasilinearParabolicLHS Φ u) x w := by
  let b := stdOrthonormalBasis ℝ E
  let v₀ : E := ∇ u x
  let H : E →L[ℝ] E := hessianOperator u x
  have hΦ'3 : ContDiffAt ℝ 2 (deriv Φ) (‖v₀‖ ^ 2) :=
    (hΦ.fderiv_right (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)).clm_apply contDiffAt_const
  have hΦ''3 : ContDiffAt ℝ 1 (deriv (deriv Φ)) (‖v₀‖ ^ 2) :=
    (hΦ'3.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiffAt_const
  have hg : HasFDerivAt (∇ u) H x :=
    (hu.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).hasFDerivAt_gradient
  have hnormsq : HasFDerivAt (fun y ↦ ‖∇ u y‖ ^ 2)
      ((2 : ℝ) • ((innerSL ℝ v₀).comp H)) x := by
    have hn2 := hg.norm_sq
    convert hn2 using 1
    ext z
    simp [two_smul, v₀, H]
  have hΦ''_fderiv : HasFDerivAt (deriv (deriv Φ) ∘ fun y ↦ ‖∇ u y‖ ^ 2)
      (deriv (deriv (deriv Φ)) (‖v₀‖ ^ 2) •
        ((2 : ℝ) • ((innerSL ℝ v₀).comp H))) x :=
    HasDerivAt.comp_hasFDerivAt x (hΦ''3.differentiableAt one_ne_zero).hasDerivAt hnormsq
  have hΦ'_fderiv : HasFDerivAt (deriv Φ ∘ fun y ↦ ‖∇ u y‖ ^ 2)
      (deriv (deriv Φ) (‖v₀‖ ^ 2) •
        ((2 : ℝ) • ((innerSL ℝ v₀).comp H))) x :=
    HasDerivAt.comp_hasFDerivAt x ((hΦ'3.of_le one_le_two).differentiableAt one_ne_zero).hasDerivAt
      hnormsq
  have ha_entry : ∀ i j,
      HasFDerivAt (fun y ↦ ⟪diffusionOp Φ (∇ u y) (b i), b j⟫_ℝ)
        ((4 * deriv (deriv (deriv Φ)) (‖v₀‖ ^ 2) * ⟪v₀, b i⟫_ℝ * ⟪v₀, b j⟫_ℝ) •
            ((innerSL ℝ v₀).comp H) +
          (2 * deriv (deriv Φ) (‖v₀‖ ^ 2) * ⟪v₀, b j⟫_ℝ) • ((innerSL ℝ (b i)).comp H) +
          (2 * deriv (deriv Φ) (‖v₀‖ ^ 2) * ⟪v₀, b i⟫_ℝ) • ((innerSL ℝ (b j)).comp H) +
          (2 * deriv (deriv Φ) (‖v₀‖ ^ 2) * ⟪b i, b j⟫_ℝ) • ((innerSL ℝ v₀).comp H)) x := by
    intro i j
    have hfun : (fun y ↦ ⟪diffusionOp Φ (∇ u y) (b i), b j⟫_ℝ) =
        fun y ↦ (2 * deriv (deriv Φ) (‖∇ u y‖ ^ 2) * ⟪∇ u y, b i⟫_ℝ) * ⟪∇ u y, b j⟫_ℝ +
          deriv Φ (‖∇ u y‖ ^ 2) * ⟪b i, b j⟫_ℝ := by
      ext y
      exact inner_diffusionOp Φ (∇ u y) (b i) (b j)
    have hbi : HasFDerivAt (fun y ↦ ⟪∇ u y, b i⟫_ℝ) ((innerSL ℝ (b i)).comp H) x := by
      have hi := (innerSL ℝ (b i)).hasFDerivAt.comp x hg
      convert hi using 1
      ext y
      exact real_inner_comm (b i) (∇ u y)
    have hbj : HasFDerivAt (fun y ↦ ⟪∇ u y, b j⟫_ℝ) ((innerSL ℝ (b j)).comp H) x := by
      have hj := (innerSL ℝ (b j)).hasFDerivAt.comp x hg
      convert hj using 1
      ext y
      exact real_inner_comm (b j) (∇ u y)
    have hp1 : HasFDerivAt (fun y ↦ (2 * deriv (deriv Φ) (‖∇ u y‖ ^ 2)) * ⟪∇ u y, b i⟫_ℝ)
        ((2 * deriv (deriv Φ) (‖v₀‖ ^ 2)) • ((innerSL ℝ (b i)).comp H) +
          ⟪v₀, b i⟫_ℝ • ((2 : ℝ) • (deriv (deriv (deriv Φ)) (‖v₀‖ ^ 2) •
            ((2 : ℝ) • ((innerSL ℝ v₀).comp H))))) x :=
      (hΦ''_fderiv.const_mul 2).mul hbi
    have hp2 : HasFDerivAt
        (fun y ↦ (2 * deriv (deriv Φ) (‖∇ u y‖ ^ 2) * ⟪∇ u y, b i⟫_ℝ) * ⟪∇ u y, b j⟫_ℝ)
        ((2 * deriv (deriv Φ) (‖v₀‖ ^ 2) * ⟪v₀, b i⟫_ℝ) • ((innerSL ℝ (b j)).comp H) +
          ⟪v₀, b j⟫_ℝ • ((2 * deriv (deriv Φ) (‖v₀‖ ^ 2)) • ((innerSL ℝ (b i)).comp H) +
            ⟪v₀, b i⟫_ℝ • ((2 : ℝ) • (deriv (deriv (deriv Φ)) (‖v₀‖ ^ 2) •
              ((2 : ℝ) • ((innerSL ℝ v₀).comp H)))))) x :=
      hp1.mul hbj
    have hp3 : HasFDerivAt (fun y ↦ deriv Φ (‖∇ u y‖ ^ 2) * ⟪b i, b j⟫_ℝ)
        (⟪b i, b j⟫_ℝ • (deriv (deriv Φ) (‖v₀‖ ^ 2) •
          ((2 : ℝ) • ((innerSL ℝ v₀).comp H)))) x :=
      hΦ'_fderiv.mul_const ⟪b i, b j⟫_ℝ
    rw [hfun]
    have htot := hp2.add hp3
    convert htot using 1
    ext z
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul]
    ring
  have hH_entry : ∀ v₁ v₂,
      DifferentiableAt ℝ (fun y ↦ ⟪hessianOperator u y v₁, v₂⟫_ℝ) x := by
    intro v₁ v₂
    have heq : (fun y ↦ ⟪hessianOperator u y v₁, v₂⟫_ℝ) =
        fun y ↦ fderiv ℝ (fderiv ℝ u) y v₁ v₂ := by
      ext y
      exact inner_hessianOperator_left u y v₁ v₂
    rw [heq]
    have hd2 : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ u)) x :=
      (hu.fderiv_right (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)).fderiv_right
        (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
    exact ((hd2.differentiableAt one_ne_zero).clm_apply (differentiableAt_const v₁)).clm_apply
      (differentiableAt_const v₂)
  have hH_symm3 : ∀ i j,
      fderiv ℝ (fun y ↦ ⟪hessianOperator u y w, b i⟫_ℝ) x (b j) =
        fderiv ℝ (fun y ↦ ⟪hessianOperator u y (b j), b i⟫_ℝ) x w := by
    intro i j
    have heq1 : (fun y ↦ ⟪hessianOperator u y w, b i⟫_ℝ) =
        fun y ↦ fderiv ℝ (fderiv ℝ u) y w (b i) := by
      ext y; exact inner_hessianOperator_left u y w (b i)
    have heq2 : (fun y ↦ ⟪hessianOperator u y (b j), b i⟫_ℝ) =
        fun y ↦ fderiv ℝ (fderiv ℝ u) y (b j) (b i) := by
      ext y; exact inner_hessianOperator_left u y (b j) (b i)
    have hd1 : ContDiffAt ℝ 2 (fderiv ℝ u) x :=
      hu.fderiv_right (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)
    have hd2 : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ u)) x :=
      (hd1.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt one_ne_zero
    have hf1 : HasFDerivAt (fun y ↦ fderiv ℝ (fderiv ℝ u) y w (b i))
        (((fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x).flip w).flip (b i)) x := by
      have h1 : HasFDerivAt (fun y ↦ fderiv ℝ (fderiv ℝ u) y w)
          ((fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x).flip w) x := by
        simpa using hd2.hasFDerivAt.clm_apply (hasFDerivAt_const w x)
      simpa using h1.clm_apply (hasFDerivAt_const (b i) x)
    have hf2 : HasFDerivAt (fun y ↦ fderiv ℝ (fderiv ℝ u) y (b j) (b i))
        (((fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x).flip (b j)).flip (b i)) x := by
      have h1 : HasFDerivAt (fun y ↦ fderiv ℝ (fderiv ℝ u) y (b j))
          ((fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x).flip (b j)) x := by
        simpa using hd2.hasFDerivAt.clm_apply (hasFDerivAt_const (b j) x)
      simpa using h1.clm_apply (hasFDerivAt_const (b i) x)
    rw [heq1, heq2, hf1.fderiv, hf2.fderiv]
    simp only [ContinuousLinearMap.flip_apply]
    exact congrArg (fun L : E →L[ℝ] ℝ ↦ L (b i))
      ((hd1.isSymmSndFDerivAt (by norm_num)).eq (b j) w)
  have hlhs_coord : ∀ y,
      quasilinearParabolicLHS Φ u y =
        ∑ j, ∑ i, ⟪diffusionOp Φ (∇ u y) (b i), b j⟫_ℝ * ⟪hessianOperator u y (b j), b i⟫_ℝ := by
    intro y
    rw [quasilinearParabolicLHS_def, LinearMap.trace_eq_matrix_trace ℝ b.toBasis]
    simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, LinearMap.coe_comp,
      Function.comp_apply, ContinuousLinearMap.coe_coe, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hvec : hessianOperator u y (b j) =
        ∑ i, ⟪b i, hessianOperator u y (b j)⟫_ℝ • b i := by
      simpa only [OrthonormalBasis.repr_apply_apply] using
        (b.sum_repr (hessianOperator u y (b j))).symm
    conv_lhs => rw [hvec, map_sum, inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, inner_smul_right, real_inner_comm (b j) ((diffusionOp Φ (∇ u y)) (b i)),
      real_inner_comm (b i) (hessianOperator u y (b j)), mul_comm]
  have hflux_coord : ∀ y j,
      ⟪diffusionOp Φ (∇ u y) (hessianOperator u y w), b j⟫_ℝ =
        ∑ i, ⟪diffusionOp Φ (∇ u y) (b i), b j⟫_ℝ * ⟪hessianOperator u y w, b i⟫_ℝ := by
    intro y j
    have hvec : hessianOperator u y w = ∑ i, ⟪b i, hessianOperator u y w⟫_ℝ • b i := by
      simpa only [OrthonormalBasis.repr_apply_apply] using
        (b.sum_repr (hessianOperator u y w)).symm
    conv_lhs => rw [hvec, map_sum, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, inner_smul_left, RCLike.conj_to_real, real_inner_comm (b i)]
    ring
  have hdiff_flux : DifferentiableAt ℝ
      (fun y ↦ diffusionOp Φ (∇ u y) (hessianOperator u y w)) x := by
    rw [differentiableAt_pi_iff_of_orthonormalBasis b]
    intro j
    have heq : (fun y ↦ ⟪diffusionOp Φ (∇ u y) (hessianOperator u y w), b j⟫_ℝ) =
        fun y ↦ ∑ i, ⟪diffusionOp Φ (∇ u y) (b i), b j⟫_ℝ * ⟪hessianOperator u y w, b i⟫_ℝ := by
      ext y; exact hflux_coord y j
    rw [heq]
    have hsum_diff : DifferentiableAt ℝ
        (∑ i, (fun y ↦ ⟪diffusionOp Φ (∇ u y) (b i), b j⟫_ℝ) *
          (fun y ↦ ⟪hessianOperator u y w, b i⟫_ℝ)) x :=
      DifferentiableAt.sum fun i _ ↦ (ha_entry i j).differentiableAt.mul (hH_entry w (b i))
    convert hsum_diff using 1
    ext y
    simp [Finset.sum_apply]
  have hflux_exp : fluxDivDirection Φ u x w =
      ∑ j, ∑ i, (fderiv ℝ (fun y ↦ ⟪diffusionOp Φ (∇ u y) (b i), b j⟫_ℝ) x (b j) *
          ⟪H w, b i⟫_ℝ +
        ⟪diffusionOp Φ v₀ (b i), b j⟫_ℝ *
          fderiv ℝ (fun y ↦ ⟪hessianOperator u y w, b i⟫_ℝ) x (b j)) := by
    rw [fluxDivDirection_def, LinearMap.trace_eq_matrix_trace ℝ b.toBasis]
    simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe,
      OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hproj : HasFDerivAt (fun y ↦ ⟪diffusionOp Φ (∇ u y) (hessianOperator u y w), b j⟫_ℝ)
        ((innerSL ℝ (b j)).comp
          (fderiv ℝ (fun y ↦ diffusionOp Φ (∇ u y) (hessianOperator u y w)) x)) x := by
      have hi := (innerSL ℝ (b j)).hasFDerivAt.comp x hdiff_flux.hasFDerivAt
      convert hi using 1
      ext y; exact real_inner_comm (b j) _
    have hprod : HasFDerivAt
        (fun y ↦ ∑ i, ⟪diffusionOp Φ (∇ u y) (b i), b j⟫_ℝ * ⟪hessianOperator u y w, b i⟫_ℝ)
        (∑ i, (⟪H w, b i⟫_ℝ • fderiv ℝ (fun y ↦ ⟪diffusionOp Φ (∇ u y) (b i), b j⟫_ℝ) x +
          ⟪diffusionOp Φ v₀ (b i), b j⟫_ℝ •
            fderiv ℝ (fun y ↦ ⟪hessianOperator u y w, b i⟫_ℝ) x)) x := by
      have hs := HasFDerivAt.sum (u := Finset.univ) fun i _ ↦
        (ha_entry i j).mul (hH_entry w (b i)).hasFDerivAt
      have heq_fn : (∑ i, (fun y ↦ ⟪diffusionOp Φ (∇ u y) (b i), b j⟫_ℝ) *
            fun y ↦ ⟪hessianOperator u y w, b i⟫_ℝ) =
          fun y ↦ ∑ i, ⟪diffusionOp Φ (∇ u y) (b i), b j⟫_ℝ * ⟪hessianOperator u y w, b i⟫_ℝ := by
        ext y; simp [Finset.sum_apply]
      have heq_df : (∑ i, (⟪diffusionOp Φ (∇ u x) (b i), b j⟫_ℝ •
            fderiv ℝ (fun y ↦ ⟪hessianOperator u y w, b i⟫_ℝ) x +
          ⟪hessianOperator u x w, b i⟫_ℝ •
            fderiv ℝ (fun y ↦ ⟪diffusionOp Φ (∇ u y) (b i), b j⟫_ℝ) x)) =
          ∑ i, (⟪H w, b i⟫_ℝ • fderiv ℝ (fun y ↦ ⟪diffusionOp Φ (∇ u y) (b i), b j⟫_ℝ) x +
            ⟪diffusionOp Φ v₀ (b i), b j⟫_ℝ •
              fderiv ℝ (fun y ↦ ⟪hessianOperator u y w, b i⟫_ℝ) x) := by
        ext z
        simp only [sum_apply, add_apply, smul_apply, smul_eq_mul, v₀, H]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [heq_fn] at hs
      have hs' : HasFDerivAt
          (fun y ↦ ∑ i, ⟪diffusionOp Φ (∇ u y) (b i), b j⟫_ℝ * ⟪hessianOperator u y w, b i⟫_ℝ)
          (∑ i, (⟪H w, b i⟫_ℝ • fderiv ℝ (fun y ↦ ⟪diffusionOp Φ (∇ u y) (b i), b j⟫_ℝ) x +
            ⟪diffusionOp Φ v₀ (b i), b j⟫_ℝ •
              fderiv ℝ (fun y ↦ ⟪hessianOperator u y w, b i⟫_ℝ) x)) x := by
        have h_rw : (∑ i, (⟪diffusionOp Φ (∇ u x) (b i), b j⟫_ℝ •
              fderiv ℝ (fun y ↦ ⟪hessianOperator u y w, b i⟫_ℝ) x +
            ⟪hessianOperator u x w, b i⟫_ℝ •
              ((4 * deriv (deriv (deriv Φ)) (‖v₀‖ ^ 2) * ⟪v₀, b i⟫_ℝ * ⟪v₀, b j⟫_ℝ) •
                  ((innerSL ℝ v₀).comp H) +
                (2 * deriv (deriv Φ) (‖v₀‖ ^ 2) * ⟪v₀, b j⟫_ℝ) • ((innerSL ℝ (b i)).comp H) +
                (2 * deriv (deriv Φ) (‖v₀‖ ^ 2) * ⟪v₀, b i⟫_ℝ) • ((innerSL ℝ (b j)).comp H) +
                (2 * deriv (deriv Φ) (‖v₀‖ ^ 2) * ⟪b i, b j⟫_ℝ) •
                  ((innerSL ℝ v₀).comp H)))) =
            ∑ i, (⟪H w, b i⟫_ℝ • fderiv ℝ (fun y ↦ ⟪diffusionOp Φ (∇ u y) (b i), b j⟫_ℝ) x +
              ⟪diffusionOp Φ v₀ (b i), b j⟫_ℝ •
                fderiv ℝ (fun y ↦ ⟪hessianOperator u y w, b i⟫_ℝ) x) := by
          ext z
          simp only [sum_apply, add_apply, smul_apply, smul_eq_mul, (ha_entry _ _).fderiv, v₀, H]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
        rwa [h_rw] at hs
      exact hs'
    have heq_fn : (fun y ↦ ⟪diffusionOp Φ (∇ u y) (hessianOperator u y w), b j⟫_ℝ) =
        fun y ↦ ∑ i, ⟪diffusionOp Φ (∇ u y) (b i), b j⟫_ℝ * ⟪hessianOperator u y w, b i⟫_ℝ := by
      ext y; exact hflux_coord y j
    rw [heq_fn] at hproj
    have hf_eq := hproj.unique hprod
    have happ := DFunLike.congr_fun hf_eq (b j)
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      sum_apply, add_apply, smul_apply, smul_eq_mul] at happ
    rw [happ]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hrhs_exp : fderiv ℝ (quasilinearParabolicLHS Φ u) x w =
      ∑ j, ∑ i, (fderiv ℝ (fun y ↦ ⟪diffusionOp Φ (∇ u y) (b i), b j⟫_ℝ) x w *
          ⟪H (b j), b i⟫_ℝ +
        ⟪diffusionOp Φ v₀ (b i), b j⟫_ℝ *
          fderiv ℝ (fun y ↦ ⟪hessianOperator u y (b j), b i⟫_ℝ) x w) := by
    have hprod : HasFDerivAt
        (fun y ↦ ∑ j, ∑ i, ⟪diffusionOp Φ (∇ u y) (b i), b j⟫_ℝ *
          ⟪hessianOperator u y (b j), b i⟫_ℝ)
        (∑ j, ∑ i, (⟪H (b j), b i⟫_ℝ • fderiv ℝ (fun y ↦ ⟪diffusionOp Φ (∇ u y) (b i), b j⟫_ℝ) x +
          ⟪diffusionOp Φ v₀ (b i), b j⟫_ℝ •
            fderiv ℝ (fun y ↦ ⟪hessianOperator u y (b j), b i⟫_ℝ) x)) x := by
      have hs := HasFDerivAt.sum (u := Finset.univ) fun j _ ↦
        HasFDerivAt.sum (u := Finset.univ) fun i _ ↦
          (ha_entry i j).mul (hH_entry (b j) (b i)).hasFDerivAt
      have heq_fn : (∑ j, ∑ i, (fun y ↦ ⟪diffusionOp Φ (∇ u y) (b i), b j⟫_ℝ) *
            fun y ↦ ⟪hessianOperator u y (b j), b i⟫_ℝ) =
          fun y ↦ ∑ j, ∑ i, ⟪diffusionOp Φ (∇ u y) (b i), b j⟫_ℝ *
            ⟪hessianOperator u y (b j), b i⟫_ℝ := by
        ext y; simp [Finset.sum_apply]
      have h_rw : (∑ j, ∑ i, (⟪diffusionOp Φ (∇ u x) (b i), b j⟫_ℝ •
            fderiv ℝ (fun y ↦ ⟪hessianOperator u y (b j), b i⟫_ℝ) x +
          ⟪hessianOperator u x (b j), b i⟫_ℝ •
            ((4 * deriv (deriv (deriv Φ)) (‖v₀‖ ^ 2) * ⟪v₀, b i⟫_ℝ * ⟪v₀, b j⟫_ℝ) •
                ((innerSL ℝ v₀).comp H) +
              (2 * deriv (deriv Φ) (‖v₀‖ ^ 2) * ⟪v₀, b j⟫_ℝ) • ((innerSL ℝ (b i)).comp H) +
              (2 * deriv (deriv Φ) (‖v₀‖ ^ 2) * ⟪v₀, b i⟫_ℝ) • ((innerSL ℝ (b j)).comp H) +
              (2 * deriv (deriv Φ) (‖v₀‖ ^ 2) * ⟪b i, b j⟫_ℝ) •
                ((innerSL ℝ v₀).comp H)))) =
          ∑ j, ∑ i, (⟪H (b j), b i⟫_ℝ • fderiv ℝ (fun y ↦ ⟪diffusionOp Φ (∇ u y) (b i), b j⟫_ℝ) x +
            ⟪diffusionOp Φ v₀ (b i), b j⟫_ℝ •
              fderiv ℝ (fun y ↦ ⟪hessianOperator u y (b j), b i⟫_ℝ) x) := by
        ext z
        simp only [sum_apply, add_apply, smul_apply, smul_eq_mul, (ha_entry _ _).fderiv, v₀, H]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
      rw [heq_fn] at hs
      rwa [h_rw] at hs
    have heq_fn : quasilinearParabolicLHS Φ u =
        fun y ↦ ∑ j, ∑ i, ⟪diffusionOp Φ (∇ u y) (b i), b j⟫_ℝ *
          ⟪hessianOperator u y (b j), b i⟫_ℝ := by
      ext y; exact hlhs_coord y
    rw [heq_fn, hprod.fderiv]
    simp only [sum_apply, add_apply, smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hflux_exp, hrhs_exp]
  simp only [Finset.sum_add_distrib]
  congr 1
  · have ha_symm : ∀ i j z,
        fderiv ℝ (fun y ↦ ⟪diffusionOp Φ (∇ u y) (b i), b j⟫_ℝ) x z =
          4 * deriv (deriv (deriv Φ)) (‖v₀‖ ^ 2) * ⟪v₀, b i⟫_ℝ * ⟪v₀, b j⟫_ℝ * ⟪v₀, H z⟫_ℝ +
          2 * deriv (deriv Φ) (‖v₀‖ ^ 2) * ⟪v₀, b j⟫_ℝ * ⟪b i, H z⟫_ℝ +
          2 * deriv (deriv Φ) (‖v₀‖ ^ 2) * ⟪v₀, b i⟫_ℝ * ⟪b j, H z⟫_ℝ +
          2 * deriv (deriv Φ) (‖v₀‖ ^ 2) * ⟪b i, b j⟫_ℝ * ⟪v₀, H z⟫_ℝ := by
      intro i j z
      rw [(ha_entry i j).fderiv]
      simp only [add_apply, smul_apply,
        ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul]
    have hu2 : ContDiffAt ℝ 2 u x := hu.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
    have hH_symm : ∀ z₁ z₂, ⟪z₁, H z₂⟫_ℝ = ⟪H z₁, z₂⟫_ℝ := by
      intro z₁ z₂
      rw [real_inner_comm, inner_hessianOperator_left, inner_hessianOperator_left]
      exact (hu2.isSymmSndFDerivAt (by norm_num)).eq z₂ z₁
    have hparseval : ∀ z₁ z₂ : E, ∑ m, ⟪z₁, b m⟫_ℝ * ⟪z₂, b m⟫_ℝ = ⟪z₁, z₂⟫_ℝ := by
      intro z₁ z₂
      have hv : z₁ = ∑ m, ⟪b m, z₁⟫_ℝ • b m := by
        simpa only [OrthonormalBasis.repr_apply_apply] using (b.sum_repr z₁).symm
      conv_rhs => rw [hv, sum_inner]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [inner_smul_left, RCLike.conj_to_real, real_inner_comm (b m) z₁,
        real_inner_comm (b m) z₂]
    have hparseval_H : ∀ z₁ z₂ : E, ∑ m, ⟪z₁, b m⟫_ℝ * ⟪H (b m), z₂⟫_ℝ = ⟪H z₁, z₂⟫_ℝ := by
      intro z₁ z₂
      have hv : z₁ = ∑ m, ⟪b m, z₁⟫_ℝ • b m := by
        simpa only [OrthonormalBasis.repr_apply_apply] using (b.sum_repr z₁).symm
      conv_rhs => rw [hv, map_sum, sum_inner]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [map_smul, inner_smul_left, RCLike.conj_to_real, real_inner_comm (b m) z₁]
    simp only [ha_symm, add_mul, Finset.sum_add_distrib]
    have hl1 : ∑ j, ∑ i,
        4 * deriv (deriv (deriv Φ)) (‖v₀‖ ^ 2) * ⟪v₀, b i⟫_ℝ * ⟪v₀, b j⟫_ℝ * ⟪v₀, H (b j)⟫_ℝ *
          ⟪H w, b i⟫_ℝ =
        4 * deriv (deriv (deriv Φ)) (‖v₀‖ ^ 2) * ⟪v₀, H w⟫_ℝ * ⟪H v₀, v₀⟫_ℝ := by
      calc
        ∑ j, ∑ i,
            4 * deriv (deriv (deriv Φ)) (‖v₀‖ ^ 2) * ⟪v₀, b i⟫_ℝ * ⟪v₀, b j⟫_ℝ *
              ⟪v₀, H (b j)⟫_ℝ * ⟪H w, b i⟫_ℝ
          = ∑ j, (4 * deriv (deriv (deriv Φ)) (‖v₀‖ ^ 2) * ⟪v₀, b j⟫_ℝ * ⟪v₀, H (b j)⟫_ℝ) *
              ∑ i, ⟪v₀, b i⟫_ℝ * ⟪H w, b i⟫_ℝ := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ = ∑ j, (4 * deriv (deriv (deriv Φ)) (‖v₀‖ ^ 2) * ⟪v₀, b j⟫_ℝ * ⟪v₀, H (b j)⟫_ℝ) *
              ⟪v₀, H w⟫_ℝ := by simp only [hparseval]
        _ = (4 * deriv (deriv (deriv Φ)) (‖v₀‖ ^ 2) * ⟪v₀, H w⟫_ℝ) *
              ∑ j, ⟪v₀, b j⟫_ℝ * ⟪H (b j), v₀⟫_ℝ := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [real_inner_comm v₀ (H (b j))]
              ring
        _ = 4 * deriv (deriv (deriv Φ)) (‖v₀‖ ^ 2) * ⟪v₀, H w⟫_ℝ * ⟪H v₀, v₀⟫_ℝ := by
              rw [hparseval_H]
    have hl2 : ∑ j, ∑ i,
        2 * deriv (deriv Φ) (‖v₀‖ ^ 2) * ⟪v₀, b j⟫_ℝ * ⟪b i, H (b j)⟫_ℝ * ⟪H w, b i⟫_ℝ =
        2 * deriv (deriv Φ) (‖v₀‖ ^ 2) * ⟪H (H w), v₀⟫_ℝ := by
      calc
        ∑ j, ∑ i,
            2 * deriv (deriv Φ) (‖v₀‖ ^ 2) * ⟪v₀, b j⟫_ℝ * ⟪b i, H (b j)⟫_ℝ * ⟪H w, b i⟫_ℝ
          = ∑ j, (2 * deriv (deriv Φ) (‖v₀‖ ^ 2) * ⟪v₀, b j⟫_ℝ) *
              ∑ i, ⟪H w, b i⟫_ℝ * ⟪H (b j), b i⟫_ℝ := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [real_inner_comm (b i) (H (b j))]
              ring
        _ = ∑ j, (2 * deriv (deriv Φ) (‖v₀‖ ^ 2) * ⟪v₀, b j⟫_ℝ) * ⟪H w, H (b j)⟫_ℝ := by
              simp only [hparseval]
        _ = (2 * deriv (deriv Φ) (‖v₀‖ ^ 2)) *
              ∑ j, ⟪v₀, b j⟫_ℝ * ⟪H (b j), H w⟫_ℝ := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [real_inner_comm (H w) (H (b j))]
              ring
        _ = 2 * deriv (deriv Φ) (‖v₀‖ ^ 2) * ⟪H v₀, H w⟫_ℝ := by rw [hparseval_H]
        _ = 2 * deriv (deriv Φ) (‖v₀‖ ^ 2) * ⟪H (H w), v₀⟫_ℝ := by
              rw [← hH_symm v₀ (H w), real_inner_comm v₀ (H (H w))]
    have hl3 : ∑ j, ∑ i,
        2 * deriv (deriv Φ) (‖v₀‖ ^ 2) * ⟪v₀, b i⟫_ℝ * ⟪b j, H (b j)⟫_ℝ * ⟪H w, b i⟫_ℝ =
        2 * deriv (deriv Φ) (‖v₀‖ ^ 2) * (∑ j, ⟪b j, H (b j)⟫_ℝ) * ⟪v₀, H w⟫_ℝ := by
      calc
        ∑ j, ∑ i,
            2 * deriv (deriv Φ) (‖v₀‖ ^ 2) * ⟪v₀, b i⟫_ℝ * ⟪b j, H (b j)⟫_ℝ * ⟪H w, b i⟫_ℝ
          = ∑ j, (2 * deriv (deriv Φ) (‖v₀‖ ^ 2) * ⟪b j, H (b j)⟫_ℝ) *
              ∑ i, ⟪v₀, b i⟫_ℝ * ⟪H w, b i⟫_ℝ := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ = ∑ j, (2 * deriv (deriv Φ) (‖v₀‖ ^ 2) * ⟪b j, H (b j)⟫_ℝ) * ⟪v₀, H w⟫_ℝ := by
              simp only [hparseval]
        _ = 2 * deriv (deriv Φ) (‖v₀‖ ^ 2) * (∑ j, ⟪b j, H (b j)⟫_ℝ) * ⟪v₀, H w⟫_ℝ := by
              rw [← Finset.sum_mul, ← Finset.mul_sum]
    have hl4 : ∑ j, ∑ i,
        2 * deriv (deriv Φ) (‖v₀‖ ^ 2) * ⟪b i, b j⟫_ℝ * ⟪v₀, H (b j)⟫_ℝ * ⟪H w, b i⟫_ℝ =
        2 * deriv (deriv Φ) (‖v₀‖ ^ 2) * ⟪H (H w), v₀⟫_ℝ := by
      calc
        ∑ j, ∑ i,
            2 * deriv (deriv Φ) (‖v₀‖ ^ 2) * ⟪b i, b j⟫_ℝ * ⟪v₀, H (b j)⟫_ℝ * ⟪H w, b i⟫_ℝ
          = ∑ j, (2 * deriv (deriv Φ) (‖v₀‖ ^ 2) * ⟪v₀, H (b j)⟫_ℝ) *
              ∑ i, ⟪H w, b i⟫_ℝ * ⟪b j, b i⟫_ℝ := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [real_inner_comm (b i) (b j)]
              ring
        _ = ∑ j, (2 * deriv (deriv Φ) (‖v₀‖ ^ 2) * ⟪v₀, H (b j)⟫_ℝ) * ⟪H w, b j⟫_ℝ := by
              simp only [hparseval]
        _ = (2 * deriv (deriv Φ) (‖v₀‖ ^ 2)) *
              ∑ j, ⟪H w, b j⟫_ℝ * ⟪H (b j), v₀⟫_ℝ := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [real_inner_comm v₀ (H (b j))]
              ring
        _ = 2 * deriv (deriv Φ) (‖v₀‖ ^ 2) * ⟪H (H w), v₀⟫_ℝ := by rw [hparseval_H]
    have hr1 : ∑ j, ∑ i,
        4 * deriv (deriv (deriv Φ)) (‖v₀‖ ^ 2) * ⟪v₀, b i⟫_ℝ * ⟪v₀, b j⟫_ℝ * ⟪v₀, H w⟫_ℝ *
          ⟪H (b j), b i⟫_ℝ =
        4 * deriv (deriv (deriv Φ)) (‖v₀‖ ^ 2) * ⟪v₀, H w⟫_ℝ * ⟪H v₀, v₀⟫_ℝ := by
      calc
        ∑ j, ∑ i,
            4 * deriv (deriv (deriv Φ)) (‖v₀‖ ^ 2) * ⟪v₀, b i⟫_ℝ * ⟪v₀, b j⟫_ℝ * ⟪v₀, H w⟫_ℝ *
              ⟪H (b j), b i⟫_ℝ
          = ∑ j, (4 * deriv (deriv (deriv Φ)) (‖v₀‖ ^ 2) * ⟪v₀, b j⟫_ℝ * ⟪v₀, H w⟫_ℝ) *
              ∑ i, ⟪v₀, b i⟫_ℝ * ⟪H (b j), b i⟫_ℝ := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ = ∑ j, (4 * deriv (deriv (deriv Φ)) (‖v₀‖ ^ 2) * ⟪v₀, b j⟫_ℝ * ⟪v₀, H w⟫_ℝ) *
              ⟪v₀, H (b j)⟫_ℝ := by simp only [hparseval]
        _ = (4 * deriv (deriv (deriv Φ)) (‖v₀‖ ^ 2) * ⟪v₀, H w⟫_ℝ) *
              ∑ j, ⟪v₀, b j⟫_ℝ * ⟪H (b j), v₀⟫_ℝ := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [real_inner_comm v₀ (H (b j))]
              ring
        _ = 4 * deriv (deriv (deriv Φ)) (‖v₀‖ ^ 2) * ⟪v₀, H w⟫_ℝ * ⟪H v₀, v₀⟫_ℝ := by
              rw [hparseval_H]
    have hr2 : ∑ j, ∑ i,
        2 * deriv (deriv Φ) (‖v₀‖ ^ 2) * ⟪v₀, b j⟫_ℝ * ⟪b i, H w⟫_ℝ * ⟪H (b j), b i⟫_ℝ =
        2 * deriv (deriv Φ) (‖v₀‖ ^ 2) * ⟪H (H w), v₀⟫_ℝ := by
      calc
        ∑ j, ∑ i,
            2 * deriv (deriv Φ) (‖v₀‖ ^ 2) * ⟪v₀, b j⟫_ℝ * ⟪b i, H w⟫_ℝ * ⟪H (b j), b i⟫_ℝ
          = ∑ j, (2 * deriv (deriv Φ) (‖v₀‖ ^ 2) * ⟪v₀, b j⟫_ℝ) *
              ∑ i, ⟪H w, b i⟫_ℝ * ⟪H (b j), b i⟫_ℝ := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [real_inner_comm (b i) (H w)]
              ring
        _ = ∑ j, (2 * deriv (deriv Φ) (‖v₀‖ ^ 2) * ⟪v₀, b j⟫_ℝ) * ⟪H w, H (b j)⟫_ℝ := by
              simp only [hparseval]
        _ = (2 * deriv (deriv Φ) (‖v₀‖ ^ 2)) *
              ∑ j, ⟪v₀, b j⟫_ℝ * ⟪H (b j), H w⟫_ℝ := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [real_inner_comm (H w) (H (b j))]
              ring
        _ = 2 * deriv (deriv Φ) (‖v₀‖ ^ 2) * ⟪H v₀, H w⟫_ℝ := by rw [hparseval_H]
        _ = 2 * deriv (deriv Φ) (‖v₀‖ ^ 2) * ⟪H (H w), v₀⟫_ℝ := by
              rw [← hH_symm v₀ (H w), real_inner_comm v₀ (H (H w))]
    have hr3 : ∑ j, ∑ i,
        2 * deriv (deriv Φ) (‖v₀‖ ^ 2) * ⟪v₀, b i⟫_ℝ * ⟪b j, H w⟫_ℝ * ⟪H (b j), b i⟫_ℝ =
        2 * deriv (deriv Φ) (‖v₀‖ ^ 2) * ⟪H (H w), v₀⟫_ℝ := by
      calc
        ∑ j, ∑ i,
            2 * deriv (deriv Φ) (‖v₀‖ ^ 2) * ⟪v₀, b i⟫_ℝ * ⟪b j, H w⟫_ℝ * ⟪H (b j), b i⟫_ℝ
          = ∑ j, (2 * deriv (deriv Φ) (‖v₀‖ ^ 2) * ⟪b j, H w⟫_ℝ) *
              ∑ i, ⟪v₀, b i⟫_ℝ * ⟪H (b j), b i⟫_ℝ := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ = ∑ j, (2 * deriv (deriv Φ) (‖v₀‖ ^ 2) * ⟪b j, H w⟫_ℝ) * ⟪v₀, H (b j)⟫_ℝ := by
              simp only [hparseval]
        _ = (2 * deriv (deriv Φ) (‖v₀‖ ^ 2)) *
              ∑ j, ⟪H w, b j⟫_ℝ * ⟪H (b j), v₀⟫_ℝ := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [real_inner_comm (b j) (H w), real_inner_comm v₀ (H (b j))]
              ring
        _ = 2 * deriv (deriv Φ) (‖v₀‖ ^ 2) * ⟪H (H w), v₀⟫_ℝ := by rw [hparseval_H]
    have hr4 : ∑ j, ∑ i,
        2 * deriv (deriv Φ) (‖v₀‖ ^ 2) * ⟪b i, b j⟫_ℝ * ⟪v₀, H w⟫_ℝ * ⟪H (b j), b i⟫_ℝ =
        2 * deriv (deriv Φ) (‖v₀‖ ^ 2) * (∑ j, ⟪b j, H (b j)⟫_ℝ) * ⟪v₀, H w⟫_ℝ := by
      calc
        ∑ j, ∑ i,
            2 * deriv (deriv Φ) (‖v₀‖ ^ 2) * ⟪b i, b j⟫_ℝ * ⟪v₀, H w⟫_ℝ * ⟪H (b j), b i⟫_ℝ
          = ∑ j, (2 * deriv (deriv Φ) (‖v₀‖ ^ 2) * ⟪v₀, H w⟫_ℝ) *
              ∑ i, ⟪H (b j), b i⟫_ℝ * ⟪b j, b i⟫_ℝ := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [real_inner_comm (b i) (b j)]
              ring
        _ = ∑ j, (2 * deriv (deriv Φ) (‖v₀‖ ^ 2) * ⟪v₀, H w⟫_ℝ) * ⟪H (b j), b j⟫_ℝ := by
              simp only [hparseval]
        _ = (2 * deriv (deriv Φ) (‖v₀‖ ^ 2) * ⟪v₀, H w⟫_ℝ) * ∑ j, ⟪b j, H (b j)⟫_ℝ := by
              rw [← Finset.mul_sum]
              congr 1
              refine Finset.sum_congr rfl fun j _ ↦ real_inner_comm (b j) (H (b j))
        _ = 2 * deriv (deriv Φ) (‖v₀‖ ^ 2) * (∑ j, ⟪b j, H (b j)⟫_ℝ) * ⟪v₀, H w⟫_ℝ := by ring
    rw [hl1, hl2, hl3, hl4, hr1, hr2, hr3, hr4]
    ring
  · refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hH_symm3 i j]

/-- **Equations (5) and (32)**: differentiating the quasilinear parabolic equation
$a_{ij}(\nabla u) u_{ij} = f(u) + \Phi'(\|\nabla u\|^2) u_t$ in direction $w$ yields
$\mathrm{div}(A(\Phi, \nabla u) \cdot H_u w) = f'(u)\langle \nabla u, w\rangle +
\Phi'\langle \nabla u_t, w\rangle + 2\Phi''\langle H_u(\nabla u), w\rangle u_t$. -/
theorem differentiatedParabolicPDE {Φ f : ℝ → ℝ} {u : ℝ → E → ℝ} {t : ℝ} {x : E}
    (hu : ContDiffAt ℝ 3 (u t) x)
    (hΦ : ContDiffAt ℝ 3 Φ (‖∇ (u t) x‖ ^ 2))
    (hf : DifferentiableAt ℝ f (u t x))
    (hut : ContDiffAt ℝ 2 (timeDeriv u t) x)
    (hpde_nhds : ∀ᶠ y in 𝓝 x,
      quasilinearParabolicLHS Φ (u t) y =
        f (u t y) + deriv Φ (‖∇ (u t) y‖ ^ 2) * timeDeriv u t y)
    (w : E) :
    fluxDivDirection Φ (u t) x w =
      deriv f (u t x) * ⟪∇ (u t) x, w⟫_ℝ +
        deriv Φ (‖∇ (u t) x‖ ^ 2) * ⟪∇ (timeDeriv u t) x, w⟫_ℝ +
        2 * deriv (deriv Φ) (‖∇ (u t) x‖ ^ 2) *
          ⟪hessianOperator (u t) x (∇ (u t) x), w⟫_ℝ * timeDeriv u t x := by
  rw [fluxDivDirection_eq_fderiv hu hΦ w, Filter.EventuallyEq.fderiv_eq hpde_nhds]
  have hΦ'3 : ContDiffAt ℝ 2 (deriv Φ) (‖∇ (u t) x‖ ^ 2) :=
    (hΦ.fderiv_right (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)).clm_apply contDiffAt_const
  have hu2 : ContDiffAt ℝ 2 (u t) x := hu.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
  have hg : HasFDerivAt (∇ (u t)) (hessianOperator (u t) x) x := hu2.hasFDerivAt_gradient
  have hnormsq : HasFDerivAt (fun y ↦ ‖∇ (u t) y‖ ^ 2)
      ((2 : ℝ) • ((innerSL ℝ (∇ (u t) x)).comp (hessianOperator (u t) x))) x := by
    have hn2 := hg.norm_sq
    convert hn2 using 1
    ext z
    simp [two_smul]
  have hΦ'_fderiv : HasFDerivAt (deriv Φ ∘ fun y ↦ ‖∇ (u t) y‖ ^ 2)
      (deriv (deriv Φ) (‖∇ (u t) x‖ ^ 2) •
        ((2 : ℝ) • ((innerSL ℝ (∇ (u t) x)).comp (hessianOperator (u t) x)))) x :=
    HasDerivAt.comp_hasFDerivAt x ((hΦ'3.of_le one_le_two).differentiableAt one_ne_zero).hasDerivAt
      hnormsq
  have hfu : HasFDerivAt (u t) (innerSL ℝ (∇ (u t) x)) x :=
    hasGradientAt_iff_hasFDerivAt.mp ((hu.differentiableAt (by norm_num)).hasGradientAt)
  have hfut : HasFDerivAt (timeDeriv u t) (innerSL ℝ (∇ (timeDeriv u t) x)) x :=
    hasGradientAt_iff_hasFDerivAt.mp ((hut.differentiableAt (by norm_num)).hasGradientAt)
  have h1 : HasFDerivAt (f ∘ u t) (deriv f (u t x) • innerSL ℝ (∇ (u t) x)) x :=
    HasDerivAt.comp_hasFDerivAt x hf.hasDerivAt hfu
  have h2 : HasFDerivAt (fun y ↦ deriv Φ (‖∇ (u t) y‖ ^ 2) * timeDeriv u t y)
      (deriv Φ (‖∇ (u t) x‖ ^ 2) • innerSL ℝ (∇ (timeDeriv u t) x) +
        timeDeriv u t x • (deriv (deriv Φ) (‖∇ (u t) x‖ ^ 2) •
          ((2 : ℝ) • ((innerSL ℝ (∇ (u t) x)).comp (hessianOperator (u t) x))))) x :=
    hΦ'_fderiv.mul hfut
  have htot : HasFDerivAt
      (fun y ↦ f (u t y) + deriv Φ (‖∇ (u t) y‖ ^ 2) * timeDeriv u t y)
      (deriv f (u t x) • innerSL ℝ (∇ (u t) x) +
        (deriv Φ (‖∇ (u t) x‖ ^ 2) • innerSL ℝ (∇ (timeDeriv u t) x) +
          timeDeriv u t x • (deriv (deriv Φ) (‖∇ (u t) x‖ ^ 2) •
            ((2 : ℝ) • ((innerSL ℝ (∇ (u t) x)).comp (hessianOperator (u t) x)))))) x :=
    h1.add h2
  rw [htot.fderiv]
  have hsymm : ⟪∇ (u t) x, hessianOperator (u t) x w⟫_ℝ =
      ⟪hessianOperator (u t) x (∇ (u t) x), w⟫_ℝ := by
    rw [real_inner_comm, inner_hessianOperator_left, inner_hessianOperator_left]
    exact (hu2.isSymmSndFDerivAt (by norm_num)).eq w (∇ (u t) x)
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul, hsymm]
  ring

/-- The divergence $\mathrm{div}(D(\Phi, \nabla u) \cdot \nabla P)(x) = (d_{ij} P_i)_j$ of
the normalized gradient flux of $P$. -/
@[expose] def bochnerDivTerm (Φ ψ F : ℝ → ℝ) (u : ℝ → E → ℝ) (t : ℝ) (x : E) : ℝ :=
  LinearMap.trace ℝ E
    (fderiv ℝ (fun y ↦ normalizedDiffusionOp Φ (∇ (u t) y)
      (∇ (auxiliaryFunctional ψ F u t) y)) x).toLinearMap

/-- Definitional unfolding of `bochnerDivTerm`. -/
theorem bochnerDivTerm_def (Φ ψ F : ℝ → ℝ) (u : ℝ → E → ℝ) (t : ℝ) (x : E) :
    bochnerDivTerm Φ ψ F u t x =
      LinearMap.trace ℝ E
        (fderiv ℝ (fun y ↦ normalizedDiffusionOp Φ (∇ (u t) y)
          (∇ (auxiliaryFunctional ψ F u t) y)) x).toLinearMap :=
  rfl

/-- **Equations (8), (10), (31), and (33)**: general expansion of $(d_{ij} P_i)_j$ along a
smooth solution of the quasilinear parabolic equation:
$$\mathrm{div}(D(\Phi, \nabla u) \cdot \nabla P) =
2\,\mathrm{tr}(A(\Phi, \nabla u) \circ H_u^2) + 2\Phi'\langle \nabla u_t, \nabla u\rangle +
4\Phi'' \Delta_\infty u \cdot u_t - 2\frac{f(u)^2}{\Lambda} - 2\frac{f(u)\Phi'}{\Lambda} u_t -
2f(u)\, d_{ij,j} u_i.$$ -/
theorem bochnerDivTerm_eq_general
    {Φ f ψ F : ℝ → ℝ} {u : ℝ → E → ℝ} {t : ℝ} {x : E}
    (hu : ContDiffAt ℝ 3 (u t) x)
    (hΦ : ContDiffAt ℝ 3 Φ (‖∇ (u t) x‖ ^ 2))
    (hf : DifferentiableAt ℝ f (u t x))
    (hψ_eq : ∀ᶠ s in 𝓝 (‖∇ (u t) x‖ ^ 2), HasDerivAt ψ (structureFn Φ s) s)
    (hF_eq : ∀ᶠ r in 𝓝 (u t x), HasDerivAt F (f r) r)
    (hut : ContDiffAt ℝ 2 (timeDeriv u t) x)
    (hpde_nhds : ∀ᶠ y in 𝓝 x,
      quasilinearParabolicLHS Φ (u t) y =
        f (u t y) + deriv Φ (‖∇ (u t) y‖ ^ 2) * timeDeriv u t y)
    (hΛ : structureFn Φ (‖∇ (u t) x‖ ^ 2) ≠ 0) :
    bochnerDivTerm Φ ψ F u t x =
      2 * LinearMap.trace ℝ E
          ((diffusionOp Φ (∇ (u t) x)).toLinearMap ∘ₗ
            ((hessianOperator (u t) x).toLinearMap ∘ₗ (hessianOperator (u t) x).toLinearMap)) +
        2 * deriv Φ (‖∇ (u t) x‖ ^ 2) * ⟪∇ (timeDeriv u t) x, ∇ (u t) x⟫_ℝ +
        4 * deriv (deriv Φ) (‖∇ (u t) x‖ ^ 2) * infinityLaplacian (u t) x * timeDeriv u t x -
        2 * (f (u t x) ^ 2 / structureFn Φ (‖∇ (u t) x‖ ^ 2)) -
        2 * (f (u t x) * deriv Φ (‖∇ (u t) x‖ ^ 2) / structureFn Φ (‖∇ (u t) x‖ ^ 2)) *
          timeDeriv u t x -
        2 * f (u t x) * normalizedDiffusionDivInner Φ (u t) x := by
  let v₀ : E := ∇ (u t) x
  let H : E →L[ℝ] E := hessianOperator (u t) x
  have hΦ'3 : ContDiffAt ℝ 2 (deriv Φ) (‖v₀‖ ^ 2) :=
    (hΦ.fderiv_right (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)).clm_apply contDiffAt_const
  have hΦ''3 : ContDiffAt ℝ 1 (deriv (deriv Φ)) (‖v₀‖ ^ 2) :=
    (hΦ'3.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiffAt_const
  have hΛ_cont : ContDiffAt ℝ 1 (structureFn Φ) (‖v₀‖ ^ 2) := by
    have hΛ_fn : structureFn Φ = fun s ↦ 2 * s * deriv (deriv Φ) s + deriv Φ s :=
      funext (structureFn_def Φ)
    rw [hΛ_fn]
    exact ((contDiffAt_const.mul contDiffAt_id).mul hΦ''3).add (hΦ'3.of_le one_le_two)
  have hu2 : ContDiffAt ℝ 2 (u t) x := hu.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
  have hg_diff : DifferentiableAt ℝ (∇ (u t)) x := hu2.hasFDerivAt_gradient.differentiableAt
  have hu_cont : ContinuousAt (u t) x := (hu.differentiableAt (by norm_num)).continuousAt
  have hgrad_cont : ContinuousAt (∇ (u t)) x := hg_diff.continuousAt
  have hnormsq_cont : ContinuousAt (fun y ↦ ‖∇ (u t) y‖ ^ 2) x :=
    (continuous_norm.continuousAt.comp hgrad_cont).pow 2
  have hu2_nhds : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 (u t) y :=
    hu2.eventually (by norm_num)
  have hΛ_nhds : ∀ᶠ y in 𝓝 x, structureFn Φ (‖∇ (u t) y‖ ^ 2) ≠ 0 :=
    hnormsq_cont.eventually (hΛ_cont.continuousAt.eventually_ne hΛ)
  have hψ_nhds : ∀ᶠ y in 𝓝 x,
      HasDerivAt ψ (structureFn Φ (‖∇ (u t) y‖ ^ 2)) (‖∇ (u t) y‖ ^ 2) :=
    hnormsq_cont.eventually hψ_eq
  have hF_nhds : ∀ᶠ y in 𝓝 x, HasDerivAt F (f (u t y)) (u t y) :=
    hu_cont.eventually hF_eq
  have hflux_ev : (fun y ↦ normalizedDiffusionOp Φ (∇ (u t) y)
      (∇ (auxiliaryFunctional ψ F u t) y)) =ᶠ[𝓝 x]
      fun y ↦ (2 : ℝ) • diffusionOp Φ (∇ (u t) y) (hessianOperator (u t) y (∇ (u t) y)) -
        (2 * f (u t y)) • ∇ (u t) y := by
    filter_upwards [hu2_nhds, hΛ_nhds, hψ_nhds, hF_nhds] with y hy hΛy hψy hFy
    rw [gradient_auxiliaryFunctional hy hψy hFy, map_sub, map_smul, map_smul,
      normalizedDiffusionOp_apply, smul_smul, normalizedDiffusionOp_self hΛy]
    congr 1
    congr 1
    field_simp [hΛy]
  have hA_diff : DifferentiableAt ℝ (fun y ↦ diffusionOp Φ (∇ (u t) y)) x := by
    have hnormsq : DifferentiableAt ℝ (fun y ↦ ‖∇ (u t) y‖ ^ 2) x :=
      hu2.hasFDerivAt_gradient.norm_sq.differentiableAt
    have h1 : DifferentiableAt ℝ (fun y ↦ 2 * deriv (deriv Φ) (‖∇ (u t) y‖ ^ 2)) x :=
      ((hΦ''3.differentiableAt one_ne_zero).comp x hnormsq).const_mul 2
    let dualLin : E →ₗ[ℝ] (E →L[ℝ] ℝ) :=
      { toFun := fun v ↦ (innerSL ℝ v : E →L[ℝ] ℝ)
        map_add' := fun v₁ v₂ ↦ by ext w; simp
        map_smul' := fun c v ↦ by ext w; simp }
    let dualL : E →L[ℝ] (E →L[ℝ] ℝ) := dualLin.toContinuousLinearMap
    let smulR : (E →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] (E →L[ℝ] E) := ContinuousLinearMap.smulRightL ℝ E E
    have hdual : DifferentiableAt ℝ (fun y ↦ dualL (∇ (u t) y)) x :=
      dualL.differentiableAt.comp x hg_diff
    have h2 : DifferentiableAt ℝ (fun y ↦ smulR (dualL (∇ (u t) y)) (∇ (u t) y)) x :=
      (smulR.differentiableAt.comp x hdual).clm_apply hg_diff
    have h3 : DifferentiableAt ℝ (deriv Φ ∘ fun y ↦ ‖∇ (u t) y‖ ^ 2) x :=
      ((hΦ'3.of_le one_le_two).differentiableAt one_ne_zero).comp x hnormsq
    have heq_A : (fun y ↦ diffusionOp Φ (∇ (u t) y)) =
        fun y ↦ (2 * deriv (deriv Φ) (‖∇ (u t) y‖ ^ 2)) • smulR (dualL (∇ (u t) y)) (∇ (u t) y) +
          (deriv Φ ∘ fun y ↦ ‖∇ (u t) y‖ ^ 2) y • ContinuousLinearMap.id ℝ E := by
      ext y w
      simp [diffusionOp_apply, dualL, dualLin, smulR, smul_smul]
    rw [heq_A]
    exact (h1.smul h2).add (h3.smul_const (ContinuousLinearMap.id ℝ E))
  have hH_diff : DifferentiableAt ℝ (hessianOperator (u t)) x :=
    (hu.contDiffAt_hessianOperator (by norm_num : (1 : WithTop ℕ∞) + 2 ≤ 3)).differentiableAt
      one_ne_zero
  have hHv : HasFDerivAt (fun y ↦ hessianOperator (u t) y (∇ (u t) y))
      (fderiv ℝ (fun y ↦ hessianOperator (u t) y v₀) x + H.comp H) x := by
    have ha1 : HasFDerivAt (fun y ↦ hessianOperator (u t) y (∇ (u t) y))
        (H.comp H + (fderiv ℝ (hessianOperator (u t)) x).flip v₀) x :=
      hH_diff.hasFDerivAt.clm_apply hu2.hasFDerivAt_gradient
    have ha2 : HasFDerivAt (fun y ↦ hessianOperator (u t) y v₀)
        ((fderiv ℝ (hessianOperator (u t)) x).flip v₀) x := by
      simpa using hH_diff.hasFDerivAt.clm_apply (hasFDerivAt_const v₀ x)
    rw [ha2.fderiv, add_comm]
    exact ha1
  have hA0 : HasFDerivAt (fun y ↦ diffusionOp Φ (∇ (u t) y) (H v₀))
      ((fderiv ℝ (fun y ↦ diffusionOp Φ (∇ (u t) y)) x).flip (H v₀)) x := by
    simpa using hA_diff.hasFDerivAt.clm_apply (hasFDerivAt_const (H v₀) x)
  have hterm1 : HasFDerivAt
      (fun y ↦ (2 : ℝ) • diffusionOp Φ (∇ (u t) y) (hessianOperator (u t) y (∇ (u t) y)))
      ((2 : ℝ) • (fderiv ℝ (fun y ↦ diffusionOp Φ (∇ (u t) y) (H v₀)) x +
        (diffusionOp Φ v₀).comp
          (fderiv ℝ (fun y ↦ hessianOperator (u t) y v₀) x + H.comp H))) x := by
    have hAHv : HasFDerivAt
        (fun y ↦ diffusionOp Φ (∇ (u t) y) (hessianOperator (u t) y (∇ (u t) y)))
        ((diffusionOp Φ v₀).comp
            (fderiv ℝ (fun y ↦ hessianOperator (u t) y v₀) x + H.comp H) +
          (fderiv ℝ (fun y ↦ diffusionOp Φ (∇ (u t) y)) x).flip (H v₀)) x :=
      hA_diff.hasFDerivAt.clm_apply hHv
    rw [← hA0.fderiv, add_comm] at hAHv
    exact hAHv.const_smul (2 : ℝ)
  have hflux_v0 : fderiv ℝ (fun y ↦ diffusionOp Φ (∇ (u t) y) (hessianOperator (u t) y v₀)) x =
      fderiv ℝ (fun y ↦ diffusionOp Φ (∇ (u t) y) (H v₀)) x +
        (diffusionOp Φ v₀).comp (fderiv ℝ (fun y ↦ hessianOperator (u t) y v₀) x) := by
    have h2 : HasFDerivAt (fun y ↦ hessianOperator (u t) y v₀)
        ((fderiv ℝ (hessianOperator (u t)) x).flip v₀) x := by
      simpa using hH_diff.hasFDerivAt.clm_apply (hasFDerivAt_const v₀ x)
    have h1 : HasFDerivAt (fun y ↦ diffusionOp Φ (∇ (u t) y) (hessianOperator (u t) y v₀))
        ((diffusionOp Φ v₀).comp ((fderiv ℝ (hessianOperator (u t)) x).flip v₀) +
          (fderiv ℝ (fun y ↦ diffusionOp Φ (∇ (u t) y)) x).flip (H v₀)) x :=
      hA_diff.hasFDerivAt.clm_apply h2
    rw [← h2.fderiv, ← hA0.fderiv, add_comm] at h1
    exact h1.fderiv
  have hfu : HasFDerivAt (u t) (innerSL ℝ v₀) x :=
    hasGradientAt_iff_hasFDerivAt.mp ((hu.differentiableAt (by norm_num)).hasGradientAt)
  have hterm2 : HasFDerivAt (fun y ↦ (2 * f (u t y)) • ∇ (u t) y)
      ((2 * f (u t x)) • H +
        ((2 : ℝ) • (deriv f (u t x) • innerSL ℝ v₀)).smulRight v₀) x :=
    ((HasDerivAt.comp_hasFDerivAt x hf.hasDerivAt hfu).const_mul (2 : ℝ)).smul
      hu2.hasFDerivAt_gradient
  have htot : HasFDerivAt
      (fun y ↦ (2 : ℝ) • diffusionOp Φ (∇ (u t) y) (hessianOperator (u t) y (∇ (u t) y)) -
        (2 * f (u t y)) • ∇ (u t) y)
      ((2 : ℝ) • (fderiv ℝ (fun y ↦ diffusionOp Φ (∇ (u t) y) (H v₀)) x +
        (diffusionOp Φ v₀).comp
          (fderiv ℝ (fun y ↦ hessianOperator (u t) y v₀) x + H.comp H)) -
        ((2 * f (u t x)) • H +
          ((2 : ℝ) • (deriv f (u t x) • innerSL ℝ v₀)).smulRight v₀)) x :=
    hterm1.sub hterm2
  rw [bochnerDivTerm_def, Filter.EventuallyEq.fderiv_eq hflux_ev, htot.fderiv]
  have htr_smul : LinearMap.trace ℝ E
      (((2 : ℝ) • (deriv f (u t x) • innerSL ℝ v₀)).smulRight v₀).toLinearMap =
      2 * deriv f (u t x) * ‖v₀‖ ^ 2 := by
    let b := stdOrthonormalBasis ℝ E
    rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis]
    simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.smulRight_apply, smul_apply, innerSL_apply_apply,
      OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply, inner_smul_right, smul_eq_mul]
    have hsum : ∑ i, (2 * (deriv f (u t x) * ⟪v₀, b i⟫_ℝ)) * ⟪b i, v₀⟫_ℝ =
        2 * deriv f (u t x) * ⟪∑ i, ⟪b i, v₀⟫_ℝ • b i, v₀⟫_ℝ := by
      rw [sum_inner, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_smul_left, RCLike.conj_to_real, real_inner_comm v₀ (b i)]
      ring
    have hv : ∑ i, ⟪b i, v₀⟫_ℝ • b i = v₀ := by
      simpa only [OrthonormalBasis.repr_apply_apply] using b.sum_repr v₀
    rw [hsum, hv, real_inner_self_eq_norm_sq]
  have htrH : LinearMap.trace ℝ E H.toLinearMap = Δ (u t) x := by
    rw [TauCeti.laplacian_eq_trace_iteratedGradientChain_one, iteratedGradientChain_succ,
      iteratedGradientChain_zero, fderiv_gradient]
  have htr_comb : LinearMap.trace ℝ E
      (fderiv ℝ (fun y ↦ diffusionOp Φ (∇ (u t) y) (H v₀)) x +
        (diffusionOp Φ v₀).comp
          (fderiv ℝ (fun y ↦ hessianOperator (u t) y v₀) x + H.comp H)).toLinearMap =
      fluxDivDirection Φ (u t) x v₀ +
        LinearMap.trace ℝ E
          ((diffusionOp Φ v₀).toLinearMap ∘ₗ (H.toLinearMap ∘ₗ H.toLinearMap)) := by
    have heq_op : (fderiv ℝ (fun y ↦ diffusionOp Φ (∇ (u t) y) (H v₀)) x +
          (diffusionOp Φ v₀).comp
            (fderiv ℝ (fun y ↦ hessianOperator (u t) y v₀) x + H.comp H)).toLinearMap =
        (fderiv ℝ (fun y ↦ diffusionOp Φ (∇ (u t) y) (hessianOperator (u t) y v₀)) x).toLinearMap +
          ((diffusionOp Φ v₀).toLinearMap ∘ₗ (H.toLinearMap ∘ₗ H.toLinearMap)) := by
      rw [hflux_v0]
      ext z
      simp [add_assoc]
    rw [heq_op, map_add, fluxDivDirection_def]
  simp only [ContinuousLinearMap.toLinearMap_sub, ContinuousLinearMap.toLinearMap_smul,
    map_sub, map_smul, smul_eq_mul, htr_comb]
  simp only [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul,
    map_add, map_smul, smul_eq_mul, htr_smul, htrH]
  have hpde0 : quasilinearParabolicLHS Φ (u t) x =
      f (u t x) + deriv Φ (‖∇ (u t) x‖ ^ 2) * timeDeriv u t x :=
    hpde_nhds.self_of_nhds
  have hdiff_pde := differentiatedParabolicPDE hu hΦ hf hut hpde_nhds v₀
  have hnorm_pde := normalizedParabolicPDE hpde0 hΛ
  have hdiv_inner := normalizedDiffusionDivInner_eq hu2 hΦ hΛ
  have hΔ_rel : Δ (u t) x =
      normalizedParabolicLHS Φ (u t) x + normalizedDiffusionDivInner Φ (u t) x := by
    rw [normalizedParabolicLHS_eq_div, quasilinearParabolicLHS_def,
      trace_diffusionOp_comp_hessianOperator, hdiv_inner]
    have hΛ_def : structureFn Φ (‖∇ (u t) x‖ ^ 2) =
        2 * ‖∇ (u t) x‖ ^ 2 * deriv (deriv Φ) (‖∇ (u t) x‖ ^ 2) +
          deriv Φ (‖∇ (u t) x‖ ^ 2) :=
      structureFn_def _ _
    field_simp [hΛ]
    rw [hΛ_def]
    ring
  rw [hdiff_pde, hΔ_rel, hnorm_pde]
  simp only [v₀, H, real_inner_self_eq_norm_sq, infinityLaplacian_def]
  ring

/-- **Conclusions of Parts II and III** (`garofalo-1993-notes-scan.pdf`, PDF p. 10 and p. 4):
at any space-time point where $\nabla P = 0$ and $P_t = 0$, the Bochner divergence satisfies
$$\mathrm{div}(D(\Phi, \nabla u) \cdot \nabla P) =
2\left(\mathrm{tr}(A(\Phi, \nabla u) \circ H_u^2) - \frac{f(u)^2}{\Lambda(\|\nabla u\|^2)}\right)$$
whenever $\Phi'(\|\nabla u\|^2) \ne 0$ and $\Lambda(\|\nabla u\|^2) \ne 0$. -/
theorem bochnerDivTerm_eq_of_stationary
    {Φ f ψ F : ℝ → ℝ} {u : ℝ → E → ℝ} {t : ℝ} {x : E}
    (hu : ContDiffAt ℝ 3 (u t) x)
    (hΦ : ContDiffAt ℝ 3 Φ (‖∇ (u t) x‖ ^ 2))
    (hf : DifferentiableAt ℝ f (u t x))
    (hψ_eq : ∀ᶠ s in 𝓝 (‖∇ (u t) x‖ ^ 2), HasDerivAt ψ (structureFn Φ s) s)
    (hF_eq : ∀ᶠ r in 𝓝 (u t x), HasDerivAt F (f r) r)
    (hut_t : DifferentiableAt ℝ (fun τ ↦ u τ x) t)
    (hgradt : HasDerivAt (fun τ ↦ ∇ (u τ) x) (∇ (timeDeriv u t) x) t)
    (hut : ContDiffAt ℝ 2 (timeDeriv u t) x)
    (hpde_nhds : ∀ᶠ y in 𝓝 x,
      quasilinearParabolicLHS Φ (u t) y =
        f (u t y) + deriv Φ (‖∇ (u t) y‖ ^ 2) * timeDeriv u t y)
    (hDP : ∇ (auxiliaryFunctional ψ F u t) x = 0)
    (hPt : timeDeriv (auxiliaryFunctional ψ F u) t x = 0)
    (hΦ' : deriv Φ (‖∇ (u t) x‖ ^ 2) ≠ 0)
    (hΛ : structureFn Φ (‖∇ (u t) x‖ ^ 2) ≠ 0) :
    bochnerDivTerm Φ ψ F u t x =
      2 * (LinearMap.trace ℝ E
            ((diffusionOp Φ (∇ (u t) x)).toLinearMap ∘ₗ
              ((hessianOperator (u t) x).toLinearMap ∘ₗ (hessianOperator (u t) x).toLinearMap)) -
          f (u t x) ^ 2 / structureFn Φ (‖∇ (u t) x‖ ^ 2)) := by
  have hu2 : ContDiffAt ℝ 2 (u t) x := hu.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
  have hψ : HasDerivAt ψ (structureFn Φ (‖∇ (u t) x‖ ^ 2)) (‖∇ (u t) x‖ ^ 2) :=
    hψ_eq.self_of_nhds
  have hF : HasDerivAt F (f (u t x)) (u t x) := hF_eq.self_of_nhds
  have hpde0 : quasilinearParabolicLHS Φ (u t) x =
      f (u t x) + deriv Φ (‖∇ (u t) x‖ ^ 2) * timeDeriv u t x :=
    hpde_nhds.self_of_nhds
  rw [bochnerDivTerm_eq_general hu hΦ hf hψ_eq hF_eq hut hpde_nhds hΛ,
    inner_gradient_timeDeriv_of_timeDeriv_auxiliaryFunctional_eq_zero hut_t hgradt hψ hF hPt hΛ,
    infinityLaplacian_of_gradient_auxiliaryFunctional_eq_zero hu2 hψ hF hDP hΛ,
    normalizedDiffusionDivInner_eq_of_stationary hu2 hΦ hψ hF hpde0 hDP hΦ' hΛ]
  ring

end Bochner

end Papers.arxiv_2609_13209
