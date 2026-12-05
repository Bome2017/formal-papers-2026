module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Reich, "A McKean-Pontrygin
   maximum principle for entropic-regularized optimal transport", arXiv:2603.30019,
   https://arxiv.org/abs/2603.30019v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_30019.Defs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.Gradient

/-!
# Hamilton--Jacobi--Bellman, Fokker--Planck, and Schrödinger Potentials

This module formalizes Section 2 of Sebastian Reich, *"A McKean--Pontrygin maximum principle
for entropic-regularized optimal transport"* (`arXiv:2603.30019`, lines 174--199), deriving
the gradient Hamilton--Jacobi--Bellman (HJB) equation, `β_t`-gauge invariance, the scalar HJB
and Fokker--Planck equations, the Benamou--Brenier deterministic limit, the Schrödinger potential
factorization, and the Hopf--Cole exponential identity.

## Main declarations

- `generatorL`, `adjointGeneratorL`, `adjointGeneratorL_zero_S`: Kolmogorov generator
  `ℒ_u f = ⟨∇_x f, u⟩ + Σ : D_x² f` and its `L²`-adjoint `ℒ_u^† ρ` (equations (17)--(18)).
- `optimalControlLaw`, `matVec_inv_optimalControlLaw`, `optimalControlLaw_eq_of_matVec_inv`:
  optimal feedback control law `u(x) = R ∇_x ψ(x)`.
- `hasDerivAt_spatialGrad_comp`, `gradient_hjb_of_mckean_pontryagin`, `spatialGrad_hjb_rhs`:
  total derivative chain rule (equation (19)), gradient HJB equation (equation (20)) with
  `β_t`-gauge cancellation, and spatial gradient consistency with the scalar HJB equation (18).
- `fokker_planck_of_continuity_and_constraint` and `liouville_of_continuity_and_constraint_zero_S`:
  Fokker--Planck equation `∂_t ρ_t = ℒ_{u_t}^† ρ_t` (equation (17)) and deterministic
  Benamou--Brenier Liouville specialization (`Σ = 0`).
- `schrodingerHatPhi`, `schrodingerPhi`, `schrodinger_factorization`,
  `optimalControlLaw_eq_grad_log_hatPhi`, and `hopf_cole_generator_identity`: Schrödinger
  potential factorization `φ̂_t = exp(ψ_t)`, `ρ_t = φ_t φ̂_t` (equation (21)), and exponential
  generator identity.

## Source correspondence

- Equation (17): `adjointGeneratorL`, `fokker_planck_of_continuity_and_constraint`,
  `liouville_of_continuity_and_constraint_zero_S`.
- Equation (18): `generatorL`, `optimalControlLaw`, `spatialGrad_hjb_rhs`.
- Equations (19)--(20): `hasDerivAt_spatialGrad_comp`, `gradient_hjb_of_mckean_pontryagin`.
- Equation (21): `schrodingerHatPhi`, `schrodingerPhi`, `schrodinger_factorization`,
  `optimalControlLaw_eq_grad_log_hatPhi`.

## Formalization Notes

- None.
-/

public section

namespace Papers.arxiv_2603_30019

open MeasureTheory ProbabilityTheory Matrix
open scoped InnerProductSpace Gradient Topology

section Helpers

variable {d : ℕ}

private noncomputable def coordCLM (d : ℕ) (i : Fin d) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i ∘L
    (EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap

private noncomputable def matVecCLM (A : Matrix (Fin d) (Fin d) ℝ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap ∘L
    (Matrix.toLin' A).toContinuousLinearMap ∘L
    (EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap

private theorem matVecCLM_apply (A : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    matVecCLM A v = matVec A v := by
  ext i
  simp [matVecCLM, matVec_apply, Matrix.mulVec, dotProduct]

private theorem matVec_matVec (A B : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    matVec A (matVec B v) = matVec (A * B) v := by
  ext i
  simp only [matVec_apply, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

private theorem matVec_add_right (A : Matrix (Fin d) (Fin d) ℝ)
    (v w : EuclideanSpace ℝ (Fin d)) :
    matVec A (v + w) = matVec A v + matVec A w := by
  ext i
  simp only [matVec_apply, PiLp.add_apply, mul_add, Finset.sum_add_distrib]

private theorem matVec_smul_right (A : Matrix (Fin d) (Fin d) ℝ) (c : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    matVec A (c • v) = c • matVec A v := by
  ext i
  simp only [matVec_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

private theorem inner_matVec_symm {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm)
    (v w : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (matVec A v) w = inner ℝ v (matVec A w) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, matVec_apply]
  have hl : ∑ i : Fin d, w.ofLp i * (∑ j : Fin d, A i j * v.ofLp j) =
      ∑ i : Fin d, ∑ j : Fin d, w.ofLp i * (A i j * v.ofLp j) :=
    Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
  have hr : ∑ i : Fin d, (∑ j : Fin d, A i j * w.ofLp j) * v.ofLp i =
      ∑ i : Fin d, ∑ j : Fin d, (A i j * w.ofLp j) * v.ofLp i :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_mul _ _ _
  rw [hl, hr, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hij : A j i = A i j := by
    have := congr_fun (congr_fun hA j) i
    simpa [Matrix.transpose_apply] using this.symm
  rw [hij]
  ring

private theorem spatialGrad_add {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    spatialGrad (fun y ↦ f y + g y) x = spatialGrad f x + spatialGrad g x := by
  ext i
  have hsum : (fun y ↦ f y + g y) = f + g := rfl
  simp only [spatialGrad_apply, PiLp.add_apply, hsum, fderiv_add hf hg, add_apply]

private theorem spatialDiv_congr_of_eventuallyEq
    {v w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (h : v =ᶠ[𝓝 x] w) :
    spatialDiv v x = spatialDiv w x := by
  simp only [spatialDiv_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : (fun y ↦ v y i) =ᶠ[𝓝 x] (fun y ↦ w y i) :=
    h.mono fun y hy ↦ congr_fun (congr_arg _ hy) i
  rw [hi.fderiv_eq]

private theorem spatialDiv_zero (x : EuclideanSpace ℝ (Fin d)) :
    spatialDiv (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : EuclideanSpace ℝ (Fin d))) x = 0 := by
  simp [spatialDiv_def]

private theorem differentiableAt_spatialGrad {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ (fderiv ℝ f) x) :
    DifferentiableAt ℝ (spatialGrad f) x := by
  have hpi : DifferentiableAt ℝ
      (fun y (i : Fin d) ↦ fderiv ℝ f y (EuclideanSpace.single i 1)) x := by
    rw [differentiableAt_pi]
    intro i
    exact ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).hasFDerivAt.comp x
      hf.hasFDerivAt).differentiableAt
  have heq : spatialGrad f = (EuclideanSpace.equiv (Fin d) ℝ).symm ∘
      fun y (i : Fin d) ↦ fderiv ℝ f y (EuclideanSpace.single i 1) := by
    ext y i
    exact spatialGrad_apply f y i
  rw [heq]
  exact (EuclideanSpace.equiv (Fin d) ℝ).symm.differentiableAt.comp x hpi

private theorem fderiv_spatialGrad_apply {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ (fderiv ℝ f) x)
    (v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (spatialGrad f) x v = matVec (spatialHessian f x) v := by
  ext i
  have hdiff : DifferentiableAt ℝ (spatialGrad f) x := differentiableAt_spatialGrad hf
  have hcoord : HasFDerivAt (fun y ↦ spatialGrad f y i)
      ((coordCLM d i).comp (fderiv ℝ (spatialGrad f) x)) x :=
    (coordCLM d i).hasFDerivAt.comp x hdiff.hasFDerivAt
  have heval : HasFDerivAt (fun y ↦ fderiv ℝ f y (EuclideanSpace.single i 1))
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).comp
        (fderiv ℝ (fderiv ℝ f) x)) x :=
    ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).hasFDerivAt
      (x := fderiv ℝ f x)).comp x hf.hasFDerivAt
  have hfun : (fun y ↦ spatialGrad f y i) =
      fun y ↦ fderiv ℝ f y (EuclideanSpace.single i 1) := by
    ext y
    exact spatialGrad_apply f y i
  rw [hfun] at hcoord
  have hv : fderiv ℝ (spatialGrad f) x v i =
      fderiv ℝ (fderiv ℝ f) x v (EuclideanSpace.single i 1) := by
    have h1 := congr_arg (fun L ↦ L v) (hcoord.unique heval)
    simpa [coordCLM] using h1
  rw [hv, ← TauCeti.inner_hessianOperator_left, ← matVec_spatialHessian_eq_hessianOperator]
  simp [PiLp.inner_apply, PiLp.single_apply]

end Helpers

section GeneratorsAndControl

variable {d : ℕ}

/-- Kolmogorov generator `ℒ_u f(x) = ⟨∇_x f(x), u(x)⟩ + Σ : D_x² f(x)` (equation (18)). -/
noncomputable def generatorL (S : Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  inner ℝ (spatialGrad f x) (u x) + frobeniusInner S (spatialHessian f x)

theorem generatorL_def (S : Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    generatorL S u f x =
      inner ℝ (spatialGrad f x) (u x) + frobeniusInner S (spatialHessian f x) := by
  unfold generatorL
  rfl

/-- Formal `L²`-adjoint generator `ℒ_u^† ρ(x) = -∇_x · (ρ u)(x) + ∇_x · (Σ ∇_x ρ)(x)`
(equation (17)). -/
noncomputable def adjointGeneratorL (S : Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -spatialDiv (fun y ↦ ρ y • u y) x + spatialDiv (fun y ↦ matVec S (spatialGrad ρ y)) x

theorem adjointGeneratorL_def (S : Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    adjointGeneratorL S u ρ x =
      -spatialDiv (fun y ↦ ρ y • u y) x + spatialDiv (fun y ↦ matVec S (spatialGrad ρ y)) x := by
  unfold adjointGeneratorL
  rfl

/-- When `Σ = 0`, the adjoint generator reduces to the Liouville transport operator
`-∇_x · (ρ u)`. -/
theorem adjointGeneratorL_zero_S
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    adjointGeneratorL 0 u ρ x = -spatialDiv (fun y ↦ ρ y • u y) x := by
  have h0 : (fun y ↦ matVec (0 : Matrix (Fin d) (Fin d) ℝ) (spatialGrad ρ y)) = fun _ ↦ 0 := by
    ext y
    simp
  rw [adjointGeneratorL_def, h0, spatialDiv_zero, add_zero]

/-- Optimal feedback control law `u(x) = R ∇_x ψ(x)` (equations (13a), (13c), and (18)). -/
noncomputable def optimalControlLaw (R : Matrix (Fin d) (Fin d) ℝ)
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  matVec R (spatialGrad ψ x)

theorem optimalControlLaw_def (R : Matrix (Fin d) (Fin d) ℝ)
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    optimalControlLaw R ψ x = matVec R (spatialGrad ψ x) := by
  unfold optimalControlLaw
  rfl

/-- Inverting `R` on `u(x) = R ∇_x ψ(x)` recovers `R⁻¹ u(x) = ∇_x ψ(x)`. -/
theorem matVec_inv_optimalControlLaw {R : Matrix (Fin d) (Fin d) ℝ} (hR : IsUnit R.det)
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    matVec R⁻¹ (optimalControlLaw R ψ x) = spatialGrad ψ x := by
  rw [optimalControlLaw_def, matVec_matVec, Matrix.nonsing_inv_mul R hR, matVec_one]

/-- Solving the stationarity condition `R⁻¹ u = ∇_x ψ(x)` for invertible `R` yields
`u = optimalControlLaw R ψ x`. -/
theorem optimalControlLaw_eq_of_matVec_inv {R : Matrix (Fin d) (Fin d) ℝ} (hR : IsUnit R.det)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} {x u : EuclideanSpace ℝ (Fin d)}
    (hu : matVec R⁻¹ u = spatialGrad ψ x) :
    u = optimalControlLaw R ψ x := by
  rw [optimalControlLaw_def, ← hu, matVec_matVec, Matrix.mul_nonsing_inv R hR, matVec_one]

end GeneratorsAndControl

section GradientHJB

variable {d : ℕ}

/-- Total time-derivative chain rule along `t ↦ X_t(a)` (equation (19)):
`Ṗ_t(a) = ∂_t ∇_x ψ_t(X_t(a)) + D_x² ψ_t(X_t(a)) Ẋ_t(a)`. -/
theorem hasDerivAt_spatialGrad_comp
    {ψ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {dtSpatialGrad : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {X Xdot P Pdot : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {t : ℝ} {a : EuclideanSpace ℝ (Fin d)}
    (hjoint : DifferentiableAt ℝ
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ spatialGrad (ψ p.1) p.2) (t, X t a))
    (ht : HasDerivAt (fun s ↦ spatialGrad (ψ s) (X t a)) (dtSpatialGrad t (X t a)) t)
    (hx : DifferentiableAt ℝ (fderiv ℝ (ψ t)) (X t a))
    (hX : HasDerivAt (fun s ↦ X s a) (Xdot t a) t)
    (hP : HasDerivAt (fun s ↦ P s a) (Pdot t a) t)
    (hconstr : ∀ s, P s a = spatialGrad (ψ s) (X s a)) :
    Pdot t a = dtSpatialGrad t (X t a) + matVec (spatialHessian (ψ t) (X t a)) (Xdot t a) := by
  let g : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun p ↦ spatialGrad (ψ p.1) p.2
  let Dg := fderiv ℝ g (t, X t a)
  have hp1 : HasDerivAt (fun s : ℝ ↦ (s, X t a)) ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d))) t := by
    simpa using
      ((hasDerivAt_id t).hasFDerivAt.prodMk (hasDerivAt_const t (X t a)).hasFDerivAt).hasDerivAt
  have h1 : HasDerivAt (g ∘ fun s : ℝ ↦ (s, X t a))
      (Dg ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d)))) t :=
    (hjoint.hasFDerivAt (x := (t, X t a))).comp_hasDerivAt t hp1
  have hDg1 : Dg ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d))) = dtSpatialGrad t (X t a) :=
    h1.unique ht
  have h2 : HasFDerivAt (spatialGrad (ψ t))
      (Dg.comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))) (X t a) :=
    (hjoint.hasFDerivAt (x := (t, X t a))).comp (X t a)
      ((hasFDerivAt_const (𝕜 := ℝ) t (X t a)).prodMk (hasFDerivAt_id (X t a)))
  have hDg2 : Dg ((0 : ℝ), Xdot t a) = matVec (spatialHessian (ψ t) (X t a)) (Xdot t a) := by
    have h2' := congr_arg (fun L ↦ L (Xdot t a)) h2.fderiv
    simpa [fderiv_spatialGrad_apply hx] using h2'.symm
  have hpX : HasDerivAt (fun s : ℝ ↦ (s, X s a)) ((1 : ℝ), Xdot t a) t := by
    simpa using ((hasDerivAt_id t).hasFDerivAt.prodMk hX.hasFDerivAt).hasDerivAt
  have hcomp : HasDerivAt (g ∘ fun s : ℝ ↦ (s, X s a))
      (Dg ((1 : ℝ), Xdot t a)) t :=
    (hjoint.hasFDerivAt (x := (t, X t a))).comp_hasDerivAt t hpX
  have hP' : HasDerivAt (fun s ↦ spatialGrad (ψ s) (X s a)) (Pdot t a) t := by
    simpa only [hconstr] using hP
  have hpair : ((1 : ℝ), Xdot t a) =
      ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d))) + ((0 : ℝ), Xdot t a) := by
    ext <;> simp
  calc Pdot t a = Dg ((1 : ℝ), Xdot t a) := hP'.unique hcomp
    _ = Dg ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d))) + Dg ((0 : ℝ), Xdot t a) := by
        rw [hpair, map_add]
    _ = dtSpatialGrad t (X t a) + matVec (spatialHessian (ψ t) (X t a)) (Xdot t a) := by
        rw [hDg1, hDg2]

/-- Gradient HJB equation and `β_t`-gauge invariance (equation (20)): combining equation (19)
with the McKean--Pontryagin evolution equations `Ẋ_t = U_t + β_t(X_t)` and
`-Ṗ_t = ∇_x (Σ : D_x² ψ_t)(X_t) - D_x² ψ_t(X_t) β_t(X_t)` eliminates `β_t` identically. -/
theorem gradient_hjb_of_mckean_pontryagin
    {S : Matrix (Fin d) (Fin d) ℝ}
    {ψ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {dtSpatialGrad : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {X Xdot Pdot U β : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {t : ℝ} {a : EuclideanSpace ℝ (Fin d)}
    (hchain : Pdot t a =
      dtSpatialGrad t (X t a) + matVec (spatialHessian (ψ t) (X t a)) (Xdot t a))
    (hX : Xdot t a = U t a + β t (X t a))
    (hP : -Pdot t a =
      spatialGrad (fun y ↦ frobeniusInner S (spatialHessian (ψ t) y)) (X t a) -
        matVec (spatialHessian (ψ t) (X t a)) (β t (X t a))) :
    -dtSpatialGrad t (X t a) =
      matVec (spatialHessian (ψ t) (X t a)) (U t a) +
        spatialGrad (fun y ↦ frobeniusInner S (spatialHessian (ψ t) y)) (X t a) := by
  rw [hX, matVec_add_right] at hchain
  have hsum : Pdot t a + (-Pdot t a) = 0 := add_neg_cancel _
  nth_rw 1 [hchain] at hsum
  rw [hP] at hsum
  calc
    -dtSpatialGrad t (X t a)
        = (dtSpatialGrad t (X t a) +
            (matVec (spatialHessian (ψ t) (X t a)) (U t a) +
              matVec (spatialHessian (ψ t) (X t a)) (β t (X t a))) +
            (spatialGrad (fun y ↦ frobeniusInner S (spatialHessian (ψ t) y)) (X t a) -
              matVec (spatialHessian (ψ t) (X t a)) (β t (X t a)))) -
            dtSpatialGrad t (X t a) := by
          rw [hsum, zero_sub]
    _ = matVec (spatialHessian (ψ t) (X t a)) (U t a) +
          spatialGrad (fun y ↦ frobeniusInner S (spatialHessian (ψ t) y)) (X t a) := by
          abel

end GradientHJB

section ScalarHJBAndFokkerPlanck

variable {d : ℕ}

/-- Spatial gradient consistency with the scalar HJB equation (18): for symmetric positive
definite `R` and `C³` potential `ψ`, with `u = optimalControlLaw R ψ`, the spatial gradient of
`ℒ_u ψ - (1 / 2) ‖u‖_R²` equals the right-hand side `D_x² ψ u + ∇_x (Σ : D_x² ψ)` of (20). -/
theorem spatialGrad_hjb_rhs
    {R S : Matrix (Fin d) (Fin d) ℝ} (hR : R.PosDef)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hψ : ContDiffAt ℝ 3 ψ x) :
    let u := optimalControlLaw R ψ
    spatialGrad (fun y ↦ generatorL S u ψ y - (1 / 2 : ℝ) * weightedNormSq R (u y)) x =
      matVec (spatialHessian ψ x) (u x) +
        spatialGrad (fun y ↦ frobeniusInner S (spatialHessian ψ y)) x := by
  intro u
  have hR_det : IsUnit R.det := IsUnit.mk0 R.det hR.det_pos.ne'
  have hR_symm : R.IsSymm := hR.isHermitian.isSymm
  have hquad : ∀ y, inner ℝ (spatialGrad ψ y) (u y) - (1 / 2 : ℝ) * weightedNormSq R (u y) =
      (1 / 2 : ℝ) * inner ℝ (spatialGrad ψ y) (matVec R (spatialGrad ψ y)) := by
    intro y
    have hinv : matVec R⁻¹ (u y) = spatialGrad ψ y := matVec_inv_optimalControlLaw hR_det ψ y
    have hu : u y = matVec R (spatialGrad ψ y) := optimalControlLaw_def R ψ y
    rw [weightedNormSq_eq_inner, hinv, hu,
      real_inner_comm (matVec R (spatialGrad ψ y)) (spatialGrad ψ y)]
    ring
  have hrewrite : (fun y ↦ generatorL S u ψ y - (1 / 2 : ℝ) * weightedNormSq R (u y)) =
      fun y ↦ (1 / 2 : ℝ) * inner ℝ (spatialGrad ψ y) (matVec R (spatialGrad ψ y)) +
        frobeniusInner S (spatialHessian ψ y) := by
    ext y
    rw [generatorL_def]
    linarith [hquad y]
  rw [hrewrite]
  have hf1 : ContDiffAt ℝ 2 (fderiv ℝ ψ) x := hψ.fderiv_right (by norm_num)
  have hf2_cd : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ ψ)) x := hf1.fderiv_right (by norm_num)
  have hf2 : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ ψ)) x := hf2_cd.differentiableAt one_ne_zero
  have hf1_diff : DifferentiableAt ℝ (fderiv ℝ ψ) x :=
    hf1.differentiableAt (by norm_num)
  have hg : DifferentiableAt ℝ (spatialGrad ψ) x := differentiableAt_spatialGrad hf1_diff
  let L := matVecCLM R
  have hd_inner : HasFDerivAt
      (fun y ↦ (1 / 2 : ℝ) * inner ℝ (spatialGrad ψ y) (L (spatialGrad ψ y)))
      ((1 / 2 : ℝ) •
        (fderivInnerCLM ℝ (spatialGrad ψ x, L (spatialGrad ψ x)) ∘L
          (fderiv ℝ (spatialGrad ψ) x).prod (L.comp (fderiv ℝ (spatialGrad ψ) x)))) x :=
    ((hg.hasFDerivAt).inner ℝ (L.hasFDerivAt.comp x hg.hasFDerivAt)).const_smul (1 / 2 : ℝ)
  have hfunL : (fun y ↦ (1 / 2 : ℝ) * inner ℝ (spatialGrad ψ y) (matVec R (spatialGrad ψ y))) =
      fun y ↦ (1 / 2 : ℝ) * inner ℝ (spatialGrad ψ y) (L (spatialGrad ψ y)) := by
    ext y
    rw [matVecCLM_apply]
  have hgrad1 :
      spatialGrad (fun y ↦ (1 / 2 : ℝ) * inner ℝ (spatialGrad ψ y) (L (spatialGrad ψ y))) x =
        matVec (spatialHessian ψ x) (u x) := by
    ext i
    rw [spatialGrad_apply, hd_inner.fderiv]
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, fderivInnerCLM_apply, smul_eq_mul, L, matVecCLM_apply,
      fderiv_spatialGrad_apply hf1_diff]
    have hsymR : inner ℝ (spatialGrad ψ x) (matVec R (matVec (spatialHessian ψ x)
        (EuclideanSpace.single i 1))) =
        inner ℝ (matVec (spatialHessian ψ x) (EuclideanSpace.single i 1))
          (matVec R (spatialGrad ψ x)) := by
      rw [← inner_matVec_symm hR_symm, real_inner_comm]
    rw [hsymR]
    have hhalf : (1 / 2 : ℝ) * (inner ℝ (matVec (spatialHessian ψ x) (EuclideanSpace.single i 1))
        (matVec R (spatialGrad ψ x)) +
        inner ℝ (matVec (spatialHessian ψ x) (EuclideanSpace.single i 1))
          (matVec R (spatialGrad ψ x))) =
        inner ℝ (matVec (spatialHessian ψ x) (EuclideanSpace.single i 1)) (u x) := by
      have hu : u x = matVec R (spatialGrad ψ x) := optimalControlLaw_def R ψ x
      rw [hu]
      ring
    rw [hhalf, inner_matVec_symm (spatialHessian_isSymm (hψ.of_le (by norm_num)))]
    simp [PiLp.inner_apply, PiLp.single_apply]
  have hdiff2 : DifferentiableAt ℝ (fun y ↦ frobeniusInner S (spatialHessian ψ y)) x := by
    have heq : (fun y ↦ frobeniusInner S (spatialHessian ψ y)) =
        fun y ↦ ∑ i : Fin d, ∑ j : Fin d, S i j * spatialHessian ψ y i j := by
      ext y
      exact frobeniusInner_apply S (spatialHessian ψ y)
    rw [heq]
    refine DifferentiableAt.fun_sum fun i _ ↦ DifferentiableAt.fun_sum fun j _ ↦ ?_
    refine (differentiableAt_const (S i j)).mul ?_
    have hij : (fun y ↦ spatialHessian ψ y i j) =
        fun y ↦
          fderiv ℝ (fderiv ℝ ψ) y (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) := by
      ext y
      exact spatialHessian_apply ψ y i j
    rw [hij]
    have heval1 : DifferentiableAt ℝ
        (fun y ↦ fderiv ℝ (fderiv ℝ ψ) y (EuclideanSpace.single j 1)) x := by
      exact ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
        (EuclideanSpace.single j 1)).hasFDerivAt.comp x hf2.hasFDerivAt).differentiableAt
    exact ((ContinuousLinearMap.apply ℝ ℝ
      (EuclideanSpace.single i 1)).hasFDerivAt.comp x heval1.hasFDerivAt).differentiableAt
  rw [← hfunL] at hgrad1
  exact (spatialGrad_add (by rw [hfunL]; exact hd_inner.differentiableAt) hdiff2).trans
    (by rw [hgrad1])

/-- Fokker--Planck equation (equation (17)): eliminating the gauge field `β_t` between the
continuity equation `∂_t ρ_t + ∇_x · (ρ_t (u_t + β_t)) = 0` and the stationary constraint
`∇_x · (ρ_t (β_t + Σ ∇_x log ρ_t)) = 0` yields `∂_t ρ_t = ℒ_{u_t}^† ρ_t`. -/
theorem fokker_planck_of_continuity_and_constraint
    {S : Matrix (Fin d) (Fin d) ℝ}
    {dtρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {u β : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hρ : ContDiffAt ℝ 2 (ρ t) x) (hpos : 0 < ρ t x)
    (hu : DifferentiableAt ℝ (u t) x) (hβ : DifferentiableAt ℝ (β t) x)
    (hcont : dtρ t x + spatialDiv (fun y ↦ ρ t y • (u t y + β t y)) x = 0)
    (hconstr : spatialDiv
      (fun y ↦ ρ t y • (β t y + matVec S (spatialGrad (fun z ↦ Real.log (ρ t z)) y))) x = 0) :
    dtρ t x = adjointGeneratorL S (u t) (ρ t) x := by
  have hρ_diff : DifferentiableAt ℝ (ρ t) x := hρ.differentiableAt (by norm_num)
  have hsplit1 : spatialDiv (fun y ↦ ρ t y • (u t y + β t y)) x =
      spatialDiv (fun y ↦ ρ t y • u t y) x + spatialDiv (fun y ↦ ρ t y • β t y) x := by
    have hfun : (fun y ↦ ρ t y • (u t y + β t y)) =
        fun y ↦ ρ t y • u t y + ρ t y • β t y := by
      funext y
      exact smul_add (ρ t y) (u t y) (β t y)
    rw [hfun]
    exact spatialDiv_add (hρ_diff.smul hu) (hρ_diff.smul hβ)
  have hev_pos : ∀ᶠ y in 𝓝 x, 0 < ρ t y :=
    (continuousAt_const (y := (0 : ℝ))).eventually_lt hρ_diff.continuousAt hpos
  have hev_diff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (ρ t) y :=
    (hρ.eventually (by norm_num)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
  have hev_log : (fun y ↦ ρ t y • matVec S (spatialGrad (fun z ↦ Real.log (ρ t z)) y)) =ᶠ[𝓝 x]
      fun y ↦ matVec S (spatialGrad (ρ t) y) := by
    filter_upwards [hev_pos, hev_diff] with y hy_pos hy_diff
    rw [← matVec_smul_right, smul_spatialGrad_log hy_diff hy_pos]
  have hdiff_grad : DifferentiableAt ℝ (fun y ↦ matVec S (spatialGrad (ρ t) y)) x := by
    have hfun : (fun y ↦ matVec S (spatialGrad (ρ t) y)) = matVecCLM S ∘ spatialGrad (ρ t) := by
      funext y
      exact (matVecCLM_apply S (spatialGrad (ρ t) y)).symm
    rw [hfun]
    exact (matVecCLM S).differentiableAt.comp x
      (differentiableAt_spatialGrad
        ((hρ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero))
  have hfun :
      (fun y ↦ ρ t y • (β t y + matVec S (spatialGrad (fun z ↦ Real.log (ρ t z)) y))) =
      fun y ↦ (ρ t • β t) y +
        (fun w ↦ ρ t w • matVec S (spatialGrad (fun z ↦ Real.log (ρ t z)) w)) y := by
    funext y
    exact smul_add (ρ t y) (β t y) _
  have hdiff_log :
      DifferentiableAt ℝ
        (fun y ↦ ρ t y • matVec S (spatialGrad (fun z ↦ Real.log (ρ t z)) y)) x :=
    hdiff_grad.congr_of_eventuallyEq hev_log
  rw [hfun, spatialDiv_add (hρ_diff.smul hβ) hdiff_log] at hconstr
  rw [spatialDiv_congr_of_eventuallyEq hev_log] at hconstr
  change spatialDiv (fun y ↦ ρ t y • β t y) x + _ = 0 at hconstr
  rw [hsplit1] at hcont
  rw [adjointGeneratorL_def]
  linarith

/-- Specializing `Σ = 0` in the Fokker--Planck derivation recovers the deterministic
Benamou--Brenier Liouville equation `∂_t ρ_t + ∇_x · (ρ_t u_t) = 0`. -/
theorem liouville_of_continuity_and_constraint_zero_S
    {dtρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {u β : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hρ : ContDiffAt ℝ 2 (ρ t) x) (hpos : 0 < ρ t x)
    (hu : DifferentiableAt ℝ (u t) x) (hβ : DifferentiableAt ℝ (β t) x)
    (hcont : dtρ t x + spatialDiv (fun y ↦ ρ t y • (u t y + β t y)) x = 0)
    (hconstr : spatialDiv
      (fun y ↦ ρ t y • (β t y +
        matVec (0 : Matrix (Fin d) (Fin d) ℝ) (spatialGrad (fun z ↦ Real.log (ρ t z)) y))) x = 0) :
    dtρ t x + spatialDiv (fun y ↦ ρ t y • u t y) x = 0 := by
  have hfp := fokker_planck_of_continuity_and_constraint hρ hpos hu hβ hcont hconstr
  rw [adjointGeneratorL_zero_S] at hfp
  linarith

end ScalarHJBAndFokkerPlanck

section SchrodingerPotentials

variable {d : ℕ}

/-- Forward Schrödinger potential `φ̂(x) = exp(ψ(x))` (equation (21)). -/
noncomputable def schrodingerHatPhi
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (ψ x)

theorem schrodingerHatPhi_def
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    schrodingerHatPhi ψ x = Real.exp (ψ x) := by
  unfold schrodingerHatPhi
  rfl

/-- Backward Schrödinger potential `φ(x) = ρ(x) exp(-ψ(x))` (equation (21)). -/
noncomputable def schrodingerPhi
    (ρ ψ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ρ x * Real.exp (-ψ x)

theorem schrodingerPhi_def
    (ρ ψ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    schrodingerPhi ρ ψ x = ρ x * Real.exp (-ψ x) := by
  unfold schrodingerPhi
  rfl

/-- Schrödinger potential density factorization `φ(x) φ̂(x) = ρ(x)` (equation (21)). -/
theorem schrodinger_factorization
    (ρ ψ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    schrodingerPhi ρ ψ x * schrodingerHatPhi ψ x = ρ x := by
  rw [schrodingerPhi_def, schrodingerHatPhi_def, mul_assoc, ← Real.exp_add,
    neg_add_cancel, Real.exp_zero, mul_one]

/-- Positivity of the forward Schrödinger potential `φ̂(x) = exp(ψ(x)) > 0`. -/
theorem schrodingerHatPhi_pos
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    0 < schrodingerHatPhi ψ x := by
  rw [schrodingerHatPhi_def]
  exact Real.exp_pos (ψ x)

/-- Logarithm identity `log φ̂(x) = ψ(x)`. -/
theorem log_schrodingerHatPhi
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Real.log (schrodingerHatPhi ψ x) = ψ x := by
  rw [schrodingerHatPhi_def, Real.log_exp]

/-- Optimal control law expressed in terms of the forward Schrödinger potential:
`u(x) = R ∇_x log φ̂(x)`. -/
theorem optimalControlLaw_eq_grad_log_hatPhi
    (R : Matrix (Fin d) (Fin d) ℝ)
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    optimalControlLaw R ψ x =
      matVec R (spatialGrad (fun y ↦ Real.log (schrodingerHatPhi ψ y)) x) := by
  have hfun : (fun y ↦ Real.log (schrodingerHatPhi ψ y)) = ψ := by
    ext y
    exact log_schrodingerHatPhi ψ y
  rw [optimalControlLaw_def, hfun]

/-- Hopf--Cole exponential identity for `φ̂(x) = exp(ψ(x))`:
`∇_x φ̂(x) = φ̂(x) ∇_x ψ(x)`. -/
theorem spatialGrad_schrodingerHatPhi
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hψ : DifferentiableAt ℝ ψ x) :
    spatialGrad (schrodingerHatPhi ψ) x = schrodingerHatPhi ψ x • spatialGrad ψ x := by
  ext i
  have hfun : schrodingerHatPhi ψ = fun y ↦ Real.exp (ψ y) := funext (schrodingerHatPhi_def ψ)
  have hd : HasFDerivAt (fun y ↦ Real.exp (ψ y)) (Real.exp (ψ x) • fderiv ℝ ψ x) x :=
    (Real.hasDerivAt_exp (ψ x)).comp_hasFDerivAt x hψ.hasFDerivAt
  rw [hfun, spatialGrad_apply, hd.fderiv, smul_apply, PiLp.smul_apply,
    spatialGrad_apply, smul_eq_mul]

end SchrodingerPotentials

section ScalarHJBFromGradient

variable {d : ℕ}

/-- Scalar HJB equation up to a spatially constant gauge term (equation (18) from (20)):
if `-∂_t ∇_x ψ_t(x) = ∇_x (ℒ_{u_t} ψ_t - (1 / 2) ‖u_t‖_R²)(x)` for all `x ∈ ℝ^d` and
`∂_t ∇_x ψ_t = ∇_x (∂_t ψ_t)`, then the scalar HJB residual
`∂_t ψ_t(x) + ℒ_{u_t} ψ_t(x) - (1 / 2) ‖u_t(x)‖_R²` is spatially constant (`= c(t)`), and equals
`0` everywhere whenever it vanishes at any reference point `x₀` (or as `‖x‖ → ∞`). -/
theorem hjb_up_to_const_of_gradient_hjb
    {R S : Matrix (Fin d) (Fin d) ℝ}
    {ψ dtψ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {dtSpatialGrad : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {t : ℝ}
    (hdt_comm : ∀ x, dtSpatialGrad t x = spatialGrad (dtψ t) x)
    (hdiff_dt : Differentiable ℝ (dtψ t))
    (hdiff_rhs : Differentiable ℝ (fun y ↦
      generatorL S (optimalControlLaw R (ψ t)) (ψ t) y -
        (1 / 2 : ℝ) * weightedNormSq R (optimalControlLaw R (ψ t) y)))
    (hgrad_hjb : ∀ x, -dtSpatialGrad t x =
      spatialGrad (fun y ↦
        generatorL S (optimalControlLaw R (ψ t)) (ψ t) y -
          (1 / 2 : ℝ) * weightedNormSq R (optimalControlLaw R (ψ t) y)) x)
    (x y : EuclideanSpace ℝ (Fin d)) :
    dtψ t x + generatorL S (optimalControlLaw R (ψ t)) (ψ t) x -
      (1 / 2 : ℝ) * weightedNormSq R (optimalControlLaw R (ψ t) x) =
    dtψ t y + generatorL S (optimalControlLaw R (ψ t)) (ψ t) y -
      (1 / 2 : ℝ) * weightedNormSq R (optimalControlLaw R (ψ t) y) := by
  let r : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦
    dtψ t z + (generatorL S (optimalControlLaw R (ψ t)) (ψ t) z -
      (1 / 2 : ℝ) * weightedNormSq R (optimalControlLaw R (ψ t) z))
  have hr_diff : Differentiable ℝ r := hdiff_dt.add hdiff_rhs
  have hr_fderiv : ∀ z, fderiv ℝ r z = 0 := by
    intro z
    ext v
    have hv : v = ∑ i : Fin d, v i • EuclideanSpace.single i (1 : ℝ) := by
      ext k
      simp [Pi.single_apply]
    have hcoord : ∀ i : Fin d, fderiv ℝ r z (EuclideanSpace.single i 1) = 0 := by
      intro i
      have hsum : r = dtψ t + fun w ↦
          generatorL S (optimalControlLaw R (ψ t)) (ψ t) w -
            (1 / 2 : ℝ) * weightedNormSq R (optimalControlLaw R (ψ t) w) := rfl
      have hg1 : fderiv ℝ (dtψ t) z (EuclideanSpace.single i 1) = spatialGrad (dtψ t) z i :=
        (spatialGrad_apply (dtψ t) z i).symm
      have hg2 : fderiv ℝ (fun w ↦
          generatorL S (optimalControlLaw R (ψ t)) (ψ t) w -
            (1 / 2 : ℝ) * weightedNormSq R (optimalControlLaw R (ψ t) w)) z
          (EuclideanSpace.single i 1) =
          spatialGrad (fun w ↦
            generatorL S (optimalControlLaw R (ψ t)) (ψ t) w -
              (1 / 2 : ℝ) * weightedNormSq R (optimalControlLaw R (ψ t) w)) z i :=
        (spatialGrad_apply _ z i).symm
      rw [hsum, fderiv_add (hdiff_dt z) (hdiff_rhs z), add_apply, hg1, hg2,
        ← hdt_comm z]
      have hgi := congr_arg (fun w : EuclideanSpace ℝ (Fin d) ↦ w i) (hgrad_hjb z)
      simp only [PiLp.neg_apply] at hgi
      linarith
    rw [hv, map_sum]
    simp [map_smul, hcoord]
  have hconst := is_const_of_fderiv_eq_zero hr_diff hr_fderiv x y
  dsimp [r] at hconst
  linarith

end ScalarHJBFromGradient

end Papers.arxiv_2603_30019
