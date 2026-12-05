module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandru Meterez, Pranav Ajit Nair, Depen
   Morwani, Cengiz Pehlevan, Sham Kakade, Alex Damian, "A Defense of the Quadratic Model",
   arXiv:2607.21716 (v1), https://arxiv.org/abs/2607.21716v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Bilinear
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Local Linearized and Gauss-Newton Quadratic Models for Pretraining

This module formalizes the local model hierarchy, Gauss-Newton quadratic proxy, Hessian
decomposition, dynamic optimizer schedules, and relative loss-decrease accuracy criterion from
Section 3 of *A Defense of the Quadratic Model* (arXiv:2607.21716v1) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2607_21716.compositeLoss`, `Papers.arxiv_2607_21716.linearizedModel`,
  `Papers.arxiv_2607_21716.proxLoss`, `Papers.arxiv_2607_21716.jacobianLinearizedModel`,
  `Papers.arxiv_2607_21716.jacobianProxLoss`: the composite loss
  $\mathcal{L}(\theta) = \ell(f_\theta)$, first-order Fréchet-linearized model
  $f^{\mathrm{lin}}_\theta = f_{\theta_{\mathrm{ref}}} + \nabla_\theta f_{\theta_{\mathrm{ref}}}
  (\theta - \theta_{\mathrm{ref}})$, and proximal loss
  $\mathcal{L}_{\mathrm{prox}}(\theta) = \ell(f^{\mathrm{lin}}_\theta)$, together with gradient
  matching at $\theta_{\mathrm{ref}}$ and convexity preservation `convexOn_proxLoss`.
- `Papers.arxiv_2607_21716.logSumExp`, `Papers.arxiv_2607_21716.softmax`,
  `Papers.arxiv_2607_21716.crossEntropyLoss`, `Papers.arxiv_2607_21716.crossEntropyHessian`:
  multi-class cross-entropy loss, softmax probability distribution, positive semidefinite
  covariance Hessian $\mathrm{diag}(p) - p p^\top$, and global convexity of multi-class logistic
  regression (`convexOn_crossEntropy_proxLoss`).
- `Papers.arxiv_2607_21716.gaussNewtonMatrix`, `Papers.arxiv_2607_21716.quadLoss`,
  `Papers.arxiv_2607_21716.residualHessian`, `Papers.arxiv_2607_21716.compositeHessianMatrix`:
  the Gauss-Newton curvature matrix $G = J^\top H_\ell J$, its positive semidefiniteness, the
  second-order Gauss-Newton proxy objective $\mathcal{L}_{\mathrm{quad}}$, convexity and global
  minimizers under positive semidefinite curvature, unboundedness below along negative-curvature
  directions, and the composite Hessian decomposition into Gauss-Newton and residual second-order
  model curvature (both in matrix form and via the second Fréchet derivative chain rule).
- `Papers.arxiv_2607_21716.dynamicBeta2`, `Papers.arxiv_2607_21716.dynamicEmaGamma`,
  `Papers.arxiv_2607_21716.completePLayerLr`, `Papers.arxiv_2607_21716.relLossDecreaseError`,
  `Papers.arxiv_2607_21716.IsWithinTenPercentLossDecrease`: dynamic Adam $\beta_2$ and EMA
  $\gamma_t$ schedules, CompleteP intermediate-layer learning-rate scaling, and the $10\%$ relative
  loss-decrease prediction accuracy criterion.

## Source correspondence

- Section 3.1 (`\subsection{Local models}`): `compositeLoss`, `linearizedModel`, `proxLoss`,
  `convexOn_proxLoss`, `logSumExp`, `softmax`, `crossEntropyLoss`, `crossEntropyHessian`,
  `convexOn_crossEntropy_proxLoss`, `gaussNewtonMatrix`, `gaussNewtonMatrix_posSemidef`,
  `quadLoss`, `convexOn_quadLoss`, `quadLoss_unbounded_below_of_neg_curvature`,
  `compositeHessianMatrix`, `fderiv2_compositeLoss_apply`, `fderiv2_compositeLoss_eq_proxLoss_add`.
- Section 3.2 (`\subsection{Definitions and Experimental Methodology}`): `dynamicBeta2`,
  `dynamicEmaGamma`, `completePLayerLr`.
- Section 3.3 and Table 1: `relLossDecreaseError`,
  `IsWithinTenPercentLossDecrease`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_21716

open Matrix BigOperators Filter

/-! ### Section 3.1: Composite Loss and Fréchet-Linearized (`prox`) Model -/

section CompositeLoss

variable {E F : Type*}

/-- The composite training objective $\mathcal{L}(\theta) = \ell(f_\theta)$ obtained by composing
an outer criterion $\ell : F \to \mathbb{R}$ with a parameterized model $f : E \to F$. -/
def compositeLoss (ℓ : F → ℝ) (f : E → F) (θ : E) : ℝ := ℓ (f θ)

theorem compositeLoss_def (ℓ : F → ℝ) (f : E → F) :
    compositeLoss ℓ f = fun θ => ℓ (f θ) := rfl

@[simp, grind =]
theorem compositeLoss_apply (ℓ : F → ℝ) (f : E → F) (θ : E) :
    compositeLoss ℓ f θ = ℓ (f θ) := rfl

end CompositeLoss

section LinearizedModel

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- First-order Fréchet linearization of a model $f : E \to F$ around a reference parameter
$\theta_{\mathrm{ref}}$:
$f^{\mathrm{lin}}_\theta = f_{\theta_{\mathrm{ref}}} + Df(\theta_{\mathrm{ref}})
(\theta - \theta_{\mathrm{ref}})$. -/
noncomputable def linearizedModel (f : E → F) (θ_ref θ : E) : F :=
  f θ_ref + fderiv ℝ f θ_ref (θ - θ_ref)

theorem linearizedModel_def (f : E → F) (θ_ref : E) :
    linearizedModel f θ_ref = fun θ => f θ_ref + fderiv ℝ f θ_ref (θ - θ_ref) := rfl

@[simp, grind =]
theorem linearizedModel_apply (f : E → F) (θ_ref θ : E) :
    linearizedModel f θ_ref θ = f θ_ref + fderiv ℝ f θ_ref (θ - θ_ref) := rfl

/-- The proximal (`prox`) loss $\mathcal{L}_{\mathrm{prox}}(\theta) = \ell(f^{\mathrm{lin}}_\theta)$
evaluating the outer loss $\ell$ on the first-order linearized model around
$\theta_{\mathrm{ref}}$. -/
noncomputable def proxLoss (ℓ : F → ℝ) (f : E → F) (θ_ref θ : E) : ℝ :=
  ℓ (linearizedModel f θ_ref θ)

theorem proxLoss_def (ℓ : F → ℝ) (f : E → F) (θ_ref : E) :
    proxLoss ℓ f θ_ref = fun θ => ℓ (linearizedModel f θ_ref θ) := rfl

@[simp, grind =]
theorem proxLoss_apply (ℓ : F → ℝ) (f : E → F) (θ_ref θ : E) :
    proxLoss ℓ f θ_ref θ = ℓ (linearizedModel f θ_ref θ) := rfl

/-- At the reference parameter $\theta_{\mathrm{ref}}$, the linearized model agrees with $f$. -/
theorem linearizedModel_self (f : E → F) (θ_ref : E) :
    linearizedModel f θ_ref θ_ref = f θ_ref := by
  simp [linearizedModel]

/-- At the reference parameter $\theta_{\mathrm{ref}}$, the proximal loss agrees with the true
composite loss. -/
theorem proxLoss_self (ℓ : F → ℝ) (f : E → F) (θ_ref : E) :
    proxLoss ℓ f θ_ref θ_ref = compositeLoss ℓ f θ_ref := by
  simp [proxLoss, compositeLoss]

/-- The linearized model has constant Fréchet derivative equal to $Df(\theta_{\mathrm{ref}})$ at
every parameter $\theta$. -/
theorem hasFDerivAt_linearizedModel (f : E → F) (θ_ref θ : E) :
    HasFDerivAt (linearizedModel f θ_ref) (fderiv ℝ f θ_ref) θ := by
  have hsub : HasFDerivAt (fun x : E => x - θ_ref) (ContinuousLinearMap.id ℝ E) θ :=
    (hasFDerivAt_id θ).sub_const θ_ref
  have hlin : HasFDerivAt (fun x : E => fderiv ℝ f θ_ref (x - θ_ref))
      ((fderiv ℝ f θ_ref).comp (ContinuousLinearMap.id ℝ E)) θ :=
    (fderiv ℝ f θ_ref).hasFDerivAt.comp θ hsub
  rw [ContinuousLinearMap.comp_id] at hlin
  exact hlin.const_add (f θ_ref)

/-- The Fréchet derivative of the linearized model at any parameter $\theta$ is
$Df(\theta_{\mathrm{ref}})$. -/
@[simp, grind =]
theorem fderiv_linearizedModel (f : E → F) (θ_ref θ : E) :
    fderiv ℝ (linearizedModel f θ_ref) θ = fderiv ℝ f θ_ref :=
  (hasFDerivAt_linearizedModel f θ_ref θ).fderiv

/-- At any parameter $\theta$, the proximal loss has Fréchet derivative
$D\ell(f^{\mathrm{lin}}_\theta) \circ Df(\theta_{\mathrm{ref}})$. -/
theorem hasFDerivAt_proxLoss {ℓ : F → ℝ} (f : E → F) (θ_ref θ : E)
    (hℓ : DifferentiableAt ℝ ℓ (linearizedModel f θ_ref θ)) :
    HasFDerivAt (proxLoss ℓ f θ_ref)
      ((fderiv ℝ ℓ (linearizedModel f θ_ref θ)).comp (fderiv ℝ f θ_ref)) θ :=
  hℓ.hasFDerivAt.comp θ (hasFDerivAt_linearizedModel f θ_ref θ)

/-- At $\theta_{\mathrm{ref}}$, the proximal loss has Fréchet derivative
$D\ell(f(\theta_{\mathrm{ref}})) \circ Df(\theta_{\mathrm{ref}})$. -/
theorem hasFDerivAt_proxLoss_self {ℓ : F → ℝ} {f : E → F} {θ_ref : E}
    (hℓ : DifferentiableAt ℝ ℓ (f θ_ref)) :
    HasFDerivAt (proxLoss ℓ f θ_ref)
      ((fderiv ℝ ℓ (f θ_ref)).comp (fderiv ℝ f θ_ref)) θ_ref := by
  have hℓ' : DifferentiableAt ℝ ℓ (linearizedModel f θ_ref θ_ref) := by
    simpa [linearizedModel_self] using hℓ
  have h := hasFDerivAt_proxLoss f θ_ref θ_ref hℓ'
  rwa [linearizedModel_self] at h

/-- At $\theta_{\mathrm{ref}}$, the Fréchet derivative of the proximal loss matches the Fréchet
derivative of the true composite loss. -/
theorem fderiv_proxLoss_self {ℓ : F → ℝ} {f : E → F} {θ_ref : E}
    (hf : DifferentiableAt ℝ f θ_ref) (hℓ : DifferentiableAt ℝ ℓ (f θ_ref)) :
    fderiv ℝ (proxLoss ℓ f θ_ref) θ_ref = fderiv ℝ (compositeLoss ℓ f) θ_ref := by
  have hprox := (hasFDerivAt_proxLoss_self (f := f) hℓ).fderiv
  have hcomp : HasFDerivAt (compositeLoss ℓ f)
      ((fderiv ℝ ℓ (f θ_ref)).comp (fderiv ℝ f θ_ref)) θ_ref :=
    hℓ.hasFDerivAt.comp θ_ref hf.hasFDerivAt
  rw [hprox, hcomp.fderiv]

/-- The linearized model preserves affine combinations with weights summing to $1$. -/
theorem linearizedModel_combo (f : E → F) (θ_ref x y : E) {a b : ℝ} (hab : a + b = 1) :
    linearizedModel f θ_ref (a • x + b • y) =
      a • linearizedModel f θ_ref x + b • linearizedModel f θ_ref y := by
  have hsub : (a • x + b • y) - θ_ref = a • (x - θ_ref) + b • (y - θ_ref) := by
    calc
      (a • x + b • y) - θ_ref = (a • x + b • y) - (a + b) • θ_ref := by rw [hab, one_smul]
      _ = a • (x - θ_ref) + b • (y - θ_ref) := by rw [add_smul, smul_sub, smul_sub]; abel
  have hf : f θ_ref = a • f θ_ref + b • f θ_ref := by rw [← add_smul, hab, one_smul]
  simp only [linearizedModel_apply, hsub, map_add, map_smul, smul_add]
  nth_rw 1 [hf]
  abel

/-- Linearizing the model inside a convex outer loss $\ell$ yields a globally convex proximal
optimization problem $\theta \mapsto \mathcal{L}_{\mathrm{prox}}(\theta)$. -/
theorem convexOn_proxLoss {ℓ : F → ℝ} (hℓ : ConvexOn ℝ Set.univ ℓ) (f : E → F) (θ_ref : E) :
    ConvexOn ℝ Set.univ (proxLoss ℓ f θ_ref) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [proxLoss_apply, linearizedModel_combo f θ_ref x y hab]
  exact hℓ.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

end LinearizedModel

section JacobianLinearizedModel

variable {m n : Type*} [Fintype n]

/-- Finite-dimensional matrix Jacobian formulation of the first-order linearized model:
$f^{\mathrm{lin}}(\theta) = f_{\mathrm{ref}} + J (\theta - \theta_{\mathrm{ref}})$. -/
def jacobianLinearizedModel (f_ref : m → ℝ) (J : Matrix m n ℝ) (θ_ref θ : n → ℝ) : m → ℝ :=
  f_ref + J *ᵥ (θ - θ_ref)

theorem jacobianLinearizedModel_def (f_ref : m → ℝ) (J : Matrix m n ℝ) (θ_ref : n → ℝ) :
    jacobianLinearizedModel f_ref J θ_ref = fun θ => f_ref + J *ᵥ (θ - θ_ref) := rfl

@[simp, grind =]
theorem jacobianLinearizedModel_apply (f_ref : m → ℝ) (J : Matrix m n ℝ) (θ_ref θ : n → ℝ) :
    jacobianLinearizedModel f_ref J θ_ref θ = f_ref + J *ᵥ (θ - θ_ref) := rfl

/-- Finite-dimensional proximal loss $\ell(f_{\mathrm{ref}} + J(\theta - \theta_{\mathrm{ref}}))$
associated with an explicit Jacobian matrix $J$. -/
def jacobianProxLoss (ℓ : (m → ℝ) → ℝ) (f_ref : m → ℝ) (J : Matrix m n ℝ)
    (θ_ref θ : n → ℝ) : ℝ :=
  ℓ (jacobianLinearizedModel f_ref J θ_ref θ)

theorem jacobianProxLoss_def (ℓ : (m → ℝ) → ℝ) (f_ref : m → ℝ) (J : Matrix m n ℝ)
    (θ_ref : n → ℝ) :
    jacobianProxLoss ℓ f_ref J θ_ref = fun θ => ℓ (jacobianLinearizedModel f_ref J θ_ref θ) := rfl

@[simp, grind =]
theorem jacobianProxLoss_apply (ℓ : (m → ℝ) → ℝ) (f_ref : m → ℝ) (J : Matrix m n ℝ)
    (θ_ref θ : n → ℝ) :
    jacobianProxLoss ℓ f_ref J θ_ref θ = ℓ (jacobianLinearizedModel f_ref J θ_ref θ) := rfl

theorem jacobianLinearizedModel_self (f_ref : m → ℝ) (J : Matrix m n ℝ) (θ_ref : n → ℝ) :
    jacobianLinearizedModel f_ref J θ_ref θ_ref = f_ref := by
  simp [jacobianLinearizedModel]

theorem jacobianProxLoss_self (ℓ : (m → ℝ) → ℝ) (f_ref : m → ℝ) (J : Matrix m n ℝ)
    (θ_ref : n → ℝ) :
    jacobianProxLoss ℓ f_ref J θ_ref θ_ref = ℓ f_ref := by
  simp [jacobianProxLoss]

/-- The matrix-Jacobian linearized model preserves affine combinations with weights summing to
$1$. -/
theorem jacobianLinearizedModel_combo (f_ref : m → ℝ) (J : Matrix m n ℝ) (θ_ref x y : n → ℝ)
    {a b : ℝ} (hab : a + b = 1) :
    jacobianLinearizedModel f_ref J θ_ref (a • x + b • y) =
      a • jacobianLinearizedModel f_ref J θ_ref x +
        b • jacobianLinearizedModel f_ref J θ_ref y := by
  have hsub : (a • x + b • y) - θ_ref = a • (x - θ_ref) + b • (y - θ_ref) := by
    calc
      (a • x + b • y) - θ_ref = (a • x + b • y) - (a + b) • θ_ref := by rw [hab, one_smul]
      _ = a • (x - θ_ref) + b • (y - θ_ref) := by rw [add_smul, smul_sub, smul_sub]; abel
  have hf : f_ref = a • f_ref + b • f_ref := by rw [← add_smul, hab, one_smul]
  simp only [jacobianLinearizedModel_apply, hsub, mulVec_add, mulVec_smul, smul_add]
  nth_rw 1 [hf]
  abel

/-- Convexity of the finite-dimensional proximal loss when the outer loss $\ell$ is convex. -/
theorem convexOn_jacobianProxLoss {ℓ : (m → ℝ) → ℝ} (hℓ : ConvexOn ℝ Set.univ ℓ)
    (f_ref : m → ℝ) (J : Matrix m n ℝ) (θ_ref : n → ℝ) :
    ConvexOn ℝ Set.univ (jacobianProxLoss ℓ f_ref J θ_ref) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [jacobianProxLoss_apply, jacobianLinearizedModel_combo f_ref J θ_ref x y hab]
  exact hℓ.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

end JacobianLinearizedModel

/-! ### Section 3.1: Multi-Class Cross-Entropy Loss, Softmax, and Convexity -/

section CrossEntropy

variable {V : Type*} [Fintype V]

/-- The log-sum-exp partition function $\log \sum_{v \in V} \exp(z_v)$ over a finite vocabulary
$V$. -/
noncomputable def logSumExp (z : V → ℝ) : ℝ :=
  Real.log (∑ v : V, Real.exp (z v))

theorem logSumExp_def :
    logSumExp (V := V) = fun z => Real.log (∑ v : V, Real.exp (z v)) := rfl

@[simp, grind =]
theorem logSumExp_apply (z : V → ℝ) :
    logSumExp z = Real.log (∑ v : V, Real.exp (z v)) := rfl

/-- The softmax probability distribution $p_v(z) = \exp(z_v) / \sum_{w \in V} \exp(z_w)$ over a
finite vocabulary $V$. -/
noncomputable def softmax (z : V → ℝ) (v : V) : ℝ :=
  Real.exp (z v) / ∑ w : V, Real.exp (z w)

theorem softmax_def (z : V → ℝ) :
    softmax z = fun v => Real.exp (z v) / ∑ w : V, Real.exp (z w) := rfl

@[simp, grind =]
theorem softmax_apply (z : V → ℝ) (v : V) :
    softmax z v = Real.exp (z v) / ∑ w : V, Real.exp (z w) := rfl

/-- Multi-class cross-entropy loss $\ell(z; y) = -z_y + \log \sum_{v \in V} \exp(z_v)$ for target
token $y \in V$ and logit vector $z : V \to \mathbb{R}$. -/
noncomputable def crossEntropyLoss (y : V) (z : V → ℝ) : ℝ :=
  -z y + logSumExp z

theorem crossEntropyLoss_def (y : V) :
    crossEntropyLoss y = fun z => -z y + logSumExp z := rfl

@[simp, grind =]
theorem crossEntropyLoss_apply (y : V) (z : V → ℝ) :
    crossEntropyLoss y z = -z y + logSumExp z := rfl

/-- The Hessian matrix $\nabla^2 \ell(z) = \mathrm{diag}(\mathrm{softmax}(z)) -
\mathrm{softmax}(z)\mathrm{softmax}(z)^\top$ of multi-class cross-entropy loss with respect to the
logits $z$. -/
noncomputable def crossEntropyHessian [DecidableEq V] (z : V → ℝ) : Matrix V V ℝ :=
  Matrix.of fun u v => (if u = v then softmax z u else 0) - softmax z u * softmax z v

theorem crossEntropyHessian_def [DecidableEq V] (z : V → ℝ) :
    crossEntropyHessian z =
      Matrix.of fun u v => (if u = v then softmax z u else 0) - softmax z u * softmax z v := rfl

@[simp, grind =]
theorem crossEntropyHessian_apply [DecidableEq V] (z : V → ℝ) (u v : V) :
    crossEntropyHessian z u v =
      (if u = v then softmax z u else 0) - softmax z u * softmax z v := rfl

/-- Over a nonempty vocabulary $V$, the exponential partition sum $\sum_{v \in V} \exp(z_v)$ is
strictly positive. -/
theorem sum_exp_pos [Nonempty V] (z : V → ℝ) :
    0 < ∑ v : V, Real.exp (z v) := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  exact Finset.sum_pos' (fun v _ => Real.exp_nonneg (z v))
    ⟨v₀, Finset.mem_univ v₀, Real.exp_pos (z v₀)⟩

/-- Each softmax probability is strictly positive when $V$ is nonempty. -/
theorem softmax_pos [Nonempty V] (z : V → ℝ) (v : V) :
    0 < softmax z v :=
  div_pos (Real.exp_pos (z v)) (sum_exp_pos z)

/-- Each softmax probability is nonnegative. -/
theorem softmax_nonneg (z : V → ℝ) (v : V) :
    0 ≤ softmax z v :=
  div_nonneg (Real.exp_nonneg (z v)) (Finset.sum_nonneg fun w _ => Real.exp_nonneg (z w))

/-- Each softmax probability is at most $1$. -/
theorem softmax_le_one (z : V → ℝ) (v : V) :
    softmax z v ≤ 1 := by
  rw [softmax_apply]
  have hle : Real.exp (z v) ≤ ∑ w : V, Real.exp (z w) :=
    Finset.single_le_sum (fun w _ => Real.exp_nonneg (z w)) (Finset.mem_univ v)
  exact div_le_one_of_le₀ hle (Finset.sum_nonneg fun w _ => Real.exp_nonneg (z w))

/-- The softmax probabilities sum to $1$ over a nonempty finite vocabulary $V$. -/
theorem sum_softmax [Nonempty V] (z : V → ℝ) :
    ∑ v : V, softmax z v = 1 := by
  simp only [softmax_apply, div_eq_mul_inv, ← Finset.sum_mul]
  exact mul_inv_cancel₀ (ne_of_gt (sum_exp_pos z))

/-- Multi-class cross-entropy loss equals the negative log-likelihood $-\log \mathrm{softmax}(z)_y$
of the target class $y$. -/
theorem crossEntropyLoss_eq_neg_log_softmax [Nonempty V] (y : V) (z : V → ℝ) :
    crossEntropyLoss y z = -Real.log (softmax z y) := by
  rw [crossEntropyLoss_apply, logSumExp_apply, softmax_apply,
    Real.log_div (ne_of_gt (Real.exp_pos (z y))) (ne_of_gt (sum_exp_pos z)), Real.log_exp]
  ring

/-- Multi-class cross-entropy loss is always nonnegative. -/
theorem crossEntropyLoss_nonneg [Nonempty V] (y : V) (z : V → ℝ) :
    0 ≤ crossEntropyLoss y z := by
  rw [crossEntropyLoss_eq_neg_log_softmax, neg_nonneg]
  exact Real.log_nonpos (softmax_nonneg z y) (softmax_le_one z y)

/-- The cross-entropy Hessian $\mathrm{diag}(p) - p p^\top$ is symmetric (Hermitian over
$\mathbb{R}$). -/
theorem crossEntropyHessian_isHermitian [DecidableEq V] (z : V → ℝ) :
    (crossEntropyHessian z).IsHermitian := by
  ext u v
  simp only [conjTranspose_apply, star_trivial, crossEntropyHessian_apply]
  by_cases h : u = v
  · subst h; simp
  · have h' : v ≠ u := Ne.symm h
    simp [h, h', mul_comm]

/-- The quadratic form of the cross-entropy Hessian equals the variance of the perturbation $d$
under the softmax probability distribution $p = \mathrm{softmax}(z)$:
$d^\top (\mathrm{diag}(p) - p p^\top) d = \sum_{v \in V} p_v (d_v - \mathbb{E}_p[d])^2$. -/
theorem crossEntropyHessian_quadForm [DecidableEq V] [Nonempty V] (z d : V → ℝ) :
    d ⬝ᵥ (crossEntropyHessian z *ᵥ d) =
      ∑ v : V, softmax z v * (d v - ∑ w : V, softmax z w * d w) ^ 2 := by
  set μ : ℝ := ∑ w : V, softmax z w * d w
  have hmulVec : ∀ u : V, (crossEntropyHessian z *ᵥ d) u =
      softmax z u * d u - softmax z u * μ := by
    intro u
    simp only [mulVec, dotProduct, crossEntropyHessian_apply, sub_mul, Finset.sum_sub_distrib, μ]
    congr 1
    · simp [ite_mul]
    · simp only [mul_assoc, ← Finset.mul_sum]
  have hlhs : d ⬝ᵥ (crossEntropyHessian z *ᵥ d) =
      (∑ u : V, softmax z u * d u ^ 2) - μ ^ 2 := by
    simp only [dotProduct, hmulVec]
    have hpoint : ∀ u : V, d u * (softmax z u * d u - softmax z u * μ) =
        softmax z u * d u ^ 2 - (softmax z u * d u) * μ := fun u => by ring
    simp only [hpoint, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [show (∑ x : V, softmax z x * d x) = μ from rfl]
    ring
  have hrhs : (∑ v : V, softmax z v * (d v - μ) ^ 2) =
      (∑ v : V, softmax z v * d v ^ 2) - μ ^ 2 := by
    have hpoint : ∀ v : V, softmax z v * (d v - μ) ^ 2 =
        (softmax z v * d v ^ 2 - 2 * μ * (softmax z v * d v)) + μ ^ 2 * softmax z v :=
      fun v => by ring
    simp only [hpoint, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [show (∑ x : V, softmax z x * d x) = μ from rfl, sum_softmax z]
    ring
  rw [hlhs, hrhs]

/-- The cross-entropy Hessian $\mathrm{diag}(p) - p p^\top$ is positive semidefinite. -/
theorem crossEntropyHessian_posSemidef [DecidableEq V] [Nonempty V] (z : V → ℝ) :
    (crossEntropyHessian z).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨crossEntropyHessian_isHermitian z, fun d => ?_⟩
  simp only [star_trivial, crossEntropyHessian_quadForm]
  exact Finset.sum_nonneg fun v _ => mul_nonneg (softmax_nonneg z v) (sq_nonneg _)

/-- The log-sum-exp function $z \mapsto \log \sum_{v \in V} \exp(z_v)$ is convex on
$\mathbb{R}^V$. -/
theorem convexOn_logSumExp [Nonempty V] :
    ConvexOn ℝ Set.univ (logSumExp (V := V)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  set Lx : ℝ := logSumExp x
  set Ly : ℝ := logSumExp y
  have hsum_x : ∑ v : V, Real.exp (x v - Lx) = 1 := by
    simp only [Real.exp_sub, div_eq_mul_inv, ← Finset.sum_mul, Lx, logSumExp_apply,
      Real.exp_log (sum_exp_pos x)]
    exact mul_inv_cancel₀ (ne_of_gt (sum_exp_pos x))
  have hsum_y : ∑ v : V, Real.exp (y v - Ly) = 1 := by
    simp only [Real.exp_sub, div_eq_mul_inv, ← Finset.sum_mul, Ly, logSumExp_apply,
      Real.exp_log (sum_exp_pos y)]
    exact mul_inv_cancel₀ (ne_of_gt (sum_exp_pos y))
  have hterm : ∀ v : V,
      Real.exp ((a * x v + b * y v) - (a * Lx + b * Ly)) ≤
        a * Real.exp (x v - Lx) + b * Real.exp (y v - Ly) := by
    intro v
    have hlin : (a * x v + b * y v) - (a * Lx + b * Ly) =
        a * (x v - Lx) + b * (y v - Ly) := by ring
    rw [hlin]
    exact convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  have hsum_le : ∑ v : V, Real.exp ((a * x v + b * y v) - (a * Lx + b * Ly)) ≤ 1 := by
    calc
      ∑ v : V, Real.exp ((a * x v + b * y v) - (a * Lx + b * Ly)) ≤
          ∑ v : V, (a * Real.exp (x v - Lx) + b * Real.exp (y v - Ly)) :=
        Finset.sum_le_sum fun v _ => hterm v
      _ = a * (∑ v : V, Real.exp (x v - Lx)) + b * (∑ v : V, Real.exp (y v - Ly)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = 1 := by rw [hsum_x, hsum_y, mul_one, mul_one, hab]
  have hdiv : (∑ v : V, Real.exp (a * x v + b * y v)) / Real.exp (a * Lx + b * Ly) ≤ 1 := by
    simpa only [Real.exp_sub, div_eq_mul_inv, ← Finset.sum_mul] using hsum_le
  have hexp_le : ∑ v : V, Real.exp (a * x v + b * y v) ≤ Real.exp (a * Lx + b * Ly) :=
    (div_le_one (Real.exp_pos _)).mp hdiv
  have hlog := Real.log_le_log (sum_exp_pos (a • x + b • y)) hexp_le
  simpa only [logSumExp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Real.log_exp,
    Lx, Ly] using hlog

/-- Multi-class cross-entropy loss $z \mapsto -z_y + \log \sum_{v \in V} \exp(z_v)$ is convex on
$\mathbb{R}^V$. -/
theorem convexOn_crossEntropyLoss [Nonempty V] (y : V) :
    ConvexOn ℝ Set.univ (crossEntropyLoss y) := by
  refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab => ?_⟩
  have hlog := convexOn_logSumExp.2 (Set.mem_univ z₁) (Set.mem_univ z₂) ha hb hab
  simp only [crossEntropyLoss_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hlog ⊢
  linarith

/-- Linearizing a model inside multi-class cross-entropy loss yields a globally convex multi-class
logistic regression objective $\theta \mapsto \mathcal{L}_{\mathrm{prox}}(\theta)$. -/
theorem convexOn_crossEntropy_proxLoss {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nonempty V] (y : V) (f : E → (V → ℝ)) (θ_ref : E) :
    ConvexOn ℝ Set.univ (proxLoss (crossEntropyLoss y) f θ_ref) :=
  convexOn_proxLoss (convexOn_crossEntropyLoss y) f θ_ref

end CrossEntropy

/-! ### Section 3.1: Gauss-Newton Matrix, Quadratic Proxy (`quad`), and Hessian Decomposition -/

section GaussNewtonAndQuad

variable {m n : Type*}

/-- The Gauss-Newton matrix $G = J^\top H_\ell J$ formed from the model Jacobian
$J \in \mathbb{R}^{m \times n}$ and outer-loss Hessian $H_\ell \in \mathbb{R}^{m \times m}$. -/
def gaussNewtonMatrix [Fintype m] (J : Matrix m n ℝ) (H_ℓ : Matrix m m ℝ) : Matrix n n ℝ :=
  Jᵀ * H_ℓ * J

theorem gaussNewtonMatrix_def [Fintype m] (J : Matrix m n ℝ) (H_ℓ : Matrix m m ℝ) :
    gaussNewtonMatrix J H_ℓ = Jᵀ * H_ℓ * J := rfl

@[simp, grind =]
theorem gaussNewtonMatrix_apply [Fintype m] (J : Matrix m n ℝ) (H_ℓ : Matrix m m ℝ) (i j : n) :
    gaussNewtonMatrix J H_ℓ i j = (Jᵀ * H_ℓ * J) i j := rfl

/-- If the outer-loss Hessian $H_\ell$ is symmetric, then the Gauss-Newton matrix
$G = J^\top H_\ell J$ is symmetric. -/
theorem gaussNewtonMatrix_isHermitian [Fintype m] (J : Matrix m n ℝ) {H_ℓ : Matrix m m ℝ}
    (hH : H_ℓ.IsHermitian) :
    (gaussNewtonMatrix J H_ℓ).IsHermitian := by
  have hHt : H_ℓᵀ = H_ℓ := by rw [← conjTranspose_eq_transpose_of_trivial, hH.eq]
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, gaussNewtonMatrix,
    transpose_mul, transpose_mul, transpose_transpose, hHt, Matrix.mul_assoc]

/-- The quadratic form of the Gauss-Newton matrix evaluates the outer-loss Hessian quadratic form
on the linearized output perturbation $J d$:
$d^\top (J^\top H_\ell J) d = (J d)^\top H_\ell (J d)$. -/
theorem gaussNewtonMatrix_quadForm [Fintype m] [Fintype n]
    (J : Matrix m n ℝ) (H_ℓ : Matrix m m ℝ) (d : n → ℝ) :
    d ⬝ᵥ (gaussNewtonMatrix J H_ℓ *ᵥ d) = (J *ᵥ d) ⬝ᵥ (H_ℓ *ᵥ (J *ᵥ d)) := by
  rw [gaussNewtonMatrix, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec, vecMul_transpose]

/-- If the outer-loss Hessian $H_\ell$ is positive semidefinite, then the Gauss-Newton matrix
$G = J^\top H_\ell J$ is positive semidefinite. -/
theorem gaussNewtonMatrix_posSemidef [Fintype m] [Finite n]
    (J : Matrix m n ℝ) {H_ℓ : Matrix m m ℝ} (hH : H_ℓ.PosSemidef) :
    (gaussNewtonMatrix J H_ℓ).PosSemidef := by
  simpa only [gaussNewtonMatrix, conjTranspose_eq_transpose_of_trivial] using
    hH.conjTranspose_mul_mul_same J

/-- For multi-class cross-entropy loss, the Gauss-Newton matrix
$G = J^\top (\mathrm{diag}(p) - p p^\top) J$ is always positive semidefinite. -/
theorem gaussNewtonMatrix_crossEntropy_posSemidef [Fintype m] [DecidableEq m] [Nonempty m]
    [Finite n] (J : Matrix m n ℝ) (z : m → ℝ) :
    (gaussNewtonMatrix J (crossEntropyHessian z)).PosSemidef :=
  gaussNewtonMatrix_posSemidef J (crossEntropyHessian_posSemidef z)

/-- The second-order Gauss-Newton quadratic proxy loss (`quad`):
$\mathcal{L}_{\mathrm{quad}}(\theta) = L_{\mathrm{ref}} + g^\top (\theta - \theta_{\mathrm{ref}}) +
\frac{1}{2} (\theta - \theta_{\mathrm{ref}})^\top G (\theta - \theta_{\mathrm{ref}})$. -/
noncomputable def quadLoss [Fintype n] (L_ref : ℝ) (g : n → ℝ) (G : Matrix n n ℝ)
    (θ_ref θ : n → ℝ) : ℝ :=
  L_ref + g ⬝ᵥ (θ - θ_ref) + (1 / 2 : ℝ) * ((θ - θ_ref) ⬝ᵥ (G *ᵥ (θ - θ_ref)))

theorem quadLoss_def [Fintype n] (L_ref : ℝ) (g : n → ℝ) (G : Matrix n n ℝ) (θ_ref : n → ℝ) :
    quadLoss L_ref g G θ_ref = fun θ =>
      L_ref + g ⬝ᵥ (θ - θ_ref) + (1 / 2 : ℝ) * ((θ - θ_ref) ⬝ᵥ (G *ᵥ (θ - θ_ref))) := rfl

@[simp, grind =]
theorem quadLoss_apply [Fintype n] (L_ref : ℝ) (g : n → ℝ) (G : Matrix n n ℝ)
    (θ_ref θ : n → ℝ) :
    quadLoss L_ref g G θ_ref θ =
      L_ref + g ⬝ᵥ (θ - θ_ref) + (1 / 2 : ℝ) * ((θ - θ_ref) ⬝ᵥ (G *ᵥ (θ - θ_ref))) := rfl

/-- At $\theta = \theta_{\mathrm{ref}}$, the quadratic proxy loss equals $L_{\mathrm{ref}}$. -/
theorem quadLoss_self [Fintype n] (L_ref : ℝ) (g : n → ℝ) (G : Matrix n n ℝ) (θ_ref : n → ℝ) :
    quadLoss L_ref g G θ_ref θ_ref = L_ref := by
  simp [quadLoss]

private theorem dotProduct_mulVec_symm [Fintype n] {G : Matrix n n ℝ} (hG : G.IsHermitian)
    (u v : n → ℝ) :
    u ⬝ᵥ (G *ᵥ v) = v ⬝ᵥ (G *ᵥ u) := by
  have hGt : Gᵀ = G := by rw [← conjTranspose_eq_transpose_of_trivial, hG.eq]
  rw [dotProduct_mulVec, ← mulVec_transpose, hGt, dotProduct_comm]

private theorem quadForm_combo_identity [Fintype n] {G : Matrix n n ℝ} (hG : G.IsHermitian)
    (u v : n → ℝ) {a b : ℝ} (hab : a + b = 1) :
    a * (u ⬝ᵥ (G *ᵥ u)) + b * (v ⬝ᵥ (G *ᵥ v)) -
        (a • u + b • v) ⬝ᵥ (G *ᵥ (a • u + b • v)) =
      a * b * ((u - v) ⬝ᵥ (G *ᵥ (u - v))) := by
  have hsymm : v ⬝ᵥ (G *ᵥ u) = u ⬝ᵥ (G *ᵥ v) := dotProduct_mulVec_symm hG v u
  have hexp1 : (a • u + b • v) ⬝ᵥ (G *ᵥ (a • u + b • v)) =
      a ^ 2 * (u ⬝ᵥ (G *ᵥ u)) + 2 * a * b * (u ⬝ᵥ (G *ᵥ v)) +
        b ^ 2 * (v ⬝ᵥ (G *ᵥ v)) := by
    simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, hsymm]
    ring
  have hexp2 : (u - v) ⬝ᵥ (G *ᵥ (u - v)) =
      u ⬝ᵥ (G *ᵥ u) - 2 * (u ⬝ᵥ (G *ᵥ v)) + v ⬝ᵥ (G *ᵥ v) := by
    simp only [mulVec_sub, sub_dotProduct, dotProduct_sub, hsymm]
    ring
  have hb : b = 1 - a := by linarith
  rw [hexp1, hexp2, hb]
  ring

/-- Keeping a positive semidefinite curvature matrix $G$ ensures that the quadratic proxy objective
$\mathcal{L}_{\mathrm{quad}}$ is globally convex on $\mathbb{R}^n$. -/
theorem convexOn_quadLoss [Fintype n] (L_ref : ℝ) (g : n → ℝ) {G : Matrix n n ℝ}
    (hG : G.PosSemidef) (θ_ref : n → ℝ) :
    ConvexOn ℝ Set.univ (quadLoss L_ref g G θ_ref) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  set u : n → ℝ := x - θ_ref
  set v : n → ℝ := y - θ_ref
  have hcomb : (a • x + b • y) - θ_ref = a • u + b • v := by
    calc
      (a • x + b • y) - θ_ref = (a • x + b • y) - (a + b) • θ_ref := by rw [hab, one_smul]
      _ = a • u + b • v := by simp only [u, v, add_smul, smul_sub]; abel
  have hlin : g ⬝ᵥ (a • u + b • v) = a * (g ⬝ᵥ u) + b * (g ⬝ᵥ v) := by
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
  have hquad_diff := quadForm_combo_identity hG.1 u v hab
  have hnonneg : 0 ≤ a * b * ((u - v) ⬝ᵥ (G *ᵥ (u - v))) := by
    refine mul_nonneg (mul_nonneg ha hb) ?_
    simpa only [star_trivial] using hG.dotProduct_mulVec_nonneg (u - v)
  have hquad_le : (a • u + b • v) ⬝ᵥ (G *ᵥ (a • u + b • v)) ≤
      a * (u ⬝ᵥ (G *ᵥ u)) + b * (v ⬝ᵥ (G *ᵥ v)) := by linarith
  simp only [quadLoss_apply, smul_eq_mul]
  change L_ref + g ⬝ᵥ ((a • x + b • y) - θ_ref) +
      1 / 2 * (((a • x + b • y) - θ_ref) ⬝ᵥ (G *ᵥ ((a • x + b • y) - θ_ref))) ≤
    a * (L_ref + g ⬝ᵥ u + 1 / 2 * (u ⬝ᵥ (G *ᵥ u))) +
      b * (L_ref + g ⬝ᵥ v + 1 / 2 * (v ⬝ᵥ (G *ᵥ v)))
  rw [hcomb, hlin]
  have hL : L_ref = (a + b) * L_ref := by rw [hab, one_mul]
  linarith

/-- Any stationary point $\theta^\star$ solving $G(\theta^\star - \theta_{\mathrm{ref}}) = -g$ for
a positive semidefinite matrix $G$ is a global minimizer of $\mathcal{L}_{\mathrm{quad}}$. -/
theorem quadLoss_stationary_isMinOn [Fintype n] (L_ref : ℝ) (g : n → ℝ) {G : Matrix n n ℝ}
    (hG : G.PosSemidef) (θ_ref θ_star : n → ℝ)
    (hstat : G *ᵥ (θ_star - θ_ref) = -g) :
    IsMinOn (quadLoss L_ref g G θ_ref) Set.univ θ_star := by
  intro θ _
  set u_star : n → ℝ := θ_star - θ_ref
  set d : n → ℝ := θ - θ_star
  have hdecomp : θ - θ_ref = u_star + d := by simp [u_star, d]
  have hsymm : d ⬝ᵥ (G *ᵥ u_star) = u_star ⬝ᵥ (G *ᵥ d) :=
    dotProduct_mulVec_symm hG.1 d u_star
  have hquad : (u_star + d) ⬝ᵥ (G *ᵥ (u_star + d)) =
      u_star ⬝ᵥ (G *ᵥ u_star) + 2 * (d ⬝ᵥ (G *ᵥ u_star)) + d ⬝ᵥ (G *ᵥ d) := by
    simp only [mulVec_add, add_dotProduct, dotProduct_add, hsymm]
    ring
  have hlin : g ⬝ᵥ (u_star + d) = g ⬝ᵥ u_star + g ⬝ᵥ d := dotProduct_add g u_star d
  have hcancel : g ⬝ᵥ d + d ⬝ᵥ (G *ᵥ u_star) = 0 := by
    rw [show G *ᵥ u_star = -g from hstat, dotProduct_neg, dotProduct_comm g d, add_neg_cancel]
  have hnonneg : 0 ≤ d ⬝ᵥ (G *ᵥ d) := by
    simpa only [star_trivial] using hG.dotProduct_mulVec_nonneg d
  change quadLoss L_ref g G θ_ref θ_star ≤ quadLoss L_ref g G θ_ref θ
  simp only [quadLoss_apply]
  change L_ref + g ⬝ᵥ u_star + 1 / 2 * (u_star ⬝ᵥ (G *ᵥ u_star)) ≤
    L_ref + g ⬝ᵥ (θ - θ_ref) + 1 / 2 * ((θ - θ_ref) ⬝ᵥ (G *ᵥ (θ - θ_ref)))
  rw [hdecomp, hlin, hquad]
  linarith

/-- If a curvature matrix $H$ possesses a negative-curvature direction $u$ with
$u^\top H u < 0$, then the corresponding quadratic objective is unbounded below along the ray
$\theta_{\mathrm{ref}} + t u$. -/
theorem quadLoss_unbounded_below_of_neg_curvature [Fintype n] (L_ref : ℝ) (g : n → ℝ)
    (H : Matrix n n ℝ) (θ_ref u : n → ℝ) (hneg : u ⬝ᵥ (H *ᵥ u) < 0) (B : ℝ) :
    ∃ t : ℝ, quadLoss L_ref g H θ_ref (θ_ref + t • u) < B := by
  set c : ℝ := -(1 / 2 : ℝ) * (u ⬝ᵥ (H *ᵥ u))
  have hc : 0 < c := by dsimp [c]; linarith
  have hc_ne : c ≠ 0 := ne_of_gt hc
  set b : ℝ := g ⬝ᵥ u
  set M : ℝ := max 0 (L_ref + b ^ 2 / (4 * c) - B) + 1
  have hM_pos : 0 < M := by dsimp [M]; positivity
  have hM_gt : L_ref + b ^ 2 / (4 * c) - B < M := by
    dsimp [M]
    linarith [le_max_right 0 (L_ref + b ^ 2 / (4 * c) - B)]
  set x : ℝ := M / c
  have hx_nonneg : 0 ≤ x := div_nonneg (le_of_lt hM_pos) (le_of_lt hc)
  set t : ℝ := b / (2 * c) + (x + 1)
  refine ⟨t, ?_⟩
  have hray : quadLoss L_ref g H θ_ref (θ_ref + t • u) =
      L_ref + t * b - c * t ^ 2 := by
    simp only [quadLoss_apply, add_sub_cancel_left, mulVec_smul, dotProduct_smul, smul_dotProduct,
      smul_eq_mul, b, c]
    ring
  have hsquare : L_ref + t * b - c * t ^ 2 =
      (L_ref + b ^ 2 / (4 * c)) - c * (x + 1) ^ 2 := by
    dsimp [t]; field_simp [hc_ne]; ring
  have hsq_ge : x + 1 ≤ (x + 1) ^ 2 := by nlinarith
  have hcx : M < c * (x + 1) ^ 2 := by
    have h1 : c * (x + 1) ≤ c * (x + 1) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq_ge (le_of_lt hc)
    have h2 : c * (x + 1) = M + c := by dsimp [x]; field_simp [hc_ne]
    linarith
  rw [hray, hsquare]
  linarith

/-- The residual second-order model-curvature term
$\sum_{i \in m} (\nabla_f \ell)_i \nabla^2_\theta f_i$ dropped by the Gauss-Newton approximation. -/
def residualHessian [Fintype m] (grad_ℓ : m → ℝ) (H_f : m → Matrix n n ℝ) : Matrix n n ℝ :=
  ∑ i : m, grad_ℓ i • H_f i

theorem residualHessian_def [Fintype m] (grad_ℓ : m → ℝ) (H_f : m → Matrix n n ℝ) :
    residualHessian grad_ℓ H_f = ∑ i : m, grad_ℓ i • H_f i := rfl

@[simp, grind =]
theorem residualHessian_apply [Fintype m] (grad_ℓ : m → ℝ) (H_f : m → Matrix n n ℝ) (j k : n) :
    residualHessian grad_ℓ H_f j k = ∑ i : m, grad_ℓ i * H_f i j k := by
  simp [residualHessian, Matrix.sum_apply]

/-- The full composite Hessian matrix decomposition
$H(\theta) = G(\theta) + \sum_{i \in m} (\nabla_f \ell)_i \nabla^2_\theta f_i$. -/
def compositeHessianMatrix [Fintype m] (J : Matrix m n ℝ) (H_ℓ : Matrix m m ℝ)
    (grad_ℓ : m → ℝ) (H_f : m → Matrix n n ℝ) : Matrix n n ℝ :=
  gaussNewtonMatrix J H_ℓ + residualHessian grad_ℓ H_f

theorem compositeHessianMatrix_def [Fintype m] (J : Matrix m n ℝ) (H_ℓ : Matrix m m ℝ)
    (grad_ℓ : m → ℝ) (H_f : m → Matrix n n ℝ) :
    compositeHessianMatrix J H_ℓ grad_ℓ H_f =
      gaussNewtonMatrix J H_ℓ + residualHessian grad_ℓ H_f := rfl

@[simp, grind =]
theorem compositeHessianMatrix_apply [Fintype m] (J : Matrix m n ℝ) (H_ℓ : Matrix m m ℝ)
    (grad_ℓ : m → ℝ) (H_f : m → Matrix n n ℝ) (j k : n) :
    compositeHessianMatrix J H_ℓ grad_ℓ H_f j k =
      gaussNewtonMatrix J H_ℓ j k + residualHessian grad_ℓ H_f j k := rfl

/-- When the outer-loss gradient vanishes at $f(\theta)$ (or each coordinate model component is
affine), the residual Hessian vanishes and the full composite Hessian coincides with the
Gauss-Newton matrix. -/
@[simp, grind =]
theorem compositeHessianMatrix_of_grad_zero [Fintype m] (J : Matrix m n ℝ) (H_ℓ : Matrix m m ℝ)
    (H_f : m → Matrix n n ℝ) :
    compositeHessianMatrix J H_ℓ 0 H_f = gaussNewtonMatrix J H_ℓ := by
  simp [compositeHessianMatrix, residualHessian]

end GaussNewtonAndQuad

/-! ### Section 3.1: Second Fréchet Derivative Hessian Decomposition -/

section SecondFDerivDecomposition

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The second Fréchet derivative of the proximal loss $\mathcal{L}_{\mathrm{prox}}$ around
$\theta$ evaluated at $\theta$ on directions $(u, v)$ is the Gauss-Newton bilinear form
$D^2\ell(f(\theta))(Df(\theta) u, Df(\theta) v)$. -/
theorem fderiv2_proxLoss_self_apply {ℓ : F → ℝ} {f : E → F} {θ : E}
    (hℓ_near : ∀ᶠ x in nhds θ, DifferentiableAt ℝ ℓ (linearizedModel f θ x))
    (hℓ2 : DifferentiableAt ℝ (fderiv ℝ ℓ) (f θ)) (u v : E) :
    fderiv ℝ (fderiv ℝ (proxLoss ℓ f θ)) θ u v =
      fderiv ℝ (fderiv ℝ ℓ) (f θ) (fderiv ℝ f θ u) (fderiv ℝ f θ v) := by
  have hev : fderiv ℝ (proxLoss ℓ f θ) =ᶠ[nhds θ]
      fun x => (fderiv ℝ ℓ (linearizedModel f θ x)).comp (fderiv ℝ f θ) := by
    filter_upwards [hℓ_near] with x hx
    exact (hasFDerivAt_proxLoss f θ x hx).fderiv
  have hℓ2' : HasFDerivAt (fderiv ℝ ℓ) (fderiv ℝ (fderiv ℝ ℓ) (f θ))
      (linearizedModel f θ θ) := by
    simpa only [linearizedModel_self] using hℓ2.hasFDerivAt
  have hcomp : HasFDerivAt (fun x => fderiv ℝ ℓ (linearizedModel f θ x))
      ((fderiv ℝ (fderiv ℝ ℓ) (f θ)).comp (fderiv ℝ f θ)) θ :=
    hℓ2'.comp θ (hasFDerivAt_linearizedModel f θ θ)
  have hclm := hcomp.clm_comp (hasFDerivAt_const (fderiv ℝ f θ) θ)
  have hfderiv := (hclm.congr_of_eventuallyEq hev).fderiv
  rw [hfderiv]
  simp

/-- The second Fréchet derivative of the composite loss $\mathcal{L} = \ell \circ f$ at $\theta$
decomposes into the Gauss-Newton term $D^2\ell(f(\theta))(Df(\theta) u, Df(\theta) v)$ plus the
residual model-curvature term $D\ell(f(\theta))(D^2 f(\theta)(u, v))$. -/
theorem fderiv2_compositeLoss_apply {ℓ : F → ℝ} {f : E → F} {θ : E}
    (hf_near : ∀ᶠ x in nhds θ, DifferentiableAt ℝ f x)
    (hℓ_near : ∀ᶠ x in nhds θ, DifferentiableAt ℝ ℓ (f x))
    (hf1 : DifferentiableAt ℝ f θ)
    (hf2 : DifferentiableAt ℝ (fderiv ℝ f) θ)
    (hℓ2 : DifferentiableAt ℝ (fderiv ℝ ℓ) (f θ)) (u v : E) :
    fderiv ℝ (fderiv ℝ (compositeLoss ℓ f)) θ u v =
      fderiv ℝ (fderiv ℝ ℓ) (f θ) (fderiv ℝ f θ u) (fderiv ℝ f θ v) +
        fderiv ℝ ℓ (f θ) (fderiv ℝ (fderiv ℝ f) θ u v) := by
  have hev : fderiv ℝ (compositeLoss ℓ f) =ᶠ[nhds θ]
      fun x => (fderiv ℝ ℓ (f x)).comp (fderiv ℝ f x) := by
    filter_upwards [hf_near, hℓ_near] with x hfx hℓx
    exact (hℓx.hasFDerivAt.comp x hfx.hasFDerivAt).fderiv
  have hcomp_ℓ : HasFDerivAt (fun x => fderiv ℝ ℓ (f x))
      ((fderiv ℝ (fderiv ℝ ℓ) (f θ)).comp (fderiv ℝ f θ)) θ :=
    hℓ2.hasFDerivAt.comp θ hf1.hasFDerivAt
  have hclm := hcomp_ℓ.clm_comp hf2.hasFDerivAt
  have hfderiv := (hclm.congr_of_eventuallyEq hev).fderiv
  rw [hfderiv]
  simp [add_comm]

/-- Coordinate-free Fréchet Hessian decomposition
$\nabla^2 \mathcal{L}(\theta)(u, v) = \nabla^2 \mathcal{L}_{\mathrm{prox}}(\theta)(u, v) +
D\ell(f(\theta))(D^2 f(\theta)(u, v))$. -/
theorem fderiv2_compositeLoss_eq_proxLoss_add {ℓ : F → ℝ} {f : E → F} {θ : E}
    (hf_near : ∀ᶠ x in nhds θ, DifferentiableAt ℝ f x)
    (hℓ_near : ∀ᶠ x in nhds θ, DifferentiableAt ℝ ℓ (f x))
    (hℓ_prox_near : ∀ᶠ x in nhds θ, DifferentiableAt ℝ ℓ (linearizedModel f θ x))
    (hf1 : DifferentiableAt ℝ f θ)
    (hf2 : DifferentiableAt ℝ (fderiv ℝ f) θ)
    (hℓ2 : DifferentiableAt ℝ (fderiv ℝ ℓ) (f θ)) (u v : E) :
    fderiv ℝ (fderiv ℝ (compositeLoss ℓ f)) θ u v =
      fderiv ℝ (fderiv ℝ (proxLoss ℓ f θ)) θ u v +
        fderiv ℝ ℓ (f θ) (fderiv ℝ (fderiv ℝ f) θ u v) := by
  rw [fderiv2_compositeLoss_apply hf_near hℓ_near hf1 hf2 hℓ2,
    fderiv2_proxLoss_self_apply hℓ_prox_near hℓ2]

end SecondFDerivDecomposition

/-! ### Section 3.2 & 3.3: Dynamic Optimizer Schedules and Relative Loss-Decrease Criterion -/

section SchedulesAndMetrics

/-- Dynamic Adam second-moment decay rate $\beta_2(t) = \max(0.95, 1 - \frac{1}{0.01 t})$ at
training step $t$, averaging the second-moment buffer over the last $1\%$ of tokens. -/
noncomputable def dynamicBeta2 (t : ℝ) : ℝ := max (0.95 : ℝ) (1 - 1 / (0.01 * t))

theorem dynamicBeta2_def :
    dynamicBeta2 = fun t : ℝ => max (0.95 : ℝ) (1 - 1 / (0.01 * t)) := rfl

@[simp, grind =]
theorem dynamicBeta2_apply (t : ℝ) :
    dynamicBeta2 t = max (0.95 : ℝ) (1 - 1 / (0.01 * t)) := rfl

/-- The dynamic Adam decay rate $\beta_2(t)$ is always at least $0.95$. -/
theorem le_dynamicBeta2 (t : ℝ) : (0.95 : ℝ) ≤ dynamicBeta2 t := le_max_left _ _

/-- For every positive step $t > 0$, $\beta_2(t) < 1$. -/
theorem dynamicBeta2_lt_one {t : ℝ} (ht : 0 < t) : dynamicBeta2 t < 1 := by
  rw [dynamicBeta2_apply, max_lt_iff]
  refine ⟨by norm_num, ?_⟩
  have hpos : 0 < 1 / (0.01 * t) := div_pos one_pos (by positivity)
  linarith

/-- For $t > 0$, the dynamic $\beta_2(t)$ equals its floor $0.95$ if and only if $t \le 2000$. -/
theorem dynamicBeta2_eq_floor_iff {t : ℝ} (ht : 0 < t) :
    dynamicBeta2 t = (0.95 : ℝ) ↔ t ≤ 2000 := by
  rw [dynamicBeta2_apply, max_eq_left_iff]
  have h01 : 0 < 0.01 * t := by positivity
  constructor
  · intro h
    have h1 : (0.05 : ℝ) ≤ 1 / (0.01 * t) := by linarith
    have h2 : (0.05 : ℝ) * (0.01 * t) ≤ 1 := (le_div_iff₀ h01).mp h1
    linarith
  · intro h
    have h2 : (0.05 : ℝ) * (0.01 * t) ≤ 1 := by linarith
    have h1 : (0.05 : ℝ) ≤ 1 / (0.01 * t) := (le_div_iff₀ h01).mpr h2
    linarith

/-- Dynamic exponential moving average (EMA) decay parameter
$\gamma_t = \max(0, 1 - \frac{1}{0.04 t})$ at step $t$, averaging over the last $4\%$ of tokens. -/
noncomputable def dynamicEmaGamma (t : ℝ) : ℝ := max 0 (1 - 1 / (0.04 * t))

theorem dynamicEmaGamma_def :
    dynamicEmaGamma = fun t : ℝ => max 0 (1 - 1 / (0.04 * t)) := rfl

@[simp, grind =]
theorem dynamicEmaGamma_apply (t : ℝ) :
    dynamicEmaGamma t = max 0 (1 - 1 / (0.04 * t)) := rfl

/-- The dynamic EMA decay parameter $\gamma_t$ is always nonnegative. -/
theorem dynamicEmaGamma_nonneg (t : ℝ) : 0 ≤ dynamicEmaGamma t := le_max_left _ _

/-- For every positive step $t > 0$, $\gamma_t < 1$. -/
theorem dynamicEmaGamma_lt_one {t : ℝ} (ht : 0 < t) : dynamicEmaGamma t < 1 := by
  rw [dynamicEmaGamma_apply, max_lt_iff]
  refine ⟨by norm_num, ?_⟩
  have hpos : 0 < 1 / (0.04 * t) := div_pos one_pos (by positivity)
  linarith

/-- For $t > 0$, the dynamic EMA parameter $\gamma_t$ equals $0$ if and only if $t \le 25$. -/
theorem dynamicEmaGamma_eq_zero_iff {t : ℝ} (ht : 0 < t) :
    dynamicEmaGamma t = 0 ↔ t ≤ 25 := by
  rw [dynamicEmaGamma_apply, max_eq_left_iff]
  have h04 : 0 < 0.04 * t := by positivity
  constructor
  · intro h
    have h1 : (1 : ℝ) ≤ 1 / (0.04 * t) := by linarith
    have h2 : 1 * (0.04 * t) ≤ 1 := (le_div_iff₀ h04).mp h1
    linarith
  · intro h
    have h2 : 1 * (0.04 * t) ≤ 1 := by linarith
    have h1 : (1 : ℝ) ≤ 1 / (0.04 * t) := (le_div_iff₀ h04).mpr h2
    linarith

/-- CompleteP intermediate-layer effective learning rate $\eta_{\mathrm{layer}} = \eta / D$
for base learning rate $\eta$ and embedding width $D$. -/
noncomputable def completePLayerLr (η D : ℝ) : ℝ := η / D

theorem completePLayerLr_def : completePLayerLr = fun η D : ℝ => η / D := rfl

@[simp, grind =]
theorem completePLayerLr_apply (η D : ℝ) : completePLayerLr η D = η / D := rfl

/-- At the architecture width $D = 1024$, a CompleteP base learning rate $\eta = 1$ corresponds to
an intermediate-layer learning rate of $1 / 1024$. -/
theorem completePLayerLr_width_1024 :
    completePLayerLr 1 1024 = (1 / 1024 : ℝ) := by simp [completePLayerLr]

/-- Relative loss-decrease prediction error
$\left|(\hat{\mathcal{L}}_t - \mathcal{L}_t) / (\mathcal{L}_{\mathrm{ref}} - \mathcal{L}_t)\right|$
comparing the proxy-trained validation loss $\hat{\mathcal{L}}_t$ against the true validation loss
$\mathcal{L}_t$ relative to the loss decrease from the checkpoint loss
$\mathcal{L}_{\mathrm{ref}}$. -/
noncomputable def relLossDecreaseError (L_ref L_true L_hat : ℝ) : ℝ :=
  |(L_hat - L_true) / (L_ref - L_true)|

theorem relLossDecreaseError_def :
    relLossDecreaseError = fun L_ref L_true L_hat : ℝ =>
      |(L_hat - L_true) / (L_ref - L_true)| := rfl

@[simp, grind =]
theorem relLossDecreaseError_apply (L_ref L_true L_hat : ℝ) :
    relLossDecreaseError L_ref L_true L_hat = |(L_hat - L_true) / (L_ref - L_true)| := rfl

/-- The relative loss-decrease error is always nonnegative. -/
theorem relLossDecreaseError_nonneg (L_ref L_true L_hat : ℝ) :
    0 ≤ relLossDecreaseError L_ref L_true L_hat := abs_nonneg _

/-- Exact agreement $\hat{\mathcal{L}}_t = \mathcal{L}_t$ yields zero relative loss-decrease
error. -/
theorem relLossDecreaseError_self (L_ref L_true : ℝ) :
    relLossDecreaseError L_ref L_true L_true = 0 := by simp [relLossDecreaseError]

/-- Predicate stating that the local expansion predicts the true loss decrease from
$\mathcal{L}_{\mathrm{ref}}$ to $\mathcal{L}_t$ (with $\mathcal{L}_{\mathrm{ref}} \ne
\mathcal{L}_t$) to within $10\%$. -/
def IsWithinTenPercentLossDecrease (L_ref L_true L_hat : ℝ) : Prop :=
  L_ref ≠ L_true ∧ relLossDecreaseError L_ref L_true L_hat ≤ (0.1 : ℝ)

theorem isWithinTenPercentLossDecrease_def (L_ref L_true L_hat : ℝ) :
    IsWithinTenPercentLossDecrease L_ref L_true L_hat =
      (L_ref ≠ L_true ∧ relLossDecreaseError L_ref L_true L_hat ≤ (0.1 : ℝ)) := rfl

@[simp, grind =]
theorem isWithinTenPercentLossDecrease_iff (L_ref L_true L_hat : ℝ) :
    IsWithinTenPercentLossDecrease L_ref L_true L_hat ↔
      L_ref ≠ L_true ∧ |L_hat - L_true| ≤ (0.1 : ℝ) * |L_ref - L_true| := by
  rw [IsWithinTenPercentLossDecrease, relLossDecreaseError_apply, abs_div]
  refine and_congr_right fun hne => ?_
  have hpos : 0 < |L_ref - L_true| := abs_pos.mpr (sub_ne_zero.mpr hne)
  exact div_le_iff₀ hpos

end SchedulesAndMetrics

/-! ### Concrete Non-Vacuity Witness: 2-Class Cross-Entropy Local Model vs Indefinite Hessian -/

section ConcreteBenchmark

/-- Concrete $2 \times 2$ nonzero Jacobian matrix for a two-class (`Fin 2`) local model. -/
def benchmarkJacobian : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 1]

/-- Concrete reference logits $z_{\mathrm{ref}} = (0, 0)$ on a two-token vocabulary `Fin 2`. -/
def benchmarkLogits : Fin 2 → ℝ := fun _ => 0

/-- Concrete negative-definite residual curvature matrix modeling a negative-curvature direction in
the dropped second-order network derivative term $\nabla_f \ell^\top \nabla^2_\theta f$. -/
def benchmarkResidualCurvature : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
  fun _ => !![(-2 : ℝ), 0; 0, -2]

/-- At uniform logits $z_{\mathrm{ref}} = (0, 0)$ on `Fin 2`, each class has softmax probability
$1/2$. -/
theorem benchmark_softmax_apply (v : Fin 2) :
    softmax benchmarkLogits v = (1 / 2 : ℝ) := by
  simp [softmax, benchmarkLogits]

/-- On the two-class benchmark, both the cross-entropy Hessian and the Gauss-Newton matrix are
positive semidefinite, and both `jacobianProxLoss` and `quadLoss` are globally convex on
$\mathbb{R}^2$, whereas adding a negative-curvature residual term makes the full quadratic
Taylor expansion unbounded below along $(1, 0)$. -/
theorem benchmark_local_models_nonvacuous :
    (crossEntropyHessian benchmarkLogits).PosSemidef ∧
      (gaussNewtonMatrix benchmarkJacobian (crossEntropyHessian benchmarkLogits)).PosSemidef ∧
      ConvexOn ℝ Set.univ
        (jacobianProxLoss (crossEntropyLoss (0 : Fin 2)) benchmarkLogits benchmarkJacobian 0) ∧
      ConvexOn ℝ Set.univ
        (quadLoss (crossEntropyLoss (0 : Fin 2) benchmarkLogits) 0
          (gaussNewtonMatrix benchmarkJacobian (crossEntropyHessian benchmarkLogits)) 0) ∧
      ∀ B : ℝ, ∃ t : ℝ,
        quadLoss (crossEntropyLoss (0 : Fin 2) benchmarkLogits) 0
          (compositeHessianMatrix benchmarkJacobian (crossEntropyHessian benchmarkLogits)
            (fun _ => 1) benchmarkResidualCurvature)
          0 (0 + t • ![1, 0]) < B := by
  refine ⟨crossEntropyHessian_posSemidef benchmarkLogits,
    gaussNewtonMatrix_crossEntropy_posSemidef benchmarkJacobian benchmarkLogits,
    convexOn_jacobianProxLoss (convexOn_crossEntropyLoss (0 : Fin 2))
      benchmarkLogits benchmarkJacobian 0,
    convexOn_quadLoss _ 0
      (gaussNewtonMatrix_crossEntropy_posSemidef benchmarkJacobian benchmarkLogits) 0,
    ?_⟩
  intro B
  refine quadLoss_unbounded_below_of_neg_curvature _ 0 _ 0 ![1, 0] ?_ B
  have hJ : benchmarkJacobian = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  simp [compositeHessianMatrix, gaussNewtonMatrix, residualHessian, hJ,
    crossEntropyHessian_apply, benchmarkLogits, benchmarkResidualCurvature,
    mulVec, dotProduct, Fin.sum_univ_two]
  norm_num

end ConcreteBenchmark

end Papers.arxiv_2607_21716
