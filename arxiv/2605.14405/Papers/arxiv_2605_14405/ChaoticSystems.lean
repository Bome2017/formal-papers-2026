module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joon-Hyuk Ko, Andrus Giraldo, Deok-Sun Lee,
   "Watch your neighbors: Training statistically accurate chaotic systems with local phase space
   information", arXiv:2605.14405 (v1), https://arxiv.org/abs/2605.14405v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.NeZero
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Chaotic Benchmark Systems and Affine ODE Normalization (`arXiv:2605.14405v1`)

This module formalizes the coordinate transformation law for autonomous ordinary differential
equations under diffeomorphisms and coordinatewise affine normalization, together with the three
chaotic dynamical system benchmarks studied in Ko, Giraldo, and Lee (`arXiv:2605.14405v1`):
the 3D Lorenz 63 system, the 4D hyperchaotic Chen system, and the $d$-dimensional periodic
Lorenz 96 lattice (with $d = 6$ and forcing $F = 10$). All state spaces are represented on
`EuclideanSpace ℝ (Fin d)` (`WithLp 2 (Fin d → ℝ)`), equipped with explicit continuous linear
Fréchet Jacobians, continuous bilinear Hessians, $C^\infty$ smoothness (`ContDiff ℝ ⊤`), and
equilibrium and non-degeneracy witnesses.

## Main declarations
- ODE pushforward and affine coordinate normalization:
  `hasDerivAt_comp_of_hasDerivAt`, `hasDerivAt_comp_of_leftInverse`,
  `hasDerivAt_comp_of_rightInverse`, `affineNormalize`, `affineDenormalize`,
  `affineNormalizedField`, `affineNormalize_affineDenormalize`,
  `affineDenormalize_affineNormalize`, `differentiable_affineNormalize`,
  `differentiable_affineDenormalize`, `hasDerivAt_affineNormalize_of_hasDerivAt`,
  `fderiv_affineNormalizedField_apply`, `fderiv_affineNormalizedField_apply_of_ne_zero`.
- 3D Lorenz 63 system:
  `lorenz63Field`, `lorenz63Jacobian`, `lorenz63Hessian`, `hasFDerivAt_lorenz63Field`,
  `fderiv_lorenz63Field`, `hasFDerivAt_lorenz63Jacobian`, `fderiv_lorenz63Jacobian`,
  `contDiff_lorenz63Field`, `lorenz63Sigma`, `lorenz63Rho`, `lorenz63Beta`,
  `lorenz63Field_zero`, `lorenz63Field_butterfly_eq_zero`,
  `lorenz63Field_canonical_butterfly_eq_zero`.
- 4D hyperchaotic Chen system:
  `hyperchaoticChenField`, `hyperchaoticChenJacobian`, `hyperchaoticChenHessian`,
  `hasFDerivAt_hyperchaoticChenField`, `fderiv_hyperchaoticChenField`,
  `hasFDerivAt_hyperchaoticChenJacobian`, `fderiv_hyperchaoticChenJacobian`,
  `contDiff_hyperchaoticChenField`, `chenA`, `chenB`, `chenC`, `chenD`, `chenR`,
  `hyperchaoticChenField_zero`, `hyperchaoticChenField_ne_zero_witness`,
  `hyperchaoticChenJacobian_ne_zero`, `hyperchaoticChenHessian_ne_zero`.
- $d$-dimensional periodic Lorenz 96 system:
  `lorenz96Field`, `lorenz96Jacobian`, `lorenz96Hessian`, `hasFDerivAt_lorenz96Field`,
  `fderiv_lorenz96Field`, `hasFDerivAt_lorenz96Jacobian`, `fderiv_lorenz96Jacobian`,
  `contDiff_lorenz96Field`, `lorenz96Dim`, `lorenz96Force`, `lorenz96Field_const_force`,
  `lorenz96_dim_six_periodic_indices`, `lorenz96Field_dim_six_ne_zero`.

## Source correspondence
- `hasDerivAt_comp_of_hasDerivAt`, `hasDerivAt_comp_of_rightInverse`, `affineNormalize`,
  `affineDenormalize`, `affineNormalizedField`, `hasDerivAt_affineNormalize_of_hasDerivAt`,
  `fderiv_affineNormalizedField_apply`: Appendix B.1.
- `lorenz63Field`, `lorenz63Jacobian`, `lorenz63Hessian`, `lorenz63Sigma`, `lorenz63Rho`,
  `lorenz63Beta`, `lorenz63Field_zero`, `lorenz63Field_butterfly_eq_zero`: Appendix B.2
  (Lorenz63 system).
- `hyperchaoticChenField`, `hyperchaoticChenJacobian`, `hyperchaoticChenHessian`, `chenA`,
  `chenB`, `chenC`, `chenD`, `chenR`, `hyperchaoticChenField_zero`: Appendix B.2
  (Hyperchaotic Chen system).
- `lorenz96Field`, `lorenz96Jacobian`, `lorenz96Hessian`, `lorenz96Dim`, `lorenz96Force`,
  `lorenz96Field_const_force`: Appendix B.2 (Lorenz96 system).

## Formalization Notes
- In Appendix B.2 (Lorenz63 system), the source text writes $(\rho, \sigma, \beta) =
  (10, \frac{8}{3}, 28)$, permuting the parameter tuple relative to the Lorenz equations
  $\dot{x} = \sigma(y - x)$, $\dot{y} = x(\rho - z) - y$, $\dot{z} = xy - \beta z$, whose
  canonical parameter values are $(\sigma, \rho, \beta) = (10, 28, \frac{8}{3})$. Here
  `lorenz63Sigma`, `lorenz63Rho`, and `lorenz63Beta` record the canonical values $10$, $28$, and
  $8/3$.
-/

@[expose] public section

namespace Papers.arxiv_2605_14405

noncomputable section

section Helpers

private lemma hasFDerivAt_euclideanSpace {d m : ℕ}
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    {L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {u : EuclideanSpace ℝ (Fin d)}
    (df : Fin m → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (hdf : ∀ i, HasFDerivAt (fun x ↦ G x i) (df i) u)
    (hL : ∀ w i, L w i = df i w) :
    HasFDerivAt G L u := by
  have hpi : HasFDerivAt (fun x i ↦ G x i) (ContinuousLinearMap.pi df) u :=
    hasFDerivAt_pi.2 hdf
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm.toContinuousLinearMap
  have hcomp : HasFDerivAt G (e.comp (ContinuousLinearMap.pi df)) u :=
    e.hasFDerivAt.comp u hpi
  refine hcomp.congr_fderiv ?_
  ext w i
  simp [e, hL w i]

private lemma hasFDerivAt_affine_clm {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {J : E → F} (H : E →L[ℝ] F) (C : F) (u : E)
    (hJ : ∀ x, J x = H x + C) :
    HasFDerivAt J H u :=
  (H.hasFDerivAt.add_const C).congr_of_eventuallyEq (Filter.Eventually.of_forall hJ)

end Helpers

section AffineTransformation

/-- Chain-rule pushforward of an autonomous ODE solution `u' = f u` along a differentiable map
`g : E → F` with Fréchet derivative `Dg` at `u t`. -/
theorem hasDerivAt_comp_of_hasDerivAt
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : ℝ → E} {f : E → E} {g : E → F} {Dg : E →L[ℝ] F} {t : ℝ}
    (hu : HasDerivAt u (f (u t)) t) (hg : HasFDerivAt g Dg (u t)) :
    HasDerivAt (fun s ↦ g (u s)) (Dg (f (u t))) t :=
  hg.comp_hasDerivAt t hu

/-- Pushforward of an autonomous ODE solution `u' = f u` along a differentiable map `g : E → F`
expressed via a left inverse `gInv` (`∀ x, gInv (g x) = x`). -/
theorem hasDerivAt_comp_of_leftInverse
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : ℝ → E} {f : E → E} {g : E → F} {gInv : F → E} {t : ℝ}
    (hu : HasDerivAt u (f (u t)) t)
    (hg : DifferentiableAt ℝ g (u t))
    (hInv : ∀ x, gInv (g x) = x) :
    HasDerivAt (fun s ↦ g (u s))
      (fderiv ℝ g (gInv (g (u t))) (f (gInv (g (u t))))) t := by
  rw [hInv (u t)]
  exact hg.hasFDerivAt.comp_hasDerivAt t hu

/-- Pushforward of an autonomous ODE solution `u' = f u` along an injective differentiable map
`g : E → F` with right inverse `gInv` (`∀ v, g (gInv v) = v`), matching
$\mathrm{d}v/\mathrm{d}t = \partial g|_{g^{-1}(v)} f(g^{-1}(v))$. -/
theorem hasDerivAt_comp_of_rightInverse
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : ℝ → E} {f : E → E} {g : E → F} {gInv : F → E} {t : ℝ}
    (hu : HasDerivAt u (f (u t)) t)
    (hg : DifferentiableAt ℝ g (u t))
    (hg_inj : Function.Injective g)
    (hInv : ∀ v, g (gInv v) = v) :
    HasDerivAt (fun s ↦ g (u s))
      (fderiv ℝ g (gInv (g (u t))) (f (gInv (g (u t))))) t :=
  hasDerivAt_comp_of_leftInverse hu hg (fun x ↦ hg_inj (hInv (g x)))

/-- Coordinatewise affine normalization $v_i = (u_i - \mu_i) / \sigma_i$ on
`EuclideanSpace ℝ (Fin d)`. -/
def affineNormalize {d : ℕ} (μ σ : Fin d → ℝ)
    (u : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ (u i - μ i) / σ i

/-- Definitional unfolding lemma for `affineNormalize`. -/
theorem affineNormalize_def {d : ℕ} (μ σ : Fin d → ℝ)
    (u : EuclideanSpace ℝ (Fin d)) :
    affineNormalize μ σ u = WithLp.toLp 2 fun i ↦ (u i - μ i) / σ i :=
  rfl

@[simp, grind =]
theorem affineNormalize_apply {d : ℕ} (μ σ : Fin d → ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    affineNormalize μ σ u i = (u i - μ i) / σ i :=
  rfl

/-- Coordinatewise affine denormalization $u_i = \mu_i + \sigma_i v_i$ on
`EuclideanSpace ℝ (Fin d)`. -/
def affineDenormalize {d : ℕ} (μ σ : Fin d → ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ μ i + σ i * v i

/-- Definitional unfolding lemma for `affineDenormalize`. -/
theorem affineDenormalize_def {d : ℕ} (μ σ : Fin d → ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    affineDenormalize μ σ v = WithLp.toLp 2 fun i ↦ μ i + σ i * v i :=
  rfl

@[simp, grind =]
theorem affineDenormalize_apply {d : ℕ} (μ σ : Fin d → ℝ)
    (v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    affineDenormalize μ σ v i = μ i + σ i * v i :=
  rfl

/-- Pushforward of an autonomous vector field $f$ on `EuclideanSpace ℝ (Fin d)` under coordinatewise
affine normalization with shift $\mu$ and scale $\sigma$, given at coordinate $i$ by
$f_i(\mu + \sigma \odot v) / \sigma_i$. -/
def affineNormalizedField {d : ℕ} (μ σ : Fin d → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ f (affineDenormalize μ σ v) i / σ i

/-- Definitional unfolding lemma for `affineNormalizedField`. -/
theorem affineNormalizedField_def {d : ℕ} (μ σ : Fin d → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) :
    affineNormalizedField μ σ f v =
      WithLp.toLp 2 fun i ↦ f (affineDenormalize μ σ v) i / σ i :=
  rfl

@[simp, grind =]
theorem affineNormalizedField_apply {d : ℕ} (μ σ : Fin d → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    affineNormalizedField μ σ f v i = f (affineDenormalize μ σ v) i / σ i :=
  rfl

/-- Left-inverse identity `affineNormalize μ σ (affineDenormalize μ σ v) = v` when all scale
components `σ i` are nonzero. -/
theorem affineNormalize_affineDenormalize {d : ℕ} (μ σ : Fin d → ℝ)
    (hσ : ∀ i, σ i ≠ 0) (v : EuclideanSpace ℝ (Fin d)) :
    affineNormalize μ σ (affineDenormalize μ σ v) = v := by
  ext i
  simp [hσ i]

/-- Right-inverse identity `affineDenormalize μ σ (affineNormalize μ σ u) = u` when all scale
components `σ i` are nonzero. -/
theorem affineDenormalize_affineNormalize {d : ℕ} (μ σ : Fin d → ℝ)
    (hσ : ∀ i, σ i ≠ 0) (u : EuclideanSpace ℝ (Fin d)) :
    affineDenormalize μ σ (affineNormalize μ σ u) = u := by
  ext i
  simp [mul_div_cancel₀ _ (hσ i)]

/-- Diagonal scaling continuous linear map $w \mapsto (\sigma_i w_i)_i$ on
`EuclideanSpace ℝ (Fin d)`. -/
def affineScaleLinear {d : ℕ} (σ : Fin d → ℝ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  let _ : FiniteDimensional ℝ (EuclideanSpace ℝ (Fin d)) :=
    (PiLp.basisFun 2 ℝ (Fin d)).finiteDimensional_of_finite
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ WithLp.toLp 2 fun i ↦ σ i * w i
      map_add' := fun x y ↦ by ext i; simp [mul_add]
      map_smul' := fun c x ↦ by ext i; simp [mul_left_comm] }

/-- Definitional unfolding lemma for `affineScaleLinear`. -/
theorem affineScaleLinear_def {d : ℕ} (σ : Fin d → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    affineScaleLinear σ w = WithLp.toLp 2 fun i ↦ σ i * w i :=
  rfl

@[simp, grind =]
theorem affineScaleLinear_apply {d : ℕ} (σ : Fin d → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    affineScaleLinear σ w i = σ i * w i :=
  rfl

/-- Inverse diagonal scaling continuous linear map $w \mapsto (w_i / \sigma_i)_i$ on
`EuclideanSpace ℝ (Fin d)`. -/
def affineScaleInvLinear {d : ℕ} (σ : Fin d → ℝ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  let _ : FiniteDimensional ℝ (EuclideanSpace ℝ (Fin d)) :=
    (PiLp.basisFun 2 ℝ (Fin d)).finiteDimensional_of_finite
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ WithLp.toLp 2 fun i ↦ w i / σ i
      map_add' := fun x y ↦ by ext i; simp [add_div]
      map_smul' := fun c x ↦ by ext i; simp [mul_div_assoc] }

/-- Definitional unfolding lemma for `affineScaleInvLinear`. -/
theorem affineScaleInvLinear_def {d : ℕ} (σ : Fin d → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    affineScaleInvLinear σ w = WithLp.toLp 2 fun i ↦ w i / σ i :=
  rfl

@[simp, grind =]
theorem affineScaleInvLinear_apply {d : ℕ} (σ : Fin d → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    affineScaleInvLinear σ w i = w i / σ i :=
  rfl

/-- Fréchet derivative of `affineNormalize μ σ` at `u`. -/
theorem hasFDerivAt_affineNormalize {d : ℕ} (μ σ : Fin d → ℝ)
    (u : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (affineNormalize μ σ) (affineScaleInvLinear σ) u := by
  refine hasFDerivAt_euclideanSpace
    (fun i ↦ (σ i)⁻¹ • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) i)
    (fun i ↦ ?_) (fun w i ↦ by simp [affineScaleInvLinear, div_eq_inv_mul])
  simpa [div_eq_inv_mul, sub_eq_add_neg] using
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) i).hasFDerivAt.sub_const (μ i)).const_mul
      (σ i)⁻¹

/-- Global differentiability of `affineNormalize μ σ`. -/
theorem differentiable_affineNormalize {d : ℕ} (μ σ : Fin d → ℝ) :
    Differentiable ℝ (affineNormalize μ σ) :=
  fun u ↦ (hasFDerivAt_affineNormalize μ σ u).differentiableAt

/-- Fréchet derivative of `affineDenormalize μ σ` at `v`. -/
theorem hasFDerivAt_affineDenormalize {d : ℕ} (μ σ : Fin d → ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (affineDenormalize μ σ) (affineScaleLinear σ) v := by
  refine hasFDerivAt_euclideanSpace
    (fun i ↦ σ i • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) i)
    (fun i ↦ ?_) (fun w i ↦ by simp [affineScaleLinear])
  exact ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) i).hasFDerivAt.const_mul (σ i)).const_add
    (μ i)

/-- Global differentiability of `affineDenormalize μ σ`. -/
theorem differentiable_affineDenormalize {d : ℕ} (μ σ : Fin d → ℝ) :
    Differentiable ℝ (affineDenormalize μ σ) :=
  fun v ↦ (hasFDerivAt_affineDenormalize μ σ v).differentiableAt

/-- If `u` solves `u' = f u` at `t` and every `σ i ≠ 0`, then `s ↦ affineNormalize μ σ (u s)`
solves the normalized ODE `v' = affineNormalizedField μ σ f v` at `t`. -/
theorem hasDerivAt_affineNormalize_of_hasDerivAt {d : ℕ}
    (μ σ : Fin d → ℝ) (hσ : ∀ i, σ i ≠ 0)
    {u : ℝ → EuclideanSpace ℝ (Fin d)}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hu : HasDerivAt u (f (u t)) t) :
    HasDerivAt (fun s ↦ affineNormalize μ σ (u s))
      (affineNormalizedField μ σ f (affineNormalize μ σ (u t))) t := by
  have hcomp := hasDerivAt_comp_of_hasDerivAt hu (hasFDerivAt_affineNormalize μ σ (u t))
  convert hcomp using 1
  ext i
  simp [affineScaleInvLinear, affineDenormalize_affineNormalize μ σ hσ]

/-- Fréchet derivative transformation law for the affinely normalized vector field at a point `v`
where `f` is differentiable at `affineDenormalize μ σ v`. -/
theorem fderiv_affineNormalizedField_apply {d : ℕ}
    (μ σ : Fin d → ℝ)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {v : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f (affineDenormalize μ σ v))
    (w : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (fderiv ℝ (affineNormalizedField μ σ f) v w) i =
      (fderiv ℝ f (affineDenormalize μ σ v)
        (WithLp.toLp 2 fun j ↦ σ j * w j) i) / σ i := by
  have hcomp :
      HasFDerivAt (affineNormalizedField μ σ f)
        ((affineScaleInvLinear σ).comp
          ((fderiv ℝ f (affineDenormalize μ σ v)).comp (affineScaleLinear σ))) v :=
    (affineScaleInvLinear σ).hasFDerivAt.comp v
      (hf.hasFDerivAt.comp v (hasFDerivAt_affineDenormalize μ σ v))
  rw [hcomp.fderiv]
  rfl

/-- Fréchet derivative transformation law for the affinely normalized vector field when all scale
components `σ i` are nonzero (requiring no prior differentiability assumption on `f`). -/
theorem fderiv_affineNormalizedField_apply_of_ne_zero {d : ℕ}
    (μ σ : Fin d → ℝ) (hσ : ∀ i, σ i ≠ 0)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (v w : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (fderiv ℝ (affineNormalizedField μ σ f) v w) i =
      (fderiv ℝ f (affineDenormalize μ σ v)
        (WithLp.toLp 2 fun j ↦ σ j * w j) i) / σ i := by
  by_cases hf : DifferentiableAt ℝ f (affineDenormalize μ σ v)
  · exact fderiv_affineNormalizedField_apply μ σ hf w i
  · have hnf : ¬ DifferentiableAt ℝ (affineNormalizedField μ σ f) v := by
      intro hdiff
      apply hf
      have hrec : f = (affineScaleLinear σ) ∘ (affineNormalizedField μ σ f) ∘
          (affineNormalize μ σ) := by
        ext x j
        simp [affineScaleLinear, affineDenormalize_affineNormalize μ σ hσ,
          mul_div_cancel₀ _ (hσ j)]
      rw [hrec]
      refine (affineScaleLinear σ).differentiableAt.comp (affineDenormalize μ σ v) ?_
      refine DifferentiableAt.comp (affineDenormalize μ σ v) ?_
        (differentiable_affineNormalize μ σ (affineDenormalize μ σ v))
      simpa [affineNormalize_affineDenormalize μ σ hσ] using hdiff
    rw [fderiv_zero_of_not_differentiableAt hnf, fderiv_zero_of_not_differentiableAt hf]
    simp

end AffineTransformation

section Lorenz63

/-- Vector field of the 3D Lorenz 63 system on `EuclideanSpace ℝ (Fin 3)`, mapping
$(x, y, z) \mapsto (\sigma(y - x), x(\rho - z) - y, xy - \beta z)$. -/
def lorenz63Field (σ ρ β : ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[σ * (u 1 - u 0), u 0 * (ρ - u 2) - u 1, u 0 * u 1 - β * u 2]

/-- Definitional unfolding lemma for `lorenz63Field`. -/
theorem lorenz63Field_def (σ ρ β : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    lorenz63Field σ ρ β u =
      !₂[σ * (u 1 - u 0), u 0 * (ρ - u 2) - u 1, u 0 * u 1 - β * u 2] :=
  rfl

@[simp, grind =]
theorem lorenz63Field_apply (σ ρ β : ℝ) (u : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    lorenz63Field σ ρ β u i =
      ![σ * (u 1 - u 0), u 0 * (ρ - u 2) - u 1, u 0 * u 1 - β * u 2] i :=
  rfl

/-- Jacobian of the 3D Lorenz 63 vector field at `u`, as a continuous linear map on
`EuclideanSpace ℝ (Fin 3)`. -/
def lorenz63Jacobian (σ ρ β : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  let _ : FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 3)) :=
    (PiLp.basisFun 2 ℝ (Fin 3)).finiteDimensional_of_finite
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ !₂[σ * (w 1 - w 0), (ρ - u 2) * w 0 - w 1 - u 0 * w 2,
        u 1 * w 0 + u 0 * w 1 - β * w 2]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp <;> ring }

/-- Definitional unfolding lemma for `lorenz63Jacobian`. -/
theorem lorenz63Jacobian_def (σ ρ β : ℝ) (u w : EuclideanSpace ℝ (Fin 3)) :
    lorenz63Jacobian σ ρ β u w =
      !₂[σ * (w 1 - w 0), (ρ - u 2) * w 0 - w 1 - u 0 * w 2,
        u 1 * w 0 + u 0 * w 1 - β * w 2] :=
  rfl

@[simp, grind =]
theorem lorenz63Jacobian_apply (σ ρ β : ℝ) (u w : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    lorenz63Jacobian σ ρ β u w i =
      ![σ * (w 1 - w 0), (ρ - u 2) * w 0 - w 1 - u 0 * w 2,
        u 1 * w 0 + u 0 * w 1 - β * w 2] i :=
  rfl

/-- Hessian (second Fréchet derivative) of the 3D Lorenz 63 vector field at `u`, as a continuous
bilinear map on `EuclideanSpace ℝ (Fin 3)`. -/
def lorenz63Hessian (_σ _ρ _β : ℝ) (_u : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ]
      (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :=
  let _ : FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 3)) :=
    (PiLp.basisFun 2 ℝ (Fin 3)).finiteDimensional_of_finite
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦
        LinearMap.toContinuousLinearMap
          { toFun := fun w ↦ !₂[0, -(v 2 * w 0 + v 0 * w 2), v 1 * w 0 + v 0 * w 1]
            map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
            map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp <;> ring }
      map_add' := fun x y ↦ by ext z i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x ↦ by ext z i; fin_cases i <;> simp <;> ring }

/-- Definitional unfolding lemma for `lorenz63Hessian`. -/
theorem lorenz63Hessian_def (σ ρ β : ℝ) (u v w : EuclideanSpace ℝ (Fin 3)) :
    lorenz63Hessian σ ρ β u v w =
      !₂[0, -(v 2 * w 0 + v 0 * w 2), v 1 * w 0 + v 0 * w 1] :=
  rfl

@[simp, grind =]
theorem lorenz63Hessian_apply (σ ρ β : ℝ) (u v w : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    lorenz63Hessian σ ρ β u v w i =
      ![0, -(v 2 * w 0 + v 0 * w 2), v 1 * w 0 + v 0 * w 1] i :=
  rfl

/-- Fréchet derivative of `lorenz63Field σ ρ β` at `u` is `lorenz63Jacobian σ ρ β u`. -/
theorem hasFDerivAt_lorenz63Field (σ ρ β : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (lorenz63Field σ ρ β) (lorenz63Jacobian σ ρ β u) u := by
  let p := fun j : Fin 3 ↦ PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) j
  let df : Fin 3 → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    ![σ • (p 1 - p 0),
      u 0 • (-p 2) + (ρ - u 2) • p 0 - p 1,
      u 0 • p 1 + u 1 • p 0 - β • p 2]
  refine hasFDerivAt_euclideanSpace df (fun i ↦ ?_) (fun w i ↦ ?_)
  · fin_cases i
    · exact ((p 1).hasFDerivAt.sub (p 0).hasFDerivAt).const_mul σ
    · refine (((p 0).hasFDerivAt.mul ((hasFDerivAt_const ρ u).sub (p 2).hasFDerivAt)).sub
        (p 1).hasFDerivAt).congr_fderiv ?_
      rw [zero_sub]
      rfl
    · exact ((p 0).hasFDerivAt.mul (p 1).hasFDerivAt).sub ((p 2).hasFDerivAt.const_mul β)
  · fin_cases i <;> simp [df, p] <;> ring

/-- Exact `fderiv` identity `fderiv ℝ (lorenz63Field σ ρ β) u = lorenz63Jacobian σ ρ β u`. -/
theorem fderiv_lorenz63Field (σ ρ β : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (lorenz63Field σ ρ β) u = lorenz63Jacobian σ ρ β u :=
  (hasFDerivAt_lorenz63Field σ ρ β u).fderiv

/-- Fréchet derivative of `lorenz63Jacobian σ ρ β` at `u` is `lorenz63Hessian σ ρ β u`. -/
theorem hasFDerivAt_lorenz63Jacobian (σ ρ β : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (lorenz63Jacobian σ ρ β) (lorenz63Hessian σ ρ β u) u :=
  hasFDerivAt_affine_clm (lorenz63Hessian σ ρ β u) (lorenz63Jacobian σ ρ β 0) u fun x ↦ by
    ext w i
    fin_cases i <;> simp <;> ring

/-- Exact `fderiv` identity `fderiv ℝ (lorenz63Jacobian σ ρ β) u = lorenz63Hessian σ ρ β u`. -/
theorem fderiv_lorenz63Jacobian (σ ρ β : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (lorenz63Jacobian σ ρ β) u = lorenz63Hessian σ ρ β u :=
  (hasFDerivAt_lorenz63Jacobian σ ρ β u).fderiv

/-- Smoothness (`ContDiff ℝ ⊤`) of the 3D Lorenz 63 vector field. -/
theorem contDiff_lorenz63Field (σ ρ β : ℝ) : ContDiff ℝ ⊤ (lorenz63Field σ ρ β) := by
  rw [funext (lorenz63Field_def σ ρ β), contDiff_piLp]
  intro i
  fin_cases i <;> dsimp <;> fun_prop

/-- Canonical Prandtl number $\sigma = 10$ for the 3D Lorenz 63 system (corresponding to the
canonical parameter triple $(\sigma, \rho, \beta) = (10, 28, 8/3)$, which appears in permuted
tuple order $(\rho, \sigma, \beta) = (10, 8/3, 28)$ in the source). -/
def lorenz63Sigma : ℝ := 10

/-- Definitional unfolding lemma for `lorenz63Sigma`. -/
theorem lorenz63Sigma_def : lorenz63Sigma = 10 := rfl

/-- Canonical Rayleigh number $\rho = 28$ for the 3D Lorenz 63 system (corresponding to the
canonical parameter triple $(\sigma, \rho, \beta) = (10, 28, 8/3)$). -/
def lorenz63Rho : ℝ := 28

/-- Definitional unfolding lemma for `lorenz63Rho`. -/
theorem lorenz63Rho_def : lorenz63Rho = 28 := rfl

/-- Canonical geometric factor $\beta = 8/3$ for the 3D Lorenz 63 system (corresponding to the
canonical parameter triple $(\sigma, \rho, \beta) = (10, 28, 8/3)$). -/
def lorenz63Beta : ℝ := 8 / 3

/-- Definitional unfolding lemma for `lorenz63Beta`. -/
theorem lorenz63Beta_def : lorenz63Beta = 8 / 3 := rfl

/-- Origin equilibrium of the 3D Lorenz 63 system for all parameters $(\sigma, \rho, \beta)$. -/
theorem lorenz63Field_zero (σ ρ β : ℝ) : lorenz63Field σ ρ β 0 = 0 := by
  ext i
  fin_cases i <;> simp

/-- Symmetric butterfly equilibria $(\pm\sqrt{\beta(\rho - 1)}, \pm\sqrt{\beta(\rho - 1)},
\rho - 1)$ of the 3D Lorenz 63 system whenever $0 \le \beta(\rho - 1)$, parameterized by sign
`s` with `s ^ 2 = 1`. -/
theorem lorenz63Field_butterfly_eq_zero {σ ρ β : ℝ}
    (h : 0 ≤ β * (ρ - 1)) {s : ℝ} (hs : s ^ 2 = 1) :
    lorenz63Field σ ρ β
      !₂[s * √(β * (ρ - 1)), s * √(β * (ρ - 1)), ρ - 1] = 0 := by
  ext i
  fin_cases i
  · simp
  · simp
  · change (s * √(β * (ρ - 1))) * (s * √(β * (ρ - 1))) - β * (ρ - 1) = 0
    calc
      s * √(β * (ρ - 1)) * (s * √(β * (ρ - 1))) - β * (ρ - 1)
        = s ^ 2 * (√(β * (ρ - 1)) * √(β * (ρ - 1))) - β * (ρ - 1) := by ring
      _ = 1 * (β * (ρ - 1)) - β * (ρ - 1) := by rw [hs, Real.mul_self_sqrt h]
      _ = 0 := by ring

/-- Positive-lobe butterfly equilibrium $(\sqrt{\beta(\rho - 1)}, \sqrt{\beta(\rho - 1)},
\rho - 1)$ of the 3D Lorenz 63 system for $0 \le \beta(\rho - 1)$. -/
theorem lorenz63Field_butterfly_pos_eq_zero {σ ρ β : ℝ} (h : 0 ≤ β * (ρ - 1)) :
    lorenz63Field σ ρ β !₂[√(β * (ρ - 1)), √(β * (ρ - 1)), ρ - 1] = 0 := by
  simpa using lorenz63Field_butterfly_eq_zero (σ := σ) h (s := 1) (by norm_num)

/-- Negative-lobe butterfly equilibrium $(-\sqrt{\beta(\rho - 1)}, -\sqrt{\beta(\rho - 1)},
\rho - 1)$ of the 3D Lorenz 63 system for $0 \le \beta(\rho - 1)$. -/
theorem lorenz63Field_butterfly_neg_eq_zero {σ ρ β : ℝ} (h : 0 ≤ β * (ρ - 1)) :
    lorenz63Field σ ρ β !₂[-√(β * (ρ - 1)), -√(β * (ρ - 1)), ρ - 1] = 0 := by
  simpa using lorenz63Field_butterfly_eq_zero (σ := σ) h (s := -1) (by norm_num)

/-- Non-degenerate butterfly equilibria at the canonical Lorenz 63 parameters
$(\sigma, \rho, \beta) = (10, 28, 8/3)$. -/
theorem lorenz63Field_canonical_butterfly_eq_zero {s : ℝ} (hs : s ^ 2 = 1) :
    lorenz63Field lorenz63Sigma lorenz63Rho lorenz63Beta
      !₂[s * √(lorenz63Beta * (lorenz63Rho - 1)),
        s * √(lorenz63Beta * (lorenz63Rho - 1)), lorenz63Rho - 1] = 0 :=
  lorenz63Field_butterfly_eq_zero (by norm_num [lorenz63Beta, lorenz63Rho]) hs

end Lorenz63

section HyperchaoticChen

/-- Vector field of the 4D hyperchaotic Chen system on `EuclideanSpace ℝ (Fin 4)`, mapping
$(x, y, z, w) \mapsto (a(y - x) + w, x(d - z) + cy, xy - bz, yz + rw)$. -/
def hyperchaoticChenField (a b c d r : ℝ)
    (u : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  !₂[a * (u 1 - u 0) + u 3, u 0 * (d - u 2) + c * u 1,
    u 0 * u 1 - b * u 2, u 1 * u 2 + r * u 3]

/-- Definitional unfolding lemma for `hyperchaoticChenField`. -/
theorem hyperchaoticChenField_def (a b c d r : ℝ) (u : EuclideanSpace ℝ (Fin 4)) :
    hyperchaoticChenField a b c d r u =
      !₂[a * (u 1 - u 0) + u 3, u 0 * (d - u 2) + c * u 1,
        u 0 * u 1 - b * u 2, u 1 * u 2 + r * u 3] :=
  rfl

@[simp, grind =]
theorem hyperchaoticChenField_apply (a b c d r : ℝ)
    (u : EuclideanSpace ℝ (Fin 4)) (i : Fin 4) :
    hyperchaoticChenField a b c d r u i =
      ![a * (u 1 - u 0) + u 3, u 0 * (d - u 2) + c * u 1,
        u 0 * u 1 - b * u 2, u 1 * u 2 + r * u 3] i :=
  rfl

/-- Jacobian of the 4D hyperchaotic Chen vector field at `u`, as a continuous linear map on
`EuclideanSpace ℝ (Fin 4)`. -/
def hyperchaoticChenJacobian (a b c d r : ℝ) (u : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  let _ : FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 4)) :=
    (PiLp.basisFun 2 ℝ (Fin 4)).finiteDimensional_of_finite
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ !₂[a * (v 1 - v 0) + v 3, (d - u 2) * v 0 + c * v 1 - u 0 * v 2,
        u 1 * v 0 + u 0 * v 1 - b * v 2, u 2 * v 1 + u 1 * v 2 + r * v 3]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun s x ↦ by ext i; fin_cases i <;> simp <;> ring }

/-- Definitional unfolding lemma for `hyperchaoticChenJacobian`. -/
theorem hyperchaoticChenJacobian_def (a b c d r : ℝ)
    (u v : EuclideanSpace ℝ (Fin 4)) :
    hyperchaoticChenJacobian a b c d r u v =
      !₂[a * (v 1 - v 0) + v 3, (d - u 2) * v 0 + c * v 1 - u 0 * v 2,
        u 1 * v 0 + u 0 * v 1 - b * v 2, u 2 * v 1 + u 1 * v 2 + r * v 3] :=
  rfl

@[simp, grind =]
theorem hyperchaoticChenJacobian_apply (a b c d r : ℝ)
    (u v : EuclideanSpace ℝ (Fin 4)) (i : Fin 4) :
    hyperchaoticChenJacobian a b c d r u v i =
      ![a * (v 1 - v 0) + v 3, (d - u 2) * v 0 + c * v 1 - u 0 * v 2,
        u 1 * v 0 + u 0 * v 1 - b * v 2, u 2 * v 1 + u 1 * v 2 + r * v 3] i :=
  rfl

/-- Hessian (second Fréchet derivative) of the 4D hyperchaotic Chen vector field at `u`, as a
continuous bilinear map on `EuclideanSpace ℝ (Fin 4)`. -/
def hyperchaoticChenHessian (_a _b _c _d _r : ℝ) (_u : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) →L[ℝ]
      (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) :=
  let _ : FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 4)) :=
    (PiLp.basisFun 2 ℝ (Fin 4)).finiteDimensional_of_finite
  LinearMap.toContinuousLinearMap
    { toFun := fun p ↦
        LinearMap.toContinuousLinearMap
          { toFun := fun v ↦ !₂[0, -(p 2 * v 0 + p 0 * v 2),
              p 1 * v 0 + p 0 * v 1, p 2 * v 1 + p 1 * v 2]
            map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
            map_smul' := fun s x ↦ by ext i; fin_cases i <;> simp <;> ring }
      map_add' := fun x y ↦ by ext z i; fin_cases i <;> simp <;> ring
      map_smul' := fun s x ↦ by ext z i; fin_cases i <;> simp <;> ring }

/-- Definitional unfolding lemma for `hyperchaoticChenHessian`. -/
theorem hyperchaoticChenHessian_def (a b c d r : ℝ)
    (u p v : EuclideanSpace ℝ (Fin 4)) :
    hyperchaoticChenHessian a b c d r u p v =
      !₂[0, -(p 2 * v 0 + p 0 * v 2),
        p 1 * v 0 + p 0 * v 1, p 2 * v 1 + p 1 * v 2] :=
  rfl

@[simp, grind =]
theorem hyperchaoticChenHessian_apply (a b c d r : ℝ)
    (u p v : EuclideanSpace ℝ (Fin 4)) (i : Fin 4) :
    hyperchaoticChenHessian a b c d r u p v i =
      ![0, -(p 2 * v 0 + p 0 * v 2),
        p 1 * v 0 + p 0 * v 1, p 2 * v 1 + p 1 * v 2] i :=
  rfl

/-- Fréchet derivative of `hyperchaoticChenField a b c d r` at `u` is
`hyperchaoticChenJacobian a b c d r u`. -/
theorem hasFDerivAt_hyperchaoticChenField (a b c d r : ℝ)
    (u : EuclideanSpace ℝ (Fin 4)) :
    HasFDerivAt (hyperchaoticChenField a b c d r)
      (hyperchaoticChenJacobian a b c d r u) u := by
  let p := fun j : Fin 4 ↦ PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 ↦ ℝ) j
  let df : Fin 4 → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
    ![a • (p 1 - p 0) + p 3,
      u 0 • (-p 2) + (d - u 2) • p 0 + c • p 1,
      u 0 • p 1 + u 1 • p 0 - b • p 2,
      u 1 • p 2 + u 2 • p 1 + r • p 3]
  refine hasFDerivAt_euclideanSpace df (fun i ↦ ?_) (fun v i ↦ ?_)
  · fin_cases i
    · exact ((p 1).hasFDerivAt.sub (p 0).hasFDerivAt).const_mul a |>.add (p 3).hasFDerivAt
    · refine (((p 0).hasFDerivAt.mul ((hasFDerivAt_const d u).sub (p 2).hasFDerivAt)).add
        ((p 1).hasFDerivAt.const_mul c)).congr_fderiv ?_
      rw [zero_sub]
      rfl
    · exact ((p 0).hasFDerivAt.mul (p 1).hasFDerivAt).sub ((p 2).hasFDerivAt.const_mul b)
    · exact ((p 1).hasFDerivAt.mul (p 2).hasFDerivAt).add ((p 3).hasFDerivAt.const_mul r)
  · fin_cases i <;> simp [df, p] <;> ring

/-- Exact `fderiv` identity
`fderiv ℝ (hyperchaoticChenField a b c d r) u = hyperchaoticChenJacobian a b c d r u`. -/
theorem fderiv_hyperchaoticChenField (a b c d r : ℝ)
    (u : EuclideanSpace ℝ (Fin 4)) :
    fderiv ℝ (hyperchaoticChenField a b c d r) u =
      hyperchaoticChenJacobian a b c d r u :=
  (hasFDerivAt_hyperchaoticChenField a b c d r u).fderiv

/-- Fréchet derivative of `hyperchaoticChenJacobian a b c d r` at `u` is
`hyperchaoticChenHessian a b c d r u`. -/
theorem hasFDerivAt_hyperchaoticChenJacobian (a b c d r : ℝ)
    (u : EuclideanSpace ℝ (Fin 4)) :
    HasFDerivAt (hyperchaoticChenJacobian a b c d r)
      (hyperchaoticChenHessian a b c d r u) u :=
  hasFDerivAt_affine_clm (hyperchaoticChenHessian a b c d r u)
    (hyperchaoticChenJacobian a b c d r 0) u fun x ↦ by
    ext v i
    fin_cases i <;> simp <;> ring

/-- Exact `fderiv` identity
`fderiv ℝ (hyperchaoticChenJacobian a b c d r) u = hyperchaoticChenHessian a b c d r u`. -/
theorem fderiv_hyperchaoticChenJacobian (a b c d r : ℝ)
    (u : EuclideanSpace ℝ (Fin 4)) :
    fderiv ℝ (hyperchaoticChenJacobian a b c d r) u =
      hyperchaoticChenHessian a b c d r u :=
  (hasFDerivAt_hyperchaoticChenJacobian a b c d r u).fderiv

/-- Smoothness (`ContDiff ℝ ⊤`) of the 4D hyperchaotic Chen vector field. -/
theorem contDiff_hyperchaoticChenField (a b c d r : ℝ) :
    ContDiff ℝ ⊤ (hyperchaoticChenField a b c d r) := by
  rw [funext (hyperchaoticChenField_def a b c d r), contDiff_piLp]
  intro i
  fin_cases i <;> dsimp <;> fun_prop

/-- Hyperchaotic Chen parameter $a = 35$. -/
def chenA : ℝ := 35

/-- Definitional unfolding lemma for `chenA`. -/
theorem chenA_def : chenA = 35 := rfl

/-- Hyperchaotic Chen parameter $b = 3$. -/
def chenB : ℝ := 3

/-- Definitional unfolding lemma for `chenB`. -/
theorem chenB_def : chenB = 3 := rfl

/-- Hyperchaotic Chen parameter $c = 12$. -/
def chenC : ℝ := 12

/-- Definitional unfolding lemma for `chenC`. -/
theorem chenC_def : chenC = 12 := rfl

/-- Hyperchaotic Chen parameter $d = 7$. -/
def chenD : ℝ := 7

/-- Definitional unfolding lemma for `chenD`. -/
theorem chenD_def : chenD = 7 := rfl

/-- Hyperchaotic Chen parameter $r = 0.58$. -/
def chenR : ℝ := 0.58

/-- Definitional unfolding lemma for `chenR`. -/
theorem chenR_def : chenR = 0.58 := rfl

/-- Origin equilibrium of the 4D hyperchaotic Chen system for all parameters $(a, b, c, d, r)$. -/
theorem hyperchaoticChenField_zero (a b c d r : ℝ) :
    hyperchaoticChenField a b c d r 0 = 0 := by
  ext i
  fin_cases i <;> simp

/-- Non-degeneracy witness showing the 4D hyperchaotic Chen vector field is non-zero away from
equilibrium at the canonical hyperchaotic parameter values. -/
theorem hyperchaoticChenField_ne_zero_witness :
    hyperchaoticChenField chenA chenB chenC chenD chenR !₂[1, 1, 1, 1] ≠ 0 := by
  intro h
  have h0 := congr_fun (congr_arg WithLp.ofLp h) 0
  norm_num [chenA] at h0

/-- Non-degeneracy witness showing the 4D hyperchaotic Chen Jacobian is non-zero at the canonical
hyperchaotic parameter values. -/
theorem hyperchaoticChenJacobian_ne_zero :
    hyperchaoticChenJacobian chenA chenB chenC chenD chenR 0 ≠ 0 := by
  intro h
  have h0 := congr_fun (congr_arg WithLp.ofLp (DFunLike.congr_fun h !₂[1, 0, 0, 0])) 0
  norm_num [chenA] at h0

/-- Non-degeneracy witness showing the 4D hyperchaotic Chen Hessian is non-zero (genuinely
nonlinear) at the canonical hyperchaotic parameter values. -/
theorem hyperchaoticChenHessian_ne_zero :
    hyperchaoticChenHessian chenA chenB chenC chenD chenR 0 ≠ 0 := by
  intro h
  have h2 := congr_fun
    (congr_arg WithLp.ofLp
      (DFunLike.congr_fun (DFunLike.congr_fun h !₂[1, 0, 0, 0]) !₂[0, 1, 0, 0]))
    2
  norm_num at h2

end HyperchaoticChen

section Lorenz96

/-- Vector field of the $d$-dimensional periodic Lorenz 96 system on `EuclideanSpace ℝ (Fin d)`
with forcing `F`, defined at coordinate `i` by $(x_{i+1} - x_{i-2}) x_{i-1} - x_i + F$ with
periodic indexing modulo `d`. -/
def lorenz96Field (d : ℕ) [NeZero d] (F : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦
    (u ⟨(i.1 + 1) % d, Nat.mod_lt _ (NeZero.pos d)⟩ -
      u ⟨(i.1 + d - 2) % d, Nat.mod_lt _ (NeZero.pos d)⟩) *
      u ⟨(i.1 + d - 1) % d, Nat.mod_lt _ (NeZero.pos d)⟩ - u i + F

/-- Definitional unfolding lemma for `lorenz96Field`. -/
theorem lorenz96Field_def (d : ℕ) [NeZero d] (F : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) :
    lorenz96Field d F u = WithLp.toLp 2 fun i ↦
      (u ⟨(i.1 + 1) % d, Nat.mod_lt _ (NeZero.pos d)⟩ -
        u ⟨(i.1 + d - 2) % d, Nat.mod_lt _ (NeZero.pos d)⟩) *
        u ⟨(i.1 + d - 1) % d, Nat.mod_lt _ (NeZero.pos d)⟩ - u i + F :=
  rfl

@[simp, grind =]
theorem lorenz96Field_apply (d : ℕ) [NeZero d] (F : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    lorenz96Field d F u i =
      (u ⟨(i.1 + 1) % d, Nat.mod_lt _ (NeZero.pos d)⟩ -
        u ⟨(i.1 + d - 2) % d, Nat.mod_lt _ (NeZero.pos d)⟩) *
        u ⟨(i.1 + d - 1) % d, Nat.mod_lt _ (NeZero.pos d)⟩ - u i + F :=
  rfl

/-- Jacobian of the $d$-dimensional periodic Lorenz 96 vector field at `u`, as a continuous
linear map on `EuclideanSpace ℝ (Fin d)`. -/
def lorenz96Jacobian (d : ℕ) [NeZero d] (u : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  let _ : FiniteDimensional ℝ (EuclideanSpace ℝ (Fin d)) :=
    (PiLp.basisFun 2 ℝ (Fin d)).finiteDimensional_of_finite
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 fun i ↦
        (v ⟨(i.1 + 1) % d, Nat.mod_lt _ (NeZero.pos d)⟩ -
          v ⟨(i.1 + d - 2) % d, Nat.mod_lt _ (NeZero.pos d)⟩) *
          u ⟨(i.1 + d - 1) % d, Nat.mod_lt _ (NeZero.pos d)⟩ +
        (u ⟨(i.1 + 1) % d, Nat.mod_lt _ (NeZero.pos d)⟩ -
          u ⟨(i.1 + d - 2) % d, Nat.mod_lt _ (NeZero.pos d)⟩) *
          v ⟨(i.1 + d - 1) % d, Nat.mod_lt _ (NeZero.pos d)⟩ - v i
      map_add' := fun x y ↦ by ext i; simp; ring
      map_smul' := fun c x ↦ by ext i; simp; ring }

/-- Definitional unfolding lemma for `lorenz96Jacobian`. -/
theorem lorenz96Jacobian_def (d : ℕ) [NeZero d] (u v : EuclideanSpace ℝ (Fin d)) :
    lorenz96Jacobian d u v = WithLp.toLp 2 fun i ↦
      (v ⟨(i.1 + 1) % d, Nat.mod_lt _ (NeZero.pos d)⟩ -
        v ⟨(i.1 + d - 2) % d, Nat.mod_lt _ (NeZero.pos d)⟩) *
        u ⟨(i.1 + d - 1) % d, Nat.mod_lt _ (NeZero.pos d)⟩ +
      (u ⟨(i.1 + 1) % d, Nat.mod_lt _ (NeZero.pos d)⟩ -
        u ⟨(i.1 + d - 2) % d, Nat.mod_lt _ (NeZero.pos d)⟩) *
        v ⟨(i.1 + d - 1) % d, Nat.mod_lt _ (NeZero.pos d)⟩ - v i :=
  rfl

@[simp, grind =]
theorem lorenz96Jacobian_apply (d : ℕ) [NeZero d]
    (u v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    lorenz96Jacobian d u v i =
      (v ⟨(i.1 + 1) % d, Nat.mod_lt _ (NeZero.pos d)⟩ -
        v ⟨(i.1 + d - 2) % d, Nat.mod_lt _ (NeZero.pos d)⟩) *
        u ⟨(i.1 + d - 1) % d, Nat.mod_lt _ (NeZero.pos d)⟩ +
      (u ⟨(i.1 + 1) % d, Nat.mod_lt _ (NeZero.pos d)⟩ -
        u ⟨(i.1 + d - 2) % d, Nat.mod_lt _ (NeZero.pos d)⟩) *
        v ⟨(i.1 + d - 1) % d, Nat.mod_lt _ (NeZero.pos d)⟩ - v i :=
  rfl

/-- Constant Hessian (second Fréchet derivative) of the $d$-dimensional periodic Lorenz 96
vector field, as a continuous bilinear map on `EuclideanSpace ℝ (Fin d)`. -/
def lorenz96Hessian (d : ℕ) [NeZero d] :
    EuclideanSpace ℝ (Fin d) →L[ℝ]
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
  let _ : FiniteDimensional ℝ (EuclideanSpace ℝ (Fin d)) :=
    (PiLp.basisFun 2 ℝ (Fin d)).finiteDimensional_of_finite
  LinearMap.toContinuousLinearMap
    { toFun := fun p ↦
        LinearMap.toContinuousLinearMap
          { toFun := fun v ↦ WithLp.toLp 2 fun i ↦
              (v ⟨(i.1 + 1) % d, Nat.mod_lt _ (NeZero.pos d)⟩ -
                v ⟨(i.1 + d - 2) % d, Nat.mod_lt _ (NeZero.pos d)⟩) *
                p ⟨(i.1 + d - 1) % d, Nat.mod_lt _ (NeZero.pos d)⟩ +
              (p ⟨(i.1 + 1) % d, Nat.mod_lt _ (NeZero.pos d)⟩ -
                p ⟨(i.1 + d - 2) % d, Nat.mod_lt _ (NeZero.pos d)⟩) *
                v ⟨(i.1 + d - 1) % d, Nat.mod_lt _ (NeZero.pos d)⟩
            map_add' := fun x y ↦ by ext i; simp; ring
            map_smul' := fun c x ↦ by ext i; simp; ring }
      map_add' := fun x y ↦ by ext z i; simp; ring
      map_smul' := fun c x ↦ by ext z i; simp; ring }

/-- Definitional unfolding lemma for `lorenz96Hessian`. -/
theorem lorenz96Hessian_def (d : ℕ) [NeZero d]
    (p v : EuclideanSpace ℝ (Fin d)) :
    lorenz96Hessian d p v = WithLp.toLp 2 fun i ↦
      (v ⟨(i.1 + 1) % d, Nat.mod_lt _ (NeZero.pos d)⟩ -
        v ⟨(i.1 + d - 2) % d, Nat.mod_lt _ (NeZero.pos d)⟩) *
        p ⟨(i.1 + d - 1) % d, Nat.mod_lt _ (NeZero.pos d)⟩ +
      (p ⟨(i.1 + 1) % d, Nat.mod_lt _ (NeZero.pos d)⟩ -
        p ⟨(i.1 + d - 2) % d, Nat.mod_lt _ (NeZero.pos d)⟩) *
        v ⟨(i.1 + d - 1) % d, Nat.mod_lt _ (NeZero.pos d)⟩ :=
  rfl

@[simp, grind =]
theorem lorenz96Hessian_apply (d : ℕ) [NeZero d]
    (p v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    lorenz96Hessian d p v i =
      (v ⟨(i.1 + 1) % d, Nat.mod_lt _ (NeZero.pos d)⟩ -
        v ⟨(i.1 + d - 2) % d, Nat.mod_lt _ (NeZero.pos d)⟩) *
        p ⟨(i.1 + d - 1) % d, Nat.mod_lt _ (NeZero.pos d)⟩ +
      (p ⟨(i.1 + 1) % d, Nat.mod_lt _ (NeZero.pos d)⟩ -
        p ⟨(i.1 + d - 2) % d, Nat.mod_lt _ (NeZero.pos d)⟩) *
        v ⟨(i.1 + d - 1) % d, Nat.mod_lt _ (NeZero.pos d)⟩ :=
  rfl

/-- Fréchet derivative of `lorenz96Field d F` at `u` is `lorenz96Jacobian d u`. -/
theorem hasFDerivAt_lorenz96Field (d : ℕ) [NeZero d] (F : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (lorenz96Field d F) (lorenz96Jacobian d u) u := by
  let p := fun j : Fin d ↦ PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) j
  let ip1 := fun i : Fin d ↦ (⟨(i.1 + 1) % d, Nat.mod_lt _ (NeZero.pos d)⟩ : Fin d)
  let im1 := fun i : Fin d ↦ (⟨(i.1 + d - 1) % d, Nat.mod_lt _ (NeZero.pos d)⟩ : Fin d)
  let im2 := fun i : Fin d ↦ (⟨(i.1 + d - 2) % d, Nat.mod_lt _ (NeZero.pos d)⟩ : Fin d)
  let df : Fin d → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := fun i ↦
    (u (ip1 i) - u (im2 i)) • p (im1 i) + u (im1 i) • (p (ip1 i) - p (im2 i)) - p i
  refine hasFDerivAt_euclideanSpace df (fun i ↦ ?_) (fun w i ↦ ?_)
  · exact ((((p (ip1 i)).hasFDerivAt.sub (p (im2 i)).hasFDerivAt).mul
      (p (im1 i)).hasFDerivAt).sub (p i).hasFDerivAt).add_const F
  · simp [df, p]
    ring

/-- Exact `fderiv` identity `fderiv ℝ (lorenz96Field d F) u = lorenz96Jacobian d u`. -/
theorem fderiv_lorenz96Field (d : ℕ) [NeZero d] (F : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (lorenz96Field d F) u = lorenz96Jacobian d u :=
  (hasFDerivAt_lorenz96Field d F u).fderiv

/-- Fréchet derivative of `lorenz96Jacobian d` at `u` is the constant bilinear map
`lorenz96Hessian d`. -/
theorem hasFDerivAt_lorenz96Jacobian (d : ℕ) [NeZero d]
    (u : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (lorenz96Jacobian d) (lorenz96Hessian d) u :=
  hasFDerivAt_affine_clm (lorenz96Hessian d)
    (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) u fun x ↦ by
    ext w i
    simp [sub_eq_add_neg]

/-- Exact `fderiv` identity `fderiv ℝ (lorenz96Jacobian d) u = lorenz96Hessian d`. -/
theorem fderiv_lorenz96Jacobian (d : ℕ) [NeZero d]
    (u : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (lorenz96Jacobian d) u = lorenz96Hessian d :=
  (hasFDerivAt_lorenz96Jacobian d u).fderiv

/-- Smoothness (`ContDiff ℝ ⊤`) of the $d$-dimensional periodic Lorenz 96 vector field. -/
theorem contDiff_lorenz96Field (d : ℕ) [NeZero d] (F : ℝ) :
    ContDiff ℝ ⊤ (lorenz96Field d F) := by
  rw [funext (lorenz96Field_def d F), contDiff_piLp]
  intro i
  fun_prop

/-- Dimension $d = 6$ of the periodic Lorenz 96 benchmark lattice. -/
def lorenz96Dim : ℕ := 6

/-- Definitional unfolding lemma for `lorenz96Dim`. -/
theorem lorenz96Dim_def : lorenz96Dim = 6 := rfl

/-- Constant forcing parameter $F = 10$ of the periodic Lorenz 96 benchmark. -/
def lorenz96Force : ℝ := 10

/-- Definitional unfolding lemma for `lorenz96Force`. -/
theorem lorenz96Force_def : lorenz96Force = 10 := rfl

/-- Homogeneous equilibrium $x_i = F$ of the $d$-dimensional periodic Lorenz 96 system. -/
theorem lorenz96Field_const_force (d : ℕ) [NeZero d] (F : ℝ) :
    lorenz96Field d F (WithLp.toLp 2 fun _ : Fin d ↦ F) = 0 := by
  ext i
  simp

/-- Verification of periodic boundary indices $(i + 1) \bmod 6$, $(i + 6 - 1) \bmod 6$, and
$(i + 6 - 2) \bmod 6$ across all lattice sites $i \in \{0, \dots, 5\}$ for $d = 6$, together
with explicit boundary formulas at $i = 0$ and $i = 5$. -/
theorem lorenz96_dim_six_periodic_indices (u : EuclideanSpace ℝ (Fin 6)) :
    lorenz96Field 6 lorenz96Force u 0 = (u 1 - u 4) * u 5 - u 0 + lorenz96Force ∧
    lorenz96Field 6 lorenz96Force u 5 = (u 0 - u 3) * u 4 - u 5 + lorenz96Force ∧
    (∀ i : Fin 6,
      ((i.1 + 1) % 6 < 6) ∧ ((i.1 + 6 - 1) % 6 < 6) ∧ ((i.1 + 6 - 2) % 6 < 6)) := by
  refine ⟨?_, ?_, ?_⟩
  · rfl
  · rfl
  · decide

/-- Non-degeneracy witness showing the 6D Lorenz 96 vector field with forcing $F = 10$ is non-zero
at the origin. -/
theorem lorenz96Field_dim_six_ne_zero :
    lorenz96Field 6 lorenz96Force 0 ≠ 0 := by
  intro h
  have h0 := congr_fun (congr_arg WithLp.ofLp h) 0
  simp [lorenz96Force] at h0

end Lorenz96

end

end Papers.arxiv_2605_14405
