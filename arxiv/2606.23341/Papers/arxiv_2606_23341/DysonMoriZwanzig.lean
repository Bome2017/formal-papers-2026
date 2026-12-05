module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fan Wang, Peter Benner, Jan Heiland,
   "Partial Observation of Linear Systems with the Mori-Zwanzig Formalism", arXiv:2606.23341,
   https://arxiv.org/abs/2606.23341, DOI: https://doi.org/10.1002/pamm.70222. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.Dynamics.Semigroup.Koopman
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TauCeti.Analysis.Matrix.Normed

import PaperLib.Analysis.ODE.ParametricLinear
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# The Dyson Identity and the Mori–Zwanzig Operator Formalism

This module formalizes the mathematical foundations of the Mori–Zwanzig (MZ) formalism from Section
2 of Wang, Benner, and Heiland, *Partial Observation of Linear Systems with the Mori-Zwanzig
Formalism* (`arXiv:2606.23341`, `sections/mz_formalism.tex`):

1. **Autonomous flow, observables, and the Liouville operator**: for a vector field `R : E → E` and
   an observable `ψ : E → F`, the Liouville operator
   `Papers.arxiv_2606_23341.liouvilleOp R ψ ξ = fderiv ℝ ψ ξ (R ξ)` captures the directional
   derivative of `ψ` along `R`, satisfies the chain rule along autonomous trajectories, agrees with
   the Hilbert-space gradient inner product `⟪gradient ψ ξ, R ξ⟫_ℝ` and its Euclidean coordinate
   expansion for scalar observables, and matches the Koopman generator on observable semigroups.
2. **Dyson identity and Mori–Zwanzig operator decomposition**: in any real Banach algebra `B`, the
   Duhamel / Dyson identity (`Papers.arxiv_2606_23341.dyson_identity`) splits `exp (t • (A + C))`
   via `exp (t • C)` and an operator-valued convolution integral. Applying this to the complementary
   projection decomposition `L = P * L + (1 - P) * L` yields the Mori–Zwanzig operator identity
   (`Papers.arxiv_2606_23341.mz_identity`), its time derivative
   (`Papers.arxiv_2606_23341.hasDerivAt_exp_smul_mz`), and the Generalized Langevin Equation
   (`Papers.arxiv_2606_23341.hasDerivAt_eval_exp_smul_mz` and
   `Papers.arxiv_2606_23341.hasDerivAt_eval_exp_smul_gle`) with explicit Markovian, memory kernel,
   and orthogonal-noise terms.
3. **Concrete non-commuting witness**: an explicit `2 × 2` real matrix generator and rank-one
   projection pair verifying non-commutativity, projection idempotence, the Mori–Zwanzig operator
   identity, and closed-form noise evaluation.

## Main declarations

* `Papers.arxiv_2606_23341.liouvilleOp`: directional derivative `fderiv ℝ ψ ξ (R ξ)` of an
  observable along an autonomous vector field `R`, with `Papers.arxiv_2606_23341.liouvilleOp_def`,
  `Papers.arxiv_2606_23341.liouvilleOp_apply`, `Papers.arxiv_2606_23341.liouvilleOp_const`,
  `Papers.arxiv_2606_23341.liouvilleOp_add`, `Papers.arxiv_2606_23341.liouvilleOp_sub`,
  `Papers.arxiv_2606_23341.liouvilleOp_neg`, `Papers.arxiv_2606_23341.liouvilleOp_smul`,
  `Papers.arxiv_2606_23341.liouvilleOp_comp_clm`,
  `Papers.arxiv_2606_23341.liouvilleOp_pi_apply`, and
  `Papers.arxiv_2606_23341.liouvilleOp_apply_pi`.
* `Papers.arxiv_2606_23341.liouvilleOp_eq_inner_gradient`,
  `Papers.arxiv_2606_23341.liouvilleOp_eq_inner_right_gradient`,
  `Papers.arxiv_2606_23341.fderiv_single_eq_gradient`,
  `Papers.arxiv_2606_23341.liouvilleOp_euclidean_eq_sum`,
  `Papers.arxiv_2606_23341.liouvilleOp_euclidean_eq_sum_gradient`: Hilbert-space gradient inner
  product and Euclidean coordinate-sum formulas for scalar observables.
* `Papers.arxiv_2606_23341.hasDerivAt_comp_autonomousFlow`,
  `Papers.arxiv_2606_23341.hasDerivAt_comp_autonomousFlow_gradient`,
  `Papers.arxiv_2606_23341.hasDerivAt_koopmanOp_autonomous`,
  `Papers.arxiv_2606_23341.hasKoopmanGenerator_liouvilleOp`,
  `Papers.arxiv_2606_23341.koopmanOp_eq_exp_smul_of_autonomous`,
  `Papers.arxiv_2606_23341.observableOrbit_eq_exp_smul`,
  `Papers.arxiv_2606_23341.koopmanOp_eq_eval_exp_smul`,
  `Papers.arxiv_2606_23341.hasDerivAt_eval_exp_smul_liouvilleOp`: chain rule along autonomous
  flows and Koopman semigroup generator characterizations.
* `Papers.arxiv_2606_23341.dyson_identity`: Dyson perturbation formula for exponentials in a real
  Banach algebra.
* `Papers.arxiv_2606_23341.mzOrthProj`: complementary projection `1 - P`, with
  `Papers.arxiv_2606_23341.mzOrthProj_def`, `Papers.arxiv_2606_23341.mzOrthProj_apply`,
  `Papers.arxiv_2606_23341.isIdempotentElem_mzOrthProj`,
  `Papers.arxiv_2606_23341.mul_mzOrthProj_eq_zero`,
  `Papers.arxiv_2606_23341.mzOrthProj_mul_eq_zero`, `Papers.arxiv_2606_23341.add_mzOrthProj`,
  `Papers.arxiv_2606_23341.mzOrthProj_add`, and
  `Papers.arxiv_2606_23341.mul_add_mzOrthProj_mul`.
* `Papers.arxiv_2606_23341.mzMarkovianOp`, `Papers.arxiv_2606_23341.mzMemoryKernelOp`,
  `Papers.arxiv_2606_23341.mzMemoryOp`, `Papers.arxiv_2606_23341.mzNoiseOp`: named operator
  components of the Mori–Zwanzig decomposition, with `Papers.arxiv_2606_23341.mzMarkovianOp_def`,
  `Papers.arxiv_2606_23341.mzMarkovianOp_apply`, `Papers.arxiv_2606_23341.mzMarkovianOp_zero`,
  `Papers.arxiv_2606_23341.mzMemoryKernelOp_def`,
  `Papers.arxiv_2606_23341.mzMemoryKernelOp_apply`,
  `Papers.arxiv_2606_23341.mzMemoryKernelOp_zero`, `Papers.arxiv_2606_23341.mzMemoryOp_def`,
  `Papers.arxiv_2606_23341.mzMemoryOp_apply`, `Papers.arxiv_2606_23341.mzMemoryOp_zero`,
  `Papers.arxiv_2606_23341.mzNoiseOp_def`, `Papers.arxiv_2606_23341.mzNoiseOp_apply`,
  `Papers.arxiv_2606_23341.mzNoiseOp_zero`,
  `Papers.arxiv_2606_23341.continuous_mzMemoryKernelOp`, and
  `Papers.arxiv_2606_23341.continuous_mzMemory_integrand`.
* `Papers.arxiv_2606_23341.mz_identity`, `Papers.arxiv_2606_23341.exp_smul_mul_eq_mz`,
  `Papers.arxiv_2606_23341.mzMarkovianOp_add_mzMemoryOp_add_mzNoiseOp`,
  `Papers.arxiv_2606_23341.hasDerivAt_exp_smul_mz_ops`,
  `Papers.arxiv_2606_23341.hasDerivAt_exp_smul_mz`: the Mori–Zwanzig operator identity and its
  time derivative.
* `Papers.arxiv_2606_23341.hasDerivAt_eval_exp_smul_mz`,
  `Papers.arxiv_2606_23341.eval_mzMemoryOp_eq_integral`,
  `Papers.arxiv_2606_23341.hasDerivAt_eval_exp_smul_gle`: the Generalized Langevin Equation on
  real Banach spaces.
* `Papers.arxiv_2606_23341.mzProjFinTwo`, `Papers.arxiv_2606_23341.mzGenFinTwo`,
  `Papers.arxiv_2606_23341.mzProjFinTwo_def`, `Papers.arxiv_2606_23341.mzProjFinTwo_apply`,
  `Papers.arxiv_2606_23341.mzGenFinTwo_def`, `Papers.arxiv_2606_23341.mzGenFinTwo_apply`,
  `Papers.arxiv_2606_23341.isIdempotentElem_mzProjFinTwo`,
  `Papers.arxiv_2606_23341.isIdempotentElem_mzOrthProj_mzProjFinTwo`,
  `Papers.arxiv_2606_23341.mzProjFinTwo_mul_mzGenFinTwo_ne`,
  `Papers.arxiv_2606_23341.mz_identity_finTwo`,
  `Papers.arxiv_2606_23341.mzOrthProj_mul_mzGenFinTwo_sq`,
  `Papers.arxiv_2606_23341.mzNoiseOp_finTwo`: non-commuting `2 × 2` real matrix witness.

## Source correspondence

- Specification file: `sections/mz_formalism.tex`.
- Autonomous ODE and observable chain rule (`sections/mz_formalism.tex:11-27`):
  `Papers.arxiv_2606_23341.hasDerivAt_comp_autonomousFlow`,
  `Papers.arxiv_2606_23341.hasDerivAt_comp_autonomousFlow_gradient`.
- Liouville operator and vector observables (`sections/mz_formalism.tex:29-37`):
  `Papers.arxiv_2606_23341.liouvilleOp`,
  `Papers.arxiv_2606_23341.liouvilleOp_eq_inner_gradient`,
  `Papers.arxiv_2606_23341.liouvilleOp_euclidean_eq_sum`,
  `Papers.arxiv_2606_23341.liouvilleOp_pi_apply`,
  `Papers.arxiv_2606_23341.hasDerivAt_koopmanOp_autonomous`,
  `Papers.arxiv_2606_23341.hasKoopmanGenerator_liouvilleOp`,
  `Papers.arxiv_2606_23341.koopmanOp_eq_exp_smul_of_autonomous`,
  `Papers.arxiv_2606_23341.observableOrbit_eq_exp_smul`,
  `Papers.arxiv_2606_23341.koopmanOp_eq_eval_exp_smul`.
- Dyson identity and projection splitting (`sections/mz_formalism.tex:39-46`):
  `Papers.arxiv_2606_23341.dyson_identity`, `Papers.arxiv_2606_23341.mzOrthProj`,
  `Papers.arxiv_2606_23341.isIdempotentElem_mzOrthProj`,
  `Papers.arxiv_2606_23341.mul_mzOrthProj_eq_zero`,
  `Papers.arxiv_2606_23341.mzOrthProj_mul_eq_zero`.
- `\label{eq:MZ_identity}` (`sections/mz_formalism.tex:49`):
  `Papers.arxiv_2606_23341.mz_identity`.
- Time derivative of `\label{eq:MZ_identity}` (`sections/mz_formalism.tex:52-55`):
  `Papers.arxiv_2606_23341.hasDerivAt_exp_smul_mz_ops`,
  `Papers.arxiv_2606_23341.hasDerivAt_exp_smul_mz`.
- `\label{eq:MZ_GLE}` and Markovian / memory kernel / noise decomposition
  (`sections/mz_formalism.tex:59-78`): `Papers.arxiv_2606_23341.mzMarkovianOp`,
  `Papers.arxiv_2606_23341.mzMemoryKernelOp`, `Papers.arxiv_2606_23341.mzMemoryOp`,
  `Papers.arxiv_2606_23341.mzNoiseOp`, `Papers.arxiv_2606_23341.hasDerivAt_eval_exp_smul_mz`,
  `Papers.arxiv_2606_23341.eval_mzMemoryOp_eq_integral`,
  `Papers.arxiv_2606_23341.hasDerivAt_eval_exp_smul_gle`.

## Formalization notes

* In `sections/mz_formalism.tex` (line 26), the chain rule for a vector-valued observable
  $\boldsymbol{\psi}$ is written with a dot `∇_x ψ(x(t)) · x'(t)`; for vector-valued `ψ : E → F`,
  this is formalized as the Fréchet derivative evaluation `fderiv ℝ ψ (x t) (x' t)` (reducing to the
  inner product `⟪gradient ψ (x t), R (x t)⟫_ℝ` for scalar observables `ψ : H → ℝ` on a real Hilbert
  space).
* In `sections/mz_formalism.tex` (lines 33-78), the Koopman semigroup `e^{tL}` and Dyson identity
  are stated for the differential operator `L` on `C^∞(X)`; here the operator exponential identities
  are formalized rigorously in any real Banach algebra `B` and for bounded linear operators
  `L, P : X →L[ℝ] X` on any real Banach space `X`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2606_23341

open Set intervalIntegral
open scoped InnerProductSpace Matrix Matrix.Norms.Operator Topology

/-! ### 1. Autonomous Flow, Observables, and the Liouville Operator -/

section Liouville

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The **Liouville operator** associated with an autonomous vector field `R : E → E`, acting on
an observable `ψ : E → F` by directional differentiation along `R`:
`liouvilleOp R ψ ξ = fderiv ℝ ψ ξ (R ξ)`. -/
def liouvilleOp (R : E → E) (ψ : E → F) (ξ : E) : F :=
  fderiv ℝ ψ ξ (R ξ)

/-- Function-level definitional equality for `Papers.arxiv_2606_23341.liouvilleOp`. -/
theorem liouvilleOp_def (R : E → E) (ψ : E → F) :
    liouvilleOp R ψ = fun ξ ↦ fderiv ℝ ψ ξ (R ξ) :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2606_23341.liouvilleOp`. -/
@[simp, grind =]
theorem liouvilleOp_apply (R : E → E) (ψ : E → F) (ξ : E) :
    liouvilleOp R ψ ξ = fderiv ℝ ψ ξ (R ξ) :=
  rfl

/-- The Liouville operator annihilates constant observables. -/
theorem liouvilleOp_const (R : E → E) (c : F) (ξ : E) :
    liouvilleOp R (fun _ ↦ c) ξ = 0 := by
  simp [liouvilleOp_apply]

/-- Additivity of `Papers.arxiv_2606_23341.liouvilleOp` at points where both observables are
Fréchet differentiable. -/
theorem liouvilleOp_add {R : E → E} {ψ₁ ψ₂ : E → F} {ξ : E}
    (h₁ : DifferentiableAt ℝ ψ₁ ξ) (h₂ : DifferentiableAt ℝ ψ₂ ξ) :
    liouvilleOp R (ψ₁ + ψ₂) ξ = liouvilleOp R ψ₁ ξ + liouvilleOp R ψ₂ ξ := by
  simp only [liouvilleOp_apply, fderiv_add h₁ h₂, add_apply]

/-- Linearity with respect to subtraction for `Papers.arxiv_2606_23341.liouvilleOp` at points of
differentiability. -/
theorem liouvilleOp_sub {R : E → E} {ψ₁ ψ₂ : E → F} {ξ : E}
    (h₁ : DifferentiableAt ℝ ψ₁ ξ) (h₂ : DifferentiableAt ℝ ψ₂ ξ) :
    liouvilleOp R (ψ₁ - ψ₂) ξ = liouvilleOp R ψ₁ ξ - liouvilleOp R ψ₂ ξ := by
  simp only [liouvilleOp_apply, fderiv_sub h₁ h₂, sub_apply]

/-- Negation commutes with `Papers.arxiv_2606_23341.liouvilleOp` at points of differentiability.
-/
theorem liouvilleOp_neg {R : E → E} {ψ : E → F} {ξ : E}
    (hψ : DifferentiableAt ℝ ψ ξ) :
    liouvilleOp R (-ψ) ξ = -liouvilleOp R ψ ξ := by
  simp only [liouvilleOp_apply, hψ.hasFDerivAt.neg.fderiv, neg_apply]

/-- Scalar homogeneity of `Papers.arxiv_2606_23341.liouvilleOp` at points of differentiability. -/
theorem liouvilleOp_smul {R : E → E} {ψ : E → F} {ξ : E}
    (hψ : DifferentiableAt ℝ ψ ξ) (c : ℝ) :
    liouvilleOp R (c • ψ) ξ = c • liouvilleOp R ψ ξ := by
  simp only [liouvilleOp_apply, fderiv_const_smul hψ c, smul_apply]

/-- Post-composition with a continuous linear map `T : F →L[ℝ] G` intertwines with
`Papers.arxiv_2606_23341.liouvilleOp` at points of differentiability. -/
theorem liouvilleOp_comp_clm {R : E → E} {ψ : E → F} {ξ : E}
    (T : F →L[ℝ] G) (hψ : DifferentiableAt ℝ ψ ξ) :
    liouvilleOp R (fun x ↦ T (ψ x)) ξ = T (liouvilleOp R ψ ξ) := by
  have hcomp : HasFDerivAt (fun x ↦ T (ψ x)) (T.comp (fderiv ℝ ψ ξ)) ξ :=
    T.hasFDerivAt.comp ξ hψ.hasFDerivAt
  simp only [liouvilleOp_apply, hcomp.fderiv, ContinuousLinearMap.comp_apply]

/-- Componentwise action of `Papers.arxiv_2606_23341.liouvilleOp` on a finite family of
observables `ψ : ι → E → G`. -/
theorem liouvilleOp_pi_apply {ι : Type*} [Fintype ι] {R : E → E} {ψ : ι → E → G} {ξ : E}
    (hψ : ∀ i, DifferentiableAt ℝ (ψ i) ξ) (i : ι) :
    liouvilleOp R (fun x k ↦ ψ k x) ξ i = liouvilleOp R (ψ i) ξ := by
  simp only [liouvilleOp_apply, fderiv_pi hψ, ContinuousLinearMap.pi_apply]

/-- Componentwise action of `Papers.arxiv_2606_23341.liouvilleOp` on a product-valued observable
`ψ : E → ι → G`. -/
theorem liouvilleOp_apply_pi {ι : Type*} [Fintype ι] {R : E → E} {ψ : E → ι → G} {ξ : E}
    (hψ : DifferentiableAt ℝ ψ ξ) (i : ι) :
    liouvilleOp R ψ ξ i = liouvilleOp R (fun x ↦ ψ x i) ξ := by
  simp only [liouvilleOp_apply, fderiv_apply hψ i, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply]

/-- **Chain rule along an autonomous trajectory.** If `x` solves `x'(t) = R (x t)` at `t` and `ψ`
is differentiable at `x t`, then `(ψ ∘ x)'(t) = liouvilleOp R ψ (x t)`. -/
theorem hasDerivAt_comp_autonomousFlow {R : E → E} {x : ℝ → E} {ψ : E → F} {t : ℝ}
    (hx : HasDerivAt x (R (x t)) t) (hψ : DifferentiableAt ℝ ψ (x t)) :
    HasDerivAt (fun τ ↦ ψ (x τ)) (liouvilleOp R ψ (x t)) t := by
  simpa only [Function.comp_def, liouvilleOp_apply] using hψ.hasFDerivAt.comp_hasDerivAt t hx

/-- **Autonomous flow action on Koopman pullbacks.** If `Φ · x₀` solves the autonomous ODE at
`t` and `ψ` is differentiable at `Φ t x₀`, then `τ ↦ koopmanOp Φ τ ψ x₀` has derivative
`koopmanOp Φ t (liouvilleOp R ψ) x₀` at `t`. -/
theorem hasDerivAt_koopmanOp_autonomous {Φ : ℝ → E → E} {R : E → E} {ψ : E → F}
    {x₀ : E} {t : ℝ}
    (hx : HasDerivAt (fun τ ↦ Φ τ x₀) (R (Φ t x₀)) t)
    (hψ : DifferentiableAt ℝ ψ (Φ t x₀)) :
    HasDerivAt (fun τ ↦ Dynamics.Semigroup.koopmanOp Φ τ ψ x₀)
      (Dynamics.Semigroup.koopmanOp Φ t (liouvilleOp R ψ) x₀) t := by
  simpa only [Dynamics.Semigroup.koopmanOp_apply] using hasDerivAt_comp_autonomousFlow hx hψ

/-- **Liouville operator as the Koopman generator.** For any semiflow `Φ` solving `x'(0) = R x₀`
and any everywhere differentiable observable `ψ`, `liouvilleOp R ψ` satisfies
`Dynamics.Semigroup.HasKoopmanGenerator Φ ψ (liouvilleOp R ψ)`. -/
theorem hasKoopmanGenerator_liouvilleOp {Φ : ℝ → E → E} {R : E → E} {ψ : E → F}
    (hΦ : Dynamics.Semigroup.IsSemiflow Φ)
    (hode : ∀ x₀, HasDerivWithinAt (fun t ↦ Φ t x₀) (R x₀) (Ici 0) 0)
    (hψ : ∀ x₀, DifferentiableAt ℝ ψ x₀) :
    Dynamics.Semigroup.HasKoopmanGenerator Φ ψ (liouvilleOp R ψ) := by
  intro x₀
  have h0 : Φ 0 x₀ = x₀ := hΦ.map_zero x₀
  have hder : HasDerivWithinAt (fun t ↦ ψ (Φ t x₀)) (fderiv ℝ ψ x₀ (R x₀)) (Ici 0) 0 := by
    have hder0 : HasDerivWithinAt (fun t ↦ Φ t x₀) (R (Φ 0 x₀)) (Ici 0) 0 := by
      simpa only [h0] using hode x₀
    have hf : HasFDerivAt ψ (fderiv ℝ ψ (Φ 0 x₀)) (Φ 0 x₀) := by
      simpa only [h0] using (hψ x₀).hasFDerivAt
    have hcomp := hf.comp_hasDerivWithinAt (0 : ℝ) hder0
    simpa only [Function.comp_def, h0] using hcomp
  simpa only [liouvilleOp_apply] using hder

end Liouville

section HilbertGradient

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Hilbert-space gradient representation of the Liouville operator.** For a differentiable
scalar observable `ψ : H → ℝ` on a real Hilbert space `H`, `liouvilleOp R ψ ξ = ⟪∇ ψ ξ, R ξ⟫_ℝ`. -/
theorem liouvilleOp_eq_inner_gradient {R : H → H} {ψ : H → ℝ} {ξ : H}
    (hψ : DifferentiableAt ℝ ψ ξ) :
    liouvilleOp R ψ ξ = ⟪gradient ψ ξ, R ξ⟫_ℝ := by
  rw [liouvilleOp_apply, hψ.hasGradientAt.fderiv_apply]

/-- Symmetric inner-product form `liouvilleOp R ψ ξ = ⟪R ξ, ∇ ψ ξ⟫_ℝ`. -/
theorem liouvilleOp_eq_inner_right_gradient {R : H → H} {ψ : H → ℝ} {ξ : H}
    (hψ : DifferentiableAt ℝ ψ ξ) :
    liouvilleOp R ψ ξ = ⟪R ξ, gradient ψ ξ⟫_ℝ := by
  rw [liouvilleOp_eq_inner_gradient hψ, real_inner_comm]

/-- **Gradient chain rule along an autonomous trajectory.** For a scalar observable `ψ : H → ℝ`,
`(ψ ∘ x)'(t) = ⟪∇ ψ (x t), R (x t)⟫_ℝ` whenever `x'(t) = R (x t)` and `ψ` is differentiable at
`x t`. -/
theorem hasDerivAt_comp_autonomousFlow_gradient {R : H → H} {x : ℝ → H} {ψ : H → ℝ} {t : ℝ}
    (hx : HasDerivAt x (R (x t)) t) (hψ : DifferentiableAt ℝ ψ (x t)) :
    HasDerivAt (fun τ ↦ ψ (x τ)) ⟪gradient ψ (x t), R (x t)⟫_ℝ t := by
  simpa only [liouvilleOp_eq_inner_gradient hψ] using hasDerivAt_comp_autonomousFlow hx hψ

/-- On `EuclideanSpace ℝ (Fin n)`, the directional derivative of a differentiable scalar
observable `ψ` along the `k`-th standard basis vector equals the `k`-th coordinate of its
gradient. -/
theorem fderiv_single_eq_gradient {n : ℕ} {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n)} (hψ : DifferentiableAt ℝ ψ ξ) (k : Fin n) :
    fderiv ℝ ψ ξ (EuclideanSpace.single k 1) = gradient ψ ξ k := by
  rw [hψ.hasGradientAt.fderiv_apply, EuclideanSpace.inner_single_right, one_mul,
    RCLike.conj_to_real]

/-- **Gradient coordinate expansion of the Liouville operator on `ℝⁿ`.** -/
theorem liouvilleOp_euclidean_eq_sum_gradient {n : ℕ}
    {R : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} {ξ : EuclideanSpace ℝ (Fin n)}
    (hψ : DifferentiableAt ℝ ψ ξ) :
    liouvilleOp R ψ ξ = ∑ k : Fin n, R ξ k * gradient ψ ξ k := by
  rw [liouvilleOp_eq_inner_gradient hψ, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [RCLike.inner_apply, RCLike.conj_to_real]

/-- **Coordinate expansion of the Liouville operator on `ℝⁿ`.** For a differentiable scalar
observable `ψ : EuclideanSpace ℝ (Fin n) → ℝ`, `liouvilleOp R ψ ξ` is the sum of the coordinate
components `R ξ k` times the partial derivatives `fderiv ℝ ψ ξ (EuclideanSpace.single k 1)`. -/
theorem liouvilleOp_euclidean_eq_sum {n : ℕ}
    {R : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} {ξ : EuclideanSpace ℝ (Fin n)}
    (hψ : DifferentiableAt ℝ ψ ξ) :
    liouvilleOp R ψ ξ = ∑ k : Fin n, R ξ k * fderiv ℝ ψ ξ (EuclideanSpace.single k 1) := by
  rw [liouvilleOp_euclidean_eq_sum_gradient hψ]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [fderiv_single_eq_gradient hψ k]

end HilbertGradient

section SemigroupBridge

/-- When an autonomous semiflow `Φ` solves `x'(0) = R x₀` and `liouvilleOp R ψ` closes linearly
under a bounded operator `A : F →L[ℝ] F` (`liouvilleOp R ψ x = A (ψ x)`), the Koopman pullback
is given for `t ≥ 0` by `koopmanOp Φ t ψ x₀ = exp (t • A) (ψ x₀)`. -/
theorem koopmanOp_eq_exp_smul_of_autonomous {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {Φ : ℝ → E → E} {R : E → E} {ψ : E → F} {A : F →L[ℝ] F}
    (hΦ : Dynamics.Semigroup.IsSemiflow Φ)
    (hcont : ∀ x₀, ContinuousOn (fun t ↦ ψ (Φ t x₀)) (Ici 0))
    (hode : ∀ x₀, HasDerivWithinAt (fun t ↦ Φ t x₀) (R x₀) (Ici 0) 0)
    (hψ : ∀ x₀, DifferentiableAt ℝ ψ x₀)
    (hL : ∀ x, liouvilleOp R ψ x = A (ψ x))
    {t : ℝ} (ht : 0 ≤ t) (x₀ : E) :
    Dynamics.Semigroup.koopmanOp Φ t ψ x₀ = NormedSpace.exp (t • A) (ψ x₀) := by
  have hgen : Dynamics.Semigroup.HasKoopmanGenerator Φ ψ (fun x ↦ A (ψ x)) := by
    simpa only [← hL] using hasKoopmanGenerator_liouvilleOp hΦ hode hψ
  simpa only [Dynamics.Semigroup.koopmanOp_apply] using
    hΦ.eq_exp_smul_of_hasKoopmanGenerator hcont hgen ht x₀

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- **Banach-space observable semigroup evolution.** If a curve of observables `expOrbit : ℝ → X`
is continuous on `[0, ∞)` and solves `d/dt (expOrbit t) = L (expOrbit t)` on `[0, ∞)` for a
bounded generator `L : X →L[ℝ] X`, then `expOrbit t = exp (t • L) (expOrbit 0)` for all
`t ≥ 0`. -/
theorem observableOrbit_eq_exp_smul {L : X →L[ℝ] X} {expOrbit : ℝ → X}
    (hcont : ContinuousOn expOrbit (Ici 0))
    (hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt expOrbit (L (expOrbit t)) (Ici t) t)
    {t : ℝ} (ht : 0 ≤ t) :
    expOrbit t = NormedSpace.exp (t • L) (expOrbit 0) :=
  ContinuousLinearMap.eq_exp_smul_apply_of_hasDerivWithinAt hcont hderiv ht

/-- **Koopman-exponential bridge via point evaluation.** If an observable orbit `expOrbit : ℝ → X`
solves `d/dt (expOrbit t) = L (expOrbit t)` on `[0, ∞)` and represents the Koopman pullback
`koopmanOp Φ t ψ x₀ = eval (expOrbit t) x₀` for `t ≥ 0`, then
`koopmanOp Φ t ψ x₀ = eval (exp (t • L) (expOrbit 0)) x₀`. -/
theorem koopmanOp_eq_eval_exp_smul {E F : Type*} {Φ : ℝ → E → E} {ψ : E → F}
    {L : X →L[ℝ] X} {expOrbit : ℝ → X} (eval : X → E → F)
    (hcont : ContinuousOn expOrbit (Ici 0))
    (hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt expOrbit (L (expOrbit t)) (Ici t) t)
    (heval : ∀ t ∈ Ici (0 : ℝ), ∀ x₀ : E,
      Dynamics.Semigroup.koopmanOp Φ t ψ x₀ = eval (expOrbit t) x₀)
    {t : ℝ} (ht : 0 ≤ t) (x₀ : E) :
    Dynamics.Semigroup.koopmanOp Φ t ψ x₀ = eval (NormedSpace.exp (t • L) (expOrbit 0)) x₀ := by
  rw [heval t ht x₀, observableOrbit_eq_exp_smul hcont hderiv ht]

/-- **Pointwise PDE relation for the exponential semigroup.** If `ev : E → X →L[ℝ] F` evaluates
observables so that `ev ξ (L g) = liouvilleOp R (fun y ↦ ev y g) ξ`, then the exponential flow
`τ ↦ ev x₀ (exp (τ • L) ψ)` solves `d/dτ (ev x₀ (exp (τ • L) ψ)) = (L (exp (t • L) ψ))(x₀)`
at every `t : ℝ`. -/
theorem hasDerivAt_eval_exp_smul_liouvilleOp {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {R : E → E} (L : X →L[ℝ] X) (ev : E → X →L[ℝ] F)
    (hev : ∀ g : X, ∀ ξ : E, ev ξ (L g) = liouvilleOp R (fun y ↦ ev y g) ξ)
    (ψ : X) (x₀ : E) (t : ℝ) :
    HasDerivAt (fun τ ↦ ev x₀ (NormedSpace.exp (τ • L) ψ))
      (liouvilleOp R (fun y ↦ ev y (NormedSpace.exp (t • L) ψ)) x₀) t := by
  have h1 : HasDerivAt (fun τ ↦ NormedSpace.exp (τ • L) ψ)
      (L (NormedSpace.exp (t • L) ψ)) t := by
    simpa only [mul_apply_eq_comp, map_zero, add_zero] using
      (hasDerivAt_exp_smul_const' L t).clm_apply (hasDerivAt_const t ψ)
  have h2 := (ev x₀).hasFDerivAt.comp_hasDerivAt t h1
  simpa only [Function.comp_def, ContinuousLinearMap.coe_coe, hev] using h2

end SemigroupBridge

/-! ### 2. Dyson Identity and Mori–Zwanzig Operator Formalism -/

section DysonMZ

variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]

/-- **Dyson / Duhamel identity in a real Banach algebra.** For any `A, C : B` and `t : ℝ`,
`exp (t • (A + C)) = exp (t • C) + ∫ s in 0..t, exp ((t - s) • (A + C)) * A * exp (s • C)`. -/
theorem dyson_identity (A C : B) (t : ℝ) :
    NormedSpace.exp (t • (A + C)) =
      NormedSpace.exp (t • C) +
        ∫ s in (0 : ℝ)..t,
          NormedSpace.exp ((t - s) • (A + C)) * A * NormedSpace.exp (s • C) := by
  have hd := TauCeti.linearPropagator_sub_linearPropagator (p := fun _ : ℝ ↦ A + C)
    (q := fun _ : ℝ ↦ C) continuous_const continuous_const t 0
  simp only [TauCeti.linearPropagator_const, sub_zero, sub_add_cancel_right, mul_neg, neg_mul,
    intervalIntegral.integral_neg] at hd
  calc NormedSpace.exp (t • (A + C))
      = NormedSpace.exp (t • C) - (NormedSpace.exp (t • C) - NormedSpace.exp (t • (A + C))) :=
          (sub_sub_cancel _ _).symm
    _ = NormedSpace.exp (t • C) -
          -∫ s in (0 : ℝ)..t,
            NormedSpace.exp ((t - s) • (A + C)) * A * NormedSpace.exp (s • C) := by
          rw [hd]
    _ = NormedSpace.exp (t • C) +
          ∫ s in (0 : ℝ)..t,
            NormedSpace.exp ((t - s) • (A + C)) * A * NormedSpace.exp (s • C) :=
          sub_neg_eq_add _ _

end DysonMZ

section OrthProj

/-- Complementary projection `Q = 1 - P` in a unital ring or operator algebra. -/
def mzOrthProj {B : Type*} [One B] [Sub B] (P : B) : B :=
  1 - P

/-- Function-level definitional equality for `Papers.arxiv_2606_23341.mzOrthProj`. -/
theorem mzOrthProj_def {B : Type*} [One B] [Sub B] :
    (mzOrthProj : B → B) = fun P ↦ 1 - P :=
  rfl

/-- Evaluation lemma for `Papers.arxiv_2606_23341.mzOrthProj`: `mzOrthProj P = 1 - P`. -/
@[simp, grind =]
theorem mzOrthProj_apply {B : Type*} [One B] [Sub B] (P : B) :
    mzOrthProj P = 1 - P :=
  rfl

variable {B : Type*} [NonAssocRing B]

/-- If `P` is idempotent, then its complementary projection `mzOrthProj P = 1 - P` is also
idempotent. -/
theorem isIdempotentElem_mzOrthProj {P : B} (hP : IsIdempotentElem P) :
    IsIdempotentElem (mzOrthProj P) :=
  hP.one_sub

/-- Orthogonality on the right: `P * mzOrthProj P = 0` when `P` is idempotent. -/
theorem mul_mzOrthProj_eq_zero {P : B} (hP : IsIdempotentElem P) :
    P * mzOrthProj P = 0 :=
  hP.mul_one_sub_self

/-- Orthogonality on the left: `mzOrthProj P * P = 0` when `P` is idempotent. -/
theorem mzOrthProj_mul_eq_zero {P : B} (hP : IsIdempotentElem P) :
    mzOrthProj P * P = 0 :=
  hP.one_sub_mul_self

/-- Partition of unity: `P + mzOrthProj P = 1`. -/
theorem add_mzOrthProj (P : B) : P + mzOrthProj P = 1 := by
  rw [mzOrthProj_apply, add_sub_cancel]

/-- Partition of unity: `mzOrthProj P + P = 1`. -/
theorem mzOrthProj_add (P : B) : mzOrthProj P + P = 1 := by
  rw [mzOrthProj_apply, sub_add_cancel]

/-- Projection splitting of any generator `L`: `P * L + mzOrthProj P * L = L`. -/
theorem mul_add_mzOrthProj_mul (P L : B) : P * L + mzOrthProj P * L = L := by
  rw [← add_mul, add_mzOrthProj, one_mul]

end OrthProj

section MZOperators

variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]

/-- **Mori–Zwanzig Markovian operator** at time `t`: `exp (t • L) * (P * L)`. -/
def mzMarkovianOp (L P : B) (t : ℝ) : B :=
  NormedSpace.exp (t • L) * (P * L)

/-- Function-level definitional equality for `Papers.arxiv_2606_23341.mzMarkovianOp`. -/
theorem mzMarkovianOp_def (L P : B) :
    mzMarkovianOp L P = fun t ↦ NormedSpace.exp (t • L) * (P * L) :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2606_23341.mzMarkovianOp`. -/
@[simp, grind =]
theorem mzMarkovianOp_apply (L P : B) (t : ℝ) :
    mzMarkovianOp L P t = NormedSpace.exp (t • L) * (P * L) :=
  rfl

/-- At `t = 0`, the Markovian operator reduces to `P * L`. -/
@[grind =]
theorem mzMarkovianOp_zero (L P : B) :
    mzMarkovianOp L P 0 = P * L := by
  simp

/-- **Mori–Zwanzig memory kernel operator** at lag `s`:
`(P * L) * exp (s • ((1 - P) * L)) * ((1 - P) * L)`. -/
def mzMemoryKernelOp (L P : B) (s : ℝ) : B :=
  (P * L) * NormedSpace.exp (s • ((1 - P) * L)) * ((1 - P) * L)

/-- Function-level definitional equality for `Papers.arxiv_2606_23341.mzMemoryKernelOp`. -/
theorem mzMemoryKernelOp_def (L P : B) :
    mzMemoryKernelOp L P =
      fun s ↦ (P * L) * NormedSpace.exp (s • ((1 - P) * L)) * ((1 - P) * L) :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2606_23341.mzMemoryKernelOp`. -/
@[simp, grind =]
theorem mzMemoryKernelOp_apply (L P : B) (s : ℝ) :
    mzMemoryKernelOp L P s =
      (P * L) * NormedSpace.exp (s • ((1 - P) * L)) * ((1 - P) * L) :=
  rfl

/-- At `s = 0`, the memory kernel operator reduces to `P * L * ((1 - P) * L)`. -/
@[grind =]
theorem mzMemoryKernelOp_zero (L P : B) :
    mzMemoryKernelOp L P 0 = P * L * ((1 - P) * L) := by
  simp

/-- **Mori–Zwanzig memory operator** at time `t`:
`∫ s in 0..t, exp ((t - s) • L) * mzMemoryKernelOp L P s`. -/
def mzMemoryOp (L P : B) (t : ℝ) : B :=
  ∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • L) * mzMemoryKernelOp L P s

/-- Function-level definitional equality for `Papers.arxiv_2606_23341.mzMemoryOp`. -/
theorem mzMemoryOp_def (L P : B) :
    mzMemoryOp L P =
      fun t ↦ ∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • L) * mzMemoryKernelOp L P s :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2606_23341.mzMemoryOp`. -/
@[simp, grind =]
theorem mzMemoryOp_apply (L P : B) (t : ℝ) :
    mzMemoryOp L P t =
      ∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • L) * mzMemoryKernelOp L P s :=
  rfl

/-- At `t = 0`, the memory operator vanishes. -/
@[grind =]
theorem mzMemoryOp_zero (L P : B) :
    mzMemoryOp L P 0 = 0 := by
  simp

/-- **Mori–Zwanzig orthogonal noise operator** at time `t`:
`exp (t • ((1 - P) * L)) * ((1 - P) * L)`. -/
def mzNoiseOp (L P : B) (t : ℝ) : B :=
  NormedSpace.exp (t • ((1 - P) * L)) * ((1 - P) * L)

/-- Function-level definitional equality for `Papers.arxiv_2606_23341.mzNoiseOp`. -/
theorem mzNoiseOp_def (L P : B) :
    mzNoiseOp L P = fun t ↦ NormedSpace.exp (t • ((1 - P) * L)) * ((1 - P) * L) :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2606_23341.mzNoiseOp`. -/
@[simp, grind =]
theorem mzNoiseOp_apply (L P : B) (t : ℝ) :
    mzNoiseOp L P t = NormedSpace.exp (t • ((1 - P) * L)) * ((1 - P) * L) :=
  rfl

/-- At `t = 0`, the orthogonal noise operator reduces to `(1 - P) * L`. -/
@[grind =]
theorem mzNoiseOp_zero (L P : B) :
    mzNoiseOp L P 0 = (1 - P) * L := by
  simp

/-- Expanded form of the sum `mzMarkovianOp L P t + mzMemoryOp L P t + mzNoiseOp L P t`. -/
theorem mzMarkovianOp_add_mzMemoryOp_add_mzNoiseOp (L P : B) (t : ℝ) :
    mzMarkovianOp L P t + mzMemoryOp L P t + mzNoiseOp L P t =
      NormedSpace.exp (t • L) * (P * L) +
        (∫ s in (0 : ℝ)..t,
          NormedSpace.exp ((t - s) • L) * (P * L) *
            NormedSpace.exp (s • ((1 - P) * L)) * ((1 - P) * L)) +
        NormedSpace.exp (t • ((1 - P) * L)) * ((1 - P) * L) := by
  simp only [mzMarkovianOp_apply, mzMemoryOp_apply, mzMemoryKernelOp_apply, mzNoiseOp_apply,
    mul_assoc]

variable [CompleteSpace B]

/-- Continuity of the memory kernel `s ↦ mzMemoryKernelOp L P s`. -/
theorem continuous_mzMemoryKernelOp (L P : B) :
    Continuous (mzMemoryKernelOp L P) := by
  have hexp : Continuous fun s : ℝ ↦ NormedSpace.exp (s • ((1 - P) * L)) :=
    (differentiable_exp_smul_const ℝ ((1 - P) * L)).continuous
  exact (continuous_const.mul hexp).mul continuous_const

/-- Continuity of the memory convolution integrand
`s ↦ exp ((t - s) • L) * mzMemoryKernelOp L P s`. -/
theorem continuous_mzMemory_integrand (L P : B) (t : ℝ) :
    Continuous (fun s ↦ NormedSpace.exp ((t - s) • L) * mzMemoryKernelOp L P s) := by
  have hexp : Continuous fun s : ℝ ↦ NormedSpace.exp ((t - s) • L) :=
    (differentiable_exp_smul_const ℝ L).continuous.comp
      (continuous_const.sub continuous_id)
  exact hexp.mul (continuous_mzMemoryKernelOp L P)

/-- **Mori–Zwanzig operator identity.** Applying `Papers.arxiv_2606_23341.dyson_identity` to the
splitting `L = P * L + (1 - P) * L` yields `exp (t • L) = exp (t • ((1 - P) * L)) +`
`∫ s in 0..t, exp ((t - s) • L) * (P * L) * exp (s • ((1 - P) * L))`. -/
theorem mz_identity (L P : B) (t : ℝ) :
    NormedSpace.exp (t • L) =
      NormedSpace.exp (t • ((1 - P) * L)) +
        ∫ s in (0 : ℝ)..t,
          NormedSpace.exp ((t - s) • L) * (P * L) * NormedSpace.exp (s • ((1 - P) * L)) := by
  have hsplit : P * L + (1 - P) * L = L := by
    rw [← add_mul, add_sub_cancel, one_mul]
  simpa only [hsplit] using dyson_identity (P * L) ((1 - P) * L) t

/-- **Algebraic decomposition of `exp (t • L) * L`.** Combining the splitting
`L = P * L + (1 - P) * L` with `Papers.arxiv_2606_23341.mz_identity` decomposes `exp (t • L) * L`
into the sum of the Markovian, memory, and orthogonal noise operators. -/
theorem exp_smul_mul_eq_mz (L P : B) (t : ℝ) :
    NormedSpace.exp (t • L) * L =
      mzMarkovianOp L P t + mzMemoryOp L P t + mzNoiseOp L P t := by
  have hsplit : L = P * L + (1 - P) * L := by
    rw [← add_mul, add_sub_cancel, one_mul]
  have hcont : Continuous
      (fun s : ℝ ↦ NormedSpace.exp ((t - s) • L) * (P * L) * NormedSpace.exp (s • ((1 - P) * L))) :=
    (((differentiable_exp_smul_const ℝ L).continuous.comp
      (continuous_const.sub continuous_id)).mul continuous_const).mul
      (differentiable_exp_smul_const ℝ ((1 - P) * L)).continuous
  have hint_mul :
      (∫ s in (0 : ℝ)..t,
        NormedSpace.exp ((t - s) • L) * (P * L) * NormedSpace.exp (s • ((1 - P) * L))) *
        ((1 - P) * L) =
      mzMemoryOp L P t := by
    have hcomm :=
      ((ContinuousLinearMap.mul ℝ B).flip ((1 - P) * L)).intervalIntegral_comp_comm
        (hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 t)
    simpa only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply',
      mzMemoryOp_apply, mzMemoryKernelOp_apply, mul_assoc] using hcomm.symm
  calc NormedSpace.exp (t • L) * L
      = NormedSpace.exp (t • L) * (P * L + (1 - P) * L) := by conv_lhs => rhs; rw [hsplit]
    _ = NormedSpace.exp (t • L) * (P * L) + NormedSpace.exp (t • L) * ((1 - P) * L) :=
          mul_add _ _ _
    _ = mzMarkovianOp L P t +
          (NormedSpace.exp (t • ((1 - P) * L)) +
            ∫ s in (0 : ℝ)..t,
              NormedSpace.exp ((t - s) • L) * (P * L) * NormedSpace.exp (s • ((1 - P) * L))) *
            ((1 - P) * L) := by
          rw [mzMarkovianOp_apply, ← mz_identity L P t]
    _ = mzMarkovianOp L P t + mzMemoryOp L P t + mzNoiseOp L P t := by
          rw [add_mul, hint_mul, mzNoiseOp_apply]
          abel

/-- **Operator Mori–Zwanzig evolution identity** in named operator form:
`d/dt exp (t • L) = mzMarkovianOp L P t + mzMemoryOp L P t + mzNoiseOp L P t`. -/
theorem hasDerivAt_exp_smul_mz_ops (L P : B) (t : ℝ) :
    HasDerivAt (fun τ ↦ NormedSpace.exp (τ • L))
      (mzMarkovianOp L P t + mzMemoryOp L P t + mzNoiseOp L P t) t :=
  (hasDerivAt_exp_smul_const L t).congr_deriv (exp_smul_mul_eq_mz L P t)

/-- **Operator Mori–Zwanzig evolution identity** in explicit integral form. -/
theorem hasDerivAt_exp_smul_mz (L P : B) (t : ℝ) :
    HasDerivAt (fun τ ↦ NormedSpace.exp (τ • L))
      (NormedSpace.exp (t • L) * (P * L) +
        (∫ s in (0 : ℝ)..t,
          NormedSpace.exp ((t - s) • L) * (P * L) *
            NormedSpace.exp (s • ((1 - P) * L)) * ((1 - P) * L)) +
        NormedSpace.exp (t • ((1 - P) * L)) * ((1 - P) * L)) t :=
  (hasDerivAt_exp_smul_mz_ops L P t).congr_deriv
    (mzMarkovianOp_add_mzMemoryOp_add_mzNoiseOp L P t)

end MZOperators

section GeneralizedLangevin

variable {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Generalized Langevin Equation (named operator form).** For bounded operators
`L, P : X →L[ℝ] X` on a real Banach space `X`, an observable `ψ : X`, and a continuous linear
evaluation functional `eval : X →L[ℝ] F`, the curve `τ ↦ eval (exp (τ • L) ψ)` splits into
Markovian, memory, and orthogonal-noise derivatives. -/
theorem hasDerivAt_eval_exp_smul_mz (L P : X →L[ℝ] X) (eval : X →L[ℝ] F) (ψ : X) (t : ℝ) :
    HasDerivAt (fun τ ↦ eval (NormedSpace.exp (τ • L) ψ))
      (eval (mzMarkovianOp L P t ψ) + eval (mzMemoryOp L P t ψ) + eval (mzNoiseOp L P t ψ)) t := by
  have hop := (hasDerivAt_exp_smul_mz_ops L P t).clm_apply (hasDerivAt_const t ψ)
  have heval := eval.hasFDerivAt.comp_hasDerivAt t hop
  simpa only [Function.comp_def, add_apply, eval.map_add, map_zero, add_zero] using heval

/-- Pushing evaluation inside the Bochner interval integral for
`Papers.arxiv_2606_23341.mzMemoryOp`. -/
theorem eval_mzMemoryOp_eq_integral [CompleteSpace F] (L P : X →L[ℝ] X) (eval : X →L[ℝ] F)
    (ψ : X) (t : ℝ) :
    eval (mzMemoryOp L P t ψ) =
      ∫ s in (0 : ℝ)..t,
        eval ((NormedSpace.exp ((t - s) • L) * (P * L) *
          NormedSpace.exp (s • ((1 - P) * L)) * ((1 - P) * L)) ψ) := by
  let evψ : (X →L[ℝ] X) →L[ℝ] F := eval.comp (ContinuousLinearMap.apply ℝ X ψ)
  have hint := (continuous_mzMemory_integrand L P t).intervalIntegrable (μ := MeasureTheory.volume)
    0 t
  have hcomm := evψ.intervalIntegral_comp_comm hint
  simpa only [evψ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    mzMemoryOp_apply, mzMemoryKernelOp_apply, mul_assoc] using hcomm.symm

/-- **Generalized Langevin Equation (expanded integral form).** Combines
`Papers.arxiv_2606_23341.hasDerivAt_eval_exp_smul_mz` and
`Papers.arxiv_2606_23341.eval_mzMemoryOp_eq_integral` into the explicit Duhamel–Mori–Zwanzig
integro-differential identity. -/
theorem hasDerivAt_eval_exp_smul_gle [CompleteSpace F] (L P : X →L[ℝ] X) (eval : X →L[ℝ] F)
    (ψ : X) (t : ℝ) :
    HasDerivAt (fun τ ↦ eval (NormedSpace.exp (τ • L) ψ))
      (eval (mzMarkovianOp L P t ψ) +
        (∫ s in (0 : ℝ)..t,
          eval ((NormedSpace.exp ((t - s) • L) * (P * L) *
            NormedSpace.exp (s • ((1 - P) * L)) * ((1 - P) * L)) ψ)) +
        eval (mzNoiseOp L P t ψ)) t := by
  simpa only [eval_mzMemoryOp_eq_integral] using hasDerivAt_eval_exp_smul_mz L P eval ψ t

end GeneralizedLangevin

/-! ### 3. Concrete Non-Commuting `2 × 2` Witness -/

section Witness

/-- Rank-one projection `[[1, 0], [0, 0]]` onto the first coordinate in `Matrix (Fin 2) (Fin 2) ℝ`,
constructed via `Matrix.of`. -/
def mzProjFinTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then (1 : ℝ) else 0

/-- Unfolded `Matrix.of` formula for `Papers.arxiv_2606_23341.mzProjFinTwo`. -/
theorem mzProjFinTwo_def :
    mzProjFinTwo = Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then (1 : ℝ) else 0 :=
  rfl

/-- Entrywise evaluation of `Papers.arxiv_2606_23341.mzProjFinTwo`. -/
@[simp, grind =]
theorem mzProjFinTwo_apply (i j : Fin 2) :
    mzProjFinTwo i j = if i = 0 ∧ j = 0 then (1 : ℝ) else 0 :=
  rfl

/-- Skew-symmetric harmonic-oscillator generator `[[0, 1], [-1, 0]]` in
`Matrix (Fin 2) (Fin 2) ℝ`, constructed via `Matrix.of`. -/
def mzGenFinTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then (0 : ℝ) else 1) else (if j = 0 then -1 else 0)

/-- Unfolded `Matrix.of` formula for `Papers.arxiv_2606_23341.mzGenFinTwo`. -/
theorem mzGenFinTwo_def :
    mzGenFinTwo = Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then (0 : ℝ) else 1) else (if j = 0 then -1 else 0) :=
  rfl

/-- Entrywise evaluation of `Papers.arxiv_2606_23341.mzGenFinTwo`. -/
@[simp, grind =]
theorem mzGenFinTwo_apply (i j : Fin 2) :
    mzGenFinTwo i j =
      if i = 0 then (if j = 0 then (0 : ℝ) else 1) else (if j = 0 then -1 else 0) :=
  rfl

/-- The rank-one coordinate projection `Papers.arxiv_2606_23341.mzProjFinTwo` is idempotent. -/
theorem isIdempotentElem_mzProjFinTwo : IsIdempotentElem mzProjFinTwo := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- The complementary projection `mzOrthProj mzProjFinTwo` is idempotent. -/
theorem isIdempotentElem_mzOrthProj_mzProjFinTwo :
    IsIdempotentElem (mzOrthProj mzProjFinTwo) :=
  isIdempotentElem_mzOrthProj isIdempotentElem_mzProjFinTwo

/-- Non-commutativity witness: `mzProjFinTwo` and `mzGenFinTwo` do not commute. -/
theorem mzProjFinTwo_mul_mzGenFinTwo_ne :
    mzProjFinTwo * mzGenFinTwo ≠ mzGenFinTwo * mzProjFinTwo := by
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) h
  simp [Matrix.mul_apply] at h01

/-- Concrete non-commuting matrix realization of `Papers.arxiv_2606_23341.mz_identity`. -/
theorem mz_identity_finTwo (t : ℝ) :
    NormedSpace.exp (t • mzGenFinTwo) =
      NormedSpace.exp (t • ((1 - mzProjFinTwo) * mzGenFinTwo)) +
        ∫ s in (0 : ℝ)..t,
          NormedSpace.exp ((t - s) • mzGenFinTwo) * (mzProjFinTwo * mzGenFinTwo) *
            NormedSpace.exp (s • ((1 - mzProjFinTwo) * mzGenFinTwo)) :=
  mz_identity mzGenFinTwo mzProjFinTwo t

/-- The projected orthogonal generator `(1 - mzProjFinTwo) * mzGenFinTwo` is nilpotent of
order `2`. -/
theorem mzOrthProj_mul_mzGenFinTwo_sq :
    ((1 - mzProjFinTwo) * mzGenFinTwo) ^ 2 = 0 := by
  rw [pow_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

private theorem exp_smul_of_mul_self_eq_zero {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    {Q : B} (hQ : Q * Q = 0) (t : ℝ) :
    NormedSpace.exp (t • Q) = 1 + t • Q := by
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
  dsimp only
  have hzero : ∀ n : ℕ, 2 ≤ n → ((Nat.factorial n : ℝ)⁻¹ • (t • Q) ^ n) = 0 := by
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [pow_add, pow_two, smul_pow, smul_mul_smul_comm, hQ, smul_zero, mul_zero, smul_zero]
  rw [tsum_eq_sum (s := Finset.range 2) fun n hn ↦
    hzero n (by simp only [Finset.mem_range, not_lt] at hn; exact hn)]
  simp [Finset.sum_range_succ]

/-- Closed-form orthogonal noise operator for the `2 × 2` witness: because
`(1 - mzProjFinTwo) * mzGenFinTwo` squares to zero, `mzNoiseOp mzGenFinTwo mzProjFinTwo t` is
constant in `t` and equals `(1 - mzProjFinTwo) * mzGenFinTwo`. -/
theorem mzNoiseOp_finTwo (t : ℝ) :
    mzNoiseOp mzGenFinTwo mzProjFinTwo t = (1 - mzProjFinTwo) * mzGenFinTwo := by
  have hQ2 : ((1 - mzProjFinTwo) * mzGenFinTwo) * ((1 - mzProjFinTwo) * mzGenFinTwo) = 0 := by
    simpa only [pow_two] using mzOrthProj_mul_mzGenFinTwo_sq
  rw [mzNoiseOp_apply, exp_smul_of_mul_self_eq_zero hQ2 t, add_mul, one_mul, smul_mul_assoc, hQ2,
    smul_zero, add_zero]

end Witness

end Papers.arxiv_2606_23341

end
