module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riccardo Muolo, Hiroya Nakao, Christian
   Bick, "Physical and emergent nonpairwise interactions in oscillator networks: from
   higher-order phase reduction to coupling design", arXiv:2609.20632,
   https://arxiv.org/abs/2609.20632. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Flow.SlowManifold
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Higher-Order Phase Reduction via Invariant-Torus Parametrization

This module formalizes the invariant-manifold parametrization method for higher-order phase
reduction of weakly coupled limit-cycle oscillator networks, order-by-order homological equations
up to second and mixed perturbative orders, tangential and Floquet-normal bundle splittings,
near-identity averaging transformations, and comparisons with Winfree–Kuramoto Method I and
Kuramoto Method II.

## Main declarations

* `coupledOscillatorField`, `torusLift`, `conjugacyResidual`, `IsConjugateParametrization`,
  `HasDerivAt.comp_of_conjugacyResidual_eq_zero`: coupled oscillator networks, $2\pi$-periodic
  torus lifts, conjugacy residuals, and trajectory pushforward theorems.
* `truncSeries1`, `truncSeries2`, `homologicalLHS`, `inhomogeneity1`, `inhomU`, `inhomV`,
  `inhomW`, `inhomogeneity2`: perturbative series truncations and homological operators.
* `hasDerivAt_conjugacyResidual_truncSeries1_zero`, `isBigO_conjugacyResidual_truncSeries1_iff`,
  `isBigO_conjugacyResidual_truncSeries2_sub`, `isBigO_conjugacyResidual_truncSeries2_iff`,
  `isBigO_conjugacyResidual_mixedPerturbation_iff`: calculus and `Asymptotics.IsBigO`
  characterizations of the first-, second-, and mixed-order homological equations.
* `splitEmbedding`, `IsFloquetSplitting`, `homologicalLHS_splitEmbedding`,
  `homologicalLHS_splitEmbedding_eq_iff_proj`, `homologicalLHS_splitEmbedding_eq_iff_solve`,
  `homologicalLHS_splitEmbedding_zero_tangential_iff`: tangential/Floquet-normal bundle splittings
  and projected/pseudo-inverse homological solvers.
* `nearIdentityMap1`, `nearIdentityMap2`, `fderiv_nearIdentityMap1_refl_sub_truncSeries1`,
  `phaseSensitivity_eq_tangInv_comp_proj`, `firstOrderVelocity_eq_methodI_of_homologicalLHS`,
  `phaseSensitivity_linearCoupling_apply`, `kuramotoMethodII_eq_iff_conjugacyResidual_eq_zero`,
  `isFloquetSplitting_planarPhaseField`: near-identity averaging, equivalence with Kuramoto
  Methods I and II, and a concrete planar limit-cycle Floquet splitting witness.

## Source correspondence

* Source file: `main.tex`
* `\label{eq:Unred}`,
  `\label{eq:ConjEq}`: `coupledOscillatorField`, `torusLift`, `periodic_torusLift_coord`,
  `hasDerivAt_torusLift_linearPhase`, `conjugacyResidual`,
  `conjugacyResidual_eq_neg_tangencyResidual`, `IsConjugateParametrization`,
  `HasDerivAt.comp_of_conjugacyResidual_eq_zero`, `IsConjugateParametrization.hasDerivAt_comp`.
* `\label{eq:expansion_E_f}`,
  `\label{eq:InhomW}`: `truncSeries1`, `truncSeries2`, `homologicalLHS`, `inhomogeneity1`,
  `inhomU`, `inhomV`, `inhomW`, `inhomogeneity2`, `conjugacyResidual_truncSeries1_zero`,
  `hasDerivAt_conjugacyResidual_truncSeries1_zero`, `isBigO_conjugacyResidual_truncSeries1_iff`,
  `isBigO_conjugacyResidual_truncSeries2_sub`, `isBigO_conjugacyResidual_truncSeries2_iff`,
  `isBigO_conjugacyResidual_mixedPerturbation_iff`.
* `\label{sec:Param}`, `\label{eq:fSol}`: `splitEmbedding`, `IsFloquetSplitting`,
  `homologicalLHS_splitEmbedding`, `homologicalLHS_splitEmbedding_eq_iff_proj`,
  `homologicalLHS_splitEmbedding_eq_iff_solve`,
  `homologicalLHS_splitEmbedding_zero_tangential_iff`, `isFloquetSplitting_planarPhaseField`.
* `\label{eq:NearIdentity}`, `\label{sec:CompPhaseRed}`: `nearIdentityMap1`, `nearIdentityMap2`,
  `truncSeries2_comp_symm_eq_nearIdentityMap2`, `fderiv_nearIdentityMap1_refl_sub_truncSeries1`,
  `phaseSensitivity_eq_tangInv_comp_proj`, `firstOrderVelocity_eq_methodI_of_homologicalLHS`,
  `phaseSensitivity_linearCoupling_apply`, `kuramotoMethodII_eq_iff_conjugacyResidual_eq_zero`.

## Formalization Notes

* Phase-time rescaling notation: Before `\label{eq:Unred}`, the parameterization of a $T$-periodic
  orbit $\gamma$ with frequency $\omega = 2\pi / T$ is written $\gamma(2\pi\vartheta / T)$, while
  `\label{sec:CompPhaseRed}` writes $\chi(\vartheta) = x_0(\vartheta / \omega) =
  \gamma(T\vartheta / (2\pi))$ so $\vartheta \mapsto \vartheta + 2\pi$ advances time by $T$.
  `torusLift` uses $T\theta_k / (2\pi)$.
* Near-identity formula notation: In `\label{eq:NearIdentity}`, the $\varepsilon$-term omits the
  argument $(\vec{\theta})$ on $(\vec{g}^{(0)})^{-1}$ written in the $\varepsilon^2$-term;
  `nearIdentityMap1` and `nearIdentityMap2` evaluate `g₀.symm θ` at every order.
-/

@[expose] public section

namespace Papers.arxiv_2609_20632

open Dynamics Set Filter Topology Asymptotics

/-! ### Coupled oscillator networks, torus lifts, and the conjugacy equation -/

section NetworkAndTorusLift

variable {n : ℕ} {E : Type*}

/-- Unreduced oscillator network field $\dot{x}_k = F(x_k) + \varepsilon G(x)_k$. -/
def coupledOscillatorField [Add E] [SMul ℝ E] (F : E → E) (G : (Fin n → E) → (Fin n → E))
    (ε : ℝ) (x : Fin n → E) : Fin n → E := fun k ↦ F (x k) + ε • G x k
lemma coupledOscillatorField_def [Add E] [SMul ℝ E] (F : E → E) (G : (Fin n → E) → (Fin n → E))
    (ε : ℝ) (x : Fin n → E) : coupledOscillatorField F G ε x = fun k ↦ F (x k) + ε • G x k := rfl
@[simp, grind =]
lemma coupledOscillatorField_apply [Add E] [SMul ℝ E] (F : E → E) (G : (Fin n → E) → (Fin n → E))
    (ε : ℝ) (x : Fin n → E) (k : Fin n) :
    coupledOscillatorField F G ε x k = F (x k) + ε • G x k := rfl
@[simp]
lemma coupledOscillatorField_zero [AddCommMonoid E] [Module ℝ E] (F : E → E)
    (G : (Fin n → E) → (Fin n → E)) (x : Fin n → E) :
    coupledOscillatorField F G 0 x = fun k ↦ F (x k) := by ext k; simp

/-- Unperturbed invariant-torus parameterization $e^{(0)}(\theta)_k = \gamma(T\theta_k/(2\pi))$. -/
noncomputable def torusLift (γ : ℝ → E) (T : ℝ) (θ : Fin n → ℝ) : Fin n → E :=
  fun k ↦ γ (T * θ k / (2 * Real.pi))
lemma torusLift_def (γ : ℝ → E) (T : ℝ) (θ : Fin n → ℝ) :
    torusLift γ T θ = fun k ↦ γ (T * θ k / (2 * Real.pi)) := rfl
@[simp, grind =]
lemma torusLift_apply (γ : ℝ → E) (T : ℝ) (θ : Fin n → ℝ) (k : Fin n) :
    torusLift γ T θ k = γ (T * θ k / (2 * Real.pi)) := rfl

/-- If $\gamma$ is $T$-periodic, `Dynamics.torusLift` is $2\pi$-periodic in each coordinate. -/
theorem periodic_torusLift_coord {γ : ℝ → E} {T : ℝ} (hγ : Function.Periodic γ T)
    (θ : Fin n → ℝ) (j k : Fin n) :
    Function.Periodic (fun ϑ ↦ torusLift γ T (Function.update θ j ϑ) k) (2 * Real.pi) := by
  intro ϑ
  simp only [torusLift_apply]
  by_cases hkj : k = j
  · subst hkj
    simp only [Function.update_self]
    have h2pi : (2 : ℝ) * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    have harg : T * (ϑ + 2 * Real.pi) / (2 * Real.pi) = T * ϑ / (2 * Real.pi) + T := by
      field_simp [h2pi]
    rw [harg, hγ _]
  · simp [Function.update_of_ne hkj]

/-- Linear phase rotation $\theta_k(t) = \theta_{0, k} + (2\pi / T)t$ ($T \ne 0$) pushes forward
under `Dynamics.torusLift` to an uncoupled solution of $\dot{x}_k = F(x_k)$. -/
theorem hasDerivAt_torusLift_linearPhase [NormedAddCommGroup E] [NormedSpace ℝ E] {γ : ℝ → E}
    {F : E → E} {T : ℝ} (hT : T ≠ 0) (hγ : ∀ s, HasDerivAt γ (F (γ s)) s) (θ₀ : Fin n → ℝ)
    (k : Fin n) (t : ℝ) :
    HasDerivAt (fun t ↦ torusLift γ T (fun k ↦ θ₀ k + (2 * Real.pi / T) * t) k)
      (F (torusLift γ T (fun k ↦ θ₀ k + (2 * Real.pi / T) * t) k)) t := by
  have h2pi : (2 : ℝ) * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hlin : (fun s : ℝ ↦ T * (θ₀ k + (2 * Real.pi / T) * s) / (2 * Real.pi)) =
      fun s : ℝ ↦ T * θ₀ k / (2 * Real.pi) + s := by ext s; field_simp [hT, h2pi]
  have hinner : HasDerivAt (fun s : ℝ ↦ T * (θ₀ k + (2 * Real.pi / T) * s) / (2 * Real.pi))
      1 t := hlin ▸ (hasDerivAt_id t).const_add (T * θ₀ k / (2 * Real.pi))
  simpa only [torusLift_apply, Function.comp_def, one_smul] using
    (hγ (T * (θ₀ k + (2 * Real.pi / T) * t) / (2 * Real.pi))).scomp t hinner

end NetworkAndTorusLift

section Conjugacy

variable {Θ E : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Conjugacy residual $\mathrm{d}e(\theta)[f(\theta)] - V(e(\theta))$ of $(e, f)$ for $V$. -/
noncomputable def conjugacyResidual (V : E → E) (e : Θ → E) (f : Θ → Θ) (θ : Θ) : E :=
  fderiv ℝ e θ (f θ) - V (e θ)
lemma conjugacyResidual_def (V : E → E) (e : Θ → E) (f : Θ → Θ) :
    conjugacyResidual V e f = fun θ ↦ fderiv ℝ e θ (f θ) - V (e θ) := rfl
@[simp, grind =]
lemma conjugacyResidual_apply (V : E → E) (e : Θ → E) (f : Θ → Θ) (θ : Θ) :
    conjugacyResidual V e f θ = fderiv ℝ e θ (f θ) - V (e θ) := rfl

/-- Sign bridge identifying `Dynamics.conjugacyResidual` with `-Dynamics.tangencyResidual`. -/
theorem conjugacyResidual_eq_neg_tangencyResidual (V : E → E) (e : Θ → E) (f : Θ → Θ) (θ : Θ) :
    conjugacyResidual V e f θ =
      -Dynamics.tangencyResidual (fun p : E × PUnit ↦ V p.1) (fun q : Θ × PUnit ↦ e q.1)
        (fun q : Θ × PUnit ↦ f q.1) θ PUnit.unit := by
  rw [conjugacyResidual_apply, Dynamics.tangencyResidual_apply, neg_sub]

/-- Global conjugacy condition $\forall \theta,\;\mathrm{d}e(\theta)[f(\theta)] = V(e(\theta))$. -/
def IsConjugateParametrization (V : E → E) (e : Θ → E) (f : Θ → Θ) : Prop :=
  ∀ θ, conjugacyResidual V e f θ = 0
lemma isConjugateParametrization_def (V : E → E) (e : Θ → E) (f : Θ → Θ) :
    IsConjugateParametrization V e f = ∀ θ, conjugacyResidual V e f θ = 0 := rfl
@[simp, grind =]
lemma isConjugateParametrization_iff {V : E → E} {e : Θ → E} {f : Θ → Θ} :
    IsConjugateParametrization V e f ↔ ∀ θ, fderiv ℝ e θ (f θ) = V (e θ) :=
  forall_congr' fun _ ↦ by rw [conjugacyResidual_apply, sub_eq_zero]

/-- Pointwise trajectory pushforward along a vanishing conjugacy residual. -/
theorem HasDerivAt.comp_of_conjugacyResidual_eq_zero {V : E → E} {e : Θ → E} {f : Θ → Θ}
    {θ : ℝ → Θ} {t : ℝ} (hθ : HasDerivAt θ (f (θ t)) t) (he : DifferentiableAt ℝ e (θ t))
    (hconj : conjugacyResidual V e f (θ t) = 0) :
    HasDerivAt (fun s ↦ e (θ s)) (V (e (θ t))) t := by
  have hfeq : fderiv ℝ e (θ t) (f (θ t)) = V (e (θ t)) :=
    sub_eq_zero.mp (conjugacyResidual_apply V e f (θ t) ▸ hconj)
  simpa only [Function.comp_def, hfeq] using he.hasFDerivAt.comp_hasDerivAt t hθ

/-- Global trajectory pushforward under `Dynamics.IsConjugateParametrization`. -/
theorem IsConjugateParametrization.hasDerivAt_comp {V : E → E} {e : Θ → E} {f : Θ → Θ}
    (hconj : IsConjugateParametrization V e f) {θ : ℝ → Θ} {t : ℝ}
    (hθ : HasDerivAt θ (f (θ t)) t) (he : DifferentiableAt ℝ e (θ t)) :
    HasDerivAt (fun s ↦ e (θ s)) (V (e (θ t))) t :=
  HasDerivAt.comp_of_conjugacyResidual_eq_zero hθ he (hconj (θ t))

end Conjugacy

/-! ### Perturbative series expansions and order-by-order homological equations -/

section SeriesTruncations

variable {Θ X : Type*}

/-- First-order perturbative series truncation $u^{(0)}(\theta) + \varepsilon u^{(1)}(\theta)$. -/
def truncSeries1 [Add X] [SMul ℝ X] (u₀ u₁ : Θ → X) (ε : ℝ) (θ : Θ) : X := u₀ θ + ε • u₁ θ
lemma truncSeries1_def [Add X] [SMul ℝ X] (u₀ u₁ : Θ → X) (ε : ℝ) (θ : Θ) :
    truncSeries1 u₀ u₁ ε θ = u₀ θ + ε • u₁ θ := rfl
@[simp, grind =]
lemma truncSeries1_apply [Add X] [SMul ℝ X] (u₀ u₁ : Θ → X) (ε : ℝ) (θ : Θ) :
    truncSeries1 u₀ u₁ ε θ = u₀ θ + ε • u₁ θ := rfl
@[simp]
lemma truncSeries1_zero [AddCommMonoid X] [Module ℝ X] (u₀ u₁ : Θ → X) :
    truncSeries1 u₀ u₁ 0 = u₀ := by ext θ; simp

/-- Second-order truncation $u^{(0)}(\theta) + \varepsilon u^{(1)}(\theta) +
\varepsilon^2 u^{(2)}(\theta)$. -/
def truncSeries2 [Add X] [SMul ℝ X] (u₀ u₁ u₂ : Θ → X) (ε : ℝ) (θ : Θ) : X :=
  u₀ θ + ε • u₁ θ + ε ^ 2 • u₂ θ
lemma truncSeries2_def [Add X] [SMul ℝ X] (u₀ u₁ u₂ : Θ → X) (ε : ℝ) (θ : Θ) :
    truncSeries2 u₀ u₁ u₂ ε θ = u₀ θ + ε • u₁ θ + ε ^ 2 • u₂ θ := rfl
@[simp, grind =]
lemma truncSeries2_apply [Add X] [SMul ℝ X] (u₀ u₁ u₂ : Θ → X) (ε : ℝ) (θ : Θ) :
    truncSeries2 u₀ u₁ u₂ ε θ = u₀ θ + ε • u₁ θ + ε ^ 2 • u₂ θ := rfl
@[simp]
lemma truncSeries2_zero [AddCommMonoid X] [Module ℝ X] (u₀ u₁ u₂ : Θ → X) :
    truncSeries2 u₀ u₁ u₂ 0 = u₀ := by ext θ; simp

/-- Fréchet derivative of `Dynamics.truncSeries1` with respect to $\theta$. -/
theorem fderiv_truncSeries1 [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [NormedAddCommGroup X]
    [NormedSpace ℝ X] {u₀ u₁ : Θ → X} {θ : Θ} (ε : ℝ) (hu₀ : DifferentiableAt ℝ u₀ θ)
    (hu₁ : DifferentiableAt ℝ u₁ θ) :
    fderiv ℝ (truncSeries1 u₀ u₁ ε) θ = fderiv ℝ u₀ θ + ε • fderiv ℝ u₁ θ :=
  (hu₀.hasFDerivAt.add (hu₁.hasFDerivAt.const_smul ε)).fderiv

/-- Fréchet derivative of `Dynamics.truncSeries2` with respect to $\theta$. -/
theorem fderiv_truncSeries2 [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [NormedAddCommGroup X]
    [NormedSpace ℝ X] {u₀ u₁ u₂ : Θ → X} {θ : Θ} (ε : ℝ) (hu₀ : DifferentiableAt ℝ u₀ θ)
    (hu₁ : DifferentiableAt ℝ u₁ θ) (hu₂ : DifferentiableAt ℝ u₂ θ) :
    fderiv ℝ (truncSeries2 u₀ u₁ u₂ ε) θ =
      fderiv ℝ u₀ θ + ε • fderiv ℝ u₁ θ + ε ^ 2 • fderiv ℝ u₂ θ :=
  ((hu₀.hasFDerivAt.add (hu₁.hasFDerivAt.const_smul ε)).add
    (hu₂.hasFDerivAt.const_smul (ε ^ 2))).fderiv

end SeriesTruncations

section InhomogeneityDefs

variable {Θ E : Type*}

/-- First-order homological inhomogeneity $\eta^{(1)}(\theta) = G(e^{(0)}(\theta))$. -/
def inhomogeneity1 (G : E → E) (e₀ : Θ → E) (θ : Θ) : E := G (e₀ θ)
lemma inhomogeneity1_def (G : E → E) (e₀ : Θ → E) (θ : Θ) :
    inhomogeneity1 G e₀ θ = G (e₀ θ) := rfl
@[simp, grind =]
lemma inhomogeneity1_apply (G : E → E) (e₀ : Θ → E) (θ : Θ) :
    inhomogeneity1 G e₀ θ = G (e₀ θ) := rfl

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Linearized-coupling term $U(\theta) = \mathrm{d}G(e^{(0)}(\theta))[e^{(1)}(\theta)]$. -/
noncomputable def inhomU (G : E → E) (e₀ e₁ : Θ → E) (θ : Θ) : E := fderiv ℝ G (e₀ θ) (e₁ θ)
lemma inhomU_def (G : E → E) (e₀ e₁ : Θ → E) (θ : Θ) :
    inhomU G e₀ e₁ θ = fderiv ℝ G (e₀ θ) (e₁ θ) := rfl
@[simp, grind =]
lemma inhomU_apply (G : E → E) (e₀ e₁ : Θ → E) (θ : Θ) :
    inhomU G e₀ e₁ θ = fderiv ℝ G (e₀ θ) (e₁ θ) := rfl

/-- Intrinsic-curvature Hessian term
$W(\theta) = \frac{1}{2}\,\mathrm{d}^2F(e^{(0)}(\theta))[e^{(1)}(\theta), e^{(1)}(\theta)]$. -/
noncomputable def inhomW (F : E → E) (e₀ e₁ : Θ → E) (θ : Θ) : E :=
  (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ F) (e₀ θ) (e₁ θ) (e₁ θ)
lemma inhomW_def (F : E → E) (e₀ e₁ : Θ → E) (θ : Θ) :
    inhomW F e₀ e₁ θ = (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ F) (e₀ θ) (e₁ θ) (e₁ θ) := rfl
@[simp, grind =]
lemma inhomW_apply (F : E → E) (e₀ e₁ : Θ → E) (θ : Θ) :
    inhomW F e₀ e₁ θ = (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ F) (e₀ θ) (e₁ θ) (e₁ θ) := rfl

end InhomogeneityDefs

section HomologicalEquations

variable {Θ E : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Left-hand side of the $\ell$-th order homological equation at $\theta$. -/
noncomputable def homologicalLHS (F : E → E) (e₀ : Θ → E) (f₀ : Θ → Θ) (eₗ : Θ → E) (fₗ : Θ → Θ)
    (θ : Θ) : E := fderiv ℝ eₗ θ (f₀ θ) - fderiv ℝ F (e₀ θ) (eₗ θ) + fderiv ℝ e₀ θ (fₗ θ)
lemma homologicalLHS_def (F : E → E) (e₀ : Θ → E) (f₀ : Θ → Θ) (eₗ : Θ → E) (fₗ : Θ → Θ)
    (θ : Θ) : homologicalLHS F e₀ f₀ eₗ fₗ θ =
      fderiv ℝ eₗ θ (f₀ θ) - fderiv ℝ F (e₀ θ) (eₗ θ) + fderiv ℝ e₀ θ (fₗ θ) := rfl
@[simp, grind =]
lemma homologicalLHS_apply (F : E → E) (e₀ : Θ → E) (f₀ : Θ → Θ) (eₗ : Θ → E) (fₗ : Θ → Θ)
    (θ : Θ) : homologicalLHS F e₀ f₀ eₗ fₗ θ =
      fderiv ℝ eₗ θ (f₀ θ) - fderiv ℝ F (e₀ θ) (eₗ θ) + fderiv ℝ e₀ θ (fₗ θ) := rfl

/-- Tangent-deformation term $V(\theta) = -\mathrm{d}e^{(1)}(\theta)[f^{(1)}(\theta)]$. -/
noncomputable def inhomV (e₁ : Θ → E) (f₁ : Θ → Θ) (θ : Θ) : E := -(fderiv ℝ e₁ θ (f₁ θ))
lemma inhomV_def (e₁ : Θ → E) (f₁ : Θ → Θ) (θ : Θ) :
    inhomV e₁ f₁ θ = -(fderiv ℝ e₁ θ (f₁ θ)) := rfl
@[simp, grind =]
lemma inhomV_apply (e₁ : Θ → E) (f₁ : Θ → Θ) (θ : Θ) :
    inhomV e₁ f₁ θ = -(fderiv ℝ e₁ θ (f₁ θ)) := rfl

/-- Complete second-order homological inhomogeneity $\eta^{(2)} = U + V + W$. -/
noncomputable def inhomogeneity2 (F G : E → E) (e₀ e₁ : Θ → E) (f₁ : Θ → Θ) (θ : Θ) : E :=
  inhomU G e₀ e₁ θ + inhomV e₁ f₁ θ + inhomW F e₀ e₁ θ
lemma inhomogeneity2_def (F G : E → E) (e₀ e₁ : Θ → E) (f₁ : Θ → Θ) (θ : Θ) :
    inhomogeneity2 F G e₀ e₁ f₁ θ = inhomU G e₀ e₁ θ + inhomV e₁ f₁ θ + inhomW F e₀ e₁ θ := rfl
@[simp, grind =]
lemma inhomogeneity2_apply (F G : E → E) (e₀ e₁ : Θ → E) (f₁ : Θ → Θ) (θ : Θ) :
    inhomogeneity2 F G e₀ e₁ f₁ θ = inhomU G e₀ e₁ θ + inhomV e₁ f₁ θ + inhomW F e₀ e₁ θ := rfl

/-- Zeroth-order specialization of `Dynamics.conjugacyResidual` on `Dynamics.truncSeries1`. -/
theorem conjugacyResidual_truncSeries1_zero (F G : E → E) (e₀ e₁ : Θ → E) (f₀ f₁ : Θ → Θ)
    (θ : Θ) :
    conjugacyResidual (fun x ↦ F x + (0 : ℝ) • G x) (truncSeries1 e₀ e₁ 0) (truncSeries1 f₀ f₁ 0)
      θ = conjugacyResidual F e₀ f₀ θ := by simp

private lemma hasDerivAt_smul_id (v : E) (ε : ℝ) : HasDerivAt (fun s : ℝ ↦ s • v) v ε := by
  simpa only [id_eq, one_smul] using (hasDerivAt_id ε).smul_const v

private lemma hasDerivAt_id_smul_zero {φ : ℝ → E} (hφ : ContinuousAt φ 0) :
    HasDerivAt (fun ε : ℝ ↦ ε • φ ε) (φ 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine (hφ.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : ε ≠ 0)
  simp [smul_smul, inv_mul_cancel₀ hε]

/-- Differentiating the perturbed conjugacy residual of `Dynamics.truncSeries1` at
$\varepsilon = 0$ yields $\mathcal{L}(e^{(1)}, f^{(1)})(\theta) - \eta^{(1)}(\theta)$. -/
theorem hasDerivAt_conjugacyResidual_truncSeries1_zero {F G : E → E} {e₀ e₁ : Θ → E}
    {f₀ f₁ : Θ → Θ} {θ : Θ} (he₀ : DifferentiableAt ℝ e₀ θ) (he₁ : DifferentiableAt ℝ e₁ θ)
    (hF : DifferentiableAt ℝ F (e₀ θ)) (hG : ContinuousAt G (e₀ θ)) :
    HasDerivAt
      (fun ε : ℝ ↦
        conjugacyResidual (fun x ↦ F x + ε • G x) (truncSeries1 e₀ e₁ ε) (truncSeries1 f₀ f₁ ε) θ)
      (homologicalLHS F e₀ f₀ e₁ f₁ θ - inhomogeneity1 G e₀ θ) 0 := by
  have hcurve := (hasDerivAt_smul_id (e₁ θ) 0).const_add (e₀ θ)
  have hF0 : HasFDerivAt F (fderiv ℝ F (e₀ θ + (0 : ℝ) • e₁ θ)) (e₀ θ + (0 : ℝ) • e₁ θ) := by
    simpa only [zero_smul, add_zero] using hF.hasFDerivAt
  have hF_comp : HasDerivAt (fun ε : ℝ ↦ F (e₀ θ + ε • e₁ θ)) (fderiv ℝ F (e₀ θ) (e₁ θ)) 0 := by
    simpa only [Function.comp_def, zero_smul, add_zero] using hF0.comp_hasDerivAt (0 : ℝ) hcurve
  have hG0 : ContinuousAt G (e₀ θ + (0 : ℝ) • e₁ θ) := by
    simpa only [zero_smul, add_zero] using hG
  have hG_comp : HasDerivAt (fun ε : ℝ ↦ ε • G (e₀ θ + ε • e₁ θ)) (G (e₀ θ)) 0 := by
    simpa only [Function.comp_def, zero_smul, add_zero] using
      hasDerivAt_id_smul_zero (ContinuousAt.comp hG0 hcurve.continuousAt)
  have h1 := (hasDerivAt_smul_id (fderiv ℝ e₁ θ (f₀ θ) + fderiv ℝ e₀ θ (f₁ θ)) 0).const_add
    (fderiv ℝ e₀ θ (f₀ θ))
  have h2 : HasDerivAt (fun ε : ℝ ↦ ε ^ 2 • fderiv ℝ e₁ θ (f₁ θ)) 0 0 := by
    simpa using (hasDerivAt_pow 2 (0 : ℝ)).smul_const (fderiv ℝ e₁ θ (f₁ θ))
  have hquad : HasDerivAt
      (fun ε : ℝ ↦ fderiv ℝ e₀ θ (f₀ θ) + ε • (fderiv ℝ e₁ θ (f₀ θ) + fderiv ℝ e₀ θ (f₁ θ)) +
        ε ^ 2 • fderiv ℝ e₁ θ (f₁ θ))
      (fderiv ℝ e₁ θ (f₀ θ) + fderiv ℝ e₀ θ (f₁ θ)) 0 := by
    simpa only [add_zero] using h1.fun_add h2
  refine (((hquad.fun_sub hF_comp).fun_sub hG_comp).congr_deriv ?_).congr_of_eventuallyEq
    (Eventually.of_forall fun ε ↦ ?_)
  · simp only [homologicalLHS_apply, inhomogeneity1_apply]; abel
  · dsimp only
    rw [conjugacyResidual_apply, fderiv_truncSeries1 ε he₀ he₁, truncSeries1_apply,
      truncSeries1_apply]
    simp only [add_apply, smul_apply, map_add, map_smul, smul_add, smul_smul, sq]; abel

private lemma isBigO_smul_const (f : ℝ → ℝ) (v : E) :
    (fun ε : ℝ ↦ f ε • v) =O[𝓝 (0 : ℝ)] f :=
  isBigO_iff.mpr ⟨‖v‖, Eventually.of_forall fun ε ↦ by rw [norm_smul, mul_comm]⟩

private lemma isBigO_pow_succ_of_hasDerivAt {r r' : ℝ → E} {n : ℕ} (hr0 : r 0 = 0)
    (hr : ∀ ε, HasDerivAt r (r' ε) ε) (hbdd : r' =O[𝓝 (0 : ℝ)] fun ε : ℝ ↦ ε ^ n) :
    r =O[𝓝 (0 : ℝ)] fun ε : ℝ ↦ ε ^ (n + 1) := by
  obtain ⟨c, hc, h_ow⟩ := hbdd.exists_pos
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp h_ow.bound
  refine isBigO_iff.mpr ⟨c, Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun ε hε ↦ ?_⟩⟩
  have hseg_bound : ∀ y ∈ segment ℝ (0 : ℝ) ε, ‖r' y‖ ≤ c * ‖ε‖ ^ n := fun y hy ↦ by
    have hy_le : ‖y‖ ≤ ‖ε‖ := by simpa using norm_sub_le_of_mem_segment hy
    have hy_dist : dist y 0 < δ := by
      rw [dist_zero_right]; exact hy_le.trans_lt (by simpa [dist_zero_right] using hε)
    calc ‖r' y‖ ≤ c * ‖y ^ n‖ := hball hy_dist
      _ = c * ‖y‖ ^ n := by rw [norm_pow]
      _ ≤ c * ‖ε‖ ^ n := by gcongr
  simpa [hr0, norm_pow, pow_succ, mul_assoc] using
    (convex_segment (0 : ℝ) ε).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y _ ↦ (hr y).hasDerivWithinAt) hseg_bound (left_mem_segment ℝ 0 ε)
      (right_mem_segment ℝ 0 ε)

private lemma isBigO_pow_one_of_contDiff_one {g : ℝ → E} (hg0 : g 0 = 0) (hg : ContDiff ℝ 1 g) :
    g =O[𝓝 (0 : ℝ)] fun ε : ℝ ↦ ε ^ 1 :=
  isBigO_pow_succ_of_hasDerivAt hg0 (fun ε ↦ (hg.differentiable one_ne_zero ε).hasDerivAt)
    (by simpa only [pow_zero] using hg.continuous_deriv_one.continuousAt.isBigO_one ℝ)

private lemma isBigO_taylor1_of_contDiff_two {ψ ψ₁ : ℝ → E} (hd1 : ∀ ε, HasDerivAt ψ (ψ₁ ε) ε)
    (hψ₁ : ContDiff ℝ 1 ψ₁) :
    (fun ε : ℝ ↦ ψ ε - ψ 0 - ε • ψ₁ 0) =O[𝓝 (0 : ℝ)] fun ε : ℝ ↦ ε ^ 2 :=
  isBigO_pow_succ_of_hasDerivAt (by simp)
    (fun ε ↦ ((hd1 ε).sub_const (ψ 0)).fun_sub (hasDerivAt_smul_id (ψ₁ 0) ε))
    (isBigO_pow_one_of_contDiff_one (sub_self _) (hψ₁.sub contDiff_const))

private lemma isBigO_taylor2_of_contDiff_three {ψ ψ₁ ψ₂ : ℝ → E}
    (hd1 : ∀ ε, HasDerivAt ψ (ψ₁ ε) ε) (hd2 : ∀ ε, HasDerivAt ψ₁ (ψ₂ ε) ε)
    (hψ₂ : ContDiff ℝ 1 ψ₂) :
    (fun ε : ℝ ↦ ψ ε - ψ 0 - ε • ψ₁ 0 - ((1 / 2 : ℝ) * ε ^ 2) • ψ₂ 0) =O[𝓝 (0 : ℝ)]
      fun ε : ℝ ↦ ε ^ 3 := by
  refine isBigO_pow_succ_of_hasDerivAt (by simp) (fun ε ↦ ?_)
    (isBigO_taylor1_of_contDiff_two hd2 hψ₂)
  have hsc : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2) ε ε := by
    convert (hasDerivAt_pow 2 ε).const_mul (1 / 2 : ℝ) using 1; ring
  exact (((hd1 ε).sub_const (ψ 0)).fun_sub (hasDerivAt_smul_id (ψ₁ 0) ε)).fun_sub
    (hsc.smul_const (ψ₂ 0))

private lemma smul_pow_isBigO_pow_succ {k : ℕ} {v : E}
    (h : (fun ε : ℝ ↦ ε ^ k • v) =O[𝓝 (0 : ℝ)] fun ε : ℝ ↦ ε ^ (k + 1)) : v = 0 := by
  by_contra hv
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  obtain ⟨c, hc, h_ow⟩ := h.exists_pos
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp h_ow.bound
  let ε : ℝ := min (r / 2) (‖v‖ / (2 * c))
  have hε_pos : 0 < ε := lt_min (half_pos hr) (div_pos hv_pos (mul_pos two_pos hc))
  have hε_lt_r : dist ε 0 < r := by
    rw [dist_zero_right, Real.norm_of_nonneg hε_pos.le]
    exact (min_le_left _ _).trans_lt (half_lt_self hr)
  have hbound := hball hε_lt_r
  rw [norm_smul, norm_pow, norm_pow, Real.norm_of_nonneg hε_pos.le, pow_succ] at hbound
  have hv_le : ‖v‖ ≤ c * ε := le_of_mul_le_mul_left (by linarith) (pow_pos hε_pos k)
  have hcε : c * ε ≤ ‖v‖ / 2 := by
    calc c * ε ≤ c * (‖v‖ / (2 * c)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hc.le
      _ = ‖v‖ / 2 := by field_simp [hc.ne']
  linarith

private lemma isBigO_iff_eq_zero_of_sub_smul_pow {R : ℝ → E} {k : ℕ} {δ : E}
    (hsub : (fun ε : ℝ ↦ R ε - ε ^ k • δ) =O[𝓝 (0 : ℝ)] fun ε : ℝ ↦ ε ^ (k + 1)) :
    (R =O[𝓝 (0 : ℝ)] fun ε : ℝ ↦ ε ^ (k + 1)) ↔ δ = 0 :=
  ⟨fun hR ↦ smul_pow_isBigO_pow_succ (by simpa only [sub_sub_cancel] using hR.sub hsub),
    by rintro rfl; simpa only [smul_zero, sub_zero] using hsub⟩

private lemma isBigO_mul_pow_left {g : ℝ → E} {m n : ℕ}
    (hg : g =O[𝓝 (0 : ℝ)] fun ε : ℝ ↦ ε ^ n) :
    (fun ε : ℝ ↦ ε ^ m • g ε) =O[𝓝 (0 : ℝ)] fun ε : ℝ ↦ ε ^ (m + n) := by
  simpa only [pow_add, smul_eq_mul] using (isBigO_refl (fun ε : ℝ ↦ ε ^ m) (𝓝 0)).smul hg

/-- First-order asymptotic characterization: under $F \in C^2$, $G \in C^1$, and zeroth-order
conjugacy at $\theta$, the first-order truncated conjugacy residual is $O(\varepsilon^2)$ iff
$\mathcal{L}(e^{(1)}, f^{(1)})(\theta) = \eta^{(1)}(\theta)$. -/
theorem isBigO_conjugacyResidual_truncSeries1_iff {F G : E → E} {e₀ e₁ : Θ → E}
    {f₀ f₁ : Θ → Θ} {θ : Θ} (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 1 G)
    (he₀ : DifferentiableAt ℝ e₀ θ) (he₁ : DifferentiableAt ℝ e₁ θ)
    (hconj₀ : conjugacyResidual F e₀ f₀ θ = 0) :
    ((fun ε : ℝ ↦
        conjugacyResidual (fun x ↦ F x + ε • G x) (truncSeries1 e₀ e₁ ε) (truncSeries1 f₀ f₁ ε) θ)
        =O[𝓝 (0 : ℝ)] fun ε : ℝ ↦ ε ^ 2) ↔
      homologicalLHS F e₀ f₀ e₁ f₁ θ = inhomogeneity1 G e₀ θ := by
  let γ : ℝ → E := fun ε ↦ e₀ θ + ε • e₁ θ
  have hγ1 : ContDiff ℝ 1 γ := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hγ_d : ∀ ε, HasDerivAt γ (e₁ θ) ε := fun ε ↦ (hasDerivAt_smul_id (e₁ θ) ε).const_add (e₀ θ)
  have hF_d1 : ∀ ε, HasDerivAt (fun s ↦ F (γ s)) (fderiv ℝ F (γ ε) (e₁ θ)) ε :=
    fun ε ↦ (hF.differentiable (by norm_num) (γ ε)).hasFDerivAt.comp_hasDerivAt ε (hγ_d ε)
  have hF_cd1 : ContDiff ℝ 1 (fun ε : ℝ ↦ fderiv ℝ F (γ ε) (e₁ θ)) :=
    ((hF.fderiv_right (by norm_num)).comp hγ1).clm_apply contDiff_const
  have hF_rem : (fun ε : ℝ ↦ F (γ ε) - F (e₀ θ) - ε • fderiv ℝ F (e₀ θ) (e₁ θ)) =O[𝓝 (0 : ℝ)]
      fun ε : ℝ ↦ ε ^ 2 := by simpa [γ] using isBigO_taylor1_of_contDiff_two hF_d1 hF_cd1
  have hG_rem : (fun ε : ℝ ↦ ε • (G (γ ε) - G (e₀ θ))) =O[𝓝 (0 : ℝ)] fun ε : ℝ ↦ ε ^ 2 := by
    simpa only [pow_one, Function.comp_def] using isBigO_mul_pow_left (m := 1) (n := 1)
      (isBigO_pow_one_of_contDiff_one (by simp [γ]) ((hG.comp hγ1).sub contDiff_const))
  have hquad := isBigO_smul_const (fun ε : ℝ ↦ ε ^ 2) (fderiv ℝ e₁ θ (f₁ θ))
  have hf0_eq : fderiv ℝ e₀ θ (f₀ θ) = F (e₀ θ) :=
    sub_eq_zero.mp (conjugacyResidual_apply F e₀ f₀ θ ▸ hconj₀)
  refine (isBigO_iff_eq_zero_of_sub_smul_pow (k := 1) ?_).trans sub_eq_zero
  refine ((hquad.sub hF_rem).sub hG_rem).congr' (Eventually.of_forall fun ε ↦ ?_) EventuallyEq.rfl
  dsimp only
  rw [conjugacyResidual_apply, fderiv_truncSeries1 ε he₀ he₁, truncSeries1_apply,
    truncSeries1_apply, homologicalLHS_apply, inhomogeneity1_apply, pow_one]
  simp only [γ, add_apply, smul_apply, map_add, map_smul, smul_add, smul_sub, smul_smul, sq,
    hf0_eq]
  abel

private lemma isBigO_conjugacyResidual_mixedPerturbation_sub {F G₁ G₂ : E → E} {e₀ e₁ e₂ : Θ → E}
    {f₀ f₁ f₂ : Θ → Θ} {θ : Θ} (hF : ContDiff ℝ 3 F) (hG₁ : ContDiff ℝ 2 G₁)
    (hG₂ : ContDiff ℝ 1 G₂) (he₀ : DifferentiableAt ℝ e₀ θ) (he₁ : DifferentiableAt ℝ e₁ θ)
    (he₂ : DifferentiableAt ℝ e₂ θ) (hconj₀ : conjugacyResidual F e₀ f₀ θ = 0)
    (hhom₁ : homologicalLHS F e₀ f₀ e₁ f₁ θ = inhomogeneity1 G₁ e₀ θ) :
    (fun ε : ℝ ↦
      conjugacyResidual (fun x ↦ F x + ε • G₁ x + ε ^ 2 • G₂ x)
        (truncSeries2 e₀ e₁ e₂ ε) (truncSeries2 f₀ f₁ f₂ ε) θ -
        ε ^ 2 • (homologicalLHS F e₀ f₀ e₂ f₂ θ -
          (inhomogeneity2 F G₁ e₀ e₁ f₁ θ + G₂ (e₀ θ)))) =O[𝓝 (0 : ℝ)]
      fun ε : ℝ ↦ ε ^ 3 := by
  let γ : ℝ → E := fun ε ↦ e₀ θ + ε • e₁ θ + ε ^ 2 • e₂ θ
  let γ' : ℝ → E := fun ε ↦ e₁ θ + ((2 : ℝ) * ε) • e₂ θ
  have hγ1 : ContDiff ℝ 1 γ :=
    (contDiff_const.add (contDiff_id.smul contDiff_const)).add
      ((contDiff_id.pow 2).smul contDiff_const)
  have hγ'1 : ContDiff ℝ 1 γ' :=
    contDiff_const.add ((contDiff_const.mul contDiff_id).smul contDiff_const)
  have hγ_d1 : ∀ ε, HasDerivAt γ (γ' ε) ε := fun ε ↦ by
    have hp : HasDerivAt (fun s : ℝ ↦ s ^ 2) ((2 : ℝ) * ε) ε := by
      convert hasDerivAt_pow 2 ε using 1; ring
    exact ((hasDerivAt_smul_id (e₁ θ) ε).const_add (e₀ θ)).fun_add (hp.smul_const (e₂ θ))
  have hγ_d2 : ∀ ε, HasDerivAt γ' ((2 : ℝ) • e₂ θ) ε := fun ε ↦ by
    have hsc : HasDerivAt (fun s : ℝ ↦ (2 : ℝ) * s) 2 ε := by
      simpa using (hasDerivAt_id ε).const_mul (2 : ℝ)
    exact (hsc.smul_const (e₂ θ)).const_add (e₁ θ)
  have hF' : ContDiff ℝ 2 (fderiv ℝ F) := hF.fderiv_right (by norm_num)
  have hF'' : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ F)) := hF'.fderiv_right (by norm_num)
  let ψF₁ : ℝ → E := fun ε ↦ fderiv ℝ F (γ ε) (γ' ε)
  let ψF₂ : ℝ → E := fun ε ↦
    fderiv ℝ (fderiv ℝ F) (γ ε) (γ' ε) (γ' ε) + fderiv ℝ F (γ ε) ((2 : ℝ) • e₂ θ)
  have hF_d1 : ∀ ε, HasDerivAt (fun s ↦ F (γ s)) (ψF₁ ε) ε :=
    fun ε ↦ (hF.differentiable (by norm_num) (γ ε)).hasFDerivAt.comp_hasDerivAt ε (hγ_d1 ε)
  have hF_d2 : ∀ ε, HasDerivAt ψF₁ (ψF₂ ε) ε := fun ε ↦ by
    have hc := (hF'.differentiable (by norm_num) (γ ε)).hasFDerivAt.comp_hasDerivAt ε (hγ_d1 ε)
    simpa only [ψF₁, ψF₂, Function.comp_def, add_comm] using hc.clm_apply (hγ_d2 ε)
  have hψF₂_cd : ContDiff ℝ 1 ψF₂ :=
    (((hF''.comp hγ1).clm_apply hγ'1).clm_apply hγ'1).add
      (((hF'.of_le one_le_two).comp hγ1).clm_apply contDiff_const)
  have hF_rem : (fun ε : ℝ ↦ F (γ ε) - F (e₀ θ) - ε • ψF₁ 0 -
      ((1 / 2 : ℝ) * ε ^ 2) • ψF₂ 0) =O[𝓝 (0 : ℝ)] fun ε : ℝ ↦ ε ^ 3 := by
    simpa [γ] using isBigO_taylor2_of_contDiff_three hF_d1 hF_d2 hψF₂_cd
  let ψG₁ : ℝ → E := fun ε ↦ fderiv ℝ G₁ (γ ε) (γ' ε)
  have hG₁_d1 : ∀ ε, HasDerivAt (fun s ↦ G₁ (γ s)) (ψG₁ ε) ε :=
    fun ε ↦ (hG₁.differentiable (by norm_num) (γ ε)).hasFDerivAt.comp_hasDerivAt ε (hγ_d1 ε)
  have hψG₁_cd : ContDiff ℝ 1 ψG₁ :=
    ((hG₁.fderiv_right (by norm_num)).comp hγ1).clm_apply hγ'1
  have hG₁_rem : (fun ε : ℝ ↦ ε • (G₁ (γ ε) - G₁ (e₀ θ) - ε • ψG₁ 0)) =O[𝓝 (0 : ℝ)]
      fun ε : ℝ ↦ ε ^ 3 := by
    simpa only [pow_one] using isBigO_mul_pow_left (m := 1)
      (by simpa [γ] using isBigO_taylor1_of_contDiff_two hG₁_d1 hψG₁_cd)
  have hG₂_rem : (fun ε : ℝ ↦ ε ^ 2 • (G₂ (γ ε) - G₂ (e₀ θ))) =O[𝓝 (0 : ℝ)]
      fun ε : ℝ ↦ ε ^ 3 := by
    simpa only [Function.comp_def] using isBigO_mul_pow_left (m := 2) (n := 1)
      (isBigO_pow_one_of_contDiff_one (by simp [γ]) ((hG₂.comp hγ1).sub contDiff_const))
  have hpoly3 :=
    isBigO_smul_const (fun ε : ℝ ↦ ε ^ 3) (fderiv ℝ e₂ θ (f₁ θ) + fderiv ℝ e₁ θ (f₂ θ))
  have hpoly4 : (fun ε : ℝ ↦ ε ^ 4 • fderiv ℝ e₂ θ (f₂ θ)) =O[𝓝 (0 : ℝ)] fun ε : ℝ ↦ ε ^ 3 := by
    refine isBigO_iff.mpr ⟨‖fderiv ℝ e₂ θ (f₂ θ)‖, ?_⟩
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with ε hε
    have hε1 : ‖ε‖ ≤ 1 := (by simpa [dist_zero_right] using hε : ‖ε‖ < 1).le
    rw [norm_smul, norm_pow, norm_pow]
    calc ‖ε‖ ^ 4 * ‖fderiv ℝ e₂ θ (f₂ θ)‖
      _ = ‖ε‖ * (‖fderiv ℝ e₂ θ (f₂ θ)‖ * ‖ε‖ ^ 3) := by ring
      _ ≤ 1 * (‖fderiv ℝ e₂ θ (f₂ θ)‖ * ‖ε‖ ^ 3) := by gcongr
      _ = ‖fderiv ℝ e₂ θ (f₂ θ)‖ * ‖ε‖ ^ 3 := one_mul _
  have hf0_eq : fderiv ℝ e₀ θ (f₀ θ) = F (e₀ θ) :=
    sub_eq_zero.mp (conjugacyResidual_apply F e₀ f₀ θ ▸ hconj₀)
  have hf1_eq : fderiv ℝ e₁ θ (f₀ θ) + fderiv ℝ e₀ θ (f₁ θ) =
      fderiv ℝ F (e₀ θ) (e₁ θ) + G₁ (e₀ θ) := by
    rw [homologicalLHS_apply, inhomogeneity1_apply] at hhom₁
    calc fderiv ℝ e₁ θ (f₀ θ) + fderiv ℝ e₀ θ (f₁ θ)
      _ = (fderiv ℝ e₁ θ (f₀ θ) - fderiv ℝ F (e₀ θ) (e₁ θ) + fderiv ℝ e₀ θ (f₁ θ)) +
            fderiv ℝ F (e₀ θ) (e₁ θ) := by abel
      _ = fderiv ℝ F (e₀ θ) (e₁ θ) + G₁ (e₀ θ) := by rw [hhom₁, add_comm]
  have hψF₁_zero : ψF₁ 0 = fderiv ℝ F (e₀ θ) (e₁ θ) := by simp [ψF₁, γ, γ']
  have hψG₁_zero : ψG₁ 0 = inhomU G₁ e₀ e₁ θ := by simp [ψG₁, γ, γ']
  have hψF₂_half : ∀ ε : ℝ, ((1 / 2 : ℝ) * ε ^ 2) • ψF₂ 0 =
      ε ^ 2 • inhomW F e₀ e₁ θ + ε ^ 2 • fderiv ℝ F (e₀ θ) (e₂ θ) := fun ε ↦ by
    simp only [ψF₂, γ, γ', inhomW_apply, mul_zero, zero_pow two_ne_zero, zero_smul, add_zero,
      map_smul, smul_add, smul_smul]
    congr 2 <;> ring
  refine ((((hpoly3.add hpoly4).sub hF_rem).sub hG₁_rem).sub hG₂_rem).congr'
    (Eventually.of_forall fun ε ↦ ?_) EventuallyEq.rfl
  dsimp only
  rw [conjugacyResidual_apply, fderiv_truncSeries2 ε he₀ he₁ he₂, truncSeries2_apply,
    truncSeries2_apply, homologicalLHS_apply, inhomogeneity2_apply, inhomV_apply, hψF₁_zero,
    hψG₁_zero, hψF₂_half ε]
  have hexp : fderiv ℝ e₀ θ (f₀ θ + ε • f₁ θ + ε ^ 2 • f₂ θ) +
      ε • fderiv ℝ e₁ θ (f₀ θ + ε • f₁ θ + ε ^ 2 • f₂ θ) +
      ε ^ 2 • fderiv ℝ e₂ θ (f₀ θ + ε • f₁ θ + ε ^ 2 • f₂ θ) =
      fderiv ℝ e₀ θ (f₀ θ) + ε • (fderiv ℝ e₁ θ (f₀ θ) + fderiv ℝ e₀ θ (f₁ θ)) +
        ε ^ 2 • (fderiv ℝ e₂ θ (f₀ θ) + fderiv ℝ e₁ θ (f₁ θ) + fderiv ℝ e₀ θ (f₂ θ)) +
        ε ^ 3 • (fderiv ℝ e₂ θ (f₁ θ) + fderiv ℝ e₁ θ (f₂ θ)) +
        ε ^ 4 • fderiv ℝ e₂ θ (f₂ θ) := by
    simp only [map_add, map_smul, smul_add, smul_smul]
    rw [show ε * ε = ε ^ 2 by ring, show ε * ε ^ 2 = ε ^ 3 by ring,
      show ε ^ 2 * ε = ε ^ 3 by ring, show ε ^ 2 * ε ^ 2 = ε ^ 4 by ring]
    abel
  simp only [γ, add_apply, smul_apply]
  rw [hexp, hf0_eq, hf1_eq]
  simp only [smul_add, smul_sub, smul_neg, smul_smul, ← sq]
  abel

/-- Mixed-order second-order asymptotic characterization for
$V_\varepsilon(x) = F(x) + \varepsilon\,G_1(x) + \varepsilon^2\,G_2(x)$. -/
theorem isBigO_conjugacyResidual_mixedPerturbation_iff {F G₁ G₂ : E → E} {e₀ e₁ e₂ : Θ → E}
    {f₀ f₁ f₂ : Θ → Θ} {θ : Θ} (hF : ContDiff ℝ 3 F) (hG₁ : ContDiff ℝ 2 G₁)
    (hG₂ : ContDiff ℝ 1 G₂) (he₀ : DifferentiableAt ℝ e₀ θ) (he₁ : DifferentiableAt ℝ e₁ θ)
    (he₂ : DifferentiableAt ℝ e₂ θ) (hconj₀ : conjugacyResidual F e₀ f₀ θ = 0)
    (hhom₁ : homologicalLHS F e₀ f₀ e₁ f₁ θ = inhomogeneity1 G₁ e₀ θ) :
    ((fun ε : ℝ ↦
        conjugacyResidual (fun x ↦ F x + ε • G₁ x + ε ^ 2 • G₂ x)
          (truncSeries2 e₀ e₁ e₂ ε) (truncSeries2 f₀ f₁ f₂ ε) θ) =O[𝓝 (0 : ℝ)]
        fun ε : ℝ ↦ ε ^ 3) ↔
      homologicalLHS F e₀ f₀ e₂ f₂ θ = inhomogeneity2 F G₁ e₀ e₁ f₁ θ + G₂ (e₀ θ) :=
  (isBigO_iff_eq_zero_of_sub_smul_pow (k := 2)
    (isBigO_conjugacyResidual_mixedPerturbation_sub (f₂ := f₂) hF hG₁ hG₂ he₀ he₁ he₂ hconj₀
      hhom₁)).trans sub_eq_zero

/-- Second-order remainder estimate for $V_\varepsilon(x) = F(x) + \varepsilon\,G(x)$. -/
theorem isBigO_conjugacyResidual_truncSeries2_sub {F G : E → E} {e₀ e₁ e₂ : Θ → E}
    {f₀ f₁ f₂ : Θ → Θ} {θ : Θ} (hF : ContDiff ℝ 3 F) (hG : ContDiff ℝ 2 G)
    (he₀ : DifferentiableAt ℝ e₀ θ) (he₁ : DifferentiableAt ℝ e₁ θ)
    (he₂ : DifferentiableAt ℝ e₂ θ) (hconj₀ : conjugacyResidual F e₀ f₀ θ = 0)
    (hhom₁ : homologicalLHS F e₀ f₀ e₁ f₁ θ = inhomogeneity1 G e₀ θ) :
    (fun ε : ℝ ↦
      conjugacyResidual (fun x ↦ F x + ε • G x)
        (truncSeries2 e₀ e₁ e₂ ε) (truncSeries2 f₀ f₁ f₂ ε) θ -
        ε ^ 2 • (homologicalLHS F e₀ f₀ e₂ f₂ θ - inhomogeneity2 F G e₀ e₁ f₁ θ)) =O[𝓝 (0 : ℝ)]
      fun ε : ℝ ↦ ε ^ 3 := by
  simpa only [smul_zero, add_zero] using isBigO_conjugacyResidual_mixedPerturbation_sub
    (G₂ := fun _ ↦ 0) (f₂ := f₂) hF hG contDiff_const he₀ he₁ he₂ hconj₀ hhom₁

/-- Second-order asymptotic characterization of the order-$\varepsilon^2$ homological equation. -/
theorem isBigO_conjugacyResidual_truncSeries2_iff {F G : E → E} {e₀ e₁ e₂ : Θ → E}
    {f₀ f₁ f₂ : Θ → Θ} {θ : Θ} (hF : ContDiff ℝ 3 F) (hG : ContDiff ℝ 2 G)
    (he₀ : DifferentiableAt ℝ e₀ θ) (he₁ : DifferentiableAt ℝ e₁ θ)
    (he₂ : DifferentiableAt ℝ e₂ θ) (hconj₀ : conjugacyResidual F e₀ f₀ θ = 0)
    (hhom₁ : homologicalLHS F e₀ f₀ e₁ f₁ θ = inhomogeneity1 G e₀ θ) :
    ((fun ε : ℝ ↦
        conjugacyResidual (fun x ↦ F x + ε • G x)
          (truncSeries2 e₀ e₁ e₂ ε) (truncSeries2 f₀ f₁ f₂ ε) θ) =O[𝓝 (0 : ℝ)]
        fun ε : ℝ ↦ ε ^ 3) ↔
      homologicalLHS F e₀ f₀ e₂ f₂ θ = inhomogeneity2 F G e₀ e₁ f₁ θ :=
  (isBigO_iff_eq_zero_of_sub_smul_pow (k := 2)
    (isBigO_conjugacyResidual_truncSeries2_sub (f₂ := f₂) hF hG he₀ he₁ he₂ hconj₀ hhom₁)).trans
    sub_eq_zero

end HomologicalEquations

/-! ### Tangential / Floquet-normal bundle splitting and homological solver -/

section FloquetSplitting

variable {Θ N E : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
  [NormedAddCommGroup N] [NormedSpace ℝ N] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Tangential and Floquet-normal decomposition $T(\theta)g^{(\ell)}(\theta) +
N(\theta)h^{(\ell)}(\theta)$. -/
def splitEmbedding (T_op : Θ → (Θ →L[ℝ] E)) (N_op : Θ → (N →L[ℝ] E)) (gₗ : Θ → Θ) (hₗ : Θ → N)
    (θ : Θ) : E := T_op θ (gₗ θ) + N_op θ (hₗ θ)
lemma splitEmbedding_def (T_op : Θ → (Θ →L[ℝ] E)) (N_op : Θ → (N →L[ℝ] E)) (gₗ : Θ → Θ)
    (hₗ : Θ → N) (θ : Θ) : splitEmbedding T_op N_op gₗ hₗ θ = T_op θ (gₗ θ) + N_op θ (hₗ θ) := rfl
@[simp, grind =]
lemma splitEmbedding_apply (T_op : Θ → (Θ →L[ℝ] E)) (N_op : Θ → (N →L[ℝ] E)) (gₗ : Θ → Θ)
    (hₗ : Θ → N) (θ : Θ) : splitEmbedding T_op N_op gₗ hₗ θ = T_op θ (gₗ θ) + N_op θ (hₗ θ) := rfl
/-- Specialization of `Dynamics.splitEmbedding` at zero tangential reparameterization. -/
lemma splitEmbedding_zero_left (T_op : Θ → (Θ →L[ℝ] E)) (N_op : Θ → (N →L[ℝ] E)) (hₗ : Θ → N)
    (θ : Θ) : splitEmbedding T_op N_op 0 hₗ θ = N_op θ (hₗ θ) := by simp

/-- Tangential and Floquet-normal bundle splitting along an unperturbed torus $e^{(0)}$. -/
def IsFloquetSplitting (F : E → E) (e₀ : Θ → E) (ω : Θ) (T_op : Θ → (Θ →L[ℝ] E))
    (N_op : Θ → (N →L[ℝ] E)) (L_op : Θ → (N →L[ℝ] N)) (P_op : Θ → (E →L[ℝ] E))
    (T_inv : Θ → (E →L[ℝ] Θ)) (N_inv : Θ → (E →L[ℝ] N)) : Prop :=
  ∀ θ : Θ,
    HasFDerivAt e₀ (T_op θ) θ ∧ T_op θ ω = F (e₀ θ) ∧
      (∀ g, P_op θ (T_op θ g) = T_op θ g) ∧ (∀ h, P_op θ (N_op θ h) = 0) ∧
      (∀ g, T_inv θ (T_op θ g) = g) ∧ (∀ h, N_inv θ (N_op θ h) = h) ∧
      (∀ w, T_op θ (T_inv θ (P_op θ w)) + N_op θ (N_inv θ (w - P_op θ w)) = w) ∧
      (DifferentiableAt ℝ T_op θ ∧ ∀ g, (fderiv ℝ T_op θ ω) g = fderiv ℝ F (e₀ θ) (T_op θ g)) ∧
      (DifferentiableAt ℝ N_op θ ∧
        ∀ h, (fderiv ℝ N_op θ ω) h - fderiv ℝ F (e₀ θ) (N_op θ h) = -(N_op θ (L_op θ h)))
lemma isFloquetSplitting_def (F : E → E) (e₀ : Θ → E) (ω : Θ) (T_op : Θ → (Θ →L[ℝ] E))
    (N_op : Θ → (N →L[ℝ] E)) (L_op : Θ → (N →L[ℝ] N)) (P_op : Θ → (E →L[ℝ] E))
    (T_inv : Θ → (E →L[ℝ] Θ)) (N_inv : Θ → (E →L[ℝ] N)) :
    IsFloquetSplitting F e₀ ω T_op N_op L_op P_op T_inv N_inv =
      ∀ θ : Θ,
        HasFDerivAt e₀ (T_op θ) θ ∧ T_op θ ω = F (e₀ θ) ∧
          (∀ g, P_op θ (T_op θ g) = T_op θ g) ∧ (∀ h, P_op θ (N_op θ h) = 0) ∧
          (∀ g, T_inv θ (T_op θ g) = g) ∧ (∀ h, N_inv θ (N_op θ h) = h) ∧
          (∀ w, T_op θ (T_inv θ (P_op θ w)) + N_op θ (N_inv θ (w - P_op θ w)) = w) ∧
          (DifferentiableAt ℝ T_op θ ∧
            ∀ g, (fderiv ℝ T_op θ ω) g = fderiv ℝ F (e₀ θ) (T_op θ g)) ∧
          (DifferentiableAt ℝ N_op θ ∧
            ∀ h, (fderiv ℝ N_op θ ω) h - fderiv ℝ F (e₀ θ) (N_op θ h) = -(N_op θ (L_op θ h))) :=
  rfl

section SplittingTheorems

variable {F : E → E} {e₀ : Θ → E} {ω : Θ} {T_op : Θ → (Θ →L[ℝ] E)} {N_op : Θ → (N →L[ℝ] E)}
  {L_op : Θ → (N →L[ℝ] N)} {P_op : Θ → (E →L[ℝ] E)} {T_inv : Θ → (E →L[ℝ] Θ)}
  {N_inv : Θ → (E →L[ℝ] N)}

/-- Under `Dynamics.IsFloquetSplitting`, $e^{(0)}$ intertwines $\omega$ with $F$. -/
theorem IsFloquetSplitting.isConjugateParametrization
    (h : IsFloquetSplitting F e₀ ω T_op N_op L_op P_op T_inv N_inv) :
    IsConjugateParametrization F e₀ (fun _ ↦ ω) :=
  isConjugateParametrization_iff.mpr fun θ ↦ (h θ).1.fderiv ▸ (h θ).2.1

/-- Bridge to `Dynamics.IsAmplitudeSplitting` at each phase $\theta$. -/
theorem IsFloquetSplitting.isAmplitudeSplitting
    (h : IsFloquetSplitting F e₀ ω T_op N_op L_op P_op T_inv N_inv) (θ : Θ) :
    Dynamics.IsAmplitudeSplitting ((T_inv θ).comp (P_op θ)) (T_op θ) :=
  Dynamics.isAmplitudeSplitting_iff.mpr fun g ↦ by simp [(h θ).2.2.1 g, (h θ).2.2.2.2.1 g]

/-- Reconstruction of the tangential projection $T(\theta)(T^+(\theta)(\Pi(\theta)w)) =
\Pi(\theta)w$. -/
theorem IsFloquetSplitting.tang_comp_tangInv_proj
    (h : IsFloquetSplitting F e₀ ω T_op N_op L_op P_op T_inv N_inv) (θ : Θ) (w : E) :
    T_op θ (T_inv θ (P_op θ w)) = P_op θ w := by
  have hdecomp := congrArg (P_op θ) ((h θ).2.2.2.2.2.2.1 w)
  rwa [map_add, (h θ).2.2.1, (h θ).2.2.2.1, add_zero] at hdecomp

/-- Reconstruction of the normal projection $N(\theta)(N^+(\theta)(w - \Pi(\theta)w)) =
w - \Pi(\theta)w$. -/
theorem IsFloquetSplitting.norm_comp_normInv_sub_proj
    (h : IsFloquetSplitting F e₀ ω T_op N_op L_op P_op T_inv N_inv) (θ : Θ) (w : E) :
    N_op θ (N_inv θ (w - P_op θ w)) = w - P_op θ w := by
  have hdecomp := (h θ).2.2.2.2.2.2.1 w
  rw [h.tang_comp_tangInv_proj θ w] at hdecomp
  exact eq_sub_iff_add_eq'.mpr hdecomp

/-- Idempotence $\Pi(\theta)(\Pi(\theta)w) = \Pi(\theta)w$ of the tangential projector. -/
theorem IsFloquetSplitting.proj_idem
    (h : IsFloquetSplitting F e₀ ω T_op N_op L_op P_op T_inv N_inv) (θ : Θ) (w : E) :
    P_op θ (P_op θ w) = P_op θ w := by
  rw [← h.tang_comp_tangInv_proj θ w, (h θ).2.2.1]

/-- Under `Dynamics.IsFloquetSplitting`, `Dynamics.homologicalLHS` decouples into tangential and
Floquet-normal operators. -/
theorem homologicalLHS_splitEmbedding
    (hsplit : IsFloquetSplitting F e₀ ω T_op N_op L_op P_op T_inv N_inv)
    {gₗ : Θ → Θ} {hₗ : Θ → N} (fₗ : Θ → Θ) {θ : Θ}
    (hg : DifferentiableAt ℝ gₗ θ) (hh : DifferentiableAt ℝ hₗ θ) :
    homologicalLHS F e₀ (fun _ ↦ ω) (splitEmbedding T_op N_op gₗ hₗ) fₗ θ =
      T_op θ (fderiv ℝ gₗ θ ω + fₗ θ) + N_op θ (fderiv ℝ hₗ θ ω - L_op θ (hₗ θ)) := by
  obtain ⟨he₀, _, _, _, _, _, _, ⟨hT_diff, hT_flow⟩, ⟨hN_diff, hN_floq⟩⟩ := hsplit θ
  have hfSplit : fderiv ℝ (splitEmbedding T_op N_op gₗ hₗ) θ =
      ((T_op θ).comp (fderiv ℝ gₗ θ) + (fderiv ℝ T_op θ).flip (gₗ θ)) +
        ((N_op θ).comp (fderiv ℝ hₗ θ) + (fderiv ℝ N_op θ).flip (hₗ θ)) :=
    ((hT_diff.hasFDerivAt.clm_apply hg.hasFDerivAt).add
      (hN_diff.hasFDerivAt.clm_apply hh.hasFDerivAt)).fderiv
  rw [homologicalLHS_apply, hfSplit, he₀.fderiv, splitEmbedding_apply]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, map_add,
    map_sub]
  rw [hT_flow (gₗ θ), eq_add_of_sub_eq (hN_floq (hₗ θ))]
  abel

/-- Projected form of the $\ell$-th order homological equation. -/
theorem homologicalLHS_splitEmbedding_eq_iff_proj
    (hsplit : IsFloquetSplitting F e₀ ω T_op N_op L_op P_op T_inv N_inv)
    {gₗ : Θ → Θ} {hₗ : Θ → N} (fₗ : Θ → Θ) (η : Θ → E) {θ : Θ}
    (hg : DifferentiableAt ℝ gₗ θ) (hh : DifferentiableAt ℝ hₗ θ) :
    homologicalLHS F e₀ (fun _ ↦ ω) (splitEmbedding T_op N_op gₗ hₗ) fₗ θ = η θ ↔
      T_op θ (fderiv ℝ gₗ θ ω + fₗ θ) = P_op θ (η θ) ∧
        N_op θ (fderiv ℝ hₗ θ ω - L_op θ (hₗ θ)) = η θ - P_op θ (η θ) := by
  rw [homologicalLHS_splitEmbedding hsplit fₗ hg hh]
  refine ⟨fun heq ↦ ?_, fun ⟨hT, hN⟩ ↦ by rw [hT, hN, add_sub_cancel]⟩
  have hP := congrArg (P_op θ) heq
  rw [map_add, (hsplit θ).2.2.1, (hsplit θ).2.2.2.1, add_zero] at hP
  exact ⟨hP, eq_sub_of_add_eq' (hP ▸ heq)⟩

/-- Pseudo-inverse solved form of the $\ell$-th order homological equation. -/
theorem homologicalLHS_splitEmbedding_eq_iff_solve
    (hsplit : IsFloquetSplitting F e₀ ω T_op N_op L_op P_op T_inv N_inv)
    {gₗ : Θ → Θ} {hₗ : Θ → N} (fₗ : Θ → Θ) (η : Θ → E) {θ : Θ}
    (hg : DifferentiableAt ℝ gₗ θ) (hh : DifferentiableAt ℝ hₗ θ) :
    homologicalLHS F e₀ (fun _ ↦ ω) (splitEmbedding T_op N_op gₗ hₗ) fₗ θ = η θ ↔
      fderiv ℝ gₗ θ ω + fₗ θ = T_inv θ (P_op θ (η θ)) ∧
        fderiv ℝ hₗ θ ω - L_op θ (hₗ θ) = N_inv θ (η θ - P_op θ (η θ)) := by
  rw [homologicalLHS_splitEmbedding_eq_iff_proj hsplit fₗ η hg hh]
  refine and_congr ⟨fun hT ↦ ?_, fun hT ↦ by rw [hT, hsplit.tang_comp_tangInv_proj θ (η θ)]⟩
    ⟨fun hN ↦ ?_, fun hN ↦ by rw [hN, hsplit.norm_comp_normInv_sub_proj θ (η θ)]⟩
  · simpa only [(hsplit θ).2.2.2.2.1] using congrArg (T_inv θ) hT
  · simpa only [(hsplit θ).2.2.2.2.2.1] using congrArg (N_inv θ) hN

/-- Uncoupled-phase gauge specialization ($g^{(\ell)} = 0$) of the solved homological equation. -/
theorem homologicalLHS_splitEmbedding_zero_tangential_iff
    (hsplit : IsFloquetSplitting F e₀ ω T_op N_op L_op P_op T_inv N_inv)
    {hₗ : Θ → N} (fₗ : Θ → Θ) (η : Θ → E) {θ : Θ} (hh : DifferentiableAt ℝ hₗ θ) :
    homologicalLHS F e₀ (fun _ ↦ ω) (splitEmbedding T_op N_op 0 hₗ) fₗ θ = η θ ↔
      fₗ θ = T_inv θ (P_op θ (η θ)) ∧
        fderiv ℝ hₗ θ ω - L_op θ (hₗ θ) = N_inv θ (η θ - P_op θ (η θ)) := by
  have hg0 : DifferentiableAt ℝ (0 : Θ → Θ) θ := differentiableAt_const 0
  have hf0 : fderiv ℝ (0 : Θ → Θ) θ ω = 0 := by
    change fderiv ℝ (fun _ : Θ ↦ (0 : Θ)) θ ω = 0; simp
  simpa only [hf0, zero_add] using homologicalLHS_splitEmbedding_eq_iff_solve hsplit fₗ η hg0 hh

/-- Winfree–Kuramoto Method I phase-sensitivity identification
$Z = T^+(\theta) \circ \Pi(\theta)$. -/
theorem phaseSensitivity_eq_tangInv_comp_proj
    (hsplit : IsFloquetSplitting F e₀ ω T_op N_op L_op P_op T_inv N_inv) {θ : Θ}
    (Z : E →L[ℝ] Θ) (hZT : ∀ g, Z (T_op θ g) = g) (hZN : ∀ h, Z (N_op θ h) = 0) :
    Z = (T_inv θ).comp (P_op θ) := by
  ext w
  conv_lhs => rw [← (hsplit θ).2.2.2.2.2.2.1 w]
  rw [map_add, hZT, hZN, add_zero, ContinuousLinearMap.comp_apply]

/-- Equivalence of Winfree–Kuramoto Method I with the first-order parametrization method
($g^{(1)} = 0$). -/
theorem firstOrderVelocity_eq_methodI_of_homologicalLHS {G : E → E}
    (hsplit : IsFloquetSplitting F e₀ ω T_op N_op L_op P_op T_inv N_inv)
    {h₁ : Θ → N} {f₁ : Θ → Θ} {θ : Θ} (Z : E →L[ℝ] Θ)
    (hZT : ∀ g, Z (T_op θ g) = g) (hZN : ∀ h, Z (N_op θ h) = 0)
    (hh₁ : DifferentiableAt ℝ h₁ θ)
    (hhom₁ : homologicalLHS F e₀ (fun _ ↦ ω) (splitEmbedding T_op N_op 0 h₁) f₁ θ =
      inhomogeneity1 G e₀ θ) (ε : ℝ) :
    f₁ θ = Z (G (e₀ θ)) ∧ truncSeries1 (fun _ ↦ ω) f₁ ε θ = ω + ε • Z (G (e₀ θ)) := by
  have hf₁ : f₁ θ = T_inv θ (P_op θ (inhomogeneity1 G e₀ θ)) :=
    ((homologicalLHS_splitEmbedding_zero_tangential_iff hsplit f₁ (inhomogeneity1 G e₀) hh₁).mp
      hhom₁).1
  have hf₁' : f₁ θ = Z (G (e₀ θ)) := by
    rw [hf₁, phaseSensitivity_eq_tangInv_comp_proj hsplit Z hZT hZN,
      ContinuousLinearMap.comp_apply, inhomogeneity1_apply]
  exact ⟨hf₁', by simp [hf₁']⟩

end SplittingTheorems

end FloquetSplitting

/-! ### Near-identity averaging and comparisons with Winfree–Kuramoto Methods I and II -/

section NearIdentityAndKuramoto

variable {Θ E : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- First-order near-identity phase averaging transformation
$q(\theta) = \theta + \varepsilon\hat{g}^{(1)}((g^{(0)})^{-1}(\theta))$. -/
def nearIdentityMap1 (g₀ : Θ ≃L[ℝ] Θ) (gHat₁ : Θ → Θ) (ε : ℝ) (θ : Θ) : Θ :=
  θ + ε • gHat₁ (g₀.symm θ)
lemma nearIdentityMap1_def (g₀ : Θ ≃L[ℝ] Θ) (gHat₁ : Θ → Θ) (ε : ℝ) (θ : Θ) :
    nearIdentityMap1 g₀ gHat₁ ε θ = θ + ε • gHat₁ (g₀.symm θ) := rfl
@[simp, grind =]
lemma nearIdentityMap1_apply (g₀ : Θ ≃L[ℝ] Θ) (gHat₁ : Θ → Θ) (ε : ℝ) (θ : Θ) :
    nearIdentityMap1 g₀ gHat₁ ε θ = θ + ε • gHat₁ (g₀.symm θ) := rfl
@[simp]
lemma nearIdentityMap1_zero (g₀ : Θ ≃L[ℝ] Θ) (gHat₁ : Θ → Θ) :
    nearIdentityMap1 g₀ gHat₁ 0 = id := by ext θ; simp
@[simp]
lemma nearIdentityMap1_refl_apply (gHat₁ : Θ → Θ) (ε : ℝ) (θ : Θ) :
    nearIdentityMap1 (ContinuousLinearEquiv.refl ℝ Θ) gHat₁ ε θ = θ + ε • gHat₁ θ := by simp

/-- Second-order near-identity phase averaging transformation. -/
def nearIdentityMap2 (g₀ : Θ ≃L[ℝ] Θ) (gHat₁ gHat₂ : Θ → Θ) (ε : ℝ) (θ : Θ) : Θ :=
  θ + ε • gHat₁ (g₀.symm θ) + ε ^ 2 • gHat₂ (g₀.symm θ)
lemma nearIdentityMap2_def (g₀ : Θ ≃L[ℝ] Θ) (gHat₁ gHat₂ : Θ → Θ) (ε : ℝ) (θ : Θ) :
    nearIdentityMap2 g₀ gHat₁ gHat₂ ε θ =
      θ + ε • gHat₁ (g₀.symm θ) + ε ^ 2 • gHat₂ (g₀.symm θ) := rfl
@[simp, grind =]
lemma nearIdentityMap2_apply (g₀ : Θ ≃L[ℝ] Θ) (gHat₁ gHat₂ : Θ → Θ) (ε : ℝ) (θ : Θ) :
    nearIdentityMap2 g₀ gHat₁ gHat₂ ε θ =
      θ + ε • gHat₁ (g₀.symm θ) + ε ^ 2 • gHat₂ (g₀.symm θ) := rfl
@[simp]
lemma nearIdentityMap2_zero (g₀ : Θ ≃L[ℝ] Θ) (gHat₁ gHat₂ : Θ → Θ) :
    nearIdentityMap2 g₀ gHat₁ gHat₂ 0 = id := by ext θ; simp
@[simp]
lemma nearIdentityMap2_refl_apply (gHat₁ gHat₂ : Θ → Θ) (ε : ℝ) (θ : Θ) :
    nearIdentityMap2 (ContinuousLinearEquiv.refl ℝ Θ) gHat₁ gHat₂ ε θ =
      θ + ε • gHat₁ θ + ε ^ 2 • gHat₂ θ := by simp

/-- Composing $\hat{g} = g^{(0)} + \varepsilon\hat{g}^{(1)}$ with $(g^{(0)})^{-1}$ yields
`Dynamics.nearIdentityMap1`. -/
theorem truncSeries1_comp_symm_eq_nearIdentityMap1 (g₀ : Θ ≃L[ℝ] Θ) (gHat₁ : Θ → Θ)
    (ε : ℝ) (θ : Θ) :
    truncSeries1 (fun ϑ ↦ g₀ ϑ) gHat₁ ε (g₀.symm θ) = nearIdentityMap1 g₀ gHat₁ ε θ := by simp

/-- Composing $\hat{g} = g^{(0)} + \varepsilon\hat{g}^{(1)} + \varepsilon^2\hat{g}^{(2)}$ with
$(g^{(0)})^{-1}$ yields `Dynamics.nearIdentityMap2`. -/
theorem truncSeries2_comp_symm_eq_nearIdentityMap2 (g₀ : Θ ≃L[ℝ] Θ) (gHat₁ gHat₂ : Θ → Θ)
    (ε : ℝ) (θ : Θ) :
    truncSeries2 (fun ϑ ↦ g₀ ϑ) gHat₁ gHat₂ ε (g₀.symm θ) =
      nearIdentityMap2 g₀ gHat₁ gHat₂ ε θ := by simp

/-- First-order averaging conjugacy identity up to the quadratic remainder
$\varepsilon^2\,\mathrm{d}\hat{g}^{(1)}(\theta)[\hat{f}^{(1)}(\theta)]$. -/
theorem fderiv_nearIdentityMap1_refl_sub_truncSeries1 {gHat₁ fHat₁ fCheck₁ : Θ → Θ} {ω θ : Θ}
    (ε : ℝ) (hg : DifferentiableAt ℝ gHat₁ θ)
    (havg : fderiv ℝ gHat₁ θ ω + fHat₁ θ = fCheck₁ θ) :
    fderiv ℝ (nearIdentityMap1 (ContinuousLinearEquiv.refl ℝ Θ) gHat₁ ε) θ
        (truncSeries1 (fun _ ↦ ω) fHat₁ ε θ) -
      truncSeries1 (fun _ ↦ ω) fCheck₁ ε θ =
      ε ^ 2 • fderiv ℝ gHat₁ θ (fHat₁ θ) := by
  have heq : nearIdentityMap1 (ContinuousLinearEquiv.refl ℝ Θ) gHat₁ ε =
      truncSeries1 id gHat₁ ε := by ext ϑ; simp
  rw [heq, fderiv_truncSeries1 ε differentiableAt_id hg, (hasFDerivAt_id θ).fderiv,
    truncSeries1_apply, truncSeries1_apply, ← havg]
  simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, map_add, map_smul, smul_add,
    smul_smul, sq]
  abel

/-- Asymptotic $O(\varepsilon^2)$ bound for the first-order near-identity averaging residual. -/
theorem isBigO_fderiv_nearIdentityMap1_refl_sub_truncSeries1 {gHat₁ fHat₁ fCheck₁ : Θ → Θ}
    {ω θ : Θ} (hg : DifferentiableAt ℝ gHat₁ θ)
    (havg : fderiv ℝ gHat₁ θ ω + fHat₁ θ = fCheck₁ θ) :
    (fun ε : ℝ ↦
      fderiv ℝ (nearIdentityMap1 (ContinuousLinearEquiv.refl ℝ Θ) gHat₁ ε) θ
          (truncSeries1 (fun _ ↦ ω) fHat₁ ε θ) -
        truncSeries1 (fun _ ↦ ω) fCheck₁ ε θ) =O[𝓝 (0 : ℝ)] fun ε : ℝ ↦ ε ^ 2 := by
  rw [show (fun ε : ℝ ↦
      fderiv ℝ (nearIdentityMap1 (ContinuousLinearEquiv.refl ℝ Θ) gHat₁ ε) θ
          (truncSeries1 (fun _ ↦ ω) fHat₁ ε θ) -
        truncSeries1 (fun _ ↦ ω) fCheck₁ ε θ) =
      fun ε : ℝ ↦ ε ^ 2 • fderiv ℝ gHat₁ θ (fHat₁ θ) from
    funext fun ε ↦ fderiv_nearIdentityMap1_refl_sub_truncSeries1 ε hg havg]
  exact isBigO_smul_const (fun ε : ℝ ↦ ε ^ 2) _

/-- Exact equivalence between Kuramoto's Method II equation and vanishing of
`Dynamics.conjugacyResidual` for $e = \chi + \varepsilon\rho$ and $f = \omega + \varepsilon q$. -/
theorem kuramotoMethodII_eq_iff_conjugacyResidual_eq_zero {F G : E → E} {χ ρ : Θ → E}
    {q : Θ → Θ} {ω θ : Θ} (ε : ℝ) (hχ : DifferentiableAt ℝ χ θ) (hρ : DifferentiableAt ℝ ρ θ) :
    fderiv ℝ χ θ (ω + ε • q θ) + ε • fderiv ℝ ρ θ (ω + ε • q θ) =
        F (χ θ + ε • ρ θ) + ε • G (χ θ + ε • ρ θ) ↔
      conjugacyResidual (fun x ↦ F x + ε • G x) (truncSeries1 χ ρ ε)
        (truncSeries1 (fun _ ↦ ω) q ε) θ = 0 := by
  rw [conjugacyResidual_apply, fderiv_truncSeries1 ε hχ hρ, truncSeries1_apply,
    truncSeries1_apply, add_apply, smul_apply, sub_eq_zero]

end NearIdentityAndKuramoto

/-- Under linear pairwise coupling $G(x)_k = \sum_j A_{kj}(x_j)$, the first-order
phase-sensitivity pairing $Z_k(G(e^{(0)}(\theta))_k)$ decomposes into the pairwise sum
$\sum_j Z_k(A_{kj}(e^{(0)}(\theta)_j))$. -/
theorem phaseSensitivity_linearCoupling_apply {n : ℕ} {Θ E Ψ : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup Ψ] [NormedSpace ℝ Ψ]
    (A : Fin n → Fin n → (E →L[ℝ] E)) {G : (Fin n → E) → (Fin n → E)} (k : Fin n)
    (hG : ∀ x, G x k = ∑ j, A k j (x j)) (Z_k : E →L[ℝ] Ψ) (e₀ : Θ → (Fin n → E)) (θ : Θ) :
    Z_k (G (e₀ θ) k) = ∑ j, Z_k (A k j (e₀ θ j)) := by
  rw [hG (e₀ θ), map_sum]

/-! ### Concrete planar limit-cycle Floquet splitting witness -/

section PlanarWitness

/-- Uncoupled planar phase-amplitude vector field $F(x, y) = (\omega, -2ay)$. -/
def planarPhaseField (ω a : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (ω, -2 * a * p.2)
@[simp, grind =]
lemma planarPhaseField_apply (ω a : ℝ) (p : ℝ × ℝ) :
    planarPhaseField ω a p = (ω, -2 * a * p.2) := rfl

/-- Unperturbed invariant-manifold embedding $e^{(0)}(\theta) = (\theta, 0)$. -/
def planarLimitEmbed (θ : ℝ) : ℝ × ℝ := (θ, 0)
@[simp, grind =]
lemma planarLimitEmbed_apply (θ : ℝ) : planarLimitEmbed θ = (θ, 0) := rfl

private lemma hasFDerivAt_planarPhaseField (ω a : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (planarPhaseField ω a)
      ((ContinuousLinearMap.inr ℝ ℝ ℝ).comp ((-2 * a) • ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
  have heq : planarPhaseField ω a = fun q : ℝ × ℝ ↦ (ω, (0 : ℝ)) +
      ((ContinuousLinearMap.inr ℝ ℝ ℝ).comp ((-2 * a) • ContinuousLinearMap.snd ℝ ℝ ℝ)) q := by
    ext q <;> simp [planarPhaseField]
  rw [heq]
  exact (((ContinuousLinearMap.inr ℝ ℝ ℝ).comp
    ((-2 * a) • ContinuousLinearMap.snd ℝ ℝ ℝ)).hasFDerivAt (x := p)).const_add (ω, (0 : ℝ))

/-- Concrete instantiation of `Dynamics.IsFloquetSplitting` on $\mathbb{R} \times \mathbb{R}$ for
$F(x, y) = (\omega, -2ay)$ and $e^{(0)}(\theta) = (\theta, 0)$. -/
theorem isFloquetSplitting_planarPhaseField (ω a : ℝ) :
    IsFloquetSplitting (planarPhaseField ω a) planarLimitEmbed ω
      (fun _ ↦ ContinuousLinearMap.inl ℝ ℝ ℝ) (fun _ ↦ ContinuousLinearMap.inr ℝ ℝ ℝ)
      (fun _ ↦ (-2 * a) • ContinuousLinearMap.id ℝ ℝ)
      (fun _ ↦ (ContinuousLinearMap.inl ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ ℝ ℝ))
      (fun _ ↦ ContinuousLinearMap.fst ℝ ℝ ℝ) (fun _ ↦ ContinuousLinearMap.snd ℝ ℝ ℝ) := by
  intro θ
  have hfF := (hasFDerivAt_planarPhaseField ω a (planarLimitEmbed θ)).fderiv
  have he₀ : HasFDerivAt planarLimitEmbed (ContinuousLinearMap.inl ℝ ℝ ℝ) θ :=
    (ContinuousLinearMap.inl ℝ ℝ ℝ).hasFDerivAt
  refine ⟨he₀, by simp, fun g ↦ by simp, fun h ↦ by simp, fun g ↦ by simp, fun h ↦ by simp,
    fun w ↦ by ext <;> simp, ⟨differentiableAt_const _, fun g ↦ ?_⟩,
    ⟨differentiableAt_const _, fun h ↦ ?_⟩⟩
  · rw [fderiv_const_apply, hfF]; ext <;> simp
  · rw [fderiv_const_apply, hfF]; ext <;> simp

/-- Negative benchmark: `Dynamics.IsFloquetSplitting` fails when $\omega' \ne \omega$. -/
theorem not_isFloquetSplitting_planarPhaseField_of_ne {ω ω' a : ℝ} (hne : ω' ≠ ω) :
    ¬ IsFloquetSplitting (planarPhaseField ω a) planarLimitEmbed ω'
        (fun _ ↦ ContinuousLinearMap.inl ℝ ℝ ℝ) (fun _ ↦ ContinuousLinearMap.inr ℝ ℝ ℝ)
        (fun _ ↦ (-2 * a) • ContinuousLinearMap.id ℝ ℝ)
        (fun _ ↦ (ContinuousLinearMap.inl ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ ℝ ℝ))
        (fun _ ↦ ContinuousLinearMap.fst ℝ ℝ ℝ) (fun _ ↦ ContinuousLinearMap.snd ℝ ℝ ℝ) := by
  intro hsplit
  have hω := (hsplit 0).2.1
  simp only [ContinuousLinearMap.inl_apply, planarLimitEmbed_apply, planarPhaseField_apply,
    Prod.mk.injEq, mul_zero, and_true] at hω
  exact hne hω

end PlanarWitness

end Papers.arxiv_2609_20632
