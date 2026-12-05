module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans Georg Brachtendorf, Kai Bittner, "A
   Multirate Transient Simulation Technique for Circuits described by Integro-Differential
   Equations", arXiv:2609.25854, https://arxiv.org/abs/2609.25854. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.Matrix
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Convolution.Young

/-!
# Multirate Differential-Algebraic and Integro-Differential Equations

This module formalizes Sections 2 and 3 of Hans Georg Brachtendorf and Kai Bittner,
*A Multirate Transient Simulation Technique for Circuits described by Integro-Differential
Equations* (`arXiv:2609.25854`), under standard Lean axioms.

## Main declarations

* `Torus`, `StateVec`, `OpMat`, `matrixOpCLM`: canonical state space `ℝ^N` (with Euclidean norm),
  matrix operator space, and the `2π`-periodic additive circle `AddCircle (2 * Real.pi)`.
* `phase`, `characteristic`, `xTheta`, `liftedFlux`: phase map `ω t * t`, characteristic curves,
  characteristic restriction `x_Θ`, and lifted flux map on `ℝ × ℝ`.
* `IsDaeSolution`, `IsCorrectedMultiratePde`, `isDaeSolution_along_characteristic_iff`: the
  lumped DAE, the corrected multirate PDE, and coincidence along characteristics.
* `IsCausal`, `univariateConv`, `integrable_univariateConv`, `l1_bound_univariateConv`,
  `univariateConvLpCLM`: causal impulse responses and the `L¹(ℝ)^N → L¹(ℝ)^N` convolution
  operator `Y`.
* `IsIntegroDaeSolution`, `IsCorrectedMultirateIntegroPde`: the integro-DAE and the corrected
  multirate integro-PDE.
* `constFreqConv`, `constFreqConv_eq_Ici`, `constFreqConv_along_characteristic`: the constant-
  frequency characteristic convolution formula.
* `bivariateConv`, `bivariateConv_eq_Ici`, `integrable_bivariateConv`, `bivariateConvLpCLM`:
  the bivariate cyclic-acyclic convolution operator on `ℝ × 𝕋`.
* `SatisfiesKernelEq1`, `SatisfiesKernelEq2`, `satisfiesKernelEq1_iff_satisfiesKernelEq2`,
  `isIntegroDaeSolution_along_characteristic_of_eq1`,
  `isIntegroDaeSolution_along_characteristic_of_eq2`: sufficient kernel identities ensuring that
  multirate integro-PDE solutions yield integro-DAE solutions along characteristic curves.
* `rcIntegroDaeWitness`: a non-degenerate `N = 2` nonlinear coupled integro-DAE witness
  inhabiting the full Section 2–3 framework.
* `IsLiteralMultiratePde`, `IsLiteralMultirateIntegroPde`, `literal_eq2_counterexample`:
  concrete counterexamples documenting the missing `\partial / \partial \hat{t}` derivative in
  the compiled source equations.

## Source correspondence

* `(eq.1)`: `IsDaeSolution`, `isDaeSolution_iff_deriv`.
* `(eq.2)`: `IsCorrectedMultiratePde` (repaired) and `IsLiteralMultiratePde` (compiled literal).
* `(eq.2a)` and Section 2 characteristic equivalence (lines 245–257): `phase`, `characteristic`,
  `xTheta`, `isDaeSolution_along_characteristic_iff`, `eq_of_unique_dae_along_characteristic`.
* `(eq.3)` and univariate `Y : (L¹(ℝ))^N → (L¹(ℝ))^N`: `IsIntegroDaeSolution`, `IsCausal`,
  `univariateConv`, `univariateConv_eq_Ici`, `integrable_univariateConv`,
  `l1_bound_univariateConv`, `univariateConvLpCLM`.
* `(eq.4)`: `IsCorrectedMultirateIntegroPde` (repaired) and `IsLiteralMultirateIntegroPde`
  (compiled literal).
* Unlabelled constant-frequency theorem `(eq.5b)` (lines 312–325): `constFreqConv`,
  `constFreqConv_eq_Ici`, `constFreqConv_along_characteristic`.
* `(eq.5)` and bivariate `\hat{Y} : (L¹(ℝ × 𝕋))^N → (L¹(ℝ × 𝕋))^N`: `bivariateConv`,
  `bivariateConv_eq_Ici`, `integrable_bivariateConv`, `l1_bound_bivariateConv`,
  `bivariateConvLpCLM`.
* Theorem 3.2 (`eq.theo.1`, `eq.theo.2`, `eq.4a`): `SatisfiesKernelEq1`,
  `SatisfiesKernelEq2`, `satisfiesKernelEq1_iff_satisfiesKernelEq2`,
  `univariateConv_along_characteristic_eq_bivariateConv_of_eq1`,
  `univariateConv_along_characteristic_eq_bivariateConv_of_eq2`,
  `isIntegroDaeSolution_along_characteristic_of_eq1`,
  `isIntegroDaeSolution_along_characteristic_of_eq2`.

## Formalization notes

* In equations `(eq.2)` (lines 231–236) and `(eq.4)` (lines 281–288) of `arXiv:2609.25854`,
  the second term writes `\tfrac{d(\omega(\tau)\,\tau)}{d\tau}\, q(\hat{x}(\tau,\hat{t}))`,
  omitting the partial derivative `\tfrac{\partial}{\partial \hat{t}}` on
  `q(\hat{x}(\tau,\hat{t}))`. Without this partial derivative, `(eq.2)` and `(eq.4)` do not
  correspond to differentiation along the characteristic curve
  `(\tau, \hat{t}) = (t, \omega(t)t + \Theta)`. Both directions of the discrepancy are disproved on
  smooth `N = 1` models in `literal_eq2_counterexample`, while `IsCorrectedMultiratePde` and
  `IsCorrectedMultirateIntegroPde` formalize the corrected equations.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2609_25854

open MeasureTheory
open scoped Convolution

/-! ### Canonical state, matrix, and torus carriers -/

/-- The `2π`-periodic additive circle `𝕋 = ℝ ⧸ 2πℤ`. -/
abbrev Torus := AddCircle (2 * Real.pi)

/-- Positivity of the period `2π` for Haar measure and periodicity APIs on `Torus`. -/
instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- Real `N`-dimensional circuit state vector space equipped with the Euclidean norm. -/
abbrev StateVec (N : ℕ) := EuclideanSpace ℝ (Fin N)

/-- Continuous linear operator space modeling `N × N` real circuit matrices. -/
abbrev OpMat (N : ℕ) := StateVec N →L[ℝ] StateVec N

/-- Embed an `N × N` real matrix as a continuous linear operator on `StateVec N`. -/
def matrixOpCLM {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) : OpMat N :=
  LinearMap.toContinuousLinearMap M.toEuclideanLin

lemma matrixOpCLM_def {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) :
    matrixOpCLM M = LinearMap.toContinuousLinearMap M.toEuclideanLin := rfl

@[simp, grind =]
lemma matrixOpCLM_apply {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (x : StateVec N) :
    matrixOpCLM M x = M.toEuclideanLin x := rfl

@[simp]
lemma matrixOpCLM_toLp {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (x : Fin N → ℝ) :
    matrixOpCLM M (WithLp.toLp 2 x) = WithLp.toLp 2 (Matrix.toLin' M x) := rfl

@[simp]
lemma matrixOpCLM_ofLp {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (x : StateVec N) :
    WithLp.ofLp (matrixOpCLM M x) = Matrix.mulVec M (WithLp.ofLp x) := rfl

@[simp]
lemma matrixOpCLM_one {N : ℕ} : matrixOpCLM (1 : Matrix (Fin N) (Fin N) ℝ) =
    ContinuousLinearMap.id ℝ (StateVec N) := by ext x i; simp

@[simp]
lemma matrixOpCLM_zero {N : ℕ} : matrixOpCLM (0 : Matrix (Fin N) (Fin N) ℝ) = 0 := by
  ext x i; simp

lemma matrixOpCLM_add {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℝ) :
    matrixOpCLM (A + B) = matrixOpCLM A + matrixOpCLM B := by ext x i; simp

lemma matrixOpCLM_smul {N : ℕ} (c : ℝ) (A : Matrix (Fin N) (Fin N) ℝ) :
    matrixOpCLM (c • A) = c • matrixOpCLM A := by ext x i; simp

lemma matrixOpCLM_mul {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℝ) :
    matrixOpCLM (A * B) = (matrixOpCLM A).comp (matrixOpCLM B) := by
  ext x i; simp [Matrix.mulVec_mulVec]

/-! ### Section 2: Multirate DAE, phase, characteristic curves, and PDE -/

/-- Instantaneous phase function `φ(t) := ω(t) * t`. -/
def phase (ω : ℝ → ℝ) (t : ℝ) : ℝ := ω t * t

lemma phase_def (ω : ℝ → ℝ) : phase ω = fun t ↦ ω t * t := rfl

@[simp, grind =]
lemma phase_apply (ω : ℝ → ℝ) (t : ℝ) : phase ω t = ω t * t := rfl

lemma phase_zero (ω : ℝ → ℝ) : phase ω 0 = 0 := by
  simp [phase]

/-- Characteristic curve `(t, φ(t) + θ)` parametrized by `θ ∈ 𝕋`. -/
def characteristic (ω : ℝ → ℝ) (θ : Torus) (t : ℝ) : ℝ × Torus :=
  (t, ((phase ω t : ℝ) : Torus) + θ)

lemma characteristic_def (ω : ℝ → ℝ) (θ : Torus) :
    characteristic ω θ = fun t ↦ (t, ((phase ω t : ℝ) : Torus) + θ) := rfl

@[simp, grind =]
lemma characteristic_apply (ω : ℝ → ℝ) (θ : Torus) (t : ℝ) :
    characteristic ω θ t = (t, ((phase ω t : ℝ) : Torus) + θ) := rfl

/-- Evaluation of a bivariate multirate waveform along the characteristic curve `θ`. -/
def xTheta {N : ℕ} (ω : ℝ → ℝ) (xHat : ℝ → Torus → StateVec N) (θ : Torus) (t : ℝ) :
    StateVec N :=
  xHat t (((phase ω t : ℝ) : Torus) + θ)

lemma xTheta_def {N : ℕ} (ω : ℝ → ℝ) (xHat : ℝ → Torus → StateVec N) (θ : Torus) :
    xTheta ω xHat θ = fun t ↦ xHat t (((phase ω t : ℝ) : Torus) + θ) := rfl

@[simp, grind =]
lemma xTheta_apply {N : ℕ} (ω : ℝ → ℝ) (xHat : ℝ → Torus → StateVec N) (θ : Torus) (t : ℝ) :
    xTheta ω xHat θ t = xHat t (((phase ω t : ℝ) : Torus) + θ) := rfl

lemma xTheta_zero {N : ℕ} (ω : ℝ → ℝ) (xHat : ℝ → Torus → StateVec N) (θ : Torus) :
    xTheta ω xHat θ 0 = xHat 0 θ := by
  simp [xTheta]

/-- Lift of `q ∘ \hat{x}` to the universal cover `ℝ × ℝ → StateVec N`. -/
def liftedFlux {N : ℕ} (q : StateVec N → StateVec N) (xHat : ℝ → Torus → StateVec N)
    (p : ℝ × ℝ) : StateVec N :=
  q (xHat p.1 (p.2 : Torus))

lemma liftedFlux_def {N : ℕ} (q : StateVec N → StateVec N) (xHat : ℝ → Torus → StateVec N) :
    liftedFlux q xHat = fun p ↦ q (xHat p.1 (p.2 : Torus)) := rfl

@[simp, grind =]
lemma liftedFlux_apply {N : ℕ} (q : StateVec N → StateVec N) (xHat : ℝ → Torus → StateVec N)
    (p : ℝ × ℝ) : liftedFlux q xHat p = q (xHat p.1 (p.2 : Torus)) := rfl

/-- Solution predicate for the ordinary lumped DAE `(d/dt) q(x(t)) + i(x(t)) = s(t)` with
`x(0) = x₀`. -/
def IsDaeSolution {N : ℕ} (q i : StateVec N → StateVec N) (s : ℝ → StateVec N)
    (x₀ : StateVec N) (x : ℝ → StateVec N) : Prop :=
  (∀ t : ℝ, HasDerivAt (fun τ ↦ q (x τ)) (s t - i (x t)) t) ∧ x 0 = x₀

lemma isDaeSolution_def {N : ℕ} (q i : StateVec N → StateVec N) (s : ℝ → StateVec N)
    (x₀ : StateVec N) (x : ℝ → StateVec N) :
    IsDaeSolution q i s x₀ x ↔
      (∀ t : ℝ, HasDerivAt (fun τ ↦ q (x τ)) (s t - i (x t)) t) ∧ x 0 = x₀ := Iff.rfl

theorem isDaeSolution_iff_deriv {N : ℕ} {q i : StateVec N → StateVec N}
    {s : ℝ → StateVec N} {x₀ : StateVec N} {x : ℝ → StateVec N} :
    IsDaeSolution q i s x₀ x ↔
      (∀ t : ℝ, DifferentiableAt ℝ (fun τ ↦ q (x τ)) t ∧
        deriv (fun τ ↦ q (x τ)) t + i (x t) = s t) ∧ x 0 = x₀ := by
  refine and_congr (forall_congr' fun t ↦ ?_) Iff.rfl
  constructor
  · intro h
    refine ⟨h.differentiableAt, ?_⟩
    rw [h.deriv, sub_add_cancel]
  · rintro ⟨hd, heq⟩
    have h1 := hd.hasDerivAt
    rwa [eq_sub_iff_add_eq.mpr heq] at h1

/-- Solution predicate for the corrected multirate PDE
`∂_τ q(\hat{x}(τ, \hat{t})) + φ'(τ) ∂_{\hat{t}} q(\hat{x}(τ, \hat{t})) + i(\hat{x}(τ, \hat{t}))
= \hat{s}(τ, \hat{t})` with `\hat{x}(0, θ) = x₀(θ)`. -/
def IsCorrectedMultiratePde {N : ℕ} (q i : StateVec N → StateVec N) (ω : ℝ → ℝ)
    (sHat : ℝ → Torus → StateVec N) (x₀ : Torus → StateVec N)
    (xHat : ℝ → Torus → StateVec N) : Prop :=
  (∀ τ u : ℝ, ∃ (D : ℝ × ℝ →L[ℝ] StateVec N) (ω' : ℝ),
    HasFDerivAt (liftedFlux q xHat) D (τ, u) ∧
    HasDerivAt (phase ω) ω' τ ∧
    D (1, 0) + ω' • D (0, 1) + i (xHat τ (u : Torus)) = sHat τ (u : Torus)) ∧
  (∀ θ : Torus, xHat 0 θ = x₀ θ)

lemma isCorrectedMultiratePde_def {N : ℕ} (q i : StateVec N → StateVec N) (ω : ℝ → ℝ)
    (sHat : ℝ → Torus → StateVec N) (x₀ : Torus → StateVec N)
    (xHat : ℝ → Torus → StateVec N) :
    IsCorrectedMultiratePde q i ω sHat x₀ xHat ↔
      (∀ τ u : ℝ, ∃ (D : ℝ × ℝ →L[ℝ] StateVec N) (ω' : ℝ),
        HasFDerivAt (liftedFlux q xHat) D (τ, u) ∧
        HasDerivAt (phase ω) ω' τ ∧
        D (1, 0) + ω' • D (0, 1) + i (xHat τ (u : Torus)) = sHat τ (u : Torus)) ∧
      (∀ θ : Torus, xHat 0 θ = x₀ θ) := Iff.rfl

/-- Solution predicate for the literal printed multirate PDE
`∂_τ q(\hat{x}(τ, \hat{t})) + φ'(τ) q(\hat{x}(τ, \hat{t})) + i(\hat{x}(τ, \hat{t}))
= \hat{s}(τ, \hat{t})` (without `\partial / \partial \hat{t}`). -/
def IsLiteralMultiratePde {N : ℕ} (q i : StateVec N → StateVec N) (ω : ℝ → ℝ)
    (sHat : ℝ → Torus → StateVec N) (x₀ : Torus → StateVec N)
    (xHat : ℝ → Torus → StateVec N) : Prop :=
  (∀ τ : ℝ, ∀ tHat : Torus, ∃ (dTau : StateVec N) (ω' : ℝ),
    HasDerivAt (fun τ' ↦ q (xHat τ' tHat)) dTau τ ∧
    HasDerivAt (phase ω) ω' τ ∧
    dTau + ω' • q (xHat τ tHat) + i (xHat τ tHat) = sHat τ tHat) ∧
  (∀ θ : Torus, xHat 0 θ = x₀ θ)

lemma isLiteralMultiratePde_def {N : ℕ} (q i : StateVec N → StateVec N) (ω : ℝ → ℝ)
    (sHat : ℝ → Torus → StateVec N) (x₀ : Torus → StateVec N)
    (xHat : ℝ → Torus → StateVec N) :
    IsLiteralMultiratePde q i ω sHat x₀ xHat ↔
      (∀ τ : ℝ, ∀ tHat : Torus, ∃ (dTau : StateVec N) (ω' : ℝ),
        HasDerivAt (fun τ' ↦ q (xHat τ' tHat)) dTau τ ∧
        HasDerivAt (phase ω) ω' τ ∧
        dTau + ω' • q (xHat τ tHat) + i (xHat τ tHat) = sHat τ tHat) ∧
      (∀ θ : Torus, xHat 0 θ = x₀ θ) := Iff.rfl

/-- The `(1, 0)` directional Fréchet derivative of `liftedFlux q xHat` equals the `τ`-partial
derivative of `q ∘ \hat{x}`. -/
lemma hasDerivAt_tau_of_hasFDerivAt_liftedFlux {N : ℕ} {q : StateVec N → StateVec N}
    {xHat : ℝ → Torus → StateVec N} {D : ℝ × ℝ →L[ℝ] StateVec N} {τ u : ℝ}
    (hD : HasFDerivAt (liftedFlux q xHat) D (τ, u)) :
    HasDerivAt (fun τ' ↦ q (xHat τ' (u : Torus))) (D (1, 0)) τ := by
  have hpath : HasDerivAt (fun τ' : ℝ ↦ (τ', u)) (1, (0 : ℝ)) τ :=
    (hasDerivAt_id τ).prodMk (hasDerivAt_const τ u)
  exact hD.comp_hasDerivAt τ hpath

/-- The `(0, 1)` directional Fréchet derivative of `liftedFlux q xHat` equals the `\hat{t}`-partial
derivative of `q ∘ \hat{x}`. -/
lemma hasDerivAt_tHat_of_hasFDerivAt_liftedFlux {N : ℕ} {q : StateVec N → StateVec N}
    {xHat : ℝ → Torus → StateVec N} {D : ℝ × ℝ →L[ℝ] StateVec N} {τ u : ℝ}
    (hD : HasFDerivAt (liftedFlux q xHat) D (τ, u)) :
    HasDerivAt (fun v : ℝ ↦ q (xHat τ ((u : Torus) + (v : Torus)))) (D (0, 1)) 0 := by
  have hpath0 : HasDerivAt (fun v : ℝ ↦ (τ, v + u)) ((0 : ℝ), (1 : ℝ)) 0 :=
    (hasDerivAt_const (0 : ℝ) τ).prodMk ((hasDerivAt_id (0 : ℝ)).add_const u)
  have hfun : (fun v : ℝ ↦ (τ, u + v)) = fun v : ℝ ↦ (τ, v + u) :=
    funext fun v ↦ Prod.ext rfl (add_comm u v)
  have hpath : HasDerivAt (fun v : ℝ ↦ (τ, u + v)) ((0 : ℝ), (1 : ℝ)) 0 :=
    hfun.symm ▸ hpath0
  have hD0 : HasFDerivAt (liftedFlux q xHat) D (τ, u + 0) := by simpa [add_zero] using hD
  have hcomp := hD0.comp_hasDerivAt (0 : ℝ) hpath
  simpa [Function.comp_def, liftedFlux, AddCircle.coe_add] using hcomp

/-- Multivariable chain rule for `q(\hat{x}(t, φ(t) + θ))` along a characteristic curve. -/
lemma hasDerivAt_along_characteristic_of_hasFDerivAt {N : ℕ} {q : StateVec N → StateVec N}
    {xHat : ℝ → Torus → StateVec N} {ω : ℝ → ℝ} {D : ℝ × ℝ →L[ℝ] StateVec N}
    {t u₀ ω' : ℝ}
    (hD : HasFDerivAt (liftedFlux q xHat) D (t, phase ω t + u₀))
    (hω : HasDerivAt (phase ω) ω' t) :
    HasDerivAt (fun τ ↦ q (xTheta ω xHat (u₀ : Torus) τ)) (D (1, 0) + ω' • D (0, 1)) t := by
  have hpath : HasDerivAt (fun τ ↦ (τ, phase ω τ + u₀)) ((1 : ℝ), ω') t :=
    (hasDerivAt_id t).prodMk (hω.add_const u₀)
  have hcomp := hD.comp_hasDerivAt t hpath
  have hvec : ((1 : ℝ), ω') = ((1 : ℝ), (0 : ℝ)) + ω' • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  have hmap : D ((1 : ℝ), ω') = D (1, 0) + ω' • D (0, 1) := by
    rw [hvec, map_add, map_smul]
  simpa [Function.comp_def, liftedFlux, xTheta, AddCircle.coe_add, hmap] using hcomp

/-- A solution of the corrected multirate PDE yields a DAE solution along any characteristic
curve matching initial and source conditions. -/
theorem isDaeSolution_along_characteristic_of_pde {N : ℕ}
    {q i : StateVec N → StateVec N} {ω : ℝ → ℝ}
    {sHat : ℝ → Torus → StateVec N} {x₀Pde : Torus → StateVec N}
    {s : ℝ → StateVec N} {x₀Dae : StateVec N}
    {xHat : ℝ → Torus → StateVec N} {θ : Torus}
    (hpde : IsCorrectedMultiratePde q i ω sHat x₀Pde xHat)
    (hic : x₀Pde θ = x₀Dae)
    (hsrc : ∀ t : ℝ, sHat t (((phase ω t : ℝ) : Torus) + θ) = s t) :
    IsDaeSolution q i s x₀Dae (xTheta ω xHat θ) := by
  obtain ⟨u₀, rfl⟩ := QuotientAddGroup.mk_surjective θ
  refine ⟨fun t ↦ ?_, ?_⟩
  · obtain ⟨D, ω', hD, hω, heq⟩ := hpde.1 t (phase ω t + u₀)
    have hderiv := hasDerivAt_along_characteristic_of_hasFDerivAt hD hω
    have hval : D (1, 0) + ω' • D (0, 1) = s t - i (xTheta ω xHat (u₀ : Torus) t) := by
      have hs := hsrc t
      simp only [AddCircle.coe_add] at heq
      rw [← hs, ← heq]
      simp [xTheta]
    rwa [hval] at hderiv
  · simp [xTheta, hpde.2, hic]

/-- Characteristic coincidence for an arbitrary characteristic angle `θ ∈ 𝕋`. -/
theorem isDaeSolution_along_characteristic_theta_iff {N : ℕ}
    {q i : StateVec N → StateVec N} {ω : ℝ → ℝ}
    {sHat : ℝ → Torus → StateVec N} {x₀Pde : Torus → StateVec N}
    {s : ℝ → StateVec N} {x₀Dae : StateVec N}
    {xHat : ℝ → Torus → StateVec N} (θ : Torus)
    (hpde : IsCorrectedMultiratePde q i ω sHat x₀Pde xHat) :
    IsDaeSolution q i s x₀Dae (xTheta ω xHat θ) ↔
      xHat 0 θ = x₀Dae ∧ ∀ t : ℝ, sHat t (((phase ω t : ℝ) : Torus) + θ) = s t := by
  constructor
  · intro hdae
    refine ⟨?_, fun t ↦ ?_⟩
    · simpa [xTheta] using hdae.2
    · obtain ⟨u₀, rfl⟩ := QuotientAddGroup.mk_surjective θ
      obtain ⟨D, ω', hD, hω, heq⟩ := hpde.1 t (phase ω t + u₀)
      have hderiv1 := hasDerivAt_along_characteristic_of_hasFDerivAt hD hω
      have hderiv2 := hdae.1 t
      have huniq := hderiv1.unique hderiv2
      simp only [xTheta_apply] at huniq
      simp only [AddCircle.coe_add] at heq
      rw [← heq, huniq, sub_add_cancel]
  · rintro ⟨hx0, hsrc⟩
    exact isDaeSolution_along_characteristic_of_pde hpde (by rw [← hpde.2 θ, hx0]) hsrc

/-- Coincidence along the characteristic curve `θ = 0`: the PDE restriction `x_0(t) =
\hat{x}(t, ω(t)t)` solves the DAE iff `\hat{x}(0, 0) = x₀` and `\hat{s}(t, ω(t)t) = s(t)`. -/
theorem isDaeSolution_along_characteristic_iff {N : ℕ}
    {q i : StateVec N → StateVec N} {ω : ℝ → ℝ}
    {sHat : ℝ → Torus → StateVec N} {x₀Pde : Torus → StateVec N}
    {s : ℝ → StateVec N} {x₀Dae : StateVec N}
    {xHat : ℝ → Torus → StateVec N}
    (hpde : IsCorrectedMultiratePde q i ω sHat x₀Pde xHat) :
    IsDaeSolution q i s x₀Dae (xTheta ω xHat 0) ↔
      xHat 0 0 = x₀Dae ∧ ∀ t : ℝ, sHat t ((phase ω t : ℝ) : Torus) = s t := by
  simpa using isDaeSolution_along_characteristic_theta_iff (0 : Torus) hpde

/-- When the ordinary DAE admits a unique solution `x`, `\hat{x}(t, ω(t)t) = x(t)` iff the initial
value and source match along the `θ = 0` characteristic curve. -/
theorem eq_of_unique_dae_along_characteristic {N : ℕ}
    {q i : StateVec N → StateVec N} {ω : ℝ → ℝ}
    {sHat : ℝ → Torus → StateVec N} {x₀Pde : Torus → StateVec N}
    {s : ℝ → StateVec N} {x₀Dae : StateVec N}
    {xHat : ℝ → Torus → StateVec N} {x : ℝ → StateVec N}
    (hpde : IsCorrectedMultiratePde q i ω sHat x₀Pde xHat)
    (hx : IsDaeSolution q i s x₀Dae x)
    (huniq : ∀ y : ℝ → StateVec N, IsDaeSolution q i s x₀Dae y → y = x) :
    xTheta ω xHat 0 = x ↔
      xHat 0 0 = x₀Dae ∧ ∀ t : ℝ, sHat t ((phase ω t : ℝ) : Torus) = s t := by
  constructor
  · intro heq
    rw [← heq] at hx
    exact (isDaeSolution_along_characteristic_iff hpde).mp hx
  · intro hmatch
    exact huniq _ ((isDaeSolution_along_characteristic_iff hpde).mpr hmatch)

/-! ### Section 3: Causal impulse responses, univariate convolution, and integro-DAEs -/

/-- Causality of an impulse response kernel: `h(t) = 0` for all `t < 0`. -/
def IsCausal {N : ℕ} (h : ℝ → OpMat N) : Prop := ∀ t < 0, h t = 0

lemma isCausal_def {N : ℕ} (h : ℝ → OpMat N) : IsCausal h ↔ ∀ t < 0, h t = 0 := Iff.rfl

@[simp, grind =]
lemma isCausal_iff {N : ℕ} (h : ℝ → OpMat N) : IsCausal h ↔ ∀ t < 0, h t = 0 := Iff.rfl

/-- Change of variables `∫_{-∞}^t g(t - t') dt' = ∫_0^∞ g(τ') dτ'`. -/
private lemma setIntegral_Iic_sub_eq_Ici {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) (t : ℝ) :
    ∫ t' in Set.Iic t, g (t - t') = ∫ τ' in Set.Ici (0 : ℝ), g τ' := by
  rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Ici]
  have h_ind : (Set.Iic t).indicator (fun t' ↦ g (t - t')) =
      fun t' ↦ (Set.Ici (0 : ℝ)).indicator g (t - t') := by
    ext t'
    simp [Set.indicator_apply, sub_nonneg]
  rw [h_ind, integral_sub_left_eq_self]

/-- Univariate causal convolution `(Y x)(t) := ∫_{-∞}^t h(t - t') x(t') dt'`. -/
def univariateConv {N : ℕ} (h : ℝ → OpMat N) (x : ℝ → StateVec N) (t : ℝ) : StateVec N :=
  ∫ t' in Set.Iic t, h (t - t') (x t')

lemma univariateConv_def {N : ℕ} (h : ℝ → OpMat N) (x : ℝ → StateVec N) :
    univariateConv h x = fun t ↦ ∫ t' in Set.Iic t, h (t - t') (x t') := rfl

@[simp, grind =]
lemma univariateConv_apply {N : ℕ} (h : ℝ → OpMat N) (x : ℝ → StateVec N) (t : ℝ) :
    univariateConv h x t = ∫ t' in Set.Iic t, h (t - t') (x t') := rfl

/-- Equivalent shifted form `(Y x)(t) = ∫_0^∞ h(τ') x(t - τ') dτ'`. -/
theorem univariateConv_eq_Ici {N : ℕ} (h : ℝ → OpMat N) (x : ℝ → StateVec N) (t : ℝ) :
    univariateConv h x t = ∫ τ' in Set.Ici (0 : ℝ), h τ' (x (t - τ')) := by
  simpa [univariateConv] using setIntegral_Iic_sub_eq_Ici (fun τ' ↦ h τ' (x (t - τ'))) t

/-- When `h` is causal, `univariateConv h x` agrees pointwise with Mathlib's full-line
convolution `h ⋆[id, volume] x`. -/
theorem univariateConv_eq_convolution_of_isCausal {N : ℕ} {h : ℝ → OpMat N}
    (hc : IsCausal h) (x : ℝ → StateVec N) (t : ℝ) :
    univariateConv h x t = (h ⋆[ContinuousLinearMap.id ℝ (OpMat N), volume] x) t := by
  rw [univariateConv_eq_Ici, convolution_def]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun τ' hτ' ↦ ?_
  have hlt : τ' < 0 := lt_of_not_ge (by simpa [Set.mem_Ici] using hτ')
  simp [hc τ' hlt]

/-- For a causal `L¹` impulse response `h` and `x ∈ L¹`, `univariateConv h x ∈ L¹(ℝ)`. -/
theorem integrable_univariateConv {N : ℕ} {h : ℝ → OpMat N} {x : ℝ → StateVec N}
    (hc : IsCausal h) (hh : Integrable h) (hx : Integrable x) :
    Integrable (univariateConv h x) := by
  have heq : univariateConv h x = h ⋆[ContinuousLinearMap.id ℝ (OpMat N), volume] x :=
    funext (univariateConv_eq_convolution_of_isCausal hc x)
  rw [heq]
  exact hh.integrable_convolution (ContinuousLinearMap.id ℝ (OpMat N)) hx

/-- `L¹` operator norm bound `‖Y x‖₁ ≤ ‖h‖₁ ‖x‖₁` derived from Young's inequality. -/
theorem l1_bound_univariateConv {N : ℕ} {h : ℝ → OpMat N} {x : ℝ → StateVec N}
    (hc : IsCausal h) (hh : Integrable h) (hx : Integrable x) :
    ∫ t, ‖univariateConv h x t‖ ≤ (∫ τ, ‖h τ‖) * (∫ t, ‖x t‖) := by
  have heq : univariateConv h x = h ⋆[ContinuousLinearMap.id ℝ (OpMat N), volume] x :=
    funext (univariateConv_eq_convolution_of_isCausal hc x)
  have hconv : Integrable (univariateConv h x) := integrable_univariateConv hc hh hx
  let L := ContinuousLinearMap.id ℝ (OpMat N)
  have hy := eLpNorm_convolution_le L hh.aestronglyMeasurable hx.aestronglyMeasurable le_rfl
  have hLid : ‖L‖ₑ ≤ 1 := by
    simp only [L, eNorm_eq_nnNorm, ENNReal.coe_le_one_iff, ← NNReal.coe_le_coe, coe_nnNorm]
    exact ContinuousLinearMap.norm_id_le
  have hle : eLpNorm (univariateConv h x) 1 volume ≤ eLpNorm h 1 volume * eLpNorm x 1 volume := by
    rw [heq]
    calc eLpNorm (h ⋆[L, volume] x) 1 volume
        ≤ ‖L‖ₑ * eLpNorm h 1 volume * eLpNorm x 1 volume := hy
      _ ≤ 1 * eLpNorm h 1 volume * eLpNorm x 1 volume := by gcongr
      _ = eLpNorm h 1 volume * eLpNorm x 1 volume := by rw [one_mul]
  rw [eLpNorm_one_eq_lintegral_eNorm hconv.aestronglyMeasurable,
    eLpNorm_one_eq_lintegral_eNorm hh.aestronglyMeasurable,
    eLpNorm_one_eq_lintegral_eNorm hx.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm hconv,
    ← ofReal_integral_norm_eq_lintegral_eNorm hh, ← ofReal_integral_norm_eq_lintegral_eNorm hx,
    ← ENNReal.ofReal_mul (integral_nonneg fun _ ↦ norm_nonneg _)] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)
    (integral_nonneg fun _ ↦ norm_nonneg _))).mp hle

/-- Bundled continuous linear operator `Y : L¹(ℝ, StateVec N) →L[ℝ] L¹(ℝ, StateVec N)`
induced by a causal `L¹` impulse response `h`. -/
@[no_expose] def univariateConvLpCLM {N : ℕ} (h : ℝ → OpMat N) (hc : IsCausal h)
    (hh : Integrable h) :
    Lp (StateVec N) 1 (volume : Measure ℝ) →L[ℝ] Lp (StateVec N) 1 (volume : Measure ℝ) :=
  let L := ContinuousLinearMap.id ℝ (OpMat N)
  LinearMap.mkContinuous
    { toFun := fun x ↦
        (integrable_univariateConv hc hh (L1.integrable_coeFn (μ := (volume : Measure ℝ)) x)).toL1
          (univariateConv h x)
      map_add' := fun x y ↦ by
        ext1
        have hx := L1.integrable_coeFn (μ := (volume : Measure ℝ)) x
        have hy := L1.integrable_coeFn (μ := (volume : Measure ℝ)) y
        refine (Integrable.coeFn_toL1 _).trans ?_
        filter_upwards [hh.ae_convolution_exists L hx, hh.ae_convolution_exists L hy,
          Lp.coeFn_add x y, Integrable.coeFn_toL1 (integrable_univariateConv hc hh hx),
          Integrable.coeFn_toL1 (integrable_univariateConv hc hh hy),
          Lp.coeFn_add ((integrable_univariateConv hc hh hx).toL1 _)
            ((integrable_univariateConv hc hh hy).toL1 _)]
          with t hcx hcy _ hx1 hy1 hsum
        have heq1 := congr_fun (convolution_congr L
          (Filter.EventuallyEq.rfl : h =ᵐ[volume] h) (Lp.coeFn_add x y)) t
        rw [hsum, Pi.add_apply, hx1, hy1, univariateConv_eq_convolution_of_isCausal hc,
          univariateConv_eq_convolution_of_isCausal hc,
          univariateConv_eq_convolution_of_isCausal hc]
        rw [heq1, hcx.distrib_add hcy]
      map_smul' := fun c x ↦ by
        ext1
        have hx := L1.integrable_coeFn (μ := (volume : Measure ℝ)) x
        refine (Integrable.coeFn_toL1 _).trans ?_
        filter_upwards [Lp.coeFn_smul c x,
          Integrable.coeFn_toL1 (integrable_univariateConv hc hh hx),
          Lp.coeFn_smul c ((integrable_univariateConv hc hh hx).toL1 _)]
          with t _ hx1 hsmul
        have heq := congr_fun (convolution_congr L
          (Filter.EventuallyEq.rfl : h =ᵐ[volume] h) (Lp.coeFn_smul c x)) t
        rw [RingHom.id_apply, hsmul, Pi.smul_apply, hx1,
          univariateConv_eq_convolution_of_isCausal hc,
          univariateConv_eq_convolution_of_isCausal hc]
        rw [heq, convolution_smul, Pi.smul_apply] }
    (∫ τ, ‖h τ‖) fun x ↦ by
      have hx := L1.integrable_coeFn (μ := (volume : Measure ℝ)) x
      change ‖(integrable_univariateConv hc hh hx).toL1 _‖ ≤ _
      rw [L1.norm_eq_integral_norm, L1.norm_eq_integral_norm]
      refine (integral_congr_ae ((Integrable.coeFn_toL1
        (integrable_univariateConv hc hh hx)).mono fun t ht ↦ by rw [ht])).le.trans
        (l1_bound_univariateConv hc hh hx)

lemma univariateConvLpCLM_apply_ae {N : ℕ} (h : ℝ → OpMat N) (hc : IsCausal h)
    (hh : Integrable h) (x : Lp (StateVec N) 1 (volume : Measure ℝ)) :
    (univariateConvLpCLM h hc hh x : ℝ → StateVec N) =ᵐ[volume] univariateConv h x :=
  Integrable.coeFn_toL1 (integrable_univariateConv hc hh (L1.integrable_coeFn x))

lemma norm_univariateConvLpCLM_le {N : ℕ} (h : ℝ → OpMat N) (hc : IsCausal h)
    (hh : Integrable h) :
    ‖univariateConvLpCLM h hc hh‖ ≤ ∫ τ, ‖h τ‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (integral_nonneg fun _ ↦ norm_nonneg _) fun x ↦ ?_
  have hx := L1.integrable_coeFn (μ := (volume : Measure ℝ)) x
  change ‖(integrable_univariateConv hc hh hx).toL1 _‖ ≤ _
  rw [L1.norm_eq_integral_norm, L1.norm_eq_integral_norm]
  exact (integral_congr_ae ((Integrable.coeFn_toL1 (integrable_univariateConv hc hh hx)).mono
    fun t ht ↦ by rw [ht])).le.trans (l1_bound_univariateConv hc hh hx)

/-- Solution predicate for the integro-differential algebraic equation
`(d/dt) q(x(t)) + i(x(t)) + ∫_{-∞}^t h(t - t') x(t') dt' = s(t)` with `x(0) = x₀`. -/
def IsIntegroDaeSolution {N : ℕ} (q i : StateVec N → StateVec N) (h : ℝ → OpMat N)
    (s : ℝ → StateVec N) (x₀ : StateVec N) (x : ℝ → StateVec N) : Prop :=
  (∀ t : ℝ, HasDerivAt (fun τ ↦ q (x τ)) (s t - i (x t) - univariateConv h x t) t) ∧
    x 0 = x₀

lemma isIntegroDaeSolution_def {N : ℕ} (q i : StateVec N → StateVec N) (h : ℝ → OpMat N)
    (s : ℝ → StateVec N) (x₀ : StateVec N) (x : ℝ → StateVec N) :
    IsIntegroDaeSolution q i h s x₀ x ↔
      (∀ t : ℝ, HasDerivAt (fun τ ↦ q (x τ)) (s t - i (x t) - univariateConv h x t) t) ∧
        x 0 = x₀ := Iff.rfl

theorem isIntegroDaeSolution_iff_deriv {N : ℕ} {q i : StateVec N → StateVec N}
    {h : ℝ → OpMat N} {s : ℝ → StateVec N} {x₀ : StateVec N} {x : ℝ → StateVec N} :
    IsIntegroDaeSolution q i h s x₀ x ↔
      (∀ t : ℝ, DifferentiableAt ℝ (fun τ ↦ q (x τ)) t ∧
        deriv (fun τ ↦ q (x τ)) t + i (x t) + univariateConv h x t = s t) ∧ x 0 = x₀ := by
  refine and_congr (forall_congr' fun t ↦ ?_) Iff.rfl
  constructor
  · intro hd
    refine ⟨hd.differentiableAt, ?_⟩
    rw [hd.deriv]; abel
  · rintro ⟨hd, heq⟩
    have h1 := hd.hasDerivAt
    have hsub : deriv (fun τ ↦ q (x τ)) t = s t - i (x t) - univariateConv h x t := by
      rw [← heq]; abel
    rwa [hsub] at h1

/-- Solution predicate for the corrected multirate integro-differential PDE
`∂_τ q(\hat{x}) + φ'(τ) ∂_{\hat{t}} q(\hat{x}) + i(\hat{x}) + (\hat{Y} \hat{x}) = \hat{s}`
with `\hat{x}(0, θ) = x₀(θ)`. -/
def IsCorrectedMultirateIntegroPde {N : ℕ} (q i : StateVec N → StateVec N) (ω : ℝ → ℝ)
    (yHat : (ℝ → Torus → StateVec N) → ℝ → Torus → StateVec N)
    (sHat : ℝ → Torus → StateVec N) (x₀ : Torus → StateVec N)
    (xHat : ℝ → Torus → StateVec N) : Prop :=
  (∀ τ u : ℝ, ∃ (D : ℝ × ℝ →L[ℝ] StateVec N) (ω' : ℝ),
    HasFDerivAt (liftedFlux q xHat) D (τ, u) ∧
    HasDerivAt (phase ω) ω' τ ∧
    D (1, 0) + ω' • D (0, 1) + i (xHat τ (u : Torus)) +
      yHat xHat τ (u : Torus) = sHat τ (u : Torus)) ∧
  (∀ θ : Torus, xHat 0 θ = x₀ θ)

lemma isCorrectedMultirateIntegroPde_def {N : ℕ} (q i : StateVec N → StateVec N) (ω : ℝ → ℝ)
    (yHat : (ℝ → Torus → StateVec N) → ℝ → Torus → StateVec N)
    (sHat : ℝ → Torus → StateVec N) (x₀ : Torus → StateVec N)
    (xHat : ℝ → Torus → StateVec N) :
    IsCorrectedMultirateIntegroPde q i ω yHat sHat x₀ xHat ↔
      (∀ τ u : ℝ, ∃ (D : ℝ × ℝ →L[ℝ] StateVec N) (ω' : ℝ),
        HasFDerivAt (liftedFlux q xHat) D (τ, u) ∧
        HasDerivAt (phase ω) ω' τ ∧
        D (1, 0) + ω' • D (0, 1) + i (xHat τ (u : Torus)) +
          yHat xHat τ (u : Torus) = sHat τ (u : Torus)) ∧
      (∀ θ : Torus, xHat 0 θ = x₀ θ) := Iff.rfl

/-- Solution predicate for the literal printed multirate integro-PDE (without
`\partial / \partial \hat{t}`). -/
def IsLiteralMultirateIntegroPde {N : ℕ} (q i : StateVec N → StateVec N) (ω : ℝ → ℝ)
    (yHat : (ℝ → Torus → StateVec N) → ℝ → Torus → StateVec N)
    (sHat : ℝ → Torus → StateVec N) (x₀ : Torus → StateVec N)
    (xHat : ℝ → Torus → StateVec N) : Prop :=
  (∀ τ : ℝ, ∀ tHat : Torus, ∃ (dTau : StateVec N) (ω' : ℝ),
    HasDerivAt (fun τ' ↦ q (xHat τ' tHat)) dTau τ ∧
    HasDerivAt (phase ω) ω' τ ∧
    dTau + ω' • q (xHat τ tHat) + i (xHat τ tHat) + yHat xHat τ tHat = sHat τ tHat) ∧
  (∀ θ : Torus, xHat 0 θ = x₀ θ)

lemma isLiteralMultirateIntegroPde_def {N : ℕ} (q i : StateVec N → StateVec N) (ω : ℝ → ℝ)
    (yHat : (ℝ → Torus → StateVec N) → ℝ → Torus → StateVec N)
    (sHat : ℝ → Torus → StateVec N) (x₀ : Torus → StateVec N)
    (xHat : ℝ → Torus → StateVec N) :
    IsLiteralMultirateIntegroPde q i ω yHat sHat x₀ xHat ↔
      (∀ τ : ℝ, ∀ tHat : Torus, ∃ (dTau : StateVec N) (ω' : ℝ),
        HasDerivAt (fun τ' ↦ q (xHat τ' tHat)) dTau τ ∧
        HasDerivAt (phase ω) ω' τ ∧
        dTau + ω' • q (xHat τ tHat) + i (xHat τ tHat) + yHat xHat τ tHat = sHat τ tHat) ∧
      (∀ θ : Torus, xHat 0 θ = x₀ θ) := Iff.rfl

/-- Constant-frequency characteristic convolution operator
`\hat{y}(τ, \hat{t}) = ∫_{-∞}^τ h(τ - τ') \hat{x}(τ', \hat{t} - ω₀(τ - τ')) dτ'`. -/
def constFreqConv {N : ℕ} (h : ℝ → OpMat N) (xHat : ℝ → Torus → StateVec N)
    (ω₀ τ : ℝ) (tHat : Torus) : StateVec N :=
  ∫ τ' in Set.Iic τ, h (τ - τ') (xHat τ' (tHat - ((ω₀ * (τ - τ') : ℝ) : Torus)))

lemma constFreqConv_def {N : ℕ} (h : ℝ → OpMat N) (xHat : ℝ → Torus → StateVec N)
    (ω₀ : ℝ) :
    constFreqConv h xHat ω₀ = fun τ tHat ↦
      ∫ τ' in Set.Iic τ, h (τ - τ') (xHat τ' (tHat - ((ω₀ * (τ - τ') : ℝ) : Torus))) := rfl

@[simp, grind =]
lemma constFreqConv_apply {N : ℕ} (h : ℝ → OpMat N) (xHat : ℝ → Torus → StateVec N)
    (ω₀ τ : ℝ) (tHat : Torus) :
    constFreqConv h xHat ω₀ τ tHat =
      ∫ τ' in Set.Iic τ, h (τ - τ') (xHat τ' (tHat - ((ω₀ * (τ - τ') : ℝ) : Torus))) := rfl

/-- Shifted integral representation of the constant-frequency characteristic convolution. -/
theorem constFreqConv_eq_Ici {N : ℕ} (h : ℝ → OpMat N) (xHat : ℝ → Torus → StateVec N)
    (ω₀ τ : ℝ) (tHat : Torus) :
    constFreqConv h xHat ω₀ τ tHat =
      ∫ τ' in Set.Ici (0 : ℝ), h τ' (xHat (τ - τ') (tHat - ((ω₀ * τ' : ℝ) : Torus))) := by
  simpa [constFreqConv] using
    setIntegral_Iic_sub_eq_Ici (fun s ↦ h s (xHat (τ - s) (tHat - ((ω₀ * s : ℝ) : Torus)))) τ

/-- Evaluation of the constant-frequency characteristic convolution along `(t, ω₀ t + θ)`
recovers the univariate convolution of `h` with `x_θ`. -/
theorem constFreqConv_along_characteristic {N : ℕ} (h : ℝ → OpMat N)
    (xHat : ℝ → Torus → StateVec N) (ω₀ t : ℝ) (θ : Torus) :
    constFreqConv h xHat ω₀ t (((ω₀ * t : ℝ) : Torus) + θ) =
      univariateConv h (xTheta (fun _ ↦ ω₀) xHat θ) t := by
  simp only [constFreqConv_apply, univariateConv_apply, xTheta_apply, phase_apply]
  congr 1 with τ'
  have harg : (((ω₀ * t : ℝ) : Torus) + θ) - ((ω₀ * (t - τ') : ℝ) : Torus) =
      ((ω₀ * τ' : ℝ) : Torus) + θ := by
    rw [add_sub_right_comm, ← AddCircle.coe_sub]; congr 2; ring
  rw [harg]

/-- Bivariate cyclic-acyclic convolution
`(\hat{h} ⊛ \hat{x})(τ, \hat{t}) := ∫_{-∞}^τ ∫_𝕋 \hat{h}(τ - τ', \hat{t} - t') \hat{x}(τ', t')
dt' dτ'`. -/
def bivariateConv {N : ℕ} (hHat : ℝ → Torus → OpMat N)
    (xHat : ℝ → Torus → StateVec N) (τ : ℝ) (tHat : Torus) : StateVec N :=
  ∫ τ' in Set.Iic τ, ∫ t' : Torus, hHat (τ - τ') (tHat - t') (xHat τ' t')

lemma bivariateConv_def {N : ℕ} (hHat : ℝ → Torus → OpMat N)
    (xHat : ℝ → Torus → StateVec N) :
    bivariateConv hHat xHat = fun τ tHat ↦
      ∫ τ' in Set.Iic τ, ∫ t' : Torus, hHat (τ - τ') (tHat - t') (xHat τ' t') := rfl

@[simp, grind =]
lemma bivariateConv_apply {N : ℕ} (hHat : ℝ → Torus → OpMat N)
    (xHat : ℝ → Torus → StateVec N) (τ : ℝ) (tHat : Torus) :
    bivariateConv hHat xHat τ tHat =
      ∫ τ' in Set.Iic τ, ∫ t' : Torus, hHat (τ - τ') (tHat - t') (xHat τ' t') := rfl

/-- Equivalent shifted representation of the bivariate convolution. -/
theorem bivariateConv_eq_Ici {N : ℕ} (hHat : ℝ → Torus → OpMat N)
    (xHat : ℝ → Torus → StateVec N) (τ : ℝ) (tHat : Torus) :
    bivariateConv hHat xHat τ tHat =
      ∫ τ' in Set.Ici (0 : ℝ), ∫ t' : Torus, hHat τ' t' (xHat (τ - τ') (tHat - t')) := by
  rw [bivariateConv_apply]
  have h1 : (∫ τ' in Set.Iic τ, ∫ t' : Torus, hHat (τ - τ') (tHat - t') (xHat τ' t')) =
      ∫ s in Set.Ici (0 : ℝ), ∫ t' : Torus, hHat s (tHat - t') (xHat (τ - s) t') := by
    simpa using setIntegral_Iic_sub_eq_Ici
      (fun s ↦ ∫ t' : Torus, hHat s (tHat - t') (xHat (τ - s) t')) τ
  rw [h1]
  refine setIntegral_congr_fun measurableSet_Ici fun s _ ↦ ?_
  have h2 := integral_sub_left_eq_self (fun u : Torus ↦ hHat s u (xHat (τ - s) (tHat - u)))
    (volume : Measure Torus) tHat
  simpa [sub_sub_cancel] using h2

/-- When `\hat{h}` is causal in `τ`, `bivariateConv \hat{h} \hat{x}` agrees almost everywhere
on `ℝ × 𝕋` with the product-group convolution of `\hat{h}` and `\hat{x}`. -/
lemma bivariateConv_ae_eq_convolution_of_isCausal {N : ℕ} {hHat : ℝ → Torus → OpMat N}
    {xHat : ℝ → Torus → StateVec N} (hc : ∀ τ < 0, ∀ tHat : Torus, hHat τ tHat = 0)
    (hh : Integrable (Function.uncurry hHat) ((volume : Measure ℝ).prod (volume : Measure Torus)))
    (hx : Integrable (Function.uncurry xHat) ((volume : Measure ℝ).prod (volume : Measure Torus))) :
    Function.uncurry (bivariateConv hHat xHat)
      =ᵐ[(volume : Measure ℝ).prod (volume : Measure Torus)]
        ((Function.uncurry hHat) ⋆[ContinuousLinearMap.id ℝ (OpMat N),
          (volume : Measure ℝ).prod (volume : Measure Torus)] (Function.uncurry xHat)) := by
  let μ : Measure (ℝ × Torus) := (volume : Measure ℝ).prod (volume : Measure Torus)
  let L := ContinuousLinearMap.id ℝ (OpMat N)
  filter_upwards [hh.ae_convolution_exists L hx] with p hp
  rcases p with ⟨τ, tHat⟩
  change bivariateConv hHat xHat τ tHat =
    ((Function.uncurry hHat) ⋆[L, μ] (Function.uncurry xHat)) (τ, tHat)
  rw [bivariateConv_eq_Ici, convolution_def]
  have hfub : ∫ z : ℝ × Torus, L (Function.uncurry hHat z) (Function.uncurry xHat ((τ, tHat) - z))
      ∂μ = ∫ τ' : ℝ, ∫ t' : Torus, hHat τ' t' (xHat (τ - τ') (tHat - t')) :=
    integral_prod (fun z : ℝ × Torus ↦ hHat z.1 z.2 (xHat (τ - z.1) (tHat - z.2))) hp
  rw [hfub]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun τ' hτ' ↦ ?_)
  have hlt : τ' < 0 := lt_of_not_ge (by simpa [Set.mem_Ici] using hτ')
  simp [hc τ' hlt]

/-- For a causal kernel `\hat{h} ∈ L¹(ℝ × 𝕋)` and `\hat{x} ∈ L¹(ℝ × 𝕋)`, the bivariate
convolution `\hat{h} ⊛ \hat{x}` belongs to `L¹(ℝ × 𝕋)`. -/
theorem integrable_bivariateConv {N : ℕ} {hHat : ℝ → Torus → OpMat N}
    {xHat : ℝ → Torus → StateVec N} (hc : ∀ τ < 0, ∀ tHat : Torus, hHat τ tHat = 0)
    (hh : Integrable (Function.uncurry hHat) ((volume : Measure ℝ).prod (volume : Measure Torus)))
    (hx : Integrable (Function.uncurry xHat) ((volume : Measure ℝ).prod (volume : Measure Torus))) :
    Integrable (Function.uncurry (bivariateConv hHat xHat))
      ((volume : Measure ℝ).prod (volume : Measure Torus)) :=
  (hh.integrable_convolution (ContinuousLinearMap.id ℝ (OpMat N)) hx).congr
    (bivariateConv_ae_eq_convolution_of_isCausal hc hh hx).symm

/-- `L¹(ℝ × 𝕋)` operator bound `‖\hat{h} ⊛ \hat{x}‖₁ ≤ ‖\hat{h}‖₁ ‖\hat{x}‖₁`. -/
theorem l1_bound_bivariateConv {N : ℕ} {hHat : ℝ → Torus → OpMat N}
    {xHat : ℝ → Torus → StateVec N} (hc : ∀ τ < 0, ∀ tHat : Torus, hHat τ tHat = 0)
    (hh : Integrable (Function.uncurry hHat) ((volume : Measure ℝ).prod (volume : Measure Torus)))
    (hx : Integrable (Function.uncurry xHat) ((volume : Measure ℝ).prod (volume : Measure Torus))) :
    ∫ p, ‖Function.uncurry (bivariateConv hHat xHat) p‖
        ∂((volume : Measure ℝ).prod (volume : Measure Torus)) ≤
      (∫ p, ‖Function.uncurry hHat p‖
        ∂((volume : Measure ℝ).prod (volume : Measure Torus))) *
      (∫ p, ‖Function.uncurry xHat p‖
        ∂((volume : Measure ℝ).prod (volume : Measure Torus))) := by
  let μ : Measure (ℝ × Torus) := (volume : Measure ℝ).prod (volume : Measure Torus)
  let L := ContinuousLinearMap.id ℝ (OpMat N)
  have hconv := integrable_bivariateConv hc hh hx
  have hae := bivariateConv_ae_eq_convolution_of_isCausal hc hh hx
  have hy := eLpNorm_convolution_le L hh.aestronglyMeasurable hx.aestronglyMeasurable le_rfl
  have hLid : ‖L‖ₑ ≤ 1 := by
    simp only [L, eNorm_eq_nnNorm, ENNReal.coe_le_one_iff, ← NNReal.coe_le_coe, coe_nnNorm]
    exact ContinuousLinearMap.norm_id_le
  have hle : eLpNorm (Function.uncurry (bivariateConv hHat xHat)) 1 μ ≤
      eLpNorm (Function.uncurry hHat) 1 μ * eLpNorm (Function.uncurry xHat) 1 μ := by
    rw [eLpNorm_congr_ae hae]
    calc eLpNorm ((Function.uncurry hHat) ⋆[L, μ] (Function.uncurry xHat)) 1 μ
        ≤ ‖L‖ₑ * eLpNorm (Function.uncurry hHat) 1 μ * eLpNorm (Function.uncurry xHat) 1 μ := hy
      _ ≤ 1 * eLpNorm (Function.uncurry hHat) 1 μ * eLpNorm (Function.uncurry xHat) 1 μ := by
          gcongr
      _ = eLpNorm (Function.uncurry hHat) 1 μ * eLpNorm (Function.uncurry xHat) 1 μ := by
          rw [one_mul]
  rw [eLpNorm_one_eq_lintegral_eNorm hconv.aestronglyMeasurable,
    eLpNorm_one_eq_lintegral_eNorm hh.aestronglyMeasurable,
    eLpNorm_one_eq_lintegral_eNorm hx.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm hconv,
    ← ofReal_integral_norm_eq_lintegral_eNorm hh, ← ofReal_integral_norm_eq_lintegral_eNorm hx,
    ← ENNReal.ofReal_mul (integral_nonneg fun _ ↦ norm_nonneg _)] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)
    (integral_nonneg fun _ ↦ norm_nonneg _))).mp hle

/-- Bundled continuous linear operator `\hat{Y} : L¹(ℝ × 𝕋, StateVec N) →L[ℝ] L¹(ℝ × 𝕋, StateVec N)`
induced by a causal `L¹(ℝ × 𝕋)` bivariate kernel `\hat{h}`. -/
@[no_expose] def bivariateConvLpCLM {N : ℕ} (hHat : ℝ → Torus → OpMat N)
    (hc : ∀ τ < 0, ∀ tHat : Torus, hHat τ tHat = 0)
    (hh : Integrable (Function.uncurry hHat) ((volume : Measure ℝ).prod (volume : Measure Torus))) :
    Lp (StateVec N) 1 ((volume : Measure ℝ).prod (volume : Measure Torus)) →L[ℝ]
      Lp (StateVec N) 1 ((volume : Measure ℝ).prod (volume : Measure Torus)) :=
  let μ : Measure (ℝ × Torus) := (volume : Measure ℝ).prod (volume : Measure Torus)
  let L := ContinuousLinearMap.id ℝ (OpMat N)
  LinearMap.mkContinuous
    { toFun := fun x ↦
        (integrable_bivariateConv hc hh
          (by simpa [Function.uncurry_curry] using L1.integrable_coeFn (μ := μ) x)).toL1
          (Function.uncurry (bivariateConv hHat (Function.curry x)))
      map_add' := fun x y ↦ by
        ext1
        have hx : Integrable (Function.uncurry (Function.curry ⇑x)) μ := by
          simpa [Function.uncurry_curry] using L1.integrable_coeFn (μ := μ) x
        have hy : Integrable (Function.uncurry (Function.curry ⇑y)) μ := by
          simpa [Function.uncurry_curry] using L1.integrable_coeFn (μ := μ) y
        have hxy : Integrable (Function.uncurry (Function.curry ⇑(x + y))) μ := by
          simpa [Function.uncurry_curry] using L1.integrable_coeFn (μ := μ) (x + y)
        have hx_int := integrable_bivariateConv hc hh hx
        have hy_int := integrable_bivariateConv hc hh hy
        have hcongr := convolution_congr L (μ := μ)
          (Filter.EventuallyEq.rfl : (Function.uncurry hHat) =ᵐ[μ] (Function.uncurry hHat))
          (Lp.coeFn_add x y)
        refine (Integrable.coeFn_toL1 _).trans ?_
        filter_upwards [bivariateConv_ae_eq_convolution_of_isCausal hc hh hxy,
          bivariateConv_ae_eq_convolution_of_isCausal hc hh hx,
          bivariateConv_ae_eq_convolution_of_isCausal hc hh hy,
          hh.ae_convolution_exists L hx, hh.ae_convolution_exists L hy,
          Integrable.coeFn_toL1 hx_int, Integrable.coeFn_toL1 hy_int,
          Lp.coeFn_add (hx_int.toL1 _) (hy_int.toL1 _)]
          with p hp_xy hp_x hp_y hcx hcy hx1 hy1 hsum
        rw [hsum, Pi.add_apply, hx1, hy1, hp_xy, hp_x, hp_y]
        have heq := congr_fun hcongr p
        change ((Function.uncurry hHat) ⋆[L, μ] ⇑(x + y)) p =
          ((Function.uncurry hHat) ⋆[L, μ] (⇑x + ⇑y)) p at heq
        simpa [Function.uncurry_curry] using heq.trans (hcx.distrib_add hcy)
      map_smul' := fun c x ↦ by
        ext1
        have hx : Integrable (Function.uncurry (Function.curry ⇑x)) μ := by
          simpa [Function.uncurry_curry] using L1.integrable_coeFn (μ := μ) x
        have hcx : Integrable (Function.uncurry (Function.curry ⇑(c • x))) μ := by
          simpa [Function.uncurry_curry] using L1.integrable_coeFn (μ := μ) (c • x)
        have hx_int := integrable_bivariateConv hc hh hx
        have hcongr := convolution_congr L (μ := μ)
          (Filter.EventuallyEq.rfl : (Function.uncurry hHat) =ᵐ[μ] (Function.uncurry hHat))
          (Lp.coeFn_smul c x)
        refine (Integrable.coeFn_toL1 _).trans ?_
        filter_upwards [bivariateConv_ae_eq_convolution_of_isCausal hc hh hcx,
          bivariateConv_ae_eq_convolution_of_isCausal hc hh hx,
          Integrable.coeFn_toL1 hx_int, Lp.coeFn_smul c (hx_int.toL1 _)]
          with p hp_cx hp_x hx1 hsmul
        rw [RingHom.id_apply, hsmul, Pi.smul_apply, hx1, hp_cx, hp_x]
        have heq := congr_fun hcongr p
        change ((Function.uncurry hHat) ⋆[L, μ] ⇑(c • x)) p =
          ((Function.uncurry hHat) ⋆[L, μ] (c • ⇑x)) p at heq
        simpa [Function.uncurry_curry] using heq.trans (congr_fun (convolution_smul) p) }
    (∫ p, ‖Function.uncurry hHat p‖ ∂μ) fun x ↦ by
      have hx : Integrable (Function.uncurry (Function.curry ⇑x)) μ := by
        simpa [Function.uncurry_curry] using L1.integrable_coeFn (μ := μ) x
      have hx_int := integrable_bivariateConv hc hh hx
      change ‖hx_int.toL1 _‖ ≤ _
      rw [L1.norm_eq_integral_norm, L1.norm_eq_integral_norm]
      refine (integral_congr_ae ((Integrable.coeFn_toL1 hx_int).mono fun p hp ↦ by
        rw [hp])).le.trans ?_
      simpa [Function.uncurry_curry] using l1_bound_bivariateConv hc hh hx

lemma bivariateConvLpCLM_apply_ae {N : ℕ} (hHat : ℝ → Torus → OpMat N)
    (hc : ∀ τ < 0, ∀ tHat : Torus, hHat τ tHat = 0)
    (hh : Integrable (Function.uncurry hHat) ((volume : Measure ℝ).prod (volume : Measure Torus)))
    (x : Lp (StateVec N) 1 ((volume : Measure ℝ).prod (volume : Measure Torus))) :
    (bivariateConvLpCLM hHat hc hh x : ℝ × Torus → StateVec N)
      =ᵐ[(volume : Measure ℝ).prod (volume : Measure Torus)]
        Function.uncurry (bivariateConv hHat (Function.curry x)) :=
  Integrable.coeFn_toL1 (integrable_bivariateConv hc hh
    (by simpa [Function.uncurry_curry] using L1.integrable_coeFn x))

lemma norm_bivariateConvLpCLM_le {N : ℕ} (hHat : ℝ → Torus → OpMat N)
    (hc : ∀ τ < 0, ∀ tHat : Torus, hHat τ tHat = 0)
    (hh : Integrable (Function.uncurry hHat) ((volume : Measure ℝ).prod (volume : Measure Torus))) :
    ‖bivariateConvLpCLM hHat hc hh‖ ≤
      ∫ p, ‖Function.uncurry hHat p‖ ∂((volume : Measure ℝ).prod (volume : Measure Torus)) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (integral_nonneg fun _ ↦ norm_nonneg _) fun x ↦ ?_
  have hx : Integrable (Function.uncurry (Function.curry ⇑x))
      ((volume : Measure ℝ).prod (volume : Measure Torus)) := by
    simpa [Function.uncurry_curry] using L1.integrable_coeFn x
  change ‖(integrable_bivariateConv hc hh hx).toL1 _‖ ≤ _
  rw [L1.norm_eq_integral_norm, L1.norm_eq_integral_norm]
  refine (integral_congr_ae ((Integrable.coeFn_toL1 (integrable_bivariateConv hc hh hx)).mono
    fun p hp ↦ by rw [hp])).le.trans ?_
  simpa [Function.uncurry_curry] using l1_bound_bivariateConv hc hh hx

/-! ### Kernel compatibility identities and Section 3 coincidence theorems -/

/-- First pointwise kernel-compatibility identity linking `h` and `\hat{h}` at `(t, τ', θ)`. -/
def SatisfiesKernelEq1 {N : ℕ} (h : ℝ → OpMat N) (hHat : ℝ → Torus → OpMat N)
    (ω : ℝ → ℝ) (xHat : ℝ → Torus → StateVec N) (t τ' : ℝ) (θ : Torus) : Prop :=
  h (t - τ') (xHat τ' (((phase ω τ' : ℝ) : Torus) + θ)) =
    ∫ t' : Torus, hHat (t - τ') (((phase ω t : ℝ) : Torus) + θ - t') (xHat τ' t')

lemma satisfiesKernelEq1_def {N : ℕ} (h : ℝ → OpMat N) (hHat : ℝ → Torus → OpMat N)
    (ω : ℝ → ℝ) (xHat : ℝ → Torus → StateVec N) (t τ' : ℝ) (θ : Torus) :
    SatisfiesKernelEq1 h hHat ω xHat t τ' θ ↔
      h (t - τ') (xHat τ' (((phase ω τ' : ℝ) : Torus) + θ)) =
        ∫ t' : Torus, hHat (t - τ') (((phase ω t : ℝ) : Torus) + θ - t') (xHat τ' t') := Iff.rfl

@[simp, grind =]
lemma satisfiesKernelEq1_iff {N : ℕ} (h : ℝ → OpMat N) (hHat : ℝ → Torus → OpMat N)
    (ω : ℝ → ℝ) (xHat : ℝ → Torus → StateVec N) (t τ' : ℝ) (θ : Torus) :
    SatisfiesKernelEq1 h hHat ω xHat t τ' θ ↔
      h (t - τ') (xHat τ' (((phase ω τ' : ℝ) : Torus) + θ)) =
        ∫ t' : Torus, hHat (t - τ') (((phase ω t : ℝ) : Torus) + θ - t') (xHat τ' t') := Iff.rfl

/-- Second (time-shifted) pointwise kernel-compatibility identity linking `h` and `\hat{h}` at
`(t, τ', θ)`. -/
def SatisfiesKernelEq2 {N : ℕ} (h : ℝ → OpMat N) (hHat : ℝ → Torus → OpMat N)
    (ω : ℝ → ℝ) (xHat : ℝ → Torus → StateVec N) (t τ' : ℝ) (θ : Torus) : Prop :=
  h τ' (xHat (t - τ') (((phase ω (t - τ') : ℝ) : Torus) + θ)) =
    ∫ t' : Torus, hHat τ' t' (xHat (t - τ') (((phase ω t : ℝ) : Torus) + θ - t'))

lemma satisfiesKernelEq2_def {N : ℕ} (h : ℝ → OpMat N) (hHat : ℝ → Torus → OpMat N)
    (ω : ℝ → ℝ) (xHat : ℝ → Torus → StateVec N) (t τ' : ℝ) (θ : Torus) :
    SatisfiesKernelEq2 h hHat ω xHat t τ' θ ↔
      h τ' (xHat (t - τ') (((phase ω (t - τ') : ℝ) : Torus) + θ)) =
        ∫ t' : Torus, hHat τ' t' (xHat (t - τ') (((phase ω t : ℝ) : Torus) + θ - t')) := Iff.rfl

@[simp, grind =]
lemma satisfiesKernelEq2_iff {N : ℕ} (h : ℝ → OpMat N) (hHat : ℝ → Torus → OpMat N)
    (ω : ℝ → ℝ) (xHat : ℝ → Torus → StateVec N) (t τ' : ℝ) (θ : Torus) :
    SatisfiesKernelEq2 h hHat ω xHat t τ' θ ↔
      h τ' (xHat (t - τ') (((phase ω (t - τ') : ℝ) : Torus) + θ)) =
        ∫ t' : Torus, hHat τ' t' (xHat (t - τ') (((phase ω t : ℝ) : Torus) + θ - t')) := Iff.rfl

/-- Equivalence of the two kernel-compatibility identities via cyclic translation on `Torus`. -/
theorem satisfiesKernelEq1_iff_satisfiesKernelEq2 {N : ℕ} (h : ℝ → OpMat N)
    (hHat : ℝ → Torus → OpMat N) (ω : ℝ → ℝ) (xHat : ℝ → Torus → StateVec N)
    (t τ' : ℝ) (θ : Torus) :
    SatisfiesKernelEq1 h hHat ω xHat t τ' θ ↔
      SatisfiesKernelEq2 h hHat ω xHat t (t - τ') θ := by
  let u : Torus := ((phase ω t : ℝ) : Torus) + θ
  have hint :
      (∫ t' : Torus, hHat (t - τ') (u - t') (xHat τ' t')) =
        ∫ s : Torus, hHat (t - τ') s (xHat τ' (u - s)) := by
    have hsub := integral_sub_left_eq_self (fun s : Torus ↦ hHat (t - τ') s (xHat τ' (u - s)))
      (volume : Measure Torus) u
    simpa [sub_sub_cancel] using hsub
  simp only [SatisfiesKernelEq1, SatisfiesKernelEq2, sub_sub_cancel]
  rw [show ((phase ω t : ℝ) : Torus) + θ = u from rfl, hint]

/-- Coincidence of univariate and bivariate convolutions along a characteristic curve under the
first kernel-compatibility condition. -/
theorem univariateConv_along_characteristic_eq_bivariateConv_of_eq1 {N : ℕ}
    {h : ℝ → OpMat N} {hHat : ℝ → Torus → OpMat N} {ω : ℝ → ℝ}
    {xHat : ℝ → Torus → StateVec N} {t : ℝ} {θ : Torus}
    (heq : ∀ τ' ≤ t, SatisfiesKernelEq1 h hHat ω xHat t τ' θ) :
    univariateConv h (xTheta ω xHat θ) t =
      bivariateConv hHat xHat t (((phase ω t : ℝ) : Torus) + θ) := by
  simp only [univariateConv_apply, bivariateConv_apply, xTheta_apply]
  exact setIntegral_congr_fun measurableSet_Iic fun τ' hτ' ↦ heq τ' hτ'

/-- Coincidence of univariate and bivariate convolutions along a characteristic curve under the
second kernel-compatibility condition. -/
theorem univariateConv_along_characteristic_eq_bivariateConv_of_eq2 {N : ℕ}
    {h : ℝ → OpMat N} {hHat : ℝ → Torus → OpMat N} {ω : ℝ → ℝ}
    {xHat : ℝ → Torus → StateVec N} {t : ℝ} {θ : Torus}
    (heq : ∀ τ' ≥ 0, SatisfiesKernelEq2 h hHat ω xHat t τ' θ) :
    univariateConv h (xTheta ω xHat θ) t =
      bivariateConv hHat xHat t (((phase ω t : ℝ) : Torus) + θ) :=
  univariateConv_along_characteristic_eq_bivariateConv_of_eq1 fun τ' hτ' ↦
    (satisfiesKernelEq1_iff_satisfiesKernelEq2 h hHat ω xHat t τ' θ).mpr
      (heq (t - τ') (sub_nonneg.mpr hτ'))

/-- Characteristic curve restriction of a multirate integro-PDE solution solves the integro-DAE
when the first kernel-compatibility condition holds. -/
theorem isIntegroDaeSolution_along_characteristic_of_eq1 {N : ℕ}
    {q i : StateVec N → StateVec N} {h : ℝ → OpMat N} {hHat : ℝ → Torus → OpMat N}
    {ω : ℝ → ℝ} {sHat : ℝ → Torus → StateVec N} {x₀ : Torus → StateVec N}
    {s : ℝ → StateVec N} {xHat : ℝ → Torus → StateVec N} {θ : Torus}
    (hpde : IsCorrectedMultirateIntegroPde q i ω (bivariateConv hHat) sHat x₀ xHat)
    (hsrc : ∀ t : ℝ, sHat t (((phase ω t : ℝ) : Torus) + θ) = s t)
    (heq : ∀ t : ℝ, ∀ τ' ≤ t, SatisfiesKernelEq1 h hHat ω xHat t τ' θ) :
    IsIntegroDaeSolution q i h s (x₀ θ) (xTheta ω xHat θ) := by
  obtain ⟨u₀, rfl⟩ := QuotientAddGroup.mk_surjective θ
  refine ⟨fun t ↦ ?_, by simp [xTheta, hpde.2]⟩
  obtain ⟨D, ω', hD, hω, heq_pde⟩ := hpde.1 t (phase ω t + u₀)
  have hderiv := hasDerivAt_along_characteristic_of_hasFDerivAt hD hω
  have hconv := univariateConv_along_characteristic_eq_bivariateConv_of_eq1 (heq t)
  have hval : D (1, 0) + ω' • D (0, 1) =
      s t - i (xTheta ω xHat (u₀ : Torus) t) -
        univariateConv h (xTheta ω xHat (u₀ : Torus)) t := by
    have hs := hsrc t
    simp only [AddCircle.coe_add] at heq_pde
    rw [← hs, ← heq_pde, hconv]
    simp only [xTheta_apply]; abel
  rwa [hval] at hderiv

/-- Characteristic curve restriction of a multirate integro-PDE solution solves the integro-DAE
when the second kernel-compatibility condition holds. -/
theorem isIntegroDaeSolution_along_characteristic_of_eq2 {N : ℕ}
    {q i : StateVec N → StateVec N} {h : ℝ → OpMat N} {hHat : ℝ → Torus → OpMat N}
    {ω : ℝ → ℝ} {sHat : ℝ → Torus → StateVec N} {x₀ : Torus → StateVec N}
    {s : ℝ → StateVec N} {xHat : ℝ → Torus → StateVec N} {θ : Torus}
    (hpde : IsCorrectedMultirateIntegroPde q i ω (bivariateConv hHat) sHat x₀ xHat)
    (hsrc : ∀ t : ℝ, sHat t (((phase ω t : ℝ) : Torus) + θ) = s t)
    (heq : ∀ t : ℝ, ∀ τ' ≥ 0, SatisfiesKernelEq2 h hHat ω xHat t τ' θ) :
    IsIntegroDaeSolution q i h s (x₀ θ) (xTheta ω xHat θ) :=
  isIntegroDaeSolution_along_characteristic_of_eq1 hpde hsrc fun t τ' hτ' ↦
    (satisfiesKernelEq1_iff_satisfiesKernelEq2 h hHat ω xHat t τ' θ).mpr
      (heq t (t - τ') (sub_nonneg.mpr hτ'))

/-- Constant-frequency characteristic restriction solves the integro-DAE directly under the
characteristic convolution operator `constFreqConv`. -/
theorem isIntegroDaeSolution_along_characteristic_of_constFreq {N : ℕ}
    {q i : StateVec N → StateVec N} {h : ℝ → OpMat N} {ω₀ : ℝ}
    {sHat : ℝ → Torus → StateVec N} {x₀ : Torus → StateVec N}
    {s : ℝ → StateVec N} {xHat : ℝ → Torus → StateVec N} {θ : Torus}
    (hpde : IsCorrectedMultirateIntegroPde q i (fun _ ↦ ω₀)
      (fun xh τ tHat ↦ constFreqConv h xh ω₀ τ tHat) sHat x₀ xHat)
    (hsrc : ∀ t : ℝ, sHat t (((ω₀ * t : ℝ) : Torus) + θ) = s t) :
    IsIntegroDaeSolution q i h s (x₀ θ) (xTheta (fun _ ↦ ω₀) xHat θ) := by
  obtain ⟨u₀, rfl⟩ := QuotientAddGroup.mk_surjective θ
  refine ⟨fun t ↦ ?_, by simp [xTheta, hpde.2]⟩
  obtain ⟨D, ω', hD, hω, heq_pde⟩ := hpde.1 t (phase (fun _ ↦ ω₀) t + u₀)
  have hderiv := hasDerivAt_along_characteristic_of_hasFDerivAt hD hω
  have hconv := constFreqConv_along_characteristic h xHat ω₀ t (u₀ : Torus)
  have hval : D (1, 0) + ω' • D (0, 1) =
      s t - i (xTheta (fun _ ↦ ω₀) xHat (u₀ : Torus) t) -
        univariateConv h (xTheta (fun _ ↦ ω₀) xHat (u₀ : Torus)) t := by
    have hs := hsrc t
    simp only [phase_apply, AddCircle.coe_add] at heq_pde hs hconv
    rw [← hs, ← heq_pde, hconv]
    simp only [xTheta_apply, phase_apply]; abel
  rwa [hval] at hderiv

/-! ### Trigonometric helpers on `Torus` -/

private def torusSin (tHat : Torus) : ℝ := (_root_.fourier (T := 2 * Real.pi) 1 tHat).im
private def torusCos (tHat : Torus) : ℝ := (_root_.fourier (T := 2 * Real.pi) 1 tHat).re

private lemma fourier_one_coe (t : ℝ) :
    _root_.fourier (T := 2 * Real.pi) 1 (t : Torus) = Complex.exp ((t : ℂ) * Complex.I) := by
  rw [_root_.fourier_coe_apply]
  congr 1
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast; field_simp [hpi]

@[simp] private lemma torusSin_coe (t : ℝ) : torusSin (t : Torus) = Real.sin t := by
  rw [torusSin, fourier_one_coe, Complex.exp_mul_I]; simp [Complex.sin_ofReal_re]

@[simp] private lemma torusCos_coe (t : ℝ) : torusCos (t : Torus) = Real.cos t := by
  rw [torusCos, fourier_one_coe, Complex.exp_mul_I]
  simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]

@[fun_prop] private lemma continuous_torusSin : Continuous torusSin :=
  Complex.continuous_im.comp (_root_.fourier (T := 2 * Real.pi) 1).continuous

@[fun_prop] private lemma continuous_torusCos : Continuous torusCos :=
  Complex.continuous_re.comp (_root_.fourier (T := 2 * Real.pi) 1).continuous

private lemma abs_torusCos_le_one (tHat : Torus) : |torusCos tHat| ≤ 1 := by
  induction tHat using QuotientAddGroup.induction_on with | _ t => simpa using Real.abs_cos_le_one t

private lemma abs_torusSin_le_one (tHat : Torus) : |torusSin tHat| ≤ 1 := by
  induction tHat using QuotientAddGroup.induction_on with | _ t => simpa using Real.abs_sin_le_one t

private lemma integral_torusCos_sub_mul_cos (a : Torus) :
    ∫ t' : Torus, torusCos (a - t') * torusCos t' = Real.pi * torusCos a := by
  induction a using QuotientAddGroup.induction_on with
  | _ α =>
    rw [torusCos_coe, ← AddCircle.integral_preimage (2 * Real.pi) 0, zero_add,
      ← intervalIntegral.integral_of_le Real.two_pi_pos.le]
    have hfun : (fun t' : ℝ ↦ torusCos ((α : Torus) - (t' : Torus)) * torusCos (t' : Torus)) =
        fun t' : ℝ ↦ Real.cos α * (Real.cos t' * Real.cos t') +
          Real.sin α * (Real.sin t' * Real.cos t') := by
      ext t'; rw [← AddCircle.coe_sub, torusCos_coe, torusCos_coe, Real.cos_sub]; ring
    rw [hfun]
    have hderiv : ∀ x ∈ Set.uIcc 0 (2 * Real.pi), HasDerivAt
        (fun x ↦ Real.cos α * (x / 2 + Real.sin x * Real.cos x / 2) +
          Real.sin α * (Real.sin x ^ 2 / 2))
        (Real.cos α * (Real.cos x * Real.cos x) +
          Real.sin α * (Real.sin x * Real.cos x)) x := fun x _ ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ x / 2 + Real.sin x * Real.cos x / 2)
          (Real.cos x * Real.cos x) x := by
        have h := ((hasDerivAt_id x).div_const 2).add
          (((Real.hasDerivAt_sin x).mul (Real.hasDerivAt_cos x)).div_const 2)
        refine h.congr_deriv ?_
        have hsq := Real.sin_sq_add_cos_sq x
        nlinarith
      have h2 : HasDerivAt (fun x : ℝ ↦ Real.sin x ^ 2 / 2) (Real.sin x * Real.cos x) x := by
        convert ((Real.hasDerivAt_sin x).pow 2).div_const 2 using 1; ring
      exact (h1.const_mul (Real.cos α)).add (h2.const_mul (Real.sin α))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp [Real.sin_two_pi, Real.cos_two_pi]; ring

private lemma integral_torusCos_sub_mul_sin (a : Torus) :
    ∫ t' : Torus, torusCos (a - t') * torusSin t' = Real.pi * torusSin a := by
  induction a using QuotientAddGroup.induction_on with
  | _ α =>
    rw [torusSin_coe, ← AddCircle.integral_preimage (2 * Real.pi) 0, zero_add,
      ← intervalIntegral.integral_of_le Real.two_pi_pos.le]
    have hfun : (fun t' : ℝ ↦ torusCos ((α : Torus) - (t' : Torus)) * torusSin (t' : Torus)) =
        fun t' : ℝ ↦ Real.cos α * (Real.cos t' * Real.sin t') +
          Real.sin α * (Real.sin t' * Real.sin t') := by
      ext t'; rw [← AddCircle.coe_sub, torusCos_coe, torusSin_coe, Real.cos_sub]; ring
    rw [hfun]
    have hderiv : ∀ x ∈ Set.uIcc 0 (2 * Real.pi), HasDerivAt
        (fun x ↦ Real.cos α * (-(Real.cos x ^ 2 / 2)) +
          Real.sin α * (x / 2 - Real.sin x * Real.cos x / 2))
        (Real.cos α * (Real.cos x * Real.sin x) +
          Real.sin α * (Real.sin x * Real.sin x)) x := fun x _ ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ -(Real.cos x ^ 2 / 2)) (Real.cos x * Real.sin x) x := by
        convert (((Real.hasDerivAt_cos x).pow 2).div_const 2).neg using 1; ring
      have h2 : HasDerivAt (fun x : ℝ ↦ x / 2 - Real.sin x * Real.cos x / 2)
          (Real.sin x * Real.sin x) x := by
        have h := ((hasDerivAt_id x).div_const 2).sub
          (((Real.hasDerivAt_sin x).mul (Real.hasDerivAt_cos x)).div_const 2)
        refine h.congr_deriv ?_
        have hsq := Real.sin_sq_add_cos_sq x
        nlinarith
      exact (h1.const_mul (Real.cos α)).add (h2.const_mul (Real.sin α))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp [Real.sin_two_pi, Real.cos_two_pi]; ring

private lemma hasFDerivAt_stateVec {N : ℕ} {f : ℝ × ℝ → StateVec N}
    (d : Fin N → (ℝ × ℝ →L[ℝ] ℝ)) {p : ℝ × ℝ}
    (hf : ∀ j : Fin N, HasFDerivAt (fun x ↦ f x j) (d j) p) :
    HasFDerivAt f
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ ℝ)).symm.toContinuousLinearMap ∘L
        ContinuousLinearMap.pi d) p := by
  have hpi : HasFDerivAt (fun x j ↦ f x j) (ContinuousLinearMap.pi d) p := hasFDerivAt_pi.mpr hf
  have hcomp := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ ℝ)).symm.toContinuousLinearMap
    |>.hasFDerivAt.comp p hpi
  convert hcomp using 1
  ext x j; rfl

private lemma hasDerivAt_stateVec {N : ℕ} {f : ℝ → StateVec N} (d : Fin N → ℝ) {t : ℝ}
    (hf : ∀ j : Fin N, HasDerivAt (fun x ↦ f x j) (d j) t) :
    HasDerivAt f (WithLp.toLp 2 d) t := by
  have hpi : HasFDerivAt (fun x j ↦ f x j)
      (ContinuousLinearMap.pi fun j ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight (d j)) t :=
    hasFDerivAt_pi.mpr fun j ↦ (hf j).hasFDerivAt
  have hcomp := ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ ℝ)).symm.toContinuousLinearMap
    |>.hasFDerivAt.comp t hpi).hasDerivAt
  convert hcomp using 1
  · ext x j; rfl
  · ext j; simp

/-! ### Non-vacuity witness on a genuine `N = 2` nonlinear integro-DAE -/

private def witnessM : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ if i = j then (if i = 0 then 2 else 3) else -1

private def witnessH (τ : ℝ) : OpMat 2 :=
  if 0 ≤ τ then Real.exp (-τ) • matrixOpCLM witnessM else 0

private def witnessHHat (τ : ℝ) (tHat : Torus) : OpMat 2 :=
  (1 / Real.pi * torusCos (tHat - (τ : Torus))) • witnessH τ

private def witnessI (v : StateVec 2) : StateVec 2 :=
  WithLp.toLp 2 (fun j ↦ v j + v j ^ 3)

private def witnessUnitVec (tHat : Torus) : StateVec 2 :=
  WithLp.toLp 2 (fun j : Fin 2 ↦ if j = 0 then torusCos tHat else torusSin tHat)

private def witnessUnitVecDeriv (tHat : Torus) : StateVec 2 :=
  WithLp.toLp 2 (fun j : Fin 2 ↦ if j = 0 then -torusSin tHat else torusCos tHat)

private def witnessXHat (τ : ℝ) (tHat : Torus) : StateVec 2 :=
  Real.exp (-(τ ^ 2)) • witnessUnitVec tHat

private def witnessX₀ (θ : Torus) : StateVec 2 := witnessXHat 0 θ

private def witnessSHat (τ : ℝ) (tHat : Torus) : StateVec 2 :=
  (-2 * τ * Real.exp (-(τ ^ 2))) • witnessUnitVec tHat +
    Real.exp (-(τ ^ 2)) • witnessUnitVecDeriv tHat +
    witnessI (witnessXHat τ tHat) + bivariateConv witnessHHat witnessXHat τ tHat

private lemma continuous_witnessUnitVec : Continuous witnessUnitVec := by
  refine (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun j ↦ ?_)
  fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte]; exact continuous_torusCos
  · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte]; exact continuous_torusSin

private lemma norm_witnessUnitVec_le (tHat : Torus) : ‖witnessUnitVec tHat‖ ≤ 2 := by
  rw [PiLp.norm_eq_of_L2]
  calc Real.sqrt (∑ i : Fin 2, ‖witnessUnitVec tHat i‖ ^ 2)
      ≤ Real.sqrt (1 + 1) := by
        refine Real.sqrt_le_sqrt ?_
        simp only [Fin.sum_univ_two, witnessUnitVec, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]
        have h0 : torusCos tHat ^ 2 ≤ 1 := by
          rw [← sq_abs]; nlinarith [abs_torusCos_le_one tHat, abs_nonneg (torusCos tHat)]
        have h1 : torusSin tHat ^ 2 ≤ 1 := by
          rw [← sq_abs]; nlinarith [abs_torusSin_le_one tHat, abs_nonneg (torusSin tHat)]
        simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq]; linarith
    _ ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num

private lemma witnessH_isCausal : IsCausal witnessH := fun _ ht ↦ by
  simp [witnessH, not_le.mpr ht]

private lemma witnessH_integrable : Integrable witnessH := by
  have hexp : IntegrableOn (fun τ : ℝ ↦ Real.exp (-τ)) (Set.Ici 0) :=
    (integrableOn_exp_neg_Ioi 0).congr_set_ae Ioi_ae_eq_Ici.symm
  have heq : witnessH = (Set.Ici (0 : ℝ)).indicator
      (fun τ : ℝ ↦ Real.exp (-τ) • matrixOpCLM witnessM) := by
    ext τ; simp [witnessH, Set.indicator_apply, Set.mem_Ici]
  rw [heq]
  exact (integrable_indicator_iff measurableSet_Ici).mpr (hexp.smul_const (matrixOpCLM witnessM))

private lemma witnessHHat_integrable :
    Integrable (Function.uncurry witnessHHat)
      ((volume : Measure ℝ).prod (volume : Measure Torus)) := by
  let μ : Measure (ℝ × Torus) := (volume : Measure ℝ).prod (volume : Measure Torus)
  have hsm : AEStronglyMeasurable (Function.uncurry witnessHHat) μ := by
    have hscalar : Continuous (fun p : ℝ × Torus ↦
        (1 / Real.pi : ℝ) * torusCos (p.2 - (p.1 : Torus)) * Real.exp (-p.1)) :=
      ((continuous_const (y := (1 / Real.pi : ℝ))).mul (continuous_torusCos.comp
        (continuous_snd.sub ((AddCircle.continuous_mk' (2 * Real.pi)).comp continuous_fst)))).mul
        (Real.continuous_exp.comp continuous_fst.neg)
    have hind : Function.uncurry witnessHHat =
        (Set.Ici (0 : ℝ) ×ˢ Set.univ).indicator (fun p : ℝ × Torus ↦
          (1 / Real.pi * torusCos (p.2 - (p.1 : Torus)) * Real.exp (-p.1)) •
            matrixOpCLM witnessM) := by
      ext ⟨τ, tHat⟩; by_cases hτ : 0 ≤ τ <;> simp [witnessHHat, witnessH, hτ, mul_smul]
    rw [hind]
    exact (hscalar.smul continuous_const).aestronglyMeasurable.indicator
      (measurableSet_Ici.prod MeasurableSet.univ)
  have hdom : Integrable (fun p : ℝ × Torus ↦ (1 / Real.pi) * ‖witnessH p.1‖) μ :=
    (witnessH_integrable.norm.const_mul (1 / Real.pi)).comp_fst (volume : Measure Torus)
  refine hdom.mono' hsm (Filter.Eventually.of_forall fun ⟨τ, tHat⟩ ↦ ?_)
  dsimp [Function.uncurry, witnessHHat]
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (by positivity) (abs_torusCos_le_one _)) (norm_nonneg _)

private lemma witnessXHat_integrable :
    Integrable (Function.uncurry witnessXHat)
      ((volume : Measure ℝ).prod (volume : Measure Torus)) := by
  let μ : Measure (ℝ × Torus) := (volume : Measure ℝ).prod (volume : Measure Torus)
  have hcont : Continuous (Function.uncurry witnessXHat) :=
    (Real.continuous_exp.comp (continuous_fst.pow 2).neg).smul
      (continuous_witnessUnitVec.comp continuous_snd)
  have hdom : Integrable (fun p : ℝ × Torus ↦ Real.exp (-1 * p.1 ^ 2) * 2) μ :=
    ((integrable_exp_neg_mul_sq zero_lt_one).mul_const 2).comp_fst (volume : Measure Torus)
  refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun ⟨τ, tHat⟩ ↦ ?_)
  dsimp [Function.uncurry, witnessXHat]
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, neg_mul, one_mul]
  exact mul_le_mul_of_nonneg_left (norm_witnessUnitVec_le tHat) (Real.exp_pos _).le

private lemma witness_kernelEq1 (t τ' : ℝ) (θ : Torus) :
    SatisfiesKernelEq1 witnessH witnessHHat (fun _ ↦ 1) witnessXHat t τ' θ := by
  rw [satisfiesKernelEq1_iff]
  simp only [phase_apply, one_mul, witnessHHat, witnessXHat]
  have hintegrand : ∀ t' : Torus,
      ((1 / Real.pi * torusCos (((t : ℝ) : Torus) + θ - t' - ((t - τ' : ℝ) : Torus))) •
        witnessH (t - τ')) (Real.exp (-(τ' ^ 2)) • witnessUnitVec t') =
      witnessH (t - τ')
        ((Real.exp (-(τ' ^ 2)) * (1 / Real.pi * torusCos (((τ' : ℝ) : Torus) + θ - t'))) •
          witnessUnitVec t') := fun t' ↦ by
    simp only [smul_apply, ContinuousLinearMap.map_smul]
    have harg : ((t : ℝ) : Torus) + θ - t' - ((t - τ' : ℝ) : Torus) =
        ((τ' : ℝ) : Torus) + θ - t' := by rw [AddCircle.coe_sub]; abel
    rw [harg, smul_smul, mul_comm]
  simp_rw [hintegrand]
  have hint_unit : Integrable
      (fun t' : Torus ↦ torusCos (((τ' : ℝ) : Torus) + θ - t') • witnessUnitVec t') :=
    Continuous.integrable_of_hasCompactSupport
      ((continuous_torusCos.comp (continuous_const.sub continuous_id)).smul
        continuous_witnessUnitVec) (HasCompactSupport.of_compactSpace _)
  have hclm : ∫ t' : Torus, witnessH (t - τ')
      ((Real.exp (-(τ' ^ 2)) * (1 / Real.pi * torusCos (((τ' : ℝ) : Torus) + θ - t'))) •
        witnessUnitVec t') =
      witnessH (t - τ') (∫ t' : Torus,
        (Real.exp (-(τ' ^ 2)) * (1 / Real.pi * torusCos (((τ' : ℝ) : Torus) + θ - t'))) •
          witnessUnitVec t') := by
    simpa only [Pi.smul_apply, smul_smul] using
      (witnessH (t - τ')).integral_comp_comm ((hint_unit.smul (1 / Real.pi)).smul
        (Real.exp (-(τ' ^ 2))))
  rw [hclm]; simp_rw [← smul_smul, integral_smul]
  congr 2; symm; ext j
  have hproj : (EuclideanSpace.proj j : StateVec 2 →L[ℝ] ℝ)
      (∫ t' : Torus, torusCos (((τ' : ℝ) : Torus) + θ - t') • witnessUnitVec t') =
      ∫ t' : Torus, torusCos (((τ' : ℝ) : Torus) + θ - t') * witnessUnitVec t' j := by
    simpa using ((EuclideanSpace.proj j : StateVec 2 →L[ℝ] ℝ).integral_comp_comm hint_unit).symm
  rw [PiLp.smul_apply, smul_eq_mul]
  change (1 / Real.pi) * (EuclideanSpace.proj j : StateVec 2 →L[ℝ] ℝ) _ = _
  rw [hproj]
  fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, witnessUnitVec, WithLp.ofLp_toLp, ↓reduceIte]
    rw [integral_torusCos_sub_mul_cos]; field_simp [Real.pi_ne_zero]
  · simp only [Fin.mk_one, Fin.isValue, witnessUnitVec, WithLp.ofLp_toLp, Fin.reduceEq,
      ↓reduceIte]
    rw [integral_torusCos_sub_mul_sin]; field_simp [Real.pi_ne_zero]

private lemma witness_hasFDerivAt (τ u : ℝ) :
    HasFDerivAt (liftedFlux id witnessXHat)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
          ((-2 * τ * Real.exp (-(τ ^ 2))) • witnessUnitVec (u : Torus)) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
          (Real.exp (-(τ ^ 2)) • witnessUnitVecDeriv (u : Torus))) (τ, u) := by
  have heq : liftedFlux id witnessXHat =
      fun p : ℝ × ℝ ↦ WithLp.toLp 2 (fun j : Fin 2 ↦
        Real.exp (-(p.1 ^ 2)) * (if j = 0 then Real.cos p.2 else Real.sin p.2)) := by
    ext ⟨a, b⟩ j; fin_cases j <;> simp [liftedFlux, witnessXHat, witnessUnitVec]
  rw [heq]
  have hfst : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (τ, u) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have hsnd : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (τ, u) :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have hexp : HasFDerivAt (fun p : ℝ × ℝ ↦ Real.exp (-(p.1 ^ 2)))
      ((-2 * τ * Real.exp (-(τ ^ 2))) • ContinuousLinearMap.fst ℝ ℝ ℝ) (τ, u) := by
    refine ((hfst.pow 2).neg).exp.congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_); simp; ring
  have hcos : HasFDerivAt (fun p : ℝ × ℝ ↦ Real.cos p.2)
      ((-Real.sin u) • ContinuousLinearMap.snd ℝ ℝ ℝ) (τ, u) := by simpa using hsnd.cos
  have hsin : HasFDerivAt (fun p : ℝ × ℝ ↦ Real.sin p.2)
      ((Real.cos u) • ContinuousLinearMap.snd ℝ ℝ ℝ) (τ, u) := by simpa using hsnd.sin
  let d : Fin 2 → (ℝ × ℝ →L[ℝ] ℝ) := fun j ↦
    if j = 0 then
      Real.cos u • ((-2 * τ * Real.exp (-(τ ^ 2))) • ContinuousLinearMap.fst ℝ ℝ ℝ) +
        Real.exp (-(τ ^ 2)) • ((-Real.sin u) • ContinuousLinearMap.snd ℝ ℝ ℝ)
    else
      Real.sin u • ((-2 * τ * Real.exp (-(τ ^ 2))) • ContinuousLinearMap.fst ℝ ℝ ℝ) +
        Real.exp (-(τ ^ 2)) • ((Real.cos u) • ContinuousLinearMap.snd ℝ ℝ ℝ)
  refine (hasFDerivAt_stateVec d fun j ↦ ?_).congr_fderiv
    (ContinuousLinearMap.ext fun ⟨dτ, du⟩ ↦ ?_)
  · fin_cases j
    · exact (hexp.mul hcos).congr_fderiv (ContinuousLinearMap.ext fun p ↦ by simp [d]; ring)
    · exact (hexp.mul hsin).congr_fderiv (ContinuousLinearMap.ext fun p ↦ by simp [d]; ring)
  · ext j; fin_cases j <;> simp [d, witnessUnitVec, witnessUnitVecDeriv] <;> ring

/-- Non-degenerate `N = 2` nonlinear coupled integro-DAE witness simultaneously realizing
causality, `L¹` integrability of `h`, `\hat{h}`, `\hat{x}`, `univariateConv`, and
`bivariateConv`, both kernel-compatibility equations, the constant-frequency characteristic
convolution formula, the multirate integro-PDE, and the integro-DAE solutions along all
characteristic curves. -/
theorem rcIntegroDaeWitness :
    ∃ (i : StateVec 2 → StateVec 2) (h : ℝ → OpMat 2) (hHat : ℝ → Torus → OpMat 2)
      (sHat : ℝ → Torus → StateVec 2) (x₀ : Torus → StateVec 2)
      (xHat : ℝ → Torus → StateVec 2),
      (∃ v : StateVec 2, i (2 • v) ≠ 2 • i v) ∧
      IsCausal h ∧ Integrable h ∧
      Integrable (Function.uncurry hHat) ((volume : Measure ℝ).prod (volume : Measure Torus)) ∧
      Integrable (Function.uncurry xHat) ((volume : Measure ℝ).prod (volume : Measure Torus)) ∧
      (∀ t τ' : ℝ, ∀ θ : Torus, SatisfiesKernelEq1 h hHat (fun _ ↦ 1) xHat t τ' θ) ∧
      (∀ t τ' : ℝ, ∀ θ : Torus, SatisfiesKernelEq2 h hHat (fun _ ↦ 1) xHat t τ' θ) ∧
      IsCorrectedMultirateIntegroPde id i (fun _ ↦ 1) (bivariateConv hHat) sHat x₀ xHat ∧
      (∀ θ : Torus, IsIntegroDaeSolution id i h
        (fun t ↦ sHat t (((phase (fun _ ↦ 1) t : ℝ) : Torus) + θ)) (x₀ θ)
        (xTheta (fun _ ↦ 1) xHat θ)) ∧
      (∀ θ : Torus, Integrable (univariateConv h (xTheta (fun _ ↦ 1) xHat θ))) ∧
      Integrable (Function.uncurry (bivariateConv hHat xHat))
        ((volume : Measure ℝ).prod (volume : Measure Torus)) ∧
      (∀ t : ℝ, ∀ θ : Torus,
        constFreqConv h xHat 1 t (((1 * t : ℝ) : Torus) + θ) =
          univariateConv h (xTheta (fun _ ↦ 1) xHat θ) t) := by
  have hpde : IsCorrectedMultirateIntegroPde id witnessI (fun _ ↦ 1)
      (bivariateConv witnessHHat) witnessSHat witnessX₀ witnessXHat := by
    have hph : phase (fun _ ↦ (1 : ℝ)) = id := by ext x; simp [phase]
    refine ⟨fun τ u ↦ ⟨_, 1, witness_hasFDerivAt τ u, ?_, ?_⟩, fun _ ↦ rfl⟩
    · rw [hph]; exact hasDerivAt_id τ
    · simp [witnessSHat, witnessXHat]
  refine ⟨witnessI, witnessH, witnessHHat, witnessSHat, witnessX₀, witnessXHat,
    ?_, witnessH_isCausal, witnessH_integrable, witnessHHat_integrable, witnessXHat_integrable,
    witness_kernelEq1, ?_, hpde, fun θ ↦ isIntegroDaeSolution_along_characteristic_of_eq1 hpde
      (fun _ ↦ rfl) (fun t τ' _ ↦ witness_kernelEq1 t τ' θ), ?_, ?_, ?_⟩
  · refine ⟨WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ)), fun hlin ↦ ?_⟩
    have h0 := congr_arg (fun v : StateVec 2 ↦ v 0) hlin
    simp [witnessI] at h0; norm_num at h0
  · intro t τ' θ; have h1 := witness_kernelEq1 t (t - τ') θ
    rwa [satisfiesKernelEq1_iff_satisfiesKernelEq2, sub_sub_cancel] at h1
  · intro θ
    have hxθ : Integrable (xTheta (fun _ ↦ 1) witnessXHat θ) := by
      have hdom : Integrable (fun t : ℝ ↦ Real.exp (-1 * t ^ 2) * 2) :=
        (integrable_exp_neg_mul_sq zero_lt_one).mul_const 2
      have hcont : Continuous (xTheta (fun _ ↦ 1) witnessXHat θ) := by
        simp only [xTheta_def, phase_apply, one_mul]
        exact (Real.continuous_exp.comp (continuous_id.pow 2).neg).smul
          (continuous_witnessUnitVec.comp
            ((AddCircle.continuous_mk' (2 * Real.pi)).add continuous_const))
      refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t ↦ ?_)
      simp only [xTheta_apply, witnessXHat, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
        neg_mul, one_mul]
      exact mul_le_mul_of_nonneg_left (norm_witnessUnitVec_le _) (Real.exp_pos _).le
    exact integrable_univariateConv witnessH_isCausal witnessH_integrable hxθ
  · exact integrable_bivariateConv (fun τ hτ tHat ↦ by
      simp [witnessHHat, witnessH, not_le.mpr hτ, smul_zero])
      witnessHHat_integrable witnessXHat_integrable
  · intro t θ; exact constFreqConv_along_characteristic witnessH witnessXHat 1 t θ

/-! ### Source discrepancy disproofs for compiled equations without `\partial / \partial \hat{t}` -/

private def errS (t : ℝ) : StateVec 1 := WithLp.toLp 2 (fun _ ↦ Real.cos t)
private def errSHat (_τ : ℝ) (tHat : Torus) : StateVec 1 := WithLp.toLp 2 (fun _ ↦ torusCos tHat)
private def errX₀ (θ : Torus) : StateVec 1 := WithLp.toLp 2 (fun _ ↦ torusSin θ)
private def errXHat (_τ : ℝ) (tHat : Torus) : StateVec 1 := WithLp.toLp 2 (fun _ ↦ torusSin tHat)
private def errXTilde (τ : ℝ) (tHat : Torus) : StateVec 1 :=
  WithLp.toLp 2 (fun _ ↦ Real.exp (-τ) * torusSin tHat + (1 - Real.exp (-τ)) * torusCos tHat)

/-- Disproof of the literal multirate PDE formulations (omitting `\partial / \partial \hat{t}`):
1. There exists a smooth `N = 1` system `(s, \hat{s}, x_0, \hat{x})` where `\hat{x}(τ, \hat{t}) =
   \sin \hat{t}` solves `IsCorrectedMultiratePde` (and its characteristic restriction solves
   `IsDaeSolution`), yet fails both `IsLiteralMultiratePde` and `IsLiteralMultirateIntegroPde`
   with `\hat{Y} = 0`.
2. On the same system, `\tilde{x}(τ, \hat{t}) = e^{-τ} \sin \hat{t} + (1 - e^{-τ}) \cos \hat{t}`
   solves both `IsLiteralMultiratePde` and `IsLiteralMultirateIntegroPde` with matching initial
   condition and source along the characteristic, yet its characteristic restriction fails
   `IsDaeSolution` (at `t = π / 2`). -/
theorem literal_eq2_counterexample :
    ∃ (s : ℝ → StateVec 1) (sHat : ℝ → Torus → StateVec 1)
      (x₀ : Torus → StateVec 1) (xHat xTilde : ℝ → Torus → StateVec 1),
      IsCorrectedMultiratePde id 0 (fun _ ↦ 1) sHat x₀ xHat ∧
      IsDaeSolution id 0 s (x₀ 0) (xTheta (fun _ ↦ 1) xHat 0) ∧
      ¬ IsLiteralMultiratePde id 0 (fun _ ↦ 1) sHat x₀ xHat ∧
      ¬ IsLiteralMultirateIntegroPde id 0 (fun _ ↦ 1) (fun _ _ _ ↦ 0) sHat x₀ xHat ∧
      IsLiteralMultiratePde id 0 (fun _ ↦ 1) sHat x₀ xTilde ∧
      IsLiteralMultirateIntegroPde id 0 (fun _ ↦ 1) (fun _ _ _ ↦ 0) sHat x₀ xTilde ∧
      xTilde 0 0 = x₀ 0 ∧
      (∀ t : ℝ, sHat t ((phase (fun _ ↦ 1) t : ℝ) : Torus) = s t) ∧
      ¬ IsDaeSolution id 0 s (x₀ 0) (xTheta (fun _ ↦ 1) xTilde 0) := by
  have hph : phase (fun _ ↦ (1 : ℝ)) = id := by ext x; simp [phase]
  have h_corr : IsCorrectedMultiratePde id 0 (fun _ ↦ 1) errSHat errX₀ errXHat := by
    refine ⟨fun τ u ↦ ⟨(ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (WithLp.toLp 2 (fun _ : Fin 1 ↦ Real.cos u)), 1, ?_, ?_, ?_⟩, fun _ ↦ rfl⟩
    · have heq : liftedFlux id errXHat =
          fun p : ℝ × ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ Real.sin p.2) := by
        ext ⟨a, b⟩ j; simp [liftedFlux, errXHat]
      rw [heq]
      have hsnd : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (τ, u) :=
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
      refine (hasFDerivAt_stateVec (fun _ : Fin 1 ↦ Real.cos u • ContinuousLinearMap.snd ℝ ℝ ℝ)
        fun _ ↦ hsnd.sin).congr_fderiv (ContinuousLinearMap.ext fun ⟨dτ, du⟩ ↦ ?_)
      ext j; simp [mul_comm]
    · rw [hph]; exact hasDerivAt_id τ
    · ext j; simp [errSHat]
  have h_dae : IsDaeSolution id 0 errS (errX₀ 0) (xTheta (fun _ ↦ 1) errXHat 0) :=
    isDaeSolution_along_characteristic_of_pde h_corr rfl fun t ↦ by
      ext j; simp [errSHat, errS, phase]
  have h_not_lit : ¬ IsLiteralMultiratePde id 0 (fun _ ↦ 1) errSHat errX₀ errXHat := by
    intro hlit; obtain ⟨dTau, ω', hd, _, heq⟩ := hlit.1 0 0
    have hconst : (fun τ' : ℝ ↦ id (errXHat τ' (0 : Torus))) = fun _ ↦ 0 := by
      ext τ' j; change torusSin (0 : Torus) = 0; simpa using torusSin_coe 0
    have hd_eq : dTau = 0 := hd.unique (by rw [hconst]; exact hasDerivAt_const 0 (0 : StateVec 1))
    have h00 : errXHat 0 (0 : Torus) = 0 := by
      ext j; change torusSin (0 : Torus) = 0; simpa using torusSin_coe 0
    rw [hd_eq, h00] at heq
    have hcoord := congr_arg (fun v : StateVec 1 ↦ v 0) heq
    simp only [id_eq, Pi.zero_apply, smul_zero, add_zero, errSHat, WithLp.ofLp_toLp] at hcoord
    change (0 : ℝ) = torusCos ((0 : ℝ) : Torus) at hcoord
    rw [torusCos_coe, Real.cos_zero] at hcoord; norm_num at hcoord
  have h_not_lit_int :
      ¬ IsLiteralMultirateIntegroPde id 0 (fun _ ↦ 1) (fun _ _ _ ↦ 0) errSHat errX₀ errXHat := by
    intro hlit; apply h_not_lit
    refine ⟨fun τ tHat ↦ ?_, hlit.2⟩
    obtain ⟨dTau, ω', hd, hω, heq⟩ := hlit.1 τ tHat; exact ⟨dTau, ω', hd, hω, by simpa using heq⟩
  have h_tilde_lit : IsLiteralMultiratePde id 0 (fun _ ↦ 1) errSHat errX₀ errXTilde := by
    refine ⟨fun τ tHat ↦ ⟨WithLp.toLp 2 (fun _ ↦ -Real.exp (-τ) * torusSin tHat +
        Real.exp (-τ) * torusCos tHat), 1, ?_, ?_, ?_⟩, fun θ ↦ ?_⟩
    · have hexp : HasDerivAt (fun τ' : ℝ ↦ Real.exp (-τ')) (-Real.exp (-τ)) τ := by
        simpa using (hasDerivAt_id τ).neg.exp
      refine hasDerivAt_stateVec
        (fun _ ↦ -Real.exp (-τ) * torusSin tHat + Real.exp (-τ) * torusCos tHat) fun _ ↦ ?_
      have h1 := hexp.mul_const (torusSin tHat)
      have h2 := ((hasDerivAt_const τ (1 : ℝ)).sub hexp).mul_const (torusCos tHat)
      convert h1.add h2 using 1
      · ext τ'; simp [errXTilde]
      · ring
    · rw [hph]; exact hasDerivAt_id τ
    · ext j; simp [errXTilde, errSHat]; ring
    · ext j; simp [errXTilde, errX₀]
  have h_tilde_lit_int :
      IsLiteralMultirateIntegroPde id 0 (fun _ ↦ 1) (fun _ _ _ ↦ 0) errSHat errX₀ errXTilde :=
    ⟨fun τ tHat ↦ by
      obtain ⟨dTau, ω', hd, hω, heq⟩ := h_tilde_lit.1 τ tHat
      exact ⟨dTau, ω', hd, hω, by simpa using heq⟩, h_tilde_lit.2⟩
  have h_tilde_not_dae :
      ¬ IsDaeSolution id 0 errS (errX₀ 0) (xTheta (fun _ ↦ 1) errXTilde 0) := by
    intro hdae; let t0 : ℝ := Real.pi / 2; have h1 := hdae.1 t0
    have hfun : (fun τ : ℝ ↦ id (xTheta (fun _ ↦ 1) errXTilde 0 τ)) =
        fun τ : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦
          Real.exp (-τ) * Real.sin τ + (1 - Real.exp (-τ)) * Real.cos τ) := by
      ext τ j; simp [xTheta, errXTilde, phase]
    rw [hfun] at h1
    have hcoord_dae := (EuclideanSpace.proj (0 : Fin 1) : StateVec 1 →L[ℝ] ℝ).hasFDerivAt
      |>.comp_hasDerivAt t0 h1
    have hexp : HasDerivAt (fun τ : ℝ ↦ Real.exp (-τ)) (-Real.exp (-t0)) t0 := by
      simpa using (hasDerivAt_id t0).neg.exp
    have hcalc : HasDerivAt
        (fun τ : ℝ ↦ Real.exp (-τ) * Real.sin τ + (1 - Real.exp (-τ)) * Real.cos τ)
        (-Real.sin t0 + 2 * Real.exp (-t0) * Real.cos t0) t0 := by
      have ha := hexp.mul (Real.hasDerivAt_sin t0)
      have hb := ((hasDerivAt_const t0 (1 : ℝ)).sub hexp).mul (Real.hasDerivAt_cos t0)
      convert ha.add hb using 1; simp only [Pi.sub_apply]; ring
    have huniq := hcoord_dae.unique hcalc
    have hcos : Real.cos t0 = 0 := by simp [t0, Real.cos_pi_div_two]
    have hsin : Real.sin t0 = 1 := by simp [t0, Real.sin_pi_div_two]
    simp only [EuclideanSpace.coe_proj, Pi.zero_apply, sub_zero, errS, hcos, hsin] at huniq
    norm_num at huniq
  refine ⟨errS, errSHat, errX₀, errXHat, errXTilde,
    h_corr, h_dae, h_not_lit, h_not_lit_int, h_tilde_lit, h_tilde_lit_int, ?_, ?_,
    h_tilde_not_dae⟩
  · ext j; simp [errXTilde, errX₀]
  · intro t; ext j; simp [errSHat, errS, phase]

end Papers.arxiv_2609_25854
