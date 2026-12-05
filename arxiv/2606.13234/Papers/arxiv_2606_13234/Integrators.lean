module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Sharma, "Switching Hamiltonian Monte
   Carlo for sampling from mixture distributions", arXiv:2606.13234 (v1),
   https://arxiv.org/abs/2606.13234v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovProcess.PoissonSemigroup
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Kernel.Composition.ParallelComp
public import Papers.arxiv_2606_13234.Defs
public import Papers.arxiv_2606_13234.OrderStats

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.ProductMeasure

/-!
# Numerical Integrators for Randomized and Switching HMC

This module formalizes the continuous-space splitting substeps (`B`-step and `E`-step) of
Section 3 (`[E, B]` and `[E, B, S]` schemes) in A. Sharma, *Switching Hamiltonian Monte Carlo
for sampling from mixture distributions* (`arXiv:2606.13234v1`):

1. **Deterministic kick subflow (`B`-step)**: `bStep`, `bKernelPhase`, `bSwitchMap`, `bKernel`.
2. **Exact velocity-position refreshment subflow (`E`-step)**: `jumpVel`, `eJumpStep`,
   `eCholeskyStep`, `eJumpCondKernel`, `eCholeskyCondKernel`, `eCountCondKernel`,
   `eKernelPhase`, `eKernel`, `eCholeskyCondKernel_eq_eJumpCondKernel`,
   `map_sumEquivProd_symm_eCholeskyCondKernel`, quadratic integrability, and `markovStepOp`.

## Source correspondence

`main.tex` (`arXiv:2606.13234v1`):
* Section 3.1 (lines 276–307): `bStep`, `jumpVel`, `eJumpStep`, `eCholeskyStep`,
  `eCholeskyCondKernel_eq_eJumpCondKernel`.
* Section 4 (lines 548–557): `markovStepOp` semigroup evaluations for `B` and `E`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal NNReal BigOperators InnerProductSpace RealInnerProductSpace Matrix

namespace Papers.arxiv_2606_13234

/-! ### 1. Deterministic Drift Subflow (`B`-step) -/

section BStep
variable {d m : ℕ}

/-- Single deterministic velocity kick `(x, v) ↦ (x, v - t • ∇U₀(x))`. -/
def bStep (U₀ : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) (p : PhaseSpace d) : PhaseSpace d :=
  (p.1, p.2 - t • gradient U₀ p.1)
/-- Definitional unfolding of `bStep`. -/
theorem bStep_def (U₀ : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) (p : PhaseSpace d) :
    bStep U₀ t p = (p.1, p.2 - t • gradient U₀ p.1) := rfl
/-- Pointwise evaluation of `bStep`. -/
@[simp, grind =] theorem bStep_apply (U₀ : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)
    (x v : EuclideanSpace ℝ (Fin d)) : bStep U₀ t (x, v) = (x, v - t • gradient U₀ x) := rfl
/-- `bStep U₀ t` is measurable for every potential `U₀`. -/
@[fun_prop] theorem measurable_bStep (U₀ : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) :
    Measurable (bStep U₀ t) :=
  measurable_fst.prodMk
    (measurable_snd.sub ((TauCeti.measurable_gradient U₀).comp measurable_fst |>.const_smul t))
/-- Continuity of `bStep U₀ t` when `U₀` is `C¹`. -/
theorem continuous_bStep {U₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hU : ContDiff ℝ 1 U₀) (t : ℝ) :
    Continuous (bStep U₀ t) :=
  continuous_fst.prodMk
    (continuous_snd.sub (((hU.continuous_gradient one_ne_zero).comp continuous_fst).const_smul t))
/-- Zero-step identity for `bStep`. -/
@[simp] theorem bStep_zero (U₀ : EuclideanSpace ℝ (Fin d) → ℝ) (p : PhaseSpace d) :
    bStep U₀ 0 p = p := by simp [bStep_def]
/-- Additivity of `bStep` in the step size. -/
theorem bStep_add (U₀ : EuclideanSpace ℝ (Fin d) → ℝ) (s t : ℝ) (p : PhaseSpace d) :
    bStep U₀ (s + t) p = bStep U₀ t (bStep U₀ s p) := by
  ext <;> simp [bStep_def, add_smul, sub_sub]

/-- Deterministic Markov kernel on `PhaseSpace d` for the `B`-step. -/
def bKernelPhase (U₀ : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) :
    Kernel (PhaseSpace d) (PhaseSpace d) :=
  Kernel.deterministic (bStep U₀ t) (measurable_bStep U₀ t)
/-- Definitional unfolding of `bKernelPhase`. -/
theorem bKernelPhase_def (U₀ : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) :
    bKernelPhase U₀ t = Kernel.deterministic (bStep U₀ t) (measurable_bStep U₀ t) := rfl
/-- Evaluation of `bKernelPhase` as a Dirac measure. -/
@[simp] theorem bKernelPhase_apply (U₀ : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) (p : PhaseSpace d) :
    bKernelPhase U₀ t p = Measure.dirac (bStep U₀ t p) :=
  Kernel.deterministic_apply (measurable_bStep U₀ t) p
/-- `bKernelPhase U₀ t` is a Markov kernel. -/
instance instIsMarkovKernelBKernelPhase (U₀ : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) :
    IsMarkovKernel (bKernelPhase U₀ t) := by rw [bKernelPhase_def]; infer_instance
/-- Zero-step identity for `bKernelPhase`. -/
@[simp] theorem bKernelPhase_zero (U₀ : EuclideanSpace ℝ (Fin d) → ℝ) :
    bKernelPhase U₀ 0 = Kernel.id := by ext p : 1; simp [Kernel.id_apply]
/-- Composition of `bKernelPhase` adds step sizes. -/
theorem bKernelPhase_comp (U₀ : EuclideanSpace ℝ (Fin d) → ℝ) (s t : ℝ) :
    bKernelPhase U₀ t ∘ₖ bKernelPhase U₀ s = bKernelPhase U₀ (s + t) := by
  ext p : 1
  rw [Kernel.comp_apply, bKernelPhase_apply, Measure.dirac_bind (bKernelPhase U₀ t).measurable,
    bKernelPhase_apply, bKernelPhase_apply, bStep_add]
/-- Action of `markovStepOp (bKernelPhase U₀ t)` on any function `f`. -/
theorem markovStepOp_bKernelPhase (U₀ : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)
    (f : PhaseSpace d → ℝ) (p : PhaseSpace d) :
    markovStepOp (bKernelPhase U₀ t) f p = f (bStep U₀ t p) := by
  rw [markovStepOp_apply, bKernelPhase_apply, integral_dirac]

/-- Regime-indexed `B`-step map `((x, v), i) ↦ ((x, v - t • ∇U_i(x)), i)` on `RegimeState d m`. -/
def bSwitchMap (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) (z : RegimeState d m) :
    RegimeState d m := (bStep (U z.2) t z.1, z.2)
/-- Definitional unfolding of `bSwitchMap`. -/
theorem bSwitchMap_def (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) (z : RegimeState d m) :
    bSwitchMap U t z = (bStep (U z.2) t z.1, z.2) := rfl
/-- Pointwise evaluation of `bSwitchMap`. -/
@[simp, grind =] theorem bSwitchMap_apply (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)
    (p : PhaseSpace d) (i : Fin m) : bSwitchMap U t (p, i) = (bStep (U i) t p, i) := rfl
/-- `bSwitchMap U t` is measurable for every potential family `U`. -/
@[fun_prop] theorem measurable_bSwitchMap (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) :
    Measurable (bSwitchMap U t) :=
  (measurable_regimeState_iff _).mpr fun i ↦ (measurable_bStep (U i) t).prodMk measurable_const
/-- Zero-step identity for `bSwitchMap`. -/
@[simp] theorem bSwitchMap_zero (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (z : RegimeState d m) :
    bSwitchMap U 0 z = z := by rcases z with ⟨p, i⟩; simp [bSwitchMap_apply]
/-- Additivity of `bSwitchMap` in the step size. -/
theorem bSwitchMap_add (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (s t : ℝ)
    (z : RegimeState d m) :
    bSwitchMap U (s + t) z = bSwitchMap U t (bSwitchMap U s z) := by
  rcases z with ⟨p, i⟩; simp [bSwitchMap_apply, bStep_add]

/-- Deterministic Markov kernel on `RegimeState d m` for the `B`-step. -/
def bKernel (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) :
    Kernel (RegimeState d m) (RegimeState d m) :=
  Kernel.deterministic (bSwitchMap U t) (measurable_bSwitchMap U t)
/-- Definitional unfolding of `bKernel`. -/
theorem bKernel_def (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) :
    bKernel U t = Kernel.deterministic (bSwitchMap U t) (measurable_bSwitchMap U t) := rfl
/-- Evaluation of `bKernel` as a Dirac measure. -/
@[simp] theorem bKernel_apply (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)
    (z : RegimeState d m) : bKernel U t z = Measure.dirac (bSwitchMap U t z) :=
  Kernel.deterministic_apply (measurable_bSwitchMap U t) z
/-- `bKernel U t` is a Markov kernel. -/
instance instIsMarkovKernelBKernel (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) :
    IsMarkovKernel (bKernel U t) := by rw [bKernel_def]; infer_instance
/-- Zero-step identity for `bKernel`. -/
@[simp] theorem bKernel_zero (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) :
    bKernel U 0 = Kernel.id := by ext z : 1; simp [Kernel.id_apply]
/-- Composition of `bKernel` adds step sizes. -/
theorem bKernel_comp (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (s t : ℝ) :
    bKernel U t ∘ₖ bKernel U s = bKernel U (s + t) := by
  ext z : 1
  rw [Kernel.comp_apply, bKernel_apply, Measure.dirac_bind (bKernel U t).measurable,
    bKernel_apply, bKernel_apply, bSwitchMap_add]
/-- Action of `markovStepOp (bKernel U t)` on any function `f`. -/
theorem markovStepOp_bKernel (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)
    (f : RegimeState d m → ℝ) (z : RegimeState d m) :
    markovStepOp (bKernel U t) f z = f (bSwitchMap U t z) := by
  rw [markovStepOp_apply, bKernel_apply, integral_dirac]
/-- Observables depending only on position and regime are fixed by `bKernel`. -/
theorem markovStepOp_bKernel_const_v (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)
    (g : EuclideanSpace ℝ (Fin d) → Fin m → ℝ) (z : RegimeState d m) :
    markovStepOp (bKernel U t) (fun z' ↦ g z'.1.1 z'.2) z = g z.1.1 z.2 := by
  rw [markovStepOp_bKernel, bSwitchMap_def, bStep_def]

end BStep

/-! ### 2. Exact Velocity-Position Refreshment Subflow (`E`-step) -/

section EStep
variable {d m : ℕ}

/-- Piecewise-constant velocity after `i` Poisson refreshments:
`ζ_i = cos^i(φ) v + sin(φ) ∑_{j < i} cos^{i - (j + 1)}(φ) Z_j`. -/
def jumpVel (φ : ℝ) {n : ℕ} (v : EuclideanSpace ℝ (Fin d))
    (Z : Fin n → EuclideanSpace ℝ (Fin d)) (i : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (Real.cos φ) ^ i • v + Real.sin φ •
    ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < i), (Real.cos φ) ^ (i - (j.1 + 1)) • Z j
/-- Definitional unfolding of `jumpVel`. -/
theorem jumpVel_def (φ : ℝ) {n : ℕ} (v : EuclideanSpace ℝ (Fin d))
    (Z : Fin n → EuclideanSpace ℝ (Fin d)) (i : ℕ) :
    jumpVel φ v Z i = (Real.cos φ) ^ i • v + Real.sin φ •
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < i),
        (Real.cos φ) ^ (i - (j.1 + 1)) • Z j := rfl
/-- Initial velocity before any jump is `v`. -/
@[simp] theorem jumpVel_zero (φ : ℝ) {n : ℕ} (v : EuclideanSpace ℝ (Fin d))
    (Z : Fin n → EuclideanSpace ℝ (Fin d)) : jumpVel φ v Z 0 = v := by simp [jumpVel_def]

/-- Exact jump-sum update of the `E`-step conditioned on `n` jumps at sorted times `τ`. -/
def eJumpStep (φ t : ℝ) {n : ℕ} (τ : Fin n → ℝ) (p : PhaseSpace d)
    (Z : Fin n → EuclideanSpace ℝ (Fin d)) : PhaseSpace d :=
  (p.1 + coeffA φ t τ • p.2 + Real.sin φ • ∑ j : Fin n, aCoeff φ t τ (j.1 + 1) • Z j,
    coeffB φ n • p.2 + Real.sin φ • ∑ j : Fin n, (Real.cos φ) ^ (n - (j.1 + 1)) • Z j)
/-- Definitional unfolding of `eJumpStep`. -/
theorem eJumpStep_def (φ t : ℝ) {n : ℕ} (τ : Fin n → ℝ) (p : PhaseSpace d)
    (Z : Fin n → EuclideanSpace ℝ (Fin d)) :
    eJumpStep φ t τ p Z =
      (p.1 + coeffA φ t τ • p.2 + Real.sin φ • ∑ j : Fin n, aCoeff φ t τ (j.1 + 1) • Z j,
        coeffB φ n • p.2 + Real.sin φ • ∑ j : Fin n, (Real.cos φ) ^ (n - (j.1 + 1)) • Z j) := rfl

/-- `eJumpStep` equals the direct inter-jump integration of `jumpVel`. -/
theorem eJumpStep_eq_sum_jumpVel (φ t : ℝ) {n : ℕ} (τ : Fin n → ℝ) (p : PhaseSpace d)
    (Z : Fin n → EuclideanSpace ℝ (Fin d)) :
    eJumpStep φ t τ p Z =
      (p.1 + ∑ i ∈ Finset.range (n + 1), jumpSpacing n t τ i • jumpVel φ p.2 Z i,
        jumpVel φ p.2 Z n) := by
  apply Prod.ext
  · simp only [eJumpStep_def, jumpVel_def, smul_add, Finset.sum_add_distrib, coeffA_def]
    have hv : ∑ i ∈ Finset.range (n + 1), jumpSpacing n t τ i • (Real.cos φ) ^ i • p.2 =
        (∑ i ∈ Finset.range (n + 1), (Real.cos φ) ^ i * jumpSpacing n t τ i) • p.2 := by
      rw [Finset.sum_smul]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul, mul_comm]
    have hz : ∑ i ∈ Finset.range (n + 1), jumpSpacing n t τ i • Real.sin φ •
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < i),
          (Real.cos φ) ^ (i - (j.1 + 1)) • Z j =
        Real.sin φ • ∑ j : Fin n, aCoeff φ t τ (j.1 + 1) • Z j := by
      simp_rw [smul_sum, smul_smul]
      have hswap : (∑ i ∈ Finset.range (n + 1),
          ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < i),
            (jumpSpacing n t τ i * (Real.sin φ * (Real.cos φ) ^ (i - (j.1 + 1)))) • Z j) =
          ∑ i ∈ Finset.range (n + 1), ∑ j : Fin n, if j.1 < i then
            (jumpSpacing n t τ i * (Real.sin φ * (Real.cos φ) ^ (i - (j.1 + 1)))) • Z j else 0 :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_filter _ _
      rw [hswap, Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [aCoeff_def, Finset.mul_sum, Finset.sum_smul]
      have hfilt : (∑ i ∈ Finset.range (n + 1), if j.1 < i then
          (jumpSpacing n t τ i * (Real.sin φ * (Real.cos φ) ^ (i - (j.1 + 1)))) • Z j else 0) =
          ∑ i ∈ Finset.Icc (j.1 + 1) n,
            (jumpSpacing n t τ i * (Real.sin φ * (Real.cos φ) ^ (i - (j.1 + 1)))) • Z j := by
        rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
      rw [hfilt]; exact Finset.sum_congr rfl fun i _ ↦ by congr 1; ring
    rw [hv, hz, add_assoc]
  · simp only [eJumpStep_def, jumpVel_def, coeffB_def]; congr 2; ext j; simp

/-- Joint measurability of `eJumpStep` in `(τ, p, Z)`. -/
@[fun_prop] theorem measurable_eJumpStep (φ t : ℝ) (n : ℕ) :
    Measurable (fun q : (Fin n → ℝ) × PhaseSpace d × (Fin n → EuclideanSpace ℝ (Fin d)) ↦
      eJumpStep (d := d) φ t q.1 q.2.1 q.2.2) := by
  have hp1 : Measurable (fun q : (Fin n → ℝ) × PhaseSpace d ×
      (Fin n → EuclideanSpace ℝ (Fin d)) ↦ q.2.1.1) := by fun_prop
  have hp2 : Measurable (fun q : (Fin n → ℝ) × PhaseSpace d ×
      (Fin n → EuclideanSpace ℝ (Fin d)) ↦ q.2.1.2) := by fun_prop
  refine Measurable.prodMk
    ((hp1.add (((measurable_coeffA φ t n).comp measurable_fst).smul hp2)).add
      ((Finset.measurable_sum _ fun j _ ↦ ((measurable_aCoeff φ t n (j.1 + 1)).comp
        measurable_fst).smul ((measurable_pi_apply j).comp
          (measurable_snd.comp measurable_snd))).const_smul (Real.sin φ)))
    ((hp2.const_smul (coeffB φ n)).add ((Finset.measurable_sum _ fun j _ ↦
      ((measurable_pi_apply j).comp (measurable_snd.comp measurable_snd)).const_smul
        ((Real.cos φ) ^ (n - (j.1 + 1)))).const_smul (Real.sin φ)))

/-- Cholesky representation of the `E`-step update driven by two independent standard Gaussians
`ξ = (ξ₁, ξ₂) : PhaseSpace d`. -/
def eCholeskyStep (φ t : ℝ) {n : ℕ} (τ : Fin n → ℝ) (p ξ : PhaseSpace d) : PhaseSpace d :=
  (p.1 + coeffA φ t τ • p.2 + Real.sin φ • ((sigmaXV φ t τ / Real.sqrt (sigmaVV φ n)) • ξ.1 +
      Real.sqrt (sigmaXX φ t τ - (sigmaXV φ t τ) ^ 2 / sigmaVV φ n) • ξ.2),
    coeffB φ n • p.2 + Real.sqrt (1 - (Real.cos φ) ^ (2 * n)) • ξ.1)
/-- Definitional unfolding of `eCholeskyStep`. -/
theorem eCholeskyStep_def (φ t : ℝ) {n : ℕ} (τ : Fin n → ℝ) (p ξ : PhaseSpace d) :
    eCholeskyStep φ t τ p ξ =
      (p.1 + coeffA φ t τ • p.2 + Real.sin φ • ((sigmaXV φ t τ / Real.sqrt (sigmaVV φ n)) • ξ.1 +
          Real.sqrt (sigmaXX φ t τ - (sigmaXV φ t τ) ^ 2 / sigmaVV φ n) • ξ.2),
        coeffB φ n • p.2 + Real.sqrt (1 - (Real.cos φ) ^ (2 * n)) • ξ.1) := rfl
/-- For `n = 0`, `eCholeskyStep` reduces to deterministic free flight `(x + t v, v)`. -/
@[simp] theorem eCholeskyStep_zero (φ t : ℝ) (τ : Fin 0 → ℝ) (p ξ : PhaseSpace d) :
    eCholeskyStep φ t τ p ξ = (p.1 + t • p.2, p.2) := by
  have hA : coeffA φ t τ = t := by simp [coeffA_def, jumpSpacing_def]
  simp [eCholeskyStep_def, hA, sigmaVV_zero, sigmaXX_zero, sigmaXV_zero, coeffB_def]
/-- When `sin(φ) = 0`, `eCholeskyStep` is deterministic. -/
theorem eCholeskyStep_of_sin_eq_zero {φ : ℝ} (hsin : Real.sin φ = 0) (t : ℝ) {n : ℕ}
    (τ : Fin n → ℝ) (p ξ : PhaseSpace d) :
    eCholeskyStep φ t τ p ξ = (p.1 + coeffA φ t τ • p.2, coeffB φ n • p.2) := by
  have hcos2n : (Real.cos φ) ^ (2 * n) = 1 := by
    rw [pow_mul, show (Real.cos φ) ^ 2 = 1 by nlinarith [Real.sin_sq_add_cos_sq φ], one_pow]
  simp [eCholeskyStep_def, hsin, hcos2n]

/-- Joint measurability of `eCholeskyStep` in `(τ, p, ξ)`. -/
@[fun_prop] theorem measurable_eCholeskyStep (φ t : ℝ) (n : ℕ) :
    Measurable (fun q : (Fin n → ℝ) × PhaseSpace d × PhaseSpace d ↦
      eCholeskyStep (d := d) φ t q.1 q.2.1 q.2.2) := by
  have hA : Measurable fun q : (Fin n → ℝ) × PhaseSpace d × PhaseSpace d ↦ coeffA φ t q.1 :=
    (measurable_coeffA φ t n).comp measurable_fst
  have hxx : Measurable fun q : (Fin n → ℝ) × PhaseSpace d × PhaseSpace d ↦ sigmaXX φ t q.1 :=
    (measurable_sigmaXX φ t n).comp measurable_fst
  have hxv : Measurable fun q : (Fin n → ℝ) × PhaseSpace d × PhaseSpace d ↦ sigmaXV φ t q.1 :=
    (measurable_sigmaXV φ t n).comp measurable_fst
  have hsxx : Measurable fun q : (Fin n → ℝ) × PhaseSpace d × PhaseSpace d ↦
      Real.sqrt (sigmaXX φ t q.1 - (sigmaXV φ t q.1) ^ 2 / sigmaVV φ n) :=
    Real.continuous_sqrt.measurable.comp (hxx.sub ((hxv.pow_const 2).div_const _))
  exact Measurable.prodMk
    ((measurable_fst.comp (measurable_fst.comp measurable_snd) |>.add
      (hA.smul (measurable_snd.comp (measurable_fst.comp measurable_snd)))).add
      ((((hxv.div_const _).smul (measurable_fst.comp (measurable_snd.comp measurable_snd))).add
        (hsxx.smul (measurable_snd.comp (measurable_snd.comp measurable_snd)))).const_smul
          (Real.sin φ)))
    (((measurable_snd.comp (measurable_fst.comp measurable_snd)).const_smul (coeffB φ n)).add
      ((measurable_fst.comp (measurable_snd.comp measurable_snd)).const_smul
        (Real.sqrt (1 - (Real.cos φ) ^ (2 * n)))))

/-- Product standard Gaussian measure on `Fin n → EuclideanSpace ℝ (Fin d)`. -/
def eJumpNoiseMeasure (d n : ℕ) : Measure (Fin n → EuclideanSpace ℝ (Fin d)) :=
  Measure.pi fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ (Fin d))
/-- `eJumpNoiseMeasure d n` is a probability measure. -/
instance instIsProbabilityMeasureEJumpNoiseMeasure (d n : ℕ) :
    IsProbabilityMeasure (eJumpNoiseMeasure d n) := by rw [eJumpNoiseMeasure]; infer_instance
/-- Product standard Gaussian measure on `PhaseSpace d` for the Cholesky noise `(ξ₁, ξ₂)`. -/
def eCholeskyNoiseMeasure (d : ℕ) : Measure (PhaseSpace d) :=
  (stdGaussian (EuclideanSpace ℝ (Fin d))).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))
/-- Definitional unfolding of `eCholeskyNoiseMeasure`. -/
theorem eCholeskyNoiseMeasure_def (d : ℕ) : eCholeskyNoiseMeasure d =
    (stdGaussian (EuclideanSpace ℝ (Fin d))).prod (stdGaussian (EuclideanSpace ℝ (Fin d))) := rfl
/-- `eCholeskyNoiseMeasure d` is a probability measure. -/
instance instIsProbabilityMeasureECholeskyNoiseMeasure (d : ℕ) :
    IsProbabilityMeasure (eCholeskyNoiseMeasure d) := by rw [eCholeskyNoiseMeasure]; infer_instance

/-- Conditional `E`-step kernel in the jump-sum representation, for fixed jump count `n` and
jump times `τ : Fin n → ℝ`. -/
def eJumpCondKernel (φ t : ℝ) {n : ℕ} (τ : Fin n → ℝ) : Kernel (PhaseSpace d) (PhaseSpace d) where
  toFun p := (eJumpNoiseMeasure d n).map (fun Z ↦ eJumpStep φ t τ p Z)
  measurable' := by
    rw [Measure.measurable_measure]; intro s hs
    let F : PhaseSpace d × (Fin n → EuclideanSpace ℝ (Fin d)) → PhaseSpace d :=
      fun q ↦ eJumpStep (d := d) φ t τ q.1 q.2
    have hF : Measurable F :=
      (measurable_eJumpStep (d := d) φ t n).comp (measurable_const.prodMk measurable_id)
    have hfun : (fun p : PhaseSpace d ↦
        ((eJumpNoiseMeasure d n).map (fun Z ↦ eJumpStep φ t τ p Z)) s) =
        fun p : PhaseSpace d ↦ (eJumpNoiseMeasure d n) (Prod.mk p ⁻¹' (F ⁻¹' s)) := by
      ext p; exact Measure.map_apply (hF.comp measurable_prodMk_left) hs
    rw [hfun]; exact measurable_measure_prodMk_left (hs.preimage hF)
/-- Pointwise evaluation of `eJumpCondKernel`. -/
theorem eJumpCondKernel_apply (φ t : ℝ) {n : ℕ} (τ : Fin n → ℝ) (p : PhaseSpace d) :
    eJumpCondKernel (d := d) φ t τ p =
      (eJumpNoiseMeasure d n).map (fun Z ↦ eJumpStep φ t τ p Z) := rfl
/-- `eJumpCondKernel` is a Markov kernel. -/
instance instIsMarkovKernelEJumpCondKernel (φ t : ℝ) {n : ℕ} (τ : Fin n → ℝ) :
    IsMarkovKernel (eJumpCondKernel (d := d) φ t τ) := by
  refine ⟨fun p ↦ ⟨?_⟩⟩
  rw [eJumpCondKernel_apply, Measure.map_apply _ MeasurableSet.univ, Set.preimage_univ,
    measure_univ]
  exact (measurable_eJumpStep (d := d) φ t n).comp
    (measurable_const.prodMk (measurable_const.prodMk measurable_id))

/-- Conditional `E`-step kernel in the Cholesky representation, for fixed jump count `n` and
jump times `τ : Fin n → ℝ`. -/
def eCholeskyCondKernel (φ t : ℝ) {n : ℕ} (τ : Fin n → ℝ) :
    Kernel (PhaseSpace d) (PhaseSpace d) where
  toFun p := (eCholeskyNoiseMeasure d).map (fun ξ ↦ eCholeskyStep φ t τ p ξ)
  measurable' := by
    rw [Measure.measurable_measure]; intro s hs
    let F : PhaseSpace d × PhaseSpace d → PhaseSpace d :=
      fun q ↦ eCholeskyStep (d := d) φ t τ q.1 q.2
    have hF : Measurable F :=
      (measurable_eCholeskyStep (d := d) φ t n).comp (measurable_const.prodMk measurable_id)
    have hfun : (fun p : PhaseSpace d ↦
        ((eCholeskyNoiseMeasure d).map (fun ξ ↦ eCholeskyStep φ t τ p ξ)) s) =
        fun p : PhaseSpace d ↦ (eCholeskyNoiseMeasure d) (Prod.mk p ⁻¹' (F ⁻¹' s)) := by
      ext p; exact Measure.map_apply (hF.comp measurable_prodMk_left) hs
    rw [hfun]; exact measurable_measure_prodMk_left (hs.preimage hF)
/-- Pointwise evaluation of `eCholeskyCondKernel`. -/
theorem eCholeskyCondKernel_apply (φ t : ℝ) {n : ℕ} (τ : Fin n → ℝ) (p : PhaseSpace d) :
    eCholeskyCondKernel (d := d) φ t τ p =
      (eCholeskyNoiseMeasure d).map (fun ξ ↦ eCholeskyStep φ t τ p ξ) := rfl
/-- `eCholeskyCondKernel` is a Markov kernel. -/
instance instIsMarkovKernelECholeskyCondKernel (φ t : ℝ) {n : ℕ} (τ : Fin n → ℝ) :
    IsMarkovKernel (eCholeskyCondKernel (d := d) φ t τ) := by
  refine ⟨fun p ↦ ⟨?_⟩⟩
  rw [eCholeskyCondKernel_apply, Measure.map_apply _ MeasurableSet.univ, Set.preimage_univ,
    measure_univ]
  exact (measurable_eCholeskyStep (d := d) φ t n).comp
    (measurable_const.prodMk (measurable_const.prodMk measurable_id))
/-- At `n = 0`, `eCholeskyCondKernel` is the Dirac mass at `(p.1 + t • p.2, p.2)`. -/
@[simp] theorem eCholeskyCondKernel_zero (φ t : ℝ) (τ : Fin 0 → ℝ) (p : PhaseSpace d) :
    eCholeskyCondKernel (d := d) φ t τ p = Measure.dirac (p.1 + t • p.2, p.2) := by
  rw [eCholeskyCondKernel_apply]; simp [eCholeskyStep_zero]
/-- When `sin(φ) = 0`, `eCholeskyCondKernel` collapses to a Dirac mass. -/
theorem eCholeskyCondKernel_of_sin_eq_zero {φ : ℝ} (hsin : Real.sin φ = 0) (t : ℝ) {n : ℕ}
    (τ : Fin n → ℝ) (p : PhaseSpace d) :
    eCholeskyCondKernel (d := d) φ t τ p =
      Measure.dirac (p.1 + coeffA φ t τ • p.2, coeffB φ n • p.2) := by
  rw [eCholeskyCondKernel_apply]; simp [eCholeskyStep_of_sin_eq_zero hsin]

private lemma cholesky_xx_sq {φ : ℝ} (hsin0 : Real.sin φ ≠ 0) (t : ℝ) {n : ℕ} (_hn : n ≠ 0)
    (τ : Fin n → ℝ) :
    (Real.sin φ * (sigmaXV φ t τ / Real.sqrt (sigmaVV φ n))) ^ 2 +
        (Real.sin φ * Real.sqrt (sigmaXX φ t τ - (sigmaXV φ t τ) ^ 2 / sigmaVV φ n)) ^ 2 =
      (Real.sin φ) ^ 2 * sigmaXX φ t τ := by
  have hvv : 0 < sigmaVV φ n := lt_of_lt_of_le zero_lt_one (one_le_sigmaVV hsin0 n)
  have hschur : 0 ≤ sigmaXX φ t τ - (sigmaXV φ t τ) ^ 2 / sigmaVV φ n := by
    rw [sub_nonneg, div_le_iff₀ hvv]; exact sigmaXV_sq_le_sigmaXX_mul_sigmaVV hsin0 t τ
  calc _ = (Real.sin φ) ^ 2 * ((sigmaXV φ t τ) ^ 2 / (Real.sqrt (sigmaVV φ n)) ^ 2 +
          (Real.sqrt (sigmaXX φ t τ - (sigmaXV φ t τ) ^ 2 / sigmaVV φ n)) ^ 2) := by ring
    _ = (Real.sin φ) ^ 2 * sigmaXX φ t τ := by
        rw [Real.sq_sqrt hvv.le, Real.sq_sqrt hschur]; ring

private lemma cholesky_xv_prod {φ : ℝ} (hsin : 0 ≤ Real.sin φ) (hsin0 : Real.sin φ ≠ 0) (t : ℝ)
    {n : ℕ} (hn : n ≠ 0) (τ : Fin n → ℝ) :
    (Real.sin φ * (sigmaXV φ t τ / Real.sqrt (sigmaVV φ n))) *
        Real.sqrt (1 - (Real.cos φ) ^ (2 * n)) =
      (Real.sin φ) ^ 2 * sigmaXV φ t τ := by
  have hvv : 0 < sigmaVV φ n := lt_of_lt_of_le zero_lt_one (one_le_sigmaVV hsin0 n)
  have hcos_id : 1 - (Real.cos φ) ^ (2 * n) = (Real.sin φ) ^ 2 * sigmaVV φ n := by
    rw [sigmaVV_def, ite_eq_right hn, mul_div_cancel₀ _ (pow_ne_zero 2 hsin0)]
  have hsv : Real.sqrt (sigmaVV φ n) ≠ 0 := (Real.sqrt_pos.mpr hvv).ne'
  rw [hcos_id, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hsin]
  field_simp [hsv]

/-- **Distributional equivalence of the Cholesky and jump-sum representations of the `E`-step**
for `0 ≤ sin(φ)` (in particular for `φ ∈ (0, π/2]`). -/
theorem eCholeskyCondKernel_eq_eJumpCondKernel {φ : ℝ} (hsin : 0 ≤ Real.sin φ)
    (t : ℝ) {n : ℕ} (τ : Fin n → ℝ) :
    eCholeskyCondKernel (d := d) φ t τ = eJumpCondKernel (d := d) φ t τ := by
  ext p : 1
  refine Measure.ext_of_charFunDual (funext fun Λ ↦ ?_)
  let E := EuclideanSpace ℝ (Fin d)
  let mVec : PhaseSpace d := (p.1 + coeffA φ t τ • p.2, coeffB φ n • p.2)
  let inlE := ContinuousLinearMap.inl ℝ E E
  let inrE := ContinuousLinearMap.inr ℝ E E
  let L1 : StrongDual ℝ E := Λ.comp inlE
  let L2 : StrongDual ℝ E := Λ.comp inrE
  let c11 : ℝ := Real.sin φ * (sigmaXV φ t τ / Real.sqrt (sigmaVV φ n))
  let c12 : ℝ := Real.sin φ * Real.sqrt (sigmaXX φ t τ - (sigmaXV φ t τ) ^ 2 / sigmaVV φ n)
  let c21 : ℝ := Real.sqrt (1 - (Real.cos φ) ^ (2 * n))
  let Lchol : PhaseSpace d →L[ℝ] PhaseSpace d :=
    inlE.comp (c11 • ContinuousLinearMap.fst ℝ E E + c12 • ContinuousLinearMap.snd ℝ E E) +
      inrE.comp (c21 • ContinuousLinearMap.fst ℝ E E)
  let Ljump : (Fin n → E) →L[ℝ] PhaseSpace d :=
    ∑ j : Fin n,
      (inlE.comp ((Real.sin φ * aCoeff φ t τ (j.1 + 1)) • ContinuousLinearMap.proj j) +
        inrE.comp ((Real.sin φ * (Real.cos φ) ^ (n - (j.1 + 1))) • ContinuousLinearMap.proj j))
  have hchol_eq : (fun ξ : PhaseSpace d ↦ eCholeskyStep φ t τ p ξ) =
      (fun y : PhaseSpace d ↦ mVec + y) ∘ Lchol := by
    funext ξ; apply Prod.ext <;>
      simp [eCholeskyStep_def, mVec, Lchol, inlE, inrE, c11, c12, c21, smul_smul, smul_add,
        add_assoc]
  have hjump_eq : (fun Z : Fin n → E ↦ eJumpStep φ t τ p Z) =
      (fun y : PhaseSpace d ↦ mVec + y) ∘ Ljump := by
    funext Z; apply Prod.ext
    · simp only [Function.comp_apply, eJumpStep_def, mVec, Ljump, sum_apply, add_apply,
        ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
        ContinuousLinearMap.proj_apply, inlE, inrE, ContinuousLinearMap.inl_apply,
        ContinuousLinearMap.inr_apply, Prod.fst_add, Prod.fst_sum, add_zero, smul_sum, smul_smul,
        add_assoc]
    · simp only [Function.comp_apply, eJumpStep_def, mVec, Ljump, sum_apply, add_apply,
        ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
        ContinuousLinearMap.proj_apply, inlE, inrE, ContinuousLinearMap.inl_apply,
        ContinuousLinearMap.inr_apply, Prod.snd_add, Prod.snd_sum, zero_add, smul_sum, smul_smul]
  rw [eCholeskyCondKernel_apply, hchol_eq, ← Measure.map_map (by fun_prop) (by fun_prop),
    charFunDual_map_const_add, eCholeskyNoiseMeasure, charFunDual_map Lchol Λ, charFunDual_prod]
  rw [eJumpCondKernel_apply, hjump_eq, ← Measure.map_map (by fun_prop) (by fun_prop),
    charFunDual_map_const_add, eJumpNoiseMeasure, charFunDual_map Ljump Λ, charFunDual_pi]
  have h00 : Λ ((0 : E), (0 : E)) = 0 := map_zero Λ
  have hLchol_inl : (Λ.comp Lchol).comp inlE = c11 • L1 + c21 • L2 := by
    ext w; simp [Lchol, L1, L2, inlE, inrE, h00]
  have hLchol_inr : (Λ.comp Lchol).comp inrE = c12 • L1 := by
    ext w; simp [Lchol, L1, inlE, inrE, h00]
  have hLjump_single (j : Fin n) :
      (Λ.comp Ljump).comp (ContinuousLinearMap.single ℝ (fun _ : Fin n ↦ E) j) =
        (Real.sin φ * aCoeff φ t τ (j.1 + 1)) • L1 +
          (Real.sin φ * (Real.cos φ) ^ (n - (j.1 + 1))) • L2 := by
    ext w
    simp only [ContinuousLinearMap.comp_apply, Ljump, sum_apply, add_apply, smul_apply,
      ContinuousLinearMap.proj_apply, ContinuousLinearMap.single_apply, map_sum, map_add,
      map_smul, L1, L2, inlE, inrE]
    rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [Pi.single_eq_of_ne hkj, h00])
      (fun hj ↦ absurd (Finset.mem_univ j) hj)]
    simp
  rw [hLchol_inl, hLchol_inr, charFunDual_stdGaussian, charFunDual_stdGaussian, ← Complex.exp_add]
  have hprod : ∏ i : Fin n, charFunDual (stdGaussian E)
      ((Λ.comp Ljump).comp (ContinuousLinearMap.single ℝ (fun _ : Fin n ↦ E) i)) =
      ∏ j : Fin n, Complex.exp (-‖(Real.sin φ * aCoeff φ t τ (j.1 + 1)) • L1 +
        (Real.sin φ * (Real.cos φ) ^ (n - (j.1 + 1))) • L2‖ ^ 2 / 2) :=
    Finset.prod_congr rfl fun j _ ↦ by rw [hLjump_single j, charFunDual_stdGaussian]
  rw [hprod, ← Complex.exp_sum]; congr 1; congr 1
  let u1 : E := (InnerProductSpace.toDual ℝ E).symm L1
  let u2 : E := (InnerProductSpace.toDual ℝ E).symm L2
  have hnorm_lin (a b : ℝ) : ‖a • L1 + b • L2‖ ^ 2 =
      a ^ 2 * ‖u1‖ ^ 2 + 2 * a * b * ⟪u1, u2⟫_ℝ + b ^ 2 * ‖u2‖ ^ 2 := by
    have hmap : ‖a • L1 + b • L2‖ = ‖a • u1 + b • u2‖ := by
      rw [← (InnerProductSpace.toDual ℝ E).symm.norm_map, map_add, map_smul, map_smul]
    rw [hmap, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]; ring
  have hquad_lhs : ‖c11 • L1 + c21 • L2‖ ^ 2 + ‖c12 • L1‖ ^ 2 =
      (c11 ^ 2 + c12 ^ 2) * ‖u1‖ ^ 2 + (2 * (c11 * c21)) * ⟪u1, u2⟫_ℝ + c21 ^ 2 * ‖u2‖ ^ 2 := by
    have h1 := hnorm_lin c12 0
    simp only [zero_smul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero] at h1
    rw [hnorm_lin c11 c21, h1]; ring
  have hquad_rhs : ∑ j : Fin n, ‖(Real.sin φ * aCoeff φ t τ (j.1 + 1)) • L1 +
        (Real.sin φ * (Real.cos φ) ^ (n - (j.1 + 1))) • L2‖ ^ 2 =
      (∑ j : Fin n, (Real.sin φ * aCoeff φ t τ (j.1 + 1)) ^ 2) * ‖u1‖ ^ 2 +
        (2 * ∑ j : Fin n, (Real.sin φ * aCoeff φ t τ (j.1 + 1)) *
          (Real.sin φ * (Real.cos φ) ^ (n - (j.1 + 1)))) * ⟪u1, u2⟫_ℝ +
        (∑ j : Fin n, (Real.sin φ * (Real.cos φ) ^ (n - (j.1 + 1))) ^ 2) * ‖u2‖ ^ 2 := by
    simp_rw [hnorm_lin]; simp only [Finset.sum_add_distrib, ← Finset.sum_mul]
    congr 2; rw [Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
  suffices hreal : (‖c11 • L1 + c21 • L2‖ ^ 2 + ‖c12 • L1‖ ^ 2) =
      ∑ j : Fin n, ‖(Real.sin φ * aCoeff φ t τ (j.1 + 1)) • L1 +
        (Real.sin φ * (Real.cos φ) ^ (n - (j.1 + 1))) • L2‖ ^ 2 by
    exact_mod_cast (by rw [← Finset.sum_div, Finset.sum_neg_distrib, ← hreal]; ring :
      -‖c11 • L1 + c21 • L2‖ ^ 2 / 2 + -‖c12 • L1‖ ^ 2 / 2 =
        ∑ j : Fin n, -‖(Real.sin φ * aCoeff φ t τ (j.1 + 1)) • L1 +
          (Real.sin φ * (Real.cos φ) ^ (n - (j.1 + 1))) • L2‖ ^ 2 / 2)
  rw [hquad_lhs, hquad_rhs]
  by_cases hn : n = 0
  · subst hn; simp [c11, c12, c21, sigmaXX_zero, sigmaXV_zero]
  · by_cases hsin0 : Real.sin φ = 0
    · have hcos2n : (Real.cos φ) ^ (2 * n) = 1 := by
        rw [pow_mul, show (Real.cos φ) ^ 2 = 1 by nlinarith [Real.sin_sq_add_cos_sq φ], one_pow]
      simp [c11, c12, c21, hsin0, hcos2n]
    · have hcos_id : 1 - (Real.cos φ) ^ (2 * n) = (Real.sin φ) ^ 2 * sigmaVV φ n := by
        rw [sigmaVV_def, ite_eq_right hn, mul_div_cancel₀ _ (pow_ne_zero 2 hsin0)]
      have hc11_sq : c11 ^ 2 + c12 ^ 2 =
          ∑ j : Fin n, (Real.sin φ * aCoeff φ t τ (j.1 + 1)) ^ 2 := by
        rw [cholesky_xx_sq hsin0 t hn τ, sigmaXX_def, ite_eq_right hn,
          ← Fin.sum_univ_eq_sum_range (fun l ↦ (aCoeff φ t τ (l + 1)) ^ 2), Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      have hc12_cross : c11 * c21 = ∑ j : Fin n, (Real.sin φ * aCoeff φ t τ (j.1 + 1)) *
          (Real.sin φ * (Real.cos φ) ^ (n - (j.1 + 1))) := by
        rw [cholesky_xv_prod hsin hsin0 t hn τ, sigmaXV_def, ite_eq_right hn,
          ← Fin.sum_univ_eq_sum_range (fun l ↦ aCoeff φ t τ (l + 1) * (Real.cos φ) ^ (n - (l + 1))),
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      have hc21_sq : c21 ^ 2 = ∑ j : Fin n, (Real.sin φ * (Real.cos φ) ^ (n - (j.1 + 1))) ^ 2 := by
        have hvv_sum : sigmaVV φ n = ∑ j : Fin n, ((Real.cos φ) ^ (n - (j.1 + 1))) ^ 2 := by
          rw [← geom_sum_cos_sq_eq_sigmaVV hsin0 hn,
            ← Finset.sum_range_reflect (fun k ↦ ((Real.cos φ) ^ 2) ^ k) n,
            ← Fin.sum_univ_eq_sum_range (fun l ↦ ((Real.cos φ) ^ 2) ^ (n - 1 - l))]
          exact Finset.sum_congr rfl fun j _ ↦ by
            rw [show n - 1 - j.1 = n - (j.1 + 1) by omega, ← pow_mul, ← pow_mul, mul_comm]
        have hvv_nonneg := sigmaVV_nonneg φ n
        calc c21 ^ 2 = (Real.sin φ) ^ 2 * sigmaVV φ n := by
              dsimp only [c21]; rw [Real.sq_sqrt (by rw [hcos_id]; positivity), hcos_id]
          _ = ∑ j : Fin n, (Real.sin φ * (Real.cos φ) ^ (n - (j.1 + 1))) ^ 2 := by
              rw [hvv_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hc11_sq, hc12_cross, hc21_sq]

/-- Corollary of `eCholeskyCondKernel_eq_eJumpCondKernel` for `φ ∈ (0, π/2]`. -/
theorem eCholeskyCondKernel_eq_eJumpCondKernel_of_Ioc {φ : ℝ} (hφ0 : 0 < φ)
    (hφpi : φ ≤ Real.pi / 2) (t : ℝ) {n : ℕ} (τ : Fin n → ℝ) :
    eCholeskyCondKernel (d := d) φ t τ = eJumpCondKernel (d := d) φ t τ :=
  eCholeskyCondKernel_eq_eJumpCondKernel
    (Real.sin_nonneg_of_nonneg_of_le_pi hφ0.le (by linarith [Real.pi_pos])) t τ

/-- `2d × 2d` Cholesky covariance matrix `(sin²(φ) · [[σ_xx, σ_xv], [σ_xv, σ_vv]]) ⊗ I_d`
associated with the `E`-step conditioned on `(n, τ)`. -/
def eStepCovMatrix (φ t : ℝ) {n : ℕ} (τ : Fin n → ℝ) : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
  Matrix.fromBlocks
    (((Real.sin φ) ^ 2 * sigmaXX φ t τ) • (1 : Matrix (Fin d) (Fin d) ℝ))
    (((Real.sin φ) ^ 2 * sigmaXV φ t τ) • (1 : Matrix (Fin d) (Fin d) ℝ))
    (((Real.sin φ) ^ 2 * sigmaXV φ t τ) • (1 : Matrix (Fin d) (Fin d) ℝ))
    ((1 - (Real.cos φ) ^ (2 * n)) • (1 : Matrix (Fin d) (Fin d) ℝ))

/-- `eCholeskyCondKernel` pushed along `EuclideanSpace.sumEquivProd.symm` is a multivariate
Gaussian with mean `(x + A_n v, B_n v)` and covariance `eStepCovMatrix φ t τ`. -/
theorem map_sumEquivProd_symm_eCholeskyCondKernel {φ : ℝ} (hsin : 0 ≤ Real.sin φ)
    (t : ℝ) {n : ℕ} (τ : Fin n → ℝ) (p : PhaseSpace d) :
    (eCholeskyCondKernel (d := d) φ t τ p).map EuclideanSpace.sumEquivProd.symm =
      multivariateGaussian
        (EuclideanSpace.sumEquivProd.symm (p.1 + coeffA φ t τ • p.2, coeffB φ n • p.2))
        (eStepCovMatrix φ t τ) := by
  let E := EuclideanSpace ℝ (Fin d)
  let L : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ := Matrix.fromBlocks
    ((Real.sin φ * (sigmaXV φ t τ / Real.sqrt (sigmaVV φ n))) • (1 : Matrix (Fin d) (Fin d) ℝ))
    ((Real.sin φ * Real.sqrt (sigmaXX φ t τ - (sigmaXV φ t τ) ^ 2 / sigmaVV φ n)) •
      (1 : Matrix (Fin d) (Fin d) ℝ))
    (Real.sqrt (1 - (Real.cos φ) ^ (2 * n)) • (1 : Matrix (Fin d) (Fin d) ℝ)) 0
  let mVec : EuclideanSpace ℝ (Fin d ⊕ Fin d) :=
    EuclideanSpace.sumEquivProd.symm (p.1 + coeffA φ t τ • p.2, coeffB φ n • p.2)
  have hstd : (eCholeskyNoiseMeasure d).map EuclideanSpace.sumEquivProd.symm =
      stdGaussian (EuclideanSpace ℝ (Fin d ⊕ Fin d)) := by
    refine Measure.ext_of_charFunDual (funext fun Λ ↦ ?_)
    let symmCLM : PhaseSpace d →L[ℝ] EuclideanSpace ℝ (Fin d ⊕ Fin d) :=
      EuclideanSpace.sumEquivProd.symm.toContinuousLinearMap
    change charFunDual ((eCholeskyNoiseMeasure d).map symmCLM) Λ =
      charFunDual (stdGaussian (EuclideanSpace ℝ (Fin d ⊕ Fin d))) Λ
    rw [charFunDual_map symmCLM Λ, eCholeskyNoiseMeasure, charFunDual_prod,
      charFunDual_stdGaussian, charFunDual_stdGaussian, charFunDual_stdGaussian, ← Complex.exp_add]
    congr 1
    let u := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d ⊕ Fin d))).symm Λ
    have hΛ (v : EuclideanSpace ℝ (Fin d ⊕ Fin d)) : Λ v = ⟪u, v⟫ :=
      (InnerProductSpace.toDual_symm_apply (x := v) (y := Λ)).symm
    have heq1 : (InnerProductSpace.toDual ℝ E).symm
        ((Λ.comp symmCLM).comp (.inl ℝ E E)) = (EuclideanSpace.sumEquivProd u).1 := by
      apply ext_inner_right ℝ; intro x
      rw [InnerProductSpace.toDual_symm_apply]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, symmCLM,
        ContinuousLinearEquiv.coe_coe, hΛ]
      rw [PiLp.inner_apply, PiLp.inner_apply]
      simp [Fintype.sum_sum_type, EuclideanSpace.sumEquivProd]
    have heq2 : (InnerProductSpace.toDual ℝ E).symm
        ((Λ.comp symmCLM).comp (.inr ℝ E E)) = (EuclideanSpace.sumEquivProd u).2 := by
      apply ext_inner_right ℝ; intro v
      rw [InnerProductSpace.toDual_symm_apply]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, symmCLM,
        ContinuousLinearEquiv.coe_coe, hΛ]
      rw [PiLp.inner_apply, PiLp.inner_apply]
      simp [Fintype.sum_sum_type, EuclideanSpace.sumEquivProd]
    have hsum_sq : ‖(EuclideanSpace.sumEquivProd u).1‖ ^ 2 +
        ‖(EuclideanSpace.sumEquivProd u).2‖ ^ 2 = ‖u‖ ^ 2 := by
      simp [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type, EuclideanSpace.sumEquivProd]
    have hnorm : ‖(Λ.comp symmCLM).comp (.inl ℝ E E)‖ ^ 2 +
        ‖(Λ.comp symmCLM).comp (.inr ℝ E E)‖ ^ 2 = ‖Λ‖ ^ 2 := by
      rw [← (InnerProductSpace.toDual ℝ E).symm.norm_map,
        ← (InnerProductSpace.toDual ℝ E).symm.norm_map, heq1, heq2, hsum_sq,
        LinearIsometryEquiv.norm_map]
    exact_mod_cast (by linarith :
      -‖(Λ.comp symmCLM).comp (.inl ℝ E E)‖ ^ 2 / 2 +
        -‖(Λ.comp symmCLM).comp (.inr ℝ E E)‖ ^ 2 / 2 = -‖Λ‖ ^ 2 / 2)
  have hmap_chol :
      (eCholeskyCondKernel (d := d) φ t τ p).map EuclideanSpace.sumEquivProd.symm =
        ((eCholeskyNoiseMeasure d).map EuclideanSpace.sumEquivProd.symm).map
          (fun x ↦ L.toEuclideanLin x + mVec) := by
    rw [eCholeskyCondKernel_apply, Measure.map_map (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1; funext ξ; simp only [Function.comp_apply]
    apply EuclideanSpace.sumEquivProd.injective
    rw [EuclideanSpace.sumEquivProd.apply_symm_apply, map_add,
      EuclideanSpace.sumEquivProd.apply_symm_apply]
    apply Prod.ext <;> ext i <;>
      simp [eCholeskyStep_def, L, Matrix.mulVec_eq_sum, Matrix.one_apply,
        EuclideanSpace.sumEquivProd] <;> ring
  rw [hmap_chol, hstd, ← multivariateGaussian_zero_one,
    TauCeti.Probability.map_affine_multivariateGaussian 0 Matrix.PosSemidef.one L mVec]
  simp only [map_zero, zero_add, Matrix.mul_one]
  congr 1
  simp only [L, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    Matrix.transpose_smul, Matrix.transpose_one, Matrix.transpose_zero, Matrix.mul_zero,
    add_zero, Matrix.mul_smul, Matrix.mul_one, smul_smul, smul_zero, ← add_smul, eStepCovMatrix]
  have hcross : Real.sin φ * (sigmaXV φ t τ / Real.sqrt (sigmaVV φ n)) *
        Real.sqrt (1 - (Real.cos φ) ^ (2 * n)) = (Real.sin φ) ^ 2 * sigmaXV φ t τ := by
    by_cases hn : n = 0
    · subst hn; simp [sigmaXV_zero]
    · by_cases hsin0 : Real.sin φ = 0
      · simp [hsin0]
      · exact cholesky_xv_prod hsin hsin0 t hn τ
  have hxx_block : Real.sin φ * (sigmaXV φ t τ / Real.sqrt (sigmaVV φ n)) *
          (Real.sin φ * (sigmaXV φ t τ / Real.sqrt (sigmaVV φ n))) +
        Real.sin φ * Real.sqrt (sigmaXX φ t τ - (sigmaXV φ t τ) ^ 2 / sigmaVV φ n) *
          (Real.sin φ * Real.sqrt (sigmaXX φ t τ - (sigmaXV φ t τ) ^ 2 / sigmaVV φ n)) =
        (Real.sin φ) ^ 2 * sigmaXX φ t τ := by
    by_cases hn : n = 0
    · subst hn; simp [sigmaXX_zero, sigmaXV_zero]
    · by_cases hsin0 : Real.sin φ = 0
      · simp [hsin0]
      · simpa only [sq] using cholesky_xx_sq hsin0 t hn τ
  congr 1
  · rw [hxx_block]
  · rw [mul_comm (Real.sqrt _), hcross]
  · rw [hcross]
  · congr 1
    have hpow : (Real.cos φ) ^ (2 * n) ≤ 1 := by
      rw [pow_mul]; exact pow_le_one₀ (sq_nonneg _) (by nlinarith [Real.sin_sq_add_cos_sq φ])
    exact Real.mul_self_sqrt (sub_nonneg.mpr hpow)

/-- Joint measurability of `eJumpCondKernel` applied to a measurable set. -/
theorem measurable_eJumpCondKernel_apply (φ t : ℝ) (n : ℕ) {s : Set (PhaseSpace d)}
    (hs : MeasurableSet s) :
    Measurable (fun q : (Fin n → ℝ) × PhaseSpace d ↦ eJumpCondKernel (d := d) φ t q.1 q.2 s) := by
  have hF : Measurable (fun r : ((Fin n → ℝ) × PhaseSpace d) ×
      (Fin n → EuclideanSpace ℝ (Fin d)) ↦ eJumpStep (d := d) φ t r.1.1 r.1.2 r.2) :=
    (measurable_eJumpStep (d := d) φ t n).comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hfun : (fun q : (Fin n → ℝ) × PhaseSpace d ↦ eJumpCondKernel (d := d) φ t q.1 q.2 s) =
      fun q ↦ (eJumpNoiseMeasure d n) (Prod.mk q ⁻¹' ((fun r ↦
        eJumpStep (d := d) φ t r.1.1 r.1.2 r.2) ⁻¹' s)) := by
    ext q; rw [eJumpCondKernel_apply]; exact Measure.map_apply (hF.comp measurable_prodMk_left) hs
  rw [hfun]; exact measurable_measure_prodMk_left (hs.preimage hF)
/-- Measurability of `τ ↦ eJumpCondKernel φ t τ p` for fixed `p`. -/
theorem measurable_eJumpCondKernel_curried (φ t : ℝ) (n : ℕ) (p : PhaseSpace d) :
    Measurable (fun τ : Fin n → ℝ ↦ eJumpCondKernel (d := d) φ t τ p) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  simpa only [Function.comp_def, id_eq] using
    (measurable_eJumpCondKernel_apply (d := d) φ t n hs).comp
      (measurable_id.prodMk measurable_const)

/-- Conditional `E`-step kernel given jump count `n`, obtained by integrating `eJumpCondKernel`
against `orderStatMeasure n t`. -/
def eCountCondKernel (φ t : ℝ) (n : ℕ) : Kernel (PhaseSpace d) (PhaseSpace d) where
  toFun p := (orderStatMeasure n t).bind (fun τ ↦ eJumpCondKernel (d := d) φ t τ p)
  measurable' := by
    rw [Measure.measurable_measure]; intro s hs
    have hbind (p : PhaseSpace d) :
        ((orderStatMeasure n t).bind (fun τ ↦ eJumpCondKernel (d := d) φ t τ p)) s =
          ∫⁻ τ, eJumpCondKernel (d := d) φ t τ p s ∂orderStatMeasure n t :=
      Measure.bind_apply hs (measurable_eJumpCondKernel_curried φ t n p).aemeasurable
    simp_rw [hbind]; exact (measurable_eJumpCondKernel_apply φ t n hs).lintegral_prod_left'
/-- Pointwise evaluation of `eCountCondKernel`. -/
theorem eCountCondKernel_apply (φ t : ℝ) (n : ℕ) (p : PhaseSpace d) :
    eCountCondKernel (d := d) φ t n p =
      (orderStatMeasure n t).bind (fun τ ↦ eJumpCondKernel φ t τ p) := rfl
/-- `eCountCondKernel` equals the `orderStatMeasure`-mixture of `eCholeskyCondKernel` when
`0 ≤ sin(φ)`. -/
theorem eCountCondKernel_eq_cholesky {φ : ℝ} (hsin : 0 ≤ Real.sin φ) (t : ℝ) (n : ℕ)
    (p : PhaseSpace d) : eCountCondKernel (d := d) φ t n p =
      (orderStatMeasure n t).bind (fun τ ↦ eCholeskyCondKernel φ t τ p) := by
  rw [eCountCondKernel_apply]; congr 1; funext τ; rw [eCholeskyCondKernel_eq_eJumpCondKernel hsin]
/-- `eCountCondKernel` is a Markov kernel. -/
instance instIsMarkovKernelECountCondKernel (φ t : ℝ) (n : ℕ) :
    IsMarkovKernel (eCountCondKernel (d := d) φ t n) := by
  refine ⟨fun p ↦ ⟨?_⟩⟩
  rw [eCountCondKernel_apply, Measure.bind_apply MeasurableSet.univ
    (measurable_eJumpCondKernel_curried φ t n p).aemeasurable]; simp

/-- Phase-space Markov kernel of the `E`-step over step duration `t`: a Poisson(`(λ t)_+`)
mixture of `eCountCondKernel`. -/
def eKernelPhase (lam φ t : ℝ) : Kernel (PhaseSpace d) (PhaseSpace d) where
  toFun p := (poissonMeasure (lam * t).toNNReal).bind (fun n ↦ eCountCondKernel (d := d) φ t n p)
  measurable' := by
    rw [Measure.measurable_measure]; intro s hs
    have hm : Measurable (fun q : ℕ × PhaseSpace d ↦
        eCountCondKernel (d := d) φ t q.1 q.2 s) :=
      measurable_from_prod_countable_right fun n ↦ (eCountCondKernel φ t n).measurable_coe hs
    have hbind (p : PhaseSpace d) :
        ((poissonMeasure (lam * t).toNNReal).bind
            (fun n ↦ eCountCondKernel (d := d) φ t n p)) s =
          ∫⁻ n, eCountCondKernel (d := d) φ t n p s ∂poissonMeasure (lam * t).toNNReal :=
      Measure.bind_apply hs Measurable.of_discrete.aemeasurable
    simp_rw [hbind]; exact hm.lintegral_prod_left'
/-- Definitional unfolding of `eKernelPhase`. -/
theorem eKernelPhase_def (lam φ t : ℝ) :
    eKernelPhase (d := d) lam φ t =
      ⟨fun p ↦ (poissonMeasure (lam * t).toNNReal).bind (fun n ↦ eCountCondKernel φ t n p),
        (eKernelPhase (d := d) lam φ t).measurable'⟩ := rfl
/-- Pointwise evaluation of `eKernelPhase`. -/
theorem eKernelPhase_apply (lam φ t : ℝ) (p : PhaseSpace d) :
    eKernelPhase (d := d) lam φ t p =
      (poissonMeasure (lam * t).toNNReal).bind (fun n ↦ eCountCondKernel φ t n p) := rfl
/-- `eKernelPhase` is a Markov kernel. -/
instance instIsMarkovKernelEKernelPhase (lam φ t : ℝ) :
    IsMarkovKernel (eKernelPhase (d := d) lam φ t) := by
  refine ⟨fun p ↦ ⟨?_⟩⟩
  rw [eKernelPhase_apply, Measure.bind_apply MeasurableSet.univ Measurable.of_discrete.aemeasurable]
  simp
/-- At `t = 0`, `eKernelPhase` reduces to `Kernel.id`. -/
@[simp] theorem eKernelPhase_zero (lam φ : ℝ) : eKernelPhase (d := d) lam φ 0 = Kernel.id := by
  ext p s hs
  rw [eKernelPhase_apply, mul_zero, Real.toNNReal_zero, TauCeti.Probability.poissonMeasure_zero,
    Measure.dirac_bind Measurable.of_discrete, eCountCondKernel_apply]
  have hord : orderStatMeasure 0 (0 : ℝ) = Measure.dirac (default : Fin 0 → ℝ) := by
    ext A hA; by_cases h : (default : Fin 0 → ℝ) ∈ A
    · have hA1 : A = Set.univ := Set.eq_univ_iff_forall.mpr fun x ↦ Subsingleton.elim x default ▸ h
      simp [hA1]
    · have hA0 : A = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hm ↦
        h (Subsingleton.elim x default ▸ hm)
      simp [hA0]
  rw [hord, Measure.dirac_bind (measurable_eJumpCondKernel_curried φ 0 0 p), eJumpCondKernel_apply]
  simp [eJumpStep_def, coeffA_def, jumpSpacing_def, coeffB_def, Kernel.id_apply]

/-- Switched `E`-step Markov kernel on `RegimeState d m`, updating `(x, v)` by `eKernelPhase`
and leaving the regime unchanged. -/
def eKernel (lam φ t : ℝ) : Kernel (RegimeState d m) (RegimeState d m) :=
  eKernelPhase lam φ t ∥ₖ Kernel.id
/-- Definitional unfolding of `eKernel`. -/
theorem eKernel_def (lam φ t : ℝ) :
    eKernel (d := d) (m := m) lam φ t = eKernelPhase lam φ t ∥ₖ Kernel.id := rfl
/-- Pointwise evaluation of `eKernel`. -/
@[simp] theorem eKernel_apply (lam φ t : ℝ) (p : PhaseSpace d) (i : Fin m) :
    eKernel (d := d) (m := m) lam φ t (p, i) = (eKernelPhase lam φ t p).prod (Measure.dirac i) := by
  rw [eKernel_def, Kernel.parallelComp_apply, Kernel.id_apply]
/-- `eKernel` is a Markov kernel. -/
instance instIsMarkovKernelEKernel (lam φ t : ℝ) :
    IsMarkovKernel (eKernel (d := d) (m := m) lam φ t) := by rw [eKernel_def]; infer_instance
/-- At `t = 0`, `eKernel` reduces to `Kernel.id`. -/
@[simp] theorem eKernel_zero (lam φ : ℝ) : eKernel (d := d) (m := m) lam φ 0 = Kernel.id := by
  ext z s hs; rcases z with ⟨p, i⟩
  rw [eKernel_apply, eKernelPhase_zero, Kernel.id_apply, Kernel.id_apply, Measure.dirac_prod_dirac]

private theorem norm_eJumpStep_sq_le {φ t : ℝ} (ht : 0 ≤ t) {n : ℕ} {τ : Fin n → ℝ}
    (hτ_mem : ∀ j, τ j ∈ Set.Icc 0 t) (hτ_mono : Monotone τ) (p : PhaseSpace d)
    (Z : Fin n → EuclideanSpace ℝ (Fin d)) :
    ‖(eJumpStep φ t τ p Z).1‖ ^ 2 + ‖(eJumpStep φ t τ p Z).2‖ ^ 2 ≤
      3 * ‖p.1‖ ^ 2 + (3 * t ^ 2 + 2) * ‖p.2‖ ^ 2 +
        (3 * t ^ 2 + 2) * (n : ℝ) * ∑ j : Fin n, ‖Z j‖ ^ 2 := by
  have hsum_sq (f : Fin n → EuclideanSpace ℝ (Fin d)) :
      ‖∑ j : Fin n, f j‖ ^ 2 ≤ (n : ℝ) * ∑ j : Fin n, ‖f j‖ ^ 2 := by
    calc ‖∑ j : Fin n, f j‖ ^ 2 ≤ (∑ j : Fin n, ‖f j‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ (Finset.univ : Finset (Fin n)).card * ∑ j : Fin n, ‖f j‖ ^ 2 := sq_sum_le_card_mul_sum_sq
      _ = (n : ℝ) * ∑ j : Fin n, ‖f j‖ ^ 2 := by simp
  have hadd3 (a b c : EuclideanSpace ℝ (Fin d)) :
      ‖a + b + c‖ ^ 2 ≤ 3 * ‖a‖ ^ 2 + 3 * ‖b‖ ^ 2 + 3 * ‖c‖ ^ 2 := by
    have h : ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ :=
      (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
    calc ‖a + b + c‖ ^ 2 ≤ (‖a‖ + ‖b‖ + ‖c‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
      _ ≤ 3 * ‖a‖ ^ 2 + 3 * ‖b‖ ^ 2 + 3 * ‖c‖ ^ 2 := by
          nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖c‖ - ‖a‖)]
  have hadd2 (a b : EuclideanSpace ℝ (Fin d)) :
      ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
    calc ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
      _ ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
  have hA : |coeffA φ t τ| ≤ t := abs_coeffA_le ht hτ_mem hτ_mono
  have ha (j : Fin n) : |aCoeff φ t τ (j.1 + 1)| ≤ t := abs_aCoeff_le ht hτ_mem hτ_mono (j.1 + 1)
  have hB : |coeffB φ n| ≤ 1 := by
    rw [coeffB_def, abs_pow]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one φ)
  have hsin_sq : |Real.sin φ| ^ 2 ≤ 1 := by
    nlinarith [Real.abs_sin_le_one φ, abs_nonneg (Real.sin φ)]
  have hsmul_le {c : ℝ} {x : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 ≤ r) (hc : |c| ≤ r) :
      ‖c • x‖ ^ 2 ≤ r ^ 2 * ‖x‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow]
    exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr (by simpa [abs_of_nonneg hr] using hc))
      (sq_nonneg _)
  have hx : ‖(eJumpStep φ t τ p Z).1‖ ^ 2 ≤
      3 * ‖p.1‖ ^ 2 + 3 * t ^ 2 * ‖p.2‖ ^ 2 + 3 * t ^ 2 * (n : ℝ) * ∑ j : Fin n, ‖Z j‖ ^ 2 := by
    rw [eJumpStep_def]; refine (hadd3 _ _ _).trans ?_
    have h1 := hsmul_le ht hA (x := p.2)
    have h2 : ‖Real.sin φ • ∑ j : Fin n, aCoeff φ t τ (j.1 + 1) • Z j‖ ^ 2 ≤
        t ^ 2 * (n : ℝ) * ∑ j : Fin n, ‖Z j‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow]
      refine (mul_le_mul_of_nonneg_right hsin_sq (sq_nonneg _)).trans ?_
      rw [one_mul]; refine (hsum_sq _).trans ?_
      have hterm : (n : ℝ) * ∑ j : Fin n, ‖aCoeff φ t τ (j.1 + 1) • Z j‖ ^ 2 ≤
          (n : ℝ) * ∑ j : Fin n, t ^ 2 * ‖Z j‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hsmul_le ht (ha j))
          (Nat.cast_nonneg n)
      calc (n : ℝ) * ∑ j : Fin n, ‖aCoeff φ t τ (j.1 + 1) • Z j‖ ^ 2
          ≤ (n : ℝ) * ∑ j : Fin n, t ^ 2 * ‖Z j‖ ^ 2 := hterm
        _ = t ^ 2 * (n : ℝ) * ∑ j : Fin n, ‖Z j‖ ^ 2 := by rw [← Finset.mul_sum]; ring
    nlinarith
  have hv : ‖(eJumpStep φ t τ p Z).2‖ ^ 2 ≤
      2 * ‖p.2‖ ^ 2 + 2 * (n : ℝ) * ∑ j : Fin n, ‖Z j‖ ^ 2 := by
    rw [eJumpStep_def]; refine (hadd2 _ _).trans ?_
    have h1 : ‖coeffB φ n • p.2‖ ^ 2 ≤ ‖p.2‖ ^ 2 := by
      simpa using hsmul_le zero_le_one hB (x := p.2)
    have h2 : ‖Real.sin φ • ∑ j : Fin n, (Real.cos φ) ^ (n - (j.1 + 1)) • Z j‖ ^ 2 ≤
        (n : ℝ) * ∑ j : Fin n, ‖Z j‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow]
      refine (mul_le_mul_of_nonneg_right hsin_sq (sq_nonneg _)).trans ?_
      rw [one_mul]; refine (hsum_sq _).trans ?_
      have hcos_b (j : Fin n) : |(Real.cos φ) ^ (n - (j.1 + 1))| ≤ 1 := by
        rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one φ)
      simpa using mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun j _ ↦ hsmul_le zero_le_one (hcos_b j) (x := Z j))
        (Nat.cast_nonneg n)
    nlinarith
  linarith

private theorem integrable_norm_sq_eJumpNoise (d n : ℕ) (j : Fin n) :
    Integrable (fun Z : Fin n → EuclideanSpace ℝ (Fin d) ↦ ‖Z j‖ ^ 2)
      (eJumpNoiseMeasure d n) := by
  let ev : (Fin n → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) := fun Z ↦ Z j
  have hmap : (eJumpNoiseMeasure d n).map ev = stdGaussian (EuclideanSpace ℝ (Fin d)) := by
    rw [eJumpNoiseMeasure, Measure.pi_map_eval]; simp
  have hstd : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    (IsGaussian.memLp_two_id (μ := stdGaussian (EuclideanSpace ℝ (Fin d)))).norm.integrable_sq
  rw [← hmap] at hstd
  exact (integrable_map_measure hstd.aestronglyMeasurable
    (measurable_pi_apply j).aemeasurable).mp hstd

private theorem integral_norm_sq_eJumpNoise (d n : ℕ) (j : Fin n) :
    ∫ Z : Fin n → EuclideanSpace ℝ (Fin d), ‖Z j‖ ^ 2 ∂eJumpNoiseMeasure d n =
      ∫ x : EuclideanSpace ℝ (Fin d), ‖x‖ ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  let ev : (Fin n → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) := fun Z ↦ Z j
  have hmap : (eJumpNoiseMeasure d n).map ev = stdGaussian (EuclideanSpace ℝ (Fin d)) := by
    rw [eJumpNoiseMeasure, Measure.pi_map_eval]; simp
  rw [← hmap, integral_map (measurable_pi_apply j).aemeasurable (by fun_prop)]

private theorem integrable_eJump_dom (d n : ℕ) (t C : ℝ) (p : PhaseSpace d) :
    Integrable (fun Z : Fin n → EuclideanSpace ℝ (Fin d) ↦
      |C| * (1 + 3 * ‖p.1‖ ^ 2 + (3 * t ^ 2 + 2) * ‖p.2‖ ^ 2 +
        (3 * t ^ 2 + 2) * (n : ℝ) * ∑ j : Fin n, ‖Z j‖ ^ 2)) (eJumpNoiseMeasure d n) :=
  ((integrable_const _).add ((integrable_finsetSum Finset.univ fun j _ ↦
    integrable_norm_sq_eJumpNoise d n j).const_mul _)).const_mul _

private theorem abs_eJump_dom_le {φ t : ℝ} (ht : 0 ≤ t) {n : ℕ} {τ : Fin n → ℝ}
    (hτ_mem : ∀ j, τ j ∈ Set.Icc 0 t) (hτ_mono : Monotone τ) (p : PhaseSpace d)
    {f : PhaseSpace d → ℝ} {C : ℝ}
    (hf_bound : ∀ q : PhaseSpace d, |f q| ≤ C * (1 + ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2))
    (Z : Fin n → EuclideanSpace ℝ (Fin d)) :
    |f (eJumpStep φ t τ p Z)| ≤ |C| * (1 + 3 * ‖p.1‖ ^ 2 + (3 * t ^ 2 + 2) * ‖p.2‖ ^ 2 +
      (3 * t ^ 2 + 2) * (n : ℝ) * ∑ j : Fin n, ‖Z j‖ ^ 2) :=
  (hf_bound _).trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans
    (mul_le_mul_of_nonneg_left (by
      have := norm_eJumpStep_sq_le (φ := φ) ht hτ_mem hτ_mono p Z
      change 1 + ‖(eJumpStep φ t τ p Z).1‖ ^ 2 + ‖(eJumpStep φ t τ p Z).2‖ ^ 2 ≤ _; linarith)
      (abs_nonneg C)))

/-- Any measurable function on `PhaseSpace d` with at most quadratic growth is integrable under
`eJumpCondKernel`. -/
theorem integrable_eJumpCondKernel_of_quadratic {φ t : ℝ} (ht : 0 ≤ t) {n : ℕ}
    {τ : Fin n → ℝ} (hτ_mem : ∀ j, τ j ∈ Set.Icc 0 t) (hτ_mono : Monotone τ)
    (p : PhaseSpace d) {f : PhaseSpace d → ℝ} (hf_meas : Measurable f)
    {C : ℝ} (hf_bound : ∀ q : PhaseSpace d, |f q| ≤ C * (1 + ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2)) :
    Integrable f (eJumpCondKernel (d := d) φ t τ p) := by
  let g : (Fin n → EuclideanSpace ℝ (Fin d)) → PhaseSpace d := fun Z ↦ eJumpStep φ t τ p Z
  have hg : Measurable g := (measurable_eJumpStep (d := d) φ t n).comp
    (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  rw [eJumpCondKernel_apply, integrable_map_measure hf_meas.aestronglyMeasurable hg.aemeasurable]
  refine (integrable_eJump_dom d n t C p).mono (hf_meas.comp hg).aestronglyMeasurable
    (ae_of_all _ fun Z ↦ ?_)
  change ‖f (g Z)‖ ≤ _
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (mul_nonneg (abs_nonneg C) (by positivity))]
  exact abs_eJump_dom_le ht hτ_mem hτ_mono p hf_bound Z

/-- Any measurable function on `PhaseSpace d` with at most quadratic growth is integrable under
`eCholeskyCondKernel` when `0 ≤ sin(φ)`. -/
theorem integrable_eCholeskyCondKernel_of_quadratic {φ t : ℝ} (hsin : 0 ≤ Real.sin φ)
    (ht : 0 ≤ t) {n : ℕ} {τ : Fin n → ℝ} (hτ_mem : ∀ j, τ j ∈ Set.Icc 0 t)
    (hτ_mono : Monotone τ) (p : PhaseSpace d) {f : PhaseSpace d → ℝ} (hf_meas : Measurable f)
    {C : ℝ} (hf_bound : ∀ q : PhaseSpace d, |f q| ≤ C * (1 + ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2)) :
    Integrable f (eCholeskyCondKernel (d := d) φ t τ p) := by
  rw [eCholeskyCondKernel_eq_eJumpCondKernel hsin]
  exact integrable_eJumpCondKernel_of_quadratic ht hτ_mem hτ_mono p hf_meas hf_bound

private theorem integral_norm_eJumpCondKernel_le {φ t : ℝ} (ht : 0 ≤ t) {n : ℕ}
    {τ : Fin n → ℝ} (hτ_mem : ∀ j, τ j ∈ Set.Icc 0 t) (hτ_mono : Monotone τ)
    (p : PhaseSpace d) {f : PhaseSpace d → ℝ} (hf_meas : Measurable f)
    {C : ℝ} (hf_bound : ∀ q : PhaseSpace d, |f q| ≤ C * (1 + ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2)) :
    ∫ q, ‖f q‖ ∂eJumpCondKernel (d := d) φ t τ p ≤
      |C| * (1 + 3 * ‖p.1‖ ^ 2 + (3 * t ^ 2 + 2) * ‖p.2‖ ^ 2 +
        (3 * t ^ 2 + 2) * (n : ℝ) ^ 2 *
          ∫ x : EuclideanSpace ℝ (Fin d), ‖x‖ ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  let g : (Fin n → EuclideanSpace ℝ (Fin d)) → PhaseSpace d := fun Z ↦ eJumpStep φ t τ p Z
  have hg : Measurable g := (measurable_eJumpStep (d := d) φ t n).comp
    (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  rw [eJumpCondKernel_apply, integral_map hg.aemeasurable hf_meas.norm.aestronglyMeasurable]
  calc ∫ Z, ‖f (g Z)‖ ∂eJumpNoiseMeasure d n
      ≤ ∫ Z, |C| * (1 + 3 * ‖p.1‖ ^ 2 + (3 * t ^ 2 + 2) * ‖p.2‖ ^ 2 +
          (3 * t ^ 2 + 2) * (n : ℝ) * ∑ j : Fin n, ‖Z j‖ ^ 2) ∂eJumpNoiseMeasure d n :=
        integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
          (integrable_eJump_dom d n t C p) (ae_of_all _ fun Z ↦ by
            change ‖f (g Z)‖ ≤ _; rw [Real.norm_eq_abs]
            exact abs_eJump_dom_le ht hτ_mem hτ_mono p hf_bound Z)
    _ = _ := by
        rw [integral_const_mul, integral_add (integrable_const _)
          ((integrable_finsetSum Finset.univ fun j _ ↦
            integrable_norm_sq_eJumpNoise d n j).const_mul _),
          integral_const, integral_const_mul,
          integral_finsetSum Finset.univ fun j _ ↦ integrable_norm_sq_eJumpNoise d n j]
        simp_rw [integral_norm_sq_eJumpNoise]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
        ring

/-- Any measurable function on `PhaseSpace d` with at most quadratic growth is integrable under
`eCountCondKernel`. -/
theorem integrable_eCountCondKernel_of_quadratic {φ t : ℝ} (ht : 0 ≤ t) (n : ℕ)
    (p : PhaseSpace d) {f : PhaseSpace d → ℝ} (hf_meas : Measurable f)
    {C : ℝ} (hf_bound : ∀ q : PhaseSpace d, |f q| ≤ C * (1 + ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2)) :
    Integrable f (eCountCondKernel (d := d) φ t n p) := by
  let σ : ℝ := ∫ x : EuclideanSpace ℝ (Fin d), ‖x‖ ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin d))
  let κτ : Kernel (Fin n → ℝ) (PhaseSpace d) :=
    ⟨fun τ ↦ eJumpCondKernel (d := d) φ t τ p, measurable_eJumpCondKernel_curried φ t n p⟩
  rw [eCountCondKernel_apply]
  refine (Measure.integrable_bind_iff (measurable_eJumpCondKernel_curried φ t n p)
    hf_meas.aestronglyMeasurable).mpr ⟨?_, ?_⟩
  · filter_upwards [ae_mem_Icc_and_monotone_orderStatMeasure (n := n) ht] with τ hτ
    exact integrable_eJumpCondKernel_of_quadratic ht hτ.1 hτ.2 p hf_meas hf_bound
  · have hsm : AEStronglyMeasurable
        (fun τ : Fin n → ℝ ↦ ∫ q, ‖f q‖ ∂eJumpCondKernel (d := d) φ t τ p)
        (orderStatMeasure n t) :=
      (hf_meas.norm.stronglyMeasurable.integral_kernel (κ := κτ)).aestronglyMeasurable
    refine (integrable_const (|C| * (1 + 3 * ‖p.1‖ ^ 2 + (3 * t ^ 2 + 2) * ‖p.2‖ ^ 2 +
        (3 * t ^ 2 + 2) * (n : ℝ) ^ 2 * σ))).mono hsm ?_
    filter_upwards [ae_mem_Icc_and_monotone_orderStatMeasure (n := n) ht] with τ hτ
    have hσ0 : 0 ≤ σ := integral_nonneg fun _ ↦ sq_nonneg _
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
      Real.norm_of_nonneg (mul_nonneg (abs_nonneg C) (by positivity))]
    exact integral_norm_eJumpCondKernel_le ht hτ.1 hτ.2 p hf_meas hf_bound

/-- Any measurable function on `PhaseSpace d` with at most quadratic growth is integrable under
`eKernelPhase`. -/
theorem integrable_eKernelPhase_of_quadratic {lam φ t : ℝ} (ht : 0 ≤ t) (p : PhaseSpace d)
    {f : PhaseSpace d → ℝ} (hf_meas : Measurable f)
    {C : ℝ} (hf_bound : ∀ q : PhaseSpace d, |f q| ≤ C * (1 + ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2)) :
    Integrable f (eKernelPhase (d := d) lam φ t p) := by
  let σ : ℝ := ∫ x : EuclideanSpace ℝ (Fin d), ‖x‖ ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin d))
  have hσ0 : 0 ≤ σ := integral_nonneg fun _ ↦ sq_nonneg _
  rw [eKernelPhase_apply]
  refine (Measure.integrable_bind_iff Measurable.of_discrete hf_meas.aestronglyMeasurable).mpr
    ⟨ae_of_all _ fun n ↦ integrable_eCountCondKernel_of_quadratic ht n p hf_meas hf_bound, ?_⟩
  have hrpow : Integrable (fun n : ℕ ↦ (n : ℝ) ^ 2) (poissonMeasure (lam * t).toNNReal) :=
    (TauCeti.Probability.integrable_natCast_rpow_poissonMeasure (lam * t).toNNReal
      (by norm_num : (0 : ℝ) ≤ 2)).congr (ae_of_all _ fun n ↦ Real.rpow_two (n : ℝ))
  have hdom : Integrable (fun n : ℕ ↦
      |C| * (1 + 3 * ‖p.1‖ ^ 2 + (3 * t ^ 2 + 2) * ‖p.2‖ ^ 2) +
        (|C| * ((3 * t ^ 2 + 2) * σ)) * (n : ℝ) ^ 2) (poissonMeasure (lam * t).toNNReal) :=
    (integrable_const _).add (hrpow.const_mul _)
  refine hdom.mono Measurable.of_discrete.aestronglyMeasurable (ae_of_all _ fun n ↦ ?_)
  have hbound_n : ∫ q, ‖f q‖ ∂eCountCondKernel (d := d) φ t n p ≤
      |C| * (1 + 3 * ‖p.1‖ ^ 2 + (3 * t ^ 2 + 2) * ‖p.2‖ ^ 2) +
        (|C| * ((3 * t ^ 2 + 2) * σ)) * (n : ℝ) ^ 2 := by
    rw [eCountCondKernel_apply, Measure.integral_bind
      (measurable_eJumpCondKernel_curried φ t n p).aemeasurable
      ((integrable_eCountCondKernel_of_quadratic ht n p hf_meas hf_bound).norm)]
    calc ∫ τ, ∫ q, ‖f q‖ ∂eJumpCondKernel (d := d) φ t τ p ∂orderStatMeasure n t
        ≤ ∫ _τ : Fin n → ℝ, |C| * (1 + 3 * ‖p.1‖ ^ 2 + (3 * t ^ 2 + 2) * ‖p.2‖ ^ 2 +
            (3 * t ^ 2 + 2) * (n : ℝ) ^ 2 * σ) ∂orderStatMeasure n t := by
          refine integral_mono_of_nonneg
            (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (integrable_const _) ?_
          filter_upwards [ae_mem_Icc_and_monotone_orderStatMeasure (n := n) ht] with τ hτ
          exact integral_norm_eJumpCondKernel_le ht hτ.1 hτ.2 p hf_meas hf_bound
      _ = _ := by
          simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
          ring
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
    Real.norm_of_nonneg (add_nonneg (mul_nonneg (abs_nonneg C) (by positivity))
      (mul_nonneg (mul_nonneg (abs_nonneg C) (by positivity)) (sq_nonneg _)))]
  exact hbound_n

/-- Series expansion of `markovStepOp (eKernelPhase lam φ t)` over Poisson jump counts. -/
theorem markovStepOp_eKernelPhase_eq_tsum (lam φ t : ℝ) {f : PhaseSpace d → ℝ}
    (p : PhaseSpace d) (hf : Integrable f (eKernelPhase (d := d) lam φ t p)) :
    markovStepOp (eKernelPhase (d := d) lam φ t) f p =
      ∑' n : ℕ, Real.exp (-((lam * t).toNNReal : ℝ)) *
        (((lam * t).toNNReal : ℝ) ^ n / (Nat.factorial n : ℝ)) *
          markovStepOp (eCountCondKernel (d := d) φ t n) f p := by
  rw [eKernelPhase_apply] at hf
  rw [markovStepOp_apply, eKernelPhase_apply,
    Measure.integral_bind Measurable.of_discrete.aemeasurable hf,
    integral_poissonMeasure (f := fun n ↦ ∫ q, f q ∂eCountCondKernel (d := d) φ t n p)]
  refine tsum_congr fun n ↦ ?_
  rw [smul_eq_mul, markovStepOp_apply]; ring

/-- Conditional `E`-step expectation written as an iterated integral over `orderStatMeasure`
and the Cholesky Gaussian noise `eCholeskyNoiseMeasure`. -/
theorem markovStepOp_eCountCondKernel_eq_integral_cholesky {φ : ℝ} (hsin : 0 ≤ Real.sin φ)
    (t : ℝ) (n : ℕ) {f : PhaseSpace d → ℝ} (p : PhaseSpace d)
    (hf : Integrable f (eCountCondKernel (d := d) φ t n p)) :
    markovStepOp (eCountCondKernel (d := d) φ t n) f p =
      ∫ τ, ∫ ξ, f (eCholeskyStep φ t τ p ξ) ∂eCholeskyNoiseMeasure d ∂orderStatMeasure n t := by
  rw [eCountCondKernel_apply] at hf
  rw [markovStepOp_apply, eCountCondKernel_apply,
    Measure.integral_bind (measurable_eJumpCondKernel_curried φ t n p).aemeasurable hf]
  refine integral_congr_ae ?_
  have hae : ∀ᵐ τ ∂orderStatMeasure n t, Integrable f (eJumpCondKernel (d := d) φ t τ p) :=
    ((Measure.integrable_bind_iff (measurable_eJumpCondKernel_curried φ t n p)
      hf.aestronglyMeasurable).mp hf).1
  filter_upwards [hae] with τ hτ
  have hτc : Integrable f (eCholeskyCondKernel (d := d) φ t τ p) := by
    rw [eCholeskyCondKernel_eq_eJumpCondKernel hsin]; exact hτ
  rw [← eCholeskyCondKernel_eq_eJumpCondKernel hsin t τ, eCholeskyCondKernel_apply,
    integral_map _ hτc.aestronglyMeasurable]
  exact ((measurable_eCholeskyStep (d := d) φ t n).comp
    (measurable_const.prodMk (measurable_const.prodMk measurable_id))).aemeasurable

private theorem eKernelPhase_prod_dirac (lam φ t : ℝ) (p : PhaseSpace d) (i : Fin m) :
    (eKernelPhase (d := d) lam φ t p).prod (Measure.dirac i) =
      (eKernelPhase (d := d) lam φ t p).map (fun p' ↦ (p', i)) := by
  classical
  ext s hs
  let f : PhaseSpace d → RegimeState d m := fun p' ↦ (p', i)
  have hf : Measurable f := measurable_id.prodMk measurable_const
  rw [Measure.prod_apply hs, Measure.map_apply hf hs, ← lintegral_indicator_one (hs.preimage hf)]
  refine lintegral_congr fun p' ↦ ?_
  rw [Measure.dirac_apply' _ (hs.preimage measurable_prodMk_left), Set.indicator_apply,
    Set.indicator_apply]; simp [f, Set.mem_preimage]

private theorem measurableEmbedding_prodMk_right (i : Fin m) :
    MeasurableEmbedding (fun p' : PhaseSpace d ↦ (p', i)) where
  injective _ _ h := (Prod.ext_iff.mp h).1
  measurable := measurable_id.prodMk measurable_const
  measurableSet_image' s hs := by
    convert hs.prod (measurableSet_singleton i); ext ⟨p', j⟩; simp [Prod.ext_iff, eq_comm]

/-- `markovStepOp (eKernel lam φ t)` acts only on the phase-space coordinate `(x, v)`. -/
theorem markovStepOp_eKernel_eq_eKernelPhase (lam φ t : ℝ) (f : RegimeState d m → ℝ)
    (p : PhaseSpace d) (i : Fin m) :
    markovStepOp (eKernel (d := d) (m := m) lam φ t) f (p, i) =
      markovStepOp (eKernelPhase (d := d) lam φ t) (fun p' ↦ f (p', i)) p := by
  rw [markovStepOp_apply, markovStepOp_apply, eKernel_apply, eKernelPhase_prod_dirac,
    (measurableEmbedding_prodMk_right i).integral_map]

/-- Observables depending only on the regime are fixed by `eKernel`. -/
theorem markovStepOp_eKernel_regime (lam φ t : ℝ) (g : Fin m → ℝ)
    (p : PhaseSpace d) (i : Fin m) :
    markovStepOp (eKernel (d := d) (m := m) lam φ t) (fun z ↦ g z.2) (p, i) = g i := by
  rw [markovStepOp_eKernel_eq_eKernelPhase, markovStepOp_apply]
  change ∫ _y : PhaseSpace d, g i ∂eKernelPhase (d := d) lam φ t p = g i
  simp [measureReal_def]

private theorem eKernelPhase_eq_map_addLeft (lam φ t : ℝ) (x v : EuclideanSpace ℝ (Fin d)) :
    eKernelPhase (d := d) lam φ t (x, v) =
      (eKernelPhase (d := d) lam φ t (0, v)).map (fun q ↦ (x + q.1, q.2)) := by
  let shift : PhaseSpace d → PhaseSpace d := fun q ↦ (x + q.1, q.2)
  have hshift_m : Measurable shift := (measurable_const.add measurable_fst).prodMk measurable_snd
  have hjump (n : ℕ) (τ : Fin n → ℝ) :
      eJumpCondKernel (d := d) φ t τ (x, v) =
        (eJumpCondKernel (d := d) φ t τ (0, v)).map shift := by
    have hm : Measurable (fun Z : Fin n → EuclideanSpace ℝ (Fin d) ↦
        eJumpStep (d := d) φ t τ (0, v) Z) := (measurable_eJumpStep (d := d) φ t n).comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    rw [eJumpCondKernel_apply, eJumpCondKernel_apply, Measure.map_map hshift_m hm]
    congr 1; funext Z; apply Prod.ext <;> simp [shift, eJumpStep_def, add_assoc]
  rw [eKernelPhase_apply, eKernelPhase_apply,
    Measure.map_bind Measurable.of_discrete.aemeasurable hshift_m.aemeasurable]
  congr 1; funext n
  rw [eCountCondKernel_apply, eCountCondKernel_apply,
    Measure.map_bind (measurable_eJumpCondKernel_curried φ t n (0, v)).aemeasurable
      hshift_m.aemeasurable]
  congr 1; funext τ; exact hjump n τ

/-- Observables depending only on velocity and regime `(v, i)` have `eKernel` expectation
independent of position `x`. -/
theorem markovStepOp_eKernel_const_x (lam φ t : ℝ)
    (g : EuclideanSpace ℝ (Fin d) → Fin m → ℝ) (x x' v : EuclideanSpace ℝ (Fin d)) (i : Fin m) :
    markovStepOp (eKernel (d := d) (m := m) lam φ t) (fun z ↦ g z.1.2 z.2) ((x, v), i) =
      markovStepOp (eKernel (d := d) (m := m) lam φ t) (fun z ↦ g z.1.2 z.2) ((x', v), i) := by
  have h0 (y : EuclideanSpace ℝ (Fin d)) :
      markovStepOp (eKernel (d := d) (m := m) lam φ t) (fun z ↦ g z.1.2 z.2) ((y, v), i) =
        markovStepOp (eKernel (d := d) (m := m) lam φ t) (fun z ↦ g z.1.2 z.2) ((0, v), i) := by
    let e : PhaseSpace d ≃ᵐ PhaseSpace d :=
      (MeasurableEquiv.addLeft y).prodCongr (MeasurableEquiv.refl (EuclideanSpace ℝ (Fin d)))
    rw [markovStepOp_eKernel_eq_eKernelPhase, markovStepOp_eKernel_eq_eKernelPhase,
      markovStepOp_apply, markovStepOp_apply, eKernelPhase_eq_map_addLeft]
    change ∫ q, g q.2 i ∂((eKernelPhase (d := d) lam φ t (0, v)).map e) = _
    rw [e.measurableEmbedding.integral_map]; rfl
  rw [h0 x, h0 x']

end EStep

end Papers.arxiv_2606_13234

