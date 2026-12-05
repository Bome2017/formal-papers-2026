/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qin Li, Sixu Li, Eitan Tadmor, Emmanuel
   Trélat, "Optimal drift optimizer for non-convex optimization", arXiv:2605.24485,
   https://arxiv.org/abs/2605.24485v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_24485.Assumptions

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Convolution.Basic
import TauCeti.Analysis.PDE.HeatKernel.ApproximateIdentity
import TauCeti.Analysis.PDE.HeatKernel.Bounds
import TauCeti.Analysis.PDE.HeatKernel.Derivatives
import TauCeti.Analysis.PDE.HeatKernel.HeatEquation

/-!
# Doob Transition Kernel, Semigroup, Infinitesimal Generator, and Exact Initialization

Formalization of Lemma `\ref{kernel_lemma}` (including `\eqref{terminal_eta}`) and Corollary
`\ref{exact_init}` from Qin Li, Sixu Li, Eitan Tadmor, and Emmanuel Trélat, *Optimal drift
optimizer for non-convex optimization* (`arXiv:2605.24485`).

## Main declarations

Inside `namespace Papers.arxiv_2605_24485`:

* `doobKernel`, `doobSemigroup`, `doobMeasure`: Doob $h$-transformed transition density
  `p_λ^*(t,x;s,y)`, Markov semigroup `P_{t,s}^*`, and transition probability measure
  `p_λ^*(t,x;s,y) dy`.
* `doobKernel_pos`, `integrable_doobKernel`, `integral_doobKernel`,
  `isProbabilityMeasure_doobMeasure`: positivity, integrability, unit mass, and probability measure
  property of the Doob transition kernel.
* `doobKernel_chapman_kolmogorov`, `doobSemigroup_comp`, `doobSemigroup_eq_integral_doobMeasure`,
  `integral_integral_doobMeasure`: Chapman–Kolmogorov and Markov semigroup composition identities.
* `doobKernel_T`, `doobMeasure_T`: identification of the terminal Doob transition law at `s = T`
  with the conditional terminal Gibbs law `η_{λ,t,x}`.
* `tendsto_doobSemigroup_sub_div`: infinitesimal generator
  `lim_{s ↓ t} (P_{t,s}^* φ(x) - φ(x)) / (s - t) = β Δφ(x) + ⟪u_λ^*(t,x), ∇φ(x)⟫` for bounded
  `C^2` test functions `φ`.
* `integral_hLambda_zero_mul_doobKernel`, `integral_hLambda_zero_mul_doobKernel_T`,
  `integral_hLambda_zero_mul_doobSemigroup`, `integral_hLambda_zero_mul_doobMeasure`,
  `integral_hLambda_zero_mul_doobMeasure_T`: exact optimal initialization identity pushing
  `h_λ(0, ·)` forward to `h_λ(s, ·)` and terminal law `π_λ`.

## Source correspondence

Read against `LLTT_optimal_optimizer.tex` (`arXiv:2605.24485`):
* Lemma `\ref{kernel_lemma}` and Equation `\eqref{terminal_eta}` (`lines 375–423`):
  `doobKernel`, `doobSemigroup`, `doobMeasure`, `doobKernel_pos`, `integrable_doobKernel`,
  `integral_doobKernel`, `isProbabilityMeasure_doobMeasure`, `doobKernel_chapman_kolmogorov`,
  `doobSemigroup_comp`, `integral_integral_doobMeasure`, `doobKernel_T`, `doobMeasure_T`,
  `tendsto_doobSemigroup_sub_div`.
* Corollary `\ref{exact_init}` (`lines 733–746`):
  `integral_hLambda_zero_mul_doobKernel`, `integral_hLambda_zero_mul_doobKernel_T`,
  `integral_hLambda_zero_mul_doobSemigroup`, `integral_hLambda_zero_mul_doobMeasure`,
  `integral_hLambda_zero_mul_doobMeasure_T`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2605_24485

open Filter InnerProductSpace Laplacian MeasureTheory Metric Real Set Topology
open scoped Convolution ENNReal InnerProductSpace RealInnerProductSpace

/-! ### 1. Doob Transition Kernel, Semigroup, and Transition Measure -/

section Definitions

variable {d : ℕ}

/-- Doob $h$-transformed transition kernel
`p_λ^*(t,x;s,y) = G_{s-t}(y - x) h_λ(s, y) / h_λ(t, x)` on `ℝ^d`, using `hLambdaClosed` so that
`s = T` evaluates directly to `π_λ(y)`. -/
def doobKernel (f : EuclideanSpace ℝ (Fin d) → ℝ) (T β lam t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (s : ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  diffHeatKernel β (s - t) (y - x) * hLambdaClosed f T β lam s y / hLambda f T β lam t x

/-- Definitional unfolding of `doobKernel`. -/
theorem doobKernel_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (T β lam t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (s : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    doobKernel f T β lam t x s y =
      diffHeatKernel β (s - t) (y - x) * hLambdaClosed f T β lam s y /
        hLambda f T β lam t x := rfl

/-- Doob Markov semigroup `(P_{t,s}^* φ)(x) = ∫ φ(y) p_λ^*(t,x;s,y) dy`. -/
def doobSemigroup (f : EuclideanSpace ℝ (Fin d) → ℝ) (T β lam t s : ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ y, φ y * doobKernel f T β lam t x s y

/-- Definitional unfolding of `doobSemigroup`. -/
theorem doobSemigroup_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (T β lam t s : ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    doobSemigroup f T β lam t s φ x = ∫ y, φ y * doobKernel f T β lam t x s y := rfl

/-- Doob Markov transition measure `p_λ^*(t,x;s,y) dy`. -/
def doobMeasure (f : EuclideanSpace ℝ (Fin d) → ℝ) (T β lam t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (s : ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  volume.withDensity fun y ↦ ENNReal.ofReal (doobKernel f T β lam t x s y)

/-- Definitional unfolding of `doobMeasure`. -/
theorem doobMeasure_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (T β lam t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    doobMeasure f T β lam t x s =
      volume.withDensity fun y ↦ ENNReal.ofReal (doobKernel f T β lam t x s y) := rfl

/-- At terminal time `s = T`, the Doob kernel equals the conditional terminal Gibbs density
`condTermDensity`. -/
theorem doobKernel_T (f : EuclideanSpace ℝ (Fin d) → ℝ) (T β lam t : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    doobKernel f T β lam t x T y = condTermDensity f T β lam t x y := by
  rw [doobKernel_def, condTermDensity_def, hLambdaClosed_T, ← neg_sub x y, diffHeatKernel_neg]

/-- At terminal time `s = T`, the Doob transition measure equals `condTermMeasure`. -/
theorem doobMeasure_T (f : EuclideanSpace ℝ (Fin d) → ℝ) (T β lam t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    doobMeasure f T β lam t x T = condTermMeasure f T β lam t x := by
  simp only [doobMeasure_def, condTermMeasure_def, doobKernel_T]

end Definitions

/-! ### 2. Private Regularity and Heat Semigroup Helpers -/

section Helpers

variable {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}

private lemma continuous_gibbsDensity (hf : BasicAssumptions f) (T β lam : ℝ) :
    Continuous (gibbsDensity f T β lam) := by
  rw [show gibbsDensity f T β lam =
    fun y ↦ Real.exp (-invTemp T β lam * f y) / partitionFunc f T β lam from
      funext (gibbsDensity_def f T β lam)]
  exact (Real.continuous_exp.comp (continuous_const.mul hf.contDiff.continuous)).div_const _

private lemma ae_norm_gibbsDensity_le (hf : BasicAssumptions f) {T β lam : ℝ}
    (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam) :
    ∀ᵐ y : EuclideanSpace ℝ (Fin d), ‖gibbsDensity f T β lam y‖ ≤
      Real.exp (-invTemp T β lam * minVal f) / partitionFunc f T β lam :=
  ae_of_all _ fun y ↦ by
    rw [norm_of_nonneg (gibbsDensity_pos hf hT hβ hlam y).le]
    exact gibbsDensity_le hf hT hβ hlam y

private lemma hLambda_eq_heatKernel_convolution (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (T β lam t : ℝ) :
    hLambda f T β lam t = TauCeti.heatKernel (β * (T - t)) ⋆ gibbsDensity f T β lam := by
  ext x
  rw [hLambda_def, show diffHeatKernel (d := d) β (T - t) = TauCeti.heatKernel (β * (T - t)) from
    funext (diffHeatKernel_def β (T - t))]

private lemma contDiff_hLambda (hf : BasicAssumptions f) {T β lam t : ℝ}
    (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam) (ht : t < T) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (hLambda f T β lam t) := by
  rw [hLambda_eq_heatKernel_convolution]
  exact TauCeti.contDiff_heatKernel_convolution (mul_pos hβ (sub_pos.2 ht))
    (ae_norm_gibbsDensity_le hf hT hβ hlam)

private lemma hLambdaClosed_pos (hf : BasicAssumptions f) {T β lam s : ℝ}
    (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam) (hsT : s ≤ T)
    (y : EuclideanSpace ℝ (Fin d)) : 0 < hLambdaClosed f T β lam s y := by
  rcases lt_or_eq_of_le hsT with hs | hst
  · rw [hLambdaClosed_eq_of_lt _ hs]; exact hLambda_pos hf hT hβ hlam hs y
  · rw [hst, hLambdaClosed_T]; exact gibbsDensity_pos hf hT hβ hlam y

private lemma hLambdaClosed_le (hf : BasicAssumptions f) {T β lam s : ℝ}
    (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam) (hsT : s ≤ T)
    (y : EuclideanSpace ℝ (Fin d)) :
    hLambdaClosed f T β lam s y ≤
      Real.exp (-invTemp T β lam * minVal f) / partitionFunc f T β lam := by
  rcases lt_or_eq_of_le hsT with hs | hst
  · rw [hLambdaClosed_eq_of_lt _ hs]; exact hLambda_le hf hT hβ hlam hs y
  · rw [hst, hLambdaClosed_T]; exact gibbsDensity_le hf hT hβ hlam y

private lemma continuous_hLambdaClosed (hf : BasicAssumptions f) {T β lam s : ℝ}
    (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam) (hsT : s ≤ T) :
    Continuous (hLambdaClosed f T β lam s) := by
  rcases lt_or_eq_of_le hsT with hs | hst
  · rw [show hLambdaClosed f T β lam s = hLambda f T β lam s from
      funext (hLambdaClosed_eq_of_lt _ hs)]
    exact (contDiff_hLambda hf hT hβ hlam hs).continuous
  · rw [show hLambdaClosed f T β lam s = gibbsDensity f T β lam from
      funext fun y ↦ by rw [hst, hLambdaClosed_T]]
    exact continuous_gibbsDensity hf T β lam

private lemma integrable_hLambdaClosed (hf : BasicAssumptions f) {T β lam s : ℝ}
    (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam) (hsT : s ≤ T) :
    Integrable (hLambdaClosed f T β lam s) := by
  rcases lt_or_eq_of_le hsT with hs | hst
  · rw [show hLambdaClosed f T β lam s =
        TauCeti.heatKernel (β * (T - s)) ⋆ gibbsDensity f T β lam from by
      ext y; rw [hLambdaClosed_eq_of_lt _ hs, hLambda_eq_heatKernel_convolution]]
    exact (TauCeti.integrable_heatKernel (mul_pos hβ (sub_pos.2 hs))).integrable_convolution
      (ContinuousLinearMap.lsmul ℝ ℝ) (integrable_gibbsDensity hf hT hβ hlam)
  · rw [show hLambdaClosed f T β lam s = gibbsDensity f T β lam from
      funext fun y ↦ by rw [hst, hLambdaClosed_T]]
    exact integrable_gibbsDensity hf hT hβ hlam

private lemma continuous_doobKernel (hf : BasicAssumptions f) {T β lam t s : ℝ}
    (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam) (hsT : s ≤ T)
    (x : EuclideanSpace ℝ (Fin d)) : Continuous (doobKernel f T β lam t x s) := by
  rw [show doobKernel f T β lam t x s = fun y ↦
      diffHeatKernel β (s - t) (y - x) * hLambdaClosed f T β lam s y /
        hLambda f T β lam t x from funext (doobKernel_def f T β lam t x s)]
  exact (((contDiff_diffHeatKernel (d := d) (k := 0) β (s - t)).continuous.comp
    (continuous_id.sub continuous_const)).mul
    (continuous_hLambdaClosed hf hT hβ hlam hsT)).div_const _

private lemma hLambda_convolution_hLambdaClosed (hf : BasicAssumptions f) {T β lam t s : ℝ}
    (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam) (hts : t < s) (hsT : s ≤ T)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫ y, diffHeatKernel β (s - t) (y - x) * hLambdaClosed f T β lam s y =
      hLambda f T β lam t x := by
  have hsymm : ∀ y, diffHeatKernel β (s - t) (y - x) = diffHeatKernel β (s - t) (x - y) :=
    fun y ↦ by rw [← neg_sub x y, diffHeatKernel_neg]
  simp_rw [hsymm]
  rcases lt_or_eq_of_le hsT with hs | hst
  · simp_rw [hLambdaClosed_eq_of_lt _ hs]
    have hconv : ∫ y, diffHeatKernel β (s - t) (x - y) * hLambda f T β lam s y =
        (TauCeti.heatKernel (β * (s - t)) ⋆ hLambda f T β lam s) x := by
      rw [convolution_def]
      simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
      rw [← integral_sub_left_eq_self
        (fun y ↦ TauCeti.heatKernel (β * (s - t)) y * hLambda f T β lam s (x - y)) volume x]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      simp only [sub_sub_cancel, diffHeatKernel_def]
    rw [hconv, hLambda_eq_heatKernel_convolution]
    have hassoc := MeasureTheory.convolution_assoc_of_integrable_of_ae_norm_le
      (ContinuousLinearMap.lsmul ℝ ℝ) (ContinuousLinearMap.lsmul ℝ ℝ)
      (ContinuousLinearMap.lsmul ℝ ℝ) (ContinuousLinearMap.lsmul ℝ ℝ)
      (fun a b c ↦ by simp [mul_assoc])
      (TauCeti.integrable_heatKernel (E := EuclideanSpace ℝ (Fin d))
        (mul_pos hβ (sub_pos.2 hts)))
      (TauCeti.integrable_heatKernel (E := EuclideanSpace ℝ (Fin d))
        (mul_pos hβ (sub_pos.2 hs)))
      (continuous_gibbsDensity hf T β lam).aestronglyMeasurable
      (ae_norm_gibbsDensity_le hf hT hβ hlam)
    rw [← congrFun hassoc x,
      TauCeti.heatKernel_convolution_heatKernel (mul_pos hβ (sub_pos.2 hts))
        (mul_pos hβ (sub_pos.2 hs)),
      show β * (s - t) + β * (T - s) = β * (T - t) by ring,
      ← hLambda_eq_heatKernel_convolution]
  · simp_rw [hst, hLambdaClosed_T]
    exact (hLambda_eq_integral f T β lam t x).symm

end Helpers

/-! ### 3. Markov Kernel and Chapman–Kolmogorov Properties (`Lemma \ref{kernel_lemma}`) -/

section MarkovProperties

variable {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}

/-- The Doob transition kernel `p_λ^*(t,x;s,y)` is strictly positive for `t < s ≤ T`. -/
theorem doobKernel_pos (hf : BasicAssumptions f) {T β lam t s : ℝ}
    (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam) (hts : t < s) (hsT : s ≤ T)
    (x y : EuclideanSpace ℝ (Fin d)) : 0 < doobKernel f T β lam t x s y := by
  rw [doobKernel_def]
  exact div_pos (mul_pos (diffHeatKernel_pos hβ (sub_pos.2 hts) _)
    (hLambdaClosed_pos hf hT hβ hlam hsT y))
    (hLambda_pos hf hT hβ hlam (hts.trans_le hsT) x)

/-- The Doob transition kernel `y ↦ p_λ^*(t,x;s,y)` is Lebesgue integrable for `t < s ≤ T`. -/
theorem integrable_doobKernel (hf : BasicAssumptions f) {T β lam t s : ℝ}
    (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam) (hts : t < s) (hsT : s ≤ T)
    (x : EuclideanSpace ℝ (Fin d)) : Integrable (doobKernel f T β lam t x s) := by
  set B : ℝ := Real.exp (-invTemp T β lam * minVal f) / partitionFunc f T β lam
  set hh : ℝ := hLambda f T β lam t x
  have hhh : 0 < hh := hLambda_pos hf hT hβ hlam (hts.trans_le hsT) x
  have hint : Integrable fun y : EuclideanSpace ℝ (Fin d) ↦
      (B / hh) * diffHeatKernel β (s - t) (y - x) :=
    ((integrable_diffHeatKernel hβ (sub_pos.2 hts)).comp_sub_right x).const_mul (B / hh)
  refine hint.mono' (continuous_doobKernel hf hT hβ hlam hsT x).aestronglyMeasurable
    (ae_of_all _ fun y ↦ ?_)
  rw [norm_of_nonneg (doobKernel_pos hf hT hβ hlam hts hsT x y).le, doobKernel_def]
  have hK : 0 ≤ diffHeatKernel β (s - t) (y - x) := (diffHeatKernel_pos hβ (sub_pos.2 hts) _).le
  calc diffHeatKernel β (s - t) (y - x) * hLambdaClosed f T β lam s y / hh
      ≤ diffHeatKernel β (s - t) (y - x) * B / hh :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hLambdaClosed_le hf hT hβ hlam hsT y) hK) hhh.le
    _ = (B / hh) * diffHeatKernel β (s - t) (y - x) := by ring

/-- The Doob transition kernel integrates to `1` in `y` for `t < s ≤ T`. -/
theorem integral_doobKernel (hf : BasicAssumptions f) {T β lam t s : ℝ}
    (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam) (hts : t < s) (hsT : s ≤ T)
    (x : EuclideanSpace ℝ (Fin d)) : ∫ y, doobKernel f T β lam t x s y = 1 := by
  rw [show doobKernel f T β lam t x s = fun y ↦
      diffHeatKernel β (s - t) (y - x) * hLambdaClosed f T β lam s y /
        hLambda f T β lam t x from funext (doobKernel_def f T β lam t x s),
    integral_div, hLambda_convolution_hLambdaClosed hf hT hβ hlam hts hsT x]
  exact div_self (hLambda_pos hf hT hβ hlam (hts.trans_le hsT) x).ne'

/-- `doobMeasure f T β lam t x s` is a probability measure for `t < s ≤ T`. -/
theorem isProbabilityMeasure_doobMeasure (hf : BasicAssumptions f) {T β lam t s : ℝ}
    (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam) (hts : t < s) (hsT : s ≤ T)
    (x : EuclideanSpace ℝ (Fin d)) :
    IsProbabilityMeasure (doobMeasure f T β lam t x s) where
  measure_univ := by
    rw [doobMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_doobKernel hf hT hβ hlam hts hsT x)
        (ae_of_all _ fun y ↦ (doobKernel_pos hf hT hβ hlam hts hsT x y).le),
      integral_doobKernel hf hT hβ hlam hts hsT x, ENNReal.ofReal_one]

/-- Chapman–Kolmogorov identity for the Doob kernel: for `t < r < s ≤ T`,
`∫ p_λ^*(t,x;r,z) p_λ^*(r,z;s,y) dz = p_λ^*(t,x;s,y)`. -/
theorem doobKernel_chapman_kolmogorov (hf : BasicAssumptions f) {T β lam t r s : ℝ}
    (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam) (htr : t < r) (hrs : r < s) (hsT : s ≤ T)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ∫ z, doobKernel f T β lam t x r z * doobKernel f T β lam r z s y =
      doobKernel f T β lam t x s y := by
  have hrT : r < T := hrs.trans_le hsT
  have hprod : ∀ z, doobKernel f T β lam t x r z * doobKernel f T β lam r z s y =
      (hLambdaClosed f T β lam s y / hLambda f T β lam t x) *
        (diffHeatKernel β (r - t) (z - x) * diffHeatKernel β (s - r) (y - z)) := fun z ↦ by
    have hhr : hLambda f T β lam r z ≠ 0 := (hLambda_pos hf hT hβ hlam hrT z).ne'
    rw [doobKernel_def, doobKernel_def, hLambdaClosed_eq_of_lt _ hrT]
    field_simp [hhr]
  have hconv : ∫ z, diffHeatKernel β (r - t) (z - x) * diffHeatKernel β (s - r) (y - z) =
      diffHeatKernel β (s - t) (y - x) := by
    rw [← integral_add_right_eq_self
      (fun z ↦ diffHeatKernel β (r - t) (z - x) * diffHeatKernel β (s - r) (y - z)) x]
    have hker : (∫ z, diffHeatKernel β (r - t) (z + x - x) *
          diffHeatKernel β (s - r) (y - (z + x))) =
        (TauCeti.heatKernel (β * (r - t)) ⋆ TauCeti.heatKernel (β * (s - r))) (y - x) := by
      rw [convolution_def]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      simp only [add_sub_cancel_right, ContinuousLinearMap.lsmul_apply, smul_eq_mul,
        diffHeatKernel_def]
      rw [show y - (z + x) = y - x - z by abel]
    rw [hker, TauCeti.heatKernel_convolution_heatKernel (mul_pos hβ (sub_pos.2 htr))
      (mul_pos hβ (sub_pos.2 hrs)), diffHeatKernel_def]
    congr 1; ring
  simp_rw [hprod]
  rw [integral_const_mul, hconv, doobKernel_def]
  ring

/-- Integration against `doobMeasure` equals evaluation of `doobSemigroup`. -/
theorem doobSemigroup_eq_integral_doobMeasure (hf : BasicAssumptions f) {T β lam t s : ℝ}
    (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam) (hts : t < s) (hsT : s ≤ T)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ∫ y, φ y ∂doobMeasure f T β lam t x s = doobSemigroup f T β lam t s φ x := by
  rw [doobMeasure_def, doobSemigroup_def,
    integral_withDensity_eq_integral_toReal_smul
      ((continuous_doobKernel hf hT hβ hlam hsT x).measurable.ennreal_ofReal)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (doobKernel_pos hf hT hβ hlam hts hsT x y).le, smul_eq_mul, mul_comm]

/-- Semigroup composition law `P_{t,r}^* (P_{r,s}^* φ) = P_{t,s}^* φ` for `t < r < s ≤ T` and
bounded measurable `φ`. -/
theorem doobSemigroup_comp (hf : BasicAssumptions f) {T β lam t r s : ℝ}
    (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam) (htr : t < r) (hrs : r < s) (hsT : s ≤ T)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ_meas : AEStronglyMeasurable φ volume)
    {M : ℝ} (hφ_bd : ∀ y, ‖φ y‖ ≤ M) (x : EuclideanSpace ℝ (Fin d)) :
    doobSemigroup f T β lam t r (doobSemigroup f T β lam r s φ) x =
      doobSemigroup f T β lam t s φ x := by
  have hrT : r < T := hrs.trans_le hsT
  have hK_cont : Continuous fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      doobKernel f T β lam t x r p.1 * doobKernel f T β lam r p.1 s p.2 := by
    have hK2 : Continuous fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        doobKernel f T β lam r p.1 s p.2 := by
      rw [show (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            doobKernel f T β lam r p.1 s p.2) = fun p ↦
            diffHeatKernel β (s - r) (p.2 - p.1) * hLambdaClosed f T β lam s p.2 /
              hLambda f T β lam r p.1 from funext fun p ↦ doobKernel_def f T β lam r p.1 s p.2]
      exact (((contDiff_diffHeatKernel (d := d) (k := 0) β (s - r)).continuous.comp
        (continuous_snd.sub continuous_fst)).mul
        ((continuous_hLambdaClosed hf hT hβ hlam hsT).comp continuous_snd)).div
        ((contDiff_hLambda hf hT hβ hlam hrT).continuous.comp continuous_fst)
        fun p ↦ (hLambda_pos hf hT hβ hlam hrT p.1).ne'
    exact ((continuous_doobKernel hf hT hβ hlam hrT.le x).comp continuous_fst).mul hK2
  have hK_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      doobKernel f T β lam t x r p.1 * doobKernel f T β lam r p.1 s p.2)
      (volume.prod volume) := by
    rw [integrable_prod_iff hK_cont.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun z ↦ ?_, ?_⟩
    · dsimp only
      exact (integrable_doobKernel hf hT hβ hlam hrs hsT z).const_mul _
    rw [show (fun z ↦ ∫ y, ‖doobKernel f T β lam t x r z * doobKernel f T β lam r z s y‖) =
        doobKernel f T β lam t x r from funext fun z ↦ by
      have hpos : ∀ y, 0 ≤ doobKernel f T β lam t x r z * doobKernel f T β lam r z s y := fun y ↦
        mul_nonneg (doobKernel_pos hf hT hβ hlam htr hrT.le x z).le
          (doobKernel_pos hf hT hβ hlam hrs hsT z y).le
      simp_rw [Real.norm_of_nonneg (hpos _), integral_const_mul,
        integral_doobKernel hf hT hβ hlam hrs hsT z, mul_one]]
    exact integrable_doobKernel hf hT hβ hlam htr hrT.le x
  have hF_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      φ p.2 * (doobKernel f T β lam t x r p.1 * doobKernel f T β lam r p.1 s p.2))
      (volume.prod volume) := by
    refine (hK_int.const_mul (max M 0)).mono'
      (hφ_meas.comp_snd.mul hK_cont.aestronglyMeasurable) (ae_of_all _ fun p ↦ ?_)
    have hKpos : 0 ≤ doobKernel f T β lam t x r p.1 * doobKernel f T β lam r p.1 s p.2 :=
      mul_nonneg (doobKernel_pos hf hT hβ hlam htr hrT.le x p.1).le
        (doobKernel_pos hf hT hβ hlam hrs hsT p.1 p.2).le
    rw [norm_mul, Real.norm_of_nonneg hKpos]
    exact mul_le_mul_of_nonneg_right ((hφ_bd p.2).trans (le_max_left M 0)) hKpos
  calc doobSemigroup f T β lam t r (doobSemigroup f T β lam r s φ) x
      = ∫ z, (∫ y, φ y * doobKernel f T β lam r z s y) * doobKernel f T β lam t x r z := by
        simp only [doobSemigroup_def]
    _ = ∫ z, ∫ y, φ y * (doobKernel f T β lam t x r z * doobKernel f T β lam r z s y) := by
        refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
        dsimp only; rw [← integral_mul_const]
        exact integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; ring)
    _ = ∫ y, ∫ z, φ y * (doobKernel f T β lam t x r z * doobKernel f T β lam r z s y) :=
        integral_integral_swap hF_int
    _ = ∫ y, φ y * ∫ z, doobKernel f T β lam t x r z * doobKernel f T β lam r z s y := by
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        dsimp only; rw [integral_const_mul]
    _ = ∫ y, φ y * doobKernel f T β lam t x s y := by
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        dsimp only; rw [doobKernel_chapman_kolmogorov hf hT hβ hlam htr hrs hsT x y]
    _ = doobSemigroup f T β lam t s φ x := (doobSemigroup_def f T β lam t s φ x).symm

/-- Iterated measure-integral Chapman–Kolmogorov identity for `doobMeasure`. -/
theorem integral_integral_doobMeasure (hf : BasicAssumptions f) {T β lam t r s : ℝ}
    (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam) (htr : t < r) (hrs : r < s) (hsT : s ≤ T)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ_meas : AEStronglyMeasurable φ volume)
    {M : ℝ} (hφ_bd : ∀ y, ‖φ y‖ ≤ M) (x : EuclideanSpace ℝ (Fin d)) :
    ∫ z, (∫ y, φ y ∂doobMeasure f T β lam r z s) ∂doobMeasure f T β lam t x r =
      ∫ y, φ y ∂doobMeasure f T β lam t x s := by
  simp_rw [doobSemigroup_eq_integral_doobMeasure hf hT hβ hlam hrs hsT]
  rw [doobSemigroup_eq_integral_doobMeasure hf hT hβ hlam htr (hrs.trans_le hsT).le,
    doobSemigroup_eq_integral_doobMeasure hf hT hβ hlam (htr.trans hrs) hsT]
  exact doobSemigroup_comp hf hT hβ hlam htr hrs hsT hφ_meas hφ_bd x

end MarkovProperties

/-! ### 4. Infinitesimal Generator (`Lemma \ref{kernel_lemma}`) -/

section Generator

variable {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}

private lemma integrable_heatKernel_mul_sub {r C : ℝ} (hr : 0 < r)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : Continuous ψ) (hC : ∀ y, |ψ y| ≤ C)
    (x : EuclideanSpace ℝ (Fin d)) :
    Integrable fun z : EuclideanSpace ℝ (Fin d) ↦ TauCeti.heatKernel r z * ψ (x - z) :=
  (MeasureTheory.convolutionExists_of_integrable_of_ae_norm_le
    (ContinuousLinearMap.lsmul ℝ ℝ) (TauCeti.integrable_heatKernel hr)
    hψ.aestronglyMeasurable (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hC y) x
    ).integrable

private lemma norm_laplacian_sub_laplacian_le_iteratedFDeriv
    (g₁ g₂ : EuclideanSpace ℝ (Fin d) → ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    |Δ g₁ y - Δ g₂ y| ≤
      (d : ℝ) * ‖iteratedFDeriv ℝ 2 g₁ y - iteratedFDeriv ℝ 2 g₂ y‖ := by
  set b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin d))
  rw [← Real.norm_eq_abs, TauCeti.laplacian_eq_traceL_iteratedFDeriv g₁ y,
    TauCeti.laplacian_eq_traceL_iteratedFDeriv g₂ y, ← map_sub]
  simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousMultilinearMap.apply_apply]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ i, ‖(iteratedFDeriv ℝ 2 g₁ y - iteratedFDeriv ℝ 2 g₂ y) ![b i, b i]‖ ≤
      ‖iteratedFDeriv ℝ 2 g₁ y - iteratedFDeriv ℝ 2 g₂ y‖ := fun i ↦ by
    refine ((iteratedFDeriv ℝ 2 g₁ y - iteratedFDeriv ℝ 2 g₂ y).le_opNorm
      ![b i, b i]).trans_eq ?_
    have hn : ∀ j : Fin 2, ‖![b i, b i] j‖ = 1 := fun j ↦ by
      fin_cases j <;> exact b.orthonormal.norm_eq_one i
    simp [hn]
  calc ∑ i, ‖(iteratedFDeriv ℝ 2 g₁ y - iteratedFDeriv ℝ 2 g₂ y) ![b i, b i]‖
      ≤ ∑ _i, ‖iteratedFDeriv ℝ 2 g₁ y - iteratedFDeriv ℝ 2 g₂ y‖ :=
        Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (d : ℝ) * ‖iteratedFDeriv ℝ 2 g₁ y - iteratedFDeriv ℝ 2 g₂ y‖ := by
        simp [Finset.sum_const, nsmul_eq_mul]

private lemma exists_bound_laplacian_hLambda (hf : BasicAssumptions f) {T β lam t : ℝ}
    (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam) (ht : t < T) :
    ∃ K ≥ 0, ∀ y : EuclideanSpace ℝ (Fin d), |Δ (hLambda f T β lam t) y| ≤ K := by
  set B : ℝ := Real.exp (-invTemp T β lam * minVal f) / partitionFunc f T β lam
  have hB : 0 ≤ B := div_nonneg (Real.exp_pos _).le (partitionFunc_pos hf hT hβ hlam).le
  set r : ℝ := β * (T - t)
  have hr : 0 < r := mul_pos hβ (sub_pos.2 ht)
  set I : ℝ := ∫ z : EuclideanSpace ℝ (Fin d), ‖iteratedFDeriv ℝ 2 (TauCeti.heatKernel r) z‖
  have hI : 0 ≤ I := integral_nonneg fun _ ↦ norm_nonneg _
  refine ⟨(d : ℝ) * (I * B), by positivity, fun y ↦ ?_⟩
  have h1 := TauCeti.norm_laplacian_le (hLambda f T β lam t) y
  have h2 : ‖fderiv ℝ (fderiv ℝ (hLambda f T β lam t)) y‖ =
      ‖iteratedFDeriv ℝ 2 (hLambda f T β lam t) y‖ := by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
  have h3 := TauCeti.norm_iteratedFDeriv_heatKernel_convolution_le hr
    (ae_norm_gibbsDensity_le hf hT hβ hlam) 2 y
  rw [← hLambda_eq_heatKernel_convolution] at h3
  rw [finrank_euclideanSpace_fin] at h1
  rw [← Real.norm_eq_abs]
  calc ‖Δ (hLambda f T β lam t) y‖
      ≤ (d : ℝ) * ‖iteratedFDeriv ℝ 2 (hLambda f T β lam t) y‖ := by rwa [← h2]
    _ ≤ (d : ℝ) * (I * B) := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)

private lemma hasDerivAt_hLambda (hf : BasicAssumptions f) {T β lam u : ℝ}
    (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam) (hu : u < T)
    (y : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun s ↦ hLambda f T β lam s y) (-β * Δ (hLambda f T β lam u) y) u := by
  have hker := TauCeti.hasDerivAt_heatKernel_convolution (mul_pos hβ (sub_pos.2 hu))
    (ae_norm_gibbsDensity_le hf hT hβ hlam) y
  have htime : HasDerivAt (fun s : ℝ ↦ β * (T - s)) (-β) u := by
    convert ((hasDerivAt_id u).const_sub T).const_mul β using 1
    · rfl
    · ring
  have hfun : (fun s ↦ hLambda f T β lam s y) =
      (fun τ ↦ (TauCeti.heatKernel τ ⋆ gibbsDensity f T β lam) y) ∘
        (fun s ↦ β * (T - s)) :=
    funext fun s ↦ by simp only [Function.comp_apply, ← hLambda_eq_heatKernel_convolution]
  rw [hfun]
  refine (hker.comp u htime).congr_deriv ?_
  rw [← hLambda_eq_heatKernel_convolution]; ring

private lemma exists_bound_hLambda_time_diff (hf : BasicAssumptions f) {T β lam t : ℝ}
    (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam) (ht : t < T) :
    ∃ K ≥ 0, ∀ s, t < s → s ≤ (t + T) / 2 → ∀ y : EuclideanSpace ℝ (Fin d),
      |(hLambda f T β lam s y - hLambda f T β lam t y) / (s - t) +
        β * Δ (hLambda f T β lam t) y| ≤ K * (s - t) := by
  set B : ℝ := Real.exp (-invTemp T β lam * minVal f) / partitionFunc f T β lam
  have hB : 0 ≤ B := div_nonneg (Real.exp_pos _).le (partitionFunc_pos hf hT hβ hlam).le
  set rt : ℝ := β * (T - t)
  have hrt : 0 < rt := mul_pos hβ (sub_pos.2 ht)
  obtain ⟨C, _, hC⟩ := TauCeti.exists_integral_norm_iteratedFDeriv_heatKernel_sub_mul_rpow_le
    (E := EuclideanSpace ℝ (Fin d)) 2 (le_refl (0 : ℝ))
  set K : ℝ := β * (d : ℝ) * (B * C * β * (rt / 2) ^ (-2 : ℝ))
  refine ⟨K, by positivity, fun s hts hs_mid y ↦ ?_⟩
  have hπ_meas : AEStronglyMeasurable (gibbsDensity f T β lam) volume :=
    (continuous_gibbsDensity hf T β lam).aestronglyMeasurable
  have hπ_bd := ae_norm_gibbsDensity_le hf hT hβ hlam
  have h_lap_diff : ∀ u ∈ Icc t s,
      |Δ (hLambda f T β lam u) y - Δ (hLambda f T β lam t) y| ≤
        (d : ℝ) * (B * C * β * (rt / 2) ^ (-2 : ℝ) * (s - t)) := by
    rintro u ⟨htu, hus⟩
    have huT : u < T := by linarith [hus.trans hs_mid]
    set a : ℝ := β * (T - u)
    have ha : 0 < a := mul_pos hβ (sub_pos.2 huT)
    have hab : a ≤ rt := mul_le_mul_of_nonneg_left (by linarith) hβ.le
    have hba2 : rt ≤ 2 * a := by
      simpa [rt, a, mul_left_comm] using mul_le_mul_of_nonneg_left (by linarith [hus.trans hs_mid] :
        T - t ≤ 2 * (T - u)) hβ.le
    have hD2_u := TauCeti.iteratedFDeriv_heatKernel_convolution ha hπ_meas hπ_bd 2 y
    have hD2_t := TauCeti.iteratedFDeriv_heatKernel_convolution hrt hπ_meas hπ_bd 2 y
    rw [← hLambda_eq_heatKernel_convolution] at hD2_u hD2_t
    have hint_k : ∀ {r : ℝ}, 0 < r → Integrable fun z : EuclideanSpace ℝ (Fin d) ↦
        (iteratedFDeriv ℝ 2 (TauCeti.heatKernel r) z).smulRight
          (gibbsDensity f T β lam (y - z)) := fun {r} hr ↦
      (MeasureTheory.convolutionExists_of_integrable_of_ae_norm_le
        (ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin d)) ℝ)
        (TauCeti.integrable_iteratedFDeriv_heatKernel hr 2) hπ_meas hπ_bd y).integrable
    have hsub_int : iteratedFDeriv ℝ 2 (hLambda f T β lam u) y -
        iteratedFDeriv ℝ 2 (hLambda f T β lam t) y =
        ∫ z : EuclideanSpace ℝ (Fin d),
          (iteratedFDeriv ℝ 2 (TauCeti.heatKernel a) z -
            iteratedFDeriv ℝ 2 (TauCeti.heatKernel rt) z).smulRight
            (gibbsDensity f T β lam (y - z)) := by
      rw [hD2_u, hD2_t, ← integral_sub (hint_k ha) (hint_k hrt)]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_); ext v
      simp only [sub_apply, ContinuousMultilinearMap.smulRight_apply, sub_smul]
    have hle_int : ‖iteratedFDeriv ℝ 2 (hLambda f T β lam u) y -
        iteratedFDeriv ℝ 2 (hLambda f T β lam t) y‖ ≤
        B * ∫ z : EuclideanSpace ℝ (Fin d),
          ‖iteratedFDeriv ℝ 2 (TauCeti.heatKernel rt) z -
            iteratedFDeriv ℝ 2 (TauCeti.heatKernel a) z‖ := by
      rw [hsub_int, mul_comm B, ← integral_mul_const]
      refine norm_integral_le_of_norm_le
        (((TauCeti.integrable_iteratedFDeriv_heatKernel hrt 2).sub
          (TauCeti.integrable_iteratedFDeriv_heatKernel ha 2)).norm.mul_const B)
        (ae_of_all _ fun z ↦ ?_)
      rw [ContinuousMultilinearMap.norm_smulRight, norm_sub_rev]
      exact mul_le_mul_of_nonneg_left (by
        rw [norm_of_nonneg (gibbsDensity_pos hf hT hβ hlam (y - z)).le]
        exact gibbsDensity_le hf hT hβ hlam (y - z)) (norm_nonneg _)
    have hC_ap := hC a rt ha hab hba2
    simp only [rpow_zero, mul_one,
      show (((0 : ℝ) - (2 : ℕ) - 2) / 2) = (-2 : ℝ) by norm_num] at hC_ap
    have hrpow_le : a ^ (-2 : ℝ) ≤ (rt / 2) ^ (-2 : ℝ) :=
      rpow_le_rpow_of_nonpos (by positivity) (by linarith : rt / 2 ≤ a) (by norm_num)
    have hdiff_le : rt - a ≤ β * (s - t) := by
      rw [show rt - a = β * (u - t) by simp only [rt, a]; ring]
      exact mul_le_mul_of_nonneg_left (by linarith) hβ.le
    refine (norm_laplacian_sub_laplacian_le_iteratedFDeriv
      (hLambda f T β lam u) (hLambda f T β lam t) y).trans
      (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    calc ‖iteratedFDeriv ℝ 2 (hLambda f T β lam u) y -
            iteratedFDeriv ℝ 2 (hLambda f T β lam t) y‖
        ≤ B * (C * (rt - a) * a ^ (-2 : ℝ)) :=
          hle_int.trans (mul_le_mul_of_nonneg_left hC_ap hB)
      _ ≤ B * (C * (β * (s - t)) * (rt / 2) ^ (-2 : ℝ)) := by gcongr
      _ = B * C * β * (rt / 2) ^ (-2 : ℝ) * (s - t) := by ring
  set G : ℝ → ℝ := fun u ↦
    hLambda f T β lam u y - hLambda f T β lam t y + (u - t) * (β * Δ (hLambda f T β lam t) y)
  have hG_deriv : ∀ u ∈ Icc t s,
      HasDerivAt G (-β * (Δ (hLambda f T β lam u) y - Δ (hLambda f T β lam t) y)) u := by
    rintro u ⟨htu, hus⟩
    refine (((hasDerivAt_hLambda hf hT hβ hlam (by linarith : u < T) y).sub_const _).add
      (((hasDerivAt_id u).sub_const t).mul_const _)).congr_deriv (by ring)
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun u hu ↦ (hG_deriv u hu).differentiableAt)
    (fun u hu ↦ by
      rw [(hG_deriv u hu).deriv, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hβ]
      calc β * |Δ (hLambda f T β lam u) y - Δ (hLambda f T β lam t) y|
          ≤ β * ((d : ℝ) * (B * C * β * (rt / 2) ^ (-2 : ℝ) * (s - t))) :=
            mul_le_mul_of_nonneg_left (h_lap_diff u hu) hβ.le
        _ = K * (s - t) := by simp only [K]; ring)
    (convex_Icc t s) (left_mem_Icc.2 hts.le) (right_mem_Icc.2 hts.le)
  have hst : 0 < s - t := sub_pos.2 hts
  rw [show G t = 0 by simp [G], sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos hst] at hmvt
  rw [show (hLambda f T β lam s y - hLambda f T β lam t y) / (s - t) +
      β * Δ (hLambda f T β lam t) y = G s / (s - t) by
    simp only [G]; field_simp [hst.ne'], abs_div, abs_of_pos hst]
  calc |G s| / (s - t) ≤ (K * (s - t) * (s - t)) / (s - t) :=
        div_le_div_of_nonneg_right hmvt hst.le
    _ = K * (s - t) := by field_simp [hst.ne']

private lemma tendsto_heatKernel_convolution_sub_div_of_compactSupport
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ContDiff ℝ 2 ψ) (hψc : HasCompactSupport ψ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun r ↦ ((TauCeti.heatKernel r ⋆ ψ) x - ψ x) / r) (𝓝[>] 0) (𝓝 (Δ ψ x)) := by
  have hΔ_cont : Continuous (Δ ψ) := hψ.continuous_laplacian
  obtain ⟨C₂, hC₂⟩ := hΔ_cont.bounded_above_of_compact_support hψc.laplacian
  have htend : Tendsto (fun u ↦ (TauCeti.heatKernel u ⋆ Δ ψ) x) (𝓝[>] 0) (𝓝 (Δ ψ x)) :=
    (TauCeti.tendsto_heatKernel_convolution hΔ_cont.aestronglyMeasurable
      (ae_of_all _ hC₂) hΔ_cont.continuousAt).comp
      (tendsto_id.prodMk tendsto_const_nhds)
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.tendsto_nhdsWithin_nhds.1 htend (ε / 2) (half_pos hε)
  filter_upwards [Ioo_mem_nhdsGT hδ] with r ⟨hr₀, hrδ⟩
  rw [TauCeti.heatKernel_convolution_sub_eq_integral hψ hψc hr₀ x]
  have hcontOn : ContinuousOn (fun u ↦ (TauCeti.heatKernel u ⋆ Δ ψ) x) (Ioi 0) :=
    fun u hu ↦ (TauCeti.hasDerivAt_heatKernel_convolution hu
      (ae_of_all _ hC₂) x).continuousAt.continuousWithinAt
  have hint : IntervalIntegrable (fun u ↦ (TauCeti.heatKernel u ⋆ Δ ψ) x) volume 0 r := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr₀.le]
    refine (integrableOn_const (C := C₂) measure_Ioc_lt_top.ne).mono'
      ((hcontOn.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact TauCeti.norm_heatKernel_convolution_le hu.1 (ae_of_all _ hC₂) x
  have hsub : (∫ u in (0 : ℝ)..r, (TauCeti.heatKernel u ⋆ Δ ψ) x) / r - Δ ψ x =
      (∫ u in (0 : ℝ)..r, ((TauCeti.heatKernel u ⋆ Δ ψ) x - Δ ψ x)) / r := by
    rw [intervalIntegral.integral_sub hint intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    field_simp [hr₀.ne']
  rw [dist_eq_norm, Real.norm_eq_abs, hsub, abs_div, abs_of_pos hr₀]
  have hbound : |∫ u in (0 : ℝ)..r, ((TauCeti.heatKernel u ⋆ Δ ψ) x - Δ ψ x)| ≤
      (ε / 2) * r := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := r)
      (f := fun u ↦ (TauCeti.heatKernel u ⋆ Δ ψ) x - Δ ψ x) (C := ε / 2) fun u hu ↦ by
      rw [uIoc_of_le hr₀.le] at hu
      have huδ : dist u 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hu.1]; exact hu.2.trans_lt hrδ
      simpa [Real.dist_eq] using (hδ_ball hu.1 huδ).le
    simpa [Real.norm_eq_abs, abs_of_pos hr₀] using hnorm
  calc |∫ u in (0 : ℝ)..r, ((TauCeti.heatKernel u ⋆ Δ ψ) x - Δ ψ x)| / r
      ≤ ((ε / 2) * r) / r := div_le_div_of_nonneg_right hbound hr₀.le
    _ = ε / 2 := by field_simp [hr₀.ne']
    _ < ε := half_lt_self hε

private lemma tendsto_heatKernel_convolution_rem_div
    {ψ_rem : EuclideanSpace ℝ (Fin d) → ℝ} {K : ℝ} (hK : 0 ≤ K) (h_bd : ∀ y, |ψ_rem y| ≤ K)
    (x : EuclideanSpace ℝ (Fin d)) (h_zero : ∀ y ∈ ball x 1, ψ_rem y = 0) :
    Tendsto (fun r ↦ (TauCeti.heatKernel r ⋆ ψ_rem) x / r) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := TauCeti.exists_integral_norm_iteratedFDeriv_heatKernel_mul_rpow_le
    (E := EuclideanSpace ℝ (Fin d)) 0 (by norm_num : (0 : ℝ) ≤ 4)
  have hlim : Tendsto (fun r : ℝ ↦ (K * C) * r) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun r : ℝ ↦ (K * C) * r) (𝓝 0) (𝓝 ((K * C) * 0)) :=
      tendsto_const_nhds.mul tendsto_id
    simpa only [mul_zero] using h.mono_left nhdsWithin_le_nhds
  refine tendsto_zero_iff_norm_tendsto_zero.2 (squeeze_zero'
    (Eventually.of_forall fun r ↦ norm_nonneg ((TauCeti.heatKernel r ⋆ ψ_rem) x / r)) ?_ hlim)
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  have hint_w : Integrable fun z : EuclideanSpace ℝ (Fin d) ↦
      K * (‖iteratedFDeriv ℝ 0 (TauCeti.heatKernel r) z‖ * ‖z‖ ^ (4 : ℝ)) :=
    (TauCeti.integrable_norm_iteratedFDeriv_heatKernel_mul_rpow hr 0 (by norm_num)).const_mul K
  have hconv_le : ‖(TauCeti.heatKernel r ⋆ ψ_rem) x‖ ≤ K * (C * r ^ 2) := by
    rw [convolution_def]
    refine (norm_integral_le_of_norm_le hint_w (ae_of_all _ fun z ↦ ?_)).trans ?_
    · rw [ContinuousLinearMap.lsmul_apply, smul_eq_mul, norm_mul, Real.norm_eq_abs,
        Real.norm_eq_abs]
      by_cases hz : z ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1
      · rw [h_zero (x - z) (by simpa [mem_ball, dist_eq_norm, norm_neg] using hz),
          abs_zero, mul_zero]
        exact mul_nonneg hK (mul_nonneg (norm_nonneg _) (by positivity))
      · have hz4 : 1 ≤ ‖z‖ ^ (4 : ℝ) :=
          Real.one_le_rpow (by simpa [mem_ball_zero_iff, not_lt] using hz) (by norm_num)
        rw [show |TauCeti.heatKernel r z| = ‖iteratedFDeriv ℝ 0 (TauCeti.heatKernel r) z‖ by
          rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]]
        calc ‖iteratedFDeriv ℝ 0 (TauCeti.heatKernel r) z‖ * |ψ_rem (x - z)|
            ≤ ‖iteratedFDeriv ℝ 0 (TauCeti.heatKernel r) z‖ * K :=
              mul_le_mul_of_nonneg_left (h_bd (x - z)) (norm_nonneg _)
          _ ≤ ‖iteratedFDeriv ℝ 0 (TauCeti.heatKernel r) z‖ * K * ‖z‖ ^ (4 : ℝ) :=
              le_mul_of_one_le_right (mul_nonneg (norm_nonneg _) hK) hz4
          _ = K * (‖iteratedFDeriv ℝ 0 (TauCeti.heatKernel r) z‖ * ‖z‖ ^ (4 : ℝ)) := by ring
    · rw [integral_const_mul]
      have hCr := hC r hr
      rw [show (((4 : ℝ) - (0 : ℕ)) / 2) = 2 by norm_num, Real.rpow_two] at hCr
      exact mul_le_mul_of_nonneg_left hCr hK
  rw [norm_div, Real.norm_of_nonneg hr.le]
  calc ‖(TauCeti.heatKernel r ⋆ ψ_rem) x‖ / r
      ≤ (K * (C * r ^ 2)) / r := div_le_div_of_nonneg_right hconv_le hr.le
    _ = K * C * r := by field_simp [hr.ne']

private lemma gradient_log_hLambda (hf : BasicAssumptions f) {T β lam t : ℝ}
    (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam) (ht : t < T)
    (x : EuclideanSpace ℝ (Fin d)) :
    gradient (fun y ↦ Real.log (hLambda f T β lam t y)) x =
      (hLambda f T β lam t x)⁻¹ • gradient (hLambda f T β lam t) x :=
  ((Real.hasDerivAt_log (hLambda_pos hf hT hβ hlam ht x).ne').comp_hasGradientAt
    ((contDiff_hLambda hf hT hβ hlam ht).differentiable (by simp) x).hasGradientAt).gradient

private lemma doobSemigroup_sub_div_eq (hf : BasicAssumptions f) {T β lam t s : ℝ}
    (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam) (hts : t < s) (hsT : s < T)
    (x : EuclideanSpace ℝ (Fin d)) {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : Continuous φ)
    {M₀ : ℝ} (hφ_bd : ∀ y, |φ y| ≤ M₀)
    {χ : EuclideanSpace ℝ (Fin d) → ℝ} (hχ : Continuous χ)
    (hχ_bd : ∀ y, |χ y| ≤ 1) (hx_one : χ x = 1) :
    (doobSemigroup f T β lam t s φ x - φ x) / (s - t) =
      (hLambda f T β lam t x)⁻¹ *
        (β * (((TauCeti.heatKernel (β * (s - t)) ⋆
            (fun y ↦ χ y * (hLambda f T β lam t y * φ y))) x -
            χ x * (hLambda f T β lam t x * φ x)) / (β * (s - t))) +
          β * ((TauCeti.heatKernel (β * (s - t)) ⋆
            (fun y ↦ (1 - χ y) * (hLambda f T β lam t y * φ y))) x / (β * (s - t))) +
          (TauCeti.heatKernel (β * (s - t)) ⋆
            (fun y ↦ (hLambda f T β lam s y - hLambda f T β lam t y) / (s - t) * φ y)) x) := by
  have htT : t < T := hts.trans hsT
  set ht_fun : EuclideanSpace ℝ (Fin d) → ℝ := hLambda f T β lam t
  set H : ℝ := ht_fun x
  have hH_pos : 0 < H := hLambda_pos hf hT hβ hlam htT x
  set B : ℝ := Real.exp (-invTemp T β lam * minVal f) / partitionFunc f T β lam
  have hB : 0 ≤ B := div_nonneg (Real.exp_pos _).le (partitionFunc_pos hf hT hβ hlam).le
  have ht_cont : Continuous ht_fun := (contDiff_hLambda hf hT hβ hlam htT).continuous
  have hs_cont : Continuous (hLambda f T β lam s) := (contDiff_hLambda hf hT hβ hlam hsT).continuous
  have hg_bd : ∀ y, |ht_fun y * φ y| ≤ B * M₀ := fun y ↦ by
    rw [abs_mul]; refine mul_le_mul ?_ (hφ_bd y) (abs_nonneg _) hB
    rw [abs_of_pos (hLambda_pos hf hT hβ hlam htT y)]; exact hLambda_le hf hT hβ hlam htT y
  have hr_s : 0 < β * (s - t) := mul_pos hβ (sub_pos.2 hts)
  have hsem : doobSemigroup f T β lam t s φ x =
      H⁻¹ * (TauCeti.heatKernel (β * (s - t)) ⋆
        (fun y ↦ hLambda f T β lam s y * φ y)) x := by
    rw [doobSemigroup_def, convolution_def]
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    have hconv : ∫ z, TauCeti.heatKernel (β * (s - t)) z *
          (hLambda f T β lam s (x - z) * φ (x - z)) =
        ∫ y, TauCeti.heatKernel (β * (s - t)) (x - y) *
          (hLambda f T β lam s y * φ y) := by
      rw [← integral_sub_left_eq_self
        (fun y ↦ TauCeti.heatKernel (β * (s - t)) (x - y) *
          (hLambda f T β lam s y * φ y)) volume x]
      exact integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only; rw [sub_sub_cancel])
    rw [hconv, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_); dsimp only
    rw [doobKernel_def, hLambdaClosed_eq_of_lt _ hsT, diffHeatKernel_def,
      show TauCeti.heatKernel (β * (s - t)) (x - y) = TauCeti.heatKernel (β * (s - t)) (y - x)
        by rw [← neg_sub y x, TauCeti.heatKernel_neg]]
    change φ y * (TauCeti.heatKernel (β * (s - t)) (y - x) * hLambda f T β lam s y / H) =
      H⁻¹ * (TauCeti.heatKernel (β * (s - t)) (y - x) * (hLambda f T β lam s y * φ y))
    ring
  have hint_loc := integrable_heatKernel_mul_sub hr_s
    (ψ := fun y ↦ χ y * (ht_fun y * φ y)) (by fun_prop) (C := B * M₀)
    (fun y ↦ by
      rw [abs_mul]
      calc |χ y| * |ht_fun y * φ y| ≤ 1 * (B * M₀) :=
            mul_le_mul (hχ_bd y) (hg_bd y) (abs_nonneg _) zero_le_one
        _ = B * M₀ := one_mul _) x
  have hint_rem := integrable_heatKernel_mul_sub hr_s
    (ψ := fun y ↦ (1 - χ y) * (ht_fun y * φ y)) (by fun_prop) (C := 2 * (B * M₀))
    (fun y ↦ by
      rw [abs_mul]
      exact mul_le_mul ((abs_sub _ _).trans (by rw [abs_one]; linarith [hχ_bd y])) (hg_bd y)
        (abs_nonneg _) (by norm_num)) x
  have hint_d := integrable_heatKernel_mul_sub hr_s
    (ψ := fun y ↦ (hLambda f T β lam s y - ht_fun y) / (s - t) * φ y) (by fun_prop)
    (C := (2 * B / (s - t)) * M₀) (fun y ↦ by
      rw [abs_mul, abs_div, abs_of_pos (sub_pos.2 hts)]
      refine mul_le_mul (div_le_div_of_nonneg_right ((abs_sub _ _).trans ?_) (sub_pos.2 hts).le)
        (hφ_bd y) (abs_nonneg _) (by positivity)
      rw [abs_of_pos (hLambda_pos hf hT hβ hlam hsT y),
        abs_of_pos (hLambda_pos hf hT hβ hlam htT y)]
      linarith [hLambda_le hf hT hβ hlam hsT y, hLambda_le hf hT hβ hlam htT y]) x
  have h12 : Integrable fun z : EuclideanSpace ℝ (Fin d) ↦
      TauCeti.heatKernel (β * (s - t)) z * (χ (x - z) * (ht_fun (x - z) * φ (x - z))) +
      TauCeti.heatKernel (β * (s - t)) z *
        ((1 - χ (x - z)) * (ht_fun (x - z) * φ (x - z))) :=
    hint_loc.add hint_rem
  have h_sum_int : (TauCeti.heatKernel (β * (s - t)) ⋆
        (fun y ↦ hLambda f T β lam s y * φ y)) x =
      (TauCeti.heatKernel (β * (s - t)) ⋆ (fun y ↦ χ y * (ht_fun y * φ y))) x +
        (TauCeti.heatKernel (β * (s - t)) ⋆ (fun y ↦ (1 - χ y) * (ht_fun y * φ y))) x +
        (s - t) * (TauCeti.heatKernel (β * (s - t)) ⋆
          (fun y ↦ (hLambda f T β lam s y - ht_fun y) / (s - t) * φ y)) x := by
    simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul, ← integral_const_mul]
    rw [← integral_add hint_loc hint_rem, ← integral_add h12 (hint_d.const_mul (s - t))]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_); dsimp only
    have hst_ne : s - t ≠ 0 := (sub_pos.2 hts).ne'
    field_simp [hst_ne]; ring
  rw [hsem, h_sum_int, hx_one, one_mul]
  change (H⁻¹ * (_ + _ + _) - φ x) / (s - t) = _
  have hst_ne : s - t ≠ 0 := (sub_pos.2 hts).ne'
  field_simp [hst_ne, hβ.ne', hH_pos.ne']; ring

/-- Infinitesimal generator of the Doob Markov semigroup at `t < T`: for bounded `C^2` test
functions `φ`,
`lim_{s ↓ t} (P_{t,s}^* φ(x) - φ(x)) / (s - t) = β Δφ(x) + ⟪u_λ^*(t,x), ∇φ(x)⟫`. -/
theorem tendsto_doobSemigroup_sub_div (hf : BasicAssumptions f) {T β lam t : ℝ}
    (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam) (ht : t < T)
    (x : EuclideanSpace ℝ (Fin d)) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ContDiff ℝ 2 φ) {M : ℝ} (hφ_bd : ∀ y, ‖φ y‖ ≤ M) :
    Tendsto (fun s ↦ (doobSemigroup f T β lam t s φ x - φ x) / (s - t)) (𝓝[>] t)
      (𝓝 (β * Δ φ x + ⟪optimalDrift f T β lam t x, gradient φ x⟫_ℝ)) := by
  set ht_fun : EuclideanSpace ℝ (Fin d) → ℝ := hLambda f T β lam t
  set H : ℝ := ht_fun x
  have hH_pos : 0 < H := hLambda_pos hf hT hβ hlam ht x
  set B : ℝ := Real.exp (-invTemp T β lam * minVal f) / partitionFunc f T β lam
  have hB : 0 ≤ B := div_nonneg (Real.exp_pos _).le (partitionFunc_pos hf hT hβ hlam).le
  set M₀ : ℝ := max M 0
  have hφ_bd' : ∀ y, |φ y| ≤ M₀ := fun y ↦ (hφ_bd y).trans (le_max_left M 0)
  have ht_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ht_fun := contDiff_hLambda hf hT hβ hlam ht
  have ht_bd : ∀ y, |ht_fun y| ≤ B := fun y ↦ by
    rw [abs_of_pos (hLambda_pos hf hT hβ hlam ht y)]; exact hLambda_le hf hT hβ hlam ht y
  set g : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ ht_fun y * φ y
  have hg_cd : ContDiff ℝ 2 g := (ht_cd.of_le (by simp)).mul hφ
  have hg_bd : ∀ y, |g y| ≤ B * M₀ := fun y ↦ by
    rw [abs_mul]; exact mul_le_mul (ht_bd y) (hφ_bd' y) (abs_nonneg _) hB
  obtain ⟨χ, hχ_cd, hχ_range, hχ_one, hχ_cpt, -⟩ :=
    (isCompact_closedBall x 1).exists_contDiff_cutoff isOpen_univ (subset_univ _)
  have hχ_bd : ∀ y, |χ y| ≤ 1 := fun y ↦
    abs_le.2 ⟨by linarith [(hχ_range (mem_range_self y)).1], (hχ_range (mem_range_self y)).2⟩
  have hx_one : χ x = 1 :=
    mem_preimage.1 (interior_subset (hχ_one (mem_closedBall_self zero_le_one)))
  set ψ_loc : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ χ y * g y
  set ψ_rem : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ (1 - χ y) * g y
  have hψ_loc_ev : ψ_loc =ᶠ[𝓝 x] g := by
    filter_upwards [mem_interior_iff_mem_nhds.1 (hχ_one (mem_closedBall_self zero_le_one))]
      with y hy
    have hy1 : χ y = 1 := mem_singleton_iff.1 (mem_preimage.1 hy)
    simp only [ψ_loc, hy1, one_mul]
  have hΔ_loc_x : Δ ψ_loc x = Δ g x := by
    simp only [TauCeti.laplacian_eq_traceL_iteratedFDeriv]
    rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hψ_loc_ev 2).eq_of_nhds]
  have hψ_rem_bd : ∀ y, |ψ_rem y| ≤ B * M₀ := fun y ↦ by
    have hχy := hχ_range (mem_range_self y); rw [abs_mul]
    calc |1 - χ y| * |g y| ≤ 1 * (B * M₀) :=
          mul_le_mul (abs_le.2 ⟨by linarith [hχy.2], by linarith [hχy.1]⟩) (hg_bd y)
            (abs_nonneg _) zero_le_one
      _ = B * M₀ := one_mul _
  have hψ_rem_zero : ∀ y ∈ ball x 1, ψ_rem y = 0 := fun y hy ↦ by
    have hy1 : χ y = 1 := mem_preimage.1 (interior_subset (hχ_one (ball_subset_closedBall hy)))
    simp only [ψ_rem, hy1, sub_self, zero_mul]
  have hr_tend : Tendsto (fun s : ℝ ↦ β * (s - t)) (𝓝[>] t) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2
      ⟨((continuous_const.mul (continuous_id.sub continuous_const)).continuousWithinAt.tendsto
        ).mono_right (by simp),
      eventually_mem_nhdsWithin.mono fun s (hs : t < s) ↦
        Set.mem_Ioi.2 (mul_pos hβ (sub_pos.2 hs))⟩
  have h_loc_lim : Tendsto
      (fun s ↦ β * (((TauCeti.heatKernel (β * (s - t)) ⋆ ψ_loc) x - ψ_loc x) / (β * (s - t))))
      (𝓝[>] t) (𝓝 (β * Δ g x)) := by
    rw [← hΔ_loc_x]
    exact ((tendsto_heatKernel_convolution_sub_div_of_compactSupport
      ((hχ_cd.of_le (by simp)).mul hg_cd) hχ_cpt.mul_right x).comp hr_tend).const_mul β
  have h_rem_lim : Tendsto
      (fun s ↦ β * ((TauCeti.heatKernel (β * (s - t)) ⋆ ψ_rem) x / (β * (s - t))))
      (𝓝[>] t) (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using
      ((tendsto_heatKernel_convolution_rem_div (by positivity) hψ_rem_bd x
        hψ_rem_zero).comp hr_tend).const_mul β
  obtain ⟨Kt, hKt, h_time_bd⟩ := exists_bound_hLambda_time_diff hf hT hβ hlam ht
  obtain ⟨KΔ, _, h_lap_bd⟩ := exists_bound_laplacian_hLambda hf hT hβ hlam ht
  set ψ_dt : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ (-β * Δ ht_fun y) * φ y
  have hψ_dt_cont : Continuous ψ_dt :=
    (continuous_const.mul (ht_cd.of_le (by simp)).continuous_laplacian).mul hφ.continuous
  have hψ_dt_bd : ∀ y, |ψ_dt y| ≤ (β * KΔ) * M₀ := fun y ↦ by
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos hβ]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (h_lap_bd y) hβ.le) (hφ_bd' y)
      (abs_nonneg _) (by positivity)
  have h_dt_lim : Tendsto (fun s ↦ (TauCeti.heatKernel (β * (s - t)) ⋆ ψ_dt) x)
      (𝓝[>] t) (𝓝 (ψ_dt x)) :=
    (TauCeti.tendsto_heatKernel_convolution hψ_dt_cont.aestronglyMeasurable
      (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hψ_dt_bd y)
      hψ_dt_cont.continuousAt).comp ((hr_tend.prodMk tendsto_const_nhds).congr fun _ ↦ rfl)
  have h_err_lim : Tendsto (fun s : ℝ ↦
      (TauCeti.heatKernel (β * (s - t)) ⋆
        (fun y ↦ (hLambda f T β lam s y - ht_fun y) / (s - t) * φ y)) x -
      (TauCeti.heatKernel (β * (s - t)) ⋆ ψ_dt) x) (𝓝[>] t) (𝓝 0) := by
    have hlin : Tendsto (fun s : ℝ ↦ (Kt * M₀) * (s - t)) (𝓝[>] t) (𝓝 0) := by
      have h : Tendsto (fun s : ℝ ↦ (Kt * M₀) * (s - t)) (𝓝 t) (𝓝 ((Kt * M₀) * (t - t))) :=
        tendsto_const_nhds.mul (tendsto_id.sub tendsto_const_nhds)
      simpa only [sub_self, mul_zero] using h.mono_left nhdsWithin_le_nhds
    refine tendsto_zero_iff_norm_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun s ↦
      norm_nonneg ((TauCeti.heatKernel (β * (s - t)) ⋆
        (fun y ↦ (hLambda f T β lam s y - ht_fun y) / (s - t) * φ y)) x -
        (TauCeti.heatKernel (β * (s - t)) ⋆ ψ_dt) x)) ?_ hlin)
    filter_upwards [Ioo_mem_nhdsGT (by linarith : t < (t + T) / 2)] with s hs
    have hts : t < s := hs.1
    have hsT : s < T := by linarith [hs.2]
    have hr_s : 0 < β * (s - t) := mul_pos hβ (sub_pos.2 hts)
    have hs_cont : Continuous (hLambda f T β lam s) :=
      (contDiff_hLambda hf hT hβ hlam hsT).continuous
    have hint1 := integrable_heatKernel_mul_sub hr_s
      (ψ := fun y ↦ (hLambda f T β lam s y - ht_fun y) / (s - t) * φ y)
      (by fun_prop) (C := 2 * B / (s - t) * M₀) (fun y ↦ by
        rw [abs_mul, abs_div, abs_of_pos (sub_pos.2 hts)]
        refine mul_le_mul (div_le_div_of_nonneg_right ((abs_sub _ _).trans ?_)
          (sub_pos.2 hts).le) (hφ_bd' y) (abs_nonneg _) (by positivity)
        rw [abs_of_pos (hLambda_pos hf hT hβ hlam hsT y)]
        linarith [hLambda_le hf hT hβ hlam hsT y, ht_bd y]) x
    have hint2 := integrable_heatKernel_mul_sub hr_s hψ_dt_cont hψ_dt_bd x
    have h_diff_conv : (TauCeti.heatKernel (β * (s - t)) ⋆
          (fun y ↦ (hLambda f T β lam s y - ht_fun y) / (s - t) * φ y)) x -
          (TauCeti.heatKernel (β * (s - t)) ⋆ ψ_dt) x =
        (TauCeti.heatKernel (β * (s - t)) ⋆
          (fun y ↦ ((hLambda f T β lam s y - ht_fun y) / (s - t) +
            β * Δ ht_fun y) * φ y)) x := by
      simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
      rw [← integral_sub hint1 hint2]
      exact integral_congr_ae (ae_of_all _ fun z ↦ by simp only [ψ_dt]; ring)
    rw [h_diff_conv]
    refine TauCeti.norm_heatKernel_convolution_le hr_s (ae_of_all _ fun y ↦ ?_) x
    rw [Real.norm_eq_abs, abs_mul]
    calc |(hLambda f T β lam s y - ht_fun y) / (s - t) + β * Δ ht_fun y| * |φ y|
        ≤ (Kt * (s - t)) * M₀ := mul_le_mul (h_time_bd s hts hs.2.le y) (hφ_bd' y)
          (abs_nonneg _) (mul_nonneg hKt (sub_pos.2 hts).le)
      _ = Kt * M₀ * (s - t) := by ring
  have h_time_lim : Tendsto (fun s : ℝ ↦
      (TauCeti.heatKernel (β * (s - t)) ⋆
        (fun y ↦ (hLambda f T β lam s y - ht_fun y) / (s - t) * φ y)) x)
      (𝓝[>] t) (𝓝 (ψ_dt x)) := by
    simpa using h_err_lim.add h_dt_lim
  have h_leibniz : Δ g x = ht_fun x * Δ φ x + 2 * ⟪gradient ht_fun x, gradient φ x⟫_ℝ +
      φ x * Δ ht_fun x :=
    (ht_cd.of_le (by simp)).contDiffAt.laplacian_fun_mul hφ.contDiffAt
  have h_alg_lim : Tendsto (fun s : ℝ ↦
      H⁻¹ * (β * (((TauCeti.heatKernel (β * (s - t)) ⋆ ψ_loc) x - ψ_loc x) / (β * (s - t))) +
        β * ((TauCeti.heatKernel (β * (s - t)) ⋆ ψ_rem) x / (β * (s - t))) +
        (TauCeti.heatKernel (β * (s - t)) ⋆
          (fun y ↦ (hLambda f T β lam s y - ht_fun y) / (s - t) * φ y)) x))
      (𝓝[>] t) (𝓝 (H⁻¹ * (β * Δ g x + 0 + ψ_dt x))) :=
    ((h_loc_lim.add h_rem_lim).add h_time_lim).const_mul H⁻¹
  have h_lim_eq : H⁻¹ * (β * Δ g x + 0 + ψ_dt x) =
      β * Δ φ x + ⟪optimalDrift f T β lam t x, gradient φ x⟫_ℝ := by
    have hdrift : optimalDrift f T β lam t x = (2 * β * H⁻¹) • gradient ht_fun x := by
      rw [optimalDrift_def, gradient_log_hLambda hf hT hβ hlam ht x, smul_smul]
    rw [hdrift, inner_smul_left, conj_trivial, h_leibniz]
    simp only [ψ_dt]
    change H⁻¹ * (β * (H * Δ φ x + 2 * ⟪gradient ht_fun x, gradient φ x⟫_ℝ +
        φ x * Δ ht_fun x) + 0 + -β * Δ ht_fun x * φ x) =
      β * Δ φ x + (2 * β * H⁻¹) * ⟪gradient ht_fun x, gradient φ x⟫_ℝ
    field_simp [hH_pos.ne']; ring
  rw [← h_lim_eq]
  refine h_alg_lim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT ht] with s hs
  exact (doobSemigroup_sub_div_eq hf hT hβ hlam hs.1 hs.2 x hφ.continuous hφ_bd'
    hχ_cd.continuous hχ_bd hx_one).symm

end Generator

/-! ### 5. Exact Optimal Initialization Identity (`Cor \ref{exact_init}`) -/

section ExactInit

variable {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}

/-- Exact optimal initialization kernel identity: for `0 < s`,
`∫ h_λ(0, x) p_λ^*(0, x; s, y) dx = hLambdaClosed f T β lam s y`. -/
theorem integral_hLambda_zero_mul_doobKernel (hf : BasicAssumptions f) {T β lam s : ℝ}
    (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam) (hs₀ : 0 < s)
    (y : EuclideanSpace ℝ (Fin d)) :
    ∫ x, hLambda f T β lam 0 x * doobKernel f T β lam 0 x s y =
      hLambdaClosed f T β lam s y := by
  have hker : ∀ x, hLambda f T β lam 0 x * doobKernel f T β lam 0 x s y =
      diffHeatKernel β s (y - x) * hLambdaClosed f T β lam s y := fun x ↦ by
    have hh0 : hLambda f T β lam 0 x ≠ 0 := (hLambda_pos hf hT hβ hlam hT x).ne'
    rw [doobKernel_def, sub_zero]; field_simp [hh0]
  simp_rw [hker]
  rw [integral_mul_const, integral_sub_left_eq_self (diffHeatKernel β s) volume y,
    integral_diffHeatKernel hβ hs₀, one_mul]

/-- Exact optimal initialization kernel identity at terminal time `s = T`:
`∫ h_λ(0, x) p_λ^*(0, x; T, y) dx = π_λ(y)`. -/
theorem integral_hLambda_zero_mul_doobKernel_T (hf : BasicAssumptions f) {T β lam : ℝ}
    (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam) (y : EuclideanSpace ℝ (Fin d)) :
    ∫ x, hLambda f T β lam 0 x * doobKernel f T β lam 0 x T y =
      gibbsDensity f T β lam y := by
  simpa only [hLambdaClosed_T] using
    integral_hLambda_zero_mul_doobKernel hf hT hβ hlam hT y

/-- Exact optimal initialization semigroup identity: for bounded measurable `φ` and `0 < s ≤ T`,
`∫ h_λ(0, x) (P_{0,s}^* φ)(x) dx = ∫ φ(y) hLambdaClosed f T β lam s y dy`. -/
theorem integral_hLambda_zero_mul_doobSemigroup (hf : BasicAssumptions f) {T β lam s : ℝ}
    (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam) (hs₀ : 0 < s) (hsT : s ≤ T)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ_meas : AEStronglyMeasurable φ volume)
    {M : ℝ} (hφ_bd : ∀ y, ‖φ y‖ ≤ M) :
    ∫ x, hLambda f T β lam 0 x * doobSemigroup f T β lam 0 s φ x =
      ∫ y, φ y * hLambdaClosed f T β lam s y := by
  have hK_cont : Continuous fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      diffHeatKernel β s (p.2 - p.1) * hLambdaClosed f T β lam s p.2 :=
    ((contDiff_diffHeatKernel (d := d) (k := 0) β s).continuous.comp
      (continuous_snd.sub continuous_fst)).mul
      ((continuous_hLambdaClosed hf hT hβ hlam hsT).comp continuous_snd)
  have hK_int : Integrable
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        diffHeatKernel β s (p.2 - p.1) * hLambdaClosed f T β lam s p.2)
      (volume.prod volume) := by
    rw [integrable_prod_iff' hK_cont.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun y ↦ by
      dsimp only; exact ((integrable_diffHeatKernel hβ hs₀).comp_sub_left y).mul_const _, ?_⟩
    rw [show (fun y ↦ ∫ x, ‖diffHeatKernel β s (y - x) * hLambdaClosed f T β lam s y‖) =
        hLambdaClosed f T β lam s from funext fun y ↦ by
      have hpos : ∀ x, 0 ≤ diffHeatKernel β s (y - x) * hLambdaClosed f T β lam s y := fun x ↦
        mul_nonneg (diffHeatKernel_pos hβ hs₀ _).le (hLambdaClosed_pos hf hT hβ hlam hsT y).le
      simp_rw [Real.norm_of_nonneg (hpos _), integral_mul_const,
        integral_sub_left_eq_self (diffHeatKernel β s) volume y,
        integral_diffHeatKernel hβ hs₀, one_mul]]
    exact integrable_hLambdaClosed hf hT hβ hlam hsT
  have hF_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      φ p.2 * (diffHeatKernel β s (p.2 - p.1) * hLambdaClosed f T β lam s p.2))
      (volume.prod volume) := by
    refine (hK_int.const_mul (max M 0)).mono'
      (hφ_meas.comp_snd.mul hK_cont.aestronglyMeasurable) (ae_of_all _ fun p ↦ ?_)
    have hKpos : 0 ≤ diffHeatKernel β s (p.2 - p.1) * hLambdaClosed f T β lam s p.2 :=
      mul_nonneg (diffHeatKernel_pos hβ hs₀ _).le (hLambdaClosed_pos hf hT hβ hlam hsT p.2).le
    rw [norm_mul, Real.norm_of_nonneg hKpos]
    exact mul_le_mul_of_nonneg_right ((hφ_bd p.2).trans (le_max_left M 0)) hKpos
  calc ∫ x, hLambda f T β lam 0 x * doobSemigroup f T β lam 0 s φ x
      = ∫ x, ∫ y, φ y * (hLambda f T β lam 0 x * doobKernel f T β lam 0 x s y) := by
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only; rw [doobSemigroup_def, ← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; ring)
    _ = ∫ x, ∫ y, φ y * (diffHeatKernel β s (y - x) * hLambdaClosed f T β lam s y) := by
        refine integral_congr_ae (ae_of_all _ fun x ↦ integral_congr_ae (ae_of_all _ fun y ↦ ?_))
        dsimp only
        have hh0 : hLambda f T β lam 0 x ≠ 0 := (hLambda_pos hf hT hβ hlam hT x).ne'
        rw [doobKernel_def, sub_zero]; field_simp [hh0]
    _ = ∫ y, ∫ x, φ y * (diffHeatKernel β s (y - x) * hLambdaClosed f T β lam s y) :=
        integral_integral_swap hF_int
    _ = ∫ y, φ y * hLambdaClosed f T β lam s y := by
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        simp_rw [show ∀ x, φ y * (diffHeatKernel β s (y - x) * hLambdaClosed f T β lam s y) =
            diffHeatKernel β s (y - x) * (φ y * hLambdaClosed f T β lam s y) from fun _ ↦ by ring,
          integral_mul_const, integral_sub_left_eq_self (diffHeatKernel β s) volume y,
          integral_diffHeatKernel hβ hs₀, one_mul]

/-- Exact optimal initialization Markov measure pushforward: for bounded measurable `φ` and
`0 < s ≤ T`,
`∫ h_λ(0, x) (∫ φ(y) ∂doobMeasure f T β lam 0 x s) dx = ∫ φ(y) hLambdaClosed f T β lam s y dy`.
-/
theorem integral_hLambda_zero_mul_doobMeasure (hf : BasicAssumptions f) {T β lam s : ℝ}
    (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam) (hs₀ : 0 < s) (hsT : s ≤ T)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ_meas : AEStronglyMeasurable φ volume)
    {M : ℝ} (hφ_bd : ∀ y, ‖φ y‖ ≤ M) :
    ∫ x, hLambda f T β lam 0 x * ∫ y, φ y ∂doobMeasure f T β lam 0 x s =
      ∫ y, φ y * hLambdaClosed f T β lam s y := by
  simp_rw [doobSemigroup_eq_integral_doobMeasure hf hT hβ hlam hs₀ hsT]
  exact integral_hLambda_zero_mul_doobSemigroup hf hT hβ hlam hs₀ hsT hφ_meas hφ_bd

/-- Exact optimal initialization Markov measure pushforward at terminal time `s = T`:
`∫ h_λ(0, x) (∫ φ(y) ∂doobMeasure f T β lam 0 x T) dx = ∫ φ(y) ∂gibbsMeasure f T β lam`. -/
theorem integral_hLambda_zero_mul_doobMeasure_T (hf : BasicAssumptions f) {T β lam : ℝ}
    (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ_meas : AEStronglyMeasurable φ volume)
    {M : ℝ} (hφ_bd : ∀ y, ‖φ y‖ ≤ M) :
    ∫ x, hLambda f T β lam 0 x * ∫ y, φ y ∂doobMeasure f T β lam 0 x T =
      ∫ y, φ y ∂gibbsMeasure f T β lam := by
  rw [integral_hLambda_zero_mul_doobMeasure hf hT hβ hlam hT le_rfl hφ_meas hφ_bd,
    gibbsMeasure_def, integral_withDensity_eq_integral_toReal_smul
      ((continuous_gibbsDensity hf T β lam).measurable.ennreal_ofReal)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [hLambdaClosed_T, ENNReal.toReal_ofReal (gibbsDensity_pos hf hT hβ hlam y).le,
    smul_eq_mul, mul_comm]

end ExactInit

end Papers.arxiv_2605_24485

end
