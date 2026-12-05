module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ouns El Harzli, Yudong Cao, "Autoregressive
   Differentiable Method for Integer Programming", arXiv:2610.02528 (v1),
   https://arxiv.org/abs/2610.02528. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_02528.Basic
public import TauCeti.Probability.Distributions.Gumbel.Basic
public import TauCeti.Probability.Distributions.Logistic.Basic
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Probability.Moments.Variance

import TauCeti.Analysis.SpecialFunctions.Sigmoid
import TauCeti.Probability.Distributions.Logistic.Gumbel
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Low-Temperature Asymptotics of Binary Gumbel--Softmax

This module formalizes Proposition 3
of Ouns El Harzli and Yudong Cao, *Autoregressive Differentiable Method for Integer Programming*
(`arXiv:2610.02528v1`), under standard Lean axioms.

Given logit difference $\Delta = \ell_1 - \ell_0 \in \mathbb{R}$, independent standard Gumbel
noises $g_0, g_1 \sim \mathrm{Gumbel}(0, 1)$ with standard logistic difference
$G = g_1 - g_0 \sim \mathrm{Logistic}(0, 1)$, and temperature $\tau > 0$, consider the binary
Gumbel--softmax relaxation $\tilde{x}_\tau = \sigma((\Delta + G)/\tau)$ and its logit derivative
$D_\tau = \partial \tilde{x}_\tau / \partial \Delta = \tau^{-1} q((\Delta + G)/\tau)$, where
$q(u) = \sigma(u)(1 - \sigma(u))$ is the standard logistic density. As $\tau \to 0^+$:

1. **Deterministic zero-temperature limit**:
   $\tilde{x}_\tau \to \mathbf{1}\{\Delta + G > 0\}$ almost surely.
2. **First moment convergence**:
   $\mathbb{E}[D_\tau] \to q(-\Delta)$.
3. **Second moment asymptotic**:
   $\mathbb{E}[D_\tau^2] = \frac{q(-\Delta)}{6\tau} + o(\tau^{-1})$.
4. **Variance asymptotic**:
   $\mathrm{Var}(D_\tau) = \Theta(\tau^{-1})$.

## Main declarations

- `gumbelRelaxedBit`, `gumbelGradBit`, `stdLogisticDensity`: relaxed binary Gumbel--softmax
  variable $\tilde{x}_\tau$, its derivative $D_\tau$, and the standard logistic density $q$.
- `hasDerivAt_gumbelRelaxedBit`, `deriv_gumbelRelaxedBit`: exact differentiation of
  $\tilde{x}_\tau$ with respect to the logit difference $\Delta$.
- `integral_stdLogisticDensity_eq_one`, `integral_stdLogisticDensity_sq_eq_one_sixth`:
  fundamental logistic density moment identities $\int_{\mathbb{R}} q(u)\,du = 1$ and
  $\int_{\mathbb{R}} q(u)^2\,du = 1/6$.
- `ae_tendsto_gumbelRelaxedBit_nhdsGT_zero`: almost-sure convergence
  $\tilde{x}_\tau \to \mathbf{1}\{\Delta + G > 0\}$ as $\tau \to 0^+$.
- `tendsto_expectation_gumbelGradBit_nhdsGT_zero`: first-moment convergence
  $\mathbb{E}[D_\tau] \to q(-\Delta)$ as $\tau \to 0^+$.
- `tendsto_mul_expectation_gumbelGradBit_sq_nhdsGT_zero`,
  `expectation_gumbelGradBit_sq_isLittleO`: second-moment asymptotic
  $\mathbb{E}[D_\tau^2] = q(-\Delta)/(6\tau) + o(\tau^{-1})$ as $\tau \to 0^+$.
- `variance_gumbelGradBit_isTheta`: variance asymptotic
  $\mathrm{Var}(D_\tau) = \Theta(\tau^{-1})$ as $\tau \to 0^+$.
- `lowTempGumbelSoftmax_asymptotics`, `lowTempGumbelSoftmax_asymptotics_of_indepGumbel`,
  `exists_nontrivial_gumbel_pair_witness`: full bundled Proposition 3 for logistic differences and
  independent Gumbel pairs, together with a concrete product-measure witness.

## Source correspondence

- `iclr2027_conference.tex` (`\label{prop:gumbel-gradient}`,
  Appendix `\label{gumbel-gradient}`): all definitions and theorems in this module.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_02528

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped Asymptotics ENNReal NNReal Topology

/-! ### Relaxed Gumbel--Softmax Variable, Gradient, and Standard Logistic Density -/

section Definitions

/-- Relaxed binary Gumbel--softmax variable $\tilde{x}_\tau = \sigma((\Delta + G)/\tau)$
parametrized by logit difference $\Delta = \ell_1 - \ell_0$, Gumbel noise difference
$G = g_1 - g_0$, and temperature $\tau$. -/
noncomputable def gumbelRelaxedBit (Δ G τ : ℝ) : ℝ :=
  Real.sigmoid ((Δ + G) / τ)

/-- Definitional unfolding of `gumbelRelaxedBit`. -/
lemma gumbelRelaxedBit_def (Δ G τ : ℝ) :
    gumbelRelaxedBit Δ G τ = Real.sigmoid ((Δ + G) / τ) := by rfl

/-- Bridge from `gumbelSoftmaxBit l₀ l₁ g₀ g₁ τ` to `gumbelRelaxedBit (l₁ - l₀) (g₁ - g₀) τ`. -/
theorem gumbelSoftmaxBit_eq_gumbelRelaxedBit (l₀ l₁ g₀ g₁ τ : ℝ) :
    gumbelSoftmaxBit l₀ l₁ g₀ g₁ τ = gumbelRelaxedBit (l₁ - l₀) (g₁ - g₀) τ := by
  rw [gumbelSoftmaxBit_eq_sigmoid, gumbelRelaxedBit_def]

/-- `gumbelRelaxedBit` always takes values strictly in `(0, 1)`. -/
theorem gumbelRelaxedBit_mem_Ioo (Δ G τ : ℝ) : gumbelRelaxedBit Δ G τ ∈ Ioo 0 1 := by
  rw [gumbelRelaxedBit_def]
  exact ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩

/-- `gumbelRelaxedBit` is nonnegative. -/
theorem gumbelRelaxedBit_nonneg (Δ G τ : ℝ) : 0 ≤ gumbelRelaxedBit Δ G τ :=
  (gumbelRelaxedBit_mem_Ioo Δ G τ).1.le

/-- `gumbelRelaxedBit` is bounded above by `1`. -/
theorem gumbelRelaxedBit_le_one (Δ G τ : ℝ) : gumbelRelaxedBit Δ G τ ≤ 1 :=
  (gumbelRelaxedBit_mem_Ioo Δ G τ).2.le

/-- Derivative $D_\tau = \partial \tilde{x}_\tau / \partial \Delta =
\tau^{-1} \sigma((\Delta + G)/\tau)(1 - \sigma((\Delta + G)/\tau))$ of the relaxed binary
Gumbel--softmax variable with respect to the logit difference $\Delta$. -/
noncomputable def gumbelGradBit (Δ G τ : ℝ) : ℝ :=
  (1 / τ) * (Real.sigmoid ((Δ + G) / τ) * (1 - Real.sigmoid ((Δ + G) / τ)))

/-- Definitional unfolding of `gumbelGradBit`. -/
lemma gumbelGradBit_def (Δ G τ : ℝ) :
    gumbelGradBit Δ G τ =
      (1 / τ) * (Real.sigmoid ((Δ + G) / τ) * (1 - Real.sigmoid ((Δ + G) / τ))) := by rfl

/-- Exact derivative of `Δ ↦ gumbelRelaxedBit Δ G τ` with respect to the logit difference `Δ`. -/
theorem hasDerivAt_gumbelRelaxedBit (Δ G τ : ℝ) :
    HasDerivAt (fun x ↦ gumbelRelaxedBit x G τ) (gumbelGradBit Δ G τ) Δ := by
  have hlin : HasDerivAt (fun x ↦ (x + G) / τ) (1 / τ) Δ := by
    simpa [one_div] using ((hasDerivAt_id Δ).add_const G).div_const τ
  have hfun : (fun x ↦ gumbelRelaxedBit x G τ) = fun x ↦ Real.sigmoid ((x + G) / τ) :=
    funext fun x ↦ gumbelRelaxedBit_def x G τ
  rw [hfun, gumbelGradBit_def]
  exact HasDerivAt.scomp (g₁ := Real.sigmoid) Δ (Real.hasDerivAt_sigmoid ((Δ + G) / τ)) hlin

/-- `deriv` evaluation for `Δ ↦ gumbelRelaxedBit Δ G τ` with respect to `Δ`. -/
theorem deriv_gumbelRelaxedBit (Δ G τ : ℝ) :
    deriv (fun x ↦ gumbelRelaxedBit x G τ) Δ = gumbelGradBit Δ G τ :=
  (hasDerivAt_gumbelRelaxedBit Δ G τ).deriv

/-- Standard logistic probability density function $q(x) = \sigma(x)(1 - \sigma(x))$,
implemented on the canonical `TauCeti.Probability.logisticPDFReal 0 1` carrier. -/
noncomputable def stdLogisticDensity (x : ℝ) : ℝ :=
  logisticPDFReal 0 1 x

/-- Definitional unfolding of `stdLogisticDensity`. -/
lemma stdLogisticDensity_def (x : ℝ) :
    stdLogisticDensity x = logisticPDFReal 0 1 x := by rfl

/-- Sigmoid product formula $q(x) = \sigma(x)(1 - \sigma(x))$. -/
theorem stdLogisticDensity_eq_sigmoid (x : ℝ) :
    stdLogisticDensity x = Real.sigmoid x * (1 - Real.sigmoid x) := by
  rw [stdLogisticDensity_def, logisticPDFReal_eq_sigmoid zero_lt_one 0 x]
  simp

/-- Symmetry $q(-x) = q(x)$ of the standard logistic density. -/
@[simp, grind =]
theorem stdLogisticDensity_neg (x : ℝ) :
    stdLogisticDensity (-x) = stdLogisticDensity x := by
  simp only [stdLogisticDensity_eq_sigmoid, Real.sigmoid_neg]
  ring

/-- The standard logistic density is strictly positive everywhere. -/
theorem stdLogisticDensity_pos (x : ℝ) : 0 < stdLogisticDensity x := by
  rw [stdLogisticDensity_def]
  exact logisticPDFReal_pos zero_lt_one 0 x

/-- The standard logistic density is nonnegative everywhere. -/
theorem stdLogisticDensity_nonneg (x : ℝ) : 0 ≤ stdLogisticDensity x :=
  (stdLogisticDensity_pos x).le

/-- Sharp uniform upper bound $q(x) \le 1/4$ on the standard logistic density. -/
theorem stdLogisticDensity_le_quarter (x : ℝ) : stdLogisticDensity x ≤ 1 / 4 := by
  rw [stdLogisticDensity_eq_sigmoid]
  nlinarith [sq_nonneg (Real.sigmoid x - 1 / 2)]

/-- Unit upper bound $q(x) \le 1$ on the standard logistic density. -/
theorem stdLogisticDensity_le_one (x : ℝ) : stdLogisticDensity x ≤ 1 :=
  (stdLogisticDensity_le_quarter x).trans (by norm_num)

/-- Continuity of `stdLogisticDensity`. -/
theorem continuous_stdLogisticDensity : Continuous stdLogisticDensity := by
  have hfun : stdLogisticDensity = fun x ↦ Real.sigmoid x * (1 - Real.sigmoid x) :=
    funext stdLogisticDensity_eq_sigmoid
  rw [hfun]
  fun_prop

/-- Integrability of `stdLogisticDensity` over `ℝ`. -/
theorem integrable_stdLogisticDensity : Integrable stdLogisticDensity := by
  have hfun : stdLogisticDensity = logisticPDFReal 0 1 := funext stdLogisticDensity_def
  rw [hfun]
  exact integrable_logisticPDFReal 0 1

/-- Integrability of `(stdLogisticDensity u) ^ 2` over `ℝ`. -/
theorem integrable_stdLogisticDensity_sq :
    Integrable (fun u : ℝ ↦ (stdLogisticDensity u) ^ 2) := by
  refine (integrable_stdLogisticDensity.const_mul (1 / 4 : ℝ)).mono'
    (continuous_stdLogisticDensity.pow 2).aestronglyMeasurable (.of_forall fun u ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), sq, mul_comm (1 / 4 : ℝ)]
  exact mul_le_mul_of_nonneg_left (stdLogisticDensity_le_quarter u) (stdLogisticDensity_nonneg u)

/-- Expressing `gumbelGradBit` in terms of `stdLogisticDensity`. -/
theorem gumbelGradBit_eq_stdLogisticDensity (Δ G τ : ℝ) :
    gumbelGradBit Δ G τ = (1 / τ) * stdLogisticDensity ((Δ + G) / τ) := by
  rw [gumbelGradBit_def, stdLogisticDensity_eq_sigmoid]

/-- Nonnegativity of `gumbelGradBit` for `0 ≤ τ`. -/
theorem gumbelGradBit_nonneg {Δ G τ : ℝ} (hτ : 0 ≤ τ) : 0 ≤ gumbelGradBit Δ G τ := by
  rw [gumbelGradBit_eq_stdLogisticDensity]
  exact mul_nonneg (one_div_nonneg.mpr hτ) (stdLogisticDensity_nonneg _)

/-- Uniform upper bound `gumbelGradBit Δ G τ ≤ 1 / (4 * τ)` for `0 < τ`. -/
theorem gumbelGradBit_le {Δ G τ : ℝ} (hτ : 0 < τ) :
    gumbelGradBit Δ G τ ≤ 1 / (4 * τ) := by
  rw [gumbelGradBit_eq_stdLogisticDensity]
  calc
    (1 / τ) * stdLogisticDensity ((Δ + G) / τ)
        ≤ (1 / τ) * (1 / 4) :=
          mul_le_mul_of_nonneg_left (stdLogisticDensity_le_quarter _) (one_div_nonneg.mpr hτ.le)
    _ = 1 / (4 * τ) := by ring

/-- Continuity of `G ↦ gumbelGradBit Δ G τ`. -/
theorem continuous_gumbelGradBit (Δ τ : ℝ) :
    Continuous (fun G ↦ gumbelGradBit Δ G τ) := by
  have hfun : (fun G ↦ gumbelGradBit Δ G τ) =
      fun G ↦ (1 / τ) * stdLogisticDensity ((Δ + G) / τ) :=
    funext fun G ↦ gumbelGradBit_eq_stdLogisticDensity Δ G τ
  rw [hfun]
  exact continuous_const.mul
    (continuous_stdLogisticDensity.comp ((continuous_const.add continuous_id).div_const τ))

end Definitions

/-! ### Exact First and Second Moment Integrals of the Standard Logistic Density -/

section LogisticMomentIntegrals

/-- Normalization integral $\int_{\mathbb{R}} \sigma(u)(1 - \sigma(u))\,du = 1$. -/
theorem integral_stdLogisticDensity_eq_one :
    ∫ u : ℝ, stdLogisticDensity u = 1 := by
  have hderiv : ∀ u : ℝ, HasDerivAt Real.sigmoid (stdLogisticDensity u) u := by
    intro u
    have hd := hasDerivAt_sigmoid_logisticPDFReal zero_lt_one 0 u
    simpa only [sub_zero, div_one, stdLogisticDensity_def] using hd
  have h := integral_of_hasDerivAt_of_tendsto hderiv integrable_stdLogisticDensity
    Real.tendsto_sigmoid_atBot Real.tendsto_sigmoid_atTop
  linarith

private noncomputable def stdLogisticSqPrimitive (u : ℝ) : ℝ :=
  (Real.sigmoid u) ^ 2 / 2 - (Real.sigmoid u) ^ 3 / 3

private lemma hasDerivAt_stdLogisticSqPrimitive (u : ℝ) :
    HasDerivAt stdLogisticSqPrimitive ((stdLogisticDensity u) ^ 2) u := by
  have hs := Real.hasDerivAt_sigmoid u
  have h2 : HasDerivAt (fun x ↦ (Real.sigmoid x) ^ 2 / 2)
      (((2 : ℕ) * Real.sigmoid u ^ 1 * (Real.sigmoid u * (1 - Real.sigmoid u))) / 2) u :=
    (hs.pow 2).div_const 2
  have h3 : HasDerivAt (fun x ↦ (Real.sigmoid x) ^ 3 / 3)
      (((3 : ℕ) * Real.sigmoid u ^ 2 * (Real.sigmoid u * (1 - Real.sigmoid u))) / 3) u :=
    (hs.pow 3).div_const 3
  convert h2.sub h3 using 1
  · funext x
    rfl
  · rw [stdLogisticDensity_eq_sigmoid]
    push_cast
    ring

private lemma tendsto_stdLogisticSqPrimitive_atBot :
    Tendsto stdLogisticSqPrimitive atBot (𝓝 0) := by
  have h := ((Real.tendsto_sigmoid_atBot.pow 2).div_const 2).sub
    ((Real.tendsto_sigmoid_atBot.pow 3).div_const 3)
  convert h using 2
  · rfl
  · norm_num

private lemma tendsto_stdLogisticSqPrimitive_atTop :
    Tendsto stdLogisticSqPrimitive atTop (𝓝 (1 / 6 : ℝ)) := by
  have h := ((Real.tendsto_sigmoid_atTop.pow 2).div_const 2).sub
    ((Real.tendsto_sigmoid_atTop.pow 3).div_const 3)
  convert h using 2
  · rfl
  · norm_num

/-- Second moment integral $\int_{\mathbb{R}} (\sigma(u)(1 - \sigma(u)))^2\,du = 1/6$
(Eq. `\label{eq:gumbel_moments}`, Appendix `\label{gumbel-gradient}`). -/
theorem integral_stdLogisticDensity_sq_eq_one_sixth :
    ∫ u : ℝ, (stdLogisticDensity u) ^ 2 = 1 / 6 := by
  have h := integral_of_hasDerivAt_of_tendsto hasDerivAt_stdLogisticSqPrimitive
    integrable_stdLogisticDensity_sq tendsto_stdLogisticSqPrimitive_atBot
    tendsto_stdLogisticSqPrimitive_atTop
  linarith

end LogisticMomentIntegrals

/-! ### Part 1: Deterministic Zero-Temperature Limit -/

section ZeroTemperatureLimit

/-- For $v > 0$, $\sigma(v / \tau) \to 1$ as $\tau \to 0^+$. -/
theorem tendsto_sigmoid_div_nhdsGT_zero_of_pos {v : ℝ} (hv : 0 < v) :
    Tendsto (fun τ : ℝ ↦ Real.sigmoid (v / τ)) (𝓝[>] 0) (𝓝 1) := by
  have hmul : Tendsto (fun τ : ℝ ↦ v * τ⁻¹) (𝓝[>] 0) atTop :=
    Filter.Tendsto.const_mul_atTop hv tendsto_inv_nhdsGT_zero
  have hdiv : Tendsto (fun τ : ℝ ↦ v / τ) (𝓝[>] 0) atTop := by
    simpa only [div_eq_mul_inv] using hmul
  exact Real.tendsto_sigmoid_atTop.comp hdiv

/-- For $v < 0$, $\sigma(v / \tau) \to 0$ as $\tau \to 0^+$. -/
theorem tendsto_sigmoid_div_nhdsGT_zero_of_neg {v : ℝ} (hv : v < 0) :
    Tendsto (fun τ : ℝ ↦ Real.sigmoid (v / τ)) (𝓝[>] 0) (𝓝 0) := by
  have hpos : 0 < -v := neg_pos.mpr hv
  have hmul : Tendsto (fun τ : ℝ ↦ (-v) * τ⁻¹) (𝓝[>] 0) atTop :=
    Filter.Tendsto.const_mul_atTop hpos tendsto_inv_nhdsGT_zero
  have hbot : Tendsto (fun τ : ℝ ↦ v / τ) (𝓝[>] 0) atBot := by
    have hneg := Filter.tendsto_neg_atTop_atBot.comp hmul
    simpa only [Function.comp_def, neg_mul, neg_neg, div_eq_mul_inv] using hneg
  exact Real.tendsto_sigmoid_atBot.comp hbot

/-- For every nonzero $v \in \mathbb{R}$, $\sigma(v / \tau) \to \mathbf{1}\{v > 0\}$ as
$\tau \to 0^+$. -/
theorem tendsto_sigmoid_div_nhdsGT_zero_indicator {v : ℝ} (hv : v ≠ 0) :
    Tendsto (fun τ : ℝ ↦ Real.sigmoid (v / τ)) (𝓝[>] 0)
      (𝓝 (Set.indicator (Ioi (0 : ℝ)) (fun _ ↦ (1 : ℝ)) v)) := by
  rcases lt_trichotomy v 0 with hlt | rfl | hgt
  · have hnotmem : v ∉ Ioi (0 : ℝ) := Set.notMem_Ioi.mpr hlt.le
    rw [Set.indicator_of_notMem hnotmem]
    exact tendsto_sigmoid_div_nhdsGT_zero_of_neg hlt
  · exact False.elim (hv rfl)
  · rw [Set.indicator_of_mem hgt]
    exact tendsto_sigmoid_div_nhdsGT_zero_of_pos hgt

/-- Every singleton has zero mass under the standard logistic measure. -/
theorem logisticMeasure_singleton (x : ℝ) :
    logisticMeasure 0 1 {x} = 0 := by
  rw [logisticMeasure_eq_withDensity, withDensity_apply _ (measurableSet_singleton x),
    Measure.restrict_eq_zero.mpr Real.volume_singleton, lintegral_zero_measure]

/-- **Proposition 3 (Part 1)**: If $G \sim \mathrm{Logistic}(0, 1)$, then for every finite
$\Delta \in \mathbb{R}$,
$\tilde{x}_\tau = \sigma((\Delta + G)/\tau) \to \mathbf{1}\{\Delta + G > 0\}$
almost surely as $\tau \to 0^+$. -/
theorem ae_tendsto_gumbelRelaxedBit_nhdsGT_zero {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {G : Ω → ℝ} (hG : HasLaw G (logisticMeasure 0 1) P) (Δ : ℝ) :
    ∀ᵐ ω ∂P, Tendsto (fun τ : ℝ ↦ gumbelRelaxedBit Δ (G ω) τ) (𝓝[>] 0)
      (𝓝 (Set.indicator (Ioi (0 : ℝ)) (fun _ ↦ (1 : ℝ)) (Δ + G ω))) := by
  have hne : ∀ᵐ ω ∂P, Δ + G ω ≠ 0 := by
    rw [ae_iff]
    have hset : {ω | ¬ Δ + G ω ≠ 0} = {ω | G ω = -Δ} := by
      ext ω
      simp only [Set.mem_ofPred_eq, ne_eq, not_not]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    rw [hset, hG.measure_eq (measurableSet_singleton (-Δ))]
    exact logisticMeasure_singleton (-Δ)
  filter_upwards [hne] with ω hω
  have hfun : (fun τ : ℝ ↦ gumbelRelaxedBit Δ (G ω) τ) =
      fun τ : ℝ ↦ Real.sigmoid ((Δ + G ω) / τ) :=
    funext fun τ ↦ gumbelRelaxedBit_def Δ (G ω) τ
  rw [hfun]
  exact tendsto_sigmoid_div_nhdsGT_zero_indicator hω

end ZeroTemperatureLimit

/-! ### Parts 2 & 3: First and Second Moment Asymptotics -/

section MomentAsymptotics

private lemma integral_comp_gumbel_scaling {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {G : Ω → ℝ} (hG : HasLaw G (logisticMeasure 0 1) P)
    {f : ℝ → ℝ} (hf : Continuous f) (Δ : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    ∫ ω, f ((Δ + G ω) / τ) ∂P =
      τ * ∫ u : ℝ, f u * stdLogisticDensity (τ * u - Δ) := by
  have hcomp : Continuous (fun x : ℝ ↦ f ((Δ + x) / τ)) :=
    hf.comp ((continuous_const.add continuous_id).div_const τ)
  have hlaw : ∫ ω, f ((Δ + G ω) / τ) ∂P =
      ∫ x : ℝ, f ((Δ + x) / τ) ∂(logisticMeasure 0 1) := by
    simpa [Function.comp_def] using hG.integral_comp hcomp.aestronglyMeasurable
  have hdens : ∫ x : ℝ, f ((Δ + x) / τ) ∂(logisticMeasure 0 1) =
      ∫ x : ℝ, stdLogisticDensity x * f ((Δ + x) / τ) := by
    rw [logisticMeasure_eq_withDensity]
    have hpdf : logisticPDF 0 1 = fun x ↦ ENNReal.ofReal (stdLogisticDensity x) :=
      funext fun x ↦ by rw [logisticPDF_eq_ofReal, stdLogisticDensity_def]
    rw [hpdf, integral_withDensity_ofReal continuous_stdLogisticDensity.aemeasurable
      (.of_forall stdLogisticDensity_nonneg)]
    simp [smul_eq_mul]
  have hshift : ∫ x : ℝ, stdLogisticDensity x * f ((Δ + x) / τ) =
      ∫ y : ℝ, stdLogisticDensity (y - Δ) * f (y / τ) := by
    have h := MeasureTheory.integral_sub_right_eq_self
      (μ := volume) (fun x : ℝ ↦ stdLogisticDensity x * f ((Δ + x) / τ)) Δ
    simpa only [add_sub_cancel] using h.symm
  have hscale : ∫ u : ℝ, f u * stdLogisticDensity (τ * u - Δ) =
      τ⁻¹ * ∫ y : ℝ, stdLogisticDensity (y - Δ) * f (y / τ) := by
    have h := MeasureTheory.Measure.integral_comp_mul_left
      (fun y : ℝ ↦ stdLogisticDensity (y - Δ) * f (y / τ)) τ
    have hsimp : (fun u : ℝ ↦ stdLogisticDensity (τ * u - Δ) * f ((τ * u) / τ)) =
        fun u : ℝ ↦ f u * stdLogisticDensity (τ * u - Δ) := by
      ext u
      rw [mul_div_cancel_left₀ u hτ.ne', mul_comm]
    rw [hsimp, smul_eq_mul, abs_of_pos (inv_pos.mpr hτ)] at h
    exact h
  rw [hlaw, hdens, hshift, hscale, mul_inv_cancel_left₀ hτ.ne']

private lemma tendsto_integral_mul_stdLogisticDensity_nhdsGT_zero
    {w : ℝ → ℝ} (hw_cont : Continuous w) (hw_nonneg : ∀ u, 0 ≤ w u)
    (hw_int : Integrable w) (Δ : ℝ) :
    Tendsto (fun τ : ℝ ↦ ∫ u : ℝ, w u * stdLogisticDensity (τ * u - Δ)) (𝓝[>] 0)
      (𝓝 (stdLogisticDensity (-Δ) * ∫ u : ℝ, w u)) := by
  have hmeas : ∀ᶠ τ in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable (fun u : ℝ ↦ w u * stdLogisticDensity (τ * u - Δ)) volume := by
    refine .of_forall fun τ ↦ ?_
    exact (hw_cont.mul (continuous_stdLogisticDensity.comp
      ((continuous_const.mul continuous_id).sub continuous_const))).aestronglyMeasurable
  have hbound : ∀ᶠ τ in 𝓝[>] (0 : ℝ),
      ∀ᵐ u ∂volume, ‖w u * stdLogisticDensity (τ * u - Δ)‖ ≤ w u := by
    refine .of_forall fun τ ↦ .of_forall fun u ↦ ?_
    rw [Real.norm_of_nonneg (mul_nonneg (hw_nonneg u) (stdLogisticDensity_nonneg _))]
    calc
      w u * stdLogisticDensity (τ * u - Δ)
          ≤ w u * 1 := mul_le_mul_of_nonneg_left (stdLogisticDensity_le_one _) (hw_nonneg u)
      _ = w u := mul_one _
  have hlim : ∀ᵐ u ∂volume,
      Tendsto (fun τ : ℝ ↦ w u * stdLogisticDensity (τ * u - Δ)) (𝓝[>] 0)
        (𝓝 (w u * stdLogisticDensity (-Δ))) := by
    refine .of_forall fun u ↦ ?_
    have harg : Tendsto (fun τ : ℝ ↦ τ * u - Δ) (𝓝[>] 0) (𝓝 (-Δ)) := by
      have h0 : Tendsto (fun τ : ℝ ↦ τ * u - Δ) (𝓝 (0 : ℝ)) (𝓝 (0 * u - Δ)) :=
        ((continuous_id.mul continuous_const).sub continuous_const).continuousAt.tendsto
      simpa using h0.mono_left nhdsWithin_le_nhds
    exact tendsto_const_nhds.mul (continuous_stdLogisticDensity.continuousAt.tendsto.comp harg)
  have hdct := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    w hmeas hbound hw_int hlim
  simpa [integral_mul_const, mul_comm] using hdct

/-- Exact change-of-variables representation for $\mathbb{E}[D_\tau]$ at $\tau > 0$
(Appendix `\label{gumbel-gradient}`). -/
theorem expectation_gumbelGradBit_eq {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {G : Ω → ℝ} (hG : HasLaw G (logisticMeasure 0 1) P)
    (Δ : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    ∫ ω, gumbelGradBit Δ (G ω) τ ∂P =
      ∫ u : ℝ, stdLogisticDensity u * stdLogisticDensity (τ * u - Δ) := by
  have hfun : (fun ω ↦ gumbelGradBit Δ (G ω) τ) =
      fun ω ↦ ((1 / τ) * stdLogisticDensity ((Δ + G ω) / τ)) :=
    funext fun ω ↦ gumbelGradBit_eq_stdLogisticDensity Δ (G ω) τ
  have hfcont : Continuous (fun u : ℝ ↦ (1 / τ) * stdLogisticDensity u) :=
    continuous_const.mul continuous_stdLogisticDensity
  rw [hfun, integral_comp_gumbel_scaling P hG hfcont Δ hτ]
  have hpull : ∫ u : ℝ, ((1 / τ) * stdLogisticDensity u) * stdLogisticDensity (τ * u - Δ) =
      (1 / τ) * ∫ u : ℝ, stdLogisticDensity u * stdLogisticDensity (τ * u - Δ) := by
    have hrew : (fun u : ℝ ↦ ((1 / τ) * stdLogisticDensity u) * stdLogisticDensity (τ * u - Δ)) =
        fun u : ℝ ↦ (1 / τ) * (stdLogisticDensity u * stdLogisticDensity (τ * u - Δ)) := by
      ext u
      ring
    rw [hrew, integral_const_mul]
  rw [hpull, one_div, mul_inv_cancel_left₀ hτ.ne']

/-- **Proposition 3 (Part 2)**: $\mathbb{E}[D_\tau] \to q(-\Delta)$ as $\tau \to 0^+$. -/
theorem tendsto_expectation_gumbelGradBit_nhdsGT_zero {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {G : Ω → ℝ} (hG : HasLaw G (logisticMeasure 0 1) P) (Δ : ℝ) :
    Tendsto (fun τ : ℝ ↦ ∫ ω, gumbelGradBit Δ (G ω) τ ∂P) (𝓝[>] 0)
      (𝓝 (stdLogisticDensity (-Δ))) := by
  have heq : (fun τ : ℝ ↦ ∫ ω, gumbelGradBit Δ (G ω) τ ∂P) =ᶠ[𝓝[>] 0]
      fun τ : ℝ ↦ ∫ u : ℝ, stdLogisticDensity u * stdLogisticDensity (τ * u - Δ) := by
    filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
    exact expectation_gumbelGradBit_eq P hG Δ hτ
  have hlim := tendsto_integral_mul_stdLogisticDensity_nhdsGT_zero
    continuous_stdLogisticDensity stdLogisticDensity_nonneg integrable_stdLogisticDensity Δ
  rw [integral_stdLogisticDensity_eq_one, mul_one] at hlim
  exact hlim.congr' heq.symm

/-- Exact change-of-variables representation for $\tau \mathbb{E}[D_\tau^2]$ at $\tau > 0$
(Appendix `\label{gumbel-gradient}`). -/
theorem mul_expectation_gumbelGradBit_sq_eq {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {G : Ω → ℝ} (hG : HasLaw G (logisticMeasure 0 1) P)
    (Δ : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    τ * ∫ ω, (gumbelGradBit Δ (G ω) τ) ^ 2 ∂P =
      ∫ u : ℝ, (stdLogisticDensity u) ^ 2 * stdLogisticDensity (τ * u - Δ) := by
  have hfun : (fun ω ↦ (gumbelGradBit Δ (G ω) τ) ^ 2) =
      fun ω ↦ ((1 / τ) * stdLogisticDensity ((Δ + G ω) / τ)) ^ 2 :=
    funext fun ω ↦ by rw [gumbelGradBit_eq_stdLogisticDensity]
  have hfcont : Continuous (fun u : ℝ ↦ ((1 / τ) * stdLogisticDensity u) ^ 2) :=
    (continuous_const.mul continuous_stdLogisticDensity).pow 2
  rw [hfun, integral_comp_gumbel_scaling P hG hfcont Δ hτ]
  have hpull :
      ∫ u : ℝ, ((1 / τ) * stdLogisticDensity u) ^ 2 * stdLogisticDensity (τ * u - Δ) =
        (1 / τ) ^ 2 * ∫ u : ℝ, (stdLogisticDensity u) ^ 2 * stdLogisticDensity (τ * u - Δ) := by
    have hrew :
        (fun u : ℝ ↦ ((1 / τ) * stdLogisticDensity u) ^ 2 * stdLogisticDensity (τ * u - Δ)) =
          fun u : ℝ ↦
            (1 / τ) ^ 2 * ((stdLogisticDensity u) ^ 2 * stdLogisticDensity (τ * u - Δ)) := by
      ext u
      ring
    rw [hrew, integral_const_mul]
  rw [hpull]
  have hcancel : τ * (τ * (1 / τ) ^ 2) = 1 := by
    field_simp [hτ.ne']
  calc
    τ * (τ * ((1 / τ) ^ 2 *
        ∫ u : ℝ, (stdLogisticDensity u) ^ 2 * stdLogisticDensity (τ * u - Δ)))
        = (τ * (τ * (1 / τ) ^ 2)) *
            ∫ u : ℝ, (stdLogisticDensity u) ^ 2 * stdLogisticDensity (τ * u - Δ) := by ring
    _ = ∫ u : ℝ, (stdLogisticDensity u) ^ 2 * stdLogisticDensity (τ * u - Δ) := by
          rw [hcancel, one_mul]

/-- Limit $\tau \mathbb{E}[D_\tau^2] \to q(-\Delta)/6$ as $\tau \to 0^+$. -/
theorem tendsto_mul_expectation_gumbelGradBit_sq_nhdsGT_zero {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {G : Ω → ℝ} (hG : HasLaw G (logisticMeasure 0 1) P) (Δ : ℝ) :
    Tendsto (fun τ : ℝ ↦ τ * ∫ ω, (gumbelGradBit Δ (G ω) τ) ^ 2 ∂P) (𝓝[>] 0)
      (𝓝 (stdLogisticDensity (-Δ) / 6)) := by
  have heq : (fun τ : ℝ ↦ τ * ∫ ω, (gumbelGradBit Δ (G ω) τ) ^ 2 ∂P) =ᶠ[𝓝[>] 0]
      fun τ : ℝ ↦ ∫ u : ℝ, (stdLogisticDensity u) ^ 2 * stdLogisticDensity (τ * u - Δ) := by
    filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
    exact mul_expectation_gumbelGradBit_sq_eq P hG Δ hτ
  have hwcont : Continuous (fun u : ℝ ↦ (stdLogisticDensity u) ^ 2) :=
    continuous_stdLogisticDensity.pow 2
  have hlim := tendsto_integral_mul_stdLogisticDensity_nhdsGT_zero
    hwcont (fun u ↦ sq_nonneg _) integrable_stdLogisticDensity_sq Δ
  rw [integral_stdLogisticDensity_sq_eq_one_sixth, mul_one_div] at hlim
  exact hlim.congr' heq.symm

/-- **Proposition 3 (Part 3)**: $\mathbb{E}[D_\tau^2] = \frac{q(-\Delta)}{6\tau} + o(\tau^{-1})$
as $\tau \to 0^+$. -/
theorem expectation_gumbelGradBit_sq_isLittleO {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {G : Ω → ℝ} (hG : HasLaw G (logisticMeasure 0 1) P) (Δ : ℝ) :
    (fun τ : ℝ ↦ (∫ ω, (gumbelGradBit Δ (G ω) τ) ^ 2 ∂P) -
      stdLogisticDensity (-Δ) / (6 * τ)) =o[𝓝[>] 0] (fun τ : ℝ ↦ τ⁻¹) := by
  set c := stdLogisticDensity (-Δ) / 6 with hc_def
  have hsub : Tendsto (fun τ : ℝ ↦ τ * (∫ ω, (gumbelGradBit Δ (G ω) τ) ^ 2 ∂P) - c)
      (𝓝[>] 0) (𝓝 0) := by
    have h := (tendsto_mul_expectation_gumbelGradBit_sq_nhdsGT_zero P hG Δ).sub_const c
    rwa [← hc_def, sub_self] at h
  have ho1 : (fun τ : ℝ ↦ τ * (∫ ω, (gumbelGradBit Δ (G ω) τ) ^ 2 ∂P) - c) =o[𝓝[>] 0]
      (fun _ : ℝ ↦ (1 : ℝ)) :=
    (Asymptotics.isLittleO_one_iff ℝ).mpr hsub
  have ho_inv : (fun τ : ℝ ↦ (τ * (∫ ω, (gumbelGradBit Δ (G ω) τ) ^ 2 ∂P) - c) * τ⁻¹) =o[𝓝[>] 0]
      (fun τ : ℝ ↦ (1 : ℝ) * τ⁻¹) :=
    ho1.mul_isBigO (Asymptotics.isBigO_refl (fun τ : ℝ ↦ τ⁻¹) (𝓝[>] 0))
  refine ho_inv.congr' ?_ (.of_forall fun _ ↦ one_mul _)
  filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
  have hτ0 : τ ≠ 0 := hτ.ne'
  simp only [c]
  field_simp [hτ0]

end MomentAsymptotics

/-! ### Part 4: Variance Asymptotic $\mathrm{Var}(D_\tau) = \Theta(\tau^{-1})$ -/

section VarianceAsymptotic

/-- Square-integrability of $D_\tau$ for every $\tau > 0$ when
$G \sim \mathrm{Logistic}(0, 1)$. -/
theorem memLp_gumbelGradBit_two {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {G : Ω → ℝ} (hG : HasLaw G (logisticMeasure 0 1) P)
    (Δ : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    MemLp (fun ω ↦ gumbelGradBit Δ (G ω) τ) 2 P := by
  have : IsProbabilityMeasure (logisticMeasure 0 1) :=
    isProbabilityMeasure_logisticMeasure zero_lt_one 0
  have : IsProbabilityMeasure P := hG.isProbabilityMeasure
  have hmeas : AEStronglyMeasurable (fun ω ↦ gumbelGradBit Δ (G ω) τ) P :=
    (continuous_gumbelGradBit Δ τ).aestronglyMeasurable.comp_aemeasurable hG.aemeasurable
  refine MemLp.of_bound hmeas (1 / (4 * τ)) (.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (gumbelGradBit_nonneg hτ.le)]
  exact gumbelGradBit_le hτ

/-- Rescaled variance limit $\tau \mathrm{Var}(D_\tau) \to q(-\Delta)/6$ as $\tau \to 0^+$. -/
theorem tendsto_mul_variance_gumbelGradBit_nhdsGT_zero {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {G : Ω → ℝ} (hG : HasLaw G (logisticMeasure 0 1) P) (Δ : ℝ) :
    Tendsto (fun τ : ℝ ↦ τ * variance (fun ω ↦ gumbelGradBit Δ (G ω) τ) P) (𝓝[>] 0)
      (𝓝 (stdLogisticDensity (-Δ) / 6)) := by
  have : IsProbabilityMeasure (logisticMeasure 0 1) :=
    isProbabilityMeasure_logisticMeasure zero_lt_one 0
  have : IsProbabilityMeasure P := hG.isProbabilityMeasure
  have heq : (fun τ : ℝ ↦ τ * variance (fun ω ↦ gumbelGradBit Δ (G ω) τ) P) =ᶠ[𝓝[>] 0]
      fun τ : ℝ ↦ τ * (∫ ω, (gumbelGradBit Δ (G ω) τ) ^ 2 ∂P) -
        τ * (∫ ω, gumbelGradBit Δ (G ω) τ ∂P) ^ 2 := by
    filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
    rw [variance_eq_sub (memLp_gumbelGradBit_two P hG Δ hτ)]
    simp only [Pi.pow_apply]
    ring
  have h2 := tendsto_mul_expectation_gumbelGradBit_sq_nhdsGT_zero P hG Δ
  have h1 := tendsto_expectation_gumbelGradBit_nhdsGT_zero P hG Δ
  have h0 : Tendsto (fun τ : ℝ ↦ τ) (𝓝[>] 0) (𝓝 0) :=
    (continuous_id.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have h1_sq : Tendsto (fun τ : ℝ ↦ τ * (∫ ω, gumbelGradBit Δ (G ω) τ ∂P) ^ 2) (𝓝[>] 0)
      (𝓝 (0 * (stdLogisticDensity (-Δ)) ^ 2)) :=
    h0.mul (h1.pow 2)
  rw [zero_mul] at h1_sq
  have hdiff : Tendsto (fun τ : ℝ ↦ τ * (∫ ω, (gumbelGradBit Δ (G ω) τ) ^ 2 ∂P) -
      τ * (∫ ω, gumbelGradBit Δ (G ω) τ ∂P) ^ 2) (𝓝[>] 0)
      (𝓝 (stdLogisticDensity (-Δ) / 6 - 0)) :=
    h2.sub h1_sq
  rw [sub_zero] at hdiff
  exact hdiff.congr' heq.symm

/-- **Proposition 3 (Part 4)**: $\mathrm{Var}(D_\tau) = \Theta(\tau^{-1})$ as $\tau \to 0^+$. -/
theorem variance_gumbelGradBit_isTheta {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {G : Ω → ℝ} (hG : HasLaw G (logisticMeasure 0 1) P) (Δ : ℝ) :
    (fun τ : ℝ ↦ variance (fun ω ↦ gumbelGradBit Δ (G ω) τ) P) =Θ[𝓝[>] 0]
      (fun τ : ℝ ↦ τ⁻¹) := by
  set c := stdLogisticDensity (-Δ) / 6 with hc_def
  have hc : 0 < c := div_pos (stdLogisticDensity_pos (-Δ)) (by norm_num)
  have hlim : Tendsto (fun τ : ℝ ↦ τ * variance (fun ω ↦ gumbelGradBit Δ (G ω) τ) P)
      (𝓝[>] 0) (𝓝 c) := by
    rw [hc_def]
    exact tendsto_mul_variance_gumbelGradBit_nhdsGT_zero P hG Δ
  have hev_mem : ∀ᶠ τ in 𝓝[>] (0 : ℝ),
      τ * variance (fun ω ↦ gumbelGradBit Δ (G ω) τ) P ∈ Ioo (c / 2) (2 * c) :=
    hlim.eventually (Ioo_mem_nhds (by linarith) (by linarith))
  have hev_bounds : ∀ᶠ τ in 𝓝[>] (0 : ℝ),
      (c / 2) * τ⁻¹ ≤ variance (fun ω ↦ gumbelGradBit Δ (G ω) τ) P ∧
        variance (fun ω ↦ gumbelGradBit Δ (G ω) τ) P ≤ (2 * c) * τ⁻¹ := by
    filter_upwards [self_mem_nhdsWithin, hev_mem] with τ (hτ : 0 < τ) ⟨hlo, hhi⟩
    refine ⟨?_, ?_⟩
    · rw [← div_eq_mul_inv, div_le_iff₀ hτ, mul_comm]
      exact hlo.le
    · rw [← div_eq_mul_inv, le_div_iff₀ hτ, mul_comm]
      exact hhi.le
  refine ⟨Asymptotics.IsBigO.of_bound (2 * c) ?_, Asymptotics.IsBigO.of_bound (2 / c) ?_⟩
  · filter_upwards [self_mem_nhdsWithin, hev_bounds] with τ (hτ : 0 < τ) ⟨_, hhi⟩
    rw [Real.norm_of_nonneg (variance_nonneg _ _), Real.norm_of_nonneg (inv_nonneg.mpr hτ.le)]
    exact hhi
  · filter_upwards [self_mem_nhdsWithin, hev_bounds] with τ (hτ : 0 < τ) ⟨hlo, _⟩
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hτ.le), Real.norm_of_nonneg (variance_nonneg _ _)]
    calc
      τ⁻¹ = (2 / c) * ((c / 2) * τ⁻¹) := by field_simp [hc.ne']
      _ ≤ (2 / c) * variance (fun ω ↦ gumbelGradBit Δ (G ω) τ) P :=
            mul_le_mul_of_nonneg_left hlo (by positivity)

end VarianceAsymptotic

/-! ### Complete Proposition 3 and Concrete Non-Vacuity Witness -/

section Proposition3

/-- **Proposition 3 (Low-temperature Gumbel--softmax)**: For any standard logistic variable
$G \sim \mathrm{Logistic}(0, 1)$ and finite logit difference $\Delta \in \mathbb{R}$,
as $\tau \to 0^+$:
1. $\tilde{x}_\tau = \sigma((\Delta + G)/\tau) \to \mathbf{1}\{\Delta + G > 0\}$ almost surely,
2. $\mathbb{E}[D_\tau] \to q(-\Delta)$,
3. $\mathbb{E}[D_\tau^2] = \frac{q(-\Delta)}{6\tau} + o(\tau^{-1})$, and
4. $\mathrm{Var}(D_\tau) = \Theta(\tau^{-1})$. -/
theorem lowTempGumbelSoftmax_asymptotics {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {G : Ω → ℝ} (hG : HasLaw G (logisticMeasure 0 1) P) (Δ : ℝ) :
    (∀ᵐ ω ∂P, Tendsto (fun τ : ℝ ↦ gumbelRelaxedBit Δ (G ω) τ) (𝓝[>] 0)
      (𝓝 (Set.indicator (Ioi (0 : ℝ)) (fun _ ↦ (1 : ℝ)) (Δ + G ω)))) ∧
    Tendsto (fun τ : ℝ ↦ ∫ ω, gumbelGradBit Δ (G ω) τ ∂P) (𝓝[>] 0)
      (𝓝 (stdLogisticDensity (-Δ))) ∧
    ((fun τ : ℝ ↦ (∫ ω, (gumbelGradBit Δ (G ω) τ) ^ 2 ∂P) -
      stdLogisticDensity (-Δ) / (6 * τ)) =o[𝓝[>] 0] (fun τ : ℝ ↦ τ⁻¹)) ∧
    ((fun τ : ℝ ↦ variance (fun ω ↦ gumbelGradBit Δ (G ω) τ) P) =Θ[𝓝[>] 0]
      (fun τ : ℝ ↦ τ⁻¹)) :=
  ⟨ae_tendsto_gumbelRelaxedBit_nhdsGT_zero P hG Δ,
   tendsto_expectation_gumbelGradBit_nhdsGT_zero P hG Δ,
   expectation_gumbelGradBit_sq_isLittleO P hG Δ,
   variance_gumbelGradBit_isTheta P hG Δ⟩

/-- **Proposition 3 specialized to independent Gumbel noises**: For independent standard Gumbel
variables $g_0, g_1 \sim \mathrm{Gumbel}(0, 1)$ with $G = g_1 - g_0 \sim \mathrm{Logistic}(0, 1)$
and logits $\ell_0, \ell_1 \in \mathbb{R}$ ($\Delta = \ell_1 - \ell_0$), the binary
Gumbel--softmax variable `gumbelSoftmaxBit l₀ l₁ (g₀ ω) (g₁ ω) τ` and its logit-difference
derivative `gumbelGradBit (l₁ - l₀) (g₁ ω - g₀ ω) τ` satisfy all four asymptotic limits of
`\label{prop:gumbel-gradient}` as $\tau \to 0^+$. -/
theorem lowTempGumbelSoftmax_asymptotics_of_indepGumbel {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {g₀ g₁ : Ω → ℝ}
    (hg₀ : HasLaw g₀ (gumbelMeasure 0 1) P) (hg₁ : HasLaw g₁ (gumbelMeasure 0 1) P)
    (hindep : IndepFun g₁ g₀ P) (l₀ l₁ : ℝ) :
    (∀ᵐ ω ∂P, Tendsto (fun τ : ℝ ↦ gumbelSoftmaxBit l₀ l₁ (g₀ ω) (g₁ ω) τ) (𝓝[>] 0)
      (𝓝 (Set.indicator (Ioi (0 : ℝ)) (fun _ ↦ (1 : ℝ)) ((l₁ - l₀) + (g₁ ω - g₀ ω))))) ∧
    Tendsto (fun τ : ℝ ↦ ∫ ω, gumbelGradBit (l₁ - l₀) (g₁ ω - g₀ ω) τ ∂P) (𝓝[>] 0)
      (𝓝 (stdLogisticDensity (-(l₁ - l₀)))) ∧
    ((fun τ : ℝ ↦ (∫ ω, (gumbelGradBit (l₁ - l₀) (g₁ ω - g₀ ω) τ) ^ 2 ∂P) -
      stdLogisticDensity (-(l₁ - l₀)) / (6 * τ)) =o[𝓝[>] 0] (fun τ : ℝ ↦ τ⁻¹)) ∧
    ((fun τ : ℝ ↦ variance (fun ω ↦ gumbelGradBit (l₁ - l₀) (g₁ ω - g₀ ω) τ) P) =Θ[𝓝[>] 0]
      (fun τ : ℝ ↦ τ⁻¹)) := by
  have hG : HasLaw (fun ω ↦ g₁ ω - g₀ ω) (logisticMeasure 0 1) P := by
    simpa [sub_self] using hindep.hasLaw_sub_gumbelMeasure zero_lt_one hg₁ hg₀
  obtain ⟨h1, h2, h3, h4⟩ := lowTempGumbelSoftmax_asymptotics P hG (l₁ - l₀)
  refine ⟨?_, h2, h3, h4⟩
  filter_upwards [h1] with ω hω
  simpa only [gumbelSoftmaxBit_eq_gumbelRelaxedBit] using hω

/-- Concrete intended-domain non-vacuity witness: on $\Omega = \mathbb{R} \times \mathbb{R}$
equipped with the product Gumbel probability measure $\mathrm{Gumbel}(0, 1) \otimes
\mathrm{Gumbel}(0, 1)$, the coordinate projections $g_0(x, y) = x$ and $g_1(x, y) = y$ are
independent standard Gumbel random variables whose difference $G(x, y) = y - x$ has law
$\mathrm{Logistic}(0, 1)$. -/
theorem exists_nontrivial_gumbel_pair_witness :
    ∃ (P : Measure (ℝ × ℝ)) (g₀ g₁ : ℝ × ℝ → ℝ),
      IsProbabilityMeasure P ∧
      HasLaw g₀ (gumbelMeasure 0 1) P ∧
      HasLaw g₁ (gumbelMeasure 0 1) P ∧
      IndepFun g₁ g₀ P ∧
      HasLaw (fun ω ↦ g₁ ω - g₀ ω) (logisticMeasure 0 1) P := by
  let μ := gumbelMeasure 0 1
  have : IsProbabilityMeasure μ := isProbabilityMeasure_gumbelMeasure zero_lt_one 0
  let P : Measure (ℝ × ℝ) := μ.prod μ
  have hg₀ : HasLaw Prod.fst μ P :=
    { aemeasurable := measurable_fst.aemeasurable
      map_eq := by simp [P] }
  have hg₁ : HasLaw Prod.snd μ P :=
    { aemeasurable := measurable_snd.aemeasurable
      map_eq := by simp [P] }
  have hindep : IndepFun Prod.snd Prod.fst P :=
    (indepFun_iff_hasLaw_prodMk_prod hg₁ hg₀).mpr
      { aemeasurable := (measurable_snd.prodMk measurable_fst).aemeasurable
        map_eq := by
          change Measure.map Prod.swap (μ.prod μ) = μ.prod μ
          exact Measure.prod_swap (μ := μ) (ν := μ) }
  have hG : HasLaw (fun ω : ℝ × ℝ ↦ Prod.snd ω - Prod.fst ω) (logisticMeasure 0 1) P := by
    simpa [sub_self] using hindep.hasLaw_sub_gumbelMeasure zero_lt_one hg₁ hg₀
  exact ⟨P, Prod.fst, Prod.snd, inferInstance, hg₀, hg₁, hindep, hG⟩

end Proposition3

end Papers.arxiv_2610_02528
