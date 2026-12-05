module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Salez, "Hyper-contractivity and
   entropy decay in discrete time", arXiv:2602.17305 (v1), https://arxiv.org/abs/2602.17305.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.PotentialTheory
public import PaperLib.Probability.MarkovProcess.PoissonSemigroup
public import Mathlib.InformationTheory.KullbackLeibler.Basic

import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Measure-Preserving Transition Kernels, Adjoint Duality, and Contraction Estimates

This module formalizes the measure-preserving Markov kernel infrastructure, $L^p(\pi)$ Banach
contraction operators, Radon–Nikodym adjoint operators $T^\star$, pushforward density formulas,
and one-step hyper-contractivity and Kullback–Leibler entropy contraction predicates on an
arbitrary measurable space $(X, \mathcal{A})$ under standard Lean axioms, following Justin
Salez, *"Hyper-contractivity and entropy decay in discrete time"* (`arXiv:2602.17305v1`).

All declarations live inside `namespace Papers.«arxiv-2602.17305»`.

## Main declarations

* `Papers.«arxiv-2602.17305».absolutelyContinuous_bind`: preservation of absolute continuity
  $\mu \ll \pi \implies \mu T \ll \pi$ under a $\pi$-invariant transition kernel $T$.
* `Papers.«arxiv-2602.17305».markovStepOp_eq_toReal_transitionOp_sub`,
  `Papers.«arxiv-2602.17305».exp_markovStepOp_le_markovStepOp_exp`,
  `Papers.«arxiv-2602.17305».exp_markovStepOp_le_of_isBoundedMeasurable`: signed positive/negative
  decomposition of `markovStepOp` via `Kernel.transitionOp` and pointwise exponential Jensen
  inequalities $e^{T h} \le T(e^h)$.
* `Papers.«arxiv-2602.17305».ae_integrable_of_integrable`,
  `Papers.«arxiv-2602.17305».aestronglyMeasurable_markovStepOp`,
  `Papers.«arxiv-2602.17305».integrable_markovStepOp`,
  `Papers.«arxiv-2602.17305».integral_markovStepOp`,
  `Papers.«arxiv-2602.17305».eLpNorm_markovStepOp_le`,
  `Papers.«arxiv-2602.17305».memLp_markovStepOp`,
  `Papers.«arxiv-2602.17305».rpow_integral_abs_markovStepOp_le`: $L^p(\pi)$ measurability,
  integrability, expectation invariance, and norm contractivity of $T$ for $1 \le p \le \infty$.
* `Papers.«arxiv-2602.17305».lpOp`,
  `Papers.«arxiv-2602.17305».coeFn_lpOp`,
  `Papers.«arxiv-2602.17305».norm_lpOp_le_one`,
  `Papers.«arxiv-2602.17305».norm_lpOp_eq_one`: continuous linear contraction operator on
  $L^p(\pi)$ with operator norm $\|T\|_{p \to p} = 1$ on probability spaces.
* `Papers.«arxiv-2602.17305».adjointOp`: Radon–Nikodym adjoint operator $T^\star$ on signed
  functions, together with `Papers.«arxiv-2602.17305».integrable_adjointOp`,
  `Papers.«arxiv-2602.17305».norm_adjointOp_le`,
  `Papers.«arxiv-2602.17305».integral_adjointOp`, pushforward density identifications
  `Papers.«arxiv-2602.17305».rnDeriv_bind_ae_eq_adjointOp`,
  `Papers.«arxiv-2602.17305».toReal_rnDeriv_bind_ae_eq_adjointOp`,
  `Papers.«arxiv-2602.17305».bind_eq_withDensity_adjointOp`,
  `Papers.«arxiv-2602.17305».bind_real_apply_eq_integral_markovStepOp`,
  `Papers.«arxiv-2602.17305».bind_real_apply_eq_integral_adjointOp`, expectation duality
  `Papers.«arxiv-2602.17305».integral_mul_adjointOp_eq_integral_mul_markovStepOp` and
  `Papers.«arxiv-2602.17305».integral_mul_adjointOp_of_isBoundedMeasurable`, and
  self-adjointness `Papers.«arxiv-2602.17305».adjointOp_ae_eq_markovStepOp_of_isReversible`.
* `Papers.«arxiv-2602.17305».IsHypercontractive`,
  `Papers.«arxiv-2602.17305».isHypercontractive_iff_rpow_integral`,
  `Papers.«arxiv-2602.17305».isHypercontractive_self`,
  `Papers.«arxiv-2602.17305».isHypercontractive_iff_exists_clm_norm_le_one`: one-step
  $(p \to q)$-hyper-contractivity $\|T f\|_q \le \|f\|_p$ and its equivalence with $\|T\|_{p \to q}
  \le 1$.
* `Papers.«arxiv-2602.17305».HasEntropyContraction`,
  `Papers.«arxiv-2602.17305».hasEntropyContraction_iff_toReal`,
  `Papers.«arxiv-2602.17305».hasEntropyContraction_one`,
  `Papers.«arxiv-2602.17305».klDiv_prob_eq_of_ac`,
  `Papers.«arxiv-2602.17305».toReal_klDiv_prob_of_ac`: one-step relative-entropy contraction
  $\mathrm{H}(\mu T \mid \pi) \le \theta\,\mathrm{H}(\mu \mid \pi)$, data-processing contraction at
  $\theta = 1$, and probability-measure Kullback–Leibler formulas.

## Source correspondence

* `\label{def:muT}` (`draft.tex`, Section 1, lines 28–37): `MeasureTheory.Measure.bind`,
  `ProbabilityTheory.Kernel.Invariant`,
  `Papers.«arxiv-2602.17305».absolutelyContinuous_bind`.
* `\label{def:T}` (`draft.tex`, Section 1, lines 40–48, and Section 3, line 152):
  `Papers.«arxiv-2602.17305».markovStepOp_eq_toReal_transitionOp_sub`,
  `Papers.«arxiv-2602.17305».exp_markovStepOp_le_markovStepOp_exp`,
  `Papers.«arxiv-2602.17305».exp_of_isBoundedMeasurable`,
  `Papers.«arxiv-2602.17305».exp_markovStepOp_le_of_isBoundedMeasurable`,
  `Papers.«arxiv-2602.17305».ae_integrable_of_integrable`,
  `Papers.«arxiv-2602.17305».aestronglyMeasurable_markovStepOp`,
  `Papers.«arxiv-2602.17305».integrable_markovStepOp`,
  `Papers.«arxiv-2602.17305».integral_markovStepOp`,
  `Papers.«arxiv-2602.17305».eLpNorm_markovStepOp_le`,
  `Papers.«arxiv-2602.17305».memLp_markovStepOp`,
  `Papers.«arxiv-2602.17305».rpow_integral_abs_markovStepOp_le`,
  `Papers.«arxiv-2602.17305».lpOp`,
  `Papers.«arxiv-2602.17305».coeFn_lpOp`,
  `Papers.«arxiv-2602.17305».norm_lpOp_le_one`,
  `Papers.«arxiv-2602.17305».norm_lpOp_eq_one`.
* `\label{def:adjoint}` (`draft.tex`, Section 3, lines 129–148):
  `Papers.«arxiv-2602.17305».adjointOp`, `Papers.«arxiv-2602.17305».adjointOp_def`,
  `Papers.«arxiv-2602.17305».adjointOp_apply`,
  `Papers.«arxiv-2602.17305».adjointOp_ae_eq_toReal_rnDeriv_sub`,
  `Papers.«arxiv-2602.17305».measurable_adjointOp`,
  `Papers.«arxiv-2602.17305».adjointOp_zero`, `Papers.«arxiv-2602.17305».adjointOp_neg`,
  `Papers.«arxiv-2602.17305».adjointOp_nonneg_of_nonneg`,
  `Papers.«arxiv-2602.17305».adjointOp_nonneg_of_ae_nonneg`,
  `Papers.«arxiv-2602.17305».adjointOp_congr_of_ae_eq`,
  `Papers.«arxiv-2602.17305».adjointOp_congr_ae`,
  `Papers.«arxiv-2602.17305».integrable_adjointOp`,
  `Papers.«arxiv-2602.17305».norm_adjointOp_le`,
  `Papers.«arxiv-2602.17305».integral_adjointOp`,
  `Papers.«arxiv-2602.17305».rnDeriv_bind_ae_eq_adjointOp`,
  `Papers.«arxiv-2602.17305».toReal_rnDeriv_bind_ae_eq_adjointOp`,
  `Papers.«arxiv-2602.17305».bind_eq_withDensity_adjointOp`,
  `Papers.«arxiv-2602.17305».bind_real_apply_eq_integral_adjointOp`,
  `Papers.«arxiv-2602.17305».bind_real_apply_eq_integral_markovStepOp`,
  `Papers.«arxiv-2602.17305».integrable_mul_adjointOp`,
  `Papers.«arxiv-2602.17305».integrable_mul_markovStepOp`,
  `Papers.«arxiv-2602.17305».integral_mul_adjointOp_eq_integral_mul_markovStepOp`,
  `Papers.«arxiv-2602.17305».integrable_mul_adjointOp_of_isBoundedMeasurable`,
  `Papers.«arxiv-2602.17305».integrable_mul_markovStepOp_of_isBoundedMeasurable`,
  `Papers.«arxiv-2602.17305».integral_mul_adjointOp_of_isBoundedMeasurable`,
  `Papers.«arxiv-2602.17305».adjointOp_const_ae`,
  `Papers.«arxiv-2602.17305».adjointOp_const_mul_ae`,
  `Papers.«arxiv-2602.17305».adjointOp_add_ae`,
  `Papers.«arxiv-2602.17305».map_swap_compProd_eq_of_isReversible`,
  `Papers.«arxiv-2602.17305».adjointOp_ae_eq_markovStepOp_of_isReversible`.
* `\label{def:hyper-contractivity}` (`draft.tex`, Abstract and Section 1, lines 49–53):
  `Papers.«arxiv-2602.17305».IsHypercontractive`,
  `Papers.«arxiv-2602.17305».isHypercontractive_def`,
  `Papers.«arxiv-2602.17305».isHypercontractive_iff`,
  `Papers.«arxiv-2602.17305».isHypercontractive_self`,
  `Papers.«arxiv-2602.17305».isHypercontractive_iff_rpow_integral`,
  `Papers.«arxiv-2602.17305».isHypercontractive_iff_exists_clm_norm_le_one`.
* `\label{def:entropycontraction}` (`draft.tex`, Section 1, lines 56–70):
  `Papers.«arxiv-2602.17305».HasEntropyContraction`,
  `Papers.«arxiv-2602.17305».hasEntropyContraction_def`,
  `Papers.«arxiv-2602.17305».hasEntropyContraction_iff`,
  `Papers.«arxiv-2602.17305».hasEntropyContraction_iff_toReal`,
  `Papers.«arxiv-2602.17305».hasEntropyContraction_one`,
  `Papers.«arxiv-2602.17305».klDiv_prob_eq_of_ac`,
  `Papers.«arxiv-2602.17305».toReal_klDiv_prob_of_ac`.
-/

@[expose] public section

namespace Papers.arxiv_2602_17305

open Filter Function InformationTheory MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

/-! ### 1. Bounded measurable exponentials and pointwise Jensen inequalities -/

section BoundedExponential

variable {X : Type*} [MeasurableSpace X]

/-- Pointwise exponential of a bounded measurable real observable is bounded and measurable. -/
theorem exp_of_isBoundedMeasurable {h : X → ℝ} (hh : IsBoundedMeasurable h) :
    IsBoundedMeasurable (fun x ↦ Real.exp (h x)) := by
  rw [isBoundedMeasurable_iff] at hh ⊢
  rcases hh with ⟨hm, M, hM⟩
  refine ⟨hm.exp, Real.exp M, fun x ↦ ?_⟩
  rw [abs_of_pos (Real.exp_pos (h x))]
  exact Real.exp_le_exp.mpr ((le_abs_self (h x)).trans (hM x))

/-- Indicator of a measurable set by `1 : X → ℝ` is bounded and measurable. -/
private lemma isBoundedMeasurable_indicator_one {A : Set X} (hA : MeasurableSet A) :
    IsBoundedMeasurable (A.indicator (1 : X → ℝ)) := by
  rw [isBoundedMeasurable_iff]
  refine ⟨measurable_const.indicator hA, 1, fun x ↦ ?_⟩
  by_cases hx : x ∈ A <;> simp [hx]

/-- For a $T(x, \cdot)$-integrable observable $f : X \to \mathbb{R}$, the Bochner transition
expectation `markovStepOp T f x` equals the difference of the extended transition expectations
`Kernel.transitionOp` of the positive and negative parts of $f$. -/
theorem markovStepOp_eq_toReal_transitionOp_sub {T : Kernel X X} {f : X → ℝ} {x : X}
    (hf : Integrable f (T x)) :
    markovStepOp T f x =
      (T.transitionOp (fun y ↦ ENNReal.ofReal (f y)) x).toReal -
        (T.transitionOp (fun y ↦ ENNReal.ofReal (-f y)) x).toReal := by
  rw [markovStepOp_apply, Kernel.transitionOp_apply, Kernel.transitionOp_apply,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf]

/-- **Exponential Jensen inequality for a Markov kernel.** If $h$ and $e^h$ are integrable with
respect to $T(x, \cdot)$, then $e^{(T h)(x)} \le (T e^h)(x)$. -/
theorem exp_markovStepOp_le_markovStepOp_exp {T : Kernel X X} [IsMarkovKernel T] {h : X → ℝ}
    {x : X} (hh : Integrable h (T x)) (hexp : Integrable (fun y ↦ Real.exp (h y)) (T x)) :
    Real.exp (markovStepOp T h x) ≤ markovStepOp T (fun y ↦ Real.exp (h y)) x := by
  rw [markovStepOp_apply, markovStepOp_apply]
  exact convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (ae_of_all _ fun _ ↦ mem_univ _) hh hexp

/-- For any bounded measurable observable $h : X \to \mathbb{R}$ and Markov kernel $T$,
$e^{(T h)(x)} \le (T e^h)(x)$ holds at every state $x \in X$. -/
theorem exp_markovStepOp_le_of_isBoundedMeasurable {h : X → ℝ}
    (hh : IsBoundedMeasurable h) (T : Kernel X X) [IsMarkovKernel T] (x : X) :
    Real.exp (markovStepOp T h x) ≤ markovStepOp T (fun y ↦ Real.exp (h y)) x :=
  exp_markovStepOp_le_markovStepOp_exp hh.integrable_finite
    (exp_of_isBoundedMeasurable hh).integrable_finite

end BoundedExponential

/-! ### 2. Measure pushforward, stationarity, and $L^p(\pi)$ Banach contraction -/

section StationarityAndExpectation

variable {X : Type*} [MeasurableSpace X] {T : Kernel X X} {π μ : Measure X}

/-- Pushing forward a measure $\mu \ll \pi$ along a $\pi$-invariant transition kernel $T$
preserves absolute continuity with respect to $\pi$. -/
theorem absolutelyContinuous_bind (hT : T.Invariant π) (hμπ : μ ≪ π) :
    μ.bind T ≪ π :=
  hT.def ▸ hμπ.comp_right T

/-- If $T$ preserves $\pi$ and $f \in L^1(\pi)$, then $f$ is integrable with respect to
$T(x, \cdot)$ for $\pi$-almost every $x$. -/
theorem ae_integrable_of_integrable (hT : T.Invariant π) {f : X → ℝ}
    (hf : Integrable f π) : ∀ᵐ x ∂π, Integrable f (T x) :=
  Measure.ae_integrable_of_integrable_comp (hT.def.symm ▸ hf)

/-- If $T$ preserves $\pi$ and $f$ is $\pi$-almost everywhere strongly measurable, then
`markovStepOp T f` is $\pi$-almost everywhere strongly measurable. -/
theorem aestronglyMeasurable_markovStepOp (hT : T.Invariant π) {f : X → ℝ}
    (hf : AEStronglyMeasurable f π) : AEStronglyMeasurable (markovStepOp T f) π := by
  have hf' : AEStronglyMeasurable f ((T ∘ₖ Kernel.const Unit π) ()) := by
    rwa [← Measure.comp_eq_comp_const_apply, hT.def]
  simpa only [Kernel.const_apply, markovStepOp_def] using hf'.integral_kernel_comp

/-- If $T$ preserves $\pi$ and $f \in L^1(\pi)$, then `markovStepOp T f` is $\pi$-integrable. -/
theorem integrable_markovStepOp (hT : T.Invariant π) {f : X → ℝ}
    (hf : Integrable f π) : Integrable (markovStepOp T f) π := by
  have hf' : Integrable f ((T ∘ₖ Kernel.const Unit π) ()) := by
    rwa [← Measure.comp_eq_comp_const_apply, hT.def]
  simpa only [Kernel.const_apply, markovStepOp_def] using hf'.integral_comp

/-- **Stationary expectation identity.** If $T$ preserves $\pi$ and $f \in L^1(\pi)$, then
$\int (T f)\,\mathrm{d}\pi = \int f\,\mathrm{d}\pi$. -/
theorem integral_markovStepOp (hT : T.Invariant π) {f : X → ℝ}
    (hf : Integrable f π) : ∫ x, markovStepOp T f x ∂π = ∫ x, f x ∂π := by
  have hf' : Integrable f ((T ∘ₖ Kernel.const Unit π) ()) := by
    rwa [← Measure.comp_eq_comp_const_apply, hT.def]
  have heq := Kernel.integral_comp hf'
  rw [← Measure.comp_eq_comp_const_apply, hT.def, Kernel.const_apply] at heq
  simpa only [markovStepOp_apply] using heq.symm

end StationarityAndExpectation

section LpContraction

variable {X : Type*} [MeasurableSpace X] {T : Kernel X X} [IsMarkovKernel T] {π : Measure X}

/-- Pointwise slice bound: for any Markov kernel $T$, exponent $1 \le p$, function $f : X \to
\mathbb{R}$, and state $x \in X$, $\|(T f)(x)\|_e \le \|f\|_{L^p(T(x, \cdot))}$. -/
private lemma enorm_markovStepOp_le_eLpNorm_slice {p : ℝ≥0∞} (hp : 1 ≤ p) (f : X → ℝ) (x : X) :
    ‖markovStepOp T f x‖ₑ ≤ eLpNorm f p (T x) :=
  calc
    ‖markovStepOp T f x‖ₑ = ‖∫ y, f y ∂(T x)‖ₑ := by rw [markovStepOp_apply]
    _ ≤ ∫⁻ y, ‖f y‖ₑ ∂(T x) := eNorm_integral_le_lintegral_eNorm f
    _ ≤ eLpNorm f 1 (T x) := lintegral_eNorm_le_eLpNorm_one
    _ ≤ eLpNorm f p (T x) := eLpNorm_le_eLpNorm_of_exponent_le hp

/-- **Jensen $L^p(\pi)$ contractivity of `markovStepOp`.** For a $\pi$-invariant Markov kernel $T$,
every $1 \le p \le \infty$, and $f \in L^p(\pi)$, $\|T f\|_{L^p(\pi)} \le \|f\|_{L^p(\pi)}$. -/
theorem eLpNorm_markovStepOp_le (hT : T.Invariant π) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : X → ℝ} (hf : MemLp f p π) :
    eLpNorm (markovStepOp T f) p π ≤ eLpNorm f p π := by
  have hTf_meas : AEStronglyMeasurable (markovStepOp T f) π :=
    aestronglyMeasurable_markovStepOp hT hf.aestronglyMeasurable
  rcases eq_or_ne p ∞ with rfl | hp_top
  · rw [eLpNorm_exponent_top hTf_meas, eLpNorm_exponent_top hf.aestronglyMeasurable]
    have hae : ∀ᵐ y ∂(T ∘ₘ π), ‖f y‖ₑ ≤ eLpNormEssSup f π := by
      rw [hT.def]
      exact eNorm_ae_le_eLpNormEssSup f π
    refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
    filter_upwards [Measure.ae_ae_of_ae_comp hae] with x hx
    calc
      ‖markovStepOp T f x‖ₑ ≤ ∫⁻ y, ‖f y‖ₑ ∂(T x) := by
        rw [markovStepOp_apply]
        exact eNorm_integral_le_lintegral_eNorm f
      _ ≤ ∫⁻ _, eLpNormEssSup f π ∂(T x) := lintegral_mono_ae hx
      _ = eLpNormEssSup f π := by simp
  · have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
    have hpr_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
    let f₀ : X → ℝ := hf.aestronglyMeasurable.mk f
    have hf₀_meas : StronglyMeasurable f₀ := hf.aestronglyMeasurable.stronglyMeasurable_mk
    have hf_ae : f =ᵐ[T ∘ₘ π] f₀ := by
      rw [hT.def]
      exact hf.aestronglyMeasurable.ae_eq_mk
    have hslice_eq : markovStepOp T f =ᵐ[π] markovStepOp T f₀ := by
      filter_upwards [Measure.ae_ae_of_ae_comp hf_ae] with x hx
      exact markovStepOp_congr T hx
    rw [eLpNorm_congr_ae hslice_eq, eLpNorm_congr_ae hf.aestronglyMeasurable.ae_eq_mk,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top
        (aestronglyMeasurable_markovStepOp hT hf₀_meas.aestronglyMeasurable),
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hf₀_meas.aestronglyMeasurable]
    refine ENNReal.rpow_le_rpow ?_ (one_div_nonneg.mpr hpr_pos.le)
    have hpt : ∀ x, ‖markovStepOp T f₀ x‖ₑ ^ p.toReal ≤ ∫⁻ y, ‖f₀ y‖ₑ ^ p.toReal ∂(T x) := by
      intro x
      have hle := enorm_markovStepOp_le_eLpNorm_slice (T := T) hp f₀ x
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hf₀_meas.aestronglyMeasurable] at hle
      calc
        ‖markovStepOp T f₀ x‖ₑ ^ p.toReal
            ≤ ((∫⁻ y, ‖f₀ y‖ₑ ^ p.toReal ∂(T x)) ^ (1 / p.toReal)) ^ p.toReal :=
          ENNReal.rpow_le_rpow hle hpr_pos.le
        _ = ∫⁻ y, ‖f₀ y‖ₑ ^ p.toReal ∂(T x) := by
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hpr_pos.ne', ENNReal.rpow_one]
    calc
      ∫⁻ x, ‖markovStepOp T f₀ x‖ₑ ^ p.toReal ∂π
          ≤ ∫⁻ x, (∫⁻ y, ‖f₀ y‖ₑ ^ p.toReal ∂(T x)) ∂π := lintegral_mono hpt
      _ = ∫⁻ y, ‖f₀ y‖ₑ ^ p.toReal ∂(π.bind T) :=
        (Measure.lintegral_bind T.aemeasurable
          (hf₀_meas.eNorm.pow_const p.toReal).aemeasurable).symm
      _ = ∫⁻ y, ‖f₀ y‖ₑ ^ p.toReal ∂π := by rw [hT.def]

/-- For a $\pi$-invariant Markov kernel $T$ and $1 \le p \le \infty$, `markovStepOp T` maps
$L^p(\pi)$ into $L^p(\pi)$. -/
theorem memLp_markovStepOp (hT : T.Invariant π) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : X → ℝ} (hf : MemLp f p π) : MemLp (markovStepOp T f) p π :=
  memLp_iff.mpr ((eLpNorm_markovStepOp_le hT hp hf).trans_lt hf.eLpNorm_lt_top)

/-- Real-exponent $L^p(\pi)$ norm contraction: for $1 \le p < \infty$ (`p : ℝ`) and
$f \in L^p(\pi)$, $\bigl(\int |T f|^p\,\mathrm{d}\pi\bigr)^{1/p} \le
\bigl(\int |f|^p\,\mathrm{d}\pi\bigr)^{1/p}$. -/
theorem rpow_integral_abs_markovStepOp_le (hT : T.Invariant π) {p : ℝ} (hp : 1 ≤ p)
    {f : X → ℝ} (hf : MemLp f (ENNReal.ofReal p) π) :
    (∫ x, |markovStepOp T f x| ^ p ∂π) ^ (1 / p) ≤ (∫ x, |f x| ^ p ∂π) ^ (1 / p) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hp_ofReal : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hTf : MemLp (markovStepOp T f) (ENNReal.ofReal p) π := memLp_markovStepOp hT hp_ofReal hf
  have hle := ENNReal.toReal_mono hf.eLpNorm_ne_top (eLpNorm_markovStepOp_le hT hp_ofReal hf)
  rw [toReal_eLpNorm, toReal_eLpNorm,
    lpNorm_eq_integral_norm_rpow_toReal hp0 ENNReal.ofReal_ne_top hTf.aestronglyMeasurable,
    lpNorm_eq_integral_norm_rpow_toReal hp0 ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp_pos.le, ← one_div] at hle
  simpa only [Real.norm_eq_abs] using hle

/-- If $T$ is a $\pi$-invariant Markov kernel, $1 \le p \le \infty$, and $f \in L^p(\pi)$, then
$f$ is integrable with respect to $T(x, \cdot)$ for $\pi$-almost every $x$. -/
private lemma ae_integrable_of_memLp (hT : T.Invariant π) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : X → ℝ} (hf : MemLp f p π) : ∀ᵐ x ∂π, Integrable f (T x) := by
  let f₀ : X → ℝ := hf.aestronglyMeasurable.mk f
  have hf₀_meas : StronglyMeasurable f₀ := hf.aestronglyMeasurable.stronglyMeasurable_mk
  have hf_ae : f₀ =ᵐ[T ∘ₘ π] f := by
    rw [hT.def]
    exact hf.aestronglyMeasurable.ae_eq_mk.symm
  rcases eq_or_ne p ∞ with rfl | hp_top
  · have hbnd : ∀ᵐ y ∂(T ∘ₘ π), ‖f y‖ₑ ≤ eLpNorm f ∞ π := by
      rw [hT.def, eLpNorm_exponent_top hf.aestronglyMeasurable]
      exact eNorm_ae_le_eLpNormEssSup f π
    filter_upwards [Measure.ae_ae_of_ae_comp hf_ae, Measure.ae_ae_of_ae_comp hbnd] with x hx_eq hx_b
    refine ⟨hf₀_meas.aestronglyMeasurable.congr hx_eq, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    calc
      ∫⁻ y, ‖f y‖ₑ ∂(T x) ≤ ∫⁻ _, eLpNorm f ∞ π ∂(T x) := lintegral_mono_ae hx_b
      _ = eLpNorm f ∞ π := by simp
      _ < ∞ := hf.eLpNorm_lt_top
  · have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
    have hpr_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
    have hfin : ∫⁻ x, (∫⁻ y, ‖f₀ y‖ₑ ^ p.toReal ∂(T x)) ∂π ≠ ∞ := by
      rw [← Measure.lintegral_bind T.aemeasurable
        (hf₀_meas.eNorm.pow_const p.toReal).aemeasurable, hT.def]
      have hf₀_lp : MemLp f₀ p π := hf.ae_eq hf.aestronglyMeasurable.ae_eq_mk
      have hlt := hf₀_lp.eLpNorm_lt_top
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hf₀_meas.aestronglyMeasurable] at hlt
      intro htop
      rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hpr_pos)] at hlt
      exact lt_irrefl ∞ hlt
    have hae_lt : ∀ᵐ x ∂π, (∫⁻ y, ‖f₀ y‖ₑ ^ p.toReal ∂(T x)) < ∞ :=
      ae_lt_top (hf₀_meas.eNorm.pow_const p.toReal).lintegral_kernel hfin
    filter_upwards [Measure.ae_ae_of_ae_comp hf_ae, hae_lt] with x hx_eq hx_lt
    have hmem₀ : MemLp f₀ p (T x) := by
      rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top
        hf₀_meas.aestronglyMeasurable]
      exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hpr_pos.le) hx_lt.ne
    exact (memLp_one_iff_integrable.mp (hmem₀.mono_exponent hp)).congr hx_eq

/-- Linear map sending `[f] ∈ L^p(π)` to `[markovStepOp T f] ∈ L^q(π)` whenever `T` maps
`L^p(π)` into `L^q(π)`. -/
private noncomputable def stepLinearMap (hT : T.Invariant π) {p q : ℝ≥0∞} (hp : 1 ≤ p)
    (hmem : ∀ f : X → ℝ, MemLp f p π → MemLp (markovStepOp T f) q π) :
    Lp ℝ p π →ₗ[ℝ] Lp ℝ q π where
  toFun f := (hmem f (Lp.memLp f)).toLp (markovStepOp T f)
  map_add' f g := by
    ext1
    have hadd_ae : (⇑(f + g) : X → ℝ) =ᵐ[T ∘ₘ π] ⇑f + ⇑g := by
      rw [hT.def]
      exact Lp.coeFn_add f g
    have hstep_add : markovStepOp T ⇑(f + g) =ᵐ[π] markovStepOp T ⇑f + markovStepOp T ⇑g := by
      filter_upwards [Measure.ae_ae_of_ae_comp hadd_ae,
        ae_integrable_of_memLp hT hp (Lp.memLp f),
        ae_integrable_of_memLp hT hp (Lp.memLp g)] with x hx hfi hgi
      rw [markovStepOp_congr T hx, markovStepOp_add T hfi hgi, Pi.add_apply]
    exact (MemLp.coeFn_toLp _).trans
      (hstep_add.trans (((MemLp.coeFn_toLp _).add (MemLp.coeFn_toLp _)).symm.trans
        (Lp.coeFn_add _ _).symm))
  map_smul' c f := by
    ext1
    have hsmul_ae : (⇑(c • f) : X → ℝ) =ᵐ[T ∘ₘ π] c • ⇑f := by
      rw [hT.def]
      exact Lp.coeFn_smul c f
    have hstep_smul : markovStepOp T ⇑(c • f) =ᵐ[π] c • markovStepOp T ⇑f := by
      filter_upwards [Measure.ae_ae_of_ae_comp hsmul_ae] with x hx
      rw [markovStepOp_congr T hx, markovStepOp_smul, Pi.smul_apply, smul_eq_mul]
    exact (MemLp.coeFn_toLp _).trans
      (hstep_smul.trans (((MemLp.coeFn_toLp _).const_smul c).symm.trans
        (Lp.coeFn_smul c _).symm))

/-- **Continuous linear contraction operator on $L^p(\pi)$** induced by a $\pi$-invariant Markov
transition kernel $T$ for $1 \le p \le \infty$. -/
@[no_expose]
noncomputable def lpOp (hT : T.Invariant π) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp ℝ p π →L[ℝ] Lp ℝ p π :=
  LinearMap.mkContinuous
    (stepLinearMap hT (Fact.out : 1 ≤ p) fun _ hf ↦ memLp_markovStepOp hT Fact.out hf)
    1 fun f ↦ by
      rw [one_mul]
      change ‖(memLp_markovStepOp hT Fact.out (Lp.memLp f)).toLp (markovStepOp T f)‖ ≤ ‖f‖
      rw [Lp.norm_toLp, Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.memLp f).eLpNorm_ne_top
        (eLpNorm_markovStepOp_le hT Fact.out (Lp.memLp f))

/-- Almost-everywhere evaluation of `lpOp` agrees with `markovStepOp T`. -/
theorem coeFn_lpOp (hT : T.Invariant π) (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : Lp ℝ p π) :
    (lpOp hT p f : X → ℝ) =ᵐ[π] markovStepOp T f :=
  MemLp.coeFn_toLp (memLp_markovStepOp hT Fact.out (Lp.memLp f))

/-- The $L^p(\pi)$ operator `lpOp` has operator norm at most $1$. -/
theorem norm_lpOp_le_one (hT : T.Invariant π) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ‖lpOp hT p‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- On a probability space $(X, \pi)$, the $L^p(\pi)$ Markov operator `lpOp` has operator norm
exactly $1$. -/
theorem norm_lpOp_eq_one [IsProbabilityMeasure π] (hT : T.Invariant π) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] : ‖lpOp hT p‖ = 1 := by
  refine le_antisymm (norm_lpOp_le_one hT p) ?_
  let u : Lp ℝ p π := Lp.const p π (1 : ℝ)
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hu_norm : ‖u‖ = 1 := by
    rw [Lp.norm_const p π (1 : ℝ) hp0, norm_one, probReal_univ, Real.one_rpow, one_mul]
  have hu_fix : lpOp hT p u = u := by
    ext1
    have hu_ae : (u : X → ℝ) =ᵐ[T ∘ₘ π] Function.const X (1 : ℝ) := by
      rw [hT.def]
      exact Lp.coeFn_const p π (1 : ℝ)
    refine (coeFn_lpOp hT p u).trans (EventuallyEq.trans ?_ (Lp.coeFn_const p π (1 : ℝ)).symm)
    filter_upwards [Measure.ae_ae_of_ae_comp hu_ae] with x hx
    rw [markovStepOp_congr T hx]
    exact markovStepOp_const T 1 x
  have hle : ‖lpOp hT p u‖ ≤ ‖lpOp hT p‖ * ‖u‖ := ContinuousLinearMap.le_opNorm (lpOp hT p) u
  rwa [hu_fix, hu_norm, mul_one] at hle

end LpContraction

/-! ### 3. Radon–Nikodym adjoint operator $T^\star$, pushforward density, and duality -/

section AdjointBasic

variable {X : Type*} [MeasurableSpace X]

/-- **Radon–Nikodym adjoint operator** $T^\star$ of a transition kernel $T$ with respect to a
reference measure $\pi$: decomposes $f = f_+ - f_-$ into positive and negative parts, pushes the
weighted measures $(f_\pm\,\mathrm{d}\pi)$ forward along $T$, and takes the difference of their
Radon–Nikodym derivatives with respect to $\pi$ (normalized by subtracting `(0 : Measure X).rnDeriv
π` so that nonnegativity holds pointwise everywhere as well as $\pi$-almost everywhere). -/
noncomputable def adjointOp (T : Kernel X X) (π : Measure X) (f : X → ℝ) (y : X) : ℝ :=
  ((((π.withDensity fun x ↦ ENNReal.ofReal (f x)).bind T).rnDeriv π y -
      (0 : Measure X).rnDeriv π y)).toReal -
    ((((π.withDensity fun x ↦ ENNReal.ofReal (-f x)).bind T).rnDeriv π y -
      (0 : Measure X).rnDeriv π y)).toReal

/-- Definitional unfolding of `adjointOp`. -/
theorem adjointOp_def (T : Kernel X X) (π : Measure X) (f : X → ℝ) :
    adjointOp T π f = fun y ↦
      ((((π.withDensity fun x ↦ ENNReal.ofReal (f x)).bind T).rnDeriv π y -
          (0 : Measure X).rnDeriv π y)).toReal -
        ((((π.withDensity fun x ↦ ENNReal.ofReal (-f x)).bind T).rnDeriv π y -
          (0 : Measure X).rnDeriv π y)).toReal := rfl

/-- Pointwise evaluation of `adjointOp`. -/
@[simp, grind =]
theorem adjointOp_apply (T : Kernel X X) (π : Measure X) (f : X → ℝ) (y : X) :
    adjointOp T π f y =
      ((((π.withDensity fun x ↦ ENNReal.ofReal (f x)).bind T).rnDeriv π y -
          (0 : Measure X).rnDeriv π y)).toReal -
        ((((π.withDensity fun x ↦ ENNReal.ofReal (-f x)).bind T).rnDeriv π y -
          (0 : Measure X).rnDeriv π y)).toReal := rfl

/-- Almost-everywhere identification of `adjointOp` with the raw difference of Radon–Nikodym
derivatives of the pushed-forward positive and negative parts. -/
theorem adjointOp_ae_eq_toReal_rnDeriv_sub (T : Kernel X X) (π : Measure X) (f : X → ℝ) :
    adjointOp T π f =ᵐ[π] fun y ↦
      (((π.withDensity fun x ↦ ENNReal.ofReal (f x)).bind T).rnDeriv π y).toReal -
        (((π.withDensity fun x ↦ ENNReal.ofReal (-f x)).bind T).rnDeriv π y).toReal := by
  filter_upwards [Measure.rnDeriv_zero π] with y hy
  simp [adjointOp_apply, hy]

/-- Measurability of `adjointOp T π f` for every transition kernel $T$, measure $\pi$, and function
$f : X \to \mathbb{R}$. -/
@[fun_prop]
theorem measurable_adjointOp (T : Kernel X X) (π : Measure X) (f : X → ℝ) :
    Measurable (adjointOp T π f) :=
  (((Measure.measurable_rnDeriv _ π).sub (Measure.measurable_rnDeriv _ π)).ennreal_toReal).sub
    (((Measure.measurable_rnDeriv _ π).sub (Measure.measurable_rnDeriv _ π)).ennreal_toReal)

/-- `adjointOp` maps the zero function to zero identically. -/
@[simp]
theorem adjointOp_zero (T : Kernel X X) (π : Measure X) :
    adjointOp T π 0 = 0 := by
  ext y
  simp [adjointOp_apply]

/-- `adjointOp` commutes with negation identically. -/
theorem adjointOp_neg (T : Kernel X X) (π : Measure X) (f : X → ℝ) :
    adjointOp T π (-f) = -adjointOp T π f := by
  ext y
  simp only [adjointOp_apply, Pi.neg_apply, neg_neg]
  ring

/-- If $f \ge 0$ holds $\pi$-almost everywhere, then $T^\star f(y) \ge 0$ at every $y \in X$. -/
theorem adjointOp_nonneg_of_ae_nonneg (T : Kernel X X) (π : Measure X) {f : X → ℝ}
    (hf : ∀ᵐ x ∂π, 0 ≤ f x) (y : X) : 0 ≤ adjointOp T π f y := by
  have hzero : π.withDensity (fun x ↦ ENNReal.ofReal (-f x)) = 0 := by
    have hae : (fun x ↦ ENNReal.ofReal (-f x)) =ᵐ[π] 0 := by
      filter_upwards [hf] with x hx
      exact ENNReal.ofReal_of_nonpos (neg_nonpos.mpr hx)
    rw [MeasureTheory.withDensity_congr_ae hae, MeasureTheory.withDensity_zero]
  simp [adjointOp_apply, hzero]

/-- Pointwise positivity preservation of `adjointOp`: if $f(x) \ge 0$ for all $x \in X$, then
$T^\star f(y) \ge 0$ for all $y \in X$. -/
theorem adjointOp_nonneg_of_nonneg (T : Kernel X X) (π : Measure X) {f : X → ℝ}
    (hf : ∀ x, 0 ≤ f x) (y : X) : 0 ≤ adjointOp T π f y :=
  adjointOp_nonneg_of_ae_nonneg T π (ae_of_all π hf) y

/-- If $f_1 = f_2$ holds $\pi$-almost everywhere, then `adjointOp T π f₁ = adjointOp T π f₂`
identically. -/
theorem adjointOp_congr_of_ae_eq (T : Kernel X X) (π : Measure X) {f₁ f₂ : X → ℝ}
    (h : f₁ =ᵐ[π] f₂) : adjointOp T π f₁ = adjointOp T π f₂ := by
  have hpos : (fun x ↦ ENNReal.ofReal (f₁ x)) =ᵐ[π] fun x ↦ ENNReal.ofReal (f₂ x) :=
    h.mono fun _ hx ↦ by dsimp only; rw [hx]
  have hneg : (fun x ↦ ENNReal.ofReal (-f₁ x)) =ᵐ[π] fun x ↦ ENNReal.ofReal (-f₂ x) :=
    h.mono fun _ hx ↦ by dsimp only; rw [hx]
  ext y
  rw [adjointOp_apply, adjointOp_apply, MeasureTheory.withDensity_congr_ae hpos,
    MeasureTheory.withDensity_congr_ae hneg]

/-- Almost-everywhere congruence of `adjointOp`: if $f_1 =^{\text{a.e.}} f_2$ under $\pi$, then
$T^\star f_1 =^{\text{a.e.}} T^\star f_2$ under $\pi$. -/
theorem adjointOp_congr_ae (T : Kernel X X) (π : Measure X) {f₁ f₂ : X → ℝ}
    (h : f₁ =ᵐ[π] f₂) : adjointOp T π f₁ =ᵐ[π] adjointOp T π f₂ :=
  EventuallyEq.of_eq (adjointOp_congr_of_ae_eq T π h)

/-- For $u \in L^1(\pi)$, the positive-part weighted measure
`π.withDensity (fun x ↦ ENNReal.ofReal (u x))` is a finite measure. -/
private lemma isFiniteMeasure_withDensity_ofReal {π : Measure X} {u : X → ℝ}
    (hu : Integrable u π) :
    IsFiniteMeasure (π.withDensity fun x ↦ ENNReal.ofReal (u x)) := by
  refine isFiniteMeasure_withDensity ?_
  refine ne_top_of_le_ne_top hu.hasFiniteIntegral.ne ?_
  refine lintegral_mono fun x ↦ ?_
  rw [← ofReal_norm, Real.norm_eq_abs]
  exact ENNReal.ofReal_le_ofReal (le_abs_self (u x))

/-- Finiteness of each quadrant `lintegral` from product-measure integrability of
$(x, y) \mapsto f(x) g_0(y)$. -/
private lemma lintegral_ofReal_mul_lt_top_of_integrable {ν : Measure (X × X)} {f g₀ u w : X → ℝ}
    (hfg₀ : Integrable (fun p : X × X ↦ f p.1 * g₀ p.2) ν)
    (hu : ∀ x, u x ≤ |f x|) (hw0 : ∀ y, 0 ≤ w y) (hw : ∀ y, w y ≤ |g₀ y|) :
    (∫⁻ p, ENNReal.ofReal (u p.1) * ENNReal.ofReal (w p.2) ∂ν) < ∞ := by
  refine lt_of_le_of_lt ?_ hfg₀.hasFiniteIntegral
  refine lintegral_mono fun p ↦ ?_
  rw [← ENNReal.ofReal_mul' (hw0 p.2), ← ofReal_norm, Real.norm_eq_abs, abs_mul]
  rcases le_or_gt (u p.1) 0 with hup | hup
  · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hup (hw0 p.2))]
    exact bot_le
  · exact ENNReal.ofReal_le_ofReal (mul_le_mul (hu p.1) (hw p.2) (hw0 p.2) (abs_nonneg _))

end AdjointBasic

section AdjointInvariant

variable {X : Type*} [MeasurableSpace X]
variable {T : Kernel X X} [IsMarkovKernel T] {π : Measure X} [IsProbabilityMeasure π]

/-- Fundamental nonnegative `ℝ≥0∞` duality for `rnDeriv` of pushed-forward `withDensity` measures
under a $\pi$-invariant Markov kernel $T$. -/
private lemma lintegral_rnDeriv_bind_withDensity_mul (hT : T.Invariant π) {u : X → ℝ}
    (hu : Integrable u π) {v : X → ℝ≥0∞} (hv : Measurable v) :
    ∫⁻ y, ((π.withDensity fun x ↦ ENNReal.ofReal (u x)).bind T).rnDeriv π y * v y ∂π =
      ∫⁻ p, ENNReal.ofReal (u p.1) * v p.2 ∂(π ⊗ₘ T) := by
  let u₀ : X → ℝ := hu.aestronglyMeasurable.mk u
  have hu₀_meas : Measurable u₀ := hu.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hu_ae : u =ᵐ[π] u₀ := hu.aestronglyMeasurable.ae_eq_mk
  have hu₀_int : Integrable u₀ π := hu.congr hu_ae
  have hwd_eq :
      (π.withDensity fun x ↦ ENNReal.ofReal (u x)) =
        π.withDensity fun x ↦ ENNReal.ofReal (u₀ x) :=
    MeasureTheory.withDensity_congr_ae (hu_ae.mono fun _ hx ↦ by dsimp only; rw [hx])
  let μ₀ : Measure X := π.withDensity fun x ↦ ENNReal.ofReal (u₀ x)
  have hμ₀_fin : IsFiniteMeasure μ₀ := isFiniteMeasure_withDensity_ofReal hu₀_int
  have hbind_fin : IsFiniteMeasure (μ₀.bind T) := inferInstance
  have hbind_ac : μ₀.bind T ≪ π :=
    absolutelyContinuous_bind hT (MeasureTheory.withDensity_absolutelyContinuous π _)
  have hprod_ae :
      (fun p : X × X ↦ ENNReal.ofReal (u₀ p.1) * v p.2) =ᵐ[π ⊗ₘ T]
        fun p : X × X ↦ ENNReal.ofReal (u p.1) * v p.2 := by
    have hfst : ∀ᵐ p ∂(π ⊗ₘ T), u p.1 = u₀ p.1 := by
      have hmap : ∀ᵐ x ∂(π ⊗ₘ T).fst, u x = u₀ x := by
        rwa [Measure.fst_compProd]
      exact ae_of_ae_map measurable_fst.aemeasurable hmap
    filter_upwards [hfst] with p hp
    rw [hp]
  rw [hwd_eq]
  calc
    ∫⁻ y, (μ₀.bind T).rnDeriv π y * v y ∂π
        = ∫⁻ y, v y ∂(μ₀.bind T) := lintegral_rnDeriv_mul hbind_ac hv.aemeasurable
    _ = ∫⁻ x, (∫⁻ y, v y ∂(T x)) ∂μ₀ := Measure.lintegral_bind T.aemeasurable hv.aemeasurable
    _ = ∫⁻ x, ENNReal.ofReal (u₀ x) * (∫⁻ y, v y ∂(T x)) ∂π :=
      MeasureTheory.lintegral_withDensity_eq_lintegral_mul₀ hu₀_meas.ennreal_ofReal.aemeasurable
        hv.lintegral_kernel.aemeasurable
    _ = ∫⁻ x, (∫⁻ y, ENNReal.ofReal (u₀ x) * v y ∂(T x)) ∂π :=
      lintegral_congr fun x ↦ (lintegral_const_mul (ENNReal.ofReal (u₀ x)) hv).symm
    _ = ∫⁻ p, ENNReal.ofReal (u₀ p.1) * v p.2 ∂(π ⊗ₘ T) :=
      (Measure.lintegral_compProd (μ := π) (κ := T)
        ((hu₀_meas.ennreal_ofReal.comp measurable_fst).mul (hv.comp measurable_snd))).symm
    _ = ∫⁻ p, ENNReal.ofReal (u p.1) * v p.2 ∂(π ⊗ₘ T) := lintegral_congr_ae hprod_ae

/-- Integrability and expectation of the Radon–Nikodym derivative of a pushed-forward positive-part
`withDensity` measure under a $\pi$-invariant Markov kernel $T$. -/
private lemma integrable_and_integral_toReal_rnDeriv_bind_withDensity (hT : T.Invariant π)
    {u : X → ℝ} (hu : Integrable u π) :
    Integrable
        (fun y ↦ (((π.withDensity fun x ↦ ENNReal.ofReal (u x)).bind T).rnDeriv π y).toReal) π ∧
      ∫ y, (((π.withDensity fun x ↦ ENNReal.ofReal (u x)).bind T).rnDeriv π y).toReal ∂π =
        ∫ x, max (u x) 0 ∂π := by
  have hlin := lintegral_rnDeriv_bind_withDensity_mul hT hu (v := fun _ ↦ 1) measurable_const
  simp only [mul_one] at hlin
  let u₀ : X → ℝ := hu.aestronglyMeasurable.mk u
  have hu₀_meas : Measurable u₀ := hu.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hu_ae : u =ᵐ[π] u₀ := hu.aestronglyMeasurable.ae_eq_mk
  have hfst_eq :
      ∫⁻ p, ENNReal.ofReal (u p.1) ∂(π ⊗ₘ T) = ∫⁻ x, ENNReal.ofReal (u x) ∂π := by
    have hp_ae :
        (fun p : X × X ↦ ENNReal.ofReal (u p.1)) =ᵐ[π ⊗ₘ T]
          fun p : X × X ↦ ENNReal.ofReal (u₀ p.1) := by
      have hmap : ∀ᵐ x ∂(π ⊗ₘ T).fst, u x = u₀ x := by
        rwa [Measure.fst_compProd]
      exact (ae_of_ae_map measurable_fst.aemeasurable hmap).mono fun _ hx ↦ by dsimp only; rw [hx]
    rw [lintegral_congr_ae hp_ae,
      Measure.lintegral_compProd (f := fun p : X × X ↦ ENNReal.ofReal (u₀ p.1))
        (hu₀_meas.ennreal_ofReal.comp measurable_fst)]
    refine lintegral_congr_ae (hu_ae.symm.mono fun x hx ↦ ?_)
    dsimp only
    rw [hx]
    simp
  have hpos_int : Integrable (fun x ↦ max (u x) 0) π := hu.pos_part
  have hofReal_max :
      (∫⁻ x, ENNReal.ofReal (u x) ∂π) = ∫⁻ x, ENNReal.ofReal (max (u x) 0) ∂π := by
    refine lintegral_congr fun x ↦ ?_
    rcases le_total 0 (u x) with hx | hx
    · rw [max_eq_left hx]
    · rw [ENNReal.ofReal_of_nonpos hx, max_eq_right hx, ENNReal.ofReal_zero]
  have hne_top :
      (∫⁻ y, ((π.withDensity fun x ↦ ENNReal.ofReal (u x)).bind T).rnDeriv π y ∂π) ≠ ∞ := by
    rw [hlin, hfst_eq, hofReal_max]
    refine ne_top_of_le_ne_top hpos_int.hasFiniteIntegral.ne (lintegral_mono fun x ↦ ?_)
    rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (le_max_right (u x) 0)]
  have hint : Integrable
      (fun y ↦ (((π.withDensity fun x ↦ ENNReal.ofReal (u x)).bind T).rnDeriv π y).toReal) π :=
    integrable_toReal_of_lintegral_ne_top (Measure.measurable_rnDeriv _ π).aemeasurable hne_top
  refine ⟨hint, ?_⟩
  have hlt : ∀ᵐ y ∂π, ((π.withDensity fun x ↦ ENNReal.ofReal (u x)).bind T).rnDeriv π y < ∞ :=
    ae_lt_top (Measure.measurable_rnDeriv _ π) hne_top
  rw [integral_toReal (Measure.measurable_rnDeriv _ π).aemeasurable hlt, hlin, hfst_eq,
    hofReal_max, integral_eq_lintegral_of_nonneg_ae (ae_of_all π fun x ↦ le_max_right (u x) 0)
      hpos_int.aestronglyMeasurable]

/-- If $T$ is a $\pi$-invariant Markov kernel on $(X, \pi)$ and $f \in L^1(\pi)$, then
$T^\star f \in L^1(\pi)$. -/
theorem integrable_adjointOp (hT : T.Invariant π) {f : X → ℝ}
    (hf : Integrable f π) : Integrable (adjointOp T π f) π := by
  have hint_pos := (integrable_and_integral_toReal_rnDeriv_bind_withDensity hT hf).1
  have hint_neg :=
    (integrable_and_integral_toReal_rnDeriv_bind_withDensity hT (u := fun x ↦ -f x) hf.neg).1
  exact (hint_pos.sub hint_neg).congr (adjointOp_ae_eq_toReal_rnDeriv_sub T π f).symm

/-- **$L^1(\pi)$ contractivity of the adjoint operator $T^\star$.** For a $\pi$-invariant Markov
kernel $T$ and $f \in L^1(\pi)$, $\int |T^\star f|\,\mathrm{d}\pi \le \int |f|\,\mathrm{d}\pi$. -/
theorem norm_adjointOp_le (hT : T.Invariant π) {f : X → ℝ}
    (hf : Integrable f π) : ∫ y, |adjointOp T π f y| ∂π ≤ ∫ x, |f x| ∂π := by
  obtain ⟨hint_pos, heq_pos⟩ := integrable_and_integral_toReal_rnDeriv_bind_withDensity hT hf
  obtain ⟨hint_neg, heq_neg⟩ :=
    integrable_and_integral_toReal_rnDeriv_bind_withDensity hT (u := fun x ↦ -f x) hf.neg
  have habs_le : (fun y ↦ |adjointOp T π f y|) ≤ᵐ[π]
      fun y ↦ (((π.withDensity fun x ↦ ENNReal.ofReal (f x)).bind T).rnDeriv π y).toReal +
        (((π.withDensity fun x ↦ ENNReal.ofReal (-f x)).bind T).rnDeriv π y).toReal := by
    filter_upwards [adjointOp_ae_eq_toReal_rnDeriv_sub T π f] with y hy
    rw [hy]
    exact (abs_sub _ _).trans_eq
      (by rw [abs_of_nonneg ENNReal.toReal_nonneg, abs_of_nonneg ENNReal.toReal_nonneg])
  calc
    ∫ y, |adjointOp T π f y| ∂π
        ≤ ∫ y, ((((π.withDensity fun x ↦ ENNReal.ofReal (f x)).bind T).rnDeriv π y).toReal +
            (((π.withDensity fun x ↦ ENNReal.ofReal (-f x)).bind T).rnDeriv π y).toReal) ∂π :=
      integral_mono_ae (integrable_adjointOp hT hf).abs (hint_pos.add hint_neg) habs_le
    _ = ∫ y, (((π.withDensity fun x ↦ ENNReal.ofReal (f x)).bind T).rnDeriv π y).toReal ∂π +
          ∫ y, (((π.withDensity fun x ↦ ENNReal.ofReal (-f x)).bind T).rnDeriv π y).toReal ∂π :=
      integral_add hint_pos hint_neg
    _ = ∫ x, max (f x) 0 ∂π + ∫ x, max (-f x) 0 ∂π := by rw [heq_pos, heq_neg]
    _ = ∫ x, (max (f x) 0 + max (-f x) 0) ∂π := (integral_add hf.pos_part hf.neg_part).symm
    _ = ∫ x, |f x| ∂π := by
      refine integral_congr_ae (ae_of_all π fun x ↦ ?_)
      rcases le_total 0 (f x) with hx | hx
      · simp [hx, neg_nonpos.mpr hx, abs_of_nonneg hx]
      · simp [hx, neg_nonneg.mpr hx, abs_of_nonpos hx]

/-- **Mass conservation of the adjoint operator $T^\star$.** For a $\pi$-invariant Markov kernel $T$
and $f \in L^1(\pi)$, $\int T^\star f\,\mathrm{d}\pi = \int f\,\mathrm{d}\pi$. -/
theorem integral_adjointOp (hT : T.Invariant π) {f : X → ℝ}
    (hf : Integrable f π) : ∫ y, adjointOp T π f y ∂π = ∫ x, f x ∂π := by
  obtain ⟨hint_pos, heq_pos⟩ := integrable_and_integral_toReal_rnDeriv_bind_withDensity hT hf
  obtain ⟨hint_neg, heq_neg⟩ :=
    integrable_and_integral_toReal_rnDeriv_bind_withDensity hT (u := fun x ↦ -f x) hf.neg
  calc
    ∫ y, adjointOp T π f y ∂π
        = ∫ y, ((((π.withDensity fun x ↦ ENNReal.ofReal (f x)).bind T).rnDeriv π y).toReal -
            (((π.withDensity fun x ↦ ENNReal.ofReal (-f x)).bind T).rnDeriv π y).toReal) ∂π :=
      integral_congr_ae (adjointOp_ae_eq_toReal_rnDeriv_sub T π f)
    _ = ∫ y, (((π.withDensity fun x ↦ ENNReal.ofReal (f x)).bind T).rnDeriv π y).toReal ∂π -
          ∫ y, (((π.withDensity fun x ↦ ENNReal.ofReal (-f x)).bind T).rnDeriv π y).toReal ∂π :=
      integral_sub hint_pos hint_neg
    _ = ∫ x, max (f x) 0 ∂π - ∫ x, max (-f x) 0 ∂π := by rw [heq_pos, heq_neg]
    _ = ∫ x, (max (f x) 0 - max (-f x) 0) ∂π := (integral_sub hf.pos_part hf.neg_part).symm
    _ = ∫ x, f x ∂π := by
      refine integral_congr_ae (ae_of_all π fun x ↦ ?_)
      rcases le_total 0 (f x) with hx | hx
      · simp [hx, neg_nonpos.mpr hx]
      · simp [hx, neg_nonneg.mpr hx]

/-! #### Pushforward density under `μ.bind T` -/

/-- **Pushforward `withDensity` representation.** If $\mu$ is a finite measure with $\mu \ll \pi$
and $T$ is a $\pi$-invariant Markov kernel, then $\mu T$ has density $T^\star(\mathrm{d}\mu /
\mathrm{d}\pi)$ with respect to $\pi$. -/
theorem bind_eq_withDensity_adjointOp (hT : T.Invariant π) {μ : Measure X}
    [IsFiniteMeasure μ] (hμπ : μ ≪ π) :
    μ.bind T = π.withDensity fun y ↦
      ENNReal.ofReal (adjointOp T π (fun x ↦ (μ.rnDeriv π x).toReal) y) := by
  have hac : μ.bind T ≪ π := absolutelyContinuous_bind hT hμπ
  have hpos_wd : (π.withDensity fun x ↦ ENNReal.ofReal (μ.rnDeriv π x).toReal) = μ := by
    have hae : (fun x ↦ ENNReal.ofReal (μ.rnDeriv π x).toReal) =ᵐ[π] μ.rnDeriv π := by
      filter_upwards [Measure.rnDeriv_lt_top μ π] with x hx
      exact ENNReal.ofReal_toReal hx.ne
    rw [MeasureTheory.withDensity_congr_ae hae, Measure.withDensity_rnDeriv_eq μ π hμπ]
  have hneg_wd : (π.withDensity fun x ↦ ENNReal.ofReal (-(μ.rnDeriv π x).toReal)) = 0 := by
    have hae : (fun x ↦ ENNReal.ofReal (-(μ.rnDeriv π x).toReal)) =ᵐ[π] 0 :=
      ae_of_all π fun x ↦ ENNReal.ofReal_of_nonpos (neg_nonpos.mpr ENNReal.toReal_nonneg)
    rw [MeasureTheory.withDensity_congr_ae hae, MeasureTheory.withDensity_zero]
  have hzero_bind : (0 : Measure X).bind T = 0 := by simp
  rw [← Measure.withDensity_rnDeriv_eq (μ.bind T) π hac]
  refine MeasureTheory.withDensity_congr_ae ?_
  filter_upwards [adjointOp_ae_eq_toReal_rnDeriv_sub T π (fun x ↦ (μ.rnDeriv π x).toReal),
    Measure.rnDeriv_zero π, Measure.rnDeriv_lt_top (μ.bind T) π] with y hy hz hlt
  rw [hy, hpos_wd, hneg_wd, hzero_bind, hz, Pi.zero_apply, ENNReal.toReal_zero, sub_zero,
    ENNReal.ofReal_toReal hlt.ne]

/-- **Extended-real pushforward density formula.** For any finite measure $\mu \ll \pi$ and
$\pi$-invariant Markov kernel $T$, the Radon–Nikodym derivative $\mathrm{d}(\mu T)/\mathrm{d}\pi$
agrees $\pi$-almost everywhere with `ENNReal.ofReal (adjointOp T π (dμ/dπ))`. -/
theorem rnDeriv_bind_ae_eq_adjointOp (hT : T.Invariant π) {μ : Measure X}
    [IsFiniteMeasure μ] (hμπ : μ ≪ π) :
    (μ.bind T).rnDeriv π =ᵐ[π]
      fun y ↦ ENNReal.ofReal (adjointOp T π (fun x ↦ (μ.rnDeriv π x).toReal) y) := by
  have hm : Measurable (fun y ↦
      ENNReal.ofReal (adjointOp T π (fun x ↦ (μ.rnDeriv π x).toReal) y)) :=
    (measurable_adjointOp T π _).ennreal_ofReal
  conv_lhs => rw [bind_eq_withDensity_adjointOp hT hμπ]
  exact Measure.rnDeriv_withDensity π hm

/-- **Real-valued pushforward density formula.** For any finite measure $\mu \ll \pi$ and
$\pi$-invariant Markov kernel $T$, the real Radon–Nikodym derivative of $\mu T$ with respect to
$\pi$ agrees $\pi$-almost everywhere with $T^\star(\mathrm{d}\mu / \mathrm{d}\pi)$. -/
theorem toReal_rnDeriv_bind_ae_eq_adjointOp (hT : T.Invariant π) {μ : Measure X}
    [IsFiniteMeasure μ] (hμπ : μ ≪ π) :
    (fun y ↦ ((μ.bind T).rnDeriv π y).toReal) =ᵐ[π]
      adjointOp T π (fun x ↦ (μ.rnDeriv π x).toReal) := by
  have hnn : ∀ y, 0 ≤ adjointOp T π (fun x ↦ (μ.rnDeriv π x).toReal) y :=
    adjointOp_nonneg_of_nonneg T π fun _ ↦ ENNReal.toReal_nonneg
  filter_upwards [rnDeriv_bind_ae_eq_adjointOp hT hμπ] with y hy
  rw [hy, ENNReal.toReal_ofReal (hnn y)]

/-! #### Signed expectation duality between `adjointOp T π` and `markovStepOp T` -/

/-- Nonnegative measurable-quadrant helper for `integral_mul_adjointOp_eq_integral_mul_markovStepOp`
when $u \in L^1(\pi)$, $w \ge 0$ is measurable, and $(x, y) \mapsto \max(u(x), 0) w(y)$ is
integrable on $\pi \otimes_m T$: $y \mapsto w(y) \cdot (\mathrm{d}((u_+\,\mathrm{d}\pi) T) /
\mathrm{d}\pi)(y)$ is $\pi$-integrable with the same integral. -/
private lemma integrable_and_integral_mul_rnDeriv_bind_withDensity (hT : T.Invariant π)
    {u w : X → ℝ} (hu : Integrable u π) (hw_meas : Measurable w) (hw_nn : ∀ y, 0 ≤ w y)
    (huw_fin : (∫⁻ p, ENNReal.ofReal (u p.1) * ENNReal.ofReal (w p.2) ∂(π ⊗ₘ T)) < ∞) :
    Integrable
        (fun y ↦ w y * (((π.withDensity fun x ↦ ENNReal.ofReal (u x)).bind T).rnDeriv π y).toReal)
        π ∧
      ∫ y, w y * (((π.withDensity fun x ↦ ENNReal.ofReal (u x)).bind T).rnDeriv π y).toReal ∂π =
        ∫ p, max (u p.1) 0 * w p.2 ∂(π ⊗ₘ T) := by
  let μ_u : Measure X := π.withDensity fun x ↦ ENNReal.ofReal (u x)
  have hμ_fin : IsFiniteMeasure μ_u := isFiniteMeasure_withDensity_ofReal hu
  have hbind_fin : IsFiniteMeasure (μ_u.bind T) := inferInstance
  have hlt : ∀ᵐ y ∂π, (μ_u.bind T).rnDeriv π y < ∞ := Measure.rnDeriv_lt_top (μ_u.bind T) π
  have hlin := lintegral_rnDeriv_bind_withDensity_mul hT hu hw_meas.ennreal_ofReal
  have hprod_eq : ∀ p : X × X,
      ENNReal.ofReal (u p.1) * ENNReal.ofReal (w p.2) =
        ENNReal.ofReal (max (u p.1) 0 * w p.2) := by
    intro p
    rw [ENNReal.ofReal_mul (le_max_right (u p.1) 0)]
    congr 1
    rcases le_total 0 (u p.1) with h | h
    · rw [max_eq_left h]
    · rw [ENNReal.ofReal_of_nonpos h, max_eq_right h, ENNReal.ofReal_zero]
  have hfn_ae :
      (fun y ↦ ENNReal.ofReal (w y * ((μ_u.bind T).rnDeriv π y).toReal)) =ᵐ[π]
        fun y ↦ (μ_u.bind T).rnDeriv π y * ENNReal.ofReal (w y) := by
    filter_upwards [hlt] with y hy
    rw [ENNReal.ofReal_mul (hw_nn y), ENNReal.ofReal_toReal hy.ne, mul_comm]
  have hfn_meas :
      AEStronglyMeasurable (fun y ↦ w y * ((μ_u.bind T).rnDeriv π y).toReal) π :=
    (hw_meas.mul (Measure.measurable_rnDeriv _ π).ennreal_toReal).aestronglyMeasurable
  have hint_lhs : Integrable (fun y ↦ w y * ((μ_u.bind T).rnDeriv π y).toReal) π := by
    refine ⟨hfn_meas, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have henorm :
        (fun y ↦ ‖w y * ((μ_u.bind T).rnDeriv π y).toReal‖ₑ) =ᵐ[π]
          fun y ↦ (μ_u.bind T).rnDeriv π y * ENNReal.ofReal (w y) := by
      filter_upwards [hfn_ae] with y hy
      rw [← ofReal_norm, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (hw_nn y) ENNReal.toReal_nonneg), hy]
    rw [lintegral_congr_ae henorm, hlin]
    exact huw_fin
  have hprod_meas : AEStronglyMeasurable (fun p : X × X ↦ max (u p.1) 0 * w p.2) (π ⊗ₘ T) := by
    have hm : AEMeasurable u (π ⊗ₘ T).fst := by
      rw [Measure.fst_compProd]
      exact hu.aestronglyMeasurable.aemeasurable
    exact ((hm.comp_measurable measurable_fst).max aemeasurable_const).aestronglyMeasurable.mul
      (hw_meas.comp measurable_snd).aestronglyMeasurable
  refine ⟨hint_lhs, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae
      (ae_of_all π fun y ↦ mul_nonneg (hw_nn y) ENNReal.toReal_nonneg) hfn_meas,
    integral_eq_lintegral_of_nonneg_ae
      (f := fun p : X × X ↦ max (u p.1) 0 * w p.2)
      (ae_of_all _ fun p ↦ mul_nonneg (le_max_right (u p.1) 0) (hw_nn p.2)) hprod_meas,
    lintegral_congr_ae hfn_ae, hlin]
  congr 1
  exact lintegral_congr hprod_eq

/-- Signed-$g$ helper for `integral_mul_adjointOp_eq_integral_mul_markovStepOp`: for
$u \in L^1(\pi)$ bounded by $|f|$ and $\pi$-a.e. strongly measurable $g$ with
$(x, y) \mapsto f(x) g(y)$ integrable on $\pi \otimes_m T$, both
$y \mapsto g(y) \cdot (\mathrm{d}((u_+\,\mathrm{d}\pi) T)/\mathrm{d}\pi)(y)$ and
$(x, y) \mapsto \max(u(x), 0) g(y)$ are integrable with equal expectations. -/
private lemma integrable_and_integral_mul_rnDeriv_signed (hT : T.Invariant π)
    {f u g : X → ℝ} (hu : Integrable u π) (hu_le : ∀ x, u x ≤ |f x|)
    (hg : AEStronglyMeasurable g π)
    (hfg : Integrable (fun p : X × X ↦ f p.1 * g p.2) (π ⊗ₘ T)) :
    Integrable
        (fun y ↦ g y * (((π.withDensity fun x ↦ ENNReal.ofReal (u x)).bind T).rnDeriv π y).toReal)
        π ∧
      Integrable (fun p : X × X ↦ max (u p.1) 0 * g p.2) (π ⊗ₘ T) ∧
      ∫ y, g y * (((π.withDensity fun x ↦ ENNReal.ofReal (u x)).bind T).rnDeriv π y).toReal ∂π =
        ∫ p, max (u p.1) 0 * g p.2 ∂(π ⊗ₘ T) := by
  let g₀ : X → ℝ := hg.mk g
  have hg₀_meas : Measurable g₀ := hg.stronglyMeasurable_mk.measurable
  have hg_snd_ae : ∀ᵐ p ∂(π ⊗ₘ T), g p.2 = g₀ p.2 := by
    have hmap : ∀ᵐ y ∂(π ⊗ₘ T).snd, g y = g₀ y := by
      rw [Measure.snd_compProd, hT.def]
      exact hg.ae_eq_mk
    exact ae_of_ae_map measurable_snd.aemeasurable hmap
  have hfg₀ : Integrable (fun p : X × X ↦ f p.1 * g₀ p.2) (π ⊗ₘ T) :=
    hfg.congr (hg_snd_ae.mono fun p hp ↦ by dsimp only; rw [hp])
  obtain ⟨hi_pos, he_pos⟩ := integrable_and_integral_mul_rnDeriv_bind_withDensity hT hu
    (hg₀_meas.max measurable_const) (fun y ↦ le_max_right (g₀ y) 0)
    (lintegral_ofReal_mul_lt_top_of_integrable hfg₀ hu_le (fun y ↦ le_max_right (g₀ y) 0)
      (fun y ↦ max_le (le_abs_self (g₀ y)) (abs_nonneg (g₀ y))))
  obtain ⟨hi_neg, he_neg⟩ := integrable_and_integral_mul_rnDeriv_bind_withDensity hT
    (w := fun y ↦ max (-g₀ y) 0) hu (hg₀_meas.neg.max measurable_const)
    (fun y ↦ le_max_right (-g₀ y) 0)
    (lintegral_ofReal_mul_lt_top_of_integrable hfg₀ hu_le (fun y ↦ le_max_right (-g₀ y) 0)
      (fun y ↦ max_le (neg_le_abs (g₀ y)) (abs_nonneg (g₀ y))))
  have hg₀_split : ∀ z, max (g₀ z) 0 - max (-g₀ z) 0 = g₀ z := fun z ↦ by
    rcases le_total 0 (g₀ z) with h | h
    · simp [h, neg_nonpos.mpr h]
    · simp [h, neg_nonneg.mpr h]
  have hlhs_ae :
      ((fun y ↦ max (g₀ y) 0 *
          (((π.withDensity fun x ↦ ENNReal.ofReal (u x)).bind T).rnDeriv π y).toReal) -
        fun y ↦ max (-g₀ y) 0 *
          (((π.withDensity fun x ↦ ENNReal.ofReal (u x)).bind T).rnDeriv π y).toReal) =ᵐ[π]
        fun y ↦ g y *
          (((π.withDensity fun x ↦ ENNReal.ofReal (u x)).bind T).rnDeriv π y).toReal := by
    filter_upwards [hg.ae_eq_mk] with y hy
    change g y = g₀ y at hy
    dsimp only [Pi.sub_apply]
    rw [← sub_mul, hg₀_split y, hy]
  have hu_fst : AEMeasurable (fun p : X × X ↦ u p.1) (π ⊗ₘ T) := by
    have hm : AEMeasurable u (π ⊗ₘ T).fst := by
      rw [Measure.fst_compProd]
      exact hu.aestronglyMeasurable.aemeasurable
    exact hm.comp_measurable measurable_fst
  have hp_quad : ∀ w : X → ℝ, Measurable w → (∀ y, 0 ≤ w y) → (∀ y, w y ≤ |g₀ y|) →
      Integrable (fun p : X × X ↦ max (u p.1) 0 * w p.2) (π ⊗ₘ T) := by
    intro w hwm hw0 hw
    refine hfg₀.norm.mono'
      ((hu_fst.max aemeasurable_const).aestronglyMeasurable.mul
        (hwm.comp measurable_snd).aestronglyMeasurable)
      (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (le_max_right (u p.1) 0) (hw0 p.2)),
      Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (max_le (hu_le p.1) (abs_nonneg _)) (hw p.2) (hw0 p.2) (abs_nonneg _)
  have hpi_pos := hp_quad (fun y ↦ max (g₀ y) 0) (hg₀_meas.max measurable_const)
    (fun y ↦ le_max_right (g₀ y) 0) (fun y ↦ max_le (le_abs_self (g₀ y)) (abs_nonneg (g₀ y)))
  have hpi_neg := hp_quad (fun y ↦ max (-g₀ y) 0) (hg₀_meas.neg.max measurable_const)
    (fun y ↦ le_max_right (-g₀ y) 0) (fun y ↦ max_le (neg_le_abs (g₀ y)) (abs_nonneg (g₀ y)))
  have hrhs_ae :
      ((fun p : X × X ↦ max (u p.1) 0 * max (g₀ p.2) 0) -
        fun p : X × X ↦ max (u p.1) 0 * max (-g₀ p.2) 0) =ᵐ[π ⊗ₘ T]
        fun p : X × X ↦ max (u p.1) 0 * g p.2 := by
    filter_upwards [hg_snd_ae] with p hp
    dsimp only [Pi.sub_apply]
    rw [← mul_sub, hg₀_split p.2, hp]
  refine ⟨(hi_pos.sub hi_neg).congr hlhs_ae, (hpi_pos.sub hpi_neg).congr hrhs_ae, ?_⟩
  rw [← integral_congr_ae hlhs_ae, integral_sub' hi_pos hi_neg, he_pos, he_neg,
    ← integral_sub' hpi_pos hpi_neg, integral_congr_ae hrhs_ae]

/-- Under $f \in L^1(\pi)$, $g$ $\pi$-almost everywhere strongly measurable, and
$(x, y) \mapsto f(x) g(y)$ integrable with respect to $\pi \otimes_m T$, the product
$y \mapsto g(y) T^\star f(y)$ is $\pi$-integrable. -/
theorem integrable_mul_adjointOp (hT : T.Invariant π) {f g : X → ℝ}
    (hf : Integrable f π) (hg : AEStronglyMeasurable g π)
    (hfg : Integrable (fun p : X × X ↦ f p.1 * g p.2) (π ⊗ₘ T)) :
    Integrable (fun y ↦ g y * adjointOp T π f y) π := by
  have hpos := (integrable_and_integral_mul_rnDeriv_signed hT hf (fun x ↦ le_abs_self (f x))
    hg hfg).1
  have hneg := (integrable_and_integral_mul_rnDeriv_signed hT (u := fun x ↦ -f x) hf.neg
    (fun x ↦ neg_le_abs (f x)) hg hfg).1
  refine (hpos.sub hneg).congr ?_
  filter_upwards [adjointOp_ae_eq_toReal_rnDeriv_sub T π f] with y hadj
  dsimp only [Pi.sub_apply]
  rw [hadj, mul_sub]

/-- Under $f \in L^1(\pi)$, $g$ $\pi$-almost everywhere strongly measurable, and
$(x, y) \mapsto f(x) g(y)$ integrable with respect to $\pi \otimes_m T$, the product
$x \mapsto f(x) (T g)(x)$ is $\pi$-integrable. -/
theorem integrable_mul_markovStepOp (hT : T.Invariant π) {f g : X → ℝ}
    (hf : Integrable f π) (hg : AEStronglyMeasurable g π)
    (hfg : Integrable (fun p : X × X ↦ f p.1 * g p.2) (π ⊗ₘ T)) :
    Integrable (fun x ↦ f x * markovStepOp T g x) π := by
  have hm : AEStronglyMeasurable (fun x ↦ f x * markovStepOp T g x) π :=
    hf.aestronglyMeasurable.mul (aestronglyMeasurable_markovStepOp hT hg)
  refine hfg.integral_norm_compProd.mono' hm (ae_of_all π fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, markovStepOp_apply, ← Real.norm_eq_abs (∫ y, g y ∂(T x))]
  calc
    |f x| * ‖∫ y, g y ∂(T x)‖ ≤ |f x| * ∫ y, ‖g y‖ ∂(T x) :=
      mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm g) (abs_nonneg (f x))
    _ = ∫ y, |f x| * ‖g y‖ ∂(T x) := (integral_const_mul |f x| _).symm
    _ = ∫ y, ‖f x * g y‖ ∂(T x) := by
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]

/-- **Adjoint expectation duality.** For a $\pi$-invariant Markov kernel $T$, $f \in L^1(\pi)$,
$\pi$-almost everywhere strongly measurable $g : X \to \mathbb{R}$, and $(x, y) \mapsto f(x) g(y)$
integrable under $\pi \otimes_m T$,
$\int g(y) (T^\star f)(y)\,\pi(\mathrm{d}y) = \int f(x) (T g)(x)\,\pi(\mathrm{d}x)$. -/
theorem integral_mul_adjointOp_eq_integral_mul_markovStepOp (hT : T.Invariant π)
    {f g : X → ℝ} (hf : Integrable f π) (hg : AEStronglyMeasurable g π)
    (hfg : Integrable (fun p : X × X ↦ f p.1 * g p.2) (π ⊗ₘ T)) :
    ∫ y, g y * adjointOp T π f y ∂π = ∫ x, f x * markovStepOp T g x ∂π := by
  obtain ⟨hi_pos, hpi_pos, he_pos⟩ := integrable_and_integral_mul_rnDeriv_signed hT hf
    (fun x ↦ le_abs_self (f x)) hg hfg
  obtain ⟨hi_neg, hpi_neg, he_neg⟩ := integrable_and_integral_mul_rnDeriv_signed hT
    (u := fun x ↦ -f x) hf.neg (fun x ↦ neg_le_abs (f x)) hg hfg
  have hlhs_ae :
      (fun y ↦ g y * adjointOp T π f y) =ᵐ[π]
        ((fun y ↦ g y *
            (((π.withDensity fun x ↦ ENNReal.ofReal (f x)).bind T).rnDeriv π y).toReal) -
          fun y ↦ g y *
            (((π.withDensity fun x ↦ ENNReal.ofReal (-f x)).bind T).rnDeriv π y).toReal) := by
    filter_upwards [adjointOp_ae_eq_toReal_rnDeriv_sub T π f] with y hadj
    dsimp only [Pi.sub_apply]
    rw [hadj, mul_sub]
  have hrhs_eq :
      ((fun p : X × X ↦ max (f p.1) 0 * g p.2) -
        fun p : X × X ↦ max (-f p.1) 0 * g p.2) = fun p : X × X ↦ f p.1 * g p.2 := by
    ext p
    dsimp only [Pi.sub_apply]
    rw [← sub_mul]
    rcases le_total 0 (f p.1) with h | h <;> simp [h, neg_nonpos.mpr, neg_nonneg.mpr]
  rw [integral_congr_ae hlhs_ae, integral_sub' hi_pos hi_neg, he_pos, he_neg,
    ← integral_sub' hpi_pos hpi_neg, hrhs_eq, Measure.integral_compProd hfg]
  refine integral_congr_ae ?_
  filter_upwards [hfg.ae_of_compProd] with x _
  by_cases hfx : f x = 0
  · simp [hfx]
  · rw [integral_const_mul, markovStepOp_apply]

/-- Automatic $(\pi \otimes_m T)$-integrability of $(x, y) \mapsto f(x) g(y)$ when
$f \in L^1(\pi)$ and $g$ is bounded and measurable. -/
private lemma integrable_compProd_mul_of_isBoundedMeasurable {f g : X → ℝ}
    (hf : Integrable f π) (hg : IsBoundedMeasurable g) :
    Integrable (fun p : X × X ↦ f p.1 * g p.2) (π ⊗ₘ T) := by
  obtain ⟨M, hM⟩ := hg.exists_abs_le
  have hf_fst : Integrable (fun p : X × X ↦ f p.1) (π ⊗ₘ T) := by
    have hm : Integrable f (π ⊗ₘ T).fst := by
      rwa [Measure.fst_compProd]
    exact hm.comp_measurable measurable_fst
  refine (hf_fst.norm.const_mul (max M 0)).mono'
    (hf_fst.aestronglyMeasurable.mul (hg.measurable.comp measurable_snd).aestronglyMeasurable)
    (ae_of_all _ fun p ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right ((hM p.2).trans (le_max_left M 0)) (abs_nonneg (f p.1))

/-- If $f \in L^1(\pi)$ and $g$ is bounded and measurable, then $y \mapsto g(y) T^\star f(y)$ is
$\pi$-integrable. -/
theorem integrable_mul_adjointOp_of_isBoundedMeasurable (hT : T.Invariant π)
    {f g : X → ℝ} (hf : Integrable f π) (hg : IsBoundedMeasurable g) :
    Integrable (fun y ↦ g y * adjointOp T π f y) π :=
  integrable_mul_adjointOp hT hf hg.measurable.aestronglyMeasurable
    (integrable_compProd_mul_of_isBoundedMeasurable hf hg)

/-- If $f \in L^1(\pi)$ and $g$ is bounded and measurable, then $x \mapsto f(x) (T g)(x)$ is
$\pi$-integrable. -/
theorem integrable_mul_markovStepOp_of_isBoundedMeasurable (hT : T.Invariant π)
    {f g : X → ℝ} (hf : Integrable f π) (hg : IsBoundedMeasurable g) :
    Integrable (fun x ↦ f x * markovStepOp T g x) π :=
  integrable_mul_markovStepOp hT hf hg.measurable.aestronglyMeasurable
    (integrable_compProd_mul_of_isBoundedMeasurable hf hg)

/-- **Adjoint duality for bounded measurable test functions.** For a $\pi$-invariant Markov kernel
$T$, $f \in L^1(\pi)$, and bounded measurable $g : X \to \mathbb{R}$,
$\int g(y) (T^\star f)(y)\,\pi(\mathrm{d}y) = \int f(x) (T g)(x)\,\pi(\mathrm{d}x)$. -/
theorem integral_mul_adjointOp_of_isBoundedMeasurable (hT : T.Invariant π)
    {f g : X → ℝ} (hf : Integrable f π) (hg : IsBoundedMeasurable g) :
    ∫ y, g y * adjointOp T π f y ∂π = ∫ x, f x * markovStepOp T g x ∂π :=
  integral_mul_adjointOp_eq_integral_mul_markovStepOp hT hf hg.measurable.aestronglyMeasurable
    (integrable_compProd_mul_of_isBoundedMeasurable hf hg)

/-- Pushforward measure evaluation via `adjointOp`: for a finite measure $\mu \ll \pi$ and
measurable event $A$, $(\mu T)(A) = \int \mathbf{1}_A \cdot T^\star(\mathrm{d}\mu/\mathrm{d}\pi)\,
\mathrm{d}\pi$. -/
theorem bind_real_apply_eq_integral_adjointOp (hT : T.Invariant π) {μ : Measure X}
    [IsFiniteMeasure μ] (hμπ : μ ≪ π) {A : Set X} (hA : MeasurableSet A) :
    (μ.bind T).real A =
      ∫ y, (A.indicator 1 : X → ℝ) y *
        adjointOp T π (fun x ↦ (μ.rnDeriv π x).toReal) y ∂π := by
  have hac : μ.bind T ≪ π := absolutelyContinuous_bind hT hμπ
  have h1 : (μ.bind T).real A = ∫ y, (A.indicator 1 : X → ℝ) y ∂(μ.bind T) := by
    rw [integral_indicator hA]
    simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one]
  rw [h1, ← MeasureTheory.integral_toReal_rnDeriv_mul hac]
  refine integral_congr_ae ?_
  filter_upwards [toReal_rnDeriv_bind_ae_eq_adjointOp hT hμπ] with y hy
  rw [hy, mul_comm]

/-- Pushforward measure evaluation via `markovStepOp`: for a finite measure $\mu \ll \pi$ and
measurable event $A$, $(\mu T)(A) = \int (\mathrm{d}\mu/\mathrm{d}\pi) \cdot T\mathbf{1}_A\,
\mathrm{d}\pi$. -/
theorem bind_real_apply_eq_integral_markovStepOp (hT : T.Invariant π) {μ : Measure X}
    [IsFiniteMeasure μ] (hμπ : μ ≪ π) {A : Set X} (hA : MeasurableSet A) :
    (μ.bind T).real A =
      ∫ x, (μ.rnDeriv π x).toReal * markovStepOp T (A.indicator 1) x ∂π := by
  rw [bind_real_apply_eq_integral_adjointOp hT hμπ hA]
  exact integral_mul_adjointOp_of_isBoundedMeasurable hT Measure.integrable_toReal_rnDeriv
    (isBoundedMeasurable_indicator_one hA)

/-! #### Almost-everywhere linearity and constant preservation of `adjointOp` -/

/-- Set-integral identity for `adjointOp`: for $f \in L^1(\pi)$ and measurable $B$,
$\int_B T^\star f\,\mathrm{d}\pi = \int f \cdot (T \mathbf{1}_B)\,\mathrm{d}\pi$. -/
private lemma setIntegral_adjointOp (hT : T.Invariant π) {f : X → ℝ}
    (hf : Integrable f π) {B : Set X} (hB : MeasurableSet B) :
    ∫ y in B, adjointOp T π f y ∂π = ∫ x, f x * markovStepOp T (B.indicator 1) x ∂π := by
  rw [← integral_indicator hB]
  have hind : B.indicator (adjointOp T π f) =
      fun y ↦ (B.indicator 1 : X → ℝ) y * adjointOp T π f y := by
    ext y
    by_cases hy : y ∈ B <;> simp [hy]
  rw [hind]
  exact integral_mul_adjointOp_of_isBoundedMeasurable hT hf (isBoundedMeasurable_indicator_one hB)

/-- A $\pi$-invariant Markov kernel's adjoint fixes constant functions $\pi$-almost everywhere. -/
theorem adjointOp_const_ae (hT : T.Invariant π) (c : ℝ) :
    adjointOp T π (fun _ ↦ c) =ᵐ[π] fun _ ↦ c := by
  refine (integrable_adjointOp hT (integrable_const c)).ae_eq_of_forall_setIntegral_eq _ _
    (integrable_const c) fun B hB _ ↦ ?_
  rw [setIntegral_adjointOp hT (integrable_const c) hB, integral_const_mul,
    integral_markovStepOp hT (isBoundedMeasurable_indicator_one hB).integrable_finite,
    integral_indicator hB]
  simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, one_mul, mul_comm]

/-- Almost-everywhere scalar homogeneity of `adjointOp` on $L^1(\pi)$. -/
theorem adjointOp_const_mul_ae (hT : T.Invariant π) {f : X → ℝ}
    (hf : Integrable f π) (c : ℝ) :
    adjointOp T π (fun x ↦ c * f x) =ᵐ[π] fun y ↦ c * adjointOp T π f y := by
  refine (integrable_adjointOp hT (hf.const_mul c)).ae_eq_of_forall_setIntegral_eq _ _
    ((integrable_adjointOp hT hf).const_mul c) fun B hB _ ↦ ?_
  calc
    ∫ y in B, adjointOp T π (fun x ↦ c * f x) y ∂π
        = ∫ x, c * f x * markovStepOp T (B.indicator 1) x ∂π :=
          setIntegral_adjointOp hT (hf.const_mul c) hB
    _ = ∫ x, c * (f x * markovStepOp T (B.indicator 1) x) ∂π :=
          integral_congr_ae (ae_of_all π fun _ ↦ mul_assoc c _ _)
    _ = c * ∫ x, f x * markovStepOp T (B.indicator 1) x ∂π := integral_const_mul c _
    _ = c * ∫ y in B, adjointOp T π f y ∂π := by rw [setIntegral_adjointOp hT hf hB]
    _ = ∫ y in B, c * adjointOp T π f y ∂π := (integral_const_mul c _).symm

/-- Almost-everywhere additivity of `adjointOp` on $L^1(\pi)$. -/
theorem adjointOp_add_ae (hT : T.Invariant π) {f₁ f₂ : X → ℝ}
    (hf₁ : Integrable f₁ π) (hf₂ : Integrable f₂ π) :
    adjointOp T π (f₁ + f₂) =ᵐ[π] adjointOp T π f₁ + adjointOp T π f₂ := by
  refine (integrable_adjointOp hT (hf₁.add hf₂)).ae_eq_of_forall_setIntegral_eq _ _
    ((integrable_adjointOp hT hf₁).add (integrable_adjointOp hT hf₂)) fun B hB _ ↦ ?_
  have hB_bm := isBoundedMeasurable_indicator_one hB
  simp only [Pi.add_apply]
  rw [setIntegral_adjointOp hT (hf₁.add hf₂) hB,
    integral_add (integrable_adjointOp hT hf₁).integrableOn
      (integrable_adjointOp hT hf₂).integrableOn,
    setIntegral_adjointOp hT hf₁ hB, setIntegral_adjointOp hT hf₂ hB,
    ← integral_add (integrable_mul_markovStepOp_of_isBoundedMeasurable hT hf₁ hB_bm)
      (integrable_mul_markovStepOp_of_isBoundedMeasurable hT hf₂ hB_bm)]
  exact integral_congr_ae (ae_of_all π fun x ↦ add_mul (f₁ x) (f₂ x) _)

/-! #### Self-adjointness of reversible Markov kernels -/

/-- A $\pi$-reversible Markov kernel induces a coordinate-swap-symmetric joint measure
$\pi \otimes_m T$ on $X \times X$. -/
theorem map_swap_compProd_eq_of_isReversible (hrev : T.IsReversible π) :
    (π ⊗ₘ T).map Prod.swap = π ⊗ₘ T := by
  refine Measure.ext_prod fun {A B} hA hB ↦ ?_
  have hswap : Prod.swap ⁻¹' (A ×ˢ B) = B ×ˢ A := by
    ext ⟨x, y⟩
    simp [and_comm]
  rw [Measure.map_apply measurable_swap (hA.prod hB), hswap,
    Measure.compProd_apply_prod hB hA, Measure.compProd_apply_prod hA hB]
  exact hrev hB hA

/-- **Self-adjointness under reversibility.** If $T$ is a $\pi$-reversible Markov kernel on a
probability space $(X, \pi)$ and $f \in L^1(\pi)$, then $T^\star f =^{\text{a.e.}} T f$ under
$\pi$. -/
theorem adjointOp_ae_eq_markovStepOp_of_isReversible (hrev : T.IsReversible π) {f : X → ℝ}
    (hf : Integrable f π) : adjointOp T π f =ᵐ[π] markovStepOp T f := by
  have hT : T.Invariant π := hrev.invariant
  refine (integrable_adjointOp hT hf).ae_eq_of_forall_setIntegral_eq _ _
    (integrable_markovStepOp hT hf) fun B hB _ ↦ ?_
  have hB_bm := isBoundedMeasurable_indicator_one hB
  have hprod_int := integrable_compProd_mul_of_isBoundedMeasurable (T := T) hf hB_bm
  rw [setIntegral_adjointOp hT hf hB]
  have hlhs : ∫ x, f x * markovStepOp T (B.indicator 1) x ∂π =
      ∫ p, f p.1 * (B.indicator 1 : X → ℝ) p.2 ∂(π ⊗ₘ T) := by
    rw [Measure.integral_compProd hprod_int]
    refine integral_congr_ae ?_
    filter_upwards [hprod_int.ae_of_compProd] with x _
    by_cases hfx : f x = 0
    · simp [hfx]
    · rw [integral_const_mul, markovStepOp_apply]
  have hswap_int : Integrable (fun p : X × X ↦ (B.indicator 1 : X → ℝ) p.1 * f p.2) (π ⊗ₘ T) := by
    have hmap_int : Integrable (fun p : X × X ↦ f p.1 * (B.indicator 1 : X → ℝ) p.2)
        ((π ⊗ₘ T).map Prod.swap) := (map_swap_compProd_eq_of_isReversible hrev).symm ▸ hprod_int
    have hcomp := (integrable_map_measure hmap_int.aestronglyMeasurable
      measurable_swap.aemeasurable).mp hmap_int
    exact hcomp.congr (ae_of_all _ fun p ↦ mul_comm (f p.2) _)
  have hmap_meas : AEStronglyMeasurable (fun p : X × X ↦ f p.1 * (B.indicator 1 : X → ℝ) p.2)
      ((π ⊗ₘ T).map Prod.swap) :=
    (map_swap_compProd_eq_of_isReversible hrev).symm ▸ hprod_int.aestronglyMeasurable
  rw [hlhs, ← map_swap_compProd_eq_of_isReversible hrev,
    integral_map measurable_swap.aemeasurable hmap_meas]
  have hcomm :
      ∫ p, f (Prod.swap p).1 * (B.indicator 1 : X → ℝ) (Prod.swap p).2 ∂(π ⊗ₘ T) =
        ∫ p, (B.indicator 1 : X → ℝ) p.1 * f p.2 ∂(π ⊗ₘ T) :=
    integral_congr_ae (ae_of_all _ fun p ↦ mul_comm (f p.2) _)
  rw [hcomm, Measure.integral_compProd hswap_int, ← integral_indicator hB]
  refine integral_congr_ae ?_
  filter_upwards [ae_integrable_of_integrable hT hf] with x _
  by_cases hxB : x ∈ B
  · simp [hxB, markovStepOp_apply]
  · simp [hxB]

end AdjointInvariant

/-! ### 4. One-step hyper-contractivity and Kullback–Leibler entropy contraction -/

section HypercontractivityAndEntropy

variable {X : Type*} [MeasurableSpace X]

/-- **One-step $(p \to q)$-hyper-contractivity** of a transition kernel $T$ with respect to a
reference measure $\pi$: for every $f \in L^p(\pi)$, $\|T f\|_{L^q(\pi)} \le \|f\|_{L^p(\pi)}$. -/
def IsHypercontractive (T : Kernel X X) (π : Measure X) (p q : ℝ) : Prop :=
  ∀ f : X → ℝ, MemLp f (ENNReal.ofReal p) π →
    eLpNorm (markovStepOp T f) (ENNReal.ofReal q) π ≤ eLpNorm f (ENNReal.ofReal p) π

/-- Definitional unfolding of `IsHypercontractive`. -/
theorem isHypercontractive_def (T : Kernel X X) (π : Measure X) (p q : ℝ) :
    IsHypercontractive T π p q =
      (∀ f : X → ℝ, MemLp f (ENNReal.ofReal p) π →
        eLpNorm (markovStepOp T f) (ENNReal.ofReal q) π ≤ eLpNorm f (ENNReal.ofReal p) π) := rfl

/-- Unfolding equivalence for `IsHypercontractive`. -/
@[simp, grind =]
theorem isHypercontractive_iff (T : Kernel X X) (π : Measure X) (p q : ℝ) :
    IsHypercontractive T π p q ↔
      ∀ f : X → ℝ, MemLp f (ENNReal.ofReal p) π →
        eLpNorm (markovStepOp T f) (ENNReal.ofReal q) π ≤ eLpNorm f (ENNReal.ofReal p) π :=
  Iff.rfl

/-- Every $\pi$-invariant Markov kernel is $(p \to p)$-contractive for every $p \ge 1$. -/
theorem isHypercontractive_self {T : Kernel X X} [IsMarkovKernel T] {π : Measure X}
    (hT : T.Invariant π) {p : ℝ} (hp : 1 ≤ p) : IsHypercontractive T π p p :=
  fun _ hf ↦ eLpNorm_markovStepOp_le hT (ENNReal.one_le_ofReal.mpr hp) hf

/-- Equivalence between `IsHypercontractive` and the real Bochner integral inequality
$\bigl(\int |T f|^q\,\mathrm{d}\pi\bigr)^{1/q} \le \bigl(\int |f|^p\,\mathrm{d}\pi\bigr)^{1/p}$
for a $\pi$-invariant kernel $T$ and $1 \le p \le q$. -/
theorem isHypercontractive_iff_rpow_integral {T : Kernel X X} {π : Measure X}
    (hT : T.Invariant π) {p q : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q) :
    IsHypercontractive T π p q ↔
      ∀ f : X → ℝ, MemLp f (ENNReal.ofReal p) π →
        MemLp (markovStepOp T f) (ENNReal.ofReal q) π ∧
          (∫ x, |markovStepOp T f x| ^ q ∂π) ^ (1 / q) ≤ (∫ x, |f x| ^ p ∂π) ^ (1 / p) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hq_pos : 0 < q := hp_pos.trans_le hpq
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq_pos).ne'
  refine ⟨fun h f hf ↦ ?_, fun h f hf ↦ ?_⟩
  · have hle := h f hf
    have hTf_meas : AEStronglyMeasurable (markovStepOp T f) π :=
      aestronglyMeasurable_markovStepOp hT hf.aestronglyMeasurable
    have hTq : MemLp (markovStepOp T f) (ENNReal.ofReal q) π :=
      memLp_iff.mpr (hle.trans_lt hf.eLpNorm_lt_top)
    refine ⟨hTq, ?_⟩
    have htr := ENNReal.toReal_mono hf.eLpNorm_ne_top hle
    rw [toReal_eLpNorm, toReal_eLpNorm,
      lpNorm_eq_integral_norm_rpow_toReal hq0 ENNReal.ofReal_ne_top hTf_meas,
      lpNorm_eq_integral_norm_rpow_toReal hp0 ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
      ENNReal.toReal_ofReal hq_pos.le, ENNReal.toReal_ofReal hp_pos.le, ← one_div, ← one_div] at htr
    simpa only [Real.norm_eq_abs] using htr
  · obtain ⟨hTq, hrpow⟩ := h f hf
    rw [← ofReal_lpNorm hTq, ← ofReal_lpNorm hf,
      lpNorm_eq_integral_norm_rpow_toReal hq0 ENNReal.ofReal_ne_top hTq.aestronglyMeasurable,
      lpNorm_eq_integral_norm_rpow_toReal hp0 ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
      ENNReal.toReal_ofReal hq_pos.le, ENNReal.toReal_ofReal hp_pos.le, ← one_div, ← one_div]
    simpa only [Real.norm_eq_abs] using ENNReal.ofReal_le_ofReal hrpow

/-- **Banach operator-norm characterization of hyper-contractivity.** For a $\pi$-invariant Markov
kernel $T$ and $p, q \ge 1$, `IsHypercontractive T π p q` holds if and only if `markovStepOp T`
induces a bounded linear operator $L : L^p(\pi) \to L^q(\pi)$ of operator norm $\|L\| \le 1$. -/
theorem isHypercontractive_iff_exists_clm_norm_le_one {T : Kernel X X}
    [IsMarkovKernel T] {π : Measure X} (hT : T.Invariant π) {p q : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)] :
    IsHypercontractive T π p q ↔
      ∃ L : Lp ℝ (ENNReal.ofReal p) π →L[ℝ] Lp ℝ (ENNReal.ofReal q) π,
        (∀ f : Lp ℝ (ENNReal.ofReal p) π, (L f : X → ℝ) =ᵐ[π] markovStepOp T f) ∧ ‖L‖ ≤ 1 := by
  refine ⟨fun h ↦ ?_, fun ⟨L, hL_ae, hL_norm⟩ f hf ↦ ?_⟩
  · have hmem : ∀ f : X → ℝ,
        MemLp f (ENNReal.ofReal p) π → MemLp (markovStepOp T f) (ENNReal.ofReal q) π :=
      fun f hf ↦ memLp_iff.mpr ((h f hf).trans_lt hf.eLpNorm_lt_top)
    let L : Lp ℝ (ENNReal.ofReal p) π →L[ℝ] Lp ℝ (ENNReal.ofReal q) π :=
      LinearMap.mkContinuous (stepLinearMap hT Fact.out hmem) 1 fun f ↦ by
        rw [one_mul]
        change ‖(hmem f (Lp.memLp f)).toLp (markovStepOp T f)‖ ≤ ‖f‖
        rw [Lp.norm_toLp, Lp.norm_def]
        exact ENNReal.toReal_mono (Lp.memLp f).eLpNorm_ne_top (h f (Lp.memLp f))
    exact ⟨L, fun f ↦ MemLp.coeFn_toLp (hmem f (Lp.memLp f)),
      LinearMap.mkContinuous_norm_le _ zero_le_one _⟩
  · let f_lp : Lp ℝ (ENNReal.ofReal p) π := hf.toLp f
    have hf_ae : (f_lp : X → ℝ) =ᵐ[T ∘ₘ π] f := by
      rw [hT.def]
      exact hf.coeFn_toLp
    have hstep_ae : markovStepOp T f_lp =ᵐ[π] markovStepOp T f := by
      filter_upwards [Measure.ae_ae_of_ae_comp hf_ae] with x hx
      exact markovStepOp_congr T hx
    have hLf_ae : (L f_lp : X → ℝ) =ᵐ[π] markovStepOp T f := (hL_ae f_lp).trans hstep_ae
    rw [← eLpNorm_congr_ae hLf_ae, ← Lp.eNorm_def, ← eLpNorm_congr_ae hf.coeFn_toLp,
      ← Lp.eNorm_def, ← ofReal_norm, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    calc
      ‖L f_lp‖ ≤ ‖L‖ * ‖f_lp‖ := ContinuousLinearMap.le_opNorm L f_lp
      _ ≤ 1 * ‖f_lp‖ := mul_le_mul_of_nonneg_right hL_norm (norm_nonneg f_lp)
      _ = ‖f_lp‖ := one_mul ‖f_lp‖

/-- **One-step relative-entropy contraction** of a transition kernel $T$ with respect to $\pi$ with
rate constant $\theta \in \mathbb{R}$: for every probability measure $\mu$ on $(X, \mathcal{A})$,
$\mathrm{H}(\mu T \mid \pi) \le \theta\,\mathrm{H}(\mu \mid \pi)$. -/
def HasEntropyContraction (T : Kernel X X) (π : Measure X) (θ : ℝ) : Prop :=
  ∀ (μ : Measure X) [IsProbabilityMeasure μ],
    InformationTheory.klDiv (μ.bind T) π ≤ ENNReal.ofReal θ * InformationTheory.klDiv μ π

/-- Definitional unfolding of `HasEntropyContraction`. -/
theorem hasEntropyContraction_def (T : Kernel X X) (π : Measure X) (θ : ℝ) :
    HasEntropyContraction T π θ =
      (∀ (μ : Measure X) [IsProbabilityMeasure μ],
        InformationTheory.klDiv (μ.bind T) π ≤
          ENNReal.ofReal θ * InformationTheory.klDiv μ π) := rfl

/-- Unfolding equivalence for `HasEntropyContraction`. -/
@[simp, grind =]
theorem hasEntropyContraction_iff (T : Kernel X X) (π : Measure X) (θ : ℝ) :
    HasEntropyContraction T π θ ↔
      ∀ (μ : Measure X) [IsProbabilityMeasure μ],
        InformationTheory.klDiv (μ.bind T) π ≤
          ENNReal.ofReal θ * InformationTheory.klDiv μ π := Iff.rfl

/-- For $\theta > 0$, `HasEntropyContraction` is equivalent to finiteness preservation and the
real-valued inequality $(\mathrm{H}(\mu T \mid \pi)).\mathrm{toReal} \le \theta \cdot
(\mathrm{H}(\mu \mid \pi)).\mathrm{toReal}$ whenever $\mathrm{H}(\mu \mid \pi) < \infty$. -/
theorem hasEntropyContraction_iff_toReal (T : Kernel X X) (π : Measure X) {θ : ℝ} (hθ : 0 < θ) :
    HasEntropyContraction T π θ ↔
      ∀ (μ : Measure X) [IsProbabilityMeasure μ],
        InformationTheory.klDiv μ π ≠ ∞ →
          InformationTheory.klDiv (μ.bind T) π ≠ ∞ ∧
            (InformationTheory.klDiv (μ.bind T) π).toReal ≤
              θ * (InformationTheory.klDiv μ π).toReal := by
  refine ⟨fun h μ _ hfin ↦ ?_, fun h μ _ ↦ ?_⟩
  · have hle := h μ
    have hrhs_ne : ENNReal.ofReal θ * InformationTheory.klDiv μ π ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
    refine ⟨ne_top_of_le_ne_top hrhs_ne hle, ?_⟩
    have htr := ENNReal.toReal_mono hrhs_ne hle
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hθ.le] at htr
  · rcases eq_or_ne (InformationTheory.klDiv μ π) ∞ with htop | hfin
    · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hθ).ne']
      exact le_top
    · obtain ⟨hne, htr⟩ := h μ hfin
      calc
        InformationTheory.klDiv (μ.bind T) π
            = ENNReal.ofReal (InformationTheory.klDiv (μ.bind T) π).toReal :=
          (ENNReal.ofReal_toReal hne).symm
        _ ≤ ENNReal.ofReal (θ * (InformationTheory.klDiv μ π).toReal) :=
          ENNReal.ofReal_le_ofReal htr
        _ = ENNReal.ofReal θ * ENNReal.ofReal (InformationTheory.klDiv μ π).toReal :=
          ENNReal.ofReal_mul hθ.le
        _ = ENNReal.ofReal θ * InformationTheory.klDiv μ π := by rw [ENNReal.ofReal_toReal hfin]

/-- By the Kullback–Leibler data-processing inequality, every $\pi$-invariant Markov kernel on a
probability space $(X, \pi)$ satisfies entropy contraction at $\theta = 1$. -/
theorem hasEntropyContraction_one {T : Kernel X X} [IsMarkovKernel T] {π : Measure X}
    [IsProbabilityMeasure π] (hT : T.Invariant π) : HasEntropyContraction T π 1 := by
  intro μ _
  rw [ENNReal.ofReal_one, one_mul]
  nth_rw 1 [← hT.def]
  exact InformationTheory.klDiv_comp_right_le μ π T

end HypercontractivityAndEntropy

section KlDivFormulas

variable {X : Type*} [MeasurableSpace X]

/-- For probability measures $\mu \ll \pi$ with $\mu$-integrable log-likelihood ratio, the
Kullback–Leibler divergence equals $\mathrm{ofReal}\bigl(\int \log(\mathrm{d}\mu/\mathrm{d}\pi)\,
\mathrm{d}\mu\bigr)$. -/
theorem klDiv_prob_eq_of_ac {μ π : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure π]
    (hμπ : μ ≪ π) (hint : Integrable (llr μ π) μ) :
    InformationTheory.klDiv μ π = ENNReal.ofReal (∫ x, Real.log (μ.rnDeriv π x).toReal ∂μ) := by
  rw [InformationTheory.klDiv_of_ac_of_integrable hμπ hint, probReal_univ, probReal_univ,
    add_sub_cancel_right]
  rfl

/-- Real-valued Kullback–Leibler divergence formula for probability measures $\mu \ll \pi$:
$(\mathrm{H}(\mu \mid \pi)).\mathrm{toReal} =
\int \log(\mathrm{d}\mu/\mathrm{d}\pi)\,\mathrm{d}\mu$. -/
theorem toReal_klDiv_prob_of_ac {μ π : Measure X} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure π] (hμπ : μ ≪ π) :
    (InformationTheory.klDiv μ π).toReal = ∫ x, Real.log (μ.rnDeriv π x).toReal ∂μ := by
  rw [InformationTheory.toReal_klDiv_of_measure_eq hμπ (by simp)]
  rfl

end KlDivFormulas

end Papers.arxiv_2602_17305
