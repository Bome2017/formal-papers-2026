module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Angel Reyero-Lobo, Michele Meziu, Sebastian Uriel Arias, and Peter Grünwald, "Sequential
Conditional Independence Testing with Machine Learning Models", arXiv:2610.11388 (v1),
https://arxiv.org/abs/2610.11388v1. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2610_11388/README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Probability.CondVar
public import Mathlib.Probability.Moments.SubGaussian
public import Papers.arxiv_2610_11388.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Probability.Moments.Variance

/-!
# Small-Signal E-Power Regime, Sub-Gaussian Bounds, and Marginal-Variance Repair

This module formalizes the small-signal e-power theory from Section 3.1.3 and Appendix E.3 of
Reyero-Lobo, Meziu, Arias, and Grünwald, *Sequential Conditional Independence Testing with Machine
Learning Models* (`arXiv:2610.11388v1`), under standard Lean axioms.

## Main declarations

- `expEPower_ge_of_subgaussian`, `expEPower_opt_ge_of_subgaussian`: sub-Gaussian quadratic lower
  bound on exponential e-power and optimal quadratic growth `Δ ^ 2 / (2 * σ ^ 2)`.
- `lossCGF`, `lossCGF_zero`, `hasDerivAt_lossCGF_zero`, `deriv_lossCGF_zero`,
  `hasDerivAt_deriv_lossCGF_zero`, `deriv_deriv_lossCGF_zero`: conditional log-MGF derivatives.
- `condLossVar`, `expEPower_isBigO_taylor`, `cbDiff`, `integral_cbDiff_sq_eq`,
  `cbRBEPower_isBigO_taylor`: second-order Taylor expansions of exponential and coin-betting
  e-powers around zero.
- `dummyMarginal`, `condLossVar_add_variance_condMean`, `condLossVar_le_marginal_var`: law of total
  variance relating conditional loss variance to marginal dummy variance.
- `thm_small_signal_repaired_exp`, `thm_small_signal_repaired_cb`,
  `thm_small_signal_of_ae_const_condMean`: repaired small-signal optimality theorem and constant
  conditional-mean specialization.
- Explicit counterexamples refuting the literal marginal-variance statements and showing
  coin-betting can beat every exponential e-variable are proved in
  `SmallSignalCounterexamples.lean`.

## Source correspondence

- Section 3.1.3 (sub-Gaussian lower bound, non-dominance discussion)
  and Appendix E.3 (`\label{app:small_signal}`, CGF and coin-betting expansions).

## Formalization Notes

In `ml_e_values_AISTATS.tex` (`\label{thm:small_signal}` at lines 422--460, and line 2160 in
Appendix E.3), the theorem defines `σ_0^2` and `σ_1^2` as the marginal variances of
`l(m(X̃, Z), Y)` and `l(m(X, Z), Y)`, whereas the Appendix E.3 proof computes the expected
conditional variance `condLossVar` (lines 1940--2018) and the difference variance `Var[cbDiff]`
(lines 2130--2160, falsely asserting `Var[cbDiff] + Δ^2 = σ_1^2 + Δ^2` at line 2160). We prove
the repaired theorem and the exact constant-mean specialization here, and the formal counterexample
refuting the literal marginal-variance formulas in `SmallSignalCounterexamples.lean`.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory Topology

namespace Papers.arxiv_2610_11388

private lemma nonneg_of_prob_abs_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {f : α → ℝ} {M : ℝ} (hbdd : ∀ ω, |f ω| ≤ M) : 0 ≤ M := by
  by_contra! hM
  have : IsEmpty α := ⟨fun a ↦ absurd ((abs_nonneg (f a)).trans (hbdd a)) hM.not_ge⟩
  exact IsProbabilityMeasure.ne_zero μ (Measure.eq_zero_of_isEmpty μ)

private lemma abs_integral_le_bound {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {f : α → ℝ} {M : ℝ} (hf : Integrable f μ)
    (hbdd : ∀ ω, |f ω| ≤ M) : |∫ ω, f ω ∂μ| ≤ M := by
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono hf.norm (integrable_const M)
    fun ω ↦ by rw [Real.norm_eq_abs]; exact hbdd ω).trans_eq (by simp))

private lemma integral_exp_pos {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf : Integrable (fun a ↦ Real.exp (f a)) μ) :
    0 < ∫ a, Real.exp (f a) ∂μ := by
  rw [integral_pos_iff_support_of_nonneg (fun _ ↦ (Real.exp_pos _).le) hf,
    show Function.support (fun a ↦ Real.exp (f a)) = univ by ext; simp, measure_univ]
  exact zero_lt_one

/-! ### 1. Sub-Gaussian lower bound on exponential e-power (`L400-417`) -/

section SubGaussianLowerBound

variable {𝓧 𝓨 𝓨' 𝓩 : Type*} [MeasurableSpace 𝓧] [MeasurableSpace 𝓩]

private lemma cgf_centered_subG_nonneg {μ : Measure 𝓧} [IsProbabilityMeasure μ]
    {X : 𝓧 → ℝ} {c : ℝ≥0} (hsubG : HasSubgaussianMGF X c μ) (hmean : ∫ x, X x ∂μ = 0)
    (t : ℝ) : 0 ≤ cgf X μ t := by
  have hjensen := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (Eventually.of_forall fun _ ↦ mem_univ _) (hsubG.integrable.const_mul t)
    (hsubG.integrable_exp_mul t)
  simp only [integral_const_mul, hmean, mul_zero, Real.exp_zero] at hjensen
  exact Real.log_nonneg hjensen

/-- **Sub-Gaussian lower bound on exponential e-power**: when the centered dummy loss
`x' ↦ l (m (x', z), y) - ∫ x'', l (m (x'', z), y) ∂K z` is `σ`-sub-Gaussian under `K z` for
each `(y, z)`, the real e-power of `expEVal K m l η` satisfies
`realEPower Q (expEVal K m l η) ≥ η * kernelPredictivenessSignal K m l Q - (σ ^ 2 * η ^ 2) / 2`. -/
theorem expEPower_ge_of_subgaussian [MeasurableSpace 𝓨] [MeasurableSpace 𝓨']
    {K : Kernel 𝓩 𝓧} [IsMarkovKernel K]
    {m : 𝓧 × 𝓩 → 𝓨'} {l : 𝓨' × 𝓨 → ℝ} {Q : Measure (𝓧 × 𝓨 × 𝓩)} [IsProbabilityMeasure Q]
    {σ : ℝ} (hm : Measurable m) (hl : Measurable l)
    (hint_obs : Integrable (fun p : 𝓧 × 𝓨 × 𝓩 ↦ l (m (p.1, p.2.2), p.2.1)) Q)
    (hint_cond : Integrable (fun p : 𝓧 × 𝓨 × 𝓩 ↦ ∫ x', l (m (x', p.2.2), p.2.1) ∂K p.2.2) Q)
    (hsubG : ∀ y z, HasSubgaussianMGF
      (fun x' ↦ l (m (x', z), y) - ∫ x'', l (m (x'', z), y) ∂K z) ⟨σ ^ 2, sq_nonneg σ⟩ (K z))
    (η : ℝ) :
    η * kernelPredictivenessSignal K m l Q - (σ ^ 2 * η ^ 2) / 2 ≤
      realEPower Q (expEVal K m l η) := by
  let μYZ : 𝓨 → 𝓩 → ℝ := fun y z ↦ ∫ x', l (m (x', z), y) ∂K z
  let Xc : 𝓨 → 𝓩 → 𝓧 → ℝ := fun y z x' ↦ l (m (x', z), y) - μYZ y z
  have hXc_mean : ∀ y z, ∫ x', Xc y z x' ∂K z = 0 := fun y z ↦ by
    have hl_int : Integrable (fun x' ↦ l (m (x', z), y)) (K z) :=
      ((hsubG y z).integrable.add (integrable_const (μYZ y z))).congr
        (Eventually.of_forall fun x' ↦ sub_add_cancel _ _)
    simp [Xc, integral_sub hl_int (integrable_const _), μYZ]
  have hint_exp : ∀ y z, Integrable (fun x' ↦ Real.exp (-η * l (m (x', z), y))) (K z) :=
    fun y z ↦ by
      rw [show (fun x' ↦ Real.exp (-η * l (m (x', z), y))) =
          fun x' ↦ Real.exp (-η * μYZ y z) * Real.exp (-η * Xc y z x') from funext fun x' ↦ by
        rw [← Real.exp_add]; congr 1; simp only [Xc]; ring]
      exact ((hsubG y z).integrable_exp_mul (-η)).const_mul _
  have hlog_eq : ∀ y z, Real.log (∫ x', Real.exp (-η * l (m (x', z), y)) ∂K z) =
      -η * μYZ y z + cgf (Xc y z) (K z) (-η) := fun y z ↦ by
    have hint_eq : ∫ x', Real.exp (-η * l (m (x', z), y)) ∂K z =
        Real.exp (-η * μYZ y z) * mgf (Xc y z) (K z) (-η) := by
      rw [mgf, ← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun x' ↦ by
        simp only [← Real.exp_add, Xc]; congr 1; ring)
    rw [hint_eq, Real.log_mul (Real.exp_pos _).ne'
      (mgf_pos ((hsubG y z).integrable_exp_mul (-η))).ne', Real.log_exp]; rfl
  have hcgf_bounds : ∀ y z, 0 ≤ cgf (Xc y z) (K z) (-η) ∧
      cgf (Xc y z) (K z) (-η) ≤ (σ ^ 2 * η ^ 2) / 2 := fun y z ↦
    ⟨cgf_centered_subG_nonneg (hsubG y z) (hXc_mean y z) (-η), by
      have h := (hsubG y z).cgf_le (-η); simp only [neg_sq] at h; exact h⟩
  have hden_sm : StronglyMeasurable
      (fun yz : 𝓨 × 𝓩 ↦ ∫ x', Real.exp (-η * l (m (x', yz.2), yz.1)) ∂K yz.2) :=
    ((by fun_prop : Measurable fun q : (𝓨 × 𝓩) × 𝓧 ↦
      Real.exp (-η * l (m (q.2, q.1.2), q.1.1))).stronglyMeasurable).integral_kernel_prod_right'
      (κ := Kernel.prodMkLeft 𝓨 K)
  have hcgf_int : Integrable (fun p : 𝓧 × 𝓨 × 𝓩 ↦ cgf (Xc p.2.1 p.2.2) (K p.2.2) (-η)) Q := by
    have heq : (fun p : 𝓧 × 𝓨 × 𝓩 ↦ cgf (Xc p.2.1 p.2.2) (K p.2.2) (-η)) =
        fun p ↦ Real.log (∫ x', Real.exp (-η * l (m (x', p.2.2), p.2.1)) ∂K p.2.2) +
          η * μYZ p.2.1 p.2.2 := by ext p; rw [hlog_eq]; ring
    exact Integrable.of_bound (by
      rw [heq]; exact (Real.measurable_log.comp
        (hden_sm.measurable.comp measurable_snd)).aestronglyMeasurable.add
        (hint_cond.aestronglyMeasurable.const_mul η)) ((σ ^ 2 * η ^ 2) / 2)
      (Eventually.of_forall fun p ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hcgf_bounds p.2.1 p.2.2).1]
        exact (hcgf_bounds p.2.1 p.2.2).2)
  have hpw : ∀ p : 𝓧 × 𝓨 × 𝓩, Real.log (expEVal K m l η p) =
      η * (μYZ p.2.1 p.2.2 - l (m (p.1, p.2.2), p.2.1)) -
        cgf (Xc p.2.1 p.2.2) (K p.2.2) (-η) := fun p ↦ by
    rw [expEVal_def, Real.log_div (Real.exp_pos _).ne'
      (integral_exp_pos (K p.2.2) (hint_exp p.2.1 p.2.2)).ne', Real.log_exp, hlog_eq]; ring
  have hint_diff : Integrable (fun p : 𝓧 × 𝓨 × 𝓩 ↦
      μYZ p.2.1 p.2.2 - l (m (p.1, p.2.2), p.2.1)) Q := hint_cond.sub hint_obs
  have hint_sub : Integrable (fun p ↦
      η * (μYZ p.2.1 p.2.2 - l (m (p.1, p.2.2), p.2.1)) - σ ^ 2 * η ^ 2 / 2) Q :=
    (hint_diff.const_mul η).sub (integrable_const _)
  have hlog_int : Integrable (fun p ↦ Real.log (expEVal K m l η p)) Q := by
    rw [show (fun p ↦ Real.log (expEVal K m l η p)) = fun p ↦
      η * (μYZ p.2.1 p.2.2 - l (m (p.1, p.2.2), p.2.1)) -
        cgf (Xc p.2.1 p.2.2) (K p.2.2) (-η) from funext hpw]
    exact (hint_diff.const_mul η).sub hcgf_int
  have hint_le := integral_mono hint_sub hlog_int
    (fun p ↦ by dsimp only; rw [hpw p]; linarith [(hcgf_bounds p.2.1 p.2.2).2])
  rw [integral_sub (hint_diff.const_mul η) (integrable_const _), integral_const_mul,
    integral_sub hint_cond hint_obs, integral_const, probReal_univ, one_smul] at hint_le
  rwa [realEPower_def, kernelPredictivenessSignal_def]

/-- Negated-loss variant of `expEPower_ge_of_subgaussian`. -/
theorem expEPower_ge_of_subgaussian_neg [MeasurableSpace 𝓨] [MeasurableSpace 𝓨']
    {K : Kernel 𝓩 𝓧} [IsMarkovKernel K]
    {m : 𝓧 × 𝓩 → 𝓨'} {l : 𝓨' × 𝓨 → ℝ} {Q : Measure (𝓧 × 𝓨 × 𝓩)} [IsProbabilityMeasure Q]
    {σ : ℝ} (hm : Measurable m) (hl : Measurable l)
    (hint_obs : Integrable (fun p : 𝓧 × 𝓨 × 𝓩 ↦ l (m (p.1, p.2.2), p.2.1)) Q)
    (hint_cond : Integrable (fun p : 𝓧 × 𝓨 × 𝓩 ↦ ∫ x', l (m (x', p.2.2), p.2.1) ∂K p.2.2) Q)
    (hsubG : ∀ y z, HasSubgaussianMGF
      (fun x' ↦ -(l (m (x', z), y) - ∫ x'', l (m (x'', z), y) ∂K z)) ⟨σ ^ 2, sq_nonneg σ⟩ (K z))
    (η : ℝ) :
    η * kernelPredictivenessSignal K m l Q - (σ ^ 2 * η ^ 2) / 2 ≤
      realEPower Q (expEVal K m l η) :=
  expEPower_ge_of_subgaussian hm hl hint_obs hint_cond
    (fun y z ↦ (hsubG y z).neg.congr (Eventually.of_forall fun _ ↦ by simp)) η

/-- **Optimal quadratic growth under sub-Gaussianity**: at
`η = kernelPredictivenessSignal K m l Q / σ ^ 2` (`0 < σ`),
`realEPower Q (expEVal K m l η) ≥ Δ ^ 2 / (2 * σ ^ 2)`. -/
theorem expEPower_opt_ge_of_subgaussian [MeasurableSpace 𝓨] [MeasurableSpace 𝓨']
    {K : Kernel 𝓩 𝓧} [IsMarkovKernel K]
    {m : 𝓧 × 𝓩 → 𝓨'} {l : 𝓨' × 𝓨 → ℝ} {Q : Measure (𝓧 × 𝓨 × 𝓩)} [IsProbabilityMeasure Q]
    {σ : ℝ} (hσ : 0 < σ) (hm : Measurable m) (hl : Measurable l)
    (hint_obs : Integrable (fun p : 𝓧 × 𝓨 × 𝓩 ↦ l (m (p.1, p.2.2), p.2.1)) Q)
    (hint_cond : Integrable (fun p : 𝓧 × 𝓨 × 𝓩 ↦
      ∫ x', l (m (x', p.2.2), p.2.1) ∂K p.2.2) Q)
    (hsubG : ∀ y z, HasSubgaussianMGF
      (fun x' ↦ l (m (x', z), y) - ∫ x'', l (m (x'', z), y) ∂K z)
      ⟨σ ^ 2, sq_nonneg σ⟩ (K z)) :
    kernelPredictivenessSignal K m l Q ^ 2 / (2 * σ ^ 2) ≤
      realEPower Q (expEVal K m l (kernelPredictivenessSignal K m l Q / σ ^ 2)) := by
  have h := expEPower_ge_of_subgaussian hm hl hint_obs hint_cond hsubG
    (kernelPredictivenessSignal K m l Q / σ ^ 2)
  rwa [show (kernelPredictivenessSignal K m l Q / σ ^ 2) * kernelPredictivenessSignal K m l Q -
      (σ ^ 2 * (kernelPredictivenessSignal K m l Q / σ ^ 2) ^ 2) / 2 =
      kernelPredictivenessSignal K m l Q ^ 2 / (2 * σ ^ 2) by field_simp [hσ.ne']; ring] at h

end SubGaussianLowerBound

/-! ### 2. Conditional loss CGF derivatives and second-order Taylor expansions (`L1788-2161`) -/

section CGFAndTaylor

variable {𝓧 𝓨 𝓨' 𝓩 : Type*} [MeasurableSpace 𝓧] [MeasurableSpace 𝓩]

/-- **Conditional loss cumulant-generating function**
`ψ(η) = log E_{X̃ ~ K z}[exp(-η * l(m(X̃, z), y))]`. -/
@[expose] noncomputable def lossCGF (K : Kernel 𝓩 𝓧) (m : 𝓧 × 𝓩 → 𝓨') (l : 𝓨' × 𝓨 → ℝ)
    (y : 𝓨) (z : 𝓩) (η : ℝ) : ℝ :=
  Real.log (∫ x', Real.exp (-η * l (m (x', z), y)) ∂K z)

/-- Definitional expansion of `lossCGF`. -/
lemma lossCGF_def (K : Kernel 𝓩 𝓧) (m : 𝓧 × 𝓩 → 𝓨') (l : 𝓨' × 𝓨 → ℝ) (y : 𝓨) (z : 𝓩) :
    lossCGF K m l y z = fun η ↦ Real.log (∫ x', Real.exp (-η * l (m (x', z), y)) ∂K z) := rfl

/-- Pointwise evaluation of `lossCGF`. -/
lemma lossCGF_apply (K : Kernel 𝓩 𝓧) (m : 𝓧 × 𝓩 → 𝓨') (l : 𝓨' × 𝓨 → ℝ)
    (y : 𝓨) (z : 𝓩) (η : ℝ) :
    lossCGF K m l y z η = Real.log (∫ x', Real.exp (-η * l (m (x', z), y)) ∂K z) := rfl

/-- `lossCGF` agrees with `ProbabilityTheory.cgf` of the negated loss `-l (m (x', z), y)`. -/
lemma lossCGF_eq_cgf (K : Kernel 𝓩 𝓧) (m : 𝓧 × 𝓩 → 𝓨') (l : 𝓨' × 𝓨 → ℝ)
    (y : 𝓨) (z : 𝓩) :
    lossCGF K m l y z = cgf (fun x' ↦ -l (m (x', z), y)) (K z) := by
  ext η; simp [lossCGF_apply, cgf, mgf, neg_mul, mul_neg]

/-- Evaluation of `lossCGF` at `η = 0`: `lossCGF K m l y z 0 = 0`. -/
@[simp, grind =]
lemma lossCGF_zero (K : Kernel 𝓩 𝓧) [IsMarkovKernel K] (m : 𝓧 × 𝓩 → 𝓨') (l : 𝓨' × 𝓨 → ℝ)
    (y : 𝓨) (z : 𝓩) :
    lossCGF K m l y z 0 = 0 := by simp [lossCGF_apply]

private lemma mem_int_exp_of_abs_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {X : α → ℝ} {M : ℝ}
    (hX : AEMeasurable X μ) (hbdd : ∀ ω, |X ω| ≤ M) (t : ℝ) :
    t ∈ interior (integrableExpSet X μ) := by
  have huniv : integrableExpSet X μ = Set.univ := by
    ext u; refine ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ ?_⟩
    exact integrable_exp_mul_of_mem_Icc hX (Eventually.of_forall fun ω ↦ abs_le.mp (hbdd ω))
  rw [huniv, interior_univ]; exact Set.mem_univ t

private lemma iteratedDeriv_two_cgf_zero {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {X : α → ℝ} {M : ℝ}
    (hX : AEMeasurable X μ) (hbdd : ∀ ω, |X ω| ≤ M) :
    iteratedDeriv 2 (cgf X μ) 0 = Var[X; μ] := by
  have h0 := mem_int_exp_of_abs_le hX hbdd 0
  have hX_lp : MemLp X 2 μ :=
    memLp_of_bounded (Eventually.of_forall fun ω ↦ abs_le.mp (hbdd ω)) hX.aestronglyMeasurable 2
  rw [iteratedDeriv_two_cgf h0, deriv_cgf_zero h0, probReal_univ, div_one, mgf_zero, div_one,
    variance_eq_sub hX_lp]
  simp [zero_mul, Real.exp_zero, Pi.pow_apply]

/-- First derivative of `lossCGF K m l y z` at `0` (as `HasDerivAt`) when bounded. -/
theorem hasDerivAt_lossCGF_zero {K : Kernel 𝓩 𝓧} [IsMarkovKernel K]
    {m : 𝓧 × 𝓩 → 𝓨'} {l : 𝓨' × 𝓨 → ℝ} {y : 𝓨} {z : 𝓩} {M : ℝ}
    (hm_loss : AEMeasurable (fun x' ↦ l (m (x', z), y)) (K z))
    (hl_bdd : ∀ x', |l (m (x', z), y)| ≤ M) :
    HasDerivAt (lossCGF K m l y z) (-(∫ x', l (m (x', z), y) ∂K z)) 0 := by
  let X : 𝓧 → ℝ := fun x' ↦ -l (m (x', z), y)
  have hX_m : AEMeasurable X (K z) := hm_loss.neg
  have h0 := mem_int_exp_of_abs_le hX_m (fun x' ↦ (abs_neg _).trans_le (hl_bdd x')) 0
  have hd : deriv (cgf X (K z)) 0 = -(∫ x', l (m (x', z), y) ∂K z) := by
    rw [deriv_cgf_zero h0, probReal_univ, div_one]; simp [X, integral_neg]
  rw [lossCGF_eq_cgf, ← hd]
  exact (analyticAt_cgf h0).differentiableAt.hasDerivAt

/-- First derivative of `lossCGF K m l y z` at `0` equals `-(∫ x', l (m (x', z), y) ∂K z)`. -/
theorem deriv_lossCGF_zero {K : Kernel 𝓩 𝓧} [IsMarkovKernel K]
    {m : 𝓧 × 𝓩 → 𝓨'} {l : 𝓨' × 𝓨 → ℝ} {y : 𝓨} {z : 𝓩} {M : ℝ}
    (hm_loss : AEMeasurable (fun x' ↦ l (m (x', z), y)) (K z))
    (hl_bdd : ∀ x', |l (m (x', z), y)| ≤ M) :
    deriv (lossCGF K m l y z) 0 = -(∫ x', l (m (x', z), y) ∂K z) :=
  (hasDerivAt_lossCGF_zero hm_loss hl_bdd).deriv

/-- Second derivative of `lossCGF K m l y z` at `0` (as `HasDerivAt` of `deriv (lossCGF ...)`)
equals `Var[fun x' ↦ l (m (x', z), y); K z]`. -/
theorem hasDerivAt_deriv_lossCGF_zero {K : Kernel 𝓩 𝓧} [IsMarkovKernel K]
    {m : 𝓧 × 𝓩 → 𝓨'} {l : 𝓨' × 𝓨 → ℝ} {y : 𝓨} {z : 𝓩} {M : ℝ}
    (hm_loss : AEMeasurable (fun x' ↦ l (m (x', z), y)) (K z))
    (hl_bdd : ∀ x', |l (m (x', z), y)| ≤ M) :
    HasDerivAt (deriv (lossCGF K m l y z)) (Var[fun x' ↦ l (m (x', z), y); K z]) 0 := by
  let X : 𝓧 → ℝ := fun x' ↦ -l (m (x', z), y)
  have hX_m : AEMeasurable X (K z) := hm_loss.neg
  have hX_bdd : ∀ x', |X x'| ≤ M := fun x' ↦ (abs_neg _).trans_le (hl_bdd x')
  have h0 := mem_int_exp_of_abs_le hX_m hX_bdd 0
  have hd2 : iteratedDeriv 2 (cgf X (K z)) 0 = Var[fun x' ↦ l (m (x', z), y); K z] := by
    rw [iteratedDeriv_two_cgf_zero hX_m hX_bdd]
    simpa [X] using variance_fun_neg (X := fun x' ↦ l (m (x', z), y)) (μ := K z)
  rw [lossCGF_eq_cgf]
  have heq : deriv (deriv (cgf X (K z))) 0 = Var[fun x' ↦ l (m (x', z), y); K z] := by
    rw [← iteratedDeriv_one (f := cgf X (K z)), ← iteratedDeriv_succ,
      show (1 : ℕ) + 1 = 2 from rfl, hd2]
  rw [← heq]
  exact (analyticAt_cgf h0).deriv.differentiableAt.hasDerivAt

/-- Second derivative of `lossCGF K m l y z` at `0` equals `Var[fun x' ↦ l (m (x', z), y); K z]`. -/
theorem deriv_deriv_lossCGF_zero {K : Kernel 𝓩 𝓧} [IsMarkovKernel K]
    {m : 𝓧 × 𝓩 → 𝓨'} {l : 𝓨' × 𝓨 → ℝ} {y : 𝓨} {z : 𝓩} {M : ℝ}
    (hm_loss : AEMeasurable (fun x' ↦ l (m (x', z), y)) (K z))
    (hl_bdd : ∀ x', |l (m (x', z), y)| ≤ M) :
    deriv (deriv (lossCGF K m l y z)) 0 = Var[fun x' ↦ l (m (x', z), y); K z] :=
  (hasDerivAt_deriv_lossCGF_zero hm_loss hl_bdd).deriv

private lemma abs_moment_ratio_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {X : α → ℝ} {M : ℝ}
    (hX : AEMeasurable X μ) (hbdd : ∀ ω, |X ω| ≤ M) (k : ℕ) (u : ℝ) :
    |μ[fun ω ↦ X ω ^ k * Real.exp (u * X ω)] / mgf X μ u| ≤ M ^ k := by
  have hint0 : Integrable (fun ω ↦ Real.exp (u * X ω)) μ :=
    interior_subset (s := integrableExpSet X μ) (mem_int_exp_of_abs_le hX hbdd u)
  have hmgf_pos := mgf_pos hint0
  have hpw : ∀ ω, ‖X ω ^ k * Real.exp (u * X ω)‖ ≤ M ^ k * Real.exp (u * X ω) := fun ω ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) (hbdd ω) k) (Real.exp_pos _).le
  have hint_k : Integrable (fun ω ↦ X ω ^ k * Real.exp (u * X ω)) μ :=
    (hint0.const_mul (M ^ k)).mono'
      (((hX.pow_const k).mul
        (Real.measurable_exp.comp_aemeasurable (hX.const_mul u))).aestronglyMeasurable)
      (Eventually.of_forall hpw)
  rw [abs_div, abs_of_pos hmgf_pos, div_le_iff₀ hmgf_pos, ← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans
    ((integral_mono hint_k.norm (hint0.const_mul _) hpw).trans_eq (integral_const_mul _ _))

private lemma abs_iteratedDeriv_three_cgf_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {X : α → ℝ} {M : ℝ}
    (hX : AEMeasurable X μ) (hbdd : ∀ ω, |X ω| ≤ M) (u : ℝ) :
    |iteratedDeriv 3 (cgf X μ) u| ≤ 6 * M ^ 3 := by
  let M_k : ℕ → ℝ → ℝ := fun k t ↦ ∫ ω, X ω ^ k * Real.exp (t * X ω) ∂μ
  let Z : ℝ → ℝ := fun t ↦ mgf X μ t
  have hmem := mem_int_exp_of_abs_le hX hbdd
  have hZ_eq : Z = M_k 0 := by ext t; simp [Z, mgf, M_k]
  have hZ_pos : ∀ t, 0 < Z t :=
    fun t ↦ mgf_pos (interior_subset (s := integrableExpSet X μ) (hmem t))
  let r : ℕ → ℝ → ℝ := fun k t ↦ M_k k t / Z t
  have hr_deriv : ∀ k t, HasDerivAt (r k) (r (k + 1) t - r k t * r 1 t) t := fun k t ↦ by
    have hZ_d : HasDerivAt Z (M_k 1 t) t := by
      rw [hZ_eq]; exact hasDerivAt_integral_pow_mul_exp_real (hmem t) 0
    refine ((hasDerivAt_integral_pow_mul_exp_real (hmem t) k).div
      hZ_d (hZ_pos t).ne').congr_deriv ?_
    dsimp only [r, M_k]; field_simp [(hZ_pos t).ne']
  have heq : iteratedDeriv 2 (cgf X μ) = fun t ↦ r 2 t - r 1 t ^ 2 := by
    ext t; rw [iteratedDeriv_two_cgf (hmem t), deriv_cgf (hmem t)]; simp [r, M_k, Z]
  have hd : HasDerivAt (iteratedDeriv 2 (cgf X μ))
      (r 3 u - 3 * (r 2 u * r 1 u) + 2 * r 1 u ^ 3) u := by
    rw [heq]; refine ((hr_deriv 2 u).sub ((hr_deriv 1 u).pow 2)).congr_deriv ?_; simp; ring
  rw [iteratedDeriv_succ, hd.deriv]
  have hM_nn := nonneg_of_prob_abs_le μ hbdd
  have h1 : |r 1 u| ≤ M := by simpa [r, M_k, Z, pow_one] using abs_moment_ratio_le hX hbdd 1 u
  have h2 : |r 2 u| ≤ M ^ 2 := abs_moment_ratio_le hX hbdd 2 u
  have h3 : |r 3 u| ≤ M ^ 3 := abs_moment_ratio_le hX hbdd 3 u
  have h21 : |r 2 u * r 1 u| ≤ M ^ 3 := by
    rw [abs_mul]; exact (mul_le_mul h2 h1 (abs_nonneg _) (pow_nonneg hM_nn 2)).trans_eq (by ring)
  have h13 : |r 1 u ^ 3| ≤ M ^ 3 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) h1 3
  refine (abs_add_le _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
  rw [abs_mul (3 : ℝ), abs_mul (2 : ℝ), (by norm_num : |(3 : ℝ)| = 3),
    (by norm_num : |(2 : ℝ)| = 2)]
  linarith

private lemma iteratedDerivWithin_uIcc_zero {f : ℝ → ℝ} {η : ℝ} (hη : η ≠ 0)
    (hf : ContDiffAt ℝ ⊤ f 0) (k : ℕ) :
    iteratedDerivWithin k f (uIcc 0 η) 0 = iteratedDeriv k f 0 := by
  rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDeriv_eq_iteratedFDeriv,
    iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_uIcc hη.symm)
      (hf.of_le le_top) left_mem_uIcc]

private lemma abs_cgf_sub_taylor_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {X : α → ℝ} {M : ℝ}
    (hX : AEMeasurable X μ) (hbdd : ∀ ω, |X ω| ≤ M) (η : ℝ) :
    |cgf X μ η - (η * μ[X] + (η ^ 2 / 2) * Var[X; μ])| ≤ M ^ 3 * |η| ^ 3 := by
  rcases eq_or_ne η 0 with rfl | hη; · simp
  have hmem := mem_int_exp_of_abs_le hX hbdd
  have hcd : ContDiff ℝ 3 (cgf X μ) :=
    contDiff_iff_contDiffAt.mpr fun t ↦ (analyticAt_cgf (hmem t)).contDiffAt.of_le le_top
  obtain ⟨u, _, hu_eq⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (f := cgf X μ) (n := 2) hη.symm hcd.contDiffOn
  have heq_it := iteratedDerivWithin_uIcc_zero hη (analyticAt_cgf (hmem 0)).contDiffAt
  have htay : taylorWithinEval (cgf X μ) 2 (uIcc 0 η) 0 η = η * μ[X] + (η ^ 2 / 2) * Var[X; μ] := by
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one, sub_zero,
      iteratedDerivWithin_zero, smul_eq_mul, cgf_zero, Nat.factorial_one, pow_one,
      Nat.factorial_two, Nat.cast_ofNat]
    rw [heq_it 1, heq_it 2, iteratedDeriv_one, deriv_cgf_zero (hmem 0), probReal_univ, div_one,
      iteratedDeriv_two_cgf_zero hX hbdd]; ring
  rw [htay] at hu_eq
  rw [hu_eq, sub_zero, abs_div, abs_mul, abs_pow,
    abs_of_pos (by positivity : (0 : ℝ) < (Nat.factorial 3 : ℝ)),
    show (Nat.factorial 3 : ℝ) = 6 by norm_num]
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (abs_iteratedDeriv_three_cgf_le hX hbdd u) (by positivity)) (by norm_num)).trans_eq (by ring)

private lemma abs_deriv_cgf_sub_linear_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {X : α → ℝ} {M : ℝ}
    (hX : AEMeasurable X μ) (hbdd : ∀ ω, |X ω| ≤ M) (η : ℝ) :
    |deriv (cgf X μ) η - (μ[X] + η * Var[X; μ])| ≤ 3 * M ^ 3 * η ^ 2 := by
  have hmem := mem_int_exp_of_abs_le hX hbdd
  rcases eq_or_ne η 0 with rfl | hη; · simp [deriv_cgf_zero (hmem 0)]
  have hcd : ContDiff ℝ 2 (deriv (cgf X μ)) :=
    contDiff_iff_contDiffAt.mpr fun t ↦ (analyticAt_cgf (hmem t)).deriv.contDiffAt.of_le le_top
  obtain ⟨u, _, hu_eq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (f := deriv (cgf X μ)) (n := 1) hη.symm hcd.contDiffOn
  have heq_it1 := iteratedDerivWithin_uIcc_zero hη (analyticAt_cgf (hmem 0)).deriv.contDiffAt 1
  have htay : taylorWithinEval (deriv (cgf X μ)) 1 (uIcc 0 η) 0 η = μ[X] + η * Var[X; μ] := by
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one, sub_zero,
      iteratedDerivWithin_zero, smul_eq_mul, Nat.factorial_one, pow_one]
    rw [deriv_cgf_zero (hmem 0), probReal_univ, div_one, heq_it1, iteratedDeriv_one,
      ← iteratedDeriv_one (f := cgf X μ), ← iteratedDeriv_succ, show (1 : ℕ) + 1 = 2 from rfl,
      iteratedDeriv_two_cgf_zero hX hbdd]; ring
  rw [htay] at hu_eq
  rw [hu_eq, sub_zero, abs_div, abs_mul, abs_pow,
    abs_of_pos (by positivity : (0 : ℝ) < (Nat.factorial 2 : ℝ)), ← sq_abs η,
    show (Nat.factorial 2 : ℝ) = 2 by norm_num, show (1 + 1 : ℕ) = 2 from rfl,
    ← iteratedDeriv_succ']
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (abs_iteratedDeriv_three_cgf_le hX hbdd u) (by positivity)) (by norm_num)).trans_eq (by ring)

/-- **Uniform cubic remainder bound for `lossCGF`**: when `|l (m (x', z), y)| ≤ M`,
`|lossCGF K m l y z η - (-η * E[l | y, z] + (η ^ 2 / 2) * Var[l; K z])| ≤ M ^ 3 * |η| ^ 3`. -/
theorem abs_lossCGF_sub_taylor_le {K : Kernel 𝓩 𝓧} [IsMarkovKernel K]
    {m : 𝓧 × 𝓩 → 𝓨'} {l : 𝓨' × 𝓨 → ℝ} {y : 𝓨} {z : 𝓩} {M : ℝ}
    (hm_loss : AEMeasurable (fun x' ↦ l (m (x', z), y)) (K z))
    (hl_bdd : ∀ x', |l (m (x', z), y)| ≤ M) (η : ℝ) :
    |lossCGF K m l y z η -
        (-η * (∫ x', l (m (x', z), y) ∂K z) +
          (η ^ 2 / 2) * Var[fun x' ↦ l (m (x', z), y); K z])| ≤
      M ^ 3 * |η| ^ 3 := by
  let X : 𝓧 → ℝ := fun x' ↦ -l (m (x', z), y)
  have h := abs_cgf_sub_taylor_le hm_loss.neg (fun x' ↦ (abs_neg _).trans_le (hl_bdd x')) η
  have hvar : Var[X; K z] = Var[fun x' ↦ l (m (x', z), y); K z] := variance_fun_neg
  have hmean : ∫ x', X x' ∂K z = -(∫ x', l (m (x', z), y) ∂K z) := by simp [X, integral_neg]
  change |cgf X (K z) η - (η * (∫ x', X x' ∂K z) + η ^ 2 / 2 * Var[X; K z])| ≤ M ^ 3 * |η| ^ 3 at h
  rw [← lossCGF_eq_cgf, hmean, hvar] at h; simpa [mul_neg, neg_mul] using h

private lemma abs_deriv_lossCGF_sub_linear_le {K : Kernel 𝓩 𝓧} [IsMarkovKernel K]
    {m : 𝓧 × 𝓩 → 𝓨'} {l : 𝓨' × 𝓨 → ℝ} {y : 𝓨} {z : 𝓩} {M : ℝ}
    (hm_loss : AEMeasurable (fun x' ↦ l (m (x', z), y)) (K z))
    (hl_bdd : ∀ x', |l (m (x', z), y)| ≤ M) (η : ℝ) :
    |deriv (lossCGF K m l y z) η -
        (-(∫ x', l (m (x', z), y) ∂K z) + η * Var[fun x' ↦ l (m (x', z), y); K z])| ≤
      3 * M ^ 3 * η ^ 2 := by
  let X : 𝓧 → ℝ := fun x' ↦ -l (m (x', z), y)
  have h := abs_deriv_cgf_sub_linear_le hm_loss.neg (fun x' ↦ (abs_neg _).trans_le (hl_bdd x')) η
  have hvar : Var[X; K z] = Var[fun x' ↦ l (m (x', z), y); K z] := variance_fun_neg
  have hmean : ∫ x', X x' ∂K z = -(∫ x', l (m (x', z), y) ∂K z) := by simp [X, integral_neg]
  change |deriv (cgf X (K z)) η - ((∫ x', X x' ∂K z) + η * Var[X; K z])| ≤ 3 * M ^ 3 * η ^ 2 at h
  rwa [← lossCGF_eq_cgf, hmean, hvar] at h

/-- **Expected conditional loss variance**
`σ_{0,\mathrm{cond}}^2 := E_Q[Var_{X̃ | Z}(l(m(X̃, Z), Y))]`, matching the true second-order
coefficient of `expEVal` in Appendix E.3 (`L2010-2018`). -/
@[expose] noncomputable def condLossVar [MeasurableSpace 𝓨] (K : Kernel 𝓩 𝓧)
    (m : 𝓧 × 𝓩 → 𝓨') (l : 𝓨' × 𝓨 → ℝ) (Q : Measure (𝓧 × 𝓨 × 𝓩)) : ℝ :=
  ∫ p, Var[fun x' ↦ l (m (x', p.2.2), p.2.1); K p.2.2] ∂Q

/-- Definitional expansion of `condLossVar`. -/
lemma condLossVar_def [MeasurableSpace 𝓨] (K : Kernel 𝓩 𝓧) (m : 𝓧 × 𝓩 → 𝓨')
    (l : 𝓨' × 𝓨 → ℝ) (Q : Measure (𝓧 × 𝓨 × 𝓩)) :
    condLossVar K m l Q = ∫ p, Var[fun x' ↦ l (m (x', p.2.2), p.2.1); K p.2.2] ∂Q := rfl

/-- Evaluation lemma for `condLossVar`. -/
lemma condLossVar_apply [MeasurableSpace 𝓨] (K : Kernel 𝓩 𝓧) (m : 𝓧 × 𝓩 → 𝓨')
    (l : 𝓨' × 𝓨 → ℝ) (Q : Measure (𝓧 × 𝓨 × 𝓩)) :
    condLossVar K m l Q = ∫ p, Var[fun x' ↦ l (m (x', p.2.2), p.2.1); K p.2.2] ∂Q := rfl

/-- Nonnegativity of `condLossVar`. -/
lemma condLossVar_nonneg [MeasurableSpace 𝓨] (K : Kernel 𝓩 𝓧) (m : 𝓧 × 𝓩 → 𝓨')
    (l : 𝓨' × 𝓨 → ℝ) (Q : Measure (𝓧 × 𝓨 × 𝓩)) : 0 ≤ condLossVar K m l Q :=
  integral_nonneg fun _ ↦ variance_nonneg _ _

private lemma sm_kernel_loss_int [MeasurableSpace 𝓨]
    {K : Kernel 𝓩 𝓧} [IsMarkovKernel K] (f : 𝓧 × 𝓨 × 𝓩 → ℝ) (hf : Measurable f) :
    StronglyMeasurable (fun yz : 𝓨 × 𝓩 ↦ ∫ x', f (x', yz.1, yz.2) ∂K yz.2) :=
  (hf.comp (by fun_prop : Measurable fun q : (𝓨 × 𝓩) × 𝓧 ↦
    (q.2, q.1.1, q.1.2))).stronglyMeasurable.integral_kernel_prod_right'
    (κ := Kernel.prodMkLeft 𝓨 K)

private lemma memLp_obs_loss [MeasurableSpace 𝓨] [MeasurableSpace 𝓨']
    {m : 𝓧 × 𝓩 → 𝓨'} {l : 𝓨' × 𝓨 → ℝ} {Q : Measure (𝓧 × 𝓨 × 𝓩)} [IsProbabilityMeasure Q]
    {M : ℝ} (hm : Measurable m) (hl : Measurable l) (hl_bdd : ∀ x y z, |l (m (x, z), y)| ≤ M) :
    MemLp (fun p : 𝓧 × 𝓨 × 𝓩 ↦ l (m (p.1, p.2.2), p.2.1)) 2 Q :=
  memLp_of_bounded (Eventually.of_forall fun p : 𝓧 × 𝓨 × 𝓩 ↦ abs_le.mp (hl_bdd p.1 p.2.1 p.2.2))
    ((by fun_prop : Measurable _).aestronglyMeasurable) 2

private lemma memLp_cond_x [MeasurableSpace 𝓨] [MeasurableSpace 𝓨']
    {K : Kernel 𝓩 𝓧} [IsMarkovKernel K] {m : 𝓧 × 𝓩 → 𝓨'} {l : 𝓨' × 𝓨 → ℝ} {M : ℝ}
    (hm : Measurable m) (hl : Measurable l) (hl_bdd : ∀ x y z, |l (m (x, z), y)| ≤ M)
    (y : 𝓨) (z : 𝓩) : MemLp (fun x' ↦ l (m (x', z), y)) 2 (K z) :=
  memLp_of_bounded (Eventually.of_forall fun x' ↦ abs_le.mp (hl_bdd x' y z))
    ((by fun_prop : Measurable _).aestronglyMeasurable) 2

private lemma abs_condMean_le [MeasurableSpace 𝓨] [MeasurableSpace 𝓨']
    {K : Kernel 𝓩 𝓧} [IsMarkovKernel K] {m : 𝓧 × 𝓩 → 𝓨'} {l : 𝓨' × 𝓨 → ℝ} {M : ℝ}
    (hm : Measurable m) (hl : Measurable l) (hl_bdd : ∀ x y z, |l (m (x, z), y)| ≤ M)
    (y : 𝓨) (z : 𝓩) : |∫ x', l (m (x', z), y) ∂K z| ≤ M :=
  abs_integral_le_bound (K z) ((memLp_cond_x hm hl hl_bdd y z).integrable one_le_two)
    (fun x' ↦ hl_bdd x' y z)

private lemma memLp_condMean_loss [MeasurableSpace 𝓨] [MeasurableSpace 𝓨']
    {K : Kernel 𝓩 𝓧} [IsMarkovKernel K] {m : 𝓧 × 𝓩 → 𝓨'} {l : 𝓨' × 𝓨 → ℝ}
    {Q : Measure (𝓧 × 𝓨 × 𝓩)} [IsProbabilityMeasure Q] {M : ℝ} (hm : Measurable m)
    (hl : Measurable l) (hl_bdd : ∀ x y z, |l (m (x, z), y)| ≤ M) :
    MemLp (fun p : 𝓧 × 𝓨 × 𝓩 ↦ ∫ x', l (m (x', p.2.2), p.2.1) ∂K p.2.2) 2 Q :=
  memLp_of_bounded
    (Eventually.of_forall fun p : 𝓧 × 𝓨 × 𝓩 ↦ abs_le.mp (abs_condMean_le hm hl hl_bdd _ _))
    ((sm_kernel_loss_int (K := K) (fun p ↦ l (m (p.1, p.2.2), p.2.1))
      (by fun_prop)).measurable.comp measurable_snd).aestronglyMeasurable 2

private lemma integrable_condVar_loss [MeasurableSpace 𝓨] [MeasurableSpace 𝓨']
    {K : Kernel 𝓩 𝓧} [IsMarkovKernel K] {m : 𝓧 × 𝓩 → 𝓨'} {l : 𝓨' × 𝓨 → ℝ}
    {Q : Measure (𝓧 × 𝓨 × 𝓩)} [IsProbabilityMeasure Q] {M : ℝ} (hm : Measurable m)
    (hl : Measurable l) (hl_bdd : ∀ x y z, |l (m (x, z), y)| ≤ M) :
    Integrable (fun p : 𝓧 × 𝓨 × 𝓩 ↦ Var[fun x' ↦ l (m (x', p.2.2), p.2.1); K p.2.2]) Q := by
  have hsm1 := sm_kernel_loss_int (K := K) (fun p ↦ l (m (p.1, p.2.2), p.2.1)) (by fun_prop)
  have hsm2 := sm_kernel_loss_int (K := K) (fun p ↦ l (m (p.1, p.2.2), p.2.1) ^ 2) (by fun_prop)
  refine Integrable.of_bound (by
    rw [show (fun p : 𝓧 × 𝓨 × 𝓩 ↦ Var[fun x' ↦ l (m (x', p.2.2), p.2.1); K p.2.2]) = fun p ↦
        (∫ x', l (m (x', p.2.2), p.2.1) ^ 2 ∂K p.2.2) -
          (∫ x', l (m (x', p.2.2), p.2.1) ∂K p.2.2) ^ 2
      from funext fun p ↦ variance_eq_sub (memLp_cond_x hm hl hl_bdd p.2.1 p.2.2)]
    exact ((hsm2.measurable.comp measurable_snd).sub
      ((hsm1.measurable.comp measurable_snd).pow_const 2)).aestronglyMeasurable) (M ^ 2)
    (Eventually.of_forall fun p ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (variance_nonneg _ _)]
      have hlp := memLp_cond_x (K := K) hm hl hl_bdd p.2.1 p.2.2
      exact (variance_le_expectation_sq hlp.aestronglyMeasurable).trans
        ((integral_mono hlp.integrable_sq (integrable_const _) fun u ↦ by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hl_bdd u p.2.1 p.2.2) 2).trans_eq
          (by simp)))

private lemma integrable_exp_neg_mul_loss [MeasurableSpace 𝓨] [MeasurableSpace 𝓨']
    {K : Kernel 𝓩 𝓧} [IsMarkovKernel K] {m : 𝓧 × 𝓩 → 𝓨'} {l : 𝓨' × 𝓨 → ℝ} {M : ℝ}
    (hm : Measurable m) (hl : Measurable l) (hl_bdd : ∀ x y z, |l (m (x, z), y)| ≤ M)
    (η : ℝ) (y : 𝓨) (z : 𝓩) :
    Integrable (fun x' ↦ Real.exp (-η * l (m (x', z), y))) (K z) :=
  Integrable.of_bound ((by fun_prop : Measurable _).aestronglyMeasurable) (Real.exp (|η| * M))
    (Eventually.of_forall fun x' ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
      exact (le_abs_self _).trans (by
        rw [abs_mul, abs_neg]; exact mul_le_mul_of_nonneg_left (hl_bdd x' y z) (abs_nonneg _)))

private lemma integrable_lossCGF [MeasurableSpace 𝓨] [MeasurableSpace 𝓨']
    {K : Kernel 𝓩 𝓧} [IsMarkovKernel K] {m : 𝓧 × 𝓩 → 𝓨'} {l : 𝓨' × 𝓨 → ℝ}
    {Q : Measure (𝓧 × 𝓨 × 𝓩)} [IsProbabilityMeasure Q] {M : ℝ} (hm : Measurable m)
    (hl : Measurable l) (hl_bdd : ∀ x y z, |l (m (x, z), y)| ≤ M) (η : ℝ) :
    Integrable (fun p : 𝓧 × 𝓨 × 𝓩 ↦ lossCGF K m l p.2.1 p.2.2 η) Q := by
  have hsm := sm_kernel_loss_int (K := K) (fun p ↦ Real.exp (-η * l (m (p.1, p.2.2), p.2.1)))
    (by fun_prop)
  refine Integrable.of_bound (by
    simp_rw [lossCGF_apply]
    exact (Real.measurable_log.comp (hsm.measurable.comp measurable_snd)).aestronglyMeasurable)
    (|η| * M) (Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_eq_abs, lossCGF_apply, abs_le]
  have hint := integrable_exp_neg_mul_loss (K := K) hm hl hl_bdd η p.2.1 p.2.2
  have habs : ∀ x', |-η * l (m (x', p.2.2), p.2.1)| ≤ |η| * M := fun x' ↦ by
    rw [abs_mul, abs_neg]; exact mul_le_mul_of_nonneg_left (hl_bdd x' p.2.1 p.2.2) (abs_nonneg _)
  have hlow : Real.exp (-(|η| * M)) ≤ ∫ x', Real.exp (-η * l (m (x', p.2.2), p.2.1)) ∂K p.2.2 :=
    (by simp : Real.exp (-(|η| * M)) = ∫ _x' : 𝓧, Real.exp (-(|η| * M)) ∂K p.2.2).trans_le
      (integral_mono (integrable_const _) hint fun x' ↦ Real.exp_le_exp.mpr (abs_le.mp (habs x')).1)
  have hhigh : ∫ x', Real.exp (-η * l (m (x', p.2.2), p.2.1)) ∂K p.2.2 ≤ Real.exp (|η| * M) :=
    (integral_mono hint (integrable_const _) fun x' ↦
      Real.exp_le_exp.mpr (abs_le.mp (habs x')).2).trans_eq (by simp)
  exact ⟨by rw [← Real.log_exp (-(|η| * M))]; exact Real.log_le_log (Real.exp_pos _) hlow,
    by rw [← Real.log_exp (|η| * M)]
       exact Real.log_le_log (lt_of_lt_of_le (Real.exp_pos _) hlow) hhigh⟩

private lemma log_expEVal_eq_of_bdd [MeasurableSpace 𝓨] [MeasurableSpace 𝓨']
    {K : Kernel 𝓩 𝓧} [IsMarkovKernel K] {m : 𝓧 × 𝓩 → 𝓨'} {l : 𝓨' × 𝓨 → ℝ} {M : ℝ}
    (hm : Measurable m) (hl : Measurable l) (hl_bdd : ∀ x y z, |l (m (x, z), y)| ≤ M)
    (t : ℝ) (p : 𝓧 × 𝓨 × 𝓩) :
    Real.log (expEVal K m l t p) =
      -t * l (m (p.1, p.2.2), p.2.1) - lossCGF K m l p.2.1 p.2.2 t := by
  rw [expEVal_def, Real.log_div (Real.exp_pos _).ne'
    (integral_exp_pos (K p.2.2) (integrable_exp_neg_mul_loss hm hl hl_bdd t p.2.1 p.2.2)).ne',
    Real.log_exp, lossCGF_apply]

private lemma integrable_log_expEVal_of_bdd [MeasurableSpace 𝓨] [MeasurableSpace 𝓨']
    {K : Kernel 𝓩 𝓧} [IsMarkovKernel K] {m : 𝓧 × 𝓩 → 𝓨'} {l : 𝓨' × 𝓨 → ℝ}
    {Q : Measure (𝓧 × 𝓨 × 𝓩)} [IsProbabilityMeasure Q] {M : ℝ} (hm : Measurable m)
    (hl : Measurable l) (hl_bdd : ∀ x y z, |l (m (x, z), y)| ≤ M) (t : ℝ) :
    Integrable (fun p : 𝓧 × 𝓨 × 𝓩 ↦ Real.log (expEVal K m l t p)) Q := by
  simp_rw [log_expEVal_eq_of_bdd hm hl hl_bdd t]
  exact (((memLp_obs_loss hm hl hl_bdd).integrable one_le_two).const_mul (-t)).sub
    (integrable_lossCGF hm hl hl_bdd t)

/-- **Global cubic remainder bound for exponential e-power**: when `|l (m (x, z), y)| ≤ M`,
`|realEPower Q (expEVal K m l η) - (η * Δ - (η ^ 2 / 2) * condLossVar K m l Q)| ≤ M ^ 3 * |η| ^ 3`.
-/
theorem abs_expEPower_sub_quad_le [MeasurableSpace 𝓨] [MeasurableSpace 𝓨']
    {K : Kernel 𝓩 𝓧} [IsMarkovKernel K]
    {m : 𝓧 × 𝓩 → 𝓨'} {l : 𝓨' × 𝓨 → ℝ} {Q : Measure (𝓧 × 𝓨 × 𝓩)} [IsProbabilityMeasure Q]
    {M : ℝ} (hm : Measurable m) (hl : Measurable l)
    (hl_bdd : ∀ x y z, |l (m (x, z), y)| ≤ M) (η : ℝ) :
    |realEPower Q (expEVal K m l η) -
        (η * kernelPredictivenessSignal K m l Q - (η ^ 2 / 2) * condLossVar K m l Q)| ≤
      M ^ 3 * |η| ^ 3 := by
  have hint_obs := (memLp_obs_loss (Q := Q) hm hl hl_bdd).integrable one_le_two
  have hint_cond := (memLp_condMean_loss (K := K) (Q := Q) hm hl hl_bdd).integrable one_le_two
  have hint_var := integrable_condVar_loss (K := K) (Q := Q) hm hl hl_bdd
  have hint_log := integrable_log_expEVal_of_bdd (K := K) (Q := Q) hm hl hl_bdd η
  have hint_lin : Integrable (fun p : 𝓧 × 𝓨 × 𝓩 ↦
      η * ((∫ x', l (m (x', p.2.2), p.2.1) ∂K p.2.2) - l (m (p.1, p.2.2), p.2.1))) Q :=
    (hint_cond.sub hint_obs).const_mul η
  have hint_quad : Integrable (fun p : 𝓧 × 𝓨 × 𝓩 ↦
      η * ((∫ x', l (m (x', p.2.2), p.2.1) ∂K p.2.2) - l (m (p.1, p.2.2), p.2.1)) -
        (η ^ 2 / 2) * Var[fun x' ↦ l (m (x', p.2.2), p.2.1); K p.2.2]) Q :=
    hint_lin.sub (hint_var.const_mul (η ^ 2 / 2))
  have herr_eq : ∫ p, (Real.log (expEVal K m l η p) -
        (η * ((∫ x', l (m (x', p.2.2), p.2.1) ∂K p.2.2) - l (m (p.1, p.2.2), p.2.1)) -
          (η ^ 2 / 2) * Var[fun x' ↦ l (m (x', p.2.2), p.2.1); K p.2.2])) ∂Q =
      realEPower Q (expEVal K m l η) -
        (η * kernelPredictivenessSignal K m l Q - (η ^ 2 / 2) * condLossVar K m l Q) := by
    rw [integral_sub hint_log hint_quad, integral_sub hint_lin (hint_var.const_mul (η ^ 2 / 2)),
      integral_const_mul, integral_sub hint_cond hint_obs, integral_const_mul]; rfl
  rw [← herr_eq]
  exact abs_integral_le_bound Q (hint_log.sub hint_quad) fun p ↦ by
    rw [log_expEVal_eq_of_bdd hm hl hl_bdd, show -η * l (m (p.1, p.2.2), p.2.1) -
        lossCGF K m l p.2.1 p.2.2 η - (η * ((∫ x', l (m (x', p.2.2), p.2.1) ∂K p.2.2) -
          l (m (p.1, p.2.2), p.2.1)) -
        (η ^ 2 / 2) * Var[fun x' ↦ l (m (x', p.2.2), p.2.1); K p.2.2]) =
        -(lossCGF K m l p.2.1 p.2.2 η - (-η * (∫ x', l (m (x', p.2.2), p.2.1) ∂K p.2.2) +
          (η ^ 2 / 2) * Var[fun x' ↦ l (m (x', p.2.2), p.2.1); K p.2.2])) by ring, abs_neg]
    exact abs_lossCGF_sub_taylor_le ((by fun_prop : Measurable _).aemeasurable)
      (fun x' ↦ hl_bdd x' p.2.1 p.2.2) η

/-- **Second-order Taylor expansion of exponential e-power**:
`realEPower Q (expEVal K m l η) = η * Δ - (η ^ 2 / 2) * condLossVar K m l Q + O(η ^ 3)`. -/
theorem expEPower_isBigO_taylor [MeasurableSpace 𝓨] [MeasurableSpace 𝓨']
    {K : Kernel 𝓩 𝓧} [IsMarkovKernel K]
    {m : 𝓧 × 𝓩 → 𝓨'} {l : 𝓨' × 𝓨 → ℝ} {Q : Measure (𝓧 × 𝓨 × 𝓩)} [IsProbabilityMeasure Q]
    {M : ℝ} (hm : Measurable m) (hl : Measurable l)
    (hl_bdd : ∀ x y z, |l (m (x, z), y)| ≤ M) :
    (fun η ↦ realEPower Q (expEVal K m l η) -
        (η * kernelPredictivenessSignal K m l Q - (η ^ 2 / 2) * condLossVar K m l Q))
      =O[𝓝 0] (fun η ↦ η ^ 3) := by
  refine Asymptotics.IsBigO.of_bound (M ^ 3) (Eventually.of_forall fun η ↦ ?_)
  simpa [Real.norm_eq_abs, abs_pow] using abs_expEPower_sub_quad_le (K := K) (Q := Q) hm hl hl_bdd η

/-- **Differentiability and first-order derivative approximation of exponential e-power**. -/
theorem hasDerivAt_expEPower_and_bound [MeasurableSpace 𝓨] [MeasurableSpace 𝓨']
    {K : Kernel 𝓩 𝓧} [IsMarkovKernel K]
    {m : 𝓧 × 𝓩 → 𝓨'} {l : 𝓨' × 𝓨 → ℝ} {Q : Measure (𝓧 × 𝓨 × 𝓩)} [IsProbabilityMeasure Q]
    {M : ℝ} (hm : Measurable m) (hl : Measurable l)
    (hl_bdd : ∀ x y z, |l (m (x, z), y)| ≤ M) (η : ℝ) :
    DifferentiableAt ℝ (fun t ↦ realEPower Q (expEVal K m l t)) η ∧
      |deriv (fun t ↦ realEPower Q (expEVal K m l t)) η -
          (kernelPredictivenessSignal K m l Q - η * condLossVar K m l Q)| ≤
        3 * M ^ 3 * η ^ 2 := by
  have h_obs := (memLp_obs_loss (Q := Q) hm hl hl_bdd).integrable one_le_two
  have h_cond := (memLp_condMean_loss (K := K) (Q := Q) hm hl hl_bdd).integrable one_le_two
  let F : ℝ → (𝓧 × 𝓨 × 𝓩) → ℝ := fun t p ↦ Real.log (expEVal K m l t p)
  let F' : ℝ → (𝓧 × 𝓨 × 𝓩) → ℝ := fun t p ↦
    -l (m (p.1, p.2.2), p.2.1) - deriv (lossCGF K m l p.2.1 p.2.2) t
  have hX_mb : ∀ p : 𝓧 × 𝓨 × 𝓩, AEMeasurable (fun x' ↦ -l (m (x', p.2.2), p.2.1)) (K p.2.2) ∧
      ∀ x', |-l (m (x', p.2.2), p.2.1)| ≤ M := fun p ↦
    ⟨(by fun_prop : Measurable _).aemeasurable,
      fun x' ↦ (abs_neg _).trans_le (hl_bdd x' p.2.1 p.2.2)⟩
  have hF'_meas : AEStronglyMeasurable (F' η) Q := by
    have hsm_n := sm_kernel_loss_int (K := K)
      (fun p ↦ (-l (m (p.1, p.2.2), p.2.1)) * Real.exp (-η * l (m (p.1, p.2.2), p.2.1)))
      (by fun_prop)
    have hsm_d := sm_kernel_loss_int (K := K)
      (fun p ↦ Real.exp (-η * l (m (p.1, p.2.2), p.2.1))) (by fun_prop)
    rw [show F' η = fun p ↦ -l (m (p.1, p.2.2), p.2.1) -
        (∫ x', (-l (m (x', p.2.2), p.2.1)) * Real.exp (-η * l (m (x', p.2.2), p.2.1)) ∂K p.2.2) /
          (∫ x', Real.exp (-η * l (m (x', p.2.2), p.2.1)) ∂K p.2.2) from funext fun p ↦ by
      dsimp only [F']
      rw [lossCGF_eq_cgf, deriv_cgf (mem_int_exp_of_abs_le (hX_mb p).1 (hX_mb p).2 η)]
      simp [mgf, mul_neg, neg_mul]]
    exact h_obs.neg.aestronglyMeasurable.sub
      (((hsm_n.measurable.comp measurable_snd).div
        (hsm_d.measurable.comp measurable_snd)).aestronglyMeasurable)
  have hdiff : ∀ p t, HasDerivAt (fun s ↦ F s p) (F' t p) t := fun p t ↦ by
    rw [show (fun s ↦ F s p) = fun s ↦ -s * l (m (p.1, p.2.2), p.2.1) -
        lossCGF K m l p.2.1 p.2.2 s from funext (log_expEVal_eq_of_bdd hm hl hl_bdd · p)]
    exact (((hasDerivAt_id t).fun_neg.mul_const _).congr_deriv (by ring)).sub
      (by rw [lossCGF_eq_cgf]; exact (analyticAt_cgf
        (mem_int_exp_of_abs_le (hX_mb p).1 (hX_mb p).2 t)).differentiableAt.hasDerivAt)
  have hbound : ∀ p t, ‖F' t p‖ ≤ 2 * M := fun p t ↦ by
    have hdc : |deriv (lossCGF K m l p.2.1 p.2.2) t| ≤ M := by
      rw [lossCGF_eq_cgf, deriv_cgf (mem_int_exp_of_abs_le (hX_mb p).1 (hX_mb p).2 t)]
      simpa [pow_one] using abs_moment_ratio_le (hX_mb p).1 (hX_mb p).2 1 t
    rw [Real.norm_eq_abs]; dsimp only [F']
    exact (abs_sub _ _).trans (by rw [abs_neg]; linarith [hl_bdd p.1 p.2.1 p.2.2])
  obtain ⟨hint_F', hhas⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := univ) (x₀ := η)
    (bound := fun _ ↦ 2 * M) (F := F) (F' := F') univ_mem
    (Eventually.of_forall fun t ↦
      (integrable_log_expEVal_of_bdd hm hl hl_bdd t).aestronglyMeasurable)
    (integrable_log_expEVal_of_bdd hm hl hl_bdd η) hF'_meas
    (Eventually.of_forall fun p t _ ↦ hbound p t) (integrable_const _)
    (Eventually.of_forall fun p t _ ↦ hdiff p t)
  refine ⟨hhas.differentiableAt, ?_⟩
  rw [show deriv (fun t ↦ realEPower Q (expEVal K m l t)) η = ∫ p, F' η p ∂Q from hhas.deriv]
  have h_diff : Integrable (fun p : 𝓧 × 𝓨 × 𝓩 ↦
      (∫ x', l (m (x', p.2.2), p.2.1) ∂K p.2.2) - l (m (p.1, p.2.2), p.2.1)) Q := h_cond.sub h_obs
  have h_quad : Integrable (fun p : 𝓧 × 𝓨 × 𝓩 ↦
      (∫ x', l (m (x', p.2.2), p.2.1) ∂K p.2.2) - l (m (p.1, p.2.2), p.2.1) -
        η * Var[fun x' ↦ l (m (x', p.2.2), p.2.1); K p.2.2]) Q :=
    h_diff.sub ((integrable_condVar_loss hm hl hl_bdd).const_mul η)
  rw [← show ∫ p, (F' η p - ((∫ x', l (m (x', p.2.2), p.2.1) ∂K p.2.2) - l (m (p.1, p.2.2), p.2.1) -
        η * Var[fun x' ↦ l (m (x', p.2.2), p.2.1); K p.2.2])) ∂Q =
      (∫ p, F' η p ∂Q) - (kernelPredictivenessSignal K m l Q - η * condLossVar K m l Q) by
      rw [integral_sub hint_F' h_quad, integral_sub h_diff
        ((integrable_condVar_loss hm hl hl_bdd).const_mul η),
        integral_sub h_cond h_obs, integral_const_mul]; rfl]
  exact abs_integral_le_bound Q (hint_F'.sub h_quad) fun p ↦ by
    rw [show F' η p - ((∫ x', l (m (x', p.2.2), p.2.1) ∂K p.2.2) - l (m (p.1, p.2.2), p.2.1) -
        η * Var[fun x' ↦ l (m (x', p.2.2), p.2.1); K p.2.2]) =
        -(deriv (lossCGF K m l p.2.1 p.2.2) η - (-(∫ x', l (m (x', p.2.2), p.2.1) ∂K p.2.2) +
          η * Var[fun x' ↦ l (m (x', p.2.2), p.2.1); K p.2.2])) by dsimp only [F']; ring, abs_neg]
    exact abs_deriv_lossCGF_sub_linear_le ((by fun_prop : Measurable _).aemeasurable)
      (fun x' ↦ hl_bdd x' p.2.1 p.2.2) η

/-! ### 2b. Coin-betting difference `cbDiff` and second-order Taylor expansion (`L2048-2161`) -/

/-- **Coin-betting centered loss difference**
`D := E_{X̃ ~ K z}[l(m(X̃, z), y)] - l(m(x, z), y)`. -/
@[expose] noncomputable def cbDiff (K : Kernel 𝓩 𝓧) (m : 𝓧 × 𝓩 → 𝓨') (l : 𝓨' × 𝓨 → ℝ)
    (p : 𝓧 × 𝓨 × 𝓩) : ℝ :=
  (∫ x', l (m (x', p.2.2), p.2.1) ∂K p.2.2) - l (m (p.1, p.2.2), p.2.1)

/-- Definitional expansion of `cbDiff`. -/
lemma cbDiff_def (K : Kernel 𝓩 𝓧) (m : 𝓧 × 𝓩 → 𝓨') (l : 𝓨' × 𝓨 → ℝ) :
    cbDiff K m l =
      fun p ↦ (∫ x', l (m (x', p.2.2), p.2.1) ∂K p.2.2) - l (m (p.1, p.2.2), p.2.1) := rfl

/-- Pointwise evaluation of `cbDiff` on `(x, y, z)`. -/
@[simp, grind =]
lemma cbDiff_apply (K : Kernel 𝓩 𝓧) (m : 𝓧 × 𝓩 → 𝓨') (l : 𝓨' × 𝓨 → ℝ)
    (x : 𝓧) (y : 𝓨) (z : 𝓩) :
    cbDiff K m l (x, y, z) = (∫ x', l (m (x', z), y) ∂K z) - l (m (x, z), y) := rfl

/-- Pointwise link between `cbRBEVal` and `cbDiff`. -/
lemma cbRBEVal_eq_one_add_mul_cbDiff (K : Kernel 𝓩 𝓧) (m : 𝓧 × 𝓩 → 𝓨') (l : 𝓨' × 𝓨 → ℝ)
    (lam : ℝ) (p : 𝓧 × 𝓨 × 𝓩) :
    cbRBEVal K m l lam p = 1 + lam * cbDiff K m l p := rfl

/-- The expectation of `cbDiff` under `Q` equals `kernelPredictivenessSignal K m l Q`. -/
theorem integral_cbDiff_eq [MeasurableSpace 𝓨] (K : Kernel 𝓩 𝓧) (m : 𝓧 × 𝓩 → 𝓨')
    (l : 𝓨' × 𝓨 → ℝ) {Q : Measure (𝓧 × 𝓨 × 𝓩)}
    (hint_cond : Integrable (fun p : 𝓧 × 𝓨 × 𝓩 ↦ ∫ x', l (m (x', p.2.2), p.2.1) ∂K p.2.2) Q)
    (hint_obs : Integrable (fun p : 𝓧 × 𝓨 × 𝓩 ↦ l (m (p.1, p.2.2), p.2.1)) Q) :
    ∫ p, cbDiff K m l p ∂Q = kernelPredictivenessSignal K m l Q :=
  integral_sub hint_cond hint_obs

/-- **Repaired second-moment identity (`L2130-2160`)**:
`∫ p, cbDiff K m l p ^ 2 ∂Q = Var[cbDiff K m l; Q] + kernelPredictivenessSignal K m l Q ^ 2`. -/
theorem integral_cbDiff_sq_eq [MeasurableSpace 𝓨] (K : Kernel 𝓩 𝓧) (m : 𝓧 × 𝓩 → 𝓨')
    (l : 𝓨' × 𝓨 → ℝ) {Q : Measure (𝓧 × 𝓨 × 𝓩)} [IsProbabilityMeasure Q]
    (hlp_cond : MemLp (fun p : 𝓧 × 𝓨 × 𝓩 ↦ ∫ x', l (m (x', p.2.2), p.2.1) ∂K p.2.2) 2 Q)
    (hlp_obs : MemLp (fun p : 𝓧 × 𝓨 × 𝓩 ↦ l (m (p.1, p.2.2), p.2.1)) 2 Q) :
    ∫ p, cbDiff K m l p ^ 2 ∂Q =
      Var[cbDiff K m l; Q] + kernelPredictivenessSignal K m l Q ^ 2 := by
  have hvar := variance_eq_sub (hlp_cond.sub hlp_obs)
  have hint :=
    integral_cbDiff_eq K m l (hlp_cond.integrable one_le_two) (hlp_obs.integrable one_le_two)
  change Var[cbDiff K m l; Q] = (∫ p, cbDiff K m l p ^ 2 ∂Q) - (∫ p, cbDiff K m l p ∂Q) ^ 2 at hvar
  rw [hint] at hvar; linarith

private lemma abs_log_one_add_sub_quad_le {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.log (1 + u) - (u - u ^ 2 / 2)| ≤ 2 * |u| ^ 3 := by
  let h : ℝ → ℝ := fun t ↦ Real.log (1 + t) - (t - t ^ 2 / 2)
  have hseg : ∀ t ∈ segment ℝ 0 u, |t| ≤ |u| := fun t ht ↦ by
    rw [segment_eq_uIcc] at ht
    rcases le_total 0 u with h0 | h0
    · rw [uIcc_of_le h0] at ht; rw [abs_of_nonneg ht.1, abs_of_nonneg h0]; exact ht.2
    · rw [uIcc_of_ge h0] at ht; rw [abs_of_nonpos ht.2, abs_of_nonpos h0]; exact neg_le_neg ht.1
  have hbound : ∀ t ∈ segment ℝ 0 u, ‖deriv h t‖ ≤ 2 * |u| ^ 2 := fun t ht ↦ by
    have ht_abs := hseg t ht
    have h1t_ge : (1 : ℝ) / 2 ≤ 1 + t := by linarith [(abs_le.mp (ht_abs.trans hu)).1]
    have h1t_ne : 1 + t ≠ 0 := by linarith
    have hd : HasDerivAt h (t ^ 2 / (1 + t)) t := by
      refine ((((hasDerivAt_id t).const_add 1).log h1t_ne).sub
        ((hasDerivAt_id t).sub (((hasDerivAt_id t).pow 2).div_const 2))).congr_deriv ?_
      dsimp; field_simp [h1t_ne]; ring
    rw [hd.deriv, Real.norm_eq_abs, abs_div, abs_of_pos (by linarith : 0 < 1 + t), abs_pow, sq_abs]
    have ht2 : t ^ 2 ≤ |u| ^ 2 := by rw [← sq_abs t]; exact pow_le_pow_left₀ (abs_nonneg t) ht_abs 2
    exact (div_le_div₀ (by positivity) ht2 (by norm_num) h1t_ge).trans_eq (by ring)
  have hdiff : ∀ t ∈ segment ℝ 0 u, DifferentiableAt ℝ h t := fun t ht ↦ by
    have h1t_ne : 1 + id t ≠ 0 := by dsimp; linarith [(abs_le.mp ((hseg t ht).trans hu)).1]
    exact ((differentiableAt_id.const_add 1).log h1t_ne).sub
      (differentiableAt_id.sub ((differentiableAt_id.pow 2).div_const 2))
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
    hdiff hbound (convex_segment 0 u) (left_mem_segment ℝ 0 u) (right_mem_segment ℝ 0 u)
  rw [show h 0 = 0 by simp [h], sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero] at hmvt
  exact hmvt.trans_eq (by ring)

private lemma abs_cbDiff_le [MeasurableSpace 𝓨] [MeasurableSpace 𝓨']
    {K : Kernel 𝓩 𝓧} [IsMarkovKernel K] {m : 𝓧 × 𝓩 → 𝓨'} {l : 𝓨' × 𝓨 → ℝ} {M : ℝ}
    (hm : Measurable m) (hl : Measurable l) (hl_bdd : ∀ x y z, |l (m (x, z), y)| ≤ M)
    (p : 𝓧 × 𝓨 × 𝓩) : |cbDiff K m l p| ≤ 2 * M :=
  (abs_sub _ _).trans (by
    linarith [abs_condMean_le (K := K) hm hl hl_bdd p.2.1 p.2.2, hl_bdd p.1 p.2.1 p.2.2])

private lemma measurable_cbDiff [MeasurableSpace 𝓨] [MeasurableSpace 𝓨']
    {K : Kernel 𝓩 𝓧} [IsMarkovKernel K] {m : 𝓧 × 𝓩 → 𝓨'} {l : 𝓨' × 𝓨 → ℝ}
    (hm : Measurable m) (hl : Measurable l) : Measurable (cbDiff K m l) :=
  ((sm_kernel_loss_int (K := K) (fun p ↦ l (m (p.1, p.2.2), p.2.1))
    (by fun_prop)).measurable.comp measurable_snd).sub (by fun_prop)

private lemma mul_cbDiff_abs_le_half [MeasurableSpace 𝓨] [MeasurableSpace 𝓨']
    {K : Kernel 𝓩 𝓧} [IsMarkovKernel K] {m : 𝓧 × 𝓩 → 𝓨'} {l : 𝓨' × 𝓨 → ℝ}
    {M t : ℝ} (hM_nn : 0 ≤ M) (hm : Measurable m) (hl : Measurable l)
    (hl_bdd : ∀ x y z, |l (m (x, z), y)| ≤ M) (ht : |t| ≤ 1 / (4 * M + 1))
    (p : 𝓧 × 𝓨 × 𝓩) : |t * cbDiff K m l p| ≤ 1 / 2 := by
  rw [abs_mul]
  refine (mul_le_mul ht (abs_cbDiff_le hm hl hl_bdd p) (abs_nonneg _) (by positivity)).trans ?_
  rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith

private lemma integrable_log_cbRBEVal [MeasurableSpace 𝓨] [MeasurableSpace 𝓨']
    {K : Kernel 𝓩 𝓧} [IsMarkovKernel K] {m : 𝓧 × 𝓩 → 𝓨'} {l : 𝓨' × 𝓨 → ℝ}
    {Q : Measure (𝓧 × 𝓨 × 𝓩)} [IsProbabilityMeasure Q] {M t : ℝ} (hM_nn : 0 ≤ M)
    (hm : Measurable m) (hl : Measurable l) (hl_bdd : ∀ x y z, |l (m (x, z), y)| ≤ M)
    (ht : |t| ≤ 1 / (4 * M + 1)) :
    Integrable (fun p ↦ Real.log (cbRBEVal K m l t p)) Q :=
  Integrable.of_bound (Real.measurable_log.comp (measurable_const.add
      ((measurable_cbDiff (K := K) hm hl).const_mul t))).aestronglyMeasurable
    (Real.log 2) (Eventually.of_forall fun p ↦ by
      have hb := abs_le.mp (mul_cbDiff_abs_le_half (K := K) hM_nn hm hl hl_bdd ht p)
      rw [Real.norm_eq_abs, abs_le, cbRBEVal_eq_one_add_mul_cbDiff]
      exact ⟨by rw [← Real.log_inv, show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]
                exact Real.log_le_log (by norm_num) (by linarith),
        Real.log_le_log (by linarith) (by linarith)⟩)

/-- **Uniform cubic remainder bound for coin-betting e-power**: when `|l (m (x, z), y)| ≤ M` and
`|lam| ≤ 1 / (4 * M + 1)`,
`|realEPower Q (cbRBEVal K m l lam) - (lam * Δ - (lam ^ 2 / 2) * (Var[cbDiff; Q] + Δ ^ 2))| ≤
  16 * M ^ 3 * |lam| ^ 3`. -/
theorem abs_cbRBEPower_sub_quad_le [MeasurableSpace 𝓨] [MeasurableSpace 𝓨']
    {K : Kernel 𝓩 𝓧} [IsMarkovKernel K]
    {m : 𝓧 × 𝓩 → 𝓨'} {l : 𝓨' × 𝓨 → ℝ} {Q : Measure (𝓧 × 𝓨 × 𝓩)} [IsProbabilityMeasure Q]
    {M : ℝ} (hm : Measurable m) (hl : Measurable l)
    (hl_bdd : ∀ x y z, |l (m (x, z), y)| ≤ M) {lam : ℝ}
    (hlam : |lam| ≤ 1 / (4 * M + 1)) :
    |realEPower Q (cbRBEVal K m l lam) -
        (lam * kernelPredictivenessSignal K m l Q -
          (lam ^ 2 / 2) * (Var[cbDiff K m l; Q] + kernelPredictivenessSignal K m l Q ^ 2))| ≤
      16 * M ^ 3 * |lam| ^ 3 := by
  have hM_nn := nonneg_of_prob_abs_le Q (fun p : 𝓧 × 𝓨 × 𝓩 ↦ hl_bdd p.1 p.2.1 p.2.2)
  have hlp_obs := memLp_obs_loss (Q := Q) hm hl hl_bdd
  have hlp_cond := memLp_condMean_loss (K := K) (Q := Q) hm hl hl_bdd
  have h_diff : Integrable (cbDiff K m l) Q := (hlp_cond.sub hlp_obs).integrable one_le_two
  have h_sq : Integrable (fun p ↦ cbDiff K m l p ^ 2) Q := (hlp_cond.sub hlp_obs).integrable_sq
  have h_log := integrable_log_cbRBEVal (K := K) (Q := Q) hM_nn hm hl hl_bdd hlam
  have h_quad : Integrable (fun p ↦ lam * cbDiff K m l p - (lam ^ 2 / 2) * cbDiff K m l p ^ 2) Q :=
    (h_diff.const_mul lam).sub (h_sq.const_mul (lam ^ 2 / 2))
  rw [← show ∫ p, (Real.log (cbRBEVal K m l lam p) -
        (lam * cbDiff K m l p - (lam ^ 2 / 2) * cbDiff K m l p ^ 2)) ∂Q =
      realEPower Q (cbRBEVal K m l lam) - (lam * kernelPredictivenessSignal K m l Q -
        (lam ^ 2 / 2) * (Var[cbDiff K m l; Q] + kernelPredictivenessSignal K m l Q ^ 2)) by
      rw [integral_sub h_log h_quad, integral_sub (h_diff.const_mul lam) (h_sq.const_mul _),
        integral_const_mul, integral_const_mul,
        integral_cbDiff_eq K m l (hlp_cond.integrable one_le_two) (hlp_obs.integrable one_le_two),
        integral_cbDiff_sq_eq K m l hlp_cond hlp_obs]; rfl]
  exact abs_integral_le_bound Q (h_log.sub h_quad) fun p ↦ by
    rw [cbRBEVal_eq_one_add_mul_cbDiff]
    have h1 : |Real.log (1 + lam * cbDiff K m l p) -
        (lam * cbDiff K m l p - (lam ^ 2 / 2) * cbDiff K m l p ^ 2)| ≤
        2 * |lam * cbDiff K m l p| ^ 3 := by
      simpa only [mul_pow, show (lam ^ 2 / 2) * cbDiff K m l p ^ 2 =
        (lam * cbDiff K m l p) ^ 2 / 2 by ring] using
        abs_log_one_add_sub_quad_le (mul_cbDiff_abs_le_half hM_nn hm hl hl_bdd hlam p)
    have hpow : |cbDiff K m l p| ^ 3 ≤ (2 * M) ^ 3 :=
      pow_le_pow_left₀ (abs_nonneg _) (abs_cbDiff_le hm hl hl_bdd p) 3
    refine h1.trans ?_; rw [abs_mul, mul_pow]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (by positivity))
      (by norm_num)).trans_eq (by ring)

/-- **Second-order Taylor expansion of coin-betting e-power**
(`\label{app:small_signal}`, repaired). -/
theorem cbRBEPower_isBigO_taylor [MeasurableSpace 𝓨] [MeasurableSpace 𝓨']
    {K : Kernel 𝓩 𝓧} [IsMarkovKernel K]
    {m : 𝓧 × 𝓩 → 𝓨'} {l : 𝓨' × 𝓨 → ℝ} {Q : Measure (𝓧 × 𝓨 × 𝓩)} [IsProbabilityMeasure Q]
    {M : ℝ} (hm : Measurable m) (hl : Measurable l)
    (hl_bdd : ∀ x y z, |l (m (x, z), y)| ≤ M) :
    (fun lam ↦ realEPower Q (cbRBEVal K m l lam) -
        (lam * kernelPredictivenessSignal K m l Q -
          (lam ^ 2 / 2) * (Var[cbDiff K m l; Q] + kernelPredictivenessSignal K m l Q ^ 2)))
      =O[𝓝 0] (fun lam ↦ lam ^ 3) := by
  have hM_nn := nonneg_of_prob_abs_le Q (fun p : 𝓧 × 𝓨 × 𝓩 ↦ hl_bdd p.1 p.2.1 p.2.2)
  refine Asymptotics.IsBigO.of_bound (16 * M ^ 3) ?_
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) (by positivity : 0 < 1 / (4 * M + 1))]
    with lam hlam
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hlam
  simpa [Real.norm_eq_abs, abs_pow] using
    abs_cbRBEPower_sub_quad_le (K := K) (Q := Q) hm hl hl_bdd hlam

/-- **Differentiability and first-order derivative approximation of coin-betting e-power**. -/
theorem hasDerivAt_cbRBEPower_and_bound [MeasurableSpace 𝓨] [MeasurableSpace 𝓨']
    {K : Kernel 𝓩 𝓧} [IsMarkovKernel K]
    {m : 𝓧 × 𝓩 → 𝓨'} {l : 𝓨' × 𝓨 → ℝ} {Q : Measure (𝓧 × 𝓨 × 𝓩)} [IsProbabilityMeasure Q]
    {M : ℝ} (hm : Measurable m) (hl : Measurable l)
    (hl_bdd : ∀ x y z, |l (m (x, z), y)| ≤ M) {lam : ℝ}
    (hlam : |lam| < 1 / (4 * M + 1)) :
    DifferentiableAt ℝ (fun t ↦ realEPower Q (cbRBEVal K m l t)) lam ∧
      |deriv (fun t ↦ realEPower Q (cbRBEVal K m l t)) lam -
          (kernelPredictivenessSignal K m l Q -
            lam * (Var[cbDiff K m l; Q] + kernelPredictivenessSignal K m l Q ^ 2))| ≤
        16 * M ^ 3 * lam ^ 2 := by
  have hM_nn := nonneg_of_prob_abs_le Q (fun p : 𝓧 × 𝓨 × 𝓩 ↦ hl_bdd p.1 p.2.1 p.2.2)
  have hcb_m := measurable_cbDiff (K := K) hm hl
  let s : Set ℝ := Metric.ball 0 (1 / (4 * M + 1))
  have hlam_s : lam ∈ s := by simpa [s, Metric.mem_ball, Real.dist_eq, sub_zero] using hlam
  have hs_mem : s ∈ 𝓝 lam := Metric.isOpen_ball.mem_nhds hlam_s
  have hden_ge : ∀ t ∈ s, ∀ p, (1 : ℝ) / 2 ≤ 1 + t * cbDiff K m l p := fun t ht p ↦ by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    linarith [(abs_le.mp (mul_cbDiff_abs_le_half (K := K) hM_nn hm hl hl_bdd ht.le p)).1]
  let F : ℝ → (𝓧 × 𝓨 × 𝓩) → ℝ := fun t p ↦ Real.log (cbRBEVal K m l t p)
  let F' : ℝ → (𝓧 × 𝓨 × 𝓩) → ℝ := fun t p ↦ cbDiff K m l p / (1 + t * cbDiff K m l p)
  obtain ⟨hint_F', hhas⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := s) (x₀ := lam)
    (bound := fun _ ↦ 4 * M) (F := F) (F' := F') hs_mem
    (eventually_of_mem hs_mem fun t _ ↦
      (Real.measurable_log.comp (measurable_const.add (hcb_m.const_mul t))).aestronglyMeasurable)
    (integrable_log_cbRBEVal (K := K) (Q := Q) hM_nn hm hl hl_bdd hlam.le)
    ((hcb_m.div (measurable_const.add (hcb_m.const_mul lam))).aestronglyMeasurable)
    (Eventually.of_forall fun p t ht ↦ by
      have hpos := hden_ge t ht p
      dsimp only [F']
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (by linarith : 0 < 1 + t * cbDiff K m l p)]
      exact (div_le_div₀ (mul_nonneg (by norm_num) hM_nn) (abs_cbDiff_le hm hl hl_bdd p)
        (by norm_num) hpos).trans_eq (by ring))
    (integrable_const _) (Eventually.of_forall fun p t ht ↦ by
      have hpos := hden_ge t ht p
      have hne : 1 + id t * cbDiff K m l p ≠ 0 := by dsimp; linarith
      simpa [F, F', cbRBEVal_eq_one_add_mul_cbDiff, div_eq_inv_mul] using
        (((hasDerivAt_id t).mul_const (cbDiff K m l p)).const_add 1).log hne)
  refine ⟨hhas.differentiableAt, ?_⟩
  rw [show deriv (fun t ↦ realEPower Q (cbRBEVal K m l t)) lam = ∫ p, F' lam p ∂Q from hhas.deriv]
  have hlp_obs := memLp_obs_loss (Q := Q) hm hl hl_bdd
  have hlp_cond := memLp_condMean_loss (K := K) (Q := Q) hm hl hl_bdd
  have h_diff : Integrable (cbDiff K m l) Q := (hlp_cond.sub hlp_obs).integrable one_le_two
  have h_sq : Integrable (fun p ↦ cbDiff K m l p ^ 2) Q := (hlp_cond.sub hlp_obs).integrable_sq
  have h_quad : Integrable (fun p ↦ cbDiff K m l p - lam * cbDiff K m l p ^ 2) Q :=
    h_diff.sub (h_sq.const_mul lam)
  rw [← show ∫ p, (F' lam p - (cbDiff K m l p - lam * cbDiff K m l p ^ 2)) ∂Q =
      (∫ p, F' lam p ∂Q) - (kernelPredictivenessSignal K m l Q -
        lam * (Var[cbDiff K m l; Q] + kernelPredictivenessSignal K m l Q ^ 2)) by
      rw [integral_sub hint_F' h_quad, integral_sub h_diff (h_sq.const_mul lam),
        integral_const_mul,
        integral_cbDiff_eq K m l (hlp_cond.integrable one_le_two) (hlp_obs.integrable one_le_two),
        integral_cbDiff_sq_eq K m l hlp_cond hlp_obs]]
  exact abs_integral_le_bound Q (hint_F'.sub h_quad) fun p ↦ by
    have hpos := hden_ge lam hlam_s p
    have hne : 1 + cbDiff K m l p * lam ≠ 0 := by linarith
    rw [show F' lam p - (cbDiff K m l p - lam * cbDiff K m l p ^ 2) =
        lam ^ 2 * cbDiff K m l p ^ 3 / (1 + lam * cbDiff K m l p) by
          dsimp only [F']; field_simp [hne]; ring,
      abs_div, abs_mul, abs_pow, abs_pow,
      abs_of_pos (by linarith : 0 < 1 + lam * cbDiff K m l p)]
    have hcb3 : |cbDiff K m l p| ^ 3 ≤ (2 * M) ^ 3 :=
      pow_le_pow_left₀ (abs_nonneg _) (abs_cbDiff_le hm hl hl_bdd p) 3
    exact (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hcb3 (by positivity))
      (by norm_num) hpos).trans_eq (by rw [sq_abs]; ring)

end CGFAndTaylor

/-! ### 3. Law of total variance, constant-mean specialization, and repaired `thm:small_signal` -/

section LawOfTotalVariance

variable {𝓧 𝓨 𝓨' 𝓩 : Type*} [MeasurableSpace 𝓧] [MeasurableSpace 𝓨]
  [MeasurableSpace 𝓨'] [MeasurableSpace 𝓩]

/-- **Dummy-feature marginal distribution** `((Q.map Prod.snd) ⊗ₘ K.prodMkLeft 𝓨).map α`, i.e.,
the joint law of `(X̃, Y, Z)` where `(Y, Z) ~ Q_{Y,Z}` and `X̃ | Z ~ K Z`. -/
@[expose] noncomputable def dummyMarginal (K : Kernel 𝓩 𝓧)
    (Q : Measure (𝓧 × 𝓨 × 𝓩)) : Measure (𝓧 × 𝓨 × 𝓩) :=
  ((Q.map Prod.snd) ⊗ₘ Kernel.prodMkLeft 𝓨 K).map (fun r ↦ (r.2, r.1.1, r.1.2))

/-- Definitional expansion of `dummyMarginal`. -/
lemma dummyMarginal_def (K : Kernel 𝓩 𝓧) (Q : Measure (𝓧 × 𝓨 × 𝓩)) :
    dummyMarginal K Q =
      ((Q.map Prod.snd) ⊗ₘ Kernel.prodMkLeft 𝓨 K).map (fun r ↦ (r.2, r.1.1, r.1.2)) := rfl

/-- `dummyMarginal K Q` is a probability measure whenever `K` is a Markov kernel and `Q` is a
probability measure. -/
lemma isProbabilityMeasure_dummyMarginal {K : Kernel 𝓩 𝓧} [IsMarkovKernel K]
    {Q : Measure (𝓧 × 𝓨 × 𝓩)} [IsProbabilityMeasure Q] :
    IsProbabilityMeasure (dummyMarginal K Q) := by rw [dummyMarginal_def]; infer_instance

private lemma integral_dummyMarginal {K : Kernel 𝓩 𝓧} [IsMarkovKernel K]
    {Q : Measure (𝓧 × 𝓨 × 𝓩)} [IsProbabilityMeasure Q]
    {f : 𝓧 × 𝓨 × 𝓩 → ℝ} (hf : Measurable f) {B : ℝ} (hbdd : ∀ p, |f p| ≤ B) :
    ∫ p, f p ∂dummyMarginal K Q = ∫ p, (∫ x', f (x', p.2.1, p.2.2) ∂K p.2.2) ∂Q := by
  let α : (𝓨 × 𝓩) × 𝓧 → 𝓧 × 𝓨 × 𝓩 := fun r ↦ (r.2, r.1.1, r.1.2)
  have hα : Measurable α := by fun_prop
  have hint_cp : Integrable (fun r ↦ f (α r)) ((Q.map Prod.snd) ⊗ₘ Kernel.prodMkLeft 𝓨 K) :=
    Integrable.of_bound (hf.comp hα).aestronglyMeasurable B
      (Eventually.of_forall fun r ↦ by rw [Real.norm_eq_abs]; exact hbdd (α r))
  rw [dummyMarginal_def, integral_map hα.aemeasurable hf.aestronglyMeasurable,
    Measure.integral_compProd hint_cp]
  simp only [Kernel.prodMkLeft_apply, α]
  rw [integral_map (f := fun yz : 𝓨 × 𝓩 ↦ ∫ x', f (x', yz.1, yz.2) ∂K yz.2)
    measurable_snd.aemeasurable (sm_kernel_loss_int (K := K) f hf).aestronglyMeasurable]

/-- **Law of total variance for conditional loss variance**:
`condLossVar K m l Q + Var[E_{X̃ | Z}[l(m(X̃, Z), Y)]; Q_{Y,Z}]` equals
`Var[l(m(X̃, Z), Y); dummyMarginal K Q]`. -/
theorem condLossVar_add_variance_condMean {K : Kernel 𝓩 𝓧} [IsMarkovKernel K]
    {m : 𝓧 × 𝓩 → 𝓨'} {l : 𝓨' × 𝓨 → ℝ} {Q : Measure (𝓧 × 𝓨 × 𝓩)} [IsProbabilityMeasure Q]
    {M : ℝ} (hm : Measurable m) (hl : Measurable l)
    (hl_bdd : ∀ x y z, |l (m (x, z), y)| ≤ M) :
    condLossVar K m l Q +
        Var[fun yz : 𝓨 × 𝓩 ↦ ∫ x', l (m (x', yz.2), yz.1) ∂K yz.2; Q.map Prod.snd] =
      Var[fun p : 𝓧 × 𝓨 × 𝓩 ↦ l (m (p.1, p.2.2), p.2.1); dummyMarginal K Q] := by
  have hprob_dm : IsProbabilityMeasure (dummyMarginal K Q) := isProbabilityMeasure_dummyMarginal
  let g : 𝓧 × 𝓨 × 𝓩 → ℝ := fun p ↦ l (m (p.1, p.2.2), p.2.1)
  let μYZ : 𝓨 × 𝓩 → ℝ := fun yz ↦ ∫ x', l (m (x', yz.2), yz.1) ∂K yz.2
  have hg_m : Measurable g := by fun_prop
  have hμ_sm : StronglyMeasurable μYZ := sm_kernel_loss_int (K := K) g hg_m
  have hvar_dm : Var[g; dummyMarginal K Q] =
      (∫ p, (∫ x', g (x', p.2.1, p.2.2) ^ 2 ∂K p.2.2) ∂Q) - (∫ p, μYZ p.2 ∂Q) ^ 2 := by
    rw [variance_eq_sub (X := g) (μ := dummyMarginal K Q) (memLp_obs_loss hm hl hl_bdd)]
    simp only [Pi.pow_apply]
    rw [integral_dummyMarginal (f := fun p ↦ g p ^ 2) (hg_m.pow_const 2) fun p ↦ by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hl_bdd p.1 p.2.1 p.2.2) 2,
      integral_dummyMarginal hg_m (fun p ↦ hl_bdd p.1 p.2.1 p.2.2)]
  have hvar_μ : Var[μYZ; Q.map Prod.snd] = (∫ p, μYZ p.2 ^ 2 ∂Q) - (∫ p, μYZ p.2 ∂Q) ^ 2 := by
    rw [variance_eq_sub (X := μYZ) (memLp_of_bounded (Eventually.of_forall fun yz : 𝓨 × 𝓩 ↦
        abs_le.mp (abs_condMean_le hm hl hl_bdd yz.1 yz.2)) hμ_sm.aestronglyMeasurable 2)]
    simp only [Pi.pow_apply]
    rw [integral_map (μ := Q) measurable_snd.aemeasurable
        (hμ_sm.measurable.pow_const 2).aestronglyMeasurable,
      integral_map (μ := Q) measurable_snd.aemeasurable hμ_sm.aestronglyMeasurable]
  have hint_m2 : Integrable (fun p : 𝓧 × 𝓨 × 𝓩 ↦ ∫ x', g (x', p.2.1, p.2.2) ^ 2 ∂K p.2.2) Q :=
    Integrable.of_bound ((sm_kernel_loss_int (K := K) (fun p ↦ g p ^ 2)
      (hg_m.pow_const 2)).measurable.comp measurable_snd).aestronglyMeasurable (M ^ 2)
      (Eventually.of_forall fun p ↦ by
        rw [Real.norm_eq_abs]
        exact abs_integral_le_bound (K p.2.2) (memLp_cond_x hm hl hl_bdd p.2.1 p.2.2).integrable_sq
          fun x' ↦ by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hl_bdd x' _ _) 2)
  have hcond_eq : condLossVar K m l Q =
      (∫ p, (∫ x', g (x', p.2.1, p.2.2) ^ 2 ∂K p.2.2) ∂Q) - ∫ p, μYZ p.2 ^ 2 ∂Q := by
    rw [condLossVar_def, ← integral_sub hint_m2
      (memLp_condMean_loss (K := K) (Q := Q) hm hl hl_bdd).integrable_sq]
    exact integral_congr_ae (Eventually.of_forall fun p ↦
      variance_eq_sub (memLp_cond_x hm hl hl_bdd p.2.1 p.2.2))
  rw [hcond_eq, hvar_μ, hvar_dm]; ring

/-- **Conditional loss variance is at most the marginal dummy variance**
(`condLossVar K m l Q ≤ Var[l(m(X̃, Z), Y); dummyMarginal K Q]`). -/
theorem condLossVar_le_marginal_var {K : Kernel 𝓩 𝓧} [IsMarkovKernel K]
    {m : 𝓧 × 𝓩 → 𝓨'} {l : 𝓨' × 𝓨 → ℝ} {Q : Measure (𝓧 × 𝓨 × 𝓩)} [IsProbabilityMeasure Q]
    {M : ℝ} (hm : Measurable m) (hl : Measurable l)
    (hl_bdd : ∀ x y z, |l (m (x, z), y)| ≤ M) :
    condLossVar K m l Q ≤
      Var[fun p : 𝓧 × 𝓨 × 𝓩 ↦ l (m (p.1, p.2.2), p.2.1); dummyMarginal K Q] := by
  linarith [condLossVar_add_variance_condMean (K := K) (Q := Q) hm hl hl_bdd,
    variance_nonneg (fun yz : 𝓨 × 𝓩 ↦ ∫ x', l (m (x', yz.2), yz.1) ∂K yz.2) (Q.map Prod.snd)]

/-- Equality holds in `condLossVar_le_marginal_var` whenever the conditional mean
`yz ↦ E_{X̃ | z}[l(m(X̃, z), y)]` is `Q_{Y,Z}`-almost surely constant. -/
theorem condLossVar_eq_marginal_var_of_ae_const {K : Kernel 𝓩 𝓧} [IsMarkovKernel K]
    {m : 𝓧 × 𝓩 → 𝓨'} {l : 𝓨' × 𝓨 → ℝ} {Q : Measure (𝓧 × 𝓨 × 𝓩)} [IsProbabilityMeasure Q]
    {M : ℝ} (hm : Measurable m) (hl : Measurable l)
    (hl_bdd : ∀ x y z, |l (m (x, z), y)| ≤ M)
    (hconst : ∃ c : ℝ, ∀ᵐ yz ∂Q.map Prod.snd, (∫ x', l (m (x', yz.2), yz.1) ∂K yz.2) = c) :
    condLossVar K m l Q =
      Var[fun p : 𝓧 × 𝓨 × 𝓩 ↦ l (m (p.1, p.2.2), p.2.1); dummyMarginal K Q] := by
  rcases hconst with ⟨c, hc⟩
  have hvar0 :
      Var[fun yz : 𝓨 × 𝓩 ↦ ∫ x', l (m (x', yz.2), yz.1) ∂K yz.2; Q.map Prod.snd] = 0 := by
    rw [variance_congr hc, variance_eq_sub (memLp_const c)]; simp
  linarith [condLossVar_add_variance_condMean (K := K) (Q := Q) hm hl hl_bdd]

/-- When the conditional mean `yz ↦ E_{X̃ | z}[l(m(X̃, z), y)]` is `Q_{Y,Z}`-almost surely constant,
the variance of `cbDiff K m l` under `Q` equals the marginal loss variance under `Q`. -/
theorem variance_cbDiff_eq_marginal_var_of_ae_const {K : Kernel 𝓩 𝓧} [IsMarkovKernel K]
    {m : 𝓧 × 𝓩 → 𝓨'} {l : 𝓨' × 𝓨 → ℝ} {Q : Measure (𝓧 × 𝓨 × 𝓩)} [IsProbabilityMeasure Q]
    (hm : Measurable m) (hl : Measurable l)
    (hconst : ∃ c : ℝ, ∀ᵐ yz ∂Q.map Prod.snd, (∫ x', l (m (x', yz.2), yz.1) ∂K yz.2) = c) :
    Var[cbDiff K m l; Q] = Var[fun p : 𝓧 × 𝓨 × 𝓩 ↦ l (m (p.1, p.2.2), p.2.1); Q] := by
  rcases hconst with ⟨c, hc⟩
  have hsm := sm_kernel_loss_int (K := K) (fun p ↦ l (m (p.1, p.2.2), p.2.1)) (by fun_prop)
  have hc_Q : ∀ᵐ p : 𝓧 × 𝓨 × 𝓩 ∂Q, ∫ x', l (m (x', p.2.2), p.2.1) ∂K p.2.2 = c :=
    (ae_map_iff measurable_snd.aemeasurable (hsm.measurable (measurableSet_singleton c))).mp hc
  rw [variance_congr (hc_Q.mono fun p hp ↦ show cbDiff K m l p = c - l (m (p.1, p.2.2), p.2.1) by
    simp [cbDiff_def, hp])]
  exact variance_const_sub ((by fun_prop : Measurable _).aestronglyMeasurable) c

end LawOfTotalVariance

section SmallSignalTheorem

variable {𝓧 𝓨 𝓨' 𝓩 : Type*} [MeasurableSpace 𝓧] [MeasurableSpace 𝓨]
  [MeasurableSpace 𝓨'] [MeasurableSpace 𝓩]

private lemma exists_local_maximizer_quadratic_approx {f : ℝ → ℝ} {R₀ Δ s K : ℝ}
    (hR₀ : 0 < R₀) (hs : 0 < s) (hK : 0 ≤ K) (hKR : K * R₀ ≤ s / 4) (hΔR : 4 * |Δ| / s < R₀)
    (hf : ∀ t ∈ Icc (-R₀) R₀, DifferentiableAt ℝ f t ∧ |deriv f t - (Δ - t * s)| ≤ K * t ^ 2) :
    ∃ tstar ∈ Ioo (-R₀) R₀, IsMaxOn f (Icc (-R₀) R₀) tstar ∧ IsLocalMax f tstar ∧
      |tstar| ≤ 4 * |Δ| / s ∧ |tstar - Δ / s| ≤ 16 * K * Δ ^ 2 / s ^ 3 := by
  obtain ⟨tstar, ht_mem, ht_max⟩ := isCompact_Icc.exists_isMaxOn
    ⟨0, mem_Icc.mpr ⟨by linarith, by linarith⟩⟩
    (fun t ht ↦ (hf t ht).1.continuousAt.continuousWithinAt)
  let B : ℝ := 4 * |Δ| / s
  have hB_nn : 0 ≤ B := by positivity
  have hΔB : |Δ| = (s / 4) * B := by dsimp only [B]; field_simp [hs.ne']
  have h_upper : ∀ g : ℝ → ℝ, ∀ dg, ∀ s0 ∈ Icc (-R₀) R₀, IsMaxOn g (Icc (-R₀) R₀) s0 →
      (∀ t ∈ Icc (-R₀) R₀, DifferentiableAt ℝ g t ∧ |deriv g t - (dg - t * s)| ≤ K * t ^ 2) →
      |dg| = |Δ| → s0 ≤ B := fun g dg s0 hs_mem hs_max hg hdg ↦ by
    by_contra! hgt
    have hB_mem : B ∈ Icc (-R₀) R₀ := ⟨by linarith, hΔR.le⟩
    have hsub : Icc B s0 ⊆ Icc (-R₀) R₀ := Icc_subset_Icc hB_mem.1 hs_mem.2
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope g (deriv g) hgt
      (fun t ht ↦ (hg t (hsub ht)).1.continuousAt.continuousWithinAt)
      fun u hu ↦ (hg u (hsub (Ioo_subset_Icc_self hu))).1.hasDerivAt
    have hc_pos : 0 < c := lt_of_le_of_lt hB_nn hc_mem.1
    have hc_le := sub_le_iff_le_add'.mp (abs_le.mp (hg c (hsub (Ioo_subset_Icc_self hc_mem))).2).2
    have hKc : K * c ^ 2 ≤ (s / 4) * c :=
      calc K * c ^ 2 = (K * c) * c := by ring
        _ ≤ (K * R₀) * c := by gcongr; exact hc_mem.2.le.trans hs_mem.2
        _ ≤ (s / 4) * c := by gcongr
    have hΔc : dg < (s / 4) * c :=
      (le_abs_self dg).trans_lt (hdg ▸ hΔB ▸ mul_lt_mul_of_pos_left hc_mem.1 (by positivity))
    have hneg : deriv g c < 0 := by nlinarith
    rw [hc_eq] at hneg
    have hmax_B : g B ≤ g s0 := hs_max hB_mem
    rcases div_neg_iff.mp hneg with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
  have ht_le : tstar ≤ B := h_upper f Δ tstar ht_mem ht_max hf rfl
  have hnegB_le : -B ≤ tstar := by
    have h1 : -tstar ≤ B := h_upper (fun t ↦ f (-t)) (-Δ) (-tstar)
      ⟨by linarith [ht_mem.2], by linarith [ht_mem.1]⟩
      (fun t ht ↦ by simpa using ht_max ⟨by linarith [ht.2], by linarith [ht.1]⟩)
      (fun t ht ↦ by
        have hft := hf (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
        have hcomp : HasDerivAt (fun u ↦ f (-u)) (-deriv f (-t)) t :=
          (hft.1.hasDerivAt.comp t (hasDerivAt_id t).neg).congr_deriv (by ring)
        refine ⟨hcomp.differentiableAt, ?_⟩
        rw [hcomp.deriv, show -deriv f (-t) - (-Δ - t * s) = -(deriv f (-t) - (Δ - (-t) * s)) by
          ring, abs_neg]
        simpa using hft.2) (abs_neg Δ)
    linarith
  have habs_t : |tstar| ≤ B := abs_le.mpr ⟨hnegB_le, ht_le⟩
  have ht_ioo : tstar ∈ Ioo (-R₀) R₀ := abs_lt.mp (habs_t.trans_lt hΔR)
  have hloc : IsLocalMax f tstar := ht_max.isLocalMax (Icc_mem_nhds ht_ioo.1 ht_ioo.2)
  have hres : |Δ - tstar * s| ≤ 16 * K * Δ ^ 2 / s ^ 2 := by
    have h1 := (hf tstar ht_mem).2
    rw [hloc.deriv_eq_zero, zero_sub, abs_neg] at h1
    have hsq : tstar ^ 2 ≤ B ^ 2 := by
      rw [← sq_abs tstar]; exact pow_le_pow_left₀ (abs_nonneg _) habs_t 2
    exact h1.trans ((mul_le_mul_of_nonneg_left hsq hK).trans_eq
      (by dsimp only [B]; rw [div_pow, mul_pow, sq_abs]; ring))
  refine ⟨tstar, ht_ioo, ht_max, hloc, habs_t, ?_⟩
  rw [show |tstar - Δ / s| = |Δ - tstar * s| / s by
    rw [show tstar - Δ / s = -((Δ - tstar * s) / s) by field_simp [hs.ne']; ring,
      abs_neg, abs_div, abs_of_pos hs], div_le_iff₀ hs]
  exact hres.trans_eq (by field_simp [hs.ne'])

private lemma small_signal_opt_of_quad_bounds {ι : Type*} {F : Filter ι}
    {f : ι → ℝ → ℝ} {Δ s t_tgt : ι → ℝ} {R₀ σ_min C_quad C_deriv : ℝ}
    (hR₀ : 0 < R₀) (hσ_min : 0 < σ_min) (hC_quad : 0 ≤ C_quad) (hC_deriv : 0 ≤ C_deriv)
    (hCR : C_deriv * R₀ ≤ σ_min / 8) (hΔ : Tendsto Δ F (𝓝 0))
    (hs_diff : (fun i ↦ s i - t_tgt i) =O[F] Δ) (ht_low : ∀ i, σ_min ≤ t_tgt i)
    (ht_high : ∃ T_max : ℝ, ∀ᶠ i in F, t_tgt i ≤ T_max)
    (hquad : ∀ i, ∀ t ∈ Icc (-R₀) R₀,
      |f i t - (t * Δ i - (t ^ 2 / 2) * s i)| ≤ C_quad * |t| ^ 3)
    (hderiv : ∀ i, ∀ t ∈ Icc (-R₀) R₀,
      DifferentiableAt ℝ (f i) t ∧ |deriv (f i) t - (Δ i - t * s i)| ≤ C_deriv * t ^ 2) :
    ∃ tstar : ι → ℝ,
      (∀ᶠ i in F, tstar i ∈ Ioo (-R₀) R₀ ∧
        IsMaxOn (f i) (Icc (-R₀) R₀) (tstar i) ∧ IsLocalMax (f i) (tstar i)) ∧
      (fun i ↦ tstar i - Δ i / t_tgt i) =O[F] (fun i ↦ Δ i ^ 2) ∧
      (fun i ↦ f i (tstar i) - Δ i ^ 2 / (2 * t_tgt i)) =O[F] (fun i ↦ Δ i ^ 3) := by
  classical
  obtain ⟨T_raw, hT_raw⟩ := ht_high
  let T_max : ℝ := max T_raw σ_min
  obtain ⟨C_s_raw, hC_s_ev⟩ := hs_diff.bound
  let C_s : ℝ := max C_s_raw 0
  have hΔ_abs : Tendsto (fun i ↦ |Δ i|) F (𝓝 0) := by simpa using hΔ.abs
  have hs_ev : ∀ᶠ i in F, |s i - t_tgt i| ≤ C_s * |Δ i| := hC_s_ev.mono fun i hi ↦ by
    simpa [Real.norm_eq_abs] using hi.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (abs_nonneg _))
  have hCΔ : ∀ᶠ i in F, C_s * |Δ i| ≤ σ_min / 2 :=
    (hΔ_abs.const_mul C_s).eventually_le_const (by simpa using half_pos hσ_min)
  have hΔR : ∀ᶠ i in F, 4 * |Δ i| / (σ_min / 2) < R₀ :=
    ((hΔ_abs.const_mul 4).div_const (σ_min / 2)).eventually_lt_const (by simpa using hR₀)
  have hΔ1 : ∀ᶠ i in F, |Δ i| ≤ 1 := hΔ_abs.eventually_le_const (by norm_num : (0 : ℝ) < 1)
  let P : ι → ℝ → Prop := fun i t ↦
    t ∈ Ioo (-R₀) R₀ ∧ IsMaxOn (f i) (Icc (-R₀) R₀) t ∧ IsLocalMax (f i) t ∧
    |t| ≤ 4 * |Δ i| / s i ∧ |t - Δ i / s i| ≤ 16 * C_deriv * Δ i ^ 2 / s i ^ 3
  have hex : ∀ᶠ i in F, ∃ t, P i t := by
    filter_upwards [hs_ev, hCΔ, hΔR] with i his hiC hiR
    have hs_low : σ_min / 2 ≤ s i := by linarith [(abs_le.mp (his.trans hiC)).1, ht_low i]
    exact exists_local_maximizer_quadratic_approx hR₀ (lt_of_lt_of_le (half_pos hσ_min) hs_low)
      hC_deriv (hCR.trans (by linarith)) ((div_le_div_of_nonneg_left (by positivity)
        (half_pos hσ_min) hs_low).trans_lt hiR) (hderiv i)
  let tstar : ι → ℝ := fun i ↦ if h : ∃ t, P i t then h.choose else 0
  have ht_ev : ∀ᶠ i in F, P i (tstar i) :=
    hex.mono fun i hi ↦ by simp only [tstar, hi, ↓reduceDIte]; exact hi.choose_spec
  have h_est : ∀ᶠ i in F, P i (tstar i) ∧ |s i - t_tgt i| ≤ C_s * |Δ i| ∧
      σ_min / 2 ≤ s i ∧ s i ≤ T_max + σ_min / 2 ∧ |Δ i| ≤ 1 ∧
      |tstar i - Δ i / s i| ≤ 16 * C_deriv / (σ_min / 2) ^ 3 * Δ i ^ 2 := by
    filter_upwards [ht_ev, hs_ev, hCΔ, hΔ1, hT_raw] with i hi his hiC hi1 hiT
    have hs_low : σ_min / 2 ≤ s i := by linarith [(abs_le.mp (his.trans hiC)).1, ht_low i]
    refine ⟨hi, his, hs_low, by linarith [(abs_le.mp (his.trans hiC)).2, le_max_left T_raw σ_min],
      hi1, hi.2.2.2.2.trans (by
        rw [show 16 * C_deriv * Δ i ^ 2 / s i ^ 3 = (16 * C_deriv / s i ^ 3) * Δ i ^ 2 by ring]
        gcongr)⟩
  refine ⟨tstar, ht_ev.mono fun i hi ↦ ⟨hi.1, hi.2.1, hi.2.2.1⟩, ?_, ?_⟩
  · refine Asymptotics.IsBigO.of_bound
      (16 * C_deriv / (σ_min / 2) ^ 3 + C_s / (σ_min / 2 * σ_min)) ?_
    filter_upwards [h_est] with i ⟨_, his, hs_low, _, _, h1⟩
    have hs_pos : 0 < s i := lt_of_lt_of_le (half_pos hσ_min) hs_low
    have ht_pos : 0 < t_tgt i := lt_of_lt_of_le hσ_min (ht_low i)
    have h2 : |Δ i / s i - Δ i / t_tgt i| ≤ C_s / (σ_min / 2 * σ_min) * Δ i ^ 2 := by
      rw [show Δ i / s i - Δ i / t_tgt i = Δ i * (t_tgt i - s i) / (s i * t_tgt i) by
          field_simp [hs_pos.ne', ht_pos.ne'], abs_div, abs_mul, abs_sub_comm,
        abs_of_pos (mul_pos hs_pos ht_pos)]
      exact ((div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left his (abs_nonneg _))
        (by positivity) (mul_le_mul hs_low (ht_low i) hσ_min.le hs_pos.le)).trans_eq
        (by rw [← sq_abs (Δ i)]; ring))
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, sq_abs]
    exact (abs_sub_le _ _ _).trans (by linarith)
  · let K1 := C_quad * (8 / σ_min) ^ 3
    let K2 := ((T_max + σ_min / 2) / 2) * (16 * C_deriv / (σ_min / 2) ^ 3) ^ 2
    let K3 := C_s / (2 * (σ_min / 2) * σ_min)
    refine Asymptotics.IsBigO.of_bound (K1 + K2 + K3) ?_
    filter_upwards [h_est] with i ⟨hi, his, hs_low, hs_high, hi1, h1⟩
    have hs_pos : 0 < s i := lt_of_lt_of_le (half_pos hσ_min) hs_low
    have ht_pos : 0 < t_tgt i := lt_of_lt_of_le hσ_min (ht_low i)
    have ht_le : |tstar i| ≤ (8 / σ_min) * |Δ i| := hi.2.2.2.1.trans
      ((div_le_div_of_nonneg_left (by positivity) (half_pos hσ_min) hs_low).trans_eq (by ring))
    have ht1 : |f i (tstar i) - (tstar i * Δ i - (tstar i ^ 2 / 2) * s i)| ≤ K1 * |Δ i| ^ 3 :=
      (hquad i (tstar i) (Ioo_subset_Icc_self hi.1)).trans
        ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ht_le 3) hC_quad).trans_eq
          (by dsimp only [K1]; ring))
    have ht2 : |(tstar i * Δ i - (tstar i ^ 2 / 2) * s i) - Δ i ^ 2 / (2 * s i)| ≤
        K2 * |Δ i| ^ 3 := by
      rw [show (tstar i * Δ i - (tstar i ^ 2 / 2) * s i) - Δ i ^ 2 / (2 * s i) =
          -(s i / 2) * (tstar i - Δ i / s i) ^ 2 by field_simp [hs_pos.ne']; ring,
        abs_mul, abs_neg, abs_pow, abs_of_pos (by positivity : 0 < s i / 2)]
      have hres2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      have hΔ4 : Δ i ^ 4 ≤ |Δ i| ^ 3 :=
        (by rw [show Δ i ^ 4 = (Δ i ^ 2) ^ 2 by ring, ← sq_abs (Δ i)]; ring :
            Δ i ^ 4 = |Δ i| * |Δ i| ^ 3).symm ▸
          (mul_le_mul_of_nonneg_right hi1 (by positivity)).trans_eq (one_mul _)
      exact ((mul_le_mul (by linarith : s i / 2 ≤ (T_max + σ_min / 2) / 2) hres2
        (by positivity) (by positivity)).trans_eq (by dsimp only [K2]; ring)).trans
        (mul_le_mul_of_nonneg_left hΔ4 (by positivity))
    have ht3 : |Δ i ^ 2 / (2 * s i) - Δ i ^ 2 / (2 * t_tgt i)| ≤ K3 * |Δ i| ^ 3 := by
      rw [show Δ i ^ 2 / (2 * s i) - Δ i ^ 2 / (2 * t_tgt i) =
          Δ i ^ 2 * (t_tgt i - s i) / (2 * s i * t_tgt i) by field_simp [hs_pos.ne', ht_pos.ne'],
        abs_div, abs_mul, abs_sub_comm, abs_of_pos (by positivity : 0 < 2 * s i * t_tgt i), abs_pow]
      exact (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left his (by positivity))
        (by positivity) (by nlinarith [ht_low i] : 2 * (σ_min / 2) * σ_min ≤ 2 * s i * t_tgt i)
        ).trans_eq (by dsimp only [K3]; ring)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
    linarith [abs_sub_le (f i (tstar i)) (tstar i * Δ i - (tstar i ^ 2 / 2) * s i)
      (Δ i ^ 2 / (2 * t_tgt i)),
      abs_sub_le (tstar i * Δ i - (tstar i ^ 2 / 2) * s i) (Δ i ^ 2 / (2 * s i))
        (Δ i ^ 2 / (2 * t_tgt i))]

/-- **Repaired small-signal optimality theorem for `expEVal`** (`\label{thm:small_signal}`,
`L422-459`): under bounded losses and `condLossVar K m l (Q i) = σ_{0,\mathrm{cond}}^2 + O(Δ_i)`
with `σ_{0,\mathrm{cond}} > 0` and `Δ_i → 0`, there exist interior local maximizers `ηstar i`
satisfying `ηstar i = Δ_i / σ_{0,\mathrm{cond}}^2 + O(Δ_i^2)` and
`realEPower (Q i) (expEVal K m l (ηstar i)) = Δ_i^2 / (2 * σ_{0,\mathrm{cond}}^2) + O(Δ_i^3)`.
-/
theorem thm_small_signal_repaired_exp {ι : Type*} {F : Filter ι}
    {K : Kernel 𝓩 𝓧} [IsMarkovKernel K] {m : 𝓧 × 𝓩 → 𝓨'} {l : 𝓨' × 𝓨 → ℝ}
    {Q : ι → Measure (𝓧 × 𝓨 × 𝓩)} [∀ i, IsProbabilityMeasure (Q i)]
    {M σ0_cond : ℝ} (hm : Measurable m) (hl : Measurable l)
    (hl_bdd : ∀ x y z, |l (m (x, z), y)| ≤ M) (hσ0 : 0 < σ0_cond)
    (hΔ : Tendsto (fun i ↦ kernelPredictivenessSignal K m l (Q i)) F (𝓝 0))
    (hs0 : (fun i ↦ condLossVar K m l (Q i) - σ0_cond ^ 2) =O[F]
      (fun i ↦ kernelPredictivenessSignal K m l (Q i))) :
    ∃ R₀ > 0, ∃ ηstar : ι → ℝ,
      (∀ᶠ i in F, ηstar i ∈ Ioo (-R₀) R₀ ∧
        IsMaxOn (fun t ↦ realEPower (Q i) (expEVal K m l t)) (Icc (-R₀) R₀) (ηstar i) ∧
        IsLocalMax (fun t ↦ realEPower (Q i) (expEVal K m l t)) (ηstar i)) ∧
      (fun i ↦ ηstar i - kernelPredictivenessSignal K m l (Q i) / σ0_cond ^ 2) =O[F]
        (fun i ↦ kernelPredictivenessSignal K m l (Q i) ^ 2) ∧
      (fun i ↦ realEPower (Q i) (expEVal K m l (ηstar i)) -
          kernelPredictivenessSignal K m l (Q i) ^ 2 / (2 * σ0_cond ^ 2)) =O[F]
        (fun i ↦ kernelPredictivenessSignal K m l (Q i) ^ 3) := by
  let M₀ := max M 0
  have hM₀ : 0 ≤ M₀ := le_max_right M 0
  have hl' : ∀ x y z, |l (m (x, z), y)| ≤ M₀ := fun x y z ↦ (hl_bdd x y z).trans (le_max_left _ _)
  let R₀ := σ0_cond ^ 2 / (24 * M₀ ^ 3 + 1)
  have hCR : 3 * M₀ ^ 3 * R₀ ≤ σ0_cond ^ 2 / 8 := by
    dsimp only [R₀]; rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [sq_nonneg σ0_cond, pow_nonneg hM₀ 3]
  exact ⟨R₀, by positivity, small_signal_opt_of_quad_bounds (by positivity) (sq_pos_of_pos hσ0)
    (by positivity) (by positivity) hCR hΔ hs0 (fun _ ↦ le_rfl)
    ⟨σ0_cond ^ 2, Eventually.of_forall fun _ ↦ le_rfl⟩
    (fun i t _ ↦ abs_expEPower_sub_quad_le (K := K) (Q := Q i) hm hl hl' t)
    (fun i t _ ↦ hasDerivAt_expEPower_and_bound (K := K) (Q := Q i) hm hl hl' t)⟩

/-- **Repaired small-signal optimality theorem for `cbRBEVal`** (`\label{thm:small_signal}`,
`L422-459` & Appendix E.3 `L2130-2160`): under bounded losses and
`Var[cbDiff K m l; Q i] = σ_{1,\mathrm{diff}}^2 + O(Δ_i)` with `σ_{1,\mathrm{diff}} > 0` and
`Δ_i → 0`, there exist interior local maximizers `lamstar i` (inside `(-R₀, R₀)` with
`R₀ ≤ 1 / (4 * M + 1)`) satisfying
`lamstar i = Δ_i / (σ_{1,\mathrm{diff}}^2 + Δ_i^2) + O(Δ_i^2)` and
`realEPower (Q i) (cbRBEVal K m l (lamstar i))` equals
`Δ_i^2 / (2 * (σ_{1,\mathrm{diff}}^2 + Δ_i^2)) + O(Δ_i^3)`. -/
theorem thm_small_signal_repaired_cb {ι : Type*} {F : Filter ι}
    {K : Kernel 𝓩 𝓧} [IsMarkovKernel K] {m : 𝓧 × 𝓩 → 𝓨'} {l : 𝓨' × 𝓨 → ℝ}
    {Q : ι → Measure (𝓧 × 𝓨 × 𝓩)} [∀ i, IsProbabilityMeasure (Q i)]
    {M σ1_diff : ℝ} (hm : Measurable m) (hl : Measurable l)
    (hl_bdd : ∀ x y z, |l (m (x, z), y)| ≤ M) (hσ1 : 0 < σ1_diff)
    (hΔ : Tendsto (fun i ↦ kernelPredictivenessSignal K m l (Q i)) F (𝓝 0))
    (hs1 : (fun i ↦ Var[cbDiff K m l; Q i] - σ1_diff ^ 2) =O[F]
      (fun i ↦ kernelPredictivenessSignal K m l (Q i))) :
    ∃ R₀ > 0, R₀ ≤ 1 / (4 * max M 0 + 1) ∧ ∃ lamstar : ι → ℝ,
      (∀ᶠ i in F, lamstar i ∈ Ioo (-R₀) R₀ ∧
        IsMaxOn (fun t ↦ realEPower (Q i) (cbRBEVal K m l t)) (Icc (-R₀) R₀) (lamstar i) ∧
        IsLocalMax (fun t ↦ realEPower (Q i) (cbRBEVal K m l t)) (lamstar i)) ∧
      (fun i ↦ lamstar i -
          kernelPredictivenessSignal K m l (Q i) /
            (σ1_diff ^ 2 + kernelPredictivenessSignal K m l (Q i) ^ 2)) =O[F]
        (fun i ↦ kernelPredictivenessSignal K m l (Q i) ^ 2) ∧
      (fun i ↦ realEPower (Q i) (cbRBEVal K m l (lamstar i)) -
          kernelPredictivenessSignal K m l (Q i) ^ 2 /
            (2 * (σ1_diff ^ 2 + kernelPredictivenessSignal K m l (Q i) ^ 2))) =O[F]
        (fun i ↦ kernelPredictivenessSignal K m l (Q i) ^ 3) := by
  let M₀ := max M 0
  have hM₀ : 0 ≤ M₀ := le_max_right M 0
  have hl' : ∀ x y z, |l (m (x, z), y)| ≤ M₀ := fun x y z ↦ (hl_bdd x y z).trans (le_max_left _ _)
  let R₀ := min (1 / (8 * M₀ + 2)) (σ1_diff ^ 2 / (128 * M₀ ^ 3 + 1))
  have hR₀ : 0 < R₀ := lt_min (by positivity) (by positivity)
  have hR₀_lt : R₀ < 1 / (4 * M₀ + 1) :=
    (min_le_left _ _).trans_lt (by rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith)
  have hCR : 16 * M₀ ^ 3 * R₀ ≤ σ1_diff ^ 2 / 8 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans (by
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [sq_nonneg σ1_diff, pow_nonneg hM₀ 3])
  have hs_diff : (fun i ↦ (Var[cbDiff K m l; Q i] + kernelPredictivenessSignal K m l (Q i) ^ 2) -
      (σ1_diff ^ 2 + kernelPredictivenessSignal K m l (Q i) ^ 2)) =O[F]
      (fun i ↦ kernelPredictivenessSignal K m l (Q i)) :=
    hs1.congr' (Eventually.of_forall fun _ ↦ by ring) (Eventually.of_forall fun _ ↦ rfl)
  have ht_high : ∃ T_max : ℝ,
      ∀ᶠ i in F, σ1_diff ^ 2 + kernelPredictivenessSignal K m l (Q i) ^ 2 ≤ T_max :=
    ⟨σ1_diff ^ 2 + 1, ((by simpa using hΔ.abs :
      Tendsto (fun i ↦ |kernelPredictivenessSignal K m l (Q i)|) F (𝓝 0)).eventually_le_const
        (by norm_num : (0 : ℝ) < 1)).mono fun i hi ↦ by
      have : kernelPredictivenessSignal K m l (Q i) ^ 2 ≤ 1 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (kernelPredictivenessSignal K m l (Q i))]
      linarith⟩
  exact ⟨R₀, hR₀, hR₀_lt.le, small_signal_opt_of_quad_bounds hR₀ (sq_pos_of_pos hσ1) (by positivity)
    (by positivity) hCR hΔ hs_diff
    (fun i ↦ by linarith [sq_nonneg (kernelPredictivenessSignal K m l (Q i))]) ht_high
    (fun i t ht ↦ abs_cbRBEPower_sub_quad_le (K := K) (Q := Q i) hm hl hl'
      ((abs_le.mpr ⟨ht.1, ht.2⟩).trans hR₀_lt.le))
    (fun i t ht ↦ hasDerivAt_cbRBEPower_and_bound (K := K) (Q := Q i) hm hl hl'
      ((abs_le.mpr ⟨ht.1, ht.2⟩).trans_lt hR₀_lt))⟩

/-- **Constant-conditional-mean specialization of Theorem `\ref{thm:small_signal}`**: whenever
`yz ↦ ∫ x', l (m (x', yz.2), yz.1) ∂K yz.2` is `(Q i).map Prod.snd`-a.s. constant for each `i`,
the marginal dummy variance `Var[l(m(X̃, Z), Y); dummyMarginal K (Q i)]` equals `condLossVar`, and
the marginal observed variance `Var[l(m(X, Z), Y); Q i]` equals `Var[cbDiff K m l; Q i]`, so the
literal marginal-variance conclusions of Theorem `\ref{thm:small_signal}` hold. -/
theorem thm_small_signal_of_ae_const_condMean {ι : Type*} {F : Filter ι}
    {K : Kernel 𝓩 𝓧} [IsMarkovKernel K] {m : 𝓧 × 𝓩 → 𝓨'} {l : 𝓨' × 𝓨 → ℝ}
    {Q : ι → Measure (𝓧 × 𝓨 × 𝓩)} [∀ i, IsProbabilityMeasure (Q i)]
    {M σ0 σ1 : ℝ} (hm : Measurable m) (hl : Measurable l)
    (hl_bdd : ∀ x y z, |l (m (x, z), y)| ≤ M) (hσ0 : 0 < σ0) (hσ1 : 0 < σ1)
    (hconst : ∀ i, ∃ c : ℝ,
      ∀ᵐ yz ∂(Q i).map Prod.snd, (∫ x', l (m (x', yz.2), yz.1) ∂K yz.2) = c)
    (hΔ : Tendsto (fun i ↦ kernelPredictivenessSignal K m l (Q i)) F (𝓝 0))
    (hs0 : (fun i ↦
        Var[fun p : 𝓧 × 𝓨 × 𝓩 ↦ l (m (p.1, p.2.2), p.2.1); dummyMarginal K (Q i)] - σ0 ^ 2)
      =O[F] (fun i ↦ kernelPredictivenessSignal K m l (Q i)))
    (hs1 : (fun i ↦
        Var[fun p : 𝓧 × 𝓨 × 𝓩 ↦ l (m (p.1, p.2.2), p.2.1); Q i] - σ1 ^ 2)
      =O[F] (fun i ↦ kernelPredictivenessSignal K m l (Q i))) :
    (∃ R₀ > 0, ∃ ηstar : ι → ℝ,
      (∀ᶠ i in F, ηstar i ∈ Ioo (-R₀) R₀ ∧
        IsMaxOn (fun t ↦ realEPower (Q i) (expEVal K m l t)) (Icc (-R₀) R₀) (ηstar i) ∧
        IsLocalMax (fun t ↦ realEPower (Q i) (expEVal K m l t)) (ηstar i)) ∧
      (fun i ↦ ηstar i - kernelPredictivenessSignal K m l (Q i) / σ0 ^ 2) =O[F]
        (fun i ↦ kernelPredictivenessSignal K m l (Q i) ^ 2) ∧
      (fun i ↦ realEPower (Q i) (expEVal K m l (ηstar i)) -
          kernelPredictivenessSignal K m l (Q i) ^ 2 / (2 * σ0 ^ 2)) =O[F]
        (fun i ↦ kernelPredictivenessSignal K m l (Q i) ^ 3)) ∧
    (∃ R₁ > 0, R₁ ≤ 1 / (4 * max M 0 + 1) ∧ ∃ lamstar : ι → ℝ,
      (∀ᶠ i in F, lamstar i ∈ Ioo (-R₁) R₁ ∧
        IsMaxOn (fun t ↦ realEPower (Q i) (cbRBEVal K m l t)) (Icc (-R₁) R₁) (lamstar i) ∧
        IsLocalMax (fun t ↦ realEPower (Q i) (cbRBEVal K m l t)) (lamstar i)) ∧
      (fun i ↦ lamstar i -
          kernelPredictivenessSignal K m l (Q i) /
            (σ1 ^ 2 + kernelPredictivenessSignal K m l (Q i) ^ 2)) =O[F]
        (fun i ↦ kernelPredictivenessSignal K m l (Q i) ^ 2) ∧
      (fun i ↦ realEPower (Q i) (cbRBEVal K m l (lamstar i)) -
          kernelPredictivenessSignal K m l (Q i) ^ 2 /
            (2 * (σ1 ^ 2 + kernelPredictivenessSignal K m l (Q i) ^ 2))) =O[F]
        (fun i ↦ kernelPredictivenessSignal K m l (Q i) ^ 3)) :=
  ⟨thm_small_signal_repaired_exp hm hl hl_bdd hσ0 hΔ (hs0.congr' (Eventually.of_forall fun i ↦ by
      dsimp only; rw [← condLossVar_eq_marginal_var_of_ae_const hm hl hl_bdd (hconst i)])
      (Eventually.of_forall fun _ ↦ rfl)),
    thm_small_signal_repaired_cb hm hl hl_bdd hσ1 hΔ (hs1.congr' (Eventually.of_forall fun i ↦ by
      dsimp only; rw [← variance_cbDiff_eq_marginal_var_of_ae_const hm hl (hconst i)])
      (Eventually.of_forall fun _ ↦ rfl))⟩

end SmallSignalTheorem

end Papers.arxiv_2610_11388
