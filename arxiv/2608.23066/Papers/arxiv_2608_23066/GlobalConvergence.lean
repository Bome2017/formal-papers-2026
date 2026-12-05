module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Herty, Hui Huang, and Hicham
   Kouhkouh, "Convergence of Time-Discrete Finite-Particle Consensus-Based Optimization in Hilbert
   Spaces", arXiv:2608.23066 (2026-08-24), https://arxiv.org/abs/2608.23066.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2608_23066.Consensus
public import Papers.arxiv_2608_23066.Regularity

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Global Convergence to the Active-Subspace Minimum and Quantitative Laplace Principle

Section 4 of Herty, Huang, and Kouhkouh (`arXiv:2608.23066`): dimensionless drift and
noise-variance parameters, active-subspace sublevel well-preparedness, guarded `essInf` bounds on
probability spaces, the discrete error estimate (Theorem 4.3), `h → 0⁺` and trace-class stability
(Remark 4.4), the quantitative Laplace principle (Lemma 4.5), convergence to accuracy `η > 0`
(Corollary 4.6), and an infinite-dimensional `ℓ²(ℕ)` joint witness.

## Source correspondence

Read against `main.tex`:
* Assumption 4.1 (`\label{assump:error_framework}`, `\label{eq:osl_condition}`,
  `\label{eq:quadratic_condition}`, lines 595–656): `driftParam`, `noiseVarParam`,
  `one_sub_driftParam_sq_add_noiseVarParam`, `contraction_param_iff`, `energySublevelSet`,
  `IsWellPrepared`.
* Theorem 4.3 (`\label{thm:discrete_error}`, `\label{eq:initial_condition_B}`,
  `\label{eq:energy_diff_1}`, `\label{eq:energy_diff_2}`, `\label{eq:conditional_energy_step}`,
  `\label{eq:gradient_vanish}`) & Remark 4.4: `exp_energy_diff_ge_linear`,
  `exp_energy_diff_ge_quadUpperBound`, `sum_exp_inner_grad_consensusPoint_eq_zero`,
  `condExp_exp_energy_step_ge`, `integral_exp_energy_succ_sub_ge`, `discrete_error_estimate`,
  `exists_consensus_limit_with_error_estimate`, `tendsto_wellPreparedCoeff_nhdsWithin_zero`,
  `wellPreparedLimit_le_of_traceClass`.
* Lemma 4.5 (`\label{lem:asymptotic_laplace}`, `\label{eq:pos_mass_assumption}`,
  `\label{eq:laplace_lower_bound}`, `\label{eq:laplace_upper_bound}`) & Corollary 4.6
  (`\label{cor:asymptotic_convergence}`, `\label{eq:upper_bound_eta}`): `laplace_lower_bound`,
  `laplace_upper_bound`, `asymptotic_laplace_principle`, `exists_alpha_laplace_error_lt`,
  `asymptotic_convergence_to_minimum`, `exists_hilbert_cbo_global_convergence_witness`.
-/

public section
open ContinuousLinearMap Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace NNReal Topology lp

namespace Papers.arxiv_2608_23066

/-! ### Dimensionless single-step parameters and contraction bridge -/
section Parameters
/-- Dimensionless single-step drift parameter `γ = λ * h`. -/
def driftParam (lam h : ℝ) : ℝ := lam * h
/-- Defining formula for `driftParam`. -/
theorem driftParam_def (lam h : ℝ) : driftParam lam h = lam * h := by rfl
/-- Dimensionless single-step noise-variance parameter `ζ² = σ² * h * C_{Q,M}`. -/
def noiseVarParam {M : ℕ} (σ h : ℝ) (β : Fin M → ℝ) : ℝ := σ ^ 2 * h * truncatedTrace β
/-- Defining formula for `noiseVarParam`. -/
theorem noiseVarParam_def {M : ℕ} (σ h : ℝ) (β : Fin M → ℝ) :
    noiseVarParam σ h β = σ ^ 2 * h * truncatedTrace β := by rfl
/-- Nonnegativity of `noiseVarParam σ h β` when `0 ≤ h` and `∀ k, 0 ≤ β k`. -/
theorem noiseVarParam_nonneg {M : ℕ} (σ : ℝ) {h : ℝ} (hh : 0 ≤ h) {β : Fin M → ℝ}
    (hβ : ∀ k, 0 ≤ β k) : 0 ≤ noiseVarParam σ h β := by
  rw [noiseVarParam_def]
  exact mul_nonneg (mul_nonneg (sq_nonneg _) hh) (truncatedTrace_nonneg hβ)
/-- Algebraic bridge `(1 - γ)² + ζ² = 1 - h * m` to `consensusRate`. -/
theorem one_sub_driftParam_sq_add_noiseVarParam {M : ℕ} (lam σ h : ℝ) (β : Fin M → ℝ) :
    (1 - driftParam lam h) ^ 2 + noiseVarParam σ h β = 1 - h * consensusRate lam σ h β := by
  rw [driftParam_def, noiseVarParam_def, one_sub_mul_consensusRate]
/-- Under `0 ≤ h`, `∀ k, 0 ≤ β k`, and `(1 - γ)² + ζ² < 1`, we have `0 < γ`. -/
theorem driftParam_pos_of_contraction {M : ℕ} {lam σ h : ℝ} {β : Fin M → ℝ} (hh : 0 ≤ h)
    (hβ : ∀ k, 0 ≤ β k) (hcontr : (1 - driftParam lam h) ^ 2 + noiseVarParam σ h β < 1) :
    0 < driftParam lam h := by
  have hζ : 0 ≤ noiseVarParam σ h β := noiseVarParam_nonneg σ hh hβ
  by_contra! hle; nlinarith [sq_nonneg (driftParam lam h)]
/-- Under `0 < h`, `∀ k, 0 ≤ β k`, and `(1 - γ)² + ζ² < 1`, we have `0 < lam`. -/
theorem lam_pos_of_contraction {M : ℕ} {lam σ h : ℝ} {β : Fin M → ℝ} (hh : 0 < h)
    (hβ : ∀ k, 0 ≤ β k) (hcontr : (1 - driftParam lam h) ^ 2 + noiseVarParam σ h β < 1) :
    0 < lam := by
  have hγ : 0 < driftParam lam h := driftParam_pos_of_contraction hh.le hβ hcontr
  rw [driftParam_def] at hγ; exact pos_of_mul_pos_left hγ hh.le

/-- Equivalence of `(1 - γ)² + ζ² < 1` with `σ² C_{Q,M} < 2λ` and `h < (2λ - σ² C_{Q,M}) / λ²`. -/
theorem contraction_param_iff {M : ℕ} {lam σ h : ℝ} {β : Fin M → ℝ}
    (hh : 0 < h) (hβ : ∀ k, 0 ≤ β k) :
    (1 - driftParam lam h) ^ 2 + noiseVarParam σ h β < 1 ↔
      σ ^ 2 * truncatedTrace β < 2 * lam ∧
        h < (2 * lam - σ ^ 2 * truncatedTrace β) / lam ^ 2 := by
  constructor
  · intro hcontr
    have hlam_sq : 0 < lam ^ 2 := sq_pos_of_pos (lam_pos_of_contraction hh hβ hcontr)
    rw [one_sub_driftParam_sq_add_noiseVarParam] at hcontr
    have hm : 0 < consensusRate lam σ h β :=
      pos_of_mul_pos_right (by linarith : 0 < h * consensusRate lam σ h β) hh.le
    rw [consensusRate_def] at hm
    exact ⟨by linarith [mul_pos hlam_sq hh], (lt_div_iff₀ hlam_sq).2 (by linarith)⟩
  · rintro ⟨h_param, hh_ub⟩
    rw [one_sub_driftParam_sq_add_noiseVarParam]
    exact one_sub_mul_consensusRate_lt_one hβ hh h_param hh_ub
end Parameters

/-! ### Active-subspace sublevel sets and well-preparedness -/
section SublevelAndWellPrepared
variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
/-- Active-subspace energy sublevel set `B_δ = {x ∈ V : ℰ(x) ≤ E_min + δ}` (Lemma 4.5). -/
def energySublevelSet {M : ℕ} (φ : Fin M → H) (ℰ : H → ℝ) (E_min δ : ℝ) : Set H :=
  {x : H | x ∈ activeSubspace φ ∧ ℰ x ≤ E_min + δ}
/-- Defining formula for `energySublevelSet`. -/
theorem energySublevelSet_def {M : ℕ} (φ : Fin M → H) (ℰ : H → ℝ) (E_min δ : ℝ) :
    energySublevelSet φ ℰ E_min δ = {x : H | x ∈ activeSubspace φ ∧ ℰ x ≤ E_min + δ} := by rfl
/-- Membership characterization for `energySublevelSet`. -/
@[simp, grind =]
theorem mem_energySublevelSet_iff {M : ℕ} {φ : Fin M → H} {ℰ : H → ℝ} {E_min δ : ℝ} {x : H} :
    x ∈ energySublevelSet φ ℰ E_min δ ↔ x ∈ activeSubspace φ ∧ ℰ x ≤ E_min + δ := by rfl
/-- Well-preparedness (`\label{eq:pos_mass_assumption}`): every `energySublevelSet φ ℰ E_min δ`
(`δ > 0`) carries strictly positive `μ`-mass. -/
def IsWellPrepared {_ : MeasurableSpace Ω} {M : ℕ} (φ : Fin M → H) (ℰ : H → ℝ) (E_min : ℝ)
    (X_in : Ω → H) (μ : Measure Ω) : Prop :=
  ∀ δ : ℝ, 0 < δ → 0 < μ {ω | X_in ω ∈ energySublevelSet φ ℰ E_min δ}
/-- Defining formula for `IsWellPrepared`. -/
theorem isWellPrepared_def {_ : MeasurableSpace Ω} {M : ℕ} (φ : Fin M → H) (ℰ : H → ℝ)
    (E_min : ℝ) (X_in : Ω → H) (μ : Measure Ω) :
    IsWellPrepared φ ℰ E_min X_in μ =
      ∀ δ : ℝ, 0 < δ → 0 < μ {ω | X_in ω ∈ energySublevelSet φ ℰ E_min δ} := by rfl
/-- Characterization of `IsWellPrepared`. -/
@[simp, grind =]
theorem isWellPrepared_iff {_ : MeasurableSpace Ω} {M : ℕ} {φ : Fin M → H} {ℰ : H → ℝ}
    {E_min : ℝ} {X_in : Ω → H} {μ : Measure Ω} :
    IsWellPrepared φ ℰ E_min X_in μ ↔
      ∀ δ : ℝ, 0 < δ → 0 < μ {ω | X_in ω ∈ energySublevelSet φ ℰ E_min δ} := by rfl
end SublevelAndWellPrepared

/-! ### Guarded essential-infimum bounds on nonzero and probability spaces -/
section GuardedEssInf
variable {Ω : Type*} {_ : MeasurableSpace Ω}

/-- Any `g : Ω → ℝ` bounded below `μ`-a.e. satisfies `IsBoundedUnder (· ≥ ·) (ae μ) g`. -/
theorem isBoundedUnder_ge_ae_of_ae_le {μ : Measure Ω} {E_min : ℝ} {g : Ω → ℝ}
    (hg : ∀ᵐ ω ∂μ, E_min ≤ g ω) : IsBoundedUnder (· ≥ ·) (ae μ) g :=
  isBoundedUnder_of_eventually_ge hg

/-- On any nonzero measure space `[NeZero μ]`, every `g : Ω → ℝ` satisfies
`IsCoboundedUnder (· ≥ ·) (ae μ) g`. -/
theorem isCoboundedUnder_ge_ae_real (μ : Measure Ω) [NeZero μ] (g : Ω → ℝ) :
    IsCoboundedUnder (· ≥ ·) (ae μ) g := by
  by_contra hncob
  have hall : ∀ k : ℕ, ∀ᵐ ω ∂μ, (k : ℝ) < g ω := fun k ↦ by
    simpa only [not_le] using
      not_frequently.1 fun hfreq ↦ hncob (IsCoboundedUnder.of_frequently_le hfreq)
  have : (ae μ).NeBot := ae_neBot.2 (NeZero.ne μ)
  obtain ⟨ω, hω⟩ := (ae_all_iff.2 hall).exists
  obtain ⟨k, hk⟩ := exists_nat_gt (g ω)
  exact (hω k).not_gt hk

/-- Guarded lower bound `E_min ≤ essInf g μ` on any nonzero measure space `[NeZero μ]`. -/
theorem le_essInf_of_ae_lower_bound {μ : Measure Ω} [NeZero μ] {E_min : ℝ} {g : Ω → ℝ}
    (hg : ∀ᵐ ω ∂μ, E_min ≤ g ω) : E_min ≤ essInf g μ :=
  le_essInf_of_ae_le E_min hg (isCoboundedUnder_ge_ae_real μ g)

/-- Guarded almost-everywhere inequality `∀ᵐ ω ∂μ, essInf g μ ≤ g ω` when `g` is bounded below. -/
theorem ae_essInf_le_of_ae_lower_bound {μ : Measure Ω} {E_min : ℝ} {g : Ω → ℝ}
    (hg : ∀ᵐ ω ∂μ, E_min ≤ g ω) : ∀ᵐ ω ∂μ, essInf g μ ≤ g ω :=
  ae_essInf_le (isBoundedUnder_ge_ae_of_ae_le hg)

/-- On `[IsProbabilityMeasure μ]`, if `0 ≤ α` and `g` is `μ`-a.e. measurable and bounded below,
then `∫ exp(-α g) ∂μ ≤ exp(-α essInf g μ)`. -/
theorem integral_exp_neg_mul_le_exp_essInf {μ : Measure Ω} [IsProbabilityMeasure μ]
    {α E_min : ℝ} (hα : 0 ≤ α) {g : Ω → ℝ} (hg_meas : AEMeasurable g μ)
    (hg_lb : ∀ᵐ ω ∂μ, E_min ≤ g ω) :
    ∫ ω, Real.exp (-α * g ω) ∂μ ≤ Real.exp (-α * essInf g μ) := by
  have hc : Continuous fun x : ℝ ↦ Real.exp (-α * x) := by fun_prop
  have hexp_int : Integrable (fun ω ↦ Real.exp (-α * g ω)) μ := by
    refine Integrable.of_bound (hc.measurable.comp_aemeasurable hg_meas).aestronglyMeasurable
      (Real.exp (-α * E_min)) ?_
    filter_upwards [hg_lb] with ω hω
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact Real.exp_le_exp.2 (by nlinarith)
  have hae_le : (fun ω ↦ Real.exp (-α * g ω)) ≤ᵐ[μ] fun _ ↦ Real.exp (-α * essInf g μ) := by
    filter_upwards [ae_essInf_le_of_ae_lower_bound hg_lb] with ω hω
    exact Real.exp_le_exp.2 (by nlinarith)
  refine (integral_mono_ae hexp_int (integrable_const _) hae_le).trans_eq ?_
  rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
end GuardedEssInf

/-! ### Theorem 4.3: discrete error estimate and intermediate steps -/
section DiscreteErrorEstimate
open TopologicalSpace

/-- Pathwise convexity lower bound (`\label{eq:energy_diff_1}`, `main.tex` lines 804–806). -/
theorem exp_energy_diff_ge_linear {H : Type*} {N : ℕ} (ℰ : H → ℝ) (α : ℝ) (x y : Fin N → H) :
    -(α / (N : ℝ)) * ∑ i : Fin N, Real.exp (-α * ℰ (x i)) * (ℰ (y i) - ℰ (x i)) ≤
      (1 / (N : ℝ)) * ∑ i : Fin N, Real.exp (-α * ℰ (y i)) -
        (1 / (N : ℝ)) * ∑ i : Fin N, Real.exp (-α * ℰ (x i)) := by
  have hsum : ∑ i : Fin N, (-α * (Real.exp (-α * ℰ (x i)) * (ℰ (y i) - ℰ (x i)))) ≤
      ∑ i : Fin N, (Real.exp (-α * ℰ (y i)) - Real.exp (-α * ℰ (x i))) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hexp := Real.add_one_le_exp (-α * (ℰ (y i) - ℰ (x i)))
    have hmul := mul_le_mul_of_nonneg_left
      (show -α * (ℰ (y i) - ℰ (x i)) ≤ Real.exp (-α * (ℰ (y i) - ℰ (x i))) - 1 by linarith)
      (Real.exp_pos (-α * ℰ (x i))).le
    have hrew : Real.exp (-α * ℰ (x i)) * (Real.exp (-α * (ℰ (y i) - ℰ (x i))) - 1) =
        Real.exp (-α * ℰ (y i)) - Real.exp (-α * ℰ (x i)) := by
      rw [mul_sub, mul_one, ← Real.exp_add,
        show -α * ℰ (x i) + -α * (ℰ (y i) - ℰ (x i)) = -α * ℰ (y i) by ring]
    linarith
  have hmulN := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, mul_sub] at hmulN
  have hrewL : (1 / (N : ℝ)) * (-α * ∑ i : Fin N, Real.exp (-α * ℰ (x i)) * (ℰ (y i) - ℰ (x i))) =
      -(α / (N : ℝ)) * ∑ i : Fin N, Real.exp (-α * ℰ (x i)) * (ℰ (y i) - ℰ (x i)) := by ring
  rwa [hrewL] at hmulN

/-- Pathwise quadratic Taylor lower bound (`\label{eq:energy_diff_2}`, lines 813–818). -/
theorem exp_energy_diff_ge_quadUpperBound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {N : ℕ} {L_E : ℝ} {ℰ : H → ℝ} {grad : H → H}
    (hub : HasQuadUpperBound L_E ℰ grad) {α : ℝ} (hα : 0 ≤ α) (x y : Fin N → H) :
    -(α / (N : ℝ)) * ∑ i : Fin N, Real.exp (-α * ℰ (x i)) *
        (⟪grad (x i), y i - x i⟫_ℝ + (L_E / 2) * ‖y i - x i‖ ^ 2) ≤
      (1 / (N : ℝ)) * ∑ i : Fin N, Real.exp (-α * ℰ (y i)) -
        (1 / (N : ℝ)) * ∑ i : Fin N, Real.exp (-α * ℰ (x i)) := by
  refine le_trans ?_ (exp_energy_diff_ge_linear ℰ α x y)
  have hsum : ∑ i : Fin N, Real.exp (-α * ℰ (x i)) * (ℰ (y i) - ℰ (x i)) ≤
      ∑ i : Fin N, Real.exp (-α * ℰ (x i)) *
        (⟪grad (x i), y i - x i⟫_ℝ + (L_E / 2) * ‖y i - x i‖ ^ 2) :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
      (hasQuadUpperBound_iff.1 hub (x i) (y i)) (Real.exp_pos _).le
  linarith [mul_le_mul_of_nonneg_left hsum (div_nonneg hα (Nat.cast_nonneg N))]

/-- Vanishing of the Gibbs-weighted consensus-gradient drift (`\label{eq:gradient_vanish}`). -/
theorem sum_exp_inner_grad_consensusPoint_eq_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {N : ℕ} [NeZero N] (ℰ : H → ℝ) (grad : H → H) (α : ℝ)
    (x : Fin N → H) :
    ∑ i : Fin N, Real.exp (-α * ℰ (x i)) *
        ⟪grad (consensusPoint ℰ α x), x i - consensusPoint ℰ α x⟫_ℝ = 0 := by
  simp_rw [← real_inner_smul_right]
  rw [← inner_sum, sum_exp_smul_sub_consensusPoint, inner_zero_right]

private lemma condExp_finsetSum {Ω ι : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    μ[fun ω ↦ ∑ i ∈ s, f i ω | m] =ᵐ[μ] fun ω ↦ ∑ i ∈ s, μ[f i | m] ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have ha_int : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
      have hs_int : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ :=
        integrable_finsetSum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have hadd := condExp_add ha_int hs_int m
      have his := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      rw [show (fun ω ↦ ∑ i ∈ insert a s, f i ω) = f a + fun ω ↦ ∑ i ∈ s, f i ω by
        ext ω; exact Finset.sum_insert ha]
      filter_upwards [hadd, his] with ω h1 h2
      simp only [Pi.add_apply] at h1; rw [h1, h2, Finset.sum_insert ha]
private lemma tendsto_sum_finset {α ι : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {g : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
private lemma continuous_grad_of_osl_of_quadUpperBound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {C_E L_E : ℝ} {ℰ : H → ℝ} {grad : H → H}
    (hd : ∀ x : H, HasFDerivAt ℰ (innerSL ℝ (grad x)) x)
    (hosl : IsOneSidedLipschitzGrad C_E grad) (hub : HasQuadUpperBound L_E ℰ grad) :
    Continuous grad :=
  (hasLipschitzGrad_of_osl_of_quadUpperBound (le_max_right C_E 0) (le_max_right L_E 0) hd
    (hosl.mono (le_max_left C_E 0)) (hub.mono (le_max_left L_E 0))).continuous_grad
private lemma memLp_grad_of_osl_of_quadUpperBound {H Ω : Type*} {_ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {C_E L_E : ℝ} {ℰ : H → ℝ} {grad : H → H}
    (hd : ∀ x : H, HasFDerivAt ℰ (innerSL ℝ (grad x)) x)
    (hosl : IsOneSidedLipschitzGrad C_E grad) (hub : HasQuadUpperBound L_E ℰ grad)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → H} (hX_L2 : MemLp X 2 μ) :
    MemLp (fun ω ↦ grad (X ω)) 2 μ := by
  set C' : ℝ := max C_E 0; set L' : ℝ := max L_E 0
  have hae : AEStronglyMeasurable (fun ω ↦ grad (X ω)) μ :=
    (continuous_grad_of_osl_of_quadUpperBound hd hosl hub).comp_aestronglyMeasurable
      hX_L2.aestronglyMeasurable
  refine ((memLp_const ‖grad 0‖).add (hX_L2.norm.const_mul (L' + C'))).mono' hae
    (Eventually.of_forall fun ω ↦ ?_)
  have h1 : ‖grad (X ω)‖ ≤ ‖grad 0‖ + ‖grad (X ω) - grad 0‖ := by
    simpa only [add_sub_cancel] using norm_add_le (grad 0) (grad (X ω) - grad 0)
  have h2 : ‖grad (X ω) - grad 0‖ ≤ (L' + C') * ‖X ω‖ := by
    simpa only [sub_zero] using lipschitz_grad_of_osl_of_quadUpperBound (le_max_right C_E 0)
      (le_max_right L_E 0) hd (hosl.mono (le_max_left C_E 0)) (hub.mono (le_max_left L_E 0))
      (X ω) 0
  exact h1.trans (add_le_add_right h2 _)
private lemma memLp_bdd_smul_two {H Ω : Type*} {_ : MeasurableSpace Ω} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {μ : Measure Ω} {w : Ω → ℝ} {C : ℝ} (hw_meas : AEStronglyMeasurable w μ)
    (hw_bdd : ∀ ω, |w ω| ≤ C) {U : Ω → H} (hU_L2 : MemLp U 2 μ) :
    MemLp (fun ω ↦ w ω • U ω) 2 μ := by
  refine (hU_L2.norm.const_mul C).mono' (hw_meas.smul hU_L2.aestronglyMeasurable)
    (Eventually.of_forall fun ω ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right (hw_bdd ω) (norm_nonneg _)
private lemma integrable_inner_of_memLp_two {H Ω : Type*} {_ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {μ : Measure Ω} {u v : Ω → H}
    (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) : Integrable (fun ω ↦ ⟪u ω, v ω⟫_ℝ) μ := by
  refine ((hu.norm.integrable_sq.add hv.norm.integrable_sq).div_const 2).mono'
    (hu.aestronglyMeasurable.inner hv.aestronglyMeasurable) (Eventually.of_forall fun ω ↦ ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs]
  nlinarith [abs_real_inner_le_norm (u ω) (v ω), sq_nonneg (‖u ω‖ - ‖v ω‖)]
private lemma ae_mem_activeSubspace_of_identDistrib {H Ω : Type*} {_ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
    {M N : ℕ} [NeZero N] {φ : Fin M → H} {μ : Measure Ω} {X₀ : Fin N → Ω → H} {X_in : Ω → H}
    (hX₀_mem : ∀ i ω, X₀ i ω ∈ activeSubspace φ) (hX₀_id : ∀ i, IdentDistrib (X₀ i) X_in μ μ) :
    ∀ᵐ ω ∂μ, X_in ω ∈ activeSubspace φ := by
  let i0 : Fin N := ⟨0, NeZero.pos N⟩
  have hVc : MeasurableSet (activeSubspace φ : Set H)ᶜ :=
    (isClosed_activeSubspace φ).measurableSet.compl
  rw [ae_iff]; change μ (X_in ⁻¹' (activeSubspace φ : Set H)ᶜ) = 0
  rw [← Measure.map_apply_of_aemeasurable (hX₀_id i0).aemeasurable_snd hVc,
    ← (hX₀_id i0).map_eq, Measure.map_apply_of_aemeasurable (hX₀_id i0).aemeasurable_fst hVc,
    show X₀ i0 ⁻¹' (activeSubspace φ : Set H)ᶜ = ∅ by ext ω; simp [hX₀_mem i0 ω], measure_empty]
private lemma integrable_and_pos_exp_energy {H Ω : Type*} {_ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
    {M : ℕ} {φ : Fin M → H} {ℰ : H → ℝ} (hℰ : Continuous ℰ) {E_min α : ℝ} (hα : 0 ≤ α)
    (hE_min : ∀ x ∈ activeSubspace φ, E_min ≤ ℰ x) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → H} (hY_meas : AEMeasurable Y μ) (hY_mem : ∀ᵐ ω ∂μ, Y ω ∈ activeSubspace φ) :
    Integrable (fun ω ↦ Real.exp (-α * ℰ (Y ω))) μ ∧ 0 < ∫ ω, Real.exp (-α * ℰ (Y ω)) ∂μ := by
  have hc : Continuous fun x : H ↦ Real.exp (-α * ℰ x) :=
    Real.continuous_exp.comp (continuous_const.mul hℰ)
  have hint : Integrable (fun ω ↦ Real.exp (-α * ℰ (Y ω))) μ := by
    refine Integrable.of_bound (hc.measurable.comp_aemeasurable hY_meas).aestronglyMeasurable
      (Real.exp (-α * E_min)) ?_
    filter_upwards [hY_mem] with ω hω
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.2 (by nlinarith [hE_min _ hω])
  refine ⟨hint, ?_⟩
  rw [integral_pos_iff_support_of_nonneg (fun _ ↦ (Real.exp_pos _).le) hint,
    show Function.support (fun ω ↦ Real.exp (-α * ℰ (Y ω))) = Set.univ by
      ext ω; simp [(Real.exp_pos _).ne'], measure_univ]
  exact zero_lt_one

section StochasticEnergySteps
variable {H Ω : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SeparableSpace H]
private lemma isMartingaleDifference_noiseIncrement' {M N : ℕ} [NeZero N] (lam σ h : ℝ)
    (β : Fin M → ℝ) (φ : Fin M → H) {ℰ : H → ℝ} (hℰ : Continuous ℰ) (α : ℝ)
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ] {X₀ : Fin N → Ω → H}
    {ζ : ℕ → Fin M → Ω → ℝ} (hX₀_meas : ∀ i, StronglyMeasurable[ℱ 0] (X₀ i))
    (hX₀_L2 : ∀ i, MemLp (X₀ i) 2 μ) (hζ_meas : ∀ n k, StronglyMeasurable[ℱ (n + 1)] (ζ n k))
    (hζ_law : ∀ n k, HasLaw (ζ n k) (gaussianReal 0 1) μ)
    (hζ_indep : ∀ n, Indep (MeasurableSpace.comap (fun ω k ↦ ζ n k ω) inferInstance) (ℱ n) μ)
    (i : Fin N) :
    IsMartingaleDifference (fun n ω ↦
      noiseIncrement σ h β φ ℰ α (fun j ↦ cboTrajectory lam σ h β φ ℰ α X₀ ζ n j ω)
        (fun k ↦ ζ n k ω) i) ℱ μ := by
  rw [isMartingaleDifference_iff]
  exact ⟨fun n ↦ stronglyMeasurable_noiseIncrement lam σ h β φ hℰ α hX₀_meas hζ_meas n i,
    fun n ↦ (memLp_noiseIncrement lam σ h β φ hℰ α hX₀_meas hX₀_L2 hζ_meas hζ_law hζ_indep n
      i).integrable one_le_two,
    fun n ↦ condExp_noiseIncrement_ae_eq_zero lam σ h β φ hℰ α hX₀_meas hX₀_L2 hζ_meas hζ_law
      hζ_indep n i⟩
private lemma integrable_exp_trajectory {M N : ℕ} (lam σ h : ℝ) (β : Fin M → ℝ) (φ : Fin M → H)
    {ℰ : H → ℝ} (hℰ : Continuous ℰ) {α : ℝ} (hα : 0 ≤ α) {x_star : H}
    (hx_star : ∀ x ∈ activeSubspace φ, ℰ x_star ≤ ℰ x) {ℱ : Filtration ℕ mΩ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X₀ : Fin N → Ω → H} {ζ : ℕ → Fin M → Ω → ℝ}
    (hX₀_meas : ∀ i, StronglyMeasurable[ℱ 0] (X₀ i)) (hX₀_mem : ∀ i ω, X₀ i ω ∈ activeSubspace φ)
    (hζ_meas : ∀ n k, StronglyMeasurable[ℱ (n + 1)] (ζ n k)) (n : ℕ) (i : Fin N) :
    Integrable (fun ω ↦ Real.exp (-α * ℰ (cboTrajectory lam σ h β φ ℰ α X₀ ζ n i ω))) μ := by
  have hadp := stronglyAdapted_cboTrajectory lam σ h β φ hℰ α hX₀_meas hζ_meas
  have hc : Continuous fun x : H ↦ Real.exp (-α * ℰ x) :=
    Real.continuous_exp.comp (continuous_const.mul hℰ)
  refine Integrable.of_bound
    ((hc.comp_stronglyMeasurable (hadp i n)).mono (ℱ.le n)).aestronglyMeasurable
    (Real.exp (-α * ℰ x_star)) (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_exp.2 (by
    nlinarith [hx_star _ (cboTrajectory_mem_activeSubspace lam σ h β φ ℰ α X₀ ζ hX₀_mem n i ω)])

/-- Conditional one-step lower bound on the empirical exponentiated energy
(`\label{eq:conditional_energy_step}`, `main.tex` lines 820–825). -/
theorem condExp_exp_energy_step_ge {M N : ℕ} [NeZero N] {C_E L_E : ℝ} (lam σ : ℝ) {h : ℝ}
    (hh : 0 ≤ h) {β : Fin M → ℝ} (hβ : ∀ k, 0 ≤ β k) {φ : Fin M → H} (hφ : Orthonormal ℝ φ)
    {ℰ : H → ℝ} {grad : H → H} (hd : ∀ x : H, HasFDerivAt ℰ (innerSL ℝ (grad x)) x)
    (hosl : IsOneSidedLipschitzGrad C_E grad) (hub : HasQuadUpperBound L_E ℰ grad)
    {x_star : H} (hx_star : ∀ x ∈ activeSubspace φ, ℰ x_star ≤ ℰ x) {α : ℝ} (hα : 0 ≤ α)
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ] {X₀ : Fin N → Ω → H}
    {ζ : ℕ → Fin M → Ω → ℝ} (hX₀_meas : ∀ i, StronglyMeasurable[ℱ 0] (X₀ i))
    (hX₀_L2 : ∀ i, MemLp (X₀ i) 2 μ) (hX₀_mem : ∀ i ω, X₀ i ω ∈ activeSubspace φ)
    (hζ_meas : ∀ n k, StronglyMeasurable[ℱ (n + 1)] (ζ n k))
    (hζ_law : ∀ n k, HasLaw (ζ n k) (gaussianReal 0 1) μ)
    (hζ_indep : ∀ n, Indep (MeasurableSpace.comap (fun ω k ↦ ζ n k ω) inferInstance) (ℱ n) μ)
    (n : ℕ) :
    (fun ω ↦ (α / (N : ℝ)) * ∑ i : Fin N,
        Real.exp (-α * ℰ (cboTrajectory lam σ h β φ ℰ α X₀ ζ n i ω)) *
          (driftParam lam h *
            ⟪grad (cboTrajectory lam σ h β φ ℰ α X₀ ζ n i ω),
              cboTrajectory lam σ h β φ ℰ α X₀ ζ n i ω -
                consensusPoint ℰ α (fun j ↦ cboTrajectory lam σ h β φ ℰ α X₀ ζ n j ω)⟫_ℝ -
            (L_E / 2) * (driftParam lam h ^ 2 + noiseVarParam σ h β) *
              ‖cboTrajectory lam σ h β φ ℰ α X₀ ζ n i ω -
                consensusPoint ℰ α (fun j ↦ cboTrajectory lam σ h β φ ℰ α X₀ ζ n j ω)‖ ^ 2))
      ≤ᵐ[μ]
    fun ω ↦ (1 / (N : ℝ)) * ∑ i : Fin N,
        μ[fun ω' ↦ Real.exp (-α * ℰ (cboTrajectory lam σ h β φ ℰ α X₀ ζ (n + 1) i ω')) | ℱ n] ω -
      (1 / (N : ℝ)) * ∑ i : Fin N,
        Real.exp (-α * ℰ (cboTrajectory lam σ h β φ ℰ α X₀ ζ n i ω)) := by
  have hℰ : Continuous ℰ := (contDiff_one_of_osl_of_quadUpperBound hd hosl hub).continuous
  have hg_cont : Continuous grad := continuous_grad_of_osl_of_quadUpperBound hd hosl hub
  have hc_exp : Continuous fun x : H ↦ Real.exp (-α * ℰ x) :=
    Real.continuous_exp.comp (continuous_const.mul hℰ)
  have hadp := stronglyAdapted_cboTrajectory lam σ h β φ hℰ α hX₀_meas hζ_meas
  have htraj := memLp_cboTrajectory lam σ h β φ hℰ α hX₀_meas hX₀_L2 hζ_meas hζ_law hζ_indep
  set Xn := cboTrajectory lam σ h β φ ℰ α X₀ ζ n
  set Xn1 := cboTrajectory lam σ h β φ ℰ α X₀ ζ (n + 1)
  set mn : Ω → H := fun ω ↦ consensusPoint ℰ α (fun j ↦ Xn j ω)
  set γ : ℝ := driftParam lam h; set Wmax : ℝ := Real.exp (-α * ℰ x_star)
  have hmn_sm := stronglyMeasurable_consensusPoint_trajectory lam σ h β φ hℰ α hX₀_meas hζ_meas n
  have hmn_L2 : MemLp mn 2 μ := memLp_consensusPoint_of_memLp hℰ α
    (fun j ↦ ((hadp j n).mono (ℱ.le n)).aestronglyMeasurable) (htraj n)
  let w : Fin N → Ω → ℝ := fun i ω ↦ Real.exp (-α * ℰ (Xn i ω))
  let d : Fin N → Ω → H := fun i ω ↦
    noiseIncrement σ h β φ ℰ α (fun j ↦ Xn j ω) (fun k ↦ ζ n k ω) i
  let rhsTerm : Fin N → Ω → ℝ := fun i ω ↦
    -w i ω * (⟪grad (Xn i ω), Xn1 i ω - Xn i ω⟫_ℝ + (L_E / 2) * ‖Xn1 i ω - Xn i ω‖ ^ 2)
  let condTerm : Fin N → Ω → ℝ := fun i ω ↦ w i ω * (γ * ⟪grad (Xn i ω), Xn i ω - mn ω⟫_ℝ -
    (L_E / 2) * (γ ^ 2 + noiseVarParam σ h β) * ‖Xn i ω - mn ω‖ ^ 2)
  have hw_sm : ∀ i, StronglyMeasurable[ℱ n] (w i) := fun i ↦
    hc_exp.comp_stronglyMeasurable (hadp i n)
  have hw_bdd : ∀ i ω, |w i ω| ≤ Wmax := fun i ω ↦ by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.2 (by
      nlinarith [hx_star _ (cboTrajectory_mem_activeSubspace lam σ h β φ ℰ α X₀ ζ hX₀_mem n i ω)])
  have hterm_step : ∀ i : Fin N, Integrable (rhsTerm i) μ ∧
      μ[rhsTerm i | ℱ n] =ᵐ[μ] condTerm i := fun i ↦ by
    have hd_md := isMartingaleDifference_noiseIncrement' lam σ h β φ hℰ α hX₀_meas hX₀_L2
      hζ_meas hζ_law hζ_indep i
    have hd_L2 := memLp_noiseIncrement lam σ h β φ hℰ α hX₀_meas hX₀_L2
      hζ_meas hζ_law hζ_indep n i
    have hu_sm : StronglyMeasurable[ℱ n] (fun ω ↦ Xn i ω - mn ω) := (hadp i n).sub hmn_sm
    have hu_L2 : MemLp (fun ω ↦ Xn i ω - mn ω) 2 μ := (htraj n i).sub hmn_L2
    have hg_sm : StronglyMeasurable[ℱ n] (fun ω ↦ grad (Xn i ω)) :=
      hg_cont.comp_stronglyMeasurable (hadp i n)
    have hg_L2 := memLp_grad_of_osl_of_quadUpperBound hd hosl hub (htraj n i)
    let Bdet : Ω → ℝ := fun ω ↦
      w i ω * (γ * ⟪grad (Xn i ω), Xn i ω - mn ω⟫_ℝ - (L_E / 2) * γ ^ 2 * ‖Xn i ω - mn ω‖ ^ 2)
    let U : Ω → H := fun ω ↦ (-w i ω) • grad (Xn i ω) + (L_E * γ * w i ω) • (Xn i ω - mn ω)
    let Bmart : Ω → ℝ := fun ω ↦ ⟪U ω, d i ω⟫_ℝ
    let Bvar : Ω → ℝ := fun ω ↦ (-(L_E / 2) * w i ω) * ‖d i ω‖ ^ 2
    have hdecomp : rhsTerm i = (Bdet + Bmart) + Bvar := by
      ext ω
      have hdiff : Xn1 i ω - Xn i ω = d i ω - γ • (Xn i ω - mn ω) := by
        dsimp only [Xn1, Xn, mn, γ, d]
        rw [driftParam_def, cboTrajectory_succ, cboStep_sub_self]; abel
      simp only [rhsTerm, Bdet, Bmart, U, Bvar, Pi.add_apply]
      rw [hdiff, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_sub_right,
        real_inner_smul_right, real_inner_smul_right, inner_add_left, real_inner_smul_left,
        real_inner_smul_left]
      simp_rw [real_inner_comm (d i ω)]; ring
    have hBdet_sm : StronglyMeasurable[ℱ n] Bdet :=
      (hw_sm i).mul (((hg_sm.inner hu_sm).const_mul γ).sub
        ((hu_sm.norm.pow 2).const_mul ((L_E / 2) * γ ^ 2)))
    have hBdet_int : Integrable Bdet μ :=
      (((integrable_inner_of_memLp_two hg_L2 hu_L2).const_mul γ).sub
        (hu_L2.norm.integrable_sq.const_mul ((L_E / 2) * γ ^ 2))).bdd_mul
        ((hw_sm i).mono (ℱ.le n)).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hw_bdd i ω)
    have hU_sm : StronglyMeasurable[ℱ n] U :=
      ((hw_sm i).neg.smul hg_sm).add (((hw_sm i).const_mul (L_E * γ)).smul hu_sm)
    have hU_L2 : MemLp U 2 μ :=
      (memLp_bdd_smul_two ((hw_sm i).neg.mono (ℱ.le n)).aestronglyMeasurable
        (fun ω ↦ by simp only [Pi.neg_apply, abs_neg]; exact hw_bdd i ω) hg_L2).add
      (memLp_bdd_smul_two (((hw_sm i).const_mul (L_E * γ)).mono (ℱ.le n)).aestronglyMeasurable
        (fun ω ↦ by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hw_bdd i ω) (abs_nonneg _))
        hu_L2)
    have hBmart_int : Integrable Bmart μ := hd_md.integrable_inner_left hU_L2 hd_L2
    have hd_sq_int : Integrable (fun ω ↦ ‖d i ω‖ ^ 2) μ := hd_L2.norm.integrable_sq
    have hBvar_int : Integrable Bvar μ := hd_sq_int.bdd_mul
      (((hw_sm i).const_mul (-(L_E / 2))).mono (ℱ.le n)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (hw_bdd i ω) (abs_nonneg _))
    refine ⟨hdecomp ▸ (hBdet_int.add hBmart_int).add hBvar_int, ?_⟩
    rw [hdecomp]
    have hc1 := condExp_add (hBdet_int.add hBmart_int) hBvar_int (ℱ n)
    have hc2 := condExp_add hBdet_int hBmart_int (ℱ n)
    have hc_det : μ[Bdet | ℱ n] = Bdet :=
      condExp_of_stronglyMeasurable (ℱ.le n) hBdet_sm hBdet_int
    have hc_mart := hd_md.condExp_inner_left_ae_eq_zero hU_sm hU_L2 hd_L2
    have hc_var_pull := condExp_mul_of_stronglyMeasurable_left
      ((hw_sm i).const_mul (-(L_E / 2))) hBvar_int hd_sq_int
    have hc_var_val := condExp_norm_sq_noiseIncrement_ae_eq lam σ hh hβ hφ hℰ α hX₀_meas
      hX₀_L2 hζ_meas hζ_law hζ_indep n i
    filter_upwards [hc1, hc2, hc_mart, hc_var_pull, hc_var_val] with ω h1 h2 hm hp hv
    simp only [Pi.add_apply, Pi.mul_apply, Pi.zero_apply] at h1 h2 hm hp ⊢
    rw [h1, h2, hc_det, hm, add_zero,
      show Bvar = (fun x ↦ -(L_E / 2) * w i x) * fun ω' ↦ ‖d i ω'‖ ^ 2 from rfl, hp, hv]
    simp only [Bdet, condTerm, noiseVarParam_def]; ring
  let S1 : Ω → ℝ := fun ω ↦ ∑ i : Fin N, Real.exp (-α * ℰ (Xn1 i ω))
  let S0 : Ω → ℝ := fun ω ↦ ∑ i : Fin N, w i ω
  let Srhs : Ω → ℝ := fun ω ↦ ∑ i : Fin N, rhsTerm i ω
  let lhsDiff : Ω → ℝ := (1 / (N : ℝ)) • S1 - (1 / (N : ℝ)) • S0
  let rhsSum : Ω → ℝ := (α / (N : ℝ)) • Srhs
  have hw_int : ∀ i, Integrable (w i) μ := fun i ↦
    integrable_exp_trajectory lam σ h β φ hℰ hα hx_star hX₀_meas hX₀_mem hζ_meas n i
  have hw1_int : ∀ i, Integrable (fun ω ↦ Real.exp (-α * ℰ (Xn1 i ω))) μ := fun i ↦
    integrable_exp_trajectory lam σ h β φ hℰ hα hx_star hX₀_meas hX₀_mem hζ_meas (n + 1) i
  have hS1_int : Integrable S1 μ := integrable_finsetSum Finset.univ fun i _ ↦ hw1_int i
  have hS0_int : Integrable S0 μ := integrable_finsetSum Finset.univ fun i _ ↦ hw_int i
  have hSrhs_int : Integrable Srhs μ :=
    integrable_finsetSum Finset.univ fun i _ ↦ (hterm_step i).1
  have hmono : μ[rhsSum | ℱ n] ≤ᵐ[μ] μ[lhsDiff | ℱ n] :=
    condExp_mono (hSrhs_int.smul (α / (N : ℝ)))
      ((hS1_int.smul (1 / (N : ℝ))).sub (hS0_int.smul (1 / (N : ℝ))))
      (Eventually.of_forall fun ω ↦ by
        have hq := exp_energy_diff_ge_quadUpperBound hub hα (fun j ↦ Xn j ω) (fun j ↦ Xn1 j ω)
        have hrew : rhsSum ω = -(α / (N : ℝ)) * ∑ i : Fin N, Real.exp (-α * ℰ (Xn i ω)) *
            (⟪grad (Xn i ω), Xn1 i ω - Xn i ω⟫_ℝ + (L_E / 2) * ‖Xn1 i ω - Xn i ω‖ ^ 2) := by
          simp only [rhsSum, Srhs, rhsTerm, w, Pi.smul_apply, smul_eq_mul, neg_mul,
            Finset.sum_neg_distrib]
          ring
        simpa only [lhsDiff, S1, S0, w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← hrew]
          using hq)
  have hS0_sm : StronglyMeasurable[ℱ n] S0 :=
    (show (∑ i : Fin N, w i) = S0 by ext ω; simp [S0]) ▸
      Finset.stronglyMeasurable_sum Finset.univ fun i _ ↦ hw_sm i
  have hlhs_cond : μ[lhsDiff | ℱ n] =ᵐ[μ] fun ω ↦
      (1 / (N : ℝ)) * ∑ i : Fin N, μ[fun ω' ↦ Real.exp (-α * ℰ (Xn1 i ω')) | ℱ n] ω -
        (1 / (N : ℝ)) * ∑ i : Fin N, w i ω := by
    have hc_sub := condExp_sub (hS1_int.smul (1 / (N : ℝ))) (hS0_int.smul (1 / (N : ℝ))) (ℱ n)
    have hc_mul1 := condExp_smul (μ := μ) (1 / (N : ℝ)) S1 (ℱ n)
    have hc_S1 := condExp_finsetSum (m := ℱ n) Finset.univ fun i _ ↦ hw1_int i
    have hc_S0 : μ[(1 / (N : ℝ)) • S0 | ℱ n] = (1 / (N : ℝ)) • S0 :=
      condExp_of_stronglyMeasurable (ℱ.le n)
        (hS0_sm.const_smul (1 / (N : ℝ)) : StronglyMeasurable[ℱ n] ((1 / (N : ℝ)) • S0))
        (hS0_int.smul (1 / (N : ℝ)))
    filter_upwards [hc_sub, hc_mul1, hc_S1] with ω hsub hm1 hsum1
    change μ[(1 / (N : ℝ)) • S1 - (1 / (N : ℝ)) • S0 | ℱ n] ω = _
    rw [Pi.sub_apply] at hsub; rw [hsub, hc_S0, hm1]
    simp only [S1, S0, Pi.smul_apply, smul_eq_mul, hsum1]
  have hrhs_cond : μ[rhsSum | ℱ n] =ᵐ[μ] fun ω ↦ (α / (N : ℝ)) * ∑ i : Fin N, condTerm i ω := by
    have hc_mul := condExp_smul (μ := μ) (α / (N : ℝ)) Srhs (ℱ n)
    have hc_sum := condExp_finsetSum (m := ℱ n) Finset.univ fun i _ ↦ (hterm_step i).1
    filter_upwards [hc_mul, hc_sum, ae_all_iff.2 fun i ↦ (hterm_step i).2] with ω hmul hsum hall
    change μ[(α / (N : ℝ)) • Srhs | ℱ n] ω = _
    rw [hmul]; simp only [Srhs, Pi.smul_apply, smul_eq_mul, hsum]
    exact congrArg ((α / (N : ℝ)) * ·) (Finset.sum_congr rfl fun i _ ↦ hall i)
  filter_upwards [hrhs_cond, hmono, hlhs_cond] with ω hr hm hl
  exact hr.symm.le.trans (hm.trans hl.le)

/-- One-step unconditional lower bound on the expected empirical exponentiated energy in terms of
`swarmVariance` (`main.tex` lines 834–844). -/
theorem integral_exp_energy_succ_sub_ge {M N : ℕ} [NeZero N] {C_E L_E lam σ h : ℝ}
    (hC_E : 0 ≤ C_E) (hL_E : 0 ≤ L_E) (hh : 0 ≤ h) {β : Fin M → ℝ} (hβ : ∀ k, 0 ≤ β k)
    (hcontr : (1 - driftParam lam h) ^ 2 + noiseVarParam σ h β < 1)
    {φ : Fin M → H} (hφ : Orthonormal ℝ φ) {ℰ : H → ℝ} {grad : H → H}
    (hd : ∀ x : H, HasFDerivAt ℰ (innerSL ℝ (grad x)) x)
    (hosl : IsOneSidedLipschitzGrad C_E grad) (hub : HasQuadUpperBound L_E ℰ grad)
    {x_star : H} (hx_star : ∀ x ∈ activeSubspace φ, ℰ x_star ≤ ℰ x) {α : ℝ} (hα : 0 ≤ α)
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ] {X₀ : Fin N → Ω → H}
    {ζ : ℕ → Fin M → Ω → ℝ} (hX₀_meas : ∀ i, StronglyMeasurable[ℱ 0] (X₀ i))
    (hX₀_L2 : ∀ i, MemLp (X₀ i) 2 μ) (hX₀_mem : ∀ i ω, X₀ i ω ∈ activeSubspace φ)
    (hζ_meas : ∀ n k, StronglyMeasurable[ℱ (n + 1)] (ζ n k))
    (hζ_law : ∀ n k, HasLaw (ζ n k) (gaussianReal 0 1) μ)
    (hζ_indep : ∀ n, Indep (MeasurableSpace.comap (fun ω k ↦ ζ n k ω) inferInstance) (ℱ n) μ)
    (n : ℕ) :
    -α * (driftParam lam h * C_E + (L_E / 2) * (driftParam lam h ^ 2 + noiseVarParam σ h β)) *
      Real.exp (-α * ℰ x_star) * swarmVariance ℰ α (cboTrajectory lam σ h β φ ℰ α X₀ ζ n) μ ≤
    (1 / (N : ℝ)) * ∑ i : Fin N,
        ∫ ω, Real.exp (-α * ℰ (cboTrajectory lam σ h β φ ℰ α X₀ ζ (n + 1) i ω)) ∂μ -
      (1 / (N : ℝ)) * ∑ i : Fin N,
        ∫ ω, Real.exp (-α * ℰ (cboTrajectory lam σ h β φ ℰ α X₀ ζ n i ω)) ∂μ := by
  have hℰ : Continuous ℰ := (contDiff_one_of_osl_of_quadUpperBound hd hosl hub).continuous
  have hadp := stronglyAdapted_cboTrajectory lam σ h β φ hℰ α hX₀_meas hζ_meas
  have htraj := memLp_cboTrajectory lam σ h β φ hℰ α hX₀_meas hX₀_L2 hζ_meas hζ_law hζ_indep
  have hγ_pos : 0 < driftParam lam h := driftParam_pos_of_contraction hh hβ hcontr
  have hζ_nn : 0 ≤ noiseVarParam σ h β := noiseVarParam_nonneg σ hh hβ
  set Xn := cboTrajectory lam σ h β φ ℰ α X₀ ζ n
  set Xn1 := cboTrajectory lam σ h β φ ℰ α X₀ ζ (n + 1)
  set mn : Ω → H := fun ω ↦ consensusPoint ℰ α (fun j ↦ Xn j ω)
  set coeff : ℝ := driftParam lam h * C_E +
    (L_E / 2) * (driftParam lam h ^ 2 + noiseVarParam σ h β)
  have hcoeff_nn : 0 ≤ coeff := by dsimp only [coeff]; positivity
  have hcond_step := condExp_exp_energy_step_ge lam σ hh hβ hφ hd hosl hub hx_star hα hX₀_meas
    hX₀_L2 hX₀_mem hζ_meas hζ_law hζ_indep n
  have hae_lower : (fun ω ↦ -α * coeff * Real.exp (-α * ℰ x_star) *
      ((1 / (N : ℝ)) * ∑ i : Fin N, ‖Xn i ω - mn ω‖ ^ 2)) ≤ᵐ[μ]
      fun ω ↦ (1 / (N : ℝ)) * ∑ i : Fin N,
          μ[fun ω' ↦ Real.exp (-α * ℰ (Xn1 i ω')) | ℱ n] ω -
        (1 / (N : ℝ)) * ∑ i : Fin N, Real.exp (-α * ℰ (Xn i ω)) := by
    filter_upwards [hcond_step] with ω hω
    refine le_trans ?_ hω
    have hvan := sum_exp_inner_grad_consensusPoint_eq_zero ℰ grad α (fun j ↦ Xn j ω)
    have hsplit : ∑ i : Fin N, Real.exp (-α * ℰ (Xn i ω)) *
        (driftParam lam h * ⟪grad (Xn i ω), Xn i ω - mn ω⟫_ℝ -
          (L_E / 2) * (driftParam lam h ^ 2 + noiseVarParam σ h β) * ‖Xn i ω - mn ω‖ ^ 2) =
        ∑ i : Fin N, Real.exp (-α * ℰ (Xn i ω)) *
          (driftParam lam h * ⟪grad (Xn i ω) - grad (mn ω), Xn i ω - mn ω⟫_ℝ -
            (L_E / 2) * (driftParam lam h ^ 2 + noiseVarParam σ h β) * ‖Xn i ω - mn ω‖ ^ 2) := by
      rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
      have hdiff : ∀ i : Fin N, Real.exp (-α * ℰ (Xn i ω)) *
          (driftParam lam h * ⟪grad (Xn i ω), Xn i ω - mn ω⟫_ℝ -
            (L_E / 2) * (driftParam lam h ^ 2 + noiseVarParam σ h β) * ‖Xn i ω - mn ω‖ ^ 2) -
          Real.exp (-α * ℰ (Xn i ω)) *
          (driftParam lam h * ⟪grad (Xn i ω) - grad (mn ω), Xn i ω - mn ω⟫_ℝ -
            (L_E / 2) * (driftParam lam h ^ 2 + noiseVarParam σ h β) * ‖Xn i ω - mn ω‖ ^ 2) =
          driftParam lam h *
            (Real.exp (-α * ℰ (Xn i ω)) * ⟪grad (mn ω), Xn i ω - mn ω⟫_ℝ) := fun i ↦ by
        rw [inner_sub_left]; ring
      simp_rw [hdiff, ← Finset.mul_sum]; rw [hvan, mul_zero]
    rw [hsplit]
    have hsum_ge : ∑ i : Fin N, (-coeff * Real.exp (-α * ℰ x_star) * ‖Xn i ω - mn ω‖ ^ 2) ≤
        ∑ i : Fin N, Real.exp (-α * ℰ (Xn i ω)) *
          (driftParam lam h * ⟪grad (Xn i ω) - grad (mn ω), Xn i ω - mn ω⟫_ℝ -
            (L_E / 2) * (driftParam lam h ^ 2 + noiseVarParam σ h β) * ‖Xn i ω - mn ω‖ ^ 2) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hosl_i := mul_le_mul_of_nonneg_left
        (isOneSidedLipschitzGrad_iff.1 hosl (Xn i ω) (mn ω)) hγ_pos.le
      have hstep1 : -coeff * ‖Xn i ω - mn ω‖ ^ 2 ≤
          driftParam lam h * ⟪grad (Xn i ω) - grad (mn ω), Xn i ω - mn ω⟫_ℝ -
            (L_E / 2) * (driftParam lam h ^ 2 + noiseVarParam σ h β) * ‖Xn i ω - mn ω‖ ^ 2 := by
        dsimp only [coeff]; linarith
      have hexp_le : Real.exp (-α * ℰ (Xn i ω)) ≤ Real.exp (-α * ℰ x_star) :=
        Real.exp_le_exp.2 (by
          nlinarith [hx_star _
            (cboTrajectory_mem_activeSubspace lam σ h β φ ℰ α X₀ ζ hX₀_mem n i ω)])
      have hmul2 : -coeff * Real.exp (-α * ℰ x_star) * ‖Xn i ω - mn ω‖ ^ 2 ≤
          Real.exp (-α * ℰ (Xn i ω)) * (-coeff * ‖Xn i ω - mn ω‖ ^ 2) := by
        nlinarith [mul_nonneg hcoeff_nn (sq_nonneg ‖Xn i ω - mn ω‖)]
      exact hmul2.trans (mul_le_mul_of_nonneg_left hstep1 (Real.exp_pos _).le)
    have hscaled := mul_le_mul_of_nonneg_left hsum_ge (div_nonneg hα (Nat.cast_nonneg N))
    have hrewL : (α / (N : ℝ)) *
        ∑ i : Fin N, (-coeff * Real.exp (-α * ℰ x_star) * ‖Xn i ω - mn ω‖ ^ 2) =
        -α * coeff * Real.exp (-α * ℰ x_star) *
          ((1 / (N : ℝ)) * ∑ i : Fin N, ‖Xn i ω - mn ω‖ ^ 2) := by
      simp_rw [← Finset.mul_sum]; ring
    rwa [hrewL] at hscaled
  have hmn_L2 : MemLp mn 2 μ := memLp_consensusPoint_of_memLp hℰ α
    (fun j ↦ ((hadp j n).mono (ℱ.le n)).aestronglyMeasurable) (htraj n)
  have hsq_int : ∀ i, Integrable (fun ω ↦ ‖Xn i ω - mn ω‖ ^ 2) μ := fun i ↦
    ((htraj n i).sub hmn_L2).norm.integrable_sq
  have hw_int : ∀ i, Integrable (fun ω ↦ Real.exp (-α * ℰ (Xn i ω))) μ := fun i ↦
    integrable_exp_trajectory lam σ h β φ hℰ hα hx_star hX₀_meas hX₀_mem hζ_meas n i
  have hint_le := integral_mono_ae
    (((integrable_finsetSum Finset.univ fun i _ ↦ hsq_int i).const_mul (1 / (N : ℝ))).const_mul _)
    (((integrable_finsetSum Finset.univ fun _ _ ↦ integrable_condExp).const_mul
      (1 / (N : ℝ))).sub
      ((integrable_finsetSum Finset.univ fun i _ ↦ hw_int i).const_mul (1 / (N : ℝ))))
    hae_lower
  simp only [Pi.sub_apply] at hint_le
  rw [integral_const_mul, integral_const_mul,
    integral_finsetSum Finset.univ fun i _ ↦ hsq_int i, ← swarmVariance_def,
    integral_sub
      ((integrable_finsetSum Finset.univ fun _ _ ↦ integrable_condExp).const_mul (1 / (N : ℝ)))
      ((integrable_finsetSum Finset.univ fun i _ ↦ hw_int i).const_mul (1 / (N : ℝ))),
    integral_const_mul, integral_const_mul,
    integral_finsetSum Finset.univ fun _ _ ↦ integrable_condExp,
    integral_finsetSum Finset.univ fun i _ ↦ hw_int i] at hint_le
  simpa only [integral_condExp (ℱ.le n)] using hint_le

/-- Theorem 4.3 (`\label{thm:discrete_error}`, `\label{eq:initial_condition_B}`): under
Assumption 4.1-(1), `(1 - γ)² + ζ² < 1`, `IdentDistrib (X₀ i) X_in μ μ`, and
`\eqref{eq:initial_condition_B}`, any a.s. active-subspace consensus limit `X_inf` satisfies
`0 ≤ essInf (ℰ ∘ X_inf) - ℰ x_star ≤ -log ε / α - (1 / α) log E[exp(-α (ℰ(X_in) - ℰ x_star))]`. -/
theorem discrete_error_estimate {M N : ℕ} [NeZero N] {C_E L_E lam σ h : ℝ}
    (hC_E : 0 ≤ C_E) (hL_E : 0 ≤ L_E) (hh : 0 ≤ h) {β : Fin M → ℝ} (hβ : ∀ k, 0 ≤ β k)
    (hcontr : (1 - driftParam lam h) ^ 2 + noiseVarParam σ h β < 1)
    {φ : Fin M → H} (hφ : Orthonormal ℝ φ) {ℰ : H → ℝ} {grad : H → H}
    (hd : ∀ x : H, HasFDerivAt ℰ (innerSL ℝ (grad x)) x)
    (hosl : IsOneSidedLipschitzGrad C_E grad) (hub : HasQuadUpperBound L_E ℰ grad)
    {x_star : H} (hx_star : ∀ x ∈ activeSubspace φ, ℰ x_star ≤ ℰ x) {ε α : ℝ} (hε₀ : 0 < ε)
    (hα : 0 < α) {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X₀ : Fin N → Ω → H} {X_in : Ω → H} {ζ : ℕ → Fin M → Ω → ℝ}
    (hX₀_meas : ∀ i, StronglyMeasurable[ℱ 0] (X₀ i)) (hX₀_L2 : ∀ i, MemLp (X₀ i) 2 μ)
    (hX₀_mem : ∀ i ω, X₀ i ω ∈ activeSubspace φ) (hX₀_id : ∀ i, IdentDistrib (X₀ i) X_in μ μ)
    (hζ_meas : ∀ n k, StronglyMeasurable[ℱ (n + 1)] (ζ n k))
    (hζ_law : ∀ n k, HasLaw (ζ n k) (gaussianReal 0 1) μ)
    (hζ_indep : ∀ n, Indep (MeasurableSpace.comap (fun ω k ↦ ζ n k ω) inferInstance) (ℱ n) μ)
    (hinit : (((2 * driftParam lam h * C_E + L_E * (driftParam lam h ^ 2 + noiseVarParam σ h β)) *
        α * Real.exp (-α * ℰ x_star)) /
      (2 * (1 - ((1 - driftParam lam h) ^ 2 + noiseVarParam σ h β)))) *
      ((N : ℝ) * pairDiameter X₀ μ) ≤ (1 - ε) * ∫ ω, Real.exp (-α * ℰ (X_in ω)) ∂μ)
    {X_inf : Ω → H} (hX_inf_mem : ∀ᵐ ω ∂μ, X_inf ω ∈ activeSubspace φ)
    (hX_inf_lim : ∀ i : Fin N, ∀ᵐ ω ∂μ,
      Tendsto (fun n ↦ cboTrajectory lam σ h β φ ℰ α X₀ ζ n i ω) atTop (𝓝 (X_inf ω))) :
    0 ≤ essInf (fun ω ↦ ℰ (X_inf ω)) μ - ℰ x_star ∧
      essInf (fun ω ↦ ℰ (X_inf ω)) μ - ℰ x_star ≤
        -Real.log ε / α -
          (1 / α) * Real.log (∫ ω, Real.exp (-α * (ℰ (X_in ω) - ℰ x_star)) ∂μ) := by
  have hℰ : Continuous ℰ := (contDiff_one_of_osl_of_quadUpperBound hd hosl hub).continuous
  have hc_exp : Continuous fun x : H ↦ Real.exp (-α * ℰ x) :=
    Real.continuous_exp.comp (continuous_const.mul hℰ)
  have hadp := stronglyAdapted_cboTrajectory lam σ h β φ hℰ α hX₀_meas hζ_meas
  set r : ℝ := (1 - driftParam lam h) ^ 2 + noiseVarParam σ h β
  have hr_eq : r = 1 - h * consensusRate lam σ h β :=
    one_sub_driftParam_sq_add_noiseVarParam lam σ h β
  have hr₀ : 0 ≤ r := hr_eq ▸ one_sub_mul_consensusRate_nonneg lam σ hh hβ
  have hr₁ : r < 1 := hcontr
  set K : ℝ := α * (driftParam lam h * C_E +
      (L_E / 2) * (driftParam lam h ^ 2 + noiseVarParam σ h β)) * Real.exp (-α * ℰ x_star)
  have hγ_pos : 0 < driftParam lam h := driftParam_pos_of_contraction hh hβ hcontr
  have hζ_nn : 0 ≤ noiseVarParam σ h β := noiseVarParam_nonneg σ hh hβ
  have hK_nn : 0 ≤ K := by dsimp only [K]; positivity
  let A : ℕ → ℝ := fun n ↦ (1 / (N : ℝ)) *
    ∑ i : Fin N, ∫ ω, Real.exp (-α * ℰ (cboTrajectory lam σ h β φ ℰ α X₀ ζ n i ω)) ∂μ
  let V : ℕ → ℝ := fun n ↦ swarmVariance ℰ α (cboTrajectory lam σ h β φ ℰ α X₀ ζ n) μ
  have hstep : ∀ n : ℕ, -K * V n ≤ A (n + 1) - A n := fun n ↦ by
    simpa only [K, A, V, neg_mul] using integral_exp_energy_succ_sub_ge hC_E hL_E hh hβ hcontr
      hφ hd hosl hub hx_star hα.le hX₀_meas hX₀_L2 hX₀_mem hζ_meas hζ_law hζ_indep n
  have htel : ∀ n : ℕ, A 0 - K * ∑ p ∈ Finset.range n, V p ≤ A n := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, mul_add]; linarith [hstep n]
  have hV_sum_le : ∀ n : ℕ, ∑ p ∈ Finset.range n, V p ≤
      ((N : ℝ) * pairDiameter X₀ μ) / (1 - r) := fun n ↦ by
    have hVp : ∀ p ∈ Finset.range n, V p ≤ ((N : ℝ) * pairDiameter X₀ μ) * r ^ p := fun p _ ↦ by
      have hv := variance_decay lam σ hh hβ hφ hℰ α hX₀_meas hX₀_L2 hζ_meas hζ_law hζ_indep p
      rw [← hr_eq] at hv; linarith
    have hgeom : ∑ p ∈ Finset.range n, r ^ p ≤ 1 / (1 - r) :=
      ((summable_geometric_of_lt_one hr₀ hr₁).sum_le_tsum (Finset.range n)
        fun p _ ↦ pow_nonneg hr₀ p).trans_eq (by rw [tsum_geometric_of_lt_one hr₀ hr₁, one_div])
    refine (Finset.sum_le_sum hVp).trans ?_
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left hgeom
      (mul_nonneg (Nat.cast_nonneg N) (pairDiameter_nonneg X₀ μ))).trans_eq (by ring)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have hA0 : A 0 = ∫ ω, Real.exp (-α * ℰ (X_in ω)) ∂μ := by
    have hi : ∀ i : Fin N, ∫ ω, Real.exp (-α * ℰ (X₀ i ω)) ∂μ =
        ∫ ω, Real.exp (-α * ℰ (X_in ω)) ∂μ := fun i ↦
      ((hX₀_id i).comp hc_exp.measurable).integral_eq
    simp only [A, cboTrajectory_zero, hi, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]; field_simp [hN_pos.ne']
  have hAn_ge : ∀ n : ℕ, ε * ∫ ω, Real.exp (-α * ℰ (X_in ω)) ∂μ ≤ A n := fun n ↦ by
    have h1 := htel n
    have h2 := mul_le_mul_of_nonneg_left (hV_sum_le n) hK_nn
    have hK_eq : K * (((N : ℝ) * pairDiameter X₀ μ) / (1 - r)) =
        (((2 * driftParam lam h * C_E + L_E * (driftParam lam h ^ 2 + noiseVarParam σ h β)) *
            α * Real.exp (-α * ℰ x_star)) / (2 * (1 - r))) * ((N : ℝ) * pairDiameter X₀ μ) := by
      dsimp only [K]; field_simp [sub_ne_zero.2 hr₁.ne']
    rw [hA0] at h1; rw [hK_eq] at h2; linarith [hinit]
  let i0 : Fin N := ⟨0, NeZero.pos N⟩
  have hX_inf_aemeas : AEMeasurable X_inf μ :=
    (aestronglyMeasurable_of_tendsto_ae atTop
      (fun n ↦ ((hadp i0 n).mono (ℱ.le n)).aestronglyMeasurable) (hX_inf_lim i0)).aemeasurable
  have hA_lim : Tendsto A atTop (𝓝 (∫ ω, Real.exp (-α * ℰ (X_inf ω)) ∂μ)) := by
    have hi_lim : ∀ i : Fin N, Tendsto
        (fun n ↦ ∫ ω, Real.exp (-α * ℰ (cboTrajectory lam σ h β φ ℰ α X₀ ζ n i ω)) ∂μ)
        atTop (𝓝 (∫ ω, Real.exp (-α * ℰ (X_inf ω)) ∂μ)) := fun i ↦ by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ Real.exp (-α * ℰ x_star))
        (fun n ↦ ((hc_exp.comp_stronglyMeasurable (hadp i n)).mono (ℱ.le n)).aestronglyMeasurable)
        (integrable_const _) (fun n ↦ Eventually.of_forall fun ω ↦ ?_) ?_
      · rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.2 (by
          nlinarith [hx_star _
            (cboTrajectory_mem_activeSubspace lam σ h β φ ℰ α X₀ ζ hX₀_mem n i ω)])
      · filter_upwards [hX_inf_lim i] with ω hω using hc_exp.continuousAt.tendsto.comp hω
    have hsum_lim := tendsto_sum_finset Finset.univ fun i _ ↦ hi_lim i
    have hconst : (1 / (N : ℝ)) * ∑ _i : Fin N, ∫ ω, Real.exp (-α * ℰ (X_inf ω)) ∂μ =
        ∫ ω, Real.exp (-α * ℰ (X_inf ω)) ∂μ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hN_pos.ne']
    simpa only [A, hconst] using hsum_lim.const_mul (1 / (N : ℝ))
  have hE_inf_ge : ε * ∫ ω, Real.exp (-α * ℰ (X_in ω)) ∂μ ≤
      ∫ ω, Real.exp (-α * ℰ (X_inf ω)) ∂μ := ge_of_tendsto hA_lim (Eventually.of_forall hAn_ge)
  have hg_inf_lb : ∀ᵐ ω ∂μ, ℰ x_star ≤ ℰ (X_inf ω) := by
    filter_upwards [hX_inf_mem] with ω hω using hx_star _ hω
  refine ⟨sub_nonneg.2 (le_essInf_of_ae_lower_bound hg_inf_lb), ?_⟩
  have hmul_norm := mul_le_mul_of_nonneg_left
    (hE_inf_ge.trans (integral_exp_neg_mul_le_exp_essInf hα.le
      (hℰ.measurable.comp_aemeasurable hX_inf_aemeas) hg_inf_lb))
    (Real.exp_pos (α * ℰ x_star)).le
  have hnorm_lhs : Real.exp (α * ℰ x_star) * (ε * ∫ ω, Real.exp (-α * ℰ (X_in ω)) ∂μ) =
      ε * ∫ ω, Real.exp (-α * (ℰ (X_in ω) - ℰ x_star)) ∂μ := by
    rw [← mul_assoc, mul_comm (Real.exp (α * ℰ x_star)) ε, mul_assoc, ← integral_const_mul]
    congr 1; refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    dsimp only; rw [← Real.exp_add]; congr 1; ring
  have hnorm_rhs : Real.exp (α * ℰ x_star) * Real.exp (-α * essInf (fun ω ↦ ℰ (X_inf ω)) μ) =
      Real.exp (-α * (essInf (fun ω ↦ ℰ (X_inf ω)) μ - ℰ x_star)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hnorm_lhs, hnorm_rhs] at hmul_norm
  have hshift_pos : 0 < ∫ ω, Real.exp (-α * (ℰ (X_in ω) - ℰ x_star)) ∂μ := by
    rw [show (fun ω ↦ Real.exp (-α * (ℰ (X_in ω) - ℰ x_star))) =
        fun ω ↦ Real.exp (α * ℰ x_star) * Real.exp (-α * ℰ (X_in ω)) by
      ext ω; rw [← Real.exp_add]; congr 1; ring, integral_const_mul]
    exact mul_pos (Real.exp_pos _) (integrable_and_pos_exp_energy hℰ hα.le hx_star
      (hX₀_id i0).aemeasurable_snd (ae_mem_activeSubspace_of_identDistrib hX₀_mem hX₀_id)).2
  have hlog_le := Real.log_le_log (mul_pos hε₀ hshift_pos) hmul_norm
  rw [Real.log_mul hε₀.ne' hshift_pos.ne', Real.log_exp] at hlog_le
  have hdiv : (Real.log ε + Real.log (∫ ω, Real.exp (-α * (ℰ (X_in ω) - ℰ x_star)) ∂μ)) / α ≤
      -(essInf (fun ω ↦ ℰ (X_inf ω)) μ - ℰ x_star) := (div_le_iff₀ hα).2 (by linarith)
  have hrew : -((Real.log ε + Real.log (∫ ω, Real.exp (-α * (ℰ (X_in ω) - ℰ x_star)) ∂μ)) / α) =
      -Real.log ε / α -
        (1 / α) * Real.log (∫ ω, Real.exp (-α * (ℰ (X_in ω) - ℰ x_star)) ∂μ) := by ring
  linarith

/-- Combined existence and error theorem (Theorem 3.4 + Theorem 4.3): under `0 < h` and
`(1 - γ)² + ζ² < 1`, there exists a common active-subspace consensus limit `X_inf ∈ L^2(μ; H)` to
which every particle converges a.s. and in `L^2(μ; H)`, satisfying Theorem 4.3. -/
theorem exists_consensus_limit_with_error_estimate {M N : ℕ} [NeZero N]
    {C_E L_E lam σ h : ℝ} (hC_E : 0 ≤ C_E) (hL_E : 0 ≤ L_E) (hh : 0 < h)
    {β : Fin M → ℝ} (hβ : ∀ k, 0 ≤ β k)
    (hcontr : (1 - driftParam lam h) ^ 2 + noiseVarParam σ h β < 1)
    {φ : Fin M → H} (hφ : Orthonormal ℝ φ) {ℰ : H → ℝ} {grad : H → H}
    (hd : ∀ x : H, HasFDerivAt ℰ (innerSL ℝ (grad x)) x)
    (hosl : IsOneSidedLipschitzGrad C_E grad) (hub : HasQuadUpperBound L_E ℰ grad)
    {x_star : H} (hx_star : ∀ x ∈ activeSubspace φ, ℰ x_star ≤ ℰ x) {ε α : ℝ} (hε₀ : 0 < ε)
    (hα : 0 < α) {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X₀ : Fin N → Ω → H} {X_in : Ω → H} {ζ : ℕ → Fin M → Ω → ℝ}
    (hX₀_meas : ∀ i, StronglyMeasurable[ℱ 0] (X₀ i)) (hX₀_L2 : ∀ i, MemLp (X₀ i) 2 μ)
    (hX₀_mem : ∀ i ω, X₀ i ω ∈ activeSubspace φ) (hX₀_id : ∀ i, IdentDistrib (X₀ i) X_in μ μ)
    (hζ_meas : ∀ n k, StronglyMeasurable[ℱ (n + 1)] (ζ n k))
    (hζ_law : ∀ n k, HasLaw (ζ n k) (gaussianReal 0 1) μ)
    (hζ_indep : ∀ n, Indep (MeasurableSpace.comap (fun ω k ↦ ζ n k ω) inferInstance) (ℱ n) μ)
    (hinit : (((2 * driftParam lam h * C_E + L_E * (driftParam lam h ^ 2 + noiseVarParam σ h β)) *
        α * Real.exp (-α * ℰ x_star)) /
      (2 * (1 - ((1 - driftParam lam h) ^ 2 + noiseVarParam σ h β)))) *
      ((N : ℝ) * pairDiameter X₀ μ) ≤ (1 - ε) * ∫ ω, Real.exp (-α * ℰ (X_in ω)) ∂μ) :
    ∃ X_inf : Ω → H, StronglyMeasurable X_inf ∧ MemLp X_inf 2 μ ∧
      (∀ ω, X_inf ω ∈ activeSubspace φ) ∧
      (∀ i : Fin N, ∀ᵐ ω ∂μ,
        Tendsto (fun n ↦ cboTrajectory lam σ h β φ ℰ α X₀ ζ n i ω) atTop (𝓝 (X_inf ω))) ∧
      (∀ i : Fin N,
        Tendsto (fun n ↦ eLpNorm (cboTrajectory lam σ h β φ ℰ α X₀ ζ n i - X_inf) 2 μ)
          atTop (𝓝 0)) ∧
      0 ≤ essInf (fun ω ↦ ℰ (X_inf ω)) μ - ℰ x_star ∧
      essInf (fun ω ↦ ℰ (X_inf ω)) μ - ℰ x_star ≤
        -Real.log ε / α -
          (1 / α) * Real.log (∫ ω, Real.exp (-α * (ℰ (X_in ω) - ℰ x_star)) ∂μ) := by
  obtain ⟨h_param, hh_ub⟩ := (contraction_param_iff hh hβ).1 hcontr
  have hℰ : Continuous ℰ := (contDiff_one_of_osl_of_quadUpperBound hd hosl hub).continuous
  obtain ⟨X_inf, hsm, hL2, hmem, hae, hL2_lim⟩ := common_consensus_state hβ hh h_param hh_ub hφ
    hℰ α hX₀_meas hX₀_L2 hX₀_mem hζ_meas hζ_law hζ_indep
  have herr := discrete_error_estimate hC_E hL_E hh.le hβ hcontr hφ hd hosl hub hx_star hε₀ hα
    hX₀_meas hX₀_L2 hX₀_mem hX₀_id hζ_meas hζ_law hζ_indep hinit
    (Eventually.of_forall hmem) hae
  exact ⟨X_inf, hsm, hL2, hmem, hae, hL2_lim, herr.1, herr.2⟩
end StochasticEnergySteps
end DiscreteErrorEstimate

/-! ### Remark 4.4: `h → 0⁺` limit and dimension-uniform trace-class upper bound -/
section RemarkLimitAndTraceClass

/-- Remark 4.4 (`main.tex` lines 791–796): as `h → 0⁺`, the parameter factor in
`\eqref{eq:initial_condition_B}` converges to
`(2 * lam * C_E + L_E * σ² * C_{Q,M}) / (2 * (2 * lam - σ² * C_{Q,M}))` whenever
`σ² * C_{Q,M} < 2 * lam`. -/
theorem tendsto_wellPreparedCoeff_nhdsWithin_zero {M : ℕ} {C_E L_E lam σ : ℝ}
    {β : Fin M → ℝ} (h_param : σ ^ 2 * truncatedTrace β < 2 * lam) :
    Tendsto (fun h : ℝ ↦
        (2 * (lam * h) * C_E + L_E * ((lam * h) ^ 2 + σ ^ 2 * h * truncatedTrace β)) /
          (2 * (1 - ((1 - lam * h) ^ 2 + σ ^ 2 * h * truncatedTrace β))))
      (𝓝[>] 0) (𝓝 ((2 * lam * C_E + L_E * σ ^ 2 * truncatedTrace β) /
        (2 * (2 * lam - σ ^ 2 * truncatedTrace β)))) := by
  let g : ℝ → ℝ := fun h ↦
    (2 * lam * C_E + L_E * lam ^ 2 * h + L_E * σ ^ 2 * truncatedTrace β) /
      (2 * (2 * lam - lam ^ 2 * h - σ ^ 2 * truncatedTrace β))
  have hg_cont : ContinuousAt g 0 := ContinuousAt.div (by fun_prop) (by fun_prop) (by linarith)
  have hg0 : g 0 = (2 * lam * C_E + L_E * σ ^ 2 * truncatedTrace β) /
      (2 * (2 * lam - σ ^ 2 * truncatedTrace β)) := by dsimp only [g]; ring
  refine (tendsto_nhdsWithin_of_tendsto_nhds (hg0 ▸ hg_cont.tendsto)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  dsimp only [g]
  rw [show 2 * (lam * h) * C_E + L_E * ((lam * h) ^ 2 + σ ^ 2 * h * truncatedTrace β) =
      h * (2 * lam * C_E + L_E * lam ^ 2 * h + L_E * σ ^ 2 * truncatedTrace β) by ring,
    show 2 * (1 - ((1 - lam * h) ^ 2 + σ ^ 2 * h * truncatedTrace β)) =
      h * (2 * (2 * lam - lam ^ 2 * h - σ ^ 2 * truncatedTrace β)) by ring,
    mul_div_mul_left _ _ hh.ne']

/-- Remark 4.4 (`main.tex` lines 796–800): for any positive trace-class covariance operator
`Q : H →L[ℝ] H` with `σ² * Q.operatorTrace < 2 * lam`, the `h → 0⁺` limit coefficient is
uniformly bounded above in `M` by replacing `truncatedTrace β` with `Q.operatorTrace`. -/
theorem wellPreparedLimit_le_of_traceClass {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {M : ℕ} {C_E L_E lam σ : ℝ}
    (hC_E : 0 ≤ C_E) (hL_E : 0 ≤ L_E) {Q : H →L[ℝ] H}
    (hQ_tc : Q ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule)
    (hQ_pos : ∀ x : H, 0 ≤ ⟪x, Q x⟫_ℝ) {φ : Fin M → H} (hφ : Orthonormal ℝ φ) {β : Fin M → ℝ}
    (heig : ∀ k, Q (φ k) = β k • φ k) (h_param : σ ^ 2 * Q.operatorTrace < 2 * lam) :
    (2 * lam * C_E + L_E * σ ^ 2 * truncatedTrace β) /
        (2 * (2 * lam - σ ^ 2 * truncatedTrace β)) ≤
      (2 * lam * C_E + L_E * σ ^ 2 * Q.operatorTrace) /
        (2 * (2 * lam - σ ^ 2 * Q.operatorTrace)) := by
  have hβ_nn : ∀ k, 0 ≤ β k := fun k ↦ by
    have hq := hQ_pos (φ k)
    rwa [heig k, real_inner_smul_right, real_inner_self_eq_norm_sq, hφ.1 k, one_pow,
      mul_one] at hq
  have htr_le := truncatedTrace_le_operatorTrace hQ_tc hQ_pos hφ heig
  have hQtr_nn : 0 ≤ Q.operatorTrace := (truncatedTrace_nonneg hβ_nn).trans htr_le
  have hlam_pos : 0 < lam := by linarith [mul_nonneg (sq_nonneg σ) hQtr_nn]
  exact div_le_div₀ (by positivity)
    (by linarith [mul_le_mul_of_nonneg_left htr_le (mul_nonneg hL_E (sq_nonneg σ))])
    (by linarith) (by linarith [mul_le_mul_of_nonneg_left htr_le (sq_nonneg σ)])
end RemarkLimitAndTraceClass

/-! ### Lemma 4.5 and Corollary 4.6: quantitative Laplace principle and global convergence -/
section LaplacePrincipleAndConvergence
open TopologicalSpace
variable {H Ω : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]

/-- Lemma 4.5, Step 1 (`\label{eq:laplace_lower_bound}`): for every `α > 0`,
`E_min ≤ -(1 / α) * log E[exp(-α ℰ(X_in))]`. -/
theorem laplace_lower_bound {M : ℕ} {φ : Fin M → H} {ℰ : H → ℝ} (hℰ : Continuous ℰ)
    {E_min α : ℝ} (hE_min : ∀ x ∈ activeSubspace φ, E_min ≤ ℰ x) (hα : 0 < α)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X_in : Ω → H}
    (hX_in_meas : AEMeasurable X_in μ) (hX_in_mem : ∀ᵐ ω ∂μ, X_in ω ∈ activeSubspace φ) :
    E_min ≤ -(1 / α) * Real.log (∫ ω, Real.exp (-α * ℰ (X_in ω)) ∂μ) := by
  obtain ⟨hint, hint_pos⟩ := integrable_and_pos_exp_energy hℰ hα.le hE_min hX_in_meas hX_in_mem
  have hae_le : (fun ω ↦ Real.exp (-α * ℰ (X_in ω))) ≤ᵐ[μ] fun _ ↦ Real.exp (-α * E_min) := by
    filter_upwards [hX_in_mem] with ω hω using Real.exp_le_exp.2 (by nlinarith [hE_min _ hω])
  have hint_le : ∫ ω, Real.exp (-α * ℰ (X_in ω)) ∂μ ≤ Real.exp (-α * E_min) := by
    refine (integral_mono_ae hint (integrable_const _) hae_le).trans_eq ?_
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hlog := (Real.log_le_log hint_pos hint_le).trans_eq (Real.log_exp _)
  have hdiv : Real.log (∫ ω, Real.exp (-α * ℰ (X_in ω)) ∂μ) / α ≤ -E_min :=
    (div_le_iff₀ hα).2 (by linarith)
  have hrew : -(Real.log (∫ ω, Real.exp (-α * ℰ (X_in ω)) ∂μ) / α) =
      -(1 / α) * Real.log (∫ ω, Real.exp (-α * ℰ (X_in ω)) ∂μ) := by ring
  linarith

/-- Lemma 4.5, Step 2 (`\label{eq:laplace_upper_bound}`): for any `α > 0`, `δ > 0`, and
well-prepared `X_in`,
`-(1 / α) * log E[exp(-α ℰ(X_in))] ≤ E_min + δ - (1 / α) * log P(X_in ∈ B_δ)`. -/
theorem laplace_upper_bound {M : ℕ} {φ : Fin M → H} {ℰ : H → ℝ} (hℰ : Continuous ℰ)
    {E_min α δ : ℝ} (hE_min : ∀ x ∈ activeSubspace φ, E_min ≤ ℰ x) (hα : 0 < α) (hδ : 0 < δ)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X_in : Ω → H}
    (hX_in_meas : AEMeasurable X_in μ) (hX_in_mem : ∀ᵐ ω ∂μ, X_in ω ∈ activeSubspace φ)
    (hwp : IsWellPrepared φ ℰ E_min X_in μ) :
    -(1 / α) * Real.log (∫ ω, Real.exp (-α * ℰ (X_in ω)) ∂μ) ≤
      E_min + δ - (1 / α) * Real.log (μ.real {ω | X_in ω ∈ energySublevelSet φ ℰ E_min δ}) := by
  set B : Set Ω := {ω | X_in ω ∈ energySublevelSet φ ℰ E_min δ}
  have hB_meas_H : MeasurableSet (energySublevelSet φ ℰ E_min δ) := by
    rw [energySublevelSet_def]
    exact ((isClosed_activeSubspace φ).inter (isClosed_le hℰ continuous_const)).measurableSet
  have hμB_real_pos : 0 < μ.real B :=
    ENNReal.toReal_pos (isWellPrepared_iff.1 hwp δ hδ).ne' (measure_ne_top μ B)
  obtain ⟨hint, _⟩ := integrable_and_pos_exp_energy hℰ hα.le hE_min hX_in_meas hX_in_mem
  have hset_ge : Real.exp (-α * (E_min + δ)) * μ.real B ≤
      ∫ ω in B, Real.exp (-α * ℰ (X_in ω)) ∂μ := by
    rw [show Real.exp (-α * (E_min + δ)) * μ.real B =
        ∫ _ in B, Real.exp (-α * (E_min + δ)) ∂μ by rw [setIntegral_const, smul_eq_mul, mul_comm]]
    refine integral_mono_ae integrableOn_const hint.integrableOn ?_
    filter_upwards [ae_restrict_mem₀ (hX_in_meas.nullMeasurable hB_meas_H)] with ω hω
    exact Real.exp_le_exp.2 (by nlinarith [(mem_energySublevelSet_iff.1 hω).2])
  have hint_ge := hset_ge.trans
    (setIntegral_le_integral hint (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le))
  have hlog := Real.log_le_log (mul_pos (Real.exp_pos _) hμB_real_pos) hint_ge
  rw [Real.log_mul (Real.exp_pos _).ne' hμB_real_pos.ne', Real.log_exp] at hlog
  have hdiv := div_le_div_of_nonneg_right hlog hα.le
  have hrewL : -((-α * (E_min + δ) + Real.log (μ.real B)) / α) =
      E_min + δ - (1 / α) * Real.log (μ.real B) := by field_simp [hα.ne']; ring
  have hrewR : -(Real.log (∫ ω, Real.exp (-α * ℰ (X_in ω)) ∂μ) / α) =
      -(1 / α) * Real.log (∫ ω, Real.exp (-α * ℰ (X_in ω)) ∂μ) := by ring
  linarith

/-- Lemma 4.5 (`\label{lem:asymptotic_laplace}`): quantitative Laplace principle for well-prepared
initial data on `activeSubspace φ`, `lim_{α → ∞} -(1 / α) * log E[exp(-α ℰ(X_in))] = E_min`. -/
theorem asymptotic_laplace_principle {M : ℕ} {φ : Fin M → H} {ℰ : H → ℝ} (hℰ : Continuous ℰ)
    {E_min : ℝ} (hE_min : ∀ x ∈ activeSubspace φ, E_min ≤ ℰ x)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X_in : Ω → H}
    (hX_in_meas : AEMeasurable X_in μ) (hX_in_mem : ∀ᵐ ω ∂μ, X_in ω ∈ activeSubspace φ)
    (hwp : IsWellPrepared φ ℰ E_min X_in μ) :
    Tendsto (fun α : ℝ ↦ -(1 / α) * Real.log (∫ ω, Real.exp (-α * ℰ (X_in ω)) ∂μ))
      atTop (𝓝 E_min) := by
  rw [tendsto_order]
  refine ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
    exact hb.trans_le (laplace_lower_bound hℰ hE_min hα hX_in_meas hX_in_mem)
  · set δ : ℝ := (b - E_min) / 2
    have hδ : 0 < δ := by dsimp only [δ]; linarith
    set c : ℝ := Real.log (μ.real {ω | X_in ω ∈ energySublevelSet φ ℰ E_min δ})
    have hpen : Tendsto (fun α : ℝ ↦ E_min + δ - (1 / α) * c) atTop (𝓝 (E_min + δ)) := by
      have h0 : Tendsto (fun α : ℝ ↦ (1 / α) * c) atTop (𝓝 0) := by
        simpa only [one_div, zero_mul] using tendsto_inv_atTop_zero.mul_const c
      simpa only [sub_zero] using tendsto_const_nhds.sub h0
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      (tendsto_order.1 hpen).2 b (by dsimp only [δ]; linarith)] with α hα hαb
    exact (laplace_upper_bound hℰ hE_min hα hδ hX_in_meas hX_in_mem hwp).trans_lt hαb

/-- Corollary 4.6, Part 1 (`\label{eq:upper_bound_eta}`): for any `η > 0` and `0 < ε < 1`, there
exists `α_star > 0` such that for all `α ≥ α_star`, the Theorem 4.3 error bound is `< η`. -/
theorem exists_alpha_laplace_error_lt {M : ℕ} {φ : Fin M → H} {ℰ : H → ℝ} (hℰ : Continuous ℰ)
    {E_min : ℝ} (hE_min : ∀ x ∈ activeSubspace φ, E_min ≤ ℰ x)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X_in : Ω → H}
    (hX_in_meas : AEMeasurable X_in μ) (hX_in_mem : ∀ᵐ ω ∂μ, X_in ω ∈ activeSubspace φ)
    (hwp : IsWellPrepared φ ℰ E_min X_in μ)
    {η ε : ℝ} (hη : 0 < η) (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ∃ α_star : ℝ, 0 < α_star ∧ ∀ α : ℝ, α_star ≤ α →
      -Real.log ε / α -
        (1 / α) * Real.log (∫ ω, Real.exp (-α * (ℰ (X_in ω) - E_min)) ∂μ) < η := by
  have hlogε_pos : 0 < -Real.log ε := neg_pos.2 (Real.log_neg hε₀ hε₁)
  have hlap := asymptotic_laplace_principle hℰ hE_min hX_in_meas hX_in_mem hwp
  have hgap : Tendsto
      (fun α : ℝ ↦ -(1 / α) * Real.log (∫ ω, Real.exp (-α * (ℰ (X_in ω) - E_min)) ∂μ))
      atTop (𝓝 0) := by
    refine (by simpa only [sub_self] using hlap.sub_const E_min :
      Tendsto (fun α : ℝ ↦ -(1 / α) * Real.log (∫ ω, Real.exp (-α * ℰ (X_in ω)) ∂μ) - E_min)
        atTop (𝓝 0)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with α (hα : 0 < α)
    obtain ⟨_, hint_pos⟩ := integrable_and_pos_exp_energy hℰ hα.le hE_min hX_in_meas hX_in_mem
    have hmul : ∫ ω, Real.exp (-α * (ℰ (X_in ω) - E_min)) ∂μ =
        Real.exp (α * E_min) * ∫ ω, Real.exp (-α * ℰ (X_in ω)) ∂μ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      dsimp only; rw [← Real.exp_add]; congr 1; ring
    rw [hmul, Real.log_mul (Real.exp_pos _).ne' hint_pos.ne', Real.log_exp]
    field_simp [hα.ne']; ring
  obtain ⟨A₀, hA₀⟩ := eventually_atTop.1 ((tendsto_order.1 hgap).2 (η / 2) (half_pos hη))
  set α_star : ℝ := max (max A₀ 1) (2 * (-Real.log ε) / η + 1)
  have hα_star_pos : 0 < α_star := lt_of_lt_of_le zero_lt_one
    ((le_max_right A₀ 1).trans (le_max_left _ _))
  refine ⟨α_star, hα_star_pos, fun α hα ↦ ?_⟩
  have hα_pos : 0 < α := hα_star_pos.trans_le hα
  have hpen_lt : -Real.log ε / α < η / 2 := by
    rw [div_lt_iff₀ hα_pos]
    have h1 : 2 * (-Real.log ε) / η < α := by linarith [(le_max_right _ _).trans hα]
    linarith [(div_lt_iff₀ hη).1 h1, mul_pos hlogε_pos zero_lt_two]
  linarith [hA₀ α (((le_max_left A₀ 1).trans (le_max_left _ _)).trans hα)]

/-- Corollary 4.6 (`\label{cor:asymptotic_convergence}`): combining Lemma 4.5 and Theorem 4.3, for
every target accuracy `η > 0` and `0 < ε < 1`, there exists `α_star > 0` such that for all
`α ≥ α_star`, `\eqref{eq:upper_bound_eta}` holds and any initial swarm `X₀` satisfying
`\eqref{eq:initial_condition_B}` at `α` converges to a common consensus state `X_inf` with
`0 ≤ essInf (ℰ ∘ X_inf) - ℰ x_star < η`. -/
theorem asymptotic_convergence_to_minimum [CompleteSpace H] [SeparableSpace H]
    {M N : ℕ} [NeZero N] {C_E L_E lam σ h : ℝ} (hC_E : 0 ≤ C_E) (hL_E : 0 ≤ L_E) (hh : 0 < h)
    {β : Fin M → ℝ} (hβ : ∀ k, 0 ≤ β k)
    (hcontr : (1 - driftParam lam h) ^ 2 + noiseVarParam σ h β < 1)
    {φ : Fin M → H} (hφ : Orthonormal ℝ φ) {ℰ : H → ℝ} {grad : H → H}
    (hd : ∀ x : H, HasFDerivAt ℰ (innerSL ℝ (grad x)) x)
    (hosl : IsOneSidedLipschitzGrad C_E grad) (hub : HasQuadUpperBound L_E ℰ grad)
    {x_star : H} (hx_star : ∀ x ∈ activeSubspace φ, ℰ x_star ≤ ℰ x)
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X_in : Ω → H} (hX_in_meas : AEMeasurable X_in μ)
    (hX_in_mem : ∀ᵐ ω ∂μ, X_in ω ∈ activeSubspace φ) (hwp : IsWellPrepared φ ℰ (ℰ x_star) X_in μ)
    {ζ : ℕ → Fin M → Ω → ℝ} (hζ_meas : ∀ n k, StronglyMeasurable[ℱ (n + 1)] (ζ n k))
    (hζ_law : ∀ n k, HasLaw (ζ n k) (gaussianReal 0 1) μ)
    (hζ_indep : ∀ n, Indep (MeasurableSpace.comap (fun ω k ↦ ζ n k ω) inferInstance) (ℱ n) μ)
    {η ε : ℝ} (hη : 0 < η) (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ∃ α_star : ℝ, 0 < α_star ∧ ∀ α : ℝ, α_star ≤ α →
      (-Real.log ε / α -
        (1 / α) * Real.log (∫ ω, Real.exp (-α * (ℰ (X_in ω) - ℰ x_star)) ∂μ) < η) ∧
      ∀ X₀ : Fin N → Ω → H,
        (∀ i, StronglyMeasurable[ℱ 0] (X₀ i)) → (∀ i, MemLp (X₀ i) 2 μ) →
        (∀ i ω, X₀ i ω ∈ activeSubspace φ) → (∀ i, IdentDistrib (X₀ i) X_in μ μ) →
        ((((2 * driftParam lam h * C_E + L_E * (driftParam lam h ^ 2 + noiseVarParam σ h β)) *
            α * Real.exp (-α * ℰ x_star)) /
          (2 * (1 - ((1 - driftParam lam h) ^ 2 + noiseVarParam σ h β)))) *
          ((N : ℝ) * pairDiameter X₀ μ) ≤ (1 - ε) * ∫ ω, Real.exp (-α * ℰ (X_in ω)) ∂μ) →
        ∃ X_inf : Ω → H, StronglyMeasurable X_inf ∧ MemLp X_inf 2 μ ∧
          (∀ ω, X_inf ω ∈ activeSubspace φ) ∧
          (∀ i : Fin N, ∀ᵐ ω ∂μ,
            Tendsto (fun n ↦ cboTrajectory lam σ h β φ ℰ α X₀ ζ n i ω) atTop (𝓝 (X_inf ω))) ∧
          (∀ i : Fin N,
            Tendsto (fun n ↦ eLpNorm (cboTrajectory lam σ h β φ ℰ α X₀ ζ n i - X_inf) 2 μ)
              atTop (𝓝 0)) ∧
          0 ≤ essInf (fun ω ↦ ℰ (X_inf ω)) μ - ℰ x_star ∧
          essInf (fun ω ↦ ℰ (X_inf ω)) μ - ℰ x_star < η := by
  have hℰ : Continuous ℰ := (contDiff_one_of_osl_of_quadUpperBound hd hosl hub).continuous
  obtain ⟨α_star, hα_star_pos, hα_lt⟩ :=
    exists_alpha_laplace_error_lt hℰ hx_star hX_in_meas hX_in_mem hwp hη hε₀ hε₁
  refine ⟨α_star, hα_star_pos, fun α hα ↦ ⟨hα_lt α hα, ?_⟩⟩
  intro X₀ hX₀_meas hX₀_L2 hX₀_mem hX₀_id hinit
  obtain ⟨X_inf, hsm, hL2, hmem, hae, hL2_lim, hlb, hub_err⟩ :=
    exists_consensus_limit_with_error_estimate hC_E hL_E hh hβ hcontr hφ hd hosl hub hx_star
      hε₀ (hα_star_pos.trans_le hα) hX₀_meas hX₀_L2 hX₀_mem hX₀_id hζ_meas hζ_law hζ_indep hinit
  exact ⟨X_inf, hsm, hL2, hmem, hae, hL2_lim, hlb, hub_err.trans_lt (hα_lt α hα)⟩

end LaplacePrincipleAndConvergence

/-! ### Concrete infinite-dimensional Hilbert-space joint non-vacuity witness -/
section InfiniteDimensionalWitness
open TopologicalSpace

private abbrev H₂ : Type := lp (fun _ : ℕ ↦ ℝ) 2
private noncomputable def witnessMode (k : Fin 2) : H₂ := lp.single 2 k.val 1

private lemma orthonormal_witnessMode : Orthonormal ℝ witnessMode := by
  rw [orthonormal_iff_ite]; intro i j
  simp only [witnessMode, lp.inner_single_left, lp.coeFn_single, Pi.single_apply, Fin.ext_iff]
  split_ifs <;> simp_all

private lemma exists_global_minimizer_nonconvexCboObjective :
    ∃ x_star : H₂, x_star ∈ activeSubspace witnessMode ∧
      0 ≤ nonconvexCboObjective (witnessMode 0) x_star ∧
      ∀ x : H₂, nonconvexCboObjective (witnessMode 0) x_star ≤
        nonconvexCboObjective (witnessMode 0) x := by
  let ψ : ℝ → ℝ := fun t ↦ (1 / 2) * t ^ 2 + 2 * (1 + Real.cos t)
  obtain ⟨t_star, _, ht_min⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.2 (by norm_num : (-4 : ℝ) ≤ 4)) (by fun_prop : Continuous ψ).continuousOn
  have hψ_min : ∀ t : ℝ, ψ t_star ≤ ψ t := fun t ↦ by
    by_cases ht : t ∈ Icc (-4 : ℝ) 4
    · exact ht_min ht
    · have ht_star_le : ψ t_star ≤ 4 :=
        (ht_min (by norm_num : (0 : ℝ) ∈ Icc (-4 : ℝ) 4)).trans_eq (by norm_num [ψ])
      have hsq : 16 < t ^ 2 := by
        rw [mem_Icc, not_and_or, not_le, not_le] at ht; rcases ht with hlt | hgt <;> nlinarith
      have hcos : 0 ≤ 2 * (1 + Real.cos t) := by linarith [Real.neg_one_le_cos t]
      dsimp only [ψ] at ht_star_le ⊢; nlinarith
  set x_star : H₂ := t_star • witnessMode 0
  have he0 : ‖witnessMode 0‖ = 1 := orthonormal_witnessMode.1 0
  have hx_mem : x_star ∈ activeSubspace witnessMode :=
    mem_activeSubspace_iff.2 (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
  have hx_val : nonconvexCboObjective (witnessMode 0) x_star = ψ t_star := by
    simp only [nonconvexCboObjective_apply, x_star, ψ, norm_smul, Real.norm_eq_abs, he0, mul_one,
      sq_abs, real_inner_smul_left, real_inner_self_eq_norm_sq, one_pow]
  refine ⟨x_star, hx_mem, nonconvexCboObjective_nonneg _ _, fun x ↦ ?_⟩
  rw [hx_val, nonconvexCboObjective_apply]
  have hcs : |⟪x, witnessMode 0⟫_ℝ| ≤ ‖x‖ := by
    simpa only [he0, mul_one] using abs_real_inner_le_norm x (witnessMode 0)
  have hsq : ⟪x, witnessMode 0⟫_ℝ ^ 2 ≤ ‖x‖ ^ 2 :=
    sq_le_sq.2 (by rwa [abs_of_nonneg (norm_nonneg x)])
  have h1 := hψ_min ⟪x, witnessMode 0⟫_ℝ
  dsimp only [ψ] at h1 ⊢; linarith

private noncomputable abbrev gaussProdMeasure : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1
private abbrev coordMS (m : ℕ) : MeasurableSpace (ℕ → ℝ) :=
  MeasurableSpace.comap (fun ω : ℕ → ℝ ↦ ω m) inferInstance
private abbrev gaussFiltration : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → ℝ)) where
  seq n := ⨆ m ∈ {m : ℕ | m < 4 + 2 * n}, coordMS m
  mono' _ _ hij := biSup_mono fun _ hm ↦ by simp only [mem_ofPred_eq] at hm ⊢; omega
  le' _ := iSup₂_le fun m _ ↦ (measurable_pi_apply m).comap_le
private lemma measurable_coord_lt {n m : ℕ} (hm : m < 4 + 2 * n) :
    Measurable[gaussFiltration n] (fun ω : ℕ → ℝ ↦ ω m) :=
  (comap_measurable (f := fun ω : ℕ → ℝ ↦ ω m)).mono
    (le_biSup coordMS (show m ∈ {k : ℕ | k < 4 + 2 * n} from hm)) le_rfl
private lemma hasLaw_coord (m : ℕ) :
    HasLaw (fun ω : ℕ → ℝ ↦ ω m) (gaussianReal 0 1) gaussProdMeasure :=
  ⟨(measurable_pi_apply m).aemeasurable, Measure.infinitePi_map_eval _ m⟩
private lemma memLp_coord (m : ℕ) : MemLp (fun ω : ℕ → ℝ ↦ ω m) 2 gaussProdMeasure :=
  (hasLaw_coord m).memLp (by simpa using memLp_id_gaussianReal (μ := 0) (v := 1) 2)
private lemma iIndep_coordMS : iIndep coordMS gaussProdMeasure :=
  iIndepFun_infinitePi (P := fun _ : ℕ ↦ gaussianReal 0 1) (X := fun _ x ↦ x)
    (fun _ ↦ measurable_id)
private lemma gaussianReal_std_open_pos {U : Set ℝ} (hU_open : IsOpen U) (hU_ne : U.Nonempty) :
    0 < gaussianReal 0 1 U := by
  by_contra! hle
  exact (hU_open.measure_pos volume hU_ne).ne'
    (gaussianReal_absolutelyContinuous' 0 one_ne_zero (le_antisymm hle bot_le))

/-- Joint infinite-dimensional non-vacuity witness on `ℓ²(ℕ) = lp (fun _ : ℕ ↦ ℝ) 2`:
with `N = 2` particles, `M = 2` orthonormal modes, a rank-`3` positive trace-class covariance `Q`
(`truncatedTrace β < Q.operatorTrace`), non-convex `nonconvexCboObjective (φ 0)`, the Gaussian
product space `(ℕ → ℝ, infinitePi N(0,1))`, and non-degenerate i.i.d. Gaussian initial particles,
all hypotheses and conclusions of Theorems 3.1, 3.4, 4.3 (`\eqref{eq:initial_condition_B}`),
Remark 4.4, Lemma 4.5, and Corollary 4.6 (`\eqref{eq:upper_bound_eta}`) hold simultaneously. -/
theorem exists_hilbert_cbo_global_convergence_witness {η : ℝ} (hη : 0 < η) :
    ∃ (φ : Fin 2 → lp (fun _ : ℕ ↦ ℝ) 2)
      (Q : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) (β : Fin 2 → ℝ)
      (ℰ : lp (fun _ : ℕ ↦ ℝ) 2 → ℝ) (grad : lp (fun _ : ℕ ↦ ℝ) 2 → lp (fun _ : ℕ ↦ ℝ) 2)
      (x_star : lp (fun _ : ℕ ↦ ℝ) 2) (lam σ h ε α : ℝ) (μ : Measure (ℕ → ℝ))
      (ℱ : Filtration ℕ inferInstance) (X₀ : Fin 2 → (ℕ → ℝ) → lp (fun _ : ℕ ↦ ℝ) 2)
      (X_in : (ℕ → ℝ) → lp (fun _ : ℕ ↦ ℝ) 2) (ζ : ℕ → Fin 2 → (ℕ → ℝ) → ℝ),
      let : MeasurableSpace (lp (fun _ : ℕ ↦ ℝ) 2) := borel _
      Orthonormal ℝ φ ∧ Q ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge
        (lp (fun _ : ℕ ↦ ℝ) 2) (lp (fun _ : ℕ ↦ ℝ) 2)).finiteSubmodule ∧
      (∀ x, 0 ≤ ⟪x, Q x⟫_ℝ) ∧ (∀ k, Q (φ k) = β k • φ k) ∧ (∀ k, 0 < β k) ∧
      truncatedTrace β < Q.operatorTrace ∧ ¬ ConvexOn ℝ Set.univ ℰ ∧
      (∀ x, HasFDerivAt ℰ (innerSL ℝ (grad x)) x) ∧
      IsOneSidedLipschitzGrad 1 grad ∧ HasQuadUpperBound 3 ℰ grad ∧
      x_star ∈ activeSubspace φ ∧ 0 ≤ ℰ x_star ∧ (∀ x ∈ activeSubspace φ, ℰ x_star ≤ ℰ x) ∧
      0 < h ∧ 0 < ε ∧ ε < 1 ∧ 0 < α ∧ σ ^ 2 * Q.operatorTrace < 2 * lam ∧
      (1 - driftParam lam h) ^ 2 + noiseVarParam σ h β < 1 ∧
      IsProbabilityMeasure μ ∧ iIndepFun X₀ μ ∧ (∀ i, IdentDistrib (X₀ i) X_in μ μ) ∧
      (∀ i, StronglyMeasurable[ℱ 0] (X₀ i)) ∧ (∀ i, MemLp (X₀ i) 2 μ) ∧
      (∀ i ω, X₀ i ω ∈ activeSubspace φ) ∧ 0 < pairDiameter X₀ μ ∧
      IsWellPrepared φ ℰ (ℰ x_star) X_in μ ∧
      (∀ n k, StronglyMeasurable[ℱ (n + 1)] (ζ n k)) ∧
      (∀ n k, HasLaw (ζ n k) (gaussianReal 0 1) μ) ∧
      (∀ n, Indep (MeasurableSpace.comap (fun ω k ↦ ζ n k ω) inferInstance) (ℱ n) μ) ∧
      ((((2 * driftParam lam h * 1 + 3 * (driftParam lam h ^ 2 + noiseVarParam σ h β)) *
          α * Real.exp (-α * ℰ x_star)) /
        (2 * (1 - ((1 - driftParam lam h) ^ 2 + noiseVarParam σ h β)))) *
        ((2 : ℝ) * pairDiameter X₀ μ) ≤ (1 - ε) * ∫ ω, Real.exp (-α * ℰ (X_in ω)) ∂μ) ∧
      (-Real.log ε / α -
        (1 / α) * Real.log (∫ ω, Real.exp (-α * (ℰ (X_in ω) - ℰ x_star)) ∂μ) < η) ∧
      ∃ X_inf : (ℕ → ℝ) → lp (fun _ : ℕ ↦ ℝ) 2,
        StronglyMeasurable X_inf ∧ MemLp X_inf 2 μ ∧ (∀ ω, X_inf ω ∈ activeSubspace φ) ∧
        (∀ i : Fin 2, ∀ᵐ ω ∂μ,
          Tendsto (fun n ↦ cboTrajectory lam σ h β φ ℰ α X₀ ζ n i ω) atTop (𝓝 (X_inf ω))) ∧
        0 ≤ essInf (fun ω ↦ ℰ (X_inf ω)) μ - ℰ x_star ∧
        essInf (fun ω ↦ ℰ (X_inf ω)) μ - ℰ x_star < η := by
  let : MeasurableSpace H₂ := borel _; have : BorelSpace H₂ := ⟨rfl⟩
  have : SeparableSpace H₂ := lp.separableSpace (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  let φ : Fin 2 → H₂ := witnessMode; have hφ : Orthonormal ℝ φ := orthonormal_witnessMode
  have he0 : ‖φ 0‖ = 1 := hφ.1 0; have he1 : ‖φ 1‖ = 1 := hφ.1 1
  have h01 : ⟪φ 0, φ 1⟫_ℝ = 0 := hφ.2 (by decide); let e₂ : H₂ := lp.single 2 2 1
  have he2_0 : ⟪e₂, φ 0⟫_ℝ = 0 := by simp [e₂, φ, witnessMode, lp.inner_single_left]
  have he2_1 : ⟪e₂, φ 1⟫_ℝ = 0 := by simp [e₂, φ, witnessMode, lp.inner_single_left]
  have he2_self : ⟪e₂, e₂⟫_ℝ = 1 := by simp [e₂]
  let Q₁ := InnerProductSpace.rankOne ℝ (φ 0) (φ 0)
  let Q₂ := InnerProductSpace.rankOne ℝ ((1 / 2 : ℝ) • φ 1) (φ 1)
  let Q₃ := InnerProductSpace.rankOne ℝ ((1 / 4 : ℝ) • e₂) e₂
  let Q := (Q₁ + Q₂) + Q₃; let β : Fin 2 → ℝ := ![1, 1 / 2]
  have hQ₁_tc := ContinuousLinearMap.rankOne_mem_traceClass (𝕜 := ℝ) (φ 0) (φ 0)
  have hQ₂_tc := ContinuousLinearMap.rankOne_mem_traceClass (𝕜 := ℝ) ((1 / 2 : ℝ) • φ 1) (φ 1)
  have hQ₃_tc := ContinuousLinearMap.rankOne_mem_traceClass (𝕜 := ℝ) ((1 / 4 : ℝ) • e₂) e₂
  have hQ_tc := Submodule.add_mem _ (Submodule.add_mem _ hQ₁_tc hQ₂_tc) hQ₃_tc
  have hQ_pos : ∀ x : H₂, 0 ≤ ⟪x, Q x⟫_ℝ := fun x ↦ by
    dsimp only [Q, Q₁, Q₂, Q₃]
    simp only [add_apply, InnerProductSpace.rankOne_apply, inner_add_right, real_inner_smul_right]
    simp_rw [real_inner_comm x]
    nlinarith [mul_self_nonneg ⟪x, φ 0⟫_ℝ, mul_self_nonneg ⟪x, φ 1⟫_ℝ, mul_self_nonneg ⟪x, e₂⟫_ℝ]
  have hQ_eig0 : Q (φ 0) = β 0 • φ 0 := by
    have hβ0 : β 0 = 1 := by norm_num [β]
    dsimp only [Q, Q₁, Q₂, Q₃]
    simp only [add_apply, InnerProductSpace.rankOne_apply, real_inner_self_eq_norm_sq, he0,
      one_pow, one_smul]
    rw [hβ0, one_smul, real_inner_comm (φ 0) (φ 1), h01, zero_smul, add_zero, he2_0, zero_smul,
      add_zero]
  have hQ_eig1 : Q (φ 1) = β 1 • φ 1 := by
    have hβ1 : β 1 = 1 / 2 := by norm_num [β]
    dsimp only [Q, Q₁, Q₂, Q₃]
    simp only [add_apply, InnerProductSpace.rankOne_apply, h01, zero_smul, zero_add,
      real_inner_self_eq_norm_sq, he1, one_pow, one_smul, he2_1, add_zero]; rw [hβ1]
  have hQ_eig : ∀ k : Fin 2, Q (φ k) = β k • φ k := Fin.forall_fin_two.2 ⟨hQ_eig0, hQ_eig1⟩
  have hβ_pos : ∀ k : Fin 2, 0 < β k := fun k ↦ by fin_cases k <;> norm_num [β]
  have hβ_nn : ∀ k : Fin 2, 0 ≤ β k := fun k ↦ (hβ_pos k).le
  have htr_β : truncatedTrace β = 3 / 2 := by
    rw [truncatedTrace_def, Fin.sum_univ_two]; norm_num [β]
  have hQ_trace : Q.operatorTrace = 7 / 4 := by
    rw [ContinuousLinearMap.operatorTrace_add_of_mem_traceClass
        (Submodule.add_mem _ hQ₁_tc hQ₂_tc) hQ₃_tc,
      ContinuousLinearMap.operatorTrace_add_of_mem_traceClass hQ₁_tc hQ₂_tc]
    simp only [ContinuousLinearMap.operatorTrace_rankOne, real_inner_smul_right, he2_self,
      real_inner_self_eq_norm_sq, he0, he1]; norm_num
  let ℰ := nonconvexCboObjective (φ 0); let grad := nonconvexCboGrad (φ 0)
  have hd := hasFDerivAt_nonconvexCboObjective (φ 0)
  have hosl : IsOneSidedLipschitzGrad 1 grad := isOneSidedLipschitzGrad_nonconvexCboGrad he0
  have hub : HasQuadUpperBound 3 ℰ grad := hasQuadUpperBound_nonconvexCboObjective he0
  have hnconv : ¬ ConvexOn ℝ Set.univ ℰ := not_convexOn_nonconvexCboObjective he0
  have hℰ_cont : Continuous ℰ := (contDiff_one_of_osl_of_quadUpperBound hd hosl hub).continuous
  obtain ⟨x_star, hx_star_mem, hx_star_nn, hx_star_all⟩ :=
    exists_global_minimizer_nonconvexCboObjective
  have hx_star_min : ∀ x ∈ activeSubspace φ, ℰ x_star ≤ ℰ x := fun x _ ↦ hx_star_all x
  let lam : ℝ := 2; let σ : ℝ := 1; let h : ℝ := 1 / 4; let ε : ℝ := 1 / 2
  have hh_pos : 0 < h := by norm_num [h]
  have hε₀ : 0 < ε := by norm_num [ε]
  have hε₁ : ε < 1 := by norm_num [ε]
  have hQ_param : σ ^ 2 * Q.operatorTrace < 2 * lam := by rw [hQ_trace]; norm_num [σ, lam]
  have hcontr : (1 - driftParam lam h) ^ 2 + noiseVarParam σ h β < 1 := by
    rw [driftParam_def, noiseVarParam_def, htr_β]; norm_num [lam, σ, h]
  let μ : Measure (ℕ → ℝ) := gaussProdMeasure
  let ℱ : Filtration ℕ inferInstance := gaussFiltration
  let ζ : ℕ → Fin 2 → (ℕ → ℝ) → ℝ := fun n k ω ↦ ω (4 + 2 * n + k.val)
  have hζ_meas : ∀ n k, StronglyMeasurable[ℱ (n + 1)] (ζ n k) := fun n k ↦
    (measurable_coord_lt (n := n + 1) (m := 4 + 2 * n + k.val)
      (by have := k.isLt; omega)).stronglyMeasurable
  have hζ_law : ∀ n k, HasLaw (ζ n k) (gaussianReal 0 1) μ := fun n k ↦
    hasLaw_coord (4 + 2 * n + k.val)
  have hζ_indep : ∀ n,
      Indep (MeasurableSpace.comap (fun ω k ↦ ζ n k ω) inferInstance) (ℱ n) μ := fun n ↦ by
    let S : Set ℕ := {4 + 2 * n, 4 + 2 * n + 1}; let T : Set ℕ := {m : ℕ | m < 4 + 2 * n}
    have hdisj : Disjoint S T := by
      rw [Set.disjoint_left]
      rintro m (rfl | rfl) hm <;> simp only [T, mem_ofPred_eq] at hm <;> omega
    have hind_ST : Indep (⨆ m ∈ S, coordMS m) (⨆ m ∈ T, coordMS m) μ :=
      indep_iSup_of_disjoint (fun m ↦ (measurable_pi_apply m).comap_le) iIndep_coordMS hdisj
    have hm_pi : @Measurable (ℕ → ℝ) (Fin 2 → ℝ) (⨆ m ∈ S, coordMS m) inferInstance
        (fun ω k ↦ ζ n k ω) := by
      let _ : MeasurableSpace (ℕ → ℝ) := ⨆ m ∈ S, coordMS m
      refine measurable_pi_iff.2 fun k ↦ ?_
      have hkS : 4 + 2 * n + k.val ∈ S := by fin_cases k <;> simp [S]
      exact (comap_measurable (f := fun ω : ℕ → ℝ ↦ ω (4 + 2 * n + k.val))).mono
        (le_biSup coordMS hkS) le_rfl
    exact indep_of_indep_of_le_left hind_ST hm_pi.comap_le
  let embed : ℝ → (Fin 2 → ℝ) → H₂ := fun s z ↦ x_star + s • (z 0 • φ 0 + z 1 • φ 1)
  let pairProj : Fin 2 → (ℕ → ℝ) → (Fin 2 → ℝ) := fun i ω k ↦ ω (2 * i.val + k.val)
  have hembed_cont : ∀ s : ℝ, Continuous (embed s) := fun s ↦ by dsimp only [embed]; fun_prop
  have hm_pair : ∀ i : Fin 2, Measurable (pairProj i) := fun i ↦
    measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _
  have hpair_map : ∀ i : Fin 2, μ.map (pairProj i) =
      Measure.infinitePi (fun _ : Fin 2 ↦ gaussianReal 0 1) := fun i ↦ by
    refine Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ ↦ gaussianReal 0 1) ?_
    intro a b hab; dsimp only at hab; exact Fin.ext (by omega)
  have hpair_indep : iIndepFun pairProj μ := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map hm_pair]; simp_rw [hpair_map]
    let f : Fin 2 × Fin 2 → ℕ := fun p ↦ 2 * p.1.val + p.2.val
    have hfinj : Function.Injective f := by
      rintro ⟨i₁, k₁⟩ ⟨i₂, k₂⟩ hab
      have := i₁.isLt; have := k₁.isLt; have := i₂.isLt; have := k₂.isLt
      dsimp only [f] at hab
      rw [Fin.ext (by omega : i₁.val = i₂.val), Fin.ext (by omega : k₁.val = k₂.val)]
    have hcomp : (fun (ω : ℕ → ℝ) (i : Fin 2) ↦ pairProj i ω) =
        (MeasurableEquiv.curry (Fin 2) (Fin 2) ℝ) ∘ (fun ω (p : Fin 2 × Fin 2) ↦ ω (f p)) := rfl
    rw [hcomp, ← Measure.map_map (MeasurableEquiv.curry (Fin 2) (Fin 2) ℝ).measurable
      (measurable_pi_iff.2 fun p ↦ measurable_pi_apply (f p)),
      Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ ↦ gaussianReal 0 1) hfinj,
      Measure.infinitePi_map_curry (fun _ _ ↦ gaussianReal 0 1)]
  let X₀_s : ℝ → Fin 2 → (ℕ → ℝ) → H₂ := fun s i ω ↦ embed s (pairProj i ω)
  let X_in_s : ℝ → (ℕ → ℝ) → H₂ := fun s ↦ X₀_s s 0
  have hφ_mem : ∀ k : Fin 2, φ k ∈ activeSubspace φ := fun k ↦
    mem_activeSubspace_iff.2 (Submodule.subset_span ⟨k, rfl⟩)
  have hX₀_s_props : ∀ s : ℝ, 0 < s →
      iIndepFun (X₀_s s) μ ∧ (∀ i, IdentDistrib (X₀_s s i) (X_in_s s) μ μ) ∧
      (∀ i, StronglyMeasurable[ℱ 0] (X₀_s s i)) ∧ (∀ i, MemLp (X₀_s s i) 2 μ) ∧
      (∀ i ω, X₀_s s i ω ∈ activeSubspace φ) ∧ pairDiameter (X₀_s s) μ = 4 * s ^ 2 ∧
      IsWellPrepared φ ℰ (ℰ x_star) (X_in_s s) μ := fun s _ ↦ by
    have hind : iIndepFun (X₀_s s) μ :=
      hpair_indep.comp (fun _ ↦ embed s) (fun _ ↦ (hembed_cont s).measurable)
    have hid : ∀ i : Fin 2, IdentDistrib (X₀_s s i) (X_in_s s) μ μ := fun i ↦
      (IdentDistrib.mk (hm_pair i).aemeasurable (hm_pair 0).aemeasurable
        ((hpair_map i).trans (hpair_map 0).symm)).comp (hembed_cont s).measurable
    have hsm0 : ∀ i : Fin 2, StronglyMeasurable[ℱ 0] (X₀_s s i) := fun i ↦ by
      have hp_m : @Measurable (ℕ → ℝ) (Fin 2 → ℝ) (ℱ 0) inferInstance (pairProj i) := by
        let _ : MeasurableSpace (ℕ → ℝ) := ℱ 0
        refine measurable_pi_iff.2 fun k ↦ measurable_coord_lt (n := 0) ?_
        have := i.isLt; have := k.isLt; omega
      exact ((hembed_cont s).measurable.comp hp_m).stronglyMeasurable
    have hL2 : ∀ i : Fin 2, MemLp (X₀_s s i) 2 μ := fun i ↦ by
      have hsmul : ∀ (m : ℕ) (v : H₂), MemLp (fun ω : ℕ → ℝ ↦ ω m • v) 2 μ := fun m v ↦
        ((memLp_coord m).norm.const_mul ‖v‖).mono'
          (((measurable_pi_apply m).smul measurable_const).aestronglyMeasurable)
          (Eventually.of_forall fun ω ↦ by rw [norm_smul, Real.norm_eq_abs, mul_comm])
      exact (memLp_const x_star).add (((hsmul (2 * i.val) (φ 0)).add
        (hsmul (2 * i.val + 1) (φ 1))).const_smul s)
    have hmem : ∀ i ω, X₀_s s i ω ∈ activeSubspace φ := fun _ _ ↦
      Submodule.add_mem _ hx_star_mem (Submodule.smul_mem _ s (Submodule.add_mem _
        (Submodule.smul_mem _ _ (hφ_mem 0)) (Submodule.smul_mem _ _ (hφ_mem 1))))
    have hcoord_diff_sq : ∀ m₁ m₂ : ℕ, m₁ ≠ m₂ → ∫ ω, (ω m₁ - ω m₂) ^ 2 ∂μ = 2 :=
      fun m₁ m₂ hne ↦ by
        have hind12 : (fun ω : ℕ → ℝ ↦ ω m₁) ⟂ᵢ[μ] (fun ω : ℕ → ℝ ↦ ω m₂) :=
          (iIndepFun_infinitePi (P := fun _ : ℕ ↦ gaussianReal 0 1) (X := fun _ x ↦ x)
            (fun _ ↦ measurable_id)).indepFun hne
        have hsq : ∀ m : ℕ, ∫ ω, ω m ^ 2 ∂μ = 1 := fun m ↦ by
          change ∫ ω, ((fun x : ℝ ↦ x ^ 2) ∘ (fun ω' : ℕ → ℝ ↦ ω' m)) ω ∂μ = 1
          rw [(hasLaw_coord m).integral_comp (f := fun x : ℝ ↦ x ^ 2) (by fun_prop),
            TauCeti.Probability.integral_sq_gaussianReal]; norm_num
        have hmul12 : ∫ ω, ω m₁ * ω m₂ ∂μ = 0 := by
          rw [hind12.integral_fun_mul_eq_mul_integral
              (measurable_pi_apply m₁).aestronglyMeasurable
              (measurable_pi_apply m₂).aestronglyMeasurable,
            (hasLaw_coord m₁).integral_eq, (hasLaw_coord m₂).integral_eq,
            integral_id_gaussianReal]; norm_num
        have h1_int : Integrable (fun ω : ℕ → ℝ ↦ ω m₁ ^ 2) μ := (memLp_coord m₁).integrable_sq
        have h2_int : Integrable (fun ω : ℕ → ℝ ↦ ω m₂ ^ 2) μ := (memLp_coord m₂).integrable_sq
        have hsum_int : Integrable (fun ω : ℕ → ℝ ↦ ω m₁ ^ 2 + ω m₂ ^ 2) μ := h1_int.add h2_int
        have hmul_int : Integrable (fun ω : ℕ → ℝ ↦ 2 * (ω m₁ * ω m₂)) μ :=
          (hind12.integrable_mul ((memLp_coord m₁).integrable one_le_two)
            ((memLp_coord m₂).integrable one_le_two)).const_mul 2
        simp_rw [show ∀ ω : ℕ → ℝ, (ω m₁ - ω m₂) ^ 2 = (ω m₁ ^ 2 + ω m₂ ^ 2) - 2 * (ω m₁ * ω m₂)
          from fun _ ↦ by ring]
        rw [integral_sub hsum_int hmul_int, integral_add h1_int h2_int, integral_const_mul,
          hsq m₁, hsq m₂, hmul12]; norm_num
    have hpair_int_ne : ∀ i j : Fin 2, i ≠ j →
        ∫ ω, ‖X₀_s s i ω - X₀_s s j ω‖ ^ 2 ∂μ = 4 * s ^ 2 := fun i j hij ↦ by
      have hv := Fin.val_ne_of_ne hij
      have hnorm_pt : ∀ ω : ℕ → ℝ, ‖X₀_s s i ω - X₀_s s j ω‖ ^ 2 =
          s ^ 2 * ((ω (2 * i.val) - ω (2 * j.val)) ^ 2 +
            (ω (2 * i.val + 1) - ω (2 * j.val + 1)) ^ 2) := fun ω ↦ by
        have hsub : X₀_s s i ω - X₀_s s j ω =
            (s * (ω (2 * i.val) - ω (2 * j.val))) • φ 0 +
              (s * (ω (2 * i.val + 1) - ω (2 * j.val + 1))) • φ 1 := by
          simp only [X₀_s, embed, pairProj, Fin.val_zero, Fin.val_one, add_zero]
          rw [add_sub_add_left_eq_sub, ← smul_sub, add_sub_add_comm, ← sub_smul, ← sub_smul,
            smul_add, smul_smul, smul_smul]
        rw [hsub, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          he0, he1, mul_one, mul_one, sq_abs, sq_abs, real_inner_smul_left,
          real_inner_smul_right, h01, mul_zero, mul_zero, mul_zero]; ring
      simp_rw [hnorm_pt]
      have hd1 : Integrable (fun ω : ℕ → ℝ ↦ (ω (2 * i.val) - ω (2 * j.val)) ^ 2) μ :=
        ((memLp_coord _).sub (memLp_coord _)).integrable_sq
      have hd2 : Integrable (fun ω : ℕ → ℝ ↦ (ω (2 * i.val + 1) - ω (2 * j.val + 1)) ^ 2) μ :=
        ((memLp_coord _).sub (memLp_coord _)).integrable_sq
      rw [integral_const_mul, integral_add hd1 hd2, hcoord_diff_sq _ _ (by omega),
        hcoord_diff_sq _ _ (by omega)]; ring
    have hdiam : pairDiameter (X₀_s s) μ = 4 * s ^ 2 := by
      refine le_antisymm ?_ ((hpair_int_ne 0 1 (by decide)).symm.le.trans
        (integral_norm_sub_sq_le_pairDiameter (X₀_s s) μ 0 1))
      rw [pairDiameter_def]; refine Finset.sup'_le _ _ fun p _ ↦ ?_
      by_cases hp : p.1 = p.2
      · simp only [hp, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, integral_zero]; positivity
      · exact (hpair_int_ne p.1 p.2 hp).le
    have hwp : IsWellPrepared φ ℰ (ℰ x_star) (X_in_s s) μ := by
      rw [isWellPrepared_iff]; intro δ hδ
      have hW_open : IsOpen {z : Fin 2 → ℝ | ℰ (embed s z) < ℰ x_star + δ} :=
        isOpen_lt (hℰ_cont.comp (hembed_cont s)) continuous_const
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.1 hW_open 0 (by simp [embed, hδ])
      let Box : Set (Fin 2 → ℝ) := Set.univ.pi fun _ : Fin 2 ↦ Ioo (-r) r
      have hBox_meas : MeasurableSet Box := MeasurableSet.univ_pi fun _ ↦ isOpen_Ioo.measurableSet
      have hpre_sub : pairProj 0 ⁻¹' Box ⊆
          {ω : ℕ → ℝ | X_in_s s ω ∈ energySublevelSet φ ℰ (ℰ x_star) δ} := fun ω hω ↦ by
        rw [mem_ofPred_eq, mem_energySublevelSet_iff]
        refine ⟨hmem 0 ω, (hr_sub ?_).le⟩
        rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hr_pos]
        intro k; rw [Real.norm_eq_abs, abs_lt]; exact hω k (mem_univ k)
      have hBox_pos : 0 < μ (pairProj 0 ⁻¹' Box) := by
        rw [← Measure.map_apply (hm_pair 0) hBox_meas, hpair_map 0,
          show Box = (↑(Finset.univ : Finset (Fin 2)) : Set (Fin 2)).pi
            (fun _ : Fin 2 ↦ Ioo (-r) r) by simp [Box],
          Measure.infinitePi_pi (fun _ : Fin 2 ↦ gaussianReal 0 1)
            (fun _ _ ↦ isOpen_Ioo.measurableSet), Fin.prod_univ_two]
        have hg_pos : 0 < gaussianReal 0 1 (Ioo (-r) r) :=
          gaussianReal_std_open_pos isOpen_Ioo ⟨0, by simp [hr_pos]⟩
        exact ENNReal.mul_pos hg_pos.ne' hg_pos.ne'
      exact hBox_pos.trans_le (measure_mono hpre_sub)
    exact ⟨hind, hid, hsm0, hL2, hmem, hdiam, hwp⟩
  have hlogε_pos : 0 < -Real.log ε := neg_pos.2 (Real.log_neg hε₀ hε₁)
  set α : ℝ := 2 * (-Real.log ε + 1) / η
  have hα_pos : 0 < α := by positivity
  have hpen_lt : -Real.log ε / α < η / 2 := by
    rw [div_lt_iff₀ hα_pos]; linarith [div_mul_cancel₀ (2 * (-Real.log ε + 1)) hη.ne']
  let sSeq : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 1)
  have hsSeq_pos : ∀ m : ℕ, 0 < sSeq m := fun m ↦ by dsimp only [sSeq]; positivity
  have hsSeq_lim : Tendsto sSeq atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let ISeq : ℕ → ℝ := fun m ↦ ∫ ω, Real.exp (-α * (ℰ (X_in_s (sSeq m) ω) - ℰ x_star)) ∂μ
  have hcont_g : Continuous fun x : H₂ ↦ Real.exp (-α * (ℰ x - ℰ x_star)) :=
    Real.continuous_exp.comp (continuous_const.mul (hℰ_cont.sub continuous_const))
  have hISeq_lim : Tendsto ISeq atTop (𝓝 1) := by
    rw [show (1 : ℝ) = ∫ _ : ℕ → ℝ, (1 : ℝ) ∂μ by
      rw [integral_const, probReal_univ, smul_eq_mul, one_mul]]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun m ↦ (hcont_g.comp_stronglyMeasurable
        (((hX₀_s_props (sSeq m) (hsSeq_pos m)).2.2.1 0).mono (ℱ.le 0))).aestronglyMeasurable)
      (integrable_const _) (fun m ↦ Eventually.of_forall fun ω ↦ ?_)
      (Eventually.of_forall fun ω ↦ ?_)
    · rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.2 (by nlinarith [hx_star_all (X_in_s (sSeq m) ω)])
    · have hsmul : Tendsto (fun m ↦ sSeq m • (pairProj 0 ω 0 • φ 0 + pairProj 0 ω 1 • φ 1))
          atTop (𝓝 0) := by
        simpa only [zero_smul] using
          hsSeq_lim.smul_const (pairProj 0 ω 0 • φ 0 + pairProj 0 ω 1 • φ 1)
      have hX_lim : Tendsto (fun m ↦ X_in_s (sSeq m) ω) atTop (𝓝 x_star) := by
        dsimp only [X_in_s, X₀_s, embed]; simpa only [add_zero] using tendsto_const_nhds.add hsmul
      exact (by simp : Real.exp (-α * (ℰ x_star - ℰ x_star)) = 1) ▸
        (hcont_g.tendsto x_star).comp hX_lim
  have herr_seq_lim : Tendsto (fun m ↦ -Real.log ε / α - (1 / α) * Real.log (ISeq m))
      atTop (𝓝 (-Real.log ε / α)) := by
    have hlog_lim : Tendsto (fun m ↦ Real.log (ISeq m)) atTop (𝓝 0) :=
      Real.log_one ▸ ((Real.continuousAt_log one_ne_zero).tendsto.comp hISeq_lim)
    simpa only [mul_zero, sub_zero] using tendsto_const_nhds.sub (hlog_lim.const_mul (1 / α))
  set Bcoeff : ℝ := ((2 * driftParam lam h * 1 +
      3 * (driftParam lam h ^ 2 + noiseVarParam σ h β)) * α) /
    (2 * (1 - ((1 - driftParam lam h) ^ 2 + noiseVarParam σ h β)))
  have hrhs_seq_lim : Tendsto (fun m ↦ Bcoeff * ((2 : ℝ) * (4 * sSeq m ^ 2))) atTop (𝓝 0) := by
    have hsq0 : Tendsto (fun m ↦ sSeq m ^ 2) atTop (𝓝 0) := by
      simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using hsSeq_lim.pow 2
    simpa only [mul_zero] using ((hsq0.const_mul (4 : ℝ)).const_mul (2 : ℝ)).const_mul Bcoeff
  have hlhs_seq_lim : Tendsto (fun m ↦ (1 - ε) * ISeq m) atTop (𝓝 (1 - ε)) := by
    simpa only [mul_one] using hISeq_lim.const_mul (1 - ε)
  obtain ⟨m₀, hm1, hm2, hm3⟩ := (((tendsto_order.1 herr_seq_lim).2 η (by linarith)).and
    (((tendsto_order.1 hrhs_seq_lim).2 ((1 - ε) / 2) (by norm_num [ε])).and
      ((tendsto_order.1 hlhs_seq_lim).1 ((1 - ε) / 2) (by norm_num [ε])))).exists
  set s₀ : ℝ := sSeq m₀
  obtain ⟨hind₀, hid₀, hsm₀, hL2₀, hmem₀, hdiam₀, hwp₀⟩ := hX₀_s_props s₀ (hsSeq_pos m₀)
  have hdiam₀_pos : 0 < pairDiameter (X₀_s s₀) μ := by rw [hdiam₀]; positivity
  have hinit₀ : (((2 * driftParam lam h * 1 +
        3 * (driftParam lam h ^ 2 + noiseVarParam σ h β)) * α * Real.exp (-α * ℰ x_star)) /
      (2 * (1 - ((1 - driftParam lam h) ^ 2 + noiseVarParam σ h β)))) *
      ((2 : ℝ) * pairDiameter (X₀_s s₀) μ) ≤
      (1 - ε) * ∫ ω, Real.exp (-α * ℰ (X_in_s s₀ ω)) ∂μ := by
    have hmul_exp := mul_le_mul_of_nonneg_right
      (show Bcoeff * ((2 : ℝ) * pairDiameter (X₀_s s₀) μ) ≤ (1 - ε) * ISeq m₀ by
        rw [hdiam₀]; exact (hm2.trans hm3).le)
      (Real.exp_pos (-α * ℰ x_star)).le
    have hL : Bcoeff * ((2 : ℝ) * pairDiameter (X₀_s s₀) μ) * Real.exp (-α * ℰ x_star) =
        (((2 * driftParam lam h * 1 + 3 * (driftParam lam h ^ 2 + noiseVarParam σ h β)) *
            α * Real.exp (-α * ℰ x_star)) /
          (2 * (1 - ((1 - driftParam lam h) ^ 2 + noiseVarParam σ h β)))) *
          ((2 : ℝ) * pairDiameter (X₀_s s₀) μ) := by dsimp only [Bcoeff]; ring
    have hR : (1 - ε) * ISeq m₀ * Real.exp (-α * ℰ x_star) =
        (1 - ε) * ∫ ω, Real.exp (-α * ℰ (X_in_s s₀ ω)) ∂μ := by
      dsimp only [ISeq, s₀]; rw [mul_assoc, ← integral_mul_const]; congr 1
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      dsimp only; rw [← Real.exp_add]; congr 1; ring
    rwa [hL, hR] at hmul_exp
  obtain ⟨X_inf, hX_inf_sm, hX_inf_L2, hX_inf_mem, hX_inf_ae, _, hlb_inf, hub_inf⟩ :=
    exists_consensus_limit_with_error_estimate (N := 2) zero_le_one (by norm_num) hh_pos
      hβ_nn hcontr hφ hd hosl hub hx_star_min hε₀ hα_pos hsm₀ hL2₀ hmem₀ hid₀ hζ_meas hζ_law
      hζ_indep hinit₀
  refine ⟨φ, Q, β, ℰ, grad, x_star, lam, σ, h, ε, α, μ, ℱ, X₀_s s₀, X_in_s s₀, ζ,
    hφ, hQ_tc, hQ_pos, hQ_eig, hβ_pos, ?_, hnconv, hd, hosl, hub, hx_star_mem, hx_star_nn,
    hx_star_min, hh_pos, hε₀, hε₁, hα_pos, hQ_param, hcontr, inferInstance, hind₀, hid₀,
    hsm₀, hL2₀, hmem₀, hdiam₀_pos, hwp₀, hζ_meas, hζ_law, hζ_indep, hinit₀, hm1,
    ⟨X_inf, hX_inf_sm, hX_inf_L2, hX_inf_mem, hX_inf_ae, hlb_inf, hub_inf.trans_lt hm1⟩⟩
  rw [htr_β, hQ_trace]; norm_num
end InfiniteDimensionalWitness
end Papers.arxiv_2608_23066
