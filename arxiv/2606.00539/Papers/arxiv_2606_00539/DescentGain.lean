module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boao Kong, Weichen Jia, Engao Zhang,
   Guohong Li, Yonghan Dong, Yao Wang, Yaoyuan Wang, Yunke Peng, Kun Yuan, "GNMR: Runtime
   Stability Control for Low-Precision Large Language Model Training", arXiv:2606.00539 (v1),
   https://arxiv.org/abs/2606.00539v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.ConditionalProbability
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Papers.arxiv_2606_00539.Defs

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Measure.Real
import TauCeti.MeasureTheory.Function.L2Space

/-!
# One-Step Smoothness Envelope and Bound-Level Descent Gain

This module formalizes the one-step smoothness upper bound under operator-wise perturbation
envelopes, the active-set bound-level gain identity, the selected-risk persistence lower bound,
the main bound-level descent-gain theorem for budgeted selective recovery, and the zero-mean
variance-gap special case from Kong et al., *GNMR: Runtime Stability Control for Low-Precision
Large Language Model Training* (`arXiv:2606.00539v1`).

## Main declarations

- `Papers.arxiv_2606_00539.remark_penalty_parameterization_linear`,
  `Papers.arxiv_2606_00539.remark_penalty_parameterization_condExp`,
  `Papers.arxiv_2606_00539.remark_penalty_parameterization_quadratic`: Cauchy–Schwarz, gradient
  norm, and Young bounds for the bias and mixed/quadratic terms in the perturbation envelope
  parameterization.
- `Papers.arxiv_2606_00539.lemma_smoothness_envelope`,
  `Papers.arxiv_2606_00539.lemma_smoothness_envelope_of_hasLipschitzGrad`: conditional one-step
  smoothness upper bound $\mathbb{E}[\mathcal{L}(\theta_{s+1}) \mid \mathcal{F}_s] \le
  \bar{\mathcal{U}}_s(\mathcal{A}_s)$ under $L$-smoothness, zero-mean bounded-variance stochastic
  gradient noise, and the operator-wise perturbation envelope.
- `Papers.arxiv_2606_00539.lemma_active_set_gain`,
  `Papers.arxiv_2606_00539.lemma_active_set_gain_of_subset`: algebraic bound-level gain identity
  comparing active recovery set $\mathcal{A}_s$ against the always-low-cost baseline.
- `Papers.arxiv_2606_00539.lemma_selected_persistence_bound`: per-unit expected recovery-gap
  lower bound under lock/selection inclusion $\mathcal{S}_t \subseteq \mathcal{A}_{t+1}$ and
  selected-risk persistence.
- `Papers.arxiv_2606_00539.theorem_op_descent_gain_expected`,
  `Papers.arxiv_2606_00539.theorem_op_descent_gain_main`,
  `Papers.arxiv_2606_00539.theorem_op_descent_gain_from_smoothness`: bound-level gain identity,
  expected next-step gain lower bound, and end-to-end smoothness-envelope synthesis summed over
  recoverable units $\mathcal{B}_{\mathrm{rec}}$.
- `Papers.arxiv_2606_00539.lemma_variance_gap_envelope_special_case`,
  `Papers.arxiv_2606_00539.lemma_variance_gap_special_case`,
  `Papers.arxiv_2606_00539.lemma_variance_gap_condExp`: reduction of the bias-plus-second-moment
  perturbation envelope and recovery gap to the pure variance-gap model under zero-mean
  perturbations and $\Gamma_b = 1$.
- `Papers.arxiv_2606_00539.exists_nontrivial_descent_gain_witness`: concrete joint non-vacuity
  witness on `EuclideanSpace ℝ (Fin 2)` and a two-point uniform probability space achieving
  strictly positive expected descent gain.

## Source correspondence

- `main.tex` (`arXiv:2606.00539v1`): Section 4
  (`section: theoretical`, `thm:op-descent-gain-main`), Appendix C.1 (`appendix: assumptions`,
  `ass:smooth-partial-NP`, `ass:sgd_noise`, `ass:perturbation_envelope`,
  `rem:penalty_parameterization`, `eq:linear-envelope-bound`, `ass:persist`, `rem:maxO_budget`),
  and Appendix C.2 (`sec:the_part2`, `lem:smoothness_envelope`, `eq:smoothness-envelope-bound`,
  `eq:surrogate-upper-bound-property`, `lem:active_set_gain`, `eq:bound_gain_identity`,
  `lem:selected_persistence_bound`, `eq:selected-persistence-bound`,
  `eq:budgeted_persistence_gain`, `lem:variance_gap_special_case`,
  `eq:variance-gap-envelope-special-case`, `eq:variance-gap-special-case`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_00539

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory RealInnerProductSpace

section PenaltyParameterization

/-- If `0 ≤ η` and `‖grad θ‖ ≤ G`, then `η * ‖grad θ‖ * ‖v‖ ≤ η * G * ‖v‖`. -/
theorem remark_penalty_parameterization_linear {Θ E : Type*} [SeminormedAddCommGroup Θ]
    [SeminormedAddCommGroup E] (grad : Θ → Θ) (θ : Θ) {η G : ℝ} (v : E)
    (hη : 0 ≤ η) (hG : ‖grad θ‖ ≤ G) :
    η * ‖grad θ‖ * ‖v‖ ≤ η * G * ‖v‖ :=
  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG hη) (norm_nonneg v)

/-- Pointwise Cauchy–Schwarz and gradient-norm upper bounds on the conditional bias contribution
`-η * ⟪grad (θ ω), μ[e | m] ω⟫ ≤ η * ‖grad (θ ω)‖ * ‖μ[e | m] ω‖ ≤ η * G ω * ‖μ[e | m] ω‖`
for `0 ≤ η` and `‖grad (θ ω)‖ ≤ G ω`. -/
theorem remark_penalty_parameterization_condExp {Θ Ω : Type*} [NormedAddCommGroup Θ]
    [InnerProductSpace ℝ Θ] {m mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    (grad : Θ → Θ) (θ : Ω → Θ) (G : Ω → ℝ) (e : Ω → Θ) {η : ℝ}
    (hη : 0 ≤ η) (hG : ∀ ω, ‖grad (θ ω)‖ ≤ G ω) (ω : Ω) :
    -η * ⟪grad (θ ω), μ[e | m] ω⟫ ≤ η * ‖grad (θ ω)‖ * ‖μ[e | m] ω‖ ∧
      η * ‖grad (θ ω)‖ * ‖μ[e | m] ω‖ ≤ η * G ω * ‖μ[e | m] ω‖ := by
  refine ⟨?_, remark_penalty_parameterization_linear grad (θ ω) (μ[e | m] ω) hη (hG ω)⟩
  have hcs : -⟪grad (θ ω), μ[e | m] ω⟫ ≤ ‖grad (θ ω)‖ * ‖μ[e | m] ω‖ := by
    have h := real_inner_le_norm (-grad (θ ω)) (μ[e | m] ω)
    simpa [inner_neg_left, norm_neg] using h
  have hmul := mul_le_mul_of_nonneg_left hcs hη
  linarith

/-- Young and Cauchy–Schwarz separation of the mixed stochastic-gradient term and quadratic
perturbation term in the smoothness remainder: for `0 ≤ L`,
`L * η ^ 2 * ⟪g, r⟫ + (L * η ^ 2 / 2) * ‖r‖ ^ 2 ≤ (L * η ^ 2 / 2) * ‖g‖ ^ 2 + L * η ^ 2 * ‖r‖ ^ 2`.
-/
theorem remark_penalty_parameterization_quadratic {Θ : Type*} [NormedAddCommGroup Θ]
    [InnerProductSpace ℝ Θ] {L η : ℝ} (hL : 0 ≤ L) (g r : Θ) :
    L * η ^ 2 * ⟪g, r⟫ + (L * η ^ 2 / 2) * ‖r‖ ^ 2 ≤
      (L * η ^ 2 / 2) * ‖g‖ ^ 2 + L * η ^ 2 * ‖r‖ ^ 2 := by
  have hcoef : 0 ≤ L * η ^ 2 := mul_nonneg hL (sq_nonneg η)
  have hcs : ⟪g, r⟫ ≤ ‖g‖ * ‖r‖ := real_inner_le_norm g r
  have hyoung := two_mul_le_add_sq ‖g‖ ‖r‖
  have hmixed : ⟪g, r⟫ ≤ (‖g‖ ^ 2 + ‖r‖ ^ 2) / 2 := by linarith
  have hmul := mul_le_mul_of_nonneg_left hmixed hcoef
  linarith

end PenaltyParameterization

section SmoothnessEnvelope

/-- Pointwise expansion of the quadratic smoothness bound along the perturbed stochastic gradient
step `θ - η • (f + ξ + r)` into ideal SGD terms and path-dependent perturbation terms. -/
private lemma smoothness_step_decomp {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ]
    {loss : Θ → ℝ} {grad : Θ → Θ} {L η : ℝ}
    (hSmooth : ∀ x y : Θ, loss y ≤ loss x + ⟪grad x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2)
    (θ ξ r : Θ) :
    loss (θ - η • (grad θ + ξ + r)) ≤
      (loss θ - η * (1 - L * η / 2) * ‖grad θ‖ ^ 2 +
          (L * η ^ 2 - η) * ⟪grad θ, ξ⟫ + (L * η ^ 2 / 2) * ‖ξ‖ ^ 2) +
        (-η * ⟪grad θ, r⟫ + L * η ^ 2 * ⟪grad θ + ξ, r⟫ + (L * η ^ 2 / 2) * ‖r‖ ^ 2) := by
  set f := grad θ
  set g := f + ξ
  set gTilde := g + r
  have hstep := hSmooth θ (θ - η • gTilde)
  have hdiff : θ - η • gTilde - θ = -(η • gTilde) := by abel
  have hinner : ⟪f, θ - η • gTilde - θ⟫ = -η * ⟪f, gTilde⟫ := by
    rw [hdiff, inner_neg_right, real_inner_smul_right]
    ring
  have hnorm : L / 2 * ‖θ - η • gTilde - θ‖ ^ 2 = (L * η ^ 2 / 2) * ‖gTilde‖ ^ 2 := by
    rw [hdiff, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hfgTilde : ⟪f, gTilde⟫ = ‖f‖ ^ 2 + ⟪f, ξ⟫ + ⟪f, r⟫ := by
    dsimp only [gTilde, g]
    rw [inner_add_right, inner_add_right, real_inner_self_eq_norm_sq]
  have hngTilde : ‖gTilde‖ ^ 2 = ‖g‖ ^ 2 + 2 * ⟪g, r⟫ + ‖r‖ ^ 2 := norm_add_sq_real g r
  have hng : ‖g‖ ^ 2 = ‖f‖ ^ 2 + 2 * ⟪f, ξ⟫ + ‖ξ‖ ^ 2 := norm_add_sq_real f ξ
  rw [hinner, hnorm, hfgTilde, hngTilde, hng] at hstep
  linarith

/-- One-step conditional smoothness upper bound with perturbation envelope: if `loss` satisfies
the quadratic `L`-smoothness upper bound with `0 ≤ L`, the step-`s` objective and gradient are
`m`-a.e. strongly measurable, the stochastic noise `ξ` has zero conditional mean and conditional
second moment at most `σ ^ 2`, and the path-dependent perturbation `r` satisfies the conditional
perturbation envelope bound, then `μ[fun ω' ↦ loss (θ ω' - η • (grad (θ ω') + ξ ω' + r ω')) | m]`
is bounded almost everywhere by `surrogateUpperBound` with shared ideal term `surrogateIdealTerm`.
-/
theorem lemma_smoothness_envelope {Θ Ω ι α : Type*} [NormedAddCommGroup Θ]
    [InnerProductSpace ℝ Θ] [CompleteSpace Θ] {m mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hm : m ≤ mΩ) {loss : Θ → ℝ} {grad : Θ → Θ} {L η σ : ℝ}
    (B : Finset ι) (A : Ω → Finset ι) (eLow eRec : ι → α → ℝ) (ρ : Ω → ι → α)
    {θ ξ r : Ω → Θ} (hL_nonneg : 0 ≤ L)
    (hSmooth : ∀ x y : Θ, loss y ≤ loss x + ⟪grad x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2)
    (hLoss_meas : AEStronglyMeasurable[m] (fun ω ↦ loss (θ ω)) μ)
    (hGrad_meas : AEStronglyMeasurable[m] (fun ω ↦ grad (θ ω)) μ)
    (hLoss_int : Integrable (fun ω ↦ loss (θ ω)) μ)
    (hLossNext_int : Integrable (fun ω ↦ loss (θ ω - η • (grad (θ ω) + ξ ω + r ω))) μ)
    (hGrad_lp : MemLp (fun ω ↦ grad (θ ω)) 2 μ) (hξ_lp : MemLp ξ 2 μ) (hr_lp : MemLp r 2 μ)
    (hξ_zero : μ[ξ | m] =ᵐ[μ] 0)
    (hξ_var : ∀ᵐ ω ∂μ, μ[fun ω' ↦ ‖ξ ω'‖ ^ 2 | m] ω ≤ σ ^ 2)
    (hEnv : ∀ᵐ ω ∂μ,
      μ[fun ω' ↦ -η * ⟪grad (θ ω'), r ω'⟫ + L * η ^ 2 * ⟪grad (θ ω') + ξ ω', r ω'⟫ +
        (L * η ^ 2 / 2) * ‖r ω'‖ ^ 2 | m] ω ≤
        surrogatePathPenalty B (A ω) eLow eRec (ρ ω)) :
    ∀ᵐ ω ∂μ, μ[fun ω' ↦ loss (θ ω' - η • (grad (θ ω') + ξ ω' + r ω')) | m] ω ≤
      surrogateUpperBound (surrogateIdealTerm loss grad L η σ (θ ω)) B (A ω) eLow eRec (ρ ω) := by
  let f : Ω → Θ := fun ω ↦ grad (θ ω)
  let base : Ω → ℝ := fun ω ↦ loss (θ ω) - η * (1 - L * η / 2) * ‖f ω‖ ^ 2
  let cross : Ω → ℝ := fun ω ↦ (L * η ^ 2 - η) * ⟪f ω, ξ ω⟫
  let quadξ : Ω → ℝ := fun ω ↦ (L * η ^ 2 / 2) * ‖ξ ω‖ ^ 2
  let ideal : Ω → ℝ := fun ω ↦ base ω + cross ω + quadξ ω
  let rem : Ω → ℝ := fun ω ↦
    -η * ⟪f ω, r ω⟫ + L * η ^ 2 * ⟪f ω + ξ ω, r ω⟫ + (L * η ^ 2 / 2) * ‖r ω‖ ^ 2
  have hf_sq_int : Integrable (fun ω ↦ ‖f ω‖ ^ 2) μ := hGrad_lp.norm.integrable_sq
  have hξ_sq_int : Integrable (fun ω ↦ ‖ξ ω‖ ^ 2) μ := hξ_lp.norm.integrable_sq
  have hr_sq_int : Integrable (fun ω ↦ ‖r ω‖ ^ 2) μ := hr_lp.norm.integrable_sq
  have hfξ_int : Integrable (fun ω ↦ ⟪f ω, ξ ω⟫) μ := hGrad_lp.integrable_inner hξ_lp
  have hfr_int : Integrable (fun ω ↦ ⟪f ω, r ω⟫) μ := hGrad_lp.integrable_inner hr_lp
  have hgr_int : Integrable (fun ω ↦ ⟪f ω + ξ ω, r ω⟫) μ :=
    (hGrad_lp.add hξ_lp).integrable_inner hr_lp
  have hbase_int : Integrable base μ := hLoss_int.sub (hf_sq_int.const_mul _)
  have hcross_int : Integrable cross μ := hfξ_int.const_mul _
  have hquadξ_int : Integrable quadξ μ := hξ_sq_int.const_mul _
  have hideal_int : Integrable ideal μ := (hbase_int.add hcross_int).add hquadξ_int
  have hrem_int : Integrable rem μ :=
    ((hfr_int.const_mul _).add (hgr_int.const_mul _)).add (hr_sq_int.const_mul _)
  have hmono : μ[fun ω' ↦ loss (θ ω' - η • (f ω' + ξ ω' + r ω')) | m] ≤ᵐ[μ]
      μ[ideal + rem | m] :=
    condExp_mono hLossNext_int (hideal_int.add hrem_int)
      (Eventually.of_forall fun ω ↦ smoothness_step_decomp hSmooth (θ ω) (ξ ω) (r ω))
  have hadd_top := condExp_add hideal_int hrem_int m
  have hadd_ideal1 := condExp_add (hbase_int.add hcross_int) hquadξ_int m
  have hadd_ideal2 := condExp_add hbase_int hcross_int m
  have hnorm_sq_meas : AEStronglyMeasurable[m] (fun ω ↦ ‖f ω‖ ^ 2) μ :=
    (continuous_norm.pow 2).comp_aestronglyMeasurable hGrad_meas
  have hbase_meas : AEStronglyMeasurable[m] base μ :=
    hLoss_meas.sub (hnorm_sq_meas.const_mul (η * (1 - L * η / 2)))
  have hbase_ce : μ[base | m] =ᵐ[μ] base :=
    condExp_of_aestronglyMeasurable' hm hbase_meas hbase_int
  have hξ_int : Integrable ξ μ := hξ_lp.integrable one_le_two
  have hbilin : μ[fun ω ↦ ⟪f ω, ξ ω⟫ | m] =ᵐ[μ] fun ω ↦ ⟪f ω, μ[ξ | m] ω⟫ :=
    condExp_bilin_of_aestronglyMeasurable_left (innerSL ℝ) hGrad_meas hfξ_int hξ_int
  have hcross_smul : μ[cross | m] =ᵐ[μ] (L * η ^ 2 - η) • μ[fun ω ↦ ⟪f ω, ξ ω⟫ | m] :=
    condExp_smul (L * η ^ 2 - η) (fun ω ↦ ⟪f ω, ξ ω⟫) m
  have hquadξ_smul : μ[quadξ | m] =ᵐ[μ] (L * η ^ 2 / 2) • μ[fun ω ↦ ‖ξ ω‖ ^ 2 | m] :=
    condExp_smul (L * η ^ 2 / 2) (fun ω ↦ ‖ξ ω‖ ^ 2) m
  have hcoef_nonneg : 0 ≤ L * η ^ 2 / 2 := by positivity
  filter_upwards [hmono, hadd_top, hadd_ideal1, hadd_ideal2, hbase_ce, hcross_smul, hbilin,
    hξ_zero, hquadξ_smul, hξ_var, hEnv] with ω hmono_ω htop_ω hid1_ω hid2_ω hbase_ω
    hcross_ω hbilin_ω hξ0_ω hquad_ω hvar_ω henv_ω
  rw [surrogateUpperBound_def, surrogateIdealTerm_def]
  have hcross_zero : μ[cross | m] ω = 0 := by
    rw [hcross_ω, Pi.smul_apply, smul_eq_mul, hbilin_ω, hξ0_ω, Pi.zero_apply, inner_zero_right,
      mul_zero]
  have hquad_le : μ[quadξ | m] ω ≤ (L * η ^ 2 / 2) * σ ^ 2 := by
    rw [hquad_ω, Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left hvar_ω hcoef_nonneg
  have hideal_le : μ[ideal | m] ω ≤
      loss (θ ω) - η * (1 - L * η / 2) * ‖grad (θ ω)‖ ^ 2 + (L * η ^ 2 / 2) * σ ^ 2 := by
    have h1 : μ[ideal | m] ω = μ[base | m] ω + μ[cross | m] ω + μ[quadξ | m] ω := by
      change μ[(base + cross) + quadξ | m] ω = _
      rw [hid1_ω, Pi.add_apply, hid2_ω, Pi.add_apply]
    rw [h1, hbase_ω, hcross_zero, add_zero]
    dsimp only [base, f]
    linarith
  have hsplit : μ[ideal + rem | m] ω = μ[ideal | m] ω + μ[rem | m] ω := htop_ω
  linarith

/-- Specialization of `lemma_smoothness_envelope` to coordinate-free `L`-smooth objectives
`TauCeti.HasLipschitzGrad L loss grad` and `m`-strongly measurable parameter state `θ`. -/
theorem lemma_smoothness_envelope_of_hasLipschitzGrad {Θ Ω ι α : Type*}
    [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] (hm : m ≤ mΩ)
    {loss : Θ → ℝ} {grad : Θ → Θ} {L η σ : ℝ} (B : Finset ι) (A : Ω → Finset ι)
    (eLow eRec : ι → α → ℝ) (ρ : Ω → ι → α) {θ ξ r : Ω → Θ}
    (hSmooth : TauCeti.HasLipschitzGrad L loss grad) (hθ_meas : StronglyMeasurable[m] θ)
    (hLoss_int : Integrable (fun ω ↦ loss (θ ω)) μ)
    (hLossNext_int : Integrable (fun ω ↦ loss (θ ω - η • (grad (θ ω) + ξ ω + r ω))) μ)
    (hGrad_lp : MemLp (fun ω ↦ grad (θ ω)) 2 μ) (hξ_lp : MemLp ξ 2 μ) (hr_lp : MemLp r 2 μ)
    (hξ_zero : μ[ξ | m] =ᵐ[μ] 0)
    (hξ_var : ∀ᵐ ω ∂μ, μ[fun ω' ↦ ‖ξ ω'‖ ^ 2 | m] ω ≤ σ ^ 2)
    (hEnv : ∀ᵐ ω ∂μ,
      μ[fun ω' ↦ -η * ⟪grad (θ ω'), r ω'⟫ + L * η ^ 2 * ⟪grad (θ ω') + ξ ω', r ω'⟫ +
        (L * η ^ 2 / 2) * ‖r ω'‖ ^ 2 | m] ω ≤
        surrogatePathPenalty B (A ω) eLow eRec (ρ ω)) :
    ∀ᵐ ω ∂μ, μ[fun ω' ↦ loss (θ ω' - η • (grad (θ ω') + ξ ω' + r ω')) | m] ω ≤
      surrogateUpperBound (surrogateIdealTerm loss grad L η σ (θ ω)) B (A ω) eLow eRec (ρ ω) :=
  lemma_smoothness_envelope hm B A eLow eRec ρ hSmooth.nonneg
    hSmooth.apply_le_add_inner_add_div_norm_sq
    (hSmooth.continuous.comp_stronglyMeasurable hθ_meas).aestronglyMeasurable
    (hSmooth.continuous_grad.comp_stronglyMeasurable hθ_meas).aestronglyMeasurable
    hLoss_int hLossNext_int hGrad_lp hξ_lp hr_lp hξ_zero hξ_var hEnv

end SmoothnessEnvelope

section ActiveSetGain

/-- Active-set bound-level gain identity: the difference between the always-low-cost surrogate
upper bound and the active-recovery surrogate upper bound equals the indicator-weighted sum of
per-unit recovery gaps over `B`. -/
theorem lemma_active_set_gain {ι α : Type*} (u0 : ℝ) (B A : Finset ι)
    (eLow eRec : ι → α → ℝ) (ρ : ι → α) :
    surrogateGain u0 B A eLow eRec ρ =
      ∑ b ∈ B, (A : Set ι).indicator (fun b' ↦ recoveryGap eLow eRec b' (ρ b')) b := by
  rw [surrogateGain_def, surrogateAlwaysLow_def, surrogateUpperBound_def, surrogatePathPenalty_def]
  have hcancel : (u0 + ∑ b ∈ B, eLow b (ρ b)) -
      (u0 + ∑ b ∈ B, ((A : Set ι).indicator (fun b' ↦ eRec b' (ρ b')) b +
        (A : Set ι)ᶜ.indicator (fun b' ↦ eLow b' (ρ b')) b)) =
      ∑ b ∈ B, (eLow b (ρ b) - ((A : Set ι).indicator (fun b' ↦ eRec b' (ρ b')) b +
        (A : Set ι)ᶜ.indicator (fun b' ↦ eLow b' (ρ b')) b)) := by
    rw [add_sub_add_left_eq_sub, ← sum_sub_distrib]
  rw [hcancel]
  refine sum_congr rfl fun b _ ↦ ?_
  by_cases hb : b ∈ (A : Set ι)
  · simp [hb, recoveryGap_def]
  · simp [hb]

/-- When `A ⊆ B`, the bound-level gain `surrogateGain u0 B A eLow eRec ρ` simplifies to the sum
of recovery gaps over the active recovery set `A`. -/
theorem lemma_active_set_gain_of_subset {ι α : Type*} (u0 : ℝ) {B A : Finset ι}
    (hAB : A ⊆ B) (eLow eRec : ι → α → ℝ) (ρ : ι → α) :
    surrogateGain u0 B A eLow eRec ρ = ∑ b ∈ A, recoveryGap eLow eRec b (ρ b) := by
  classical
  rw [lemma_active_set_gain, ← sum_subset hAB]
  · refine sum_congr rfl fun b hb ↦ ?_
    have hb' : b ∈ (A : Set ι) := hb
    simp [hb']
  · intro b _ hbA
    have hb' : b ∉ (A : Set ι) := hbA
    simp [hb']

end ActiveSetGain

section SelectedPersistence

/-- Selected-risk persistence lower bound for a single unit `b`: if `S ω ⊆ A_next ω` for all `ω`,
the conditional probability that `τ ≤ ρNext ω` given `b ∈ S ω` is at least `π` whenever
`0 < μ.real {ω | b ∈ S ω}`, and `recoveryGap eLow eRec b` satisfies the threshold lower envelope
`(Ici τ).indicator (fun _ ↦ recoveryGap eLow eRec b τ) x ≤ recoveryGap eLow eRec b x` with
`0 ≤ recoveryGap eLow eRec b τ`, then `μ.real {ω | b ∈ S ω} * π * recoveryGap eLow eRec b τ`
lower-bounds the expected active recovery gain of unit `b` at the next step. -/
theorem lemma_selected_persistence_bound {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {eLow eRec : ι → ℝ → ℝ} {b : ι} {S A_next : Ω → Finset ι}
    {ρNext : Ω → ℝ} {τ π : ℝ} (hSA : ∀ ω, S ω ⊆ A_next ω)
    (hS_meas : MeasurableSet {ω | b ∈ S ω}) (hτ_meas : MeasurableSet {ω | τ ≤ ρNext ω})
    (hInt : Integrable ({ω | b ∈ A_next ω}.indicator
      (fun ω ↦ recoveryGap eLow eRec b (ρNext ω))) μ)
    (hPersist : 0 < μ.real {ω | b ∈ S ω} →
      π ≤ (cond μ {ω | b ∈ S ω}).real {ω | τ ≤ ρNext ω})
    (hGapNonneg : 0 ≤ recoveryGap eLow eRec b τ)
    (hGapEnv : ∀ x : ℝ,
      (Ici τ).indicator (fun _ ↦ recoveryGap eLow eRec b τ) x ≤ recoveryGap eLow eRec b x) :
    μ.real {ω | b ∈ S ω} * π * recoveryGap eLow eRec b τ ≤
      ∫ ω, {ω' | b ∈ A_next ω'}.indicator (fun ω' ↦ recoveryGap eLow eRec b (ρNext ω')) ω ∂μ := by
  set s : Set Ω := {ω | b ∈ S ω}
  set t : Set Ω := {ω | τ ≤ ρNext ω}
  have hg_nonneg : ∀ x : ℝ, 0 ≤ recoveryGap eLow eRec b x := fun x ↦
    (indicator_nonneg (fun _ _ ↦ hGapNonneg) x).trans (hGapEnv x)
  rcases (measureReal_nonneg (μ := μ) (s := s)).eq_or_lt with hs0 | hs_pos
  · rw [← hs0, zero_mul, zero_mul]
    exact integral_nonneg fun ω ↦ indicator_nonneg (fun ω' _ ↦ hg_nonneg (ρNext ω')) ω
  · have hprod : (cond μ s).real t * μ.real s = μ.real (s ∩ t) := by
      have hmul := congrArg ENNReal.toReal (cond_mul_eq_inter hS_meas t μ)
      simpa [Measure.real, ENNReal.toReal_mul] using hmul
    have hstep_prob : μ.real s * π * recoveryGap eLow eRec b τ ≤
        μ.real (s ∩ t) * recoveryGap eLow eRec b τ := by
      have h1 : μ.real s * π ≤ μ.real (s ∩ t) := by
        have hp := mul_le_mul_of_nonneg_left (hPersist hs_pos) hs_pos.le
        linarith [hprod]
      exact mul_le_mul_of_nonneg_right h1 hGapNonneg
    have hconst_int : Integrable ((s ∩ t).indicator (fun _ ↦ recoveryGap eLow eRec b τ)) μ :=
      (integrable_const (recoveryGap eLow eRec b τ)).indicator (hS_meas.inter hτ_meas)
    have hconst_eq : ∫ ω, (s ∩ t).indicator (fun _ ↦ recoveryGap eLow eRec b τ) ω ∂μ =
        μ.real (s ∩ t) * recoveryGap eLow eRec b τ := by
      rw [integral_indicator (hS_meas.inter hτ_meas), setIntegral_const, smul_eq_mul]
    have hpwise : ∀ ω, (s ∩ t).indicator (fun _ ↦ recoveryGap eLow eRec b τ) ω ≤
        {ω' | b ∈ A_next ω'}.indicator (fun ω' ↦ recoveryGap eLow eRec b (ρNext ω')) ω := by
      intro ω
      by_cases hωs : ω ∈ s
      · have hωA : ω ∈ {ω' | b ∈ A_next ω'} := hSA ω hωs
        by_cases hωt : ω ∈ t
        · have hIci : ρNext ω ∈ Ici τ := hωt
          simpa [hωs, hωt, hωA, hIci] using hGapEnv (ρNext ω)
        · simp only [mem_inter_iff, hωs, hωt, and_false, not_false_eq_true,
            indicator_of_notMem, hωA, indicator_of_mem]
          exact hg_nonneg (ρNext ω)
      · simp only [mem_inter_iff, hωs, false_and, not_false_eq_true, indicator_of_notMem]
        exact indicator_nonneg (fun ω' _ ↦ hg_nonneg (ρNext ω')) ω
    exact hstep_prob.trans (hconst_eq ▸ integral_mono hconst_int hInt hpwise)

/-- Expected next-step bound-level descent gain summed over recoverable units `B`: under selection
inclusion `S ω ⊆ A_next ω` and per-unit selected-risk persistence and threshold lower envelopes,
the expected bound-level gain `∫ ω, surrogateGain (u0 ω) B (A_next ω) eLow eRec ... ∂μ` is bounded
below by `∑ b ∈ B, μ.real {ω | b ∈ S ω} * π b * recoveryGap eLow eRec b (τ b)`. -/
theorem theorem_op_descent_gain_expected {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (u0 : Ω → ℝ) (B : Finset ι) (S A_next : Ω → Finset ι)
    (eLow eRec : ι → ℝ → ℝ) (ρNext : ι → Ω → ℝ) (τ π : ι → ℝ)
    (hSA : ∀ ω, S ω ⊆ A_next ω)
    (hS_meas : ∀ b ∈ B, MeasurableSet {ω | b ∈ S ω})
    (hτ_meas : ∀ b ∈ B, MeasurableSet {ω | τ b ≤ ρNext b ω})
    (hInt : ∀ b ∈ B, Integrable ({ω | b ∈ A_next ω}.indicator
      (fun ω ↦ recoveryGap eLow eRec b (ρNext b ω))) μ)
    (hPersist : ∀ b ∈ B, 0 < μ.real {ω | b ∈ S ω} →
      π b ≤ (cond μ {ω | b ∈ S ω}).real {ω | τ b ≤ ρNext b ω})
    (hGapNonneg : ∀ b ∈ B, 0 ≤ recoveryGap eLow eRec b (τ b))
    (hGapEnv : ∀ b ∈ B, ∀ x : ℝ,
      (Ici (τ b)).indicator (fun _ ↦ recoveryGap eLow eRec b (τ b)) x ≤
        recoveryGap eLow eRec b x) :
    ∑ b ∈ B, μ.real {ω | b ∈ S ω} * π b * recoveryGap eLow eRec b (τ b) ≤
      ∫ ω, surrogateGain (u0 ω) B (A_next ω) eLow eRec (fun b ↦ ρNext b ω) ∂μ := by
  have hind_eq : ∀ b ω,
      (A_next ω : Set ι).indicator (fun b' ↦ recoveryGap eLow eRec b' (ρNext b' ω)) b =
        {ω' | b ∈ A_next ω'}.indicator (fun ω' ↦ recoveryGap eLow eRec b (ρNext b ω')) ω := by
    intro b ω
    by_cases hb : b ∈ A_next ω <;> simp [hb]
  have hgain_eq : (fun ω ↦ surrogateGain (u0 ω) B (A_next ω) eLow eRec (fun b ↦ ρNext b ω)) =
      fun ω ↦ ∑ b ∈ B, {ω' | b ∈ A_next ω'}.indicator
        (fun ω' ↦ recoveryGap eLow eRec b (ρNext b ω')) ω := by
    ext ω
    rw [lemma_active_set_gain]
    exact sum_congr rfl fun b _ ↦ hind_eq b ω
  rw [hgain_eq, integral_finsetSum B fun b hb ↦ hInt b hb]
  exact sum_le_sum fun b hb ↦
    lemma_selected_persistence_bound hSA (hS_meas b hb) (hτ_meas b hb) (hInt b hb)
      (hPersist b hb) (hGapNonneg b hb) (hGapEnv b hb)

/-- Bound-level gain of budgeted selective recovery: combines the exact pointwise decomposition of
`surrogateGain` at step `s` into indicator-weighted per-unit recovery gaps with the expected
next-step gain lower bound `∑ b ∈ B, μ.real {ω | b ∈ S ω} * π b * recoveryGap eLow eRec b (τ b)`
under `S ω ⊆ A_next ω` and selected-risk persistence; neither statement requires any cardinality
cap on `A_s` or `S`. -/
theorem theorem_op_descent_gain_main {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (u0_s u0_next : Ω → ℝ) (B : Finset ι)
    (A_s S A_next : Ω → Finset ι) (eLow eRec : ι → ℝ → ℝ) (ρ_s ρNext : ι → Ω → ℝ)
    (τ π : ι → ℝ) (hSA : ∀ ω, S ω ⊆ A_next ω)
    (hS_meas : ∀ b ∈ B, MeasurableSet {ω | b ∈ S ω})
    (hτ_meas : ∀ b ∈ B, MeasurableSet {ω | τ b ≤ ρNext b ω})
    (hInt : ∀ b ∈ B, Integrable ({ω | b ∈ A_next ω}.indicator
      (fun ω ↦ recoveryGap eLow eRec b (ρNext b ω))) μ)
    (hPersist : ∀ b ∈ B, 0 < μ.real {ω | b ∈ S ω} →
      π b ≤ (cond μ {ω | b ∈ S ω}).real {ω | τ b ≤ ρNext b ω})
    (hGapNonneg : ∀ b ∈ B, 0 ≤ recoveryGap eLow eRec b (τ b))
    (hGapEnv : ∀ b ∈ B, ∀ x : ℝ,
      (Ici (τ b)).indicator (fun _ ↦ recoveryGap eLow eRec b (τ b)) x ≤
        recoveryGap eLow eRec b x) :
    (∀ ω, surrogateGain (u0_s ω) B (A_s ω) eLow eRec (fun b ↦ ρ_s b ω) =
        ∑ b ∈ B, (A_s ω : Set ι).indicator
          (fun b' ↦ recoveryGap eLow eRec b' (ρ_s b' ω)) b) ∧
      ∑ b ∈ B, μ.real {ω | b ∈ S ω} * π b * recoveryGap eLow eRec b (τ b) ≤
        ∫ ω, surrogateGain (u0_next ω) B (A_next ω) eLow eRec (fun b ↦ ρNext b ω) ∂μ :=
  ⟨fun ω ↦ lemma_active_set_gain (u0_s ω) B (A_s ω) eLow eRec (fun b ↦ ρ_s b ω),
    theorem_op_descent_gain_expected u0_next B S A_next eLow eRec ρNext τ π
      hSA hS_meas hτ_meas hInt hPersist hGapNonneg hGapEnv⟩

/-- End-to-end smoothness-envelope descent gain theorem linking both always-low-cost and
active-recovery conditional smoothness upper bounds (under `TauCeti.HasLipschitzGrad`) directly to
the pointwise surrogate-gain identity and expected next-step persistence lower bound. -/
theorem theorem_op_descent_gain_from_smoothness {Θ Ω ι : Type*} [NormedAddCommGroup Θ]
    [InnerProductSpace ℝ Θ] [CompleteSpace Θ] {m mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hm : m ≤ mΩ) {loss : Θ → ℝ} {grad : Θ → Θ} {L η σ : ℝ}
    (B : Finset ι) (A_s S A_next : Ω → Finset ι) (eLow eRec : ι → ℝ → ℝ)
    (ρ_s ρNext : ι → Ω → ℝ) (τ π : ι → ℝ) {θ ξ rLow rRec : Ω → Θ}
    (hSmooth : TauCeti.HasLipschitzGrad L loss grad) (hθ_meas : StronglyMeasurable[m] θ)
    (hLoss_int : Integrable (fun ω ↦ loss (θ ω)) μ)
    (hLossLow_int : Integrable (fun ω ↦ loss (θ ω - η • (grad (θ ω) + ξ ω + rLow ω))) μ)
    (hLossRec_int : Integrable (fun ω ↦ loss (θ ω - η • (grad (θ ω) + ξ ω + rRec ω))) μ)
    (hGrad_lp : MemLp (fun ω ↦ grad (θ ω)) 2 μ) (hξ_lp : MemLp ξ 2 μ)
    (hrLow_lp : MemLp rLow 2 μ) (hrRec_lp : MemLp rRec 2 μ)
    (hξ_zero : μ[ξ | m] =ᵐ[μ] 0)
    (hξ_var : ∀ᵐ ω ∂μ, μ[fun ω' ↦ ‖ξ ω'‖ ^ 2 | m] ω ≤ σ ^ 2)
    (hEnvLow : ∀ᵐ ω ∂μ,
      μ[fun ω' ↦ -η * ⟪grad (θ ω'), rLow ω'⟫ + L * η ^ 2 * ⟪grad (θ ω') + ξ ω', rLow ω'⟫ +
        (L * η ^ 2 / 2) * ‖rLow ω'‖ ^ 2 | m] ω ≤
        surrogatePathPenalty B ∅ eLow eRec (fun b ↦ ρ_s b ω))
    (hEnvRec : ∀ᵐ ω ∂μ,
      μ[fun ω' ↦ -η * ⟪grad (θ ω'), rRec ω'⟫ + L * η ^ 2 * ⟪grad (θ ω') + ξ ω', rRec ω'⟫ +
        (L * η ^ 2 / 2) * ‖rRec ω'‖ ^ 2 | m] ω ≤
        surrogatePathPenalty B (A_s ω) eLow eRec (fun b ↦ ρ_s b ω))
    (hSA : ∀ ω, S ω ⊆ A_next ω)
    (hS_meas : ∀ b ∈ B, MeasurableSet {ω | b ∈ S ω})
    (hτ_meas : ∀ b ∈ B, MeasurableSet {ω | τ b ≤ ρNext b ω})
    (hInt : ∀ b ∈ B, Integrable ({ω | b ∈ A_next ω}.indicator
      (fun ω ↦ recoveryGap eLow eRec b (ρNext b ω))) μ)
    (hPersist : ∀ b ∈ B, 0 < μ.real {ω | b ∈ S ω} →
      π b ≤ (cond μ {ω | b ∈ S ω}).real {ω | τ b ≤ ρNext b ω})
    (hGapNonneg : ∀ b ∈ B, 0 ≤ recoveryGap eLow eRec b (τ b))
    (hGapEnv : ∀ b ∈ B, ∀ x : ℝ,
      (Ici (τ b)).indicator (fun _ ↦ recoveryGap eLow eRec b (τ b)) x ≤
        recoveryGap eLow eRec b x) :
    (∀ᵐ ω ∂μ, μ[fun ω' ↦ loss (θ ω' - η • (grad (θ ω') + ξ ω' + rLow ω')) | m] ω ≤
        surrogateAlwaysLow (surrogateIdealTerm loss grad L η σ (θ ω)) B
          eLow eRec (fun b ↦ ρ_s b ω)) ∧
      (∀ᵐ ω ∂μ, μ[fun ω' ↦ loss (θ ω' - η • (grad (θ ω') + ξ ω' + rRec ω')) | m] ω ≤
        surrogateUpperBound (surrogateIdealTerm loss grad L η σ (θ ω)) B (A_s ω)
          eLow eRec (fun b ↦ ρ_s b ω)) ∧
      (∀ ω, surrogateGain (surrogateIdealTerm loss grad L η σ (θ ω)) B (A_s ω)
          eLow eRec (fun b ↦ ρ_s b ω) =
        ∑ b ∈ B, (A_s ω : Set ι).indicator
          (fun b' ↦ recoveryGap eLow eRec b' (ρ_s b' ω)) b) ∧
      ∑ b ∈ B, μ.real {ω | b ∈ S ω} * π b * recoveryGap eLow eRec b (τ b) ≤
        ∫ ω, surrogateGain (surrogateIdealTerm loss grad L η σ (θ ω)) B (A_next ω)
          eLow eRec (fun b ↦ ρNext b ω) ∂μ := by
  have hlow := lemma_smoothness_envelope_of_hasLipschitzGrad hm B (fun _ ↦ ∅) eLow eRec
    (fun ω b ↦ ρ_s b ω) hSmooth hθ_meas hLoss_int hLossLow_int hGrad_lp hξ_lp hrLow_lp
    hξ_zero hξ_var hEnvLow
  have hrec := lemma_smoothness_envelope_of_hasLipschitzGrad hm B A_s eLow eRec
    (fun ω b ↦ ρ_s b ω) hSmooth hθ_meas hLoss_int hLossRec_int hGrad_lp hξ_lp hrRec_lp
    hξ_zero hξ_var hEnvRec
  have hmain := theorem_op_descent_gain_main
    (fun ω ↦ surrogateIdealTerm loss grad L η σ (θ ω))
    (fun ω ↦ surrogateIdealTerm loss grad L η σ (θ ω)) B A_s S A_next eLow eRec ρ_s ρNext τ π
    hSA hS_meas hτ_meas hInt hPersist hGapNonneg hGapEnv
  have hlow' : ∀ᵐ ω ∂μ,
      μ[fun ω' ↦ loss (θ ω' - η • (grad (θ ω') + ξ ω' + rLow ω')) | m] ω ≤
        surrogateAlwaysLow (surrogateIdealTerm loss grad L η σ (θ ω)) B
          eLow eRec (fun b ↦ ρ_s b ω) :=
    hlow.mono fun ω hω ↦ by
      simpa [surrogateAlwaysLow_def, surrogateUpperBound_def, surrogatePathPenalty_def] using hω
  exact ⟨hlow', hrec, hmain.1, hmain.2⟩

end SelectedPersistence

section VarianceGapSpecialCase

/-- When the bias strength vanishes (`μVal = 0`) and the coupling factor is `Γ = 1`,
`parameterizedEnvelope η G L 1 0 vVal` reduces to `(L * η ^ 2 / 2) * vVal`. -/
theorem lemma_variance_gap_envelope_special_case (η G L vVal : ℝ) :
    parameterizedEnvelope η G L 1 0 vVal = (L * η ^ 2 / 2) * vVal := by
  rw [parameterizedEnvelope_def]
  ring

/-- Variance-gap model as a special case of the perturbation envelope: when `Γ b = 1` and both
low-cost and recovery bias strengths vanish (`μLow b ρ = 0`, `μRec b ρ = 0`), each path envelope
equals `(L * η ^ 2 / 2) * v_q^b(ρ)` and `recoveryGap` equals
`(L * η ^ 2 / 2) * (vLow b ρ - vRec b ρ)`. -/
theorem lemma_variance_gap_special_case {ι α : Type*} (η G L : ℝ) (Γ : ι → ℝ)
    (μLow μRec vLow vRec : ι → α → ℝ) {b : ι} {ρ : α}
    (hΓ : Γ b = 1) (hμLow : μLow b ρ = 0) (hμRec : μRec b ρ = 0) :
    parameterizedEnvelope η G L (Γ b) (μLow b ρ) (vLow b ρ) =
        (L * η ^ 2 / 2) * vLow b ρ ∧
      parameterizedEnvelope η G L (Γ b) (μRec b ρ) (vRec b ρ) =
        (L * η ^ 2 / 2) * vRec b ρ ∧
      recoveryGap
          (fun b' ρ' ↦ parameterizedEnvelope η G L (Γ b') (μLow b' ρ') (vLow b' ρ'))
          (fun b' ρ' ↦ parameterizedEnvelope η G L (Γ b') (μRec b' ρ') (vRec b' ρ'))
          b ρ =
        (L * η ^ 2 / 2) * (vLow b ρ - vRec b ρ) := by
  rw [hΓ, hμLow, hμRec]
  refine ⟨lemma_variance_gap_envelope_special_case η G L (vLow b ρ),
    lemma_variance_gap_envelope_special_case η G L (vRec b ρ), ?_⟩
  rw [recoveryGap_def, hΓ, hμLow, hμRec,
    lemma_variance_gap_envelope_special_case, lemma_variance_gap_envelope_special_case]
  ring

/-- Conditional-expectation form of the variance-gap special case: if the low-cost and recovery
perturbations `eLowPert, eRecPert : Ω → E` have zero conditional mean given `m`, then almost
everywhere their conditional bias norms `‖μ[eLowPert | m] ω‖` and `‖μ[eRecPert | m] ω‖` vanish and
the difference of `Γ = 1` parameterized envelopes reduces to `(L * η ^ 2 / 2)` times the difference
of conditional second moments. -/
theorem lemma_variance_gap_condExp {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} (η L : ℝ) (G : Ω → ℝ)
    {eLowPert eRecPert : Ω → E} (hLowZero : μ[eLowPert | m] =ᵐ[μ] 0)
    (hRecZero : μ[eRecPert | m] =ᵐ[μ] 0) :
    ∀ᵐ ω ∂μ,
      parameterizedEnvelope η (G ω) L 1 ‖μ[eLowPert | m] ω‖
          (μ[fun ω' ↦ ‖eLowPert ω'‖ ^ 2 | m] ω) -
        parameterizedEnvelope η (G ω) L 1 ‖μ[eRecPert | m] ω‖
          (μ[fun ω' ↦ ‖eRecPert ω'‖ ^ 2 | m] ω) =
        (L * η ^ 2 / 2) *
          (μ[fun ω' ↦ ‖eLowPert ω'‖ ^ 2 | m] ω -
            μ[fun ω' ↦ ‖eRecPert ω'‖ ^ 2 | m] ω) := by
  filter_upwards [hLowZero, hRecZero] with ω hL0 hR0
  rw [hL0, hR0, Pi.zero_apply, norm_zero, lemma_variance_gap_envelope_special_case,
    lemma_variance_gap_envelope_special_case]
  ring

end VarianceGapSpecialCase

section NonVacuityWitness

/-- Uniform two-point probability measure `(1/2) • δ_true + (1/2) • δ_false` on `Bool`. -/
private noncomputable def twoPointMeasure : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

private lemma isProbabilityMeasure_twoPointMeasure :
    IsProbabilityMeasure twoPointMeasure := by
  constructor
  simp only [twoPointMeasure, add_apply, smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  exact ENNReal.inv_two_add_inv_two

private lemma integral_twoPointMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : Bool → E) :
    ∫ ω, f ω ∂twoPointMeasure = (2⁻¹ : ℝ) • f true + (2⁻¹ : ℝ) • f false := by
  have hint_t : Integrable f ((2⁻¹ : ℝ≥0∞) • Measure.dirac true) :=
    (integrable_dirac (by simp)).smul_measure (ENNReal.inv_ne_top.mpr (by norm_num))
  have hint_f : Integrable f ((2⁻¹ : ℝ≥0∞) • Measure.dirac false) :=
    (integrable_dirac (by simp)).smul_measure (ENNReal.inv_ne_top.mpr (by norm_num))
  rw [twoPointMeasure, integral_add_measure hint_t hint_f, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_ofNat]

/-- Concrete non-vacuity witness on the 2-dimensional Hilbert space `EuclideanSpace ℝ (Fin 2)` and
the uniform two-point probability space `(Bool, twoPointMeasure)` simultaneously inhabiting all
hypotheses of `lemma_smoothness_envelope_of_hasLipschitzGrad` and `theorem_op_descent_gain_main`
with nonzero stochastic gradient noise, nonzero path perturbation with strictly positive
conditional remainder, non-singleton recoverable unit set `B = {0, 1}`, non-deterministic risk
persistence `π 0 = 1 / 2`, and strictly positive expected bound-level descent gain. -/
theorem exists_nontrivial_descent_gain_witness :
    ∃ (μ : Measure Bool) (_ : IsProbabilityMeasure μ)
      (loss : EuclideanSpace ℝ (Fin 2) → ℝ)
      (grad : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (B : Finset (Fin 2)) (A S A_next : Bool → Finset (Fin 2))
      (eLow eRec : Fin 2 → ℝ → ℝ) (ρ : Bool → Fin 2 → ℝ) (ρNext : Fin 2 → Bool → ℝ)
      (τ π : Fin 2 → ℝ) (θ ξ r : Bool → EuclideanSpace ℝ (Fin 2)),
      TauCeti.HasLipschitzGrad 1 loss grad ∧
      B.card = 2 ∧
      ξ true ≠ 0 ∧
      r true ≠ 0 ∧
      μ[ξ | (⊥ : MeasurableSpace Bool)] =ᵐ[μ] 0 ∧
      (∀ᵐ ω ∂μ,
        μ[fun ω' ↦ loss (θ ω' - (1 / 2 : ℝ) • (grad (θ ω') + ξ ω' + r ω')) |
          (⊥ : MeasurableSpace Bool)] ω ≤
          surrogateUpperBound (surrogateIdealTerm loss grad 1 (1 / 2) 1 (θ ω)) B (A ω)
            eLow eRec (ρ ω)) ∧
      0 < ∑ b ∈ B, μ.real {ω | b ∈ S ω} * π b * recoveryGap eLow eRec b (τ b) ∧
      ∑ b ∈ B, μ.real {ω | b ∈ S ω} * π b * recoveryGap eLow eRec b (τ b) ≤
        ∫ ω, surrogateGain
          (surrogateIdealTerm loss grad 1 (1 / 2) 1 (θ ω)) B (A_next ω)
          eLow eRec (fun b ↦ ρNext b ω) ∂μ := by
  let μ : Measure Bool := twoPointMeasure
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_twoPointMeasure
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let loss : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
  let grad : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := id
  let B : Finset (Fin 2) := Finset.univ
  let A : Bool → Finset (Fin 2) := fun _ ↦ {0}
  let S : Bool → Finset (Fin 2) := fun _ ↦ {0}
  let A_next : Bool → Finset (Fin 2) := fun ω ↦ if ω then {0, 1} else {0}
  let eLow : Fin 2 → ℝ → ℝ := fun _ x ↦ 2 * max 0 x + 1
  let eRec : Fin 2 → ℝ → ℝ := fun _ x ↦ max 0 x + 1 / 2
  let ρ : Bool → Fin 2 → ℝ := fun _ _ ↦ 1
  let ρNext : Fin 2 → Bool → ℝ := fun b ω ↦ if b = 0 then (if ω then 2 else 0) else 1
  let τ : Fin 2 → ℝ := fun _ ↦ 1
  let π : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let θ : Bool → EuclideanSpace ℝ (Fin 2) := fun _ ↦ e₀
  let ξ : Bool → EuclideanSpace ℝ (Fin 2) := fun ω ↦ if ω then e₁ else -e₁
  let r : Bool → EuclideanSpace ℝ (Fin 2) := fun _ ↦ -(1 / 2 : ℝ) • e₀
  refine ⟨μ, hprob, loss, grad, B, A, S, A_next, eLow, eRec, ρ, ρNext, τ, π, θ, ξ, r, ?_⟩
  have he0_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he1_norm : ‖e₁‖ = 1 := by simp [e₁]
  have he10_inner : ⟪e₁, e₀⟫ = 0 := by simp [e₀, e₁, EuclideanSpace.inner_single_left]
  have he0_ne : e₀ ≠ 0 := fun h0 ↦ by simpa [he0_norm] using congrArg norm h0
  have he1_ne : e₁ ≠ 0 := fun h1 ↦ by simpa [he1_norm] using congrArg norm h1
  have hξ_zero : μ[ξ | (⊥ : MeasurableSpace Bool)] =ᵐ[μ] 0 := by
    rw [condExp_bot]
    refine Eventually.of_forall fun _ ↦ ?_
    rw [integral_twoPointMeasure]
    simp [ξ, smul_neg]
  have hξ_var : ∀ᵐ ω ∂μ, μ[fun ω' ↦ ‖ξ ω'‖ ^ 2 | (⊥ : MeasurableSpace Bool)] ω ≤ (1 : ℝ) ^ 2 := by
    rw [condExp_bot]
    refine Eventually.of_forall fun _ ↦ ?_
    rw [integral_twoPointMeasure]
    simp only [ξ, ↓reduceIte, Bool.false_eq_true, norm_neg, he1_norm, one_pow, smul_eq_mul]
    norm_num
  have hEnv : ∀ᵐ ω ∂μ,
      μ[fun ω' ↦ -(1 / 2 : ℝ) * ⟪grad (θ ω'), r ω'⟫ +
        1 * (1 / 2 : ℝ) ^ 2 * ⟪grad (θ ω') + ξ ω', r ω'⟫ +
        (1 * (1 / 2 : ℝ) ^ 2 / 2) * ‖r ω'‖ ^ 2 | (⊥ : MeasurableSpace Bool)] ω ≤
        surrogatePathPenalty B (A ω) eLow eRec (ρ ω) := by
    rw [condExp_bot]
    refine Eventually.of_forall fun ω ↦ ?_
    have hrem_val : ∀ ω', -(1 / 2 : ℝ) * ⟪grad (θ ω'), r ω'⟫ +
        1 * (1 / 2 : ℝ) ^ 2 * ⟪grad (θ ω') + ξ ω', r ω'⟫ +
        (1 * (1 / 2 : ℝ) ^ 2 / 2) * ‖r ω'‖ ^ 2 = 5 / 32 := by
      intro ω'
      have hfr : ⟪grad (θ ω'), r ω'⟫ = -(1 / 2 : ℝ) := by
        simp [grad, θ, r, inner_neg_right, real_inner_smul_right, he0_norm]
      have hξr : ⟪ξ ω', r ω'⟫ = 0 := by
        cases ω' <;>
          simp [ξ, r, inner_neg_left, inner_neg_right, real_inner_smul_right, he10_inner]
      have hgr : ⟪grad (θ ω') + ξ ω', r ω'⟫ = -(1 / 2 : ℝ) := by
        rw [inner_add_left, hfr, hξr, add_zero]
      have hrn : ‖r ω'‖ ^ 2 = 1 / 4 := by
        dsimp only [r]
        rw [norm_smul, Real.norm_eq_abs, he0_norm, mul_one]
        norm_num
      rw [hfr, hgr, hrn]
      norm_num
    simp_rw [hrem_val]
    rw [integral_twoPointMeasure, surrogatePathPenalty_def, Fin.sum_univ_two]
    have h0 : (0 : Fin 2) ∈ (A ω : Set (Fin 2)) := by simp [A]
    have h1 : (1 : Fin 2) ∉ (A ω : Set (Fin 2)) := by simp [A]
    simp only [h0, h1, mem_compl_iff, not_true_eq_false, not_false_eq_true, indicator_of_mem,
      indicator_of_notMem, ρ, eLow, eRec, smul_eq_mul]
    norm_num
  have hsmooth_bound := lemma_smoothness_envelope_of_hasLipschitzGrad
    (hm := (bot_le : (⊥ : MeasurableSpace Bool) ≤ _)) B A eLow eRec ρ
    TauCeti.hasLipschitzGrad_half_norm_sq stronglyMeasurable_const
    ((MemLp.of_discrete (p := 1)).integrable le_rfl)
    ((MemLp.of_discrete (p := 1)).integrable le_rfl)
    MemLp.of_discrete MemLp.of_discrete MemLp.of_discrete hξ_zero hξ_var hEnv
  have hSA : ∀ ω, S ω ⊆ A_next ω := fun ω ↦ by cases ω <;> decide
  have hGap_eq : ∀ b x, recoveryGap eLow eRec b x = max 0 x + 1 / 2 := by
    intro b x
    rw [recoveryGap_def]
    dsimp only [eLow, eRec]
    linarith
  have hGapNonneg : ∀ b ∈ B, 0 ≤ recoveryGap eLow eRec b (τ b) := by
    intro b _
    rw [hGap_eq]
    dsimp only [τ]
    norm_num
  have hGapEnv : ∀ b ∈ B, ∀ x : ℝ,
      (Ici (τ b)).indicator (fun _ ↦ recoveryGap eLow eRec b (τ b)) x ≤
        recoveryGap eLow eRec b x := by
    intro b _ x
    rw [hGap_eq b (τ b), hGap_eq b x]
    by_cases hx : x ∈ Ici (τ b)
    · have hx1 : 1 ≤ x := hx
      have hm1 : max (0 : ℝ) (τ b) = 1 := by simp [τ]
      have hmx : max (0 : ℝ) x = x := max_eq_right (by linarith)
      simp only [hx, indicator_of_mem, hm1, hmx]
      linarith
    · simp only [hx, not_false_eq_true, indicator_of_notMem]
      linarith [le_max_left (0 : ℝ) x]
  have hs0 : {ω : Bool | (0 : Fin 2) ∈ S ω} = Set.univ := by ext ω; simp [S]
  have hs1 : {ω : Bool | (1 : Fin 2) ∈ S ω} = ∅ := by ext ω; simp [S]
  have hPersist : ∀ b ∈ B, 0 < μ.real {ω | b ∈ S ω} →
      π b ≤ (cond μ {ω | b ∈ S ω}).real {ω | τ b ≤ ρNext b ω} := by
    intro b _ hpos
    rcases Fin.exists_fin_two.mp ⟨b, rfl⟩ with rfl | rfl
    · have ht_true : {ω : Bool | τ 0 ≤ ρNext 0 ω} = {true} := by
        ext ω
        cases ω <;> simp [τ, ρNext]
      rw [hs0, cond_univ, ht_true]
      simp only [π, μ, twoPointMeasure, Measure.real, add_apply, smul_apply,
        Measure.dirac_apply' _ (MeasurableSet.singleton _), mem_singleton_iff,
        Bool.false_eq_true, not_false_eq_true, indicator_of_mem, indicator_of_notMem,
        Pi.one_apply, smul_eq_mul, mul_one, mul_zero, add_zero, ENNReal.toReal_inv,
        ENNReal.toReal_ofNat]
      norm_num
    · rw [hs1, measureReal_empty] at hpos
      exact False.elim (lt_irrefl 0 hpos)
  have hmain := (theorem_op_descent_gain_main
    (fun ω ↦ surrogateIdealTerm loss grad 1 (1 / 2) 1 (θ ω))
    (fun ω ↦ surrogateIdealTerm loss grad 1 (1 / 2) 1 (θ ω)) B A S A_next eLow eRec
    (fun b ω ↦ ρ ω b) ρNext τ π
    hSA (fun _ _ ↦ DiscreteMeasurableSpace.forall_measurableSet _)
    (fun _ _ ↦ DiscreteMeasurableSpace.forall_measurableSet _)
    (fun _ _ ↦ (MemLp.of_discrete (p := 1)).integrable le_rfl)
    hPersist hGapNonneg hGapEnv).2
  have hsum_pos : 0 < ∑ b ∈ B, μ.real {ω | b ∈ S ω} * π b * recoveryGap eLow eRec b (τ b) := by
    rw [Fin.sum_univ_two, hGap_eq, hGap_eq, hs0, hs1, measureReal_empty]
    have huniv : μ.real Set.univ = 1 := probReal_univ
    rw [huniv]
    simp only [π, τ]
    norm_num
  refine ⟨TauCeti.hasLipschitzGrad_half_norm_sq, by decide, he1_ne, ?_, hξ_zero, hsmooth_bound,
    hsum_pos, hmain⟩
  simp [r, he0_ne]

end NonVacuityWitness

end Papers.arxiv_2606_00539
