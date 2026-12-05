module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
TaeHo Yoon and Nicolas Loizou, "On Same-Sample and Independent-Sample Stochastic Extragradient
for Monotone Variational Inequalities", arXiv:2608.06182 (v1),
https://arxiv.org/abs/2608.06182v1. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Papers.arxiv_2608_06182.Setup

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Papers.arxiv_2608_06182.SequenceLemma
import Papers.arxiv_2608_06182.UnboundedRateHelpers

/-!
# Unbounded-Domain High-Probability Gap Convergence for Independent-Sample SEG

This module formalizes the core unbounded-domain high-probability convergence analysis for
symmetric-step Independent-Sample Stochastic Extragradient (`I-SEG`) under monotonicity, mean
Lipschitzness, conditional unbiasedness, and a generalized conditional variance bound:

1. **Square-integrability and conditional distance-to-solution growth control**:
   - `memLp_two_isegIter_sub`, `memLp_two_isegExtrap_sub`: inductive $L^2$ bounds for the iterates
     and extrapolated iterates relative to any reference point in the domain.
   - `iseg_dist_to_sol_growth_control`: conditional one-step squared-distance growth bounds for
     both the extrapolated iterate and the updated iterate given the current filtration.
2. **Conditional expected restricted-gap bound on a high-probability event**:
   - `iseg_unbounded_domain_high_prob_cond_exp_bound`: constructs a measurable event `E_δ` of
     probability at least `1 - δ` on which iterates stay in `closedBall xStar (D_δ / 2)` and
     bounds the conditional expectation of `ballGap X F xStar (D_δ / 2)` at the ergodic average.

The polynomial step-size rate specialization (`iseg_unbounded_domain_high_prob_poly_rate`) and the
unconditional high-probability guarantee (`iseg_unbounded_domain_high_prob`) live in
`Papers.arxiv_2608_06182.ISegUnboundedRate`.

## Main declarations

* `Papers.arxiv_2608_06182.memLp_two_isegIter_sub`,
  `Papers.arxiv_2608_06182.memLp_two_isegExtrap_sub`: $L^2$ membership of centered `I-SEG`
  iterates.
* `Papers.arxiv_2608_06182.iseg_dist_to_sol_growth_control`: conditional squared-distance
  growth bounds for `I-SEG`.
* `Papers.arxiv_2608_06182.iseg_unbounded_domain_high_prob_cond_exp_bound`: high-probability
  event and conditional expected restricted-gap bound for `I-SEG` on general closed convex sets.

## Source correspondence

Anchored to `arxiv.tex` (`arXiv:2608.06182v1`):

* `\label{lemma:I-SEG-dist-to-sol-growth-control}`:
  `Papers.arxiv_2608_06182.iseg_dist_to_sol_growth_control`.
* `\label{theorem:independent-sample-SEG-unbounded-domain-high-probability-bound}`:
  `Papers.arxiv_2608_06182.iseg_unbounded_domain_high_prob_cond_exp_bound`.

## Formalization Notes

* In `arXiv:2608.06182v1`, the final displayed proof step of
  `\label{theorem:independent-sample-SEG-unbounded-domain-high-probability-bound}` omits the
  factor `1 / (N + 1)` on the `∑ γ_k` term, whereas the theorem statement includes it correctly.
  The formalization proves the exact theorem statement with `1 / (N + 1)`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Papers.arxiv_2608_06182

/-! ### Square-Integrability and Distance-to-Solution Growth Control for I-SEG -/

section ISegGrowthControl

private lemma memLp_two_iseg_iter_and_extrap {E Ω ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {ℱ ℱHat : Filtration ℕ mΩ} (hle1 : ∀ k, ℱ k ≤ ℱHat k) (hle2 : ∀ k, ℱHat k ≤ ℱ (k + 1))
    {X : Set E} (hne : X.Nonempty) (hclosed : IsClosed X) (hconv : Convex ℝ X)
    {F : E → E} {F_samp : ι → E → E} {L A σ : ℝ} (hF_meas : ∀ i, Measurable (F_samp i))
    (hlip : IsLipschitzOn X L F) {γ : ℕ → ℝ} (hγ_pos : ∀ k, 0 < γ k)
    {iSeq iHatSeq : ℕ → Ω → ι} (hi : Adapted ℱHat iSeq)
    (hiHat : ∀ k, Measurable[ℱ (k + 1)] (iHatSeq k)) {x0 : E} (hx0 : x0 ∈ X)
    {xStar : E} (hxStar : xStar ∈ X)
    (hunb : IsUnbiasedOracle μ ℱ F F_samp
      (segIter X hne hclosed.isComplete hconv F_samp γ γ iSeq iHatSeq (fun _ ↦ x0)) iSeq)
    (hunbHat : IsUnbiasedOracle μ ℱHat F F_samp
      (segExtrap X hne hclosed.isComplete hconv F_samp γ γ iSeq iHatSeq (fun _ ↦ x0)) iHatSeq)
    (hvar : HasGeneralizedVarianceBound μ ℱ F F_samp
      (segIter X hne hclosed.isComplete hconv F_samp γ γ iSeq iHatSeq (fun _ ↦ x0))
      iSeq xStar A σ)
    (hvarHat : HasGeneralizedVarianceBound μ ℱHat F F_samp
      (segExtrap X hne hclosed.isComplete hconv F_samp γ γ iSeq iHatSeq (fun _ ↦ x0))
      iHatSeq xStar A σ)
    (k : ℕ) :
    MemLp (fun ω ↦
      segIter X hne hclosed.isComplete hconv F_samp γ γ iSeq iHatSeq (fun _ ↦ x0) k ω - xStar)
      2 μ ∧
    MemLp (fun ω ↦
      segExtrap X hne hclosed.isComplete hconv F_samp γ γ iSeq iHatSeq (fun _ ↦ x0) k ω - xStar)
      2 μ := by
  have hcomp : IsComplete X := hclosed.isComplete
  let x := segIter X hne hcomp hconv F_samp γ γ iSeq iHatSeq (fun _ ↦ x0)
  let xHat := segExtrap X hne hcomp hconv F_samp γ γ iSeq iHatSeq (fun _ ↦ x0)
  have hx_adp := stronglyAdapted_segIter hle1 hle2 hne hcomp hconv hF_meas γ γ hi hiHat
    stronglyMeasurable_const (x0 := fun _ ↦ x0)
  have hxHat_adp := stronglyAdapted_segExtrap hle1 hle2 hne hcomp hconv hF_meas γ γ hi hiHat
    stronglyMeasurable_const (x0 := fun _ ↦ x0)
  have hproj_step : ∀ (a b : E) (s : ℝ), 0 ≤ s →
      ‖GameTheory.hilbertProjection X hne hcomp hconv (a - s • b) - xStar‖ ≤
        ‖a - xStar‖ + s * ‖b‖ := fun a b s hs ↦ by
    have h1 := norm_hilbertProjection_sub_of_mem hne hcomp hconv (a - s • b) hxStar
    rw [show a - s • b - xStar = (a - xStar) - s • b by abel] at h1
    refine h1.trans ((norm_sub_le _ _).trans ?_)
    rw [norm_smul, Real.norm_of_nonneg hs]
  have hstep_extrap : ∀ m, MemLp (fun ω ↦ x m ω - xStar) 2 μ →
      MemLp (fun ω ↦ xHat m ω - xStar) 2 μ := fun m hm ↦ by
    have hGm := memLp_two_sample_of_memLp_sub hlip hxStar
      (fun ω ↦ segIter_mem hne hcomp hconv F_samp γ γ iSeq iHatSeq hx0 m) hm
      (hunb.integrable_sample m) (hvar.integrable_sq m)
    have hmeas : AEStronglyMeasurable (fun ω ↦ xHat m ω - xStar) μ :=
      (((hxHat_adp m).sub stronglyMeasurable_const).mono (ℱHat.le m)).aestronglyMeasurable
    refine (hm.norm.add (hGm.norm.const_mul (γ m))).mono' hmeas (ae_of_all _ fun ω ↦ ?_)
    simp only [Pi.add_apply]; dsimp only [xHat, x]; rw [segExtrap_eq]
    exact hproj_step _ _ _ (hγ_pos m).le
  induction k with
  | zero =>
    have hx0_L2 : MemLp (fun ω ↦ x 0 ω - xStar) 2 μ :=
      (memLp_const (x0 - xStar)).ae_eq (ae_of_all _ fun ω ↦ by simp only [x, segIter_zero])
    exact ⟨hx0_L2, hstep_extrap 0 hx0_L2⟩
  | succ m ih =>
    have hGhat_m := memLp_two_sample_of_memLp_sub hlip hxStar
      (fun ω ↦ segExtrap_mem hne hcomp hconv F_samp γ γ iSeq iHatSeq (fun _ ↦ x0) m ω) ih.2
      (hunbHat.integrable_sample m) (hvarHat.integrable_sq m)
    have hx_succ : MemLp (fun ω ↦ x (m + 1) ω - xStar) 2 μ := by
      have hmeas : AEStronglyMeasurable (fun ω ↦ x (m + 1) ω - xStar) μ :=
        (((hx_adp (m + 1)).sub stronglyMeasurable_const).mono
          (ℱ.le (m + 1))).aestronglyMeasurable
      refine (ih.1.norm.add (hGhat_m.norm.const_mul (γ m))).mono' hmeas (ae_of_all _ fun ω ↦ ?_)
      simp only [Pi.add_apply]; dsimp only [x]; rw [segIter_succ]
      exact hproj_step _ _ _ (hγ_pos m).le
    exact ⟨hx_succ, hstep_extrap (m + 1) hx_succ⟩

/-- Square-integrability of centered `I-SEG` iterates `x_k - xStar` under unbiasedness and a
generalized conditional variance bound. -/
theorem memLp_two_isegIter_sub {E Ω ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {ℱ ℱHat : Filtration ℕ mΩ} (hle1 : ∀ k, ℱ k ≤ ℱHat k) (hle2 : ∀ k, ℱHat k ≤ ℱ (k + 1))
    {X : Set E} (hne : X.Nonempty) (hclosed : IsClosed X) (hconv : Convex ℝ X)
    {F : E → E} {F_samp : ι → E → E} {L A σ : ℝ} (hF_meas : ∀ i, Measurable (F_samp i))
    (hlip : IsLipschitzOn X L F) {γ : ℕ → ℝ} (hγ_pos : ∀ k, 0 < γ k)
    {iSeq iHatSeq : ℕ → Ω → ι} (hi : Adapted ℱHat iSeq)
    (hiHat : ∀ k, Measurable[ℱ (k + 1)] (iHatSeq k)) {x0 : E} (hx0 : x0 ∈ X)
    {xStar : E} (hxStar : xStar ∈ X)
    (hunb : IsUnbiasedOracle μ ℱ F F_samp
      (segIter X hne hclosed.isComplete hconv F_samp γ γ iSeq iHatSeq (fun _ ↦ x0)) iSeq)
    (hunbHat : IsUnbiasedOracle μ ℱHat F F_samp
      (segExtrap X hne hclosed.isComplete hconv F_samp γ γ iSeq iHatSeq (fun _ ↦ x0)) iHatSeq)
    (hvar : HasGeneralizedVarianceBound μ ℱ F F_samp
      (segIter X hne hclosed.isComplete hconv F_samp γ γ iSeq iHatSeq (fun _ ↦ x0))
      iSeq xStar A σ)
    (hvarHat : HasGeneralizedVarianceBound μ ℱHat F F_samp
      (segExtrap X hne hclosed.isComplete hconv F_samp γ γ iSeq iHatSeq (fun _ ↦ x0))
      iHatSeq xStar A σ)
    (k : ℕ) :
    MemLp (fun ω ↦
      segIter X hne hclosed.isComplete hconv F_samp γ γ iSeq iHatSeq (fun _ ↦ x0) k ω - xStar)
      2 μ :=
  (memLp_two_iseg_iter_and_extrap hle1 hle2 hne hclosed hconv hF_meas hlip hγ_pos hi hiHat
    hx0 hxStar hunb hunbHat hvar hvarHat k).1

/-- Square-integrability of centered `I-SEG` extrapolated iterates `xHat_k - xStar` under
unbiasedness and a generalized conditional variance bound. -/
theorem memLp_two_isegExtrap_sub {E Ω ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {ℱ ℱHat : Filtration ℕ mΩ} (hle1 : ∀ k, ℱ k ≤ ℱHat k) (hle2 : ∀ k, ℱHat k ≤ ℱ (k + 1))
    {X : Set E} (hne : X.Nonempty) (hclosed : IsClosed X) (hconv : Convex ℝ X)
    {F : E → E} {F_samp : ι → E → E} {L A σ : ℝ} (hF_meas : ∀ i, Measurable (F_samp i))
    (hlip : IsLipschitzOn X L F) {γ : ℕ → ℝ} (hγ_pos : ∀ k, 0 < γ k)
    {iSeq iHatSeq : ℕ → Ω → ι} (hi : Adapted ℱHat iSeq)
    (hiHat : ∀ k, Measurable[ℱ (k + 1)] (iHatSeq k)) {x0 : E} (hx0 : x0 ∈ X)
    {xStar : E} (hxStar : xStar ∈ X)
    (hunb : IsUnbiasedOracle μ ℱ F F_samp
      (segIter X hne hclosed.isComplete hconv F_samp γ γ iSeq iHatSeq (fun _ ↦ x0)) iSeq)
    (hunbHat : IsUnbiasedOracle μ ℱHat F F_samp
      (segExtrap X hne hclosed.isComplete hconv F_samp γ γ iSeq iHatSeq (fun _ ↦ x0)) iHatSeq)
    (hvar : HasGeneralizedVarianceBound μ ℱ F F_samp
      (segIter X hne hclosed.isComplete hconv F_samp γ γ iSeq iHatSeq (fun _ ↦ x0))
      iSeq xStar A σ)
    (hvarHat : HasGeneralizedVarianceBound μ ℱHat F F_samp
      (segExtrap X hne hclosed.isComplete hconv F_samp γ γ iSeq iHatSeq (fun _ ↦ x0))
      iHatSeq xStar A σ)
    (k : ℕ) :
    MemLp (fun ω ↦
      segExtrap X hne hclosed.isComplete hconv F_samp γ γ iSeq iHatSeq (fun _ ↦ x0) k ω - xStar)
      2 μ :=
  (memLp_two_iseg_iter_and_extrap hle1 hle2 hne hclosed hconv hF_meas hlip hγ_pos hi hiHat
    hx0 hxStar hunb hunbHat hvar hvarHat k).2

private lemma iseg_second_moment_growth_condExp_le {E Ω ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {𝒢 : Filtration ℕ mΩ}
    {X : Set E} {F : E → E} {F_samp : ι → E → E} {L A σ : ℝ}
    (hlip : IsLipschitzOn X L F) {z : ℕ → Ω → E} {idx : ℕ → Ω → ι} {xStar : E}
    (hxStar : xStar ∈ X) (hz_mem : ∀ k ω, z k ω ∈ X)
    (hz_adp : StronglyAdapted 𝒢 z) (hz_L2 : ∀ k, MemLp (fun ω ↦ z k ω - xStar) 2 μ)
    (hunb : IsUnbiasedOracle μ 𝒢 F F_samp z idx)
    (hvar : HasGeneralizedVarianceBound μ 𝒢 F F_samp z idx xStar A σ) (k : ℕ) :
    μ[fun ω ↦ ‖F_samp (idx k ω) (z k ω)‖ ^ 2 | 𝒢 k] ≤ᵐ[μ]
      fun ω ↦ (A + 2 * L ^ 2) * ‖z k ω - xStar‖ ^ 2 + (σ ^ 2 + 2 * ‖F xStar‖ ^ 2) := by
  let Z : Ω → E := fun ω ↦ F (z k ω)
  let Y : Ω → E := fun ω ↦ F_samp (idx k ω) (z k ω)
  have hL_pos : 0 < L := hlip.pos
  have hZ_meas : StronglyMeasurable[𝒢 k] Z :=
    stronglyMeasurable_comp_continuousOn hlip.continuousOn (hz_adp k) (hz_mem k)
  have hZ_L2 : MemLp Z 2 μ := by
    refine (((hz_L2 k).norm.const_mul L).add (memLp_const ‖F xStar‖)).mono'
      ((hZ_meas.mono (𝒢.le k)).aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
    simp only [Pi.add_apply]; dsimp only [Z]
    have hlip_z := hlip.norm_sub_le (hz_mem k ω) hxStar
    linarith [norm_le_norm_sub_add (F (z k ω)) (F xStar)]
  have hY_L2 := memLp_two_sample_of_memLp_sub hlip hxStar (hz_mem k) (hz_L2 k)
    (hunb.integrable_sample k) (hvar.integrable_sq k)
  have hZ_sq_int := hZ_L2.integrable_norm_pow (by norm_num)
  have hZY_int : Integrable (fun ω ↦ inner ℝ (Z ω) (Y ω)) μ :=
    integrable_inner_of_integrable_norm_sq ((hZ_meas.mono (𝒢.le k)).aestronglyMeasurable)
      (hunb.integrable_sample k).aestronglyMeasurable hZ_sq_int
      (hY_L2.integrable_norm_pow (by norm_num))
  have hsplit : (fun ω ↦ ‖Y ω‖ ^ 2) =
      ((fun ω ↦ ‖F (z k ω) - F_samp (idx k ω) (z k ω)‖ ^ 2) +
        (fun ω ↦ 2 * inner ℝ (Z ω) (Y ω))) - fun ω ↦ ‖Z ω‖ ^ 2 := by
    ext ω; simp only [Z, Y, Pi.sub_apply, Pi.add_apply, norm_sub_sq_real]; ring
  have hce_Z : μ[fun ω ↦ ‖Z ω‖ ^ 2 | 𝒢 k] = fun ω ↦ ‖Z ω‖ ^ 2 :=
    condExp_of_stronglyMeasurable (𝒢.le k) (hZ_meas.norm.pow 2) hZ_sq_int
  have hpull : μ[fun ω ↦ inner ℝ (Z ω) (Y ω) | 𝒢 k] =ᵐ[μ] fun ω ↦ inner ℝ (Z ω) (μ[Y | 𝒢 k] ω) :=
    condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hZ_meas hZY_int (hunb.integrable_sample k)
  have hce_ZY : μ[fun ω ↦ 2 * inner ℝ (Z ω) (Y ω) | 𝒢 k] =ᵐ[μ] fun ω ↦ 2 * ‖Z ω‖ ^ 2 := by
    rw [show (fun ω ↦ 2 * inner ℝ (Z ω) (Y ω)) = (2 : ℝ) • fun ω ↦ inner ℝ (Z ω) (Y ω) by
      ext ω; simp [smul_eq_mul]]
    filter_upwards [condExp_smul (2 : ℝ) (fun ω ↦ inner ℝ (Z ω) (Y ω)) (𝒢 k),
      hpull, hunb.condExp_ae_eq k] with ω hs hp hun
    simp only [Pi.smul_apply, smul_eq_mul] at hs
    rw [hs, hp, hun, real_inner_self_eq_norm_sq]
  filter_upwards [condExp_sub ((hvar.integrable_sq k).add (hZY_int.const_mul 2)) hZ_sq_int (𝒢 k),
    condExp_add (hvar.integrable_sq k) (hZY_int.const_mul 2) (𝒢 k),
    hce_ZY, hvar.condExp_le k] with ω hs ha hzy hv
  rw [hsplit, hs, Pi.sub_apply, ha, Pi.add_apply, hce_Z, hzy]
  have hZ1 := hlip.norm_sub_le (hz_mem k ω) hxStar
  have hZ2 := norm_le_norm_sub_add (F (z k ω)) (F xStar)
  have hZ_bound : ‖Z ω‖ ^ 2 ≤ 2 * ‖F xStar‖ ^ 2 + 2 * L ^ 2 * ‖z k ω - xStar‖ ^ 2 := by
    nlinarith [norm_nonneg (Z ω), sq_nonneg (‖F xStar‖ - L * ‖z k ω - xStar‖)]
  linarith

/-- Conditional one-step squared-distance growth bounds for symmetric-step `I-SEG` under
monotonicity, mean `L`-Lipschitzness, conditional unbiasedness, generalized conditional variance
bounds, and step sizes `0 < γ k ≤ 1 / Real.sqrt (A + 2 * L ^ 2)`. -/
theorem iseg_dist_to_sol_growth_control {E Ω ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {ℱ ℱHat : Filtration ℕ mΩ} (hle1 : ∀ k, ℱ k ≤ ℱHat k) (hle2 : ∀ k, ℱHat k ≤ ℱ (k + 1))
    {X : Set E} (hne : X.Nonempty) (hclosed : IsClosed X) (hconv : Convex ℝ X)
    {F : E → E} {F_samp : ι → E → E} {L A σ : ℝ} (hF_meas : ∀ i, Measurable (F_samp i))
    (hmono : GameTheory.IsMonotoneOperatorOn X F) (hlip : IsLipschitzOn X L F)
    {xStar : E} (hxStar : IsMintyVIPSol X F xStar)
    {γ : ℕ → ℝ} (hγ_pos : ∀ k, 0 < γ k)
    (hγ_le : ∀ k, γ k ≤ 1 / Real.sqrt (A + 2 * L ^ 2))
    {iSeq iHatSeq : ℕ → Ω → ι} (hi : Adapted ℱHat iSeq)
    (hiHat : ∀ k, Measurable[ℱ (k + 1)] (iHatSeq k)) {x0 : E} (hx0 : x0 ∈ X)
    (hunb : IsUnbiasedOracle μ ℱ F F_samp
      (segIter X hne hclosed.isComplete hconv F_samp γ γ iSeq iHatSeq (fun _ ↦ x0)) iSeq)
    (hunbHat : IsUnbiasedOracle μ ℱHat F F_samp
      (segExtrap X hne hclosed.isComplete hconv F_samp γ γ iSeq iHatSeq (fun _ ↦ x0)) iHatSeq)
    (hvar : HasGeneralizedVarianceBound μ ℱ F F_samp
      (segIter X hne hclosed.isComplete hconv F_samp γ γ iSeq iHatSeq (fun _ ↦ x0))
      iSeq xStar A σ)
    (hvarHat : HasGeneralizedVarianceBound μ ℱHat F F_samp
      (segExtrap X hne hclosed.isComplete hconv F_samp γ γ iSeq iHatSeq (fun _ ↦ x0))
      iHatSeq xStar A σ)
    (k : ℕ) :
    let x := segIter X hne hclosed.isComplete hconv F_samp γ γ iSeq iHatSeq (fun _ ↦ x0)
    let xHat := segExtrap X hne hclosed.isComplete hconv F_samp γ γ iSeq iHatSeq (fun _ ↦ x0)
    let ν := A + 2 * L ^ 2
    let σStarSq := σ ^ 2 + 2 * ‖F xStar‖ ^ 2
    (μ[fun ω ↦ ‖xHat k ω - xStar‖ ^ 2 | ℱ k] ≤ᵐ[μ]
      fun ω ↦ (1 + (γ k) ^ 2 * ν) * ‖x k ω - xStar‖ ^ 2 + (γ k) ^ 2 * σStarSq) ∧
    (μ[fun ω ↦ ‖x (k + 1) ω - xStar‖ ^ 2 | ℱ k] ≤ᵐ[μ]
      fun ω ↦ (1 + 6 * (γ k) ^ 2 * ν) * ‖x k ω - xStar‖ ^ 2 + 6 * (γ k) ^ 2 * σStarSq) := by
  intro x xHat ν σStarSq
  have hcomp : IsComplete X := hclosed.isComplete
  have hL_pos : 0 < L := hlip.pos
  have hA_nn : 0 ≤ A := hvar.nonneg_A
  have hν_pos : 0 < ν := by positivity
  have hγk : 0 < γ k := hγ_pos k
  have hγ_nu : (γ k) ^ 2 * ν ≤ 1 := by
    have hk := hγ_le k; dsimp only [ν] at hk ⊢
    have h1 : (γ k) ^ 2 ≤ (1 / Real.sqrt ν) ^ 2 := by
      nlinarith [hk, hγk.le, show 0 ≤ 1 / Real.sqrt ν by positivity]
    rw [div_pow, one_pow, Real.sq_sqrt hν_pos.le] at h1
    exact (le_div_iff₀ hν_pos).mp h1
  have hx_mem : ∀ m ω, x m ω ∈ X := fun m ω ↦
    segIter_mem hne hcomp hconv F_samp γ γ iSeq iHatSeq (x0 := fun _ ↦ x0) (ω := ω) hx0 m
  have hxHat_mem : ∀ m ω, xHat m ω ∈ X := fun m ω ↦
    segExtrap_mem hne hcomp hconv F_samp γ γ iSeq iHatSeq (fun _ ↦ x0) m ω
  have hx_adp := stronglyAdapted_segIter hle1 hle2 hne hcomp hconv hF_meas γ γ hi hiHat
    stronglyMeasurable_const (x0 := fun _ ↦ x0)
  have hxHat_adp := stronglyAdapted_segExtrap hle1 hle2 hne hcomp hconv hF_meas γ γ hi hiHat
    stronglyMeasurable_const (x0 := fun _ ↦ x0)
  have hx_L2 := memLp_two_isegIter_sub hle1 hle2 hne hclosed hconv hF_meas hlip hγ_pos hi hiHat
    hx0 hxStar.mem hunb hunbHat hvar hvarHat
  have hxHat_L2 := memLp_two_isegExtrap_sub hle1 hle2 hne hclosed hconv hF_meas hlip hγ_pos hi
    hiHat hx0 hxStar.mem hunb hunbHat hvar hvarHat
  let G : Ω → E := fun ω ↦ F_samp (iSeq k ω) (x k ω)
  let GHat : Ω → E := fun ω ↦ F_samp (iHatSeq k ω) (xHat k ω)
  have hG_L2 := memLp_two_sample_of_memLp_sub hlip hxStar.mem (hx_mem k) (hx_L2 k)
    (hunb.integrable_sample k) (hvar.integrable_sq k)
  have hGHat_L2 := memLp_two_sample_of_memLp_sub hlip hxStar.mem (hxHat_mem k) (hxHat_L2 k)
    (hunbHat.integrable_sample k) (hvarHat.integrable_sq k)
  have hx_sq_int := (hx_L2 k).integrable_norm_pow (by norm_num)
  have hxHat_sq_int := (hxHat_L2 k).integrable_norm_pow (by norm_num)
  have hG_sq_int := hG_L2.integrable_norm_pow (by norm_num)
  have hGHat_sq_int := hGHat_L2.integrable_norm_pow (by norm_num)
  have hG_cond := iseg_second_moment_growth_condExp_le hlip hxStar.mem hx_mem hx_adp hx_L2
    hunb hvar k
  have hGHat_cond := iseg_second_moment_growth_condExp_le hlip hxStar.mem hxHat_mem hxHat_adp
    hxHat_L2 hunbHat hvarHat k
  have hHat_bound : μ[fun ω ↦ ‖xHat k ω - xStar‖ ^ 2 | ℱ k] ≤ᵐ[μ]
      fun ω ↦ (1 + (γ k) ^ 2 * ν) * ‖x k ω - xStar‖ ^ 2 + (γ k) ^ 2 * σStarSq := by
    let T1 : Ω → ℝ := fun ω ↦ ‖x k ω - xStar‖ ^ 2
    let T2 : Ω → ℝ := fun ω ↦ -2 * γ k * inner ℝ (x k ω - xStar) (G ω)
    let T3 : Ω → ℝ := fun ω ↦ (γ k) ^ 2 * ‖G ω‖ ^ 2
    have hT2_in : Integrable (fun ω ↦ inner ℝ (x k ω - xStar) (G ω)) μ :=
      integrable_inner_of_integrable_norm_sq (hx_L2 k).aestronglyMeasurable
        (hunb.integrable_sample k).aestronglyMeasurable hx_sq_int hG_sq_int
    have hT2_int : Integrable T2 μ := hT2_in.const_mul (-2 * γ k)
    have hT3_int : Integrable T3 μ := hG_sq_int.const_mul ((γ k) ^ 2)
    have hmono_ce := condExp_mono (m := ℱ k) hxHat_sq_int ((hx_sq_int.add hT2_int).add hT3_int)
      (ae_of_all _ fun ω ↦ by
        have hproj := norm_hilbertProjection_sub_of_mem hne hcomp hconv
          (x k ω - γ k • G ω) hxStar.mem
        rw [← segExtrap_eq X hne hcomp hconv F_samp γ γ iSeq iHatSeq (fun _ ↦ x0) k ω,
          show (x k ω - γ k • G ω) - xStar = (x k ω - xStar) - γ k • G ω by abel] at hproj
        have hsq : ‖xHat k ω - xStar‖ ^ 2 ≤ ‖(x k ω - xStar) - γ k • G ω‖ ^ 2 := by
          nlinarith [norm_nonneg (xHat k ω - xStar)]
        rw [norm_sub_sq_real (x k ω - xStar) (γ k • G ω), real_inner_smul_right, norm_smul,
          Real.norm_of_nonneg hγk.le, mul_pow] at hsq
        simp only [Pi.add_apply]; dsimp only [T1, T2, T3]; linarith)
    have hT1_ce : μ[T1 | ℱ k] = T1 := condExp_of_stronglyMeasurable (ℱ.le k)
      (((hx_adp k).sub stronglyMeasurable_const).norm.pow 2) hx_sq_int
    have hT2_ce : μ[T2 | ℱ k] ≤ᵐ[μ] 0 := by
      have hpull : μ[fun ω ↦ inner ℝ (x k ω - xStar) (G ω) | ℱ k] =ᵐ[μ]
          fun ω ↦ inner ℝ (x k ω - xStar) (μ[G | ℱ k] ω) :=
        condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ)
          ((hx_adp k).sub stronglyMeasurable_const) hT2_in (hunb.integrable_sample k)
      rw [show T2 = (-2 * γ k) • fun ω ↦ inner ℝ (x k ω - xStar) (G ω) by
        ext ω; simp [T2, smul_eq_mul]]
      filter_upwards [condExp_smul (-2 * γ k) (fun ω ↦ inner ℝ (x k ω - xStar) (G ω)) (ℱ k),
        hpull, hunb.condExp_ae_eq k] with ω hs hp hun
      simp only [Pi.smul_apply, smul_eq_mul] at hs
      rw [hs, hp, hun, real_inner_comm]
      have hnn := inner_nonneg_of_isMintyVIPSol hconv hmono hlip.continuousOn hxStar (hx_mem k ω)
      simp only [Pi.zero_apply]; nlinarith
    have hT3_ce : μ[T3 | ℱ k] ≤ᵐ[μ]
        fun ω ↦ (γ k) ^ 2 * (ν * ‖x k ω - xStar‖ ^ 2 + σStarSq) := by
      rw [show T3 = (γ k) ^ 2 • fun ω ↦ ‖G ω‖ ^ 2 by ext ω; simp [T3, smul_eq_mul]]
      filter_upwards [condExp_smul ((γ k) ^ 2) (fun ω ↦ ‖G ω‖ ^ 2) (ℱ k), hG_cond] with ω hs hg
      simp only [Pi.smul_apply, smul_eq_mul] at hs
      rw [hs]; exact mul_le_mul_of_nonneg_left hg (sq_nonneg _)
    filter_upwards [hmono_ce, condExp_add (hx_sq_int.add hT2_int) hT3_int (ℱ k),
      condExp_add hx_sq_int hT2_int (ℱ k), hT2_ce, hT3_ce] with ω hm h1 h2 ht2 ht3
    rw [h1, Pi.add_apply, h2, Pi.add_apply, hT1_ce] at hm
    have ht2' : μ[T2 | ℱ k] ω ≤ 0 := ht2
    dsimp only [T1] at hm; linarith
  refine ⟨hHat_bound, ?_⟩
  let U1 : Ω → ℝ := fun ω ↦ ‖x k ω - xStar‖ ^ 2
  let U2 : Ω → ℝ := fun ω ↦ 2 * (γ k) ^ 2 * ‖G ω‖ ^ 2
  let U3 : Ω → ℝ := fun ω ↦ 2 * (γ k) ^ 2 * ‖GHat ω‖ ^ 2
  let U4 : Ω → ℝ := fun ω ↦ -2 * γ k * inner ℝ (xHat k ω - xStar) (GHat ω)
  have hU2_int : Integrable U2 μ := hG_sq_int.const_mul (2 * (γ k) ^ 2)
  have hU3_int : Integrable U3 μ := hGHat_sq_int.const_mul (2 * (γ k) ^ 2)
  have hU4_in : Integrable (fun ω ↦ inner ℝ (xHat k ω - xStar) (GHat ω)) μ :=
    integrable_inner_of_integrable_norm_sq (hxHat_L2 k).aestronglyMeasurable
      (hunbHat.integrable_sample k).aestronglyMeasurable hxHat_sq_int hGHat_sq_int
  have hU4_int : Integrable U4 μ := hU4_in.const_mul (-2 * γ k)
  have hmono2 := condExp_mono (m := ℱ k) ((hx_L2 (k + 1)).integrable_norm_pow (by norm_num))
    (((hx_sq_int.add hU2_int).add hU3_int).add hU4_int) (ae_of_all _ fun ω ↦ by
      have hkey := segIter_first_key_bound hne hcomp hconv F_samp γ γ iSeq iHatSeq
        (fun _ ↦ x0) k ω hxStar.mem
      change 0 ≤ (1 / 2 : ℝ) * (‖xStar - x k ω‖ ^ 2 - ‖xStar - x (k + 1) ω‖ ^ 2) -
        (1 / 2 : ℝ) * ‖x (k + 1) ω - xHat k ω‖ ^ 2 - (1 / 2 : ℝ) * ‖xHat k ω - x k ω‖ ^ 2 +
        inner ℝ (γ k • G ω - γ k • GHat ω) (x (k + 1) ω - xHat k ω) -
        γ k * inner ℝ (GHat ω) (xHat k ω - xStar) at hkey
      have hcomm : inner ℝ (GHat ω) (xHat k ω - xStar) = inner ℝ (xHat k ω - xStar) (GHat ω) :=
        real_inner_comm _ _
      rw [norm_sub_rev xStar (x k ω), norm_sub_rev xStar (x (k + 1) ω), ← smul_sub,
        real_inner_smul_left, hcomm] at hkey
      have hy := mul_le_mul_of_nonneg_left
        (young_inner_le hγk (G ω - GHat ω) (x (k + 1) ω - xHat k ω)) (by positivity : 0 ≤ 2 * γ k)
      have hc : (2 * γ k) * (1 / (2 * γ k)) = 1 := by field_simp [hγk.ne']
      have hsq : ‖G ω - GHat ω‖ ^ 2 ≤ 2 * ‖G ω‖ ^ 2 + 2 * ‖GHat ω‖ ^ 2 := by
        nlinarith [norm_sub_le (G ω) (GHat ω), norm_nonneg (G ω - GHat ω),
          sq_nonneg (‖G ω‖ - ‖GHat ω‖)]
      have hmul := mul_le_mul_of_nonneg_left hsq (sq_nonneg (γ k))
      simp only [Pi.add_apply]; dsimp only [U1, U2, U3, U4]
      nlinarith [sq_nonneg ‖xHat k ω - x k ω‖])
  have hU1_ce : μ[U1 | ℱ k] = U1 := condExp_of_stronglyMeasurable (ℱ.le k)
    (((hx_adp k).sub stronglyMeasurable_const).norm.pow 2) hx_sq_int
  have hU2_ce : μ[U2 | ℱ k] ≤ᵐ[μ]
      fun ω ↦ 2 * (γ k) ^ 2 * (ν * ‖x k ω - xStar‖ ^ 2 + σStarSq) := by
    rw [show U2 = (2 * (γ k) ^ 2) • fun ω ↦ ‖G ω‖ ^ 2 by ext ω; simp [U2, smul_eq_mul]]
    filter_upwards [condExp_smul (2 * (γ k) ^ 2) (fun ω ↦ ‖G ω‖ ^ 2) (ℱ k), hG_cond] with ω hs hg
    simp only [Pi.smul_apply, smul_eq_mul] at hs
    rw [hs]; exact mul_le_mul_of_nonneg_left hg (by positivity)
  have hU3_ce : μ[U3 | ℱ k] ≤ᵐ[μ] fun ω ↦ 2 * (γ k) ^ 2 *
      (ν * ((1 + (γ k) ^ 2 * ν) * ‖x k ω - xStar‖ ^ 2 + (γ k) ^ 2 * σStarSq) + σStarSq) := by
    have hU3_hat : μ[U3 | ℱHat k] ≤ᵐ[μ]
        fun ω ↦ 2 * (γ k) ^ 2 * (ν * ‖xHat k ω - xStar‖ ^ 2 + σStarSq) := by
      rw [show U3 = (2 * (γ k) ^ 2) • fun ω ↦ ‖GHat ω‖ ^ 2 by ext ω; simp [U3, smul_eq_mul]]
      filter_upwards [condExp_smul (2 * (γ k) ^ 2) (fun ω ↦ ‖GHat ω‖ ^ 2) (ℱHat k),
        hGHat_cond] with ω hs hg
      simp only [Pi.smul_apply, smul_eq_mul] at hs
      rw [hs]; exact mul_le_mul_of_nonneg_left hg (by positivity)
    let R_hat : Ω → ℝ := fun ω ↦ 2 * (γ k) ^ 2 * (ν * ‖xHat k ω - xStar‖ ^ 2 + σStarSq)
    have hm1 := condExp_mono (m := ℱ k) integrable_condExp
      (((hxHat_sq_int.const_mul ν).add (integrable_const σStarSq)).const_mul _ : Integrable R_hat μ)
      hU3_hat
    have hR_hat_eq : R_hat = (2 * (γ k) ^ 2 * ν) • (fun ω ↦ ‖xHat k ω - xStar‖ ^ 2) +
        fun _ ↦ 2 * (γ k) ^ 2 * σStarSq := by
      ext ω; simp only [R_hat, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have ha1 := condExp_add (hxHat_sq_int.smul (2 * (γ k) ^ 2 * ν))
      (integrable_const (2 * (γ k) ^ 2 * σStarSq)) (ℱ k)
    have hce_c : μ[(fun _ : Ω ↦ 2 * (γ k) ^ 2 * σStarSq) | ℱ k] =
        fun _ ↦ 2 * (γ k) ^ 2 * σStarSq := condExp_const (ℱ.le k) _
    filter_upwards [condExp_condExp_of_le (hle1 k) (ℱHat.le k) (f := U3), hm1, ha1,
      condExp_smul (2 * (γ k) ^ 2 * ν) (fun ω ↦ ‖xHat k ω - xStar‖ ^ 2) (ℱ k),
      hHat_bound] with ω ht h1 hadd hsm hxhat
    have hR_ce : μ[R_hat | ℱ k] ω =
        2 * (γ k) ^ 2 * ν * μ[fun ω' ↦ ‖xHat k ω' - xStar‖ ^ 2 | ℱ k] ω +
          2 * (γ k) ^ 2 * σStarSq := by
      rw [hR_hat_eq, hadd, Pi.add_apply, hce_c, hsm, Pi.smul_apply, smul_eq_mul]
    change μ[μ[U3 | ℱHat k] | ℱ k] ω ≤ μ[R_hat | ℱ k] ω at h1
    have hmul := mul_le_mul_of_nonneg_left hxhat (by positivity : 0 ≤ 2 * (γ k) ^ 2 * ν)
    linarith [ht, h1, hR_ce, hmul]
  have hU4_hat : μ[U4 | ℱHat k] ≤ᵐ[μ] fun _ ↦ 0 := by
    have hpull : μ[fun ω ↦ inner ℝ (xHat k ω - xStar) (GHat ω) | ℱHat k] =ᵐ[μ]
        fun ω ↦ inner ℝ (xHat k ω - xStar) (μ[GHat | ℱHat k] ω) :=
      condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ)
        ((hxHat_adp k).sub stronglyMeasurable_const) hU4_in (hunbHat.integrable_sample k)
    rw [show U4 = (-2 * γ k) • fun ω ↦ inner ℝ (xHat k ω - xStar) (GHat ω) by
      ext ω; simp [U4, smul_eq_mul]]
    filter_upwards [condExp_smul (-2 * γ k) (fun ω ↦ inner ℝ (xHat k ω - xStar) (GHat ω))
      (ℱHat k), hpull, hunbHat.condExp_ae_eq k] with ω hs hp hun
    simp only [Pi.smul_apply, smul_eq_mul] at hs
    rw [hs, hp, hun, real_inner_comm]
    have hnn := inner_nonneg_of_isMintyVIPSol hconv hmono hlip.continuousOn hxStar (hxHat_mem k ω)
    nlinarith
  have hU4_ce := condExp_tower_const_le (hle1 k) (ℱHat.le k) hU4_hat
  filter_upwards [hmono2, condExp_add ((hx_sq_int.add hU2_int).add hU3_int) hU4_int (ℱ k),
    condExp_add (hx_sq_int.add hU2_int) hU3_int (ℱ k), condExp_add hx_sq_int hU2_int (ℱ k),
    hU2_ce, hU3_ce, hU4_ce] with ω hm h1 h2 h3 hu2 hu3 hu4
  rw [h1, Pi.add_apply, h2, Pi.add_apply, h3, Pi.add_apply, hU1_ce] at hm
  have hσ_nn : 0 ≤ σStarSq := by positivity
  have h1' : 1 + (γ k) ^ 2 * ν ≤ 2 := by linarith
  have h2' := mul_le_mul_of_nonneg_left h1' (by positivity : 0 ≤ 2 * (γ k) ^ 2 * ν)
  have h3' : 2 * (γ k) ^ 2 * ν * ((γ k) ^ 2 * σStarSq) ≤ 2 * (γ k) ^ 2 * σStarSq := by
    have : ν * (γ k) ^ 2 ≤ 1 := by linarith
    nlinarith [sq_nonneg (γ k)]
  have hquad : 2 * (γ k) ^ 2 *
      (ν * ((1 + (γ k) ^ 2 * ν) * ‖x k ω - xStar‖ ^ 2 + (γ k) ^ 2 * σStarSq) + σStarSq) ≤
      4 * (γ k) ^ 2 * ν * ‖x k ω - xStar‖ ^ 2 + 4 * (γ k) ^ 2 * σStarSq := by
    nlinarith [sq_nonneg ‖x k ω - xStar‖]
  have hu4' : μ[U4 | ℱ k] ω ≤ 0 := hu4
  dsimp only [U1] at hm; linarith

end ISegGrowthControl

/-! ### Unbounded-Domain High-Probability Restricted-Gap Bound for I-SEG -/

section ISegHighProb

private lemma iseg_pointwise_gap_sum_le {E Ω ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Set E} (hne : X.Nonempty) (hcomp : IsComplete X) (hconv : Convex ℝ X)
    {F : E → E} {F_samp : ι → E → E} (hmono : GameTheory.IsMonotoneOperatorOn X F)
    {γ : ℕ → ℝ} (hγ_pos : ∀ k, 0 < γ k) (hγ_anti : Antitone γ) (iSeq iHatSeq : ℕ → Ω → ι)
    {x0 xStar : E} (hxStar : xStar ∈ X) {D : ℝ} (hD : 0 ≤ D) {ω : Ω} {N : ℕ}
    (hstay : ∀ k : ℕ,
      ‖segIter X hne hcomp hconv F_samp γ γ iSeq iHatSeq (fun _ ↦ x0) k ω - xStar‖ ≤ D / 2)
    {A_evt : ℕ → Set Ω} (hω_A : ∀ k, ω ∈ A_evt k) :
    let x := segIter X hne hcomp hconv F_samp γ γ iSeq iHatSeq (fun _ ↦ x0)
    let xHat := segExtrap X hne hcomp hconv F_samp γ γ iSeq iHatSeq (fun _ ↦ x0)
    let G := fun k ω' ↦ F_samp (iSeq k ω') (x k ω')
    let GHat := fun k ω' ↦ F_samp (iHatSeq k ω') (xHat k ω')
    let Δ := fun k ω' ↦ F (xHat k ω') - GHat k ω'
    let ΔTilde := fun k ↦ (A_evt k).indicator (Δ k)
    let sTilde := fun k ω' ↦ inner ℝ (ΔTilde k ω') (x k ω' - xStar)
    let R_tilde := fun ω' ↦ (1 / 2 : ℝ) * ∑ k ∈ Finset.range (N + 1),
      γ k * (A_evt k).indicator (fun ω'' ↦ ‖G k ω'' - GHat k ω''‖ ^ 2 + ‖Δ k ω''‖ ^ 2) ω'
    let S_upper := fun ω' ↦
      |∑ k ∈ Finset.range (N + 1), sTilde k ω'| +
        (D / 2) * ‖∑ k ∈ Finset.range (N + 1), ΔTilde k ω'‖
    ballGap X F xStar (D / 2) (ergodicAvg (fun k ↦ xHat k ω) N) ≤
      ((N + 1 : ℝ)⁻¹) * (D ^ 2 / (2 * γ (N + 1)) + R_tilde ω + S_upper ω) := by
  intro x xHat G GHat Δ ΔTilde sTilde R_tilde S_upper
  have hne_XZ : (X ∩ Metric.closedBall xStar (D / 2)).Nonempty :=
    ⟨xStar, hxStar, Metric.mem_closedBall_self (by positivity)⟩
  refine restrictedGap_ergodicAvg_le_of_sum_le hne_XZ fun u hu ↦ ?_
  have hu_dist : ‖u - xStar‖ ≤ D / 2 := by
    simpa only [Metric.mem_closedBall, dist_eq_norm] using hu.2
  have hstep : ∀ k ∈ Finset.range (N + 1),
      inner ℝ (F u) (xHat k ω - u) ≤
        (1 / (2 * γ k)) * (‖u - x k ω‖ ^ 2 - ‖u - x (k + 1) ω‖ ^ 2) +
          (γ k / 2) * (‖G k ω - GHat k ω‖ ^ 2 + ‖Δ k ω‖ ^ 2) +
          inner ℝ (ΔTilde k ω) (x k ω - xStar) + inner ℝ (ΔTilde k ω) (xStar - u) := by
    intro k _
    have hγk : 0 < γ k := hγ_pos k
    have hkey := segIter_first_key_bound hne hcomp hconv F_samp γ γ iSeq iHatSeq
      (fun _ ↦ x0) k ω hu.1
    change 0 ≤ (1 / 2 : ℝ) * (‖u - x k ω‖ ^ 2 - ‖u - x (k + 1) ω‖ ^ 2) -
      (1 / 2 : ℝ) * ‖x (k + 1) ω - xHat k ω‖ ^ 2 - (1 / 2 : ℝ) * ‖xHat k ω - x k ω‖ ^ 2 +
      inner ℝ (γ k • G k ω - γ k • GHat k ω) (x (k + 1) ω - xHat k ω) -
      γ k * inner ℝ (GHat k ω) (xHat k ω - u) at hkey
    rw [← smul_sub, real_inner_smul_left] at hkey
    have hy1 := mul_le_mul_of_nonneg_left
      (young_inner_le hγk (G k ω - GHat k ω) (x (k + 1) ω - xHat k ω)) hγk.le
    have hc1 : γ k * (1 / (2 * γ k)) = 1 / 2 := by field_simp [hγk.ne']
    have hghat_le : γ k * inner ℝ (GHat k ω) (xHat k ω - u) ≤
        (1 / 2 : ℝ) * (‖u - x k ω‖ ^ 2 - ‖u - x (k + 1) ω‖ ^ 2) -
          (1 / 2 : ℝ) * ‖xHat k ω - x k ω‖ ^ 2 + ((γ k) ^ 2 / 2) * ‖G k ω - GHat k ω‖ ^ 2 := by
      nlinarith
    have hdiv : inner ℝ (GHat k ω) (xHat k ω - u) ≤
        (1 / (2 * γ k)) * (‖u - x k ω‖ ^ 2 - ‖u - x (k + 1) ω‖ ^ 2) -
          (1 / (2 * γ k)) * ‖xHat k ω - x k ω‖ ^ 2 + (γ k / 2) * ‖G k ω - GHat k ω‖ ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hghat_le (inv_nonneg.mpr hγk.le)
      have h1 : (γ k)⁻¹ * (γ k * inner ℝ (GHat k ω) (xHat k ω - u)) =
          inner ℝ (GHat k ω) (xHat k ω - u) := by field_simp [hγk.ne']
      have h2 : (γ k)⁻¹ * ((1 / 2 : ℝ) * (‖u - x k ω‖ ^ 2 - ‖u - x (k + 1) ω‖ ^ 2) -
          (1 / 2 : ℝ) * ‖xHat k ω - x k ω‖ ^ 2 + ((γ k) ^ 2 / 2) * ‖G k ω - GHat k ω‖ ^ 2) =
          (1 / (2 * γ k)) * (‖u - x k ω‖ ^ 2 - ‖u - x (k + 1) ω‖ ^ 2) -
            (1 / (2 * γ k)) * ‖xHat k ω - x k ω‖ ^ 2 + (γ k / 2) * ‖G k ω - GHat k ω‖ ^ 2 := by
        field_simp [hγk.ne']
      linarith
    have hyoung2 := young_inner_le hγk (Δ k ω) (xHat k ω - x k ω)
    have hF_split : inner ℝ (F (xHat k ω)) (xHat k ω - u) =
        inner ℝ (GHat k ω) (xHat k ω - u) + inner ℝ (Δ k ω) (xHat k ω - x k ω) +
          inner ℝ (Δ k ω) (x k ω - xStar) + inner ℝ (Δ k ω) (xStar - u) := by
      rw [show F (xHat k ω) = GHat k ω + Δ k ω by dsimp only [Δ]; abel, inner_add_left]
      conv_lhs =>
        arg 2; rw [show xHat k ω - u = (xHat k ω - x k ω) + (x k ω - xStar) + (xStar - u) by abel,
          inner_add_right, inner_add_right]
      ring
    have hxhat_mem := segExtrap_mem hne hcomp hconv F_samp γ γ iSeq iHatSeq (fun _ ↦ x0) k ω
    have hm := GameTheory.isMonotoneOperatorOn_iff.mp hmono (xHat k ω) hxhat_mem u hu.1
    rw [inner_sub_left] at hm
    dsimp only [ΔTilde]; rw [Set.indicator_of_mem (hω_A k) (Δ k)]; linarith
  have hsum_main := Finset.sum_le_sum hstep
  simp only [Finset.sum_add_distrib] at hsum_main
  have htel := inv_step_telescope_sum_le hγ_pos hγ_anti hD hu.2 N fun k _ ↦ hstay k
  change ∑ k ∈ Finset.range (N + 1), (1 / (2 * γ k)) * (‖u - x k ω‖ ^ 2 - ‖u - x (k + 1) ω‖ ^ 2) ≤
    D ^ 2 / (2 * γ (N + 1)) at htel
  have hR_eq : ∑ k ∈ Finset.range (N + 1),
      (γ k / 2) * (‖G k ω - GHat k ω‖ ^ 2 + ‖Δ k ω‖ ^ 2) = R_tilde ω := by
    dsimp only [R_tilde]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Set.indicator_of_mem (hω_A k)]; ring
  have hS1 : ∑ k ∈ Finset.range (N + 1), inner ℝ (ΔTilde k ω) (x k ω - xStar) ≤
      |∑ k ∈ Finset.range (N + 1), sTilde k ω| := by
    simpa only [sTilde] using le_abs_self (∑ k ∈ Finset.range (N + 1), sTilde k ω)
  have hS2 : ∑ k ∈ Finset.range (N + 1), inner ℝ (ΔTilde k ω) (xStar - u) ≤
      (D / 2) * ‖∑ k ∈ Finset.range (N + 1), ΔTilde k ω‖ := by
    rw [← sum_inner, mul_comm (D / 2)]
    refine (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    simpa only [norm_sub_rev xStar u] using hu_dist
  dsimp only [S_upper]; linarith

private lemma iseg_stopped_R_tilde_bound {E Ω ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ ℱHat : Filtration ℕ mΩ} (hle1 : ∀ k, ℱ k ≤ ℱHat k)
    {X : Set E} (hne : X.Nonempty) (hcomp : IsComplete X) (hconv : Convex ℝ X)
    {F : E → E} {F_samp : ι → E → E} {L A σ : ℝ} (hlip : IsLipschitzOn X L F)
    {xStar : E} (hxStar : xStar ∈ X) {γ : ℕ → ℝ} (hγ_pos : ∀ k, 0 < γ k)
    (hγ_nu : ∀ k, (γ k) ^ 2 * (A + 2 * L ^ 2) ≤ 1)
    {iSeq iHatSeq : ℕ → Ω → ι} {x0 : E} (hx0 : x0 ∈ X)
    (hunb : IsUnbiasedOracle μ ℱ F F_samp
      (segIter X hne hcomp hconv F_samp γ γ iSeq iHatSeq (fun _ ↦ x0)) iSeq)
    (hunbHat : IsUnbiasedOracle μ ℱHat F F_samp
      (segExtrap X hne hcomp hconv F_samp γ γ iSeq iHatSeq (fun _ ↦ x0)) iHatSeq)
    (hvar : HasGeneralizedVarianceBound μ ℱ F F_samp
      (segIter X hne hcomp hconv F_samp γ γ iSeq iHatSeq (fun _ ↦ x0)) iSeq xStar A σ)
    (hvarHat : HasGeneralizedVarianceBound μ ℱHat F F_samp
      (segExtrap X hne hcomp hconv F_samp γ γ iSeq iHatSeq (fun _ ↦ x0)) iHatSeq xStar A σ)
    (hx_adp : StronglyAdapted ℱ
      (segIter X hne hcomp hconv F_samp γ γ iSeq iHatSeq (fun _ ↦ x0)))
    (hxHat_adp : StronglyAdapted ℱHat
      (segExtrap X hne hcomp hconv F_samp γ γ iSeq iHatSeq (fun _ ↦ x0)))
    (hx_L2 : ∀ k, MemLp (fun ω ↦
      segIter X hne hcomp hconv F_samp γ γ iSeq iHatSeq (fun _ ↦ x0) k ω - xStar) 2 μ)
    (hxHat_L2 : ∀ k, MemLp (fun ω ↦
      segExtrap X hne hcomp hconv F_samp γ γ iSeq iHatSeq (fun _ ↦ x0) k ω - xStar) 2 μ)
    (hxHat_cond : ∀ k,
      μ[fun ω ↦ ‖segExtrap X hne hcomp hconv F_samp γ γ iSeq iHatSeq (fun _ ↦ x0) k ω - xStar‖ ^ 2
        | ℱ k] ≤ᵐ[μ]
      fun ω ↦ (1 + (γ k) ^ 2 * (A + 2 * L ^ 2)) *
        ‖segIter X hne hcomp hconv F_samp γ γ iSeq iHatSeq (fun _ ↦ x0) k ω - xStar‖ ^ 2 +
        (γ k) ^ 2 * (σ ^ 2 + 2 * ‖F xStar‖ ^ 2))
    {A_evt : ℕ → Set Ω} (hA_meas : ∀ k, MeasurableSet[ℱ k] (A_evt k))
    {D_δ : ℝ} (hA_bound : ∀ k, ∀ ω ∈ A_evt k,
      ‖segIter X hne hcomp hconv F_samp γ γ iSeq iHatSeq (fun _ ↦ x0) k ω - xStar‖ ^ 2 ≤
        D_δ ^ 2 / 4)
    (N : ℕ) :
    let x := segIter X hne hcomp hconv F_samp γ γ iSeq iHatSeq (fun _ ↦ x0)
    let xHat := segExtrap X hne hcomp hconv F_samp γ γ iSeq iHatSeq (fun _ ↦ x0)
    let G := fun k ω' ↦ F_samp (iSeq k ω') (x k ω')
    let GHat := fun k ω' ↦ F_samp (iHatSeq k ω') (xHat k ω')
    let Δ := fun k ω' ↦ F (xHat k ω') - GHat k ω'
    let ν := A + 2 * L ^ 2
    let σStarSq := σ ^ 2 + 2 * ‖F xStar‖ ^ 2
    let R_tilde := fun ω' ↦ (1 / 2 : ℝ) * ∑ k ∈ Finset.range (N + 1),
      γ k * (A_evt k).indicator (fun ω'' ↦ ‖G k ω'' - GHat k ω''‖ ^ 2 + ‖Δ k ω''‖ ^ 2) ω'
    (∀ k, ∫ ω in A_evt k, ‖Δ k ω‖ ^ 2 ∂μ ≤ 2 * (ν * D_δ ^ 2 + σStarSq)) ∧
    Integrable R_tilde μ ∧
    ∫ ω, R_tilde ω ∂μ ≤ 8 * (ν * D_δ ^ 2 + σStarSq) * ∑ k ∈ Finset.range (N + 1), γ k := by
  intro x xHat G GHat Δ ν σStarSq R_tilde
  have hL_pos : 0 < L := hlip.pos
  have hA_nn : 0 ≤ A := hvar.nonneg_A
  have hσ_nn : 0 ≤ σ := hvar.nonneg_sigma
  have hν_pos : 0 < ν := by positivity
  have hx_mem : ∀ m ω, x m ω ∈ X := fun m ω ↦
    segIter_mem hne hcomp hconv F_samp γ γ iSeq iHatSeq (x0 := fun _ ↦ x0) (ω := ω) hx0 m
  have hxHat_mem : ∀ m ω, xHat m ω ∈ X := fun m ω ↦
    segExtrap_mem hne hcomp hconv F_samp γ γ iSeq iHatSeq (fun _ ↦ x0) m ω
  have hG_L2 : ∀ k, MemLp (G k) 2 μ := fun k ↦ memLp_two_sample_of_memLp_sub hlip hxStar
    (hx_mem k) (hx_L2 k) (hunb.integrable_sample k) (hvar.integrable_sq k)
  have hGHat_L2 : ∀ k, MemLp (GHat k) 2 μ := fun k ↦ memLp_two_sample_of_memLp_sub hlip hxStar
    (hxHat_mem k) (hxHat_L2 k) (hunbHat.integrable_sample k) (hvarHat.integrable_sq k)
  have hxHat_A_le : ∀ k,
      ∫ ω in A_evt k, ‖xHat k ω - xStar‖ ^ 2 ∂μ ≤ D_δ ^ 2 / 2 + (γ k) ^ 2 * σStarSq := fun k ↦ by
    refine setIntegral_le_const_of_condExp_le (ℱ.le k) (hA_meas k)
      ((hxHat_L2 k).integrable_norm_pow (by norm_num))
      ((((hx_L2 k).integrable_norm_pow (by norm_num)).const_mul _).add (integrable_const _))
      (hxHat_cond k) (by positivity) fun ω hωA ↦ ?_
    simp only [Pi.add_apply]; dsimp only [ν, σStarSq]
    have h1 := hA_bound k ω hωA; have h2 : 1 + (γ k) ^ 2 * ν ≤ 2 := by linarith [hγ_nu k]
    nlinarith [sq_nonneg ‖x k ω - xStar‖, sq_nonneg D_δ]
  have hΔ_int_le : ∀ k, ∫ ω in A_evt k, ‖Δ k ω‖ ^ 2 ∂μ ≤ 2 * (ν * D_δ ^ 2 + σStarSq) := fun k ↦ by
    have hlin := setIntegral_le_linear_of_condExp_le (ℱHat.le k) (hle1 k _ (hA_meas k))
      (hvarHat.integrable_sq k) ((hxHat_L2 k).integrable_norm_pow (by norm_num))
      (by positivity : 0 ≤ σ ^ 2) (hvarHat.condExp_le k)
    have h1 : A ≤ ν := by dsimp only [ν]; linarith [sq_nonneg L]
    have h2 : (γ k) ^ 2 * A ≤ 1 := (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)).trans (hγ_nu k)
    have h3 : σ ^ 2 ≤ σStarSq := by dsimp only [σStarSq]; linarith [sq_nonneg ‖F xStar‖]
    nlinarith [mul_le_mul_of_nonneg_left (hxHat_A_le k) hA_nn, sq_nonneg D_δ,
      show 0 ≤ σStarSq by positivity]
  have hG_int_le : ∀ k, ∫ ω in A_evt k, ‖G k ω‖ ^ 2 ∂μ ≤ ν * D_δ ^ 2 + σStarSq := fun k ↦ by
    refine setIntegral_le_const_of_condExp_le (ℱ.le k) (hA_meas k)
      ((hG_L2 k).integrable_norm_pow (by norm_num))
      ((((hx_L2 k).integrable_norm_pow (by norm_num)).const_mul ν).add (integrable_const _))
      (iseg_second_moment_growth_condExp_le hlip hxStar hx_mem hx_adp hx_L2 hunb hvar k)
      (by positivity) fun ω hωA ↦ ?_
    simp only [Pi.add_apply]; dsimp only [ν, σStarSq]
    nlinarith [hA_bound k ω hωA, sq_nonneg D_δ, hν_pos.le]
  have hGHat_int_le : ∀ k, ∫ ω in A_evt k, ‖GHat k ω‖ ^ 2 ∂μ ≤ 2 * (ν * D_δ ^ 2 + σStarSq) :=
    fun k ↦ by
    have hlin := setIntegral_le_linear_of_condExp_le (ℱHat.le k) (hle1 k _ (hA_meas k))
      ((hGHat_L2 k).integrable_norm_pow (by norm_num))
      ((hxHat_L2 k).integrable_norm_pow (by norm_num)) (by positivity : 0 ≤ σStarSq)
      (iseg_second_moment_growth_condExp_le hlip hxStar hxHat_mem hxHat_adp hxHat_L2
        hunbHat hvarHat k)
    nlinarith [hγ_nu k, mul_le_mul_of_nonneg_left (hxHat_A_le k) hν_pos.le, sq_nonneg D_δ,
      show 0 ≤ σStarSq by positivity]
  have hterm_int : ∀ k, Integrable (fun ω ↦ γ k *
      (A_evt k).indicator (fun ω'' ↦ ‖G k ω'' - GHat k ω''‖ ^ 2 + ‖Δ k ω''‖ ^ 2) ω) μ :=
    fun k ↦ ((((hG_L2 k).sub (hGHat_L2 k)).integrable_norm_pow (by norm_num)).add
      (hvarHat.integrable_sq k)).indicator ((ℱ.le k) _ (hA_meas k)) |>.const_mul _
  refine ⟨hΔ_int_le, (integrable_finsetSum _ fun k _ ↦ hterm_int k).const_mul _, ?_⟩
  dsimp only [R_tilde]; rw [integral_const_mul, integral_finsetSum _ fun k _ ↦ hterm_int k]
  have hterm_le : ∀ k, ∫ ω, γ k * (A_evt k).indicator
      (fun ω'' ↦ ‖G k ω'' - GHat k ω''‖ ^ 2 + ‖Δ k ω''‖ ^ 2) ω ∂μ ≤
      γ k * (8 * (ν * D_δ ^ 2 + σStarSq)) := fun k ↦ by
    have hAk := (ℱ.le k) _ (hA_meas k)
    rw [integral_const_mul, integral_indicator hAk]
    have h1_int : Integrable (fun ω ↦ ‖G k ω - GHat k ω‖ ^ 2 + ‖Δ k ω‖ ^ 2) μ :=
      (((hG_L2 k).sub (hGHat_L2 k)).integrable_norm_pow (by norm_num)).add (hvarHat.integrable_sq k)
    have hG2_int : Integrable (fun ω ↦ 2 * ‖G k ω‖ ^ 2) μ :=
      ((hG_L2 k).integrable_norm_pow (by norm_num)).const_mul 2
    have hGHat2_int : Integrable (fun ω ↦ 2 * ‖GHat k ω‖ ^ 2) μ :=
      ((hGHat_L2 k).integrable_norm_pow (by norm_num)).const_mul 2
    have h2_int : Integrable (fun ω ↦ 2 * ‖G k ω‖ ^ 2 + 2 * ‖GHat k ω‖ ^ 2) μ :=
      hG2_int.add hGHat2_int
    have h3_int : Integrable (fun ω ↦ (2 * ‖G k ω‖ ^ 2 + 2 * ‖GHat k ω‖ ^ 2) + ‖Δ k ω‖ ^ 2) μ :=
      h2_int.add (hvarHat.integrable_sq k)
    have hsp := setIntegral_mono_on h1_int.integrableOn h3_int.integrableOn hAk fun ω _ ↦ by
      have := norm_sub_le (G k ω) (GHat k ω)
      nlinarith [norm_nonneg (G k ω - GHat k ω), sq_nonneg (‖G k ω‖ - ‖GHat k ω‖)]
    have ha1 := integral_add (f := fun ω ↦ 2 * ‖G k ω‖ ^ 2 + 2 * ‖GHat k ω‖ ^ 2)
      (g := fun ω ↦ ‖Δ k ω‖ ^ 2) (h2_int.integrableOn (s := A_evt k))
      ((hvarHat.integrable_sq k).integrableOn (s := A_evt k))
    have ha2 := integral_add (f := fun ω ↦ 2 * ‖G k ω‖ ^ 2) (g := fun ω ↦ 2 * ‖GHat k ω‖ ^ 2)
      (hG2_int.integrableOn (s := A_evt k)) (hGHat2_int.integrableOn (s := A_evt k))
    rw [ha1, ha2, integral_const_mul, integral_const_mul] at hsp
    exact mul_le_mul_of_nonneg_left
      (by linarith [hG_int_le k, hGHat_int_le k, hΔ_int_le k]) (hγ_pos k).le
  calc (1 / 2 : ℝ) * ∑ k ∈ Finset.range (N + 1), ∫ ω, γ k * (A_evt k).indicator
        (fun ω'' ↦ ‖G k ω'' - GHat k ω''‖ ^ 2 + ‖Δ k ω''‖ ^ 2) ω ∂μ
      ≤ (1 / 2 : ℝ) * ∑ k ∈ Finset.range (N + 1), γ k * (8 * (ν * D_δ ^ 2 + σStarSq)) := by
        gcongr; exact hterm_le _
    _ ≤ 8 * (ν * D_δ ^ 2 + σStarSq) * ∑ k ∈ Finset.range (N + 1), γ k := by
        rw [← Finset.sum_mul]
        have hsum_nn := Finset.sum_nonneg fun k (_ : k ∈ Finset.range (N + 1)) ↦ (hγ_pos k).le
        nlinarith [show 0 ≤ ν * D_δ ^ 2 + σStarSq by positivity]

/-- High-probability radius control and conditional expected restricted-gap bound for
symmetric-step `I-SEG` on an arbitrary closed convex domain `X` under generalized variance
bounds and nonincreasing square-summable step sizes. -/
theorem iseg_unbounded_domain_high_prob_cond_exp_bound {E Ω ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {ℱ ℱHat : Filtration ℕ mΩ} (hle1 : ∀ k, ℱ k ≤ ℱHat k) (hle2 : ∀ k, ℱHat k ≤ ℱ (k + 1))
    {X : Set E} (hne : X.Nonempty) (hclosed : IsClosed X) (hconv : Convex ℝ X)
    {F : E → E} {F_samp : ι → E → E} {L A σ : ℝ} (hF_meas : ∀ i, Measurable (F_samp i))
    (hmono : GameTheory.IsMonotoneOperatorOn X F) (hlip : IsLipschitzOn X L F)
    {xStar : E} (hxStar : IsMintyVIPSol X F xStar)
    {γ : ℕ → ℝ} (hγ_pos : ∀ k, 0 < γ k)
    (hγ_le : ∀ k, γ k ≤ 1 / Real.sqrt (A + 2 * L ^ 2))
    (hγ_anti : Antitone γ) (hγ_sq : Summable (fun k ↦ (γ k) ^ 2))
    {iSeq iHatSeq : ℕ → Ω → ι} (hi : Adapted ℱHat iSeq)
    (hiHat : ∀ k, Measurable[ℱ (k + 1)] (iHatSeq k)) {x0 : E} (hx0 : x0 ∈ X)
    (hunb : IsUnbiasedOracle μ ℱ F F_samp
      (segIter X hne hclosed.isComplete hconv F_samp γ γ iSeq iHatSeq (fun _ ↦ x0)) iSeq)
    (hunbHat : IsUnbiasedOracle μ ℱHat F F_samp
      (segExtrap X hne hclosed.isComplete hconv F_samp γ γ iSeq iHatSeq (fun _ ↦ x0)) iHatSeq)
    (hvar : HasGeneralizedVarianceBound μ ℱ F F_samp
      (segIter X hne hclosed.isComplete hconv F_samp γ γ iSeq iHatSeq (fun _ ↦ x0))
      iSeq xStar A σ)
    (hvarHat : HasGeneralizedVarianceBound μ ℱHat F F_samp
      (segExtrap X hne hclosed.isComplete hconv F_samp γ γ iSeq iHatSeq (fun _ ↦ x0))
      iHatSeq xStar A σ)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let x := segIter X hne hclosed.isComplete hconv F_samp γ γ iSeq iHatSeq (fun _ ↦ x0)
    let xHat := segExtrap X hne hclosed.isComplete hconv F_samp γ γ iSeq iHatSeq (fun _ ↦ x0)
    let ν := A + 2 * L ^ 2
    let σStarSq := σ ^ 2 + 2 * ‖F xStar‖ ^ 2
    let Γ := ∑' k : ℕ, (γ k) ^ 2
    let D_δ := Real.sqrt (4 * ((‖x0 - xStar‖ ^ 2 + 6 * σStarSq * Γ) * Real.exp (6 * ν * Γ)) / δ)
    ∃ E_δ : Set Ω, MeasurableSet E_δ ∧ 1 - δ ≤ μ.real E_δ ∧
      (∀ ω ∈ E_δ, ∀ k : ℕ, ‖x k ω - xStar‖ ^ 2 ≤ D_δ ^ 2 / 4) ∧
      ∀ N : ℕ,
        IntegrableOn
          (fun ω ↦ ballGap X F xStar (D_δ / 2) (ergodicAvg (fun k ↦ xHat k ω) N)) E_δ μ ∧
        (μ.real E_δ)⁻¹ *
          ∫ ω in E_δ, ballGap X F xStar (D_δ / 2) (ergodicAvg (fun k ↦ xHat k ω) N) ∂μ ≤
          D_δ ^ 2 / (2 * (N + 1 : ℝ) * γ (N + 1)) +
            (1 - δ)⁻¹ *
              (8 * (ν * D_δ ^ 2 + σStarSq) / (N + 1 : ℝ) * ∑ k ∈ Finset.range (N + 1), γ k +
                2 * D_δ * Real.sqrt ((ν * D_δ ^ 2 + σStarSq) / (N + 1 : ℝ))) := by
  intro x xHat ν σStarSq Γ D_δ
  have hcomp : IsComplete X := hclosed.isComplete
  have hν_pos : 0 < ν := by have := hlip.pos; have := hvar.nonneg_A; positivity
  have hσ_nn : 0 ≤ σ := hvar.nonneg_sigma
  have hΓ_nn : 0 ≤ Γ := tsum_nonneg fun k ↦ sq_nonneg (γ k)
  have hD_nn : 0 ≤ D_δ := Real.sqrt_nonneg _
  have hD_sq_eq : D_δ ^ 2 / 4 =
      ((‖x0 - xStar‖ ^ 2 + 6 * σStarSq * Γ) * Real.exp (6 * ν * Γ)) / δ := by
    dsimp only [D_δ]; rw [Real.sq_sqrt (by positivity)]; ring
  have hγ_nu : ∀ k, (γ k) ^ 2 * ν ≤ 1 := fun k ↦ by
    have hk := hγ_le k; dsimp only [ν] at hk ⊢
    have h1 : (γ k) ^ 2 ≤ 1 / ν := by
      have : (γ k) ^ 2 ≤ (1 / Real.sqrt ν) ^ 2 := by
        nlinarith [hk, (hγ_pos k).le, show 0 ≤ 1 / Real.sqrt ν by positivity]
      rwa [div_pow, one_pow, Real.sq_sqrt hν_pos.le] at this
    exact (le_div_iff₀ hν_pos).mp h1
  have hxHat_mem : ∀ m ω, xHat m ω ∈ X := fun m ω ↦
    segExtrap_mem hne hcomp hconv F_samp γ γ iSeq iHatSeq (fun _ ↦ x0) m ω
  have hx_adp := stronglyAdapted_segIter hle1 hle2 hne hcomp hconv hF_meas γ γ hi hiHat
    stronglyMeasurable_const (x0 := fun _ ↦ x0)
  have hxHat_adp := stronglyAdapted_segExtrap hle1 hle2 hne hcomp hconv hF_meas γ γ hi hiHat
    stronglyMeasurable_const (x0 := fun _ ↦ x0)
  have hx_L2 := memLp_two_isegIter_sub hle1 hle2 hne hclosed hconv hF_meas hlip hγ_pos hi hiHat
    hx0 hxStar.mem hunb hunbHat hvar hvarHat
  have hxHat_L2 := memLp_two_isegExtrap_sub hle1 hle2 hne hclosed hconv hF_meas hlip hγ_pos hi
    hiHat hx0 hxStar.mem hunb hunbHat hvar hvarHat
  have hgrowth := iseg_dist_to_sol_growth_control hle1 hle2 hne hclosed hconv hF_meas hmono hlip
    hxStar hγ_pos hγ_le hi hiHat hx0 hunb hunbHat hvar hvarHat
  let c : ℕ → ℝ := fun k ↦ 6 * (γ k) ^ 2 * σStarSq
  let d : ℕ → ℝ := fun k ↦ 6 * (γ k) ^ 2 * ν
  obtain ⟨E_δ, hE_meas, hE_prob, hE_bound⟩ := almostSureSequenceLemma_part2_le (ℱ := ℱ)
    (a := fun k ω ↦ ‖x k ω - xStar‖ ^ 2) (c := c) (d := d) (a0 := ‖x0 - xStar‖ ^ 2) (δ := δ)
    (fun k ↦ ((hx_adp k).sub stronglyMeasurable_const).norm.pow 2)
    (fun k ↦ (hx_L2 k).integrable_norm_pow (by norm_num))
    (fun _ ↦ ae_of_all _ fun _ ↦ sq_nonneg _) (ae_of_all _ fun ω ↦ by simp only [x, segIter_zero])
    (sq_nonneg _) (fun k ↦ by dsimp only [c]; positivity) ((hγ_sq.mul_left 6).mul_right σStarSq)
    (fun k ↦ by dsimp only [d]; positivity) ((hγ_sq.mul_left 6).mul_right ν)
    (fun k ↦ by filter_upwards [(hgrowth k).2] with ω hω; dsimp only [c, d]; linarith) hδ0
  rw [show ∑' k, c k = 6 * σStarSq * Γ by
        dsimp only [c, Γ]; rw [tsum_mul_right, tsum_mul_left]; ring,
      show ∑' k, d k = 6 * ν * Γ by dsimp only [d, Γ]; rw [tsum_mul_right, tsum_mul_left]; ring,
      ← hD_sq_eq] at hE_bound
  refine ⟨E_δ, hE_meas, hE_prob, hE_bound, fun N ↦ ?_⟩
  let A_evt : ℕ → Set Ω := fun k ↦ {ω | ∀ j ≤ k, ‖x j ω - xStar‖ ^ 2 ≤ D_δ ^ 2 / 4}
  have hA_meas : ∀ k, MeasurableSet[ℱ k] (A_evt k) := fun k ↦ by
    have heq : A_evt k = ⋂ j ∈ Finset.range (k + 1), {ω | ‖x j ω - xStar‖ ^ 2 ≤ D_δ ^ 2 / 4} := by
      ext ω; simp only [A_evt, Set.mem_iInter, Finset.mem_range, Nat.lt_succ_iff, Set.mem_ofPred_eq]
    rw [heq]
    refine MeasurableSet.biInter (Finset.countable_toSet (Finset.range (k + 1))) fun j hj ↦ ?_
    exact ((((hx_adp j).mono (ℱ.mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))).sub
      stronglyMeasurable_const).norm.pow 2).measurable measurableSet_Iic
  have hA_bound : ∀ k, ∀ ω ∈ A_evt k, ‖x k ω - xStar‖ ^ 2 ≤ D_δ ^ 2 / 4 := fun k ω hω ↦ hω k le_rfl
  let Y : Ω → ℝ := fun ω ↦ ballGap X F xStar (D_δ / 2) (ergodicAvg (fun k ↦ xHat k ω) N)
  have hY_int : Integrable Y μ := integrable_ballGap_ergodicAvg hconv hmono hlip hxStar
    (by positivity) hxHat_mem (fun k ↦ (hxHat_adp k).mono (ℱHat.le k)) hxHat_L2 N
  refine ⟨hY_int.integrableOn, ?_⟩
  let G := fun k ω' ↦ F_samp (iSeq k ω') (x k ω')
  let GHat := fun k ω' ↦ F_samp (iHatSeq k ω') (xHat k ω')
  let Δ := fun k ω' ↦ F (xHat k ω') - GHat k ω'
  let ΔTilde := fun k ↦ (A_evt k).indicator (Δ k)
  let sTilde := fun k ω' ↦ inner ℝ (ΔTilde k ω') (x k ω' - xStar)
  let R_tilde := fun ω' ↦ (1 / 2 : ℝ) * ∑ k ∈ Finset.range (N + 1),
    γ k * (A_evt k).indicator (fun ω'' ↦ ‖G k ω'' - GHat k ω''‖ ^ 2 + ‖Δ k ω''‖ ^ 2) ω'
  let S_upper := fun ω' ↦
    |∑ k ∈ Finset.range (N + 1), sTilde k ω'| +
      (D_δ / 2) * ‖∑ k ∈ Finset.range (N + 1), ΔTilde k ω'‖
  obtain ⟨hΔ_int_le, hR_int, hR_le⟩ := iseg_stopped_R_tilde_bound hle1 hne hcomp hconv hlip
    hxStar.mem hγ_pos hγ_nu hx0 hunb hunbHat hvar hvarHat hx_adp hxHat_adp hx_L2 hxHat_L2
    (fun k ↦ (hgrowth k).1) hA_meas hA_bound N
  have hΔ_L2 : ∀ k, MemLp (Δ k) 2 μ := fun k ↦ (memLp_two_iff_integrable_sq_norm
    ((hunbHat.integrable_mean k).sub (hunbHat.integrable_sample k)).aestronglyMeasurable).mpr
    (hvarHat.integrable_sq k)
  have hFxHat_sm : ∀ k, StronglyMeasurable[ℱHat k] (fun ω ↦ F (xHat k ω)) := fun k ↦
    stronglyMeasurable_comp_continuousOn hlip.continuousOn (hxHat_adp k) (hxHat_mem k)
  have hΔ_meas : ∀ k, StronglyMeasurable[ℱHat (k + 1)] (Δ k) := fun k ↦ by
    have hGH : StronglyMeasurable[ℱ (k + 1)] (GHat k) :=
      (show Measurable[ℱ (k + 1)] (GHat k) from fun s hs ↦ by
        have hpre : (GHat k) ⁻¹' s =
            ⋃ i : ι, (iHatSeq k ⁻¹' {i} ∩ xHat k ⁻¹' (F_samp i ⁻¹' s)) := by
          ext ω; simp only [GHat, Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff,
            Set.mem_singleton_iff, exists_eq_left']
        rw [hpre]
        exact MeasurableSet.iUnion fun i ↦ (hiHat k (measurableSet_singleton i)).inter
          (((hxHat_adp k).mono (hle2 k)).measurable (hF_meas i hs))).stronglyMeasurable
    exact ((hFxHat_sm k).mono ((hle2 k).trans (hle1 (k + 1)))).sub (hGH.mono (hle1 (k + 1)))
  have hΔ_cond : ∀ k, μ[Δ k | ℱHat k] =ᵐ[μ] 0 := fun k ↦ by
    have hce_F := condExp_of_stronglyMeasurable (ℱHat.le k) (hFxHat_sm k)
      (hunbHat.integrable_mean k)
    filter_upwards [condExp_sub (hunbHat.integrable_mean k) (hunbHat.integrable_sample k)
      (ℱHat k), hunbHat.condExp_ae_eq k] with ω hs hun
    change μ[(fun ω' ↦ F (xHat k ω')) - (fun ω' ↦ GHat k ω') | ℱHat k] ω = 0
    rw [hs, Pi.sub_apply, hce_F, hun, sub_self]
  obtain ⟨hS_int, hS_le0⟩ := stopped_martingale_upper_integral_le (𝒢 := ℱHat)
    (x := x) (Δ := Δ) (A_evt := A_evt) (xStar := xStar) hD_nn
    (fun k ↦ ((hx_adp k).sub stronglyMeasurable_const).mono (hle1 k))
    (fun k ↦ hle1 k _ (hA_meas k)) hA_bound hΔ_meas hΔ_L2 hΔ_cond hΔ_int_le N
  have hS_le : ∫ ω, S_upper ω ∂μ ≤ 2 * D_δ * Real.sqrt ((N + 1 : ℝ) * (ν * D_δ ^ 2 + σStarSq)) := by
    refine hS_le0.trans ?_
    rw [show (N + 1 : ℝ) * (2 * (ν * D_δ ^ 2 + σStarSq)) =
        2 * ((N + 1 : ℝ) * (ν * D_δ ^ 2 + σStarSq)) by ring, Real.sqrt_mul (by norm_num)]
    have hsqrt2 : Real.sqrt 2 ≤ 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
    calc D_δ * (Real.sqrt 2 * Real.sqrt ((N + 1 : ℝ) * (ν * D_δ ^ 2 + σStarSq)))
        ≤ D_δ * (2 * Real.sqrt ((N + 1 : ℝ) * (ν * D_δ ^ 2 + σStarSq))) := by gcongr
      _ = 2 * D_δ * Real.sqrt ((N + 1 : ℝ) * (ν * D_δ ^ 2 + σStarSq)) := by ring
  have hdecomp := condExp_ergodic_decomp_le hE_meas hδ1 hE_prob hY_int hR_int hS_int
    (fun ω ↦ mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hγ_pos k).le
      (Set.indicator_nonneg (fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)) ω)))
    (fun ω ↦ by dsimp only [S_upper]; positivity) (hγ_pos (N + 1)) N
    (fun ω hω ↦ iseg_pointwise_gap_sum_le hne hcomp hconv hmono hγ_pos hγ_anti iSeq iHatSeq
      hxStar.mem hD_nn (fun k ↦ by nlinarith [hE_bound ω hω k, norm_nonneg (x k ω - xStar)])
      (fun k j _ ↦ hE_bound ω hω j))
    hR_le hS_le
  have hNp1_pos : (0 : ℝ) < N + 1 := by positivity
  have hsqrt_div :
      ((N + 1 : ℝ)⁻¹) * (2 * D_δ * Real.sqrt ((N + 1 : ℝ) * (ν * D_δ ^ 2 + σStarSq))) =
      2 * D_δ * Real.sqrt ((ν * D_δ ^ 2 + σStarSq) / (N + 1 : ℝ)) := by
    rw [Real.sqrt_mul hNp1_pos.le, Real.sqrt_div (by positivity)]
    field_simp [hNp1_pos.ne', (Real.sqrt_pos.mpr hNp1_pos).ne']
    rw [Real.sq_sqrt hNp1_pos.le]; ring
  refine hdecomp.trans_eq ?_; rw [mul_add ((N + 1 : ℝ)⁻¹), hsqrt_div]; ring

end ISegHighProb

end Papers.arxiv_2608_06182
