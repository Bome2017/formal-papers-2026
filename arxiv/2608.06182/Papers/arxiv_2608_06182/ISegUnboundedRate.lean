module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
TaeHo Yoon and Nicolas Loizou, "On Same-Sample and Independent-Sample Stochastic Extragradient
for Monotone Variational Inequalities", arXiv:2608.06182 (v1),
https://arxiv.org/abs/2608.06182v1. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2608_06182.Setup

import Papers.arxiv_2608_06182.ISegUnboundedHighProb
import Papers.arxiv_2608_06182.SequenceLemma
import Papers.arxiv_2608_06182.UnboundedRateHelpers

/-!
# Polynomial Step-Size Rate and High-Probability Guarantee for Independent-Sample SEG

This module specializes the conditional expected restricted-gap bound for symmetric-step `I-SEG`
from `Papers.arxiv_2608_06182.ISegUnboundedHighProb` to polynomial step sizes and unconditional
high-probability guarantees, proved under standard Lean axioms:

1. `iseg_unbounded_domain_high_prob_poly_rate`: `O(N ^ (-(1 - α)))` conditional expected
   restricted ball-gap rate for `γ k = γ0 * (k + 1) ^ (-α)` (`1 / 2 < α < 1`).
2. `iseg_unbounded_domain_high_prob`: unconditional `1 - δ - ρ` high-probability restricted
   ball-gap bound via conditional Markov's inequality.

## Main declarations

* `Papers.arxiv_2608_06182.iseg_unbounded_domain_high_prob_poly_rate`: `O(N ^ (-(1 - α)))`
  polynomial step-size convergence rate on `E_δ`.
* `Papers.arxiv_2608_06182.iseg_unbounded_domain_high_prob`: unconditional high-probability
  restricted ball-gap guarantee for symmetric-step `I-SEG`.

## Source correspondence

Anchored to `arxiv.tex` (`arXiv:2608.06182v1`):

* `\label{theorem:independent-sample-SEG-unbounded-domain-high-probability-bound}` (line 989):
  `Papers.arxiv_2608_06182.iseg_unbounded_domain_high_prob_poly_rate`.
* `\label{corollary:conditional-expectation-to-high-probability}` (`I-SEG` specialization,
  lines 1012–1027): `Papers.arxiv_2608_06182.iseg_unbounded_domain_high_prob`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Papers.arxiv_2608_06182

section ISegRateAndHighProb

/-- Polynomial step-size `O(N ^ (-(1 - α)))` conditional expected restricted-gap convergence rate
for symmetric-step `I-SEG` with `γ k = γ0 * (k + 1) ^ (-α)` and `1 / 2 < α < 1`. -/
theorem iseg_unbounded_domain_high_prob_poly_rate {E Ω ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {ℱ ℱHat : Filtration ℕ mΩ} (hle1 : ∀ k, ℱ k ≤ ℱHat k) (hle2 : ∀ k, ℱHat k ≤ ℱ (k + 1))
    {X : Set E} (hne : X.Nonempty) (hclosed : IsClosed X) (hconv : Convex ℝ X)
    {F : E → E} {F_samp : ι → E → E} {L A σ : ℝ} (hF_meas : ∀ i, Measurable (F_samp i))
    (hmono : GameTheory.IsMonotoneOperatorOn X F) (hlip : IsLipschitzOn X L F)
    {xStar : E} (hxStar : IsMintyVIPSol X F xStar)
    {γ0 α : ℝ} (hα_lo : 1 / 2 < α) (hα_hi : α < 1)
    (hγ0_pos : 0 < γ0) (hγ0_le : γ0 ≤ 1 / Real.sqrt (A + 2 * L ^ 2))
    {γ : ℕ → ℝ} (hγ_eq : ∀ k, γ k = γ0 * ((k + 1 : ℝ) ^ (-α)))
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
      ∃ C > 0, ∀ N : ℕ, 1 ≤ N →
        IntegrableOn
          (fun ω ↦ ballGap X F xStar (D_δ / 2) (ergodicAvg (fun k ↦ xHat k ω) N)) E_δ μ ∧
        (μ.real E_δ)⁻¹ *
          ∫ ω in E_δ, ballGap X F xStar (D_δ / 2) (ergodicAvg (fun k ↦ xHat k ω) N) ∂μ ≤
          C * (N : ℝ) ^ (-(1 - α)) := by
  intro x xHat ν σStarSq Γ D_δ
  obtain ⟨hγ_pos, hγ_le, hγ_anti, hγ_sq⟩ := poly_step_properties hα_lo hγ0_pos hγ0_le hγ_eq
  obtain ⟨E_δ, hE_meas, hE_prob, hE_bound, hce⟩ :=
    iseg_unbounded_domain_high_prob_cond_exp_bound hle1 hle2 hne hclosed hconv hF_meas hmono hlip
      hxStar hγ_pos hγ_le hγ_anti hγ_sq hi hiHat hx0 hunb hunbHat hvar hvarHat hδ0 hδ1
  have hL_pos : 0 < L := hlip.pos
  have hA_nn : 0 ≤ A := hvar.nonneg_A
  have hν_nn : 0 ≤ ν := by positivity
  let K1 : ℝ := D_δ ^ 2
  let K2 : ℝ := (1 - δ)⁻¹ * (8 * (ν * D_δ ^ 2 + σStarSq))
  let K3 : ℝ := (1 - δ)⁻¹ * (2 * D_δ * Real.sqrt (ν * D_δ ^ 2 + σStarSq))
  obtain ⟨C, hC_pos, hC_le⟩ := poly_rate_bound_of_sum_and_sqrt α γ0 K1 K2 K3 hα_lo hα_hi
    hγ0_pos (sq_nonneg _) (by positivity) (by positivity)
  refine ⟨E_δ, hE_meas, hE_prob, hE_bound, C, hC_pos, fun N hN ↦ ⟨(hce N).1, ?_⟩⟩
  refine (hce N).2.trans ((le_of_eq ?_).trans (hC_le N hN))
  have hγNp1 : γ (N + 1) = γ0 * (N + 2 : ℝ) ^ (-α) := by
    rw [hγ_eq (N + 1)]; push_cast; ring_nf
  have hsqrt : Real.sqrt ((ν * D_δ ^ 2 + σStarSq) / (N + 1 : ℝ)) =
      Real.sqrt (ν * D_δ ^ 2 + σStarSq) * Real.sqrt (1 / (N + 1 : ℝ)) := by
    rw [div_eq_mul_one_div, Real.sqrt_mul (by positivity)]
  rw [hγNp1, hsqrt, show ∑ k ∈ Finset.range (N + 1), γ k =
    ∑ k ∈ Finset.range (N + 1), (γ0 * (k + 1 : ℝ) ^ (-α)) from
    Finset.sum_congr rfl fun k _ ↦ hγ_eq k]
  dsimp only [K1, K2, K3]; ring

/-- Unconditional high-probability restricted-gap guarantee for symmetric-step `I-SEG` on an
arbitrary closed convex domain `X`. -/
theorem iseg_unbounded_domain_high_prob {E Ω ι : Type*}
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
    {δ ρ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    let xHat := segExtrap X hne hclosed.isComplete hconv F_samp γ γ iSeq iHatSeq (fun _ ↦ x0)
    let ν := A + 2 * L ^ 2
    let σStarSq := σ ^ 2 + 2 * ‖F xStar‖ ^ 2
    let Γ := ∑' k : ℕ, (γ k) ^ 2
    let D_δ := Real.sqrt (4 * ((‖x0 - xStar‖ ^ 2 + 6 * σStarSq * Γ) * Real.exp (6 * ν * Γ)) / δ)
    ∀ N : ℕ,
      let rN := D_δ ^ 2 / (2 * (N + 1 : ℝ) * γ (N + 1)) +
        (1 - δ)⁻¹ *
          (8 * (ν * D_δ ^ 2 + σStarSq) / (N + 1 : ℝ) * ∑ k ∈ Finset.range (N + 1), γ k +
            2 * D_δ * Real.sqrt ((ν * D_δ ^ 2 + σStarSq) / (N + 1 : ℝ)))
      1 - δ - ρ ≤
        μ.real {ω | ballGap X F xStar (D_δ / 2) (ergodicAvg (fun k ↦ xHat k ω) N) ≤ rN / ρ} := by
  intro xHat ν σStarSq Γ D_δ N rN
  have hcomp : IsComplete X := hclosed.isComplete
  have hL_pos : 0 < L := hlip.pos
  have hA_nn : 0 ≤ A := hvar.nonneg_A
  have hν_nn : 0 ≤ ν := by positivity
  obtain ⟨E_δ, hE_meas, hE_prob, _, hce⟩ :=
    iseg_unbounded_domain_high_prob_cond_exp_bound hle1 hle2 hne hclosed hconv hF_meas hmono hlip
      hxStar hγ_pos hγ_le hγ_anti hγ_sq hi hiHat hx0 hunb hunbHat hvar hvarHat hδ0 hδ1
  have hrN_nn : 0 ≤ rN := by
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range (N + 1), γ k :=
      Finset.sum_nonneg fun k _ ↦ (hγ_pos k).le
    have hγN := hγ_pos (N + 1)
    dsimp only [rN]; positivity
  have hY_nn : 0 ≤ᵐ[μ.restrict E_δ]
      fun ω ↦ ballGap X F xStar (D_δ / 2) (ergodicAvg (fun k ↦ xHat k ω) N) :=
    ae_of_all _ fun ω ↦ ballGap_nonneg_of_mem hconv hmono hlip hxStar (by positivity)
      (ergodicAvg_mem_convex hconv fun k _ ↦
        segExtrap_mem hne hcomp hconv F_samp γ γ iSeq iHatSeq (fun _ ↦ x0) k ω)
  exact highProb_of_condExp_event_le_on hE_meas (hce N).1 hY_nn hδ0 hδ1 hρ0 hρ1 hrN_nn
    hE_prob (hce N).2

end ISegRateAndHighProb

end Papers.arxiv_2608_06182
