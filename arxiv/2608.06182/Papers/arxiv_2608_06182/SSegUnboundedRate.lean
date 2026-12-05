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

import Papers.arxiv_2608_06182.SSegUnboundedHighProb
import Papers.arxiv_2608_06182.SequenceLemma
import Papers.arxiv_2608_06182.UnboundedRateHelpers

/-!
# Polynomial Step-Size Rate and High-Probability Guarantee for Same-Sample SEG

This module specializes the conditional expected restricted-gap bound for symmetric-step `S-SEG`
from `Papers.arxiv_2608_06182.SSegUnboundedHighProb` to polynomial step sizes and unconditional
high-probability guarantees, proved under standard Lean axioms:

1. `sseg_unbounded_domain_high_prob_poly_rate`: `O(N ^ (-(1 - α)))` conditional expected
   restricted ball-gap rate for `γ k = γ0 * (k + 1) ^ (-α)` (`1 / 2 < α < 1`).
2. `sseg_unbounded_domain_high_prob`: unconditional `1 - δ - ρ` high-probability restricted
   ball-gap bound via conditional Markov's inequality.

## Main declarations

* `Papers.arxiv_2608_06182.sseg_unbounded_domain_high_prob_poly_rate`: `O(N ^ (-(1 - α)))`
  polynomial step-size convergence rate on `E_δ`.
* `Papers.arxiv_2608_06182.sseg_unbounded_domain_high_prob`: unconditional high-probability
  restricted ball-gap guarantee for symmetric-step `S-SEG`.

## Source correspondence

Anchored to `arxiv.tex` (`arXiv:2608.06182v1`):

* `\label{theorem:same-sample-SEG-unbounded-domain-high-probability-bound}` (line 1009):
  `Papers.arxiv_2608_06182.sseg_unbounded_domain_high_prob_poly_rate`.
* `\label{corollary:conditional-expectation-to-high-probability}` (`S-SEG` specialization,
  lines 1012–1027): `Papers.arxiv_2608_06182.sseg_unbounded_domain_high_prob`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Papers.arxiv_2608_06182

section SSegRateAndHighProb

/-- Polynomial step-size `O(N ^ (-(1 - α)))` conditional expected restricted-gap convergence rate
for symmetric-step `S-SEG` with `γ k = γ0 * (k + 1) ^ (-α)` and `1 / 2 < α < 1`. -/
theorem sseg_unbounded_domain_high_prob_poly_rate {E Ω : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {n : ℕ} [NeZero n]
    {X : Set E} (hne : X.Nonempty) (hclosed : IsClosed X) (hconv : Convex ℝ X)
    {F_samp : Fin n → E → E} {L : ℝ}
    (hmono : GameTheory.IsMonotoneOperatorOn X (meanOperator F_samp))
    (hlip : IsUniformLipschitzOn X L F_samp)
    {xStar : E} (hxStar : IsMintyVIPSol X (meanOperator F_samp) xStar)
    {γ0 α : ℝ} (hα_lo : 1 / 2 < α) (hα_hi : α < 1)
    (hγ0_pos : 0 < γ0) (hγ0_le : γ0 ≤ 1 / (9 * L))
    {γ : ℕ → ℝ} (hγ_eq : ∀ k, γ k = γ0 * ((k + 1 : ℝ) ^ (-α)))
    {iSeq : ℕ → Ω → Fin n} (hi : ∀ k, Measurable[ℱ (k + 1)] (iSeq k))
    {x0 : E} (hx0 : x0 ∈ X)
    (hunb : IsUnbiasedOracle μ ℱ (meanOperator F_samp) F_samp
      (segIter X hne hclosed.isComplete hconv F_samp γ γ iSeq iSeq (fun _ ↦ x0)) iSeq)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let F := meanOperator F_samp
    let x := segIter X hne hclosed.isComplete hconv F_samp γ γ iSeq iSeq (fun _ ↦ x0)
    let xHat := segExtrap X hne hclosed.isComplete hconv F_samp γ γ iSeq iSeq (fun _ ↦ x0)
    let σ_sq := 2 * Finset.univ.sup' Finset.univ_nonempty (fun j : Fin n ↦ ‖F_samp j xStar‖ ^ 2)
    let Γ := ∑' k : ℕ, (γ k) ^ 2
    let D_δ := Real.sqrt (4 * ((‖x0 - xStar‖ ^ 2 + 4 * σ_sq * Γ) * Real.exp (24 * L ^ 2 * Γ)) / δ)
    ∃ E_δ : Set Ω, MeasurableSet E_δ ∧ 1 - δ ≤ μ.real E_δ ∧
      (∀ ω ∈ E_δ, ∀ k : ℕ, ‖x k ω - xStar‖ ^ 2 ≤ D_δ ^ 2 / 4) ∧
      ∃ C > 0, ∀ N : ℕ, 1 ≤ N →
        IntegrableOn
          (fun ω ↦ ballGap X F xStar (D_δ / 2) (ergodicAvg (fun k ↦ xHat k ω) N)) E_δ μ ∧
        (μ.real E_δ)⁻¹ *
          ∫ ω in E_δ, ballGap X F xStar (D_δ / 2) (ergodicAvg (fun k ↦ xHat k ω) N) ∂μ ≤
          C * (N : ℝ) ^ (-(1 - α)) := by
  intro F x xHat σ_sq Γ D_δ
  obtain ⟨hγ_pos, hγ_le, hγ_anti, hγ_sq⟩ := poly_step_properties hα_lo hγ0_pos hγ0_le hγ_eq
  obtain ⟨E_δ, hE_meas, hE_prob, hE_bound, hce⟩ :=
    sseg_unbounded_domain_high_prob_cond_exp_bound hne hclosed hconv hmono hlip hxStar
      hγ_pos hγ_le hγ_anti hγ_sq hi hx0 hunb hδ0 hδ1
  have hL_pos : 0 < L := hlip.1
  have hσ_nn : 0 ≤ σ_sq := by
    have h0 := Finset.le_sup' (fun j : Fin n ↦ ‖F_samp j xStar‖ ^ 2) (Finset.mem_univ (0 : Fin n))
    linarith [sq_nonneg ‖F_samp 0 xStar‖]
  let K1 : ℝ := D_δ ^ 2
  let K2 : ℝ := (1 - δ)⁻¹ * (17 * L ^ 2 * D_δ ^ 2 + 2 * σ_sq)
  let K3 : ℝ := (1 - δ)⁻¹ * (D_δ * Real.sqrt (L ^ 2 * δ * D_δ ^ 2 / 2 + 2 * σ_sq))
  obtain ⟨C, hC_pos, hC_le⟩ := poly_rate_bound_of_sum_and_sqrt α γ0 K1 K2 K3 hα_lo hα_hi
    hγ0_pos (sq_nonneg _) (by positivity) (by positivity)
  refine ⟨E_δ, hE_meas, hE_prob, hE_bound, C, hC_pos, fun N hN ↦ ⟨(hce N).1, ?_⟩⟩
  refine (hce N).2.trans ((le_of_eq ?_).trans (hC_le N hN))
  have hγNp1 : γ (N + 1) = γ0 * (N + 2 : ℝ) ^ (-α) := by
    rw [hγ_eq (N + 1)]; push_cast; ring_nf
  have hsqrt : Real.sqrt ((L ^ 2 * δ * D_δ ^ 2 / 2 + 2 * σ_sq) / (N + 1 : ℝ)) =
      Real.sqrt (L ^ 2 * δ * D_δ ^ 2 / 2 + 2 * σ_sq) * Real.sqrt (1 / (N + 1 : ℝ)) := by
    rw [div_eq_mul_one_div, Real.sqrt_mul (by positivity)]
  rw [hγNp1, hsqrt, show ∑ k ∈ Finset.range (N + 1), γ k =
    ∑ k ∈ Finset.range (N + 1), (γ0 * (k + 1 : ℝ) ^ (-α)) from
    Finset.sum_congr rfl fun k _ ↦ hγ_eq k]
  dsimp only [K1, K2, K3]; ring

/-- Unconditional high-probability restricted-gap guarantee for symmetric-step `S-SEG` on an
arbitrary closed convex domain `X`. -/
theorem sseg_unbounded_domain_high_prob {E Ω : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {n : ℕ} [NeZero n]
    {X : Set E} (hne : X.Nonempty) (hclosed : IsClosed X) (hconv : Convex ℝ X)
    {F_samp : Fin n → E → E} {L : ℝ}
    (hmono : GameTheory.IsMonotoneOperatorOn X (meanOperator F_samp))
    (hlip : IsUniformLipschitzOn X L F_samp)
    {xStar : E} (hxStar : IsMintyVIPSol X (meanOperator F_samp) xStar)
    {γ : ℕ → ℝ} (hγ_pos : ∀ k, 0 < γ k) (hγ_le : ∀ k, γ k ≤ 1 / (9 * L))
    (hγ_anti : Antitone γ) (hγ_sq : Summable (fun k ↦ (γ k) ^ 2))
    {iSeq : ℕ → Ω → Fin n} (hi : ∀ k, Measurable[ℱ (k + 1)] (iSeq k))
    {x0 : E} (hx0 : x0 ∈ X)
    (hunb : IsUnbiasedOracle μ ℱ (meanOperator F_samp) F_samp
      (segIter X hne hclosed.isComplete hconv F_samp γ γ iSeq iSeq (fun _ ↦ x0)) iSeq)
    {δ ρ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    let F := meanOperator F_samp
    let xHat := segExtrap X hne hclosed.isComplete hconv F_samp γ γ iSeq iSeq (fun _ ↦ x0)
    let σ_sq := 2 * Finset.univ.sup' Finset.univ_nonempty (fun j : Fin n ↦ ‖F_samp j xStar‖ ^ 2)
    let Γ := ∑' k : ℕ, (γ k) ^ 2
    let D_δ := Real.sqrt (4 * ((‖x0 - xStar‖ ^ 2 + 4 * σ_sq * Γ) * Real.exp (24 * L ^ 2 * Γ)) / δ)
    ∀ N : ℕ,
      let rN := D_δ ^ 2 / (2 * (N + 1 : ℝ) * γ (N + 1)) +
        (1 - δ)⁻¹ *
          ((17 * L ^ 2 * D_δ ^ 2 + 2 * σ_sq) / (N + 1 : ℝ) * ∑ k ∈ Finset.range (N + 1), γ k +
            D_δ * Real.sqrt ((L ^ 2 * δ * D_δ ^ 2 / 2 + 2 * σ_sq) / (N + 1 : ℝ)))
      1 - δ - ρ ≤
        μ.real {ω | ballGap X F xStar (D_δ / 2) (ergodicAvg (fun k ↦ xHat k ω) N) ≤ rN / ρ} := by
  intro F xHat σ_sq Γ D_δ N rN
  have hcomp : IsComplete X := hclosed.isComplete
  have hL_pos : 0 < L := hlip.1
  have hσ_nn : 0 ≤ σ_sq := by
    have h0 := Finset.le_sup' (fun j : Fin n ↦ ‖F_samp j xStar‖ ^ 2) (Finset.mem_univ (0 : Fin n))
    linarith [sq_nonneg ‖F_samp 0 xStar‖]
  obtain ⟨E_δ, hE_meas, hE_prob, _, hce⟩ :=
    sseg_unbounded_domain_high_prob_cond_exp_bound hne hclosed hconv hmono hlip hxStar
      hγ_pos hγ_le hγ_anti hγ_sq hi hx0 hunb hδ0 hδ1
  have hrN_nn : 0 ≤ rN := by
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range (N + 1), γ k :=
      Finset.sum_nonneg fun k _ ↦ (hγ_pos k).le
    have hγN := hγ_pos (N + 1)
    dsimp only [rN]; positivity
  have hY_nn : 0 ≤ᵐ[μ.restrict E_δ]
      fun ω ↦ ballGap X F xStar (D_δ / 2) (ergodicAvg (fun k ↦ xHat k ω) N) :=
    ae_of_all _ fun ω ↦ ballGap_nonneg_of_mem hconv hmono hlip.isLipschitzOn_meanOperator hxStar
      (by positivity) (ergodicAvg_mem_convex hconv fun k _ ↦
        segExtrap_mem hne hcomp hconv F_samp γ γ iSeq iSeq (fun _ ↦ x0) k ω)
  exact highProb_of_condExp_event_le_on hE_meas (hce N).1 hY_nn hδ0 hδ1 hρ0 hρ1 hrN_nn
    hE_prob (hce N).2

end SSegRateAndHighProb

end Papers.arxiv_2608_06182
