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
# Unbounded-Domain High-Probability Gap Convergence for Same-Sample SEG

Unbounded-domain high-probability convergence for symmetric-step Same-Sample Stochastic
Extragradient (`S-SEG`) under uniform sample `L`-Lipschitzness and conditional unbiasedness,
proved under standard Lean axioms (`SSegUnboundedRate` has the polynomial rate).

## Main declarations & source correspondence (`arxiv.tex`)

* `Papers.arxiv_2608_06182.memLp_two_ssegIter_sub`,
  `Papers.arxiv_2608_06182.memLp_two_ssegExtrap_sub`: $L^2$ centered iterates.
* `Papers.arxiv_2608_06182.sseg_dist_to_sol_growth_control`: squared-distance growth control.
* `Papers.arxiv_2608_06182.sseg_unbounded_domain_high_prob_cond_exp_bound`: conditional expected
  restricted gap.

## Formalization Notes: None.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Papers.arxiv_2608_06182

/-! ### Square-Integrability and Distance-to-Solution Growth Control for S-SEG -/

section SSegGrowthControl

private def ssegSuccFiltration {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) : Filtration ℕ mΩ where
  seq k := ℱ (k + 1)
  mono' _ _ h := ℱ.mono (Nat.add_le_add_right h 1)
  le' k := ℱ.le (k + 1)

private lemma stronglyAdapted_ssegIter {E Ω : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {n : ℕ} {X : Set E} (hne : X.Nonempty)
    (hcomp : IsComplete X) (hconv : Convex ℝ X) {F_samp : Fin n → E → E} {L : ℝ}
    (hlip : IsUniformLipschitzOn X L F_samp) (γ : ℕ → ℝ) {iSeq : ℕ → Ω → Fin n}
    (hi : ∀ k, Measurable[ℱ (k + 1)] (iSeq k)) {x0 : E} (hx0 : x0 ∈ X) :
    StronglyAdapted ℱ (segIter X hne hcomp hconv F_samp γ γ iSeq iSeq (fun _ ↦ x0)) :=
  stronglyAdapted_segIter_of_continuousOn (ℱHat := ssegSuccFiltration ℱ)
    (fun k ↦ ℱ.mono k.le_succ) (fun _ ↦ le_rfl) hne hcomp hconv
    (fun i ↦ (hlip.isLipschitzOn i).continuousOn) γ γ hi hi stronglyMeasurable_const (fun _ ↦ hx0)

private lemma stronglyAdapted_ssegExtrap {E Ω : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {n : ℕ}
    {X : Set E} (hne : X.Nonempty) (hcomp : IsComplete X) (hconv : Convex ℝ X)
    {F_samp : Fin n → E → E} {L : ℝ} (hlip : IsUniformLipschitzOn X L F_samp) (γ : ℕ → ℝ)
    {iSeq : ℕ → Ω → Fin n} (hi : ∀ k, Measurable[ℱ (k + 1)] (iSeq k)) {x0 : E} (hx0 : x0 ∈ X) :
    StronglyAdapted (ssegSuccFiltration ℱ)
      (segExtrap X hne hcomp hconv F_samp γ γ iSeq iSeq (fun _ ↦ x0)) :=
  stronglyAdapted_segExtrap_of_continuousOn (ℱHat := ssegSuccFiltration ℱ)
    (fun k ↦ ℱ.mono k.le_succ) (fun _ ↦ le_rfl) hne hcomp hconv
    (fun i ↦ (hlip.isLipschitzOn i).continuousOn) γ γ hi hi stronglyMeasurable_const (fun _ ↦ hx0)

private lemma memLp_two_sseg_iter_and_extrap {E Ω : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {n : ℕ} [NeZero n] {X : Set E} (hne : X.Nonempty)
    (hclosed : IsClosed X) (hconv : Convex ℝ X) {F_samp : Fin n → E → E} {L : ℝ}
    (hlip : IsUniformLipschitzOn X L F_samp) {γ : ℕ → ℝ} (hγ_pos : ∀ k, 0 < γ k)
    {iSeq : ℕ → Ω → Fin n} (hi : ∀ k, Measurable[ℱ (k + 1)] (iSeq k))
    {x0 : E} (hx0 : x0 ∈ X) {xStar : E} (hxStar : xStar ∈ X) (k : ℕ) :
    MemLp (fun ω ↦
      segIter X hne hclosed.isComplete hconv F_samp γ γ iSeq iSeq (fun _ ↦ x0) k ω - xStar) 2 μ ∧
    MemLp (fun ω ↦
      segExtrap X hne hclosed.isComplete hconv F_samp γ γ iSeq iSeq (fun _ ↦ x0) k ω - xStar)
      2 μ := by
  have hcomp : IsComplete X := hclosed.isComplete
  let x := segIter X hne hcomp hconv F_samp γ γ iSeq iSeq (fun _ ↦ x0)
  let xHat := segExtrap X hne hcomp hconv F_samp γ γ iSeq iSeq (fun _ ↦ x0)
  let σ_sq := 2 * Finset.univ.sup' Finset.univ_nonempty (fun j : Fin n ↦ ‖F_samp j xStar‖ ^ 2)
  have hx_adp := stronglyAdapted_ssegIter hne hcomp hconv hlip γ hi hx0
  have hxHat_adp := stronglyAdapted_ssegExtrap hne hcomp hconv hlip γ hi hx0
  have hproj_step : ∀ {a z : Ω → E} {m : ℕ},
      (∀ ω, z ω ∈ X) → MemLp (fun ω ↦ a ω - xStar) 2 μ → MemLp (fun ω ↦ z ω - xStar) 2 μ →
      AEStronglyMeasurable (fun ω ↦ GameTheory.hilbertProjection X hne hcomp hconv
        (a ω - γ m • F_samp (iSeq m ω) (z ω)) - xStar) μ →
      MemLp (fun ω ↦ GameTheory.hilbertProjection X hne hcomp hconv
        (a ω - γ m • F_samp (iSeq m ω) (z ω)) - xStar) 2 μ :=
    fun {a z m} hz_mem ha_L2 hz_L2 hmeas ↦ by
      have hdom : Integrable (fun ω ↦ 2 * ‖a ω - xStar‖ ^ 2 +
          4 * (γ m) ^ 2 * L ^ 2 * ‖z ω - xStar‖ ^ 2 + 2 * (γ m) ^ 2 * σ_sq) μ :=
        (((ha_L2.integrable_norm_pow (by norm_num)).const_mul 2).add
          ((hz_L2.integrable_norm_pow (by norm_num)).const_mul _)).add (integrable_const _)
      refine (memLp_two_iff_integrable_sq_norm hmeas).mpr
        (hdom.mono' (hmeas.norm.pow 2) (ae_of_all _ fun ω ↦ ?_))
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hsamp := norm_sample_sq_le_of_uniformLipschitzOn hxStar hlip (hz_mem ω) (iSeq m ω)
      have h1 := norm_hilbertProjection_sub_of_mem hne hcomp hconv
        (a ω - γ m • F_samp (iSeq m ω) (z ω)) hxStar
      rw [show a ω - γ m • F_samp (iSeq m ω) (z ω) - xStar =
        (a ω - xStar) - γ m • F_samp (iSeq m ω) (z ω) by abel] at h1
      have h2 := h1.trans ((norm_sub_le _ _).trans_eq (by
        rw [norm_smul, Real.norm_of_nonneg (hγ_pos m).le]))
      have hsq : ‖GameTheory.hilbertProjection X hne hcomp hconv
          (a ω - γ m • F_samp (iSeq m ω) (z ω)) - xStar‖ ^ 2 ≤
          2 * ‖a ω - xStar‖ ^ 2 + 2 * (γ m) ^ 2 * ‖F_samp (iSeq m ω) (z ω)‖ ^ 2 := by
        nlinarith [norm_nonneg (GameTheory.hilbertProjection X hne hcomp hconv
          (a ω - γ m • F_samp (iSeq m ω) (z ω)) - xStar),
          sq_nonneg (‖a ω - xStar‖ - γ m * ‖F_samp (iSeq m ω) (z ω)‖)]
      dsimp only [σ_sq] at hsamp ⊢
      linarith [mul_le_mul_of_nonneg_left hsamp (by positivity : 0 ≤ 2 * (γ m) ^ 2)]
  have hstep_extrap : ∀ m, MemLp (fun ω ↦ x m ω - xStar) 2 μ →
      MemLp (fun ω ↦ xHat m ω - xStar) 2 μ := fun m hm ↦ by
    have heq : (fun ω ↦ xHat m ω - xStar) = fun ω ↦ GameTheory.hilbertProjection X hne hcomp hconv
        (x m ω - γ m • F_samp (iSeq m ω) (x m ω)) - xStar := by
      ext ω; dsimp only [xHat, x]; rw [segExtrap_eq]
    rw [heq]
    exact hproj_step (fun ω ↦ segIter_mem hne hcomp hconv F_samp γ γ iSeq iSeq
      (x0 := fun _ ↦ x0) (ω := ω) hx0 m) hm hm (by rw [← heq]; exact (((hxHat_adp m).sub
        stronglyMeasurable_const).mono (ℱ.le (m + 1))).aestronglyMeasurable)
  induction k with
  | zero =>
    have hx0_L2 : MemLp (fun ω ↦ x 0 ω - xStar) 2 μ :=
      (memLp_const (x0 - xStar)).ae_eq (ae_of_all _ fun ω ↦ by simp only [x, segIter_zero])
    exact ⟨hx0_L2, hstep_extrap 0 hx0_L2⟩
  | succ m ih =>
    have heq : (fun ω ↦ x (m + 1) ω - xStar) = fun ω ↦ GameTheory.hilbertProjection X hne hcomp
        hconv (x m ω - γ m • F_samp (iSeq m ω) (xHat m ω)) - xStar := by
      ext ω; dsimp only [x]; rw [segIter_succ]
    have hx_succ := heq.symm ▸ hproj_step (fun ω ↦ segExtrap_mem hne hcomp hconv F_samp γ γ
      iSeq iSeq (fun _ ↦ x0) m ω) ih.1 ih.2 (by
      rw [← heq]
      exact (((hx_adp (m + 1)).sub stronglyMeasurable_const).mono
        (ℱ.le (m + 1))).aestronglyMeasurable)
    exact ⟨hx_succ, hstep_extrap (m + 1) hx_succ⟩

/-- Square-integrability of centered `S-SEG` iterates `x_k - xStar` under uniform sample
`L`-Lipschitzness. -/
theorem memLp_two_ssegIter_sub {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {n : ℕ} [NeZero n] {X : Set E} (hne : X.Nonempty) (hclosed : IsClosed X)
    (hconv : Convex ℝ X) {F_samp : Fin n → E → E} {L : ℝ} (hlip : IsUniformLipschitzOn X L F_samp)
    {γ : ℕ → ℝ} (hγ_pos : ∀ k, 0 < γ k) {iSeq : ℕ → Ω → Fin n}
    (hi : ∀ k, Measurable[ℱ (k + 1)] (iSeq k)) {x0 : E} (hx0 : x0 ∈ X) {xStar : E}
    (hxStar : xStar ∈ X) (k : ℕ) :
    MemLp (fun ω ↦
      segIter X hne hclosed.isComplete hconv F_samp γ γ iSeq iSeq (fun _ ↦ x0) k ω - xStar) 2 μ :=
  (memLp_two_sseg_iter_and_extrap hne hclosed hconv hlip hγ_pos hi hx0 hxStar k).1

/-- Square-integrability of centered `S-SEG` extrapolated iterates `xHat_k - xStar` under uniform
sample `L`-Lipschitzness. -/
theorem memLp_two_ssegExtrap_sub {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {n : ℕ} [NeZero n] {X : Set E} (hne : X.Nonempty) (hclosed : IsClosed X)
    (hconv : Convex ℝ X) {F_samp : Fin n → E → E} {L : ℝ} (hlip : IsUniformLipschitzOn X L F_samp)
    {γ : ℕ → ℝ} (hγ_pos : ∀ k, 0 < γ k) {iSeq : ℕ → Ω → Fin n}
    (hi : ∀ k, Measurable[ℱ (k + 1)] (iSeq k)) {x0 : E} (hx0 : x0 ∈ X) {xStar : E}
    (hxStar : xStar ∈ X) (k : ℕ) :
    MemLp (fun ω ↦
      segExtrap X hne hclosed.isComplete hconv F_samp γ γ iSeq iSeq (fun _ ↦ x0) k ω - xStar)
      2 μ :=
  (memLp_two_sseg_iter_and_extrap hne hclosed hconv hlip hγ_pos hi hx0 hxStar k).2

private lemma sseg_sample_lip_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} [NeZero n] {X : Set E} {F_samp : Fin n → E → E} {L : ℝ}
    (hlip : IsUniformLipschitzOn X L F_samp) {x xHat : E} (hx : x ∈ X) (hxHat : xHat ∈ X)
    (i : Fin n) :
    ‖F_samp i x - F_samp i xHat‖ ^ 2 ≤ L ^ 2 * ‖xHat - x‖ ^ 2 ∧
      ‖meanOperator F_samp xHat - meanOperator F_samp x‖ ^ 2 ≤ L ^ 2 * ‖xHat - x‖ ^ 2 := by
  have h1 := (hlip.isLipschitzOn i).norm_sub_le hx hxHat; rw [norm_sub_rev x xHat] at h1
  have h2 := hlip.isLipschitzOn_meanOperator.norm_sub_le hxHat hx
  exact ⟨by nlinarith [norm_nonneg (F_samp i x - F_samp i xHat), norm_nonneg (xHat - x)],
    by nlinarith [norm_nonneg (meanOperator F_samp xHat - meanOperator F_samp x),
      norm_nonneg (xHat - x)]⟩

private lemma sseg_pointwise_growth_step {E Ω : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} [NeZero n] {X : Set E} (hne : X.Nonempty) (hcomp : IsComplete X) (hconv : Convex ℝ X)
    {F_samp : Fin n → E → E} {L : ℝ} (hlip : IsUniformLipschitzOn X L F_samp)
    {γ : ℕ → ℝ} (hγ_pos : ∀ k, 0 < γ k) {iSeq : ℕ → Ω → Fin n}
    {x0 xStar : E} (hx0 : x0 ∈ X) (hxStar : xStar ∈ X) (k : ℕ) (ω : Ω) :
    let F := meanOperator F_samp
    let x := segIter X hne hcomp hconv F_samp γ γ iSeq iSeq (fun _ ↦ x0)
    let xHat := segExtrap X hne hcomp hconv F_samp γ γ iSeq iSeq (fun _ ↦ x0)
    let g := F_samp (iSeq k ω) (x k ω)
    ‖x (k + 1) ω - xStar‖ ^ 2 ≤
      (1 + 16 * (γ k) ^ 2 * L ^ 2) * ‖x k ω - xStar‖ ^ 2 -
        ((1 / 4 - 17 * (γ k) ^ 2 * L ^ 2) * ‖xHat k ω - x k ω‖ ^ 2 +
          2 * γ k * inner ℝ (F (xHat k ω)) (xHat k ω - xStar)) +
        4 * (γ k) ^ 2 * ‖F (x k ω) - g‖ ^ 2 -
        2 * γ k * (inner ℝ (x k ω - xStar) g - inner ℝ (x k ω - xStar) (F (x k ω))) := by
  intro F x xHat g
  let gHat := F_samp (iSeq k ω) (xHat k ω)
  have hL_pos : 0 < L := hlip.1; have hγk : 0 < γ k := hγ_pos k
  have hxk_mem : x k ω ∈ X := segIter_mem hne hcomp hconv F_samp γ γ iSeq iSeq (x0 := fun _ ↦ x0)
    (ω := ω) hx0 k
  have hxhat_mem : xHat k ω ∈ X :=
    segExtrap_mem hne hcomp hconv F_samp γ γ iSeq iSeq (fun _ ↦ x0) k ω
  have hkey := segIter_first_key_bound hne hcomp hconv F_samp γ γ iSeq iSeq
    (fun _ ↦ x0) k ω hxStar
  change 0 ≤ (1 / 2 : ℝ) * (‖xStar - x k ω‖ ^ 2 - ‖xStar - x (k + 1) ω‖ ^ 2) -
    (1 / 2 : ℝ) * ‖x (k + 1) ω - xHat k ω‖ ^ 2 - (1 / 2 : ℝ) * ‖xHat k ω - x k ω‖ ^ 2 +
    inner ℝ (γ k • g - γ k • gHat) (x (k + 1) ω - xHat k ω) -
    γ k * inner ℝ gHat (xHat k ω - xStar) at hkey
  rw [norm_sub_rev xStar (x k ω), norm_sub_rev xStar (x (k + 1) ω), ← smul_sub,
    real_inner_smul_left] at hkey
  obtain ⟨hglip, hFlipsq⟩ := sseg_sample_lip_sq hlip hxk_mem hxhat_mem (iSeq k ω)
  have hy0 : 2 * γ k * inner ℝ (g - gHat) (x (k + 1) ω - xHat k ω) ≤
      (γ k) ^ 2 * L ^ 2 * ‖xHat k ω - x k ω‖ ^ 2 + ‖x (k + 1) ω - xHat k ω‖ ^ 2 := by
    have hy := mul_le_mul_of_nonneg_left
      (young_inner_le hγk (g - gHat) (x (k + 1) ω - xHat k ω)) (by positivity : 0 ≤ 2 * γ k)
    rw [mul_add, ← mul_assoc, ← mul_assoc, show (2 * γ k) * (γ k / 2) = (γ k) ^ 2 by ring,
      show (2 * γ k) * (1 / (2 * γ k)) = 1 by field_simp [hγk.ne'], one_mul] at hy
    nlinarith [mul_le_mul_of_nonneg_left hglip (sq_nonneg (γ k))]
  have h2y_lip : ∀ a : E, ‖a‖ ^ 2 ≤ L ^ 2 * ‖xHat k ω - x k ω‖ ^ 2 →
      2 * γ k * inner ℝ a (xHat k ω - xStar) ≤ (1 / 4 : ℝ) * ‖xHat k ω - x k ω‖ ^ 2 +
        4 * (γ k) ^ 2 * L ^ 2 * (2 * ‖x k ω - xStar‖ ^ 2 + 2 * ‖xHat k ω - x k ω‖ ^ 2) :=
    fun a ha ↦ by
      have hy := mul_le_mul_of_nonneg_left (young_inner_le
        (by positivity : 0 < 1 / (4 * γ k * L ^ 2)) a (xHat k ω - xStar))
        (by positivity : 0 ≤ 2 * γ k)
      rw [mul_add, ← mul_assoc, ← mul_assoc,
        show (2 * γ k) * (1 / (4 * γ k * L ^ 2) / 2) = 1 / (4 * L ^ 2) by
          field_simp [hγk.ne', hL_pos.ne'],
        show (2 * γ k) * (1 / (2 * (1 / (4 * γ k * L ^ 2)))) = 4 * (γ k) ^ 2 * L ^ 2 by
          field_simp [hγk.ne', hL_pos.ne']] at hy
      have h3 : (1 / (4 * L ^ 2)) * ‖a‖ ^ 2 ≤ (1 / 4 : ℝ) * ‖xHat k ω - x k ω‖ ^ 2 :=
        (mul_le_mul_of_nonneg_left ha (by positivity)).trans_eq (by field_simp [hL_pos.ne'])
      have hxhat_sq : ‖xHat k ω - xStar‖ ^ 2 ≤
          2 * ‖x k ω - xStar‖ ^ 2 + 2 * ‖xHat k ω - x k ω‖ ^ 2 := by
        have htri := norm_add_le (xHat k ω - x k ω) (x k ω - xStar)
        rw [show (xHat k ω - x k ω) + (x k ω - xStar) = xHat k ω - xStar by abel] at htri
        nlinarith [norm_nonneg (xHat k ω - xStar),
          sq_nonneg (‖xHat k ω - x k ω‖ - ‖x k ω - xStar‖)]
      linarith [mul_le_mul_of_nonneg_left hxhat_sq (by positivity : 0 ≤ 4 * (γ k) ^ 2 * L ^ 2)]
  have hy1 := h2y_lip (g - gHat) hglip; have hy2 := h2y_lip (F (xHat k ω) - F (x k ω)) hFlipsq
  have hy3 : 2 * γ k * inner ℝ (F (x k ω) - g) (xHat k ω - x k ω) ≤
      4 * (γ k) ^ 2 * ‖F (x k ω) - g‖ ^ 2 + (1 / 4 : ℝ) * ‖xHat k ω - x k ω‖ ^ 2 := by
    have hy := mul_le_mul_of_nonneg_left
      (young_inner_le (by positivity : 0 < 4 * γ k) (F (x k ω) - g) (xHat k ω - x k ω))
      (by positivity : 0 ≤ 2 * γ k)
    rwa [mul_add, ← mul_assoc, ← mul_assoc,
      show (2 * γ k) * ((4 * γ k) / 2) = 4 * (γ k) ^ 2 by ring,
      show (2 * γ k) * (1 / (2 * (4 * γ k))) = 1 / 4 by field_simp [hγk.ne']] at hy
  have h1 : inner ℝ gHat (xHat k ω - xStar) = inner ℝ (F (xHat k ω)) (xHat k ω - xStar) -
      inner ℝ (g - gHat) (xHat k ω - xStar) -
      inner ℝ (F (xHat k ω) - F (x k ω)) (xHat k ω - xStar) -
      inner ℝ (F (x k ω) - g) (xHat k ω - xStar) := by
    have hg_eq : inner ℝ gHat (xHat k ω - xStar) = inner ℝ (F (xHat k ω) - (g - gHat) -
        (F (xHat k ω) - F (x k ω)) - (F (x k ω) - g)) (xHat k ω - xStar) := by congr 1; abel
    rw [hg_eq]; simp only [inner_sub_left]
  have h2 : inner ℝ (F (x k ω) - g) (xHat k ω - xStar) =
      inner ℝ (F (x k ω) - g) (xHat k ω - x k ω) -
        (inner ℝ (x k ω - xStar) g - inner ℝ (x k ω - xStar) (F (x k ω))) := by
    rw [show xHat k ω - xStar = (xHat k ω - x k ω) + (x k ω - xStar) by abel, inner_add_right,
      real_inner_comm (x k ω - xStar) (F (x k ω) - g)]; simp only [inner_sub_right]; ring
  have hkey2 : 0 ≤ ‖x k ω - xStar‖ ^ 2 - ‖x (k + 1) ω - xStar‖ ^ 2 -
      ‖x (k + 1) ω - xHat k ω‖ ^ 2 - ‖xHat k ω - x k ω‖ ^ 2 +
      2 * γ k * inner ℝ (g - gHat) (x (k + 1) ω - xHat k ω) -
      2 * γ k * inner ℝ gHat (xHat k ω - xStar) := by
    have h2m := mul_le_mul_of_nonneg_left hkey (by norm_num : (0 : ℝ) ≤ 2)
    ring_nf at h2m ⊢; linarith
  rw [h1, h2] at hkey2; ring_nf at hkey2 hy0 hy1 hy2 hy3 ⊢; linarith

/-- Conditional one-step squared-distance growth control for symmetric-step `S-SEG` under
monotonicity, uniform sample `L`-Lipschitzness, conditional unbiasedness, and step sizes
`0 < γ k ≤ 1 / (9 * L)`. -/
theorem sseg_dist_to_sol_growth_control {E Ω : Type*}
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
    {iSeq : ℕ → Ω → Fin n} (hi : ∀ k, Measurable[ℱ (k + 1)] (iSeq k))
    {x0 : E} (hx0 : x0 ∈ X)
    (hunb : IsUnbiasedOracle μ ℱ (meanOperator F_samp) F_samp
      (segIter X hne hclosed.isComplete hconv F_samp γ γ iSeq iSeq (fun _ ↦ x0)) iSeq)
    (k : ℕ) :
    let F := meanOperator F_samp
    let x := segIter X hne hclosed.isComplete hconv F_samp γ γ iSeq iSeq (fun _ ↦ x0)
    let xHat := segExtrap X hne hclosed.isComplete hconv F_samp γ γ iSeq iSeq (fun _ ↦ x0)
    let σ_sq := 2 * Finset.univ.sup' Finset.univ_nonempty (fun j : Fin n ↦ ‖F_samp j xStar‖ ^ 2)
    let d_k := 24 * (γ k) ^ 2 * L ^ 2
    let c_k := 4 * (γ k) ^ 2 * σ_sq
    let b_k := μ[fun ω ↦
      (1 / 4 - 17 * (γ k) ^ 2 * L ^ 2) * ‖xHat k ω - x k ω‖ ^ 2 +
        2 * γ k * inner ℝ (F (xHat k ω)) (xHat k ω - xStar) | ℱ k]
    (μ[fun ω ↦ ‖x (k + 1) ω - xStar‖ ^ 2 | ℱ k] ≤ᵐ[μ]
      fun ω ↦ (1 + d_k) * ‖x k ω - xStar‖ ^ 2 - b_k ω + c_k) ∧
    (0 ≤ᵐ[μ] b_k) := by
  intro F x xHat σ_sq d_k c_k b_k
  have hcomp : IsComplete X := hclosed.isComplete; have hL_pos : 0 < L := hlip.1
  have hγk : 0 < γ k := hγ_pos k
  have hγ_coef : 0 ≤ 1 / 4 - 17 * (γ k) ^ 2 * L ^ 2 := by
    have h1 : γ k * L ≤ 1 / 9 := (le_div_iff₀ hL_pos).mp ((hγ_le k).trans_eq (by ring))
    nlinarith [mul_nonneg hγk.le hL_pos.le]
  have hF_lip : IsLipschitzOn X L F := hlip.isLipschitzOn_meanOperator
  have hx_mem : ∀ m ω, x m ω ∈ X := fun m ω ↦
    segIter_mem hne hcomp hconv F_samp γ γ iSeq iSeq (x0 := fun _ ↦ x0) (ω := ω) hx0 m
  have hxHat_mem : ∀ m ω, xHat m ω ∈ X := fun m ω ↦
    segExtrap_mem hne hcomp hconv F_samp γ γ iSeq iSeq (fun _ ↦ x0) m ω
  have hx_adp := stronglyAdapted_ssegIter hne hcomp hconv hlip γ hi hx0
  have hxHat_adp := stronglyAdapted_ssegExtrap hne hcomp hconv hlip γ hi hx0
  have hx_L2 := fun m ↦
    memLp_two_ssegIter_sub (μ := μ) hne hclosed hconv hlip hγ_pos hi hx0 hxStar.mem m
  have hxHat_L2 := fun m ↦
    memLp_two_ssegExtrap_sub (μ := μ) hne hclosed hconv hlip hγ_pos hi hx0 hxStar.mem m
  have hvar := uniformLipschitzOn_implies_generalizedVarianceBound hxStar.mem hx_mem hx_adp
    (fun m ↦ ((hx_L2 m).add (memLp_const xStar)).ae_eq
      (ae_of_all _ fun ω ↦ by dsimp only [x]; simp)) hlip hunb
  let e : Ω → ℝ := fun ω ↦ (1 / 4 - 17 * (γ k) ^ 2 * L ^ 2) * ‖xHat k ω - x k ω‖ ^ 2 +
    2 * γ k * inner ℝ (F (xHat k ω)) (xHat k ω - xStar)
  have hx_sq_int : Integrable (fun ω ↦ ‖x k ω - xStar‖ ^ 2) μ :=
    (hx_L2 k).integrable_norm_pow (by norm_num)
  have hmean_L2 : ∀ {z : Ω → E} {m : MeasurableSpace Ω}, m ≤ mΩ → (∀ ω, z ω ∈ X) →
      StronglyMeasurable[m] z → MemLp (fun ω ↦ z ω - xStar) 2 μ →
      StronglyMeasurable[m] (fun ω ↦ F (z ω)) ∧ MemLp (fun ω ↦ F (z ω)) 2 μ :=
    fun {z m} hm hz_mem hz_sm hz_L2 ↦
      have hF_sm := stronglyMeasurable_comp_continuousOn hF_lip.continuousOn hz_sm hz_mem
      ⟨hF_sm, (((hz_L2.norm.const_mul L).add (memLp_const ‖F xStar‖)).mono'
        (hF_sm.mono hm).aestronglyMeasurable (ae_of_all _ fun ω ↦ by
          simp only [Pi.add_apply]
          linarith [norm_le_norm_sub_add (F (z ω)) (F xStar),
            hF_lip.norm_sub_le (hz_mem ω) hxStar.mem]))⟩
  obtain ⟨hFhat_meas, hFhat_L2⟩ :=
    hmean_L2 (ℱ.le (k + 1)) (hxHat_mem k) (hxHat_adp k) (hxHat_L2 k)
  obtain ⟨hFx_meas, hFx_L2⟩ := hmean_L2 (ℱ.le k) (hx_mem k) (hx_adp k) (hx_L2 k)
  have hFhat_in_int := integrable_inner_of_integrable_norm_sq
    (hFhat_meas.mono (ℱ.le (k + 1))).aestronglyMeasurable (hxHat_L2 k).aestronglyMeasurable
    (hFhat_L2.integrable_norm_pow (by norm_num)) ((hxHat_L2 k).integrable_norm_pow (by norm_num))
  have he_int : Integrable e μ := ((((hxHat_L2 k).sub (hx_L2 k)).ae_eq (ae_of_all _ fun ω ↦ by
    dsimp only [xHat, x]; simp)).integrable_norm_pow (by norm_num) |>.const_mul _).add
    (hFhat_in_int.const_mul (2 * γ k))
  refine ⟨?_, condExp_nonneg (ae_of_all _ fun ω ↦ add_nonneg (mul_nonneg hγ_coef (sq_nonneg _))
    (mul_nonneg (by positivity) (inner_nonneg_of_isMintyVIPSol hconv hmono hF_lip.continuousOn
      hxStar (hxHat_mem k ω))))⟩
  let W1 : Ω → ℝ := fun ω ↦ (1 + 16 * (γ k) ^ 2 * L ^ 2) * ‖x k ω - xStar‖ ^ 2
  let W2 : Ω → ℝ := fun ω ↦ -e ω
  let W3 : Ω → ℝ := fun ω ↦ 4 * (γ k) ^ 2 * ‖F (x k ω) - F_samp (iSeq k ω) (x k ω)‖ ^ 2
  let W4 : Ω → ℝ := fun ω ↦ -2 * γ k *
    (inner ℝ (x k ω - xStar) (F_samp (iSeq k ω) (x k ω)) - inner ℝ (x k ω - xStar) (F (x k ω)))
  have hsm_x : StronglyMeasurable[ℱ k] (fun ω ↦ x k ω - xStar) :=
    (hx_adp k).sub stronglyMeasurable_const
  have hg_L2 := memLp_two_sample_of_memLp_sub hF_lip hxStar.mem (hx_mem k) (hx_L2 k)
    (hunb.integrable_sample k) (hvar.integrable_sq k)
  have hing_int : Integrable (fun ω ↦ inner ℝ (x k ω - xStar) (F_samp (iSeq k ω) (x k ω))) μ :=
    integrable_inner_of_integrable_norm_sq (hx_L2 k).aestronglyMeasurable
      (hunb.integrable_sample k).aestronglyMeasurable hx_sq_int
      (hg_L2.integrable_norm_pow (by norm_num))
  have hinF_int : Integrable (fun ω ↦ inner ℝ (x k ω - xStar) (F (x k ω))) μ :=
    integrable_inner_of_integrable_norm_sq (hx_L2 k).aestronglyMeasurable
      (hFx_meas.mono (ℱ.le k)).aestronglyMeasurable hx_sq_int
      (hFx_L2.integrable_norm_pow (by norm_num))
  have hW1_int : Integrable W1 μ := hx_sq_int.const_mul _
  have hW2_int : Integrable W2 μ := he_int.neg
  have hW3_int : Integrable W3 μ := (hvar.integrable_sq k).const_mul _
  have hW4_int : Integrable W4 μ := (hing_int.sub hinF_int).const_mul _
  have hmono_ce := condExp_mono (m := ℱ k) ((hx_L2 (k + 1)).integrable_norm_pow (by norm_num))
    (((hW1_int.add hW2_int).add hW3_int).add hW4_int) (ae_of_all _ fun ω ↦ by
      have hp := sseg_pointwise_growth_step hne hcomp hconv hlip hγ_pos (iSeq := iSeq) hx0
        hxStar.mem k ω
      simp only [Pi.add_apply]; dsimp only [W1, W2, W3, W4, e, x, xHat, F] at hp ⊢; linarith)
  have hW1_ce : μ[W1 | ℱ k] = W1 :=
    condExp_of_stronglyMeasurable (ℱ.le k) ((hsm_x.norm.pow 2).const_mul _) hW1_int
  have hW2_ce : μ[W2 | ℱ k] =ᵐ[μ] fun ω ↦ -b_k ω := by
    rw [show W2 = (-1 : ℝ) • e by ext ω; simp [W2, smul_eq_mul]]
    filter_upwards [condExp_smul (-1 : ℝ) e (ℱ k)] with ω hs
    simp only [Pi.smul_apply, smul_eq_mul, neg_one_mul] at hs; exact hs
  have hW3_ce : μ[W3 | ℱ k] ≤ᵐ[μ]
      fun ω ↦ 8 * (γ k) ^ 2 * L ^ 2 * ‖x k ω - xStar‖ ^ 2 + 4 * (γ k) ^ 2 * σ_sq := by
    rw [show W3 = (4 * (γ k) ^ 2) • fun ω ↦ ‖F (x k ω) - F_samp (iSeq k ω) (x k ω)‖ ^ 2 by
      ext ω; simp [W3, smul_eq_mul]]
    filter_upwards [condExp_smul (4 * (γ k) ^ 2)
      (fun ω ↦ ‖F (x k ω) - F_samp (iSeq k ω) (x k ω)‖ ^ 2) (ℱ k), hvar.condExp_le k] with ω hs hv
    have hσ_nn : 0 ≤ σ_sq := mul_nonneg (by positivity) ((sq_nonneg _).trans
      (Finset.le_sup' (fun j : Fin n ↦ ‖F_samp j xStar‖ ^ 2) (Finset.mem_univ (0 : Fin n))))
    simp only [Pi.smul_apply, smul_eq_mul] at hs; rw [Real.sq_sqrt hσ_nn] at hv
    rw [hs]; linarith [mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 4 * (γ k) ^ 2)]
  have hW4_ce : μ[W4 | ℱ k] =ᵐ[μ] 0 := by
    have hpull : μ[fun ω ↦ inner ℝ (x k ω - xStar) (F_samp (iSeq k ω) (x k ω)) | ℱ k] =ᵐ[μ]
        fun ω ↦ inner ℝ (x k ω - xStar) (μ[fun ω' ↦ F_samp (iSeq k ω') (x k ω') | ℱ k] ω) :=
      condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hsm_x hing_int
        (hunb.integrable_sample k)
    have hF_ce := condExp_of_stronglyMeasurable (ℱ.le k) (hsm_x.inner hFx_meas) hinF_int
    rw [show W4 = (-2 * γ k) • ((fun ω ↦ inner ℝ (x k ω - xStar) (F_samp (iSeq k ω) (x k ω))) -
        fun ω ↦ inner ℝ (x k ω - xStar) (F (x k ω))) by
      ext ω; simp [W4, Pi.sub_apply, smul_eq_mul]]
    filter_upwards [condExp_smul (-2 * γ k)
      ((fun ω ↦ inner ℝ (x k ω - xStar) (F_samp (iSeq k ω) (x k ω))) -
        fun ω ↦ inner ℝ (x k ω - xStar) (F (x k ω))) (ℱ k),
      condExp_sub hing_int hinF_int (ℱ k), hpull, hunb.condExp_ae_eq k] with ω hs hsub hp hun
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hs ⊢
    change μ[fun ω' ↦ F_samp (iSeq k ω') (x k ω') | ℱ k] ω = F (x k ω) at hun
    rw [hs, hsub, Pi.sub_apply, hF_ce, hp, hun, sub_self, mul_zero]
  filter_upwards [hmono_ce, condExp_add ((hW1_int.add hW2_int).add hW3_int) hW4_int (ℱ k),
    condExp_add (hW1_int.add hW2_int) hW3_int (ℱ k), condExp_add hW1_int hW2_int (ℱ k),
    hW2_ce, hW3_ce, hW4_ce] with ω hm h1 h2 h3 hw2 hw3 hw4
  rw [h1, Pi.add_apply, h2, Pi.add_apply, h3, Pi.add_apply, hW1_ce] at hm
  simp only [Pi.zero_apply] at hw4; dsimp only [W1, d_k, c_k] at hm ⊢; linarith

end SSegGrowthControl

/-! ### Unbounded-Domain High-Probability Restricted-Gap Bound for S-SEG -/

section SSegHighProb

private lemma sseg_pointwise_gap_sum_le {E Ω : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} [NeZero n] {X : Set E} (hne : X.Nonempty) (hcomp : IsComplete X) (hconv : Convex ℝ X)
    {F_samp : Fin n → E → E} {L : ℝ}
    (hmono : GameTheory.IsMonotoneOperatorOn X (meanOperator F_samp))
    (hlip : IsUniformLipschitzOn X L F_samp)
    {γ : ℕ → ℝ} (hγ_pos : ∀ k, 0 < γ k) (hγ_le : ∀ k, γ k ≤ 1 / (9 * L)) (hγ_anti : Antitone γ)
    (iSeq : ℕ → Ω → Fin n) {x0 xStar : E} (hx0 : x0 ∈ X) (hxStar : xStar ∈ X)
    {D : ℝ} (hD : 0 ≤ D) {ω : Ω} {N : ℕ}
    (hstay : ∀ k : ℕ,
      ‖segIter X hne hcomp hconv F_samp γ γ iSeq iSeq (fun _ ↦ x0) k ω - xStar‖ ≤ D / 2)
    {A_evt : ℕ → Set Ω} (hω_A : ∀ k, ω ∈ A_evt k) :
    let F := meanOperator F_samp
    let x := segIter X hne hcomp hconv F_samp γ γ iSeq iSeq (fun _ ↦ x0)
    let xHat := segExtrap X hne hcomp hconv F_samp γ γ iSeq iSeq (fun _ ↦ x0)
    let Δ := fun k ω' ↦ F (x k ω') - F_samp (iSeq k ω') (x k ω')
    let ΔTilde := fun k ↦ (A_evt k).indicator (Δ k)
    let sTilde := fun k ω' ↦ inner ℝ (ΔTilde k ω') (x k ω' - xStar)
    let R_tilde := fun ω' ↦ ∑ k ∈ Finset.range (N + 1),
      γ k * (A_evt k).indicator (fun ω'' ↦ 16 * L ^ 2 * D ^ 2 + 2 * ‖Δ k ω''‖ ^ 2) ω'
    let S_upper := fun ω' ↦
      |∑ k ∈ Finset.range (N + 1), sTilde k ω'| +
        (D / 2) * ‖∑ k ∈ Finset.range (N + 1), ΔTilde k ω'‖
    ballGap X F xStar (D / 2) (ergodicAvg (fun k ↦ xHat k ω) N) ≤
      ((N + 1 : ℝ)⁻¹) * (D ^ 2 / (2 * γ (N + 1)) + R_tilde ω + S_upper ω) := by
  intro F x xHat Δ ΔTilde sTilde R_tilde S_upper
  have hne_XZ : (X ∩ Metric.closedBall xStar (D / 2)).Nonempty :=
    ⟨xStar, hxStar, Metric.mem_closedBall_self (by positivity)⟩
  have hL_pos : 0 < L := hlip.1
  refine restrictedGap_ergodicAvg_le_of_sum_le hne_XZ fun u hu ↦ ?_
  have hu_dist : ‖u - xStar‖ ≤ D / 2 := dist_eq_norm u xStar ▸ Metric.mem_closedBall.mp hu.2
  have hstep : ∀ k ∈ Finset.range (N + 1),
      inner ℝ (F u) (xHat k ω - u) ≤
        (1 / (2 * γ k)) * (‖u - x k ω‖ ^ 2 - ‖u - x (k + 1) ω‖ ^ 2) +
          γ k * (16 * L ^ 2 * D ^ 2 + 2 * ‖Δ k ω‖ ^ 2) +
          inner ℝ (ΔTilde k ω) (x k ω - xStar) + inner ℝ (ΔTilde k ω) (xStar - u) := by
    intro k _
    have hγk : 0 < γ k := hγ_pos k
    have hxk_mem : x k ω ∈ X := segIter_mem hne hcomp hconv F_samp γ γ iSeq iSeq
      (x0 := fun _ ↦ x0) (ω := ω) hx0 k
    have hxhat_mem : xHat k ω ∈ X :=
      segExtrap_mem hne hcomp hconv F_samp γ γ iSeq iSeq (fun _ ↦ x0) k ω
    let g := F_samp (iSeq k ω) (x k ω)
    let gHat := F_samp (iSeq k ω) (xHat k ω)
    have hkey := segIter_first_key_bound hne hcomp hconv F_samp γ γ iSeq iSeq
      (fun _ ↦ x0) k ω hu.1
    change 0 ≤ (1 / 2 : ℝ) * (‖u - x k ω‖ ^ 2 - ‖u - x (k + 1) ω‖ ^ 2) -
      (1 / 2 : ℝ) * ‖x (k + 1) ω - xHat k ω‖ ^ 2 - (1 / 2 : ℝ) * ‖xHat k ω - x k ω‖ ^ 2 +
      inner ℝ (γ k • g - γ k • gHat) (x (k + 1) ω - xHat k ω) -
      γ k * inner ℝ gHat (xHat k ω - u) at hkey
    rw [← smul_sub, real_inner_smul_left] at hkey
    obtain ⟨hglip, hFlipsq⟩ := sseg_sample_lip_sq hlip hxk_mem hxhat_mem (iSeq k ω)
    have hy0 : γ k * inner ℝ (g - gHat) (x (k + 1) ω - xHat k ω) ≤
        ((γ k) ^ 2 / 2) * L ^ 2 * ‖xHat k ω - x k ω‖ ^ 2 +
          (1 / 2 : ℝ) * ‖x (k + 1) ω - xHat k ω‖ ^ 2 := by
      have hy := mul_le_mul_of_nonneg_left
        (young_inner_le hγk (g - gHat) (x (k + 1) ω - xHat k ω)) hγk.le
      rw [mul_add, ← mul_assoc, ← mul_assoc, show γ k * (γ k / 2) = (γ k) ^ 2 / 2 by ring,
        show γ k * (1 / (2 * γ k)) = 1 / 2 by field_simp [hγk.ne']] at hy
      nlinarith [mul_le_mul_of_nonneg_left hglip (by positivity : 0 ≤ (γ k) ^ 2 / 2)]
    have hdiv : inner ℝ gHat (xHat k ω - u) ≤
        (1 / (2 * γ k)) * (‖u - x k ω‖ ^ 2 - ‖u - x (k + 1) ω‖ ^ 2) -
          (1 / (2 * γ k)) * (1 - (γ k) ^ 2 * L ^ 2) * ‖xHat k ω - x k ω‖ ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left (by linarith : γ k * inner ℝ gHat (xHat k ω - u) ≤
        (1 / 2 : ℝ) * (‖u - x k ω‖ ^ 2 - ‖u - x (k + 1) ω‖ ^ 2) -
          (1 / 2 : ℝ) * (1 - (γ k) ^ 2 * L ^ 2) * ‖xHat k ω - x k ω‖ ^ 2) (inv_nonneg.mpr hγk.le)
      rw [← mul_assoc, inv_mul_cancel₀ hγk.ne', one_mul] at hmul
      refine hmul.trans_eq ?_; field_simp [hγk.ne']
    have hxu : ‖x k ω - u‖ ^ 2 ≤ D ^ 2 := by
      have h1 : ‖x k ω - u‖ ≤ D := by
        have := norm_sub_le_norm_sub_add_norm_sub (x k ω) xStar u
        rw [norm_sub_rev xStar u] at this; linarith [hstay k]
      nlinarith [norm_nonneg (x k ω - u)]
    have hxhat_u : ‖xHat k ω - u‖ ^ 2 ≤ 2 * D ^ 2 + 2 * ‖xHat k ω - x k ω‖ ^ 2 := by
      have htri := norm_add_le (xHat k ω - x k ω) (x k ω - u)
      rw [show (xHat k ω - x k ω) + (x k ω - u) = xHat k ω - u by abel] at htri
      nlinarith [norm_nonneg (xHat k ω - u), sq_nonneg (‖xHat k ω - x k ω‖ - ‖x k ω - u‖)]
    have hy_lip_u : ∀ a : E, ‖a‖ ^ 2 ≤ L ^ 2 * ‖xHat k ω - x k ω‖ ^ 2 →
        inner ℝ a (xHat k ω - u) ≤ (1 / (16 * γ k)) * ‖xHat k ω - x k ω‖ ^ 2 +
          4 * γ k * L ^ 2 * (2 * D ^ 2 + 2 * ‖xHat k ω - x k ω‖ ^ 2) := fun a ha ↦ by
      have hy := young_inner_le (by positivity : 0 < 1 / (8 * γ k * L ^ 2)) a (xHat k ω - u)
      rw [show (1 / (8 * γ k * L ^ 2)) / 2 = 1 / (16 * γ k * L ^ 2) by ring,
        show 1 / (2 * (1 / (8 * γ k * L ^ 2))) = 4 * γ k * L ^ 2 by
          field_simp [hγk.ne', hL_pos.ne']; norm_num] at hy
      have hm1 : (1 / (16 * γ k * L ^ 2)) * ‖a‖ ^ 2 ≤
          (1 / (16 * γ k)) * ‖xHat k ω - x k ω‖ ^ 2 :=
        (mul_le_mul_of_nonneg_left ha (by positivity)).trans_eq
          (by field_simp [hγk.ne', hL_pos.ne'])
      linarith [mul_le_mul_of_nonneg_left hxhat_u (by positivity : 0 ≤ 4 * γ k * L ^ 2)]
    have hy1 := hy_lip_u (F (xHat k ω) - F (x k ω)) hFlipsq
    have hy2 := hy_lip_u (g - gHat) hglip
    have hy3 : inner ℝ (Δ k ω) (xHat k ω - x k ω) ≤
        2 * γ k * ‖Δ k ω‖ ^ 2 + (1 / (8 * γ k)) * ‖xHat k ω - x k ω‖ ^ 2 := by
      have hy := young_inner_le (by positivity : 0 < 4 * γ k) (Δ k ω) (xHat k ω - x k ω)
      rwa [show (4 * γ k) / 2 = 2 * γ k by ring,
        show 1 / (2 * (4 * γ k)) = 1 / (8 * γ k) by ring] at hy
    have hF_split : inner ℝ (F (xHat k ω)) (xHat k ω - u) =
        inner ℝ gHat (xHat k ω - u) + inner ℝ (F (xHat k ω) - F (x k ω)) (xHat k ω - u) +
          inner ℝ (g - gHat) (xHat k ω - u) + inner ℝ (Δ k ω) (xHat k ω - x k ω) +
          inner ℝ (Δ k ω) (x k ω - xStar) + inner ℝ (Δ k ω) (xStar - u) := by
      have h1 : inner ℝ (F (xHat k ω)) (xHat k ω - u) = inner ℝ (gHat +
          (F (xHat k ω) - F (x k ω)) + (g - gHat) + Δ k ω) (xHat k ω - u) := by
        congr 1; dsimp only [Δ, g, gHat]; abel
      have hid : inner ℝ (Δ k ω) (xHat k ω - u) = inner ℝ (Δ k ω) (xHat k ω - x k ω) +
          inner ℝ (Δ k ω) (x k ω - xStar) + inner ℝ (Δ k ω) (xStar - u) := by
        rw [show xHat k ω - u = (xHat k ω - x k ω) + (x k ω - xStar) + (xStar - u) by abel,
          inner_add_right, inner_add_right]
      rw [h1, inner_add_left, inner_add_left, inner_add_left, hid]; ring
    have hdrop : 0 ≤ (1 / (2 * γ k)) * (1 / 2 - 33 * (γ k) ^ 2 * L ^ 2) *
        ‖xHat k ω - x k ω‖ ^ 2 := mul_nonneg (mul_nonneg (by positivity) (by
      have h1 : γ k * L ≤ 1 / 9 := (le_div_iff₀ hL_pos).mp ((hγ_le k).trans_eq (by ring))
      nlinarith [mul_nonneg hγk.le hL_pos.le])) (sq_nonneg _)
    have hident : -(1 / (2 * γ k)) * (1 - (γ k) ^ 2 * L ^ 2) * ‖xHat k ω - x k ω‖ ^ 2 +
        ((1 / (16 * γ k)) * ‖xHat k ω - x k ω‖ ^ 2 +
          4 * γ k * L ^ 2 * (2 * D ^ 2 + 2 * ‖xHat k ω - x k ω‖ ^ 2)) +
        ((1 / (16 * γ k)) * ‖xHat k ω - x k ω‖ ^ 2 +
          4 * γ k * L ^ 2 * (2 * D ^ 2 + 2 * ‖xHat k ω - x k ω‖ ^ 2)) +
        (2 * γ k * ‖Δ k ω‖ ^ 2 + (1 / (8 * γ k)) * ‖xHat k ω - x k ω‖ ^ 2) =
        -(1 / (2 * γ k)) * (1 / 2 - 33 * (γ k) ^ 2 * L ^ 2) * ‖xHat k ω - x k ω‖ ^ 2 +
          γ k * (16 * L ^ 2 * D ^ 2 + 2 * ‖Δ k ω‖ ^ 2) := by field_simp [hγk.ne']; ring
    have hm := GameTheory.isMonotoneOperatorOn_iff.mp hmono (xHat k ω) hxhat_mem u hu.1
    rw [inner_sub_left] at hm; dsimp only [ΔTilde]
    rw [Set.indicator_of_mem (hω_A k) (Δ k)]; linarith
  have hsum_main := Finset.sum_le_sum hstep; simp only [Finset.sum_add_distrib] at hsum_main
  have htel := inv_step_telescope_sum_le hγ_pos hγ_anti hD hu.2 N fun k _ ↦ hstay k
  change ∑ k ∈ Finset.range (N + 1), (1 / (2 * γ k)) * (‖u - x k ω‖ ^ 2 - ‖u - x (k + 1) ω‖ ^ 2) ≤
    D ^ 2 / (2 * γ (N + 1)) at htel
  have hR_eq : ∑ k ∈ Finset.range (N + 1),
      γ k * (16 * L ^ 2 * D ^ 2 + 2 * ‖Δ k ω‖ ^ 2) = R_tilde ω :=
    Finset.sum_congr rfl fun k _ ↦ by rw [Set.indicator_of_mem (hω_A k)]
  have hS1 : ∑ k ∈ Finset.range (N + 1), inner ℝ (ΔTilde k ω) (x k ω - xStar) ≤
      |∑ k ∈ Finset.range (N + 1), sTilde k ω| := le_abs_self _
  have hS2 : ∑ k ∈ Finset.range (N + 1), inner ℝ (ΔTilde k ω) (xStar - u) ≤
      (D / 2) * ‖∑ k ∈ Finset.range (N + 1), ΔTilde k ω‖ := by
    rw [← sum_inner, mul_comm (D / 2)]
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      (by simpa only [norm_sub_rev xStar u] using hu_dist) (norm_nonneg _))
  dsimp only [S_upper]; linarith

private lemma sseg_stopped_bounds {E Ω : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {n : ℕ} [NeZero n]
    {X : Set E} (hne : X.Nonempty) (hcomp : IsComplete X) (hconv : Convex ℝ X)
    {F_samp : Fin n → E → E} {L : ℝ} (hlip : IsUniformLipschitzOn X L F_samp)
    {xStar : E} (hxStar : xStar ∈ X) {γ : ℕ → ℝ} (hγ_pos : ∀ k, 0 < γ k)
    {iSeq : ℕ → Ω → Fin n} {x0 : E} (hx0 : x0 ∈ X)
    (hunb : IsUnbiasedOracle μ ℱ (meanOperator F_samp) F_samp
      (segIter X hne hcomp hconv F_samp γ γ iSeq iSeq (fun _ ↦ x0)) iSeq)
    (hx_adp : StronglyAdapted ℱ (segIter X hne hcomp hconv F_samp γ γ iSeq iSeq (fun _ ↦ x0)))
    (hx_L2 : ∀ k, MemLp (fun ω ↦
      segIter X hne hcomp hconv F_samp γ γ iSeq iSeq (fun _ ↦ x0) k ω - xStar) 2 μ)
    {A_evt : ℕ → Set Ω} (hA_meas : ∀ k, MeasurableSet[ℱ k] (A_evt k)) {D_δ δ : ℝ}
    (hA_bound : ∀ k, ∀ ω ∈ A_evt k,
      ‖segIter X hne hcomp hconv F_samp γ γ iSeq iSeq (fun _ ↦ x0) k ω - xStar‖ ^ 2 ≤ D_δ ^ 2 / 4)
    (hx_exp_bound : ∀ k, ∫ ω,
      ‖segIter X hne hcomp hconv F_samp γ γ iSeq iSeq (fun _ ↦ x0) k ω - xStar‖ ^ 2 ∂μ ≤
        δ * D_δ ^ 2 / 4) (N : ℕ) :
    let F := meanOperator F_samp
    let x := segIter X hne hcomp hconv F_samp γ γ iSeq iSeq (fun _ ↦ x0)
    let σ_sq := 2 * Finset.univ.sup' Finset.univ_nonempty (fun j : Fin n ↦ ‖F_samp j xStar‖ ^ 2)
    let Δ := fun k ω' ↦ F (x k ω') - F_samp (iSeq k ω') (x k ω')
    let R_tilde := fun ω' ↦ ∑ k ∈ Finset.range (N + 1),
      γ k * (A_evt k).indicator (fun ω'' ↦ 16 * L ^ 2 * D_δ ^ 2 + 2 * ‖Δ k ω''‖ ^ 2) ω'
    (∀ k, ∫ ω in A_evt k, ‖Δ k ω‖ ^ 2 ∂μ ≤ L ^ 2 * δ * D_δ ^ 2 / 2 + 2 * σ_sq) ∧
    Integrable R_tilde μ ∧
    ∫ ω, R_tilde ω ∂μ ≤ (17 * L ^ 2 * D_δ ^ 2 + 2 * σ_sq) * ∑ k ∈ Finset.range (N + 1), γ k ∧
    ∀ k, Integrable (fun ω ↦ ‖Δ k ω‖ ^ 2) μ := by
  intro F x σ_sq Δ R_tilde
  have hx_mem : ∀ m ω, x m ω ∈ X := fun m ω ↦
    segIter_mem hne hcomp hconv F_samp γ γ iSeq iSeq (x0 := fun _ ↦ x0) (ω := ω) hx0 m
  have hvar := uniformLipschitzOn_implies_generalizedVarianceBound hxStar hx_mem hx_adp
    (fun m ↦ ((hx_L2 m).add (memLp_const xStar)).ae_eq
      (ae_of_all _ fun ω ↦ by dsimp only [x]; simp)) hlip hunb
  have hσ_nn : 0 ≤ σ_sq := mul_nonneg (by positivity) ((sq_nonneg _).trans
    (Finset.le_sup' (fun j : Fin n ↦ ‖F_samp j xStar‖ ^ 2) (Finset.mem_univ (0 : Fin n))))
  have hvar_ce : ∀ k, μ[fun ω ↦ ‖Δ k ω‖ ^ 2 | ℱ k] ≤ᵐ[μ]
      fun ω ↦ 2 * L ^ 2 * ‖x k ω - xStar‖ ^ 2 + σ_sq := fun k ↦ by
    filter_upwards [hvar.condExp_le k] with ω hω; rwa [Real.sq_sqrt hσ_nn] at hω
  have hΔ_exp_le : ∀ k, ∫ ω in A_evt k, ‖Δ k ω‖ ^ 2 ∂μ ≤ L ^ 2 * δ * D_δ ^ 2 / 2 + 2 * σ_sq :=
    fun k ↦ by
      have hlin := setIntegral_le_linear_of_condExp_le (ℱ.le k) (hA_meas k)
        (hvar.integrable_sq k) ((hx_L2 k).integrable_norm_pow (by norm_num)) hσ_nn (hvar_ce k)
      have hset_le := setIntegral_le_integral ((hx_L2 k).integrable_norm_pow (by norm_num))
        (ae_of_all _ fun _ ↦ sq_nonneg _) (s := A_evt k)
      nlinarith [hx_exp_bound k, sq_nonneg L]
  have hΔ_A_le : ∀ k, ∫ ω in A_evt k, ‖Δ k ω‖ ^ 2 ∂μ ≤ L ^ 2 * D_δ ^ 2 / 2 + σ_sq := fun k ↦
    setIntegral_le_const_of_condExp_le (ℱ.le k) (hA_meas k) (hvar.integrable_sq k)
      ((((hx_L2 k).integrable_norm_pow (by norm_num)).const_mul _).add (integrable_const _))
      (hvar_ce k) (by positivity) fun ω hωA ↦ by
        simp only [Pi.add_apply]; nlinarith [hA_bound k ω hωA, sq_nonneg L]
  have hterm_int : ∀ k, Integrable (fun ω ↦ γ k * (A_evt k).indicator
      (fun ω'' ↦ 16 * L ^ 2 * D_δ ^ 2 + 2 * ‖Δ k ω''‖ ^ 2) ω) μ := fun k ↦
    (((integrable_const _).add ((hvar.integrable_sq k).const_mul 2)).indicator
      ((ℱ.le k) _ (hA_meas k))).const_mul _
  refine ⟨hΔ_exp_le, integrable_finsetSum _ fun k _ ↦ hterm_int k, ?_, hvar.integrable_sq⟩
  dsimp only [R_tilde]; rw [integral_finsetSum _ fun k _ ↦ hterm_int k, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [integral_const_mul, integral_indicator ((ℱ.le k) _ (hA_meas k)), integral_add
    (f := fun _ ↦ 16 * L ^ 2 * D_δ ^ 2) (g := fun ω ↦ 2 * ‖Δ k ω‖ ^ 2)
    (integrable_const _).integrableOn (((hvar.integrable_sq k).const_mul 2).integrableOn),
    setIntegral_const, smul_eq_mul, integral_const_mul]
  have h1 : μ.real (A_evt k) * (16 * L ^ 2 * D_δ ^ 2) ≤ 16 * L ^ 2 * D_δ ^ 2 :=
    mul_le_of_le_one_left (by positivity) measureReal_le_one
  exact (mul_le_mul_of_nonneg_left (by linarith [hΔ_A_le k]) (hγ_pos k).le).trans_eq
    (mul_comm _ _)

/-- High-probability radius control and conditional expected restricted-gap bound for
symmetric-step `S-SEG` on an arbitrary closed convex domain `X` under uniform sample
`L`-Lipschitzness, conditional unbiasedness, and nonincreasing square-summable step sizes. -/
theorem sseg_unbounded_domain_high_prob_cond_exp_bound {E Ω : Type*}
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
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let F := meanOperator F_samp
    let x := segIter X hne hclosed.isComplete hconv F_samp γ γ iSeq iSeq (fun _ ↦ x0)
    let xHat := segExtrap X hne hclosed.isComplete hconv F_samp γ γ iSeq iSeq (fun _ ↦ x0)
    let σ_sq := 2 * Finset.univ.sup' Finset.univ_nonempty (fun j : Fin n ↦ ‖F_samp j xStar‖ ^ 2)
    let Γ := ∑' k : ℕ, (γ k) ^ 2
    let D_δ := Real.sqrt (4 * ((‖x0 - xStar‖ ^ 2 + 4 * σ_sq * Γ) * Real.exp (24 * L ^ 2 * Γ)) / δ)
    ∃ E_δ : Set Ω, MeasurableSet E_δ ∧ 1 - δ ≤ μ.real E_δ ∧
      (∀ ω ∈ E_δ, ∀ k : ℕ, ‖x k ω - xStar‖ ^ 2 ≤ D_δ ^ 2 / 4) ∧
      ∀ N : ℕ,
        IntegrableOn
          (fun ω ↦ ballGap X F xStar (D_δ / 2) (ergodicAvg (fun k ↦ xHat k ω) N)) E_δ μ ∧
        (μ.real E_δ)⁻¹ *
          ∫ ω in E_δ, ballGap X F xStar (D_δ / 2) (ergodicAvg (fun k ↦ xHat k ω) N) ∂μ ≤
          D_δ ^ 2 / (2 * (N + 1 : ℝ) * γ (N + 1)) +
            (1 - δ)⁻¹ *
              ((17 * L ^ 2 * D_δ ^ 2 + 2 * σ_sq) / (N + 1 : ℝ) * ∑ k ∈ Finset.range (N + 1), γ k +
                D_δ * Real.sqrt ((L ^ 2 * δ * D_δ ^ 2 / 2 + 2 * σ_sq) / (N + 1 : ℝ))) := by
  classical
  intro F x xHat σ_sq Γ D_δ
  have hcomp : IsComplete X := hclosed.isComplete; have hL_pos : 0 < L := hlip.1
  have hF_lip : IsLipschitzOn X L F := hlip.isLipschitzOn_meanOperator
  have hσ_nn : 0 ≤ σ_sq := mul_nonneg (by positivity) ((sq_nonneg _).trans
    (Finset.le_sup' (fun j : Fin n ↦ ‖F_samp j xStar‖ ^ 2) (Finset.mem_univ (0 : Fin n))))
  have hΓ_nn : 0 ≤ Γ := tsum_nonneg fun k ↦ sq_nonneg (γ k)
  have hD_nn : 0 ≤ D_δ := Real.sqrt_nonneg _
  have hD_sq_eq : D_δ ^ 2 / 4 = ((‖x0 - xStar‖ ^ 2 + 4 * σ_sq * Γ) *
      Real.exp (24 * L ^ 2 * Γ)) / δ := by
    dsimp only [D_δ]; rw [Real.sq_sqrt (by positivity)]; ring
  have hδ_D_sq_eq : δ * D_δ ^ 2 / 4 = (‖x0 - xStar‖ ^ 2 + 4 * σ_sq * Γ) *
      Real.exp (24 * L ^ 2 * Γ) := by rw [mul_div_assoc, hD_sq_eq]; field_simp [hδ0.ne']
  have hx_mem : ∀ m ω, x m ω ∈ X := fun m ω ↦
    segIter_mem hne hcomp hconv F_samp γ γ iSeq iSeq (x0 := fun _ ↦ x0) (ω := ω) hx0 m
  have hxHat_mem : ∀ m ω, xHat m ω ∈ X := fun m ω ↦
    segExtrap_mem hne hcomp hconv F_samp γ γ iSeq iSeq (fun _ ↦ x0) m ω
  have hx_adp := stronglyAdapted_ssegIter hne hcomp hconv hlip γ hi hx0
  have hxHat_adp := stronglyAdapted_ssegExtrap hne hcomp hconv hlip γ hi hx0
  have hx_L2 :=
    fun m ↦ memLp_two_ssegIter_sub (μ := μ) hne hclosed hconv hlip hγ_pos hi hx0 hxStar.mem m
  have hxHat_L2 :=
    fun m ↦ memLp_two_ssegExtrap_sub (μ := μ) hne hclosed hconv hlip hγ_pos hi hx0 hxStar.mem m
  have hgrowth :=
    sseg_dist_to_sol_growth_control hne hclosed hconv hmono hlip hxStar hγ_pos hγ_le hi hx0 hunb
  let c : ℕ → ℝ := fun k ↦ 4 * (γ k) ^ 2 * σ_sq
  let d : ℕ → ℝ := fun k ↦ 24 * (γ k) ^ 2 * L ^ 2
  have hc_sum : ∑' k, c k = 4 * σ_sq * Γ := by
    dsimp only [c, Γ]; rw [tsum_mul_right, tsum_mul_left]; ring
  have hd_sum : ∑' k, d k = 24 * L ^ 2 * Γ := by
    dsimp only [d, Γ]; rw [tsum_mul_right, tsum_mul_left]; ring
  have hcond_rs : ∀ k, μ[fun ω ↦ ‖x (k + 1) ω - xStar‖ ^ 2 | ℱ k] ≤ᵐ[μ]
      fun ω ↦ (1 + d k) * ‖x k ω - xStar‖ ^ 2 + c k := fun k ↦ by
    filter_upwards [(hgrowth k).1, (hgrowth k).2] with ω h1 h2
    simp only [Pi.zero_apply] at h2; dsimp only [c, d]; linarith
  have hx_sm_sq : ∀ k, StronglyMeasurable[ℱ k] (fun ω ↦ ‖x k ω - xStar‖ ^ 2) :=
    fun k ↦ ((hx_adp k).sub stronglyMeasurable_const).norm.pow 2
  have hx_int_sq : ∀ k, Integrable (fun ω ↦ ‖x k ω - xStar‖ ^ 2) μ :=
    fun k ↦ (hx_L2 k).integrable_norm_pow (by norm_num)
  have hx_a0 : (fun ω ↦ ‖x 0 ω - xStar‖ ^ 2) =ᵐ[μ] fun _ ↦ ‖x0 - xStar‖ ^ 2 :=
    ae_of_all _ fun ω ↦ by simp only [x, segIter_zero]
  have hc_sum_able : Summable c := (hγ_sq.mul_left 4).mul_right σ_sq
  have hd_sum_able : Summable d := (hγ_sq.mul_left 24).mul_right (L ^ 2)
  have hx_exp_bound : ∀ k, ∫ ω, ‖x k ω - xStar‖ ^ 2 ∂μ ≤ δ * D_δ ^ 2 / 4 := fun k ↦ by
    have hle := almostSureSequenceLemma_integral_le (ℱ := ℱ) hx_sm_sq hx_int_sq hx_a0
      (sq_nonneg _) (fun k ↦ by dsimp only [c]; positivity) hc_sum_able
      (fun k ↦ by dsimp only [d]; positivity) hd_sum_able hcond_rs k
    rwa [hc_sum, hd_sum, ← hδ_D_sq_eq] at hle
  obtain ⟨E_δ, hE_meas, hE_prob, hE_bound⟩ := almostSureSequenceLemma_part2_le (ℱ := ℱ)
    hx_sm_sq hx_int_sq (fun _ ↦ ae_of_all _ fun _ ↦ sq_nonneg _) hx_a0 (sq_nonneg _)
    (fun k ↦ by dsimp only [c]; positivity) hc_sum_able (fun k ↦ by dsimp only [d]; positivity)
    hd_sum_able hcond_rs hδ0
  rw [hc_sum, hd_sum, ← hD_sq_eq] at hE_bound
  refine ⟨E_δ, hE_meas, hE_prob, hE_bound, fun N ↦ ?_⟩
  let A_evt : ℕ → Set Ω := fun k ↦ {ω | ∀ j ≤ k, ‖x j ω - xStar‖ ^ 2 ≤ D_δ ^ 2 / 4}
  have hA_meas : ∀ k, MeasurableSet[ℱ k] (A_evt k) := fun k ↦ by
    rw [show A_evt k = ⋂ j ∈ Finset.range (k + 1), {ω | ‖x j ω - xStar‖ ^ 2 ≤ D_δ ^ 2 / 4} by
      ext ω; simp only [A_evt, Set.mem_iInter, Finset.mem_range, Nat.lt_succ_iff,
        Set.mem_ofPred_eq]]
    exact MeasurableSet.biInter (Finset.countable_toSet (Finset.range (k + 1))) fun j hj ↦
      (hx_sm_sq j).mono (ℱ.mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))) |>.measurable
        measurableSet_Iic
  have hA_bound : ∀ k, ∀ ω ∈ A_evt k, ‖x k ω - xStar‖ ^ 2 ≤ D_δ ^ 2 / 4 :=
    fun k ω hω ↦ hω k le_rfl
  let Y : Ω → ℝ := fun ω ↦ ballGap X F xStar (D_δ / 2) (ergodicAvg (fun k ↦ xHat k ω) N)
  have hY_int : Integrable Y μ := integrable_ballGap_ergodicAvg hconv hmono hF_lip hxStar
    (by positivity) hxHat_mem (fun k ↦ (hxHat_adp k).mono (ℱ.le (k + 1))) hxHat_L2 N
  refine ⟨hY_int.integrableOn, ?_⟩
  let Δ := fun k ω' ↦ F (x k ω') - F_samp (iSeq k ω') (x k ω')
  let ΔTilde := fun k ↦ (A_evt k).indicator (Δ k)
  let sTilde := fun k ω' ↦ inner ℝ (ΔTilde k ω') (x k ω' - xStar)
  let R_tilde := fun ω' ↦ ∑ k ∈ Finset.range (N + 1),
    γ k * (A_evt k).indicator (fun ω'' ↦ 16 * L ^ 2 * D_δ ^ 2 + 2 * ‖Δ k ω''‖ ^ 2) ω'
  let S_upper := fun ω' ↦ |∑ k ∈ Finset.range (N + 1), sTilde k ω'| +
    (D_δ / 2) * ‖∑ k ∈ Finset.range (N + 1), ΔTilde k ω'‖
  obtain ⟨hΔ_int_le, hR_int, hR_le, hΔ_sq_int⟩ := sseg_stopped_bounds hne hcomp hconv hlip
    hxStar.mem hγ_pos hx0 hunb hx_adp hx_L2 hA_meas hA_bound hx_exp_bound N
  have hΔ_L2 : ∀ k, MemLp (Δ k) 2 μ := fun k ↦ (memLp_two_iff_integrable_sq_norm
    ((hunb.integrable_mean k).sub (hunb.integrable_sample k)).aestronglyMeasurable).mpr
    (hΔ_sq_int k)
  have hFx_sm : ∀ k, StronglyMeasurable[ℱ k] (fun ω ↦ F (x k ω)) := fun k ↦
    stronglyMeasurable_comp_continuousOn hF_lip.continuousOn (hx_adp k) (hx_mem k)
  have hΔ_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (Δ k) := fun k ↦ by
    let F' : Fin n → E → E := fun i z ↦ if z ∈ X then F_samp i z else 0
    have hF'_meas : ∀ i, Measurable (F' i) := fun i ↦ (hlip.isLipschitzOn i).continuousOn
      |>.measurable_piecewise continuous_zero.continuousOn hclosed.measurableSet
    refine ((hFx_sm k).mono (ℱ.mono k.le_succ)).sub (Measurable.stronglyMeasurable fun s hs ↦ ?_)
    rw [show (fun ω ↦ F_samp (iSeq k ω) (x k ω)) ⁻¹' s =
        ⋃ i : Fin n, (iSeq k ⁻¹' {i} ∩ x k ⁻¹' (F' i ⁻¹' s)) by
      ext ω; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff,
        Set.mem_singleton_iff, exists_eq_left', F', hx_mem k ω, ↓reduceIte]]
    exact MeasurableSet.iUnion fun i ↦ (hi k (measurableSet_singleton i)).inter
      (((hx_adp k).mono (ℱ.mono k.le_succ)).measurable (hF'_meas i hs))
  have hΔ_cond : ∀ k, μ[Δ k | ℱ k] =ᵐ[μ] 0 := fun k ↦ by
    filter_upwards [condExp_sub (hunb.integrable_mean k) (hunb.integrable_sample k) (ℱ k),
      hunb.condExp_ae_eq k] with ω hs hun
    change μ[(fun ω' ↦ F (x k ω')) - (fun ω' ↦ F_samp (iSeq k ω') (x k ω')) | ℱ k] ω = 0
    rw [hs, Pi.sub_apply, condExp_of_stronglyMeasurable (ℱ.le k) (hFx_sm k)
      (hunb.integrable_mean k), hun, sub_self]
  obtain ⟨hS_int, hS_le⟩ := stopped_martingale_upper_integral_le (𝒢 := ℱ) (x := x) (Δ := Δ)
    (A_evt := A_evt) (xStar := xStar) hD_nn (fun k ↦ (hx_adp k).sub stronglyMeasurable_const)
    hA_meas hA_bound hΔ_meas hΔ_L2 hΔ_cond hΔ_int_le N
  have hdecomp := condExp_ergodic_decomp_le hE_meas hδ1 hE_prob hY_int hR_int hS_int
    (fun ω ↦ Finset.sum_nonneg fun k _ ↦ mul_nonneg (hγ_pos k).le
      (Set.indicator_nonneg (fun _ _ ↦ by positivity) ω))
    (fun ω ↦ by dsimp only [S_upper]; positivity) (hγ_pos (N + 1)) N
    (fun ω hω ↦ sseg_pointwise_gap_sum_le hne hcomp hconv hmono hlip hγ_pos hγ_le hγ_anti iSeq
      hx0 hxStar.mem hD_nn (fun k ↦ by nlinarith [hE_bound ω hω k, norm_nonneg (x k ω - xStar)])
      (fun k j _ ↦ hE_bound ω hω j)) hR_le hS_le
  have hNp1 : (0 : ℝ) < N + 1 := by positivity
  refine hdecomp.trans_eq ?_
  rw [mul_add ((N + 1 : ℝ)⁻¹), show ((N + 1 : ℝ)⁻¹) *
      (D_δ * Real.sqrt ((N + 1 : ℝ) * (L ^ 2 * δ * D_δ ^ 2 / 2 + 2 * σ_sq))) =
      D_δ * Real.sqrt ((L ^ 2 * δ * D_δ ^ 2 / 2 + 2 * σ_sq) / (N + 1 : ℝ)) by
    rw [Real.sqrt_mul hNp1.le, Real.sqrt_div (by positivity)]
    field_simp [hNp1.ne', (Real.sqrt_pos.mpr hNp1).ne']; rw [Real.sq_sqrt hNp1.le]; ring]
  dsimp only [σ_sq]; ring

end SSegHighProb

end Papers.arxiv_2608_06182
