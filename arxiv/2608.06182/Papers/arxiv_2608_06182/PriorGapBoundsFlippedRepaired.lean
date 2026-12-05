module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: TaeHo Yoon, Nicolas Loizou, "On Same-Sample
   and Independent-Sample Stochastic Extragradient for Monotone Variational Inequalities",
   arXiv:2608.06182 (v1), https://arxiv.org/abs/2608.06182v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Papers.arxiv_2608_06182.Setup

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Papers.arxiv_2608_06182.UnboundedRateHelpers

/-!
# Repaired Flipped-Measure Constant-Step Rates for Same-Sample SEG

Formalizes the repaired positive flipped-measure restricted-gap bounds for Same-Sample Stochastic
Extragradient (`S-SEG`) complementing the errata counterexamples in
`Papers.arxiv_2608_06182.PriorGapBoundsFlipped`:

1. **`sseg_flipped_measure_constant_step`**: Sharp constant-step flipped-measure restricted-gap
   bound on an arbitrary nonempty closed convex domain `X` under monotonicity, uniform sample
   `L`-Lipschitzness, conditional unbiasedness, `0 < γ_c ≤ 1 / (9 * L)`, and an arbitrary prox
   comparison region `X ∩ Metric.closedBall y D` with radius parameters `R0`, `R_star`.
2. **`sseg_flipped_measure_repaired`**: `O(1 / (L √(N + 1)))` bound centered at `y = x0` with
   step size `γ_c = 1 / (9 * L * Real.sqrt ((N : ℝ) + 1))`.

## Main declarations

- `Papers.arxiv_2608_06182.sseg_flipped_measure_constant_step`
- `Papers.arxiv_2608_06182.sseg_flipped_measure_repaired`

## Source correspondence

Anchored to `arxiv.tex` (`arXiv:2608.06182v1`):

- `\label{proposition:S-SEG-flipped-measure}` (lines 636–645): repaired positive bounds
  `Papers.arxiv_2608_06182.sseg_flipped_measure_constant_step` and
  `Papers.arxiv_2608_06182.sseg_flipped_measure_repaired`.

## Formalization Notes

See `README.md#formalization-notes` and `Papers.arxiv_2608_06182.PriorGapBoundsFlipped` for
the missing hypotheses (`y = x_0` centering or proximity bound, step-size constant, and
`‖x_0 - x_*‖` dependence) in the original statement.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Papers.arxiv_2608_06182

/-! ### Repaired Positive Flipped-Measure Constant-Step Rates -/

section FlippedMeasureRepaired

private def ssegSuccFiltration' {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) : Filtration ℕ mΩ where
  seq k := ℱ (k + 1)
  mono' _ _ h := ℱ.mono (Nat.add_le_add_right h 1)
  le' k := ℱ.le (k + 1)

private lemma stronglyAdapted_sseg_flipped {E Ω : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {n : ℕ} {X : Set E} (hne : X.Nonempty)
    (hcomp : IsComplete X) (hconv : Convex ℝ X) {F_samp : Fin n → E → E} {L : ℝ}
    (hlip : IsUniformLipschitzOn X L F_samp) (γ : ℕ → ℝ) {iSeq : ℕ → Ω → Fin n}
    (hi : ∀ k, Measurable[ℱ (k + 1)] (iSeq k)) {x0 : E} (hx0 : x0 ∈ X) :
    StronglyAdapted ℱ (segIter X hne hcomp hconv F_samp γ γ iSeq iSeq (fun _ ↦ x0)) ∧
      StronglyAdapted (ssegSuccFiltration' ℱ)
        (segExtrap X hne hcomp hconv F_samp γ γ iSeq iSeq (fun _ ↦ x0)) :=
  ⟨stronglyAdapted_segIter_of_continuousOn (ℱHat := ssegSuccFiltration' ℱ)
      (fun k ↦ ℱ.mono k.le_succ) (fun _ ↦ le_rfl) hne hcomp hconv
      (fun i ↦ (hlip.isLipschitzOn i).continuousOn) γ γ hi hi stronglyMeasurable_const
      (fun _ ↦ hx0),
    stronglyAdapted_segExtrap_of_continuousOn (ℱHat := ssegSuccFiltration' ℱ)
      (fun k ↦ ℱ.mono k.le_succ) (fun _ ↦ le_rfl) hne hcomp hconv
      (fun i ↦ (hlip.isLipschitzOn i).continuousOn) γ γ hi hi stronglyMeasurable_const
      (fun _ ↦ hx0)⟩

private lemma norm_add_sq_le_two {E : Type*} [NormedAddCommGroup E] (a b : E) :
    ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h := norm_add_le a b; nlinarith [norm_nonneg (a + b), sq_nonneg (‖a‖ - ‖b‖)]

private lemma lip_sq_le {E : Type*} [NormedAddCommGroup E] {X : Set E} {L : ℝ} {f : E → E}
    (hlip : IsLipschitzOn X L f) {a b : E} (ha : a ∈ X) (hb : b ∈ X) :
    ‖f a - f b‖ ^ 2 ≤ L ^ 2 * ‖b - a‖ ^ 2 := by
  have h := (hlip.norm_sub_le ha hb).trans_eq (by rw [norm_sub_rev a b])
  nlinarith [norm_nonneg (f a - f b), norm_nonneg (b - a)]

private lemma integral_le_add3 {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {f g1 g2 g3 : Ω → ℝ} (hf : Integrable f μ)
    (h1 : Integrable g1 μ) (h2 : Integrable g2 μ) (h3 : Integrable g3 μ)
    (hle : ∀ ω, f ω ≤ g1 ω + g2 ω + g3 ω) :
    ∫ ω, f ω ∂μ ≤ ∫ ω, g1 ω ∂μ + ∫ ω, g2 ω ∂μ + ∫ ω, g3 ω ∂μ := by
  have h12 : Integrable (fun ω ↦ g1 ω + g2 ω) μ := h1.add h2
  have h123 : Integrable (fun ω ↦ g1 ω + g2 ω + g3 ω) μ := h12.add h3
  calc ∫ ω, f ω ∂μ ≤ ∫ ω, g1 ω + g2 ω + g3 ω ∂μ := integral_mono hf h123 hle
    _ = ∫ ω, g1 ω + g2 ω ∂μ + ∫ ω, g3 ω ∂μ := integral_add h12 h3
    _ = ∫ ω, g1 ω ∂μ + ∫ ω, g2 ω ∂μ + ∫ ω, g3 ω ∂μ := by rw [integral_add h1 h2]

private lemma integral_le_add5 {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {f g1 g2 g3 g4 g5 : Ω → ℝ} (hf : Integrable f μ) (h1 : Integrable g1 μ)
    (h2 : Integrable g2 μ) (h3 : Integrable g3 μ) (h4 : Integrable g4 μ)
    (h5 : Integrable g5 μ) (hle : ∀ ω, f ω ≤ g1 ω + g2 ω + g3 ω + g4 ω + g5 ω) :
    ∫ ω, f ω ∂μ ≤ ∫ ω, g1 ω ∂μ + ∫ ω, g2 ω ∂μ + ∫ ω, g3 ω ∂μ + ∫ ω, g4 ω ∂μ +
      ∫ ω, g5 ω ∂μ := by
  have h12 : Integrable (fun ω ↦ g1 ω + g2 ω) μ := h1.add h2
  have h123 : Integrable (fun ω ↦ g1 ω + g2 ω + g3 ω) μ := h12.add h3
  have h1234 : Integrable (fun ω ↦ g1 ω + g2 ω + g3 ω + g4 ω) μ := h123.add h4
  have h12345 : Integrable (fun ω ↦ g1 ω + g2 ω + g3 ω + g4 ω + g5 ω) μ := h1234.add h5
  calc ∫ ω, f ω ∂μ ≤ ∫ ω, g1 ω + g2 ω + g3 ω + g4 ω + g5 ω ∂μ := integral_mono hf h12345 hle
    _ = ∫ ω, g1 ω + g2 ω + g3 ω + g4 ω ∂μ + ∫ ω, g5 ω ∂μ := integral_add h1234 h5
    _ = ∫ ω, g1 ω + g2 ω + g3 ω ∂μ + ∫ ω, g4 ω ∂μ + ∫ ω, g5 ω ∂μ := by
        rw [integral_add h123 h4]
    _ = ∫ ω, g1 ω + g2 ω ∂μ + ∫ ω, g3 ω ∂μ + ∫ ω, g4 ω ∂μ + ∫ ω, g5 ω ∂μ := by
        rw [integral_add h12 h3]
    _ = ∫ ω, g1 ω ∂μ + ∫ ω, g2 ω ∂μ + ∫ ω, g3 ω ∂μ + ∫ ω, g4 ω ∂μ + ∫ ω, g5 ω ∂μ := by
        rw [integral_add h1 h2]

private lemma memLp_two_sseg_iter_and_extrap_flipped {E Ω : Type*} [NormedAddCommGroup E]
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
  let x := segIter X hne hclosed.isComplete hconv F_samp γ γ iSeq iSeq (fun _ ↦ x0)
  let xHat := segExtrap X hne hclosed.isComplete hconv F_samp γ γ iSeq iSeq (fun _ ↦ x0)
  let σ_sq := 2 * Finset.univ.sup' Finset.univ_nonempty (fun j : Fin n ↦ ‖F_samp j xStar‖ ^ 2)
  obtain ⟨hx_adp, hxHat_adp⟩ :=
    stronglyAdapted_sseg_flipped hne hclosed.isComplete hconv hlip γ hi hx0
  have hproj_step : ∀ {a z : Ω → E} {m : ℕ}, (∀ ω, z ω ∈ X) → MemLp (fun ω ↦ a ω - xStar) 2 μ →
      MemLp (fun ω ↦ z ω - xStar) 2 μ →
      AEStronglyMeasurable (fun ω ↦ GameTheory.hilbertProjection X hne hclosed.isComplete hconv
        (a ω - γ m • F_samp (iSeq m ω) (z ω)) - xStar) μ →
      MemLp (fun ω ↦ GameTheory.hilbertProjection X hne hclosed.isComplete hconv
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
      have h1 := norm_hilbertProjection_sub_of_mem hne hclosed.isComplete hconv
        (a ω - γ m • F_samp (iSeq m ω) (z ω)) hxStar
      rw [show a ω - γ m • F_samp (iSeq m ω) (z ω) - xStar =
        (a ω - xStar) + (-(γ m • F_samp (iSeq m ω) (z ω))) by abel] at h1
      have htri := (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans
        (norm_add_sq_le_two (a ω - xStar) (-(γ m • F_samp (iSeq m ω) (z ω))))
      rw [norm_neg, norm_smul, Real.norm_of_nonneg (hγ_pos m).le, mul_pow] at htri
      dsimp only [σ_sq] at hsamp ⊢
      linarith [mul_le_mul_of_nonneg_left hsamp (by positivity : 0 ≤ 2 * (γ m) ^ 2)]
  have hstep_extrap : ∀ m, MemLp (fun ω ↦ x m ω - xStar) 2 μ →
      MemLp (fun ω ↦ xHat m ω - xStar) 2 μ := fun m hm ↦ by
    have heq : (fun ω ↦ xHat m ω - xStar) = fun ω ↦
        GameTheory.hilbertProjection X hne hclosed.isComplete hconv
          (x m ω - γ m • F_samp (iSeq m ω) (x m ω)) - xStar :=
      funext fun ω ↦ by dsimp only [xHat, x]; rw [segExtrap_eq]
    exact heq ▸ hproj_step (fun ω ↦ segIter_mem hne hclosed.isComplete hconv F_samp γ γ iSeq iSeq
      (x0 := fun _ ↦ x0) (ω := ω) hx0 m) hm hm
      ((((hxHat_adp m).sub stronglyMeasurable_const).mono (ℱ.le (m + 1))).aestronglyMeasurable)
  induction k with
  | zero =>
    have hx0_L2 : MemLp (fun ω ↦ x 0 ω - xStar) 2 μ :=
      (memLp_const (x0 - xStar)).ae_eq (ae_of_all _ fun ω ↦ by simp only [x, segIter_zero])
    exact ⟨hx0_L2, hstep_extrap 0 hx0_L2⟩
  | succ m ih =>
    have heq : (fun ω ↦ x (m + 1) ω - xStar) = fun ω ↦
        GameTheory.hilbertProjection X hne hclosed.isComplete hconv
          (x m ω - γ m • F_samp (iSeq m ω) (xHat m ω)) - xStar :=
      funext fun ω ↦ by dsimp only [x]; rw [segIter_succ]
    have hx_succ := heq.symm ▸ hproj_step (fun ω ↦ segExtrap_mem hne hclosed.isComplete hconv
      F_samp γ γ iSeq iSeq (fun _ ↦ x0) m ω) ih.1 ih.2 (by
      rw [← heq]; exact (((hx_adp (m + 1)).sub stronglyMeasurable_const).mono
        (ℱ.le (m + 1))).aestronglyMeasurable)
    exact ⟨hx_succ, hstep_extrap (m + 1) hx_succ⟩

private lemma memLp_two_sample_diff {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {n : ℕ} [NeZero n] {X : Set E} {F_samp : Fin n → E → E} {L : ℝ}
    (hlip : IsUniformLipschitzOn X L F_samp) {x : ℕ → Ω → E} {iSeq : ℕ → Ω → Fin n}
    (hx_mem : ∀ k ω, x k ω ∈ X) (hx_adp : StronglyAdapted ℱ x) {xStar : E} (hxStar : xStar ∈ X)
    (hx_L2 : ∀ k, MemLp (fun ω ↦ x k ω - xStar) 2 μ)
    (hunb : IsUnbiasedOracle μ ℱ (meanOperator F_samp) F_samp x iSeq)
    (hvar_sq : ∀ k, Integrable (fun ω ↦ ‖meanOperator F_samp (x k ω) -
      F_samp (iSeq k ω) (x k ω)‖ ^ 2) μ) (k : ℕ) :
    MemLp (fun ω ↦ meanOperator F_samp (x k ω) - F_samp (iSeq k ω) (x k ω)) 2 μ := by
  have hF_lip := hlip.isLipschitzOn_meanOperator
  have hg_L2 := memLp_two_sample_of_memLp_sub hF_lip hxStar (hx_mem k) (hx_L2 k)
    (hunb.integrable_sample k) (hvar_sq k)
  have hF_L2 : MemLp (fun ω ↦ meanOperator F_samp (x k ω)) 2 μ :=
    (((hx_L2 k).norm.const_mul L).add (memLp_const ‖meanOperator F_samp xStar‖)).mono'
      (((stronglyMeasurable_comp_continuousOn hF_lip.continuousOn (hx_adp k)
        (hx_mem k)).mono (ℱ.le k)).aestronglyMeasurable) (ae_of_all _ fun ω ↦ by
      have hbd : ‖meanOperator F_samp (x k ω)‖ ≤
          L * ‖x k ω - xStar‖ + ‖meanOperator F_samp xStar‖ :=
        (norm_le_norm_sub_add (meanOperator F_samp (x k ω)) (meanOperator F_samp xStar)).trans
          (add_le_add (hF_lip.norm_sub_le (hx_mem k ω) hxStar) le_rfl)
      simpa only [Pi.add_apply, Real.norm_of_nonneg
        (add_nonneg (mul_nonneg hlip.1.le (norm_nonneg _)) (norm_nonneg _))] using hbd)
  exact hF_L2.sub hg_L2

private lemma integral_sample_diff_sq_le {E Ω : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {n : ℕ} [NeZero n] {F_samp : Fin n → E → E} {L : ℝ}
    {x : ℕ → Ω → E} {iSeq : ℕ → Ω → Fin n} {xStar : E} {k : ℕ}
    (hx_sq_int : Integrable (fun ω ↦ ‖x k ω - xStar‖ ^ 2) μ)
    (hce : μ[fun ω ↦ ‖meanOperator F_samp (x k ω) - F_samp (iSeq k ω) (x k ω)‖ ^ 2 | ℱ k] ≤ᵐ[μ]
      fun ω ↦ 2 * L ^ 2 * ‖x k ω - xStar‖ ^ 2 +
        (Real.sqrt (2 * Finset.univ.sup' Finset.univ_nonempty
          (fun j : Fin n ↦ ‖F_samp j xStar‖ ^ 2))) ^ 2) :
    let σ_sq := 2 * Finset.univ.sup' Finset.univ_nonempty (fun j : Fin n ↦ ‖F_samp j xStar‖ ^ 2)
    ∫ ω, ‖meanOperator F_samp (x k ω) - F_samp (iSeq k ω) (x k ω)‖ ^ 2 ∂μ ≤
      2 * L ^ 2 * ∫ ω, ‖x k ω - xStar‖ ^ 2 ∂μ + σ_sq := by
  intro σ_sq
  have hσ_nn : 0 ≤ σ_sq := mul_nonneg (by positivity) ((sq_nonneg _).trans
    (Finset.le_sup' (fun j : Fin n ↦ ‖F_samp j xStar‖ ^ 2) (Finset.mem_univ (0 : Fin n))))
  have hint := integral_mono_ae integrable_condExp
    ((hx_sq_int.const_mul (2 * L ^ 2)).add (integrable_const σ_sq))
    (by filter_upwards [hce] with ω hω; rwa [Real.sq_sqrt hσ_nn] at hω)
  simp only [Pi.add_apply] at hint
  rwa [integral_condExp (ℱ.le k), integral_add (hx_sq_int.const_mul _) (integrable_const _),
    integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul] at hint

private lemma sseg_div_step_bound {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} {X : Set E} (hne : X.Nonempty) (hcomp : IsComplete X) (hconv : Convex ℝ X)
    {F_samp : Fin n → E → E} {L : ℝ} (hlip : IsUniformLipschitzOn X L F_samp)
    {γ_c : ℝ} (hγ_pos : 0 < γ_c) {iSeq : ℕ → Ω → Fin n} {x0 z : E} (hx0 : x0 ∈ X) (hz : z ∈ X)
    (k : ℕ) (ω : Ω) :
    let x := segIter X hne hcomp hconv F_samp (fun _ ↦ γ_c) (fun _ ↦ γ_c) iSeq iSeq (fun _ ↦ x0)
    let xHat := segExtrap X hne hcomp hconv F_samp (fun _ ↦ γ_c) (fun _ ↦ γ_c)
      iSeq iSeq (fun _ ↦ x0)
    inner ℝ (F_samp (iSeq k ω) (xHat k ω)) (xHat k ω - z) ≤
      (1 / (2 * γ_c)) * (‖x k ω - z‖ ^ 2 - ‖x (k + 1) ω - z‖ ^ 2) -
        (1 / (2 * γ_c)) * (1 - γ_c ^ 2 * L ^ 2) * ‖xHat k ω - x k ω‖ ^ 2 := by
  intro x xHat
  have hxk_mem := segIter_mem hne hcomp hconv F_samp (fun _ ↦ γ_c) (fun _ ↦ γ_c) iSeq iSeq
    (x0 := fun _ ↦ x0) (ω := ω) hx0 k
  have hxhat_mem := segExtrap_mem hne hcomp hconv F_samp (fun _ ↦ γ_c) (fun _ ↦ γ_c) iSeq iSeq
    (fun _ ↦ x0) k ω
  let g := F_samp (iSeq k ω) (x k ω); let gHat := F_samp (iSeq k ω) (xHat k ω)
  have hkey := segIter_first_key_bound hne hcomp hconv F_samp (fun _ ↦ γ_c) (fun _ ↦ γ_c)
    iSeq iSeq (fun _ ↦ x0) k ω hz
  change 0 ≤ (1 / 2 : ℝ) * (‖z - x k ω‖ ^ 2 - ‖z - x (k + 1) ω‖ ^ 2) -
    (1 / 2 : ℝ) * ‖x (k + 1) ω - xHat k ω‖ ^ 2 - (1 / 2 : ℝ) * ‖xHat k ω - x k ω‖ ^ 2 +
    inner ℝ (γ_c • g - γ_c • gHat) (x (k + 1) ω - xHat k ω) -
    γ_c * inner ℝ gHat (xHat k ω - z) at hkey
  rw [norm_sub_rev z (x k ω), norm_sub_rev z (x (k + 1) ω), ← smul_sub,
    real_inner_smul_left] at hkey
  have hglip := lip_sq_le (hlip.isLipschitzOn (iSeq k ω)) hxk_mem hxhat_mem
  have hy := mul_le_mul_of_nonneg_left
    (young_inner_le hγ_pos (g - gHat) (x (k + 1) ω - xHat k ω)) hγ_pos.le
  rw [mul_add, ← mul_assoc, ← mul_assoc, show γ_c * (γ_c / 2) = γ_c ^ 2 / 2 by ring,
    show γ_c * (1 / (2 * γ_c)) = 1 / 2 by field_simp [hγ_pos.ne']] at hy
  have hy0 : γ_c * inner ℝ (g - gHat) (x (k + 1) ω - xHat k ω) ≤
      (γ_c ^ 2 / 2) * L ^ 2 * ‖xHat k ω - x k ω‖ ^ 2 + (1 / 2 : ℝ) * ‖x (k + 1) ω - xHat k ω‖ ^ 2 :=
    by nlinarith [mul_le_mul_of_nonneg_left hglip (by positivity : 0 ≤ γ_c ^ 2 / 2)]
  have hmul := mul_le_mul_of_nonneg_left (by linarith : γ_c * inner ℝ gHat (xHat k ω - z) ≤
    (1 / 2 : ℝ) * (‖x k ω - z‖ ^ 2 - ‖x (k + 1) ω - z‖ ^ 2) -
      (1 / 2 : ℝ) * (1 - γ_c ^ 2 * L ^ 2) * ‖xHat k ω - x k ω‖ ^ 2) (inv_nonneg.mpr hγ_pos.le)
  rw [← mul_assoc, inv_mul_cancel₀ hγ_pos.ne', one_mul] at hmul
  exact hmul.trans_eq (by field_simp [hγ_pos.ne'])

private lemma sseg_pointwise_growth_step_flipped {E Ω : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ} [NeZero n]
    {X : Set E} (hne : X.Nonempty) (hcomp : IsComplete X) (hconv : Convex ℝ X)
    {F_samp : Fin n → E → E} {L : ℝ}
    (hmono : GameTheory.IsMonotoneOperatorOn X (meanOperator F_samp))
    (hlip : IsUniformLipschitzOn X L F_samp) {γ_c : ℝ} (hγ_pos : 0 < γ_c)
    (hγ_le : γ_c ≤ 1 / (9 * L))
    {iSeq : ℕ → Ω → Fin n} {x0 xStar : E} (hx0 : x0 ∈ X)
    (hxStar : IsMintyVIPSol X (meanOperator F_samp) xStar) (k : ℕ) (ω : Ω) :
    let F := meanOperator F_samp
    let x := segIter X hne hcomp hconv F_samp (fun _ ↦ γ_c) (fun _ ↦ γ_c) iSeq iSeq (fun _ ↦ x0)
    let Δ := F (x k ω) - F_samp (iSeq k ω) (x k ω)
    ‖x (k + 1) ω - xStar‖ ^ 2 ≤
      (1 + 16 * γ_c ^ 2 * L ^ 2) * ‖x k ω - xStar‖ ^ 2 + 4 * γ_c ^ 2 * ‖Δ‖ ^ 2 +
        2 * γ_c * inner ℝ (x k ω - xStar) Δ := by
  intro F x Δ
  let xHat := segExtrap X hne hcomp hconv F_samp (fun _ ↦ γ_c) (fun _ ↦ γ_c) iSeq iSeq (fun _ ↦ x0)
  let g := F_samp (iSeq k ω) (x k ω); let gHat := F_samp (iSeq k ω) (xHat k ω)
  have hL_pos : 0 < L := hlip.1
  have hxk_mem := segIter_mem hne hcomp hconv F_samp (fun _ ↦ γ_c) (fun _ ↦ γ_c) iSeq iSeq
    (x0 := fun _ ↦ x0) (ω := ω) hx0 k
  have hxhat_mem := segExtrap_mem hne hcomp hconv F_samp (fun _ ↦ γ_c) (fun _ ↦ γ_c) iSeq iSeq
    (fun _ ↦ x0) k ω
  have hdiv2 : 2 * γ_c * inner ℝ gHat (xHat k ω - xStar) ≤
      (‖x k ω - xStar‖ ^ 2 - ‖x (k + 1) ω - xStar‖ ^ 2) -
        (1 - γ_c ^ 2 * L ^ 2) * ‖xHat k ω - x k ω‖ ^ 2 := by
    have h := mul_le_mul_of_nonneg_left (sseg_div_step_bound hne hcomp hconv hlip hγ_pos
      (iSeq := iSeq) hx0 hxStar.mem k ω) (by positivity : 0 ≤ 2 * γ_c)
    dsimp only [x, xHat, gHat] at h ⊢; exact h.trans_eq (by field_simp [hγ_pos.ne'])
  have hglip := lip_sq_le (hlip.isLipschitzOn (iSeq k ω)) hxk_mem hxhat_mem
  have hFlipsq : ‖F (xHat k ω) - F (x k ω)‖ ^ 2 ≤ L ^ 2 * ‖xHat k ω - x k ω‖ ^ 2 := by
    dsimp only [F, x, xHat]
    exact (lip_sq_le hlip.isLipschitzOn_meanOperator hxhat_mem hxk_mem).trans_eq
      (by rw [norm_sub_rev])
  have h2y_lip : ∀ a : E, ‖a‖ ^ 2 ≤ L ^ 2 * ‖xHat k ω - x k ω‖ ^ 2 →
      2 * γ_c * inner ℝ a (xHat k ω - xStar) ≤ (1 / 4 : ℝ) * ‖xHat k ω - x k ω‖ ^ 2 +
        4 * γ_c ^ 2 * L ^ 2 * (2 * ‖x k ω - xStar‖ ^ 2 + 2 * ‖xHat k ω - x k ω‖ ^ 2) :=
    fun a ha ↦ by
      have hy := mul_le_mul_of_nonneg_left (young_inner_le
        (by positivity : 0 < 1 / (4 * γ_c * L ^ 2)) a (xHat k ω - xStar))
        (by positivity : 0 ≤ 2 * γ_c)
      rw [mul_add, ← mul_assoc, ← mul_assoc,
        show (2 * γ_c) * (1 / (4 * γ_c * L ^ 2) / 2) = 1 / (4 * L ^ 2) by
          field_simp [hγ_pos.ne', hL_pos.ne'],
        show (2 * γ_c) * (1 / (2 * (1 / (4 * γ_c * L ^ 2)))) = 4 * γ_c ^ 2 * L ^ 2 by
          field_simp [hγ_pos.ne', hL_pos.ne']] at hy
      have h3 : (1 / (4 * L ^ 2)) * ‖a‖ ^ 2 ≤ (1 / 4 : ℝ) * ‖xHat k ω - x k ω‖ ^ 2 :=
        (mul_le_mul_of_nonneg_left ha (by positivity)).trans_eq (by field_simp [hL_pos.ne'])
      have hxhat_sq : ‖xHat k ω - xStar‖ ^ 2 ≤
          2 * ‖x k ω - xStar‖ ^ 2 + 2 * ‖xHat k ω - x k ω‖ ^ 2 := by
        simpa [add_comm (x k ω - xStar), sub_add_sub_cancel] using
          norm_add_sq_le_two (x k ω - xStar) (xHat k ω - x k ω)
      linarith [mul_le_mul_of_nonneg_left hxhat_sq (by positivity : 0 ≤ 4 * γ_c ^ 2 * L ^ 2)]
  have hy1 := h2y_lip (g - gHat) hglip; have hy2 := h2y_lip (F (xHat k ω) - F (x k ω)) hFlipsq
  have hy3 : 2 * γ_c * inner ℝ Δ (xHat k ω - x k ω) ≤
      4 * γ_c ^ 2 * ‖Δ‖ ^ 2 + (1 / 4 : ℝ) * ‖xHat k ω - x k ω‖ ^ 2 := by
    have hy := mul_le_mul_of_nonneg_left
      (young_inner_le (by positivity : 0 < 4 * γ_c) Δ (xHat k ω - x k ω))
      (by positivity : 0 ≤ 2 * γ_c)
    rwa [mul_add, ← mul_assoc, ← mul_assoc, show (2 * γ_c) * ((4 * γ_c) / 2) = 4 * γ_c ^ 2 by ring,
      show (2 * γ_c) * (1 / (2 * (4 * γ_c))) = 1 / 4 by field_simp [hγ_pos.ne']] at hy
  have h1 : inner ℝ gHat (xHat k ω - xStar) = inner ℝ (F (xHat k ω)) (xHat k ω - xStar) -
      inner ℝ (g - gHat) (xHat k ω - xStar) -
      inner ℝ (F (xHat k ω) - F (x k ω)) (xHat k ω - xStar) -
      inner ℝ Δ (xHat k ω - x k ω) - inner ℝ (x k ω - xStar) Δ := by
    have hg_eq : inner ℝ gHat (xHat k ω - xStar) = inner ℝ (F (xHat k ω) - (g - gHat) -
        (F (xHat k ω) - F (x k ω)) - Δ) (xHat k ω - xStar) := by
      congr 1; dsimp only [g, gHat, Δ]; abel
    have hΔ_id : inner ℝ Δ (xHat k ω - xStar) =
        inner ℝ Δ (xHat k ω - x k ω) + inner ℝ (x k ω - xStar) Δ := by
      rw [show xHat k ω - xStar = (xHat k ω - x k ω) + (x k ω - xStar) by abel,
        inner_add_right, real_inner_comm (x k ω - xStar) Δ]
    rw [hg_eq, inner_sub_left, inner_sub_left, inner_sub_left, hΔ_id]; ring
  have hm_nn := inner_nonneg_of_isMintyVIPSol hconv hmono
    hlip.isLipschitzOn_meanOperator.continuousOn hxStar hxhat_mem
  have h1' : γ_c * L ≤ 1 / 9 := (le_div_iff₀ hL_pos).mp (hγ_le.trans_eq (by ring))
  have hdrop : 0 ≤ (1 / 4 - 17 * γ_c ^ 2 * L ^ 2) * ‖xHat k ω - x k ω‖ ^ 2 :=
    mul_nonneg (by nlinarith [mul_nonneg hγ_pos.le hL_pos.le]) (sq_nonneg _)
  rw [h1] at hdiv2; linarith [mul_nonneg (by positivity : 0 ≤ 2 * γ_c) hm_nn]

private lemma integral_inner_sub_sample_mean_eq_zero {E Ω : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {n : ℕ} [NeZero n] {X : Set E} {F_samp : Fin n → E → E} {L : ℝ}
    (hlip : IsUniformLipschitzOn X L F_samp)
    {x : ℕ → Ω → E} {iSeq : ℕ → Ω → Fin n} (hx_mem : ∀ k ω, x k ω ∈ X)
    (hx_adp : StronglyAdapted ℱ x) {xStar : E} (hxStar : xStar ∈ X)
    (hx_L2 : ∀ k, MemLp (fun ω ↦ x k ω - xStar) 2 μ)
    (hunb : IsUnbiasedOracle μ ℱ (meanOperator F_samp) F_samp x iSeq)
    (hvar_sq : ∀ k, Integrable (fun ω ↦ ‖meanOperator F_samp (x k ω) -
      F_samp (iSeq k ω) (x k ω)‖ ^ 2) μ) (u : E) (k : ℕ) :
    ∫ ω, inner ℝ (x k ω - u)
      (meanOperator F_samp (x k ω) - F_samp (iSeq k ω) (x k ω)) ∂μ = 0 := by
  let F := meanOperator F_samp
  have hxu_L2 : MemLp (fun ω ↦ x k ω - u) 2 μ := by
    rw [show (fun ω ↦ x k ω - u) = fun ω ↦ (x k ω - xStar) + (xStar - u) by ext ω; abel]
    exact (hx_L2 k).add (memLp_const (xStar - u))
  have hΔ_L2 := memLp_two_sample_diff hlip hx_mem hx_adp hxStar hx_L2 hunb hvar_sq k
  have hFx_sm := stronglyMeasurable_comp_continuousOn hlip.isLipschitzOn_meanOperator.continuousOn
    (hx_adp k) (hx_mem k)
  have hΔ_ce : μ[fun ω ↦ F (x k ω) - F_samp (iSeq k ω) (x k ω) | ℱ k] =ᵐ[μ] 0 := by
    filter_upwards [condExp_sub (hunb.integrable_mean k) (hunb.integrable_sample k) (ℱ k),
      hunb.condExp_ae_eq k] with ω hs hun
    change μ[(fun ω' ↦ F (x k ω')) - (fun ω' ↦ F_samp (iSeq k ω') (x k ω')) | ℱ k] ω = 0
    rw [hs, Pi.sub_apply, condExp_of_stronglyMeasurable (ℱ.le k) hFx_sm (hunb.integrable_mean k),
      hun, sub_self]
  have hin_int := integrable_inner_of_integrable_norm_sq hxu_L2.aestronglyMeasurable
    hΔ_L2.aestronglyMeasurable (hxu_L2.integrable_norm_pow (by norm_num))
    (hΔ_L2.integrable_norm_pow (by norm_num))
  have hpull := condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ)
    ((hx_adp k).sub stronglyMeasurable_const) hin_int (hΔ_L2.integrable one_le_two)
  rw [← integral_condExp (ℱ.le k)]; refine integral_eq_zero_of_ae ?_
  filter_upwards [hpull, hΔ_ce] with ω hp h0
  have hp' : μ[fun ω' ↦ inner ℝ (x k ω' - u)
      (F (x k ω') - F_samp (iSeq k ω') (x k ω')) | ℱ k] ω =
      inner ℝ (x k ω - u) (μ[fun ω' ↦ F (x k ω') - F_samp (iSeq k ω') (x k ω') | ℱ k] ω) := hp
  have h0' : μ[fun ω' ↦ F (x k ω') - F_samp (iSeq k ω') (x k ω') | ℱ k] ω = 0 := h0
  change μ[fun ω' ↦ inner ℝ (x k ω' - u)
    (F (x k ω') - F_samp (iSeq k ω') (x k ω')) | ℱ k] ω = 0
  rw [hp', h0', inner_zero_right]

private lemma sseg_second_moment_bound {E Ω : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {n : ℕ} [NeZero n] {X : Set E} (hne : X.Nonempty)
    (hclosed : IsClosed X) (hconv : Convex ℝ X) {F_samp : Fin n → E → E} {L : ℝ}
    (hmono : GameTheory.IsMonotoneOperatorOn X (meanOperator F_samp))
    (hlip : IsUniformLipschitzOn X L F_samp) {xStar : E}
    (hxStar : IsMintyVIPSol X (meanOperator F_samp) xStar) {γ_c : ℝ} (hγ_pos : 0 < γ_c)
    (hγ_le : γ_c ≤ 1 / (9 * L)) {iSeq : ℕ → Ω → Fin n} {x0 : E} (hx0 : x0 ∈ X)
    (hunb : IsUnbiasedOracle μ ℱ (meanOperator F_samp) F_samp (segIter X hne hclosed.isComplete
      hconv F_samp (fun _ ↦ γ_c) (fun _ ↦ γ_c) iSeq iSeq (fun _ ↦ x0)) iSeq)
    (hx_mem : ∀ k ω, segIter X hne hclosed.isComplete hconv F_samp (fun _ ↦ γ_c) (fun _ ↦ γ_c)
      iSeq iSeq (fun _ ↦ x0) k ω ∈ X)
    (hx_adp : StronglyAdapted ℱ (segIter X hne hclosed.isComplete hconv F_samp (fun _ ↦ γ_c)
      (fun _ ↦ γ_c) iSeq iSeq (fun _ ↦ x0)))
    (hx_L2 : ∀ k, MemLp (fun ω ↦ segIter X hne hclosed.isComplete hconv F_samp (fun _ ↦ γ_c)
      (fun _ ↦ γ_c) iSeq iSeq (fun _ ↦ x0) k ω - xStar) 2 μ)
    (hvar : HasGeneralizedVarianceBound μ ℱ (meanOperator F_samp) F_samp (segIter X hne
      hclosed.isComplete hconv F_samp (fun _ ↦ γ_c) (fun _ ↦ γ_c) iSeq iSeq (fun _ ↦ x0)) iSeq
      xStar (2 * L ^ 2) (Real.sqrt (2 * Finset.univ.sup' Finset.univ_nonempty
        (fun i : Fin n ↦ ‖F_samp i xStar‖ ^ 2)))) (N : ℕ) :
    let x := segIter X hne hclosed.isComplete hconv F_samp (fun _ ↦ γ_c) (fun _ ↦ γ_c)
      iSeq iSeq (fun _ ↦ x0)
    let σ_sq := 2 * Finset.univ.sup' Finset.univ_nonempty (fun j : Fin n ↦ ‖F_samp j xStar‖ ^ 2)
    let M2 := (‖x0 - xStar‖ ^ 2 + 4 * ((N : ℝ) + 1) * γ_c ^ 2 * σ_sq) *
      Real.exp (24 * ((N : ℝ) + 1) * γ_c ^ 2 * L ^ 2)
    ∀ k ≤ N + 1, ∫ ω, ‖x k ω - xStar‖ ^ 2 ∂μ ≤ M2 := by
  intro x σ_sq M2; let F := meanOperator F_samp
  have hσ_nn : 0 ≤ σ_sq := mul_nonneg (by positivity) ((sq_nonneg _).trans
    (Finset.le_sup' (fun j : Fin n ↦ ‖F_samp j xStar‖ ^ 2) (Finset.mem_univ (0 : Fin n))))
  let r : ℝ := 24 * γ_c ^ 2 * L ^ 2; let c : ℝ := 4 * γ_c ^ 2 * σ_sq
  have hr_nn : 0 ≤ r := by positivity
  have hc_nn : 0 ≤ c := by positivity
  have hstep : ∀ k, ∫ ω, ‖x (k + 1) ω - xStar‖ ^ 2 ∂μ ≤
      (1 + r) * ∫ ω, ‖x k ω - xStar‖ ^ 2 ∂μ + c := fun k ↦ by
    have hx_sq_int := (hx_L2 k).integrable_norm_pow (by norm_num)
    have hΔ_int_bd := integral_sample_diff_sq_le hx_sq_int (hvar.condExp_le k)
    have hint_in0 := integral_inner_sub_sample_mean_eq_zero hlip hx_mem hx_adp hxStar.mem hx_L2
      hunb hvar.integrable_sq xStar k
    have hΔ_L2 := memLp_two_sample_diff hlip hx_mem hx_adp hxStar.mem hx_L2 hunb
      hvar.integrable_sq k
    have hin_int := integrable_inner_of_integrable_norm_sq (hx_L2 k).aestronglyMeasurable
      hΔ_L2.aestronglyMeasurable hx_sq_int (hΔ_L2.integrable_norm_pow (by norm_num))
    have hint_mono := integral_le_add3 ((hx_L2 (k + 1)).integrable_norm_pow (by norm_num))
      (hx_sq_int.const_mul (1 + 16 * γ_c ^ 2 * L ^ 2)) ((hvar.integrable_sq k).const_mul _)
      (hin_int.const_mul (2 * γ_c)) (sseg_pointwise_growth_step_flipped hne hclosed.isComplete
        hconv hmono hlip hγ_pos hγ_le hx0 hxStar k)
    rw [integral_const_mul, integral_const_mul, integral_const_mul, hint_in0, mul_zero,
      add_zero] at hint_mono
    have hcomb : 4 * γ_c ^ 2 * ∫ ω, ‖F (x k ω) - F_samp (iSeq k ω) (x k ω)‖ ^ 2 ∂μ ≤
        8 * γ_c ^ 2 * L ^ 2 * ∫ ω, ‖x k ω - xStar‖ ^ 2 ∂μ + c :=
      (mul_le_mul_of_nonneg_left hΔ_int_bd (by positivity : 0 ≤ 4 * γ_c ^ 2)).trans_eq
        (by dsimp only [c]; ring)
    have h1r : (1 + r) * ∫ ω, ‖x k ω - xStar‖ ^ 2 ∂μ + c =
        (1 + 16 * γ_c ^ 2 * L ^ 2) * ∫ ω, ‖x k ω - xStar‖ ^ 2 ∂μ +
          (8 * γ_c ^ 2 * L ^ 2 * ∫ ω, ‖x k ω - xStar‖ ^ 2 ∂μ + c) := by dsimp only [r]; ring
    linarith
  have hrec : ∀ k : ℕ,
      ∫ ω, ‖x k ω - xStar‖ ^ 2 ∂μ ≤ (‖x0 - xStar‖ ^ 2 + (k : ℝ) * c) * (1 + r) ^ k := fun k ↦ by
    induction k with
    | zero => simp [x, segIter_zero, integral_const]
    | succ m ih =>
      have hc1 : c ≤ c * (1 + r) ^ (m + 1) :=
        le_mul_of_one_le_right hc_nn (one_le_pow₀ (by linarith))
      have hmul := mul_le_mul_of_nonneg_left ih (by linarith : 0 ≤ 1 + r)
      have hs := hstep m
      rw [show (1 + r) * ((‖x0 - xStar‖ ^ 2 + (m : ℝ) * c) * (1 + r) ^ m) =
          (‖x0 - xStar‖ ^ 2 + (m : ℝ) * c) * (1 + r) ^ (m + 1) by rw [pow_succ']; ring] at hmul
      push_cast; linarith
  intro k hk
  have hk_r : (k : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast hk
  have hpow2 : (1 + r) ^ (N + 1) ≤ Real.exp ((N + 1 : ℕ) * r) :=
    (pow_le_pow_left₀ (by linarith) (add_comm 1 r ▸ Real.add_one_le_exp r) (N + 1)).trans_eq
      (Real.exp_nat_mul r (N + 1)).symm
  have hmul_le := mul_le_mul (by gcongr : ‖x0 - xStar‖ ^ 2 + (k : ℝ) * c ≤
      ‖x0 - xStar‖ ^ 2 + ((N : ℝ) + 1) * c)
    ((pow_le_pow_right₀ (by linarith : 1 ≤ 1 + r) hk).trans hpow2) (by positivity) (by positivity)
  refine (hrec k).trans (hmul_le.trans_eq ?_); dsimp only [M2, r, c]; push_cast; ring_nf

private lemma sseg_pointwise_flipped_step {E Ω : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} [NeZero n] {X : Set E} (hne : X.Nonempty)
    (hcomp : IsComplete X) (hconv : Convex ℝ X) {F_samp : Fin n → E → E} {L : ℝ}
    (hmono : GameTheory.IsMonotoneOperatorOn X (meanOperator F_samp))
    (hlip : IsUniformLipschitzOn X L F_samp) {γ_c : ℝ} (hγ_pos : 0 < γ_c)
    (hγ_le : γ_c ≤ 1 / (9 * L))
    {iSeq : ℕ → Ω → Fin n} {x0 xStar u : E} (hx0 : x0 ∈ X) (hu : u ∈ X) (k : ℕ) (ω : Ω) :
    let F := meanOperator F_samp
    let x := segIter X hne hcomp hconv F_samp (fun _ ↦ γ_c) (fun _ ↦ γ_c) iSeq iSeq (fun _ ↦ x0)
    let xHat := segExtrap X hne hcomp hconv F_samp (fun _ ↦ γ_c) (fun _ ↦ γ_c)
      iSeq iSeq (fun _ ↦ x0)
    let Δ := F (x k ω) - F_samp (iSeq k ω) (x k ω)
    inner ℝ (F u) (xHat k ω - u) ≤
      (1 / (2 * γ_c)) * (‖x k ω - u‖ ^ 2 - ‖x (k + 1) ω - u‖ ^ 2) +
        16 * γ_c * L ^ 2 * ‖x k ω - xStar‖ ^ 2 + 16 * γ_c * L ^ 2 * ‖u - xStar‖ ^ 2 +
        2 * γ_c * ‖Δ‖ ^ 2 + inner ℝ (x k ω - u) Δ := by
  intro F x xHat Δ; have hL_pos : 0 < L := hlip.1
  have hxk_mem := segIter_mem hne hcomp hconv F_samp (fun _ ↦ γ_c) (fun _ ↦ γ_c) iSeq iSeq
    (x0 := fun _ ↦ x0) (ω := ω) hx0 k
  have hxhat_mem := segExtrap_mem hne hcomp hconv F_samp (fun _ ↦ γ_c) (fun _ ↦ γ_c) iSeq iSeq
    (fun _ ↦ x0) k ω
  let g := F_samp (iSeq k ω) (x k ω); let gHat := F_samp (iSeq k ω) (xHat k ω)
  let b := (F (xHat k ω) - F (x k ω)) + (g - gHat)
  have hdiv := sseg_div_step_bound hne hcomp hconv hlip hγ_pos (iSeq := iSeq) hx0 hu k ω
  have hb_sq : ‖b‖ ^ 2 ≤ 4 * L ^ 2 * ‖xHat k ω - x k ω‖ ^ 2 := by
    have hF_sq : ‖F (xHat k ω) - F (x k ω)‖ ^ 2 ≤ L ^ 2 * ‖xHat k ω - x k ω‖ ^ 2 := by
      dsimp only [F, x, xHat]
      exact (lip_sq_le hlip.isLipschitzOn_meanOperator hxhat_mem hxk_mem).trans_eq
        (by rw [norm_sub_rev])
    have hg_sq := lip_sq_le (hlip.isLipschitzOn (iSeq k ω)) hxk_mem hxhat_mem
    linarith [norm_add_sq_le_two (F (xHat k ω) - F (x k ω)) (g - gHat)]
  have hxhat_u_sq : ‖xHat k ω - u‖ ^ 2 ≤
      2 * ‖xHat k ω - x k ω‖ ^ 2 + 4 * ‖x k ω - xStar‖ ^ 2 + 4 * ‖u - xStar‖ ^ 2 := by
    have h1 : ‖xHat k ω - u‖ ^ 2 ≤ 2 * ‖xHat k ω - x k ω‖ ^ 2 + 2 * ‖x k ω - u‖ ^ 2 := by
      simpa [sub_add_sub_cancel] using norm_add_sq_le_two (xHat k ω - x k ω) (x k ω - u)
    have h2 : ‖x k ω - u‖ ^ 2 ≤ 2 * ‖x k ω - xStar‖ ^ 2 + 2 * ‖u - xStar‖ ^ 2 := by
      have h := norm_add_sq_le_two (x k ω - xStar) (xStar - u)
      rwa [sub_add_sub_cancel, norm_sub_rev xStar u] at h
    linarith
  have hy_b : inner ℝ b (xHat k ω - u) ≤ (1 / (4 * γ_c)) * ‖xHat k ω - x k ω‖ ^ 2 +
      4 * γ_c * L ^ 2 * (2 * ‖xHat k ω - x k ω‖ ^ 2 + 4 * ‖x k ω - xStar‖ ^ 2 +
        4 * ‖u - xStar‖ ^ 2) := by
    have hy := young_inner_le (by positivity : 0 < 1 / (8 * γ_c * L ^ 2)) b (xHat k ω - u)
    rw [show (1 / (8 * γ_c * L ^ 2)) / 2 = 1 / (16 * γ_c * L ^ 2) by ring,
      show 1 / (2 * (1 / (8 * γ_c * L ^ 2))) = 4 * γ_c * L ^ 2 by
        field_simp [hγ_pos.ne', hL_pos.ne']; norm_num] at hy
    have hm1 : (1 / (16 * γ_c * L ^ 2)) * ‖b‖ ^ 2 ≤ (1 / (4 * γ_c)) * ‖xHat k ω - x k ω‖ ^ 2 :=
      (mul_le_mul_of_nonneg_left hb_sq (by positivity)).trans_eq
        (by field_simp [hγ_pos.ne', hL_pos.ne']; norm_num)
    linarith [mul_le_mul_of_nonneg_left hxhat_u_sq (by positivity : 0 ≤ 4 * γ_c * L ^ 2)]
  have hy_Δ : inner ℝ Δ (xHat k ω - x k ω) ≤
      2 * γ_c * ‖Δ‖ ^ 2 + (1 / (8 * γ_c)) * ‖xHat k ω - x k ω‖ ^ 2 := by
    have hy := young_inner_le (by positivity : 0 < 4 * γ_c) Δ (xHat k ω - x k ω)
    rwa [show (4 * γ_c) / 2 = 2 * γ_c by ring, show 1 / (2 * (4 * γ_c)) = 1 / (8 * γ_c) by ring]
      at hy
  have hF_split : inner ℝ (F (xHat k ω)) (xHat k ω - u) =
      inner ℝ gHat (xHat k ω - u) + inner ℝ b (xHat k ω - u) +
        inner ℝ Δ (xHat k ω - x k ω) + inner ℝ (x k ω - u) Δ := by
    have hid1 : F (xHat k ω) = gHat + b + Δ := by dsimp only [b, Δ, g, gHat]; abel
    have hid2 : inner ℝ Δ (xHat k ω - u) =
        inner ℝ Δ (xHat k ω - x k ω) + inner ℝ (x k ω - u) Δ := by
      rw [show xHat k ω - u = (xHat k ω - x k ω) + (x k ω - u) by abel, inner_add_right,
        real_inner_comm (x k ω - u) Δ]
    rw [hid1, inner_add_left, inner_add_left, hid2]; ring
  have h1 : γ_c * L ≤ 1 / 9 := (le_div_iff₀ hL_pos).mp (hγ_le.trans_eq (by ring))
  have hdrop : 0 ≤ (1 / (8 * γ_c)) * (1 - 68 * γ_c ^ 2 * L ^ 2) * ‖xHat k ω - x k ω‖ ^ 2 :=
    mul_nonneg (mul_nonneg (by positivity) (by nlinarith [mul_nonneg hγ_pos.le hL_pos.le]))
      (sq_nonneg _)
  have hident : -(1 / (2 * γ_c)) * (1 - γ_c ^ 2 * L ^ 2) * ‖xHat k ω - x k ω‖ ^ 2 +
      ((1 / (4 * γ_c)) * ‖xHat k ω - x k ω‖ ^ 2 + 4 * γ_c * L ^ 2 * (2 * ‖xHat k ω - x k ω‖ ^ 2 +
        4 * ‖x k ω - xStar‖ ^ 2 + 4 * ‖u - xStar‖ ^ 2)) +
      (2 * γ_c * ‖Δ‖ ^ 2 + (1 / (8 * γ_c)) * ‖xHat k ω - x k ω‖ ^ 2) =
      -(1 / (8 * γ_c)) * (1 - 68 * γ_c ^ 2 * L ^ 2) * ‖xHat k ω - x k ω‖ ^ 2 +
        16 * γ_c * L ^ 2 * ‖x k ω - xStar‖ ^ 2 +
        16 * γ_c * L ^ 2 * ‖u - xStar‖ ^ 2 + 2 * γ_c * ‖Δ‖ ^ 2 := by field_simp [hγ_pos.ne']; ring
  have hm := GameTheory.isMonotoneOperatorOn_iff.mp hmono (xHat k ω) hxhat_mem u hu
  rw [inner_sub_left] at hm; linarith

/-- Repaired constant-step flipped-measure restricted-gap bound for `S-SEG` on an arbitrary
closed convex nonempty domain `X` under monotonicity, uniform sample `L`-Lipschitzness,
conditional unbiasedness, and `0 < γ_c ≤ 1 / (9 * L)`. -/
theorem sseg_flipped_measure_constant_step {E Ω : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {n : ℕ} [NeZero n]
    {X : Set E} (hne : X.Nonempty) (hclosed : IsClosed X) (hconv : Convex ℝ X)
    {F_samp : Fin n → E → E} {L : ℝ}
    (hmono : GameTheory.IsMonotoneOperatorOn X (meanOperator F_samp))
    (hlip : IsUniformLipschitzOn X L F_samp)
    {xStar : E} (hxStar : IsMintyVIPSol X (meanOperator F_samp) xStar)
    {γ_c : ℝ} (hγ_pos : 0 < γ_c) (hγ_le : γ_c ≤ 1 / (9 * L))
    {iSeq : ℕ → Ω → Fin n} (hi : ∀ k, Measurable[ℱ (k + 1)] (iSeq k))
    {x0 : E} (hx0 : x0 ∈ X)
    (hunb : IsUnbiasedOracle μ ℱ (meanOperator F_samp) F_samp
      (segIter X hne hclosed.isComplete hconv F_samp (fun _ ↦ γ_c) (fun _ ↦ γ_c)
        iSeq iSeq (fun _ ↦ x0)) iSeq)
    {y : E} {D R0 R_star : ℝ}
    (hxZ_ne : (X ∩ Metric.closedBall y D).Nonempty)
    (hR0 : ∀ u ∈ X ∩ Metric.closedBall y D, ‖u - x0‖ ≤ R0)
    (hRs : ∀ u ∈ X ∩ Metric.closedBall y D, ‖u - xStar‖ ≤ R_star)
    (N : ℕ) :
    let F := meanOperator F_samp
    let xHat := segExtrap X hne hclosed.isComplete hconv F_samp (fun _ ↦ γ_c) (fun _ ↦ γ_c)
      iSeq iSeq (fun _ ↦ x0)
    let σ_sq := 2 * Finset.univ.sup' Finset.univ_nonempty (fun j : Fin n ↦ ‖F_samp j xStar‖ ^ 2)
    let M2 := (‖x0 - xStar‖ ^ 2 + 4 * ((N : ℝ) + 1) * γ_c ^ 2 * σ_sq) *
      Real.exp (24 * ((N : ℝ) + 1) * γ_c ^ 2 * L ^ 2)
    sSup ((fun u ↦ ∫ ω, inner ℝ (F u) (ergodicAvg (fun k ↦ xHat k ω) N - u) ∂μ) ''
        (X ∩ Metric.closedBall y D)) ≤
      R0 ^ 2 / (2 * γ_c * ((N : ℝ) + 1)) +
        γ_c * (20 * L ^ 2 * M2 + 16 * L ^ 2 * R_star ^ 2 + 2 * σ_sq) := by
  intro F xHat σ_sq M2
  let x := segIter X hne hclosed.isComplete hconv F_samp (fun _ ↦ γ_c) (fun _ ↦ γ_c)
    iSeq iSeq (fun _ ↦ x0)
  have hx_mem : ∀ k ω, x k ω ∈ X := fun k ω ↦
    segIter_mem hne hclosed.isComplete hconv F_samp (fun _ ↦ γ_c) (fun _ ↦ γ_c) iSeq iSeq
      (x0 := fun _ ↦ x0) (ω := ω) hx0 k
  have hx_adp := (stronglyAdapted_sseg_flipped hne hclosed.isComplete hconv hlip
    (fun _ ↦ γ_c) hi hx0).1
  have hx_and_hat_L2 := fun k ↦ memLp_two_sseg_iter_and_extrap_flipped (μ := μ) hne hclosed hconv
    hlip (fun _ ↦ hγ_pos) hi hx0 hxStar.mem k
  have hx_L2 : ∀ k, MemLp (fun ω ↦ x k ω - xStar) 2 μ := fun k ↦ (hx_and_hat_L2 k).1
  have hxHat_L2 : ∀ k, MemLp (fun ω ↦ xHat k ω - xStar) 2 μ := fun k ↦ (hx_and_hat_L2 k).2
  have hvar := uniformLipschitzOn_implies_generalizedVarianceBound hxStar.mem hx_mem hx_adp
    (fun k ↦ ((hx_L2 k).add (memLp_const xStar)).ae_eq
      (ae_of_all _ fun ω ↦ by dsimp only [x]; simp)) hlip hunb
  have hm2 := sseg_second_moment_bound hne hclosed hconv hmono hlip hxStar hγ_pos hγ_le hx0
    hunb hx_mem hx_adp hx_L2 hvar N
  have hσ_nn : 0 ≤ σ_sq := mul_nonneg (by positivity) ((sq_nonneg _).trans
    (Finset.le_sup' (fun j : Fin n ↦ ‖F_samp j xStar‖ ^ 2) (Finset.mem_univ (0 : Fin n))))
  have hR0_nn : 0 ≤ R0 := by obtain ⟨u0, hu0⟩ := hxZ_ne; exact (norm_nonneg _).trans (hR0 u0 hu0)
  have hRs_nn : 0 ≤ R_star := by
    obtain ⟨u0, hu0⟩ := hxZ_ne; exact (norm_nonneg _).trans (hRs u0 hu0)
  refine csSup_le (hxZ_ne.image _) ?_; rintro _ ⟨u, hu, rfl⟩; dsimp only
  have hu_star : ‖u - xStar‖ ^ 2 ≤ R_star ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hRs u hu) 2
  have hxHat_u_L2 : ∀ k, MemLp (fun ω ↦ xHat k ω - u) 2 μ := fun k ↦ by
    rw [show (fun ω ↦ xHat k ω - u) = fun ω ↦ (xHat k ω - xStar) + (xStar - u) by ext ω; abel]
    exact (hxHat_L2 k).add (memLp_const (xStar - u))
  have hx_u_L2 : ∀ k, MemLp (fun ω ↦ x k ω - u) 2 μ := fun k ↦ by
    rw [show (fun ω ↦ x k ω - u) = fun ω ↦ (x k ω - xStar) + (xStar - u) by ext ω; abel]
    exact (hx_L2 k).add (memLp_const (xStar - u))
  have hin_hat_int : ∀ k, Integrable (fun ω ↦ inner ℝ (F u) (xHat k ω - u)) μ := fun k ↦
    (innerSL ℝ (F u)).integrable_comp ((hxHat_u_L2 k).integrable one_le_two)
  have heq_avg : (fun ω ↦ inner ℝ (F u) (ergodicAvg (fun k ↦ xHat k ω) N - u)) =
      fun ω ↦ ((N + 1 : ℝ)⁻¹) * ∑ k ∈ Finset.range (N + 1), inner ℝ (F u) (xHat k ω - u) := by
    ext ω; have hpos : (0 : ℝ) < N + 1 := by positivity
    have hsub : ergodicAvg (fun k ↦ xHat k ω) N - u =
        ((N + 1 : ℝ)⁻¹) • ∑ k ∈ Finset.range (N + 1), (xHat k ω - u) := by
      symm
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, smul_sub,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, Nat.cast_add, Nat.cast_one,
        inv_mul_cancel₀ hpos.ne', one_smul, ergodicAvg_def]
    rw [hsub, real_inner_smul_right, inner_sum]
  rw [heq_avg, integral_const_mul, integral_finsetSum _ fun k _ ↦ hin_hat_int k]
  have hstep_int : ∀ k ∈ Finset.range (N + 1),
      ∫ ω, inner ℝ (F u) (xHat k ω - u) ∂μ ≤
        (1 / (2 * γ_c)) * (∫ ω, ‖x k ω - u‖ ^ 2 ∂μ - ∫ ω, ‖x (k + 1) ω - u‖ ^ 2 ∂μ) +
          γ_c * (20 * L ^ 2 * M2 + 16 * L ^ 2 * R_star ^ 2 + 2 * σ_sq) := fun k hk ↦ by
    have hx_sq_int := (hx_L2 k).integrable_norm_pow (by norm_num)
    have hxu_sq_int := (hx_u_L2 k).integrable_norm_pow (by norm_num)
    have hxu_next_sq_int := (hx_u_L2 (k + 1)).integrable_norm_pow (by norm_num)
    have hdiff_int : Integrable (fun ω ↦ ‖x k ω - u‖ ^ 2 - ‖x (k + 1) ω - u‖ ^ 2) μ :=
      hxu_sq_int.sub hxu_next_sq_int
    have hΔ_L2 := memLp_two_sample_diff hlip hx_mem hx_adp hxStar.mem hx_L2 hunb
      hvar.integrable_sq k
    have hin_Δ_int := integrable_inner_of_integrable_norm_sq (hx_u_L2 k).aestronglyMeasurable
      hΔ_L2.aestronglyMeasurable hxu_sq_int (hΔ_L2.integrable_norm_pow (by norm_num))
    have hin_Δ_0 := integral_inner_sub_sample_mean_eq_zero hlip hx_mem hx_adp hxStar.mem hx_L2
      hunb hvar.integrable_sq u k
    have hΔ_int_bd := integral_sample_diff_sq_le hx_sq_int (hvar.condExp_le k)
    have hm_rhs := integral_le_add5 (hin_hat_int k) (hdiff_int.const_mul (1 / (2 * γ_c)))
      (hx_sq_int.const_mul (16 * γ_c * L ^ 2))
      (integrable_const (16 * γ_c * L ^ 2 * ‖u - xStar‖ ^ 2))
      ((hvar.integrable_sq k).const_mul (2 * γ_c)) hin_Δ_int
      (sseg_pointwise_flipped_step hne hclosed.isComplete hconv hmono hlip hγ_pos hγ_le
        (iSeq := iSeq) (xStar := xStar) hx0 hu.1 k)
    rw [integral_const_mul, integral_sub hxu_sq_int hxu_next_sq_int, integral_const_mul,
      integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul, hin_Δ_0,
      add_zero] at hm_rhs
    have hx_m2 := hm2 k (Nat.le_of_lt (Finset.mem_range.mp hk))
    have hΔ_bd' : 2 * γ_c * ∫ ω, ‖meanOperator F_samp (x k ω) - F_samp (iSeq k ω) (x k ω)‖ ^ 2 ∂μ ≤
        4 * γ_c * L ^ 2 * ∫ ω, ‖x k ω - xStar‖ ^ 2 ∂μ + 2 * γ_c * σ_sq :=
      (mul_le_mul_of_nonneg_left hΔ_int_bd (by positivity : 0 ≤ 2 * γ_c)).trans_eq (by ring)
    have h2 := mul_le_mul_of_nonneg_left hx_m2 (by positivity : 0 ≤ 20 * γ_c * L ^ 2)
    have h3 := mul_le_mul_of_nonneg_left hu_star (by positivity : 0 ≤ 16 * γ_c * L ^ 2)
    linarith [show γ_c * (20 * L ^ 2 * M2 + 16 * L ^ 2 * R_star ^ 2 + 2 * σ_sq) =
        20 * γ_c * L ^ 2 * M2 + 16 * γ_c * L ^ 2 * R_star ^ 2 + 2 * γ_c * σ_sq by ring,
      show 16 * γ_c * L ^ 2 * ∫ ω, ‖x k ω - xStar‖ ^ 2 ∂μ +
          4 * γ_c * L ^ 2 * ∫ ω, ‖x k ω - xStar‖ ^ 2 ∂μ =
        20 * γ_c * L ^ 2 * ∫ ω, ‖x k ω - xStar‖ ^ 2 ∂μ by ring]
  have hsum := Finset.sum_le_sum hstep_int
  rw [Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_range_sub' (fun k ↦ ∫ ω, ‖x k ω - u‖ ^ 2 ∂μ) (N + 1),
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hsum
  have hx0_u_sq : ∫ ω, ‖x 0 ω - u‖ ^ 2 ∂μ ≤ R0 ^ 2 := by
    simp only [x, segIter_zero, integral_const, probReal_univ, smul_eq_mul, one_mul]
    rw [norm_sub_rev x0 u]; exact pow_le_pow_left₀ (norm_nonneg _) (hR0 u hu) 2
  have hxN1_nn : 0 ≤ ∫ ω, ‖x (N + 1) ω - u‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have htele : (1 / (2 * γ_c)) * (∫ ω, ‖x 0 ω - u‖ ^ 2 ∂μ - ∫ ω, ‖x (N + 1) ω - u‖ ^ 2 ∂μ) ≤
      R0 ^ 2 / (2 * γ_c) :=
    (mul_le_mul_of_nonneg_left
      (by linarith : ∫ ω, ‖x 0 ω - u‖ ^ 2 ∂μ - ∫ ω, ‖x (N + 1) ω - u‖ ^ 2 ∂μ ≤ R0 ^ 2)
      (by positivity)).trans_eq (by ring)
  have hnp1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  calc ((N + 1 : ℝ)⁻¹) * ∑ k ∈ Finset.range (N + 1), ∫ ω, inner ℝ (F u) (xHat k ω - u) ∂μ
      ≤ ((N + 1 : ℝ)⁻¹) * (R0 ^ 2 / (2 * γ_c) + ((N : ℝ) + 1) *
          (γ_c * (20 * L ^ 2 * M2 + 16 * L ^ 2 * R_star ^ 2 + 2 * σ_sq))) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = R0 ^ 2 / (2 * γ_c * ((N : ℝ) + 1)) +
          γ_c * (20 * L ^ 2 * M2 + 16 * L ^ 2 * R_star ^ 2 + 2 * σ_sq) := by
        field_simp [hnp1.ne', hγ_pos.ne']

/-- Repaired `O(1 / (L √(N + 1)))` flipped-measure restricted-gap bound for `S-SEG` centered at
`y = x0` with constant step size `γ_c = 1 / (9 * L * Real.sqrt ((N : ℝ) + 1))`. -/
theorem sseg_flipped_measure_repaired {E Ω : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {n : ℕ} [NeZero n]
    {X : Set E} (hne : X.Nonempty) (hclosed : IsClosed X) (hconv : Convex ℝ X)
    {F_samp : Fin n → E → E} {L : ℝ}
    (hmono : GameTheory.IsMonotoneOperatorOn X (meanOperator F_samp))
    (hlip : IsUniformLipschitzOn X L F_samp)
    {xStar : E} (hxStar : IsMintyVIPSol X (meanOperator F_samp) xStar)
    {iSeq : ℕ → Ω → Fin n} (hi : ∀ k, Measurable[ℱ (k + 1)] (iSeq k))
    {x0 : E} (hx0 : x0 ∈ X) {D : ℝ} (hD : 0 ≤ D) (N : ℕ)
    (hunb : IsUnbiasedOracle μ ℱ (meanOperator F_samp) F_samp
      (segIter X hne hclosed.isComplete hconv F_samp
        (fun _ ↦ 1 / (9 * L * Real.sqrt ((N : ℝ) + 1)))
        (fun _ ↦ 1 / (9 * L * Real.sqrt ((N : ℝ) + 1))) iSeq iSeq (fun _ ↦ x0)) iSeq) :
    let F := meanOperator F_samp
    let γ_c : ℝ := 1 / (9 * L * Real.sqrt ((N : ℝ) + 1))
    let xHat := segExtrap X hne hclosed.isComplete hconv F_samp (fun _ ↦ γ_c) (fun _ ↦ γ_c)
      iSeq iSeq (fun _ ↦ x0)
    let σ_sq := 2 * Finset.univ.sup' Finset.univ_nonempty (fun j : Fin n ↦ ‖F_samp j xStar‖ ^ 2)
    sSup ((fun u ↦ ∫ ω, inner ℝ (F u) (ergodicAvg (fun k ↦ xHat k ω) N - u) ∂μ) ''
        (X ∩ Metric.closedBall x0 D)) ≤
      (1 / (Real.sqrt ((N : ℝ) + 1) * L)) *
        ((9 / 2) * L ^ 2 * D ^ 2 +
          (20 * L ^ 2 * (Real.exp (8 / 27) * (‖x0 - xStar‖ ^ 2 + 4 * σ_sq / (81 * L ^ 2))) +
            16 * L ^ 2 * (D + ‖x0 - xStar‖) ^ 2 + 2 * σ_sq) / 9) := by
  intro F γ_c xHat σ_sq; have hL_pos : 0 < L := hlip.1
  have hsqrt_ge1 : 1 ≤ Real.sqrt ((N : ℝ) + 1) :=
    Real.one_le_sqrt.mpr (by linarith [Nat.cast_nonneg (α := ℝ) N])
  have hγ_pos : 0 < γ_c := by dsimp only [γ_c]; positivity
  have hγ_le : γ_c ≤ 1 / (9 * L) := by
    dsimp only [γ_c]
    exact one_div_le_one_div_of_le (by positivity)
      (le_mul_of_one_le_right (by positivity) hsqrt_ge1)
  have hxZ_ne : (X ∩ Metric.closedBall x0 D).Nonempty := ⟨x0, hx0, Metric.mem_closedBall_self hD⟩
  have hR0 : ∀ u ∈ X ∩ Metric.closedBall x0 D, ‖u - x0‖ ≤ D := fun u hu ↦ by
    simpa only [Metric.mem_closedBall, dist_eq_norm] using hu.2
  have hRs : ∀ u ∈ X ∩ Metric.closedBall x0 D, ‖u - xStar‖ ≤ D + ‖x0 - xStar‖ := fun u hu ↦
    (norm_sub_le_norm_sub_add_norm_sub u x0 xStar).trans (add_le_add (hR0 u hu) le_rfl)
  have hmain := sseg_flipped_measure_constant_step hne hclosed hconv hmono hlip hxStar hγ_pos hγ_le
    hi hx0 hunb hxZ_ne hR0 hRs N
  have hrt_sq : Real.sqrt ((N : ℝ) + 1) ^ 2 = (N : ℝ) + 1 := Real.sq_sqrt (by positivity)
  have hγ_sq : ((N : ℝ) + 1) * γ_c ^ 2 = 1 / (81 * L ^ 2) := by
    dsimp only [γ_c]; rw [div_pow, one_pow, mul_pow, mul_pow, hrt_sq]; field_simp [hL_pos.ne']; ring
  have hexp_arg : 24 * ((N : ℝ) + 1) * γ_c ^ 2 * L ^ 2 = 8 / 27 := by
    rw [show 24 * ((N : ℝ) + 1) * γ_c ^ 2 * L ^ 2 = 24 * (((N : ℝ) + 1) * γ_c ^ 2) * L ^ 2 by ring,
      hγ_sq]; field_simp [hL_pos.ne']; norm_num
  have hsig_arg : 4 * ((N : ℝ) + 1) * γ_c ^ 2 * σ_sq = 4 * σ_sq / (81 * L ^ 2) := by
    rw [show 4 * ((N : ℝ) + 1) * γ_c ^ 2 * σ_sq = 4 * (((N : ℝ) + 1) * γ_c ^ 2) * σ_sq by ring,
      hγ_sq]; ring
  have hlead : D ^ 2 / (2 * γ_c * ((N : ℝ) + 1)) =
      (1 / (Real.sqrt ((N : ℝ) + 1) * L)) * ((9 / 2) * L ^ 2 * D ^ 2) := by
    have hrt_pos : 0 < Real.sqrt ((N : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    dsimp only [γ_c]; field_simp [hL_pos.ne', hrt_pos.ne']; rw [hrt_sq]
  refine hmain.trans_eq ?_
  rw [hexp_arg, hsig_arg, hlead, mul_comm (‖x0 - xStar‖ ^ 2 + 4 * σ_sq / (81 * L ^ 2))]
  dsimp only [γ_c]; ring

end FlippedMeasureRepaired

end Papers.arxiv_2608_06182
