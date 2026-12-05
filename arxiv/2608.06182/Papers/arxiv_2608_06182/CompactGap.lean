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

import Papers.arxiv_2608_06182.SequenceLemma

/-!
# Expected Restricted-Gap Rates for Same-Sample SEG on Compact Domains

This module formalizes the expected restricted-gap convergence rate for Same-Sample Stochastic
Extragradient (`S-SEG`) on a nonempty compact convex domain `X` in a real Hilbert space `E`,
together with its constant-step and diminishing-step specializations:

1. **`sseg_gap_compact`**: General nonincreasing step-size bound `O((N + 1)⁻¹)` + step-sum +
   `O((N + 1)⁻¹/²)` for `∫ ω, restrictedGap X X F (ergodicAvg (fun k ↦ xHat k ω) N) ∂μ` under
   mean monotonicity, uniform sample `L`-Lipschitzness, and conditional unbiasedness.
2. **`sseg_gap_compact_constant_step`**: `O((N + 1)⁻¹/²)` rate for constant step sizes
   `γ k = 1 / (L * Real.sqrt (N + 1 : ℝ))` when `1 ≤ N`.
3. **`sseg_gap_compact_diminishing_step`**: Explicit `O((N + 1)⁻¹/²)` rate for diminishing step
   sizes `γ k = 1 / (L * Real.sqrt (k + 2 : ℝ))`.

## Main declarations

- `Papers.arxiv_2608_06182.sseg_gap_compact`: general compact-domain expected gap rate for
  `S-SEG` with deterministic nonincreasing step sizes `γ k ∈ (0, 1 / (Real.sqrt 2 * L)]`.
- `Papers.arxiv_2608_06182.sseg_gap_compact_constant_step`: specialization to constant step size
  `1 / (L * Real.sqrt (N + 1 : ℝ))` for `1 ≤ N`.
- `Papers.arxiv_2608_06182.sseg_gap_compact_diminishing_step`: specialization to diminishing step
  size `1 / (L * Real.sqrt (k + 2 : ℝ))`.

## Source correspondence

Anchored to `arxiv.tex` (`arXiv:2608.06182v1`):

- `\label{proposition:S-SEG-gap-compact}` (lines 600–609, proof lines 797–869):
  `Papers.arxiv_2608_06182.sseg_gap_compact`.
- `\label{corollary:S-SEG-compact-constant-step}` (lines 618–624):
  `Papers.arxiv_2608_06182.sseg_gap_compact_constant_step`.
- `\label{corollary:S-SEG-compact-diminishing-step}` (lines 626–632):
  `Papers.arxiv_2608_06182.sseg_gap_compact_diminishing_step`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Papers.arxiv_2608_06182

/-! ### Measurability, Continuity, and Integrability Helpers -/

section Helpers

private def compactSuccFiltration {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) : Filtration ℕ mΩ where
  seq k := ℱ (k + 1)
  mono' _ _ h := ℱ.mono (Nat.add_le_add_right h 1)
  le' k := ℱ.le (k + 1)

private lemma stronglyAdapted_ssegIter
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {n : ℕ}
    {X : Set E} (hne : X.Nonempty) (hcomp : IsComplete X) (hconv : Convex ℝ X)
    {F_samp : Fin n → E → E} {L : ℝ} (hlip : IsUniformLipschitzOn X L F_samp)
    (γ : ℕ → ℝ) {iSeq : ℕ → Ω → Fin n} (hi : ∀ k, Measurable[ℱ (k + 1)] (iSeq k))
    {x0 : E} (hx0 : x0 ∈ X) :
    StronglyAdapted ℱ (segIter X hne hcomp hconv F_samp γ γ iSeq iSeq (fun _ ↦ x0)) :=
  stronglyAdapted_segIter_of_continuousOn (ℱHat := compactSuccFiltration ℱ)
    (fun k ↦ ℱ.mono k.le_succ) (fun _ ↦ le_rfl) hne hcomp hconv
    (fun i ↦ (hlip.isLipschitzOn i).continuousOn) γ γ hi hi stronglyMeasurable_const
    (fun _ ↦ hx0)

private lemma stronglyMeasurable_ssegExtrap
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {n : ℕ}
    {X : Set E} (hne : X.Nonempty) (hcomp : IsComplete X) (hconv : Convex ℝ X)
    {F_samp : Fin n → E → E} {L : ℝ} (hlip : IsUniformLipschitzOn X L F_samp)
    (γ : ℕ → ℝ) {iSeq : ℕ → Ω → Fin n} (hi : ∀ k, Measurable[ℱ (k + 1)] (iSeq k))
    {x0 : E} (hx0 : x0 ∈ X) (k : ℕ) :
    StronglyMeasurable[ℱ (k + 1)]
      (segExtrap X hne hcomp hconv F_samp γ γ iSeq iSeq (fun _ ↦ x0) k) :=
  stronglyAdapted_segExtrap_of_continuousOn (ℱHat := compactSuccFiltration ℱ)
    (fun k ↦ ℱ.mono k.le_succ) (fun _ ↦ le_rfl) hne hcomp hconv
    (fun i ↦ (hlip.isLipschitzOn i).continuousOn) γ γ hi hi stronglyMeasurable_const
    (fun _ ↦ hx0) k

private lemma stronglyMeasurable_comp_continuousOn_X
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {Ω : Type*} {m : MeasurableSpace Ω}
    {X : Set E} {F : E → E} (hcont : ContinuousOn F X)
    {g : Ω → E} (hg_meas : StronglyMeasurable[m] g) (hg_mem : ∀ ω, g ω ∈ X) :
    StronglyMeasurable[m] (fun ω ↦ F (g ω)) := by
  let g' : Ω → ↥X := fun ω ↦ ⟨g ω, hg_mem ω⟩
  have hg'_meas : Measurable[m] g' := hg_meas.measurable.subtype_mk
  exact ((continuousOn_iff_continuous_domRestrict.mp hcont).measurable.comp
    hg'_meas).stronglyMeasurable

private lemma stronglyMeasurable_ssegSampleEval
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {Ω : Type*} {m : MeasurableSpace Ω} {n : ℕ}
    {X : Set E} (hclosed : IsClosed X) {F_samp : Fin n → E → E} {L : ℝ}
    (hlip : IsUniformLipschitzOn X L F_samp) {i : Ω → Fin n} (hi : Measurable[m] i)
    {g : Ω → E} (hg_meas : StronglyMeasurable[m] g) (hg_mem : ∀ ω, g ω ∈ X) :
    StronglyMeasurable[m] (fun ω ↦ F_samp (i ω) (g ω)) := by
  classical
  let F' : Fin n → E → E := fun j z ↦ if z ∈ X then F_samp j z else 0
  have hF'_meas : ∀ j, Measurable (F' j) := fun j ↦
    (hlip.isLipschitzOn j).continuousOn.measurable_piecewise continuous_zero.continuousOn
      hclosed.measurableSet
  have heq : (fun ω ↦ F_samp (i ω) (g ω)) = fun ω ↦ F' (i ω) (g ω) := by
    ext ω
    simp [F', hg_mem ω]
  rw [heq]
  have hm : Measurable[m] (fun ω ↦ F' (i ω) (g ω)) := fun s hs ↦ by
    have hpre : (fun ω ↦ F' (i ω) (g ω)) ⁻¹' s =
        ⋃ j : Fin n, (i ⁻¹' {j} ∩ g ⁻¹' (F' j ⁻¹' s)) := by
      ext ω
      simp
    rw [hpre]
    exact MeasurableSet.iUnion fun j ↦ (hi (measurableSet_singleton j)).inter
      (hg_meas.measurable (hF'_meas j hs))
  exact hm.stronglyMeasurable

private lemma continuous_and_bounded_restrictedGap_of_compact
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Set E} (hne : X.Nonempty) (hX : IsCompact X) {F : E → E} {L : ℝ}
    (hF_lip : IsLipschitzOn X L F) {x0 : E} (hx0 : x0 ∈ X) :
    Continuous (restrictedGap X X F) ∧
      ∀ x ∈ X, ‖restrictedGap X X F x‖ ≤
        (L * Metric.diam X + ‖F x0‖) * Metric.diam X := by
  let D : ℝ := Metric.diam X
  let M : ℝ := L * D + ‖F x0‖
  have hD_nn : 0 ≤ D := Metric.diam_nonneg
  have hL_pos : 0 < L := hF_lip.pos
  have hM_nn : 0 ≤ M := by positivity
  have hdiam_le : ∀ a ∈ X, ∀ b ∈ X, ‖a - b‖ ≤ D := fun a ha b hb ↦ by
    simpa only [dist_eq_norm] using Metric.dist_le_diam_of_mem hX.isBounded ha hb
  have hF_bound : ∀ u ∈ X, ‖F u‖ ≤ M := fun u hu ↦ by
    have h1 := norm_le_norm_sub_add (F u) (F x0)
    have h2 := hF_lip.norm_sub_le hu hx0
    have h3 : L * ‖u - x0‖ ≤ L * D := mul_le_mul_of_nonneg_left (hdiam_le u hu x0 hx0) hL_pos.le
    dsimp only [M]
    linarith
  have hbdd : ∀ y : E, BddAbove ((fun u ↦ inner ℝ (F u) (y - u)) '' (X ∩ X)) := fun y ↦
    bddAbove_gapImage_of_isCompact (by simpa only [Set.inter_self] using hX)
      (by simpa only [Set.inter_self] using hF_lip.continuousOn) y
  have hne' : (X ∩ X).Nonempty := by simpa only [Set.inter_self] using hne
  have hdist : ∀ x y : E, dist (restrictedGap X X F x) (restrictedGap X X F y) ≤ M * dist x y := by
    have hstep : ∀ a b : E,
        restrictedGap X X F a - restrictedGap X X F b ≤ M * dist a b := by
      intro a b
      rw [sub_le_iff_le_add', restrictedGap_def]
      refine csSup_le (hne'.image _) ?_
      rintro _ ⟨u, hu, rfl⟩
      dsimp only
      have huX : u ∈ X := hu.1
      have hsplit : inner ℝ (F u) (a - u) =
          inner ℝ (F u) (b - u) + inner ℝ (F u) (a - b) := by
        rw [← inner_add_right, show (b - u) + (a - b) = a - u by abel]
      have h1 : inner ℝ (F u) (b - u) ≤ restrictedGap X X F b :=
        inner_le_restrictedGap hu (hbdd b)
      have h2 : inner ℝ (F u) (a - b) ≤ M * dist a b := by
        calc inner ℝ (F u) (a - b)
            ≤ ‖F u‖ * ‖a - b‖ := real_inner_le_norm _ _
          _ ≤ M * ‖a - b‖ := mul_le_mul_of_nonneg_right (hF_bound u huX) (norm_nonneg _)
          _ = M * dist a b := by rw [dist_eq_norm]
      linarith
    intro x y
    rw [Real.dist_eq, abs_le]
    refine ⟨?_, hstep x y⟩
    have hyx := hstep y x
    rw [dist_comm] at hyx
    linarith
  let K : NNReal := ⟨M, hM_nn⟩
  have hcont : Continuous (restrictedGap X X F) :=
    (LipschitzWith.of_dist_le_mul (K := K) hdist).continuous
  refine ⟨hcont, fun x hx ↦ ?_⟩
  have hnonneg : 0 ≤ restrictedGap X X F x :=
    restrictedGap_nonneg ⟨hx, hx⟩ (hbdd x)
  have hle : restrictedGap X X F x ≤ M * D := by
    rw [restrictedGap_def]
    refine csSup_le (hne'.image _) ?_
    rintro _ ⟨u, hu, rfl⟩
    dsimp only
    calc inner ℝ (F u) (x - u)
        ≤ ‖F u‖ * ‖x - u‖ := real_inner_le_norm _ _
      _ ≤ M * D := mul_le_mul (hF_bound u hu.1) (hdiam_le x hx u hu.1) (norm_nonneg _) hM_nn
  rw [Real.norm_of_nonneg hnonneg]
  exact hle

private lemma integrable_restrictedGap_ergodicAvg
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {n : ℕ}
    {X : Set E} (hne : X.Nonempty) (hX : IsCompact X) (hconv : Convex ℝ X)
    {F : E → E} {F_samp : Fin n → E → E} {L : ℝ}
    (hF_lip : IsLipschitzOn X L F) (hlip : IsUniformLipschitzOn X L F_samp)
    (γ : ℕ → ℝ) {iSeq : ℕ → Ω → Fin n} (hi : ∀ k, Measurable[ℱ (k + 1)] (iSeq k))
    {x0 : E} (hx0 : x0 ∈ X) (N : ℕ) :
    let xHat := segExtrap X hne hX.isComplete hconv F_samp γ γ iSeq iSeq (fun _ ↦ x0)
    Integrable (fun ω ↦ restrictedGap X X F (ergodicAvg (fun k ↦ xHat k ω) N)) μ := by
  intro xHat
  obtain ⟨hcont, hbdd⟩ := continuous_and_bounded_restrictedGap_of_compact hne hX hF_lip hx0
  have hxHat_meas : ∀ k, StronglyMeasurable (xHat k) := fun k ↦
    (stronglyMeasurable_ssegExtrap hne hX.isComplete hconv hlip γ hi hx0 k).mono (ℱ.le (k + 1))
  have havg_meas : StronglyMeasurable (fun ω ↦ ergodicAvg (fun k ↦ xHat k ω) N) := by
    have heq : (fun ω ↦ ergodicAvg (fun k ↦ xHat k ω) N) =
        fun ω ↦ ((N + 1 : ℝ)⁻¹) • ∑ k ∈ Finset.range (N + 1), xHat k ω := by
      ext ω
      exact ergodicAvg_def (fun k ↦ xHat k ω) N
    rw [heq]
    exact (Finset.stronglyMeasurable_fun_sum (Finset.range (N + 1)) fun k _ ↦
      hxHat_meas k).const_smul _
  have hcomp_meas :
      AEStronglyMeasurable (fun ω ↦ restrictedGap X X F (ergodicAvg (fun k ↦ xHat k ω) N)) μ :=
    (hcont.comp_stronglyMeasurable havg_meas).aestronglyMeasurable
  refine Integrable.of_bound hcomp_meas ((L * Metric.diam X + ‖F x0‖) * Metric.diam X)
    (ae_of_all _ fun ω ↦ ?_)
  have hmem : ergodicAvg (fun k ↦ xHat k ω) N ∈ X :=
    ergodicAvg_mem_convex hconv fun k _ ↦
      segExtrap_mem hne hX.isComplete hconv F_samp γ γ iSeq iSeq (fun _ ↦ x0) k ω
  exact hbdd _ hmem

end Helpers

/-! ### Deterministic One-Step and Summed Gap Estimates for S-SEG -/

section DeterministicGap

private lemma young_inner_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {c : ℝ} (hc : 0 < c) (a b : E) :
    inner ℝ a b ≤ (c / 2) * ‖a‖ ^ 2 + (1 / (2 * c)) * ‖b‖ ^ 2 := by
  have hin : inner ℝ a b ≤ ‖a‖ * ‖b‖ := real_inner_le_norm a b
  have hsq : 0 ≤ (c * ‖a‖ - ‖b‖) ^ 2 := sq_nonneg _
  have hmul : 2 * c * inner ℝ a b ≤ c ^ 2 * ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
    have h1 : 2 * c * inner ℝ a b ≤ 2 * c * (‖a‖ * ‖b‖) :=
      mul_le_mul_of_nonneg_left hin (by positivity)
    linarith
  have h2c : 0 < 2 * c := by positivity
  calc inner ℝ a b
      = (2 * c * inner ℝ a b) / (2 * c) := by field_simp [h2c.ne']
    _ ≤ (c ^ 2 * ‖a‖ ^ 2 + ‖b‖ ^ 2) / (2 * c) :=
        div_le_div_of_nonneg_right hmul h2c.le
    _ = (c / 2) * ‖a‖ ^ 2 + (1 / (2 * c)) * ‖b‖ ^ 2 := by
        field_simp [hc.ne']

private lemma sseg_step_algebra
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {xk xhat xnext u gx ghat fx fxhat fu : E} {γk γnext D L : ℝ}
    (hγk_pos : 0 < γk) (hγnext_pos : 0 < γnext) (hγ_anti : γnext ≤ γk)
    (hL_pos : 0 < L) (hγk_le : γk ≤ 1 / (Real.sqrt 2 * L))
    (hkey :
      0 ≤ (1 / 2 : ℝ) * (‖u - xk‖ ^ 2 - ‖u - xnext‖ ^ 2) -
          (1 / 2 : ℝ) * ‖xnext - xhat‖ ^ 2 -
          (1 / 2 : ℝ) * ‖xhat - xk‖ ^ 2 +
          inner ℝ (γk • gx - γk • ghat) (xnext - xhat) -
          γk * inner ℝ ghat (xhat - u))
    (hlip_s : ‖gx - ghat‖ ≤ L * ‖xhat - xk‖)
    (hlip_F : ‖fxhat - fx‖ ≤ L * ‖xhat - xk‖)
    (hmono : inner ℝ fu (xhat - u) ≤ inner ℝ fxhat (xhat - u))
    (hd_succ : ‖u - xnext‖ ≤ D) (hd_hat : ‖xhat - u‖ ≤ D) :
    inner ℝ fu (xhat - u) ≤
      ((1 / (2 * γk)) * ‖u - xk‖ ^ 2 - (1 / (2 * γnext)) * ‖u - xnext‖ ^ 2) +
        (1 / 2) * (1 / γnext - 1 / γk) * D ^ 2 +
        8 * γk * L ^ 2 * D ^ 2 +
        2 * γk * ‖fx - gx‖ ^ 2 +
        inner ℝ (fx - gx) (xk - u) := by
  let invγ : ℝ := γk⁻¹
  have h12 : 1 / (2 * γk) = (1 / 2 : ℝ) * invγ := by dsimp [invγ]; ring
  have h14 : 1 / (4 * γk) = (1 / 4 : ℝ) * invγ := by dsimp [invγ]; ring
  have h18 : 1 / (8 * γk) = (1 / 8 : ℝ) * invγ := by dsimp [invγ]; ring
  have h116 : 1 / (16 * γk) = (1 / 16 : ℝ) * invγ := by dsimp [invγ]; ring
  rw [← smul_sub, real_inner_smul_left] at hkey
  have hdiv :
      inner ℝ ghat (xhat - u) ≤
        ((1 / 2 : ℝ) * invγ) * (‖u - xk‖ ^ 2 - ‖u - xnext‖ ^ 2) -
          ((1 / 2 : ℝ) * invγ) * ‖xnext - xhat‖ ^ 2 -
          ((1 / 2 : ℝ) * invγ) * ‖xhat - xk‖ ^ 2 +
          inner ℝ (gx - ghat) (xnext - xhat) := by
    have hmul :
        γk * inner ℝ ghat (xhat - u) ≤
          (1 / 2 : ℝ) * (‖u - xk‖ ^ 2 - ‖u - xnext‖ ^ 2) -
            (1 / 2 : ℝ) * ‖xnext - xhat‖ ^ 2 -
            (1 / 2 : ℝ) * ‖xhat - xk‖ ^ 2 +
            γk * inner ℝ (gx - ghat) (xnext - xhat) := by linarith only [hkey]
    have hdiv' := div_le_div_of_nonneg_right hmul hγk_pos.le
    calc inner ℝ ghat (xhat - u)
        = (γk * inner ℝ ghat (xhat - u)) / γk := by field_simp [hγk_pos.ne']
      _ ≤ _ := hdiv'
      _ = ((1 / 2 : ℝ) * invγ) * (‖u - xk‖ ^ 2 - ‖u - xnext‖ ^ 2) -
            ((1 / 2 : ℝ) * invγ) * ‖xnext - xhat‖ ^ 2 -
            ((1 / 2 : ℝ) * invγ) * ‖xhat - xk‖ ^ 2 +
            inner ℝ (gx - ghat) (xnext - xhat) := by
          dsimp [invγ]
          field_simp [hγk_pos.ne']
  have hyoung1 :
      inner ℝ (gx - ghat) (xnext - xhat) ≤
        (γk * L ^ 2 / 2) * ‖xhat - xk‖ ^ 2 +
          ((1 / 2 : ℝ) * invγ) * ‖xnext - xhat‖ ^ 2 := by
    have hy := young_inner_le hγk_pos (gx - ghat) (xnext - xhat)
    have hsq : ‖gx - ghat‖ ^ 2 ≤ L ^ 2 * ‖xhat - xk‖ ^ 2 := by
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hlip_s 2
    have hmul :
        (γk / 2) * ‖gx - ghat‖ ^ 2 ≤ (γk * L ^ 2 / 2) * ‖xhat - xk‖ ^ 2 := by
      calc (γk / 2) * ‖gx - ghat‖ ^ 2
          ≤ (γk / 2) * (L ^ 2 * ‖xhat - xk‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = (γk * L ^ 2 / 2) * ‖xhat - xk‖ ^ 2 := by ring
    rw [h12] at hy
    exact hy.trans (add_le_add hmul le_rfl)
  have hdist_tel :
      ((1 / 2 : ℝ) * invγ) * (‖u - xk‖ ^ 2 - ‖u - xnext‖ ^ 2) ≤
        ((1 / (2 * γk)) * ‖u - xk‖ ^ 2 - (1 / (2 * γnext)) * ‖u - xnext‖ ^ 2) +
          (1 / 2) * (1 / γnext - 1 / γk) * D ^ 2 := by
    have hinv_le : 0 ≤ 1 / γnext - 1 / γk :=
      sub_nonneg.mpr (one_div_le_one_div_of_le hγnext_pos hγ_anti)
    have hnorm_sq_le : ‖u - xnext‖ ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hd_succ 2
    have heq :
        ((1 / 2 : ℝ) * invγ) * (‖u - xk‖ ^ 2 - ‖u - xnext‖ ^ 2) =
          ((1 / (2 * γk)) * ‖u - xk‖ ^ 2 - (1 / (2 * γnext)) * ‖u - xnext‖ ^ 2) +
            (1 / 2) * (1 / γnext - 1 / γk) * ‖u - xnext‖ ^ 2 := by
      dsimp [invγ]
      field_simp [hγk_pos.ne', hγnext_pos.ne']
      ring
    rw [heq]
    have hmul :
        (1 / 2 : ℝ) * (1 / γnext - 1 / γk) * ‖u - xnext‖ ^ 2 ≤
          (1 / 2 : ℝ) * (1 / γnext - 1 / γk) * D ^ 2 :=
      mul_le_mul_of_nonneg_left hnorm_sq_le (by positivity)
    exact add_le_add le_rfl hmul
  have hnorm_hat_u : ‖xhat - u‖ ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hd_hat 2
  have hc1 : 0 < 1 / (8 * γk * L ^ 2) := by positivity
  have hyF :
      inner ℝ (fxhat - fx) (xhat - u) ≤
        ((1 / 16 : ℝ) * invγ) * ‖xhat - xk‖ ^ 2 + 4 * γk * L ^ 2 * D ^ 2 := by
    have hy := young_inner_le hc1 (fxhat - fx) (xhat - u)
    have hsq : ‖fxhat - fx‖ ^ 2 ≤ L ^ 2 * ‖xhat - xk‖ ^ 2 := by
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hlip_F 2
    have hcoef1 :
        ((1 / (8 * γk * L ^ 2)) / 2) * ‖fxhat - fx‖ ^ 2 ≤
          ((1 / 16 : ℝ) * invγ) * ‖xhat - xk‖ ^ 2 := by
      calc ((1 / (8 * γk * L ^ 2)) / 2) * ‖fxhat - fx‖ ^ 2
          ≤ ((1 / (8 * γk * L ^ 2)) / 2) * (L ^ 2 * ‖xhat - xk‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = ((1 / 16 : ℝ) * invγ) * ‖xhat - xk‖ ^ 2 := by
            dsimp [invγ]; field_simp [hγk_pos.ne', hL_pos.ne']; ring
    have hcoef2 :
        (1 / (2 * (1 / (8 * γk * L ^ 2)))) * ‖xhat - u‖ ^ 2 ≤ 4 * γk * L ^ 2 * D ^ 2 := by
      have heq2 : 1 / (2 * (1 / (8 * γk * L ^ 2))) = 4 * γk * L ^ 2 := by
        field_simp [hγk_pos.ne', hL_pos.ne']; ring
      calc (1 / (2 * (1 / (8 * γk * L ^ 2)))) * ‖xhat - u‖ ^ 2
          = (4 * γk * L ^ 2) * ‖xhat - u‖ ^ 2 := by rw [heq2]
        _ ≤ 4 * γk * L ^ 2 * D ^ 2 := mul_le_mul_of_nonneg_left hnorm_hat_u (by positivity)
    exact hy.trans (add_le_add hcoef1 hcoef2)
  have hyFs :
      inner ℝ (gx - ghat) (xhat - u) ≤
        ((1 / 16 : ℝ) * invγ) * ‖xhat - xk‖ ^ 2 + 4 * γk * L ^ 2 * D ^ 2 := by
    have hy := young_inner_le hc1 (gx - ghat) (xhat - u)
    have hsq : ‖gx - ghat‖ ^ 2 ≤ L ^ 2 * ‖xhat - xk‖ ^ 2 := by
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hlip_s 2
    have hcoef1 :
        ((1 / (8 * γk * L ^ 2)) / 2) * ‖gx - ghat‖ ^ 2 ≤
          ((1 / 16 : ℝ) * invγ) * ‖xhat - xk‖ ^ 2 := by
      calc ((1 / (8 * γk * L ^ 2)) / 2) * ‖gx - ghat‖ ^ 2
          ≤ ((1 / (8 * γk * L ^ 2)) / 2) * (L ^ 2 * ‖xhat - xk‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = ((1 / 16 : ℝ) * invγ) * ‖xhat - xk‖ ^ 2 := by
            dsimp [invγ]; field_simp [hγk_pos.ne', hL_pos.ne']; ring
    have hcoef2 :
        (1 / (2 * (1 / (8 * γk * L ^ 2)))) * ‖xhat - u‖ ^ 2 ≤ 4 * γk * L ^ 2 * D ^ 2 := by
      have heq2 : 1 / (2 * (1 / (8 * γk * L ^ 2))) = 4 * γk * L ^ 2 := by
        field_simp [hγk_pos.ne', hL_pos.ne']; ring
      calc (1 / (2 * (1 / (8 * γk * L ^ 2)))) * ‖xhat - u‖ ^ 2
          = (4 * γk * L ^ 2) * ‖xhat - u‖ ^ 2 := by rw [heq2]
        _ ≤ 4 * γk * L ^ 2 * D ^ 2 := mul_le_mul_of_nonneg_left hnorm_hat_u (by positivity)
    exact hy.trans (add_le_add hcoef1 hcoef2)
  have hydx :
      inner ℝ (fx - gx) (xhat - xk) ≤
        2 * γk * ‖fx - gx‖ ^ 2 + ((1 / 8 : ℝ) * invγ) * ‖xhat - xk‖ ^ 2 := by
    have hc2 : 0 < 4 * γk := by positivity
    have hy := young_inner_le hc2 (fx - gx) (xhat - xk)
    have heq1 : (4 * γk) / 2 = 2 * γk := by ring
    have heq2 : 1 / (2 * (4 * γk)) = (1 / 8 : ℝ) * invγ := by dsimp [invγ]; ring
    rwa [heq1, heq2] at hy
  have hbias_split :
      inner ℝ (fxhat - ghat) (xhat - u) =
        inner ℝ (fxhat - fx) (xhat - u) + inner ℝ (fx - gx) (xhat - xk) +
          inner ℝ (fx - gx) (xk - u) + inner ℝ (gx - ghat) (xhat - u) := by
    have h1 : fxhat - ghat = (fxhat - fx) + (fx - gx) + (gx - ghat) := by abel
    have h2 : xhat - u = (xhat - xk) + (xk - u) := by abel
    rw [h1, inner_add_left, inner_add_left]
    nth_rw 2 [h2]
    rw [inner_add_right]
    ring
  have hcomb_inv :
      ((1 / 16 : ℝ) * invγ) * ‖xhat - xk‖ ^ 2 + ((1 / 16 : ℝ) * invγ) * ‖xhat - xk‖ ^ 2 +
        ((1 / 8 : ℝ) * invγ) * ‖xhat - xk‖ ^ 2 =
        ((1 / 4 : ℝ) * invγ) * ‖xhat - xk‖ ^ 2 := by ring
  have hbias :
      inner ℝ (fxhat - ghat) (xhat - u) ≤
        ((1 / 4 : ℝ) * invγ) * ‖xhat - xk‖ ^ 2 + 8 * γk * L ^ 2 * D ^ 2 +
          2 * γk * ‖fx - gx‖ ^ 2 + inner ℝ (fx - gx) (xk - u) := by
    linarith only [hbias_split, hyF, hyFs, hydx, hcomb_inv]
  have hFhat_split :
      inner ℝ fxhat (xhat - u) =
        inner ℝ ghat (xhat - u) + inner ℝ (fxhat - ghat) (xhat - u) := by
    rw [← inner_add_left, add_sub_cancel]
  have hstep_sq :
      -((1 / 2 : ℝ) * invγ) * ‖xhat - xk‖ ^ 2 +
        (γk * L ^ 2 / 2) * ‖xhat - xk‖ ^ 2 +
        ((1 / 4 : ℝ) * invγ) * ‖xhat - xk‖ ^ 2 ≤ 0 := by
    have hγL : γk * (Real.sqrt 2 * L) ≤ 1 := (le_div_iff₀ (by positivity)).mp hγk_le
    have hsq_le : (γk * (Real.sqrt 2 * L)) ^ 2 ≤ 1 := by
      simpa only [one_pow] using pow_le_pow_left₀ (by positivity) hγL 2
    have h2_le : γk ^ 2 * L ^ 2 ≤ 1 / 2 := by
      have hexp : (γk * (Real.sqrt 2 * L)) ^ 2 = 2 * (γk ^ 2 * L ^ 2) := by
        calc (γk * (Real.sqrt 2 * L)) ^ 2
            = γk ^ 2 * (Real.sqrt 2) ^ 2 * L ^ 2 := by ring
          _ = γk ^ 2 * 2 * L ^ 2 := by rw [Real.sq_sqrt (by norm_num)]
          _ = 2 * (γk ^ 2 * L ^ 2) := by ring
      linarith only [hsq_le, hexp]
    have hcoef_nn : 0 ≤ (1 / 2 - γk ^ 2 * L ^ 2) / (2 * γk) :=
      div_nonneg (by linarith only [h2_le]) (by positivity)
    have hcomb :
        -((1 / 2 : ℝ) * invγ) * ‖xhat - xk‖ ^ 2 +
          (γk * L ^ 2 / 2) * ‖xhat - xk‖ ^ 2 +
          ((1 / 4 : ℝ) * invγ) * ‖xhat - xk‖ ^ 2 =
          -((1 / 2 - γk ^ 2 * L ^ 2) / (2 * γk)) * ‖xhat - xk‖ ^ 2 := by
      dsimp [invγ]
      field_simp [hγk_pos.ne']
      ring
    rw [hcomb, neg_mul]
    exact neg_nonpos.mpr (mul_nonneg hcoef_nn (sq_nonneg _))
  linarith only [hmono, hFhat_split, hdiv, hyoung1, hdist_tel, hbias, hstep_sq]

private lemma sseg_compact_one_step_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Ω : Type*} {n : ℕ}
    {X : Set E} (hne : X.Nonempty) (hX : IsCompact X) (hconv : Convex ℝ X)
    {F : E → E} {F_samp : Fin n → E → E} {L : ℝ}
    (hF_lip : IsLipschitzOn X L F) (hmono : GameTheory.IsMonotoneOperatorOn X F)
    (hlip : IsUniformLipschitzOn X L F_samp)
    {γ : ℕ → ℝ} (hγ_pos : ∀ k, 0 < γ k) (hγ_anti : Antitone γ)
    (hγ_le : γ 0 ≤ 1 / (Real.sqrt 2 * L))
    (iSeq : ℕ → Ω → Fin n) {x0 : E} (hx0 : x0 ∈ X)
    (k : ℕ) (ω : Ω) {u : E} (hu : u ∈ X) :
    let x := segIter X hne hX.isComplete hconv F_samp γ γ iSeq iSeq (fun _ ↦ x0)
    let xHat := segExtrap X hne hX.isComplete hconv F_samp γ γ iSeq iSeq (fun _ ↦ x0)
    let D := Metric.diam X
    inner ℝ (F u) (xHat k ω - u) ≤
      ((1 / (2 * γ k)) * ‖u - x k ω‖ ^ 2 -
          (1 / (2 * γ (k + 1))) * ‖u - x (k + 1) ω‖ ^ 2) +
        (1 / 2) * (1 / γ (k + 1) - 1 / γ k) * D ^ 2 +
        8 * γ k * L ^ 2 * D ^ 2 +
        2 * γ k * ‖F (x k ω) - F_samp (iSeq k ω) (x k ω)‖ ^ 2 +
        inner ℝ (F (x k ω) - F_samp (iSeq k ω) (x k ω)) (x k ω - u) := by
  intro x xHat D
  have hcomp : IsComplete X := hX.isComplete
  have hxk_mem : x k ω ∈ X :=
    segIter_mem hne hcomp hconv F_samp γ γ iSeq iSeq (x0 := fun _ ↦ x0) (ω := ω) hx0 k
  have hxsucc_mem : x (k + 1) ω ∈ X :=
    segIter_mem hne hcomp hconv F_samp γ γ iSeq iSeq (x0 := fun _ ↦ x0) (ω := ω) hx0 (k + 1)
  have hxHat_mem : xHat k ω ∈ X :=
    segExtrap_mem hne hcomp hconv F_samp γ γ iSeq iSeq (fun _ ↦ x0) k ω
  have hdiam_le : ∀ a ∈ X, ∀ b ∈ X, ‖a - b‖ ≤ D := fun a ha b hb ↦ by
    simpa only [dist_eq_norm] using Metric.dist_le_diam_of_mem hX.isBounded ha hb
  have hkey :=
    segIter_first_key_bound hne hcomp hconv F_samp γ γ iSeq iSeq (fun _ ↦ x0) k ω hu
  have hlip_s :
      ‖F_samp (iSeq k ω) (x k ω) - F_samp (iSeq k ω) (xHat k ω)‖ ≤
        L * ‖xHat k ω - x k ω‖ := by
    rw [norm_sub_rev (xHat k ω) (x k ω)]
    exact (hlip.isLipschitzOn (iSeq k ω)).norm_sub_le hxk_mem hxHat_mem
  have hlip_F : ‖F (xHat k ω) - F (x k ω)‖ ≤ L * ‖xHat k ω - x k ω‖ :=
    hF_lip.norm_sub_le hxHat_mem hxk_mem
  have hmono_u : inner ℝ (F u) (xHat k ω - u) ≤ inner ℝ (F (xHat k ω)) (xHat k ω - u) := by
    have hm := GameTheory.isMonotoneOperatorOn_iff.mp hmono (xHat k ω) hxHat_mem u hu
    rw [inner_sub_left] at hm
    linarith
  exact sseg_step_algebra (hγ_pos k) (hγ_pos (k + 1)) (hγ_anti (Nat.le_succ k))
    hF_lip.pos ((hγ_anti (Nat.zero_le k)).trans hγ_le) hkey
    hlip_s hlip_F hmono_u (hdiam_le u hu (x (k + 1) ω) hxsucc_mem)
    (hdiam_le (xHat k ω) hxHat_mem u hu)

private lemma sseg_compact_gap_pointwise_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Ω : Type*} {n : ℕ}
    {X : Set E} (hne : X.Nonempty) (hX : IsCompact X) (hconv : Convex ℝ X)
    {F : E → E} {F_samp : Fin n → E → E} {L : ℝ}
    (hF_lip : IsLipschitzOn X L F) (hmono : GameTheory.IsMonotoneOperatorOn X F)
    (hlip : IsUniformLipschitzOn X L F_samp)
    {γ : ℕ → ℝ} (hγ_pos : ∀ k, 0 < γ k) (hγ_anti : Antitone γ)
    (hγ_le : γ 0 ≤ 1 / (Real.sqrt 2 * L))
    (iSeq : ℕ → Ω → Fin n) {x0 : E} (hx0 : x0 ∈ X) (N : ℕ) (ω : Ω) :
    let x := segIter X hne hX.isComplete hconv F_samp γ γ iSeq iSeq (fun _ ↦ x0)
    let xHat := segExtrap X hne hX.isComplete hconv F_samp γ γ iSeq iSeq (fun _ ↦ x0)
    let Δ : ℕ → Ω → E := fun k ω' ↦ F (x k ω') - F_samp (iSeq k ω') (x k ω')
    let D := Metric.diam X
    restrictedGap X X F (ergodicAvg (fun k ↦ xHat k ω) N) ≤
      (N + 1 : ℝ)⁻¹ * (
        D ^ 2 / (2 * γ (N + 1)) +
        8 * L ^ 2 * D ^ 2 * ∑ k ∈ Finset.range (N + 1), γ k +
        ∑ k ∈ Finset.range (N + 1), 2 * γ k * ‖Δ k ω‖ ^ 2 +
        ∑ k ∈ Finset.range (N + 1), inner ℝ (Δ k ω) (x k ω - x0) +
        D * ‖∑ k ∈ Finset.range (N + 1), Δ k ω‖) := by
  intro x xHat Δ D
  have hcomp : IsComplete X := hX.isComplete
  have hne' : (X ∩ X).Nonempty := by simpa only [Set.inter_self] using hne
  refine restrictedGap_ergodicAvg_le_of_sum_le hne' fun u hu ↦ ?_
  have huX : u ∈ X := hu.1
  have hsum_step :
      ∑ k ∈ Finset.range (N + 1), inner ℝ (F u) (xHat k ω - u) ≤
        ∑ k ∈ Finset.range (N + 1),
          (((1 / (2 * γ k)) * ‖u - x k ω‖ ^ 2 -
              (1 / (2 * γ (k + 1))) * ‖u - x (k + 1) ω‖ ^ 2) +
            (1 / 2) * (1 / γ (k + 1) - 1 / γ k) * D ^ 2 +
            8 * γ k * L ^ 2 * D ^ 2 +
            2 * γ k * ‖Δ k ω‖ ^ 2 +
            inner ℝ (Δ k ω) (x k ω - u)) :=
    Finset.sum_le_sum fun k _ ↦
      sseg_compact_one_step_le hne hX hconv hF_lip hmono hlip hγ_pos hγ_anti hγ_le iSeq hx0 k ω huX
  have htel1 :
      ∑ k ∈ Finset.range (N + 1),
          ((1 / (2 * γ k)) * ‖u - x k ω‖ ^ 2 -
            (1 / (2 * γ (k + 1))) * ‖u - x (k + 1) ω‖ ^ 2) ≤
        D ^ 2 / (2 * γ 0) := by
    rw [Finset.sum_range_sub' (fun k ↦ (1 / (2 * γ k)) * ‖u - x k ω‖ ^ 2) (N + 1)]
    have hx0_eq : x 0 ω = x0 := segIter_zero X hne hcomp hconv F_samp γ γ iSeq iSeq (fun _ ↦ x0) ω
    have hd : ‖u - x 0 ω‖ ≤ D := by
      rw [hx0_eq, ← dist_eq_norm]
      exact Metric.dist_le_diam_of_mem hX.isBounded huX hx0
    have hsq : ‖u - x 0 ω‖ ^ 2 ≤ D ^ 2 := by nlinarith [norm_nonneg (u - x 0 ω)]
    have hγ0_pos : 0 < γ 0 := hγ_pos 0
    have hγN_pos : 0 < γ (N + 1) := hγ_pos (N + 1)
    have h1 : (1 / (2 * γ 0)) * ‖u - x 0 ω‖ ^ 2 ≤ D ^ 2 / (2 * γ 0) := by
      calc (1 / (2 * γ 0)) * ‖u - x 0 ω‖ ^ 2
          ≤ (1 / (2 * γ 0)) * D ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = D ^ 2 / (2 * γ 0) := by ring
    have h2 : 0 ≤ (1 / (2 * γ (N + 1))) * ‖u - x (N + 1) ω‖ ^ 2 := by positivity
    linarith
  have htel2 :
      ∑ k ∈ Finset.range (N + 1), (1 / 2 : ℝ) * (1 / γ (k + 1) - 1 / γ k) * D ^ 2 =
        (1 / 2) * (1 / γ (N + 1) - 1 / γ 0) * D ^ 2 := by
    have hfac :
        ∑ k ∈ Finset.range (N + 1), (1 / 2 : ℝ) * (1 / γ (k + 1) - 1 / γ k) * D ^ 2 =
          ((1 / 2 : ℝ) * D ^ 2) * ∑ k ∈ Finset.range (N + 1), (1 / γ (k + 1) - 1 / γ k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hfac, Finset.sum_range_sub (fun k ↦ 1 / γ k) (N + 1)]
    ring
  have htel_comb : D ^ 2 / (2 * γ 0) + (1 / 2) * (1 / γ (N + 1) - 1 / γ 0) * D ^ 2 =
      D ^ 2 / (2 * γ (N + 1)) := by
    have hγ0_ne : γ 0 ≠ 0 := (hγ_pos 0).ne'
    have hγN_ne : γ (N + 1) ≠ 0 := (hγ_pos (N + 1)).ne'
    field_simp [hγ0_ne, hγN_ne]
    ring
  have hinner_split :
      ∑ k ∈ Finset.range (N + 1), inner ℝ (Δ k ω) (x k ω - u) ≤
        ∑ k ∈ Finset.range (N + 1), inner ℝ (Δ k ω) (x k ω - x0) +
          D * ‖∑ k ∈ Finset.range (N + 1), Δ k ω‖ := by
    have heq1 :
        ∑ k ∈ Finset.range (N + 1), inner ℝ (Δ k ω) (x k ω - u) =
          (∑ k ∈ Finset.range (N + 1), inner ℝ (Δ k ω) (x k ω - x0)) +
            inner ℝ (∑ k ∈ Finset.range (N + 1), Δ k ω) (x0 - u) := by
      rw [sum_inner, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← inner_add_right, show (x k ω - x0) + (x0 - u) = x k ω - u by abel]
    have hcs :
        inner ℝ (∑ k ∈ Finset.range (N + 1), Δ k ω) (x0 - u) ≤
          D * ‖∑ k ∈ Finset.range (N + 1), Δ k ω‖ := by
      have hd : ‖x0 - u‖ ≤ D := by
        rw [← dist_eq_norm]
        exact Metric.dist_le_diam_of_mem hX.isBounded hx0 huX
      calc inner ℝ (∑ k ∈ Finset.range (N + 1), Δ k ω) (x0 - u)
          ≤ ‖∑ k ∈ Finset.range (N + 1), Δ k ω‖ * ‖x0 - u‖ := real_inner_le_norm _ _
        _ ≤ ‖∑ k ∈ Finset.range (N + 1), Δ k ω‖ * D :=
            mul_le_mul_of_nonneg_left hd (norm_nonneg _)
        _ = D * ‖∑ k ∈ Finset.range (N + 1), Δ k ω‖ := mul_comm _ _
    linarith
  have h8 :
      ∑ k ∈ Finset.range (N + 1), 8 * γ k * L ^ 2 * D ^ 2 =
        8 * L ^ 2 * D ^ 2 * ∑ k ∈ Finset.range (N + 1), γ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  simp only [Finset.sum_add_distrib] at hsum_step
  linarith

end DeterministicGap

/-! ### Main Expected Restricted-Gap Rate and Step-Size Corollaries -/

section MainTheorems

private lemma sseg_sigmaSq_nonneg {E : Type*} [NormedAddCommGroup E] {n : ℕ} [NeZero n]
    {X : Set E} (F_samp : Fin n → E → E) (L : ℝ) (xStar : E) :
    0 ≤ 2 * L ^ 2 * Metric.diam X ^ 2 +
      2 * Finset.univ.sup' Finset.univ_nonempty (fun j : Fin n ↦ ‖F_samp j xStar‖ ^ 2) := by
  have h0 := Finset.le_sup' (fun j : Fin n ↦ ‖F_samp j xStar‖ ^ 2) (Finset.mem_univ (0 : Fin n))
  have hsup_nn :
      0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun j : Fin n ↦ ‖F_samp j xStar‖ ^ 2) :=
    le_trans (sq_nonneg _) h0
  positivity

/-- Expected restricted-gap convergence rate for Same-Sample Stochastic Extragradient (`S-SEG`)
on a nonempty compact convex subset `X` of a real Hilbert space `E` under mean monotonicity,
uniform sample `L`-Lipschitzness, conditional unbiasedness, and deterministic nonincreasing
step sizes `γ k ∈ (0, 1 / (Real.sqrt 2 * L)]`. -/
theorem sseg_gap_compact
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {n : ℕ} [NeZero n]
    {X : Set E} (hne : X.Nonempty) (hX : IsCompact X) (hconv : Convex ℝ X)
    {F : E → E} {F_samp : Fin n → E → E} {L : ℝ}
    (hF_eq : F = meanOperator F_samp)
    (hmono : GameTheory.IsMonotoneOperatorOn X F)
    (hlip : IsUniformLipschitzOn X L F_samp)
    {γ : ℕ → ℝ} (hγ_pos : ∀ k, 0 < γ k) (hγ_anti : Antitone γ)
    (hγ_le : γ 0 ≤ 1 / (Real.sqrt 2 * L))
    {iSeq : ℕ → Ω → Fin n} (hi : ∀ k, Measurable[ℱ (k + 1)] (iSeq k))
    {x0 : E} (hx0 : x0 ∈ X) {xStar : E} (hxStar : xStar ∈ X)
    (hunb : IsUnbiasedOracle μ ℱ F F_samp
      (segIter X hne hX.isComplete hconv F_samp γ γ iSeq iSeq (fun _ ↦ x0)) iSeq)
    (N : ℕ) :
    let xHat := segExtrap X hne hX.isComplete hconv F_samp γ γ iSeq iSeq (fun _ ↦ x0)
    let D := Metric.diam X
    let σ_sq := 2 * L ^ 2 * D ^ 2 +
      2 * Finset.univ.sup' Finset.univ_nonempty (fun j : Fin n ↦ ‖F_samp j xStar‖ ^ 2)
    ∫ ω, restrictedGap X X F (ergodicAvg (fun k ↦ xHat k ω) N) ∂μ ≤
      D ^ 2 / (2 * (N + 1 : ℝ) * γ (N + 1)) +
        (8 * L ^ 2 * D ^ 2 + 2 * σ_sq) *
          ((N + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (N + 1), γ k) +
        Real.sqrt σ_sq * D / Real.sqrt (N + 1 : ℝ) := by
  intro xHat D σ_sq
  have hcomp : IsComplete X := hX.isComplete
  let x := segIter X hne hcomp hconv F_samp γ γ iSeq iSeq (fun _ ↦ x0)
  let Δ : ℕ → Ω → E := fun k ω ↦ F (x k ω) - F_samp (iSeq k ω) (x k ω)
  have hF_lip : IsLipschitzOn X L F := hF_eq ▸ hlip.isLipschitzOn_meanOperator
  have hD_nn : 0 ≤ D := Metric.diam_nonneg
  have hσ_sq_nn : 0 ≤ σ_sq := sseg_sigmaSq_nonneg F_samp L xStar
  have hx_mem : ∀ k ω, x k ω ∈ X := fun k ω ↦
    segIter_mem hne hcomp hconv F_samp γ γ iSeq iSeq (x0 := fun _ ↦ x0) (ω := ω) hx0 k
  have hx_adp : StronglyAdapted ℱ x :=
    stronglyAdapted_ssegIter hne hcomp hconv hlip γ hi hx0
  have hdiam_le : ∀ a ∈ X, ∀ b ∈ X, ‖a - b‖ ≤ D := fun a ha b hb ↦ by
    simpa only [dist_eq_norm] using Metric.dist_le_diam_of_mem hX.isBounded ha hb
  have hunb_mean : IsUnbiasedOracle μ ℱ (meanOperator F_samp) F_samp x iSeq :=
    hF_eq ▸ hunb
  have hbv : HasBoundedVariance μ ℱ (meanOperator F_samp) F_samp x iSeq (Real.sqrt σ_sq) :=
    uniformLipschitzOn_implies_boundedVariance_of_compact hxStar hx_mem hdiam_le hx_adp hlip
      hunb_mean
  have hΔ_sq_int : ∀ k, Integrable (fun ω ↦ ‖Δ k ω‖ ^ 2) μ := fun k ↦ by
    simpa only [Δ, hF_eq] using hbv.integrable_sq k
  have hΔ_sq_exp_le : ∀ k, ∫ ω, ‖Δ k ω‖ ^ 2 ∂μ ≤ σ_sq := fun k ↦ by
    have hcond_le : μ[fun ω ↦ ‖Δ k ω‖ ^ 2 | ℱ k] ≤ᵐ[μ] fun _ ↦ σ_sq := by
      have hle := hbv.condExp_le k
      rw [Real.sq_sqrt hσ_sq_nn] at hle
      simpa only [Δ, hF_eq] using hle
    calc ∫ ω, ‖Δ k ω‖ ^ 2 ∂μ
        = ∫ ω, μ[fun ω' ↦ ‖Δ k ω'‖ ^ 2 | ℱ k] ω ∂μ := (integral_condExp (ℱ.le k)).symm
      _ ≤ ∫ _ : Ω, σ_sq ∂μ := integral_mono_ae integrable_condExp (integrable_const _) hcond_le
      _ = σ_sq := by simp [integral_const]
  have hΔ_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (Δ k) := fun k ↦ by
    have hF_meas : StronglyMeasurable[ℱ (k + 1)] (fun ω ↦ F (x k ω)) :=
      stronglyMeasurable_comp_continuousOn_X hF_lip.continuousOn
        ((hx_adp k).mono (ℱ.mono k.le_succ)) (hx_mem k)
    have hS_meas : StronglyMeasurable[ℱ (k + 1)] (fun ω ↦ F_samp (iSeq k ω) (x k ω)) :=
      stronglyMeasurable_ssegSampleEval hX.isClosed hlip (hi k)
        ((hx_adp k).mono (ℱ.mono k.le_succ)) (hx_mem k)
    exact hF_meas.sub hS_meas
  have hΔ_L2 : ∀ k, MemLp (Δ k) 2 μ := fun k ↦
    (memLp_two_iff_integrable_sq_norm
      (((hΔ_meas k).mono (ℱ.le (k + 1))).aestronglyMeasurable)).mpr (hΔ_sq_int k)
  have hΔ_cond : ∀ k, μ[Δ k | ℱ k] =ᵐ[μ] 0 := fun k ↦ by
    have hFx_meas : StronglyMeasurable[ℱ k] (fun ω ↦ F (x k ω)) :=
      stronglyMeasurable_comp_continuousOn_X hF_lip.continuousOn (hx_adp k) (hx_mem k)
    have hFx_ce : μ[fun ω ↦ F (x k ω) | ℱ k] = fun ω ↦ F (x k ω) :=
      condExp_of_stronglyMeasurable (ℱ.le k) hFx_meas (hunb.integrable_mean k)
    filter_upwards [condExp_sub (hunb.integrable_mean k) (hunb.integrable_sample k) (ℱ k),
      hunb.condExp_ae_eq k] with ω hsub hun
    change μ[(fun ω' ↦ F (x k ω')) - (fun ω' ↦ F_samp (iSeq k ω') (x k ω')) | ℱ k] ω = 0
    rw [hsub, Pi.sub_apply, hFx_ce, hun, sub_self]
  have hmart_int : ∀ k, Integrable (fun ω ↦ inner ℝ (Δ k ω) (x k ω - x0)) μ := fun k ↦ by
    have hY_meas : StronglyMeasurable[ℱ k] (fun ω ↦ x k ω - x0) :=
      (hx_adp k).sub stronglyMeasurable_const
    have hΔ_int : Integrable (Δ k) μ :=
      (hunb.integrable_mean k).sub (hunb.integrable_sample k)
    have hm : AEStronglyMeasurable (fun ω ↦ inner ℝ (Δ k ω) (x k ω - x0)) μ :=
      hΔ_int.aestronglyMeasurable.inner ((hY_meas.mono (ℱ.le k)).aestronglyMeasurable)
    refine (hΔ_int.norm.const_mul D).mono' hm (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    calc |inner ℝ (Δ k ω) (x k ω - x0)|
        ≤ ‖Δ k ω‖ * ‖x k ω - x0‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖Δ k ω‖ * D :=
          mul_le_mul_of_nonneg_left (hdiam_le (x k ω) (hx_mem k ω) x0 hx0) (norm_nonneg _)
      _ = D * ‖Δ k ω‖ := mul_comm _ _
  have hmart_zero : ∀ k, ∫ ω, inner ℝ (Δ k ω) (x k ω - x0) ∂μ = 0 := fun k ↦ by
    have hY_meas : StronglyMeasurable[ℱ k] (fun ω ↦ x k ω - x0) :=
      (hx_adp k).sub stronglyMeasurable_const
    have hΔ_int : Integrable (Δ k) μ :=
      (hunb.integrable_mean k).sub (hunb.integrable_sample k)
    have hint_rev : Integrable (fun ω ↦ inner ℝ (x k ω - x0) (Δ k ω)) μ := by
      simpa only [real_inner_comm (Δ k _)] using hmart_int k
    have hpull :
        μ[fun ω ↦ inner ℝ (x k ω - x0) (Δ k ω) | ℱ k] =ᵐ[μ]
          fun ω ↦ inner ℝ (x k ω - x0) (μ[Δ k | ℱ k] ω) :=
      condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hY_meas hint_rev hΔ_int
    have hce_zero : μ[fun ω ↦ inner ℝ (x k ω - x0) (Δ k ω) | ℱ k] =ᵐ[μ] 0 := by
      filter_upwards [hpull, hΔ_cond k] with ω hp h0
      simp only [Pi.zero_apply] at h0 ⊢
      rw [hp, h0, inner_zero_right]
    have hcomm : (fun ω ↦ inner ℝ (Δ k ω) (x k ω - x0)) =
        fun ω ↦ inner ℝ (x k ω - x0) (Δ k ω) := by
      ext ω
      exact real_inner_comm _ _
    have hce_int_zero :
        ∫ ω, μ[fun ω' ↦ inner ℝ (x k ω' - x0) (Δ k ω') | ℱ k] ω ∂μ = 0 := by
      rw [integral_congr_ae hce_zero]
      simp
    rw [hcomm, ← integral_condExp (ℱ.le k), hce_int_zero]
  have hnorm_sum_le :
      ∫ ω, ‖∑ k ∈ Finset.range (N + 1), Δ k ω‖ ∂μ ≤ Real.sqrt σ_sq * Real.sqrt (N + 1 : ℝ) := by
    have h1 := integral_norm_sum_martingaleDiff_le_sqrt hΔ_meas hΔ_L2 hΔ_cond N
    have hsum_le :
        ∑ k ∈ Finset.range (N + 1), ∫ ω, ‖Δ k ω‖ ^ 2 ∂μ ≤ σ_sq * (N + 1 : ℝ) := by
      calc ∑ k ∈ Finset.range (N + 1), ∫ ω, ‖Δ k ω‖ ^ 2 ∂μ
          ≤ ∑ _k ∈ Finset.range (N + 1), σ_sq :=
            Finset.sum_le_sum fun k _ ↦ hΔ_sq_exp_le k
        _ = σ_sq * (N + 1 : ℝ) := by
            simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
    calc ∫ ω, ‖∑ k ∈ Finset.range (N + 1), Δ k ω‖ ∂μ
        ≤ Real.sqrt (∑ k ∈ Finset.range (N + 1), ∫ ω, ‖Δ k ω‖ ^ 2 ∂μ) := h1
      _ ≤ Real.sqrt (σ_sq * (N + 1 : ℝ)) := Real.sqrt_le_sqrt hsum_le
      _ = Real.sqrt σ_sq * Real.sqrt (N + 1 : ℝ) := Real.sqrt_mul hσ_sq_nn _
  have hint_gap :
      Integrable (fun ω ↦ restrictedGap X X F (ergodicAvg (fun k ↦ xHat k ω) N)) μ :=
    integrable_restrictedGap_ergodicAvg hne hX hconv hF_lip hlip γ hi hx0 N
  let C0 : ℝ := D ^ 2 / (2 * γ (N + 1)) + 8 * L ^ 2 * D ^ 2 * ∑ k ∈ Finset.range (N + 1), γ k
  let T_var : Ω → ℝ := fun ω ↦ ∑ k ∈ Finset.range (N + 1), 2 * γ k * ‖Δ k ω‖ ^ 2
  let T_mart : Ω → ℝ := fun ω ↦ ∑ k ∈ Finset.range (N + 1), inner ℝ (Δ k ω) (x k ω - x0)
  let T_norm : Ω → ℝ := fun ω ↦ D * ‖∑ k ∈ Finset.range (N + 1), Δ k ω‖
  have hint_var : Integrable T_var μ :=
    integrable_finsetSum _ fun k _ ↦ (hΔ_sq_int k).const_mul (2 * γ k)
  have hint_mart : Integrable T_mart μ :=
    integrable_finsetSum _ fun k _ ↦ hmart_int k
  have hint_norm : Integrable T_norm μ := by
    have hsum_L2 : MemLp (fun ω ↦ ∑ k ∈ Finset.range (N + 1), Δ k ω) 2 μ :=
      memLp_finsetSum (Finset.range (N + 1)) fun k _ ↦ hΔ_L2 k
    exact (hsum_L2.integrable one_le_two).norm.const_mul D
  have hint_rhs :
      Integrable (fun ω ↦ (N + 1 : ℝ)⁻¹ * (C0 + T_var ω + T_mart ω + T_norm ω)) μ :=
    ((((integrable_const C0).add hint_var).add hint_mart).add hint_norm).const_mul _
  have hmono_int :
      ∫ ω, restrictedGap X X F (ergodicAvg (fun k ↦ xHat k ω) N) ∂μ ≤
        ∫ ω, (N + 1 : ℝ)⁻¹ * (C0 + T_var ω + T_mart ω + T_norm ω) ∂μ := by
    refine integral_mono hint_gap hint_rhs fun ω ↦ ?_
    have hp := sseg_compact_gap_pointwise_le hne hX hconv hF_lip hmono hlip hγ_pos hγ_anti hγ_le
      iSeq hx0 N ω
    dsimp only [C0, T_var, T_mart, T_norm, x, xHat, Δ, D] at hp ⊢
    linarith
  have hint_eval :
      ∫ ω, (N + 1 : ℝ)⁻¹ * (C0 + T_var ω + T_mart ω + T_norm ω) ∂μ =
        (N + 1 : ℝ)⁻¹ * (C0 + (∫ ω, T_var ω ∂μ) + (∫ ω, T_mart ω ∂μ) + (∫ ω, T_norm ω ∂μ)) := by
    rw [integral_const_mul]
    congr 1
    have hadd1 := integral_add (f := fun ω ↦ C0 + T_var ω + T_mart ω) (g := T_norm)
      (((integrable_const C0).add hint_var).add hint_mart) hint_norm
    have hadd2 := integral_add (f := fun ω ↦ C0 + T_var ω) (g := T_mart)
      ((integrable_const C0).add hint_var) hint_mart
    have hadd3 := integral_add (f := fun _ : Ω ↦ C0) (g := T_var)
      (integrable_const C0) hint_var
    have hconst : ∫ _ : Ω, C0 ∂μ = C0 := by simp [integral_const]
    rw [hadd1, hadd2, hadd3, hconst]
  have hT_var_le : ∫ ω, T_var ω ∂μ ≤ 2 * σ_sq * ∑ k ∈ Finset.range (N + 1), γ k := by
    dsimp only [T_var]
    rw [integral_finsetSum _ fun k _ ↦ (hΔ_sq_int k).const_mul (2 * γ k)]
    calc ∑ k ∈ Finset.range (N + 1), ∫ ω, 2 * γ k * ‖Δ k ω‖ ^ 2 ∂μ
        = ∑ k ∈ Finset.range (N + 1), 2 * γ k * ∫ ω, ‖Δ k ω‖ ^ 2 ∂μ := by
          refine Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
      _ ≤ ∑ k ∈ Finset.range (N + 1), 2 * γ k * σ_sq := by
          refine Finset.sum_le_sum fun k _ ↦
            mul_le_mul_of_nonneg_left (hΔ_sq_exp_le k) (by have := hγ_pos k; positivity)
      _ = 2 * σ_sq * ∑ k ∈ Finset.range (N + 1), γ k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hT_mart_eq : ∫ ω, T_mart ω ∂μ = 0 := by
    dsimp only [T_mart]
    rw [integral_finsetSum _ fun k _ ↦ hmart_int k]
    simp [hmart_zero]
  have hT_norm_le : ∫ ω, T_norm ω ∂μ ≤ D * (Real.sqrt σ_sq * Real.sqrt (N + 1 : ℝ)) := by
    dsimp only [T_norm]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hnorm_sum_le hD_nn
  have hsqrt_div :
      (N + 1 : ℝ)⁻¹ * (D * (Real.sqrt σ_sq * Real.sqrt (N + 1 : ℝ))) =
        Real.sqrt σ_sq * D / Real.sqrt (N + 1 : ℝ) := by
    have hN1_pos : (0 : ℝ) < N + 1 := by positivity
    have hs_pos : 0 < Real.sqrt (N + 1 : ℝ) := Real.sqrt_pos.mpr hN1_pos
    have hs_sq : Real.sqrt (N + 1 : ℝ) * Real.sqrt (N + 1 : ℝ) = N + 1 :=
      Real.mul_self_sqrt hN1_pos.le
    calc (N + 1 : ℝ)⁻¹ * (D * (Real.sqrt σ_sq * Real.sqrt (N + 1 : ℝ)))
        = (Real.sqrt (N + 1 : ℝ) * Real.sqrt (N + 1 : ℝ))⁻¹ *
            (D * (Real.sqrt σ_sq * Real.sqrt (N + 1 : ℝ))) := by rw [hs_sq]
      _ = Real.sqrt σ_sq * D / Real.sqrt (N + 1 : ℝ) := by
          field_simp [hs_pos.ne']
  have hsum_le :
      (N + 1 : ℝ)⁻¹ * (C0 + (∫ ω, T_var ω ∂μ) + (∫ ω, T_mart ω ∂μ) + (∫ ω, T_norm ω ∂μ)) ≤
        (N + 1 : ℝ)⁻¹ *
          (C0 + 2 * σ_sq * ∑ k ∈ Finset.range (N + 1), γ k + 0 +
            D * (Real.sqrt σ_sq * Real.sqrt (N + 1 : ℝ))) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith [hT_var_le, hT_mart_eq, hT_norm_le]
  have hrew :
      (N + 1 : ℝ)⁻¹ *
          (C0 + 2 * σ_sq * ∑ k ∈ Finset.range (N + 1), γ k + 0 +
            D * (Real.sqrt σ_sq * Real.sqrt (N + 1 : ℝ))) =
        D ^ 2 / (2 * (N + 1 : ℝ) * γ (N + 1)) +
          (8 * L ^ 2 * D ^ 2 + 2 * σ_sq) *
            ((N + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (N + 1), γ k) +
          Real.sqrt σ_sq * D / Real.sqrt (N + 1 : ℝ) := by
    dsimp only [C0]
    rw [← hsqrt_div]
    have hN1_ne : (N + 1 : ℝ) ≠ 0 := by positivity
    have hγN_ne : γ (N + 1) ≠ 0 := (hγ_pos (N + 1)).ne'
    field_simp [hN1_ne, hγN_ne]
    ring
  exact hmono_int.trans (hint_eval.symm ▸ hsum_le.trans_eq hrew)

/-- Expected restricted-gap convergence rate `O((N + 1)⁻¹/²)` for `S-SEG` on a nonempty compact
convex domain `X` using the constant step size `γ k = 1 / (L * Real.sqrt (N + 1 : ℝ))` for
`1 ≤ N`. -/
theorem sseg_gap_compact_constant_step
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {n : ℕ} [NeZero n]
    {X : Set E} (hne : X.Nonempty) (hX : IsCompact X) (hconv : Convex ℝ X)
    {F : E → E} {F_samp : Fin n → E → E} {L : ℝ}
    (hF_eq : F = meanOperator F_samp)
    (hmono : GameTheory.IsMonotoneOperatorOn X F)
    (hlip : IsUniformLipschitzOn X L F_samp)
    {N : ℕ} (hN : 1 ≤ N)
    {γ : ℕ → ℝ} (hγ : ∀ k, γ k = 1 / (L * Real.sqrt (N + 1 : ℝ)))
    {iSeq : ℕ → Ω → Fin n} (hi : ∀ k, Measurable[ℱ (k + 1)] (iSeq k))
    {x0 : E} (hx0 : x0 ∈ X) {xStar : E} (hxStar : xStar ∈ X)
    (hunb : IsUnbiasedOracle μ ℱ F F_samp
      (segIter X hne hX.isComplete hconv F_samp γ γ iSeq iSeq (fun _ ↦ x0)) iSeq) :
    let D := Metric.diam X
    let σ_sq := 2 * L ^ 2 * D ^ 2 +
      2 * Finset.univ.sup' Finset.univ_nonempty (fun j : Fin n ↦ ‖F_samp j xStar‖ ^ 2)
    ∫ ω, restrictedGap X X F
      (ergodicAvg (fun k ↦ segExtrap X hne hX.isComplete hconv F_samp γ γ iSeq iSeq
        (fun _ ↦ x0) k ω) N) ∂μ ≤
      (1 / Real.sqrt (N + 1 : ℝ)) *
        (9 * L * D ^ 2 + 2 * σ_sq / L + Real.sqrt σ_sq * D) := by
  have hL_pos : 0 < L := (isUniformLipschitzOn_iff.mp hlip).1
  have hN1_pos : (0 : ℝ) < N + 1 := by positivity
  have hs_pos : 0 < Real.sqrt (N + 1 : ℝ) := Real.sqrt_pos.mpr hN1_pos
  have hγ_pos : ∀ k, 0 < γ k := fun k ↦ by
    rw [hγ k]
    positivity
  have hγ_anti : Antitone γ := fun a b _ ↦ by
    rw [hγ a, hγ b]
  have hγ_le : γ 0 ≤ 1 / (Real.sqrt 2 * L) := by
    rw [hγ 0]
    have h2_le : (2 : ℝ) ≤ (N + 1 : ℝ) := by
      have : 2 ≤ N + 1 := Nat.succ_le_succ hN
      exact_mod_cast this
    have hsqrt_le : Real.sqrt 2 ≤ Real.sqrt (N + 1 : ℝ) := Real.sqrt_le_sqrt h2_le
    exact one_div_le_one_div_of_le (by positivity)
      (by nlinarith [hL_pos])
  have hmain := sseg_gap_compact hne hX hconv hF_eq hmono hlip hγ_pos hγ_anti hγ_le hi hx0 hxStar
    hunb N
  dsimp only at hmain ⊢
  set D := Metric.diam X
  set σ_sq := 2 * L ^ 2 * D ^ 2 +
    2 * Finset.univ.sup' Finset.univ_nonempty (fun j : Fin n ↦ ‖F_samp j xStar‖ ^ 2)
  have hs_sq : Real.sqrt (N + 1 : ℝ) * Real.sqrt (N + 1 : ℝ) = N + 1 :=
    Real.mul_self_sqrt hN1_pos.le
  have hterm1 :
      D ^ 2 / (2 * (N + 1 : ℝ) * γ (N + 1)) ≤ (1 / Real.sqrt (N + 1 : ℝ)) * (L * D ^ 2) := by
    rw [hγ (N + 1)]
    have heq :
        D ^ 2 / (2 * (N + 1 : ℝ) * (1 / (L * Real.sqrt (N + 1 : ℝ)))) =
          (1 / 2 : ℝ) * ((1 / Real.sqrt (N + 1 : ℝ)) * (L * D ^ 2)) := by
      nth_rw 1 [← hs_sq]
      field_simp [hL_pos.ne', hs_pos.ne']
    have hnn : 0 ≤ (1 / Real.sqrt (N + 1 : ℝ)) * (L * D ^ 2) := by positivity
    linarith
  have hsum_eq :
      (N + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (N + 1), γ k =
        1 / (L * Real.sqrt (N + 1 : ℝ)) := by
    calc (N + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (N + 1), γ k
        = (N + 1 : ℝ)⁻¹ * ∑ _k ∈ Finset.range (N + 1), (1 / (L * Real.sqrt (N + 1 : ℝ))) := by
          congr 1
          exact Finset.sum_congr rfl fun k _ ↦ hγ k
      _ = (N + 1 : ℝ)⁻¹ * ((N + 1 : ℝ) * (1 / (L * Real.sqrt (N + 1 : ℝ)))) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ = 1 / (L * Real.sqrt (N + 1 : ℝ)) := by
          rw [← mul_assoc, inv_mul_cancel₀ hN1_pos.ne', one_mul]
  have hterm2 :
      (8 * L ^ 2 * D ^ 2 + 2 * σ_sq) * ((N + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (N + 1), γ k) =
        (1 / Real.sqrt (N + 1 : ℝ)) * (8 * L * D ^ 2 + 2 * σ_sq / L) := by
    rw [hsum_eq]
    field_simp [hL_pos.ne', hs_pos.ne']
  have hterm3 :
      Real.sqrt σ_sq * D / Real.sqrt (N + 1 : ℝ) =
        (1 / Real.sqrt (N + 1 : ℝ)) * (Real.sqrt σ_sq * D) := by
    ring
  calc ∫ ω, restrictedGap X X F
        (ergodicAvg (fun k ↦ segExtrap X hne hX.isComplete hconv F_samp γ γ iSeq iSeq
          (fun _ ↦ x0) k ω) N) ∂μ
      ≤ D ^ 2 / (2 * (N + 1 : ℝ) * γ (N + 1)) +
          (8 * L ^ 2 * D ^ 2 + 2 * σ_sq) * ((N + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (N + 1), γ k) +
          Real.sqrt σ_sq * D / Real.sqrt (N + 1 : ℝ) := hmain
    _ ≤ (1 / Real.sqrt (N + 1 : ℝ)) * (L * D ^ 2) +
          (1 / Real.sqrt (N + 1 : ℝ)) * (8 * L * D ^ 2 + 2 * σ_sq / L) +
          (1 / Real.sqrt (N + 1 : ℝ)) * (Real.sqrt σ_sq * D) := by linarith
    _ = (1 / Real.sqrt (N + 1 : ℝ)) * (9 * L * D ^ 2 + 2 * σ_sq / L + Real.sqrt σ_sq * D) := by
        ring

private lemma sum_inv_sqrt_add_two_le (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), (1 : ℝ) / Real.sqrt (k + 2 : ℝ) ≤
      2 * Real.sqrt (N + 2 : ℝ) := by
  have hterm : ∀ k : ℕ,
      (1 : ℝ) / Real.sqrt (k + 2 : ℝ) ≤
        2 * (Real.sqrt ((k + 1 : ℕ) + 1 : ℝ) - Real.sqrt (k + 1 : ℝ)) := by
    intro k
    have hk1_nn : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
    have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hs1_nn : 0 ≤ Real.sqrt (k + 1 : ℝ) := Real.sqrt_nonneg _
    have hs2_pos : 0 < Real.sqrt (k + 2 : ℝ) := Real.sqrt_pos.mpr hk2_pos
    have hs_le : Real.sqrt (k + 1 : ℝ) ≤ Real.sqrt (k + 2 : ℝ) :=
      Real.sqrt_le_sqrt (by linarith)
    have hdiff_mul :
        (Real.sqrt (k + 2 : ℝ) - Real.sqrt (k + 1 : ℝ)) *
          (Real.sqrt (k + 2 : ℝ) + Real.sqrt (k + 1 : ℝ)) = 1 := by
      have hsq1 : Real.sqrt (k + 1 : ℝ) * Real.sqrt (k + 1 : ℝ) = (k : ℝ) + 1 :=
        Real.mul_self_sqrt hk1_nn
      have hsq2 : Real.sqrt (k + 2 : ℝ) * Real.sqrt (k + 2 : ℝ) = (k : ℝ) + 2 :=
        Real.mul_self_sqrt hk2_pos.le
      nlinarith
    have hdiff_nn : 0 ≤ Real.sqrt (k + 2 : ℝ) - Real.sqrt (k + 1 : ℝ) := sub_nonneg.mpr hs_le
    have h2s_ge : Real.sqrt (k + 2 : ℝ) + Real.sqrt (k + 1 : ℝ) ≤ 2 * Real.sqrt (k + 2 : ℝ) := by
      linarith
    have h1_le :
        (1 : ℝ) ≤ 2 * Real.sqrt (k + 2 : ℝ) * (Real.sqrt (k + 2 : ℝ) - Real.sqrt (k + 1 : ℝ)) := by
      calc (1 : ℝ)
          = (Real.sqrt (k + 2 : ℝ) - Real.sqrt (k + 1 : ℝ)) *
              (Real.sqrt (k + 2 : ℝ) + Real.sqrt (k + 1 : ℝ)) := hdiff_mul.symm
        _ ≤ (Real.sqrt (k + 2 : ℝ) - Real.sqrt (k + 1 : ℝ)) * (2 * Real.sqrt (k + 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left h2s_ge hdiff_nn
        _ = 2 * Real.sqrt (k + 2 : ℝ) * (Real.sqrt (k + 2 : ℝ) - Real.sqrt (k + 1 : ℝ)) := by
            ring
    have hcast : (((k + 1 : ℕ) : ℝ) + 1) = (k : ℝ) + 2 := by
      push_cast
      ring
    rw [hcast]
    exact (div_le_iff₀ hs2_pos).mpr (by linarith)
  calc ∑ k ∈ Finset.range (N + 1), (1 : ℝ) / Real.sqrt (k + 2 : ℝ)
      ≤ ∑ k ∈ Finset.range (N + 1),
          2 * (Real.sqrt ((k + 1 : ℕ) + 1 : ℝ) - Real.sqrt (k + 1 : ℝ)) :=
        Finset.sum_le_sum fun k _ ↦ hterm k
    _ = 2 * ∑ k ∈ Finset.range (N + 1),
          (Real.sqrt ((k + 1 : ℕ) + 1 : ℝ) - Real.sqrt (k + 1 : ℝ)) :=
        (Finset.mul_sum _ _ _).symm
    _ = 2 * (Real.sqrt ((N + 1 : ℕ) + 1 : ℝ) - Real.sqrt ((0 : ℕ) + 1 : ℝ)) := by
        rw [Finset.sum_range_sub (fun k ↦ Real.sqrt (k + 1 : ℝ)) (N + 1)]
    _ ≤ 2 * Real.sqrt (N + 2 : ℝ) := by
        have hcast : (((N + 1 : ℕ) : ℝ) + 1) = (N : ℝ) + 2 := by
          push_cast
          ring
        have h0 : 0 ≤ Real.sqrt ((0 : ℕ) + 1 : ℝ) := Real.sqrt_nonneg _
        rw [hcast]
        linarith

/-- Expected restricted-gap convergence rate `O((N + 1)⁻¹/²)` for `S-SEG` on a nonempty compact
convex domain `X` using the diminishing step sizes `γ k = 1 / (L * Real.sqrt (k + 2 : ℝ))`. -/
theorem sseg_gap_compact_diminishing_step
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {n : ℕ} [NeZero n]
    {X : Set E} (hne : X.Nonempty) (hX : IsCompact X) (hconv : Convex ℝ X)
    {F : E → E} {F_samp : Fin n → E → E} {L : ℝ}
    (hF_eq : F = meanOperator F_samp)
    (hmono : GameTheory.IsMonotoneOperatorOn X F)
    (hlip : IsUniformLipschitzOn X L F_samp)
    {γ : ℕ → ℝ} (hγ : ∀ k, γ k = 1 / (L * Real.sqrt (k + 2 : ℝ)))
    {iSeq : ℕ → Ω → Fin n} (hi : ∀ k, Measurable[ℱ (k + 1)] (iSeq k))
    {x0 : E} (hx0 : x0 ∈ X) {xStar : E} (hxStar : xStar ∈ X)
    (hunb : IsUnbiasedOracle μ ℱ F F_samp
      (segIter X hne hX.isComplete hconv F_samp γ γ iSeq iSeq (fun _ ↦ x0)) iSeq)
    (N : ℕ) :
    let xHat := segExtrap X hne hX.isComplete hconv F_samp γ γ iSeq iSeq (fun _ ↦ x0)
    let D := Metric.diam X
    let σ_sq := 2 * L ^ 2 * D ^ 2 +
      2 * Finset.univ.sup' Finset.univ_nonempty (fun j : Fin n ↦ ‖F_samp j xStar‖ ^ 2)
    ∫ ω, restrictedGap X X F (ergodicAvg (fun k ↦ xHat k ω) N) ∂μ ≤ (N + 1 : ℝ)⁻¹ *
      ((L * D ^ 2 / 2) * Real.sqrt (N + 3 : ℝ) +
        (16 * L * D ^ 2 + 4 * σ_sq / L) * Real.sqrt (N + 2 : ℝ) +
        Real.sqrt (N + 1 : ℝ) * Real.sqrt σ_sq * D) := by
  have hL_pos : 0 < L := (isUniformLipschitzOn_iff.mp hlip).1
  have hN1_pos : (0 : ℝ) < N + 1 := by positivity
  have hγ_pos : ∀ k, 0 < γ k := fun k ↦ by
    rw [hγ k]
    positivity
  have hγ_anti : Antitone γ := fun a b hab ↦ by
    rw [hγ a, hγ b]
    have hab_real : (a : ℝ) + 2 ≤ (b : ℝ) + 2 := by
      have : a ≤ b := hab
      linarith [show (a : ℝ) ≤ (b : ℝ) from Nat.cast_le.mpr this]
    have hs_pos : 0 < L * Real.sqrt (a + 2 : ℝ) := by positivity
    exact one_div_le_one_div_of_le hs_pos
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hab_real) hL_pos.le)
  have hγ_le : γ 0 ≤ 1 / (Real.sqrt 2 * L) := by
    rw [hγ 0]
    simp [mul_comm]
  have hmain := sseg_gap_compact hne hX hconv hF_eq hmono hlip hγ_pos hγ_anti hγ_le hi hx0 hxStar
    hunb N
  dsimp only at hmain ⊢
  set D := Metric.diam X
  set σ_sq := 2 * L ^ 2 * D ^ 2 +
    2 * Finset.univ.sup' Finset.univ_nonempty (fun j : Fin n ↦ ‖F_samp j xStar‖ ^ 2)
  have hD_nn : 0 ≤ D := Metric.diam_nonneg
  have hσ_sq_nn : 0 ≤ σ_sq := sseg_sigmaSq_nonneg F_samp L xStar
  have hterm1 :
      D ^ 2 / (2 * (N + 1 : ℝ) * γ (N + 1)) =
        (N + 1 : ℝ)⁻¹ * ((L * D ^ 2 / 2) * Real.sqrt (N + 3 : ℝ)) := by
    rw [hγ (N + 1)]
    have hcast : (((N + 1 : ℕ) : ℝ) + 2) = (N : ℝ) + 3 := by
      push_cast
      ring
    rw [hcast]
    have hs3_pos : 0 < Real.sqrt (N + 3 : ℝ) := by positivity
    field_simp [hL_pos.ne', hN1_pos.ne', hs3_pos.ne']
  have hsum_le : ∑ k ∈ Finset.range (N + 1), γ k ≤ (2 / L) * Real.sqrt (N + 2 : ℝ) := by
    calc ∑ k ∈ Finset.range (N + 1), γ k
        = ∑ k ∈ Finset.range (N + 1), (1 / L) * ((1 : ℝ) / Real.sqrt (k + 2 : ℝ)) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hγ k]
          ring
      _ = (1 / L) * ∑ k ∈ Finset.range (N + 1), (1 : ℝ) / Real.sqrt (k + 2 : ℝ) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (1 / L) * (2 * Real.sqrt (N + 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_inv_sqrt_add_two_le N) (by positivity)
      _ = (2 / L) * Real.sqrt (N + 2 : ℝ) := by ring
  have hterm2 :
      (8 * L ^ 2 * D ^ 2 + 2 * σ_sq) * ((N + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (N + 1), γ k) ≤
        (N + 1 : ℝ)⁻¹ * ((16 * L * D ^ 2 + 4 * σ_sq / L) * Real.sqrt (N + 2 : ℝ)) := by
    have hcoef_nn : 0 ≤ (8 * L ^ 2 * D ^ 2 + 2 * σ_sq) * (N + 1 : ℝ)⁻¹ := by positivity
    have hm := mul_le_mul_of_nonneg_left hsum_le hcoef_nn
    have heq1 :
        (8 * L ^ 2 * D ^ 2 + 2 * σ_sq) * (N + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (N + 1), γ k =
          (8 * L ^ 2 * D ^ 2 + 2 * σ_sq) * ((N + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (N + 1), γ k) := by
      ring
    have heq2 :
        (8 * L ^ 2 * D ^ 2 + 2 * σ_sq) * (N + 1 : ℝ)⁻¹ * ((2 / L) * Real.sqrt (N + 2 : ℝ)) =
          (N + 1 : ℝ)⁻¹ * ((16 * L * D ^ 2 + 4 * σ_sq / L) * Real.sqrt (N + 2 : ℝ)) := by
      field_simp [hL_pos.ne', hN1_pos.ne']
      ring
    rw [heq1, heq2] at hm
    exact hm
  have hterm3 :
      Real.sqrt σ_sq * D / Real.sqrt (N + 1 : ℝ) =
        (N + 1 : ℝ)⁻¹ * (Real.sqrt (N + 1 : ℝ) * Real.sqrt σ_sq * D) := by
    have hs1_pos : 0 < Real.sqrt (N + 1 : ℝ) := Real.sqrt_pos.mpr hN1_pos
    have hs1_sq : Real.sqrt (N + 1 : ℝ) * Real.sqrt (N + 1 : ℝ) = N + 1 :=
      Real.mul_self_sqrt hN1_pos.le
    calc Real.sqrt σ_sq * D / Real.sqrt (N + 1 : ℝ)
        = (Real.sqrt (N + 1 : ℝ) * Real.sqrt (N + 1 : ℝ))⁻¹ *
            (Real.sqrt (N + 1 : ℝ) * Real.sqrt σ_sq * D) := by
          field_simp [hs1_pos.ne']
      _ = (N + 1 : ℝ)⁻¹ * (Real.sqrt (N + 1 : ℝ) * Real.sqrt σ_sq * D) := by
          rw [hs1_sq]
  calc ∫ ω, restrictedGap X X F
        (ergodicAvg (fun k ↦ segExtrap X hne hX.isComplete hconv F_samp γ γ iSeq iSeq
          (fun _ ↦ x0) k ω) N) ∂μ
      ≤ D ^ 2 / (2 * (N + 1 : ℝ) * γ (N + 1)) +
          (8 * L ^ 2 * D ^ 2 + 2 * σ_sq) * ((N + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (N + 1), γ k) +
          Real.sqrt σ_sq * D / Real.sqrt (N + 1 : ℝ) := hmain
    _ ≤ (N + 1 : ℝ)⁻¹ * ((L * D ^ 2 / 2) * Real.sqrt (N + 3 : ℝ)) +
          (N + 1 : ℝ)⁻¹ * ((16 * L * D ^ 2 + 4 * σ_sq / L) * Real.sqrt (N + 2 : ℝ)) +
          (N + 1 : ℝ)⁻¹ * (Real.sqrt (N + 1 : ℝ) * Real.sqrt σ_sq * D) := by linarith
    _ = (N + 1 : ℝ)⁻¹ *
          ((L * D ^ 2 / 2) * Real.sqrt (N + 3 : ℝ) +
            (16 * L * D ^ 2 + 4 * σ_sq / L) * Real.sqrt (N + 2 : ℝ) +
            Real.sqrt (N + 1 : ℝ) * Real.sqrt σ_sq * D) := by ring

end MainTheorems

end Papers.arxiv_2608_06182
