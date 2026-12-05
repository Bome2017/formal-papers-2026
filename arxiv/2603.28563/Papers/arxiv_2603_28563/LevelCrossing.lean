module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Han Huang, Argyrios Gerogiannis,
   Subhonmesh Bose, Venugopal V. Veeravalli, "Learning Where to Look: UCB-Driven Controlled
   Sensing for Quickest Change Detection", arXiv:2603.28563 (v1),
   https://arxiv.org/abs/2603.28563. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Sequential.WaldIdentity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.Probability.ConditionalExpectation

/-!
# Level-Crossing Expected Hitting-Time Bounds and Asymptotic Window Scaling

This module formalizes the Veeravalli–Fellouris–Moustakides expected level-crossing upper bound
for discrete-time cumulative partial sums with positive conditional drift and bounded conditional
second moments, together with the asymptotic window-ratio scaling lemmas used in the first-order
optimality analysis of windowed UCB-driven quickest change detection procedures.

## Main declarations

* `Papers.arxiv_2603_28563.levelCrossingTime`,
  `Papers.arxiv_2603_28563.levelCrossingTime_def`,
  `Papers.arxiv_2603_28563.isStoppingTime_levelCrossingTime`,
  `Papers.arxiv_2603_28563.levelCrossingTime_le_iff`,
  `Papers.arxiv_2603_28563.levelCrossingTime_eq_top_iff`,
  `Papers.arxiv_2603_28563.one_le_levelCrossingTime`,
  `Papers.arxiv_2603_28563.stoppedValue_partialSumProcess_ge_of_ne_top`,
  `Papers.arxiv_2603_28563.partialSumProcess_lt_of_lt_levelCrossingTime`: first-passage stopping
  time `τ_b = inf {n ≥ 0 : S_n ≥ b}` for cumulative partial sums and its pathwise properties.
* `Papers.arxiv_2603_28563.lintegral_levelCrossingTime_le`,
  `Papers.arxiv_2603_28563.ae_levelCrossingTime_ne_top`,
  `Papers.arxiv_2603_28563.integrable_untopA_levelCrossingTime`,
  `Papers.arxiv_2603_28563.integral_untopA_levelCrossingTime_le`,
  `Papers.arxiv_2603_28563.toReal_lintegral_levelCrossingTime_le`,
  `Papers.arxiv_2603_28563.expected_levelCrossingTime_le`: almost-sure finiteness, `L¹`
  integrability, and the quadratic-overshoot expected hitting-time upper bound
  `E[τ_b] ≤ b / η + 2 * √(M₂ * b) / (η * √η) + M₂ / η ^ 2`.
* `Papers.arxiv_2603_28563.asymptotic_window_delay_bound`,
  `Papers.arxiv_2603_28563.asymptotic_window_delay_eventually`,
  `Papers.arxiv_2603_28563.asymptotic_window_delay_tendsto`: quantitative and filter-limit
  windowed delay scaling as `γ, W → ∞` with `W = o(log γ)`.

## Source correspondence

From `arxiv.tex` (`arXiv:2603.28563v1`):

* Section 3, Appendix A, and Appendix B:
  application of the Veeravalli–Fellouris–Moustakides level-crossing upper bound to the
  window-aggregated log-likelihood-ratio process `Y_i` with drift lower bound
  `η = W * I_A - (C₀ + C_reg * log W)` and conditional second-moment bound `M₂ ≤ W ^ 2 * C₂`,
  followed by the asymptotic scaling `W + W * E[L_b] ≤ (1 + ε) * (log γ / I_A)` when
  `W = o(log γ)`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2603_28563

private lemma natCast_eq_some : ∀ m : ℕ, (m : WithTop ℕ) = WithTop.some m
  | 0 => rfl
  | m + 1 => by rw [Nat.cast_succ, natCast_eq_some m]; rfl

/-! ### First-passage level-crossing stopping time -/

/-- First-passage stopping time `τ_b(ω) = inf {n ≥ 0 : S_n(ω) ≥ b}` for the cumulative partial-sum
process `partialSumProcess Y`. -/
noncomputable def levelCrossingTime {Ω : Type*} (Y : ℕ → Ω → ℝ) (b : ℝ) : Ω → WithTop ℕ :=
  hittingAfter (partialSumProcess Y) (Set.Ici b) 0

/-- Definitional formula for `levelCrossingTime`. -/
theorem levelCrossingTime_def {Ω : Type*} (Y : ℕ → Ω → ℝ) (b : ℝ) :
    levelCrossingTime Y b = hittingAfter (partialSumProcess Y) (Set.Ici b) 0 :=
  rfl

/-- If each increment `Y i` is `𝒢 (i + 1)`-strongly measurable, then `levelCrossingTime Y b` is a
`𝒢`-stopping time. -/
theorem isStoppingTime_levelCrossingTime {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {𝒢 : Filtration ℕ mΩ} {Y : ℕ → Ω → ℝ}
    (hY_meas : ∀ i, StronglyMeasurable[𝒢 (i + 1)] (Y i)) (b : ℝ) :
    IsStoppingTime 𝒢 (levelCrossingTime Y b) :=
  (stronglyAdapted_partialSumProcess hY_meas).adapted.isStoppingTime_hittingAfter
    measurableSet_Ici

/-- `levelCrossingTime Y b ω ≤ n` if and only if `b ≤ partialSumProcess Y k ω` for some
`k ≤ n`. -/
theorem levelCrossingTime_le_iff {Ω : Type*} {Y : ℕ → Ω → ℝ} {b : ℝ} {n : ℕ} {ω : Ω} :
    levelCrossingTime Y b ω ≤ (n : WithTop ℕ) ↔ ∃ k ≤ n, b ≤ partialSumProcess Y k ω := by
  rw [levelCrossingTime_def, natCast_eq_some, hittingAfter_le_iff]
  simp

/-- `levelCrossingTime Y b ω = ⊤` if and only if `partialSumProcess Y n ω < b` for all `n : ℕ`. -/
theorem levelCrossingTime_eq_top_iff {Ω : Type*} {Y : ℕ → Ω → ℝ} {b : ℝ} {ω : Ω} :
    levelCrossingTime Y b ω = ⊤ ↔ ∀ n, partialSumProcess Y n ω < b := by
  rw [levelCrossingTime_def, hittingAfter_eq_top_iff]
  simp

/-- When `0 < b`, `1 ≤ levelCrossingTime Y b ω` everywhere because `partialSumProcess Y 0 = 0`. -/
theorem one_le_levelCrossingTime {Ω : Type*} {Y : ℕ → Ω → ℝ} {b : ℝ} (hb : 0 < b) (ω : Ω) :
    (1 : WithTop ℕ) ≤ levelCrossingTime Y b ω := by
  cases hτ : levelCrossingTime Y b ω with
  | top => exact le_top
  | coe k =>
    obtain _ | k := k
    · have hle0 : levelCrossingTime Y b ω ≤ ((0 : ℕ) : WithTop ℕ) := by rw [hτ]; exact le_rfl
      obtain ⟨j, hj0, hge⟩ := levelCrossingTime_le_iff.mp hle0
      obtain rfl : j = 0 := Nat.le_zero.mp hj0
      rw [partialSumProcess_zero] at hge
      exact absurd hge hb.not_ge
    · exact WithTop.coe_le_coe.mpr (Nat.succ_pos k)

/-- On `{levelCrossingTime Y b ≠ ⊤}`, the stopped partial sum is at least `b`. -/
theorem stoppedValue_partialSumProcess_ge_of_ne_top {Ω : Type*} {Y : ℕ → Ω → ℝ} {b : ℝ} {ω : Ω}
    (hne : levelCrossingTime Y b ω ≠ ⊤) :
    b ≤ stoppedValue (partialSumProcess Y) (levelCrossingTime Y b) ω :=
  hittingAfter_mem_set_of_ne_top hne

/-- Strictly before `levelCrossingTime Y b ω`, `partialSumProcess Y k ω < b`. -/
theorem partialSumProcess_lt_of_lt_levelCrossingTime {Ω : Type*} {Y : ℕ → Ω → ℝ} {b : ℝ}
    {k : ℕ} {ω : Ω} (hk : (k : WithTop ℕ) < levelCrossingTime Y b ω) :
    partialSumProcess Y k ω < b :=
  not_le.mp (notMem_of_lt_hittingAfter hk (Nat.zero_le k))

/-! ### Truncated overshoot and quadratic-drift inequalities -/

private noncomputable def overshootTerm {Ω : Type*} (Y : ℕ → Ω → ℝ) (τ : Ω → WithTop ℕ)
    (ω : Ω) : ℝ :=
  max (Y ((τ ω).untopA - 1) ω) 0 * (if 1 ≤ (τ ω).untopA then (1 : ℝ) else 0)

private lemma overshootTerm_nonneg {Ω : Type*} (Y : ℕ → Ω → ℝ) (τ : Ω → WithTop ℕ) (ω : Ω) :
    0 ≤ overshootTerm Y τ ω :=
  mul_nonneg (le_max_right _ _) (by split_ifs <;> norm_num)

private lemma stoppedValue_le_add_overshootTerm {Ω : Type*} {Y : ℕ → Ω → ℝ} {b : ℝ} (hb : 0 < b)
    (N : ℕ) (ω : Ω) :
    stoppedValue (partialSumProcess Y) (fun ω' ↦ min (levelCrossingTime Y b ω') N) ω ≤
      b + overshootTerm Y (fun ω' ↦ min (levelCrossingTime Y b ω') N) ω := by
  let τN : Ω → WithTop ℕ := fun ω' ↦ min (levelCrossingTime Y b ω') N
  have hτN_ne_top : τN ω ≠ ⊤ :=
    ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right _ _)
  cases h : τN ω with
  | top => exact absurd h hτN_ne_top
  | coe k =>
    have huntop : (τN ω).untopA = k := by rw [h]; rfl
    have hstop : stoppedValue (partialSumProcess Y) τN ω = partialSumProcess Y k ω := by
      change partialSumProcess Y (τN ω).untopA ω = partialSumProcess Y k ω
      rw [huntop]
    change stoppedValue (partialSumProcess Y) τN ω ≤ b + overshootTerm Y τN ω
    rw [hstop]
    cases k with
    | zero =>
      have hO : overshootTerm Y τN ω = 0 := by
        dsimp only [overshootTerm]
        rw [huntop]
        simp
      rw [partialSumProcess_zero, hO, add_zero]
      exact hb.le
    | succ m =>
      have hm_lt_τN : (m : WithTop ℕ) < τN ω := by
        rw [h]
        exact WithTop.coe_lt_coe.mpr (Nat.lt_succ_self m)
      have hm_lt_τ : (m : WithTop ℕ) < levelCrossingTime Y b ω :=
        lt_of_lt_of_le hm_lt_τN (min_le_left _ _)
      have hS_lt : partialSumProcess Y m ω < b :=
        partialSumProcess_lt_of_lt_levelCrossingTime hm_lt_τ
      have hO : overshootTerm Y τN ω = max (Y m ω) 0 := by
        dsimp only [overshootTerm]
        rw [huntop]
        simp
      rw [hO, partialSumProcess_succ]
      exact add_le_add hS_lt.le (le_max_left _ _)

private lemma overshootTerm_sq_le_sum {Ω : Type*} {Y : ℕ → Ω → ℝ} {b : ℝ} (N : ℕ) (ω : Ω) :
    (overshootTerm Y (fun ω' ↦ min (levelCrossingTime Y b ω') N) ω) ^ 2 ≤
      ∑ i ∈ Finset.range N,
        (if (i : WithTop ℕ) < min (levelCrossingTime Y b ω) N then (Y i ω) ^ 2 else 0) := by
  let τN : Ω → WithTop ℕ := fun ω' ↦ min (levelCrossingTime Y b ω') N
  have hτN_le : τN ω ≤ (N : WithTop ℕ) := min_le_right _ _
  have hτN_ne_top : τN ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hτN_le
  have hterm_nonneg : ∀ i ∈ Finset.range N,
      0 ≤ (if (i : WithTop ℕ) < τN ω then (Y i ω) ^ 2 else 0) := by
    intro i _
    split_ifs
    · exact sq_nonneg _
    · exact le_rfl
  cases h : τN ω with
  | top => exact absurd h hτN_ne_top
  | coe k =>
    have huntop : (τN ω).untopA = k := by rw [h]; rfl
    have hk_le : k ≤ N := WithTop.coe_le_coe.mp (h ▸ hτN_le)
    cases k with
    | zero =>
      have hO : overshootTerm Y τN ω = 0 := by
        dsimp only [overshootTerm]
        rw [huntop]
        simp
      change (overshootTerm Y τN ω) ^ 2 ≤
        ∑ i ∈ Finset.range N, (if (i : WithTop ℕ) < τN ω then (Y i ω) ^ 2 else 0)
      rw [hO, sq, mul_zero]
      exact Finset.sum_nonneg hterm_nonneg
    | succ m =>
      have hm_lt_N : m < N := Nat.lt_of_succ_le hk_le
      have hm_lt_τN : (m : WithTop ℕ) < τN ω := by
        rw [h]
        exact WithTop.coe_lt_coe.mpr (Nat.lt_succ_self m)
      have hO : overshootTerm Y τN ω = max (Y m ω) 0 := by
        dsimp only [overshootTerm]
        rw [huntop]
        simp
      have hmax_sq : (max (Y m ω) 0) ^ 2 ≤ (Y m ω) ^ 2 := by
        cases le_total 0 (Y m ω) with
        | inl h0 => simp [max_eq_left h0]
        | inr h0 => simp [max_eq_right h0, sq_nonneg]
      change (overshootTerm Y τN ω) ^ 2 ≤
        ∑ i ∈ Finset.range N, (if (i : WithTop ℕ) < τN ω then (Y i ω) ^ 2 else 0)
      rw [hO]
      refine hmax_sq.trans ?_
      have hsingle := Finset.single_le_sum hterm_nonneg (Finset.mem_range.mpr hm_lt_N)
      rwa [ite_eq_left hm_lt_τN] at hsingle

private lemma overshootTerm_eq_sum_indicator {Ω : Type*} (Y : ℕ → Ω → ℝ) (τN : Ω → WithTop ℕ)
    (N : ℕ) (hbdd : ∀ ω, τN ω ≤ (N : WithTop ℕ)) (ω : Ω) :
    overshootTerm Y τN ω =
      ∑ m ∈ Finset.range N,
        {ω' | (τN ω').untopA = m + 1}.indicator (fun ω' ↦ max (Y m ω') 0) ω := by
  have hne : τN ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (hbdd ω)
  cases h : τN ω with
  | top => exact absurd h hne
  | coe k =>
    have huntop : (τN ω).untopA = k := by rw [h]; rfl
    have hk_le : k ≤ N := WithTop.coe_le_coe.mp (h ▸ hbdd ω)
    cases k with
    | zero =>
      have hO : overshootTerm Y τN ω = 0 := by
        dsimp only [overshootTerm]
        rw [huntop]
        simp
      rw [hO, Finset.sum_eq_zero]
      intro m _
      refine Set.indicator_of_notMem ?_ (fun ω' ↦ max (Y m ω') 0)
      rw [Set.mem_ofPred_eq, huntop]
      exact (Nat.succ_ne_zero m).symm
    | succ m₀ =>
      have hm₀_mem : m₀ ∈ Finset.range N := Finset.mem_range.mpr (Nat.lt_of_succ_le hk_le)
      have hO : overshootTerm Y τN ω = max (Y m₀ ω) 0 := by
        dsimp only [overshootTerm]
        rw [huntop]
        simp
      rw [hO, Finset.sum_eq_single m₀]
      · exact (Set.indicator_of_mem (by rw [Set.mem_ofPred_eq, huntop])
          (fun ω' ↦ max (Y m₀ ω') 0)).symm
      · intro m _ hm_ne
        refine Set.indicator_of_notMem ?_ (fun ω' ↦ max (Y m ω') 0)
        rw [Set.mem_ofPred_eq, huntop]
        exact Nat.succ_inj.ne.mpr hm_ne.symm
      · intro hnot
        exact absurd hm₀_mem hnot

private lemma memLp_overshootTerm {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {𝒢 : Filtration ℕ mΩ} {Y : ℕ → Ω → ℝ}
    (hY_meas : ∀ i, StronglyMeasurable[𝒢 (i + 1)] (Y i))
    (hY_L2 : ∀ i, MemLp (Y i) 2 P) {τN : Ω → WithTop ℕ}
    (hτN : IsStoppingTime 𝒢 τN) (N : ℕ) (hbdd : ∀ ω, τN ω ≤ (N : WithTop ℕ)) :
    MemLp (overshootTerm Y τN) 2 P := by
  have hτN_meas : Measurable τN := (hτN.measurable_of_le hbdd).mono (𝒢.le N) le_rfl
  have heq : overshootTerm Y τN =
      fun ω ↦ ∑ m ∈ Finset.range N,
        {ω' | (τN ω').untopA = m + 1}.indicator (fun ω' ↦ max (Y m ω') 0) ω :=
    funext (overshootTerm_eq_sum_indicator Y τN N hbdd)
  rw [heq]
  refine memLp_finsetSum (Finset.range N) fun m _ ↦ ?_
  have hset : MeasurableSet {ω' | (τN ω').untopA = m + 1} :=
    hτN_meas.untopA (measurableSet_singleton (m + 1))
  have hmax_sm : StronglyMeasurable (fun ω' ↦ max (Y m ω') 0) :=
    ((hY_meas m).mono (𝒢.le (m + 1))).sup stronglyMeasurable_const
  have hmax_L2 : MemLp (fun ω' ↦ max (Y m ω') 0) 2 P := by
    refine (hY_L2 m).of_le hmax_sm.aestronglyMeasurable (Eventually.of_forall fun ω' ↦ ?_)
    cases le_total 0 (Y m ω') with
    | inl h0 => simp [max_eq_left h0, abs_of_nonneg h0]
    | inr h0 => simp [max_eq_right h0, abs_nonneg]
  exact hmax_L2.indicator hset.nullMeasurableSet

private lemma untopA_eq_sum_indicator {Ω : Type*} (τN : Ω → WithTop ℕ) (N : ℕ)
    (hbdd : ∀ ω, τN ω ≤ (N : WithTop ℕ)) (ω : Ω) :
    ((τN ω).untopA : ℝ) =
      ∑ i ∈ Finset.range N, {ω' | (i : WithTop ℕ) < τN ω'}.indicator (fun _ ↦ (1 : ℝ)) ω := by
  have hne : τN ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (hbdd ω)
  cases h : τN ω with
  | top => exact absurd h hne
  | coe k =>
    have hk_le : k ≤ N := WithTop.coe_le_coe.mp (h ▸ hbdd ω)
    change (k : ℝ) = ∑ i ∈ Finset.range N,
      {ω' | (i : WithTop ℕ) < τN ω'}.indicator (fun _ ↦ (1 : ℝ)) ω
    have hsum : (∑ i ∈ Finset.range N,
        {ω' | (i : WithTop ℕ) < τN ω'}.indicator (fun _ ↦ (1 : ℝ)) ω) =
        ∑ i ∈ Finset.range N, (if i < k then (1 : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hik : i < k
      · have hmem : ω ∈ {ω' | (i : WithTop ℕ) < τN ω'} := by
          rw [Set.mem_ofPred_eq, h, natCast_eq_some]
          exact WithTop.coe_lt_coe.mpr hik
        rw [Set.indicator_of_mem hmem, ite_eq_left hik]
      · have hnmem : ω ∉ {ω' | (i : WithTop ℕ) < τN ω'} := by
          rw [Set.mem_ofPred_eq, h, natCast_eq_some, WithTop.coe_lt_coe]
          exact hik
        rw [Set.indicator_of_notMem hnmem, ite_eq_right hik]
    rw [hsum, ← Finset.sum_filter]
    have hfilt : (Finset.range N).filter (· < k) = Finset.range k := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨fun h' ↦ h'.2, fun h' ↦ ⟨lt_of_lt_of_le h' hk_le, h'⟩⟩
    rw [hfilt]
    simp

private lemma integral_untopA_eq_sum_prob {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝒢 : Filtration ℕ mΩ} {τN : Ω → WithTop ℕ}
    (hτN : IsStoppingTime 𝒢 τN) (N : ℕ) (hbdd : ∀ ω, τN ω ≤ (N : WithTop ℕ)) :
    ∫ ω, ((τN ω).untopA : ℝ) ∂P = ∑ i ∈ Finset.range N, P.real {ω | (i : WithTop ℕ) < τN ω} := by
  have heq : (fun ω ↦ ((τN ω).untopA : ℝ)) =
      fun ω ↦ ∑ i ∈ Finset.range N,
        {ω' | (i : WithTop ℕ) < τN ω'}.indicator (fun _ ↦ (1 : ℝ)) ω :=
    funext (untopA_eq_sum_indicator τN N hbdd)
  rw [heq, integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmeas : MeasurableSet {ω | (i : WithTop ℕ) < τN ω} :=
      𝒢.le i _ (hτN.measurableSet_gt i)
    rw [integral_indicator hmeas, setIntegral_const, smul_eq_mul, mul_one]
  · intro i _
    have hmeas : MeasurableSet {ω | (i : WithTop ℕ) < τN ω} :=
      𝒢.le i _ (hτN.measurableSet_gt i)
    exact (integrable_const (1 : ℝ)).indicator hmeas

private lemma sq_integral_le_integral_sq {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : MemLp f 2 P) :
    (∫ ω, f ω ∂P) ^ 2 ≤ ∫ ω, (f ω) ^ 2 ∂P := by
  let c : ℝ := ∫ ω, f ω ∂P
  have hf_int : Integrable f P := hf.integrable one_le_two
  have hf_sq : Integrable (fun ω ↦ (f ω) ^ 2) P := hf.integrable_sq
  have h0 : 0 ≤ ∫ ω, (f ω - c) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hexp : (fun ω ↦ (f ω - c) ^ 2) =
      fun ω ↦ (f ω) ^ 2 - (2 * c * f ω - c ^ 2) := by
    ext ω; ring
  have hlin_int : Integrable (fun ω ↦ 2 * c * f ω - c ^ 2) P :=
    (hf_int.const_mul (2 * c)).sub (integrable_const (c ^ 2))
  rw [hexp, integral_sub hf_sq hlin_int, integral_sub (hf_int.const_mul (2 * c))
    (integrable_const (c ^ 2)), integral_const_mul, integral_const, probReal_univ,
    smul_eq_mul, one_mul] at h0
  change 0 ≤ ∫ ω, (f ω) ^ 2 ∂P - (2 * c * c - c ^ 2) at h0
  linarith

private lemma quadratic_drift_solve {x b η M₂ : ℝ} (hx : 0 ≤ x) (hb : 0 < b) (hη : 0 < η)
    (hM₂ : 0 ≤ M₂) (hineq : η * x ≤ b + Real.sqrt (M₂ * x)) :
    x ≤ b / η + 2 * Real.sqrt (M₂ * b) / (η * Real.sqrt η) + M₂ / η ^ 2 := by
  set s := Real.sqrt x
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg x
  have hs_sq : s ^ 2 = x := Real.sq_sqrt hx
  have hsqrt_M₂x : Real.sqrt (M₂ * x) = Real.sqrt M₂ * s := Real.sqrt_mul hM₂ x
  have hquad : η * s ^ 2 - Real.sqrt M₂ * s ≤ b := by
    rw [hs_sq]
    linarith [hineq, hsqrt_M₂x]
  have hcomp : (2 * η * s - Real.sqrt M₂) ^ 2 ≤ 4 * η * b + M₂ := by
    have hid : (2 * η * s - Real.sqrt M₂) ^ 2 =
        4 * η * (η * s ^ 2 - Real.sqrt M₂ * s) + (Real.sqrt M₂) ^ 2 := by ring
    rw [hid, Real.sq_sqrt hM₂]
    linarith [mul_le_mul_of_nonneg_left hquad (by positivity : (0 : ℝ) ≤ 4 * η)]
  have hsqrt1 : 2 * η * s - Real.sqrt M₂ ≤ Real.sqrt (4 * η * b + M₂) :=
    Real.le_sqrt_of_sq_le hcomp
  have hsqrt2 : Real.sqrt (4 * η * b + M₂) ≤ Real.sqrt (4 * η * b) + Real.sqrt M₂ := by
    have hsq : 4 * η * b + M₂ ≤ (Real.sqrt (4 * η * b) + Real.sqrt M₂) ^ 2 := by
      nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 4 * η * b), Real.sq_sqrt hM₂,
        Real.sqrt_nonneg (4 * η * b), Real.sqrt_nonneg M₂]
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
  have hsqrt4 : Real.sqrt (4 * η * b) = 2 * Real.sqrt (η * b) := by
    have h4 : (4 : ℝ) * η * b = 2 ^ 2 * (η * b) := by ring
    rw [h4, Real.sqrt_mul (sq_nonneg 2), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  have hs_le : s ≤ Real.sqrt (η * b) / η + Real.sqrt M₂ / η := by
    rw [← add_div, le_div_iff₀ hη]
    linarith
  have hx_le : x ≤ (Real.sqrt (η * b) / η + Real.sqrt M₂ / η) ^ 2 := by
    rw [← hs_sq]
    exact pow_le_pow_left₀ hs_nonneg hs_le 2
  have hsq_exp : (Real.sqrt (η * b) / η + Real.sqrt M₂ / η) ^ 2 =
      b / η + 2 * Real.sqrt (M₂ * b) / (η * Real.sqrt η) + M₂ / η ^ 2 := by
    have hη_ne : η ≠ 0 := hη.ne'
    have hsqrtη_pos : 0 < Real.sqrt η := Real.sqrt_pos.mpr hη
    have hsqrtη_ne : Real.sqrt η ≠ 0 := hsqrtη_pos.ne'
    have hsq_ηb : (Real.sqrt (η * b) / η) ^ 2 = b / η := by
      rw [div_pow, Real.sq_sqrt (mul_nonneg hη.le hb.le)]
      field_simp [hη_ne]
    have hsq_M₂ : (Real.sqrt M₂ / η) ^ 2 = M₂ / η ^ 2 := by
      rw [div_pow, Real.sq_sqrt hM₂]
    have hcross : 2 * (Real.sqrt (η * b) / η) * (Real.sqrt M₂ / η) =
        2 * Real.sqrt (M₂ * b) / (η * Real.sqrt η) := by
      have hprod : Real.sqrt (η * b) * Real.sqrt M₂ = Real.sqrt η * Real.sqrt (M₂ * b) := by
        rw [← Real.sqrt_mul (mul_nonneg hη.le hb.le), ← Real.sqrt_mul hη.le]
        congr 1; ring
      have hden : η * η = η * (Real.sqrt η * Real.sqrt η) := by
        rw [Real.mul_self_sqrt hη.le]
      calc 2 * (Real.sqrt (η * b) / η) * (Real.sqrt M₂ / η)
          = 2 * (Real.sqrt (η * b) * Real.sqrt M₂) / (η * η) := by ring
        _ = 2 * (Real.sqrt η * Real.sqrt (M₂ * b)) / (η * (Real.sqrt η * Real.sqrt η)) := by
            rw [hprod, hden]
        _ = (2 * Real.sqrt (M₂ * b)) * Real.sqrt η / ((η * Real.sqrt η) * Real.sqrt η) := by
            ring
        _ = 2 * Real.sqrt (M₂ * b) / (η * Real.sqrt η) :=
            mul_div_mul_right _ _ hsqrtη_ne
    calc (Real.sqrt (η * b) / η + Real.sqrt M₂ / η) ^ 2
        = (Real.sqrt (η * b) / η) ^ 2 + 2 * (Real.sqrt (η * b) / η) * (Real.sqrt M₂ / η) +
            (Real.sqrt M₂ / η) ^ 2 := by ring
      _ = b / η + 2 * Real.sqrt (M₂ * b) / (η * Real.sqrt η) + M₂ / η ^ 2 := by
          rw [hsq_ηb, hcross, hsq_M₂]
  exact hx_le.trans_eq hsq_exp

private lemma integral_untopA_min_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝒢 : Filtration ℕ mΩ} {Y : ℕ → Ω → ℝ} {b η M₂ : ℝ}
    (hb : 0 < b) (hη : 0 < η) (hM₂ : 0 ≤ M₂)
    (hY_meas : ∀ i, StronglyMeasurable[𝒢 (i + 1)] (Y i))
    (hY_L2 : ∀ i, MemLp (Y i) 2 P)
    (hY_drift : ∀ i, (fun _ : Ω ↦ η) ≤ᵐ[P] P[Y i | 𝒢 i])
    (hY_sq : ∀ i, P[fun ω ↦ (Y i ω) ^ 2 | 𝒢 i] ≤ᵐ[P] fun _ ↦ M₂)
    (N : ℕ) :
    ∫ ω, ((min (levelCrossingTime Y b ω) (N : WithTop ℕ)).untopA : ℝ) ∂P ≤
      b / η + 2 * Real.sqrt (M₂ * b) / (η * Real.sqrt η) + M₂ / η ^ 2 := by
  let τ : Ω → WithTop ℕ := levelCrossingTime Y b
  let τN : Ω → WithTop ℕ := fun ω ↦ min (τ ω) (N : WithTop ℕ)
  have hτ : IsStoppingTime 𝒢 τ := isStoppingTime_levelCrossingTime hY_meas b
  have hτN : IsStoppingTime 𝒢 τN := hτ.min_const N
  have hbdd : ∀ ω, τN ω ≤ (N : WithTop ℕ) := fun _ ↦ min_le_right _ _
  have hY_int : ∀ i, Integrable (Y i) P := fun i ↦ (hY_L2 i).integrable one_le_two
  have hsub := submartingale_partialSumProcess_sub_mul hY_meas hY_int hY_drift
  have h0_le : (fun _ : Ω ↦ WithTop.some 0) ≤ τN := by
    intro ω
    cases h : τN ω with
    | top => exact le_top
    | coe k => exact WithTop.coe_le_coe.mpr (Nat.zero_le k)
  have hopt := hsub.expected_stoppedValue_mono (isStoppingTime_const 𝒢 0) hτN h0_le hbdd
  have h0_eq : ∫ ω, stoppedValue (fun n ω' ↦ partialSumProcess Y n ω' - (n : ℝ) * η)
      (fun _ ↦ WithTop.some 0) ω ∂P = 0 := by
    have hpt : ∀ ω, stoppedValue (fun n ω' ↦ partialSumProcess Y n ω' - (n : ℝ) * η)
        (fun _ ↦ WithTop.some 0) ω = 0 := by
      intro ω
      change partialSumProcess Y ((WithTop.some 0).untopA) ω -
        (((WithTop.some 0).untopA : ℕ) : ℝ) * η = 0
      have huntop : (WithTop.some 0).untopA = 0 := rfl
      rw [huntop, partialSumProcess_zero]
      simp
    simp_rw [hpt]
    exact integral_zero _ _
  have hS_int : Integrable (stoppedValue (partialSumProcess Y) τN) P :=
    integrable_stoppedValue ℕ hτN (integrable_partialSumProcess hY_int) hbdd
  have hut_int : Integrable (fun ω ↦ ((τN ω).untopA : ℝ)) P :=
    (hτN.integral_untopA_eq_toReal_lintegral_of_le (P := P) hbdd).1
  have hsplit : stoppedValue (fun n ω' ↦ partialSumProcess Y n ω' - (n : ℝ) * η) τN =
      fun ω ↦ stoppedValue (partialSumProcess Y) τN ω - ((τN ω).untopA : ℝ) * η := rfl
  rw [h0_eq, hsplit, integral_sub hS_int (hut_int.mul_const η), integral_mul_const] at hopt
  have hdrift_le : η * ∫ ω, ((τN ω).untopA : ℝ) ∂P ≤
      ∫ ω, stoppedValue (partialSumProcess Y) τN ω ∂P := by
    linarith
  have hO_L2 : MemLp (overshootTerm Y τN) 2 P :=
    memLp_overshootTerm hY_meas hY_L2 hτN N hbdd
  have hO_int : Integrable (overshootTerm Y τN) P := hO_L2.integrable one_le_two
  have hS_le_bO : ∫ ω, stoppedValue (partialSumProcess Y) τN ω ∂P ≤
      b + ∫ ω, overshootTerm Y τN ω ∂P := by
    calc ∫ ω, stoppedValue (partialSumProcess Y) τN ω ∂P
        ≤ ∫ ω, (b + overshootTerm Y τN ω) ∂P :=
          integral_mono hS_int ((integrable_const b).add hO_int)
            (stoppedValue_le_add_overshootTerm hb N)
      _ = b + ∫ ω, overshootTerm Y τN ω ∂P := by
          rw [integral_add (integrable_const b) hO_int, integral_const, probReal_univ,
            smul_eq_mul, one_mul]
  have hO_sq_le : ∫ ω, (overshootTerm Y τN ω) ^ 2 ∂P ≤
      M₂ * ∫ ω, ((τN ω).untopA : ℝ) ∂P := by
    have hterm_int : ∀ i ∈ Finset.range N,
        Integrable (fun ω ↦ if (i : WithTop ℕ) < τN ω then (Y i ω) ^ 2 else 0) P := by
      intro i _
      have hmeas : MeasurableSet {ω | (i : WithTop ℕ) < τN ω} :=
        𝒢.le i _ (hτN.measurableSet_gt i)
      have heq_ind : (fun ω ↦ if (i : WithTop ℕ) < τN ω then (Y i ω) ^ 2 else 0) =
          {ω | (i : WithTop ℕ) < τN ω}.indicator (fun ω ↦ (Y i ω) ^ 2) := by
        ext ω; simp [Set.indicator]
      rw [heq_ind]
      exact (hY_L2 i).integrable_sq.indicator hmeas
    have hterm_bound : ∀ i ∈ Finset.range N,
        ∫ ω, (if (i : WithTop ℕ) < τN ω then (Y i ω) ^ 2 else 0) ∂P ≤
          M₂ * P.real {ω | (i : WithTop ℕ) < τN ω} := by
      intro i _
      have hmeas : MeasurableSet {ω | (i : WithTop ℕ) < τN ω} :=
        𝒢.le i _ (hτN.measurableSet_gt i)
      have heq_ind : (fun ω ↦ if (i : WithTop ℕ) < τN ω then (Y i ω) ^ 2 else 0) =
          {ω | (i : WithTop ℕ) < τN ω}.indicator (fun ω ↦ (Y i ω) ^ 2) := by
        ext ω; simp [Set.indicator]
      rw [heq_ind, integral_indicator hmeas]
      calc ∫ ω in {ω | (i : WithTop ℕ) < τN ω}, (Y i ω) ^ 2 ∂P
          = ∫ ω in {ω | (i : WithTop ℕ) < τN ω}, P[fun ω' ↦ (Y i ω') ^ 2 | 𝒢 i] ω ∂P :=
            (setIntegral_condExp (𝒢.le i) (hY_L2 i).integrable_sq
              (hτN.measurableSet_gt i)).symm
        _ ≤ ∫ _ in {ω | (i : WithTop ℕ) < τN ω}, M₂ ∂P :=
            setIntegral_mono_ae_restrict integrable_condExp.integrableOn
              (integrableOn_const (measure_ne_top _ _)) (ae_restrict_of_ae (hY_sq i))
        _ = M₂ * P.real {ω | (i : WithTop ℕ) < τN ω} := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
    calc ∫ ω, (overshootTerm Y τN ω) ^ 2 ∂P
        ≤ ∫ ω, ∑ i ∈ Finset.range N,
            (if (i : WithTop ℕ) < τN ω then (Y i ω) ^ 2 else 0) ∂P :=
          integral_mono hO_L2.integrable_sq (integrable_finsetSum _ hterm_int)
            (overshootTerm_sq_le_sum N)
      _ = ∑ i ∈ Finset.range N,
            ∫ ω, (if (i : WithTop ℕ) < τN ω then (Y i ω) ^ 2 else 0) ∂P :=
          integral_finsetSum _ hterm_int
      _ ≤ ∑ i ∈ Finset.range N, M₂ * P.real {ω | (i : WithTop ℕ) < τN ω} :=
          Finset.sum_le_sum hterm_bound
      _ = M₂ * ∑ i ∈ Finset.range N, P.real {ω | (i : WithTop ℕ) < τN ω} := by
          rw [← Finset.mul_sum]
      _ = M₂ * ∫ ω, ((τN ω).untopA : ℝ) ∂P := by
          rw [← integral_untopA_eq_sum_prob hτN N hbdd]
  have hO_le_sqrt : ∫ ω, overshootTerm Y τN ω ∂P ≤
      Real.sqrt (M₂ * ∫ ω, ((τN ω).untopA : ℝ) ∂P) :=
    Real.le_sqrt_of_sq_le ((sq_integral_le_integral_sq hO_L2).trans hO_sq_le)
  have hx_nonneg : 0 ≤ ∫ ω, ((τN ω).untopA : ℝ) ∂P :=
    integral_nonneg fun _ ↦ Nat.cast_nonneg _
  exact quadratic_drift_solve hx_nonneg hb hη hM₂ (hdrift_le.trans (hS_le_bO.trans (by linarith)))

private lemma ofReal_untopA_eq_toENNReal_of_ne_top {t : WithTop ℕ} (ht : t ≠ ⊤) :
    ENNReal.ofReal ((t.untopA : ℕ) : ℝ) = ENat.toENNReal t := by
  cases t with
  | top => exact absurd rfl ht
  | coe k => exact (ENNReal.ofReal_natCast k).trans (ENat.toENNReal_coe k).symm

private lemma lintegral_toENNReal_min_eq_ofReal {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝒢 : Filtration ℕ mΩ}
    {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime 𝒢 τ) (N : ℕ) :
    ∫⁻ ω, ENat.toENNReal (min (τ ω) (N : WithTop ℕ)) ∂P =
      ENNReal.ofReal (∫ ω, ((min (τ ω) (N : WithTop ℕ)).untopA : ℝ) ∂P) := by
  let τN : Ω → WithTop ℕ := fun ω ↦ min (τ ω) (N : WithTop ℕ)
  have hτN : IsStoppingTime 𝒢 τN := hτ.min_const N
  have hbdd : ∀ ω, τN ω ≤ (N : WithTop ℕ) := fun _ ↦ min_le_right _ _
  have hut_int : Integrable (fun ω ↦ ((τN ω).untopA : ℝ)) P :=
    (hτN.integral_untopA_eq_toReal_lintegral_of_le (P := P) hbdd).1
  have hne : ∀ ω, τN ω ≠ ⊤ :=
    fun ω ↦ ne_top_of_le_ne_top WithTop.coe_ne_top (hbdd ω)
  have h1 : ∫⁻ ω, ENat.toENNReal (τN ω) ∂P =
      ∫⁻ ω, ENNReal.ofReal ((τN ω).untopA : ℝ) ∂P :=
    lintegral_congr fun ω ↦ (ofReal_untopA_eq_toENNReal_of_ne_top (hne ω)).symm
  have h2 : ∫⁻ ω, ENNReal.ofReal ((τN ω).untopA : ℝ) ∂P =
      ENNReal.ofReal (∫ ω, ((τN ω).untopA : ℝ) ∂P) :=
    (ofReal_integral_eq_lintegral_ofReal hut_int
      (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)).symm
  exact h1.trans h2

/-! ### Veeravalli–Fellouris–Moustakides level-crossing upper bound -/

section LevelCrossingBound

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝒢 : Filtration ℕ mΩ} {Y : ℕ → Ω → ℝ} {b η M₂ : ℝ}
  (hb : 0 < b) (hη : 0 < η) (hM₂ : 0 ≤ M₂)
  (hY_meas : ∀ i, StronglyMeasurable[𝒢 (i + 1)] (Y i))
  (hY_L2 : ∀ i, MemLp (Y i) 2 P)
  (hY_drift : ∀ i, (fun _ : Ω ↦ η) ≤ᵐ[P] P[Y i | 𝒢 i])
  (hY_sq : ∀ i, P[fun ω ↦ (Y i ω) ^ 2 | 𝒢 i] ≤ᵐ[P] fun _ ↦ M₂)

include hb hη hM₂ hY_meas hY_L2 hY_drift hY_sq

/-- `ℝ≥0∞`-expectation form of the Veeravalli–Fellouris–Moustakides level-crossing upper bound. -/
theorem lintegral_levelCrossingTime_le :
    ∫⁻ ω, ENat.toENNReal (levelCrossingTime Y b ω) ∂P ≤
      ENNReal.ofReal (b / η + 2 * Real.sqrt (M₂ * b) / (η * Real.sqrt η) + M₂ / η ^ 2) := by
  have hτ : IsStoppingTime 𝒢 (levelCrossingTime Y b) := isStoppingTime_levelCrossingTime hY_meas b
  have hN_le : ∀ N : ℕ,
      ∫⁻ ω, ENat.toENNReal (min (levelCrossingTime Y b ω) (N : WithTop ℕ)) ∂P ≤
        ENNReal.ofReal (b / η + 2 * Real.sqrt (M₂ * b) / (η * Real.sqrt η) + M₂ / η ^ 2) := by
    intro N
    rw [lintegral_toENNReal_min_eq_ofReal hτ N]
    exact ENNReal.ofReal_le_ofReal
      (integral_untopA_min_le hb hη hM₂ hY_meas hY_L2 hY_drift hY_sq N)
  exact isClosed_Iic.mem_of_tendsto (hτ.tendsto_lintegral_min_toENNReal P)
    (Eventually.of_forall hN_le)

/-- Under positive conditional drift and bounded conditional second moments, `levelCrossingTime Y b`
is `P`-almost surely finite. -/
theorem ae_levelCrossingTime_ne_top : ∀ᵐ ω ∂P, levelCrossingTime Y b ω ≠ ⊤ := by
  have hτ : IsStoppingTime 𝒢 (levelCrossingTime Y b) := isStoppingTime_levelCrossingTime hY_meas b
  have hfin : ∫⁻ ω, ENat.toENNReal (levelCrossingTime Y b ω) ∂P ≠ ⊤ :=
    ((lintegral_levelCrossingTime_le hb hη hM₂ hY_meas hY_L2 hY_drift hY_sq).trans_lt
      ENNReal.ofReal_lt_top).ne
  exact hτ.ae_ne_top_of_lintegral_toENNReal_ne_top hfin

/-- Under positive conditional drift and bounded conditional second moments, the real-coerced
hitting time `fun ω ↦ ((levelCrossingTime Y b ω).untopA : ℝ)` is `P`-integrable. -/
theorem integrable_untopA_levelCrossingTime :
    Integrable (fun ω ↦ ((levelCrossingTime Y b ω).untopA : ℝ)) P := by
  have hτ : IsStoppingTime 𝒢 (levelCrossingTime Y b) := isStoppingTime_levelCrossingTime hY_meas b
  have hm : Measurable (fun ω ↦ ((levelCrossingTime Y b ω).untopA : ℝ)) :=
    (measurable_of_countable (fun t : WithTop ℕ ↦ ((t.untopA : ℕ) : ℝ))).comp hτ.measurable'
  refine ⟨hm.stronglyMeasurable.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
    (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)).mpr ?_⟩
  rw [lintegral_congr_ae ((ae_levelCrossingTime_ne_top hb hη hM₂ hY_meas hY_L2 hY_drift hY_sq).mono
    fun _ ↦ ofReal_untopA_eq_toENNReal_of_ne_top)]
  exact (lintegral_levelCrossingTime_le hb hη hM₂ hY_meas hY_L2 hY_drift hY_sq).trans_lt
    ENNReal.ofReal_lt_top

/-- **Veeravalli–Fellouris–Moustakides level-crossing upper bound**: for cumulative partial sums
with conditional drift at least `η > 0` and conditional second moment at most `M₂ ≥ 0`,
`E[τ_b] ≤ b / η + 2 * √(M₂ * b) / (η * √η) + M₂ / η ^ 2` for every `b > 0`. -/
theorem integral_untopA_levelCrossingTime_le :
    ∫ ω, ((levelCrossingTime Y b ω).untopA : ℝ) ∂P ≤
      b / η + 2 * Real.sqrt (M₂ * b) / (η * Real.sqrt η) + M₂ / η ^ 2 := by
  have hB_nonneg : 0 ≤ b / η + 2 * Real.sqrt (M₂ * b) / (η * Real.sqrt η) + M₂ / η ^ 2 := by
    positivity
  rw [← ENNReal.ofReal_le_ofReal_iff hB_nonneg,
    ofReal_integral_eq_lintegral_ofReal
      (integrable_untopA_levelCrossingTime hb hη hM₂ hY_meas hY_L2 hY_drift hY_sq)
      (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _),
    lintegral_congr_ae ((ae_levelCrossingTime_ne_top hb hη hM₂ hY_meas hY_L2 hY_drift hY_sq).mono
      fun _ ↦ ofReal_untopA_eq_toENNReal_of_ne_top)]
  exact lintegral_levelCrossingTime_le hb hη hM₂ hY_meas hY_L2 hY_drift hY_sq

/-- `ENNReal.toReal` form of the Veeravalli–Fellouris–Moustakides level-crossing upper bound. -/
theorem toReal_lintegral_levelCrossingTime_le :
    (∫⁻ ω, ENat.toENNReal (levelCrossingTime Y b ω) ∂P).toReal ≤
      b / η + 2 * Real.sqrt (M₂ * b) / (η * Real.sqrt η) + M₂ / η ^ 2 := by
  have hB_nonneg : 0 ≤ b / η + 2 * Real.sqrt (M₂ * b) / (η * Real.sqrt η) + M₂ / η ^ 2 := by
    positivity
  simpa only [ENNReal.toReal_ofReal hB_nonneg] using ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (lintegral_levelCrossingTime_le hb hη hM₂ hY_meas hY_L2 hY_drift hY_sq)

/-- Expected level-crossing time upper bound
`E[τ_b] ≤ b / η + 2 * √(M₂ * b) / (η * √η) + M₂ / η ^ 2`. -/
theorem expected_levelCrossingTime_le :
    ∫ ω, ((levelCrossingTime Y b ω).untopA : ℝ) ∂P ≤
      b / η + 2 * Real.sqrt (M₂ * b) / (η * Real.sqrt η) + M₂ / η ^ 2 :=
  integral_untopA_levelCrossingTime_le hb hη hM₂ hY_meas hY_L2 hY_drift hY_sq

end LevelCrossingBound

/-! ### Asymptotic window-ratio scaling lemmas -/

private lemma log_le_two_sqrt {w : ℝ} (hw : 0 < w) : Real.log w ≤ 2 * Real.sqrt w := by
  have hsq : Real.sqrt w ^ 2 = w := Real.sq_sqrt hw.le
  have hlog : Real.log w = 2 * Real.log (Real.sqrt w) := by
    calc Real.log w = Real.log (Real.sqrt w ^ 2) := by rw [hsq]
      _ = 2 * Real.log (Real.sqrt w) := by rw [Real.log_pow]; norm_num
  have hsub : Real.log (Real.sqrt w) ≤ Real.sqrt w - 1 :=
    Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hw)
  linarith

private lemma drift_lower_bound_of_ge_ceil {I_A C₀ C_reg α w : ℝ}
    (hI : 0 < I_A) (hC₀ : 0 ≤ C₀) (hC_reg : 0 ≤ C_reg) (hα : 0 < α)
    (hw1 : 1 ≤ w) (hw_ceil : ((C₀ + 2 * C_reg) / (α * I_A)) ^ 2 ≤ w) :
    (1 - α) * (w * I_A) ≤ w * I_A - (C₀ + C_reg * Real.log w) := by
  have hw_pos : 0 < w := zero_lt_one.trans_le hw1
  have hsqrt_ge_one : 1 ≤ Real.sqrt w := by
    simpa using Real.sqrt_le_sqrt hw1
  have hK_nonneg : 0 ≤ C₀ + 2 * C_reg := by positivity
  have hαI_pos : 0 < α * I_A := mul_pos hα hI
  have hsqrt_lb : (C₀ + 2 * C_reg) / (α * I_A) ≤ Real.sqrt w := by
    have h1 := Real.sqrt_le_sqrt hw_ceil
    rwa [Real.sqrt_sq (div_nonneg hK_nonneg hαI_pos.le)] at h1
  have hK_le : C₀ + 2 * C_reg ≤ α * I_A * Real.sqrt w := by
    have h1 := (div_le_iff₀ hαI_pos).mp hsqrt_lb
    linarith [h1, mul_comm (Real.sqrt w) (α * I_A)]
  have hlog_le : C₀ + C_reg * Real.log w ≤ (C₀ + 2 * C_reg) * Real.sqrt w := by
    have h1 : C₀ ≤ C₀ * Real.sqrt w := by nlinarith
    have h2 : C_reg * Real.log w ≤ C_reg * (2 * Real.sqrt w) :=
      mul_le_mul_of_nonneg_left (log_le_two_sqrt hw_pos) hC_reg
    linarith
  have hαwI : (C₀ + 2 * C_reg) * Real.sqrt w ≤ α * (w * I_A) := by
    calc (C₀ + 2 * C_reg) * Real.sqrt w
        ≤ (α * I_A * Real.sqrt w) * Real.sqrt w :=
          mul_le_mul_of_nonneg_right hK_le (Real.sqrt_nonneg w)
      _ = α * I_A * (Real.sqrt w * Real.sqrt w) := by ring
      _ = α * (w * I_A) := by rw [Real.mul_self_sqrt hw_pos.le]; ring
  linarith

private lemma window_delay_ratio_core {I_A C₂ ε β δ w b η : ℝ}
    (hI : 0 < I_A) (hC₂ : 0 ≤ C₂) (hβ : 0 < β) (hβ_inv : 1 / β ≤ 1 + ε / 3)
    (hw : 0 < w) (hb : 0 < b) (hη : β * w * I_A ≤ η) (hw_δ : w ≤ δ * b)
    (hδ1 : (I_A + C₂ / (β ^ 2 * I_A)) * δ ≤ ε / 3)
    (hδ2 : (2 * Real.sqrt C₂ / (β * Real.sqrt (β * I_A))) * Real.sqrt δ ≤ ε / 3) :
    w + w * (b / η + 2 * Real.sqrt (w ^ 2 * C₂ * b) / (η * Real.sqrt η) +
      w ^ 2 * C₂ / η ^ 2) ≤ (1 + ε) * (b / I_A) := by
  have hη_pos : 0 < η := lt_of_lt_of_le (by positivity) hη
  have hδ_nonneg : 0 ≤ δ := by
    by_contra hneg
    push Not at hneg
    have hmul : δ * b < 0 := mul_neg_of_neg_of_pos hneg hb
    linarith
  let K₃ : ℝ := 2 * Real.sqrt C₂ / (β * Real.sqrt (β * I_A))
  let K₄ : ℝ := C₂ / (β ^ 2 * I_A)
  have hterm1 : w ≤ (I_A * δ) * (b / I_A) := by
    have heq : (I_A * δ) * (b / I_A) = δ * b := by field_simp [hI.ne']
    linarith [hw_δ, heq]
  have hterm2 : w * (b / η) ≤ (1 + ε / 3) * (b / I_A) := by
    have hdiv : b / η ≤ b / (β * w * I_A) :=
      div_le_div_of_nonneg_left hb.le (by positivity) hη
    have hmul : w * (b / η) ≤ (1 / β) * (b / I_A) := by
      calc w * (b / η) ≤ w * (b / (β * w * I_A)) := mul_le_mul_of_nonneg_left hdiv hw.le
        _ = (1 / β) * (b / I_A) := by field_simp [hw.ne', hβ.ne', hI.ne']
    exact hmul.trans (mul_le_mul_of_nonneg_right hβ_inv (div_nonneg hb.le hI.le))
  have hterm3 : w * (2 * Real.sqrt (w ^ 2 * C₂ * b) / (η * Real.sqrt η)) ≤
      (ε / 3) * (b / I_A) := by
    have hnum : Real.sqrt (w ^ 2 * C₂ * b) = w * (Real.sqrt C₂ * Real.sqrt b) := by
      have hre : w ^ 2 * C₂ * b = w ^ 2 * (C₂ * b) := by ring
      rw [hre, Real.sqrt_mul (sq_nonneg w), Real.sqrt_sq hw.le, Real.sqrt_mul hC₂]
    have hden_le : (β * w * I_A) * Real.sqrt (β * w * I_A) ≤ η * Real.sqrt η :=
      mul_le_mul hη (Real.sqrt_le_sqrt hη) (Real.sqrt_nonneg _) hη_pos.le
    have hden_pos : 0 < (β * w * I_A) * Real.sqrt (β * w * I_A) := by positivity
    have hdiv : 2 * Real.sqrt (w ^ 2 * C₂ * b) / (η * Real.sqrt η) ≤
        2 * (w * (Real.sqrt C₂ * Real.sqrt b)) / ((β * w * I_A) * Real.sqrt (β * w * I_A)) := by
      rw [hnum]
      exact div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
    have hsqrt_bwI : Real.sqrt (β * w * I_A) = Real.sqrt (β * I_A) * Real.sqrt w := by
      have hre : β * w * I_A = (β * I_A) * w := by ring
      rw [hre, Real.sqrt_mul (mul_nonneg hβ.le hI.le)]
    have hw_sqrt : w = Real.sqrt w * Real.sqrt w := (Real.mul_self_sqrt hw.le).symm
    have hsqrt_w_pos : 0 < Real.sqrt w := Real.sqrt_pos.mpr hw
    have hsqrt_βI_pos : 0 < Real.sqrt (β * I_A) := Real.sqrt_pos.mpr (mul_pos hβ hI)
    have hsimp : w * (2 * (w * (Real.sqrt C₂ * Real.sqrt b)) /
        ((β * w * I_A) * Real.sqrt (β * w * I_A))) =
        K₃ * (Real.sqrt w * Real.sqrt b) / I_A := by
      dsimp only [K₃]
      rw [hsqrt_bwI]
      nth_rw 2 [hw_sqrt]
      field_simp [hw.ne', hβ.ne', hI.ne', hsqrt_w_pos.ne', hsqrt_βI_pos.ne']
    have hwb : Real.sqrt w * Real.sqrt b ≤ Real.sqrt δ * b := by
      calc Real.sqrt w * Real.sqrt b
          ≤ Real.sqrt (δ * b) * Real.sqrt b :=
            mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hw_δ) (Real.sqrt_nonneg b)
        _ = Real.sqrt δ * (Real.sqrt b * Real.sqrt b) := by
            rw [Real.sqrt_mul hδ_nonneg]; ring
        _ = Real.sqrt δ * b := by rw [Real.mul_self_sqrt hb.le]
    have hK₃_nonneg : 0 ≤ K₃ := by dsimp only [K₃]; positivity
    calc w * (2 * Real.sqrt (w ^ 2 * C₂ * b) / (η * Real.sqrt η))
        ≤ w * (2 * (w * (Real.sqrt C₂ * Real.sqrt b)) /
            ((β * w * I_A) * Real.sqrt (β * w * I_A))) :=
          mul_le_mul_of_nonneg_left hdiv hw.le
      _ = K₃ * (Real.sqrt w * Real.sqrt b) / I_A := hsimp
      _ ≤ K₃ * (Real.sqrt δ * b) / I_A :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hwb hK₃_nonneg) hI.le
      _ = (K₃ * Real.sqrt δ) * (b / I_A) := by ring
      _ ≤ (ε / 3) * (b / I_A) :=
          mul_le_mul_of_nonneg_right hδ2 (div_nonneg hb.le hI.le)
  have hterm4 : w * (w ^ 2 * C₂ / η ^ 2) ≤ (K₄ * δ) * (b / I_A) := by
    have hη_sq : (β * w * I_A) ^ 2 ≤ η ^ 2 :=
      pow_le_pow_left₀ (by positivity) hη 2
    have hdiv : w ^ 2 * C₂ / η ^ 2 ≤ w ^ 2 * C₂ / (β * w * I_A) ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hη_sq
    have hK₄_nonneg : 0 ≤ K₄ := by dsimp only [K₄]; positivity
    have hsimp : w * (w ^ 2 * C₂ / (β * w * I_A) ^ 2) = K₄ * (w / I_A) := by
      dsimp only [K₄]; field_simp [hw.ne', hβ.ne', hI.ne']
    calc w * (w ^ 2 * C₂ / η ^ 2)
        ≤ w * (w ^ 2 * C₂ / (β * w * I_A) ^ 2) := mul_le_mul_of_nonneg_left hdiv hw.le
      _ = K₄ * (w / I_A) := hsimp
      _ ≤ K₄ * (δ * b / I_A) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hw_δ hI.le) hK₄_nonneg
      _ = (K₄ * δ) * (b / I_A) := by ring
  have hsum14 : (I_A * δ) * (b / I_A) + (K₄ * δ) * (b / I_A) ≤ (ε / 3) * (b / I_A) := by
    have hfac : (I_A * δ) * (b / I_A) + (K₄ * δ) * (b / I_A) =
        ((I_A + K₄) * δ) * (b / I_A) := by ring
    rw [hfac]
    exact mul_le_mul_of_nonneg_right hδ1 (div_nonneg hb.le hI.le)
  calc w + w * (b / η + 2 * Real.sqrt (w ^ 2 * C₂ * b) / (η * Real.sqrt η) +
          w ^ 2 * C₂ / η ^ 2)
      = w + w * (b / η) + w * (2 * Real.sqrt (w ^ 2 * C₂ * b) / (η * Real.sqrt η)) +
          w * (w ^ 2 * C₂ / η ^ 2) := by ring
    _ ≤ (I_A * δ) * (b / I_A) + (1 + ε / 3) * (b / I_A) + (ε / 3) * (b / I_A) +
          (K₄ * δ) * (b / I_A) := by linarith [hterm1, hterm2, hterm3, hterm4]
    _ = ((I_A * δ) * (b / I_A) + (K₄ * δ) * (b / I_A)) +
          (1 + ε / 3) * (b / I_A) + (ε / 3) * (b / I_A) := by ring
    _ ≤ (ε / 3) * (b / I_A) + (1 + ε / 3) * (b / I_A) + (ε / 3) * (b / I_A) := by
          linarith [hsum14]
    _ = (1 + ε) * (b / I_A) := by ring

/-- Quantitative window-ratio scaling bound: for every `ε > 0`, there exist `W₀ ≥ 2` and `δ > 0`
such that whenever `W ≥ W₀`, `γ > 1`, and `W ≤ δ * log γ`, the drift lower bound
`η = W * I_A - (C₀ + C_reg * log W)` is strictly positive and
`W + W * (b / η + 2 * √(M₂ * b) / (η * √η) + M₂ / η ^ 2) ≤ (1 + ε) * (b / I_A)` for `b = log γ`
and `M₂ = W ^ 2 * C₂`. -/
theorem asymptotic_window_delay_bound {I_A C₀ C_reg C₂ ε : ℝ}
    (hI : 0 < I_A) (hC₀ : 0 ≤ C₀) (hC_reg : 0 ≤ C_reg) (hC₂ : 0 ≤ C₂) (hε : 0 < ε) :
    ∃ W₀ : ℕ, 2 ≤ W₀ ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ W : ℕ, W₀ ≤ W → ∀ γ : ℝ, 1 < γ → (W : ℝ) ≤ δ * Real.log γ →
        0 < (W : ℝ) * I_A - (C₀ + C_reg * Real.log (W : ℝ)) ∧
        let b := Real.log γ
        let η := (W : ℝ) * I_A - (C₀ + C_reg * Real.log (W : ℝ))
        let M₂ := (W : ℝ) ^ 2 * C₂
        (W : ℝ) + (W : ℝ) * (b / η + 2 * Real.sqrt (M₂ * b) / (η * Real.sqrt η) + M₂ / η ^ 2) ≤
          (1 + ε) * (b / I_A) := by
  let α : ℝ := ε / (3 + ε)
  let β : ℝ := 1 - α
  have hα_pos : 0 < α := by positivity
  have hβ_eq : β = 3 / (3 + ε) := by dsimp only [β, α]; field_simp; ring
  have hβ_pos : 0 < β := by rw [hβ_eq]; positivity
  have hβ_inv : 1 / β ≤ 1 + ε / 3 := by
    rw [hβ_eq]
    have heq : 1 / (3 / (3 + ε)) = 1 + ε / 3 := by field_simp
    exact heq.le
  let W₀ : ℕ := max 2 (Nat.ceil (((C₀ + 2 * C_reg) / (α * I_A)) ^ 2))
  have hW₀_ge2 : 2 ≤ W₀ := le_max_left 2 _
  let K₃ : ℝ := 2 * Real.sqrt C₂ / (β * Real.sqrt (β * I_A))
  let K₄ : ℝ := C₂ / (β ^ 2 * I_A)
  have hK₃_nonneg : 0 ≤ K₃ := by dsimp only [K₃]; positivity
  have hK₄_nonneg : 0 ≤ K₄ := by dsimp only [K₄]; positivity
  let δ : ℝ := min (ε / (3 * (I_A + K₄))) ((ε / (3 * (K₃ + 1))) ^ 2)
  have hδ_pos : 0 < δ := by
    refine lt_min ?_ ?_
    · positivity
    · exact sq_pos_of_pos (by positivity)
  refine ⟨W₀, hW₀_ge2, δ, hδ_pos, fun W hW γ hγ hw_δ ↦ ?_⟩
  have hw2 : (2 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW₀_ge2.trans hW
  have hw1 : (1 : ℝ) ≤ (W : ℝ) := by linarith
  have hw_pos : 0 < (W : ℝ) := by linarith
  have hb_pos : 0 < Real.log γ := Real.log_pos hγ
  have hw_ceil : ((C₀ + 2 * C_reg) / (α * I_A)) ^ 2 ≤ (W : ℝ) := by
    have h1 : ((C₀ + 2 * C_reg) / (α * I_A)) ^ 2 ≤
        (Nat.ceil (((C₀ + 2 * C_reg) / (α * I_A)) ^ 2) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (((C₀ + 2 * C_reg) / (α * I_A)) ^ 2) : ℝ) ≤ (W₀ : ℝ) := by
      exact_mod_cast le_max_right 2 _
    have h3 : (W₀ : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW
    linarith
  have hη_ge : β * (W : ℝ) * I_A ≤ (W : ℝ) * I_A - (C₀ + C_reg * Real.log (W : ℝ)) := by
    have h1 := drift_lower_bound_of_ge_ceil hI hC₀ hC_reg hα_pos hw1 hw_ceil
    dsimp only [β]
    linarith
  have hη_pos : 0 < (W : ℝ) * I_A - (C₀ + C_reg * Real.log (W : ℝ)) :=
    lt_of_lt_of_le (by positivity) hη_ge
  refine ⟨hη_pos, ?_⟩
  have hδ1 : (I_A + K₄) * δ ≤ ε / 3 := by
    have hmin : δ ≤ ε / (3 * (I_A + K₄)) := min_le_left _ _
    have hpos : 0 < I_A + K₄ := by positivity
    calc (I_A + K₄) * δ ≤ (I_A + K₄) * (ε / (3 * (I_A + K₄))) :=
          mul_le_mul_of_nonneg_left hmin hpos.le
      _ = ε / 3 := by field_simp [hpos.ne']
  have hδ2 : K₃ * Real.sqrt δ ≤ ε / 3 := by
    have hmin : δ ≤ (ε / (3 * (K₃ + 1))) ^ 2 := min_le_right _ _
    have hsqrt : Real.sqrt δ ≤ ε / (3 * (K₃ + 1)) := by
      have h1 := Real.sqrt_le_sqrt hmin
      rwa [Real.sqrt_sq (by positivity)] at h1
    calc K₃ * Real.sqrt δ ≤ (K₃ + 1) * Real.sqrt δ := by nlinarith [Real.sqrt_nonneg δ]
      _ ≤ (K₃ + 1) * (ε / (3 * (K₃ + 1))) :=
          mul_le_mul_of_nonneg_left hsqrt (by positivity)
      _ = ε / 3 := by field_simp [(by positivity : K₃ + 1 ≠ 0)]
  exact window_delay_ratio_core hI hC₂ hβ_pos hβ_inv hw_pos hb_pos hη_ge hw_δ hδ1 hδ2

/-- Filter-limit window-ratio scaling: along any filter `l` where `γ n → ∞`, `W n → ∞`, and
`W n / log (γ n) → 0`, eventually `0 < η n` and the ratio of the level-crossing upper bound to
`log (γ n) / I_A` is at most `1 + ε` for every `ε > 0`. -/
theorem asymptotic_window_delay_eventually {ι : Type*} {l : Filter ι} {γ : ι → ℝ} {W : ι → ℕ}
    {I_A C₀ C_reg C₂ ε : ℝ}
    (hI : 0 < I_A) (hC₀ : 0 ≤ C₀) (hC_reg : 0 ≤ C_reg) (hC₂ : 0 ≤ C₂) (hε : 0 < ε)
    (hγ : Tendsto γ l atTop)
    (hW : Tendsto (fun n ↦ (W n : ℝ)) l atTop)
    (hW_ratio : Tendsto (fun n ↦ (W n : ℝ) / Real.log (γ n)) l (𝓝 0)) :
    ∀ᶠ n in l,
      let b := Real.log (γ n)
      let η := (W n : ℝ) * I_A - (C₀ + C_reg * Real.log (W n : ℝ))
      let M₂ := (W n : ℝ) ^ 2 * C₂
      0 < η ∧
      ((W n : ℝ) + (W n : ℝ) *
        (b / η + 2 * Real.sqrt (M₂ * b) / (η * Real.sqrt η) + M₂ / η ^ 2)) /
        (b / I_A) ≤ 1 + ε := by
  obtain ⟨W₀, _, δ, hδ, hbound⟩ := asymptotic_window_delay_bound hI hC₀ hC_reg hC₂ hε
  have hev_W : ∀ᶠ n in l, W₀ ≤ W n := by
    filter_upwards [hW.eventually (eventually_ge_atTop (W₀ : ℝ))] with n hn
    exact Nat.cast_le.mp hn
  have hev_γ : ∀ᶠ n in l, 1 < γ n := hγ.eventually (eventually_gt_atTop 1)
  have hev_ratio : ∀ᶠ n in l, (W n : ℝ) / Real.log (γ n) < δ :=
    (tendsto_order.mp hW_ratio).2 δ hδ
  filter_upwards [hev_W, hev_γ, hev_ratio] with n hWn hγn hratio_n
  have hb_pos : 0 < Real.log (γ n) := Real.log_pos hγn
  have hw_δ : (W n : ℝ) ≤ δ * Real.log (γ n) := ((div_lt_iff₀ hb_pos).mp hratio_n).le
  obtain ⟨hη_pos, hle⟩ := hbound (W n) hWn (γ n) hγn hw_δ
  refine ⟨hη_pos, ?_⟩
  exact (div_le_iff₀ (div_pos hb_pos hI)).mpr hle

/-- Exact asymptotic ratio limit: along any filter `l` where `γ n → ∞`, `W n → ∞`, and
`W n / log (γ n) → 0`, the ratio of the level-crossing delay bound to `log (γ n) / I_A`
converges to `1`. -/
theorem asymptotic_window_delay_tendsto {ι : Type*} {l : Filter ι} {γ : ι → ℝ} {W : ι → ℕ}
    {I_A C₀ C_reg C₂ : ℝ}
    (hI : 0 < I_A) (hC₀ : 0 ≤ C₀) (hC_reg : 0 ≤ C_reg) (hC₂ : 0 ≤ C₂)
    (hγ : Tendsto γ l atTop)
    (hW : Tendsto (fun n ↦ (W n : ℝ)) l atTop)
    (hW_ratio : Tendsto (fun n ↦ (W n : ℝ) / Real.log (γ n)) l (𝓝 0)) :
    Tendsto (fun n ↦
      let b := Real.log (γ n)
      let η := (W n : ℝ) * I_A - (C₀ + C_reg * Real.log (W n : ℝ))
      let M₂ := (W n : ℝ) ^ 2 * C₂
      ((W n : ℝ) + (W n : ℝ) *
        (b / η + 2 * Real.sqrt (M₂ * b) / (η * Real.sqrt η) + M₂ / η ^ 2)) /
        (b / I_A)) l (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hev_upper := asymptotic_window_delay_eventually hI hC₀ hC_reg hC₂ (half_pos hε)
    hγ hW hW_ratio
  have hev_W1 : ∀ᶠ n in l, (1 : ℝ) ≤ (W n : ℝ) := hW.eventually (eventually_ge_atTop (1 : ℝ))
  have hev_γ : ∀ᶠ n in l, 1 < γ n := hγ.eventually (eventually_gt_atTop 1)
  filter_upwards [hev_upper, hev_W1, hev_γ] with n ⟨hη_pos, hupper⟩ hw1 hγn
  have hw_pos : 0 < (W n : ℝ) := zero_lt_one.trans_le hw1
  have hb_pos : 0 < Real.log (γ n) := Real.log_pos hγn
  have hlogW_nonneg : 0 ≤ Real.log (W n : ℝ) := Real.log_nonneg hw1
  have hη_le : (W n : ℝ) * I_A - (C₀ + C_reg * Real.log (W n : ℝ)) ≤ (W n : ℝ) * I_A := by
    nlinarith
  set b := Real.log (γ n)
  set η := (W n : ℝ) * I_A - (C₀ + C_reg * Real.log (W n : ℝ))
  set M₂ := (W n : ℝ) ^ 2 * C₂
  have hdiv_ge : b / ((W n : ℝ) * I_A) ≤ b / η :=
    div_le_div_of_nonneg_left hb_pos.le hη_pos hη_le
  have hterm_ge : b / I_A ≤ (W n : ℝ) * (b / η) := by
    calc b / I_A = (W n : ℝ) * (b / ((W n : ℝ) * I_A)) := by field_simp [hw_pos.ne', hI.ne']
      _ ≤ (W n : ℝ) * (b / η) := mul_le_mul_of_nonneg_left hdiv_ge hw_pos.le
  have hM₂_nonneg : 0 ≤ M₂ := by dsimp only [M₂]; positivity
  have hextra_nonneg : 0 ≤ (W n : ℝ) +
      (W n : ℝ) * (2 * Real.sqrt (M₂ * b) / (η * Real.sqrt η) + M₂ / η ^ 2) := by
    positivity
  have hnum_ge : b / I_A ≤ (W n : ℝ) +
      (W n : ℝ) * (b / η + 2 * Real.sqrt (M₂ * b) / (η * Real.sqrt η) + M₂ / η ^ 2) := by
    linarith [hterm_ge, hextra_nonneg]
  have hlower : 1 ≤ ((W n : ℝ) +
      (W n : ℝ) * (b / η + 2 * Real.sqrt (M₂ * b) / (η * Real.sqrt η) + M₂ / η ^ 2)) /
      (b / I_A) :=
    (one_le_div (div_pos hb_pos hI)).mpr hnum_ge
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlower)]
  linarith

end Papers.arxiv_2603_28563
