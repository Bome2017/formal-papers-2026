module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Phu-Hoa Pham, Chi-Nguyen Tran, Nguyen Lam
   Phu Quy, Dao Sy Duy Minh, Huynh Trung Kiet, Long Tran-Thanh, "MIST: Reliable Streaming
   Decision Trees for Online Class-Incremental Learning via McDiarmid Bound", arXiv:2605.11617
   (v3), https://arxiv.org/abs/2605.11617. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.BoundedDifferences
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2605_11617.GiniDefs
public import Papers.arxiv_2605_11617.GiniSensitivity

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# McDiarmid Concentration and Operational GapTest Split Criterion

Applies the tight $4/n$ bounded-difference sensitivity of empirical Gini split gain to derive
McDiarmid concentration (`eq:mcdiarmid`), the union bound over $dm$ candidates (`cor:radius`,
`eq:radius`), candidate-threshold count bounds ($m \le K_{\mathrm{local}} - 1$ and $m \le 1$ for
one-hot attributes), and a joint non-vacuity witness on `ℝ × Bool` under standard Lean axioms.

## Main declarations

- `hasBoundedDifferences_giniSplitGain`, `measureReal_abs_giniSplitGain_sub_integral_ge_le`
- `perTailRadius`, `gapTestRadius`, `gapTestRadius_eq_two_mul_perTailRadius`, `exp_radius_eq`
- `measureReal_exists_abs_giniSplitGain_sub_integral_ge_le`,
  `expected_giniSplitGain_lt_of_gapTest_of_abs_le`, `measurableSet_gapTest_event`, `cor_radius`,
  `cor_radius_best_candidate`
- `adjacentMidpoints`, `sketchCandidateThresholds`, `sketchCandidateThresholds_length_le`,
  `sketchCandidateThresholds_length_eq`, `sketchCandidateThresholds_binary_length_le`,
  `sketchCandidateThresholds_binary_eq_half`, `thresholdPred_binary_eq`,
  `cor_radius_threshold_family`
- `cor_radius_nonvacuous`

## Source correspondence

`arXiv:2605.11617v3`:
- `sections/preliminaries.tex:24-31`, `sections/theory.tex:12-20`.
- `sections/framework.tex:17-56`,
  `sections/appendix.tex:1148-1158`.
- `sections/framework.tex:152-160`: candidate-threshold count and binary one-hot bounds.

## Formalization notes

None for the declarations in this module.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Papers.arxiv_2605_11617

/-! ### Bounded differences and McDiarmid concentration -/

section Concentration

/-- Empirical Gini split gain has bounded differences with uniform constants `4 / n`. -/
theorem hasBoundedDifferences_giniSplitGain {n : ℕ} {X C : Type*} [Fintype C] [DecidableEq C]
    (isLeft : X → Bool) :
    ProbabilityTheory.HasBoundedDifferences
      (fun S : Fin n → X × C ↦ giniSplitGain isLeft S) (fun _ : Fin n ↦ 4 / (n : ℝ)) := by
  rw [ProbabilityTheory.hasBoundedDifferences_iff_update]
  intro i S z'
  rw [abs_sub_comm]
  exact abs_giniSplitGain_sub_update_le isLeft S i z'

/-- Two-sided McDiarmid tail inequality for Gini split gain (`c_i = 4 / n`). -/
theorem measureReal_abs_giniSplitGain_sub_integral_ge_le
    {n : ℕ} (hn : 0 < n) {X C : Type*} [Fintype C] [DecidableEq C]
    [MeasurableSpace X] [MeasurableSpace C] [MeasurableSingletonClass C]
    (μ : Fin n → Measure (X × C)) [∀ i, IsProbabilityMeasure (μ i)]
    {isLeft : X → Bool} (hleft : Measurable isLeft) {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi μ).real
        {S : Fin n → X × C |
          ε ≤ |giniSplitGain isLeft S - ∫ S', giniSplitGain isLeft S' ∂Measure.pi μ|} ≤
      2 * Real.exp (-(n : ℝ) * ε ^ 2 / 8) := by
  have hbd := hasBoundedDifferences_giniSplitGain (n := n) (C := C) isLeft
  refine (hbd.measureReal_abs_sub_integral_ge_le μ (measurable_giniSplitGain hleft) hε).trans_eq ?_
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hsum : ∑ _i : Fin n, (4 / (n : ℝ)) ^ 2 = 16 / (n : ℝ) := by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    field_simp [hn0]
    ring
  rw [hsum]
  congr 1
  field_simp [hn0]
  ring

end Concentration

/-! ### Operational per-tail and GapTest confidence radii -/

section Radii

/-- Per-tail McDiarmid confidence radius `η = √(8 * ln(2dm / δ) / n)`. -/
def perTailRadius (n d m : ℕ) (δ : ℝ) : ℝ :=
  Real.sqrt (8 * Real.log (2 * (d : ℝ) * (m : ℝ) / δ) / n)

/-- Definitional unfolding of `perTailRadius`. -/
theorem perTailRadius_def (n d m : ℕ) (δ : ℝ) :
    perTailRadius n d m δ = Real.sqrt (8 * Real.log (2 * (d : ℝ) * (m : ℝ) / δ) / n) := by rfl

/-- `perTailRadius` is nonnegative. -/
theorem perTailRadius_nonneg (n d m : ℕ) (δ : ℝ) : 0 ≤ perTailRadius n d m δ :=
  Real.sqrt_nonneg _

/-- Operational GapTest confidence radius `ε = √(32 * ln(2dm / δ) / n)`. -/
def gapTestRadius (n d m : ℕ) (δ : ℝ) : ℝ :=
  Real.sqrt (32 * Real.log (2 * (d : ℝ) * (m : ℝ) / δ) / n)

/-- Definitional unfolding of `gapTestRadius`. -/
theorem gapTestRadius_def (n d m : ℕ) (δ : ℝ) :
    gapTestRadius n d m δ = Real.sqrt (32 * Real.log (2 * (d : ℝ) * (m : ℝ) / δ) / n) := by rfl

/-- `gapTestRadius` is nonnegative. -/
theorem gapTestRadius_nonneg (n d m : ℕ) (δ : ℝ) : 0 ≤ gapTestRadius n d m δ :=
  Real.sqrt_nonneg _

/-- Unconditionally, `gapTestRadius n d m δ = 2 * perTailRadius n d m δ`. -/
theorem gapTestRadius_eq_two_mul_perTailRadius (n d m : ℕ) (δ : ℝ) :
    gapTestRadius n d m δ = 2 * perTailRadius n d m δ := by
  rw [gapTestRadius_def, perTailRadius_def]
  have hmul : 32 * Real.log (2 * (d : ℝ) * (m : ℝ) / δ) / n =
      (2 : ℝ) ^ 2 * (8 * Real.log (2 * (d : ℝ) * (m : ℝ) / δ) / n) := by ring
  rw [hmul, Real.sqrt_mul (sq_nonneg 2), Real.sqrt_sq (by norm_num)]

/-- Calibration identity: `2 * exp (-n * (perTailRadius n d m δ)^2 / 8) = δ / (d * m)`. -/
theorem exp_radius_eq {n d m : ℕ} {δ : ℝ} (hd : 1 ≤ d) (hm : 1 ≤ m) (hn : 0 < n)
    (hδ0 : 0 < δ) (hδ_le : δ ≤ 2 * (d : ℝ) * (m : ℝ)) :
    2 * Real.exp (-(n : ℝ) * (perTailRadius n d m δ) ^ 2 / 8) = δ / ((d : ℝ) * (m : ℝ)) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h2dm_pos : 0 < 2 * (d : ℝ) * (m : ℝ) := by positivity
  have hlog_nn : 0 ≤ Real.log (2 * (d : ℝ) * (m : ℝ) / δ) :=
    Real.log_nonneg ((one_le_div hδ0).mpr hδ_le)
  rw [perTailRadius_def, Real.sq_sqrt (by positivity)]
  have hexp_arg : -(n : ℝ) * (8 * Real.log (2 * (d : ℝ) * (m : ℝ) / δ) / n) / 8 =
      Real.log (δ / (2 * (d : ℝ) * (m : ℝ))) := by
    have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
    calc -(n : ℝ) * (8 * Real.log (2 * (d : ℝ) * (m : ℝ) / δ) / n) / 8
        = -Real.log (2 * (d : ℝ) * (m : ℝ) / δ) := by field_simp [hn0]
      _ = Real.log ((2 * (d : ℝ) * (m : ℝ) / δ)⁻¹) := (Real.log_inv _).symm
      _ = Real.log (δ / (2 * (d : ℝ) * (m : ℝ))) := by rw [inv_div]
  rw [hexp_arg, Real.exp_log (div_pos hδ0 h2dm_pos)]
  field_simp [hd_pos.ne', hm_pos.ne']

/-- Single-candidate McDiarmid tail bound at `perTailRadius n d m δ`. -/
theorem measureReal_abs_giniSplitGain_sub_integral_ge_radius_le
    {n d m : ℕ} {δ : ℝ} {X C : Type*} [Fintype C] [DecidableEq C]
    [MeasurableSpace X] [MeasurableSpace C] [MeasurableSingletonClass C]
    (μ : Fin n → Measure (X × C)) [∀ i, IsProbabilityMeasure (μ i)]
    {isLeft : X → Bool} (hleft : Measurable isLeft)
    (hn : 0 < n) (hd : 1 ≤ d) (hm : 1 ≤ m) (hδ0 : 0 < δ)
    (hδ_le : δ ≤ 2 * (d : ℝ) * (m : ℝ)) :
    (Measure.pi μ).real
        {S : Fin n → X × C |
          perTailRadius n d m δ ≤
            |giniSplitGain isLeft S - ∫ S', giniSplitGain isLeft S' ∂Measure.pi μ|} ≤
      δ / ((d : ℝ) * (m : ℝ)) :=
  (measureReal_abs_giniSplitGain_sub_integral_ge_le hn μ hleft
    (perTailRadius_nonneg n d m δ)).trans_eq (exp_radius_eq hd hm hn hδ0 hδ_le)

end Radii

/-! ### Uniform union bound and operational GapTest guarantee -/

section GapTest

/-- Uniform concentration bound over a finite candidate split family `cands` of cardinality
at most `d * m`. -/
theorem measureReal_exists_abs_giniSplitGain_sub_integral_ge_le
    {n d m : ℕ} {δ : ℝ} {X C ι : Type*} [Fintype C] [DecidableEq C]
    [MeasurableSpace X] [MeasurableSpace C] [MeasurableSingletonClass C]
    (μ : Fin n → Measure (X × C)) [∀ i, IsProbabilityMeasure (μ i)]
    (cands : Finset ι) (pred : ι → X → Bool) (hpred : ∀ p ∈ cands, Measurable (pred p))
    (hn : 0 < n) (hd : 1 ≤ d) (hm : 1 ≤ m) (hδ0 : 0 < δ)
    (hδ_le : δ ≤ 2 * (d : ℝ) * (m : ℝ)) (hcands : cands.card ≤ d * m) :
    (Measure.pi μ).real
        {S : Fin n → X × C |
          ∃ p ∈ cands, perTailRadius n d m δ ≤
            |giniSplitGain (pred p) S - ∫ S', giniSplitGain (pred p) S' ∂Measure.pi μ|} ≤
      δ := by
  let bad : ι → Set (Fin n → X × C) := fun p ↦
    {S : Fin n → X × C | perTailRadius n d m δ ≤
      |giniSplitGain (pred p) S - ∫ S', giniSplitGain (pred p) S' ∂Measure.pi μ|}
  have hunion : {S : Fin n → X × C | ∃ p ∈ cands, perTailRadius n d m δ ≤
      |giniSplitGain (pred p) S - ∫ S', giniSplitGain (pred p) S' ∂Measure.pi μ|} =
      ⋃ p ∈ cands, bad p := by ext S; simp [bad]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hcard : (cands.card : ℝ) ≤ (d : ℝ) * (m : ℝ) := by exact_mod_cast hcands
  rw [hunion]
  calc (Measure.pi μ).real (⋃ p ∈ cands, bad p)
      ≤ ∑ p ∈ cands, (Measure.pi μ).real (bad p) := measureReal_biUnion_finset_le cands bad
    _ ≤ ∑ _p ∈ cands, δ / ((d : ℝ) * (m : ℝ)) := Finset.sum_le_sum fun p hp ↦
        measureReal_abs_giniSplitGain_sub_integral_ge_radius_le μ (hpred p hp) hn hd hm hδ0 hδ_le
    _ = (cands.card : ℝ) * (δ / ((d : ℝ) * (m : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((d : ℝ) * (m : ℝ)) * (δ / ((d : ℝ) * (m : ℝ))) :=
        mul_le_mul_of_nonneg_right hcard (div_nonneg hδ0.le (mul_pos hd_pos hm_pos).le)
    _ = δ := by field_simp [hd_pos.ne', hm_pos.ne']

/-- Deterministic GapTest implication: per-tail accuracy within `perTailRadius n d m δ` plus a
GapTest margin exceeding `gapTestRadius n d m δ` gives `E[F(p₂)] < E[F(p₁)]`. -/
theorem expected_giniSplitGain_lt_of_gapTest_of_abs_le
    {n d m : ℕ} {δ : ℝ} {X C ι : Type*} [Fintype C] [DecidableEq C]
    [MeasurableSpace X] [MeasurableSpace C]
    (μ : Fin n → Measure (X × C)) (pred : ι → X → Bool) {S : Fin n → X × C} {p₁ p₂ : ι}
    (h₁ : |giniSplitGain (pred p₁) S - ∫ S', giniSplitGain (pred p₁) S' ∂Measure.pi μ| ≤
      perTailRadius n d m δ)
    (h₂ : |giniSplitGain (pred p₂) S - ∫ S', giniSplitGain (pred p₂) S' ∂Measure.pi μ| ≤
      perTailRadius n d m δ)
    (hgap : gapTestRadius n d m δ < giniSplitGain (pred p₁) S - giniSplitGain (pred p₂) S) :
    (∫ S', giniSplitGain (pred p₂) S' ∂Measure.pi μ) <
      (∫ S', giniSplitGain (pred p₁) S' ∂Measure.pi μ) := by
  rw [gapTestRadius_eq_two_mul_perTailRadius] at hgap
  rw [abs_le] at h₁ h₂
  linarith

private lemma measurableSet_badCandidate {n d m : ℕ} {δ : ℝ} {X C : Type*}
    [Fintype C] [DecidableEq C] [MeasurableSpace X] [MeasurableSpace C]
    [MeasurableSingletonClass C] (μ : Fin n → Measure (X × C)) {isLeft : X → Bool}
    (hleft : Measurable isLeft) :
    MeasurableSet {S : Fin n → X × C | perTailRadius n d m δ ≤
      |giniSplitGain isLeft S - ∫ S', giniSplitGain isLeft S' ∂Measure.pi μ|} :=
  measurableSet_Ici.preimage
    (continuous_abs.measurable.comp ((measurable_giniSplitGain hleft).sub measurable_const))

/-- The GapTest event `{S | ∀ p₁ ∈ cands, ∀ p₂ ∈ cands, ...}` is measurable. -/
theorem measurableSet_gapTest_event {n d m : ℕ} {δ : ℝ} {X C ι : Type*}
    [Fintype C] [DecidableEq C] [MeasurableSpace X] [MeasurableSpace C]
    [MeasurableSingletonClass C] (μ : Fin n → Measure (X × C))
    (cands : Finset ι) (pred : ι → X → Bool) (hpred : ∀ p ∈ cands, Measurable (pred p)) :
    MeasurableSet
      {S : Fin n → X × C | ∀ p₁ ∈ cands, ∀ p₂ ∈ cands,
        gapTestRadius n d m δ < giniSplitGain (pred p₁) S - giniSplitGain (pred p₂) S →
          (∫ S', giniSplitGain (pred p₂) S' ∂Measure.pi μ) <
            (∫ S', giniSplitGain (pred p₁) S' ∂Measure.pi μ)} := by
  have heq : {S : Fin n → X × C | ∀ p₁ ∈ cands, ∀ p₂ ∈ cands,
      gapTestRadius n d m δ < giniSplitGain (pred p₁) S - giniSplitGain (pred p₂) S →
        (∫ S', giniSplitGain (pred p₂) S' ∂Measure.pi μ) <
          (∫ S', giniSplitGain (pred p₁) S' ∂Measure.pi μ)} =
      ⋂ p₁ ∈ cands, ⋂ p₂ ∈ cands,
        ({S : Fin n → X × C |
          gapTestRadius n d m δ < giniSplitGain (pred p₁) S - giniSplitGain (pred p₂) S}ᶜ ∪
         {S : Fin n → X × C |
          (∫ S', giniSplitGain (pred p₂) S' ∂Measure.pi μ) <
            (∫ S', giniSplitGain (pred p₁) S' ∂Measure.pi μ)}) := by
    ext S; simp [imp_iff_not_or]
  rw [heq]
  refine Finset.measurableSet_biInter cands fun p₁ hp₁ ↦
    Finset.measurableSet_biInter cands fun p₂ hp₂ ↦ ?_
  have hm_diff : Measurable fun S : Fin n → X × C ↦
      giniSplitGain (pred p₁) S - giniSplitGain (pred p₂) S :=
    (measurable_giniSplitGain (hpred p₁ hp₁)).sub (measurable_giniSplitGain (hpred p₂ hp₂))
  exact (measurableSet_Ioi.preimage hm_diff).compl.union (MeasurableSet.const _)

/-- **Operational McDiarmid Radius (`cor:radius`, `eq:radius`).** Over any finite candidate family
`cands` with `cands.card ≤ d * m`, with probability at least `1 - δ`, every GapTest winner pair
satisfies the true population ordering `E[F(p₂)] < E[F(p₁)]`. -/
theorem cor_radius
    {n d m : ℕ} {δ : ℝ} {X C ι : Type*} [Fintype C] [DecidableEq C]
    [MeasurableSpace X] [MeasurableSpace C] [MeasurableSingletonClass C]
    (μ : Fin n → Measure (X × C)) [∀ i, IsProbabilityMeasure (μ i)]
    (cands : Finset ι) (pred : ι → X → Bool) (hpred : ∀ p ∈ cands, Measurable (pred p))
    (hn : 0 < n) (hd : 1 ≤ d) (hm : 1 ≤ m) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hcands : cands.card ≤ d * m) :
    1 - δ ≤ (Measure.pi μ).real
      {S : Fin n → X × C | ∀ p₁ ∈ cands, ∀ p₂ ∈ cands,
        gapTestRadius n d m δ < giniSplitGain (pred p₁) S - giniSplitGain (pred p₂) S →
          (∫ S', giniSplitGain (pred p₂) S' ∂Measure.pi μ) <
            (∫ S', giniSplitGain (pred p₁) S' ∂Measure.pi μ)} := by
  have hd_real : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hm_real : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hδ_le : δ ≤ 2 * (d : ℝ) * (m : ℝ) := by nlinarith
  let badSet : Set (Fin n → X × C) :=
    {S : Fin n → X × C | ∃ p ∈ cands, perTailRadius n d m δ ≤
      |giniSplitGain (pred p) S - ∫ S', giniSplitGain (pred p) S' ∂Measure.pi μ|}
  have hbad_meas : MeasurableSet badSet := by
    have hunion : badSet = ⋃ p ∈ cands,
        {S : Fin n → X × C | perTailRadius n d m δ ≤
          |giniSplitGain (pred p) S - ∫ S', giniSplitGain (pred p) S' ∂Measure.pi μ|} := by
      ext S; simp [badSet]
    rw [hunion]
    exact Finset.measurableSet_biUnion cands fun p hp ↦ measurableSet_badCandidate μ (hpred p hp)
  have hbad_le : (Measure.pi μ).real badSet ≤ δ :=
    measureReal_exists_abs_giniSplitGain_sub_integral_ge_le μ cands pred hpred hn hd hm hδ0
      hδ_le hcands
  have hcompl : (Measure.pi μ).real badSetᶜ = 1 - (Measure.pi μ).real badSet := by
    rw [measureReal_compl hbad_meas, probReal_univ]
  have hsub : badSetᶜ ⊆ {S : Fin n → X × C | ∀ p₁ ∈ cands, ∀ p₂ ∈ cands,
      gapTestRadius n d m δ < giniSplitGain (pred p₁) S - giniSplitGain (pred p₂) S →
        (∫ S', giniSplitGain (pred p₂) S' ∂Measure.pi μ) <
          (∫ S', giniSplitGain (pred p₁) S' ∂Measure.pi μ)} := by
    intro S hS p₁ hp₁ p₂ hp₂ hgap
    have hgood : ∀ p ∈ cands,
        |giniSplitGain (pred p) S - ∫ S', giniSplitGain (pred p) S' ∂Measure.pi μ| <
          perTailRadius n d m δ := fun p hp ↦ by
      by_contra hnot; exact hS ⟨p, hp, not_lt.mp hnot⟩
    exact expected_giniSplitGain_lt_of_gapTest_of_abs_le μ pred
      (hgood p₁ hp₁).le (hgood p₂ hp₂).le hgap
  linarith [measureReal_mono (μ := Measure.pi μ) hsub]

/-- **Best-candidate Operational McDiarmid Radius (`cor:radius`, `eq:radius`).** With probability at
least `1 - δ`, any candidate whose empirical Gini split gain exceeds every other candidate's gain
by more than `gapTestRadius n d m δ` also strictly beats every other candidate in expected Gini
split gain. -/
theorem cor_radius_best_candidate
    {n d m : ℕ} {δ : ℝ} {X C ι : Type*} [Fintype C] [DecidableEq C]
    [MeasurableSpace X] [MeasurableSpace C] [MeasurableSingletonClass C]
    (μ : Fin n → Measure (X × C)) [∀ i, IsProbabilityMeasure (μ i)]
    (cands : Finset ι) (pred : ι → X → Bool) (hpred : ∀ p ∈ cands, Measurable (pred p))
    (hn : 0 < n) (hd : 1 ≤ d) (hm : 1 ≤ m) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hcands : cands.card ≤ d * m) :
    1 - δ ≤ (Measure.pi μ).real
      {S : Fin n → X × C | ∀ p₁ ∈ cands,
        (∀ p₂ ∈ cands, p₂ ≠ p₁ →
          gapTestRadius n d m δ < giniSplitGain (pred p₁) S - giniSplitGain (pred p₂) S) →
        ∀ p₂ ∈ cands, p₂ ≠ p₁ →
          (∫ S', giniSplitGain (pred p₂) S' ∂Measure.pi μ) <
            (∫ S', giniSplitGain (pred p₁) S' ∂Measure.pi μ)} := by
  exact (cor_radius μ cands pred hpred hn hd hm hδ0 hδ1 hcands).trans
    (measureReal_mono fun S hS p₁ hp₁ hgap p₂ hp₂ hne ↦ hS p₁ hp₁ p₂ hp₂ (hgap p₂ hp₂ hne))

end GapTest

/-! ### Candidate threshold counts from class medians and binary one-hot attributes -/

section CandidateCount

/-- Adjacent midpoints `(a + b) / 2` between consecutive elements of a real list. -/
def adjacentMidpoints : List ℝ → List ℝ
  | [] => []
  | [_] => []
  | a :: b :: xs => ((a + b) / 2) :: adjacentMidpoints (b :: xs)

/-- `adjacentMidpoints` on `[]`. -/
@[simp] theorem adjacentMidpoints_nil : adjacentMidpoints [] = [] := by rfl

/-- `adjacentMidpoints` on a singleton list. -/
@[simp] theorem adjacentMidpoints_singleton (a : ℝ) : adjacentMidpoints [a] = [] := by rfl

/-- `adjacentMidpoints` on two or more elements. -/
@[simp] theorem adjacentMidpoints_cons_cons (a b : ℝ) (xs : List ℝ) :
    adjacentMidpoints (a :: b :: xs) = ((a + b) / 2) :: adjacentMidpoints (b :: xs) := by rfl

/-- Midpoints between `k` sorted values produce `k - 1` candidate thresholds. -/
theorem adjacentMidpoints_length :
    ∀ xs : List ℝ, (adjacentMidpoints xs).length = xs.length - 1
  | [] => by simp
  | [_] => by simp
  | _ :: b :: xs => by
      have ih := adjacentMidpoints_length (b :: xs)
      simp only [adjacentMidpoints_cons_cons, List.length_cons] at ih ⊢
      omega

/-- Adjacent midpoints of a strictly increasing list remain strictly increasing. -/
theorem pairwise_lt_adjacentMidpoints :
    ∀ {xs : List ℝ}, xs.Pairwise (· < ·) → (adjacentMidpoints xs).Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.Pairwise.nil
  | _ :: _ :: [], _ => by simp
  | a :: b :: c :: xs, h => by
      rw [adjacentMidpoints_cons_cons, List.pairwise_cons]
      have hbc : (b :: c :: xs).Pairwise (· < ·) := h.of_cons
      have hab : a < b := (List.pairwise_cons.mp h).1 b List.mem_cons_self
      have hbc_lt : b < c := (List.pairwise_cons.mp hbc).1 c List.mem_cons_self
      have htail := pairwise_lt_adjacentMidpoints hbc
      refine ⟨fun m hm ↦ ?_, htail⟩
      have hge : (b + c) / 2 ≤ m := by
        cases htail with
        | cons hlt _ =>
          rw [adjacentMidpoints_cons_cons, List.mem_cons] at hm
          rcases hm with rfl | hm'
          · exact le_rfl
          · exact (hlt m hm').le
      linarith

/-- Sorted class-median midpoint thresholds from active class set `active` and medians `med`. -/
def sketchCandidateThresholds {C : Type*} (active : Finset C) (med : C → ℝ) : List ℝ :=
  adjacentMidpoints ((active.image med).sort (· ≤ ·))

/-- Definitional unfolding of `sketchCandidateThresholds`. -/
theorem sketchCandidateThresholds_def {C : Type*} (active : Finset C) (med : C → ℝ) :
    sketchCandidateThresholds active med =
      adjacentMidpoints ((active.image med).sort (· ≤ ·)) := by rfl

/-- Midpoint candidate thresholds from `k` active classes satisfy `m ≤ k - 1`. -/
theorem sketchCandidateThresholds_length_le {C : Type*} (active : Finset C) (med : C → ℝ) :
    (sketchCandidateThresholds active med).length ≤ active.card - 1 := by
  rw [sketchCandidateThresholds_def, adjacentMidpoints_length, Finset.length_sort]
  exact Nat.sub_le_sub_right Finset.card_image_le 1

/-- Distinct active class medians produce exactly `k - 1` candidate thresholds. -/
theorem sketchCandidateThresholds_length_eq {C : Type*} (active : Finset C) (med : C → ℝ)
    (hinj : Set.InjOn med active) :
    (sketchCandidateThresholds active med).length = active.card - 1 := by
  rw [sketchCandidateThresholds_def, adjacentMidpoints_length, Finset.length_sort,
    Finset.card_image_of_injOn hinj]

/-- As a `Finset ℝ`, `sketchCandidateThresholds` has cardinality at most `active.card - 1`. -/
theorem card_sketchCandidateThresholds_toFinset_le {C : Type*} (active : Finset C)
    (med : C → ℝ) :
    (sketchCandidateThresholds active med).toFinset.card ≤ active.card - 1 :=
  (List.toFinset_card_le _).trans (sketchCandidateThresholds_length_le active med)

/-- For binary one-hot medians in `{0, 1}`, at most one midpoint threshold is generated. -/
theorem sketchCandidateThresholds_binary_length_le {C : Type*} (active : Finset C) (med : C → ℝ)
    (hbin : ∀ c ∈ active, med c = 0 ∨ med c = 1) :
    (sketchCandidateThresholds active med).length ≤ 1 := by
  rw [sketchCandidateThresholds_def, adjacentMidpoints_length, Finset.length_sort]
  have hsub : active.image med ⊆ ({0, 1} : Finset ℝ) := fun y hy ↦ by
    rcases Finset.mem_image.mp hy with ⟨c, hc, rfl⟩
    rcases hbin c hc with h | h <;> simp [h]
  exact Nat.sub_le_sub_right ((Finset.card_le_card hsub).trans Finset.card_le_two) 1

/-- When both binary class medians `0` and `1` are active, `sketchCandidateThresholds` yields
the single midpoint `[1 / 2]` (`m = 1`). -/
theorem sketchCandidateThresholds_binary_eq_half {C : Type*} (active : Finset C) (med : C → ℝ)
    (himg : active.image med = ({0, 1} : Finset ℝ)) :
    sketchCandidateThresholds active med = [1 / 2] := by
  rw [sketchCandidateThresholds_def, himg]
  have hsort : (({0, 1} : Finset ℝ).sort (· ≤ ·)) = [0, 1] := by
    rw [show ({0, 1} : Finset ℝ) = insert (0 : ℝ) {1} from rfl,
      Finset.sort_insert (· ≤ ·)
        (fun y hy ↦ by simp only [Finset.mem_singleton] at hy; subst hy; norm_num) (by simp),
      Finset.sort_singleton]
  rw [hsort, adjacentMidpoints_cons_cons, adjacentMidpoints_singleton]
  norm_num

/-- Every threshold `v ∈ [0, 1)` on a `{0, 1}`-valued attribute yields the same partition as
`thresholdPred feat (1 / 2)`. -/
theorem thresholdPred_binary_eq {X : Type*} (feat : X → ℝ) (hbin : ∀ x, feat x = 0 ∨ feat x = 1)
    {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v < 1) :
    thresholdPred feat v = thresholdPred feat (1 / 2) := by
  funext x
  rcases hbin x with h0 | h1
  · simp [thresholdPred_apply, h0, hv0]
  · have hnot : ¬ (1 : ℝ) ≤ v := not_le.mpr hv1
    simp [thresholdPred_apply, h1, hnot]; norm_num

/-- `thresholdPred feat v` is measurable whenever `feat : X → ℝ` is measurable. -/
theorem measurable_thresholdPred {X : Type*} [MeasurableSpace X] {feat : X → ℝ}
    (hfeat : Measurable feat) (v : ℝ) : Measurable (thresholdPred feat v) := by
  have heq : thresholdPred feat v = fun x ↦ if feat x ≤ v then true else false := by
    funext x; rw [thresholdPred_apply]; by_cases h : feat x ≤ v <;> simp [h]
  rw [heq]
  exact Measurable.ite (measurableSet_Iic.preimage hfeat) measurable_const measurable_const

/-- Instantiation of `cor_radius` to `d` measurable features with at most `m` thresholds each. -/
theorem cor_radius_threshold_family
    {n d m : ℕ} {δ : ℝ} {X C : Type*} [Fintype C] [DecidableEq C]
    [MeasurableSpace X] [MeasurableSpace C] [MeasurableSingletonClass C]
    (μ : Fin n → Measure (X × C)) [∀ i, IsProbabilityMeasure (μ i)]
    (feat : Fin d → X → ℝ) (hfeat : ∀ j, Measurable (feat j))
    (thresh : Fin d → Finset ℝ) (hthresh : ∀ j, (thresh j).card ≤ m)
    (hn : 0 < n) (hd : 1 ≤ d) (hm : 1 ≤ m) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    let cands : Finset (Σ _ : Fin d, ℝ) := Finset.univ.sigma thresh
    let pred : (Σ _ : Fin d, ℝ) → X → Bool := fun p ↦ thresholdPred (feat p.1) p.2
    1 - δ ≤ (Measure.pi μ).real
      {S : Fin n → X × C | ∀ p₁ ∈ cands, ∀ p₂ ∈ cands,
        gapTestRadius n d m δ < giniSplitGain (pred p₁) S - giniSplitGain (pred p₂) S →
          (∫ S', giniSplitGain (pred p₂) S' ∂Measure.pi μ) <
            (∫ S', giniSplitGain (pred p₁) S' ∂Measure.pi μ)} := by
  dsimp only
  let cands : Finset (Σ _ : Fin d, ℝ) := Finset.univ.sigma thresh
  let pred : (Σ _ : Fin d, ℝ) → X → Bool := fun p ↦ thresholdPred (feat p.1) p.2
  have hcands : cands.card ≤ d * m := by
    calc cands.card = ∑ j : Fin d, (thresh j).card := Finset.card_sigma Finset.univ thresh
      _ ≤ ∑ _j : Fin d, m := Finset.sum_le_sum fun j _ ↦ hthresh j
      _ = d * m := by rw [Finset.sum_const, Finset.card_fin, smul_eq_mul]
  exact cor_radius μ cands pred (fun p _ ↦ measurable_thresholdPred (hfeat p.1) p.2)
    hn hd hm hδ0 hδ1 hcands

end CandidateCount

/-! ### Joint non-vacuity witness -/

section NonVacuity

private def nonvacMeasure : Measure (ℝ × Bool) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac ((0 : ℝ), false) +
    (1 / 2 : ℝ≥0∞) • Measure.dirac ((1 : ℝ), true)

private instance instIsProbabilityMeasureNonvacMeasure : IsProbabilityMeasure nonvacMeasure :=
  ⟨by simp only [nonvacMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, measure_univ, mul_one]; exact ENNReal.add_halves 1⟩

private def nonvacSample : Fin 600 → ℝ × Bool :=
  fun i ↦ if i.val < 300 then ((0 : ℝ), false) else ((1 : ℝ), true)

private lemma giniSplitGain_nonvacSample_zero :
    giniSplitGain (thresholdPred id (1 / 2)) nonvacSample = 1 / 2 := by
  have hL_f : leftClassCount (thresholdPred id (1 / 2)) nonvacSample false = 300 := by
    rw [leftClassCount_def]
    have hfilt : (Finset.univ.filter fun i : Fin 600 ↦
        thresholdPred id (1 / 2) (nonvacSample i).1 = true ∧ (nonvacSample i).2 = false) =
        Finset.univ.map (Fin.castLEEmb (by decide : 300 ≤ 600)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, nonvacSample,
        thresholdPred_apply, id_eq, Finset.mem_map, Fin.castLEEmb_apply, Fin.ext_iff]
      refine ⟨fun h ↦ ?_, fun ⟨j, hj⟩ ↦ by have hi : i.val < 300 := hj ▸ j.isLt; simp [hi]⟩
      by_cases hi : i.val < 300
      · exact ⟨⟨i.val, hi⟩, rfl⟩
      · simp [hi] at h
    rw [hfilt, Finset.card_map, Finset.card_fin]
  have hL_t : leftClassCount (thresholdPred id (1 / 2)) nonvacSample true = 0 := by
    rw [leftClassCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ h; simp only [nonvacSample, thresholdPred_apply, id_eq] at h
    split_ifs at h <;> norm_num at h
  have hR_f : rightClassCount (thresholdPred id (1 / 2)) nonvacSample false = 0 := by
    rw [rightClassCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ h; simp only [nonvacSample, thresholdPred_apply, id_eq] at h
    split_ifs at h <;> norm_num at h
  have hR_t : rightClassCount (thresholdPred id (1 / 2)) nonvacSample true = 300 := by
    have htot := leftTotal_add_rightTotal (thresholdPred id (1 / 2)) nonvacSample
    have hLtot := sum_leftClassCount (thresholdPred id (1 / 2)) nonvacSample
    have hRtot := sum_rightClassCount (thresholdPred id (1 / 2)) nonvacSample
    rw [Fintype.sum_bool, hL_t, hL_f] at hLtot; rw [Fintype.sum_bool, hR_f] at hRtot; omega
  have hC_f : classCount nonvacSample false = 300 := by
    rw [← leftClassCount_add_rightClassCount (thresholdPred id (1 / 2)) nonvacSample, hL_f, hR_f]
  have hC_t : classCount nonvacSample true = 300 := by
    rw [← leftClassCount_add_rightClassCount (thresholdPred id (1 / 2)) nonvacSample, hL_t, hR_t]
  have hmul := nat_mul_giniSplitGain (thresholdPred id (1 / 2)) nonvacSample
  have hsumL : (∑ c : Bool, (leftClassCount (thresholdPred id (1 / 2)) nonvacSample c : ℝ)) =
      300 := by rw [Fintype.sum_bool, hL_t, hL_f]; norm_num
  have hsumR : (∑ c : Bool, (rightClassCount (thresholdPred id (1 / 2)) nonvacSample c : ℝ)) =
      300 := by rw [Fintype.sum_bool, hR_t, hR_f]; norm_num
  have hsumP : (∑ c : Bool, (classCount nonvacSample c : ℝ)) = 600 := by
    rw [Fintype.sum_bool, hC_t, hC_f]; norm_num
  rw [purityTerm_of_sum_ne_zero (by rw [hsumL]; norm_num),
    purityTerm_of_sum_ne_zero (by rw [hsumR]; norm_num),
    purityTerm_of_sum_ne_zero (by rw [hsumP]; norm_num), hsumL, hsumR, hsumP] at hmul
  simp only [Fintype.sum_bool, hL_f, hL_t, hR_f, hR_t, hC_f, hC_t] at hmul
  norm_num at hmul; linarith

private lemma giniSplitGain_const_true {n : ℕ} {X C : Type*} [Fintype C] [DecidableEq C]
    (S : Fin n → X × C) : giniSplitGain (fun _ ↦ true) S = 0 := by
  have hR0 : (fun c : C ↦ (rightClassCount (fun _ : X ↦ true) S c : ℝ)) = 0 := by
    ext c; rw [rightClassCount_def]; simp only [Pi.zero_apply, Nat.cast_eq_zero,
      Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun i _ h ↦ Bool.noConfusion h.1
  rw [giniSplitGain_def, hR0, countGiniGain_zero_right]

private lemma gapTestRadius_600_2_1_quarter_lt : gapTestRadius 600 2 1 (1 / 4) < 1 / 2 := by
  rw [gapTestRadius_def, show (2 * ((2 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) / (1 / 4 : ℝ)) = 16 by norm_num]
  have hexp3 : (16 : ℝ) < Real.exp 3 := by
    have he3 : (27 / 10 : ℝ) ^ 3 < (Real.exp 1) ^ 3 := pow_lt_pow_left₀
      (lt_trans (by norm_num) Real.exp_one_gt_d9) (by norm_num) (by decide)
    rw [← Real.exp_nat_mul] at he3; norm_num at he3 ⊢; linarith
  have hlog : Real.log 16 < 3 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp3
  have hinner : 32 * Real.log 16 / (600 : ℕ) < (2 / 5 : ℝ) ^ 2 := by push_cast; linarith
  have hsqrt : Real.sqrt (32 * Real.log 16 / (600 : ℕ)) < 2 / 5 :=
    (Real.sqrt_lt_sqrt (div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num)))
      (Nat.cast_nonneg _)) hinner).trans_eq (Real.sqrt_sq (by norm_num))
  linarith

/-- **Joint non-vacuity witness for `cor_radius`**: on `X = ℝ`, `C = Bool` with a symmetric
Dirac mixture on `(0, false)` and `(1, true)`, `n = 600`, `d = 2`, `m = 1`, `δ = 1 / 4`, all
hypotheses and the probability bound of `cor_radius` hold, an explicit sample triggers the strict
GapTest, and the population expectation strictly separates the two candidates. -/
theorem cor_radius_nonvacuous :
    let ν : Measure (ℝ × Bool) :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac ((0 : ℝ), false) +
        (1 / 2 : ℝ≥0∞) • Measure.dirac ((1 : ℝ), true)
    let μ : Fin 600 → Measure (ℝ × Bool) := fun _ ↦ ν
    let cands : Finset (Fin 2) := Finset.univ
    let pred : Fin 2 → ℝ → Bool := ![thresholdPred id (1 / 2), fun _ ↦ true]
    (∀ i, IsProbabilityMeasure (μ i)) ∧
      (∀ p ∈ cands, Measurable (pred p)) ∧
      cands.card ≤ 2 * 1 ∧
      1 - (1 / 4 : ℝ) ≤ (Measure.pi μ).real
        {S : Fin 600 → ℝ × Bool | ∀ p₁ ∈ cands, ∀ p₂ ∈ cands,
          gapTestRadius 600 2 1 (1 / 4) <
              giniSplitGain (pred p₁) S - giniSplitGain (pred p₂) S →
            (∫ S', giniSplitGain (pred p₂) S' ∂Measure.pi μ) <
              (∫ S', giniSplitGain (pred p₁) S' ∂Measure.pi μ)} ∧
      (∃ S : Fin 600 → ℝ × Bool,
        gapTestRadius 600 2 1 (1 / 4) <
          giniSplitGain (pred 0) S - giniSplitGain (pred 1) S) ∧
      (∫ S', giniSplitGain (pred 1) S' ∂Measure.pi μ) <
        (∫ S', giniSplitGain (pred 0) S' ∂Measure.pi μ) := by
  dsimp only
  let μ : Fin 600 → Measure (ℝ × Bool) := fun _ ↦ nonvacMeasure
  let cands : Finset (Fin 2) := Finset.univ
  let pred : Fin 2 → ℝ → Bool := ![thresholdPred id (1 / 2), fun _ ↦ true]
  have hprob : ∀ i, IsProbabilityMeasure (μ i) := fun _ ↦ instIsProbabilityMeasureNonvacMeasure
  have hpred : ∀ p ∈ cands, Measurable (pred p) := fun p _ ↦ by
    fin_cases p
    · exact measurable_thresholdPred measurable_id (1 / 2)
    · exact measurable_const
  have hcands : cands.card ≤ 2 * 1 := by simp [cands]
  have hcor := cor_radius (δ := (1 / 4 : ℝ)) μ cands pred hpred (by decide) (by decide)
    (by decide) (by norm_num) (by norm_num) hcands
  have hgap : gapTestRadius 600 2 1 (1 / 4) <
      giniSplitGain (pred 0) nonvacSample - giniSplitGain (pred 1) nonvacSample := by
    have hp0 : pred 0 = thresholdPred id (1 / 2) := rfl
    have hp1 : pred 1 = fun _ ↦ true := rfl
    rw [hp0, hp1, giniSplitGain_nonvacSample_zero, giniSplitGain_const_true, sub_zero]
    exact gapTestRadius_600_2_1_quarter_lt
  have hexp : (∫ S', giniSplitGain (pred 1) S' ∂Measure.pi μ) <
      (∫ S', giniSplitGain (pred 0) S' ∂Measure.pi μ) := by
    have hp1 : pred 1 = fun _ ↦ true := rfl
    rw [show ∫ S', giniSplitGain (pred 1) S' ∂Measure.pi μ = 0 by
      simp [hp1, giniSplitGain_const_true]]
    have hf_int := (hasBoundedDifferences_giniSplitGain (pred 0)).integrable μ
      (measurable_giniSplitGain (hpred 0 (Finset.mem_univ 0)))
    let g : (Fin 600 → ℝ × Bool) → ℝ := Set.indicator {nonvacSample} (fun _ ↦ (1 / 2 : ℝ))
    have hsing : MeasurableSet ({nonvacSample} : Set (Fin 600 → ℝ × Bool)) :=
      measurableSet_singleton nonvacSample
    have hg_le : ∀ S', g S' ≤ giniSplitGain (pred 0) S' := fun S' ↦ by
      by_cases hS' : S' = nonvacSample
      · subst hS'; have hp0 : pred 0 = thresholdPred id (1 / 2) := rfl; dsimp only [g]
        rw [hp0, Set.indicator_of_mem (Set.mem_singleton _), giniSplitGain_nonvacSample_zero]
      · simp [g, hS', giniSplitGain_nonneg]
    have hmeas_pos : 0 < (Measure.pi μ).real {nonvacSample} := by
      have hset : ({nonvacSample} : Set (Fin 600 → ℝ × Bool)) =
          Set.univ.pi fun i ↦ {nonvacSample i} := by ext S'; simp [funext_iff]
      rw [MeasureTheory.measureReal_def, hset, Measure.pi_pi]
      have hfac : ∀ i : Fin 600, μ i {nonvacSample i} = (1 / 2 : ℝ≥0∞) := fun i ↦ by
        dsimp [μ, nonvacSample, nonvacMeasure]
        have hne : ((0 : ℝ), false) ≠ ((1 : ℝ), true) := by simp
        split_ifs
        · simp [Measure.dirac_apply' _ (measurableSet_singleton _), hne.symm]
        · simp [Measure.dirac_apply' _ (measurableSet_singleton _), hne]
      simp only [hfac, Finset.prod_const, Finset.card_fin]
      exact ENNReal.toReal_pos (ENNReal.pow_pos (by norm_num) 600).ne'
        (ENNReal.pow_ne_top (by norm_num))
    have hg_pos : 0 < ∫ S', g S' ∂Measure.pi μ := by
      rw [integral_indicator hsing, setIntegral_const, smul_eq_mul, mul_comm]
      exact mul_pos (by norm_num) hmeas_pos
    exact hg_pos.trans_le
      (integral_mono ((integrable_const (1 / 2 : ℝ)).indicator hsing) hf_int hg_le)
  exact ⟨hprob, hpred, hcands, hcor, ⟨nonvacSample, hgap⟩, hexp⟩

end NonVacuity

end Papers.arxiv_2605_11617
