module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liyan Xie, Martina Cardone, "Quickest
   Change Detection in Parametric Models With 1-Bit Measurements", arXiv:2608.18391 (v1),
   https://arxiv.org/abs/2608.18391. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ENat.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.ProductMeasure
public import PaperLib.Statistics.Sequential.InformationBound
public import PaperLib.Statistics.Sequential.WaldIdentity

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Independence.InfinitePi

/-!
# Parametric 1-Bit Quickest Change Detection Setup and Metrics

This module formalizes the 1-bit quantized change-point detection setup, binary KL quantities,
adaptive quantization policies, filtered product probability spaces, and performance metrics
(ARL and Lorden WADD) from Liyan Xie and Martina Cardone,
*Quickest Change Detection in Parametric Models With 1-Bit Measurements* (`arXiv:2608.18391v1`).

## Main declarations

- `Papers.arxiv_2608_18391.quantize1Bit`, `Papers.arxiv_2608_18391.bitProb`,
  `Papers.arxiv_2608_18391.klDistance`, `Papers.arxiv_2608_18391.oneBitKL`,
  `Papers.arxiv_2608_18391.maxOneBitKL`: 1-bit quantization, induced binary law, KL
  divergences, and maximal 1-bit KL information.
- `Papers.arxiv_2608_18391.QuantizationPolicy`, `Papers.arxiv_2608_18391.bitPrefix`,
  `Papers.arxiv_2608_18391.threshSeq`, `Papers.arxiv_2608_18391.bitSeq`,
  `Papers.arxiv_2608_18391.bitFiltration`: adaptive quantization policies and their
  generated binary filtrations.
- `Papers.arxiv_2608_18391.changeMeasure`, `Papers.arxiv_2608_18391.preChangeMeasure`,
  `Papers.arxiv_2608_18391.arl`, `Papers.arxiv_2608_18391.condDelay`,
  `Papers.arxiv_2608_18391.wadd`: pre-change and change-point product laws, ARL, and WADD.
- `Papers.arxiv_2608_18391.condExp_bitSeq_fn_infinitePi`: step-conditional expectation formula
  for functions of `(threshSeq π n ω, bitSeq π n ω)` given `bitFiltration π n`.

## Source correspondence

From `ITW_Final_Final.tex` (`arXiv:2608.18391v1`):

- Section `sec:setup` (`eq:data_model`, `eq:1bit`, `eq:pB`, `eq:KL`, `eq:optCUSUM`):
  `quantize1Bit`, `bitProb`, `oneBitKL`, `maxOneBitKL`, `QuantizationPolicy`, `changeMeasure`,
  `preChangeMeasure`, `arl`, `wadd`.
- Section `sec:MainResult` (`eq:D`): `klDistance`.

## Formalization notes

None in this setup module; see `Papers/arxiv_2608_18391/README.md` (`## Formalization Notes`)
for `lem:worst-case`.
-/

public section

open Filter Function InformationTheory MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2608_18391

/-! ### 1. 1-bit quantization, binary distribution, and KL divergence -/

/-- The 1-bit sign quantizer returning `1` if `x ≤ τ` and `-1` if `x > τ`. -/
noncomputable def quantize1Bit (x τ : ℝ) : ℤ :=
  if x ≤ τ then 1 else -1

/-- Definitional formula for `quantize1Bit`. -/
theorem quantize1Bit_def (x τ : ℝ) :
    quantize1Bit x τ = if x ≤ τ then 1 else -1 := (rfl)

@[simp]
theorem quantize1Bit_eq_one_iff {x τ : ℝ} : quantize1Bit x τ = 1 ↔ x ≤ τ := by
  rw [quantize1Bit_def]
  split_ifs with h
  · simp [h]
  · simp [h]

@[simp]
theorem quantize1Bit_eq_neg_one_iff {x τ : ℝ} : quantize1Bit x τ = -1 ↔ τ < x := by
  rw [quantize1Bit_def]
  split_ifs with h
  · exact ⟨by norm_num, fun hlt ↦ (h.not_gt hlt).elim⟩
  · exact ⟨fun _ ↦ lt_of_not_ge h, fun _ ↦ rfl⟩

theorem quantize1Bit_eq_one_or_neg_one (x τ : ℝ) :
    quantize1Bit x τ = 1 ∨ quantize1Bit x τ = -1 := by
  rw [quantize1Bit_def]
  split_ifs <;> simp

theorem measurable_quantize1Bit_const (τ : ℝ) :
    Measurable (fun x : ℝ ↦ quantize1Bit x τ) := by
  simp_rw [quantize1Bit_def]
  exact Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const
    measurable_const

theorem measurable_quantize1Bit_prod :
    Measurable (Function.uncurry quantize1Bit) := by
  have h : Function.uncurry quantize1Bit =
      fun p : ℝ × ℝ ↦ if p.1 ≤ p.2 then (1 : ℤ) else -1 := by
    ext ⟨x, τ⟩; exact quantize1Bit_def x τ
  rw [h]
  exact Measurable.ite (measurableSet_le measurable_fst measurable_snd) measurable_const
    measurable_const

/-- Probability `p_B(b; θ, τ)` of observing bit `b ∈ {1, -1}` under `P_X θ` and threshold `τ`,
equal to `cdf (P_X θ) τ` at `b = 1` and `1 - cdf (P_X θ) τ` at `b = -1` (and `0` otherwise). -/
noncomputable def bitProb (P_X : ℝ → Measure ℝ) (b : ℤ) (θ τ : ℝ) : ℝ :=
  if b = 1 then cdf (P_X θ) τ else if b = -1 then 1 - cdf (P_X θ) τ else 0

theorem bitProb_def (P_X : ℝ → Measure ℝ) (b : ℤ) (θ τ : ℝ) :
    bitProb P_X b θ τ =
      if b = 1 then cdf (P_X θ) τ else if b = -1 then 1 - cdf (P_X θ) τ else 0 := (rfl)

@[simp]
theorem bitProb_one (P_X : ℝ → Measure ℝ) (θ τ : ℝ) :
    bitProb P_X 1 θ τ = cdf (P_X θ) τ := by
  rw [bitProb_def]; simp

@[simp]
theorem bitProb_neg_one (P_X : ℝ → Measure ℝ) (θ τ : ℝ) :
    bitProb P_X (-1) θ τ = 1 - cdf (P_X θ) τ := by
  rw [bitProb_def]; simp

theorem bitProb_of_ne {P_X : ℝ → Measure ℝ} {b : ℤ} (hb1 : b ≠ 1) (hb2 : b ≠ -1) (θ τ : ℝ) :
    bitProb P_X b θ τ = 0 := by
  rw [bitProb_def]; simp [hb1, hb2]

theorem bitProb_nonneg (P_X : ℝ → Measure ℝ) (b : ℤ) (θ τ : ℝ) :
    0 ≤ bitProb P_X b θ τ := by
  rw [bitProb_def]
  split_ifs
  · exact cdf_nonneg (P_X θ) τ
  · exact sub_nonneg.mpr (cdf_le_one (P_X θ) τ)
  · exact le_rfl

theorem bitProb_le_one (P_X : ℝ → Measure ℝ) (b : ℤ) (θ τ : ℝ) :
    bitProb P_X b θ τ ≤ 1 := by
  rw [bitProb_def]
  split_ifs
  · exact cdf_le_one (P_X θ) τ
  · exact sub_le_self 1 (cdf_nonneg (P_X θ) τ)
  · exact zero_le_one

theorem sum_bitProb_eq_one (P_X : ℝ → Measure ℝ) (θ τ : ℝ) :
    ∑ b ∈ ({1, -1} : Finset ℤ), bitProb P_X b θ τ = 1 := by
  rw [Finset.sum_pair (by norm_num), bitProb_one, bitProb_neg_one]; ring

theorem bitProb_one_eq_measureReal (P_X : ℝ → Measure ℝ) (θ τ : ℝ)
    [IsProbabilityMeasure (P_X θ)] :
    bitProb P_X 1 θ τ = (P_X θ).real (Set.Iic τ) := by
  rw [bitProb_one, cdf_eq_real]

theorem bitProb_neg_one_eq_measureReal (P_X : ℝ → Measure ℝ) (θ τ : ℝ)
    [IsProbabilityMeasure (P_X θ)] :
    bitProb P_X (-1) θ τ = (P_X θ).real (Set.Ioi τ) := by
  rw [bitProb_neg_one, cdf_eq_real]
  have hcompl : (Set.Iic τ)ᶜ = Set.Ioi τ := Set.compl_Iic
  rw [← hcompl, measureReal_compl measurableSet_Iic, probReal_univ]

/-- The 1-bit KL divergence `D(θ, u; τ) = KL(p_B(·; θ, τ) ‖ p_B(·; u, τ))` between two
post-change parameter values `θ` and `u` at threshold `τ`. -/
noncomputable def klDistance (P_X : ℝ → Measure ℝ) (θ u τ : ℝ) : ℝ :=
  binaryKLDiv (cdf (P_X θ) τ) (cdf (P_X u) τ)

/-- The 1-bit KL divergence `KL(θ, τ)` between `θ` and the pre-change parameter `θ₀`. -/
noncomputable def oneBitKL (P_X : ℝ → Measure ℝ) (θ₀ θ τ : ℝ) : ℝ :=
  klDistance P_X θ θ₀ τ

theorem klDistance_def (P_X : ℝ → Measure ℝ) (θ u τ : ℝ) :
    klDistance P_X θ u τ = binaryKLDiv (cdf (P_X θ) τ) (cdf (P_X u) τ) := (rfl)

theorem oneBitKL_def (P_X : ℝ → Measure ℝ) (θ₀ θ τ : ℝ) :
    oneBitKL P_X θ₀ θ τ = klDistance P_X θ θ₀ τ := (rfl)

theorem klDistance_eq_sum (P_X : ℝ → Measure ℝ) (θ u τ : ℝ) :
    klDistance P_X θ u τ =
      ∑ b ∈ ({1, -1} : Finset ℤ),
        bitProb P_X b θ τ * Real.log (bitProb P_X b θ τ / bitProb P_X b u τ) := by
  rw [klDistance_def, binaryKLDiv_def, Finset.sum_pair (by norm_num)]
  simp only [bitProb_one, bitProb_neg_one]

theorem oneBitKL_eq_sum (P_X : ℝ → Measure ℝ) (θ₀ θ τ : ℝ) :
    oneBitKL P_X θ₀ θ τ =
      ∑ b ∈ ({1, -1} : Finset ℤ),
        bitProb P_X b θ τ * Real.log (bitProb P_X b θ τ / bitProb P_X b θ₀ τ) :=
  klDistance_eq_sum P_X θ θ₀ τ

theorem klDistance_self (P_X : ℝ → Measure ℝ) (θ τ : ℝ) :
    klDistance P_X θ θ τ = 0 := by
  rw [klDistance_def, binaryKLDiv_self]

theorem klDistance_nonneg {P_X : ℝ → Measure ℝ} {θ u τ : ℝ}
    (hu : cdf (P_X u) τ ∈ Set.Ioo 0 1) :
    0 ≤ klDistance P_X θ u τ :=
  binaryKLDiv_nonneg ⟨cdf_nonneg _ _, cdf_le_one _ _⟩ hu

theorem oneBitKL_nonneg {P_X : ℝ → Measure ℝ} {θ₀ θ τ : ℝ}
    (h0 : cdf (P_X θ₀) τ ∈ Set.Ioo 0 1) :
    0 ≤ oneBitKL P_X θ₀ θ τ :=
  klDistance_nonneg h0

/-- Maximum 1-bit KL divergence `KL_M = sup_{τ ∈ [τ_min, τ_max]} KL(θ₁, τ)`. -/
noncomputable def maxOneBitKL (P_X : ℝ → Measure ℝ) (θ₀ θ₁ τ_min τ_max : ℝ) : ℝ :=
  sSup (oneBitKL P_X θ₀ θ₁ '' Set.Icc τ_min τ_max)

theorem maxOneBitKL_def (P_X : ℝ → Measure ℝ) (θ₀ θ₁ τ_min τ_max : ℝ) :
    maxOneBitKL P_X θ₀ θ₁ τ_min τ_max =
      sSup (oneBitKL P_X θ₀ θ₁ '' Set.Icc τ_min τ_max) := (rfl)

theorem oneBitKL_le_maxOneBitKL {P_X : ℝ → Measure ℝ} {θ₀ θ₁ τ_min τ_max τ : ℝ}
    (hbdd : BddAbove (oneBitKL P_X θ₀ θ₁ '' Set.Icc τ_min τ_max))
    (hτ : τ ∈ Set.Icc τ_min τ_max) :
    oneBitKL P_X θ₀ θ₁ τ ≤ maxOneBitKL P_X θ₀ θ₁ τ_min τ_max :=
  le_csSup hbdd (Set.mem_image_of_mem _ hτ)

theorem exists_maxOneBitKL_eq {P_X : ℝ → Measure ℝ} {θ₀ θ₁ τ_min τ_max : ℝ}
    (hle : τ_min ≤ τ_max)
    (hcont : ContinuousOn (oneBitKL P_X θ₀ θ₁) (Set.Icc τ_min τ_max)) :
    ∃ τ ∈ Set.Icc τ_min τ_max,
      oneBitKL P_X θ₀ θ₁ τ = maxOneBitKL P_X θ₀ θ₁ τ_min τ_max := by
  have hne : (Set.Icc τ_min τ_max).Nonempty := ⟨τ_min, le_rfl, hle⟩
  obtain ⟨τ, hτ, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hcont
  have hle_all : ∀ y ∈ oneBitKL P_X θ₀ θ₁ '' Set.Icc τ_min τ_max, y ≤ oneBitKL P_X θ₀ θ₁ τ := by
    rintro _ ⟨t, ht, rfl⟩; exact hmax ht
  exact ⟨τ, hτ, le_antisymm
    (le_csSup (isCompact_Icc.image_of_continuousOn hcont).bddAbove (Set.mem_image_of_mem _ hτ))
    (csSup_le (hne.image _) hle_all)⟩

/-! ### 2. Adaptive quantization policies, change-point probability spaces, and metrics -/

/-- An adaptive causal 1-bit quantization policy selecting `τ_n ∈ [τ_min, τ_max]` at time step
`n` from the preceding `n` quantized bits `(B_0, …, B_{n-1})`. -/
@[ext]
structure QuantizationPolicy (τ_min τ_max : ℝ) where
  /-- Causal threshold map at index `n` receiving past bits `Fin n → ℤ`. -/
  step : (n : ℕ) → (Fin n → ℤ) → ℝ
  /-- All generated thresholds remain inside `[τ_min, τ_max]`. -/
  mem_Icc : ∀ n hist, step n hist ∈ Set.Icc τ_min τ_max

theorem measurable_quantizationPolicy_step {τ_min τ_max : ℝ}
    (π : QuantizationPolicy τ_min τ_max) (n : ℕ) : Measurable (π.step n) :=
  measurable_of_countable _

/-- Prefix of the first `n` quantized bits induced by policy `π` on raw path `ω : ℕ → ℝ`. -/
noncomputable def bitPrefix {τ_min τ_max : ℝ} (π : QuantizationPolicy τ_min τ_max)
    (ω : ℕ → ℝ) : (n : ℕ) → Fin n → ℤ
  | 0 => Fin.elim0
  | n + 1 =>
    Fin.snoc (bitPrefix π ω n)
      (quantize1Bit (ω n) (π.step n (bitPrefix π ω n)))

/-- Adaptive threshold `τ_n` applied to raw observation `ω n` under policy `π`. -/
noncomputable def threshSeq {τ_min τ_max : ℝ} (π : QuantizationPolicy τ_min τ_max)
    (n : ℕ) (ω : ℕ → ℝ) : ℝ :=
  π.step n (bitPrefix π ω n)

/-- Quantized 1-bit observation `B_n ∈ {-1, 1}` under policy `π`. -/
noncomputable def bitSeq {τ_min τ_max : ℝ} (π : QuantizationPolicy τ_min τ_max)
    (n : ℕ) (ω : ℕ → ℝ) : ℤ :=
  quantize1Bit (ω n) (threshSeq π n ω)

theorem threshSeq_def {τ_min τ_max : ℝ} (π : QuantizationPolicy τ_min τ_max)
    (n : ℕ) (ω : ℕ → ℝ) :
    threshSeq π n ω = π.step n (bitPrefix π ω n) := (rfl)

theorem bitSeq_def {τ_min τ_max : ℝ} (π : QuantizationPolicy τ_min τ_max)
    (n : ℕ) (ω : ℕ → ℝ) :
    bitSeq π n ω = quantize1Bit (ω n) (threshSeq π n ω) := (rfl)

theorem bitPrefix_zero {τ_min τ_max : ℝ} (π : QuantizationPolicy τ_min τ_max)
    (ω : ℕ → ℝ) : bitPrefix π ω 0 = Fin.elim0 := by
  ext i; exact Fin.elim0 i

theorem bitPrefix_succ {τ_min τ_max : ℝ} (π : QuantizationPolicy τ_min τ_max)
    (ω : ℕ → ℝ) (n : ℕ) :
    bitPrefix π ω (n + 1) = Fin.snoc (bitPrefix π ω n) (bitSeq π n ω) := by
  rw [bitPrefix, bitSeq_def, threshSeq_def]

theorem threshSeq_mem_Icc {τ_min τ_max : ℝ} (π : QuantizationPolicy τ_min τ_max)
    (n : ℕ) (ω : ℕ → ℝ) : threshSeq π n ω ∈ Set.Icc τ_min τ_max :=
  π.mem_Icc n (bitPrefix π ω n)

theorem bitSeq_eq_one_or_neg_one {τ_min τ_max : ℝ} (π : QuantizationPolicy τ_min τ_max)
    (n : ℕ) (ω : ℕ → ℝ) : bitSeq π n ω = 1 ∨ bitSeq π n ω = -1 :=
  quantize1Bit_eq_one_or_neg_one (ω n) (threshSeq π n ω)

theorem bitPrefix_apply {τ_min τ_max : ℝ} (π : QuantizationPolicy τ_min τ_max)
    (ω : ℕ → ℝ) : ∀ (n : ℕ) (i : Fin n), bitPrefix π ω n i = bitSeq π i.1 ω
  | 0, i => Fin.elim0 i
  | n + 1, i => by
    rw [bitPrefix_succ]
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp
    · simpa only [Fin.snoc_castSucc, Fin.val_castSucc] using bitPrefix_apply π ω n j

private lemma measurable_bitPrefix_and_bitSeq {τ_min τ_max : ℝ}
    (π : QuantizationPolicy τ_min τ_max) :
    ∀ n : ℕ, Measurable (bitPrefix π · n) ∧ Measurable (bitSeq π n)
  | 0 => by
    have hm0 : Measurable (bitPrefix π · 0) :=
      measurable_pi_iff.mpr fun i ↦ Fin.elim0 i
    have hmτ : Measurable (threshSeq π 0) :=
      (measurable_quantizationPolicy_step π 0).comp hm0
    have hmb : Measurable (bitSeq π 0) :=
      measurable_quantize1Bit_prod.comp ((measurable_pi_apply 0).prodMk hmτ)
    exact ⟨hm0, hmb⟩
  | n + 1 => by
    have ⟨hpn, hbn⟩ := measurable_bitPrefix_and_bitSeq π n
    have hm_succ : Measurable (bitPrefix π · (n + 1)) := by
      refine measurable_pi_iff.mpr fun i ↦ ?_
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simpa only [bitPrefix_apply, Fin.val_last] using hbn
      · have heq : (fun ω ↦ bitPrefix π ω (n + 1) j.castSucc) = fun ω ↦ bitPrefix π ω n j := by
          ext ω; simp only [bitPrefix_apply, Fin.val_castSucc]
        rw [heq]
        exact (measurable_pi_apply j).comp hpn
    have hmτ : Measurable (threshSeq π (n + 1)) :=
      (measurable_quantizationPolicy_step π (n + 1)).comp hm_succ
    have hmb : Measurable (bitSeq π (n + 1)) :=
      measurable_quantize1Bit_prod.comp ((measurable_pi_apply (n + 1)).prodMk hmτ)
    exact ⟨hm_succ, hmb⟩

theorem measurable_bitPrefix {τ_min τ_max : ℝ} (π : QuantizationPolicy τ_min τ_max)
    (n : ℕ) : Measurable (bitPrefix π · n) :=
  (measurable_bitPrefix_and_bitSeq π n).1

theorem measurable_bitSeq {τ_min τ_max : ℝ} (π : QuantizationPolicy τ_min τ_max)
    (n : ℕ) : Measurable (bitSeq π n) :=
  (measurable_bitPrefix_and_bitSeq π n).2

theorem measurable_threshSeq {τ_min τ_max : ℝ} (π : QuantizationPolicy τ_min τ_max)
    (n : ℕ) : Measurable (threshSeq π n) :=
  (measurable_quantizationPolicy_step π n).comp (measurable_bitPrefix π n)

/-- Filtration `ℱ_n = σ(B_0, …, B_{n-1})` generated by the first `n` quantized bits. -/
noncomputable def bitFiltration {τ_min τ_max : ℝ}
    (π : QuantizationPolicy τ_min τ_max) :
    Filtration ℕ (inferInstance : MeasurableSpace (ℕ → ℝ)) :=
  prefixFiltration (bitSeq π) (measurable_bitSeq π)

theorem bitFiltration_def {τ_min τ_max : ℝ} (π : QuantizationPolicy τ_min τ_max) :
    bitFiltration π = prefixFiltration (bitSeq π) (measurable_bitSeq π) := (rfl)

theorem bitFiltration_zero {τ_min τ_max : ℝ} (π : QuantizationPolicy τ_min τ_max) :
    bitFiltration π 0 = ⊥ :=
  prefixFiltration_zero _ _

theorem measurable_bitSeq_of_lt {τ_min τ_max : ℝ} (π : QuantizationPolicy τ_min τ_max)
    {k n : ℕ} (hk : k < n) : Measurable[bitFiltration π n] (bitSeq π k) :=
  measurable_prefixFiltration_of_lt (bitSeq π) (measurable_bitSeq π) hk

theorem measurable_bitSeq_succ {τ_min τ_max : ℝ} (π : QuantizationPolicy τ_min τ_max)
    (k : ℕ) : Measurable[bitFiltration π (k + 1)] (bitSeq π k) :=
  measurable_prefixFiltration_succ (bitSeq π) (measurable_bitSeq π) k

theorem measurable_bitPrefix_filtration {τ_min τ_max : ℝ}
    (π : QuantizationPolicy τ_min τ_max) (n : ℕ) :
    Measurable[bitFiltration π n] (bitPrefix π · n) := by
  refine @measurable_pi_iff _ _ _ (bitFiltration π n) _ |>.mpr fun i ↦ ?_
  have hfun : (fun ω ↦ bitPrefix π ω n i) = bitSeq π i.1 := by
    ext ω; exact bitPrefix_apply π ω n i
  rw [hfun]
  exact measurable_bitSeq_of_lt π i.2

theorem measurable_threshSeq_filtration {τ_min τ_max : ℝ}
    (π : QuantizationPolicy τ_min τ_max) (n : ℕ) :
    Measurable[bitFiltration π n] (threshSeq π n) :=
  (measurable_quantizationPolicy_step π n).comp (measurable_bitPrefix_filtration π n)

private lemma measurable_bitPrefix_and_bitSeq_coord {τ_min τ_max : ℝ}
    (π : QuantizationPolicy τ_min τ_max) :
    ∀ n : ℕ,
      Measurable[prefixFiltration (fun k (ω : ℕ → ℝ) ↦ ω k) measurable_pi_apply n]
        (bitPrefix π · n) ∧
      Measurable[prefixFiltration (fun k (ω : ℕ → ℝ) ↦ ω k) measurable_pi_apply (n + 1)]
        (bitSeq π n)
  | 0 => by
    have hm0 : Measurable[prefixFiltration (fun k (ω : ℕ → ℝ) ↦ ω k) measurable_pi_apply 0]
        (bitPrefix π · 0) :=
      @measurable_pi_iff _ _ _ (prefixFiltration _ measurable_pi_apply 0) _ |>.mpr
        fun i ↦ Fin.elim0 i
    let ℱX := prefixFiltration (fun k (ω : ℕ → ℝ) ↦ ω k) measurable_pi_apply
    have hmτ : Measurable[ℱX 1] (threshSeq π 0) :=
      ((measurable_quantizationPolicy_step π 0).comp hm0).mono (ℱX.mono (Nat.zero_le 1)) le_rfl
    have hmX0 : Measurable[ℱX 1] (fun ω : ℕ → ℝ ↦ ω 0) :=
      measurable_prefixFiltration_succ _ measurable_pi_apply 0
    have hmb : Measurable[ℱX 1] (bitSeq π 0) := by
      let _ : MeasurableSpace (ℕ → ℝ) := ℱX 1
      exact measurable_quantize1Bit_prod.comp (hmX0.prodMk hmτ)
    exact ⟨hm0, hmb⟩
  | n + 1 => by
    let ℱX := prefixFiltration (fun k (ω : ℕ → ℝ) ↦ ω k) measurable_pi_apply
    have ⟨hpn, hbn⟩ := measurable_bitPrefix_and_bitSeq_coord π n
    have hm_succ : Measurable[ℱX (n + 1)] (bitPrefix π · (n + 1)) := by
      refine @measurable_pi_iff _ _ _ (ℱX (n + 1)) _ |>.mpr fun i ↦ ?_
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simpa only [bitPrefix_apply, Fin.val_last] using hbn
      · have heq : (fun ω ↦ bitPrefix π ω (n + 1) j.castSucc) = fun ω ↦ bitPrefix π ω n j := by
          ext ω; simp only [bitPrefix_apply, Fin.val_castSucc]
        rw [heq]
        exact ((measurable_pi_apply j).comp hpn).mono (ℱX.mono (Nat.le_succ n)) le_rfl
    have hmτ : Measurable[ℱX (n + 2)] (threshSeq π (n + 1)) :=
      ((measurable_quantizationPolicy_step π (n + 1)).comp hm_succ).mono
        (ℱX.mono (Nat.le_succ (n + 1))) le_rfl
    have hmXn : Measurable[ℱX (n + 2)] (fun ω : ℕ → ℝ ↦ ω (n + 1)) :=
      measurable_prefixFiltration_succ _ measurable_pi_apply (n + 1)
    have hmb : Measurable[ℱX (n + 2)] (bitSeq π (n + 1)) := by
      let _ : MeasurableSpace (ℕ → ℝ) := ℱX (n + 2)
      exact measurable_quantize1Bit_prod.comp (hmXn.prodMk hmτ)
    exact ⟨hm_succ, hmb⟩

theorem bitFiltration_le_coordFiltration {τ_min τ_max : ℝ}
    (π : QuantizationPolicy τ_min τ_max) (n : ℕ) :
    bitFiltration π n ≤ prefixFiltration (fun k (ω : ℕ → ℝ) ↦ ω k) measurable_pi_apply n := by
  rw [bitFiltration_def, prefixFiltration_def]
  refine iSup₂_le fun k hk ↦ ?_
  have hmk : Measurable[prefixFiltration (fun j (ω : ℕ → ℝ) ↦ ω j) measurable_pi_apply n]
      (bitSeq π k) :=
    (measurable_bitPrefix_and_bitSeq_coord π k).2.mono
      ((prefixFiltration _ measurable_pi_apply).mono hk) le_rfl
  exact hmk.comap_le

/-- Change-point product measure `P_κ^θ` under which `ω 0, …, ω (κ - 1)` follow `P_X θ₀` and
`ω κ, ω (κ + 1), …` follow `P_X θ`. -/
noncomputable def changeMeasure (P_X : ℝ → Measure ℝ) (θ₀ θ : ℝ) (κ : ℕ) : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun n : ℕ ↦ if n < κ then P_X θ₀ else P_X θ)

/-- Pre-change product measure `P_∞` under which all raw samples follow `P_X θ₀`. -/
noncomputable def preChangeMeasure (P_X : ℝ → Measure ℝ) (θ₀ : ℝ) : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ P_X θ₀)

theorem changeMeasure_def (P_X : ℝ → Measure ℝ) (θ₀ θ : ℝ) (κ : ℕ) :
    changeMeasure P_X θ₀ θ κ =
      Measure.infinitePi (fun n : ℕ ↦ if n < κ then P_X θ₀ else P_X θ) := (rfl)

theorem preChangeMeasure_def (P_X : ℝ → Measure ℝ) (θ₀ : ℝ) :
    preChangeMeasure P_X θ₀ = Measure.infinitePi (fun _ : ℕ ↦ P_X θ₀) := (rfl)

theorem changeMeasure_zero (P_X : ℝ → Measure ℝ) (θ₀ θ : ℝ) :
    changeMeasure P_X θ₀ θ 0 = Measure.infinitePi (fun _ : ℕ ↦ P_X θ) := by
  simp [changeMeasure_def]

instance isProbabilityMeasure_changeMeasure (P_X : ℝ → Measure ℝ) (θ₀ θ : ℝ) (κ : ℕ)
    [IsProbabilityMeasure (P_X θ₀)] [IsProbabilityMeasure (P_X θ)] :
    IsProbabilityMeasure (changeMeasure P_X θ₀ θ κ) := by
  let _ : ∀ n : ℕ, IsProbabilityMeasure (if n < κ then P_X θ₀ else P_X θ) :=
    fun n ↦ by split_ifs <;> infer_instance
  rw [changeMeasure_def]
  infer_instance

instance isProbabilityMeasure_preChangeMeasure (P_X : ℝ → Measure ℝ) (θ₀ : ℝ)
    [IsProbabilityMeasure (P_X θ₀)] :
    IsProbabilityMeasure (preChangeMeasure P_X θ₀) := by
  rw [preChangeMeasure_def]
  infer_instance

/-- Average run length (ARL) `E_∞[T]` in `ℝ≥0∞` under the pre-change law `P_∞`. -/
noncomputable def arl (P_X : ℝ → Measure ℝ) (θ₀ : ℝ) (T : (ℕ → ℝ) → WithTop ℕ) : ℝ≥0∞ :=
  ∫⁻ ω, ENat.toENNReal (T ω) ∂(preChangeMeasure P_X θ₀)

/-- Worst-case conditional delay `ess sup E_κ^θ[(T - κ)^+ | ℱ_κ]` in `ℝ≥0∞` at change-point `κ`.
Expressed in `ℝ≥0∞` over `ℱ_κ`-measurable events `A` of positive `P_κ^θ`-measure. -/
noncomputable def condDelay (P_X : ℝ → Measure ℝ) (θ₀ θ : ℝ) {τ_min τ_max : ℝ}
    (π : QuantizationPolicy τ_min τ_max) (T : (ℕ → ℝ) → WithTop ℕ) (κ : ℕ) : ℝ≥0∞ :=
  ⨆ (A : Set (ℕ → ℝ)) (_ : MeasurableSet[bitFiltration π κ] A)
      (_ : changeMeasure P_X θ₀ θ κ A ≠ 0),
    (∫⁻ ω in A, ENat.toENNReal (let t : ℕ∞ := T ω; t - (κ : ℕ∞))
        ∂(changeMeasure P_X θ₀ θ κ)) /
      changeMeasure P_X θ₀ θ κ A

/-- Lorden's worst-case average detection delay `WADD(T) = sup_{κ ≥ 0} condDelay κ` in `ℝ≥0∞`. -/
noncomputable def wadd (P_X : ℝ → Measure ℝ) (θ₀ θ : ℝ) {τ_min τ_max : ℝ}
    (π : QuantizationPolicy τ_min τ_max) (T : (ℕ → ℝ) → WithTop ℕ) : ℝ≥0∞ :=
  ⨆ κ : ℕ, condDelay P_X θ₀ θ π T κ

theorem arl_def (P_X : ℝ → Measure ℝ) (θ₀ : ℝ) (T : (ℕ → ℝ) → WithTop ℕ) :
    arl P_X θ₀ T = ∫⁻ ω, ENat.toENNReal (T ω) ∂(preChangeMeasure P_X θ₀) := (rfl)

theorem condDelay_def (P_X : ℝ → Measure ℝ) (θ₀ θ : ℝ) {τ_min τ_max : ℝ}
    (π : QuantizationPolicy τ_min τ_max) (T : (ℕ → ℝ) → WithTop ℕ) (κ : ℕ) :
    condDelay P_X θ₀ θ π T κ =
      ⨆ (A : Set (ℕ → ℝ)) (_ : MeasurableSet[bitFiltration π κ] A)
          (_ : changeMeasure P_X θ₀ θ κ A ≠ 0),
        (∫⁻ ω in A, ENat.toENNReal (let t : ℕ∞ := T ω; t - (κ : ℕ∞))
            ∂(changeMeasure P_X θ₀ θ κ)) /
          changeMeasure P_X θ₀ θ κ A := (rfl)

theorem wadd_def (P_X : ℝ → Measure ℝ) (θ₀ θ : ℝ) {τ_min τ_max : ℝ}
    (π : QuantizationPolicy τ_min τ_max) (T : (ℕ → ℝ) → WithTop ℕ) :
    wadd P_X θ₀ θ π T = ⨆ κ : ℕ, condDelay P_X θ₀ θ π T κ := (rfl)

theorem condDelay_zero (P_X : ℝ → Measure ℝ) (θ₀ θ : ℝ) {τ_min τ_max : ℝ}
    (π : QuantizationPolicy τ_min τ_max) (T : (ℕ → ℝ) → WithTop ℕ)
    [IsProbabilityMeasure (P_X θ₀)] [IsProbabilityMeasure (P_X θ)] :
    condDelay P_X θ₀ θ π T 0 = ∫⁻ ω, ENat.toENNReal (T ω) ∂(changeMeasure P_X θ₀ θ 0) := by
  rw [condDelay_def, bitFiltration_zero]
  have hsub : ∀ ω, (let t : ℕ∞ := T ω; t - ((0 : ℕ) : ℕ∞)) = T ω := fun ω ↦ by
    change (show ℕ∞ from T ω) - 0 = (show ℕ∞ from T ω)
    exact tsub_zero _
  simp_rw [hsub]
  refine le_antisymm (iSup₂_le fun A hA ↦ iSup_le fun hAne ↦ ?_) ?_
  · rcases MeasurableSpace.measurableSet_bot_iff.mp hA with rfl | rfl
    · exact absurd measure_empty hAne
    · simp [measure_univ]
  · refine le_iSup₂_of_le Set.univ MeasurableSet.univ ?_
    refine le_iSup_of_le (by simp) ?_
    simp

/-! ### 3. Step-conditional expectation identity for 1-bit quantized observations -/

private lemma integral_quantize1Bit_fn (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (τ : ℝ) (f : ℤ → ℝ) :
    ∫ x, f (quantize1Bit x τ) ∂μ =
      cdf μ τ * f 1 + (1 - cdf μ τ) * f (-1) := by
  have heq : (fun x ↦ f (quantize1Bit x τ)) =
      fun x ↦ (Set.Iic τ).indicator (fun _ ↦ f 1) x +
        (Set.Ioi τ).indicator (fun _ ↦ f (-1)) x := by
    ext x
    by_cases hx : x ≤ τ
    · have hq : quantize1Bit x τ = 1 := quantize1Bit_eq_one_iff.mpr hx
      simp [hq, hx, not_lt.mpr hx]
    · have hlt : τ < x := lt_of_not_ge hx
      have hq : quantize1Bit x τ = -1 := quantize1Bit_eq_neg_one_iff.mpr hlt
      simp [hq, hx, hlt]
  rw [heq, integral_add
    ((integrable_const (f 1)).indicator measurableSet_Iic)
    ((integrable_const (f (-1))).indicator measurableSet_Ioi),
    integral_indicator measurableSet_Iic, integral_indicator measurableSet_Ioi,
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, ← cdf_eq_real]
  have hcompl : (Set.Iic τ)ᶜ = Set.Ioi τ := Set.compl_Iic
  rw [← hcompl, measureReal_compl measurableSet_Iic, probReal_univ, ← cdf_eq_real]

/-- Conditional expectation of any measurable function of `(threshSeq π n, bitSeq π n)` given
`bitFiltration π n` under a product measure `Measure.infinitePi μs`. -/
theorem condExp_bitSeq_fn_infinitePi (μs : ℕ → Measure ℝ) [∀ k, IsProbabilityMeasure (μs k)]
    {τ_min τ_max : ℝ} (π : QuantizationPolicy τ_min τ_max) (n : ℕ) (φ : ℝ → ℤ → ℝ)
    (hφ1 : Measurable (fun τ ↦ φ τ 1)) (hφ2 : Measurable (fun τ ↦ φ τ (-1)))
    (hint : Integrable (fun ω ↦ φ (threshSeq π n ω) (bitSeq π n ω)) (Measure.infinitePi μs))
    (hint_g : Integrable (fun ω ↦
      cdf (μs n) (threshSeq π n ω) * φ (threshSeq π n ω) 1 +
        (1 - cdf (μs n) (threshSeq π n ω)) * φ (threshSeq π n ω) (-1))
      (Measure.infinitePi μs)) :
    (Measure.infinitePi μs)[fun ω ↦ φ (threshSeq π n ω) (bitSeq π n ω) | bitFiltration π n] =ᵐ[
        Measure.infinitePi μs]
      fun ω ↦
        cdf (μs n) (threshSeq π n ω) * φ (threshSeq π n ω) 1 +
          (1 - cdf (μs n) (threshSeq π n ω)) * φ (threshSeq π n ω) (-1) := by
  classical
  set P := Measure.infinitePi μs
  set g : (ℕ → ℝ) → ℝ := fun ω ↦
    cdf (μs n) (threshSeq π n ω) * φ (threshSeq π n ω) 1 +
      (1 - cdf (μs n) (threshSeq π n ω)) * φ (threshSeq π n ω) (-1)
  have hmτ_F : Measurable[bitFiltration π n] (threshSeq π n) :=
    measurable_threshSeq_filtration π n
  have hmcdf : Measurable fun τ : ℝ ↦ cdf (μs n) τ := (monotone_cdf (μs n)).measurable
  have hmg_F : StronglyMeasurable[bitFiltration π n] g := by
    let _ : MeasurableSpace (ℕ → ℝ) := bitFiltration π n
    exact (((hmcdf.comp hmτ_F).mul (hφ1.comp hmτ_F)).add
      (((measurable_const.sub (hmcdf.comp hmτ_F))).mul (hφ2.comp hmτ_F))).stronglyMeasurable
  refine (ae_eq_condExp_of_forall_setIntegral_eq ((bitFiltration π).le n) hint
    (fun s _ _ ↦ hint_g.integrableOn) ?_ hmg_F.aestronglyMeasurable).symm
  intro A hA _
  let ℱX := prefixFiltration (fun k (ω : ℕ → ℝ) ↦ ω k) measurable_pi_apply
  have hA_coord : MeasurableSet[ℱX n] A := bitFiltration_le_coordFiltration π n A hA
  have hτ_coord : Measurable[ℱX n] (threshSeq π n) :=
    hmτ_F.mono (bitFiltration_le_coordFiltration π n) le_rfl
  have hindep_fil : Indep (ℱX n) (MeasurableSpace.comap (fun ω : ℕ → ℝ ↦ ω n) inferInstance) P :=
    (TauCeti.Probability.iIndepFun_eval_infinitePi μs).indep_prefixFiltration
      measurable_pi_apply n
  let Z : (ℕ → ℝ) → ℝ × ℝ := fun ω ↦ (A.indicator (fun _ ↦ (1 : ℝ)) ω, threshSeq π n ω)
  have hmZ_coord : Measurable[ℱX n] Z := by
    let _ : MeasurableSpace (ℕ → ℝ) := ℱX n
    exact (measurable_const.indicator hA_coord).prodMk hτ_coord
  have hmZ : Measurable Z := hmZ_coord.mono (ℱX.le n) le_rfl
  have hindep_Z : IndepFun Z (fun ω : ℕ → ℝ ↦ ω n) P :=
    ProbabilityTheory.indep_of_indep_of_le_left hindep_fil hmZ_coord.comap_le
  have hmap_eval : P.map (fun ω : ℕ → ℝ ↦ ω n) = μs n :=
    Measure.infinitePi_map_eval μs n
  have hmap_pair : P.map (fun ω ↦ (Z ω, ω n)) = (P.map Z).prod (μs n) := by
    rw [← hmap_eval]
    exact (indepFun_iff_map_prod_eq_prod_map_map hmZ.aemeasurable
      (measurable_pi_apply n).aemeasurable).mp hindep_Z
  let ψ : (ℝ × ℝ) × ℝ → ℝ := fun p ↦ p.1.1 * φ p.1.2 (quantize1Bit p.2 p.1.2)
  have hmψ : Measurable ψ := by
    have hq_meas : Measurable (fun p : (ℝ × ℝ) × ℝ ↦ quantize1Bit p.2 p.1.2) :=
      measurable_quantize1Bit_prod.comp (measurable_snd.prodMk measurable_fst.snd)
    have hφ_meas : Measurable (fun p : (ℝ × ℝ) × ℝ ↦ φ p.1.2 (quantize1Bit p.2 p.1.2)) := by
      have heq : (fun p : (ℝ × ℝ) × ℝ ↦ φ p.1.2 (quantize1Bit p.2 p.1.2)) =
          fun p ↦ if quantize1Bit p.2 p.1.2 = 1 then φ p.1.2 1
            else if quantize1Bit p.2 p.1.2 = -1 then φ p.1.2 (-1) else 0 := by
        ext p
        rcases quantize1Bit_eq_one_or_neg_one p.2 p.1.2 with h1 | h2
        · simp [h1]
        · simp [h2]
      rw [heq]
      exact Measurable.ite (hq_meas (measurableSet_singleton 1))
        (hφ1.comp measurable_fst.snd)
        (Measurable.ite (hq_meas (measurableSet_singleton (-1)))
          (hφ2.comp measurable_fst.snd) measurable_const)
    exact measurable_fst.fst.mul hφ_meas
  have hL : ∫ ω in A, φ (threshSeq π n ω) (bitSeq π n ω) ∂P =
      ∫ ω, ψ (Z ω, ω n) ∂P := by
    rw [← integral_indicator ((bitFiltration π).le n A hA)]
    congr 1; ext ω
    by_cases hω : ω ∈ A <;> simp [ψ, Z, bitSeq_def, hω]
  have hint_prod : Integrable ψ ((P.map Z).prod (μs n)) := by
    rw [← hmap_pair]
    refine (integrable_map_measure hmψ.aestronglyMeasurable
      (hmZ.prodMk (measurable_pi_apply n)).aemeasurable).mpr ?_
    change Integrable (fun ω ↦ ψ (Z ω, ω n)) P
    have heq : (fun ω ↦ ψ (Z ω, ω n)) =
        A.indicator (fun ω ↦ φ (threshSeq π n ω) (bitSeq π n ω)) := by
      ext ω; by_cases hω : ω ∈ A <;> simp [ψ, Z, bitSeq_def, hω]
    rw [heq]
    exact hint.indicator ((bitFiltration π).le n A hA)
  have hR : ∫ ω in A, g ω ∂P =
      ∫ z : ℝ × ℝ, z.1 * (cdf (μs n) z.2 * φ z.2 1 + (1 - cdf (μs n) z.2) * φ z.2 (-1))
        ∂(P.map Z) := by
    rw [← integral_indicator ((bitFiltration π).le n A hA),
      integral_map hmZ.aemeasurable]
    · congr 1; ext ω; by_cases hω : ω ∈ A <;> simp [Z, g, hω]
    · exact ((measurable_fst.mul (((hmcdf.comp measurable_snd).mul (hφ1.comp measurable_snd)).add
        ((measurable_const.sub (hmcdf.comp measurable_snd)).mul
          (hφ2.comp measurable_snd))))).aestronglyMeasurable
  rw [hL]
  have hcomp_map : ∫ ω, ψ (Z ω, ω n) ∂P = ∫ p, ψ p ∂(P.map (fun ω ↦ (Z ω, ω n))) := by
    rw [integral_map (hmZ.prodMk (measurable_pi_apply n)).aemeasurable
      hmψ.aestronglyMeasurable]
  rw [hcomp_map, hmap_pair, integral_prod ψ hint_prod, hR]
  congr 1; ext z
  simp only [ψ, integral_const_mul, integral_quantize1Bit_fn]

end Papers.arxiv_2608_18391
