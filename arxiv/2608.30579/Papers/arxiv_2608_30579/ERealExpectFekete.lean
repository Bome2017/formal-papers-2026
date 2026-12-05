module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tong Ye, Liu-Quan Yao, Shuai Yuan, Guanghui Wang,
"A Finite-Entropy Criterion for the Entropic Conditional Central Limit Theorem",
arXiv:2608.30579 (v1), https://arxiv.org/abs/2608.30579.
Original paper copyright (c) 2026 Tong Ye, Liu-Quan Yao, Shuai Yuan, Guanghui Wang, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by or affiliation with the original
authors or copyright holders is implied. See Papers/arxiv-2608.30579/README.md.
-/

public import PaperLib.InformationTheory.Entropy.Differential
public import PaperLib.InformationTheory.FisherInformation.StamInequality

import Mathlib.InformationTheory.KullbackLeibler.ChainRule
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# Extended-Real Expectation, Generalized Fekete Superadditivity, and Integral De Bruijn Identity

Measure-theoretic and Gaussian-channel entropy foundations for `arXiv:2608.30579v1`:

1. Extended-real expectation `erealExpect f μ ∈ [-∞, +∞]` via positive and negative Lebesgue
   integrals, with monotonicity, integrable-real bridge, finiteness characterization, linearity,
   pushforward, and Tonelli–Fubini identities.
2. Generalized Fekete superadditivity in `EReal` (`tendsto_ereal_of_convex_superadditive` and
   `tendsto_ereal_eq_of_subseq`) for sequences taking values in `[-∞, U]` that become finite from
   some index `n₀ ≥ 1` onward.
3. Unconditional right-continuity of Gaussian-smoothed differential entropy at `0⁺`, the integral
   form of de Bruijn's identity in `EReal`, the finite-entropy criterion via integrated smoothed
   Fisher information, and differential-entropy monotonicity under convolution.

## Main declarations

- `Papers.«arxiv-2608.30579».erealExpect`, `Papers.«arxiv-2608.30579».bot_lt_erealExpect_iff`,
  `Papers.«arxiv-2608.30579».erealExpect_add`, `Papers.«arxiv-2608.30579».erealExpect_prod`,
  `Papers.«arxiv-2608.30579».erealExpect_prod_symm`.
- `Papers.«arxiv-2608.30579».tendsto_ereal_of_convex_superadditive`,
  `Papers.«arxiv-2608.30579».tendsto_ereal_eq_of_subseq`.
- `Papers.«arxiv-2608.30579».tendsto_diffEntropy_conv_gaussianReal_nhdsWithin_zero`,
  `Papers.«arxiv-2608.30579».diffEntropy_eq_conv_gaussianReal_sub_lintegral_fisherInfo`,
  `Papers.«arxiv-2608.30579».bot_lt_diffEntropy_iff_lintegral_fisherInfo_lt_top`,
  `Papers.«arxiv-2608.30579».diffEntropy_le_conv_left`,
  `Papers.«arxiv-2608.30579».diffEntropy_le_conv_right`.

## Source correspondence

- `finite_entropy_cclt_arxiv.tex` (`arXiv:2608.30579v1`):
  - Section 4 (`\label{sec:proof}`), Eqs. (4.6)–(4.7), (4.22)–(4.24), (4.30)–(4.44):
    `erealExpect`, `tendsto_ereal_of_convex_superadditive`, `tendsto_ereal_eq_of_subseq`,
    `diffEntropy_eq_conv_gaussianReal_sub_lintegral_fisherInfo`,
    `bot_lt_diffEntropy_iff_lintegral_fisherInfo_lt_top`, `diffEntropy_le_conv_left`,
    `diffEntropy_le_conv_right`.
-/

@[expose] public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2608_30579

/-! ### Extended-real expectation -/

section ERealExpect

/-- Extended-real expectation `∫ f dμ ∈ [-∞, +∞]` defined as
`(∫⁻ x, (f x).toENNReal ∂μ : EReal) - (∫⁻ x, (-f x).toENNReal ∂μ : EReal)`. -/
noncomputable def erealExpect {α : Type*} [MeasurableSpace α] (f : α → EReal)
    (μ : Measure α) : EReal :=
  (∫⁻ x, (f x).toENNReal ∂μ : EReal) - (∫⁻ x, (-f x).toENNReal ∂μ : EReal)

/-- Definitional unfolding of `erealExpect`. -/
theorem erealExpect_def {α : Type*} [MeasurableSpace α] (f : α → EReal) (μ : Measure α) :
    erealExpect f μ =
      (∫⁻ x, (f x).toENNReal ∂μ : EReal) - (∫⁻ x, (-f x).toENNReal ∂μ : EReal) :=
  rfl

/-- `erealExpect` of the zero function is `0`. -/
@[simp]
theorem erealExpect_zero {α : Type*} [MeasurableSpace α] (μ : Measure α) :
    erealExpect (0 : α → EReal) μ = 0 := by
  simp [erealExpect_def]

/-- `erealExpect` against the zero measure is `0`. -/
@[simp]
theorem erealExpect_zero_measure {α : Type*} [MeasurableSpace α] (f : α → EReal) :
    erealExpect f (0 : Measure α) = 0 := by
  simp [erealExpect_def]

private lemma toENNReal_coe_real (r : ℝ) : (r : EReal).toENNReal = ENNReal.ofReal r := by
  rcases le_total 0 r with hr | hr
  · conv_lhs => rw [← Real.coe_toNNReal r hr, ← EReal.coe_nnreal_eq_coe_real]
    rw [EReal.toENNReal_coe, ENNReal.ofReal_eq_coe_nnreal hr]
    congr 1
    exact Real.toNNReal_of_nonneg hr
  · rw [EReal.toENNReal_eq_zero_iff.mpr (EReal.coe_nonpos.mpr hr), ENNReal.ofReal_of_nonpos hr]

/-- `erealExpect` of a constant `c : EReal` against a probability measure is `c`. -/
theorem erealExpect_const {α : Type*} [MeasurableSpace α] (c : EReal) (μ : Measure α)
    [IsProbabilityMeasure μ] :
    erealExpect (fun _ ↦ c) μ = c := by
  rw [erealExpect_def, lintegral_const, lintegral_const, measure_univ, mul_one, mul_one]
  induction c using EReal.rec with
  | bot => simp [EReal.coe_ennreal_top]
  | top => simp [EReal.coe_ennreal_top]
  | coe r =>
    rw [← EReal.coe_neg, toENNReal_coe_real, toENNReal_coe_real]
    rcases le_total 0 r with hr | hr
    · rw [ENNReal.ofReal_of_nonpos (neg_nonpos.mpr hr), ENNReal.ofReal_eq_coe_nnreal hr]
      simp [EReal.coe_nnreal_eq_coe_real]
    · rw [ENNReal.ofReal_of_nonpos hr, ENNReal.ofReal_eq_coe_nnreal (neg_nonneg.mpr hr)]
      simp [EReal.coe_nnreal_eq_coe_real]

/-- Monotonicity of `erealExpect` under `a.e.` inequality `f ≤ᵐ[μ] g`. -/
theorem erealExpect_mono_ae {α : Type*} [MeasurableSpace α] {f g : α → EReal} {μ : Measure α}
    (h : f ≤ᵐ[μ] g) : erealExpect f μ ≤ erealExpect g μ := by
  rw [erealExpect_def, erealExpect_def]
  have hpos : ∫⁻ x, (f x).toENNReal ∂μ ≤ ∫⁻ x, (g x).toENNReal ∂μ :=
    lintegral_mono_ae (h.mono fun _ hx ↦ EReal.toENNReal_le_toENNReal hx)
  have hneg : ∫⁻ x, (-g x).toENNReal ∂μ ≤ ∫⁻ x, (-f x).toENNReal ∂μ :=
    lintegral_mono_ae (h.mono fun _ hx ↦ EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.mpr hx))
  exact EReal.sub_le_sub (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hpos)
    (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hneg)

/-- Congruence of `erealExpect` under `a.e.` equality `f =ᵐ[μ] g`. -/
theorem erealExpect_congr_ae {α : Type*} [MeasurableSpace α] {f g : α → EReal} {μ : Measure α}
    (h : f =ᵐ[μ] g) : erealExpect f μ = erealExpect g μ :=
  le_antisymm (erealExpect_mono_ae h.le) (erealExpect_mono_ae h.symm.le)

/-- For an integrable real function `g : α → ℝ`, `erealExpect (fun x ↦ (g x : EReal)) μ` equals
`((∫ x, g x ∂μ : ℝ) : EReal)`. -/
theorem erealExpect_coe_of_integrable {α : Type*} [MeasurableSpace α] {g : α → ℝ} {μ : Measure α}
    (hg : Integrable g μ) :
    erealExpect (fun x ↦ (g x : EReal)) μ = ((∫ x, g x ∂μ : ℝ) : EReal) := by
  rw [erealExpect_def]
  simp_rw [← EReal.coe_neg, toENNReal_coe_real]
  have hneg_lt : ∫⁻ x, ENNReal.ofReal (-g x) ∂μ < ∞ := hg.neg.lintegral_lt_top
  rw [← EReal.coe_ennreal_toReal hg.lintegral_lt_top.ne,
    ← EReal.coe_ennreal_toReal hneg_lt.ne,
    ← EReal.coe_sub, integral_eq_lintegral_pos_part_sub_lintegral_neg_part hg]

/-- Comparison between `erealExpect f μ` and `((∫ x, g x ∂μ : ℝ) : EReal)` when `f ≤ᵐ[μ] g`. -/
theorem erealExpect_le_coe_integral {α : Type*} [MeasurableSpace α] {f : α → EReal} {g : α → ℝ}
    {μ : Measure α} (hg : Integrable g μ) (h : f ≤ᵐ[μ] fun x ↦ (g x : EReal)) :
    erealExpect f μ ≤ ((∫ x, g x ∂μ : ℝ) : EReal) :=
  (erealExpect_mono_ae h).trans_eq (erealExpect_coe_of_integrable hg)

/-- When the positive-part `lintegral` of `f` is finite, `⊥ < erealExpect f μ` holds if and only
if the negative-part `lintegral` of `f` is finite. -/
theorem bot_lt_erealExpect_iff {α : Type*} [MeasurableSpace α] {f : α → EReal} {μ : Measure α}
    (hpos : ∫⁻ x, (f x).toENNReal ∂μ < ∞) :
    ⊥ < erealExpect f μ ↔ ∫⁻ x, (-f x).toENNReal ∂μ < ∞ := by
  rw [erealExpect_def, ← EReal.coe_ennreal_toReal hpos.ne]
  rcases eq_or_ne (∫⁻ x, (-f x).toENNReal ∂μ) ∞ with hneg | hneg
  · simp [hneg]
  · rw [← EReal.coe_ennreal_toReal hneg, ← EReal.coe_sub]
    exact ⟨fun _ ↦ hneg.lt_top, fun _ ↦ EReal.bot_lt_coe _⟩

private lemma aemeasurable_neg_ereal {α : Type*} [MeasurableSpace α] {f : α → EReal}
    {μ : Measure α} (hf : AEMeasurable f μ) : AEMeasurable (fun x ↦ -f x) μ :=
  continuous_neg.measurable.comp_aemeasurable hf

private lemma ofReal_abs_toReal_le_toENNReal_add (z : EReal) :
    ENNReal.ofReal |(z.toReal)| ≤ z.toENNReal + (-z).toENNReal := by
  induction z using EReal.rec with
  | bot => simp
  | top => simp
  | coe r =>
    rw [EReal.toReal_coe, ← EReal.coe_neg, toENNReal_coe_real, toENNReal_coe_real]
    rcases le_total 0 r with hr | hr
    · rw [abs_of_nonneg hr, ENNReal.ofReal_of_nonpos (neg_nonpos.mpr hr), add_zero]
    · rw [abs_of_nonpos hr, ENNReal.ofReal_of_nonpos hr, zero_add]

/-- When `f` is `a.e.`-measurable with finite positive-part `lintegral` and `⊥ < erealExpect f μ`,
`f` is `a.e.` finite (`⊥ < f x` and `f x < ⊤`), `(fun x ↦ (f x).toReal)` is `Integrable` under
`μ`, and `erealExpect f μ = ((∫ x, (f x).toReal ∂μ : ℝ) : EReal)`. -/
theorem integrable_toReal_and_erealExpect_eq_of_bot_lt {α : Type*} [MeasurableSpace α]
    {f : α → EReal} {μ : Measure α} (hf : AEMeasurable f μ)
    (hpos : ∫⁻ x, (f x).toENNReal ∂μ < ∞) (hbot : ⊥ < erealExpect f μ) :
    (∀ᵐ x ∂μ, ⊥ < f x ∧ f x < ⊤) ∧
      Integrable (fun x ↦ (f x).toReal) μ ∧
      erealExpect f μ = ((∫ x, (f x).toReal ∂μ : ℝ) : EReal) := by
  have hneg : ∫⁻ x, (-f x).toENNReal ∂μ < ∞ := (bot_lt_erealExpect_iff hpos).mp hbot
  have hae_top : ∀ᵐ x ∂μ, f x < ⊤ := by
    have hlt := ae_lt_top' hf.ereal_toENNReal hpos.ne
    exact hlt.mono fun x hx ↦ lt_top_iff_ne_top.mpr fun htop ↦ by simp [htop] at hx
  have hae_bot : ∀ᵐ x ∂μ, ⊥ < f x := by
    have hlt := ae_lt_top' (aemeasurable_neg_ereal hf).ereal_toENNReal hneg.ne
    exact hlt.mono fun x hx ↦ bot_lt_iff_ne_bot.mpr fun hbot' ↦ by simp [hbot'] at hx
  have hae : ∀ᵐ x ∂μ, ⊥ < f x ∧ f x < ⊤ := hae_bot.and hae_top
  have hm_real : AEStronglyMeasurable (fun x ↦ (f x).toReal) μ :=
    hf.ereal_toReal.aestronglyMeasurable
  have hnorm : ∫⁻ x, ‖(f x).toReal‖ₑ ∂μ < ∞ := by
    have hle : ∫⁻ x, ‖(f x).toReal‖ₑ ∂μ ≤
        (∫⁻ x, (f x).toENNReal ∂μ) + (∫⁻ x, (-f x).toENNReal ∂μ) := by
      rw [← lintegral_add_left' hf.ereal_toENNReal]
      refine lintegral_mono fun x ↦ ?_
      rw [Real.eNorm_eq_ofReal_abs]
      exact ofReal_abs_toReal_le_toENNReal_add (f x)
    exact hle.trans_lt (ENNReal.add_lt_top.mpr ⟨hpos, hneg⟩)
  have hint : Integrable (fun x ↦ (f x).toReal) μ := ⟨hm_real, hnorm⟩
  have hcoe : (fun x ↦ ((f x).toReal : EReal)) =ᵐ[μ] f :=
    hae.mono fun x ⟨hb, ht⟩ ↦ EReal.coe_toReal ht.ne hb.ne'
  refine ⟨hae, hint, ?_⟩
  rw [← erealExpect_coe_of_integrable hint, erealExpect_congr_ae hcoe]

private lemma toENNReal_neg_le_toENNReal_neg_add_left_of_ne_top {a b : EReal}
    (ha : a ≠ ⊤) (hb : b ≠ ⊤) :
    (-b).toENNReal ≤ (-(a + b)).toENNReal + a.toENNReal := by
  induction a using EReal.rec with
  | top => exact absurd rfl ha
  | bot => simp
  | coe r =>
    induction b using EReal.rec with
    | top => exact absurd rfl hb
    | bot => simp
    | coe s =>
      have hsub : -(s : EReal) = -(((r : EReal) + (s : EReal))) + (r : EReal) := by
        rw [← EReal.coe_add, ← EReal.coe_neg, ← EReal.coe_neg, ← EReal.coe_add]; congr 1; ring
      exact (congrArg EReal.toENNReal hsub).trans_le EReal.toENNReal_add_le

/-- Additivity of `erealExpect` when `f₁` and `f₂` are `a.e.`-measurable with finite positive-part
`lintegral`s. -/
theorem erealExpect_add {α : Type*} [MeasurableSpace α] {f₁ f₂ : α → EReal} {μ : Measure α}
    (hf₁ : AEMeasurable f₁ μ) (hf₂ : AEMeasurable f₂ μ)
    (hpos₁ : ∫⁻ x, (f₁ x).toENNReal ∂μ < ∞) (hpos₂ : ∫⁻ x, (f₂ x).toENNReal ∂μ < ∞) :
    erealExpect (fun x ↦ f₁ x + f₂ x) μ = erealExpect f₁ μ + erealExpect f₂ μ := by
  have hadd_pos : ∀ x, (f₁ x + f₂ x).toENNReal ≤ (f₁ x).toENNReal + (f₂ x).toENNReal :=
    fun _ ↦ EReal.toENNReal_add_le
  have hpos_sum : ∫⁻ x, (f₁ x + f₂ x).toENNReal ∂μ < ∞ := by
    have hle : ∫⁻ x, (f₁ x + f₂ x).toENNReal ∂μ ≤
        (∫⁻ x, (f₁ x).toENNReal ∂μ) + (∫⁻ x, (f₂ x).toENNReal ∂μ) := by
      rw [← lintegral_add_left' hf₁.ereal_toENNReal]
      exact lintegral_mono hadd_pos
    exact hle.trans_lt (ENNReal.add_lt_top.mpr ⟨hpos₁, hpos₂⟩)
  by_cases h1 : ⊥ < erealExpect f₁ μ
  · by_cases h2 : ⊥ < erealExpect f₂ μ
    · obtain ⟨hae₁, hint₁, heq₁⟩ := integrable_toReal_and_erealExpect_eq_of_bot_lt hf₁ hpos₁ h1
      obtain ⟨hae₂, hint₂, heq₂⟩ := integrable_toReal_and_erealExpect_eq_of_bot_lt hf₂ hpos₂ h2
      have hsum_ae : (fun x ↦ f₁ x + f₂ x) =ᵐ[μ]
          fun x ↦ (((f₁ x).toReal + (f₂ x).toReal : ℝ) : EReal) :=
        (hae₁.and hae₂).mono fun x ⟨⟨hb₁, ht₁⟩, ⟨hb₂, ht₂⟩⟩ ↦ by
          dsimp only
          rw [EReal.coe_add, EReal.coe_toReal ht₁.ne hb₁.ne', EReal.coe_toReal ht₂.ne hb₂.ne']
      have hint_sum : Integrable (fun x ↦ (f₁ x).toReal + (f₂ x).toReal) μ := hint₁.add hint₂
      rw [erealExpect_congr_ae hsum_ae, erealExpect_coe_of_integrable hint_sum,
        integral_add hint₁ hint₂, EReal.coe_add, ← heq₁, ← heq₂]
    · have hbot₂ : erealExpect f₂ μ = ⊥ := eq_bot_iff.mpr (not_lt.mp h2)
      have hneg₂ : ∫⁻ x, (-f₂ x).toENNReal ∂μ = ∞ :=
        not_lt_top_iff.mp ((bot_lt_erealExpect_iff hpos₂).not.mp h2)
      have hae₁_top : ∀ᵐ x ∂μ, f₁ x ≠ ⊤ :=
        (ae_lt_top' hf₁.ereal_toENNReal hpos₁.ne).mono fun _ hx htop ↦ by simp [htop] at hx
      have hae₂_top : ∀ᵐ x ∂μ, f₂ x ≠ ⊤ :=
        (ae_lt_top' hf₂.ereal_toENNReal hpos₂.ne).mono fun _ hx htop ↦ by simp [htop] at hx
      have hle_neg : ∞ ≤ (∫⁻ x, (-(f₁ x + f₂ x)).toENNReal ∂μ) +
          ∫⁻ x, (f₁ x).toENNReal ∂μ := by
        rw [← hneg₂, ← lintegral_add_right' _ hf₁.ereal_toENNReal]
        exact lintegral_mono_ae ((hae₁_top.and hae₂_top).mono fun _ ⟨ht₁, ht₂⟩ ↦
          toENNReal_neg_le_toENNReal_neg_add_left_of_ne_top ht₁ ht₂)
      have hneg_sum : ¬ ∫⁻ x, (-(f₁ x + f₂ x)).toENNReal ∂μ < ∞ := fun hlt ↦
        (ENNReal.add_lt_top.mpr ⟨hlt, hpos₁⟩).not_ge hle_neg
      have hbot_sum : erealExpect (fun x ↦ f₁ x + f₂ x) μ = ⊥ :=
        eq_bot_iff.mpr (not_lt.mp ((bot_lt_erealExpect_iff hpos_sum).not.mpr hneg_sum))
      rw [hbot_sum, hbot₂, EReal.add_bot]
  · have hbot₁ : erealExpect f₁ μ = ⊥ := eq_bot_iff.mpr (not_lt.mp h1)
    have hneg₁ : ∫⁻ x, (-f₁ x).toENNReal ∂μ = ∞ :=
      not_lt_top_iff.mp ((bot_lt_erealExpect_iff hpos₁).not.mp h1)
    have hae₁_top : ∀ᵐ x ∂μ, f₁ x ≠ ⊤ :=
      (ae_lt_top' hf₁.ereal_toENNReal hpos₁.ne).mono fun _ hx htop ↦ by simp [htop] at hx
    have hae₂_top : ∀ᵐ x ∂μ, f₂ x ≠ ⊤ :=
      (ae_lt_top' hf₂.ereal_toENNReal hpos₂.ne).mono fun _ hx htop ↦ by simp [htop] at hx
    have hle_neg : ∞ ≤ (∫⁻ x, (-(f₁ x + f₂ x)).toENNReal ∂μ) +
        ∫⁻ x, (f₂ x).toENNReal ∂μ := by
      rw [← hneg₁, ← lintegral_add_right' _ hf₂.ereal_toENNReal]
      refine lintegral_mono_ae ((hae₁_top.and hae₂_top).mono fun x ⟨ht₁, ht₂⟩ ↦ ?_)
      simpa [add_comm (f₂ x) (f₁ x)] using
        toENNReal_neg_le_toENNReal_neg_add_left_of_ne_top ht₂ ht₁
    have hneg_sum : ¬ ∫⁻ x, (-(f₁ x + f₂ x)).toENNReal ∂μ < ∞ := fun hlt ↦
      (ENNReal.add_lt_top.mpr ⟨hlt, hpos₂⟩).not_ge hle_neg
    have hbot_sum : erealExpect (fun x ↦ f₁ x + f₂ x) μ = ⊥ :=
      eq_bot_iff.mpr (not_lt.mp ((bot_lt_erealExpect_iff hpos_sum).not.mpr hneg_sum))
    rw [hbot_sum, hbot₁, EReal.bot_add]

/-- Positive homogeneity of `erealExpect`: for `c : ℝ` with `0 ≤ c`,
`erealExpect (fun x ↦ (c : EReal) * f x) μ = (c : EReal) * erealExpect f μ`. -/
theorem erealExpect_const_mul_of_nonneg {α : Type*} [MeasurableSpace α] {c : ℝ} (hc : 0 ≤ c)
    (f : α → EReal) (μ : Measure α) :
    erealExpect (fun x ↦ (c : EReal) * f x) μ = (c : EReal) * erealExpect f μ := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · simp [erealExpect_def]
  · have hc_ereal : (0 : EReal) ≤ (c : EReal) := EReal.coe_nonneg.mpr hc_pos.le
    have hneg_mul (y : EReal) : -((c : EReal) * y) = (c : EReal) * (-y) := by
      induction y using EReal.rec with
      | bot => simp [EReal.mul_bot_of_pos (EReal.coe_pos.mpr hc_pos),
          EReal.mul_top_of_pos (EReal.coe_pos.mpr hc_pos)]
      | top => simp [EReal.mul_bot_of_pos (EReal.coe_pos.mpr hc_pos),
          EReal.mul_top_of_pos (EReal.coe_pos.mpr hc_pos)]
      | coe r =>
        rw [← EReal.coe_mul, ← EReal.coe_neg, ← EReal.coe_neg, ← EReal.coe_mul]
        congr 1; ring
    rw [erealExpect_def, erealExpect_def]
    simp_rw [hneg_mul, EReal.toENNReal_mul hc_ereal, toENNReal_coe_real]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    set A := ∫⁻ x, (f x).toENNReal ∂μ
    set B := ∫⁻ x, (-f x).toENNReal ∂μ
    have hc_enn : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc_pos).ne'
    rcases eq_or_ne A ∞ with hA | hA <;> rcases eq_or_ne B ∞ with hB | hB
    · simp [hA, hB, ENNReal.mul_top hc_enn, EReal.mul_bot_of_pos (EReal.coe_pos.mpr hc_pos)]
    · rw [hA, ENNReal.mul_top hc_enn, ← EReal.coe_ennreal_toReal hB,
        ← EReal.coe_ennreal_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB),
        ENNReal.toReal_mul, ENNReal.toReal_ofReal hc_pos.le, EReal.coe_ennreal_top,
        EReal.top_sub (EReal.coe_ne_top _), EReal.top_sub (EReal.coe_ne_top _),
        EReal.mul_top_of_pos (EReal.coe_pos.mpr hc_pos)]
    · rw [hB, ENNReal.mul_top hc_enn, ← EReal.coe_ennreal_toReal hA,
        ← EReal.coe_ennreal_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA)]
      simp [EReal.mul_bot_of_pos (EReal.coe_pos.mpr hc_pos)]
    · rw [← EReal.coe_ennreal_toReal hA, ← EReal.coe_ennreal_toReal hB,
        ← EReal.coe_ennreal_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA),
        ← EReal.coe_ennreal_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB),
        ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc_pos.le,
        ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_mul]
      congr 1; ring

/-- Change-of-variables formula for `erealExpect` under pushforward `μ.map T`. -/
theorem erealExpect_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    {T : α → β} {f : β → EReal} (hT : AEMeasurable T μ) (hf : AEMeasurable f (μ.map T)) :
    erealExpect f (μ.map T) = erealExpect (fun x ↦ f (T x)) μ := by
  rw [erealExpect_def, erealExpect_def, lintegral_map' hf.ereal_toENNReal hT,
    lintegral_map' (aemeasurable_neg_ereal hf).ereal_toENNReal hT]

private lemma toENNReal_sub_ennreal_le (a b : ℝ≥0∞) :
    (((a : EReal) - (b : EReal)).toENNReal) ≤ a := by
  rcases eq_or_ne a ∞ with rfl | ha
  · exact le_top
  · rcases eq_or_ne b ∞ with rfl | hb
    · rw [← EReal.coe_ennreal_toReal ha]; simp
    · rw [← EReal.coe_ennreal_toReal ha, ← EReal.coe_ennreal_toReal hb, ← EReal.coe_sub,
        toENNReal_coe_real]
      exact (ENNReal.ofReal_le_ofReal (sub_le_self a.toReal ENNReal.toReal_nonneg)).trans
        (le_of_eq (ENNReal.ofReal_toReal ha))

private lemma ennreal_le_toENNReal_neg_sub_add {a b : ℝ≥0∞} (ha : a ≠ ∞) :
    b ≤ ((-((a : EReal) - (b : EReal))).toENNReal) + a := by
  rcases eq_or_ne b ∞ with rfl | hb
  · rw [← EReal.coe_ennreal_toReal ha]; simp
  · rw [← EReal.coe_ennreal_toReal ha, ← EReal.coe_ennreal_toReal hb, ← EReal.coe_sub,
      ← EReal.coe_neg, toENNReal_coe_real]
    have h1 : b ≤ ENNReal.ofReal (-(a.toReal - b.toReal) + a.toReal) := by
      rw [show -(a.toReal - b.toReal) + a.toReal = b.toReal by ring, ENNReal.ofReal_toReal hb]
    have h2 : ENNReal.ofReal (-(a.toReal - b.toReal) + a.toReal) ≤
        ENNReal.ofReal (-(a.toReal - b.toReal)) + ENNReal.ofReal a.toReal := ENNReal.ofReal_add_le
    rw [ENNReal.ofReal_toReal ha] at h2
    exact h1.trans h2

/-- Tonelli–Fubini identity for `erealExpect` on `μ₁.prod μ₂` (integrating over `μ₂` first) for
`a.e.`-measurable `F` with finite positive-part `lintegral`. -/
theorem erealExpect_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ₁ : Measure α} {μ₂ : Measure β} [SFinite μ₁] [SFinite μ₂] {F : α × β → EReal}
    (hF : AEMeasurable F (μ₁.prod μ₂)) (hpos : ∫⁻ p, (F p).toENNReal ∂(μ₁.prod μ₂) < ∞) :
    erealExpect F (μ₁.prod μ₂) =
      erealExpect (fun x ↦ erealExpect (fun y ↦ F (x, y)) μ₂) μ₁ := by
  by_cases hbot : ⊥ < erealExpect F (μ₁.prod μ₂)
  · obtain ⟨hae, hint, heq⟩ := integrable_toReal_and_erealExpect_eq_of_bot_lt hF hpos hbot
    have hae' : ∀ᵐ p ∂(μ₁.prod μ₂), F p = ((F p).toReal : EReal) :=
      hae.mono fun p ⟨hb, ht⟩ ↦ (EReal.coe_toReal ht.ne hb.ne').symm
    have hae_coe : ∀ᵐ x ∂μ₁, (fun y ↦ F (x, y)) =ᵐ[μ₂] fun y ↦ ((F (x, y)).toReal : EReal) :=
      Measure.ae_ae_of_ae_prod (p := fun p : α × β ↦ F p = ((F p).toReal : EReal)) hae'
    have hae_int : ∀ᵐ x ∂μ₁, Integrable (fun y ↦ (F (x, y)).toReal) μ₂ := hint.prod_right_ae
    have hae_slice : (fun x ↦ erealExpect (fun y ↦ F (x, y)) μ₂) =ᵐ[μ₁]
        fun x ↦ ((∫ y, (F (x, y)).toReal ∂μ₂ : ℝ) : EReal) :=
      (hae_coe.and hae_int).mono fun x ⟨hc, hi⟩ ↦
        (erealExpect_congr_ae hc).trans (erealExpect_coe_of_integrable hi)
    rw [heq, erealExpect_congr_ae hae_slice,
      erealExpect_coe_of_integrable hint.integral_prod_left,
      integral_prod (fun p ↦ (F p).toReal) hint]
  · have hlhs : erealExpect F (μ₁.prod μ₂) = ⊥ := eq_bot_iff.mpr (not_lt.mp hbot)
    have hneg_top : ∫⁻ p, (-F p).toENNReal ∂(μ₁.prod μ₂) = ∞ :=
      not_lt_top_iff.mp ((bot_lt_erealExpect_iff hpos).not.mp hbot)
    let G : α × β → EReal := hF.mk F
    have hG_meas : Measurable G := hF.measurable_mk
    have hFG_ae : ∀ᵐ x ∂μ₁, (fun y ↦ F (x, y)) =ᵐ[μ₂] fun y ↦ G (x, y) :=
      Measure.ae_ae_of_ae_prod hF.ae_eq_mk
    let A : α → ℝ≥0∞ := fun x ↦ ∫⁻ y, (G (x, y)).toENNReal ∂μ₂
    let B : α → ℝ≥0∞ := fun x ↦ ∫⁻ y, (-G (x, y)).toENNReal ∂μ₂
    have hA_meas : Measurable A := hG_meas.ereal_toENNReal.lintegral_prod_right'
    have hA_int : ∫⁻ x, A x ∂μ₁ < ∞ := by
      have heqA : ∫⁻ x, A x ∂μ₁ = ∫⁻ p, (F p).toENNReal ∂(μ₁.prod μ₂) := by
        rw [← lintegral_prod (fun p ↦ (G p).toENNReal) hG_meas.ereal_toENNReal.aemeasurable]
        exact lintegral_congr_ae (hF.ae_eq_mk.symm.mono fun p hp ↦ congrArg EReal.toENNReal hp)
      exact heqA.trans_lt hpos
    have hB_int : ∫⁻ x, B x ∂μ₁ = ∞ := by
      have hnegG : Measurable (fun p : α × β ↦ (-G p).toENNReal) :=
        (continuous_neg.measurable.comp hG_meas).ereal_toENNReal
      rw [← lintegral_prod (fun p ↦ (-G p).toENNReal) hnegG.aemeasurable]
      refine (lintegral_congr_ae (hF.ae_eq_mk.mono fun p hp ↦ ?_)).symm.trans hneg_top
      exact congrArg (fun z : EReal ↦ (-z).toENNReal) hp
    have hslice_eq : (fun x ↦ erealExpect (fun y ↦ F (x, y)) μ₂) =ᵐ[μ₁]
        fun x ↦ ((A x : EReal) - (B x : EReal)) :=
      hFG_ae.mono fun x hx ↦ erealExpect_congr_ae hx
    have hpos_outer : ∫⁻ x, ((A x : EReal) - (B x : EReal)).toENNReal ∂μ₁ < ∞ :=
      (lintegral_mono fun x ↦ toENNReal_sub_ennreal_le (A x) (B x)).trans_lt hA_int
    have hae_A : ∀ᵐ x ∂μ₁, A x ≠ ∞ := (ae_lt_top hA_meas hA_int.ne).mono fun _ hx ↦ hx.ne
    have hle : ∞ ≤ (∫⁻ x, (-((A x : EReal) - (B x : EReal))).toENNReal ∂μ₁) +
        ∫⁻ x, A x ∂μ₁ := by
      rw [← hB_int, ← lintegral_add_right _ hA_meas]
      exact lintegral_mono_ae (hae_A.mono fun x hx ↦ ennreal_le_toENNReal_neg_sub_add hx)
    have hneg_outer : ¬ ∫⁻ x, (-((A x : EReal) - (B x : EReal))).toENNReal ∂μ₁ < ∞ :=
      fun hlt ↦ (ENNReal.add_lt_top.mpr ⟨hlt, hA_int⟩).not_ge hle
    have hrhs : erealExpect (fun x ↦ (A x : EReal) - (B x : EReal)) μ₁ = ⊥ :=
      eq_bot_iff.mpr (not_lt.mp ((bot_lt_erealExpect_iff hpos_outer).not.mpr hneg_outer))
    rw [hlhs, erealExpect_congr_ae hslice_eq, hrhs]

/-- Symmetric Tonelli–Fubini identity for `erealExpect` on `μ₁.prod μ₂` (integrating over `μ₁`
first) for `a.e.`-measurable `F` with finite positive-part `lintegral`. -/
theorem erealExpect_prod_symm {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ₁ : Measure α} {μ₂ : Measure β} [SFinite μ₁] [SFinite μ₂] {F : α × β → EReal}
    (hF : AEMeasurable F (μ₁.prod μ₂)) (hpos : ∫⁻ p, (F p).toENNReal ∂(μ₁.prod μ₂) < ∞) :
    erealExpect F (μ₁.prod μ₂) =
      erealExpect (fun y ↦ erealExpect (fun x ↦ F (x, y)) μ₁) μ₂ := by
  have hswap : (μ₂.prod μ₁).map Prod.swap = μ₁.prod μ₂ := Measure.prod_swap
  have hF_map : AEMeasurable F ((μ₂.prod μ₁).map Prod.swap) := by rwa [hswap]
  have hF_swap : AEMeasurable (fun q : β × α ↦ F q.swap) (μ₂.prod μ₁) :=
    hF_map.comp_aemeasurable measurable_swap.aemeasurable
  have hpos_swap : ∫⁻ q, (F q.swap).toENNReal ∂(μ₂.prod μ₁) < ∞ := by
    have heq : ∫⁻ q, (F q.swap).toENNReal ∂(μ₂.prod μ₁) =
        ∫⁻ p, (F p).toENNReal ∂(μ₁.prod μ₂) := by
      simpa [hswap] using (lintegral_map' hF_map.ereal_toENNReal measurable_swap.aemeasurable).symm
    exact heq.trans_lt hpos
  rw [← hswap, erealExpect_map measurable_swap.aemeasurable hF_map,
    erealExpect_prod hF_swap hpos_swap]
  rfl

/-- Marginal `erealExpect` along `Prod.fst` when the second factor is a probability measure. -/
theorem erealExpect_comp_fst {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ₁ : Measure α} {μ₂ : Measure β} [IsProbabilityMeasure μ₂] {f : α → EReal}
    (hf : AEMeasurable f μ₁) :
    erealExpect (fun p : α × β ↦ f p.1) (μ₁.prod μ₂) = erealExpect f μ₁ := by
  have hmp : (μ₁.prod μ₂).map Prod.fst = μ₁ := measurePreserving_fst.map_eq
  have hf_map : AEMeasurable f ((μ₁.prod μ₂).map Prod.fst) := by rwa [hmp]
  conv_rhs => rw [← hmp]
  exact (erealExpect_map measurable_fst.aemeasurable hf_map).symm

/-- Marginal `erealExpect` along `Prod.snd` when the first factor is a probability measure. -/
theorem erealExpect_comp_snd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ₁ : Measure α} {μ₂ : Measure β} [IsProbabilityMeasure μ₁] [SFinite μ₂] {g : β → EReal}
    (hg : AEMeasurable g μ₂) :
    erealExpect (fun p : α × β ↦ g p.2) (μ₁.prod μ₂) = erealExpect g μ₂ := by
  have hmp : (μ₁.prod μ₂).map Prod.snd = μ₂ := measurePreserving_snd.map_eq
  have hg_map : AEMeasurable g ((μ₁.prod μ₂).map Prod.snd) := by rwa [hmp]
  conv_rhs => rw [← hmp]
  exact (erealExpect_map measurable_snd.aemeasurable hg_map).symm

end ERealExpect

/-! ### Generalized Fekete superadditivity in `EReal` -/

section FeketeEReal

private lemma ereal_convex_comb_self {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hsum : α + β = 1)
    {x : EReal} (hx : x ≠ ⊤) :
    (α : EReal) * x + (β : EReal) * x = x := by
  induction x using EReal.rec with
  | top => exact absurd rfl hx
  | bot =>
    simp [EReal.mul_bot_of_pos (EReal.coe_pos.mpr hα),
      EReal.mul_bot_of_pos (EReal.coe_pos.mpr hβ)]
  | coe r =>
    rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]
    congr 1; linear_combination r * hsum

private lemma le_mul_index_of_convex_superadditive {h : ℕ → EReal} {U : ℝ}
    (h_ub : ∀ n : ℕ, 1 ≤ n → h n ≤ (U : EReal))
    (h_super : ∀ m : ℕ, 1 ≤ m → ∀ n : ℕ, 1 ≤ n →
      (((n : ℝ) / ((m + n : ℕ) : ℝ) : ℝ) : EReal) * h n +
        (((m : ℝ) / ((m + n : ℕ) : ℝ) : ℝ) : EReal) * h m ≤ h (m + n))
    {k : ℕ} (hk : 1 ≤ k) : ∀ j : ℕ, 1 ≤ j → h k ≤ h (j * k) := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    have hjk : 1 ≤ j * k := Nat.mul_pos hj hk
    have hden : (0 : ℝ) < ((j * k + k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hα : 0 < (k : ℝ) / ((j * k + k : ℕ) : ℝ) := div_pos (Nat.cast_pos.mpr hk) hden
    have hβ : 0 < ((j * k : ℕ) : ℝ) / ((j * k + k : ℕ) : ℝ) :=
      div_pos (Nat.cast_pos.mpr hjk) hden
    have hsum : (k : ℝ) / ((j * k + k : ℕ) : ℝ) + ((j * k : ℕ) : ℝ) / ((j * k + k : ℕ) : ℝ) =
        1 := by push_cast at hden ⊢; field_simp [hden.ne']; ring
    have hk_ne_top : h k ≠ ⊤ := ((h_ub k hk).trans_lt (EReal.coe_lt_top U)).ne
    have hstep := h_super (j * k) hjk k hk
    rw [show j * k + k = (j + 1) * k by ring] at hstep
    refine (ereal_convex_comb_self hα hβ hsum hk_ne_top).symm.trans_le ?_
    calc (((k : ℝ) / ((j * k + k : ℕ) : ℝ) : ℝ) : EReal) * h k +
          ((((j * k : ℕ) : ℝ) / ((j * k + k : ℕ) : ℝ) : ℝ) : EReal) * h k
        ≤ (((k : ℝ) / ((j * k + k : ℕ) : ℝ) : ℝ) : EReal) * h k +
            ((((j * k : ℕ) : ℝ) / ((j * k + k : ℕ) : ℝ) : ℝ) : EReal) * h (j * k) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left ih (EReal.coe_nonneg.mpr hβ.le))
      _ ≤ h ((j + 1) * k) := by simpa [show j * k + k = (j + 1) * k by ring] using hstep

/-- **Generalized Fekete superadditivity lemma in `EReal`**: if `h : ℕ → EReal` is bounded above by
`(U : EReal)` on `n ≥ 1`, satisfies `(n / (m + n)) h(n) + (m / (m + n)) h(m) ≤ h(m + n)` for all
`m, n ≥ 1`, and satisfies `⊥ < h n` for all `n ≥ n₀` (for some `n₀ ≥ 1`), then `h n` converges as
`n → ∞` to `⨆ n : {k : ℕ // 1 ≤ k}, h n`. -/
theorem tendsto_ereal_of_convex_superadditive {h : ℕ → EReal} {U : ℝ}
    (h_ub : ∀ n : ℕ, 1 ≤ n → h n ≤ (U : EReal))
    (h_super : ∀ m : ℕ, 1 ≤ m → ∀ n : ℕ, 1 ≤ n →
      (((n : ℝ) / ((m + n : ℕ) : ℝ) : ℝ) : EReal) * h n +
        (((m : ℝ) / ((m + n : ℕ) : ℝ) : ℝ) : EReal) * h m ≤ h (m + n))
    (h_fin : ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → ⊥ < h n) :
    Tendsto h atTop (𝓝 (⨆ n : {k : ℕ // 1 ≤ k}, h n)) := by
  obtain ⟨n₀, hn₀_ge, hn₀_fin⟩ := h_fin
  set S : EReal := ⨆ n : {k : ℕ // 1 ≤ k}, h n
  have hS_bot : ⊥ < S :=
    (hn₀_fin n₀ le_rfl).trans_le (le_iSup (fun n : {k : ℕ // 1 ≤ k} ↦ h n) ⟨n₀, hn₀_ge⟩)
  have hS_ub : S ≤ (U : EReal) := iSup_le fun n ↦ h_ub n.1 n.2
  have hS_top : S ≠ ⊤ := (hS_ub.trans_lt (EReal.coe_lt_top U)).ne
  have hS_coe : ((S.toReal : ℝ) : EReal) = S := EReal.coe_toReal hS_top hS_bot.ne'
  let a : ℕ → ℝ := fun n ↦ (h n).toReal
  have ha_coe {n : ℕ} (hn : n₀ ≤ n) : (a n : EReal) = h n :=
    EReal.coe_toReal ((h_ub n (hn₀_ge.trans hn)).trans_lt (EReal.coe_lt_top U)).ne
      (hn₀_fin n hn).ne'
  have ha_le_S {n : ℕ} (hn : n₀ ≤ n) : a n ≤ S.toReal := by
    rw [← EReal.coe_le_coe_iff, ha_coe hn, hS_coe]
    exact le_iSup (fun k : {k : ℕ // 1 ≤ k} ↦ h k) ⟨n, hn₀_ge.trans hn⟩
  let b : ℕ → ℝ := fun n ↦ (n : ℝ) * a n
  have hb_add {m n : ℕ} (hm : n₀ ≤ m) (hn : n₀ ≤ n) : b m + b n ≤ b (m + n) := by
    have hm1 : 1 ≤ m := hn₀_ge.trans hm
    have hn1 : 1 ≤ n := hn₀_ge.trans hn
    have hmn : n₀ ≤ m + n := by omega
    have hstep := h_super m hm1 n hn1
    rw [← ha_coe hm, ← ha_coe hn, ← ha_coe hmn, ← EReal.coe_mul, ← EReal.coe_mul,
      ← EReal.coe_add, EReal.coe_le_coe_iff] at hstep
    have hden : (0 : ℝ) < ((m + n : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmul := mul_le_mul_of_nonneg_left hstep hden.le
    dsimp only [b]; push_cast at hden hmul ⊢
    have hlhs : ((m : ℝ) + (n : ℝ)) *
        ((n : ℝ) / ((m : ℝ) + (n : ℝ)) * a n + (m : ℝ) / ((m : ℝ) + (n : ℝ)) * a m) =
        (m : ℝ) * a m + (n : ℝ) * a n := by field_simp [hden.ne']; ring
    linarith
  have hb_mul {M : ℕ} (hM : n₀ ≤ M) : ∀ q : ℕ, 1 ≤ q → (q : ℝ) * b M ≤ b (q * M) := by
    intro q hq
    induction q, hq using Nat.le_induction with
    | base => simp
    | succ q hq ih =>
      have hqM : n₀ ≤ q * M := le_trans hM (Nat.le_mul_of_pos_left M hq)
      calc ((q + 1 : ℕ) : ℝ) * b M
          = (q : ℝ) * b M + b M := by push_cast; ring
        _ ≤ b (q * M) + b M := by linarith
        _ ≤ b (q * M + M) := hb_add hqM hM
        _ = b ((q + 1) * M) := by rw [Nat.succ_mul]
  have ha_tendsto : Tendsto a atTop (𝓝 S.toReal) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hlt : ((S.toReal - ε / 2 : ℝ) : EReal) < S := by
      conv_rhs => rw [← hS_coe]
      rw [EReal.coe_lt_coe_iff]; linarith
    obtain ⟨⟨k, hk1⟩, hk_lt⟩ := lt_iSup_iff.mp hlt
    set M := n₀ * k
    have hM_ge : n₀ ≤ M := Nat.le_mul_of_pos_right n₀ hk1
    have hM_pos : 0 < M := lt_of_lt_of_le (by omega : 0 < n₀) hM_ge
    have hk_le_M : h k ≤ h M := le_mul_index_of_convex_superadditive h_ub h_super hk1 n₀ hn₀_ge
    have haM_gt : S.toReal - ε / 2 < a M := by
      rw [← EReal.coe_lt_coe_iff, ha_coe hM_ge]; exact hk_lt.trans_le hk_le_M
    set B : ℝ := ∑ r ∈ Finset.Ico M (2 * M), |b r|
    set C : ℝ := B + 2 * (M : ℝ) * |a M|
    obtain ⟨N₁, hN₁⟩ : ∃ N₁ : ℕ, ∀ n : ℕ, N₁ ≤ n → C / (n : ℝ) < ε / 2 := by
      have hlim : Tendsto (fun n : ℕ ↦ C * ((n : ℝ)⁻¹)) atTop (𝓝 0) := by
        simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul C
      simpa [div_eq_mul_inv] using
        (Tendsto.eventually_lt_const (by linarith : (0 : ℝ) < ε / 2) hlim).exists_forall_of_atTop
    refine ⟨max (max (2 * M) n₀) (N₁ + 1), fun n hn ↦ ?_⟩
    have hn2M : 2 * M ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
    have hn_n₀ : n₀ ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
    have hn_N₁ : N₁ ≤ n := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    set q := (n - M) / M
    set r := M + (n - M) % M
    have hq1 : 1 ≤ q := (Nat.le_div_iff_mul_le hM_pos).mpr (by omega)
    have hr_ge : M ≤ r := Nat.le_add_right M _
    have hr_lt : r < 2 * M := by
      have hmod := Nat.mod_lt (n - M) hM_pos; omega
    have hqM_r : q * M + r = n := by
      have hdiv := Nat.div_add_mod' (n - M) M
      dsimp only [q, r]; omega
    have hbr_ge : -B ≤ b r := by
      have hle : |b r| ≤ B := Finset.single_le_sum (f := fun i ↦ |b i|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_Ico.mpr ⟨hr_ge, hr_lt⟩)
      linarith [neg_abs_le (b r)]
    have hbn_ge : (n : ℝ) * a M - C ≤ b n := by
      have hqM_n₀ : n₀ ≤ q * M := le_trans hM_ge (Nat.le_mul_of_pos_left M hq1)
      have h1 : b r + (q : ℝ) * b M ≤ b n := by
        rw [← hqM_r, add_comm (q * M) r]
        exact (add_le_add le_rfl (hb_mul hM_ge q hq1)).trans (hb_add (hM_ge.trans hr_ge) hqM_n₀)
      have hnr : ((q : ℝ) * (M : ℝ)) = (n : ℝ) - (r : ℝ) := by
        have hcast : ((q * M + r : ℕ) : ℝ) = (n : ℝ) := congrArg Nat.cast hqM_r
        push_cast at hcast; linarith
      have hq_bM : (q : ℝ) * b M = (n : ℝ) * a M - (r : ℝ) * a M := by
        dsimp only [b]; rw [← mul_assoc, hnr]; ring
      have hraM : |(r : ℝ) * a M| ≤ 2 * (M : ℝ) * |a M| := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg r)]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        exact_mod_cast hr_lt.le
      have hraM' := le_abs_self ((r : ℝ) * a M)
      dsimp only [C]; linarith
    have han_ge : a M - C / (n : ℝ) ≤ a n := by
      refine le_of_mul_le_mul_left ?_ hn_pos
      have : (n : ℝ) * (a M - C / (n : ℝ)) = (n : ℝ) * a M - C := by
        field_simp [hn_pos.ne']
      dsimp only [b] at hbn_ge; linarith
    have hC_lt : C / (n : ℝ) < ε / 2 := hN₁ n hn_N₁
    have han_le : a n ≤ S.toReal := ha_le_S hn_n₀
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hcoe_lim : Tendsto (fun n ↦ (a n : EReal)) atTop (𝓝 S) :=
    hS_coe ▸ continuous_coe_real_ereal.continuousAt.tendsto.comp ha_tendsto
  exact hcoe_lim.congr' ((eventually_ge_atTop n₀).mono fun n hn ↦ ha_coe hn)

/-- **Subsequence pinning for generalized Fekete superadditivity in `EReal`**: if `h : ℕ → EReal`
satisfies the hypotheses of `tendsto_ereal_of_convex_superadditive` with upper bound `(U : EReal)`
and converges along a subsequence `φ k → ∞` to `(U : EReal)`, then the full sequence `h n`
converges to `(U : EReal)` and `(h n).toReal` converges to `U`. -/
theorem tendsto_ereal_eq_of_subseq {h : ℕ → EReal} {U : ℝ}
    (h_ub : ∀ n : ℕ, 1 ≤ n → h n ≤ (U : EReal))
    (h_super : ∀ m : ℕ, 1 ≤ m → ∀ n : ℕ, 1 ≤ n →
      (((n : ℝ) / ((m + n : ℕ) : ℝ) : ℝ) : EReal) * h n +
        (((m : ℝ) / ((m + n : ℕ) : ℝ) : ℝ) : EReal) * h m ≤ h (m + n))
    (h_fin : ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → ⊥ < h n)
    {φ : ℕ → ℕ} (hφ_top : Tendsto φ atTop atTop)
    (hφ_lim : Tendsto (fun k ↦ h (φ k)) atTop (𝓝 (U : EReal))) :
    Tendsto h atTop (𝓝 (U : EReal)) ∧ Tendsto (fun n ↦ (h n).toReal) atTop (𝓝 U) := by
  have hfull := tendsto_ereal_of_convex_superadditive h_ub h_super h_fin
  have heq : (⨆ n : {k : ℕ // 1 ≤ k}, h n) = (U : EReal) :=
    tendsto_nhds_unique (hfull.comp hφ_top) hφ_lim
  rw [heq] at hfull
  exact ⟨hfull, (EReal.tendsto_toReal (EReal.coe_ne_top U) (EReal.coe_ne_bot U)).comp hfull⟩

end FeketeEReal

/-! ### Gaussian smoothing continuity, integral de Bruijn identity, and convolution monotonicity -/

section DeBruijnAndConvolution

private lemma memLp_id_two_conv_local {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ2 : MemLp id 2 μ) (hν2 : MemLp id 2 ν) : MemLp id 2 (μ ∗ ν) := by
  rw [Measure.conv, memLp_map_measure_iff aestronglyMeasurable_id measurable_add.aemeasurable]
  exact (hμ2.comp_measurePreserving measurePreserving_fst).add
    (hν2.comp_measurePreserving measurePreserving_snd)

private lemma tendsto_klDiv_conv_gaussianReal_at_zero {P : Measure ℝ} [IsProbabilityMeasure P]
    (m : ℝ) {v : ℝ} (hv : 0 ≤ v) :
    Tendsto (fun ε : ℝ ↦ klDiv (P ∗ gaussianReal 0 ε.toNNReal)
        (gaussianReal m (v + ε).toNNReal))
      (𝓝[>] 0) (𝓝 (klDiv P (gaussianReal m v.toNNReal))) := by
  have hpair := (tendsto_conv_gaussianReal_nhdsWithin_zero P).prodMk_nhds
    (tendsto_gaussianReal_add_nhdsWithin_zero m hv)
  have hlsc := TauCeti.lowerSemicontinuous_klDiv_probabilityMeasure (α := ℝ)
  have hdp : ∀ᶠ ε : ℝ in 𝓝[>] 0, klDiv (P ∗ gaussianReal 0 ε.toNNReal)
      (gaussianReal m (v + ε).toNNReal) ≤ klDiv P (gaussianReal m v.toNNReal) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [show gaussianReal m (v + ε).toNNReal =
        gaussianReal m v.toNNReal ∗ gaussianReal 0 ε.toNNReal by
      rw [gaussianReal_conv_gaussianReal, add_zero, Real.toNNReal_add hv hε.le]]
    exact (klDiv_map_le _ _ measurable_add).trans_eq
      (by rw [← Measure.compProd_const, ← Measure.compProd_const, klDiv_compProd_left])
  exact tendsto_order.mpr ⟨fun a ha ↦ hpair.eventually (hlsc.lowerSemicontinuousAt _ a ha),
    fun b hb ↦ hdp.mono fun _ hε ↦ hε.trans_lt hb⟩

/-- **Unconditional right-continuity of Gaussian-smoothed differential entropy at `0⁺`**: for any
probability measure `P` on `ℝ` with `MemLp id 2 P`,
`diffEntropy (P ∗ gaussianReal 0 ε.toNNReal) → diffEntropy P` in `EReal` as `ε → 0⁺`. -/
theorem tendsto_diffEntropy_conv_gaussianReal_nhdsWithin_zero {P : Measure ℝ}
    [IsProbabilityMeasure P] (h2 : MemLp id 2 P) :
    Tendsto (fun ε : ℝ ↦ diffEntropy (P ∗ gaussianReal 0 ε.toNNReal))
      (𝓝[>] 0) (𝓝 (diffEntropy P)) := by
  rcases (variance_nonneg id P).eq_or_lt with hvar0 | hvar_pos
  · have hP : P = Measure.dirac (∫ x, x ∂P) := eq_dirac_of_variance_id_eq_zero h2 hvar0.symm
    rw [hP, diffEntropy_dirac]
    have hmul : Tendsto (fun ε : ℝ ↦ 2 * Real.pi * Real.exp 1 * ε) (𝓝[>] 0) (𝓝[>] 0) := by
      have hcont : Tendsto (fun ε : ℝ ↦ 2 * Real.pi * Real.exp 1 * ε) (𝓝[>] 0) (𝓝 0) := by
        simpa using ((continuous_const_mul (2 * Real.pi * Real.exp 1)).tendsto 0).mono_left
          nhdsWithin_le_nhds
      exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hcont
        (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦
          mul_pos (by positivity) hε)
    have hbot : Tendsto (fun ε : ℝ ↦ 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * ε))
        (𝓝[>] 0) atBot :=
      Tendsto.const_mul_atBot (by positivity : (0 : ℝ) < 2⁻¹)
        (Real.tendsto_log_nhdsGT_zero.comp hmul)
    have hcoe_bot : Tendsto (fun ε : ℝ ↦
        ((2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * ε) : ℝ) : EReal)) (𝓝[>] 0) (𝓝 ⊥) :=
      EReal.tendsto_coe_atBot.comp hbot
    refine hcoe_bot.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [Measure.dirac_conv, gaussianReal_map_const_add, zero_add,
      diffEntropy_gaussianReal _ (Real.toNNReal_pos.mpr hε).ne', Real.coe_toNNReal _ hε.le]
  · set m := ∫ x, x ∂P
    set v := Var[id; P]
    have hkl : Tendsto (fun ε : ℝ ↦ (klDiv (P ∗ gaussianReal 0 ε.toNNReal)
        (gaussianReal m (v + ε).toNNReal) : EReal))
        (𝓝[>] 0) (𝓝 (klDiv P (gaussianReal m v.toNNReal) : EReal)) :=
      continuous_coe_ennreal_ereal.continuousAt.tendsto.comp
        (tendsto_klDiv_conv_gaussianReal_at_zero m hvar_pos.le)
    have hlog : Tendsto (fun ε : ℝ ↦
        ((2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (v + ε)) : ℝ) : EReal))
        (𝓝[>] 0) (𝓝 ((2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * v) : ℝ) : EReal)) := by
      refine continuous_coe_real_ereal.continuousAt.tendsto.comp ?_
      have hc : ContinuousAt
          (fun ε : ℝ ↦ 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (v + ε))) 0 := by
        have hne : 2 * Real.pi * Real.exp 1 * (v + 0) ≠ 0 := by positivity
        fun_prop (disch := exact hne)
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hsub : Tendsto (fun ε : ℝ ↦
        ((2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (v + ε)) : ℝ) : EReal) -
          (klDiv (P ∗ gaussianReal 0 ε.toNNReal) (gaussianReal m (v + ε).toNNReal) : EReal))
        (𝓝[>] 0)
        (𝓝 (((2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * v) : ℝ) : EReal) -
          (klDiv P (gaussianReal m v.toNNReal) : EReal))) := by
      have h1 : (((2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * v) : ℝ) : EReal)) ≠ ⊤ ∨
          (-(klDiv P (gaussianReal m v.toNNReal) : EReal)) ≠ ⊥ := Or.inl (EReal.coe_ne_top _)
      have h2' : (((2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * v) : ℝ) : EReal)) ≠ ⊥ ∨
          (-(klDiv P (gaussianReal m v.toNNReal) : EReal)) ≠ ⊤ := Or.inl (EReal.coe_ne_bot _)
      simp_rw [sub_eq_add_neg]
      exact (EReal.continuousAt_add h1 h2').tendsto.comp
        (hlog.prodMk_nhds (continuous_neg.continuousAt.tendsto.comp hkl))
    rw [diffEntropy_eq_gaussian_sub_klDiv h2 hvar_pos]
    refine hsub.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact (diffEntropy_conv_gaussianReal_eq_gaussian_sub_klDiv h2 hε).symm

/-- **Integral form of de Bruijn's identity in `EReal`**: for any probability measure `P` on `ℝ`
with `MemLp id 2 P` and any `s > 0`,
`diffEntropy P = diffEntropy (P ∗ gaussianReal 0 s.toNNReal) -
  (((2⁻¹ : ℝ≥0∞) * ∫⁻ t in Set.Ioo 0 s,
    locationFisherInfo (P ∗ gaussianReal 0 t.toNNReal) : ℝ≥0∞) : EReal)`. -/
theorem diffEntropy_eq_conv_gaussianReal_sub_lintegral_fisherInfo {P : Measure ℝ}
    [IsProbabilityMeasure P] (h2 : MemLp id 2 P) {s : ℝ} (hs : 0 < s) :
    diffEntropy P =
      diffEntropy (P ∗ gaussianReal 0 s.toNNReal) -
        (((2⁻¹ : ℝ≥0∞) * ∫⁻ t in Set.Ioo 0 s,
          locationFisherInfo (P ∗ gaussianReal 0 t.toNNReal) : ℝ≥0∞) : EReal) := by
  let g : ℝ → ℝ := fun t ↦ (diffEntropy (P ∗ gaussianReal 0 t.toNNReal)).toReal
  let F : ℝ → ℝ≥0∞ := fun t ↦ locationFisherInfo (P ∗ gaussianReal 0 t.toNNReal)
  have hdiff_fin (t : ℝ) (ht : 0 < t) :
      ((g t : ℝ) : EReal) = diffEntropy (P ∗ gaussianReal 0 t.toNNReal) := by
    have hscore := hasLocationScore_gaussianSmoothedScore P (Real.toNNReal_pos.mpr ht).ne'
    have hm2 := memLp_id_two_conv_gaussianReal h2 t.toNNReal
    exact EReal.coe_toReal (hscore.diffEntropy_ne_top hm2) (hscore.diffEntropy_ne_bot hm2)
  have hg_deriv (t : ℝ) (ht : 0 < t) : HasDerivAt g (2⁻¹ * (F t).toReal) t :=
    hasDerivAt_toReal_diffEntropy_conv_gaussianReal h2 ht
  have hderiv_eq (t : ℝ) (ht : 0 < t) : deriv g t = 2⁻¹ * (F t).toReal := (hg_deriv t ht).deriv
  have hF_ne_top (t : ℝ) (ht : 0 < t) : F t ≠ ∞ :=
    (locationFisherInfo_conv_gaussianReal_lt_top P (Real.toNNReal_pos.mpr ht).ne').ne
  have hF_le (t : ℝ) (ht : 0 < t) : (F t).toReal ≤ t⁻¹ := by
    have hle := locationFisherInfo_conv_gaussianReal_le P t.toNNReal
    have hto : ((t.toNNReal : ℝ≥0∞)⁻¹).toReal = t⁻¹ := by
      rw [ENNReal.toReal_inv, ENNReal.coe_toReal, Real.coe_toNNReal t ht.le]
    rw [← hto]
    exact ENNReal.toReal_mono (ENNReal.inv_ne_top.mpr (by
      simpa using (Real.toNNReal_pos.mpr ht).ne')) hle
  have h_sub_eps (ε : ℝ) (hε : 0 < ε) (hεs : ε ≤ s) :
      diffEntropy (P ∗ gaussianReal 0 ε.toNNReal) =
        diffEntropy (P ∗ gaussianReal 0 s.toNNReal) -
          (((2⁻¹ : ℝ≥0∞) * ∫⁻ t in Set.Ioo ε s, F t : ℝ≥0∞) : EReal) := by
    have hint_on : IntegrableOn (deriv g) (Set.Ioc ε s) volume := by
      have _ : IsFiniteMeasure (volume.restrict (Set.Ioc ε s)) :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
      refine Integrable.of_bound (measurable_deriv g).aestronglyMeasurable (2⁻¹ * ε⁻¹) ?_
      refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun t ⟨htε, _⟩ ↦ ?_)
      have ht0 : 0 < t := hε.trans htε
      rw [hderiv_eq t ht0, Real.norm_of_nonneg (mul_nonneg (by positivity) ENNReal.toReal_nonneg)]
      exact mul_le_mul_of_nonneg_left ((hF_le t ht0).trans (inv_anti₀ hε htε.le)) (by positivity)
    have hint_ivl : IntervalIntegrable (deriv g) volume ε s :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hεs).mpr hint_on
    have hftc : ∫ t in ε..s, deriv g t = g s - g ε :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht ↦
          have ht0 : 0 < t := hε.trans_le (Set.uIcc_of_le hεs ▸ ht).1
          (hg_deriv t ht0).congr_deriv (hderiv_eq t ht0).symm)
        hint_ivl
    have hdg_nn : ∀ᵐ t ∂(volume.restrict (Set.Ioo ε s)), 0 ≤ deriv g t :=
      (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun t ⟨htε, _⟩ ↦ by
        rw [hderiv_eq t (hε.trans htε)]; exact mul_nonneg (by positivity) ENNReal.toReal_nonneg)
    have hint_Ioo : Integrable (deriv g) (volume.restrict (Set.Ioo ε s)) := by
      rwa [restrict_Ioo_eq_restrict_Ioc]
    have hofReal_int :
        ENNReal.ofReal (g s - g ε) = ∫⁻ t in Set.Ioo ε s, ENNReal.ofReal (deriv g t) := by
      rw [← hftc, intervalIntegral.integral_of_le hεs, ← restrict_Ioo_eq_restrict_Ioc]
      exact ofReal_integral_eq_lintegral_ofReal hint_Ioo hdg_nn
    have hae_F : ∀ᵐ t ∂(volume.restrict (Set.Ioo ε s)),
        ENNReal.ofReal (deriv g t) = (2⁻¹ : ℝ≥0∞) * F t :=
      (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun t ⟨htε, _⟩ ↦ by
        have ht0 : 0 < t := hε.trans htε
        rw [hderiv_eq t ht0, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos two_pos,
          ENNReal.ofReal_ofNat, ENNReal.ofReal_toReal (hF_ne_top t ht0)])
    have hF_aem : AEMeasurable F (volume.restrict (Set.Ioo ε s)) := by
      have hae_eq : F =ᵐ[volume.restrict (Set.Ioo ε s)] fun t ↦ ENNReal.ofReal (2 * deriv g t) :=
        (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun t ⟨htε, _⟩ ↦ by
          have ht0 : 0 < t := hε.trans htε
          dsimp only
          rw [hderiv_eq t ht0, show 2 * (2⁻¹ * (F t).toReal) = (F t).toReal by ring,
            ENNReal.ofReal_toReal (hF_ne_top t ht0)])
      exact ((measurable_deriv g).const_mul 2).ennreal_ofReal.aemeasurable.congr hae_eq.symm
    have hIoo_eq : ENNReal.ofReal (g s - g ε) = (2⁻¹ : ℝ≥0∞) * ∫⁻ t in Set.Ioo ε s, F t := by
      rw [hofReal_int, lintegral_congr_ae hae_F, lintegral_const_mul'' _ hF_aem]
    have hgs_ge : 0 ≤ g s - g ε := by
      rw [← hftc]
      exact intervalIntegral.integral_nonneg hεs fun t ht ↦ by
        rw [hderiv_eq t (hε.trans_le ht.1)]; exact mul_nonneg (by positivity) ENNReal.toReal_nonneg
    have hdiff_eq : ((g s - g ε : ℝ) : EReal) =
        (((2⁻¹ : ℝ≥0∞) * ∫⁻ t in Set.Ioo ε s, F t : ℝ≥0∞) : EReal) := by
      rw [← hIoo_eq, ENNReal.ofReal_eq_coe_nnreal hgs_ge, EReal.coe_nnreal_eq_coe_real]
      rfl
    rw [← hdiff_fin ε hε, ← hdiff_fin s hs, ← hdiff_eq, ← EReal.coe_sub]
    congr 1; ring
  let ε : ℕ → ℝ := fun n ↦ s / (n + 2 : ℝ)
  have hε_pos (n : ℕ) : 0 < ε n := div_pos hs (by positivity)
  have hε_le (n : ℕ) : ε n ≤ s := div_le_self hs.le (by linarith)
  have hε_tendsto : Tendsto ε atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall hε_pos)
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
    simpa [ε, div_eq_mul_inv] using hinv.const_mul s
  have hlhs : Tendsto (fun n ↦ diffEntropy (P ∗ gaussianReal 0 (ε n).toNNReal)) atTop
      (𝓝 (diffEntropy P)) :=
    (tendsto_diffEntropy_conv_gaussianReal_nhdsWithin_zero h2).comp hε_tendsto
  have hunion : (⋃ n : ℕ, Set.Ioo (ε n) s) = Set.Ioo 0 s := by
    ext t; simp only [Set.mem_iUnion, Set.mem_Ioo]
    constructor
    · rintro ⟨n, h1, h2'⟩; exact ⟨(hε_pos n).trans h1, h2'⟩
    · rintro ⟨ht0, hts⟩
      obtain ⟨n, hn⟩ := exists_nat_gt (s / t)
      refine ⟨n, ?_, hts⟩
      have hn2 : s / t < (n + 2 : ℝ) := lt_of_lt_of_le hn (by linarith)
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n + 2 : ℝ))]
      rw [div_lt_iff₀ ht0] at hn2
      linarith
  have hmono_set : Monotone (fun n : ℕ ↦ Set.Ioo (ε n) s) := fun m n hmn t ⟨h1, h2'⟩ ↦
    ⟨lt_of_le_of_lt (div_le_div_of_nonneg_left hs.le (by positivity) (by gcongr)) h1, h2'⟩
  have hlim_int : Tendsto (fun n ↦ ∫⁻ t in Set.Ioo (ε n) s, F t) atTop
      (𝓝 (∫⁻ t in Set.Ioo 0 s, F t)) := by
    rw [← hunion, setLIntegral_iUnion_of_directed F hmono_set.directed_le]
    exact tendsto_atTop_iSup fun m n hmn ↦ lintegral_mono_set (hmono_set hmn)
  have hlim_mul : Tendsto (fun n ↦ (((2⁻¹ : ℝ≥0∞) * ∫⁻ t in Set.Ioo (ε n) s, F t : ℝ≥0∞) : EReal))
      atTop (𝓝 (((2⁻¹ : ℝ≥0∞) * ∫⁻ t in Set.Ioo 0 s, F t : ℝ≥0∞) : EReal)) := by
    have h2_ne_top : (2⁻¹ : ℝ≥0∞) ≠ ∞ := ENNReal.inv_ne_top.mpr (by norm_num)
    exact continuous_coe_ennreal_ereal.continuousAt.tendsto.comp
      (ENNReal.Tendsto.const_mul hlim_int (Or.inr h2_ne_top))
  have hrhs : Tendsto (fun n ↦ diffEntropy (P ∗ gaussianReal 0 s.toNNReal) -
        (((2⁻¹ : ℝ≥0∞) * ∫⁻ t in Set.Ioo (ε n) s, F t : ℝ≥0∞) : EReal))
      atTop
      (𝓝 (diffEntropy (P ∗ gaussianReal 0 s.toNNReal) -
        (((2⁻¹ : ℝ≥0∞) * ∫⁻ t in Set.Ioo 0 s, F t : ℝ≥0∞) : EReal))) := by
    rw [← hdiff_fin s hs]
    have h1 : ((g s : ℝ) : EReal) ≠ ⊤ ∨
        (-(((2⁻¹ : ℝ≥0∞) * ∫⁻ t in Set.Ioo 0 s, F t : ℝ≥0∞) : EReal)) ≠ ⊥ :=
      Or.inl (EReal.coe_ne_top _)
    have h2' : ((g s : ℝ) : EReal) ≠ ⊥ ∨
        (-(((2⁻¹ : ℝ≥0∞) * ∫⁻ t in Set.Ioo 0 s, F t : ℝ≥0∞) : EReal)) ≠ ⊤ :=
      Or.inl (EReal.coe_ne_bot _)
    simp_rw [sub_eq_add_neg]
    exact (EReal.continuousAt_add h1 h2').tendsto.comp
      (tendsto_const_nhds.prodMk_nhds (continuous_neg.continuousAt.tendsto.comp hlim_mul))
  exact tendsto_nhds_unique hlhs (hrhs.congr fun n ↦ (h_sub_eps (ε n) (hε_pos n) (hε_le n)).symm)

/-- **Finite-entropy criterion via smoothed Fisher information**: for `MemLp id 2 P` and `s > 0`,
`⊥ < diffEntropy P ↔
  ∫⁻ t in Set.Ioo 0 s, locationFisherInfo (P ∗ gaussianReal 0 t.toNNReal) < ∞`. -/
theorem bot_lt_diffEntropy_iff_lintegral_fisherInfo_lt_top {P : Measure ℝ}
    [IsProbabilityMeasure P] (h2 : MemLp id 2 P) {s : ℝ} (hs : 0 < s) :
    ⊥ < diffEntropy P ↔
      ∫⁻ t in Set.Ioo 0 s, locationFisherInfo (P ∗ gaussianReal 0 t.toNNReal) < ∞ := by
  have hscore := hasLocationScore_gaussianSmoothedScore P (Real.toNNReal_pos.mpr hs).ne'
  have hm2 := memLp_id_two_conv_gaussianReal h2 s.toNNReal
  have hfin : ((diffEntropy (P ∗ gaussianReal 0 s.toNNReal)).toReal : EReal) =
      diffEntropy (P ∗ gaussianReal 0 s.toNNReal) :=
    EReal.coe_toReal (hscore.diffEntropy_ne_top hm2) (hscore.diffEntropy_ne_bot hm2)
  rw [diffEntropy_eq_conv_gaussianReal_sub_lintegral_fisherInfo h2 hs, ← hfin]
  set I := ∫⁻ t in Set.Ioo 0 s, locationFisherInfo (P ∗ gaussianReal 0 t.toNNReal)
  have hmul_iff : (2⁻¹ : ℝ≥0∞) * I = ∞ ↔ I = ∞ := by
    rw [ENNReal.mul_eq_top]
    simp
  rcases eq_or_ne I ∞ with hI | hI
  · have hmul : (2⁻¹ : ℝ≥0∞) * I = ∞ := hmul_iff.mpr hI
    rw [hmul, hI]; simp
  · have hmul : (2⁻¹ : ℝ≥0∞) * I ≠ ∞ := mt hmul_iff.mp hI
    rw [← EReal.coe_ennreal_toReal hmul, ← EReal.coe_sub]
    exact ⟨fun _ ↦ hI.lt_top, fun _ ↦ EReal.bot_lt_coe _⟩

private lemma conv_conv_gaussianReal_comm (μ ν : Measure ℝ) [IsProbabilityMeasure ν] (t : ℝ≥0) :
    (μ ∗ ν) ∗ gaussianReal 0 t = (μ ∗ gaussianReal 0 t) ∗ ν := by
  rw [Measure.conv_assoc, Measure.conv_comm ν (gaussianReal 0 t), ← Measure.conv_assoc]

private lemma tendsto_klDiv_conv_gaussianReal_atTop {P : Measure ℝ} [IsProbabilityMeasure P]
    (h2 : MemLp id 2 P) :
    Tendsto (fun s : ℝ ↦ (klDiv (P ∗ gaussianReal 0 s.toNNReal)
        (gaussianReal (∫ x, x ∂P) (Var[id; P] + s).toNNReal)).toReal)
      atTop (𝓝 0) := by
  refine squeeze_zero' (g := fun s : ℝ ↦ Var[id; P] / (2 * s))
    (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    exact ENNReal.toReal_le_of_le_ofReal (div_nonneg (variance_nonneg id P) (by positivity))
      (klDiv_conv_gaussianReal_add_le h2 hs)
  · rw [show (fun s : ℝ ↦ Var[id; P] / (2 * s)) = fun s ↦ (Var[id; P] / 2) * s⁻¹ from
        funext fun _ ↦ by ring]
    simpa using tendsto_inv_atTop_zero.const_mul (Var[id; P] / 2)

/-- **Convolution monotonicity of differential entropy (left)**: for probability measures `μ, ν` on
`ℝ` with `MemLp id 2 μ` and `MemLp id 2 ν`, `diffEntropy μ ≤ diffEntropy (μ ∗ ν)`. -/
theorem diffEntropy_le_conv_left {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ2 : MemLp id 2 μ) (hν2 : MemLp id 2 ν) :
    diffEntropy μ ≤ diffEntropy (μ ∗ ν) := by
  by_cases hμ_bot : diffEntropy μ = ⊥
  · rw [hμ_bot]; exact bot_le
  have hμ_gt : ⊥ < diffEntropy μ := bot_lt_iff_ne_bot.mpr hμ_bot
  have hμν2 : MemLp id 2 (μ ∗ ν) := memLp_id_two_conv_local hμ2 hν2
  have hJ_le (t : ℝ) : locationFisherInfo ((μ ∗ ν) ∗ gaussianReal 0 t.toNNReal) ≤
      locationFisherInfo (μ ∗ gaussianReal 0 t.toNNReal) := by
    rw [conv_conv_gaussianReal_comm]
    exact locationFisherInfo_conv_le_left _ _
  have hI_le (s : ℝ) :
      ∫⁻ t in Set.Ioo 0 s, locationFisherInfo ((μ ∗ ν) ∗ gaussianReal 0 t.toNNReal) ≤
      ∫⁻ t in Set.Ioo 0 s, locationFisherInfo (μ ∗ gaussianReal 0 t.toNNReal) :=
    lintegral_mono hJ_le
  have hI1_lt : ∫⁻ t in Set.Ioo (0 : ℝ) 1,
      locationFisherInfo ((μ ∗ ν) ∗ gaussianReal 0 t.toNNReal) < ∞ :=
    (hI_le 1).trans_lt
      ((bot_lt_diffEntropy_iff_lintegral_fisherInfo_lt_top hμ2 one_pos).mp hμ_gt)
  have hμν_gt : ⊥ < diffEntropy (μ ∗ ν) :=
    (bot_lt_diffEntropy_iff_lintegral_fisherInfo_lt_top hμν2 one_pos).mpr hI1_lt
  have hμ_top : diffEntropy μ ≠ ⊤ := diffEntropy_ne_top_of_memLp_two hμ2
  have hμν_top : diffEntropy (μ ∗ ν) ≠ ⊤ := diffEntropy_ne_top_of_memLp_two hμν2
  rw [← EReal.coe_toReal hμ_top hμ_gt.ne', ← EReal.coe_toReal hμν_top hμν_gt.ne',
    EReal.coe_le_coe_iff]
  have hbound (s : ℝ) (hs : 0 < s) :
      (diffEntropy μ).toReal - (diffEntropy (μ ∗ ν)).toReal ≤
        (diffEntropy (μ ∗ gaussianReal 0 s.toNNReal)).toReal -
          (diffEntropy ((μ ∗ ν) ∗ gaussianReal 0 s.toNNReal)).toReal := by
    have hIμ := (bot_lt_diffEntropy_iff_lintegral_fisherInfo_lt_top hμ2 hs).mp hμ_gt
    have hIμν := (bot_lt_diffEntropy_iff_lintegral_fisherInfo_lt_top hμν2 hs).mp hμν_gt
    have h1 := diffEntropy_eq_conv_gaussianReal_sub_lintegral_fisherInfo hμ2 hs
    have h2 := diffEntropy_eq_conv_gaussianReal_sub_lintegral_fisherInfo hμν2 hs
    have hscore1 := hasLocationScore_gaussianSmoothedScore μ (Real.toNNReal_pos.mpr hs).ne'
    have hscore2 := hasLocationScore_gaussianSmoothedScore (μ ∗ ν) (Real.toNNReal_pos.mpr hs).ne'
    have hm1 := memLp_id_two_conv_gaussianReal hμ2 s.toNNReal
    have hm2 := memLp_id_two_conv_gaussianReal hμν2 s.toNNReal
    have hmul_ne1 : (2⁻¹ : ℝ≥0∞) *
        ∫⁻ t in Set.Ioo 0 s, locationFisherInfo (μ ∗ gaussianReal 0 t.toNNReal) ≠ ∞ :=
      ENNReal.mul_ne_top (by simp) hIμ.ne
    have hmul_ne2 : (2⁻¹ : ℝ≥0∞) *
        ∫⁻ t in Set.Ioo 0 s, locationFisherInfo ((μ ∗ ν) ∗ gaussianReal 0 t.toNNReal) ≠ ∞ :=
      ENNReal.mul_ne_top (by simp) hIμν.ne
    rw [← EReal.coe_toReal (hscore1.diffEntropy_ne_top hm1) (hscore1.diffEntropy_ne_bot hm1),
      ← EReal.coe_ennreal_toReal hmul_ne1, ← EReal.coe_sub] at h1
    rw [← EReal.coe_toReal (hscore2.diffEntropy_ne_top hm2) (hscore2.diffEntropy_ne_bot hm2),
      ← EReal.coe_ennreal_toReal hmul_ne2, ← EReal.coe_sub] at h2
    have hr1 : (diffEntropy μ).toReal = (diffEntropy (μ ∗ gaussianReal 0 s.toNNReal)).toReal -
        ((2⁻¹ : ℝ≥0∞) * ∫⁻ t in Set.Ioo 0 s,
          locationFisherInfo (μ ∗ gaussianReal 0 t.toNNReal)).toReal := by
      rw [h1, EReal.toReal_coe]
    have hr2 : (diffEntropy (μ ∗ ν)).toReal =
        (diffEntropy ((μ ∗ ν) ∗ gaussianReal 0 s.toNNReal)).toReal -
        ((2⁻¹ : ℝ≥0∞) * ∫⁻ t in Set.Ioo 0 s,
          locationFisherInfo ((μ ∗ ν) ∗ gaussianReal 0 t.toNNReal)).toReal := by
      rw [h2, EReal.toReal_coe]
    have hle_toReal :
        ((2⁻¹ : ℝ≥0∞) * ∫⁻ t in Set.Ioo 0 s,
            locationFisherInfo ((μ ∗ ν) ∗ gaussianReal 0 t.toNNReal)).toReal ≤
          ((2⁻¹ : ℝ≥0∞) * ∫⁻ t in Set.Ioo 0 s,
            locationFisherInfo (μ ∗ gaussianReal 0 t.toNNReal)).toReal :=
      ENNReal.toReal_mono hmul_ne1 (mul_le_mul_of_nonneg_left (hI_le s) (by positivity))
    linarith
  have hlim_rhs : Tendsto (fun s : ℝ ↦
      (diffEntropy (μ ∗ gaussianReal 0 s.toNNReal)).toReal -
        (diffEntropy ((μ ∗ ν) ∗ gaussianReal 0 s.toNNReal)).toReal) atTop (𝓝 0) := by
    set V₁ := Var[id; μ]; set V₂ := Var[id; μ ∗ ν]
    have hV₁_nn : 0 ≤ V₁ := variance_nonneg id μ
    have hV₂_nn : 0 ≤ V₂ := variance_nonneg id (μ ∗ ν)
    have hlog_lim : Tendsto (fun s : ℝ ↦ 2⁻¹ * Real.log ((V₁ + s) / (V₂ + s))) atTop (𝓝 0) := by
      have hrat' : Tendsto (fun s : ℝ ↦ (V₁ + s) / (V₂ + s)) atTop (𝓝 1) := by
        have h1 : Tendsto (fun s : ℝ ↦ V₁ * s⁻¹ + 1) atTop (𝓝 1) := by
          simpa using (tendsto_inv_atTop_zero.const_mul V₁).add_const 1
        have h2 : Tendsto (fun s : ℝ ↦ V₂ * s⁻¹ + 1) atTop (𝓝 1) := by
          simpa using (tendsto_inv_atTop_zero.const_mul V₂).add_const 1
        have hdiv := h1.div h2 one_ne_zero
        rw [div_one] at hdiv
        refine hdiv.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
        change (V₁ * s⁻¹ + 1) / (V₂ * s⁻¹ + 1) = (V₁ + s) / (V₂ + s)
        rw [div_eq_div_iff (by positivity) (by positivity)]
        field_simp [hs.ne']
      simpa [Real.log_one] using
        ((Real.continuousAt_log one_ne_zero).tendsto.comp hrat').const_mul (2⁻¹ : ℝ)
    have htot := (hlog_lim.sub (tendsto_klDiv_conv_gaussianReal_atTop hμ2)).add
      (tendsto_klDiv_conv_gaussianReal_atTop hμν2)
    simp only [sub_zero, add_zero] at htot
    refine htot.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    rw [toReal_diffEntropy_conv_gaussianReal_eq_sub_klDiv hμ2 hs,
      toReal_diffEntropy_conv_gaussianReal_eq_sub_klDiv hμν2 hs]
    have hlog_eq : 2⁻¹ * Real.log ((V₁ + s) / (V₂ + s)) =
        2⁻¹ * Real.log (2 * π * Real.exp 1 * (V₁ + s)) -
          2⁻¹ * Real.log (2 * π * Real.exp 1 * (V₂ + s)) := by
      rw [← mul_sub, ← Real.log_div (by positivity) (by positivity)]
      congr 2; field_simp [Real.pi_ne_zero, (Real.exp_pos 1).ne']
    rw [hlog_eq]; ring
  have hle0 : (diffEntropy μ).toReal - (diffEntropy (μ ∗ ν)).toReal ≤ 0 :=
    ge_of_tendsto hlim_rhs ((eventually_gt_atTop (0 : ℝ)).mono hbound)
  linarith

/-- **Convolution monotonicity of differential entropy (right)**: for probability measures `μ, ν`
on `ℝ` with `MemLp id 2 μ` and `MemLp id 2 ν`, `diffEntropy ν ≤ diffEntropy (μ ∗ ν)`. -/
theorem diffEntropy_le_conv_right {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ2 : MemLp id 2 μ) (hν2 : MemLp id 2 ν) :
    diffEntropy ν ≤ diffEntropy (μ ∗ ν) := by
  rw [Measure.conv_comm]
  exact diffEntropy_le_conv_left hν2 hμ2

end DeBruijnAndConvolution

end Papers.arxiv_2608_30579
