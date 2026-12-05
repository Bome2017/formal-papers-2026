module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Domingos S. P. Salazar, "Riccati Reductions
   for Modified Bessel Ratios: Bernstein Positivity, Exact Certificates, and Transfer
   Obstructions", arXiv:2607.05538, https://arxiv.org/abs/2607.05538. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Order.LocalExtr
public import Papers.arxiv_2607_05538.Preliminaries

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.LargeArg
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.Compact

/-!
# The Bessel-K Quotient: Classification and Endpoint Obstruction

This module formalizes the complete monotonicity classification of the second-kind modified Bessel
quotient `g_ν(u) = K_ν'(u) / K_ν(u) ^ 2` across all real orders `ν : ℝ`, its explicit unimodality
at the half-order `ν = 1 / 2`, and the half-order refutation of Question 7 of Baricz, Ponnusamy,
and Vuorinen for `u ↦ u ^ 2 * K_ν'(u)` on `(0, 2)`:

1. **Endpoint sign analysis and non-monotonicity in the open range `|ν| < 1`**:
   As `u → 0⁺`, `besselKScaledLogDeriv ν u → -|ν|` and `besselKRiccatiNum ν u → |ν| * (1 - |ν|)`
   for every `|ν| < 1`, while at `ν = 0` positivity `0 < -y_0(u) < 1 / 2` near `0⁺` likewise yields
   `0 < besselKRiccatiNum 0 u`. Combined with the universal large-argument sign
   `besselKRiccatiNum ν u < 0` for large `u`, `besselKQuotient ν` is strictly increasing near `0⁺`
   and strictly decreasing near `+∞`, hence neither nondecreasing nor nonincreasing on `(0, ∞)`,
   and admits at least one interior local maximum on `(0, ∞)`.
2. **Half-order unimodality (`ν = 1 / 2`)**:
   At `ν = 1 / 2`, `besselKRiccatiNum (1 / 2) u = -(u ^ 2 + u - 1 / 4)`, so `g_{1 / 2}'(u) > 0` on
   `(0, (√2 - 1) / 2)`, `g_{1 / 2}'(u) < 0` on `((√2 - 1) / 2, ∞)`, and `halfOrderCritPoint =
   (√2 - 1) / 2` is the unique critical point and strict global maximum of `besselKQuotient (1 / 2)`
   on `(0, ∞)`.
3. **Full monotonicity classification across all real orders**:
   For `1 ≤ |ν|`, the radical subsolution bound `√(u ^ 2 + ν ^ 2) < Real.besselKLogDeriv ν u`
   implies `besselKRiccatiNum ν u < 0` for all `u > 0`, whence `besselKQuotient ν` is strictly
   decreasing on `(0, ∞)`. Combining with the open-range obstruction yields the sharp equivalence
   `StrictAntiOn (besselKQuotient ν) (Ioi 0) ↔ 1 ≤ |ν|` (and likewise for `AntitoneOn`).
4. **Endpoint refutation of Baricz–Ponnusamy–Vuorinen Question 7**:
   At `ν = 1 / 2`, `(d / du) (u ^ 2 * K_{1 / 2}'(u)) = √(π / 2) * e ^ (-u) * u ^ (-1 / 2) *
   (u ^ 2 - u - 1 / 4)`, which is strictly negative on `(0, (1 + √2) / 2)` (confirming strict
   decrease on `(0, 1]`) and strictly positive on `((1 + √2) / 2, ∞)`. Since
   `question7Root = (1 + √2) / 2 ∈ (1, 2)`, `u ↦ u ^ 2 * K_{1 / 2}'(u)` is strictly increasing on
   `((1 + √2) / 2, 2)` and fails to be decreasing on `(0, 2)`, refuting the universal claim for
   `|ν| ≤ 1 / 2`.

## Main declarations

* `Papers.arxiv_2607_05538.tendsto_besselKScaledLogDeriv_nhdsGT_zero`,
  `Papers.arxiv_2607_05538.tendsto_besselKRiccatiNum_nhdsGT_zero`,
  `Papers.arxiv_2607_05538.eventually_nhdsGT_zero_deriv_besselKQuotient_pos`,
  `Papers.arxiv_2607_05538.eventually_atTop_besselKRiccatiNum_neg`,
  `Papers.arxiv_2607_05538.eventually_atTop_deriv_besselKQuotient_neg`,
  `Papers.arxiv_2607_05538.not_monotoneOn_besselKQuotient`,
  `Papers.arxiv_2607_05538.not_antitoneOn_besselKQuotient_of_abs_lt_one`,
  `Papers.arxiv_2607_05538.not_monotoneOn_and_not_antitoneOn_besselKQuotient_of_abs_lt_one`,
  `Papers.arxiv_2607_05538.exists_isLocalMax_besselKQuotient_of_abs_lt_one`: endpoint limits,
  derivative signs, non-monotonicity, and interior local maximum for `|ν| < 1`.
* `Papers.arxiv_2607_05538.halfOrderCritPoint`,
  `Papers.arxiv_2607_05538.besselKQuotient_one_half`,
  `Papers.arxiv_2607_05538.besselKRiccatiNum_one_half`,
  `Papers.arxiv_2607_05538.deriv_besselKQuotient_one_half`,
  `Papers.arxiv_2607_05538.deriv_besselKQuotient_one_half_pos`,
  `Papers.arxiv_2607_05538.deriv_besselKQuotient_one_half_neg`,
  `Papers.arxiv_2607_05538.deriv_besselKQuotient_one_half_eq_zero_iff`,
  `Papers.arxiv_2607_05538.strictMonoOn_besselKQuotient_one_half`,
  `Papers.arxiv_2607_05538.strictAntiOn_besselKQuotient_one_half`,
  `Papers.arxiv_2607_05538.besselKQuotient_one_half_lt_at_critPoint`,
  `Papers.arxiv_2607_05538.isMaxOn_besselKQuotient_one_half`: closed forms and unimodality of
  `besselKQuotient (1 / 2)` on `(0, ∞)`.
* `Papers.arxiv_2607_05538.deriv_besselKQuotient_neg_of_one_le_abs`,
  `Papers.arxiv_2607_05538.strictAntiOn_besselKQuotient_of_one_le_abs`,
  `Papers.arxiv_2607_05538.strictAntiOn_besselKQuotient_iff`,
  `Papers.arxiv_2607_05538.antitoneOn_besselKQuotient_iff`,
  `Papers.arxiv_2607_05538.strictAntiOn_deriv_besselK_div_sq_iff`: full monotonicity
  classification of `K_ν'(u) / K_ν(u) ^ 2` on `(0, ∞)`.
* `Papers.arxiv_2607_05538.question7Root`,
  `Papers.arxiv_2607_05538.one_lt_question7Root_and_lt_two`,
  `Papers.arxiv_2607_05538.sq_mul_deriv_besselK_one_half`,
  `Papers.arxiv_2607_05538.hasDerivAt_sq_mul_deriv_besselK_one_half`,
  `Papers.arxiv_2607_05538.deriv_sq_mul_deriv_besselK_one_half`,
  `Papers.arxiv_2607_05538.deriv_sq_mul_deriv_besselK_one_half_pos`,
  `Papers.arxiv_2607_05538.strictMonoOn_sq_mul_deriv_besselK_one_half`,
  `Papers.arxiv_2607_05538.strictMonoOn_sq_mul_deriv_besselK_one_half_Ioo`,
  `Papers.arxiv_2607_05538.not_antitoneOn_sq_mul_deriv_besselK_one_half_Ioo_two`,
  `Papers.arxiv_2607_05538.not_strictAntiOn_sq_mul_deriv_besselK_one_half_Ioo_two`,
  `Papers.arxiv_2607_05538.not_forall_strictAntiOn_sq_mul_deriv_besselK_Ioo_two`,
  `Papers.arxiv_2607_05538.strictAntiOn_sq_mul_deriv_besselK_one_half_Ioc_one`: refutation of
  Baricz–Ponnusamy–Vuorinen Question 7 on `(0, 2)` and sharpness of `(0, 1]`.

## Source correspondence

* `paper_v008.tex` (`\label{sec:besselk}`):
  - `\label{prop:K-nonmonotone}`: `tendsto_besselKLogDeriv_nhdsGT_zero`,
    `tendsto_besselKScaledLogDeriv_nhdsGT_zero`, `tendsto_besselKRiccatiNum_nhdsGT_zero`,
    `eventually_nhdsGT_zero_besselKRiccatiNum_pos`,
    `eventually_nhdsGT_zero_deriv_besselKQuotient_pos`,
    `eventually_atTop_besselKRiccatiNum_neg`, `eventually_atTop_deriv_besselKQuotient_neg`,
    `not_monotoneOn_besselKQuotient`, `not_antitoneOn_besselKQuotient_of_abs_lt_one`,
    `not_monotoneOn_and_not_antitoneOn_besselKQuotient_of_abs_lt_one`,
    `exists_isLocalMax_and_deriv_eq_zero_besselKQuotient_of_abs_lt_one`,
    `exists_isLocalMax_besselKQuotient_of_abs_lt_one`,
    `not_monotoneOn_and_not_antitoneOn_besselKQuotient_witness_zero`,
    `exists_isLocalMax_besselKQuotient_witness_zero`.
  - `\label{prop:halforder-unimodal}`: `halfOrderCritPoint`, `halfOrderCritPoint_def`,
    `halfOrderCritPoint_pos`, `besselKQuotient_one_half`, `besselKRiccatiNum_one_half`,
    `deriv_besselKQuotient_one_half`, `deriv_besselKQuotient_one_half_pos`,
    `deriv_besselKQuotient_one_half_neg`, `deriv_besselKQuotient_one_half_eq_zero_iff`,
    `strictMonoOn_besselKQuotient_one_half`, `strictAntiOn_besselKQuotient_one_half`,
    `besselKQuotient_one_half_lt_at_critPoint`, `isMaxOn_besselKQuotient_one_half`.
  - `\label{thm:K-classification}`: `besselKRiccatiNum_neg_of_one_le_abs`,
    `deriv_besselKQuotient_neg_of_one_le_abs`, `strictAntiOn_besselKQuotient_of_one_le_abs`,
    `strictAntiOn_besselKQuotient_iff`, `antitoneOn_besselKQuotient_iff`,
    `strictAntiOn_deriv_besselK_div_sq_iff`, `strictAntiOn_besselKQuotient_witness_one`,
    `strictAntiOn_deriv_besselK_div_sq_witness_one`.
  - `\label{cx:question7}`: `question7Root`, `question7Root_def`,
    `one_lt_question7Root_and_lt_two`, `sq_mul_deriv_besselK_one_half`,
    `hasDerivAt_sq_mul_deriv_besselK_one_half`, `deriv_sq_mul_deriv_besselK_one_half`,
    `deriv_sq_mul_deriv_besselK_one_half_pos`, `deriv_sq_mul_deriv_besselK_one_half_neg`,
    `strictMonoOn_sq_mul_deriv_besselK_one_half`,
    `strictMonoOn_sq_mul_deriv_besselK_one_half_Ioo`,
    `not_antitoneOn_sq_mul_deriv_besselK_one_half_Ioo_two`,
    `not_strictAntiOn_sq_mul_deriv_besselK_one_half_Ioo_two`,
    `not_forall_strictAntiOn_sq_mul_deriv_besselK_Ioo_two`,
    `strictAntiOn_sq_mul_deriv_besselK_one_half_Ioc_one`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped Topology Real

namespace Papers.arxiv_2607_05538

/-! ### 1. Endpoint signs and non-monotonicity in the open range `|ν| < 1` -/

/-- Divergence `K_0(u) → +∞` as `u → 0⁺`, proved directly from Schläfli's integral representation on
`[1, M + 1]`. -/
private lemma tendsto_besselK_zero_nhdsGT_zero :
    Tendsto (Real.besselK 0) (𝓝[>] 0) atTop := by
  rw [Filter.tendsto_atTop]
  intro B
  let M : ℝ := max (B * Real.exp 1) 1
  have hM : 1 ≤ M := le_max_right _ _
  have hM_pos : 0 < M := zero_lt_one.trans_le hM
  have hBM : B ≤ M * Real.exp (-1) := by
    have hle : B * Real.exp 1 ≤ M := le_max_left _ _
    have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_pos (-1)).le
    have hexp : B * Real.exp 1 * Real.exp (-1) = B := by
      rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    linarith
  let δ : ℝ := (Real.exp (M + 1))⁻¹
  have hδ : 0 < δ := inv_pos.mpr (Real.exp_pos _)
  filter_upwards [Ioo_mem_nhdsGT hδ] with u hu
  have hu0 : 0 < u := hu.1
  have hu_le : u * Real.exp (M + 1) ≤ 1 :=
    (mul_le_mul_of_nonneg_right hu.2.le (Real.exp_pos _).le).trans_eq
      (inv_mul_cancel₀ (Real.exp_pos _).ne')
  let f : ℝ → ℝ := fun t ↦ Real.exp (-u * Real.cosh t) * Real.cosh (0 * t)
  have hf_int : IntegrableOn f (Ioi 0) :=
    Real.integrableOn_exp_neg_mul_cosh_mul_cosh 0 hu0
  have hsub : Icc (1 : ℝ) (M + 1) ⊆ Ioi 0 :=
    (Icc_subset_Ioi_iff (by linarith)).mpr zero_lt_one
  have hset : ∫ t in Icc (1 : ℝ) (M + 1), f t ≤ ∫ t in Ioi (0 : ℝ), f t := by
    refine setIntegral_mono_set hf_int ?_ hsub.eventuallySubset
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    exact mul_nonneg (Real.exp_pos _).le (Real.cosh_pos _).le
  have hconst_val : ∫ _ in Icc (1 : ℝ) (M + 1), Real.exp (-1) = M * Real.exp (-1) := by
    rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
    ring
  have hpt : ∀ t ∈ Icc (1 : ℝ) (M + 1), Real.exp (-1) ≤ f t := fun t ht ↦ by
    have ht_pos : 0 < t := zero_lt_one.trans_le ht.1
    have hct : Real.cosh t ≤ Real.exp (M + 1) := by
      rw [Real.cosh_eq]
      have h1 : Real.exp t ≤ Real.exp (M + 1) := Real.exp_le_exp.mpr ht.2
      have h2 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have h3 : (1 : ℝ) ≤ Real.exp (M + 1) := Real.one_le_exp (by linarith)
      linarith
    have hprod : u * Real.cosh t ≤ 1 :=
      (mul_le_mul_of_nonneg_left hct hu0.le).trans hu_le
    dsimp only [f]
    rw [zero_mul, Real.cosh_zero, mul_one]
    exact Real.exp_le_exp.mpr (by linarith)
  have hlo : M * Real.exp (-1) ≤ ∫ t in Icc (1 : ℝ) (M + 1), f t :=
    hconst_val ▸ setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
      (hf_int.mono_set hsub) measurableSet_Icc hpt
  rw [Real.besselK_def]
  exact hBM.trans (hlo.trans hset)

/-- Small-argument limit `Real.besselKLogDeriv 0 u → 0` as `u → 0⁺`. -/
private lemma tendsto_besselKLogDeriv_zero_nhdsGT_zero :
    Tendsto (Real.besselKLogDeriv 0) (𝓝[>] 0) (𝓝 0) := by
  have hnum := Real.tendsto_rpow_mul_besselK_nhdsGT_zero one_pos
  have hden : Tendsto (fun u : ℝ ↦ (Real.besselK 0 u)⁻¹) (𝓝[>] 0) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_besselK_zero_nhdsGT_zero
  have hprod := hnum.mul hden
  rw [mul_zero] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
  rw [Real.besselKLogDeriv_eq_add_one 0 hu, zero_add, sub_zero, Real.rpow_one, div_eq_mul_inv]

/-- Small-argument limit `Real.besselKLogDeriv μ u → μ` as `u → 0⁺` for `0 < μ < 1`. -/
private lemma tendsto_besselKLogDeriv_pos_nhdsGT_zero {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) :
    Tendsto (Real.besselKLogDeriv μ) (𝓝[>] 0) (𝓝 μ) := by
  have h1μ : 0 < 1 - μ := sub_pos.mpr hμ1
  have hnum := Real.tendsto_rpow_mul_besselK_nhdsGT_zero h1μ
  have hden := Real.tendsto_rpow_mul_besselK_nhdsGT_zero hμ0
  have hden_ne : (2 : ℝ) ^ (μ - 1) * Real.Gamma μ ≠ 0 :=
    mul_ne_zero (Real.rpow_pos_of_pos two_pos _).ne' (Real.Gamma_pos_of_pos hμ0).ne'
  have hpow : Tendsto (fun u : ℝ ↦ u ^ (2 * μ)) (𝓝[>] 0) (𝓝 0) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).rpow_const_nhds_zero (by positivity)
  have hterm := (hpow.mul (hnum.div hden hden_ne)).add_const μ
  rw [zero_mul, zero_add] at hterm
  refine hterm.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
  have hu_pow_ne : u ^ μ ≠ 0 := (Real.rpow_pos_of_pos hu μ).ne'
  have hK_ne : Real.besselK μ u ≠ 0 := (Real.besselK_pos μ hu).ne'
  have hK_symm : Real.besselK (μ - 1) u = Real.besselK (1 - μ) u := by
    rw [show μ - 1 = -(1 - μ) by ring, Real.besselK_neg_left]
  have hexp : u ^ (2 * μ) * u ^ (1 - μ) = u * u ^ μ := by
    rw [← Real.rpow_add hu, show 2 * μ + (1 - μ) = 1 + μ by ring, Real.rpow_add hu, Real.rpow_one]
  dsimp only [Pi.div_apply]
  rw [Real.besselKLogDeriv_eq_sub_one μ hu, hK_symm]
  have hfrac : u ^ (2 * μ) * ((u ^ (1 - μ) * Real.besselK (1 - μ) u) / (u ^ μ * Real.besselK μ u)) =
      u * Real.besselK (1 - μ) u / Real.besselK μ u := by
    field_simp [hu_pow_ne, hK_ne]
    linear_combination Real.besselK (1 - μ) u * hexp
  linarith

/-- For `|ν| < 1`, the positive scaled logarithmic derivative `Real.besselKLogDeriv ν u` tends to
`|ν|` as `u → 0⁺`. -/
theorem tendsto_besselKLogDeriv_nhdsGT_zero {ν : ℝ} (hν : |ν| < 1) :
    Tendsto (Real.besselKLogDeriv ν) (𝓝[>] 0) (𝓝 |ν|) := by
  have heq : Real.besselKLogDeriv ν = Real.besselKLogDeriv |ν| :=
    funext fun u ↦ (Real.besselKLogDeriv_abs_left ν u).symm
  rw [heq]
  rcases (abs_nonneg ν).eq_or_lt with h0 | hpos
  · rw [← h0]
    exact tendsto_besselKLogDeriv_zero_nhdsGT_zero
  · exact tendsto_besselKLogDeriv_pos_nhdsGT_zero hpos hν

/-- For `|ν| < 1`, the scaled logarithmic derivative `y_ν(u) = besselKScaledLogDeriv ν u` tends to
`-|ν|` as `u → 0⁺`. -/
theorem tendsto_besselKScaledLogDeriv_nhdsGT_zero {ν : ℝ} (hν : |ν| < 1) :
    Tendsto (besselKScaledLogDeriv ν) (𝓝[>] 0) (𝓝 (-|ν|)) := by
  have heq : besselKScaledLogDeriv ν = fun u ↦ -Real.besselKLogDeriv ν u :=
    funext fun u ↦ besselKScaledLogDeriv_eq_neg_besselKLogDeriv ν u
  rw [heq]
  exact (tendsto_besselKLogDeriv_nhdsGT_zero hν).neg

/-- For `|ν| < 1`, the Riccati numerator `F_ν(u) = besselKRiccatiNum ν u` tends to
`|ν| * (1 - |ν|)` as `u → 0⁺`. -/
theorem tendsto_besselKRiccatiNum_nhdsGT_zero {ν : ℝ} (hν : |ν| < 1) :
    Tendsto (besselKRiccatiNum ν) (𝓝[>] 0) (𝓝 (|ν| * (1 - |ν|))) := by
  have hu2 : Tendsto (fun u : ℝ ↦ u ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hL := tendsto_besselKLogDeriv_nhdsGT_zero hν
  have hlim := ((hu2.add_const (ν ^ 2)).add hL).sub ((hL.pow 2).const_mul 2)
  have hval : 0 + ν ^ 2 + |ν| - 2 * |ν| ^ 2 = |ν| * (1 - |ν|) := by
    rw [← sq_abs ν]
    ring
  rw [hval] at hlim
  exact hlim.congr fun u ↦ (besselKRiccatiNum_eq_besselKLogDeriv ν u).symm

/-- For `|ν| < 1`, `besselKRiccatiNum ν u` is strictly positive for all sufficiently small `u > 0`.
-/
theorem eventually_nhdsGT_zero_besselKRiccatiNum_pos {ν : ℝ} (hν : |ν| < 1) :
    ∀ᶠ u in 𝓝[>] 0, 0 < besselKRiccatiNum ν u := by
  rcases eq_or_ne ν 0 with rfl | hne
  · have hlt : ∀ᶠ u in 𝓝[>] 0, Real.besselKLogDeriv 0 u < 1 / 2 :=
      tendsto_besselKLogDeriv_zero_nhdsGT_zero.eventually (Iio_mem_nhds (by norm_num))
    filter_upwards [self_mem_nhdsWithin, hlt] with u (hu : 0 < u) hu_half
    have hpos : 0 < Real.besselKLogDeriv 0 u := Real.besselKLogDeriv_pos 0 hu
    rw [besselKRiccatiNum_eq_besselKLogDeriv]
    nlinarith
  · have hlim_pos : 0 < |ν| * (1 - |ν|) :=
      mul_pos (abs_pos.mpr hne) (sub_pos.mpr hν)
    exact (tendsto_besselKRiccatiNum_nhdsGT_zero hν).eventually (Ioi_mem_nhds hlim_pos)

/-- For `|ν| < 1`, `deriv (besselKQuotient ν) u` is strictly positive for all sufficiently small
`u > 0`. -/
theorem eventually_nhdsGT_zero_deriv_besselKQuotient_pos {ν : ℝ} (hν : |ν| < 1) :
    ∀ᶠ u in 𝓝[>] 0, 0 < deriv (besselKQuotient ν) u := by
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsGT_zero_besselKRiccatiNum_pos hν] with
    u (hu : 0 < u) hF
  exact (deriv_besselKQuotient_pos_iff ν hu).mpr hF

/-- For every real order `ν : ℝ`, `besselKRiccatiNum ν u` is strictly negative for all sufficiently
large `u`. -/
theorem eventually_atTop_besselKRiccatiNum_neg (ν : ℝ) :
    ∀ᶠ u in atTop, besselKRiccatiNum ν u < 0 := by
  obtain ⟨C, hC, hbd⟩ := Real.exists_abs_deriv_div_besselK_add_one_add_inv_two_mul_le ν
  filter_upwards [eventually_ge_atTop (max 1 (ν ^ 2 + 5 * C + 1))] with u hu_max
  have hu1 : 1 ≤ u := (le_max_left _ _).trans hu_max
  have hu_large : ν ^ 2 + 5 * C + 1 ≤ u := (le_max_right _ _).trans hu_max
  have hu0 : 0 < u := zero_lt_one.trans_le hu1
  let δ : ℝ := Real.besselKLogDeriv ν u - (u + 1 / 2)
  have huδ : u * δ = -u ^ 2 * (deriv (Real.besselK ν) u / Real.besselK ν u + 1 + 1 / (2 * u)) := by
    dsimp only [δ]
    rw [Real.besselKLogDeriv_def]
    field_simp [hu0.ne']
    ring
  have habs_uδ : |u * δ| ≤ C := by
    rw [huδ, abs_mul, abs_neg, abs_of_pos (sq_pos_of_pos hu0)]
    calc u ^ 2 * |deriv (Real.besselK ν) u / Real.besselK ν u + 1 + 1 / (2 * u)|
        ≤ u ^ 2 * (C / u ^ 2) := mul_le_mul_of_nonneg_left (hbd u hu1) (sq_nonneg u)
      _ = C := mul_div_cancel₀ C (pow_ne_zero 2 hu0.ne')
  have habs_δ : |δ| ≤ C := by
    have h1 : |δ| ≤ u * |δ| := le_mul_of_one_le_left (abs_nonneg δ) hu1
    rw [← abs_of_pos hu0, ← abs_mul] at h1
    exact h1.trans habs_uδ
  have hL : Real.besselKLogDeriv ν u = u + 1 / 2 + δ := by
    dsimp only [δ]; ring
  have hexpand : besselKRiccatiNum ν u =
      -u ^ 2 - u + ν ^ 2 - 4 * (u * δ) - δ - 2 * δ ^ 2 := by
    rw [besselKRiccatiNum_eq_besselKLogDeriv, hL]
    ring
  rw [hexpand]
  have h_uδ_lo : -C ≤ u * δ := neg_le_of_abs_le habs_uδ
  have h_δ_lo : -C ≤ δ := neg_le_of_abs_le habs_δ
  nlinarith [sq_nonneg δ, sq_nonneg (u - 1)]

/-- For every real order `ν : ℝ`, `deriv (besselKQuotient ν) u` is strictly negative for all
sufficiently large `u`. -/
theorem eventually_atTop_deriv_besselKQuotient_neg (ν : ℝ) :
    ∀ᶠ u in atTop, deriv (besselKQuotient ν) u < 0 := by
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_atTop_besselKRiccatiNum_neg ν] with
    u hu hF
  exact (deriv_besselKQuotient_neg_iff ν hu).mpr hF

/-- For every real order `ν : ℝ`, `besselKQuotient ν` is not nondecreasing on `(0, ∞)`. -/
theorem not_monotoneOn_besselKQuotient (ν : ℝ) :
    ¬ MonotoneOn (besselKQuotient ν) (Ioi 0) := by
  intro hmono
  obtain ⟨u, hu, hd⟩ :=
    ((eventually_gt_atTop (0 : ℝ)).and (eventually_atTop_deriv_besselKQuotient_neg ν)).exists
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * (besselKQuotient ν (u + t) - besselKQuotient ν u))
      (𝓝[>] 0) (𝓝 (deriv (besselKQuotient ν) u)) :=
    (hasDerivAt_iff_tendsto_slope_zero.mp
      ((hasDerivAt_besselKQuotient ν hu).congr_deriv (deriv_besselKQuotient ν hu).symm)).mono_left
      (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)
  have hge : 0 ≤ deriv (besselKQuotient ν) u := by
    refine ge_of_tendsto hslope ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hut : 0 < u + t := add_pos hu ht
    have hle : besselKQuotient ν u ≤ besselKQuotient ν (u + t) :=
      hmono hu hut (by linarith)
    exact mul_nonneg (inv_nonneg.mpr ht.le) (sub_nonneg.mpr hle)
  linarith

/-- In the open range `|ν| < 1`, `besselKQuotient ν` is not nonincreasing on `(0, ∞)`. -/
theorem not_antitoneOn_besselKQuotient_of_abs_lt_one {ν : ℝ} (hν : |ν| < 1) :
    ¬ AntitoneOn (besselKQuotient ν) (Ioi 0) := by
  intro hanti
  obtain ⟨u, hu, hd⟩ :=
    (eventually_mem_nhdsWithin.and (eventually_nhdsGT_zero_deriv_besselKQuotient_pos hν)).exists
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * (besselKQuotient ν (u + t) - besselKQuotient ν u))
      (𝓝[>] 0) (𝓝 (deriv (besselKQuotient ν) u)) :=
    (hasDerivAt_iff_tendsto_slope_zero.mp
      ((hasDerivAt_besselKQuotient ν hu).congr_deriv (deriv_besselKQuotient ν hu).symm)).mono_left
      (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)
  have hle : deriv (besselKQuotient ν) u ≤ 0 := by
    refine le_of_tendsto hslope ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hut : 0 < u + t := add_pos hu ht
    have hge : besselKQuotient ν (u + t) ≤ besselKQuotient ν u :=
      hanti hu hut (by linarith)
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht.le) (sub_nonpos.mpr hge)
  linarith

/-- In the open range `|ν| < 1`, `besselKQuotient ν` has no global monotonicity on `(0, ∞)`: it is
neither nondecreasing nor nonincreasing on `(0, ∞)`. -/
theorem not_monotoneOn_and_not_antitoneOn_besselKQuotient_of_abs_lt_one {ν : ℝ} (hν : |ν| < 1) :
    ¬ MonotoneOn (besselKQuotient ν) (Ioi 0) ∧ ¬ AntitoneOn (besselKQuotient ν) (Ioi 0) :=
  ⟨not_monotoneOn_besselKQuotient ν, not_antitoneOn_besselKQuotient_of_abs_lt_one hν⟩

/-- Every open-range quotient (`|ν| < 1`) attains at least one interior local maximum on `(0, ∞)`
with vanishing first derivative. -/
theorem exists_isLocalMax_and_deriv_eq_zero_besselKQuotient_of_abs_lt_one {ν : ℝ} (hν : |ν| < 1) :
    ∃ u₀ > 0, IsLocalMax (besselKQuotient ν) u₀ ∧ deriv (besselKQuotient ν) u₀ = 0 := by
  obtain ⟨a, ha, hda⟩ :=
    (eventually_mem_nhdsWithin.and (eventually_nhdsGT_zero_deriv_besselKQuotient_pos hν)).exists
  obtain ⟨b, hab, hdb⟩ :=
    ((eventually_gt_atTop a).and (eventually_atTop_deriv_besselKQuotient_neg ν)).exists
  have hb : 0 < b := ha.trans hab
  have hcont : ContinuousOn (besselKQuotient ν) (Icc a b) := fun x hx ↦
    (hasDerivAt_besselKQuotient ν (ha.trans_le hx.1)).continuousAt.continuousWithinAt
  obtain ⟨u₀, hu₀_mem, hu₀_max⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le) hcont
  have hu₀_ne_a : u₀ ≠ a := by
    intro heq
    rw [heq] at hu₀_max
    have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * (besselKQuotient ν (a + t) - besselKQuotient ν a))
        (𝓝[>] 0) (𝓝 (deriv (besselKQuotient ν) a)) :=
      (hasDerivAt_iff_tendsto_slope_zero.mp
        ((hasDerivAt_besselKQuotient ν ha).congr_deriv
          (deriv_besselKQuotient ν ha).symm)).mono_left
        (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)
    have hle : deriv (besselKQuotient ν) a ≤ 0 := by
      refine le_of_tendsto hslope ?_
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hab)] with t ht
      have hmem : a + t ∈ Icc a b := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hmax_at := isMaxOn_iff.mp hu₀_max (a + t) hmem
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht.1.le) (sub_nonpos.mpr hmax_at)
    linarith
  have hu₀_ne_b : u₀ ≠ b := by
    intro heq
    rw [heq] at hu₀_max
    have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * (besselKQuotient ν (b + t) - besselKQuotient ν b))
        (𝓝[<] 0) (𝓝 (deriv (besselKQuotient ν) b)) :=
      (hasDerivAt_iff_tendsto_slope_zero.mp
        ((hasDerivAt_besselKQuotient ν hb).congr_deriv
          (deriv_besselKQuotient ν hb).symm)).mono_left
        (nhdsWithin_mono 0 fun _ ht ↦ ne_of_lt ht)
    have hge : 0 ≤ deriv (besselKQuotient ν) b := by
      refine ge_of_tendsto hslope ?_
      filter_upwards [Ioo_mem_nhdsLT (sub_neg.mpr hab)] with t ht
      have hmem : b + t ∈ Icc a b := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hmax_bt := isMaxOn_iff.mp hu₀_max (b + t) hmem
      exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr ht.2.le) (sub_nonpos.mpr hmax_bt)
    linarith
  have ha_lt : a < u₀ := lt_of_le_of_ne hu₀_mem.1 hu₀_ne_a.symm
  have hb_lt : u₀ < b := lt_of_le_of_ne hu₀_mem.2 hu₀_ne_b
  have hloc : IsLocalMax (besselKQuotient ν) u₀ :=
    hu₀_max.isLocalMax (Icc_mem_nhds ha_lt hb_lt)
  exact ⟨u₀, ha.trans ha_lt, hloc, hloc.deriv_eq_zero⟩

/-- Every open-range quotient (`|ν| < 1`) attains at least one interior local maximum on `(0, ∞)`.
-/
theorem exists_isLocalMax_besselKQuotient_of_abs_lt_one {ν : ℝ} (hν : |ν| < 1) :
    ∃ u₀ > 0, IsLocalMax (besselKQuotient ν) u₀ := by
  obtain ⟨u₀, hu₀, hloc, _⟩ :=
    exists_isLocalMax_and_deriv_eq_zero_besselKQuotient_of_abs_lt_one hν
  exact ⟨u₀, hu₀, hloc⟩

/-- Concrete open-range witness at `ν = 0` (`\label{prop:K-nonmonotone}`): `besselKQuotient 0` is
neither nondecreasing nor nonincreasing on `(0, ∞)`. -/
theorem not_monotoneOn_and_not_antitoneOn_besselKQuotient_witness_zero :
    ¬ MonotoneOn (besselKQuotient 0) (Ioi 0) ∧ ¬ AntitoneOn (besselKQuotient 0) (Ioi 0) :=
  not_monotoneOn_and_not_antitoneOn_besselKQuotient_of_abs_lt_one (by norm_num)

/-- Concrete open-range witness at `ν = 0` (`\label{prop:K-nonmonotone}`): `besselKQuotient 0`
attains an interior local maximum on `(0, ∞)`. -/
theorem exists_isLocalMax_besselKQuotient_witness_zero :
    ∃ u₀ > 0, IsLocalMax (besselKQuotient 0) u₀ :=
  exists_isLocalMax_besselKQuotient_of_abs_lt_one (by norm_num)

/-! ### 2. Half-order unimodality (`ν = 1 / 2`) -/

/-- The unique positive critical point `(√2 - 1) / 2` of the half-order quotient
`besselKQuotient (1 / 2)` on `(0, ∞)`. -/
def halfOrderCritPoint : ℝ :=
  (Real.sqrt 2 - 1) / 2

/-- Unfolds `halfOrderCritPoint` to `(Real.sqrt 2 - 1) / 2`. -/
theorem halfOrderCritPoint_def : halfOrderCritPoint = (Real.sqrt 2 - 1) / 2 := by rfl

/-- Strict positivity `0 < halfOrderCritPoint`. -/
theorem halfOrderCritPoint_pos : 0 < halfOrderCritPoint := by
  rw [halfOrderCritPoint_def]
  have h1 : (1 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  linarith

private lemma halfOrder_quad_factor (u : ℝ) :
    u ^ 2 + u - 1 / 4 = (u - halfOrderCritPoint) * (u + (Real.sqrt 2 + 1) / 2) := by
  rw [halfOrderCritPoint_def]
  linear_combination (Real.sq_sqrt zero_le_two) / 4

/-- Closed form of `besselKQuotient (1 / 2) u` for `0 < u`:
`K_{1 / 2}'(u) / K_{1 / 2}(u) ^ 2 = -(√(π / 2))⁻¹ * exp u * (√u + 1 / (2 * √u))`. -/
theorem besselKQuotient_one_half {u : ℝ} (hu : 0 < u) :
    besselKQuotient (1 / 2) u =
      -(Real.sqrt (π / 2))⁻¹ * Real.exp u * (Real.sqrt u + 1 / (2 * Real.sqrt u)) := by
  have hK_pos : 0 < Real.besselK (1 / 2) u := Real.besselK_pos (1 / 2) hu
  have hlog := Real.neg_deriv_div_besselK_one_half hu
  have hd : deriv (Real.besselK (1 / 2)) u = -(1 + 1 / (2 * u)) * Real.besselK (1 / 2) u := by
    field_simp [hK_pos.ne'] at hlog ⊢
    linarith
  have hsqrt : Real.sqrt (π / (2 * u)) = Real.sqrt (π / 2) / Real.sqrt u := by
    rw [show π / (2 * u) = (π / 2) / u by ring, Real.sqrt_div (by positivity)]
  rw [besselKQuotient_def, sq, hd, mul_div_mul_right _ _ hK_pos.ne', Real.besselK_one_half hu,
    hsqrt, Real.exp_neg]
  have hs_ne : Real.sqrt u ≠ 0 := (Real.sqrt_pos.mpr hu).ne'
  have hc_ne : Real.sqrt (π / 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have he_ne : Real.exp u ≠ 0 := (Real.exp_pos u).ne'
  field_simp [hu.ne', hs_ne, hc_ne, he_ne]
  rw [Real.sq_sqrt hu.le]
  ring

/-- Closed form of the half-order Riccati numerator
`besselKRiccatiNum (1 / 2) u = -(u ^ 2 + u - 1 / 4)` for `0 < u`. -/
theorem besselKRiccatiNum_one_half {u : ℝ} (hu : 0 < u) :
    besselKRiccatiNum (1 / 2) u = -(u ^ 2 + u - 1 / 4) := by
  rw [besselKRiccatiNum_eq_besselKLogDeriv, Real.besselKLogDeriv_one_half hu]
  ring

/-- Closed form of `deriv (besselKQuotient (1 / 2)) u` for `0 < u`:
`g_{1 / 2}'(u) = -(√(π / 2))⁻¹ * exp u / (u * √u) * (u ^ 2 + u - 1 / 4)`. -/
theorem deriv_besselKQuotient_one_half {u : ℝ} (hu : 0 < u) :
    deriv (besselKQuotient (1 / 2)) u =
      -(Real.sqrt (π / 2))⁻¹ * Real.exp u / (u * Real.sqrt u) * (u ^ 2 + u - 1 / 4) := by
  have hsqrt : Real.sqrt (π / (2 * u)) = Real.sqrt (π / 2) / Real.sqrt u := by
    rw [show π / (2 * u) = (π / 2) / u by ring, Real.sqrt_div (by positivity)]
  rw [deriv_besselKQuotient (1 / 2) hu, besselKRiccatiNum_one_half hu, Real.besselK_one_half hu,
    hsqrt, Real.exp_neg]
  have hs_ne : Real.sqrt u ≠ 0 := (Real.sqrt_pos.mpr hu).ne'
  have hc_ne : Real.sqrt (π / 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have he_ne : Real.exp u ≠ 0 := (Real.exp_pos u).ne'
  field_simp [hu.ne', hs_ne, hc_ne, he_ne]
  rw [Real.sq_sqrt hu.le]
  ring

/-- On `(0, halfOrderCritPoint)`, `deriv (besselKQuotient (1 / 2)) u > 0`. -/
theorem deriv_besselKQuotient_one_half_pos {u : ℝ} (hu : u ∈ Ioo 0 halfOrderCritPoint) :
    0 < deriv (besselKQuotient (1 / 2)) u := by
  rw [deriv_besselKQuotient_pos_iff (1 / 2) hu.1, besselKRiccatiNum_one_half hu.1,
    halfOrder_quad_factor]
  have hpos : 0 < u + (Real.sqrt 2 + 1) / 2 := by
    have := hu.1
    positivity
  have hneg : u - halfOrderCritPoint < 0 := sub_neg.mpr hu.2
  nlinarith

/-- On `(halfOrderCritPoint, ∞)`, `deriv (besselKQuotient (1 / 2)) u < 0`. -/
theorem deriv_besselKQuotient_one_half_neg {u : ℝ} (hu : halfOrderCritPoint < u) :
    deriv (besselKQuotient (1 / 2)) u < 0 := by
  have hu0 : 0 < u := halfOrderCritPoint_pos.trans hu
  rw [deriv_besselKQuotient_neg_iff (1 / 2) hu0, besselKRiccatiNum_one_half hu0,
    halfOrder_quad_factor]
  have hpos1 : 0 < u - halfOrderCritPoint := sub_pos.mpr hu
  have hpos2 : 0 < u + (Real.sqrt 2 + 1) / 2 := by positivity
  nlinarith

/-- On `(0, ∞)`, `deriv (besselKQuotient (1 / 2)) u = 0` if and only if `u = halfOrderCritPoint`. -/
theorem deriv_besselKQuotient_one_half_eq_zero_iff {u : ℝ} (hu : 0 < u) :
    deriv (besselKQuotient (1 / 2)) u = 0 ↔ u = halfOrderCritPoint := by
  rw [deriv_besselKQuotient_eq_zero_iff (1 / 2) hu, besselKRiccatiNum_one_half hu,
    halfOrder_quad_factor, neg_eq_zero, mul_eq_zero]
  have hne : u + (Real.sqrt 2 + 1) / 2 ≠ 0 := by positivity
  rw [or_iff_left hne, sub_eq_zero]

/-- Strict increase of `besselKQuotient (1 / 2)` on `(0, halfOrderCritPoint]`. -/
theorem strictMonoOn_besselKQuotient_one_half :
    StrictMonoOn (besselKQuotient (1 / 2)) (Ioc 0 halfOrderCritPoint) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioc 0 halfOrderCritPoint)
    (fun x hx ↦ (hasDerivAt_besselKQuotient (1 / 2) hx.1).continuousAt.continuousWithinAt)
    fun x hx ↦ ?_
  rw [interior_Ioc] at hx
  exact deriv_besselKQuotient_one_half_pos hx

/-- Strict decrease of `besselKQuotient (1 / 2)` on `[halfOrderCritPoint, ∞)`. -/
theorem strictAntiOn_besselKQuotient_one_half :
    StrictAntiOn (besselKQuotient (1 / 2)) (Ici halfOrderCritPoint) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici halfOrderCritPoint)
    (fun x hx ↦
      (hasDerivAt_besselKQuotient (1 / 2)
        (halfOrderCritPoint_pos.trans_le hx)).continuousAt.continuousWithinAt)
    fun x hx ↦ ?_
  rw [interior_Ici] at hx
  exact deriv_besselKQuotient_one_half_neg hx

/-- Strict global maximum property: for every `u > 0` with `u ≠ halfOrderCritPoint`,
`besselKQuotient (1 / 2) u < besselKQuotient (1 / 2) halfOrderCritPoint`. -/
theorem besselKQuotient_one_half_lt_at_critPoint {u : ℝ} (hu : 0 < u)
    (hne : u ≠ halfOrderCritPoint) :
    besselKQuotient (1 / 2) u < besselKQuotient (1 / 2) halfOrderCritPoint := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact strictMonoOn_besselKQuotient_one_half ⟨hu, hlt.le⟩ ⟨halfOrderCritPoint_pos, le_rfl⟩ hlt
  · exact strictAntiOn_besselKQuotient_one_half le_rfl hgt.le hgt

/-- Global maximum on `(0, ∞)`: `halfOrderCritPoint` maximizes `besselKQuotient (1 / 2)` on
`(0, ∞)`. -/
theorem isMaxOn_besselKQuotient_one_half :
    IsMaxOn (besselKQuotient (1 / 2)) (Ioi 0) halfOrderCritPoint := by
  rw [isMaxOn_iff]
  intro u hu
  rcases eq_or_ne u halfOrderCritPoint with rfl | hne
  · exact le_rfl
  · exact (besselKQuotient_one_half_lt_at_critPoint hu hne).le

/-! ### 3. Full monotonicity classification across all real orders -/

/-- For `1 ≤ |ν|` and `0 < u`, the Riccati numerator `besselKRiccatiNum ν u` is strictly negative.
-/
theorem besselKRiccatiNum_neg_of_one_le_abs {ν u : ℝ} (hν : 1 ≤ |ν|) (hu : 0 < u) :
    besselKRiccatiNum ν u < 0 := by
  set L : ℝ := Real.besselKLogDeriv ν u
  have hrad : Real.sqrt (u ^ 2 + ν ^ 2) < L := Real.sqrt_sq_add_sq_lt_besselKLogDeriv ν hu
  have hν_sq : 1 ≤ ν ^ 2 := by
    rw [← sq_abs]
    nlinarith
  have hsum : 1 < u ^ 2 + ν ^ 2 := by nlinarith [sq_pos_of_pos hu]
  have h1_lt_L : 1 < L := (Real.lt_sqrt_of_sq_lt (by linarith)).trans hrad
  have hsq_lt : u ^ 2 + ν ^ 2 < L ^ 2 := by
    have hpow := pow_lt_pow_left₀ hrad (Real.sqrt_nonneg _) two_ne_zero
    rwa [Real.sq_sqrt (by positivity)] at hpow
  rw [besselKRiccatiNum_eq_besselKLogDeriv]
  change u ^ 2 + ν ^ 2 + L - 2 * L ^ 2 < 0
  nlinarith

/-- For `1 ≤ |ν|` and `0 < u`, `deriv (besselKQuotient ν) u < 0`. -/
theorem deriv_besselKQuotient_neg_of_one_le_abs {ν u : ℝ} (hν : 1 ≤ |ν|) (hu : 0 < u) :
    deriv (besselKQuotient ν) u < 0 :=
  (deriv_besselKQuotient_neg_iff ν hu).mpr (besselKRiccatiNum_neg_of_one_le_abs hν hu)

/-- For `1 ≤ |ν|`, `besselKQuotient ν` is strictly decreasing on `(0, ∞)`. -/
theorem strictAntiOn_besselKQuotient_of_one_le_abs {ν : ℝ} (hν : 1 ≤ |ν|) :
    StrictAntiOn (besselKQuotient ν) (Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (fun x hx ↦ (hasDerivAt_besselKQuotient ν hx).continuousAt.continuousWithinAt)
    fun x hx ↦ ?_
  rw [interior_Ioi] at hx
  exact deriv_besselKQuotient_neg_of_one_le_abs hν hx

/-- Full strict monotonicity classification: `besselKQuotient ν` is strictly decreasing on `(0, ∞)`
if and only if `1 ≤ |ν|`. -/
theorem strictAntiOn_besselKQuotient_iff {ν : ℝ} :
    StrictAntiOn (besselKQuotient ν) (Ioi 0) ↔ 1 ≤ |ν| := by
  refine ⟨fun h ↦ le_of_not_gt fun hlt ↦ ?_, strictAntiOn_besselKQuotient_of_one_le_abs⟩
  exact not_antitoneOn_besselKQuotient_of_abs_lt_one hlt h.antitoneOn

/-- Nonstrict monotonicity classification: `besselKQuotient ν` is nonincreasing on `(0, ∞)` if and
only if `1 ≤ |ν|`. -/
theorem antitoneOn_besselKQuotient_iff {ν : ℝ} :
    AntitoneOn (besselKQuotient ν) (Ioi 0) ↔ 1 ≤ |ν| := by
  refine ⟨fun h ↦ le_of_not_gt fun hlt ↦ not_antitoneOn_besselKQuotient_of_abs_lt_one hlt h,
    fun h ↦ (strictAntiOn_besselKQuotient_of_one_le_abs h).antitoneOn⟩

/-- Unbundled form of the full monotonicity classification directly on
`u ↦ deriv (Real.besselK ν) u / Real.besselK ν u ^ 2` over `(0, ∞)`. -/
theorem strictAntiOn_deriv_besselK_div_sq_iff {ν : ℝ} :
    StrictAntiOn (fun u : ℝ ↦ deriv (Real.besselK ν) u / Real.besselK ν u ^ 2) (Ioi 0) ↔
      1 ≤ |ν| := by
  have hfun : (fun u : ℝ ↦ deriv (Real.besselK ν) u / Real.besselK ν u ^ 2) = besselKQuotient ν :=
    funext fun u ↦ (besselKQuotient_def ν u).symm
  rw [hfun, strictAntiOn_besselKQuotient_iff]

/-- Concrete closed-range witness at `ν = 1` (`\label{thm:K-classification}`): `besselKQuotient 1`
is strictly decreasing on `(0, ∞)`. -/
theorem strictAntiOn_besselKQuotient_witness_one :
    StrictAntiOn (besselKQuotient 1) (Ioi 0) :=
  strictAntiOn_besselKQuotient_iff.mpr (by norm_num)

/-- Concrete unbundled witness at `ν = 1` (`\label{thm:K-classification}`):
`u ↦ deriv (Real.besselK 1) u / Real.besselK 1 u ^ 2` is strictly decreasing on `(0, ∞)`. -/
theorem strictAntiOn_deriv_besselK_div_sq_witness_one :
    StrictAntiOn (fun u : ℝ ↦ deriv (Real.besselK 1) u / Real.besselK 1 u ^ 2) (Ioi 0) :=
  strictAntiOn_deriv_besselK_div_sq_iff.mpr (by norm_num)

/-! ### 4. Endpoint failure for Baricz–Ponnusamy–Vuorinen Question 7 -/

/-- The positive root `(1 + √2) / 2` of `u ^ 2 - u - 1 / 4`, where `u ↦ u ^ 2 * K_{1 / 2}'(u)`
changes from strictly decreasing to strictly increasing. -/
def question7Root : ℝ :=
  (1 + Real.sqrt 2) / 2

/-- Unfolds `question7Root` to `(1 + Real.sqrt 2) / 2`. -/
theorem question7Root_def : question7Root = (1 + Real.sqrt 2) / 2 := by rfl

/-- Enclosure `1 < question7Root < 2`, placing the sign-change root strictly inside `(1, 2)`. -/
theorem one_lt_question7Root_and_lt_two : 1 < question7Root ∧ question7Root < 2 := by
  rw [question7Root_def]
  have hlo : (1 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hhi : Real.sqrt 2 < 2 :=
    lt_of_pow_lt_pow_left₀ 2 zero_le_two (by rw [Real.sq_sqrt zero_le_two]; norm_num)
  exact ⟨by linarith, by linarith⟩

private lemma question7_quad_factor (u : ℝ) :
    u ^ 2 - u - 1 / 4 = (u - question7Root) * (u + halfOrderCritPoint) := by
  rw [question7Root_def, halfOrderCritPoint_def]
  linear_combination (Real.sq_sqrt zero_le_two) / 4

/-- Closed form of `u ^ 2 * deriv (Real.besselK (1 / 2)) u` for `0 < u`:
`u ^ 2 * K_{1 / 2}'(u) = -√(π / 2) * exp (-u) * (u * √u + √u / 2)`. -/
theorem sq_mul_deriv_besselK_one_half {u : ℝ} (hu : 0 < u) :
    u ^ 2 * deriv (Real.besselK (1 / 2)) u =
      -Real.sqrt (π / 2) * Real.exp (-u) * (u * Real.sqrt u + Real.sqrt u / 2) := by
  have hK_pos : 0 < Real.besselK (1 / 2) u := Real.besselK_pos (1 / 2) hu
  have hlog := Real.neg_deriv_div_besselK_one_half hu
  have hd : deriv (Real.besselK (1 / 2)) u = -(1 + 1 / (2 * u)) * Real.besselK (1 / 2) u := by
    field_simp [hK_pos.ne'] at hlog ⊢
    linarith
  have hsqrt : Real.sqrt (π / (2 * u)) = Real.sqrt (π / 2) / Real.sqrt u := by
    rw [show π / (2 * u) = (π / 2) / u by ring, Real.sqrt_div (by positivity)]
  rw [hd, Real.besselK_one_half hu, hsqrt]
  have hs_ne : Real.sqrt u ≠ 0 := (Real.sqrt_pos.mpr hu).ne'
  field_simp [hu.ne', hs_ne]
  rw [Real.sq_sqrt hu.le]

/-- Derivative of `y ↦ y ^ 2 * deriv (Real.besselK ν) y` at `u > 0` via the modified Bessel
differential equation. -/
private lemma hasDerivAt_sq_mul_deriv_besselK (ν : ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun y : ℝ ↦ y ^ 2 * deriv (Real.besselK ν) y)
      ((u ^ 2 + ν ^ 2 - Real.besselKLogDeriv ν u) * Real.besselK ν u) u := by
  have hK_pos : 0 < Real.besselK ν u := Real.besselK_pos ν hu
  have hevK : deriv (Real.besselK ν) =ᶠ[𝓝 u]
      fun y ↦ -(Real.besselK (ν - 1) y + Real.besselK (ν + 1) y) / 2 := by
    filter_upwards [eventually_gt_nhds hu] with y hy using Real.deriv_besselK_eq_neg_add_div ν hy
  have hd2' := ((((Real.hasDerivAt_besselK (ν - 1) hu).add
    (Real.hasDerivAt_besselK (ν + 1) hu)).neg).div_const 2).congr_of_eventuallyEq hevK
  have hd2 : HasDerivAt (deriv (Real.besselK ν)) (deriv (deriv (Real.besselK ν)) u) u :=
    hd2'.congr_deriv hd2'.deriv.symm
  have hode := Real.sq_mul_deriv_deriv_besselK_sub ν hu
  refine ((hasDerivAt_pow 2 u).mul hd2).congr_deriv ?_
  rw [Real.besselKLogDeriv_def]
  field_simp [hK_pos.ne']
  linear_combination hode

/-- `HasDerivAt` formula for `y ↦ y ^ 2 * deriv (Real.besselK (1 / 2)) y` at `u > 0`:
`(d / du) (u ^ 2 * K_{1 / 2}'(u)) = √(π / 2) * exp (-u) / √u * (u ^ 2 - u - 1 / 4)`. -/
theorem hasDerivAt_sq_mul_deriv_besselK_one_half {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun y : ℝ ↦ y ^ 2 * deriv (Real.besselK (1 / 2)) y)
      (Real.sqrt (π / 2) * Real.exp (-u) / Real.sqrt u * (u ^ 2 - u - 1 / 4)) u := by
  refine (hasDerivAt_sq_mul_deriv_besselK (1 / 2) hu).congr_deriv ?_
  have hsqrt : Real.sqrt (π / (2 * u)) = Real.sqrt (π / 2) / Real.sqrt u := by
    rw [show π / (2 * u) = (π / 2) / u by ring, Real.sqrt_div (by positivity)]
  rw [Real.besselKLogDeriv_one_half hu, Real.besselK_one_half hu, hsqrt]
  ring

/-- Closed form of `deriv (fun y : ℝ ↦ y ^ 2 * deriv (Real.besselK (1 / 2)) y) u` for `0 < u`. -/
theorem deriv_sq_mul_deriv_besselK_one_half {u : ℝ} (hu : 0 < u) :
    deriv (fun y : ℝ ↦ y ^ 2 * deriv (Real.besselK (1 / 2)) y) u =
      Real.sqrt (π / 2) * Real.exp (-u) / Real.sqrt u * (u ^ 2 - u - 1 / 4) :=
  (hasDerivAt_sq_mul_deriv_besselK_one_half hu).deriv

/-- For `question7Root < u`, the derivative of `y ↦ y ^ 2 * deriv (Real.besselK (1 / 2)) y` is
strictly positive. -/
theorem deriv_sq_mul_deriv_besselK_one_half_pos {u : ℝ} (hu : question7Root < u) :
    0 < deriv (fun y : ℝ ↦ y ^ 2 * deriv (Real.besselK (1 / 2)) y) u := by
  have hu0 : 0 < u := (zero_lt_one.trans one_lt_question7Root_and_lt_two.1).trans hu
  rw [deriv_sq_mul_deriv_besselK_one_half hu0, question7_quad_factor]
  have hpre : 0 < Real.sqrt (π / 2) * Real.exp (-u) / Real.sqrt u := by
    have := Real.sqrt_pos.mpr hu0
    have := Real.sqrt_pos.mpr (by positivity : 0 < π / 2)
    positivity
  have h1 : 0 < u - question7Root := sub_pos.mpr hu
  have h2 : 0 < u + halfOrderCritPoint := add_pos hu0 halfOrderCritPoint_pos
  positivity

/-- For `u ∈ (0, question7Root)`, the derivative of `y ↦ y ^ 2 * deriv (Real.besselK (1 / 2)) y`
is strictly negative. -/
theorem deriv_sq_mul_deriv_besselK_one_half_neg {u : ℝ} (hu : u ∈ Ioo 0 question7Root) :
    deriv (fun y : ℝ ↦ y ^ 2 * deriv (Real.besselK (1 / 2)) y) u < 0 := by
  rw [deriv_sq_mul_deriv_besselK_one_half hu.1, question7_quad_factor]
  have hpre : 0 < Real.sqrt (π / 2) * Real.exp (-u) / Real.sqrt u := by
    have := Real.sqrt_pos.mpr hu.1
    have := Real.sqrt_pos.mpr (by positivity : 0 < π / 2)
    positivity
  have h1 : u - question7Root < 0 := sub_neg.mpr hu.2
  have h2 : 0 < u + halfOrderCritPoint := add_pos hu.1 halfOrderCritPoint_pos
  exact mul_neg_of_pos_of_neg hpre (mul_neg_of_neg_of_pos h1 h2)

/-- Strict increase of `y ↦ y ^ 2 * deriv (Real.besselK (1 / 2)) y` on `[question7Root, ∞)`. -/
theorem strictMonoOn_sq_mul_deriv_besselK_one_half :
    StrictMonoOn (fun y : ℝ ↦ y ^ 2 * deriv (Real.besselK (1 / 2)) y) (Ici question7Root) := by
  have hr_pos : 0 < question7Root := zero_lt_one.trans one_lt_question7Root_and_lt_two.1
  refine strictMonoOn_of_deriv_pos (convex_Ici question7Root)
    (fun x hx ↦
      (hasDerivAt_sq_mul_deriv_besselK_one_half
        (hr_pos.trans_le hx)).continuousAt.continuousWithinAt)
    fun x hx ↦ ?_
  rw [interior_Ici] at hx
  exact deriv_sq_mul_deriv_besselK_one_half_pos hx

/-- Strict increase of `y ↦ y ^ 2 * deriv (Real.besselK (1 / 2)) y` on `(question7Root, 2)`. -/
theorem strictMonoOn_sq_mul_deriv_besselK_one_half_Ioo :
    StrictMonoOn (fun y : ℝ ↦ y ^ 2 * deriv (Real.besselK (1 / 2)) y) (Ioo question7Root 2) :=
  strictMonoOn_sq_mul_deriv_besselK_one_half.mono fun _ hu ↦ hu.1.le

/-- At `ν = 1 / 2`, `y ↦ y ^ 2 * deriv (Real.besselK (1 / 2)) y` is not nonincreasing on `(0, 2)`.
-/
theorem not_antitoneOn_sq_mul_deriv_besselK_one_half_Ioo_two :
    ¬ AntitoneOn (fun y : ℝ ↦ y ^ 2 * deriv (Real.besselK (1 / 2)) y) (Ioo 0 2) := by
  intro hanti
  obtain ⟨hr1, hr2⟩ := one_lt_question7Root_and_lt_two
  let m : ℝ := (question7Root + 2) / 2
  have hrm : question7Root < m := by dsimp only [m]; linarith
  have hm2 : m < 2 := by dsimp only [m]; linarith
  have hr_mem : question7Root ∈ Ioo (0 : ℝ) 2 := ⟨by linarith, hr2⟩
  have hm_mem : m ∈ Ioo (0 : ℝ) 2 := ⟨by linarith, hm2⟩
  have hlt := strictMonoOn_sq_mul_deriv_besselK_one_half le_rfl hrm.le hrm
  have hge := hanti hr_mem hm_mem hrm.le
  linarith

/-- At `ν = 1 / 2`, `y ↦ y ^ 2 * deriv (Real.besselK (1 / 2)) y` is not strictly decreasing on
`(0, 2)`. -/
theorem not_strictAntiOn_sq_mul_deriv_besselK_one_half_Ioo_two :
    ¬ StrictAntiOn (fun y : ℝ ↦ y ^ 2 * deriv (Real.besselK (1 / 2)) y) (Ioo 0 2) :=
  fun h ↦ not_antitoneOn_sq_mul_deriv_besselK_one_half_Ioo_two h.antitoneOn

/-- Negative resolution of Baricz–Ponnusamy–Vuorinen Question 7: it is false that for every order
`|ν| ≤ 1 / 2`, `u ↦ u ^ 2 * deriv (Real.besselK ν) u` is strictly decreasing on `(0, 2)`. -/
theorem not_forall_strictAntiOn_sq_mul_deriv_besselK_Ioo_two :
    ¬ ∀ ν : ℝ, |ν| ≤ 1 / 2 →
      StrictAntiOn (fun u : ℝ ↦ u ^ 2 * deriv (Real.besselK ν) u) (Ioo 0 2) :=
  fun h ↦ not_strictAntiOn_sq_mul_deriv_besselK_one_half_Ioo_two (h (1 / 2) (by norm_num))

/-- Sharpness of the safe subinterval `(0, 1]`: at `ν = 1 / 2`,
`y ↦ y ^ 2 * deriv (Real.besselK (1 / 2)) y` is strictly decreasing on `(0, 1]` because
`1 < question7Root`. -/
theorem strictAntiOn_sq_mul_deriv_besselK_one_half_Ioc_one :
    StrictAntiOn (fun y : ℝ ↦ y ^ 2 * deriv (Real.besselK (1 / 2)) y) (Ioc 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 1)
    (fun x hx ↦
      (hasDerivAt_sq_mul_deriv_besselK_one_half hx.1).continuousAt.continuousWithinAt)
    fun x hx ↦ ?_
  rw [interior_Ioc] at hx
  exact deriv_sq_mul_deriv_besselK_one_half_neg
    ⟨hx.1, hx.2.trans one_lt_question7Root_and_lt_two.1⟩

end Papers.arxiv_2607_05538

end
