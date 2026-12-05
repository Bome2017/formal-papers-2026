module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Jiang, Haomin Bai, Zechao Li,
   "Last-Iterate Convergence of Clipped SGD with Linear Decay", arXiv:2610.18555 (v1),
   https://arxiv.org/abs/2610.18555v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Martingale.Concentration
public import Papers.arxiv_2610_18555.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Clipping Error Bounds and Martingale Concentration Lemmas (Appendix A.3–A.4)

Probabilistic clipping-error and martingale concentration lemmas for
*Last-Iterate Convergence of Clipped SGD with Linear Decay* (`arXiv:2610.18555v1`),
Appendix A.3 and Appendix A.4:

* **Lemma 6**: `clipping_error_bounds_cond` (conditional `p`-th moment
  bound `ν`) and `clipping_error_bounds` (constant `p`-th moment bound `σ ^ p`), bounding the
  almost-sure magnitude, bias, variance, and centered-noise magnitude of `clip g lam - h`.
* **Lemma 7**: `nonneg_adapted_sum_tail_bound`, exponential
  supermartingale tail bound for bounded nonnegative adapted processes with bounded predictable
  compensator sum.
* **Lemma 8**: `freedman_martingale_max_bound`, maximal Freedman
  concentration inequality derived from
  `MeasureTheory.Supermartingale.measureReal_exists_ge_and_predictableQuadVariation_le`.

## Main declarations

* `Papers.arxiv_2610_18555.clipping_error_bounds_cond`
* `Papers.arxiv_2610_18555.clipping_error_bounds`
* `Papers.arxiv_2610_18555.nonneg_adapted_sum_tail_bound`
* `Papers.arxiv_2610_18555.freedman_martingale_max_bound`

## Source correspondence

* Appendix A.3: `clipping_error_bounds_cond`, `clipping_error_bounds`.
* Appendix A.4: `nonneg_adapted_sum_tail_bound`.
* Appendix A.4: `freedman_martingale_max_bound`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal InnerProductSpace ProbabilityTheory

namespace Papers.arxiv_2610_18555

/-! ### 1. Lemma 6: Clipping Error Decomposition and Moment Bounds -/

section ClippingError

private lemma rpow_two_sub_le_two_mul {lam p : ℝ} (hlam : 0 < lam) (hp1 : 1 < p) :
    ((3 / 2) * lam) ^ (2 - p) ≤ 2 * lam ^ (2 - p) := by
  have hpow : (3 / 2 : ℝ) ^ (2 - p) ≤ 2 := by
    calc (3 / 2 : ℝ) ^ (2 - p) ≤ (3 / 2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ ≤ 2 := by rw [Real.rpow_one]; norm_num
  rw [Real.mul_rpow (by norm_num) hlam.le]
  exact mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hlam.le _)

private lemma rpow_one_sub_le_two_mul {lam p : ℝ} (hlam : 0 < lam) (hp2 : p ≤ 2) :
    (lam / 2) ^ (1 - p) ≤ 2 * lam ^ (1 - p) := by
  have hinv : (lam / 2) ^ (1 - p) = (2 : ℝ) ^ (p - 1) * lam ^ (1 - p) := by
    rw [Real.div_rpow hlam.le (by norm_num : (0 : ℝ) ≤ 2), div_eq_mul_inv,
      ← Real.rpow_neg (by norm_num), neg_sub, mul_comm]
  have hpow : (2 : ℝ) ^ (p - 1) ≤ 2 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (show p - 1 ≤ 1 by linarith)).trans_eq
      (Real.rpow_one 2)
  rw [hinv]
  exact mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hlam.le _)

private lemma norm_clip_sub_self_le_rpow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {lam p : ℝ} (hlam : 0 < lam) (hp1 : 1 < p) {h g ε : E}
    (hh : ‖h‖ ≤ lam / 2) (hg : g = h + ε) :
    ‖clip g lam - g‖ ≤ (lam / 2) ^ (1 - p) * ‖ε‖ ^ p := by
  by_cases hle : ‖g‖ ≤ lam
  · rw [clip_of_norm_le hle, sub_self, norm_zero]
    exact mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (norm_nonneg _) _)
  · have hlt : lam < ‖g‖ := not_le.mp hle
    have hg_pos : 0 < ‖g‖ := hlam.trans hlt
    have hdiff : ‖clip g lam - g‖ = ‖g‖ - lam := by
      rw [clip_of_lt_norm hlt, show (lam / ‖g‖) • g - g = (lam / ‖g‖ - 1) • g by
        rw [sub_smul, one_smul], norm_smul, Real.norm_eq_abs,
        abs_of_nonpos (sub_nonpos.mpr ((div_le_one hg_pos).mpr hlt.le))]
      field_simp; ring
    have htri : ‖g‖ ≤ ‖h‖ + ‖ε‖ := hg ▸ norm_add_le h ε
    have hε_gt : lam / 2 < ‖ε‖ := by linarith
    have hε_pos : 0 < ‖ε‖ := (by linarith : (0 : ℝ) < lam / 2).trans hε_gt
    have hexp : ‖ε‖ ^ (1 - p) ≤ (lam / 2) ^ (1 - p) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) hε_gt.le (by linarith)
    calc ‖clip g lam - g‖ = ‖g‖ - lam := hdiff
      _ ≤ ‖ε‖ := by linarith
      _ = ‖ε‖ ^ (1 - p) * ‖ε‖ ^ p := by
          rw [← Real.rpow_add hε_pos, sub_add_cancel, Real.rpow_one]
      _ ≤ (lam / 2) ^ (1 - p) * ‖ε‖ ^ p :=
          mul_le_mul_of_nonneg_right hexp (Real.rpow_nonneg (norm_nonneg _) _)

private lemma integrable_of_integrable_norm_rpow
    {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {E : Type*} [NormedAddCommGroup E] {ε : Ω → E} {p : ℝ}
    (hε_meas : StronglyMeasurable[m0] ε) (hp1 : 1 < p)
    (hεp_int : Integrable (fun ω ↦ ‖ε ω‖ ^ p) μ) :
    Integrable ε μ := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hmem_p : MemLp ε (ENNReal.ofReal p) μ := by
    rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
      (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top]
    · rw [ENNReal.toReal_ofReal hp0.le]
      have hlint : ∫⁻ ω, ‖ε ω‖ₑ ^ p ∂μ = ∫⁻ ω, ‖‖ε ω‖ ^ p‖ₑ ∂μ := by
        refine lintegral_congr fun ω ↦ ?_
        rw [← ofReal_norm, ← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
      exact hlint ▸ hεp_int.2
    · exact hε_meas.aestronglyMeasurable
  exact (hmem_p.mono_exponent (by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1.le)).integrable le_rfl

/-- **Lemma 6 (`\label{lem:clip}`, conditional moment bound)**: on a probability space
`(Ω, m0, μ)` with sub-σ-algebra `𝒢 ≤ m0`, if `h` is `𝒢`-measurable with `‖h‖ ≤ lam / 2` a.s.,
`g = h + ε` with `μ[ε | 𝒢] = 0` a.s., and `μ[‖ε‖ ^ p | 𝒢] ≤ ν` a.s. (`0 < lam`, `1 < p ≤ 2`),
then `e = clip g lam - h`, `b = μ[e | 𝒢]`, and `ξ = e - b` satisfy the pathwise and conditional
second-moment bounds of Lemma 6. -/
theorem clipping_error_bounds_cond
    {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {𝒢 : MeasurableSpace Ω} (hm𝒢 : 𝒢 ≤ m0)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {lam p : ℝ} (hlam : 0 < lam) (hp1 : 1 < p) (hp2 : p ≤ 2)
    {h g ε : Ω → E} (hh : StronglyMeasurable[𝒢] h)
    (hh_bdd : ∀ᵐ ω ∂μ, ‖h ω‖ ≤ lam / 2)
    (hg : StronglyMeasurable[m0] g) (hg_eq : ∀ ω, g ω = h ω + ε ω)
    (hεp_int : Integrable (fun ω ↦ ‖ε ω‖ ^ p) μ)
    (hε_mean : μ[ε | 𝒢] =ᵐ[μ] 0)
    {ν : Ω → ℝ}
    (hν_nonneg : ∀ᵐ ω ∂μ, 0 ≤ ν ω)
    (hεp_cond : μ[fun ω ↦ ‖ε ω‖ ^ p | 𝒢] ≤ᵐ[μ] ν) :
    let e : Ω → E := fun ω ↦ clip (g ω) lam - h ω
    let b : Ω → E := μ[e | 𝒢]
    let ξ : Ω → E := fun ω ↦ e ω - b ω
    (∀ᵐ ω ∂μ, ‖e ω‖ ≤ (3 / 2) * lam) ∧
    (μ[fun ω ↦ ‖e ω‖ ^ 2 | 𝒢] ≤ᵐ[μ] fun ω ↦ 2 * ν ω * lam ^ (2 - p)) ∧
    (∀ᵐ ω ∂μ, ‖b ω‖ ≤ 2 * ν ω * lam ^ (1 - p)) ∧
    (∀ᵐ ω ∂μ, ‖ξ ω‖ ≤ 2 * lam) ∧
    (μ[fun ω ↦ ‖ξ ω‖ ^ 2 | 𝒢] ≤ᵐ[μ] fun ω ↦ 2 * ν ω * lam ^ (2 - p)) ∧
    (μ[ξ | 𝒢] =ᵐ[μ] 0) := by
  intro e b ξ
  have hh_m0 : StronglyMeasurable[m0] h := hh.mono hm𝒢
  have hε_meas : StronglyMeasurable[m0] ε := by
    have hsub : ε = fun ω ↦ g ω - h ω := by ext ω; rw [hg_eq ω, add_sub_cancel_left]
    exact hsub ▸ hg.sub hh_m0
  have hε_int : Integrable ε μ := integrable_of_integrable_norm_rpow hε_meas hp1 hεp_int
  have hclip_meas : StronglyMeasurable[m0] (fun ω ↦ clip (g ω) lam) :=
    (continuous_clip hlam.le).comp_stronglyMeasurable hg
  have hclip_int : Integrable (fun ω ↦ clip (g ω) lam) μ :=
    Integrable.of_bound hclip_meas.aestronglyMeasurable lam
      (ae_of_all _ fun ω ↦ norm_clip_le hlam.le)
  have hh_int : Integrable h μ :=
    Integrable.of_bound hh_m0.aestronglyMeasurable (lam / 2) hh_bdd
  have he_meas : StronglyMeasurable[m0] e := hclip_meas.sub hh_m0
  have he_bdd : ∀ᵐ ω ∂μ, ‖e ω‖ ≤ (3 / 2) * lam := by
    filter_upwards [hh_bdd] with ω hω
    calc ‖e ω‖ ≤ ‖clip (g ω) lam‖ + ‖h ω‖ := norm_sub_le _ _
      _ ≤ lam + lam / 2 := add_le_add (norm_clip_le hlam.le) hω
      _ = (3 / 2) * lam := by ring
  have he_int : Integrable e μ :=
    Integrable.of_bound he_meas.aestronglyMeasurable ((3 / 2) * lam) he_bdd
  have hb_meas : StronglyMeasurable[𝒢] b := stronglyMeasurable_condExp
  have hb_int : Integrable b μ := integrable_condExp
  have he2_int : Integrable (fun ω ↦ ‖e ω‖ ^ 2) μ := by
    refine Integrable.of_bound (he_meas.norm.pow 2).aestronglyMeasurable (((3 / 2) * lam) ^ 2) ?_
    filter_upwards [he_bdd] with ω hω
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) hω 2
  -- 2. Conditional second moment of `e`
  have he2_cond : μ[fun ω ↦ ‖e ω‖ ^ 2 | 𝒢] ≤ᵐ[μ] fun ω ↦ 2 * ν ω * lam ^ (2 - p) := by
    let C₂ : ℝ := ((3 / 2) * lam) ^ (2 - p)
    have hpt : (fun ω ↦ ‖e ω‖ ^ 2) ≤ᵐ[μ] fun ω ↦ C₂ * ‖ε ω‖ ^ p := by
      filter_upwards [hh_bdd, he_bdd] with ω hω heω
      have hclip_h : clip (h ω) lam = h ω := clip_of_norm_le (by linarith)
      have he_le_ε : ‖e ω‖ ≤ ‖ε ω‖ := by
        calc ‖e ω‖ = ‖clip (g ω) lam - clip (h ω) lam‖ := by simp only [e, hclip_h]
          _ ≤ ‖g ω - h ω‖ := norm_clip_sub_clip_le hlam.le (g ω) (h ω)
          _ = ‖ε ω‖ := by rw [hg_eq ω, add_sub_cancel_left]
      by_cases he0 : ‖e ω‖ = 0
      · simp only [he0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (norm_nonneg _) _)
      · have he_pos : 0 < ‖e ω‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm he0)
        rw [show ‖e ω‖ ^ 2 = ‖e ω‖ ^ (2 - p) * ‖e ω‖ ^ p by
          rw [← Real.rpow_add he_pos, sub_add_cancel, Real.rpow_two]]
        exact mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) heω (by linarith))
          (Real.rpow_le_rpow (norm_nonneg _) he_le_ε (by linarith))
          (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (by positivity) _)
    have hmono := condExp_mono (m := 𝒢) he2_int (hεp_int.const_mul C₂) hpt
    have hsmul : μ[fun ω ↦ C₂ * ‖ε ω‖ ^ p | 𝒢] =ᵐ[μ] C₂ • μ[fun ω ↦ ‖ε ω‖ ^ p | 𝒢] :=
      condExp_smul C₂ (fun ω ↦ ‖ε ω‖ ^ p) 𝒢
    have hC2_le : C₂ ≤ 2 * lam ^ (2 - p) := rpow_two_sub_le_two_mul hlam hp1
    filter_upwards [hmono, hsmul, hεp_cond, hν_nonneg] with ω hm hs hc hν0
    have hs' : μ[fun ω' ↦ C₂ * ‖ε ω'‖ ^ p | 𝒢] ω = C₂ * μ[fun ω' ↦ ‖ε ω'‖ ^ p | 𝒢] ω := hs
    calc μ[fun ω' ↦ ‖e ω'‖ ^ 2 | 𝒢] ω
        ≤ C₂ * μ[fun ω' ↦ ‖ε ω'‖ ^ p | 𝒢] ω := by linarith
      _ ≤ C₂ * ν ω := mul_le_mul_of_nonneg_left hc (Real.rpow_nonneg (by positivity) _)
      _ ≤ (2 * lam ^ (2 - p)) * ν ω := mul_le_mul_of_nonneg_right hC2_le hν0
      _ = 2 * ν ω * lam ^ (2 - p) := by ring
  -- 3. Bias bound `‖b ω‖ ≤ 2 * ν ω * lam ^ (1 - p)`
  have hb_bdd_bias : ∀ᵐ ω ∂μ, ‖b ω‖ ≤ 2 * ν ω * lam ^ (1 - p) := by
    let d : Ω → E := fun ω ↦ clip (g ω) lam - g ω
    have hd_int : Integrable d μ :=
      hclip_int.sub ((hh_int.add hε_int).congr (ae_of_all _ fun ω ↦ (hg_eq ω).symm))
    have he_eq_d : e = d + ε := by ext ω; simp only [e, d, Pi.add_apply, hg_eq ω]; abel
    have hb_eq_d : b =ᵐ[μ] μ[d | 𝒢] := by
      filter_upwards [condExp_add hd_int hε_int 𝒢, hε_mean] with ω ha h0
      change μ[e | 𝒢] ω = μ[d | 𝒢] ω
      rw [he_eq_d]
      simpa [h0] using ha
    let C₁ : ℝ := (lam / 2) ^ (1 - p)
    have hpt_d : (fun ω ↦ ‖d ω‖) ≤ᵐ[μ] fun ω ↦ C₁ * ‖ε ω‖ ^ p := by
      filter_upwards [hh_bdd] with ω hω
      exact norm_clip_sub_self_le_rpow hlam hp1 hω (hg_eq ω)
    have hmono := condExp_mono (m := 𝒢) hd_int.norm (hεp_int.const_mul C₁) hpt_d
    have hsmul : μ[fun ω ↦ C₁ * ‖ε ω‖ ^ p | 𝒢] =ᵐ[μ] C₁ • μ[fun ω ↦ ‖ε ω‖ ^ p | 𝒢] :=
      condExp_smul C₁ (fun ω ↦ ‖ε ω‖ ^ p) 𝒢
    have hC1_le : C₁ ≤ 2 * lam ^ (1 - p) := rpow_one_sub_le_two_mul hlam hp2
    filter_upwards [hb_eq_d, norm_condExp_le d, hmono, hsmul, hεp_cond, hν_nonneg] with
      ω hbd hnorm hm hs hc hν0
    have hs' : μ[fun ω' ↦ C₁ * ‖ε ω'‖ ^ p | 𝒢] ω = C₁ * μ[fun ω' ↦ ‖ε ω'‖ ^ p | 𝒢] ω := hs
    calc ‖b ω‖ = ‖μ[d | 𝒢] ω‖ := by rw [hbd]
      _ ≤ μ[fun ω' ↦ ‖d ω'‖ | 𝒢] ω := hnorm
      _ ≤ C₁ * μ[fun ω' ↦ ‖ε ω'‖ ^ p | 𝒢] ω := by linarith
      _ ≤ C₁ * ν ω := mul_le_mul_of_nonneg_left hc (Real.rpow_nonneg (by linarith) _)
      _ ≤ (2 * lam ^ (1 - p)) * ν ω := mul_le_mul_of_nonneg_right hC1_le hν0
      _ = 2 * ν ω * lam ^ (1 - p) := by ring
  -- 4. Centered noise bound `‖ξ ω‖ ≤ 2 * lam`
  have hξ_bdd : ∀ᵐ ω ∂μ, ‖ξ ω‖ ≤ 2 * lam := by
    have hb_clip : b =ᵐ[μ] fun ω ↦ μ[fun ω' ↦ clip (g ω') lam | 𝒢] ω - h ω := by
      have hch : μ[h | 𝒢] = h := condExp_of_stronglyMeasurable hm𝒢 hh hh_int
      filter_upwards [condExp_sub hclip_int hh_int 𝒢] with ω hω
      change μ[(fun ω' ↦ clip (g ω') lam) - h | 𝒢] ω = _
      rw [hω, Pi.sub_apply, hch]
    have hclip_ce_bdd : ∀ᵐ ω ∂μ, ‖μ[fun ω' ↦ clip (g ω') lam | 𝒢] ω‖ ≤ lam := by
      have hmono := condExp_mono (m := 𝒢) hclip_int.norm (integrable_const lam)
        (ae_of_all _ fun ω ↦ norm_clip_le hlam.le)
      filter_upwards [norm_condExp_le (fun ω' ↦ clip (g ω') lam), hmono] with ω hn hm
      rw [condExp_const hm𝒢 lam] at hm
      exact hn.trans hm
    filter_upwards [hb_clip, hclip_ce_bdd] with ω hbc hcc
    rw [show ξ ω = clip (g ω) lam - μ[fun ω' ↦ clip (g ω') lam | 𝒢] ω by
      simp only [ξ, e, hbc]; abel]
    calc ‖clip (g ω) lam - μ[fun ω' ↦ clip (g ω') lam | 𝒢] ω‖
        ≤ ‖clip (g ω) lam‖ + ‖μ[fun ω' ↦ clip (g ω') lam | 𝒢] ω‖ := norm_sub_le _ _
      _ ≤ lam + lam := add_le_add (norm_clip_le hlam.le) hcc
      _ = 2 * lam := by ring
  -- 5 & 6. Conditional mean zero and conditional second moment of `ξ`
  have hξ_mean : μ[ξ | 𝒢] =ᵐ[μ] 0 := by
    have hcb : μ[b | 𝒢] = b := condExp_of_stronglyMeasurable hm𝒢 hb_meas hb_int
    filter_upwards [condExp_sub he_int hb_int 𝒢] with ω hω
    change μ[e - b | 𝒢] ω = 0
    rw [hω, Pi.sub_apply, hcb, sub_self]
  have hξ2_cond : μ[fun ω ↦ ‖ξ ω‖ ^ 2 | 𝒢] ≤ᵐ[μ] fun ω ↦ 2 * ν ω * lam ^ (2 - p) := by
    have hb_norm_bdd : ∀ᵐ ω ∂μ, ‖b ω‖ ≤ (3 / 2) * lam := by
      have hmono := condExp_mono (m := 𝒢) he_int.norm (integrable_const ((3 / 2) * lam)) he_bdd
      filter_upwards [norm_condExp_le e, hmono] with ω hn hm
      rw [condExp_const hm𝒢 ((3 / 2) * lam)] at hm
      exact hn.trans hm
    have hb2_meas : StronglyMeasurable[𝒢] (fun ω ↦ ‖b ω‖ ^ 2) := hb_meas.norm.pow 2
    have hb2_int : Integrable (fun ω ↦ ‖b ω‖ ^ 2) μ := by
      refine Integrable.of_bound (hb2_meas.mono hm𝒢).aestronglyMeasurable (((3 / 2) * lam) ^ 2) ?_
      filter_upwards [hb_norm_bdd] with ω hω
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) hω 2
    have hib_meas : StronglyMeasurable[m0] (fun ω ↦ ⟪b ω, e ω⟫_ℝ) :=
      Continuous.comp_stronglyMeasurable (g := fun q : E × E ↦ ⟪q.1, q.2⟫_ℝ) (by fun_prop)
        ((hb_meas.mono hm𝒢).prodMk he_meas)
    have hib_int : Integrable (fun ω ↦ ⟪b ω, e ω⟫_ℝ) μ := by
      refine Integrable.of_bound hib_meas.aestronglyMeasurable
        (((3 / 2) * lam) * ((3 / 2) * lam)) ?_
      filter_upwards [hb_norm_bdd, he_bdd] with ω hbω heω
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm (b ω) (e ω)).trans
        (mul_le_mul hbω heω (norm_nonneg _) (by positivity))
    have hinner_comm : (fun ω ↦ ⟪e ω, b ω⟫_ℝ) = fun ω ↦ ⟪b ω, e ω⟫_ℝ := by
      ext ω; exact real_inner_comm (b ω) (e ω)
    have hinner_ce : μ[fun ω ↦ ⟪e ω, b ω⟫_ℝ | 𝒢] =ᵐ[μ] fun ω ↦ ‖b ω‖ ^ 2 := by
      rw [hinner_comm]
      filter_upwards [condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hb_meas hib_int he_int]
        with ω hω
      have hω' : μ[fun ω' ↦ ⟪b ω', e ω'⟫_ℝ | 𝒢] ω = ⟪b ω, μ[e | 𝒢] ω⟫_ℝ := hω
      rw [hω', real_inner_self_eq_norm_sq]
    have hsq_eq : (fun ω ↦ ‖ξ ω‖ ^ 2) =
        (fun ω ↦ ‖e ω‖ ^ 2 - 2 * ⟪e ω, b ω⟫_ℝ) + fun ω ↦ ‖b ω‖ ^ 2 := by
      ext ω; simp only [ξ, Pi.add_apply, norm_sub_sq_real]
    have h2ib_int : Integrable (fun ω ↦ 2 * ⟪e ω, b ω⟫_ℝ) μ := (hinner_comm ▸ hib_int).const_mul 2
    have ha1 := condExp_add (he2_int.sub h2ib_int) hb2_int 𝒢
    have ha2 := condExp_sub he2_int h2ib_int 𝒢
    have hsm : μ[fun ω ↦ 2 * ⟪e ω, b ω⟫_ℝ | 𝒢] =ᵐ[μ] (2 : ℝ) • μ[fun ω ↦ ⟪e ω, b ω⟫_ℝ | 𝒢] :=
      condExp_smul (2 : ℝ) (fun ω ↦ ⟪e ω, b ω⟫_ℝ) 𝒢
    have hcb2 : μ[fun ω ↦ ‖b ω‖ ^ 2 | 𝒢] = fun ω ↦ ‖b ω‖ ^ 2 :=
      condExp_of_stronglyMeasurable hm𝒢 hb2_meas hb2_int
    filter_upwards [ha1, ha2, hsm, hinner_ce, he2_cond] with ω h_a1 h_a2 h_sm h_ic h_e2
    have h1 : μ[fun ω' ↦ ‖ξ ω'‖ ^ 2 | 𝒢] ω =
        μ[fun ω' ↦ ‖e ω'‖ ^ 2 - 2 * ⟪e ω', b ω'⟫_ℝ | 𝒢] ω + μ[fun ω' ↦ ‖b ω'‖ ^ 2 | 𝒢] ω :=
      hsq_eq ▸ h_a1
    have h2 : μ[fun ω' ↦ ‖e ω'‖ ^ 2 - 2 * ⟪e ω', b ω'⟫_ℝ | 𝒢] ω =
        μ[fun ω' ↦ ‖e ω'‖ ^ 2 | 𝒢] ω - μ[fun ω' ↦ 2 * ⟪e ω', b ω'⟫_ℝ | 𝒢] ω := h_a2
    have h3 : μ[fun ω' ↦ 2 * ⟪e ω', b ω'⟫_ℝ | 𝒢] ω = 2 * μ[fun ω' ↦ ⟪e ω', b ω'⟫_ℝ | 𝒢] ω := h_sm
    rw [h1, h2, h3, h_ic, hcb2]
    linarith [sq_nonneg ‖b ω‖]
  exact ⟨he_bdd, he2_cond, hb_bdd_bias, hξ_bdd, hξ2_cond, hξ_mean⟩

/-- **Lemma 6 (`\label{lem:clip}`, uniform `p`-th moment bound)**: specialization of
`clipping_error_bounds_cond` to constant conditional `p`-th moment bound `σ ^ p`. -/
theorem clipping_error_bounds
    {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {𝒢 : MeasurableSpace Ω} (hm𝒢 : 𝒢 ≤ m0)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {lam p σ : ℝ} (hlam : 0 < lam) (hp1 : 1 < p) (hp2 : p ≤ 2) (hσ : 0 ≤ σ)
    {h g ε : Ω → E} (hh : StronglyMeasurable[𝒢] h)
    (hh_bdd : ∀ᵐ ω ∂μ, ‖h ω‖ ≤ lam / 2)
    (hg : StronglyMeasurable[m0] g) (hg_eq : ∀ ω, g ω = h ω + ε ω)
    (hεp_int : Integrable (fun ω ↦ ‖ε ω‖ ^ p) μ)
    (hε_mean : μ[ε | 𝒢] =ᵐ[μ] 0)
    (hεp_cond : μ[fun ω ↦ ‖ε ω‖ ^ p | 𝒢] ≤ᵐ[μ] fun _ ↦ σ ^ p) :
    let e : Ω → E := fun ω ↦ clip (g ω) lam - h ω
    let b : Ω → E := μ[e | 𝒢]
    let ξ : Ω → E := fun ω ↦ e ω - b ω
    let B : ℝ := 2 * σ ^ p * lam ^ (1 - p)
    let V : ℝ := 2 * σ ^ p * lam ^ (2 - p)
    (∀ᵐ ω ∂μ, ‖e ω‖ ≤ (3 / 2) * lam) ∧
    (μ[fun ω ↦ ‖e ω‖ ^ 2 | 𝒢] ≤ᵐ[μ] fun _ ↦ V) ∧
    (∀ᵐ ω ∂μ, ‖b ω‖ ≤ B) ∧
    (∀ᵐ ω ∂μ, ‖ξ ω‖ ≤ 2 * lam) ∧
    (μ[fun ω ↦ ‖ξ ω‖ ^ 2 | 𝒢] ≤ᵐ[μ] fun _ ↦ V) ∧
    (μ[ξ | 𝒢] =ᵐ[μ] 0) :=
  clipping_error_bounds_cond hm𝒢 hlam hp1 hp2 hh hh_bdd hg hg_eq hεp_int hε_mean
    (ae_of_all _ fun _ ↦ Real.rpow_nonneg hσ p) hεp_cond

end ClippingError

/-! ### 2. Lemma 7: Concentration of Bounded Nonnegative Adapted Sums -/

section NonnegConcentration

private lemma exp_div_le_one_add_mul {x H : ℝ} (hH : 0 < H) (hx0 : 0 ≤ x) (hxH : x ≤ H) :
    Real.exp (x / H) ≤ 1 + (Real.exp 1 - 1) * (x / H) := by
  let t : ℝ := x / H
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    (sub_nonneg.mpr ((div_le_one hH).mpr hxH)) (div_nonneg hx0 hH.le) (sub_add_cancel 1 t)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, Real.exp_zero] at hconv
  linarith

/-- **Lemma 7**: if `X_k` is `ℱ_{k+1}`-measurable with `0 ≤ X_k ≤ H`
a.s., `m_k ≥ 0` is `ℱ_k`-measurable with `μ[X_k | ℱ_k] ≤ m_k` a.s., and `∑_{k < T} m_k ≤ A` a.s.
(`0 ≤ H`, `0 ≤ A`), then `∑_{k < T} X_k ≤ 2 * A + H * u` holds with probability at least
`1 - exp (-u)`. -/
theorem nonneg_adapted_sum_tail_bound
    {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m0} (T : ℕ) {H A u : ℝ} (hH : 0 ≤ H) (hA : 0 ≤ A)
    {X m : ℕ → Ω → ℝ}
    (hX_meas : ∀ k < T, StronglyMeasurable[ℱ (k + 1)] (X k))
    (hX_bdd : ∀ k < T, ∀ᵐ ω ∂μ, 0 ≤ X k ω ∧ X k ω ≤ H)
    (hm_meas : ∀ k < T, StronglyMeasurable[ℱ k] (m k))
    (hm_nonneg : ∀ k < T, ∀ᵐ ω ∂μ, 0 ≤ m k ω)
    (hm_cond : ∀ k < T, μ[X k | ℱ k] ≤ᵐ[μ] m k)
    (hm_sum : ∀ᵐ ω ∂μ, ∑ k ∈ Finset.range T, m k ω ≤ A) :
    μ.real {ω | 2 * A + H * u < ∑ k ∈ Finset.range T, X k ω} ≤ Real.exp (-u) ∧
    1 - Real.exp (-u) ≤ μ.real {ω | ∑ k ∈ Finset.range T, X k ω ≤ 2 * A + H * u} := by
  let S : Set Ω := {ω | 2 * A + H * u < ∑ k ∈ Finset.range T, X k ω}
  have hsumX_meas : StronglyMeasurable[m0] (fun ω ↦ ∑ k ∈ Finset.range T, X k ω) := by
    rw [show (fun ω ↦ ∑ k ∈ Finset.range T, X k ω) = ∑ k ∈ Finset.range T, X k by ext; simp]
    exact Finset.stronglyMeasurable_sum (Finset.range T) fun k hk ↦
      (hX_meas k (Finset.mem_range.mp hk)).mono (ℱ.le (k + 1))
  have hS_meas : MeasurableSet S := measurableSet_lt measurable_const hsumX_meas.measurable
  suffices htail : μ.real S ≤ Real.exp (-u) by
    refine ⟨htail, ?_⟩
    have hcompl : Sᶜ = {ω | ∑ k ∈ Finset.range T, X k ω ≤ 2 * A + H * u} := by
      ext ω; simp only [S, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]
    rw [← hcompl, probReal_compl_eq_one_sub hS_meas]
    linarith
  rcases eq_or_lt_of_le hH with rfl | hH_pos
  · have hX_zero : ∀ k < T, X k =ᵐ[μ] 0 := fun k hk ↦ by
      filter_upwards [hX_bdd k hk] with ω hω
      exact le_antisymm hω.2 hω.1
    have hS_null : μ S = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      have hall : ∀ᵐ ω ∂μ, ∀ k ∈ Finset.range T, X k ω = 0 :=
        (ae_ball_iff (Finset.countable_toSet (Finset.range T))).mpr fun k hk ↦
          hX_zero k (Finset.mem_range.mp hk)
      filter_upwards [hall] with ω hω hmem
      simp only [S, Set.mem_ofPred_eq, zero_mul, add_zero] at hmem
      rw [Finset.sum_eq_zero hω] at hmem
      linarith
    simp only [S, measureReal_def, hS_null, ENNReal.toReal_zero]
    exact (Real.exp_pos _).le
  · let c : ℝ := Real.exp 1 - 1
    have hc_pos : 0 < c := sub_pos.mpr (Real.one_lt_exp_iff.mpr zero_lt_one)
    have hc_le_two : c ≤ 2 := by linarith [Real.exp_one_lt_d9]
    let Z : ℕ → Ω → ℝ := fun s ω ↦
      Real.exp ((∑ k ∈ Finset.range s, X k ω - c * ∑ k ∈ Finset.range s, m k ω) / H)
    have hZ_meas : ∀ s ≤ T, StronglyMeasurable[ℱ s] (Z s) := by
      intro s hs
      induction s with
      | zero =>
        rw [show Z 0 = fun _ ↦ (1 : ℝ) by ext; simp [Z]]
        exact stronglyMeasurable_const
      | succ k _ =>
        have hkT : k < T := Nat.lt_of_succ_le hs
        have hsumX : StronglyMeasurable[ℱ (k + 1)] (fun ω ↦ ∑ j ∈ Finset.range (k + 1), X j ω) := by
          rw [show (fun ω ↦ ∑ j ∈ Finset.range (k + 1), X j ω) =
            ∑ j ∈ Finset.range (k + 1), X j by ext; simp]
          refine Finset.stronglyMeasurable_sum (Finset.range (k + 1)) fun j hj ↦ ?_
          have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          exact (hX_meas j (hjk.trans_lt hkT)).mono (ℱ.mono (Nat.add_le_add_right hjk 1))
        have hsumm : StronglyMeasurable[ℱ (k + 1)] (fun ω ↦ ∑ j ∈ Finset.range (k + 1), m j ω) := by
          rw [show (fun ω ↦ ∑ j ∈ Finset.range (k + 1), m j ω) =
            ∑ j ∈ Finset.range (k + 1), m j by ext; simp]
          refine Finset.stronglyMeasurable_sum (Finset.range (k + 1)) fun j hj ↦ ?_
          have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          exact (hm_meas j (hjk.trans_lt hkT)).mono (ℱ.mono (hjk.trans (Nat.le_succ k)))
        have harg : StronglyMeasurable[ℱ (k + 1)]
            (fun ω ↦ (∑ j ∈ Finset.range (k + 1), X j ω -
              c * ∑ j ∈ Finset.range (k + 1), m j ω) / H) := by
          simp_rw [div_eq_inv_mul]
          exact (hsumX.sub (hsumm.const_mul c)).const_mul H⁻¹
        exact Real.continuous_exp.comp_stronglyMeasurable harg
    have hZ_bdd : ∀ s ≤ T, ∀ᵐ ω ∂μ, ‖Z s ω‖ ≤ Real.exp s := by
      intro s hs
      induction s with
      | zero => exact ae_of_all _ fun ω ↦ by simp [Z]
      | succ k ih =>
        have hkT : k < T := Nat.lt_of_succ_le hs
        filter_upwards [ih (Nat.le_of_succ_le hs), hX_bdd k hkT, hm_nonneg k hkT] with
          ω hZk hXk hmk
        have hfact : Z (k + 1) ω = Z k ω * Real.exp ((X k ω - c * m k ω) / H) := by
          simp only [Z, Finset.sum_range_succ, ← Real.exp_add]; congr 1; ring
        rw [Real.norm_of_nonneg (Real.exp_pos _).le] at hZk
        have hstep : Real.exp ((X k ω - c * m k ω) / H) ≤ Real.exp 1 := by
          rw [Real.exp_le_exp]
          exact (div_le_one hH_pos).mpr (by linarith [hXk.2, mul_nonneg hc_pos.le hmk])
        calc ‖Z (k + 1) ω‖ = Z (k + 1) ω := Real.norm_of_nonneg (Real.exp_pos _).le
          _ = Z k ω * Real.exp ((X k ω - c * m k ω) / H) := hfact
          _ ≤ Real.exp k * Real.exp 1 :=
              mul_le_mul hZk hstep (Real.exp_pos _).le (Real.exp_pos _).le
          _ = Real.exp ↑(k + 1) := by rw [← Real.exp_add, Nat.cast_add, Nat.cast_one]
    have hZ_int : ∀ s ≤ T, Integrable (Z s) μ := fun s hs ↦
      Integrable.of_bound ((hZ_meas s hs).mono (ℱ.le s)).aestronglyMeasurable (Real.exp s)
        (hZ_bdd s hs)
    have hZ_dec : ∀ k < T, ∫ ω, Z (k + 1) ω ∂μ ≤ ∫ ω, Z k ω ∂μ := by
      intro k hkT
      let W : Ω → ℝ := fun ω ↦ Z k ω * Real.exp (-(c * m k ω / H))
      let G : Ω → ℝ := fun ω ↦ Real.exp (X k ω / H)
      have hW_meas : StronglyMeasurable[ℱ k] W := by
        have harg : StronglyMeasurable[ℱ k] (fun ω ↦ -(c * m k ω / H)) := by
          simp_rw [div_eq_inv_mul]
          exact (((hm_meas k hkT).const_mul c).const_mul H⁻¹).neg
        exact (hZ_meas k hkT.le).mul (Real.continuous_exp.comp_stronglyMeasurable harg)
      have hG_meas : StronglyMeasurable[m0] G := by
        have harg : StronglyMeasurable[m0] (fun ω ↦ X k ω / H) := by
          simp_rw [div_eq_inv_mul]
          exact ((hX_meas k hkT).mono (ℱ.le (k + 1))).const_mul H⁻¹
        exact Real.continuous_exp.comp_stronglyMeasurable harg
      have hG_int : Integrable G μ := by
        refine Integrable.of_bound hG_meas.aestronglyMeasurable (Real.exp 1) ?_
        filter_upwards [hX_bdd k hkT] with ω hω
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
        exact (div_le_one hH_pos).mpr hω.2
      have hfact : Z (k + 1) = W * G := by
        ext ω; simp only [Z, W, G, Pi.mul_apply, Finset.sum_range_succ, ← Real.exp_add]
        congr 1; ring
      have hpull := condExp_mul_of_stronglyMeasurable_left hW_meas
        (hfact ▸ hZ_int (k + 1) (Nat.succ_le_of_lt hkT)) hG_int
      have hXk_int : Integrable (X k) μ :=
        Integrable.of_bound ((hX_meas k hkT).mono (ℱ.le (k + 1))).aestronglyMeasurable H
          (by filter_upwards [hX_bdd k hkT] with ω hω; rw [Real.norm_of_nonneg hω.1]; exact hω.2)
      have hG_le : G ≤ᵐ[μ] fun ω ↦ 1 + (c / H) * X k ω := by
        filter_upwards [hX_bdd k hkT] with ω hω
        have hlin := exp_div_le_one_add_mul hH_pos hω.1 hω.2
        dsimp only [G, c]
        linarith [show (Real.exp 1 - 1) * (X k ω / H) = (Real.exp 1 - 1) / H * X k ω by ring]
      have hmono := condExp_mono (m := ℱ k) hG_int
        ((integrable_const 1).add (hXk_int.const_mul (c / H))) hG_le
      have hadd := condExp_add (integrable_const (1 : ℝ)) (hXk_int.const_mul (c / H)) (ℱ k)
      have hsm : μ[fun ω ↦ (c / H) * X k ω | ℱ k] =ᵐ[μ] (c / H) • μ[X k | ℱ k] :=
        condExp_smul (c / H) (X k) (ℱ k)
      have hc1 : μ[(fun _ : Ω ↦ (1 : ℝ)) | ℱ k] = fun _ ↦ 1 := condExp_const (ℱ.le k) 1
      have hce_le : μ[Z (k + 1) | ℱ k] ≤ᵐ[μ] Z k := by
        filter_upwards [hpull, hmono, hadd, hsm, hm_cond k hkT] with ω hp hm ha hs hmk
        have hG_ce : μ[G | ℱ k] ω ≤ Real.exp (c * m k ω / H) := by
          have ha' : μ[(fun _ ↦ (1 : ℝ)) + fun ω' ↦ (c / H) * X k ω' | ℱ k] ω =
              1 + μ[fun ω' ↦ (c / H) * X k ω' | ℱ k] ω := by rw [ha, Pi.add_apply, hc1]
          have hs' : μ[fun ω' ↦ (c / H) * X k ω' | ℱ k] ω = (c / H) * μ[X k | ℱ k] ω := hs
          have hm' : μ[G | ℱ k] ω ≤ μ[(fun _ ↦ (1 : ℝ)) + fun ω' ↦ (c / H) * X k ω' | ℱ k] ω := hm
          have h2 : (c / H) * μ[X k | ℱ k] ω ≤ c * m k ω / H := by
            have hmul := mul_le_mul_of_nonneg_left hmk (div_nonneg hc_pos.le hH_pos.le)
            linarith [show (c / H) * m k ω = c * m k ω / H by ring]
          exact (by linarith : μ[G | ℱ k] ω ≤ c * m k ω / H + 1).trans (Real.add_one_le_exp _)
        have hp' : μ[Z (k + 1) | ℱ k] ω = W ω * μ[G | ℱ k] ω := hfact ▸ hp
        calc μ[Z (k + 1) | ℱ k] ω = W ω * μ[G | ℱ k] ω := hp'
          _ ≤ W ω * Real.exp (c * m k ω / H) :=
              mul_le_mul_of_nonneg_left hG_ce (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
          _ = Z k ω := by
              simp only [W, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      calc ∫ ω, Z (k + 1) ω ∂μ
          = ∫ ω, μ[Z (k + 1) | ℱ k] ω ∂μ := (integral_condExp (ℱ.le k)).symm
        _ ≤ ∫ ω, Z k ω ∂μ := integral_mono_ae integrable_condExp (hZ_int k hkT.le) hce_le
    have hZT_int : ∫ ω, Z T ω ∂μ ≤ 1 := by
      have hind : ∀ s ≤ T, ∫ ω, Z s ω ∂μ ≤ 1 := by
        intro s hs
        induction s with
        | zero =>
          rw [show Z 0 = fun _ ↦ (1 : ℝ) by ext; simp [Z],
            integral_const, probReal_univ, smul_eq_mul, mul_one]
        | succ k ih =>
          exact (hZ_dec k (Nat.lt_of_succ_le hs)).trans (ih (Nat.le_of_succ_le hs))
      exact hind T le_rfl
    let E : Set Ω := {ω | Real.exp u ≤ Z T ω}
    have hS_le_E : μ.real S ≤ μ.real E := by
      have hsub : S \ {ω | ¬ (∑ k ∈ Finset.range T, m k ω ≤ A)} ⊆ E := by
        intro ω ⟨hωS, hωm⟩
        have hωm' : ∑ k ∈ Finset.range T, m k ω ≤ A := by
          simpa only [Set.mem_ofPred_eq, not_not] using hωm
        simp only [S, E, Z, Set.mem_ofPred_eq, Real.exp_le_exp] at hωS ⊢
        have hcm : c * ∑ k ∈ Finset.range T, m k ω ≤ 2 * A :=
          (mul_le_mul_of_nonneg_left hωm' hc_pos.le).trans
            (mul_le_mul_of_nonneg_right hc_le_two hA)
        rw [le_div_iff₀ hH_pos]
        linarith
      have hnull : μ.real {ω | ¬ (∑ k ∈ Finset.range T, m k ω ≤ A)} = 0 := by
        have h0 : μ {ω | ¬ (∑ k ∈ Finset.range T, m k ω ≤ A)} = 0 := hm_sum
        rw [measureReal_def, h0, ENNReal.toReal_zero]
      calc μ.real S
          = μ.real (S \ {ω | ¬ (∑ k ∈ Finset.range T, m k ω ≤ A)}) :=
            (measureReal_sdiff_null hnull).symm
        _ ≤ μ.real E := measureReal_mono hsub
    have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun ω ↦ (Real.exp_pos _).le) (hZ_int T le_rfl) (Real.exp u)
    have hE_le : μ.real E ≤ Real.exp (-u) := by
      have hpos : 0 < Real.exp u := Real.exp_pos u
      calc μ.real E = (Real.exp u * μ.real E) / Real.exp u := by field_simp
        _ ≤ 1 / Real.exp u := div_le_div_of_nonneg_right (hmarkov.trans hZT_int) hpos.le
        _ = Real.exp (-u) := by rw [one_div, Real.exp_neg]
    exact hS_le_E.trans hE_le

end NonnegConcentration

/-! ### 3. Lemma 8: Freedman's Maximal Martingale Concentration -/

section FreedmanBound

/-- **Lemma 8**: if `Y_k` is an `ℱ_{k+1}`-measurable martingale
difference sequence (`μ[Y_k | ℱ_k] = 0` a.s.) with `|Y_k| ≤ a` a.s. and predictable quadratic
variation sum `∑_{k < T} μ[Y_k^2 | ℱ_k] ≤ w` a.s. (`0 ≤ a`, `0 ≤ w`, `0 < u`), then
`max_{s ≤ T} ∑_{k < s} Y_k ≤ √(2 w u) + 2 a u` holds with probability at least `1 - exp (-u)`. -/
theorem freedman_martingale_max_bound
    {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m0} (T : ℕ) {a w u : ℝ} (ha : 0 ≤ a) (hw : 0 ≤ w) (hu : 0 < u)
    {Y : ℕ → Ω → ℝ}
    (hY_meas : ∀ k < T, StronglyMeasurable[ℱ (k + 1)] (Y k))
    (hY_mean : ∀ k < T, μ[Y k | ℱ k] =ᵐ[μ] 0)
    (hY_bdd : ∀ k < T, ∀ᵐ ω ∂μ, |Y k ω| ≤ a)
    (hY_var : ∀ᵐ ω ∂μ,
      ∑ k ∈ Finset.range T, (μ[fun ω' ↦ (Y k ω') ^ 2 | ℱ k]) ω ≤ w) :
    let M : ℕ → Ω → ℝ := fun s ω ↦ ∑ k ∈ Finset.range s, Y k ω
    μ.real {ω | ∃ s ≤ T, Real.sqrt (2 * w * u) + 2 * a * u < M s ω} ≤ Real.exp (-u) ∧
    1 - Real.exp (-u) ≤
      μ.real {ω | ∀ s ≤ T, M s ω ≤ Real.sqrt (2 * w * u) + 2 * a * u} := by
  intro M
  let r : ℝ := Real.sqrt (2 * w * u) + 2 * a * u
  have hr_nonneg : 0 ≤ r := by positivity
  let E : Set Ω := {ω | ∃ s ≤ T, r < M s ω}
  have hM_meas : ∀ s ≤ T, StronglyMeasurable[ℱ s] (M s) := fun s hs ↦ by
    induction s with
    | zero => rw [show M 0 = fun _ ↦ (0 : ℝ) by ext; simp [M]]; exact stronglyMeasurable_const
    | succ k ih =>
      rw [show M (k + 1) = M k + Y k by ext ω; simp [M, Finset.sum_range_succ]]
      exact ((ih (Nat.le_of_succ_le hs)).mono (ℱ.mono (Nat.le_succ k))).add
        (hY_meas k (Nat.lt_of_succ_le hs))
  have hE_meas : MeasurableSet E := by
    rw [show E = ⋃ s ∈ Finset.Iic T, {ω | r < M s ω} by ext ω; simp [E, Finset.mem_Iic]]
    exact Finset.measurableSet_biUnion (Finset.Iic T) fun s hs ↦
      measurableSet_lt measurable_const
        ((hM_meas s (Finset.mem_Iic.mp hs)).mono (ℱ.le s)).measurable
  suffices htail : μ.real E ≤ Real.exp (-u) by
    refine ⟨htail, ?_⟩
    have hcompl : Eᶜ = {ω | ∀ s ≤ T, M s ω ≤ r} := by
      ext ω; simp only [E, Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, not_and, not_lt]
    rw [← hcompl, probReal_compl_eq_one_sub hE_meas]; linarith
  have h_of_ae_zero : (∀ k < T, Y k =ᵐ[μ] 0) → μ.real E ≤ Real.exp (-u) := fun hY0 ↦ by
    have hall : ∀ᵐ ω ∂μ, ∀ k ∈ Finset.range T, Y k ω = 0 :=
      (ae_ball_iff (Finset.countable_toSet (Finset.range T))).mpr fun k hk ↦
        hY0 k (Finset.mem_range.mp hk)
    have hE_null : μ E = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hall] with ω hω ⟨s, hsT, hMs⟩
      have hMs0 : M s ω = 0 := Finset.sum_eq_zero fun k hk ↦
        hω k (Finset.mem_range.mpr ((Finset.mem_range.mp hk).trans_le hsT))
      linarith
    simp only [measureReal_def, hE_null, ENNReal.toReal_zero]; exact (Real.exp_pos _).le
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · exact h_of_ae_zero fun k hk ↦ by
      filter_upwards [hY_bdd k hk] with ω hω; exact abs_nonpos_iff.mp hω
  rcases eq_or_lt_of_le hw with rfl | hw_pos
  · refine h_of_ae_zero fun k hk ↦ ?_
    have hvar_all_nonneg : ∀ᵐ ω ∂μ, ∀ j ∈ Finset.range T,
        0 ≤ (μ[fun ω' ↦ (Y j ω') ^ 2 | ℱ j]) ω :=
      (ae_ball_iff (Finset.countable_toSet (Finset.range T))).mpr fun j _ ↦
        condExp_nonneg (ae_of_all _ fun ω' ↦ sq_nonneg (Y j ω'))
    have hce_zero : μ[fun ω' ↦ (Y k ω') ^ 2 | ℱ k] =ᵐ[μ] 0 := by
      filter_upwards [hY_var, hvar_all_nonneg] with ω hsum hall
      exact (Finset.sum_eq_zero_iff_of_nonneg hall).mp
        (le_antisymm hsum (Finset.sum_nonneg hall)) k (Finset.mem_range.mpr hk)
    have hY2_int : Integrable (fun ω ↦ (Y k ω) ^ 2) μ := by
      refine Integrable.of_bound
        (((hY_meas k hk).mono (ℱ.le (k + 1))).pow 2).aestronglyMeasurable (a ^ 2) ?_
      filter_upwards [hY_bdd k hk] with ω hω
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hω 2
    have hint0 : ∫ ω, (Y k ω) ^ 2 ∂μ = 0 := by
      rw [← integral_condExp (ℱ.le k), integral_congr_ae hce_zero]; exact integral_zero Ω ℝ
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hY2_int).mp hint0]
      with ω hω
    exact sq_eq_zero_iff.mp hω
  -- Apply `MeasureTheory.Supermartingale.measureReal_exists_ge_and_predictableQuadVariation_le`
  have hr_pos : 0 < r := by positivity
  let Y' : ℕ → Ω → ℝ := fun k ω ↦ if k < T then Y k ω else 0
  let M' : ℕ → Ω → ℝ := fun n ω ↦ ∑ k ∈ Finset.range n, Y' k ω
  have hY'_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (Y' k) := fun k ↦ by
    by_cases hk : k < T
    · rw [show Y' k = Y k by ext ω; simp [Y', hk]]; exact hY_meas k hk
    · rw [show Y' k = fun _ ↦ (0 : ℝ) by ext ω; simp [Y', hk]]; exact stronglyMeasurable_const
  have hY'_bdd : ∀ k, ∀ᵐ ω ∂μ, |Y' k ω| ≤ a := fun k ↦ by
    by_cases hk : k < T
    · filter_upwards [hY_bdd k hk] with ω hω; simpa [Y', hk] using hω
    · exact ae_of_all _ fun ω ↦ by simp [Y', hk, ha]
  have hM'_adp : StronglyAdapted ℱ M' := fun n ↦ by
    induction n with
    | zero => rw [show M' 0 = fun _ ↦ (0 : ℝ) by ext; simp [M']]; exact stronglyMeasurable_const
    | succ k ih =>
      rw [show M' (k + 1) = M' k + Y' k by ext ω; simp [M', Finset.sum_range_succ]]
      exact (ih.mono (ℱ.mono (Nat.le_succ k))).add (hY'_meas k)
  have hM'_bdd : ∀ n, ∀ᵐ ω ∂μ, |M' n ω| ≤ n * a := fun n ↦ by
    induction n with
    | zero => exact ae_of_all _ fun ω ↦ by simp [M']
    | succ k ih =>
      filter_upwards [ih, hY'_bdd k] with ω h1 h2
      rw [show M' (k + 1) ω = M' k ω + Y' k ω by simp [M', Finset.sum_range_succ]]
      have htri : |M' k ω + Y' k ω| ≤ |M' k ω| + |Y' k ω| := abs_add_le _ _
      push_cast; linarith
  have hM'_L2 : ∀ n, MemLp (M' n) 2 μ := fun n ↦
    MemLp.of_bound ((hM'_adp n).mono (ℱ.le n)).aestronglyMeasurable (n * a)
      (by filter_upwards [hM'_bdd n] with ω hω; simpa only [Real.norm_eq_abs] using hω)
  have hM'_mg : Martingale M' ℱ μ := by
    refine martingale_nat hM'_adp (fun n ↦ (hM'_L2 n).integrable one_le_two) fun k ↦ ?_
    have hdiff : M' (k + 1) - M' k = Y' k := by ext ω; simp [M', Finset.sum_range_succ]
    have hY'_mean : μ[Y' k | ℱ k] =ᵐ[μ] 0 := by
      by_cases hk : k < T
      · rw [show Y' k = Y k by ext ω; simp [Y', hk]]; exact hY_mean k hk
      · rw [show Y' k = (0 : Ω → ℝ) by ext ω; simp [Y', hk], condExp_zero]
    have hsub := condExp_sub ((hM'_L2 (k + 1)).integrable one_le_two)
      ((hM'_L2 k).integrable one_le_two) (ℱ k)
    have hMk : μ[M' k | ℱ k] = M' k :=
      condExp_of_stronglyMeasurable (ℱ.le k) (hM'_adp k) ((hM'_L2 k).integrable one_le_two)
    filter_upwards [hsub, hY'_mean] with ω hs hm
    have hs' : μ[M' (k + 1) - M' k | ℱ k] ω = μ[M' (k + 1) | ℱ k] ω - μ[M' k | ℱ k] ω := hs
    rw [hdiff] at hs'
    linarith [show (μ[Y' k | ℱ k]) ω = 0 from hm, show (μ[M' k | ℱ k]) ω = M' k ω by rw [hMk]]
  have hM'0 : M' 0 =ᵐ[μ] 0 := ae_of_all _ fun ω ↦ by simp [M']
  have hM'_inc : ∀ k, ∀ᵐ ω ∂μ, M' (k + 1) ω - M' k ω ≤ a := fun k ↦ by
    filter_upwards [hY'_bdd k] with ω hω
    rw [show M' (k + 1) ω - M' k ω = Y' k ω by simp [M', Finset.sum_range_succ]]
    exact (le_abs_self _).trans hω
  have hfreedman := hM'_mg.supermartingale.measureReal_exists_ge_and_predictableQuadVariation_le
    hM'0 hM'_L2 ha_pos.le hM'_inc hr_pos.le hw_pos
  have hvar_all_nonneg : ∀ᵐ ω ∂μ, ∀ j ∈ Finset.range T,
      0 ≤ (μ[fun ω' ↦ (Y j ω') ^ 2 | ℱ j]) ω :=
    (ae_ball_iff (Finset.countable_toSet (Finset.range T))).mpr fun j _ ↦
      condExp_nonneg (ae_of_all _ fun ω' ↦ sq_nonneg (Y j ω'))
  let N : Set Ω :=
    {ω | ¬ (∑ k ∈ Finset.range T, (μ[fun ω' ↦ (Y k ω') ^ 2 | ℱ k]) ω ≤ w)} ∪
    {ω | ¬ (∀ j ∈ Finset.range T, 0 ≤ (μ[fun ω' ↦ (Y j ω') ^ 2 | ℱ j]) ω)}
  have hN_null : μ N = 0 :=
    measure_mono_null Set.Subset.rfl (measure_union_null_iff.mpr ⟨hY_var, hvar_all_nonneg⟩)
  have hsub : E \ N ⊆ {ω | ∃ n : ℕ, r ≤ M' n ω ∧ predictableQuadVariation M' ℱ μ n ω ≤ w} := by
    rintro ω ⟨⟨s, hsT, hMs⟩, hωN⟩
    simp only [N, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hωN
    refine ⟨s, ?_, ?_⟩
    · rw [show M' s ω = M s ω from Finset.sum_congr rfl fun k hk ↦ by
        simp [Y', (Finset.mem_range.mp hk).trans_le hsT]]
      exact hMs.le
    · rw [predictableQuadVariation_def]
      have hpqv_eq : ∑ k ∈ Finset.range s, μ[fun ω' ↦ ‖M' (k + 1) ω' - M' k ω'‖ ^ 2 | ℱ k] ω =
          ∑ k ∈ Finset.range s, (μ[fun ω' ↦ (Y k ω') ^ 2 | ℱ k]) ω := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkT : k < T := (Finset.mem_range.mp hk).trans_le hsT
        have hfn : (fun ω' ↦ ‖M' (k + 1) ω' - M' k ω'‖ ^ 2) = fun ω' ↦ (Y k ω') ^ 2 := by
          ext ω'
          rw [show M' (k + 1) ω' - M' k ω' = Y k ω' by
            simp [M', Y', hkT, Finset.sum_range_succ], Real.norm_eq_abs, sq_abs]
        rw [hfn]
      rw [hpqv_eq]
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hsT)
        fun j hj _ ↦ hωN.2 j hj).trans hωN.1
  have hexp_le : Real.exp (-r ^ 2 / (2 * (w + a * r / 3))) ≤ Real.exp (-u) := by
    rw [Real.exp_le_exp, div_le_iff₀ (by positivity)]
    have hsq : (Real.sqrt (2 * w * u)) ^ 2 = 2 * w * u := Real.sq_sqrt (by positivity)
    have hdiff : r ^ 2 - 2 * u * (w + a * r / 3) =
        (10 / 3) * a * u * Real.sqrt (2 * w * u) + (8 / 3) * a ^ 2 * u ^ 2 := by
      dsimp only [r]; linear_combination hsq
    have hnonneg : 0 ≤ (10 / 3) * a * u * Real.sqrt (2 * w * u) + (8 / 3) * a ^ 2 * u ^ 2 := by
      positivity
    linarith
  have hN_real_null : μ.real N = 0 := by simp [measureReal_def, hN_null]
  calc μ.real E = μ.real (E \ N) := (measureReal_sdiff_null hN_real_null).symm
    _ ≤ μ.real {ω | ∃ n : ℕ, r ≤ M' n ω ∧ predictableQuadVariation M' ℱ μ n ω ≤ w} :=
        measureReal_mono hsub
    _ ≤ Real.exp (-r ^ 2 / (2 * (w + a * r / 3))) := hfreedman
    _ ≤ Real.exp (-u) := hexp_le

end FreedmanBound

end Papers.arxiv_2610_18555

end
