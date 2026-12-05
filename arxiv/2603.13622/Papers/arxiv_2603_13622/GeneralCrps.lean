module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew LeDuc, "The Continuous Rank
   Probability Score of a Generalized Beta-Prime Distribution and Some Special Cases",
   arXiv:2603.13622 (v1), https://arxiv.org/abs/2603.13622. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.BetaEuler
public import PaperLib.Probability.Distributions.GeneralizedBetaPrime
public import PaperLib.Statistics.GoodnessOfFit.ContinuousCrps
public import Papers.arxiv_2603_13622.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.IncompleteBeta.Basic
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Cdf

/-!
# General CRPS Formula for the Generalized Beta-Prime Distribution (`arXiv:2603.13622v1`)

Section 2 closed-form Continuous Ranked Probability Score (CRPS) derivation for the four-parameter
generalized Beta-Prime distribution (`generalizedBetaPrimeMeasure α β p q`) with finite mean
(`1 < β * p`) and nonnegative observation `0 ≤ y`:

1. **Lower-tail CDF integral and $\mathbb{E}[|X - y|]$**: evaluating
   $\int_0^y F(x)\,\mathrm{d}x$ and $\mathbb{E}[|X - y|]$ in terms of `incompleteBeta` and Gauss's
   hypergeometric function `ordinaryHypergeometric`, both in a pole-free form valid for all
   parameters (`gbp_cdf_intervalIntegral`, `gbp_abs_sub_expectation_poleFree`) and in the
   contiguous-shifted form requiring `α + β ≠ 1` (`gbp_abs_sub_expectation`, repairing the dropped
   `(α + β - 1)⁻¹` factor in `eq:gbp_crps_firstpart`).
2. **Double-expectation term $2\mathbb{E}[X F(X)]$**: reducing
   $2 \mathbb{E}[X F(X)]$ to an Euler--Beta `₂F₁` integral and evaluating it via `₃F₂(1)`
   (`gbp_two_mul_expectation_mul_cdf_eq_integral`, `gbp_two_mul_expectation_mul_cdf`, restoring the
   factor `2` omitted in the intermediate steps of Section 2).
3. **Closed-form GB2 CRPS**: `gbp_crps_poleFree` (unconditional in `α + β = 1`) and `gbp_crps`
   (the literal formula of `eq:gbp_crps` under the repaired hypothesis `α + β ≠ 1`).
4. **Numerical table witness**: exact rational verification `26 / 45` matching Table 1, Row 14
   (`gbp_crps_table_row14_witness`).

## Main declarations

- `Papers.arxiv_2603_13622.gbp_cdf_intervalIntegral`,
  `Papers.arxiv_2603_13622.gbp_abs_sub_expectation_poleFree`,
  `Papers.arxiv_2603_13622.gbp_abs_sub_expectation`.
- `Papers.arxiv_2603_13622.gbp_two_mul_expectation_mul_cdf_eq_integral`,
  `Papers.arxiv_2603_13622.gbp_two_mul_expectation_mul_cdf`.
- `Papers.arxiv_2603_13622.gbp_crps_poleFree`, `Papers.arxiv_2603_13622.gbp_crps`.
- `Papers.arxiv_2603_13622.gbp_crps_table_row14_witness`.

## Source correspondence

From `main.tex` (`arXiv:2603.13622v1`):

- Section 2 derivation of $\int_0^y F(x)\,\mathrm{d}x$ (lines 118–143):
  `gbp_cdf_intervalIntegral`.
- `eq:gbp_crps_firstpart` (lines 146–151): `gbp_abs_sub_expectation` (with `(α + β - 1)⁻¹`
  restored and `α + β ≠ 1` explicit) and `gbp_abs_sub_expectation_poleFree`.
- Intermediate `2 E[X F(X)]` formulas (lines 154–166):
  `gbp_two_mul_expectation_mul_cdf_eq_integral`, `gbp_two_mul_expectation_mul_cdf`.
- `prop:gbp_crps_prop` / `eq:gbp_crps` (lines 104–113): `gbp_crps` (requiring `α + β ≠ 1`) and
  `gbp_crps_poleFree` (valid for all `α + β`).
- Table 1 Row 14 (`tab:numerical`, line 338): `gbp_crps_table_row14_witness`.

## Formalization notes

See `Papers/arxiv_2603_13622/README.md` (`## Formalization Notes`) and
`Papers/arxiv_2603_13622/Errata.lean`:
- `prop:gbp_crps_prop` (`eq:gbp_crps`, line 109) omits the hypothesis `α + β ≠ 1` needed for
  `(α + β - 1)⁻¹`.
- `eq:gbp_crps_firstpart` (line 149) omits the `(α + β - 1)⁻¹` factor present in line 142.
- Lines 154, 158, 162, and 166 omit the factor `2` in `2 E[X F(X)]`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Statistics

namespace Papers.arxiv_2603_13622

section Helpers

private lemma beta_of_gb2_map_pos {p q u : ℝ} (hq : 0 < q) (hu : u ∈ Set.Ioo 0 1) :
    0 < q * (u / (1 - u)) ^ p⁻¹ :=
  mul_pos hq (Real.rpow_pos_of_pos (div_pos hu.1 (sub_pos.mpr hu.2)) _)

private lemma cdf_gbpMeasure_betaMap {α β p q u : ℝ} (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p)
    (hq : 0 < q) (hu : u ∈ Set.Ioo 0 1) :
    cdf (generalizedBetaPrimeMeasure α β p q) (q * (u / (1 - u)) ^ p⁻¹) =
      TauCeti.regularizedIncompleteBeta α β u := by
  have hpos := beta_of_gb2_map_pos (p := p) hq hu
  have h1mu : 0 < 1 - u := sub_pos.mpr hu.2
  have hu1mu : 0 ≤ u / (1 - u) := (div_pos hu.1 h1mu).le
  have hpow : ((q * (u / (1 - u)) ^ p⁻¹) / q) ^ p = u / (1 - u) := by
    rw [mul_div_cancel_left₀ _ hq.ne', Real.rpow_inv_rpow hu1mu hp.ne']
  rw [cdf_generalizedBetaPrimeMeasure_eq hα hβ hp hq, ite_eq_right hpos.not_ge, hpow]
  congr 1
  field_simp [h1mu.ne']
  ring

private lemma betaMap_le_iff {p q y u : ℝ} (hp : 0 < p) (hq : 0 < q) (hy : 0 < y)
    (hu : u ∈ Set.Ioo 0 1) :
    q * (u / (1 - u)) ^ p⁻¹ ≤ y ↔ u ≤ y ^ p / (q ^ p + y ^ p) := by
  have h1mu : 0 < 1 - u := sub_pos.mpr hu.2
  have hu1mu : 0 < u / (1 - u) := div_pos hu.1 h1mu
  have hyq : 0 < y / q := div_pos hy hq
  have hqp : 0 < q ^ p := Real.rpow_pos_of_pos hq p
  have hyp : 0 < y ^ p := Real.rpow_pos_of_pos hy p
  have hden : 0 < q ^ p + y ^ p := add_pos hqp hyp
  calc
    q * (u / (1 - u)) ^ p⁻¹ ≤ y ↔ (u / (1 - u)) ^ p⁻¹ ≤ y / q := by
      rw [le_div_iff₀' hq]
    _ ↔ u / (1 - u) ≤ (y / q) ^ p := by
      constructor
      · intro h
        simpa only [Real.rpow_inv_rpow hu1mu.le hp.ne'] using
          Real.rpow_le_rpow (Real.rpow_nonneg hu1mu.le _) h hp.le
      · intro h
        simpa only [Real.rpow_rpow_inv hyq.le hp.ne'] using
          Real.rpow_le_rpow hu1mu.le h (inv_pos.mpr hp).le
    _ ↔ u / (1 - u) ≤ y ^ p / q ^ p := by
      rw [Real.div_rpow hy.le hq.le]
    _ ↔ u * q ^ p ≤ y ^ p * (1 - u) := by
      rw [div_le_div_iff₀ h1mu hqp]
    _ ↔ u * (q ^ p + y ^ p) ≤ y ^ p := by
      constructor <;> intro h <;> linarith
    _ ↔ u ≤ y ^ p / (q ^ p + y ^ p) := by
      rw [le_div_iff₀ hden]

private lemma gbp_beta_kernel_eq {p u : ℝ} (q α β : ℝ) (hu : u ∈ Set.Ioo 0 1) :
    (u ^ (α - 1) * (1 - u) ^ (β - 1)) * (q * (u / (1 - u)) ^ p⁻¹) =
      q * (u ^ (α + p⁻¹ - 1) * (1 - u) ^ (β - p⁻¹ - 1)) := by
  have h1mu : 0 < 1 - u := sub_pos.mpr hu.2
  rw [Real.div_rpow hu.1.le h1mu.le, div_eq_mul_inv, ← Real.rpow_neg h1mu.le]
  calc
    (u ^ (α - 1) * (1 - u) ^ (β - 1)) * (q * (u ^ p⁻¹ * (1 - u) ^ (-p⁻¹))) =
        q * ((u ^ (α - 1) * u ^ p⁻¹) * ((1 - u) ^ (β - 1) * (1 - u) ^ (-p⁻¹))) := by ring
    _ = q * (u ^ (α + p⁻¹ - 1) * (1 - u) ^ (β - p⁻¹ - 1)) := by
      rw [← Real.rpow_add hu.1, ← Real.rpow_add h1mu]
      congr 2 <;> congr 1 <;> ring

private lemma y_mul_w_rpow_eq {p q y : ℝ} (hp : 0 < p) (hq : 0 < q) (hy : 0 < y) (α β : ℝ) :
    let w := y ^ p / (q ^ p + y ^ p)
    q * (w ^ (α + p⁻¹) * (1 - w) ^ (β - p⁻¹)) = y * w ^ α * (1 - w) ^ β := by
  intro w
  have hqp : 0 < q ^ p := Real.rpow_pos_of_pos hq p
  have hyp : 0 < y ^ p := Real.rpow_pos_of_pos hy p
  have hden : 0 < q ^ p + y ^ p := add_pos hqp hyp
  have hw_pos : 0 < w := div_pos hyp hden
  have h1mw_eq : 1 - w = q ^ p / (q ^ p + y ^ p) := by
    dsimp only [w]
    field_simp [hden.ne']
    ring
  have h1mw_pos : 0 < 1 - w := by rw [h1mw_eq]; exact div_pos hqp hden
  have hratio : w / (1 - w) = (y / q) ^ p := by
    dsimp only [w]
    rw [h1mw_eq, Real.div_rpow hy.le hq.le]
    field_simp [hden.ne', hqp.ne']
  have hqrpow : q * (w ^ p⁻¹ * (1 - w) ^ (-p⁻¹)) = y := by
    rw [Real.rpow_neg h1mw_pos.le, ← div_eq_mul_inv,
      ← Real.div_rpow hw_pos.le h1mw_pos.le, hratio,
      Real.rpow_rpow_inv (div_pos hy hq).le hp.ne', mul_div_cancel₀ _ hq.ne']
  rw [Real.rpow_add hw_pos, Real.rpow_sub h1mw_pos, div_eq_mul_inv,
    ← Real.rpow_neg h1mw_pos.le]
  calc
    q * (w ^ α * w ^ p⁻¹ * ((1 - w) ^ β * (1 - w) ^ (-p⁻¹))) =
        (q * (w ^ p⁻¹ * (1 - w) ^ (-p⁻¹))) * w ^ α * (1 - w) ^ β := by ring
    _ = y * w ^ α * (1 - w) ^ β := by rw [hqrpow]

private lemma gbp_expectation_max_sub_eq {α β p q y : ℝ} (hα : 0 < α) (hp : 0 < p) (hq : 0 < q)
    (hβp : 1 < β * p) (hy : 0 < y) :
    let μ := generalizedBetaPrimeMeasure α β p q
    let w := y ^ p / (q ^ p + y ^ p)
    ∫ t, max (y - t) 0 ∂μ =
      (y * incompleteBeta w α β -
        (y * w ^ α * (1 - w) ^ β / (α + p⁻¹)) *
          ordinaryHypergeometric (α + β) 1 (α + p⁻¹ + 1) w) / beta α β := by
  intro μ w
  have hβ : 0 < β := pos_of_mul_pos_left (zero_lt_one.trans hβp) hp.le
  let _ := isProbabilityMeasure_generalizedBetaPrimeMeasure hα hβ hp hq
  let _ := isProbabilityMeasureBeta hα hβ
  have hqp : 0 < q ^ p := Real.rpow_pos_of_pos hq p
  have hyp : 0 < y ^ p := Real.rpow_pos_of_pos hy p
  have hden : 0 < q ^ p + y ^ p := add_pos hqp hyp
  have hw0 : 0 < w := div_pos hyp hden
  have hw1 : w < 1 := (div_lt_one hden).mpr (by linarith)
  have hαp : 0 < α + p⁻¹ := add_pos hα (inv_pos.mpr hp)
  have hβmp : 0 < β - p⁻¹ := sub_pos.mpr ((inv_lt_iff_one_lt_mul₀ hp).mpr hβp)
  let g : ℝ → ℝ := fun u ↦ q * (u / (1 - u)) ^ p⁻¹
  have hg_meas : Measurable g := by fun_prop
  have hint_id : Integrable id μ := (integrable_id_gbpMeasure_iff hα hβ hp hq).mpr hβp
  have hint_g : Integrable g (betaMeasure α β) := by
    have hm : Integrable id ((betaMeasure α β).map g) := by
      rwa [← gbpMeasure_eq_map_betaMeasure hα hβ hp hq]
    exact (integrable_map_measure aestronglyMeasurable_id hg_meas.aemeasurable).mp hm
  have hint_ind_g : Integrable (fun u : ℝ ↦ if u ≤ w then g u else 0) (betaMeasure α β) := by
    have hm : Measurable (fun u : ℝ ↦ if u ≤ w then g u else 0) :=
      Measurable.ite measurableSet_Iic hg_meas measurable_const
    refine hint_g.norm.mono' hm.aestronglyMeasurable ?_
    filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure α β] with u hu
    split_ifs
    · rw [Real.norm_eq_abs, abs_of_pos (beta_of_gb2_map_pos (p := p) hq hu)]
    · simp
  have hint_ind_y : Integrable (fun u : ℝ ↦ if u ≤ w then y else 0) (betaMeasure α β) := by
    have hconst : (fun u : ℝ ↦ if u ≤ w then y else 0) = (Iic w).indicator (fun _ ↦ y) := by
      ext u; simp [Set.indicator_apply]
    rw [hconst]
    exact (integrable_const y).indicator measurableSet_Iic
  have hae_split : (fun u : ℝ ↦ max (y - g u) 0) =ᵐ[betaMeasure α β]
      fun u : ℝ ↦ (if u ≤ w then y else 0) - if u ≤ w then g u else 0 := by
    filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure α β] with u hu
    have hle := betaMap_le_iff hp hq hy hu
    by_cases huw : u ≤ w
    · rw [ite_eq_left huw, ite_eq_left huw, max_eq_left (sub_nonneg.mpr (hle.mpr huw))]
    · have hgu : y < g u := lt_of_not_ge (hle.not.mpr huw)
      rw [ite_eq_right huw, ite_eq_right huw, sub_zero, max_eq_right (sub_nonpos.mpr hgu.le)]
  have h1 : ∫ u, (if u ≤ w then y else 0) ∂betaMeasure α β =
      y * incompleteBeta w α β / beta α β := by
    have hconst : (fun u : ℝ ↦ if u ≤ w then y else 0) = (Iic w).indicator (fun _ ↦ y) := by
      ext u; simp [Set.indicator_apply]
    rw [hconst, integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul,
      TauCeti.Probability.measureReal_Iic_betaMeasure hα hβ w,
      TauCeti.regularizedIncompleteBeta_def_of_mem_Icc hα hβ ⟨hw0.le, hw1.le⟩,
      ← incompleteBeta_def]
    ring
  have h2 : ∫ u, (if u ≤ w then g u else 0) ∂betaMeasure α β =
      (y * w ^ α * (1 - w) ^ β / (α + p⁻¹)) *
        ordinaryHypergeometric (α + β) 1 (α + p⁻¹ + 1) w / beta α β := by
    let k : ℝ → ℝ := fun u ↦ q * (u ^ (α + p⁻¹ - 1) * (1 - u) ^ (β - p⁻¹ - 1))
    let F : ℝ → ℝ := fun u ↦ if u ≤ w then k u else 0
    have hk_int : IntegrableOn k (Ioo 0 1) :=
      (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨hαp, hβmp⟩).const_mul q
    have hF_int : IntegrableOn F (Ioo 0 1) := by
      refine hk_int.norm.mono' (Measurable.ite measurableSet_Iic (by fun_prop)
        measurable_const).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u _
      dsimp only [F]
      split_ifs
      · exact le_rfl
      · simp
    have hF_int_Ioc : IntegrableOn F (Ioc 0 1) := hF_int.congr_set_ae Ioo_ae_eq_Ioc.symm
    have hker : ∫ u in Ioo (0 : ℝ) 1,
        (u ^ (α - 1) * (1 - u) ^ (β - 1)) • (if u ≤ w then g u else 0) =
        ∫ u in Ioo (0 : ℝ) 1, F u := by
      refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
      dsimp only [F, k]
      rw [smul_eq_mul]
      by_cases huw : u ≤ w
      · rw [ite_eq_left huw, ite_eq_left huw, gbp_beta_kernel_eq q α β hu]
      · rw [ite_eq_right huw, ite_eq_right huw, mul_zero]
    have hF_split : ∫ u in Ioo (0 : ℝ) 1, F u = ∫ u in (0 : ℝ)..w, k u := by
      rw [← integral_Ioc_eq_integral_Ioo, ← Ioc_union_Ioc_eq_Ioc hw0.le hw1.le,
        setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          (hF_int_Ioc.mono_set (Ioc_subset_Ioc_right hw1.le))
          (hF_int_Ioc.mono_set (Ioc_subset_Ioc_left hw0.le))]
      have hleft : ∫ u in Ioc 0 w, F u = ∫ u in (0 : ℝ)..w, k u := by
        rw [intervalIntegral.integral_of_le hw0.le]
        exact setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by
          dsimp only [F]; rw [ite_eq_left hu.2]
      have hright : ∫ u in Ioc w 1, F u = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ by
          dsimp only [F]; rw [ite_eq_right (not_le_of_gt hu.1)]
      rw [hleft, hright, add_zero]
    rw [TauCeti.Probability.integral_betaMeasure_eq_one_div_beta_smul hα hβ, smul_eq_mul, hker,
      hF_split]
    have hk_eq : ∫ u in (0 : ℝ)..w, k u = q * incompleteBeta w (α + p⁻¹) (β - p⁻¹) := by
      rw [intervalIntegral.integral_const_mul, incompleteBeta_def]
    rw [hk_eq, incompleteBeta_eq_mul_ordinaryHypergeometric (β - p⁻¹) hαp hw0.le hw1,
      show (α + p⁻¹) + (β - p⁻¹) = α + β by ring]
    have hnum : q * (w ^ (α + p⁻¹) * (1 - w) ^ (β - p⁻¹) / (α + p⁻¹) *
        ordinaryHypergeometric (α + β) 1 (α + p⁻¹ + 1) w) =
        (y * w ^ α * (1 - w) ^ β / (α + p⁻¹)) *
          ordinaryHypergeometric (α + β) 1 (α + p⁻¹ + 1) w := by
      calc
        q * (w ^ (α + p⁻¹) * (1 - w) ^ (β - p⁻¹) / (α + p⁻¹) *
            ordinaryHypergeometric (α + β) 1 (α + p⁻¹ + 1) w)
            = (q * (w ^ (α + p⁻¹) * (1 - w) ^ (β - p⁻¹)) / (α + p⁻¹)) *
                ordinaryHypergeometric (α + β) 1 (α + p⁻¹ + 1) w := by ring
        _ = (y * w ^ α * (1 - w) ^ β / (α + p⁻¹)) *
              ordinaryHypergeometric (α + β) 1 (α + p⁻¹ + 1) w := by
              rw [y_mul_w_rpow_eq hp hq hy α β]
    rw [hnum]
    ring
  calc
    ∫ t, max (y - t) 0 ∂μ = ∫ u, max (y - g u) 0 ∂betaMeasure α β := by
      rw [show μ = (betaMeasure α β).map g from gbpMeasure_eq_map_betaMeasure hα hβ hp hq]
      exact integral_map hg_meas.aemeasurable (by fun_prop)
    _ = ∫ u, ((if u ≤ w then y else 0) - if u ≤ w then g u else 0) ∂betaMeasure α β :=
      integral_congr_ae hae_split
    _ = (∫ u, (if u ≤ w then y else 0) ∂betaMeasure α β) -
          ∫ u, (if u ≤ w then g u else 0) ∂betaMeasure α β :=
      integral_sub hint_ind_y hint_ind_g
    _ = _ := by rw [h1, h2, sub_div]

private lemma contiguous_shift_y_term {α β p w : ℝ} (hα : 0 < α) (hp : 0 < p)
    (hαβ : α + β ≠ 1) (hw0 : 0 < w) (hw1 : w < 1) :
    -(w ^ α * (1 - w) ^ β / (α + p⁻¹)) * ordinaryHypergeometric (α + β) 1 (α + p⁻¹ + 1) w =
      (1 / (α + β - 1)) * w ^ (α - 1) * (1 - w) ^ β *
        (1 - ordinaryHypergeometric 1 (α + β - 1) (α + p⁻¹) w) := by
  have hc0 : α + p⁻¹ ≠ 0 := (add_pos hα (inv_pos.mpr hp)).ne'
  have hab1 : α + β - 1 ≠ 0 := sub_ne_zero.mpr hαβ
  have hw_abs : |w| < 1 := by rw [abs_of_pos hw0]; exact hw1
  have hshift := Real.ordinaryHypergeometric_one_left_sub_one (α + β - 1) hc0 hw_abs
  rw [show α + β - 1 + 1 = α + β by ring] at hshift
  have hwa : w ^ α = w * w ^ (α - 1) := by
    calc
      w ^ α = w ^ (1 : ℝ) * w ^ (α - 1) := by
        rw [← Real.rpow_add hw0]; congr 1; ring
      _ = w * w ^ (α - 1) := by rw [Real.rpow_one]
  have hterm : w * ordinaryHypergeometric (α + β) 1 (α + p⁻¹ + 1) w / (α + p⁻¹) =
      (1 / (α + β - 1)) * (ordinaryHypergeometric 1 (α + β - 1) (α + p⁻¹) w - 1) := by
    rw [hshift]
    have hmul :
        (1 / (α + β - 1)) *
            ((α + β - 1) * w / (α + p⁻¹) * ordinaryHypergeometric (α + β) 1 (α + p⁻¹ + 1) w) =
          ((α + β - 1)⁻¹ * (α + β - 1)) *
            (w * ordinaryHypergeometric (α + β) 1 (α + p⁻¹ + 1) w / (α + p⁻¹)) := by
      ring
    rw [hmul, inv_mul_cancel₀ hab1, one_mul]
  calc
    -(w ^ α * (1 - w) ^ β / (α + p⁻¹)) * ordinaryHypergeometric (α + β) 1 (α + p⁻¹ + 1) w
        = -((w * ordinaryHypergeometric (α + β) 1 (α + p⁻¹ + 1) w / (α + p⁻¹)) *
            w ^ (α - 1) * (1 - w) ^ β) := by
          rw [hwa]; ring
    _ = -((1 / (α + β - 1)) * (ordinaryHypergeometric 1 (α + β - 1) (α + p⁻¹) w - 1) *
            w ^ (α - 1) * (1 - w) ^ β) := by
          rw [hterm]
    _ = (1 / (α + β - 1)) * w ^ (α - 1) * (1 - w) ^ β *
          (1 - ordinaryHypergeometric 1 (α + β - 1) (α + p⁻¹) w) := by ring

private lemma ordinaryHypergeometric_diag_one {c z : ℝ} (hc : 0 < c) (hz0 : 0 ≤ z)
    (hz1 : z < 1) :
    ordinaryHypergeometric c 1 c z = (1 - z)⁻¹ := by
  rw [ordinaryHypergeometric_eq_tsum]
  dsimp only
  have hterm : ∀ n : ℕ,
      (((n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval c * (ascPochhammer ℝ n).eval 1 *
        ((ascPochhammer ℝ n).eval c)⁻¹) • z ^ n) = z ^ n := fun n ↦ by
    have hc_ne : (ascPochhammer ℝ n).eval c ≠ 0 := (ascPochhammer_pos n c hc).ne'
    have hn_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    rw [smul_eq_mul, ascPochhammer_eval_one]
    field_simp [hc_ne, hn_ne]
  simp_rw [hterm]
  exact tsum_geometric_of_lt_one hz0 hz1

private lemma incompleteBeta_two_two (x : ℝ) :
    incompleteBeta x 2 2 = x ^ 2 / 2 - x ^ 3 / 3 := by
  rw [incompleteBeta_def]
  have hcongr : ∫ t in (0 : ℝ)..x, t ^ ((2 : ℝ) - 1) * (1 - t) ^ ((2 : ℝ) - 1) =
      ∫ t in (0 : ℝ)..x, (t - t ^ 2) := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have h21 : (2 : ℝ) - 1 = 1 := by norm_num
    rw [h21, Real.rpow_one, Real.rpow_one]
    ring
  have hderiv : ∀ t ∈ Set.uIcc 0 x,
      HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2 - s ^ 3 / 3) (t - t ^ 2) t := by
    intro t _
    have hd := ((hasDerivAt_pow 2 t).div_const 2).sub ((hasDerivAt_pow 3 t).div_const 3)
    convert hd using 1
    ring
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 x)]
  ring

end Helpers

/-! ### 1. Lower-Tail CDF Integral and First-Moment Absolute Deviation -/

/-- Exact lower-tail CDF integral for the generalized Beta-Prime distribution on `[0, y]`:
for `0 < α, 0 < p, 0 < q, 1 < β * p`, and `0 ≤ y` with `w = y ^ p / (q ^ p + y ^ p)`,
$$\int_0^y F(x)\,\mathrm{d}x = \frac{1}{B(\alpha, \beta)}
\left(y B(w; \alpha, \beta) -
\frac{y w^\alpha (1 - w)^\beta}{\alpha + p^{-1}}
{}_2F_1(\alpha + \beta, 1; \alpha + p^{-1} + 1; w)\right).$$
This pole-free form remains valid even when `α + β = 1`. -/
theorem gbp_cdf_intervalIntegral {α β p q y : ℝ} (hα : 0 < α) (hp : 0 < p) (hq : 0 < q)
    (hβp : 1 < β * p) (hy : 0 ≤ y) :
    let w := y ^ p / (q ^ p + y ^ p)
    ∫ x in (0 : ℝ)..y, cdf (generalizedBetaPrimeMeasure α β p q) x =
      (y * incompleteBeta w α β -
        (y * w ^ α * (1 - w) ^ β / (α + p⁻¹)) *
          ordinaryHypergeometric (α + β) 1 (α + p⁻¹ + 1) w) / beta α β := by
  intro w
  rcases hy.eq_or_lt with rfl | hy_pos
  · simp [w]
  · have hβ : 0 < β := pos_of_mul_pos_left (zero_lt_one.trans hβp) hp.le
    let μ := generalizedBetaPrimeMeasure α β p q
    let _ := isProbabilityMeasure_generalizedBetaPrimeMeasure hα hβ hp hq
    have hint : Integrable id μ := (integrable_id_gbpMeasure_iff hα hβ hp hq).mpr hβp
    have hIic0 : ∫ x in Set.Iic (0 : ℝ), cdf μ x = 0 := by
      rw [Measure.restrict_congr_set Iio_ae_eq_Iic.symm]
      exact setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦
        Measure.cdf_eq_zero_of_lt_of_measure_Iio_eq_zero μ
          (generalizedBetaPrimeMeasure_Iio_zero α β p q) hx
    have hsplit : ∫ x in Set.Iic y, cdf μ x =
        (∫ x in Set.Iic (0 : ℝ), cdf μ x) + ∫ x in Set.Ioc 0 y, cdf μ x := by
      rw [← setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
          ((integrableOn_cdf_Iic hint y).mono_set (Set.Iic_subset_Iic.mpr hy_pos.le))
          ((integrableOn_cdf_Iic hint y).mono_set Set.Ioc_subset_Iic_self),
        Set.Iic_union_Ioc_eq_Iic hy_pos.le]
    have hcdf_eq : ∫ x in (0 : ℝ)..y, cdf μ x = ∫ t, max (y - t) 0 ∂μ := by
      rw [intervalIntegral.integral_of_le hy_pos.le, ← integral_cdf_Iic hint y, hsplit, hIic0,
        zero_add]
    rw [hcdf_eq, gbp_expectation_max_sub_eq hα hp hq hβp hy_pos]

/-- Pole-free formula for $\mathbb{E}[|X - y|]$ under a finite-mean generalized Beta-Prime law
(`0 < α, 0 < p, 0 < q, 1 < β * p, 0 ≤ y`), valid for all values of `α + β` including
`α + β = 1`. -/
theorem gbp_abs_sub_expectation_poleFree {α β p q y : ℝ} (hα : 0 < α) (hp : 0 < p) (hq : 0 < q)
    (hβp : 1 < β * p) (hy : 0 ≤ y) :
    let μ := generalizedBetaPrimeMeasure α β p q
    let w := y ^ p / (q ^ p + y ^ p)
    ∫ x, |x - y| ∂μ =
      (∫ x, x ∂μ) - y + (2 / beta α β) * (y * incompleteBeta w α β -
        (y * w ^ α * (1 - w) ^ β / (α + p⁻¹)) *
          ordinaryHypergeometric (α + β) 1 (α + p⁻¹ + 1) w) := by
  intro μ w
  have hβ : 0 < β := pos_of_mul_pos_left (zero_lt_one.trans hβp) hp.le
  let _ := isProbabilityMeasure_generalizedBetaPrimeMeasure hα hβ hp hq
  have hint : Integrable id μ := (integrable_id_gbpMeasure_iff hα hβ hp hq).mpr hβp
  rw [integral_abs_sub_eq_of_measure_Iio_eq_zero hint
      (generalizedBetaPrimeMeasure_Iio_zero α β p q) hy,
    gbp_cdf_intervalIntegral hα hp hq hβp hy]
  ring

/-- Repaired Gauss-contiguous formula for $\mathbb{E}[|X - y|]$ under a finite-mean generalized
Beta-Prime law (`0 < α, 0 < p, 0 < q, 1 < β * p, α + β ≠ 1, 0 ≤ y`), restoring both the
`(α + β - 1)⁻¹` factor and the non-pole hypothesis `α + β ≠ 1`. -/
theorem gbp_abs_sub_expectation {α β p q y : ℝ} (hα : 0 < α) (hp : 0 < p) (hq : 0 < q)
    (hβp : 1 < β * p) (hαβ : α + β ≠ 1) (hy : 0 ≤ y) :
    let μ := generalizedBetaPrimeMeasure α β p q
    let w := y ^ p / (q ^ p + y ^ p)
    ∫ x, |x - y| ∂μ =
      (∫ x, x ∂μ) - y + (2 / beta α β) * (y * incompleteBeta w α β +
        (y / (α + β - 1)) * w ^ (α - 1) * (1 - w) ^ β *
          (1 - ordinaryHypergeometric 1 (α + β - 1) (α + p⁻¹) w)) := by
  intro μ w
  rw [gbp_abs_sub_expectation_poleFree hα hp hq hβp hy]
  rcases hy.eq_or_lt with rfl | hy_pos
  · dsimp only [μ, w]; simp
  · have hβ : 0 < β := pos_of_mul_pos_left (zero_lt_one.trans hβp) hp.le
    have hqp : 0 < q ^ p := Real.rpow_pos_of_pos hq p
    have hyp : 0 < y ^ p := Real.rpow_pos_of_pos hy_pos p
    have hden : 0 < q ^ p + y ^ p := add_pos hqp hyp
    have hw0 : 0 < w := div_pos hyp hden
    have hw1 : w < 1 := (div_lt_one hden).mpr (by linarith)
    have hshift := contiguous_shift_y_term hα hp hαβ hw0 hw1
    congr 2
    dsimp only [w]
    linear_combination y * hshift

/-! ### 2. Double Expectation $2 \mathbb{E}[X F(X)]$ -/

/-- Integral representation of $2 \mathbb{E}[X F(X)]$ for a finite-mean generalized Beta-Prime
law (`0 < α, 0 < p, 0 < q, 1 < β * p`):
$$2 \mathbb{E}[X F(X)] = \frac{2 q}{B(\alpha, \beta)^2}
\int_0^1 u^{\alpha + p^{-1} - 1} (1 - u)^{\beta - p^{-1} - 1} B(u; \alpha, \beta)\,\mathrm{d}u.$$
-/
theorem gbp_two_mul_expectation_mul_cdf_eq_integral {α β p q : ℝ} (hα : 0 < α) (hp : 0 < p)
    (hq : 0 < q) (hβp : 1 < β * p) :
    let μ := generalizedBetaPrimeMeasure α β p q
    2 * ∫ x, x * cdf μ x ∂μ =
      (2 * q / beta α β ^ 2) *
        ∫ u in (0 : ℝ)..1,
          u ^ (α + p⁻¹ - 1) * (1 - u) ^ (β - p⁻¹ - 1) * incompleteBeta u α β := by
  intro μ
  have hβ : 0 < β := pos_of_mul_pos_left (zero_lt_one.trans hβp) hp.le
  let _ := isProbabilityMeasure_generalizedBetaPrimeMeasure hα hβ hp hq
  let _ := isProbabilityMeasureBeta hα hβ
  let g : ℝ → ℝ := fun u ↦ q * (u / (1 - u)) ^ p⁻¹
  have hg_meas : Measurable g := by fun_prop
  have hm_eq : ∫ x, x * cdf μ x ∂μ = ∫ u, g u * cdf μ (g u) ∂betaMeasure α β := by
    rw [show μ = (betaMeasure α β).map g from gbpMeasure_eq_map_betaMeasure hα hβ hp hq]
    exact integral_map hg_meas.aemeasurable
      (measurable_id.mul (monotone_cdf _).measurable).aestronglyMeasurable
  rw [hm_eq, TauCeti.Probability.integral_betaMeasure_eq_one_div_beta_smul hα hβ, smul_eq_mul]
  have hcongr : ∫ u in Ioo (0 : ℝ) 1,
      (u ^ (α - 1) * (1 - u) ^ (β - 1)) • (g u * cdf μ (g u)) =
      ∫ u in Ioo (0 : ℝ) 1,
        (q / beta α β) * (u ^ (α + p⁻¹ - 1) * (1 - u) ^ (β - p⁻¹ - 1) * incompleteBeta u α β) :=
    by
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    rw [smul_eq_mul, cdf_gbpMeasure_betaMap hα hβ hp hq hu,
      TauCeti.regularizedIncompleteBeta_def_of_mem_Icc hα hβ ⟨hu.1.le, hu.2.le⟩,
      ← incompleteBeta_def]
    calc
      (u ^ (α - 1) * (1 - u) ^ (β - 1)) * (g u * (incompleteBeta u α β / beta α β))
          = ((u ^ (α - 1) * (1 - u) ^ (β - 1)) * g u) * (incompleteBeta u α β / beta α β) := by
            ring
      _ = (q * (u ^ (α + p⁻¹ - 1) * (1 - u) ^ (β - p⁻¹ - 1))) *
            (incompleteBeta u α β / beta α β) := by
            rw [gbp_beta_kernel_eq q α β hu]
      _ = (q / beta α β) *
            (u ^ (α + p⁻¹ - 1) * (1 - u) ^ (β - p⁻¹ - 1) * incompleteBeta u α β) := by
            ring
  rw [hcongr, integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one]
  ring

/-- Closed-form `₃F₂(1)` evaluation of $2 \mathbb{E}[X F(X)]$ for a finite-mean generalized
Beta-Prime law (`0 < α, 0 < p, 0 < q, 1 < β * p`):
$$2 \mathbb{E}[X F(X)] = \frac{2 q}{\alpha B(\alpha, \beta)^2} B(2\alpha + p^{-1}, 2\beta - p^{-1})
{}_3F_2(\alpha + \beta, 1, 2\alpha + p^{-1}; \alpha + 1, 2\alpha + 2\beta; 1).$$
-/
theorem gbp_two_mul_expectation_mul_cdf {α β p q : ℝ} (hα : 0 < α) (hp : 0 < p) (hq : 0 < q)
    (hβp : 1 < β * p) :
    let μ := generalizedBetaPrimeMeasure α β p q
    2 * ∫ x, x * cdf μ x ∂μ =
      (2 * q / (α * beta α β ^ 2)) * beta (2 * α + p⁻¹) (2 * β - p⁻¹) *
        Hypergeometric.generalized ![α + β, 1, 2 * α + p⁻¹] ![α + 1, 2 * α + 2 * β] 1 := by
  intro μ
  have hβ : 0 < β := pos_of_mul_pos_left (zero_lt_one.trans hβp) hp.le
  have h2αp : 0 < 2 * α + p⁻¹ := by positivity
  have h2βmp : 0 < 2 * β - p⁻¹ := by
    have hpβ : p⁻¹ < β := (inv_lt_iff_one_lt_mul₀ hp).mpr hβp
    linarith
  have hc_ne : ∀ n : ℕ, (α + 1) + n ≠ 0 := fun n ↦ by positivity
  have hconv : 0 < (α + 1) + (2 * β - p⁻¹) - (α + β) - 1 := by
    have hpβ : p⁻¹ < β := (inv_lt_iff_one_lt_mul₀ hp).mpr hβp
    linarith
  have hIoo_eq : ∫ u in (0 : ℝ)..1,
      u ^ (α + p⁻¹ - 1) * (1 - u) ^ (β - p⁻¹ - 1) * incompleteBeta u α β =
      α⁻¹ * ∫ u in (0 : ℝ)..1,
        u ^ (2 * α + p⁻¹ - 1) * (1 - u) ^ (2 * β - p⁻¹ - 1) *
          ordinaryHypergeometric (α + β) 1 (α + 1) u := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    rw [incompleteBeta_eq_mul_ordinaryHypergeometric β hα hu.1.le hu.2]
    have h1mu : 0 < 1 - u := sub_pos.mpr hu.2
    have hpow_u : u ^ (α + p⁻¹ - 1) * u ^ α = u ^ (2 * α + p⁻¹ - 1) := by
      rw [← Real.rpow_add hu.1]
      congr 1
      ring
    have hpow_1mu : (1 - u) ^ (β - p⁻¹ - 1) * (1 - u) ^ β = (1 - u) ^ (2 * β - p⁻¹ - 1) := by
      rw [← Real.rpow_add h1mu]
      congr 1
      ring
    calc
      u ^ (α + p⁻¹ - 1) * (1 - u) ^ (β - p⁻¹ - 1) *
          (u ^ α * (1 - u) ^ β / α * ordinaryHypergeometric (α + β) 1 (α + 1) u)
          = α⁻¹ * ((u ^ (α + p⁻¹ - 1) * u ^ α) * ((1 - u) ^ (β - p⁻¹ - 1) * (1 - u) ^ β) *
              ordinaryHypergeometric (α + β) 1 (α + 1) u) := by ring
      _ = α⁻¹ * (u ^ (2 * α + p⁻¹ - 1) * (1 - u) ^ (2 * β - p⁻¹ - 1) *
            ordinaryHypergeometric (α + β) 1 (α + 1) u) := by
          rw [hpow_u, hpow_1mu]
  rw [gbp_two_mul_expectation_mul_cdf_eq_integral hα hp hq hβp, hIoo_eq,
    Real.integral_rpow_mul_one_sub_rpow_mul_ordinaryHypergeometric h2αp h2βmp hc_ne hconv,
    show (2 * α + p⁻¹) + (2 * β - p⁻¹) = 2 * α + 2 * β by ring]
  ring

/-! ### 3. General CRPS of the Generalized Beta-Prime Distribution -/

/-- Pole-free closed-form CRPS of a finite-mean generalized Beta-Prime distribution
(`0 < α, 0 < p, 0 < q, 1 < β * p, 0 ≤ y`), valid for all `α, β` including `α + β = 1`. -/
theorem gbp_crps_poleFree {α β p q y : ℝ} (hα : 0 < α) (hp : 0 < p) (hq : 0 < q)
    (hβp : 1 < β * p) (hy : 0 ≤ y) :
    let μ := generalizedBetaPrimeMeasure α β p q
    let w := y ^ p / (q ^ p + y ^ p)
    crps μ y =
      2 * (∫ x, x ∂μ) - y +
        (2 / beta α β) * (y * incompleteBeta w α β -
          (y * w ^ α * (1 - w) ^ β / (α + p⁻¹)) *
            ordinaryHypergeometric (α + β) 1 (α + p⁻¹ + 1) w) -
        (2 * q / (α * beta α β ^ 2)) * beta (2 * α + p⁻¹) (2 * β - p⁻¹) *
          Hypergeometric.generalized ![α + β, 1, 2 * α + p⁻¹] ![α + 1, 2 * α + 2 * β] 1 := by
  intro μ w
  have hβ : 0 < β := pos_of_mul_pos_left (zero_lt_one.trans hβp) hp.le
  let _ := isProbabilityMeasure_generalizedBetaPrimeMeasure hα hβ hp hq
  have hint : Integrable id μ := (integrable_id_gbpMeasure_iff hα hβ hp hq).mpr hβp
  rw [crps_eq_expectation_add_sub hint y, gbp_abs_sub_expectation_poleFree hα hp hq hβp hy,
    gbp_two_mul_expectation_mul_cdf hα hp hq hβp]
  ring

/-- Closed-form CRPS of a finite-mean generalized Beta-Prime distribution
(`0 < α, 0 < p, 0 < q, 1 < β * p, α + β ≠ 1, 0 ≤ y`), in the literal hypergeometric form of the
paper with the missing pole-exclusion hypothesis `α + β ≠ 1` supplied:
$$\mathrm{CRPS}(\mathrm{GB2}(\alpha, \beta, p, q) \mid y) = 2\mu - y +
\frac{2}{B(\alpha,\beta)}\left(y B(w; \alpha, \beta) +
\frac{y}{\alpha + \beta - 1} w^{\alpha - 1} (1 - w)^\beta
(1 - {}_2F_1(1, \alpha + \beta - 1; \alpha + p^{-1}; w))\right) -
\frac{2 q}{\alpha B(\alpha,\beta)^2} B(2\alpha + p^{-1}, 2\beta - p^{-1})
{}_3F_2(\alpha + \beta, 1, 2\alpha + p^{-1}; \alpha + 1, 2\alpha + 2\beta; 1).$$
-/
theorem gbp_crps {α β p q y : ℝ} (hα : 0 < α) (hp : 0 < p) (hq : 0 < q)
    (hβp : 1 < β * p) (hαβ : α + β ≠ 1) (hy : 0 ≤ y) :
    let μ := generalizedBetaPrimeMeasure α β p q
    let w := y ^ p / (q ^ p + y ^ p)
    crps μ y =
      2 * (∫ x, x ∂μ) - y +
        (2 / beta α β) * (y * incompleteBeta w α β +
          (y / (α + β - 1)) * w ^ (α - 1) * (1 - w) ^ β *
            (1 - ordinaryHypergeometric 1 (α + β - 1) (α + p⁻¹) w)) -
        (2 * q / (α * beta α β ^ 2)) * beta (2 * α + p⁻¹) (2 * β - p⁻¹) *
          Hypergeometric.generalized ![α + β, 1, 2 * α + p⁻¹] ![α + 1, 2 * α + 2 * β] 1 := by
  intro μ w
  have hβ : 0 < β := pos_of_mul_pos_left (zero_lt_one.trans hβp) hp.le
  let _ := isProbabilityMeasure_generalizedBetaPrimeMeasure hα hβ hp hq
  have hint : Integrable id μ := (integrable_id_gbpMeasure_iff hα hβ hp hq).mpr hβp
  rw [crps_eq_expectation_add_sub hint y, gbp_abs_sub_expectation hα hp hq hβp hαβ hy,
    gbp_two_mul_expectation_mul_cdf hα hp hq hβp]
  ring

/-! ### 4. Numerical Table Witness -/

/-- Exact rational verification matching Table 1, Row 14 (`tab:numerical`):
at `(α, β, p, q, y) = (2, 2, 1, 1, 2)`,
`crps (generalizedBetaPrimeMeasure 2 2 1 1) 2 = 26 / 45` (`≈ 0.577778`). -/
theorem gbp_crps_table_row14_witness :
    crps (generalizedBetaPrimeMeasure 2 2 1 1) 2 = 26 / 45 := by
  let μ := generalizedBetaPrimeMeasure 2 2 1 1
  have _ : IsProbabilityMeasure μ :=
    isProbabilityMeasure_generalizedBetaPrimeMeasure two_pos two_pos one_pos one_pos
  have hint : Integrable id μ :=
    (integrable_id_gbpMeasure_iff two_pos two_pos one_pos one_pos).mpr (by norm_num)
  have hmean : ∫ x, x ∂μ = 2 := by
    rw [integral_id_gbpMeasure_eq_Gamma two_pos one_pos one_pos (by norm_num)]
    norm_num [show (2 : ℝ) + (1 : ℝ)⁻¹ = ((2 : ℕ) : ℝ) + 1 by norm_num,
      show (2 : ℝ) - (1 : ℝ)⁻¹ = ((0 : ℕ) : ℝ) + 1 by norm_num,
      show (2 : ℝ) = ((1 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial, Nat.factorial]
  have hbeta : beta 2 2 = 1 / 6 := by
    rw [ProbabilityTheory.beta]
    have h4 : (2 : ℝ) + 2 = ((3 : ℕ) : ℝ) + 1 := by norm_num
    have h2 : (2 : ℝ) = ((1 : ℕ) : ℝ) + 1 := by norm_num
    rw [h4, h2, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  have h2f1 : ordinaryHypergeometric ((2 : ℝ) + 2) 1 (2 + (1 : ℝ)⁻¹ + 1)
      ((2 : ℝ) ^ (1 : ℝ) / (1 ^ (1 : ℝ) + 2 ^ (1 : ℝ))) = 3 := by
    have h4a : (2 : ℝ) + 2 = 4 := by norm_num
    have h4c : (2 : ℝ) + (1 : ℝ)⁻¹ + 1 = 4 := by norm_num
    have hw : (2 : ℝ) ^ (1 : ℝ) / (1 ^ (1 : ℝ) + 2 ^ (1 : ℝ)) = 2 / 3 := by norm_num
    rw [h4a, h4c, hw, ordinaryHypergeometric_diag_one (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have habs : ∫ x, |x - 2| ∂μ = 16 / 9 := by
    rw [gbp_abs_sub_expectation_poleFree two_pos one_pos one_pos (by norm_num) (by norm_num)]
    rw [hmean, hbeta, h2f1,
      show (2 : ℝ) ^ (1 : ℝ) / (1 ^ (1 : ℝ) + 2 ^ (1 : ℝ)) = 2 / 3 by norm_num,
      incompleteBeta_two_two]
    norm_num
  have h2xf : 2 * ∫ x, x * cdf μ x ∂μ = 16 / 5 := by
    rw [gbp_two_mul_expectation_mul_cdf_eq_integral two_pos one_pos one_pos (by norm_num), hbeta]
    have hcongr : ∫ u in (0 : ℝ)..1,
        u ^ ((2 : ℝ) + 1⁻¹ - 1) * (1 - u) ^ ((2 : ℝ) - 1⁻¹ - 1) * incompleteBeta u 2 2 =
        ∫ u in (0 : ℝ)..1, (u ^ 4 / 2 - u ^ 5 / 3) := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at hu
      have he1 : (2 : ℝ) + (1 : ℝ)⁻¹ - 1 = ((2 : ℕ) : ℝ) := by norm_num
      have he2 : (2 : ℝ) - (1 : ℝ)⁻¹ - 1 = 0 := by norm_num
      rw [he1, he2, Real.rpow_natCast, Real.rpow_zero, mul_one, incompleteBeta_two_two]
      ring
    have hderiv : ∀ u ∈ Set.uIcc 0 1,
        HasDerivAt (fun s : ℝ ↦ s ^ 5 / 10 - s ^ 6 / 18) (u ^ 4 / 2 - u ^ 5 / 3) u := by
      intro u _
      have hd := ((hasDerivAt_pow 5 u).div_const 10).sub ((hasDerivAt_pow 6 u).div_const 18)
      convert hd using 1
      ring
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    norm_num
  rw [crps_eq_expectation_add_sub hint 2]
  dsimp only [μ] at habs hmean h2xf ⊢
  rw [habs, hmean, h2xf]
  norm_num

end Papers.arxiv_2603_13622

end
