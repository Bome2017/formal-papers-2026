module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anish Gupta, "A rate for the average
   vacancy of uniformly random matchings in linear hypergraphs", arXiv:2609.26133,
   https://arxiv.org/abs/2609.26133. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_26133.Appendix

import Papers.arxiv_2609_26133.AppendixBounds
import Papers.arxiv_2609_26133.Shearer

/-!
# Certified Numerical Enclosures and Accompanying Computations (Appendices A--B)

This module formalizes the rigorous two-sided numerical enclosures of Appendix A and the
accompanying calculation checks of Appendix B of `main.tex`, building on the rate
definitions in `Papers.arxiv_2609_26133.Appendix` and elementary transcendental enclosures in
`Papers.arxiv_2609_26133.AppendixBounds`:

1. **Appendix A grid and asymptotic enclosures**:
   - Certified rational enclosures for `appBStar` at `L = 10 ^ 3, 10 ^ 4, 10 ^ 6`, `appBFour` at
     `L = 10 ^ 3, 10 ^ 4, 10 ^ 6` (`c₃ = 1` and `100`) and `L = 10 ^ 10` (comparison ratio
     `> 50`), `appKappaFour L 1 * L` versus `4 * Real.log L` at `L = 10 ^ 6, 10 ^ 20, 10 ^ 25`,
     and `appCFour L 1 / Real.log L` at `L = 10 ^ 25, 10 ^ 30`.
2. **Accompanying Appendix B rational checks**:
   - Exact rational verification of the vacancy identity, pointwise lower bound, and Shearer bound
     on `fanoHypergraph` and `complete 2 (Fin 3)`, deterministic trimming relations on two
     concrete hypergraphs, and finite-range checks of the size-bias and trial-domination
     identities.

## Main declarations

- `Papers.arxiv_2609_26133.appBStar_1e3_bounds`, `appBFour_1e3_bounds`,
  `appBStar_1e4_bounds`, `appBFour_1e4_gt`, `appBStar_1e6_bounds`, `appBFour_1e6_bounds`,
  `appBFour_1e6_c100_gt`, `appBFour_1e10_ratio_gt_fifty`, `appKappaFour_mul_1e6_gt`,
  `appKappaFour_mul_1e20_gt`, `appKappaFour_mul_1e25_lt`, `appCFour_1e25_bounds`,
  `appCFour_1e30_bounds`.
- `Papers.arxiv_2609_26133.fanoHypergraph_computations_check`,
  `Papers.arxiv_2609_26133.complete_two_fin_three_computations_check`,
  `Papers.arxiv_2609_26133.deterministic_trimming_two_instances_check`,
  `Papers.arxiv_2609_26133.binomial_sizeBias_domination_finite_range_check`.

## Source correspondence

- `main.tex`, Appendix A and
  Appendix B:
  - `\label{app:rate}` table and notes: `Papers.arxiv_2609_26133.appBStar_1e3_bounds`,
    `appBFour_1e3_bounds`, `appBStar_1e4_bounds`, `appBFour_1e4_gt`, `appBStar_1e6_bounds`,
    `appBFour_1e6_bounds`, `appBFour_1e6_c100_gt`, `appBFour_1e10_ratio_gt_fifty`,
    `appKappaFour_mul_1e6_gt`, `appKappaFour_mul_1e20_gt`, `appKappaFour_mul_1e25_lt`,
    `appCFour_1e25_bounds`, `appCFour_1e30_bounds`.
  - `\label{app:computations}` accompanying checks:
    `Papers.arxiv_2609_26133.fanoHypergraph_computations_check`,
    `Papers.arxiv_2609_26133.complete_two_fin_three_computations_check`,
    `Papers.arxiv_2609_26133.deterministic_trimming_two_instances_check`,
    `Papers.arxiv_2609_26133.binomial_sizeBias_domination_finite_range_check`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_26133

open Filter Finset MeasureTheory ProbabilityTheory TauCeti.UniformHypergraph
open TauCeti (UniformHypergraph)
open scoped ENNReal unitInterval Topology

/-! ### 1. Rigorous Two-Sided Enclosures for Appendix A Grid and Asymptotic Notes -/

section NumericalEnclosures

private lemma appEta_enclosure {δ κ κ_lo κ_hi s s_hi : ℝ}
    (hδ : 0 < δ) (hκ_lo : 0 ≤ κ_lo) (hκ1 : κ_lo ≤ κ) (hκ2 : κ ≤ κ_hi)
    (hs0 : 0 ≤ s) (hs1 : s ≤ s_hi) (h1 : δ + 3 * s_hi ≤ 1) :
    (2 * δ + κ_lo) / (1 + δ + κ_lo) ≤ (2 * δ + κ + 3 * s) / (1 + δ + κ) ∧
      (2 * δ + κ + 3 * s) / (1 + δ + κ) ≤ (2 * δ + κ_hi + 3 * s_hi) / (1 + δ + κ_hi) ∧
      0 ≤ (2 * δ + κ_lo) / (1 + δ + κ_lo) ∧
      (2 * δ + κ_hi + 3 * s_hi) / (1 + δ + κ_hi) ≤ 1 := by
  have hd1 : 0 < 1 + δ + κ_lo := by linarith
  have hd2 : 0 < 1 + δ + κ := by linarith
  have hd3 : 0 < 1 + δ + κ_hi := by linarith
  have hid1 : (2 * δ + κ_lo) / (1 + δ + κ_lo) = 1 - (1 - δ) / (1 + δ + κ_lo) := by
    field_simp [hd1.ne']; ring
  have hid2 : (2 * δ + κ + 3 * s) / (1 + δ + κ) = 1 - (1 - δ - 3 * s) / (1 + δ + κ) := by
    field_simp [hd2.ne']; ring
  have hid3 : (2 * δ + κ_hi + 3 * s_hi) / (1 + δ + κ_hi) =
      1 - (1 - δ - 3 * s_hi) / (1 + δ + κ_hi) := by
    field_simp [hd3.ne']; ring
  have hlo : (1 - δ - 3 * s) / (1 + δ + κ) ≤ (1 - δ) / (1 + δ + κ_lo) :=
    div_le_div₀ (by linarith) (by linarith) hd1 (by linarith)
  have hhi : (1 - δ - 3 * s_hi) / (1 + δ + κ_hi) ≤ (1 - δ - 3 * s) / (1 + δ + κ) :=
    div_le_div₀ (by linarith) (by linarith) hd2 (by linarith)
  refine ⟨by rw [hid1, hid2]; linarith, by rw [hid2, hid3]; linarith,
    div_nonneg (by linarith) hd1.le, (div_le_one hd3).mpr (by linarith)⟩

private lemma appC_enclosure {L η η_lo η_hi la la_lo la_hi l2 l2_lo l2_hi : ℝ}
    (hη1 : η_lo ≤ η) (hη2 : η ≤ η_hi)
    (hla1 : la_lo ≤ la) (hla2 : la ≤ la_hi) (hlaL : la ≤ L)
    (h1m_lo : 0 ≤ 1 - η_lo) (h1m_hi : 0 ≤ 1 - η_hi)
    (hl21 : l2_lo ≤ l2) (hl22 : l2 ≤ l2_hi) :
    η_lo * L + (1 - η_lo) * la_lo + l2_lo ≤ η * L + (1 - η) * la + l2 ∧
      η * L + (1 - η) * la + l2 ≤ η_hi * L + (1 - η_hi) * la_hi + l2_hi := by
  have hL_la : 0 ≤ L - la := by linarith
  have hid (x : ℝ) : x * L + (1 - x) * la = la + x * (L - la) := by ring
  constructor
  · have h1 : η_lo * L + (1 - η_lo) * la_lo ≤ η_lo * L + (1 - η_lo) * la := by gcongr
    have h2 : la + η_lo * (L - la) ≤ la + η * (L - la) := by gcongr
    linarith [hid η_lo, hid η]
  · have h1 : η_hi * L + (1 - η_hi) * la ≤ η_hi * L + (1 - η_hi) * la_hi := by gcongr
    have h2 : la + η * (L - la) ≤ la + η_hi * (L - la) := by gcongr
    linarith [hid η, hid η_hi]

private lemma appKappaFour_bounds {m q r : ℕ} (hm : 3 ≤ m) (hdiv : 4 * m = 3 * q + r)
    {c₃ cr_lo cr_hi k_lo k_hi : ℝ} (hc : 0 ≤ c₃) (hcr0 : 0 ≤ cr_lo)
    (hcr1 : cr_lo ≤ ((10 : ℝ) ^ r) ^ (-1 / 3 : ℝ))
    (hcr2 : ((10 : ℝ) ^ r) ^ (-1 / 3 : ℝ) ≤ cr_hi)
    (hk1 : k_lo ≤ c₃ * (1 + (2 / 3 : ℝ) * ((10 : ℝ) ^ m)⁻¹ - ((10 : ℝ) ^ m)⁻¹ ^ 2) *
      (((10 : ℝ) ^ q)⁻¹ * cr_lo) *
      (4 * (m : ℝ) * (23025850929939 / 10 ^ 13) +
        ((10 : ℝ) ^ m)⁻¹ / (1 + ((10 : ℝ) ^ m)⁻¹)) ^ 4)
    (hk2 : c₃ * (1 + (2 / 3 : ℝ) * ((10 : ℝ) ^ m)⁻¹) * (((10 : ℝ) ^ q)⁻¹ * cr_hi) *
      (4 * (m : ℝ) * (23025850929943 / 10 ^ 13) + ((10 : ℝ) ^ m)⁻¹) ^ 4 ≤ k_hi) :
    k_lo ≤ appKappaFour ((10 : ℝ) ^ m) c₃ ∧ appKappaFour ((10 : ℝ) ^ m) c₃ ≤ k_hi := by
  let L : ℝ := (10 : ℝ) ^ m
  let d : ℝ := L⁻¹
  have h10_3 : (1000 : ℝ) ≤ L :=
    (show (1000 : ℝ) = (10 : ℝ) ^ 3 by norm_num).trans_le (pow_le_pow_right₀ (by norm_num) hm)
  have hL_pos : 0 < L := by linarith
  have hd_nn : 0 ≤ d := inv_nonneg.mpr hL_pos.le
  have hd_le : d ≤ 1 / 2 := by
    dsimp only [d]; rw [inv_eq_one_div, div_le_iff₀ hL_pos]; linarith
  have hp23 := rpow_two_thirds_one_add_enclosure hd_nn hd_le
  have hpow_m43 := ten_pow_rpow_neg_four_thirds_eq hdiv
  have hq_nn : (0 : ℝ) ≤ ((10 : ℝ) ^ q)⁻¹ := by positivity
  have hlm_lo : ((10 : ℝ) ^ q)⁻¹ * cr_lo ≤ L ^ (-4 / 3 : ℝ) := by
    dsimp only [L]; rw [hpow_m43]; exact mul_le_mul_of_nonneg_left hcr1 hq_nn
  have hlm_hi : L ^ (-4 / 3 : ℝ) ≤ ((10 : ℝ) ^ q)⁻¹ * cr_hi := by
    dsimp only [L]; rw [hpow_m43]; exact mul_le_mul_of_nonneg_left hcr2 hq_nn
  have hlm_lo_nn : 0 ≤ ((10 : ℝ) ^ q)⁻¹ * cr_lo := mul_nonneg hq_nn hcr0
  have hlm_hi_nn : 0 ≤ ((10 : ℝ) ^ q)⁻¹ * cr_hi := hlm_lo_nn.trans (hlm_lo.trans hlm_hi)
  have hlog_tau : Real.log ((1 + d) * L ^ 4) = Real.log (1 + d) + 4 * Real.log L := by
    rw [Real.log_mul (by linarith) (pow_pos hL_pos 4).ne', Real.log_pow]; ring
  have hl1d := log_one_add_enclosure hd_nn
  have hl10m := log_ten_pow_enclosure m
  let ltau_lo := 4 * (m : ℝ) * (23025850929939 / 10 ^ 13 : ℝ) + d / (1 + d)
  let ltau_hi := 4 * (m : ℝ) * (23025850929943 / 10 ^ 13 : ℝ) + d
  have hltau_lo : ltau_lo ≤ Real.log ((1 + d) * L ^ 4) := by
    rw [hlog_tau]
    change 4 * (m : ℝ) * (23025850929939 / 10 ^ 13 : ℝ) + d / (1 + d) ≤
      Real.log (1 + d) + 4 * Real.log ((10 : ℝ) ^ m)
    linarith [hl1d.1, hl10m.1]
  have hltau_hi : Real.log ((1 + d) * L ^ 4) ≤ ltau_hi := by
    rw [hlog_tau]
    change Real.log (1 + d) + 4 * Real.log ((10 : ℝ) ^ m) ≤
      4 * (m : ℝ) * (23025850929943 / 10 ^ 13 : ℝ) + d
    linarith [hl1d.2, hl10m.2]
  have hltau_lo_nn : 0 ≤ ltau_lo := by
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hd1_nn : 0 ≤ d / (1 + d) := div_nonneg hd_nn (by linarith)
    dsimp only [ltau_lo]; positivity
  rw [appKappaFour_def]
  change k_lo ≤ c₃ * (1 + d) ^ (2 / 3 : ℝ) * L ^ (-4 / 3 : ℝ) *
      Real.log ((1 + d) * L ^ 4) ^ 4 ∧
    c₃ * (1 + d) ^ (2 / 3 : ℝ) * L ^ (-4 / 3 : ℝ) * Real.log ((1 + d) * L ^ 4) ^ 4 ≤ k_hi
  refine ⟨hk1.trans ?_, ?_⟩
  · exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hp23.1 hc) hlm_lo hlm_lo_nn
      (mul_nonneg hc (Real.rpow_nonneg (by linarith) _)))
      (pow_le_pow_left₀ hltau_lo_nn hltau_lo 4) (pow_nonneg hltau_lo_nn 4)
      (mul_nonneg (mul_nonneg hc (Real.rpow_nonneg (by linarith) _))
        (Real.rpow_nonneg hL_pos.le _))
  · refine (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hp23.2 hc) hlm_hi
      (Real.rpow_nonneg hL_pos.le _) (mul_nonneg hc (by positivity)))
      (pow_le_pow_left₀ (hltau_lo_nn.trans hltau_lo) hltau_hi 4)
      (pow_nonneg (hltau_lo_nn.trans hltau_lo) 4)
      (mul_nonneg (mul_nonneg hc (by positivity)) hlm_hi_nn)).trans hk2

private lemma appCFour_BFour_of_kappa_bounds {m : ℕ} (hm : 3 ≤ m)
    {c₃ k_lo k_hi C_lo C_hi B_lo B_hi : ℝ}
    (hk0 : 0 ≤ k_lo) (hkap : k_lo ≤ appKappaFour ((10 : ℝ) ^ m) c₃ ∧
      appKappaFour ((10 : ℝ) ^ m) c₃ ≤ k_hi)
    (hC1 : C_lo ≤
      ((2 * ((10 : ℝ) ^ m)⁻¹ + k_lo) / (1 + ((10 : ℝ) ^ m)⁻¹ + k_lo)) * (10 : ℝ) ^ m +
      (1 - (2 * ((10 : ℝ) ^ m)⁻¹ + k_lo) / (1 + ((10 : ℝ) ^ m)⁻¹ + k_lo)) *
        (4 * (m : ℝ) * (23025850929939 / 10 ^ 13)) + 6931471805599 / 10 ^ 13)
    (hC2 : ((2 * ((10 : ℝ) ^ m)⁻¹ + k_hi + 3 * ((10 : ℝ) ^ 48)⁻¹) /
        (1 + ((10 : ℝ) ^ m)⁻¹ + k_hi)) * (10 : ℝ) ^ m +
      (1 - (2 * ((10 : ℝ) ^ m)⁻¹ + k_hi + 3 * ((10 : ℝ) ^ 48)⁻¹) /
        (1 + ((10 : ℝ) ^ m)⁻¹ + k_hi)) *
        (4 * (m : ℝ) * (23025850929943 / 10 ^ 13)) + 6931471805600 / 10 ^ 13 ≤ C_hi)
    (hB1 : B_lo ≤ (C_lo + 6931471805599 / 10 ^ 13) / (10 : ℝ) ^ m)
    (hB2 : (C_hi + 6931471805600 / 10 ^ 13) / (10 : ℝ) ^ m ≤ B_hi) :
    C_lo ≤ appCFour ((10 : ℝ) ^ m) c₃ ∧ appCFour ((10 : ℝ) ^ m) c₃ ≤ C_hi ∧
      B_lo ≤ appBFour ((10 : ℝ) ^ m) c₃ ∧ appBFour ((10 : ℝ) ^ m) c₃ ≤ B_hi := by
  let L : ℝ := (10 : ℝ) ^ m
  let d : ℝ := L⁻¹
  have h10_3 : (1000 : ℝ) ≤ L :=
    (show (1000 : ℝ) = (10 : ℝ) ^ 3 by norm_num).trans_le (pow_le_pow_right₀ (by norm_num) hm)
  have hL_pos : 0 < L := by linarith
  have hd_pos : 0 < d := inv_pos.mpr hL_pos
  have hd_le : d ≤ 1 / 1000 := by
    dsimp only [d]; rw [inv_eq_one_div, div_le_iff₀ hL_pos]; linarith
  have hs_le : Real.sqrt (appEpsFour L) ≤ ((10 : ℝ) ^ 48)⁻¹ := by
    rw [appEpsFour_def]; exact sqrt_exp_neg_le_inv_ten_pow_48 (by nlinarith)
  have heta := appEta_enclosure hd_pos hk0 hkap.1 hkap.2 (Real.sqrt_nonneg _) hs_le
    (by norm_num at *; linarith)
  have hl4_eq : Real.log (L ^ 4) = 4 * Real.log ((10 : ℝ) ^ m) := by rw [Real.log_pow]; ring
  have hl10m := log_ten_pow_enclosure m
  have hla1 : 4 * (m : ℝ) * (23025850929939 / 10 ^ 13) ≤ Real.log (L ^ 4) := by
    rw [hl4_eq]; linarith [hl10m.1]
  have hla2 : Real.log (L ^ 4) ≤ 4 * (m : ℝ) * (23025850929943 / 10 ^ 13) := by
    rw [hl4_eq]; linarith [hl10m.2]
  have hm10 : 12 * (m : ℝ) ≤ (10 : ℝ) ^ m := by
    clear hkap hC1 hC2 hB1 hB2 hs_le heta hl4_eq hl10m hla1 hla2 hd_pos hd_le hL_pos h10_3
    induction hm with
    | refl => norm_num
    | @step k hk ih =>
        have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        have hpow : (36 : ℝ) ≤ (10 : ℝ) ^ k := by linarith
        rw [pow_succ]; push_cast; linarith
  have hlaL : Real.log (L ^ 4) ≤ L := by
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    dsimp only [L]; linarith
  have h2 := log_two_enclosure
  have hC := appC_enclosure heta.1 heta.2.1 hla1 hla2 hlaL (by linarith [heta.2.2.1])
    (by linarith [heta.2.2.2]) h2.1 h2.2
  have hC_lo : C_lo ≤ appCFour L c₃ := by rw [appCFour_def, appEtaFour_def]; exact hC1.trans hC.1
  have hC_hi : appCFour L c₃ ≤ C_hi := by rw [appCFour_def, appEtaFour_def]; exact hC.2.trans hC2
  rw [appBFour_def]
  exact ⟨hC_lo, hC_hi,
    hB1.trans (div_le_div_of_nonneg_right (by linarith [hC_lo, h2.1]) hL_pos.le),
    (div_le_div_of_nonneg_right (by linarith [hC_hi, h2.2]) hL_pos.le).trans hB2⟩

private lemma log_floor_cube_pow15_bounds {L x_lo x_hi y_lo y_hi la_lo la_hi : ℝ}
    (hL : 1000 ≤ L) (hx0 : 0 < x_lo) (hx1 : x_lo ≤ Real.log L) (hx2 : Real.log L ≤ x_hi)
    (hy1 : y_lo ≤ Real.log (Real.log L)) (hy2 : Real.log (Real.log L) ≤ y_hi)
    (h10_7 : (10 : ℝ) ^ 7 ≤ L ^ 3 * x_lo ^ 15)
    (hla1 : la_lo ≤ 3 * x_lo + 15 * y_lo - (1 / 10 ^ 6 : ℝ))
    (hla2 : 3 * x_hi + 15 * y_hi ≤ la_hi) :
    L ^ 3 * x_lo ^ 15 - 1 ≤ (appAStar L : ℝ) ∧
      (appAStar L : ℝ) ≤ L ^ 3 * x_hi ^ 15 ∧
      la_lo ≤ Real.log (appAStar L : ℝ) ∧ Real.log (appAStar L : ℝ) ≤ la_hi := by
  have hL_pos : 0 < L := by linarith
  have hrl_pos : 0 < Real.log L := hx0.trans_le hx1
  have hx_lo_le : L ^ 3 * x_lo ^ 15 ≤ L ^ 3 * Real.log L ^ 15 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0.le hx1 15) (pow_nonneg hL_pos.le 3)
  have hx_hi_le : L ^ 3 * Real.log L ^ 15 ≤ L ^ 3 * x_hi ^ 15 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hrl_pos.le hx2 15) (pow_nonneg hL_pos.le 3)
  have ha_floor : L ^ 3 * Real.log L ^ 15 - 1 ≤ (appAStar L : ℝ) := by
    rw [appAStar_def]; linarith [Nat.lt_floor_add_one (L ^ 3 * Real.log L ^ 15)]
  have ha_ceil : (appAStar L : ℝ) ≤ L ^ 3 * Real.log L ^ 15 := by
    rw [appAStar_def]
    exact Nat.floor_le (mul_nonneg (pow_nonneg hL_pos.le 3) (pow_nonneg hrl_pos.le 15))
  have ha_lo : L ^ 3 * x_lo ^ 15 - 1 ≤ (appAStar L : ℝ) :=
    (sub_le_sub_right hx_lo_le 1).trans ha_floor
  have ha_pos : 0 < (appAStar L : ℝ) := by linarith
  have hfrac : (1 - (1 / (10 ^ 6 + 1) : ℝ)) * (L ^ 3 * Real.log L ^ 15) ≤ (appAStar L : ℝ) := by
    have h1 : (10 : ℝ) ^ 7 ≤ L ^ 3 * Real.log L ^ 15 := h10_7.trans hx_lo_le
    linarith
  have hlog_lo : la_lo ≤ Real.log (appAStar L : ℝ) := by
    have hc_pos : (0 : ℝ) < 1 - 1 / (10 ^ 6 + 1) := by norm_num
    have hprod_pos : 0 < (L ^ 3) * (Real.log L ^ 15) :=
      mul_pos (pow_pos hL_pos 3) (pow_pos hrl_pos 15)
    have hle := Real.log_le_log (mul_pos hc_pos hprod_pos) hfrac
    rw [Real.log_mul hc_pos.ne' hprod_pos.ne',
      Real.log_mul (pow_pos hL_pos 3).ne' (pow_pos hrl_pos 15).ne',
      Real.log_pow, Real.log_pow] at hle
    have hsub := log_one_sub_lower_bound (t := (1 / (10 ^ 6 + 1) : ℝ)) (by norm_num)
    norm_num at hsub hle; linarith
  have hlog_hi : Real.log (appAStar L : ℝ) ≤ la_hi := by
    have hle := Real.log_le_log ha_pos ha_ceil
    rw [Real.log_mul (pow_pos hL_pos 3).ne' (pow_pos hrl_pos 15).ne',
      Real.log_pow, Real.log_pow] at hle
    norm_num at hle; linarith
  exact ⟨ha_lo, ha_ceil.trans hx_hi_le, hlog_lo, hlog_hi⟩

private lemma appBStar_bounds {L lnL_lo lnL_hi ll_lo ll_hi A_lo A_hi r_lo r_hi la_lo la_hi
    k_lo k_hi B_lo B_hi : ℝ}
    (hL : 1000 ≤ L) (hln0 : 0 < lnL_lo)
    (hln : lnL_lo ≤ Real.log L ∧ Real.log L ≤ lnL_hi)
    (hll : ll_lo ≤ Real.log (Real.log L) ∧ Real.log (Real.log L) ≤ ll_hi)
    (h10_7 : (10 : ℝ) ^ 7 ≤ L ^ 3 * lnL_lo ^ 15)
    (hA1 : A_lo ≤ L ^ 3 * lnL_lo ^ 15 - 1) (hA2 : L ^ 3 * lnL_hi ^ 15 ≤ A_hi)
    (hr0 : 0 < r_lo) (hr_hi0 : 0 < r_hi)
    (hr1 : r_lo ^ 3 * A_hi ≤ 1) (hr2 : 1 ≤ r_hi ^ 3 * A_lo)
    (heps : 320 ≤ L⁻¹ ^ 2 * A_lo / 24)
    (hla1 : la_lo ≤ 3 * lnL_lo + 15 * ll_lo - (1 / 10 ^ 6 : ℝ))
    (hla2 : 3 * lnL_hi + 15 * ll_hi ≤ la_hi)
    (hla0 : 0 ≤ la_lo) (hlaL : la_hi ≤ L) (hk0 : 0 ≤ k_lo)
    (hk1 : k_lo ≤ (1 + (2 / 3 : ℝ) * L⁻¹ - L⁻¹ ^ 2) * r_lo * (la_lo + L⁻¹ / (1 + L⁻¹)) ^ 4)
    (hk2 : (1 + (2 / 3 : ℝ) * L⁻¹) * r_hi * (la_hi + L⁻¹) ^ 4 ≤ k_hi)
    (hB1 : B_lo <
      ((((2 * L⁻¹ + k_lo) / (1 + L⁻¹ + k_lo)) * L +
        (1 - (2 * L⁻¹ + k_lo) / (1 + L⁻¹ + k_lo)) * la_lo + 6931471805599 / 10 ^ 13) +
        6931471805599 / 10 ^ 13) / L)
    (hB2 :
      ((((2 * L⁻¹ + k_hi + 3 * ((10 : ℝ) ^ 48)⁻¹) / (1 + L⁻¹ + k_hi)) * L +
        (1 - (2 * L⁻¹ + k_hi + 3 * ((10 : ℝ) ^ 48)⁻¹) / (1 + L⁻¹ + k_hi)) * la_hi +
          6931471805600 / 10 ^ 13) + 6931471805600 / 10 ^ 13) / L < B_hi) :
    B_lo < appBStar L 1 ∧ appBStar L 1 < B_hi := by
  have hL_pos : 0 < L := by linarith
  have hd_pos : 0 < L⁻¹ := inv_pos.mpr hL_pos
  have hd_le : L⁻¹ ≤ 1 / 1000 := by rw [inv_eq_one_div, div_le_iff₀ hL_pos]; linarith
  obtain ⟨ha_lo0, ha_hi0, hloga_lo, hloga_hi⟩ :=
    log_floor_cube_pow15_bounds hL hln0 hln.1 hln.2 hll.1 hll.2 h10_7 hla1 hla2
  have ha_lo : A_lo ≤ (appAStar L : ℝ) := hA1.trans ha_lo0
  have ha_hi : (appAStar L : ℝ) ≤ A_hi := ha_hi0.trans hA2
  have ha_pos : 0 < (appAStar L : ℝ) := by linarith [h10_7, ha_lo0]
  have hrpow_a := rpow_neg_one_third_enclosure ha_pos hr0
    ((mul_le_mul_of_nonneg_left ha_hi (pow_nonneg hr0.le 3)).trans hr1)
    (hr2.trans (mul_le_mul_of_nonneg_left ha_lo (pow_nonneg hr_hi0.le 3)))
  have hp23 := rpow_two_thirds_one_add_enclosure hd_pos.le (by linarith)
  have hl1d := log_one_add_enclosure hd_pos.le
  have hlog_tau : Real.log ((1 + L⁻¹) * (appAStar L : ℝ)) =
      Real.log (1 + L⁻¹) + Real.log (appAStar L : ℝ) := Real.log_mul (by linarith) ha_pos.ne'
  have hltau_lo : la_lo + L⁻¹ / (1 + L⁻¹) ≤ Real.log ((1 + L⁻¹) * (appAStar L : ℝ)) := by
    rw [hlog_tau]; linarith [hl1d.1, hloga_lo]
  have hltau_hi : Real.log ((1 + L⁻¹) * (appAStar L : ℝ)) ≤ la_hi + L⁻¹ := by
    rw [hlog_tau]; linarith [hl1d.2, hloga_hi]
  have hltau_nn : 0 ≤ la_lo + L⁻¹ / (1 + L⁻¹) :=
    add_nonneg hla0 (div_nonneg hd_pos.le (by linarith))
  have hkap_lo : k_lo ≤ appKappaStar L 1 := by
    rw [appKappaStar_def, one_mul]
    exact hk1.trans (mul_le_mul (mul_le_mul hp23.1 hrpow_a.1 hr0.le
      (Real.rpow_nonneg (by linarith) _))
      (pow_le_pow_left₀ hltau_nn hltau_lo 4) (pow_nonneg hltau_nn 4)
      (mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg ha_pos.le _)))
  have hkap_hi : appKappaStar L 1 ≤ k_hi := by
    rw [appKappaStar_def, one_mul]
    refine (mul_le_mul (mul_le_mul hp23.2 hrpow_a.2 (Real.rpow_nonneg ha_pos.le _)
        (by positivity))
      (pow_le_pow_left₀ (hltau_nn.trans hltau_lo) hltau_hi 4)
      (pow_nonneg (hltau_nn.trans hltau_lo) 4)
      (mul_nonneg (by positivity) hr_hi0.le)).trans hk2
  have hs_le : Real.sqrt (appEpsStar L) ≤ ((10 : ℝ) ^ 48)⁻¹ := by
    rw [appEpsStar_def]
    exact sqrt_exp_neg_le_inv_ten_pow_48 (heps.trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha_lo (sq_nonneg _)) (by norm_num)))
  have heta := appEta_enclosure hd_pos hk0 hkap_lo hkap_hi (Real.sqrt_nonneg _) hs_le
    (by norm_num at *; linarith)
  have h2 := log_two_enclosure
  have hC := appC_enclosure heta.1 heta.2.1 hloga_lo hloga_hi (hloga_hi.trans hlaL)
    (by linarith [heta.2.2.1]) (by linarith [heta.2.2.2]) h2.1 h2.2
  rw [appBStar_def, appCStar_def, appEtaStar_def]
  exact ⟨hB1.trans_le (div_le_div_of_nonneg_right (by linarith [hC.1, h2.1]) hL_pos.le),
    (div_le_div_of_nonneg_right (by linarith [hC.2, h2.2]) hL_pos.le).trans_lt hB2⟩

/-- Appendix A table at `L = 10^3`: `0.318 < appBStar (10 ^ 3) 1 < 0.319`. -/
theorem appBStar_1e3_bounds :
    (0.318 : ℝ) < appBStar (10 ^ 3) 1 ∧ appBStar (10 ^ 3) 1 < 0.319 := by
  have hl := log_ten_pow_enclosure 3
  refine appBStar_bounds (lnL_lo := 1381551 / 200000) (lnL_hi := 1726939 / 250000)
    (A_lo := 3890934215450208057604) (A_hi := 3890942664515407270184)
    (r_lo := 635791 / 10 ^ 13) (r_hi := 635794 / 10 ^ 13)
    (la_lo := 497128 / 10 ^ 4) (la_hi := 497130 / 10 ^ 4)
    (k_lo := 3886 / 10 ^ 4) (k_hi := 3887 / 10 ^ 4)
    (by norm_num) (by norm_num) ⟨le_trans (by norm_num) hl.1, le_trans hl.2 (by norm_num)⟩
    log_log_1e3_enclosure (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Appendix A table at `L = 10^3`: `0.9 < appBFour (10 ^ 3) 1 < 1`. -/
theorem appBFour_1e3_bounds :
    (0.9 : ℝ) < appBFour (10 ^ 3) 1 ∧ appBFour (10 ^ 3) 1 < 1 := by
  have hk := appKappaFour_bounds (m := 3) (q := 4) (r := 0) (by decide) (by decide) (c₃ := 1)
    (cr_lo := 1) (cr_hi := 1) (k_lo := 583363 / 10 ^ 4) (k_hi := 583365 / 10 ^ 4)
    zero_le_one zero_le_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb := appCFour_BFour_of_kappa_bounds (m := 3) (by decide)
    (C_lo := 9843223 / 10 ^ 4) (C_hi := 9843225 / 10 ^ 4) (B_lo := 985 / 1000) (B_hi := 986 / 1000)
    (by norm_num) hk (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨lt_of_lt_of_le (by norm_num) hb.2.2.1, lt_of_le_of_lt hb.2.2.2 (by norm_num)⟩

/-- Appendix A table at `L = 10^4`: `0.026 < appBStar (10 ^ 4) 1 < 0.027`. -/
theorem appBStar_1e4_bounds :
    (0.026 : ℝ) < appBStar (10 ^ 4) 1 ∧ appBStar (10 ^ 4) 1 < 0.027 := by
  have hl := log_ten_pow_enclosure 4
  refine appBStar_bounds (lnL_lo := 460517 / 50000) (lnL_hi := 9210341 / 1000000)
    (A_lo := 291162163192047685649694750) (A_hi := 291162637380380276855055478)
    (r_lo := 150866 / 10 ^ 14) (r_hi := 150886 / 10 ^ 14)
    (la_lo := 6093 / 10 ^ 2) (la_hi := 6094 / 10 ^ 2)
    (k_lo := 207 / 10 ^ 4) (k_hi := 209 / 10 ^ 4)
    (by norm_num) (by norm_num) ⟨le_trans (by norm_num) hl.1, le_trans hl.2 (by norm_num)⟩
    log_log_1e4_enclosure (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Appendix A table at `L = 10^4`: `0.8 < appBFour (10 ^ 4) 1`. -/
theorem appBFour_1e4_gt : (0.8 : ℝ) < appBFour (10 ^ 4) 1 := by
  have hk := appKappaFour_bounds (m := 4) (q := 5) (r := 1) (by decide) (by decide) (c₃ := 1)
    (cr_lo := 46415888 / 10 ^ 8) (cr_hi := 46415889 / 10 ^ 8)
    (k_lo := 85515 / 10 ^ 4) (k_hi := 85516 / 10 ^ 4) zero_le_one (by norm_num)
    (by simpa using ten_rpow_neg_one_third_enclosure.1)
    (by simpa using ten_rpow_neg_one_third_enclosure.2) (by norm_num) (by norm_num)
  have hb := appCFour_BFour_of_kappa_bounds (m := 4) (by decide)
    (C_lo := 89577095 / 10 ^ 4) (C_hi := 89577205 / 10 ^ 4) (B_lo := 89 / 100) (B_hi := 90 / 100)
    (by norm_num) hk (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact lt_of_lt_of_le (by norm_num) hb.2.2.1

/-- Appendix A table at `L = 10^6`: `0.000168 < appBStar (10 ^ 6) 1 < 0.000170`. -/
theorem appBStar_1e6_bounds :
    (0.000168 : ℝ) < appBStar (10 ^ 6) 1 ∧ appBStar (10 ^ 6) 1 < 0.000170 := by
  have hl := log_ten_pow_enclosure 6
  refine appBStar_bounds (lnL_lo := 1381551 / 100000) (lnL_hi := 13815511 / 1000000)
    (A_lo := 127498132371872417631613298713676774)
    (A_hi := 127498270801286502511420221269914144)
    (r_lo := 19868 / 10 ^ 16) (r_hi := 19870 / 10 ^ 16)
    (la_lo := 8083 / 10 ^ 2) (la_hi := 8084 / 10 ^ 2)
    (k_lo := 848 / 10 ^ 7) (k_hi := 849 / 10 ^ 7)
    (by norm_num) (by norm_num) ⟨le_trans (by norm_num) hl.1, le_trans hl.2 (by norm_num)⟩
    log_log_1e6_enclosure (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Appendix A table at `L = 10^6`:
`0.085360456 ≤ appBFour (10 ^ 6) 1 ≤ 0.085360457`. -/
theorem appBFour_1e6_bounds :
    (0.085360456 : ℝ) ≤ appBFour (10 ^ 6) 1 ∧ appBFour (10 ^ 6) 1 ≤ 0.085360457 := by
  have hk := appKappaFour_bounds (m := 6) (q := 8) (r := 0) (by decide) (by decide) (c₃ := 1)
    (cr_lo := 1) (cr_hi := 1) (k_lo := 932627125140 / 10 ^ 13) (k_hi := 932627125143 / 10 ^ 13)
    zero_le_one zero_le_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb := appCFour_BFour_of_kappa_bounds (m := 6) (by decide)
    (C_lo := 853597638204192 / 10 ^ 10) (C_hi := 853597638206703 / 10 ^ 10)
    (B_lo := 0.085360456) (B_hi := 0.085360457) (by norm_num) hk
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hb.2.2.1, hb.2.2.2⟩

/-- Appendix A constant-sensitivity note at `L = 10^6, c₃ = 100`: `0.9 < appBFour (10 ^ 6) 100`. -/
theorem appBFour_1e6_c100_gt : (0.9 : ℝ) < appBFour (10 ^ 6) 100 := by
  have hk := appKappaFour_bounds (m := 6) (q := 8) (r := 0) (by decide) (by decide) (c₃ := 100)
    (cr_lo := 1) (cr_hi := 1) (k_lo := 932 / 10 ^ 2) (k_hi := 933 / 10 ^ 2)
    (by norm_num) zero_le_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb := appCFour_BFour_of_kappa_bounds (m := 6) (by decide)
    (C_lo := 9031069294 / 10 ^ 4) (C_hi := 9032007279 / 10 ^ 4)
    (B_lo := 903 / 1000) (B_hi := 904 / 1000) (by norm_num) hk
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact lt_of_lt_of_le (by norm_num) hb.2.2.1

/-- Appendix A constant-sensitivity note at `L = 10^10`:
`50 * appBFour (10 ^ 10) 1 < appBFour (10 ^ 10) 100`. -/
theorem appBFour_1e10_ratio_gt_fifty :
    50 * appBFour (10 ^ 10) 1 < appBFour (10 ^ 10) 100 := by
  have hk1 := appKappaFour_bounds (m := 10) (q := 13) (r := 1) (by decide) (by decide) (c₃ := 1)
    (cr_lo := 46415888 / 10 ^ 8) (cr_hi := 46415889 / 10 ^ 8)
    (k_lo := 33401 / 10 ^ 10) (k_hi := 33402 / 10 ^ 10) zero_le_one (by norm_num)
    (by simpa using ten_rpow_neg_one_third_enclosure.1)
    (by simpa using ten_rpow_neg_one_third_enclosure.2) (by norm_num) (by norm_num)
  have hb1 := appCFour_BFour_of_kappa_bounds (m := 10) (by decide)
    (C_lo := 334956846709204 / 10 ^ 10) (C_hi := 334966846642307 / 10 ^ 10)
    (B_lo := 3349 / 10 ^ 9) (B_hi := 3350 / 10 ^ 9) (by norm_num) hk1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hk100 :=
    appKappaFour_bounds (m := 10) (q := 13) (r := 1) (by decide) (by decide) (c₃ := 100)
      (cr_lo := 46415888 / 10 ^ 8) (cr_hi := 46415889 / 10 ^ 8)
      (k_lo := 33401 / 10 ^ 8) (k_hi := 33402 / 10 ^ 8) (by norm_num) (by norm_num)
      (by simpa using ten_rpow_neg_one_third_enclosure.1)
      (by simpa using ten_rpow_neg_one_third_enclosure.2) (by norm_num) (by norm_num)
  have hb100 := appCFour_BFour_of_kappa_bounds (m := 10) (by decide)
    (C_lo := 333907951050119 / 10 ^ 8) (C_hi := 333917944373071 / 10 ^ 8)
    (B_lo := 3339 / 10 ^ 7) (B_hi := 3340 / 10 ^ 7) (by norm_num) hk100
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hb1.2.2.2 (by norm_num))
    (lt_of_lt_of_le (by norm_num) hb100.2.2.1)

/-- Appendix A slow-asymptotic note at `L = 10^6`:
`4 * Real.log (10 ^ 6) < appKappaFour (10 ^ 6) 1 * 10 ^ 6`. -/
theorem appKappaFour_mul_1e6_gt :
    4 * Real.log (10 ^ 6) < appKappaFour (10 ^ 6) 1 * 10 ^ 6 := by
  have hk := (appKappaFour_bounds (m := 6) (q := 8) (r := 0) (by decide) (by decide) (c₃ := 1)
    (cr_lo := 1) (cr_hi := 1) (k_lo := 93262 / 10 ^ 6) (k_hi := 93263 / 10 ^ 6)
    zero_le_one zero_le_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (log_ten_pow_enclosure 6).2 (by norm_num))
    (lt_of_lt_of_le (by norm_num) (mul_le_mul_of_nonneg_right hk (by positivity)))

/-- Appendix A slow-asymptotic note at `L = 10^20`:
`4 * Real.log (10 ^ 20) < appKappaFour (10 ^ 20) 1 * 10 ^ 20`. -/
theorem appKappaFour_mul_1e20_gt :
    4 * Real.log (10 ^ 20) < appKappaFour (10 ^ 20) 1 * 10 ^ 20 := by
  have hk := (appKappaFour_bounds (m := 20) (q := 26) (r := 2) (by decide) (by decide) (c₃ := 1)
    (cr_lo := 21544346 / 10 ^ 8) (cr_hi := 21544347 / 10 ^ 8)
    (k_lo := 248 / 10 ^ 20) (k_hi := 249 / 10 ^ 20) zero_le_one (by norm_num)
    (by simpa using hundred_rpow_neg_one_third_enclosure.1)
    (by simpa using hundred_rpow_neg_one_third_enclosure.2) (by norm_num) (by norm_num)).1
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (log_ten_pow_enclosure 20).2 (by norm_num))
    (lt_of_lt_of_le (by norm_num) (mul_le_mul_of_nonneg_right hk (by positivity)))

/-- Appendix A slow-asymptotic note at `L = 10^25`:
`appKappaFour (10 ^ 25) 1 * 10 ^ 25 < 4 * Real.log (10 ^ 25)`. -/
theorem appKappaFour_mul_1e25_lt :
    appKappaFour (10 ^ 25) 1 * 10 ^ 25 < 4 * Real.log (10 ^ 25) := by
  have hk := (appKappaFour_bounds (m := 25) (q := 33) (r := 1) (by decide) (by decide) (c₃ := 1)
    (cr_lo := 46415888 / 10 ^ 8) (cr_hi := 46415889 / 10 ^ 8)
    (k_lo := 13 / 10 ^ 25) (k_hi := 14 / 10 ^ 25) zero_le_one (by norm_num)
    (by simpa using ten_rpow_neg_one_third_enclosure.1)
    (by simpa using ten_rpow_neg_one_third_enclosure.2) (by norm_num) (by norm_num)).2
  have hl := mul_le_mul_of_nonneg_left (log_ten_pow_enclosure 25).1 (by norm_num : (0 : ℝ) ≤ 4)
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hk (by positivity))
    (lt_of_lt_of_le (by norm_num) hl)

/-- Appendix A slow-asymptotic note at `L = 10^25`:
`4 < appCFour (10 ^ 25) 1 / Real.log (10 ^ 25) < 4.3`. -/
theorem appCFour_1e25_bounds :
    4 < appCFour (10 ^ 25) 1 / Real.log (10 ^ 25) ∧
      appCFour (10 ^ 25) 1 / Real.log (10 ^ 25) < 4.3 := by
  have hk := appKappaFour_bounds (m := 25) (q := 33) (r := 1) (by decide) (by decide) (c₃ := 1)
    (cr_lo := 46415888 / 10 ^ 8) (cr_hi := 46415889 / 10 ^ 8)
    (k_lo := 13 / 10 ^ 25) (k_hi := 14 / 10 ^ 25) zero_le_one (by norm_num)
    (by simpa using ten_rpow_neg_one_third_enclosure.1)
    (by simpa using ten_rpow_neg_one_third_enclosure.2) (by norm_num) (by norm_num)
  have hC := appCFour_BFour_of_kappa_bounds (m := 25) (by decide)
    (C_lo := 2459516 / 10 ^ 4) (C_hi := 2469517 / 10 ^ 4) (B_lo := 0) (B_hi := 1)
    (by norm_num) hk (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hl := log_ten_pow_enclosure 25
  have hl_pos : 0 < Real.log ((10 : ℝ) ^ 25) := lt_of_lt_of_le (by norm_num) hl.1
  exact ⟨(lt_div_iff₀ hl_pos).mpr (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hl.2 (by norm_num))
      (lt_of_lt_of_le (by norm_num) hC.1)),
    (div_lt_iff₀ hl_pos).mpr (lt_of_le_of_lt hC.2.1
      (lt_of_lt_of_le (by norm_num) (mul_le_mul_of_nonneg_left hl.1 (by norm_num))))⟩

/-- Appendix A slow-asymptotic note at `L = 10^30`:
`4 < appCFour (10 ^ 30) 1 / Real.log (10 ^ 30) < 4.1`. -/
theorem appCFour_1e30_bounds :
    4 < appCFour (10 ^ 30) 1 / Real.log (10 ^ 30) ∧
      appCFour (10 ^ 30) 1 / Real.log (10 ^ 30) < 4.1 := by
  have hk := appKappaFour_bounds (m := 30) (q := 40) (r := 0) (by decide) (by decide) (c₃ := 1)
    (cr_lo := 1) (cr_hi := 1) (k_lo := 58 / 10 ^ 32) (k_hi := 59 / 10 ^ 32)
    zero_le_one zero_le_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hC := appCFour_BFour_of_kappa_bounds (m := 30) (by decide)
    (C_lo := 2795833 / 10 ^ 4) (C_hi := 2795934 / 10 ^ 4) (B_lo := 0) (B_hi := 1)
    (by norm_num) hk (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hl := log_ten_pow_enclosure 30
  have hl_pos : 0 < Real.log ((10 : ℝ) ^ 30) := lt_of_lt_of_le (by norm_num) hl.1
  exact ⟨(lt_div_iff₀ hl_pos).mpr (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hl.2 (by norm_num))
      (lt_of_lt_of_le (by norm_num) hC.1)),
    (div_lt_iff₀ hl_pos).mpr (lt_of_le_of_lt hC.2.1
      (lt_of_lt_of_le (by norm_num) (mul_le_mul_of_nonneg_left hl.1 (by norm_num))))⟩

end NumericalEnclosures

/-! ### 2. Accompanying Appendix B Rational Checks -/

section AccompanyingComputations

private lemma matchingsFinset_complete_two_fin_three :
    matchingsFinset (complete 2 (Fin 3)) =
      insert ∅ ((complete 2 (Fin 3)).edges.image ({·})) := by
  ext M; simp only [mem_matchingsFinset_iff, Finset.mem_insert, Finset.mem_image]
  refine ⟨fun ⟨hME, hdisj⟩ ↦ ?_, fun h ↦ ?_⟩
  · by_cases hM : M = ∅
    · exact Or.inl hM
    · obtain ⟨e, heM⟩ := Finset.nonempty_iff_ne_empty.mpr hM
      refine Or.inr ⟨e, hME heM, (Finset.ext fun f ↦ ⟨fun hfM ↦ ?_, fun hf ↦ ?_⟩).symm⟩
      · refine Finset.mem_singleton.mpr (by_contra fun hne ↦ ?_)
        have hdisj_ef : Disjoint f e := hdisj hfM heM hne
        have hcard := Finset.card_union_of_disjoint hdisj_ef
        rw [(complete 2 (Fin 3)).edge_card f (hME hfM),
          (complete 2 (Fin 3)).edge_card e (hME heM)] at hcard
        have hle : #(f ∪ e) ≤ Fintype.card (Fin 3) := Finset.card_le_univ _
        rw [Fintype.card_fin] at hle; omega
      · rw [Finset.mem_singleton.mp hf]; exact heM
  · rcases h with rfl | ⟨e, he, rfl⟩
    · exact ⟨Finset.empty_subset _, by simp⟩
    · exact ⟨Finset.singleton_subset_iff.mpr he, by simp⟩

private lemma matchingCount_complete_two_fin_three :
    matchingCount (complete 2 (Fin 3)) = 4 := by
  rw [matchingCount_def, matchingsFinset_complete_two_fin_three,
    Finset.card_insert_of_notMem (by simp),
    Finset.card_image_of_injective _ (fun _ _ h ↦ Finset.singleton_injective h),
    card_edges_complete_two_fin_three]

private lemma vacancyProb_complete_two_fin_three (v : Fin 3) :
    vacancyProb (complete 2 (Fin 3)) v = 1 / 2 := by
  rw [vacancyProb_eq_card_div, matchingCount_complete_two_fin_three,
    Finset.filter_congr_decidable]
  have hfilt : (matchingsFinset (complete 2 (Fin 3))).filter (fun M ↦ ∀ e ∈ M, v ∉ e) =
      insert ∅ (((complete 2 (Fin 3)).edges.filter (v ∉ ·)).image ({·})) := by
    ext M; rw [Finset.mem_filter, matchingsFinset_complete_two_fin_three]
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter]
    refine ⟨?_, ?_⟩
    · rintro ⟨rfl | ⟨e, he, rfl⟩, hunc⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨e, ⟨he, hunc e (Finset.mem_singleton_self e)⟩, rfl⟩
    · rintro (rfl | ⟨e, ⟨he, hv⟩, rfl⟩)
      · exact ⟨Or.inl rfl, by simp⟩
      · exact ⟨Or.inr ⟨e, he, rfl⟩, fun f hf ↦ by rw [Finset.mem_singleton.mp hf]; exact hv⟩
  have hpart := Finset.card_filter_add_card_filter_not (s := (complete 2 (Fin 3)).edges) (v ∈ ·)
  have hinc : #((complete 2 (Fin 3)).edges.filter (v ∈ ·)) = 2 := by
    rw [← incEdges_def, ← degree_def]; exact degree_complete_two_fin_three v
  rw [show (matchingsFinset (complete 2 (Fin 3))).filter (fun M ↦ ∀ e ∈ M, v ∉ e) =
      insert ∅ (((complete 2 (Fin 3)).edges.filter (v ∉ ·)).image ({·})) from hfilt,
    Finset.card_insert_of_notMem (by simp),
    Finset.card_image_of_injective _ (fun _ _ h ↦ Finset.singleton_injective h)]
  have h1 : #((complete 2 (Fin 3)).edges.filter (v ∉ ·)) = 1 := by
    rw [hinc, card_edges_complete_two_fin_three] at hpart; omega
  rw [h1]; norm_num

private lemma avgVacancy_complete_two_fin_three :
    avgVacancy (complete 2 (Fin 3)) = 1 / 2 := by
  rw [avgVacancy_def]
  simp_rw [vacancyProb_complete_two_fin_three, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]; norm_num

/-- **Appendix B small-example check on `fanoHypergraph`**:
exact rational verification of the matching count (`8`), expected matching size (`7 / 8`),
average vacancy (`5 / 8`), vacancy identity, pointwise lower bound, and Shearer entropy bound. -/
theorem fanoHypergraph_computations_check :
    matchingCount fanoHypergraph = 8 ∧
      avgVacancy fanoHypergraph = 5 / 8 ∧
      ∫ M, (#M : ℝ) ∂matchingUniformMeasure fanoHypergraph = 7 / 8 ∧
      ∑ v : Fin 7, vacancyProb fanoHypergraph v = (7 : ℝ) - 3 * (7 / 8) ∧
      1 / ((3 : ℝ) + 1) ≤ avgVacancy fanoHypergraph ∧
      Real.log (matchingCount fanoHypergraph : ℝ) ≤
        (7 / 3 : ℝ) * (Real.binEntropy (avgVacancy fanoHypergraph) +
          (1 - avgVacancy fanoHypergraph) * Real.log 3) := by
  have hsum : ∑ v : Fin 7, vacancyProb fanoHypergraph v = (7 : ℝ) - 3 * (7 / 8) := by
    rw [sum_vacancyProb_eq_sub_mul_expected_card fanoHypergraph,
      expected_card_matching_fanoHypergraph, Fintype.card_fin]; norm_num
  have hpt : 1 / ((3 : ℝ) + 1) ≤ avgVacancy fanoHypergraph := by
    rw [avgVacancy_fanoHypergraph]; norm_num
  refine ⟨matchingCount_fanoHypergraph, avgVacancy_fanoHypergraph,
    expected_card_matching_fanoHypergraph, hsum, hpt, ?_⟩
  rw [matchingCount_fanoHypergraph, avgVacancy_fanoHypergraph]
  simpa using log_matchingCount_fanoHypergraph_le

/-- **Appendix B small-example check on `complete 2 (Fin 3)`**:
exact rational verification of the matching count (`4`), expected matching size (`3 / 4`),
average vacancy (`1 / 2`), vacancy identity, pointwise lower bound, and Shearer entropy bound. -/
theorem complete_two_fin_three_computations_check :
    matchingCount (complete 2 (Fin 3)) = 4 ∧
      avgVacancy (complete 2 (Fin 3)) = 1 / 2 ∧
      ∫ M, (#M : ℝ) ∂matchingUniformMeasure (complete 2 (Fin 3)) = 3 / 4 ∧
      ∑ v : Fin 3, vacancyProb (complete 2 (Fin 3)) v = (3 : ℝ) - 2 * (3 / 4) ∧
      1 / ((2 : ℝ) + 1) ≤ avgVacancy (complete 2 (Fin 3)) ∧
      Real.log (matchingCount (complete 2 (Fin 3)) : ℝ) ≤
        (3 / 2 : ℝ) * (Real.binEntropy (avgVacancy (complete 2 (Fin 3))) +
          (1 - avgVacancy (complete 2 (Fin 3))) * Real.log 2) := by
  have hexp : ∫ M, (#M : ℝ) ∂matchingUniformMeasure (complete 2 (Fin 3)) = 3 / 4 := by
    rw [expected_card_matching_eq (complete 2 (Fin 3)) (by decide) (by simp),
      avgVacancy_complete_two_fin_three, Fintype.card_fin]; norm_num
  have hsum : ∑ v : Fin 3, vacancyProb (complete 2 (Fin 3)) v = (3 : ℝ) - 2 * (3 / 4) := by
    rw [sum_vacancyProb_eq_sub_mul_expected_card (complete 2 (Fin 3)), hexp, Fintype.card_fin]
    norm_num
  have hpt : 1 / ((2 : ℝ) + 1) ≤ avgVacancy (complete 2 (Fin 3)) := by
    rw [avgVacancy_complete_two_fin_three]; norm_num
  have hsh := log_matchingCount_le_shearer (complete 2 (Fin 3)) (D := 2) (by decide) (by decide)
    fun v ↦ (degree_complete_two_fin_three v).le
  rw [Fintype.card_fin] at hsh
  exact ⟨matchingCount_complete_two_fin_three, avgVacancy_complete_two_fin_three,
    hexp, hsum, hpt, by simpa using hsh⟩

/-- **Appendix B deterministic trimming check on two instances**:
checks linearity preservation, the maximum-degree threshold bound, and the deterministic
deleted-edge inequality on `fanoHypergraph` (with a vertex-star configuration) and
`complete 2 (Fin 3)`. -/
theorem deterministic_trimming_two_instances_check :
    let ω₁ : ↥fanoHypergraph.edges → Bool := fun e ↦ decide ((0 : Fin 7) ∈ e.1)
    let ω₂ : ↥(complete 2 (Fin 3)).edges → Bool := fun _ ↦ true
    ((trimmedHypergraph fanoHypergraph 3 ω₁).IsLinear ∧
      ((trimmedHypergraph fanoHypergraph 3 ω₁).maxDegree : ℝ) ≤ trimDegThreshold 3 3 ∧
      (deletedEdgeCount fanoHypergraph 3 ω₁ : ℝ) ≤
        ∑ v : Fin 7, (sampledDegree fanoHypergraph v ω₁ : ℝ) *
          (if trimDegThreshold 3 3 < (sampledDegree fanoHypergraph v ω₁ : ℝ) then 1 else 0)) ∧
    ((trimmedHypergraph (complete 2 (Fin 3)) 2 ω₂).IsLinear ∧
      ((trimmedHypergraph (complete 2 (Fin 3)) 2 ω₂).maxDegree : ℝ) ≤ trimDegThreshold 2 2 ∧
      (deletedEdgeCount (complete 2 (Fin 3)) 2 ω₂ : ℝ) ≤
        ∑ v : Fin 3, (sampledDegree (complete 2 (Fin 3)) v ω₂ : ℝ) *
          (if trimDegThreshold 2 2 < (sampledDegree (complete 2 (Fin 3)) v ω₂ : ℝ)
            then 1 else 0)) := by
  intro ω₁ ω₂
  have hlin2 : (complete 2 (Fin 3)).IsLinear := isLinear_of_le_two (by decide) _
  exact ⟨⟨isLinear_trimmedHypergraph isLinear_fanoHypergraph 3 ω₁,
      maxDegree_trimmedHypergraph_le fanoHypergraph (by decide) ω₁,
      deletedEdgeCount_le_sum_bad fanoHypergraph 3 ω₁⟩,
    ⟨isLinear_trimmedHypergraph hlin2 2 ω₂,
      maxDegree_trimmedHypergraph_le (complete 2 (Fin 3)) (by decide) ω₂,
      deletedEdgeCount_le_sum_bad (complete 2 (Fin 3)) 2 ω₂⟩⟩

/-- **Appendix B finite-range size-bias and domination check**:
exact rational evaluation of `∫ k, k * 1{1 < k} ∂Bin(N, 1 / 3)` and the size-bias and
trial-domination inequalities across `d ≤ 3` at `D = 3`, `p = 1 / 3`, and `τ = 1`. -/
theorem binomial_sizeBias_domination_finite_range_check :
    let p : unitInterval := ⟨1 / 3, by norm_num, by norm_num⟩
    (∫ k : ℕ, (k : ℝ) * (if (1 : ℝ) < (k : ℝ) then 1 else 0) ∂Bin(1, p) = 0 ∧
      ∫ k : ℕ, (k : ℝ) * (if (1 : ℝ) < (k : ℝ) then 1 else 0) ∂Bin(2, p) = 2 / 9 ∧
      ∫ k : ℕ, (k : ℝ) * (if (1 : ℝ) < (k : ℝ) then 1 else 0) ∂Bin(3, p) = 5 / 9) ∧
    (∀ d : ℕ, d ≤ 3 →
      ∫ k : ℕ, (k : ℝ) * (if (1 : ℝ) < (k : ℝ) then 1 else 0) ∂Bin(d, p) ≤
        (d : ℝ) * (p : ℝ) * Bin(2, p).real {k : ℕ | (1 : ℝ) < 1 + (k : ℝ)}) := by
  intro p
  have h1 : ∫ k : ℕ, (k : ℝ) * (if (1 : ℝ) < (k : ℝ) then 1 else 0) ∂Bin(1, p) = 0 := by
    rw [integral_binomial, ← Nat.range_succ_eq_Iic, Finset.sum_range_succ, Finset.sum_range_one]
    norm_num [p]
  have h2 : ∫ k : ℕ, (k : ℝ) * (if (1 : ℝ) < (k : ℝ) then 1 else 0) ∂Bin(2, p) = 2 / 9 := by
    rw [integral_binomial, ← Nat.range_succ_eq_Iic, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    norm_num [p]
  have h3 : ∫ k : ℕ, (k : ℝ) * (if (1 : ℝ) < (k : ℝ) then 1 else 0) ∂Bin(3, p) = 5 / 9 := by
    rw [integral_binomial, ← Nat.range_succ_eq_Iic, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    norm_num [p]
  exact ⟨⟨h1, h2, h3⟩, fun d hd ↦
    ProbabilityTheory.integral_mul_indicator_gt_binomial_le_of_le hd (by decide) p 1⟩

end AccompanyingComputations

end Papers.arxiv_2609_26133
