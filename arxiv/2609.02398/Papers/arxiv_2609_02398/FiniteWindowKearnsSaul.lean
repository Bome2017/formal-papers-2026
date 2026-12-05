module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
El Mahdi Khribch and Badr-Eddine Chérief-Abdellatif,
"Convex Order Comparisons for Sub-Gamma Random Variables",
arXiv:2609.02398 (2026-09-02), https://arxiv.org/abs/2609.02398v1.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors or copyright holders is implied.
See README.md. -/

public import PaperLib.Probability.Concentration.KearnsSaul
public import Papers.arxiv_2609_02398.Defs

import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Monotone

/-!
# Finite-Window Kearns–Saul Inequality and Maximal Two-Point Spread

This module formalizes the finite-window Kearns–Saul analysis and the two-point maximal spread
characterization for `arXiv:2609.02398v1`:

1. **Sign asymmetry and positive-window reduction (`lem:sign`, `eqn:feas-psi`)**:
   `mgf_id_twoPointLaw_neg_le`, `mgf_id_twoPointLaw_neg_lt`, `mgf_id_twoPointLaw_neg_eq_iff`,
   `inSubExpClass_twoPointLaw_iff_Ioc`, and `inSubExpClass_twoPointLaw_iff_kearnsSaulRatio`.
2. **Two-point spread bounds (`lem:nu`)**:
   `spread_le_two_mul_of_inSubExpClass_half` and `spread_le_of_inSubExpClass`.
3. **Finite-window Kearns–Saul inequality (`prop:ks`, `eqn:kswindow`, `eqn:ksA`)**:
   `finiteWindowKearnsSaulConst`, `tendsto_kearnsSaulConst_nhds_half`,
   `mgf_sub_bernoulliMeasure_le_finiteWindowKearnsSaul`,
   `finiteWindowKearnsSaulConst_le_of_forall_mgf_le`, and exact equality characterization
   `mgf_sub_bernoulliMeasure_eq_finiteWindowKearnsSaul_iff`.
4. **Maximal spread monotonicity and attainment (`lem:mono-nu`, `eqn:numax`)**:
   `strictMonoOn_mgf_id_twoPointLaw_spread`, `subExpMaxSpread`, `two_le_subExpMaxSpread`,
   `subExpMaxSpread_bddAbove`, `inSubExpClass_twoPointLaw_subExpMaxSpread`,
   `inSubExpClass_twoPointLaw_iff_le_subExpMaxSpread`, `subExpMaxSpread_one_sub`, and
   `monotoneOn_subExpMaxSpread_right`.
5. **Closed-form maximal spread and threshold weight (`cor:numax`, `eqn:ksnumax`, `eqn:ksroot`)**:
   `ksThresholdFreq`, `subExpEndpointRoot`, `subExpMaxSpread_half`,
   `subExpMaxSpread_eq_branch_one`, `subExpMaxSpread_eq_branch_two`, saturation characterizations
   `mgf_id_twoPointLaw_subExpMaxSpread_eq_iff*`, and `subExpThresholdWeight`.

## Main declarations

* `mgf_id_twoPointLaw_neg_le`, `mgf_id_twoPointLaw_neg_lt`, `mgf_id_twoPointLaw_neg_eq_iff`,
  `inSubExpClass_twoPointLaw_iff_Ioc`, `inSubExpClass_twoPointLaw_iff_kearnsSaulRatio`
* `spread_le_two_mul_of_inSubExpClass_half`, `spread_le_of_inSubExpClass`
* `finiteWindowKearnsSaulConst`, `tendsto_kearnsSaulConst_nhds_half`,
  `mgf_sub_bernoulliMeasure_le_finiteWindowKearnsSaul`,
  `finiteWindowKearnsSaulConst_le_of_forall_mgf_le`,
  `mgf_sub_bernoulliMeasure_eq_finiteWindowKearnsSaul_iff`
* `strictMonoOn_mgf_id_twoPointLaw_spread`, `subExpMaxSpread`, `two_le_subExpMaxSpread`,
  `subExpMaxSpread_bddAbove`, `inSubExpClass_twoPointLaw_subExpMaxSpread`,
  `inSubExpClass_twoPointLaw_iff_le_subExpMaxSpread`, `subExpMaxSpread_one_sub`,
  `monotoneOn_subExpMaxSpread_right`
* `ksThresholdFreq`, `subExpEndpointRoot`, `subExpMaxSpread_half`,
  `subExpMaxSpread_eq_branch_one`, `subExpMaxSpread_eq_branch_two`,
  `mgf_id_twoPointLaw_subExpMaxSpread_eq_iff`, `subExpThresholdWeight`

## Source correspondence

Read against `sections/results_se.tex` and
`sections/app_se.tex` (`arXiv:2609.02398v1`):

* `\label{lem:sign}`, `\label{eqn:feas-psi}`: `mgf_id_twoPointLaw_neg_le`,
  `mgf_id_twoPointLaw_neg_lt`, `mgf_id_twoPointLaw_neg_eq_iff`,
  `inSubExpClass_twoPointLaw_iff_Ioc`, `inSubExpClass_twoPointLaw_iff_kearnsSaulRatio`.
* `\label{lem:nu}`: `spread_le_two_mul_of_inSubExpClass_half`, `spread_le_of_inSubExpClass`.
* `\label{prop:ks}`, `\label{eqn:ksA}`: `finiteWindowKearnsSaulConst`,
  `tendsto_kearnsSaulConst_nhds_half`, `mgf_sub_bernoulliMeasure_le_finiteWindowKearnsSaul`,
  `finiteWindowKearnsSaulConst_le_of_forall_mgf_le`,
  `mgf_sub_bernoulliMeasure_eq_finiteWindowKearnsSaul_iff`.
* `\label{lem:mono-nu}`, `\label{eqn:numax}`: `strictMonoOn_mgf_id_twoPointLaw_spread`,
  `subExpMaxSpread`, `two_le_subExpMaxSpread`, `subExpMaxSpread_bddAbove`,
  `inSubExpClass_twoPointLaw_subExpMaxSpread`, `inSubExpClass_twoPointLaw_iff_le_subExpMaxSpread`,
  `subExpMaxSpread_one_sub`, `monotoneOn_subExpMaxSpread_right`.
* `\label{cor:numax}`, `\label{eqn:ksroot}`: `ksThresholdFreq`,
  `subExpEndpointRoot`, `subExpMaxSpread_half`, `subExpMaxSpread_eq_branch_one`,
  `subExpMaxSpread_eq_branch_two`, `mgf_id_twoPointLaw_subExpMaxSpread_eq_iff`,
  `subExpThresholdWeight`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2609_02398

/-! ### 1. Binding sign and positive-window reduction (`lem:sign`, `eqn:feas-psi`) -/

section BindingSign

private lemma mem_Icc_of_Ioc_half {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    p ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨hp.1.le, by linarith [hp.2]⟩

private lemma kearnsSaulRatio_le_kearnsSaulConst_of_pos {p : ℝ}
    (hp : p ∈ Set.Ioc (0 : ℝ) (1 / 2)) {s : ℝ} (hs : 0 < s) :
    kearnsSaulRatio p s ≤ kearnsSaulConst p := by
  have hcgf := bernoulliCenteredCgf_le_kearnsSaul ⟨hp.1, by linarith [hp.2]⟩ s
  rw [kearnsSaulRatio_apply, div_le_iff₀ (sq_pos_of_pos hs)]
  exact hcgf

/-- Sign asymmetry (`lem:sign`): for `p ∈ (0, 1 / 2]`, `ν > 0`, and `l ≥ 0`,
`M_{Y_{p, ν}}(-l) ≤ M_{Y_{p, ν}}(l)`. -/
theorem mgf_id_twoPointLaw_neg_le {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) (1 / 2)) {ν : ℝ}
    (hν : 0 < ν) {l : ℝ} (hl : 0 ≤ l) :
    mgf id (twoPointLaw p ν) (-l) ≤ mgf id (twoPointLaw p ν) l := by
  have hpIcc : p ∈ Set.Icc (0 : ℝ) 1 := mem_Icc_of_Ioc_half hp
  let q : unitInterval := ⟨p, hpIcc⟩
  rw [mgf_id_twoPointLaw_eq_bernoulliCenteredCgf hpIcc ν (-l),
    mgf_id_twoPointLaw_eq_bernoulliCenteredCgf hpIcc ν l, neg_mul,
    ← mgf_sub_bernoulliMeasure q (-(l * ν)), ← mgf_sub_bernoulliMeasure q (l * ν)]
  exact bernoulli_neg_mgf_le_pos hp.1 hp.2 (mul_nonneg hl hν.le)

/-- Strict sign asymmetry (`lem:sign`): for `p ∈ (0, 1 / 2)`, `ν > 0`, and `l > 0`,
`M_{Y_{p, ν}}(-l) < M_{Y_{p, ν}}(l)`. -/
theorem mgf_id_twoPointLaw_neg_lt {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) (1 / 2)) {ν : ℝ}
    (hν : 0 < ν) {l : ℝ} (hl : 0 < l) :
    mgf id (twoPointLaw p ν) (-l) < mgf id (twoPointLaw p ν) l := by
  have hpIcc : p ∈ Set.Icc (0 : ℝ) 1 := mem_Icc_of_Ioc_half ⟨hp.1, hp.2.le⟩
  let q : unitInterval := ⟨p, hpIcc⟩
  rw [mgf_id_twoPointLaw_eq_bernoulliCenteredCgf hpIcc ν (-l),
    mgf_id_twoPointLaw_eq_bernoulliCenteredCgf hpIcc ν l, neg_mul,
    ← mgf_sub_bernoulliMeasure q (-(l * ν)), ← mgf_sub_bernoulliMeasure q (l * ν)]
  exact bernoulli_neg_mgf_lt_pos hp.1 hp.2 (mul_pos hl hν)

/-- Equality characterization in `mgf_id_twoPointLaw_neg_le` (`lem:sign`): for `p ∈ (0, 1 / 2]`,
`ν > 0`, and `l > 0`, `M_{Y_{p, ν}}(-l) = M_{Y_{p, ν}}(l) ↔ p = 1 / 2`. -/
theorem mgf_id_twoPointLaw_neg_eq_iff {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) (1 / 2)) {ν : ℝ}
    (hν : 0 < ν) {l : ℝ} (hl : 0 < l) :
    mgf id (twoPointLaw p ν) (-l) = mgf id (twoPointLaw p ν) l ↔ p = 1 / 2 := by
  have hpIcc : p ∈ Set.Icc (0 : ℝ) 1 := mem_Icc_of_Ioc_half hp
  let q : unitInterval := ⟨p, hpIcc⟩
  rw [mgf_id_twoPointLaw_eq_bernoulliCenteredCgf hpIcc ν (-l),
    mgf_id_twoPointLaw_eq_bernoulliCenteredCgf hpIcc ν l, neg_mul,
    ← mgf_sub_bernoulliMeasure q (-(l * ν)), ← mgf_sub_bernoulliMeasure q (l * ν)]
  exact bernoulli_neg_mgf_eq_pos_iff hp.1 hp.2 (mul_pos hl hν)

/-- Positive-window reduction (`lem:sign`): for `p ∈ (0, 1 / 2]`, `ν > 0`, and `a > 0`,
`twoPointLaw p ν ∈ SE(1, a)` iff the MGF bound holds on `(0, a⁻¹]`. -/
theorem inSubExpClass_twoPointLaw_iff_Ioc {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) (1 / 2)) {ν a : ℝ}
    (hν : 0 < ν) (ha : 0 < a) :
    InSubExpClass id 1 a (twoPointLaw p ν) ↔
      ∀ l ∈ Set.Ioc 0 a⁻¹, mgf id (twoPointLaw p ν) l ≤ Real.exp (l ^ 2 / 2) := by
  have hpIcc : p ∈ Set.Icc (0 : ℝ) 1 := mem_Icc_of_Ioc_half hp
  rw [inSubExpClass_iff]
  refine ⟨fun ⟨_, _, _, hmgf⟩ l hl ↦ ?_, fun hIoc ↦ ?_⟩
  · simpa only [one_mul] using hmgf l (by rw [abs_of_pos hl.1]; exact hl.2)
  · refine ⟨zero_le_one, ha, fun l _ ↦ integrable_twoPointLaw p ν _, fun l hl ↦ ?_⟩
    rw [one_mul]
    rcases lt_trichotomy l 0 with hl_neg | rfl | hl_pos
    · have hl_pos' : 0 < -l := neg_pos.mpr hl_neg
      have hl_mem : -l ∈ Set.Ioc 0 a⁻¹ := ⟨hl_pos', by rwa [← abs_of_neg hl_neg]⟩
      calc mgf id (twoPointLaw p ν) l
          = mgf id (twoPointLaw p ν) (-(-l)) := by rw [neg_neg]
        _ ≤ mgf id (twoPointLaw p ν) (-l) := mgf_id_twoPointLaw_neg_le hp hν hl_pos'.le
        _ ≤ Real.exp ((-l) ^ 2 / 2) := hIoc (-l) hl_mem
        _ = Real.exp (l ^ 2 / 2) := by rw [neg_sq]
    · simp [mgf_id_twoPointLaw_eq_bernoulliCenteredCgf hpIcc]
    · exact hIoc l ⟨hl_pos, by rwa [← abs_of_pos hl_pos]⟩

/-- Sub-Gaussian ratio criterion (`eqn:feas-psi`): for `p ∈ (0, 1 / 2]`, `ν > 0`, and `a > 0`,
`twoPointLaw p ν ∈ SE(1, a)` iff `kearnsSaulRatio p s ≤ 1 / (2 * ν ^ 2)` for `s ∈ (0, ν / a]`. -/
theorem inSubExpClass_twoPointLaw_iff_kearnsSaulRatio {p : ℝ}
    (hp : p ∈ Set.Ioc (0 : ℝ) (1 / 2)) {ν a : ℝ} (hν : 0 < ν) (ha : 0 < a) :
    InSubExpClass id 1 a (twoPointLaw p ν) ↔
      ∀ s ∈ Set.Ioc 0 (ν / a), kearnsSaulRatio p s ≤ 1 / (2 * ν ^ 2) := by
  have hpIcc : p ∈ Set.Icc (0 : ℝ) 1 := mem_Icc_of_Ioc_half hp
  rw [inSubExpClass_twoPointLaw_iff_Ioc hp hν ha]
  refine ⟨fun hIoc s hs ↦ ?_, fun hrat l hl ↦ ?_⟩
  · have hl_mem : s / ν ∈ Set.Ioc 0 a⁻¹ := by
      refine ⟨div_pos hs.1 hν, ?_⟩
      rw [div_le_iff₀ hν, inv_mul_eq_div]
      exact hs.2
    have hle := hIoc (s / ν) hl_mem
    rw [mgf_id_twoPointLaw_eq_bernoulliCenteredCgf hpIcc ν (s / ν), div_mul_cancel₀ s hν.ne',
      Real.exp_le_exp] at hle
    rw [kearnsSaulRatio_apply, div_le_iff₀ (sq_pos_of_pos hs.1)]
    calc bernoulliCenteredCgf p s
        ≤ (s / ν) ^ 2 / 2 := hle
      _ = (1 / (2 * ν ^ 2)) * s ^ 2 := by ring
  · have hs_mem : l * ν ∈ Set.Ioc 0 (ν / a) := by
      refine ⟨mul_pos hl.1 hν, ?_⟩
      calc l * ν ≤ a⁻¹ * ν := mul_le_mul_of_nonneg_right hl.2 hν.le
        _ = ν / a := by rw [inv_mul_eq_div]
    have hle := hrat (l * ν) hs_mem
    rw [kearnsSaulRatio_apply, div_le_iff₀ (sq_pos_of_pos hs_mem.1)] at hle
    rw [mgf_id_twoPointLaw_eq_bernoulliCenteredCgf hpIcc ν l, Real.exp_le_exp]
    calc bernoulliCenteredCgf p (l * ν)
        ≤ (1 / (2 * ν ^ 2)) * (l * ν) ^ 2 := hle
      _ = l ^ 2 / 2 := by field_simp [hν.ne']

end BindingSign

/-! ### 2. Spread bounds for two-point sub-exponential laws (`lem:nu`) -/

section SpreadBounds

/-- Spread bound at `p = 1 / 2` (`lem:nu`): if `twoPointLaw (1 / 2) ν ∈ SE(σ ^ 2, α)` with
`ν > 0` and `σ > 0`, then `ν ≤ 2 * σ`. -/
theorem spread_le_two_mul_of_inSubExpClass_half {ν σ α : ℝ} (hν : 0 < ν) (hσ : 0 < σ)
    (h : InSubExpClass id (σ ^ 2) α (twoPointLaw (1 / 2) ν)) :
    ν ≤ 2 * σ := by
  have hpIcc : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have hlim : Tendsto (kearnsSaulRatio (1 / 2)) (𝓝[>] 0) (𝓝 (1 / 8)) := by
    have h0 := tendsto_kearnsSaulRatio_nhdsGT_zero (p := (1 / 2 : ℝ)) (by norm_num)
    rwa [show (1 / 2 : ℝ) * (1 - 1 / 2) / 2 = 1 / 8 by norm_num] at h0
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), kearnsSaulRatio (1 / 2) s ≤ σ ^ 2 / (2 * ν ^ 2) := by
    filter_upwards [Ioo_mem_nhdsGT (div_pos hν h.α_pos)] with s hs
    have hl_abs : |s / ν| ≤ α⁻¹ := by
      rw [abs_of_pos (div_pos hs.1 hν), div_le_iff₀ hν, inv_mul_eq_div]
      exact hs.2.le
    have hmgf := h.mgf_le hl_abs
    rw [mgf_id_twoPointLaw_eq_bernoulliCenteredCgf hpIcc ν (s / ν), div_mul_cancel₀ s hν.ne',
      Real.exp_le_exp] at hmgf
    rw [kearnsSaulRatio_apply, div_le_iff₀ (sq_pos_of_pos hs.1)]
    calc bernoulliCenteredCgf (1 / 2) s
        ≤ σ ^ 2 * (s / ν) ^ 2 / 2 := hmgf
      _ = (σ ^ 2 / (2 * ν ^ 2)) * s ^ 2 := by ring
  have hle : (1 / 8 : ℝ) ≤ σ ^ 2 / (2 * ν ^ 2) := le_of_tendsto hlim hev
  have hsq : ν ^ 2 ≤ (2 * σ) ^ 2 := by
    rw [le_div_iff₀ (by positivity)] at hle
    linarith
  nlinarith [sq_nonneg (ν - 2 * σ)]

/-- Spread bound for `p ≠ 1 / 2` (`lem:nu`): if `p ∈ (0, 1)`, `p ≠ 1 / 2`, `ν > 0`, `σ > 0`,
and `twoPointLaw p ν ∈ SE(σ ^ 2, α)`, then
`ν ≤ max (σ * √(2 * bernoulliLogOdds p / (1 - 2 * p))) (2 * α * |bernoulliLogOdds p|)`. -/
theorem spread_le_of_inSubExpClass {p ν σ α : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hp_ne : p ≠ 1 / 2) (hν : 0 < ν) (hσ : 0 < σ)
    (h : InSubExpClass id (σ ^ 2) α (twoPointLaw p ν)) :
    ν ≤ max (σ * Real.sqrt (2 * bernoulliLogOdds p / (1 - 2 * p)))
      (2 * α * |bernoulliLogOdds p|) := by
  have hpIcc : p ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hp
  let lStar : ℝ := 2 * bernoulliLogOdds p / ν
  rcases le_or_gt |lStar| α⁻¹ with hl_in | hl_out
  · refine le_max_of_le_left ?_
    have hmgf := h.mgf_le hl_in
    rw [mgf_id_twoPointLaw_eq_bernoulliCenteredCgf hpIcc ν lStar] at hmgf
    have harg : lStar * ν = 2 * bernoulliLogOdds p := div_mul_cancel₀ _ hν.ne'
    rw [harg, bernoulliCenteredCgf_two_mul_bernoulliLogOdds hp, Real.exp_le_exp] at hmgf
    have hprod_pos : 0 < (1 - 2 * p) * bernoulliLogOdds p := by
      rcases lt_or_gt_of_ne hp_ne with hp_lt | hp_gt
      · exact mul_pos (by linarith) (bernoulliLogOdds_pos ⟨hp.1, hp_lt⟩)
      · have hβ_neg : bernoulliLogOdds p < 0 := by
          have h1p : 1 - p ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨sub_pos.mpr hp.2, by linarith⟩
          have hpos := bernoulliLogOdds_pos h1p
          rw [← neg_neg (bernoulliLogOdds p), ← bernoulliLogOdds_one_sub]
          exact neg_lt_zero.mpr hpos
        exact mul_pos_of_neg_of_neg (by linarith) hβ_neg
    have h12p_ne : 1 - 2 * p ≠ 0 := sub_ne_zero.mpr fun h ↦ hp_ne (by linarith)
    have hsq : ν ^ 2 ≤ σ ^ 2 * (2 * bernoulliLogOdds p / (1 - 2 * p)) := by
      have hre : (1 - 2 * p) * bernoulliLogOdds p ≤
          2 * σ ^ 2 * (bernoulliLogOdds p) ^ 2 / ν ^ 2 := by
        calc (1 - 2 * p) * bernoulliLogOdds p
            ≤ σ ^ 2 * lStar ^ 2 / 2 := hmgf
          _ = 2 * σ ^ 2 * (bernoulliLogOdds p) ^ 2 / ν ^ 2 := by dsimp [lStar]; ring
      have hmul : ν ^ 2 * ((1 - 2 * p) * bernoulliLogOdds p) ≤
          2 * σ ^ 2 * (bernoulliLogOdds p) ^ 2 := by
        rwa [le_div_iff₀ (sq_pos_of_pos hν), mul_comm] at hre
      have hdiv : ν ^ 2 ≤ 2 * σ ^ 2 * (bernoulliLogOdds p) ^ 2 /
          ((1 - 2 * p) * bernoulliLogOdds p) :=
        (le_div_iff₀ hprod_pos).mpr hmul
      have hβ_ne : bernoulliLogOdds p ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hprod_pos
        exact lt_irrefl 0 hprod_pos
      refine hdiv.trans_eq ?_
      field_simp [h12p_ne, hβ_ne]
    calc ν = Real.sqrt (ν ^ 2) := (Real.sqrt_sq hν.le).symm
      _ ≤ Real.sqrt (σ ^ 2 * (2 * bernoulliLogOdds p / (1 - 2 * p))) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt (σ ^ 2) * Real.sqrt (2 * bernoulliLogOdds p / (1 - 2 * p)) :=
          Real.sqrt_mul (sq_nonneg σ) _
      _ = σ * Real.sqrt (2 * bernoulliLogOdds p / (1 - 2 * p)) := by rw [Real.sqrt_sq hσ.le]
  · refine le_max_of_le_right ?_
    have hl_abs : |lStar| = 2 * |bernoulliLogOdds p| / ν := by
      dsimp [lStar]
      rw [abs_div, abs_mul, abs_of_pos two_pos, abs_of_pos hν]
    rw [hl_abs, lt_div_iff₀ hν] at hl_out
    have hmul := mul_lt_mul_of_pos_left hl_out h.α_pos
    rw [← mul_assoc, mul_inv_cancel₀ h.α_pos.ne', one_mul] at hmul
    linarith

end SpreadBounds

/-! ### 3. Finite-window Kearns–Saul inequality (`prop:ks`, `eqn:kswindow`, `eqn:ksA`) -/

section FiniteWindowKearnsSaul

/-- Optimal finite-window Kearns–Saul sub-Gaussian constant `A_p(a)` (`eqn:ksA`). -/
noncomputable def finiteWindowKearnsSaulConst (p a : ℝ) : ℝ :=
  if p = 1 / 2 then 1 / 8
  else if 2 * bernoulliLogOdds p ≤ a⁻¹ then kearnsSaulConst p
  else a ^ 2 * bernoulliCenteredCgf p a⁻¹

/-- Function-level definitional unfolding of `finiteWindowKearnsSaulConst`. -/
theorem finiteWindowKearnsSaulConst_def :
    finiteWindowKearnsSaulConst = fun p a ↦
      if p = 1 / 2 then 1 / 8
      else if 2 * bernoulliLogOdds p ≤ a⁻¹ then kearnsSaulConst p
      else a ^ 2 * bernoulliCenteredCgf p a⁻¹ := by rfl

/-- Pointwise evaluation formula for `finiteWindowKearnsSaulConst`. -/
theorem finiteWindowKearnsSaulConst_apply (p a : ℝ) :
    finiteWindowKearnsSaulConst p a =
      if p = 1 / 2 then 1 / 8
      else if 2 * bernoulliLogOdds p ≤ a⁻¹ then kearnsSaulConst p
      else a ^ 2 * bernoulliCenteredCgf p a⁻¹ := by rfl

/-- At `p = 1 / 2`, `finiteWindowKearnsSaulConst (1 / 2) a = 1 / 8`. -/
@[grind =]
theorem finiteWindowKearnsSaulConst_half (a : ℝ) :
    finiteWindowKearnsSaulConst (1 / 2) a = 1 / 8 := by
  simp [finiteWindowKearnsSaulConst_apply]

/-- First branch of `finiteWindowKearnsSaulConst` (`eqn:ksA`): when `p ≠ 1 / 2` and
`2 * bernoulliLogOdds p ≤ a⁻¹`, `finiteWindowKearnsSaulConst p a = kearnsSaulConst p`. -/
theorem finiteWindowKearnsSaulConst_branch_one {p a : ℝ} (hp : p ≠ 1 / 2)
    (h : 2 * bernoulliLogOdds p ≤ a⁻¹) :
    finiteWindowKearnsSaulConst p a = kearnsSaulConst p := by
  rw [finiteWindowKearnsSaulConst_apply, ite_eq_right_iff.mpr fun hn ↦ absurd hn hp,
    ite_eq_left_iff.mpr fun hn ↦ absurd h hn]

/-- Second branch of `finiteWindowKearnsSaulConst` (`eqn:ksA`): when `p ≠ 1 / 2` and
`a⁻¹ < 2 * bernoulliLogOdds p`,
`finiteWindowKearnsSaulConst p a = a ^ 2 * bernoulliCenteredCgf p a⁻¹`. -/
theorem finiteWindowKearnsSaulConst_branch_two {p a : ℝ} (hp : p ≠ 1 / 2)
    (h : a⁻¹ < 2 * bernoulliLogOdds p) :
    finiteWindowKearnsSaulConst p a = a ^ 2 * bernoulliCenteredCgf p a⁻¹ := by
  rw [finiteWindowKearnsSaulConst_apply, ite_eq_right_iff.mpr fun hn ↦ absurd hn hp,
    ite_eq_right_iff.mpr fun hn ↦ absurd hn (not_le.mpr h)]

/-- Explicit log-MGF form on the second branch of `finiteWindowKearnsSaulConst` (`eqn:ksA`):
`a ^ 2 * Real.log (p * Real.exp ((1 - p) / a) + (1 - p) * Real.exp (-p / a))`. -/
theorem finiteWindowKearnsSaulConst_branch_two_eq_log {p a : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hp_ne : p ≠ 1 / 2) (h : a⁻¹ < 2 * bernoulliLogOdds p) :
    finiteWindowKearnsSaulConst p a =
      a ^ 2 * Real.log (p * Real.exp ((1 - p) / a) + (1 - p) * Real.exp (-p / a)) := by
  rw [finiteWindowKearnsSaulConst_branch_two hp_ne h, bernoulliCenteredCgf_apply]
  have hden_pos : 0 < 1 - p + p * Real.exp a⁻¹ := by
    rcases hp.1.eq_or_lt with rfl | hp0
    · norm_num
    · linarith [sub_nonneg.mpr hp.2, mul_pos hp0 (Real.exp_pos a⁻¹)]
  have hfac : p * Real.exp ((1 - p) / a) + (1 - p) * Real.exp (-p / a) =
      Real.exp (-p / a) * (1 - p + p * Real.exp a⁻¹) := by
    have hexp : Real.exp (-p / a) * Real.exp a⁻¹ = Real.exp ((1 - p) / a) := by
      rw [← Real.exp_add]; congr 1; ring
    calc p * Real.exp ((1 - p) / a) + (1 - p) * Real.exp (-p / a)
        = p * (Real.exp (-p / a) * Real.exp a⁻¹) + (1 - p) * Real.exp (-p / a) := by rw [hexp]
      _ = Real.exp (-p / a) * (1 - p + p * Real.exp a⁻¹) := by ring
  rw [hfac, Real.log_mul (Real.exp_pos _).ne' hden_pos.ne', Real.log_exp]
  congr 1

/-- Limit convention at `p = 1 / 2` (`eqn:lhopital`, `prop:ks`):
`kearnsSaulConst p → 1 / 8` as `p → 1 / 2`. -/
theorem tendsto_kearnsSaulConst_nhds_half :
    Tendsto kearnsSaulConst (𝓝 (1 / 2)) (𝓝 (1 / 8)) := by
  let f : ℝ → ℝ := fun p ↦ 1 - 2 * p
  let g' : ℝ → ℝ := fun p ↦ -(1 - p)⁻¹ - p⁻¹
  have hIoo : Set.Ioo (0 : ℝ) 1 ∈ 𝓝 (1 / 2 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
  have hmem : ∀ᶠ p in 𝓝[≠] (1 / 2 : ℝ), p ∈ Set.Ioo (0 : ℝ) 1 := nhdsWithin_le_nhds hIoo
  have hff' : ∀ᶠ p in 𝓝[≠] (1 / 2 : ℝ), HasDerivAt f (-2) p :=
    Eventually.of_forall fun p ↦ by
      simpa [f] using ((hasDerivAt_id p).const_mul 2).const_sub 1
  have hgg' : ∀ᶠ p in 𝓝[≠] (1 / 2 : ℝ), HasDerivAt bernoulliLogOdds (g' p) p := by
    filter_upwards [hmem] with p hp
    have heq : bernoulliLogOdds =ᶠ[𝓝 p] fun x ↦ Real.log (1 - x) - Real.log x := by
      filter_upwards [Ioo_mem_nhds hp.1 hp.2] with x hx
      rw [bernoulliLogOdds_apply, Real.log_div (sub_pos.mpr hx.2).ne' hx.1.ne']
    have hd1 : HasDerivAt (fun x ↦ Real.log (1 - x)) (-(1 - p)⁻¹) p := by
      have hd := ((hasDerivAt_id p).const_sub 1).log (sub_pos.mpr hp.2).ne'
      exact hd.congr_deriv (by simp; ring)
    have hd2 : HasDerivAt Real.log p⁻¹ p := Real.hasDerivAt_log hp.1.ne'
    have hdsub : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x) - Real.log x) (-(1 - p)⁻¹ - p⁻¹) p :=
      hd1.sub hd2
    exact hdsub.congr_of_eventuallyEq heq
  have hg' : ∀ᶠ p in 𝓝[≠] (1 / 2 : ℝ), g' p ≠ 0 := by
    filter_upwards [hmem] with p hp
    have h1 : 0 < (1 - p)⁻¹ := inv_pos.mpr (sub_pos.mpr hp.2)
    have h2 : 0 < p⁻¹ := inv_pos.mpr hp.1
    dsimp [g']; linarith
  have hfa : Tendsto f (𝓝[≠] (1 / 2 : ℝ)) (𝓝 0) := by
    have hc : ContinuousAt f (1 / 2) := by dsimp [f]; fun_prop
    have h0 : Tendsto f (𝓝 (1 / 2)) (𝓝 0) := by simpa [f] using hc.tendsto
    exact h0.mono_left nhdsWithin_le_nhds
  have hga : Tendsto bernoulliLogOdds (𝓝[≠] (1 / 2 : ℝ)) (𝓝 0) := by
    have hc : ContinuousAt bernoulliLogOdds (1 / 2) := by
      rw [bernoulliLogOdds_def]
      exact ContinuousAt.log (ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num))
        (by norm_num)
    have h0 : Tendsto bernoulliLogOdds (𝓝 (1 / 2)) (𝓝 0) := by
      have ht := hc.tendsto
      rw [bernoulliLogOdds_half] at ht
      exact ht
    exact h0.mono_left nhdsWithin_le_nhds
  have hdiv : Tendsto (fun p : ℝ ↦ (-2 : ℝ) / g' p) (𝓝[≠] (1 / 2 : ℝ)) (𝓝 (1 / 2)) := by
    have hne : g' (1 / 2) ≠ 0 := by dsimp [g']; norm_num
    have hc : ContinuousAt (fun p : ℝ ↦ (-2 : ℝ) / g' p) (1 / 2) := by
      refine ContinuousAt.div continuousAt_const ?_ hne
      dsimp [g']
      exact (ContinuousAt.inv₀ (by fun_prop) (by norm_num)).neg.sub
        (ContinuousAt.inv₀ (by fun_prop) (by norm_num))
    have h0 : Tendsto (fun p : ℝ ↦ (-2 : ℝ) / g' p) (𝓝 (1 / 2)) (𝓝 (1 / 2)) := by
      have ht := hc.tendsto
      rw [show (-2 : ℝ) / g' (1 / 2) = 1 / 2 by dsimp [g']; norm_num] at ht
      exact ht
    exact h0.mono_left nhdsWithin_le_nhds
  have hlhop : Tendsto (fun p ↦ f p / bernoulliLogOdds p) (𝓝[≠] (1 / 2 : ℝ)) (𝓝 (1 / 2)) :=
    HasDerivAt.lhopital_zero_nhdsNE hff' hgg' hg' hfa hga hdiv
  have hne_lim : Tendsto kearnsSaulConst (𝓝[≠] (1 / 2 : ℝ)) (𝓝 (1 / 8)) := by
    have hmul := (tendsto_const_nhds (x := (1 / 4 : ℝ))).mul hlhop
    rw [show (1 / 4 : ℝ) * (1 / 2) = 1 / 8 by norm_num] at hmul
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with p hp
    dsimp [f]
    rw [kearnsSaulConst_of_ne hp]
    ring
  rw [tendsto_def] at hne_lim ⊢
  intro s hs
  obtain ⟨U, hU_nhds, hU_sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (hne_lim s hs)
  refine mem_of_superset hU_nhds fun p hpU ↦ ?_
  by_cases hp : p = 1 / 2
  · rw [Set.mem_preimage, hp, kearnsSaulConst_half]; exact mem_of_mem_nhds hs
  · exact hU_sub ⟨hpU, hp⟩

/-- Finite-window Kearns–Saul inequality (`prop:ks`, `eqn:kswindow`): for `p : unitInterval`
with `0 < (p : ℝ) ≤ 1 / 2`, `a > 0`, and `|l| ≤ a⁻¹`,
`mgf (fun x ↦ x - (p : ℝ)) (bernoulliMeasure (1 : ℝ) 0 p) l ≤
Real.exp (finiteWindowKearnsSaulConst p a * l ^ 2)`. -/
theorem mgf_sub_bernoulliMeasure_le_finiteWindowKearnsSaul {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) ≤ 1 / 2) {a : ℝ} (ha : 0 < a) {l : ℝ} (hl : |l| ≤ a⁻¹) :
    mgf (fun x ↦ x - (p : ℝ)) (bernoulliMeasure (1 : ℝ) 0 p) l ≤
      Real.exp (finiteWindowKearnsSaulConst p a * l ^ 2) := by
  rw [mgf_sub_bernoulliMeasure, Real.exp_le_exp]
  have hpos_branch {t : ℝ} (ht0 : 0 < t) (hta : t ≤ a⁻¹) :
      bernoulliCenteredCgf p t ≤ finiteWindowKearnsSaulConst p a * t ^ 2 := by
    rw [← div_le_iff₀ (sq_pos_of_pos ht0), ← kearnsSaulRatio_apply]
    rcases hp1.eq_or_lt with hhalf | hlt
    · rw [hhalf, finiteWindowKearnsSaulConst_half]
      exact (kearnsSaulRatio_half_lt ht0).le
    · by_cases hbr : 2 * bernoulliLogOdds p ≤ a⁻¹
      · rw [finiteWindowKearnsSaulConst_branch_one hlt.ne hbr]
        exact kearnsSaulRatio_le_kearnsSaulConst_of_pos ⟨hp0, hp1⟩ ht0
      · have hbr' : a⁻¹ < 2 * bernoulliLogOdds p := not_le.mp hbr
        rw [finiteWindowKearnsSaulConst_branch_two hlt.ne hbr']
        have heq : a ^ 2 * bernoulliCenteredCgf p a⁻¹ = kearnsSaulRatio p a⁻¹ := by
          rw [kearnsSaulRatio_apply, div_eq_mul_inv, inv_pow, inv_inv, mul_comm]
        rw [heq]
        exact (strictMonoOn_kearnsSaulRatio hp0 hlt).monotoneOn ⟨ht0, hta.trans hbr'.le⟩
          ⟨inv_pos.mpr ha, hbr'.le⟩ hta
  rcases lt_trichotomy l 0 with hl_neg | rfl | hl_pos
  · have ht0 : 0 < -l := neg_pos.mpr hl_neg
    have hta : -l ≤ a⁻¹ := by rwa [← abs_of_neg hl_neg]
    have hneg : bernoulliCenteredCgf p l ≤ bernoulliCenteredCgf p (-l) := by
      have h := bernoulli_neg_mgf_le_pos hp0 hp1 ht0.le
      rw [neg_neg, mgf_sub_bernoulliMeasure, mgf_sub_bernoulliMeasure, Real.exp_le_exp] at h
      exact h
    calc bernoulliCenteredCgf p l
        ≤ bernoulliCenteredCgf p (-l) := hneg
      _ ≤ finiteWindowKearnsSaulConst p a * (-l) ^ 2 := hpos_branch ht0 hta
      _ = finiteWindowKearnsSaulConst p a * l ^ 2 := by rw [neg_sq]
  · simp
  · exact hpos_branch hl_pos (by rwa [← abs_of_pos hl_pos])

/-- Optimality of `finiteWindowKearnsSaulConst` (`prop:ks`): if
`mgf (fun x ↦ x - (p : ℝ)) (bernoulliMeasure (1 : ℝ) 0 p) l ≤ Real.exp (A * l ^ 2)` holds for
every `|l| ≤ a⁻¹`, then `finiteWindowKearnsSaulConst p a ≤ A`. -/
theorem finiteWindowKearnsSaulConst_le_of_forall_mgf_le {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) ≤ 1 / 2) {a A : ℝ} (ha : 0 < a)
    (hA : ∀ l : ℝ, |l| ≤ a⁻¹ →
      mgf (fun x ↦ x - (p : ℝ)) (bernoulliMeasure (1 : ℝ) 0 p) l ≤ Real.exp (A * l ^ 2)) :
    finiteWindowKearnsSaulConst p a ≤ A := by
  have hlog : ∀ l : ℝ, |l| ≤ a⁻¹ → bernoulliCenteredCgf p l ≤ A * l ^ 2 := fun l hl ↦ by
    have h := hA l hl
    rwa [mgf_sub_bernoulliMeasure, Real.exp_le_exp] at h
  rcases hp1.eq_or_lt with hhalf | hlt
  · rw [hhalf, finiteWindowKearnsSaulConst_half]
    have hlim : Tendsto (kearnsSaulRatio (1 / 2)) (𝓝[>] 0) (𝓝 (1 / 8)) := by
      have h0 := tendsto_kearnsSaulRatio_nhdsGT_zero (p := (1 / 2 : ℝ)) (by norm_num)
      rwa [show (1 / 2 : ℝ) * (1 - 1 / 2) / 2 = 1 / 8 by norm_num] at h0
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT (inv_pos.mpr ha)] with l hl
    rw [kearnsSaulRatio_apply, div_le_iff₀ (sq_pos_of_pos hl.1)]
    simpa [hhalf] using hlog l (by rw [abs_of_pos hl.1]; exact hl.2.le)
  · by_cases hbr : 2 * bernoulliLogOdds p ≤ a⁻¹
    · rw [finiteWindowKearnsSaulConst_branch_one hlt.ne hbr]
      set l₀ : ℝ := 2 * bernoulliLogOdds p
      have hl₀ : 0 < l₀ := mul_pos two_pos (bernoulliLogOdds_pos ⟨hp0, hlt⟩)
      have hle := hlog l₀ (by rw [abs_of_pos hl₀]; exact hbr)
      rw [← div_le_iff₀ (sq_pos_of_pos hl₀), ← kearnsSaulRatio_apply,
        kearnsSaulRatio_peak hp0 hlt, ← kearnsSaulConst_of_ne hlt.ne] at hle
      exact hle
    · have hbr' : a⁻¹ < 2 * bernoulliLogOdds p := not_le.mp hbr
      rw [finiteWindowKearnsSaulConst_branch_two hlt.ne hbr']
      have hle := hlog a⁻¹ (by rw [abs_of_pos (inv_pos.mpr ha)])
      have hmul := mul_le_mul_of_nonneg_left hle (sq_nonneg a)
      refine hmul.trans_eq ?_
      field_simp [ha.ne']

/-- Exact equality characterization in the finite-window Kearns–Saul inequality (`prop:ks`):
for `p : unitInterval` with `0 < (p : ℝ) < 1 / 2`, `a > 0`, `|l| ≤ a⁻¹`, and `l ≠ 0`, equality holds
if and only if `l = min (2 * bernoulliLogOdds p) a⁻¹`. -/
theorem mgf_sub_bernoulliMeasure_eq_finiteWindowKearnsSaul_iff {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2) {a l : ℝ} (ha : 0 < a) (hl : |l| ≤ a⁻¹)
    (hl0 : l ≠ 0) :
    mgf (fun x ↦ x - (p : ℝ)) (bernoulliMeasure (1 : ℝ) 0 p) l =
        Real.exp (finiteWindowKearnsSaulConst p a * l ^ 2) ↔
      l = min (2 * bernoulliLogOdds p) a⁻¹ := by
  have hβ : 0 < 2 * bernoulliLogOdds p := mul_pos two_pos (bernoulliLogOdds_pos ⟨hp0, hp1⟩)
  set m : ℝ := min (2 * bernoulliLogOdds p) a⁻¹
  have hm_pos : 0 < m := lt_min hβ (inv_pos.mpr ha)
  have hA_eq : finiteWindowKearnsSaulConst p a = kearnsSaulRatio p m := by
    by_cases hbr : 2 * bernoulliLogOdds p ≤ a⁻¹
    · rw [finiteWindowKearnsSaulConst_branch_one hp1.ne hbr, show m = 2 * bernoulliLogOdds p from
        min_eq_left hbr, kearnsSaulRatio_peak hp0 hp1, ← kearnsSaulConst_of_ne hp1.ne]
    · have hbr' : a⁻¹ < 2 * bernoulliLogOdds p := not_le.mp hbr
      rw [finiteWindowKearnsSaulConst_branch_two hp1.ne hbr', show m = a⁻¹ from
        min_eq_right hbr'.le, kearnsSaulRatio_apply, div_eq_mul_inv, inv_pow, inv_inv, mul_comm]
  rcases lt_or_gt_of_ne hl0 with hl_neg | hl_pos
  · constructor
    · intro heq
      exfalso
      have ht_pos : 0 < -l := neg_pos.mpr hl_neg
      have hstrict := bernoulli_neg_mgf_lt_pos hp0 hp1 ht_pos
      have hle := mgf_sub_bernoulliMeasure_le_finiteWindowKearnsSaul hp0 hp1.le ha
        (l := -l) (by simpa [abs_neg] using hl)
      rw [neg_neg] at hstrict
      rw [neg_sq] at hle
      linarith
    · intro heqm
      linarith
  · have hl_le : l ≤ a⁻¹ := by rwa [← abs_of_pos hl_pos]
    rw [mgf_sub_bernoulliMeasure, Real.exp_eq_exp, ← div_eq_iff (sq_pos_of_pos hl_pos).ne',
      ← kearnsSaulRatio_apply, hA_eq]
    constructor
    · intro hrat
      have hm_le : m ≤ 2 * bernoulliLogOdds p := min_le_left _ _
      by_cases hl_branch : l ≤ 2 * bernoulliLogOdds p
      · exact (strictMonoOn_kearnsSaulRatio hp0 hp1).injOn ⟨hl_pos, hl_branch⟩
          ⟨hm_pos, hm_le⟩ hrat
      · exfalso
        have hl_gt : 2 * bernoulliLogOdds p < l := not_le.mp hl_branch
        have hanti := strictAntiOn_kearnsSaulRatio hp0 hp1 (Set.mem_Ici.mpr le_rfl)
          (Set.mem_Ici.mpr hl_gt.le) hl_gt
        have hm_eq : m = 2 * bernoulliLogOdds p := min_eq_left (hl_gt.le.trans hl_le)
        rw [hm_eq] at hrat
        linarith
    · intro heqm
      rw [heqm]

/-- First-branch specialization of `mgf_sub_bernoulliMeasure_eq_finiteWindowKearnsSaul_iff`
(`prop:ks`). -/
theorem mgf_sub_bernoulliMeasure_eq_finiteWindowKearnsSaul_iff_branch_one {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2) {a l : ℝ} (ha : 0 < a)
    (hbr : 2 * bernoulliLogOdds p ≤ a⁻¹) (hl : |l| ≤ a⁻¹) (hl0 : l ≠ 0) :
    mgf (fun x ↦ x - (p : ℝ)) (bernoulliMeasure (1 : ℝ) 0 p) l =
        Real.exp (finiteWindowKearnsSaulConst p a * l ^ 2) ↔
      l = 2 * bernoulliLogOdds p := by
  simpa [min_eq_left hbr] using
    mgf_sub_bernoulliMeasure_eq_finiteWindowKearnsSaul_iff hp0 hp1 ha hl hl0

/-- Second-branch specialization of `mgf_sub_bernoulliMeasure_eq_finiteWindowKearnsSaul_iff`
(`prop:ks`). -/
theorem mgf_sub_bernoulliMeasure_eq_finiteWindowKearnsSaul_iff_branch_two {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2) {a l : ℝ} (ha : 0 < a)
    (hbr : a⁻¹ < 2 * bernoulliLogOdds p) (hl : |l| ≤ a⁻¹) (hl0 : l ≠ 0) :
    mgf (fun x ↦ x - (p : ℝ)) (bernoulliMeasure (1 : ℝ) 0 p) l =
        Real.exp (finiteWindowKearnsSaulConst p a * l ^ 2) ↔
      l = a⁻¹ := by
  simpa [min_eq_right hbr.le] using
    mgf_sub_bernoulliMeasure_eq_finiteWindowKearnsSaul_iff hp0 hp1 ha hl hl0

end FiniteWindowKearnsSaul

/-! ### 4. Maximal spread monotonicity and attainment (`lem:mono-nu`, `eqn:numax`) -/

section MaxSpread

/-- Monotonicity of `M_{Y_{p, ν}}(l)` in the spread `ν > 0` (`lem:mono-nu` (i)): for
`p ∈ (0, 1)` and `l ≠ 0`, `ν ↦ mgf id (twoPointLaw p ν) l` is strictly increasing on `(0, ∞)`. -/
theorem strictMonoOn_mgf_id_twoPointLaw_spread {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    {l : ℝ} (hl : l ≠ 0) :
    StrictMonoOn (fun ν ↦ mgf id (twoPointLaw p ν) l) (Set.Ioi 0) := by
  have hpIcc : p ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hp
  intro ν₁ hν₁ ν₂ hν₂ hlt
  have h1 : 0 < ν₁ := Set.mem_Ioi.mp hν₁
  have h2 : 0 < ν₂ := Set.mem_Ioi.mp hν₂
  dsimp only
  rw [mgf_id_twoPointLaw_eq_bernoulliCenteredCgf hpIcc ν₁ l,
    mgf_id_twoPointLaw_eq_bernoulliCenteredCgf hpIcc ν₂ l, Real.exp_lt_exp]
  rcases lt_or_gt_of_ne hl with hl_neg | hl_pos
  · rw [show l * ν₁ = -((-l) * ν₁) by ring, show l * ν₂ = -((-l) * ν₂) by ring,
      ← bernoulliCenteredCgf_one_sub hpIcc ((-l) * ν₁),
      ← bernoulliCenteredCgf_one_sub hpIcc ((-l) * ν₂)]
    have h1p : 1 - p ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hp.2, by linarith [hp.1]⟩
    have hpos : 0 < -l := neg_pos.mpr hl_neg
    exact strictMonoOn_bernoulliCenteredCgf h1p (Set.mem_Ici.mpr (mul_nonneg hpos.le h1.le))
      (Set.mem_Ici.mpr (mul_nonneg hpos.le h2.le)) (mul_lt_mul_of_pos_left hlt hpos)
  · exact strictMonoOn_bernoulliCenteredCgf hp (Set.mem_Ici.mpr (mul_nonneg hl_pos.le h1.le))
      (Set.mem_Ici.mpr (mul_nonneg hl_pos.le h2.le)) (mul_lt_mul_of_pos_left hlt hl_pos)

/-- Maximal spread `ν_{\max}(p, a)` of `Y_{p, ν} ∈ SE(1, a)` (`eqn:numax`). -/
noncomputable def subExpMaxSpread (p a : ℝ) : ℝ :=
  sSup {ν : ℝ | 0 < ν ∧ InSubExpClass id 1 a (twoPointLaw p ν)}

/-- Function-level definitional unfolding of `subExpMaxSpread`. -/
theorem subExpMaxSpread_def :
    subExpMaxSpread =
      fun p a ↦ sSup {ν : ℝ | 0 < ν ∧ InSubExpClass id 1 a (twoPointLaw p ν)} := by rfl

/-- Pointwise evaluation formula for `subExpMaxSpread`. -/
theorem subExpMaxSpread_apply (p a : ℝ) :
    subExpMaxSpread p a = sSup {ν : ℝ | 0 < ν ∧ InSubExpClass id 1 a (twoPointLaw p ν)} := by
  rfl

private lemma two_mem_subExpSpreadSet {p a : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (ha : 0 < a) :
    2 ∈ {ν : ℝ | 0 < ν ∧ InSubExpClass id 1 a (twoPointLaw p ν)} := by
  have hpIcc : p ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hp
  have hae := twoPointLaw_ae_mem_Icc hpIcc (by norm_num : (0 : ℝ) ≤ 2)
  have hmean : (twoPointLaw p 2)[id] = 0 := integral_id_twoPointLaw hpIcc 2
  have hsg := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero aemeasurable_id hae hmean
  have h1 : (‖(1 - p) * 2 - -p * 2‖₊ / 2) ^ 2 = (1 : ℝ≥0) := by
    ext
    simp only [NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, coe_nnNorm]
    rw [show (1 - p) * 2 - -p * 2 = (2 : ℝ) by ring, Real.norm_of_nonneg (by norm_num)]
    norm_num
  rw [h1] at hsg
  exact ⟨by norm_num, by simpa using hasSubgaussianMGF_inSubExpClass hsg ha⟩

/-- Boundedness above of the feasible spread set (`lem:mono-nu` (ii)): for `p ∈ (0, 1)` and
`a > 0`, `{ν > 0 | twoPointLaw p ν ∈ SE(1, a)}` is bounded above. -/
theorem subExpMaxSpread_bddAbove {p a : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (ha : 0 < a) :
    BddAbove {ν : ℝ | 0 < ν ∧ InSubExpClass id 1 a (twoPointLaw p ν)} := by
  have hpIcc : p ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hp
  refine ⟨a / (1 - p) * Real.log (Real.exp ((a⁻¹) ^ 2 / 2) / p), fun ν hν ↦ ?_⟩
  have hl_abs : |a⁻¹| ≤ a⁻¹ := by rw [abs_of_pos (inv_pos.mpr ha)]
  have hmgf := hν.2.mgf_le hl_abs
  rw [one_mul, mgf_id_twoPointLaw hpIcc ν a⁻¹] at hmgf
  have hterm : p * Real.exp ((1 - p) * ν / a) ≤ Real.exp ((a⁻¹) ^ 2 / 2) := by
    have hnn : 0 ≤ (1 - p) * Real.exp (-a⁻¹ * p * ν) :=
      mul_nonneg (sub_pos.mpr hp.2).le (Real.exp_pos _).le
    have heq : p * Real.exp ((1 - p) * ν / a) = p * Real.exp (a⁻¹ * (1 - p) * ν) := by
      congr 2; ring
    linarith
  have hexp_le : Real.exp ((1 - p) * ν / a) ≤ Real.exp ((a⁻¹) ^ 2 / 2) / p :=
    (le_div_iff₀' hp.1).mpr hterm
  have hlog_le : (1 - p) * ν / a ≤ Real.log (Real.exp ((a⁻¹) ^ 2 / 2) / p) := by
    rw [← Real.exp_le_exp, Real.exp_log (div_pos (Real.exp_pos _) hp.1)]
    exact hexp_le
  have h1p : 0 < 1 - p := sub_pos.mpr hp.2
  calc ν = (a / (1 - p)) * ((1 - p) * ν / a) := by field_simp [ha.ne', h1p.ne']
    _ ≤ a / (1 - p) * Real.log (Real.exp ((a⁻¹) ^ 2 / 2) / p) :=
        mul_le_mul_of_nonneg_left hlog_le (div_pos ha h1p).le

/-- Hoeffding lower bound (`lem:mono-nu` (ii)): `2 ≤ subExpMaxSpread p a` for `p ∈ (0, 1)`
and `a > 0`. -/
theorem two_le_subExpMaxSpread {p a : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (ha : 0 < a) :
    2 ≤ subExpMaxSpread p a :=
  le_csSup (subExpMaxSpread_bddAbove hp ha) (two_mem_subExpSpreadSet hp ha)

/-- Positivity of `subExpMaxSpread p a` for `p ∈ (0, 1)` and `a > 0`. -/
theorem subExpMaxSpread_pos {p a : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (ha : 0 < a) :
    0 < subExpMaxSpread p a :=
  lt_of_lt_of_le (by norm_num) (two_le_subExpMaxSpread hp ha)

/-- Attainment of the supremum in `subExpMaxSpread` (`lem:mono-nu` (ii)):
`twoPointLaw p (subExpMaxSpread p a) ∈ SE(1, a)` for `p ∈ (0, 1)` and `a > 0`. -/
theorem inSubExpClass_twoPointLaw_subExpMaxSpread {p a : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (ha : 0 < a) :
    InSubExpClass id 1 a (twoPointLaw p (subExpMaxSpread p a)) := by
  have hpIcc : p ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hp
  let S : Set ℝ := {ν : ℝ | 0 < ν ∧ InSubExpClass id 1 a (twoPointLaw p ν)}
  have hS_ne : S.Nonempty := ⟨2, two_mem_subExpSpreadSet hp ha⟩
  have hS_bdd : BddAbove S := subExpMaxSpread_bddAbove hp ha
  have hmem_clos : subExpMaxSpread p a ∈ closure S := csSup_mem_closure hS_ne hS_bdd
  rw [inSubExpClass_iff]
  refine ⟨zero_le_one, ha, fun l _ ↦ integrable_twoPointLaw _ _ _, fun l hl ↦ ?_⟩
  let C : Set ℝ := {ν : ℝ | p * Real.exp (l * (1 - p) * ν) + (1 - p) * Real.exp (-l * p * ν) ≤
    Real.exp (1 * l ^ 2 / 2)}
  have hC_closed : IsClosed C := isClosed_le (by fun_prop) continuous_const
  have hS_sub : S ⊆ C := fun ν hν ↦ by
    have hle := hν.2.mgf_le hl
    rwa [mgf_id_twoPointLaw hpIcc ν l] at hle
  have hmem_C := hC_closed.closure_subset_iff.mpr hS_sub hmem_clos
  rwa [mgf_id_twoPointLaw hpIcc (subExpMaxSpread p a) l]

/-- Exact interval characterization of feasible spreads (`lem:mono-nu` (ii)): for `p ∈ (0, 1)`,
`a > 0`, and `ν > 0`, `twoPointLaw p ν ∈ SE(1, a) ↔ ν ≤ subExpMaxSpread p a`. -/
theorem inSubExpClass_twoPointLaw_iff_le_subExpMaxSpread {p a ν : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (ha : 0 < a) (hν : 0 < ν) :
    InSubExpClass id 1 a (twoPointLaw p ν) ↔ ν ≤ subExpMaxSpread p a := by
  have hpIcc : p ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hp
  constructor
  · intro h
    exact le_csSup (subExpMaxSpread_bddAbove hp ha) ⟨hν, h⟩
  · intro hle
    have hmax := inSubExpClass_twoPointLaw_subExpMaxSpread hp ha
    rw [inSubExpClass_iff]
    refine ⟨zero_le_one, ha, fun l _ ↦ integrable_twoPointLaw _ _ _, fun l hl ↦ ?_⟩
    by_cases hl0 : l = 0
    · simp [hl0, mgf_id_twoPointLaw_eq_bernoulliCenteredCgf hpIcc]
    · have hmono := (strictMonoOn_mgf_id_twoPointLaw_spread hp hl0).monotoneOn
        (Set.mem_Ioi.mpr hν) (Set.mem_Ioi.mpr (subExpMaxSpread_pos hp ha)) hle
      exact hmono.trans (hmax.mgf_le hl)

/-- Complement symmetry of `subExpMaxSpread` (`lem:mono-nu` (iii)):
`subExpMaxSpread (1 - p) a = subExpMaxSpread p a`. -/
theorem subExpMaxSpread_one_sub (p a : ℝ) :
    subExpMaxSpread (1 - p) a = subExpMaxSpread p a := by
  rw [subExpMaxSpread_apply, subExpMaxSpread_apply]
  congr 1
  ext ν
  have heq : InSubExpClass id 1 a (twoPointLaw (1 - p) ν) ↔
      InSubExpClass id 1 a (twoPointLaw p ν) := by
    rw [← twoPointLaw_map_neg, InSubExpClass.id_map_iff measurable_neg.aemeasurable]
    exact inSubExpClass_neg_iff
  simp only [Set.mem_ofPred_eq, heq]

/-- Monotonicity of `subExpMaxSpread` in the window scale `a > 0` (`lem:mono-nu` (iii)). -/
theorem monotoneOn_subExpMaxSpread_right {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    MonotoneOn (subExpMaxSpread p) (Set.Ioi 0) := by
  intro a ha b hb hab
  have ha_pos : 0 < a := Set.mem_Ioi.mp ha
  have hb_pos : 0 < b := Set.mem_Ioi.mp hb
  have hmax := (inSubExpClass_twoPointLaw_subExpMaxSpread hp ha_pos).mono le_rfl hab
  exact (inSubExpClass_twoPointLaw_iff_le_subExpMaxSpread hp hb_pos
    (subExpMaxSpread_pos hp ha_pos)).mp hmax

end MaxSpread

/-! ### 5. Closed-form maximal spread (`cor:numax`, `eqn:ksnumax`, `eqn:ksroot`) -/

section ClosedFormMaxSpread

/-- Threshold frequency `λ̄(p) = √(2 * bernoulliLogOdds p * (1 - 2 * p))` (`cor:numax`). -/
noncomputable def ksThresholdFreq (p : ℝ) : ℝ :=
  Real.sqrt (2 * bernoulliLogOdds p * (1 - 2 * p))

/-- Function-level definitional unfolding of `ksThresholdFreq`. -/
theorem ksThresholdFreq_def :
    ksThresholdFreq = fun p ↦ Real.sqrt (2 * bernoulliLogOdds p * (1 - 2 * p)) := by rfl

/-- Pointwise evaluation formula for `ksThresholdFreq`. -/
theorem ksThresholdFreq_apply (p : ℝ) :
    ksThresholdFreq p = Real.sqrt (2 * bernoulliLogOdds p * (1 - 2 * p)) := by rfl

/-- At `p = 1 / 2`, `ksThresholdFreq (1 / 2) = 0`. -/
@[grind =]
theorem ksThresholdFreq_half : ksThresholdFreq (1 / 2) = 0 := by
  simp [ksThresholdFreq_apply]

/-- Positivity of `ksThresholdFreq p` for `p ∈ (0, 1 / 2)`. -/
theorem ksThresholdFreq_pos {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < ksThresholdFreq p := by
  rw [ksThresholdFreq_apply]
  exact Real.sqrt_pos.mpr (mul_pos (mul_pos two_pos (bernoulliLogOdds_pos hp)) (by linarith [hp.2]))

/-- Squared threshold frequency identity for `p ∈ (0, 1 / 2]`. -/
theorem ksThresholdFreq_sq {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    ksThresholdFreq p ^ 2 = 2 * bernoulliLogOdds p * (1 - 2 * p) := by
  rw [ksThresholdFreq_apply, Real.sq_sqrt]
  rcases hp.2.eq_or_lt with rfl | hlt
  · simp
  · exact (mul_pos (mul_pos two_pos (bernoulliLogOdds_pos ⟨hp.1, hlt⟩)) (by linarith)).le

private lemma ksThresholdFreq_eq_two_mul_logOdds_div {p : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    ksThresholdFreq p =
      2 * bernoulliLogOdds p / Real.sqrt (2 * bernoulliLogOdds p / (1 - 2 * p)) := by
  have hβ : 0 < bernoulliLogOdds p := bernoulliLogOdds_pos hp
  have hd : 0 < 1 - 2 * p := by linarith [hp.2]
  have hsqrt_pos : 0 < Real.sqrt (2 * bernoulliLogOdds p / (1 - 2 * p)) :=
    Real.sqrt_pos.mpr (div_pos (mul_pos two_pos hβ) hd)
  rw [eq_div_iff hsqrt_pos.ne', ksThresholdFreq_apply, ← Real.sqrt_mul (by positivity)]
  have harg : (2 * bernoulliLogOdds p * (1 - 2 * p)) * (2 * bernoulliLogOdds p / (1 - 2 * p)) =
      (2 * bernoulliLogOdds p) ^ 2 := by
    field_simp [hd.ne']
  rw [harg, Real.sqrt_sq (by positivity)]

private lemma inv_lt_ksThresholdFreq_iff {p a : ℝ} (ha : 0 < a) :
    a⁻¹ < ksThresholdFreq p ↔ 1 / (2 * a ^ 2) < (1 - 2 * p) * bernoulliLogOdds p := by
  rw [ksThresholdFreq_apply, Real.lt_sqrt (inv_pos.mpr ha).le]
  constructor
  · intro h
    have hmul := mul_lt_mul_of_pos_right h (by norm_num : (0 : ℝ) < 1 / 2)
    refine lt_of_eq_of_lt ?_ (lt_of_lt_of_eq hmul (by ring))
    ring
  · intro h
    have hmul := mul_lt_mul_of_pos_right h two_pos
    refine lt_of_eq_of_lt ?_ (lt_of_lt_of_eq hmul (by ring))
    ring

/-- Endpoint root `m(p, a) ∈ (0, 2 * bernoulliLogOdds p)` (`eqn:ksroot`). -/
noncomputable def subExpEndpointRoot (p a : ℝ) : ℝ :=
  sInf {m : ℝ | m ∈ Set.Ioo 0 (2 * bernoulliLogOdds p) ∧
    bernoulliCenteredCgf p m = 1 / (2 * a ^ 2)}

/-- Function-level definitional unfolding of `subExpEndpointRoot`. -/
theorem subExpEndpointRoot_def :
    subExpEndpointRoot = fun p a ↦
      sInf {m : ℝ | m ∈ Set.Ioo 0 (2 * bernoulliLogOdds p) ∧
        bernoulliCenteredCgf p m = 1 / (2 * a ^ 2)} := by rfl

/-- Pointwise evaluation formula for `subExpEndpointRoot`. -/
theorem subExpEndpointRoot_apply (p a : ℝ) :
    subExpEndpointRoot p a =
      sInf {m : ℝ | m ∈ Set.Ioo 0 (2 * bernoulliLogOdds p) ∧
        bernoulliCenteredCgf p m = 1 / (2 * a ^ 2)} := by rfl

private lemma exists_unique_endpointRoot {p a : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (ha : 0 < a) (hbr : a⁻¹ < ksThresholdFreq p) :
    ∃! m : ℝ, m ∈ Set.Ioo 0 (2 * bernoulliLogOdds p) ∧
      bernoulliCenteredCgf p m = 1 / (2 * a ^ 2) := by
  have hpIoo : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨hp.1, by linarith [hp.2]⟩
  have hpIcc : p ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hpIoo
  have hβ2 : 0 < 2 * bernoulliLogOdds p := mul_pos two_pos (bernoulliLogOdds_pos hp)
  have hval0 : bernoulliCenteredCgf p 0 = 0 := bernoulliCenteredCgf_zero p
  have hval2 : bernoulliCenteredCgf p (2 * bernoulliLogOdds p) =
      (1 - 2 * p) * bernoulliLogOdds p :=
    bernoulliCenteredCgf_two_mul_bernoulliLogOdds hpIoo
  have htarget : 1 / (2 * a ^ 2) ∈
      Set.Ioo (bernoulliCenteredCgf p 0) (bernoulliCenteredCgf p (2 * bernoulliLogOdds p)) := by
    rw [hval0, hval2]
    exact ⟨by positivity, (inv_lt_ksThresholdFreq_iff ha).mp hbr⟩
  obtain ⟨m₀, hm₀, hm₀_eq⟩ := intermediate_value_Ioo hβ2.le
    (continuous_bernoulliCenteredCgf hpIcc).continuousOn htarget
  refine ⟨m₀, ⟨hm₀, hm₀_eq⟩, fun m hm ↦ ?_⟩
  exact (strictMonoOn_bernoulliCenteredCgf hpIoo).injOn (Set.mem_Ici.mpr hm.1.1.le)
    (Set.mem_Ici.mpr hm₀.1.le) (hm.2.trans hm₀_eq.symm)

private lemma subExpEndpointRoot_spec {p a : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (ha : 0 < a) (hbr : a⁻¹ < ksThresholdFreq p) :
    subExpEndpointRoot p a ∈ Set.Ioo 0 (2 * bernoulliLogOdds p) ∧
      bernoulliCenteredCgf p (subExpEndpointRoot p a) = 1 / (2 * a ^ 2) := by
  obtain ⟨m₀, hm₀, huniq⟩ := exists_unique_endpointRoot hp ha hbr
  have hset : {m : ℝ | m ∈ Set.Ioo 0 (2 * bernoulliLogOdds p) ∧
      bernoulliCenteredCgf p m = 1 / (2 * a ^ 2)} = {m₀} := by
    ext m
    exact ⟨fun hm ↦ huniq m hm, fun hm ↦ hm ▸ hm₀⟩
  rw [subExpEndpointRoot_apply, hset, csInf_singleton]
  exact hm₀

/-- Membership of `subExpEndpointRoot p a` in `(0, 2 * bernoulliLogOdds p)` (`cor:numax`). -/
theorem subExpEndpointRoot_mem_Ioo {p a : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (ha : 0 < a) (hbr : a⁻¹ < ksThresholdFreq p) :
    subExpEndpointRoot p a ∈ Set.Ioo 0 (2 * bernoulliLogOdds p) :=
  (subExpEndpointRoot_spec hp ha hbr).1

/-- Cumulant identity `bernoulliCenteredCgf p (subExpEndpointRoot p a) = 1 / (2 * a ^ 2)`
(`eqn:ksroot`). -/
theorem bernoulliCenteredCgf_subExpEndpointRoot {p a : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (ha : 0 < a) (hbr : a⁻¹ < ksThresholdFreq p) :
    bernoulliCenteredCgf p (subExpEndpointRoot p a) = 1 / (2 * a ^ 2) :=
  (subExpEndpointRoot_spec hp ha hbr).2

/-- Exponential form of the endpoint root equation (`eqn:ksroot`):
`p * exp ((1 - p) * m) + (1 - p) * exp (-p * m) = exp (1 / (2 * a ^ 2))` at
`m = subExpEndpointRoot p a`. -/
theorem twoPoint_mgf_subExpEndpointRoot_eq {p a : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (ha : 0 < a) (hbr : a⁻¹ < ksThresholdFreq p) :
    p * Real.exp ((1 - p) * subExpEndpointRoot p a) +
        (1 - p) * Real.exp (-p * subExpEndpointRoot p a) =
      Real.exp (1 / (2 * a ^ 2)) := by
  have hpIcc : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp.1.le, by linarith [hp.2]⟩
  have hmgf := mgf_id_twoPointLaw hpIcc 1 (subExpEndpointRoot p a)
  rw [mgf_id_twoPointLaw_eq_bernoulliCenteredCgf hpIcc 1 (subExpEndpointRoot p a), mul_one,
    bernoulliCenteredCgf_subExpEndpointRoot hp ha hbr] at hmgf
  have h1 : subExpEndpointRoot p a * (1 - p) * 1 = (1 - p) * subExpEndpointRoot p a := by ring
  have h2 : -subExpEndpointRoot p a * p * 1 = -p * subExpEndpointRoot p a := by ring
  rw [h1, h2] at hmgf
  exact hmgf.symm

/-- Uniqueness of the nonnegative root `m` of `bernoulliCenteredCgf p m = 1 / (2 * a ^ 2)`
(`cor:numax`). -/
theorem eq_subExpEndpointRoot_of_cgf_eq {p a m : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (ha : 0 < a) (hbr : a⁻¹ < ksThresholdFreq p) (hm : 0 ≤ m)
    (heq : bernoulliCenteredCgf p m = 1 / (2 * a ^ 2)) :
    m = subExpEndpointRoot p a := by
  have hpIoo : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨hp.1, by linarith [hp.2]⟩
  have hm₀ := (subExpEndpointRoot_mem_Ioo hp ha hbr).1.le
  exact (strictMonoOn_bernoulliCenteredCgf hpIoo).injOn hm hm₀
    (heq.trans (bernoulliCenteredCgf_subExpEndpointRoot hp ha hbr).symm)

/-- Uniqueness of the nonnegative root `m` of `eqn:ksroot` (`cor:numax`). -/
theorem eq_subExpEndpointRoot_of_eq {p a m : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (ha : 0 < a) (hbr : a⁻¹ < ksThresholdFreq p) (hm : 0 ≤ m)
    (heq : p * Real.exp ((1 - p) * m) + (1 - p) * Real.exp (-p * m) =
      Real.exp (1 / (2 * a ^ 2))) :
    m = subExpEndpointRoot p a := by
  have hpIcc : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp.1.le, by linarith [hp.2]⟩
  have hmgf : Real.exp (bernoulliCenteredCgf p m) = Real.exp (1 / (2 * a ^ 2)) := by
    rw [← mul_one m, ← mgf_id_twoPointLaw_eq_bernoulliCenteredCgf hpIcc 1 m,
      mgf_id_twoPointLaw hpIcc 1 m]
    have h1 : m * (1 - p) * 1 = (1 - p) * m := by ring
    have h2 : -m * p * 1 = -p * m := by ring
    rw [h1, h2]
    exact heq
  exact eq_subExpEndpointRoot_of_cgf_eq hp ha hbr hm (Real.exp_injective hmgf)

/-- Maximal spread at `p = 1 / 2` (`cor:numax`): `subExpMaxSpread (1 / 2) a = 2` for `a > 0`. -/
theorem subExpMaxSpread_half {a : ℝ} (ha : 0 < a) :
    subExpMaxSpread (1 / 2) a = 2 := by
  have hp : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  have hlo : 2 ≤ subExpMaxSpread (1 / 2) a := two_le_subExpMaxSpread hp ha
  have hmax := inSubExpClass_twoPointLaw_subExpMaxSpread hp ha
  have hmax' : InSubExpClass id ((1 : ℝ) ^ 2) a
      (twoPointLaw (1 / 2) (subExpMaxSpread (1 / 2) a)) := by
    simpa only [one_pow] using hmax
  have hhi := spread_le_two_mul_of_inSubExpClass_half (subExpMaxSpread_pos hp ha) zero_lt_one hmax'
  linarith

/-- Sub-Gaussian branch of `cor:numax` (`eqn:ksnumax`): for `p ∈ (0, 1 / 2)`, `a > 0`, and
`ksThresholdFreq p ≤ a⁻¹`, `subExpMaxSpread p a = √(2 * bernoulliLogOdds p / (1 - 2 * p))`. -/
theorem subExpMaxSpread_eq_branch_one {p a : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (ha : 0 < a) (hbr : ksThresholdFreq p ≤ a⁻¹) :
    subExpMaxSpread p a = Real.sqrt (2 * bernoulliLogOdds p / (1 - 2 * p)) := by
  have hpIoo : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨hp.1, by linarith [hp.2]⟩
  have hpIoc : p ∈ Set.Ioc (0 : ℝ) (1 / 2) := ⟨hp.1, hp.2.le⟩
  have hβ : 0 < bernoulliLogOdds p := bernoulliLogOdds_pos hp
  have hd : 0 < 1 - 2 * p := by linarith [hp.2]
  let νKS : ℝ := Real.sqrt (2 * bernoulliLogOdds p / (1 - 2 * p))
  have hνKS_pos : 0 < νKS := Real.sqrt_pos.mpr (div_pos (mul_pos two_pos hβ) hd)
  have hνKS_sq : νKS ^ 2 = 2 * bernoulliLogOdds p / (1 - 2 * p) :=
    Real.sq_sqrt (div_pos (mul_pos two_pos hβ) hd).le
  have hfeas : InSubExpClass id 1 a (twoPointLaw p νKS) := by
    rw [inSubExpClass_twoPointLaw_iff_kearnsSaulRatio hpIoc hνKS_pos ha]
    intro s hs
    have hconst : 1 / (2 * νKS ^ 2) = kearnsSaulConst p := by
      rw [hνKS_sq, kearnsSaulConst_of_ne hp.2.ne]
      field_simp [hd.ne', hβ.ne']; norm_num
    rw [hconst]
    exact kearnsSaulRatio_le_kearnsSaulConst_of_pos hpIoc hs.1
  have hlo : νKS ≤ subExpMaxSpread p a :=
    (inSubExpClass_twoPointLaw_iff_le_subExpMaxSpread hpIoo ha hνKS_pos).mp hfeas
  have hmax := inSubExpClass_twoPointLaw_subExpMaxSpread hpIoo ha
  have hmax' : InSubExpClass id ((1 : ℝ) ^ 2) a (twoPointLaw p (subExpMaxSpread p a)) := by
    simpa only [one_pow] using hmax
  have hbound := spread_le_of_inSubExpClass hpIoo hp.2.ne (subExpMaxSpread_pos hpIoo ha)
    zero_lt_one hmax'
  have hbr2 : 2 * a * |bernoulliLogOdds p| ≤ νKS := by
    rw [abs_of_pos hβ]
    rw [ksThresholdFreq_eq_two_mul_logOdds_div hp] at hbr
    have hmul := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hbr hνKS_pos.le) ha.le
    rw [div_mul_cancel₀ _ hνKS_pos.ne'] at hmul
    nlinarith [mul_inv_cancel₀ ha.ne']
  rw [one_mul, max_eq_left hbr2] at hbound
  exact le_antisymm hbound hlo

/-- Endpoint branch of `cor:numax` (`eqn:ksnumax`): for `p ∈ (0, 1 / 2)`, `a > 0`, and
`a⁻¹ < ksThresholdFreq p`, `subExpMaxSpread p a = a * subExpEndpointRoot p a`. -/
theorem subExpMaxSpread_eq_branch_two {p a : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (ha : 0 < a) (hbr : a⁻¹ < ksThresholdFreq p) :
    subExpMaxSpread p a = a * subExpEndpointRoot p a := by
  have hpIoo : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨hp.1, by linarith [hp.2]⟩
  have hpIoc : p ∈ Set.Ioc (0 : ℝ) (1 / 2) := ⟨hp.1, hp.2.le⟩
  set m : ℝ := subExpEndpointRoot p a
  have hm : m ∈ Set.Ioo 0 (2 * bernoulliLogOdds p) := subExpEndpointRoot_mem_Ioo hp ha hbr
  have hcgf : bernoulliCenteredCgf p m = 1 / (2 * a ^ 2) :=
    bernoulliCenteredCgf_subExpEndpointRoot hp ha hbr
  let ν : ℝ := a * m
  have hν_pos : 0 < ν := mul_pos ha hm.1
  have hratio_m : kearnsSaulRatio p m = 1 / (2 * ν ^ 2) := by
    rw [kearnsSaulRatio_apply, hcgf]; dsimp [ν]; field_simp [ha.ne', hm.1.ne']
  have hfeas : InSubExpClass id 1 a (twoPointLaw p ν) := by
    rw [inSubExpClass_twoPointLaw_iff_kearnsSaulRatio hpIoc hν_pos ha]
    intro s hs
    have hdiv : ν / a = m := mul_div_cancel_left₀ m ha.ne'
    rw [hdiv] at hs
    rw [← hratio_m]
    exact (strictMonoOn_kearnsSaulRatio hp.1 hp.2).monotoneOn ⟨hs.1, hs.2.trans hm.2.le⟩
      ⟨hm.1, hm.2.le⟩ hs.2
  have hlo : ν ≤ subExpMaxSpread p a :=
    (inSubExpClass_twoPointLaw_iff_le_subExpMaxSpread hpIoo ha hν_pos).mp hfeas
  refine le_antisymm ?_ hlo
  by_contra! hgt
  have hspread_pos : 0 < subExpMaxSpread p a := subExpMaxSpread_pos hpIoo ha
  have hmax := inSubExpClass_twoPointLaw_subExpMaxSpread hpIoo ha
  rw [inSubExpClass_twoPointLaw_iff_kearnsSaulRatio hpIoc hspread_pos ha] at hmax
  have hm_mem : m ∈ Set.Ioc 0 (subExpMaxSpread p a / a) := by
    refine ⟨hm.1, ?_⟩
    rw [le_div_iff₀ ha, mul_comm]
    exact hgt.le
  have hle := hmax m hm_mem
  rw [hratio_m] at hle
  have hsq : ν ^ 2 < subExpMaxSpread p a ^ 2 := by nlinarith [hν_pos]
  rw [div_le_div_iff₀ (mul_pos two_pos (sq_pos_of_pos hν_pos))
    (mul_pos two_pos (sq_pos_of_pos hspread_pos))] at hle
  linarith

/-- At `p = 1 / 2`, the extremal two-point law `twoPointLaw (1 / 2) 2` has strict sub-Gaussian slack
at every nonzero frequency. -/
theorem mgf_id_twoPointLaw_subExpMaxSpread_lt_half {a l : ℝ} (ha : 0 < a) (hl : l ≠ 0) :
    mgf id (twoPointLaw (1 / 2) (subExpMaxSpread (1 / 2) a)) l < Real.exp (l ^ 2 / 2) := by
  have hpIcc : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  rw [subExpMaxSpread_half ha, mgf_id_twoPointLaw_eq_bernoulliCenteredCgf hpIcc 2 l,
    Real.exp_lt_exp]
  have hneg_eq (u : ℝ) : bernoulliCenteredCgf (1 / 2) (-u) = bernoulliCenteredCgf (1 / 2) u := by
    have h := bernoulliCenteredCgf_one_sub hpIcc u
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
    exact h.symm
  rcases lt_or_gt_of_ne hl with hl_neg | hl_pos
  · have ht : 0 < (-l) * 2 := by linarith
    have hlt := kearnsSaulRatio_half_lt ht
    rw [kearnsSaulRatio_apply, div_lt_iff₀ (sq_pos_of_pos ht)] at hlt
    rw [show l * 2 = -((-l) * 2) by ring, hneg_eq]
    linarith [show (1 / 8 : ℝ) * ((-l) * 2) ^ 2 = l ^ 2 / 2 by ring]
  · have ht : 0 < l * 2 := by linarith
    have hlt := kearnsSaulRatio_half_lt ht
    rw [kearnsSaulRatio_apply, div_lt_iff₀ (sq_pos_of_pos ht)] at hlt
    linarith [show (1 / 8 : ℝ) * (l * 2) ^ 2 = l ^ 2 / 2 by ring]

/-- Saturation characterization (`cor:numax`): for `p ∈ (0, 1 / 2)`, `a > 0`, `|l| ≤ a⁻¹`, and
`l ≠ 0`, `mgf id (twoPointLaw p (subExpMaxSpread p a)) l = Real.exp (l ^ 2 / 2)` holds if and only
if `l = min (ksThresholdFreq p) a⁻¹`. -/
theorem mgf_id_twoPointLaw_subExpMaxSpread_eq_iff {p a l : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) (1 / 2)) (ha : 0 < a) (hl : |l| ≤ a⁻¹) (hl0 : l ≠ 0) :
    mgf id (twoPointLaw p (subExpMaxSpread p a)) l = Real.exp (l ^ 2 / 2) ↔
      l = min (ksThresholdFreq p) a⁻¹ := by
  have hpIoo : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨hp.1, by linarith [hp.2]⟩
  have hpIcc : p ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hpIoo
  set ν : ℝ := subExpMaxSpread p a
  have hν_pos : 0 < ν := subExpMaxSpread_pos hpIoo ha
  have hmax := inSubExpClass_twoPointLaw_subExpMaxSpread hpIoo ha
  rcases lt_or_gt_of_ne hl0 with hl_neg | hl_pos
  · have hmin_pos : 0 < min (ksThresholdFreq p) a⁻¹ :=
      lt_min (ksThresholdFreq_pos hp) (inv_pos.mpr ha)
    constructor
    · intro heq
      exfalso
      have ht_pos : 0 < -l := neg_pos.mpr hl_neg
      have hlt := mgf_id_twoPointLaw_neg_lt hp hν_pos ht_pos
      have hle := hmax.mgf_le (l := -l) (by simpa [abs_neg] using hl)
      rw [neg_neg] at hlt
      rw [one_mul, neg_sq] at hle
      linarith
    · intro heqm
      linarith
  · have hl_le : l ≤ a⁻¹ := by rwa [← abs_of_pos hl_pos]
    rw [mgf_id_twoPointLaw_eq_bernoulliCenteredCgf hpIcc ν l, Real.exp_eq_exp]
    have hrat_eq : bernoulliCenteredCgf p (l * ν) = l ^ 2 / 2 ↔
        kearnsSaulRatio p (l * ν) = 1 / (2 * ν ^ 2) := by
      have hs_pos : 0 < l * ν := mul_pos hl_pos hν_pos
      rw [kearnsSaulRatio_apply, div_eq_iff (sq_pos_of_pos hs_pos).ne']
      constructor <;> intro h
      · rw [h]; field_simp [hν_pos.ne']
      · rw [h]; field_simp [hν_pos.ne']
    rw [hrat_eq]
    by_cases hbr : ksThresholdFreq p ≤ a⁻¹
    · have hν_eq : ν = Real.sqrt (2 * bernoulliLogOdds p / (1 - 2 * p)) :=
        subExpMaxSpread_eq_branch_one hp ha hbr
      have hβ : 0 < bernoulliLogOdds p := bernoulliLogOdds_pos hp
      have hd : 0 < 1 - 2 * p := by linarith [hp.2]
      have hν_sq : ν ^ 2 = 2 * bernoulliLogOdds p / (1 - 2 * p) := by
        rw [hν_eq, Real.sq_sqrt (div_pos (mul_pos two_pos hβ) hd).le]
      have hpeak : 1 / (2 * ν ^ 2) = kearnsSaulRatio p (2 * bernoulliLogOdds p) := by
        rw [kearnsSaulRatio_peak hp.1 hp.2, hν_sq]
        field_simp [hd.ne', hβ.ne']; norm_num
      have hmin : min (ksThresholdFreq p) a⁻¹ = ksThresholdFreq p := min_eq_left hbr
      have hprod : ksThresholdFreq p * ν = 2 * bernoulliLogOdds p := by
        rw [hν_eq, ksThresholdFreq_eq_two_mul_logOdds_div hp]
        exact div_mul_cancel₀ _ (by rw [← hν_eq]; exact hν_pos.ne')
      rw [hmin, hpeak]
      constructor
      · intro heq
        have hs_pos : 0 < l * ν := mul_pos hl_pos hν_pos
        have hs_eq : l * ν = 2 * bernoulliLogOdds p := by
          by_cases hle2 : l * ν ≤ 2 * bernoulliLogOdds p
          · exact (strictMonoOn_kearnsSaulRatio hp.1 hp.2).injOn ⟨hs_pos, hle2⟩
              ⟨mul_pos two_pos hβ, le_rfl⟩ heq
          · exfalso
            have hlt2 : 2 * bernoulliLogOdds p < l * ν := not_le.mp hle2
            have hanti := strictAntiOn_kearnsSaulRatio hp.1 hp.2 (Set.mem_Ici.mpr le_rfl)
              (Set.mem_Ici.mpr hlt2.le) hlt2
            linarith
        rw [← hprod] at hs_eq
        exact mul_right_cancel₀ hν_pos.ne' hs_eq
      · intro rfl
        rw [hprod]
    · have hbr' : a⁻¹ < ksThresholdFreq p := not_le.mp hbr
      have hν_eq : ν = a * subExpEndpointRoot p a := subExpMaxSpread_eq_branch_two hp ha hbr'
      set m : ℝ := subExpEndpointRoot p a
      have hm := subExpEndpointRoot_mem_Ioo hp ha hbr'
      have hcgf := bernoulliCenteredCgf_subExpEndpointRoot hp ha hbr'
      have hpeak : 1 / (2 * ν ^ 2) = kearnsSaulRatio p m := by
        rw [kearnsSaulRatio_apply, hcgf, hν_eq]; field_simp [ha.ne', hm.1.ne']
      have hm_prod : a⁻¹ * ν = m := by
        rw [hν_eq, ← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
      rw [min_eq_right hbr'.le, hpeak]
      constructor
      · intro heq
        have hs_mem : l * ν ∈ Set.Ioc 0 (2 * bernoulliLogOdds p) := by
          refine ⟨mul_pos hl_pos hν_pos, ?_⟩
          calc l * ν ≤ a⁻¹ * ν := mul_le_mul_of_nonneg_right hl_le hν_pos.le
            _ = m := hm_prod
            _ ≤ 2 * bernoulliLogOdds p := hm.2.le
        have hs_eq := (strictMonoOn_kearnsSaulRatio hp.1 hp.2).injOn hs_mem
          ⟨hm.1, hm.2.le⟩ heq
        change l * ν = m at hs_eq
        rw [← hm_prod] at hs_eq
        exact mul_right_cancel₀ hν_pos.ne' hs_eq
      · intro rfl
        rw [hm_prod]

/-- First-branch saturation characterization (`cor:numax`): when `ksThresholdFreq p ≤ a⁻¹`,
equality at nonzero `|l| ≤ a⁻¹` holds iff `l = ksThresholdFreq p`. -/
theorem mgf_id_twoPointLaw_subExpMaxSpread_eq_iff_branch_one {p a l : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) (1 / 2)) (ha : 0 < a) (hbr : ksThresholdFreq p ≤ a⁻¹)
    (hl : |l| ≤ a⁻¹) (hl0 : l ≠ 0) :
    mgf id (twoPointLaw p (subExpMaxSpread p a)) l = Real.exp (l ^ 2 / 2) ↔
      l = ksThresholdFreq p := by
  simpa [min_eq_left hbr] using mgf_id_twoPointLaw_subExpMaxSpread_eq_iff hp ha hl hl0

/-- Second-branch saturation characterization (`cor:numax`): when `a⁻¹ < ksThresholdFreq p`,
equality at nonzero `|l| ≤ a⁻¹` holds iff `l = a⁻¹`. -/
theorem mgf_id_twoPointLaw_subExpMaxSpread_eq_iff_branch_two {p a l : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) (1 / 2)) (ha : 0 < a) (hbr : a⁻¹ < ksThresholdFreq p)
    (hl : |l| ≤ a⁻¹) (hl0 : l ≠ 0) :
    mgf id (twoPointLaw p (subExpMaxSpread p a)) l = Real.exp (l ^ 2 / 2) ↔ l = a⁻¹ := by
  simpa [min_eq_right hbr.le] using mgf_id_twoPointLaw_subExpMaxSpread_eq_iff hp ha hl hl0

/-- Threshold atom weight `p̄(a) ∈ (0, 1 / 2)` separating the sub-Gaussian and endpoint branches
of `subExpMaxSpread` (`app_se.tex`). -/
noncomputable def subExpThresholdWeight (a : ℝ) : ℝ :=
  sInf {p : ℝ | p ∈ Set.Ioo 0 (1 / 2) ∧ 2 * bernoulliLogOdds p * (1 - 2 * p) = a⁻¹ ^ 2}

/-- Function-level definitional unfolding of `subExpThresholdWeight`. -/
theorem subExpThresholdWeight_def :
    subExpThresholdWeight = fun a ↦
      sInf {p : ℝ | p ∈ Set.Ioo 0 (1 / 2) ∧ 2 * bernoulliLogOdds p * (1 - 2 * p) = a⁻¹ ^ 2} := by
  rfl

/-- Pointwise evaluation formula for `subExpThresholdWeight`. -/
theorem subExpThresholdWeight_apply (a : ℝ) :
    subExpThresholdWeight a =
      sInf {p : ℝ | p ∈ Set.Ioo 0 (1 / 2) ∧ 2 * bernoulliLogOdds p * (1 - 2 * p) = a⁻¹ ^ 2} := by
  rfl

private lemma strictAntiOn_thresholdAux :
    StrictAntiOn (fun p : ℝ ↦ 2 * bernoulliLogOdds p * (1 - 2 * p)) (Set.Ioc 0 (1 / 2)) := by
  intro p₁ hp₁ p₂ hp₂ hlt
  have h12p₁ : 0 < 1 - 2 * p₁ := by linarith [hp₂.2, hlt]
  have h12p₂ : 0 ≤ 1 - 2 * p₂ := by linarith [hp₂.2]
  have hratio_lt : (1 - p₂) / p₂ < (1 - p₁) / p₁ := by
    rw [div_lt_div_iff₀ hp₂.1 hp₁.1]
    linarith
  have hratio_ge : 1 ≤ (1 - p₂) / p₂ := (one_le_div hp₂.1).mpr (by linarith [hp₂.2])
  have hβ₂_nn : 0 ≤ bernoulliLogOdds p₂ := by
    rw [bernoulliLogOdds_apply]; exact Real.log_nonneg hratio_ge
  have hβ_lt : bernoulliLogOdds p₂ < bernoulliLogOdds p₁ := by
    rw [bernoulliLogOdds_apply, bernoulliLogOdds_apply]
    exact Real.log_lt_log (by linarith) hratio_lt
  have h1 : 2 * bernoulliLogOdds p₂ * (1 - 2 * p₂) ≤ 2 * bernoulliLogOdds p₁ * (1 - 2 * p₂) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hβ_lt.le two_pos.le) h12p₂
  have h2 : 2 * bernoulliLogOdds p₁ * (1 - 2 * p₂) < 2 * bernoulliLogOdds p₁ * (1 - 2 * p₁) :=
    mul_lt_mul_of_pos_left (by linarith) (mul_pos two_pos (hβ₂_nn.trans_lt hβ_lt))
  exact h1.trans_lt h2

private lemma exists_unique_thresholdWeight {a : ℝ} (ha : 0 < a) :
    ∃! p : ℝ, p ∈ Set.Ioo 0 (1 / 2) ∧ 2 * bernoulliLogOdds p * (1 - 2 * p) = a⁻¹ ^ 2 := by
  let F : ℝ → ℝ := fun p ↦ 2 * bernoulliLogOdds p * (1 - 2 * p)
  let u : ℝ := max 2 (a⁻¹ ^ 2 + 1)
  let p₀ : ℝ := (1 + Real.exp u)⁻¹
  have hu2 : 2 ≤ u := le_max_left _ _
  have hexp_ge : 3 ≤ Real.exp u := by
    have h2 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    exact h2.trans (Real.exp_le_exp.mpr hu2)
  have hp₀_pos : 0 < p₀ := inv_pos.mpr (by linarith)
  have hp₀_le : p₀ ≤ 1 / 4 := by
    dsimp [p₀]
    rw [inv_eq_one_div, one_div_le_one_div (by linarith) (by norm_num)]
    linarith
  have hp₀_half : p₀ ≤ 1 / 2 := by linarith
  have hratio₀ : (1 - p₀) / p₀ = Real.exp u := by
    have hden : 1 + Real.exp u ≠ 0 := by linarith
    dsimp [p₀]; field_simp [hden]; ring
  have hβ₀ : bernoulliLogOdds p₀ = u := by
    rw [bernoulliLogOdds_apply, hratio₀, Real.log_exp]
  have hF₀ : a⁻¹ ^ 2 < F p₀ := by
    have h12p₀ : 1 / 2 ≤ 1 - 2 * p₀ := by linarith
    calc a⁻¹ ^ 2 < a⁻¹ ^ 2 + 1 := by linarith
      _ ≤ u := le_max_right _ _
      _ = 2 * u * (1 / 2) := by ring
      _ ≤ 2 * u * (1 - 2 * p₀) := mul_le_mul_of_nonneg_left h12p₀ (by linarith)
      _ = F p₀ := by dsimp [F]; rw [hβ₀]
  have hF_half : F (1 / 2) = 0 := by dsimp [F]; rw [bernoulliLogOdds_half]; ring
  have hcont : ContinuousOn F (Set.Icc p₀ (1 / 2)) := by
    intro p hp
    have hp_pos : 0 < p := hp₀_pos.trans_le hp.1
    have hp_lt1 : p < 1 := by linarith [hp.2]
    have hratio_ne : (1 - p) / p ≠ 0 := (div_pos (sub_pos.mpr hp_lt1) hp_pos).ne'
    dsimp [F]
    rw [bernoulliLogOdds_def]
    refine ((continuousWithinAt_const.mul ((ContinuousWithinAt.log
      ((continuousWithinAt_const.sub continuousWithinAt_id).div
        continuousWithinAt_id hp_pos.ne') hratio_ne)))).mul
      (continuousWithinAt_const.sub (continuousWithinAt_const.mul continuousWithinAt_id))
  have htarget : a⁻¹ ^ 2 ∈ Set.Ioo (F (1 / 2)) (F p₀) := by
    rw [hF_half]; exact ⟨sq_pos_of_pos (inv_pos.mpr ha), hF₀⟩
  obtain ⟨p_star, hp_star, hp_eq⟩ := intermediate_value_Ioo' hp₀_half hcont htarget
  refine ⟨p_star, ⟨⟨hp₀_pos.trans hp_star.1, hp_star.2⟩, hp_eq⟩, fun p hp ↦ ?_⟩
  exact strictAntiOn_thresholdAux.injOn ⟨hp.1.1, hp.1.2.le⟩
    ⟨hp₀_pos.trans hp_star.1, hp_star.2.le⟩ (hp.2.trans hp_eq.symm)

private lemma subExpThresholdWeight_spec {a : ℝ} (ha : 0 < a) :
    subExpThresholdWeight a ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧
      2 * bernoulliLogOdds (subExpThresholdWeight a) * (1 - 2 * subExpThresholdWeight a) =
        a⁻¹ ^ 2 := by
  obtain ⟨p_star, hp_star, huniq⟩ := exists_unique_thresholdWeight ha
  have hset : {p : ℝ | p ∈ Set.Ioo 0 (1 / 2) ∧
      2 * bernoulliLogOdds p * (1 - 2 * p) = a⁻¹ ^ 2} = {p_star} := by
    ext p; exact ⟨fun hp ↦ huniq p hp, fun hp ↦ hp ▸ hp_star⟩
  rw [subExpThresholdWeight_apply, hset, csInf_singleton]
  exact hp_star

/-- Membership of `subExpThresholdWeight a` in `(0, 1 / 2)` for `a > 0`. -/
theorem subExpThresholdWeight_mem_Ioo {a : ℝ} (ha : 0 < a) :
    subExpThresholdWeight a ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
  (subExpThresholdWeight_spec ha).1

/-- Defining threshold identity `ksThresholdFreq (subExpThresholdWeight a) = a⁻¹` for `a > 0`. -/
theorem ksThresholdFreq_subExpThresholdWeight {a : ℝ} (ha : 0 < a) :
    ksThresholdFreq (subExpThresholdWeight a) = a⁻¹ := by
  rw [ksThresholdFreq_apply, (subExpThresholdWeight_spec ha).2, Real.sqrt_sq (inv_pos.mpr ha).le]

/-- Uniqueness of `subExpThresholdWeight a` in `(0, 1 / 2)`. -/
theorem eq_subExpThresholdWeight_of_eq {a p : ℝ} (ha : 0 < a)
    (hp : p ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (heq : 2 * bernoulliLogOdds p * (1 - 2 * p) = a⁻¹ ^ 2) :
    p = subExpThresholdWeight a := by
  have hp_mem := subExpThresholdWeight_mem_Ioo ha
  have hsq : ksThresholdFreq (subExpThresholdWeight a) ^ 2 = a⁻¹ ^ 2 := by
    rw [ksThresholdFreq_subExpThresholdWeight ha]
  rw [ksThresholdFreq_sq ⟨hp_mem.1, hp_mem.2.le⟩] at hsq
  exact strictAntiOn_thresholdAux.injOn ⟨hp.1, hp.2.le⟩ ⟨hp_mem.1, hp_mem.2.le⟩
    (heq.trans hsq.symm)

/-- Equivalence between `subExpThresholdWeight a ≤ p` and the sub-Gaussian branch condition
`ksThresholdFreq p ≤ a⁻¹` for `p ∈ (0, 1 / 2]` and `a > 0`. -/
theorem subExpThresholdWeight_le_iff {a p : ℝ} (ha : 0 < a)
    (hp : p ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    subExpThresholdWeight a ≤ p ↔ ksThresholdFreq p ≤ a⁻¹ := by
  have hbar := subExpThresholdWeight_mem_Ioo ha
  have hbar_Ioc : subExpThresholdWeight a ∈ Set.Ioc (0 : ℝ) (1 / 2) := ⟨hbar.1, hbar.2.le⟩
  have hbar_sq : 2 * bernoulliLogOdds (subExpThresholdWeight a) *
      (1 - 2 * subExpThresholdWeight a) = a⁻¹ ^ 2 := by
    rw [← ksThresholdFreq_sq hbar_Ioc, ksThresholdFreq_subExpThresholdWeight ha]
  have hsq_iff : ksThresholdFreq p ≤ a⁻¹ ↔
      2 * bernoulliLogOdds p * (1 - 2 * p) ≤
        2 * bernoulliLogOdds (subExpThresholdWeight a) * (1 - 2 * subExpThresholdWeight a) := by
    rw [hbar_sq, ← ksThresholdFreq_sq hp]
    constructor
    · intro h
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
    · intro h
      calc ksThresholdFreq p = Real.sqrt (ksThresholdFreq p ^ 2) :=
            (Real.sqrt_sq (Real.sqrt_nonneg _)).symm
        _ ≤ Real.sqrt (a⁻¹ ^ 2) := Real.sqrt_le_sqrt h
        _ = a⁻¹ := Real.sqrt_sq (inv_pos.mpr ha).le
  rw [hsq_iff]
  exact (strictAntiOn_thresholdAux.le_iff_ge hp hbar_Ioc).symm

/-- Equivalence between `p < subExpThresholdWeight a` and the endpoint branch condition
`a⁻¹ < ksThresholdFreq p` for `p ∈ (0, 1 / 2]` and `a > 0`. -/
theorem lt_subExpThresholdWeight_iff {a p : ℝ} (ha : 0 < a)
    (hp : p ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    p < subExpThresholdWeight a ↔ a⁻¹ < ksThresholdFreq p := by
  rw [← not_le, ← not_le, subExpThresholdWeight_le_iff ha hp]

end ClosedFormMaxSpread

end Papers.arxiv_2609_02398
