module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan, "Maximum Spanning
   Trees of Random Geometric Graphs With Independent Edge Weights", arXiv:2608.08529 (v1),
   https://arxiv.org/abs/2608.08529v1. Original paper copyright (c) 2026 Ghurumuruhan Ganesan,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2608_08529/README.md.
-/

public import Papers.arxiv_2608_08529.UpperTailMoments

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Upper Deviation and Expectation Bounds for Maximum Spanning Trees of BRGGs

This module formalizes **Theorem 1(b)** (`\label{thm_mst_max}`, eq. `\eqref{up_dev}`) from
Section 2 of Ghurumuruhan Ganesan, *Maximum Spanning Trees of Random Geometric Graphs With
Independent Edge Weights* (`arXiv:2608.08529v1`), building on the edge-splitting, quantile
threshold, and dyadic tail moment infrastructure in
`Papers.arxiv_2608_08529.UpperTailMoments`.

## Main declarations

* `Papers.arxiv_2608_08529.thm_mst_max_upper_uniform`: uniform Theorem 1(b) upper deviation and
  expectation bounds with distribution-independent constants `γ₂, γ₃ > 0` once
  `n * r^2 * p ≥ Z₀`.
* `Papers.arxiv_2608_08529.thm_mst_max_upper`: conjoined Theorem 1(b) upper deviation and
  expectation bounds (`\label{thm_mst_max}`, `\eqref{up_dev}`).
* `Papers.arxiv_2608_08529.thm_mst_max_upper_expectation`: Theorem 1(b) upper expectation bound.
* `Papers.arxiv_2608_08529.thm_mst_max_upper_deviation`: Theorem 1(b) upper deviation bound.

## Source correspondence

* Section 2 proof of Theorem 1(b) (`\eqref{tau_later}`–`\eqref{jelly}`, `\eqref{up_dev}`):
  `thm_mst_max_upper_uniform`, `thm_mst_max_upper`, `thm_mst_max_upper_expectation`,
  `thm_mst_max_upper_deviation`.

## Formalization Notes

* In the proof of Theorem 1(b), the source text assumes `H(2) / 2 ≤ 2 * H(n * r^2 * p)` and
  `2 * x_0 ≤ H(n * r^2 * p)` without checking compactly supported weight laws whose support ends
  at or below `2 * x_0`; `thm_mst_max_upper_uniform` uses `exists_quantile_threshold` from
  `UpperTailMoments.lean` to handle both bounded-support and unbounded-tail weight laws uniformly.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set SimpleGraph
open scoped ENNReal Function Topology

namespace Papers.arxiv_2608_08529

/-! ### High-Probability Upper Deviation and Theorem 1(b) -/

section UpperDeviationBounds

private lemma measureReal_inter_eventNei_le_of_slice {n : ℕ} {r p ε₁ ε₂ : ℝ}
    {μX : Measure Point2} {μW : Measure ℝ}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μW]
    {B : Set (BRGGSample n)} (hBm : MeasurableSet B)
    (hB_sub : B ⊆ eventNei r p ε₁ ε₂)
    {bound : ℝ} (hbound0 : 0 ≤ bound)
    (hslice : ∀ X Z, (X, Z) ∈ eventNeiXZ r p ε₁ ε₂ →
      (brggWMeasure n μW).real {W : EdgeIdx n → ℝ | (X, Z, W) ∈ B} ≤ bound) :
    (brggMeasure n p μX μW).real B ≤ bound := by
  have mp := measurePreserving_prodAssoc_brggMeasure n p μX μW
  let B' : Set (((Fin n → Point2) × (EdgeIdx n → Bool)) × (EdgeIdx n → ℝ)) :=
    MeasurableEquiv.prodAssoc ⁻¹' B
  have hB'_meas : MeasurableSet B' := MeasurableEquiv.prodAssoc.measurable hBm
  have hpre : (MeasurableEquiv.prodAssoc.symm :
      BRGGSample n ≃ᵐ ((Fin n → Point2) × (EdgeIdx n → Bool)) × (EdgeIdx n → ℝ)) ⁻¹' B' = B := by
    ext ω; simp [B']
  rw [measureReal_def, ← hpre, mp.measure_preimage hB'_meas.nullMeasurableSet,
    Measure.prod_apply hB'_meas]
  have hslice_enn : ∀ xz : (Fin n → Point2) × (EdgeIdx n → Bool),
      (brggWMeasure n μW) (Prod.mk xz ⁻¹' B') ≤ ENNReal.ofReal bound := by
    intro xz
    by_cases hxz : xz ∈ eventNeiXZ r p ε₁ ε₂
    · have heq : Prod.mk xz ⁻¹' B' = {W : EdgeIdx n → ℝ | (xz.1, xz.2, W) ∈ B} := by
        ext W
        rfl
      rw [heq, ← ofReal_measureReal (measure_ne_top (brggWMeasure n μW) _)]
      exact ENNReal.ofReal_le_ofReal (hslice xz.1 xz.2 hxz)
    · have hemp : Prod.mk xz ⁻¹' B' = ∅ := by
        ext W
        change (xz.1, xz.2, W) ∈ B ↔ False
        simp only [iff_false]
        intro hmem
        exact hxz (hB_sub hmem)
      rw [hemp, measure_empty]
      exact zero_le
  have hlint : ∫⁻ xz, (brggWMeasure n μW) (Prod.mk xz ⁻¹' B') ∂(brggXZMeasure n p μX) ≤
      ENNReal.ofReal bound := by
    refine (lintegral_mono hslice_enn).trans ?_
    rw [lintegral_const, measure_univ, mul_one]
  exact ENNReal.toReal_le_of_le_ofReal hbound0 hlint

private lemma card_edgeSet_filter_le_of_mem_eventNeiXZ {n : ℕ} {r p ε₁ ε₂ : ℝ}
    {X : Fin n → Point2} {Z : EdgeIdx n → Bool}
    [DecidablePred fun e : EdgeIdx n ↦ e.1 ∈ (brggGraph r X Z).edgeSet]
    (hXZ : (X, Z) ∈ eventNeiXZ r p ε₁ ε₂) :
    ((Finset.univ.filter fun e : EdgeIdx n ↦ e.1 ∈ (brggGraph r X Z).edgeSet).card : ℝ) ≤
      4 * ε₂ * ((n : ℝ) * ((n : ℝ) * r ^ 2 * p)) := by
  have hmem : (X, Z, fun _ : EdgeIdx n ↦ (0 : ℝ)) ∈ eventNei r p ε₁ ε₂ := hXZ
  have hec := edgeCount_le_of_mem_eventNei hmem
  rw [card_filter_edgeSet_eq_edgeCount r X Z]
  exact hec.trans_eq (by ring)

private lemma measureReal_weight_not_pos_eq_zero {n : ℕ} {p : ℝ}
    {μX : Measure Point2} {μW : Measure ℝ} [IsProbabilityMeasure μX] [IsProbabilityMeasure μW]
    (hpos : ∀ᵐ w ∂μW, 0 < w) (e : EdgeIdx n) :
    (brggMeasure n p μX μW).real {ω : BRGGSample n | ω.2.2 e ∈ (Set.Ioi (0 : ℝ))ᶜ} = 0 := by
  have mp := measurePreserving_prodAssoc_brggMeasure n p μX μW
  have hpre2 : (MeasurableEquiv.prodAssoc.symm :
      BRGGSample n ≃ᵐ ((Fin n → Point2) × (EdgeIdx n → Bool)) × (EdgeIdx n → ℝ)) ⁻¹'
      (Set.univ ×ˢ (Function.eval e ⁻¹' (Set.Ioi (0 : ℝ))ᶜ)) =
      {ω : BRGGSample n | ω.2.2 e ∈ (Set.Ioi (0 : ℝ))ᶜ} := by
    ext ω
    change ((ω.1, ω.2.1), ω.2.2) ∈ Set.univ ×ˢ (Function.eval e ⁻¹' (Set.Ioi (0 : ℝ))ᶜ) ↔
      ω.2.2 e ∈ (Set.Ioi (0 : ℝ))ᶜ
    simp only [Set.mem_prod, Set.mem_univ, true_and, Set.mem_preimage]
  have h0 : μW (Set.Ioi (0 : ℝ))ᶜ = 0 := ae_iff.mp hpos
  rw [measureReal_def, ← hpre2,
    mp.measure_preimage
      (MeasurableSet.univ.prod
        ((measurable_pi_apply e) measurableSet_Ioi.compl)).nullMeasurableSet,
    Measure.prod_prod, measure_univ, one_mul, brggWMeasure_def,
    (MeasureTheory.measurePreserving_eval (fun _ : EdgeIdx n ↦ μW) e).measure_preimage
      measurableSet_Ioi.compl.nullMeasurableSet, h0, ENNReal.toReal_zero]

private lemma log_cube_mul_rpow_le {C s : ℝ} (hC : 0 < C) (hs : 2 < s) :
    let ε : ℝ := (s - 2) / 4
    ∀ {n : ℕ}, 1 ≤ n →
      (Real.log (n : ℝ)) ^ 3 * ((3 / 2 : ℝ) * ((C + 1) ^ (1 / s) + 1) *
        (n : ℝ) ^ ((1 + 2 * ε) / s)) ≤
      (3 / 2 : ℝ) * ((C + 1) ^ (1 / s) + 1) * 216 * (n : ℝ) := by
  intro ε n hn1
  have hs0 : 0 < s := by linarith
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn_ge1
  let α : ℝ := 1 / 6
  have hα0 : 0 < α := by norm_num
  have hlog_le : Real.log (n : ℝ) ≤ (n : ℝ) ^ α / α := by
    have h1 : α * Real.log (n : ℝ) = Real.log ((n : ℝ) ^ α) :=
      (Real.log_rpow hn_pos α).symm
    have h2 : Real.log ((n : ℝ) ^ α) ≤ (n : ℝ) ^ α - 1 :=
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos α)
    rw [le_div_iff₀ hα0, mul_comm]
    linarith
  have hlog_cube : (Real.log (n : ℝ)) ^ 3 ≤ 216 * (n : ℝ) ^ (1 / 2 : ℝ) := by
    have h1 := pow_le_pow_left₀ hlog_nn hlog_le 3
    have hpow : ((n : ℝ) ^ α / α) ^ 3 = 216 * ((n : ℝ) ^ α) ^ 3 := by
      dsimp [α]; ring
    have hpow2 : ((n : ℝ) ^ α) ^ 3 = (n : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ α) 3, ← Real.rpow_mul hn_pos.le]
      congr 1
      dsimp [α]; norm_num
    rw [hpow, hpow2] at h1
    exact h1
  have hexp_sum : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ ((1 + 2 * ε) / s) = (n : ℝ) := by
    rw [← Real.rpow_add hn_pos]
    have hexp : (1 / 2 : ℝ) + (1 + 2 * ε) / s = 1 := by
      dsimp [ε]
      field_simp [hs0.ne']
      ring
    rw [hexp, Real.rpow_one]
  have hcoef_nn : 0 ≤ (3 / 2 : ℝ) * ((C + 1) ^ (1 / s) + 1) := by positivity
  calc
    (Real.log (n : ℝ)) ^ 3 * ((3 / 2 : ℝ) * ((C + 1) ^ (1 / s) + 1) *
        (n : ℝ) ^ ((1 + 2 * ε) / s))
      ≤ (216 * (n : ℝ) ^ (1 / 2 : ℝ)) * ((3 / 2 : ℝ) * ((C + 1) ^ (1 / s) + 1) *
          (n : ℝ) ^ ((1 + 2 * ε) / s)) :=
          mul_le_mul_of_nonneg_right hlog_cube (by positivity)
    _ = (3 / 2 : ℝ) * ((C + 1) ^ (1 / s) + 1) * 216 *
          ((n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ ((1 + 2 * ε) / s)) := by ring
    _ = (3 / 2 : ℝ) * ((C + 1) ^ (1 / s) + 1) * 216 * (n : ℝ) := by rw [hexp_sum]

private lemma exp_neg_le_fifth_rpow {A t γ : ℝ} (ht : 0 < t)
    (h5 : (5 : ℝ) * t ^ γ ≤ Real.exp A) :
    Real.exp (-A) ≤ (1 / 5 : ℝ) * t ^ (-γ) := by
  rw [Real.rpow_neg ht.le, Real.exp_neg]
  have hpos5 : 0 < (5 : ℝ) * t ^ γ := by positivity
  calc
    (Real.exp A)⁻¹ ≤ ((5 : ℝ) * t ^ γ)⁻¹ := inv_anti₀ hpos5 h5
    _ = (1 / 5 : ℝ) * (t ^ γ)⁻¹ := by
      rw [mul_inv_rev, one_div, mul_comm]

private lemma exp_neg_const_mul_le_fifth_rpow
    {C_ev M ε u n_r : ℝ} (hC_ev : 0 < C_ev) (hn2 : 2 ≤ n_r) (hu_pos : 0 < u)
    (hu_le_n : u ≤ n_r) (hε_pos : 0 < ε)
    (hM_abs : (ε + Real.log 5 / Real.log 2) / C_ev ≤ M) (hMu : M * Real.log n_r ≤ u) :
    Real.exp (-C_ev * u) ≤ (1 / 5 : ℝ) * (n_r * u) ^ (-(ε / 2)) := by
  have hn_pos : 0 < n_r := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_ge2 : Real.log 2 ≤ Real.log n_r := Real.log_le_log (by norm_num) hn2
  have hlog_ge0 : 0 ≤ Real.log n_r := hlog2_pos.le.trans hlog_ge2
  have hnu_pos : 0 < n_r * u := mul_pos hn_pos hu_pos
  have hnu_rpow_le : (n_r * u) ^ (ε / 2) ≤ n_r ^ ε := by
    have hnu_le : n_r * u ≤ n_r ^ 2 := by
      rw [sq]
      exact mul_le_mul_of_nonneg_left hu_le_n hn_pos.le
    calc
      (n_r * u) ^ (ε / 2) ≤ (n_r ^ 2) ^ (ε / 2) :=
          Real.rpow_le_rpow hnu_pos.le hnu_le (by linarith)
      _ = n_r ^ (2 * (ε / 2)) := by
          rw [show n_r ^ 2 = n_r ^ (2 : ℝ) by norm_num, ← Real.rpow_mul hn_pos.le]
      _ = n_r ^ ε := by ring_nf
  have harg : Real.log 5 + ε * Real.log n_r ≤ C_ev * u := by
    have h1 : ε + Real.log 5 / Real.log 2 ≤ C_ev * M :=
      (div_le_iff₀ hC_ev).mp hM_abs |>.trans_eq (mul_comm M C_ev)
    have h2 : C_ev * (M * Real.log n_r) ≤ C_ev * u :=
      mul_le_mul_of_nonneg_left hMu hC_ev.le
    have h3 : (ε + Real.log 5 / Real.log 2) * Real.log n_r ≤ C_ev * u := by
      calc
        (ε + Real.log 5 / Real.log 2) * Real.log n_r
          ≤ (C_ev * M) * Real.log n_r := mul_le_mul_of_nonneg_right h1 hlog_ge0
        _ = C_ev * (M * Real.log n_r) := by ring
        _ ≤ C_ev * u := h2
    have hlog5 : Real.log 5 ≤ (Real.log 5 / Real.log 2) * Real.log n_r := by
      calc
        Real.log 5 = (Real.log 5 / Real.log 2) * Real.log 2 := by field_simp [hlog2_pos.ne']
        _ ≤ (Real.log 5 / Real.log 2) * Real.log n_r :=
            mul_le_mul_of_nonneg_left hlog_ge2
              (div_nonneg (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 5)) hlog2_pos.le)
    calc
      Real.log 5 + ε * Real.log n_r
        ≤ (Real.log 5 / Real.log 2) * Real.log n_r + ε * Real.log n_r := by gcongr
      _ = (ε + Real.log 5 / Real.log 2) * Real.log n_r := by ring
      _ ≤ C_ev * u := h3
  have h5_le : (5 : ℝ) * (n_r * u) ^ (ε / 2) ≤ Real.exp (C_ev * u) := by
    have h5_exp : (5 : ℝ) * n_r ^ ε = Real.exp (Real.log 5 + ε * Real.log n_r) := by
      rw [Real.exp_add, Real.exp_log (by norm_num), Real.rpow_def_of_pos hn_pos, mul_comm ε]
    calc
      (5 : ℝ) * (n_r * u) ^ (ε / 2) ≤ (5 : ℝ) * n_r ^ ε :=
          mul_le_mul_of_nonneg_left hnu_rpow_le (by norm_num)
      _ = Real.exp (Real.log 5 + ε * Real.log n_r) := h5_exp
      _ ≤ Real.exp (C_ev * u) := Real.exp_le_exp.mpr harg
  rw [neg_mul]
  exact exp_neg_le_fifth_rpow hnu_pos h5_le

private lemma expectation_upper_of_threshold
    {ε₁ ε₂ C x₀ s : ℝ} (hε₁ : 0 < ε₁) (hε₂ : ε₁ ≤ ε₂) (hC : 0 < C) (hs : 2 < s)
    {μW : Measure ℝ} [IsProbabilityMeasure μW] (hpos : ∀ᵐ w ∂μW, 0 < w)
    (hreg : IsTailRegular μW C x₀ s)
    {n : ℕ} (hn_pos : (0 : ℝ) < (n : ℝ))
    {μX : Measure Point2} (hX : HasBoundedSquareDensity μX ε₁ ε₂)
    {r p : ℝ}
    (htail : ∀ j : ℕ, 1 ≤ j →
      μW.real (Set.Ici (2 * (j : ℝ) * weightQuantile μW ((n : ℝ) * r ^ 2 * p))) ≤
        C / ((j : ℝ) ^ s * ((n : ℝ) * r ^ 2 * p)))
    (hu_ge2 : 2 ≤ (n : ℝ) * r ^ 2 * p)
    (hnei_bound :
      (n : ℝ) ^ 2 * (brggMeasure n p μX μW).real (eventNei r p ε₁ ε₂)ᶜ ≤ (n : ℝ))
    {γ₂ : ℝ}
    (hK_le : 2 + (4 * ε₂ * (4 * C / (1 - 2 / (2 : ℝ) ^ s)) +
      (2 + (4 * C / (1 - 2 / (2 : ℝ) ^ s)) / 2)) ≤ γ₂) :
    ∫ ω, maxTreeWeight r ω ∂(brggMeasure n p μX μW) ≤
      γ₂ * (n : ℝ) * weightQuantile μW ((n : ℝ) * r ^ 2 * p) := by
  classical
  have hprobX : IsProbabilityMeasure μX := hX.isProb
  let P := brggMeasure n p μX μW
  let y_n : ℝ := weightQuantile μW ((n : ℝ) * r ^ 2 * p)
  have hy_pos : 0 < y_n := weightQuantile_pos_of_one_lt μW hpos (by linarith)
  have hint1 : Integrable (fun w : ℝ ↦ w ^ 1) μW :=
    (hreg.integrable_id hpos hs).congr (ae_of_all _ fun w ↦ (pow_one w).symm)
  have hsplit1 := integral_edge_split_pow_le_of_threshold hε₁ hε₂ hC hpos hX
    htail hu_ge2 hnei_bound 1 (by norm_num; linarith) hint1
  norm_num only [pow_one] at hsplit1
  have hae_pos : ∀ᵐ ω ∂P, ∀ e : EdgeIdx n, 0 ≤ ω.2.2 e := by
    rw [ae_all_iff]
    intro e
    have hpos_e : ∀ᵐ ω ∂P, 0 < ω.2.2 e := by
      rw [ae_iff]
      change P {ω : BRGGSample n | ω.2.2 e ∈ (Set.Ioi (0 : ℝ))ᶜ} = 0
      rw [← measureReal_eq_zero_iff (measure_ne_top P _)]
      exact measureReal_weight_not_pos_eq_zero hpos e
    exact hpos_e.mono fun _ h ↦ h.le
  have hint_sum : Integrable (fun ω : BRGGSample n ↦
      let _ := Classical.decRel (brggGraph r ω.1 ω.2.1).Adj
      ∑ e : EdgeIdx n,
        if e.1 ∈ (brggGraph r ω.1 ω.2.1).edgeSet ∧ 2 * y_n ≤ ω.2.2 e then ω.2.2 e else 0) P := by
    refine MeasureTheory.integrable_finsetSum Finset.univ fun e _ ↦ ?_
    have mp := measurePreserving_prodAssoc_brggMeasure n p μX μW
    rw [brggWMeasure_def] at mp
    have mp_e := (MeasureTheory.measurePreserving_eval (fun _ : EdgeIdx n ↦ μW) e).comp
      ((MeasureTheory.measurePreserving_snd).comp mp)
    have hint_e : Integrable (fun ω : BRGGSample n ↦ ω.2.2 e) P :=
      (mp_e.integrable_comp (hreg.integrable_id hpos hs).aestronglyMeasurable).mpr
        (hreg.integrable_id hpos hs)
    have hw : Measurable fun ω : BRGGSample n ↦ ω.2.2 e :=
      (measurable_pi_apply e).comp (measurable_snd.comp measurable_snd)
    have hset : MeasurableSet
        {ω : BRGGSample n | e.1 ∈ (brggGraph r ω.1 ω.2.1).edgeSet ∧ 2 * y_n ≤ ω.2.2 e} :=
      (measurableSet_mem_brggGraph_edgeSet r e).inter (measurableSet_le measurable_const hw)
    have heq : (fun ω : BRGGSample n ↦ let _ := Classical.decRel (brggGraph r ω.1 ω.2.1).Adj
        if e.1 ∈ (brggGraph r ω.1 ω.2.1).edgeSet ∧ 2 * y_n ≤ ω.2.2 e then ω.2.2 e else 0) =
        fun ω ↦ if e.1 ∈ (brggGraph r ω.1 ω.2.1).edgeSet ∧ 2 * y_n ≤ ω.2.2 e
        then ω.2.2 e else 0 :=
      funext fun ω ↦ by
        by_cases h1 : e.1 ∈ (brggGraph r ω.1 ω.2.1).edgeSet <;>
          by_cases h2 : 2 * y_n ≤ ω.2.2 e <;> simp [h1, h2]
    have hm_ite : Measurable fun ω : BRGGSample n ↦
        let _ := Classical.decRel (brggGraph r ω.1 ω.2.1).Adj
        if e.1 ∈ (brggGraph r ω.1 ω.2.1).edgeSet ∧ 2 * y_n ≤ ω.2.2 e then ω.2.2 e else 0 := by
      rw [heq]
      exact Measurable.ite hset hw measurable_const
    refine hint_e.mono hm_ite.aestronglyMeasurable ?_
    filter_upwards [hae_pos] with ω hW
    split_ifs <;> simp [abs_of_nonneg (hW e), hW e]
  have hint_rhs : Integrable (fun ω : BRGGSample n ↦ 2 * (n : ℝ) * y_n +
      let _ := Classical.decRel (brggGraph r ω.1 ω.2.1).Adj
      ∑ e : EdgeIdx n,
        if e.1 ∈ (brggGraph r ω.1 ω.2.1).edgeSet ∧ 2 * y_n ≤ ω.2.2 e then ω.2.2 e else 0) P :=
    (integrable_const _).add hint_sum
  have htau_int := integrable_maxTreeWeight (n := n) (p := p) (r := r) (μX := μX) (μW := μW)
    hpos (hreg.integrable_id hpos hs)
  have hle_ae : ∀ᵐ ω ∂P, maxTreeWeight r ω ≤ 2 * (n : ℝ) * y_n +
      let _ := Classical.decRel (brggGraph r ω.1 ω.2.1).Adj
      ∑ e : EdgeIdx n,
        if e.1 ∈ (brggGraph r ω.1 ω.2.1).edgeSet ∧ 2 * y_n ≤ ω.2.2 e then ω.2.2 e else 0 :=
    hae_pos.mono fun ω hW ↦ maxTreeWeight_le_two_mul_add_sum_heavy hW hy_pos.le
  have hint_le := integral_mono_ae htau_int hint_rhs hle_ae
  rw [integral_add (integrable_const _) hint_sum, integral_const, smul_eq_mul,
    probReal_univ, one_mul] at hint_le
  have hK_bound : (2 + (4 * ε₂ * (4 * C / (1 - 2 / (2 : ℝ) ^ s)) +
      (2 + (4 * C / (1 - 2 / (2 : ℝ) ^ s)) / 2))) * (n : ℝ) * y_n ≤ γ₂ * (n : ℝ) * y_n :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK_le hn_pos.le) hy_pos.le
  linarith [hint_le, hsplit1, hK_bound]

private lemma measureReal_low_bad_le
    {ε₁ ε₂ C s : ℝ} (hε₁ : 0 < ε₁) (hε₂ : ε₁ ≤ ε₂) (hC : 0 < C) (hs : 2 < s)
    {μW : Measure ℝ} [IsProbabilityMeasure μW]
    {n : ℕ} (hn3 : 3 ≤ n) (hn_pos : (0 : ℝ) < (n : ℝ))
    {μX : Measure Point2} (hX : HasBoundedSquareDensity μX ε₁ ε₂)
    {r p : ℝ}
    (htail : ∀ j : ℕ, 1 ≤ j →
      μW.real (Set.Ici (2 * (j : ℝ) * weightQuantile μW ((n : ℝ) * r ^ 2 * p))) ≤
        C / ((j : ℝ) ^ s * ((n : ℝ) * r ^ 2 * p)))
    (hu_pos : 0 < (n : ℝ) * r ^ 2 * p) (hr2p_le1 : r ^ 2 * p ≤ 1)
    (hlog_low :
      3 * (Real.log 5 / Real.log 2 + 1 + (s - 2) / 4) / (C * ε₂) ≤ Real.log (n : ℝ)) :
    let u := (n : ℝ) * r ^ 2 * p
    let y_n := weightQuantile μW u
    let w_n := Nat.floor (((n : ℝ) / (Real.log (n : ℝ)) ^ 2) ^ (1 / s))
    let ε := (s - 2) / 4
    let γ₃ := ε / 2
    (brggMeasure n p μX μW).real
      (eventNei r p ε₁ ε₂ ∩ {ω | ∃ j ∈ Finset.Icc 1 w_n,
        6 * C * ε₂ * (n : ℝ) / (j : ℝ) ^ s < (badEdgeCount r y_n j ω : ℝ)}) ≤
      (1 / 5 : ℝ) * ((n : ℝ) * u) ^ (-γ₃) := by
  intro u y_n w_n ε γ₃
  classical
  have hprobX : IsProbabilityMeasure μX := hX.isProb
  have hε₂_pos : 0 < ε₂ := hε₁.trans_le hε₂
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
  have hlog_ge2 : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) hn_ge2
  have hlog3 : 1 < Real.log (n : ℝ) := by
    rw [Real.lt_log_iff_exp_lt hn_pos]
    have hexp3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    exact hexp3.trans_le (by exact_mod_cast hn3)
  let B : Set (BRGGSample n) := eventNei r p ε₁ ε₂ ∩
    {ω | ∃ j ∈ Finset.Icc 1 w_n,
      6 * C * ε₂ * (n : ℝ) / (j : ℝ) ^ s < (badEdgeCount r y_n j ω : ℝ)}
  have hBm : MeasurableSet B := by
    refine (measurableSet_eventNei n r p ε₁ ε₂).inter ?_
    have heq : {ω : BRGGSample n | ∃ j ∈ Finset.Icc 1 w_n,
        6 * C * ε₂ * (n : ℝ) / (j : ℝ) ^ s < (badEdgeCount r y_n j ω : ℝ)} =
        ⋃ j ∈ Finset.Icc 1 w_n, {ω : BRGGSample n |
          6 * C * ε₂ * (n : ℝ) / (j : ℝ) ^ s < (badEdgeCount r y_n j ω : ℝ)} := by
      ext ω; simp
    rw [heq]
    refine Finset.measurableSet_biUnion _ fun j _ ↦ ?_
    exact measurableSet_lt measurable_const
      (measurable_from_top.comp (measurable_badEdgeCount n r y_n j))
  have hslice : (brggMeasure n p μX μW).real B ≤
      (n : ℝ) * Real.exp (-(C * ε₂ / 3) * (Real.log (n : ℝ)) ^ 2) := by
    refine measureReal_inter_eventNei_le_of_slice hBm Set.inter_subset_left (by positivity) ?_
    intro X Z hXZ
    let S_G : Finset (EdgeIdx n) :=
      Finset.univ.filter fun e : EdgeIdx n ↦ e.1 ∈ (brggGraph r X Z).edgeSet
    have hS_card : (S_G.card : ℝ) ≤ 4 * ε₂ * (n : ℝ) * u :=
      (card_edgeSet_filter_le_of_mem_eventNeiXZ hXZ).trans_eq (by dsimp [u]; ring)
    have hsub_W : {W : EdgeIdx n → ℝ | (X, Z, W) ∈ B} ⊆
        ⋃ j ∈ Finset.Icc 1 w_n, {W : EdgeIdx n → ℝ |
          6 * C * ε₂ * (n : ℝ) / (j : ℝ) ^ s ≤ (badEdgeCount r y_n j (X, Z, W) : ℝ)} := by
      rintro W ⟨_, j, hj, hlt⟩
      exact Set.mem_biUnion hj hlt.le
    have hj_bound : ∀ j ∈ Finset.Icc 1 w_n,
        (brggWMeasure n μW).real {W : EdgeIdx n → ℝ |
          6 * C * ε₂ * (n : ℝ) / (j : ℝ) ^ s ≤ (badEdgeCount r y_n j (X, Z, W) : ℝ)} ≤
          Real.exp (-(C * ε₂ / 3) * (Real.log (n : ℝ)) ^ 2) := by
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hjw : j ≤ w_n := (Finset.mem_Icc.mp hj).2
      have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
      let A_j : Set ℝ := Set.Ico (2 * (j : ℝ) * y_n) (2 * ((j : ℝ) + 1) * y_n)
      let I_j : EdgeIdx n → (EdgeIdx n → ℝ) → ℝ := fun e W ↦ A_j.indicator (fun _ ↦ (1 : ℝ)) (W e)
      have h_indep : iIndepFun I_j (brggWMeasure n μW) := by
        rw [brggWMeasure_def]
        exact iIndepFun_pi fun _ ↦ (measurable_one.indicator measurableSet_Ico).aemeasurable
      have hI_m : ∀ e ∈ S_G, Measurable (I_j e) := fun e _ ↦
        (measurable_one.indicator measurableSet_Ico).comp (measurable_pi_apply e)
      have h01 : ∀ e ∈ S_G, ∀ᵐ W ∂brggWMeasure n μW, I_j e W ∈ Set.Icc (0 : ℝ) 1 :=
        fun e _ ↦ ae_of_all _ fun W ↦ by by_cases h : W e ∈ A_j <;> simp [I_j, h]
      let q_j : ℝ := C / ((j : ℝ) ^ s * u)
      have hmean : ∀ e ∈ S_G, ∫ W, I_j e W ∂brggWMeasure n μW ≤ q_j := by
        intro e _
        have mp_e := MeasureTheory.measurePreserving_eval (fun _ : EdgeIdx n ↦ μW) e
        have hgm : Measurable fun w : ℝ ↦ A_j.indicator (fun _ ↦ (1 : ℝ)) w :=
          measurable_one.indicator measurableSet_Ico
        have hint_eq : ∫ W, I_j e W ∂brggWMeasure n μW = μW.real A_j := by
          change ∫ W, (fun w : ℝ ↦ A_j.indicator (fun _ ↦ (1 : ℝ)) w) (W e)
            ∂brggWMeasure n μW = μW.real A_j
          rw [brggWMeasure_def, ← integral_map (measurable_pi_apply e).aemeasurable
            hgm.aestronglyMeasurable, mp_e.map_eq, integral_indicator_const (1 : ℝ)
            measurableSet_Ico, smul_eq_mul, mul_one]
        rw [hint_eq]
        have hsub_A : A_j ⊆ Set.Ici (2 * (j : ℝ) * y_n) := fun _ hw ↦ hw.1
        exact (measureReal_mono hsub_A (measure_ne_top μW _)).trans (htail j hj1)
      let μ_hi : ℝ := 4 * C * ε₂ * (n : ℝ) / (j : ℝ) ^ s
      have hμ_le : (S_G.card : ℝ) * q_j ≤ μ_hi := by
        have hu_ne : u ≠ 0 := hu_pos.ne'
        calc
          (S_G.card : ℝ) * q_j ≤ (4 * ε₂ * (n : ℝ) * u) * (C / ((j : ℝ) ^ s * u)) :=
              mul_le_mul_of_nonneg_right hS_card (by positivity)
          _ = μ_hi := by dsimp [μ_hi]; field_simp [hu_ne]
      have hchern := iIndepFun.measureReal_sum_ge_three_halves_le_exp h_indep hI_m h01 hmean hμ_le
      have hset_eq : {W : EdgeIdx n → ℝ |
          6 * C * ε₂ * (n : ℝ) / (j : ℝ) ^ s ≤ (badEdgeCount r y_n j (X, Z, W) : ℝ)} =
          {W : EdgeIdx n → ℝ | (3 / 2 : ℝ) * μ_hi ≤ ∑ e ∈ S_G, I_j e W} := by
        ext W
        have h32 : (3 / 2 : ℝ) * μ_hi = 6 * C * ε₂ * (n : ℝ) / (j : ℝ) ^ s := by
          dsimp [μ_hi]; ring
        have hsum_eq : (badEdgeCount r y_n j (X, Z, W) : ℝ) = ∑ e ∈ S_G, I_j e W := by
          rw [badEdgeCount_def, Finset.card_filter, Nat.cast_sum]
          rw [show ∑ e ∈ S_G, I_j e W = ∑ e : EdgeIdx n, if e ∈ S_G then I_j e W else 0 from by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]]
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          by_cases he : e.1 ∈ (brggGraph r X Z).edgeSet <;> by_cases hmem : W e ∈ A_j
          · have hmem' : 2 * (j : ℝ) * y_n ≤ W e ∧ W e < 2 * ((j : ℝ) + 1) * y_n := hmem
            simp [S_G, I_j, he, hmem, hmem']
          · have hnmem : ¬(2 * (j : ℝ) * y_n ≤ W e ∧ W e < 2 * ((j : ℝ) + 1) * y_n) := hmem
            simp [S_G, I_j, he, hmem, hnmem]
          · simp [S_G, I_j, he]
          · simp [S_G, I_j, he]
        simp only [Set.mem_ofPred_eq]
        rw [h32, hsum_eq]
      rw [hset_eq]
      refine hchern.trans (Real.exp_le_exp.mpr ?_)
      have hj_rpow : (j : ℝ) ^ s ≤ (n : ℝ) / (Real.log (n : ℝ)) ^ 2 := by
        have hj_le_w : (j : ℝ) ≤ (w_n : ℝ) := by exact_mod_cast hjw
        have hw_le : (w_n : ℝ) ≤ ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) ^ (1 / s) :=
          Nat.floor_le (by positivity)
        have hpow := Real.rpow_le_rpow hj_pos.le (hj_le_w.trans hw_le) (by linarith : 0 ≤ s)
        rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith : s ≠ 0),
          Real.rpow_one] at hpow
      have hlog2_le : (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) / (j : ℝ) ^ s := by
        rw [le_div_iff₀ (Real.rpow_pos_of_pos hj_pos s)]
        have h := mul_le_mul_of_nonneg_left hj_rpow (sq_nonneg (Real.log (n : ℝ)))
        rwa [mul_div_cancel₀ _ (pow_ne_zero 2 (by linarith : Real.log (n : ℝ) ≠ 0))] at h
      have h1 : (C * ε₂ / 3) * (Real.log (n : ℝ)) ^ 2 ≤ μ_hi / 12 := by
        have := mul_le_mul_of_nonneg_left hlog2_le (by positivity : 0 ≤ C * ε₂ / 3)
        dsimp [μ_hi]
        linarith [show (C * ε₂ / 3) * ((n : ℝ) / (j : ℝ) ^ s) =
          (4 * C * ε₂ * (n : ℝ) / (j : ℝ) ^ s) / 12 by ring]
      linarith
    have hcard_wn : ((Finset.Icc 1 w_n).card : ℝ) ≤ (n : ℝ) := by
      rw [Nat.card_Icc]
      have h1 : w_n + 1 - 1 = w_n := by omega
      rw [h1]
      have hw_le1 : (w_n : ℝ) ≤ ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) ^ (1 / s) :=
        Nat.floor_le (by positivity)
      have hw_le2 : ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) ^ (1 / s) ≤ (n : ℝ) ^ (1 / s) :=
        Real.rpow_le_rpow (by positivity) (div_le_self hn_pos.le (by nlinarith)) (by positivity)
      have hw_le3 : (n : ℝ) ^ (1 / s) ≤ (n : ℝ) := by
        calc
          (n : ℝ) ^ (1 / s) ≤ (n : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith)
                (by rw [div_le_one (by linarith)]; linarith)
          _ = (n : ℝ) := Real.rpow_one _
      exact hw_le1.trans (hw_le2.trans hw_le3)
    calc
      (brggWMeasure n μW).real {W : EdgeIdx n → ℝ | (X, Z, W) ∈ B}
        ≤ (brggWMeasure n μW).real (⋃ j ∈ Finset.Icc 1 w_n, {W : EdgeIdx n → ℝ |
            6 * C * ε₂ * (n : ℝ) / (j : ℝ) ^ s ≤ (badEdgeCount r y_n j (X, Z, W) : ℝ)}) :=
            measureReal_mono hsub_W (measure_ne_top _ _)
      _ ≤ ∑ j ∈ Finset.Icc 1 w_n, (brggWMeasure n μW).real {W : EdgeIdx n → ℝ |
            6 * C * ε₂ * (n : ℝ) / (j : ℝ) ^ s ≤ (badEdgeCount r y_n j (X, Z, W) : ℝ)} :=
            measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _j ∈ Finset.Icc 1 w_n, Real.exp (-(C * ε₂ / 3) * (Real.log (n : ℝ)) ^ 2) :=
          Finset.sum_le_sum hj_bound
      _ = ((Finset.Icc 1 w_n).card : ℝ) * Real.exp (-(C * ε₂ / 3) * (Real.log (n : ℝ)) ^ 2) := by
          simp [nsmul_eq_mul]
      _ ≤ (n : ℝ) * Real.exp (-(C * ε₂ / 3) * (Real.log (n : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_right hcard_wn (Real.exp_nonneg _)
  have hu_le_n : u ≤ (n : ℝ) := by
    have : (n : ℝ) * (r ^ 2 * p) ≤ (n : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left hr2p_le1 hn_pos.le
    dsimp [u]; linarith
  have hnu_pos : 0 < (n : ℝ) * u := by positivity
  have hnu_rpow_le : ((n : ℝ) * u) ^ γ₃ ≤ (n : ℝ) ^ ε := by
    calc
      ((n : ℝ) * u) ^ γ₃ ≤ ((n : ℝ) ^ 2) ^ γ₃ :=
          Real.rpow_le_rpow hnu_pos.le (by nlinarith) (by dsimp [γ₃, ε]; linarith)
      _ = (n : ℝ) ^ (2 * γ₃) := by
          rw [show (n : ℝ) ^ 2 = (n : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul hn_pos.le]
      _ = (n : ℝ) ^ ε := by dsimp [γ₃]; ring_nf
  have hlog5_le : Real.log 5 ≤ (Real.log 5 / Real.log 2) * Real.log (n : ℝ) := by
    calc
      Real.log 5 = (Real.log 5 / Real.log 2) * Real.log 2 := by field_simp [hlog2_pos.ne']
      _ ≤ (Real.log 5 / Real.log 2) * Real.log (n : ℝ) :=
          mul_le_mul_of_nonneg_left hlog_ge2
            (div_nonneg (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 5)) hlog2_pos.le)
  have h1 : Real.log 5 + (1 + ε) * Real.log (n : ℝ) ≤
      (C * ε₂ / 3) * (Real.log (n : ℝ)) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hlog_low (by positivity : 0 ≤ C * ε₂ / 3)
    have hcancel : (C * ε₂ / 3) * (3 * (Real.log 5 / Real.log 2 + 1 + (s - 2) / 4) / (C * ε₂)) =
        Real.log 5 / Real.log 2 + 1 + ε := by
      dsimp [ε]; field_simp [hC.ne', hε₂_pos.ne']
    rw [hcancel] at hmul
    have hmul2 := mul_le_mul_of_nonneg_right hmul (by linarith : 0 ≤ Real.log (n : ℝ))
    calc
      Real.log 5 + (1 + ε) * Real.log (n : ℝ)
        ≤ (Real.log 5 / Real.log 2) * Real.log (n : ℝ) + (1 + ε) * Real.log (n : ℝ) := by
            gcongr
      _ = (Real.log 5 / Real.log 2 + 1 + ε) * Real.log (n : ℝ) := by ring
      _ ≤ ((C * ε₂ / 3) * Real.log (n : ℝ)) * Real.log (n : ℝ) := hmul2
      _ = (C * ε₂ / 3) * (Real.log (n : ℝ)) ^ 2 := by ring
  have h5_n_exp : (5 : ℝ) * (n : ℝ) * ((n : ℝ) * u) ^ γ₃ ≤
      Real.exp ((C * ε₂ / 3) * (Real.log (n : ℝ)) ^ 2) := by
    have h2 : (5 : ℝ) * (n : ℝ) * ((n : ℝ) * u) ^ γ₃ ≤ (5 : ℝ) * (n : ℝ) ^ (1 + ε) := by
      have hle := mul_le_mul_of_nonneg_left hnu_rpow_le (by positivity : 0 ≤ (5 : ℝ) * (n : ℝ))
      have hpow : (n : ℝ) * (n : ℝ) ^ ε = (n : ℝ) ^ (1 + ε) := by
        rw [Real.rpow_add hn_pos, Real.rpow_one]
      linarith
    have h3 : (5 : ℝ) * (n : ℝ) ^ (1 + ε) =
        Real.exp (Real.log 5 + (1 + ε) * Real.log (n : ℝ)) := by
      rw [Real.exp_add, Real.exp_log (by norm_num), Real.rpow_def_of_pos hn_pos, mul_comm (1 + ε)]
    exact h2.trans (h3 ▸ Real.exp_le_exp.mpr h1)
  have hdiv : (n : ℝ) * Real.exp (-(C * ε₂ / 3) * (Real.log (n : ℝ)) ^ 2) ≤
      (1 / 5 : ℝ) * ((n : ℝ) * u) ^ (-γ₃) := by
    let A : ℝ := (C * ε₂ / 3) * (Real.log (n : ℝ)) ^ 2
    rw [show -(C * ε₂ / 3) * (Real.log (n : ℝ)) ^ 2 = -A by ring,
      Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos A), Real.rpow_neg hnu_pos.le]
    have h2 : (1 / 5 : ℝ) * (((n : ℝ) * u) ^ γ₃)⁻¹ * Real.exp A =
        Real.exp A / (5 * ((n : ℝ) * u) ^ γ₃) := by ring
    rw [h2, le_div_iff₀ (by positivity)]
    linarith [h5_n_exp]
  exact hslice.trans hdiv

private lemma measureReal_heavy_bad_le
    {ε₁ ε₂ C s : ℝ} (hε₁ : 0 < ε₁) (hε₂ : ε₁ ≤ ε₂) (hC : 0 < C) (hs : 2 < s)
    {μW : Measure ℝ} [IsProbabilityMeasure μW]
    {n : ℕ} (hn3 : 3 ≤ n) (hn_pos : (0 : ℝ) < (n : ℝ))
    {μX : Measure Point2} (hX : HasBoundedSquareDensity μX ε₁ ε₂)
    {r p : ℝ}
    (htail : ∀ j : ℕ, 1 ≤ j →
      μW.real (Set.Ici (2 * (j : ℝ) * weightQuantile μW ((n : ℝ) * r ^ 2 * p))) ≤
        C / ((j : ℝ) ^ s * ((n : ℝ) * r ^ 2 * p)))
    (hu_pos : 0 < (n : ℝ) * r ^ 2 * p) (hr2p_le1 : r ^ 2 * p ≤ 1)
    (hlog_heavy : (Real.log 5 / Real.log 2 + (s - 2) / 4) / 2 ≤ Real.log (n : ℝ)) :
    let u := (n : ℝ) * r ^ 2 * p
    let y_n := weightQuantile μW u
    let w_n := Nat.floor (((n : ℝ) / (Real.log (n : ℝ)) ^ 2) ^ (1 / s))
    let ε := (s - 2) / 4
    let γ₃ := ε / 2
    (brggMeasure n p μX μW).real
      (eventNei r p ε₁ ε₂ ∩ {ω | (8 * C * ε₂ + 2) * (Real.log (n : ℝ)) ^ 3 <
        (heavyEdgeCount r (2 * ((w_n : ℝ) + 1) * y_n) ω : ℝ)}) ≤
      (1 / 5 : ℝ) * ((n : ℝ) * u) ^ (-γ₃) := by
  intro u y_n w_n ε γ₃
  classical
  have hprobX : IsProbabilityMeasure μX := hX.isProb
  have hε₂_pos : 0 < ε₂ := hε₁.trans_le hε₂
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
  have hlog_ge2 : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) hn_ge2
  have hlog3 : 1 < Real.log (n : ℝ) := by
    rw [Real.lt_log_iff_exp_lt hn_pos]
    have hexp3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    exact hexp3.trans_le (by exact_mod_cast hn3)
  let thresh : ℝ := 2 * ((w_n : ℝ) + 1) * y_n
  let B : Set (BRGGSample n) := eventNei r p ε₁ ε₂ ∩
    {ω | (8 * C * ε₂ + 2) * (Real.log (n : ℝ)) ^ 3 < (heavyEdgeCount r thresh ω : ℝ)}
  have hBm : MeasurableSet B :=
    (measurableSet_eventNei n r p ε₁ ε₂).inter
      (measurableSet_lt measurable_const
        (measurable_from_top.comp (measurable_heavyEdgeCount n r thresh)))
  have hslice : (brggMeasure n p μX μW).real B ≤ Real.exp (-2 * (Real.log (n : ℝ)) ^ 3) := by
    refine measureReal_inter_eventNei_le_of_slice hBm Set.inter_subset_left (by positivity) ?_
    intro X Z hXZ
    let S_G : Finset (EdgeIdx n) :=
      Finset.univ.filter fun e : EdgeIdx n ↦ e.1 ∈ (brggGraph r X Z).edgeSet
    have hS_card : (S_G.card : ℝ) ≤ 4 * ε₂ * (n : ℝ) * u :=
      (card_edgeSet_filter_le_of_mem_eventNeiXZ hXZ).trans_eq (by dsimp [u]; ring)
    let I_h : EdgeIdx n → (EdgeIdx n → ℝ) → ℝ :=
      fun e W ↦ (Set.Ici thresh).indicator (fun _ ↦ (1 : ℝ)) (W e)
    have h_indep : iIndepFun I_h (brggWMeasure n μW) := by
      rw [brggWMeasure_def]
      exact iIndepFun_pi fun _ ↦ (measurable_one.indicator measurableSet_Ici).aemeasurable
    have hI_m : ∀ e ∈ S_G, Measurable (I_h e) := fun e _ ↦
      (measurable_one.indicator measurableSet_Ici).comp (measurable_pi_apply e)
    have h01 : ∀ e ∈ S_G, ∀ᵐ W ∂brggWMeasure n μW, I_h e W ∈ Set.Icc (0 : ℝ) 1 :=
      fun e _ ↦ ae_of_all _ fun W ↦ by by_cases h : W e ∈ Set.Ici thresh <;> simp [I_h, h]
    let q_h : ℝ := C * (Real.log (n : ℝ)) ^ 2 / ((n : ℝ) * u)
    have hmean : ∀ e ∈ S_G, ∫ W, I_h e W ∂brggWMeasure n μW ≤ q_h := by
      intro e _
      have mp_e := MeasureTheory.measurePreserving_eval (fun _ : EdgeIdx n ↦ μW) e
      have hgm : Measurable fun w : ℝ ↦ (Set.Ici thresh).indicator (fun _ ↦ (1 : ℝ)) w :=
        measurable_one.indicator measurableSet_Ici
      have hint_eq : ∫ W, I_h e W ∂brggWMeasure n μW = μW.real (Set.Ici thresh) := by
        change ∫ W, (fun w : ℝ ↦ (Set.Ici thresh).indicator (fun _ ↦ (1 : ℝ)) w) (W e)
          ∂brggWMeasure n μW = μW.real (Set.Ici thresh)
        rw [brggWMeasure_def, ← integral_map (measurable_pi_apply e).aemeasurable
          hgm.aestronglyMeasurable, mp_e.map_eq, integral_indicator_const (1 : ℝ)
          measurableSet_Ici, smul_eq_mul, mul_one]
      rw [hint_eq]
      have htail_w := htail (w_n + 1) (by omega)
      have hcast : 2 * ((w_n + 1 : ℕ) : ℝ) * y_n = thresh := by
        dsimp [thresh]; push_cast; rfl
      rw [hcast] at htail_w
      have hw_rpow : (n : ℝ) / (Real.log (n : ℝ)) ^ 2 ≤ ((w_n + 1 : ℕ) : ℝ) ^ s := by
        have hlt : ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) ^ (1 / s) < ((w_n + 1 : ℕ) : ℝ) := by
          push_cast; exact Nat.lt_floor_add_one _
        have hpow := Real.rpow_le_rpow (by positivity) hlt.le (by linarith : 0 ≤ s)
        rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith : s ≠ 0),
          Real.rpow_one] at hpow
      have hdiv_le : C / (((w_n + 1 : ℕ) : ℝ) ^ s * u) ≤ q_h := by
        have heq : q_h = C / (((n : ℝ) / (Real.log (n : ℝ)) ^ 2) * u) := by
          dsimp [q_h]; field_simp [hn_pos.ne', hu_pos.ne', hlog3.ne']
        rw [heq]
        exact div_le_div_of_nonneg_left hC.le (by positivity)
          (mul_le_mul_of_nonneg_right hw_rpow hu_pos.le)
      exact htail_w.trans hdiv_le
    let k_cut : ℝ := (8 * C * ε₂ + 2) * (Real.log (n : ℝ)) ^ 3
    have hchern := iIndepFun.measureReal_sum_ge_le_exp_one h_indep hI_m h01 hmean k_cut
    have hsub_W : {W : EdgeIdx n → ℝ | (X, Z, W) ∈ B} ⊆
        {W : EdgeIdx n → ℝ | k_cut ≤ ∑ e ∈ S_G, I_h e W} := by
      intro W hW
      have hsum_eq : (heavyEdgeCount r thresh (X, Z, W) : ℝ) = ∑ e ∈ S_G, I_h e W := by
        rw [heavyEdgeCount_def, Finset.card_filter, Nat.cast_sum]
        rw [show ∑ e ∈ S_G, I_h e W = ∑ e : EdgeIdx n, if e ∈ S_G then I_h e W else 0 from by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        by_cases he : e.1 ∈ (brggGraph r X Z).edgeSet <;> by_cases hmem : W e ∈ Set.Ici thresh
        · have hmem' : thresh ≤ W e := hmem
          simp [S_G, I_h, he, hmem, hmem']
        · have hnmem : ¬thresh ≤ W e := hmem
          simp [S_G, I_h, he, hmem, hnmem]
        · simp [S_G, I_h, he]
        · simp [S_G, I_h, he]
      simp only [Set.mem_ofPred_eq] at hW ⊢
      rw [← hsum_eq]
      exact hW.2.le
    have hprod_le : (S_G.card : ℝ) * q_h * (Real.exp 1 - 1) ≤
        8 * C * ε₂ * (Real.log (n : ℝ)) ^ 3 := by
      have hexp_lt2 : Real.exp 1 - 1 < 2 := by
        have := Real.exp_one_lt_d9
        linarith
      have hexp_nn : 0 ≤ Real.exp 1 - 1 := sub_nonneg.mpr (Real.one_le_exp zero_le_one)
      have hcard_q : (S_G.card : ℝ) * q_h ≤ 4 * C * ε₂ * (Real.log (n : ℝ)) ^ 2 := by
        have hu_ne : u ≠ 0 := hu_pos.ne'
        calc
          (S_G.card : ℝ) * q_h
            ≤ (4 * ε₂ * (n : ℝ) * u) * (C * (Real.log (n : ℝ)) ^ 2 / ((n : ℝ) * u)) :=
                mul_le_mul_of_nonneg_right hS_card (by positivity)
          _ = 4 * C * ε₂ * (Real.log (n : ℝ)) ^ 2 := by
              field_simp [hn_pos.ne', hu_ne]
      have hlog_sq_cube : (Real.log (n : ℝ)) ^ 2 ≤ (Real.log (n : ℝ)) ^ 3 := by
        nlinarith [sq_nonneg (Real.log (n : ℝ))]
      calc
        (S_G.card : ℝ) * q_h * (Real.exp 1 - 1)
          ≤ (4 * C * ε₂ * (Real.log (n : ℝ)) ^ 2) * 2 :=
              mul_le_mul hcard_q hexp_lt2.le hexp_nn (by positivity)
        _ = 8 * C * ε₂ * (Real.log (n : ℝ)) ^ 2 := by ring
        _ ≤ 8 * C * ε₂ * (Real.log (n : ℝ)) ^ 3 :=
            mul_le_mul_of_nonneg_left hlog_sq_cube (by positivity)
    exact (measureReal_mono hsub_W (measure_ne_top _ _)).trans
      (hchern.trans (Real.exp_le_exp.mpr (by dsimp [k_cut]; linarith)))
  have hnu_pos : 0 < (n : ℝ) * u := by positivity
  have hu_le_n : u ≤ (n : ℝ) := by
    have : (n : ℝ) * (r ^ 2 * p) ≤ (n : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left hr2p_le1 hn_pos.le
    dsimp [u]; linarith
  have hnu_rpow_le : ((n : ℝ) * u) ^ γ₃ ≤ (n : ℝ) ^ ε := by
    calc
      ((n : ℝ) * u) ^ γ₃ ≤ ((n : ℝ) ^ 2) ^ γ₃ :=
          Real.rpow_le_rpow hnu_pos.le (by nlinarith) (by dsimp [γ₃, ε]; linarith)
      _ = (n : ℝ) ^ (2 * γ₃) := by
          rw [show (n : ℝ) ^ 2 = (n : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul hn_pos.le]
      _ = (n : ℝ) ^ ε := by dsimp [γ₃]; ring_nf
  have hlog5_le : Real.log 5 ≤ (Real.log 5 / Real.log 2) * Real.log (n : ℝ) := by
    calc
      Real.log 5 = (Real.log 5 / Real.log 2) * Real.log 2 := by field_simp [hlog2_pos.ne']
      _ ≤ (Real.log 5 / Real.log 2) * Real.log (n : ℝ) :=
          mul_le_mul_of_nonneg_left hlog_ge2
            (div_nonneg (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 5)) hlog2_pos.le)
  have h5_le_exp : (5 : ℝ) * ((n : ℝ) * u) ^ γ₃ ≤ Real.exp (2 * (Real.log (n : ℝ)) ^ 3) := by
    have h1 : (Real.log 5 / Real.log 2 + ε) * Real.log (n : ℝ) ≤ 2 * (Real.log (n : ℝ)) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_right hlog_heavy (by linarith : 0 ≤ 2 * Real.log (n : ℝ))
      calc
        (Real.log 5 / Real.log 2 + ε) * Real.log (n : ℝ)
          = ((Real.log 5 / Real.log 2 + (s - 2) / 4) / 2) * (2 * Real.log (n : ℝ)) := by
              dsimp [ε]; ring
        _ ≤ Real.log (n : ℝ) * (2 * Real.log (n : ℝ)) := hmul
        _ = 2 * (Real.log (n : ℝ)) ^ 2 := by ring
    have h2 : Real.log 5 + ε * Real.log (n : ℝ) ≤ 2 * (Real.log (n : ℝ)) ^ 3 := by
      have hsq_cube : 2 * (Real.log (n : ℝ)) ^ 2 ≤ 2 * (Real.log (n : ℝ)) ^ 3 := by
        nlinarith [sq_nonneg (Real.log (n : ℝ))]
      linarith
    have h3 : (5 : ℝ) * (n : ℝ) ^ ε = Real.exp (Real.log 5 + ε * Real.log (n : ℝ)) := by
      rw [Real.exp_add, Real.exp_log (by norm_num), Real.rpow_def_of_pos hn_pos, mul_comm ε]
    calc
      (5 : ℝ) * ((n : ℝ) * u) ^ γ₃ ≤ (5 : ℝ) * (n : ℝ) ^ ε :=
          mul_le_mul_of_nonneg_left hnu_rpow_le (by norm_num)
      _ = Real.exp (Real.log 5 + ε * Real.log (n : ℝ)) := h3
      _ ≤ Real.exp (2 * (Real.log (n : ℝ)) ^ 3) := Real.exp_le_exp.mpr h2
  rw [neg_mul] at hslice
  exact hslice.trans (exp_neg_le_fifth_rpow hnu_pos h5_le_exp)

private lemma measureReal_good_bad_le
    {ε₁ ε₂ s : ℝ} (hε₁ : 0 < ε₁) (hε₂ : ε₁ ≤ ε₂) (hs : 2 < s)
    {μW : Measure ℝ} [IsProbabilityMeasure μW] (hpos : ∀ᵐ w ∂μW, 0 < w)
    {n : ℕ} (hn2 : 2 ≤ n)
    {μX : Measure Point2} (hX : HasBoundedSquareDensity μX ε₁ ε₂)
    {r p : ℝ} (hu_ge2 : 2 ≤ (n : ℝ) * r ^ 2 * p)
    (hn_good : (20 * ε₂ + 1) ^ (2 / ((s - 2) / 4)) ≤ (n : ℝ)) :
    let u := (n : ℝ) * r ^ 2 * p
    let ε := (s - 2) / 4
    let γ₃ := ε / 2
    let z_n := weightQuantile μW (((n : ℝ) * u) ^ (1 + ε))
    (brggMeasure n p μX μW).real
      (eventNei r p ε₁ ε₂ ∩ {ω | ∃ e : EdgeIdx n,
        e.1 ∈ (brggGraph r ω.1 ω.2.1).edgeSet ∧ 2 * z_n < ω.2.2 e}) ≤
      (1 / 5 : ℝ) * ((n : ℝ) * u) ^ (-γ₃) := by
  intro u ε γ₃ z_n
  classical
  have hprobX : IsProbabilityMeasure μX := hX.isProb
  have hε₂_pos : 0 < ε₂ := hε₁.trans_le hε₂
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  have hγ₃_pos : 0 < γ₃ := by dsimp [γ₃]; linarith
  let B : Set (BRGGSample n) := eventNei r p ε₁ ε₂ ∩
    {ω | ∃ e : EdgeIdx n, e.1 ∈ (brggGraph r ω.1 ω.2.1).edgeSet ∧ 2 * z_n < ω.2.2 e}
  have hBm : MeasurableSet B := by
    refine (measurableSet_eventNei n r p ε₁ ε₂).inter ?_
    simp only [Set.ofPred_exists]
    refine MeasurableSet.iUnion fun e ↦ ?_
    have hw : Measurable fun ω : BRGGSample n ↦ ω.2.2 e :=
      (measurable_pi_apply e).comp (measurable_snd.comp measurable_snd)
    exact (measurableSet_mem_brggGraph_edgeSet r e).inter (measurableSet_lt measurable_const hw)
  have hnu_ge4 : 4 ≤ (n : ℝ) * u := by
    have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    nlinarith
  have hnu_pos : 0 < (n : ℝ) * u := by linarith
  have hzeta_gt1 : 1 < ((n : ℝ) * u) ^ (1 + ε) :=
    Real.one_lt_rpow (by linarith) (by linarith)
  have hzeta_pos : 0 < ((n : ℝ) * u) ^ (1 + ε) := zero_lt_one.trans hzeta_gt1
  have hz_pos : 0 < z_n := weightQuantile_pos_of_one_lt μW hpos hzeta_gt1
  have hz_lt : z_n < 2 * z_n := by linarith
  have hslice : (brggMeasure n p μX μW).real B ≤ 4 * ε₂ * ((n : ℝ) * u) ^ (-ε) := by
    refine measureReal_inter_eventNei_le_of_slice hBm Set.inter_subset_left (by positivity) ?_
    intro X Z hXZ
    let S_G : Finset (EdgeIdx n) :=
      Finset.univ.filter fun e : EdgeIdx n ↦ e.1 ∈ (brggGraph r X Z).edgeSet
    have hS_card : (S_G.card : ℝ) ≤ 4 * ε₂ * ((n : ℝ) * u) :=
      card_edgeSet_filter_le_of_mem_eventNeiXZ hXZ
    have hsub_W : {W : EdgeIdx n → ℝ | (X, Z, W) ∈ B} ⊆
        ⋃ e ∈ S_G, {W : EdgeIdx n → ℝ | W e ∈ Set.Ici (2 * z_n)} := by
      rintro W ⟨_, e, he, hlt⟩
      exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩) hlt.le
    have he_bound : ∀ e : EdgeIdx n,
        (brggWMeasure n μW).real {W : EdgeIdx n → ℝ | W e ∈ Set.Ici (2 * z_n)} ≤
          (((n : ℝ) * u) ^ (1 + ε))⁻¹ := by
      intro e
      have mp_e := MeasureTheory.measurePreserving_eval (fun _ : EdgeIdx n ↦ μW) e
      have heq : {W : EdgeIdx n → ℝ | W e ∈ Set.Ici (2 * z_n)} =
          Function.eval e ⁻¹' Set.Ici (2 * z_n) := rfl
      rw [heq, measureReal_def, brggWMeasure_def,
        mp_e.measure_preimage measurableSet_Ici.nullMeasurableSet, ← measureReal_def]
      exact (measureReal_Ici_lt_inv_of_gt_weightQuantile μW hzeta_pos hz_lt).le
    have hcalc : (S_G.card : ℝ) * (((n : ℝ) * u) ^ (1 + ε))⁻¹ ≤
        4 * ε₂ * ((n : ℝ) * u) ^ (-ε) := by
      calc
        (S_G.card : ℝ) * (((n : ℝ) * u) ^ (1 + ε))⁻¹
          ≤ (4 * ε₂ * ((n : ℝ) * u)) * (((n : ℝ) * u) ^ (1 + ε))⁻¹ :=
              mul_le_mul_of_nonneg_right hS_card (by positivity)
        _ = 4 * ε₂ * (((n : ℝ) * u) ^ (1 : ℝ) * ((n : ℝ) * u) ^ (-(1 + ε))) := by
              rw [Real.rpow_one, Real.rpow_neg hnu_pos.le]; ring
        _ = 4 * ε₂ * ((n : ℝ) * u) ^ (-ε) := by
              rw [← Real.rpow_add hnu_pos]
              congr 2; ring
    calc
      (brggWMeasure n μW).real {W : EdgeIdx n → ℝ | (X, Z, W) ∈ B}
        ≤ (brggWMeasure n μW).real (⋃ e ∈ S_G, {W : EdgeIdx n → ℝ | W e ∈ Set.Ici (2 * z_n)}) :=
            measureReal_mono hsub_W (measure_ne_top _ _)
      _ ≤ ∑ e ∈ S_G, (brggWMeasure n μW).real {W : EdgeIdx n → ℝ | W e ∈ Set.Ici (2 * z_n)} :=
            measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _e ∈ S_G, (((n : ℝ) * u) ^ (1 + ε))⁻¹ :=
            Finset.sum_le_sum fun e _ ↦ he_bound e
      _ = (S_G.card : ℝ) * (((n : ℝ) * u) ^ (1 + ε))⁻¹ := by simp [nsmul_eq_mul]
      _ ≤ 4 * ε₂ * ((n : ℝ) * u) ^ (-ε) := hcalc
  have h20_le : 20 * ε₂ ≤ ((n : ℝ) * u) ^ γ₃ := by
    have h1 : (20 * ε₂ + 1) ^ (1 / γ₃) ≤ (n : ℝ) * u := by
      have hs2 : s - 2 ≠ 0 := by linarith
      have hpow_eq : (2 / ((s - 2) / 4) : ℝ) = 1 / γ₃ := by dsimp [γ₃, ε]; field_simp
      rw [hpow_eq] at hn_good
      exact hn_good.trans (by nlinarith)
    have hpow := Real.rpow_le_rpow (by positivity) h1 hγ₃_pos.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hγ₃_pos.ne', Real.rpow_one] at hpow
    linarith
  have h4_le : 4 * ε₂ * ((n : ℝ) * u) ^ (-γ₃) ≤ 1 / 5 := by
    rw [Real.rpow_neg hnu_pos.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hnu_pos γ₃)]
    linarith
  have hsplit_rpow : ((n : ℝ) * u) ^ (-ε) = ((n : ℝ) * u) ^ (-γ₃) * ((n : ℝ) * u) ^ (-γ₃) := by
    rw [← Real.rpow_add hnu_pos]
    congr 1; dsimp [γ₃]; ring
  calc
    (brggMeasure n p μX μW).real B ≤ 4 * ε₂ * ((n : ℝ) * u) ^ (-ε) := hslice
    _ = (4 * ε₂ * ((n : ℝ) * u) ^ (-γ₃)) * ((n : ℝ) * u) ^ (-γ₃) := by
        rw [hsplit_rpow]; ring
    _ ≤ (1 / 5 : ℝ) * ((n : ℝ) * u) ^ (-γ₃) :=
        mul_le_mul_of_nonneg_right h4_le (Real.rpow_nonneg hnu_pos.le _)

private lemma maxTreeWeight_le_of_good
    {ε₂ C s γ₂ : ℝ} (hε₂_nn : 0 ≤ ε₂) (hC : 0 < C) (hs : 2 < s)
    {n : ℕ} (hn1 : 1 ≤ n) (hn_pos : (0 : ℝ) < (n : ℝ))
    {r y_n z_n : ℝ} {ω : BRGGSample n}
    (hy_pos : 0 < y_n) (hz_nn : 0 ≤ z_n) (hW : ∀ e : EdgeIdx n, 0 ≤ ω.2.2 e) (w_n : ℕ)
    (hlow : ∀ j ∈ Finset.Icc 1 w_n,
      (badEdgeCount r y_n j ω : ℝ) ≤ 6 * C * ε₂ * (n : ℝ) / (j : ℝ) ^ s)
    (hheavy : (heavyEdgeCount r (2 * ((w_n : ℝ) + 1) * y_n) ω : ℝ) ≤
      (8 * C * ε₂ + 2) * (Real.log (n : ℝ)) ^ 3)
    (hz : ∀ e : EdgeIdx n, e.1 ∈ (brggGraph r ω.1 ω.2.1).edgeSet → ω.2.2 e ≤ 2 * z_n)
    (hz_le_q : z_n ≤ (3 / 2 : ℝ) * ((C + 1) ^ (1 / s) + 1) *
      (n : ℝ) ^ ((1 + 2 * ((s - 2) / 4)) / s) * y_n)
    (hK_dev_le : 2 + 24 * C * ε₂ * (∑' j : ℕ, ((j : ℝ) ^ (s - 1))⁻¹) +
      2 * (8 * C * ε₂ + 2) *
        ((3 / 2 : ℝ) * ((C + 1) ^ (1 / s) + 1) * 216) ≤ γ₂) :
    maxTreeWeight r ω ≤ γ₂ * (n : ℝ) * y_n := by
  let ε : ℝ := (s - 2) / 4
  let ζ_sum : ℝ := ∑' j : ℕ, ((j : ℝ) ^ (s - 1))⁻¹
  have hsumm : Summable (fun j : ℕ ↦ ((j : ℝ) ^ (s - 1))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by linarith)
  have hbin := maxTreeWeight_le_binned_sum hW hy_pos.le hz w_n
  have hsum_bad : 4 * y_n * ∑ j ∈ Finset.Icc 1 w_n, (j : ℝ) * (badEdgeCount r y_n j ω : ℝ) ≤
      24 * C * ε₂ * ζ_sum * (n : ℝ) * y_n := by
    have hterm : ∑ j ∈ Finset.Icc 1 w_n, (j : ℝ) * (badEdgeCount r y_n j ω : ℝ) ≤
        6 * C * ε₂ * (n : ℝ) * ∑ j ∈ Finset.Icc 1 w_n, ((j : ℝ) ^ (s - 1))⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
      have hle := mul_le_mul_of_nonneg_left (hlow j hj) hj_pos.le
      have hrpow : (j : ℝ) ^ s = (j : ℝ) ^ (s - 1) * (j : ℝ) := by
        calc
          (j : ℝ) ^ s = (j : ℝ) ^ ((s - 1) + 1) := by congr 1; ring
          _ = (j : ℝ) ^ (s - 1) * (j : ℝ) ^ (1 : ℝ) := Real.rpow_add hj_pos _ _
          _ = (j : ℝ) ^ (s - 1) * (j : ℝ) := by rw [Real.rpow_one]
      have heq : (j : ℝ) * (6 * C * ε₂ * (n : ℝ) / (j : ℝ) ^ s) =
          6 * C * ε₂ * (n : ℝ) * ((j : ℝ) ^ (s - 1))⁻¹ := by
        rw [hrpow]
        field_simp [hj_pos.ne']
      exact hle.trans_eq heq
    have htsum_le : ∑ j ∈ Finset.Icc 1 w_n, ((j : ℝ) ^ (s - 1))⁻¹ ≤ ζ_sum :=
      hsumm.sum_le_tsum (Finset.Icc 1 w_n) fun j _ ↦ by positivity
    calc
      4 * y_n * ∑ j ∈ Finset.Icc 1 w_n, (j : ℝ) * (badEdgeCount r y_n j ω : ℝ)
        ≤ 4 * y_n * (6 * C * ε₂ * (n : ℝ) * ζ_sum) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact hterm.trans (mul_le_mul_of_nonneg_left htsum_le (by positivity))
      _ = 24 * C * ε₂ * ζ_sum * (n : ℝ) * y_n := by ring
  have hheavy_term : 2 * z_n * (heavyEdgeCount r (2 * ((w_n : ℝ) + 1) * y_n) ω : ℝ) ≤
      2 * (8 * C * ε₂ + 2) *
        ((3 / 2 : ℝ) * ((C + 1) ^ (1 / s) + 1) * 216) * (n : ℝ) * y_n := by
    have h1 : 2 * z_n * (heavyEdgeCount r (2 * ((w_n : ℝ) + 1) * y_n) ω : ℝ) ≤
        2 * (8 * C * ε₂ + 2) * ((Real.log (n : ℝ)) ^ 3 * z_n) := by
      have := mul_le_mul_of_nonneg_left hheavy (by positivity : 0 ≤ 2 * z_n)
      linarith
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have h2 : (Real.log (n : ℝ)) ^ 3 * z_n ≤
        (Real.log (n : ℝ)) ^ 3 * ((3 / 2 : ℝ) * ((C + 1) ^ (1 / s) + 1) *
          (n : ℝ) ^ ((1 + 2 * ε) / s)) * y_n := by
      have hmul := mul_le_mul_of_nonneg_left hz_le_q (pow_nonneg (Real.log_nonneg hn_ge1) 3)
      linarith
    have h3 := mul_le_mul_of_nonneg_right (log_cube_mul_rpow_le hC hs hn1) hy_pos.le
    have h4 : 2 * (8 * C * ε₂ + 2) * ((Real.log (n : ℝ)) ^ 3 * z_n) ≤
        2 * (8 * C * ε₂ + 2) *
          (((3 / 2 : ℝ) * ((C + 1) ^ (1 / s) + 1) * 216 * (n : ℝ)) * y_n) :=
      mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity)
    linarith
  calc
    maxTreeWeight r ω
      ≤ 2 * (n : ℝ) * y_n + 24 * C * ε₂ * ζ_sum * (n : ℝ) * y_n +
          2 * (8 * C * ε₂ + 2) *
            ((3 / 2 : ℝ) * ((C + 1) ^ (1 / s) + 1) * 216) * (n : ℝ) * y_n := by
          linarith
    _ = (2 + 24 * C * ε₂ * ζ_sum + 2 * (8 * C * ε₂ + 2) *
          ((3 / 2 : ℝ) * ((C + 1) ^ (1 / s) + 1) * 216)) * (n : ℝ) * y_n := by ring
    _ ≤ γ₂ * (n : ℝ) * y_n :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK_dev_le hn_pos.le) hy_pos.le

/-- Uniform Theorem 1(b) upper deviation and expectation bounds: the constants `γ₂, γ₃ > 0`
depend only on `ε₁, ε₂, C, x₀, s` (not on `μW`), and hold for any `(C, x₀, s)`-tail-regular
positive edge-weight law `μW` once `Z₀ ≤ (n : ℝ) * r^2 * p` (`Z₀ ≥ 2` depending on `μW`). -/
theorem thm_mst_max_upper_uniform {ε₁ ε₂ C x₀ s : ℝ}
    (hε₁ : 0 < ε₁) (hε₂ : ε₁ ≤ ε₂) (hC : 0 < C) (hx₀ : 0 < x₀) (hs : 2 < s) :
    ∃ γ₂ > (0 : ℝ), ∃ γ₃ > (0 : ℝ), ∀ {μW : Measure ℝ} [IsProbabilityMeasure μW],
      (∀ᵐ w ∂μW, 0 < w) → IsTailRegular μW C x₀ s →
      ∃ Z₀ ≥ (2 : ℝ), ∀ {n : ℕ}, 2 ≤ n →
        ∀ {μX : Measure Point2}, HasBoundedSquareDensity μX ε₁ ε₂ →
        ∀ {r p : ℝ}, 0 < r → r < 1 → 0 < p → p ≤ 1 →
        ∀ {M : ℝ}, γ₂ < M → M * Real.log (n : ℝ) ≤ (n : ℝ) * r ^ 2 * p →
        Z₀ ≤ (n : ℝ) * r ^ 2 * p →
        (1 - ((n : ℝ) ^ 2 * r ^ 2 * p) ^ (-γ₃) ≤
          (brggMeasure n p μX μW).real
            {ω | (brggGraph r ω.1 ω.2.1).Connected ∧
              maxTreeWeight r ω ≤ γ₂ * (n : ℝ) * weightQuantile μW ((n : ℝ) * r ^ 2 * p)}) ∧
        (∫ ω, maxTreeWeight r ω ∂(brggMeasure n p μX μW) ≤
          γ₂ * (n : ℝ) * weightQuantile μW ((n : ℝ) * r ^ 2 * p)) := by
  classical
  have hε₂_pos : 0 < ε₂ := hε₁.trans_le hε₂
  obtain ⟨C_tot, hC_tot, M_tot, hM_tot, N_tot, htot⟩ :=
    exists_const_measureReal_compl_eventTot_le hε₁ hε₂
  obtain ⟨C_nei, hC_nei, M_nei, hM_nei, N_nei, hnei⟩ :=
    exists_const_measureReal_compl_eventNei_le hε₁
  let ε : ℝ := (s - 2) / 4
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  let γ₃ : ℝ := ε / 2
  have hγ₃_pos : 0 < γ₃ := by dsimp [γ₃]; linarith
  let ζ_sum : ℝ := ∑' j : ℕ, ((j : ℝ) ^ (s - 1))⁻¹
  let K₁ : ℝ := 4 * C / (1 - 2 / (2 : ℝ) ^ s)
  have h2_lt : (2 : ℝ) < (2 : ℝ) ^ s := by
    have h1 : (2 : ℝ) < (2 : ℝ) ^ (2 : ℝ) := by norm_num
    exact h1.trans (Real.rpow_lt_rpow_of_exponent_lt one_lt_two hs)
  have h1r1_pos : 0 < 1 - 2 / (2 : ℝ) ^ s := sub_pos.mpr ((div_lt_one (by positivity)).mpr h2_lt)
  have hK₁_pos : 0 < K₁ := by dsimp [K₁]; positivity
  let K_exp : ℝ := 2 + (4 * ε₂ * K₁ + (2 + K₁ / 2))
  let K_dev : ℝ := 2 + 24 * C * ε₂ * ζ_sum +
    2 * (8 * C * ε₂ + 2) * ((3 / 2 : ℝ) * ((C + 1) ^ (1 / s) + 1) * 216)
  let log2 : ℝ := Real.log 2
  have hlog2_pos : 0 < log2 := Real.log_pos one_lt_two
  let N_low : ℕ := Nat.ceil (Real.exp (3 * (Real.log 5 / log2 + 1 + ε) / (C * ε₂))) + 1
  let N_heavy : ℕ := Nat.ceil (Real.exp ((Real.log 5 / log2 + ε) / 2)) + 1
  let N_good : ℕ := Nat.ceil ((20 * ε₂ + 1) ^ (2 / ε)) + 1
  let N_all : ℕ := max N_tot (max N_nei (max N_low (max N_heavy (max N_good 3))))
  let M_exp : ℝ := max M_tot (max M_nei (max (2 / C_nei)
    (max ((ε + Real.log 5 / log2) / C_tot) ((ε + Real.log 5 / log2) / C_nei))))
  let γ₂ : ℝ := max (max K_exp K_dev) (max M_exp ((N_all : ℝ) / log2))
  have hγ₂_pos : 0 < γ₂ := by
    have : 0 < K_exp := by dsimp [K_exp]; positivity
    exact this.trans_le ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨γ₂, hγ₂_pos, γ₃, hγ₃_pos, ?_⟩
  intro μW _ hpos hreg
  obtain ⟨Z₀, hZ₀_ge2, hthresh⟩ := exists_quantile_threshold hC hx₀ (by linarith) hpos hreg
  refine ⟨Z₀, hZ₀_ge2, ?_⟩
  intro n hn μX hX r p hr0 hr1 hp0 hp1 M hM hnrp hu_Z₀
  have hprobX : IsProbabilityMeasure μX := hX.isProb
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog_ge2 : log2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) hn_cast
  have hr2p_lt1 : r ^ 2 * p < 1 := by nlinarith [mul_le_of_le_one_right hr0.le hr1.le]
  have hnrp_lt_n : (n : ℝ) * r ^ 2 * p < (n : ℝ) := by nlinarith
  have hM_Nall : (N_all : ℝ) / log2 ≤ M :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hM.le
  have hn_Nall : N_all ≤ n := by
    have h1 : (N_all : ℝ) = ((N_all : ℝ) / log2) * log2 := by field_simp [hlog2_pos.ne']
    have h2 : ((N_all : ℝ) / log2) * log2 ≤ M * Real.log (n : ℝ) :=
      mul_le_mul hM_Nall hlog_ge2 hlog2_pos.le (hγ₂_pos.trans hM).le
    exact_mod_cast (h1.trans_lt ((h2.trans hnrp).trans_lt hnrp_lt_n)).le
  have hn_tot : N_tot ≤ n := (le_max_left _ _).trans hn_Nall
  have hn_nei : N_nei ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn_Nall
  have hn_low : N_low ≤ n :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hn_Nall
  have hn_heavy : N_heavy ≤ n :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      (le_max_right _ _)))).trans hn_Nall
  have hn_good : N_good ≤ n :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))))).trans hn_Nall
  have hn3 : 3 ≤ n :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))))).trans hn_Nall
  have hM_exp : M_exp ≤ M := ((le_max_left _ _).trans (le_max_right _ _)).trans hM.le
  have hM_tot : M_tot ≤ M := (le_max_left _ _).trans hM_exp
  have hM_nei : M_nei ≤ M := ((le_max_left _ _).trans (le_max_right _ _)).trans hM_exp
  have hM_2C : 2 / C_nei ≤ M :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hM_exp
  have hM_abs_tot : (ε + Real.log 5 / log2) / C_tot ≤ M :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      (le_max_right _ _)))).trans hM_exp
  have hM_abs_nei : (ε + Real.log 5 / log2) / C_nei ≤ M :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      (le_max_right _ _)))).trans hM_exp
  let u : ℝ := (n : ℝ) * r ^ 2 * p
  let y_n : ℝ := weightQuantile μW u
  have hu_ge2 : 2 ≤ u := hZ₀_ge2.trans hu_Z₀
  have hu_pos : 0 < u := by linarith
  have hu_le_n : u ≤ (n : ℝ) := hnrp_lt_n.le
  have hy_pos : 0 < y_n := weightQuantile_pos_of_one_lt μW hpos (by linarith)
  have htail_y := (hthresh hu_Z₀).1
  let P := brggMeasure n p μX μW
  have hnei_est := hnei (μW := μW) hn_nei hX hr0 hr1 hp0 hp1 hM_nei hnrp
  have htot_est := htot (μW := μW) hn_tot hX hr0 hr1 hp0 hp1 hM_tot hnrp
    (Vdel := (∅ : Set (Fin n))) (by simp)
  have hnei_bound : (n : ℝ) ^ 2 * P.real (eventNei r p ε₁ ε₂)ᶜ ≤ (n : ℝ) := by
    have hlog2 : 2 * Real.log (n : ℝ) ≤ C_nei * u := by
      have h1 : 2 ≤ C_nei * M := (div_le_iff₀ hC_nei).mp hM_2C |>.trans_eq (mul_comm M C_nei)
      have h2 : C_nei * (M * Real.log (n : ℝ)) ≤ C_nei * u :=
        mul_le_mul_of_nonneg_left hnrp hC_nei.le
      nlinarith
    have hexp_le : Real.exp (-C_nei * u) ≤ ((n : ℝ) ^ 2)⁻¹ := by
      calc
        Real.exp (-C_nei * u) ≤ Real.exp (-(2 * Real.log (n : ℝ))) :=
            Real.exp_le_exp.mpr (by linarith)
        _ = (Real.exp (2 * Real.log (n : ℝ)))⁻¹ := Real.exp_neg _
        _ = ((n : ℝ) ^ 2)⁻¹ := by
            rw [show (2 : ℝ) * Real.log (n : ℝ) = ((2 : ℕ) : ℝ) * Real.log (n : ℝ) by norm_num,
              Real.exp_nat_mul, Real.exp_log hn_pos]
    have hnei_est' : P.real (eventNei r p ε₁ ε₂)ᶜ ≤ Real.exp (-C_nei * u) := by
      simpa [P, u, mul_assoc] using hnei_est
    calc
      (n : ℝ) ^ 2 * P.real (eventNei r p ε₁ ε₂)ᶜ
        ≤ (n : ℝ) ^ 2 * Real.exp (-C_nei * u) := mul_le_mul_of_nonneg_left hnei_est' (by positivity)
      _ ≤ (n : ℝ) ^ 2 * ((n : ℝ) ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = 1 := mul_inv_cancel₀ (by positivity)
      _ ≤ (n : ℝ) := by linarith
  have h_expect : ∫ ω, maxTreeWeight r ω ∂P ≤ γ₂ * (n : ℝ) * y_n :=
    expectation_upper_of_threshold hε₁ hε₂ hC hs hpos hreg hn_pos hX htail_y hu_ge2
      hnei_bound ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨?_, h_expect⟩
  let z_n : ℝ := weightQuantile μW (((n : ℝ) * u) ^ (1 + ε))
  let w_n : ℕ := Nat.floor (((n : ℝ) / (Real.log (n : ℝ)) ^ 2) ^ (1 / s))
  let E_tot := eventTot (n := n) r hr0 hr1 ε₁ ε₂ ∅
  let E_nei := eventNei (n := n) r p ε₁ ε₂
  let E_low_bad : Set (BRGGSample n) := E_nei ∩
    {ω | ∃ j ∈ Finset.Icc 1 w_n,
      6 * C * ε₂ * (n : ℝ) / (j : ℝ) ^ s < (badEdgeCount r y_n j ω : ℝ)}
  let E_heavy_bad : Set (BRGGSample n) := E_nei ∩
    {ω | (8 * C * ε₂ + 2) * (Real.log (n : ℝ)) ^ 3 <
      (heavyEdgeCount r (2 * ((w_n : ℝ) + 1) * y_n) ω : ℝ)}
  let E_good_bad : Set (BRGGSample n) := E_nei ∩
    {ω | ∃ e : EdgeIdx n, e.1 ∈ (brggGraph r ω.1 ω.2.1).edgeSet ∧ 2 * z_n < ω.2.2 e}
  let E_neg_bad : Set (BRGGSample n) := {ω | ∃ e : EdgeIdx n, ω.2.2 e < 0}
  have hE_neg_bad0 : P.real E_neg_bad = 0 := by
    have hsub : E_neg_bad ⊆ ⋃ e : EdgeIdx n, {ω : BRGGSample n | ω.2.2 e ∈ (Set.Ioi (0 : ℝ))ᶜ} := by
      rintro ω ⟨e, he⟩
      exact Set.mem_iUnion.mpr ⟨e, by simp [he.le]⟩
    have h0 : ∀ e : EdgeIdx n, P.real {ω : BRGGSample n | ω.2.2 e ∈ (Set.Ioi (0 : ℝ))ᶜ} = 0 :=
      fun e ↦ measureReal_weight_not_pos_eq_zero hpos e
    have hle : P.real E_neg_bad ≤ 0 := by
      calc
        P.real E_neg_bad ≤ P.real (⋃ e : EdgeIdx n, {ω | ω.2.2 e ∈ (Set.Ioi (0 : ℝ))ᶜ}) :=
            measureReal_mono hsub (measure_ne_top P _)
        _ ≤ ∑ e : EdgeIdx n, P.real {ω | ω.2.2 e ∈ (Set.Ioi (0 : ℝ))ᶜ} :=
            measureReal_iUnion_fintype_le _
        _ = 0 := Finset.sum_eq_zero fun e _ ↦ h0 e
    exact le_antisymm hle measureReal_nonneg
  have hz_le_q : z_n ≤ (3 / 2 : ℝ) * ((C + 1) ^ (1 / s) + 1) *
      (n : ℝ) ^ ((1 + 2 * ε) / s) * y_n := by
    have h1 : u ≤ ((n : ℝ) * u) ^ (1 + ε) := by
      have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := one_le_two.trans hn_cast
      have hnu_ge : u ≤ (n : ℝ) * u := le_mul_of_one_le_left hu_pos.le hn_ge1
      have hnu_ge1 : (1 : ℝ) ≤ (n : ℝ) * u := by linarith only [hu_ge2, hnu_ge]
      have hnu_rpow : (n : ℝ) * u ≤ ((n : ℝ) * u) ^ (1 + ε) := by
        calc
          (n : ℝ) * u = ((n : ℝ) * u) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ ((n : ℝ) * u) ^ (1 + ε) :=
              Real.rpow_le_rpow_of_exponent_le hnu_ge1 (by linarith only [hε_pos])
      exact hnu_ge.trans hnu_rpow
    have h2 : 1 ≤ (n : ℝ) ^ (1 + 2 * ε) :=
      Real.one_le_rpow (one_le_two.trans hn_cast) (by linarith only [hε_pos])
    have h3 : ((n : ℝ) * u) ^ (1 + ε) ≤ (n : ℝ) ^ (1 + 2 * ε) * u := by
      have hu_rpow : u ^ ε ≤ (n : ℝ) ^ ε := Real.rpow_le_rpow hu_pos.le hu_le_n hε_pos.le
      calc
        ((n : ℝ) * u) ^ (1 + ε) = (n : ℝ) ^ (1 + ε) * u ^ (1 + ε) :=
            Real.mul_rpow hn_pos.le hu_pos.le
        _ = (n : ℝ) ^ (1 + ε) * (u ^ ε * u) := by
            rw [Real.rpow_add hu_pos, Real.rpow_one]; ring
        _ ≤ (n : ℝ) ^ (1 + ε) * ((n : ℝ) ^ ε * u) := by gcongr
        _ = ((n : ℝ) ^ (1 + ε) * (n : ℝ) ^ ε) * u := by ring
        _ = (n : ℝ) ^ (1 + 2 * ε) * u := by
            rw [← Real.rpow_add hn_pos, show (1 + ε) + ε = 1 + 2 * ε by ring]
    have hq := (hthresh hu_Z₀).2 h1 h2 h3
    have hrpow_eq : ((n : ℝ) ^ (1 + 2 * ε)) ^ (1 / s) = (n : ℝ) ^ ((1 + 2 * ε) / s) := by
      rw [← Real.rpow_mul hn_pos.le]; ring_nf
    simpa only [z_n, y_n, hrpow_eq] using hq
  let S_target : Set (BRGGSample n) := {ω | (brggGraph r ω.1 ω.2.1).Connected ∧
    maxTreeWeight r ω ≤ γ₂ * (n : ℝ) * y_n}
  have hS_meas : MeasurableSet S_target := by
    have hconn : MeasurableSet {ω : BRGGSample n | (brggGraph r ω.1 ω.2.1).Connected} :=
      ((measurable_brggGraph n r).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
        (t := {G : SimpleGraph (Fin n) | G.Connected}) trivial
    exact hconn.inter (measurableSet_le (measurable_maxTreeWeight n r) measurable_const)
  have hsub_fail : S_targetᶜ ⊆
      E_totᶜ ∪ E_neiᶜ ∪ E_low_bad ∪ E_heavy_bad ∪ E_good_bad ∪ E_neg_bad := by
    intro ω hfail
    by_cases htot_m : ω ∈ E_tot
    · by_cases hnei_m : ω ∈ E_nei
      · by_cases hneg_m : ω ∈ E_neg_bad
        · exact Or.inr hneg_m
        · by_cases hlow_m : ω ∈ E_low_bad
          · exact Or.inl (Or.inl (Or.inl (Or.inr hlow_m)))
          · by_cases hheavy_m : ω ∈ E_heavy_bad
            · exact Or.inl (Or.inl (Or.inr hheavy_m))
            · by_cases hgood_m : ω ∈ E_good_bad
              · exact Or.inl (Or.inr hgood_m)
              · exfalso
                apply hfail
                refine ⟨brggGraph_connected_of_mem_eventTot_empty htot_m, ?_⟩
                exact maxTreeWeight_le_of_good hε₂_pos.le hC hs (by omega : 1 ≤ n) hn_pos
                  hy_pos (weightQuantile_nonneg _ _) (fun e ↦ not_lt.mp fun hlt ↦ hneg_m ⟨e, hlt⟩)
                  w_n (fun j hj ↦ not_lt.mp fun hlt ↦ hlow_m ⟨hnei_m, j, hj, hlt⟩)
                  (not_lt.mp fun hlt ↦ hheavy_m ⟨hnei_m, hlt⟩)
                  (fun e he ↦ not_lt.mp fun hlt ↦ hgood_m ⟨hnei_m, e, he, hlt⟩)
                  hz_le_q ((le_max_right _ _).trans (le_max_left _ _))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hnei_m))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl htot_m))))
  have htot_prob : P.real E_totᶜ ≤ (1 / 5 : ℝ) * ((n : ℝ) * u) ^ (-γ₃) := by
    have haux := exp_neg_const_mul_le_fifth_rpow hC_tot hn_cast hu_pos hu_le_n hε_pos
      hM_abs_tot hnrp
    have harg_eq : -C_tot * u = -C_tot * (n : ℝ) * r ^ 2 * p := by dsimp [u]; ring
    rw [harg_eq] at haux
    exact htot_est.trans haux
  have hnei_prob : P.real E_neiᶜ ≤ (1 / 5 : ℝ) * ((n : ℝ) * u) ^ (-γ₃) := by
    have haux := exp_neg_const_mul_le_fifth_rpow hC_nei hn_cast hu_pos hu_le_n hε_pos
      hM_abs_nei hnrp
    have harg_eq : -C_nei * u = -C_nei * (n : ℝ) * r ^ 2 * p := by dsimp [u]; ring
    rw [harg_eq] at haux
    exact hnei_est.trans haux
  have hlog_low : 3 * (Real.log 5 / log2 + 1 + ε) / (C * ε₂) ≤ Real.log (n : ℝ) := by
    rw [Real.le_log_iff_exp_le hn_pos]
    have hceil_le :
        (Nat.ceil (Real.exp (3 * (Real.log 5 / log2 + 1 + ε) / (C * ε₂))) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast le_trans (Nat.le_succ _) hn_low
    exact (Nat.le_ceil _).trans hceil_le
  have hlog_heavy : (Real.log 5 / log2 + ε) / 2 ≤ Real.log (n : ℝ) := by
    rw [Real.le_log_iff_exp_le hn_pos]
    have hceil_le :
        (Nat.ceil (Real.exp ((Real.log 5 / log2 + ε) / 2)) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast le_trans (Nat.le_succ _) hn_heavy
    exact (Nat.le_ceil _).trans hceil_le
  have hn_good_r : (20 * ε₂ + 1) ^ (2 / ε) ≤ (n : ℝ) := by
    have hceil_le : (Nat.ceil ((20 * ε₂ + 1) ^ (2 / ε)) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast le_trans (Nat.le_succ _) hn_good
    exact (Nat.le_ceil _).trans hceil_le
  have hlow_prob :=
    measureReal_low_bad_le hε₁ hε₂ hC hs hn3 hn_pos hX htail_y hu_pos hr2p_lt1.le hlog_low
  have hheavy_prob :=
    measureReal_heavy_bad_le hε₁ hε₂ hC hs hn3 hn_pos hX htail_y hu_pos hr2p_lt1.le hlog_heavy
  have hgood_prob := measureReal_good_bad_le hε₁ hε₂ hs hpos hn hX hu_ge2 hn_good_r
  have hfail_le : P.real S_targetᶜ ≤ ((n : ℝ) ^ 2 * r ^ 2 * p) ^ (-γ₃) := by
    have hunion : P.real S_targetᶜ ≤ P.real E_totᶜ + P.real E_neiᶜ + P.real E_low_bad +
        P.real E_heavy_bad + P.real E_good_bad + P.real E_neg_bad := by
      have h0 := measureReal_mono hsub_fail (measure_ne_top P _)
      have h1 := measureReal_union_le (μ := P)
        (E_totᶜ ∪ E_neiᶜ ∪ E_low_bad ∪ E_heavy_bad ∪ E_good_bad) E_neg_bad
      have h2 := measureReal_union_le (μ := P)
        (E_totᶜ ∪ E_neiᶜ ∪ E_low_bad ∪ E_heavy_bad) E_good_bad
      have h3 := measureReal_union_le (μ := P) (E_totᶜ ∪ E_neiᶜ ∪ E_low_bad) E_heavy_bad
      have h4 := measureReal_union_le (μ := P) (E_totᶜ ∪ E_neiᶜ) E_low_bad
      have h5 := measureReal_union_le (μ := P) E_totᶜ E_neiᶜ
      linarith only [h0, h1, h2, h3, h4, h5]
    have hnu_eq : (n : ℝ) * u = (n : ℝ) ^ 2 * r ^ 2 * p := by dsimp [u]; ring
    rw [← hnu_eq]
    linarith only [hunion, htot_prob, hnei_prob, hlow_prob, hheavy_prob, hgood_prob, hE_neg_bad0]
  have hadd := measureReal_add_measureReal_compl hS_meas (μ := P)
  rw [probReal_univ] at hadd
  linarith only [hadd, hfail_le]

/-- Theorem 1(b) (`\label{thm_mst_max}`, `\eqref{up_dev}`): for any `(C, x₀, s)`-tail-regular
positive edge-weight law `μW` with `s > 2`, there exist constants `γ₂, γ₃ > 0` such that both the
high-probability connectivity-and-upper-weight bound and the expectation bound hold whenever
`n ≥ 2` and `n * r^2 * p ≥ M * log n` with `M > γ₂`. -/
theorem thm_mst_max_upper {ε₁ ε₂ C x₀ s : ℝ}
    (hε₁ : 0 < ε₁) (hε₂ : ε₁ ≤ ε₂) (hs : 2 < s)
    {μW : Measure ℝ} [IsProbabilityMeasure μW]
    (hpos : ∀ᵐ w ∂μW, 0 < w) (hreg : IsTailRegular μW C x₀ s) :
    ∃ γ₂ > (0 : ℝ), ∃ γ₃ > (0 : ℝ), ∀ {n : ℕ}, 2 ≤ n →
      ∀ {μX : Measure Point2}, HasBoundedSquareDensity μX ε₁ ε₂ →
      ∀ {r p : ℝ}, 0 < r → r < 1 → 0 < p → p ≤ 1 →
      ∀ {M : ℝ}, γ₂ < M → M * Real.log (n : ℝ) ≤ (n : ℝ) * r ^ 2 * p →
      (1 - ((n : ℝ) ^ 2 * r ^ 2 * p) ^ (-γ₃) ≤
        (brggMeasure n p μX μW).real
          {ω | (brggGraph r ω.1 ω.2.1).Connected ∧
            maxTreeWeight r ω ≤ γ₂ * (n : ℝ) * weightQuantile μW ((n : ℝ) * r ^ 2 * p)}) ∧
      (∫ ω, maxTreeWeight r ω ∂(brggMeasure n p μX μW) ≤
        γ₂ * (n : ℝ) * weightQuantile μW ((n : ℝ) * r ^ 2 * p)) := by
  obtain ⟨γ₂, hγ₂, γ₃, hγ₃, hunif⟩ :=
    thm_mst_max_upper_uniform hε₁ hε₂ hreg.C_pos hreg.x₀_pos hs
  obtain ⟨Z₀, _, hZ₀⟩ := hunif hpos hreg
  let γ₂' : ℝ := max γ₂ (Z₀ / Real.log 2)
  refine ⟨γ₂', lt_of_lt_of_le hγ₂ (le_max_left _ _), γ₃, hγ₃, ?_⟩
  intro n hn μX hX r p hr0 hr1 hp0 hp1 M hM hnrp
  have hprobX : IsProbabilityMeasure μX := hX.isProb
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_ge2 : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) hn_cast
  have hM_γ₂ : γ₂ < M := (le_max_left _ _).trans_lt hM
  have hM_Z₀ : Z₀ / Real.log 2 ≤ M := (le_max_right _ _).trans hM.le
  have hz_ge_Z₀ : Z₀ ≤ (n : ℝ) * r ^ 2 * p := by
    have h1 : Z₀ = (Z₀ / Real.log 2) * Real.log 2 := by field_simp [hlog2_pos.ne']
    have h2 : (Z₀ / Real.log 2) * Real.log 2 ≤ M * Real.log (n : ℝ) :=
      mul_le_mul hM_Z₀ hlog_ge2 hlog2_pos.le (by linarith)
    exact h1.trans_le (h2.trans hnrp)
  obtain ⟨hdev, hexp⟩ := hZ₀ hn hX hr0 hr1 hp0 hp1 hM_γ₂ hnrp hz_ge_Z₀
  have hγ₂_le : γ₂ ≤ γ₂' := le_max_left _ _
  have hmul_le : γ₂ * (n : ℝ) * weightQuantile μW ((n : ℝ) * r ^ 2 * p) ≤
      γ₂' * (n : ℝ) * weightQuantile μW ((n : ℝ) * r ^ 2 * p) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hγ₂_le (Nat.cast_nonneg n))
      (weightQuantile_nonneg _ _)
  have hsub : {ω : BRGGSample n | (brggGraph r ω.1 ω.2.1).Connected ∧
      maxTreeWeight r ω ≤ γ₂ * (n : ℝ) * weightQuantile μW ((n : ℝ) * r ^ 2 * p)} ⊆
      {ω : BRGGSample n | (brggGraph r ω.1 ω.2.1).Connected ∧
      maxTreeWeight r ω ≤ γ₂' * (n : ℝ) * weightQuantile μW ((n : ℝ) * r ^ 2 * p)} := by
    rintro ω ⟨hconn, hle⟩
    exact ⟨hconn, hle.trans hmul_le⟩
  exact ⟨hdev.trans (measureReal_mono hsub (measure_ne_top _ _)), hexp.trans hmul_le⟩

/-- Theorem 1(b) upper expectation bound `𝔼[τ_n] ≤ γ₂ * n * H(n r² p)`. -/
theorem thm_mst_max_upper_expectation {ε₁ ε₂ C x₀ s : ℝ}
    (hε₁ : 0 < ε₁) (hε₂ : ε₁ ≤ ε₂) (hs : 2 < s)
    {μW : Measure ℝ} [IsProbabilityMeasure μW]
    (hpos : ∀ᵐ w ∂μW, 0 < w) (hreg : IsTailRegular μW C x₀ s) :
    ∃ γ₂ > (0 : ℝ), ∀ {n : ℕ}, 2 ≤ n →
      ∀ {μX : Measure Point2}, HasBoundedSquareDensity μX ε₁ ε₂ →
      ∀ {r p : ℝ}, 0 < r → r < 1 → 0 < p → p ≤ 1 →
      ∀ {M : ℝ}, γ₂ < M → M * Real.log (n : ℝ) ≤ (n : ℝ) * r ^ 2 * p →
      ∫ ω, maxTreeWeight r ω ∂(brggMeasure n p μX μW) ≤
        γ₂ * (n : ℝ) * weightQuantile μW ((n : ℝ) * r ^ 2 * p) := by
  obtain ⟨γ₂, hγ₂, _, _, h⟩ := thm_mst_max_upper hε₁ hε₂ hs hpos hreg
  exact ⟨γ₂, hγ₂, fun {_} hn {_} hX {_ _} hr0 hr1 hp0 hp1 {_} hM hnrp ↦
    (h hn hX hr0 hr1 hp0 hp1 hM hnrp).2⟩

/-- Theorem 1(b) upper deviation bound:
`P(G_n connected ∧ τ_n ≤ γ₂ * n * H(n r² p)) ≥ 1 - (n² r² p)^(-γ₃)`. -/
theorem thm_mst_max_upper_deviation {ε₁ ε₂ C x₀ s : ℝ}
    (hε₁ : 0 < ε₁) (hε₂ : ε₁ ≤ ε₂) (hs : 2 < s)
    {μW : Measure ℝ} [IsProbabilityMeasure μW]
    (hpos : ∀ᵐ w ∂μW, 0 < w) (hreg : IsTailRegular μW C x₀ s) :
    ∃ γ₂ > (0 : ℝ), ∃ γ₃ > (0 : ℝ), ∀ {n : ℕ}, 2 ≤ n →
      ∀ {μX : Measure Point2}, HasBoundedSquareDensity μX ε₁ ε₂ →
      ∀ {r p : ℝ}, 0 < r → r < 1 → 0 < p → p ≤ 1 →
      ∀ {M : ℝ}, γ₂ < M → M * Real.log (n : ℝ) ≤ (n : ℝ) * r ^ 2 * p →
      1 - ((n : ℝ) ^ 2 * r ^ 2 * p) ^ (-γ₃) ≤
        (brggMeasure n p μX μW).real
          {ω | (brggGraph r ω.1 ω.2.1).Connected ∧
            maxTreeWeight r ω ≤ γ₂ * (n : ℝ) * weightQuantile μW ((n : ℝ) * r ^ 2 * p)} :=
  thm_mst_max_upper hε₁ hε₂ hs hpos hreg |> fun ⟨γ₂, hγ₂, γ₃, hγ₃, h⟩ ↦
    ⟨γ₂, hγ₂, γ₃, hγ₃, fun {_} hn {_} hX {_ _} hr0 hr1 hp0 hp1 {_} hM hnrp ↦
      (h hn hX hr0 hr1 hp0 hp1 hM hnrp).1⟩

end UpperDeviationBounds

end Papers.arxiv_2608_08529

end
