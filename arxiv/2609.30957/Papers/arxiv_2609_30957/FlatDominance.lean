module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miao Lu, Zeyu Bian, Kaiyue Wen, Beining Wu,
   Siyu Chen, Tianhao Wang, Zhiyuan Li, "Towards Understanding Momentum Acceleration in
   River-Valley Loss Landscape", arXiv:2609.30957 (v1), https://arxiv.org/abs/2609.30957.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_30957.InductionSteps

import PaperLib.Analysis.Calculus.SecondOrderTaylor
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Dominance of the Flat Direction Along GD with Momentum (`lem: flat dominance momentum`)

This module closes the simultaneous endpoint induction over `k : ℕ` for invariants `(I1)–(I4)`
along the normalized heavy-ball momentum trajectory and extends the bounds to all linear
interpolation points `gdmInterp R.L η β w₀ 0 k τ`, formalizing `lem: flat dominance momentum`
(`tex/appendix/momentum_lemmas.tex:257-620`).

## Main declarations

- `Papers.arxiv_2609_30957.gdmInterp_ball_subset_U`: neighborhood containment
  `Metric.ball (gdmInterp R.L η β w₀ 0 k τ) (2 * R.g_max / R.γ) ⊆ R.U`.
- `Papers.arxiv_2609_30957.gdmInterp_grad_norm_le`: uniform gradient bound
  `‖gradient R.L (gdmInterp R.L η β w₀ 0 k τ)‖ ≤ R.g_max`.
- `Papers.arxiv_2609_30957.gdmInterp_flatGrad_diff_le`: interpolated flat-gradient variation
  `‖G_{k,τ} - G_k‖ ≤ qUnderSeq β η R.γ_flat k * ‖G_k‖`.
- `Papers.arxiv_2609_30957.lem_flat_dominance_momentum`: conclusions `(1)–(3)` of Lemma
  `lem: flat dominance momentum` (`tex/appendix/momentum_lemmas.tex:257-272`).
-/

public section

namespace Papers.arxiv_2609_30957

open Filter Matrix Metric Set
open scoped ContDiff RealInnerProductSpace

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### 1. Parameter Helper Bounds and Interpolation Algebraic Estimates -/

private lemma eta_mul_gamma_le_paramB {d : ℕ} (R : RiverValleyLandscape d)
    {w : Euc d} (hw : w ∈ R.U) {β η : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hη1 : η ∈ intervalI1 β R.γ_max R.κ) :
    η * R.γ ≤ paramB β ∧ (η * R.γ) ^ 2 ≤ paramB β := by
  have h1mb : 0 < 1 - β := sub_pos.mpr hβ1
  have hη_γ := (intervalI_eta_γmax_le R hw hβ1 hη1).2.2.1
  have hη_nn := (intervalI_eta_γmax_le R hw hβ1 hη1).1.le
  set t : ℝ := 1 / (1 - β)
  have ht1 : 1 ≤ t := one_le_one_div h1mb (by linarith)
  have ht_pos : 0 < t := by linarith
  have hηγ_le_4t : η * R.γ ≤ 4 * t :=
    hη_γ.trans ((div_le_div_of_nonneg_right (by linarith : 2 * (1 + β) ≤ 4) h1mb.le).trans_eq
      (by dsimp [t]; ring))
  have hηγ_sq : (η * R.γ) ^ 2 ≤ 16 * t ^ 2 :=
    (pow_le_pow_left₀ (mul_nonneg hη_nn R.γ_pos.le) hηγ_le_4t 2).trans_eq (by ring)
  have hsqrt_ge : 4 ≤ Real.sqrt (16 / (1 - β) ^ 3 + 6) :=
    (Real.le_sqrt (by norm_num) (by positivity)).mpr <| by
      have : 16 ≤ 16 / (1 - β) ^ 3 :=
        (le_div_iff₀ (pow_pos h1mb 3)).mpr (mul_le_of_le_one_right (by norm_num)
          (pow_le_one₀ h1mb.le (by linarith)))
      linarith
  have hfac_ge : 10 * t ≤ 10 / (1 - β) + 1 := by
    dsimp [t]; rw [mul_one_div]; linarith
  have hB_ge : 160 * t ^ 2 ≤ paramB β := by
    rw [paramB_def, show 2 / (1 - β) = 2 * t by dsimp [t]; ring]
    have : 160 * t ^ 2 = 2 * 4 * (10 * t) * (2 * t) := by ring
    rw [this]
    gcongr
  have ht_le_sq : t ≤ t ^ 2 := le_self_pow₀ ht1 two_ne_zero
  exact ⟨hηγ_le_4t.trans (by nlinarith), hηγ_sq.trans (by nlinarith)⟩

private lemma cEnd_le_three_div_2048_mul_one_sub {d : ℕ} (R : RiverValleyLandscape d)
    {w : Euc d} (hw : w ∈ R.U) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hs4 : 4 * paramS β R.κ R.γ_flat R.γ_max ≤ 1 - β) :
    cEnd β R.κ ≤ (3 / 2048 : ℝ) * (1 - β) := by
  have hκ0 := (R.pos_of_mem_U hw).2.2
  have hD1 := paramD1_ge_two hβ0 hβ1
  have hD2 := paramD2_pos hβ0 hβ1
  have hD2_nn := mul_nonneg hD2.le (div_nonneg R.γ_flat_nonneg R.γ_max_nonneg)
  have hr := Real.rpow_nonneg R.κ_nonneg (3 / 16 : ℝ)
  have hk316 : R.κ ^ (3 / 16 : ℝ) ≤ (1 - β) / 8 := by
    rw [paramS_def] at hs4
    nlinarith
  have hk316_le : R.κ ^ (3 / 16 : ℝ) ≤ 1 / 8 := hk316.trans (by linarith)
  have hk916 : R.κ ^ (9 / 16 : ℝ) ≤ 1 / 512 := by
    have hpow := pow_le_pow_left₀ hr hk316_le 3
    rwa [← Real.rpow_natCast, ← Real.rpow_mul R.κ_nonneg,
      show (3 / 16 : ℝ) * ((3 : ℕ) : ℝ) = 9 / 16 by norm_num,
      show (1 / 8 : ℝ) ^ 3 = 1 / 512 by norm_num] at hpow
  have hB316 : paramB β * R.κ ^ (3 / 16 : ℝ) ≤ (1 - β) / 4 := by
    linarith [paramB_mul_rpow_le_paramS R hβ0 hβ1]
  rw [cEnd_def, show R.κ ^ (3 / 4 : ℝ) = R.κ ^ (3 / 16 : ℝ) * R.κ ^ (9 / 16 : ℝ) by
    rw [← Real.rpow_add hκ0]; norm_num,
    show 3 * paramB β * (R.κ ^ (3 / 16 : ℝ) * R.κ ^ (9 / 16 : ℝ)) =
      3 * (paramB β * R.κ ^ (3 / 16 : ℝ)) * R.κ ^ (9 / 16 : ℝ) by ring]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hB316 zero_le_three) hk916
    (Real.rpow_nonneg R.κ_nonneg _) (by linarith)).trans_eq (by ring)

private lemma eta_gamma_kappa_le_cEnd_div_three {d : ℕ} (R : RiverValleyLandscape d)
    {w : Euc d} (hw : w ∈ R.U) {β η : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hη1 : η ∈ intervalI1 β R.γ_max R.κ) :
    η * R.γ * R.κ ≤ cEnd β R.κ / 3 ∧ R.κ * (η * R.γ) ^ 2 ≤ cEnd β R.κ / 3 := by
  have hκ0 := (R.pos_of_mem_U hw).2.2
  have hκ1 := R.κ_le_one hw
  have hκ_mono : R.κ ≤ R.κ ^ (3 / 4 : ℝ) := by
    conv_lhs => rw [← Real.rpow_one R.κ]
    exact Real.rpow_le_rpow_of_exponent_ge hκ0 hκ1 (by norm_num)
  obtain ⟨hB1, hB2⟩ := eta_mul_gamma_le_paramB R hw hβ0 hβ1 hη1
  have hB_eq : paramB β * R.κ ^ (3 / 4 : ℝ) = cEnd β R.κ / 3 := by
    rw [cEnd_def]; ring
  rw [← hB_eq]
  have hη_nn := (intervalI_eta_γmax_le R hw hβ1 hη1).1.le
  refine ⟨?_, ?_⟩
  · calc η * R.γ * R.κ ≤ paramB β * R.κ := mul_le_mul_of_nonneg_right hB1 R.κ_nonneg
      _ ≤ paramB β * R.κ ^ (3 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_left hκ_mono (paramB_pos hβ1).le
  · calc R.κ * (η * R.γ) ^ 2 = (η * R.γ) ^ 2 * R.κ := by ring
      _ ≤ paramB β * R.κ := mul_le_mul_of_nonneg_right hB2 R.κ_nonneg
      _ ≤ paramB β * R.κ ^ (3 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_left hκ_mono (paramB_pos hβ1).le

private lemma qtildeUnder_le_qUnderSeq {d : ℕ} (R : RiverValleyLandscape d)
    {η β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {w_k : Euc d} (hw_k : w_k ∈ R.U)
    (hη1 : η ∈ intervalI1 β R.γ_max R.κ)
    (hη2 : η ∈ intervalI2 β R.γ_flat) (hη3 : η ∈ intervalI3 β R.γ_flat) (k : ℕ) :
    let prev := if k = 0 then 0 else ((1 - β) * ∑ r ∈ Finset.range k, β ^ r +
      bSeq β η R.γ_flat (k - 1)) * (1 + 2 * qUnderSeq β η R.γ_flat (k - 1))
    η * R.γ_flat * ((1 - β) * ∑ r ∈ Finset.range (k + 1), β ^ r + bSeq β η R.γ_flat k) +
      2 * η * R.γ * R.κ * (1 + 2 * η * R.γ_max + (1 / 2 : ℝ) * η * R.γ) *
        ((1 - β) + β * prev) ≤ qUnderSeq β η R.γ_flat k := by
  intro prev
  have hC1 := prop_useful_properties_item1 R hw_k hβ0 hβ1 hη1
  have hκγ := R.item2_scales.1
  have hη_pos := (intervalI_eta_γmax_le R hw_k hβ1 hη1).1
  have hb_k := prop_useful_properties_item4 hβ0 hβ1 hη3 k
  have h1mb : 0 ≤ 1 - β := (sub_pos.mpr hβ1).le
  have hC_nn := (paramC_pos hβ0 hβ1).le
  have hq_nn' : 0 ≤ 2 * η * R.γ_flat * (1 + 6 * paramC β) := by positivity [R.γ_flat_nonneg]
  have hfactor2 : (1 - β) + β * prev ≤
      2 * (1 - β) * (∑ r ∈ Finset.range (k + 1), β ^ r) *
        (1 + 2 * (2 * η * R.γ_flat * (1 + 6 * paramC β))) := by
    cases k with
    | zero =>
      simp only [prev, ↓reduceIte, mul_zero, add_zero, zero_add, Finset.sum_range_one, pow_zero,
        mul_one]
      nlinarith
    | succ m =>
      have hb_m := prop_useful_properties_item4 hβ0 hβ1 hη3 m
      have hq_m := prop_useful_properties_item7 R hβ0 hβ1 ⟨⟨hη1, hη2⟩, hη3⟩ m
      have h12 : 1 + 2 * qUnderSeq β η R.γ_flat m ≤
          1 + 2 * (2 * η * R.γ_flat * (1 + 6 * paramC β)) := by linarith
      have hsum_eq : (1 - β) + β * (2 * (1 - β) * ∑ r ∈ Finset.range (m + 1), β ^ r) =
          (1 - β) * (1 + 2 * ∑ r ∈ Finset.range (m + 1), β ^ (r + 1)) := by
        have h : ∑ r ∈ Finset.range (m + 1), β ^ (r + 1) =
            β * ∑ r ∈ Finset.range (m + 1), β ^ r := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ring
        rw [h]; ring
      have hsum_le : 1 + 2 * ∑ r ∈ Finset.range (m + 1), β ^ (r + 1) ≤
          2 * ∑ r ∈ Finset.range (m + 2), β ^ r := by
        linarith [Finset.sum_range_succ' (fun r ↦ β ^ r) (m + 1), pow_zero β]
      have hsum_nn : 0 ≤ ∑ r ∈ Finset.range (m + 1), β ^ r :=
        Finset.sum_nonneg fun r _ ↦ pow_nonneg hβ0.le r
      have hprev_le : prev ≤
          (2 * (1 - β) * ∑ r ∈ Finset.range (m + 1), β ^ r) *
            (1 + 2 * (2 * η * R.γ_flat * (1 + 6 * paramC β))) := by
        dsimp only [prev]
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        exact mul_le_mul (by linarith) h12
          (by have := qUnderSeq_nonneg hβ0.le hβ1 hη_pos.le R.γ_flat_nonneg m; linarith)
          (mul_nonneg (mul_nonneg zero_le_two h1mb) hsum_nn)
      have h1p_ge : 1 ≤ 1 + 2 * (2 * η * R.γ_flat * (1 + 6 * paramC β)) := by linarith
      calc (1 - β) + β * prev
          ≤ (1 - β) * (1 + 2 * (2 * η * R.γ_flat * (1 + 6 * paramC β))) +
              β * ((2 * (1 - β) * ∑ r ∈ Finset.range (m + 1), β ^ r) *
                (1 + 2 * (2 * η * R.γ_flat * (1 + 6 * paramC β)))) :=
            add_le_add (le_mul_of_one_le_right h1mb h1p_ge)
              (mul_le_mul_of_nonneg_left hprev_le hβ0.le)
        _ = ((1 - β) + β * (2 * (1 - β) * ∑ r ∈ Finset.range (m + 1), β ^ r)) *
              (1 + 2 * (2 * η * R.γ_flat * (1 + 6 * paramC β))) := by ring
        _ = (1 - β) * (1 + 2 * ∑ r ∈ Finset.range (m + 1), β ^ (r + 1)) *
              (1 + 2 * (2 * η * R.γ_flat * (1 + 6 * paramC β))) := by rw [hsum_eq]
        _ ≤ (1 - β) * (2 * ∑ r ∈ Finset.range (m + 2), β ^ r) *
              (1 + 2 * (2 * η * R.γ_flat * (1 + 6 * paramC β))) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_le h1mb) (by linarith)
        _ = 2 * (1 - β) * (∑ r ∈ Finset.range (m + 2), β ^ r) *
              (1 + 2 * (2 * η * R.γ_flat * (1 + 6 * paramC β))) := by ring
  have ht1 : η * R.γ_flat * ((1 - β) * ∑ r ∈ Finset.range (k + 1), β ^ r + bSeq β η R.γ_flat k) ≤
      2 * η * R.γ_flat * (1 - β) * ∑ r ∈ Finset.range (k + 1), β ^ r := by
    have := mul_le_mul_of_nonneg_left (by linarith :
      (1 - β) * ∑ r ∈ Finset.range (k + 1), β ^ r + bSeq β η R.γ_flat k ≤
        2 * (1 - β) * ∑ r ∈ Finset.range (k + 1), β ^ r) (mul_nonneg hη_pos.le R.γ_flat_nonneg)
    linarith
  have ht2 : 2 * η * R.γ * R.κ * (1 + 2 * η * R.γ_max + (1 / 2 : ℝ) * η * R.γ) *
      ((1 - β) + β * prev) ≤
      4 * η * R.γ_flat * paramC β * (1 + 2 * (2 * η * R.γ_flat * (1 + 6 * paramC β))) *
        (1 - β) * ∑ r ∈ Finset.range (k + 1), β ^ r := by
    have hA : 2 * η * R.γ * R.κ * (1 + 2 * η * R.γ_max + (1 / 2 : ℝ) * η * R.γ) ≤
        2 * η * R.γ_flat * paramC β := by
      have h1 : 2 * η * (R.γ * R.κ) ≤ 2 * η * R.γ_flat :=
        mul_le_mul_of_nonneg_left (by linarith [hκγ]) (mul_nonneg zero_le_two hη_pos.le)
      have h2 : 1 + 2 * η * R.γ_max + (1 / 2 : ℝ) * η * R.γ ≤ paramC β := by linarith
      have hp1 : 0 ≤ 2 * η * (R.γ * R.κ) := by have := R.γ_pos; have := R.κ_nonneg; positivity
      have hp2 : 0 ≤ 1 + 2 * η * R.γ_max + (1 / 2 : ℝ) * η * R.γ := by
        have := R.γ_pos; have := R.γ_max_nonneg; positivity
      have hgf_nn := R.γ_flat_nonneg
      exact ((mul_le_mul h1 h2 hp2 (by positivity)).trans_eq' (by ring)).trans_eq (by ring)
    have hfac_nn : 0 ≤ (1 - β) + β * prev := by
      cases k with
      | zero => simp only [prev, ↓reduceIte, mul_zero, add_zero]; exact h1mb
      | succ m =>
        dsimp only [prev]
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        have hb_nn := bSeq_nonneg hβ0.le hβ1 hη_pos.le R.γ_flat_nonneg m
        have hq_nn'' := qUnderSeq_nonneg hβ0.le hβ1 hη_pos.le R.γ_flat_nonneg m
        have hsum_nn : 0 ≤ ∑ r ∈ Finset.range (m + 1), β ^ r :=
          Finset.sum_nonneg fun r _ ↦ pow_nonneg hβ0.le r
        positivity
    have hpos : 0 ≤ 2 * η * R.γ_flat * paramC β := by positivity [R.γ_flat_nonneg]
    exact (mul_le_mul hA hfactor2 hfac_nn hpos).trans_eq (by ring)
  rw [qUnderSeq_def]
  linarith [ht1, ht2, show 2 * η * R.γ_flat *
      (1 + 2 * paramC β * (1 + 4 * η * R.γ_flat * (1 + 6 * paramC β))) *
      (1 - β) * ∑ r ∈ Finset.range (k + 1), β ^ r =
    2 * η * R.γ_flat * (1 - β) * ∑ r ∈ Finset.range (k + 1), β ^ r +
      4 * η * R.γ_flat * paramC β *
        (1 + 2 * (2 * η * R.γ_flat * (1 + 6 * paramC β))) *
        (1 - β) * ∑ r ∈ Finset.range (k + 1), β ^ r by ring]

/-! ### 2. Segment Containment and Uniform Segment Gradient Control -/

private lemma gdmInterp_ball_step {d : ℕ} (R : RiverValleyLandscape d)
    {η β : ℝ} {w₀ : Euc d} (k : ℕ) (hβ99 : β ≤ 99 / 100) (hβ1 : β < 1)
    (hη1 : η ∈ intervalI1 β R.γ_max R.κ)
    (hwkB : Metric.ball (gdmW R.L η β w₀ 0 k) (2 * R.g_max / R.γ) ⊆ R.U)
    (hwk_sharp : ‖sharpProj R.v_d (gdmW R.L η β w₀ 0 k) (gradient R.L (gdmW R.L η β w₀ 0 k))‖ <
      R.g_max)
    (hm_next : ‖gdmM R.L η β w₀ 0 (k + 1)‖ ≤ R.g_max) :
    ∀ s ∈ Set.Icc (0 : ℝ) 1,
      Metric.ball (gdmInterp R.L η β w₀ 0 k s) (2 * R.g_max / R.γ) ⊆ R.U := by
  have hwkU : gdmW R.L η β w₀ 0 k ∈ R.U :=
    hwkB (Metric.mem_ball_self (div_pos (mul_pos two_pos R.g_max_pos) R.γ_pos))
  obtain ⟨_, hgmax_pos, _⟩ := R.pos_of_mem_U hwkU
  have hη_pos := (intervalI_eta_γmax_le R hwkU hβ1 hη1).1
  have hη_gmax := (intervalI_eta_γmax_le R hwkU hβ1 hη1).2.1
  have hΦ := lem_existence_of_projection_1_2_3 R hwkB hwk_sharp
  have hΦ_dist : ‖gdmW R.L η β w₀ 0 k - riverProj R (gdmW R.L η β w₀ 0 k)‖ ≤
      2 * R.g_max / R.γ := by
    have h1 := hΦ.2.1.1
    have h2 : 2 * ‖sharpProj R.v_d (gdmW R.L η β w₀ 0 k) (gradient R.L (gdmW R.L η β w₀ 0 k))‖ /
        (R.γ + 2 * R.γ_flat) ≤ 2 * R.g_max / R.γ := by
      refine div_le_div₀ (by positivity [R.g_max_pos]) (by linarith) R.γ_pos
        (by linarith [R.γ_flat_nonneg])
    exact h1.trans h2
  have hstep_dist : η * ‖gdmM R.L η β w₀ 0 (k + 1)‖ ≤ 2 * R.g_max / R.γ := by
    have h1mb : 0 < 1 - β := sub_pos.mpr hβ1
    have h400 : η * R.γ_max ≤ 400 := by
      have hdiv : 2 * (1 + β) / (1 - β) ≤ 400 := (div_le_iff₀ h1mb).mpr (by linarith)
      linarith
    have hη_bd : η ≤ 2 / R.γ := by
      rw [le_div_iff₀ R.γ_pos]
      have hsc : 200 * R.γ ≤ R.γ_max := by linarith [R.item2_scales.2.2.2]
      nlinarith [mul_le_mul_of_nonneg_left hsc hη_pos.le]
    exact (mul_le_mul hη_bd hm_next (norm_nonneg _) (by positivity [R.γ_pos])).trans_eq (by ring)
  intro s hs z hz
  have hinterp_dist : ‖gdmInterp R.L η β w₀ 0 k s - riverProj R (gdmW R.L η β w₀ 0 k)‖ ≤
      4 * R.g_max / R.γ := by
    have hsub : gdmInterp R.L η β w₀ 0 k s - riverProj R (gdmW R.L η β w₀ 0 k) =
        (gdmW R.L η β w₀ 0 k - riverProj R (gdmW R.L η β w₀ 0 k)) -
          (s * η) • gdmM R.L η β w₀ 0 (k + 1) := by
      rw [gdmInterp_def]; abel
    have htri := hsub ▸ norm_sub_le
      (gdmW R.L η β w₀ 0 k - riverProj R (gdmW R.L η β w₀ 0 k))
      ((s * η) • gdmM R.L η β w₀ 0 (k + 1))
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hs.1 hη_pos.le), mul_assoc] at htri
    have hmul : s * (η * ‖gdmM R.L η β w₀ 0 (k + 1)‖) ≤ 2 * R.g_max / R.γ :=
      (mul_le_of_le_one_left (mul_nonneg hη_pos.le (norm_nonneg _)) hs.2).trans hstep_dist
    linarith [show 2 * R.g_max / R.γ + 2 * R.g_max / R.γ = 4 * R.g_max / R.γ by ring]
  refine R.item1_ball _ hΦ.1.2 (Metric.mem_ball.mpr ?_)
  have hz' : dist z (gdmInterp R.L η β w₀ 0 k s) < 2 * R.g_max / R.γ := Metric.mem_ball.mp hz
  have h1 : dist (gdmInterp R.L η β w₀ 0 k s) (riverProj R (gdmW R.L η β w₀ 0 k)) ≤
      4 * R.g_max / R.γ := by simpa only [dist_eq_norm] using hinterp_dist
  linarith [dist_triangle z (gdmInterp R.L η β w₀ 0 k s) (riverProj R (gdmW R.L η β w₀ 0 k)),
    show 2 * R.g_max / R.γ + 4 * R.g_max / R.γ = 6 * R.g_max / R.γ by ring]

private lemma gdmInterp_grad_norm_step {d : ℕ} (R : RiverValleyLandscape d)
    {η β : ℝ} {w₀ : Euc d} (k : ℕ) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hs4 : 4 * paramS β R.κ R.γ_flat R.γ_max ≤ 1 - β)
    (hη1 : η ∈ intervalI1 β R.γ_max R.κ) (hη2 : η ∈ intervalI2 β R.γ_flat)
    (hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1, gdmInterp R.L η β w₀ 0 k s ∈ R.U)
    (hgrad_k_sharp : ‖sharpProj R.v_d (gdmW R.L η β w₀ 0 k)
      (gradient R.L (gdmW R.L η β w₀ 0 k))‖ ≤
        cEnd β R.κ * ‖flatProj R.v_d (gdmW R.L η β w₀ 0 k) (gradient R.L (gdmW R.L η β w₀ 0 k))‖)
    (hm_k_sharp : ‖sharpProj R.v_d (gdmW R.L η β w₀ 0 k) (gdmM R.L η β w₀ 0 (k + 1))‖ ≤
      cEnd β R.κ * (R.g_max / 3))
    (hm_next : ‖gdmM R.L η β w₀ 0 (k + 1)‖ ≤ R.g_max) :
    ‖gradient R.L (gdmW R.L η β w₀ 0 k)‖ ≤ R.g_max ∧
      ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖gradient R.L (gdmInterp R.L η β w₀ 0 k s)‖ ≤ R.g_max := by
  let w_k := gdmW R.L η β w₀ 0 k
  let m_next := gdmM R.L η β w₀ 0 (k + 1)
  have hwkU : w_k ∈ R.U := by simpa [w_k] using hseg 0 ⟨le_rfl, zero_le_one⟩
  have hη_pos := (intervalI_eta_γmax_le R hwkU hβ1 hη1).1
  have hη_gmax := (intervalI_eta_γmax_le R hwkU hβ1 hη1).2.1
  have hc_bd := cEnd_le_three_div_2048_mul_one_sub R hwkU hβ0 hβ1 hs4
  have hc_half : cEnd β R.κ ≤ 1 / 2 := by
    have := hc_bd.trans (mul_le_of_le_one_right (by norm_num) (by linarith : 1 - β ≤ 1))
    linarith
  have hgrad_k_half : ‖gradient R.L w_k‖ ≤ R.g_max / 2 := by
    have htri := norm_le_flatProj_add_sharpProj R.v_d w_k (gradient R.L w_k)
    have hflat := R.item1_flatGrad w_k hwkU
    have hsharp : ‖sharpProj R.v_d w_k (gradient R.L w_k)‖ ≤ (1 / 2 : ℝ) * (R.g_max / 3) :=
      hgrad_k_sharp.trans (mul_le_mul hc_half hflat (norm_nonneg _) (by norm_num))
    linarith [R.g_max_pos]
  have hgrad_k_le : ‖gradient R.L w_k‖ ≤ R.g_max := hgrad_k_half.trans (by linarith [R.g_max_pos])
  refine ⟨hgrad_k_le, fun s hs ↦ ?_⟩
  let z : ℝ → Euc d := fun r ↦ gdmInterp R.L η β w₀ 0 k r
  have hz_d : ∀ r : ℝ, HasDerivAt z (-η • m_next) r := fun r ↦ by
    rw [show z = fun t : ℝ ↦ w_k + t • (-η • m_next) by
      funext t; dsimp [z, w_k, m_next]; rw [gdmInterp_def]; module]
    simpa only [one_smul] using ((hasDerivAt_id' r).smul_const (-η • m_next)).const_add w_k
  have hg_cd : ContDiff ℝ 2 (gradient R.L) :=
    ((InnerProductSpace.toDual ℝ (Euc d)).symm.toContinuousLinearEquiv
      |>.toContinuousLinearMap.contDiff).comp
      (contDiff_succ_iff_fderiv.mp (R.L_contDiff_three : ContDiff ℝ ((2 : ℕ) + 1) R.L)).2.2
  have hcomp_d : ∀ r : ℝ, HasDerivAt (fun t ↦ gradient R.L (z t))
      (hessianOp R.L (z r) (-η • m_next)) r := fun r ↦ by
    rw [hessianOp_def]
    exact ((hg_cd.differentiable (by norm_num) (z r)).hasFDerivAt).comp_hasDerivAt r (hz_d r)
  have hderiv_bd : ∀ r ∈ Set.Icc (0 : ℝ) s,
      ‖hessianOp R.L (z r) (-η • m_next)‖ ≤ (1 / 8 : ℝ) * R.g_max := fun r hr ↦ by
    have hr1 : r ∈ Set.Icc (0 : ℝ) 1 := ⟨hr.1, hr.2.trans hs.2⟩
    have hzrU : z r ∈ R.U := hseg r hr1
    rw [map_smul, norm_smul, Real.norm_of_nonpos (neg_lt_zero.mpr hη_pos).le, neg_neg]
    have hsplit : hessianOp R.L (z r) m_next =
        hessianOp R.L (z r) (flatProj R.v_d (z r) m_next) +
          hessianOp R.L (z r) (sharpProj R.v_d (z r) m_next) := by
      conv_lhs => rw [← flatProj_add_sharpProj R.v_d (z r) m_next, map_add]
    have hflat_bd : ‖hessianOp R.L (z r) (flatProj R.v_d (z r) m_next)‖ ≤
        R.γ_flat * R.g_max := by
      have hvu := R.v_d_unit (z r) hzrU
      let lam_d := hessianEigenvalue R.L R.L_contDiff_two (z r) ⟨d - 1, by have := R.hd; omega⟩
      have heig : hessianOp R.L (z r) (flatProj R.v_d (z r) m_next) =
          lam_d • flatProj R.v_d (z r) m_next := by
        rw [flatProj_apply_of_norm_eq_one hvu m_next, map_smul, R.v_d_eig (z r) hzrU, smul_comm,
          ← flatProj_apply_of_norm_eq_one hvu m_next]
      rw [heig, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (R.item2_eigs (z r) hzrU).2.2.le
        ((norm_flatProj_apply_le R.v_d (z r) m_next).trans hm_next)
        (norm_nonneg _) R.γ_flat_nonneg
    have hch : ‖sharpProj R.v_d (z r) - sharpProj R.v_d w_k‖ ≤ η * R.γ * R.κ := by
      simpa [z, w_k, gdmInterp_zero] using (lem_change_sharp R η β w₀ k hη_pos.le hseg
        hm_next hr1 ⟨le_rfl, zero_le_one⟩).1
    have hsharp_m : ‖sharpProj R.v_d (z r) m_next‖ ≤
        η * R.γ * R.κ * R.g_max + cEnd β R.κ * (R.g_max / 3) := by
      have htri := norm_le_norm_sub_add (sharpProj R.v_d (z r) m_next) (sharpProj R.v_d w_k m_next)
      have hdiff : ‖sharpProj R.v_d (z r) m_next - sharpProj R.v_d w_k m_next‖ ≤
          η * R.γ * R.κ * R.g_max :=
        ((ContinuousLinearMap.le_opNorm _ m_next).trans
          (mul_le_mul hch hm_next (norm_nonneg _) (by positivity [R.γ_pos, R.κ_nonneg])))
      linarith
    have hsharp_bd : ‖hessianOp R.L (z r) (sharpProj R.v_d (z r) m_next)‖ ≤
        R.γ_max * (η * R.γ * R.κ * R.g_max + cEnd β R.κ * (R.g_max / 3)) :=
      (R.norm_hessianOp_apply_le hzrU _).trans
        (mul_le_mul_of_nonneg_left hsharp_m R.γ_max_nonneg)
    have hη_γ_κ : η * R.γ * R.κ ≤ (1 / 2048 : ℝ) * (1 - β) := by
      linarith [(eta_gamma_kappa_le_cEnd_div_three R hzrU hβ0 hβ1 hη1).1, hc_bd]
    have hη_gf : η * R.γ_flat ≤ 1 / 16 := by
      have h2 := prop_useful_properties_item2 hη2
      have hC := paramC_ge_six hβ0 hβ1
      have h1 : 2 * (1 + 6 * paramC β) ≥ 2 := by linarith
      nlinarith [mul_nonneg hη_pos.le R.γ_flat_nonneg]
    have h1mb : 0 < 1 - β := sub_pos.mpr hβ1
    have ht1 : η * (R.γ_flat * R.g_max) ≤ (1 / 16 : ℝ) * R.g_max := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hη_gf R.g_max_pos.le
    have ht2 : η * (R.γ_max * (η * R.γ * R.κ * R.g_max + cEnd β R.κ * (R.g_max / 3))) ≤
        (1 / 256 : ℝ) * R.g_max := by
      have h_in : η * R.γ * R.κ * R.g_max + cEnd β R.κ * (R.g_max / 3) ≤
          (1 / 1024 : ℝ) * (1 - β) * R.g_max := by
        linarith [mul_le_mul_of_nonneg_right hη_γ_κ R.g_max_pos.le,
          mul_le_mul_of_nonneg_right hc_bd (div_nonneg R.g_max_pos.le (by norm_num : (0 : ℝ) ≤ 3))]
      have h_nonneg : 0 ≤ η * R.γ * R.κ * R.g_max + cEnd β R.κ * (R.g_max / 3) := by
        have := R.κ_nonneg; have := R.γ_pos.le; have := R.g_max_pos.le
        have := (paramB_pos hβ1).le; rw [cEnd_def]; positivity
      have h_mul := mul_le_mul hη_gmax.le h_in h_nonneg (div_nonneg (by linarith) h1mb.le)
      have h_eq : (2 * (1 + β) / (1 - β)) * ((1 / 1024 : ℝ) * (1 - β) * R.g_max) =
          ((1 + β) / 512) * R.g_max := by field_simp [h1mb.ne']; ring
      rw [h_eq] at h_mul
      have h_num : ((1 + β) / 512) * R.g_max ≤ (1 / 256 : ℝ) * R.g_max :=
        mul_le_mul_of_nonneg_right (by linarith) R.g_max_pos.le
      nlinarith [h_mul, h_num, show η * (R.γ_max * (η * R.γ * R.κ * R.g_max +
        cEnd β R.κ * (R.g_max / 3))) =
        (η * R.γ_max) * (η * R.γ * R.κ * R.g_max + cEnd β R.κ * (R.g_max / 3)) by ring]
    have htri' : ‖hessianOp R.L (z r) m_next‖ ≤ R.γ_flat * R.g_max +
        R.γ_max * (η * R.γ * R.κ * R.g_max + cEnd β R.κ * (R.g_max / 3)) := by
      rw [hsplit]; exact (norm_add_le _ _).trans (add_le_add hflat_bd hsharp_bd)
    have hmul' := mul_le_mul_of_nonneg_left htri' hη_pos.le
    rw [mul_add] at hmul'
    linarith [R.g_max_pos]
  have hmvt := (convex_Icc (0 : ℝ) s).norm_image_sub_le_of_norm_deriv_le
    (fun r _ ↦ (hcomp_d r).differentiableAt)
    (fun r hr ↦ by rw [(hcomp_d r).deriv]; exact hderiv_bd r hr)
    ⟨le_rfl, hs.1⟩ ⟨hs.1, le_rfl⟩
  rw [sub_zero, Real.norm_of_nonneg hs.1] at hmvt
  have hmvt' : ‖gradient R.L (z s) - gradient R.L w_k‖ ≤ (1 / 8 : ℝ) * R.g_max := by
    simpa [z, w_k, gdmInterp_zero] using hmvt.trans (mul_le_of_le_one_right (by positivity
      [R.g_max_pos]) hs.2)
  linarith [norm_le_norm_sub_add (gradient R.L (z s)) (gradient R.L w_k)]

/-! ### 3. Main Simultaneous Induction and `lem: flat dominance momentum` -/

private lemma gdm_induction_step_base {d : ℕ} (R : RiverValleyLandscape d)
    {η β : ℝ} {w₀ : Euc d} (hw₀ : w₀ ∈ R.M) (hβ0 : 0 < β) (hβ99 : β ≤ 99 / 100)
    (hs4 : 4 * paramS β R.κ R.γ_flat R.γ_max ≤ 1 - β)
    (hη : η ∈ intervalI β R.γ_max R.γ_flat R.κ) :
    ∀ k : ℕ,
      (∀ s ∈ Set.Icc (0 : ℝ) 1,
        Metric.ball (gdmInterp R.L η β w₀ 0 k s) (2 * R.g_max / R.γ) ⊆ R.U) ∧
      (‖gradient R.L (gdmW R.L η β w₀ 0 k)‖ ≤ R.g_max ∧
        ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖gradient R.L (gdmInterp R.L η β w₀ 0 k s)‖ ≤ R.g_max) ∧
      (let w_k := gdmW R.L η β w₀ 0 k
       let w_next := gdmW R.L η β w₀ 0 (k + 1)
       let w_prev := gdmW R.L η β w₀ 0 (k - 1)
       let m_k := gdmM R.L η β w₀ 0 k
       let m_next := gdmM R.L η β w₀ 0 (k + 1)
       let lam : Fin (d - 1) → ℝ := fun i ↦
         hessianEigenvalue R.L R.L_contDiff_two w_k ⟨i.1, by have := R.hd; omega⟩
       let qbar : ℝ := qBar R.hd β η lam
       ‖sharpWeightedVec R β η w_k (sharpStateVec R w_next m_next)‖ ≤
         (1 - qbar / 2) * (1 + paramA β * R.κ ^ (3 / 16 : ℝ)) *
           ‖sharpWeightedVec R β η w_prev (sharpStateVec R w_k m_k)‖ +
         paramB β * R.κ ^ (15 / 16 : ℝ) * ‖stackVec (β • m_k) ((1 - β) • gradient R.L w_k)‖) ∧
      ‖((1 - β) * ∑ r ∈ Finset.range (k + 1), β ^ r) •
            flatProj R.v_d (gdmW R.L η β w₀ 0 k) (gradient R.L (gdmW R.L η β w₀ 0 k)) -
          flatProj R.v_d (gdmW R.L η β w₀ 0 k) (gdmM R.L η β w₀ 0 (k + 1))‖ ≤
        bSeq β η R.γ_flat k *
          ‖flatProj R.v_d (gdmW R.L η β w₀ 0 k) (gradient R.L (gdmW R.L η β w₀ 0 k))‖ ∧
      (∀ τ ∈ Set.Icc (0 : ℝ) 1,
        ‖flatProj R.v_d (gdmInterp R.L η β w₀ 0 k τ)
              (gradient R.L (gdmInterp R.L η β w₀ 0 k τ)) -
            flatProj R.v_d (gdmW R.L η β w₀ 0 k) (gradient R.L (gdmW R.L η β w₀ 0 k))‖ ≤
          qUnderSeq β η R.γ_flat k *
            ‖flatProj R.v_d (gdmW R.L η β w₀ 0 k) (gradient R.L (gdmW R.L η β w₀ 0 k))‖ ∧
        (1 - qUnderSeq β η R.γ_flat k) *
            ‖flatProj R.v_d (gdmW R.L η β w₀ 0 k) (gradient R.L (gdmW R.L η β w₀ 0 k))‖ ≤
          ‖flatProj R.v_d (gdmInterp R.L η β w₀ 0 k τ)
            (gradient R.L (gdmInterp R.L η β w₀ 0 k τ))‖) ∧
      (‖sharpWeightedVec R β η (gdmW R.L η β w₀ 0 k)
          (sharpStateVec R (gdmW R.L η β w₀ 0 (k + 1)) (gdmM R.L η β w₀ 0 (k + 1)))‖ ≤
        cEnd β R.κ * ‖flatProj R.v_d (gdmW R.L η β w₀ 0 (k + 1))
          (gradient R.L (gdmW R.L η β w₀ 0 (k + 1)))‖ ∧
       max ‖sharpProj R.v_d (gdmW R.L η β w₀ 0 (k + 1))
            (gradient R.L (gdmW R.L η β w₀ 0 (k + 1)))‖
          ‖sharpProj R.v_d (gdmW R.L η β w₀ 0 (k + 1)) (gdmM R.L η β w₀ 0 (k + 1))‖ ≤
        cEnd β R.κ * ‖flatProj R.v_d (gdmW R.L η β w₀ 0 (k + 1))
          (gradient R.L (gdmW R.L η β w₀ 0 (k + 1)))‖) := by
  have hβ1 : β < 1 := lt_of_le_of_lt hβ99 (by norm_num)
  have hη' := hη
  rw [intervalI_def] at hη'
  obtain ⟨⟨⟨hη1, hη2⟩, hη3⟩, hη4⟩ := hη'
  have hw₀U : w₀ ∈ R.U := R.M_subset_U hw₀
  have hs_le : paramS β R.κ R.γ_flat R.γ_max ≤ 1 - β := by
    linarith [(paramS_pos R hw₀U hβ0 hβ1).le]
  have hc_nn : 0 ≤ cEnd β R.κ := by
    rw [cEnd_def]; exact mul_nonneg (mul_nonneg zero_le_three (paramB_pos hβ1).le)
      (Real.rpow_nonneg R.κ_nonneg _)
  have hrad_pos : 0 < 2 * R.g_max / R.γ := div_pos (mul_pos two_pos R.g_max_pos) R.γ_pos
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    have hwkB : Metric.ball (gdmW R.L η β w₀ 0 k) (2 * R.g_max / R.γ) ⊆ R.U := by
      cases k with
      | zero =>
        rw [gdmW_zero]
        intro z hz; refine R.item1_ball w₀ hw₀ (Metric.mem_ball.mpr ?_)
        exact lt_of_lt_of_le (Metric.mem_ball.mp hz)
          (div_le_div_of_nonneg_right (by linarith [R.g_max_pos]) R.γ_pos.le)
      | succ n =>
        simpa only [gdmInterp_one] using (ih n (Nat.lt_succ_self n)).1 1 ⟨zero_le_one, le_rfl⟩
    have hwkU : gdmW R.L η β w₀ 0 k ∈ R.U := hwkB (Metric.mem_ball_self hrad_pos)
    have hprev_U : gdmW R.L η β w₀ 0 (k - 1) ∈ R.U := by
      cases k with
      | zero => simpa using hw₀U
      | succ n =>
        rw [Nat.add_sub_cancel]
        exact (ih n (Nat.lt_succ_self n)).1 0 ⟨le_rfl, zero_le_one⟩
          (by rw [gdmInterp_zero]; exact Metric.mem_ball_self hrad_pos)
    have hsharp_k : max
        ‖sharpProj R.v_d (gdmW R.L η β w₀ 0 k) (gradient R.L (gdmW R.L η β w₀ 0 k))‖
        ‖sharpProj R.v_d (gdmW R.L η β w₀ 0 k) (gdmM R.L η β w₀ 0 k)‖ ≤
        cEnd β R.κ * ‖flatProj R.v_d (gdmW R.L η β w₀ 0 k)
          (gradient R.L (gdmW R.L η β w₀ 0 k))‖ := by
      cases k with
      | zero =>
        rw [gdmW_zero, gdmM_zero, R.sharpProj_gradient_eq_zero_of_mem hw₀, map_zero, norm_zero,
          max_self]
        exact mul_nonneg hc_nn (norm_nonneg _)
      | succ n => exact (ih n (Nat.lt_succ_self n)).2.2.2.2.2.2
    have hI4_prev : ‖sharpWeightedVec R β η (gdmW R.L η β w₀ 0 (k - 1))
        (sharpStateVec R (gdmW R.L η β w₀ 0 k) (gdmM R.L η β w₀ 0 k))‖ ≤
        cEnd β R.κ * ‖flatProj R.v_d (gdmW R.L η β w₀ 0 k)
          (gradient R.L (gdmW R.L η β w₀ 0 k))‖ := by
      cases k with
      | zero =>
        have hst0 : sharpStateVec R (gdmW R.L η β w₀ 0 0) (gdmM R.L η β w₀ 0 0) = 0 := by
          rw [← norm_eq_zero]
          have hsq : ‖sharpStateVec R (gdmW R.L η β w₀ 0 0) (gdmM R.L η β w₀ 0 0)‖ ^ 2 = 0 := by
            rw [norm_sharpStateVec_sq, gdmW_zero, gdmM_zero,
              R.sharpProj_gradient_eq_zero_of_mem hw₀, map_zero, norm_zero]; norm_num
          exact sq_eq_zero_iff.mp hsq
        rw [hst0, sharpWeightedVec_def, map_zero, map_zero, norm_zero]
        exact mul_nonneg hc_nn (norm_nonneg _)
      | succ n =>
        rw [Nat.add_sub_cancel]
        exact (ih n (Nat.lt_succ_self n)).2.2.2.2.2.1
    have hwk_sharp_le_half : ‖sharpProj R.v_d (gdmW R.L η β w₀ 0 k)
        (gradient R.L (gdmW R.L η β w₀ 0 k))‖ ≤ (1 / 2 : ℝ) * (R.g_max / 3) := by
      have hc_lt := (prop_useful_properties_item6 R hwkU hβ0 hβ1 hs_le).2
      have h1 := (le_max_left _ _).trans hsharp_k
      have h2 := R.item1_flatGrad _ hwkU
      exact h1.trans (mul_le_mul (lt_of_lt_of_le hc_lt (min_le_right _ _)).le h2
        (norm_nonneg _) (by norm_num))
    have hwk_sharp_lt : ‖sharpProj R.v_d (gdmW R.L η β w₀ 0 k)
        (gradient R.L (gdmW R.L η β w₀ 0 k))‖ < R.g_max := by
      linarith [hwk_sharp_le_half, R.g_max_pos]
    have hm_k_sharp : ‖sharpProj R.v_d (gdmW R.L η β w₀ 0 k) (gdmM R.L η β w₀ 0 (k + 1))‖ ≤
        cEnd β R.κ * (R.g_max / 3) := by
      rw [gdmM_succ, map_add, map_smul, map_smul]
      have htri := norm_add_le
        (β • sharpProj R.v_d (gdmW R.L η β w₀ 0 k) (gdmM R.L η β w₀ 0 k))
        ((1 - β) • sharpProj R.v_d (gdmW R.L η β w₀ 0 k)
          (gradient R.L (gdmW R.L η β w₀ 0 k)))
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hβ0.le,
        Real.norm_of_nonneg (sub_pos.mpr hβ1).le] at htri
      have hle1 : ‖sharpProj R.v_d (gdmW R.L η β w₀ 0 k)
          (gdmM R.L η β w₀ 0 k)‖ ≤ cEnd β R.κ * (R.g_max / 3) :=
        ((le_max_right _ _).trans hsharp_k).trans
          (mul_le_mul_of_nonneg_left (R.item1_flatGrad _ hwkU) hc_nn)
      have hle2 : ‖sharpProj R.v_d (gdmW R.L η β w₀ 0 k)
          (gradient R.L (gdmW R.L η β w₀ 0 k))‖ ≤ cEnd β R.κ * (R.g_max / 3) :=
        ((le_max_left _ _).trans hsharp_k).trans
          (mul_le_mul_of_nonneg_left (R.item1_flatGrad _ hwkU) hc_nn)
      nlinarith
    have hgrad_k_le : ‖gradient R.L (gdmW R.L η β w₀ 0 k)‖ ≤ R.g_max := by
      have htri := norm_le_flatProj_add_sharpProj R.v_d (gdmW R.L η β w₀ 0 k)
        (gradient R.L (gdmW R.L η β w₀ 0 k))
      have := R.item1_flatGrad _ hwkU
      linarith [R.g_max_pos]
    have hgrad_le_pref : ∀ j ≤ k, ‖gradient R.L (gdmW R.L η β w₀ 0 j)‖ ≤ R.g_max := fun j hj ↦ by
      rcases eq_or_lt_of_le hj with rfl | hjlt
      · exact hgrad_k_le
      · exact (ih j hjlt).2.1.1
    have hm_next : ‖gdmM R.L η β w₀ 0 (k + 1)‖ ≤ R.g_max :=
      lem_uniform_momentum_bound R hβ0.le hβ1 hgrad_le_pref
    have hball_k := gdmInterp_ball_step R k hβ99 hβ1 hη1 hwkB hwk_sharp_lt hm_next
    have hseg_k : ∀ s ∈ Set.Icc (0 : ℝ) 1, gdmInterp R.L η β w₀ 0 k s ∈ R.U := fun s hs ↦
      hball_k s hs (Metric.mem_ball_self hrad_pos)
    have hseg_all : ∀ j ≤ k, ∀ s ∈ Set.Icc (0 : ℝ) 1, gdmInterp R.L η β w₀ 0 j s ∈ R.U :=
      fun j hj s hs ↦ by
        rcases eq_or_lt_of_le hj with rfl | hjlt
        · exact hseg_k s hs
        · exact (ih j hjlt).1 s hs (Metric.mem_ball_self hrad_pos)
    have hgrad_k := gdmInterp_grad_norm_step R k hβ0 hβ1 hs4 hη1 hη2 hseg_k
      ((le_max_left _ _).trans hsharp_k) hm_k_sharp hm_next
    have hI1_k := lem_sharp_direction R w₀ k hβ0 hβ1 hη1 hseg_all hgrad_le_pref hgrad_k.2
    have hI3_k : ‖((1 - β) * ∑ r ∈ Finset.range (k + 1), β ^ r) •
          flatProj R.v_d (gdmW R.L η β w₀ 0 k) (gradient R.L (gdmW R.L η β w₀ 0 k)) -
        flatProj R.v_d (gdmW R.L η β w₀ 0 k) (gdmM R.L η β w₀ 0 (k + 1))‖ ≤
        bSeq β η R.γ_flat k *
          ‖flatProj R.v_d (gdmW R.L η β w₀ 0 k) (gradient R.L (gdmW R.L η β w₀ 0 k))‖ := by
      cases k with
      | zero =>
        rw [Finset.sum_range_one, pow_zero, mul_one, gdmM_succ, gdmM_zero, smul_zero, zero_add,
          map_smul, sub_self, norm_zero]
        exact mul_nonneg (bSeq_nonneg hβ0.le hβ1 (intervalI_eta_γmax_le R hwkU hβ1 hη1).1.le
          R.γ_flat_nonneg 0) (norm_nonneg _)
      | succ n =>
        have hstep1 := lem_induction_1 R w₀ (n + 1) (Nat.succ_pos n) hβ0 hβ1 hs_le hη1 hη2 hη3
          hw₀ (fun j hj ↦ hseg_all j (hj.trans (Nat.sub_le _ _)))
          (fun j hj ↦ hgrad_le_pref j (hj.trans (Nat.sub_le _ _)))
          (ih n (Nat.lt_succ_self n)).2.1.2
          (fun j hj ↦ ((ih j (Nat.lt_of_le_of_lt (by omega : j ≤ n) (Nat.lt_succ_self n))).2.2.2.2.1
            1 ⟨zero_le_one, le_rfl⟩).2.trans_eq (by simp [gdmInterp_one]))
          (fun j hj ↦ (ih j (Nat.lt_of_le_of_lt (by omega : j ≤ n) (Nat.lt_succ_self n))).2.2.2.1)
          (fun m hm ↦ by
            cases m with
            | zero =>
              rw [gdmW_zero, gdmM_zero, R.sharpProj_gradient_eq_zero_of_mem hw₀,
                map_zero, norm_zero, max_self]
              exact mul_nonneg hc_nn (norm_nonneg _)
            | succ r =>
              exact (ih r (by omega)).2.2.2.2.2.2)
        dsimp only at hstep1; simp only [Nat.add_sub_cancel] at hstep1
        have hble := bSeq_succ_le hβ0 hβ1 R.κ_nonneg R.γ_pos.le R.item2_scales.1 hη2 hη3 n
        exact hstep1.trans (mul_le_mul_of_nonneg_right hble (norm_nonneg _))
    have hI2_interp_k : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
        ‖flatProj R.v_d (gdmInterp R.L η β w₀ 0 k τ)
              (gradient R.L (gdmInterp R.L η β w₀ 0 k τ)) -
            flatProj R.v_d (gdmW R.L η β w₀ 0 k) (gradient R.L (gdmW R.L η β w₀ 0 k))‖ ≤
          qUnderSeq β η R.γ_flat k *
            ‖flatProj R.v_d (gdmW R.L η β w₀ 0 k) (gradient R.L (gdmW R.L η β w₀ 0 k))‖ ∧
        (1 - qUnderSeq β η R.γ_flat k) *
            ‖flatProj R.v_d (gdmW R.L η β w₀ 0 k) (gradient R.L (gdmW R.L η β w₀ 0 k))‖ ≤
          ‖flatProj R.v_d (gdmInterp R.L η β w₀ 0 k τ)
            (gradient R.L (gdmInterp R.L η β w₀ 0 k τ))‖ := fun τ hτ ↦ by
      have hstep2 := lem_induction_2 R w₀ k hβ0 hβ1 hs_le hη1 hη2 hseg_k hgrad_le_pref
        hgrad_k.2
        (fun j hj ↦ ((ih j hj).2.2.2.2.1 1 ⟨zero_le_one, le_rfl⟩).2.trans_eq
          (by simp [gdmInterp_one]))
        (fun j hj ↦ by
          rcases eq_or_lt_of_le hj with rfl | hjlt
          · exact hI3_k
          · exact (ih j hjlt).2.2.2.1)
        (fun m hm ↦ by
          cases m with
          | zero =>
            rw [gdmW_zero, gdmM_zero, R.sharpProj_gradient_eq_zero_of_mem hw₀, map_zero, norm_zero,
              max_self]
            exact mul_nonneg hc_nn (norm_nonneg _)
          | succ r => exact (ih r (by omega)).2.2.2.2.2.2)
        hτ
      dsimp only at hstep2
      have hqle := qtildeUnder_le_qUnderSeq R hβ0 hβ1 hwkU hη1 hη2 hη3 k
      dsimp only at hqle
      refine ⟨hstep2.1.trans (mul_le_mul_of_nonneg_right hqle (norm_nonneg _)), ?_⟩
      exact (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)).trans hstep2.2
    have hI2_k : (1 - qUnderSeq β η R.γ_flat k) *
        ‖flatProj R.v_d (gdmW R.L η β w₀ 0 k) (gradient R.L (gdmW R.L η β w₀ 0 k))‖ ≤
        ‖flatProj R.v_d (gdmW R.L η β w₀ 0 (k + 1))
          (gradient R.L (gdmW R.L η β w₀ 0 (k + 1)))‖ := by
      simpa only [gdmInterp_one] using (hI2_interp_k 1 ⟨zero_le_one, le_rfl⟩).2
    have hI4_k := lem_induction_3 R w₀ k hβ0 hβ1 hs4 hη1 hη2 hη3 hη4 hprev_U hwkU hI1_k hI2_k
      hI3_k hI4_prev
    exact ⟨hball_k, hgrad_k, hI1_k, hI3_k, hI2_interp_k, hI4_k⟩

/-- Neighborhood containment `Metric.ball (gdmInterp R.L η β w₀ 0 k τ) (2 * R.g_max / R.γ) ⊆ R.U`
along the entire interpolated GD-M trajectory. -/
theorem gdmInterp_ball_subset_U {d : ℕ} (R : RiverValleyLandscape d)
    {η β : ℝ} {w₀ : EuclideanSpace ℝ (Fin d)} (hw₀ : w₀ ∈ R.M)
    (hβ0 : 0 < β) (hβ99 : β ≤ 99 / 100) (hs4 : 4 * paramS β R.κ R.γ_flat R.γ_max ≤ 1 - β)
    (hη : η ∈ intervalI β R.γ_max R.γ_flat R.κ)
    (k : ℕ) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    Metric.ball (gdmInterp R.L η β w₀ 0 k τ) (2 * R.g_max / R.γ) ⊆ R.U :=
  (gdm_induction_step_base R hw₀ hβ0 hβ99 hs4 hη k).1 τ hτ

/-- Uniform gradient bound `‖gradient R.L (gdmInterp R.L η β w₀ 0 k τ)‖ ≤ R.g_max`
along the entire interpolated GD-M trajectory. -/
theorem gdmInterp_grad_norm_le {d : ℕ} (R : RiverValleyLandscape d)
    {η β : ℝ} {w₀ : EuclideanSpace ℝ (Fin d)} (hw₀ : w₀ ∈ R.M)
    (hβ0 : 0 < β) (hβ99 : β ≤ 99 / 100) (hs4 : 4 * paramS β R.κ R.γ_flat R.γ_max ≤ 1 - β)
    (hη : η ∈ intervalI β R.γ_max R.γ_flat R.κ)
    (k : ℕ) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    ‖gradient R.L (gdmInterp R.L η β w₀ 0 k τ)‖ ≤ R.g_max :=
  (gdm_induction_step_base R hw₀ hβ0 hβ99 hs4 hη k).2.1.2 τ hτ

/-- Variation bound `‖G_{k,τ} - G_k‖ ≤ qUnderSeq β η R.γ_flat k * ‖G_k‖` for the flat
gradient component along each interpolation interval. -/
theorem gdmInterp_flatGrad_diff_le {d : ℕ} (R : RiverValleyLandscape d)
    {η β : ℝ} {w₀ : EuclideanSpace ℝ (Fin d)} (hw₀ : w₀ ∈ R.M)
    (hβ0 : 0 < β) (hβ99 : β ≤ 99 / 100) (hs4 : 4 * paramS β R.κ R.γ_flat R.γ_max ≤ 1 - β)
    (hη : η ∈ intervalI β R.γ_max R.γ_flat R.κ)
    (k : ℕ) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    ‖flatProj R.v_d (gdmInterp R.L η β w₀ 0 k τ)
          (gradient R.L (gdmInterp R.L η β w₀ 0 k τ)) -
        flatProj R.v_d (gdmW R.L η β w₀ 0 k) (gradient R.L (gdmW R.L η β w₀ 0 k))‖ ≤
      qUnderSeq β η R.γ_flat k *
        ‖flatProj R.v_d (gdmW R.L η β w₀ 0 k) (gradient R.L (gdmW R.L η β w₀ 0 k))‖ :=
  ((gdm_induction_step_base R hw₀ hβ0 hβ99 hs4 hη k).2.2.2.2.1 τ hτ).1

private lemma gradient_contDiff_two {d : ℕ} (R : RiverValleyLandscape d) :
    ContDiff ℝ 2 (gradient R.L) :=
  ((InnerProductSpace.toDual ℝ (Euc d)).symm.toContinuousLinearEquiv
    |>.toContinuousLinearMap.contDiff).comp
    (contDiff_succ_iff_fderiv.mp (R.L_contDiff_three : ContDiff ℝ ((2 : ℕ) + 1) R.L)).2.2

private lemma differentiableAt_hessianOp {d : ℕ} (R : RiverValleyLandscape d) (z : Euc d) :
    DifferentiableAt ℝ (hessianOp R.L) z :=
  (show hessianOp R.L = fderiv ℝ (gradient R.L) from funext (hessianOp_def R.L)) ▸
    ((gradient_contDiff_two R).fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero z

private lemma norm_fderiv_hessianOp_apply_le {d : ℕ} (R : RiverValleyLandscape d)
    {z : Euc d} (hz : z ∈ R.U) (u v : Euc d) :
    ‖fderiv ℝ (hessianOp R.L) z u v‖ ≤ (R.κ * R.γ ^ 2 / (2 * R.g_max)) * ‖u‖ * ‖v‖ := by
  let X : Euc d := fderiv ℝ (hessianOp R.L) z u v
  by_cases hX : X = 0
  · rw [show fderiv ℝ (hessianOp R.L) z u v = X from rfl, hX, norm_zero]
    have := R.κ_nonneg; have := R.γ_pos.le; have := R.g_max_pos.le; positivity
  have hd_fderiv : Differentiable ℝ (fderiv ℝ R.L) := ((contDiff_succ_iff_fderiv.mp
    (R.L_contDiff_two : ContDiff ℝ ((1 : ℕ) + 1) R.L)).2.2).differentiable one_ne_zero
  let toDualSymm : StrongDual ℝ (Euc d) →L[ℝ] Euc d :=
    (InnerProductSpace.toDual ℝ (Euc d)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have h1 : ∀ y : Euc d, ⟪hessianOp R.L y v, X⟫ = iteratedFDeriv ℝ 2 R.L y ![v, X] := fun y ↦ by
    have hfg : fderiv ℝ (gradient R.L) y = toDualSymm.comp (fderiv ℝ (fderiv ℝ R.L) y) :=
      (toDualSymm.hasFDerivAt.comp y (hd_fderiv y).hasFDerivAt).fderiv
    rw [hessianOp_def, hfg, ContinuousLinearMap.comp_apply]
    change ⟪(InnerProductSpace.toDual ℝ (Euc d)).symm (fderiv ℝ (fderiv ℝ R.L) y v), X⟫ = _
    rw [InnerProductSpace.toDual_symm_apply, iteratedFDeriv_two_apply]; rfl
  have h2_diff : Differentiable ℝ (iteratedFDeriv ℝ 2 R.L) :=
    R.L_contDiff_three.differentiable_iteratedFDeriv (m := 2) (by norm_num)
  have hd_lhs : HasFDerivAt (fun y ↦ iteratedFDeriv ℝ 2 R.L y ![v, X])
      ((innerSL ℝ X).comp ((ContinuousLinearMap.apply ℝ (Euc d) v).comp
        (fderiv ℝ (hessianOp R.L) z))) z :=
    ((innerSL ℝ X).hasFDerivAt.comp z ((ContinuousLinearMap.apply ℝ (Euc d) v).hasFDerivAt.comp
      z (differentiableAt_hessianOp R z).hasFDerivAt)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by dsimp; rw [real_inner_comm, h1])
  have huniq := congrArg (fun L : Euc d →L[ℝ] ℝ ↦ L u) (hd_lhs.unique
    (((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ Euc d) ℝ ![v, X]).differentiableAt.comp
      z (h2_diff z)).hasFDerivAt))
  have hsq : ‖X‖ ^ 2 = iteratedFDeriv ℝ 3 R.L z (Fin.cons u ![v, X]) := by
    have hfg : ⟪X, X⟫ = fderiv ℝ (fun y ↦ iteratedFDeriv ℝ 2 R.L y ![v, X]) z u := by
      simpa only [X, Function.comp_def, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.apply_apply, ContinuousMultilinearMap.apply_apply,
        innerSL_apply_apply, real_inner_comm] using huniq
    rw [← real_inner_self_eq_norm_sq, hfg, (h2_diff z).iteratedFDeriv_succ_apply_left']; rfl
  have hop := (iteratedFDeriv ℝ 3 R.L z).le_opNorm (Fin.cons u ![v, X])
  rw [Fin.prod_univ_three] at hop
  exact le_of_mul_le_mul_right (by rw [← sq, hsq]; exact (le_abs_self _).trans ((by simpa
    [Real.norm_eq_abs, mul_assoc] using hop : |iteratedFDeriv ℝ 3 R.L z (Fin.cons u ![v, X])| ≤
    _).trans ((mul_le_mul_of_nonneg_right (R.item3_spin z hz).2 (by positivity)).trans_eq
    (by ring)))) (norm_pos_iff.mpr hX)

private lemma gradient_interp_taylor_remainder_le {d : ℕ} (R : RiverValleyLandscape d)
    {η β : ℝ} (w₀ : Euc d) (k : ℕ) (hη_pos : 0 < η)
    (hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1, gdmInterp R.L η β w₀ 0 k s ∈ R.U)
    (hm_next : ‖gdmM R.L η β w₀ 0 (k + 1)‖ ≤ R.g_max)
    {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    let g₀ := gradient R.L (gdmW R.L η β w₀ 0 k)
    let g₁ := gradient R.L (gdmW R.L η β w₀ 0 (k + 1))
    let gτ := gradient R.L (gdmInterp R.L η β w₀ 0 k τ)
    ‖gτ - ((1 - τ) • g₀ + τ • g₁)‖ ≤
      (R.κ * (η * R.γ) ^ 2 / 4) * ‖gdmM R.L η β w₀ 0 (k + 1)‖ := by
  intro g₀ g₁ gτ
  let w_k := gdmW R.L η β w₀ 0 k
  let m_next := gdmM R.L η β w₀ 0 (k + 1)
  let z : ℝ → Euc d := fun s ↦ gdmInterp R.L η β w₀ 0 k s
  let g : ℝ → Euc d := fun s ↦ gradient R.L (z s)
  have hz_d : ∀ t : ℝ, HasDerivAt z (-η • m_next) t := fun t ↦ by
    rw [show z = fun s : ℝ ↦ w_k + s • (-η • m_next) by
      funext s; dsimp [z, w_k, m_next]; rw [gdmInterp_def]; module]
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (-η • m_next)).const_add w_k
  have hg_cd_2 : ContDiff ℝ 2 (gradient R.L) := gradient_contDiff_two R
  have hg_cd : ContDiff ℝ 2 g := by
    have hz_eq : z = fun s : ℝ ↦ w_k + s • (-η • m_next) := funext fun s ↦ by
      dsimp [z, w_k, m_next]; rw [gdmInterp_def]; module
    have hg_eq : g = gradient R.L ∘ fun s : ℝ ↦ w_k + s • (-η • m_next) := by
      funext s; simp only [Function.comp_apply, g, hz_eq]
    rw [hg_eq]
    exact hg_cd_2.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hhess_d : Differentiable ℝ (hessianOp R.L) := by
    rw [show hessianOp R.L = fderiv ℝ (gradient R.L) from funext (hessianOp_def R.L)]
    exact (hg_cd_2.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  let hvec : Euc d := -η • m_next
  let B : ℝ := (R.κ * (η * R.γ) ^ 2 / 2) * ‖m_next‖
  have hB_nn : 0 ≤ B := by have := R.κ_nonneg; positivity
  have hg_dd : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖fderiv ℝ (fderiv ℝ g) s‖ ≤ B := fun s hs ↦ by
    have hg1 : fderiv ℝ g = fun t ↦
        (ContinuousLinearMap.id ℝ ℝ).smulRight (hessianOp R.L (z t) hvec) := by
      funext t
      have hfd := ((hg_cd_2.differentiable (by norm_num) (z t)).hasFDerivAt).comp
        t (hz_d t).hasFDerivAt
      rw [show g = gradient R.L ∘ z from rfl, hfd.fderiv]
      ext a; simp [hessianOp_apply, hvec]
    have hg2 : HasDerivAt (fun t ↦ hessianOp R.L (z t) hvec)
        (fderiv ℝ (hessianOp R.L) (z s) hvec hvec) s :=
      (ContinuousLinearMap.apply ℝ (Euc d) hvec).hasFDerivAt.comp_hasDerivAt s
        ((hhess_d (z s)).hasFDerivAt.comp_hasDerivAt s (hz_d s))
    have hfd2 : fderiv ℝ (fderiv ℝ g) s = (ContinuousLinearMap.id ℝ ℝ).smulRight
        ((ContinuousLinearMap.id ℝ ℝ).smulRight
          (fderiv ℝ (hessianOp R.L) (z s) hvec hvec)) := by
      have hderiv : HasDerivAt (fun t ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight
          (hessianOp R.L (z t) hvec)) ((ContinuousLinearMap.id ℝ ℝ).smulRight
          (fderiv ℝ (hessianOp R.L) (z s) hvec hvec)) s :=
        ((ContinuousLinearMap.smulRightL ℝ ℝ (Euc d) (ContinuousLinearMap.id ℝ ℝ)).hasFDerivAt
          |>.comp_hasDerivAt s hg2)
      rw [hg1, hderiv.hasFDerivAt.fderiv]
      refine ContinuousLinearMap.ext fun a ↦ ContinuousLinearMap.ext fun b ↦ ?_; simp
    have h3_op : ‖fderiv ℝ (hessianOp R.L) (z s) hvec hvec‖ ≤ B := by
      have h3_op' := norm_fderiv_hessianOp_apply_le R (hseg s hs) hvec hvec
      have hhvec : ‖hvec‖ = η * ‖m_next‖ := by
        dsimp [hvec]; rw [norm_smul, Real.norm_of_nonpos (neg_lt_zero.mpr hη_pos).le, neg_neg]
      rw [hhvec] at h3_op'
      calc ‖fderiv ℝ (hessianOp R.L) (z s) hvec hvec‖
          ≤ (R.κ * R.γ ^ 2 / (2 * R.g_max)) * (η * ‖m_next‖) * (η * ‖m_next‖) := h3_op'
        _ = (R.κ * (η * R.γ) ^ 2 / 2) * (‖m_next‖ / R.g_max) * ‖m_next‖ := by
            field_simp [R.g_max_pos.ne']
        _ ≤ (R.κ * (η * R.γ) ^ 2 / 2) * 1 * ‖m_next‖ := by
            have hdiv : ‖m_next‖ / R.g_max ≤ 1 := (div_le_one R.g_max_pos).mpr hm_next
            have := R.κ_nonneg
            gcongr
        _ = B := by dsimp [B]; ring
    refine ContinuousLinearMap.opNorm_le_bound _ hB_nn fun a ↦
      ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hB_nn (norm_nonneg a)) fun b ↦ ?_
    rw [hfd2]; simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
      smul_apply, norm_smul, Real.norm_eq_abs]
    calc |a| * (|b| * ‖fderiv ℝ (hessianOp R.L) (z s) hvec hvec‖)
        ≤ |a| * (|b| * B) := by gcongr
      _ = B * |a| * |b| := by ring
  have hrem : ∀ u : ℝ, τ + u ∈ Set.Icc (0 : ℝ) 1 →
      ‖ContDiff.taylorRemainder2 g τ u‖ ≤ B * u ^ 2 := fun u hu ↦ by
    have hM : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖fderiv ℝ (fderiv ℝ g) (τ + t • u) - fderiv ℝ (fderiv ℝ g) τ‖ ≤ 2 * B := fun t ht ↦ by
      have ht_mem : τ + t • u ∈ Set.Icc (0 : ℝ) 1 := (convex_Icc (0 : ℝ) 1).segment_subset hτ hu
        ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, sub_add_cancel 1 t, by simp only [smul_eq_mul]; ring⟩
      exact (norm_sub_le _ _).trans
        ((add_le_add (hg_dd (τ + t • u) ht_mem) (hg_dd τ hτ)).trans_eq (two_mul B).symm)
    exact (ContDiff.norm_taylorRemainder2_le_of_norm_fderiv_two_sub_le hg_cd hM (x := τ)
      (h := u)).trans_eq (by rw [Real.norm_eq_abs, sq_abs]; ring)
  have hlin1 : ∀ t : ℝ, fderiv ℝ g τ t = t • fderiv ℝ g τ 1 := fun t ↦ by
    simpa only [smul_eq_mul, mul_one] using (fderiv ℝ g τ).map_smul t 1
  have hlin2 : ∀ t₁ t₂ : ℝ, fderiv ℝ (fderiv ℝ g) τ t₁ t₂ =
      (t₁ * t₂) • fderiv ℝ (fderiv ℝ g) τ 1 1 := fun t₁ t₂ ↦ by
    nth_rw 1 [show t₁ = t₁ • (1 : ℝ) by simp, show t₂ = t₂ • (1 : ℝ) by simp]
    simp only [map_smul, smul_apply, smul_smul]; rw [mul_comm t₂ t₁]
  have hid : g τ - ((1 - τ) • g 0 + τ • g 1) =
      -(((1 / 2 : ℝ) * τ * (1 - τ)) • fderiv ℝ (fderiv ℝ g) τ 1 1 +
        ((1 - τ) • ContDiff.taylorRemainder2 g τ (-τ) +
          τ • ContDiff.taylorRemainder2 g τ (1 - τ))) := by
    have he0 := ContDiff.eq_add_fderiv_add_half_fderiv_two_add_taylorRemainder2 g τ (-τ)
    have he1 := ContDiff.eq_add_fderiv_add_half_fderiv_two_add_taylorRemainder2 g τ (1 - τ)
    rw [show τ + -τ = 0 by ring] at he0; rw [show τ + (1 - τ) = 1 by ring] at he1
    rw [he0, he1, hlin1 (-τ), hlin1 (1 - τ), hlin2 (-τ) (-τ), hlin2 (1 - τ) (1 - τ)]
    simp only [smul_smul]; module
  have h1τ : 0 ≤ 1 - τ := sub_nonneg.mpr hτ.2
  have hmid : τ * (1 - τ) ≤ 1 / 4 := by nlinarith [sq_nonneg (τ - 1 / 2)]
  have hdd11 : ‖fderiv ℝ (fderiv ℝ g) τ 1 1‖ ≤ B :=
    ((ContinuousLinearMap.le_opNorm _ 1).trans (mul_le_mul_of_nonneg_right
      ((ContinuousLinearMap.le_opNorm _ 1).trans
        (by simpa only [norm_one, mul_one] using hg_dd τ hτ)) (norm_nonneg _))).trans_eq
      (by simp)
  have ht1 : ‖((1 / 2 : ℝ) * τ * (1 - τ)) • fderiv ℝ (fderiv ℝ g) τ 1 1‖ ≤ (1 / 8 : ℝ) * B := by
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) hτ.1) h1τ)]
    calc (1 / 2 : ℝ) * τ * (1 - τ) * ‖fderiv ℝ (fderiv ℝ g) τ 1 1‖
        ≤ (1 / 2 : ℝ) * (1 / 4 : ℝ) * B := by rw [mul_assoc (1 / 2 : ℝ) τ]; gcongr
      _ = (1 / 8 : ℝ) * B := by ring
  have ht2 : ‖(1 - τ) • ContDiff.taylorRemainder2 g τ (-τ) +
      τ • ContDiff.taylorRemainder2 g τ (1 - τ)‖ ≤ (1 / 4 : ℝ) * B := by
    have htri : ‖(1 - τ) • ContDiff.taylorRemainder2 g τ (-τ) +
          τ • ContDiff.taylorRemainder2 g τ (1 - τ)‖ ≤
        (1 - τ) * ‖ContDiff.taylorRemainder2 g τ (-τ)‖ +
          τ * ‖ContDiff.taylorRemainder2 g τ (1 - τ)‖ :=
      (norm_add_le _ _).trans (add_le_add (by rw [norm_smul, Real.norm_of_nonneg h1τ])
        (by rw [norm_smul, Real.norm_of_nonneg hτ.1]))
    have hbd_rem : (1 - τ) * ‖ContDiff.taylorRemainder2 g τ (-τ)‖ +
          τ * ‖ContDiff.taylorRemainder2 g τ (1 - τ)‖ ≤
        B * (τ * (1 - τ)) :=
      (add_le_add (mul_le_mul_of_nonneg_left (hrem (-τ) (by simp)) h1τ)
        (mul_le_mul_of_nonneg_left (hrem (1 - τ) (by simp)) hτ.1)).trans_eq (by ring)
    exact htri.trans (hbd_rem.trans ((mul_le_mul_of_nonneg_left hmid hB_nn).trans_eq (by ring)))
  have hmain : ‖g τ - ((1 - τ) • g 0 + τ • g 1)‖ ≤ (3 / 8 : ℝ) * B := by
    rw [hid, norm_neg]
    exact (norm_add_le _ _).trans ((add_le_add ht1 ht2).trans_eq (by ring))
  have hg0' : g 0 = g₀ := by simp [g, z, g₀]
  have hg1' : g 1 = g₁ := by simp [g, z, g₁]
  have hgτ' : g τ = gτ := rfl
  rw [← hgτ', ← hg0', ← hg1']
  have hnonneg : 0 ≤ R.κ * (η * R.γ) ^ 2 * ‖m_next‖ := by
    have := R.κ_nonneg; positivity
  exact hmain.trans (by dsimp [B]; nlinarith [hnonneg])

/-- Dominance of the flat direction along the normalized heavy-ball momentum trajectory and its
linear interpolation (`lem: flat dominance momentum`,
`tex/appendix/momentum_lemmas.tex:257-272`). -/
theorem lem_flat_dominance_momentum {d : ℕ} (R : RiverValleyLandscape d)
    {η β : ℝ} {w₀ : EuclideanSpace ℝ (Fin d)} (hw₀ : w₀ ∈ R.M)
    (hβ0 : 0 < β) (hβ99 : β ≤ 99 / 100) (hs4 : 4 * paramS β R.κ R.γ_flat R.γ_max ≤ 1 - β)
    (hη : η ∈ intervalI β R.γ_max R.γ_flat R.κ)
    (k : ℕ) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    let w_k := gdmW R.L η β w₀ 0 k
    let w_τ := gdmInterp R.L η β w₀ 0 k τ
    let m_next := gdmM R.L η β w₀ 0 (k + 1)
    let G_k := flatProj R.v_d w_k (gradient R.L w_k)
    let G_τ := flatProj R.v_d w_τ (gradient R.L w_τ)
    (1 - qUnderSeq β η R.γ_flat k) * ‖G_k‖ ≤ ‖G_τ‖ ∧
    ‖((1 - β) * ∑ j ∈ Finset.range (k + 1), β ^ j) • G_k -
        flatProj R.v_d w_k m_next‖ ≤
      bSeq β η R.γ_flat k * ‖G_k‖ ∧
    max ‖sharpProj R.v_d w_τ (gradient R.L w_τ)‖ ‖sharpProj R.v_d w_τ m_next‖ ≤
      cInt β R.κ * ‖G_τ‖ := by
  intro w_k w_τ m_next G_k G_τ
  have hβ1 : β < 1 := lt_of_le_of_lt hβ99 (by norm_num)
  have hη' := hη
  rw [intervalI_def] at hη'
  obtain ⟨⟨⟨hη1, hη2⟩, hη3⟩, _⟩ := hη'
  have hfull := gdm_induction_step_base R hw₀ hβ0 hβ99 hs4 hη
  have hball_k := (hfull k).1
  have hseg_k : ∀ s ∈ Set.Icc (0 : ℝ) 1, gdmInterp R.L η β w₀ 0 k s ∈ R.U := fun s hs ↦
    hball_k s hs (Metric.mem_ball_self (div_pos (mul_pos two_pos R.g_max_pos) R.γ_pos))
  have hwkU : w_k ∈ R.U := by simpa [w_k] using hseg_k 0 ⟨le_rfl, zero_le_one⟩
  have hη_pos := (intervalI_eta_γmax_le R hwkU hβ1 hη1).1
  have hw₀U : w₀ ∈ R.U := R.M_subset_U hw₀
  have hs_le : paramS β R.κ R.γ_flat R.γ_max ≤ 1 - β := by
    linarith [(paramS_pos R hw₀U hβ0 hβ1).le]
  have hc_nn : 0 ≤ cEnd β R.κ := by
    rw [cEnd_def]; exact mul_nonneg (mul_nonneg zero_le_three (paramB_pos hβ1).le)
      (Real.rpow_nonneg R.κ_nonneg _)
  have hc_half : cEnd β R.κ ≤ 1 / 2 :=
    (prop_useful_properties_item6 R hwkU hβ0 hβ1 hs_le).2.le.trans (min_le_right _ _)
  have hI3_k := (hfull k).2.2.2.1
  have hI2_τ := (hfull k).2.2.2.2.1 τ hτ
  refine ⟨hI2_τ.2, hI3_k, ?_⟩
  have hq_nn := qUnderSeq_nonneg hβ0.le hβ1 hη_pos.le R.γ_flat_nonneg k
  have hq_16 : qUnderSeq β η R.γ_flat k ≤ 1 / 16 := qUnderSeq_le_one_div_sixteen hβ0 hβ1 hη2 k
  have hGk_Gτ : ‖G_k‖ ≤ (16 / 15 : ℝ) * ‖G_τ‖ := by
    have h15 : (15 / 16 : ℝ) ≤ 1 - qUnderSeq β η R.γ_flat k := by linarith only [hq_16]
    have hmul := mul_le_mul_of_nonneg_right h15 (norm_nonneg G_k)
    linarith only [hmul, hI2_τ.2]
  let w_next := gdmW R.L η β w₀ 0 (k + 1)
  let G_next := flatProj R.v_d w_next (gradient R.L w_next)
  have hsharp_k : max ‖sharpProj R.v_d w_k (gradient R.L w_k)‖
      ‖sharpProj R.v_d w_k (gdmM R.L η β w₀ 0 k)‖ ≤ cEnd β R.κ * ‖G_k‖ := by
    cases k with
    | zero =>
      have hw0' : w_k = w₀ := by dsimp [w_k]; rw [gdmW_zero]
      rw [hw0', gdmM_zero, R.sharpProj_gradient_eq_zero_of_mem hw₀, map_zero, norm_zero, max_self]
      exact mul_nonneg hc_nn (norm_nonneg _)
    | succ n => exact (hfull n).2.2.2.2.2.2
  have hsharp_next : max ‖sharpProj R.v_d w_next (gradient R.L w_next)‖
      ‖sharpProj R.v_d w_next m_next‖ ≤ cEnd β R.κ * ‖G_next‖ :=
    (hfull k).2.2.2.2.2.2
  have hGnext_Gτ : ‖G_next‖ ≤ (2048 / 1785 : ℝ) * ‖G_τ‖ := by
    have hdiff := lem_flat_gradient_one_step_change R w₀ (k + 1) (Nat.succ_pos k) hβ0 hβ1 hs_le
      hη1 hη2 hη3
      (fun j hj s hs ↦ (hfull j).1 s hs (Metric.mem_ball_self
        (div_pos (mul_pos two_pos R.g_max_pos) R.γ_pos)))
      (fun j hj ↦ (hfull j).2.1.1)
      (by simp only [Nat.add_sub_cancel]; exact (hfull k).2.1.2)
      (fun j hj ↦ by
        simpa only [gdmInterp_one] using ((hfull j).2.2.2.2.1 1 ⟨zero_le_one, le_rfl⟩).2)
      (fun j hj ↦ (hfull j).2.2.2.1)
      (fun n hn ↦ by
        cases n with
        | zero =>
          rw [gdmW_zero, gdmM_zero, R.sharpProj_gradient_eq_zero_of_mem hw₀, map_zero, norm_zero,
            max_self]
          exact mul_nonneg hc_nn (norm_nonneg _)
        | succ r => exact (hfull r).2.2.2.2.2.2)
    dsimp only at hdiff; simp only [Nat.add_sub_cancel] at hdiff
    have hq_prod : qUnderSeq β η R.γ_flat k * (1 + 2 * qUnderSeq β η R.γ_flat k) ≤ 9 / 128 := by
      have h1' : 1 + 2 * qUnderSeq β η R.γ_flat k ≤ 9 / 8 := by linarith only [hq_16]
      exact (mul_le_mul hq_16 h1' (by linarith only [hq_nn]) (by norm_num)).trans_eq (by norm_num)
    have htri := norm_le_norm_sub_add G_next G_k
    have hmul := mul_le_mul_of_nonneg_right hq_prod (norm_nonneg G_next)
    have h1 : (119 / 128 : ℝ) * ‖G_next‖ ≤ ‖G_k‖ := by linarith only [hdiff, htri, hmul]
    linarith only [h1, hGk_Gτ]
  have hm_next : ‖m_next‖ ≤ R.g_max :=
    lem_uniform_momentum_bound R hβ0.le hβ1 (fun j _ ↦ (hfull j).2.1.1)
  have hm_Psm : ‖sharpProj R.v_d w_k m_next‖ ≤ cEnd β R.κ * ‖G_k‖ := by
    rw [show m_next = β • gdmM R.L η β w₀ 0 k + (1 - β) • gradient R.L w_k from
      gdmM_succ _ _ _ _ _ _, map_add, map_smul, map_smul]
    have htri := norm_add_le (β • sharpProj R.v_d w_k (gdmM R.L η β w₀ 0 k))
      ((1 - β) • sharpProj R.v_d w_k (gradient R.L w_k))
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hβ0.le,
      Real.norm_of_nonneg (sub_pos.mpr hβ1).le] at htri
    have h1 := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hsharp_k) hβ0.le
    have h2 := mul_le_mul_of_nonneg_left ((le_max_left _ _).trans hsharp_k) (sub_pos.mpr hβ1).le
    linarith only [htri, h1, h2]
  have hm_Pfm : ‖flatProj R.v_d w_k m_next‖ ≤ 2 * ‖G_k‖ := by
    have htri := norm_le_norm_sub_add (flatProj R.v_d w_k m_next)
      (((1 - β) * ∑ j ∈ Finset.range (k + 1), β ^ j) • G_k)
    rw [norm_sub_rev] at htri
    have hsm : ‖((1 - β) * ∑ j ∈ Finset.range (k + 1), β ^ j) • G_k‖ ≤ ‖G_k‖ := by
      have hsum_le : (1 - β) * ∑ j ∈ Finset.range (k + 1), β ^ j ≤ 1 := by
        rw [mul_comm (1 - β), geom_sum_mul_neg]; linarith [pow_nonneg hβ0.le (k + 1)]
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (sub_pos.mpr hβ1).le
        (Finset.sum_nonneg fun j _ ↦ pow_nonneg hβ0.le j))]
      exact mul_le_of_le_one_left (norm_nonneg _) hsum_le
    have hb_le := prop_useful_properties_item3 hβ0 hβ1 hη3 k
    have hmul := mul_le_mul_of_nonneg_right hb_le (norm_nonneg G_k)
    linarith only [htri, hsm, hI3_k, hmul]
  have hm_Gk : ‖m_next‖ ≤ (5 / 2 : ℝ) * ‖G_k‖ := by
    have htri := norm_le_flatProj_add_sharpProj R.v_d w_k m_next
    have hs : ‖sharpProj R.v_d w_k m_next‖ ≤ (1 / 2 : ℝ) * ‖G_k‖ :=
      hm_Psm.trans (mul_le_mul_of_nonneg_right hc_half (norm_nonneg _))
    linarith only [htri, hm_Pfm, hs]
  have hgk_Gk : ‖gradient R.L w_k‖ ≤ (3 / 2 : ℝ) * ‖G_k‖ := by
    have htri := norm_le_flatProj_add_sharpProj R.v_d w_k (gradient R.L w_k)
    have hs : ‖sharpProj R.v_d w_k (gradient R.L w_k)‖ ≤ (1 / 2 : ℝ) * ‖G_k‖ :=
      ((le_max_left _ _).trans hsharp_k).trans (mul_le_mul_of_nonneg_right hc_half (norm_nonneg _))
    linarith only [htri, hs]
  have hgnext_Gnext : ‖gradient R.L w_next‖ ≤ (3 / 2 : ℝ) * ‖G_next‖ := by
    have htri := norm_le_flatProj_add_sharpProj R.v_d w_next (gradient R.L w_next)
    have hs : ‖sharpProj R.v_d w_next (gradient R.L w_next)‖ ≤ (1 / 2 : ℝ) * ‖G_next‖ :=
      ((le_max_left _ _).trans hsharp_next).trans
        (mul_le_mul_of_nonneg_right hc_half (norm_nonneg _))
    linarith only [htri, hs]
  obtain ⟨hηγκ, hκηγ2⟩ := eta_gamma_kappa_le_cEnd_div_three R hwkU hβ0 hβ1 hη1
  have hch_k : ‖sharpProj R.v_d w_τ - sharpProj R.v_d w_k‖ ≤ η * R.γ * R.κ := by
    simpa [w_τ, w_k, gdmInterp_zero] using (lem_change_sharp R η β w₀ k hη_pos.le hseg_k
      hm_next hτ ⟨le_rfl, zero_le_one⟩).1
  have hch_next : ‖sharpProj R.v_d w_τ - sharpProj R.v_d w_next‖ ≤ η * R.γ * R.κ := by
    simpa [w_τ, w_next, gdmInterp_one] using (lem_change_sharp R η β w₀ k hη_pos.le hseg_k
      hm_next hτ ⟨zero_le_one, le_rfl⟩).1
  have hcG_nn : 0 ≤ cEnd β R.κ * ‖G_τ‖ := mul_nonneg hc_nn (norm_nonneg G_τ)
  have hm_τ_bd : ‖sharpProj R.v_d w_τ m_next‖ ≤ cInt β R.κ * ‖G_τ‖ := by
    have h1 := norm_le_norm_sub_add (sharpProj R.v_d w_τ m_next) (sharpProj R.v_d w_k m_next)
    have hdiff : ‖sharpProj R.v_d w_τ m_next - sharpProj R.v_d w_k m_next‖ ≤
        η * R.γ * R.κ * ‖m_next‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hch_k (norm_nonneg _))
    have hdiff2 : η * R.γ * R.κ * ‖m_next‖ ≤ (5 / 6 : ℝ) * cEnd β R.κ * ‖G_k‖ :=
      calc η * R.γ * R.κ * ‖m_next‖
          ≤ (cEnd β R.κ / 3) * ((5 / 2 : ℝ) * ‖G_k‖) :=
            mul_le_mul hηγκ hm_Gk (norm_nonneg _) (by positivity [R.γ_pos, R.κ_nonneg])
        _ = (5 / 6 : ℝ) * cEnd β R.κ * ‖G_k‖ := by ring
    have hGk_step : ‖sharpProj R.v_d w_τ m_next‖ ≤ (11 / 6 : ℝ) * cEnd β R.κ * ‖G_k‖ :=
      by linarith only [h1, hdiff, hdiff2, hm_Psm]
    have hfin : (11 / 6 : ℝ) * cEnd β R.κ * ‖G_k‖ ≤ cInt β R.κ * ‖G_τ‖ := by
      rw [cInt_def, show 6 * paramB β * R.κ ^ (3 / 4 : ℝ) = 2 * cEnd β R.κ by rw [cEnd_def]; ring]
      have hmul := mul_le_mul_of_nonneg_left hGk_Gτ
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 11 / 6) hc_nn)
      linarith only [hmul, hcG_nn]
    exact hGk_step.trans hfin
  have hgk_τ_bd : ‖sharpProj R.v_d w_τ (gradient R.L w_k)‖ ≤ (3 / 2 : ℝ) * cEnd β R.κ * ‖G_k‖ := by
    have h1 := norm_le_norm_sub_add (sharpProj R.v_d w_τ (gradient R.L w_k))
      (sharpProj R.v_d w_k (gradient R.L w_k))
    have hdiff : ‖sharpProj R.v_d w_τ (gradient R.L w_k) -
        sharpProj R.v_d w_k (gradient R.L w_k)‖ ≤ η * R.γ * R.κ * ‖gradient R.L w_k‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hch_k (norm_nonneg _))
    have hdiff2 : η * R.γ * R.κ * ‖gradient R.L w_k‖ ≤ (1 / 2 : ℝ) * cEnd β R.κ * ‖G_k‖ :=
      calc η * R.γ * R.κ * ‖gradient R.L w_k‖
          ≤ (cEnd β R.κ / 3) * ((3 / 2 : ℝ) * ‖G_k‖) :=
            mul_le_mul hηγκ hgk_Gk (norm_nonneg _) (by positivity [R.γ_pos, R.κ_nonneg])
        _ = (1 / 2 : ℝ) * cEnd β R.κ * ‖G_k‖ := by ring
    linarith only [h1, hdiff, hdiff2, (le_max_left _ _).trans hsharp_k]
  have hgnext_τ_bd : ‖sharpProj R.v_d w_τ (gradient R.L w_next)‖ ≤
      (3 / 2 : ℝ) * cEnd β R.κ * ‖G_next‖ := by
    have h1 := norm_le_norm_sub_add (sharpProj R.v_d w_τ (gradient R.L w_next))
      (sharpProj R.v_d w_next (gradient R.L w_next))
    have hdiff : ‖sharpProj R.v_d w_τ (gradient R.L w_next) -
        sharpProj R.v_d w_next (gradient R.L w_next)‖ ≤
        η * R.γ * R.κ * ‖gradient R.L w_next‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right hch_next (norm_nonneg _))
    have hdiff2 : η * R.γ * R.κ * ‖gradient R.L w_next‖ ≤ (1 / 2 : ℝ) * cEnd β R.κ * ‖G_next‖ :=
      calc η * R.γ * R.κ * ‖gradient R.L w_next‖
          ≤ (cEnd β R.κ / 3) * ((3 / 2 : ℝ) * ‖G_next‖) :=
            mul_le_mul hηγκ hgnext_Gnext (norm_nonneg _) (by positivity [R.γ_pos, R.κ_nonneg])
        _ = (1 / 2 : ℝ) * cEnd β R.κ * ‖G_next‖ := by ring
    linarith only [h1, hdiff, hdiff2, (le_max_left _ _).trans hsharp_next]
  have hrem_bd : ‖sharpProj R.v_d w_τ
      (gradient R.L w_τ - ((1 - τ) • gradient R.L w_k + τ • gradient R.L w_next))‖ ≤
      (5 / 24 : ℝ) * cEnd β R.κ * ‖G_k‖ := by
    have h1 := (norm_sharpProj_apply_le R.v_d w_τ _).trans
      (gradient_interp_taylor_remainder_le R w₀ k hη_pos hseg_k hm_next hτ)
    have h2 : (R.κ * (η * R.γ) ^ 2 / 4) * ‖m_next‖ ≤ (5 / 24 : ℝ) * cEnd β R.κ * ‖G_k‖ := by
      have hqu : R.κ * (η * R.γ) ^ 2 / 4 ≤ cEnd β R.κ / 12 := by linarith only [hκηγ2]
      calc (R.κ * (η * R.γ) ^ 2 / 4) * ‖m_next‖
          ≤ (cEnd β R.κ / 12) * ((5 / 2 : ℝ) * ‖G_k‖) :=
            mul_le_mul hqu hm_Gk (norm_nonneg _) (by positivity [R.κ_nonneg])
        _ = (5 / 24 : ℝ) * cEnd β R.κ * ‖G_k‖ := by ring
    exact h1.trans h2
  have hg_τ_bd : ‖sharpProj R.v_d w_τ (gradient R.L w_τ)‖ ≤ cInt β R.κ * ‖G_τ‖ := by
    have hsplit : sharpProj R.v_d w_τ (gradient R.L w_τ) =
        (1 - τ) • sharpProj R.v_d w_τ (gradient R.L w_k) +
          τ • sharpProj R.v_d w_τ (gradient R.L w_next) +
        sharpProj R.v_d w_τ
          (gradient R.L w_τ - ((1 - τ) • gradient R.L w_k + τ • gradient R.L w_next)) := by
      rw [map_sub, map_add, map_smul, map_smul]; abel
    have h1τ : 0 ≤ 1 - τ := sub_nonneg.mpr hτ.2
    have htri := hsplit ▸ (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg h1τ, Real.norm_of_nonneg hτ.1] at htri
    have hk1 : ‖sharpProj R.v_d w_τ (gradient R.L w_k)‖ ≤
        (3 / 2 : ℝ) * (2048 / 1785 : ℝ) * cEnd β R.κ * ‖G_τ‖ := by
      have h1 := mul_le_mul_of_nonneg_left hGk_Gτ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) hc_nn)
      have h2 : (3 / 2 : ℝ) * (16 / 15 : ℝ) ≤ (3 / 2 : ℝ) * (2048 / 1785 : ℝ) := by norm_num
      have h3 := mul_le_mul_of_nonneg_right h2 hcG_nn
      linarith only [hgk_τ_bd, h1, h3]
    have hk2 : ‖sharpProj R.v_d w_τ (gradient R.L w_next)‖ ≤
        (3 / 2 : ℝ) * (2048 / 1785 : ℝ) * cEnd β R.κ * ‖G_τ‖ := by
      have h1 := mul_le_mul_of_nonneg_left hGnext_Gτ
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) hc_nn)
      linarith only [hgnext_τ_bd, h1]
    have hc_comb : (1 - τ) * ‖sharpProj R.v_d w_τ (gradient R.L w_k)‖ +
        τ * ‖sharpProj R.v_d w_τ (gradient R.L w_next)‖ ≤
        (3 / 2 : ℝ) * (2048 / 1785 : ℝ) * cEnd β R.κ * ‖G_τ‖ :=
      (add_le_add (mul_le_mul_of_nonneg_left hk1 h1τ)
        (mul_le_mul_of_nonneg_left hk2 hτ.1)).trans_eq (by ring)
    have hrem_τ : ‖sharpProj R.v_d w_τ
        (gradient R.L w_τ - ((1 - τ) • gradient R.L w_k + τ • gradient R.L w_next))‖ ≤
        (5 / 24 : ℝ) * (16 / 15 : ℝ) * cEnd β R.κ * ‖G_τ‖ := by
      have h1 := mul_le_mul_of_nonneg_left hGk_Gτ
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 24) hc_nn)
      linarith only [hrem_bd, h1]
    have hcoeff : (3 / 2 : ℝ) * (2048 / 1785 : ℝ) + (5 / 24 : ℝ) * (16 / 15 : ℝ) ≤ 2 := by norm_num
    have h3 := mul_le_mul_of_nonneg_right hcoeff hcG_nn
    have h2 : ‖sharpProj R.v_d w_τ (gradient R.L w_τ)‖ ≤ 2 * cEnd β R.κ * ‖G_τ‖ := by
      linarith only [htri, hc_comb, hrem_τ, h3]
    exact h2.trans_eq (by rw [cInt_def, cEnd_def]; ring)
  exact max_le hg_τ_bd hm_τ_bd

end Papers.arxiv_2609_30957
