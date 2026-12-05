module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Ru Pei, "Uniform displacement bounds
   and Gibbs limits for periodic one-dimensional Riesz gases", arXiv:2609.28503 (v1),
   https://arxiv.org/abs/2609.28503. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_28503.RelativePotential

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Uniform Displacement Correction Tails

This module formalizes the uniform $L^1$ correction tail bounds for both the full-line
displacement corrections $D_{\ell,q}$ and the
periodic displacement corrections $D_{N,\ell,q}$ in Section 4.2 of Yan Ru Pei, "Uniform
displacement bounds and Gibbs limits for periodic one-dimensional Riesz gases"
(`arXiv:2609.28503v1`), under standard Lean axioms.

## Main declarations

- `tailBoundConst`, `tailBoundConst_def`, `tailBoundConst_pos`: explicit constant $C_{a, R} > 0$
  for the uniform correction tail bound.
- `summable_int_tail_rpow_neg`, `tsum_int_tail_rpow_neg_le`: summability and explicit integral-test
  tail bound for $\sum_{|j| > M} |j|^{-p}$.
- `integrable_abs_of_sq`, `integral_abs_le_sqrt_sq`: $L^1$ bound $\mathbb{E}|f| \le \sqrt{K}$
  from a second-moment bound $\mathbb{E}[f^2] \le K$.
- `corrLine_term_pointwise_le`, `corrPeriodic_term_pointwise_le`, `tail_term_expectation_le`,
  `tail_majorant_tsum_le`, `lineTail_enorm_and_majorant`: pointwise and expectation majorants.
- `tendsto_sum_Icc_of_summable`, `ae_summable_rectSupNorm_corrLine_of_M`,
  `integrable_lineCorrectionTail`, `integral_lineCorrectionTail_le`,
  `integrable_periodicCorrectionTail`, `integral_periodicCorrectionTail_le`: integrability and
  uniform $O(M^{a-1} + M^{-1})$ tail bounds.
-/

public section

namespace Papers.arxiv_2609_28503

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Interval

/-! ### 4. Uniform correction tail bounds -/

/-- Explicit constant $C_{a, R} > 0$ for the uniform displacement correction tail bound. -/
noncomputable def tailBoundConst (a R : ℝ) : ℝ :=
  1 + max 0 (max (4 * R * a * (2 : ℝ) ^ (2 - a))
        (4 * R * kernelBoundConst a * (8 / 3 : ℝ) ^ (2 - a) / (1 - a)))
    + max 0 (max (64 * (2 * R) ^ a) (64 * kernelBoundConst a * (2 * R) ^ a))

theorem tailBoundConst_def (a R : ℝ) :
    tailBoundConst a R =
      1 + max 0 (max (4 * R * a * (2 : ℝ) ^ (2 - a))
            (4 * R * kernelBoundConst a * (8 / 3 : ℝ) ^ (2 - a) / (1 - a)))
        + max 0 (max (64 * (2 * R) ^ a) (64 * kernelBoundConst a * (2 * R) ^ a)) := by
  rfl

theorem tailBoundConst_pos (a R : ℝ) : 0 < tailBoundConst a R := by
  rw [tailBoundConst_def]
  have h1 : 0 ≤ max 0 (max (4 * R * a * (2 : ℝ) ^ (2 - a))
      (4 * R * kernelBoundConst a * (8 / 3 : ℝ) ^ (2 - a) / (1 - a))) := le_max_left _ _
  have h2 : 0 ≤ max 0 (max (64 * (2 * R) ^ a) (64 * kernelBoundConst a * (2 * R) ^ a)) :=
    le_max_left _ _
  linarith

private lemma summable_nat_add_rpow_neg {p : ℝ} (hp : 1 < p) (M : ℕ) :
    Summable fun n : ℕ ↦ ((M + 1 + n : ℕ) : ℝ) ^ (-p) := by
  refine ((summable_nat_add_iff (M + 1)).mpr
    (Real.summable_nat_rpow_inv.mpr hp)).congr fun n ↦ ?_
  rw [Real.rpow_neg (by positivity)]
  push_cast
  congr 2
  ring

private lemma sum_nat_add_rpow_neg_le {p : ℝ} (hp : 1 < p) {M : ℕ} (hM : 1 ≤ M) (K : ℕ) :
    ∑ n ∈ Finset.range K, ((M + 1 + n : ℕ) : ℝ) ^ (-p) ≤ (M : ℝ) ^ (1 - p) / (p - 1) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hint_pos : ∀ a b : ℕ, a ≤ b → M ≤ a →
      IntervalIntegrable (fun t : ℝ ↦ t ^ (-p)) volume (a : ℝ) (b : ℝ) := fun a b hab ha ↦
    intervalIntegral.intervalIntegrable_rpow
      (Or.inr (by rw [uIcc_of_le (Nat.cast_le.mpr hab)]; intro h0; have := h0.1
                  have : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast le_trans hM ha
                  linarith))
  have hsum_int : ∑ n ∈ Finset.range K, ((M + 1 + n : ℕ) : ℝ) ^ (-p) ≤
      ∫ t in (M : ℝ)..((M + K : ℕ) : ℝ), t ^ (-p) := by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ]
      have hstep : ((M + 1 + K : ℕ) : ℝ) ^ (-p) ≤
          ∫ t in ((M + K : ℕ) : ℝ)..((M + K + 1 : ℕ) : ℝ), t ^ (-p) := by
        have hab : ((M + K : ℕ) : ℝ) ≤ ((M + K + 1 : ℕ) : ℝ) := by push_cast; linarith
        have hdiff : ((M + K + 1 : ℕ) : ℝ) - ((M + K : ℕ) : ℝ) = 1 := by push_cast; ring
        have hconst : ((M + 1 + K : ℕ) : ℝ) ^ (-p) =
            ∫ _ in ((M + K : ℕ) : ℝ)..((M + K + 1 : ℕ) : ℝ),
              ((M + 1 + K : ℕ) : ℝ) ^ (-p) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, hdiff, one_mul]
        rw [hconst]
        refine intervalIntegral.integral_mono_on hab intervalIntegrable_const
          (hint_pos (M + K) (M + K + 1) (by omega) (by omega)) fun t ht ↦ ?_
        have ht_pos : 0 < t := by
          have h1 : (1 : ℝ) ≤ ((M + K : ℕ) : ℝ) := by
            exact_mod_cast le_trans hM (Nat.le_add_right M K)
          linarith [ht.1]
        have hle : t ≤ ((M + 1 + K : ℕ) : ℝ) := by
          have h2 := ht.2
          push_cast at h2 ⊢
          linarith
        exact Real.rpow_le_rpow_of_nonpos ht_pos hle (by linarith)
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hint_pos M (M + K) (by omega) le_rfl)
        (hint_pos (M + K) (M + K + 1) (by omega) (by omega))
      exact (add_le_add ih hstep).trans_eq (hadd.trans (by congr 2))
  have hMK : (M : ℝ) ≤ ((M + K : ℕ) : ℝ) := by push_cast; linarith
  have hval : ∫ t in (M : ℝ)..((M + K : ℕ) : ℝ), t ^ (-p) =
      ((M : ℝ) ^ (1 - p) - ((M + K : ℕ) : ℝ) ^ (1 - p)) / (p - 1) := by
    rw [integral_rpow
      (Or.inr ⟨by linarith, by rw [uIcc_of_le hMK]; intro h0; linarith [h0.1, hMpos]⟩)]
    rw [show -p + 1 = 1 - p by ring]
    field_simp [show 1 - p ≠ 0 by linarith, show p - 1 ≠ 0 by linarith]
    ring
  refine hsum_int.trans (hval.le.trans (div_le_div_of_nonneg_right ?_ (by linarith)))
  have : 0 ≤ ((M + K : ℕ) : ℝ) ^ (1 - p) := Real.rpow_nonneg (by positivity) _
  linarith

theorem summable_int_tail_rpow_neg {p : ℝ} (hp : 1 < p) (M : ℕ) :
    Summable fun j : ℤ ↦ if (M : ℤ) < |j| then |(j : ℝ)| ^ (-p) else 0 := by
  have hnat : Summable fun n : ℕ ↦
      if (M : ℤ) < |(n : ℤ)| then |((n : ℤ) : ℝ)| ^ (-p) else 0 := by
    rw [← summable_nat_add_iff (M + 1)]
    refine (summable_nat_add_rpow_neg hp M).congr fun n ↦ ?_
    have hlt : (M : ℤ) < |((n + (M + 1) : ℕ) : ℤ)| := by
      rw [abs_of_nonneg (Int.natCast_nonneg _)]; omega
    have hif : (if (M : ℤ) < |((n + (M + 1) : ℕ) : ℤ)| then
        |(((n + (M + 1) : ℕ) : ℤ) : ℝ)| ^ (-p) else 0) =
        |(((n + (M + 1) : ℕ) : ℤ) : ℝ)| ^ (-p) :=
      ite_eq_left_iff.mpr fun h ↦ absurd hlt h
    rw [hif, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _), Nat.add_comm n (M + 1)]
  have hneg : Summable fun n : ℕ ↦
      if (M : ℤ) < |(-(n : ℤ))| then |((-(n : ℤ) : ℤ) : ℝ)| ^ (-p) else 0 :=
    hnat.congr fun n ↦ by simp only [abs_neg, Int.cast_neg]
  exact Summable.of_nat_of_neg hnat hneg

theorem tsum_int_tail_rpow_neg_le {p : ℝ} (hp : 1 < p) {M : ℕ} (hM : 1 ≤ M) :
    ∑' j : ℤ, (if (M : ℤ) < |j| then |(j : ℝ)| ^ (-p) else 0) ≤
      (2 / (p - 1)) * (M : ℝ) ^ (1 - p) := by
  let f : ℤ → ℝ := fun j ↦ if (M : ℤ) < |j| then |(j : ℝ)| ^ (-p) else 0
  have heven : f.Even := fun j ↦ by simp only [f, abs_neg, Int.cast_neg]
  have hs : Summable f := summable_int_tail_rpow_neg hp M
  have hg_sum := summable_nat_add_rpow_neg hp M
  have hg_le : ∑' n : ℕ, ((M + 1 + n : ℕ) : ℝ) ^ (-p) ≤ (M : ℝ) ^ (1 - p) / (p - 1) :=
    le_of_tendsto hg_sum.hasSum.tendsto_sum_nat
      (Eventually.of_forall (sum_nat_add_rpow_neg_le hp hM))
  have hs_nat : Summable fun n : ℕ ↦ f n := hs.comp_injective Nat.cast_injective
  have hpnat_le : ∑' n : ℕ+, f n ≤ (M : ℝ) ^ (1 - p) / (p - 1) := by
    rw [tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦ f n)]
    have hs_succ : Summable fun n : ℕ ↦ f ((n + 1 : ℕ) : ℤ) :=
      (summable_nat_add_iff 1).mpr hs_nat
    rw [← hs_succ.sum_add_tsum_nat_add M]
    have hfin : ∑ n ∈ Finset.range M, f ((n + 1 : ℕ) : ℤ) = 0 :=
      Finset.sum_eq_zero fun n hn ↦ by
        have hnM : n < M := Finset.mem_range.mp hn
        have hnot : ¬ ((M : ℤ) < |((n + 1 : ℕ) : ℤ)|) := by
          rw [abs_of_nonneg (Int.natCast_nonneg _)]; omega
        dsimp only [f]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot
    have htail : ∑' n : ℕ, f ((n + M + 1 : ℕ) : ℤ) =
        ∑' n : ℕ, ((M + 1 + n : ℕ) : ℝ) ^ (-p) := by
      refine tsum_congr fun n ↦ ?_
      have hlt : (M : ℤ) < |((n + M + 1 : ℕ) : ℤ)| := by
        rw [abs_of_nonneg (Int.natCast_nonneg _)]; omega
      dsimp only [f]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h, Int.cast_natCast,
        abs_of_nonneg (Nat.cast_nonneg _)]
      congr 2
      omega
    rw [hfin, zero_add, htail]
    exact hg_le
  have h0 : f 0 = 0 := by dsimp only [f]; simp
  rw [show (∑' j : ℤ, if (M : ℤ) < |j| then |(j : ℝ)| ^ (-p) else 0) = ∑' j : ℤ, f j from rfl,
    tsum_int_eq_zero_add_two_mul_tsum_pnat heven hs, h0, zero_add, nsmul_eq_mul, Nat.cast_ofNat]
  calc 2 * ∑' n : ℕ+, f n
      ≤ 2 * ((M : ℝ) ^ (1 - p) / (p - 1)) := by gcongr
    _ = (2 / (p - 1)) * (M : ℝ) ^ (1 - p) := by ring

theorem integrable_abs_of_sq {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    [IsProbabilityMeasure ℙ] {f : Ω → ℝ} (hf_meas : Measurable f)
    (hf_sq : Integrable (fun ω ↦ (f ω) ^ 2) ℙ) :
    Integrable (fun ω ↦ |f ω|) ℙ := by
  refine ((integrable_const (1 : ℝ)).add hf_sq).mono'
    (continuous_abs.measurable.comp hf_meas).aestronglyMeasurable ?_
  filter_upwards with ω
  rw [Real.norm_of_nonneg (abs_nonneg _)]
  dsimp only [Pi.add_apply]
  nlinarith [sq_nonneg (|f ω| - 1), sq_abs (f ω)]

theorem integral_abs_le_sqrt_sq {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    [IsProbabilityMeasure ℙ] {f : Ω → ℝ} (hf_meas : Measurable f)
    (hf_sq : Integrable (fun ω ↦ (f ω) ^ 2) ℙ) {K : ℝ}
    (hf_bd : ∫ ω, (f ω) ^ 2 ∂ℙ ≤ K) :
    ∫ ω, |f ω| ∂ℙ ≤ Real.sqrt K := by
  have hf_abs := integrable_abs_of_sq hf_meas hf_sq
  set c : ℝ := ∫ ω, |f ω| ∂ℙ
  have hc_nn : 0 ≤ c := integral_nonneg fun _ ↦ abs_nonneg _
  have heq : (fun ω ↦ (|f ω| - c) ^ 2) =
      fun ω ↦ ((f ω) ^ 2 - (2 * c) * |f ω|) + c ^ 2 := by
    ext ω
    rw [sub_sq, sq_abs]
    ring
  have hsub : Integrable (fun ω ↦ (f ω) ^ 2 - (2 * c) * |f ω|) ℙ :=
    hf_sq.sub (hf_abs.const_mul (2 * c))
  have hquad_nn : 0 ≤ ∫ ω, (|f ω| - c) ^ 2 ∂ℙ := integral_nonneg fun _ ↦ sq_nonneg _
  rw [heq, integral_add hsub (integrable_const _),
    integral_sub hf_sq (hf_abs.const_mul (2 * c)), integral_const_mul,
    integral_const, probReal_univ, one_smul] at hquad_nn
  have hc_sq : c ^ 2 ≤ K := by
    change (∫ ω, (f ω) ^ 2 ∂ℙ) - 2 * c * c + c ^ 2 ≥ 0 at hquad_nn
    linarith
  exact (Real.sqrt_sq hc_nn).symm.trans_le (Real.sqrt_le_sqrt hc_sq)

private lemma far_or_large_corr_bound (C₁ C₂ C₀ r q x : ℝ) (hC₁ : 0 ≤ C₁) (hr : 0 < r)
    (hC₀ : 0 ≤ C₀) (h_small : |q| ≤ r / 4 → x ≤ C₁ * |q|) (h_large : x ≤ C₂)
    (hC : 16 * C₂ ≤ C₀) :
    x ≤ C₁ * |q| + C₀ * q ^ 2 * r ^ (-2 : ℝ) := by
  by_cases hq : |q| ≤ r / 4
  · exact (h_small hq).trans (le_add_of_nonneg_right (by positivity))
  · push Not at hq
    have hq_sq : r ^ 2 / 16 ≤ q ^ 2 := by
      have : (r / 4) ^ 2 ≤ q ^ 2 := by nlinarith [abs_nonneg q, sq_abs q]
      linarith
    have h_one : 1 ≤ 16 * q ^ 2 * r ^ (-2 : ℝ) := by
      rw [show r ^ (-2 : ℝ) = (r ^ 2)⁻¹ by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hr.le, Real.rpow_natCast],
        ← div_eq_mul_inv, le_div_iff₀ (sq_pos_of_pos hr)]
      linarith
    rcases le_total 0 C₂ with hC₂_nn | hC₂_np
    · calc x ≤ C₂ := h_large
        _ ≤ C₂ * (16 * q ^ 2 * r ^ (-2 : ℝ)) := by
            simpa [mul_one] using mul_le_mul_of_nonneg_left h_one hC₂_nn
        _ = (16 * C₂) * (q ^ 2 * r ^ (-2 : ℝ)) := by ring
        _ ≤ C₀ * (q ^ 2 * r ^ (-2 : ℝ)) := by gcongr
        _ = C₀ * q ^ 2 * r ^ (-2 : ℝ) := by ring
        _ ≤ C₁ * |q| + C₀ * q ^ 2 * r ^ (-2 : ℝ) := le_add_of_nonneg_left (by positivity)
    · calc x ≤ C₂ := h_large
        _ ≤ 0 := hC₂_np
        _ ≤ C₁ * |q| + C₀ * q ^ 2 * r ^ (-2 : ℝ) := by positivity

theorem corrLine_term_pointwise_le {a R : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hR : 0 ≤ R)
    {j : ℤ} (hj_far : 16 * (R + 2) ≤ |(j : ℝ)|) {U q : ℝ} (hU : U ∈ Icc 0 1) :
    rectSupNorm R (corrLine a ((j : ℝ) + U) q) ≤
      (2 * R * a * (1 - a) * (2 : ℝ) ^ (2 - a)) * |q| * |(j : ℝ)| ^ (a - 2) +
        (32 * (2 * R) ^ a) * q ^ 2 * |(j : ℝ)| ^ (-2 : ℝ) := by
  have hj_pos : 0 < |(j : ℝ)| := by linarith
  have h_pow : (|(j : ℝ)| / 2) ^ (a - 2) = (2 : ℝ) ^ (2 - a) * |(j : ℝ)| ^ (a - 2) := by
    rw [div_eq_mul_inv, Real.mul_rpow hj_pos.le (by norm_num), Real.inv_rpow zero_le_two,
      ← Real.rpow_neg zero_le_two, show -(a - 2) = 2 - a by ring, mul_comm]
  have h1a : 0 ≤ 1 - a := by linarith
  refine (far_or_large_corr_bound
    ((2 * R * a * (1 - a) * (2 : ℝ) ^ (2 - a)) * |(j : ℝ)| ^ (a - 2))
    (2 * (2 * R) ^ a) (32 * (2 * R) ^ a) |(j : ℝ)| q
    (rectSupNorm R (corrLine a ((j : ℝ) + U) q))
    (by positivity) hj_pos (by positivity) (fun hq ↦ ?_)
    (rectSupNorm_corrLine_le ha0 ha1 hR ((j : ℝ) + U) q) (by linarith)).trans_eq (by ring)
  have hb := rectSupNorm_corrLine_le_of_far ha0 ha1 hR hj_far hU hq
  rw [h_pow] at hb
  exact hb.trans_eq (by ring)

theorem corrPeriodic_term_pointwise_le {a R : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hR : 0 ≤ R)
    {N : ℕ} (hN : 1 ≤ N) {j : ℤ} (hj : j ∈ centeredBlock N)
    (hj_far : 16 * (R + 2) ≤ |(j : ℝ)|) {U q : ℝ} (hU : U ∈ Icc 0 1) :
    rectSupNorm R (corrPeriodic a N ((j : ℝ) + U) q) ≤
      (2 * R * kernelBoundConst a * (8 / 3 : ℝ) ^ (2 - a)) * |q| * |(j : ℝ)| ^ (a - 2) +
        (32 * kernelBoundConst a * (2 * R) ^ a) * q ^ 2 * |(j : ℝ)| ^ (-2 : ℝ) := by
  have hj_pos : 0 < |(j : ℝ)| := by linarith
  have h_pow : ((3 / 8 : ℝ) * |(j : ℝ)|) ^ (a - 2) =
      (8 / 3 : ℝ) ^ (2 - a) * |(j : ℝ)| ^ (a - 2) := by
    rw [Real.mul_rpow (by norm_num) hj_pos.le, show (3 / 8 : ℝ) = (8 / 3 : ℝ)⁻¹ by norm_num,
      Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), show -(a - 2) = 2 - a by ring]
  have hk := kernelBoundConst_pos (a := a)
  refine (far_or_large_corr_bound
    ((2 * R * kernelBoundConst a * (8 / 3 : ℝ) ^ (2 - a)) * |(j : ℝ)| ^ (a - 2))
    (2 * kernelBoundConst a * (2 * R) ^ a) (32 * kernelBoundConst a * (2 * R) ^ a)
    |(j : ℝ)| q (rectSupNorm R (corrPeriodic a N ((j : ℝ) + U) q))
    (by positivity) hj_pos (by positivity) (fun hq ↦ ?_)
    (rectSupNorm_corrPeriodic_le ha0 ha1 hN hR ((j : ℝ) + U) q) (by linarith)).trans_eq (by ring)
  have hb := rectSupNorm_corrPeriodic_le_of_far ha0 ha1 hN hR hj hj_far hU hq
  rw [h_pow] at hb
  exact hb.trans_eq (by ring)

theorem measurable_corrLine_rectSupNorm {Ω : Type*} [MeasurableSpace Ω] {a R : ℝ}
    (ha0 : 0 < a) {U : Ω → ℝ} (hU : Measurable U) {q : ℤ → Ω → ℝ} (hq : ∀ j, Measurable (q j))
    (j : ℤ) :
    Measurable fun ω ↦ rectSupNorm R (corrLine a ((j : ℝ) + U ω) (q j ω)) := by
  refine measurable_rectSupNorm_of_continuous (fun ω ↦ (continuous_corrLine ha0 _ _).continuousOn)
    fun x x' ↦ ?_
  simp_rw [corrLine_def, deltaLine_def, lineKernel_def]
  have hm : ∀ (c : ℝ) (g : Ω → ℝ), Measurable g → Measurable fun ω ↦ -|c - g ω| ^ a :=
    fun c g hg ↦ ((continuous_neg.comp ((continuous_abs).rpow_const
      (fun _ ↦ Or.inr ha0.le))).measurable).comp (measurable_const.sub hg)
  exact ((hm x _ ((measurable_const.add hU).add (hq j))).sub
    (hm x' _ ((measurable_const.add hU).add (hq j)))).sub
    ((hm x _ (measurable_const.add hU)).sub (hm x' _ (measurable_const.add hU)))

theorem measurable_corrPeriodic_rectSupNorm {Ω : Type*} [MeasurableSpace Ω] {a R : ℝ}
    (ha0 : 0 < a) (N : ℕ) {U : Ω → ℝ} (hU : Measurable U) {q : ℤ → Ω → ℝ}
    (hq : ∀ j, Measurable (q j)) (j : ℤ) :
    Measurable fun ω ↦ rectSupNorm R (corrPeriodic a N ((j : ℝ) + U ω) (q j ω)) := by
  refine measurable_rectSupNorm_of_continuous
    (fun ω ↦ (continuous_corrPeriodic ha0 N _ _).continuousOn) fun x x' ↦ ?_
  simp_rw [corrPeriodic_def, deltaPeriodic_def]
  have hcont := (continuous_periodicKernel ha0 N).measurable
  exact ((hcont.comp (measurable_const.sub ((measurable_const.add hU).add (hq j)))).sub
    (hcont.comp (measurable_const.sub ((measurable_const.add hU).add (hq j))))).sub
    ((hcont.comp (measurable_const.sub (measurable_const.add hU))).sub
    (hcont.comp (measurable_const.sub (measurable_const.add hU))))

theorem tail_term_expectation_le {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    [IsProbabilityMeasure ℙ] {a K A₁ A₂ : ℝ} (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂)
    {q : ℤ → Ω → ℝ} (hq : ∀ j, Measurable (q j))
    (hq_sq : ∀ j, Integrable (fun ω ↦ (q j ω) ^ 2) ℙ)
    (hq_bd : ∀ j, ∫ ω, (q j ω) ^ 2 ∂ℙ ≤ K) {F : ℤ → Ω → ℝ}
    (hF_meas : ∀ j, Measurable (F j)) (hF_nn : ∀ j ω, 0 ≤ F j ω)
    {M : ℕ} (hF_bd : ∀ j, (M : ℤ) < |j| → ∀ ω,
      F j ω ≤ A₁ * |q j ω| * |(j : ℝ)| ^ (a - 2) + A₂ * (q j ω) ^ 2 * |(j : ℝ)| ^ (-2 : ℝ))
    {j : ℤ} (hjM : (M : ℤ) < |j|) :
    Integrable (F j) ℙ ∧
      ∫ ω, F j ω ∂ℙ ≤
        A₁ * Real.sqrt K * |(j : ℝ)| ^ (a - 2) + A₂ * K * |(j : ℝ)| ^ (-2 : ℝ) := by
  let B : Ω → ℝ := fun ω ↦
    A₁ * |q j ω| * |(j : ℝ)| ^ (a - 2) + A₂ * (q j ω) ^ 2 * |(j : ℝ)| ^ (-2 : ℝ)
  have h1 : Integrable (fun ω ↦ A₁ * |q j ω| * |(j : ℝ)| ^ (a - 2)) ℙ :=
    ((integrable_abs_of_sq (hq j) (hq_sq j)).const_mul A₁).mul_const _
  have h2 : Integrable (fun ω ↦ A₂ * (q j ω) ^ 2 * |(j : ℝ)| ^ (-2 : ℝ)) ℙ :=
    ((hq_sq j).const_mul A₂).mul_const _
  have hB_int : Integrable B ℙ := h1.add h2
  have hF_int : Integrable (F j) ℙ := hB_int.mono' (hF_meas j).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (hF_nn j ω)]; exact hF_bd j hjM ω)
  refine ⟨hF_int, (integral_mono hF_int hB_int fun ω ↦ hF_bd j hjM ω).trans ?_⟩
  have hB_eq : ∫ ω, B ω ∂ℙ =
      A₁ * (∫ ω, |q j ω| ∂ℙ) * |(j : ℝ)| ^ (a - 2) +
        A₂ * (∫ ω, (q j ω) ^ 2 ∂ℙ) * |(j : ℝ)| ^ (-2 : ℝ) := by
    dsimp only [B]
    rw [integral_add h1 h2, integral_mul_const, integral_const_mul,
      integral_mul_const, integral_const_mul]
  rw [hB_eq]
  have habs := integral_abs_le_sqrt_sq (hq j) (hq_sq j) (hq_bd j)
  have hsq := hq_bd j
  gcongr

theorem tail_majorant_tsum_le {a R K A₁ A₂ : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hK : 0 ≤ K)
    (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) {M : ℕ} (hM1 : 1 ≤ M)
    (hbound1 : A₁ * (2 / (1 - a)) ≤
      max 0 (max (4 * R * a * (2 : ℝ) ^ (2 - a))
        (4 * R * kernelBoundConst a * (8 / 3 : ℝ) ^ (2 - a) / (1 - a))))
    (hbound2 : A₂ * 2 ≤ max 0 (max (64 * (2 * R) ^ a) (64 * kernelBoundConst a * (2 * R) ^ a))) :
    let b : ℤ → ℝ := fun j ↦
      if (M : ℤ) < |j| then A₁ * Real.sqrt K * |(j : ℝ)| ^ (a - 2) +
        A₂ * K * |(j : ℝ)| ^ (-2 : ℝ) else 0
    Summable b ∧
      ∑' j : ℤ, b j ≤ tailBoundConst a R * (Real.sqrt K * (M : ℝ) ^ (a - 1) + K / (M : ℝ)) := by
  intro b
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hs1 := (summable_int_tail_rpow_neg (p := 2 - a) (by linarith) M)
  have hs2 := (summable_int_tail_rpow_neg (p := 2) (by norm_num) M)
  have hb_eq : b = fun j ↦
      A₁ * Real.sqrt K * (if (M : ℤ) < |j| then |(j : ℝ)| ^ (-(2 - a)) else 0) +
        A₂ * K * (if (M : ℤ) < |j| then |(j : ℝ)| ^ (-(2 : ℝ)) else 0) := by
    ext j; by_cases hjM : (M : ℤ) < |j|
    · simp only [b, hjM, ↓reduceIte, show -(2 - a) = a - 2 by ring]
    · simp [b, hjM]
  have hb_sum : Summable b := hb_eq ▸ (hs1.mul_left _).add (hs2.mul_left _)
  refine ⟨hb_sum, ?_⟩
  rw [hb_eq, Summable.tsum_add (hs1.mul_left _) (hs2.mul_left _), tsum_mul_left, tsum_mul_left]
  have ht1 := tsum_int_tail_rpow_neg_le (p := 2 - a) (by linarith) hM1
  have ht2 := tsum_int_tail_rpow_neg_le (p := 2) (by norm_num) hM1
  have hle1 : A₁ * Real.sqrt K *
      (∑' j : ℤ, if (M : ℤ) < |j| then |(j : ℝ)| ^ (-(2 - a)) else 0) ≤
      A₁ * (2 / (1 - a)) * (Real.sqrt K * (M : ℝ) ^ (a - 1)) :=
    (mul_le_mul_of_nonneg_left ht1 (mul_nonneg hA₁ (Real.sqrt_nonneg K))).trans_eq
      (by rw [show 1 - (2 - a) = a - 1 by ring, show 2 - a - 1 = 1 - a by ring]; ring)
  have hle2 : A₂ * K * (∑' j : ℤ, if (M : ℤ) < |j| then |(j : ℝ)| ^ (-(2 : ℝ)) else 0) ≤
      A₂ * 2 * (K / (M : ℝ)) :=
    (mul_le_mul_of_nonneg_left ht2 (mul_nonneg hA₂ hK)).trans_eq
      (by rw [show (1 - 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one, div_eq_mul_inv]; norm_num; ring)
  set M₁ := max 0 (max (4 * R * a * (2 : ℝ) ^ (2 - a))
    (4 * R * kernelBoundConst a * (8 / 3 : ℝ) ^ (2 - a) / (1 - a)))
  set M₂ := max 0 (max (64 * (2 * R) ^ a) (64 * kernelBoundConst a * (2 * R) ^ a))
  have hX : 0 ≤ Real.sqrt K * (M : ℝ) ^ (a - 1) := by positivity
  have hY : 0 ≤ K / (M : ℝ) := by positivity
  calc A₁ * Real.sqrt K * (∑' j : ℤ, if (M : ℤ) < |j| then |(j : ℝ)| ^ (-(2 - a)) else 0) +
        A₂ * K * (∑' j : ℤ, if (M : ℤ) < |j| then |(j : ℝ)| ^ (-(2 : ℝ)) else 0)
      ≤ A₁ * (2 / (1 - a)) * (Real.sqrt K * (M : ℝ) ^ (a - 1)) + A₂ * 2 * (K / (M : ℝ)) :=
        add_le_add hle1 hle2
    _ ≤ M₁ * (Real.sqrt K * (M : ℝ) ^ (a - 1)) + M₂ * (K / (M : ℝ)) := by gcongr
    _ ≤ (1 + M₁ + M₂) * (Real.sqrt K * (M : ℝ) ^ (a - 1) + K / (M : ℝ)) := by
        have hM₁ : 0 ≤ M₁ := le_max_left _ _; have hM₂ : 0 ≤ M₂ := le_max_left _ _; nlinarith
    _ = tailBoundConst a R * (Real.sqrt K * (M : ℝ) ^ (a - 1) + K / (M : ℝ)) := by
        rw [tailBoundConst_def]

theorem lineTail_enorm_and_majorant {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    [IsProbabilityMeasure ℙ] {a R K : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hR : 0 ≤ R)
    (hK : 0 ≤ K) {M : ℕ} (hM : 16 * (R + 2) ≤ (M : ℝ))
    {U : Ω → ℝ} (hU : Measurable U) (hU_mem : ∀ ω, U ω ∈ Icc 0 1)
    {q : ℤ → Ω → ℝ} (hq : ∀ j, Measurable (q j))
    (hq_sq : ∀ j, Integrable (fun ω ↦ (q j ω) ^ 2) ℙ)
    (hq_bd : ∀ j, ∫ ω, (q j ω) ^ 2 ∂ℙ ≤ K) :
    let F : ℤ → Ω → ℝ := fun j ω ↦
      if (M : ℤ) < |j| then rectSupNorm R (corrLine a ((j : ℝ) + U ω) (q j ω)) else 0
    let b : ℤ → ℝ := fun j ↦
      if (M : ℤ) < |j| then
        (2 * R * a * (1 - a) * (2 : ℝ) ^ (2 - a)) * Real.sqrt K * |(j : ℝ)| ^ (a - 2) +
          (32 * (2 * R) ^ a) * K * |(j : ℝ)| ^ (-2 : ℝ)
      else 0
    (∀ j, Integrable (F j) ℙ ∧ ∫ ω, F j ω ∂ℙ ≤ b j) ∧ Summable b ∧
      ∑' j : ℤ, b j ≤ tailBoundConst a R * (Real.sqrt K * (M : ℝ) ^ (a - 1) + K / (M : ℝ)) ∧
      ∑' j : ℤ, ∫⁻ ω, ‖F j ω‖ₑ ∂ℙ ≤
        ENNReal.ofReal (tailBoundConst a R * (Real.sqrt K * (M : ℝ) ^ (a - 1) + K / (M : ℝ))) := by
  intro F b
  have hM1 : 1 ≤ M := by
    have : (32 : ℝ) ≤ (M : ℝ) := by linarith
    exact_mod_cast (by linarith : (1 : ℝ) ≤ (M : ℝ))
  have h1a : 0 ≤ 1 - a := by linarith
  set A₁ : ℝ := 2 * R * a * (1 - a) * (2 : ℝ) ^ (2 - a)
  set A₂ : ℝ := 32 * (2 * R) ^ a
  have hA₁ : 0 ≤ A₁ := by positivity
  have hA₂ : 0 ≤ A₂ := by positivity
  have hF_meas : ∀ j, Measurable (F j) := fun j ↦ by
    by_cases hjM : (M : ℤ) < |j|
    · simpa [F, hjM] using measurable_corrLine_rectSupNorm ha0 hU hq j
    · have h0 : F j = 0 := by ext ω; simp [F, hjM]
      rw [h0]; exact measurable_const
  have hF_nn : ∀ j ω, 0 ≤ F j ω := fun j ω ↦ by
    dsimp only [F]; split_ifs <;> [exact rectSupNorm_nonneg _ _; exact le_rfl]
  have hterm : ∀ j, Integrable (F j) ℙ ∧ ∫ ω, F j ω ∂ℙ ≤ b j := fun j ↦ by
    by_cases hjM : (M : ℤ) < |j|
    · have he := tail_term_expectation_le hA₁ hA₂ hq hq_sq hq_bd hF_meas hF_nn
        (fun j' hj' ω ↦ by
          have hj'_far : 16 * (R + 2) ≤ |(j' : ℝ)| := by
            have : (M : ℝ) < |(j' : ℝ)| := by exact_mod_cast hj'
            linarith
          dsimp only [F]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hj' h]
          exact corrLine_term_pointwise_le ha0 ha1 hR hj'_far (hU_mem ω)) hjM
      simpa only [b, hjM, ↓reduceIte] using he
    · have h0 : F j = 0 := by ext ω; simp [F, hjM]
      rw [h0]; simp [b, hjM]
  have hbd1 : A₁ * (2 / (1 - a)) ≤
      max 0 (max (4 * R * a * (2 : ℝ) ^ (2 - a))
        (4 * R * kernelBoundConst a * (8 / 3 : ℝ) ^ (2 - a) / (1 - a))) := by
    rw [show A₁ * (2 / (1 - a)) = 4 * R * a * (2 : ℝ) ^ (2 - a) by
      dsimp [A₁]; field_simp [show 1 - a ≠ 0 by linarith]; ring]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have hbd2 : A₂ * 2 ≤
      max 0 (max (64 * (2 * R) ^ a) (64 * kernelBoundConst a * (2 * R) ^ a)) := by
    rw [show A₂ * 2 = 64 * (2 * R) ^ a by dsimp [A₂]; ring]
    exact (le_max_left _ _).trans (le_max_right _ _)
  obtain ⟨hb_sum, hb_le⟩ := tail_majorant_tsum_le ha0 ha1 hK hA₁ hA₂ hM1 hbd1 hbd2
  refine ⟨hterm, hb_sum, hb_le, ?_⟩
  have hterm_le : ∀ j : ℤ, ∫⁻ ω, ‖F j ω‖ₑ ∂ℙ ≤ ENNReal.ofReal (b j) := fun j ↦ by
    have ⟨hFj_int, hFj_le⟩ := hterm j
    have hl_eq : ∫⁻ ω, ‖F j ω‖ₑ ∂ℙ = ENNReal.ofReal (∫ ω, F j ω ∂ℙ) := by
      simp_rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hF_nn j _)]
      exact (ofReal_integral_eq_lintegral_ofReal hFj_int (Eventually.of_forall (hF_nn j))).symm
    rw [hl_eq]; exact ENNReal.ofReal_le_ofReal hFj_le
  have hb_nn : ∀ j : ℤ, 0 ≤ b j := fun j ↦ by
    dsimp only [b]
    by_cases hjM : (M : ℤ) < |j|
    · simp only [hjM, ↓reduceIte]; positivity
    · simp [hjM]
  refine (tsum_le_tsum hterm_le).trans ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg hb_nn hb_sum]
  exact ENNReal.ofReal_le_ofReal hb_le

theorem tendsto_sum_Icc_of_summable {E : Type*} [NormedAddCommGroup E] {f : ℤ → E}
    (hf : Summable f) :
    Tendsto (fun m : ℕ ↦ ∑ j ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), f j) atTop (𝓝 (∑' j : ℤ, f j)) := by
  refine hf.hasSum.comp (tendsto_atTop_atTop.mpr fun s ↦ ⟨s.sup Int.natAbs, fun m hm j hj ↦ ?_⟩)
  have hle : j.natAbs ≤ m := (Finset.le_sup hj).trans hm
  rw [Finset.mem_Icc]; omega

theorem ae_summable_rectSupNorm_corrLine_of_M {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    [IsProbabilityMeasure ℙ] {a R K : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hR : 0 ≤ R)
    (hK : 0 ≤ K) {M : ℕ} (hM : 16 * (R + 2) ≤ (M : ℝ))
    {U : Ω → ℝ} (hU : Measurable U) (hU_mem : ∀ ω, U ω ∈ Icc 0 1)
    {q : ℤ → Ω → ℝ} (hq : ∀ j, Measurable (q j))
    (hq_sq : ∀ j, Integrable (fun ω ↦ (q j ω) ^ 2) ℙ)
    (hq_bd : ∀ j, ∫ ω, (q j ω) ^ 2 ∂ℙ ≤ K) :
    ∀ᵐ ω ∂ℙ, Summable fun j : ℤ ↦ rectSupNorm R (corrLine a ((j : ℝ) + U ω) (q j ω)) := by
  let F : ℤ → Ω → ℝ := fun j ω ↦
    if (M : ℤ) < |j| then rectSupNorm R (corrLine a ((j : ℝ) + U ω) (q j ω)) else 0
  have htsum_ne : ∑' j : ℤ, ∫⁻ ω, ‖F j ω‖ₑ ∂ℙ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (lineTail_enorm_and_majorant ha0 ha1 hR hK hM hU hU_mem hq hq_sq hq_bd).2.2.2
  have hmeas_en : ∀ j : ℤ, AEMeasurable (fun ω ↦ ‖F j ω‖ₑ) ℙ := fun j ↦ by
    have hm : Measurable (F j) := by
      by_cases hjM : (M : ℤ) < |j|
      · simpa [F, hjM] using measurable_corrLine_rectSupNorm ha0 hU hq j
      · have h0 : F j = 0 := by ext ω; simp [F, hjM]
        rw [h0]; exact measurable_const
    exact hm.eNorm.aemeasurable
  have hlint_lt : ∫⁻ ω, (∑' j : ℤ, ‖F j ω‖ₑ) ∂ℙ < ⊤ := by
    rw [lintegral_tsum hmeas_en]; exact lt_top_iff_ne_top.mpr htsum_ne
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hmeas_en) hlint_lt.ne] with ω hω_lt
  have hF_nn : ∀ j : ℤ, 0 ≤ F j ω := fun j ↦ by
    dsimp only [F]; split_ifs <;> [exact rectSupNorm_nonneg _ _; exact le_rfl]
  have hsum_F : Summable fun j : ℤ ↦ F j ω := by
    have hnnreal : ∑' j : ℤ, ((Real.toNNReal (F j ω) : ℝ≥0) : ℝ≥0∞) ≠ ⊤ := by
      convert hω_lt.ne using 2; ext j
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hF_nn j), ENNReal.ofReal]
    have hs := NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp hnnreal)
    exact hs.congr fun j ↦ Real.coe_toNNReal (F j ω) (hF_nn j)
  refine hsum_F.congr_cofinite (Filter.eventually_cofinite.mpr ?_)
  refine (Finset.finite_toSet (Finset.Icc (-(M : ℤ)) (M : ℤ))).subset fun j hj ↦ ?_
  simp only [Finset.mem_coe, Finset.mem_Icc]
  by_contra hnot
  apply hj
  have hjM : (M : ℤ) < |j| := lt_of_not_ge fun h ↦ hnot (abs_le.mp h)
  dsimp only [F]
  split_ifs
  rfl

theorem integrable_lineCorrectionTail {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    [IsProbabilityMeasure ℙ] {a R K : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hR : 0 ≤ R)
    (hK : 0 ≤ K) {M : ℕ} (hM : 16 * (R + 2) ≤ (M : ℝ))
    {U : Ω → ℝ} (hU : Measurable U) (hU_mem : ∀ ω, U ω ∈ Icc 0 1)
    {q : ℤ → Ω → ℝ} (hq : ∀ j, Measurable (q j))
    (hq_sq : ∀ j, Integrable (fun ω ↦ (q j ω) ^ 2) ℙ)
    (hq_bd : ∀ j, ∫ ω, (q j ω) ^ 2 ∂ℙ ≤ K) :
    Integrable (fun ω ↦ ∑' j : ℤ,
      if (M : ℤ) < |j| then rectSupNorm R (corrLine a ((j : ℝ) + U ω) (q j ω)) else 0) ℙ := by
  let F : ℤ → Ω → ℝ := fun j ω ↦
    if (M : ℤ) < |j| then rectSupNorm R (corrLine a ((j : ℝ) + U ω) (q j ω)) else 0
  have hae_sum : ∀ᵐ ω ∂ℙ, Summable (fun j : ℤ ↦ F j ω) := by
    filter_upwards [ae_summable_rectSupNorm_corrLine_of_M ha0 ha1 hR hK hM hU hU_mem hq hq_sq
      hq_bd] with ω hω
    exact hω.of_nonneg_of_le (fun j ↦ by
      dsimp only [F]; split_ifs <;> [exact rectSupNorm_nonneg _ _; exact le_rfl])
      fun j ↦ by dsimp only [F]; split_ifs <;> [exact le_rfl; exact rectSupNorm_nonneg _ _]
  have hS_meas : AEStronglyMeasurable (fun ω ↦ ∑' j : ℤ, F j ω) ℙ := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun (m : ℕ) ω ↦ ∑ j ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), F j ω)
      (fun (m : ℕ) ↦ ?_) ?_
    · refine (Finset.measurable_sum _ fun j _ ↦ ?_).aestronglyMeasurable
      by_cases hjM : (M : ℤ) < |j|
      · simpa [F, hjM] using measurable_corrLine_rectSupNorm ha0 hU hq j
      · have h0 : F j = 0 := by ext ω; simp [F, hjM]
        rw [h0]; exact measurable_const
    · filter_upwards [hae_sum] with ω hω; exact tendsto_sum_Icc_of_summable hω
  refine ⟨hS_meas, ?_⟩
  have htsum_lt : ∑' j : ℤ, ∫⁻ ω, ‖F j ω‖ₑ ∂ℙ < ⊤ := lt_of_le_of_lt
    (lineTail_enorm_and_majorant ha0 ha1 hR hK hM hU hU_mem hq hq_sq hq_bd).2.2.2
    ENNReal.ofReal_lt_top
  have hmeas_en : ∀ j : ℤ, AEMeasurable (fun ω ↦ ‖F j ω‖ₑ) ℙ := fun j ↦ by
    have hm : Measurable (F j) := by
      by_cases hjM : (M : ℤ) < |j|
      · simpa [F, hjM] using measurable_corrLine_rectSupNorm ha0 hU hq j
      · have h0 : F j = 0 := by ext ω; simp [F, hjM]
        rw [h0]; exact measurable_const
    exact hm.eNorm.aemeasurable
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) (by rwa [lintegral_tsum hmeas_en])
  filter_upwards [hae_sum] with ω hω
  have hF_nn : ∀ j : ℤ, 0 ≤ F j ω := fun j ↦ by
    dsimp only [F]; split_ifs <;> [exact rectSupNorm_nonneg _ _; exact le_rfl]
  rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (tsum_nonneg hF_nn),
    ENNReal.ofReal_tsum_of_nonneg hF_nn hω]
  exact tsum_le_tsum fun j ↦ by rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hF_nn j)]

theorem integral_lineCorrectionTail_le {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    [IsProbabilityMeasure ℙ] {a R K : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hR : 0 ≤ R)
    (hK : 0 ≤ K) {M : ℕ} (hM : 16 * (R + 2) ≤ (M : ℝ))
    {U : Ω → ℝ} (hU : Measurable U) (hU_mem : ∀ ω, U ω ∈ Icc 0 1)
    {q : ℤ → Ω → ℝ} (hq : ∀ j, Measurable (q j))
    (hq_sq : ∀ j, Integrable (fun ω ↦ (q j ω) ^ 2) ℙ)
    (hq_bd : ∀ j, ∫ ω, (q j ω) ^ 2 ∂ℙ ≤ K) :
    ∫ ω, (∑' j : ℤ,
      if (M : ℤ) < |j| then rectSupNorm R (corrLine a ((j : ℝ) + U ω) (q j ω)) else 0) ∂ℙ ≤
      tailBoundConst a R * (Real.sqrt K * (M : ℝ) ^ (a - 1) + K / (M : ℝ)) := by
  let F : ℤ → Ω → ℝ := fun j ω ↦
    if (M : ℤ) < |j| then rectSupNorm R (corrLine a ((j : ℝ) + U ω) (q j ω)) else 0
  have hpack := lineTail_enorm_and_majorant ha0 ha1 hR hK hM hU hU_mem hq hq_sq hq_bd
  have hmeas_F : ∀ j : ℤ, AEStronglyMeasurable (F j) ℙ := fun j ↦ (hpack.1 j).1.1
  have htsum_ne : ∑' j : ℤ, ∫⁻ ω, ‖F j ω‖ₑ ∂ℙ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hpack.2.2.2
  change ∫ ω, ∑' j : ℤ, F j ω ∂ℙ ≤ _
  rw [integral_tsum hmeas_F htsum_ne]
  have hsum_int : Summable fun j : ℤ ↦ ∫ ω, F j ω ∂ℙ :=
    hpack.2.1.of_nonneg_of_le
      (fun j ↦ integral_nonneg fun ω ↦ by
        dsimp only [F]; split_ifs <;> [exact rectSupNorm_nonneg _ _; exact le_rfl])
      (fun j ↦ (hpack.1 j).2)
  exact (hsum_int.tsum_le_tsum (fun j ↦ (hpack.1 j).2) hpack.2.1).trans hpack.2.2.1

theorem integrable_periodicCorrectionTail {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    [IsProbabilityMeasure ℙ] {a R : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hR : 0 ≤ R)
    {M N : ℕ} (hM : 16 * (R + 2) ≤ (M : ℝ)) (hMN : 2 * M ≤ N)
    {U : Ω → ℝ} (hU : Measurable U) {q : ℤ → Ω → ℝ} (hq : ∀ j, Measurable (q j)) :
    Integrable (fun ω ↦ ∑ j ∈ centeredBlock N with (M : ℤ) < |j|,
      rectSupNorm R (corrPeriodic a N ((j : ℝ) + U ω) (q j ω))) ℙ := by
  have hN : 1 ≤ N := by
    have : (32 : ℝ) ≤ (M : ℝ) := by linarith
    have : 1 ≤ M := by exact_mod_cast (by linarith : (1 : ℝ) ≤ (M : ℝ))
    omega
  refine MeasureTheory.integrable_finsetSum _ fun j _ ↦ ?_
  refine (integrable_const (2 * kernelBoundConst a * (2 * R) ^ a)).mono'
    (measurable_corrPeriodic_rectSupNorm ha0 N hU hq j).aestronglyMeasurable ?_
  filter_upwards with ω
  rw [Real.norm_of_nonneg (rectSupNorm_nonneg R _)]
  exact rectSupNorm_corrPeriodic_le ha0 ha1 hN hR ((j : ℝ) + U ω) (q j ω)

theorem integral_periodicCorrectionTail_le {Ω : Type*} [MeasurableSpace Ω]
    {ℙ : Measure Ω} [IsProbabilityMeasure ℙ] {a R K : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hR : 0 ≤ R) (hK : 0 ≤ K) {M N : ℕ} (hM : 16 * (R + 2) ≤ (M : ℝ)) (hMN : 2 * M ≤ N)
    {U : Ω → ℝ} (hU : Measurable U) (hU_mem : ∀ ω, U ω ∈ Icc 0 1)
    {q : ℤ → Ω → ℝ} (hq : ∀ j, Measurable (q j))
    (hq_sq : ∀ j, Integrable (fun ω ↦ (q j ω) ^ 2) ℙ)
    (hq_bd : ∀ j, ∫ ω, (q j ω) ^ 2 ∂ℙ ≤ K) :
    ∫ ω, (∑ j ∈ centeredBlock N with (M : ℤ) < |j|,
      rectSupNorm R (corrPeriodic a N ((j : ℝ) + U ω) (q j ω))) ∂ℙ ≤
      tailBoundConst a R * (Real.sqrt K * (M : ℝ) ^ (a - 1) + K / (M : ℝ)) := by
  have hM1 : 1 ≤ M := by
    have : (32 : ℝ) ≤ (M : ℝ) := by linarith
    exact_mod_cast (by linarith : (1 : ℝ) ≤ (M : ℝ))
  have hN : 1 ≤ N := by omega
  set A₁ : ℝ := 2 * R * kernelBoundConst a * (8 / 3 : ℝ) ^ (2 - a)
  set A₂ : ℝ := 32 * kernelBoundConst a * (2 * R) ^ a
  have hk := kernelBoundConst_pos (a := a)
  have hA₁ : 0 ≤ A₁ := by positivity
  have hA₂ : 0 ≤ A₂ := by positivity
  let b : ℤ → ℝ := fun j ↦
    if (M : ℤ) < |j| then A₁ * Real.sqrt K * |(j : ℝ)| ^ (a - 2) +
      A₂ * K * |(j : ℝ)| ^ (-2 : ℝ) else 0
  have hbd1 : A₁ * (2 / (1 - a)) ≤
      max 0 (max (4 * R * a * (2 : ℝ) ^ (2 - a))
        (4 * R * kernelBoundConst a * (8 / 3 : ℝ) ^ (2 - a) / (1 - a))) := by
    rw [show A₁ * (2 / (1 - a)) = 4 * R * kernelBoundConst a * (8 / 3 : ℝ) ^ (2 - a) / (1 - a) by
      dsimp [A₁]; ring]
    exact (le_max_right _ _).trans (le_max_right _ _)
  have hbd2 : A₂ * 2 ≤
      max 0 (max (64 * (2 * R) ^ a) (64 * kernelBoundConst a * (2 * R) ^ a)) := by
    rw [show A₂ * 2 = 64 * kernelBoundConst a * (2 * R) ^ a by dsimp [A₂]; ring]
    exact (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨hb_sum, hb_le⟩ := tail_majorant_tsum_le ha0 ha1 hK hA₁ hA₂ hM1 hbd1 hbd2
  have hb_nn : ∀ j : ℤ, 0 ≤ b j := fun j ↦ by dsimp only [b]; split_ifs <;> positivity
  have hint : ∀ j ∈ (centeredBlock N).filter (fun j ↦ (M : ℤ) < |j|),
      Integrable (fun ω ↦ rectSupNorm R (corrPeriodic a N ((j : ℝ) + U ω) (q j ω))) ℙ :=
    fun j _ ↦ (integrable_const (2 * kernelBoundConst a * (2 * R) ^ a)).mono'
      (measurable_corrPeriodic_rectSupNorm ha0 N hU hq j).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (rectSupNorm_nonneg R _)]
        exact rectSupNorm_corrPeriodic_le ha0 ha1 hN hR _ _)
  rw [MeasureTheory.integral_finsetSum _ hint]
  have hterm : ∀ j ∈ (centeredBlock N).filter (fun j ↦ (M : ℤ) < |j|),
      ∫ ω, rectSupNorm R (corrPeriodic a N ((j : ℝ) + U ω) (q j ω)) ∂ℙ ≤ b j := fun j hj ↦ by
    rw [Finset.mem_filter] at hj
    let G : ℤ → Ω → ℝ := fun j' ω ↦
      if j' ∈ centeredBlock N then
        rectSupNorm R (corrPeriodic a N ((j' : ℝ) + U ω) (q j' ω))
      else 0
    have hG_meas : ∀ j', Measurable (G j') := fun j' ↦ by
      by_cases hmem : j' ∈ centeredBlock N
      · have hG_eq : G j' = fun ω ↦ rectSupNorm R (corrPeriodic a N ((j' : ℝ) + U ω) (q j' ω)) :=
          funext fun ω ↦ by dsimp only [G]; split_ifs; rfl
        rw [hG_eq]
        exact measurable_corrPeriodic_rectSupNorm ha0 N hU hq j'
      · have hG_eq : G j' = fun _ ↦ 0 := funext fun ω ↦ by dsimp only [G]; split_ifs; rfl
        rw [hG_eq]
        exact measurable_const
    have hG_nn : ∀ j' ω, 0 ≤ G j' ω := fun j' ω ↦ by
      dsimp only [G]; split_ifs <;> [exact rectSupNorm_nonneg _ _; exact le_rfl]
    have he := (tail_term_expectation_le hA₁ hA₂ hq hq_sq hq_bd hG_meas hG_nn
      (fun j' hj' ω ↦ by
        dsimp only [G]; split_ifs with hmem
        · have hj'_far : 16 * (R + 2) ≤ |(j' : ℝ)| := by
            have : (M : ℝ) < |(j' : ℝ)| := by exact_mod_cast hj'
            linarith
          exact corrPeriodic_term_pointwise_le ha0 ha1 hR hN hmem hj'_far (hU_mem ω)
        · positivity) hj.2).2
    have hG_at : ∀ ω, G j ω = rectSupNorm R (corrPeriodic a N ((j : ℝ) + U ω) (q j ω)) :=
      fun ω ↦ by dsimp only [G]; exact ite_eq_left_iff.mpr fun h ↦ absurd hj.1 h
    have hb_at : b j = A₁ * Real.sqrt K * |(j : ℝ)| ^ (a - 2) +
        A₂ * K * |(j : ℝ)| ^ (-2 : ℝ) := by
      dsimp only [b]; exact ite_eq_left_iff.mpr fun h ↦ absurd hj.2 h
    simp_rw [hG_at] at he
    exact he.trans_eq hb_at.symm
  exact ((Finset.sum_le_sum hterm).trans
    (hb_sum.sum_le_tsum _ fun j _ ↦ hb_nn j)).trans hb_le

end Papers.arxiv_2609_28503
