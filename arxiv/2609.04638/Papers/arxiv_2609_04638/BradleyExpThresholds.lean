module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muneya Matsui, "Can we further improve the
   central limit theorem for stationary $\rho$-mixing sequences $?$", arXiv:2609.04638,
   https://arxiv.org/abs/2609.04638. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_04638.BradleyThresholds

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
Copyright (c) 2026 Muneya Matsui (original LaTeX source, `arXiv:2609.04638`, CC BY 4.0)
and the Formal Papers contributors (Lean 4 formalization).
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0).
See `SOURCE_LICENSE.txt`.

# Bradley (1.5) Stretched-Exponential Thresholds and Errata (`arXiv:2609.04638`)

This module proves the sharp Bradley `(1.5)` sum $o(n)$ threshold characterizations and verified
erratum disproofs for Remarks 2.6(ii) and 2.8(i) in Muneya Matsui, *"Can we further improve the
central limit theorem for stationary $\rho$-mixing sequences $?$"*, `arXiv:2609.04638` (`v1`),
under the standing base-$2$ convention $\log x = \log_2 x$ (see
`README.md#formalization-notes`).

## Main declarations

- `remark_2_6_threshold_o_n_iff`, `remark_2_8_threshold_o_n_iff`: sharp $o(n)$ threshold
  equivalences for Remarks 2.6(ii) and 2.8(i) under $\log = \log_2$.
- `erratum_remark_2_6_ineq_false`, `erratum_remark_2_6_eq_false`,
  `erratum_remark_2_6_threshold_false`, `erratum_remark_2_8_threshold_false`: verified disproofs
  of the base-$e$ remark inequality, equality, and unscaled thresholds in `arXiv:2609.04638v1`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2609_04638

section Remark26

private lemma sum_tauExp_bounds {α γ : ℝ} (hα : 0 ≤ α) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {n : ℕ} (hn : 2 ≤ n) :
    α * (1 - Real.log 2 / γ + (Real.log 2 / γ) * log2 (n : ℝ) ^ γ) ≤
        ∑ k ∈ Finset.Icc 1 n, (k : ℝ)⁻¹ * tauExp α (1 - γ) k ∧
      ∑ k ∈ Finset.Icc 1 n, (k : ℝ)⁻¹ * tauExp α (1 - γ) k ≤
        α * (3 / 2 - Real.log 2 / γ + (Real.log 2 / γ) * log2 (n : ℝ) ^ γ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsplit : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hsum_eq : ∑ k ∈ Finset.Icc 1 n, (k : ℝ)⁻¹ * tauExp α (1 - γ) k =
      α * (1 + ∑ k ∈ Finset.Icc 2 n, (k : ℝ)⁻¹ * log2 (k : ℝ) ^ (-(1 - γ))) := by
    rw [hsplit, Finset.sum_insert (by simp)]
    have hk1 : ((1 : ℕ) : ℝ)⁻¹ * tauExp α (1 - γ) 1 = α * 1 := by
      norm_num; rw [tauExp_def, log2Vee2_def]
      norm_num [max_eq_right (by norm_num : (1 : ℝ) ≤ 2), log2_two_eq_one, Real.one_rpow]
    have hrest : ∑ k ∈ Finset.Icc 2 n, (k : ℝ)⁻¹ * tauExp α (1 - γ) k =
        α * ∑ k ∈ Finset.Icc 2 n, (k : ℝ)⁻¹ * log2 (k : ℝ) ^ (-(1 - γ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
      rw [tauExp_def, log2Vee2_def, max_eq_left (by exact_mod_cast hk2)]
      ring
    rw [hk1, hrest, mul_add]
  have hsand := sum_Icc_sandwich_of_antitone (a := 2) (by omega)
    (g := fun t ↦ t⁻¹ * log2 t ^ (-(1 - γ))) (F := fun t ↦ (Real.log 2 / γ) * log2 t ^ γ)
    (fun t ht2 ↦ by
      norm_num at ht2
      have ht_pos : 0 < t := by linarith
      have hlt_pos : 0 < log2 t := lt_of_lt_of_le zero_lt_one (log2_ge_one_of_two_le ht2)
      have h1 := (Real.hasDerivAt_log ht_pos.ne').div_const (Real.log 2)
      have h2 :=
        ((Real.hasDerivAt_rpow_const (Or.inl hlt_pos.ne') (p := γ)).comp t h1).const_mul
          (Real.log 2 / γ)
      refine h2.congr_deriv ?_
      have hsub : γ - 1 = -(1 - γ) := by ring
      rw [hsub]; field_simp [hlog2_pos.ne', hγ0.ne'])
    (fun x hx y hy hxy ↦ by
      norm_num at hx
      have hx_pos : 0 < x := by linarith
      have hlogx_pos : 0 < log2 x := lt_of_lt_of_le zero_lt_one (log2_ge_one_of_two_le hx)
      exact mul_le_mul (inv_anti₀ hx_pos hxy)
        (Real.rpow_le_rpow_of_nonpos hlogx_pos (log2_mono hx_pos hxy) (by linarith))
        (Real.rpow_nonneg (log2_nonneg (by linarith)) _) (by positivity))
    (fun t ht2 ↦ by
      norm_num at ht2
      have ht_pos : 0 < t := by linarith
      have hlt_pos : 0 < log2 t := lt_of_lt_of_le zero_lt_one (log2_ge_one_of_two_le ht2)
      positivity)
    hn
  have hF2 : (Real.log 2 / γ) * log2 ((2 : ℕ) : ℝ) ^ γ = Real.log 2 / γ := by
    norm_num [log2_two_eq_one, Real.one_rpow]
  have hg2 : ((2 : ℕ) : ℝ)⁻¹ * log2 ((2 : ℕ) : ℝ) ^ (-(1 - γ)) = 1 / 2 := by
    norm_num [log2_two_eq_one, Real.one_rpow]
  rw [hF2, hg2] at hsand
  rw [hsum_eq]
  constructor
  · exact mul_le_mul_of_nonneg_left (by linarith [hsand.1]) hα
  · exact mul_le_mul_of_nonneg_left (by linarith [hsand.2]) hα

/-- Sharp Bradley `(1.5)` evaluation for Remark 2.6(ii) under
$\log x = \log_2 x$: along $\beta + \gamma = 1$ ($\gamma \in (0, 1)$), with
$\tau(k) = \alpha (\log_2^{\vee 2} k)^{-\beta}$ and $q(x) = x^2 \exp((\log_2^+ x)^\gamma)$,
Bradley's criterion $q\bigl(n^{1/2}\exp(-\frac{d}{2}\sum_{k=1}^n k^{-1}\tau(k))\bigr) = o(n)$
holds if and only if $(\ln 2)\alpha d > \gamma 2^{-\gamma}$, or $\gamma > 1/2$ and
$(\ln 2)\alpha d = \gamma 2^{-\gamma}$. -/
theorem remark_2_6_threshold_o_n_iff {d α β γ : ℝ} (hd : 0 < d) (hα : 0 < α)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hsum : β + γ = 1) :
    Tendsto (fun n : ℕ ↦ bradleyWeightExp γ (bradleySumArg d (tauExp α β) n) / (n : ℝ))
      atTop (𝓝 0) ↔
      γ * (2 : ℝ) ^ (-γ) < Real.log 2 * α * d ∨
        (1 / 2 < γ ∧ Real.log 2 * α * d = γ * (2 : ℝ) ^ (-γ)) := by
  have hβ_eq : β = 1 - γ := by linarith
  subst hβ_eq
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_n_top := tendsto_log2_natCast_atTop
  let clo : ℝ := α * (1 - Real.log 2 / γ)
  let chi : ℝ := α * (3 / 2 - Real.log 2 / γ)
  let M : ℝ := max |clo| |chi|
  have hM_nn : 0 ≤ M := le_trans (abs_nonneg _) (le_max_left _ _)
  let uFn : ℕ → ℝ := fun n ↦
    (d / Real.log 2) * (∑ k ∈ Finset.Icc 1 n, (k : ℝ)⁻¹ * tauExp α (1 - γ) k) / log2 (n : ℝ)
  have hu_tendsto : Tendsto uFn atTop (𝓝 0) := by
    have hrpow_z : Tendsto (fun n : ℕ ↦ (α * d / γ) * log2 (n : ℝ) ^ (γ - 1)) atTop (𝓝 0) := by
      have h := (tendsto_log2_rpow_neg_nhds_zero (by linarith : 0 < 1 - γ)).const_mul (α * d / γ)
      rw [mul_zero] at h
      refine h.congr fun n ↦ ?_
      congr 2; ring
    have herr_z : Tendsto (fun n : ℕ ↦ (d * M / Real.log 2) / log2 (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hlog_n_top
    have hhi : Tendsto (fun n : ℕ ↦
        (α * d / γ) * log2 (n : ℝ) ^ (γ - 1) + (d * M / Real.log 2) / log2 (n : ℝ))
        atTop (𝓝 0) := by simpa using hrpow_z.add herr_z
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
    · filter_upwards [eventually_ge_atTop 2] with n hn2
      have hlog_pos : 0 < log2 (n : ℝ) := lt_of_lt_of_le zero_lt_one
        (log2_ge_one_of_two_le (by exact_mod_cast hn2))
      have hsum_nn : 0 ≤ ∑ k ∈ Finset.Icc 1 n, (k : ℝ)⁻¹ * tauExp α (1 - γ) k :=
        Finset.sum_nonneg fun k _ ↦ by
          have := log2Vee2_ge_one (k : ℝ)
          rw [tauExp_def]; positivity
      dsimp only [uFn]; positivity
    · filter_upwards [eventually_ge_atTop 2] with n hn2
      have hlog_pos : 0 < log2 (n : ℝ) := lt_of_lt_of_le zero_lt_one
        (log2_ge_one_of_two_le (by exact_mod_cast hn2))
      have hsb := (sum_tauExp_bounds hα.le hγ0 hγ1 hn2).2
      have hpow_eq : log2 (n : ℝ) ^ γ / log2 (n : ℝ) = log2 (n : ℝ) ^ (γ - 1) := by
        rw [← Real.rpow_sub_one hlog_pos.ne']
      have hchi_le : chi ≤ M := (le_abs_self chi).trans (le_max_right _ _)
      dsimp only [uFn]
      calc
        (d / Real.log 2) * (∑ k ∈ Finset.Icc 1 n, (k : ℝ)⁻¹ * tauExp α (1 - γ) k) / log2 (n : ℝ)
            ≤ (d / Real.log 2) * (chi + (Real.log 2 * α / γ) * log2 (n : ℝ) ^ γ) /
                log2 (n : ℝ) := by
              have hle : ∑ k ∈ Finset.Icc 1 n, (k : ℝ)⁻¹ * tauExp α (1 - γ) k ≤
                  chi + (Real.log 2 * α / γ) * log2 (n : ℝ) ^ γ := by
                refine hsb.trans_eq ?_; dsimp only [chi]; ring
              gcongr
        _ = (α * d / γ) * (log2 (n : ℝ) ^ γ / log2 (n : ℝ)) +
              (d * chi / Real.log 2) / log2 (n : ℝ) := by
              field_simp [hlog2_pos.ne', hγ0.ne']; ring
        _ ≤ (α * d / γ) * log2 (n : ℝ) ^ (γ - 1) +
              (d * M / Real.log 2) / log2 (n : ℝ) := by
              rw [hpow_eq]; gcongr
  have hu_ratio : ∀ᶠ n : ℕ in atTop,
      (α * d / (2 * γ)) * log2 (n : ℝ) ^ (γ - 1) ≤ uFn n ∧
        uFn n ≤ (2 * α * d / γ) * log2 (n : ℝ) ^ (γ - 1) := by
    have hinv_z : Tendsto (fun n : ℕ ↦ (d * M / Real.log 2) * log2 (n : ℝ) ^ (-γ)) atTop (𝓝 0) :=
      by
      have h := (tendsto_log2_rpow_neg_nhds_zero hγ0).const_mul (d * M / Real.log 2)
      simpa using h
    filter_upwards [(tendsto_atTop.mp hlog_n_top) 2,
      (tendsto_order.mp hinv_z).2 (α * d / (2 * γ)) (by positivity),
      eventually_ge_atTop 2] with n hlog2 herr hn2
    have hlog_pos : 0 < log2 (n : ℝ) := by linarith
    have hsb := sum_tauExp_bounds hα.le hγ0 hγ1 hn2
    have hpow1 : log2 (n : ℝ) ^ γ / log2 (n : ℝ) = log2 (n : ℝ) ^ (γ - 1) := by
      rw [← Real.rpow_sub_one hlog_pos.ne']
    have hpow2 : (log2 (n : ℝ))⁻¹ = log2 (n : ℝ) ^ (-γ) * log2 (n : ℝ) ^ (γ - 1) := by
      rw [← Real.rpow_add hlog_pos, show -γ + (γ - 1) = -1 by ring, Real.rpow_neg_one]
    have hclo_ge : -M ≤ clo := by
      have := neg_abs_le clo
      linarith [le_max_left |clo| |chi|]
    have hchi_le : chi ≤ M := (le_abs_self chi).trans (le_max_right _ _)
    have h1 : (d * M / Real.log 2) * (log2 (n : ℝ))⁻¹ ≤
        (α * d / (2 * γ)) * log2 (n : ℝ) ^ (γ - 1) := by
      rw [hpow2, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right herr.le (Real.rpow_nonneg hlog_pos.le _)
    constructor
    · have hlo : clo + (Real.log 2 * α / γ) * log2 (n : ℝ) ^ γ ≤
          ∑ k ∈ Finset.Icc 1 n, (k : ℝ)⁻¹ * tauExp α (1 - γ) k := by
        have heq : clo + (Real.log 2 * α / γ) * log2 (n : ℝ) ^ γ =
            α * (1 - Real.log 2 / γ + (Real.log 2 / γ) * log2 (n : ℝ) ^ γ) := by
          dsimp only [clo]; ring
        rw [heq]; exact hsb.1
      calc
        (α * d / (2 * γ)) * log2 (n : ℝ) ^ (γ - 1)
            = (α * d / γ) * log2 (n : ℝ) ^ (γ - 1) -
                (α * d / (2 * γ)) * log2 (n : ℝ) ^ (γ - 1) := by ring
        _ ≤ (α * d / γ) * (log2 (n : ℝ) ^ γ / log2 (n : ℝ)) -
                (d * M / Real.log 2) * (log2 (n : ℝ))⁻¹ := by rw [hpow1]; linarith
        _ = (d / Real.log 2) * (-M + (Real.log 2 * α / γ) * log2 (n : ℝ) ^ γ) /
              log2 (n : ℝ) := by field_simp [hlog2_pos.ne', hγ0.ne']; ring
        _ ≤ (d / Real.log 2) * (clo + (Real.log 2 * α / γ) * log2 (n : ℝ) ^ γ) /
              log2 (n : ℝ) := by gcongr
        _ ≤ uFn n := by dsimp only [uFn]; gcongr
    · have hhi : ∑ k ∈ Finset.Icc 1 n, (k : ℝ)⁻¹ * tauExp α (1 - γ) k ≤
          chi + (Real.log 2 * α / γ) * log2 (n : ℝ) ^ γ := by
        refine hsb.2.trans_eq ?_; dsimp only [chi]; ring
      calc
        uFn n ≤ (d / Real.log 2) * (chi + (Real.log 2 * α / γ) * log2 (n : ℝ) ^ γ) /
              log2 (n : ℝ) := by dsimp only [uFn]; gcongr
        _ ≤ (d / Real.log 2) * (M + (Real.log 2 * α / γ) * log2 (n : ℝ) ^ γ) /
              log2 (n : ℝ) := by gcongr
        _ = (α * d / γ) * (log2 (n : ℝ) ^ γ / log2 (n : ℝ)) +
              (d * M / Real.log 2) * (log2 (n : ℝ))⁻¹ := by
              field_simp [hlog2_pos.ne', hγ0.ne']; ring
        _ ≤ (α * d / γ) * log2 (n : ℝ) ^ (γ - 1) +
              (α * d / (2 * γ)) * log2 (n : ℝ) ^ (γ - 1) := by rw [hpow1]; linarith
        _ = ((3 / 2 : ℝ) * (α * d / γ)) * log2 (n : ℝ) ^ (γ - 1) := by
              field_simp [hγ0.ne']; ring
        _ ≤ (2 * (α * d / γ)) * log2 (n : ℝ) ^ (γ - 1) := by gcongr; norm_num
        _ = (2 * α * d / γ) * log2 (n : ℝ) ^ (γ - 1) := by ring
  have hsand_exp : ∀ᶠ n : ℕ in atTop,
      Real.exp (-d * chi - (Real.log 2 * α * d / γ) * log2 (n : ℝ) ^ γ +
          (2 : ℝ) ^ (-γ) * log2 (n : ℝ) ^ γ * (1 - uFn n) ^ γ) ≤
        bradleyWeightExp γ (bradleySumArg d (tauExp α (1 - γ)) n) / (n : ℝ) ∧
      bradleyWeightExp γ (bradleySumArg d (tauExp α (1 - γ)) n) / (n : ℝ) ≤
        Real.exp (-d * clo - (Real.log 2 * α * d / γ) * log2 (n : ℝ) ^ γ +
          (2 : ℝ) ^ (-γ) * log2 (n : ℝ) ^ γ * (1 - uFn n) ^ γ) := by
    filter_upwards [(tendsto_atTop.mp hlog_n_top) 4,
      (tendsto_order.mp hu_tendsto).2 (1 / 2) (by norm_num),
      eventually_ge_atTop 2] with n hlog4 hu_lt hn2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlog_pos : 0 < log2 (n : ℝ) := by linarith
    have hsb := sum_tauExp_bounds hα.le hγ0 hγ1 hn2
    set S := ∑ k ∈ Finset.Icc 1 n, (k : ℝ)⁻¹ * tauExp α (1 - γ) k
    set x_n := bradleySumArg d (tauExp α (1 - γ)) n
    have hx_pos : 0 < x_n := by dsimp only [x_n]; rw [bradleySumArg_def]; positivity
    have hlog_xn : log2 x_n = (1 / 2 : ℝ) * log2 (n : ℝ) * (1 - uFn n) := by
      dsimp only [x_n, uFn]; rw [bradleySumArg_def]
      rw [log2_mul_pos (by positivity) (Real.exp_pos _), log2_rpow_pos hn_pos, log2_exp_eq]
      field_simp [hlog2_pos.ne', hlog_pos.ne']; ring
    have hu_nn : 0 ≤ uFn n := by
      have hS_nn : 0 ≤ S := Finset.sum_nonneg fun k _ ↦ by
        have := log2Vee2_ge_one (k : ℝ); rw [tauExp_def]; positivity
      dsimp only [uFn]; positivity
    have hlog_ge1 : 1 ≤ log2 x_n := by rw [hlog_xn]; nlinarith
    have hlogPos_eq : log2Pos x_n = log2 x_n := log2Pos_eq_of_one_le_log2 hx_pos hlog_ge1
    have h12_eq : ((1 / 2 : ℝ)) ^ γ = (2 : ℝ) ^ (-γ) := by
      rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num)]
    have hrpow_eq : log2Pos x_n ^ γ = (2 : ℝ) ^ (-γ) * log2 (n : ℝ) ^ γ * (1 - uFn n) ^ γ := by
      rw [hlogPos_eq, hlog_xn, Real.mul_rpow (by positivity) (by linarith),
        Real.mul_rpow (by norm_num) hlog_pos.le, h12_eq]
    have hx_sq : x_n ^ 2 / (n : ℝ) = Real.exp (-d * S) := by
      dsimp only [x_n]; rw [bradleySumArg_def]
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le,
        ← Real.exp_nat_mul]
      push_cast
      rw [show (1 / 2 : ℝ) * 2 = 1 by norm_num, Real.rpow_one,
        mul_div_cancel_left₀ _ hn_pos.ne']
      congr 1; ring
    have hq_eq : bradleyWeightExp γ x_n / (n : ℝ) =
        Real.exp (-d * S + (2 : ℝ) ^ (-γ) * log2 (n : ℝ) ^ γ * (1 - uFn n) ^ γ) := by
      rw [bradleyWeightExp_def, mul_div_right_comm, hx_sq, ← Real.exp_add, hrpow_eq]
    rw [hq_eq]
    have hS_lo : clo + (Real.log 2 * α / γ) * log2 (n : ℝ) ^ γ ≤ S := by
      have heq : clo + (Real.log 2 * α / γ) * log2 (n : ℝ) ^ γ =
          α * (1 - Real.log 2 / γ + (Real.log 2 / γ) * log2 (n : ℝ) ^ γ) := by
        dsimp only [clo]; ring
      rw [heq]; exact hsb.1
    have hS_hi : S ≤ chi + (Real.log 2 * α / γ) * log2 (n : ℝ) ^ γ := by
      refine hsb.2.trans_eq ?_; dsimp only [chi]; ring
    constructor
    · rw [Real.exp_le_exp]
      have hmul : d * S ≤ d * chi + (Real.log 2 * α * d / γ) * log2 (n : ℝ) ^ γ := by
        calc
          d * S ≤ d * (chi + (Real.log 2 * α / γ) * log2 (n : ℝ) ^ γ) := by gcongr
          _ = d * chi + (Real.log 2 * α * d / γ) * log2 (n : ℝ) ^ γ := by ring
      linarith
    · rw [Real.exp_le_exp]
      have hmul : d * clo + (Real.log 2 * α * d / γ) * log2 (n : ℝ) ^ γ ≤ d * S := by
        calc
          d * clo + (Real.log 2 * α * d / γ) * log2 (n : ℝ) ^ γ
              = d * (clo + (Real.log 2 * α / γ) * log2 (n : ℝ) ^ γ) := by ring
          _ ≤ d * S := by gcongr
      linarith
  constructor
  · intro hzero
    by_contra hnot
    rw [not_or, not_lt] at hnot
    rcases hnot with ⟨hle, hnot_right⟩
    rcases lt_or_eq_of_le hle with hlt | heq
    · have hgap_pos : 0 < (2 : ℝ) ^ (-γ) - Real.log 2 * α * d / γ := by
        rw [sub_pos, div_lt_iff₀ hγ0]; linarith
      let δ₀ : ℝ := ((2 : ℝ) ^ (-γ) - Real.log 2 * α * d / γ) / 2
      have hδ₀_pos : 0 < δ₀ := by positivity
      have hlim_pow : Tendsto (fun n : ℕ ↦ (1 - uFn n) ^ γ) atTop (𝓝 1) := by
        have h1 : Tendsto (fun n : ℕ ↦ 1 - uFn n) atTop (𝓝 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hu_tendsto
        have h := (Real.continuousAt_rpow_const (1 : ℝ) γ (Or.inl one_ne_zero)).tendsto.comp h1
        simpa [Real.one_rpow, Function.comp_def] using h
      have hcoef : ∀ᶠ n : ℕ in atTop,
          (2 : ℝ) ^ (-γ) - δ₀ ≤ (2 : ℝ) ^ (-γ) * (1 - uFn n) ^ γ := by
        have hev := (tendsto_order.mp hlim_pow).1 (1 - δ₀ / (2 : ℝ) ^ (-γ))
          (by rw [sub_lt_self_iff]; positivity)
        filter_upwards [hev] with n hn
        calc
          (2 : ℝ) ^ (-γ) - δ₀ = (2 : ℝ) ^ (-γ) * (1 - δ₀ / (2 : ℝ) ^ (-γ)) := by
            field_simp
          _ ≤ (2 : ℝ) ^ (-γ) * (1 - uFn n) ^ γ := by gcongr
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hsand_exp.and (hcoef.and
        (((tendsto_atTop.mp ((tendsto_rpow_atTop hγ0).comp hlog_n_top) ((d * chi + 1) / δ₀))).and
          ((tendsto_atTop.mp hlog_n_top) 1))))
      obtain ⟨N', hN'⟩ := eventually_atTop.mp ((tendsto_order.mp hzero).2 (1 / 2) (by norm_num))
      have hbad := hN' (max N N') (le_max_right _ _)
      have hgood := hN (max N N') (le_max_left _ _)
      dsimp only [Function.comp_apply] at hgood
      have hlog_ge1 : (1 : ℝ) ≤ log2 ((max N N' : ℕ) : ℝ) := hgood.2.2.2
      have hnn : 0 ≤ log2 ((max N N' : ℕ) : ℝ) ^ γ := Real.rpow_nonneg (by linarith) _
      have hexp_max : 1 ≤ -d * chi - (Real.log 2 * α * d / γ) * log2 ((max N N' : ℕ) : ℝ) ^ γ +
          (2 : ℝ) ^ (-γ) * log2 ((max N N' : ℕ) : ℝ) ^ γ * (1 - uFn (max N N')) ^ γ := by
        have h1 : (2 : ℝ) ^ (-γ) * log2 ((max N N' : ℕ) : ℝ) ^ γ * (1 - uFn (max N N')) ^ γ ≥
            ((2 : ℝ) ^ (-γ) - δ₀) * log2 ((max N N' : ℕ) : ℝ) ^ γ := by
          calc
            ((2 : ℝ) ^ (-γ) - δ₀) * log2 ((max N N' : ℕ) : ℝ) ^ γ
                ≤ ((2 : ℝ) ^ (-γ) * (1 - uFn (max N N')) ^ γ) *
                    log2 ((max N N' : ℕ) : ℝ) ^ γ := by gcongr; exact hgood.2.1
            _ = (2 : ℝ) ^ (-γ) * log2 ((max N N' : ℕ) : ℝ) ^ γ *
                  (1 - uFn (max N N')) ^ γ := by ring
        have h2 : δ₀ * log2 ((max N N' : ℕ) : ℝ) ^ γ ≥ d * chi + 1 := by
          have := (div_le_iff₀ hδ₀_pos).mp hgood.2.2.1; linarith
        have h3 : ((2 : ℝ) ^ (-γ) - δ₀ - Real.log 2 * α * d / γ) *
            log2 ((max N N' : ℕ) : ℝ) ^ γ = δ₀ * log2 ((max N N' : ℕ) : ℝ) ^ γ := by
          have hgap : (2 : ℝ) ^ (-γ) - δ₀ - Real.log 2 * α * d / γ = δ₀ := by
            dsimp only [δ₀]; ring
          rw [hgap]
        linarith
      have hge1' : 1 ≤ bradleyWeightExp γ (bradleySumArg d (tauExp α (1 - γ)) (max N N')) /
          ((max N N' : ℕ) : ℝ) := by
        calc
          (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
          _ ≤ Real.exp (-d * chi - (Real.log 2 * α * d / γ) * log2 ((max N N' : ℕ) : ℝ) ^ γ +
                (2 : ℝ) ^ (-γ) * log2 ((max N N' : ℕ) : ℝ) ^ γ *
                  (1 - uFn (max N N')) ^ γ) := Real.exp_le_exp.mpr (by linarith)
          _ ≤ bradleyWeightExp γ (bradleySumArg d (tauExp α (1 - γ)) (max N N')) /
                ((max N N' : ℕ) : ℝ) := hgood.1.1
      linarith
    · have hγ_le : γ ≤ 1 / 2 := by
        by_contra hgt; push Not at hgt; exact hnot_right ⟨hgt, heq⟩
      let C₀ : ℝ := -d * chi - (2 : ℝ) ^ (-γ) * (2 * α * d / γ)
      have hev_bot : ∀ᶠ n : ℕ in atTop,
          Real.exp C₀ ≤ bradleyWeightExp γ (bradleySumArg d (tauExp α (1 - γ)) n) / (n : ℝ) := by
        filter_upwards [hsand_exp, hu_ratio, (tendsto_atTop.mp hlog_n_top) 2,
          (tendsto_order.mp hu_tendsto).2 (1 / 2) (by norm_num)] with n hn hur hlog2 hu_lt
        have hlog_pos : 0 < log2 (n : ℝ) := by linarith
        have h1mu_pos : 0 < 1 - uFn n := by linarith
        have h1mu_le1 : 1 - uFn n ≤ 1 := by
          have hS_nn : 0 ≤ ∑ k ∈ Finset.Icc 1 n, (k : ℝ)⁻¹ * tauExp α (1 - γ) k :=
            Finset.sum_nonneg fun k _ ↦ by
              have := log2Vee2_ge_one (k : ℝ); rw [tauExp_def]; positivity
          have hu_nn : 0 ≤ uFn n := by dsimp only [uFn]; positivity
          linarith
        have hpow_ge : 1 - uFn n ≤ (1 - uFn n) ^ γ := by
          calc
            1 - uFn n = (1 - uFn n) ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ (1 - uFn n) ^ γ :=
              Real.rpow_le_rpow_of_exponent_ge h1mu_pos h1mu_le1 hγ1.le
        have hlead : -(Real.log 2 * α * d / γ) + (2 : ℝ) ^ (-γ) = 0 := by
          rw [heq]; field_simp [hγ0.ne']; ring
        have hsub_le1 : log2 (n : ℝ) ^ (2 * γ - 1) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
        have hprod_eq : log2 (n : ℝ) ^ γ * log2 (n : ℝ) ^ (γ - 1) =
            log2 (n : ℝ) ^ (2 * γ - 1) := by
          rw [← Real.rpow_add hlog_pos]; congr 1; ring
        have hu_prod : log2 (n : ℝ) ^ γ * uFn n ≤ 2 * α * d / γ := by
          calc
            log2 (n : ℝ) ^ γ * uFn n
                ≤ log2 (n : ℝ) ^ γ * ((2 * α * d / γ) * log2 (n : ℝ) ^ (γ - 1)) := by
                  gcongr; exact hur.2
            _ = (2 * α * d / γ) * log2 (n : ℝ) ^ (2 * γ - 1) := by
                  rw [← hprod_eq]; ring
            _ ≤ (2 * α * d / γ) * 1 := by gcongr
            _ = 2 * α * d / γ := by ring
        have hexp_ge : C₀ ≤ -d * chi - (Real.log 2 * α * d / γ) * log2 (n : ℝ) ^ γ +
            (2 : ℝ) ^ (-γ) * log2 (n : ℝ) ^ γ * (1 - uFn n) ^ γ := by
          have hstep : (2 : ℝ) ^ (-γ) * log2 (n : ℝ) ^ γ * (1 - uFn n) ≤
              (2 : ℝ) ^ (-γ) * log2 (n : ℝ) ^ γ * (1 - uFn n) ^ γ := by gcongr
          have hcancel : -(Real.log 2 * α * d / γ) * log2 (n : ℝ) ^ γ +
              (2 : ℝ) ^ (-γ) * log2 (n : ℝ) ^ γ = 0 := by
            calc
              -(Real.log 2 * α * d / γ) * log2 (n : ℝ) ^ γ + (2 : ℝ) ^ (-γ) * log2 (n : ℝ) ^ γ
                  = (-(Real.log 2 * α * d / γ) + (2 : ℝ) ^ (-γ)) * log2 (n : ℝ) ^ γ := by ring
              _ = 0 := by rw [hlead, zero_mul]
          dsimp only [C₀]
          nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (-γ) by positivity]
        exact (Real.exp_le_exp.mpr hexp_ge).trans hn.1
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hev_bot.and
        ((tendsto_order.mp hzero).2 (Real.exp C₀ / 2) (by positivity)))
      have hbad := hN N le_rfl
      linarith [Real.exp_pos C₀]
  · intro hcrit
    have hexp_bot : Tendsto (fun n : ℕ ↦
        -d * clo - (Real.log 2 * α * d / γ) * log2 (n : ℝ) ^ γ +
          (2 : ℝ) ^ (-γ) * log2 (n : ℝ) ^ γ * (1 - uFn n) ^ γ) atTop atBot := by
      rcases hcrit with hstrict | ⟨hγ_half, heq⟩
      · have hgap : 0 < Real.log 2 * α * d / γ - (2 : ℝ) ^ (-γ) := by
          rw [sub_pos, lt_div_iff₀ hγ0]; linarith
        have hdom : Tendsto (fun n : ℕ ↦
            -d * clo - (Real.log 2 * α * d / γ - (2 : ℝ) ^ (-γ)) * log2 (n : ℝ) ^ γ)
            atTop atBot := by
          have h1 := tendsto_neg_atTop_atBot.comp
            (((tendsto_rpow_atTop hγ0).comp hlog_n_top).const_mul_atTop hgap)
          refine ((tendsto_const_nhds (x := -d * clo)).add_atBot h1).congr fun n ↦ ?_
          dsimp only [Function.comp_apply]; ring
        refine tendsto_atBot_mono' atTop ?_ hdom
        filter_upwards [(tendsto_atTop.mp hlog_n_top) 2,
          (tendsto_order.mp hu_tendsto).2 (1 / 2) (by norm_num),
          eventually_ge_atTop 2] with n hlog2 hu_lt hn2
        have hlog_pos : 0 < log2 (n : ℝ) := by linarith
        have hu_nn : 0 ≤ uFn n := by
          have hS_nn : 0 ≤ ∑ k ∈ Finset.Icc 1 n, (k : ℝ)⁻¹ * tauExp α (1 - γ) k :=
            Finset.sum_nonneg fun k _ ↦ by
              have := log2Vee2_ge_one (k : ℝ); rw [tauExp_def]; positivity
          dsimp only [uFn]; positivity
        have h1mu_le1 : (1 - uFn n) ^ γ ≤ 1 :=
          Real.rpow_le_one (by linarith) (by linarith) hγ0.le
        have hpow_nn : 0 ≤ (2 : ℝ) ^ (-γ) * log2 (n : ℝ) ^ γ := by positivity
        calc
          -d * clo - (Real.log 2 * α * d / γ) * log2 (n : ℝ) ^ γ +
              (2 : ℝ) ^ (-γ) * log2 (n : ℝ) ^ γ * (1 - uFn n) ^ γ
              ≤ -d * clo - (Real.log 2 * α * d / γ) * log2 (n : ℝ) ^ γ +
                  (2 : ℝ) ^ (-γ) * log2 (n : ℝ) ^ γ * 1 := by gcongr
          _ = -d * clo - (Real.log 2 * α * d / γ - (2 : ℝ) ^ (-γ)) * log2 (n : ℝ) ^ γ := by ring
      · have hc_pos : 0 < (2 : ℝ) ^ (-γ) * γ * (α * d / (2 * γ)) := by positivity
        have h2γ_pos : 0 < 2 * γ - 1 := by linarith
        have hdom : Tendsto (fun n : ℕ ↦
            -d * clo - ((2 : ℝ) ^ (-γ) * γ * (α * d / (2 * γ))) * log2 (n : ℝ) ^ (2 * γ - 1))
            atTop atBot := by
          have h1 := tendsto_neg_atTop_atBot.comp
            (((tendsto_rpow_atTop h2γ_pos).comp hlog_n_top).const_mul_atTop hc_pos)
          refine ((tendsto_const_nhds (x := -d * clo)).add_atBot h1).congr fun n ↦ ?_
          dsimp only [Function.comp_apply]; ring
        refine tendsto_atBot_mono' atTop ?_ hdom
        filter_upwards [(tendsto_atTop.mp hlog_n_top) 2,
          (tendsto_order.mp hu_tendsto).2 (1 / 2) (by norm_num),
          hu_ratio] with n hlog2 hu_lt hur
        have hlog_pos : 0 < log2 (n : ℝ) := by linarith
        have hu_nn : 0 ≤ uFn n := (by positivity : 0 ≤ (α * d / (2 * γ)) *
          log2 (n : ℝ) ^ (γ - 1)).trans hur.1
        have hbern : (1 - uFn n) ^ γ ≤ 1 - γ * uFn n := by
          have hgm := Real.geom_mean_le_arith_mean2_weighted hγ0.le (by linarith)
            (by linarith : 0 ≤ 1 - uFn n) zero_le_one (by ring : γ + (1 - γ) = 1)
          simpa [Real.one_rpow] using hgm.trans_eq (by ring)
        have hlead : -(Real.log 2 * α * d / γ) + (2 : ℝ) ^ (-γ) = 0 := by
          rw [heq]; field_simp [hγ0.ne']; ring
        have hsub_pow : log2 (n : ℝ) ^ γ * log2 (n : ℝ) ^ (γ - 1) =
            log2 (n : ℝ) ^ (2 * γ - 1) := by
          rw [← Real.rpow_add hlog_pos]; congr 1; ring
        have hpow_nn : 0 ≤ (2 : ℝ) ^ (-γ) * log2 (n : ℝ) ^ γ := by positivity
        calc
          -d * clo - (Real.log 2 * α * d / γ) * log2 (n : ℝ) ^ γ +
              (2 : ℝ) ^ (-γ) * log2 (n : ℝ) ^ γ * (1 - uFn n) ^ γ
              ≤ -d * clo - (Real.log 2 * α * d / γ) * log2 (n : ℝ) ^ γ +
                  (2 : ℝ) ^ (-γ) * log2 (n : ℝ) ^ γ * (1 - γ * uFn n) := by gcongr
          _ = -d * clo + (-(Real.log 2 * α * d / γ) + (2 : ℝ) ^ (-γ)) * log2 (n : ℝ) ^ γ -
                ((2 : ℝ) ^ (-γ) * γ) * (log2 (n : ℝ) ^ γ * uFn n) := by ring
          _ ≤ -d * clo + 0 -
                ((2 : ℝ) ^ (-γ) * γ) *
                  (log2 (n : ℝ) ^ γ * ((α * d / (2 * γ)) * log2 (n : ℝ) ^ (γ - 1))) := by
                rw [hlead, zero_mul]; gcongr; exact hur.1
          _ = -d * clo - ((2 : ℝ) ^ (-γ) * γ * (α * d / (2 * γ))) *
                log2 (n : ℝ) ^ (2 * γ - 1) := by rw [← hsub_pow]; ring
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (Real.tendsto_exp_atBot.comp hexp_bot) ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn1
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      rw [bradleyWeightExp_def]; positivity
    · filter_upwards [hsand_exp] with n hn
      exact hn.2

/-- Erratum disproof for Remark 2.6(ii) (`n4.tex:587`): under $\log = \log_2$, $\ln 2 < 1$
reverses $q\bigl(n^{1/2}\exp(-\frac{d}{2}\sum_{k=1}^n k^{-1}\tau(k))\bigr) \le
q\bigl(n^{1/2}\exp(-\frac{\alpha d}{2(1-\beta)}(\log_2 n)^{1-\beta})\bigr)$ strictly for all
sufficiently large $n$. -/
theorem erratum_remark_2_6_ineq_false {d α β γ : ℝ} (hd : 0 < d) (hα : 0 < α)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hsum : β + γ = 1) :
    ∀ᶠ n : ℕ in atTop,
      bradleyWeightExp γ ((n : ℝ) ^ (1 / 2 : ℝ) *
          Real.exp (-α * d / (2 * γ) * log2 (n : ℝ) ^ γ)) <
        bradleyWeightExp γ (bradleySumArg d (tauExp α β) n) := by
  have hβ_eq : β = 1 - γ := by linarith
  subst hβ_eq
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le : Real.log 2 ≤ 3 / 4 := log_two_le_34
  have hlog_n_top := tendsto_log2_natCast_atTop
  have h1ml : 0 < 1 - Real.log 2 := by linarith
  have hgap_pos : 0 < (1 - Real.log 2) * α * d / (2 * γ) := by positivity
  let chi : ℝ := α * (3 / 2 - Real.log 2 / γ)
  have hdiff_top : Tendsto (fun n : ℕ ↦
      -(d / 2) * chi + ((1 - Real.log 2) * α * d / (2 * γ)) * log2 (n : ℝ) ^ γ)
      atTop atTop :=
    tendsto_const_nhds.add_atTop
      (((tendsto_rpow_atTop hγ0).comp hlog_n_top).const_mul_atTop hgap_pos)
  have hu_rhs_z : Tendsto (fun n : ℕ ↦
      (α * d / (γ * Real.log 2)) * log2 (n : ℝ) ^ (γ - 1)) atTop (𝓝 0) := by
    have h := (tendsto_log2_rpow_neg_nhds_zero (by linarith : 0 < 1 - γ)).const_mul
      (α * d / (γ * Real.log 2))
    rw [mul_zero] at h
    refine h.congr fun n ↦ ?_
    congr 2; ring
  filter_upwards [(tendsto_atTop.mp hlog_n_top) 4, (tendsto_atTop.mp hdiff_top) 1,
    (tendsto_order.mp hu_rhs_z).2 (1 / 2) (by norm_num), eventually_ge_atTop 4] with
    n hlog4 hdiff1 hu_lt hn4
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < log2 (n : ℝ) := by linarith
  have hsb := (sum_tauExp_bounds hα.le hγ0 hγ1 (by omega : 2 ≤ n)).2
  set S := ∑ k ∈ Finset.Icc 1 n, (k : ℝ)⁻¹ * tauExp α (1 - γ) k
  set r : ℝ := (n : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-α * d / (2 * γ) * log2 (n : ℝ) ^ γ)
  set l : ℝ := bradleySumArg d (tauExp α (1 - γ)) n
  have hr_pos : 0 < r := by dsimp only [r]; positivity
  have hS_hi : S ≤ chi + (Real.log 2 * α / γ) * log2 (n : ℝ) ^ γ := by
    refine hsb.trans_eq ?_; dsimp only [chi]; ring
  have hexp_lt : -α * d / (2 * γ) * log2 (n : ℝ) ^ γ < -(d / 2) * S := by
    have h1 : -(d / 2) * S ≥ -(d / 2) * (chi + (Real.log 2 * α / γ) * log2 (n : ℝ) ^ γ) := by
      nlinarith
    have h2 : -(d / 2) * (chi + (Real.log 2 * α / γ) * log2 (n : ℝ) ^ γ) -
          (-α * d / (2 * γ) * log2 (n : ℝ) ^ γ) =
        -(d / 2) * chi + ((1 - Real.log 2) * α * d / (2 * γ)) * log2 (n : ℝ) ^ γ := by
      field_simp [hγ0.ne']; ring
    linarith
  have hlt_arg : r < l := by
    dsimp only [r, l]; rw [bradleySumArg_def]
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hexp_lt) (by positivity)
  have hl_pos : 0 < l := lt_trans hr_pos hlt_arg
  have hlogr_ge1 : 1 ≤ log2 r := by
    have hpow_eq : log2 (n : ℝ) ^ γ = log2 (n : ℝ) * log2 (n : ℝ) ^ (γ - 1) := by
      rw [← Real.rpow_one_add' hlog_pos.le (by linarith : (1 : ℝ) + (γ - 1) ≠ 0)]
      congr 1; ring
    have hlog_r : log2 r = (1 / 2 : ℝ) * log2 (n : ℝ) *
        (1 - (α * d / (γ * Real.log 2)) * log2 (n : ℝ) ^ (γ - 1)) := by
      dsimp only [r]
      rw [log2_mul_pos (by positivity) (Real.exp_pos _), log2_rpow_pos hn_pos, log2_exp_eq,
        hpow_eq]
      field_simp [hlog2_pos.ne', hγ0.ne']; ring
    have hu_nn : 0 ≤ (α * d / (γ * Real.log 2)) * log2 (n : ℝ) ^ (γ - 1) := by positivity
    rw [hlog_r]; nlinarith
  have hlogl_gt : log2 r < log2 l := by
    rw [log2_def, log2_def]
    exact Real.logb_lt_logb (by norm_num) hr_pos hlt_arg
  have hlogPos_r : log2Pos r = log2 r := log2Pos_eq_of_one_le_log2 hr_pos hlogr_ge1
  have hlogPos_l : log2Pos l = log2 l :=
    log2Pos_eq_of_one_le_log2 hl_pos (hlogr_ge1.trans hlogl_gt.le)
  have hlogPos_lt : log2Pos r < log2Pos l := by rw [hlogPos_r, hlogPos_l]; exact hlogl_gt
  have hlogPos_r_pos : 0 < log2Pos r := by rw [hlogPos_r]; linarith
  have hrpow_lt : log2Pos r ^ γ < log2Pos l ^ γ :=
    Real.rpow_lt_rpow (log2Pos_nonneg r) hlogPos_lt hγ0
  have hsq_lt : r ^ 2 < l ^ 2 := by nlinarith
  rw [bradleyWeightExp_def, bradleyWeightExp_def]
  exact mul_lt_mul hsq_lt (Real.exp_lt_exp.mpr hrpow_lt).le (Real.exp_pos _) (sq_nonneg l)

/-- Erratum disproof for Remark 2.6(ii) (`n4.tex:588`): omitting $(\ln 2)^{-1}$ inside
$\log_2(\exp(\cdot))$ makes the displayed equality fail strictly (here checked concretely at
$n = 2^{16}$, $\alpha = d = 1$, $\beta = \gamma = 1/2$). -/
theorem erratum_remark_2_6_eq_false :
    let n : ℕ := 2 ^ 16
    let α : ℝ := 1
    let d : ℝ := 1
    let γ : ℝ := 1 / 2
    bradleyWeightExp γ ((n : ℝ) ^ (1 / 2 : ℝ) *
        Real.exp (-α * d / (2 * γ) * log2 (n : ℝ) ^ γ)) <
      (n : ℝ) * Real.exp (-(α * d / γ) * log2 (n : ℝ) ^ γ +
        (2 : ℝ) ^ (-γ) * log2 (n : ℝ) ^ γ *
          (1 - (α * d / γ) * log2 (n : ℝ) ^ (γ - 1)) ^ γ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le : Real.log 2 ≤ 3 / 4 := log_two_le_34
  have hlog_n : log2 (((2 ^ 16 : ℕ) : ℝ)) = 16 := by
    have hpow : (((2 ^ 16 : ℕ) : ℝ)) = (2 : ℝ) ^ (16 : ℕ) := by norm_num
    rw [hpow, log2_two_pow]; norm_num
  have hsqrt_16 : (16 : ℝ) ^ (1 / 2 : ℝ) = 4 := by
    rw [show (16 : ℝ) = 4 ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  have hsqrt_inv : (16 : ℝ) ^ (1 / 2 - 1 : ℝ) = 1 / 4 := by
    rw [show (1 / 2 - 1 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (by norm_num),
      hsqrt_16, one_div]
  have hn_half : (((2 ^ 16 : ℕ) : ℝ)) ^ (1 / 2 : ℝ) = 256 := by
    have hpow : (((2 ^ 16 : ℕ) : ℝ)) = (256 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [hpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  set y : ℝ := (((2 ^ 16 : ℕ) : ℝ)) ^ (1 / 2 : ℝ) *
      Real.exp (-1 * 1 / (2 * (1 / 2)) * log2 (((2 ^ 16 : ℕ) : ℝ)) ^ (1 / 2 : ℝ))
  have hy_eq : y = 256 * Real.exp (-4) := by
    dsimp only [y]; rw [hlog_n, hsqrt_16, hn_half]; norm_num
  have hexp4_lt : Real.exp 4 < 81 := by
    have hexp1 : Real.exp 1 < 3 := by
      have hb := Real.exp_bound (x := (1 : ℝ)) (by norm_num) (n := 4)
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        Nat.factorial, one_pow, abs_one] at hb
      norm_num at hb
      linarith [(abs_sub_le_iff.mp hb).1]
    have hpow := pow_lt_pow_left₀ hexp1 (Real.exp_pos 1).le (by norm_num : 4 ≠ 0)
    rw [← Real.exp_nat_mul] at hpow
    norm_num at hpow; exact hpow
  have hy_pos : 0 < y := by dsimp only [y]; positivity
  have hy_ge2 : (2 : ℝ) ≤ y := by
    rw [hy_eq, Real.exp_neg]
    have h1 : 2 * Real.exp 4 ≤ 256 := by linarith
    rw [← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos 4)]
    exact h1
  have hlogy_ge1 : (1 : ℝ) ≤ log2 y := log2_ge_one_of_two_le hy_ge2
  have hlogy_eq : log2 y = 8 - 4 / Real.log 2 := by
    rw [hy_eq, log2_mul_pos (by norm_num) (Real.exp_pos _), log2_exp_eq]
    have h256 : log2 256 = 8 := by
      rw [show (256 : ℝ) = (2 : ℝ) ^ (8 : ℕ) by norm_num, log2_two_pow]; norm_num
    rw [h256]; ring
  have h4_div : 16 / 3 ≤ 4 / Real.log 2 := by
    rw [div_le_div_iff₀ (by norm_num) hlog2_pos]; linarith
  have hlogPos_lt4 : log2Pos y < 4 := by
    rw [log2Pos_eq_of_one_le_log2 hy_pos hlogy_ge1, hlogy_eq]; linarith
  have hlogPos_nn : 0 ≤ log2Pos y := log2Pos_nonneg y
  have hrpow_lt2 : log2Pos y ^ (1 / 2 : ℝ) < 2 := by
    have h2 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]; norm_num
    conv_rhs => rw [← h2]
    exact Real.rpow_lt_rpow hlogPos_nn hlogPos_lt4 (by norm_num : (0 : ℝ) < 1 / 2)
  have hy_sq : y ^ 2 = (((2 ^ 16 : ℕ) : ℝ)) * Real.exp (-8) := by
    rw [hy_eq, mul_pow, ← Real.exp_nat_mul]; norm_num
  have hrhs_pow : (2 : ℝ) ^ (-(1 / 2 : ℝ)) * 4 * (1 - 1 * 1 / (1 / 2) * (1 / 4 : ℝ)) ^ (1 / 2 : ℝ) =
      2 := by
    have h12 : (1 - 1 * 1 / (1 / 2) * (1 / 4 : ℝ)) = (2 : ℝ) ^ (-1 : ℝ) := by norm_num
    rw [h12, ← Real.rpow_mul (by norm_num)]
    calc
      (2 : ℝ) ^ (-(1 / 2 : ℝ)) * 4 * (2 : ℝ) ^ (-1 * (1 / 2 : ℝ))
          = 4 * ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (-(1 / 2 : ℝ))) := by ring
      _ = 4 * (2 : ℝ) ^ (-(1 / 2 : ℝ) + -(1 / 2 : ℝ)) := by rw [← Real.rpow_add (by norm_num)]
      _ = 2 := by norm_num
  change bradleyWeightExp (1 / 2) y < _
  rw [bradleyWeightExp_def, hy_sq, hlog_n, hsqrt_16, hsqrt_inv, hrhs_pow]
  rw [mul_assoc, ← Real.exp_add]
  refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) (by norm_num)
  linarith

/-- Erratum disproof for the threshold $\alpha > \gamma 2^{-\gamma} / d$ stated at
`n4.tex:590, 599`: for $d = 1$, $\beta = \gamma = 1/2$, $\alpha = \frac{3}{5} 2^{-1/2}$, we have
$\alpha d > \gamma 2^{-\gamma}$ yet Bradley's `(1.5)` sum criterion fails under $\log = \log_2$. -/
theorem erratum_remark_2_6_threshold_false :
    let d : ℝ := 1
    let β : ℝ := 1 / 2
    let γ : ℝ := 1 / 2
    let α : ℝ := 3 / 5 * (2 : ℝ) ^ (-(1 / 2 : ℝ))
    0 < d ∧ 0 < α ∧ 0 < γ ∧ γ < 1 ∧ β + γ = 1 ∧
      γ * (2 : ℝ) ^ (-γ) < α * d ∧
      ¬ Tendsto (fun n : ℕ ↦ bradleyWeightExp γ (bradleySumArg d (tauExp α β) n) / (n : ℝ))
          atTop (𝓝 0) := by
  have hlog2_le : Real.log 2 ≤ 3 / 4 := log_two_le_34
  have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
  refine ⟨by norm_num, by positivity, by norm_num, by norm_num, by norm_num, by nlinarith, ?_⟩
  rw [remark_2_6_threshold_o_n_iff (by norm_num) (by positivity) (by norm_num) (by norm_num)
    (by norm_num)]
  push Not
  constructor
  · nlinarith
  · intro _; nlinarith

end Remark26

section Remark28

private lemma sum_tauIterExp_bounds {α γ : ℝ} (hα : 0 ≤ α) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {n : ℕ} (hn : 4 ≤ n) :
    (∑ k ∈ Finset.Icc (1 : ℕ) 3, (k : ℝ)⁻¹ * tauIterExp α (1 - γ) k) +
        α * (Real.log 2 ^ 2 / γ * (log2 (log2 (n : ℝ)) ^ γ - 1)) ≤
        ∑ k ∈ Finset.Icc 1 n, (k : ℝ)⁻¹ * tauIterExp α (1 - γ) k ∧
      ∑ k ∈ Finset.Icc 1 n, (k : ℝ)⁻¹ * tauIterExp α (1 - γ) k ≤
        (∑ k ∈ Finset.Icc (1 : ℕ) 3, (k : ℝ)⁻¹ * tauIterExp α (1 - γ) k) +
          α * (1 / 8 + Real.log 2 ^ 2 / γ * (log2 (log2 (n : ℝ)) ^ γ - 1)) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2_eq : (2 : ℝ) = log2 (4 : ℝ) := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, log2_two_pow]; norm_num
  have hsplit : Finset.Icc 1 n = Finset.Icc 1 3 ∪ Finset.Icc 4 n := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 3) (Finset.Icc 4 n) :=
    Finset.disjoint_left.mpr fun i h1 h2 ↦ by simp only [Finset.mem_Icc] at h1 h2; omega
  have hsum_eq : ∑ k ∈ Finset.Icc 1 n, (k : ℝ)⁻¹ * tauIterExp α (1 - γ) k =
      (∑ k ∈ Finset.Icc (1 : ℕ) 3, (k : ℝ)⁻¹ * tauIterExp α (1 - γ) k) +
        α * ∑ k ∈ Finset.Icc 4 n,
          (k : ℝ)⁻¹ * (log2 (k : ℝ))⁻¹ * log2 (log2 (k : ℝ)) ^ (-(1 - γ)) := by
    rw [hsplit, Finset.sum_union hdisj, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk4 : 4 ≤ k := (Finset.mem_Icc.mp hk).1
    have hlogk_ge2 : 2 ≤ log2 (k : ℝ) := h2_eq ▸ log2_mono (by norm_num) (by exact_mod_cast hk4)
    have hlogPos : log2Pos (k : ℝ) = log2 (k : ℝ) :=
      log2Pos_eq_of_one_le_log2 (by positivity) (by linarith)
    have hvee1 : log2Vee2 (k : ℝ) = log2 (k : ℝ) := by
      rw [log2Vee2_def, max_eq_left (by exact_mod_cast (by omega : 2 ≤ k))]
    have hvee2 : log2Vee2 (log2Pos (k : ℝ)) = log2 (log2 (k : ℝ)) := by
      rw [hlogPos, log2Vee2_def, max_eq_left hlogk_ge2]
    rw [tauIterExp_def, hvee1, hvee2]; ring
  have hsand := sum_Icc_sandwich_of_antitone (a := 4) (by omega)
    (g := fun t ↦ t⁻¹ * (log2 t)⁻¹ * log2 (log2 t) ^ (-(1 - γ)))
    (F := fun t ↦ (Real.log 2 ^ 2 / γ) * log2 (log2 t) ^ γ)
    (fun t ht4 ↦ by
      norm_num at ht4
      have ht_pos : 0 < t := by linarith
      have hlt_ge2 : 2 ≤ log2 t := h2_eq ▸ log2_mono (by norm_num) ht4
      have hlt_pos : 0 < log2 t := by linarith
      have hll_pos : 0 < log2 (log2 t) := lt_of_lt_of_le zero_lt_one (log2_ge_one_of_two_le hlt_ge2)
      have h1 := (Real.hasDerivAt_log ht_pos.ne').div_const (Real.log 2)
      have h2 := ((Real.hasDerivAt_log hlt_pos.ne').comp t h1).div_const (Real.log 2)
      have h3 :=
        ((Real.hasDerivAt_rpow_const (Or.inl hll_pos.ne') (p := γ)).comp t h2).const_mul
          (Real.log 2 ^ 2 / γ)
      refine h3.congr_deriv ?_
      have hsub : γ - 1 = -(1 - γ) := by ring
      rw [hsub]; field_simp [hlog2_pos.ne', ht_pos.ne', hlt_pos.ne', hγ0.ne'])
    (fun x hx y hy hxy ↦ by
      norm_num at hx
      have hx_pos : 0 < x := by linarith
      have hlogx_ge2 : 2 ≤ log2 x := h2_eq ▸ log2_mono (by norm_num) hx
      have hlogx_pos : 0 < log2 x := by linarith
      have hllx_pos : 0 < log2 (log2 x) :=
        lt_of_lt_of_le zero_lt_one (log2_ge_one_of_two_le hlogx_ge2)
      have hlog_le : log2 x ≤ log2 y := log2_mono hx_pos hxy
      have hll_le : log2 (log2 x) ≤ log2 (log2 y) := log2_mono hlogx_pos hlog_le
      have hxy_pos : 0 < y := hx_pos.trans_le hxy
      have hlogy_pos : 0 < log2 y := hlogx_pos.trans_le hlog_le
      have h12 : y⁻¹ * (log2 y)⁻¹ ≤ x⁻¹ * (log2 x)⁻¹ := by
        rw [← mul_inv, ← mul_inv]
        exact inv_anti₀ (mul_pos hx_pos hlogx_pos)
          (mul_le_mul hxy hlog_le hlogx_pos.le hxy_pos.le)
      exact mul_le_mul h12
        (Real.rpow_le_rpow_of_nonpos hllx_pos hll_le (by linarith))
        (Real.rpow_nonneg (hllx_pos.trans_le hll_le).le _) (by positivity))
    (fun t ht4 ↦ by
      norm_num at ht4
      have ht_pos : 0 < t := by linarith
      have hlt_ge2 : 2 ≤ log2 t := h2_eq ▸ log2_mono (by norm_num) ht4
      have hlt_pos : 0 < log2 t := by linarith
      have hll_pos : 0 < log2 (log2 t) := lt_of_lt_of_le zero_lt_one (log2_ge_one_of_two_le hlt_ge2)
      positivity)
    hn
  have h4 : log2 ((4 : ℕ) : ℝ) = 2 := by
    norm_num; rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, log2_two_pow]; norm_num
  have hF4 : (Real.log 2 ^ 2 / γ) * log2 (log2 ((4 : ℕ) : ℝ)) ^ γ = Real.log 2 ^ 2 / γ := by
    rw [h4, log2_two_eq_one, Real.one_rpow, mul_one]
  have hg4 : ((4 : ℕ) : ℝ)⁻¹ * (log2 ((4 : ℕ) : ℝ))⁻¹ *
      log2 (log2 ((4 : ℕ) : ℝ)) ^ (-(1 - γ)) = 1 / 8 := by
    rw [h4, log2_two_eq_one, Real.one_rpow]; norm_num
  rw [hF4, hg4] at hsand
  have hsub_eq : (Real.log 2 ^ 2 / γ) * log2 (log2 (n : ℝ)) ^ γ - Real.log 2 ^ 2 / γ =
      Real.log 2 ^ 2 / γ * (log2 (log2 (n : ℝ)) ^ γ - 1) := by ring
  rw [hsub_eq] at hsand
  rw [hsum_eq]
  constructor
  · linarith [mul_le_mul_of_nonneg_left hsand.1 hα]
  · linarith [mul_le_mul_of_nonneg_left hsand.2 hα]

/-- Sharp Bradley `(1.5)` evaluation for Remark 2.8(i) under $\log x = \log_2 x$: along
$\beta + \gamma = 1$ ($\gamma \in (0, 1)$), with
$\tau(k) = \alpha (\log_2^{\vee 2} k)^{-1}(\log_2^{\vee 2} \log_2^+ k)^{-\beta}$ and
$q(x) = x^2 \exp((\log_2^+ \log_2^+ x)^\gamma)$, Bradley's criterion
$q\bigl(n^{1/2}\exp(-\frac{d}{2}\sum_{k=1}^n k^{-1}\tau(k))\bigr) = o(n)$ holds if and only if
$\alpha > \gamma / ((\ln 2)^2 d)$. -/
theorem remark_2_8_threshold_o_n_iff {d α β γ : ℝ} (hd : 0 < d) (hα : 0 < α)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hsum : β + γ = 1) :
    Tendsto (fun n : ℕ ↦ bradleyWeightIterExp γ (bradleySumArg d (tauIterExp α β) n) / (n : ℝ))
      atTop (𝓝 0) ↔ γ / (Real.log 2 ^ 2 * d) < α := by
  have hβ_eq : β = 1 - γ := by linarith
  subst hβ_eq
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_n_top := tendsto_log2_natCast_atTop
  have hlog2_n_top : Tendsto (fun n : ℕ ↦ log2 (log2 (n : ℝ))) atTop atTop :=
    (Real.tendsto_log_atTop.comp hlog_n_top).atTop_div_const hlog2_pos
  let c₀ : ℝ := ∑ k ∈ Finset.Icc (1 : ℕ) 3, (k : ℝ)⁻¹ * tauIterExp α (1 - γ) k
  let clo : ℝ := c₀ - α * Real.log 2 ^ 2 / γ
  let chi : ℝ := c₀ + α * (1 / 8 - Real.log 2 ^ 2 / γ)
  have hc₀_nn : 0 ≤ c₀ := Finset.sum_nonneg fun k _ ↦ by
    have := log2Vee2_ge_one (k : ℝ)
    have := log2Vee2_ge_one (log2Pos (k : ℝ))
    rw [tauIterExp_def]; positivity
  have hu_ll : Tendsto (fun n : ℕ ↦ log2 (log2 (n : ℝ)) ^ γ / log2 (n : ℝ)) atTop (𝓝 0) := by
    have hll_div : Tendsto (fun n : ℕ ↦ log2 (log2 (n : ℝ)) / log2 (n : ℝ)) atTop (𝓝 0) :=
      tendsto_log2_div_id_nhds_zero.comp hlog_n_top
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hll_div ?_ ?_
    · filter_upwards [(tendsto_atTop.mp hlog2_n_top) 1, (tendsto_atTop.mp hlog_n_top) 2] with
        n hll1 hlog2
      have hlog_pos : 0 < log2 (n : ℝ) := by linarith
      have hll_pos : 0 < log2 (log2 (n : ℝ)) := by linarith
      positivity
    · filter_upwards [(tendsto_atTop.mp hlog2_n_top) 1, (tendsto_atTop.mp hlog_n_top) 2] with
        n hll1 hlog2
      have hlog_pos : 0 < log2 (n : ℝ) := by linarith
      have hpow_le : log2 (log2 (n : ℝ)) ^ γ ≤ log2 (log2 (n : ℝ)) :=
        (Real.rpow_le_rpow_of_exponent_le hll1 hγ1.le).trans_eq (Real.rpow_one _)
      gcongr
  have hu_z : Tendsto (fun n : ℕ ↦
      (d / Real.log 2) * (∑ k ∈ Finset.Icc 1 n, (k : ℝ)⁻¹ * tauIterExp α (1 - γ) k) /
        log2 (n : ℝ)) atTop (𝓝 0) := by
    have hconst : Tendsto (fun n : ℕ ↦ (d * chi / Real.log 2) / log2 (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hlog_n_top
    have hhi : Tendsto (fun n : ℕ ↦
        (Real.log 2 * α * d / γ) * (log2 (log2 (n : ℝ)) ^ γ / log2 (n : ℝ)) +
          (d * chi / Real.log 2) / log2 (n : ℝ)) atTop (𝓝 0) := by
      simpa using (hu_ll.const_mul (Real.log 2 * α * d / γ)).add hconst
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
    · filter_upwards [eventually_ge_atTop 2] with n hn2
      have hlog_pos : 0 < log2 (n : ℝ) := lt_of_lt_of_le zero_lt_one
        (log2_ge_one_of_two_le (by exact_mod_cast hn2))
      have hS_nn : 0 ≤ ∑ k ∈ Finset.Icc 1 n, (k : ℝ)⁻¹ * tauIterExp α (1 - γ) k :=
        Finset.sum_nonneg fun k _ ↦ by
          have := log2Vee2_ge_one (k : ℝ)
          have := log2Vee2_ge_one (log2Pos (k : ℝ))
          rw [tauIterExp_def]; positivity
      positivity
    · filter_upwards [eventually_ge_atTop 4] with n hn4
      have hlog_pos : 0 < log2 (n : ℝ) := lt_of_lt_of_le zero_lt_one
        (log2_ge_one_of_two_le (by exact_mod_cast (by omega : 2 ≤ n)))
      have hsb := (sum_tauIterExp_bounds hα.le hγ0 hγ1 hn4).2
      have hS_hi : ∑ k ∈ Finset.Icc 1 n, (k : ℝ)⁻¹ * tauIterExp α (1 - γ) k ≤
          chi + (α * Real.log 2 ^ 2 / γ) * log2 (log2 (n : ℝ)) ^ γ := by
        refine hsb.trans_eq ?_; dsimp only [chi, c₀]; ring
      calc
        (d / Real.log 2) * (∑ k ∈ Finset.Icc 1 n, (k : ℝ)⁻¹ * tauIterExp α (1 - γ) k) /
            log2 (n : ℝ)
            ≤ (d / Real.log 2) * (chi + (α * Real.log 2 ^ 2 / γ) * log2 (log2 (n : ℝ)) ^ γ) /
                log2 (n : ℝ) := by gcongr
        _ = (Real.log 2 * α * d / γ) * (log2 (log2 (n : ℝ)) ^ γ / log2 (n : ℝ)) +
              (d * chi / Real.log 2) / log2 (n : ℝ) := by
            field_simp [hlog2_pos.ne', hγ0.ne', hlog_pos.ne']; ring
  have hev_sand : ∀ᶠ n : ℕ in atTop,
      Real.exp (-d * chi - 2 + (1 - Real.log 2 ^ 2 * α * d / γ) * log2 (log2 (n : ℝ)) ^ γ) ≤
        bradleyWeightIterExp γ (bradleySumArg d (tauIterExp α (1 - γ)) n) / (n : ℝ) ∧
      bradleyWeightIterExp γ (bradleySumArg d (tauIterExp α (1 - γ)) n) / (n : ℝ) ≤
        Real.exp (-d * clo + (1 - Real.log 2 ^ 2 * α * d / γ) * log2 (log2 (n : ℝ)) ^ γ) := by
    filter_upwards [(tendsto_atTop.mp hlog_n_top) 16, (tendsto_atTop.mp hlog2_n_top) 4,
      (tendsto_order.mp hu_z).2 (1 / 2) (by norm_num), eventually_ge_atTop 4] with
      n hlog16 hll4 hu_lt hn4
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlog_pos : 0 < log2 (n : ℝ) := by linarith
    have hll_pos : 0 < log2 (log2 (n : ℝ)) := by linarith
    have hsb := sum_tauIterExp_bounds hα.le hγ0 hγ1 hn4
    set S := ∑ k ∈ Finset.Icc 1 n, (k : ℝ)⁻¹ * tauIterExp α (1 - γ) k
    set x_n := bradleySumArg d (tauIterExp α (1 - γ)) n
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun k _ ↦ by
      have := log2Vee2_ge_one (k : ℝ)
      have := log2Vee2_ge_one (log2Pos (k : ℝ))
      rw [tauIterExp_def]; positivity
    have hx_pos : 0 < x_n := by dsimp only [x_n]; rw [bradleySumArg_def]; positivity
    have hlog_xn : log2 x_n = (1 / 2 : ℝ) * log2 (n : ℝ) *
        (1 - (d / Real.log 2) * S / log2 (n : ℝ)) := by
      rw [show x_n = (n : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-(d / 2) * S) by rfl]
      rw [log2_mul_pos (by positivity) (Real.exp_pos _), log2_rpow_pos hn_pos, log2_exp_eq]
      field_simp [hlog2_pos.ne', hlog_pos.ne']; ring
    have hu_nn : 0 ≤ (d / Real.log 2) * S / log2 (n : ℝ) := by positivity
    have hlog_lo : (1 / 4 : ℝ) * log2 (n : ℝ) ≤ log2 x_n := by rw [hlog_xn]; nlinarith
    have hlog_hi : log2 x_n ≤ log2 (n : ℝ) := by rw [hlog_xn]; nlinarith
    have hlogx_ge4 : 4 ≤ log2 x_n := by linarith
    have hlogx_pos : 0 < log2 x_n := by linarith
    have hlogPos1 : log2Pos x_n = log2 x_n := log2Pos_eq_of_one_le_log2 hx_pos (by linarith)
    have hllx_lo : log2 (log2 (n : ℝ)) - 2 ≤ log2 (log2 x_n) := by
      have h1 := log2_mono (by positivity) hlog_lo
      rw [log2_quarter_mul hlog_pos] at h1
      linarith
    have hllx_hi : log2 (log2 x_n) ≤ log2 (log2 (n : ℝ)) := log2_mono hlogx_pos hlog_hi
    have hllx_ge2 : 2 ≤ log2 (log2 x_n) := by linarith
    have hlogPos2 : log2Pos (log2Pos x_n) = log2 (log2 x_n) := by
      rw [hlogPos1]; exact log2Pos_eq_of_one_le_log2 hlogx_pos (by linarith)
    have hL2_ge : log2 (log2 (n : ℝ)) ^ γ - 2 ≤ (log2 (log2 (n : ℝ)) - 2) ^ γ := by
      set L := log2 (log2 (n : ℝ))
      have hL_pos : 0 < L := by linarith
      have hfrac_pos : 0 < 1 - 2 / L := by rw [sub_pos, div_lt_one hL_pos]; linarith
      have hfrac_le1 : 1 - 2 / L ≤ 1 := by linarith [show 0 < 2 / L by positivity]
      have h1 : 1 - 2 / L ≤ (1 - 2 / L) ^ γ := by
        calc
          1 - 2 / L = (1 - 2 / L) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (1 - 2 / L) ^ γ := Real.rpow_le_rpow_of_exponent_ge hfrac_pos hfrac_le1 hγ1.le
      have hmul : L ^ γ * (1 - 2 / L) ≤ L ^ γ * (1 - 2 / L) ^ γ :=
        mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hL_pos.le _)
      have hdiv_eq : L ^ γ * (1 - 2 / L) ^ γ = (L - 2) ^ γ := by
        rw [← Real.mul_rpow hL_pos.le hfrac_pos.le]; congr 1; field_simp [hL_pos.ne']
      have hpow_le1 : L ^ (γ - 1) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
      have hL_split : L ^ γ * (1 - 2 / L) = L ^ γ - 2 * L ^ (γ - 1) := by
        have h1' : L ^ γ / L = L ^ (γ - 1) := by rw [← Real.rpow_sub_one hL_pos.ne']
        calc
          L ^ γ * (1 - 2 / L) = L ^ γ - 2 * (L ^ γ / L) := by ring
          _ = L ^ γ - 2 * L ^ (γ - 1) := by rw [h1']
      rw [hdiv_eq, hL_split] at hmul
      linarith
    have hrpow_lo : log2 (log2 (n : ℝ)) ^ γ - 2 ≤ log2Pos (log2Pos x_n) ^ γ := by
      rw [hlogPos2]
      exact hL2_ge.trans (Real.rpow_le_rpow (by linarith) hllx_lo hγ0.le)
    have hrpow_hi : log2Pos (log2Pos x_n) ^ γ ≤ log2 (log2 (n : ℝ)) ^ γ := by
      rw [hlogPos2]; exact Real.rpow_le_rpow (by linarith) hllx_hi hγ0.le
    have hx_sq : x_n ^ 2 / (n : ℝ) = Real.exp (-d * S) := by
      rw [show x_n = (n : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-(d / 2) * S) by rfl]
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le,
        ← Real.exp_nat_mul]
      push_cast
      rw [show (1 / 2 : ℝ) * 2 = 1 by norm_num, Real.rpow_one,
        mul_div_cancel_left₀ _ hn_pos.ne']
      congr 1; ring
    have hq_eq : bradleyWeightIterExp γ x_n / (n : ℝ) =
        Real.exp (-d * S + log2Pos (log2Pos x_n) ^ γ) := by
      rw [bradleyWeightIterExp_def, mul_div_right_comm, hx_sq, ← Real.exp_add]
    have hS_lo : clo + (α * Real.log 2 ^ 2 / γ) * log2 (log2 (n : ℝ)) ^ γ ≤ S := by
      have heq : clo + (α * Real.log 2 ^ 2 / γ) * log2 (log2 (n : ℝ)) ^ γ =
          c₀ + α * (Real.log 2 ^ 2 / γ * (log2 (log2 (n : ℝ)) ^ γ - 1)) := by
        dsimp only [clo, c₀]; ring
      rw [heq]; exact hsb.1
    have hS_hi : S ≤ chi + (α * Real.log 2 ^ 2 / γ) * log2 (log2 (n : ℝ)) ^ γ := by
      refine hsb.2.trans_eq ?_; dsimp only [chi, c₀]; ring
    rw [hq_eq]
    constructor
    · rw [Real.exp_le_exp]
      have hmul : d * S ≤ d * chi + (Real.log 2 ^ 2 * α * d / γ) * log2 (log2 (n : ℝ)) ^ γ := by
        calc
          d * S ≤ d * (chi + (α * Real.log 2 ^ 2 / γ) * log2 (log2 (n : ℝ)) ^ γ) := by gcongr
          _ = d * chi + (Real.log 2 ^ 2 * α * d / γ) * log2 (log2 (n : ℝ)) ^ γ := by ring
      linarith
    · rw [Real.exp_le_exp]
      have hmul : d * clo + (Real.log 2 ^ 2 * α * d / γ) * log2 (log2 (n : ℝ)) ^ γ ≤ d * S := by
        calc
          d * clo + (Real.log 2 ^ 2 * α * d / γ) * log2 (log2 (n : ℝ)) ^ γ
              = d * (clo + (α * Real.log 2 ^ 2 / γ) * log2 (log2 (n : ℝ)) ^ γ) := by ring
          _ ≤ d * S := by gcongr
      linarith
  constructor
  · intro hzero
    by_contra hle
    push Not at hle
    have hcoef_nn : 0 ≤ 1 - Real.log 2 ^ 2 * α * d / γ := by
      have h1 : α * (Real.log 2 ^ 2 * d) ≤ γ := (le_div_iff₀ (by positivity)).mp hle
      rw [sub_nonneg, div_le_iff₀ hγ0]; linarith
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hev_sand.and
      (((tendsto_order.mp hzero).2 (Real.exp (-d * chi - 2) / 2) (by positivity)).and
        ((tendsto_atTop.mp hlog2_n_top) 1)))
    have h := hN N le_rfl
    have hpow_nn : 0 ≤ log2 (log2 (N : ℝ)) ^ γ :=
      Real.rpow_nonneg (by linarith [h.2.2]) _
    have hexp_ge : Real.exp (-d * chi - 2) ≤
        Real.exp (-d * chi - 2 + (1 - Real.log 2 ^ 2 * α * d / γ) * log2 (log2 (N : ℝ)) ^ γ) :=
      Real.exp_le_exp.mpr (by nlinarith)
    linarith [h.1.1, h.2.1, Real.exp_pos (-d * chi - 2)]
  · intro hgt
    have hcoef_neg : 0 < Real.log 2 ^ 2 * α * d / γ - 1 := by
      have h1 : γ < α * (Real.log 2 ^ 2 * d) := (div_lt_iff₀ (by positivity)).mp hgt
      rw [sub_pos, lt_div_iff₀ hγ0]; linarith
    have hbot : Tendsto (fun n : ℕ ↦
        -d * clo + (1 - Real.log 2 ^ 2 * α * d / γ) * log2 (log2 (n : ℝ)) ^ γ) atTop atBot := by
      have h1 := tendsto_neg_atTop_atBot.comp
        (((tendsto_rpow_atTop hγ0).comp hlog2_n_top).const_mul_atTop hcoef_neg)
      refine ((tendsto_const_nhds (x := -d * clo)).add_atBot h1).congr fun n ↦ ?_
      dsimp only [Function.comp_apply]; ring
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (Real.tendsto_exp_atBot.comp hbot) ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn1
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      rw [bradleyWeightIterExp_def]; positivity
    · filter_upwards [hev_sand] with n hn
      exact hn.2

/-- Erratum disproof for the threshold $\alpha > \gamma / d$ stated in Remark 2.8(i)
(`n4.tex:775, 779`): for $d = 1$, $\beta = \gamma = 1/2$, $\alpha = 2/3$, we have
$\alpha > \gamma / d$ yet Bradley's `(1.5)` sum criterion fails under $\log = \log_2$. -/
theorem erratum_remark_2_8_threshold_false :
    let d : ℝ := 1
    let β : ℝ := 1 / 2
    let γ : ℝ := 1 / 2
    let α : ℝ := 2 / 3
    0 < d ∧ 0 < α ∧ 0 < γ ∧ γ < 1 ∧ β + γ = 1 ∧
      γ / d < α ∧
      ¬ Tendsto (fun n : ℕ ↦ bradleyWeightIterExp γ (bradleySumArg d (tauIterExp α β) n) / (n : ℝ))
          atTop (𝓝 0) := by
  have hlog2_le : Real.log 2 ≤ 3 / 4 := log_two_le_34
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsq : Real.log 2 ^ 2 ≤ 9 / 16 := by nlinarith
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [remark_2_8_threshold_o_n_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)]
  rw [not_lt, le_div_iff₀ (by positivity)]
  linarith

end Remark28

end Papers.arxiv_2609_04638
