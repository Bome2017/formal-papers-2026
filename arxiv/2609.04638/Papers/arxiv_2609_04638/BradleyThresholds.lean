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

public import Papers.arxiv_2609_04638.RemarkRegions

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
Copyright (c) 2026 Muneya Matsui (original LaTeX source, `arXiv:2609.04638`, CC BY 4.0)
and the Formal Papers contributors (Lean 4 formalization).
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0).
See `SOURCE_LICENSE.txt`.

# Bradley (1.5) Sum Definitions and Logarithmic Thresholds (`arXiv:2609.04638`)

This module defines Bradley's `(1.5)` sum evaluation argument and the four mixing profiles of
Remarks 2.5(ii)–2.8(i) in Muneya Matsui, *"Can we further improve the central limit theorem for
stationary $\rho$-mixing sequences $?$"*, `arXiv:2609.04638` (`v1`), under the standing base-$2$
convention $\log x = \log_2 x$, and proves the sharp $o(n)$ characterizations and erratum
disproofs for Remarks 2.5(ii) and 2.7(ii) (see `README.md#formalization-notes`).

## Main declarations

- `bradleySumArg`, `tauLog`, `tauExp`, `tauIterLog`, `tauIterExp`: Bradley's `(1.5)` argument
  $n^{1/2}\exp\bigl(-\frac{d}{2}\sum_{k=1}^n k^{-1}\tau(k)\bigr)$ and the four mixing profiles.
- `remark_2_5_threshold_o_n_iff`, `remark_2_7_threshold_o_n_iff`: sharp $o(n)$ threshold
  equivalences for Remarks 2.5(ii) and 2.7(ii) under $\log = \log_2$.
- `erratum_remark_2_5_ineq_false`, `erratum_remark_2_5_threshold_false`,
  `erratum_remark_2_7_threshold_false`: verified disproofs of the base-$e$ remark inequality and
  unscaled thresholds in `arXiv:2609.04638v1`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2609_04638

section BradleySumDefs

/-- Bradley's `(1.5)` evaluation argument
$n^{1/2} \exp\bigl(-\frac{d}{2} \sum_{k=1}^n k^{-1} \tau(k)\bigr)$ from Remarks 2.5–2.8. -/
@[expose] noncomputable def bradleySumArg (d : ℝ) (τ : ℕ → ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) ^ (1 / 2 : ℝ) *
    Real.exp (-(d / 2) * ∑ k ∈ Finset.Icc 1 n, (k : ℝ)⁻¹ * τ k)

/-- Logarithmic mixing profile $\tau(k) = \alpha (\log_2^{\vee 2} k)^{-1}$ (Remark 2.5(ii)). -/
@[expose] noncomputable def tauLog (α : ℝ) (k : ℕ) : ℝ :=
  α * (log2Vee2 (k : ℝ))⁻¹

/-- Stretched-exponential mixing profile $\tau(k) = \alpha (\log_2^{\vee 2} k)^{-\beta}$
(Remark 2.6(ii)). -/
@[expose] noncomputable def tauExp (α β : ℝ) (k : ℕ) : ℝ :=
  α * log2Vee2 (k : ℝ) ^ (-β)

/-- Iterated logarithmic mixing profile
$\tau(k) = \alpha (\log_2^{\vee 2} k)^{-1} (\log_2^{\vee 2} \log_2^+ k)^{-1}$ (Remark 2.7(ii)). -/
@[expose] noncomputable def tauIterLog (α : ℝ) (k : ℕ) : ℝ :=
  α * (log2Vee2 (k : ℝ))⁻¹ * (log2Vee2 (log2Pos (k : ℝ)))⁻¹

/-- Iterated stretched-exponential mixing profile
$\tau(k) = \alpha (\log_2^{\vee 2} k)^{-1} (\log_2^{\vee 2} \log_2^+ k)^{-\beta}$
(Remark 2.8(i)). -/
@[expose] noncomputable def tauIterExp (α β : ℝ) (k : ℕ) : ℝ :=
  α * (log2Vee2 (k : ℝ))⁻¹ * log2Vee2 (log2Pos (k : ℝ)) ^ (-β)

lemma bradleySumArg_def (d : ℝ) (τ : ℕ → ℝ) (n : ℕ) :
    bradleySumArg d τ n =
      (n : ℝ) ^ (1 / 2 : ℝ) *
        Real.exp (-(d / 2) * ∑ k ∈ Finset.Icc 1 n, (k : ℝ)⁻¹ * τ k) := rfl

lemma tauLog_def (α : ℝ) (k : ℕ) : tauLog α k = α * (log2Vee2 (k : ℝ))⁻¹ := rfl

lemma tauExp_def (α β : ℝ) (k : ℕ) : tauExp α β k = α * log2Vee2 (k : ℝ) ^ (-β) := rfl

lemma tauIterLog_def (α : ℝ) (k : ℕ) :
    tauIterLog α k = α * (log2Vee2 (k : ℝ))⁻¹ * (log2Vee2 (log2Pos (k : ℝ)))⁻¹ := rfl

lemma tauIterExp_def (α β : ℝ) (k : ℕ) :
    tauIterExp α β k = α * (log2Vee2 (k : ℝ))⁻¹ * log2Vee2 (log2Pos (k : ℝ)) ^ (-β) := rfl

lemma two_le_of_one_le_log2 {x : ℝ} (hx : 0 < x) (h : 1 ≤ log2 x) : (2 : ℝ) ≤ x := by
  have h' : (2 : ℝ) ^ (1 : ℝ) ≤ x :=
    (Real.le_logb_iff_rpow_le (by norm_num) hx).mp h
  simpa using h'

lemma log2Pos_eq_of_one_le_log2 {x : ℝ} (hx : 0 < x) (h : 1 ≤ log2 x) :
    log2Pos x = log2 x := by
  have hx2 : (2 : ℝ) ≤ x := two_le_of_one_le_log2 hx h
  rw [log2Pos_def, max_eq_left (by linarith)]

lemma log2_quarter_mul {u : ℝ} (hu : 0 < u) : log2 ((1 / 4 : ℝ) * u) = log2 u - 2 := by
  rw [one_div_mul_eq_div, log2_div_pos hu (by norm_num),
    show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, log2_two_pow]
  norm_num

lemma sum_Icc_sandwich_of_antitone {a : ℕ} (ha : 1 ≤ a) {g F : ℝ → ℝ}
    (hderiv : ∀ t : ℝ, (a : ℝ) ≤ t → HasDerivAt F (g t) t)
    (hanti : AntitoneOn g (Set.Ici (a : ℝ)))
    (hg_nn : ∀ t : ℝ, (a : ℝ) ≤ t → 0 ≤ g t)
    {n : ℕ} (hn : a ≤ n) :
    F (n : ℝ) - F (a : ℝ) ≤ ∑ i ∈ Finset.Icc a n, g (i : ℝ) ∧
      ∑ i ∈ Finset.Icc a n, g (i : ℝ) ≤ g (a : ℝ) + (F (n : ℝ) - F (a : ℝ)) := by
  have hlo : F (n : ℝ) - F (a : ℝ) ≤ ∑ i ∈ Finset.Icc a n, g (i : ℝ) := by
    have hsum := sum_Icc_le_of_hasDerivAt_succ_ge (u := fun i : ℕ ↦ -g (i : ℝ))
      (f := fun t ↦ -F t) (f' := fun t ↦ -g t) hn
      (fun t ht ↦ (hderiv t ht.1).neg)
      (fun i hi ξ hξ ↦ by
        have ha_le_i : (a : ℝ) ≤ (i : ℝ) := by
          exact_mod_cast (Finset.mem_Icc.mp hi).1
        have hle := hanti ha_le_i (ha_le_i.trans hξ.1.le) hξ.1.le
        linarith)
    have hstep : F (n : ℝ) ≤ F ((n + 1 : ℕ) : ℝ) := by
      have hlt : (n : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self n
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope F g hlt
        (fun t ht ↦ (hderiv t ((Nat.cast_le.mpr hn).trans ht.1)).continuousAt.continuousWithinAt)
        (fun t ht ↦ hderiv t ((Nat.cast_le.mpr hn).trans ht.1.le))
      have hnn := hg_nn ξ ((Nat.cast_le.mpr hn).trans hξ.1.le)
      have hsub : ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 := by push_cast; ring
      rw [hslope, hsub, div_one] at hnn; linarith
    simp only [Finset.sum_neg_distrib] at hsum
    linarith
  refine ⟨hlo, ?_⟩
  rcases eq_or_lt_of_le hn with rfl | hlt
  · simp
  · have hsplit : Finset.Icc a n = insert a (Finset.Icc (a + 1) n) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hup := sum_Icc_le_of_hasDerivAt_ge (u := fun i : ℕ ↦ g (i : ℝ))
      (a := a + 1) (b := n) (by omega) hlt
      (fun t ht ↦ hderiv t (by simpa [Nat.add_sub_cancel] using ht.1))
      (fun i hi ξ hξ ↦ by
        have hi_mem := Finset.mem_Icc.mp hi
        have ha_le : (a : ℝ) ≤ ((i - 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : a ≤ i - 1)
        exact hanti (ha_le.trans hξ.1.le) (ha_le.trans (hξ.1.le.trans hξ.2.le)) hξ.2.le)
    simp only [Nat.add_sub_cancel] at hup
    linarith

end BradleySumDefs

section Remark25And27

private lemma sum_tauLog_bounds {α : ℝ} (hα : 0 ≤ α) {n : ℕ} (hn : 2 ≤ n) :
    α * (1 + Real.log 2 * Real.log (log2 (n : ℝ))) ≤
        ∑ k ∈ Finset.Icc 1 n, (k : ℝ)⁻¹ * tauLog α k ∧
      ∑ k ∈ Finset.Icc 1 n, (k : ℝ)⁻¹ * tauLog α k ≤
        α * (3 / 2 + Real.log 2 * Real.log (log2 (n : ℝ))) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsplit : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hsum_eq : ∑ k ∈ Finset.Icc 1 n, (k : ℝ)⁻¹ * tauLog α k =
      α * (1 + ∑ k ∈ Finset.Icc 2 n, (k : ℝ)⁻¹ * (log2 (k : ℝ))⁻¹) := by
    rw [hsplit, Finset.sum_insert (by simp)]
    have hk1 : ((1 : ℕ) : ℝ)⁻¹ * tauLog α 1 = α * 1 := by
      norm_num; rw [tauLog_def, log2Vee2_def]
      norm_num [max_eq_right (by norm_num : (1 : ℝ) ≤ 2), log2_two_eq_one]
    have hrest : ∑ k ∈ Finset.Icc 2 n, (k : ℝ)⁻¹ * tauLog α k =
        α * ∑ k ∈ Finset.Icc 2 n, (k : ℝ)⁻¹ * (log2 (k : ℝ))⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
      rw [tauLog_def, log2Vee2_def, max_eq_left (by exact_mod_cast hk2)]
      ring
    rw [hk1, hrest, mul_add]
  have hsand := sum_Icc_sandwich_of_antitone (a := 2) (by omega)
    (g := fun t ↦ t⁻¹ * (log2 t)⁻¹) (F := fun t ↦ Real.log 2 * Real.log (log2 t))
    (fun t ht2 ↦ by
      norm_num at ht2
      have ht_pos : 0 < t := by linarith
      have ht1 : 1 < t := by linarith
      have hlt_pos : 0 < log2 t := lt_of_lt_of_le zero_lt_one (log2_ge_one_of_two_le ht2)
      have h1 := (Real.hasDerivAt_log ht_pos.ne').div_const (Real.log 2)
      have h2 := ((Real.hasDerivAt_log hlt_pos.ne').comp t h1).const_mul (Real.log 2)
      refine h2.congr_deriv ?_
      rw [log2_def, Real.logb]
      field_simp [hlog2_pos.ne', ht_pos.ne', (Real.log_pos ht1).ne'])
    (fun x hx y hy hxy ↦ by
      dsimp only
      norm_num at hx
      have hx_pos : 0 < x := by linarith
      have hlogx_pos : 0 < log2 x := lt_of_lt_of_le zero_lt_one (log2_ge_one_of_two_le hx)
      rw [← mul_inv, ← mul_inv]
      exact inv_anti₀ (mul_pos hx_pos hlogx_pos)
        (mul_le_mul hxy (log2_mono hx_pos hxy) hlogx_pos.le (hx_pos.trans_le hxy).le))
    (fun t ht2 ↦ by
      norm_num at ht2
      have ht_pos : 0 < t := by linarith
      have hlt_pos : 0 < log2 t := lt_of_lt_of_le zero_lt_one (log2_ge_one_of_two_le ht2)
      positivity)
    hn
  have hF2 : Real.log 2 * Real.log (log2 ((2 : ℕ) : ℝ)) = 0 := by
    norm_num [log2_two_eq_one]
  have hg2 : ((2 : ℕ) : ℝ)⁻¹ * (log2 ((2 : ℕ) : ℝ))⁻¹ = 1 / 2 := by
    norm_num [log2_two_eq_one]
  rw [hF2, sub_zero, hg2] at hsand
  rw [hsum_eq]
  constructor
  · exact mul_le_mul_of_nonneg_left (by linarith [hsand.1]) hα
  · exact mul_le_mul_of_nonneg_left (by linarith [hsand.2]) hα

private lemma bradleySumArg_tauLog_bounds {d α : ℝ} (hd : 0 < d) (hα : 0 < α)
    {n : ℕ} (hn : 2 ≤ n) :
    Real.exp (-(3 / 4) * d * α) * (n : ℝ) ^ (1 / 2 : ℝ) *
        log2 (n : ℝ) ^ (-Real.log 2 * d * α / 2) ≤
        bradleySumArg d (tauLog α) n ∧
      bradleySumArg d (tauLog α) n ≤
        Real.exp (-(1 / 2) * d * α) * (n : ℝ) ^ (1 / 2 : ℝ) *
          log2 (n : ℝ) ^ (-Real.log 2 * d * α / 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_ge1 : 1 ≤ log2 (n : ℝ) := log2_ge_one_of_two_le (by exact_mod_cast hn)
  have hlog_pos : 0 < log2 (n : ℝ) := lt_of_lt_of_le zero_lt_one hlog_ge1
  have hsum := sum_tauLog_bounds hα.le hn
  have hrpow : log2 (n : ℝ) ^ (-Real.log 2 * d * α / 2) =
      Real.exp (-(d / 2) * (α * (Real.log 2 * Real.log (log2 (n : ℝ))))) := by
    rw [Real.rpow_def_of_pos hlog_pos]
    congr 1; ring
  rw [bradleySumArg_def]
  constructor
  · have hexp : Real.exp (-(3 / 4) * d * α) *
        Real.exp (-(d / 2) * (α * (Real.log 2 * Real.log (log2 (n : ℝ))))) ≤
        Real.exp (-(d / 2) * ∑ k ∈ Finset.Icc 1 n, (k : ℝ)⁻¹ * tauLog α k) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      nlinarith [hsum.2]
    calc
      Real.exp (-(3 / 4) * d * α) * (n : ℝ) ^ (1 / 2 : ℝ) *
          log2 (n : ℝ) ^ (-Real.log 2 * d * α / 2)
          = (n : ℝ) ^ (1 / 2 : ℝ) * (Real.exp (-(3 / 4) * d * α) *
              Real.exp (-(d / 2) * (α * (Real.log 2 * Real.log (log2 (n : ℝ)))))) := by
            rw [hrpow]; ring
      _ ≤ (n : ℝ) ^ (1 / 2 : ℝ) *
            Real.exp (-(d / 2) * ∑ k ∈ Finset.Icc 1 n, (k : ℝ)⁻¹ * tauLog α k) := by gcongr
  · have hexp : Real.exp (-(d / 2) * ∑ k ∈ Finset.Icc 1 n, (k : ℝ)⁻¹ * tauLog α k) ≤
        Real.exp (-(1 / 2) * d * α) *
          Real.exp (-(d / 2) * (α * (Real.log 2 * Real.log (log2 (n : ℝ))))) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      nlinarith [hsum.1]
    calc
      (n : ℝ) ^ (1 / 2 : ℝ) *
          Real.exp (-(d / 2) * ∑ k ∈ Finset.Icc 1 n, (k : ℝ)⁻¹ * tauLog α k)
          ≤ (n : ℝ) ^ (1 / 2 : ℝ) * (Real.exp (-(1 / 2) * d * α) *
              Real.exp (-(d / 2) * (α * (Real.log 2 * Real.log (log2 (n : ℝ)))))) := by gcongr
      _ = Real.exp (-(1 / 2) * d * α) * (n : ℝ) ^ (1 / 2 : ℝ) *
            log2 (n : ℝ) ^ (-Real.log 2 * d * α / 2) := by
            rw [hrpow]; ring

/-- Sharp Bradley `(1.5)` evaluation for Remark 2.5(ii) under
$\log x = \log_2 x$: for $\tau(k) = \alpha (\log_2^{\vee 2} k)^{-1}$ and
$q(x) = x^2 (\log_2^+ x)^\gamma$, Bradley's criterion
$q\bigl(n^{1/2} \exp(-\frac{d}{2}\sum_{k=1}^n k^{-1}\tau(k))\bigr) = o(n)$ holds if and only
if $\gamma < (\ln 2) d \alpha$. -/
theorem remark_2_5_threshold_o_n_iff {d α γ : ℝ} (hd : 0 < d) (hα : 0 < α) (hγ : 0 < γ) :
    Tendsto (fun n : ℕ ↦ bradleyWeightLog γ (bradleySumArg d (tauLog α) n) / (n : ℝ))
      atTop (𝓝 0) ↔ γ < Real.log 2 * d * α := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_n_top := tendsto_log2_natCast_atTop
  have hlog_arg : Tendsto (fun n : ℕ ↦
      log2 (Real.exp (-(3 / 4) * d * α) * (n : ℝ) ^ (1 / 2 : ℝ) *
        log2 (n : ℝ) ^ (-Real.log 2 * d * α / 2)) / log2 (n : ℝ)) atTop (𝓝 (1 / 2)) := by
    have hloglog : Tendsto (fun n : ℕ ↦ log2 (log2 (n : ℝ)) / log2 (n : ℝ)) atTop (𝓝 0) :=
      tendsto_log2_div_id_nhds_zero.comp hlog_n_top
    have hconst : Tendsto (fun n : ℕ ↦ log2 (Real.exp (-(3 / 4) * d * α)) / log2 (n : ℝ))
        atTop (𝓝 0) := tendsto_const_nhds.div_atTop hlog_n_top
    have hsum : Tendsto (fun n : ℕ ↦
        (1 / 2 : ℝ) + log2 (Real.exp (-(3 / 4) * d * α)) / log2 (n : ℝ) +
          (-Real.log 2 * d * α / 2) * (log2 (log2 (n : ℝ)) / log2 (n : ℝ)))
        atTop (𝓝 (1 / 2)) := by
      simpa using (tendsto_const_nhds.add hconst).add (hloglog.const_mul (-Real.log 2 * d * α / 2))
    refine hsum.congr' ?_
    filter_upwards [(tendsto_atTop.mp hlog_n_top) 2, eventually_ge_atTop 2] with n hlog2 hn2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlog_pos : 0 < log2 (n : ℝ) := by linarith
    rw [log2_mul_pos (by positivity) (by positivity), log2_mul_pos (by positivity) (by positivity),
      log2_rpow_pos hn_pos, log2_rpow_pos hlog_pos]
    field_simp [hlog_pos.ne']; ring
  let c₁ : ℝ := Real.exp (-(3 / 4) * d * α) ^ 2 * (1 / 4 : ℝ) ^ γ
  let c₂ : ℝ := Real.exp (-(1 / 2) * d * α) ^ 2
  have hc₁_pos : 0 < c₁ := by dsimp only [c₁]; positivity
  have hc₂_pos : 0 < c₂ := by dsimp only [c₂]; positivity
  have hev_sand : ∀ᶠ n : ℕ in atTop,
      c₁ * log2 (n : ℝ) ^ (γ - Real.log 2 * d * α) ≤
        bradleyWeightLog γ (bradleySumArg d (tauLog α) n) / (n : ℝ) ∧
      bradleyWeightLog γ (bradleySumArg d (tauLog α) n) / (n : ℝ) ≤
        c₂ * log2 (n : ℝ) ^ (γ - Real.log 2 * d * α) := by
    filter_upwards [(tendsto_atTop.mp hlog_n_top) 4,
      (tendsto_order.mp hlog_arg).1 (1 / 4) (by norm_num), eventually_ge_atTop 2] with
      n hlog4 hdiv_gt hn2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlog_pos : 0 < log2 (n : ℝ) := by linarith
    have hb := bradleySumArg_tauLog_bounds hd hα hn2
    set B₁ := Real.exp (-(3 / 4) * d * α) * (n : ℝ) ^ (1 / 2 : ℝ) *
        log2 (n : ℝ) ^ (-Real.log 2 * d * α / 2)
    have hB₁_pos : 0 < B₁ := by dsimp only [B₁]; positivity
    have hx_pos : 0 < bradleySumArg d (tauLog α) n := hB₁_pos.trans_le hb.1
    have hlogB₁_ge1 : (1 : ℝ) ≤ log2 B₁ := by
      have hge := (le_div_iff₀ hlog_pos).mp hdiv_gt.le
      linarith
    have hlogx_ge1 : (1 : ℝ) ≤ log2 (bradleySumArg d (tauLog α) n) :=
      hlogB₁_ge1.trans (log2_mono hB₁_pos hb.1)
    have hlogx_le : log2 (bradleySumArg d (tauLog α) n) ≤ log2 (n : ℝ) := by
      have harg_le : bradleySumArg d (tauLog α) n ≤ (n : ℝ) := by
        have h1 : Real.exp (-(1 / 2) * d * α) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith)
        have h2_exp : -Real.log 2 * d * α / 2 ≤ 0 := by
          have h : 0 ≤ Real.log 2 * d * α := by positivity
          linarith
        have h2 : log2 (n : ℝ) ^ (-Real.log 2 * d * α / 2) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by linarith) h2_exp
        have h3 : (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) := by
          calc
            (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
            _ = (n : ℝ) := Real.rpow_one _
        calc
          bradleySumArg d (tauLog α) n
              ≤ Real.exp (-(1 / 2) * d * α) * (n : ℝ) ^ (1 / 2 : ℝ) *
                  log2 (n : ℝ) ^ (-Real.log 2 * d * α / 2) := hb.2
          _ ≤ 1 * (n : ℝ) * 1 := by gcongr
          _ = (n : ℝ) := by ring
      exact log2_mono hx_pos harg_le
    have hlogPos_eq : log2Pos (bradleySumArg d (tauLog α) n) =
        log2 (bradleySumArg d (tauLog α) n) :=
      log2Pos_eq_of_one_le_log2 hx_pos hlogx_ge1
    have hlogPos_lo : (1 / 4 : ℝ) * log2 (n : ℝ) ≤ log2Pos (bradleySumArg d (tauLog α) n) := by
      rw [hlogPos_eq]
      have hge := (le_div_iff₀ hlog_pos).mp hdiv_gt.le
      exact hge.trans (log2_mono hB₁_pos hb.1)
    have hlogPos_hi : log2Pos (bradleySumArg d (tauLog α) n) ≤ log2 (n : ℝ) := by
      rw [hlogPos_eq]; exact hlogx_le
    have hx_sq_lo : Real.exp (-(3 / 4) * d * α) ^ 2 * (n : ℝ) *
          log2 (n : ℝ) ^ (-Real.log 2 * d * α) ≤ bradleySumArg d (tauLog α) n ^ 2 := by
      have hsq : B₁ ^ 2 ≤ bradleySumArg d (tauLog α) n ^ 2 := by gcongr; exact hb.1
      refine hsq.trans_eq' ?_
      dsimp only [B₁]
      rw [mul_pow, mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le,
        ← Real.rpow_natCast (log2 (n : ℝ) ^ _), ← Real.rpow_mul hlog_pos.le]
      congr 2
      · norm_num
      · ring
    have hx_sq_hi : bradleySumArg d (tauLog α) n ^ 2 ≤ Real.exp (-(1 / 2) * d * α) ^ 2 *
          (n : ℝ) * log2 (n : ℝ) ^ (-Real.log 2 * d * α) := by
      have hsq : bradleySumArg d (tauLog α) n ^ 2 ≤
          (Real.exp (-(1 / 2) * d * α) * (n : ℝ) ^ (1 / 2 : ℝ) *
            log2 (n : ℝ) ^ (-Real.log 2 * d * α / 2)) ^ 2 := by gcongr; exact hb.2
      refine hsq.trans_eq ?_
      rw [mul_pow, mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le,
        ← Real.rpow_natCast (log2 (n : ℝ) ^ _), ← Real.rpow_mul hlog_pos.le]
      congr 2
      · norm_num
      · ring
    have hlog_split : log2 (n : ℝ) ^ (-Real.log 2 * d * α) * log2 (n : ℝ) ^ γ =
        log2 (n : ℝ) ^ (γ - Real.log 2 * d * α) := by
      rw [← Real.rpow_add hlog_pos]; congr 1; ring
    have hrpow_lo : (1 / 4 : ℝ) ^ γ * log2 (n : ℝ) ^ γ ≤
        log2Pos (bradleySumArg d (tauLog α) n) ^ γ := by
      rw [← Real.mul_rpow (by norm_num) hlog_pos.le]
      exact Real.rpow_le_rpow (by positivity) hlogPos_lo hγ.le
    have hrpow_hi : log2Pos (bradleySumArg d (tauLog α) n) ^ γ ≤ log2 (n : ℝ) ^ γ :=
      Real.rpow_le_rpow (log2Pos_nonneg _) hlogPos_hi hγ.le
    rw [bradleyWeightLog_def]
    constructor
    · rw [le_div_iff₀ hn_pos]
      calc
        c₁ * log2 (n : ℝ) ^ (γ - Real.log 2 * d * α) * (n : ℝ)
            = (Real.exp (-(3 / 4) * d * α) ^ 2 * (n : ℝ) *
                log2 (n : ℝ) ^ (-Real.log 2 * d * α)) *
                ((1 / 4 : ℝ) ^ γ * log2 (n : ℝ) ^ γ) := by
              dsimp only [c₁]; rw [← hlog_split]; ring
        _ ≤ bradleySumArg d (tauLog α) n ^ 2 * log2Pos (bradleySumArg d (tauLog α) n) ^ γ := by
              gcongr
    · rw [div_le_iff₀ hn_pos]
      calc
        bradleySumArg d (tauLog α) n ^ 2 * log2Pos (bradleySumArg d (tauLog α) n) ^ γ
            ≤ (Real.exp (-(1 / 2) * d * α) ^ 2 * (n : ℝ) *
                log2 (n : ℝ) ^ (-Real.log 2 * d * α)) *
                log2 (n : ℝ) ^ γ :=
              mul_le_mul hx_sq_hi hrpow_hi (Real.rpow_nonneg (log2Pos_nonneg _) _) (by positivity)
        _ = c₂ * log2 (n : ℝ) ^ (γ - Real.log 2 * d * α) * (n : ℝ) := by
              dsimp only [c₂]; rw [← hlog_split]; ring
  constructor
  · intro hzero
    by_contra hge
    push Not at hge
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hev_sand
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp ((tendsto_order.mp hzero).2 (c₁ / 2) (by linarith))
    obtain ⟨N₃, hN₃⟩ := eventually_atTop.mp ((tendsto_atTop.mp hlog_n_top) 2)
    let n : ℕ := max (max N₁ N₂) N₃
    have hlog2 : 2 ≤ log2 (n : ℝ) := hN₃ n (le_max_right _ _)
    have hpow : 1 ≤ log2 (n : ℝ) ^ (γ - Real.log 2 * d * α) :=
      Real.one_le_rpow (by linarith) (by linarith)
    have h1 := (hN₁ n ((le_max_left _ _).trans (le_max_left _ _))).1
    have h2 := hN₂ n ((le_max_right _ _).trans (le_max_left _ _))
    have h3 : c₁ ≤ c₁ * log2 (n : ℝ) ^ (γ - Real.log 2 * d * α) :=
      le_mul_of_one_le_right hc₁_pos.le hpow
    linarith
  · intro hlt
    have hrpow : Tendsto (fun n : ℕ ↦ c₂ * log2 (n : ℝ) ^ (γ - Real.log 2 * d * α))
        atTop (𝓝 0) := by
      have h := (tendsto_log2_rpow_neg_nhds_zero
        (by linarith : 0 < Real.log 2 * d * α - γ)).const_mul c₂
      rw [mul_zero] at h
      refine h.congr fun n ↦ ?_
      congr 2; ring
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrpow ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn1
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      rw [bradleyWeightLog_def]
      exact div_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (log2Pos_nonneg _) _)) hn_pos.le
    · filter_upwards [hev_sand] with n hn
      exact hn.2

/-- Erratum disproof for Remark 2.5(ii) (`n4.tex:557`): under $\log = \log_2$, $\ln 2 < 1$
reverses $q\bigl(n^{1/2}\exp(-\frac{d}{2}\sum_{k=1}^n k^{-1}\tau(k))\bigr)
\le q\bigl(n^{1/2}(\log_2 n)^{-d\alpha/2}\bigr)$ strictly for all sufficiently large $n$. -/
theorem erratum_remark_2_5_ineq_false {d α γ : ℝ} (hd : 0 < d) (hα : 0 < α) (hγ : 0 < γ) :
    ∀ᶠ n : ℕ in atTop,
      bradleyWeightLog γ ((n : ℝ) ^ (1 / 2 : ℝ) * log2 (n : ℝ) ^ (-d * α / 2)) <
        bradleyWeightLog γ (bradleySumArg d (tauLog α) n) := by
  have hlog2_le : Real.log 2 ≤ 3 / 4 := log_two_le_34
  have h1ml : 0 < 1 - Real.log 2 := by linarith
  have hgap_pos : 0 < (1 - Real.log 2) * d * α / 2 := by positivity
  have hlog_n_top := tendsto_log2_natCast_atTop
  have hbase : Tendsto (fun n : ℕ ↦
      (1 / 2 : ℝ) - (d * α / 2) * (log2 (log2 (n : ℝ)) / log2 (n : ℝ))) atTop (𝓝 (1 / 2)) := by
    simpa using tendsto_const_nhds.sub
      ((tendsto_log2_div_id_nhds_zero.comp hlog_n_top).const_mul (d * α / 2))
  have hgrow : Tendsto (fun n : ℕ ↦
      Real.exp (-(3 / 4) * d * α) * log2 (n : ℝ) ^ ((1 - Real.log 2) * d * α / 2))
      atTop atTop :=
    ((tendsto_rpow_atTop hgap_pos).comp hlog_n_top).const_mul_atTop (Real.exp_pos _)
  filter_upwards [(tendsto_atTop.mp hlog_n_top) 4, (tendsto_order.mp hbase).1 (1 / 4) (by norm_num),
    (tendsto_atTop.mp hgrow) 2, eventually_ge_atTop 4] with n hlog4 hbase_gt hgt2 hn4
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < log2 (n : ℝ) := by linarith
  have hb := (bradleySumArg_tauLog_bounds hd hα (by omega : 2 ≤ n)).1
  set r : ℝ := (n : ℝ) ^ (1 / 2 : ℝ) * log2 (n : ℝ) ^ (-d * α / 2)
  set l : ℝ := bradleySumArg d (tauLog α) n
  have hr_pos : 0 < r := by dsimp only [r]; positivity
  have hratio_gt : 1 < Real.exp (-(3 / 4) * d * α) *
      log2 (n : ℝ) ^ ((1 - Real.log 2) * d * α / 2) := by linarith
  have hpow_mul : log2 (n : ℝ) ^ (-d * α / 2) * log2 (n : ℝ) ^ ((1 - Real.log 2) * d * α / 2) =
      log2 (n : ℝ) ^ (-Real.log 2 * d * α / 2) := by
    rw [← Real.rpow_add hlog_pos]; congr 1; ring
  have hlt_arg : r < l := by
    calc
      r = r * 1 := by ring
      _ < r * (Real.exp (-(3 / 4) * d * α) *
            log2 (n : ℝ) ^ ((1 - Real.log 2) * d * α / 2)) :=
          mul_lt_mul_of_pos_left hratio_gt hr_pos
      _ = Real.exp (-(3 / 4) * d * α) * (n : ℝ) ^ (1 / 2 : ℝ) *
            log2 (n : ℝ) ^ (-Real.log 2 * d * α / 2) := by
            dsimp only [r]; rw [← hpow_mul]; ring
      _ ≤ l := hb
  have hl_pos : 0 < l := lt_trans hr_pos hlt_arg
  have hlogr_ge1 : 1 ≤ log2 r := by
    have hlog_r : log2 r = log2 (n : ℝ) *
        ((1 / 2 : ℝ) - (d * α / 2) * (log2 (log2 (n : ℝ)) / log2 (n : ℝ))) := by
      dsimp only [r]
      rw [log2_mul_pos (by positivity) (by positivity), log2_rpow_pos hn_pos,
        log2_rpow_pos hlog_pos]
      field_simp [hlog_pos.ne']; ring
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
    Real.rpow_lt_rpow (log2Pos_nonneg r) hlogPos_lt hγ
  have hsq_lt : r ^ 2 < l ^ 2 := by nlinarith
  rw [bradleyWeightLog_def, bradleyWeightLog_def]
  exact mul_lt_mul hsq_lt hrpow_lt.le (Real.rpow_pos_of_pos hlogPos_r_pos _) (sq_nonneg l)

/-- Erratum disproof for the threshold $\gamma / \alpha < d$ stated at `n4.tex:561`: for
$d = 1$, $\alpha = 1$, $\gamma = 4 / 5$, we have $\gamma < d\alpha$ yet Bradley's `(1.5)` sum
criterion fails under $\log = \log_2$. -/
theorem erratum_remark_2_5_threshold_false :
    let d : ℝ := 1
    let α : ℝ := 1
    let γ : ℝ := 4 / 5
    0 < d ∧ 0 < α ∧ 0 < γ ∧ γ < d * α ∧
      ¬ Tendsto (fun n : ℕ ↦ bradleyWeightLog γ (bradleySumArg d (tauLog α) n) / (n : ℝ))
          atTop (𝓝 0) := by
  have hlog2_le : Real.log 2 ≤ 3 / 4 := log_two_le_34
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [remark_2_5_threshold_o_n_iff (by norm_num) (by norm_num) (by norm_num)]
  linarith

private lemma sum_tauIterLog_bounds {α : ℝ} (hα : 0 ≤ α) {n : ℕ} (hn : 4 ≤ n) :
    (∑ k ∈ Finset.Icc (1 : ℕ) 3, (k : ℝ)⁻¹ * tauIterLog α k) +
        α * (Real.log 2 ^ 2 * Real.log (log2 (log2 (n : ℝ)))) ≤
        ∑ k ∈ Finset.Icc 1 n, (k : ℝ)⁻¹ * tauIterLog α k ∧
      ∑ k ∈ Finset.Icc 1 n, (k : ℝ)⁻¹ * tauIterLog α k ≤
        (∑ k ∈ Finset.Icc (1 : ℕ) 3, (k : ℝ)⁻¹ * tauIterLog α k) +
          α * (1 / 8 + Real.log 2 ^ 2 * Real.log (log2 (log2 (n : ℝ)))) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2_eq : (2 : ℝ) = log2 (4 : ℝ) := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, log2_two_pow]; norm_num
  have hsplit : Finset.Icc 1 n = Finset.Icc 1 3 ∪ Finset.Icc 4 n := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 3) (Finset.Icc 4 n) :=
    Finset.disjoint_left.mpr fun i h1 h2 ↦ by simp only [Finset.mem_Icc] at h1 h2; omega
  have hsum_eq : ∑ k ∈ Finset.Icc 1 n, (k : ℝ)⁻¹ * tauIterLog α k =
      (∑ k ∈ Finset.Icc (1 : ℕ) 3, (k : ℝ)⁻¹ * tauIterLog α k) +
        α * ∑ k ∈ Finset.Icc 4 n, (k : ℝ)⁻¹ * (log2 (k : ℝ))⁻¹ * (log2 (log2 (k : ℝ)))⁻¹ := by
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
    rw [tauIterLog_def, hvee1, hvee2]; ring
  have hsand := sum_Icc_sandwich_of_antitone (a := 4) (by omega)
    (g := fun t ↦ t⁻¹ * (log2 t)⁻¹ * (log2 (log2 t))⁻¹)
    (F := fun t ↦ Real.log 2 ^ 2 * Real.log (log2 (log2 t)))
    (fun t ht4 ↦ by
      norm_num at ht4
      have ht_pos : 0 < t := by linarith
      have hlt_ge2 : 2 ≤ log2 t := h2_eq ▸ log2_mono (by norm_num) ht4
      have hlt_pos : 0 < log2 t := by linarith
      have hll_pos : 0 < log2 (log2 t) := lt_of_lt_of_le zero_lt_one (log2_ge_one_of_two_le hlt_ge2)
      have h1 := (Real.hasDerivAt_log ht_pos.ne').div_const (Real.log 2)
      have h2 := ((Real.hasDerivAt_log hlt_pos.ne').comp t h1).div_const (Real.log 2)
      have h3 := ((Real.hasDerivAt_log hll_pos.ne').comp t h2).const_mul (Real.log 2 ^ 2)
      refine h3.congr_deriv ?_
      rw [log2_def, Real.logb, log2_def, Real.logb]
      field_simp [hlog2_pos.ne', ht_pos.ne', hlt_pos.ne', hll_pos.ne'])
    (fun x hx y hy hxy ↦ by
      dsimp only
      norm_num at hx
      have hx_pos : 0 < x := by linarith
      have hlogx_ge2 : 2 ≤ log2 x := h2_eq ▸ log2_mono (by norm_num) hx
      have hlogx_pos : 0 < log2 x := by linarith
      have hllx_pos : 0 < log2 (log2 x) :=
        lt_of_lt_of_le zero_lt_one (log2_ge_one_of_two_le hlogx_ge2)
      have hlog_le : log2 x ≤ log2 y := log2_mono hx_pos hxy
      have hll_le : log2 (log2 x) ≤ log2 (log2 y) := log2_mono hlogx_pos hlog_le
      rw [← mul_inv, ← mul_inv, ← mul_inv, ← mul_inv]
      refine inv_anti₀ (mul_pos (mul_pos hx_pos hlogx_pos) hllx_pos) ?_
      exact mul_le_mul (mul_le_mul hxy hlog_le hlogx_pos.le (hx_pos.trans_le hxy).le) hll_le
        hllx_pos.le (mul_nonneg (hx_pos.trans_le hxy).le (hlogx_pos.trans_le hlog_le).le))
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
  have hF4 : Real.log 2 ^ 2 * Real.log (log2 (log2 ((4 : ℕ) : ℝ))) = 0 := by
    rw [h4, log2_two_eq_one, Real.log_one, mul_zero]
  have hg4 : ((4 : ℕ) : ℝ)⁻¹ * (log2 ((4 : ℕ) : ℝ))⁻¹ * (log2 (log2 ((4 : ℕ) : ℝ)))⁻¹ = 1 / 8 := by
    rw [h4, log2_two_eq_one]; norm_num
  rw [hF4, sub_zero, hg4] at hsand
  rw [hsum_eq]
  constructor
  · linarith [mul_le_mul_of_nonneg_left hsand.1 hα]
  · linarith [mul_le_mul_of_nonneg_left hsand.2 hα]

private lemma bradleySumArg_tauIterLog_bounds {d α : ℝ} (hd : 0 < d) (hα : 0 < α)
    {n : ℕ} (hn : 4 ≤ n) :
    let c₀ : ℝ := ∑ k ∈ Finset.Icc (1 : ℕ) 3, (k : ℝ)⁻¹ * tauIterLog α k
    Real.exp (-(d / 2) * (c₀ + α / 8)) * (n : ℝ) ^ (1 / 2 : ℝ) *
        log2 (log2 (n : ℝ)) ^ (-Real.log 2 ^ 2 * d * α / 2) ≤
        bradleySumArg d (tauIterLog α) n ∧
      bradleySumArg d (tauIterLog α) n ≤
        Real.exp (-(d / 2) * c₀) * (n : ℝ) ^ (1 / 2 : ℝ) *
          log2 (log2 (n : ℝ)) ^ (-Real.log 2 ^ 2 * d * α / 2) := by
  intro c₀
  have hlog4 : 2 ≤ log2 (n : ℝ) := by
    have h1 : (2 : ℝ) = log2 (4 : ℝ) := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, log2_two_pow]; norm_num
    rw [h1]; exact log2_mono (by norm_num) (by exact_mod_cast hn)
  have hll_pos : 0 < log2 (log2 (n : ℝ)) := lt_of_lt_of_le zero_lt_one (log2_ge_one_of_two_le hlog4)
  have hsum := sum_tauIterLog_bounds hα.le hn
  have hrpow : log2 (log2 (n : ℝ)) ^ (-Real.log 2 ^ 2 * d * α / 2) =
      Real.exp (-(d / 2) * (α * (Real.log 2 ^ 2 * Real.log (log2 (log2 (n : ℝ)))))) := by
    rw [Real.rpow_def_of_pos hll_pos]; congr 1; ring
  rw [bradleySumArg_def]
  constructor
  · have hexp : Real.exp (-(d / 2) * (c₀ + α / 8)) *
        Real.exp (-(d / 2) * (α * (Real.log 2 ^ 2 * Real.log (log2 (log2 (n : ℝ)))))) ≤
        Real.exp (-(d / 2) * ∑ k ∈ Finset.Icc 1 n, (k : ℝ)⁻¹ * tauIterLog α k) := by
      rw [← Real.exp_add, Real.exp_le_exp]; nlinarith [hsum.2]
    calc
      Real.exp (-(d / 2) * (c₀ + α / 8)) * (n : ℝ) ^ (1 / 2 : ℝ) *
          log2 (log2 (n : ℝ)) ^ (-Real.log 2 ^ 2 * d * α / 2)
          = (n : ℝ) ^ (1 / 2 : ℝ) * (Real.exp (-(d / 2) * (c₀ + α / 8)) *
              Real.exp (-(d / 2) * (α * (Real.log 2 ^ 2 * Real.log (log2 (log2 (n : ℝ))))))) := by
            rw [hrpow]; ring
      _ ≤ (n : ℝ) ^ (1 / 2 : ℝ) *
            Real.exp (-(d / 2) * ∑ k ∈ Finset.Icc 1 n, (k : ℝ)⁻¹ * tauIterLog α k) := by gcongr
  · have hexp : Real.exp (-(d / 2) * ∑ k ∈ Finset.Icc 1 n, (k : ℝ)⁻¹ * tauIterLog α k) ≤
        Real.exp (-(d / 2) * c₀) *
          Real.exp (-(d / 2) * (α * (Real.log 2 ^ 2 * Real.log (log2 (log2 (n : ℝ)))))) := by
      rw [← Real.exp_add, Real.exp_le_exp]; nlinarith [hsum.1]
    calc
      (n : ℝ) ^ (1 / 2 : ℝ) *
          Real.exp (-(d / 2) * ∑ k ∈ Finset.Icc 1 n, (k : ℝ)⁻¹ * tauIterLog α k)
          ≤ (n : ℝ) ^ (1 / 2 : ℝ) * (Real.exp (-(d / 2) * c₀) *
              Real.exp (-(d / 2) * (α * (Real.log 2 ^ 2 * Real.log (log2 (log2 (n : ℝ))))))) := by
            gcongr
      _ = Real.exp (-(d / 2) * c₀) * (n : ℝ) ^ (1 / 2 : ℝ) *
            log2 (log2 (n : ℝ)) ^ (-Real.log 2 ^ 2 * d * α / 2) := by
            rw [hrpow]; ring

/-- Sharp Bradley `(1.5)` evaluation for Remark 2.7(ii) under $\log x = \log_2 x$: for
$\tau(k) = \alpha (\log_2^{\vee 2} k)^{-1} (\log_2^{\vee 2} \log_2^+ k)^{-1}$ and
$q(x) = x^2 (\log_2^{\vee 2} \log_2^+ x)^\gamma$, Bradley's criterion
$q\bigl(n^{1/2} \exp(-\frac{d}{2}\sum_{k=1}^n k^{-1}\tau(k))\bigr) = o(n)$ holds if and only
if $\gamma < (\ln 2)^2 d \alpha$. -/
theorem remark_2_7_threshold_o_n_iff {d α γ : ℝ} (hd : 0 < d) (hα : 0 < α) (hγ : 0 < γ) :
    Tendsto (fun n : ℕ ↦ bradleyWeightIterLog γ (bradleySumArg d (tauIterLog α) n) / (n : ℝ))
      atTop (𝓝 0) ↔ γ < Real.log 2 ^ 2 * d * α := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_n_top := tendsto_log2_natCast_atTop
  have hlog2_n_top : Tendsto (fun n : ℕ ↦ log2 (log2 (n : ℝ))) atTop atTop :=
    (Real.tendsto_log_atTop.comp hlog_n_top).atTop_div_const hlog2_pos
  let c₀ : ℝ := ∑ k ∈ Finset.Icc (1 : ℕ) 3, (k : ℝ)⁻¹ * tauIterLog α k
  have hc₀_nn : 0 ≤ c₀ := Finset.sum_nonneg fun k _ ↦ by
    have := log2Vee2_ge_one (k : ℝ)
    have := log2Vee2_ge_one (log2Pos (k : ℝ))
    rw [tauIterLog_def]; positivity
  let c₁ : ℝ := Real.exp (-(d / 2) * (c₀ + α / 8)) ^ 2 * (1 / 2 : ℝ) ^ γ
  let c₂ : ℝ := Real.exp (-(d / 2) * c₀) ^ 2
  have hc₁_pos : 0 < c₁ := by dsimp only [c₁]; positivity
  have hc₂_pos : 0 < c₂ := by dsimp only [c₂]; positivity
  have hll_arg : Tendsto (fun n : ℕ ↦
      log2 (Real.exp (-(d / 2) * (c₀ + α / 8)) * (n : ℝ) ^ (1 / 2 : ℝ) *
        log2 (log2 (n : ℝ)) ^ (-Real.log 2 ^ 2 * d * α / 2)) / log2 (n : ℝ))
      atTop (𝓝 (1 / 2)) := by
    have hlll_div : Tendsto (fun n : ℕ ↦ log2 (log2 (log2 (n : ℝ))) / log2 (n : ℝ))
        atTop (𝓝 0) := by
      have h2 := (tendsto_log2_div_id_nhds_zero.comp hlog2_n_top).mul
        (tendsto_log2_div_id_nhds_zero.comp hlog_n_top)
      rw [mul_zero] at h2
      refine h2.congr' ?_
      filter_upwards [(tendsto_atTop.mp hlog2_n_top) 2] with n hll2
      dsimp only [Function.comp_apply]
      field_simp [(by linarith : 0 < log2 (log2 (n : ℝ))).ne']
    have hconst : Tendsto (fun n : ℕ ↦ log2 (Real.exp (-(d / 2) * (c₀ + α / 8))) / log2 (n : ℝ))
        atTop (𝓝 0) := tendsto_const_nhds.div_atTop hlog_n_top
    have hsum : Tendsto (fun n : ℕ ↦
        (1 / 2 : ℝ) + log2 (Real.exp (-(d / 2) * (c₀ + α / 8))) / log2 (n : ℝ) +
          (-(Real.log 2 ^ 2 * d * α) / 2) * (log2 (log2 (log2 (n : ℝ))) / log2 (n : ℝ)))
        atTop (𝓝 (1 / 2)) := by
      simpa using ((tendsto_const_nhds (x := (1 / 2 : ℝ))).add hconst).add
        (hlll_div.const_mul (-(Real.log 2 ^ 2 * d * α) / 2))
    refine hsum.congr' ?_
    filter_upwards [(tendsto_atTop.mp hlog_n_top) 4, (tendsto_atTop.mp hlog2_n_top) 2,
      eventually_ge_atTop 4] with n hlog4 hll2 hn4
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlog_pos : 0 < log2 (n : ℝ) := by linarith
    have hll_pos : 0 < log2 (log2 (n : ℝ)) := by linarith
    rw [log2_mul_pos (by positivity) (by positivity), log2_mul_pos (by positivity) (by positivity),
      log2_rpow_pos hn_pos, log2_rpow_pos hll_pos]
    field_simp [hlog_pos.ne']; ring
  have hev_sand : ∀ᶠ n : ℕ in atTop,
      c₁ * log2 (log2 (n : ℝ)) ^ (γ - Real.log 2 ^ 2 * d * α) ≤
        bradleyWeightIterLog γ (bradleySumArg d (tauIterLog α) n) / (n : ℝ) ∧
      bradleyWeightIterLog γ (bradleySumArg d (tauIterLog α) n) / (n : ℝ) ≤
        c₂ * log2 (log2 (n : ℝ)) ^ (γ - Real.log 2 ^ 2 * d * α) := by
    filter_upwards [(tendsto_atTop.mp hlog_n_top) 16, (tendsto_atTop.mp hlog2_n_top) 4,
      (tendsto_order.mp hll_arg).1 (1 / 4) (by norm_num), eventually_ge_atTop 4] with
      n hlog16 hll4 hdiv_gt hn4
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlog_pos : 0 < log2 (n : ℝ) := by linarith
    have hll_pos : 0 < log2 (log2 (n : ℝ)) := by linarith
    have hb := bradleySumArg_tauIterLog_bounds hd hα hn4
    set B₁ := Real.exp (-(d / 2) * (c₀ + α / 8)) * (n : ℝ) ^ (1 / 2 : ℝ) *
        log2 (log2 (n : ℝ)) ^ (-Real.log 2 ^ 2 * d * α / 2)
    have hB₁_pos : 0 < B₁ := by dsimp only [B₁]; positivity
    have hx_pos : 0 < bradleySumArg d (tauIterLog α) n := hB₁_pos.trans_le hb.1
    have hlogB₁_ge : (1 / 4 : ℝ) * log2 (n : ℝ) ≤ log2 B₁ :=
      (le_div_iff₀ hlog_pos).mp hdiv_gt.le
    have hlogx_ge4 : (4 : ℝ) ≤ log2 (bradleySumArg d (tauIterLog α) n) :=
      (by linarith : (4 : ℝ) ≤ (1 / 4) * log2 (n : ℝ)).trans
        (hlogB₁_ge.trans (log2_mono hB₁_pos hb.1))
    have hlogx_le : log2 (bradleySumArg d (tauIterLog α) n) ≤ log2 (n : ℝ) := by
      have harg_le : bradleySumArg d (tauIterLog α) n ≤ (n : ℝ) := by
        have h1 : Real.exp (-(d / 2) * c₀) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        have h2_exp : -Real.log 2 ^ 2 * d * α / 2 ≤ 0 := by
          have h : 0 ≤ Real.log 2 ^ 2 * d * α := by positivity
          linarith
        have h2 : log2 (log2 (n : ℝ)) ^ (-Real.log 2 ^ 2 * d * α / 2) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by linarith) h2_exp
        have h3 : (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) := by
          calc
            (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
            _ = (n : ℝ) := Real.rpow_one _
        calc
          bradleySumArg d (tauIterLog α) n
              ≤ Real.exp (-(d / 2) * c₀) * (n : ℝ) ^ (1 / 2 : ℝ) *
                  log2 (log2 (n : ℝ)) ^ (-Real.log 2 ^ 2 * d * α / 2) := hb.2
          _ ≤ 1 * (n : ℝ) * 1 := by gcongr
          _ = (n : ℝ) := by ring
      exact log2_mono hx_pos harg_le
    have hlogPos_eq : log2Pos (bradleySumArg d (tauIterLog α) n) =
        log2 (bradleySumArg d (tauIterLog α) n) :=
      log2Pos_eq_of_one_le_log2 hx_pos (by linarith)
    have hlogPos_ge4 : 4 ≤ log2Pos (bradleySumArg d (tauIterLog α) n) := by
      rw [hlogPos_eq]; exact hlogx_ge4
    have hlogPos_ge_quarter : (1 / 4 : ℝ) * log2 (n : ℝ) ≤
        log2Pos (bradleySumArg d (tauIterLog α) n) := by
      rw [hlogPos_eq]
      exact hlogB₁_ge.trans (log2_mono hB₁_pos hb.1)
    have hllx_ge : (1 / 2 : ℝ) * log2 (log2 (n : ℝ)) ≤
        log2Vee2 (log2Pos (bradleySumArg d (tauIterLog α) n)) := by
      rw [log2Vee2_def, max_eq_left (by linarith : (2 : ℝ) ≤ log2Pos _)]
      have hmono := log2_mono (by positivity) hlogPos_ge_quarter
      rw [log2_quarter_mul hlog_pos] at hmono
      linarith
    have hllx_le : log2Vee2 (log2Pos (bradleySumArg d (tauIterLog α) n)) ≤ log2 (log2 (n : ℝ)) := by
      rw [log2Vee2_def]
      refine log2_mono (by positivity) (max_le ?_ (by linarith))
      rw [hlogPos_eq]; exact hlogx_le
    have hx_sq_lo : Real.exp (-(d / 2) * (c₀ + α / 8)) ^ 2 * (n : ℝ) *
          log2 (log2 (n : ℝ)) ^ (-Real.log 2 ^ 2 * d * α) ≤
        bradleySumArg d (tauIterLog α) n ^ 2 := by
      have hsq : B₁ ^ 2 ≤ bradleySumArg d (tauIterLog α) n ^ 2 := by gcongr; exact hb.1
      refine hsq.trans_eq' ?_
      dsimp only [B₁]
      rw [mul_pow, mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le,
        ← Real.rpow_natCast (log2 (log2 (n : ℝ)) ^ _), ← Real.rpow_mul hll_pos.le]
      congr 2
      · norm_num
      · ring
    have hx_sq_hi : bradleySumArg d (tauIterLog α) n ^ 2 ≤
        Real.exp (-(d / 2) * c₀) ^ 2 * (n : ℝ) *
          log2 (log2 (n : ℝ)) ^ (-Real.log 2 ^ 2 * d * α) := by
      have hsq : bradleySumArg d (tauIterLog α) n ^ 2 ≤
          (Real.exp (-(d / 2) * c₀) * (n : ℝ) ^ (1 / 2 : ℝ) *
            log2 (log2 (n : ℝ)) ^ (-Real.log 2 ^ 2 * d * α / 2)) ^ 2 := by gcongr; exact hb.2
      refine hsq.trans_eq ?_
      rw [mul_pow, mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le,
        ← Real.rpow_natCast (log2 (log2 (n : ℝ)) ^ _), ← Real.rpow_mul hll_pos.le]
      congr 2
      · norm_num
      · ring
    have hsplit : log2 (log2 (n : ℝ)) ^ (-Real.log 2 ^ 2 * d * α) * log2 (log2 (n : ℝ)) ^ γ =
        log2 (log2 (n : ℝ)) ^ (γ - Real.log 2 ^ 2 * d * α) := by
      rw [← Real.rpow_add hll_pos]; congr 1; ring
    have hrpow_lo : (1 / 2 : ℝ) ^ γ * log2 (log2 (n : ℝ)) ^ γ ≤
        log2Vee2 (log2Pos (bradleySumArg d (tauIterLog α) n)) ^ γ := by
      rw [← Real.mul_rpow (by norm_num) hll_pos.le]
      exact Real.rpow_le_rpow (by positivity) hllx_ge hγ.le
    have hrpow_hi : log2Vee2 (log2Pos (bradleySumArg d (tauIterLog α) n)) ^ γ ≤
        log2 (log2 (n : ℝ)) ^ γ :=
      Real.rpow_le_rpow (le_trans zero_le_one (log2Vee2_ge_one _)) hllx_le hγ.le
    rw [bradleyWeightIterLog_def]
    constructor
    · rw [le_div_iff₀ hn_pos]
      calc
        c₁ * log2 (log2 (n : ℝ)) ^ (γ - Real.log 2 ^ 2 * d * α) * (n : ℝ)
            = (Real.exp (-(d / 2) * (c₀ + α / 8)) ^ 2 * (n : ℝ) *
                log2 (log2 (n : ℝ)) ^ (-Real.log 2 ^ 2 * d * α)) *
                ((1 / 2 : ℝ) ^ γ * log2 (log2 (n : ℝ)) ^ γ) := by
              dsimp only [c₁]; rw [← hsplit]; ring
        _ ≤ bradleySumArg d (tauIterLog α) n ^ 2 *
              log2Vee2 (log2Pos (bradleySumArg d (tauIterLog α) n)) ^ γ := by gcongr
    · rw [div_le_iff₀ hn_pos]
      calc
        bradleySumArg d (tauIterLog α) n ^ 2 *
            log2Vee2 (log2Pos (bradleySumArg d (tauIterLog α) n)) ^ γ
            ≤ (Real.exp (-(d / 2) * c₀) ^ 2 * (n : ℝ) *
                log2 (log2 (n : ℝ)) ^ (-Real.log 2 ^ 2 * d * α)) *
                log2 (log2 (n : ℝ)) ^ γ :=
              mul_le_mul hx_sq_hi hrpow_hi
                (Real.rpow_nonneg (le_trans zero_le_one (log2Vee2_ge_one _)) _) (by positivity)
        _ = c₂ * log2 (log2 (n : ℝ)) ^ (γ - Real.log 2 ^ 2 * d * α) * (n : ℝ) := by
              dsimp only [c₂]; rw [← hsplit]; ring
  constructor
  · intro hzero
    by_contra hge
    push Not at hge
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hev_sand
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp ((tendsto_order.mp hzero).2 (c₁ / 2) (by linarith))
    obtain ⟨N₃, hN₃⟩ := eventually_atTop.mp ((tendsto_atTop.mp hlog2_n_top) 2)
    let n : ℕ := max (max N₁ N₂) N₃
    have hll2 : 2 ≤ log2 (log2 (n : ℝ)) := hN₃ n (le_max_right _ _)
    have hpow : 1 ≤ log2 (log2 (n : ℝ)) ^ (γ - Real.log 2 ^ 2 * d * α) :=
      Real.one_le_rpow (by linarith) (by linarith)
    have h1 := (hN₁ n ((le_max_left _ _).trans (le_max_left _ _))).1
    have h2 := hN₂ n ((le_max_right _ _).trans (le_max_left _ _))
    have h3 : c₁ ≤ c₁ * log2 (log2 (n : ℝ)) ^ (γ - Real.log 2 ^ 2 * d * α) :=
      le_mul_of_one_le_right hc₁_pos.le hpow
    linarith
  · intro hlt
    have hrpow : Tendsto (fun n : ℕ ↦
        c₂ * log2 (log2 (n : ℝ)) ^ (γ - Real.log 2 ^ 2 * d * α)) atTop (𝓝 0) := by
      have h := ((tendsto_rpow_neg_atTop (by linarith : 0 < Real.log 2 ^ 2 * d * α - γ)).comp
          hlog2_n_top).const_mul c₂
      rw [mul_zero] at h
      refine h.congr fun n ↦ ?_
      dsimp only [Function.comp_apply]; congr 2; ring
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrpow ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn1
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      rw [bradleyWeightIterLog_def]
      exact div_nonneg (mul_nonneg (sq_nonneg _)
        (Real.rpow_nonneg (le_trans zero_le_one (log2Vee2_ge_one _)) _)) hn_pos.le
    · filter_upwards [hev_sand] with n hn
      exact hn.2

/-- Erratum disproof for the threshold $\gamma / \alpha < d$ imported into Remark 2.7(ii)
(`n4.tex:753–754`): for $d = 1$, $\alpha = 1$, $\gamma = 3 / 5$, we have $\gamma < d\alpha$ yet
Bradley's `(1.5)` sum criterion fails under $\log = \log_2$. -/
theorem erratum_remark_2_7_threshold_false :
    let d : ℝ := 1
    let α : ℝ := 1
    let γ : ℝ := 3 / 5
    0 < d ∧ 0 < α ∧ 0 < γ ∧ γ < d * α ∧
      ¬ Tendsto (fun n : ℕ ↦ bradleyWeightIterLog γ (bradleySumArg d (tauIterLog α) n) / (n : ℝ))
          atTop (𝓝 0) := by
  have hlog2_le : Real.log 2 ≤ 3 / 4 := log_two_le_34
  have hlog2_nn : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [remark_2_7_threshold_o_n_iff (by norm_num) (by norm_num) (by norm_num)]
  nlinarith

end Remark25And27

end Papers.arxiv_2609_04638
