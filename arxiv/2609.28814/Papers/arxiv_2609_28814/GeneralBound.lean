module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Víctor J. Maciá, "Wiman-Valiron
   inequalities in the unit disk outside sets of finite logarithmic measure", arXiv:2609.28814
   (v3), https://arxiv.org/abs/2609.28814v3. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2609_28814.GrowthLemma
public import Papers.arxiv_2609_28814.Khinchin

import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Admissible Auxiliary Functions and the General Wiman-Valiron Bound

This module formalizes Section 3 of Víctor J. Maciá's paper
*"Wiman-Valiron inequalities in the unit disk outside sets of finite logarithmic measure"*
(`arXiv:2609.28814v3`):

1. **Threshold monotonicity** (`def:admissible`, L392): `IsAdmissibleAux.mono_threshold`.
2. **Admissibility of iterated-logarithm products** (`lem:iterated_admissible`,
   `eq:auxiliary_logarithms`, L397–439): `isAdmissibleAux_iteratedLogAux` showing that
   `iteratedLogAux n δ` is admissible with `K = 2` for every `n ≥ 2` and `δ > 0`.
3. **Growth estimates for `W(y) = √y * L(y)`** (`lem:L_growth`, `eq:W_bounds`, L441–458):
   `admissibleWeight`, `monotoneOn_admissibleWeight`, `admissibleWeight_mul_three_le`,
   `log_admissibleWeight_isBigO`, `log_admissibleWeight_isLittleO`.
4. **Variance bound in logarithmic coordinates** (`lem:variance_bound_before_main`,
   `eq:variance_bound_inlemma`, L460–487): `variance_bound_before_main`.
5. **General Wiman-Valiron inequality** (`thm:general_L`, `eq:general_L_result`, L490–541):
   `general_L_bound` and `exists_const_general_L_bound`.

## Source correspondence

- Section 3 (`def:admissible`, L392): `IsAdmissibleAux.mono_threshold`.
- Lemma `lem:iterated_admissible` (`eq:auxiliary_logarithms`, `eq:reciprocal_integral`,
  L397–439): `isAdmissibleAux_iteratedLogAux`, `exists_isAdmissibleAux_iteratedLogAux_ge`.
- Lemma `lem:L_growth` (`eq:W_bounds`, L441–458): `admissibleWeight`, `admissibleWeight_def`,
  `admissibleWeight_apply`, `monotoneOn_admissibleWeight`, `admissibleWeight_mul_three_le`,
  `log_admissibleWeight_isBigO`, `log_admissibleWeight_isLittleO`.
- Lemma `lem:variance_bound_before_main` (`eq:variance_bound_inlemma`, L460–487):
  `variance_bound_before_main`.
- Theorem `thm:general_L` (`eq:general_L_result`, `eq:measure_transfer`, `eq:before_absorption`,
  L490–541): `general_L_bound`, `exists_const_general_L_bound`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped Asymptotics ENNReal NNReal Real

namespace Papers.arxiv_2609_28814

/-! ### 1. Threshold monotonicity and admissibility (`lem:iterated_admissible`) -/

section IteratedAdmissible

/-- Threshold monotonicity (`def:admissible`): if `L` is admissible on `[y₀, ∞)` with constant `K`
and `y₀ ≤ y₀'`, then `L` is also admissible on `[y₀', ∞)` with constant `K`. -/
theorem IsAdmissibleAux.mono_threshold {L : ℝ → ℝ} {y₀ y₀' K : ℝ}
    (hL : IsAdmissibleAux L y₀ K) (hy : y₀ ≤ y₀') :
    IsAdmissibleAux L y₀' K where
  one_lt_y₀ := hL.one_lt_y₀.trans_le hy
  one_le_K := hL.one_le_K
  continuousOn_L := hL.continuousOn_L.mono (Set.Ici_subset_Ici.mpr hy)
  monotoneOn_L := hL.monotoneOn_L.mono (Set.Ici_subset_Ici.mpr hy)
  one_le_L := fun _ hy' ↦ hL.one_le_L (hy.trans hy')
  integrableOn_inv := hL.integrableOn_inv.mono_set (Set.Ioi_subset_Ioi hy)
  composition_le := fun _ hy' ↦ hL.composition_le (hy.trans hy')

private lemma one_lt_iteratedExp_one_of_pos {k : ℕ} (hk : 0 < k) :
    (1 : ℝ) < Real.iteratedExp k 1 := by
  have h1 : (1 : ℝ) < Real.iteratedExp 1 1 := by
    simp [Real.iteratedExp_zero]
  exact h1.trans_le (Real.iteratedExp_le_of_le hk 1)

private lemma iteratedLog_le_log {j : ℕ} (hj : 1 ≤ j) {y : ℝ}
    (hy : Real.iteratedExp j 0 < y) : Real.iteratedLog j y ≤ Real.log y := by
  induction j with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp
    | succ k =>
      have hk1 : 1 ≤ k + 1 := by omega
      have hsub : Real.iteratedExp (k + 1) 0 < y :=
        (Real.iteratedExp_lt_iteratedExp_succ (k + 1) 0).trans hy
      have hpos : 0 < Real.iteratedLog (k + 1) y :=
        Real.iteratedLog_pos_of_iteratedExp_lt le_rfl hsub
      have hlog : Real.log (Real.iteratedLog (k + 1) y) ≤ Real.iteratedLog (k + 1) y :=
        (Real.log_le_sub_one_of_pos hpos).trans (by linarith)
      rw [Real.iteratedLog_succ]
      exact hlog.trans (ih hk1 hsub)

private lemma continuousOn_iteratedLogAux (n : ℕ) (δ : ℝ) :
    ContinuousOn (iteratedLogAux n δ) (Set.Ici (Real.iteratedExp (n - 1) 1)) := by
  have hsub : ∀ j ≤ n - 1,
      Set.Ici (Real.iteratedExp (n - 1) 1) ⊆ Set.Ioi (Real.iteratedExp j 0) := by
    intro j hj y hy
    have h1 : Real.iteratedExp j 0 ≤ Real.iteratedExp (n - 1) 0 :=
      Real.iteratedExp_le_of_le hj 0
    exact (h1.trans_lt (Real.iteratedExp_zero_lt_one (n - 1))).trans_le hy
  have hprod : ContinuousOn (fun y ↦ ∏ j ∈ Finset.Icc 1 (n - 2), Real.iteratedLog j y)
      (Set.Ici (Real.iteratedExp (n - 1) 1)) := by
    refine continuousOn_finsetProd _ fun j hj ↦ ?_
    have hj_le : j ≤ n - 1 := by rw [Finset.mem_Icc] at hj; omega
    exact (Real.contDiffOn_iteratedLog (n := 0) j).continuousOn.mono (hsub j hj_le)
  have hpow : ContinuousOn (fun y ↦ (Real.iteratedLog (n - 1) y) ^ (1 + δ))
      (Set.Ici (Real.iteratedExp (n - 1) 1)) := by
    refine ((Real.contDiffOn_iteratedLog (n := 0) (n - 1)).continuousOn.mono
      (hsub (n - 1) le_rfl)).rpow_const fun y hy ↦ Or.inl ?_
    exact (Real.iteratedLog_pos le_rfl hy).ne'
  exact (hprod.mul hpow).congr fun y _ ↦ iteratedLogAux_def n δ y

private lemma monotoneOn_iteratedLogAux (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    MonotoneOn (iteratedLogAux n δ) (Set.Ici (Real.iteratedExp (n - 1) 1)) := by
  intro x hx y hy hxy
  have hx_lt : ∀ j ≤ n - 1, Real.iteratedExp j 0 < x := fun j hj ↦
    ((Real.iteratedExp_le_of_le hj 0).trans_lt (Real.iteratedExp_zero_lt_one (n - 1))).trans_le hx
  have hy_lt : ∀ j ≤ n - 1, Real.iteratedExp j 0 < y := fun j hj ↦
    ((Real.iteratedExp_le_of_le hj 0).trans_lt (Real.iteratedExp_zero_lt_one (n - 1))).trans_le hy
  have hprod_nn : 0 ≤ ∏ j ∈ Finset.Icc 1 (n - 2), Real.iteratedLog j x :=
    Finset.prod_nonneg fun j hj ↦ by
      have hj_le : j ≤ n - 1 := by rw [Finset.mem_Icc] at hj; omega
      exact (Real.iteratedLog_pos hj_le hx).le
  have hprod_le : ∏ j ∈ Finset.Icc 1 (n - 2), Real.iteratedLog j x ≤
      ∏ j ∈ Finset.Icc 1 (n - 2), Real.iteratedLog j y := by
    refine Finset.prod_le_prod₀ (fun j hj ↦ ?_) (fun j hj ↦ ?_)
    · have hj_le : j ≤ n - 1 := by rw [Finset.mem_Icc] at hj; omega
      exact (Real.iteratedLog_pos hj_le hx).le
    · have hj_le : j ≤ n - 1 := by rw [Finset.mem_Icc] at hj; omega
      exact Real.monotoneOn_iteratedLog j (hx_lt j hj_le) (hy_lt j hj_le) hxy
  have hpow_nn : 0 ≤ (Real.iteratedLog (n - 1) x) ^ (1 + δ) :=
    Real.rpow_nonneg (Real.iteratedLog_pos le_rfl hx).le _
  have hpow_le : (Real.iteratedLog (n - 1) x) ^ (1 + δ) ≤
      (Real.iteratedLog (n - 1) y) ^ (1 + δ) := by
    refine Real.rpow_le_rpow (Real.iteratedLog_pos le_rfl hx).le ?_ (by linarith)
    exact Real.monotoneOn_iteratedLog (n - 1) (hx_lt (n - 1) le_rfl) (hy_lt (n - 1) le_rfl) hxy
  rw [iteratedLogAux_def, iteratedLogAux_def]
  exact mul_le_mul hprod_le hpow_le hpow_nn (hprod_nn.trans hprod_le)

private lemma one_le_iteratedLogAux (n : ℕ) {δ : ℝ} (hδ : 0 < δ) {y : ℝ}
    (hy : Real.iteratedExp (n - 1) 1 ≤ y) : 1 ≤ iteratedLogAux n δ y := by
  rw [iteratedLogAux_def]
  refine one_le_mul_of_one_le_of_one_le ?_ ?_
  · refine Finset.one_le_prod₀ fun j hj ↦ ?_
    have hj_le : j ≤ n - 1 := by rw [Finset.mem_Icc] at hj; omega
    exact Real.one_le_iteratedLog hj_le hy
  · exact Real.one_le_rpow (Real.one_le_iteratedLog le_rfl hy) (by linarith)

private lemma integrableOn_inv_mul_iteratedLogAux {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ : 0 < δ) :
    IntegrableOn (fun y : ℝ ↦ (y * iteratedLogAux n δ y)⁻¹)
      (Set.Ioi (Real.iteratedExp (n - 1) 1)) := by
  let Y₁ : ℝ := Real.iteratedExp (n - 1) 1
  let m : ℕ := n - 2
  have hm1 : m + 1 = n - 1 := by omega
  let g : ℝ → ℝ := fun y ↦ -(δ⁻¹) * (Real.iteratedLog (n - 1) y) ^ (-δ)
  have hderiv : ∀ y ∈ Set.Ici Y₁, HasDerivAt g ((y * iteratedLogAux n δ y)⁻¹) y := by
    intro y hy
    have hy_m : Real.iteratedExp m 0 < y := by
      have h1 : Real.iteratedExp m 0 ≤ Real.iteratedExp (n - 1) 0 :=
        Real.iteratedExp_le_of_le (by omega) 0
      exact (h1.trans_lt (Real.iteratedExp_zero_lt_one (n - 1))).trans_le hy
    have hd_log : HasDerivAt (Real.iteratedLog (n - 1))
        ((y * Real.iteratedLogProduct m y)⁻¹) y := by
      have h0 := Real.hasDerivAt_iteratedLog m hy_m
      rw [Real.prod_range_inv_iteratedLog_eq] at h0
      simpa [hm1] using h0
    have hu_pos : 0 < Real.iteratedLog (n - 1) y := Real.iteratedLog_pos le_rfl hy
    have hd_pow : HasDerivAt (fun u : ℝ ↦ u ^ (-δ))
        ((-δ) * (Real.iteratedLog (n - 1) y) ^ (-δ - 1)) (Real.iteratedLog (n - 1) y) :=
      Real.hasDerivAt_rpow_const (Or.inl hu_pos.ne')
    have hd_comp := (hd_pow.comp y hd_log).const_mul (-(δ⁻¹))
    refine hd_comp.congr_deriv ?_
    have hpow_inv : (Real.iteratedLog (n - 1) y) ^ (-δ - 1) =
        ((Real.iteratedLog (n - 1) y) ^ (1 + δ))⁻¹ := by
      rw [show -δ - 1 = -(1 + δ) by ring, Real.rpow_neg hu_pos.le]
    have hprod_eq : Real.iteratedLogProduct m y =
        ∏ j ∈ Finset.Icc 1 (n - 2), Real.iteratedLog j y := by
      rw [Real.iteratedLogProduct_def]
    calc -(δ⁻¹) * ((-δ) * (Real.iteratedLog (n - 1) y) ^ (-δ - 1) *
            (y * Real.iteratedLogProduct m y)⁻¹)
        = (δ⁻¹ * δ) * ((Real.iteratedLog (n - 1) y) ^ (1 + δ))⁻¹ *
            (y * ∏ j ∈ Finset.Icc 1 (n - 2), Real.iteratedLog j y)⁻¹ := by
          rw [hpow_inv, hprod_eq]; ring
      _ = (y * iteratedLogAux n δ y)⁻¹ := by
          rw [inv_mul_cancel₀ hδ.ne', one_mul, iteratedLogAux_def, mul_inv, mul_inv, mul_inv]
          ring
  have hg'_nonneg : ∀ y ∈ Set.Ioi Y₁, 0 ≤ (y * iteratedLogAux n δ y)⁻¹ := by
    intro y hy
    have hy_pos : 0 < y := (zero_lt_one.trans (one_lt_iteratedExp_one_of_pos (by omega))).trans hy
    have hL_pos : 0 < iteratedLogAux n δ y :=
      zero_lt_one.trans_le (one_le_iteratedLogAux n hδ hy.le)
    positivity
  have hg_lim : Tendsto g atTop (𝓝 0) := by
    have ht := (_root_.tendsto_rpow_neg_atTop hδ).comp (Real.tendsto_iteratedLog_atTop (n - 1))
    simpa [g] using ht.const_mul (-(δ⁻¹))
  exact MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' hderiv hg'_nonneg hg_lim

private lemma log_iteratedLogAux_isLittleO_log {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ : 0 < δ) :
    (fun y ↦ Real.log (iteratedLogAux n δ y)) =o[atTop] Real.log := by
  let Y₁ : ℝ := Real.iteratedExp (n - 1) 1
  let c : ℝ := (n - 2 : ℕ) + (1 + δ)
  have hlog_log : (fun y ↦ Real.log (Real.log y)) =o[atTop] Real.log :=
    Real.isLittleO_log_id_atTop.comp_tendsto Real.tendsto_log_atTop
  have hbound : (fun y ↦ Real.log (iteratedLogAux n δ y)) =O[atTop]
      (fun y ↦ Real.log (Real.log y)) := by
    refine Asymptotics.IsBigO.of_bound c ?_
    filter_upwards [eventually_ge_atTop Y₁] with y hy
    have hL_ge : 1 ≤ iteratedLogAux n δ y := one_le_iteratedLogAux n hδ hy
    have hlog_y_ge : 1 ≤ Real.log y := Real.one_le_iteratedLog (by omega : 1 ≤ n - 1) hy
    have hlog_y_pos : 0 < Real.log y := zero_lt_one.trans_le hlog_y_ge
    have hfac_le : ∀ j ∈ Finset.Icc 1 (n - 2), Real.iteratedLog j y ≤ Real.log y := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      have hj_lt : Real.iteratedExp j 0 < y :=
        ((Real.iteratedExp_le_of_le (by omega : j ≤ n - 1) 0).trans_lt
          (Real.iteratedExp_zero_lt_one (n - 1))).trans_le hy
      exact iteratedLog_le_log hj.1 hj_lt
    have hprod_le :
        ∏ j ∈ Finset.Icc 1 (n - 2), Real.iteratedLog j y ≤ (Real.log y) ^ (n - 2) := by
      calc ∏ j ∈ Finset.Icc 1 (n - 2), Real.iteratedLog j y
          ≤ ∏ _ ∈ Finset.Icc 1 (n - 2), Real.log y := by
            refine Finset.prod_le_prod₀ (fun j hj ↦ ?_) hfac_le
            rw [Finset.mem_Icc] at hj
            exact (Real.iteratedLog_pos (by omega) hy).le
        _ = (Real.log y) ^ (n - 2) := by simp
    have hlast_le : (Real.iteratedLog (n - 1) y) ^ (1 + δ) ≤ (Real.log y) ^ (1 + δ) := by
      refine Real.rpow_le_rpow (Real.iteratedLog_pos le_rfl hy).le ?_ (by linarith)
      exact iteratedLog_le_log (by omega : 1 ≤ n - 1)
        ((Real.iteratedExp_zero_lt_one (n - 1)).trans_le hy)
    have hL_le : iteratedLogAux n δ y ≤ (Real.log y) ^ c := by
      rw [iteratedLogAux_def, Real.rpow_add hlog_y_pos, Real.rpow_natCast]
      exact mul_le_mul hprod_le hlast_le (Real.rpow_nonneg (Real.iteratedLog_pos le_rfl hy).le _)
        (pow_nonneg hlog_y_pos.le _)
    have hlogL_nn : 0 ≤ Real.log (iteratedLogAux n δ y) := Real.log_nonneg hL_ge
    have hlogL_le : Real.log (iteratedLogAux n δ y) ≤ c * Real.log (Real.log y) := by
      calc Real.log (iteratedLogAux n δ y)
          ≤ Real.log ((Real.log y) ^ c) := Real.log_le_log (by positivity) hL_le
        _ = c * Real.log (Real.log y) := Real.log_rpow hlog_y_pos c
    have hloglog_nn : 0 ≤ Real.log (Real.log y) := Real.log_nonneg hlog_y_ge
    rw [Real.norm_of_nonneg hlogL_nn, Real.norm_of_nonneg hloglog_nn]
    exact hlogL_le
  exact hbound.trans_isLittleO hlog_log

private lemma iteratedLog_comp_iteratedLogAux_isEquivalent {n : ℕ} (hn : 2 ≤ n) {δ : ℝ}
    (hδ : 0 < δ) (j : ℕ) (hj : 1 ≤ j) :
    (fun y ↦ Real.iteratedLog j (2 * y * iteratedLogAux n δ y)) ~[atTop] Real.iteratedLog j := by
  let L := iteratedLogAux n δ
  let Y₁ : ℝ := Real.iteratedExp (n - 1) 1
  have h1 : (fun y ↦ Real.iteratedLog 1 (2 * y * L y)) ~[atTop] Real.iteratedLog 1 := by
    have hdiff : (fun y ↦ Real.log (2 * y * L y) - Real.log y) =o[atTop] Real.log := by
      have hsum : (fun y ↦ Real.log 2 + Real.log (L y)) =o[atTop] Real.log :=
        (Real.isLittleO_const_log_atTop (c := Real.log 2)).add
          (log_iteratedLogAux_isLittleO_log hn hδ)
      refine hsum.congr' ?_ EventuallyEq.rfl
      filter_upwards [eventually_ge_atTop Y₁] with y hy
      have hy_pos : 0 < y :=
        (zero_lt_one.trans (one_lt_iteratedExp_one_of_pos (by omega))).trans_le hy
      have hL_pos : 0 < L y := zero_lt_one.trans_le (one_le_iteratedLogAux n hδ hy)
      rw [Real.log_mul (by positivity) hL_pos.ne', Real.log_mul (by norm_num) hy_pos.ne']
      ring
    exact hdiff.isEquivalent
  induction j with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => exact h1
    | succ k =>
      have hk1 : 1 ≤ k + 1 := by omega
      have ihk := ih hk1
      have hlim_v : Tendsto (Real.iteratedLog (k + 1)) atTop atTop :=
        Real.tendsto_iteratedLog_atTop (k + 1)
      have hlim_logv : Tendsto (Real.iteratedLog (k + 2)) atTop atTop :=
        Real.tendsto_iteratedLog_atTop (k + 2)
      have hnz : ∀ᶠ y in atTop, Real.iteratedLog (k + 1) y ≠ 0 :=
        (hlim_v.eventually_gt_atTop 0).mono fun _ hy ↦ hy.ne'
      have hratio : Tendsto
          (fun y ↦ Real.iteratedLog (k + 1) (2 * y * L y) / Real.iteratedLog (k + 1) y)
          atTop (𝓝 1) :=
        (Asymptotics.isEquivalent_iff_tendsto_one hnz).mp ihk
      have hlog_ratio : Tendsto
          (fun y ↦ Real.log (Real.iteratedLog (k + 1) (2 * y * L y) /
            Real.iteratedLog (k + 1) y)) atTop (𝓝 0) := by
        have hc := (Real.continuousAt_log one_ne_zero).tendsto.comp hratio
        simpa only [Function.comp_def, Real.log_one] using hc
      have hdiff_tendsto : Tendsto
          (fun y ↦ Real.iteratedLog (k + 2) (2 * y * L y) - Real.iteratedLog (k + 2) y)
          atTop (𝓝 0) := by
        refine hlog_ratio.congr' ?_
        filter_upwards [hlim_v.eventually_gt_atTop 0,
          hratio.eventually (eventually_gt_nhds (by norm_num : (1 / 2 : ℝ) < 1))]
          with y hy_v hy_r
        have hy_u : 0 < Real.iteratedLog (k + 1) (2 * y * L y) := by
          have hmul : 0 < (Real.iteratedLog (k + 1) (2 * y * L y) /
              Real.iteratedLog (k + 1) y) * Real.iteratedLog (k + 1) y :=
            mul_pos (by linarith) hy_v
          rwa [div_mul_cancel₀ _ hy_v.ne'] at hmul
        change Real.log (Real.iteratedLog (k + 1) (2 * y * L y) /
            Real.iteratedLog (k + 1) y) =
          Real.iteratedLog (k + 2) (2 * y * L y) - Real.iteratedLog (k + 2) y
        exact Real.log_div hy_u.ne' hy_v.ne'
      have hdiv_zero : Tendsto
          (fun y ↦ (Real.iteratedLog (k + 2) (2 * y * L y) - Real.iteratedLog (k + 2) y) /
            Real.iteratedLog (k + 2) y) atTop (𝓝 0) :=
        hdiff_tendsto.div_atTop hlim_logv
      refine Asymptotics.isLittleO_of_tendsto' ?_ hdiv_zero
      filter_upwards [hlim_logv.eventually_gt_atTop 0] with y hy hzero
      exact absurd hzero hy.ne'

private lemma eventually_iteratedLogAux_composition_le {n : ℕ} (hn : 2 ≤ n) {δ : ℝ}
    (hδ : 0 < δ) :
    ∀ᶠ y in atTop,
      iteratedLogAux n δ (2 * y * iteratedLogAux n δ y) ≤ 2 * iteratedLogAux n δ y := by
  let L := iteratedLogAux n δ
  let Y₁ : ℝ := Real.iteratedExp (n - 1) 1
  have hratio : ∀ j : ℕ, 1 ≤ j →
      Tendsto (fun y ↦ Real.iteratedLog j (2 * y * L y) / Real.iteratedLog j y) atTop (𝓝 1) := by
    intro j hj
    have hnz : ∀ᶠ y in atTop, Real.iteratedLog j y ≠ 0 :=
      ((Real.tendsto_iteratedLog_atTop j).eventually_gt_atTop 0).mono fun _ hy ↦ hy.ne'
    exact (Asymptotics.isEquivalent_iff_tendsto_one hnz).mp
      (iteratedLog_comp_iteratedLogAux_isEquivalent hn hδ j hj)
  have hprod_lim : Tendsto
      (fun y ↦ ∏ j ∈ Finset.Icc 1 (n - 2),
        (Real.iteratedLog j (2 * y * L y) / Real.iteratedLog j y))
      atTop (𝓝 1) := by
    simpa using tendsto_finsetProd (Finset.Icc 1 (n - 2)) fun j hj ↦
      hratio j (Finset.mem_Icc.mp hj).1
  have hlast_lim : Tendsto
      (fun y ↦ (Real.iteratedLog (n - 1) (2 * y * L y) / Real.iteratedLog (n - 1) y) ^ (1 + δ))
      atTop (𝓝 1) := by
    have hlim := hratio (n - 1) (by omega)
    have hc : ContinuousAt (fun x : ℝ ↦ x ^ (1 + δ)) 1 :=
      Real.continuousAt_rpow_const 1 (1 + δ) (Or.inl one_ne_zero)
    simpa only [Function.comp_def, Real.one_rpow] using hc.tendsto.comp hlim
  have hL_lim : Tendsto (fun y ↦ L (2 * y * L y) / L y) atTop (𝓝 1) := by
    have hmul_lim : Tendsto (fun y ↦
        (∏ j ∈ Finset.Icc 1 (n - 2),
          (Real.iteratedLog j (2 * y * L y) / Real.iteratedLog j y)) *
        (Real.iteratedLog (n - 1) (2 * y * L y) / Real.iteratedLog (n - 1) y) ^ (1 + δ))
        atTop (𝓝 1) := by
      simpa only [mul_one] using hprod_lim.mul hlast_lim
    refine hmul_lim.congr' ?_
    filter_upwards [eventually_ge_atTop Y₁,
      (hratio (n - 1) (by omega)).eventually (eventually_gt_nhds (by norm_num : (1 / 2 : ℝ) < 1))]
      with y hy hy_r
    have hpos_last : 0 ≤ Real.iteratedLog (n - 1) y :=
      (Real.iteratedLog_pos le_rfl hy).le
    have hpos_num : 0 ≤ Real.iteratedLog (n - 1) (2 * y * L y) := by
      have hpos_v : 0 < Real.iteratedLog (n - 1) y := Real.iteratedLog_pos le_rfl hy
      have hmul : 0 < (Real.iteratedLog (n - 1) (2 * y * L y) /
          Real.iteratedLog (n - 1) y) * Real.iteratedLog (n - 1) y :=
        mul_pos (by linarith) hpos_v
      rw [div_mul_cancel₀ _ hpos_v.ne'] at hmul
      exact hmul.le
    rw [Finset.prod_div_distrib, Real.div_rpow hpos_num hpos_last (1 + δ)]
    simp only [L, iteratedLogAux_def]
    ring
  filter_upwards [eventually_ge_atTop Y₁,
    hL_lim.eventually (eventually_le_nhds (by norm_num : (1 : ℝ) < 2))] with y hy hle
  have hL_pos : 0 < L y := zero_lt_one.trans_le (one_le_iteratedLogAux n hδ hy)
  exact (div_le_iff₀ hL_pos).mp hle

/-- **Lemma `lem:iterated_admissible` (`eq:auxiliary_logarithms`)**: for every `n ≥ 2` and
`δ > 0`, `iteratedLogAux n δ` is admissible with constant `K = 2` on `[y₀, ∞)` for some `y₀ > 1`.
-/
theorem isAdmissibleAux_iteratedLogAux {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ : 0 < δ) :
    ∃ y₀ : ℝ, IsAdmissibleAux (iteratedLogAux n δ) y₀ 2 := by
  let Y₁ : ℝ := Real.iteratedExp (n - 1) 1
  obtain ⟨Y₂, hY₂⟩ := eventually_atTop.mp (eventually_iteratedLogAux_composition_le hn hδ)
  let y₀ : ℝ := max Y₁ Y₂
  have hy₁ : Y₁ ≤ y₀ := le_max_left Y₁ Y₂
  refine ⟨y₀, {
    one_lt_y₀ := (one_lt_iteratedExp_one_of_pos (by omega)).trans_le hy₁
    one_le_K := by norm_num
    continuousOn_L := (continuousOn_iteratedLogAux n δ).mono (Set.Ici_subset_Ici.mpr hy₁)
    monotoneOn_L := (monotoneOn_iteratedLogAux n hδ).mono (Set.Ici_subset_Ici.mpr hy₁)
    one_le_L := fun _ hy ↦ one_le_iteratedLogAux n hδ (hy₁.trans hy)
    integrableOn_inv := (integrableOn_inv_mul_iteratedLogAux hn hδ).mono_set
      (Set.Ioi_subset_Ioi hy₁)
    composition_le := fun _ hy ↦ hY₂ _ ((le_max_right Y₁ Y₂).trans hy)
  }⟩

/-- Threshold-explicit corollary of `isAdmissibleAux_iteratedLogAux`: the threshold `y₀` may be
chosen at least any prescribed real `Y`. -/
theorem exists_isAdmissibleAux_iteratedLogAux_ge {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ : 0 < δ)
    (Y : ℝ) : ∃ y₀ ≥ Y, IsAdmissibleAux (iteratedLogAux n δ) y₀ 2 := by
  obtain ⟨y₁, hy₁⟩ := isAdmissibleAux_iteratedLogAux hn hδ
  exact ⟨max y₁ Y, le_max_right y₁ Y, hy₁.mono_threshold (le_max_left y₁ Y)⟩

end IteratedAdmissible

/-! ### 2. Growth properties of `W(y) = √y * L(y)` (`lem:L_growth`, `eq:W_bounds`) -/

section GrowthBounds

/-- Auxiliary weight `W(y) = √y * L(y)` associated to an admissible function `L` (`lem:L_growth`).
-/
noncomputable def admissibleWeight (L : ℝ → ℝ) (y : ℝ) : ℝ :=
  Real.sqrt y * L y

/-- Unapplied definitional formula for `admissibleWeight`. -/
theorem admissibleWeight_def (L : ℝ → ℝ) :
    admissibleWeight L = fun y ↦ Real.sqrt y * L y := (rfl)

/-- Evaluation formula for `admissibleWeight`. -/
@[simp, grind =]
theorem admissibleWeight_apply (L : ℝ → ℝ) (y : ℝ) :
    admissibleWeight L y = Real.sqrt y * L y := (rfl)

/-- Positivity of `admissibleWeight L y` for `y ≥ y₀`. -/
theorem admissibleWeight_pos {L : ℝ → ℝ} {y₀ K y : ℝ}
    (hL : IsAdmissibleAux L y₀ K) (hy : y₀ ≤ y) : 0 < admissibleWeight L y := by
  rw [admissibleWeight_apply]
  have hy_pos : 0 < y := (zero_lt_one.trans hL.one_lt_y₀).trans_le hy
  exact mul_pos (Real.sqrt_pos.mpr hy_pos) (zero_lt_one.trans_le (hL.one_le_L hy))

/-- Lower bound `1 ≤ admissibleWeight L y` for `y ≥ y₀`. -/
theorem one_le_admissibleWeight {L : ℝ → ℝ} {y₀ K y : ℝ}
    (hL : IsAdmissibleAux L y₀ K) (hy : y₀ ≤ y) : 1 ≤ admissibleWeight L y := by
  rw [admissibleWeight_apply]
  have h1 : (1 : ℝ) ≤ Real.sqrt y := Real.one_le_sqrt.mpr (hL.one_lt_y₀.le.trans hy)
  exact one_le_mul_of_one_le_of_one_le h1 (hL.one_le_L hy)

/-- Monotonicity of `admissibleWeight L` on `[y₀, ∞)` (`lem:L_growth`). -/
theorem monotoneOn_admissibleWeight {L : ℝ → ℝ} {y₀ K : ℝ} (hL : IsAdmissibleAux L y₀ K) :
    MonotoneOn (admissibleWeight L) (Set.Ici y₀) := by
  intro x hx y hy hxy
  rw [admissibleWeight_apply, admissibleWeight_apply]
  exact mul_le_mul (Real.sqrt_le_sqrt hxy) (hL.monotoneOn_L hx hy hxy)
    (zero_le_one.trans (hL.one_le_L hx)) (Real.sqrt_nonneg y)

private lemma mul_two_le_of_admissible {L : ℝ → ℝ} {y₀ K y : ℝ}
    (hL : IsAdmissibleAux L y₀ K) (hy : y₀ ≤ y) : L (2 * y) ≤ K * L y := by
  have hy_pos : 0 < y := (zero_lt_one.trans hL.one_lt_y₀).trans_le hy
  have hL_ge : 1 ≤ L y := hL.one_le_L hy
  have h2y_ge : y₀ ≤ 2 * y := by linarith
  have h2y_le : 2 * y ≤ 2 * y * L y := le_mul_of_one_le_right (by linarith) hL_ge
  exact (hL.monotoneOn_L h2y_ge (h2y_ge.trans h2y_le) h2y_le).trans (hL.composition_le hy)

/-- Doubling/tripling growth bound `W(3y) ≤ √3 * K² * W(y)` for `y ≥ y₀` (`eq:W_bounds` part 1).
-/
theorem admissibleWeight_mul_three_le {L : ℝ → ℝ} {y₀ K y : ℝ}
    (hL : IsAdmissibleAux L y₀ K) (hy : y₀ ≤ y) :
    admissibleWeight L (3 * y) ≤ Real.sqrt 3 * K ^ 2 * admissibleWeight L y := by
  have hy_pos : 0 < y := (zero_lt_one.trans hL.one_lt_y₀).trans_le hy
  have h2y_ge : y₀ ≤ 2 * y := by linarith
  have h3y_ge : y₀ ≤ 3 * y := by linarith
  have h4y_ge : y₀ ≤ 4 * y := by linarith
  have hL3 : L (3 * y) ≤ K ^ 2 * L y := by
    calc L (3 * y) ≤ L (4 * y) := hL.monotoneOn_L h3y_ge h4y_ge (by linarith)
      _ = L (2 * (2 * y)) := by ring_nf
      _ ≤ K * L (2 * y) := mul_two_le_of_admissible hL h2y_ge
      _ ≤ K * (K * L y) := mul_le_mul_of_nonneg_left (mul_two_le_of_admissible hL hy)
            (zero_le_one.trans hL.one_le_K)
      _ = K ^ 2 * L y := by ring
  rw [admissibleWeight_apply, admissibleWeight_apply, Real.sqrt_mul (by norm_num)]
  calc Real.sqrt 3 * Real.sqrt y * L (3 * y)
      ≤ Real.sqrt 3 * Real.sqrt y * (K ^ 2 * L y) :=
        mul_le_mul_of_nonneg_left hL3 (mul_nonneg (Real.sqrt_nonneg 3) (Real.sqrt_nonneg y))
    _ = Real.sqrt 3 * K ^ 2 * (Real.sqrt y * L y) := by ring

private lemma mul_two_pow_le_of_admissible {L : ℝ → ℝ} {y₀ K : ℝ}
    (hL : IsAdmissibleAux L y₀ K) (m : ℕ) : L ((2 : ℝ) ^ m * y₀) ≤ K ^ m * L y₀ := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hy_ge : y₀ ≤ (2 : ℝ) ^ m * y₀ := by
      have hp : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
      exact le_mul_of_one_le_left (zero_lt_one.trans hL.one_lt_y₀).le hp
    calc L ((2 : ℝ) ^ (m + 1) * y₀)
        = L (2 * ((2 : ℝ) ^ m * y₀)) := by ring_nf
      _ ≤ K * L ((2 : ℝ) ^ m * y₀) := mul_two_le_of_admissible hL hy_ge
      _ ≤ K * (K ^ m * L y₀) := mul_le_mul_of_nonneg_left ih (zero_le_one.trans hL.one_le_K)
      _ = K ^ (m + 1) * L y₀ := by ring

/-- Logarithmic big-O estimate `log (W y) =O[atTop] log y` (`eq:W_bounds` part 2). -/
theorem log_admissibleWeight_isBigO {L : ℝ → ℝ} {y₀ K : ℝ} (hL : IsAdmissibleAux L y₀ K) :
    (fun y ↦ Real.log (admissibleWeight L y)) =O[atTop] Real.log := by
  have hy₀_pos : 0 < y₀ := zero_lt_one.trans hL.one_lt_y₀
  have hK_pos : 0 < K := zero_lt_one.trans_le hL.one_le_K
  have hLy₀_pos : 0 < L y₀ := zero_lt_one.trans_le (hL.one_le_L le_rfl)
  have hlog_L : (fun y ↦ Real.log (L y)) =O[atTop] Real.log := by
    let C : ℝ := Real.log K / Real.log 2 + Real.log K + Real.log (L y₀)
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [eventually_ge_atTop (max y₀ (Real.exp 1))] with y hy
    have hy₀_le : y₀ ≤ y := (le_max_left y₀ (Real.exp 1)).trans hy
    have hexp_le : Real.exp 1 ≤ y := (le_max_right y₀ (Real.exp 1)).trans hy
    have hy_pos : 0 < y := hy₀_pos.trans_le hy₀_le
    have hlog_y_ge : 1 ≤ Real.log y := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hexp_le
    have hx_nn : 0 ≤ Real.log (y / y₀) / Real.log 2 := by
      refine div_nonneg (Real.log_nonneg ((one_le_div hy₀_pos).mpr hy₀_le)) ?_
      exact (Real.log_pos (by norm_num)).le
    let m : ℕ := Nat.floor (Real.log (y / y₀) / Real.log 2) + 1
    have hm_gt : Real.log (y / y₀) / Real.log 2 < m := by
      simpa [m] using Nat.lt_floor_add_one (Real.log (y / y₀) / Real.log 2)
    have hm_le : (m : ℝ) ≤ Real.log (y / y₀) / Real.log 2 + 1 := by
      simpa [m] using add_le_add_right (Nat.floor_le hx_nn) 1
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hy_lt : y < (2 : ℝ) ^ m * y₀ := by
      rw [← div_lt_iff₀ hy₀_pos]
      have h1' : Real.log (y / y₀) < (m : ℝ) * Real.log 2 := (div_lt_iff₀ hlog2_pos).mp hm_gt
      rw [← Real.log_pow] at h1'
      exact (Real.log_lt_log_iff (div_pos hy_pos hy₀_pos) (pow_pos (by norm_num) m)).mp h1'
    have h2my_ge : y₀ ≤ (2 : ℝ) ^ m * y₀ :=
      le_mul_of_one_le_left hy₀_pos.le (one_le_pow₀ (by norm_num))
    have hLy_le : L y ≤ K ^ m * L y₀ :=
      (hL.monotoneOn_L hy₀_le h2my_ge hy_lt.le).trans (mul_two_pow_le_of_admissible hL m)
    have hlogLy_nn : 0 ≤ Real.log (L y) := Real.log_nonneg (hL.one_le_L hy₀_le)
    have hlogK_nn : 0 ≤ Real.log K := Real.log_nonneg hL.one_le_K
    have hlogy₀_pos : 0 < Real.log y₀ := Real.log_pos hL.one_lt_y₀
    have hlogLy_le : Real.log (L y) ≤ C * Real.log y := by
      calc Real.log (L y)
          ≤ Real.log (K ^ m * L y₀) :=
            Real.log_le_log (zero_lt_one.trans_le (hL.one_le_L hy₀_le)) hLy_le
        _ = (m : ℝ) * Real.log K + Real.log (L y₀) := by
            rw [Real.log_mul (pow_pos hK_pos m).ne' hLy₀_pos.ne', Real.log_pow]
        _ ≤ (Real.log (y / y₀) / Real.log 2 + 1) * Real.log K + Real.log (L y₀) := by gcongr
        _ = (Real.log y - Real.log y₀) / Real.log 2 * Real.log K +
              Real.log K + Real.log (L y₀) := by
            rw [Real.log_div hy_pos.ne' hy₀_pos.ne']; ring
        _ ≤ (Real.log y / Real.log 2) * Real.log K + (Real.log K + Real.log (L y₀)) := by
            have hsub : Real.log y - Real.log y₀ ≤ Real.log y := by linarith
            have hdiv : (Real.log y - Real.log y₀) / Real.log 2 ≤ Real.log y / Real.log 2 :=
              div_le_div_of_nonneg_right hsub hlog2_pos.le
            linarith [mul_le_mul_of_nonneg_right hdiv hlogK_nn]
        _ ≤ (Real.log K / Real.log 2) * Real.log y +
              (Real.log K + Real.log (L y₀)) * Real.log y := by
            have hconst : Real.log K + Real.log (L y₀) ≤
                (Real.log K + Real.log (L y₀)) * Real.log y :=
              le_mul_of_one_le_right (add_nonneg hlogK_nn (Real.log_nonneg (hL.one_le_L le_rfl)))
                hlog_y_ge
            linarith [show (Real.log y / Real.log 2) * Real.log K =
              (Real.log K / Real.log 2) * Real.log y by ring]
        _ = C * Real.log y := by ring
    rw [Real.norm_of_nonneg hlogLy_nn, Real.norm_of_nonneg (by positivity)]
    exact hlogLy_le
  have hlog_sqrt : (fun y ↦ Real.log (Real.sqrt y)) =O[atTop] Real.log := by
    have h0 : (fun y : ℝ ↦ (1 / 2 : ℝ) * Real.log y) =O[atTop] Real.log :=
      (Asymptotics.isBigO_refl Real.log atTop).const_mul_left (1 / 2)
    refine h0.congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    rw [Real.log_sqrt hy.le, one_div, div_eq_inv_mul]
  have hsum := hlog_sqrt.add hlog_L
  refine hsum.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop y₀] with y hy
  have hy_pos : 0 < y := hy₀_pos.trans_le hy
  have hL_pos : 0 < L y := zero_lt_one.trans_le (hL.one_le_L hy)
  rw [admissibleWeight_apply, Real.log_mul (Real.sqrt_pos.mpr hy_pos).ne' hL_pos.ne']

/-- Logarithmic little-o estimate `log (W y) =o[atTop] y` (`eq:W_bounds` part 3). -/
theorem log_admissibleWeight_isLittleO {L : ℝ → ℝ} {y₀ K : ℝ} (hL : IsAdmissibleAux L y₀ K) :
    (fun y ↦ Real.log (admissibleWeight L y)) =o[atTop] id :=
  (log_admissibleWeight_isBigO hL).trans_isLittleO Real.isLittleO_log_id_atTop

end GrowthBounds

/-! ### 3. Variance bound in logarithmic coordinates (`lem:variance_bound_before_main`) -/

section VarianceBound

/-- Nonnegativity and realness of Taylor coefficients of `coeffMajorant f`. -/
theorem coeffMajorant_taylorCoeffAtZero_nonneg {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1)) :
    ∀ k : ℕ, 0 ≤ (taylorCoeffAtZero (coeffMajorant f) k).re ∧
      (taylorCoeffAtZero (coeffMajorant f) k).im = 0 := fun k ↦ by
  rw [taylorCoeffAtZero_coeffMajorant hf k]
  exact ⟨norm_nonneg _, Complex.ofReal_im _⟩

/-- When `f` is unbounded on `Metric.ball 0 1`, `coeffMajorant f` has at least one nonzero Taylor
coefficient at `0`. -/
theorem exists_ne_zero_taylorCoeffAtZero_coeffMajorant {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hub : ¬ BddAbove ((fun z ↦ ‖f z‖) '' Metric.ball (0 : ℂ) 1)) :
    ∃ k : ℕ, taylorCoeffAtZero (coeffMajorant f) k ≠ 0 := by
  obtain ⟨j, _, _, hj, _⟩ := exists_two_ne_zero_taylorCoeffAtZero hf hub
  refine ⟨j, ?_⟩
  rw [taylorCoeffAtZero_coeffMajorant hf j, Complex.ofReal_ne_zero]
  exact norm_ne_zero_iff.mpr hj

/-- Unboundedness of `f` on `Metric.ball 0 1` transfers to `coeffMajorant f`. -/
theorem not_bddAbove_coeffMajorant {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hub : ¬ BddAbove ((fun z ↦ ‖f z‖) '' Metric.ball (0 : ℂ) 1)) :
    ¬ BddAbove ((fun z ↦ ‖coeffMajorant f z‖) '' Metric.ball (0 : ℂ) 1) := by
  intro ⟨M, hM⟩
  have hle : ∀ᶠ t : ℝ in 𝓝[<] (1 : ℝ), (coeffMajorant f (t : ℂ)).re ≤ M := by
    filter_upwards [Ico_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht
    have hmem : (t : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg ht.1]
      exact ht.2
    rw [← norm_coeffMajorant_ofReal ht.1]
    exact hM ⟨(t : ℂ), hmem, rfl⟩
  obtain ⟨t, ht⟩ :=
    (hle.and ((tendsto_coeffMajorant_atTop hf hub).eventually (eventually_gt_atTop M))).exists
  linarith [ht.1, ht.2]

/-- **Lemma `lem:variance_bound_before_main` (`eq:variance_bound_inlemma`)**: for an unbounded
analytic function `f` on `D` and an admissible auxiliary function `L`, there exist `x₀` and a
measurable set `B ⊆ [x₀, ∞)` of finite Lebesgue measure such that outside `B`, `y₀ ≤ H(x)` and
`σ_{f_+}(e^{-e^{-x}}) ≤ √(2K) * e^x * W(H(x))`. -/
theorem variance_bound_before_main {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hub : ¬ BddAbove ((fun z ↦ ‖f z‖) '' Metric.ball (0 : ℂ) 1))
    {L : ℝ → ℝ} {y₀ K : ℝ} (hL : IsAdmissibleAux L y₀ K) :
    ∃ (x₀ : ℝ) (B : Set ℝ),
      MeasurableSet B ∧ B ⊆ Set.Ici x₀ ∧ volume B < ⊤ ∧
      ∀ x ∈ Set.Ici x₀ \ B,
        y₀ ≤ fulcrum (coeffMajorant f) (-Real.exp (-x)) ∧
          Real.sqrt (khinchinVar (coeffMajorant f)
            (differentiableOn_coeffMajorant hf)
            (coeffMajorant_taylorCoeffAtZero_nonneg hf)
            (exists_ne_zero_taylorCoeffAtZero_coeffMajorant hf hub)
            (Real.exp (-Real.exp (-x))) (Real.exp_pos _)
            (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (Real.exp_pos _)))) ≤
            Real.sqrt (2 * K) * Real.exp x *
              admissibleWeight L (fulcrum (coeffMajorant f) (-Real.exp (-x))) := by
  let g := coeffMajorant f
  have hf_g : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1) := differentiableOn_coeffMajorant hf
  have hnn_g := coeffMajorant_taylorCoeffAtZero_nonneg hf
  have hne_g := exists_ne_zero_taylorCoeffAtZero_coeffMajorant hf hub
  have hub_g := not_bddAbove_coeffMajorant hf hub
  let ψ : ℝ → ℝ := fun y ↦ y * L y
  have hψ_cont : ContinuousOn ψ (Set.Ici y₀) := continuousOn_id.mul hL.continuousOn_L
  have hψ_pos : ∀ y ∈ Set.Ici y₀, 0 < ψ y := fun y hy ↦
    mul_pos ((zero_lt_one.trans hL.one_lt_y₀).trans_le hy) (zero_lt_one.trans_le (hL.one_le_L hy))
  have hψ_mono : MonotoneOn ψ (Set.Ici y₀) := by
    intro a ha b hb hab
    exact mul_le_mul hab (hL.monotoneOn_L ha hb hab) (zero_le_one.trans (hL.one_le_L ha))
      ((zero_lt_one.trans hL.one_lt_y₀).le.trans hb)
  obtain ⟨x₀, B, hB_meas, hB_sub, hB_fin, _, hge_y₀, hbound⟩ :=
    boundary_calculus_bound (s₀ := (-1 : ℝ)) (by norm_num)
      ((contDiffOn_fulcrum hf_g hnn_g hne_g).mono fun _ hs ↦ hs.2)
      (fun _ hs ↦ deriv_fulcrum_nonneg hf_g hnn_g hne_g hs.2)
      (fun _ hs ↦ iteratedDeriv_two_fulcrum_nonneg hf_g hnn_g hne_g hs.2)
      (tendsto_fulcrum_atTop hf_g hnn_g hub_g)
      hψ_cont hψ_pos hL.integrableOn_inv hψ_cont hψ_pos hψ_mono hL.integrableOn_inv
  refine ⟨x₀, B, hB_meas, hB_sub, hB_fin, ?_⟩
  rintro x ⟨hx, hxB⟩
  have hy₀H : y₀ ≤ fulcrum g (-Real.exp (-x)) := hge_y₀ x hx
  refine ⟨hy₀H, ?_⟩
  set H : ℝ := fulcrum g (-Real.exp (-x))
  have hH_pos : 0 < H := (zero_lt_one.trans hL.one_lt_y₀).trans_le hy₀H
  have hLH_ge : 1 ≤ L H := hL.one_le_L hy₀H
  have hH_le_ψ : H ≤ ψ H := le_mul_of_one_le_right hH_pos.le hLH_ge
  have h2ψ_ge : y₀ ≤ 2 * ψ H := by linarith
  have hsum_ge : y₀ ≤ H + ψ H := by linarith [hψ_pos H hy₀H]
  have hd2 := hbound x ⟨hx, hxB⟩
  rw [iteratedDeriv_two_fulcrum_eq hf_g hnn_g hne_g (neg_lt_zero.mpr (Real.exp_pos (-x)))] at hd2
  have hψ_comp : ψ (H + ψ H) ≤ 2 * K * (admissibleWeight L H) ^ 2 := by
    calc ψ (H + ψ H) ≤ ψ (2 * ψ H) := hψ_mono hsum_ge h2ψ_ge (by linarith)
      _ = 2 * H * L H * L (2 * H * L H) := by simp [ψ, mul_assoc]
      _ ≤ 2 * H * L H * (K * L H) :=
          mul_le_mul_of_nonneg_left (hL.composition_le hy₀H) (by positivity)
      _ = 2 * K * (Real.sqrt H * L H) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hH_pos.le]; ring
      _ = 2 * K * (admissibleWeight L H) ^ 2 := by rw [admissibleWeight_apply]
  have hvar_le : khinchinVar g hf_g hnn_g hne_g (Real.exp (-Real.exp (-x))) (Real.exp_pos _)
        (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (Real.exp_pos _))) ≤
      (Real.sqrt (2 * K) * Real.exp x * admissibleWeight L H) ^ 2 := by
    have hmul : Real.exp (2 * x) * (Real.exp (-2 * x) *
        khinchinVar g hf_g hnn_g hne_g (Real.exp (-Real.exp (-x))) (Real.exp_pos _)
          (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (Real.exp_pos _)))) ≤
        Real.exp (2 * x) * (2 * K * (admissibleWeight L H) ^ 2) :=
      mul_le_mul_of_nonneg_left (hd2.trans hψ_comp) (Real.exp_pos _).le
    have hexp_cancel : Real.exp (2 * x) * Real.exp (-2 * x) = 1 := by
      rw [← Real.exp_add]; simp
    have hK_nn : 0 ≤ 2 * K := by linarith [hL.one_le_K]
    have hsq_rhs : Real.exp (2 * x) * (2 * K * (admissibleWeight L H) ^ 2) =
        (Real.sqrt (2 * K) * Real.exp x * admissibleWeight L H) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hK_nn, ← Real.exp_nat_mul]
      simp only [Nat.cast_ofNat]
      ring
    rw [← mul_assoc, hexp_cancel, one_mul, hsq_rhs] at hmul
    exact hmul
  have hrhs_nn : 0 ≤ Real.sqrt (2 * K) * Real.exp x * admissibleWeight L H :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)
      (admissibleWeight_pos hL hy₀H).le
  exact (Real.sqrt_le_sqrt hvar_le).trans_eq (Real.sqrt_sq hrhs_nn)

end VarianceBound

/-! ### 4. General Wiman-Valiron estimate (`thm:general_L`, `eq:general_L_result`) -/

section GeneralBound

private lemma var_congr_radius {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hnn : ∀ k : ℕ, 0 ≤ (taylorCoeffAtZero f k).re ∧ (taylorCoeffAtZero f k).im = 0)
    (hne : ∃ k : ℕ, taylorCoeffAtZero f k ≠ 0) {r t : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (ht0 : 0 < t) (ht1 : t < 1) (hrt : r = t) :
    khinchinVar f hf hnn hne r hr0 hr1 = khinchinVar f hf hnn hne t ht0 ht1 := by
  subst hrt; rfl

/-- **Theorem `thm:general_L` (`eq:general_L_result`)**: for an unbounded analytic function `f` on
the open unit disk and an admissible auxiliary function `L`, with
`C = √3 * K² * ((16 / 3) * (1 + √(2K)))`, there exists a set `E ⊆ [0, 1)` of finite logarithmic
measure containing a nondegenerate initial interval `[0, t₀]` (`t₀ ∈ (0, 1)`) such that
`0 < A(t)` and `y₀ ≤ log (A(t))` on its complement `(t₀, 1)`, and
`M(f, t) ≤ C * A(t) * √(log (A(t))) * L(log (A(t)))` for every `t ∈ (0, 1) \ E`. -/
theorem general_L_bound {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hub : ¬ BddAbove ((fun z ↦ ‖f z‖) '' Metric.ball (0 : ℂ) 1))
    {L : ℝ → ℝ} {y₀ K : ℝ} (hL : IsAdmissibleAux L y₀ K) :
    ∃ E : Set ℝ,
      HasFiniteLogMeasure E ∧
      ∃ t₀ ∈ Set.Ioo (0 : ℝ) 1,
        Set.Icc (0 : ℝ) t₀ ⊆ E ∧
        (∀ t ∈ Set.Ioo t₀ 1,
          0 < normGrowthCoeff f t ∧ y₀ ≤ Real.log (normGrowthCoeff f t)) ∧
        ∀ t ∈ Set.Ioo (0 : ℝ) 1 \ E,
          diskMaxModulus f t ≤
            (Real.sqrt 3 * K ^ 2 * ((16 / 3 : ℝ) * (1 + Real.sqrt (2 * K)))) *
              normGrowthCoeff f t * Real.sqrt (Real.log (normGrowthCoeff f t)) *
              L (Real.log (normGrowthCoeff f t)) := by
  let g := coeffMajorant f
  have hf_g := differentiableOn_coeffMajorant hf
  have hnn_g := coeffMajorant_taylorCoeffAtZero_nonneg hf
  have hne_g := exists_ne_zero_taylorCoeffAtZero_coeffMajorant hf hub
  have hne_f : ∃ k : ℕ, taylorCoeffAtZero f k ≠ 0 := by
    obtain ⟨j, _, _, hj, _⟩ := exists_two_ne_zero_taylorCoeffAtZero hf hub
    exact ⟨j, hj⟩
  obtain ⟨x₀, B, hB_meas, _, hB_fin, hvar_bd⟩ := variance_bound_before_main hf hub hL
  obtain ⟨hE₀_fin, ht₀_ioo, _, htrans⟩ :=
    hasFiniteLogMeasure_transfer (x₀ := x₀) hB_meas hB_fin
  let t₀ : ℝ := logCoordMap x₀
  let E₀ : Set ℝ := Set.Icc (0 : ℝ) t₀ ∪ logCoordMap '' B
  let C₁ : ℝ := (16 / 3 : ℝ) * (1 + Real.sqrt (2 * K))
  have hC₁_pos : 0 < C₁ := by
    have hK_nn : 0 ≤ Real.sqrt (2 * K) := Real.sqrt_nonneg _
    positivity
  obtain ⟨H₁, hH₁⟩ := eventually_atTop.mp
    ((log_admissibleWeight_isLittleO hL).bound (show (0 : ℝ) < 1 / 2 by norm_num))
  have hlim_A : Tendsto (normGrowthCoeff f) (𝓝[<] (1 : ℝ)) atTop :=
    tendsto_normGrowthCoeff_atTop hf hne_f
  have hlim_logA : Tendsto (fun t : ℝ ↦ Real.log (normGrowthCoeff f t)) (𝓝[<] (1 : ℝ)) atTop :=
    Real.tendsto_log_atTop.comp hlim_A
  have hlim_g : Tendsto (fun t : ℝ ↦ (g (t : ℂ)).re) (𝓝[<] (1 : ℝ)) atTop :=
    tendsto_coeffMajorant_atTop hf hub
  have hlim_logg : Tendsto (fun t : ℝ ↦ Real.log (g (t : ℂ)).re) (𝓝[<] (1 : ℝ)) atTop :=
    Real.tendsto_log_atTop.comp hlim_g
  have hev : ∀ᶠ t : ℝ in 𝓝[<] (1 : ℝ),
      0 ≤ logCoordInv t ∧
      y₀ ≤ Real.log (normGrowthCoeff f t) ∧
      2 * Real.log C₁ ≤ Real.log (normGrowthCoeff f t) ∧
      0 < normGrowthCoeff f t ∧
      0 < (g (t : ℂ)).re ∧
      max y₀ (max H₁ 1) ≤ Real.log (g (t : ℂ)).re :=
    (tendsto_logCoordInv_nhdsLT.eventually (eventually_ge_atTop 0)).and <|
    (hlim_logA.eventually (eventually_ge_atTop y₀)).and <|
    (hlim_logA.eventually (eventually_ge_atTop (2 * Real.log C₁))).and <|
    (hlim_A.eventually (eventually_gt_atTop 0)).and <|
    (hlim_g.eventually (eventually_gt_atTop 0)).and
    (hlim_logg.eventually (eventually_ge_atTop (max y₀ (max H₁ 1))))
  obtain ⟨t₁, ht₁_lt, ht₁_ev⟩ :=
    (mem_nhdsLT_iff_exists_Ioo_subset' (show (0 : ℝ) < 1 by norm_num)).mp hev
  let t₂ : ℝ := max t₀ t₁
  have ht₂_pos : 0 < t₂ := ht₀_ioo.1.trans_le (le_max_left t₀ t₁)
  have ht₂_lt₁ : t₂ < 1 := max_lt ht₀_ioo.2 ht₁_lt
  let E : Set ℝ := Set.Icc (0 : ℝ) t₂ ∪ E₀
  refine ⟨E, hE₀_fin.union_Icc ht₂_lt₁, t₂, ⟨ht₂_pos, ht₂_lt₁⟩, Set.subset_union_left, ?_, ?_⟩
  · intro t ht
    have ht_mem_t₁ : t ∈ Set.Ioo t₁ 1 := ⟨(le_max_right t₀ t₁).trans_lt ht.1, ht.2⟩
    obtain ⟨_, ha_ge_y₀, _, hA_pos, _, _⟩ := ht₁_ev ht_mem_t₁
    exact ⟨hA_pos, ha_ge_y₀⟩
  rintro t ⟨ht_ioo, ht_notE⟩
  have ht_notIcc : t ∉ Set.Icc (0 : ℝ) t₂ := fun h ↦ ht_notE (Set.mem_union_left E₀ h)
  have ht_notE₀ : t ∉ E₀ := fun h ↦ ht_notE (Set.mem_union_right (Set.Icc 0 t₂) h)
  have ht_gt_t₂ : t₂ < t := by
    by_contra! hle
    exact ht_notIcc ⟨ht_ioo.1.le, hle⟩
  have ht_mem_t₁ : t ∈ Set.Ioo t₁ 1 := ⟨(le_max_right t₀ t₁).trans_lt ht_gt_t₂, ht_ioo.2⟩
  obtain ⟨hx_nonneg, ha_ge_y₀, ha_ge_log, hA_pos, hg_pos, hh_ge⟩ := ht₁_ev ht_mem_t₁
  obtain ⟨hx_mem, hx_map, hx_exp_le⟩ := htrans t ⟨ht_ioo, ht_notE₀⟩
  obtain ⟨hy₀H, hσ_le⟩ := hvar_bd (logCoordInv t) hx_mem
  have hx_eq_t : Real.exp (-Real.exp (-logCoordInv t)) = t := by
    simpa [logCoordMap_apply] using hx_map
  have hH_eq : fulcrum g (-Real.exp (-logCoordInv t)) = Real.log (g (t : ℂ)).re := by
    rw [fulcrum_apply, hx_eq_t]
  rw [hH_eq] at hy₀H hσ_le
  have hvar_eq : khinchinVar g hf_g hnn_g hne_g (Real.exp (-Real.exp (-logCoordInv t)))
        (Real.exp_pos _) (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (Real.exp_pos _))) =
      khinchinVar g hf_g hnn_g hne_g t ht_ioo.1 ht_ioo.2 :=
    var_congr_radius hf_g hnn_g hne_g _ _ ht_ioo.1 ht_ioo.2 hx_eq_t
  rw [hvar_eq] at hσ_le
  let h : ℝ := Real.log (g (t : ℂ)).re
  let a : ℝ := Real.log (normGrowthCoeff f t)
  have hW_ge₁ : 1 ≤ admissibleWeight L h := one_le_admissibleWeight hL hy₀H
  have hexp_x_ge₁ : 1 ≤ Real.exp (logCoordInv t) := Real.one_le_exp hx_nonneg
  have h1_le_eW : 1 ≤ Real.exp (logCoordInv t) * admissibleWeight L h :=
    one_le_mul_of_one_le_of_one_le hexp_x_ge₁ hW_ge₁
  have hone_plus_σ : 1 + Real.sqrt (khinchinVar g hf_g hnn_g hne_g t ht_ioo.1 ht_ioo.2) ≤
      (1 + Real.sqrt (2 * K)) * (Real.exp (logCoordInv t) * admissibleWeight L h) := by
    calc 1 + Real.sqrt (khinchinVar g hf_g hnn_g hne_g t ht_ioo.1 ht_ioo.2)
        ≤ 1 + Real.sqrt (2 * K) * (Real.exp (logCoordInv t) * admissibleWeight L h) := by
          linarith [hσ_le]
      _ ≤ 1 * (Real.exp (logCoordInv t) * admissibleWeight L h) +
            Real.sqrt (2 * K) * (Real.exp (logCoordInv t) * admissibleWeight L h) := by
          linarith
      _ = (1 + Real.sqrt (2 * K)) * (Real.exp (logCoordInv t) * admissibleWeight L h) := by ring
  have hrosen : (g (t : ℂ)).re ≤
      (16 / 3 : ℝ) * (1 + Real.sqrt (khinchinVar g hf_g hnn_g hne_g t ht_ioo.1 ht_ioo.2)) *
        maxTerm g t :=
    re_le_sixteen_thirds_maxTerm_variance hf_g hnn_g hne_g ht_ioo.1 ht_ioo.2
  have hμ_nn : 0 ≤ maxTerm f t := maxTerm_nonneg hf ht_ioo.1.le ht_ioo.2
  have hbefore : (g (t : ℂ)).re ≤ C₁ * normGrowthCoeff f t * admissibleWeight L h := by
    rw [maxTerm_coeffMajorant_eq hf] at hrosen
    have hstep1 : (g (t : ℂ)).re ≤
        (16 / 3 : ℝ) * ((1 + Real.sqrt (2 * K)) *
          (Real.exp (logCoordInv t) * admissibleWeight L h)) * maxTerm f t :=
      hrosen.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hone_plus_σ (by norm_num)) hμ_nn)
    have hstep2 : (16 / 3 : ℝ) * ((1 + Real.sqrt (2 * K)) *
          (Real.exp (logCoordInv t) * admissibleWeight L h)) * maxTerm f t =
        C₁ * (Real.exp (logCoordInv t) * maxTerm f t) * admissibleWeight L h := by
      simp only [C₁]; ring
    have hstep3 : Real.exp (logCoordInv t) * maxTerm f t ≤ normGrowthCoeff f t := by
      rw [normGrowthCoeff_def, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right hx_exp_le hμ_nn
    have hW_nn : 0 ≤ admissibleWeight L h := (admissibleWeight_pos hL hy₀H).le
    calc (g (t : ℂ)).re
        ≤ C₁ * (Real.exp (logCoordInv t) * maxTerm f t) * admissibleWeight L h :=
          hstep2 ▸ hstep1
      _ ≤ C₁ * normGrowthCoeff f t * admissibleWeight L h :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hstep3 hC₁_pos.le) hW_nn
  have hh_ge_H₁ : H₁ ≤ h := (le_trans (le_max_left H₁ 1) (le_max_right y₀ _)).trans hh_ge
  have hh_pos : 0 < h :=
    (zero_lt_one.trans_le ((le_max_right H₁ 1).trans (le_max_right y₀ _))).trans_le hh_ge
  have hlogW_le : Real.log (admissibleWeight L h) ≤ h / 2 := by
    have hbd := hH₁ h hh_ge_H₁
    dsimp only [id] at hbd
    have h1 : Real.log (admissibleWeight L h) ≤ ‖Real.log (admissibleWeight L h)‖ :=
      le_abs_self _
    have h2 : (1 / 2 : ℝ) * ‖h‖ = h / 2 := by
      rw [Real.norm_of_nonneg hh_pos.le]; ring
    linarith
  have hW_pos : 0 < admissibleWeight L h := admissibleWeight_pos hL hy₀H
  have hlog_before : h ≤ Real.log C₁ + a + h / 2 := by
    have hlog_le := Real.log_le_log hg_pos hbefore
    rw [Real.log_mul (mul_pos hC₁_pos hA_pos).ne' hW_pos.ne',
      Real.log_mul hC₁_pos.ne' hA_pos.ne'] at hlog_le
    exact hlog_le.trans (by linarith)
  have hh_le_3a : h ≤ 3 * a := by linarith
  have h3a_ge_y₀ : y₀ ≤ 3 * a := by
    have ha_pos : 0 < a := (zero_lt_one.trans hL.one_lt_y₀).trans_le ha_ge_y₀
    linarith
  have hW_mono : admissibleWeight L h ≤ admissibleWeight L (3 * a) :=
    monotoneOn_admissibleWeight hL hy₀H h3a_ge_y₀ hh_le_3a
  have hW_3a : admissibleWeight L (3 * a) ≤ Real.sqrt 3 * K ^ 2 * admissibleWeight L a :=
    admissibleWeight_mul_three_le hL ha_ge_y₀
  have hM_le : diskMaxModulus f t ≤ (g (t : ℂ)).re :=
    diskMaxModulus_le_coeffMajorant hf ht_ioo.1.le ht_ioo.2
  calc diskMaxModulus f t
      ≤ (g (t : ℂ)).re := hM_le
    _ ≤ C₁ * normGrowthCoeff f t * admissibleWeight L h := hbefore
    _ ≤ C₁ * normGrowthCoeff f t * (Real.sqrt 3 * K ^ 2 * admissibleWeight L a) :=
        mul_le_mul_of_nonneg_left (hW_mono.trans hW_3a) (mul_pos hC₁_pos hA_pos).le
    _ = (Real.sqrt 3 * K ^ 2 * ((16 / 3 : ℝ) * (1 + Real.sqrt (2 * K)))) *
          normGrowthCoeff f t * Real.sqrt (Real.log (normGrowthCoeff f t)) *
          L (Real.log (normGrowthCoeff f t)) := by
        simp only [C₁, a, admissibleWeight_apply]; ring

/-- Existential-constant form of `thm:general_L` (`eq:general_L_result`). -/
theorem exists_const_general_L_bound {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hub : ¬ BddAbove ((fun z ↦ ‖f z‖) '' Metric.ball (0 : ℂ) 1))
    {L : ℝ → ℝ} {y₀ K : ℝ} (hL : IsAdmissibleAux L y₀ K) :
    ∃ C > (0 : ℝ), ∃ E : Set ℝ,
      HasFiniteLogMeasure E ∧
      ∃ t₀ ∈ Set.Ioo (0 : ℝ) 1,
        Set.Icc (0 : ℝ) t₀ ⊆ E ∧
        (∀ t ∈ Set.Ioo t₀ 1,
          0 < normGrowthCoeff f t ∧ y₀ ≤ Real.log (normGrowthCoeff f t)) ∧
        ∀ t ∈ Set.Ioo (0 : ℝ) 1 \ E,
          diskMaxModulus f t ≤
            C * normGrowthCoeff f t * Real.sqrt (Real.log (normGrowthCoeff f t)) *
              L (Real.log (normGrowthCoeff f t)) := by
  let C : ℝ := Real.sqrt 3 * K ^ 2 * ((16 / 3 : ℝ) * (1 + Real.sqrt (2 * K)))
  have hK_pos : 0 < K := zero_lt_one.trans_le hL.one_le_K
  have hC_pos : 0 < C := by positivity
  obtain ⟨E, hE, t₀, ht₀, hsub, hdom, hbd⟩ := general_L_bound hf hub hL
  exact ⟨C, hC_pos, E, hE, t₀, ht₀, hsub, hdom, hbd⟩

end GeneralBound

end Papers.arxiv_2609_28814
