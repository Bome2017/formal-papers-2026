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

public import Papers.arxiv_2609_04638.ClassicalCLTs
public import Papers.arxiv_2609_04638.MainCLT
public import Papers.arxiv_2609_04638.LogBounds
public import Papers.arxiv_2609_04638.RemarkRegions

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
Copyright (c) 2026 Muneya Matsui (original LaTeX source, `arXiv:2609.04638`, CC BY 4.0)
and the Formal Papers contributors (Lean 4 formalization).
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0).
See `SOURCE_LICENSE.txt`.

# Iterated-Logarithmic $\rho$-Mixing Central Limit Theorems (`arXiv:2609.04638v1`)

This module formalizes the iterated-logarithmic central limit theorem and its borderline
stretched-exponential specialization for
Muneya Matsui, *"Can we further improve the central limit theorem for stationary $\rho$-mixing
sequences $?$"*, `arXiv:2609.04638v1`, together with joint intended-domain non-vacuity
instantiations on `exists_rademacher_ibragimov_witness`, under the standard Lean axioms.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2609_04638

section IteratedLogHelpers

private lemma neg_log_one_sub_le_self_add_sq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    -Real.log (1 - x) ≤ x + x ^ 2 := by
  let f : ℝ → ℝ := fun t ↦ t + t ^ 2 + Real.log (1 - t)
  have hf_cont : ContinuousOn f (Set.Icc 0 (1 / 2)) := fun t ht ↦
    ((continuousAt_id.add (continuousAt_id.pow 2)).add
      ((Real.continuousAt_log (by dsimp; linarith [ht.2])).comp
        (continuousAt_const.sub continuousAt_id))).continuousWithinAt
  have hf_deriv : ∀ t ∈ Set.Ioo 0 (1 / 2), HasDerivAt f (1 + 2 * t - (1 - t)⁻¹) t := by
    intro t ht
    have hlin : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) t :=
      ((hasDerivAt_id t).const_sub (1 : ℝ)).congr_deriv (by norm_num)
    have hlog := (Real.hasDerivAt_log (by linarith [ht.2])).comp t hlin
    exact (((hasDerivAt_id t).add (by simpa using hasDerivAt_pow 2 t)).add hlog).congr_deriv
      (by ring)
  have hf_mono : MonotoneOn f (Set.Icc 0 (1 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) hf_cont (fun t ht ↦ by
      rw [interior_Icc] at ht; exact (hf_deriv t ht).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [interior_Icc] at ht; rw [(hf_deriv t ht).deriv]
    have h1mt_pos : 0 < 1 - t := by linarith [ht.2]
    rw [show 1 + 2 * t - (1 - t)⁻¹ = (t * (1 - 2 * t)) / (1 - t) by
      field_simp [h1mt_pos.ne']; ring]
    exact div_nonneg (mul_nonneg ht.1.le (by linarith [ht.2])) h1mt_pos.le
  have hle := hf_mono ⟨le_rfl, by norm_num⟩ ⟨hx0, hx1⟩ hx0
  dsimp only [f] at hle; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero, sub_zero, Real.log_one] at hle; linarith

private lemma measurable_log2Pos : Measurable log2Pos := by
  have heq : log2Pos = fun x : ℝ ↦ Real.log (max x 1) / Real.log 2 := by
    ext x; rw [log2Pos_def, log2_eq_log_div]
  exact heq ▸ ((measurable_id.max measurable_const).log).div_const (Real.log 2)

private lemma log2_le_log2Pos {x : ℝ} (hx : 0 < x) : log2 x ≤ log2Pos x := by
  rw [log2Pos_def]; exact log2_mono hx (le_max_left x 1)

private lemma two_pow_le_log2_natCast (k n : ℕ) (hn : 2 ^ k ≤ n) : (k : ℝ) ≤ log2 (n : ℝ) := by
  have hm := log2_mono (by positivity) (by exact_mod_cast hn : ((2 ^ k : ℕ) : ℝ) ≤ (n : ℝ))
  rwa [Nat.cast_pow, Nat.cast_ofNat, log2_two_pow] at hm

private lemma log2_log2_pos_of_four_le {n : ℕ} (hn : 4 ≤ n) : 0 < log2 (log2 (n : ℝ)) := by
  linarith [log2_ge_one_of_two_le (two_pow_le_log2_natCast 2 n hn)]

private lemma log2_rpow_eventually_le_sqrt (M : ℝ) :
    ∀ᶠ i : ℕ in atTop, log2 (i : ℝ) ^ M ≤ (i : ℝ) ^ (1 / 2 : ℝ) := by
  rcases le_or_gt M 0 with hM0 | hM_pos
  · filter_upwards [eventually_ge_atTop 2] with i hi2
    exact (Real.rpow_le_one_of_one_le_of_nonpos
      (log2_ge_one_of_two_le (by exact_mod_cast hi2)) hM0).trans
      (Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ i)) (by norm_num))
  · have hlog_div : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have hcomp := (hlog_div.comp ((tendsto_rpow_atTop (by positivity : 0 < 1 / (2 * M))).comp
      tendsto_natCast_atTop_atTop)).const_mul ((1 / (2 * M) * Real.log 2)⁻¹)
    rw [mul_zero] at hcomp
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    filter_upwards [eventually_ge_atTop 2, (tendsto_order.mp hcomp).2 1 one_pos] with i hi2 hlt
    have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
    have hdiv_le : log2 (i : ℝ) / (i : ℝ) ^ (1 / (2 * M)) ≤ 1 := by
      have heq : (1 / (2 * M) * Real.log 2)⁻¹ *
          (Real.log ((i : ℝ) ^ (1 / (2 * M))) / (i : ℝ) ^ (1 / (2 * M))) =
          log2 (i : ℝ) / (i : ℝ) ^ (1 / (2 * M)) := by
        rw [Real.log_rpow hi_pos, log2_eq_log_div]; field_simp [hlog2_pos.ne', hM_pos.ne']
      exact heq ▸ hlt.le
    refine (Real.rpow_le_rpow (log2_nonneg (by exact_mod_cast (by omega : 1 ≤ i)))
      ((div_le_one (Real.rpow_pos_of_pos hi_pos _)).mp hdiv_le) hM_pos.le).trans_eq ?_
    rw [← Real.rpow_mul hi_pos.le]; congr 1; field_simp [hM_pos.ne']

private lemma sum_Icc_inv_sq_mul_log2_rpow_le (M : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
      ∑ i ∈ Finset.Icc 2 N, (i : ℝ)⁻¹ ^ 2 * log2 (i : ℝ) ^ M ≤ C := by
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (log2_rpow_eventually_le_sqrt M)
  let K : ℕ := max K₀ 2
  have hsum_tail : Summable (fun i : ℕ ↦ ((i : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by norm_num : 1 < (3 / 2 : ℝ))
  have hterm_nn : ∀ i : ℕ, 2 ≤ i → 0 ≤ (i : ℝ)⁻¹ ^ 2 * log2 (i : ℝ) ^ M := fun i hi ↦
    mul_nonneg (sq_nonneg _)
      (Real.rpow_nonneg (log2_nonneg (by exact_mod_cast (by omega : 1 ≤ i))) _)
  let C_head : ℝ := ∑ i ∈ Finset.Icc 2 (K - 1), (i : ℝ)⁻¹ ^ 2 * log2 (i : ℝ) ^ M
  refine ⟨C_head + ∑' i : ℕ, ((i : ℝ) ^ (3 / 2 : ℝ))⁻¹,
    add_nonneg (Finset.sum_nonneg fun i hi ↦ hterm_nn i (Finset.mem_Icc.mp hi).1)
      (tsum_nonneg fun _ ↦ by positivity), fun N ↦ ?_⟩
  have hsplit : ∑ i ∈ Finset.Icc 2 N, (i : ℝ)⁻¹ ^ 2 * log2 (i : ℝ) ^ M ≤
      C_head + ∑ i ∈ Finset.Icc K N, (i : ℝ)⁻¹ ^ 2 * log2 (i : ℝ) ^ M := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg
      (fun i hi ↦ by simp only [Finset.mem_Icc, Finset.mem_union] at hi ⊢; omega)
      fun i hi _ ↦ hterm_nn i (by
        simp only [Finset.mem_union, Finset.mem_Icc] at hi; omega)).trans_eq
      (Finset.sum_union (Finset.disjoint_left.mpr fun i h1 h2 ↦ by
        simp only [Finset.mem_Icc] at h1 h2; omega))
  have htail_le : ∑ i ∈ Finset.Icc K N, (i : ℝ)⁻¹ ^ 2 * log2 (i : ℝ) ^ M ≤
      ∑' i : ℕ, ((i : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
    refine (Finset.sum_le_sum fun i hi ↦ ?_).trans
      (hsum_tail.sum_le_tsum (Finset.Icc K N) fun _ _ ↦ by positivity)
    have hiK : K ≤ i := (Finset.mem_Icc.mp hi).1
    have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
    have hpow_eq : (i : ℝ)⁻¹ ^ 2 * (i : ℝ) ^ (1 / 2 : ℝ) = ((i : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
      rw [inv_pow, ← Real.rpow_natCast (i : ℝ) 2, ← Real.rpow_neg hi_pos.le,
        ← Real.rpow_add hi_pos, ← Real.rpow_neg hi_pos.le]; congr 1; norm_num
    exact (mul_le_mul_of_nonneg_left (hK₀ i ((le_max_left K₀ 2).trans hiK))
      (sq_nonneg _)).trans_eq hpow_eq
  linarith

private lemma tendsto_log2_log2_natCast_atTop :
    Tendsto (fun n : ℕ ↦ log2 (log2 (n : ℝ))) atTop atTop :=
  (Real.tendsto_log_atTop.comp tendsto_log2_natCast_atTop).atTop_div_const
    (Real.log_pos (by norm_num))

private lemma twoStar_qZero_tendsto_atTop {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {μ : Measure Ω} (hX : IbragimovCondition X μ) {c₂ : ℝ} (hc₂ : 0 < c₂) :
    Tendsto (fun i : ℕ ↦ twoStar (underlineEll qZero (underlineH X μ c₂ (1 / 4) (1 / 2))) i)
      atTop atTop := by
  obtain ⟨K, hK⟩ := eventually_atTop.mp (twoStar_qZero_eventually_ge_rpow hX hc₂
    (ε₁ := 1 / 4) (ε₂ := 1 / 2) (by norm_num) (by norm_num))
  rw [tendsto_atTop_atTop]
  refine fun b ↦ ⟨max K (2 * b + 4), fun i hi ↦ ?_⟩
  have h2_le : ((2 ^ (i / 2) : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((i : ℝ) / 2) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by have : ((i / 2 : ℕ) : ℝ) * 2 ≤ (i : ℝ) := by exact_mod_cast Nat.div_mul_le_self i 2
          linarith)
  have h1 : (b : ℝ) ≤ (2 : ℝ) ^ ((i : ℝ) / 2) - 1 := by
    have : 2 * b + 4 ≤ i := (le_max_right _ _).trans hi
    have hb_pow : ((b : ℝ) + 1) ≤ ((2 ^ (i / 2) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : b + 1 ≤ i / 2).trans Nat.lt_two_pow_self.le
    linarith
  exact (by exact_mod_cast (h1.trans_lt (Nat.sub_one_lt_floor _)).le :
    b ≤ Nat.floor ((2 : ℝ) ^ ((i : ℝ) / 2))).trans (hK i ((le_max_left _ _).trans hi))

private lemma twoStar_qZero_rho_le_half {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {μ : Measure Ω} (hX : IbragimovCondition X μ) {c₂ : ℝ} (hc₂ : 0 < c₂) :
    ∀ᶠ i : ℕ in atTop,
      rhoCoeff X μ (twoStar (underlineEll qZero (underlineH X μ c₂ (1 / 4) (1 / 2))) i)
        ≤ 1 / 2 := by
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    ((tendsto_order.mp hX.rho_tendsto_zero).2 (1 / 2) (by norm_num))
  filter_upwards [(twoStar_qZero_tendsto_atTop hX hc₂).eventually_ge_atTop K] with i hi
  exact (hK _ hi).le

private lemma log2_twoStar_qZero_eventually_between {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {μ : Measure Ω} (hX : IbragimovCondition X μ)
    {c₂ : ℝ} (hc₂ : 0 < c₂) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ∀ᶠ i : ℕ in atTop,
      (1 - t) * (i : ℝ) ≤
        log2 (twoStar (underlineEll qZero (underlineH X μ c₂ (1 / 4) (1 / 2))) i : ℝ) ∧
      log2 (twoStar (underlineEll qZero (underlineH X μ c₂ (1 / 4) (1 / 2))) i : ℝ) ≤
        (1 + t) * (i : ℝ) ∧
      (1 - t) * log2 (i : ℝ) ≤
        log2 (log2 (twoStar (underlineEll qZero (underlineH X μ c₂ (1 / 4) (1 / 2))) i : ℝ)) ∧
      log2 (log2 (twoStar (underlineEll qZero (underlineH X μ c₂ (1 / 4) (1 / 2))) i : ℝ)) ≤
        (1 + t) * log2 (i : ℝ) := by
  let ellUnder : ℕ → ℝ := underlineEll qZero (underlineH X μ c₂ (1 / 4) (1 / 2))
  let t' : ℝ := min t (1 / 2)
  let K_ces : ℝ := 4 / ((1 - 1 / 2 : ℝ) * Real.log 2)
  have hces := tendsto_cesaro_zero (fun j ↦ rhoCoeff_nonneg X μ (2 ^ j))
    (hX.rho_tendsto_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)))
  have hratio_lim : Tendsto (fun i : ℕ ↦
      1 - K_ces * ((∑ j ∈ Finset.Icc 1 i, rhoCoeff X μ (2 ^ j)) / (i : ℝ)) -
        4 * (log2 (i : ℝ) / (i : ℝ)) - (4 * |log2 c₂| + 4) / (i : ℝ)) atTop (𝓝 1) := by
    have h1 := (((tendsto_const_nhds (x := (1 : ℝ))).sub (hces.const_mul K_ces)).sub
      ((tendsto_log2_div_id_nhds_zero.comp tendsto_natCast_atTop_atTop).const_mul 4)).sub
      ((tendsto_const_nhds (x := 4 * |log2 c₂| + 4)).div_atTop tendsto_natCast_atTop_atTop)
    simpa only [mul_zero, sub_zero, Function.comp_apply] using h1
  let C_up : ℝ := log2 (max (c₂ ^ 4) 1)
  have ht'_pos : 0 < t' := lt_min ht0 (by norm_num)
  filter_upwards [eventually_ge_atTop 4,
    log2_twoStar_qZero_sub_ge hX hc₂ (ε₁ := 1 / 4) (ε₂ := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num),
    twoStar_qZero_eventually_ge_one hX hc₂ (ε₁ := 1 / 4) (ε₂ := 1 / 2)
      (by norm_num) (by norm_num),
    (tendsto_order.mp hratio_lim).1 (1 - t') (by linarith),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (C_up / t),
    tendsto_log2_natCast_atTop.eventually_ge_atTop (max (1 / t) (log2 (1 + t) / t))] with
    i hi4 hsub hge1 hrat hC_le hlog_big
  have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
  have hstar_pos : (0 : ℝ) < (twoStar ellUnder i : ℝ) := Nat.cast_pos.mpr hge1
  have hrat_eq : ((i : ℝ) - K_ces * (∑ j ∈ Finset.Icc 1 i, rhoCoeff X μ (2 ^ j)) -
        4 * log2 (i : ℝ) - 4 * |log2 c₂| - 4) / (i : ℝ) =
      1 - K_ces * ((∑ j ∈ Finset.Icc 1 i, rhoCoeff X μ (2 ^ j)) / (i : ℝ)) -
        4 * (log2 (i : ℝ) / (i : ℝ)) - (4 * |log2 c₂| + 4) / (i : ℝ) := by
    field_simp [hi_pos.ne']; ring
  have hlo_t' : (1 - t') * (i : ℝ) ≤ log2 (twoStar ellUnder i : ℝ) := by
    have h1 := (le_div_iff₀ hi_pos).mp (hrat_eq ▸ hrat.le)
    dsimp only [ellUnder, K_ces] at h1 hsub ⊢; linarith
  have hlo : (1 - t) * (i : ℝ) ≤ log2 (twoStar ellUnder i : ℝ) :=
    (mul_le_mul_of_nonneg_right (by linarith [min_le_left t (1 / 2)]) hi_pos.le).trans hlo_t'
  have hlo_half : (1 / 2 : ℝ) * (i : ℝ) ≤ log2 (twoStar ellUnder i : ℝ) :=
    (mul_le_mul_of_nonneg_right (by linarith [min_le_right t (1 / 2)]) hi_pos.le).trans hlo_t'
  have hell_le : ellUnder (2 ^ i) ≤ max (c₂ ^ 4) 1 := by
    dsimp only [ellUnder]; rw [underlineEll_def, underlineH_def, qZero_two_pow i (by omega)]
    set S := ∑ j ∈ Finset.Icc 1 (intPart ((1 - 1 / 4 : ℝ) * log2 (((2 ^ i : ℕ) : ℝ)))),
      rhoCoeff X μ (2 ^ j)
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ rhoCoeff_nonneg X μ _
    have hexp_le1 : Real.exp (-(S / (1 - 1 / 2 : ℝ))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg hS_nn (by norm_num)))
    have hq_le1 : ((i : ℝ)⁻¹) ^ 4 ≤ 1 := pow_le_one₀ (inv_nonneg.mpr hi_pos.le)
      ((inv_le_one₀ hi_pos).mpr (by exact_mod_cast (by omega : 1 ≤ i)))
    exact (mul_le_mul (pow_le_pow_left₀ (mul_nonneg hc₂.le (Real.exp_pos _).le)
      (mul_le_of_le_one_right hc₂.le hexp_le1) 4) hq_le1 (by positivity)
      (pow_nonneg hc₂.le 4)).trans (by rw [mul_one]; exact le_max_left _ _)
  have hstar_le : (twoStar ellUnder i : ℝ) ≤ max (c₂ ^ 4) 1 * (2 : ℝ) ^ i := by
    rw [twoStar_def, intPart_def]
    have hfl := Nat.floor_le (mul_nonneg (by positivity : 0 ≤ (2 : ℝ) ^ i)
      (underlineEll_qZero_pos X μ hc₂ (ε₁ := 1 / 4) (ε₂ := 1 / 2) (2 ^ i)).le)
    exact (hfl.trans (mul_le_mul_of_nonneg_left hell_le (by positivity))).trans_eq (mul_comm _ _)
  have hhi : log2 (twoStar ellUnder i : ℝ) ≤ (1 + t) * (i : ℝ) := by
    have h1 := log2_mono hstar_pos hstar_le
    rw [log2_mul_pos (by positivity) (by positivity), log2_two_pow] at h1
    have hC_mul : C_up ≤ t * (i : ℝ) := (div_le_iff₀' ht0).mp hC_le
    dsimp only [C_up] at hC_mul; linarith
  have hlog2_lo : (1 - t) * log2 (i : ℝ) ≤ log2 (log2 (twoStar ellUnder i : ℝ)) := by
    have h1 := log2_mono (by positivity : 0 < (i : ℝ) / 2)
      (by linarith : (i : ℝ) / 2 ≤ log2 (twoStar ellUnder i : ℝ))
    rw [log2_div_pos hi_pos two_pos, log2_two_eq_one] at h1
    linarith [(div_le_iff₀' ht0).mp ((le_max_left _ _).trans hlog_big)]
  have hlog2_hi : log2 (log2 (twoStar ellUnder i : ℝ)) ≤ (1 + t) * log2 (i : ℝ) := by
    have h1 := log2_mono (by linarith : 0 < log2 (twoStar ellUnder i : ℝ)) hhi
    rw [log2_mul_pos (by linarith) hi_pos] at h1
    linarith [(div_le_iff₀' ht0).mp ((le_max_right _ _).trans hlog_big)]
  exact ⟨hlo, hhi, hlog2_lo, hlog2_hi⟩

private lemma log2Pos_log2Pos_truncArg_eventually_ge {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {μ : Measure Ω} (hX : IbragimovCondition X μ) {c₂ : ℝ} (hc₂ : 0 < c₂)
    {k₀ : ℕ} (hrho_lt1 : ∀ k : ℕ, k₀ ≤ k →
      rhoCoeff X μ (twoStar (underlineEll qZero (underlineH X μ c₂ (1 / 4) (1 / 2))) k) < 1)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∀ᶠ n : ℕ in atTop, (1 - θ) * log2 (log2 (n : ℝ)) ≤ log2Pos (log2Pos (truncArg X μ
      (underlineEll qZero (underlineH X μ c₂ (1 / 4) (1 / 2))) k₀ (1 / 2) n)) := by
  obtain ⟨hArg_q, _⟩ := truncArg_ge_rpow_quarter hX (δ := 1 / 2) (by norm_num)
    (ε₁ := 1 / 4) (ε₂ := 1 / 2) hc₂ (by norm_num) (by norm_num)
    (fun m _ ↦ qZero_pos m) qZero_isSlowlyVarying hrho_lt1
  filter_upwards [eventually_ge_atTop 16, hArg_q,
    tendsto_log2_natCast_atTop.eventually_ge_atTop 16,
    tendsto_log2_log2_natCast_atTop.eventually_ge_atTop (2 / θ)] with n hn16 hq hlog16 hll_big
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have harg_pos := truncArg_pos X μ (underlineEll qZero (underlineH X μ c₂ (1 / 4) (1 / 2)))
    k₀ (1 / 2) (by omega : 0 < n)
  have hlog_arg : (1 / 4 : ℝ) * log2 (n : ℝ) ≤ log2 (truncArg X μ
      (underlineEll qZero (underlineH X μ c₂ (1 / 4) (1 / 2))) k₀ (1 / 2) n) := by
    have h1 := log2_mono (Real.rpow_pos_of_pos hn_pos _) hq
    rwa [log2_rpow_pos hn_pos] at h1
  have hlogPos_pos : 0 < log2Pos (truncArg X μ
      (underlineEll qZero (underlineH X μ c₂ (1 / 4) (1 / 2))) k₀ (1 / 2) n) := by
    linarith [log2_le_log2Pos harg_pos]
  have hlog_div : log2 (log2 (n : ℝ)) - 2 ≤ log2 (log2Pos (truncArg X μ
      (underlineEll qZero (underlineH X μ c₂ (1 / 4) (1 / 2))) k₀ (1 / 2) n)) := by
    have h1 := log2_mono (by positivity : (0 : ℝ) < (1 / 4 : ℝ) * log2 (n : ℝ))
      (hlog_arg.trans (log2_le_log2Pos harg_pos))
    have h4_eq : log2 4 = 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, log2_two_pow]; norm_num
    rwa [show (1 / 4 : ℝ) * log2 (n : ℝ) = log2 (n : ℝ) / 4 by ring,
      log2_div_pos (by linarith) (by norm_num), h4_eq] at h1
  have h2_le : 2 ≤ θ * log2 (log2 (n : ℝ)) := (div_le_iff₀' hθ0).mp hll_big
  exact (by linarith : (1 - θ) * log2 (log2 (n : ℝ)) ≤ log2 (log2Pos (truncArg X μ
    (underlineEll qZero (underlineH X μ c₂ (1 / 4) (1 / 2))) k₀ (1 / 2) n))).trans
    (log2_le_log2Pos hlogPos_pos)

private lemma log_hD_le_two_mul_sum {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {μ : Measure Ω} {ell : ℕ → ℝ} {k₀ n : ℕ}
    (hk_half : ∀ i ∈ Finset.Icc k₀ (intPart (log2 (n : ℝ))),
      rhoCoeff X μ (twoStar ell i) ≤ 1 / 2) :
    Real.log (hD X μ ell k₀ n) ≤
      2 * (∑ i ∈ Finset.Icc k₀ (intPart (log2 (n : ℝ))), rhoCoeff X μ (twoStar ell i) +
        ∑ i ∈ Finset.Icc k₀ (intPart (log2 (n : ℝ))), rhoCoeff X μ (twoStar ell i) ^ 2) := by
  have hlog_eq : Real.log (hD X μ ell k₀ n) = 2 * ∑ i ∈ Finset.Icc k₀ (intPart (log2 (n : ℝ))),
      (-Real.log (1 - rhoCoeff X μ (twoStar ell i))) := by
    rw [hD_def, Real.log_exp, Finset.sum_neg_distrib]; ring
  have hlog_le := Finset.sum_le_sum fun i hi ↦
    neg_log_one_sub_le_self_add_sq (rhoCoeff_nonneg X μ _) (hk_half i hi)
  rw [Finset.sum_add_distrib] at hlog_le; linarith

private lemma sum_Icc_rho_le {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {μ : Measure Ω} {ell : ℕ → ℝ} {k₀ m r : ℕ} (hm1 : 1 ≤ m) {K M : ℝ}
    (hK : 0 ≤ K) (hkm : ∀ i : ℕ, k₀ ≤ i → m ≤ i)
    (hpt : ∀ i : ℕ, k₀ ≤ i → rhoCoeff X μ (twoStar ell i) ≤ K * ((i : ℝ)⁻¹ * log2 (i : ℝ) ^ M)) :
    ∑ i ∈ Finset.Icc k₀ r, rhoCoeff X μ (twoStar ell i) ≤
      K * ∑ i ∈ Finset.Icc m r, (i : ℝ)⁻¹ * log2 (i : ℝ) ^ M := by
  refine (Finset.sum_le_sum fun i hi ↦ hpt i (Finset.mem_Icc.mp hi).1).trans ?_
  refine (Finset.sum_le_sum_of_subset_of_nonneg
    (fun i hi ↦ Finset.mem_Icc.mpr ⟨hkm i (Finset.mem_Icc.mp hi).1, (Finset.mem_Icc.mp hi).2⟩)
    fun i hi _ ↦ ?_).trans_eq (Finset.mul_sum _ _ _).symm
  have him : m ≤ i := (Finset.mem_Icc.mp hi).1
  have hlog_nn : 0 ≤ log2 (i : ℝ) := log2_nonneg (by exact_mod_cast (by omega : 1 ≤ i))
  positivity

private lemma sum_Icc_rho_sq_le {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {μ : Measure Ω} {ell : ℕ → ℝ} {k₀ r : ℕ} {K M C_sq : ℝ}
    (hk2 : ∀ i : ℕ, k₀ ≤ i → 2 ≤ i)
    (hpt : ∀ i : ℕ, k₀ ≤ i → rhoCoeff X μ (twoStar ell i) ≤ K * ((i : ℝ)⁻¹ * log2 (i : ℝ) ^ M))
    (hC : ∑ i ∈ Finset.Icc 2 r, (i : ℝ)⁻¹ ^ 2 * log2 (i : ℝ) ^ (2 * M) ≤ C_sq) :
    ∑ i ∈ Finset.Icc k₀ r, rhoCoeff X μ (twoStar ell i) ^ 2 ≤ K ^ 2 * C_sq := by
  have h1 : ∑ i ∈ Finset.Icc k₀ r, rhoCoeff X μ (twoStar ell i) ^ 2 ≤
      ∑ i ∈ Finset.Icc k₀ r, K ^ 2 * ((i : ℝ)⁻¹ ^ 2 * log2 (i : ℝ) ^ (2 * M)) :=
    Finset.sum_le_sum fun i hi ↦ by
      have hi2 := hk2 i (Finset.mem_Icc.mp hi).1
      have hlog_nn : 0 ≤ log2 (i : ℝ) := log2_nonneg (by exact_mod_cast (by omega : 1 ≤ i))
      have hrpow2 : (log2 (i : ℝ) ^ M) ^ 2 = log2 (i : ℝ) ^ (2 * M) := by
        rw [← Real.rpow_natCast (log2 (i : ℝ) ^ M) 2, ← Real.rpow_mul hlog_nn]
        congr 1; push_cast; ring
      exact (pow_le_pow_left₀ (rhoCoeff_nonneg X μ _)
        (hpt i (Finset.mem_Icc.mp hi).1) 2).trans_eq (by rw [mul_pow, mul_pow, hrpow2])
  refine h1.trans ((Finset.sum_le_sum_of_subset_of_nonneg
    (fun i hi ↦ Finset.mem_Icc.mpr ⟨hk2 i (Finset.mem_Icc.mp hi).1, (Finset.mem_Icc.mp hi).2⟩)
    fun i hi _ ↦ ?_).trans ((Finset.mul_sum _ _ _).symm.trans_le
      (mul_le_mul_of_nonneg_left hC (sq_nonneg _))))
  have hi2 : 2 ≤ i := (Finset.mem_Icc.mp hi).1
  have hlog_nn : 0 ≤ log2 (i : ℝ) := log2_nonneg (by exact_mod_cast (by omega : 1 ≤ i))
  positivity

private lemma exist_small_t_for_log_mixing_b (β : ℝ) :
    ∃ t : ℝ, 0 < t ∧ t < 1 / 2 ∧
      (if 0 ≤ β then (3 / 4 : ℝ) / (1 - t) ^ (1 + β) ≤ (1 - t) ^ (1 - β)
       else (3 / 4 : ℝ) * (1 + t) ^ (-β) / (1 - t) ≤ (1 - t) ^ (1 - β)) := by
  by_cases hβ0 : 0 ≤ β
  · refine ⟨1 / 16, by norm_num, by norm_num, ?_⟩
    simp only [hβ0, ↓reduceIte]
    rw [div_le_iff₀ (Real.rpow_pos_of_pos (by norm_num) _), ← Real.rpow_add (by norm_num),
      show (1 - β) + (1 + β) = (2 : ℝ) by ring, Real.rpow_two]; norm_num
  · push Not at hβ0
    let φ : ℝ → ℝ := fun s ↦ (3 / 4 : ℝ) * (1 + s) ^ (-β) - (1 - s) ^ (2 - β)
    have hφ_cont : ContinuousAt φ 0 :=
      (continuousAt_const.mul ((Real.continuousAt_rpow_const (1 + 0 : ℝ) (-β)
        (Or.inl (by norm_num))).comp (continuousAt_const.add continuousAt_id))).sub
        ((Real.continuousAt_rpow_const (1 - 0 : ℝ) (2 - β) (Or.inl (by norm_num))).comp
          (continuousAt_const.sub continuousAt_id))
    obtain ⟨ε, hε0, hε⟩ := Metric.eventually_nhds_iff.mp
      ((tendsto_order.mp hφ_cont.tendsto).2 0 (by dsimp only [φ]; norm_num))
    let t : ℝ := min (1 / 4) (ε / 2)
    have ht0 : 0 < t := lt_min (by norm_num) (half_pos hε0)
    have ht_half : t < 1 / 2 := (min_le_left (1 / 4 : ℝ) (ε / 2)).trans_lt (by norm_num)
    have hφt : φ t < 0 := hε (by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht0]
      exact (min_le_right _ _).trans_lt (half_lt_self hε0))
    refine ⟨t, ht0, ht_half, ?_⟩
    simp only [not_le.mpr hβ0, ↓reduceIte]
    have h1mt_pos : 0 < 1 - t := by linarith
    rw [div_le_iff₀ h1mt_pos]
    have hpow : (1 - t) ^ (1 - β) * (1 - t) = (1 - t) ^ (2 - β) := by
      conv_lhs => rhs; rw [← Real.rpow_one (1 - t)]
      rw [← Real.rpow_add h1mt_pos]; congr 1; ring
    rw [hpow]; dsimp only [φ] at hφt; linarith

end IteratedLogHelpers

section IteratedLogCorollaries

/-- Iterated-logarithmic $\rho$-mixing CLT, part (a) (`\label{cor:clt:new:log:mixing}` in
`arXiv:2609.04638v1`): under `\label{condition:Ibragimov}` and $\alpha > 0$, if
$\mathbb{E}[X_0^2 (\log_2^+ \log_2^+ |X_0|)^{2\alpha}] < \infty$ and
$\rho(n) \le \alpha (\log_2 n)^{-1} (\log_2 \log_2 n)^{-1}$ eventually, then
$S_n / \sigma_n \xrightarrow{d} \mathcal{N}(0, 1)$. -/
theorem cor_clt_new_log_mixing_a {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : IbragimovCondition X μ) {α : ℝ} (hα : 0 < α)
    (hint : Integrable (fun ω ↦ X 0 ω ^ 2 * log2Pos (log2Pos |X 0 ω|) ^ (2 * α)) μ)
    (hrho : ∀ᶠ n : ℕ in atTop,
      rhoCoeff X μ n ≤ α * (log2 (n : ℝ))⁻¹ * (log2 (log2 (n : ℝ)))⁻¹)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun n : ℕ ↦ fun ω ↦ partialSum X n ω / partialSumStd X μ n) atTop Z (fun _ ↦ μ) P' := by
  obtain ⟨_c₁, c₂, _hc₁_pos, hc₂_pos, hpel⟩ :=
    peligrad_lemma1 hX (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)
  let ellUnder : ℕ → ℝ := underlineEll qZero (underlineH X μ c₂ (1 / 4) (1 / 2))
  have hEv_k : ∀ᶠ i : ℕ in atTop,
      2 ≤ i ∧ rhoCoeff X μ (twoStar ellUnder i) ≤ 1 / 2 ∧
      rhoCoeff X μ (twoStar ellUnder i) ≤
        α * (log2 (twoStar ellUnder i : ℝ))⁻¹ * (log2 (log2 (twoStar ellUnder i : ℝ)))⁻¹ ∧
      (15 / 16 : ℝ) * (i : ℝ) ≤ log2 (twoStar ellUnder i : ℝ) ∧
      (15 / 16 : ℝ) * log2 (i : ℝ) ≤ log2 (log2 (twoStar ellUnder i : ℝ)) := by
    filter_upwards [eventually_ge_atTop 2, twoStar_qZero_rho_le_half hX hc₂_pos,
      (twoStar_qZero_tendsto_atTop hX hc₂_pos).eventually hrho,
      log2_twoStar_qZero_eventually_between hX hc₂_pos (t := 1 / 16) (by norm_num)
        (by norm_num)] with i hi2 hr12 hr_bd ⟨hlo1, _, hlo2, _⟩
    exact ⟨hi2, hr12, hr_bd, by linarith, by linarith⟩
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp hEv_k
  have hrho_lt1 : ∀ k : ℕ, k₀ ≤ k → rhoCoeff X μ (twoStar ellUnder k) < 1 := fun k hk ↦
    (hk₀ k hk).2.1.trans_lt (by norm_num)
  let K_lin : ℝ := α / (15 / 16 : ℝ) ^ 2
  have hK_lin_pos : 0 < K_lin := by dsimp only [K_lin]; positivity
  obtain ⟨C_sq, _hC_sq_nn, hC_sq⟩ := sum_Icc_inv_sq_mul_log2_rpow_le 0
  have hrho_pt : ∀ i : ℕ, k₀ ≤ i →
      rhoCoeff X μ (twoStar ellUnder i) ≤ K_lin * ((i : ℝ)⁻¹ * log2 (i : ℝ) ^ (-1 : ℝ)) ∧
      rhoCoeff X μ (twoStar ellUnder i) ≤ K_lin * ((i : ℝ)⁻¹ * log2 (i : ℝ) ^ (0 : ℝ)) := by
    intro i hi
    obtain ⟨hi2, _, hr_bd, hlog1, hlog2⟩ := hk₀ i hi
    have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlogi_ge1 : 1 ≤ log2 (i : ℝ) := log2_ge_one_of_two_le (by exact_mod_cast hi2)
    have h1 : rhoCoeff X μ (twoStar ellUnder i) ≤
        K_lin * ((i : ℝ)⁻¹ * log2 (i : ℝ) ^ (-1 : ℝ)) := by
      have hmul := mul_le_mul (inv_anti₀ (by positivity : 0 < (15 / 16 : ℝ) * (i : ℝ)) hlog1)
        (inv_anti₀ (by positivity : 0 < (15 / 16 : ℝ) * log2 (i : ℝ)) hlog2)
        (inv_nonneg.mpr (by linarith)) (by positivity)
      rw [Real.rpow_neg_one]
      calc rhoCoeff X μ (twoStar ellUnder i)
          ≤ α * ((log2 (twoStar ellUnder i : ℝ))⁻¹ *
              (log2 (log2 (twoStar ellUnder i : ℝ)))⁻¹) := by linarith
        _ ≤ α * (((15 / 16 : ℝ) * (i : ℝ))⁻¹ * ((15 / 16 : ℝ) * log2 (i : ℝ))⁻¹) :=
              mul_le_mul_of_nonneg_left hmul hα.le
        _ = K_lin * ((i : ℝ)⁻¹ * (log2 (i : ℝ))⁻¹) := by dsimp only [K_lin]; ring
    have hlogi_inv : (log2 (i : ℝ))⁻¹ ≤ 1 := (inv_le_one₀ (by linarith)).mpr hlogi_ge1
    refine ⟨h1, h1.trans ?_⟩
    simpa only [Real.rpow_neg_one, Real.rpow_zero, mul_one] using
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlogi_inv (inv_nonneg.mpr hi_pos.le))
        hK_lin_pos.le
  let C_D : ℝ := 4 * K_lin + 2 * K_lin ^ 2 * C_sq
  have hhD_bound : ∀ n : ℕ, 16 ≤ n →
      Real.log (hD X μ ellUnder k₀ n) ≤ C_D + (2 * α) * Real.log (log2 (log2 (n : ℝ))) := by
    intro n hn16
    set r : ℕ := intPart (log2 (n : ℝ))
    have hr_ge4 : 4 ≤ r := Nat.le_floor (two_pow_le_log2_natCast 4 n hn16)
    have hr_le : (r : ℝ) ≤ log2 (n : ℝ) :=
      Nat.floor_le (by linarith [two_pow_le_log2_natCast 4 n hn16])
    have hlin_sum := sum_Icc_rho_le (r := r) (by norm_num : 1 ≤ 2) hK_lin_pos.le
      (fun i hi ↦ (hk₀ i hi).1) (fun i hi ↦ (hrho_pt i hi).1)
    have hsq_sum := sum_Icc_rho_sq_le (r := r) (fun i hi ↦ (hk₀ i hi).1)
      (fun i hi ↦ (hrho_pt i hi).2) (by simpa only [mul_zero] using hC_sq r)
    have hsharp := sum_Icc_inv_mul_log2_inv_le_sharp r
    have hr2_r : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 2 ≤ r)
    rw [max_eq_left hr2_r, max_eq_left (log2_ge_one_of_two_le hr2_r)] at hsharp
    have hsharp' : ∑ i ∈ Finset.Icc 2 r, (i : ℝ)⁻¹ * log2 (i : ℝ) ^ (-1 : ℝ) ≤
        Real.log 2 * Real.log (log2 (r : ℝ)) + 2 := by simpa only [Real.rpow_neg_one] using hsharp
    have hcoeff_le : 2 * K_lin * Real.log 2 ≤ 2 * α := by
      have h1 := mul_le_mul_of_nonneg_left log_two_le_34 (by positivity : 0 ≤ 2 * K_lin)
      have h2 : 2 * K_lin * (3 / 4 : ℝ) = (192 / 225 : ℝ) * (2 * α) := by dsimp [K_lin]; ring
      linarith
    have hlog_mul_le : 2 * K_lin * (Real.log 2 * Real.log (log2 (r : ℝ))) ≤
        (2 * α) * Real.log (log2 (log2 (n : ℝ))) := by
      rw [← mul_assoc]
      exact mul_le_mul hcoeff_le (Real.log_le_log (by linarith [log2_ge_one_of_two_le hr2_r])
        (log2_mono (by exact_mod_cast (by omega : 0 < r)) hr_le))
        (Real.log_nonneg (log2_ge_one_of_two_le hr2_r)) (by positivity)
    have hlog_hD := log_hD_le_two_mul_sum (n := n) fun i hi ↦
      (hk₀ i (Finset.mem_Icc.mp hi).1).2.1
    have hlin' := hlin_sum.trans (mul_le_mul_of_nonneg_left hsharp' hK_lin_pos.le)
    calc Real.log (hD X μ ellUnder k₀ n)
        ≤ 2 * (K_lin * (Real.log 2 * Real.log (log2 (r : ℝ)) + 2) + K_lin ^ 2 * C_sq) := by
          linarith
      _ = C_D + 2 * K_lin * (Real.log 2 * Real.log (log2 (r : ℝ))) := by dsimp only [C_D]; ring
      _ ≤ C_D + (2 * α) * Real.log (log2 (log2 (n : ℝ))) := add_le_add le_rfl hlog_mul_le
  let g : ℝ → ℝ := fun x ↦ log2Pos (log2Pos x) ^ (2 * α)
  have hg_rate : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ᶠ n : ℕ in atTop,
      c₀ * hD X μ ellUnder k₀ n ≤ g (truncArg X μ ellUnder k₀ (1 / 2) n) := by
    refine ⟨Real.exp (-C_D) * (1 / 2 : ℝ) ^ (2 * α), by positivity, ?_⟩
    filter_upwards [eventually_ge_atTop 16, log2Pos_log2Pos_truncArg_eventually_ge hX hc₂_pos
      hrho_lt1 (θ := 1 / 2) (by norm_num) (by norm_num)] with n hn16 htrunc
    have hll_pos : 0 < log2 (log2 (n : ℝ)) := log2_log2_pos_of_four_le (by omega)
    have hhD_pos : 0 < hD X μ ellUnder k₀ n := by rw [hD_def]; exact Real.exp_pos _
    have hhD_le : Real.exp (-C_D) * hD X μ ellUnder k₀ n ≤ (log2 (log2 (n : ℝ))) ^ (2 * α) := by
      rw [← Real.exp_log hhD_pos, ← Real.exp_add, Real.rpow_def_of_pos hll_pos, Real.exp_le_exp]
      linarith [hhD_bound n hn16]
    have hg_ge : (1 / 2 : ℝ) ^ (2 * α) * (log2 (log2 (n : ℝ))) ^ (2 * α) ≤
        g (truncArg X μ ellUnder k₀ (1 / 2) n) := by
      rw [show (1 - (1 / 2 : ℝ)) * log2 (log2 (n : ℝ)) = (1 / 2 : ℝ) * log2 (log2 (n : ℝ))
        by ring] at htrunc
      rw [← Real.mul_rpow (by norm_num) hll_pos.le]
      exact Real.rpow_le_rpow (by positivity) htrunc (by positivity)
    exact ((by ring : (Real.exp (-C_D) * (1 / 2 : ℝ) ^ (2 * α)) * hD X μ ellUnder k₀ n =
      (1 / 2 : ℝ) ^ (2 * α) * (Real.exp (-C_D) * hD X μ ellUnder k₀ n)).trans_le
      (mul_le_mul_of_nonneg_left hhD_le (by positivity))).trans hg_ge
  exact thm_main1 hX (by norm_num : (0 : ℝ) < 1 / 2)
    (fun x _ ↦ Real.rpow_nonneg (log2Pos_nonneg _) _)
    (fun x _ y _ hxy ↦ Real.rpow_le_rpow (log2Pos_nonneg _)
      (log2Pos_mono (log2Pos_mono hxy)) (by positivity))
    hint (by norm_num) (by norm_num) (by norm_num) hc₂_pos (fun n hn ↦ (hpel n hn).2)
    (fun _ _ _ _ hmn ↦ qZero_anti hmn) qZero_isSlowlyVarying qZero_sqrt_summable
    hrho_lt1 hg_rate hZ

/-- Iterated-logarithmic $\rho$-mixing CLT, part (b) (`\label{cor:clt:new:log:mixing}` in
`arXiv:2609.04638v1`), valid for all $\alpha > 0$ and all $\beta < 1$ (including $\beta \le 0$):
under `\label{condition:Ibragimov}`, if
$\mathbb{E}[X_0^2 \exp(2\alpha (\log_2^+ \log_2^+ |X_0|)^{1-\beta}/(1-\beta))] < \infty$ and
$\rho(n) \le \alpha (\log_2 n)^{-1} (\log_2 \log_2 n)^{-\beta}$ eventually, then
$S_n / \sigma_n \xrightarrow{d} \mathcal{N}(0, 1)$. -/
theorem cor_clt_new_log_mixing_b {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : IbragimovCondition X μ) {α β : ℝ} (hα : 0 < α) (hβ : β < 1)
    (hint : Integrable
      (fun ω ↦ X 0 ω ^ 2 *
        Real.exp (2 * α * log2Pos (log2Pos |X 0 ω|) ^ (1 - β) / (1 - β))) μ)
    (hrho : ∀ᶠ n : ℕ in atTop,
      rhoCoeff X μ n ≤ α * (log2 (n : ℝ))⁻¹ * (log2 (log2 (n : ℝ))) ^ (-β))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun n : ℕ ↦ fun ω ↦ partialSum X n ω / partialSumStd X μ n) atTop Z (fun _ ↦ μ) P' := by
  have h1mβ_pos : 0 < 1 - β := by linarith
  obtain ⟨_c₁, c₂, _hc₁_pos, hc₂_pos, hpel⟩ :=
    peligrad_lemma1 hX (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)
  let ellUnder : ℕ → ℝ := underlineEll qZero (underlineH X μ c₂ (1 / 4) (1 / 2))
  obtain ⟨t, ht0, ht_half, ht_ineq⟩ := exist_small_t_for_log_mixing_b β
  have ht1 : t < 1 := by linarith
  have h1mt_pos : 0 < 1 - t := by linarith
  have h1pt_pos : 0 < 1 + t := by linarith
  have hEv_k : ∀ᶠ i : ℕ in atTop,
      3 ≤ i ∧ rhoCoeff X μ (twoStar ellUnder i) ≤ 1 / 2 ∧
      rhoCoeff X μ (twoStar ellUnder i) ≤
        α * (log2 (twoStar ellUnder i : ℝ))⁻¹ * (log2 (log2 (twoStar ellUnder i : ℝ))) ^ (-β) ∧
      (1 - t) * (i : ℝ) ≤ log2 (twoStar ellUnder i : ℝ) ∧
      log2 (twoStar ellUnder i : ℝ) ≤ (1 + t) * (i : ℝ) ∧
      (1 - t) * log2 (i : ℝ) ≤ log2 (log2 (twoStar ellUnder i : ℝ)) ∧
      log2 (log2 (twoStar ellUnder i : ℝ)) ≤ (1 + t) * log2 (i : ℝ) := by
    filter_upwards [eventually_ge_atTop 3, twoStar_qZero_rho_le_half hX hc₂_pos,
      (twoStar_qZero_tendsto_atTop hX hc₂_pos).eventually hrho,
      log2_twoStar_qZero_eventually_between hX hc₂_pos ht0 ht1] with
      i hi3 hr12 hr_bd ⟨hlo1, hhi1, hlo2, hhi2⟩
    exact ⟨hi3, hr12, hr_bd, hlo1, hhi1, hlo2, hhi2⟩
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp hEv_k
  have hrho_lt1 : ∀ k : ℕ, k₀ ≤ k → rhoCoeff X μ (twoStar ellUnder k) < 1 := fun k hk ↦
    (hk₀ k hk).2.1.trans_lt (by norm_num)
  let K_β : ℝ := if 0 ≤ β then α / (1 - t) ^ (1 + β) else α * (1 + t) ^ (-β) / (1 - t)
  have hKβ_pos : 0 < K_β := by dsimp only [K_β]; split_ifs <;> positivity
  have hKβ_bound : 2 * K_β * (3 / 4 : ℝ) ≤ 2 * α * (1 - t) ^ (1 - β) := by
    dsimp only [K_β]; by_cases hβ0 : 0 ≤ β <;> simp only [hβ0, ↓reduceIte] at ht_ineq ⊢
    · exact (by ring : 2 * (α / (1 - t) ^ (1 + β)) * (3 / 4 : ℝ) =
        2 * α * ((3 / 4 : ℝ) / (1 - t) ^ (1 + β))).trans_le
        (mul_le_mul_of_nonneg_left ht_ineq (by positivity))
    · exact (by ring : 2 * (α * (1 + t) ^ (-β) / (1 - t)) * (3 / 4 : ℝ) =
        2 * α * ((3 / 4 : ℝ) * (1 + t) ^ (-β) / (1 - t))).trans_le
        (mul_le_mul_of_nonneg_left ht_ineq (by positivity))
  have hrho_pt : ∀ i : ℕ, k₀ ≤ i →
      rhoCoeff X μ (twoStar ellUnder i) ≤ K_β * ((i : ℝ)⁻¹ * (log2 (i : ℝ)) ^ (-β)) := by
    intro i hi
    obtain ⟨hi3, _, hr_bd, hlo1, _, hlo2, hhi2⟩ := hk₀ i hi
    have hlogi_pos : 0 < log2 (i : ℝ) := by
      linarith [log2_ge_one_of_two_le (by exact_mod_cast (by omega : 2 ≤ i) : (2 : ℝ) ≤ (i : ℝ))]
    have hinv1 := inv_anti₀ (by positivity : 0 < (1 - t) * (i : ℝ)) hlo1
    have hlog2_star_nn : 0 ≤ log2 (log2 (twoStar ellUnder i : ℝ)) :=
      (mul_nonneg h1mt_pos.le hlogi_pos.le).trans hlo2
    by_cases hβ0 : 0 ≤ β
    · have hrpow_le := Real.rpow_le_rpow_of_nonpos
        (by positivity : 0 < (1 - t) * log2 (i : ℝ)) hlo2 (by linarith : -β ≤ 0)
      rw [Real.mul_rpow h1mt_pos.le hlogi_pos.le] at hrpow_le
      have hmul := mul_le_mul hinv1 hrpow_le (Real.rpow_nonneg hlog2_star_nn _) (by positivity)
      have hcoeff_eq : (1 - t)⁻¹ * (1 - t) ^ (-β) = ((1 - t) ^ (1 + β))⁻¹ := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add h1mt_pos, ← Real.rpow_neg h1mt_pos.le]
        congr 1; ring
      calc rhoCoeff X μ (twoStar ellUnder i)
          ≤ α * ((log2 (twoStar ellUnder i : ℝ))⁻¹ *
              (log2 (log2 (twoStar ellUnder i : ℝ))) ^ (-β)) := by linarith
        _ ≤ α * (((1 - t) * (i : ℝ))⁻¹ * ((1 - t) ^ (-β) * (log2 (i : ℝ)) ^ (-β))) :=
              mul_le_mul_of_nonneg_left hmul hα.le
        _ = K_β * ((i : ℝ)⁻¹ * (log2 (i : ℝ)) ^ (-β)) := by
              dsimp only [K_β]; simp only [hβ0, ↓reduceIte]
              rw [mul_inv, div_eq_mul_inv, ← hcoeff_eq]; ring
    · have hrpow_le := Real.rpow_le_rpow hlog2_star_nn hhi2 (by linarith : 0 ≤ -β)
      rw [Real.mul_rpow h1pt_pos.le hlogi_pos.le] at hrpow_le
      have hmul := mul_le_mul hinv1 hrpow_le (Real.rpow_nonneg hlog2_star_nn _) (by positivity)
      calc rhoCoeff X μ (twoStar ellUnder i)
          ≤ α * ((log2 (twoStar ellUnder i : ℝ))⁻¹ *
              (log2 (log2 (twoStar ellUnder i : ℝ))) ^ (-β)) := by linarith
        _ ≤ α * (((1 - t) * (i : ℝ))⁻¹ * ((1 + t) ^ (-β) * (log2 (i : ℝ)) ^ (-β))) :=
              mul_le_mul_of_nonneg_left hmul hα.le
        _ = K_β * ((i : ℝ)⁻¹ * (log2 (i : ℝ)) ^ (-β)) := by
              dsimp only [K_β]; simp only [hβ0, ↓reduceIte, mul_inv]; ring
  obtain ⟨C_sum, _hC_sum_nn, hC_sum⟩ := sum_Icc_inv_mul_log2_rpow_neg_le_sharp hβ
  obtain ⟨C_sq, _hC_sq_nn, hC_sq⟩ := sum_Icc_inv_sq_mul_log2_rpow_le (-2 * β)
  let C_D : ℝ := 2 * K_β * C_sum + 2 * K_β ^ 2 * C_sq
  have hhD_bound : ∀ n : ℕ, 8 ≤ n → Real.log (hD X μ ellUnder k₀ n) ≤
      C_D + (2 * α * (1 - t) ^ (1 - β) / (1 - β)) * (log2 (log2 (n : ℝ))) ^ (1 - β) := by
    intro n hn8
    set r : ℕ := intPart (log2 (n : ℝ))
    have hr_ge3 : 3 ≤ r := Nat.le_floor (two_pow_le_log2_natCast 3 n hn8)
    have hr_le : (r : ℝ) ≤ log2 (n : ℝ) :=
      Nat.floor_le (by linarith [two_pow_le_log2_natCast 3 n hn8])
    have hlin_sum := sum_Icc_rho_le (r := r) (by norm_num : 1 ≤ 3) hKβ_pos.le
      (fun i hi ↦ (hk₀ i hi).1) hrho_pt
    have hsq_sum := sum_Icc_rho_sq_le (r := r) (fun i hi ↦ by have := (hk₀ i hi).1; omega)
      hrho_pt (by simpa only [show 2 * (-β) = -2 * β by ring] using hC_sq r)
    have hsharp := hC_sum r
    rw [max_eq_left (by exact_mod_cast hr_ge3 : (3 : ℝ) ≤ (r : ℝ))] at hsharp
    have hlogr_nn : 0 ≤ log2 (r : ℝ) := log2_nonneg (by exact_mod_cast (by omega : 1 ≤ r))
    have hlog_r_le := Real.rpow_le_rpow hlogr_nn
      (log2_mono (by exact_mod_cast (by omega : 0 < r)) hr_le) h1mβ_pos.le
    have hcoeff_le := (mul_le_mul_of_nonneg_left log_two_le_34
      (by positivity : 0 ≤ 2 * K_β)).trans hKβ_bound
    have hmain_mul : 2 * K_β * (Real.log 2 * (log2 (r : ℝ)) ^ (1 - β) / (1 - β)) ≤
        (2 * α * (1 - t) ^ (1 - β) / (1 - β)) * (log2 (log2 (n : ℝ))) ^ (1 - β) :=
      (by ring : 2 * K_β * (Real.log 2 * (log2 (r : ℝ)) ^ (1 - β) / (1 - β)) =
        (2 * K_β * Real.log 2) * (log2 (r : ℝ)) ^ (1 - β) / (1 - β)).trans_le
        ((div_le_div_of_nonneg_right (mul_le_mul hcoeff_le hlog_r_le
          (Real.rpow_nonneg hlogr_nn _) (by positivity)) h1mβ_pos.le).trans_eq (by ring))
    have hlog_hD := log_hD_le_two_mul_sum (n := n) fun i hi ↦
      (hk₀ i (Finset.mem_Icc.mp hi).1).2.1
    have hlin' := hlin_sum.trans (mul_le_mul_of_nonneg_left hsharp hKβ_pos.le)
    calc Real.log (hD X μ ellUnder k₀ n)
        ≤ 2 * (K_β * (C_sum + Real.log 2 * (log2 (r : ℝ)) ^ (1 - β) / (1 - β)) +
            K_β ^ 2 * C_sq) := by linarith
      _ = C_D + 2 * K_β * (Real.log 2 * (log2 (r : ℝ)) ^ (1 - β) / (1 - β)) := by
            dsimp only [C_D]; ring
      _ ≤ C_D + (2 * α * (1 - t) ^ (1 - β) / (1 - β)) * (log2 (log2 (n : ℝ))) ^ (1 - β) :=
            add_le_add le_rfl hmain_mul
  let g : ℝ → ℝ := fun x ↦ Real.exp (2 * α * log2Pos (log2Pos x) ^ (1 - β) / (1 - β))
  have hg_mono : MonotoneOn g (Set.Ici 0) := fun x _ y _ hxy ↦
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (log2Pos_nonneg _) (log2Pos_mono (log2Pos_mono hxy)) h1mβ_pos.le)
      (by positivity)) h1mβ_pos.le)
  have hg_rate : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ᶠ n : ℕ in atTop,
      c₀ * hD X μ ellUnder k₀ n ≤ g (truncArg X μ ellUnder k₀ (1 / 2) n) := by
    refine ⟨Real.exp (-C_D), Real.exp_pos _, ?_⟩
    filter_upwards [eventually_ge_atTop 8,
      log2Pos_log2Pos_truncArg_eventually_ge hX hc₂_pos hrho_lt1 (θ := t) ht0 ht1] with
      n hn8 htrunc
    have hll_pos : 0 < log2 (log2 (n : ℝ)) := log2_log2_pos_of_four_le (by omega)
    have hhD_pos : 0 < hD X μ ellUnder k₀ n := by rw [hD_def]; exact Real.exp_pos _
    have hhD_le : Real.exp (-C_D) * hD X μ ellUnder k₀ n ≤
        Real.exp ((2 * α * (1 - t) ^ (1 - β) / (1 - β)) * (log2 (log2 (n : ℝ))) ^ (1 - β)) := by
      rw [← Real.exp_log hhD_pos, ← Real.exp_add, Real.exp_le_exp]
      linarith [hhD_bound n hn8]
    have hrpow_ge : (1 - t) ^ (1 - β) * (log2 (log2 (n : ℝ))) ^ (1 - β) ≤
        log2Pos (log2Pos (truncArg X μ ellUnder k₀ (1 / 2) n)) ^ (1 - β) := by
      rw [← Real.mul_rpow h1mt_pos.le hll_pos.le]
      exact Real.rpow_le_rpow (by positivity) htrunc h1mβ_pos.le
    exact hhD_le.trans (Real.exp_le_exp.mpr ((div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hrpow_ge (by positivity : 0 ≤ 2 * α)) h1mβ_pos.le).trans_eq'
      (by ring)))
  exact thm_main1 hX (by norm_num : (0 : ℝ) < 1 / 2) (fun x _ ↦ (Real.exp_pos _).le) hg_mono
    hint (by norm_num) (by norm_num) (by norm_num) hc₂_pos (fun n hn ↦ (hpel n hn).2)
    (fun _ _ _ _ hmn ↦ qZero_anti hmn) qZero_isSlowlyVarying qZero_sqrt_summable
    hrho_lt1 hg_rate hZ

/-- Iterated-logarithmic $\rho$-mixing CLT (`\label{cor:clt:new:log:mixing}` in
`arXiv:2609.04638v1`): under `\label{condition:Ibragimov}` and parameters $\alpha > 0$,
$\beta < 1$, if either the iterated-logarithmic moment-mixing condition `(a)` or the
iterated stretched-exponential moment-mixing condition `(b)` holds, then
$S_n / \sigma_n \xrightarrow{d} \mathcal{N}(0, 1)$. -/
theorem cor_clt_new_log_mixing {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : IbragimovCondition X μ) {α β : ℝ} (hα : 0 < α) (hβ : β < 1)
    (hcond :
      (Integrable (fun ω ↦ X 0 ω ^ 2 * log2Pos (log2Pos |X 0 ω|) ^ (2 * α)) μ ∧
        ∀ᶠ n : ℕ in atTop,
          rhoCoeff X μ n ≤ α * (log2 (n : ℝ))⁻¹ * (log2 (log2 (n : ℝ)))⁻¹) ∨
      (Integrable
          (fun ω ↦ X 0 ω ^ 2 *
            Real.exp (2 * α * log2Pos (log2Pos |X 0 ω|) ^ (1 - β) / (1 - β))) μ ∧
        ∀ᶠ n : ℕ in atTop,
          rhoCoeff X μ n ≤ α * (log2 (n : ℝ))⁻¹ * (log2 (log2 (n : ℝ))) ^ (-β)))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun n : ℕ ↦ fun ω ↦ partialSum X n ω / partialSumStd X μ n) atTop Z (fun _ ↦ μ) P' := by
  rcases hcond with ⟨ha1, ha2⟩ | ⟨hb1, hb2⟩
  · exact cor_clt_new_log_mixing_a hX hα ha1 ha2 hZ
  · exact cor_clt_new_log_mixing_b hX hα hβ hb1 hb2 hZ

/-- Borderline iterated stretched-exponential CLT along $\beta + \gamma = 1$ with
$\alpha \le \gamma / 2$ (from `arXiv:2609.04638v1`):
under `\label{condition:Ibragimov}`, if $\beta < 1$, $\gamma > 0$, $\beta + \gamma = 1$,
$0 < \alpha \le \gamma / 2$,
$\mathbb{E}[X_0^2 \exp((\log_2^+ \log_2^+ |X_0|)^\gamma)] < \infty$, and
$\rho(n) \le \alpha (\log_2 n)^{-1} (\log_2 \log_2 n)^{-\beta}$ eventually, then
$S_n / \sigma_n \xrightarrow{d} \mathcal{N}(0, 1)$. -/
theorem cor_clt_new_log_mixing_borderline {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : IbragimovCondition X μ) {α β γ : ℝ}
    (hβ : β < 1) (hγ : 0 < γ) (hβγ : β + γ = 1) (hα : 0 < α) (hαγ : α ≤ γ / 2)
    (hint : Integrable
      (fun ω ↦ X 0 ω ^ 2 * Real.exp (log2Pos (log2Pos |X 0 ω|) ^ γ)) μ)
    (hrho : ∀ᶠ n : ℕ in atTop,
      rhoCoeff X μ n ≤ α * (log2 (n : ℝ))⁻¹ * (log2 (log2 (n : ℝ))) ^ (-β))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun n : ℕ ↦ fun ω ↦ partialSum X n ω / partialSumStd X μ n) atTop Z (fun _ ↦ μ) P' := by
  have h1mβ : 1 - β = γ := by linarith
  have hX0 : Measurable (X 0) := hX.measurable 0
  have hlog2 : Measurable (fun ω ↦ log2Pos (log2Pos |X 0 ω|)) :=
    measurable_log2Pos.comp (measurable_log2Pos.comp (continuous_abs.measurable.comp hX0))
  have hmeas : AEStronglyMeasurable
      (fun ω ↦ X 0 ω ^ 2 *
        Real.exp (2 * α * log2Pos (log2Pos |X 0 ω|) ^ (1 - β) / (1 - β))) μ :=
    ((hX0.pow_const 2).mul
      (((hlog2.pow_const (1 - β)).const_mul (2 * α)).div_const (1 - β)).exp).aestronglyMeasurable
  refine cor_clt_new_log_mixing_b hX hα hβ (hint.mono' hmeas (.of_forall fun ω ↦ ?_)) hrho hZ
  have hexp_le : 2 * α * log2Pos (log2Pos |X 0 ω|) ^ (1 - β) / (1 - β) ≤
      log2Pos (log2Pos |X 0 ω|) ^ γ := by
    rw [h1mβ, mul_div_right_comm]
    exact (mul_le_mul_of_nonneg_right ((div_le_one hγ).mpr (by linarith))
      (Real.rpow_nonneg (log2Pos_nonneg _) γ)).trans_eq (one_mul _)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (sq_nonneg _)

end IteratedLogCorollaries

section NonVacuityInstantiations

private lemma rademacher_rho_eventually_le {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {μ : Measure Ω} (hrho_zero : ∀ k : ℕ, 1 ≤ k → processRhoMixing X μ k = 0)
    {α : ℝ} (hα : 0 < α) (p : ℝ) :
    ∀ᶠ n : ℕ in atTop, rhoCoeff X μ n ≤ α * (log2 (n : ℝ))⁻¹ * (log2 (log2 (n : ℝ))) ^ p := by
  filter_upwards [eventually_ge_atTop 4] with n hn4
  have hll_pos : 0 < log2 (log2 (n : ℝ)) := log2_log2_pos_of_four_le hn4
  have hlogn_ge2 : (2 : ℝ) ≤ log2 (n : ℝ) := two_pow_le_log2_natCast 2 n hn4
  rw [rhoCoeff_def, hrho_zero n (by omega)]; positivity

private lemma rademacher_exp_integrable {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {μ : Measure Ω}
    (hG : ∀ G : ℝ → ℝ, Measurable G → Integrable (fun ω ↦ X 0 ω ^ 2 * G |X 0 ω|) μ) (c q : ℝ) :
    Integrable (fun ω ↦ X 0 ω ^ 2 * Real.exp (c * log2Pos (log2Pos |X 0 ω|) ^ q)) μ :=
  hG (fun x ↦ Real.exp (c * log2Pos (log2Pos x) ^ q))
    ((((measurable_log2Pos.comp measurable_log2Pos).pow_const q).const_mul c).exp)

/-- Concrete intended-domain non-vacuity check for `\label{thm:main1}`: all hypotheses of
`thm_main1` hold jointly on the Rademacher process `exists_rademacher_ibragimov_witness`. -/
theorem nonvacuity_thm_main1 :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : @Measure Ω mΩ) (X : ℤ → Ω → ℝ)
      (hprob : @IsProbabilityMeasure Ω mΩ μ),
      @IbragimovCondition Ω mΩ X μ ∧
      @TendstoInDistribution ℕ ℝ ℝ (fun _ ↦ Ω) (fun _ ↦ mΩ) _ _ _ _
        (fun n ω ↦ partialSum X n ω / partialSumStd X μ n) atTop (id : ℝ → ℝ)
        (fun _ ↦ μ) (fun _ ↦ hprob) (gaussianReal 0 1) inferInstance := by
  obtain ⟨Ω, mΩ, μ, X, hprob, hIbrag, _, hrho_zero, hstd_eq, hG_int⟩ :=
    exists_rademacher_ibragimov_witness
  let ellUnder : ℕ → ℝ := underlineEll qZero (underlineH X μ 1 (1 / 4) (1 / 2))
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp (twoStar_qZero_eventually_ge_one hIbrag (c₂ := 1)
    (ε₁ := 1 / 4) (ε₂ := 1 / 2) (by norm_num) (by norm_num) (by norm_num))
  have hrho_lt1 : ∀ k : ℕ, k₀ ≤ k → rhoCoeff X μ (twoStar ellUnder k) < 1 := fun k hk ↦ by
    rw [rhoCoeff_def, hrho_zero _ (hk₀ k hk)]; norm_num
  have hunder : ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) * underlineH X μ 1 (1 / 4) (1 / 2) n ≤ sigma X μ n ^ 2 := by
    intro n _
    rw [underlineH_def, sigma_def, hstd_eq n, Real.sq_sqrt (Nat.cast_nonneg n)]
    have hexp_le1 : Real.exp (-((∑ i ∈ Finset.Icc 1 (intPart ((1 - 1 / 4 : ℝ) * log2 (n : ℝ))),
        rhoCoeff X μ (2 ^ i)) / (1 - 1 / 2 : ℝ))) ≤ 1 := by
      rw [Real.exp_le_one_iff, neg_nonpos]
      exact div_nonneg (Finset.sum_nonneg fun i _ ↦ rhoCoeff_nonneg X μ (2 ^ i)) (by norm_num)
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  exact ⟨Ω, mΩ, μ, X, hprob, hIbrag, thm_main1 hIbrag (δ := 1 / 2) (by norm_num) (g := fun _ ↦ 1)
    (fun _ _ ↦ zero_le_one) (fun _ _ _ _ _ ↦ le_rfl) (hG_int (fun _ ↦ 1) measurable_const)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hunder
    (fun _ _ _ _ hmn ↦ qZero_anti hmn) qZero_isSlowlyVarying qZero_sqrt_summable hrho_lt1
    ⟨1, one_pos, Eventually.of_forall fun n ↦ by
      rw [hD_def, Finset.sum_eq_zero fun i hi ↦ by
        rw [rhoCoeff_def, hrho_zero _ (hk₀ i (Finset.mem_Icc.mp hi).1), sub_zero, Real.log_one],
        mul_zero, Real.exp_zero, one_mul]⟩
    (MeasurePreserving.id (gaussianReal 0 1)).hasLaw⟩

/-- Concrete intended-domain non-vacuity check for `\label{peligrad:1987:clt:thm}`: all
hypotheses of `peligrad_1987_clt_thm` hold jointly on `exists_rademacher_ibragimov_witness`. -/
theorem nonvacuity_peligrad_1987_clt_thm :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : @Measure Ω mΩ) (X : ℤ → Ω → ℝ)
      (hprob : @IsProbabilityMeasure Ω mΩ μ),
      @IbragimovCondition Ω mΩ X μ ∧
      @TendstoInDistribution ℕ ℝ ℝ (fun _ ↦ Ω) (fun _ ↦ mΩ) _ _ _ _
        (fun n ω ↦ partialSum X n ω / partialSumStd X μ n) atTop (id : ℝ → ℝ)
        (fun _ ↦ μ) (fun _ ↦ hprob) (gaussianReal 0 1) inferInstance := by
  obtain ⟨Ω, mΩ, μ, X, hprob, hIbrag, _, hrho_zero, _, hG_int⟩ :=
    exists_rademacher_ibragimov_witness
  refine ⟨Ω, mΩ, μ, X, hprob, hIbrag, peligrad_1987_clt_thm hIbrag (g := fun _ ↦ 1)
    (fun _ _ ↦ zero_le_one) (fun _ _ _ _ _ ↦ le_rfl) (hG_int (fun _ ↦ 1) measurable_const)
    (η := 1 / 2) (by norm_num) (by norm_num) ⟨1, one_pos, Eventually.of_forall fun n ↦ by
      rw [Finset.sum_eq_zero fun i _ ↦ by
        rw [rhoCoeff_def, hrho_zero (2 ^ i) (Nat.one_le_pow i 2 (by norm_num))],
        mul_zero, zero_div, Real.exp_zero, one_mul]⟩
    (MeasurePreserving.id (gaussianReal 0 1)).hasLaw⟩

/-- Concrete intended-domain non-vacuity check for `\label{thm:Ibragimov}`: all hypotheses of
`thm_Ibragimov` hold jointly on `exists_rademacher_ibragimov_witness`. -/
theorem nonvacuity_thm_Ibragimov :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : @Measure Ω mΩ) (X : ℤ → Ω → ℝ)
      (hprob : @IsProbabilityMeasure Ω mΩ μ),
      @IbragimovCondition Ω mΩ X μ ∧
      @TendstoInDistribution ℕ ℝ ℝ (fun _ ↦ Ω) (fun _ ↦ mΩ) _ _ _ _
        (fun n ω ↦ partialSum X n ω / partialSumStd X μ n) atTop (id : ℝ → ℝ)
        (fun _ ↦ μ) (fun _ ↦ hprob) (gaussianReal 0 1) inferInstance := by
  obtain ⟨Ω, mΩ, μ, X, hprob, hIbrag, _, hrho_zero, _, _⟩ :=
    exists_rademacher_ibragimov_witness
  exact ⟨Ω, mΩ, μ, X, hprob, hIbrag, thm_Ibragimov hIbrag
    (Or.inr (summable_of_ne_finset_zero (s := ∅) fun i _ ↦ by
      rw [rhoCoeff_def, hrho_zero (2 ^ i) (Nat.one_le_pow i 2 (by norm_num))]))
    (MeasurePreserving.id (gaussianReal 0 1)).hasLaw⟩

/-- Concrete intended-domain non-vacuity check for `\label{cor:clt:new:log:mixing}` (parts
`(a)` and `(b)` across all $\alpha > 0$ and $\beta < 1$, including $\beta \le 0$) on
`exists_rademacher_ibragimov_witness`. -/
theorem nonvacuity_cor_clt_new_log_mixing :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : @Measure Ω mΩ) (X : ℤ → Ω → ℝ)
      (hprob : @IsProbabilityMeasure Ω mΩ μ),
      @IbragimovCondition Ω mΩ X μ ∧
      (∀ (α : ℝ), 0 < α →
        Integrable (fun ω ↦ X 0 ω ^ 2 * log2Pos (log2Pos |X 0 ω|) ^ (2 * α)) μ ∧
        (∀ᶠ n : ℕ in atTop,
          rhoCoeff X μ n ≤ α * (log2 (n : ℝ))⁻¹ * (log2 (log2 (n : ℝ)))⁻¹)) ∧
      (∀ (α β : ℝ), 0 < α → β < 1 →
        Integrable (fun ω ↦ X 0 ω ^ 2 *
          Real.exp (2 * α * log2Pos (log2Pos |X 0 ω|) ^ (1 - β) / (1 - β))) μ ∧
        (∀ᶠ n : ℕ in atTop,
          rhoCoeff X μ n ≤ α * (log2 (n : ℝ))⁻¹ * (log2 (log2 (n : ℝ))) ^ (-β))) ∧
      @TendstoInDistribution ℕ ℝ ℝ (fun _ ↦ Ω) (fun _ ↦ mΩ) _ _ _ _
        (fun n ω ↦ partialSum X n ω / partialSumStd X μ n) atTop (id : ℝ → ℝ)
        (fun _ ↦ μ) (fun _ ↦ hprob) (gaussianReal 0 1) inferInstance := by
  obtain ⟨Ω, mΩ, μ, X, hprob, hIbrag, _, hrho_zero, _, hG_int⟩ :=
    exists_rademacher_ibragimov_witness
  have ha_sat : ∀ (α : ℝ), 0 < α →
      Integrable (fun ω ↦ X 0 ω ^ 2 * log2Pos (log2Pos |X 0 ω|) ^ (2 * α)) μ ∧
      (∀ᶠ n : ℕ in atTop,
        rhoCoeff X μ n ≤ α * (log2 (n : ℝ))⁻¹ * (log2 (log2 (n : ℝ)))⁻¹) := fun α hα ↦
    ⟨hG_int (fun x ↦ log2Pos (log2Pos x) ^ (2 * α))
      ((measurable_log2Pos.comp measurable_log2Pos).pow_const (2 * α)),
      by simpa [Real.rpow_neg_one] using rademacher_rho_eventually_le hrho_zero hα (-1)⟩
  have hb_sat : ∀ (α β : ℝ), 0 < α → β < 1 →
      Integrable (fun ω ↦ X 0 ω ^ 2 *
        Real.exp (2 * α * log2Pos (log2Pos |X 0 ω|) ^ (1 - β) / (1 - β))) μ ∧
      (∀ᶠ n : ℕ in atTop,
        rhoCoeff X μ n ≤ α * (log2 (n : ℝ))⁻¹ * (log2 (log2 (n : ℝ))) ^ (-β)) := fun α β hα _ ↦
    ⟨(rademacher_exp_integrable hG_int (2 * α / (1 - β)) (1 - β)).congr
      (.of_forall fun ω ↦ by ring_nf), rademacher_rho_eventually_le hrho_zero hα (-β)⟩
  exact ⟨Ω, mΩ, μ, X, hprob, hIbrag, ha_sat, hb_sat,
    cor_clt_new_log_mixing hIbrag (α := 1) (β := 0) one_pos (by norm_num)
      (Or.inl (ha_sat 1 one_pos)) (MeasurePreserving.id (gaussianReal 0 1)).hasLaw⟩

/-- Concrete intended-domain non-vacuity check instantiating `cor_clt_new_log_mixing` in the
negative-exponent regime ($\beta = -1 < 0$) on `exists_rademacher_ibragimov_witness`. -/
theorem nonvacuity_cor_clt_new_log_mixing_neg_beta :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : @Measure Ω mΩ) (X : ℤ → Ω → ℝ)
      (hprob : @IsProbabilityMeasure Ω mΩ μ),
      @IbragimovCondition Ω mΩ X μ ∧
      @TendstoInDistribution ℕ ℝ ℝ (fun _ ↦ Ω) (fun _ ↦ mΩ) _ _ _ _
        (fun n ω ↦ partialSum X n ω / partialSumStd X μ n) atTop (id : ℝ → ℝ)
        (fun _ ↦ μ) (fun _ ↦ hprob) (gaussianReal 0 1) inferInstance := by
  obtain ⟨Ω, mΩ, μ, X, hprob, hIbrag, _, hrho_zero, _, hG_int⟩ :=
    exists_rademacher_ibragimov_witness
  exact ⟨Ω, mΩ, μ, X, hprob, hIbrag,
    cor_clt_new_log_mixing hIbrag (α := 1) (β := -1) one_pos (by norm_num)
      (Or.inr ⟨(rademacher_exp_integrable hG_int (2 * 1 / (1 - (-1 : ℝ))) (1 - (-1 : ℝ))).congr
        (.of_forall fun ω ↦ by ring_nf),
        rademacher_rho_eventually_le hrho_zero one_pos (-(-1 : ℝ))⟩)
      (MeasurePreserving.id (gaussianReal 0 1)).hasLaw⟩

/-- Concrete intended-domain non-vacuity check instantiating `cor_clt_new_log_mixing_borderline`
along $\beta + \gamma = 1$, $\alpha \le \gamma / 2$ on `exists_rademacher_ibragimov_witness`. -/
theorem nonvacuity_cor_clt_new_log_mixing_borderline :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : @Measure Ω mΩ) (X : ℤ → Ω → ℝ)
      (hprob : @IsProbabilityMeasure Ω mΩ μ),
      @IbragimovCondition Ω mΩ X μ ∧
      @TendstoInDistribution ℕ ℝ ℝ (fun _ ↦ Ω) (fun _ ↦ mΩ) _ _ _ _
        (fun n ω ↦ partialSum X n ω / partialSumStd X μ n) atTop (id : ℝ → ℝ)
        (fun _ ↦ μ) (fun _ ↦ hprob) (gaussianReal 0 1) inferInstance := by
  obtain ⟨Ω, mΩ, μ, X, hprob, hIbrag, _, hrho_zero, _, hG_int⟩ :=
    exists_rademacher_ibragimov_witness
  exact ⟨Ω, mΩ, μ, X, hprob, hIbrag,
    cor_clt_new_log_mixing_borderline hIbrag (α := 1 / 4) (β := 1 / 2)
      (γ := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by simpa only [one_mul] using rademacher_exp_integrable hG_int 1 (1 / 2 : ℝ))
      (rademacher_rho_eventually_le hrho_zero (by norm_num) (-(1 / 2 : ℝ)))
      (MeasurePreserving.id (gaussianReal 0 1)).hasLaw⟩

end NonVacuityInstantiations

end Papers.arxiv_2609_04638
